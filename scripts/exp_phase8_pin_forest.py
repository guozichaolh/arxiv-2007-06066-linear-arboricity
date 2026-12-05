import json
import os
import random
import sys
import time
from collections import defaultdict, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, "E:/oma/pylibs")

from exp_phase2_gates import graph_degrees
from exp_phase4_kempe_and_parity import count_cycles, find_reducing_flip, gen_tight_2deg
from exp_phase5_proof_mechanisms import make_dense_2deg
from exp_phase6_l_cascade import (
    gen_twinc4_heavy_2deg,
    get_13_benchmarks,
    random_2deg_order,
    solve_cascade_sat,
)
from exp_phase7_full_attack import (
    eplus_candidates,
    euler_circuit,
    gen_glued,
    gen_k23e,
    make_state,
)
from sat_2lf import is_2_degenerate, normalize_edges, verify_2lf

OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase8_pin_forest.json",
)

SEED = 202608066


# ------------------------------------------- Part 8A: Refutation of Question Q
def exhaust_nobad_orientations(n, edges, stop_on_first=False, leaf_cap=100000):
    m = len(edges)
    indeg = [0] * n
    dirs = [0] * m
    valid_cnt = 0
    nobad_cnt = 0
    min_bad = m + 1
    leaves = 0

    def dfs(i):
        nonlocal valid_cnt, nobad_cnt, min_bad, leaves
        if leaves >= leaf_cap:
            return
        if stop_on_first and nobad_cnt > 0:
            return
        if i == m:
            leaves += 1
            adj = [[] for _ in range(n)]
            ind = indeg[:]
            for k, (u, v) in enumerate(edges):
                if dirs[k] == 0:
                    adj[u].append(v)
                else:
                    adj[v].append(u)
            q = deque([x for x in range(n) if ind[x] == 0])
            ord_ = []
            while q:
                x = q.popleft()
                ord_.append(x)
                for y in adj[x]:
                    ind[y] -= 1
                    if ind[y] == 0:
                        q.append(y)
            if len(ord_) < n:
                return
            valid_cnt += 1
            st = make_state(n, edges, ord_)
            nb = sum(
                1
                for cid in range(len(st["comps"]))
                if st["all_deg4"][cid] and st["sym_counts"][cid] % 2 == 1
            )
            if nb < min_bad:
                min_bad = nb
            if nb == 0:
                nobad_cnt += 1
            return
        u, v = edges[i]
        if indeg[v] < 2:
            indeg[v] += 1
            dirs[i] = 0
            dfs(i + 1)
            indeg[v] -= 1
        if indeg[u] < 2:
            indeg[u] += 1
            dirs[i] = 1
            dfs(i + 1)
            indeg[u] -= 1

    dfs(0)
    return {
        "n": n,
        "m": m,
        "valid_orientations": valid_cnt,
        "no_bad_orientations": nobad_cnt,
        "min_bad": min_bad if valid_cnt > 0 else -1,
        "truncated": leaves >= leaf_cap,
    }


def has_k23e_in_v4(n, edges):
    degs = graph_degrees(n, edges)
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    v4 = [v for v in range(n) if degs[v] == 4]
    for a in v4:
        for b in adj[a]:
            if b > a and degs[b] == 4:
                common = [x for x in (adj[a] & adj[b]) if degs[x] == 4]
                if len(common) >= 3:
                    return True
    return False


def run_part8a(rng):
    benches = []
    for nm, n, es in get_13_benchmarks():
        if len(es) <= 17:
            res = exhaust_nobad_orientations(n, es, stop_on_first=False, leaf_cap=2000000)
            res["name"] = nm
            benches.append(res)

    tested = 0
    zero_cnt = 0
    zero_k23e = 0
    zero_no_k23e = 0
    trunc_cnt = 0
    wits = []
    attempts = 0
    while tested < 200 and attempts < 1000:
        attempts += 1
        n_t = rng.randint(7, 11)
        n, es = gen_tight_2deg(n_t, rng) if (attempts % 2 == 0) else make_dense_2deg(n_t, rng)
        if len(es) > 19 or max(graph_degrees(n, es)) < 4:
            continue
        tested += 1
        res = exhaust_nobad_orientations(n, es, stop_on_first=True, leaf_cap=100000)
        if res["no_bad_orientations"] == 0:
            if res["truncated"]:
                trunc_cnt += 1
            else:
                zero_cnt += 1
                k23 = has_k23e_in_v4(n, es)
                if k23:
                    zero_k23e += 1
                else:
                    zero_no_k23e += 1
                if len(wits) < 3:
                    wits.append(
                        {
                            "n": n,
                            "m": len(es),
                            "valid_orientations": res["valid_orientations"],
                            "has_k23e_in_V4": k23,
                            "degrees": graph_degrees(n, es),
                            "edges": es,
                        }
                    )
    return {
        "small_benchmarks": benches,
        "random_small_delta4": {
            "tested": tested,
            "zero_nobad_count": zero_cnt,
            "zero_nobad_with_k23e": zero_k23e,
            "zero_nobad_without_k23e": zero_no_k23e,
            "truncated": trunc_cnt,
            "witnesses": wits,
        },
    }


# ------------------------------------ Part 8B: Zero-Splicing Theorem B Mirror
def build_pin_forest(st, mode="first", rng=None):
    """Forward pass: eliminate all BAD components via upward pins M."""
    rank = st["rank"]
    deg_G = st["deg_G"]
    back_nbrs = st["back_nbrs"]
    fwd_nbrs = st["fwd_nbrs"]
    comps = st["comps"]
    comp_id = st["comp_id"]
    all_deg4 = st["all_deg4"]
    comp_max_v = st["comp_max_v"]
    parity = list(st["init_parity"])
    n = len(rank)

    mono = set()
    pin_of_comp = {}
    is_pin = [False] * n

    comp_order_asc = sorted(range(len(comps)), key=lambda c: rank[comp_max_v[c]])
    for cid in comp_order_asc:
        if all_deg4[cid] and parity[cid] == 1:
            w_star = comp_max_v[cid]
            if mode == "first":
                cands = list(fwd_nbrs[w_star])
                assert len(cands) >= 2
                assert all(x not in mono and len(back_nbrs[x]) == 2 for x in cands)
                x = cands[0]
            elif mode == "eplus_rand":
                cands = eplus_candidates(st, cid, mono)
                cands_up = [
                    cand
                    for cand in cands
                    if (
                        deg_G[cand] < 4
                        or not all_deg4[comp_id[cand]]
                        or rank[comp_max_v[comp_id[cand]]] > rank[comp_max_v[cid]]
                    )
                ]
                assert cands_up
                x = rng.choice(cands_up)
            else:
                raise ValueError(mode)
            mono.add(x)
            pin_of_comp[cid] = x
            parity[cid] ^= 1
            cx = comp_id[x]
            if deg_G[x] == 4:
                is_pin[x] = True
                if all_deg4[cx]:
                    parity[cx] ^= 1

    # Verify zero BAD components remain
    for cid in range(len(comps)):
        assert not (all_deg4[cid] and parity[cid] == 1)

    return mono, pin_of_comp, is_pin


def pin_color_trail(circ, comp_edges, is_pin_ext, n_real, b0):
    """Exact zero-splicing pinned signed trail coloring:
    cu = b; cv = b if is_sym else not b; next_b = cv if is_pin[to] else not cv.
    """
    b = b0
    assignments = []
    for frm, to, eid in circ:
        u, v, eff_sym, owner, virt = comp_edges[eid]
        cu = b
        cv = b if eff_sym else (not b)
        nxt = cv if is_pin_ext(to) else (not cv)
        assignments.append((frm, to, eff_sym, owner, virt, cu, cv))
        b = nxt
    return assignments


def theorem_b_color(n, edges, order, pin_mode="first", trail_rng=None):
    st = make_state(n, edges, order)
    rank = st["rank"]
    deg_G = st["deg_G"]
    back_nbrs = st["back_nbrs"]
    fwd_nbrs = st["fwd_nbrs"]
    l_edges = st["l_edges"]
    comp_id = st["comp_id"]
    comps = st["comps"]
    all_deg4 = st["all_deg4"]
    comp_max_v = st["comp_max_v"]

    mono, pin_of_comp, is_pin = build_pin_forest(st, mode=pin_mode, rng=trail_rng)

    by_comp = defaultdict(list)
    for lid, (u, v, s, o) in enumerate(l_edges):
        assert comp_id[u] == comp_id[v]
        by_comp[comp_id[u]].append(lid)

    eidx = {}
    for i, (u, v) in enumerate(edges):
        eidx[(u, v)] = i
        eidx[(v, u)] = i

    # Dependency topological sort (wait for comp_id[pin_of_comp[cid]] before coloring cid)
    dep_adj = defaultdict(list)
    indeg_c = defaultdict(int)
    active_cids = [c for c in range(len(comps)) if by_comp[c]]
    for cid, x in pin_of_comp.items():
        cx = comp_id[x]
        if by_comp[cx]:
            dep_adj[cx].append(cid)
            indeg_c[cid] += 1
    q = deque([c for c in active_cids if indeg_c[c] == 0])
    comp_order_desc = []
    while q:
        c = q.popleft()
        comp_order_desc.append(c)
        for nxt in dep_adj[c]:
            indeg_c[nxt] -= 1
            if indeg_c[nxt] == 0:
                q.append(nxt)
    assert len(comp_order_desc) == len(active_cids)

    col = [None] * len(edges)
    is_pin_ext = lambda w: (is_pin[w] if w < n else False)

    for cid in comp_order_desc:
        lids = by_comp[cid]
        comp_edges = []
        ldeg = defaultdict(int)
        for lid in lids:
            u, v, s, o = l_edges[lid]
            eff_sym = True if o in mono else s
            comp_edges.append((u, v, eff_sym, o, False))
            ldeg[u] += 1
            ldeg[v] += 1

        for w, d in ldeg.items():
            if is_pin[w]:
                assert d == 2

        odd = sorted(w for w, d in ldeg.items() if d % 2 == 1)
        sym_cnt = sum(1 for e in comp_edges if e[2])
        pin_cnt = sum(1 for w in ldeg if is_pin[w])
        if odd:
            for w in odd:
                comp_edges.append((n, w, False, -1, True))
            start = n
        elif (sym_cnt + pin_cnt) % 2 == 1:
            cands = [w for w in ldeg if deg_G[w] < 4]
            assert cands
            start = min(cands)
        else:
            start = min(ldeg)

        adj = defaultdict(list)
        for i, (u, v, _es, _o, _vi) in enumerate(comp_edges):
            adj[u].append((v, i))
            adj[v].append((u, i))
        if trail_rng is not None:
            for w in adj:
                trail_rng.shuffle(adj[w])

        circ = euler_circuit(start, adj, len(comp_edges))
        assert len(circ) == len(comp_edges)

        def decode_trail(b0):
            assigns = pin_color_trail(circ, comp_edges, is_pin_ext, n, b0)
            tcol = {}
            for frm, to, eff_sym, owner, virt, cu, cv in assigns:
                if virt:
                    continue
                if len(back_nbrs[owner]) == 1:
                    y = to if frm == owner else frm
                    tcol[eidx[(owner, y)]] = 1 if cu else 0
                else:
                    tcol[eidx[(owner, frm)]] = 1 if cu else 0
                    tcol[eidx[(owner, to)]] = 1 if cv else 0
            return tcol

        tcol = decode_trail(False)
        px = pin_of_comp.get(cid)
        if px is not None:
            fwd_cols = [col[eidx[(px, z)]] for z in fwd_nbrs[px]]
            assert all(c is not None for c in fwd_cols)
            if deg_G[px] == 4:
                assert len(fwd_cols) == 2 and fwd_cols[0] == fwd_cols[1]
            if fwd_cols:
                y1 = back_nbrs[px][0]
                if tcol[eidx[(px, y1)]] == fwd_cols[0]:
                    tcol = decode_trail(True)
                    assert tcol[eidx[(px, y1)]] != fwd_cols[0]
        for k, v in tcol.items():
            col[k] = v

    assert all(c is not None for c in col)
    return col, mono, st


def check_theorem_b_invariants(n, edges, st, mono, col):
    rank = st["rank"]
    back_nbrs = st["back_nbrs"]
    eidx = {}
    for i, (u, v) in enumerate(edges):
        eidx[(u, v)] = i
        eidx[(v, u)] = i
    # 1. Sub-2-regularity
    deg_c = [[0, 0] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        deg_c[u][col[i]] += 1
        deg_c[v][col[i]] += 1
    assert all(d[0] <= 2 and d[1] <= 2 for d in deg_c)
    # 2. Bichromatic off M
    for x in range(n):
        if x not in mono and len(back_nbrs[x]) == 2:
            y1, y2 = back_nbrs[x]
            assert col[eidx[(x, y1)]] != col[eidx[(x, y2)]]
    # 3 & 4. Every monochromatic cycle has max-rank vertex in M, and c0 <= |M|
    c0, cycs = count_cycles(n, edges, col)
    for _c, _ce, cv in cycs:
        xmax = max(cv, key=lambda v: rank[v])
        assert xmax in mono
    assert c0 <= len(mono)
    return c0


def build_twinc4_clash():
    edges = normalize_edges(
        [
            (0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4),
            (5, 6), (5, 7), (6, 7), (5, 8), (6, 8), (5, 9), (6, 9),
            (2, 10), (7, 10), (2, 11), (7, 11),
        ]
    )
    return ("2x(K23+e)+TwinC4", 12, edges, list(range(12)))


def run_part8b_and_8c(rng):
    benches = get_13_benchmarks()
    bench_by_name = {nm: (nm, n, es) for nm, n, es in benches}

    bench_cases = []
    for nm, n, es in benches:
        for t in range(15):
            bench_cases.append((f"{nm}_ord{t}", n, es, random_2deg_order(n, es, rng)))

    k23_cases = []
    for i in range(500):
        n, es = gen_k23e(rng.randint(10, 24), rng, 0.0)
        k23_cases.append((f"k23e_max_{i}", n, es, random_2deg_order(n, es, rng)))

    nonmax_cases = []
    for i in range(500):
        n, es = gen_k23e(rng.randint(10, 24), rng, 0.25)
        nonmax_cases.append((f"nonmax_{i}", n, es, random_2deg_order(n, es, rng)))

    glued_cases = []
    for i in range(100):
        n, es = gen_glued(rng, bench_by_name)
        glued_cases.append((f"glued_{i}", n, es, random_2deg_order(n, es, rng)))

    rand_cases = []
    for i in range(500):
        mode = i % 3
        if mode == 0:
            n, es = gen_tight_2deg(rng.randint(8, 22), rng)
        elif mode == 1:
            n, es = make_dense_2deg(rng.randint(8, 24), rng)
        else:
            n, es = gen_twinc4_heavy_2deg(rng.randint(10, 24), rng)
        rand_cases.append((f"rand_{i}", n, es, random_2deg_order(n, es, rng)))

    clash_cases = [build_twinc4_clash()]

    suites_8b = [
        ("benchmarks_13x15", bench_cases),
        ("k23e_maximal_500", k23_cases),
        ("nonmax_500", nonmax_cases),
        ("glued_blocks_100", glued_cases),
        ("random_500", rand_cases),
        ("twinc4_clash_1", clash_cases),
    ]

    p8b = {}
    det_cache = {}
    for label, cases in suites_8b:
        ok = 0
        c0_hist = defaultdict(int)
        max_m = 0
        for idx, (nm, n, es, ord_) in enumerate(cases):
            col, mono, st = theorem_b_color(n, es, ord_, pin_mode="first", trail_rng=None)
            c0 = check_theorem_b_invariants(n, es, st, mono, col)
            ok += 1
            c0_hist[c0] += 1
            max_m = max(max_m, len(mono))
            det_cache[(label, idx)] = (col, mono, st, c0)
        total = len(cases)
        p8b[label] = {
            "total": total,
            "all_asserts_ok": ok,
            "c0_hist": dict(sorted(c0_hist.items())),
            "max_M": max_m,
            "immediate_2lf_count": c0_hist[0],
            "immediate_2lf_rate": round(c0_hist[0] / total, 4),
        }

    # Part 8C on benchmarks_13x15 (195), k23e_maximal_200, nonmax_200, glued_blocks_100
    suites_8c = [
        ("benchmarks_13x15", bench_cases),
        ("k23e_maximal_200", k23_cases[:200]),
        ("nonmax_200", nonmax_cases[:200]),
        ("glued_blocks_100", glued_cases),
    ]
    map_label = {
        "benchmarks_13x15": "benchmarks_13x15",
        "k23e_maximal_200": "k23e_maximal_500",
        "nonmax_200": "nonmax_500",
        "glued_blocks_100": "glued_blocks_100",
    }
    p8c = {}
    tr = random.Random(SEED + 77)
    for label, cases in suites_8c:
        orig_label = map_label[label]
        c0_pos = 0
        fixed_m_sat = 0
        fixed_m_unsat = 0
        rand_same_m_ok = 0
        rand_eplus_ok = 0
        rand_eplus_fail = 0
        kempe_ok = 0
        kempe_stuck = 0
        open_flips = 0
        closed_flips = 0
        flips_touch_M = 0
        flips_touch_cyc_xmax = 0
        tot_flips = 0
        for idx, (nm, n, es, ord_) in enumerate(cases):
            col, mono, st, c0 = det_cache[(orig_label, idx)]
            if c0 == 0:
                continue
            c0_pos += 1
            # 1. Fixed M SAT check
            sat_m, _ = solve_cascade_sat(n, es, st["back_nbrs"], mono)
            if sat_m:
                fixed_m_sat += 1
            else:
                fixed_m_unsat += 1
            # 2a. Random Euler trail on fixed M (up to 40 draws)
            ok_same = False
            for _ in range(40):
                c_s, m_s, _ = theorem_b_color(n, es, ord_, pin_mode="first", trail_rng=tr)
                if count_cycles(n, es, c_s)[0] == 0:
                    assert verify_2lf(n, es, c_s)[0]
                    ok_same = True
                    break
            if ok_same:
                rand_same_m_ok += 1
            # 2b. Random (upward E^+(K), Euler trail) (up to 40 draws)
            ok_ep = ok_same
            if not ok_ep:
                for _ in range(40):
                    c_e, m_e, _ = theorem_b_color(n, es, ord_, pin_mode="eplus_rand", trail_rng=tr)
                    check_theorem_b_invariants(n, es, st, m_e, c_e)
                    if count_cycles(n, es, c_e)[0] == 0:
                        assert verify_2lf(n, es, c_e)[0]
                        ok_ep = True
                        break
            if ok_ep:
                rand_eplus_ok += 1
            else:
                rand_eplus_fail += 1
            # 3. Kempe cycle-breaking from deterministic Theorem B coloring
            cur = col[:]
            rank = st["rank"]
            while True:
                c_now, cycs_now = count_cycles(n, es, cur)
                if c_now == 0:
                    assert verify_2lf(n, es, cur)[0]
                    kempe_ok += 1
                    break
                cyc_xmaxs = {max(cv, key=lambda v: rank[v]) for _cc, _ce, cv in cycs_now}
                (kind, _ln, _inter), el = find_reducing_flip(n, es, cur)
                if kind == "STUCK":
                    kempe_stuck += 1
                    break
                tot_flips += 1
                if "OPEN" in kind:
                    open_flips += 1
                else:
                    closed_flips += 1
                touched_verts = set()
                for e_id in el:
                    u0, v0 = es[e_id]
                    touched_verts.add(u0)
                    touched_verts.add(v0)
                if touched_verts & mono:
                    flips_touch_M += 1
                if touched_verts & cyc_xmaxs:
                    flips_touch_cyc_xmax += 1
                for e_id in el:
                    cur[e_id] ^= 1
        p8c[label] = {
            "total": len(cases),
            "c0_pos": c0_pos,
            "fixed_M_sat": fixed_m_sat,
            "fixed_M_unsat": fixed_m_unsat,
            "rand_same_M_zero_ok": rand_same_m_ok,
            "rand_eplus_zero_ok": rand_eplus_ok,
            "rand_eplus_fail": rand_eplus_fail,
            "kempe_ok": kempe_ok,
            "kempe_stuck": kempe_stuck,
            "open_flips": open_flips,
            "closed_flips": closed_flips,
            "total_flips": tot_flips,
            "flips_touch_M": flips_touch_M,
            "flips_touch_cyc_xmax": flips_touch_cyc_xmax,
            "frac_flips_touch_M": round(flips_touch_M / tot_flips, 4) if tot_flips else 0.0,
            "frac_flips_touch_cyc_xmax": round(flips_touch_cyc_xmax / tot_flips, 4) if tot_flips else 0.0,
        }

    return p8b, p8c


def main():
    t0 = time.time()
    rng = random.Random(SEED)

    p8a = run_part8a(rng)
    t1 = time.time()

    p8b, p8c = run_part8b_and_8c(rng)
    t2 = time.time()

    out = {
        "seed": SEED,
        "runtime_sec": round(t2 - t0, 3),
        "phase_timings_sec": {
            "part8a_q_refutation": round(t1 - t0, 3),
            "part8b_8c_pin_forest": round(t2 - t1, 3),
        },
        "part8a_q_refutation": p8a,
        "part8b_theorem_b_pin_forest": p8b,
        "part8c_cycle_gap_diagnosis": p8c,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print("Part 8A benchmarks:", [(b["name"], b["valid_orientations"], b["no_bad_orientations"], b["min_bad"]) for b in p8a["small_benchmarks"]])
    print("Part 8A random:", {k: v for k, v in p8a["random_small_delta4"].items() if k != "witnesses"})
    for k, v in p8b.items():
        print("8B", k, v)
    for k, v in p8c.items():
        print("8C", k, v)
    print(f"Wrote {OUT_PATH} cleanly in {out['runtime_sec']}s")


if __name__ == "__main__":
    main()
