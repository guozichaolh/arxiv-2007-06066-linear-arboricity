import json
import os
import random
import sys
import time
from collections import defaultdict, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, "E:/oma/pylibs")

from pysat.solvers import Cadical195

from exp_phase2_gates import graph_degrees
from exp_phase4_kempe_and_parity import (
    count_cycles,
    find_reducing_flip,
    gen_tight_2deg,
    sub2reg_base_clauses,
)
from exp_phase5_proof_mechanisms import make_dense_2deg
from exp_phase6_l_cascade import (
    gen_twinc4_heavy_2deg,
    get_13_benchmarks,
    random_2deg_order,
    solve_cascade_sat,
)
from exp_phase7_full_attack import (
    apply_pin,
    current_bad,
    eplus_candidates,
    euler_circuit,
    gen_glued,
    gen_k23e,
    make_state,
)
from exp_phase8_pin_forest import (
    build_twinc4_clash,
    check_theorem_b_invariants,
    exhaust_nobad_orientations,
    pin_color_trail,
    theorem_b_color,
)
from sat_2lf import is_2_degenerate, normalize_edges, verify_2lf

OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase9_cycle_proof.json",
)
PHASE8_JSON = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase8_pin_forest.json",
)

SEED = 202609066


def deg2_nonadj_first_order(n: int, edges: list[tuple[int, int]]) -> list[int]:
    """Canonical min-degree peel order: lowest active deg first, preferring deg-2 non-adjacent pairs."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    rem = set(range(n))
    peel = []
    while rem:
        cands = []
        for v in rem:
            nbrs = [u for u in adj[v] if u in rem]
            d = len(nbrs)
            if d <= 2:
                adj_pair = 1 if (d == 2 and nbrs[1] in adj[nbrs[0]]) else 0
                cands.append((d, adj_pair, v))
        assert cands, "Graph is not 2-degenerate"
        _, _, v = min(cands)
        peel.append(v)
        rem.remove(v)
    return peel[::-1]


def upward_eplus_candidates(st, cid: int, mono: set[int]) -> list[int]:
    """Upward candidates in E^+(K): deg < 4, or target comp non-BAD, or target comp_max_rank > cid."""
    rank = st["rank"]
    deg_G = st["deg_G"]
    comp_id = st["comp_id"]
    all_deg4 = st["all_deg4"]
    comp_max_v = st["comp_max_v"]
    raw = eplus_candidates(st, cid, mono)
    return [
        x
        for x in raw
        if (
            deg_G[x] < 4
            or not all_deg4[comp_id[x]]
            or rank[comp_max_v[comp_id[x]]] > rank[comp_max_v[cid]]
        )
    ]


def build_pin_forest_smart(n: int, edges: list[tuple[int, int]], order: list[int], mode: str = "first"):
    """Pin-forest solver with 'first' or 'smart_eplus' deterministic pin selection."""
    st = make_state(n, edges, order)
    rank = st["rank"]
    deg_G = st["deg_G"]
    back_nbrs = st["back_nbrs"]
    fwd_nbrs = st["fwd_nbrs"]
    l_edges = st["l_edges"]
    comp_id = st["comp_id"]
    comps = st["comps"]
    all_deg4 = st["all_deg4"]
    parity = list(st["init_parity"])

    adj_set = [set() for _ in range(n)]
    for u, v in edges:
        adj_set[u].add(v)
        adj_set[v].add(u)

    mono = set()
    pin_of_comp = {}
    is_pin = [False] * n

    comp_order_asc = sorted(range(len(comps)), key=lambda c: rank[st["comp_max_v"][c]])
    for cid in comp_order_asc:
        if all_deg4[cid] and parity[cid] == 1:
            if mode == "first":
                w_star = st["comp_max_v"][cid]
                cands = list(fwd_nbrs[w_star])
                assert len(cands) >= 2
                x = cands[0]
            elif mode == "smart_eplus":
                cands = upward_eplus_candidates(st, cid, mono)
                assert cands
                def smart_key(cand: int):
                    y1, y2 = back_nbrs[cand]
                    y_edge = 1 if (y2 in adj_set[y1]) else 0
                    is_d4 = 1 if deg_G[cand] == 4 else 0
                    comm_low = sum(
                        1
                        for z in (adj_set[y1] & adj_set[y2])
                        if rank[z] < rank[y1] and rank[z] < rank[y2]
                    )
                    return (y_edge, is_d4, comm_low, rank[cand])

                cands.sort(key=smart_key)
                x = cands[0]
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

    for cid in range(len(comps)):
        assert not (all_deg4[cid] and parity[cid] == 1)

    by_comp = defaultdict(list)
    for lid, (u, v, s, o) in enumerate(l_edges):
        by_comp[comp_id[u]].append(lid)

    eidx = {}
    for i, (u, v) in enumerate(edges):
        eidx[(u, v)] = i
        eidx[(v, u)] = i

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

        odd = sorted(w for w, d in ldeg.items() if d % 2 == 1)
        sym_cnt = sum(1 for e in comp_edges if e[2])
        pin_cnt = sum(1 for w in ldeg if is_pin[w])
        if odd:
            for w in odd:
                comp_edges.append((n, w, False, -1, True))
            start = n
        elif (sym_cnt + pin_cnt) % 2 == 1:
            cands_s = [w for w in ldeg if deg_G[w] < 4]
            assert cands_s
            start = min(cands_s)
        else:
            start = min(ldeg)

        adj = defaultdict(list)
        for i, (u, v, _es, _o, _vi) in enumerate(comp_edges):
            adj[u].append((v, i))
            adj[v].append((u, i))
        circ = euler_circuit(start, adj, len(comp_edges))
        assert len(circ) == len(comp_edges)

        def decode_trail(b0: bool):
            assigns = pin_color_trail(circ, comp_edges, is_pin_ext, n, b0)
            tcol = {}
            for frm, to, _eff_sym, owner, virt, cu, cv in assigns:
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
            if fwd_cols:
                y1 = back_nbrs[px][0]
                if tcol[eidx[(px, y1)]] == fwd_cols[0]:
                    tcol = decode_trail(True)
                    assert tcol[eidx[(px, y1)]] != fwd_cols[0]
        for k, val in tcol.items():
            col[k] = val

    assert all(c is not None for c in col)
    c0 = check_theorem_b_invariants(n, edges, st, mono, col)
    return col, mono, st, c0


def build_phase8c_suites():
    """Exact Phase 8B/8C suite cases using Phase 8 seed (202608066) for direct continuity."""
    r8 = random.Random(202608066)
    benches = get_13_benchmarks()
    bench_by_name = {nm: (nm, n, es) for nm, n, es in benches}

    # Consume Part 8A random calls first? No, get cases independently; wait: Phase 8 ran part8a then part8b!
    # Replicating exact suite construction from exp_phase8_pin_forest is unnecessary if we generate deterministic
    # suites, EXCEPT replaying part8a's exact rng gives identical 195+200+200+100 suites AND the exact 16 zero_nobad witnesses!
    zero_nobad_wits = []
    tested8a = 0
    attempts8a = 0
    while tested8a < 200 and attempts8a < 1000:
        attempts8a += 1
        n_t = r8.randint(7, 11)
        n, es = gen_tight_2deg(n_t, r8) if (attempts8a % 2 == 0) else make_dense_2deg(n_t, r8)
        if len(es) > 19 or max(graph_degrees(n, es)) < 4:
            continue
        tested8a += 1
        res = exhaust_nobad_orientations(n, es, stop_on_first=True, leaf_cap=100000)
        if res["no_bad_orientations"] == 0 and not res["truncated"]:
            zero_nobad_wits.append((f"zero_nobad_{len(zero_nobad_wits)}", n, es))

    bench_cases = []
    for nm, n, es in benches:
        for t in range(15):
            bench_cases.append((f"{nm}_ord{t}", n, es, random_2deg_order(n, es, r8)))

    k23_cases = []
    for i in range(500):
        n, es = gen_k23e(r8.randint(10, 24), r8, 0.0)
        k23_cases.append((f"k23e_max_{i}", n, es, random_2deg_order(n, es, r8)))

    nonmax_cases = []
    for i in range(500):
        n, es = gen_k23e(r8.randint(10, 24), r8, 0.25)
        nonmax_cases.append((f"nonmax_{i}", n, es, random_2deg_order(n, es, r8)))

    glued_cases = []
    for i in range(100):
        n, es = gen_glued(r8, bench_by_name)
        glued_cases.append((f"glued_{i}", n, es, random_2deg_order(n, es, r8)))

    return (
        zero_nobad_wits,
        [
            ("benchmarks_13x15", bench_cases),
            ("k23e_maximal_200", k23_cases[:200]),
            ("nonmax_200", nonmax_cases[:200]),
            ("glued_blocks_100", glued_cases),
        ],
        benches,
        bench_by_name,
    )


def run_part9a(suites_8c):
    """Part 9A: Anatomy of c0 > 0 cycles and smart_eplus / canonical order comparison."""
    cycle_stats = {
        "total_c0_pos_states": 0,
        "total_cycles": 0,
        "len_hist": defaultdict(int),
        "y1y2_edge_hist": defaultdict(int),
        "diamond_hist": defaultdict(int),
        "deg_xmax_hist": defaultdict(int),
        "inter_M_hist": defaultdict(int),
    }
    smallest_unsat = []
    det_states = {}

    for label, cases in suites_8c:
        for idx, (nm, n, es, ord_) in enumerate(cases):
            col, mono, st, c0 = build_pin_forest_smart(n, es, ord_, mode="first")
            det_states[(label, idx)] = (col, mono, st, c0)
            if c0 == 0:
                continue
            cycle_stats["total_c0_pos_states"] += 1
            adj_set = [set() for _ in range(n)]
            for u, v in es:
                adj_set[u].add(v)
                adj_set[v].add(u)
            rank = st["rank"]
            back_nbrs = st["back_nbrs"]
            deg_G = st["deg_G"]

            _, cycs = count_cycles(n, es, col)
            for _cc, _ce, cv in cycs:
                cycle_stats["total_cycles"] += 1
                cycle_stats["len_hist"][len(cv)] += 1
                xmax = max(cv, key=lambda v: rank[v])
                assert xmax in mono and len(back_nbrs[xmax]) == 2
                y1, y2 = back_nbrs[xmax]
                has_y_edge = y2 in adj_set[y1]
                has_diamond = any(
                    z in adj_set[y2] and rank[z] < rank[y1] and rank[z] < rank[y2]
                    for z in adj_set[y1]
                )
                cycle_stats["y1y2_edge_hist"][str(has_y_edge)] += 1
                cycle_stats["diamond_hist"][str(has_diamond)] += 1
                cycle_stats["deg_xmax_hist"][deg_G[xmax]] += 1
                cycle_stats["inter_M_hist"][sum(1 for v in cv if v in mono)] += 1

            sat_m, _ = solve_cascade_sat(n, es, back_nbrs, mono)
            if not sat_m:
                cinfo = []
                for cc, _ce, cv in cycs:
                    xm = max(cv, key=lambda v: rank[v])
                    cinfo.append(
                        {
                            "color": cc,
                            "xmax": xm,
                            "back_nbrs_xmax": list(back_nbrs[xm]),
                            "cycle_verts": sorted(cv),
                        }
                    )
                smallest_unsat.append(
                    {
                        "suite": label,
                        "name": nm,
                        "n": n,
                        "m": len(es),
                        "c0": c0,
                        "M": sorted(mono),
                        "cycles": cinfo,
                    }
                )

    smallest_unsat.sort(key=lambda d: (d["n"], d["m"], d["name"]))

    modes = [
        ("randOrd_first", False, "first"),
        ("randOrd_smartEplus", False, "smart_eplus"),
        ("deg2Nonadj_first", True, "first"),
        ("deg2Nonadj_smartEplus", True, "smart_eplus"),
    ]
    mode_results = {}
    for mname, use_canon, pmode in modes:
        suite_out = {}
        for label, cases in suites_8c:
            c0_hist = defaultdict(int)
            unsat_cnt = 0
            canon_cache = {}
            for nm, n, es, ord_ in cases:
                if use_canon:
                    key = (n, tuple(es))
                    if key not in canon_cache:
                        canon_cache[key] = deg2_nonadj_first_order(n, es)
                    use_ord = canon_cache[key]
                else:
                    use_ord = ord_
                _col, mono, st, c0 = build_pin_forest_smart(n, es, use_ord, mode=pmode)
                c0_hist[c0] += 1
                if c0 > 0:
                    sat_m, _ = solve_cascade_sat(n, es, st["back_nbrs"], mono)
                    if not sat_m:
                        unsat_cnt += 1
            tot = len(cases)
            suite_out[label] = {
                "total": tot,
                "c0_hist": dict(sorted(c0_hist.items())),
                "immediate_2lf": c0_hist[0],
                "immediate_2lf_rate": round(c0_hist[0] / tot, 4),
                "fixed_M_unsat": unsat_cnt,
            }
        mode_results[mname] = suite_out

    return (
        {
            "cycle_anatomy": {
                "total_c0_pos_states": cycle_stats["total_c0_pos_states"],
                "total_cycles": cycle_stats["total_cycles"],
                "len_hist": dict(sorted(cycle_stats["len_hist"].items())),
                "y1y2_edge_hist": dict(cycle_stats["y1y2_edge_hist"]),
                "diamond_hist": dict(cycle_stats["diamond_hist"]),
                "deg_xmax_hist": dict(sorted(cycle_stats["deg_xmax_hist"].items())),
                "inter_M_hist": dict(sorted(cycle_stats["inter_M_hist"].items())),
            },
            "top3_smallest_fixed_M_unsat": smallest_unsat[:3],
            "pin_order_modes": mode_results,
        },
        det_states,
    )


def upward_eplus_backtrack_sat(n: int, edges: list[tuple[int, int]], order: list[int], max_dfs_nodes: int = 2000):
    """Exact backtracking over upward E^+(K) choices checking solve_cascade_sat."""
    st = make_state(n, edges, order)
    init_bads = current_bad(st, st["init_parity"])
    if not init_bads:
        sat0, _ = solve_cascade_sat(n, edges, st["back_nbrs"], set())
        assert sat0
        return "SAT_NOBAD", 0

    adj_set = [set() for _ in range(n)]
    for u, v in edges:
        adj_set[u].add(v)
        adj_set[v].add(u)
    rank = st["rank"]
    deg_G = st["deg_G"]
    back_nbrs = st["back_nbrs"]

    def sorted_upward(cid: int, mono_set: set[int]) -> list[int]:
        cands = upward_eplus_candidates(st, cid, mono_set)
        def key_fn(cand: int):
            y1, y2 = back_nbrs[cand]
            y_edge = 1 if (y2 in adj_set[y1]) else 0
            is_d4 = 1 if deg_G[cand] == 4 else 0
            comm_low = sum(
                1
                for z in (adj_set[y1] & adj_set[y2])
                if rank[z] < rank[y1] and rank[z] < rank[y2]
            )
            return (y_edge, is_d4, comm_low, rank[cand])
        cands.sort(key=key_fn)
        return cands

    # Try greedy smart first
    p_g = list(st["init_parity"])
    m_g = set()
    ok_g = True
    while True:
        bads = current_bad(st, p_g)
        if not bads:
            break
        cs = sorted_upward(bads[0], m_g)
        if not cs:
            ok_g = False
            break
        x = cs[0]
        m_g.add(x)
        p_g = apply_pin(st, p_g, bads[0], x)
    if ok_g:
        sat_g, _ = solve_cascade_sat(n, edges, back_nbrs, m_g)
        if sat_g:
            return "SAT_OK", 1

    visited = [0]
    hit_cap = [False]

    def dfs(parity, mono_fs):
        if visited[0] >= max_dfs_nodes:
            hit_cap[0] = True
            return False
        visited[0] += 1
        bads = current_bad(st, parity)
        if not bads:
            sat, _ = solve_cascade_sat(n, edges, back_nbrs, set(mono_fs))
            return sat
        cid = bads[0]
        for x in sorted_upward(cid, set(mono_fs)):
            if dfs(apply_pin(st, parity, cid, x), mono_fs | {x}):
                return True
        return False

    if dfs(st["init_parity"], frozenset()):
        return "SAT_OK", visited[0]
    if hit_cap[0]:
        return "CAPPED", visited[0]
    return "ALL_UNSAT", visited[0]


def gen_adversarial_glued_graphs(rng: random.Random, bench_by_name, count: int = 100):
    out = []
    for i in range(count):
        kind = i % 3
        if kind == 0:
            n, es = gen_glued(rng, bench_by_name)
        elif kind == 1:
            n, es = gen_k23e(rng.randint(12, 24), rng, 0.0)
        else:
            n, es = gen_twinc4_heavy_2deg(rng.randint(12, 24), rng)
        out.append((f"adv_{i}", n, es))
    return out


def run_part9b(rng, zero_nobad_wits, suites_8c, benches, bench_by_name):
    """Part 9B: Adversarial stress-test of upward E^+(K) pin-forest existence."""
    graph_pools = []
    for nm, n, es in zero_nobad_wits:
        graph_pools.append(("zero_nobad_16", nm, n, es, random_2deg_order(n, es, rng)))
    for nm, n, es in benches:
        if nm in ("G?rfeg", "I?Bed`gx?", "I?BcrbgZ?"):
            for t in range(3):
                graph_pools.append(("hard_bench", f"{nm}_r{t}", n, es, random_2deg_order(n, es, rng)))
            graph_pools.append(("hard_bench", f"{nm}_canon", n, es, deg2_nonadj_first_order(n, es)))

    glued_8c = [c for lbl, cs in suites_8c if lbl == "glued_blocks_100" for c in cs]
    for nm, n, es, ord_ in glued_8c:
        graph_pools.append(("glued_blocks_100", nm, n, es, ord_))

    _cnm, cn, ces, cord = build_twinc4_clash()
    graph_pools.append(("twinc4_clash", "twinc4_clash_ord", cn, ces, cord))
    graph_pools.append(("twinc4_clash", "twinc4_clash_canon", cn, ces, deg2_nonadj_first_order(cn, ces)))

    adv_100 = gen_adversarial_glued_graphs(rng, bench_by_name, 100)
    for nm, n, es in adv_100:
        graph_pools.append(("adversarial_100_2ord", f"{nm}_rand", n, es, random_2deg_order(n, es, rng)))
        graph_pools.append(("adversarial_100_2ord", f"{nm}_canon", n, es, deg2_nonadj_first_order(n, es)))

    stats = defaultdict(lambda: {"sat_ok": 0, "all_unsat": 0, "capped": 0, "runs": 0})
    unsat_witnesses = []
    for grp, nm, n, es, ord_ in graph_pools:
        status, nodes = upward_eplus_backtrack_sat(n, es, ord_, max_dfs_nodes=2000)
        stats[grp]["runs"] += 1
        if status.startswith("SAT"):
            stats[grp]["sat_ok"] += 1
        elif status == "ALL_UNSAT":
            stats[grp]["all_unsat"] += 1
            if len(unsat_witnesses) < 3:
                unsat_witnesses.append({"group": grp, "name": nm, "n": n, "m": len(es), "nodes": nodes, "edges": es, "order": ord_})
        else:
            stats[grp]["capped"] += 1

    return {
        "by_group": dict(stats),
        "total_runs": sum(v["runs"] for v in stats.values()),
        "total_sat_ok": sum(v["sat_ok"] for v in stats.values()),
        "total_all_unsat": sum(v["all_unsat"] for v in stats.values()),
        "total_capped": sum(v["capped"] for v in stats.values()),
        "all_unsat_witnesses": unsat_witnesses,
    }


def find_restricted_open_flip(
    n: int,
    edges: list[tuple[int, int]],
    col: list[int],
    mode: str,
    rank: list[int],
    back_nbrs: list[list[int]],
    allowed_cyc_edges: set[int] | None = None,
    max_len: int = 24,
    max_checks: int = 30000,
):
    """Find simple OPEN reducing path under mode in {'XMAX_1EDGE_OPEN', 'ANY_1EDGE_OPEN', 'ANY_OPEN'}."""
    c0, cycs = count_cycles(n, edges, col)
    if c0 == 0:
        return True, 0, None

    adj = [[[], []] for _ in range(n)]
    deg = [[0, 0] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        c = col[i]
        adj[u][c].append((v, i))
        adj[v][c].append((u, i))
        deg[u][c] += 1
        deg[v][c] += 1

    cyc_edges = set()
    xmax_cyc_edges = set()
    for _cc, ce, cv in cycs:
        cyc_edges |= ce
        xm = max(cv, key=lambda v: rank[v])
        bset = set(back_nbrs[xm])
        for ei in ce:
            u0, v0 = edges[ei]
            if (u0 == xm and v0 in bset) or (v0 == xm and u0 in bset):
                xmax_cyc_edges.add(ei)

    if allowed_cyc_edges is not None:
        req_edges = allowed_cyc_edges
    elif mode == "XMAX_1EDGE_OPEN":
        req_edges = xmax_cyc_edges
    else:
        req_edges = cyc_edges

    one_edge_only = mode in ("XMAX_1EDGE_OPEN", "ANY_1EDGE_OPEN") or (allowed_cyc_edges is not None)

    def check(elist):
        nc = col[:]
        for e in elist:
            nc[e] ^= 1
        return count_cycles(n, edges, nc)[0] < c0

    checked = 0
    starts = [(s, cf) for s in range(n) for cf in (0, 1) if deg[s][1 - cf] <= 1 and adj[s][cf]]

    # Short BFS <= 9 first
    q = deque()
    for s, cf in starts:
        q.append((s, cf, [], frozenset(), frozenset([s]), 0, 0, s))
    while q and checked < max_checks:
        u, nc, elist, ue, vv, cyc_cnt, req_cnt, s = q.popleft()
        for v, ei in adj[u][nc]:
            if ei in ue or v in vv:
                continue
            is_c = 1 if ei in cyc_edges else 0
            is_r = 1 if ei in req_edges else 0
            ncyc = cyc_cnt + is_c
            nreq = req_cnt + is_r
            if one_edge_only and (ncyc > 1 or (is_c == 1 and is_r == 0)):
                continue
            nel = elist + [ei]
            ok_hit = (nreq == 1 and ncyc == 1) if one_edge_only else (nreq >= 1)
            if ok_hit and deg[v][1 - nc] <= 1:
                checked += 1
                if check(nel):
                    return True, len(nel), nel
            if len(nel) < min(9, max_len):
                q.append((v, 1 - nc, nel, ue | {ei}, vv | {v}, ncyc, nreq, s))

    # Iterative deepening DFS up to max_len
    for dcap in [d for d in (14, 20, max_len) if d <= max_len]:
        for s, cf in starts:
            stack = [(s, cf, [], set(), {s}, 0, 0)]
            while stack and checked < max_checks:
                u, nc, elist, ue, vv, cyc_cnt, req_cnt = stack.pop()
                for v, ei in adj[u][nc]:
                    if ei in ue or v in vv:
                        continue
                    is_c = 1 if ei in cyc_edges else 0
                    is_r = 1 if ei in req_edges else 0
                    ncyc = cyc_cnt + is_c
                    nreq = req_cnt + is_r
                    if one_edge_only and (ncyc > 1 or (is_c == 1 and is_r == 0)):
                        continue
                    nel = elist + [ei]
                    ok_hit = (nreq == 1 and ncyc == 1) if one_edge_only else (nreq >= 1)
                    if ok_hit and deg[v][1 - nc] <= 1:
                        checked += 1
                        if check(nel):
                            return True, len(nel), nel
                    if len(nel) < dcap:
                        stack.append((v, 1 - nc, nel, ue | {ei}, vv | {v}, ncyc, nreq))

    return False, 0, None


def run_part9c(suites_8c, det_states):
    """Part 9C: Restricted Kempe move classes from all Phase 8 c0 > 0 states."""
    move_classes = ["XMAX_1EDGE_OPEN", "ANY_1EDGE_OPEN", "ANY_OPEN", "ANY_OPEN_OR_CLOSED"]
    res = {}
    for label, cases in suites_8c:
        suite_res = {}
        c0_pos_cnt = sum(1 for idx in range(len(cases)) if det_states[(label, idx)][3] > 0)
        for mcls in move_classes:
            ok_cnt = 0
            stuck_cnt = 0
            max_plen = 0
            max_steps = 0
            for idx, (_nm, n, es, _ord) in enumerate(cases):
                col, _mono, st, c0 = det_states[(label, idx)]
                if c0 == 0:
                    continue
                cur = col[:]
                steps = 0
                while True:
                    c_now, _ = count_cycles(n, es, cur)
                    if c_now == 0:
                        assert verify_2lf(n, es, cur)[0]
                        ok_cnt += 1
                        max_steps = max(max_steps, steps)
                        break
                    if mcls == "ANY_OPEN_OR_CLOSED":
                        (kind, pln, _inter), el = find_reducing_flip(n, es, cur)
                        found = kind != "STUCK"
                    else:
                        found, pln, el = find_restricted_open_flip(
                            n, es, cur, mcls, st["rank"], st["back_nbrs"]
                        )
                    if not found:
                        stuck_cnt += 1
                        break
                    steps += 1
                    max_plen = max(max_plen, pln)
                    for e_id in el:
                        cur[e_id] ^= 1
            suite_res[mcls] = {
                "c0_pos": c0_pos_cnt,
                "ok": ok_cnt,
                "stuck": stuck_cnt,
                "max_path_len": max_plen,
                "max_steps": max_steps,
            }
        res[label] = suite_res
    return res


def find_short_paths_in_graph(n: int, edges_sub: list[tuple[int, int]], u: int, w: int, max_paths: int = 8):
    """Find up to max_paths simple paths u -> w in edges_sub via BFS of path lists."""
    adj = [[] for _ in range(n)]
    eidx = {}
    for i, (a, b) in enumerate(edges_sub):
        adj[a].append((b, i))
        adj[b].append((a, i))
        eidx[(a, b)] = i
        eidx[(b, a)] = i
    found = []
    q = deque([(u, [], {u})])
    while q and len(found) < max_paths:
        x, elist, vis = q.popleft()
        if len(elist) >= 8:
            continue
        for y, ei in adj[x]:
            if y in vis:
                continue
            nel = elist + [ei]
            if y == w:
                found.append(nel)
                if len(found) >= max_paths:
                    break
            else:
                q.append((y, nel, vis | {y}))
    return found


def is_i1_obstructed_gv(n: int, edges_sub: list[tuple[int, int]], col_sub: list[int], u: int, w: int):
    """Return (True, gap_color) iff gap_u == gap_w == c and u, w are in same c-component of edges_sub."""
    deg = [[0, 0] for _ in range(n)]
    adj_c = [[[] for _ in range(n)], [[] for _ in range(n)]]
    for i, (a, b) in enumerate(edges_sub):
        c = col_sub[i]
        deg[a][c] += 1
        deg[b][c] += 1
        adj_c[c][a].append(b)
        adj_c[c][b].append(a)
    gap_u = 0 if deg[u][0] == 1 else (1 if deg[u][1] == 1 else -1)
    gap_w = 0 if deg[w][0] == 1 else (1 if deg[w][1] == 1 else -1)
    if gap_u < 0 or gap_u != gap_w:
        return False, -1
    c = gap_u
    vis = {u}
    q = deque([u])
    while q:
        x = q.popleft()
        if x == w:
            return True, c
        for y in adj_c[c][x]:
            if y not in vis:
                vis.add(y)
                q.append(y)
    return False, -1


def sample_i1_obstructed_col_in_gv(n: int, edges_sub: list[tuple[int, int]], u: int, w: int):
    """Find a 2-LF of G - v where u and w are endpoints of the same monochromatic path (gap c=0)."""
    base_clauses, m_sub = sub2reg_base_clauses(n, edges_sub)
    u_inc = [i + 1 for i, (a, b) in enumerate(edges_sub) if a == u or b == u]
    w_inc = [i + 1 for i, (a, b) in enumerate(edges_sub) if a == w or b == w]
    assert len(u_inc) == 3 and len(w_inc) == 3
    # Force deg_1(u) >= 2 (so gap_u = 0) and deg_1(w) >= 2 (so gap_w = 0)
    gap0_clauses = [
        [u_inc[0], u_inc[1]],
        [u_inc[0], u_inc[2]],
        [u_inc[1], u_inc[2]],
        [w_inc[0], w_inc[1]],
        [w_inc[0], w_inc[2]],
        [w_inc[1], w_inc[2]],
    ]
    short_paths = find_short_paths_in_graph(n, edges_sub, u, w, max_paths=8)
    with Cadical195(bootstrap_with=base_clauses + gap0_clauses) as sol:
        for sp in short_paths:
            assump = [-(ei + 1) for ei in sp]
            for _ in range(30):
                if not sol.solve(assumptions=assump):
                    break
                mod = sol.get_model()
                col_sub = [1 if mod[i] > 0 else 0 for i in range(m_sub)]
                c0, cycs = count_cycles(n, edges_sub, col_sub)
                if c0 > 0:
                    for cc, ce, _ in cycs:
                        sol.add_clause([-(e + 1) if cc == 1 else (e + 1) for e in ce])
                    continue
                ok, _c = is_i1_obstructed_gv(n, edges_sub, col_sub, u, w)
                if ok:
                    assert verify_2lf(n, edges_sub, col_sub)[0]
                    return col_sub
                sol.add_clause([-(i + 1) if col_sub[i] else (i + 1) for i in range(m_sub)])
        # General fallback without fixed short path
        for _ in range(40):
            if not sol.solve():
                break
            mod = sol.get_model()
            col_sub = [1 if mod[i] > 0 else 0 for i in range(m_sub)]
            c0, cycs = count_cycles(n, edges_sub, col_sub)
            if c0 > 0:
                for cc, ce, _ in cycs:
                    sol.add_clause([-(e + 1) if cc == 1 else (e + 1) for e in ce])
                continue
            ok, _c = is_i1_obstructed_gv(n, edges_sub, col_sub, u, w)
            if ok:
                assert verify_2lf(n, edges_sub, col_sub)[0]
                return col_sub
            sol.add_clause([-(i + 1) if col_sub[i] else (i + 1) for i in range(m_sub)])
    return None


def flip_from_u_or_w_in_gv(
    n: int,
    edges: list[tuple[int, int]],
    edges_sub: list[tuple[int, int]],
    eidx_sub_to_full: list[int],
    v_deg2: int,
    eid_vu: int,
    eid_vw: int,
    col_sub: list[int],
    u: int,
    w: int,
    gap_c: int,
    allow_trail: bool = False,
    max_len: int = 24,
    max_checks: int = 20000,
):
    """Try simple OPEN path (or trail) from u or w starting with (1-gap_c) that extends validly to G."""
    adj = [[[], []] for _ in range(n)]
    deg = [[0, 0] for _ in range(n)]
    for i, (a, b) in enumerate(edges_sub):
        c = col_sub[i]
        adj[a][c].append((b, i))
        adj[b][c].append((a, i))
        deg[a][c] += 1
        deg[b][c] += 1

    start_col = 1 - gap_c

    def works_full(nel):
        nc_sub = col_sub[:]
        for e in nel:
            nc_sub[e] ^= 1
        if count_cycles(n, edges_sub, nc_sub)[0] != 0:
            return False
        if not verify_2lf(n, edges_sub, nc_sub)[0]:
            return False
        full_col = [0] * len(edges)
        for si, fi in enumerate(eidx_sub_to_full):
            full_col[fi] = nc_sub[si]
        for cu in (0, 1):
            for cw in (0, 1):
                full_col[eid_vu] = cu
                full_col[eid_vw] = cw
                if verify_2lf(n, edges, full_col)[0]:
                    return True
        return False

    checked = 0
    if not allow_trail:
        q = deque([(st_v, start_col, [], frozenset(), frozenset([st_v]), st_v) for st_v in (u, w)])
        while q and checked < max_checks:
            x, nc, elist, ue, vv, s = q.popleft()
            for y, ei in adj[x][nc]:
                if ei in ue or y in vv:
                    continue
                nel = elist + [ei]
                if deg[y][1 - nc] <= 1:
                    checked += 1
                    if works_full(nel):
                        return True, len(nel)
                if len(nel) < min(9, max_len):
                    q.append((y, 1 - nc, nel, ue | {ei}, vv | {y}, s))

    for dcap in [d for d in (14, 20, max_len) if d <= max_len]:
        for st_v in (u, w):
            stack = [(st_v, start_col, [], set(), {st_v: 1})]
            while stack and checked < max_checks:
                x, nc, elist, ue, vv = stack.pop()
                for y, ei in adj[x][nc]:
                    if ei in ue or y == st_v:
                        continue
                    if not allow_trail and y in vv:
                        continue
                    if allow_trail and vv.get(y, 0) >= 2:
                        continue
                    nel = elist + [ei]
                    if deg[y][1 - nc] <= 1:
                        checked += 1
                        if works_full(nel):
                            return True, len(nel)
                    if len(nel) < dcap:
                        nvv = dict(vv)
                        nvv[y] = nvv.get(y, 0) + 1
                        stack.append((y, 1 - nc, nel, ue | {ei}, nvv))
    return False, 0


def run_part9d(rng, benches, bench_by_name):
    """Part 9D: 100 graphs with deg(v)=2, deg(u)=deg(w)=4 and I1 obstruction check on G - v."""
    candidates = []
    seen = set()

    def try_add(nm, n, es):
        key = (n, tuple(es))
        if key in seen:
            return
        degs = graph_degrees(n, es)
        adj = [set() for _ in range(n)]
        for a, b in es:
            adj[a].add(b)
            adj[b].add(a)
        hard_v2 = [v for v in range(n) if degs[v] == 2 and all(degs[x] == 4 for x in adj[v])]
        if hard_v2:
            seen.add(key)
            candidates.append((nm, n, es, hard_v2, degs, adj))

    for nm, n, es in benches:
        try_add(nm, n, es)
    for i in range(40):
        n, es = gen_glued(rng, bench_by_name)
        try_add(f"glued_{i}", n, es)
    attempts = 0
    while len(candidates) < 100 and attempts < 800:
        attempts += 1
        m = attempts % 3
        if m == 0:
            n, es = gen_k23e(rng.randint(10, 22), rng, 0.0)
            try_add(f"k23e_{attempts}", n, es)
        elif m == 1:
            n, es = gen_k23e(rng.randint(10, 22), rng, 0.25)
            try_add(f"nonmax_{attempts}", n, es)
        else:
            n, es = gen_tight_2deg(rng.randint(9, 20), rng)
            try_add(f"tight_{attempts}", n, es)
    candidates = candidates[:100]

    obstructed_found = 0
    no_obstruction = 0
    simple_ok = 0
    trail_only_ok = 0
    trail_fail = 0
    v_edge_open_ok = 0
    v_edge_open_fail = 0
    max_simple_len = 0
    fail_examples = []

    for nm, n, es, hard_v2, _degs, adj in candidates:
        found_case = None
        for vt in hard_v2[:3]:
            u, w = sorted(adj[vt])
            edges_sub = []
            sub_to_full = []
            eid_vu = eid_vw = -1
            for fi, (a, b) in enumerate(es):
                if a == vt or b == vt:
                    other = b if a == vt else a
                    if other == u:
                        eid_vu = fi
                    else:
                        eid_vw = fi
                else:
                    edges_sub.append((a, b))
                    sub_to_full.append(fi)
            col_sub = sample_i1_obstructed_col_in_gv(n, edges_sub, u, w)
            if col_sub is not None:
                found_case = (vt, u, w, edges_sub, sub_to_full, eid_vu, eid_vw, col_sub)
                break

        if found_case is None:
            no_obstruction += 1
            continue

        obstructed_found += 1
        vt, u, w, edges_sub, sub_to_full, eid_vu, eid_vw, col_sub = found_case
        _, gap_c = is_i1_obstructed_gv(n, edges_sub, col_sub, u, w)

        sok, slen = flip_from_u_or_w_in_gv(
            n, es, edges_sub, sub_to_full, vt, eid_vu, eid_vw, col_sub, u, w, gap_c, allow_trail=False
        )
        if sok:
            simple_ok += 1
            max_simple_len = max(max_simple_len, slen)
        else:
            tok, _tlen = flip_from_u_or_w_in_gv(
                n, es, edges_sub, sub_to_full, vt, eid_vu, eid_vw, col_sub, u, w, gap_c, allow_trail=True
            )
            if tok:
                trail_only_ok += 1
            else:
                trail_fail += 1

        # Lift to G with vu, vw both colored gap_c -> c0 == 1 cycle through v
        full_col = [0] * len(es)
        for si, fi in enumerate(sub_to_full):
            full_col[fi] = col_sub[si]
        full_col[eid_vu] = gap_c
        full_col[eid_vw] = gap_c
        assert count_cycles(n, es, full_col)[0] == 1
        cur = full_col[:]
        vok, _vlen, vel = find_restricted_open_flip(
            n, es, cur, "ANY_1EDGE_OPEN", list(range(n)), [[] for _ in range(n)], allowed_cyc_edges={eid_vu, eid_vw}
        )
        if vok:
            for e_id in vel:
                cur[e_id] ^= 1
            assert verify_2lf(n, es, cur)[0]
            v_edge_open_ok += 1
        else:
            v_edge_open_fail += 1
            if len(fail_examples) < 3:
                fail_examples.append({"name": nm, "n": n, "vt": vt, "u": u, "w": w})

    return {
        "graphs_collected": len(candidates),
        "obstructed_found": obstructed_found,
        "no_obstruction_found": no_obstruction,
        "simple_i1_ok": simple_ok,
        "trail_only_i1_ok": trail_only_ok,
        "trail_i1_fail": trail_fail,
        "max_simple_i1_len": max_simple_len,
        "v_edge_1edge_open_ok": v_edge_open_ok,
        "v_edge_1edge_open_fail": v_edge_open_fail,
        "v_edge_fail_examples": fail_examples,
    }


def main():
    t0 = time.time()
    rng = random.Random(SEED)

    zero_nobad_wits, suites_8c, benches, bench_by_name = build_phase8c_suites()
    assert len(zero_nobad_wits) == 16, f"Expected 16 zero_nobad witnesses, got {len(zero_nobad_wits)}"
    t1 = time.time()

    p9a, det_states = run_part9a(suites_8c)
    t2 = time.time()

    p9b = run_part9b(rng, zero_nobad_wits, suites_8c, benches, bench_by_name)
    t3 = time.time()

    p9c = run_part9c(suites_8c, det_states)
    t4 = time.time()

    p9d = run_part9d(rng, benches, bench_by_name)
    t5 = time.time()

    out = {
        "seed": SEED,
        "runtime_sec": round(t5 - t0, 3),
        "phase_timings_sec": {
            "setup_suites_and_8a_16": round(t1 - t0, 3),
            "part9a_cycle_anatomy_and_modes": round(t2 - t1, 3),
            "part9b_upward_eplus_stress": round(t3 - t2, 3),
            "part9c_restricted_kempe": round(t4 - t3, 3),
            "part9d_i1_gap_flip": round(t5 - t4, 3),
        },
        "part9a": p9a,
        "part9b": p9b,
        "part9c": p9c,
        "part9d": p9d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print("9A anatomy:", p9a["cycle_anatomy"])
    print("9A modes:")
    for mname, sdict in p9a["pin_order_modes"].items():
        print(" ", mname, sdict)
    print("9B upward E+ stress:", {k: p9b[k] for k in ("total_runs", "total_sat_ok", "total_all_unsat", "total_capped", "by_group")})
    print("9C restricted Kempe:")
    for lbl, sres in p9c.items():
        print(" ", lbl, sres)
    print("9D I1 gap flip:", p9d)
    print(f"Wrote {OUT_PATH} cleanly in {out['runtime_sec']}s")


if __name__ == "__main__":
    main()
