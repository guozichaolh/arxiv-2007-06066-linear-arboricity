import json
import os
import random
import sys
import time
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, "E:/oma/pylibs")

from exp_phase2_gates import graph_degrees
from exp_phase6_l_cascade import (
    build_L_structure,
    get_13_benchmarks,
    random_2deg_order,
    solve_cascade_sat,
)
from exp_phase4_kempe_and_parity import gen_tight_2deg
from exp_phase5_proof_mechanisms import make_dense_2deg
from exp_phase6_l_cascade import gen_twinc4_heavy_2deg
from sat_2lf import is_2_degenerate, normalize_edges, verify_2lf

OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase7_full_attack.json",
)

SEED = 202607066


# ---------------------------------------------------------------- generators
def gen_k23e(n_target, rng, p_single=0.0):
    """K_{2,3}+e seed (a=0,b=1; c,d,e=2,3,4) grown by attaching vertices of back-degree 2 (or 1)."""
    edges = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (0, 1)]
    deg = [4, 4, 2, 2, 2]
    n = 5
    while n < n_target:
        low = [v for v in range(n) if deg[v] < 4]
        single = rng.random() < p_single
        if single:
            if len(low) < 1:
                break
            ys = [rng.choice(low)]
        else:
            if len(low) < 2:
                break
            ys = rng.sample(low, 2)
        for y in ys:
            edges.append((y, n))
            deg[y] += 1
        deg.append(len(ys))
        n += 1
    es = normalize_edges(edges)
    ok, _ = is_2_degenerate(n, es)
    degs = graph_degrees(n, es)
    assert ok and 3 <= max(degs) <= 4
    return n, es


def gen_glued(rng, bench_by_name):
    names = ["G?rfeg", "I?Bed`gx?"]
    for _ in range(200):
        k = rng.randint(2, 4)
        n = 0
        edges = []
        offs = []
        for _i in range(k):
            nm = rng.choice(names)
            _, bn, bes = bench_by_name[nm]
            offs.append((n, bn))
            edges += [(u + n, v + n) for u, v in bes]
            n += bn
        degs = [0] * n
        for u, v in edges:
            degs[u] += 1
            degs[v] += 1
        es_set = set(edges)
        good = True
        for i in range(1, k):
            cnt = rng.randint(1, 2)
            for _j in range(cnt):
                lo_a = [v for v in range(offs[i - 1][0], offs[i - 1][0] + offs[i - 1][1]) if degs[v] < 4]
                lo_b = [v for v in range(offs[i][0], offs[i][0] + offs[i][1]) if degs[v] < 4]
                if not lo_a or not lo_b:
                    good = False
                    break
                a = rng.choice(lo_a)
                b = rng.choice(lo_b)
                if (a, b) in es_set or (b, a) in es_set:
                    continue
                es_set.add((a, b))
                edges.append((a, b))
                degs[a] += 1
                degs[b] += 1
            if not good:
                break
        if not good:
            continue
        es = normalize_edges(edges)
        ok, _ = is_2_degenerate(n, es)
        degs = graph_degrees(n, es)
        if ok and 3 <= max(degs) <= 4:
            return n, es
    raise RuntimeError("gen_glued failed")


# ------------------------------------------------------------ Part 7A cascade
def make_state(n, edges, order):
    st = build_L_structure(n, edges, order)
    st["init_parity"] = [c % 2 for c in st["sym_counts"]]
    st["comp_max_v"] = [max(vs, key=lambda v: st["rank"][v]) for vs in st["comps"]]
    return st


def current_bad(st, parity):
    comps = st["comps"]
    bads = [cid for cid in range(len(comps)) if st["all_deg4"][cid] and parity[cid] == 1]
    bads.sort(key=lambda cid: st["rank"][st["comp_max_v"][cid]])
    return bads


def eplus_candidates(st, cid, mono):
    """E^+(K) = {x not in K : |back(x)| = 2, back(x) subset of K, x not pinned}, sorted by rank."""
    kset = set(st["comps"][cid])
    out = []
    for x in range(len(st["rank"])):
        if x in kset or x in mono:
            continue
        b = st["back_nbrs"][x]
        if len(b) == 2 and b[0] in kset and b[1] in kset:
            out.append(x)
    out.sort(key=lambda v: st["rank"][v])
    return out


def apply_pin(st, parity, cid, x):
    np_ = list(parity)
    np_[cid] ^= 1
    cx = st["comp_id"][x]
    if st["deg_G"][x] == 4 and st["all_deg4"][cx]:
        np_[cx] ^= 1
    return np_


def greedy_from(n, edges, st, parity, mono):
    """First-choice E^+ cascade from a given (parity, mono). Returns (ok, mono)."""
    parity = list(parity)
    mono = set(mono)
    while True:
        bads = current_bad(st, parity)
        if not bads:
            sat, _ = solve_cascade_sat(n, edges, st["back_nbrs"], mono)
            return sat, mono
        cid = bads[0]
        cands = eplus_candidates(st, cid, mono)
        if not cands:
            return False, mono
        x = cands[0]
        mono.add(x)
        parity = apply_pin(st, parity, cid, x)


def eplus_cascade_check(n, edges, order, max_dfs_nodes=2000):
    st = make_state(n, edges, order)
    init_bads = current_bad(st, st["init_parity"])
    n_init_bad = len(init_bads)
    if not init_bads:
        sat0, _ = solve_cascade_sat(n, edges, st["back_nbrs"], set())
        return "NO_BAD", sat0, 0, n_init_bad, st
    ok, mono = greedy_from(n, edges, st, st["init_parity"], set())
    if ok:
        return "FIRST_OK", True, len(mono), n_init_bad, st

    visited = [0]

    def dfs(parity, mono_fs):
        if visited[0] >= max_dfs_nodes:
            return None
        visited[0] += 1
        bads = current_bad(st, parity)
        if not bads:
            sat, _ = solve_cascade_sat(n, edges, st["back_nbrs"], set(mono_fs))
            return set(mono_fs) if sat else None
        cid = bads[0]
        for x in eplus_candidates(st, cid, set(mono_fs)):
            res = dfs(apply_pin(st, parity, cid, x), mono_fs | {x})
            if res is not None:
                return res
        return None

    sol = dfs(st["init_parity"], frozenset())
    if sol is not None:
        return "OTHER_OK", True, len(sol), n_init_bad, st
    return "FAIL", False, 0, n_init_bad, st


# ------------------------------------------------- Part 7B zero-SAT mirror
def euler_circuit(start, adj, nedges):
    used = [False] * nedges
    ptr = defaultdict(int)
    stack = [(start, None, None)]
    circ = []
    while stack:
        v, e, frm = stack[-1]
        lst = adj[v]
        while ptr[v] < len(lst) and used[lst[ptr[v]][1]]:
            ptr[v] += 1
        if ptr[v] == len(lst):
            stack.pop()
            if e is not None:
                circ.append((frm, v, e))
        else:
            w, eid = lst[ptr[v]]
            used[eid] = True
            stack.append((w, eid, v))
    circ.reverse()
    return circ


def constructive_coloring(n, edges, st):
    """Signed Euler-trail colouring (mirror of Lean Theorem A). No SAT solver used."""
    eidx = {}
    for i, (u, v) in enumerate(edges):
        eidx[(u, v)] = i
        eidx[(v, u)] = i
    l_edges = st["l_edges"]
    deg_G = st["deg_G"]
    comp_id = st["comp_id"]
    # group L-edge ids by component
    by_comp = defaultdict(list)
    for lid, (u, _v, _s, _o) in enumerate(l_edges):
        by_comp[comp_id[u]].append(lid)
    col = [None] * len(edges)
    bal = [0] * n

    def sign(b):
        return 1 if b else -1

    for cid, lids in by_comp.items():
        # local multigraph; vertex ids are global, virtual vertex id = n
        ledge = []  # (a, b, is_sym, owner, virtual)
        for lid in lids:
            u, v, s, o = l_edges[lid]
            ledge.append((u, v, s, o, False))
        ldeg = defaultdict(int)
        for (a, b, _s, _o, _vi) in ledge:
            ldeg[a] += 1
            ldeg[b] += 1
        odd = sorted(w for w, d in ldeg.items() if d % 2 == 1)
        sym_cnt = sum(1 for e in ledge if e[2])
        if odd:
            for w in odd:
                ledge.append((n, w, False, -1, True))
            start = n
        else:
            if sym_cnt % 2 == 1:
                cands = [w for w in ldeg if deg_G[w] < 4]
                assert cands, "BAD component passed to constructive coloring"
                start = min(cands)
            else:
                start = min(ldeg)
        adj = defaultdict(list)
        for i, (a, b, _s, _o, _vi) in enumerate(ledge):
            adj[a].append((b, i))
            adj[b].append((a, i))
        circ = euler_circuit(start, adj, len(ledge))
        assert len(circ) == len(ledge)
        b = False
        for (frm, to, i) in circ:
            a_, b_, is_sym, owner, virt = ledge[i]
            cu = b
            if is_sym:
                cv = b
                nxt = not b
            else:
                cv = not b
                nxt = b
            if not virt:
                # owner x; L-edge ends are (frm, to)
                if is_sym:
                    # sym edge (x, y): edge x-y has colour cu
                    x = owner
                    y = to if frm == x else frm
                    col[eidx[(x, y)]] = 1 if cu else 0
                    bal[frm] += sign(cu)
                    bal[to] += sign(cv)
                else:
                    x = owner
                    col[eidx[(x, frm)]] = 1 if cu else 0
                    col[eidx[(x, to)]] = 1 if cv else 0
                    bal[frm] += sign(cu)
                    bal[to] += sign(cv)
            b = nxt
    assert all(c is not None for c in col)
    return col, bal


# ------------------------------------------------------------------ suites
def run_cascade_suite(label, cases):
    hist = {"NO_BAD": 0, "FIRST_OK": 0, "OTHER_OK": 0, "FAIL": 0}
    no_bad_sat_fails = 0
    max_mono = 0
    tot_bad = 0
    fails = []
    b_runs = 0
    b_ok = 0
    b_fail = 0
    b_max_abs_bal_deg4 = 0
    b_fail_wit = []
    for nm, n, es, order in cases:
        status, sat_ok, k_mono, n_bad, st = eplus_cascade_check(n, es, order)
        hist[status] += 1
        tot_bad += n_bad
        max_mono = max(max_mono, k_mono)
        if status == "NO_BAD":
            if not sat_ok:
                no_bad_sat_fails += 1
            # Part 7B on NO_BAD orders
            b_runs += 1
            try:
                col, bal = constructive_coloring(n, es, st)
                ok, msg = verify_2lf(n, es, col)
                mx = max([abs(bal[w]) for w in range(n) if st["deg_G"][w] == 4] or [0])
                b_max_abs_bal_deg4 = max(b_max_abs_bal_deg4, mx)
                if ok:
                    b_ok += 1
                else:
                    b_fail += 1
                    if len(b_fail_wit) < 3:
                        b_fail_wit.append({"name": nm, "n": n, "edges": es, "order": order, "msg": msg})
            except AssertionError as ex:
                b_fail += 1
                if len(b_fail_wit) < 3:
                    b_fail_wit.append({"name": nm, "n": n, "edges": es, "order": order, "msg": "assert: " + str(ex)})
        if status == "FAIL" and len(fails) < 3:
            fails.append({"name": nm, "n": n, "edges": es, "order": order})
    return (
        {
            "suite": label,
            "total_runs": len(cases),
            "hist": hist,
            "fail_count": hist["FAIL"],
            "no_bad_sat_fails": no_bad_sat_fails,
            "max_mono_pins": max_mono,
            "tot_bad": tot_bad,
            "fail_witnesses": fails,
        },
        {
            "suite": label,
            "runs_NO_BAD": b_runs,
            "ok": b_ok,
            "fail": b_fail,
            "max_abs_sbal_at_deg4_vertices": b_max_abs_bal_deg4,
            "fail_witnesses": b_fail_wit,
        },
    )


def run_part7c(cases):
    """Audit every initial BAD component K on K23+e-seeded maximal graphs."""
    n_bad = 0
    hist_eplus = defaultdict(int)
    count_ge3 = 0
    min_eplus = None
    hist_loc = defaultdict(int)
    min_loc = None
    for nm, n, es, order in cases:
        st = make_state(n, es, order)
        bads = current_bad(st, st["init_parity"])
        for cid in bads:
            n_bad += 1
            cands = eplus_candidates(st, cid, set())
            k = len(cands)
            hist_eplus[k] += 1
            if k >= 3:
                count_ge3 += 1
            min_eplus = k if min_eplus is None else min(min_eplus, k)
            loc = 0
            for x in cands:
                par = apply_pin(st, st["init_parity"], cid, x)
                ok, _ = greedy_from(n, es, st, par, {x})
                if ok:
                    loc += 1
            hist_loc[loc] += 1
            min_loc = loc if min_loc is None else min(min_loc, loc)
    return {
        "graphs": len(cases),
        "bad_components": n_bad,
        "min_Eplus_size": min_eplus,
        "hist_Eplus_size": dict(sorted(hist_eplus.items())),
        "count_Eplus_ge3": count_ge3,
        "min_locally_sat_x": min_loc,
        "hist_locally_sat_x": dict(sorted(hist_loc.items())),
        "locally_sat_x_definition": (
            "for BAD component K and x in E^+(K): pin x mono, update parities, run the first-choice E^+ "
            "cascade on any remaining BAD components, then SAT-check; counted if SAT"
        ),
    }


def main():
    t0 = time.time()
    rng = random.Random(SEED)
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
        nonmax_cases.append((f"k23e_nonmax_{i}", n, es, random_2deg_order(n, es, rng)))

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
        assert is_2_degenerate(n, es)[0] and max(graph_degrees(n, es)) <= 4
        rand_cases.append((f"rand_{i}", n, es, random_2deg_order(n, es, rng)))

    t1 = time.time()
    suites = [
        ("benchmarks_13x15", bench_cases),
        ("k23e_maximal_500", k23_cases),
        ("nonmax_500", nonmax_cases),
        ("glued_blocks_100", glued_cases),
        ("random_500", rand_cases),
    ]
    p7a = {}
    p7b = {}
    for label, cases in suites:
        a, b = run_cascade_suite(label, cases)
        p7a[label] = a
        p7b[label] = b
        print("7A", label, a["hist"], "fail", a["fail_count"], "tot_bad", a["tot_bad"], "max_mono", a["max_mono_pins"])
        print("7B", label, b["runs_NO_BAD"], "ok", b["ok"], "fail", b["fail"], "max|sbal|deg4", b["max_abs_sbal_at_deg4_vertices"])
    t2 = time.time()

    c_cases = []
    rng_c = random.Random(SEED + 1)
    for i in range(300):
        n, es = gen_k23e(rng_c.randint(10, 24), rng_c, 0.0)
        c_cases.append((f"k23e_audit_{i}", n, es, random_2deg_order(n, es, rng_c)))
    p7c = run_part7c(c_cases)
    print("7C", p7c)
    t3 = time.time()

    out = {
        "seed": SEED,
        "runtime_sec": round(t3 - t0, 3),
        "phase_timings_sec": {
            "generate_cases": round(t1 - t0, 3),
            "part7a_7b": round(t2 - t1, 3),
            "part7c": round(t3 - t2, 3),
        },
        "part7a_Eplus_cascade": p7a,
        "part7b_zero_sat_constructive": p7b,
        "part7c_source_bad_audit": p7c,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Wrote {OUT_PATH} in {out['runtime_sec']}s")


if __name__ == "__main__":
    main()
