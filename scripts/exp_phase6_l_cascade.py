import json
import os
import random
import sys
import time
from collections import defaultdict, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, "E:/oma/pylibs")

from exp_phase2_gates import graph_degrees
from exp_phase4_kempe_and_parity import (
    M6_EDGES,
    P7_EDGES,
    add_block,
    build_named_benchmarks,
    gen_tight_2deg,
)
from exp_phase5_proof_mechanisms import make_dense_2deg, make_g15
from sat_2lf import IncrementalTwoLF, is_2_degenerate, normalize_edges, verify_2lf

OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase6_l_cascade.json",
)


def is_bipartite(n: int, edges: list[tuple[int, int]]):
    """Return 2-coloring list side[v] in {0, 1} if bipartite, else None."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    side = [-1] * n
    for s in range(n):
        if side[s] != -1:
            continue
        side[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if side[v] == -1:
                    side[v] = 1 - side[u]
                    q.append(v)
                elif side[v] == side[u]:
                    return None
    return side


def random_2deg_order(n: int, edges: list[tuple[int, int]], rng: random.Random) -> list[int]:
    """Return a randomized valid 2-degenerate construction order [v_0, ..., v_{n-1}]."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    rem = set(range(n))
    deg = {v: len(adj[v]) for v in rem}
    peel = []
    while rem:
        cands = [v for v in rem if deg[v] <= 2]
        assert cands, "Graph is not 2-degenerate"
        v = rng.choice(cands)
        peel.append(v)
        rem.remove(v)
        for u in adj[v]:
            if u in rem:
                deg[u] -= 1
    return peel[::-1]


def build_L_structure(n: int, edges: list[tuple[int, int]], order: list[int]):
    """Build back-neighbors, forward-neighbors, L-multigraph edges, and L components."""
    rank = [0] * n
    for i, v in enumerate(order):
        rank[v] = i
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    deg_G = [len(adj[v]) for v in range(n)]
    back_nbrs = [[] for _ in range(n)]
    fwd_nbrs = [[] for _ in range(n)]
    for v in range(n):
        for u in adj[v]:
            if rank[u] < rank[v]:
                back_nbrs[v].append(u)
            else:
                fwd_nbrs[v].append(u)
        assert len(back_nbrs[v]) <= 2
        fwd_nbrs[v].sort(key=lambda x: rank[x])

    # L-edges: (u, v, is_sym, owner_x)
    l_edges = []
    l_adj = [[] for _ in range(n)]
    for x in range(n):
        if len(back_nbrs[x]) == 2:
            y1, y2 = back_nbrs[x]
            eid = len(l_edges)
            l_edges.append((y1, y2, False, x))
            l_adj[y1].append((y2, eid))
            l_adj[y2].append((y1, eid))
        elif len(back_nbrs[x]) == 1:
            y = back_nbrs[x][0]
            eid = len(l_edges)
            l_edges.append((x, y, True, x))
            l_adj[x].append((y, eid))
            l_adj[y].append((x, eid))

    comp_id = [-1] * n
    comps = []
    sym_counts = []
    for s in range(n):
        if comp_id[s] != -1:
            continue
        cid = len(comps)
        verts = []
        eids = set()
        q = deque([s])
        comp_id[s] = cid
        while q:
            u = q.popleft()
            verts.append(u)
            for v, eid in l_adj[u]:
                eids.add(eid)
                if comp_id[v] == -1:
                    comp_id[v] = cid
                    q.append(v)
        sym_cnt = sum(1 for eid in eids if l_edges[eid][2])
        comps.append(verts)
        sym_counts.append(sym_cnt)

    return {
        "rank": rank,
        "deg_G": deg_G,
        "back_nbrs": back_nbrs,
        "fwd_nbrs": fwd_nbrs,
        "l_edges": l_edges,
        "comp_id": comp_id,
        "comps": comps,
        "sym_counts": sym_counts,
        "all_deg4": [all(deg_G[v] == 4 for v in vs) for vs in comps],
    }


def balanced_orient_L(n: int, l_edges: list[tuple[int, int, bool, int]]):
    """Euler-trail decomposition returning owner -> (a, b) with |bal(w)| <= 1."""
    adj = [[] for _ in range(n)]
    for eid, (u, v, _, _) in enumerate(l_edges):
        adj[u].append((v, eid))
        adj[v].append((u, eid))
    used = [False] * len(l_edges)
    rem_deg = [len(adj[w]) for w in range(n)]
    orient = {}

    def walk(start: int):
        cur = start
        while rem_deg[cur] > 0:
            nxt = None
            while adj[cur]:
                v, eid = adj[cur].pop()
                if not used[eid]:
                    nxt = (v, eid)
                    break
            if nxt is None:
                rem_deg[cur] = 0
                break
            v, eid = nxt
            used[eid] = True
            rem_deg[cur] -= 1
            rem_deg[v] -= 1
            owner = l_edges[eid][3]
            orient[owner] = (cur, v)
            cur = v

    for w in range(n):
        while rem_deg[w] % 2 == 1:
            walk(w)
    for w in range(n):
        while rem_deg[w] > 0:
            walk(w)

    bal = [0] * n
    for a, b in orient.values():
        bal[a] += 1
        bal[b] -= 1
    assert len(orient) == len(l_edges)
    assert all(-1 <= b <= 1 for b in bal), f"Unbalanced L orientation: {bal}"
    return orient


def solve_cascade_sat(
    n: int,
    edges: list[tuple[int, int]],
    back_nbrs: list[list[int]],
    mono_verts: set[int],
    solver_name: str = "cadical195",
):
    """Check 2-LF existence with back-pairs forced diff off mono_verts and same on mono_verts."""
    with IncrementalTwoLF(n, edges, solver_name=solver_name) as S:
        for x in range(n):
            if len(back_nbrs[x]) == 2:
                y1, y2 = back_nbrs[x]
                l1 = S.edge_map[(min(x, y1), max(x, y1))] + 1
                l2 = S.edge_map[(min(x, y2), max(x, y2))] + 1
                if x in mono_verts:
                    # Force same color on (x, y1) and (x, y2)
                    S.solver.add_clause([l1, -l2])
                    S.solver.add_clause([-l1, l2])
                else:
                    # Force different colors (0-mono) on (x, y1) and (x, y2)
                    S.solver.add_clause([l1, l2])
                    S.solver.add_clause([-l1, -l2])
        sat, sol = S.solve()
        if sat:
            ok, msg = verify_2lf(n, edges, sol)
            assert ok, msg
        return sat, sol


# ---------------------------------------------------------------------------
# Part 6A: Bipartite 0-bad & constructive balanced-orientation verification
# ---------------------------------------------------------------------------


def gen_bipartite_2deg(n_target: int, rng: random.Random) -> tuple[int, list[tuple[int, int]], list[int]]:
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    side = [0, 1, 0, 1]
    deg = [2, 2, 2, 2]
    for v in range(4, n_target):
        sv = rng.randint(0, 1)
        cands = [u for u in range(v) if side[u] == 1 - sv and deg[u] < 4]
        if len(cands) < 2:
            break
        u, w = rng.sample(cands, 2)
        edges.extend([(u, v), (w, v)])
        deg[u] += 1
        deg[w] += 1
        deg.append(2)
        side.append(sv)
    return len(side), normalize_edges(edges), side


def run_part6a_bipartite(rng: random.Random) -> dict:
    tested = 0
    zero_bad = 0
    constructive_ok = 0
    zero_mono_back_ok = 0
    for _ in range(50):
        n, edges, side = gen_bipartite_2deg(rng.randint(10, 26), rng)
        assert is_2_degenerate(n, edges)[0]
        assert max(graph_degrees(n, edges)) <= 4
        side_chk = is_bipartite(n, edges)
        assert side_chk is not None
        order = random_2deg_order(n, edges, rng)
        st = build_L_structure(n, edges, order)
        bad = sum(
            1
            for cid in range(len(st["comps"]))
            if st["all_deg4"][cid] and (st["sym_counts"][cid] % 2 == 1)
        )
        tested += 1
        if bad == 0:
            zero_bad += 1
        orient = balanced_orient_L(n, st["l_edges"])
        rank = st["rank"]
        col = []
        edge_colors = {}
        for u, v in edges:
            hi, lo = (u, v) if rank[u] > rank[v] else (v, u)
            a, _ = orient[hi]
            c = (1 if a == lo else 0) ^ side_chk[lo]
            col.append(c)
            edge_colors[(min(u, v), max(u, v))] = c
        ok, msg = verify_2lf(n, edges, col)
        assert ok, msg
        constructive_ok += 1
        mono_cnt = 0
        for x in range(n):
            if len(st["back_nbrs"][x]) == 2:
                y1, y2 = st["back_nbrs"][x]
                c1 = edge_colors[(min(x, y1), max(x, y1))]
                c2 = edge_colors[(min(x, y2), max(x, y2))]
                if c1 == c2:
                    mono_cnt += 1
        assert mono_cnt == 0
        zero_mono_back_ok += 1

    return {
        "tested": tested,
        "bad_comps_zero": zero_bad,
        "constructive_2lf_ok": constructive_ok,
        "zero_mono_back_ok": zero_mono_back_ok,
    }


# ---------------------------------------------------------------------------
# Graph families for Parts 6B and 6C
# ---------------------------------------------------------------------------


def get_13_benchmarks():
    g15a = [(0, 1), (1, 2), (0, 2)]
    add_block(g15a, 3, M6_EDGES, 0, 0)
    add_block(g15a, 9, M6_EDGES, 1, 0)
    g15a = normalize_edges(g15a)

    g23 = [(0, 1), (1, 2), (0, 2)]
    add_block(g23, 3, P7_EDGES, 0, 0)
    add_block(g23, 10, M6_EDGES, 0, 0)
    add_block(g23, 16, P7_EDGES, 1, 0)
    g23 = normalize_edges(g23)

    benches = build_named_benchmarks(g15a, g23)

    c3_001 = [(0, 1), (1, 2), (0, 2)]
    add_block(c3_001, 3, M6_EDGES, 0, 0)
    add_block(c3_001, 9, M6_EDGES, 0, 0)
    add_block(c3_001, 15, M6_EDGES, 1, 0)
    benches.append(("C3_001", 21, normalize_edges(c3_001)))

    g30 = normalize_edges(g15a + [(u + 15, v + 15) for u, v in g15a])
    benches.append(("2xG_15a", 30, g30))

    assert len(benches) == 13
    for nm, n, es in benches:
        assert is_2_degenerate(n, es)[0] and max(graph_degrees(n, es)) <= 4, nm
    return benches


def gen_twinc4_heavy_2deg(n_target: int, rng: random.Random) -> tuple[int, list[tuple[int, int]]]:
    edges = [(0, 1), (1, 2), (0, 2)]
    deg = [2, 2, 2]
    while len(deg) + 3 <= n_target:
        mode = rng.randint(0, 2)
        if mode <= 1:
            cands = [u for u in range(len(deg)) if deg[u] <= 2]
            if len(cands) >= 2:
                a, b = rng.sample(cands, 2)
                t1, t2 = len(deg), len(deg) + 1
                edges.extend([(a, t1), (b, t1), (a, t2), (b, t2)])
                deg[a] += 2
                deg[b] += 2
                deg.extend([2, 2])
                continue
        cands = [u for u in range(len(deg)) if deg[u] < 4]
        if len(cands) < 2:
            break
        u, w = rng.sample(cands, 2)
        v = len(deg)
        edges.extend([(u, v), (w, v)])
        deg[u] += 1
        deg[w] += 1
        deg.append(2)
    return len(deg), normalize_edges(edges)


def gen_trap8v_extension(rng: random.Random) -> tuple[int, list[tuple[int, int]]]:
    if rng.randint(0, 1) == 0:
        edges = [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,5),(3,6),(3,7),(5,6),(5,7)]
    else:
        edges = [(0,1),(0,6),(0,7),(1,6),(1,7),(2,3),(2,4),(2,5),(3,4),(3,5),(0,3),(1,2)]
    deg = graph_degrees(8, edges)
    target = rng.randint(10, 18)
    for v in range(8, target):
        low = [u for u in range(v) if deg[u] < 4]
        if len(low) < 2:
            break
        # Prefer extending degree-2/3 vertices first to force dense deg-4 interactions
        low.sort(key=lambda u: (deg[u], rng.random()))
        pool = low[: min(len(low), 4)]
        u, w = rng.sample(pool, 2)
        edges.extend([(u, v), (w, v)])
        deg[u] += 1
        deg[w] += 1
        deg.append(2)
    return len(deg), normalize_edges(edges)


# ---------------------------------------------------------------------------
# Parts 6B & 6C: Strict upward L-cascade and greedy no-backtrack checks
# ---------------------------------------------------------------------------


def strict_upward_cascade_check(
    n: int,
    edges: list[tuple[int, int]],
    order: list[int],
    max_dfs_nodes: int = 128,
) -> tuple[str, bool, int]:
    """Check strict upward L-cascade (only_from_max_w=True) verified via SAT + verify_2lf."""
    st = build_L_structure(n, edges, order)
    rank = st["rank"]
    deg_G = st["deg_G"]
    back_nbrs = st["back_nbrs"]
    fwd_nbrs = st["fwd_nbrs"]
    comp_id = st["comp_id"]
    comps = st["comps"]
    all_deg4 = st["all_deg4"]
    init_parity = [c % 2 for c in st["sym_counts"]]
    comp_max_v = [max(vs, key=lambda v: rank[v]) for vs in comps]

    def current_bad(parity):
        bads = [cid for cid in range(len(comps)) if all_deg4[cid] and parity[cid] == 1]
        bads.sort(key=lambda cid: rank[comp_max_v[cid]])
        return bads

    init_bads = current_bad(init_parity)
    if not init_bads:
        sat0, _ = solve_cascade_sat(n, edges, back_nbrs, set())
        return "NO_BAD", sat0, 0

    def eligible_candidates(cid: int, parity, mono: set[int]):
        w_star = comp_max_v[cid]
        cands = []
        for x in fwd_nbrs[w_star]:
            assert rank[x] > rank[w_star]
            assert len(back_nbrs[x]) == 2 and w_star in back_nbrs[x]
            assert comp_id[x] != cid
            if x not in mono:
                cands.append(x)
        return cands

    # 1. Deterministic first-choice upward cascade (smallest rank x in N^+(w*))
    parity_g = list(init_parity)
    mono_g = set()
    ok_greedy = True
    while True:
        bads = current_bad(parity_g)
        if not bads:
            break
        cid = bads[0]
        cands = eligible_candidates(cid, parity_g, mono_g)
        if not cands:
            ok_greedy = False
            break
        x = cands[0]
        mono_g.add(x)
        parity_g[cid] ^= 1
        cx = comp_id[x]
        if deg_G[x] == 4 and all_deg4[cx]:
            parity_g[cx] ^= 1
    if ok_greedy:
        sat_g, _ = solve_cascade_sat(n, edges, back_nbrs, mono_g)
        if sat_g:
            return "FIRST_OK", True, len(mono_g)

    # 2. Full upward-only DFS over x in N^+(w*) (strictly only_from_max_w=True)
    visited_states = 0

    def dfs(parity, mono: frozenset[int]):
        nonlocal visited_states
        if visited_states >= max_dfs_nodes:
            return None
        visited_states += 1
        bads = current_bad(parity)
        if not bads:
            sat, _ = solve_cascade_sat(n, edges, back_nbrs, set(mono))
            return set(mono) if sat else None
        cid = bads[0]
        cands = eligible_candidates(cid, parity, set(mono))
        for x in cands:
            nparity = list(parity)
            nparity[cid] ^= 1
            cx = comp_id[x]
            if deg_G[x] == 4 and all_deg4[cx]:
                nparity[cx] ^= 1
            res = dfs(nparity, mono | {x})
            if res is not None:
                return res
        return None

    sol_mono = dfs(init_parity, frozenset())
    if sol_mono is not None:
        return "OTHER_OK", True, len(sol_mono)
    return "FAIL", False, 0


def greedy_no_backtrack_check(n: int, edges: list[tuple[int, int]], order: list[int]):
    """Deterministic bottom-up greedy only_maxw=True without backtracking + SAT verify."""
    st = build_L_structure(n, edges, order)
    rank = st["rank"]
    deg_G = st["deg_G"]
    back_nbrs = st["back_nbrs"]
    fwd_nbrs = st["fwd_nbrs"]
    comp_id = st["comp_id"]
    comps = st["comps"]
    all_deg4 = st["all_deg4"]
    parity = [c % 2 for c in st["sym_counts"]]
    comp_max_v = [max(vs, key=lambda v: rank[v]) for vs in comps]
    pinned_in_comp = [0] * len(comps)
    mono = set()

    while True:
        bads = [cid for cid in range(len(comps)) if all_deg4[cid] and parity[cid] == 1]
        if not bads:
            break
        bads.sort(key=lambda cid: rank[comp_max_v[cid]])
        cid = bads[0]
        w_star = comp_max_v[cid]
        cands = [x for x in fwd_nbrs[w_star] if x not in mono]
        if not cands:
            return False, max(pinned_in_comp) if pinned_in_comp else 0
        # Prefer immediate absorption (non-deg4 or non-all4 comp) or cancelling an already BAD comp,
        # then minimum already-pinned vertices in C(x), then smallest rank.
        def cand_key(x: int):
            cx = comp_id[x]
            creates_new_bad = 1 if (deg_G[x] == 4 and all_deg4[cx] and parity[cx] == 0) else 0
            return (creates_new_bad, pinned_in_comp[cx], rank[x])

        x = min(cands, key=cand_key)
        mono.add(x)
        parity[cid] ^= 1
        cx = comp_id[x]
        pinned_in_comp[cx] += 1
        if deg_G[x] == 4 and all_deg4[cx]:
            parity[cx] ^= 1

    sat, _ = solve_cascade_sat(n, edges, back_nbrs, mono)
    max_pin = max(pinned_in_comp) if pinned_in_comp else 0
    return sat, max_pin


def run_suite_upward(label: str, cases, rng: random.Random) -> dict:
    hist = {"NO_BAD": 0, "FIRST_OK": 0, "OTHER_OK": 0, "FAIL": 0}
    no_bad_sat_fails = 0
    max_mono = 0
    for nm, n, es, order in cases:
        status, sat_ok, k_mono = strict_upward_cascade_check(n, es, order)
        hist[status] += 1
        if status == "NO_BAD" and not sat_ok:
            no_bad_sat_fails += 1
        if k_mono > max_mono:
            max_mono = k_mono
    return {
        "suite": label,
        "total_runs": len(cases),
        "hist": hist,
        "fail_count": hist["FAIL"],
        "no_bad_sat_fails": no_bad_sat_fails,
        "max_mono_pins": max_mono,
    }


def run_part6b_and_6c(rng: random.Random) -> tuple[dict, dict]:
    benches = get_13_benchmarks()
    bench_cases = []
    for nm, n, es in benches:
        for t in range(15):
            bench_cases.append((f"{nm}_ord{t}", n, es, random_2deg_order(n, es, rng)))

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

    tc4_cases = []
    for i in range(300):
        n, es = gen_twinc4_heavy_2deg(rng.randint(10, 26), rng)
        assert is_2_degenerate(n, es)[0] and max(graph_degrees(n, es)) <= 4
        tc4_cases.append((f"tc4_{i}", n, es, random_2deg_order(n, es, rng)))

    trap_cases = []
    for i in range(200):
        n, es = gen_trap8v_extension(rng)
        assert is_2_degenerate(n, es)[0] and max(graph_degrees(n, es)) <= 4
        trap_cases.append((f"trap8v_{i}", n, es, random_2deg_order(n, es, rng)))

    p6b = {
        "benchmarks_13x15": run_suite_upward("benchmarks_13x15", bench_cases, rng),
        "random_500": run_suite_upward("random_500", rand_cases, rng),
        "twinc4_heavy_300": run_suite_upward("twinc4_heavy_300", tc4_cases, rng),
        "trap8v_ext_200": run_suite_upward("trap8v_ext_200", trap_cases, rng),
    }

    def run_greedy(cases):
        ok_cnt = 0
        fail_cnt = 0
        max_pin = 0
        multi_pin_graphs = 0
        for _, n, es, order in cases:
            ok, mp = greedy_no_backtrack_check(n, es, order)
            if ok:
                ok_cnt += 1
            else:
                fail_cnt += 1
            if mp > max_pin:
                max_pin = mp
            if mp >= 2:
                multi_pin_graphs += 1
        return {
            "total": len(cases),
            "ok": ok_cnt,
            "fail": fail_cnt,
            "max_pinned_in_comp": max_pin,
            "graphs_with_pin_ge_2": multi_pin_graphs,
        }

    p6c = {
        "benchmarks_13x15": run_greedy(bench_cases),
        "random_500": run_greedy(rand_cases),
    }
    return p6b, p6c


# ---------------------------------------------------------------------------
# Part 6D: Explicit 2x(K_{2,3}+e)+TwinC4 clash + R<->B swap witness
# ---------------------------------------------------------------------------


def run_part6d_twinc4_clash() -> dict:
    # Copy 1: 0,1 hubs (deg 4), edge (0,1), twins 2(deg 4), 3(deg 2), 4(deg 2)
    # Copy 2: 5,6 hubs (deg 4), edge (5,6), twins 7(deg 4), 8(deg 2), 9(deg 2)
    # Linking Twin-C4: twins 10, 11 (deg 2) attached to {2, 7}
    edges = normalize_edges([
        (0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4),
        (5, 6), (5, 7), (6, 7), (5, 8), (6, 8), (5, 9), (6, 9),
        (2, 10), (7, 10), (2, 11), (7, 11),
    ])
    n = 12
    assert len(edges) == 18
    assert is_2_degenerate(n, edges)[0]
    degs = graph_degrees(n, edges)
    assert max(degs) == 4
    order = list(range(12))
    st = build_L_structure(n, edges, order)
    bad_comps = [
        sorted(st["comps"][cid])
        for cid in range(len(st["comps"]))
        if st["all_deg4"][cid] and (st["sym_counts"][cid] % 2 == 1)
    ]

    e02 = edges.index((0, 2)) + 1
    e12 = edges.index((1, 2)) + 1
    e57 = edges.index((5, 7)) + 1
    e67 = edges.index((6, 7)) + 1

    # Same-color pinning: v1=2 gets mono-0 (-e02, -e12) and v2=7 gets mono-0 (-e57, -e67)
    clash_unsat = {}
    swap_sat = {}
    witness_col = None
    for sname in ("cadical195", "glucose42"):
        with IncrementalTwoLF(n, edges, solver_name=sname) as S:
            sat_same, _ = S.solve(assumptions=[-e02, -e12, -e57, -e67])
            assert sat_same is False
            clash_unsat[sname] = sat_same

            sat_swap, sol = S.solve(assumptions=[-e02, -e12, e57, e67])
            assert sat_swap is True
            ok, msg = verify_2lf(n, edges, sol)
            assert ok, msg
            swap_sat[sname] = sat_swap
            if witness_col is None:
                witness_col = sol

    return {
        "n": n,
        "m": len(edges),
        "degrees": degs,
        "order": order,
        "bad_components": bad_comps,
        "pin_v1_v2": [2, 7],
        "same_mono0_unsat": clash_unsat,
        "rb_swap_K2_sat": swap_sat,
        "resolved_2lf_verified": verify_2lf(n, edges, witness_col)[0],
    }


def main():
    t0 = time.time()
    rng = random.Random(202606066)

    p6a = run_part6a_bipartite(rng)
    t1 = time.time()

    p6b, p6c = run_part6b_and_6c(rng)
    t2 = time.time()

    p6d = run_part6d_twinc4_clash()
    t3 = time.time()

    out = {
        "runtime_sec": round(t3 - t0, 3),
        "phase_timings_sec": {
            "part6a_bipartite": round(t1 - t0, 3),
            "part6b_6c_cascade": round(t2 - t1, 3),
            "part6d_twinc4_clash": round(t3 - t2, 3),
        },
        "part6a_bipartite": p6a,
        "part6b_strict_upward_cascade": p6b,
        "part6c_greedy_no_backtrack": p6c,
        "part6d_twinc4_clash_witness": p6d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print(f"Wrote {OUT_PATH} cleanly in {out['runtime_sec']}s")
    print("Part 6A bipartite:", p6a)
    for k, v in p6b.items():
        print(f"Part 6B {k}:", v)
    print("Part 6C greedy:", p6c)
    print("Part 6D Twin-C4 clash:", p6d)


if __name__ == "__main__":
    main()
