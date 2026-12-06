#!/usr/bin/env python3
"""
Phase 16 Empirical Validation & Boundary Audit for arXiv:2007.06066:
  Part 16A: O(m) Eulerian orientation -> sub-2-regular coloring & AT-OPEN cycle reduction
            across native {2,4}, lifted benchmarks/Phase 8C/high-girth, deep-V4 c0=1 states,
            plus H123 (V2 = empty) negative control.
  Part 16B: AT-I1 single open alternating trail reconfiguration & simple-vs-trail separation
            (native, lifted, non-bipartite meshes, high-girth, triangle-free Tube_k22(L),
             explicit 2-degenerate {2,4}-regular g82 & g82_tube(L)).
  Part 16C: Exact boundary for I_1 without 2-degeneracy or (2,3)-sparsity:
            G17 bipartite & non-bipartite {2,4}-regular witnesses (dual-verified UNSAT for I1_at_p),
            100 distinct non-2-degenerate (2,3)-sparse Delta<=4 graphs with deg(p)=2,
            and H123 minus 1..2 edges creating deg(p)=2.
  Part 16D: Exact min Hamming distance k_min = min |c (+) c'| anatomy for EvenDeg24I1Prop
            via CardEnc.atmost across ~100 mono-p 2-LF states.
"""

from __future__ import annotations

import json
import os
import random
import sys
import time
from collections import Counter, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import sat_2lf  # noqa: E402  (adds E:/oma/pylibs for pysat)
from pysat.card import CardEnc  # noqa: E402
from pysat.solvers import Cadical195  # noqa: E402

from sat_2lf import (  # noqa: E402
    IncrementalTwoLF,
    adj_list,
    find_all_mono_cycles,
    is_2_degenerate,
    normalize_edges,
    verify_2lf,
)
from exp_phase2_gates import graph_degrees  # noqa: E402
from exp_phase6_l_cascade import get_13_benchmarks  # noqa: E402
from exp_phase9_cycle_proof import build_phase8c_suites  # noqa: E402
from exp_phase12_sparse23_and_bridge import (  # noqa: E402
    build_valid_submatching_for_s23,
    glue_3_copies_with_x0,
    is_23_sparse_exact,
    line_graph,
    make_truncated_fragment,
)
from exp_phase13_breakthrough_probe import (  # noqa: E402
    build_nonbipartite_meshes,
    cross_check_plain_2lf,
    cross_check_unsat,
)
from exp_phase14_general_swap_and_closure import gen_high_girth_2deg  # noqa: E402
from exp_phase15_eulerian_orient_and_closure import (  # noqa: E402
    build_eulerian_orientation,
    gen_native_even24_graph,
    lift_to_evenDeg24,
    pebble_outdeg_le2_v4_eq2,
    upgrade_to_balanced_in2_out2,
)

SEED = 202616066
OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase16_alt_trail_and_even24_closure.json",
)


def dist_to_other_v2(n: int, edges: list[tuple[int, int]], p: int) -> int:
    adj = adj_list(n, edges)
    degs = [len(adj[v]) for v in range(n)]
    dist = [-1] * n
    dist[p] = 0
    q = deque([p])
    while q:
        u = q.popleft()
        if u != p and degs[u] == 2:
            return dist[u]
        for v, _ in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                q.append(v)
    return -1


def build_g82_2deg_witness():
    """Explicit 14v, 25e 2-degenerate {2,4}-regular witness g82 with p=11 mono-(0,0)."""
    g82_red = [
        (0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (3, 6), (5, 7),
        (7, 9), (8, 10), (10, 11), (9, 11), (6, 12), (8, 13),
    ]
    g82_blue = [
        (0, 2), (0, 3), (1, 4), (2, 5), (1, 6), (3, 7), (6, 8),
        (7, 8), (5, 9), (9, 10), (4, 12), (10, 13),
    ]
    es = normalize_edges(g82_red + g82_blue)
    emap = {e: i for i, e in enumerate(es)}
    col = [0] * len(es)
    for u, v in g82_blue:
        col[emap[(min(u, v), max(u, v))]] = 1
    assert is_2_degenerate(14, es)[0]
    assert set(graph_degrees(14, es)) == {2, 4}
    assert verify_2lf(14, es, col)[0]
    return 14, es, col, 11


def build_g82_tube(L: int):
    """
    2-degenerate {2,4}-regular family extending g82 by L K_{2,2} corridor rungs
    capped with Twin-C4 {u0, u1} (|V2|=3: p=11 at left, {u0,u1} at far right).
    """
    _, es_g82, col_g82, p = build_g82_2deg_witness()
    emap_g82 = {e: i for i, e in enumerate(es_g82)}
    es = list(es_g82)
    prev = (12, 13)
    nxt = 14
    for _ in range(L):
        a, b = nxt, nxt + 1
        nxt += 2
        es.extend([(prev[0], a), (prev[0], b), (prev[1], a), (prev[1], b)])
        prev = (a, b)
    u0, u1 = nxt, nxt + 1
    es.extend([(u0, prev[0]), (u0, prev[1]), (u1, prev[0]), (u1, prev[1])])
    nt = nxt + 2
    et = normalize_edges(es)
    degs = graph_degrees(nt, et)
    assert is_2_degenerate(nt, et)[0] and set(degs) == {2, 4}
    et_map = {e: i for i, e in enumerate(et)}
    with IncrementalTwoLF(nt, et) as S:
        for e in es_g82:
            ei = et_map[e]
            c = col_g82[emap_g82[e]]
            S.solver.add_clause([(ei + 1) if c == 0 else -(ei + 1)])
        S.add_bichrom_deg2_clause(u0)
        S.add_bichrom_deg2_clause(u1)
        ok, col_ext = S.solve()
        assert ok and verify_2lf(nt, et, col_ext)[0]
    return nt, et, col_ext, p


def build_tube_k22(L: int):
    """
    Triangle-free 2-degenerate {2,4}-regular C4-corridor of L rungs capped on both
    ends by Twin-C4s with middle edge (2m, 2m+2) subdivided by p (|V2|=5).
    """
    edges = []
    for i in range(L - 1):
        a, b = 2 * i, 2 * i + 1
        c, d = 2 * (i + 1), 2 * (i + 1) + 1
        edges.extend([(a, c), (a, d), (b, c), (b, d)])
    n = 2 * L
    u0, u1, v0, v1 = n, n + 1, n + 2, n + 3
    edges.extend([(u0, 0), (u0, 1), (u1, 0), (u1, 1)])
    edges.extend([(v0, 2 * (L - 1)), (v0, 2 * (L - 1) + 1), (v1, 2 * (L - 1)), (v1, 2 * (L - 1) + 1)])
    m = L // 2
    edges.remove((2 * m, 2 * (m + 1)))
    p = n + 4
    edges.extend([(2 * m, p), (p, 2 * (m + 1))])
    et = normalize_edges(edges)
    nt = n + 5
    degs = graph_degrees(nt, et)
    assert is_2_degenerate(nt, et)[0] and set(degs) == {2, 4}
    return nt, et, p


def orient_to_sub2reg_coloring(
    n: int, edges: list[tuple[int, int]], out_adj: list[list[int]], in_adj: list[list[int]]
) -> list[int]:
    """
    O(m) 2-edge-coloring of the bipartite V_out x V_in split graph induced by
    a balanced orientation (outdeg <= 2, indeg <= 2), yielding sub-2-regularity.
    """
    adjL = [[] for _ in range(n)]
    adjR = [[] for _ in range(n)]
    emap = {(min(u, v), max(u, v)): i for i, (u, v) in enumerate(edges)}
    for u in range(n):
        for v in out_adj[u]:
            ei = emap[(min(u, v), max(u, v))]
            adjL[u].append((v, ei))
            adjR[v].append((u, ei))
    colors = [-1] * len(edges)
    for start_side, deg_target in ((0, 1), (1, 1), (0, 2)):
        for s in range(n):
            adj_s = adjL if start_side == 0 else adjR
            if deg_target == 1 and len(adj_s[s]) != 1:
                continue
            for _, ei0 in adj_s[s]:
                if colors[ei0] != -1:
                    continue
                cur_side = start_side
                cur_v = s
                c = 0
                while True:
                    cur_adj = adjL if cur_side == 0 else adjR
                    nxt = None
                    for nb, ei in cur_adj[cur_v]:
                        if colors[ei] == -1:
                            nxt = (nb, ei)
                            break
                    if nxt is None:
                        break
                    nb, ei = nxt
                    colors[ei] = c
                    c = 1 - c
                    cur_side = 1 - cur_side
                    cur_v = nb
    assert all(c in (0, 1) for c in colors)
    adj = adj_list(n, edges)
    for v in range(n):
        r = sum(1 for _, ei in adj[v] if colors[ei] == 0)
        b = len(adj[v]) - r
        assert r <= 2 and b <= 2, f"Sub-2-reg violated at v={v}: ({r}, {b})"
    return colors


def is_sub2reg_valid(n: int, edges: list[tuple[int, int]], adj, colors: list[int]) -> bool:
    for v in range(n):
        r = sum(1 for _, ei in adj[v] if colors[ei] == 0)
        b = len(adj[v]) - r
        if r > 2 or b > 2:
            return False
    return True


def at_open_reduce(
    n: int, edges: list[tuple[int, int]], init_colors: list[int], max_steps: int = 48
) -> tuple[bool, int, int, list[int]]:
    """
    Iteratively break monochromatic cycles via open V2-to-V2 alternating trails
    T1 + [e0] + T2 (strictly reducing |mono_cycles|), with optional closed-cycle fallback
    for telemetry.
    """
    colors = list(init_colors)
    adj = adj_list(n, edges)
    degs = [len(adj[v]) for v in range(n)]
    v2_set = {v for v in range(n) if degs[v] == 2}
    if not v2_set:
        cycs0 = find_all_mono_cycles(n, edges, colors)
        return (len(cycs0) == 0), 0, 0, colors

    open_steps = 0
    closed_fallback = 0
    for _ in range(max_steps):
        cycs = find_all_mono_cycles(n, edges, colors)
        if not cycs:
            assert verify_2lf(n, edges, colors)[0]
            return True, open_steps, closed_fallback, colors
        c_old = len(cycs)

        def _half_trails(start: int, init_c: int, forbid: set[int], max_d: int = 12, hit_cap: int = 6):
            out = []
            if start in v2_set:
                return [[]]
            used = set(forbid)
            pe = []

            def _dfs(x: int, last_c: int, rem: int, budget: list[int]):
                if len(out) >= hit_cap or budget[0] <= 0:
                    return
                budget[0] -= 1
                if x in v2_set and pe:
                    out.append(list(pe))
                    return
                if rem == 0:
                    return
                need = 1 - last_c
                for y, ei in adj[x]:
                    if ei in used or colors[ei] != need:
                        continue
                    used.add(ei)
                    pe.append(ei)
                    _dfs(y, need, rem - 1, budget)
                    pe.pop()
                    used.remove(ei)

            for d in range(1, max_d + 1):
                _dfs(start, init_c, d, [30000])
                if out:
                    break
            return out

        found_open = None
        for c_cyc, cyc_es in cycs:
            for e0 in sorted(cyc_es):
                u0, v0 = edges[e0]
                t1s = _half_trails(u0, c_cyc, {e0}, max_d=14, hit_cap=8)
                for t1 in t1s:
                    t2s = _half_trails(v0, c_cyc, {e0} | set(t1), max_d=14, hit_cap=8)
                    for t2 in t2s:
                        nc = list(colors)
                        for ei in t1:
                            nc[ei] = 1 - nc[ei]
                        nc[e0] = 1 - nc[e0]
                        for ei in t2:
                            nc[ei] = 1 - nc[ei]
                        if not is_sub2reg_valid(n, edges, adj, nc):
                            continue
                        if len(find_all_mono_cycles(n, edges, nc)) < c_old:
                            found_open = nc
                            break
                    if found_open is not None:
                        break
                if found_open is not None:
                    break
            if found_open is not None:
                break

        if found_open is not None:
            colors = found_open
            open_steps += 1
            continue

        # Fallback check: closed alternating cycle through a cycle edge
        found_closed = None
        for c_cyc, cyc_es in cycs:
            for e0 in sorted(cyc_es)[:6]:
                u0, v0 = edges[e0]
                used = {e0}
                pe = [e0]

                def _dfs_cyc(x: int, last_c: int, rem: int, budget: list[int]):
                    nonlocal found_closed
                    if found_closed is not None or budget[0] <= 0:
                        return
                    budget[0] -= 1
                    need = 1 - last_c
                    if rem == 0:
                        return
                    for y, ei in adj[x]:
                        if ei in used or colors[ei] != need:
                            continue
                        if y == u0 and need == (1 - c_cyc):
                            nc = list(colors)
                            for fei in pe:
                                nc[fei] = 1 - nc[fei]
                            nc[ei] = 1 - nc[ei]
                            if is_sub2reg_valid(n, edges, adj, nc) and len(find_all_mono_cycles(n, edges, nc)) < c_old:
                                found_closed = nc
                                return
                        used.add(ei)
                        pe.append(ei)
                        _dfs_cyc(y, need, rem - 1, budget)
                        pe.pop()
                        used.remove(ei)

                for d in range(3, 14, 2):
                    _dfs_cyc(v0, c_cyc, d, [40000])
                    if found_closed is not None:
                        break
                if found_closed is not None:
                    break
            if found_closed is not None:
                break

        if found_closed is not None:
            colors = found_closed
            closed_fallback += 1
        else:
            return False, open_steps, closed_fallback, colors

    return False, open_steps, closed_fallback, colors


def find_at_i1_trail(
    n: int,
    edges: list[tuple[int, int]],
    colors: list[int],
    p: int,
    max_simple_depth: int = 20,
    max_trail_depth: int = 24,
) -> tuple[str, int]:
    """
    Search for an alternating edge-trail starting from mono deg-2 vertex p to V2 \\ {p}
    yielding a verified 2-LF making p bichromatic:
      returns ('simple', len) | ('trail_only', len) | ('fail', 0).
    """
    adj = adj_list(n, edges)
    degs = [len(adj[v]) for v in range(n)]
    assert degs[p] == 2
    c0 = colors[adj[p][0][1]]
    assert colors[adj[p][1][1]] == c0, "p must be monochromatic"
    assert verify_2lf(n, edges, colors)[0], "initial coloring must be valid 2-LF"
    v2_set = {v for v in range(n) if degs[v] == 2}

    def _search(non_simple: bool, max_d: int, node_cap: int):
        for d in range(1, max_d + 1):
            used_e = [False] * len(edges)
            vis_v = [False] * n
            vis_v[p] = True
            pe = []
            budget = [node_cap]

            def _dfs(u: int, last_c: int, rem: int):
                if budget[0] <= 0:
                    return None
                budget[0] -= 1
                if u != p and u in v2_set:
                    nc = list(colors)
                    for ei in pe:
                        nc[ei] = 1 - nc[ei]
                    if verify_2lf(n, edges, nc)[0]:
                        p_cols = {nc[adj[p][0][1]], nc[adj[p][1][1]]}
                        if len(p_cols) == 2:
                            return list(pe)
                if rem == 0:
                    return None
                need = 1 - last_c
                for v, ei in adj[u]:
                    if used_e[ei] or colors[ei] != need:
                        continue
                    if not non_simple and vis_v[v]:
                        continue
                    if non_simple and v == p:
                        continue
                    used_e[ei] = True
                    was_v = vis_v[v]
                    vis_v[v] = True
                    pe.append(ei)
                    res = _dfs(v, need, rem - 1)
                    if res is not None:
                        return res
                    pe.pop()
                    used_e[ei] = False
                    vis_v[v] = was_v
                return None

            for v, ei in adj[p]:
                used_e[ei] = True
                vis_v[v] = True
                pe.append(ei)
                res = _dfs(v, c0, d - 1)
                if res is not None:
                    return res
                pe.pop()
                used_e[ei] = False
                vis_v[v] = False
        return None

    sp = _search(False, max_simple_depth, 120000)
    if sp is not None:
        return ("simple", len(sp))
    tr = _search(True, max_trail_depth, 220000)
    if tr is not None:
        return ("trail_only", len(tr))
    return ("fail", 0)


def sample_mono_p_colorings(
    n: int,
    edges: list[tuple[int, int]],
    p: int,
    max_samples: int = 4,
    unique_mono: bool = False,
) -> list[list[int]]:
    degs = graph_degrees(n, edges)
    out = []
    with IncrementalTwoLF(n, edges) as S:
        e0, e1 = S.adj[p][0][1], S.adj[p][1][1]
        S.solver.add_clause([e0 + 1, -(e1 + 1)])
        S.solver.add_clause([-(e0 + 1), e1 + 1])
        if unique_mono:
            for v in range(n):
                if v != p and degs[v] == 2:
                    S.add_bichrom_deg2_clause(v)
        for _ in range(max_samples):
            ok, col = S.solve()
            if not ok:
                break
            assert verify_2lf(n, edges, col)[0]
            out.append(col)
            S.solver.add_clause([-(i + 1) if col[i] else (i + 1) for i in range(len(edges))])
    return out


def gen_deep_v4_c0_eq_1(rng: random.Random, target_count: int = 40):
    """
    Generate 40 sub-2-regular states on {2,4}-regular 2-degenerate graphs having
    EXACTLY c0=1 monochromatic cycle strictly inside V4 (every vertex on cycle has deg 4).
    """
    states = []
    seen_keys = set()
    attempts = 0
    while len(states) < target_count and attempts < 400:
        attempts += 1
        nn, en = gen_native_even24_graph(18 + (attempts % 10), rng)
        degs = graph_degrees(nn, en)
        adj = adj_list(nn, en)
        v4_set = {v for v in range(nn) if degs[v] == 4}
        # Find a simple short cycle inside V4
        adj_v4 = {u: [v for v, _ in adj[u] if v in v4_set] for u in v4_set}
        emap = {(min(u, v), max(u, v)): i for i, (u, v) in enumerate(en)}
        cyc_edges = None
        v4_list = list(v4_set)
        rng.shuffle(v4_list)
        for s in v4_list[:8]:
            # BFS for shortest cycle through s inside V4
            parent = {s: -1}
            dist = {s: 0}
            q = deque([s])
            found_pair = None
            while q and found_pair is None:
                u = q.popleft()
                for w in adj_v4[u]:
                    if w not in dist:
                        dist[w] = dist[u] + 1
                        parent[w] = u
                        q.append(w)
                    elif w != parent[u] and dist[u] + dist[w] + 1 >= 3:
                        # check ancestor disjointness up to s
                        pu, pw = [], []
                        x = u
                        while x != -1:
                            pu.append(x); x = parent[x]
                        y = w
                        while y != -1:
                            pw.append(y); y = parent[y]
                        if set(pu).intersection(pw) == {s}:
                            verts = pu[::-1] + pw[:-1]
                            found_pair = verts
                            break
            if found_pair is not None:
                cyc_edges = [
                    emap[(min(found_pair[i], found_pair[(i + 1) % len(found_pair)]),
                          max(found_pair[i], found_pair[(i + 1) % len(found_pair)]))]
                    for i in range(len(found_pair))
                ]
                break
        if cyc_edges is None:
            continue

        # Solve balanced sub-2-regular coloring forcing `cyc_edges` to color 0,
        # iteratively blocking EXTRA mono cycles while preserving the target V4 cycle!
        target_set = set(cyc_edges)
        with Cadical195() as sol:
            from itertools import combinations
            for v in range(nn):
                evars = [ei + 1 for _, ei in adj[v]]
                if len(evars) == 4:
                    for trip in combinations(evars, 3):
                        sol.add_clause([-x for x in trip])
                        sol.add_clause([x for x in trip])
            for ei in cyc_edges:
                sol.add_clause([ei + 1])
            # Also push deg-2 vertices bichromatic when possible to keep cycle isolated in V4
            for v in range(nn):
                if degs[v] == 2:
                    a, b = adj[v][0][1] + 1, adj[v][1][1] + 1
                    sol.add_clause([a, b])
                    sol.add_clause([-a, -b])
            for _ in range(25):
                if not sol.solve():
                    break
                model = sol.get_model()
                val_map = {abs(lit): (lit > 0) for lit in model}
                col = [0 if val_map.get(i + 1, True) else 1 for i in range(len(en))]
                cycs = find_all_mono_cycles(nn, en, col)
                if len(cycs) == 1 and set(cycs[0][1]) == target_set:
                    cyc_verts = {v for ei in target_set for v in en[ei]}
                    assert all(degs[v] == 4 for v in cyc_verts)
                    assert is_sub2reg_valid(nn, en, adj, col)
                    key = (nn, tuple(en), tuple(col))
                    if key not in seen_keys:
                        seen_keys.add(key)
                        states.append((f"deep_v4_{len(states)}", nn, en, col))
                    break
                blocked = False
                for c, ce in cycs:
                    if set(ce) != target_set:
                        sol.add_clause([-(ei + 1) if c == 0 else (ei + 1) for ei in ce])
                        blocked = True
                if not blocked:
                    break
    return states


def run_part16a(rng: random.Random) -> dict:
    t0 = time.monotonic()
    _, suites, benches, _ = build_phase8c_suites()
    suite_map = {nm: cases for nm, cases in suites}

    def _run_batch(label: str, items):
        tested = 0
        already_zero = 0
        cleared = 0
        pure_open_cleared = 0
        stuck = 0
        tot_init_cycs = 0
        tot_open_steps = 0
        tot_closed_fallback = 0
        max_steps_seen = 0
        for name, n, edges, init_col in items:
            tested += 1
            cycs = find_all_mono_cycles(n, edges, init_col)
            c0 = len(cycs)
            tot_init_cycs += c0
            if c0 == 0:
                already_zero += 1
                cleared += 1
                pure_open_cleared += 1
                assert verify_2lf(n, edges, init_col)[0]
                continue
            ok, op_st, cl_st, fin_col = at_open_reduce(n, edges, init_col)
            tot_open_steps += op_st
            tot_closed_fallback += cl_st
            max_steps_seen = max(max_steps_seen, op_st + cl_st)
            if ok:
                assert verify_2lf(n, edges, fin_col)[0]
                cleared += 1
                if cl_st == 0:
                    pure_open_cleared += 1
            else:
                stuck += 1
        return {
            "label": label,
            "tested": tested,
            "already_c0_zero": already_zero,
            "cleared": cleared,
            "pure_open_cleared": pure_open_cleared,
            "stuck": stuck,
            "tot_init_cycs": tot_init_cycs,
            "tot_open_steps": tot_open_steps,
            "tot_closed_fallback_steps": tot_closed_fallback,
            "max_steps_per_graph": max_steps_seen,
        }

    # 1. Native even24 (80)
    nat_items = []
    for i in range(80):
        nn, en = gen_native_even24_graph(18 + (i % 12), rng)
        oa, ia = build_eulerian_orientation(nn, en, rng)
        col = orient_to_sub2reg_coloring(nn, en, oa, ia)
        nat_items.append((f"nat_{i}", nn, en, col))

    # 2. Lifted benchmarks_13 (13)
    b13_items = []
    for bname, bn, bes in get_13_benchmarks():
        nl, el = lift_to_evenDeg24(bn, bes)
        oa, ia = build_eulerian_orientation(nl, el, rng)
        col = orient_to_sub2reg_coloring(nl, el, oa, ia)
        b13_items.append((f"lift_{bname}", nl, el, col))

    # 3. Lifted Phase 8C sample (20 each from k23e_maximal_200, nonmax_200, glued_blocks_100)
    p8c_items = []
    for sname in ("k23e_maximal_200", "nonmax_200", "glued_blocks_100"):
        for cname, cn, ces, _ in suite_map[sname][:20]:
            nl, el = lift_to_evenDeg24(cn, ces)
            oa, ia = build_eulerian_orientation(nl, el, rng)
            col = orient_to_sub2reg_coloring(nl, el, oa, ia)
            p8c_items.append((f"lift_{cname}", nl, el, col))

    # 4. Lifted high-girth (20 girth>=5 + 20 girth>=7)
    hg_items = []
    for min_g in (5, 7):
        for i in range(20):
            gn, ge = gen_high_girth_2deg(18, min_g, rng)
            nl, el = lift_to_evenDeg24(gn, ge)
            oa, ia = build_eulerian_orientation(nl, el, rng)
            col = orient_to_sub2reg_coloring(nl, el, oa, ia)
            hg_items.append((f"lift_g{min_g}_{i}", nl, el, col))

    # 5. Deep V4 c0=1 states (40)
    deep_v4_items = gen_deep_v4_c0_eq_1(rng, target_count=40)

    # 6. H123 negative control (balanced orientation + orient_to_sub2reg_coloring -> |V2|=0, c0 > 0, stuck)
    fn27, fes27, ports27 = make_truncated_fragment(set(range(9)))
    n82, e82 = glue_3_copies_with_x0(fn27, fes27, ports27)
    n123, e_q123 = line_graph(n82, e82)
    e_h123, _ = build_valid_submatching_for_s23(n123, e_q123, 3, rng)
    oa_h, ia_h = pebble_outdeg_le2_v4_eq2(n123, e_h123)
    oa_h, ia_h, _ = upgrade_to_balanced_in2_out2(n123, e_h123, oa_h, ia_h)
    col_h123 = orient_to_sub2reg_coloring(n123, e_h123, oa_h, ia_h)
    h123_cycs = len(find_all_mono_cycles(n123, e_h123, col_h123))
    h123_degs = graph_degrees(n123, e_h123)
    h123_v2 = sum(1 for d in h123_degs if d == 2)
    ok_h123, op_h, cl_h, _ = at_open_reduce(n123, e_h123, col_h123)

    batches = [
        _run_batch("native_even24_80", nat_items),
        _run_batch("lifted_benchmarks_13", b13_items),
        _run_batch("lifted_phase8c_60", p8c_items),
        _run_batch("lifted_high_girth_40", hg_items),
        _run_batch("deep_v4_planted_c0_eq_1", deep_v4_items),
    ]
    h123_ctrl = {
        "n": n123,
        "m": len(e_h123),
        "is_2_degenerate": is_2_degenerate(n123, e_h123)[0],
        "is_23_sparse": is_23_sparse_exact(n123, e_h123),
        "v2_count": h123_v2,
        "orient_sub2reg_init_cycs": h123_cycs,
        "at_open_cleared": ok_h123,
        "at_open_steps": op_h,
    }
    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "batches": batches,
        "h123_negative_control": h123_ctrl,
    }


def run_part16b(rng: random.Random) -> dict:
    t0 = time.monotonic()
    _, _, _, bench_by_name = build_phase8c_suites()

    def _run_i1_batch(label: str, graph_list, unique_mono: bool = False, max_samples_per_graph: int = 3):
        graphs_tested = 0
        states_tested = 0
        unique_mono_unsat_graphs = 0
        simple_ok = 0
        trail_only_ok = 0
        fail = 0
        max_len = 0
        max_dist = 0
        for gname, n, edges in graph_list:
            graphs_tested += 1
            degs = graph_degrees(n, edges)
            assert is_2_degenerate(n, edges)[0] and set(degs) <= {2, 4}
            v2s = [v for v in range(n) if degs[v] == 2]
            if not v2s:
                continue
            p = v2s[0]
            cols = sample_mono_p_colorings(n, edges, p, max_samples=max_samples_per_graph, unique_mono=unique_mono)
            if not cols and unique_mono:
                unique_mono_unsat_graphs += 1
                continue
            d2 = dist_to_other_v2(n, edges, p)
            max_dist = max(max_dist, d2)
            for col in cols:
                states_tested += 1
                kind, ln = find_at_i1_trail(n, edges, col, p)
                if kind == "simple":
                    simple_ok += 1
                    max_len = max(max_len, ln)
                elif kind == "trail_only":
                    trail_only_ok += 1
                    max_len = max(max_len, ln)
                else:
                    fail += 1
        return {
            "label": label,
            "unique_mono": unique_mono,
            "graphs_tested": graphs_tested,
            "unique_mono_unsat_graphs": unique_mono_unsat_graphs,
            "states_tested": states_tested,
            "simple_path_ok": simple_ok,
            "trail_only_ok": trail_only_ok,
            "fail": fail,
            "max_trail_len": max_len,
            "max_dist_to_V2": max_dist,
        }

    # Native {2,4} (30 graphs x 4)
    nat_graphs = [(f"nat_{i}", *gen_native_even24_graph(18 + (i % 10), rng)) for i in range(30)]
    # Lifted benchmarks_13
    b13_graphs = [(f"lift_{nm}", *lift_to_evenDeg24(n, es)) for nm, n, es in get_13_benchmarks()]
    # Lifted non-bipartite meshes (note: 4th tuple elem is R*C int!)
    raw_meshes = build_nonbipartite_meshes(bench_by_name, rng)
    mesh_graphs = [(f"lift_{nm}", *lift_to_evenDeg24(mn, mes)) for nm, mn, mes, _rc in raw_meshes]
    # Lifted high girth (15 g5 + 15 g7)
    hg_graphs = (
        [(f"lift_g5_{i}", *lift_to_evenDeg24(*gen_high_girth_2deg(16, 5, rng))) for i in range(15)]
        + [(f"lift_g7_{i}", *lift_to_evenDeg24(*gen_high_girth_2deg(18, 7, rng))) for i in range(15)]
    )

    batches = [
        _run_i1_batch("native_even24_30", nat_graphs, unique_mono=False, max_samples_per_graph=4),
        _run_i1_batch("native_even24_30_unique_mono", nat_graphs, unique_mono=True, max_samples_per_graph=4),
        _run_i1_batch("lifted_benchmarks_13", b13_graphs, unique_mono=False, max_samples_per_graph=4),
        _run_i1_batch("lifted_nonbipartite_meshes_8", mesh_graphs, unique_mono=False, max_samples_per_graph=4),
        _run_i1_batch("lifted_high_girth_30", hg_graphs, unique_mono=False, max_samples_per_graph=4),
    ]

    # Triangle-free Tube_k22(L) for L in (5, 7, 9, 12), unique_mono=True
    tube_k22_res = []
    for L in (5, 7, 9, 12):
        nt, et, pt = build_tube_k22(L)
        cols = sample_mono_p_colorings(nt, et, pt, max_samples=20, unique_mono=True)
        d2 = dist_to_other_v2(nt, et, pt)
        sp_ok = tr_ok = fl = mlen = 0
        for col in cols:
            kind, ln = find_at_i1_trail(nt, et, col, pt, max_simple_depth=24, max_trail_depth=26)
            mlen = max(mlen, ln)
            if kind == "simple":
                sp_ok += 1
            elif kind == "trail_only":
                tr_ok += 1
            else:
                fl += 1
        tube_k22_res.append({
            "L": L,
            "n": nt,
            "m": len(et),
            "v2_count": sum(1 for d in graph_degrees(nt, et) if d == 2),
            "dist_to_V2": d2,
            "states_tested": len(cols),
            "simple_path_ok": sp_ok,
            "trail_only_ok": tr_ok,
            "fail": fl,
            "max_trail_len": mlen,
        })

    # Explicit 2-degenerate {2,4}-regular simple-vs-trail separation witnesses: g82 & g82_tube(L)
    sep_witnesses = []
    ng, eg, col_g, pg = build_g82_2deg_witness()
    kind_g, len_g = find_at_i1_trail(ng, eg, col_g, pg, max_simple_depth=22, max_trail_depth=24)
    sep_witnesses.append({
        "name": "g82",
        "n": ng,
        "m": len(eg),
        "is_2_degenerate": True,
        "deg_set": sorted(set(graph_degrees(ng, eg))),
        "v2_count": 3,
        "p": pg,
        "dist_to_V2": dist_to_other_v2(ng, eg, pg),
        "result": kind_g,
        "trail_len": len_g,
    })
    for L in (5, 7, 9, 12):
        nt, et, col_t, pt = build_g82_tube(L)
        kind_t, len_t = find_at_i1_trail(nt, et, col_t, pt, max_simple_depth=16 + 2 * L, max_trail_depth=18 + 2 * L)
        sep_witnesses.append({
            "name": f"g82_tube_L{L}",
            "L": L,
            "n": nt,
            "m": len(et),
            "is_2_degenerate": True,
            "deg_set": sorted(set(graph_degrees(nt, et))),
            "v2_count": 3,
            "p": pt,
            "dist_to_V2": dist_to_other_v2(nt, et, pt),
            "result": kind_t,
            "trail_len": len_t,
        })

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "batches": batches,
        "tube_k22": tube_k22_res,
        "separation_witnesses": sep_witnesses,
    }


def _random_3reg(n: int, rng: random.Random) -> list[tuple[int, int]] | None:
    for _ in range(80):
        stubs = [v for v in range(n) for _ in range(3)]
        rng.shuffle(stubs)
        ok = True
        eset = set()
        for i in range(0, len(stubs), 2):
            u, v = stubs[i], stubs[i + 1]
            if u == v:
                ok = False; break
            e = (min(u, v), max(u, v))
            if e in eset:
                ok = False; break
            eset.add(e)
        if ok:
            return sorted(eset)
    return None


def _bounded_2lf_check(
    n: int, edges: list[tuple[int, int]], extra_clauses=None, timeout_s: float = 2.0
) -> str:
    t0 = time.monotonic()
    with IncrementalTwoLF(n, edges, "cadical195") as S:
        if extra_clauses is not None:
            extra_clauses(S)
        iters = 0
        while True:
            if time.monotonic() - t0 > timeout_s:
                return "capped"
            iters += 1
            if not S.solver.solve():
                return "UNSAT"
            model = S.solver.get_model()
            val_map = {abs(lit): (lit > 0) for lit in model}
            colors = [0 if val_map.get(i + 1, True) else 1 for i in range(S.m)]
            cycs = find_all_mono_cycles(S.n, S.edges, colors)
            if not cycs:
                assert verify_2lf(n, edges, colors)[0]
                return "SAT"
            for c, cyc in cycs:
                if c == 0:
                    S.solver.add_clause([-(ei + 1) for ei in cyc])
                else:
                    S.solver.add_clause([(ei + 1) for ei in cyc])


def run_part16c(rng: random.Random) -> dict:
    t0 = time.monotonic()

    # 1. Explicit G17 witnesses (n=17, m=31, non-2-deg, non-(2,3)-sparse, deg(p)=2)
    k44_2adj = [(u, 4 + v) for u in range(4) for v in range(4) if (u, v) not in ((0, 0), (0, 1))]
    es_g17_bip = normalize_edges(
        k44_2adj + [(u + 8, v + 8) for u, v in k44_2adj] + [(4, 12), (5, 16), (13, 16)]
    )
    grfeg = [
        (0, 4), (1, 4), (0, 5), (1, 5), (2, 5), (0, 6), (1, 6), (2, 6),
        (3, 6), (0, 7), (1, 7), (3, 7), (5, 7), (2, 3),
    ]
    es_g17_nonbip = normalize_edges(
        grfeg + [(u + 8, v + 8) for u, v in grfeg] + [(2, 10), (3, 16), (11, 16)]
    )
    g17_witnesses = []
    for gname, es17 in (
        ("G17_bipartite_even24", es_g17_bip),
        ("G17_nonbipartite_even24", es_g17_nonbip),
    ):
        degs17 = graph_degrees(17, es17)
        assert len(es17) == 31 and degs17[16] == 2 and max(degs17) <= 4
        is2d = is_2_degenerate(17, es17)[0]
        is23 = is_23_sparse_exact(17, es17)
        ok_pl, col_pl = cross_check_plain_2lf(17, es17)
        assert ok_pl and verify_2lf(17, es17, col_pl)[0]

        def _i1_p16(S):
            act = S._new_var()
            S.add_bichrom_deg2_clause(16, act)
            return [act]

        ok_i1, _ = cross_check_unsat(17, es17, _i1_p16)
        assert is2d is False and is23 is False and ok_i1 is False
        g17_witnesses.append({
            "name": gname,
            "n": 17,
            "m": len(es17),
            "deg_set": sorted(set(degs17)),
            "p": 16,
            "is_2_degenerate": is2d,
            "is_23_sparse": is23,
            "plain_2lf_sat": ok_pl,
            "I1_at_p_sat_dual": ok_i1,
        })

    # 2. 100 distinct non-2-degenerate (2,3)-sparse max_deg <= 4 graphs with deg(p)=2 & plain_2lf=True
    cores = [
        (6, [(u, 3 + v) for u in range(3) for v in range(3)]),  # K3,3
        (6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]),  # Prism
        (8, [(0, 1), (1, 2), (2, 3), (0, 3), (4, 5), (5, 6), (6, 7), (4, 7), (0, 4), (1, 5), (2, 6), (3, 7)]),  # Q3
        (10, [(0,1),(1,2),(2,3),(3,4),(0,4),(5,7),(7,9),(6,9),(6,8),(5,8),(0,5),(1,6),(2,7),(3,8),(4,9)]),  # Petersen
    ]
    for sz in (8, 10, 12, 14):
        for _ in range(10):
            r3 = _random_3reg(sz, rng)
            if r3 is not None and not is_2_degenerate(sz, r3)[0] and is_23_sparse_exact(sz, r3):
                cores.append((sz, r3))

    sparse23_pool = []
    seen = set()
    attempts = 0
    while len(sparse23_pool) < 100 and attempts < 1200:
        attempts += 1
        cn, ces = rng.choice(cores)
        es = list(ces)
        n = cn
        # Optionally glue a second small core via 1 or 2 bridge edges
        if rng.random() < 0.45:
            c2n, c2es = rng.choice(cores[:6])
            es.extend((u + n, v + n) for u, v in c2es)
            u_a = rng.randrange(n)
            v_b = n + rng.randrange(c2n)
            es.append((u_a, v_b))
            n += c2n
        # Optionally add 1..4 sparse edges between deg <= 3 vertices
        degs = graph_degrees(n, es)
        eset = set(normalize_edges(es))
        for _ in range(rng.randint(0, 4)):
            low = [v for v in range(n) if degs[v] <= 3]
            if len(low) < 2:
                break
            a, b = rng.sample(low, 2)
            pair = (min(a, b), max(a, b))
            if pair not in eset:
                cand = sorted(eset | {pair})
                if is_23_sparse_exact(n, cand):
                    eset.add(pair)
                    degs[a] += 1
                    degs[b] += 1
        # Attach p = n to two deg <= 3 non-adjacent/distinct vertices
        low = [v for v in range(n) if degs[v] <= 3]
        if len(low) < 2:
            continue
        u, v = rng.sample(low, 2)
        p = n
        n_fin = n + 1
        es_fin = normalize_edges(list(eset) + [(u, p), (v, p)])
        key = (n_fin, tuple(es_fin))
        if key in seen:
            continue
        if is_2_degenerate(n_fin, es_fin)[0]:
            continue
        if max(graph_degrees(n_fin, es_fin)) > 4:
            continue
        if not is_23_sparse_exact(n_fin, es_fin):
            continue
        ok_pl, col_pl = cross_check_plain_2lf(n_fin, es_fin)
        if not ok_pl:
            continue
        seen.add(key)
        sparse23_pool.append((n_fin, es_fin, p))

    sp23_i1_sat = 0
    sp23_i1_unsat = 0
    for n_fin, es_fin, p in sparse23_pool:
        def _chk_p(S, pv=p):
            act = S._new_var()
            S.add_bichrom_deg2_clause(pv, act)
            return [act]
        ok_i1, col_i1 = cross_check_unsat(n_fin, es_fin, _chk_p)
        if ok_i1:
            assert verify_2lf(n_fin, es_fin, col_i1)[0]
            sp23_i1_sat += 1
        else:
            sp23_i1_unsat += 1

    # 3. H123 minus 1..2 edges creating a deg(p)=2 vertex
    fn27, fes27, ports27 = make_truncated_fragment(set(range(9)))
    n82, e82 = glue_3_copies_with_x0(fn27, fes27, ports27)
    n123, e_q123 = line_graph(n82, e82)
    e_h123, _ = build_valid_submatching_for_s23(n123, e_q123, 3, rng)
    adj_h = adj_list(n123, e_h123)
    deg3_h = [v for v in range(n123) if len(adj_h[v]) == 3]
    deg4_h = [v for v in range(n123) if len(adj_h[v]) == 4]

    h123_1del_cases = []
    used_1del = set()
    for p in deg3_h * 3:
        if len(h123_1del_cases) >= 10:
            break
        for _, ei in adj_h[p]:
            if ei in used_1del:
                continue
            used_1del.add(ei)
            es_sub = [e for j, e in enumerate(e_h123) if j != ei]
            assert not is_2_degenerate(n123, es_sub)[0]
            assert is_23_sparse_exact(n123, es_sub)
            assert len([e for e in es_sub if p in e]) == 2
            pl_res = _bounded_2lf_check(n123, es_sub, timeout_s=1.0)
            i1_res = "skipped_plain_unsat_or_cap"
            if pl_res == "SAT":
                i1_res = _bounded_2lf_check(
                    n123, es_sub, extra_clauses=lambda S, pv=p: S.add_bichrom_deg2_clause(pv), timeout_s=1.0
                )
            h123_1del_cases.append({"p": p, "plain_2lf": pl_res, "i1_at_p": i1_res})
            break

    h123_2del_cases = []
    rng.shuffle(deg4_h)
    for p in deg4_h[:10]:
        eis = [ei for _, ei in adj_h[p]]
        del_pair = tuple(rng.sample(eis, 2))
        es_sub = [e for j, e in enumerate(e_h123) if j not in del_pair]
        assert not is_2_degenerate(n123, es_sub)[0]
        assert is_23_sparse_exact(n123, es_sub)
        assert len([e for e in es_sub if p in e]) == 2
        pl_res = _bounded_2lf_check(n123, es_sub, timeout_s=1.0)
        i1_res = "skipped_plain_unsat_or_cap"
        if pl_res == "SAT":
            i1_res = _bounded_2lf_check(
                n123, es_sub, extra_clauses=lambda S, pv=p: S.add_bichrom_deg2_clause(pv), timeout_s=1.0
            )
        h123_2del_cases.append({"p": p, "plain_2lf": pl_res, "i1_at_p": i1_res})

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "g17_witnesses": g17_witnesses,
        "sparse23_non2deg_100": {
            "count": len(sparse23_pool),
            "n_range": [min(x[0] for x in sparse23_pool), max(x[0] for x in sparse23_pool)],
            "i1_at_p_sat": sp23_i1_sat,
            "i1_at_p_unsat": sp23_i1_unsat,
        },
        "h123_minus_edges_deg2": {
            "one_edge_deletions": {
                "tested": len(h123_1del_cases),
                "plain_counts": dict(Counter(x["plain_2lf"] for x in h123_1del_cases)),
                "i1_counts": dict(Counter(x["i1_at_p"] for x in h123_1del_cases)),
            },
            "two_edge_deletions": {
                "tested": len(h123_2del_cases),
                "plain_counts": dict(Counter(x["plain_2lf"] for x in h123_2del_cases)),
                "i1_counts": dict(Counter(x["i1_at_p"] for x in h123_2del_cases)),
            },
        },
    }


def min_hamming_i1(n: int, edges: list[tuple[int, int]], col: list[int], p: int) -> tuple[int, list[int]]:
    """Compute exact minimum Hamming distance k_min = min |col (+) col'| over p-bichromatic 2-LFs."""
    m = len(edges)
    dlits = [(i + 1) if col[i] == 1 else -(i + 1) for i in range(m)]
    with IncrementalTwoLF(n, edges, "cadical195") as S:
        S.add_bichrom_deg2_clause(p)
        for k in range(1, m + 1):
            act_k = S._new_var()
            cnf = CardEnc.atmost(lits=dlits, bound=k, top_id=S.next_var - 1)
            S.next_var = max(S.next_var, cnf.nv + 1)
            for cl in cnf.clauses:
                S.solver.add_clause([-act_k] + cl)
            ok, new_col = S.solve(assumptions=[act_k])
            if ok:
                assert verify_2lf(n, edges, new_col)[0]
                diff_cnt = sum(1 for i in range(m) if new_col[i] != col[i])
                assert diff_cnt == k
                return k, new_col
    raise RuntimeError("EvenDeg24 I1 exact min Hamming unexpectedly UNSAT")


def classify_diff(
    n: int, edges: list[tuple[int, int]], col: list[int], new_col: list[int], p: int
) -> dict:
    degs = graph_degrees(n, edges)
    diff_edges = [i for i in range(len(edges)) if col[i] != new_col[i]]
    d_adj = [[] for _ in range(n)]
    for ei in diff_edges:
        u, v = edges[ei]
        d_adj[u].append(v)
        d_adj[v].append(u)
    d_degs = [len(d_adj[v]) for v in range(n)]
    assert d_degs[p] == 1, f"Expected deg_D(p)=1, got {d_degs[p]}"
    odd_verts = [v for v in range(n) if d_degs[v] % 2 == 1]
    assert all(degs[v] == 2 for v in odd_verts), "Odd degree vertex outside V2!"
    assert all(d_degs[v] in (0, 2, 4) for v in range(n) if degs[v] == 4), "V4 vertex odd deg in D!"

    active_v = [v for v in range(n) if d_degs[v] > 0]
    seen = set()
    comps = 0
    for s in active_v:
        if s in seen:
            continue
        comps += 1
        q = deque([s])
        seen.add(s)
        while q:
            u = q.popleft()
            for w in d_adj[u]:
                if w not in seen:
                    seen.add(w)
                    q.append(w)

    deg4_in_D = sum(1 for v in active_v if d_degs[v] == 4)
    if comps == 1 and len(odd_verts) == 2 and deg4_in_D == 0:
        cls = "single_simple_path"
    elif comps == 1 and len(odd_verts) == 2:
        cls = "single_nonsimple_trail"
    elif comps >= 2 and len(odd_verts) == 2:
        cls = "trail_plus_cycles"
    else:
        cls = "multi_trail"

    return {
        "k_min": len(diff_edges),
        "components": comps,
        "odd_verts_count": len(odd_verts),
        "deg4_in_D": deg4_in_D,
        "cls": cls,
    }


def run_part16d(rng: random.Random) -> dict:
    t0 = time.monotonic()
    _, suites, _, _ = build_phase8c_suites()
    suite_map = {nm: cases for nm, cases in suites}

    cases = []
    # g82 & g82_tube(5)
    ng, eg, col_g, pg = build_g82_2deg_witness()
    cases.append(("g82", ng, eg, col_g, pg))
    nt5, et5, col_t5, pt5 = build_g82_tube(5)
    cases.append(("g82_tube_L5", nt5, et5, col_t5, pt5))

    # Native even24: 20 graphs x 2 (10 unconstrained, 10 unique_mono)
    for i in range(20):
        nn, en = gen_native_even24_graph(18, rng)
        v2s = [v for v in range(nn) if graph_degrees(nn, en)[v] == 2]
        p = v2s[0]
        cols = sample_mono_p_colorings(nn, en, p, max_samples=2, unique_mono=(i >= 10))
        if not cols and i >= 10:
            cols = sample_mono_p_colorings(nn, en, p, max_samples=2, unique_mono=False)
        for j, col in enumerate(cols):
            cases.append((f"nat_{i}_{j}", nn, en, col, p))

    # Lifted benchmarks_13 (13 x 2)
    for nm, bn, bes in get_13_benchmarks():
        nl, el = lift_to_evenDeg24(bn, bes)
        v2s = [v for v in range(nl) if graph_degrees(nl, el)[v] == 2]
        if v2s:
            p = v2s[0]
            for j, col in enumerate(sample_mono_p_colorings(nl, el, p, max_samples=2)):
                cases.append((f"lift_b13_{nm}_{j}", nl, el, col, p))

    # Lifted Phase 8C small (n <= 26, 10 x 2)
    cnt8c = 0
    for sname in ("k23e_maximal_200", "nonmax_200", "glued_blocks_100"):
        for cname, cn, ces, _ in suite_map[sname]:
            if cn > 26:
                continue
            nl, el = lift_to_evenDeg24(cn, ces)
            v2s = [v for v in range(nl) if graph_degrees(nl, el)[v] == 2]
            if v2s:
                p = v2s[0]
                cols = sample_mono_p_colorings(nl, el, p, max_samples=2)
                for j, col in enumerate(cols):
                    cases.append((f"lift_p8c_{cname}_{j}", nl, el, col, p))
                cnt8c += 1
            if cnt8c >= 10:
                break
        if cnt8c >= 10:
            break

    # Tube_k22(L) for L in (5, 7, 9) x 4 unique_mono each (12 states)
    for L in (5, 7, 9):
        nt, et, pt = build_tube_k22(L)
        for j, col in enumerate(sample_mono_p_colorings(nt, et, pt, max_samples=4, unique_mono=True)):
            cases.append((f"tube_k22_L{L}_{j}", nt, et, col, pt))

    cls_hist = Counter()
    k_hist = Counter()
    comp_hist = Counter()
    odd_hist = Counter()
    deg4_in_d_hist = Counter()
    multi_or_cycle_followups = []
    single_trail_also_exists = 0
    strictly_multi_component = 0
    examples_by_cls = {}

    for cname, n, edges, col, p in cases:
        k_min, new_col = min_hamming_i1(n, edges, col, p)
        info = classify_diff(n, edges, col, new_col, p)
        cls_hist[info["cls"]] += 1
        k_hist[info["k_min"]] += 1
        comp_hist[info["components"]] += 1
        odd_hist[info["odd_verts_count"]] += 1
        deg4_in_d_hist[info["deg4_in_D"]] += 1
        if info["cls"] not in examples_by_cls:
            examples_by_cls[info["cls"]] = {"case": cname, **info}
        if info["cls"] in ("trail_plus_cycles", "multi_trail"):
            kind, ln = find_at_i1_trail(n, edges, col, p, max_simple_depth=22, max_trail_depth=24)
            if kind in ("simple", "trail_only"):
                single_trail_also_exists += 1
            else:
                strictly_multi_component += 1
            multi_or_cycle_followups.append({
                "case": cname,
                **info,
                "single_at_i1_result": kind,
                "single_at_i1_len": ln,
            })

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "states_analyzed": len(cases),
        "class_histogram": dict(cls_hist),
        "k_min_histogram": {str(k): v for k, v in sorted(k_hist.items())},
        "components_histogram": {str(k): v for k, v in sorted(comp_hist.items())},
        "odd_verts_histogram": {str(k): v for k, v in sorted(odd_hist.items())},
        "deg4_in_D_histogram": {str(k): v for k, v in sorted(deg4_in_d_hist.items())},
        "single_trail_also_exists_on_multi_or_cycle": single_trail_also_exists,
        "strictly_multi_component": strictly_multi_component,
        "examples_by_class": examples_by_cls,
        "multi_or_cycle_samples": multi_or_cycle_followups[:12],
    }


def main():
    t_start = time.monotonic()
    rng = random.Random(SEED)

    p16a = run_part16a(rng)
    print(f"[16A] done in {p16a['runtime_sec']}s", flush=True)
    p16b = run_part16b(rng)
    print(f"[16B] done in {p16b['runtime_sec']}s", flush=True)
    p16c = run_part16c(rng)
    print(f"[16C] done in {p16c['runtime_sec']}s", flush=True)
    p16d = run_part16d(rng)
    print(f"[16D] done in {p16d['runtime_sec']}s", flush=True)

    tot_rt = round(time.monotonic() - t_start, 3)
    out = {
        "seed": SEED,
        "total_runtime_sec": tot_rt,
        "part16a_at_open_cycle_reduction": p16a,
        "part16b_at_i1_and_tube_separation": p16b,
        "part16c_i1_boundary_g17_and_sparse23": p16c,
        "part16d_min_hamming_anatomy_for_i1": p16d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Wrote {OUT_PATH} in {tot_rt}s", flush=True)


if __name__ == "__main__":
    main()
