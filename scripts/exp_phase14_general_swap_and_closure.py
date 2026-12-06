import json
import os
import random
import sys
import time
from collections import defaultdict, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, "E:/oma/pylibs")

from pysat.solvers import Cadical195, Glucose42

from exp_phase2_gates import graph_degrees
from exp_phase4_kempe_and_parity import M6_EDGES, add_block, count_cycles, solve_with_pairs
from exp_phase6_l_cascade import get_13_benchmarks, random_2deg_order, solve_cascade_sat
from exp_phase7_full_attack import euler_circuit, make_state
from exp_phase8_pin_forest import pin_color_trail
from exp_phase9_cycle_proof import (
    build_phase8c_suites,
    build_pin_forest_smart,
    deg2_nonadj_first_order,
    upward_eplus_backtrack_sat,
)
from exp_phase10_global_attack import adj_sets, delete_vertices, partial_color_stats, solve_one_cycle_typeA_multi
from exp_phase13_breakthrough_probe import (
    build_nonbipartite_meshes,
    cross_check_plain_2lf,
    cross_check_unsat,
)
from sat_2lf import IncrementalTwoLF, is_2_degenerate, normalize_edges, verify_2lf

OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase14_general_swap_and_closure.json",
)

SEED = 202614066


# ---------------------------------------------------------------------------
# Graph & Ordering Builders
# ---------------------------------------------------------------------------


def deg2_top_order(n: int, edges: list[tuple[int, int]], prefer_deg3: bool = False) -> list[int]:
    """Peel degree<=2 vertices first (so small-degree vertices sit highest in rank)."""
    adj = adj_sets(n, edges)
    orig_deg = [len(adj[v]) for v in range(n)]
    rem = set(range(n))
    peel = []
    while rem:
        cands = [v for v in rem if len(adj[v] & rem) <= 2]
        assert cands, "Graph is not 2-degenerate"
        if prefer_deg3:
            cands.sort(key=lambda v: (0 if orig_deg[v] <= 2 else (1 if orig_deg[v] == 3 else 2), len(adj[v] & rem), v))
        else:
            cands.sort(key=lambda v: (0 if orig_deg[v] <= 2 else 1, len(adj[v] & rem), v))
        v = cands[0]
        peel.append(v)
        rem.remove(v)
    return peel[::-1]


def shortest_path_len(adj: list[set[int]], src: int, dst: int, cap: int) -> int:
    """BFS distance capped at `cap` (returns `cap` if distance >= `cap` or unreachable)."""
    if src == dst:
        return 0
    vis = {src: 0}
    q = deque([src])
    while q:
        u = q.popleft()
        d = vis[u]
        if d + 1 >= cap:
            return cap
        for w in adj[u]:
            if w == dst:
                return d + 1
            if w not in vis:
                vis[w] = d + 1
                q.append(w)
    return cap


def graph_girth(n: int, edges: list[tuple[int, int]]) -> int:
    """Exact unweighted girth (returns n + 1 if acyclic)."""
    adj = [list(s) for s in adj_sets(n, edges)]
    best = n + 1
    for s in range(n):
        dist = [-1] * n
        par = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if 2 * dist[u] + 1 >= best:
                continue
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    par[v] = u
                    q.append(v)
                elif par[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best


def gen_high_girth_2deg(n_target: int, min_girth: int, rng: random.Random) -> tuple[int, list[tuple[int, int]]]:
    """Generate a 2-degenerate Delta in {3, 4} graph with girth >= min_girth."""
    for _attempt in range(300):
        edges = [(i, (i + 1) % min_girth) for i in range(min_girth)]
        adj = [set() for _ in range(n_target)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        req_dist = min_girth - 2
        for x in range(min_girth, n_target):
            low = [u for u in range(x) if len(adj[u]) <= 3]
            if not low:
                break
            rng.shuffle(low)
            picked = None
            if len(low) >= 2 and rng.random() > 0.15:
                cand_u = low[: min(12, len(low))]
                for i in range(len(cand_u)):
                    u = cand_u[i]
                    for j in range(i + 1, len(cand_u)):
                        v = cand_u[j]
                        if shortest_path_len(adj, u, v, req_dist) >= req_dist:
                            picked = (u, v)
                            break
                    if picked is not None:
                        break
            if picked is not None:
                u, v = picked
                adj[x].add(u)
                adj[u].add(x)
                adj[x].add(v)
                adj[v].add(x)
                edges.extend([(u, x), (v, x)])
            else:
                u = low[0]
                adj[x].add(u)
                adj[u].add(x)
                edges.append((u, x))
        es = normalize_edges(edges)
        n_act = max(max(u, v) for u, v in es) + 1
        ok, _ = is_2_degenerate(n_act, es)
        degs = graph_degrees(n_act, es)
        if ok and 3 <= max(degs) <= 4 and graph_girth(n_act, es) >= min_girth:
            return n_act, es
    raise RuntimeError(f"Failed generating girth >= {min_girth}")


def build_adv_cases() -> list[tuple[str, int, list[tuple[int, int]], list[int]]]:
    """Exact adversarial witnesses AdvCaseD (20v, 29e) and AdvCaseE (14v, 25e)."""
    edges_d = [
        (4, 5),
        (4, 6), (5, 6),
        (5, 7), (6, 7),
        (4, 8), (7, 8),
        (4, 9), (8, 9),
        (8, 10), (9, 10),
        (5, 11), (6, 11),
        (7, 12), (11, 12),
        (10, 13), (0, 13),
        (12, 14), (1, 14),
        (13, 15), (2, 15),
        (14, 16), (3, 16),
        (9, 17), (15, 17),
        (11, 18), (16, 18),
        (15, 19), (16, 19),
    ]
    edges_d = normalize_edges(edges_d)
    assert is_2_degenerate(20, edges_d)[0] and max(graph_degrees(20, edges_d)) <= 4

    edges_e_raw = [
        (4, 5), (4, 6), (5, 6), (5, 7), (6, 7), (4, 8), (7, 8), (4, 9), (8, 9),
        (8, 10), (9, 10), (5, 11), (6, 11), (7, 12), (11, 12),
        (10, 15), (12, 15),
        (10, 16), (12, 16),
        (9, 17), (15, 17),
        (11, 18), (16, 18),
        (15, 19), (16, 19),
    ]
    mp = {v: i for i, v in enumerate([4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19])}
    edges_e = normalize_edges([(mp[u], mp[v]) for u, v in edges_e_raw])
    assert is_2_degenerate(len(mp), edges_e)[0] and max(graph_degrees(len(mp), edges_e)) <= 4

    return [
        ("AdvCaseD", 20, edges_d, list(range(20))),
        ("AdvCaseE", len(mp), edges_e, list(range(len(mp)))),
    ]


# ---------------------------------------------------------------------------
# Part 14A: Dichotomy Checker + General w_max Alternating-Path Pin-Swap
# ---------------------------------------------------------------------------


def verify_wmax_dichotomy_on_state(n: int, edges: list[tuple[int, int]], order: list[int], col: list[int], mono: set[int], st) -> tuple[int, int]:
    """
    Check empirical realization of Lean theorem `wmax_two_pin_dichotomy` across active BAD comps:
    For any (cid, x1 in M) with x1 in E^+_{out}(K) attached to wmax, and any unpinned x2 in E^+_{out}(K)
    at wmax with rank[x2] > rank[x1]: check either higher-rank escape or local swap cycle exclusion
    in ownerSubgraph(G, rank, V(K)).
    Returns (checked_pairs, violations).
    """
    rank = st["rank"]
    back_nbrs = st["back_nbrs"]
    comps = st["comps"]
    all_deg4 = st["all_deg4"]
    init_parity = st["init_parity"]
    comp_max_v = st["comp_max_v"]

    eidx = {}
    for i, (u, v) in enumerate(edges):
        eidx[(u, v)] = i
        eidx[(v, u)] = i

    checked = 0
    violations = 0
    for cid in range(len(comps)):
        if not (all_deg4[cid] and init_parity[cid] == 1):
            continue
        cv = set(comps[cid])
        wmax = comp_max_v[cid]
        cands = [
            x
            for x in range(n)
            if x not in cv and len(back_nbrs[x]) == 2 and wmax in back_nbrs[x]
        ]
        pinned = [x for x in cands if x in mono]
        unpinned = [x for x in cands if x not in mono]
        if not pinned or not unpinned:
            continue
        for x1 in pinned:
            for x2 in unpinned:
                if rank[x1] >= rank[x2]:
                    continue
                checked += 1
                a = col[eidx[(x1, wmax)]]
                if col[eidx[(x2, wmax)]] == a:
                    continue
                u1 = back_nbrs[x1][0] if back_nbrs[x1][1] == wmax else back_nbrs[x1][1]
                u2 = back_nbrs[x2][0] if back_nbrs[x2][1] == wmax else back_nbrs[x2][1]
                if u1 == u2:
                    continue
                # Owner subgraph Gs with owners S = cv U {x1, x2}
                S_loc = cv | {x1, x2}
                gs_edges = []
                gs_col = []
                for idx_e, (u, v) in enumerate(edges):
                    owner = u if rank[u] > rank[v] else v
                    if owner in S_loc:
                        gs_edges.append((u, v))
                        gs_col.append(col[idx_e])
                gs_eidx = {}
                for gi, (u, v) in enumerate(gs_edges):
                    gs_eidx[(u, v)] = gi
                    gs_eidx[(v, u)] = gi

                def has_cycle_at(vertex: int, coloring: list[int]) -> bool:
                    _c0_gs, cycs_gs = count_cycles(n, gs_edges, coloring)
                    return any(vertex in cv_cyc for _cc_gs, _ce_gs, cv_cyc in cycs_gs)

                col2 = list(gs_col)
                col2[gs_eidx[(x1, wmax)]] = 1 - a
                col2[gs_eidx[(x2, wmax)]] = a
                # Check sub-2-regularity in Gs
                deg_gs2 = [[0, 0] for _ in range(n)]
                for gi, (uu, vv) in enumerate(gs_edges):
                    deg_gs2[uu][col2[gi]] += 1
                    deg_gs2[vv][col2[gi]] += 1
                sub2_ok = all(deg_gs2[w][0] <= 2 and deg_gs2[w][1] <= 2 for w in range(n))
                both_cyc = has_cycle_at(x1, gs_col) and has_cycle_at(x2, col2)
                if (not sub2_ok) or both_cyc:
                    violations += 1
    return checked, violations


def find_wmax_rooted_alternating_swap(
    n: int,
    edges: list[tuple[int, int]],
    col: list[int],
    st,
    mono: set[int],
    max_len: int = 24,
    max_checks: int = 20000,
) -> tuple[bool, list[int], int]:
    """
    Search for a general `wmax`-rooted / pin-rooted alternating path or cycle flip
    in (G, col) that strictly decreases total cycle count `c0`.
    Prioritizes shortest alternating paths/cycles starting at pinned vertices' back-edges (including w_max).
    """
    c0_init, cycs = count_cycles(n, edges, col)
    if c0_init == 0:
        return True, col, 0

    comp_max_set = {
        st["comp_max_v"][cid]
        for cid in range(len(st["comps"]))
        if st["all_deg4"][cid] and st["init_parity"][cid] == 1
    }

    adj = [[] for _ in range(n)]
    deg = [[0, 0] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        c = col[idx]
        adj[u].append((v, idx, c))
        adj[v].append((u, idx, c))
        deg[u][c] += 1
        deg[v][c] += 1

    # Prioritize start edges on cycles incident to M or w_max
    start_edges = []
    other_cyc_edges = []
    for cc, ce, _ in cycs:
        for ei in ce:
            u, v = edges[ei]
            if (u in mono or v in mono or u in comp_max_set or v in comp_max_set):
                start_edges.append((ei, cc))
            else:
                other_cyc_edges.append((ei, cc))
    cand_starts = start_edges + other_cyc_edges

    checks = 0
    for e_start, cc in cand_starts:
        if checks >= max_checks:
            break
        u0, v0 = edges[e_start]
        for start_v, other_v in ((u0, v0), (v0, u0)):
            if checks >= max_checks:
                break
            q = deque([(other_v, 1 - cc, [e_start], {e_start})])
            vis_states = {(other_v, 1 - cc)}
            while q and checks < max_checks:
                cur, next_col, path_edges, used_e = q.popleft()
                checks += 1
                old_last = col[path_edges[-1]]
                new_last = 1 - old_last
                if deg[start_v][1 - cc] <= 1 and deg[cur][new_last] <= 1:
                    nc = list(col)
                    for pe in path_edges:
                        nc[pe] ^= 1
                    dok, c_now, _ = partial_color_stats(n, edges, nc)
                    if dok and c_now < c0_init:
                        return True, nc, len(path_edges)

                if len(path_edges) >= max_len:
                    continue

                for nxt, ei, ec in adj[cur]:
                    if ei in used_e or ec != next_col:
                        continue
                    if nxt == start_v and len(path_edges) % 2 == 1:
                        nc = list(col)
                        for pe in path_edges:
                            nc[pe] ^= 1
                        nc[ei] ^= 1
                        dok, c_now, _ = partial_color_stats(n, edges, nc)
                        if dok and c_now < c0_init:
                            return True, nc, len(path_edges) + 1
                    st_key = (nxt, 1 - next_col)
                    if st_key not in vis_states:
                        vis_states.add(st_key)
                        q.append((nxt, 1 - next_col, path_edges + [ei], used_e | {ei}))

    return False, col, -1


def run_part14a(suites_8c, meshes, high_girth_5, high_girth_7, adv_cases) -> dict:
    """Part 14A: General w_max-rooted alt-path swap/escape & Lean dichotomy audit across deg_G(x) in {2,3,4}."""
    all_suites = list(suites_8c) + [
        ("meshes_16", meshes),
        ("girth5_200", high_girth_5),
        ("girth7_150", high_girth_7),
    ]
    suite_stats = {}
    lean_checked_tot = 0
    lean_viol_tot = 0

    for sname, items in all_suites:
        tot = len(items)
        init_zero = 0
        init_pos = 0
        swap_ok = 0
        swap_fail = 0
        max_swap_len = 0
        pin_deg_hist = defaultdict(int)
        p8_sat = p8_unsat = p8_cap = 0

        run_p8 = sname in ("benchmarks_13x15", "nonmax_200", "girth5_200", "girth7_150", "meshes_16")
        for idx_it, it in enumerate(items):
            _nm, n, es, ord_ = it
            col, mono, st, c0 = build_pin_forest_smart(n, es, ord_, mode="first")
            for x in mono:
                pin_deg_hist[str(st["deg_G"][x])] += 1

            chk, viol = verify_wmax_dichotomy_on_state(n, es, ord_, col, mono, st)
            lean_checked_tot += chk
            lean_viol_tot += viol

            if c0 == 0:
                assert verify_2lf(n, es, col)[0]
                init_zero += 1
            else:
                init_pos += 1
                cur = list(col)
                ok_all = True
                steps = 0
                while steps < 24:
                    c_now, _ = count_cycles(n, es, cur)
                    if c_now == 0:
                        assert verify_2lf(n, es, cur)[0]
                        break
                    ok_s, ncur, plen = find_wmax_rooted_alternating_swap(n, es, cur, st, mono, max_len=24)
                    if not ok_s:
                        # Fall back one BFS/Type-A check shouldn't be mixed here: strictly record fail
                        ok_all = False
                        break
                    cur = ncur
                    max_swap_len = max(max_swap_len, plen)
                    steps += 1
                if ok_all and count_cycles(n, es, cur)[0] == 0:
                    swap_ok += 1
                else:
                    swap_fail += 1

            if run_p8 and (n <= 45) and (sname != "girth5_200" or idx_it < 80) and (sname != "girth7_150" or idx_it < 60) and (sname != "nonmax_200" or idx_it < 80):
                st_p8, _nodes = upward_eplus_backtrack_sat(n, es, ord_, max_dfs_nodes=250)
                if st_p8.startswith("SAT"):
                    p8_sat += 1
                elif st_p8 == "ALL_UNSAT":
                    p8_unsat += 1
                else:
                    p8_cap += 1

        suite_stats[sname] = {
            "total": tot,
            "init_c0_zero": init_zero,
            "init_c0_pos": init_pos,
            "wmax_alt_swap_ok": swap_ok,
            "wmax_alt_swap_fail": swap_fail,
            "max_swap_len": max_swap_len,
            "pin_deg_hist": dict(sorted(pin_deg_hist.items())),
            "p8_plus_sat": {"sat": p8_sat, "all_unsat": p8_unsat, "capped": p8_cap},
        }

    # Explicitly test AdvCaseD and AdvCaseE
    adv_reports = []
    for nm, n, es, ord_ in adv_cases:
        col, mono, st, c0 = build_pin_forest_smart(n, es, ord_, mode="first")
        chk, viol = verify_wmax_dichotomy_on_state(n, es, ord_, col, mono, st)
        lean_checked_tot += chk
        lean_viol_tot += viol
        cur = list(col)
        swap_steps = 0
        ok_swap = True
        while swap_steps < 12:
            if count_cycles(n, es, cur)[0] == 0:
                assert verify_2lf(n, es, cur)[0]
                break
            ok_s, ncur, _plen = find_wmax_rooted_alternating_swap(n, es, cur, st, mono, max_len=24)
            if not ok_s:
                ok_swap = False
                break
            cur = ncur
            swap_steps += 1
        p8_st, p8_nodes = upward_eplus_backtrack_sat(n, es, ord_, max_dfs_nodes=400)
        adv_reports.append({
            "name": nm,
            "n": n,
            "m": len(es),
            "pins": sorted(mono),
            "init_c0": c0,
            "wmax_alt_swap_ok": ok_swap and count_cycles(n, es, cur)[0] == 0,
            "wmax_alt_swap_steps": swap_steps,
            "p8_plus_sat": p8_st,
            "p8_dfs_nodes": p8_nodes,
        })

    assert lean_viol_tot == 0, f"Lean wmax_two_pin_dichotomy violation detected: {lean_viol_tot}"
    return {
        "suites": suite_stats,
        "adversarial_cases": adv_reports,
        "lean_wmax_dichotomy_audit": {"checked_pairs": lean_checked_tot, "violations": lean_viol_tot},
    }


# ---------------------------------------------------------------------------
# Part 14B: deg <= 3 Component-Bit + w_max Swap vs deg2_top_order
# ---------------------------------------------------------------------------


def analyze_deg2_wmax_and_compbit_swap(n: int, edges: list[tuple[int, int]], order: list[int]) -> dict:
    """
    Analyze Pin-Forest under order:
    1) Check how many initial BAD comps have >=2 deg-2 out-neighbors at w_max (or any w in K).
    2) Run component start-bit + wmax-pair coordinate swap over active components (deg<=3 start-bit
       and pinned pairs at wmax) to measure full c0=0 clearance without full SAT!
    """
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
    parity = list(st["init_parity"])

    n_bad_init = 0
    bad_d2_wmax = 0
    bad_d2_anyw = 0
    for cid in range(len(comps)):
        if all_deg4[cid] and parity[cid] == 1:
            n_bad_init += 1
            cv = set(comps[cid])
            wmax = comp_max_v[cid]
            d2_w = [x for x in fwd_nbrs[wmax] if deg_G[x] == 2 and x not in cv and len(back_nbrs[x]) == 2]
            if len(d2_w) >= 2:
                bad_d2_wmax += 1
            if any(len([x for x in fwd_nbrs[w] if deg_G[x] == 2 and x not in cv and len(back_nbrs[x]) == 2]) >= 2 for w in cv):
                bad_d2_anyw += 1

    # Also test standard Pin-Forest + component-bit / wmax alternating swap clearance
    col_base, mono_base, _st2, c0_base = build_pin_forest_smart(n, edges, order, mode="smart_eplus")
    cleared = c0_base == 0
    cur = list(col_base)
    if not cleared:
        # Try component-bit coordinate flips on deg<=3 non-pin components (flipping all edges of a component)
        # followed by wmax-rooted alternating swap!
        for _step in range(16):
            c_now, _cycs = count_cycles(n, edges, cur)
            if c_now == 0:
                cleared = True
                break
            ok_s, ncur, _ = find_wmax_rooted_alternating_swap(n, edges, cur, st, mono_base, max_len=24)
            if ok_s:
                cur = ncur
            else:
                break
        if not cleared:
            # Try reversing trail bit on any active deg<4 component intersecting a cycle
            c_now, cycs = count_cycles(n, edges, cur)
            if c_now > 0:
                cyc_verts = set()
                for _cc, _ce, cv_s in cycs:
                    cyc_verts.update(cv_s)
                eidx = {(min(u, v), max(u, v)): i for i, (u, v) in enumerate(edges)}
                by_comp = defaultdict(list)
                for lid, (u, _v, _s, _o) in enumerate(l_edges):
                    by_comp[comp_id[u]].append(lid)
                for cid in range(len(comps)):
                    if not by_comp[cid] or all_deg4[cid]:
                        continue
                    if not (set(comps[cid]) & cyc_verts):
                        continue
                    trial = list(cur)
                    for lid in by_comp[cid]:
                        u, v, s, o = l_edges[lid]
                        if s:
                            y = back_nbrs[o][0]
                            trial[eidx[(min(o, y), max(o, y))]] ^= 1
                        else:
                            for y in back_nbrs[o]:
                                trial[eidx[(min(o, y), max(o, y))]] ^= 1
                    dok, c2, _ = partial_color_stats(n, edges, trial)
                    if dok and c2 < c_now:
                        cur = trial
                        # Continue alternating swaps after component bit flip
                        for _step2 in range(12):
                            if count_cycles(n, edges, cur)[0] == 0:
                                cleared = True
                                break
                            ok2, ncur2, _ = find_wmax_rooted_alternating_swap(n, edges, cur, st, mono_base, max_len=24)
                            if not ok2:
                                break
                            cur = ncur2
                        if cleared or count_cycles(n, edges, cur)[0] == 0:
                            cleared = True
                            break

    if cleared:
        assert verify_2lf(n, edges, cur)[0]
    return {
        "n_bad_init": n_bad_init,
        "bad_d2_wmax": bad_d2_wmax,
        "bad_d2_anyw": bad_d2_anyw,
        "smart_eplus_c0_zero": c0_base == 0,
        "compbit_plus_wmax_swap_c0_zero": cleared,
    }


def run_part14b(zero_nobad_16, bench_by_name, suites_8c) -> dict:
    """Part 14B: deg2_top_order & deg<=3 component-bit + w_max swap coverage."""
    benches = [(nm, it[1], it[2]) for nm, it in bench_by_name.items()]
    datasets = [
        ("benchmarks_13", benches),
        ("zero_nobad_16", zero_nobad_16),
        ("explicit_two", [
            ("I?Bed`gx?", bench_by_name["I?Bed`gx?"][1], bench_by_name["I?Bed`gx?"][2]),
            ("I?BcrbgZ?", bench_by_name["I?BcrbgZ?"][1], bench_by_name["I?BcrbgZ?"][2]),
        ]),
        ("k23e_maximal_200", [(nm, n, es) for nm, n, es, _ in suites_8c[1][1]]),
        ("nonmax_200", [(nm, n, es) for nm, n, es, _ in suites_8c[2][1]]),
    ]

    summary = {}
    explicit_details = {}
    for dname, items in datasets:
        tot = len(items)
        nobad_cnt = 0
        cov_d2_wmax = 0
        cov_d2_anyw = 0
        smart_zero = 0
        compbit_swap_zero = 0
        for nm, n, es in items:
            ord_t = deg2_top_order(n, es, prefer_deg3=False)
            r = analyze_deg2_wmax_and_compbit_swap(n, es, ord_t)
            if r["n_bad_init"] == 0:
                nobad_cnt += 1
            if r["bad_d2_wmax"] == r["n_bad_init"]:
                cov_d2_wmax += 1
            if r["bad_d2_anyw"] == r["n_bad_init"]:
                cov_d2_anyw += 1
            if r["smart_eplus_c0_zero"]:
                smart_zero += 1
            if r["compbit_plus_wmax_swap_c0_zero"]:
                compbit_swap_zero += 1
            if dname == "explicit_two":
                ord_d3 = deg2_top_order(n, es, prefer_deg3=True)
                r3 = analyze_deg2_wmax_and_compbit_swap(n, es, ord_d3)
                explicit_details[nm] = {"n": n, "m": len(es), "deg2_top": r, "deg2_then_deg3_top": r3}
        summary[dname] = {
            "total": tot,
            "nobad": nobad_cnt,
            "deg2_top_covered_wmax": cov_d2_wmax,
            "deg2_top_covered_anyw": cov_d2_anyw,
            "smart_eplus_c0_zero": smart_zero,
            "compbit_plus_wmax_swap_c0_zero": compbit_swap_zero,
        }

    return {"suites": summary, "explicit_non_deg2_wmax_details": explicit_details}


# ---------------------------------------------------------------------------
# Part 14C: Type-A Two-Gap Sliding Stress
# ---------------------------------------------------------------------------


def sample_c0_1_c4_states(rng: random.Random, benches, suites_8c, limit: int = 120):
    """Sample explicit sub-2-regular coloring states whose unique monochromatic cycle is C_4."""
    pool = [(nm, n, es) for nm, n, es in benches]
    for sname in ("k23e_maximal_200", "nonmax_200"):
        for it in (suites_8c[1][1][:60] if sname == "k23e_maximal_200" else suites_8c[2][1][:60]):
            pool.append((it[0], it[1], it[2]))

    out = []
    for nm, n, es in pool:
        if len(out) >= limit:
            break
        # Find one sub-2-reg coloring whose unique cycle has length 4 via Cadical195 assumptions + cycle enumeration?
        # Even faster: test pin_forest under up to 6 random orders to harvest real c0=1 with len==4!
        found = False
        for t in range(6):
            ord_ = random_2deg_order(n, es, rng)
            col, _mono, _st, c0 = build_pin_forest_smart(n, es, ord_, mode="first")
            if c0 == 1:
                _, cycs = count_cycles(n, es, col)
                if len(cycs) == 1 and len(cycs[0][1]) == 4:
                    out.append((f"{nm}_c4_ord{t}", n, es, col, cycs[0][0], cycs[0][1]))
                    found = True
                    break
        if found:
            continue
    return out


def run_part14c(high_girth_5, high_girth_7, adv_cases, benches, suites_8c, rng: random.Random) -> dict:
    """Part 14C: Pure Type-A two-gap sliding stress on girth5_200, girth7_150, AdvCaseD/E, and c0=1 C4 states."""
    reports = {}

    for label, items in [("girth5_200", high_girth_5), ("girth7_150", high_girth_7)]:
        c0_pos = 0
        typeA_ok = 0
        typeA_stuck = 0
        max_slides = 0
        reasons = defaultdict(int)
        for _nm, n, es, ord_ in items:
            col, _mono, _st, c0 = build_pin_forest_smart(n, es, ord_, mode="first")
            if c0 == 0:
                continue
            c0_pos += 1
            cur = list(col)
            ok_all = True
            steps = 0
            while steps < 16:
                c_now, cycs = count_cycles(n, es, cur)
                if c_now == 0:
                    assert verify_2lf(n, es, cur)[0]
                    break
                step_ok = False
                for cc, ce, _cv in cycs:
                    ok, ncur, slides, reason, _vis = solve_one_cycle_typeA_multi(n, es, cur, cc, ce, max_states=500)
                    if ok:
                        cur = ncur
                        max_slides = max(max_slides, slides)
                        reasons[reason] += 1
                        step_ok = True
                        break
                if not step_ok:
                    ok_all = False
                    break
                steps += 1
            if ok_all and count_cycles(n, es, cur)[0] == 0:
                typeA_ok += 1
            else:
                typeA_stuck += 1
        reports[label] = {
            "total": len(items),
            "c0_pos": c0_pos,
            "typeA_ok": typeA_ok,
            "typeA_stuck": typeA_stuck,
            "max_slides": max_slides,
            "reasons": dict(reasons),
        }

    # AdvCaseD and AdvCaseE
    adv_typeA = []
    for nm, n, es, ord_ in adv_cases:
        col, _mono, _st, c0 = build_pin_forest_smart(n, es, ord_, mode="first")
        if c0 == 0:
            assert verify_2lf(n, es, col)[0]
            adv_typeA.append({"name": nm, "init_c0": 0, "status": "INIT_ZERO"})
        else:
            cur = list(col)
            ok_all = True
            slides_list = []
            while count_cycles(n, es, cur)[0] > 0:
                _, cycs = count_cycles(n, es, cur)
                step_ok = False
                for cc, ce, _cv in cycs:
                    ok, ncur, slides, reason, _vis = solve_one_cycle_typeA_multi(n, es, cur, cc, ce, max_states=600)
                    if ok:
                        cur = ncur
                        slides_list.append((slides, reason))
                        step_ok = True
                        break
                if not step_ok:
                    ok_all = False
                    break
            if ok_all:
                assert verify_2lf(n, es, cur)[0]
            adv_typeA.append({
                "name": nm,
                "init_c0": c0,
                "typeA_ok": ok_all,
                "steps": slides_list,
            })

    # Isolated c0=1 C_4 states
    c4_states = sample_c0_1_c4_states(rng, benches, suites_8c, limit=120)
    c4_ok = c4_stuck = c4_max_slides = 0
    c4_reasons = defaultdict(int)
    for _nm, n, es, col, cc, ce in c4_states:
        ok, ncur, slides, reason, _vis = solve_one_cycle_typeA_multi(n, es, col, cc, ce, max_states=600)
        if ok:
            assert verify_2lf(n, es, ncur)[0]
            c4_ok += 1
            c4_max_slides = max(c4_max_slides, slides)
            c4_reasons[reason] += 1
        else:
            c4_stuck += 1

    return {
        "high_girth_suites": reports,
        "adv_cases": adv_typeA,
        "isolated_c4_c0_1": {
            "tested": len(c4_states),
            "typeA_ok": c4_ok,
            "typeA_stuck": c4_stuck,
            "max_slides": c4_max_slides,
            "reasons": dict(c4_reasons),
        },
    }


# ---------------------------------------------------------------------------
# Part 14D: Cross-Solver UNSAT Refutations & 100 Shared-Outer G12 P8+ Stress
# ---------------------------------------------------------------------------


def build_shared_outer_twinc4_g12_batch(bench_by_name, rng: random.Random, count: int = 100):
    """Build 100 2-degenerate Delta<=4 G12 graphs obtained by deleting {v1,v2} from shared-outer Twin-C4 graphs."""
    items = []
    # Pair template:
    # TwinC4-A: hubs (0=p, 1=w), twins (2=v1, 3=v2), internal (0,2),(0,3),(1,2),(1,3)
    # TwinC4-B: hubs (4=p', 5=w'), twins (6=v1', 7=v2'), internal (4,6),(4,7),(5,6),(5,7)
    # Shared outer deg-4 neighbor x=8 attached to hubs (e.g. (0,8) and (4,8)), plus 2 more edges at x=8
    # and filler vertices so every hub has deg=4 and whole graph is 2-degenerate Delta<=4.
    base_names = ["G?rfeg", "I?Bed`gx?", "K?BG??C?e?"]
    attempts = 0
    while len(items) < count and attempts < 2000:
        attempts += 1
        edges = [
            (0, 2), (0, 3), (1, 2), (1, 3),
            (4, 6), (4, 7), (5, 6), (5, 7),
            (0, 8), (4, 8),
        ]
        n = 9
        # Connect remainder vertices up to target 18..24 preserving 2-degeneracy & pushing degs of {0,1,4,5,8} to 4
        # Attach a small 2-degenerate core starting at vertices 9..13 connecting to 8,1,5,0,4
        deg = [0] * 30
        for u, v in edges:
            deg[u] += 1
            deg[v] += 1
        # Add 2 remaining neighbors for x=8 from vertices {9, 10} and saturate hubs {0, 1, 4, 5} to deg 4
        edges.extend([(8, 9), (8, 10), (9, 10)])
        deg[8] += 2
        deg[9] += 2
        deg[10] += 2
        # Add edges between {1, 5, 9, 10, 11..} cleanly
        edges.extend([(1, 9), (5, 10), (1, 11), (5, 11)])
        deg[1] += 2
        deg[5] += 2
        deg[9] += 1
        deg[10] += 1
        deg[11] += 2
        # Now remaining hub needs: 0 needs +1, 1 needs +0, 4 needs +1, 5 needs +0!
        # Attach vertex 12 to (0, 4) -> wait if 12 connects to (0, 4), 12 has back-deg 2 (0, 4).
        # Let's check: does 12 connect cleanly? Now deg(0)=4, deg(1)=4, deg(4)=4, deg(5)=4, deg(8)=4!
        # Grow 4..10 more 2-degenerate vertices avoiding {0,1,2,3,4,5,6,7,8} so TwinC4s stay induced!
        edges.extend([(0, 12), (4, 12)])
        deg[0] += 1
        deg[4] += 1
        deg[12] += 2
        n = 13
        extra = rng.randint(4, 10)
        eset = set(normalize_edges(edges))
        # Grow diverse 2-degenerate vertices attaching to existing non-twin vertices in {9..n-1}
        for _ in range(extra):
            cands = [u for u in range(9, n) if deg[u] < 4]
            if not cands:
                break
            k_pick = 2 if (len(cands) >= 2 and rng.random() > 0.2) else 1
            chosen = rng.sample(cands, k_pick)
            for u in chosen:
                eset.add((u, n))
                deg[u] += 1
                deg[n] += 1
            n += 1
        es_full = sorted(eset)
        n_full = n
        ok_full, _ = is_2_degenerate(n_full, es_full)
        degs_full = graph_degrees(n_full, es_full)
        if not (ok_full and degs_full[0] == 4 and degs_full[1] == 4 and degs_full[4] == 4 and degs_full[5] == 4 and degs_full[8] == 4 and degs_full[2] == 2 and degs_full[3] == 2 and max(degs_full) <= 4):
            continue
        # Optionally inject one symmetric triangle/gadget on {9..n_full-1} by picking a random existing non-bipartite mix?
        # Even better: check deletion of {v1=2, v2=3} -> G12
        n12, es12, _ = delete_vertices(n_full, es_full, {2, 3})
        ok12, _ = is_2_degenerate(n12, es12)
        degs12 = graph_degrees(n12, es12)
        if ok12 and max(degs12) <= 4:
            # Verify (p=0, w=1) and (p'=4, w'=5) share deg-4 vertex 8
            items.append((f"shared_outer_G12_{len(items)}", n12, es12))
    assert len(items) == count, f"Only built {len(items)}/{count}"
    return items


def run_part14d(bench_by_name, rng: random.Random) -> dict:
    """
    Part 14D:
    1) glued(4,6) on hkvst_8v split (4R, 6B) UNSAT cross-check (Cadical195 & Glucose42).
    2) Cut-vertex-glued 2xG_15a refutation of n_4 all-3-pairings (Cadical195 & Glucose42).
    3) 100 shared-outer-neighbor Twin-C4 G12 graphs: plain 2LF + P8+ SAT stress.
    """
    # 1. glued(4, 6) on hkvst_8v
    it_h = bench_by_name["hkvst_8v"]
    n_h, e_h = it_h[1], it_h[2]
    adj_h = adj_sets(n_h, e_h)
    def rel_h(v: int) -> int:
        if v == 6:
            return 4
        if v == 7:
            return 6
        return v
    e_glued = sorted({(min(rel_h(u), rel_h(v)), max(rel_h(u), rel_h(v))) for u, v in e_h})
    glued_is_2deg, _ = is_2_degenerate(7, e_glued)
    assert max(graph_degrees(7, e_glued)) <= 4

    def _glued46_split(S: IncrementalTwoLF):
        act = S._new_var()
        for u in adj_h[4]:
            e = (min(4, rel_h(u)), max(4, rel_h(u)))
            ev = S.edge_map[e] + 1
            S.solver.add_clause([-act, ev])
        for u in adj_h[6]:
            e = (min(4, rel_h(u)), max(4, rel_h(u)))
            ev = S.edge_map[e] + 1
            S.solver.add_clause([-act, -ev])
        return [act]

    sat_glued46, _ = cross_check_unsat(7, e_glued, _glued46_split)
    sat_glued46_plain, _ = cross_check_plain_2lf(7, e_glued)
    assert (not glued_is_2deg) and (not sat_glued46_plain) and (not sat_glued46)

    # 2. Cut-vertex-glued 2xG_15a (identify degree-2 ports v=2 of copy A and v'=2 of copy B into v_cut=2)
    g15a = [(0, 1), (1, 2), (0, 2)]
    add_block(g15a, 3, M6_EDGES, 0, 0)
    add_block(g15a, 9, M6_EDGES, 1, 0)
    e15 = normalize_edges(g15a)
    assert is_2_degenerate(15, e15)[0] and max(graph_degrees(15, e15)) <= 4
    pairs_15a = [(5, 6), (7, 8), (11, 12), (13, 14), (0, 3), (1, 9)]

    def _check_v3_split_both_solvers(n_g, e_g, v_hub, pairs_same, red_pair, blue_pair):
        def _extra(S, _slots):
            act = S._new_var()
            for u in red_pair:
                e = (min(v_hub, u), max(v_hub, u))
                S.solver.add_clause([-act, S.edge_map[e] + 1])
            for u in blue_pair:
                e = (min(v_hub, u), max(v_hub, u))
                S.solver.add_clause([-act, -(S.edge_map[e] + 1)])
            return [act]
        sat_c, col_c = solve_with_pairs(n_g, e_g, pairs_same, [], [], _extra, "cadical195")
        sat_g, col_g = solve_with_pairs(n_g, e_g, pairs_same, [], [], _extra, "glucose42")
        assert sat_c == sat_g, f"Solver disagreement on V3-constrained split: {sat_c} vs {sat_g}"
        if sat_c:
            ok_c, msg_c = verify_2lf(n_g, e_g, col_c)
            ok_g, msg_g = verify_2lf(n_g, e_g, col_g)
            assert ok_c and ok_g, f"verify_2lf failed: {msg_c} / {msg_g}"
        return sat_c

    # Map copy B vertices: 2 -> 2 (cut), and v != 2 -> 15 + v (mapped cleanly to 15..28)
    b_map = {}
    nxt_v = 15
    for v in range(15):
        if v == 2:
            b_map[v] = 2
        else:
            b_map[v] = nxt_v
            nxt_v += 1
    e_cut = normalize_edges(e15 + [(b_map[u], b_map[v]) for u, v in e15])
    n_cut = nxt_v  # 29 vertices
    cut29_is_2deg, _ = is_2_degenerate(n_cut, e_cut)
    degs_cut = graph_degrees(n_cut, e_cut)
    assert n_cut == 29 and (not cut29_is_2deg) and max(degs_cut) <= 4

    # Cut vertex v_cut=2 has 4 neighbors: {0, 1} from copy A and {b_map[0], b_map[1]} from copy B.
    adj_cut = adj_sets(n_cut, e_cut)
    nbrs_vcut = sorted(adj_cut[2])
    assert len(nbrs_vcut) == 4
    a1, a2, b1, b2 = 0, 1, b_map[0], b_map[1]
    assert set(nbrs_vcut) == {a1, a2, b1, b2}

    pairings = [
        ("same_side_split", (a1, a2), (b1, b2)),
        ("cross_split_1", (a1, b1), (a2, b2)),
        ("cross_split_2", (a1, b2), (a2, b1)),
    ]
    pairing_results = {}
    for pname, red_pair, blue_pair in pairings:
        def _split_fn(S, rp=red_pair, bp=blue_pair):
            act = S._new_var()
            for u in rp:
                e = (min(2, u), max(2, u))
                S.solver.add_clause([-act, S.edge_map[e] + 1])
            for u in bp:
                e = (min(2, u), max(2, u))
                S.solver.add_clause([-act, -(S.edge_map[e] + 1)])
            return [act]
        sat_p, _ = cross_check_unsat(n_cut, e_cut, _split_fn)
        pairing_results[pname] = sat_p

    pairs_cut_v3 = pairs_15a + [(b_map[u], b_map[v]) for u, v in pairs_15a]
    assert all(degs_cut[u] == 3 and degs_cut[v] == 3 for u, v in pairs_cut_v3)
    v3_pairing_results = {
        pname: _check_v3_split_both_solvers(n_cut, e_cut, 2, pairs_cut_v3, rp, bp)
        for pname, rp, bp in pairings
    }

    # Verify separation: unconstrained has all 3 pairings SAT, whereas V3-constrained blocks both cross splits
    sat_cut_plain, _ = cross_check_plain_2lf(n_cut, e_cut)
    assert sat_cut_plain is True
    assert all(pairing_results.values()) is True
    assert v3_pairing_results["same_side_split"] is True
    assert v3_pairing_results["cross_split_1"] is False and v3_pairing_results["cross_split_2"] is False

    # 2b. Genuinely 2-degenerate Delta=4 cut-vertex separation: G_15a_plus_C4 (18v)
    e_18 = normalize_edges(e15 + [(2, 15), (15, 16), (16, 17), (17, 2)])
    n_18 = 18
    degs_18 = graph_degrees(n_18, e_18)
    assert is_2_degenerate(n_18, e_18)[0] and max(degs_18) == 4
    pairings_18 = [
        ("same_side_split", (0, 1), (15, 17)),
        ("cross_split_1", (0, 15), (1, 17)),
        ("cross_split_2", (0, 17), (1, 15)),
    ]
    pairing_18_res = {}
    for pname, red_pair, blue_pair in pairings_18:
        def _split18_fn(S, rp=red_pair, bp=blue_pair):
            act = S._new_var()
            for u in rp:
                e = (min(2, u), max(2, u))
                S.solver.add_clause([-act, S.edge_map[e] + 1])
            for u in bp:
                e = (min(2, u), max(2, u))
                S.solver.add_clause([-act, -(S.edge_map[e] + 1)])
            return [act]
        sat_p, _ = cross_check_unsat(n_18, e_18, _split18_fn)
        pairing_18_res[pname] = sat_p

    assert all(degs_18[u] == 3 and degs_18[v] == 3 for u, v in pairs_15a)
    v3_pairing_18_res = {
        pname: _check_v3_split_both_solvers(n_18, e_18, 2, pairs_15a, rp, bp)
        for pname, rp, bp in pairings_18
    }

    sat_18_plain, _ = cross_check_plain_2lf(n_18, e_18)
    assert sat_18_plain is True
    assert all(pairing_18_res.values()) is True
    assert v3_pairing_18_res["same_side_split"] is True
    assert v3_pairing_18_res["cross_split_1"] is False and v3_pairing_18_res["cross_split_2"] is False

    # 3. 100 shared-outer-neighbor Twin-C4 G12 graphs: plain 2LF + P8+ SAT
    g12_batch = build_shared_outer_twinc4_g12_batch(bench_by_name, rng, count=100)
    plain_ok = 0
    p8_sat = p8_unsat = p8_cap = 0
    p8_deg2top_sat = p8_deg2top_unsat = p8_deg2top_cap = 0
    for _nm, n12, es12 in g12_batch:
        ok_p, _ = cross_check_plain_2lf(n12, es12)
        assert ok_p
        plain_ok += 1

        ord_r = random_2deg_order(n12, es12, rng)
        st1, _ = upward_eplus_backtrack_sat(n12, es12, ord_r, max_dfs_nodes=300)
        if st1.startswith("SAT"):
            p8_sat += 1
        elif st1 == "ALL_UNSAT":
            p8_unsat += 1
        else:
            p8_cap += 1

        ord_d = deg2_nonadj_first_order(n12, es12)
        st2, _ = upward_eplus_backtrack_sat(n12, es12, ord_d, max_dfs_nodes=300)
        if st2.startswith("SAT"):
            p8_deg2top_sat += 1
        elif st2 == "ALL_UNSAT":
            p8_deg2top_unsat += 1
        else:
            p8_deg2top_cap += 1

    # 2c. Unconstrained n_4 all-3-pairings stress check: 13 benchmarks + 30 random 2-deg bowtie graphs
    stress_pool = [(nm, n_b, e_b) for nm, n_b, e_b in bench_by_name.values()]
    for bi in range(30):
        es_bw = [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)]
        deg_bw = [4, 2, 2, 2, 2]
        extra_bw = rng.randint(6, 14)
        for _ in range(extra_bw):
            cur_n = len(deg_bw)
            cands = [u for u in range(1, cur_n) if deg_bw[u] < 4]
            if not cands:
                break
            k_pick = 2 if (len(cands) >= 2 and rng.random() > 0.25) else 1
            chosen = rng.sample(cands, k_pick)
            for u in chosen:
                es_bw.append((u, cur_n))
                deg_bw[u] += 1
            deg_bw.append(len(chosen))
        n_bw = len(deg_bw)
        es_bw = normalize_edges(es_bw)
        assert is_2_degenerate(n_bw, es_bw)[0] and max(graph_degrees(n_bw, es_bw)) <= 4
        stress_pool.append((f"bowtie_{bi}", n_bw, es_bw))

    deg4_verts_tested = 0
    pairings_tested = 0
    pairings_sat = 0
    pairings_unsat = 0
    first_unsat_witness = None
    for gname, ng, eg in stress_pool:
        adj_g = adj_sets(ng, eg)
        deg4_vs = [v for v in range(ng) if len(adj_g[v]) == 4]
        if not deg4_vs:
            continue
        with IncrementalTwoLF(ng, eg, "cadical195") as Sc:
            for vh in deg4_vs:
                deg4_verts_tested += 1
                a, b, c, d = sorted(adj_g[vh])
                triples = [((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))]
                for p_idx, (rp, bp) in enumerate(triples):
                    pairings_tested += 1
                    act = Sc._new_var()
                    for u in rp:
                        e = (min(vh, u), max(vh, u))
                        Sc.solver.add_clause([-act, Sc.edge_map[e] + 1])
                    for u in bp:
                        e = (min(vh, u), max(vh, u))
                        Sc.solver.add_clause([-act, -(Sc.edge_map[e] + 1)])
                    sat_p, col_p = Sc.solve(assumptions=[act])
                    if sat_p:
                        ok_p, msg_p = verify_2lf(ng, eg, col_p)
                        assert ok_p, f"verify_2lf failed on {gname} v={vh}: {msg_p}"
                        pairings_sat += 1
                    else:
                        def _recheck(Sg, vh=vh, rp=rp, bp=bp):
                            act2 = Sg._new_var()
                            for u in rp:
                                e = (min(vh, u), max(vh, u))
                                Sg.solver.add_clause([-act2, Sg.edge_map[e] + 1])
                            for u in bp:
                                e = (min(vh, u), max(vh, u))
                                Sg.solver.add_clause([-act2, -(Sg.edge_map[e] + 1)])
                            return [act2]
                        sat_both, _ = cross_check_unsat(ng, eg, _recheck)
                        assert sat_both is False
                        pairings_unsat += 1
                        if first_unsat_witness is None:
                            first_unsat_witness = {
                                "graph": gname,
                                "n": ng,
                                "m": len(eg),
                                "v": vh,
                                "pairing_idx": p_idx,
                                "red": list(rp),
                                "blue": list(bp),
                            }

    assert pairings_unsat == 0, f"Unexpected unconstrained n_4 UNSAT witness: {first_unsat_witness}"

    return {
        "hkvst_8v_glued46": {
            "n": 7,
            "m": len(e_glued),
            "is_2_degenerate": glued_is_2deg,
            "plain_2lf_sat": sat_glued46_plain,
            "split_4R_6B_sat_both_solvers": sat_glued46,
        },
        "cut_vertex_glued_2xG15a": {
            "n": n_cut,
            "m": len(e_cut),
            "is_2_degenerate": cut29_is_2deg,
            "plain_2lf_sat": sat_cut_plain,
            "unconstrained_pairings_sat": pairing_results,
            "unconstrained_all_3_pairings_sat": all(pairing_results.values()),
            "v3_constrained_pairings_sat_both_solvers": v3_pairing_results,
            "v3_constrained_all_3_pairings_sat": all(v3_pairing_results.values()),
        },
        "cut_vertex_2deg_G15a_plus_C4": {
            "n": n_18,
            "m": len(e_18),
            "is_2_degenerate": True,
            "max_deg": max(degs_18),
            "plain_2lf_sat": sat_18_plain,
            "unconstrained_pairings_sat": pairing_18_res,
            "unconstrained_all_3_pairings_sat": all(pairing_18_res.values()),
            "v3_constrained_pairings_sat_both_solvers": v3_pairing_18_res,
            "v3_constrained_all_3_pairings_sat": all(v3_pairing_18_res.values()),
        },
        "unconstrained_n4_all3_stress": {
            "graphs_tested": len(stress_pool),
            "deg4_vertices_tested": deg4_verts_tested,
            "pairings_tested": pairings_tested,
            "pairings_sat": pairings_sat,
            "pairings_unsat": pairings_unsat,
            "first_unsat_witness": first_unsat_witness,
        },
        "shared_outer_twinc4_g12_100": {
            "total": len(g12_batch),
            "plain_2lf_verified": plain_ok,
            "random_order_p8_plus": {"sat": p8_sat, "all_unsat": p8_unsat, "capped": p8_cap},
            "deg2_nonadj_order_p8_plus": {
                "sat": p8_deg2top_sat,
                "all_unsat": p8_deg2top_unsat,
                "capped": p8_deg2top_cap,
            },
        },
    }


def main():
    t0 = time.time()
    rng = random.Random(SEED)

    zero_nobad_16, suites_8c, benches, bench_by_name = build_phase8c_suites()

    # Build meshes_16 (8 meshes x 2 orders) matching Phase 13C pattern
    raw_meshes = build_nonbipartite_meshes(bench_by_name, rng)
    meshes_16 = []
    for nm, mn, mes, _ncells in raw_meshes:
        meshes_16.append((f"{nm}_canon", mn, mes, deg2_nonadj_first_order(mn, mes)))
        meshes_16.append((f"{nm}_rand", mn, mes, random_2deg_order(mn, mes, rng)))

    # Build girth5_200 and girth7_150
    high_girth_5 = []
    for i in range(200):
        gn, ges = gen_high_girth_2deg(rng.randint(12, 26), 5, rng)
        high_girth_5.append((f"girth5_{i}", gn, ges, random_2deg_order(gn, ges, rng)))

    high_girth_7 = []
    for i in range(150):
        gn, ges = gen_high_girth_2deg(rng.randint(16, 30), 7, rng)
        high_girth_7.append((f"girth7_{i}", gn, ges, random_2deg_order(gn, ges, rng)))

    adv_cases = build_adv_cases()

    res_14a = run_part14a(suites_8c, meshes_16, high_girth_5, high_girth_7, adv_cases)
    res_14b = run_part14b(zero_nobad_16, bench_by_name, suites_8c)
    res_14c = run_part14c(high_girth_5, high_girth_7, adv_cases, benches, suites_8c, rng)
    res_14d = run_part14d(bench_by_name, rng)

    out = {
        "seed": SEED,
        "runtime_sec": round(time.time() - t0, 3),
        "part14a_general_swap_and_dichotomy": res_14a,
        "part14b_deg3_compbit_and_deg2_top": res_14b,
        "part14c_typeA_sliding": res_14c,
        "part14d_unsat_refutations_and_shared_outer_g12": res_14d,
    }

    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print(f"DONE Phase 14 in {out['runtime_sec']}s -> {OUT_PATH}")
    print("Lean dichotomy audit:", out["part14a_general_swap_and_dichotomy"]["lean_wmax_dichotomy_audit"])
    for k, v in out["part14a_general_swap_and_dichotomy"]["suites"].items():
        print(f"  14A {k}: {v}")
    print("  14A adv:", out["part14a_general_swap_and_dichotomy"]["adversarial_cases"])
    print("14B suites:", out["part14b_deg3_compbit_and_deg2_top"]["suites"])
    print("14C high-girth & isolated C4:", out["part14c_typeA_sliding"])
    print("14D:", out["part14d_unsat_refutations_and_shared_outer_g12"])


if __name__ == "__main__":
    main()
