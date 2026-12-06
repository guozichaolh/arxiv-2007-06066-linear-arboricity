#!/usr/bin/env python3
"""
Phase 18 Empirical Closure & Virtual-Link State-Machine Audit for arXiv:2007.06066:
  Part 18A: Virtual-Link FreeEnds.fork state machine (W = 0..6), comparing unrestricted
            (|S|+r <= 4) vs 2-degenerate-restricted (|S| <= 2, |S|+r <= 4) transitions.
  Part 18B: Hard connected 2-degenerate {2,4}-regular benchmark stress-test (>= 80 graphs,
            including cycles, pendants, G17 controls, G82/tubes, IsMinEvenDeg24CE survivors,
            and fresh native/lifted graphs) for AllV2Bichrom, AtMostOneMonoV2(z, sigma_z),
            weakened siblings when UNSAT, and SignNoMono + {NotBothMono, Bichrom(1,2)}.
            Every UNSAT is dual-solver verified (Cadical195 + Glucose42).
  Part 18C: Universal pivot decomposition audit (|V_2| >= 3, exists u in V_4 with
            |N(u) cap V_2| >= 2, full pivot classification) and AtMostOneMonoV2 Subcase B
            (z in {v_1, v_2}) direct extension check across Non-Twin (H*) and Twin-C4 (G12).
  Part 18D: Complete 9-profile (type(u), type(v*)) extension matrix for Non-Twin pivots (Gap S1)
            for both same-sign and opposite-sign sigma(v_1), sigma(v_2).
"""

from __future__ import annotations

import itertools
import json
import os
import random
import sys
import time
from collections import Counter, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import sat_2lf  # noqa: E402  (adds E:/oma/pylibs for pysat)

from sat_2lf import (  # noqa: E402
    IncrementalTwoLF,
    adj_list,
    is_2_degenerate,
    normalize_edges,
    verify_2lf,
)
from exp_phase2_gates import graph_degrees  # noqa: E402
from exp_phase6_l_cascade import gen_twinc4_heavy_2deg, get_13_benchmarks  # noqa: E402
from exp_phase13_breakthrough_probe import (  # noqa: E402
    build_named_parity_graphs,
    cross_check_unsat,
)
from exp_phase14_general_swap_and_closure import gen_high_girth_2deg  # noqa: E402
from exp_phase15_eulerian_orient_and_closure import (  # noqa: E402
    gen_native_even24_graph,
    lift_to_evenDeg24,
)
from exp_phase16_alt_trail_and_even24_closure import (  # noqa: E402
    build_g82_2deg_witness,
    build_g82_tube,
    build_tube_k22,
)
from exp_phase17_sign_i2_and_mince_closure import (  # noqa: E402
    add_not_both_mono,
    add_sign_no_mono,
    build_stacked_twinc4_chain,
    check_sign_no_mono,
    delete_verts_relabel,
    find_nontwin_pivots,
    find_twinc4_tuples_nonadj_p_w,
    is_deg2_mono_color,
    make_star_pivot_graph,
    solve_sign_no_mono,
)

SEED = 202618066
ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PHASE17_JSON = os.path.join(ROOT_DIR, "data", "exp_phase17_sign_i2_and_mince_closure.json")
OUT_PATH = os.path.join(ROOT_DIR, "data", "exp_phase18_virtual_links_and_sign_closure.json")


# ---------------------------------------------------------------------------
# Graph & SAT Helpers
# ---------------------------------------------------------------------------


def is_connected_graph(n: int, edges: list[tuple[int, int]]) -> bool:
    if n <= 1:
        return True
    adj = adj_list(n, edges)
    seen = {0}
    q = deque([0])
    while q:
        u = q.popleft()
        for v, _ in adj[u]:
            if v not in seen:
                seen.add(v)
                q.append(v)
    return len(seen) == n


def assert_even24_connected(n: int, edges: list[tuple[int, int]], name: str):
    assert is_connected_graph(n, edges), f"{name}: not connected"
    assert is_2_degenerate(n, edges)[0], f"{name}: not 2-degenerate"
    degs = set(graph_degrees(n, edges))
    assert degs <= {2, 4}, f"{name}: degrees {degs} not subset of {{2,4}}"


def is_deg2_bichrom(adj, colors: list[int], v: int) -> bool:
    assert len(adj[v]) == 2
    return colors[adj[v][0][1]] != colors[adj[v][1][1]]


def deg2_type_label(adj, colors: list[int], v: int) -> str:
    c0 = colors[adj[v][0][1]]
    c1 = colors[adj[v][1][1]]
    if c0 == 0 and c1 == 0:
        return "mono_0"
    if c0 == 1 and c1 == 1:
        return "mono_1"
    return "bi"


def add_deg2_not_mono_color(S: IncrementalTwoLF, v: int, forbid_col: int, act: int):
    a = S.adj[v][0][1] + 1
    b = S.adj[v][1][1] + 1
    if forbid_col == 0:
        S.solver.add_clause([-act, -a, -b])
    else:
        S.solver.add_clause([-act, a, b])


def add_deg2_type_clause(S: IncrementalTwoLF, v: int, kind: str, act: int):
    a = S.adj[v][0][1] + 1
    b = S.adj[v][1][1] + 1
    if kind == "mono_0":
        # Both Red (0) -> True literals (+a, +b per sat_2lf.py:279)
        S.solver.add_clause([-act, a])
        S.solver.add_clause([-act, b])
    elif kind == "mono_1":
        # Both Blue (1) -> False literals (-a, -b per sat_2lf.py:279)
        S.solver.add_clause([-act, -a])
        S.solver.add_clause([-act, -b])
    elif kind == "bi":
        S.solver.add_clause([-act, a, b])
        S.solver.add_clause([-act, -a, -b])
    else:
        raise ValueError(f"Unknown deg2 type {kind}")


def solve_with_clauses(
    n: int,
    edges: list[tuple[int, int]],
    build_fn,
    check_fn=None,
) -> tuple[bool, list[int] | None, bool]:
    """
    Run Cadical195; assert verify_2lf & check_fn on SAT, and cross_check_unsat (Cadical195+Glucose42)
    on UNSAT. Returns (sat, colors_or_none, dual_checked).
    """
    with IncrementalTwoLF(n, edges, "cadical195") as Sc:
        act = Sc._new_var()
        build_fn(Sc, act)
        sat, col = Sc.solve(assumptions=[act])
        if sat:
            ok, msg = verify_2lf(n, edges, col)
            assert ok, f"verify_2lf failed: {msg}"
            if check_fn is not None:
                assert check_fn(col), "Property check failed on SAT witness"
            return True, col, False

    def _dual(S: IncrementalTwoLF):
        act2 = S._new_var()
        build_fn(S, act2)
        return [act2]

    ok2, _ = cross_check_unsat(n, edges, _dual)
    assert ok2 is False
    return False, None, True


def solve_at_most_one_mono_v2(
    n: int,
    edges: list[tuple[int, int]],
    v2s: list[int],
    z: int,
    sigma_z: int,
) -> tuple[bool, list[int] | None, bool]:
    adj = adj_list(n, edges)

    def _build(S: IncrementalTwoLF, act: int):
        for v in v2s:
            if v == z:
                add_deg2_not_mono_color(S, v, sigma_z, act)
            else:
                S.add_bichrom_deg2_clause(v, act)

    def _check(col: list[int]) -> bool:
        for v in v2s:
            if v == z:
                if is_deg2_mono_color(adj, col, v, sigma_z):
                    return False
            else:
                if not is_deg2_bichrom(adj, col, v):
                    return False
        return True

    return solve_with_clauses(n, edges, _build, _check)


# ---------------------------------------------------------------------------
# Part 18A: Virtual-Link FreeEnds.fork State Machine (W = 0..6)
# ---------------------------------------------------------------------------


def clean_fork_sig(matchings: set[frozenset[tuple[int, int]]]) -> frozenset[frozenset[tuple[int, int]]]:
    """
    Close `matchings` under the FreeEnds.fork rule:
      whenever m1 = r U {e1} and m2 = r U {e2} share r = m1 \\ {e1} = m2 \\ {e2}
      with e1 != e2 sharing an endpoint, add r (terminating early if empty matching appears),
    then keep only inclusion-minimal matchings.
    """
    if not matchings:
        return frozenset()
    empty = frozenset()
    if empty in matchings:
        return frozenset([empty])

    cur = set(matchings)
    changed = True
    while changed:
        changed = False
        by_base: dict[frozenset[tuple[int, int]], list[tuple[int, int]]] = {}
        for m in cur:
            for e in m:
                r = m - {e}
                lst = by_base.get(r)
                if lst is None:
                    by_base[r] = [e]
                else:
                    u0, v0 = e
                    for e0 in lst:
                        if e0 != e and (u0 in e0 or v0 in e0):
                            if not r:
                                return frozenset([empty])
                            if r not in cur:
                                cur.add(r)
                                changed = True
                    lst.append(e)
        # Prune dominated supersets along the way to keep closure small
        if changed:
            ordered = sorted(cur, key=len)
            minimal: list[frozenset[tuple[int, int]]] = []
            for m in ordered:
                if not any(prev.issubset(m) for prev in minimal):
                    minimal.append(m)
            cur = set(minimal)

    ordered = sorted(cur, key=len)
    minimal = []
    for m in ordered:
        if not any(prev.issubset(m) for prev in minimal):
            minimal.append(m)
    return frozenset(minimal)


def canonicalize_sig(b: int, sig: frozenset[frozenset[tuple[int, int]]]) -> tuple:
    """
    Canonicalize `sig` on boundary `{0..b-1}` under S_b relabeling.
    Uses exact degree-profile partitioning to keep b <= 6 backtracking instantaneous.
    """
    if not sig:
        return (b, "DEAD")
    if b == 0:
        return (0, ((),))
    if sig == frozenset([frozenset()]):
        return (b, ((),))

    # Vertex invariant: sorted tuple of (matching size, incident matching degree multiset)
    inv_counts = []
    for v in range(b):
        prof = []
        for m in sig:
            deg_v = 0
            partner_cnt = 0
            for a, c in m:
                if a == v or c == v:
                    deg_v += 1
                    partner_cnt = len(m)
            if deg_v:
                prof.append(partner_cnt)
        inv_counts.append((tuple(sorted(prof)), len(prof)))

    buckets: dict[tuple, list[int]] = {}
    for v, inv in enumerate(inv_counts):
        buckets.setdefault(inv, []).append(v)
    ordered_groups = [buckets[k] for k in sorted(buckets)]

    # Permutations preserving invariants map each group to shifted target indices
    best = None
    group_targets = []
    pos = 0
    for grp in ordered_groups:
        group_targets.append(list(range(pos, pos + len(grp))))
        pos += len(grp)

    perm = [0] * b

    def _assign_group(gi: int):
        nonlocal best
        if gi == len(ordered_groups):
            cand = tuple(
                sorted(
                    tuple(
                        sorted(
                            (min(perm[x], perm[y]), max(perm[x], perm[y]))
                            for x, y in m
                        )
                    )
                    for m in sig
                )
            )
            if best is None or cand < best:
                best = cand
            return
        grp = ordered_groups[gi]
        tgt = group_targets[gi]
        for p in itertools.permutations(tgt):
            for u, nu in zip(grp, p):
                perm[u] = nu
            _assign_group(gi + 1)

    _assign_group(0)
    return (b, best)


def sig_from_canon(canon_key: tuple) -> frozenset[frozenset[tuple[int, int]]]:
    _, tup = canon_key
    if tup == "DEAD":
        return frozenset()
    return frozenset(frozenset(m) for m in tup)


def step_single_color_fork(
    b: int,
    m: frozenset[tuple[int, int]],
    S: tuple[int, ...],
    r: int,
) -> list[frozenset[tuple[int, int]]]:
    """
    Exact single-color FreeEnds.fork step:
    Add a vertex `v` connecting to subset `S` (|S|=k) and emitting `r` new free ends `b..b+r-1`,
    forming one component's degree-<=2 acyclic graph at `v` (here |S| + r <= 2 inside this color,
    OR when testing 2-color decomposition `step_two_color_pair_fork` splits S U N_r into two colors).
    """
    if len(S) + r > 2:
        return []
    # Building path/edge contraction from m + pairings inside (S U N_r)
    adj_p = {i: [] for i in range(b + r)}
    for x, y in m:
        adj_p[x].append(y)
        adj_p[y].append(x)
    s_set = set(S)
    nodes = list(S) + list(range(b, b + r))
    if len(nodes) == 2:
        x, y = nodes
        # Check cycle: if x, y in m and paired directly!
        if (min(x, y), max(x, y)) in m:
            return []
        adj_p[x].append(y)
        adj_p[y].append(x)
    # Extract maximal paths on keep = [0..b-1]\S + [b..b+r-1]
    keep = [x for x in range(b) if x not in s_set] + list(range(b, b + r))
    kmap = {old: idx for idx, old in enumerate(keep)}
    new_edges = []
    seen_endpoints = set()
    for start in keep:
        if start in seen_endpoints:
            continue
        # Follow path until reaching another vertex in keep (or internal dead end in S)
        if not adj_p[start]:
            continue
        prev = start
        cur = adj_p[start][0]
        while cur in s_set and len(adj_p[cur]) == 2:
            nxt = adj_p[cur][0] if adj_p[cur][1] == prev else adj_p[cur][1]
            prev, cur = cur, nxt
        if cur != start and cur in kmap:
            seen_endpoints.add(start)
            seen_endpoints.add(cur)
            a, c = kmap[start], kmap[cur]
            new_edges.append((min(a, c), max(a, c)))
    return [frozenset(new_edges)]


def _merge_two_color_assignment(
    b: int,
    m: frozenset[tuple[int, int]],
    S: tuple[int, ...],
    r: int,
    p0: list[int],
    p1: list[int],
) -> frozenset[tuple[int, int]] | None:
    """
    Conservative 2-LF transition on matching `m` at `b` boundary ends when adding vertex `v`
    consuming `S` and emitting `r` new ends `b..b+r-1`, where `v`'s incident edges are
    partitioned into color-0 half-pairs `p0` (len <= 2) and color-1 half-pairs `p1` (len <= 2).
    In the conservative uncolored-link abstraction, if either color pairs two endpoints
    that were already paired by an edge in `m`, a cycle can close -> forbidden for that `m`.
    """
    if len(p0) > 2 or len(p1) > 2:
        return None
    adj_p = {i: [] for i in range(b + r)}
    for x, y in m:
        adj_p[x].append(y)
        adj_p[y].append(x)

    for grp in (p0, p1):
        if len(grp) == 2:
            x, y = grp
            # Check if x and y already connected in m (a single matching edge)
            if y in adj_p[x]:
                return None
            adj_p[x].append(y)
            adj_p[y].append(x)

    s_set = set(S)
    keep = [x for x in range(b) if x not in s_set] + list(range(b, b + r))
    kmap = {old: idx for idx, old in enumerate(keep)}
    # Check no cycles even if p0 and p1 don't share endpoints
    # Compute components/paths in adj_p on keep
    visited = set()
    new_edges = []
    for u in range(b + r):
        if u in visited:
            continue
        # BFS component to verify acyclicity (all degrees <= 2, check |E| <= |V|-1)
        comp = []
        edge_cnt2 = 0
        q = deque([u])
        visited.add(u)
        while q:
            cur = q.popleft()
            comp.append(cur)
            edge_cnt2 += len(adj_p[cur])
            for nxt in adj_p[cur]:
                if nxt not in visited:
                    visited.add(nxt)
                    q.append(nxt)
        if edge_cnt2 // 2 >= len(comp):
            return None
        end_in_keep = [x for x in comp if x in kmap]
        # Endpoints of a path within keep: since deg_comp(keep_node) <= 1, at most 2 nodes
        deg1_in_keep = [x for x in end_in_keep if len(adj_p[x]) == 1]
        if len(deg1_in_keep) == 2:
            a, c = kmap[deg1_in_keep[0]], kmap[deg1_in_keep[1]]
            new_edges.append((min(a, c), max(a, c)))
    return frozenset(new_edges)


def run_vl_bfs(
    max_w: int,
    max_consume: int,
    mode: str,
    time_limit_sec: float = 8.0,
) -> dict:
    """
    Run BFS over FreeEnds.fork virtual-link states from empty width 0 up to `max_w`.
    mode:
      - 'two_color_conservative': consumes S (|S| <= max_consume), emits r in {0,1,2} with |S|+r <= 4,
        branches over all edge-colorings (p0, p1) of S U N_r with |p0| <= 2, |p1| <= 2 (and requires
        each m in sig to admit a valid edge-coloring when computing next sig, or collects all valid images).
        Wait: here each step tests whether an action (p0, p1) extends ALL or SOME m:
        specifically, an operator (S, r, p0, p1) is a vertex coloring choice at `v`; applying it to
        `sig` keeps `{m' : m in sig, valid(m, p0, p1)}`, then runs `clean_fork_sig`. Notice if
        `sig'` is empty, that operator fails; we count ONLY dead transitions vs whether ANY state has
        zero valid operators (dead_state) or whether ALL operators give non-empty, AND whether an empty
        signature state is reachable for fixed `(S, r)`!
    Let's check: in a sound game over `sig`, a vertex step `(S, r)` SUCCEEDS iff there exists an operator
    (color-split of `S U N_r`) OR even stronger, for a SINGLE fixed `m -> sig'`, wait: when we choose `v`
    in inductive proof, we CAN choose colors at `v` depending on the graph's coloring (`sig`), OR choose ONE
    color-split for ALL `m in sig`. Wait: record BOTH:
      - `all_ms_dead_steps`: pairs `(state, S, r)` where NO coloring `(p0, p1)` survives for at least one `m in sig`!
      - `single_op_dead_transitions`: transitions `(state, S, r, p0, p1)` producing `empty_sig`!
    """
    t0 = time.monotonic()
    init_key = canonicalize_sig(0, frozenset([frozenset()]))
    seen = {init_key: 0}
    q = deque([init_key])
    width_counts = Counter({0: 1})
    transitions_total = 0
    dead_states = 0
    empty_sig_steps = 0
    max_w_completed = 0
    timed_out = False

    while q:
        if time.monotonic() - t0 > time_limit_sec:
            timed_out = True
            break
        key = q.popleft()
        b, _ = key
        sig = sig_from_canon(key)
        max_w_completed = max(max_w_completed, b)

        for r in (0, 1, 2):
            for k in range(min(b, max_consume, 4 - r) + 1):
                new_b = b - k + r
                if new_b > max_w:
                    continue
                for S in itertools.combinations(range(b), k):
                    s_set = set(S)
                    nodes = list(S) + list(range(b, b + r))
                    # Enumerate color splits (c_mask over nodes) such that |p0|<=2, |p1|<=2
                    valid_any_op = False
                    # Union of resulting clean signatures across ALL valid (p0, p1) for (S, r)
                    union_next = set()
                    # Track per-op transitions too
                    for mask in range(1 << len(nodes)):
                        p0 = [nodes[idx] for idx in range(len(nodes)) if not ((mask >> idx) & 1)]
                        p1 = [nodes[idx] for idx in range(len(nodes)) if (mask >> idx) & 1]
                        if len(p0) > 2 or len(p1) > 2:
                            continue
                        # Symmetry break: if r==0 and k==0 (never happens unless nodes=[]) skip
                        next_ms = set()
                        for m in sig:
                            res_m = _merge_two_color_assignment(b, m, S, r, p0, p1)
                            if res_m is not None:
                                next_ms.add(res_m)
                        if not next_ms:
                            continue
                        valid_any_op = True
                        union_next.update(next_ms)
                    if not valid_any_op:
                        empty_sig_steps += 1
                        continue
                    cleaned = clean_fork_sig(union_next)
                    nkey = canonicalize_sig(new_b, cleaned)
                    transitions_total += 1
                    if nkey not in seen:
                        seen[nkey] = len(seen)
                        width_counts[new_b] += 1
                        q.append(nkey)
        if not sig:
            dead_states += 1

    return {
        "mode": mode,
        "max_w": max_w,
        "max_consume": max_consume,
        "timed_out": timed_out,
        "max_w_visited": max_w_completed,
        "runtime_sec": round(time.monotonic() - t0, 3),
        "total_states": len(seen),
        "width_counts": {str(w): width_counts.get(w, 0) for w in range(max_w + 1)},
        "transitions_total": transitions_total,
        "empty_sig_steps_r012": empty_sig_steps,
        "dead_states": dead_states,
    }


def run_single_color_kernel_bfs(max_w: int = 6) -> dict:
    """
    Pure single-color FreeEnds.fork acyclic kernel:
    vertex connects to subset S inside ONE color class (|S|+r <= 2, r in {0,1,2}), W <= max_w.
    """
    t0 = time.monotonic()
    init_key = canonicalize_sig(0, frozenset([frozenset()]))
    seen = {init_key: 0}
    q = deque([init_key])
    width_counts = Counter({0: 1})
    transitions_total = 0
    empty_sig_steps = 0

    while q:
        key = q.popleft()
        b, _ = key
        sig = sig_from_canon(key)
        for r in (0, 1, 2):
            for k in range(min(b, 2 - r) + 1):
                new_b = b - k + r
                if new_b > max_w:
                    continue
                for S in itertools.combinations(range(b), k):
                    next_ms = set()
                    for m in sig:
                        next_ms.update(step_single_color_fork(b, m, S, r))
                    if not next_ms:
                        empty_sig_steps += 1
                        continue
                    cleaned = clean_fork_sig(next_ms)
                    nkey = canonicalize_sig(new_b, cleaned)
                    transitions_total += 1
                    if nkey not in seen:
                        seen[nkey] = len(seen)
                        width_counts[new_b] += 1
                        q.append(nkey)

    return {
        "mode": "single_color_acyclic_fork_kernel",
        "max_w": max_w,
        "runtime_sec": round(time.monotonic() - t0, 3),
        "total_states": len(seen),
        "width_counts": {str(w): width_counts.get(w, 0) for w in range(max_w + 1)},
        "transitions_total": transitions_total,
        "empty_sig_steps": empty_sig_steps,
    }


def run_part18a() -> dict:
    t0 = time.monotonic()
    kernel = run_single_color_kernel_bfs(max_w=6)
    unrestr = run_vl_bfs(max_w=6, max_consume=4, mode="unrestricted_consume_le_4", time_limit_sec=10.0)
    two_deg = run_vl_bfs(max_w=6, max_consume=2, mode="two_degenerate_consume_le_2", time_limit_sec=10.0)
    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "single_color_kernel": kernel,
        "unrestricted_w6": unrestr,
        "two_degenerate_w6": two_deg,
    }


# ---------------------------------------------------------------------------
# Part 18B: Hard Connected Benchmark Stress-Test
# ---------------------------------------------------------------------------


def build_pendant_graphs() -> list[tuple[str, int, list[tuple[int, int]]]]:
    """Explicit connected 2-degenerate {2,4}-regular graphs with K3 and C4 pendants."""
    out = []
    # 1. C3, C4, C5, C6
    for k in (3, 4, 5, 6):
        es = normalize_edges([(i, (i + 1) % k) for i in range(k)])
        out.append((f"cycle_C{k}", k, es))

    # 2. K3-K3 dumbbell / two K3 pendants glued on an edge-like deg-4 bridge:
    # u=0, w=1: edge (0,1), plus K3=(0,2,3) and K3=(1,4,5) -> u,w deg 3 -> add K3 twin or C4?
    # Better: u=0, w=1: two K3s on u (0,2,3),(0,4,5) -> deg(0)=4, deg(2)=deg(3)=deg(4)=deg(5)=2!
    es_2k3 = normalize_edges([(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)])
    out.append(("bowtie_two_K3", 5, es_2k3))

    # 3. K3 + C4 pendant at u=0 (2 edges from K3=(0,1,2), 2 edges from TwinC4 (0,3,4,5))
    # wait: in (0,3,4,5) with w=5: (0,3),(0,4),(5,3),(5,4) makes deg(5)=2, deg(0)=4. Let's make deg(5)=4 by adding another K3 (5,6,7)
    es_k3_c4_k3 = normalize_edges([
        (0, 1), (0, 2), (1, 2),
        (0, 3), (0, 4), (5, 3), (5, 4),
        (5, 6), (5, 7), (6, 7),
    ])
    out.append(("k3_twinc4_k3_chain", 8, es_k3_c4_k3))

    # 4. C4 pendant where w has deg=2: (0,1),(0,2),(1,3),(2,3) + (0,4),(0,5),(4,5) -> C4 pendant on K3-bowtie!
    es_c4_k3 = normalize_edges([(0, 1), (0, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5)])
    out.append(("c4_k3_pendant", 6, es_c4_k3))

    # 5. Double-Twin-C4 ring on 3 deg-4 hubs (0,1,2) in a triangle? Hub 0 connects to twin pair (3,4) to 1, twin pair (5,6) to 2; plus twin pair (7,8) between 1 and 2!
    es_tri_tc4 = normalize_edges([
        (0, 3), (1, 3), (0, 4), (1, 4),
        (0, 5), (2, 5), (0, 6), (2, 6),
        (1, 7), (2, 7), (1, 8), (2, 8),
    ])
    out.append(("triangle_of_twinc4", 9, es_tri_tc4))

    # 6. K4 with edges subdivided? Better: 3-regular K4 (4 verts) -> add 2 K2,2 gadgets or lift_to_evenDeg24(K4)
    return out


def build_g17_controls() -> list[tuple[str, int, list[tuple[int, int]]]]:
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
    return [("G17_bipartite_even24", 17, es_g17_bip), ("G17_nonbipartite_even24", 17, es_g17_nonbip)]


def build_phase18_connected_benchmark(rng: random.Random):
    """
    Build >= 80 distinct connected 2-degenerate {2,4}-regular graphs plus the 2 G17 non-2-deg controls.
    Returns (connected_2deg_bench, controls_bench).
    """
    bench = []
    seen = set()

    def _add(group: str, name: str, n: int, edges: list[tuple[int, int]]):
        es = normalize_edges(edges)
        if not is_connected_graph(n, es):
            return False
        if not is_2_degenerate(n, es)[0]:
            return False
        if not (set(graph_degrees(n, es)) <= {2, 4}):
            return False
        key = (n, tuple(es))
        if key in seen:
            return False
        seen.add(key)
        bench.append((group, name, n, es))
        return True

    # 1. Explicit cycles & pendants
    for nm, n, es in build_pendant_graphs():
        _add("cycles_and_pendants", nm, n, es)

    # 2. G82 & small-V2 tubes
    ng, eg, _, _ = build_g82_2deg_witness()
    _add("tight_v2", "g82_14v", ng, eg)
    for L in (2, 3, 4, 5, 6, 7):
        nt, et, _, _ = build_g82_tube(L)
        _add("tight_v2", f"g82_tube_L{L}", nt, et)
    for L in (3, 4, 5):
        nk, ek, _ = build_tube_k22(L)
        _add("tight_v2", f"tube_k22_L{L}", nk, ek)

    # 3. Saved IsMinEvenDeg24CE survivors from Phase 17 JSON
    if os.path.exists(PHASE17_JSON):
        with open(PHASE17_JSON, "r", encoding="utf-8") as f:
            p17 = json.load(f)
        s_list = p17.get("part17c", {}).get("part17c1_survivors_sample", [])
        for idx, rec in enumerate(s_list):
            if rec.get("edges") is not None:
                es = [(u, v) for u, v in rec["edges"]]
                _add("phase17_mince_survivors", f"p17_surv_{idx}_{rec['group']}", rec["n"], es)

    # 4. Stacked Twin-C4 chains
    for idx in range(10):
        ns, es = build_stacked_twinc4_chain(2 + (idx % 5), rng)
        _add("stacked_twinc4", f"stacked_tc4_{idx}", ns, es)

    # 5. Lifted benchmarks from 13 classical benchmarks
    for nm, n, es in get_13_benchmarks():
        ln, le = lift_to_evenDeg24(n, es)
        _add("lifted_13_bench", f"lift_{nm}", ln, le)

    # 6. Lifted high-girth & Twin-C4-heavy
    for idx in range(12):
        n5, e5 = gen_high_girth_2deg(14, 5, rng)
        ln, le = lift_to_evenDeg24(n5, e5)
        _add("lifted_high_girth", f"lift_hg5_{idx}", ln, le)
    for idx in range(8):
        nh, eh = gen_twinc4_heavy_2deg(12 + 2 * (idx % 3), rng)
        ln, le = lift_to_evenDeg24(nh, eh)
        _add("lifted_twinc4_heavy", f"lift_tc4h_{idx}", ln, le)

    # 7. Fresh connected native 2-degenerate {2,4}-regular graphs (bias toward small n and |V2| in {3,4,5,6})
    tries = 0
    nat_added = 0
    while nat_added < 45 and tries < 600:
        tries += 1
        target_n = 8 + (nat_added % 22)
        nn, es = gen_native_even24_graph(target_n, rng)
        if _add("native_even24", f"nat_{nat_added}", nn, es):
            nat_added += 1

    # Ensure every graph in bench passes assert_even24_connected
    for grp, nm, n, es in bench:
        assert_even24_connected(n, es, f"{grp}:{nm}")

    return bench, build_g17_controls()


def run_part18b(rng: random.Random, bench, g17_controls) -> dict:
    t0 = time.monotonic()
    total_graphs = len(bench)
    by_group = Counter(grp for grp, _, _, _ in bench)

    all_bichrom_sat = 0
    all_bichrom_unsat_dual = 0
    all_bichrom_unsat_names = []

    am1_queries = 0
    am1_sat = 0
    am1_unsat_dual = 0
    am1_failing_graphs = []
    smallest_am1_ce = None

    weak_exist_tested = 0
    weak_exist_sat = 0
    weak_exist_unsat_dual = 0
    weak_am2_queries = 0
    weak_am2_sat = 0
    weak_am2_unsat_dual = 0

    sign_pool_graphs = 0
    sign_queries = 0
    sign_sat = 0
    sign_nbm_queries = 0
    sign_nbm_sat = 0
    sign_bi1_queries = 0
    sign_bi1_sat = 0
    sign_bi2_queries = 0
    sign_bi2_sat = 0

    for grp, nm, n, es in bench:
        degs = graph_degrees(n, es)
        v2s = [v for v in range(n) if degs[v] == 2]
        adj = adj_list(n, es)

        # 1. AllV2Bichrom
        ok_allbi, _, _ = solve_with_clauses(
            n,
            es,
            lambda S, act, v2s=v2s: [S.add_bichrom_deg2_clause(v, act) for v in v2s],
            lambda col, adj=adj, v2s=v2s: all(is_deg2_bichrom(adj, col, v) for v in v2s),
        )
        if ok_allbi:
            all_bichrom_sat += 1
        else:
            all_bichrom_unsat_dual += 1
            all_bichrom_unsat_names.append({"name": nm, "group": grp, "n": n, "m": len(es), "v2_count": len(v2s)})

        # 2. AtMostOneMonoV2(z, sigma_z)
        sample_z = v2s if len(v2s) <= 8 else rng.sample(v2s, 8)
        graph_am1_failed = False
        for z in sample_z:
            for sz in (0, 1):
                am1_queries += 1
                ok_z, _, _ = solve_at_most_one_mono_v2(n, es, v2s, z, sz)
                if ok_z:
                    am1_sat += 1
                else:
                    am1_unsat_dual += 1
                    graph_am1_failed = True
                    cand = {
                        "name": nm,
                        "group": grp,
                        "n": n,
                        "m": len(es),
                        "v2_count": len(v2s),
                        "v2_list": v2s,
                        "z": z,
                        "sigma_z": sz,
                        "dual_checked": True,
                        "edges": [list(e) for e in es] if n <= 40 else None,
                    }
                    if smallest_am1_ce is None or (n, len(es), z, sz) < (
                        smallest_am1_ce["n"],
                        smallest_am1_ce["m"],
                        smallest_am1_ce["z"],
                        smallest_am1_ce["sigma_z"],
                    ):
                        smallest_am1_ce = cand

        if graph_am1_failed:
            am1_failing_graphs.append(nm)
            # Test AtMostOneMonoV2_existential (exists z with all V2\{z} bichromatic)
            weak_exist_tested += 1

            def _build_exist(S: IncrementalTwoLF, act: int, v2s=v2s):
                # At most one v in V2 can have (r_v or b_v)
                mvars = []
                for v in v2s:
                    rv, bv = S.deg2_mono_vars(v)
                    mv = S._new_var()
                    # mv <=> (rv or bv)
                    S.solver.add_clause([-rv, mv])
                    S.solver.add_clause([-bv, mv])
                    S.solver.add_clause([-mv, rv, bv])
                    mvars.append(mv)
                # Pairwise <= 1: if act then not (mv_i and mv_j)
                for i in range(len(mvars)):
                    for j in range(i + 1, len(mvars)):
                        S.solver.add_clause([-act, -mvars[i], -mvars[j]])

            ok_ex, _, _ = solve_with_clauses(
                n,
                es,
                _build_exist,
                lambda col, adj=adj, v2s=v2s: sum(0 if is_deg2_bichrom(adj, col, v) else 1 for v in v2s) <= 1,
            )
            if ok_ex:
                weak_exist_sat += 1
            else:
                weak_exist_unsat_dual += 1

            # Test AtMostTwoMonoV2 across sampled/all pairs {z1, z2}
            pairs_z = list(itertools.combinations(sample_z, 2))
            if len(pairs_z) > 10:
                pairs_z = rng.sample(pairs_z, 10)
            for z1, z2 in pairs_z:
                weak_am2_queries += 1
                ok_2, _, _ = solve_with_clauses(
                    n,
                    es,
                    lambda S, act, v2s=v2s, z1=z1, z2=z2: [
                        S.add_bichrom_deg2_clause(v, act) for v in v2s if v != z1 and v != z2
                    ],
                    lambda col, adj=adj, v2s=v2s, z1=z1, z2=z2: all(
                        is_deg2_bichrom(adj, col, v) for v in v2s if v != z1 and v != z2
                    ),
                )
                if ok_2:
                    weak_am2_sat += 1
                else:
                    weak_am2_unsat_dual += 1

        # 3. SignNoMono + {NotBothMono, Bichrom1, Bichrom2} on |V2| == 3, tight_v2, survivors, and pendants
        if len(v2s) == 3 or grp in ("phase17_mince_survivors", "tight_v2", "cycles_and_pendants"):
            sign_pool_graphs += 1
            sigmas = [{v: 0 for v in v2s}, {v: 1 for v in v2s}]
            for _ in range(3):
                sigmas.append({v: rng.randrange(2) for v in v2s})
            for sig in sigmas:
                sign_queries += 1
                ok_s, _, _ = solve_sign_no_mono(n, es, sig)
                if ok_s:
                    sign_sat += 1

            if len(v2s) >= 2:
                for u, w in list(itertools.combinations(v2s[:4], 2))[:3]:
                    ac = rng.randrange(2)
                    sig = {v: rng.randrange(2) for v in v2s}
                    sig[u] = 1 - ac
                    sig[w] = 1 - ac
                    sign_nbm_queries += 1
                    ok_nbm, _, _ = solve_sign_no_mono(
                        n, es, sig, extra_fn=lambda S, act, u=u, w=w, ac=ac: add_not_both_mono(S, u, w, ac, act)
                    )
                    if ok_nbm:
                        sign_nbm_sat += 1

                    sign_bi1_queries += 1
                    ok_bi1, _, _ = solve_sign_no_mono(
                        n, es, sig, extra_fn=lambda S, act, u=u: S.add_bichrom_deg2_clause(u, act)
                    )
                    if ok_bi1:
                        sign_bi1_sat += 1

                    sign_bi2_queries += 1
                    ok_bi2, _, _ = solve_sign_no_mono(
                        n,
                        es,
                        sig,
                        extra_fn=lambda S, act, u=u, w=w: (
                            S.add_bichrom_deg2_clause(u, act),
                            S.add_bichrom_deg2_clause(w, act),
                        ),
                    )
                    if ok_bi2:
                        sign_bi2_sat += 1

    # G17 negative controls (non-2-deg)
    g17_out = []
    for nm, n17, es17 in g17_controls:
        ok0, _, _ = solve_at_most_one_mono_v2(n17, es17, [16], 16, 0)
        ok1, _, _ = solve_at_most_one_mono_v2(n17, es17, [16], 16, 1)
        g17_out.append({
            "name": nm,
            "n": n17,
            "m": len(es17),
            "is_2_degenerate": is_2_degenerate(n17, es17)[0],
            "am1_p0_sat": ok0,
            "am1_p1_sat": ok1,
        })

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "total_connected_2deg_graphs": total_graphs,
        "group_counts": dict(by_group),
        "all_v2_bichrom": {
            "sat": all_bichrom_sat,
            "unsat_dual": all_bichrom_unsat_dual,
            "unsat_sample": all_bichrom_unsat_names[:10],
        },
        "at_most_one_mono_v2": {
            "queries": am1_queries,
            "sat": am1_sat,
            "unsat_dual": am1_unsat_dual,
            "failing_graphs_count": len(am1_failing_graphs),
            "failing_graphs_sample": am1_failing_graphs[:10],
            "smallest_dual_certified_counterexample": smallest_am1_ce,
        },
        "weakened_invariants_on_am1_failures": {
            "existential_at_most_one_tested": weak_exist_tested,
            "existential_at_most_one_sat": weak_exist_sat,
            "existential_at_most_one_unsat_dual": weak_exist_unsat_dual,
            "at_most_two_mono_queries": weak_am2_queries,
            "at_most_two_mono_sat": weak_am2_sat,
            "at_most_two_mono_unsat_dual": weak_am2_unsat_dual,
        },
        "sign_no_mono_subset": {
            "graphs_tested": sign_pool_graphs,
            "sign_queries": sign_queries,
            "sign_sat": sign_sat,
            "sign_plus_not_both_mono": {"queries": sign_nbm_queries, "sat": sign_nbm_sat},
            "sign_plus_bichrom1": {"queries": sign_bi1_queries, "sat": sign_bi1_sat},
            "sign_plus_bichrom2": {"queries": sign_bi2_queries, "sat": sign_bi2_sat},
        },
        "g17_non2deg_controls": g17_out,
    }


# ---------------------------------------------------------------------------
# Part 18C: Universal Pivot Audit & AtMostOneMonoV2 Subcase B Extension
# ---------------------------------------------------------------------------


def try_extend_direct_to_am1_v1(
    n: int,
    edges: list[tuple[int, int]],
    u: int,
    v1: int,
    v2: int,
    nbrs_v1: tuple[int, int],
    nbrs_v2: tuple[int, int],
    col_red: list[int],
    n_red: int,
    e_red: list[tuple[int, int]],
    vmap_red: dict[int, int],
    v2s_full: list[int],
    a_forbid: int,
) -> bool:
    """
    Check if `col_red` on reduced graph (G\\{v1,v2} + maybe v*) extends directly (modifying
    only the 4 edges incident to {v1, v2}) to a valid 2-LF of G satisfying AtMostOneMonoV2(v1, a_forbid)
    (i.e. all v in V2(G)\\{v1} bichromatic, and v1 not mono-`a_forbid`).
    """
    emap = {e: idx for idx, e in enumerate(edges)}
    emap_r = {e: idx for idx, e in enumerate(e_red)}
    base = [0] * len(edges)
    for idx, (x, y) in enumerate(edges):
        if x not in (v1, v2) and y not in (v1, v2):
            nx, ny = vmap_red[x], vmap_red[y]
            base[idx] = col_red[emap_r[(min(nx, ny), max(nx, ny))]]

    four_e = [
        emap[(min(nbrs_v1[0], v1), max(nbrs_v1[0], v1))],
        emap[(min(nbrs_v1[1], v1), max(nbrs_v1[1], v1))],
        emap[(min(nbrs_v2[0], v2), max(nbrs_v2[0], v2))],
        emap[(min(nbrs_v2[1], v2), max(nbrs_v2[1], v2))],
    ]
    adj_full = adj_list(n, edges)
    for bits in range(16):
        cand = list(base)
        for j, ei in enumerate(four_e):
            cand[ei] = (bits >> j) & 1
        if not verify_2lf(n, edges, cand)[0]:
            continue
        ok = True
        for v in v2s_full:
            if v == v1:
                if is_deg2_mono_color(adj_full, cand, v, a_forbid):
                    ok = False
                    break
            else:
                if not is_deg2_bichrom(adj_full, cand, v):
                    ok = False
                    break
        if ok:
            return True
    return False


def run_part18c(rng: random.Random, bench) -> dict:
    t0 = time.monotonic()
    v4_nonempty_graphs = 0
    v2_ge3_ok = 0
    universal_pivot_ok = 0
    gv4_min_deg_le2_ok = 0

    pivot_class_counts = Counter()
    nontwin_pool = []
    twinc4_pool = []

    for grp, nm, n, es in bench:
        degs = graph_degrees(n, es)
        v4s = [v for v in range(n) if degs[v] == 4]
        if not v4s:
            continue
        v4_nonempty_graphs += 1
        v2s = [v for v in range(n) if degs[v] == 2]
        assert len(v2s) >= 3, f"{nm}: |V2|={len(v2s)} < 3"
        v2_ge3_ok += 1

        adj_s = [set() for _ in range(n)]
        for x, y in es:
            adj_s[x].add(y)
            adj_s[y].add(x)
        v4_set = set(v4s)
        min_gv4_deg = min(sum(1 for y in adj_s[u] if y in v4_set) for u in v4s)
        assert min_gv4_deg <= 2
        gv4_min_deg_le2_ok += 1

        good_u = [u for u in v4s if sum(1 for y in adj_s[u] if len(adj_s[y]) == 2) >= 2]
        assert len(good_u) >= 1, f"{nm}: no u in V4 with >= 2 V2-neighbors"
        universal_pivot_ok += 1

        for u in good_u:
            v2_nbrs = sorted(y for y in adj_s[u] if len(adj_s[y]) == 2)
            for v1, v2 in itertools.combinations(v2_nbrs, 2):
                if v2 in adj_s[v1]:
                    pivot_class_counts["K3_pendant"] += 1
                    continue
                w1 = next(z for z in adj_s[v1] if z != u)
                w2 = next(z for z in adj_s[v2] if z != u)
                if w1 == w2:
                    if len(adj_s[w1]) == 4 and w1 not in adj_s[u]:
                        pivot_class_counts["TwinC4_nonadj_pw"] += 1
                        twinc4_pool.append((nm, n, es, v2s, u, v1, v2, w1))
                    else:
                        pivot_class_counts["C4_adj_or_deg2w"] += 1
                else:
                    if len(adj_s[w1]) == 4 and len(adj_s[w2]) == 4:
                        pivot_class_counts["NonTwin_both_deg4"] += 1
                        nontwin_pool.append((nm, n, es, v2s, u, v1, v2, w1, w2))
                    else:
                        pivot_class_counts["NonTwin_some_deg2_nbr"] += 1

    # Subcase B extension test on up to 40 Non-Twin Pivots & up to 40 Twin-C4s
    rng.shuffle(nontwin_pool)
    rng.shuffle(twinc4_pool)
    nt_cases = nontwin_pool[:40]
    tc_cases = twinc4_pool[:40]

    def _eval_subcase_b(cases, kind: str) -> dict:
        tested = len(cases)
        choice_stats = {
            f"{z_role}_{sz}": {"sat": 0, "direct_ext": 0}
            for z_role in ("u", "r2")
            for sz in ("a", "opp_a")
        }
        union_direct_ext = 0
        sat_all4_fail_ext = 0

        for rec in cases:
            if kind == "nontwin":
                nm, n, es, v2s, u, v1, v2, w1, w2 = rec
                n_r, e_r, vmap_r, r2_v = make_star_pivot_graph(n, es, v1, v2, w1, w2)
                u_r = vmap_r[u]
                nbrs1, nbrs2 = (u, w1), (u, w2)
            else:
                nm, n, es, v2s, u, v1, v2, w = rec
                n_r, e_r, vmap_r = delete_verts_relabel(n, es, {v1, v2})
                u_r, r2_v = vmap_r[u], vmap_r[w]
                nbrs1, nbrs2 = (u, w), (u, w)

            a_forbid = rng.randrange(2)
            degs_r = graph_degrees(n_r, e_r)
            v2s_r = [v for v in range(n_r) if degs_r[v] == 2]
            any_ext = False
            any_sat = False
            for z_role, zv in (("u", u_r), ("r2", r2_v)):
                for sz_label, sz_val in (("a", a_forbid), ("opp_a", 1 - a_forbid)):
                    ok_r, col_r, _ = solve_at_most_one_mono_v2(n_r, e_r, v2s_r, zv, sz_val)
                    st = choice_stats[f"{z_role}_{sz_label}"]
                    if ok_r:
                        any_sat = True
                        st["sat"] += 1
                        ext_ok = try_extend_direct_to_am1_v1(
                            n, es, u, v1, v2, nbrs1, nbrs2, col_r, n_r, e_r, vmap_r, v2s, a_forbid
                        )
                        if ext_ok:
                            st["direct_ext"] += 1
                            any_ext = True
            if any_ext:
                union_direct_ext += 1
            elif any_sat:
                sat_all4_fail_ext += 1

        return {
            "pivots_tested": tested,
            "per_choice_stats": choice_stats,
            "union_any_of_4_direct_ext": union_direct_ext,
            "all_sat_choices_failed_direct_ext": sat_all4_fail_ext,
        }

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "v4_nonempty_graphs": v4_nonempty_graphs,
        "v2_ge_3_all_pass": v2_ge3_ok == v4_nonempty_graphs,
        "gv4_min_deg_le_2_all_pass": gv4_min_deg_le2_ok == v4_nonempty_graphs,
        "universal_pivot_all_pass": universal_pivot_ok == v4_nonempty_graphs,
        "pivot_class_counts": dict(pivot_class_counts),
        "subcase_b_nontwin_star": _eval_subcase_b(nt_cases, "nontwin"),
        "subcase_b_twinc4_g12": _eval_subcase_b(tc_cases, "twinc4"),
        "_nontwin_pool_for_18d": nt_cases,
    }


# ---------------------------------------------------------------------------
# Part 18D: Complete 9-Profile (type(u), type(v*)) Matrix for Gap S1 (H*)
# ---------------------------------------------------------------------------


def try_extend_star_direct_sign(
    n: int,
    edges: list[tuple[int, int]],
    u: int,
    v1: int,
    v2: int,
    w1: int,
    w2: int,
    col_star: list[int],
    n_star: int,
    e_star: list[tuple[int, int]],
    vmap_star: dict[int, int],
    sigma_full: dict[int, int],
) -> bool:
    emap = {e: idx for idx, e in enumerate(edges)}
    emap_s = {e: idx for idx, e in enumerate(e_star)}
    base = [0] * len(edges)
    for idx, (x, y) in enumerate(edges):
        if x not in (v1, v2) and y not in (v1, v2):
            nx, ny = vmap_star[x], vmap_star[y]
            base[idx] = col_star[emap_s[(min(nx, ny), max(nx, ny))]]
    four_e = [
        emap[(min(u, v1), max(u, v1))],
        emap[(min(w1, v1), max(w1, v1))],
        emap[(min(u, v2), max(u, v2))],
        emap[(min(w2, v2), max(w2, v2))],
    ]
    for bits in range(16):
        cand = list(base)
        for j, ei in enumerate(four_e):
            cand[ei] = (bits >> j) & 1
        if verify_2lf(n, edges, cand)[0] and check_sign_no_mono(n, edges, cand, sigma_full):
            return True
    return False


def run_part18d(rng: random.Random, nt_cases) -> dict:
    t0 = time.monotonic()
    profiles = ["mono_0", "bi", "mono_1"]
    results = {}

    for mode_name, sv1, sv2 in (("same_sign_00", 0, 0), ("opp_sign_01", 0, 1)):
        mat = {
            f"{tu}|{tvs}": {"realizable_in_Hstar": 0, "direct_extend_to_G": 0, "witness_blocked": 0}
            for tu in profiles
            for tvs in profiles
        }
        for nm, n, es, v2s, u, v1, v2, w1, w2 in nt_cases:
            sigma_full = {v: rng.randrange(2) for v in v2s}
            sigma_full[v1] = sv1
            sigma_full[v2] = sv2
            n_star, e_star, vmap_star, vstar = make_star_pivot_graph(n, es, v1, v2, w1, w2)
            u_star = vmap_star[u]
            sigma_off = {vmap_star[v]: sv for v, sv in sigma_full.items() if v not in (v1, v2)}
            adj_s = adj_list(n_star, e_star)

            for tu in profiles:
                for tvs in profiles:
                    key = f"{tu}|{tvs}"

                    def _build(S: IncrementalTwoLF, act: int, sig_o=sigma_off, u_s=u_star, v_s=vstar, tu=tu, tvs=tvs):
                        add_sign_no_mono(S, sig_o, act)
                        add_deg2_type_clause(S, u_s, tu, act)
                        add_deg2_type_clause(S, v_s, tvs, act)

                    ok, col_s, _ = solve_with_clauses(
                        n_star,
                        e_star,
                        _build,
                        lambda col, adj_s=adj_s, u_s=u_star, v_s=vstar, tu=tu, tvs=tvs, sig_o=sigma_off: (
                            check_sign_no_mono(n_star, e_star, col, sig_o)
                            and deg2_type_label(adj_s, col, u_s) == tu
                            and deg2_type_label(adj_s, col, v_s) == tvs
                        ),
                    )
                    if not ok:
                        continue
                    mat[key]["realizable_in_Hstar"] += 1
                    ext = try_extend_star_direct_sign(
                        n, es, u, v1, v2, w1, w2, col_s, n_star, e_star, vmap_star, sigma_full
                    )
                    if ext:
                        mat[key]["direct_extend_to_G"] += 1
                    else:
                        mat[key]["witness_blocked"] += 1

        results[mode_name] = {
            "pivots_tested": len(nt_cases),
            "profile_matrix": mat,
        }

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        **results,
    }


def main():
    t0 = time.monotonic()
    rng = random.Random(SEED)

    bench, g17_controls = build_phase18_connected_benchmark(rng)
    p18a = run_part18a()
    p18b = run_part18b(rng, bench, g17_controls)
    p18c = run_part18c(rng, bench)
    nt_cases = p18c.pop("_nontwin_pool_for_18d")
    p18d = run_part18d(rng, nt_cases)

    report = {
        "seed": SEED,
        "total_runtime_sec": round(time.monotonic() - t0, 3),
        "part18a_virtual_link_state_machine": p18a,
        "part18b_connected_benchmark_stress": p18b,
        "part18c_universal_pivot_and_am1_subcase_b": p18c,
        "part18d_nontwin_9profile_matrix": p18d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    print(f"Phase 18 COMPLETE in {report['total_runtime_sec']}s -> {OUT_PATH}")
    print("Part 18A kernel widths:", p18a["single_color_kernel"]["width_counts"], "t=", p18a["single_color_kernel"]["runtime_sec"])
    print("Part 18A unrestricted W<=6:", p18a["unrestricted_w6"]["width_counts"], "dead=", p18a["unrestricted_w6"]["dead_states"], "empty_steps=", p18a["unrestricted_w6"]["empty_sig_steps_r012"])
    print("Part 18A 2-deg W<=6:", p18a["two_degenerate_w6"]["width_counts"], "dead=", p18a["two_degenerate_w6"]["dead_states"], "empty_steps=", p18a["two_degenerate_w6"]["empty_sig_steps_r012"])
    print("Part 18B graphs:", p18b["total_connected_2deg_graphs"], "AllV2Bi:", p18b["all_v2_bichrom"]["sat"], "AM1:", p18b["at_most_one_mono_v2"]["sat"], "/", p18b["at_most_one_mono_v2"]["queries"], "unsat_dual=", p18b["at_most_one_mono_v2"]["unsat_dual"])
    print("Part 18C pivot pass:", p18c["universal_pivot_all_pass"], "classes:", p18c["pivot_class_counts"])
    print("Part 18C SubcaseB nontwin union:", p18c["subcase_b_nontwin_star"]["union_any_of_4_direct_ext"], "/", p18c["subcase_b_nontwin_star"]["pivots_tested"])
    print("Part 18C SubcaseB twinc4 union:", p18c["subcase_b_twinc4_g12"]["union_any_of_4_direct_ext"], "/", p18c["subcase_b_twinc4_g12"]["pivots_tested"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
