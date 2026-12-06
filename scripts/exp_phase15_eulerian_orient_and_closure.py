import json
import os
import random
import sys
import time
from collections import defaultdict, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, "E:/oma/pylibs")

from exp_phase2_gates import graph_degrees
from exp_phase4_kempe_and_parity import M6_EDGES, P7_EDGES, add_block, gen_tight_2deg
from exp_phase6_l_cascade import get_13_benchmarks, is_bipartite, random_2deg_order
from exp_phase7_full_attack import gen_glued, gen_k23e
from exp_phase9_cycle_proof import build_phase8c_suites, deg2_nonadj_first_order
from exp_phase10_global_attack import adj_sets
from exp_phase12_sparse23_and_bridge import (
    build_valid_submatching_for_s23,
    glue_3_copies_with_x0,
    is_23_sparse_exact,
    line_graph,
    make_truncated_fragment,
)
from exp_phase13_breakthrough_probe import cross_check_plain_2lf, cross_check_unsat
from exp_phase14_general_swap_and_closure import build_nonbipartite_meshes, gen_high_girth_2deg
from sat_2lf import (
    IncrementalTwoLF,
    find_all_mono_cycles,
    is_2_degenerate,
    normalize_edges,
    verify_2lf,
)

OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase15_eulerian_orient_and_closure.json",
)

SEED = 202615066


# ---------------------------------------------------------------------------
# Orientation & Reduction Helpers (mirroring Lean OrientNoBad & MinElim)
# ---------------------------------------------------------------------------


def verify_orientation(
    n: int,
    edges: list[tuple[int, int]],
    out_adj: list[set[int]],
    in_adj: list[set[int]],
) -> tuple[list[int], list[int], list[int]]:
    degs = graph_degrees(n, edges)
    out_cnt = [len(out_adj[v]) for v in range(n)]
    in_cnt = [len(in_adj[v]) for v in range(n)]
    seen = set()
    for u, v in edges:
        fwd = v in out_adj[u] and u in in_adj[v]
        rev = u in out_adj[v] and v in in_adj[u]
        assert fwd != rev, f"Edge {(u, v)} invalid orientation fwd={fwd} rev={rev}"
        seen.add((min(u, v), max(u, v)))
    assert len(seen) == len(edges)
    for v in range(n):
        assert out_cnt[v] + in_cnt[v] == degs[v]
    return degs, out_cnt, in_cnt


def reverse_directed_path(
    path: list[int], out_adj: list[set[int]], in_adj: list[set[int]]
) -> None:
    """Reverse edges along directed path path[0] -> path[1] -> ... -> path[-1]."""
    for i in range(len(path) - 1):
        a, b = path[i], path[i + 1]
        assert b in out_adj[a] and a in in_adj[b]
        out_adj[a].remove(b)
        in_adj[b].remove(a)
        out_adj[b].add(a)
        in_adj[a].add(b)


def find_backward_reach_path(
    target: int,
    in_adj: list[set[int]],
    predicate,
) -> list[int] | None:
    """BFS backwards along incoming arcs from `target` to find u != target matching `predicate(u)`."""
    nxt = {target: None}
    q = deque([target])
    while q:
        cur = q.popleft()
        for prev in sorted(in_adj[cur]):
            if prev in nxt:
                continue
            nxt[prev] = cur
            if predicate(prev):
                path = [prev]
                x = prev
                while nxt[x] is not None:
                    x = nxt[x]
                    path.append(x)
                return path
            q.append(prev)
    return None


def construct_outdeg_le2_v4_eq2(
    n: int, edges: list[tuple[int, int]]
) -> tuple[list[set[int]], list[set[int]], dict]:
    """
    Constructive algorithm matching `OrientNoBad.exists_outdeg_le_two_v4_eq_two_fin`.
    Returns (out_adj, in_adj, stats).
    """
    ok, peel = is_2_degenerate(n, edges)
    assert ok, "Expected 2-degenerate graph"
    pos = {v: i for i, v in enumerate(peel)}
    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]
    for u, v in edges:
        if pos[u] < pos[v]:
            out_adj[u].add(v)
            in_adj[v].add(u)
        else:
            out_adj[v].add(u)
            in_adj[u].add(v)
    degs = graph_degrees(n, edges)
    assert max(degs, default=0) <= 4
    for v in range(n):
        assert len(out_adj[v]) <= 2

    reversals = 0
    total_path_len = 0
    while True:
        deficit = [v for v in range(n) if degs[v] == 4 and len(out_adj[v]) < 2]
        if not deficit:
            break
        v = deficit[0]
        path = find_backward_reach_path(v, in_adj, lambda u: degs[u] <= 3)
        assert path is not None, f"(2,3)-sparsity guarantee violated at v={v}"
        reverse_directed_path(path, out_adj, in_adj)
        reversals += 1
        total_path_len += len(path) - 1

    _, out_cnt, _ = verify_orientation(n, edges, out_adj, in_adj)
    for v in range(n):
        assert out_cnt[v] <= 2
        if degs[v] == 4:
            assert out_cnt[v] == 2
    return out_adj, in_adj, {"reversals_v4": reversals, "total_path_len_v4": total_path_len}


def upgrade_to_balanced_in2_out2(
    n: int,
    edges: list[tuple[int, int]],
    out_adj: list[set[int]],
    in_adj: list[set[int]],
) -> tuple[list[set[int]], list[set[int]], int]:
    """Eliminate all `indeg = 3` (deg=3, outdeg=0) sinks so `outdeg <= 2` AND `indeg <= 2` everywhere."""
    out_adj = [set(s) for s in out_adj]
    in_adj = [set(s) for s in in_adj]
    reversals = 0
    while True:
        sinks = [v for v in range(n) if len(in_adj[v]) > 2]
        if not sinks:
            break
        v = sinks[0]
        path = find_backward_reach_path(v, in_adj, lambda u: len(in_adj[u]) <= 1)
        assert path is not None, f"Balanced (in<=2,out<=2) path missing at v={v}"
        reverse_directed_path(path, out_adj, in_adj)
        reversals += 1
    degs, out_cnt, in_cnt = verify_orientation(n, edges, out_adj, in_adj)
    for v in range(n):
        assert out_cnt[v] <= 2 and in_cnt[v] <= 2
        if degs[v] == 4:
            assert out_cnt[v] == 2 and in_cnt[v] == 2
    return out_adj, in_adj, reversals


def pebble_outdeg_le2_v4_eq2(
    n: int, edges: list[tuple[int, int]]
) -> tuple[list[set[int]], list[set[int]]]:
    """(2,3)-pebble-game + sink reversal orientation for ANY (2,3)-sparse Delta<=4 graph (even non-2-deg)."""
    pebbles = [2] * n
    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]

    def collect(v: int, avoid: set[int]) -> bool:
        parent = {v: None}
        q = deque([v])
        found = None
        while q:
            u = q.popleft()
            if u not in avoid and pebbles[u] > 0:
                found = u
                break
            for w in sorted(out_adj[u]):
                if w not in parent:
                    parent[w] = u
                    q.append(w)
        if found is None:
            return False
        cur = found
        pebbles[found] -= 1
        while parent[cur] is not None:
            p = parent[cur]
            out_adj[p].remove(cur)
            in_adj[cur].remove(p)
            out_adj[cur].add(p)
            in_adj[p].add(cur)
            cur = p
        pebbles[v] += 1
        return True

    for u, v in edges:
        while pebbles[u] < 2:
            assert collect(u, {u, v}), "Graph is not (2,3)-sparse"
        while pebbles[v] < 2:
            assert collect(v, {u, v}), "Graph is not (2,3)-sparse"
        pebbles[u] -= 1
        out_adj[u].add(v)
        in_adj[v].add(u)

    degs = graph_degrees(n, edges)
    while True:
        deficit = [v for v in range(n) if degs[v] == 4 and len(out_adj[v]) < 2]
        if not deficit:
            break
        v = deficit[0]
        path = find_backward_reach_path(v, in_adj, lambda u: degs[u] <= 3)
        assert path is not None
        reverse_directed_path(path, out_adj, in_adj)

    out_adj, in_adj, _ = upgrade_to_balanced_in2_out2(n, edges, out_adj, in_adj)
    return out_adj, in_adj


def add_orient_nobad_clauses(
    S: IncrementalTwoLF,
    n: int,
    out_adj: list[set[int]],
    in_adj: list[set[int]],
) -> tuple[bool, list[int]]:
    """
    Encode Lean `OrientNoBad.hasTwoLF_of_orient_no_mono_dircycle_fin` compatibility
    constraints (`hout1` + `hin1`) on a fixed orientation.
    Returns (feasible_local, assumptions).
    """
    for v in range(n):
        if len(out_adj[v]) > 2 or len(in_adj[v]) > 2:
            return False, []
        if len(out_adj[v]) == 2:
            a, b = sorted(out_adj[v])
            va = S.edge_map[(min(v, a), max(v, a))] + 1
            vb = S.edge_map[(min(v, b), max(v, b))] + 1
            S.solver.add_clause([-va, -vb])
            S.solver.add_clause([va, vb])
        if len(in_adj[v]) == 2:
            a, b = sorted(in_adj[v])
            va = S.edge_map[(min(v, a), max(v, a))] + 1
            vb = S.edge_map[(min(v, b), max(v, b))] + 1
            S.solver.add_clause([-va, -vb])
            S.solver.add_clause([va, vb])
    return True, []


def verify_orient_nobad_solution(
    n: int,
    edges: list[tuple[int, int]],
    out_adj: list[set[int]],
    in_adj: list[set[int]],
    colors: list[int],
) -> None:
    ok, msg = verify_2lf(n, edges, colors)
    assert ok, f"verify_2lf failed on oriented coloring: {msg}"
    eidx = {e: i for i, e in enumerate(edges)}
    for v in range(n):
        out_c = [0, 0]
        in_c = [0, 0]
        for w in out_adj[v]:
            c = colors[eidx[(min(v, w), max(v, w))]]
            out_c[c] += 1
        for w in in_adj[v]:
            c = colors[eidx[(min(v, w), max(v, w))]]
            in_c[c] += 1
        assert out_c[0] <= 1 and out_c[1] <= 1, f"hout1 violated at {v}: {out_c}"
        assert in_c[0] <= 1 and in_c[1] <= 1, f"hin1 violated at {v}: {in_c}"


def solve_fixed_orient_nobad(
    n: int,
    edges: list[tuple[int, int]],
    out_adj: list[set[int]],
    in_adj: list[set[int]],
    cross_check_on_unsat: bool = True,
) -> tuple[bool, list[int] | None]:
    edges = normalize_edges(edges)

    def _add(S):
        ok_loc, assump = add_orient_nobad_clauses(S, n, out_adj, in_adj)
        if not ok_loc:
            S.solver.add_clause([])
        return assump

    if cross_check_on_unsat:
        sat, col = cross_check_unsat(n, edges, _add)
        if sat:
            verify_orient_nobad_solution(n, edges, out_adj, in_adj, col)
        return sat, col
    with IncrementalTwoLF(n, edges, "cadical195") as S:
        assump = _add(S)
        sat, col = S.solve(assumptions=assump)
        if sat:
            verify_orient_nobad_solution(n, edges, out_adj, in_adj, col)
        return sat, col


def solve_fixed_orient_nobad_bounded(
    n: int,
    edges: list[tuple[int, int]],
    out_adj: list[set[int]],
    in_adj: list[set[int]],
    timeout_s: float = 1.5,
    max_iters: int = 80,
) -> tuple[str, list[int] | None]:
    edges = normalize_edges(edges)
    with IncrementalTwoLF(n, edges, "cadical195") as S:
        ok_loc, assump = add_orient_nobad_clauses(S, n, out_adj, in_adj)
        if not ok_loc:
            return "unsat", None
        t0 = time.monotonic()
        for _ in range(max_iters):
            if time.monotonic() - t0 > timeout_s:
                return "timeout", None
            sat = S.solver.solve(assumptions=assump)
            if not sat:
                # Re-verify UNSAT with Glucose42 only if finished cleanly quickly
                with IncrementalTwoLF(n, edges, "glucose42") as Sg:
                    ok2, a2 = add_orient_nobad_clauses(Sg, n, out_adj, in_adj)
                    assert ok2
                    sat2, _ = Sg.solve(assumptions=a2)
                    assert sat2 is False
                return "unsat_dual", None
            model = S.solver.get_model()
            val_map = {abs(lit): (lit > 0) for lit in model}
            colors = [0 if val_map.get(i + 1, True) else 1 for i in range(S.m)]
            cycles = find_all_mono_cycles(n, S.edges, colors)
            if cycles:
                for c, cyc in cycles:
                    if c == 0:
                        S.solver.add_clause([-(eidx + 1) for eidx in cyc])
                    else:
                        S.solver.add_clause([+(eidx + 1) for eidx in cyc])
                continue
            verify_orient_nobad_solution(n, edges, out_adj, in_adj, colors)
            return "sat", colors
        return "timeout", None


def search_cycle_flipped_orient(
    n: int,
    edges: list[tuple[int, int]],
    out_adj: list[set[int]],
    in_adj: list[set[int]],
    rng: random.Random,
    max_trials: int = 24,
) -> tuple[bool, int]:
    """Try flipping directed cycles (preserving outdeg/indeg!) to see if fixed-orient SAT recovers."""
    cur_out = [set(s) for s in out_adj]
    cur_in = [set(s) for s in in_adj]
    for trial in range(1, max_trials + 1):
        # Find a random simple directed cycle by randomized DFS
        starts = [v for v in range(n) if cur_out[v]]
        if not starts:
            break
        rng.shuffle(starts)
        cyc = None
        for s in starts[: min(12, len(starts))]:
            vis = {s: 0}
            path = [s]
            cur = s
            for _step in range(n + 2):
                nbrs = list(cur_out[cur])
                if not nbrs:
                    break
                nxt = rng.choice(nbrs)
                if nxt in vis:
                    cyc = path[vis[nxt] :] + [nxt]
                    break
                vis[nxt] = len(path)
                path.append(nxt)
                cur = nxt
            if cyc is not None and len(cyc) >= 4:
                break
        if cyc is None:
            continue
        reverse_directed_path(cyc, cur_out, cur_in)
        sat, _col = solve_fixed_orient_nobad(n, edges, cur_out, cur_in, cross_check_on_unsat=False)
        if sat:
            return True, trial
    return False, max_trials


def solve_joint_orient_nobad_small(
    n: int,
    edges: list[tuple[int, int]],
    require_in2_out2: bool = True,
) -> tuple[bool, tuple[list[int], list[int]] | None]:
    """
    Joint SAT encoding over BOTH orientation `dir` and 2-coloring `c` such that
    `outdeg <= 2, indeg <= 2` (and `=deg/2` for deg=4), `hout1`, `hin1`, and no mono dir cycles.
    """
    from pysat.card import CardEnc

    edges = normalize_edges(edges)
    m = len(edges)
    adj = adj_sets(n, edges)
    eidx = {e: i for i, e in enumerate(edges)}
    degs = graph_degrees(n, edges)
    assert max(degs, default=0) <= 4

    with IncrementalTwoLF(n, edges, "cadical195") as S:
        # Color vars are 1..m (True => Red=0, False => Blue=1).
        # Dir vars o_i: m+1 .. 2m (True => u -> v for edge i=(u,v) with u<v).
        dir_vars = [S._new_var() for _ in range(m)]
        for v in range(n):
            nbrs = sorted(adj[v])
            if not nbrs:
                continue
            out_r = []
            out_b = []
            in_r = []
            in_b = []
            for w in nbrs:
                i = eidx[(min(v, w), max(v, w))]
                col_v = i + 1
                dir_v = dir_vars[i]
                out_lit = dir_v if v < w else -dir_v
                # Helper vars: ov_r <=> (out_lit & col_v), etc.
                ovr = S._new_var()
                ovb = S._new_var()
                inr = S._new_var()
                inb = S._new_var()
                # ovr <=> (out_lit & col_v)
                S.solver.add_clause([-ovr, out_lit])
                S.solver.add_clause([-ovr, col_v])
                S.solver.add_clause([ovr, -out_lit, -col_v])
                # ovb <=> (out_lit & -col_v)
                S.solver.add_clause([-ovb, out_lit])
                S.solver.add_clause([-ovb, -col_v])
                S.solver.add_clause([ovb, -out_lit, col_v])
                # inr <=> (-out_lit & col_v)
                S.solver.add_clause([-inr, -out_lit])
                S.solver.add_clause([-inr, col_v])
                S.solver.add_clause([inr, out_lit, -col_v])
                # inb <=> (-out_lit & -col_v)
                S.solver.add_clause([-inb, -out_lit])
                S.solver.add_clause([-inb, -col_v])
                S.solver.add_clause([inb, out_lit, col_v])
                out_r.append(ovr)
                out_b.append(ovb)
                in_r.append(inr)
                in_b.append(inb)

            for group in (out_r, out_b, in_r, in_b):
                if len(group) >= 2:
                    cnf = CardEnc.atmost(lits=group, bound=1, top_id=S.next_var - 1)
                    for cl in cnf.clauses:
                        for lit in cl:
                            if abs(lit) >= S.next_var:
                                S.next_var = abs(lit) + 1
                        S.solver.add_clause(cl)
            if require_in2_out2:
                out_all = [dir_vars[eidx[(min(v, w), max(v, w))]] if v < w else -dir_vars[eidx[(min(v, w), max(v, w))]] for w in nbrs]
                in_all = [-lit for lit in out_all]
                if len(out_all) >= 3:
                    for group in (out_all, in_all):
                        cnf = CardEnc.atmost(lits=group, bound=2, top_id=S.next_var - 1)
                        for cl in cnf.clauses:
                            for lit in cl:
                                if abs(lit) >= S.next_var:
                                    S.next_var = abs(lit) + 1
                            S.solver.add_clause(cl)

        while True:
            sat = S.solver.solve()
            if not sat:
                return False, None
            model = S.solver.get_model()
            val = {abs(lit): (lit > 0) for lit in model}
            colors = [0 if val[i + 1] else 1 for i in range(m)]
            dirs = [1 if val[dir_vars[i]] else -1 for i in range(m)]
            cycles = find_all_mono_cycles(n, edges, colors)
            if cycles:
                for c, cyc in cycles:
                    if c == 0:
                        S.solver.add_clause([-(ei + 1) for ei in cyc])
                    else:
                        S.solver.add_clause([+(ei + 1) for ei in cyc])
                continue
            out_adj = [set() for _ in range(n)]
            in_adj = [set() for _ in range(n)]
            for i, (u, v) in enumerate(edges):
                if dirs[i] == 1:
                    out_adj[u].add(v)
                    in_adj[v].add(u)
                else:
                    out_adj[v].add(u)
                    in_adj[u].add(v)
            verify_orientation(n, edges, out_adj, in_adj)
            verify_orient_nobad_solution(n, edges, out_adj, in_adj, colors)
            return True, (dirs, colors)


def lift_to_evenDeg24(n: int, edges: list[tuple[int, int]]) -> tuple[int, list[tuple[int, int]]]:
    """
    Constructive mirror of `MinimalCounterexampleElim.exists_evenDeg24_supergraph_fin`:
    repeatedly join a `deg=1` vertex with a `deg<=3` vertex via a new `deg=2` apex,
    then join pairs of `deg=3` vertices via new `deg=2` apices, yielding a 2-degenerate
    `{2, 4}`-regular supergraph `G'` such that `HasTwoLF G' -> HasTwoLF G`.
    """
    edges = list(normalize_edges(edges))
    cur_n = n
    degs = graph_degrees(cur_n, edges)
    # Isolated vertices (none expected, handle safely if present)
    while any(d == 0 for d in degs):
        u = next(i for i, d in enumerate(degs) if d == 0)
        v = next((i for i, d in enumerate(degs) if i != u and d <= 2), None)
        assert v is not None
        apex = cur_n
        cur_n += 1
        edges.extend([(u, apex), (v, apex)])
        degs[u] += 1
        degs[v] += 1
        degs.append(2)

    while True:
        ones = [i for i, d in enumerate(degs) if d == 1]
        if ones:
            u = ones[0]
            cands = [i for i, d in enumerate(degs) if i != u and d <= 3]
            assert cands, "No valid partner for deg=1 vertex"
            # Prefer another deg=1 or deg=3 to preserve parities efficiently
            cands.sort(key=lambda x: (0 if degs[x] == 1 else (1 if degs[x] == 3 else 2), x))
            v = cands[0]
            apex = cur_n
            cur_n += 1
            edges.extend([(u, apex), (v, apex)])
            degs[u] += 1
            degs[v] += 1
            degs.append(2)
            continue
        threes = [i for i, d in enumerate(degs) if d == 3]
        if threes:
            assert len(threes) >= 2
            u, v = threes[0], threes[1]
            apex = cur_n
            cur_n += 1
            edges.extend([(u, apex), (v, apex)])
            degs[u] += 1
            degs[v] += 1
            degs.append(2)
            continue
        break

    edges = normalize_edges(edges)
    final_degs = graph_degrees(cur_n, edges)
    assert all(d in (2, 4) for d in final_degs), f"Non-24 degree: {set(final_degs)}"
    assert is_2_degenerate(cur_n, edges)[0], "evenDeg24 lifting broke 2-degeneracy"
    return cur_n, edges


def build_eulerian_orientation(
    n: int, edges: list[tuple[int, int]], rng: random.Random
) -> tuple[list[set[int]], list[set[int]]]:
    """Hierholzer Eulerian orientation on a `{2, 4}`-regular graph."""
    degs = graph_degrees(n, edges)
    assert all(d in (2, 4) for d in degs)
    adj = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    for v in range(n):
        rng.shuffle(adj[v])
    used = [False] * len(edges)
    ptr = [0] * n
    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]

    for s in range(n):
        while ptr[s] < len(adj[s]) and used[adj[s][ptr[s]][1]]:
            ptr[s] += 1
        if ptr[s] >= len(adj[s]):
            continue
        stack = [s]
        circuit = []
        while stack:
            u = stack[-1]
            while ptr[u] < len(adj[u]) and used[adj[u][ptr[u]][1]]:
                ptr[u] += 1
            if ptr[u] < len(adj[u]):
                v, ei = adj[u][ptr[u]]
                ptr[u] += 1
                used[ei] = True
                stack.append(v)
            else:
                circuit.append(stack.pop())
        circuit.reverse()
        for i in range(len(circuit) - 1):
            a, b = circuit[i], circuit[i + 1]
            out_adj[a].add(b)
            in_adj[b].add(a)

    _, out_cnt, in_cnt = verify_orientation(n, edges, out_adj, in_adj)
    for v in range(n):
        assert out_cnt[v] == degs[v] // 2 and in_cnt[v] == degs[v] // 2
    return out_adj, in_adj


def orient_2lf_to_eulerian_no_mono_dircycle(
    n: int, edges: list[tuple[int, int]], colors: list[int]
) -> tuple[list[set[int]], list[set[int]]]:
    """
    Constructive proof of the `{2,4}`-graph bijection:
    Given ANY valid 2-LF coloring `c` of a `{2,4}`-regular graph `G`,
    orient every Red path & Blue path consistently via alternating cycles of
    `(deg=2, 1R1B)` path endpoints, yielding an Eulerian orientation `dir`
    satisfying `hout1`, `hin1`, and `HasNoMonoDirCycle`.
    """
    degs = graph_degrees(n, edges)
    assert all(d in (2, 4) for d in degs)
    cadj = [[[] for _ in range(n)], [[] for _ in range(n)]]
    for u, v in edges:
        pass
    for idx, (u, v) in enumerate(edges):
        c = colors[idx]
        cadj[c][u].append(v)
        cadj[c][v].append(u)

    # Every color component is a path whose endpoints are EXACTLY vertices with color-deg = 1.
    # For {2,4}-regular G, deg_0(v)=1 iff deg_1(v)=1 (so v in V_2 with (1R,1B)).
    paths = []  # list of (color, vertex_list)
    visited_edges = set()
    for c in (0, 1):
        # Paths starting at deg_c == 1 vertices
        for u in range(n):
            if len(cadj[c][u]) != 1:
                continue
            v0 = u
            w = cadj[c][v0][0]
            ekey = (c, min(v0, w), max(v0, w))
            if ekey in visited_edges:
                continue
            plist = [v0, w]
            visited_edges.add(ekey)
            prev, cur = v0, w
            while len(cadj[c][cur]) == 2:
                a, b = cadj[c][cur]
                nxt = b if a == prev else a
                visited_edges.add((c, min(cur, nxt), max(cur, nxt)))
                plist.append(nxt)
                prev, cur = cur, nxt
            assert len(cadj[c][cur]) == 1 and cur != v0
            paths.append((c, plist))

    assert len(visited_edges) == len(edges), "2-LF cannot have monochromatic cycles"

    # Build endpoint multigraph: each path i connects (plist[0], plist[-1]) with parity id i
    ep_adj = defaultdict(list)
    for pid, (_c, plist) in enumerate(paths):
        a, b = plist[0], plist[-1]
        ep_adj[a].append((b, pid))
        ep_adj[b].append((a, pid))

    for v, inc in ep_adj.items():
        assert len(inc) == 2 and degs[v] == 2, f"Expected deg=2 (1R,1B) endpoint at {v}"

    used_pid = [False] * len(paths)
    out_adj = [set() for _ in range(n)]
    in_adj = [set() for _ in range(n)]

    def emit_oriented_path(plist: list[int], forward: bool) -> None:
        seq = plist if forward else plist[::-1]
        for i in range(len(seq) - 1):
            a, b = seq[i], seq[i + 1]
            out_adj[a].add(b)
            in_adj[b].add(a)

    for s in list(ep_adj.keys()):
        for nxt0, pid0 in ep_adj[s]:
            if used_pid[pid0]:
                continue
            # Follow 2-regular cycle starting with pid0 oriented s -> nxt0
            cur = s
            cur_pid = pid0
            while not used_pid[cur_pid]:
                used_pid[cur_pid] = True
                _c, plist = paths[cur_pid]
                if plist[0] == cur:
                    emit_oriented_path(plist, forward=True)
                    nxt = plist[-1]
                else:
                    assert plist[-1] == cur
                    emit_oriented_path(plist, forward=False)
                    nxt = plist[0]
                cur = nxt
                next_pair = [item for item in ep_adj[cur] if not used_pid[item[1]]]
                if not next_pair:
                    break
                cur_pid = next_pair[0][1]

    _, out_cnt, in_cnt = verify_orientation(n, edges, out_adj, in_adj)
    for v in range(n):
        assert out_cnt[v] == degs[v] // 2 and in_cnt[v] == degs[v] // 2
    verify_orient_nobad_solution(n, edges, out_adj, in_adj, colors)
    return out_adj, in_adj


def gen_native_even24_graph(target_min_n: int, rng: random.Random) -> tuple[int, list[tuple[int, int]]]:
    """Generate a rich non-trivial `{2,4}`-regular 2-degenerate graph (including triangles, K_{2,3}, C_4)."""
    # Start from C4 + subdivisions or K4^- / double-bubble and grow with {2,4}-preserving gadgets
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    cur_n = 4
    degs = [2, 2, 2, 2]
    while cur_n < target_min_n:
        c2 = [i for i, d in enumerate(degs) if d == 2]
        if len(c2) >= 2 and rng.random() < 0.65:
            u, v = rng.sample(c2, 2)
            # Attach two degree-2 vertices sharing (u,v): bumps u,v from deg 2 -> 4 (twin-C4 or diamond if subdivided)
            a, b = cur_n, cur_n + 1
            cur_n += 2
            edges.extend([(u, a), (v, a), (u, b), (v, b)])
            degs[u] += 2
            degs[v] += 2
            degs.extend([2, 2])
        else:
            # Subdivide a random edge? Doesn't change degs of endpoints; attach a 2-path from a deg=2 vertex to another
            u, v = rng.sample(range(cur_n), 2)
            # Ensure degs stay <= 4: pick u, v in c2 or grow C5 on two c2 vertices via intermediate vertices
            if len(c2) >= 2:
                u, v = rng.sample(c2, 2)
                w1, w2, w3 = cur_n, cur_n + 1, cur_n + 2
                cur_n += 3
                edges.extend([(u, w1), (w1, w2), (v, w2), (u, w3), (v, w3)])
                # w1:2, w2:2, w3:2; u:4, v:4
                degs[u] += 2
                degs[v] += 2
                degs.extend([2, 2, 2])
            else:
                break
    edges = normalize_edges(edges)
    # Pair any stray odd vertices via lift_to_evenDeg24 just in case
    cur_n, edges = lift_to_evenDeg24(cur_n, edges)
    return cur_n, edges


# ---------------------------------------------------------------------------
# Part 15A
# ---------------------------------------------------------------------------


def run_part15a(suites: list[tuple[str, list[tuple[str, int, list[tuple[int, int]]]]]], rng: random.Random) -> dict:
    summary_by_suite = {}
    all_outdeg_ok = True
    all_bal_ok = True
    joint_checked = 0
    joint_sat = 0
    total_graphs = 0
    total_bal_fixed_sat = 0
    total_bal_fixed_unsat = 0
    total_flip_recovered = 0
    sample_fixed_unsat = None

    for sname, cases in suites:
        cnt = len(cases)
        outdeg_ok = 0
        bal_ok = 0
        max_rev_v4 = 0
        max_rev_bal = 0
        fixed_sat = 0
        fixed_unsat = 0
        flip_recovered = 0
        for cname, gn, ges in cases:
            total_graphs += 1
            out1, in1, st1 = construct_outdeg_le2_v4_eq2(gn, ges)
            outdeg_ok += 1
            max_rev_v4 = max(max_rev_v4, st1["reversals_v4"])

            out2, in2, rbal = upgrade_to_balanced_in2_out2(gn, ges, out1, in1)
            bal_ok += 1
            max_rev_bal = max(max_rev_bal, rbal)

            sat, _col = solve_fixed_orient_nobad(gn, ges, out2, in2, cross_check_on_unsat=True)
            if sat:
                fixed_sat += 1
                total_bal_fixed_sat += 1
            else:
                fixed_unsat += 1
                total_bal_fixed_unsat += 1
                rec, trial = search_cycle_flipped_orient(gn, ges, out2, in2, rng, max_trials=24)
                if rec:
                    flip_recovered += 1
                    total_flip_recovered += 1
                if gn <= 36 and joint_checked < 40:
                    joint_checked += 1
                    jsat, _ = solve_joint_orient_nobad_small(gn, ges, require_in2_out2=True)
                    assert jsat is True, f"Joint balanced (dir,c) failed on {sname}:{cname}!"
                    joint_sat += 1
                if sample_fixed_unsat is None:
                    sample_fixed_unsat = {"suite": sname, "case": cname, "n": gn, "m": len(ges), "flip_recovered": rec, "flip_trials": trial}

        all_outdeg_ok = all_outdeg_ok and (outdeg_ok == cnt)
        all_bal_ok = all_bal_ok and (bal_ok == cnt)
        summary_by_suite[sname] = {
            "count": cnt,
            "outdeg_le2_v4_eq2_ok": outdeg_ok,
            "balanced_in2_out2_ok": bal_ok,
            "max_reversals_v4": max_rev_v4,
            "max_reversals_bal": max_rev_bal,
            "fixed_bal_nobad_sat": fixed_sat,
            "fixed_bal_nobad_unsat_dual_verified": fixed_unsat,
            "cycle_flip_recovered": flip_recovered,
        }

    # Explicit joint SAT verification across all 13 benchmarks + all 16 zero_nobad + all 8 meshes
    for sname, cases in suites[:3]:
        for cname, gn, ges in cases:
            if gn <= 36:
                joint_checked += 1
                jsat, _ = solve_joint_orient_nobad_small(gn, ges, require_in2_out2=True)
                assert jsat is True, f"Joint balanced (dir,c) failed on {sname}:{cname}"
                joint_sat += 1

    return {
        "total_graphs_tested": total_graphs,
        "all_outdeg_le2_v4_eq2_ok": all_outdeg_ok,
        "all_balanced_in2_out2_ok": all_bal_ok,
        "fixed_balanced_orient_nobad": {
            "sat_verified": total_bal_fixed_sat,
            "unsat_dual_verified": total_bal_fixed_unsat,
            "cycle_flip_recovered": total_flip_recovered,
            "first_fixed_unsat_sample": sample_fixed_unsat,
        },
        "joint_balanced_orient_c_small": {
            "checked": joint_checked,
            "sat_verified": joint_sat,
            "unsat": joint_checked - joint_sat,
        },
        "suites": summary_by_suite,
    }


# ---------------------------------------------------------------------------
# Part 15B
# ---------------------------------------------------------------------------


def run_part15b(base_cases: list[tuple[str, int, list[tuple[int, int]]]], rng: random.Random) -> dict:
    # Combine lifted {2,4} graphs (from benchmarks_13, zero_nobad_16, meshes_8) + native {2,4} graphs
    native_cases = []
    for i in range(100):
        tn = rng.randint(12, 32)
        gn, ges = gen_native_even24_graph(tn, rng)
        native_cases.append((f"even24_native_{i}", gn, ges))

    lifted_pool = []
    for nm, gn, ges in base_cases:
        ln, les = lift_to_evenDeg24(gn, ges)
        lifted_pool.append((f"{nm}_even24", nm, gn, ges, ln, les))

    # 1. Verify lifting preserves 2-degeneracy, even{2,4} degree, plain_2lf + projection
    lift_verified = 0
    for lnm, _nm, gn, ges, ln, les in lifted_pool:
        sat_l, col_l = cross_check_plain_2lf(ln, les)
        assert sat_l is True, f"Lifted evenDeg24 UNSAT: {lnm}"
        # Project coloring onto base edges
        emap_l = {e: i for i, e in enumerate(les)}
        proj_col = [col_l[emap_l[(min(u, v), max(u, v))]] for u, v in ges]
        ok_p, msg_p = verify_2lf(gn, ges, proj_col)
        assert ok_p, f"Projected base 2LF invalid for {lnm}: {msg_p}"
        lift_verified += 1

    # 2. Eulerian orientation vs OrientNoBad bijection on all (lifted + native)
    all_even24 = [(lnm, ln, les) for lnm, _nm, _gn, _ges, ln, les in lifted_pool] + native_cases
    bijection_verified = 0
    hierholzer_fixed_sat = 0
    hierholzer_fixed_unsat = 0
    hierholzer_flip_recovered = 0
    max_n = 0
    for enm, en, ees in all_even24:
        max_n = max(max_n, en)
        sat_p, col_p = cross_check_plain_2lf(en, ees)
        assert sat_p is True, f"even24 graph UNSAT: {enm}"
        # Constructive 2-LF -> Eulerian OrientNoBad bijection
        orient_2lf_to_eulerian_no_mono_dircycle(en, ees, col_p)
        bijection_verified += 1

        # Fixed Hierholzer Eulerian orientation test
        out_e, in_e = build_eulerian_orientation(en, ees, rng)
        fsat, _ = solve_fixed_orient_nobad(en, ees, out_e, in_e, cross_check_on_unsat=True)
        if fsat:
            hierholzer_fixed_sat += 1
        else:
            hierholzer_fixed_unsat += 1
            rec, _ = search_cycle_flipped_orient(en, ees, out_e, in_e, rng, max_trials=24)
            if rec:
                hierholzer_flip_recovered += 1

    return {
        "lifted_2deg_to_even24_count": len(lifted_pool),
        "lifted_plain_2lf_and_projection_verified": lift_verified,
        "native_even24_count": len(native_cases),
        "total_even24_graphs": len(all_even24),
        "max_even24_n": max_n,
        "bijection_2lf_to_eulerian_nobad_verified": bijection_verified,
        "hierholzer_fixed_eulerian_nobad": {
            "sat_verified": hierholzer_fixed_sat,
            "unsat_dual_verified": hierholzer_fixed_unsat,
            "cycle_flip_recovered": hierholzer_flip_recovered,
        },
    }


# ---------------------------------------------------------------------------
# Part 15C
# ---------------------------------------------------------------------------


def find_twinc4_tuples(n: int, edges: list[tuple[int, int]]) -> list[tuple[int, int, int, int]]:
    """Return list of (v1, v2, p, w) where v1 < v2 have deg=2 and identical nbrs {p, w}."""
    adj = adj_sets(n, edges)
    by_pair = defaultdict(list)
    for v in range(n):
        if len(adj[v]) == 2:
            a, b = sorted(adj[v])
            by_pair[(a, b)].append(v)
    out = []
    for (p, w), vs in sorted(by_pair.items()):
        for i in range(len(vs)):
            for j in range(i + 1, len(vs)):
                out.append((vs[i], vs[j], p, w))
    return out


def induced_subgraph(n: int, edges: list[tuple[int, int]], keep: set[int]):
    old_list = sorted(keep)
    idx_map = {old: i for i, old in enumerate(old_list)}
    new_edges = [(idx_map[u], idx_map[v]) for u, v in edges if u in keep and v in keep]
    return len(old_list), normalize_edges(new_edges), idx_map


def run_part15c(pool_cases: list[tuple[str, int, list[tuple[int, int]]]], rng: random.Random) -> dict:
    # Build 60 Twin-C4 + Triangle test cases (p~w or triangle at p), and 60 Twin-C4 + CommonOuterNeighbor x cases
    tri_cases = []
    common_x_cases = []

    for i in range(60):
        # Clean direct 2-degenerate construction with guaranteed deg <= 4 and exact Twin-C4 + triangle:
        edges_t = [(0, 1), (1, 2), (0, 2)]  # triangle at p=0
        degs_t = [2, 2, 2]
        # Attach outer K_{1} / random 2-deg growth keeping deg(0) == 2 until adding Twin-C4 at (p=0, w=3)
        cur = 3
        for _ in range(rng.randint(5, 9)):
            low = [u for u in range(1, cur) if degs_t[u] <= 3]
            pick = rng.sample(low, 2) if len(low) >= 2 and rng.random() > 0.2 else [low[0]]
            for u in pick:
                edges_t.append((u, cur))
                degs_t[u] += 1
            degs_t.append(len(pick))
            cur += 1
        # Pick w in 3..cur-1 (non-adj to 0, deg <= 2) or add fresh w linked to 2 outer nodes
        w = cur
        low2 = [u for u in range(1, cur) if degs_t[u] <= 3]
        u_a, u_b = rng.sample(low2, 2)
        edges_t.extend([(u_a, w), (u_b, w)])
        degs_t[u_a] += 1
        degs_t[u_b] += 1
        degs_t.append(2)
        cur += 1
        # Attach Twin-C4 (v1, v2) between (p=0, w)
        v1, v2 = cur, cur + 1
        edges_t.extend([(0, v1), (w, v1), (0, v2), (w, v2)])
        degs_t[0] += 2
        degs_t[w] += 2
        degs_t.extend([2, 2])
        cur += 2
        edges_t = normalize_edges(edges_t)
        assert is_2_degenerate(cur, edges_t)[0] and max(graph_degrees(cur, edges_t)) <= 4
        tri_cases.append((f"twinc4_tri_{i}", cur, edges_t, (v1, v2, 0, w)))

    for i in range(60):
        # Clean 2-degenerate graph with Twin-C4 (v1, v2; p, w) AND common outer neighbor x (p~x, w~x, deg(x)=4)
        # Base H on 0..k-1 with x=0 (deg_H=2, nbrs {x1=1, y1=2}), then attach p,w,v1,v2!
        # Start with C_5 + 2-deg growth so x=0 has deg 2 (nbrs 1,2) in H
        edges_h = [(0, 1), (0, 2), (1, 3), (2, 4), (3, 4)]
        degs_h = [2, 2, 2, 2, 2]
        cur = 5
        for _ in range(rng.randint(5, 9)):
            low = [u for u in range(1, cur) if degs_h[u] <= 3]
            pick = rng.sample(low, 2) if len(low) >= 2 and rng.random() > 0.25 else [low[0]]
            for u in pick:
                edges_h.append((u, cur))
                degs_h[u] += 1
            degs_h.append(len(pick))
            cur += 1
        # Choose two low-deg neighbors (other_p, other_w) in H \ {0} for p and w
        other_cands = [u for u in range(1, cur) if degs_h[u] <= 3]
        op, ow = rng.sample(other_cands, 2)
        p, w, v1, v2 = cur, cur + 1, cur + 2, cur + 3
        edges_g = list(edges_h) + [
            (p, 0),
            (p, op),
            (w, 0),
            (w, ow),
            (p, v1),
            (w, v1),
            (p, v2),
            (w, v2),
        ]
        cur += 4
        edges_g = normalize_edges(edges_g)
        assert is_2_degenerate(cur, edges_g)[0] and max(graph_degrees(cur, edges_g)) <= 4
        common_x_cases.append((f"twinc4_commonx_{i}", cur, edges_g, (v1, v2, p, w, 0, 1, 2)))

    # 1. Verify plain_2lf + reduced-subgraph checks on tri_cases
    tri_sat = 0
    tri_red_sat = 0
    for cnm, gn, ges, (v1, v2, _p, _w) in tri_cases:
        sat_g, _ = cross_check_plain_2lf(gn, ges)
        assert sat_g is True, f"tri case UNSAT: {cnm}"
        tri_sat += 1
        hn, hes, _ = induced_subgraph(gn, ges, set(range(gn)) - {v1, v2})
        sat_h, _ = cross_check_plain_2lf(hn, hes)
        assert sat_h is True
        tri_red_sat += 1

    # 2. Verify common-outer-neighbor forced mono-I1 extension property
    common_g_sat = 0
    common_h_avoids_mono_i1_sat = 0
    for cnm, gn, ges, (v1, v2, p, w, x, x1, y1) in common_x_cases:
        sat_g, _ = cross_check_plain_2lf(gn, ges)
        assert sat_g is True, f"commonx case UNSAT: {cnm}"
        common_g_sat += 1
        keep_h = set(range(gn)) - {v1, v2, p, w}
        hn, hes, hmap = induced_subgraph(gn, ges, keep_h)
        # Verify H has a 2-LF NOT forcing (x1-x-y1 monochromatic): i.e. (x, x1) and (x, y1) DIFFERENT colors!
        def _nonmono_i1(S, mx=hmap[x], mx1=hmap[x1], my1=hmap[y1]):
            ex1 = S.edge_map[(min(mx, mx1), max(mx, mx1))] + 1
            ey1 = S.edge_map[(min(mx, my1), max(mx, my1))] + 1
            S.solver.add_clause([ex1, ey1])
            S.solver.add_clause([-ex1, -ey1])
            return []

        sat_nm, _ = cross_check_unsat(hn, hes, _nonmono_i1)
        assert sat_nm is True, f"Unexpectedly forced mono-I1 on H for {cnm}!"
        common_h_avoids_mono_i1_sat += 1

    # 3. Scan natural twin-C4 occurrences in pool_cases
    pool_twinc4_graphs = 0
    pool_twinc4_tuples = 0
    pool_twinc4_in_tri = 0
    pool_twinc4_common_outer = 0
    for _nm, gn, ges in pool_cases:
        tcs = find_twinc4_tuples(gn, ges)
        if not tcs:
            continue
        pool_twinc4_graphs += 1
        adj = adj_sets(gn, ges)
        for v1, v2, p, w in tcs:
            pool_twinc4_tuples += 1
            p_tri = any((a in adj[b]) for a in adj[p] for b in adj[p] if a < b)
            w_tri = any((a in adj[b]) for a in adj[w] for b in adj[w] if a < b)
            if p_tri or w_tri:
                pool_twinc4_in_tri += 1
            common_outer = (adj[p] & adj[w]) - {v1, v2}
            if common_outer:
                pool_twinc4_common_outer += 1

    return {
        "twinc4_triangle_cases": {
            "total": len(tri_cases),
            "full_G_2lf_verified": tri_sat,
            "reduced_G_minus_v1v2_verified": tri_red_sat,
        },
        "twinc4_common_outer_nbr_cases": {
            "total": len(common_x_cases),
            "full_G_2lf_verified": common_g_sat,
            "H_non_mono_I1_solvable_verified": common_h_avoids_mono_i1_sat,
        },
        "natural_pool_twinc4_scan": {
            "pool_graphs_scanned": len(pool_cases),
            "graphs_with_twinc4": pool_twinc4_graphs,
            "total_twinc4_tuples": pool_twinc4_tuples,
            "tuples_touching_triangle": pool_twinc4_in_tri,
            "tuples_with_common_outer_nbr": pool_twinc4_common_outer,
        },
    }


# ---------------------------------------------------------------------------
# Part 15D
# ---------------------------------------------------------------------------


def run_part15d(bench_by_name: dict, rng: random.Random) -> dict:
    # 1. H123 + H123_family_8: (2,3)-sparse NON-2-degenerate Delta <= 4 graphs (n=123, m=243)
    fn27, fes27, ports27 = make_truncated_fragment(set(range(9)))
    n82, e82 = glue_3_copies_with_x0(fn27, fes27, ports27)
    n123, e_q123 = line_graph(n82, e82)
    h123_family = []
    for k in range(8):
        eh, _match = build_valid_submatching_for_s23(n123, e_q123, 3, rng)
        assert eh is not None
        assert is_2_degenerate(n123, eh)[0] is False
        assert is_23_sparse_exact(n123, eh) is True
        h123_family.append((f"H123_{k}", n123, eh))

    h123_nobad_orient_ok = 0
    h123_fixed_orient_status = defaultdict(int)
    for _nm, hn, hes in h123_family:
        out_h, in_h = pebble_outdeg_le2_v4_eq2(hn, hes)
        h123_nobad_orient_ok += 1
        st_str, _ = solve_fixed_orient_nobad_bounded(hn, hes, out_h, in_h, timeout_s=1.2, max_iters=60)
        h123_fixed_orient_status[st_str] += 1

    # 2. Large 2-degenerate closure suite (40 graphs, n in [50, 120]):
    #    10 high-girth >= 6, 10 tight/twinc4-rich, 10 native even{2,4}, 10 glued multi-block meshes
    large_cases = []
    for i in range(10):
        tn = rng.randint(52, 85)
        gn, ges = gen_high_girth_2deg(tn, 6, rng)
        large_cases.append((f"large_girth6_{i}", gn, ges))
    for i in range(10):
        tn = rng.randint(55, 100)
        gn, ges = gen_tight_2deg(tn, rng)
        large_cases.append((f"large_tight_{i}", gn, ges))
    for i in range(10):
        tn = rng.randint(54, 105)
        gn, ges = gen_native_even24_graph(tn, rng)
        large_cases.append((f"large_even24_{i}", gn, ges))
    for i in range(10):
        # Glue 4 benchmark blocks via degree-2 bridge apices (preserves 2-degeneracy & max_deg <= 4)
        cur_edges = []
        offset = 0
        in_anchors = []
        out_anchors = []
        pool_names = list(bench_by_name.keys())
        for _b in range(4):
            _nm, bn, bes = bench_by_name[rng.choice(pool_names)]
            degs_b = graph_degrees(bn, bes)
            low_b = [v for v in range(bn) if degs_b[v] <= 3]
            assert len(low_b) >= 2
            a1, a2 = rng.sample(low_b, 2)
            cur_edges.extend([(u + offset, v + offset) for u, v in bes])
            in_anchors.append(offset + a1)
            out_anchors.append(offset + a2)
            offset += bn
        for b in range(3):
            apex = offset
            offset += 1
            cur_edges.extend([(out_anchors[b], apex), (apex, in_anchors[b + 1])])
        ges = normalize_edges(cur_edges)
        assert is_2_degenerate(offset, ges)[0] and max(graph_degrees(offset, ges)) <= 4
        large_cases.append((f"large_glued_{i}", offset, ges))

    large_plain_verified = 0
    large_outdeg_v4_ok = 0
    large_bal_ok = 0
    large_even24_lifted_ok = 0
    large_fixed_status = defaultdict(int)
    max_large_n = 0
    max_large_m = 0
    for lnm, gn, ges in large_cases:
        max_large_n = max(max_large_n, gn)
        max_large_m = max(max_large_m, len(ges))
        sat_p, _col_p = cross_check_plain_2lf(gn, ges)
        assert sat_p is True, f"Large 2deg graph UNSAT: {lnm}"
        large_plain_verified += 1

        o1, i1, _ = construct_outdeg_le2_v4_eq2(gn, ges)
        large_outdeg_v4_ok += 1
        o2, i2, _ = upgrade_to_balanced_in2_out2(gn, ges, o1, i1)
        large_bal_ok += 1

        st_l, _ = solve_fixed_orient_nobad_bounded(gn, ges, o2, i2, timeout_s=1.5, max_iters=80)
        large_fixed_status[st_l] += 1

        ln, les = lift_to_evenDeg24(gn, ges)
        sat_l, _ = cross_check_plain_2lf(ln, les)
        assert sat_l is True
        large_even24_lifted_ok += 1

    return {
        "H123_family_sparse23_non2deg": {
            "count": len(h123_family),
            "n": n123,
            "m": len(h123_family[0][2]),
            "all_non_2deg_and_23sparse": True,
            "all_pebble_balanced_in2_out2_orient_ok": h123_nobad_orient_ok,
            "bounded_fixed_orient_status": dict(h123_fixed_orient_status),
        },
        "large_2deg_closure_40": {
            "count": len(large_cases),
            "min_n": min(gn for _, gn, _ in large_cases),
            "max_n": max_large_n,
            "max_m": max_large_m,
            "plain_2lf_verified": large_plain_verified,
            "outdeg_le2_v4_eq2_ok": large_outdeg_v4_ok,
            "balanced_in2_out2_ok": large_bal_ok,
            "lifted_even24_2lf_verified": large_even24_lifted_ok,
            "bounded_fixed_bal_nobad_status": dict(large_fixed_status),
        },
    }


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------


def main():
    t0 = time.time()
    rng = random.Random(SEED)

    zero_nobad_16, suites_8c, benches, bench_by_name = build_phase8c_suites()
    raw_meshes = build_nonbipartite_meshes(bench_by_name, rng)
    meshes_8 = [(nm, mn, mes) for nm, mn, mes, _ncells in raw_meshes]

    def unique_cases(cases):
        seen = set()
        out = []
        for nm, n, es, _ord in cases:
            key = (n, tuple(es))
            if key not in seen:
                seen.add(key)
                base_nm = nm.rsplit("_ord", 1)[0]
                out.append((base_nm, n, es))
        return out

    s8c_map = {sname: unique_cases(cases) for sname, cases in suites_8c}
    bench_unique = [(nm, n, es) for nm, n, es in benches]

    high_girth_5 = []
    for i in range(200):
        gn, ges = gen_high_girth_2deg(rng.randint(12, 26), 5, rng)
        high_girth_5.append((f"girth5_{i}", gn, ges))

    high_girth_7 = []
    for i in range(150):
        gn, ges = gen_high_girth_2deg(rng.randint(16, 30), 7, rng)
        high_girth_7.append((f"girth7_{i}", gn, ges))

    suites_15a = [
        ("benchmarks_13", bench_unique),
        ("zero_nobad_16", zero_nobad_16),
        ("meshes_8", meshes_8),
        ("k23e_maximal_200", s8c_map["k23e_maximal_200"]),
        ("nonmax_200", s8c_map["nonmax_200"]),
        ("glued_blocks_100", s8c_map["glued_blocks_100"]),
        ("girth5_200", high_girth_5),
        ("girth7_150", high_girth_7),
    ]

    res_15a = run_part15a(suites_15a, rng)
    res_15b = run_part15b(bench_unique + zero_nobad_16 + meshes_8, rng)
    pool_15c = (
        bench_unique
        + zero_nobad_16
        + s8c_map["k23e_maximal_200"]
        + s8c_map["nonmax_200"]
        + s8c_map["glued_blocks_100"]
    )
    res_15c = run_part15c(pool_15c, rng)
    res_15d = run_part15d(bench_by_name, rng)

    out = {
        "seed": SEED,
        "runtime_sec": round(time.time() - t0, 3),
        "part15a_universal_outdeg_and_balanced_orient": res_15a,
        "part15b_evenDeg24_reduction_and_eulerian_cycles": res_15b,
        "part15c_minimal_counterexample_eliminations": res_15c,
        "part15d_H123_pebble_vs_2deg_and_large_closure": res_15d,
    }

    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print(f"DONE Phase 15 in {out['runtime_sec']}s -> {OUT_PATH}")
    print("15A summary:", {k: v for k, v in res_15a.items() if k != "suites"})
    for sn, sv in res_15a["suites"].items():
        print(f"  15A {sn}: {sv}")
    print("15B:", res_15b)
    print("15C:", res_15c)
    print("15D:", res_15d)


if __name__ == "__main__":
    main()
