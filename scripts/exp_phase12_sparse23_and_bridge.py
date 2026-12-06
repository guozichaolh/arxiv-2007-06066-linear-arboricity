import itertools
import json
import math
import os
import random
import sys
import time
from collections import deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, "E:/oma/pylibs")

from pysat.solvers import Cadical195, Glucose42

from exp_phase2_gates import graph_degrees
from exp_phase4_kempe_and_parity import is_23_sparse
from exp_phase6_l_cascade import gen_twinc4_heavy_2deg, get_13_benchmarks, random_2deg_order
from exp_phase7_full_attack import gen_glued, gen_k23e
from exp_phase8_pin_forest import build_twinc4_clash
from exp_phase10_global_attack import FOUND_ZERO_NOBAD_MINCE, adj_sets, delete_vertices, initial_acyclic_partition
from exp_phase11_closing_attack import (
    build_exchange_digraph,
    edmonds_2forest_partition,
    excess_phi_2f,
    find_reducing_single_chain,
    forest_info,
    is_2forest_acyclic,
)
from sat_2lf import IncrementalTwoLF, is_2_degenerate, normalize_edges, verify_2lf

OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase12_sparse23_and_bridge.json",
)

SEED = 202612066


# ---------------------------------------------------------------------------
# Basic Combinatorial & Pebble-Game Utilities
# ---------------------------------------------------------------------------


def is_23_sparse_bruteforce(n: int, edges: list[tuple[int, int]]) -> bool:
    """Exact subset check for |E(S)| <= 2|S| - 3 over all S with |S| >= 2 (small n only)."""
    es = normalize_edges(edges)
    for mask in range(1, 1 << n):
        k = mask.bit_count()
        if k < 2:
            continue
        cnt = sum(1 for u, v in es if ((mask >> u) & 1) and ((mask >> v) & 1))
        if cnt > 2 * k - 3:
            return False
    return True


def is_23_sparse_exact(n: int, edges: list[tuple[int, int]]) -> bool:
    return is_23_sparse(n, normalize_edges(edges))


def self_test_helpers(rng: random.Random):
    k4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    k5_2e = [(i, j) for i in range(5) for j in range(i + 1, 5) if (i, j) not in {(0, 4), (1, 4)}]
    k33 = [(i, 3 + j) for i in range(3) for j in range(3)]
    prism = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    fixed = [(4, k4), (5, k5_2e), (6, k33), (6, prism)]
    for n, es in fixed:
        assert is_23_sparse_exact(n, es) == is_23_sparse_bruteforce(n, es)
    for trial in range(30):
        n = rng.randint(4, 10)
        p = rng.uniform(0.2, 0.75)
        es = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p]
        assert is_23_sparse_exact(n, es) == is_23_sparse_bruteforce(n, es), f"pebble mismatch at trial {trial}"


def is_3_vertex_connected(n: int, edges: list[tuple[int, int]]) -> bool:
    if n < 4:
        return False
    adj = adj_sets(n, edges)
    for u in range(n):
        if len(adj[u]) < 3:
            return False
    for u in range(n):
        for v in range(u + 1, n):
            start = 0 if u != 0 else (1 if v != 1 else 2)
            if v == start:
                start += 1
            seen = {u, v, start}
            q = deque([start])
            cnt = 1
            while q:
                x = q.popleft()
                for y in adj[x]:
                    if y not in seen:
                        seen.add(y)
                        cnt += 1
                        q.append(y)
            if cnt != n - 2:
                return False
    return True


def line_graph(n: int, edges: list[tuple[int, int]]) -> tuple[int, list[tuple[int, int]]]:
    es = normalize_edges(edges)
    m = len(es)
    inc = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(es):
        inc[u].append(idx)
        inc[v].append(idx)
    L_edges = []
    for v in range(n):
        lst = inc[v]
        for i in range(len(lst)):
            for j in range(i + 1, len(lst)):
                a, b = lst[i], lst[j]
                L_edges.append((a, b) if a < b else (b, a))
    return m, normalize_edges(L_edges)


def find_matching(n: int, edges: list[tuple[int, int]], k: int, rng: random.Random):
    """Find k pairwise vertex-disjoint edges deterministically/greedily (tries multiple orders)."""
    for attempt in range(40):
        cand = list(edges)
        if attempt > 0:
            rng.shuffle(cand)
        used = set()
        picked = []
        for u, v in cand:
            if u not in used and v not in used:
                used.add(u)
                used.add(v)
                picked.append((u, v))
                if len(picked) == k:
                    return picked
    return None


def add_sequential_at_most(solver, lits: list[int], bound: int, next_var_fn):
    """Exact sequential counter encoding sum(lits) <= bound."""
    k = bound
    m = len(lits)
    if k >= m:
        return
    if k == 0:
        for lit in lits:
            solver.add_clause([-lit])
        return
    # s[i][j] (1-indexed j=1..k): sum_{t=0..i} lits[t] >= j
    s = [[next_var_fn() for _ in range(k)] for _ in range(m - 1)]
    solver.add_clause([-lits[0], s[0][0]])
    for j in range(1, k):
        solver.add_clause([-s[0][j]])
    for i in range(1, m - 1):
        solver.add_clause([-lits[i], s[i][0]])
        solver.add_clause([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            solver.add_clause([-s[i - 1][j], s[i][j]])
            solver.add_clause([-lits[i], -s[i - 1][j - 1], s[i][j]])
        solver.add_clause([-lits[i], -s[i - 1][k - 1]])
    solver.add_clause([-lits[m - 1], -s[m - 2][k - 1]])


def find_any_cycle_in_subgraph(n: int, edges: list[tuple[int, int]], chosen_edge_indices: list[int]):
    """Return list of edge indices of a cycle if chosen edges are not acyclic, else None."""
    adj = [[] for _ in range(n)]
    for ei in chosen_edge_indices:
        u, v = edges[ei]
        adj[u].append((v, ei))
        adj[v].append((u, ei))
    state = [0] * n
    pv = [-1] * n
    pe = [-1] * n
    for s in range(n):
        if state[s] != 0 or not adj[s]:
            continue
        stack = [(s, 0)]
        state[s] = 1
        while stack:
            u, pos = stack[-1]
            if pos < len(adj[u]):
                stack[-1] = (u, pos + 1)
                v, ei = adj[u][pos]
                if ei == pe[u]:
                    continue
                if state[v] == 0:
                    pv[v] = u
                    pe[v] = ei
                    state[v] = 1
                    stack.append((v, 0))
                elif state[v] == 1:
                    cyc = [ei]
                    cur = u
                    while cur != v and cur != -1:
                        cyc.append(pe[cur])
                        cur = pv[cur]
                    return cyc
            else:
                state[u] = 2
                stack.pop()
    return None


# ---------------------------------------------------------------------------
# Exact SAT Encodings for Dominating Trails & k-Path Covers
# ---------------------------------------------------------------------------


def has_1_dominating_trail_cubic(
    n: int,
    edges: list[tuple[int, int]],
    solver_name: str = "cadical195",
    timeout_s: float = 12.0,
) -> tuple[bool | None, dict]:
    """
    Exact SAT solver for whether a 3-regular graph (n >= 4) has a dominating trail W
    (connected subgraph T=(V_T, E_T) with >=1 edge, <=2 odd-degree vertices, covering >=1 endpoint of every edge).
    Equivalent to L(G) having a Hamiltonian path (traceable).
    """
    es = normalize_edges(edges)
    m = len(es)
    inc = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(es):
        inc[u].append(idx)
        inc[v].append(idx)
    assert all(len(inc[v]) == 3 for v in range(n)), "Expected 3-regular graph"

    solver = Cadical195() if solver_name == "cadical195" else Glucose42()
    nv = 1

    def new_var():
        nonlocal nv
        v = nv
        nv += 1
        return v

    try:
        x = [new_var() for _ in range(n)]
        y = [new_var() for _ in range(m)]
        odd = [new_var() for _ in range(n)]

        for ei, (u, v) in enumerate(es):
            solver.add_clause([x[u], x[v]])
            solver.add_clause([-y[ei], x[u]])
            solver.add_clause([-y[ei], x[v]])

        for v in range(n):
            e1, e2, e3 = [y[ei] for ei in inc[v]]
            solver.add_clause([-x[v], e1, e2, e3])
            ov = odd[v]
            # ov <=> (e1 XOR e2 XOR e3)
            solver.add_clause([-ov, e1, e2, e3])
            solver.add_clause([-ov, -e1, -e2, e3])
            solver.add_clause([-ov, -e1, e2, -e3])
            solver.add_clause([-ov, e1, -e2, -e3])
            solver.add_clause([ov, -e1, e2, e3])
            solver.add_clause([ov, e1, -e2, e3])
            solver.add_clause([ov, e1, e2, -e3])
            solver.add_clause([ov, -e1, -e2, -e3])

        add_sequential_at_most(solver, odd, 2, new_var)

        t0 = time.monotonic()
        iters = 0
        while True:
            if time.monotonic() - t0 > timeout_s:
                return None, {"status": "TIMEOUT", "iters": iters, "time_s": round(time.monotonic() - t0, 3)}
            iters += 1
            sat = solver.solve()
            if not sat:
                return False, {"status": "UNSAT", "iters": iters, "time_s": round(time.monotonic() - t0, 3)}
            model = solver.get_model()
            pos = {abs(lit): (lit > 0) for lit in model}
            vt = {v for v in range(n) if pos.get(x[v], False)}
            et = {ei for ei in range(m) if pos.get(y[ei], False)}

            t_adj = [[] for _ in range(n)]
            for ei in et:
                u, v = es[ei]
                t_adj[u].append((v, ei))
                t_adj[v].append((u, ei))

            # Check if T is connected
            seen = set()
            comps = []
            for s in vt:
                if s in seen:
                    continue
                cv = {s}
                ce = set()
                q = deque([s])
                seen.add(s)
                while q:
                    u = q.popleft()
                    for w, ei in t_adj[u]:
                        ce.add(ei)
                        if w not in seen:
                            seen.add(w)
                            cv.add(w)
                            q.append(w)
                comps.append((cv, ce))

            if len(comps) == 1:
                odd_cnt = sum(1 for v in vt if len(t_adj[v]) % 2 == 1)
                assert odd_cnt <= 2
                return True, {"status": "SAT", "iters": iters, "time_s": round(time.monotonic() - t0, 3)}

            # Check if any component already dominates G on its own (then SAT!)
            for cv, ce in comps:
                dom = all(u in cv or v in cv for u, v in es)
                if dom:
                    odd_cnt = sum(1 for v in cv if len(t_adj[v]) % 2 == 1)
                    if odd_cnt <= 2:
                        return True, {"status": "SAT", "iters": iters, "time_s": round(time.monotonic() - t0, 3)}

            # Sound cutset+edge block on components failing to dominate G
            for cv, ce in comps:
                dom = all(u in cv or v in cv for u, v in es)
                if dom:
                    continue
                boundary = []
                for v in cv:
                    for ei in inc[v]:
                        u1, u2 = es[ei]
                        other = u2 if u1 == v else u1
                        if other not in cv:
                            boundary.append(y[ei])
                clause = [-y[ei] for ei in ce] + boundary
                solver.add_clause(clause)
    finally:
        solver.delete()


def has_k_path_cover(
    n: int,
    edges: list[tuple[int, int]],
    max_paths: int,
    solver_name: str = "cadical195",
    timeout_s: float = 12.0,
) -> tuple[bool | None, dict]:
    """
    Exact SAT solver for whether graph G=(V,E) admits a spanning linear forest F
    (Delta(F) <= 2, acyclic) with <= max_paths components (equivalently |E(F)| >= n - max_paths).
    Pre-seeds triangle-free clauses and blocks cycles lazily.
    """
    es = normalize_edges(edges)
    m = len(es)
    inc = [[] for _ in range(n)]
    adj_set = [set() for _ in range(n)]
    edge_map = {e: i for i, e in enumerate(es)}
    for idx, (u, v) in enumerate(es):
        inc[u].append(idx)
        inc[v].append(idx)
        adj_set[u].add(v)
        adj_set[v].add(u)

    solver = Cadical195() if solver_name == "cadical195" else Glucose42()
    nv = 1

    def new_var():
        nonlocal nv
        v = nv
        nv += 1
        return v

    try:
        y = [new_var() for _ in range(m)]
        z_lits = []

        # Pre-seed K3 triangle cycle blocks
        for a in range(n):
            for b in adj_set[a]:
                if b <= a:
                    continue
                common = adj_set[a] & adj_set[b]
                for c in common:
                    if c <= b:
                        continue
                    e_ab = edge_map[(a, b)]
                    e_ac = edge_map[(a, c)]
                    e_bc = edge_map[(b, c)]
                    solver.add_clause([-y[e_ab], -y[e_ac], -y[e_bc]])

        # Degree <= 2 and deficiency z1, z2 per vertex
        for v in range(n):
            evars = [y[ei] for ei in inc[v]]
            d = len(evars)
            # No 3 incident edges in F
            for triple in itertools.combinations(evars, 3):
                solver.add_clause([-t for t in triple])

            # 2 - deg_F(v): z1 <=> deg_F(v) <= 1, z2 <=> deg_F(v) == 0
            # Note: since we minimize deficiency (AtMost 2*max_paths), we only need
            # (deg_F <= 1 => z1) and (deg_F == 0 => z2), i.e., if deg_F == 0 -> z1 & z2;
            # if deg_F == 1 -> z1; plus exact clauses.
            if d == 0:
                z1, z2 = new_var(), new_var()
                solver.add_clause([z1])
                solver.add_clause([z2])
                z_lits.extend([z1, z2])
            elif d == 1:
                # 2 - deg_F(v) = 1 + (not e0)
                z1, z2 = new_var(), new_var()
                solver.add_clause([z1])
                solver.add_clause([evars[0], z2])
                z_lits.extend([z1, z2])
            else:
                z1, z2 = new_var(), new_var()
                # Every subset of d-1 edges not chosen? Equivalently: at most 1 edge chosen <=> at most d-1...
                # Simpler: deg_F == 2 requires SOME pair (a, b) of evars to be True.
                # Wait: (not z1) => at least 2 evars True; equivalently for each subset of size d-1, at least one...
                # Even cleaner exact sequential counter or pair indicator:
                pair_vars = []
                for a, b in itertools.combinations(evars, 2):
                    pv = new_var()
                    solver.add_clause([-pv, a])
                    solver.add_clause([-pv, b])
                    pair_vars.append(pv)
                # (sum >= 2) <= (any pair_var True), and we want: ¬z1 => (some pair_var True)
                solver.add_clause([z1] + pair_vars)
                # (sum == 0) => z2
                solver.add_clause([z2] + evars)
                # Also z2 => z1 (not strictly needed since atmost minimizes, but tightens propagation)
                solver.add_clause([-z2, z1])
                z_lits.extend([z1, z2])

        add_sequential_at_most(solver, z_lits, 2 * max_paths, new_var)

        t0 = time.monotonic()
        iters = 0
        while True:
            if time.monotonic() - t0 > timeout_s:
                return None, {"status": "TIMEOUT", "iters": iters, "time_s": round(time.monotonic() - t0, 3)}
            iters += 1
            sat = solver.solve()
            if not sat:
                return False, {"status": "UNSAT", "iters": iters, "time_s": round(time.monotonic() - t0, 3)}
            model = solver.get_model()
            pos = {abs(lit): (lit > 0) for lit in model}
            chosen = [ei for ei in range(m) if pos.get(y[ei], False)]
            cyc = find_any_cycle_in_subgraph(n, es, chosen)
            if cyc is None:
                return True, {"status": "SAT", "edges_in_cover": len(chosen), "iters": iters, "time_s": round(time.monotonic() - t0, 3)}
            solver.add_clause([-y[ei] for ei in cyc])
    finally:
        solver.delete()


# ---------------------------------------------------------------------------
# Petersen-Derived Frag Constructions (G82 / H123 / G136 / H204 / Variants)
# ---------------------------------------------------------------------------


def build_petersen_and_p9():
    p10_edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (0, 4),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
        (5, 7), (7, 9), (6, 9), (6, 8), (5, 8),
    ]
    p10_edges = normalize_edges(p10_edges)
    assert len(p10_edges) == 15
    assert all(d == 3 for d in graph_degrees(10, p10_edges))
    # Vertex 9 is adjacent to 4, 6, 7
    p9_edges = [e for e in p10_edges if 9 not in e]
    ports = [4, 6, 7]
    return p10_edges, p9_edges, ports


def make_truncated_fragment(trunc_set: set[int]):
    """Replace each u in trunc_set subset V(P9) by a triangle K_3, returning (n_frag, edges, (a, b, c))."""
    _, p9_edges, ports = build_petersen_and_p9()
    inc = [[] for _ in range(9)]
    for u, v in p9_edges:
        inc[u].append(v)
        inc[v].append(u)
    vid = 0
    slots = {}  # (u, nbr_or_port) -> vertex_id
    edges = []
    for u in range(9):
        if u in trunc_set:
            v0, v1, v2 = vid, vid + 1, vid + 2
            vid += 3
            edges.extend([(v0, v1), (v1, v2), (v0, v2)])
            nbrs = sorted(inc[u])
            if u in ports:
                assert len(nbrs) == 2
                slots[(u, nbrs[0])] = v0
                slots[(u, nbrs[1])] = v1
                slots[(u, -1)] = v2
            else:
                assert len(nbrs) == 3
                slots[(u, nbrs[0])] = v0
                slots[(u, nbrs[1])] = v1
                slots[(u, nbrs[2])] = v2
        else:
            vu = vid
            vid += 1
            for w in inc[u]:
                slots[(u, w)] = vu
            if u in ports:
                slots[(u, -1)] = vu
    for u, v in p9_edges:
        edges.append((slots[(u, v)], slots[(v, u)]))
    pa, pb, pc = slots[(ports[0], -1)], slots[(ports[1], -1)], slots[(ports[2], -1)]
    return vid, normalize_edges(edges), (pa, pb, pc)


def glue_3_copies_with_x0(frag_n: int, frag_edges: list[tuple[int, int]], ports: tuple[int, int, int]):
    a, b, c = ports
    x0 = 3 * frag_n
    es = []
    for k in range(3):
        off = k * frag_n
        for u, v in frag_edges:
            es.append((off + u, off + v))
        es.append((x0, off + a))
    for k in range(3):
        nk = (k + 1) % 3
        es.append((k * frag_n + b, nk * frag_n + c))
    return 3 * frag_n + 1, normalize_edges(es)


def glue_5_copies_prism_with_x0(frag_n: int, frag_edges: list[tuple[int, int]], ports: tuple[int, int, int]):
    """
    Glue 5 copies of fragment into the 6-vertex triangular prism K_3 [] K_2:
    Vertices of prism: top (0, 1, 2), bottom (3, 4, 5=x0).
    Vertex 5 stays single x0; vertices 0..4 become 5 copies of fragment.
    Each prism vertex v has 3 incident slots mapped cleanly to ports (a, b, c).
    """
    a, b, c = ports
    prism_inc = {
        0: [(1, 0), (2, 1), (3, 2)],
        1: [(0, 0), (2, 1), (4, 2)],
        2: [(0, 0), (1, 1), (5, 2)],
        3: [(4, 0), (5, 1), (0, 2)],
        4: [(3, 0), (5, 1), (1, 2)],
        5: [(3, 0), (4, 1), (2, 2)],
    }
    p_list = [a, b, c]
    x0 = 5 * frag_n
    es = []
    slot_v = {}
    for k in range(5):
        off = k * frag_n
        for u, v in frag_edges:
            es.append((off + u, off + v))
        for nbr, sl in prism_inc[k]:
            slot_v[(k, nbr)] = off + p_list[sl]
    for nbr, _ in prism_inc[5]:
        slot_v[(5, nbr)] = x0
    prism_edges = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    for u, v in prism_edges:
        es.append((slot_v[(u, v)], slot_v[(v, u)]))
    return 5 * frag_n + 1, normalize_edges(es)


def build_p10_truncated():
    p10_edges, _, _ = build_petersen_and_p9()
    inc = [[] for _ in range(10)]
    for u, v in p10_edges:
        inc[u].append(v)
        inc[v].append(u)
    slots = {}
    es = []
    for u in range(10):
        v0, v1, v2 = 3 * u, 3 * u + 1, 3 * u + 2
        es.extend([(v0, v1), (v1, v2), (v0, v2)])
        nbrs = sorted(inc[u])
        for idx, w in enumerate(nbrs):
            slots[(u, w)] = 3 * u + idx
    for u, v in p10_edges:
        es.append((slots[(u, v)], slots[(v, u)]))
    return 30, normalize_edges(es)


def build_valid_submatching_for_s23(n_L: int, edges_L: list[tuple[int, int]], k: int, rng: random.Random):
    for trial in range(30):
        match = find_matching(n_L, edges_L, k, rng)
        if not match:
            continue
        mset = set(match)
        h_edges = [e for e in edges_L if e not in mset]
        if is_23_sparse_exact(n_L, h_edges):
            return h_edges, match
    return None, None


# ---------------------------------------------------------------------------
# Part 12A: Constructive Disproof of (2,3)-Sparse Delta <= 4 => la <= 2
# ---------------------------------------------------------------------------


def run_part12a(rng: random.Random) -> dict:
    # Sanity cross-check on small cubic graphs: K4, K3[]K2, P10
    k4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    prism = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    p10_edges, _, _ = build_petersen_and_p9()
    for nm, gn, ges in [("K4", 4, k4), ("Prism", 6, prism), ("Petersen", 10, p10_edges)]:
        t1, _ = has_1_dominating_trail_cubic(gn, ges, "cadical195")
        ln, les = line_graph(gn, ges)
        p1, _ = has_k_path_cover(ln, les, 1, "cadical195")
        assert t1 is True and p1 is True, f"{nm} failed sanity traceability check"

    # 1. Verify G82 and H123
    fn27, fes27, ports27 = make_truncated_fragment(set(range(9)))
    assert fn27 == 27 and len(fes27) == 39
    n82, e82 = glue_3_copies_with_x0(fn27, fes27, ports27)
    assert n82 == 82 and len(e82) == 123
    assert all(d == 3 for d in graph_degrees(n82, e82))
    g82_3conn = is_3_vertex_connected(n82, e82)

    dt_c82, dt_c82_info = has_1_dominating_trail_cubic(n82, e82, "cadical195", timeout_s=15.0)
    dt_g82, dt_g82_info = has_1_dominating_trail_cubic(n82, e82, "glucose42", timeout_s=15.0)

    n123, e_q123 = line_graph(n82, e82)
    assert n123 == 123 and len(e_q123) == 246
    assert all(d == 4 for d in graph_degrees(n123, e_q123))
    pc1_c123, pc1_c123_info = has_k_path_cover(n123, e_q123, 1, "cadical195", timeout_s=15.0)
    pc1_g123, pc1_g123_info = has_k_path_cover(n123, e_q123, 1, "glucose42", timeout_s=15.0)

    e_h123, h123_match = build_valid_submatching_for_s23(n123, e_q123, 3, rng)
    assert e_h123 is not None
    h123_degs = graph_degrees(n123, e_h123)
    assert len(e_h123) == 243 == 2 * n123 - 3
    assert min(h123_degs) == 3 and max(h123_degs) == 4
    assert is_2_degenerate(n123, e_h123)[0] is False
    assert is_23_sparse_exact(n123, e_h123) is True

    # Quick bounded 2LF solver check on H123 (to confirm UNSAT or measure)
    h123_2lf_status = "skipped"
    with IncrementalTwoLF(n123, e_h123, "cadical195") as S:
        # Run manual limited loop (max 4s / 80 iters) so it never hangs
        t0 = time.monotonic()
        iters = 0
        from sat_2lf import find_all_mono_cycles
        while True:
            if time.monotonic() - t0 > 4.0 or iters >= 80:
                h123_2lf_status = f"cap_hit(iters={iters},time={round(time.monotonic()-t0,2)}s)"
                break
            iters += 1
            if not S.solver.solve():
                h123_2lf_status = f"DIRECT_UNSAT(iters={iters},time={round(time.monotonic()-t0,2)}s)"
                break
            model = S.solver.get_model()
            val_map = {abs(lit): (lit > 0) for lit in model}
            colors = [0 if val_map.get(i + 1, True) else 1 for i in range(S.m)]
            cycs = find_all_mono_cycles(S.n, S.edges, colors)
            if not cycs:
                h123_2lf_status = "UNEXPECTED_SAT"
                break
            for c, cyc in cycs:
                if c == 0:
                    S.solver.add_clause([-(ei + 1) for ei in cyc])
                else:
                    S.solver.add_clause([(ei + 1) for ei in cyc])

    # 2. Search smaller truncated subsets & (P10)_tri for smallest counterexample
    minimization_trials = []
    smallest_non_traceable = {"gn": n82, "L_n": n123, "desc": "all_9_trunc_G82"}

    # Check (P10)_tri directly (30 vertices)
    n30, e30 = build_p10_truncated()
    dt30, _ = has_1_dominating_trail_cubic(n30, e30, "cadical195", timeout_s=8.0)
    h30_ok = None
    if dt30 is False:
        ln30, les30 = line_graph(n30, e30)
        he30, _ = build_valid_submatching_for_s23(ln30, les30, 3, rng)
        h30_ok = (he30 is not None)
    minimization_trials.append({
        "name": "P10_tri",
        "gn": n30,
        "L_n": len(e30),
        "is_3conn": is_3_vertex_connected(n30, e30),
        "traceable_L": dt30,
        "h_s23_ok": h30_ok,
    })

    named_subsets = [
        ("size0_none", set()),
        ("size3_ports", {4, 6, 7}),
        ("size3_internal_sym", {0, 2, 5}),
        ("size4_467_0", {4, 6, 7, 0}),
        ("size5_internal_sub", {0, 1, 2, 5, 8}),
        ("size6_internal_all", {0, 1, 2, 3, 5, 8}),
        ("size6_ports_plus_3", {4, 6, 7, 0, 1, 3}),
        ("size7_drop_2", {0, 1, 3, 4, 5, 6, 7}),
        ("size7_drop_2_ports_keep_internal", {0, 1, 2, 3, 5, 8, 4}),
        ("size8_drop_0", {1, 2, 3, 4, 5, 6, 7, 8}),
        ("size8_drop_4", {0, 1, 2, 3, 5, 6, 7, 8}),
    ]
    # Add random subsets of sizes 1..7 deterministically
    all_verts = list(range(9))
    for sz in (1, 2, 3, 4, 5, 6, 7, 8):
        for rep in range(2):
            sub = set(rng.sample(all_verts, sz))
            named_subsets.append((f"rand_sz{sz}_{rep}", sub))

    seen_sets = set()
    for nm, tset in named_subsets:
        ft = frozenset(tset)
        if ft in seen_sets:
            continue
        seen_sets.add(ft)
        fn, fes, p = make_truncated_fragment(tset)
        gn, ges = glue_3_copies_with_x0(fn, fes, p)
        dt, dt_inf = has_1_dominating_trail_cubic(gn, ges, "cadical195", timeout_s=8.0)
        ln, _ = line_graph(gn, ges)
        g3c = is_3_vertex_connected(gn, ges) if dt is False else None
        h_s23_ok = None
        if dt is False:
            ln2, les2 = line_graph(gn, ges)
            he, _ = build_valid_submatching_for_s23(ln2, les2, 3, rng)
            h_s23_ok = (he is not None)
            if h_s23_ok:
                dt_g, _ = has_1_dominating_trail_cubic(gn, ges, "glucose42", timeout_s=8.0)
                if dt_g is False and ln2 < smallest_non_traceable["L_n"]:
                    smallest_non_traceable = {
                        "gn": gn,
                        "L_n": ln2,
                        "desc": nm,
                        "trunc_set": sorted(tset),
                        "is_3conn": g3c,
                    }
        minimization_trials.append({
            "name": nm,
            "trunc_size": len(tset),
            "gn": gn,
            "L_n": ln,
            "traceable_L": dt,
            "is_3conn": g3c,
            "h_s23_ok": h_s23_ok,
        })

    # 3. Verify G136 and m = 2n - 4 counterexample H204
    n136, e136 = glue_5_copies_prism_with_x0(fn27, fes27, ports27)
    assert n136 == 136 and len(e136) == 204
    assert all(d == 3 for d in graph_degrees(n136, e136))
    g136_3conn = is_3_vertex_connected(n136, e136)

    n204, e_q204 = line_graph(n136, e136)
    assert n204 == 204 and len(e_q204) == 408
    assert all(d == 4 for d in graph_degrees(n204, e_q204))
    pc2_c204, pc2_c204_info = has_k_path_cover(n204, e_q204, 2, "cadical195", timeout_s=15.0)
    pc2_g204, pc2_g204_info = has_k_path_cover(n204, e_q204, 2, "glucose42", timeout_s=15.0)

    e_h204, h204_match = build_valid_submatching_for_s23(n204, e_q204, 4, rng)
    h204_s23_ok = e_h204 is not None
    h204_info = {
        "n": n204,
        "m": len(e_h204) if e_h204 is not None else None,
        "expected_2n_sub_4": 2 * n204 - 4,
        "is_3conn_G136": g136_3conn,
        "Q204_has_2_path_cover_cadical": pc2_c204,
        "Q204_has_2_path_cover_cadical_info": pc2_c204_info,
        "Q204_has_2_path_cover_glucose": pc2_g204,
        "Q204_has_2_path_cover_glucose_info": pc2_g204_info,
        "H204_is_23_sparse": h204_s23_ok,
        "H204_is_2_degenerate": is_2_degenerate(n204, e_h204)[0] if e_h204 is not None else None,
        "H204_min_deg": min(graph_degrees(n204, e_h204)) if e_h204 is not None else None,
        "H204_max_deg": max(graph_degrees(n204, e_h204)) if e_h204 is not None else None,
    }

    # 4. Small (2,3)-tight Delta <= 4 check (n = 6..15, including L(P10) - 3e)
    small_tight = []
    lp_n, lp_e = line_graph(10, p10_edges)
    lp_sub, _ = build_valid_submatching_for_s23(lp_n, lp_e, 3, rng)
    assert lp_sub is not None
    small_tight.append(("L(P10)-3e", lp_n, lp_sub))

    # Build 40 random (2,3)-tight Delta <= 4 graphs on n=6..14 via greedy pebble-safe edge addition
    for idx in range(40):
        n = rng.randint(6, 14)
        es = []
        degs = [0] * n
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        for _ in range(8):
            rng.shuffle(pairs)
            es = []
            degs = [0] * n
            for u, v in pairs:
                if degs[u] < 4 and degs[v] < 4:
                    if is_23_sparse_exact(n, es + [(u, v)]):
                        es.append((u, v))
                        degs[u] += 1
                        degs[v] += 1
            if len(es) == 2 * n - 3 and not is_2_degenerate(n, es)[0] and min(degs) >= 3:
                small_tight.append((f"rand_laman_{n}_{idx}", n, es))
                break

    small_la2_sat = 0
    small_la2_unsat = 0
    small_deg2_mono_unsat = []
    for nm, n, es in small_tight:
        with IncrementalTwoLF(n, es, "cadical195") as S:
            sat, col = S.solve()
            if sat:
                assert verify_2lf(n, es, col)[0]
                small_la2_sat += 1
            else:
                small_la2_unsat += 1
            for v, d in enumerate(graph_degrees(n, es)):
                if d == 2:
                    act = S._new_var()
                    rv, bv = S.deg2_mono_vars(v)
                    S.solver.add_clause([-act, rv, bv])
                    msat, _ = S.solve(assumptions=[act])
                    if not msat:
                        small_deg2_mono_unsat.append({"name": nm, "n": n, "m": len(es), "v": v})

    # Reconstruct smallest counterexample graph if found for Part 12D
    return {
        "H123": {
            "n_G82": n82,
            "m_G82": len(e82),
            "G82_is_3_vertex_connected": g82_3conn,
            "G82_has_dom_trail_cadical": dt_c82,
            "G82_has_dom_trail_cadical_info": dt_c82_info,
            "G82_has_dom_trail_glucose": dt_g82,
            "G82_has_dom_trail_glucose_info": dt_g82_info,
            "Q123_has_ham_path_cadical": pc1_c123,
            "Q123_has_ham_path_cadical_info": pc1_c123_info,
            "Q123_has_ham_path_glucose": pc1_g123,
            "Q123_has_ham_path_glucose_info": pc1_g123_info,
            "n_H123": n123,
            "m_H123": len(e_h123),
            "H123_is_23_sparse": True,
            "H123_is_2_degenerate": False,
            "H123_min_deg": min(h123_degs),
            "H123_max_deg": max(h123_degs),
            "H123_direct_2lf": h123_2lf_status,
        },
        "smallest_non_traceable": smallest_non_traceable,
        "minimization_trials": minimization_trials,
        "H204": h204_info,
        "small_laman": {
            "graphs_tested": len(small_tight),
            "la2_sat": small_la2_sat,
            "la2_unsat": small_la2_unsat,
            "deg2_mono_unsat": small_deg2_mono_unsat[:5],
        },
    }, (e_h123, smallest_non_traceable)


# ---------------------------------------------------------------------------
# Part 12B: Exact d2(H) = 1 Boundary (1 Edge Beyond 2-Degenerate + (2,3)-Sparse)
# ---------------------------------------------------------------------------


def build_2deg_pool(rng: random.Random) -> list[tuple[str, int, list[tuple[int, int]]]]:
    benches = get_13_benchmarks()
    bench_by_name = {nm: (nm, n, es) for nm, n, es in benches}
    pool = []
    for nm, n, es in benches:
        pool.append((nm, n, es))
    for nm, n, es in FOUND_ZERO_NOBAD_MINCE:
        pool.append((nm, n, es))
        adj = adj_sets(n, es)
        degs = [len(adj[v]) for v in range(n)]
        for p in range(n):
            d2 = [v for v in adj[p] if degs[v] == 2]
            if len(d2) == 2:
                rn, res, _ = delete_vertices(n, es, set(d2))
                pool.append((f"{nm}_G12_{p}", rn, res))
                break
    cnm, cn, ces, _ = build_twinc4_clash()
    pool.append((cnm, cn, ces))
    for i in range(30):
        n, es = gen_k23e(rng.randint(8, 18), rng, 0.0)
        pool.append((f"k23e_max_{i}", n, es))
    for i in range(30):
        n, es = gen_k23e(rng.randint(8, 18), rng, 0.2)
        pool.append((f"nonmax_{i}", n, es))
    for i in range(30):
        n, es = gen_glued(rng, bench_by_name)
        pool.append((f"glued_{i}", n, es))
    for i in range(30):
        n, es = gen_twinc4_heavy_2deg(rng.randint(8, 18), rng)
        pool.append((f"twinc4_{i}", n, es))
    # Also include G - v2 TwinC4 removals with a 2-deg graph having a Twin-C4
    for i in range(20):
        n, es = gen_twinc4_heavy_2deg(rng.randint(10, 16), rng)
        adj = adj_sets(n, es)
        v2s = [v for v in range(n) if len(adj[v]) == 2]
        if v2s:
            v = rng.choice(v2s)
            rn, res, _ = delete_vertices(n, es, {v})
            if rn >= 6:
                pool.append((f"delv2_{i}", rn, res))
    return pool


def run_part12b(rng: random.Random, pool_2deg: list[tuple[str, int, list[tuple[int, int]]]]) -> dict:
    tested = []
    seen_sigs = set()
    sat_cnt = unsat_cnt = 0
    tight_cnt = tight_sat = tight_non_traceable = 0
    tri_deg2_cnt = tri_deg2_sat = 0
    le_2n4_cnt = le_2n4_sat = 0
    unsat_witnesses = []

    for nm, n, es in pool_2deg:
        if len(tested) >= 200:
            break
        adj = adj_sets(n, es)
        degs = [len(adj[v]) for v in range(n)]
        cands = []
        # Find pairs (u, v) non-adjacent, deg <= 3, preferring common neighbor z of deg 2
        for u in range(n):
            if degs[u] > 3:
                continue
            for v in range(u + 1, n):
                if degs[v] > 3 or v in adj[u]:
                    continue
                common_deg2 = [z for z in (adj[u] & adj[v]) if degs[z] == 2]
                cands.append((0 if common_deg2 else 1, -len(common_deg2), u, v, common_deg2))
        cands.sort()
        picked_for_base = 0
        for _, _, u, v, common_d2 in cands:
            if picked_for_base >= 3 or len(tested) >= 200:
                break
            es_new = normalize_edges(es + [(u, v)])
            if is_2_degenerate(n, es_new)[0]:
                continue
            if not is_23_sparse_exact(n, es_new):
                continue
            sig = (n, tuple(sorted(graph_degrees(n, es_new))), tuple(es_new))
            if sig in seen_sigs:
                continue
            seen_sigs.add(sig)
            picked_for_base += 1

            is_tight = (len(es_new) == 2 * n - 3)
            has_tri_d2 = len(common_d2) > 0
            with IncrementalTwoLF(n, es_new, "cadical195") as S:
                sat, col = S.solve()
                if sat:
                    assert verify_2lf(n, es_new, col)[0]
                    sat_cnt += 1
                    if is_tight:
                        tight_sat += 1
                    else:
                        le_2n4_sat += 1
                    if has_tri_d2:
                        tri_deg2_sat += 1
                else:
                    unsat_cnt += 1
                    with IncrementalTwoLF(n, es_new, "glucose42") as Sg:
                        sat_g, _ = Sg.solve()
                    unsat_witnesses.append({
                        "base": nm, "n": n, "m": len(es_new),
                        "added_edge": [u, v], "glucose_sat": sat_g,
                    })
                if is_tight:
                    tight_cnt += 1
                    # Check traceability of tight H via 1-path cover if n <= 22
                    if n <= 22:
                        pc, _ = has_k_path_cover(n, es_new, 1, "cadical195", timeout_s=4.0)
                        if pc is False:
                            tight_non_traceable += 1
                else:
                    le_2n4_cnt += 1
                if has_tri_d2:
                    tri_deg2_cnt += 1
                tested.append(nm)

    return {
        "graphs_tested": len(tested),
        "sat": sat_cnt,
        "unsat": unsat_cnt,
        "tight_2n_sub_3": {"tested": tight_cnt, "sat": tight_sat, "non_traceable": tight_non_traceable},
        "tri_with_deg2_z": {"tested": tri_deg2_cnt, "sat": tri_deg2_sat},
        "m_le_2n_sub_4": {"tested": le_2n4_cnt, "sat": le_2n4_sat},
        "unsat_witnesses": unsat_witnesses[:5],
    }


# ---------------------------------------------------------------------------
# Part 12C: Strengthened 2-Degenerate Induction Invariants
# ---------------------------------------------------------------------------


def encode_deg3_sat0_var(S: IncrementalTwoLF, u: int) -> int:
    """Return boolean var sat0_u <=> deg_0(u) == 2 (equivalently sat color at deg-3 vertex u is 0)."""
    assert len(S.adj[u]) == 3
    e1, e2, e3 = [eidx + 1 for _, eidx in S.adj[u]]
    sat0 = S._new_var()
    S.solver.add_clause([-sat0, e1, e2])
    S.solver.add_clause([-sat0, e1, e3])
    S.solver.add_clause([-sat0, e2, e3])
    S.solver.add_clause([sat0, -e1, -e2])
    S.solver.add_clause([sat0, -e1, -e3])
    S.solver.add_clause([sat0, -e2, -e3])
    return sat0


def run_part12c(rng: random.Random, pool_2deg: list[tuple[str, int, list[tuple[int, int]]]]) -> dict:
    graphs = pool_2deg[:120]

    stats = {
        "opp_sat_deg3_nonadj": {"q": 0, "sat": 0, "unsat": 0, "wits": []},
        "opp_sat_deg3_adj": {"q": 0, "sat": 0, "unsat": 0, "wits": []},
        "deg3_edge_singleton": {"q": 0, "sat": 0, "unsat": 0, "wits": []},
        "two_deg2_both_mono_adj": {"q": 0, "sat": 0, "unsat": 0, "wits": []},
        "two_deg2_both_mono_nonadj": {"q": 0, "sat": 0, "unsat": 0, "wits": []},
        "rev_henneberg2_lift": {"q": 0, "sat": 0, "unsat": 0, "wits": []},
    }

    for nm, n, es in graphs:
        adj = adj_sets(n, es)
        degs = [len(adj[v]) for v in range(n)]
        v3s = [v for v, d in enumerate(degs) if d == 3]
        v2s = [v for v, d in enumerate(degs) if d == 2]

        with IncrementalTwoLF(n, es, "cadical195") as S:
            sat0_cache = {}

            def get_sat0(u):
                if u not in sat0_cache:
                    sat0_cache[u] = encode_deg3_sat0_var(S, u)
                return sat0_cache[u]

            # 1. opp_sat_deg3_pair (up to 3 nonadj + 3 adj)
            nonadj_pairs = [(p, w) for i, p in enumerate(v3s) for w in v3s[i + 1 :] if w not in adj[p]]
            adj_pairs = [(p, w) for i, p in enumerate(v3s) for w in v3s[i + 1 :] if w in adj[p]]
            rng.shuffle(nonadj_pairs)
            rng.shuffle(adj_pairs)
            for key, plist in [("opp_sat_deg3_nonadj", nonadj_pairs[:3]), ("opp_sat_deg3_adj", adj_pairs[:3])]:
                for p, w in plist:
                    stats[key]["q"] += 1
                    sp, sw = get_sat0(p), get_sat0(w)
                    act = S._new_var()
                    S.solver.add_clause([-act, sp, sw])
                    S.solver.add_clause([-act, -sp, -sw])
                    ok, col = S.solve(assumptions=[act])
                    if ok:
                        assert verify_2lf(n, es, col)[0]
                        d0_p = sum(1 for _, ei in S.adj[p] if col[ei] == 0)
                        d0_w = sum(1 for _, ei in S.adj[w] if col[ei] == 0)
                        assert d0_p != d0_w
                        stats[key]["sat"] += 1
                    else:
                        stats[key]["unsat"] += 1
                        with IncrementalTwoLF(n, es, "glucose42") as Sg:
                            gp = encode_deg3_sat0_var(Sg, p)
                            gw = encode_deg3_sat0_var(Sg, w)
                            ga = Sg._new_var()
                            Sg.solver.add_clause([-ga, gp, gw])
                            Sg.solver.add_clause([-ga, -gp, -gw])
                            gsat, _ = Sg.solve(assumptions=[ga])
                        if len(stats[key]["wits"]) < 5:
                            stats[key]["wits"].append({
                                "name": nm, "n": n, "m": len(es), "pair": [p, w], "glucose_sat": gsat
                            })

            # 2. deg3_any_edge_singleton (up to 3 (u, nbr) pairs)
            if v3s:
                cand_u = list(v3s)
                rng.shuffle(cand_u)
                tested_sing = 0
                for u in cand_u:
                    if tested_sing >= 3:
                        break
                    evars = [eidx + 1 for _, eidx in S.adj[u]]
                    for j in range(3):
                        if tested_sing >= 3:
                            break
                        tested_sing += 1
                        stats["deg3_edge_singleton"]["q"] += 1
                        ej = evars[j]
                        f1, f2 = evars[(j + 1) % 3], evars[(j + 2) % 3]
                        act = S._new_var()
                        S.solver.add_clause([-act, -ej, -f1])
                        S.solver.add_clause([-act, -ej, -f2])
                        S.solver.add_clause([-act, ej, f1])
                        S.solver.add_clause([-act, ej, f2])
                        ok, col = S.solve(assumptions=[act])
                        if ok:
                            assert verify_2lf(n, es, col)[0]
                            ce = col[ej - 1]
                            assert col[f1 - 1] != ce and col[f2 - 1] != ce
                            stats["deg3_edge_singleton"]["sat"] += 1
                        else:
                            stats["deg3_edge_singleton"]["unsat"] += 1
                            with IncrementalTwoLF(n, es, "glucose42") as Sg:
                                gevs = [eidx + 1 for _, eidx in Sg.adj[u]]
                                ge, gf1, gf2 = gevs[j], gevs[(j + 1) % 3], gevs[(j + 2) % 3]
                                ga = Sg._new_var()
                                Sg.solver.add_clause([-ga, -ge, -gf1])
                                Sg.solver.add_clause([-ga, -ge, -gf2])
                                Sg.solver.add_clause([-ga, ge, gf1])
                                Sg.solver.add_clause([-ga, ge, gf2])
                                gsat, _ = Sg.solve(assumptions=[ga])
                            if len(stats["deg3_edge_singleton"]["wits"]) < 5:
                                stats["deg3_edge_singleton"]["wits"].append({
                                    "name": nm, "n": n, "m": len(es), "u": u, "slot": j, "glucose_sat": gsat
                                })

            # 3. two_deg2_both_mono (up to 3 adj + 3 nonadj)
            d2_adj = [(u, v) for i, u in enumerate(v2s) for v in v2s[i + 1 :] if v in adj[u]]
            d2_nonadj = [(u, v) for i, u in enumerate(v2s) for v in v2s[i + 1 :] if v not in adj[u]]
            rng.shuffle(d2_adj)
            rng.shuffle(d2_nonadj)
            for key, plist in [("two_deg2_both_mono_adj", d2_adj[:3]), ("two_deg2_both_mono_nonadj", d2_nonadj[:3])]:
                for u, v in plist:
                    stats[key]["q"] += 1
                    ru, bu = S.deg2_mono_vars(u)
                    rv, bv = S.deg2_mono_vars(v)
                    act = S._new_var()
                    S.solver.add_clause([-act, ru, bu])
                    S.solver.add_clause([-act, rv, bv])
                    ok, col = S.solve(assumptions=[act])
                    if ok:
                        assert verify_2lf(n, es, col)[0]
                        stats[key]["sat"] += 1
                    else:
                        stats[key]["unsat"] += 1
                        with IncrementalTwoLF(n, es, "glucose42") as Sg:
                            gru, gbu = Sg.deg2_mono_vars(u)
                            grv, gbv = Sg.deg2_mono_vars(v)
                            ga = Sg._new_var()
                            Sg.solver.add_clause([-ga, gru, gbu])
                            Sg.solver.add_clause([-ga, grv, gbv])
                            gsat, _ = Sg.solve(assumptions=[ga])
                        if len(stats[key]["wits"]) < 5:
                            stats[key]["wits"].append({
                                "name": nm, "n": n, "m": len(es), "pair": [u, v], "glucose_sat": gsat
                            })

        # 4. rev_henneberg2_lift: delete u of deg 3, add non-edge ab if still 2-degenerate and Delta <= 4
        # Check G' = (G - u) + ab admits 2LF lifting to G: deg_{1 - col(ab)}(c) <= 1 in G'.
        tested_rh = 0
        for u in v3s:
            if tested_rh >= 3:
                break
            nbrs = sorted(adj[u])
            for a_i in range(3):
                if tested_rh >= 3:
                    break
                for b_i in range(a_i + 1, 3):
                    a, b = nbrs[a_i], nbrs[b_i]
                    c_v = nbrs[3 - a_i - b_i]
                    if b in adj[a]:
                        continue
                    rn, res_del, mapping = delete_vertices(n, es, {u})
                    ar, br, cr = mapping[a], mapping[b], mapping[c_v]
                    es_prime = normalize_edges(res_del + [(ar, br)])
                    if max(graph_degrees(rn, es_prime)) > 4:
                        continue
                    if not is_2_degenerate(rn, es_prime)[0]:
                        continue
                    tested_rh += 1
                    stats["rev_henneberg2_lift"]["q"] += 1

                    with IncrementalTwoLF(rn, es_prime, "cadical195") as Sp:
                        e_ab_pair = (ar, br) if ar < br else (br, ar)
                        e_ab = Sp.edge_map[e_ab_pair] + 1
                        c_edges = [eidx + 1 for _, eidx in Sp.adj[cr]]
                        dc = len(c_edges)
                        act = Sp._new_var()
                        # Require: if ab=Red (e_ab), then deg_Blue(cr) <= 1 (i.e. at most 1 of c_edges is False,
                        # so for every pair in c_edges at least one is True);
                        # if ab=Blue (-e_ab), then deg_Red(cr) <= 1 (for every pair at least one is False).
                        for x1, x2 in itertools.combinations(c_edges, 2):
                            Sp.solver.add_clause([-act, -e_ab, x1, x2])
                            Sp.solver.add_clause([-act, e_ab, -x1, -x2])
                        ok, col_p = Sp.solve(assumptions=[act])
                        if ok:
                            # Explicitly lift col_p to G and verify 2LF of G!
                            col_map_p = {e: col_p[i] for i, e in enumerate(Sp.edges)}
                            ab_col = col_map_p[e_ab_pair]
                            inv_map = {nv: ov for ov, nv in mapping.items()}
                            es_norm = normalize_edges(es)
                            lifted = []
                            for eu, ev in es_norm:
                                if eu == u or ev == u:
                                    other = ev if eu == u else eu
                                    lifted.append((1 - ab_col) if other == c_v else ab_col)
                                else:
                                    mu, mv = mapping[eu], mapping[ev]
                                    pair = (mu, mv) if mu < mv else (mv, mu)
                                    lifted.append(col_map_p[pair])
                            assert verify_2lf(n, es_norm, lifted)[0], "Henneberg-2 lift check failed!"
                            stats["rev_henneberg2_lift"]["sat"] += 1
                        else:
                            stats["rev_henneberg2_lift"]["unsat"] += 1
                            with IncrementalTwoLF(rn, es_prime, "glucose42") as Sgp:
                                ge_ab = Sgp.edge_map[e_ab_pair] + 1
                                gc_edges = [eidx + 1 for _, eidx in Sgp.adj[cr]]
                                ga = Sgp._new_var()
                                for x1, x2 in itertools.combinations(gc_edges, 2):
                                    Sgp.solver.add_clause([-ga, -ge_ab, x1, x2])
                                    Sgp.solver.add_clause([-ga, ge_ab, -x1, -x2])
                                gsat, _ = Sgp.solve(assumptions=[ga])
                            if len(stats["rev_henneberg2_lift"]["wits"]) < 5:
                                stats["rev_henneberg2_lift"]["wits"].append({
                                    "name": nm, "n": n, "m": len(es), "u": u, "ab": [a, b], "c": c_v,
                                    "deg_Gp_c": dc, "glucose_sat": gsat,
                                })
                    break

    return {"graphs_tested": len(graphs), "invariants": stats}


# ---------------------------------------------------------------------------
# Part 12D: Matroid-Chain Obstruction Check on H123 / Minimized Counterexample
# ---------------------------------------------------------------------------


def solve_matroid_chain_capped(
    n: int,
    edges: list[tuple[int, int]],
    init_col: list[int],
    max_steps: int = 40,
    timeout_s: float = 5.0,
) -> dict:
    cur = tuple(init_col)
    assert is_2forest_acyclic(n, edges, cur)
    d0, _, _ = forest_info(n, edges, cur, 0)
    d1, _, _ = forest_info(n, edges, cur, 1)
    init_phi = excess_phi_2f(n, d0, d1)
    phi = init_phi
    open_steps = cyc_steps = 0
    t0 = time.monotonic()
    for step in range(max_steps):
        if phi == 0:
            return {"status": "CLEARED", "init_phi": init_phi, "phi_rem": 0, "steps": step}
        if time.monotonic() - t0 > timeout_s:
            return {"status": "TIMEOUT", "init_phi": init_phi, "phi_rem": phi, "steps": step}
        mv = find_reducing_single_chain(n, edges, cur, max_len=10, max_expansions=1500, allow_equal=False)
        if mv is not None:
            kind, _, nphi, ncur = mv
            cur = ncur
            phi = nphi
            if kind == "OPEN_PATH":
                open_steps += 1
            else:
                cyc_steps += 1
            continue
        # Bounded plateau check (up to 60 states, len <= 4)
        vis = {cur}
        q = deque([cur])
        improved = None
        while q and len(vis) < 60 and time.monotonic() - t0 <= timeout_s:
            st = q.popleft()
            degs, out_arcs, is_sink = build_exchange_digraph(n, edges, st)
            cands_eq = []
            starts = [e for e, (u, v) in enumerate(edges) if degs[st[e]][u] > 2 or degs[st[e]][v] > 2]

            def dfs_eq(node, path, pset, s0, is_cyc_mode):
                if len(cands_eq) >= 30:
                    return
                if (not is_cyc_mode and is_sink[node]) or (is_cyc_mode and s0 in out_arcs[node]):
                    nc = list(st)
                    nd0 = list(degs[0])
                    nd1 = list(degs[1])
                    for e in path:
                        c = nc[e]
                        nc[e] = 1 - c
                        u, v = edges[e]
                        if c == 0:
                            nd0[u] -= 1; nd0[v] -= 1; nd1[u] += 1; nd1[v] += 1
                        else:
                            nd1[u] -= 1; nd1[v] -= 1; nd0[u] += 1; nd0[v] += 1
                    nphi = excess_phi_2f(n, nd0, nd1)
                    if nphi <= phi and is_2forest_acyclic(n, edges, nc):
                        cands_eq.append((nphi, tuple(nc)))
                if len(path) >= 4:
                    return
                for nxt in out_arcs[node]:
                    if nxt not in pset:
                        dfs_eq(nxt, path + (nxt,), pset | {nxt}, s0, is_cyc_mode)

            for e in starts[:12]:
                dfs_eq(e, (e,), frozenset([e]), e, False)
                dfs_eq(e, (e,), frozenset([e]), e, True)
            for nphi, nst in cands_eq:
                if nphi < phi:
                    improved = (nphi, nst)
                    break
                if nst not in vis:
                    vis.add(nst)
                    q.append(nst)
            if improved is not None:
                break
        if improved is None:
            return {
                "status": "STUCK",
                "init_phi": init_phi,
                "phi_rem": phi,
                "open_steps": open_steps,
                "cyc_steps": cyc_steps,
                "time_s": round(time.monotonic() - t0, 3),
            }
        phi, cur = improved
        open_steps += 1
    return {
        "status": "STEP_CAP_HIT" if phi > 0 else "CLEARED",
        "init_phi": init_phi,
        "phi_rem": phi,
        "open_steps": open_steps,
        "cyc_steps": cyc_steps,
        "time_s": round(time.monotonic() - t0, 3),
    }


def run_part12d(rng: random.Random, e_h123: list[tuple[int, int]], smallest_info: dict) -> dict:
    out = {}
    # Run on H_min first if smaller than H123
    if smallest_info.get("trunc_set") is not None and smallest_info["L_n"] < 123:
        fn, fes, p = make_truncated_fragment(set(smallest_info["trunc_set"]))
        gn, ges = glue_3_copies_with_x0(fn, fes, p)
        ln, les = line_graph(gn, ges)
        eh_min, _ = build_valid_submatching_for_s23(ln, les, 3, rng)
        if eh_min is not None:
            init_min = edmonds_2forest_partition(ln, eh_min)
            out["H_min"] = {
                "desc": smallest_info["desc"],
                "n": ln,
                "m": len(eh_min),
                **solve_matroid_chain_capped(ln, eh_min, init_min, max_steps=60, timeout_s=5.0),
            }
    init_123 = edmonds_2forest_partition(123, e_h123)
    out["H123"] = {
        "n": 123,
        "m": len(e_h123),
        **solve_matroid_chain_capped(123, e_h123, init_123, max_steps=60, timeout_s=5.0),
    }
    return out


def main():
    t0 = time.monotonic()
    rng = random.Random(SEED)
    self_test_helpers(rng)

    part12a, (e_h123, smallest_info) = run_part12a(rng)
    pool_2deg = build_2deg_pool(rng)
    part12b = run_part12b(rng, pool_2deg)
    part12c = run_part12c(rng, pool_2deg)
    part12d = run_part12d(rng, e_h123, smallest_info)

    result = {
        "seed": SEED,
        "elapsed_s": round(time.monotonic() - t0, 3),
        "Part12A": part12a,
        "Part12B": part12b,
        "Part12C": part12c,
        "Part12D": part12d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(result, f, indent=2)

    print("Part 12A Disproof & Minimization:", json.dumps({
        "H123": part12a["H123"],
        "smallest_non_traceable": part12a["smallest_non_traceable"],
        "minimization_summary": [
            (x["name"], x["gn"], x["L_n"], x["traceable_L"], x.get("h_s23_ok"))
            for x in part12a["minimization_trials"]
        ],
        "H204": part12a["H204"],
        "small_laman": part12a["small_laman"],
    }))
    print("Part 12B d2(H)=1 Boundary:", json.dumps(part12b))
    print("Part 12C 2-Degenerate Induction Invariants:", json.dumps(part12c))
    print("Part 12D Matroid Obstruction:", json.dumps(part12d))
    print(f"Saved -> {OUT_PATH} ({result['elapsed_s']}s)")


if __name__ == "__main__":
    main()
