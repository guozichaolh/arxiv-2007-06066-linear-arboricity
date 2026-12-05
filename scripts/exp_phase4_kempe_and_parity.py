import json
import os
import random
import sys
import time
from collections import defaultdict, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, "E:/oma/pylibs")

from exp_phase2_invariants_v3 import add_deg3_slot_vars, graph_degrees
from pysat.card import CardEnc
from pysat.solvers import Cadical195, Glucose42
from sat_2lf import IncrementalTwoLF, is_2_degenerate, normalize_edges, verify_2lf

OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase4_kempe_and_parity.json",
)


# ---------------------------------------------------------------------------
# Graph & coloring utilities
# ---------------------------------------------------------------------------


def is_23_sparse(n: int, edges: list[tuple[int, int]]) -> bool:
    """Exact (2,3)-sparsity check via the (2,3) pebble game."""
    pebbles = [2] * n
    dir_adj = [[] for _ in range(n)]

    def collect(v: int, avoid: set[int]) -> bool:
        parent = {v: None}
        q = deque([v])
        found = None
        while q:
            u = q.popleft()
            if u not in avoid and pebbles[u] > 0:
                found = u
                break
            for w in dir_adj[u]:
                if w not in parent:
                    parent[w] = u
                    q.append(w)
        if found is None:
            return False
        cur = found
        pebbles[found] -= 1
        while parent[cur] is not None:
            p = parent[cur]
            dir_adj[p].remove(cur)
            dir_adj[cur].append(p)
            cur = p
        pebbles[v] += 1
        return True

    for u, v in edges:
        while pebbles[u] < 2:
            if not collect(u, {u, v}):
                return False
        while pebbles[v] < 2:
            if not collect(v, {u, v}):
                return False
        pebbles[u] -= 1
        dir_adj[u].append(v)
    return True


def count_cycles(n: int, edges: list[tuple[int, int]], col: list[int]):
    """Return (num_cycles, list of (color, edge_set, vert_list)) for sub-2-regular col."""
    cycles = []
    for c in (0, 1):
        adj = [[] for _ in range(n)]
        for idx, (u, v) in enumerate(edges):
            if col[idx] == c:
                adj[u].append((v, idx))
                adj[v].append((u, idx))
        vis = [False] * n
        for s in range(n):
            if vis[s] or not adj[s]:
                continue
            comp_v = []
            comp_e = set()
            st = [s]
            vis[s] = True
            while st:
                u = st.pop()
                comp_v.append(u)
                for v, ei in adj[u]:
                    comp_e.add(ei)
                    if not vis[v]:
                        vis[v] = True
                        st.append(v)
            if len(comp_e) == len(comp_v) and len(comp_v) >= 3:
                cycles.append((c, comp_e, comp_v))
    return len(cycles), cycles


def sub2reg_base_clauses(n: int, edges: list[tuple[int, int]]):
    """Return (clauses, m) encoding sub-2-regularity (True=1 Blue, False=0 Red)."""
    m = len(edges)
    clauses = []
    top = m
    for v in range(n):
        inc = [i + 1 for i, (a, b) in enumerate(edges) if a == v or b == v]
        if len(inc) >= 3:
            c1 = CardEnc.atmost(lits=inc, bound=2, top_id=top)
            top = c1.nv
            clauses.extend(c1.clauses)
            c2 = CardEnc.atmost(lits=[-x for x in inc], bound=2, top_id=top)
            top = c2.nv
            clauses.extend(c2.clauses)
    return clauses, m


def sample_sub2reg_with_cycles(n: int, edges: list[tuple[int, int]], limit: int = 80, rng=None):
    clauses, m = sub2reg_base_clauses(n, edges)
    if m == 0:
        return []
    sols = []
    with Cadical195(bootstrap_with=clauses) as sol:
        attempts = 0
        while len(sols) < limit and attempts < limit * 8:
            attempts += 1
            assump = [-1]
            if rng is not None and m >= 4 and attempts > 1:
                picks = rng.sample(range(1, m), min(3, m - 1))
                assump += [i + 1 if rng.randint(0, 1) else -(i + 1) for i in picks]
                if not sol.solve(assumptions=assump):
                    assump = [-1]
                    if not sol.solve(assumptions=assump):
                        break
            else:
                if not sol.solve(assumptions=assump):
                    break
            mod = sol.get_model()
            col = [1 if mod[i] > 0 else 0 for i in range(m)]
            sol.add_clause([-(i + 1) if col[i] else (i + 1) for i in range(m)])
            c0, _ = count_cycles(n, edges, col)
            if c0 > 0:
                sols.append((col, c0))
    return sols


def find_c1_sub2reg(n: int, edges: list[tuple[int, int]], rng: random.Random, num: int = 20):
    """Find sub-2-regular partitions with c0 == 1, prioritizing all-deg-4 cycles."""
    m = len(edges)
    adj = [set() for _ in range(n)]
    eidx = {}
    for i, (u, v) in enumerate(edges):
        adj[u].add(v)
        adj[v].add(u)
        eidx[(min(u, v), max(u, v))] = i
    deg = [len(adj[i]) for i in range(n)]
    cand_cycs = []
    for start in range(n):
        st = [(start, [start])]
        while st:
            u, path = st.pop()
            if len(path) > 7:
                continue
            for v in adj[u]:
                if v == start and len(path) >= 3:
                    ce = tuple(
                        sorted(
                            eidx[(min(path[i], path[(i + 1) % len(path)]), max(path[i], path[(i + 1) % len(path)]))]
                            for i in range(len(path))
                        )
                    )
                    all4 = all(deg[x] == 4 for x in path)
                    cand_cycs.append((all4, len(path), ce))
                elif v > start and v not in path and len(path) < 7:
                    st.append((v, path + [v]))
    seen = set()
    cycs = []
    for all4, ln, ce in cand_cycs:
        if ce not in seen:
            seen.add(ce)
            cycs.append((all4, ln, ce))
    rng.shuffle(cycs)
    cycs.sort(key=lambda x: (not x[0], x[1]))

    clauses, _ = sub2reg_base_clauses(n, edges)
    found = []
    for all4, ln, ce in cycs:
        if len(found) >= num:
            break
        ce_set = set(ce)
        assump = [-(e + 1) for e in ce]
        with Cadical195(bootstrap_with=clauses) as sol:
            for _ in range(60):
                if not sol.solve(assumptions=assump):
                    break
                mod = sol.get_model()
                col = [1 if mod[i] > 0 else 0 for i in range(m)]
                c0, clist = count_cycles(n, edges, col)
                if c0 == 1:
                    found.append((col, all4, ln, ce_set))
                    break
                for cc, cedges, _ in clist:
                    if cedges != ce_set:
                        sol.add_clause([-(e + 1) if cc == 1 else (e + 1) for e in cedges])
    return found


def decode_graph6(s: str) -> tuple[int, list[tuple[int, int]]]:
    bs = [ord(c) - 63 for c in s]
    n = bs[0]
    bits = []
    for b in bs[1:]:
        for k in range(5, -1, -1):
            bits.append((b >> k) & 1)
    edges = []
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                edges.append((i, j))
            idx += 1
    return n, normalize_edges(edges)


def add_block(edges: list[tuple[int, int]], base: int, block_edges: list[tuple[int, int]], hub: int, attach: int = 0):
    for u, v in block_edges:
        edges.append((base + u, base + v))
    edges.append((hub, base + attach))


# Canonical 1-port gadgets (bridge attaches to local vertex 0)
M6_EDGES = [(5, 1), (5, 2), (5, 3), (1, 2), (1, 3), (2, 4), (3, 4), (4, 0), (1, 0)]
P7_EDGES = [(6, 3), (6, 4), (6, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 0), (5, 0)]


def add_V3_matching_constraints(S: IncrementalTwoLF, slots: dict[int, int], pairs: list[tuple[int, int]], mode: str):
    """Add pairwise deg-3 slot constraints: 'same' forbids equal slots; 'opp' forbids opposite slots."""
    for u, v in pairs:
        su, sw = slots[u], slots[v]
        if mode == "same":
            S.solver.add_clause([su, sw])
            S.solver.add_clause([-su, -sw])
        elif mode == "opp":
            S.solver.add_clause([su, -sw])
            S.solver.add_clause([-su, sw])
        else:
            raise ValueError(mode)


def solve_with_pairs(
    n: int,
    edges: list[tuple[int, int]],
    pairs_same: list[tuple[int, int]],
    pairs_opp: list[tuple[int, int]],
    pairs_v2_both: list[tuple[int, int]],
    extra_fn=None,
    solver_name: str = "cadical195",
):
    with IncrementalTwoLF(n, edges, solver_name=solver_name) as S:
        slots = add_deg3_slot_vars(S, n, edges)
        add_V3_matching_constraints(S, slots, pairs_same, "same")
        add_V3_matching_constraints(S, slots, pairs_opp, "opp")
        if pairs_v2_both:
            act = S._new_var()
            for u, v in pairs_v2_both:
                S.add_pair_forbid(u, v, "both", act)
            assump = [act]
        else:
            assump = []
        if extra_fn is not None:
            assump.extend(extra_fn(S, slots))
        return S.solve(assumptions=assump)


# ---------------------------------------------------------------------------
# Part 1: Cross-solver parity refutations of V3-matching invariants
# ---------------------------------------------------------------------------


def run_part1_parity_refutations() -> dict:
    # 1A. Verify exact 1-port behavior of m6 (inverter) and p7 (identity)
    # Attach gadget at vertex 1 of triangle (0, 1, 2) where edge (0,2) missing? Simpler: hub vertex 0 gets 1 bridge to gadget + 2 free stub edges!
    # Attach gadget at hub=0 with external stub deg-1 neighbors 1, 2 -> total deg(0)=3 (V3)!
    # For m6 (n=9: hub=0, leaves=1,2, m6=3..8, bridge=(0,3)): V3={0, 3,5,6,7,8}, V4={4}
    # For p7 (n=10: hub=0, leaves=1,2, p7=3..9, bridge=(0,3)): V3={0, 3..9}
    def test_1port(name, block_edges, b_len, local_same, local_opp):
        n_g = 3 + b_len
        edges = [(0, 1), (0, 2)]
        add_block(edges, 3, block_edges, 0, 0)
        edges = normalize_edges(edges)
        assert is_2_degenerate(n_g, edges)[0]
        rel = set()
        for solver_name in ("cadical195", "glucose42"):
            with IncrementalTwoLF(n_g, edges, solver_name=solver_name) as S:
                slots = add_deg3_slot_vars(S, n_g, edges)
                add_V3_matching_constraints(S, slots, [(3 + u, 3 + v) for u, v in local_same], "same")
                add_V3_matching_constraints(S, slots, [(3 + u, 3 + v) for u, v in local_opp], "opp")
                be = S.edge_map[(0, 3)] + 1
                sh = slots[0]  # True <=> deg_R(0)=1 (h_slot=B saturated), False <=> deg_R(0)=2 (h_slot=R saturated)
                # Test (bridge=0(R)/1(B), sh=True(B_sat)/False(R_sat)) PLUS pair (0,3) effect
                obs = {}
                for b_red in (True, False):
                    for sh_b_sat in (True, False):
                        sat, _ = S.solve(assumptions=[be if b_red else -be, sh if sh_b_sat else -sh])
                        obs[("R" if b_red else "B", "B_sat" if sh_b_sat else "R_sat")] = sat
                # Also test root slot at vertex 3 vs bridge color
                sr = slots[3]
                obs_root = {}
                for b_red in (True, False):
                    for sr_b_sat in (True, False):
                        sat, _ = S.solve(assumptions=[be if b_red else -be, sr if sr_b_sat else -sr])
                        obs_root[("R" if b_red else "B", "R_open" if sr_b_sat else "B_open")] = sat
                rel.add((tuple(sorted(obs_root.items())), tuple(sorted(obs.items()))))
        assert len(rel) == 1
        obs_root_t, obs_t = next(iter(rel))
        return {
            "n": n_g,
            "m": len(edges),
            "root_vs_bridge": {str(k): v for k, v in obs_root_t},
        }

    port_m6_2same = test_1port("m6_2same", M6_EDGES, 6, [(2, 3), (4, 5)], [])
    port_m6_1same1opp = test_1port("m6_1same1opp", M6_EDGES, 6, [(2, 3)], [(4, 5)])
    port_p7_3same = test_1port("p7_3same", P7_EDGES, 7, [(1, 2), (3, 4), (5, 6)], [])
    # Verify exact parity signatures on root (deg_R(root) mod 2 vs bridge=R):
    # Note: sr=True <=> deg_R(root)=1 (odd, R_open); sr=False <=> deg_R(root)=2 (even, B_open).
    assert port_m6_2same["root_vs_bridge"]["('R', 'B_open')"] is False
    assert port_m6_2same["root_vs_bridge"]["('R', 'R_open')"] is True
    assert port_m6_1same1opp["root_vs_bridge"]["('R', 'B_open')"] is True
    assert port_m6_1same1opp["root_vs_bridge"]["('R', 'R_open')"] is False
    assert port_p7_3same["root_vs_bridge"]["('R', 'B_open')"] is True
    assert port_p7_3same["root_vs_bridge"]["('R', 'R_open')"] is False

    # 1B. G_15a (15v, 23e): triangle (0,1,2) + m6 at 0 + m6 at 1, all 6 pairs pure V3 same
    g15a = [(0, 1), (1, 2), (0, 2)]
    add_block(g15a, 3, M6_EDGES, 0, 0)
    add_block(g15a, 9, M6_EDGES, 1, 0)
    g15a = normalize_edges(g15a)
    assert is_2_degenerate(15, g15a)[0]
    degs15a = graph_degrees(15, g15a)
    assert max(degs15a) <= 4
    pairs_15a = [(5, 6), (7, 8), (11, 12), (13, 14), (0, 3), (1, 9)]
    assert all(degs15a[u] == 3 and degs15a[v] == 3 for u, v in pairs_15a)

    g15a_res = {}
    for solver_name in ("cadical195", "glucose42"):
        def _bi(S, _):
            r2, b2 = S.deg2_mono_vars(2)
            return [-r2, -b2]
        def _rr(S, _):
            r2, _ = S.deg2_mono_vars(2)
            return [r2]
        def _bb(S, _):
            _, b2 = S.deg2_mono_vars(2)
            return [b2]
        sat_bi, _ = solve_with_pairs(15, g15a, pairs_15a, [], [], _bi, solver_name)
        sat_rr, col_rr = solve_with_pairs(15, g15a, pairs_15a, [], [], _rr, solver_name)
        sat_bb, col_bb = solve_with_pairs(15, g15a, pairs_15a, [], [], _bb, solver_name)
        assert not sat_bi and sat_rr and sat_bb
        assert verify_2lf(15, g15a, col_rr)[0] and verify_2lf(15, g15a, col_bb)[0]
        g15a_res[solver_name] = {"bichrom": sat_bi, "RR": sat_rr, "BB": sat_bb}

    # 1C. 2xG_15a (30v, 46e): disjoint copy of G_15a + same on V3 + both on V2 {2, 17}
    g30 = normalize_edges(g15a + [(u + 15, v + 15) for u, v in g15a])
    assert is_2_degenerate(30, g30)[0]
    degs30 = graph_degrees(30, g30)
    assert max(degs30) <= 4
    pairs_30_v3 = pairs_15a + [(u + 15, v + 15) for u, v in pairs_15a]
    pairs_30_v2_both = [(2, 17)]
    assert all(degs30[u] == 3 and degs30[v] == 3 for u, v in pairs_30_v3)
    assert degs30[2] == 2 and degs30[17] == 2

    res_2xg15a = {}
    for solver_name in ("cadical195", "glucose42"):
        sat_plain, _ = solve_with_pairs(30, g30, pairs_30_v3, [], [], None, solver_name)
        sat_both, _ = solve_with_pairs(30, g30, pairs_30_v3, [], pairs_30_v2_both, None, solver_name)
        assert sat_plain is True and sat_both is False
        res_2xg15a[solver_name] = {"v3_same_only_sat": sat_plain, "both_v2_same_v3_sat": sat_both}

    # 1D. C3_001 (21v, 33e): triangle (0,1,2) + m6 at 0, m6 at 0, m6 at 1 (6 same + 2 opp on V3)
    c3_001 = [(0, 1), (1, 2), (0, 2)]
    add_block(c3_001, 3, M6_EDGES, 0, 0)
    add_block(c3_001, 9, M6_EDGES, 0, 0)
    add_block(c3_001, 15, M6_EDGES, 1, 0)
    c3_001 = normalize_edges(c3_001)
    assert is_2_degenerate(21, c3_001)[0]
    degs_c3 = graph_degrees(21, c3_001)
    assert max(degs_c3) <= 4
    c3_same = [(5, 6), (11, 12), (13, 14), (17, 18), (3, 9), (1, 15)]
    c3_opp = [(7, 8), (19, 20)]
    assert all(degs_c3[u] == 3 and degs_c3[v] == 3 for u, v in c3_same + c3_opp)

    res_c3_001 = {}
    for solver_name in ("cadical195", "glucose42"):
        sat_c3, _ = solve_with_pairs(21, c3_001, c3_same, c3_opp, [], None, solver_name)
        assert sat_c3 is False
        res_c3_001[solver_name] = {"u_signed_sat": sat_c3}

    # 1E. G_23 (23v, 35e): triangle (0,1,2) + p7 at 0 + m6 at 0 + p7 at 1 (ALL 10 pairs pure V3xV3 same!)
    g23 = [(0, 1), (1, 2), (0, 2)]
    add_block(g23, 3, P7_EDGES, 0, 0)
    add_block(g23, 10, M6_EDGES, 0, 0)
    add_block(g23, 16, P7_EDGES, 1, 0)
    g23 = normalize_edges(g23)
    assert is_2_degenerate(23, g23)[0]
    degs23 = graph_degrees(23, g23)
    assert max(degs23) <= 4
    g23_same = [(4, 5), (6, 7), (8, 9), (12, 13), (14, 15), (17, 18), (19, 20), (21, 22), (3, 10), (1, 16)]
    assert len(g23_same) == 10 and len(set(sum(g23_same, ()))) == 20
    assert all(degs23[u] == 3 and degs23[v] == 3 for u, v in g23_same)

    res_g23 = {}
    for solver_name in ("cadical195", "glucose42"):
        sat_23, _ = solve_with_pairs(23, g23, g23_same, [], [], None, solver_name)
        assert sat_23 is False
        res_g23[solver_name] = {"u_same_v3_only_sat": sat_23}

    return {
        "gadgets_1port": {
            "m6_2same": port_m6_2same,
            "m6_1same1opp": port_m6_1same1opp,
            "p7_3same": port_p7_3same,
        },
        "G_15a": {"n": 15, "m": len(g15a), "degs": degs15a, "pairs_v3": pairs_15a, "solvers": g15a_res},
        "2xG_15a": {
            "n": 30,
            "m": len(g30),
            "refutes": ["DiffSlot_matching_T_plus_IS", "both_v2_same_v3"],
            "pairs_v3_count": len(pairs_30_v3),
            "pairs_v2_both": pairs_30_v2_both,
            "solvers": res_2xg15a,
        },
        "C3_001": {
            "n": 21,
            "m": len(c3_001),
            "refutes": ["U_signed"],
            "pairs_same": c3_same,
            "pairs_opp": c3_opp,
            "solvers": res_c3_001,
        },
        "G_23": {
            "n": 23,
            "m": len(g23),
            "refutes": ["U_same", "DiffSlot_matching_T_only"],
            "pairs_same": g23_same,
            "solvers": res_g23,
        },
        "graphs": {"g15a": g15a, "g23": g23},
    }


# ---------------------------------------------------------------------------
# Kempe cycle-breaking and I1-Kempe helpers
# ---------------------------------------------------------------------------


def find_reducing_flip(n: int, edges: list[tuple[int, int]], col: list[int], max_len: int = 34, max_checks: int = 40000):
    c0, cycs = count_cycles(n, edges, col)
    if c0 == 0:
        return ("ZERO", 0, 0), None
    adj = [[[], []] for _ in range(n)]
    deg = [[0, 0] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        c = col[i]
        adj[u][c].append((v, i))
        adj[v][c].append((u, i))
        deg[u][c] += 1
        deg[v][c] += 1
    cyc_edges = set()
    for _, ce, _ in cycs:
        cyc_edges |= ce

    def check(elist):
        nc = col[:]
        for e in elist:
            nc[e] ^= 1
        return count_cycles(n, edges, nc)[0] < c0

    # Try allow_trail=False (simple alternating paths/cycles), then allow_trail=True
    for allow_trail in (False, True):
        checked = 0
        starts = [(s, cf) for s in range(n) for cf in (0, 1) if deg[s][1 - cf] <= 1 and adj[s][cf]]
        # Short BFS (length <= 9) for OPEN simple paths
        if not allow_trail:
            q = deque()
            for s, cf in starts:
                q.append((s, cf, [], frozenset(), frozenset([s]), False, s, cf))
            while q and checked < max_checks:
                u, nc, elist, ue, vv, hit, s, cf = q.popleft()
                for v, ei in adj[u][nc]:
                    if ei in ue or v in vv:
                        continue
                    nel = elist + [ei]
                    nhit = hit or (ei in cyc_edges)
                    if deg[v][1 - nc] <= 1 and nhit:
                        checked += 1
                        if check(nel):
                            inter = sum(1 for e in nel if e in cyc_edges)
                            return ("OPEN", len(nel), inter), nel
                    if len(nel) < 9:
                        q.append((v, 1 - nc, nel, ue | {ei}, vv | {v}, nhit, s, cf))
        # DFS for longer OPEN paths and CLOSED_SLACK trails
        for s, cf in starts:
            stack = [(s, cf, [], set(), {s: 1}, False)]
            while stack and checked < max_checks:
                u, nc, elist, ue, vv, hit = stack.pop()
                for v, ei in adj[u][nc]:
                    if ei in ue:
                        continue
                    if not allow_trail and v in vv:
                        continue
                    if allow_trail and vv.get(v, 0) >= 2:
                        continue
                    nel = elist + [ei]
                    nhit = hit or (ei in cyc_edges)
                    can_stop = False
                    kind = "OPEN"
                    if v != s:
                        if deg[v][1 - nc] <= 1:
                            can_stop = True
                    else:
                        if nc != cf or deg[s][1 - cf] == 0:
                            can_stop = True
                            kind = "CLOSED_SLACK"
                    if can_stop and nhit:
                        checked += 1
                        if check(nel):
                            tag = ("TRAIL_" + kind) if allow_trail else kind
                            return (tag, len(nel), sum(1 for e in nel if e in cyc_edges)), nel
                    if len(nel) < max_len:
                        nvv = dict(vv)
                        nvv[v] = nvv.get(v, 0) + 1
                        stack.append((v, 1 - nc, nel, ue | {ei}, nvv, nhit))
        # CLOSED even alternating cycles/trails through a cycle edge
        for ce in cyc_edges:
            u0, v0 = edges[ce]
            c0e = col[ce]
            stack = [(v0, 1 - c0e, [ce], {ce}, {u0: 1, v0: 1})]
            while stack and checked < max_checks * 2:
                u, nc, elist, ue, vv = stack.pop()
                for v, ei in adj[u][nc]:
                    if ei in ue:
                        continue
                    if v == u0 and nc == 1 - c0e:
                        checked += 1
                        nel = elist + [ei]
                        if check(nel):
                            tag = "TRAIL_CLOSED" if allow_trail else "CLOSED"
                            return (tag, len(nel), sum(1 for e in nel if e in cyc_edges)), nel
                    if not allow_trail and v in vv:
                        continue
                    if allow_trail and vv.get(v, 0) >= 2:
                        continue
                    if len(elist) < max_len - 1:
                        nvv = dict(vv)
                        nvv[v] = nvv.get(v, 0) + 1
                        stack.append((v, 1 - nc, elist + [ei], ue | {ei}, nvv))
    return ("STUCK", 0, 0), None


def build_named_benchmarks(g15a: list[tuple[int, int]], g23: list[tuple[int, int]]):
    benchmarks = []
    benchmarks.append(("G8", 8, normalize_edges([(0,1),(0,6),(0,7),(1,6),(1,7),(2,3),(2,4),(2,5),(3,4),(3,5),(0,3),(1,2)])))
    for g6 in ["G?rfeg", "I?Bed" + chr(96) + "gx?", "I?BcrbgZ?"]:
        n, e = decode_graph6(g6)
        benchmarks.append((g6, n, e))
    benchmarks.append(("hkvst_8v", 8, normalize_edges([(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(2,4),(2,5),(3,6),(3,7),(5,6),(5,7)])))
    benchmarks.append(("G_15a", 15, g15a))
    benchmarks.append(("G_23", 23, g23))

    e_k5tc4 = []
    for i in range(5):
        a, b, t1, t2 = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        e_k5tc4 += [(a, t1), (b, t1), (a, t2), (b, t2)]
    hu = [0] * 10
    for i in range(5):
        for j in range(i + 1, 5):
            hi = 2 * i if hu[2 * i] < 2 else 2 * i + 1
            hj = 2 * j if hu[2 * j] < 2 else 2 * j + 1
            hu[hi] += 1
            hu[hj] += 1
            e_k5tc4.append((4 * i + (hi % 2), 4 * j + (hj % 2)))
    benchmarks.append(("K5_TwinC4", 20, normalize_edges(e_k5tc4)))

    oct_edges = [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)]
    e_oct = []
    for i in range(6):
        a, b, t1, t2 = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        e_oct += [(a, t1), (b, t1), (a, t2), (b, t2)]
    hu = [0] * 12
    for u, v in oct_edges:
        hi = 2 * u if hu[2 * u] < 2 else 2 * u + 1
        hj = 2 * v if hu[2 * v] < 2 else 2 * v + 1
        hu[hi] += 1
        hu[hj] += 1
        e_oct.append((4 * u + (hi % 2), 4 * v + (hj % 2)))
    benchmarks.append(("Oct_TwinC4", 24, normalize_edges(e_oct)))

    for k in (4, 5):
        eg = []
        for r in range(k):
            for c in range(k):
                if r + 1 < k:
                    eg.append((r * k + c, (r + 1) * k + c))
                if c + 1 < k:
                    eg.append((r * k + c, r * k + c + 1))
        benchmarks.append((f"grid_{k}x{k}", k * k, normalize_edges(eg)))

    for nm, n, es in benchmarks:
        assert is_2_degenerate(n, es)[0], f"{nm} not 2-degenerate"
        assert max(graph_degrees(n, es)) <= 4, f"{nm} Delta > 4"
    return benchmarks


def gen_tight_2deg(n: int, rng: random.Random):
    edges = [(0, 1), (1, 2), (0, 2)]
    deg = [2, 2, 2]
    for v in range(3, n):
        cands = [u for u in range(v) if deg[u] < 4]
        if len(cands) < 2:
            break
        cands.sort(key=lambda u: (u, rng.random()))
        u, w = rng.sample(cands[: min(len(cands), 4)], 2)
        edges.append((u, v))
        edges.append((w, v))
        deg[u] += 1
        deg[w] += 1
        deg.append(2)
    return len(deg), normalize_edges(edges)


def run_part2_global_kempe(benchmarks) -> dict:
    rng = random.Random(777)
    bench_results = {}
    for nm, n, es in benchmarks:
        sols = sample_sub2reg_with_cycles(n, es, limit=80 if n <= 10 else 40, rng=rng)
        kinds = defaultdict(int)
        max_len = 0
        stuck = 0
        for col, _ in sols:
            (k, ln, _), _ = find_reducing_flip(n, es, col)
            kinds[k] += 1
            if ln > max_len:
                max_len = ln
            if k == "STUCK":
                stuck += 1
        assert stuck == 0, f"Unexpected STUCK on {nm}"
        c1_sols = find_c1_sub2reg(n, es, rng, num=15)
        c1_kinds = defaultdict(int)
        c1_all4 = 0
        for col, all4, _, _ in c1_sols:
            if all4:
                c1_all4 += 1
            (k, _, _), _ = find_reducing_flip(n, es, col)
            c1_kinds[k] += 1
            assert k != "STUCK"
        bench_results[nm] = {
            "n": n,
            "m": len(es),
            "tested": len(sols),
            "kinds": dict(kinds),
            "max_len": max_len,
            "stuck": stuck,
            "c1_tested": len(c1_sols),
            "c1_all4": c1_all4,
            "c1_kinds": dict(c1_kinds),
        }

    tight_results = {}
    for idx in range(5):
        n, es = gen_tight_2deg(16, rng)
        assert is_2_degenerate(n, es)[0] and max(graph_degrees(n, es)) <= 4
        c1_sols = find_c1_sub2reg(n, es, rng, num=15)
        kinds = defaultdict(int)
        all4_c = 0
        for col, all4, _, _ in c1_sols:
            if all4:
                all4_c += 1
            (k, _, _), _ = find_reducing_flip(n, es, col)
            kinds[k] += 1
            assert k != "STUCK"
        tight_results[f"tight16_{idx}"] = {
            "n": n,
            "m": len(es),
            "c1_tested": len(c1_sols),
            "all4": all4_c,
            "kinds": dict(kinds),
        }

    # Negative controls (known la=3 or non-2-deg)
    neg_controls = {}
    neg_defs = [
        ("K5-e", 5, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4)]),
        ("K5_sub1", 6, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,5),(4,5)]),
        ("K4,4-e", 8, [(i, 4 + j) for i in range(4) for j in range(4) if not (i == 3 and j == 3)]),
        ("K4,4_sub1", 9, [(i, 4 + j) for i in range(4) for j in range(4) if not (i == 3 and j == 3)] + [(3, 8), (7, 8)]),
    ]
    for nm, n, es in neg_defs:
        es = normalize_edges(es)
        assert not is_2_degenerate(n, es)[0]
        sols = sample_sub2reg_with_cycles(n, es, limit=60)
        kinds = defaultdict(int)
        for col, _ in sols:
            (k, _, _), _ = find_reducing_flip(n, es, col)
            kinds[k] += 1
        assert kinds["STUCK"] > 0, f"Expected negative control {nm} to produce STUCK"
        neg_controls[nm] = {"n": n, "m": len(es), "tested": len(sols), "kinds": dict(kinds)}

    # 200 diverse random 2-degenerate graphs
    rng2 = random.Random(999)
    div_stats = defaultdict(int)
    div_tested = 0
    div_max_len = 0
    for g_idx in range(200):
        mode = g_idx % 4
        if mode == 0:
            n = rng2.randint(8, 14)
            edges = [(0, 1), (1, 2), (0, 2)]
            deg = [2, 2, 2]
            for v in range(3, n):
                cands = [u for u in range(v) if deg[u] < 4]
                if len(cands) < 2:
                    break
                u, w = rng2.sample(cands, 2)
                edges += [(u, v), (w, v)]
                deg[u] += 1
                deg[w] += 1
                deg.append(2)
            n = len(deg)
        elif mode == 1:
            n = rng2.randint(10, 15)
            edges = [(0, 1), (1, 2), (0, 2)]
            deg = [2, 2, 2]
            for v in range(3, n):
                cands = [u for u in range(v) if deg[u] < 4]
                if len(cands) < 2:
                    break
                u, w = rng2.sample(cands, 2)
                edges += [(u, v), (w, v)]
                deg[u] += 1
                deg[w] += 1
                deg.append(2)
            n = len(deg)
            for _ in range(rng2.randint(1, 3)):
                rc = [i for i, (u, v) in enumerate(edges) if deg[u] >= 3 and deg[v] >= 3]
                if not rc:
                    break
                u, v = edges.pop(rng2.choice(rc))
                deg[u] -= 1
                deg[v] -= 1
        elif mode == 2:
            n = rng2.randint(9, 15)
            edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
            deg = [2, 2, 2, 2]
            for v in range(4, n):
                cands = [u for u in range(v) if deg[u] < 4]
                if len(cands) < 2:
                    break
                u, w = rng2.sample(cands, 2)
                edges += [(u, v), (w, v)]
                deg[u] += 1
                deg[w] += 1
                deg.append(2)
            n = len(deg)
        else:
            def mk_blk(sz):
                e = [(0, 1), (1, 2), (0, 2)]
                d = [2, 2, 2]
                for v in range(3, sz):
                    c = [u for u in range(v) if d[u] < 4]
                    if len(c) < 2:
                        break
                    u, w = rng2.sample(c, 2)
                    e += [(u, v), (w, v)]
                    d[u] += 1
                    d[w] += 1
                    d.append(2)
                return len(d), e, d

            while True:
                n1, e1, d1 = mk_blk(rng2.randint(5, 8))
                n2, e2, d2 = mk_blk(rng2.randint(5, 8))
                cand_edges = e1 + [(u + n1, v + n1) for u, v in e2]
                deg = d1 + d2
                c1 = [u for u in range(n1) if deg[u] < 4]
                c2 = [u + n1 for u in range(n2) if deg[u + n1] < 4]
                rng2.shuffle(c1)
                rng2.shuffle(c2)
                k_bridge = min(2, len(c1), len(c2))
                for u, v in zip(c1[:k_bridge], c2[:k_bridge]):
                    cand_edges.append((u, v))
                    deg[u] += 1
                    deg[v] += 1
                n = n1 + n2
                cand_edges = normalize_edges(cand_edges)
                if is_2_degenerate(n, cand_edges)[0] and max(deg) <= 4:
                    edges = cand_edges
                    break

        edges = normalize_edges(edges)
        assert is_2_degenerate(n, edges)[0] and max(graph_degrees(n, edges)) <= 4
        sols = sample_sub2reg_with_cycles(n, edges, limit=10, rng=rng2)
        for col, _ in sols:
            div_tested += 1
            (k, ln, _), _ = find_reducing_flip(n, edges, col)
            div_stats[k] += 1
            if ln > div_max_len:
                div_max_len = ln
            assert k != "STUCK"

    # Reproduce exact CLOSED-only witnesses (seed=123, rnd_11 and rnd_37)
    rng123 = random.Random(123)
    closed_witnesses = []
    for t in range(40):
        n = rng123.randint(9, 13)
        edges = [(0, 1), (1, 2), (0, 2)]
        deg = [2, 2, 2]
        for v in range(3, n):
            cands = [u for u in range(v) if deg[u] < 4]
            if len(cands) < 2:
                break
            u, w = rng123.sample(cands, 2)
            edges += [(u, v), (w, v)]
            deg[u] += 1
            deg[w] += 1
            deg.append(2)
        edges = normalize_edges(edges)
        n = len(deg)
        clauses, m = sub2reg_base_clauses(n, edges)
        with Cadical195(bootstrap_with=clauses) as sol:
            cnt = 0
            while cnt < 30 and sol.solve(assumptions=[-1]):
                mod = sol.get_model()
                col = [1 if mod[i] > 0 else 0 for i in range(m)]
                sol.add_clause([-(i + 1) if col[i] else (i + 1) for i in range(m)])
                c0, cycs = count_cycles(n, edges, col)
                if c0 == 0:
                    continue
                cnt += 1
                if t in (11, 37):
                    (k, ln, ce_cnt), el = find_reducing_flip(n, edges, col)
                    if k == "CLOSED":
                        closed_witnesses.append({
                            "name": f"rnd_{t}_sample_{cnt}",
                            "n": n,
                            "m": m,
                            "edges": edges,
                            "col": col,
                            "c0": c0,
                            "cycles": [(c, sorted(ce), cv) for c, ce, cv in cycs],
                            "flip_edges": [edges[e] for e in el],
                            "flip_len": ln,
                            "cyc_edge_overlap": ce_cnt,
                        })
    assert len(closed_witnesses) >= 2

    return {
        "benchmarks": bench_results,
        "tight16": tight_results,
        "negative_controls": neg_controls,
        "random_200_diverse": {
            "graphs": 200,
            "colorings_tested": div_tested,
            "kinds": dict(div_stats),
            "max_len": div_max_len,
            "stuck": div_stats["STUCK"],
        },
        "closed_witnesses": closed_witnesses,
    }


# ---------------------------------------------------------------------------
# Part 3: I1-Kempe Single-Trail Reconfiguration Benchmark
# ---------------------------------------------------------------------------


def has_bichrom_flip_from_v(n: int, edges: list[tuple[int, int]], col: list[int], v_target: int, allow_trail: bool = False, max_len: int = 44, max_checks: int = 80000):
    adj = [[[], []] for _ in range(n)]
    deg = [[0, 0] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        c = col[i]
        adj[u][c].append((v, i))
        adj[v][c].append((u, i))
        deg[u][c] += 1
        deg[v][c] += 1
    assert deg[v_target][0] + deg[v_target][1] == 2
    cm = 0 if deg[v_target][0] == 2 else 1
    checked = 0
    if not allow_trail:
        q = deque([(v_target, cm, [], frozenset(), frozenset([v_target]))])
        while q and checked < max_checks:
            u, nc, elist, ue, vv = q.popleft()
            for w, ei in adj[u][nc]:
                if ei in ue or w == v_target or w in vv:
                    continue
                nel = elist + [ei]
                if deg[w][1 - nc] <= 1:
                    checked += 1
                    ncol = col[:]
                    for e in nel:
                        ncol[e] ^= 1
                    if count_cycles(n, edges, ncol)[0] == 0:
                        return True, len(nel), nel
                if len(nel) < 9:
                    q.append((w, 1 - nc, nel, ue | {ei}, vv | {w}))
    depth_caps = [d for d in (12, 20, 28, 36, max_len) if d <= max_len]
    if not depth_caps or depth_caps[-1] < max_len:
        depth_caps.append(max_len)
    for dcap in depth_caps:
        stack = [(v_target, cm, [], set(), {v_target: 1})]
        while stack and checked < max_checks:
            u, nc, elist, ue, vv = stack.pop()
            for w, ei in adj[u][nc]:
                if ei in ue or w == v_target:
                    continue
                if not allow_trail and w in vv:
                    continue
                if allow_trail and vv.get(w, 0) >= 2:
                    continue
                nel = elist + [ei]
                if deg[w][1 - nc] <= 1:
                    checked += 1
                    ncol = col[:]
                    for e in nel:
                        ncol[e] ^= 1
                    if count_cycles(n, edges, ncol)[0] == 0:
                        return True, len(nel), nel
                if len(nel) < dcap:
                    nvv = dict(vv)
                    nvv[w] = nvv.get(w, 0) + 1
                    stack.append((w, 1 - nc, nel, ue | {ei}, nvv))
    return False, checked, None


def run_part3_i1_kempe(benchmarks) -> dict:
    e_k5tc4 = [e for nm, _, e in benchmarks if nm == "K5_TwinC4"][0]
    e_k5_red = normalize_edges(
        [(u if u < 2 else u - 2, v if v < 2 else v - 2) for u, v in e_k5tc4 if u not in (2, 3) and v not in (2, 3)]
    )
    i1_suite = list(benchmarks) + [("K5_TwinC4_minus_twins", 18, e_k5_red)]

    bench_res = {}
    for nm, n, es in i1_suite:
        assert is_2_degenerate(n, es)[0] and max(graph_degrees(n, es)) <= 4
        degs = graph_degrees(n, es)
        v2s = [v for v, d in enumerate(degs) if d == 2]
        clauses, m = sub2reg_base_clauses(n, es)
        tested = 0
        fail_s = 0
        fail_t = 0
        max_l = 0
        limit_per_v = 15 if len(v2s) <= 5 else 8
        for vt in v2s:
            vinc = [i for i, (a, b) in enumerate(es) if a == vt or b == vt]
            with Cadical195(bootstrap_with=clauses + [[-(vinc[0] + 1)], [-(vinc[1] + 1)]]) as sol:
                cnt = 0
                for _ in range(limit_per_v * 6):
                    if cnt >= limit_per_v:
                        break
                    if not sol.solve():
                        break
                    mod = sol.get_model()
                    col = [1 if mod[i] > 0 else 0 for i in range(m)]
                    c0, cycs = count_cycles(n, es, col)
                    if c0 > 0:
                        for cc, ce, _ in cycs:
                            sol.add_clause([-(e + 1) if cc == 1 else (e + 1) for e in ce])
                        continue
                    sol.add_clause([-(i + 1) if col[i] else (i + 1) for i in range(m)])
                    cnt += 1
                    tested += 1
                    ok, ln, _ = has_bichrom_flip_from_v(n, es, col, vt, allow_trail=False)
                    if ok:
                        max_l = max(max_l, ln)
                    else:
                        fail_s += 1
                        ok2, ln2, _ = has_bichrom_flip_from_v(n, es, col, vt, allow_trail=True)
                        if not ok2:
                            fail_t += 1
                        else:
                            max_l = max(max_l, ln2)
        assert fail_t == 0
        bench_res[nm] = {"tested": tested, "fail_simple": fail_s, "fail_trail": fail_t, "max_len": max_l}

    # 200 random hard deg-4-neighbor instances
    rng = random.Random(424242)
    h_tested = 0
    h_fail_s = 0
    h_fail_t = 0
    h_max_l = 0
    for g_idx in range(200):
        n = rng.randint(10, 18)
        edges = [(0, 1), (1, 2), (0, 2)] if g_idx % 2 == 0 else [(0, 1), (1, 2), (2, 3), (3, 0)]
        deg = [2] * len(edges)
        for v in range(len(deg), n):
            cands = [u for u in range(v) if deg[u] < 4]
            if len(cands) < 2:
                break
            cands.sort(key=lambda u: (-deg[u], rng.random()))
            u, w = rng.sample(cands[: min(len(cands), 4)], 2)
            edges += [(u, v), (w, v)]
            deg[u] += 1
            deg[w] += 1
            deg.append(2)
        edges = normalize_edges(edges)
        n = len(deg)
        assert is_2_degenerate(n, edges)[0] and max(deg) <= 4
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        hard_v2 = [v for v in range(n) if deg[v] == 2 and all(deg[u] == 4 for u in adj[v])]
        if not hard_v2:
            continue
        vt = rng.choice(hard_v2)
        vinc = [i for i, (a, b) in enumerate(edges) if a == vt or b == vt]
        clauses, m = sub2reg_base_clauses(n, edges)
        with Cadical195(bootstrap_with=clauses + [[-(vinc[0] + 1)], [-(vinc[1] + 1)]]) as sol:
            cnt = 0
            for _ in range(35):
                if cnt >= 5:
                    break
                if not sol.solve():
                    break
                mod = sol.get_model()
                col = [1 if mod[i] > 0 else 0 for i in range(m)]
                c0, cycs = count_cycles(n, edges, col)
                if c0 > 0:
                    for cc, ce, _ in cycs:
                        sol.add_clause([-(e + 1) if cc == 1 else (e + 1) for e in ce])
                    continue
                sol.add_clause([-(i + 1) if col[i] else (i + 1) for i in range(m)])
                cnt += 1
                h_tested += 1
                ok, ln, _ = has_bichrom_flip_from_v(n, edges, col, vt, allow_trail=False)
                if ok:
                    h_max_l = max(h_max_l, ln)
                else:
                    h_fail_s += 1
                    ok2, ln2, _ = has_bichrom_flip_from_v(n, edges, col, vt, allow_trail=True)
                    if not ok2:
                        h_fail_t += 1
                    else:
                        h_max_l = max(h_max_l, ln2)
    assert h_fail_t == 0

    # Explicit g_idx=82 (14v, 25e) and 2x_g82 (27v, 50e) and 3x_g82 (40v, 75e) bottlenecks
    g82_red = [(0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (3, 6), (5, 7), (7, 9), (8, 10), (10, 11), (9, 11), (6, 12), (8, 13)]
    g82_blue = [(0, 2), (0, 3), (1, 4), (2, 5), (1, 6), (3, 7), (6, 8), (7, 8), (5, 9), (9, 10), (4, 12), (10, 13)]
    g82_edges = g82_red + g82_blue
    g82_col = [0] * len(g82_red) + [1] * len(g82_blue)
    assert is_2_degenerate(14, g82_edges)[0] and verify_2lf(14, g82_edges, g82_col)[0]
    r82_s = has_bichrom_flip_from_v(14, g82_edges, g82_col, 11, allow_trail=False)
    r82_t = has_bichrom_flip_from_v(14, g82_edges, g82_col, 11, allow_trail=True)

    e_tc4 = list(g82_edges) + [(12, 14), (13, 14), (12, 15), (13, 15)]
    c_tc4 = list(g82_col) + [0, 1, 1, 0]
    assert is_2_degenerate(16, e_tc4)[0] and verify_2lf(16, e_tc4, c_tc4)[0]
    rtc4_s = has_bichrom_flip_from_v(16, e_tc4, c_tc4, 11, allow_trail=False)
    rtc4_t = has_bichrom_flip_from_v(16, e_tc4, c_tc4, 11, allow_trail=True)

    edges_2g82 = list(g82_edges) + [(12 if u == 13 else u + 14, 12 if v == 13 else v + 14) for u, v in g82_edges]
    col_2g82 = list(g82_col) + list(g82_col)
    assert is_23_sparse(27, edges_2g82) and not is_2_degenerate(27, edges_2g82)[0] and verify_2lf(27, edges_2g82, col_2g82)[0]
    r2x_s = has_bichrom_flip_from_v(27, edges_2g82, col_2g82, 11, allow_trail=False)
    r2x_t = has_bichrom_flip_from_v(27, edges_2g82, col_2g82, 11, allow_trail=True)

    def map3(u: int) -> int:
        if u == 12:
            return 13
        if u < 12:
            return 27 + u
        return 39

    edges_3g82 = list(edges_2g82) + [(map3(u), map3(v)) for u, v in g82_edges]
    assert is_23_sparse(40, edges_3g82) and not is_2_degenerate(40, edges_3g82)[0] and max(graph_degrees(40, edges_3g82)) <= 4
    r3x_combos = {}
    for s2 in (0, 1):
        for s3 in (0, 1):
            c_test = list(g82_col) + [x ^ s2 for x in g82_col] + [x ^ s3 for x in g82_col]
            assert verify_2lf(40, edges_3g82, c_test)[0]
            rs = has_bichrom_flip_from_v(40, edges_3g82, c_test, 11, allow_trail=False)
            rt = has_bichrom_flip_from_v(40, edges_3g82, c_test, 11, allow_trail=True)
            assert rs[0] is False and rt[0] is True
            r3x_combos[f"s2={s2},s3={s3}"] = {"simple_ok": rs[0], "trail_ok": rt[0], "trail_len": rt[1]}

    return {
        "benchmarks": bench_res,
        "hard_random_200": {
            "tested": h_tested,
            "fail_simple": h_fail_s,
            "fail_trail": h_fail_t,
            "max_len": h_max_l,
        },
        "bottleneck_witnesses": {
            "g82": {"n": 14, "m": len(g82_edges), "is_2deg": True, "simple_ok": r82_s[0], "trail_ok": r82_t[0], "trail_len": r82_t[1]},
            "g82_TwinC4": {"n": 16, "m": len(e_tc4), "is_2deg": True, "simple_ok": rtc4_s[0], "trail_ok": rtc4_t[0], "trail_len": rtc4_t[1]},
            "2x_g82_sparse23": {"n": 27, "m": len(edges_2g82), "is_2deg": False, "is_23_sparse": True, "simple_ok": r2x_s[0], "trail_ok": r2x_t[0], "trail_len": r2x_t[1]},
            "3x_g82_40v_sparse23": {"n": 40, "m": len(edges_3g82), "is_2deg": False, "is_23_sparse": True, "combos": r3x_combos},
        },
    }


# ---------------------------------------------------------------------------
# Part 4: (2,3)-sparse Delta<=4 delta=3 diagnostic & structural analysis
# ---------------------------------------------------------------------------


def check_c1_cycle_edge_counts(n: int, edges: list[tuple[int, int]], col: list[int], cyc_edges: set[int]):
    """Find shortest OPEN/CLOSED simple flip reducing c0==1 AND separately check |P ∩ E(C)| == 1."""
    adj = [[[], []] for _ in range(n)]
    deg = [[0, 0] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        c = col[i]
        adj[u][c].append((v, i))
        adj[v][c].append((u, i))
        deg[u][c] += 1
        deg[v][c] += 1

    # Helper: given flip edges, check c1 == 0
    def is_valid_zero(elist):
        nc = col[:]
        for e in elist:
            nc[e] ^= 1
        return count_cycles(n, edges, nc)[0] == 0

    best_overall = None  # (len, kind, inter)
    best_one_ce_open = None
    best_one_ce_closed = None
    best_trail_one = None

    # 1. Exact BFS for shortest OPEN simple alternating path (len <= 18) and >= 1-ce OPEN
    # Bound node expansions cleanly while hitting shortest lengths first!
    starts = [(s, cf) for s in range(n) for cf in (0, 1) if deg[s][1 - cf] <= 1 and adj[s][cf]]
    q = deque()
    for s, cf in starts:
        q.append((s, cf, [], frozenset(), frozenset([s]), 0, s, cf))
    expansions = 0
    while q and expansions < 60000:
        u, nc, elist, ue, vv, ce_cnt, s, cf = q.popleft()
        expansions += 1
        for v, ei in adj[u][nc]:
            if ei in ue or v in vv:
                continue
            nel = elist + [ei]
            nce = ce_cnt + (1 if ei in cyc_edges else 0)
            if deg[v][1 - nc] <= 1 and nce >= 1:
                if is_valid_zero(nel):
                    cand = (len(nel), "OPEN", nce)
                    if best_overall is None or cand[0] < best_overall[0]:
                        best_overall = cand
                    if nce == 1 and (best_one_ce_open is None or len(nel) < best_one_ce_open):
                        best_one_ce_open = len(nel)
                    if best_overall is not None and best_one_ce_open is not None and len(nel) > best_overall[0] + 6:
                        pass
            if len(nel) < 16:
                q.append((v, 1 - nc, nel, ue | {ei}, vv | {v}, nce, s, cf))

    # If either best_overall or best_one_ce_open is None, run deeper DFS for OPEN
    if best_overall is None or best_one_ce_open is None:
        checked = 0
        for s, cf in starts:
            stack = [(s, cf, [], set(), {s}, 0)]
            while stack and checked < 40000:
                u, nc, elist, ue, vv, ce_cnt = stack.pop()
                for v, ei in adj[u][nc]:
                    if ei in ue or v in vv:
                        continue
                    nel = elist + [ei]
                    nce = ce_cnt + (1 if ei in cyc_edges else 0)
                    if deg[v][1 - nc] <= 1 and nce >= 1:
                        checked += 1
                        if is_valid_zero(nel):
                            cand = (len(nel), "OPEN", nce)
                            if best_overall is None or cand[0] < best_overall[0]:
                                best_overall = cand
                            if nce == 1 and (best_one_ce_open is None or len(nel) < best_one_ce_open):
                                best_one_ce_open = len(nel)
                    if len(nel) < 30:
                        stack.append((v, 1 - nc, nel, ue | {ei}, vv | {v}, nce))

    # 2. Check CLOSED even simple cycles intersecting cyc_edges (always check 1-edge CLOSED too!)
    checked_c = 0
    for ce in cyc_edges:
        u0, v0 = edges[ce]
        c0e = col[ce]
        q2 = deque([(v0, 1 - c0e, [ce], frozenset([ce]), frozenset([u0, v0]), 1)])
        while q2 and checked_c < 30000:
            u, nc, elist, ue, vv, ce_cnt = q2.popleft()
            for v, ei in adj[u][nc]:
                if ei in ue:
                    continue
                nce = ce_cnt + (1 if ei in cyc_edges else 0)
                if v == u0 and nc == 1 - c0e:
                    checked_c += 1
                    nel = elist + [ei]
                    if is_valid_zero(nel):
                        cand = (len(nel), "CLOSED", nce)
                        if best_overall is None or cand[0] < best_overall[0]:
                            best_overall = cand
                        if nce == 1 and (best_one_ce_closed is None or len(nel) < best_one_ce_closed):
                            best_one_ce_closed = len(nel)
                    continue
                if v in vv:
                    continue
                if len(elist) < 15:
                    q2.append((v, 1 - nc, elist + [ei], ue | {ei}, vv | {v}, nce))

    # 3. If still no 1-ce simple flip, check 1-ce TRAIL!
    if best_one_ce_open is None and best_one_ce_closed is None:
        checked_t = 0
        for s, cf in starts:
            stack = [(s, cf, [], set(), {s: 1}, 0)]
            while stack and checked_t < 25000:
                u, nc, elist, ue, vv, ce_cnt = stack.pop()
                for v, ei in adj[u][nc]:
                    if ei in ue or vv.get(v, 0) >= 2:
                        continue
                    nce = ce_cnt + (1 if ei in cyc_edges else 0)
                    if nce > 1:
                        continue
                    nel = elist + [ei]
                    if nce == 1 and deg[v][1 - nc] <= 1 and v != s:
                        checked_t += 1
                        if is_valid_zero(nel):
                            best_trail_one = ("TRAIL_OPEN", len(nel))
                            break
                    if len(nel) < 26:
                        nvv = dict(vv)
                        nvv[v] = nvv.get(v, 0) + 1
                        stack.append((v, 1 - nc, nel, ue | {ei}, nvv, nce))
                if best_trail_one is not None:
                    break
            if best_trail_one is not None:
                break

    return {
        "best_overall": best_overall,
        "one_ce_open_len": best_one_ce_open,
        "one_ce_closed_len": best_one_ce_closed,
        "one_ce_trail": best_trail_one,
    }


def analyze_closed_witness_open_moves(w: dict) -> dict:
    """On a CLOSED-only coloring with c0=1, analyze all valid OPEN simple alternating flips."""
    n = w["n"]
    edges = w["edges"]
    col = w["col"]
    cyc_set = set(w["cycles"][0][1])
    cyc_len = len(cyc_set)
    adj = [[[], []] for _ in range(n)]
    deg = [[0, 0] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        c = col[i]
        adj[u][c].append((v, i))
        adj[v][c].append((u, i))
        deg[u][c] += 1
        deg[v][c] += 1

    starts = [(s, cf) for s in range(n) for cf in (0, 1) if deg[s][1 - cf] <= 1 and adj[s][cf]]
    valid_open_flips = 0
    cyc_len_dist = defaultdict(int)
    breaks_original_cyc = 0
    moves_to_open_reducible = 0

    for s, cf in starts:
        st = [(s, cf, [], set(), {s}, False)]
        while st:
            u, nc, elist, ue, vv, hit = st.pop()
            for v, ei in adj[u][nc]:
                if ei in ue or v in vv:
                    continue
                nel = elist + [ei]
                nhit = hit or (ei in cyc_set)
                if deg[v][1 - nc] <= 1 and v != s and nhit:
                    valid_open_flips += 1
                    ncol = col[:]
                    for e in nel:
                        ncol[e] ^= 1
                    c1, cycs1 = count_cycles(n, edges, ncol)
                    cyc_len_dist[f"c={c1},lens={[len(ce) for _, ce, _ in cycs1]}"] += 1
                    if c1 == 1 and cycs1[0][1] != cyc_set:
                        breaks_original_cyc += 1
                        (k_next, _, _), _ = find_reducing_flip(n, edges, ncol)
                        if k_next == "OPEN":
                            moves_to_open_reducible += 1
                if len(nel) < 20:
                    st.append((v, 1 - nc, nel, ue | {ei}, vv | {v}, nhit))

    return {
        "name": w["name"],
        "orig_cyc_len": cyc_len,
        "valid_open_hitting_cyc": valid_open_flips,
        "breaks_original_cyc": breaks_original_cyc,
        "moves_to_1step_open_reducible": moves_to_open_reducible,
        "post_open_outcomes": dict(cyc_len_dist),
    }


def run_part4_sparse23_and_structural(closed_witnesses: list[dict]) -> dict:
    rng = random.Random(2026)
    sparse23_graphs = []

    # 4A-1. Random pebble-game (2,3)-tight graphs with mindeg=3, maxdeg=4 (NON-2-degenerate)
    attempts = 0
    while len(sparse23_graphs) < 80 and attempts < 900:
        attempts += 1
        n = rng.randint(8, 22)
        all_pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(all_pairs)
        edges = []
        deg = [0] * n
        pebbles = [2] * n
        dir_adj = [[] for _ in range(n)]

        def collect(v, avoid):
            parent = {v: None}
            q = deque([v])
            found = None
            while q:
                u = q.popleft()
                if u not in avoid and pebbles[u] > 0:
                    found = u
                    break
                for w in dir_adj[u]:
                    if w not in parent:
                        parent[w] = u
                        q.append(w)
            if found is None:
                return False
            cur = found
            pebbles[found] -= 1
            while parent[cur] is not None:
                p = parent[cur]
                dir_adj[p].remove(cur)
                dir_adj[cur].append(p)
                cur = p
            pebbles[v] += 1
            return True

        for u, v in all_pairs:
            if deg[u] >= 4 or deg[v] >= 4:
                continue
            ok = True
            while pebbles[u] < 2:
                if not collect(u, {u, v}):
                    ok = False
                    break
            if not ok:
                continue
            while pebbles[v] < 2:
                if not collect(v, {u, v}):
                    ok = False
                    break
            if not ok:
                continue
            pebbles[u] -= 1
            dir_adj[u].append(v)
            edges.append((u, v))
            deg[u] += 1
            deg[v] += 1
            if len(edges) == 2 * n - 3:
                break
        if min(deg) >= 3 and max(deg) == 4:
            edges = normalize_edges(edges)
            assert is_23_sparse(n, edges) and not is_2_degenerate(n, edges)[0]
            sparse23_graphs.append((f"pebble_{len(sparse23_graphs)}", n, edges))

    # 4A-2. Circulant 4-regular graphs minus 3 edges (n=10..20)
    circ_cnt = 0
    for n in (10, 12, 14, 16, 18, 20):
        for step in (2, 3):
            if 2 * step == n:
                continue
            base_e = normalize_edges([(i, (i + d) % n) for i in range(n) for d in (1, step)])
            if len(base_e) != 2 * n:
                continue
            for _ in range(40):
                rem = set(rng.sample(range(len(base_e)), 3))
                es = [base_e[i] for i in range(len(base_e)) if i not in rem]
                degs = graph_degrees(n, es)
                if min(degs) >= 3 and max(degs) == 4 and is_23_sparse(n, es):
                    assert not is_2_degenerate(n, es)[0]
                    sparse23_graphs.append((f"circ_{n}_{step}_{circ_cnt}", n, es))
                    circ_cnt += 1

    # 4A-3. Multi-block K3,3 & Petersen+M-3e adversarial (2,3)-sparse delta=3 graphs
    def make_k_copies_k33(k: int) -> tuple[int, list[tuple[int, int]]]:
        es = []
        for b in range(k):
            for i in range(3):
                for j in range(3):
                    es.append((6 * b + i, 6 * b + 3 + j))
        # Cycle of blocks with 2 edges between adjacent blocks (if k>=2)
        if k == 2:
            es += [(0, 6), (1, 7), (2, 8)]
        else:
            # Put 3 edges per adjacent pair up to degree 4 limit!
            # Better: match ring with 3 edges between block b and b+1? No, each K3,3 has 6 vertices of deg 3 -> 6 external ports!
            # Connect b->{0,1,2} to (b+1)->{3,4,5} with 3 edges -> that gives 3k edges -> Wait (2,3)-tight needs 3k-3 cross edges!
            for b in range(k - 1):
                es += [(6 * b + 0, 6 * (b + 1) + 3), (6 * b + 1, 6 * (b + 1) + 4), (6 * b + 2, 6 * (b + 1) + 5)]
        return 6 * k, normalize_edges(es)

    for k in (2, 3, 4, 5):
        nk, ek = make_k_copies_k33(k)
        assert is_23_sparse(nk, ek) and not is_2_degenerate(nk, ek)[0]
        degs = graph_degrees(nk, ek)
        assert min(degs) == 3 and max(degs) == 4
        sparse23_graphs.append((f"{k}xK33_{len(ek)-9*k}e", nk, ek))

    # 3 copies of K3,3 connected in a symmetric triangle of 2-edge cuts (18v, 33e = 2*18-3)
    k33_tri = []
    for b in range(3):
        for i in range(3):
            for j in range(3):
                k33_tri.append((6 * b + i, 6 * b + 3 + j))
    k33_tri += [(0, 6), (1, 7), (8, 12), (9, 13), (14, 2), (15, 3)]
    k33_tri = normalize_edges(k33_tri)
    assert is_23_sparse(18, k33_tri) and not is_2_degenerate(18, k33_tri)[0]
    sparse23_graphs.append(("3xK33_tri6e", 18, k33_tri))

    # Petersen (10v, 15e, 3-reg) + 1-factor (5e -> 4-reg 20e) - 3 edges -> 17e = 2*10 - 3
    petersen = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ]
    # Add non-edge 1-factor: (0,2),(1,3),(4,7),(5,9),(6,8)? Wait (6,8) already edge! Use (0,3),(1,4),(2,5),(6,7),(8,9)!
    # Check none of (0,3),(1,4),(2,5),(6,7),(8,9) are in petersen!
    extra_m = [(0, 3), (1, 4), (2, 5), (6, 7), (8, 9)]
    pet4 = normalize_edges(petersen + extra_m)
    assert len(pet4) == 20 and graph_degrees(10, pet4) == [4] * 10
    pet_cnt = 0
    for _ in range(60):
        rem = set(rng.sample(range(20), 3))
        es = [pet4[i] for i in range(20) if i not in rem]
        degs = graph_degrees(10, es)
        if min(degs) >= 3 and max(degs) == 4 and is_23_sparse(10, es):
            assert not is_2_degenerate(10, es)[0]
            sparse23_graphs.append((f"Pet4m3_{pet_cnt}", 10, es))
            pet_cnt += 1

    # Verify la=2 on ALL sparse23_graphs AND test Kempe cycle-breaking!
    la2_pass = 0
    la3_witnesses = []
    kempe_tested = 0
    kempe_kinds = defaultdict(int)
    kempe_stuck = []
    for nm, n, es in sparse23_graphs:
        with IncrementalTwoLF(n, es, "cadical195") as S:
            sat, col = S.solve()
            if sat:
                assert verify_2lf(n, es, col)[0]
                la2_pass += 1
            else:
                la3_witnesses.append({"name": nm, "n": n, "m": len(es), "edges": es})

    for idx, (nm, n, es) in enumerate(sparse23_graphs):
        if idx >= 60 and not (nm.startswith("2xK33") or nm.startswith("3xK33") or nm.startswith("4xK33") or nm.startswith("Pet4m3_0")):
            continue
        sols = sample_sub2reg_with_cycles(n, es, limit=8, rng=rng)
        for col, _ in sols:
            kempe_tested += 1
            (k, _, _), _ = find_reducing_flip(n, es, col)
            kempe_kinds[k] += 1
            if k == "STUCK":
                kempe_stuck.append({"name": nm, "n": n, "edges": es, "col": col})

    # 4B. Structural diagnostic on c0=1 colorings (200 from 2-deg + 100 from (2,3)-sparse)
    c1_2deg_pool = []
    for t in range(45):
        n, es = gen_tight_2deg(rng.randint(10, 16), rng)
        for col, all4, ln, ce_set in find_c1_sub2reg(n, es, rng, num=6):
            c1_2deg_pool.append((f"2deg_{t}", n, es, col, all4, ln, ce_set))
            if len(c1_2deg_pool) >= 200:
                break
        if len(c1_2deg_pool) >= 200:
            break

    c1_s23_pool = []
    for nm, n, es in sparse23_graphs:
        if n > 20:
            continue
        for col, all4, ln, ce_set in find_c1_sub2reg(n, es, rng, num=4):
            c1_s23_pool.append((nm, n, es, col, all4, ln, ce_set))
            if len(c1_s23_pool) >= 100:
                break
        if len(c1_s23_pool) >= 100:
            break

    def summarize_c1_pool(pool):
        len_hist = defaultdict(int)
        inter_hist = defaultdict(int)
        kind_hist = defaultdict(int)
        one_ce_open = 0
        one_ce_closed = 0
        one_ce_trail = 0
        one_ce_fail = 0
        for _, n, es, col, _, _, ce_set in pool:
            d = check_c1_cycle_edge_counts(n, es, col, ce_set)
            bo = d["best_overall"]
            assert bo is not None
            ln, kind, inter = bo
            len_hist[ln] += 1
            kind_hist[kind] += 1
            inter_hist[inter] += 1
            if d["one_ce_open_len"] is not None:
                one_ce_open += 1
            elif d["one_ce_closed_len"] is not None:
                one_ce_closed += 1
            elif d["one_ce_trail"] is not None:
                one_ce_trail += 1
            else:
                one_ce_fail += 1
        return {
            "count": len(pool),
            "best_kind_hist": dict(kind_hist),
            "best_len_hist": {str(k): len_hist[k] for k in sorted(len_hist)},
            "best_inter_hist": {str(k): inter_hist[k] for k in sorted(inter_hist)},
            "one_cycle_edge_breakdown": {
                "open_simple": one_ce_open,
                "closed_simple_only": one_ce_closed,
                "trail_only": one_ce_trail,
                "none": one_ce_fail,
            },
        }

    c1_2deg_summary = summarize_c1_pool(c1_2deg_pool)
    c1_s23_summary = summarize_c1_pool(c1_s23_pool)

    # 4C. CLOSED-only witness 0-change OPEN-move diagnostics
    closed_diag = [analyze_closed_witness_open_moves(w) for w in closed_witnesses]

    return {
        "sparse23_delta3": {
            "graphs_tested": len(sparse23_graphs),
            "la2_pass": la2_pass,
            "la3_count": len(la3_witnesses),
            "la3_witnesses": la3_witnesses,
            "kempe_colorings_tested": kempe_tested,
            "kempe_kinds": dict(kempe_kinds),
            "kempe_stuck_count": len(kempe_stuck),
            "kempe_stuck_witnesses": kempe_stuck[:2],
        },
        "c1_structural_2deg": c1_2deg_summary,
        "c1_structural_sparse23": c1_s23_summary,
        "closed_witness_diagnostics": closed_diag,
    }


def main():
    t0 = time.time()
    p1 = run_part1_parity_refutations()
    t1 = time.time()
    benchmarks = build_named_benchmarks(p1["graphs"]["g15a"], p1["graphs"]["g23"])
    p2 = run_part2_global_kempe(benchmarks)
    t2 = time.time()
    p3 = run_part3_i1_kempe(benchmarks)
    t3 = time.time()
    p4 = run_part4_sparse23_and_structural(p2["closed_witnesses"])
    t4 = time.time()

    # Trim raw edges/col from closed_witnesses if large? No, only ~2-3 witnesses of 12-13 vertices, tiny!
    del p1["graphs"]
    out = {
        "runtime_sec": round(t4 - t0, 3),
        "phase_timings_sec": {
            "part1_parity": round(t1 - t0, 3),
            "part2_global_kempe": round(t2 - t1, 3),
            "part3_i1_kempe": round(t3 - t2, 3),
            "part4_sparse23_structural": round(t4 - t3, 3),
        },
        "part1_parity_refutations": p1,
        "part2_global_kempe": p2,
        "part3_i1_kempe": p3,
        "part4_sparse23_and_structural": p4,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Wrote {OUT_PATH} cleanly in {out['runtime_sec']}s")
    print("Part 1 parity:", json.dumps({k: p1[k]["solvers"] if isinstance(p1[k], dict) and "solvers" in p1[k] else k for k in ("G_15a", "2xG_15a", "C3_001", "G_23")}))
    print("Part 2 global Kempe 200 diverse:", p2["random_200_diverse"])
    print("Part 3 I1-Kempe 200 hard:", p3["hard_random_200"], "| g82_TC4:", p3["bottleneck_witnesses"]["g82_TwinC4"], "| 3x_g82_s23:", p3["bottleneck_witnesses"]["3x_g82_40v_sparse23"]["combos"])
    print("Part 4 (2,3)-sparse delta=3:", p4["sparse23_delta3"])
    print("Part 4 c1 1-ce 2deg:", p4["c1_structural_2deg"]["one_cycle_edge_breakdown"], "| inter:", p4["c1_structural_2deg"]["best_inter_hist"])
    print("Part 4 c1 1-ce s23 :", p4["c1_structural_sparse23"]["one_cycle_edge_breakdown"], "| inter:", p4["c1_structural_sparse23"]["best_inter_hist"])
    print("Part 4 closed diag :", p4["closed_witness_diagnostics"])


if __name__ == "__main__":
    main()
