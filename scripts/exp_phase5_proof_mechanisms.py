import json
import os
import random
import sys
import time
from collections import defaultdict, deque
from itertools import combinations, permutations, product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, "E:/oma/pylibs")

from exp_phase2_gates import add_gate, check_sigmas_on_sol, graph_degrees, solve_sign_no_mono, validate_graph_and_sigmas
from exp_phase4_kempe_and_parity import (
    count_cycles,
    find_c1_sub2reg,
    gen_tight_2deg,
    is_23_sparse,
    sub2reg_base_clauses,
)
from pysat.solvers import Cadical195
from sat_2lf import IncrementalTwoLF, is_2_degenerate, normalize_edges, verify_2lf

OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase5_proof_mechanisms.json",
)


def make_g15() -> tuple[int, list[tuple[int, int]]]:
    edges = []
    for i in range(3):
        h0, h1, u, v, w = 5 * i, 5 * i + 1, 5 * i + 2, 5 * i + 3, 5 * i + 4
        edges.extend([(h0, h1), (h0, u), (h1, u), (h0, v), (h1, v), (h0, w), (h1, w)])
    edges.extend([(4, 9), (9, 14), (4, 14)])
    return 15, normalize_edges(edges)


def make_dense_2deg(n: int, rng: random.Random) -> tuple[int, list[tuple[int, int]]]:
    edges = [(0, 1), (1, 2), (0, 2)] if rng.randint(0, 1) == 0 else [(0, 1), (1, 2), (2, 3), (3, 0)]
    deg = [2] * len(edges)
    for v in range(len(deg), n):
        cands = [u for u in range(v) if deg[u] < 4]
        if len(cands) < 2:
            break
        u, w = rng.sample(cands, 2)
        edges.extend([(u, v), (w, v)])
        deg[u] += 1
        deg[w] += 1
        deg.append(2)
    return len(deg), normalize_edges(edges)


def make_k5tc4() -> tuple[int, list[tuple[int, int]]]:
    edges = []
    for i in range(5):
        a, b, t1, t2 = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        edges += [(a, t1), (b, t1), (a, t2), (b, t2)]
    hu = [0] * 10
    for i in range(5):
        for j in range(i + 1, 5):
            hi = 2 * i if hu[2 * i] < 2 else 2 * i + 1
            hj = 2 * j if hu[2 * j] < 2 else 2 * j + 1
            hu[hi] += 1
            hu[hj] += 1
            edges.append((4 * i + (hi % 2), 4 * j + (hj % 2)))
    return 20, normalize_edges(edges)


def make_pg23_m3(rng: random.Random) -> tuple[int, list[tuple[int, int]]]:
    pts = []
    seen = set()
    for x in range(3):
        for y in range(3):
            for z in range(3):
                if (x, y, z) == (0, 0, 0):
                    continue
                for c in (x, y, z):
                    if c != 0:
                        inv = 1 if c == 1 else 2
                        p = ((x * inv) % 3, (y * inv) % 3, (z * inv) % 3)
                        break
                if p not in seen:
                    seen.add(p)
                    pts.append(p)
    pg23 = [(i, 13 + j) for i, p in enumerate(pts) for j, l in enumerate(pts) if (p[0] * l[0] + p[1] * l[1] + p[2] * l[2]) % 3 == 0]
    while True:
        rem = set(rng.sample(range(52), 3))
        es = [pg23[i] for i in range(52) if i not in rem]
        if min(graph_degrees(26, es)) >= 3 and is_23_sparse(26, es):
            return 26, normalize_edges(es)


# ---------------------------------------------------------------------------
# Part 5A: I_S Case 5C Signed-Triple & Disjoint-P3 / C3 Survival Test
# ---------------------------------------------------------------------------


def solve_v2_constraints(n: int, edges: list[tuple[int, int]], constraints: list[tuple[int, int, str]], solver_name: str = "cadical195"):
    with IncrementalTwoLF(n, edges, solver_name=solver_name) as S:
        act = S._new_var()
        for u, v, mode in constraints:
            S.add_pair_forbid(u, v, mode, act)
        sat, sol = S.solve(assumptions=[act])
        if sat:
            ok, msg = verify_2lf(n, edges, sol)
            assert ok, msg
        return sat, sol


def run_part5a_is_case5c(rng: random.Random) -> dict:
    cases = []

    def add_case(name: str, n: int, edges: list[tuple[int, int]]):
        edges = normalize_edges(edges)
        assert is_2_degenerate(n, edges)[0], f"{name} not 2-degenerate"
        assert max(graph_degrees(n, edges)) <= 4, f"{name} Delta > 4"
        cases.append((name, n, edges))

    _, e15 = make_g15()
    add_case("G15", 15, e15)
    add_case("gluedG15_3", 45, e15 + [(a + 15, b + 15) for a, b in e15] + [(a + 30, b + 30) for a, b in e15] + [(2, 17), (17, 32), (2, 32)])
    n_tc4, e_tc4 = make_k5tc4()
    add_case("K5_TwinC4", n_tc4, e_tc4)
    # 4*C3 disjoint (12v, 12e) sanity + 4-lobe connected star/tree (4*K23 with bridges, 20v)
    e_4c3 = []
    for k in range(4):
        e_4c3.extend([(3 * k, 3 * k + 1), (3 * k + 1, 3 * k + 2), (3 * k, 3 * k + 2)])
    add_case("4xC3_disjoint", 12, e_4c3)

    # Connected 4-lobe graph: 4 copies of (K23 + e -> V2={+2,+3,+4})? Hubs already deg 4; use 4*G15 or 4*(K4-e with V2=2?)
    # Better: build 4 lobes where each lobe is K23 (hubs a,b deg 3, twins c,d,e deg 2) joined in a tree (lobe0 hub <-> lobe1 hub, etc.)
    e_4lobe = []
    for k in range(4):
        a, b, u, v, w = 5 * k, 5 * k + 1, 5 * k + 2, 5 * k + 3, 5 * k + 4
        e_4lobe += [(a, u), (b, u), (a, v), (b, v), (a, w), (b, w)]
    e_4lobe += [(1, 5), (6, 10), (11, 15)]
    add_case("4xK23_tree", 20, e_4lobe)

    # Plus 150 random dense 2-degenerate graphs (n=10..20) with |V2| >= 4
    r_added = 0
    while r_added < 150:
        nr, er = make_dense_2deg(rng.randint(10, 20), rng)
        degr = graph_degrees(nr, er)
        if sum(1 for d in degr if d == 2) >= 4:
            add_case(f"DenseRand_{r_added}", nr, er)
            r_added += 1

    inv_names = [
        "I_Case5C_single_P3_signed",
        "I_Case5C_single_P3_both",
        "I_disjoint_P3_signed",
        "I_disjoint_C3_same",
        "I_disjoint_C3_both",
    ]
    summary = {k: {"tested_graphs": 0, "configs_checked": 0, "passed": 0, "failed": 0, "witnesses": []} for k in inv_names}

    # Sanity check on 4xC3_disjoint: 3 K_{1,3} stars fail (centers {0,1,2} covering leaves {3,4,5}, {6,7,8}, {9,10,11})
    stars_4c3 = [
        (0, 3, "both"), (0, 4, "both"), (0, 5, "both"),
        (1, 6, "both"), (1, 7, "both"), (1, 8, "both"),
        (2, 9, "both"), (2, 10, "both"), (2, 11, "both"),
    ]
    sat_stars_cad, _ = solve_v2_constraints(12, e_4c3, stars_4c3, "cadical195")
    sat_stars_glu, _ = solve_v2_constraints(12, e_4c3, stars_4c3, "glucose42")
    assert sat_stars_cad is False and sat_stars_glu is False

    for gname, n, edges in cases:
        degs = graph_degrees(n, edges)
        v2 = [v for v, d in enumerate(degs) if d == 2]
        if len(v2) < 3:
            continue

        # Generate test configs per invariant based on graph
        cfgs_by_inv = {k: [] for k in inv_names}
        if gname == "G15":
            # |V2| = 6 (v2 = [2,3,7,8,12,13]) -> exhaustive ordered disjoint triples!
            for v, p, z in permutations(v2, 3):
                rem = [x for x in v2 if x not in (v, p, z)]
                # Only 3 remaining vertices -> pair first 2 (since 3 is odd, 3 ways to pick pair)
                for a, b in combinations(rem, 2):
                    cfgs_by_inv["I_Case5C_single_P3_signed"].append([(v, p, "opp"), (p, z, "same"), (a, b, "both")])
                    cfgs_by_inv["I_Case5C_single_P3_both"].append([(v, p, "both"), (p, z, "both"), (a, b, "both")])
            # Exhaustive partition of 6 vertices into 2 disjoint P3 triples!
            all_2triples = set()
            for perm in permutations(v2):
                t1 = (perm[0], perm[1], perm[2])
                t2 = (perm[3], perm[4], perm[5])
                if t1[0] > t1[2]:
                    t1 = (t1[2], t1[1], t1[0])
                if t2[0] > t2[2]:
                    t2 = (t2[2], t2[1], t2[0])
                c3_1 = tuple(sorted(t1))
                c3_2 = tuple(sorted(t2))
                if c3_1 < c3_2:
                    all_2triples.add((perm[0], perm[1], perm[2], perm[3], perm[4], perm[5]))
            # Cap at 60 representative 2-triple packings (incl. symmetric & cross-lobe) + all 10 disjoint C3 partitions!
            t_list = sorted(all_2triples)
            rng.shuffle(t_list)
            for a, b, c, d, e, f in t_list[:60]:
                cfgs_by_inv["I_disjoint_P3_signed"].append([(a, b, "opp"), (b, c, "same"), (d, e, "opp"), (e, f, "same")])
            seen_c3 = set()
            for g1 in combinations(v2, 3):
                g2 = tuple(x for x in v2 if x not in g1)
                if g1 < g2:
                    seen_c3.add((g1, g2))
            for g1, g2 in sorted(seen_c3):
                cfgs_by_inv["I_disjoint_C3_same"].append([
                    (g1[0], g1[1], "same"), (g1[1], g1[2], "same"), (g1[0], g1[2], "same"),
                    (g2[0], g2[1], "same"), (g2[1], g2[2], "same"), (g2[0], g2[2], "same"),
                ])
                cfgs_by_inv["I_disjoint_C3_both"].append([
                    (g1[0], g1[1], "both"), (g1[1], g1[2], "both"), (g1[0], g1[2], "both"),
                    (g2[0], g2[1], "both"), (g2[1], g2[2], "both"), (g2[0], g2[2], "both"),
                ])
        else:
            num_trials = 60 if gname in ("gluedG15_3", "K5_TwinC4", "4xC3_disjoint", "4xK23_tree") else 4
            for _ in range(num_trials):
                p = list(v2)
                rng.shuffle(p)
                # single P3 + matching
                pv, pu, pz = p[0], p[1], p[2]
                rem_m = [(p[i], p[i + 1], "both") for i in range(3, len(p) - 1, 2)]
                cfgs_by_inv["I_Case5C_single_P3_signed"].append([(pv, pu, "opp"), (pu, pz, "same")] + rem_m)
                cfgs_by_inv["I_Case5C_single_P3_both"].append([(pv, pu, "both"), (pu, pz, "both")] + rem_m)
                # full disjoint P3
                p3s = []
                for i in range(0, len(p) - 2, 3):
                    p3s.extend([(p[i], p[i + 1], "opp"), (p[i + 1], p[i + 2], "same")])
                if len(p) % 3 == 2:
                    p3s.append((p[-2], p[-1], "both"))
                cfgs_by_inv["I_disjoint_P3_signed"].append(p3s)
                # disjoint C3 (same & both)
                c3_s, c3_b = [], []
                for i in range(0, len(p) - 2, 3):
                    a, b, c = p[i], p[i + 1], p[i + 2]
                    c3_s.extend([(a, b, "same"), (b, c, "same"), (a, c, "same")])
                    c3_b.extend([(a, b, "both"), (b, c, "both"), (a, c, "both")])
                cfgs_by_inv["I_disjoint_C3_same"].append(c3_s)
                cfgs_by_inv["I_disjoint_C3_both"].append(c3_b)

        with IncrementalTwoLF(n, edges, solver_name="cadical195") as S:
            for v in v2:
                S.deg2_mono_vars(v)
            for inv_k in inv_names:
                cfgs = cfgs_by_inv[inv_k]
                if not cfgs:
                    continue
                summary[inv_k]["tested_graphs"] += 1
                failed = False
                for cfg in cfgs:
                    summary[inv_k]["configs_checked"] += 1
                    act = S._new_var()
                    for u, v, mode in cfg:
                        S.add_pair_forbid(u, v, mode, act)
                    sat, sol = S.solve(assumptions=[act])
                    if sat:
                        ok, msg = verify_2lf(n, edges, sol)
                        assert ok, msg
                    else:
                        sat_g, _ = solve_v2_constraints(n, edges, cfg, "glucose42")
                        assert sat_g is False
                        summary[inv_k]["failed"] += 1
                        summary[inv_k]["witnesses"].append({
                            "graph": gname,
                            "n": n,
                            "m": len(edges),
                            "edges": edges,
                            "cfg": cfg,
                        })
                        failed = True
                        break
                if not failed:
                    summary[inv_k]["passed"] += 1

    return {
        "sanity_4xC3_3stars_unsat_both_solvers": True,
        "graphs_total": len(cases),
        "invariants": summary,
    }


# ---------------------------------------------------------------------------
# Part 5B: Two-Gap Splitting + Pure Type-A Sliding Verification
# ---------------------------------------------------------------------------


def is_acyclic_color(n: int, edges: list[tuple[int, int]], col, c: int) -> bool:
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        if col[i] == c:
            adj[u].append((v, i))
            adj[v].append((u, i))
    if any(len(adj[v]) > 2 for v in range(n)):
        return False
    vis = [False] * n
    for s in range(n):
        if vis[s] or not adj[s]:
            continue
        cv = 0
        ce = set()
        st = [s]
        vis[s] = True
        while st:
            u = st.pop()
            cv += 1
            for w, ei in adj[u]:
                ce.add(ei)
                if not vis[w]:
                    vis[w] = True
                    st.append(w)
        if len(ce) >= cv:
            return False
    return True


def get_path_edges(n: int, edges: list[tuple[int, int]], col, c: int, u: int, v: int):
    adj = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        if col[i] == c:
            adj[a].append((b, i))
            adj[b].append((a, i))
    parent = {u: None}
    q = deque([u])
    while q:
        x = q.popleft()
        if x == v:
            pe = []
            while parent[x] is not None:
                px, ei = parent[x]
                pe.append(ei)
                x = px
            return pe
        for y, ei in adj[x]:
            if y not in parent:
                parent[y] = (x, ei)
                q.append(y)
    return None


def is_valid_partial(n: int, edges: list[tuple[int, int]], col) -> bool:
    return is_acyclic_color(n, edges, col, 0) and is_acyclic_color(n, edges, col, 1)


def solve_split_two_gap_typeA(n: int, edges: list[tuple[int, int]], col_init: list[int], cyc_c: int, cyc_edges: set[int], max_states: int = 500):
    """Split c0=1 cycle at some e0 in cyc_edges into <=2 gaps and search pure Type-A slides + gap closures/collisions."""
    other_c = 1 - cyc_c
    # Build incident edge index map
    v_inc = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        v_inc[a].append(i)
        v_inc[b].append(i)

    best_any = None
    best_max_states_seen = 0

    for e0 in sorted(cyc_edges):
        u, v = edges[e0]
        # Candidate splits at e0: color e0 -> other_c, uncolor at most one other_c-edge at u and one at v
        u_cands = [None] + [i for i in v_inc[u] if i != e0 and col_init[i] == other_c]
        v_cands = [None] + [i for i in v_inc[v] if i != e0 and col_init[i] == other_c]
        starts = []
        for bu in u_cands:
            for bv in v_cands:
                if bu is not None and bv is not None and bu == bv:
                    continue
                nc = list(col_init)
                nc[e0] = other_c
                gaps = []
                if bu is not None:
                    nc[bu] = -1
                    gaps.append(bu)
                if bv is not None:
                    nc[bv] = -1
                    gaps.append(bv)
                gaps_t = tuple(sorted(gaps))
                if is_valid_partial(n, edges, nc):
                    if not gaps_t:
                        return True, 0, "immediate", 1
                    starts.append((tuple(nc), gaps_t))

        if not starts:
            continue
        # Prefer fewest initial gaps
        starts.sort(key=lambda x: len(x[1]))

        vis = set(starts)
        q = deque([(nc, gp, 0) for nc, gp in starts])
        while q and len(vis) < max_states:
            col, gaps, dist = q.popleft()
            deg = [[0, 0] for _ in range(n)]
            inc_c = [[[], []] for _ in range(n)]
            for i, (a, b) in enumerate(edges):
                c = col[i]
                if c != -1:
                    deg[a][c] += 1
                    deg[b][c] += 1
                    inc_c[a][c].append(i)
                    inc_c[b][c].append(i)

            # 1. Gap closure (2->1 or 1->0)
            for idx_g, g in enumerate(gaps):
                gx, gy = edges[g]
                for c in (0, 1):
                    if deg[gx][c] <= 1 and deg[gy][c] <= 1 and get_path_edges(n, edges, col, c, gx, gy) is None:
                        nc = list(col)
                        nc[g] = c
                        rem_g = tuple(gaps[j] for j in range(len(gaps)) if j != idx_g)
                        if not rem_g:
                            return True, dist + 1, "closure", len(vis)
                        st = (tuple(nc), rem_g)
                        if st not in vis:
                            vis.add(st)
                            q.append((tuple(nc), rem_g, dist + 1))

            # 2. Gap collision check (when len(gaps) == 2)
            if len(gaps) == 2:
                g1, g2 = gaps
                u1, v1 = edges[g1]
                u2, v2 = edges[g2]
                cand_flips = set()
                common = ({u1, v1} & {u2, v2})
                if common:
                    cx = next(iter(common))
                    cand_flips.update(i for i in v_inc[cx] if i not in (g1, g2))
                for p in (u1, v1):
                    for i in v_inc[p]:
                        a, b = edges[i]
                        other = b if a == p else a
                        if other in (u2, v2) and i not in (g1, g2):
                            cand_flips.add(i)
                for f_edge in cand_flips:
                    fc_orig = col[f_edge]
                    for c1 in (0, 1):
                        for c2 in (0, 1):
                            nc = list(col)
                            nc[g1] = c1
                            nc[g2] = c2
                            nc[f_edge] = 1 - fc_orig
                            if verify_2lf(n, edges, nc)[0]:
                                return True, dist + 1, "collision", len(vis)
                # Direct dual close (assigning g1, g2 without extra flip)
                if not common:
                    for c1 in (0, 1):
                        for c2 in (0, 1):
                            nc = list(col)
                            nc[g1] = c1
                            nc[g2] = c2
                            if verify_2lf(n, edges, nc)[0]:
                                return True, dist + 1, "dual_close", len(vis)

            # 3. Pure Type-A slide of a single gap
            for idx_g, g in enumerate(gaps):
                gx, gy = edges[g]
                for x, y in ((gx, gy), (gy, gx)):
                    for c in (0, 1):
                        if deg[x][c] <= 1 and deg[y][c] == 2:
                            for e_out in inc_c[y][c]:
                                nc = list(col)
                                nc[g] = c
                                nc[e_out] = -1
                                if is_acyclic_color(n, edges, nc, c):
                                    ng = tuple(sorted([gaps[j] for j in range(len(gaps)) if j != idx_g] + [e_out]))
                                    st = (tuple(nc), ng)
                                    if st not in vis:
                                        vis.add(st)
                                        q.append((tuple(nc), ng, dist + 1))

        best_max_states_seen = max(best_max_states_seen, len(vis))

    return False, -1, "STUCK", best_max_states_seen


def run_part5b_two_gap_sliding(rng: random.Random) -> dict:
    # Load closed_witnesses from Phase 4 JSON
    p4_path = os.path.join(os.path.dirname(OUT_PATH), "exp_phase4_kempe_and_parity.json")
    with open(p4_path, "r", encoding="utf-8") as f:
        p4_data = json.load(f)

    suites = []
    # 1. CLOSED-only witnesses from Phase 4
    cw_items = []
    for w in p4_data["part2_global_kempe"]["closed_witnesses"]:
        n = w["n"]
        es = [tuple(e) for e in w["edges"]]
        col = list(w["col"])
        cyc_c, ce_list, _ = w["cycles"][0]
        cw_items.append((col, cyc_c, set(ce_list)))
    suites.append(("closed_witnesses", None, None, cw_items))

    # 2. tight16 (4 graphs, total 20 c0=1 colorings)
    t16_items = []
    for idx in range(4):
        nt, et = gen_tight_2deg(16, rng)
        for col, _, _, ce_set in find_c1_sub2reg(nt, et, rng, num=5):
            _, cycs = count_cycles(nt, et, col)
            t16_items.append((nt, et, col, cycs[0][0], ce_set))
    # Wrap mixed graphs cleanly
    # 3. K5_TwinC4 (up to 8 c0=1)
    nk5, ek5 = make_k5tc4()
    k5_items = []
    for col, _, _, ce_set in find_c1_sub2reg(nk5, ek5, rng, num=8):
        _, cycs = count_cycles(nk5, ek5, col)
        k5_items.append((nk5, ek5, col, cycs[0][0], ce_set))

    # 4. PG(2,3)-3e (3 graphs, total 15 c0=1)
    pg_items = []
    for _ in range(3):
        npg, epg = make_pg23_m3(rng)
        for col, _, _, ce_set in find_c1_sub2reg(npg, epg, rng, num=5):
            _, cycs = count_cycles(npg, epg, col)
            pg_items.append((npg, epg, col, cycs[0][0], ce_set))

    # 5. grid_5x5 (10 c0=1)
    g55 = []
    for r in range(5):
        for c in range(5):
            if r + 1 < 5:
                g55.append((r * 5 + c, (r + 1) * 5 + c))
            if c + 1 < 5:
                g55.append((r * 5 + c, r * 5 + c + 1))
    g55 = normalize_edges(g55)
    g55_items = []
    for col, _, _, ce_set in find_c1_sub2reg(25, g55, rng, num=10):
        _, cycs = count_cycles(25, g55, col)
        g55_items.append((25, g55, col, cycs[0][0], ce_set))

    results = {}

    # Run closed_witnesses individually too
    cw_out = []
    for w, (col, cc, ce_set) in zip(p4_data["part2_global_kempe"]["closed_witnesses"], cw_items):
        es = [tuple(e) for e in w["edges"]]
        ok, dist, reason, states = solve_split_two_gap_typeA(w["n"], es, col, cc, ce_set, max_states=1500)
        cw_out.append({"name": w["name"], "solved": ok, "slides": dist, "reason": reason, "vis_states": states})
    results["closed_witnesses"] = cw_out

    for label, items in [
        ("tight16_alldeg4", t16_items),
        ("K5_TwinC4", k5_items),
        ("PG23_m3_girth6", pg_items),
        ("grid_5x5", g55_items),
    ]:
        solved = 0
        max_slides = 0
        reasons = defaultdict(int)
        for n, es, col, cc, ce_set in items:
            ok, dist, reason, _ = solve_split_two_gap_typeA(n, es, col, cc, ce_set, max_states=500)
            reasons[reason] += 1
            if ok:
                solved += 1
                max_slides = max(max_slides, dist)
        results[label] = {
            "tested": len(items),
            "solved": solved,
            "stuck": len(items) - solved,
            "max_slides": max_slides,
            "reasons": dict(reasons),
        }

    return results


# ---------------------------------------------------------------------------
# Part 5C: Adversarial SignNoMono (on Gstar_D10 closures + suites) & Sparse-(2,3)
# ---------------------------------------------------------------------------


def run_part5c_signnomono_and_sparse23(rng: random.Random) -> dict:
    # 5C-1: Gstar_D10 closures
    n0 = 2
    edges0 = []
    sigmas0 = {}
    n0, edges0, sigmas0, _ = add_gate(n0, edges0, sigmas0, "M111", 0, 0)
    n0, edges0, sigmas0, _ = add_gate(n0, edges0, sigmas0, "M000", 1, 1)
    n0, edges0, sigmas0, _ = add_gate(n0, edges0, sigmas0, "D10", 0, 1)

    gstar_closures = {"tested": 0, "passed": 0, "failed": 0, "witnesses": []}

    def check_sign_case(label: str, nc: int, ec: list[tuple[int, int]], sc: dict[int, int]):
        ec = normalize_edges(ec)
        validate_graph_and_sigmas(nc, ec, sc)
        gstar_closures["tested"] += 1
        sat_c, sol_c = solve_sign_no_mono(nc, ec, sc, "cadical195")
        if sat_c:
            ok, msg = check_sigmas_on_sol(nc, ec, sol_c, sc)
            assert ok, msg
            gstar_closures["passed"] += 1
        else:
            sat_g, _ = solve_sign_no_mono(nc, ec, sc, "glucose42")
            assert sat_g is False
            gstar_closures["failed"] += 1
            gstar_closures["witnesses"].append({"label": label, "n": nc, "m": len(ec), "sigmas": sc, "edges": ec})

    # Closure 1: direct edge (0, 1)
    check_sign_case("Gstar_D10_plus_edge01", n0, edges0 + [(0, 1)], dict(sigmas0))
    # Closure 2: single deg-2 vertex 0 - u - 1 (both signs)
    for su in (0, 1):
        sc = dict(sigmas0)
        sc[n0] = su
        check_sign_case(f"Gstar_D10_path1_s{su}", n0 + 1, edges0 + [(0, n0), (1, n0)], sc)
    # Closure 3: 2-vertex path 0 - u - w - 1 (all 4 signs)
    for su, sw in product((0, 1), repeat=2):
        sc = dict(sigmas0)
        sc[n0] = su
        sc[n0 + 1] = sw
        check_sign_case(f"Gstar_D10_path2_s{su}{sw}", n0 + 2, edges0 + [(0, n0), (n0, n0 + 1), (n0 + 1, 1)], sc)
    # Closure 4: 3-vertex path 0 - u - v - w - 1 (all 8 signs)
    for su, sv, sw in product((0, 1), repeat=3):
        sc = dict(sigmas0)
        sc[n0] = su
        sc[n0 + 1] = sv
        sc[n0 + 2] = sw
        check_sign_case(
            f"Gstar_D10_path3_s{su}{sv}{sw}",
            n0 + 3,
            edges0 + [(0, n0), (n0, n0 + 1), (n0 + 1, n0 + 2), (n0 + 2, 1)],
            sc,
        )
    # Closure 5: attach a 4th gate (M111, M000, D01, D10) at ports (0, 1)
    for gt in ("M111", "M000", "D01", "D10"):
        n1, e1, s1, _ = add_gate(n0, list(edges0), dict(sigmas0), gt, 0, 1)
        check_sign_case(f"Gstar_D10_plus_{gt}", n1, e1, s1)

    # 5C-2: SignNoMono across G15, gluedG15_3, K5_TwinC4, G_15a, G_23, and 100 random dense 2-deg graphs
    p4_path = os.path.join(os.path.dirname(OUT_PATH), "exp_phase4_kempe_and_parity.json")
    _, e15 = make_g15()
    nk5, ek5 = make_k5tc4()
    from exp_phase4_kempe_and_parity import M6_EDGES, P7_EDGES, add_block
    g15a = [(0, 1), (1, 2), (0, 2)]
    add_block(g15a, 3, M6_EDGES, 0, 0)
    add_block(g15a, 9, M6_EDGES, 1, 0)
    g23 = [(0, 1), (1, 2), (0, 2)]
    add_block(g23, 3, P7_EDGES, 0, 0)
    add_block(g23, 10, M6_EDGES, 0, 0)
    add_block(g23, 16, P7_EDGES, 1, 0)

    sign_suite = [
        ("G15", 15, e15, 64),
        ("gluedG15_3", 45, normalize_edges(e15 + [(a + 15, b + 15) for a, b in e15] + [(a + 30, b + 30) for a, b in e15] + [(2, 17), (17, 32), (2, 32)]), 80),
        ("K5_TwinC4", nk5, ek5, 80),
        ("G_15a", 15, normalize_edges(g15a), 2),
        ("G_23", 23, normalize_edges(g23), 2),
    ]
    for r_i in range(100):
        nr, er = make_dense_2deg(rng.randint(8, 18), rng)
        sign_suite.append((f"Dense_{r_i}", nr, er, 4))

    suite_stats = {"graphs": 0, "sigma_checks": 0, "passed": 0, "failed": 0, "witnesses": []}
    for nm, ng, eg, cap in sign_suite:
        degs = graph_degrees(ng, eg)
        v2 = [v for v, d in enumerate(degs) if d == 2]
        assert is_2_degenerate(ng, eg)[0] and max(degs) <= 4
        if not v2:
            continue
        suite_stats["graphs"] += 1
        sigma_list = []
        if 2 ** len(v2) <= cap:
            for bits in product((0, 1), repeat=len(v2)):
                sigma_list.append({v: b for v, b in zip(v2, bits)})
        else:
            # include all-0, all-1, alternating, plus random
            sigma_list.append({v: 0 for v in v2})
            sigma_list.append({v: 1 for v in v2})
            sigma_list.append({v: i % 2 for i, v in enumerate(v2)})
            while len(sigma_list) < cap:
                sigma_list.append({v: rng.randint(0, 1) for v in v2})

        g_failed = False
        for sig in sigma_list:
            suite_stats["sigma_checks"] += 1
            sat_c, sol_c = solve_sign_no_mono(ng, eg, sig, "cadical195")
            if sat_c:
                ok, msg = check_sigmas_on_sol(ng, eg, sol_c, sig)
                assert ok, msg
            else:
                sat_g, _ = solve_sign_no_mono(ng, eg, sig, "glucose42")
                assert sat_g is False
                suite_stats["failed"] += 1
                suite_stats["witnesses"].append({"graph": nm, "n": ng, "m": len(eg), "sigmas": sig})
                g_failed = True
                break
        if not g_failed:
            suite_stats["passed"] += 1

    # 5C-3: Non-traceable / tree-star / cut-edge (2,3)-tight graphs (multi-copy K_{3,3} & Pet4m3 combinations)
    # Build 3 copies of Pet4-3e (each with 6 deg-3 vertices -> make 3 Pet4_with_1gap? Better: Pet4m3 has 6 deg-3 vertices -> join 3 copies with 1 edge or 2 edges?
    #Wait: Petersen is 10v, 15e (3-regular). Add ONLY 1 disjoint edge? No:
    # Start with Pet_block = Petersen (10v, 15e) + 1 non-edge? No, if you want a (2,3)-sparse block of 10v with maxdeg <= 4:
    # Petersen + 3 edges = 10v, 18e? Wait 10v -> 2*10 - 3 = 17! So Petersen + 2 edges (4 deg-4, 6 deg-3)!
    # Attach 3 copies of (Petersen + 2 non-edges) together!
    # In Petersen + 1 edge (10v, 16e: two deg-4, eight deg-3): we have 8 external ports per block -> can wire into tree or ring!
    pet_base = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ]
    # Note: adding 1 chord (0,2) gives 16e = 2*10 - 4 (1 pebble spare in the block!).
    # Wait: 4 blocks each of 10v, 17e (pet + (0,2) + (1,3)) has 6 deg-3 vertices per block (all 40v -> 68e), plus 3*3 = 9 cross edges = 77e = 2*40 - 3!
    s23_multi = []

    # 1. 4x(Pet + 2 edges) chain: each block b=0..3 has 10v, 17e = (2,3)-tight; total 40v, 77e = 2*40-3? Wait: if each block has 17e, 4*17 + 9 = 77 = 2*40-3!
    # Check 2-blocks adjacent: 20v, 17+17+3 = 37e = 2*20 - 3! Check ALL blocks subset: 10k vertices -> 17k + 3(k-1) = 20k - 3 = 2*(10k) - 3!
    e_4pet = []
    for b in range(4):
        off = 10 * b
        for u, v in pet_base + [(0, 2), (1, 3)]:
            e_4pet.append((off + u, off + v))
        if b < 3:
            # connect 3 deg-3 vertices of b ({4,5,6}) to 3 deg-3 vertices of b+1 ({7,8,9})
            e_4pet.extend([(off + 4, off + 17), (off + 5, off + 18), (off + 6, off + 19)])
    e_4pet = normalize_edges(e_4pet)
    assert not is_2_degenerate(40, e_4pet)[0] and is_23_sparse(40, e_4pet) and max(graph_degrees(40, e_4pet)) <= 4
    s23_multi.append(("4xPet_chain_40v", 40, e_4pet))

    # 2. Star of 4 K3,3 blocks around a central hub K3,3 (5 blocks total = 30v, 5*9 + 12? Wait 2*30 - 3 = 57, 5*9=45 + 12 = 57!)
    # Wait central K3,3 only has 6 free slots (each deg 3 -> max 1 edge each -> can take 2 edges from 3 blocks OR 3 leaves each + ...):
    # Star with center K_{3,3} (block 0) connected by 2 edges each to 3 leaf K_{3,3} blocks (blocks 1,2,3) -> 4*6=24v, 4*9 + 6 = 42e = 2*24 - 6! Plus 3 internal edges? Keep it 42e = (2,3)-sparse!
    # Wait to make it (2,3)-tight (45e): make a star of 3 leaves (blocks 1,2,3) joined to center block 0 by 3? No center has only 6 slots -> 2 edges to each leaf = 6 edges, plus 1 edge between leaf 1-2, 2-3, 1-3 -> 45e = 2*24 - 3!
    e_star_k33 = []
    for b in range(4):
        for i in range(3):
            for j in range(3):
                e_star_k33.append((6 * b + i, 6 * b + 3 + j))
    # block 0 gives 2 slots to block 1 ((0,6),(1,7)), 2 slots to block 2 ((2,12),(3,13)), 2 slots to block 3 ((4,18),(5,19))
    e_star_k33 += [(0, 6), (1, 7), (2, 12), (3, 13), (4, 18), (5, 19)]
    # add ring across leaves: (8,14), (15,20), (21,9)
    e_star_k33 += [(8, 14), (15, 20), (21, 9)]
    e_star_k33 = normalize_edges(e_star_k33)
    assert not is_2_degenerate(24, e_star_k33)[0] and is_23_sparse(24, e_star_k33) and max(graph_degrees(24, e_star_k33)) <= 4
    s23_multi.append(("Star_4xK33_24v", 24, e_star_k33))

    # 3. 3-edge-cut / cut-bridge non-traceable cubic construction:
    # A 3-regular graph with a 3-star of bridges (bridge-tree having vertex of deg 3, hence non-traceable!) expanded by K_{3,3}-or-Pet:
    # Wait: take 4 blocks of (K_{3,3} - 1 vertex? No: take 1 central vertex? Center vertex deg 3 joined to 3 leaf blocks of K_{3,3}-e (Wait: K_{3,3} has all deg 3; remove 1 edge (0,3) -> deg 2 at 0,3 -> join 0 to center, 3 elsewhere)
    # Better: classic non-traceable cubic graph on 18v: vertex 0 (deg 3) connected by 3 bridges to 3 copies of (Petersen minus 1 vertex? 9v)! Wait Petersen minus 1 vertex has THREE deg-2 vertices!
    # Wait: Petersen minus 1 vertex = 9v, 12e (three deg-2 vertices u1,u2,u3, six deg-3 vertices). Connect u1-u2 by an edge -> leaves u3 of deg 2 -> connect u3 to central vertex 0! Wait: u3-0 is a bridge, and u1,u2 have deg 3 -> 3 bridges meeting at central vertex 0 gives 1 + 3*9 = 28v, 3-regular (3+3*13=42e)!
    # That 28v 3-regular graph has 3 bridges sharing vertex 0 -> ANY spanning path/trail can traverse at most 2 of the 3 bridges! Not even 3-regular is needed, add chords inside leaves to hit Delta=4 & (2,3)-sparse!
    # Wait: inside each 9-vertex block (deg 2 at u1, u2, u3): add 2 disjoint edges (Wait: u1, u2, u3 are non-adj pair in Petersen minus v9: specifically neighbors of v9=(4,9)? Let's use v=9 deleted -> nbrs in Petersen are {4, 6, 7}! Check pairs among {4, 6, 7}: NO edges! Add chord (4,6) -> leaves 4,6 deg 3, 7 deg 2! Plus add another non-edge chord inside to hit Delta=4!)
    # Let's check: Petersen - {9} has 9v, 12e (sum deg = 24, min=2). Add chord (4,6) -> 13e; add chord (0,2) -> 14e! Total 9v, 14e (2*9-4 = 14 -> 1 spare pebble!), degrees: 0:4, 1:3, 2:4, 3:3, 4:3, 5:3, 6:3, 7:2, 8:3 -> Wait 7 is ONLY deg 2, connect 7 to central vertex c=27 (for 3 leaves -> 3*9+1 = 28v, 3*14+3 = 45e)! Still (2,3)-sparse, NOT 2-deg (each leaf is 9v, 14e with 7 deg-3 and 2 deg-4 after joining to central vertex 27!!)!
    e_nontrace = []
    # vertices 0..8 = leaf0, 9..17 = leaf1, 18..26 = leaf2, 27 = central hub (deg 3!)
    p9 = [e for e in pet_base if 9 not in e] + [(4, 6), (0, 2)]
    for b in range(3):
        off = 9 * b
        for u, v in p9:
            e_nontrace.append((off + u, off + v))
        e_nontrace.append((27, off + 7))
    e_nontrace = normalize_edges(e_nontrace)
    assert not is_2_degenerate(28, e_nontrace)[0] and is_23_sparse(28, e_nontrace) and max(graph_degrees(28, e_nontrace)) <= 4
    s23_multi.append(("NonTraceable_3PetLeaf_28v", 28, e_nontrace))

    s23_res = {}
    for nm, n, es in s23_multi:
        with IncrementalTwoLF(n, es, "cadical195") as S:
            sat, col = S.solve()
            if sat:
                assert verify_2lf(n, es, col)[0]
            s23_res[nm] = {"n": n, "m": len(es), "degs_min_max": [min(graph_degrees(n, es)), max(graph_degrees(n, es))], "la2": sat}

    return {
        "gstar_D10_closures": gstar_closures,
        "sign_no_mono_suite": suite_stats,
        "sparse23_nontraceable_multi": s23_res,
    }


def main():
    t0 = time.time()
    rng = random.Random(20261205)

    p5a = run_part5a_is_case5c(rng)
    t1 = time.time()
    p5b = run_part5b_two_gap_sliding(rng)
    t2 = time.time()
    p5c = run_part5c_signnomono_and_sparse23(rng)
    t3 = time.time()

    out = {
        "runtime_sec": round(t3 - t0, 3),
        "phase_timings_sec": {
            "part5a_is_case5c": round(t1 - t0, 3),
            "part5b_two_gap_sliding": round(t2 - t1, 3),
            "part5c_signnomono_sparse23": round(t3 - t2, 3),
        },
        "part5a_is_case5c": p5a,
        "part5b_two_gap_sliding": p5b,
        "part5c_signnomono_and_sparse23": p5c,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Wrote {OUT_PATH} cleanly in {out['runtime_sec']}s")
    print("Part 5A invariants:", json.dumps({k: {kk: vv for kk, vv in v.items() if kk != "witnesses"} for k, v in p5a["invariants"].items()}))
    print("Part 5B 2-gap sliding:", json.dumps(p5b))
    print("Part 5C Gstar closures:", {k: v for k, v in p5c["gstar_D10_closures"].items() if k != "witnesses"})
    print("Part 5C SignNoMono suite:", {k: v for k, v in p5c["sign_no_mono_suite"].items() if k != "witnesses"})
    print("Part 5C sparse23 multi:", p5c["sparse23_nontraceable_multi"])


if __name__ == "__main__":
    main()
