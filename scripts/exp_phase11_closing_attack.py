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
    count_cycles,
    has_bichrom_flip_from_v,
    is_23_sparse,
)
from exp_phase6_l_cascade import gen_twinc4_heavy_2deg, get_13_benchmarks
from exp_phase7_full_attack import gen_glued, gen_k23e
from exp_phase8_pin_forest import build_twinc4_clash
from exp_phase10_global_attack import (
    FOUND_ZERO_NOBAD_MINCE,
    adj_sets,
    delete_vertices,
    initial_acyclic_partition,
)
from exp_phase6_l_cascade import random_2deg_order
from sat_2lf import IncrementalTwoLF, is_2_degenerate, normalize_edges, solve_2lf, verify_2lf

OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase11_closing_attack.json",
)

SEED = 202611066


# ---------------------------------------------------------------------------
# Sparsity Pebble Games & Matroid Partition Initialization
# ---------------------------------------------------------------------------


def is_22_sparse(n: int, edges: list[tuple[int, int]]) -> bool:
    """Exact (2,2)-sparsity check via Lee-Streinu pebble game (|E(H)| <= 2|H|-2)."""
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
        while pebbles[u] + pebbles[v] < 3:
            if pebbles[u] < 2 and collect(u, {u, v}):
                continue
            if pebbles[v] < 2 and collect(v, {u, v}):
                continue
            return False
        if pebbles[u] > 0:
            pebbles[u] -= 1
            dir_adj[u].append(v)
        else:
            pebbles[v] -= 1
            dir_adj[v].append(u)
    return True


def _sanity_test_pebble_games():
    k4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    assert is_22_sparse(4, k4) is True
    assert is_23_sparse(4, k4) is False
    k5_minus_e = [(i, j) for i in range(5) for j in range(i + 1, 5) if not (i == 0 and j == 4)]
    assert is_22_sparse(5, k5_minus_e) is False
    assert is_23_sparse(5, k5_minus_e) is False
    k33 = [(i, 3 + j) for i in range(3) for j in range(3)]
    assert is_22_sparse(6, k33) is True
    assert is_23_sparse(6, k33) is True


def build_g_star_22_sparse():
    """C_3 union 3 x (K_5 - 2e): 15v, 27e, (2,2)-sparse, NOT (2,3)-sparse, Delta=4, delta=3, la=3."""
    edges = [(0, 1), (1, 2), (0, 2)]
    for root in (0, 1, 2):
        base = 3 + 4 * root
        vs = [base, base + 1, base + 2, base + 3]
        for i in range(4):
            for j in range(i + 1, 4):
                edges.append((vs[i], vs[j]))
        edges.append((root, vs[0]))
        edges.append((root, vs[1]))
    es = normalize_edges(edges)
    degs = graph_degrees(15, es)
    assert len(es) == 27 and min(degs) == 3 and max(degs) == 4
    assert is_22_sparse(15, es) is True
    assert is_23_sparse(15, es) is False
    return 15, es


def forest_info(n: int, edges: list[tuple[int, int]], col: list[int] | tuple[int, ...], c: int):
    adj = [[] for _ in range(n)]
    deg = [0] * n
    for i, (u, v) in enumerate(edges):
        if col[i] == c:
            adj[u].append((v, i))
            adj[v].append((u, i))
            deg[u] += 1
            deg[v] += 1
    comp = [-1] * n
    cid = 0
    for s in range(n):
        if comp[s] != -1:
            continue
        q = deque([s])
        comp[s] = cid
        while q:
            u = q.popleft()
            for v, _ in adj[u]:
                if comp[v] == -1:
                    comp[v] = cid
                    q.append(v)
        cid += 1
    return deg, comp, adj


def path_in_forest(adj, u: int, v: int):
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


def is_2forest_acyclic(n: int, edges: list[tuple[int, int]], col: list[int] | tuple[int, ...]) -> bool:
    """Fast exact acyclicity check of BOTH color-0 and color-1 forests via union-find."""
    for c in (0, 1):
        parent = list(range(n))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        for i, (u, v) in enumerate(edges):
            if col[i] != c:
                continue
            ru, rv = find(u), find(v)
            if ru == rv:
                return False
            parent[ru] = rv
    return True


def edmonds_2forest_partition(n: int, edges: list[tuple[int, int]]) -> list[int]:
    """Find an exact acyclic 2-forest partition (F0, F1) for any (2,2)-sparse graph via matroid partition."""
    col = [-1] * len(edges)
    for new_e, (nu, nv) in enumerate(edges):
        # Try direct insertion into color 0 or color 1
        placed = False
        for c in (0, 1):
            _, comp_c, _ = forest_info(n, edges[: new_e + 1], col[:new_e] + [-1], c)
            if comp_c[nu] != comp_c[nv]:
                col[new_e] = c
                placed = True
                break
        if placed:
            continue
        # Otherwise run Edmonds augmenting path from new_e via exchange digraph on edges[:new_e]
        d0, c0, adj0 = forest_info(n, edges[:new_e], col[:new_e], 0)
        d1, c1, adj1 = forest_info(n, edges[:new_e], col[:new_e], 1)
        adjs = [adj0, adj1]
        comps = [c0, c1]
        q = deque()
        parent = {}
        for c in (0, 1):
            p_edges = path_in_forest(adjs[c], nu, nv)
            assert p_edges is not None
            for fe in p_edges:
                st = (fe, c)  # wish to flip fe FROM c TO 1-c (making room for new_e in c)
                if st not in parent:
                    parent[st] = (None, c)
                    q.append(st)
        found = None
        while q and found is None:
            e, c = q.popleft()
            oc = 1 - c
            eu, ev = edges[e]
            if comps[oc][eu] != comps[oc][ev]:
                found = (e, c)
                break
            p_edges = path_in_forest(adjs[oc], eu, ev)
            assert p_edges is not None
            for fe in p_edges:
                st = (fe, oc)
                if st not in parent:
                    parent[st] = (e, c)
                    q.append(st)
        assert found is not None, "Graph is not 2-arboricity! Failed (2,2)-sparsity."
        cur = found
        init_c = None
        while cur[0] is not None:
            e, c = cur
            col[e] = 1 - c
            prev = parent[cur]
            if prev[0] is None:
                init_c = prev[1]
                break
            cur = prev
        col[new_e] = init_c
        assert is_2forest_acyclic(n, edges[: new_e + 1], col[: new_e + 1])
    assert is_2forest_acyclic(n, edges, col)
    return col


# ---------------------------------------------------------------------------
# Generators for (2,3)-sparse Delta=4, delta=3 graphs (non-2-degenerate)
# ---------------------------------------------------------------------------


def build_s23_non2deg_pool(rng: random.Random, target: int = 150) -> list[tuple[str, int, list[tuple[int, int]]]]:
    out = []

    def add_if_valid(nm, n, edges):
        es = normalize_edges(edges)
        degs = graph_degrees(n, es)
        if not degs or min(degs) < 3 or max(degs) != 4:
            return False
        if is_2_degenerate(n, es)[0]:
            return False
        if not is_23_sparse(n, es):
            return False
        out.append((nm, n, es))
        return True

    # 1. Glued K_{3,3} chains and triangles (~35 graphs)
    for k in (2, 3, 4, 5):
        for trial in range(15):
            if len(out) >= 35:
                break
            es = []
            degs = [0] * (6 * k)
            for b in range(k):
                for i in range(3):
                    for j in range(3):
                        es.append((6 * b + i, 6 * b + 3 + j))
                        degs[6 * b + i] += 1
                        degs[6 * b + 3 + j] += 1
            for b in range(k - 1):
                a_cands = [6 * b + j for j in range(6) if degs[6 * b + j] < 4]
                b_cands = [6 * (b + 1) + j for j in range(6) if degs[6 * (b + 1) + j] < 4]
                rng.shuffle(a_cands)
                rng.shuffle(b_cands)
                cnt = rng.choice([2, 3])
                for u, v in zip(a_cands[:cnt], b_cands[:cnt]):
                    es.append((u, v))
                    degs[u] += 1
                    degs[v] += 1
            # Extra sparse cross edges within slack
            cands = [v for v in range(6 * k) if degs[v] < 4]
            rng.shuffle(cands)
            for idx in range(0, len(cands) - 1, 2):
                if len(es) >= 2 * 6 * k - 3:
                    break
                u, v = cands[idx], cands[idx + 1]
                if u != v and (u, v) not in es and (v, u) not in es:
                    es2 = es + [(u, v)]
                    if is_23_sparse(6 * k, normalize_edges(es2)):
                        es = es2
                        degs[u] += 1
                        degs[v] += 1
            add_if_valid(f"k33_{k}x_{trial}", 6 * k, es)

    # 2. Petersen + 1-factor - 3 edges (~30 graphs)
    petersen = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ]
    pet4 = normalize_edges(petersen + [(0, 3), (1, 4), (2, 5), (6, 7), (8, 9)])
    pet_cnt = 0
    for trial in range(120):
        if pet_cnt >= 30:
            break
        rem = set(rng.sample(range(20), 3))
        es = [pet4[i] for i in range(20) if i not in rem]
        if add_if_valid(f"pet4m3_{pet_cnt}", 10, es):
            pet_cnt += 1

    # 3. Random Laman / Henneberg-2 extensions from K_{3,3} keeping delta>=3, Delta<=4, (2,3)-sparse (~45 graphs)
    hb_cnt = 0
    for trial in range(250):
        if hb_cnt >= 45:
            break
        n = 6
        es = [(i, 3 + j) for i in range(3) for j in range(3)]
        degs = [3] * 6
        target_n = rng.randint(8, 16)
        ok_build = True
        while n < target_n:
            # Prefer splitting an edge (x, y) on vertices with deg<4 -> H2 preserves deg(x), deg(y), new u deg=3!
            # Wait: splitting edge (x, y) and connecting new u to z (deg[z]<4) keeps deg(x), deg(y) SAME and raises deg(z)+1!
            split_cands = []
            for idx, (x, y) in enumerate(es):
                adj_u = {v for a, b in es for v in ((b,) if a == x else (a,) if b == x else ())}
                adj_v = {v for a, b in es for v in ((b,) if a == y else (a,) if b == y else ())}
                for z in range(n):
                    if z != x and z != y and degs[z] < 4:
                        split_cands.append((idx, x, y, z))
            if not split_cands:
                ok_build = False
                break
            idx, x, y, z = rng.choice(split_cands)
            nes = list(es)
            nes.pop(idx)
            nes.extend([(x, n), (y, n), (z, n)])
            degs[z] += 1
            degs.append(3)
            n += 1
            es = normalize_edges(nes)
        if not ok_build:
            continue
        # Optionally add 1-2 extra edges up to |E| <= 2n-3
        for _ in range(4):
            if len(es) >= 2 * n - 3:
                break
            eset = set(es)
            lows = [v for v in range(n) if degs[v] < 4]
            if len(lows) < 2:
                break
            a, b = rng.sample(lows, 2)
            if a > b:
                a, b = b, a
            if (a, b) not in eset:
                es2 = normalize_edges(es + [(a, b)])
                if is_23_sparse(n, es2):
                    es = es2
                    degs[a] += 1
                    degs[b] += 1
        if add_if_valid(f"henn_{hb_cnt}", n, es):
            hb_cnt += 1

    # 4. Random 3/4-regular (degree seq of 4s and 3s) minus edges -> (2,3)-sparse (~40 graphs to reach >=150)
    reg_cnt = 0
    attempts = 0
    while len(out) < target and attempts < 2000:
        attempts += 1
        n = rng.randint(8, 15)
        # Random edge pool, keep max deg 4, try reaching 2n-3 edges while (2,3)-sparse and min deg >= 3
        es = []
        degs = [0] * n
        all_pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(all_pairs)
        for u, v in all_pairs:
            if degs[u] < 4 and degs[v] < 4 and len(es) < 2 * n - 3:
                es2 = es + [(u, v)]
                if is_23_sparse(n, es2):
                    es = es2
                    degs[u] += 1
                    degs[v] += 1
        if add_if_valid(f"rand_s23_{reg_cnt}", n, es):
            reg_cnt += 1

    return out


# ---------------------------------------------------------------------------
# Part 11A: Sparsity Frontier & Simultaneous Deg-2 Invariants
# ---------------------------------------------------------------------------


def cross_check_unsat(n: int, edges: list[tuple[int, int]], setup_fn):
    with IncrementalTwoLF(n, edges, solver_name="glucose42") as sg:
        act = sg._new_var()
        setup_fn(sg, act)
        sat_g, _ = sg.solve(assumptions=[act])
        return sat_g


def run_part11a(rng: random.Random) -> dict:
    _sanity_test_pebble_games()

    # 1. Negative control G*
    n_star, e_star = build_g_star_22_sparse()
    with IncrementalTwoLF(n_star, e_star, "cadical195") as S:
        sat_c, _ = S.solve()
    with IncrementalTwoLF(n_star, e_star, "glucose42") as Sg:
        sat_g, _ = Sg.solve()
    assert sat_c is False and sat_g is False
    g_star_info = {
        "n": n_star,
        "m": len(e_star),
        "is_22_sparse": True,
        "is_23_sparse": False,
        "min_deg": min(graph_degrees(n_star, e_star)),
        "max_deg": max(graph_degrees(n_star, e_star)),
        "cadical_sat": sat_c,
        "glucose_sat": sat_g,
    }

    # 2. (2,3)-sparse Delta=4, delta=3 pool
    s23_pool = build_s23_non2deg_pool(rng, target=150)
    s23_pass = 0
    s23_fail = []
    for nm, n, es in s23_pool:
        with IncrementalTwoLF(n, es, "cadical195") as S:
            sat, col = S.solve()
            if sat:
                assert verify_2lf(n, es, col)[0]
                s23_pass += 1
            else:
                sat_g = cross_check_unsat(n, es, lambda _s, _a: None)
                s23_fail.append({"name": nm, "n": n, "m": len(es), "glucose_sat": sat_g})

    # 3. 2-degenerate Delta<=4 pool (~150 graphs) for I1_mono, I_all_indep_deg2_bichrom, I2_TwinC4
    benches = get_13_benchmarks()
    bench_by_name = {nm: (nm, n, es) for nm, n, es in benches}
    pool_2deg = []
    for nm, n, es in benches:
        pool_2deg.append((nm, n, es))
    for nm, n, es in FOUND_ZERO_NOBAD_MINCE:
        pool_2deg.append((nm, n, es))
        adj = adj_sets(n, es)
        degs = [len(adj[v]) for v in range(n)]
        for p in range(n):
            d2 = [v for v in adj[p] if degs[v] == 2]
            if len(d2) == 2:
                rn, res, _ = delete_vertices(n, es, set(d2))
                pool_2deg.append((f"{nm}_G12_{p}", rn, res))
                break
    cnm, cn, ces, _ = build_twinc4_clash()
    pool_2deg.append((cnm, cn, ces))
    for i in range(32):
        n, es = gen_k23e(rng.randint(10, 22), rng, 0.0)
        pool_2deg.append((f"k23e_max_{i}", n, es))
    for i in range(32):
        n, es = gen_k23e(rng.randint(10, 22), rng, 0.25)
        pool_2deg.append((f"nonmax_{i}", n, es))
    for i in range(35):
        n, es = gen_glued(rng, bench_by_name)
        pool_2deg.append((f"glued_{i}", n, es))
    for i in range(32):
        n, es = gen_twinc4_heavy_2deg(rng.randint(10, 22), rng)
        pool_2deg.append((f"twinc4_{i}", n, es))

    i1_mono_q = i1_mono_sat = i1_mono_unsat = 0
    i1_mono_wits = []

    all_ind_full_q = all_ind_full_sat = all_ind_full_unsat = 0
    max_ind_q = max_ind_sat = max_ind_unsat = 0
    ind_unsat_wits = []

    i2_tc4_q = i2_tc4_sat = i2_tc4_unsat = 0
    i2_tc4_wits = []

    for nm, n, es in pool_2deg:
        adj = adj_sets(n, es)
        degs = [len(adj[v]) for v in range(n)]
        v2s = [v for v, d in enumerate(degs) if d == 2]
        if not v2s:
            continue

        with IncrementalTwoLF(n, es, "cadical195") as S:
            # I1_mono
            for v in v2s[:6]:
                i1_mono_q += 1
                act = S._new_var()
                rv, bv = S.deg2_mono_vars(v)
                S.solver.add_clause([-act, rv, bv])
                ok, _ = S.solve(assumptions=[act])
                if ok:
                    i1_mono_sat += 1
                else:
                    i1_mono_unsat += 1
                    sat_g = cross_check_unsat(
                        n, es, lambda sg, a, vv=v: sg.solver.add_clause([-a, *sg.deg2_mono_vars(vv)])
                    )
                    if len(i1_mono_wits) < 5:
                        i1_mono_wits.append({"name": nm, "n": n, "m": len(es), "v": v, "glucose_sat": sat_g})

            # Independent deg-2 set
            v2_is_indep = all(w not in adj[u] for i, u in enumerate(v2s) for w in v2s[i + 1 :])
            if v2_is_indep:
                ind_set = list(v2s)
            else:
                # Greedy MIS preferring smallest sum of neighbor degs
                rem = sorted(v2s, key=lambda v: len(adj[v]))
                ind_set = []
                blocked = set()
                for v in rem:
                    if v not in blocked:
                        ind_set.append(v)
                        blocked.add(v)
                        blocked.update(adj[v])
            if len(ind_set) >= 1:
                act = S._new_var()
                for v in ind_set:
                    S.add_bichrom_deg2_clause(v, act_var=act)
                ok, _ = S.solve(assumptions=[act])
                max_ind_q += 1
                if v2_is_indep:
                    all_ind_full_q += 1
                if ok:
                    max_ind_sat += 1
                    if v2_is_indep:
                        all_ind_full_sat += 1
                else:
                    max_ind_unsat += 1
                    if v2_is_indep:
                        all_ind_full_unsat += 1
                    sat_g = cross_check_unsat(
                        n,
                        es,
                        lambda sg, a, vs=ind_set: [sg.add_bichrom_deg2_clause(vv, act_var=a) for vv in vs],
                    )
                    if len(ind_unsat_wits) < 5:
                        ind_unsat_wits.append(
                            {
                                "name": nm,
                                "n": n,
                                "m": len(es),
                                "full_v2_indep": v2_is_indep,
                                "ind_set": ind_set,
                                "glucose_sat": sat_g,
                            }
                        )

            # I2_TwinC4: >= 2 disjoint non-adjacent deg-2 pairs
            if len(v2s) >= 4:
                nonadj_pairs = [
                    (u, w)
                    for i, u in enumerate(v2s)
                    for w in v2s[i + 1 :]
                    if w not in adj[u]
                ]
                chosen_disjoint = None
                for i, (p1, w1) in enumerate(nonadj_pairs[:25]):
                    s1 = {p1, w1}
                    for p2, w2 in nonadj_pairs[i + 1 :]:
                        if p2 not in s1 and w2 not in s1:
                            chosen_disjoint = ((p1, w1), (p2, w2))
                            break
                    if chosen_disjoint is not None:
                        break
                if chosen_disjoint is not None:
                    (p1, w1), (p2, w2) = chosen_disjoint
                    i2_tc4_q += 1
                    act = S._new_var()
                    S.add_pair_forbid(p1, w1, mode="same", act_var=act)
                    S.add_pair_forbid(p2, w2, mode="same", act_var=act)
                    ok, _ = S.solve(assumptions=[act])
                    if ok:
                        i2_tc4_sat += 1
                    else:
                        i2_tc4_unsat += 1
                        sat_g = cross_check_unsat(
                            n,
                            es,
                            lambda sg, a, a1=p1, b1=w1, a2=p2, b2=w2: (
                                sg.add_pair_forbid(a1, b1, "same", a),
                                sg.add_pair_forbid(a2, b2, "same", a),
                            ),
                        )
                        if len(i2_tc4_wits) < 5:
                            i2_tc4_wits.append(
                                {"name": nm, "n": n, "m": len(es), "pair1": [p1, w1], "pair2": [p2, w2], "glucose_sat": sat_g}
                            )

    return {
        "g_star_22_sparse_la3": g_star_info,
        "s23_non2deg": {
            "graphs_tested": len(s23_pool),
            "la2_pass": s23_pass,
            "fail": s23_fail,
        },
        "two_deg_invariants": {
            "graphs_tested": len(pool_2deg),
            "i1_mono": {"queries": i1_mono_q, "sat": i1_mono_sat, "unsat": i1_mono_unsat, "witnesses": i1_mono_wits},
            "all_v2_indep_bichrom": {"queries": all_ind_full_q, "sat": all_ind_full_sat, "unsat": all_ind_full_unsat},
            "max_indep_v2_bichrom": {"queries": max_ind_q, "sat": max_ind_sat, "unsat": max_ind_unsat, "witnesses": ind_unsat_wits},
            "i2_twinc4": {"queries": i2_tc4_q, "sat": i2_tc4_sat, "unsat": i2_tc4_unsat, "witnesses": i2_tc4_wits},
        },
    }, s23_pool


# ---------------------------------------------------------------------------
# Part 11B: Graphic Matroid-Exchange Augmenting-Chain Theorem on 2-Forests
# ---------------------------------------------------------------------------


def excess_phi_2f(n: int, d0: list[int], d1: list[int]) -> int:
    return sum((d0[v] - 2 if d0[v] > 2 else 0) + (d1[v] - 2 if d1[v] > 2 else 0) for v in range(n))


def build_exchange_digraph(n: int, edges: list[tuple[int, int]], col: list[int] | tuple[int, ...]):
    d0, c0, adj0 = forest_info(n, edges, col, 0)
    d1, c1, adj1 = forest_info(n, edges, col, 1)
    adjs = [adj0, adj1]
    comps = [c0, c1]
    degs = [d0, d1]
    m = len(edges)
    out_arcs = [[] for _ in range(m)]
    is_sink = [False] * m
    for e, (u, v) in enumerate(edges):
        oc = 1 - col[e]
        if comps[oc][u] != comps[oc][v]:
            is_sink[e] = True
        else:
            p = path_in_forest(adjs[oc], u, v)
            assert p is not None
            out_arcs[e] = p
    return degs, out_arcs, is_sink


def find_reducing_single_chain(
    n: int,
    edges: list[tuple[int, int]],
    col: list[int] | tuple[int, ...],
    max_len: int = 12,
    max_expansions: int = 4000,
    allow_equal: bool = False,
):
    """
    Search D(F0, F1) for a single open directed path (starting at an excess vertex and ending at a sink)
    or a single directed cycle (touching an excess vertex) whose simultaneous edge-flip preserves acyclicity
    of BOTH F0 and F1 and achieves phi_new < phi (or <= phi if allow_equal=True).
    """
    degs, out_arcs, is_sink = build_exchange_digraph(n, edges, col)
    phi0 = excess_phi_2f(n, degs[0], degs[1])

    def test_flip(chain):
        nc = list(col)
        nd0 = list(degs[0])
        nd1 = list(degs[1])
        for e in chain:
            c = nc[e]
            nc[e] = 1 - c
            u, v = edges[e]
            if c == 0:
                nd0[u] -= 1; nd0[v] -= 1; nd1[u] += 1; nd1[v] += 1
            else:
                nd1[u] -= 1; nd1[v] -= 1; nd0[u] += 1; nd0[v] += 1
        nphi = excess_phi_2f(n, nd0, nd1)
        if not (nphi < phi0 or (allow_equal and nphi == phi0)):
            return None
        if not is_2forest_acyclic(n, edges, nc):
            return None
        return nphi, tuple(nc)

    starts = [
        e
        for e, (u, v) in enumerate(edges)
        if degs[col[e]][u] > 2 or degs[col[e]][v] > 2
    ]

    # 1. BFS for shortest strictly reducing OPEN directed paths in D(F0, F1)
    q = deque()
    for e in starts:
        q.append((e, (e,), frozenset([e])))
    exp = 0
    while q and exp < max_expansions:
        cur, path, pset = q.popleft()
        exp += 1
        if is_sink[cur]:
            res = test_flip(path)
            if res is not None:
                return ("OPEN_PATH", len(path), res[0], res[1])
        if len(path) >= max_len:
            continue
        for nxt in out_arcs[cur]:
            if nxt not in pset:
                q.append((nxt, path + (nxt,), pset | {nxt}))

    # 2. BFS for shortest reducing directed CYCLES in D(F0, F1) starting from starts
    q2 = deque()
    for e in starts:
        for nxt in out_arcs[e]:
            if nxt != e:
                q2.append((e, nxt, (e, nxt), frozenset([e, nxt])))
    exp2 = 0
    while q2 and exp2 < max_expansions:
        s0, cur, path, pset = q2.popleft()
        exp2 += 1
        if s0 in out_arcs[cur]:
            res = test_flip(path)
            if res is not None:
                return ("CYCLE", len(path), res[0], res[1])
        if len(path) >= max_len:
            continue
        for nxt in out_arcs[cur]:
            if nxt not in pset:
                q2.append((s0, nxt, path + (nxt,), pset | {nxt}))

    return None


def solve_matroid_chain(n: int, edges: list[tuple[int, int]], init_col: list[int]):
    cur = tuple(init_col)
    assert is_2forest_acyclic(n, edges, cur)
    d0, _, _ = forest_info(n, edges, cur, 0)
    d1, _, _ = forest_info(n, edges, cur, 1)
    phi = excess_phi_2f(n, d0, d1)
    if phi == 0:
        assert verify_2lf(n, edges, cur)[0]
        return "INIT_ZERO", 0, 0, 0, 0, None

    open_steps = 0
    cyc_steps = 0
    max_p = 0
    max_c = 0
    direct_only = True

    while phi > 0:
        mv = find_reducing_single_chain(n, edges, cur, max_len=12, max_expansions=4000, allow_equal=False)
        if mv is not None:
            kind, ln, nphi, ncur = mv
            cur = ncur
            phi = nphi
            if kind == "OPEN_PATH":
                open_steps += 1
                max_p = max(max_p, ln)
            else:
                cyc_steps += 1
                max_c = max(max_c, ln)
            continue

        # Fallback: short plateau chain BFS in case of flat phi
        direct_only = False
        vis = {cur}
        q = deque([(cur, 0)])
        improved = None
        while q and len(vis) < 250:
            st, dist = q.popleft()
            degs, out_arcs, is_sink = build_exchange_digraph(n, edges, st)
            # Enumerate up to ~80 equal/better single chains from st
            # Collect <=4 length chains quickly via find_reducing_single_chain on allow_equal=True isn't all; use bounded DFS
            cands_eq = []
            starts = [e for e, (u, v) in enumerate(edges) if degs[st[e]][u] > 2 or degs[st[e]][v] > 2]

            def dfs_eq(node, path, pset, s0, is_cyc_mode):
                if len(cands_eq) >= 60:
                    return
                if (not is_cyc_mode and is_sink[node]) or (is_cyc_mode and s0 in out_arcs[node]):
                    nc = list(st)
                    nd0 = list(degs[0]); nd1 = list(degs[1])
                    for e in path:
                        c = nc[e]; nc[e] = 1 - c; u, v = edges[e]
                        if c == 0:
                            nd0[u] -= 1; nd0[v] -= 1; nd1[u] += 1; nd1[v] += 1
                        else:
                            nd1[u] -= 1; nd1[v] -= 1; nd0[u] += 1; nd0[v] += 1
                    nphi = excess_phi_2f(n, nd0, nd1)
                    if nphi <= phi and is_2forest_acyclic(n, edges, nc):
                        cands_eq.append((nphi, tuple(nc), ("CYCLE" if is_cyc_mode else "OPEN_PATH"), len(path)))
                if len(path) >= 6:
                    return
                for nxt in out_arcs[node]:
                    if nxt not in pset:
                        dfs_eq(nxt, path + (nxt,), pset | {nxt}, s0, is_cyc_mode)

            for e in starts:
                dfs_eq(e, (e,), frozenset([e]), e, False)
                dfs_eq(e, (e,), frozenset([e]), e, True)
            for nphi, nst, kind, ln in cands_eq:
                if nphi < phi:
                    improved = (nphi, nst, kind, ln)
                    break
                if nst not in vis:
                    vis.add(nst)
                    q.append((nst, dist + 1))
            if improved is not None:
                break

        if improved is None:
            return "STUCK", open_steps, cyc_steps, max_p, max_c, {
                "phi_rem": phi,
                "col_stuck": list(cur),
            }
        nphi, ncur, kind, ln = improved
        cur = ncur
        phi = nphi
        if kind == "OPEN_PATH":
            open_steps += 1
            max_p = max(max_p, ln)
        else:
            cyc_steps += 1
            max_c = max(max_c, ln)

    assert verify_2lf(n, edges, cur)[0]
    return ("DIRECT_STRICT_OK" if direct_only else "PLATEAU_CHAIN_OK"), open_steps, cyc_steps, max_p, max_c, None


def run_part11b(rng: random.Random, s23_pool: list[tuple[str, int, list[tuple[int, int]]]]) -> dict:
    benches = get_13_benchmarks()
    bench_by_name = {nm: (nm, n, es) for nm, n, es in benches}
    cases = []
    for nm, n, es in benches:
        cases.append(("bench_13", nm, n, es, initial_acyclic_partition(n, es, random_2deg_order(n, es, rng))))
    for nm, n, es in FOUND_ZERO_NOBAD_MINCE:
        cases.append(("zero_nobad_mince", nm, n, es, initial_acyclic_partition(n, es, random_2deg_order(n, es, rng))))
    for i in range(40):
        n, es = gen_k23e(rng.randint(10, 20), rng, 0.0)
        cases.append(("k23e_max_40", f"k23e_{i}", n, es, initial_acyclic_partition(n, es, random_2deg_order(n, es, rng))))
    for i in range(40):
        n, es = gen_k23e(rng.randint(10, 20), rng, 0.25)
        cases.append(("nonmax_40", f"nonmax_{i}", n, es, initial_acyclic_partition(n, es, random_2deg_order(n, es, rng))))
    for i in range(40):
        n, es = gen_glued(rng, bench_by_name)
        cases.append(("glued_40", f"glued_{i}", n, es, initial_acyclic_partition(n, es, random_2deg_order(n, es, rng))))
    for i in range(14):
        n, es = gen_twinc4_heavy_2deg(rng.randint(10, 20), rng)
        cases.append(("twinc4_14", f"tc4_{i}", n, es, initial_acyclic_partition(n, es, random_2deg_order(n, es, rng))))
    for nm, n, es in s23_pool[:30]:
        cases.append(("s23_delta3_30", nm, n, es, edmonds_2forest_partition(n, es)))

    stats = defaultdict(
        lambda: {
            "total": 0,
            "init_zero": 0,
            "direct_strict_ok": 0,
            "plateau_chain_ok": 0,
            "stuck": 0,
            "open_steps": 0,
            "cycle_steps": 0,
            "max_path_len": 0,
            "max_cycle_len": 0,
        }
    )
    stuck_witnesses = []
    for grp, nm, n, es, col0 in cases:
        st, os_, cs_, mp, mc, sw = solve_matroid_chain(n, es, col0)
        s = stats[grp]
        s["total"] += 1
        s["open_steps"] += os_
        s["cycle_steps"] += cs_
        s["max_path_len"] = max(s["max_path_len"], mp)
        s["max_cycle_len"] = max(s["max_cycle_len"], mc)
        if st == "INIT_ZERO":
            s["init_zero"] += 1
        elif st == "DIRECT_STRICT_OK":
            s["direct_strict_ok"] += 1
        elif st == "PLATEAU_CHAIN_OK":
            s["plateau_chain_ok"] += 1
        else:
            s["stuck"] += 1
            if len(stuck_witnesses) < 3:
                stuck_witnesses.append({"group": grp, "name": nm, "n": n, "m": len(es), **sw})

    # Negative control G* must partition into 2 forests by Edmonds and get STUCK under chain balance
    n_star, e_star = build_g_star_22_sparse()
    col_star = edmonds_2forest_partition(n_star, e_star)
    st_star, os_s, cs_s, _, _, sw_star = solve_matroid_chain(n_star, e_star, col_star)
    assert st_star == "STUCK"

    tot = {
        "total": sum(v["total"] for v in stats.values()),
        "init_zero": sum(v["init_zero"] for v in stats.values()),
        "direct_strict_ok": sum(v["direct_strict_ok"] for v in stats.values()),
        "plateau_chain_ok": sum(v["plateau_chain_ok"] for v in stats.values()),
        "stuck": sum(v["stuck"] for v in stats.values()),
        "open_steps": sum(v["open_steps"] for v in stats.values()),
        "cycle_steps": sum(v["cycle_steps"] for v in stats.values()),
        "max_path_len": max(v["max_path_len"] for v in stats.values()),
        "max_cycle_len": max(v["max_cycle_len"] for v in stats.values()),
    }
    return {
        "by_group": dict(stats),
        "total": tot,
        "stuck_witnesses": stuck_witnesses,
        "neg_control_g_star": {"status": st_star, "phi_rem": sw_star["phi_rem"], "open_steps": os_s, "cycle_steps": cs_s},
    }


# ---------------------------------------------------------------------------
# Part 11C: Deep ITwinC4 Kempe Stress + 2x_g82_twinc4_G12
# ---------------------------------------------------------------------------


def run_part11c(rng: random.Random) -> dict:
    # 1. Explicit 2x_g82_twinc4_G12 witness (2 copies of g82 joined in 2-degenerate fashion)
    g82_red = [(0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (3, 6), (5, 7), (7, 9), (8, 10), (10, 11), (9, 11), (6, 12), (8, 13)]
    g82_blue = [(0, 2), (0, 3), (1, 4), (2, 5), (1, 6), (3, 7), (6, 8), (7, 8), (5, 9), (9, 10), (4, 12), (10, 13)]
    g82_e = g82_red + g82_blue
    g82_c = [0] * len(g82_red) + [1] * len(g82_blue)
    # Build connected 2-degenerate Twin-C4 bridge joining copy A and copy B (2x_g82_twinc4_G12)
    edges_2x = list(g82_e) + [(u + 14, v + 14) for u, v in g82_e]
    # Twin-C4 bridge (28, 29) across (12, 26): vertices 28, 29 peel first, keeping 2-degeneracy
    edges_conn = normalize_edges(edges_2x + [(12, 28), (26, 28), (12, 29), (26, 29)])
    deg_conn = graph_degrees(30, edges_conn)
    assert is_2_degenerate(30, edges_conn)[0] and max(deg_conn) <= 4
    e_to_c = {}
    for (u, v), c in zip(g82_e, g82_c):
        e_to_c[(min(u, v), max(u, v))] = c
        e_to_c[(min(u + 14, v + 14), max(u + 14, v + 14))] = c
    e_to_c[(12, 28)] = 0
    e_to_c[(26, 28)] = 1
    e_to_c[(12, 29)] = 1
    e_to_c[(26, 29)] = 0
    col_conn = [e_to_c[e] for e in edges_conn]
    assert verify_2lf(30, edges_conn, col_conn)[0]
    # Note vertices 11 and 25 are non-adjacent deg-2 vertices BOTH mono color 0!
    p_11, w_25 = 11, 25
    assert deg_conn[p_11] == 2 and deg_conn[w_25] == 2
    s_p = has_bichrom_flip_from_v(30, edges_conn, col_conn, p_11, allow_trail=False)
    t_p = has_bichrom_flip_from_v(30, edges_conn, col_conn, p_11, allow_trail=True)
    s_w = has_bichrom_flip_from_v(30, edges_conn, col_conn, w_25, allow_trail=False)
    t_w = has_bichrom_flip_from_v(30, edges_conn, col_conn, w_25, allow_trail=True)

    # 2. Sample up to 15 distinct mono-same 2LFs per G12 across FOUND_ZERO_NOBAD_MINCE + 20 Twin-C4 graphs (~250 states)
    g12_pool = []
    for nm, n, es in FOUND_ZERO_NOBAD_MINCE:
        adj = adj_sets(n, es)
        degs = [len(adj[v]) for v in range(n)]
        for p in range(n):
            d2 = [v for v in adj[p] if degs[v] == 2]
            if len(d2) == 2:
                v1, v2 = d2
                w1 = next((x for x in adj[v1] if x != p), -1)
                w2 = next((x for x in adj[v2] if x != p), -1)
                if w1 != -1 and w1 == w2 and w1 not in adj[p]:
                    rn, res, rmap = delete_vertices(n, es, {v1, v2})
                    g12_pool.append((f"{nm}_G12_{p}", rn, res, rmap[p], rmap[w1]))
    for i in range(25):
        n, es = gen_twinc4_heavy_2deg(rng.randint(10, 20), rng)
        adj = adj_sets(n, es)
        degs = [len(adj[v]) for v in range(n)]
        for p in range(n):
            d2 = [v for v in adj[p] if degs[v] == 2]
            if len(d2) == 2:
                v1, v2 = d2
                w1 = next((x for x in adj[v1] if x != p), -1)
                w2 = next((x for x in adj[v2] if x != p), -1)
                if w1 != -1 and w1 == w2 and w1 not in adj[p]:
                    rn, res, rmap = delete_vertices(n, es, {v1, v2})
                    if rn >= 6:
                        g12_pool.append((f"tc4_{i}_G12_{p}", rn, res, rmap[p], rmap[w1]))
                    break

    total_states = 0
    simple_ok = 0
    trail_only_ok = 0
    fail = 0
    max_len = 0
    for nm, n, es, p, w in g12_pool[:24]:
        with IncrementalTwoLF(n, es, "cadical195") as S:
            rp, bp = S.deg2_mono_vars(p)
            rw, bw = S.deg2_mono_vars(w)
            cnt = 0
            while cnt < 12:
                ok_m, col_m = S.solve(assumptions=[rp, rw] if cnt % 2 == 0 else [bp, bw])
                if not ok_m:
                    ok_m, col_m = S.solve(assumptions=[bp, bw] if cnt % 2 == 0 else [rp, rw])
                if not ok_m:
                    break
                cnt += 1
                total_states += 1
                # Block this coloring
                S.solver.add_clause([(i + 1) if col_m[i] == 1 else -(i + 1) for i in range(S.m)])
                sp_ok, ln_p, _ = has_bichrom_flip_from_v(n, es, col_m, p, allow_trail=False, max_len=20, max_checks=20000)
                sw_ok = False
                ln_w = 0
                if not sp_ok:
                    sw_ok, ln_w, _ = has_bichrom_flip_from_v(n, es, col_m, w, allow_trail=False, max_len=20, max_checks=20000)
                if sp_ok or sw_ok:
                    simple_ok += 1
                    max_len = max(max_len, ln_p if sp_ok else ln_w)
                else:
                    tp_ok, ltp, _ = has_bichrom_flip_from_v(n, es, col_m, p, allow_trail=True, max_len=24, max_checks=25000)
                    tw_ok = False
                    ltw = 0
                    if not tp_ok:
                        tw_ok, ltw, _ = has_bichrom_flip_from_v(n, es, col_m, w, allow_trail=True, max_len=24, max_checks=25000)
                    if tp_ok or tw_ok:
                        trail_only_ok += 1
                        max_len = max(max_len, ltp if tp_ok else ltw)
                    else:
                        fail += 1

    return {
        "double_g82_connected_2deg": {
            "n": 30,
            "m": len(edges_conn),
            "is_2_degenerate": True,
            "p_11_simple_ok": s_p[0],
            "p_11_trail_ok": t_p[0],
            "p_11_trail_len": t_p[1],
            "w_25_simple_ok": s_w[0],
            "w_25_trail_ok": t_w[0],
            "w_25_trail_len": t_w[1],
        },
        "g12_multi_state_kempe": {
            "g12_graphs": min(len(g12_pool), 24),
            "mono_same_states": total_states,
            "simple_ok": simple_ok,
            "trail_only_ok": trail_only_ok,
            "fail": fail,
            "max_flip_len": max_len,
        },
    }


# ---------------------------------------------------------------------------
# Part 11D: Henneberg-2 Deg-3 1-Step Subdivision Extendability on (2,3)-Sparse
# ---------------------------------------------------------------------------


def run_part11d(s23_pool: list[tuple[str, int, list[tuple[int, int]]]]) -> dict:
    tested_verts = 0
    has_admissible_pair = 0
    no_admissible_pair = 0
    subdiv_sat_vert = 0
    subdiv_unsat_vert = 0
    unsat_wits = []

    for nm, n, es in s23_pool[:60]:
        adj = adj_sets(n, es)
        d3s = [v for v in range(n) if len(adj[v]) == 3]
        for u in d3s[:4]:
            tested_verts += 1
            nbrs = sorted(adj[u])
            pairs = []
            for idx_a in range(3):
                for idx_b in range(idx_a + 1, 3):
                    x, y = nbrs[idx_a], nbrs[idx_b]
                    z = nbrs[3 - idx_a - idx_b]
                    if y in adj[x]:
                        continue
                    rn, res_base, rmap = delete_vertices(n, es, {u})
                    rx, ry, rz = rmap[x], rmap[y], rmap[z]
                    res = normalize_edges(res_base + [(rx, ry)])
                    degs_p = graph_degrees(rn, res)
                    if max(degs_p) <= 4 and is_23_sparse(rn, res):
                        pairs.append((x, y, z, rn, res, rx, ry, rz))
            if not pairs:
                no_admissible_pair += 1
                continue
            has_admissible_pair += 1
            vert_ok = False
            for x, y, z, rn, res, rx, ry, rz in pairs:
                with IncrementalTwoLF(rn, res, "cadical195") as S:
                    e_xy = S.edge_map[(min(rx, ry), max(rx, ry))]
                    lit_xy = e_xy + 1  # +lit => color 0, -lit => color 1
                    z_inc = [eidx + 1 for _, eidx in S.adj[rz]]
                    dz = len(z_inc)
                    assert dz <= 3
                    for c0 in (0, 1):
                        act = S._new_var()
                        # col(xy) = c0
                        S.solver.add_clause([-act, lit_xy if c0 == 0 else -lit_xy])
                        # deg_{1-c0}(rz) <= 1  <=>  deg_{c0}(rz) >= dz - 1
                        if dz == 2:
                            # >= 1 in c0
                            S.solver.add_clause([-act] + [l if c0 == 0 else -l for l in z_inc])
                        elif dz == 3:
                            # >= 2 in c0 <=> every pair has >= 1 in c0
                            for i1, i2 in ((0, 1), (0, 2), (1, 2)):
                                S.solver.add_clause(
                                    [-act, (z_inc[i1] if c0 == 0 else -z_inc[i1]), (z_inc[i2] if c0 == 0 else -z_inc[i2])]
                                )
                        ok, _ = S.solve(assumptions=[act])
                        if ok:
                            vert_ok = True
                            break
                if vert_ok:
                    break
            if vert_ok:
                subdiv_sat_vert += 1
            else:
                subdiv_unsat_vert += 1
                if len(unsat_wits) < 5:
                    unsat_wits.append({"name": nm, "n": n, "m": len(es), "u": u, "num_pairs": len(pairs)})

    return {
        "graphs_tested": min(len(s23_pool), 60),
        "deg3_verts_tested": tested_verts,
        "has_admissible_pair": has_admissible_pair,
        "no_admissible_pair": no_admissible_pair,
        "subdiv_1step_sat": subdiv_sat_vert,
        "subdiv_1step_unsat": subdiv_unsat_vert,
        "unsat_witnesses": unsat_wits,
    }


def main():
    t0 = time.time()
    rng = random.Random(SEED)

    p11a, s23_pool = run_part11a(rng)
    t1 = time.time()

    p11b = run_part11b(rng, s23_pool)
    t2 = time.time()

    p11c = run_part11c(rng)
    t3 = time.time()

    p11d = run_part11d(s23_pool)
    t4 = time.time()

    out = {
        "seed": SEED,
        "runtime_sec": round(t4 - t0, 3),
        "timings_sec": {
            "part11a_sparsity_and_invariants": round(t1 - t0, 3),
            "part11b_matroid_exchange_chains": round(t2 - t1, 3),
            "part11c_itwinc4_deep_kempe": round(t3 - t2, 3),
            "part11d_henneberg2_subdiv": round(t4 - t3, 3),
        },
        "part11a": p11a,
        "part11b": p11b,
        "part11c": p11c,
        "part11d": p11d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print("Part 11A Sparsity & Invariants:", json.dumps(p11a))
    print("Part 11B Matroid Chains:", json.dumps(p11b))
    print("Part 11C ITwinC4 Kempe:", json.dumps(p11c))
    print("Part 11D Henneberg-2:", json.dumps(p11d))
    print(f"Total runtime: {out['runtime_sec']}s -> {OUT_PATH}")


if __name__ == "__main__":
    main()
