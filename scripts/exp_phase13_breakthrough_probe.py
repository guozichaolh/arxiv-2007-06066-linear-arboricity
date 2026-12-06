import itertools
import json
import os
import random
import sys
import time
from collections import defaultdict, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, "E:/oma/pylibs")

from pysat.solvers import Cadical195, Glucose42

from exp_phase2_gates import add_gate, graph_degrees
from exp_phase2_invariants_v3 import add_deg3_slot_vars, verify_slot_vars_on_solution
from exp_phase4_kempe_and_parity import (
    M6_EDGES,
    P7_EDGES,
    add_block,
    count_cycles,
    find_reducing_flip,
    gen_tight_2deg,
)
from exp_phase6_l_cascade import (
    gen_twinc4_heavy_2deg,
    get_13_benchmarks,
    is_bipartite,
    random_2deg_order,
)
from exp_phase7_full_attack import apply_pin, current_bad, euler_circuit, gen_glued, gen_k23e, make_state
from exp_phase8_pin_forest import build_twinc4_clash, pin_color_trail
from exp_phase9_cycle_proof import (
    build_pin_forest_smart,
    deg2_nonadj_first_order,
    upward_eplus_backtrack_sat,
    upward_eplus_candidates,
)
from exp_phase10_global_attack import (
    FOUND_ZERO_NOBAD_MINCE,
    adj_sets,
    delete_vertices,
    partial_color_stats,
    solve_one_cycle_typeA_multi,
)
from exp_phase12_sparse23_and_bridge import has_k_path_cover, is_23_sparse_exact
from sat_2lf import IncrementalTwoLF, is_2_degenerate, normalize_edges, verify_2lf

OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase13_breakthrough_probe.json",
)

SEED = 202613066


# ---------------------------------------------------------------------------
# Cross-Verification Helpers
# ---------------------------------------------------------------------------


def cross_check_unsat(n: int, edges: list[tuple[int, int]], add_constraints_fn) -> tuple[bool, list[int] | None]:
    """Solve with Cadical195; on SAT verify_2lf, on UNSAT cross-verify with Glucose42."""
    with IncrementalTwoLF(n, edges, "cadical195") as Sc:
        assump_c = add_constraints_fn(Sc)
        sat_c, col_c = Sc.solve(assumptions=assump_c)
        if sat_c:
            ok, msg = verify_2lf(n, edges, col_c)
            assert ok, f"verify_2lf failed: {msg}"
            return True, col_c
    with IncrementalTwoLF(n, edges, "glucose42") as Sg:
        assump_g = add_constraints_fn(Sg)
        sat_g, _ = Sg.solve(assumptions=assump_g)
        assert sat_g is False, "SOLVER DISAGREEMENT: Cadical195 UNSAT vs Glucose42 SAT!"
    return False, None


def cross_check_plain_2lf(n: int, edges: list[tuple[int, int]]) -> tuple[bool, list[int] | None]:
    return cross_check_unsat(n, edges, lambda _S: [])


def build_named_parity_graphs() -> list[tuple[str, int, list[tuple[int, int]]]]:
    out = []
    g15a = [(0, 1), (1, 2), (0, 2)]
    add_block(g15a, 3, M6_EDGES, 0, 0)
    add_block(g15a, 9, M6_EDGES, 1, 0)
    out.append(("G_15a", 15, normalize_edges(g15a)))

    g30 = list(g15a) + [(u + 15, v + 15) for u, v in g15a]
    out.append(("2xG_15a", 30, normalize_edges(g30)))

    c3_001 = [(0, 1), (1, 2), (0, 2)]
    add_block(c3_001, 3, M6_EDGES, 0, 0)
    add_block(c3_001, 9, M6_EDGES, 0, 0)
    add_block(c3_001, 15, M6_EDGES, 1, 0)
    out.append(("C3_001", 21, normalize_edges(c3_001)))

    g23 = [(0, 1), (1, 2), (0, 2)]
    add_block(g23, 3, P7_EDGES, 0, 0)
    add_block(g23, 10, M6_EDGES, 0, 0)
    add_block(g23, 16, P7_EDGES, 1, 0)
    out.append(("G_23", 23, normalize_edges(g23)))

    g82_red = [
        (0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (3, 6), (5, 7),
        (7, 9), (8, 10), (10, 11), (9, 11), (6, 12), (8, 13),
    ]
    g82_blue = [
        (0, 2), (0, 3), (1, 4), (2, 5), (1, 6), (3, 7), (6, 8),
        (7, 8), (5, 9), (9, 10), (4, 12), (10, 13),
    ]
    out.append(("g82", 14, normalize_edges(g82_red + g82_blue)))

    for nm, n, es in FOUND_ZERO_NOBAD_MINCE:
        out.append((nm, n, es))
        adj = adj_sets(n, es)
        degs = [len(adj[v]) for v in range(n)]
        seen_p = set()
        for p in range(n):
            d2 = [v for v in adj[p] if degs[v] == 2]
            if len(d2) == 2:
                v1, v2 = sorted(d2)
                if (v1, v2) not in seen_p:
                    seen_p.add((v1, v2))
                    rn, res, _ = delete_vertices(n, es, {v1, v2})
                    out.append((f"{nm}_G12_{v1}_{v2}", rn, res))

    cnm, cn, ces, _ = build_twinc4_clash()
    out.append((cnm, cn, ces))
    cadj = adj_sets(cn, ces)
    cdegs = [len(cadj[v]) for v in range(cn)]
    for p in range(cn):
        d2 = [v for v in cadj[p] if cdegs[v] == 2]
        if len(d2) == 2:
            rn, res, _ = delete_vertices(cn, ces, set(d2))
            out.append((f"{cnm}_G12_{p}", rn, res))
            break

    for nm, n, es in out:
        assert is_2_degenerate(n, es)[0] and max(graph_degrees(n, es)) <= 4, nm
    return out


def gen_glued_m6p7_k23e(rng: random.Random, bench_by_name, target_max_n: int = 40):
    """Build dense glued non-maximal 2-degenerate Delta <= 4 graphs (combining G?rfeg, I?Bed`gx?, K23+e, TwinC4, m6/p7)."""
    seed_blocks = [
        ("G?rfeg", 8, bench_by_name["G?rfeg"][2]),
        ("I?Bed`gx?", 10, bench_by_name["I?Bed`gx?"][2]),
        ("I?BcrbgZ?", 10, bench_by_name["I?BcrbgZ?"][2]),
        ("found0", 11, FOUND_ZERO_NOBAD_MINCE[0][2]),
        ("found2", 9, FOUND_ZERO_NOBAD_MINCE[2][2]),
    ]
    for _ in range(120):
        k = rng.randint(2, 4)
        n = 0
        edges = []
        offs = []
        for _ in range(k):
            _bnm, bn, bes = rng.choice(seed_blocks)
            if n + bn > target_max_n - 8 and n > 0:
                break
            edges.extend((u + n, v + n) for u, v in bes)
            offs.append((n, bn))
            n += bn
        degs = [0] * n
        for u, v in edges:
            degs[u] += 1
            degs[v] += 1
        eset = set(normalize_edges(edges))
        # Bridge consecutive blocks while keeping 2-degeneracy via <=2-deg attachments or sparse bridges
        for i in range(1, len(offs)):
            la = [v for v in range(offs[i - 1][0], offs[i - 1][0] + offs[i - 1][1]) if degs[v] <= 3]
            lb = [v for v in range(offs[i][0], offs[i][0] + offs[i][1]) if degs[v] <= 3]
            if not la or not lb:
                continue
            for _ in range(rng.randint(1, 2)):
                a = rng.choice(la)
                b = rng.choice(lb)
                pair = (a, b) if a < b else (b, a)
                if degs[a] < 4 and degs[b] < 4 and pair not in eset:
                    # Either direct edge (if still 2-deg) or deg-2 subdivider bridge
                    cand_es = list(eset) + [pair]
                    if is_2_degenerate(n, cand_es)[0]:
                        eset.add(pair)
                        degs[a] += 1
                        degs[b] += 1
                    else:
                        z = n
                        n += 1
                        degs.append(2)
                        eset.add((min(a, z), max(a, z)))
                        eset.add((min(b, z), max(b, z)))
                        degs[a] += 1
                        degs[b] += 1
        # Optionally attach m6 or p7 to a deg<=3 vertex
        if n + 7 <= target_max_n and rng.random() < 0.65:
            low3 = [v for v in range(n) if degs[v] <= 3]
            if low3:
                hub = rng.choice(low3)
                blk = M6_EDGES if rng.random() < 0.5 else P7_EDGES
                blen = 6 if blk is M6_EDGES else 7
                base = n
                n += blen
                degs.extend([0] * blen)
                tmp_e = list(eset)
                add_block(tmp_e, base, blk, hub, 0)
                eset = set(normalize_edges(tmp_e))
                degs = graph_degrees(n, list(eset))
        es = sorted(eset)
        if n <= target_max_n and is_2_degenerate(n, es)[0] and 3 <= max(graph_degrees(n, es)) <= 4:
            return n, es
    return gen_glued(rng, bench_by_name)


def build_adversarial_2deg_pool(rng: random.Random) -> tuple[list[tuple[str, int, list[tuple[int, int]]]], dict]:
    benches = get_13_benchmarks()
    bench_by_name = {nm: (nm, n, es) for nm, n, es in benches}
    pool = []
    seen = set()

    def add_item(nm, n, es):
        es = normalize_edges(es)
        degs = graph_degrees(n, es)
        if not is_2_degenerate(n, es)[0] or max(degs) > 4:
            return
        sig = (n, tuple(degs), tuple(es))
        if sig in seen:
            return
        seen.add(sig)
        pool.append((nm, n, es))

    for nm, n, es in build_named_parity_graphs():
        add_item(nm, n, es)
    for nm, n, es in benches:
        add_item(nm, n, es)
    for i in range(25):
        n, es = gen_k23e(rng.randint(8, 22), rng, rng.uniform(0.1, 0.35))
        add_item(f"nonmax_k23e_{i}", n, es)
    for i in range(20):
        n, es = gen_twinc4_heavy_2deg(rng.randint(10, 22), rng)
        add_item(f"twinc4_heavy_{i}", n, es)
        # Also include G - v2 deletions
        adj = adj_sets(n, es)
        v2s = [v for v in range(n) if len(adj[v]) == 2]
        if v2s:
            rn, res, _ = delete_vertices(n, es, {rng.choice(v2s)})
            if rn >= 6:
                add_item(f"twinc4_delv2_{i}", rn, res)
    for i in range(35):
        n, es = gen_glued_m6p7_k23e(rng, bench_by_name, target_max_n=40)
        add_item(f"dense_glued_{i}", n, es)
    return pool, bench_by_name


# ---------------------------------------------------------------------------
# Part 13A: d_2(H) = 1 + (2,3)-Sparse + Delta <= 4 & Non-Maximal V_3 Slots
# ---------------------------------------------------------------------------


def run_part13a(rng: random.Random, pool: list[tuple[str, int, list[tuple[int, int]]]], bench_by_name) -> dict:
    # 1. Adversarial d_2(H) = 1 search (>= 150 distinct graphs)
    seen_h = set()
    d2_tested = []
    d2_sat = 0
    d2_unsat = 0
    d2_tight = 0
    d2_tight_sat = 0
    d2_tight_non_trace = 0
    d2_le2n4 = 0
    d2_le2n4_sat = 0
    d2_sa_added = 0
    d2_unsat_wits = []

    def try_add_edge_h(src_nm, n, es, u, v, is_sa=False):
        nonlocal d2_sat, d2_unsat, d2_tight, d2_tight_sat, d2_tight_non_trace, d2_le2n4, d2_le2n4_sat, d2_sa_added
        es_new = normalize_edges(es + [(u, v)])
        degs_new = graph_degrees(n, es_new)
        if max(degs_new) > 4:
            return False
        if is_2_degenerate(n, es_new)[0]:
            return False
        if not is_23_sparse_exact(n, es_new):
            return False
        sig = (n, tuple(sorted(degs_new)), tuple(es_new))
        if sig in seen_h:
            return False
        seen_h.add(sig)

        sat, _ = cross_check_plain_2lf(n, es_new)
        is_tight = (len(es_new) == 2 * n - 3)
        if sat:
            d2_sat += 1
            if is_tight:
                d2_tight_sat += 1
            else:
                d2_le2n4_sat += 1
        else:
            d2_unsat += 1
            d2_unsat_wits.append({
                "source": src_nm,
                "n": n,
                "m": len(es_new),
                "added_edge": [u, v],
                "degrees": degs_new,
                "edges": es_new,
            })
        if is_tight:
            d2_tight += 1
            if n <= 22:
                pc, _ = has_k_path_cover(n, es_new, 1, "cadical195", timeout_s=3.0)
                if pc is False:
                    d2_tight_non_trace += 1
        else:
            d2_le2n4 += 1
        if is_sa:
            d2_sa_added += 1
        d2_tested.append(src_nm)
        return True

    # Phase 1: sweep adversarial 2-degenerate pool for d_2(H)=1 lifts
    for nm, n, es in pool:
        if len(d2_tested) >= 135:
            break
        adj = adj_sets(n, es)
        degs = [len(adj[v]) for v in range(n)]
        cands = []
        for u in range(n):
            if degs[u] > 3:
                continue
            for v in range(u + 1, n):
                if degs[v] > 3 or v in adj[u]:
                    continue
                comm2 = sum(1 for z in (adj[u] & adj[v]) if degs[z] == 2)
                cands.append((0 if comm2 > 0 else 1, -degs[u] - degs[v], -comm2, u, v))
        cands.sort()
        picked = 0
        for _, _, _, u, v in cands:
            if picked >= 3 or len(d2_tested) >= 135:
                break
            if try_add_edge_h(nm, n, es, u, v, is_sa=False):
                picked += 1

    # Phase 2: targeted SA / hill-climbing generating hard dense d_2(H)=1 graphs (high deg-3/4 density + small deg-2 core)
    # Build dense 2-degenerate bases on n=10..24 with many deg-3 pairs, deleting a vertex or rewiring pairs to maximize 3-4-core
    sa_attempts = 0
    while len(d2_tested) < 170 and sa_attempts < 600:
        sa_attempts += 1
        mode = sa_attempts % 3
        if mode == 0:
            n0, es0 = gen_k23e(rng.randint(10, 20), rng, p_single=0.18)
        elif mode == 1:
            n0, es0 = gen_glued_m6p7_k23e(rng, bench_by_name, target_max_n=28)
        else:
            n0, es0 = gen_twinc4_heavy_2deg(rng.randint(10, 20), rng)
        # Optional single vertex deletion or random edge trim + greedy pebble-tightening
        adj = adj_sets(n0, es0)
        degs = [len(adj[v]) for v in range(n0)]
        # Try picking two non-adjacent low-deg vertices maximizing core density (sum deg(u)+deg(v), min deg(z) for common z)
        best_cands = []
        for u in range(n0):
            if degs[u] > 3:
                continue
            for v in range(u + 1, n0):
                if degs[v] > 3 or v in adj[u]:
                    continue
                comm = len(adj[u] & adj[v])
                best_cands.append((-(degs[u] + degs[v]), -comm, rng.random(), u, v))
        best_cands.sort()
        for _, _, _, u, v in best_cands[:6]:
            if try_add_edge_h(f"sa_{sa_attempts}", n0, es0, u, v, is_sa=True):
                break

    # 2. Non-maximal V_3 Slot Invariants: DiffSlot, SameSlot, SameSlot_NoPath, Prescribe3Slots
    nonmax_graphs = [
        (nm, n, es)
        for nm, n, es in pool
        if len(es) < 2 * n - 3 and sum(1 for d in graph_degrees(n, es) if d == 3) >= 2
    ][:105]

    slot_stats = {
        "DiffSlot": {"q": 0, "sat": 0, "unsat": 0, "wits": []},
        "SameSlot": {"q": 0, "sat": 0, "unsat": 0, "wits": []},
        "SameSlot_NoPath": {"q": 0, "sat": 0, "unsat": 0, "wits": []},
        "Prescribe3Slots": {"q": 0, "sat": 0, "unsat": 0, "wits": []},
    }

    for nm, n, es in nonmax_graphs:
        adj = adj_sets(n, es)
        degs = [len(adj[v]) for v in range(n)]
        v3s = [v for v, d in enumerate(degs) if d == 3]
        pairs = [(u, v) for i, u in enumerate(v3s) for v in v3s[i + 1 :]]
        rng.shuffle(pairs)
        picked_pairs = pairs[:3]

        with IncrementalTwoLF(n, es, "cadical195") as S:
            sv = add_deg3_slot_vars(S, n, es)
            for u, v in picked_pairs:
                # DiffSlot: exists 2LF with sv[u] != sv[v]
                slot_stats["DiffSlot"]["q"] += 1
                a_d = S._new_var()
                S.solver.add_clause([-a_d, sv[u], sv[v]])
                S.solver.add_clause([-a_d, -sv[u], -sv[v]])
                ok_d, col_d = S.solve(assumptions=[a_d])
                if ok_d:
                    r_u = sum(1 for _, ei in S.adj[u] if col_d[ei] == 0) == 1
                    r_v = sum(1 for _, ei in S.adj[v] if col_d[ei] == 0) == 1
                    assert r_u != r_v
                    verify_slot_vars_on_solution(n, es, col_d, {u: r_u, v: r_v})
                    slot_stats["DiffSlot"]["sat"] += 1
                else:
                    def _chk_diff(Sg, uu=u, vv=v):
                        gsv = add_deg3_slot_vars(Sg, n, es)
                        ga = Sg._new_var()
                        Sg.solver.add_clause([-ga, gsv[uu], gsv[vv]])
                        Sg.solver.add_clause([-ga, -gsv[uu], -gsv[vv]])
                        return [ga]
                    cross_check_unsat(n, es, _chk_diff)
                    slot_stats["DiffSlot"]["unsat"] += 1
                    if len(slot_stats["DiffSlot"]["wits"]) < 5:
                        slot_stats["DiffSlot"]["wits"].append({"name": nm, "n": n, "m": len(es), "pair": [u, v]})

                # SameSlot: exists 2LF with sv[u] == sv[v]
                slot_stats["SameSlot"]["q"] += 1
                a_s = S._new_var()
                S.solver.add_clause([-a_s, sv[u], -sv[v]])
                S.solver.add_clause([-a_s, -sv[u], sv[v]])
                ok_s, col_s = S.solve(assumptions=[a_s])
                if ok_s:
                    r_u = sum(1 for _, ei in S.adj[u] if col_s[ei] == 0) == 1
                    r_v = sum(1 for _, ei in S.adj[v] if col_s[ei] == 0) == 1
                    assert r_u == r_v
                    slot_stats["SameSlot"]["sat"] += 1
                else:
                    def _chk_same(Sg, uu=u, vv=v):
                        gsv = add_deg3_slot_vars(Sg, n, es)
                        ga = Sg._new_var()
                        Sg.solver.add_clause([-ga, gsv[uu], -gsv[vv]])
                        Sg.solver.add_clause([-ga, -gsv[uu], gsv[vv]])
                        return [ga]
                    cross_check_unsat(n, es, _chk_same)
                    slot_stats["SameSlot"]["unsat"] += 1
                    if len(slot_stats["SameSlot"]["wits"]) < 5:
                        slot_stats["SameSlot"]["wits"].append({"name": nm, "n": n, "m": len(es), "pair": [u, v]})

                # SameSlot_NoPath for non-adjacent (u, v) in V_3: adding edge (u, v) keeps 2LF!
                if v not in adj[u]:
                    slot_stats["SameSlot_NoPath"]["q"] += 1
                    es_plus = normalize_edges(es + [(u, v)])
                    ok_np, _ = cross_check_plain_2lf(n, es_plus)
                    if ok_np:
                        slot_stats["SameSlot_NoPath"]["sat"] += 1
                    else:
                        slot_stats["SameSlot_NoPath"]["unsat"] += 1
                        if len(slot_stats["SameSlot_NoPath"]["wits"]) < 5:
                            slot_stats["SameSlot_NoPath"]["wits"].append({"name": nm, "n": n, "m": len(es), "pair": [u, v]})

            # Prescribe3Slots: test first random triple on all 4 distinct canonical relative patterns
            if len(v3s) >= 3:
                tri = tuple(rng.sample(v3s, 3))
                u, v, w = tri
                for pat in [(True, True, True), (True, True, False), (True, False, True), (False, True, True)]:
                    slot_stats["Prescribe3Slots"]["q"] += 1
                    ass = [sv[u] if pat[0] else -sv[u], sv[v] if pat[1] else -sv[v], sv[w] if pat[2] else -sv[w]]
                    ok_p, col_p = S.solve(assumptions=ass)
                    if ok_p:
                        verify_slot_vars_on_solution(n, es, col_p, {u: pat[0], v: pat[1], w: pat[2]})
                        slot_stats["Prescribe3Slots"]["sat"] += 1
                    else:
                        def _chk_p3(Sg, tt=tri, pp=pat):
                            gsv = add_deg3_slot_vars(Sg, n, es)
                            return [gsv[tt[i]] if pp[i] else -gsv[tt[i]] for i in range(3)]
                        cross_check_unsat(n, es, _chk_p3)
                        slot_stats["Prescribe3Slots"]["unsat"] += 1
                        if len(slot_stats["Prescribe3Slots"]["wits"]) < 5:
                            slot_stats["Prescribe3Slots"]["wits"].append({
                                "name": nm, "n": n, "m": len(es), "triple": list(tri), "pattern": list(pat)
                            })

    return {
        "d2_eq_1_boundary": {
            "graphs_tested": len(d2_tested),
            "sa_added": d2_sa_added,
            "sat": d2_sat,
            "unsat": d2_unsat,
            "tight_2n_sub_3": {"tested": d2_tight, "sat": d2_tight_sat, "non_traceable": d2_tight_non_trace},
            "m_le_2n_sub_4": {"tested": d2_le2n4, "sat": d2_le2n4_sat},
            "unsat_witnesses": d2_unsat_wits[:5],
        },
        "nonmax_v3_slots": {
            "graphs_tested": len(nonmax_graphs),
            "stats": slot_stats,
        },
    }


# ---------------------------------------------------------------------------
# Part 13B: SignNoMono, NoBlueMono, DiffSlot+SignNoMono & n_4 Vertex-Splitting
# ---------------------------------------------------------------------------


def build_net_pool_13b(rng: random.Random, pool_13a, bench_by_name) -> list[tuple[str, int, list[tuple[int, int]], dict[int, int] | None]]:
    nets = []
    # 1. Core pool graphs (up to ~65)
    for nm, n, es in pool_13a[:65]:
        nets.append((nm, n, es, None))

    # 2. Rings / chains / 2x2 lattices of G?rfeg, I?Bed`gx?, K23+e, G_15a connected cleanly
    _g15 = next(x for x in pool_13a if x[0] == "G_15a")
    blocks = [
        ("G?rfeg", 8, bench_by_name["G?rfeg"][2]),
        ("I?Bed`gx?", 10, bench_by_name["I?Bed`gx?"][2]),
        ("G_15a", _g15[1], _g15[2]),
    ]
    for kind_i in range(20):
        rng_k = 3 if kind_i < 12 else 4
        n = 0
        edges = []
        offs = []
        for _ in range(rng_k):
            _bnm, bn, bes = blocks[(kind_i + _) % len(blocks)]
            edges.extend((u + n, v + n) for u, v in bes)
            offs.append((n, bn))
            n += bn
        degs = graph_degrees(n, edges)
        eset = set(normalize_edges(edges))
        # Wire into a ring or 2x2 grid
        link_pairs = [(i, (i + 1) % rng_k) for i in range(rng_k)]
        if rng_k == 4 and kind_i % 2 == 1:
            link_pairs = [(0, 1), (1, 3), (3, 2), (2, 0), (0, 3)]
        for bi, bj in link_pairs:
            la = [v for v in range(offs[bi][0], offs[bi][0] + offs[bi][1]) if degs[v] <= 3]
            lb = [v for v in range(offs[bj][0], offs[bj][0] + offs[bj][1]) if degs[v] <= 3]
            if la and lb:
                a = rng.choice(la)
                b = rng.choice(lb)
                pair = (min(a, b), max(a, b))
                if degs[a] < 4 and degs[b] < 4 and pair not in eset:
                    if is_2_degenerate(n, list(eset) + [pair])[0]:
                        eset.add(pair)
                        degs[a] += 1
                        degs[b] += 1
                    else:
                        z = n
                        n += 1
                        degs.append(2)
                        eset.add((a, z))
                        eset.add((b, z))
                        degs[a] += 1
                        degs[b] += 1
        es_fin = sorted(eset)
        if n <= 55 and is_2_degenerate(n, es_fin)[0] and max(graph_degrees(n, es_fin)) <= 4:
            nets.append((f"ring_net_{kind_i}", n, es_fin, None))

    # 3. Wired 2-port SignNoMono gate networks (D01/D10/M111/M000 cycles/pairs up to n~50)
    gate_bases = [
        ("K3", 3, [(0, 1), (1, 2), (0, 2)], [(0, 1), (1, 2), (0, 2)]),
        ("K4_e", 4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)], [(0, 1), (1, 3), (2, 3)]),
        ("C4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], [(0, 1), (1, 2), (2, 3), (3, 0)]),
        ("TwinC4_c", 4, [(0, 2), (0, 3), (1, 2), (1, 3)], [(0, 1), (0, 1)]),
        ("G_rfeg_ports", 8, bench_by_name["G?rfeg"][2], None),
    ]
    gate_choices = ("D01", "D10", "M111", "M000")
    for gi in range(35):
        bnm, bn, bes, ports_fixed = gate_bases[gi % len(gate_bases)]
        n = bn
        edges = list(bes)
        degs = graph_degrees(n, edges)
        if ports_fixed is None:
            v3 = [v for v, d in enumerate(degs) if d <= 3]
            pairs = [(v3[i], v3[(i + 1) % len(v3)]) for i in range(len(v3))] if len(v3) >= 2 else []
        else:
            pairs = list(ports_fixed)
        sigmas = {}
        # Fill unused deg-2 base vertices if any
        for v, d in enumerate(degs):
            if d == 2:
                sigmas[v] = rng.randint(0, 1)
        cur_degs = list(degs)
        for hu, hv in pairs:
            if cur_degs[hu] >= 4 or cur_degs[hv] >= 4 or n + 6 > 52:
                continue
            gt = gate_choices[(gi + len(sigmas)) % len(gate_choices)]
            if gi % 4 == 0 and gt in ("M111", "M000"):
                gt = "D01" if rng.random() < 0.5 else "D10"
            n, edges, sigmas, _ = add_gate(n, edges, sigmas, gt, hu, hv)
            cur_degs = graph_degrees(n, edges)
        edges = normalize_edges(edges)
        cur_degs = graph_degrees(n, edges)
        for v, d in enumerate(cur_degs):
            if d == 2 and v not in sigmas:
                sigmas[v] = rng.randint(0, 1)
        if is_2_degenerate(n, edges)[0] and max(cur_degs) <= 4:
            sigmas_clean = {v: sigmas[v] for v, d in enumerate(cur_degs) if d == 2}
            nets.append((f"gate_net_{gi}_{bnm}", n, edges, sigmas_clean))

    return nets


def run_part13b(rng: random.Random, pool_13a, bench_by_name) -> dict:
    nets = build_net_pool_13b(rng, pool_13a, bench_by_name)

    res = {
        "NoBlueMono": {"q": 0, "sat": 0, "unsat": 0, "wits": []},
        "SignNoMono": {"q": 0, "sat": 0, "unsat": 0, "wits": []},
        "DiffSlot_plus_SignNoMono": {"q": 0, "sat": 0, "unsat": 0, "wits": []},
    }

    for nm, n, es, fixed_sig in nets:
        adj = adj_sets(n, es)
        degs = [len(adj[v]) for v in range(n)]
        v2s = [v for v, d in enumerate(degs) if d == 2]
        v3s = [v for v, d in enumerate(degs) if d == 3]

        # 1. NoBlueMono (all-1 sigma)
        if v2s:
            res["NoBlueMono"]["q"] += 1
            def _noblue(S):
                act = S._new_var()
                for z in v2s:
                    _, bz = S.deg2_mono_vars(z)
                    S.solver.add_clause([-act, -bz])
                return [act]
            ok_nb, _ = cross_check_unsat(n, es, _noblue)
            if ok_nb:
                res["NoBlueMono"]["sat"] += 1
            else:
                res["NoBlueMono"]["unsat"] += 1
                if len(res["NoBlueMono"]["wits"]) < 5:
                    res["NoBlueMono"]["wits"].append({"name": nm, "n": n, "m": len(es)})

        # 2. SignNoMono (fixed gate sigma if present + 3 random/adversarial sigmas)
        sigs = []
        if fixed_sig is not None:
            sigs.append(fixed_sig)
        if v2s:
            sigs.append({z: 0 for z in v2s})
            sigs.append({z: (i % 2) for i, z in enumerate(v2s)})
            sigs.append({z: rng.randint(0, 1) for z in v2s})

        for sig in sigs:
            res["SignNoMono"]["q"] += 1
            def _sig_fn(S, sg=sig):
                act = S._new_var()
                for z, val in sg.items():
                    rz, bz = S.deg2_mono_vars(z)
                    S.solver.add_clause([-act, -(rz if val == 0 else bz)])
                return [act]
            ok_sg, _ = cross_check_unsat(n, es, _sig_fn)
            if ok_sg:
                res["SignNoMono"]["sat"] += 1
            else:
                res["SignNoMono"]["unsat"] += 1
                if len(res["SignNoMono"]["wits"]) < 5:
                    res["SignNoMono"]["wits"].append({"name": nm, "n": n, "m": len(es), "sigma": sig})

        # 3. DiffSlot_plus_SignNoMono
        if len(v3s) >= 2 and v2s:
            pairs3 = [(u, v) for i, u in enumerate(v3s) for v in v3s[i + 1 :]]
            rng.shuffle(pairs3)
            sig_use = fixed_sig if fixed_sig is not None else {z: rng.randint(0, 1) for z in v2s}
            for u, v in pairs3[:2]:
                res["DiffSlot_plus_SignNoMono"]["q"] += 1
                def _ds_sig(S, uu=u, vv=v, sg=sig_use):
                    sv = add_deg3_slot_vars(S, n, es)
                    act = S._new_var()
                    S.solver.add_clause([-act, sv[uu], sv[vv]])
                    S.solver.add_clause([-act, -sv[uu], -sv[vv]])
                    for z, val in sg.items():
                        rz, bz = S.deg2_mono_vars(z)
                        S.solver.add_clause([-act, -(rz if val == 0 else bz)])
                    return [act]
                ok_ds, _ = cross_check_unsat(n, es, _ds_sig)
                if ok_ds:
                    res["DiffSlot_plus_SignNoMono"]["sat"] += 1
                else:
                    res["DiffSlot_plus_SignNoMono"]["unsat"] += 1
                    if len(res["DiffSlot_plus_SignNoMono"]["wits"]) < 5:
                        res["DiffSlot_plus_SignNoMono"]["wits"].append({"name": nm, "n": n, "m": len(es), "pair": [u, v]})

    # 4. n_4-induction vertex-splitting on deg-4 vertices in hard graphs
    split_fixed_q = split_fixed_sat = split_fixed_unsat = 0
    split_exists_q = split_exists_sat = split_exists_unsat = 0
    split_wits_all3 = []

    hard_for_split = [x for x in nets if sum(1 for d in graph_degrees(x[1], x[2]) if d == 4) >= 1][:40]
    for nm, n, es, _ in hard_for_split:
        adj = adj_sets(n, es)
        v4s = [v for v in range(n) if len(adj[v]) == 4]
        rng.shuffle(v4s)
        for v in v4s[:3]:
            nbrs = sorted(adj[v])
            pairings = [
                ((nbrs[0], nbrs[1]), (nbrs[2], nbrs[3])),
                ((nbrs[0], nbrs[2]), (nbrs[1], nbrs[3])),
                ((nbrs[0], nbrs[3]), (nbrs[1], nbrs[2])),
            ]
            rn_base, res_base, mapping = delete_vertices(n, es, {v})
            vp = rn_base
            vpp = rn_base + 1
            n_sp = rn_base + 2
            any_ok = False
            split_exists_q += 1
            for p1, p2 in pairings:
                split_fixed_q += 1
                a1, b1 = mapping[p1[0]], mapping[p1[1]]
                a2, b2 = mapping[p2[0]], mapping[p2[1]]
                es_sp = normalize_edges(res_base + [(vp, a1), (vp, b1), (vpp, a2), (vpp, b2)])
                assert is_2_degenerate(n_sp, es_sp)[0] and max(graph_degrees(n_sp, es_sp)) <= 4
                def _sp_constr(S, v_r=vp, v_b=vpp):
                    rr, _ = S.deg2_mono_vars(v_r)
                    _, bb = S.deg2_mono_vars(v_b)
                    return [rr, bb]
                ok_sp, _ = cross_check_unsat(n_sp, es_sp, _sp_constr)
                if ok_sp:
                    split_fixed_sat += 1
                    any_ok = True
                else:
                    split_fixed_unsat += 1
            if any_ok:
                split_exists_sat += 1
            else:
                split_exists_unsat += 1
                if len(split_wits_all3) < 5:
                    split_wits_all3.append({"name": nm, "n": n, "m": len(es), "split_vertex": v})

    return {
        "nets_tested": len(nets),
        "invariants": res,
        "n4_vertex_splitting": {
            "fixed_pairing": {"q": split_fixed_q, "sat": split_fixed_sat, "unsat": split_fixed_unsat},
            "exists_among_3_pairings": {
                "q": split_exists_q,
                "sat": split_exists_sat,
                "unsat": split_exists_unsat,
                "wits": split_wits_all3,
            },
        },
    }


# ---------------------------------------------------------------------------
# Part 13C: High-Treewidth Non-Bipartite Meshes (Pin-Forest Constructive)
# ---------------------------------------------------------------------------


def build_nonbipartite_meshes(bench_by_name, rng: random.Random):
    """Build 2x2, 2x3, 3x3, 3x4 2-degenerate Delta<=4 non-bipartite lattices with multiple BAD components."""
    cell_defs = [
        ("G_rfeg", 8, bench_by_name["G?rfeg"][2]),
        ("I_Bed_gx", 10, bench_by_name["I?Bed`gx?"][2]),
        ("found0", 11, FOUND_ZERO_NOBAD_MINCE[0][2]),
        ("found1", 12, FOUND_ZERO_NOBAD_MINCE[1][2]),
    ]
    meshes = []
    configs = [
        ("mesh_2x2_found0", 2, 2, "found0"),
        ("mesh_2x2_mixed", 2, 2, "mixed"),
        ("mesh_2x3_found0", 2, 3, "found0"),
        ("mesh_2x3_ibed", 2, 3, "ibed"),
        ("mesh_3x3_grfeg", 3, 3, "grfeg"),
        ("mesh_3x3_mixed", 3, 3, "mixed"),
        ("mesh_3x4_found0", 3, 4, "found0"),
        ("mesh_3x4_grfeg", 3, 4, "grfeg"),
    ]
    for nm, R, C, cell_mode in configs:
        n = 0
        edges = []
        cell_ranges = {}
        for r in range(R):
            for c in range(C):
                if cell_mode == "grfeg":
                    _, bn, bes = cell_defs[0]
                elif cell_mode == "ibed":
                    _, bn, bes = cell_defs[1]
                elif cell_mode == "found0":
                    _, bn, bes = cell_defs[2]
                else:
                    _, bn, bes = cell_defs[(r + c) % 4]
                cell_ranges[(r, c)] = (n, n + bn)
                edges.extend((u + n, v + n) for u, v in bes)
                n += bn
        degs = graph_degrees(n, edges)
        eset = set(normalize_edges(edges))

        grid_links = []
        for r in range(R):
            for c in range(C):
                if c + 1 < C:
                    grid_links.append(((r, c), (r, c + 1)))
                if r + 1 < R:
                    grid_links.append(((r, c), (r + 1, c)))

        for c1, c2 in grid_links:
            s1, e1 = cell_ranges[c1]
            s2, e2 = cell_ranges[c2]
            # Prefer connecting via low-deg interface vertices (deg <= 3) keeping internal BAD cores intact
            cand_a = sorted([v for v in range(s1, e1) if degs[v] <= 3], key=lambda v: (degs[v], rng.random()))
            cand_b = sorted([v for v in range(s2, e2) if degs[v] <= 3], key=lambda v: (degs[v], rng.random()))
            added_direct = False
            for a in cand_a[:3]:
                for b in cand_b[:3]:
                    pair = (min(a, b), max(a, b))
                    if degs[a] < 4 and degs[b] < 4 and pair not in eset:
                        if is_2_degenerate(n, list(eset) + [pair])[0]:
                            eset.add(pair)
                            degs[a] += 1
                            degs[b] += 1
                            added_direct = True
                            break
                if added_direct:
                    break
            if not added_direct and cand_a and cand_b:
                a, b = cand_a[0], cand_b[0]
                z = n
                n += 1
                degs.append(2)
                eset.add((a, z))
                eset.add((b, z))
                degs[a] += 1
                degs[b] += 1

        es_fin = sorted(eset)
        assert is_2_degenerate(n, es_fin)[0], f"{nm} not 2-degenerate!"
        assert max(graph_degrees(n, es_fin)) <= 4, f"{nm} maxdeg > 4!"
        assert is_bipartite(n, es_fin) is None, f"{nm} unexpectedly bipartite!"
        meshes.append((nm, n, es_fin, R * C))
    return meshes


def zero_sat_pin_forest_search(n: int, edges: list[tuple[int, int]], order: list[int], trial_rng: random.Random, num_pin_trials: int = 16, num_euler_trials: int = 16):
    """
    Constructive ZERO-SAT search: tries num_pin_trials alternative upward E^+(K) selections
    and num_euler_trials shuffled Euler circuits per active component to see if c0 -> 0.
    Returns (best_c0, best_col, n_bad_init, M_size).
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

    n_bad_init = sum(1 for cid in range(len(comps)) if all_deg4[cid] and st["init_parity"][cid] == 1)
    comp_order_asc = sorted(range(len(comps)), key=lambda c: rank[comp_max_v[c]])

    eidx = {}
    for i, (u, v) in enumerate(edges):
        eidx[(u, v)] = i
        eidx[(v, u)] = i

    by_comp = defaultdict(list)
    for lid, (u, _v, _s, _o) in enumerate(l_edges):
        by_comp[comp_id[u]].append(lid)
    active_cids = [c for c in range(len(comps)) if by_comp[c]]

    best_c0 = 999999
    best_col = None
    best_M = 0

    for pt in range(num_pin_trials):
        parity = list(st["init_parity"])
        mono = set()
        pin_of_comp = {}
        is_pin = [False] * n
        for cid in comp_order_asc:
            if all_deg4[cid] and parity[cid] == 1:
                if pt == 0:
                    cands = list(fwd_nbrs[comp_max_v[cid]])
                    x = cands[0]
                else:
                    cands = upward_eplus_candidates(st, cid, mono)
                    x = trial_rng.choice(cands)
                mono.add(x)
                pin_of_comp[cid] = x
                parity[cid] ^= 1
                cx = comp_id[x]
                if deg_G[x] == 4:
                    is_pin[x] = True
                    if all_deg4[cx]:
                        parity[cx] ^= 1

        dep_adj = defaultdict(list)
        indeg_c = defaultdict(int)
        for cid, x in pin_of_comp.items():
            cx = comp_id[x]
            if by_comp[cx]:
                dep_adj[cx].append(cid)
                indeg_c[cid] += 1
        q = deque([c for c in active_cids if indeg_c[c] == 0])
        comp_order_desc = []
        while q:
            c = q.popleft()
            comp_order_desc.append(c)
            for nxt in dep_adj[c]:
                indeg_c[nxt] -= 1
                if indeg_c[nxt] == 0:
                    q.append(nxt)
        assert len(comp_order_desc) == len(active_cids)

        is_pin_ext = lambda w: (is_pin[w] if w < n else False)

        for et in range(num_euler_trials):
            col = [None] * len(edges)
            for cid in comp_order_desc:
                lids = by_comp[cid]
                comp_edges = []
                ldeg = defaultdict(int)
                for lid in lids:
                    u, v, s, o = l_edges[lid]
                    eff_sym = True if o in mono else s
                    comp_edges.append((u, v, eff_sym, o, False))
                    ldeg[u] += 1
                    ldeg[v] += 1
                odd = sorted(w for w, d in ldeg.items() if d % 2 == 1)
                sym_cnt = sum(1 for e in comp_edges if e[2])
                pin_cnt = sum(1 for w in ldeg if is_pin[w])
                if odd:
                    for w in odd:
                        comp_edges.append((n, w, False, -1, True))
                    start = n
                elif (sym_cnt + pin_cnt) % 2 == 1:
                    start = min(w for w in ldeg if deg_G[w] < 4)
                else:
                    start = min(ldeg)

                adj_c = defaultdict(list)
                for i, (u, v, _es, _o, _vi) in enumerate(comp_edges):
                    adj_c[u].append((v, i))
                    adj_c[v].append((u, i))
                if et > 0:
                    for w in adj_c:
                        trial_rng.shuffle(adj_c[w])
                circ = euler_circuit(start, adj_c, len(comp_edges))

                def decode(b0):
                    assigns = pin_color_trail(circ, comp_edges, is_pin_ext, n, b0)
                    tc = {}
                    for frm, to, _es, owner, virt, cu, cv in assigns:
                        if virt:
                            continue
                        if len(back_nbrs[owner]) == 1:
                            y = to if frm == owner else frm
                            tc[eidx[(owner, y)]] = 1 if cu else 0
                        else:
                            tc[eidx[(owner, frm)]] = 1 if cu else 0
                            tc[eidx[(owner, to)]] = 1 if cv else 0
                    return tc

                tcol = decode(False)
                px = pin_of_comp.get(cid)
                if px is not None:
                    fwd_cols = [col[eidx[(px, z)]] for z in fwd_nbrs[px]]
                    if fwd_cols:
                        y1 = back_nbrs[px][0]
                        if tcol[eidx[(px, y1)]] == fwd_cols[0]:
                            tcol = decode(True)
                for k, v in tcol.items():
                    col[k] = v

            c0_now, _ = count_cycles(n, edges, col)
            if c0_now < best_c0:
                best_c0 = c0_now
                best_col = col
                best_M = len(mono)
            if c0_now == 0:
                assert verify_2lf(n, edges, col)[0]
                return 0, col, n_bad_init, len(mono)

    return best_c0, best_col, n_bad_init, best_M


def run_part13c(rng: random.Random, bench_by_name) -> dict:
    meshes = build_nonbipartite_meshes(bench_by_name, rng)
    mesh_reports = []
    kempe_ok = kempe_stuck = kempe_max_steps = kempe_max_plen = 0
    typeA_ok = typeA_stuck = typeA_max_slides = 0
    zero_sat_c0_zero = zero_sat_pos = 0
    p8_sat = p8_all_unsat = p8_capped = 0
    total_runs = 0

    for nm, n, es, ncells in meshes:
        orders = [
            ("canon", deg2_nonadj_first_order(n, es)),
            ("rand", random_2deg_order(n, es, rng)),
        ]
        for oname, ord_ in orders:
            total_runs += 1
            col_f, mono_f, st_f, c0_f = build_pin_forest_smart(n, es, ord_, mode="first")
            col_s, mono_s, st_s, c0_s = build_pin_forest_smart(n, es, ord_, mode="smart_eplus")
            n_bad = sum(1 for cid in range(len(st_f["comps"])) if st_f["all_deg4"][cid] and st_f["init_parity"][cid] == 1)

            best_c0_zs, _col_zs, _nb, _mzs = zero_sat_pin_forest_search(n, es, ord_, rng, num_pin_trials=16, num_euler_trials=16)
            if best_c0_zs == 0:
                zero_sat_c0_zero += 1
            else:
                zero_sat_pos += 1

            # Take smart_eplus c0 > 0 state (or first if smart_eplus is 0 while first > 0) for Kempe & Type-A test
            test_col = col_s if c0_s > 0 else col_f
            test_c0 = c0_s if c0_s > 0 else c0_f

            k_status = "INIT_ZERO"
            t_status = "INIT_ZERO"
            if test_c0 > 0:
                # 1. Kempe ANY_OPEN_OR_CLOSED
                cur = test_col[:]
                steps = 0
                ok_k = True
                while steps < 18:
                    c_now, _ = count_cycles(n, es, cur)
                    if c_now == 0:
                        assert verify_2lf(n, es, cur)[0]
                        break
                    (kind, pln, _), el = find_reducing_flip(n, es, cur, max_len=24, max_checks=15000)
                    if kind == "STUCK":
                        ok_k = False
                        break
                    steps += 1
                    kempe_max_plen = max(kempe_max_plen, pln)
                    for ei in el:
                        cur[ei] ^= 1
                else:
                    if count_cycles(n, es, cur)[0] > 0:
                        ok_k = False
                if ok_k:
                    kempe_ok += 1
                    kempe_max_steps = max(kempe_max_steps, steps)
                    k_status = f"OK({steps})"
                else:
                    kempe_stuck += 1
                    k_status = "STUCK"

                # 2. Type-A two-gap sliding
                cur_t = test_col[:]
                t_steps = 0
                ok_t = True
                while t_steps < 12:
                    c_now, cycs = count_cycles(n, es, cur_t)
                    if c_now == 0:
                        assert verify_2lf(n, es, cur_t)[0]
                        break
                    step_done = False
                    for cc, ce, _ in cycs:
                        ok_one, ncur, slides, _reason, _vis = solve_one_cycle_typeA_multi(
                            n, es, cur_t, cc, ce, max_states=350
                        )
                        if ok_one:
                            cur_t = ncur
                            typeA_max_slides = max(typeA_max_slides, slides)
                            step_done = True
                            break
                    if not step_done:
                        ok_t = False
                        break
                    t_steps += 1
                else:
                    if count_cycles(n, es, cur_t)[0] > 0:
                        ok_t = False
                if ok_t:
                    typeA_ok += 1
                    t_status = f"OK({t_steps})"
                else:
                    typeA_stuck += 1
                    t_status = "STUCK"

            # Conjecture P8+ SAT check on meshes with n <= 45
            p8_res = "SKIPPED_LARGE"
            if n <= 45:
                p8_st, _nodes = upward_eplus_backtrack_sat(n, es, ord_, max_dfs_nodes=400)
                p8_res = p8_st
                if p8_st.startswith("SAT"):
                    p8_sat += 1
                elif p8_st == "ALL_UNSAT":
                    p8_all_unsat += 1
                else:
                    p8_capped += 1

            mesh_reports.append({
                "name": f"{nm}_{oname}",
                "n": n,
                "m": len(es),
                "cells": ncells,
                "n_bad_init": n_bad,
                "M_first": len(mono_f),
                "c0_first": c0_f,
                "M_smart": len(mono_s),
                "c0_smart": c0_s,
                "zero_sat_best_c0": best_c0_zs,
                "kempe": k_status,
                "typeA": t_status,
                "p8_plus_sat": p8_res,
            })

    return {
        "total_mesh_runs": total_runs,
        "zero_sat_pin_forest": {"cleared_c0_zero": zero_sat_c0_zero, "remaining_pos": zero_sat_pos},
        "kempe_on_c0_pos": {"ok": kempe_ok, "stuck": kempe_stuck, "max_steps": kempe_max_steps, "max_path_len": kempe_max_plen},
        "typeA_on_c0_pos": {"ok": typeA_ok, "stuck": typeA_stuck, "max_slides": typeA_max_slides},
        "conjecture_p8_plus_n_le_45": {"sat_ok": p8_sat, "all_unsat": p8_all_unsat, "capped": p8_capped},
        "runs": mesh_reports,
    }


# ---------------------------------------------------------------------------
# Part 13D: Exact 4-Terminal Adjacent Twin-C4 (p ~ p') & Cut-Vertex / Shared-x
# ---------------------------------------------------------------------------


def _all_matchings(verts):
    verts = list(verts)
    if not verts:
        yield frozenset()
        return
    v = verts[0]
    rest = verts[1:]
    for m in _all_matchings(rest):
        yield m
    for i, u in enumerate(rest):
        rem = rest[:i] + rest[i + 1 :]
        for m in _all_matchings(rem):
            yield m | frozenset([(min(v, u), max(v, u))])


def _gen_exact_frontier_states(deg_ranges):
    """deg_ranges[t] = list of valid (d0, d1) in H0 at terminal t."""
    k = len(deg_ranges)
    states = []
    for degs in itertools.product(*deg_ranges):
        v0 = [t for t in range(k) if degs[t][0] == 1]
        v1 = [t for t in range(k) if degs[t][1] == 1]
        for m0 in _all_matchings(v0):
            for m1 in _all_matchings(v1):
                states.append((degs, m0, m1))
    return states


def _can_extend_exact(state, k, gadget_n, gadget_edges):
    degs, m0, m1 = state
    tot_n = k + gadget_n
    E = list(gadget_edges)
    m = len(E)
    for mask in range(1 << m):
        ok = True
        for c, mc in ((0, m0), (1, m1)):
            d = [degs[t][c] for t in range(k)] + [0] * gadget_n
            parent = list(range(tot_n))

            def find(x):
                while parent[x] != x:
                    parent[x] = parent[parent[x]]
                    x = parent[x]
                return x

            for u, v in mc:
                parent[find(u)] = find(v)
            for idx, (u, v) in enumerate(E):
                if ((mask >> idx) & 1) != c:
                    continue
                d[u] += 1
                d[v] += 1
                if d[u] > 2 or d[v] > 2:
                    ok = False
                    break
                ru, rv = find(u), find(v)
                if ru == rv:
                    ok = False
                    break
                parent[ru] = rv
            if not ok:
                break
        if ok:
            return True
    return False


def _gen_sound_replacement_gadgets(h0_degs, caps, allowed_term_edges, max_extra_v: int = 3, allow_deg1: bool = True, max_edges_cap: int = 8):
    """
    Generate replacement gadgets J on k terminals (having base degrees h0_degs and remaining capacity caps)
    plus k_extra in 0..max_extra_v vertices such that H0 U J is UNIVERSALLY 2-degenerate and Delta <= 4.
    """
    k = len(h0_degs)
    yielded = []

    for t_cnt in range(len(allowed_term_edges) + 1):
        for t_sub in itertools.combinations(allowed_term_edges, t_cnt):
            base_d = list(h0_degs)
            t_used0 = [0] * k
            ok_t = True
            for a, b in t_sub:
                t_used0[a] += 1
                t_used0[b] += 1
                base_d[a] += 1
                base_d[b] += 1
                if t_used0[a] > caps[a] or t_used0[b] > caps[b]:
                    ok_t = False
                    break
            if not ok_t:
                continue

            for k_ex in range(0, max_extra_v + 1):
                if k_ex == 0 and t_cnt == 0:
                    continue
                if k_ex == 3 and t_cnt > 1:
                    continue

                def rec(i, edges, tu, i_deg):
                    if t_cnt + len(edges) > max_edges_cap:
                        return
                    if i == k_ex:
                        rem_t = list(t_sub)
                        rem_d = list(base_d)
                        peeled_t = True
                        while rem_t:
                            prog = False
                            for idx_e, (a, b) in enumerate(rem_t):
                                if rem_d[a] <= 2 or rem_d[b] <= 2:
                                    rem_d[a] -= 1
                                    rem_d[b] -= 1
                                    rem_t.pop(idx_e)
                                    prog = True
                                    break
                            if not prog:
                                peeled_t = False
                                break
                        if peeled_t:
                            yielded.append((k_ex, list(t_sub) + list(edges)))
                        return

                    v = k + i
                    cands = [t for t in range(k) if tu[t] < caps[t]] + [k + j for j in range(i) if i_deg[j] < 4]
                    if allow_deg1:
                        for a in cands:
                            tu1 = list(tu); id1 = list(i_deg)
                            if a < k: tu1[a] += 1
                            else: id1[a - k] += 1
                            id1[i] = 1
                            rec(i + 1, edges + [(v, a)], tu1, id1)
                    for a, b in itertools.combinations(cands, 2):
                        tu2 = list(tu); id2 = list(i_deg)
                        if a < k: tu2[a] += 1
                        else: id2[a - k] += 1
                        if b < k: tu2[b] += 1
                        else: id2[b - k] += 1
                        id2[i] = 2
                        rec(i + 1, edges + [(v, a), (v, b)], tu2, id2)

                rec(0, [], t_used0, [0] * k_ex)

    seen = set()
    uniq = []
    for k_ex, es in yielded:
        sig = (k_ex, tuple(sorted((min(a, b), max(a, b)) for a, b in es)))
        if sig not in seen:
            seen.add(sig)
            uniq.append((k_ex, es))
    return uniq


def run_part13d() -> dict:
    # 1. Adjacent Twin-C4s (p ~ p'): terminals {0: p, 1: w, 2: p', 3: w'} in H0 = G \ {v1,v2,v'1,v'2} - pp'
    # H0 degrees: deg(p)=1, deg(w)=2, deg(p')=1, deg(w')=2; caps = [3, 2, 3, 2]
    h0_ranges_adj = [
        [(1, 0), (0, 1)],           # p
        [(2, 0), (1, 1), (0, 2)],   # w
        [(1, 0), (0, 1)],           # p'
        [(2, 0), (1, 1), (0, 2)],   # w'
    ]
    states_adj = _gen_exact_frontier_states(h0_ranges_adj)
    # G extends H0 across 9 edges: p-p', TwinC4(p,w; 4,5), TwinC4(p',w'; 6,7)
    g_ext_adj = [
        (0, 2),
        (0, 4), (1, 4), (0, 5), (1, 5),
        (2, 6), (3, 6), (2, 7), (3, 7),
    ]
    surviving_bad = []
    ext_good = []
    for st in states_adj:
        if _can_extend_exact(st, 4, 4, g_ext_adj):
            ext_good.append(st)
        else:
            surviving_bad.append(st)

    # Search replacement gadgets J with k_extra in {0, 1, 2, 3} using guaranteed non-edges {(0,1), (2,3)} (+ optionally (0,2))
    # First check strictly guaranteed non-edges in G: (0,1)=(p,w), (2,3)=(p',w'), AND compare with also allowing (0,2)=(p,p')
    gadgets_pw_only = _gen_sound_replacement_gadgets([1, 2, 1, 2], [3, 2, 3, 2], [(0, 1), (2, 3)], max_extra_v=2)
    gadgets_pw_pp = _gen_sound_replacement_gadgets([1, 2, 1, 2], [3, 2, 3, 2], [(0, 1), (2, 3), (0, 2)], max_extra_v=2)
    # Also test k_extra = 3 (with deg-2 extra vertices and <= 6 edges to stay combinatorial and fast)
    gadgets_k3 = _gen_sound_replacement_gadgets([1, 2, 1, 2], [3, 2, 3, 2], [(0, 1), (2, 3)], max_extra_v=3, allow_deg1=False, max_edges_cap=6)

    def eval_gadgets(gadgets, bad_states, k: int = 4):
        best_cov = 0
        best_g = None
        full_killers = []
        # Also test pair-cover: whether 2 gadgets cover all bad states by case split!
        kill_masks = []
        for k_ex, es in gadgets:
            km = 0
            for idx, st in enumerate(bad_states):
                if not _can_extend_exact(st, k, k_ex, es):
                    km |= (1 << idx)
            c = km.bit_count()
            if c > best_cov:
                best_cov = c
                best_g = {"extra_v": k_ex, "edges": es, "killed": c}
            if c == len(bad_states):
                full_killers.append({"extra_v": k_ex, "edges": es})
                if len(full_killers) >= 3:
                    break
            kill_masks.append((km, k_ex, es))
        full_mask = (1 << len(bad_states)) - 1
        pair_killer = None
        if not full_killers:
            top = sorted(kill_masks, key=lambda x: -x[0].bit_count())[:80]
            for i in range(len(top)):
                if top[i][0].bit_count() * 2 < len(bad_states):
                    break
                for j in range(i, len(top)):
                    if (top[i][0] | top[j][0]) == full_mask:
                        pair_killer = [
                            {"extra_v": top[i][1], "edges": top[i][2], "killed": top[i][0].bit_count()},
                            {"extra_v": top[j][1], "edges": top[j][2], "killed": top[j][0].bit_count()},
                        ]
                        break
                if pair_killer is not None:
                    break
        return best_cov, best_g, full_killers, pair_killer

    cov2, bg2, fk2, pk2 = eval_gadgets(gadgets_pw_only, surviving_bad)
    cov2pp, bg2pp, fk2pp, pk2pp = eval_gadgets(gadgets_pw_pp, surviving_bad)
    cov3, bg3, fk3, pk3 = eval_gadgets(gadgets_k3, surviving_bad)

    # Inspect surviving_bad structure (e.g. compare colors at p, p' and degs at w, w')
    bad_summary = [
        {
            "degs": [list(x) for x in st[0]],
            "m0": [list(p) for p in sorted(st[1])],
            "m1": [list(p) for p in sorted(st[2])],
        }
        for st in surviving_bad[:12]
    ]

    # 2. Quick exact boundary check A: Degree-4 cut-vertex v splitting G into G1 (deg 2 at v) and G2 (deg 2 at v)
    # States on 1 terminal v in G1 (total deg in G1 = 2): degs in {(2,0),(0,2),(1,1)}; symmetric up to R<->B swap on G1 or G2!
    cut_types = ["mono", "bichrom"]  # In a 2-LF of G1, either v is monochromatic (modulo R<->B swap!) or bichromatic.
    # Up to R<->B swap on G2, if G1 has a valid coloring of type t1 and G2 has type t2, when can they combine at v?
    cut_combine = {
        ("mono", "mono"): True,       # align G1 as (2,0) and swap G2 to (0,2) -> (2,2), acyclic!
        ("mono", "bichrom"): False,   # (2,0)+(1,1)=(3,1) or (0,2)+(1,1)=(1,3) -> deg > 2 in one color!
        ("bichrom", "mono"): False,
        ("bichrom", "bichrom"): True, # (1,1)+(1,1)=(2,2), acyclic since components in each color stay disconnected!
    }
    # Conclusion: ONLY conflict for a 2+2 cut vertex is if one side allows ONLY mono (fails I_1 at deg-2 v!) and the other allows ONLY bichrom!

    # 3. Quick exact boundary check B: Two Twin-C4s (p,w; v1,v2) and (p',w'; v'1,v'2) BOTH adjacent to a common deg-4 vertex x
    # Scenario B1: p~x and p'~x via x (deg_{H0}(x)=2, so deg_G(x)=4 with 2 remaining edges outside {p, p'}):
    # Terminals {0:p, 1:w, 2:p', 3:w', 4:x} in H0 = G \ {v1,v2,v'1,v'2} - {px, p'x}:
    # deg_{H0}: [1, 2, 1, 2, 2], caps = [3, 2, 3, 2, 2].
    ranges_x = [
        [(1, 0), (0, 1)],
        [(2, 0), (1, 1), (0, 2)],
        [(1, 0), (0, 1)],
        [(2, 0), (1, 1), (0, 2)],
        [(2, 0), (1, 1), (0, 2)],
    ]
    states_x = _gen_exact_frontier_states(ranges_x)
    g_ext_x = [
        (0, 4), (2, 4),
        (0, 5), (1, 5), (0, 6), (1, 6),
        (2, 7), (3, 7), (2, 8), (3, 8),
    ]
    bad_x = [st for st in states_x if not _can_extend_exact(st, 5, 4, g_ext_x)]
    # Test simple replacement: deleting x? No, x has 2 other neighbors in H0; add edges (0,1), (2,3) + direct (0,4),(2,4)?
    # Check 0..2 extra vertex gadgets on {0,1,2,3,4} (only guaranteed non-edges (0,1), (2,3) allowed directly):
    gadgets_x = _gen_sound_replacement_gadgets([1, 2, 1, 2, 2], [3, 2, 3, 2, 2], [(0, 1), (2, 3)], max_extra_v=1)
    cov_x, bg_x, fk_x, pk_x = eval_gadgets(gadgets_x, bad_x, k=5)

    return {
        "adjacent_twinc4_pp": {
            "total_states": len(states_adj),
            "good_extendable": len(ext_good),
            "surviving_bad": len(surviving_bad),
            "sample_bad_states": bad_summary,
            "gadgets_pw_only_le2": {
                "num_gadgets": len(gadgets_pw_only),
                "best_cov": cov2,
                "best_gadget": bg2,
                "full_dominators": fk2,
                "pair_killer": pk2,
            },
            "gadgets_pw_pp_le2": {
                "num_gadgets": len(gadgets_pw_pp),
                "best_cov": cov2pp,
                "best_gadget": bg2pp,
                "full_dominators": fk2pp,
                "pair_killer": pk2pp,
            },
            "gadgets_pw_only_le3": {
                "num_gadgets": len(gadgets_k3),
                "best_cov": cov3,
                "best_gadget": bg3,
                "full_dominators": fk3,
                "pair_killer": pk3,
            },
        },
        "cut_vertex_2_plus_2": {
            "combination_matrix": {f"{a}+{b}": ok for (a, b), ok in cut_combine.items()},
            "note": "Cut-vertex conflict impossible if I_1 holds on deg-2 vertices (never forces strictly-mono AND strictly-bichrom sides).",
        },
        "two_twinc4_shared_outer_x": {
            "total_states": len(states_x),
            "surviving_bad": len(bad_x),
            "gadgets_le1_count": len(gadgets_x),
            "best_cov": cov_x,
            "best_gadget": bg_x,
            "full_dominators": fk_x,
        },
    }


def main():
    t0 = time.time()
    rng = random.Random(SEED)

    pool_13a, bench_by_name = build_adversarial_2deg_pool(rng)
    t_pool = time.time()

    p13a = run_part13a(rng, pool_13a, bench_by_name)
    t1 = time.time()
    print(f"[Part 13A done in {round(t1 - t_pool, 2)}s]", json.dumps(p13a["d2_eq_1_boundary"]))

    p13b = run_part13b(rng, pool_13a, bench_by_name)
    t2 = time.time()
    print(f"[Part 13B done in {round(t2 - t1, 2)}s]", json.dumps(p13b["n4_vertex_splitting"]))

    p13c = run_part13c(rng, bench_by_name)
    t3 = time.time()
    print(f"[Part 13C done in {round(t3 - t2, 2)}s]", json.dumps({k: p13c[k] for k in ("total_mesh_runs", "zero_sat_pin_forest", "kempe_on_c0_pos", "typeA_on_c0_pos", "conjecture_p8_plus_n_le_45")}))

    p13d = run_part13d()
    t4 = time.time()
    print(f"[Part 13D done in {round(t4 - t3, 2)}s]", json.dumps({
        "adj_pp_bad": p13d["adjacent_twinc4_pp"]["surviving_bad"],
        "adj_pp_best3": p13d["adjacent_twinc4_pp"]["gadgets_pw_only_le3"]["best_cov"],
        "adj_pp_fk3": p13d["adjacent_twinc4_pp"]["gadgets_pw_only_le3"]["full_dominators"],
        "shared_x_bad": p13d["two_twinc4_shared_outer_x"]["surviving_bad"],
        "shared_x_best1": p13d["two_twinc4_shared_outer_x"]["best_cov"],
    }))

    out = {
        "seed": SEED,
        "runtime_sec": round(t4 - t0, 3),
        "timings_sec": {
            "pool": round(t_pool - t0, 3),
            "part13a": round(t1 - t_pool, 3),
            "part13b": round(t2 - t1, 3),
            "part13c": round(t3 - t2, 3),
            "part13d": round(t4 - t3, 3),
        },
        "part13a": p13a,
        "part13b": p13b,
        "part13c": p13c,
        "part13d": p13d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print("Part 13A:", json.dumps(p13a))
    print("Part 13B:", json.dumps({k: v for k, v in p13b.items() if k != "invariants"} | {"invariants": {k: {kk: vv for kk, vv in val.items() if kk != "wits"} | {"num_wits": len(val["wits"])} for k, val in p13b["invariants"].items()}}))
    print("Part 13C:", json.dumps({k: p13c[k] for k in ("total_mesh_runs", "zero_sat_pin_forest", "kempe_on_c0_pos", "typeA_on_c0_pos", "conjecture_p8_plus_n_le_45")}))
    print("Part 13D:", json.dumps({k: v for k, v in p13d.items()}))
    print(f"Total runtime: {out['runtime_sec']}s -> {OUT_PATH}")


if __name__ == "__main__":
    main()
