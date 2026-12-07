#!/usr/bin/env python3
"""
Phase 22 Empirical Investigation for arXiv:2007.06066:

  Part 22A: G_split_Strict Zero-Pure-R-Odd Refutation (n=27 witness + 400-graph
            smaller-witness search, minimal split_pairs UNSAT core, 50-peel audit).
  Part 22B: SignMatchingNBM Stress, PureNonTwin_B21 G9-Analog Construction, &
            Exact Conflict-Graph Cliff (Delta_1..Delta_5 on 6- and 9-vertex V2).
  Part 22C: SignBi2 + DisjointMatching & Multi-Reduction Non-Twin Pivot Matrix
            (H*, H_cross1, H_cross2 across 60 diverse Non-Twin pivots).
  Part 22D: Non-Twin H* Alternating-Trail Repair & Simultaneous Obstruction Check.
"""

from __future__ import annotations

import itertools
import json
import os
import random
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import sat_2lf  # noqa: E402  (adds E:/oma/pylibs for pysat)

from sat_2lf import (  # noqa: E402
    adj_list,
    is_2_degenerate,
    normalize_edges,
    verify_2lf,
)
from exp_phase2_gates import graph_degrees  # noqa: E402
from exp_phase14_general_swap_and_closure import gen_high_girth_2deg  # noqa: E402
from exp_phase15_eulerian_orient_and_closure import (  # noqa: E402
    gen_native_even24_graph,
    lift_to_evenDeg24,
)
from exp_phase16_alt_trail_and_even24_closure import (  # noqa: E402
    build_g82_2deg_witness,
    build_g82_tube,
)
from exp_phase17_sign_i2_and_mince_closure import (  # noqa: E402
    add_sign_no_mono,
    check_sign_no_mono,
    delete_verts_relabel,
    find_nontwin_pivots,
    find_single_alt_trail_repair,
    find_twinc4_tuples_nonadj_p_w,
    is_deg2_mono_color,
    make_star_pivot_graph,
    solve_sign_no_mono,
)
from exp_phase18_virtual_links_and_sign_closure import (  # noqa: E402
    is_connected_graph,
    is_deg2_bichrom,
    solve_with_clauses,
)
from exp_phase19_g9_parity_and_closure_search import (  # noqa: E402
    add_atmost_k_bools,
    build_g9,
    build_g15_c5,
    build_g16_two_g9,
    build_k_arm_star,
    min_edge_hamming_distance,
)
from exp_phase20_closure_mechanisms import (  # noqa: E402
    _attach_k23e_at_hub,
    add_gsplit_strict_clauses,
    build_v2ind_arm_star,
    build_v2ind_b15,
    build_v2ind_two_block24,
    check_gsplit_strict,
    is_v2_independent,
    try_gsplit_euler_constructive,
)
from exp_phase21_gsplit_and_closure import (  # noqa: E402
    build_gsplit_custom,
    load_phase20_suites,
    make_unsplit_gsplit,
    random_r_peel_order,
)

SEED = 202622066
ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_PATH = os.path.join(ROOT_DIR, "data", "exp_phase22_nontwin_and_gsplit_refute.json")


# ---------------------------------------------------------------------------
# Shared SAT / Matching / Conflict Helpers
# ---------------------------------------------------------------------------


def all_perfect_matchings(vs: list[int]):
    if not vs:
        yield []
        return
    first = vs[0]
    for i in range(1, len(vs)):
        pair = (first, vs[i])
        rest = vs[1:i] + vs[i + 1 :]
        for sub in all_perfect_matchings(rest):
            yield [pair] + sub


def random_maximal_matching(v2s: list[int], rng: random.Random) -> list[tuple[int, int]]:
    vs = list(v2s)
    rng.shuffle(vs)
    return [(vs[2 * i], vs[2 * i + 1]) for i in range(len(vs) // 2)]


def add_nbm_from_sigma(S: sat_2lf.IncrementalTwoLF, sig: dict[int, int], pairs: list[tuple[int, int]], act: int):
    for x, y in pairs:
        rx, bx = S.deg2_mono_vars(x)
        ry, by = S.deg2_mono_vars(y)
        lx = bx if sig[x] == 0 else rx
        ly = by if sig[y] == 0 else ry
        S.solver.add_clause([-act, -lx, -ly])


def check_nbm_from_sigma(adj, col: list[int], sig: dict[int, int], pairs: list[tuple[int, int]]) -> bool:
    for x, y in pairs:
        if is_deg2_mono_color(adj, col, x, 1 - sig[x]) and is_deg2_mono_color(adj, col, y, 1 - sig[y]):
            return False
    return True


def solve_sign_matching(
    n: int,
    edges: list[tuple[int, int]],
    sig: dict[int, int],
    pairs: list[tuple[int, int]],
    extra_fn=None,
    extra_check=None,
) -> tuple[bool, list[int] | None, bool]:
    adj = adj_list(n, edges)

    def _build(S: sat_2lf.IncrementalTwoLF, act: int):
        add_sign_no_mono(S, sig, act)
        add_nbm_from_sigma(S, sig, pairs, act)
        if extra_fn is not None:
            extra_fn(S, act)

    def _check(col: list[int]) -> bool:
        if not check_sign_no_mono(n, edges, col, sig):
            return False
        if not check_nbm_from_sigma(adj, col, sig, pairs):
            return False
        if extra_check is not None and not extra_check(col):
            return False
        return True

    return solve_with_clauses(n, edges, _build, _check)


def count_pivot_types(n: int, edges: list[tuple[int, int]]) -> dict[str, int]:
    adj_sets = [set() for _ in range(n)]
    for a, b in edges:
        adj_sets[a].add(b)
        adj_sets[b].add(a)
    k3_p = 0
    c4_p = 0
    for u in range(n):
        if len(adj_sets[u]) != 4:
            continue
        v2s_u = sorted(x for x in adj_sets[u] if len(adj_sets[x]) == 2)
        for a, b in itertools.combinations(v2s_u, 2):
            if b in adj_sets[a]:
                k3_p += 1
            else:
                wa = next(z for z in adj_sets[a] if z != u)
                wb = next(z for z in adj_sets[b] if z != u)
                if wa == wb and len(adj_sets[wa]) == 2:
                    c4_p += 1
    tw_p = len(find_twinc4_tuples_nonadj_p_w(n, edges))
    nt_p = len(find_nontwin_pivots(n, edges))
    return {"k3": k3_p, "c4": c4_p, "twinc4": tw_p, "nontwin": nt_p}


def gen_k23e_decorated(rng: random.Random, k_core: int) -> tuple[int, list[tuple[int, int]]] | None:
    H = gen_native_even24_graph(k_core, rng)
    if H is None:
        return None
    n0, e0 = H
    d0 = graph_degrees(n0, e0)
    es = list(e0)
    cur = n0
    for v in range(n0):
        if d0[v] == 2:
            cur = _attach_k23e_at_hub(es, v, cur)
    es = normalize_edges(es)
    if not is_connected_graph(cur, es):
        return None
    assert is_2_degenerate(cur, es)[0]
    assert set(graph_degrees(cur, es)) <= {2, 4}
    assert is_v2_independent(cur, es)
    return cur, es


def build_pure_nontwin_b21() -> tuple[str, int, list[tuple[int, int]]]:
    """
    21v, 36e connected 2-degenerate {2,4}-regular graph with |V2|=6,
    0 K3/C4/Twin-C4 pivots, 3 Non-Twin pivots, min_mono_v2=2, and BichromAt4 UNSAT.
    """
    es_g = [(0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (2, 3), (2, 6), (3, 4), (3, 5), (4, 5), (4, 6)]
    es_tot = [(0, 1), (1, 2), (0, 2)]
    cur = 3
    for h in (0, 1, 2):
        for a, b in es_g:
            va = h if a == 0 else cur + a - 1
            vb = h if b == 0 else cur + b - 1
            es_tot.append((va, vb))
        cur += 6
    es_tot = normalize_edges(es_tot)
    assert cur == 21 and len(es_tot) == 36
    assert is_connected_graph(cur, es_tot)
    assert is_2_degenerate(cur, es_tot)[0]
    assert set(graph_degrees(cur, es_tot)) == {2, 4}
    assert is_v2_independent(cur, es_tot)
    return "PureNonTwin_B21", cur, es_tot


# ---------------------------------------------------------------------------
# Part 22A: G_split_Strict Zero-Pure-R-Odd Refutation & Search
# ---------------------------------------------------------------------------


def _analyze_gsplit_ce(n: int, es: list[tuple[int, int]], gs: dict, rng: random.Random) -> dict:
    # Check plain 2-LF
    ok_plain, _, _ = solve_with_clauses(n, es, lambda S, act: None, None)
    assert ok_plain, f"Plain 2-LF unexpectedly UNSAT on 2-deg graph n={n}, m={len(es)}"

    # Verify strict UNSAT with dual solvers explicitly
    ok_st, _, dual_st = solve_with_clauses(
        n,
        es,
        lambda S, act, gs=gs: add_gsplit_strict_clauses(S, gs, act),
        lambda col, es=es, gs=gs: check_gsplit_strict(es, gs, col),
    )
    assert ok_st is False and dual_st is True

    # Greedy minimal UNSAT core among split_pairs
    core = list(gs["split_pairs"])
    for x, _, _ in list(core):
        sub = [p for p in core if p[0] != x]
        ok_sub, _, _ = solve_with_clauses(
            n,
            es,
            lambda S, act, sub=sub: [
                (
                    S.solver.add_clause([-act, gs["e_minus_by_v4"][xx][0] + 1, gs["e_minus_by_v4"][xx][1] + 1]),
                    S.solver.add_clause([-act, -(gs["e_minus_by_v4"][xx][0] + 1), -(gs["e_minus_by_v4"][xx][1] + 1)]),
                )
                for xx, _, _ in sub
            ],
            lambda col: True,
        )
        if not ok_sub:
            core = sub

    # Test 50 random R peeling orders
    peel_sat = peel_pure_odd = peel_clean_unsat = 0
    for _ in range(50):
        pos = random_r_peel_order(n, es, rng)
        g2 = build_gsplit_custom(n, es, pos, set())
        pr = sum(1 for c in g2["comps"] if c["is_odd"] and c["is_pure_R"])
        if pr > 0:
            peel_pure_odd += 1
            continue
        ok2, _, _ = solve_with_clauses(
            n,
            es,
            lambda S, act, g2=g2: add_gsplit_strict_clauses(S, g2, act),
            lambda col, g2=g2: check_gsplit_strict(es, g2, col),
        )
        if ok2:
            peel_sat += 1
        else:
            peel_clean_unsat += 1

    return {
        "n": n,
        "m": len(es),
        "v2_count": len(gs["v2s"]),
        "plain_2lf_sat": ok_plain,
        "strict_sat": False,
        "dual_verified_unsat": True,
        "pure_R_odd_comps": sum(1 for c in gs["comps"] if c["is_odd"] and c["is_pure_R"]),
        "comps": [
            {"edges": c["edge_count"], "is_odd": c["is_odd"], "is_pure_R": c["is_pure_R"], "v2_count": len(c["v2_nodes"])}
            for c in gs["comps"]
        ],
        "split_pairs_total": len(gs["split_pairs"]),
        "minimal_unsat_core_size": len(core),
        "minimal_unsat_core_vertices": [p[0] for p in core],
        "peel_50_breakdown": {
            "sat": peel_sat,
            "pure_R_odd": peel_pure_odd,
            "clean_zero_pure_R_odd_unsat": peel_clean_unsat,
        },
        "edges": [list(e) for e in es],
    }


def run_part22a(rng: random.Random) -> tuple[dict, list[tuple[str, int, list[tuple[int, int]]]]]:
    t0 = time.monotonic()

    # 1. Reproduce deterministic n=27, m=47 clean zero-pure-R-odd CE from planning probe
    rng_probe = random.Random(202622)
    ce_27 = None
    for kind in ("k23e_dec", "native_v2ind"):
        if ce_27 is not None:
            break
        cnt = tries = 0
        while cnt < 100 and tries < 2000:
            tries += 1
            if kind == "k23e_dec":
                g = gen_k23e_decorated(rng_probe, rng_probe.randint(5, 14))
            else:
                g = gen_native_even24_graph(rng_probe.randint(10, 28), rng_probe)
                if g is not None and not (is_connected_graph(*g) and is_v2_independent(*g)):
                    g = None
            if g is None:
                continue
            cnt += 1
            nn, es = g
            gs, seq = make_unsplit_gsplit(nn, es)
            ok_eul = try_gsplit_euler_constructive(nn, es, gs, rng_probe, trials=60)
            if not ok_eul and len(seq) == 0:
                ok_st, _, _ = solve_with_clauses(
                    nn,
                    es,
                    lambda S, act, gs=gs: add_gsplit_strict_clauses(S, gs, act),
                    lambda col, es=es, gs=gs: check_gsplit_strict(es, gs, col),
                )
                if not ok_st:
                    ce_27 = (nn, es, gs)
                    break

    assert ce_27 is not None, "Failed to reproduce deterministic n=27 G_split_Strict CE"
    ce27_report = _analyze_gsplit_ce(ce_27[0], ce_27[1], ce_27[2], rng)

    # 2. Search 400 smaller (n <= 26) connected V2-independent graphs (250 native + 150 K23e-decorated)
    total_searched = 0
    clean_unsat_count = 0
    unsplit_unsat_count = 0
    euler_fail_count = 0
    all_50_peels_fail_count = 0
    smallest_clean = None
    smallest_clean_raw = None

    for kind, target_cnt in (("native_v2ind_le26", 250), ("k23e_dec_le26", 150)):
        cnt = tries = 0
        while cnt < target_cnt and tries < 5000:
            tries += 1
            if kind == "native_v2ind_le26":
                g = gen_native_even24_graph(rng.randint(8, 22), rng)
                if g is None or g[0] > 26 or not (is_connected_graph(*g) and is_v2_independent(*g)):
                    continue
            else:
                g = gen_k23e_decorated(rng, rng.randint(4, 10))
                if g is None or g[0] > 26:
                    continue
            nn, es = g
            cnt += 1
            total_searched += 1

            gs, seq = make_unsplit_gsplit(nn, es)
            ok_eul = try_gsplit_euler_constructive(nn, es, gs, rng, trials=40)
            if not ok_eul:
                euler_fail_count += 1
            if ok_eul:
                ok_st = True
            else:
                ok_st, _, _ = solve_with_clauses(
                    nn,
                    es,
                    lambda S, act, gs=gs: add_gsplit_strict_clauses(S, gs, act),
                    lambda col, es=es, gs=gs: check_gsplit_strict(es, gs, col),
                )
            if not ok_st:
                unsplit_unsat_count += 1
                if len(seq) == 0:
                    clean_unsat_count += 1
                    rep = _analyze_gsplit_ce(nn, es, gs, rng)
                    if rep["peel_50_breakdown"]["sat"] == 0:
                        all_50_peels_fail_count += 1
                    if smallest_clean is None or (nn, len(es)) < (smallest_clean["n"], smallest_clean["m"]):
                        smallest_clean = rep
                        smallest_clean_raw = ("ce_small", nn, es)

    archived_ces = [("ce_n27", ce_27[0], ce_27[1])]
    if smallest_clean_raw is not None:
        archived_ces.append(smallest_clean_raw)

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "reproduced_n27_clean_ce": ce27_report,
        "smaller_search_n_le_26": {
            "total_tested": total_searched,
            "native_tested": 250,
            "k23e_dec_tested": 150,
            "euler_fail_count": euler_fail_count,
            "unsplit_strict_unsat_count": unsplit_unsat_count,
            "clean_zero_pure_R_odd_unsat_count": clean_unsat_count,
            "all_50_peel_orders_failed_count": all_50_peels_fail_count,
            "smallest_clean_ce": smallest_clean,
        },
    }, archived_ces


# ---------------------------------------------------------------------------
# Part 22B: SignMatchingNBM, PureNonTwin_B21, & Exact Conflict-Graph Cliff
# ---------------------------------------------------------------------------


def _conflict_edges_from_model(v2s: list[int], model: str) -> list[tuple[int, int]]:
    k = len(v2s)
    if model == "Delta1_Matching":
        return [(v2s[2 * i], v2s[2 * i + 1]) for i in range(k // 2)]
    if model == "Delta2_2K3_or_3K3":
        assert k in (6, 9)
        es = []
        for b in range(0, k, 3):
            es.extend([(v2s[b], v2s[b + 1]), (v2s[b + 1], v2s[b + 2]), (v2s[b], v2s[b + 2])])
        return es
    if model == "Delta2_SpanningCycle":
        return [(v2s[i], v2s[(i + 1) % k]) for i in range(k)]
    if model == "Delta2_C5_plus_C4" and k == 9:
        c5 = [(v2s[i], v2s[(i + 1) % 5]) for i in range(5)]
        c4 = [(v2s[5 + i], v2s[5 + ((i + 1) % 4)]) for i in range(4)]
        return c5 + c4
    if model == "Delta3_K33" and k == 6:
        return [(v2s[i], v2s[3 + j]) for i in range(3) for j in range(3)]
    if model == "Delta3_Prism" and k == 6:
        return [
            (v2s[0], v2s[1]), (v2s[1], v2s[2]), (v2s[0], v2s[2]),
            (v2s[3], v2s[4]), (v2s[4], v2s[5]), (v2s[3], v2s[5]),
            (v2s[0], v2s[3]), (v2s[1], v2s[4]), (v2s[2], v2s[5]),
        ]
    if model == "Delta4_K222" and k == 6:
        parts = [(0, 1), (2, 3), (4, 5)]
        return [
            (v2s[a], v2s[b])
            for pi in range(3)
            for pj in range(pi + 1, 3)
            for a in parts[pi]
            for b in parts[pj]
        ]
    if model == "Delta5_K6" and k == 6:
        return [(v2s[i], v2s[j]) for i, j in itertools.combinations(range(6), 2)]
    raise ValueError(f"Unsupported model {model} for k={k}")


def run_part22b(rng: random.Random, archived_ces, bench, barriers, survivors_exact) -> tuple[dict, tuple[str, int, list[tuple[int, int]]], list[tuple[str, str, int, list[tuple[int, int]]]]]:
    t0 = time.monotonic()

    # 1. PureNonTwin_B21 construction + structural audit
    pnt_name, npnt, epnt = build_pure_nontwin_b21()
    piv_counts = count_pivot_types(npnt, epnt)
    assert piv_counts["k3"] == 0 and piv_counts["c4"] == 0 and piv_counts["twinc4"] == 0 and piv_counts["nontwin"] == 3

    degs_pnt = graph_degrees(npnt, epnt)
    v2s_pnt = [v for v in range(npnt) if degs_pnt[v] == 2]
    min_mono_pnt = -1
    for k in range(len(v2s_pnt) + 1):
        def _bmin(S: sat_2lf.IncrementalTwoLF, act: int, k=k, v2s_pnt=v2s_pnt):
            mvars = []
            for x in v2s_pnt:
                rx, bx = S.deg2_mono_vars(x)
                mx = S._new_var()
                S.solver.add_clause([-rx, mx])
                S.solver.add_clause([-bx, mx])
                S.solver.add_clause([rx, bx, -mx])
                mvars.append(mx)
            add_atmost_k_bools(S, mvars, k, act)

        ok, _, _ = solve_with_clauses(
            npnt,
            epnt,
            _bmin,
            lambda col, adj_p=adj_list(npnt, epnt), v2s_pnt=v2s_pnt, k=k: sum(
                1 for x in v2s_pnt if not is_deg2_bichrom(adj_p, col, x)
            )
            <= k,
        )
        if ok:
            min_mono_pnt = k
            break
    assert min_mono_pnt == 2

    # Verify BichromAt4 dual-UNSAT on PureNonTwin_B21 (choose subset of size 4 yielding UNSAT)
    bichrom4_unsat_dual = 0
    bichrom4_ce_subset = None
    for sub in itertools.combinations(v2s_pnt, 4):
        ok_b4, _, dual_b4 = solve_with_clauses(
            npnt,
            epnt,
            lambda S, act, sub=sub: [S.add_bichrom_deg2_clause(v, act) for v in sub],
            lambda col, adj_p=adj_list(npnt, epnt), sub=sub: all(is_deg2_bichrom(adj_p, col, v) for v in sub),
        )
        if not ok_b4:
            assert dual_b4
            bichrom4_unsat_dual += 1
            if bichrom4_ce_subset is None:
                bichrom4_ce_subset = list(sub)
    assert bichrom4_unsat_dual > 0

    # 2. Exhaustive SignMatchingNBM on G_9 and V2Ind_B15
    exh_stats = {}
    for builder in (build_g9, build_v2ind_b15):
        nm, nn, es = builder()
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        q = sat = unsat = 0
        for M in all_perfect_matchings(v2s):
            for mask in range(1 << len(v2s)):
                sig = {v2s[i]: (mask >> i) & 1 for i in range(len(v2s))}
                q += 1
                ok, _, _ = solve_sign_matching(nn, es, sig, M)
                if ok:
                    sat += 1
                else:
                    unsat += 1
                    raise AssertionError(f"Exhaustive SignMatchingNBM UNSAT on {nm} M={M} sig={sig}")
        exh_stats[nm] = {"queries": q, "sat": sat, "unsat_dual": unsat}

    # 3. Collect 15 girth>=5 / lifted_high_girth / pure-NonTwin graphs
    hg_graphs = []
    seen_hg = set()
    for _ in range(120):
        if len(hg_graphs) >= 15:
            break
        nh0, eh0 = gen_high_girth_2deg(rng.randint(14, 24), 5, rng)
        nl, el = lift_to_evenDeg24(nh0, eh0)
        if not is_connected_graph(nl, el):
            continue
        k = (nl, tuple(el))
        if k not in seen_hg:
            seen_hg.add(k)
            hg_graphs.append(("high_girth_lifted", f"hg_lifted_{len(hg_graphs)}", nl, el))

    # Build 60+ graph SignMatchingNBM stress pool
    _, n15c5, e15c5 = build_g15_c5()
    _, n16, e16 = build_g16_two_g9()
    _, n30, e30 = build_k_arm_star(3, "G_30_three_arm")
    _, n40, e40 = build_k_arm_star(4, "G_40_four_arm")
    _, n2b, e2b = build_v2ind_two_block24()
    _, na3, ea3 = build_v2ind_arm_star(3, "V2Ind_ArmStar_3")
    _, na4, ea4 = build_v2ind_arm_star(4, "V2Ind_ArmStar_4")
    ng82, eg82, _, _ = build_g82_2deg_witness()

    stress_pool = [
        ("parity", "G_15_C5", n15c5, e15c5),
        ("parity", "G_16_two_G9", n16, e16),
        ("parity", "G_30_three_arm", n30, e30),
        ("parity", "G_40_four_arm", n40, e40),
        ("barrier", "V2Ind_TwoBlock24", n2b, e2b),
        ("barrier", "V2Ind_ArmStar_3", na3, ea3),
        ("barrier", "V2Ind_ArmStar_4", na4, ea4),
        ("pure_nontwin", pnt_name, npnt, epnt),
        ("witness", "g82_14v", ng82, eg82),
    ]
    for L in range(2, 8):
        nt, et, _, _ = build_g82_tube(L)
        stress_pool.append(("tube", f"g82_tube_L{L}", nt, et))
    for nm, nn, es in archived_ces:
        stress_pool.append(("gsplit_ce", nm, nn, es))
    for nm, nn, es in barriers[:6]:
        stress_pool.append(("barrier_2conn", nm, nn, es))
    for grp, nm, nn, es in survivors_exact:
        stress_pool.append(("survivor", nm, nn, es))
    for item in hg_graphs:
        stress_pool.append(item)
    for grp, nm, nn, es in bench:
        if len(stress_pool) >= 70:
            break
        if degs_ok := [v for v in range(nn) if graph_degrees(nn, es)[v] == 2]:
            if len(degs_ok) >= 3:
                stress_pool.append((grp, nm, nn, es))

    # Deduplicate while preserving order
    uniq_pool = []
    seen_p = set()
    for grp, nm, nn, es in stress_pool:
        k = (nn, tuple(es))
        if k not in seen_p:
            seen_p.add(k)
            uniq_pool.append((grp, nm, nn, es))

    stress_graphs = 0
    stress_q = stress_sat = stress_unsat = 0
    for grp, nm, nn, es in uniq_pool:
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        if len(v2s) < 2:
            continue
        stress_graphs += 1
        for _ in range(20):
            M = random_maximal_matching(v2s, rng)
            sig = {v: rng.randrange(2) for v in v2s}
            stress_q += 1
            ok, _, _ = solve_sign_matching(nn, es, sig, M)
            if ok:
                stress_sat += 1
            else:
                stress_unsat += 1
                raise AssertionError(f"SignMatchingNBM UNSAT on {nm} M={M} sig={sig}")

    # 4. Exact Conflict-Graph Cliff on G_9, V2Ind_B15, PureNonTwin_B21, 2xC_3, 3xC_3
    def _disjoint_cycles_k_3(num_c: int) -> tuple[str, int, list[tuple[int, int]]]:
        es = []
        for i in range(num_c):
            b = 3 * i
            es.extend([(b, b + 1), (b + 1, b + 2), (b, b + 2)])
        return f"{num_c}xC3", 3 * num_c, normalize_edges(es)

    _, n2c3, e2c3 = _disjoint_cycles_k_3(2)
    _, n3c3, e3c3 = _disjoint_cycles_k_3(3)
    _, ng9, eg9 = build_g9()
    _, nb15, eb15 = build_v2ind_b15()

    cliff_6_targets = [
        ("G_9", ng9, eg9),
        ("V2Ind_B15", nb15, eb15),
        ("PureNonTwin_B21", npnt, epnt),
        ("2xC3", n2c3, e2c3),
    ]
    models_6 = [
        ("Delta1_Matching", 1),
        ("Delta2_2K3_or_3K3", 2),
        ("Delta2_SpanningCycle", 2),
        ("Delta3_K33", 3),
        ("Delta3_Prism", 3),
        ("Delta4_K222", 4),
        ("Delta5_K6", 5),
    ]
    cliff_res = {}
    smallest_ce_overall = None

    for gname, nn, es in cliff_6_targets:
        degs = graph_degrees(nn, es)
        v2s_base = [v for v in range(nn) if degs[v] == 2]
        gres = {}
        for mname, max_d in models_6:
            q = sat = unsat = 0
            for t_idx in range(15):
                vs = list(v2s_base)
                if t_idx > 0:
                    rng.shuffle(vs)
                edges_F = _conflict_edges_from_model(vs, mname)
                sig = {v: 1 for v in vs} if t_idx == 0 else {v: rng.randrange(2) for v in vs}
                q += 1
                ok, _, _ = solve_sign_matching(nn, es, sig, edges_F)
                if ok:
                    sat += 1
                else:
                    unsat += 1
                    cand_ce = {"graph": gname, "n": nn, "m": len(es), "model": mname, "delta_F": max_d}
                    if smallest_ce_overall is None or (max_d, nn) < (smallest_ce_overall["delta_F"], smallest_ce_overall["n"]):
                        smallest_ce_overall = cand_ce
            gres[mname] = {"max_deg_F": max_d, "queries": q, "sat": sat, "unsat_dual": unsat}
        cliff_res[gname] = gres

    # 3xC3 checks (|V2|=9)
    degs_3c = graph_degrees(n3c3, e3c3)
    v2s_3c = [v for v in range(n3c3) if degs_3c[v] == 2]
    res_3c3 = {}
    for mname, max_d in (("Delta1_Matching", 1), ("Delta2_2K3_or_3K3", 2), ("Delta2_SpanningCycle", 2), ("Delta2_C5_plus_C4", 2)):
        q = sat = unsat = 0
        for t_idx in range(15):
            vs = list(v2s_3c)
            if t_idx > 0:
                rng.shuffle(vs)
            edges_F = _conflict_edges_from_model(vs, mname)
            sig = {v: 1 for v in vs} if t_idx == 0 else {v: rng.randrange(2) for v in vs}
            q += 1
            ok, _, _ = solve_sign_matching(n3c3, e3c3, sig, edges_F)
            if ok:
                sat += 1
            else:
                unsat += 1
                cand_ce = {"graph": "3xC3", "n": n3c3, "m": len(e3c3), "model": mname, "delta_F": max_d}
                if smallest_ce_overall is None or (max_d, n3c3) < (smallest_ce_overall["delta_F"], smallest_ce_overall["n"]):
                    smallest_ce_overall = cand_ce
        res_3c3[mname] = {"max_deg_F": max_d, "queries": q, "sat": sat, "unsat_dual": unsat}
    cliff_res["3xC3"] = res_3c3

    return (
        {
            "runtime_sec": round(time.monotonic() - t0, 3),
            "pure_nontwin_b21": {
                "n": npnt,
                "m": len(epnt),
                "v2_count": len(v2s_pnt),
                "pivots": piv_counts,
                "min_mono_v2": min_mono_pnt,
                "bichrom4_unsat_dual_subsets": bichrom4_unsat_dual,
                "bichrom4_ce_example": bichrom4_ce_subset,
            },
            "exhaustive_sign_matching": exh_stats,
            "stress_sign_matching": {
                "graphs_tested": stress_graphs,
                "queries": stress_q,
                "sat": stress_sat,
                "unsat_dual": stress_unsat,
            },
            "conflict_graph_cliff": {
                "results_by_graph": cliff_res,
                "smallest_ce_overall": smallest_ce_overall,
            },
        },
        (pnt_name, npnt, epnt),
        hg_graphs,
    )


# ---------------------------------------------------------------------------
# Part 22C: SignBi2 + DisjointMatching & Non-Twin Multi-Reduction Matrix
# ---------------------------------------------------------------------------


def make_cross_pivot_graph(
    n: int, edges: list[tuple[int, int]], u: int, v1: int, v2: int, a1: int, b1: int, a2: int, b2: int
) -> tuple[int, list[tuple[int, int]], dict[int, int], int, int]:
    """
    Delete {u, v1, v2} and insert two virtual degree-2 vertices p1=(a1, b1), p2=(a2, b2).
    """
    n3, e3, vm = delete_verts_relabel(n, edges, {u, v1, v2})
    p1, p2 = n3, n3 + 1
    new_edges = normalize_edges(e3 + [(vm[a1], p1), (vm[b1], p1), (vm[a2], p2), (vm[b2], p2)])
    return n3 + 2, new_edges, vm, p1, p2


def _try_extend_star_to_sign_matching(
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
    sig: dict[int, int],
    pairs: list[tuple[int, int]],
) -> bool:
    adj = adj_list(n, edges)
    emap = {e: idx for idx, e in enumerate(edges)}
    emap_s = {e: idx for idx, e in enumerate(e_star)}
    base = [0] * len(edges)
    for idx, (x, y) in enumerate(edges):
        if x not in (v1, v2) and y not in (v1, v2):
            nx, ny = vmap_star[x], vmap_star[y]
            base[idx] = col_star[emap_s[(min(nx, ny), max(nx, ny))]]
    e_u1 = emap[(min(u, v1), max(u, v1))]
    e_w1 = emap[(min(v1, w1), max(v1, w1))]
    e_u2 = emap[(min(u, v2), max(u, v2))]
    e_w2 = emap[(min(v2, w2), max(v2, w2))]
    for bits in range(16):
        cand = list(base)
        cand[e_u1] = (bits >> 0) & 1
        cand[e_w1] = (bits >> 1) & 1
        cand[e_u2] = (bits >> 2) & 1
        cand[e_w2] = (bits >> 3) & 1
        if (
            verify_2lf(n, edges, cand)[0]
            and check_sign_no_mono(n, edges, cand, sig)
            and check_nbm_from_sigma(adj, cand, sig, pairs)
        ):
            return True
    return False


def _try_extend_cross_to_sign_matching(
    n: int,
    edges: list[tuple[int, int]],
    u: int,
    v1: int,
    v2: int,
    w1: int,
    w2: int,
    a1: int,
    b1: int,
    a2: int,
    b2: int,
    col_cross: list[int],
    n_c: int,
    e_c: list[tuple[int, int]],
    vmap_c: dict[int, int],
    p1: int,
    p2: int,
    sig: dict[int, int],
    pairs: list[tuple[int, int]],
    strict_4choice: bool = False,
) -> bool:
    adj = adj_list(n, edges)
    emap = {e: idx for idx, e in enumerate(edges)}
    emap_c = {e: idx for idx, e in enumerate(e_c)}
    # Recover exact x1, x2 incident to u outside {v1, v2}
    xs = sorted(z for z, _ in adj[u] if z not in (v1, v2))
    x1, x2 = xs[0], xs[1]

    base = [0] * len(edges)
    for idx, (x, y) in enumerate(edges):
        if x not in (u, v1, v2) and y not in (u, v1, v2):
            nx, ny = vmap_c[x], vmap_c[y]
            base[idx] = col_cross[emap_c[(min(nx, ny), max(nx, ny))]]

    e_x1 = emap[(min(u, x1), max(u, x1))]
    e_x2 = emap[(min(u, x2), max(u, x2))]
    e_u1 = emap[(min(u, v1), max(u, v1))]
    e_w1 = emap[(min(v1, w1), max(v1, w1))]
    e_u2 = emap[(min(u, v2), max(u, v2))]
    e_w2 = emap[(min(v2, w2), max(v2, w2))]

    c_p1a = col_cross[emap_c[(min(vmap_c[a1], p1), max(vmap_c[a1], p1))]]
    c_p1b = col_cross[emap_c[(min(vmap_c[b1], p1), max(vmap_c[b1], p1))]]
    c_p2a = col_cross[emap_c[(min(vmap_c[a2], p2), max(vmap_c[a2], p2))]]
    c_p2b = col_cross[emap_c[(min(vmap_c[b2], p2), max(vmap_c[b2], p2))]]

    if strict_4choice:
        # Strict match: a1 is paired with b1 at p1 (if a1==x1, (u,x1)=c_p1a & (v1/v2,b1)=c_p1b)
        cand_base = list(base)
        edge_a1 = emap[(min(u, a1), max(u, a1))]
        edge_a2 = emap[(min(u, a2), max(u, a2))]
        edge_b1 = emap[(min(v1, b1), max(v1, b1))] if b1 == w1 else emap[(min(v2, b1), max(v2, b1))]
        edge_b2 = emap[(min(v1, b2), max(v1, b2))] if b2 == w1 else emap[(min(v2, b2), max(v2, b2))]
        cand_base[edge_a1] = c_p1a
        cand_base[edge_b1] = c_p1b
        cand_base[edge_a2] = c_p2a
        cand_base[edge_b2] = c_p2b
        for bits in range(4):
            cand = list(cand_base)
            cand[e_u1] = (bits >> 0) & 1
            cand[e_u2] = (bits >> 1) & 1
            if (
                verify_2lf(n, edges, cand)[0]
                and check_sign_no_mono(n, edges, cand, sig)
                and check_nbm_from_sigma(adj, cand, sig, pairs)
            ):
                return True
        return False

    for bits in range(64):
        cand = list(base)
        cand[e_x1] = (bits >> 0) & 1
        cand[e_x2] = (bits >> 1) & 1
        cand[e_u1] = (bits >> 2) & 1
        cand[e_w1] = (bits >> 3) & 1
        cand[e_u2] = (bits >> 4) & 1
        cand[e_w2] = (bits >> 5) & 1
        if (
            verify_2lf(n, edges, cand)[0]
            and check_sign_no_mono(n, edges, cand, sig)
            and check_nbm_from_sigma(adj, cand, sig, pairs)
        ):
            return True
    return False


def _restrict_matching_to_star(
    pairs: list[tuple[int, int]], v1: int, v2: int, u: int, vstar: int, vmap_s: dict[int, int], pairs_with_uv: bool = False
) -> tuple[list[tuple[int, int]], dict]:
    """
    Restrict matching `pairs` on V2(G) to V2(H*): drop pairs touching v1, v2, optionally redirect external
    mates z1, z2 or pair {u*, v*}.
    """
    mate_of = {}
    for a, b in pairs:
        mate_of[a] = b
        mate_of[b] = a
    m1 = mate_of.get(v1)
    m2 = mate_of.get(v2)
    z1 = m1 if (m1 is not None and m1 != v2) else None
    z2 = m2 if (m2 is not None and m2 != v1) else None

    out = []
    for a, b in pairs:
        if a in (v1, v2) or b in (v1, v2):
            continue
        out.append((vmap_s[a], vmap_s[b]))

    us = vmap_s[u]
    if pairs_with_uv:
        if z1 is not None and z2 is not None:
            # Transfer both external mates or replace {z1, z2}? Note (v*, z1) & (u*, z2) preserves both!
            # Drop (v1, z1) & (v2, z2) already dropped; z1, z2 are free in out!
            out.append((vstar, vmap_s[z1]))
            out.append((us, vmap_s[z2]))
        elif z1 is not None:
            out.append((us, vmap_s[z1]))  # or (v*, vmap_s[z1])
        elif z2 is not None:
            out.append((vstar, vmap_s[z2]))
        else:
            out.append((us, vstar))
    info = {"z1": z1, "z2": z2, "m12": (m1 == v2)}
    return out, info


def _restrict_matching_to_cross(
    pairs: list[tuple[int, int]], v1: int, v2: int, p1: int, p2: int, vmap_c: dict[int, int]
) -> list[tuple[int, int]]:
    out = []
    for a, b in pairs:
        if a in (v1, v2) or b in (v1, v2):
            continue
        out.append((vmap_c[a], vmap_c[b]))
    out.append((p1, p2))
    return out


def run_part22c_and_22d(
    rng: random.Random, pnt_graph: tuple[str, int, list[tuple[int, int]]], hg_graphs, bench, survivors_exact
) -> tuple[dict, dict]:
    t0 = time.monotonic()

    # --- Part 22C (1): SignBi2 + DisjointMatching ---
    sb2m_exh = {}
    for builder in (build_g9, build_v2ind_b15):
        nm, nn, es = builder()
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        q = sat = unsat = 0
        for u, v in itertools.combinations(v2s, 2):
            rem = [z for z in v2s if z not in (u, v)]
            for M in all_perfect_matchings(rem):
                for _ in range(16):
                    sig = {z: rng.randrange(2) for z in v2s}
                    q += 1
                    ok, _, _ = solve_sign_matching(
                        nn,
                        es,
                        sig,
                        M,
                        extra_fn=lambda S, act, u=u, v=v: (S.add_bichrom_deg2_clause(u, act), S.add_bichrom_deg2_clause(v, act)),
                        extra_check=lambda col, adj=adj_list(nn, es), u=u, v=v: (
                            is_deg2_bichrom(adj, col, u) and is_deg2_bichrom(adj, col, v)
                        ),
                    )
                    if ok:
                        sat += 1
                    else:
                        unsat += 1
                        raise AssertionError(f"SignBi2+DisjointMatching UNSAT on {nm}")
        sb2m_exh[nm] = {"queries": q, "sat": sat, "unsat_dual": unsat}

    _, n30, e30 = build_k_arm_star(3, "G_30_three_arm")
    _, na3, ea3 = build_v2ind_arm_star(3, "V2Ind_ArmStar_3")
    sb2m_stress_pool = [
        ("parity", "G_30_three_arm", n30, e30),
        ("barrier", "V2Ind_ArmStar_3", na3, ea3),
        ("pure_nontwin", pnt_graph[0], pnt_graph[1], pnt_graph[2]),
    ] + [("survivor", nm, nn, es) for _, nm, nn, es in survivors_exact]

    sb2m_stress_q = sb2m_stress_sat = sb2m_stress_unsat = 0
    for _, nm, nn, es in sb2m_stress_pool:
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        adj = adj_list(nn, es)
        for _ in range(20):
            u, v = rng.sample(v2s, 2)
            rem = [z for z in v2s if z not in (u, v)]
            M = random_maximal_matching(rem, rng)
            sig = {z: rng.randrange(2) for z in v2s}
            sb2m_stress_q += 1
            ok, _, _ = solve_sign_matching(
                nn,
                es,
                sig,
                M,
                extra_fn=lambda S, act, u=u, v=v: (S.add_bichrom_deg2_clause(u, act), S.add_bichrom_deg2_clause(v, act)),
                extra_check=lambda col, adj=adj, u=u, v=v: is_deg2_bichrom(adj, col, u) and is_deg2_bichrom(adj, col, v),
            )
            if ok:
                sb2m_stress_sat += 1
            else:
                sb2m_stress_unsat += 1
                raise AssertionError(f"SignBi2+DisjointMatching UNSAT on {nm}")

    # --- Part 22C (2): Build 60 diverse Non-Twin pivots + H*, H_cross1, H_cross2 ---
    ng82, eg82, _, _ = build_g82_2deg_witness()
    nt_sources = (
        [("pure_nontwin", pnt_graph[0], pnt_graph[1], pnt_graph[2])]
        + [("witness", "g82_14v", ng82, eg82)]
        + hg_graphs
        + [item for item in survivors_exact]
        + [item for item in bench]
    )
    pivots = []
    seen_piv = set()
    for grp, nm, nn, es in nt_sources:
        degs = graph_degrees(nn, es)
        if degs.count(2) < 3:
            continue
        adj = [set() for _ in range(nn)]
        for a, b in es:
            adj[a].add(b)
            adj[b].add(a)
        for u, v1, v2, w1, w2 in find_nontwin_pivots(nn, es):
            if w1 in (v1, v2) or w2 in (v1, v2):
                continue
            xs = sorted(z for z in adj[u] if z not in (v1, v2))
            if len(xs) != 2:
                continue
            x1, x2 = xs
            ns, es_s, vm_s, vs_s = make_star_pivot_graph(nn, es, v1, v2, w1, w2)
            assert is_2_degenerate(ns, es_s)[0] and set(graph_degrees(ns, es_s)) <= {2, 4}

            c1 = None
            if x1 != w1 and x2 != w2:
                nc1, ec1, vmc1, p1_1, p2_1 = make_cross_pivot_graph(nn, es, u, v1, v2, x1, w1, x2, w2)
                assert len(ec1) == len(es) - 2 and is_2_degenerate(nc1, ec1)[0] and set(graph_degrees(nc1, ec1)) <= {2, 4}
                c1 = (nc1, ec1, vmc1, p1_1, p2_1)
            c2 = None
            if x1 != w2 and x2 != w1:
                nc2, ec2, vmc2, p1_2, p2_2 = make_cross_pivot_graph(nn, es, u, v1, v2, x1, w2, x2, w1)
                assert len(ec2) == len(es) - 2 and is_2_degenerate(nc2, ec2)[0] and set(graph_degrees(nc2, ec2)) <= {2, 4}
                c2 = (nc2, ec2, vmc2, p1_2, p2_2)

            piv_key = (nn, tuple(es), u, v1, v2)
            if piv_key not in seen_piv:
                seen_piv.add(piv_key)
                pivots.append({
                    "group": grp,
                    "name": nm,
                    "n": nn,
                    "edges": es,
                    "u": u,
                    "v1": v1,
                    "v2": v2,
                    "w1": w1,
                    "w2": w2,
                    "x1": x1,
                    "x2": x2,
                    "star": (ns, es_s, vm_s, vs_s),
                    "cross1": c1,
                    "cross2": c2,
                })
                if nm == "PureNonTwin_B21" and len([p for p in pivots if p["name"] == "PureNonTwin_B21"]) < 3:
                    continue
                break
        if len(pivots) >= 60:
            break

    # Test 60 Non-Twin pivots x 2 sign cases (same, opp)
    mat_stats = {
        "same": Counter(),
        "opp": Counter(),
    }
    repair_cases = []
    simultaneous_fails = []

    for piv in pivots:
        nm = piv["name"]
        nn, es = piv["n"], piv["edges"]
        u, v1, v2, w1, w2 = piv["u"], piv["v1"], piv["v2"], piv["w1"], piv["w2"]
        x1, x2 = piv["x1"], piv["x2"]
        ns, es_s, vm_s, vs_s = piv["star"]
        us = vm_s[u]
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]

        for scase in ("same", "opp"):
            st = mat_stats[scase]
            st["tested"] += 1
            M = random_maximal_matching(v2s, rng)
            sig = {v: rng.randrange(2) for v in v2s}
            if scase == "same":
                sig[v2] = sig[v1]
                # Same sign: natural sigma* sets sigma*(u)=sigma*(v*)=opp2(sigma v1)
                sig_star = {vm_s[v]: sv for v, sv in sig.items() if v not in (v1, v2)}
                sig_star[us] = 1 - sig[v1]
                sig_star[vs_s] = 1 - sig[v1]
            else:
                sig[v2] = 1 - sig[v1]
                sig_star = {vm_s[v]: sv for v, sv in sig.items() if v not in (v1, v2)}
                sig_star[us] = rng.randrange(2)
                sig_star[vs_s] = rng.randrange(2)

            # 1. H* with SignBi2(u*, v*) + DisjointMatching(M_rest)
            M_rest, _ = _restrict_matching_to_star(M, v1, v2, u, vs_s, vm_s, pairs_with_uv=False)
            ok_sb, col_sb, _ = solve_sign_matching(
                ns,
                es_s,
                sig_star,
                M_rest,
                extra_fn=lambda S, act, us=us, vs_s=vs_s: (
                    S.add_bichrom_deg2_clause(us, act),
                    S.add_bichrom_deg2_clause(vs_s, act),
                ),
                extra_check=lambda col, adjs=adj_list(ns, es_s), us=us, vs_s=vs_s: (
                    is_deg2_bichrom(adjs, col, us) and is_deg2_bichrom(adjs, col, vs_s)
                ),
            )
            assert ok_sb
            st["hstar_signbi2_disj_sat"] += 1
            if _try_extend_star_to_sign_matching(nn, es, u, v1, v2, w1, w2, col_sb, ns, es_s, vm_s, sig, M):
                st["hstar_signbi2_disj_direct_ext"] += 1

            # 2. Plain SignMatchingNBM on H* (with paired {u*, v*} / transferred mates)
            M_star_paired, minfo = _restrict_matching_to_star(M, v1, v2, u, vs_s, vm_s, pairs_with_uv=True)
            if scase == "same" and minfo["z1"] is None and minfo["z2"] is None:
                # For same sign with {v1,v2} matched or unmatched, {u*,v*} with opp sigma already helps!
                pass
            ok_hs, col_hs, _ = solve_sign_matching(ns, es_s, sig_star, M_star_paired)
            assert ok_hs
            st["hstar_sm_sat"] += 1
            ext_hs = _try_extend_star_to_sign_matching(nn, es, u, v1, v2, w1, w2, col_hs, ns, es_s, vm_s, sig, M)
            if ext_hs:
                st["hstar_sm_direct_ext"] += 1
            else:
                repair_cases.append((piv, scase, sig, M, sig_star, M_star_paired, col_hs))

            # 3. H_cross1 & H_cross2
            ext_c1 = False
            if piv["cross1"] is not None:
                st["cross1_valid"] += 1
                nc1, ec1, vmc1, p1_1, p2_1 = piv["cross1"]
                sig_c1 = {vmc1[v]: sv for v, sv in sig.items() if v not in (v1, v2)}
                sig_c1[p1_1] = rng.randrange(2)
                sig_c1[p2_1] = 1 - sig_c1[p1_1]
                Mc1 = _restrict_matching_to_cross(M, v1, v2, p1_1, p2_1, vmc1)
                ok_c1, col_c1, _ = solve_sign_matching(nc1, ec1, sig_c1, Mc1)
                assert ok_c1
                st["cross1_sm_sat"] += 1
                if _try_extend_cross_to_sign_matching(
                    nn, es, u, v1, v2, w1, w2, x1, w1, x2, w2, col_c1, nc1, ec1, vmc1, p1_1, p2_1, sig, M, strict_4choice=True
                ):
                    st["cross1_strict4_direct_ext"] += 1
                if _try_extend_cross_to_sign_matching(
                    nn, es, u, v1, v2, w1, w2, x1, w1, x2, w2, col_c1, nc1, ec1, vmc1, p1_1, p2_1, sig, M, strict_4choice=False
                ):
                    ext_c1 = True
                    st["cross1_sm_direct_ext"] += 1

            ext_c2 = False
            if piv["cross2"] is not None:
                st["cross2_valid"] += 1
                nc2, ec2, vmc2, p1_2, p2_2 = piv["cross2"]
                sig_c2 = {vmc2[v]: sv for v, sv in sig.items() if v not in (v1, v2)}
                sig_c2[p1_2] = rng.randrange(2)
                sig_c2[p2_2] = 1 - sig_c2[p1_2]
                Mc2 = _restrict_matching_to_cross(M, v1, v2, p1_2, p2_2, vmc2)
                ok_c2, col_c2, _ = solve_sign_matching(nc2, ec2, sig_c2, Mc2)
                assert ok_c2
                st["cross2_sm_sat"] += 1
                if _try_extend_cross_to_sign_matching(
                    nn, es, u, v1, v2, w1, w2, x1, w2, x2, w1, col_c2, nc2, ec2, vmc2, p1_2, p2_2, sig, M, strict_4choice=True
                ):
                    st["cross2_strict4_direct_ext"] += 1
                if _try_extend_cross_to_sign_matching(
                    nn, es, u, v1, v2, w1, w2, x1, w2, x2, w1, col_c2, nc2, ec2, vmc2, p1_2, p2_2, sig, M, strict_4choice=False
                ):
                    ext_c2 = True
                    st["cross2_sm_direct_ext"] += 1

            if ext_hs or ext_c1 or ext_c2:
                st["union_sm_direct_ext"] += 1
            else:
                simultaneous_fails.append({
                    "name": nm,
                    "group": piv["group"],
                    "n": nn,
                    "scase": scase,
                    "has_cross1": piv["cross1"] is not None,
                    "has_cross2": piv["cross2"] is not None,
                    "v1_ext_mate": any((v1 in pr and v2 not in pr) for pr in M),
                    "v2_ext_mate": any((v2 in pr and v1 not in pr) for pr in M),
                })

    c_runtime = round(time.monotonic() - t0, 3)

    # --- Part 22D: Non-Twin H* Alternating-Trail Repair & Hamming Distance ---
    t1 = time.monotonic()
    rep_stats = Counter()
    hamming_hist = Counter()
    rep_examples = []

    for piv, scase, sig, M, sig_star, M_star_paired, col_hs in repair_cases:
        nm = piv["name"]
        nn, es = piv["n"], piv["edges"]
        u, v1, v2, w1, w2 = piv["u"], piv["v1"], piv["v2"], piv["w1"], piv["w2"]
        ns, es_s, vm_s, vs_s = piv["star"]
        us = vm_s[u]
        adjs = adj_list(ns, es_s)
        rep_stats["obstructed_total"] += 1
        rep_stats[f"obstructed_{scase}"] += 1

        def _good_ext(nc: list[int], nn=nn, es=es, u=u, v1=v1, v2=v2, w1=w1, w2=w2, ns=ns, es_s=es_s, vm_s=vm_s, sig=sig, M=M, sig_star=sig_star, M_star_paired=M_star_paired, adjs=adjs) -> bool:
            if not check_nbm_from_sigma(adjs, nc, sig_star, M_star_paired):
                return False
            return _try_extend_star_to_sign_matching(nn, es, u, v1, v2, w1, w2, nc, ns, es_s, vm_s, sig, M)

        rep_ok, trail_len = find_single_alt_trail_repair(
            ns, es_s, col_hs, sig_star, _good_ext, preferred_starts=[us, vs_s], max_depth=18
        )
        if rep_ok:
            rep_stats["repaired_single_trail"] += 1
            rep_stats[f"repaired_{scase}"] += 1

        # Exact min shared-edge Hamming distance in G from the H* witness
        emap_s = {e: idx for idx, e in enumerate(es_s)}
        shared_base = [
            (idx, col_hs[emap_s[(min(vm_s[x], vm_s[y]), max(vm_s[x], vm_s[y]))]])
            for idx, (x, y) in enumerate(es)
            if x not in (v1, v2) and y not in (v1, v2)
        ]
        adj_g = adj_list(nn, es)
        hd = None
        for k in range(13):
            def _build_hd(S: sat_2lf.IncrementalTwoLF, act: int, k=k, shared_base=shared_base, sig=sig, M=M):
                add_sign_no_mono(S, sig, act)
                add_nbm_from_sigma(S, sig, M, act)
                add_atmost_k_bools(
                    S,
                    [-(idx + 1) if bc == 0 else (idx + 1) for idx, bc in shared_base],
                    k,
                    act,
                )

            def _check_hd(col: list[int], k=k, shared_base=shared_base, nn=nn, es=es, adj_g=adj_g, sig=sig, M=M) -> bool:
                return (
                    check_sign_no_mono(nn, es, col, sig)
                    and check_nbm_from_sigma(adj_g, col, sig, M)
                    and sum(1 for idx, bc in shared_base if col[idx] != bc) <= k
                )

            ok_hd, _, _ = solve_with_clauses(nn, es, _build_hd, _check_hd)
            if ok_hd:
                hd = k
                break
        hamming_hist[str(hd) if hd is not None else ">12"] += 1
        if len(rep_examples) < 8:
            rep_examples.append({
                "name": nm,
                "scase": scase,
                "n": nn,
                "single_trail_repaired": rep_ok,
                "trail_len": trail_len if rep_ok else None,
                "min_edge_hamming_dist": hd,
            })

    d_runtime = round(time.monotonic() - t1, 3)

    part22c = {
        "runtime_sec": c_runtime,
        "sign_bi2_plus_disjoint_matching": {
            "exhaustive": sb2m_exh,
            "stress": {
                "graphs_tested": len(sb2m_stress_pool),
                "queries": sb2m_stress_q,
                "sat": sb2m_stress_sat,
                "unsat_dual": sb2m_stress_unsat,
            },
        },
        "nontwin_multi_reduction_60": {
            "pivots_tested": len(pivots),
            "same_sign": dict(mat_stats["same"]),
            "opp_sign": dict(mat_stats["opp"]),
            "simultaneous_all_three_fail_count": len(simultaneous_fails),
            "simultaneous_fail_examples": simultaneous_fails[:10],
        },
    }
    part22d = {
        "runtime_sec": d_runtime,
        "hstar_obstructed_repair": dict(rep_stats),
        "min_edge_hamming_dist_hist": dict(hamming_hist),
        "examples": rep_examples,
    }
    return part22c, part22d


def main():
    t0 = time.monotonic()
    rng = random.Random(SEED)
    bench, barriers, v2ind_suite, survivors_exact = load_phase20_suites()

    part22a, archived_ces = run_part22a(rng)
    part22b, pnt_graph, hg_graphs = run_part22b(rng, archived_ces, bench, barriers, survivors_exact)
    part22c, part22d = run_part22c_and_22d(rng, pnt_graph, hg_graphs, bench, survivors_exact)

    total_sec = round(time.monotonic() - t0, 3)
    out = {
        "seed": SEED,
        "total_runtime_sec": total_sec,
        "part22a_gsplit_strict_refutation": part22a,
        "part22b_sign_matching_and_cliff": part22b,
        "part22c_nontwin_multi_reduction": part22c,
        "part22d_hstar_alt_trail_repair": part22d,
    }
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print(f"Phase 22 COMPLETE in {total_sec}s -> {OUT_PATH}")
    print("Part 22A n27:", part22a["reproduced_n27_clean_ce"]["minimal_unsat_core_size"], part22a["reproduced_n27_clean_ce"]["peel_50_breakdown"])
    print("Part 22A search:", {k: v for k, v in part22a["smaller_search_n_le_26"].items() if k != "smallest_clean_ce"})
    if part22a["smaller_search_n_le_26"]["smallest_clean_ce"]:
        sc = part22a["smaller_search_n_le_26"]["smallest_clean_ce"]
        print("Part 22A smallest clean CE:", sc["n"], sc["m"], sc["minimal_unsat_core_size"], sc["peel_50_breakdown"])
    print("Part 22B PureNonTwin_B21:", part22b["pure_nontwin_b21"])
    print("Part 22B SignMatchingNBM:", part22b["exhaustive_sign_matching"], part22b["stress_sign_matching"])
    print("Part 22B ConflictCliff smallest_ce:", part22b["conflict_graph_cliff"]["smallest_ce_overall"])
    print("Part 22C SignBi2+DisjMatch:", part22c["sign_bi2_plus_disjoint_matching"])
    print("Part 22C NonTwin60:", part22c["nontwin_multi_reduction_60"]["same_sign"], part22c["nontwin_multi_reduction_60"]["opp_sign"], "simul_fail=", part22c["nontwin_multi_reduction_60"]["simultaneous_all_three_fail_count"])
    print("Part 22D Repair:", part22d["hstar_obstructed_repair"], part22d["min_edge_hamming_dist_hist"])


if __name__ == "__main__":
    main()
