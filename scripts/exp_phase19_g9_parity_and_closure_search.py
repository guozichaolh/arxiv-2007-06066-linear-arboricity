#!/usr/bin/env python3
"""
Phase 19 Empirical Verification, G_9 Parity Boundary & Unified Invariant Search
for arXiv:2007.06066:

  Part 19A: G_9 parity refutations & AtMostKMonoV2 / BichromAtK boundary.
            Exhaustive 64/64 SignNoMono on G_9, exact min #mono V_2 on G_9, G_15_C5,
            G_16_two_G9, G_30_three_arm, G_40_four_arm, and 2xG_9 (dual-certified UNSAT
            for <=1, <=2, <=3 on connected / multi-block graphs), G_9 BichromAtFour
            UNSAT, plus BichromAtThree / BichromAtTwo stress-tests.
  Part 19B: GapS1DiagProp & GapS2NotBothMonoProp deterministic stress-test (0 UNSAT,
            dual-solver verified), alternating-trail repair & exact minimum edge
            Hamming distance from arbitrary SignNoMono witnesses, plus systematic
            search for stronger unified pair invariants.
  Part 19C: Structural anatomy of IsMinEvenDeg24CE survivors (girth, pivots, non-twin w1/w2
            degrees, and G\\{v1,v2} escape properties).
  Part 19D: Color-typed FreeEnds.fork finite-state closure check (W = 0..4) tracking
            (mono_0, bi, mono_1) boundary feasibility profiles.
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
from exp_phase6_l_cascade import gen_twinc4_heavy_2deg  # noqa: E402
from exp_phase14_general_swap_and_closure import gen_high_girth_2deg  # noqa: E402
from exp_phase15_eulerian_orient_and_closure import (  # noqa: E402
    gen_native_even24_graph,
    lift_to_evenDeg24,
)
from exp_phase17_sign_i2_and_mince_closure import (  # noqa: E402
    add_not_both_mono,
    add_sign_no_mono,
    build_part17_even24_suites,
    build_stacked_twinc4_chain,
    check_min_evendeg24_obstructions,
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
    add_deg2_not_mono_color,
    add_deg2_type_clause,
    assert_even24_connected,
    build_phase18_connected_benchmark,
    deg2_type_label,
    is_connected_graph,
    is_deg2_bichrom,
    solve_with_clauses,
)

SEED = 202619066
ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PHASE17_JSON = os.path.join(ROOT_DIR, "data", "exp_phase17_sign_i2_and_mince_closure.json")
OUT_PATH = os.path.join(ROOT_DIR, "data", "exp_phase19_g9_parity_and_closure_search.json")


# ---------------------------------------------------------------------------
# Generic SAT & Cardinality Helpers
# ---------------------------------------------------------------------------


def add_atmost_k_bools(S: IncrementalTwoLF, lits: list[int], k: int, act: int):
    """Exact Sinz sequential-counter encoding for sum(lits) <= k gated by `act`."""
    m = len(lits)
    if k < 0:
        S.solver.add_clause([-act])
        return
    if m <= k:
        return
    if k == 0:
        for lit in lits:
            S.solver.add_clause([-act, -lit])
        return
    s = [[S._new_var() for _ in range(k)] for _ in range(m)]
    S.solver.add_clause([-lits[0], s[0][0]])
    for j in range(1, k):
        S.solver.add_clause([-s[0][j]])
    for i in range(1, m):
        S.solver.add_clause([-lits[i], s[i][0]])
        S.solver.add_clause([-s[i - 1][0], s[i][0]])
        for j in range(1, k):
            S.solver.add_clause([-lits[i], -s[i - 1][j - 1], s[i][j]])
            S.solver.add_clause([-s[i - 1][j], s[i][j]])
        S.solver.add_clause([-act, -lits[i], -s[i - 1][k - 1]])


def add_atmost_k_mono_v2(S: IncrementalTwoLF, v2s: list[int], k: int, act: int):
    mvars = []
    for v in v2s:
        rv, bv = S.deg2_mono_vars(v)
        mv = S._new_var()
        S.solver.add_clause([-rv, mv])
        S.solver.add_clause([-bv, mv])
        S.solver.add_clause([-mv, rv, bv])
        mvars.append(mv)
    add_atmost_k_bools(S, mvars, k, act)


def min_edge_hamming_distance(
    n: int,
    edges: list[tuple[int, int]],
    base_col: list[int],
    build_prop_fn,
    check_prop_fn,
    max_k: int = 12,
) -> int | None:
    """Compute exact minimum edge Hamming distance from `base_col` to a valid witness up to `max_k`."""
    m = len(edges)
    diff_base = sum(1 for e in range(m) if base_col[e] not in (0, 1))
    assert diff_base == 0

    for k in range(max_k + 1):

        def _build(S: IncrementalTwoLF, act: int, k=k):
            build_prop_fn(S, act)
            diff_lits = []
            for e_idx in range(m):
                ev = e_idx + 1
                # Color 0 corresponds to +ev, color 1 corresponds to -ev
                # So edge flips iff (-ev) if base_col==0 else (+ev)
                diff_lits.append(-ev if base_col[e_idx] == 0 else ev)
            add_atmost_k_bools(S, diff_lits, k, act)

        def _check(col: list[int], k=k) -> bool:
            dist = sum(1 for a, b in zip(base_col, col) if a != b)
            return dist <= k and check_prop_fn(col)

        ok, _, _ = solve_with_clauses(n, edges, _build, _check)
        if ok:
            return k
    return None


# ---------------------------------------------------------------------------
# Parity Graph Constructors
# ---------------------------------------------------------------------------


def build_g9() -> tuple[str, int, list[tuple[int, int]]]:
    """G_9: central K_3 of deg-4 hubs {0,1,2} plus three K_3 pendants (3,4),(5,6),(7,8)."""
    es = normalize_edges([
        (0, 1), (1, 2), (0, 2),
        (0, 3), (0, 4), (3, 4),
        (1, 5), (1, 6), (5, 6),
        (2, 7), (2, 8), (7, 8),
    ])
    assert_even24_connected(9, es, "G_9")
    return "G_9", 9, es


def build_g15_c5() -> tuple[str, int, list[tuple[int, int]]]:
    """G_15_C5: 5-cycle of deg-4 hubs {0..4} plus five K_3 pendants."""
    es = [(i, (i + 1) % 5) for i in range(5)]
    for i in range(5):
        a, b = 5 + 2 * i, 6 + 2 * i
        es.extend([(i, a), (i, b), (a, b)])
    es = normalize_edges(es)
    assert_even24_connected(15, es, "G_15_C5")
    return "G_15_C5", 15, es


def build_g16_two_g9() -> tuple[str, int, list[tuple[int, int]]]:
    """Connected 16-vertex 2-degenerate {2,4}-regular graph bridging two 2-pendant G_9 blocks via Twin-C4."""
    es = [
        (0, 1), (1, 2), (0, 2), (0, 3), (0, 4), (3, 4), (1, 5), (1, 6), (5, 6),
        (2, 7), (2, 8), (11, 7), (11, 8),
        (9, 10), (10, 11), (9, 11), (9, 12), (9, 13), (12, 13), (10, 14), (10, 15), (14, 15),
    ]
    es = normalize_edges(es)
    assert_even24_connected(16, es, "G_16_two_G9")
    return "G_16_two_G9", 16, es


def build_k_arm_star(k_arms: int, name: str) -> tuple[str, int, list[tuple[int, int]]]:
    """
    Connected 2-degenerate {2,4}-regular graph with k_arms disjoint two-K_3-pendant blocks
    glued to a central C_{k_arms} hub cycle via Twin-C4 bridges.
    Forces min #mono V_2 >= k_arms cleanly on a connected graph.
    """
    es = [(i, (i + 1) % k_arms) for i in range(k_arms)]
    cur = k_arms
    for i in range(k_arms):
        b0, b1 = cur, cur + 1
        t0, t1, t2 = cur + 2, cur + 3, cur + 4
        p0a, p0b = cur + 5, cur + 6
        p1a, p1b = cur + 7, cur + 8
        es.extend([
            (i, b0), (i, b1), (t2, b0), (t2, b1),
            (t0, t1), (t1, t2), (t0, t2),
            (t0, p0a), (t0, p0b), (p0a, p0b),
            (t1, p1a), (t1, p1b), (p1a, p1b),
        ])
        cur += 9
    es = normalize_edges(es)
    assert_even24_connected(cur, es, name)
    return name, cur, es


# ---------------------------------------------------------------------------
# Part 19A: G_9 Parity Refutations & AtMostK / BichromAtK Boundary
# ---------------------------------------------------------------------------


def _test_exact_min_mono_v2(n: int, es: list[tuple[int, int]], max_k: int) -> dict:
    degs = graph_degrees(n, es)
    v2s = [v for v in range(n) if degs[v] == 2]
    adj = adj_list(n, es)
    per_k = {}
    exact_min = None
    for k in range(max_k + 1):
        ok, _, dual = solve_with_clauses(
            n,
            es,
            lambda S, act, v2s=v2s, k=k: add_atmost_k_mono_v2(S, v2s, k, act),
            lambda col, adj=adj, v2s=v2s, k=k: sum(
                0 if is_deg2_bichrom(adj, col, v) else 1 for v in v2s
            ) <= k,
        )
        per_k[f"le_{k}"] = {"sat": ok, "dual_checked": dual}
        if ok and exact_min is None:
            exact_min = k
    return {"n": n, "m": len(es), "v2_count": len(v2s), "min_mono_v2": exact_min, "bounds": per_k}


def run_part19a(rng: random.Random, bench) -> dict:
    t0 = time.monotonic()

    _, n9, e9 = build_g9()
    adj9 = adj_list(n9, e9)
    degs9 = graph_degrees(n9, e9)
    v2_g9 = [v for v in range(n9) if degs9[v] == 2]
    assert v2_g9 == [3, 4, 5, 6, 7, 8]

    # 1. Exhaustive 64/64 SignNoMono on G_9
    g9_sign_sat = 0
    for mask in range(1 << len(v2_g9)):
        sig = {v2_g9[i]: (mask >> i) & 1 for i in range(len(v2_g9))}
        ok, _, _ = solve_sign_no_mono(n9, e9, sig)
        assert ok, f"G_9 SignNoMono UNSAT on mask {mask}"
        g9_sign_sat += 1

    # 2. G_9 explicit BichromAtFour UNSAT on {5,6,7,8} (both plain & +SignNoMono)
    b4_subset = [5, 6, 7, 8]
    ok_b4_plain, _, dual_b4_plain = solve_with_clauses(
        n9,
        e9,
        lambda S, act: [S.add_bichrom_deg2_clause(v, act) for v in b4_subset],
        lambda col: all(is_deg2_bichrom(adj9, col, v) for v in b4_subset),
    )
    assert ok_b4_plain is False and dual_b4_plain is True

    sig_b4 = {3: 0, 4: 0, 5: 0, 6: 1, 7: 0, 8: 1}
    ok_b4_sign, _, dual_b4_sign = solve_sign_no_mono(
        n9,
        e9,
        sig_b4,
        extra_fn=lambda S, act: [S.add_bichrom_deg2_clause(v, act) for v in b4_subset],
    )
    assert ok_b4_sign is False and dual_b4_sign is True

    # 3. Exact min_mono_v2 across G_9, G_15_C5, G_16_two_G9, G_30_three_arm, G_40_four_arm, 2xG_9
    parity_family = [
        ("G_9", n9, e9, True),
        ("G_15_C5", *build_g15_c5()[1:], True),
        ("G_16_two_G9", *build_g16_two_g9()[1:], True),
        ("G_30_three_arm", *build_k_arm_star(3, "G_30_three_arm")[1:], True),
        ("G_40_four_arm", *build_k_arm_star(4, "G_40_four_arm")[1:], True),
    ]
    e_2g9 = normalize_edges(list(e9) + [(u + 9, v + 9) for u, v in e9])
    parity_family.append(("2xG_9_disconnected", 18, e_2g9, False))

    min_mono_summary = {}
    for nm, np_, ep_, is_conn in parity_family:
        res = _test_exact_min_mono_v2(np_, ep_, 5)
        res["connected"] = is_conn
        min_mono_summary[nm] = res

    # Verify refutation assertions directly
    assert min_mono_summary["G_9"]["min_mono_v2"] == 2
    assert min_mono_summary["G_30_three_arm"]["min_mono_v2"] >= 3
    assert min_mono_summary["G_40_four_arm"]["min_mono_v2"] >= 4
    assert min_mono_summary["2xG_9_disconnected"]["min_mono_v2"] == 4

    # 4. Stress-test BichromAtK for K in (1, 2, 3, 4) plain and +SignNoMono
    # Include the 4 connected parity graphs + benchmark pool
    test_graphs = [(nm, nm, np_, ep_) for nm, np_, ep_, is_c in parity_family if is_c] + [
        (grp, nm, np_, ep_) for grp, nm, np_, ep_ in bench
    ]

    bichrom_k_stats = {}
    for k in (1, 2, 3, 4):
        plain_q = plain_sat = plain_unsat = 0
        sign_q = sign_sat = sign_unsat = 0
        plain_first_ce = None
        sign_first_ce = None

        for grp, nm, np_, ep_ in test_graphs:
            degs = graph_degrees(np_, ep_)
            v2s = [v for v in range(np_) if degs[v] == 2]
            if len(v2s) < k:
                continue
            adj = adj_list(np_, ep_)
            if k == 1:
                subs = [(v,) for v in (v2s if len(v2s) <= 8 else rng.sample(v2s, 8))]
            else:
                all_c = list(itertools.combinations(v2s[:8], k))
                if nm == "G_9" and k == 4:
                    subs = [tuple(b4_subset)] + [c for c in all_c if c != tuple(b4_subset)][:4]
                else:
                    subs = all_c[: (4 if len(all_c) > 4 else len(all_c))]

            for sub in subs:
                plain_q += 1
                ok_p, _, _ = solve_with_clauses(
                    np_,
                    ep_,
                    lambda S, act, sub=sub: [S.add_bichrom_deg2_clause(v, act) for v in sub],
                    lambda col, adj=adj, sub=sub: all(is_deg2_bichrom(adj, col, v) for v in sub),
                )
                if ok_p:
                    plain_sat += 1
                else:
                    plain_unsat += 1
                    cand = {"name": nm, "group": grp, "n": np_, "m": len(ep_), "subset": list(sub)}
                    if plain_first_ce is None or (np_, len(ep_)) < (plain_first_ce["n"], plain_first_ce["m"]):
                        plain_first_ce = cand

                sig = {v: rng.randrange(2) for v in v2s}
                sign_q += 1
                ok_s, _, _ = solve_sign_no_mono(
                    np_,
                    ep_,
                    sig,
                    extra_fn=lambda S, act, sub=sub: [S.add_bichrom_deg2_clause(v, act) for v in sub],
                )
                if ok_s:
                    sign_sat += 1
                else:
                    sign_unsat += 1
                    cand = {"name": nm, "group": grp, "n": np_, "m": len(ep_), "subset": list(sub)}
                    if sign_first_ce is None or (np_, len(ep_)) < (sign_first_ce["n"], sign_first_ce["m"]):
                        sign_first_ce = cand

        bichrom_k_stats[f"BichromAt{k}"] = {
            "plain_queries": plain_q,
            "plain_sat": plain_sat,
            "plain_unsat_dual": plain_unsat,
            "plain_smallest_ce": plain_first_ce,
            "sign_plus_queries": sign_q,
            "sign_plus_sat": sign_sat,
            "sign_plus_unsat_dual": sign_unsat,
            "sign_plus_smallest_ce": sign_first_ce,
        }

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "g9_exhaustive_sign_no_mono": {"total": 64, "sat": g9_sign_sat},
        "g9_bichrom_at_four_witness": {
            "subset": b4_subset,
            "plain_sat": ok_b4_plain,
            "plain_dual_unsat": dual_b4_plain,
            "sign_plus_sat": ok_b4_sign,
            "sign_plus_dual_unsat": dual_b4_sign,
        },
        "exact_min_mono_v2": min_mono_summary,
        "bichrom_at_k_boundary": bichrom_k_stats,
    }


# ---------------------------------------------------------------------------
# Part 19B: GapS1 & GapS2 Stress-Test, Trail Repair & Unified Invariant Search
# ---------------------------------------------------------------------------


def _build_gaps1_clauses(S: IncrementalTwoLF, u: int, vstar: int, sigma_off: dict[int, int], act: int):
    add_sign_no_mono(S, sigma_off, act)
    s0, sb, s1 = S._new_var(), S._new_var(), S._new_var()
    S.solver.add_clause([-act, s0, sb, s1])
    add_deg2_type_clause(S, u, "mono_0", s0)
    add_deg2_type_clause(S, vstar, "mono_0", s0)
    add_deg2_type_clause(S, u, "bi", sb)
    add_deg2_type_clause(S, vstar, "bi", sb)
    add_deg2_type_clause(S, u, "mono_1", s1)
    add_deg2_type_clause(S, vstar, "mono_1", s1)


def _check_gaps1(n: int, edges: list[tuple[int, int]], adj, u: int, vstar: int, sigma_off: dict[int, int], col: list[int]) -> bool:
    if not check_sign_no_mono(n, edges, col, sigma_off):
        return False
    return deg2_type_label(adj, col, u) == deg2_type_label(adj, col, vstar)


def run_part19b(rng: random.Random, bench) -> dict:
    t0 = time.monotonic()
    _, n9, e9 = build_g9()
    _, n15, e15 = build_g15_c5()
    _, n16, e16 = build_g16_two_g9()
    _, n30, e30 = build_k_arm_star(3, "G_30_three_arm")

    suite = [
        ("parity_anchor", "G_9", n9, e9),
        ("parity_anchor", "G_15_C5", n15, e15),
        ("parity_anchor", "G_16_two_G9", n16, e16),
        ("parity_anchor", "G_30_three_arm", n30, e30),
    ] + list(bench)

    # 1. Stress-test GapS1DiagProp & GapS2NotBothMonoProp (>= 600 queries each)
    s1_q = s1_sat = 0
    s2_q = s2_sat = 0

    s1_repair_cases = 0
    s1_repair_1trail_ok = 0
    s1_hamming_hist = Counter()

    s2_repair_cases = 0
    s2_repair_1trail_ok = 0
    s2_hamming_hist = Counter()

    repair_budget_s1 = 80
    repair_budget_s2 = 80

    for idx_g, (grp, nm, n, es) in enumerate(suite):
        degs = graph_degrees(n, es)
        v2s = [v for v in range(n) if degs[v] == 2]
        if len(v2s) < 2:
            continue
        adj = adj_list(n, es)
        all_pairs = list(itertools.combinations(v2s, 2))
        rng.shuffle(all_pairs)
        chosen_pairs = all_pairs[:6]

        for p_idx, (u, w) in enumerate(chosen_pairs):
            # GapS1DiagProp query
            sigma_full = {v: rng.randrange(2) for v in v2s}
            sigma_off = {v: sv for v, sv in sigma_full.items() if v not in (u, w)}
            s1_q += 1
            ok1, _, _ = solve_with_clauses(
                n,
                es,
                lambda S, act, u=u, w=w, so=sigma_off: _build_gaps1_clauses(S, u, w, so, act),
                lambda col, n=n, es=es, adj=adj, u=u, w=w, so=sigma_off: _check_gaps1(
                    n, es, adj, u, w, so, col
                ),
            )
            assert ok1, f"GapS1DiagProp FAILED on {nm} pair=({u},{w})"
            s1_sat += 1

            # Measure repair from an arbitrary off-diagonal SignNoMono witness if realizable
            if s1_repair_cases < repair_budget_s1 and p_idx < 2:
                # Start from an arbitrary SignNoMono(sigma_full) witness that happens to be off-diagonal
                sig_bad1 = dict(sigma_full)
                ok_b, col_b, _ = solve_sign_no_mono(n, es, sig_bad1)
                if ok_b and deg2_type_label(adj, col_b, u) != deg2_type_label(adj, col_b, w):
                    s1_repair_cases += 1
                    rep_ok, _ = find_single_alt_trail_repair(
                        n,
                        es,
                        col_b,
                        sigma_off,
                        lambda nc, adj=adj, u=u, w=w: (
                            deg2_type_label(adj, nc, u) == deg2_type_label(adj, nc, w)
                        ),
                        preferred_starts=[u, w],
                        max_depth=14,
                    )
                    if rep_ok:
                        s1_repair_1trail_ok += 1
                    dist = min_edge_hamming_distance(
                        n,
                        es,
                        col_b,
                        lambda S, act, u=u, w=w, so=sigma_off: _build_gaps1_clauses(S, u, w, so, act),
                        lambda col, n=n, es=es, adj=adj, u=u, w=w, so=sigma_off: _check_gaps1(
                            n, es, adj, u, w, so, col
                        ),
                        max_k=10,
                    )
                    s1_hamming_hist[str(dist) if dist is not None else ">10"] += 1

            # GapS2NotBothMonoProp query
            ac = (idx_g + p_idx) & 1
            sig2 = {v: rng.randrange(2) for v in v2s}
            sig2[u] = 1 - ac
            sig2[w] = 1 - ac
            s2_q += 1
            ok2, _, _ = solve_sign_no_mono(
                n, es, sig2, extra_fn=lambda S, act, u=u, w=w, ac=ac: add_not_both_mono(S, u, w, ac, act)
            )
            assert ok2, f"GapS2NotBothMonoProp FAILED on {nm} pair=({u},{w}) a={ac}"
            s2_sat += 1

            if s2_repair_cases < repair_budget_s2 and p_idx < 2:
                # Find an obstructing SignNoMono(sig2) witness with (u mono_a and w mono_a) if possible
                ok_bad2, col_bad2, _ = solve_sign_no_mono(
                    n,
                    es,
                    sig2,
                    extra_fn=lambda S, act, u=u, w=w, ac=ac: (
                        add_deg2_type_clause(S, u, f"mono_{ac}", act),
                        add_deg2_type_clause(S, w, f"mono_{ac}", act),
                    ),
                )
                if ok_bad2:
                    s2_repair_cases += 1
                    rep2, _ = find_single_alt_trail_repair(
                        n,
                        es,
                        col_bad2,
                        sig2,
                        lambda nc, adj=adj, u=u, w=w, ac=ac: not (
                            is_deg2_mono_color(adj, nc, u, ac) and is_deg2_mono_color(adj, nc, w, ac)
                        ),
                        preferred_starts=[u, w],
                        max_depth=14,
                    )
                    if rep2:
                        s2_repair_1trail_ok += 1
                    dist2 = min_edge_hamming_distance(
                        n,
                        es,
                        col_bad2,
                        lambda S, act, sig2=sig2, u=u, w=w, ac=ac: (
                            add_sign_no_mono(S, sig2, act),
                            add_not_both_mono(S, u, w, ac, act),
                        ),
                        lambda col, n=n, es=es, adj=adj, sig2=sig2, u=u, w=w, ac=ac: (
                            check_sign_no_mono(n, es, col, sig2)
                            and not (is_deg2_mono_color(adj, col, u, ac) and is_deg2_mono_color(adj, col, w, ac))
                        ),
                        max_k=10,
                    )
                    s2_hamming_hist[str(dist2) if dist2 is not None else ">10"] += 1

    # 2. Systematic Unified Pair-Invariant Survival Search
    cand_graphs = [
        ("parity_anchor", "G_9", n9, e9),
        ("parity_anchor", "G_15_C5", n15, e15),
        ("parity_anchor", "G_16_two_G9", n16, e16),
        ("parity_anchor", "G_30_three_arm", n30, e30),
    ] + [g for g in bench if g[0] in ("cycles_and_pendants", "tight_v2", "phase17_mince_survivors")][:24] + [
        g for g in bench if g[0] in ("stacked_twinc4", "native_even24")
    ][:18]

    candidates = [
        "SignNoMono_plus_BichromAtTwo",
        "SignNoMono_plus_BichromOneOfPair_anySigma",
        "SignNoMono_plus_BichromOneOfPair_sameSigma",
        "SignNoMono_plus_ForbidBothSameMono",
        "SignNoMonoFull_plus_DiagPair",
        "SignNoMono_plus_ForbidOppositeMono_cross",
    ]
    cand_results = {
        cname: {"queries": 0, "sat": 0, "unsat_dual": 0, "smallest_ce": None}
        for cname in candidates
    }

    for grp, nm, n, es in cand_graphs:
        degs = graph_degrees(n, es)
        v2s = [v for v in range(n) if degs[v] == 2]
        if len(v2s) < 2:
            continue
        adj = adj_list(n, es)
        pairs = list(itertools.combinations(v2s, 2))
        rng.shuffle(pairs)
        for u, w in pairs[:5]:
            sig_arb = {v: rng.randrange(2) for v in v2s}
            sig_same = dict(sig_arb)
            c_same = sig_same[u]
            sig_same[w] = c_same

            # 1) SignNoMono(sig_arb) + u bi + w bi
            res = cand_results["SignNoMono_plus_BichromAtTwo"]
            res["queries"] += 1
            ok, _, _ = solve_sign_no_mono(
                n,
                es,
                sig_arb,
                extra_fn=lambda S, act, u=u, w=w: (
                    S.add_bichrom_deg2_clause(u, act),
                    S.add_bichrom_deg2_clause(w, act),
                ),
            )
            if ok:
                res["sat"] += 1
            else:
                res["unsat_dual"] += 1
                ce = {"name": nm, "group": grp, "n": n, "m": len(es), "u": u, "w": w, "sigma": sig_arb}
                if res["smallest_ce"] is None or (n, len(es)) < (res["smallest_ce"]["n"], res["smallest_ce"]["m"]):
                    res["smallest_ce"] = ce

            # 2) SignNoMono(sig_arb) + (u bi OR w bi)
            res = cand_results["SignNoMono_plus_BichromOneOfPair_anySigma"]
            res["queries"] += 1

            def _build_or_bi(S: IncrementalTwoLF, act: int, u=u, w=w, sig=sig_arb):
                add_sign_no_mono(S, sig, act)
                su, sw = S._new_var(), S._new_var()
                S.solver.add_clause([-act, su, sw])
                S.add_bichrom_deg2_clause(u, su)
                S.add_bichrom_deg2_clause(w, sw)

            ok, _, _ = solve_with_clauses(
                n,
                es,
                _build_or_bi,
                lambda col, n=n, es=es, adj=adj, u=u, w=w, sig=sig_arb: (
                    check_sign_no_mono(n, es, col, sig)
                    and (is_deg2_bichrom(adj, col, u) or is_deg2_bichrom(adj, col, w))
                ),
            )
            if ok:
                res["sat"] += 1
            else:
                res["unsat_dual"] += 1
                ce = {"name": nm, "group": grp, "n": n, "m": len(es), "u": u, "w": w}
                if res["smallest_ce"] is None or (n, len(es)) < (res["smallest_ce"]["n"], res["smallest_ce"]["m"]):
                    res["smallest_ce"] = ce

            # 3) SignNoMono(sig_same) + (u bi OR w bi) when sigma[u] == sigma[w]
            res = cand_results["SignNoMono_plus_BichromOneOfPair_sameSigma"]
            res["queries"] += 1

            def _build_or_bi_same(S: IncrementalTwoLF, act: int, u=u, w=w, sig=sig_same):
                add_sign_no_mono(S, sig, act)
                su, sw = S._new_var(), S._new_var()
                S.solver.add_clause([-act, su, sw])
                S.add_bichrom_deg2_clause(u, su)
                S.add_bichrom_deg2_clause(w, sw)

            ok, _, _ = solve_with_clauses(
                n,
                es,
                _build_or_bi_same,
                lambda col, n=n, es=es, adj=adj, u=u, w=w, sig=sig_same: (
                    check_sign_no_mono(n, es, col, sig)
                    and (is_deg2_bichrom(adj, col, u) or is_deg2_bichrom(adj, col, w))
                ),
            )
            if ok:
                res["sat"] += 1
            else:
                res["unsat_dual"] += 1
                ce = {"name": nm, "group": grp, "n": n, "m": len(es), "u": u, "w": w}
                if res["smallest_ce"] is None or (n, len(es)) < (res["smallest_ce"]["n"], res["smallest_ce"]["m"]):
                    res["smallest_ce"] = ce

            # 4) SignNoMono(sig_arb) + ForbidBothSameMono: not(u mono0 & w mono0) and not(u mono1 & w mono1)
            res = cand_results["SignNoMono_plus_ForbidBothSameMono"]
            res["queries"] += 1
            ok, _, _ = solve_sign_no_mono(
                n,
                es,
                sig_arb,
                extra_fn=lambda S, act, u=u, w=w: (
                    add_not_both_mono(S, u, w, 0, act),
                    add_not_both_mono(S, u, w, 1, act),
                ),
            )
            if ok:
                res["sat"] += 1
            else:
                res["unsat_dual"] += 1
                ce = {"name": nm, "group": grp, "n": n, "m": len(es), "u": u, "w": w}
                if res["smallest_ce"] is None or (n, len(es)) < (res["smallest_ce"]["n"], res["smallest_ce"]["m"]):
                    res["smallest_ce"] = ce

            # 5) Full SignNoMono(sig_arb) + DiagPair(u, w)
            res = cand_results["SignNoMonoFull_plus_DiagPair"]
            res["queries"] += 1

            def _build_full_diag(S: IncrementalTwoLF, act: int, u=u, w=w, sig=sig_arb):
                _build_gaps1_clauses(S, u, w, sig, act)

            ok, _, _ = solve_with_clauses(
                n,
                es,
                _build_full_diag,
                lambda col, n=n, es=es, adj=adj, u=u, w=w, sig=sig_arb: _check_gaps1(
                    n, es, adj, u, w, sig, col
                ),
            )
            if ok:
                res["sat"] += 1
            else:
                res["unsat_dual"] += 1
                ce = {"name": nm, "group": grp, "n": n, "m": len(es), "u": u, "w": w}
                if res["smallest_ce"] is None or (n, len(es)) < (res["smallest_ce"]["n"], res["smallest_ce"]["m"]):
                    res["smallest_ce"] = ce

            # 6) SignNoMono(sig with u=1,w=0) + not(u mono_0 & w mono_1) (opposite target pair)
            res = cand_results["SignNoMono_plus_ForbidOppositeMono_cross"]
            sig_opp = dict(sig_arb)
            sig_opp[u] = 1
            sig_opp[w] = 0
            res["queries"] += 1

            def _build_forbid_01(S: IncrementalTwoLF, act: int, u=u, w=w, sig=sig_opp):
                add_sign_no_mono(S, sig, act)
                ru, _ = S.deg2_mono_vars(u)
                _, bw = S.deg2_mono_vars(w)
                S.solver.add_clause([-act, -ru, -bw])

            ok, _, _ = solve_with_clauses(
                n,
                es,
                _build_forbid_01,
                lambda col, n=n, es=es, adj=adj, u=u, w=w, sig=sig_opp: (
                    check_sign_no_mono(n, es, col, sig)
                    and not (is_deg2_mono_color(adj, col, u, 0) and is_deg2_mono_color(adj, col, w, 1))
                ),
            )
            if ok:
                res["sat"] += 1
            else:
                res["unsat_dual"] += 1
                ce = {"name": nm, "group": grp, "n": n, "m": len(es), "u": u, "w": w}
                if res["smallest_ce"] is None or (n, len(es)) < (res["smallest_ce"]["n"], res["smallest_ce"]["m"]):
                    res["smallest_ce"] = ce

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "graphs_tested": len(suite),
        "gap_s1_diag_prop": {
            "queries": s1_q,
            "sat": s1_sat,
            "unsat_dual": s1_q - s1_sat,
            "off_diag_repair_cases": s1_repair_cases,
            "single_alt_trail_repaired": s1_repair_1trail_ok,
            "min_edge_hamming_dist_hist": dict(s1_hamming_hist),
        },
        "gap_s2_not_both_mono_prop": {
            "queries": s2_q,
            "sat": s2_sat,
            "unsat_dual": s2_q - s2_sat,
            "obstructed_cases": s2_repair_cases,
            "single_alt_trail_repaired": s2_repair_1trail_ok,
            "min_edge_hamming_dist_hist": dict(s2_hamming_hist),
        },
        "candidate_stronger_unified_invariants": cand_results,
    }


# ---------------------------------------------------------------------------
# Part 19C: Anatomy of IsMinEvenDeg24CE Survivors
# ---------------------------------------------------------------------------


def graph_girth(n: int, edges: list[tuple[int, int]]) -> int | None:
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    best = None
    for s in range(n):
        dist = [-1] * n
        parent = [-1] * n
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if best is not None and 2 * dist[u] + 1 >= best:
                continue
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    parent[v] = u
                    q.append(v)
                elif parent[u] != v:
                    cyc = dist[u] + dist[v] + 1
                    if best is None or cyc < best:
                        best = cyc
    return best


def run_part19c(rng: random.Random) -> dict:
    t0 = time.monotonic()
    candidates = []
    seen = set()

    def _add_cand(grp: str, nm: str, n: int, es: list[tuple[int, int]]):
        es = normalize_edges(es)
        if not is_connected_graph(n, es):
            return
        if not is_2_degenerate(n, es)[0]:
            return
        degs = graph_degrees(n, es)
        if set(degs) != {2, 4}:
            return
        key = (n, tuple(es))
        if key not in seen:
            seen.add(key)
            candidates.append((grp, nm, n, es))

    # 1. Saved JSON sample survivors from Phase 17
    if os.path.exists(PHASE17_JSON):
        with open(PHASE17_JSON, "r", encoding="utf-8") as f:
            p17 = json.load(f)
        for idx, rec in enumerate(p17.get("part17c", {}).get("part17c1_survivors_sample", [])):
            if rec.get("edges") is not None:
                _add_cand(rec["group"], f"p17_json_{idx}", rec["n"], [(u, v) for u, v in rec["edges"]])

    # 2. Suites from build_part17_even24_suites
    for grp, cases in build_part17_even24_suites(rng):
        for nm, n, es in cases:
            _add_cand(grp, nm, n, es)

    # 3. Phase 17c-style diverse pool (native + lifted high-girth + lifted twinc4-heavy + stacked)
    for idx in range(180):
        nn, es = gen_native_even24_graph(10 + (idx % 24), rng)
        _add_cand("native_even24", f"nat19_{idx}", nn, es)
    for idx in range(30):
        n5, e5 = gen_high_girth_2deg(16, 5, rng)
        ln, le = lift_to_evenDeg24(n5, e5)
        _add_cand("lifted_hg5", f"lhg5_{idx}", ln, le)
    for idx in range(30):
        nh, eh = gen_twinc4_heavy_2deg(12 + 2 * (idx % 4), rng)
        ln, le = lift_to_evenDeg24(nh, eh)
        _add_cand("lifted_twinc4_heavy", f"ltc4h_{idx}", ln, le)
    for idx in range(30):
        ns, es = build_stacked_twinc4_chain(3 + (idx % 4), rng)
        _add_cand("stacked_twinc4", f"stc4_{idx}", ns, es)

    survivors = []
    group_counts = Counter()
    girth_counts = Counter()
    all_v4_shrinks_by_2 = 0
    g12_still_mince_count = 0
    g12_creates_nontwin = 0
    g12_creates_k3_or_c4_pendant = 0

    for grp, nm, n, es in candidates:
        obs = check_min_evendeg24_obstructions(n, es)
        if not (
            obs["deg2_indep"]
            and obs["all_pivots_twinC4"]
            and obs["no_suppressible_v2"]
            and obs["no_twodeg_v2_merge"]
            and obs["no_twinC4_tri_or_common"]
        ):
            continue

        degs = graph_degrees(n, es)
        v2s = [v for v in range(n) if degs[v] == 2]
        v4s = [v for v in range(n) if degs[v] == 4]
        girth = graph_girth(n, es)
        tcs = find_twinc4_tuples_nonadj_p_w(n, es)
        nts = find_nontwin_pivots(n, es)
        assert len(nts) == 0 and len(tcs) >= 1

        # Analyze G \ {v1, v2} on the first TwinC4 pivot
        v1, v2, u_piv, w_piv = tcs[0]
        n12, e12, vmap12 = delete_verts_relabel(n, es, {v1, v2})
        degs12 = graph_degrees(n12, e12)
        v4s12 = [v for v in range(n12) if degs12[v] == 4]
        if len(v4s12) == len(v4s) - 2:
            all_v4_shrinks_by_2 += 1

        obs12 = check_min_evendeg24_obstructions(n12, e12)
        if (
            obs12["deg2_indep"]
            and obs12["all_pivots_twinC4"]
            and obs12["no_suppressible_v2"]
            and obs12["no_twodeg_v2_merge"]
            and obs12["no_twinC4_tri_or_common"]
        ):
            g12_still_mince_count += 1
        nts12 = find_nontwin_pivots(n12, e12)
        if nts12:
            g12_creates_nontwin += 1

        # Check if G\{v1,v2} has K3 or deg2-C4 pendant at u_piv' or w_piv'
        adj12 = [set() for _ in range(n12)]
        for x, y in e12:
            adj12[x].add(y)
            adj12[y].add(x)
        has_pend = False
        for c_old in (u_piv, w_piv):
            c = vmap12[c_old]
            v2_c = [y for y in adj12[c] if len(adj12[y]) == 2]
            if len(v2_c) == 2:
                y1, y2 = v2_c
                if y2 in adj12[y1]:
                    has_pend = True
                elif (adj12[y1] - {c}) == (adj12[y2] - {c}):
                    other = next(iter(adj12[y1] - {c}))
                    if len(adj12[other]) == 2:
                        has_pend = True
        if has_pend:
            g12_creates_k3_or_c4_pendant += 1

        group_counts[grp] += 1
        girth_counts[str(girth)] += 1
        survivors.append({
            "name": nm,
            "group": grp,
            "n": n,
            "m": len(es),
            "v2_count": len(v2s),
            "v4_count": len(v4s),
            "girth": girth,
            "twinc4_pivots": len(tcs),
            "nontwin_pivots": len(nts),
            "g12_v4_count": len(v4s12),
            "g12_nontwin_pivots": len(nts12),
            "g12_still_mince": bool(
                obs12["deg2_indep"]
                and obs12["all_pivots_twinC4"]
                and obs12["no_suppressible_v2"]
                and obs12["no_twodeg_v2_merge"]
                and obs12["no_twinC4_tri_or_common"]
            ),
        })

    # Inspect NonTwin w1, w2 degree distribution across the candidate pool
    nontwin_deg_pairs = Counter()
    for _, _, n, es in candidates:
        degs = graph_degrees(n, es)
        for u, v1, v2, w1, w2 in find_nontwin_pivots(n, es):
            dpair = tuple(sorted((degs[w1], degs[w2])))
            nontwin_deg_pairs[f"{dpair[0]},{dpair[1]}"] += 1

    survivors.sort(key=lambda r: (r["n"], r["m"], r["name"]))
    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "candidates_scanned": len(candidates),
        "survivors_found": len(survivors),
        "survivors_by_group": dict(group_counts),
        "survivors_girth_hist": dict(girth_counts),
        "all_survivors_v4_shrinks_by_2_in_g12": all_v4_shrinks_by_2 == len(survivors),
        "g12_still_isMinEvenDeg24CE": g12_still_mince_count,
        "g12_creates_nontwin_pivots": g12_creates_nontwin,
        "g12_creates_pendant": g12_creates_k3_or_c4_pendant,
        "nontwin_w1_w2_deg_hist_across_pool": dict(nontwin_deg_pairs),
        "min_n": survivors[0]["n"] if survivors else None,
        "max_n": survivors[-1]["n"] if survivors else None,
        "min_twinc4_pivots": min(r["twinc4_pivots"] for r in survivors) if survivors else None,
        "survivors_table": survivors[:35],
    }


# ---------------------------------------------------------------------------
# Part 19D: Color-Typed FreeEnds.fork Finite-State Closure (W = 0..4)
# ---------------------------------------------------------------------------


def _merge_typed_one_step(
    b: int,
    cvec: tuple[int, ...],
    m0: frozenset[tuple[int, int]],
    m1: frozenset[tuple[int, int]],
    S: tuple[int, ...],
    r: int,
    new_colors: tuple[int, ...],
) -> tuple[tuple[int, ...], frozenset[tuple[int, int]], frozenset[tuple[int, int]]] | None:
    """
    Color-typed 2-LF transition when adding vertex v connecting S (in 0..b-1)
    to r new boundary slots b..b+r-1 with edge colors `new_colors` on b..b+r-1.
    Checks acyclicity and max-degree <= 2 per color class.
    """
    full_col = list(cvec) + list(new_colors)
    s_set = set(S)
    keep = [x for x in range(b) if x not in s_set] + list(range(b, b + r))
    kmap = {old: idx for idx, old in enumerate(keep)}
    next_cvec = tuple(full_col[old] for old in keep)

    p_by_col = [[], []]
    for x in list(S) + list(range(b, b + r)):
        p_by_col[full_col[x]].append(x)
    if len(p_by_col[0]) > 2 or len(p_by_col[1]) > 2:
        return None

    out_m = []
    for col_idx, old_m in ((0, m0), (1, m1)):
        grp = p_by_col[col_idx]
        active = {x for x in range(b) if cvec[x] == col_idx} | {
            b + j for j in range(r) if new_colors[j] == col_idx
        }
        adj_c = {x: [] for x in active}
        for x, y in old_m:
            adj_c[x].append(y)
            adj_c[y].append(x)
        if len(grp) == 2:
            x, y = grp
            if y in adj_c[x]:
                return None
            adj_c[x].append(y)
            adj_c[y].append(x)

        visited = set()
        new_edges = []
        for u in active:
            if u in visited:
                continue
            comp = []
            edge_cnt2 = 0
            q = deque([u])
            visited.add(u)
            while q:
                cur = q.popleft()
                comp.append(cur)
                edge_cnt2 += len(adj_c[cur])
                for nxt in adj_c[cur]:
                    if nxt not in visited:
                        visited.add(nxt)
                        q.append(nxt)
            if edge_cnt2 // 2 >= len(comp):
                return None
            deg1_keep = [x for x in comp if x in kmap and len(adj_c[x]) == 1]
            if len(deg1_keep) == 2:
                a, c = kmap[deg1_keep[0]], kmap[deg1_keep[1]]
                new_edges.append((min(a, c), max(a, c)))
        out_m.append(frozenset(new_edges))

    return (next_cvec, out_m[0], out_m[1])


def _clean_typed_sig(
    items: set[tuple[tuple[int, ...], frozenset[tuple[int, int]], frozenset[tuple[int, int]]]]
) -> frozenset[tuple[tuple[int, ...], frozenset[tuple[int, int]], frozenset[tuple[int, int]]]]:
    if not items:
        return frozenset()
    by_cvec: dict[tuple[int, ...], set[tuple[frozenset[tuple[int, int]], frozenset[tuple[int, int]]]]] = {}
    for cv, m0, m1 in items:
        by_cvec.setdefault(cv, set()).add((m0, m1))

    result = set()
    for cv, pairs in by_cvec.items():
        # Run FreeEnds.fork independently in m0 (fixed m1) and in m1 (fixed m0)
        cur = set(pairs)
        changed = True
        while changed:
            changed = False
            # Fork on m0 with fixed m1
            by_base0 = {}
            for m0, m1 in list(cur):
                for e in m0:
                    r0 = m0 - {e}
                    lst = by_base0.setdefault((r0, m1), [])
                    u0, v0 = e
                    for e0 in lst:
                        if e0 != e and (u0 in e0 or v0 in e0):
                            if (r0, m1) not in cur:
                                cur.add((r0, m1))
                                changed = True
                    lst.append(e)
            # Fork on m1 with fixed m0
            by_base1 = {}
            for m0, m1 in list(cur):
                for e in m1:
                    r1 = m1 - {e}
                    lst = by_base1.setdefault((m0, r1), [])
                    u0, v0 = e
                    for e0 in lst:
                        if e0 != e and (u0 in e0 or v0 in e0):
                            if (m0, r1) not in cur:
                                cur.add((m0, r1))
                                changed = True
                    lst.append(e)

        # Keep componentwise inclusion-minimal (m0, m1) pairs per color vector
        ordered = sorted(cur, key=lambda pr: (len(pr[0]) + len(pr[1]), len(pr[0])))
        minimal = []
        for m0, m1 in ordered:
            if not any(p0.issubset(m0) and p1.issubset(m1) for p0, p1 in minimal):
                minimal.append((m0, m1))
        for m0, m1 in minimal:
            result.add((cv, m0, m1))
    return frozenset(result)


def _canon_typed_sig(
    b: int,
    sig: frozenset[tuple[tuple[int, ...], frozenset[tuple[int, int]], frozenset[tuple[int, int]]]],
) -> tuple:
    if not sig:
        return (b, "DEAD")
    if b == 0:
        return (0, (((), (), ()),))
    # Sort lexicographically across all permutations for b <= 4 (at most 24 permutations!)
    best = None
    for perm in itertools.permutations(range(b)):
        relabelled = []
        for cv, m0, m1 in sig:
            inv = [0] * b
            for old, new in enumerate(perm):
                inv[new] = old
            ncv = tuple(cv[inv[i]] for i in range(b))
            nm0 = tuple(sorted((min(perm[x], perm[y]), max(perm[x], perm[y])) for x, y in m0))
            nm1 = tuple(sorted((min(perm[x], perm[y]), max(perm[x], perm[y])) for x, y in m1))
            relabelled.append((ncv, nm0, nm1))
        cand = tuple(sorted(relabelled))
        if best is None or cand < best:
            best = cand
    return (b, best)


def run_part19d() -> dict:
    t0 = time.monotonic()
    max_w = 4
    init_sig = frozenset([((), frozenset(), frozenset())])
    init_key = _canon_typed_sig(0, init_sig)
    seen = {init_key: init_sig}
    q = deque([init_key])
    width_counts = Counter({0: 1})
    transitions_total = 0
    empty_steps = 0
    dead_states = 0
    color_swap_invariants = 0
    timed_out = False

    while q:
        if time.monotonic() - t0 > 8.0 or len(seen) >= 1500:
            timed_out = True
            break
        key = q.popleft()
        b, _ = key
        sig = seen[key]
        if not sig:
            dead_states += 1
            continue

        for r in (0, 1, 2):
            for k in range(min(b, 2, 4 - r) + 1):
                if k == 0 and r == 0:
                    continue
                new_b = b - k + r
                if new_b > max_w:
                    continue
                for S in itertools.combinations(range(b), k):
                    valid_any_color = False
                    union_next = set()
                    for new_cols in itertools.product((0, 1), repeat=r):
                        next_items = set()
                        for cv, m0, m1 in sig:
                            res = _merge_typed_one_step(b, cv, m0, m1, S, r, new_cols)
                            if res is not None:
                                next_items.add(res)
                        if next_items:
                            valid_any_color = True
                            union_next.update(next_items)
                    if not valid_any_color:
                        empty_steps += 1
                        continue
                    cleaned = _clean_typed_sig(union_next)
                    nkey = _canon_typed_sig(new_b, cleaned)
                    transitions_total += 1
                    if nkey not in seen:
                        seen[nkey] = cleaned
                        width_counts[new_b] += 1
                        q.append(nkey)

    # Also evaluate W=4 two-pair boundary (two deg-2 vertices {u, v*} with 2 half-edges each = 4 slots)
    # Check across all width-4 states in `seen`: does every reachable width-4 state contain
    # (a) at least one pair (type(u), type(v*)) on the Diagonal {(0,0),(bi,bi),(1,1)} for ANY pairing
    #     ({0,1}, {2,3}), ({0,2}, {1,3}), ({0,3}, {1,2}) of the 4 boundary half-edges?
    # (b) at least one state avoiding (mono_a, mono_a) for a in {0,1}?
    w4_states = [sig for (b, _), sig in seen.items() if b == 4]
    diag_pass = 0
    not_both_mono_pass = 0
    pair_slots = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]

    def _pair_label(c0: int, c1: int) -> str:
        if c0 == 0 and c1 == 0:
            return "mono_0"
        if c0 == 1 and c1 == 1:
            return "mono_1"
        return "bi"

    for sig in w4_states:
        all_partitions_diag = True
        all_partitions_nbm = True
        for (u0, u1), (v0, v1) in pair_slots:
            labels = {(_pair_label(cv[u0], cv[u1]), _pair_label(cv[v0], cv[v1])) for cv, _, _ in sig}
            if not (labels & {("mono_0", "mono_0"), ("bi", "bi"), ("mono_1", "mono_1")}):
                all_partitions_diag = False
            for a in ("mono_0", "mono_1"):
                if not any(pr != (a, a) for pr in labels):
                    all_partitions_nbm = False
        if all_partitions_diag:
            diag_pass += 1
        if all_partitions_nbm:
            not_both_mono_pass += 1

    # Sanity-check color-swap closure: swapping 0 <-> 1 preserves `seen`
    for key, sig in seen.items():
        if not sig:
            continue
        b = key[0]
        swapped = _clean_typed_sig({(tuple(1 - c for c in cv), m1, m0) for cv, m0, m1 in sig})
        if _canon_typed_sig(b, swapped) in seen:
            color_swap_invariants += 1

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "timed_out_or_capped": timed_out,
        "max_w": max_w,
        "total_states": len(seen),
        "width_counts": {str(w): width_counts.get(w, 0) for w in range(max_w + 1)},
        "transitions_total": transitions_total,
        "empty_steps_r012": empty_steps,
        "dead_states": dead_states,
        "color_swap_closed_states": color_swap_invariants,
        "width4_two_deg2_boundary_checks": {
            "w4_states": len(w4_states),
            "diagonal_hit_all_pairings": diag_pass,
            "not_both_mono_hit_all_pairings": not_both_mono_pass,
        },
    }


def main():
    t0 = time.monotonic()
    rng = random.Random(SEED)

    bench, _ = build_phase18_connected_benchmark(rng)
    p19a = run_part19a(rng, bench)
    p19b = run_part19b(rng, bench)
    p19c = run_part19c(rng)
    p19d = run_part19d()

    report = {
        "seed": SEED,
        "total_runtime_sec": round(time.monotonic() - t0, 3),
        "part19a_g9_parity_and_boundary": p19a,
        "part19b_gaps_repair_and_invariant_search": p19b,
        "part19c_mince_survivor_anatomy": p19c,
        "part19d_color_typed_fork_w0_to_4": p19d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    print(f"Phase 19 COMPLETE in {report['total_runtime_sec']}s -> {OUT_PATH}")
    print("Part 19A G_9 SignNoMono:", p19a["g9_exhaustive_sign_no_mono"], "B4 UNSAT dual:", p19a["g9_bichrom_at_four_witness"]["plain_dual_unsat"], p19a["g9_bichrom_at_four_witness"]["sign_plus_dual_unsat"])
    print("Part 19A min_mono_v2:", {k: v["min_mono_v2"] for k, v in p19a["exact_min_mono_v2"].items()})
    print("Part 19A BichromAtK:", {k: (v["plain_sat"], v["plain_queries"], v["sign_plus_sat"], v["sign_plus_queries"]) for k, v in p19a["bichrom_at_k_boundary"].items()})
    print("Part 19B GapS1:", p19b["gap_s1_diag_prop"])
    print("Part 19B GapS2:", p19b["gap_s2_not_both_mono_prop"])
    print("Part 19B Candidates:", {k: (v["sat"], v["queries"], v["unsat_dual"]) for k, v in p19b["candidate_stronger_unified_invariants"].items()})
    print("Part 19C Survivors:", p19c["survivors_found"], "min_n=", p19c["min_n"], "max_n=", p19c["max_n"], "g12_nontwin=", p19c["g12_creates_nontwin_pivots"])
    print("Part 19D Color-typed W<=4:", p19d["width_counts"], "dead=", p19d["dead_states"], "w4_checks=", p19d["width4_two_deg2_boundary_checks"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
