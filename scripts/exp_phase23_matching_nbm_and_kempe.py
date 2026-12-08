#!/usr/bin/env python3
"""
Phase 23 Empirical Investigation for arXiv:2007.06066:

  Part 23A: Conflict-Graph Cliff (`7xC_3` Delta=2 & `4xC_3` DisjointK4 dual-UNSAT)
            & `DisjointK3` (`AtMostOneMono` per <=3 block, NO sigma) Stress Suite.
  Part 23B: `MatchingNBM` (NO sigma) Non-Twin External-Mate Adversarial `H*` Failure
            Witness on `PureNonTwin_B21`, Multi-Reduction (`H*`, `H_cross1`, `H_cross2`),
            and Single Alternating-Trail Repair + Exact Shared-Edge Hamming Distance.
  Part 23C: `deg2_top_order` Pin-Forest + `wmax`-Rooted Alternating Swap Stress
            Across All Unique 2-Deg Delta<=4 Suites + Glued `tight_v2` Chains (<=96v).
  Part 23D: `25` Minimal-CE Survivors Classification (`13` Maximal vs `12` Non-Maximal)
            & Twin-`C_4` `G_{12}` Simple Alternating-Path Kempe Repair.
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

import sat_2lf  # noqa: E402  (must precede pysat imports)

from sat_2lf import (  # noqa: E402
    IncrementalTwoLF,
    adj_list,
    is_2_degenerate,
    normalize_edges,
    verify_2lf,
)
from exp_phase2_gates import graph_degrees  # noqa: E402
from exp_phase9_cycle_proof import build_pin_forest_smart  # noqa: E402
from exp_phase14_general_swap_and_closure import (  # noqa: E402
    count_cycles,
    deg2_top_order,
    find_wmax_rooted_alternating_swap,
)
from exp_phase16_alt_trail_and_even24_closure import (  # noqa: E402
    build_g82_2deg_witness,
    build_g82_tube,
    build_tube_k22,
)
from exp_phase17_sign_i2_and_mince_closure import (  # noqa: E402
    check_min_evendeg24_obstructions,
    delete_verts_relabel,
    find_nontwin_pivots,
    find_twinc4_tuples_nonadj_p_w,
    is_deg2_mono_color,
    make_star_pivot_graph,
)
from exp_phase18_virtual_links_and_sign_closure import (  # noqa: E402
    is_connected_graph,
    is_deg2_bichrom,
    solve_with_clauses,
)
from exp_phase19_g9_parity_and_closure_search import build_g9  # noqa: E402
from exp_phase20_closure_mechanisms import (  # noqa: E402
    build_v2ind_arm_star,
    build_v2ind_b15,
    build_v2ind_two_block24,
)
from exp_phase21_gsplit_and_closure import load_phase20_suites  # noqa: E402
from exp_phase22_nontwin_and_gsplit_refute import (  # noqa: E402
    build_pure_nontwin_b21,
    make_cross_pivot_graph,
    random_maximal_matching,
)

SEED = 202623066
ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_PATH = os.path.join(ROOT_DIR, "data", "exp_phase23_matching_nbm_and_kempe.json")


# ---------------------------------------------------------------------------
# MatchingNBM (sigma-free) & DisjointK3 Helpers
# ---------------------------------------------------------------------------


def build_tri_graph(k: int) -> tuple[int, list[tuple[int, int]]]:
    es = []
    for t in range(k):
        b = 3 * t
        es.extend([(b, b + 1), (b + 1, b + 2), (b, b + 2)])
    n = 3 * k
    es = normalize_edges(es)
    assert is_2_degenerate(n, es)[0] and set(graph_degrees(n, es)) == {2}
    return n, es


def add_matching_nbm_pairs(S: IncrementalTwoLF, pairs: list[tuple[int, int]], act: int):
    for x, y in pairs:
        rx, bx = S.deg2_mono_vars(x)
        ry, by = S.deg2_mono_vars(y)
        for lx in (rx, bx):
            for ly in (ry, by):
                S.solver.add_clause([-act, -lx, -ly])


def check_matching_nbm_pairs(adj, col: list[int], pairs: list[tuple[int, int]]) -> bool:
    for x, y in pairs:
        if (not is_deg2_bichrom(adj, col, x)) and (not is_deg2_bichrom(adj, col, y)):
            return False
    return True


def solve_matching_nbm(
    n: int, edges: list[tuple[int, int]], pairs: list[tuple[int, int]]
) -> tuple[bool, list[int] | None, bool]:
    adj = adj_list(n, edges)
    ok, col, dual = solve_with_clauses(
        n,
        edges,
        lambda S, act, pairs=pairs: add_matching_nbm_pairs(S, pairs, act),
        lambda col, adj=adj, pairs=pairs: check_matching_nbm_pairs(adj, col, pairs),
    )
    if not ok:
        assert dual, "Dual solver disagreement on MatchingNBM UNSAT!"
    return ok, col, dual


def disjoint_k3_blocks_from_order(v2s: list[int]) -> list[list[int]]:
    blocks = [v2s[i : i + 3] for i in range(0, len(v2s), 3)]
    if len(blocks) >= 2 and len(blocks[-1]) == 1:
        # Leave singletons trivial (or keep len 1; blocks of size >=2 carry pairs)
        pass
    return blocks


def pairs_from_blocks(blocks: list[list[int]]) -> list[tuple[int, int]]:
    pairs = []
    for blk in blocks:
        for i in range(len(blk)):
            for j in range(i + 1, len(blk)):
                pairs.append((blk[i], blk[j]))
    return pairs


def unordered_3_3_partitions(v2s: list[int]) -> list[tuple[list[int], list[int]]]:
    assert len(v2s) == 6
    first = v2s[0]
    rest = v2s[1:]
    out = []
    for c in itertools.combinations(rest, 2):
        b1 = [first, c[0], c[1]]
        b2 = [x for x in rest if x not in c]
        out.append((b1, b2))
    assert len(out) == 10
    return out


def disjoint_union_graphs(g1: tuple[int, list[tuple[int, int]]], g2: tuple[int, list[tuple[int, int]]]):
    n1, e1 = g1
    n2, e2 = g2
    return n1 + n2, normalize_edges(list(e1) + [(u + n1, v + n1) for u, v in e2])


# ---------------------------------------------------------------------------
# Part 23A: Conflict-Graph Cliff & DisjointK3 Stress
# ---------------------------------------------------------------------------


def run_part23a(rng: random.Random, bench, survivors_exact) -> dict:
    t0 = time.monotonic()

    # 1. Explicit 4xC_3 DisjointK4 UNSAT (Fin 12, matches Lean exists_twoReg_disjointK4_no_nbm_fin)
    n12, e12 = build_tri_graph(4)
    blocks_k4 = [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11]]
    ok_k4, _, dual_k4 = solve_matching_nbm(n12, e12, pairs_from_blocks(blocks_k4))
    assert ok_k4 is False and dual_k4 is True

    # 2. Explicit 7xC_3 Delta(F)=2 UNSAT (Fin 21, matches c7Nbrs in Lean exists_twoReg_delta2_conflict_no_nbm_fin)
    n21, e21 = build_tri_graph(7)
    pairs_c7 = [
        (0, 3), (0, 4), (1, 3), (1, 4),
        (2, 6), (2, 7), (5, 6), (5, 7),
        (9, 12), (9, 13), (10, 12), (10, 13),
        (11, 15), (11, 16), (14, 15), (14, 16),
        (8, 18), (8, 19), (17, 20),
    ]
    deg_f = Counter()
    for a, b in pairs_c7:
        deg_f[a] += 1
        deg_f[b] += 1
    assert max(deg_f.values()) == 2
    ok_d2, _, dual_d2 = solve_matching_nbm(n21, e21, pairs_c7)
    assert ok_d2 is False and dual_d2 is True

    # 3. DisjointK3 Exhaustive 3+3 partitions on 6-V2 anchors
    n6, e6 = build_tri_graph(2)
    _, n9, e9 = build_g9()
    _, nb15, eb15 = build_v2ind_b15()
    _, nb21, eb21 = build_pure_nontwin_b21()
    anchors_33 = [
        ("2xC_3", n6, e6),
        ("G_9", n9, e9),
        ("V2Ind_B15", nb15, eb15),
        ("PureNonTwin_B21", nb21, eb21),
    ]
    exh_stats = {}
    for nm, nn, es in anchors_33:
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        sat = unsat = 0
        for b1, b2 in unordered_3_3_partitions(v2s):
            ok, _, dual = solve_matching_nbm(nn, es, pairs_from_blocks([b1, b2]))
            if ok:
                sat += 1
            else:
                assert dual
                unsat += 1
                raise AssertionError(f"DisjointK3 exhaustive failed on {nm}: {b1}, {b2}")
        exh_stats[nm] = {"partitions": 10, "sat": sat, "unsat_dual": unsat}

    # 4. >= 500 random DisjointK3 stress queries across barriers, survivors, and bench
    _, n24, e24 = build_v2ind_two_block24()
    _, na3, ea3 = build_v2ind_arm_star(3, "V2Ind_ArmStar_3")
    _, na4, ea4 = build_v2ind_arm_star(4, "V2Ind_ArmStar_4")
    n18_2g9, e18_2g9 = disjoint_union_graphs((n9, e9), (n9, e9))
    stress_pool = [
        ("barrier", "4xC_3", n12, e12),
        ("barrier", "7xC_3", n21, e21),
        ("barrier", "2xG_9", n18_2g9, e18_2g9),
        ("barrier", "V2Ind_TwoBlock24", n24, e24),
        ("barrier", "V2Ind_ArmStar_3", na3, ea3),
        ("barrier", "V2Ind_ArmStar_4", na4, ea4),
    ]
    for _, nm, nn, es in survivors_exact:
        if len(es) < 2 * nn - 3:
            stress_pool.append(("nonmax_survivor", nm, nn, es))
    for grp, nm, nn, es in bench:
        if graph_degrees(nn, es).count(2) >= 3:
            stress_pool.append((grp, nm, nn, es))

    # Deduplicate by (n, edges)
    dedup_pool = []
    seen = set()
    for grp, nm, nn, es in stress_pool:
        key = (nn, tuple(es))
        if key not in seen:
            seen.add(key)
            dedup_pool.append((grp, nm, nn, es))

    stress_q = stress_sat = stress_unsat = 0
    rounds_per_graph = max(6, (540 + len(dedup_pool) - 1) // len(dedup_pool))
    for grp, nm, nn, es in dedup_pool:
        v2s = [v for v, d in enumerate(graph_degrees(nn, es)) if d == 2]
        for _ in range(rounds_per_graph):
            perm = list(v2s)
            rng.shuffle(perm)
            blocks = disjoint_k3_blocks_from_order(perm)
            pairs = pairs_from_blocks(blocks)
            stress_q += 1
            ok, _, dual = solve_matching_nbm(nn, es, pairs)
            if ok:
                stress_sat += 1
            else:
                assert dual
                stress_unsat += 1
                raise AssertionError(f"DisjointK3 stress UNSAT on {nm} blocks={blocks}")

    assert stress_q >= 500
    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "disjoint_k4_4xC3": {"n": n12, "m": len(e12), "sat": ok_k4, "dual_verified_unsat": dual_k4},
        "delta2_bipartite_7xC3": {
            "n": n21,
            "m": len(e21),
            "conflict_edges": len(pairs_c7),
            "conflict_max_deg": max(deg_f.values()),
            "sat": ok_d2,
            "dual_verified_unsat": dual_d2,
        },
        "disjoint_k3_exhaustive_6v2": exh_stats,
        "disjoint_k3_stress": {
            "unique_graphs": len(dedup_pool),
            "rounds_per_graph": rounds_per_graph,
            "queries": stress_q,
            "sat": stress_sat,
            "unsat_dual": stress_unsat,
        },
    }


# ---------------------------------------------------------------------------
# Part 23B: MatchingNBM (sigma-free) Non-Twin Gap, Multi-Reduction & Trail Repair
# ---------------------------------------------------------------------------


def _restrict_matching_nbm_to_star(
    pairs: list[tuple[int, int]],
    v1: int,
    v2: int,
    u: int,
    vstar: int,
    vmap_s: dict[int, int],
    mode: str,
) -> tuple[list[tuple[int, int]], dict]:
    r"""
    Restrict matching `pairs` on V2(G) to V2(H*):
      - mode="drop_ext": pair (u*, v*) plus all pairs in V2 \ {v1, v2}.
      - mode="pair_ext": pair (u*, v*), plus if v1->z1 & v2->z2 (both external) pair (z1*, z2*),
                         plus remaining non-pivot pairs.
      - mode="swap_to_uv": redirect v1->z1 to (u*, z1*) and v2->z2 to (v*, z2*).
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
    if mode == "swap_to_uv" and z1 is not None and z2 is not None and z1 != z2:
        out.append((us, vmap_s[z1]))
        out.append((vstar, vmap_s[z2]))
    else:
        out.append((us, vstar))
        if mode == "pair_ext" and z1 is not None and z2 is not None and z1 != z2:
            out.append((vmap_s[z1], vmap_s[z2]))
    return out, {"z1": z1, "z2": z2, "both_ext": (z1 is not None and z2 is not None and z1 != z2)}


def _try_extend_star_nbm(
    n: int,
    edges: list[tuple[int, int]],
    u: int,
    v1: int,
    v2: int,
    w1: int,
    w2: int,
    col_star: list[int],
    e_star: list[tuple[int, int]],
    vmap_s: dict[int, int],
    pairs: list[tuple[int, int]],
) -> tuple[bool, list[int] | None]:
    adj = adj_list(n, edges)
    emap = {e: idx for idx, e in enumerate(edges)}
    emap_s = {e: idx for idx, e in enumerate(e_star)}
    base = [0] * len(edges)
    for idx, (x, y) in enumerate(edges):
        if x not in (v1, v2) and y not in (v1, v2):
            nx, ny = vmap_s[x], vmap_s[y]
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
        if verify_2lf(n, edges, cand)[0] and check_matching_nbm_pairs(adj, cand, pairs):
            return True, cand
    return False, None


def _try_extend_cross_nbm(
    n: int,
    edges: list[tuple[int, int]],
    u: int,
    v1: int,
    v2: int,
    w1: int,
    w2: int,
    col_cross: list[int],
    e_c: list[tuple[int, int]],
    vmap_c: dict[int, int],
    pairs: list[tuple[int, int]],
) -> tuple[bool, list[int] | None]:
    adj = adj_list(n, edges)
    emap = {e: idx for idx, e in enumerate(edges)}
    emap_c = {e: idx for idx, e in enumerate(e_c)}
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

    for bits in range(64):
        cand = list(base)
        cand[e_x1] = (bits >> 0) & 1
        cand[e_x2] = (bits >> 1) & 1
        cand[e_u1] = (bits >> 2) & 1
        cand[e_w1] = (bits >> 3) & 1
        cand[e_u2] = (bits >> 4) & 1
        cand[e_w2] = (bits >> 5) & 1
        if verify_2lf(n, edges, cand)[0] and check_matching_nbm_pairs(adj, cand, pairs):
            return True, cand
    return False, None


def find_single_alt_trail_repair_nbm(
    n: int,
    edges: list[tuple[int, int]],
    col: list[int],
    pairs: list[tuple[int, int]],
    good_fn,
    preferred_starts: list[int] | None = None,
    max_depth: int = 18,
) -> tuple[bool, int]:
    adj = adj_list(n, edges)
    degs = [len(adj[v]) for v in range(n)]
    v2_set = {v for v in range(n) if degs[v] == 2}
    if preferred_starts:
        starts = [v for v in preferred_starts if v in v2_set]
        starts.extend(v for v in sorted(v2_set) if v not in starts)
    else:
        starts = sorted(v2_set)
    for s in starts[:4]:
        for d in range(1, max_depth + 1):
            used = [False] * len(edges)
            pe = []
            budget = [30000]

            def _dfs(u: int, last_c: int, rem: int):
                if budget[0] <= 0:
                    return None
                budget[0] -= 1
                if rem < d and u in v2_set:
                    nc = list(col)
                    for ei in pe:
                        nc[ei] = 1 - nc[ei]
                    if verify_2lf(n, edges, nc)[0] and check_matching_nbm_pairs(adj, nc, pairs) and good_fn(nc):
                        return len(pe)
                if rem == 0:
                    return None
                need = 1 - last_c
                for v, ei in adj[u]:
                    if used[ei] or col[ei] != need:
                        continue
                    used[ei] = True
                    pe.append(ei)
                    res = _dfs(v, need, rem - 1)
                    if res is not None:
                        return res
                    pe.pop()
                    used[ei] = False
                return None

            for v, ei in adj[s]:
                used[ei] = True
                pe.append(ei)
                res = _dfs(v, col[ei], d - 1)
                if res is not None:
                    return True, res
                pe.pop()
                used[ei] = False
    return False, 0


def find_bad_hstar_witness(
    nn: int,
    es: list[tuple[int, int]],
    u: int,
    v1: int,
    v2: int,
    w1: int,
    w2: int,
    ns: int,
    es_s: list[tuple[int, int]],
    vm_s: dict[int, int],
    vs_s: int,
    z1: int,
    z2: int,
    M: list[tuple[int, int]],
    mode: str,
    samples_per_pattern: int = 15,
) -> tuple[bool, list[int] | None, dict]:
    M_s, _ = _restrict_matching_nbm_to_star(M, v1, v2, u, vs_s, vm_s, mode=mode)
    adjs = adj_list(ns, es_s)
    m_e = len(es_s)
    checked = 0
    for f_z1 in (0, 1, None):
        for f_z2 in (0, 1, None):
            for f_vs in (0, 1, None):
                with IncrementalTwoLF(ns, es_s, solver_name="cadical195") as S:
                    act = S._new_var()
                    add_matching_nbm_pairs(S, M_s, act)
                    for vv, fc in ((vm_s[z1], f_z1), (vm_s[z2], f_z2), (vs_s, f_vs)):
                        if fc is not None:
                            rv, bv = S.deg2_mono_vars(vv)
                            S.solver.add_clause([-act, rv if fc == 0 else bv])
                    for _ in range(samples_per_pattern):
                        sat, col_s = S.solve([act])
                        if not sat:
                            break
                        checked += 1
                        assert verify_2lf(ns, es_s, col_s)[0] and check_matching_nbm_pairs(adjs, col_s, M_s)
                        ext_ok, _ = _try_extend_star_nbm(nn, es, u, v1, v2, w1, w2, col_s, es_s, vm_s, M)
                        if not ext_ok:
                            return True, col_s, {
                                "samples_checked": checked,
                                "pattern": {"z1_mono": f_z1, "z2_mono": f_z2, "vstar_mono": f_vs},
                                "restricted_matching": [list(p) for p in M_s],
                            }
                        S.solver.add_clause([-(i + 1) if col_s[i] == 0 else (i + 1) for i in range(m_e)])
    return False, None, {"samples_checked": checked, "pattern": None, "restricted_matching": [list(p) for p in M_s]}


def _inspect_adv_repair(
    n_b21: int,
    e_b21: list[tuple[int, int]],
    u0: int,
    v1_0: int,
    v2_0: int,
    w1_0: int,
    w2_0: int,
    ns0: int,
    es_s0: list[tuple[int, int]],
    vm_s0: dict[int, int],
    vs_s0: int,
    M_adv: list[tuple[int, int]],
    mode: str,
    col_bad: list[int] | None,
    meta: dict,
) -> dict:
    if col_bad is None:
        return {
            "exists_bad_H_star_coloring": False,
            "ext_any": True,
            **meta,
        }
    M_s, _ = _restrict_matching_nbm_to_star(M_adv, v1_0, v2_0, u0, vs_s0, vm_s0, mode=mode)
    rep_ok, tlen = find_single_alt_trail_repair_nbm(
        ns0,
        es_s0,
        col_bad,
        M_s,
        lambda nc: _try_extend_star_nbm(n_b21, e_b21, u0, v1_0, v2_0, w1_0, w2_0, nc, es_s0, vm_s0, M_adv)[0],
        preferred_starts=[vm_s0[u0], vs_s0],
        max_depth=18,
    )
    emap_s0 = {e: idx for idx, e in enumerate(es_s0)}
    shared = [
        (idx, col_bad[emap_s0[(min(vm_s0[x], vm_s0[y]), max(vm_s0[x], vm_s0[y]))]])
        for idx, (x, y) in enumerate(e_b21)
        if x not in (v1_0, v2_0) and y not in (v1_0, v2_0)
    ]
    hd = min_shared_edge_hamming(n_b21, e_b21, shared, M_adv, max_k=12)
    return {
        "exists_bad_H_star_coloring": True,
        "ext_any": False,
        **meta,
        "single_alt_trail_repaired": rep_ok,
        "single_alt_trail_len": tlen,
        "min_shared_edge_hamming": hd,
    }


def run_part23b(rng: random.Random, bench, barriers, v2ind_suite, survivors_exact) -> dict:
    t0 = time.monotonic()

    # 1. Adversarial H* failure witness on PureNonTwin_B21
    _, n_b21, e_b21 = build_pure_nontwin_b21()
    b21_degs = graph_degrees(n_b21, e_b21)
    b21_v2 = [v for v, d in enumerate(b21_degs) if d == 2]
    b21_pivs = find_nontwin_pivots(n_b21, e_b21)
    u0, v1_0, v2_0, w1_0, w2_0 = b21_pivs[0]
    rem_v2 = [v for v in b21_v2 if v not in (v1_0, v2_0)]
    z1_0, z2_0, z3_0, z4_0 = rem_v2[0], rem_v2[1], rem_v2[2], rem_v2[3]
    M_adv = [(v1_0, z1_0), (v2_0, z2_0), (z3_0, z4_0)]
    ns0, es_s0, vm_s0, vs_s0 = make_star_pivot_graph(n_b21, e_b21, v1_0, v2_0, w1_0, w2_0)
    assert is_2_degenerate(ns0, es_s0)[0] and set(graph_degrees(ns0, es_s0)) <= {2, 4}

    adv_modes = {}
    for mode in ("drop_ext", "pair_ext", "swap_to_uv"):
        bad_ok, col_bad, meta = find_bad_hstar_witness(
            n_b21, e_b21, u0, v1_0, v2_0, w1_0, w2_0, ns0, es_s0, vm_s0, vs_s0, z1_0, z2_0, M_adv, mode=mode
        )
        assert bad_ok, f"Expected adversarial H* witness in {mode} mode on PureNonTwin_B21"
        adv_modes[mode] = _inspect_adv_repair(
            n_b21, e_b21, u0, v1_0, v2_0, w1_0, w2_0, ns0, es_s0, vm_s0, vs_s0, M_adv, mode, col_bad, meta
        )

    adv_report = {
        "graph": "PureNonTwin_B21",
        "n": n_b21,
        "m": len(e_b21),
        "pivot": {"u": u0, "v1": v1_0, "v2": v2_0, "w1": w1_0, "w2": w2_0},
        "matching": [list(p) for p in M_adv],
        "drop_ext_mode": adv_modes["drop_ext"],
        "pair_ext_mode": adv_modes["pair_ext"],
        "swap_to_uv_mode": adv_modes["swap_to_uv"],
    }

    # 2. Gather >= 60 diverse Non-Twin pivots with external mates
    ng82, eg82, _, _ = build_g82_2deg_witness()
    sources = (
        [("pure_nontwin", "PureNonTwin_B21", n_b21, e_b21), ("witness", "g82_14v", ng82, eg82)]
        + [item for item in survivors_exact]
        + [("barrier", g[0], g[1], g[2]) for g in barriers]
        + [item for item in v2ind_suite]
        + [item for item in bench]
    )
    pivots = []
    seen = set()
    for grp, nm, nn, es in sources:
        degs = graph_degrees(nn, es)
        if degs.count(2) < 3:
            continue
        adj_s = [set() for _ in range(nn)]
        for a, b in es:
            adj_s[a].add(b)
            adj_s[b].add(a)
        for u, v1, v2, w1, w2 in find_nontwin_pivots(nn, es):
            if w1 in (v1, v2) or w2 in (v1, v2):
                continue
            xs = sorted(z for z in adj_s[u] if z not in (v1, v2))
            if len(xs) != 2:
                continue
            x1, x2 = xs
            ns, es_s, vm_s, vs_s = make_star_pivot_graph(nn, es, v1, v2, w1, w2)
            assert is_2_degenerate(ns, es_s)[0] and set(graph_degrees(ns, es_s)) <= {2, 4}
            c1 = None
            if x1 != w1 and x2 != w2:
                nc1, ec1, vmc1, p1_1, p2_1 = make_cross_pivot_graph(nn, es, u, v1, v2, x1, w1, x2, w2)
                assert is_2_degenerate(nc1, ec1)[0] and set(graph_degrees(nc1, ec1)) <= {2, 4}
                c1 = (nc1, ec1, vmc1, p1_1, p2_1)
            c2 = None
            if x1 != w2 and x2 != w1:
                nc2, ec2, vmc2, p1_2, p2_2 = make_cross_pivot_graph(nn, es, u, v1, v2, x1, w2, x2, w1)
                assert is_2_degenerate(nc2, ec2)[0] and set(graph_degrees(nc2, ec2)) <= {2, 4}
                c2 = (nc2, ec2, vmc2, p1_2, p2_2)
            key = (nn, tuple(es), u, v1, v2)
            if key not in seen:
                seen.add(key)
                pivots.append({
                    "group": grp, "name": nm, "n": nn, "edges": es,
                    "u": u, "v1": v1, "v2": v2, "w1": w1, "w2": w2, "x1": x1, "x2": x2,
                    "star": (ns, es_s, vm_s, vs_s), "cross1": c1, "cross2": c2,
                })
                if nm == "PureNonTwin_B21" and sum(1 for p in pivots if p["name"] == "PureNonTwin_B21") < 6:
                    continue
                if len(pivots) >= 65:
                    break
        if len(pivots) >= 65:
            break

    # Ensure >= 60 external-mate instances by repeating distinct matchings if needed
    ext_stats = Counter()
    hamming_hist = Counter()
    both_ext_count = 0
    one_ext_count = 0

    for piv in pivots:
        nn, es = piv["n"], piv["edges"]
        u, v1, v2, w1, w2 = piv["u"], piv["v1"], piv["v2"], piv["w1"], piv["w2"]
        ns, es_s, vm_s, vs_s = piv["star"]
        us = vm_s[u]
        adjs = adj_list(ns, es_s)
        v2s = [v for v, d in enumerate(graph_degrees(nn, es)) if d == 2]

        # Build matching guaranteeing external mate on v1 (or both v1, v2 when >= 4)
        other_v2 = [v for v in v2s if v not in (v1, v2)]
        rng.shuffle(other_v2)
        if len(other_v2) >= 2:
            M = [(v1, other_v2[0]), (v2, other_v2[1])] + random_maximal_matching(other_v2[2:], rng)
            both_ext_count += 1
        else:
            M = [(v1, other_v2[0])] + random_maximal_matching(other_v2[1:], rng)
            one_ext_count += 1

        ext_stats["instances_tested"] += 1

        # Also check G itself has a MatchingNBM solution
        ok_g, _, _ = solve_matching_nbm(nn, es, M)
        assert ok_g
        ext_stats["G_matching_nbm_sat"] += 1

        # 1. H* with pair_ext restriction
        M_s_pair, _ = _restrict_matching_nbm_to_star(M, v1, v2, u, vs_s, vm_s, mode="pair_ext")
        ok_hs, col_hs, _ = solve_matching_nbm(ns, es_s, M_s_pair)
        assert ok_hs
        ext_stats["H_star_sat"] += 1
        ext_hs, _ = _try_extend_star_nbm(nn, es, u, v1, v2, w1, w2, col_hs, es_s, vm_s, M)
        if ext_hs:
            ext_stats["H_star_direct_ext"] += 1

        # 2. H_cross1 and H_cross2
        ext_c1 = ext_c2 = False
        if piv["cross1"] is not None:
            ext_stats["cross1_valid"] += 1
            nc1, ec1, vmc1, p1_1, p2_1 = piv["cross1"]
            Mc1 = [(vmc1[a], vmc1[b]) for a, b in M if a not in (v1, v2) and b not in (v1, v2)] + [(p1_1, p2_1)]
            ok_c1, col_c1, _ = solve_matching_nbm(nc1, ec1, Mc1)
            assert ok_c1
            ext_stats["cross1_sat"] += 1
            ext_c1, _ = _try_extend_cross_nbm(nn, es, u, v1, v2, w1, w2, col_c1, ec1, vmc1, M)
            if ext_c1:
                ext_stats["cross1_direct_ext"] += 1

        if piv["cross2"] is not None:
            ext_stats["cross2_valid"] += 1
            nc2, ec2, vmc2, p1_2, p2_2 = piv["cross2"]
            Mc2 = [(vmc2[a], vmc2[b]) for a, b in M if a not in (v1, v2) and b not in (v1, v2)] + [(p1_2, p2_2)]
            ok_c2, col_c2, _ = solve_matching_nbm(nc2, ec2, Mc2)
            assert ok_c2
            ext_stats["cross2_sat"] += 1
            ext_c2, _ = _try_extend_cross_nbm(nn, es, u, v1, v2, w1, w2, col_c2, ec2, vmc2, M)
            if ext_c2:
                ext_stats["cross2_direct_ext"] += 1

        if ext_hs or ext_c1 or ext_c2:
            ext_stats["union_Hstar_cross1_cross2_direct_ext"] += 1

        # 3. On obstructed H* (also check adversarial B21 witness in drop_ext if needed)
        if not ext_hs:
            ext_stats["obstructed_Hstar_pair_ext"] += 1
            rep_ok, tlen = find_single_alt_trail_repair_nbm(
                ns,
                es_s,
                col_hs,
                M_s_pair,
                lambda nc, nn=nn, es=es, u=u, v1=v1, v2=v2, w1=w1, w2=w2, es_s=es_s, vm_s=vm_s, M=M: (
                    _try_extend_star_nbm(nn, es, u, v1, v2, w1, w2, nc, es_s, vm_s, M)[0]
                ),
                preferred_starts=[us, vs_s],
                max_depth=18,
            )
            if rep_ok:
                ext_stats["repaired_single_trail"] += 1
            else:
                ext_stats["repaired_single_trail_fail"] += 1

            # Exact minimum shared-edge Hamming distance from col_hs
            emap_s = {e: idx for idx, e in enumerate(es_s)}
            shared_base = [
                (idx, col_hs[emap_s[(min(vm_s[x], vm_s[y]), max(vm_s[x], vm_s[y]))]])
                for idx, (x, y) in enumerate(es)
                if x not in (v1, v2) and y not in (v1, v2)
            ]
            hd = min_shared_edge_hamming(nn, es, shared_base, M, max_k=12)
            hamming_hist[str(hd) if hd is not None else ">12"] += 1

    assert ext_stats["instances_tested"] >= 60
    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "adversarial_PureNonTwin_B21": adv_report,
        "external_mate_breakdown": {"both_v1_v2_ext": both_ext_count, "one_ext": one_ext_count},
        "nontwin_ext_stats": dict(ext_stats),
        "obstructed_min_shared_edge_hamming_hist": dict(sorted(hamming_hist.items())),
    }


def min_shared_edge_hamming(
    n: int, edges: list[tuple[int, int]], shared_base: list[tuple[int, int]], pairs: list[tuple[int, int]], max_k: int = 12
) -> int | None:
    adj = adj_list(n, edges)
    with IncrementalTwoLF(n, edges, solver_name="cadical195") as S:
        act = S._new_var()
        add_matching_nbm_pairs(S, pairs, act)
        diff_lits = []
        for idx, val in shared_base:
            v = S._new_var()
            # v <-> (edge idx != val)
            lit_diff = -(idx + 1) if val == 0 else (idx + 1)
            S.solver.add_clause([-lit_diff, v])
            S.solver.add_clause([lit_diff, -v])
            diff_lits.append(v)

        for k in range(max_k + 1):
            a_k = S._new_var()
            if k == 0:
                for dl in diff_lits:
                    S.solver.add_clause([-a_k, -dl])
            else:
                from exp_phase19_g9_parity_and_closure_search import add_atmost_k_bools
                add_atmost_k_bools(S, diff_lits, k, a_k)
            sat, col = S.solve([act, a_k])
            if sat:
                assert verify_2lf(n, edges, col)[0] and check_matching_nbm_pairs(adj, col, pairs)
                return k
    return None


# ---------------------------------------------------------------------------
# Part 23C: deg2_top_order Pin-Forest + wmax-Rooted Alternating Swap Stress
# ---------------------------------------------------------------------------


def build_glued_tight_v2_chain(num_blocks: int) -> tuple[str, int, list[tuple[int, int]]]:
    """
    Glue `num_blocks` copies of g82_14v via fresh degree-2 subdivided bridge vertices
    between adjacent blocks' degree-2 vertices (12 -> bridge -> 11), preserving
    connectivity, 2-degeneracy, and Delta <= 4.
    """
    n_b, es_b, _, _ = build_g82_2deg_witness()
    all_edges = []
    nxt = num_blocks * n_b
    for k in range(num_blocks):
        off = k * n_b
        for a, b in es_b:
            all_edges.append((a + off, b + off))
        if k > 0:
            all_edges.extend([((k - 1) * n_b + 12, nxt), (nxt, off + 11)])
            nxt += 1
    et = normalize_edges(all_edges)
    degs = graph_degrees(nxt, et)
    assert is_connected_graph(nxt, et)
    assert is_2_degenerate(nxt, et)[0]
    assert max(degs) <= 4
    return f"glued_g82_chain_{num_blocks}x", nxt, et


def _solve_wmax_loop(nn: int, es: list[tuple[int, int]], col: list[int], st, mono: set[int]) -> tuple[bool, list[int], int, int]:
    cur = list(col)
    steps = 0
    max_plen = 0
    while count_cycles(nn, es, cur)[0] > 0:
        ok_s, ncur, plen = find_wmax_rooted_alternating_swap(nn, es, cur, st, mono, max_len=28, max_checks=25000)
        if not ok_s:
            return False, cur, steps, max_plen
        cur = ncur
        steps += 1
        if plen > max_plen:
            max_plen = plen
    assert verify_2lf(nn, es, cur)[0]
    return True, cur, steps, max_plen


def run_part23c(bench, barriers, v2ind_suite, survivors_exact) -> dict:
    t0 = time.monotonic()
    _, nb21, eb21 = build_pure_nontwin_b21()

    pool = (
        [("pure_nontwin", "PureNonTwin_B21", nb21, eb21)]
        + [(g[0], g[1], g[2], g[3]) for g in bench]
        + [("barrier", g[0], g[1], g[2]) for g in barriers]
        + [(g[0], g[1], g[2], g[3]) for g in v2ind_suite]
        + [(g[0], g[1], g[2], g[3]) for g in survivors_exact]
    )
    for L in range(2, 10):
        nt, et, _, _ = build_g82_tube(L)
        pool.append(("g82_tube", f"g82_tube_L{L}", nt, et))
    for L in range(3, 10):
        nk, ek, _ = build_tube_k22(L)
        pool.append(("tube_k22", f"tube_k22_L{L}", nk, ek))
    for L in (15, 20, 30, 40):
        nt, et, _, _ = build_g82_tube(L)
        pool.append(("g82_tube_large", f"g82_tube_L{L}", nt, et))
    for k_chain in (2, 3, 4, 5, 6):
        nm_c, nc, ec = build_glued_tight_v2_chain(k_chain)
        pool.append(("glued_tight_v2", nm_c, nc, ec))

    dedup = []
    seen = set()
    for grp, nm, nn, es in pool:
        if not is_2_degenerate(nn, es)[0] or max(graph_degrees(nn, es)) > 4:
            continue
        key = (nn, tuple(es))
        if key not in seen:
            seen.add(key)
            dedup.append((grp, nm, nn, es))

    max_n = max(x[2] for x in dedup)
    assert max_n >= 96

    stats = Counter()
    steps_hist = Counter()
    max_swap_len = 0
    pin_first_failures = []
    alt_pin_recovered = 0
    unrecovered = []

    for grp, nm, nn, es in dedup:
        stats["total_graphs"] += 1
        order = deg2_top_order(nn, es)
        col, mono, st, c0 = build_pin_forest_smart(nn, es, order, mode="first")
        if c0 == 0:
            assert verify_2lf(nn, es, col)[0]
            stats["pin_forest_clean_c0_zero"] += 1
            stats["solved_total"] += 1
            continue

        stats["has_initial_cycles"] += 1
        ok_sw, _final_col, steps, mlen = _solve_wmax_loop(nn, es, col, st, mono)
        if ok_sw:
            stats["wmax_swap_ok"] += 1
            stats["solved_total"] += 1
            steps_hist[str(steps)] += 1
            if mlen > max_swap_len:
                max_swap_len = mlen
        else:
            stats["wmax_swap_first_pin_fail"] += 1
            pin_first_failures.append({"group": grp, "name": nm, "n": nn, "m": len(es), "init_c0": c0, "pin_count": len(mono)})
            rec = False
            for pmode_alt, pref3 in (("smart_eplus", False), ("first", True), ("smart_eplus", True)):
                ord2 = deg2_top_order(nn, es, prefer_deg3=pref3)
                col2, mono2, st2, c02 = build_pin_forest_smart(nn, es, ord2, mode=pmode_alt)
                if c02 == 0:
                    assert verify_2lf(nn, es, col2)[0]
                    rec = True
                    break
                ok2, _, _, mlen2 = _solve_wmax_loop(nn, es, col2, st2, mono2)
                if ok2:
                    if mlen2 > max_swap_len:
                        max_swap_len = mlen2
                    rec = True
                    break
            if rec:
                alt_pin_recovered += 1
                stats["solved_total"] += 1
            else:
                unrecovered.append({"group": grp, "name": nm, "n": nn, "m": len(es)})

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "max_n": max_n,
        "max_swap_len": max_swap_len,
        "stats": dict(stats),
        "swap_steps_hist": dict(sorted(steps_hist.items(), key=lambda kv: int(kv[0]))),
        "first_pin_failures": pin_first_failures,
        "alt_pin_recovered": alt_pin_recovered,
        "unrecovered_failures": unrecovered,
    }


# ---------------------------------------------------------------------------
# Part 23D: Survivors Classification & Twin-C4 G_{12} Simple Kempe Repair
# ---------------------------------------------------------------------------


def _try_extend_twinc4_plain(
    n: int,
    edges: list[tuple[int, int]],
    p: int,
    w: int,
    v1: int,
    v2: int,
    col12: list[int],
    e12: list[tuple[int, int]],
    vmap12: dict[int, int],
) -> tuple[bool, list[int] | None]:
    emap = {e: i for i, e in enumerate(edges)}
    emap12 = {e: i for i, e in enumerate(e12)}
    base = [0] * len(edges)
    for idx, (x, y) in enumerate(edges):
        if x not in (v1, v2) and y not in (v1, v2):
            nx, ny = vmap12[x], vmap12[y]
            base[idx] = col12[emap12[(min(nx, ny), max(nx, ny))]]
    e1p = emap[(min(p, v1), max(p, v1))]
    e1w = emap[(min(w, v1), max(w, v1))]
    e2p = emap[(min(p, v2), max(p, v2))]
    e2w = emap[(min(w, v2), max(w, v2))]
    for bits in range(16):
        cand = list(base)
        cand[e1p] = (bits >> 0) & 1
        cand[e1w] = (bits >> 1) & 1
        cand[e2p] = (bits >> 2) & 1
        cand[e2w] = (bits >> 3) & 1
        if verify_2lf(n, edges, cand)[0]:
            return True, cand
    return False, None


def find_simple_kempe_path_repair(
    n12: int,
    e12: list[tuple[int, int]],
    adj12,
    col12: list[int],
    p12: int,
    w12: int,
    a_col: int,
    n_g: int,
    e_g: list[tuple[int, int]],
    p: int,
    w: int,
    v1: int,
    v2: int,
    vmap12: dict[int, int],
) -> tuple[bool, int]:
    """
    Search for a simple alternating (a_col, 1 - a_col) path in G_{12} starting at
    p12 or w12 (first step uses color `a_col`) whose flip yields a valid 2-LF
    coloring of G_{12} without both p12, w12 mono of same color and directly
    extends to a valid 2-LF of G.
    """
    # Iterative deepening on simple path length up to n12 - 1 (BFS by shortest path first)
    from collections import deque

    best_paths = []
    # BFS / DFS enumerating simple alternating paths starting with edge color a_col
    for start in (p12, w12):
        for max_len in range(1, min(n12, 19)):
            visited = [False] * n12
            visited[start] = True
            path_edges = []
            budget = [40000]

            def _dfs(cur: int, need_c: int, rem: int):
                if budget[0] <= 0:
                    return None
                budget[0] -= 1
                if path_edges:
                    nc = list(col12)
                    for ei in path_edges:
                        nc[ei] = 1 - nc[ei]
                    if verify_2lf(n12, e12, nc)[0]:
                        same_0 = is_deg2_mono_color(adj12, nc, p12, 0) and is_deg2_mono_color(adj12, nc, w12, 0)
                        same_1 = is_deg2_mono_color(adj12, nc, p12, 1) and is_deg2_mono_color(adj12, nc, w12, 1)
                        if (not same_0) and (not same_1):
                            ext_ok, _ = _try_extend_twinc4_plain(n_g, e_g, p, w, v1, v2, nc, e12, vmap12)
                            if ext_ok:
                                return len(path_edges)
                if rem == 0:
                    return None
                for nb, ei in adj12[cur]:
                    if visited[nb] or col12[ei] != need_c:
                        continue
                    visited[nb] = True
                    path_edges.append(ei)
                    res = _dfs(nb, 1 - need_c, rem - 1)
                    if res is not None:
                        return res
                    path_edges.pop()
                    visited[nb] = False
                return None

            res = _dfs(start, a_col, max_len)
            if res is not None:
                best_paths.append(res)
                break
    if best_paths:
        return True, min(best_paths)
    return False, 0


def run_part23d(survivors_exact) -> dict:
    t0 = time.monotonic()
    assert len(survivors_exact) == 25

    maximal = []
    nonmax = []
    obs_checks = Counter()

    for _, nm, nn, es in survivors_exact:
        obs = check_min_evendeg24_obstructions(nn, es)
        tri_ok = obs["deg2_indep"] and obs["no_twinC4_tri_or_common"]
        non2deg_ok = obs["no_suppressible_v2"] and obs["no_twodeg_v2_merge"]
        id_ok = obs["deg2_indep"]
        comm_ok = obs["no_twinC4_tri_or_common"]
        if tri_ok:
            obs_checks["tri_ok"] += 1
        if non2deg_ok:
            obs_checks["non2deg_ok"] += 1
        if id_ok:
            obs_checks["id_ok"] += 1
        if comm_ok:
            obs_checks["comm_ok"] += 1

        tcs = find_twinc4_tuples_nonadj_p_w(nn, es)
        assert len(tcs) >= 1 and obs["all_pivots_twinC4"]
        degs = graph_degrees(nn, es)
        entry = {
            "name": nm,
            "n": nn,
            "m": len(es),
            "v2_count": degs.count(2),
            "twinc4_count": len(tcs),
            "tri_ok": tri_ok,
            "non2deg_ok": non2deg_ok,
            "id_ok": id_ok,
            "comm_ok": comm_ok,
            "excess_over_2n_minus_4": len(es) - (2 * nn - 4),
        }
        if len(es) == 2 * nn - 3:
            maximal.append(entry)
        else:
            assert len(es) <= 2 * nn - 4
            nonmax.append((nm, nn, es, tcs[0], entry))

    assert len(maximal) == 13 and len(nonmax) == 12

    kempe_per_survivor = []
    tot_sampled = tot_repaired = tot_failed = max_path_len = 0
    len_hist = Counter()

    for nm, nn, es, (v1, v2, p, w), entry in nonmax:
        n12, e12, vmap12 = delete_verts_relabel(nn, es, {v1, v2})
        p12, w12 = vmap12[p], vmap12[w]
        adj12 = adj_list(n12, e12)
        m12 = len(e12)

        sampled = repaired = failed = s_max_len = 0
        with IncrementalTwoLF(n12, e12, solver_name="cadical195") as S:
            rp, bp = S.deg2_mono_vars(p12)
            rw, bw = S.deg2_mono_vars(w12)
            zr = S._new_var()
            zb = S._new_var()
            # zr -> (rp & rw), zb -> (bp & bw), zr | zb
            S.solver.add_clause([-zr, rp])
            S.solver.add_clause([-zr, rw])
            S.solver.add_clause([-zb, bp])
            S.solver.add_clause([-zb, bw])
            act = S._new_var()
            S.solver.add_clause([-act, zr, zb])

            for _ in range(100):
                sat, col12 = S.solve([act])
                if not sat:
                    break
                assert verify_2lf(n12, e12, col12)[0]
                a_col = col12[adj12[p12][0][1]]
                assert is_deg2_mono_color(adj12, col12, p12, a_col)
                assert is_deg2_mono_color(adj12, col12, w12, a_col)
                sampled += 1
                tot_sampled += 1

                ok_k, plen = find_simple_kempe_path_repair(
                    n12, e12, adj12, col12, p12, w12, a_col, nn, es, p, w, v1, v2, vmap12
                )
                if ok_k:
                    repaired += 1
                    tot_repaired += 1
                    len_hist[str(plen)] += 1
                    if plen > s_max_len:
                        s_max_len = plen
                    if plen > max_path_len:
                        max_path_len = plen
                else:
                    failed += 1
                    tot_failed += 1

                # Block this exact edge coloring of G_{12}
                S.solver.add_clause([-(i + 1) if col12[i] == 0 else (i + 1) for i in range(m12)])

        kempe_per_survivor.append({
            **entry,
            "sampled_obstructed_g12": sampled,
            "repaired_simple_path": repaired,
            "failed": failed,
            "max_path_len": s_max_len,
        })

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "total_survivors": len(survivors_exact),
        "maximal_count_m_eq_2n_minus_3": len(maximal),
        "nonmaximal_count_m_le_2n_minus_4": len(nonmax),
        "obstruction_checks": dict(obs_checks),
        "maximal_survivors": maximal,
        "nonmaximal_kempe_repair": {
            "total_sampled": tot_sampled,
            "total_repaired": tot_repaired,
            "total_failed": tot_failed,
            "max_simple_path_len": max_path_len,
            "path_len_hist": dict(sorted(len_hist.items(), key=lambda kv: int(kv[0]))),
            "per_survivor": kempe_per_survivor,
        },
    }


def main():
    t_all = time.monotonic()
    rng = random.Random(SEED)
    bench, barriers, v2ind_suite, survivors_exact = load_phase20_suites()

    part23a = run_part23a(rng, bench, survivors_exact)
    print(
        f"[Part 23A] 4xC3_K4_sat={part23a['disjoint_k4_4xC3']['sat']} "
        f"7xC3_d2_sat={part23a['delta2_bipartite_7xC3']['sat']} "
        f"exh={sum(v['sat'] for v in part23a['disjoint_k3_exhaustive_6v2'].values())}/40 "
        f"stress={part23a['disjoint_k3_stress']['sat']}/{part23a['disjoint_k3_stress']['queries']}"
    )

    part23b = run_part23b(rng, bench, barriers, v2ind_suite, survivors_exact)
    print(
        f"[Part 23B] adv_B21_drop={part23b['adversarial_PureNonTwin_B21']['drop_ext_mode']['exists_bad_H_star_coloring']} "
        f"adv_B21_pair={part23b['adversarial_PureNonTwin_B21']['pair_ext_mode']['exists_bad_H_star_coloring']} "
        f"ext={part23b['nontwin_ext_stats']}"
    )

    part23c = run_part23c(bench, barriers, v2ind_suite, survivors_exact)
    print(f"[Part 23C] max_n={part23c['max_n']} stats={part23c['stats']} unrec={len(part23c['unrecovered_failures'])}")

    part23d = run_part23d(survivors_exact)
    kr = part23d["nonmaximal_kempe_repair"]
    print(
        f"[Part 23D] max={part23d['maximal_count_m_eq_2n_minus_3']} nonmax={part23d['nonmaximal_count_m_le_2n_minus_4']} "
        f"kempe={kr['total_repaired']}/{kr['total_sampled']} max_len={kr['max_simple_path_len']}"
    )

    out = {
        "phase": 23,
        "seed": SEED,
        "runtime_sec": round(time.monotonic() - t_all, 3),
        "part23a": part23a,
        "part23b": part23b,
        "part23c": part23c,
        "part23d": part23d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Wrote {OUT_PATH} in {out['runtime_sec']}s")


if __name__ == "__main__":
    main()
