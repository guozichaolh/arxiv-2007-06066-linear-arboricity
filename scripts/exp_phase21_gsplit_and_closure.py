#!/usr/bin/env python3
"""
Phase 21 Empirical Closure Mechanisms for arXiv:2007.06066:

  Part 21A: G_split Pure-R Odd-Component Crack & NONO6202 (#1601508 / #1602377) Audit.
            - Coverage of R_high_deg_forest (#1601508) and R_cactus (#1602377) across 92
              V_2-independent graphs & 25 IsMinEvenDeg24CE survivors.
            - 50 randomized 2-degeneracy peeling orders of R on the 28 pure-R-odd graphs.
            - G_split_Unsplit (merging <-minimum pure-R-odd crossing x_0) tested across
              all 92 graphs under Strict SAT, Strict+SignNoMono SAT, and zero-SAT Euler.
  Part 21B: EvenDeg24SignBi2Prop Exhaustive |V_2|=3 Stress, ExistsMonoAtOne, & Conflict-Graph
            NotBothMono Cliff (MixedColorMatching, PathLen3_Mixed, MaxDeg2Forest_Mixed,
            Triangle_K3_Conflict).
  Part 21C: Corrected Twin-C4 Overlap Direct-Extension Audit (50/50) & BichromAtTwo(p, w)
            on all 25 IsMinEvenDeg24CE survivors' G_12 Twin-C4 targets.
  Part 21D: First-trial Euler Failure Cycle Anatomy (verifying pure_R_clean_cycle == 0) &
            exact |V_2 cap K| histogram across odd components.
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
    find_all_mono_cycles,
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
from exp_phase16_alt_trail_and_even24_closure import (  # noqa: E402
    build_g82_2deg_witness,
    build_g82_tube,
)
from exp_phase17_sign_i2_and_mince_closure import (  # noqa: E402
    add_not_both_mono,
    add_sign_no_mono,
    build_part17_even24_suites,
    build_stacked_twinc4_chain,
    check_min_evendeg24_obstructions,
    check_sign_no_mono,
    delete_verts_relabel,
    find_twinc4_tuples_nonadj_p_w,
    is_deg2_mono_color,
    solve_sign_no_mono,
)
from exp_phase18_virtual_links_and_sign_closure import (  # noqa: E402
    build_phase18_connected_benchmark,
    is_connected_graph,
    is_deg2_bichrom,
    solve_with_clauses,
)
from exp_phase19_g9_parity_and_closure_search import (  # noqa: E402
    build_g9,
    build_g15_c5,
    build_g16_two_g9,
    build_k_arm_star,
)
from exp_phase20_closure_mechanisms import (  # noqa: E402
    PHASE17_JSON,
    add_gsplit_strict_clauses,
    build_gsplit,
    build_v2ind_2conn_diamond_ring,
    build_v2ind_2conn_glued_b15,
    build_v2ind_2conn_odd_defect_chain,
    build_v2ind_arm_star,
    build_v2ind_b15,
    build_v2ind_two_block24,
    check_gsplit_strict,
    find_small_2conn_v2ind_barriers,
    has_cycle_subgraph,
    is_v2_independent,
    try_gsplit_euler_constructive,
    _try_extend_twinc4_any,
)

SEED = 202621066
ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_PATH = os.path.join(ROOT_DIR, "data", "exp_phase21_gsplit_and_closure.json")


# ---------------------------------------------------------------------------
# Suite Reconstruction (matching Phase 20 exactly)
# ---------------------------------------------------------------------------


def load_phase20_suites():
    rng20 = random.Random(202620066)
    bench, _ = build_phase18_connected_benchmark(rng20)

    barriers = [
        build_v2ind_b15(),
        build_v2ind_two_block24(),
        build_v2ind_arm_star(3, "V2Ind_ArmStar_3"),
        build_v2ind_arm_star(4, "V2Ind_ArmStar_4"),
        build_v2ind_2conn_diamond_ring(3, "V2Ind_2Conn_DiamondRing_3"),
        build_v2ind_2conn_glued_b15(),
        build_v2ind_2conn_odd_defect_chain(2, "V2Ind_2Conn_OddChain_2"),
        build_v2ind_2conn_odd_defect_chain(3, "V2Ind_2Conn_OddChain_3"),
    ]
    # Note: find_small_2conn_v2ind_barriers consumes rng20; call to stay aligned with Phase 20 seed
    # Wait: in Phase 20, run_part20a used rng after _test_exact_min_mono_v2; let's check both
    for nm, nn, es in find_small_2conn_v2ind_barriers(rng20):
        barriers.append((nm, nn, es))

    v2ind_suite = [("barrier", nm, nn, es) for nm, nn, es in barriers]
    seen_keys = {(nn, tuple(es)) for _, nn, es in barriers}

    def _maybe_add_v2ind(grp: str, nm: str, nn: int, es: list[tuple[int, int]]):
        es = normalize_edges(es)
        if not is_connected_graph(nn, es) or not is_2_degenerate(nn, es)[0]:
            return
        degs = graph_degrees(nn, es)
        if set(degs) != {2, 4} or not is_v2_independent(nn, es):
            return
        k = (nn, tuple(es))
        if k not in seen_keys:
            seen_keys.add(k)
            v2ind_suite.append((grp, nm, nn, es))

    for grp, nm, nn, es in bench:
        _maybe_add_v2ind(grp, nm, nn, es)

    mince_pool = []
    if os.path.exists(PHASE17_JSON):
        with open(PHASE17_JSON, "r", encoding="utf-8") as f:
            p17 = json.load(f)
        for idx, rec in enumerate(p17.get("part17c", {}).get("part17c1_survivors_sample", [])):
            if rec.get("edges") is not None:
                mince_pool.append((rec["group"], f"p17_s_{idx}", rec["n"], [(u, v) for u, v in rec["edges"]]))
    for grp, cases in build_part17_even24_suites(random.Random(202619066)):
        for nm, nn, es in cases:
            mince_pool.append((grp, nm, nn, es))
    rng19 = random.Random(202619066)
    for idx in range(180):
        nn, es = gen_native_even24_graph(10 + (idx % 24), rng19)
        mince_pool.append(("native_even24", f"nat19_{idx}", nn, es))
    for idx in range(30):
        n5, e5 = gen_high_girth_2deg(16, 5, rng19)
        ln, le = lift_to_evenDeg24(n5, e5)
        mince_pool.append(("lifted_hg5", f"lhg5_{idx}", ln, le))
    for idx in range(30):
        nh, eh = gen_twinc4_heavy_2deg(12 + 2 * (idx % 4), rng19)
        ln, le = lift_to_evenDeg24(nh, eh)
        mince_pool.append(("lifted_twinc4_heavy", f"ltc4h_{idx}", ln, le))
    for idx in range(30):
        ns, es = build_stacked_twinc4_chain(3 + (idx % 4), rng19)
        mince_pool.append(("stacked_twinc4", f"stc4_{idx}", ns, es))

    survivors_exact = []
    surv_seen = set()
    for grp, nm, nn, es in mince_pool:
        es = normalize_edges(es)
        if not is_connected_graph(nn, es) or not is_2_degenerate(nn, es)[0]:
            continue
        if set(graph_degrees(nn, es)) != {2, 4}:
            continue
        k = (nn, tuple(es))
        if k in surv_seen:
            continue
        obs = check_min_evendeg24_obstructions(nn, es)
        if (
            obs["deg2_indep"]
            and obs["all_pivots_twinC4"]
            and obs["no_suppressible_v2"]
            and obs["no_twodeg_v2_merge"]
            and obs["no_twinC4_tri_or_common"]
        ):
            surv_seen.add(k)
            survivors_exact.append((grp, nm, nn, es))
            _maybe_add_v2ind("mince_survivor", nm, nn, es)

    assert len(v2ind_suite) == 92 and len(survivors_exact) == 25, (
        f"Expected (92, 25), got ({len(v2ind_suite)}, {len(survivors_exact)})"
    )
    return bench, barriers, v2ind_suite, survivors_exact


# ---------------------------------------------------------------------------
# Subclass Checks (#1601508 High-Deg Forest & #1602377 Cactus) + G_split Helpers
# ---------------------------------------------------------------------------


def check_r_subclasses(n: int, edges: list[tuple[int, int]]) -> dict:
    degs = graph_degrees(n, edges)
    v4 = sorted(v for v in range(n) if degs[v] == 4)
    v4_set = set(v4)
    r_edges = [(u, v) for u, v in edges if u in v4_set and v in v4_set]
    r_adj = {v: [] for v in v4}
    for u, v in r_edges:
        r_adj[u].append(v)
        r_adj[v].append(u)

    # #1601508: R[{v in V4 : deg_R(v) >= 3}] is acyclic
    high = {v for v in v4 if len(r_adj[v]) >= 3}
    r_high_deg_forest = not has_cycle_subgraph(high, r_edges)

    # #1602377: R is a cactus iff every biconnected component with >= 2 edges satisfies |E_b| == |V_b|
    dfn = {}
    low = {}
    timer = [0]
    estk = []
    blocks = []

    def _dfs(u: int, p: int):
        timer[0] += 1
        dfn[u] = low[u] = timer[0]
        for w in r_adj[u]:
            if w == p:
                continue
            if w not in dfn:
                estk.append((u, w))
                _dfs(w, u)
                low[u] = min(low[u], low[w])
                if low[w] >= dfn[u]:
                    comp_e = []
                    while True:
                        eu, ev = estk.pop()
                        comp_e.append((eu, ev))
                        if (eu, ev) == (u, w):
                            break
                    blocks.append(comp_e)
            elif dfn[w] < dfn[u]:
                estk.append((u, w))
                low[u] = min(low[u], dfn[w])

    for s in v4:
        if s not in dfn:
            _dfs(s, -1)

    r_is_cactus = True
    for be in blocks:
        if len(be) > 1:
            bv = set()
            for x, y in be:
                bv.add(x)
                bv.add(y)
            if len(be) != len(bv):
                r_is_cactus = False
                break

    return {
        "r_high_deg_forest": r_high_deg_forest,
        "r_is_cactus": r_is_cactus,
        "union": r_high_deg_forest or r_is_cactus,
    }


def random_r_peel_order(n: int, edges: list[tuple[int, int]], rng: random.Random) -> dict[int, int]:
    """Random 2-degeneracy peeling order pos_r: V4 -> {0..|V4|-1}."""
    degs = graph_degrees(n, edges)
    v4 = [v for v in range(n) if degs[v] == 4]
    v4_set = set(v4)
    adj = {v: set() for v in v4}
    for u, v in edges:
        if u in v4_set and v in v4_set:
            adj[u].add(v)
            adj[v].add(u)
    deg = {v: len(adj[v]) for v in v4}
    alive = set(v4)
    avail = [v for v in v4 if deg[v] <= 2]
    in_avail = set(avail)
    order = []
    while avail:
        idx = rng.randrange(len(avail))
        avail[idx], avail[-1] = avail[-1], avail[idx]
        v = avail.pop()
        if v not in alive:
            continue
        alive.remove(v)
        order.append(v)
        for w in list(adj[v]):
            if w in alive:
                adj[w].remove(v)
                deg[w] -= 1
                if deg[w] <= 2 and w not in in_avail:
                    in_avail.add(w)
                    avail.append(w)
    assert len(order) == len(v4), "R peeling failed"
    return {v: pos for pos, v in enumerate(order)}


def build_gsplit_custom(n: int, edges: list[tuple[int, int]], pos_r: dict[int, int], unsplit_set: set[int] | None = None) -> dict:
    """Build G_split with given peeling positions pos_r and optional `unsplit_set`."""
    if unsplit_set is None:
        unsplit_set = set()
    degs = graph_degrees(n, edges)
    v2s = [v for v in range(n) if degs[v] == 2]
    v4s = [v for v in range(n) if degs[v] == 4]
    v4_set = set(v4s)

    e_minus_by_v4: dict[int, list[int]] = {v: [] for v in v4s}
    for ei, (u, v) in enumerate(edges):
        if u in v4_set and v in v4_set:
            if pos_r[u] < pos_r[v]:
                e_minus_by_v4[u].append(ei)
            else:
                e_minus_by_v4[v].append(ei)

    adj_orig = adj_list(n, edges)
    vert_map: dict[tuple[int, int], int] = {}
    split_roles: dict[int, tuple[str, int]] = {}
    split_pairs: list[tuple[int, int, int]] = []
    orig_to_split_ids: dict[int, tuple[int, ...]] = {}
    nxt = 0

    for v in v2s:
        vid = nxt
        nxt += 1
        split_roles[vid] = ("V2", v)
        orig_to_split_ids[v] = (vid,)
        for _, ei in adj_orig[v]:
            vert_map[(ei, v)] = vid

    for x in v4s:
        em = set(e_minus_by_v4[x])
        assert len(em) <= 2
        if len(em) == 2 and x not in unsplit_set:
            xm, xp = nxt, nxt + 1
            nxt += 2
            split_roles[xm] = ("x_minus", x)
            split_roles[xp] = ("x_plus", x)
            split_pairs.append((x, xm, xp))
            orig_to_split_ids[x] = (xm, xp)
            for _, ei in adj_orig[x]:
                vert_map[(ei, x)] = xm if ei in em else xp
        else:
            xid = nxt
            nxt += 1
            split_roles[xid] = ("V4_unsplit" if x in unsplit_set else f"V4_dminus_{len(em)}", x)
            orig_to_split_ids[x] = (xid,)
            for _, ei in adj_orig[x]:
                vert_map[(ei, x)] = xid

    n_split = nxt
    split_adj = [[] for _ in range(n_split)]
    for ei, (u, v) in enumerate(edges):
        su = vert_map[(ei, u)]
        sv = vert_map[(ei, v)]
        split_adj[su].append((sv, ei))
        split_adj[sv].append((su, ei))

    vis = [False] * n_split
    comps = []
    vert_comp = [-1] * n_split
    for s in range(n_split):
        if vis[s]:
            continue
        cid = len(comps)
        q = deque([s])
        vis[s] = True
        c_verts = []
        c_edges = set()
        while q:
            u = q.popleft()
            vert_comp[u] = cid
            c_verts.append(u)
            for w, ei in split_adj[u]:
                c_edges.add(ei)
                if not vis[w]:
                    vis[w] = True
                    q.append(w)
        v2_in_c = [v for v in c_verts if split_roles[v][0] == "V2"]
        comps.append({
            "id": cid,
            "verts": c_verts,
            "edges": list(c_edges),
            "edge_count": len(c_edges),
            "is_odd": (len(c_edges) % 2 == 1),
            "is_pure_R": (len(v2_in_c) == 0),
            "v2_nodes": v2_in_c,
        })

    return {
        "n_orig": n,
        "v2s": v2s,
        "v4s": v4s,
        "pos_r": pos_r,
        "e_minus_by_v4": e_minus_by_v4,
        "unsplit_set": set(unsplit_set),
        "split_pairs": split_pairs,
        "n_split": n_split,
        "split_roles": split_roles,
        "orig_to_split_ids": orig_to_split_ids,
        "split_adj": split_adj,
        "comps": comps,
        "vert_comp": vert_comp,
    }


def make_unsplit_gsplit(n: int, edges: list[tuple[int, int]]) -> tuple[dict, list[int]]:
    """
    Start from greedy G_split; while any pure-R odd component K exists, select the
    pos_r-minimum V4 vertex x_0 touching K (asserting x_0 in split_pairs, x_0^- in K,
    x_0^+ not in K) and unsplit x_0. Returns (final_gs, unsplit_sequence).
    """
    base_gs = build_gsplit(n, edges)
    v4s = base_gs["v4s"]
    v4_set = set(v4s)
    r_edges = [(u, v) for u, v in edges if u in v4_set and v in v4_set]
    ok_r, peel_r = is_2_degenerate(len(v4s), [(v4s.index(u), v4s.index(v)) for u, v in r_edges])
    assert ok_r
    pos_r = {v4s[idx]: pos for pos, idx in enumerate(peel_r)}

    unsplit_seq = []
    cur = build_gsplit_custom(n, edges, pos_r, set())
    while True:
        pure_odd = [c for c in cur["comps"] if c["is_odd"] and c["is_pure_R"]]
        if not pure_odd:
            break
        K = pure_odd[0]
        # Find all original V4 vertices touching edges in K (or vertices of K)
        touching_x = sorted({cur["split_roles"][sv][1] for sv in K["verts"]}, key=lambda x: pos_r[x])
        x0 = touching_x[0]
        # Verify our proved theorem empirically: x0 must be currently split, with x0^- in K and x0^+ not in K!
        split_ids = cur["orig_to_split_ids"][x0]
        assert len(split_ids) == 2, f"Expected x0={x0} to be split, roles={[cur['split_roles'][i] for i in split_ids]}"
        xm, xp = split_ids
        assert cur["vert_comp"][xm] == K["id"], "Expected x0^- in K"
        assert cur["vert_comp"][xp] != K["id"], "Expected x0^+ NOT in K"
        unsplit_seq.append(x0)
        cur = build_gsplit_custom(n, edges, pos_r, set(unsplit_seq))
    return cur, unsplit_seq


def run_euler_coloring_once(n: int, edges: list[tuple[int, int]], gsplit: dict, rng: random.Random) -> list[int]:
    """Single randomized Hierholzer Euler-circuit alternating coloring on gsplit (zero pure-R odd)."""
    split_adj = gsplit["split_adj"]
    col = [-1] * len(edges)
    for comp in gsplit["comps"]:
        c_edges = comp["edges"]
        if not c_edges:
            continue
        assert not (comp["is_odd"] and comp["is_pure_R"])
        edge_used = set()
        local_adj = {}
        for u in comp["verts"]:
            lst = list(split_adj[u])
            rng.shuffle(lst)
            local_adj[u] = lst
        start_v = rng.choice(comp["v2_nodes"]) if comp["is_odd"] else comp["verts"][0]
        stack = [(start_v, None)]
        tour_edges = []
        while stack:
            u, via_e = stack[-1]
            nxt_item = None
            while local_adj[u]:
                w, ei = local_adj[u].pop()
                if ei not in edge_used:
                    edge_used.add(ei)
                    nxt_item = (w, ei)
                    break
            if nxt_item is not None:
                stack.append(nxt_item)
            else:
                stack.pop()
                if via_e is not None:
                    tour_edges.append(via_e)
        assert len(tour_edges) == len(c_edges)
        tour_edges.reverse()
        c0 = rng.randrange(2)
        for idx_t, ei in enumerate(tour_edges):
            col[ei] = (c0 + idx_t) & 1
    return col


# ---------------------------------------------------------------------------
# Part 21A: G_split Pure-R Odd Crack & Subclass Audit
# ---------------------------------------------------------------------------


def run_part21a(rng: random.Random, v2ind_suite, survivors_exact) -> tuple[dict, list[tuple[dict, dict, list[int]]]]:
    t0 = time.monotonic()

    sub_all = Counter()
    sub_surv = Counter()
    surv_both_fail_examples = []

    pure_odd_graphs = []
    peel_order_fixed_count = 0
    always_pure_r_odd_graphs = []

    unsplit_hist = Counter()
    unsplit_strict_sat = unsplit_strict_unsat = 0
    unsplit_strict_first_ce = None
    unsplit_sign_sat = unsplit_sign_unsat = 0
    unsplit_euler_ok = 0
    unsplit_other_crossing_ok = 0
    unsplit_other_crossing_tried = 0

    gsplit_records = []  # for Part 21D: (orig_gs, final_gs, unsplit_seq) per graph

    for grp, nm, nn, es in v2ind_suite:
        # 1. Subclass audit
        sc = check_r_subclasses(nn, es)
        sub_all["total"] += 1
        if sc["r_high_deg_forest"]:
            sub_all["r_high_deg_forest"] += 1
        if sc["r_is_cactus"]:
            sub_all["r_is_cactus"] += 1
        if sc["union"]:
            sub_all["union"] += 1

        # 2. Check greedy G_split & 50 random peeling orders if pure-R odd exists
        orig_gs = build_gsplit(nn, es)
        pure_odd_cnt = sum(1 for c in orig_gs["comps"] if c["is_odd"] and c["is_pure_R"])
        if pure_odd_cnt > 0:
            pure_odd_graphs.append((grp, nm, nn, es))
            min_pr = pure_odd_cnt
            for _ in range(50):
                pos_r = random_r_peel_order(nn, es, rng)
                gs_r = build_gsplit_custom(nn, es, pos_r, set())
                pr = sum(1 for c in gs_r["comps"] if c["is_odd"] and c["is_pure_R"])
                if pr < min_pr:
                    min_pr = pr
                if min_pr == 0:
                    break
            if min_pr == 0:
                peel_order_fixed_count += 1
            else:
                always_pure_r_odd_graphs.append({"name": nm, "group": grp, "n": nn, "m": len(es), "min_pure_R_odd": min_pr})

        # 3. G_split_Unsplit
        final_gs, unsplit_seq = make_unsplit_gsplit(nn, es)
        unsplit_hist[str(len(unsplit_seq))] += 1
        gsplit_records.append((grp, nm, nn, es, orig_gs, final_gs, unsplit_seq))

        # Test G_split_Unsplit_Strict (SAT)
        ok_st, _, _ = solve_with_clauses(
            nn,
            es,
            lambda S, act, gs=final_gs: add_gsplit_strict_clauses(S, gs, act),
            lambda col, es=es, gs=final_gs: check_gsplit_strict(es, gs, col),
        )
        if ok_st:
            unsplit_strict_sat += 1
        else:
            unsplit_strict_unsat += 1
            if unsplit_strict_first_ce is None or (nn, len(es)) < (unsplit_strict_first_ce["n"], unsplit_strict_first_ce["m"]):
                unsplit_strict_first_ce = {"name": nm, "group": grp, "n": nn, "m": len(es), "unsplits": len(unsplit_seq)}
            # Try unsplitting ANY single crossing vertex instead of pos_r-min when len(unsplit_seq)==1
            if len(unsplit_seq) == 1:
                unsplit_other_crossing_tried += 1
                K0 = [c for c in orig_gs["comps"] if c["is_odd"] and c["is_pure_R"]][0]
                degs_g = graph_degrees(nn, es)
                v4s_g = [v for v in range(nn) if degs_g[v] == 4]
                v4s_set = set(v4s_g)
                r_edges = [(u, v) for u, v in es if u in v4s_set and v in v4s_set]
                _, peel_r = is_2_degenerate(len(v4s_g), [(v4s_g.index(u), v4s_g.index(v)) for u, v in r_edges])
                pos_r = {v4s_g[idx]: pos for pos, idx in enumerate(peel_r)}
                orig_custom = build_gsplit_custom(nn, es, pos_r, set())
                any_worked = False
                for x, xm, xp in orig_custom["split_pairs"]:
                    if (orig_custom["vert_comp"][xm] == K0["id"]) != (orig_custom["vert_comp"][xp] == K0["id"]):
                        alt_gs = build_gsplit_custom(nn, es, pos_r, {x})
                        if not any(c["is_odd"] and c["is_pure_R"] for c in alt_gs["comps"]):
                            ok_alt, _, _ = solve_with_clauses(
                                nn,
                                es,
                                lambda S, act, gs=alt_gs: add_gsplit_strict_clauses(S, gs, act),
                                lambda col, es=es, gs=alt_gs: check_gsplit_strict(es, gs, col),
                            )
                            if ok_alt:
                                any_worked = True
                                break
                if any_worked:
                    unsplit_other_crossing_ok += 1

        # Test G_split_Unsplit_Strict_SignNoMono (+3 random sigma)
        v2s = final_gs["v2s"]
        for _ in range(3):
            sig = {v: rng.randrange(2) for v in v2s}
            ok_ss, _, _ = solve_sign_no_mono(
                nn,
                es,
                sig,
                extra_fn=lambda S, act, gs=final_gs: add_gsplit_strict_clauses(S, gs, act),
            )
            if ok_ss:
                unsplit_sign_sat += 1
            else:
                unsplit_sign_unsat += 1

        # Test G_split_Unsplit_Euler (0-SAT, up to 50 trials)
        if try_gsplit_euler_constructive(nn, es, final_gs, rng, trials=50):
            unsplit_euler_ok += 1

    for grp, nm, nn, es in survivors_exact:
        sc = check_r_subclasses(nn, es)
        sub_surv["total"] += 1
        if sc["r_high_deg_forest"]:
            sub_surv["r_high_deg_forest"] += 1
        if sc["r_is_cactus"]:
            sub_surv["r_is_cactus"] += 1
        if sc["union"]:
            sub_surv["union"] += 1
        elif len(surv_both_fail_examples) < 6:
            surv_both_fail_examples.append({"name": nm, "group": grp, "n": nn, "m": len(es)})

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "nono6202_subclass_coverage": {
            "v2ind_92": dict(sub_all),
            "survivors_25": dict(sub_surv),
            "survivor_both_fail_examples": surv_both_fail_examples,
        },
        "random_peel_orders_on_28_pure_R_odd": {
            "pure_R_odd_graphs": len(pure_odd_graphs),
            "peel_order_fixed_to_zero": peel_order_fixed_count,
            "always_pure_R_odd_across_50_orders": len(always_pure_r_odd_graphs),
            "always_pure_R_odd_examples": always_pure_r_odd_graphs[:10],
        },
        "gsplit_unsplit_92": {
            "total_graphs": len(v2ind_suite),
            "unsplits_needed_hist": dict(unsplit_hist),
            "unsplit_strict_sat": unsplit_strict_sat,
            "unsplit_strict_unsat_dual": unsplit_strict_unsat,
            "unsplit_strict_smallest_ce": unsplit_strict_first_ce,
            "other_crossing_tried": unsplit_other_crossing_tried,
            "other_crossing_ok": unsplit_other_crossing_ok,
            "unsplit_strict_sign_queries": unsplit_sign_sat + unsplit_sign_unsat,
            "unsplit_strict_sign_sat": unsplit_sign_sat,
            "unsplit_strict_sign_unsat_dual": unsplit_sign_unsat,
            "unsplit_euler_constructive_ok": unsplit_euler_ok,
        },
    }, gsplit_records


# ---------------------------------------------------------------------------
# Part 21B: |V2|=3 SignBi2 Exhaustive, ExistsMonoAtOne & Conflict-Graph Cliff
# ---------------------------------------------------------------------------


def run_part21b(rng: random.Random, bench, barriers, survivors_exact) -> dict:
    t0 = time.monotonic()

    # 1. Exhaustive EvenDeg24SignBi2Prop on |V2| == 3 graphs
    v2eq3_graphs = []
    seen3 = set()

    def _add3(nm: str, nn: int, es: list[tuple[int, int]]):
        es = normalize_edges(es)
        if not is_connected_graph(nn, es) or not is_2_degenerate(nn, es)[0]:
            return
        degs = graph_degrees(nn, es)
        if set(degs) != {2, 4} or sum(1 for d in degs if d == 2) != 3:
            return
        k = (nn, tuple(es))
        if k not in seen3:
            seen3.add(k)
            v2eq3_graphs.append((nm, nn, es))

    _, eg82, _, _ = build_g82_2deg_witness()
    _add3("g82_14v", 14, eg82)
    for L in range(1, 13):
        nt, et, _, _ = build_g82_tube(L)
        _add3(f"g82_tube_L{L}", nt, et)
    for _, nm, nn, es in bench + survivors_exact:
        _add3(nm, nn, es)
    for idx in range(350):
        if len(v2eq3_graphs) >= 28 or time.monotonic() - t0 > 4.0:
            break
        nn, es = gen_native_even24_graph(10 + (idx % 16), rng)
        _add3(f"nat_v23_{idx}", nn, es)

    v2eq3_queries = v2eq3_sat = v2eq3_unsat = 0
    for nm, nn, es in v2eq3_graphs:
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        assert len(v2s) == 3
        for u, w in itertools.combinations(v2s, 2):
            for mask in range(8):
                sig = {v2s[i]: (mask >> i) & 1 for i in range(3)}
                v2eq3_queries += 1
                ok, _, _ = solve_sign_no_mono(
                    nn,
                    es,
                    sig,
                    extra_fn=lambda S, act, u=u, w=w: (
                        S.add_bichrom_deg2_clause(u, act),
                        S.add_bichrom_deg2_clause(w, act),
                    ),
                )
                if ok:
                    v2eq3_sat += 1
                else:
                    v2eq3_unsat += 1
                    raise AssertionError(f"|V2|=3 SignBi2 UNSAT on {nm} pair=({u},{w}) sig={sig}")

    # 2. ExistsMonoAtOne: SignNoMono off u + u mono (for any color a in {0, 1})
    _, n9, e9 = build_g9()
    _, nb15, eb15 = build_v2ind_b15()
    _, n15c5, e15c5 = build_g15_c5()
    _, n16, e16 = build_g16_two_g9()
    _, n30, e30 = build_k_arm_star(3, "G_30_three_arm")
    _, n40, e40 = build_k_arm_star(4, "G_40_four_arm")

    mono_suite = [
        ("anchor", "G_9", n9, e9),
        ("anchor", "V2Ind_B15", nb15, eb15),
        ("anchor", "G_15_C5", n15c5, e15c5),
        ("anchor", "G_30_three_arm", n30, e30),
        ("anchor", "V2Ind_ArmStar_3", *build_v2ind_arm_star(3, "V2Ind_ArmStar_3")[1:]),
        ("anchor", "g82_14v", 14, eg82),
    ] + [(grp, nm, nn, es) for grp, nm, nn, es in bench if grp == "cycles_and_pendants"] + [
        (grp, nm, nn, es) for grp, nm, nn, es in survivors_exact
    ]
    seen_m = {(nn, tuple(es)) for _, _, nn, es in mono_suite}
    for grp, nm, nn, es in bench:
        if len(mono_suite) >= 56:
            break
        k = (nn, tuple(es))
        if k not in seen_m:
            seen_m.add(k)
            mono_suite.append((grp, nm, nn, es))

    ex_mono_q = ex_mono_sat = ex_mono_unsat = 0
    ex_mono_first_ce = None
    for grp, nm, nn, es in mono_suite:
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        adj = adj_list(nn, es)
        if nm in ("cycle_C3", "cycle_C4", "cycle_C5", "cycle_C6", "G_9", "V2Ind_B15"):
            tests = []
            for u in v2s:
                other = [v for v in v2s if v != u]
                for mask in range(1 << len(other)):
                    tests.append((u, {other[i]: (mask >> i) & 1 for i in range(len(other))}))
        else:
            tests = []
            for idx_u in range(min(5, len(v2s))):
                u = v2s[idx_u]
                tests.append((u, {v: rng.randrange(2) for v in v2s if v != u}))

        for u, sig_off in tests:
            ex_mono_q += 1

            def _build_mono(S: IncrementalTwoLF, act: int, u=u, sig_off=sig_off):
                add_sign_no_mono(S, sig_off, act)
                ru, bu = S.deg2_mono_vars(u)
                S.solver.add_clause([-act, ru, bu])

            ok, _, _ = solve_with_clauses(
                nn,
                es,
                _build_mono,
                lambda col, nn=nn, es=es, adj=adj, u=u, sig_off=sig_off: (
                    check_sign_no_mono(nn, es, col, sig_off) and not is_deg2_bichrom(adj, col, u)
                ),
            )
            if ok:
                ex_mono_sat += 1
            else:
                ex_mono_unsat += 1
                if ex_mono_first_ce is None or (nn, len(es)) < (ex_mono_first_ce["n"], ex_mono_first_ce["m"]):
                    ex_mono_first_ce = {"name": nm, "group": grp, "n": nn, "m": len(es), "u": u}

    # 3. Conflict-Graph NotBothMono Cliff
    conf_suite = [
        ("parity", "G_9", n9, e9),
        ("parity", "G_15_C5", n15c5, e15c5),
        ("parity", "G_16_two_G9", n16, e16),
        ("parity", "G_30_three_arm", n30, e30),
        ("parity", "G_40_four_arm", n40, e40),
    ] + [("barrier", nm, nn, es) for nm, nn, es in barriers[:6]] + [
        (grp, nm, nn, es) for grp, nm, nn, es in survivors_exact
    ]

    conf_models = ["MixedColorMatching", "PathLen3_Mixed", "MaxDeg2Forest_Mixed", "Triangle_K3_Conflict"]
    conf_res = {m: {"queries": 0, "sat": 0, "unsat_dual": 0, "smallest_ce": None} for m in conf_models}

    def _add_nbm_mixed(S: IncrementalTwoLF, x: int, ax: int, y: int, ay: int, act: int):
        rx, bx = S.deg2_mono_vars(x)
        ry, by = S.deg2_mono_vars(y)
        lx = rx if ax == 0 else bx
        ly = ry if ay == 0 else by
        S.solver.add_clause([-act, -lx, -ly])

    for grp, nm, nn, es in conf_suite:
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        adj = adj_list(nn, es)
        for _ in range(5):
            vs = list(v2s)
            rng.shuffle(vs)

            # (a) MixedColorMatching
            if len(vs) >= 2:
                sig_m = {v: rng.randrange(2) for v in vs}
                pairs_m = []
                for idx in range(len(vs) // 2):
                    x, y = vs[2 * idx], vs[2 * idx + 1]
                    ax, ay = rng.randrange(2), rng.randrange(2)
                    sig_m[x] = 1 - ax
                    sig_m[y] = 1 - ay
                    pairs_m.append((x, ax, y, ay))
                r = conf_res["MixedColorMatching"]
                r["queries"] += 1
                ok, _, _ = solve_sign_no_mono(
                    nn, es, sig_m, extra_fn=lambda S, act, pm=pairs_m: [_add_nbm_mixed(S, x, ax, y, ay, act) for x, ax, y, ay in pm]
                )
                if ok:
                    r["sat"] += 1
                else:
                    r["unsat_dual"] += 1
                    if r["smallest_ce"] is None or (nn, len(es)) < (r["smallest_ce"]["n"], r["smallest_ce"]["m"]):
                        r["smallest_ce"] = {"name": nm, "group": grp, "n": nn, "m": len(es)}

            # (b) PathLen3_Mixed (z - u - w - z')
            if len(vs) >= 4:
                z, u, w, zp = vs[0], vs[1], vs[2], vs[3]
                az, au, aw, azp = (rng.randrange(2) for _ in range(4))
                sig_p3 = {v: rng.randrange(2) for v in vs}
                sig_p3[z], sig_p3[u], sig_p3[w], sig_p3[zp] = 1 - az, 1 - au, 1 - aw, 1 - azp
                edges_p3 = [(z, az, u, au), (u, au, w, aw), (w, aw, zp, azp)]
                r = conf_res["PathLen3_Mixed"]
                r["queries"] += 1
                ok, _, _ = solve_sign_no_mono(
                    nn, es, sig_p3, extra_fn=lambda S, act, ep=edges_p3: [_add_nbm_mixed(S, x, ax, y, ay, act) for x, ax, y, ay in ep]
                )
                if ok:
                    r["sat"] += 1
                else:
                    r["unsat_dual"] += 1
                    if r["smallest_ce"] is None or (nn, len(es)) < (r["smallest_ce"]["n"], r["smallest_ce"]["m"]):
                        r["smallest_ce"] = {"name": nm, "group": grp, "n": nn, "m": len(es)}

                # (c) MaxDeg2Forest_Mixed (spanning path over ALL of V2)
                cols_f = {v: rng.randrange(2) for v in vs}
                sig_f = {v: 1 - cols_f[v] for v in vs}
                edges_f = [(vs[i], cols_f[vs[i]], vs[i + 1], cols_f[vs[i + 1]]) for i in range(len(vs) - 1)]
                r = conf_res["MaxDeg2Forest_Mixed"]
                r["queries"] += 1
                ok, _, _ = solve_sign_no_mono(
                    nn, es, sig_f, extra_fn=lambda S, act, ef=edges_f: [_add_nbm_mixed(S, x, ax, y, ay, act) for x, ax, y, ay in ef]
                )
                if ok:
                    r["sat"] += 1
                else:
                    r["unsat_dual"] += 1
                    if r["smallest_ce"] is None or (nn, len(es)) < (r["smallest_ce"]["n"], r["smallest_ce"]["m"]):
                        r["smallest_ce"] = {"name": nm, "group": grp, "n": nn, "m": len(es)}

            # (d) Triangle_K3_Conflict
            if len(vs) >= 3:
                x, y, z = vs[0], vs[1], vs[2]
                ax, ay, az = rng.randrange(2), rng.randrange(2), rng.randrange(2)
                sig_k3 = {v: rng.randrange(2) for v in vs}
                sig_k3[x], sig_k3[y], sig_k3[z] = 1 - ax, 1 - ay, 1 - az
                edges_k3 = [(x, ax, y, ay), (y, ay, z, az), (x, ax, z, az)]
                r = conf_res["Triangle_K3_Conflict"]
                r["queries"] += 1
                ok, _, _ = solve_sign_no_mono(
                    nn, es, sig_k3, extra_fn=lambda S, act, ek=edges_k3: [_add_nbm_mixed(S, p1, a1, p2, a2, act) for p1, a1, p2, a2 in ek]
                )
                if ok:
                    r["sat"] += 1
                else:
                    r["unsat_dual"] += 1
                    if r["smallest_ce"] is None or (nn, len(es)) < (r["smallest_ce"]["n"], r["smallest_ce"]["m"]):
                        r["smallest_ce"] = {"name": nm, "group": grp, "n": nn, "m": len(es)}

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "v2_eq_3_exhaustive_sign_bi2": {
            "graphs_tested": len(v2eq3_graphs),
            "queries": v2eq3_queries,
            "sat": v2eq3_sat,
            "unsat_dual": v2eq3_unsat,
        },
        "exists_mono_at_one": {
            "graphs_tested": len(mono_suite),
            "queries": ex_mono_q,
            "sat": ex_mono_sat,
            "unsat_dual": ex_mono_unsat,
            "smallest_ce": ex_mono_first_ce,
        },
        "conflict_graph_not_both_mono_cliff": conf_res,
    }


# ---------------------------------------------------------------------------
# Part 21C: Corrected Twin-C4 Overlap Audit & Survivor G_12 BichromAtTwo
# ---------------------------------------------------------------------------


def run_part21c(rng: random.Random, bench, survivors_exact) -> dict:
    t0 = time.monotonic()
    pool = [item for item in bench] + list(survivors_exact)
    twinc4_pivots = []
    for _, nm, nn, es in pool:
        degs = graph_degrees(nn, es)
        if sum(1 for d in degs if d == 2) < 3:
            continue
        for v1, v2, p, w in find_twinc4_tuples_nonadj_p_w(nn, es):
            n12, e12, vmap12 = delete_verts_relabel(nn, es, {v1, v2})
            if is_2_degenerate(n12, e12)[0] and set(graph_degrees(n12, e12)) <= {2, 4}:
                twinc4_pivots.append((nm, nn, es, p, w, v1, v2, n12, e12, vmap12))
                break
        if len(twinc4_pivots) >= 50:
            break

    corr_stats = Counter()
    for nm, nn, es, p, w, v1, v2, n12, e12, vmap12 in twinc4_pivots:
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        adj = adj_list(nn, es)
        ext_z = [z for z in v2s if z not in (v1, v2)][0]
        a_col = rng.randrange(2)

        sig = {v: rng.randrange(2) for v in v2s}
        sig[v1] = a_col
        sig[v2] = a_col
        sig[ext_z] = 1 - a_col  # note: GapS2 target on {v1, ext_z} with (opp2 a_col, opp2 a_col)? Check both!
        # Wait: Lean theorem signNoMono_twinC4_notBothMono_bichrom_v1 uses:
        # sigma(v1) = sigma(v2) = a_col, sigma12(p) = sigma12(w) = 1 - a_col, NotBothMono(p, w, a_col)
        sig12 = {vmap12[v]: sv for v, sv in sig.items() if v not in (v1, v2)}
        sig12[vmap12[p]] = 1 - a_col
        sig12[vmap12[w]] = 1 - a_col

        ok12, col12, _ = solve_sign_no_mono(
            n12,
            e12,
            sig12,
            extra_fn=lambda S, act, p12=vmap12[p], w12=vmap12[w], a_col=a_col: add_not_both_mono(
                S, p12, w12, a_col, act
            ),
        )
        assert ok12
        corr_stats["pivots_tested"] += 1
        if _try_extend_twinc4_any(
            nn, es, p, w, v1, v2, col12, n12, e12, vmap12,
            lambda c, sig=sig, adj=adj, v1=v1, v2=v2: (
                check_sign_no_mono(nn, es, c, sig) and is_deg2_bichrom(adj, c, v1)
            ),
        ):
            corr_stats["cap2_or_cap1_bichrom_v1_direct_ext"] += 1

        if _try_extend_twinc4_any(
            nn, es, p, w, v1, v2, col12, n12, e12, vmap12,
            lambda c, sig=sig, adj=adj, v1=v1, ez=ext_z, b_col=1 - a_col: (
                check_sign_no_mono(nn, es, c, sig)
                and not (is_deg2_mono_color(adj, c, v1, b_col) and is_deg2_mono_color(adj, c, ez, b_col))
            ),
        ):
            corr_stats["cap1_gapS2_direct_ext"] += 1

        if _try_extend_twinc4_any(
            nn, es, p, w, v1, v2, col12, n12, e12, vmap12,
            lambda c, sig=sig, adj=adj, v1=v1, v2=v2: (
                check_sign_no_mono(nn, es, c, sig)
                and (is_deg2_bichrom(adj, c, v1) or is_deg2_bichrom(adj, c, v2))
            ),
        ):
            corr_stats["cap2_gapS2_direct_ext"] += 1

    # Survivor G_12 BichromAtTwo(p12, w12)
    plain_sat = plain_q = sign_sat = sign_q = 0
    for _, nm, nn, es in survivors_exact:
        tcs = find_twinc4_tuples_nonadj_p_w(nn, es)
        v1, v2, p, w = tcs[0]
        n12, e12, vmap12 = delete_verts_relabel(nn, es, {v1, v2})
        p12, w12 = vmap12[p], vmap12[w]
        adj12 = adj_list(n12, e12)
        degs12 = graph_degrees(n12, e12)
        v2_12 = [v for v in range(n12) if degs12[v] == 2]

        plain_q += 1
        ok_p, _, _ = solve_with_clauses(
            n12,
            e12,
            lambda S, act, p12=p12, w12=w12: (S.add_bichrom_deg2_clause(p12, act), S.add_bichrom_deg2_clause(w12, act)),
            lambda col, adj12=adj12, p12=p12, w12=w12: is_deg2_bichrom(adj12, col, p12) and is_deg2_bichrom(adj12, col, w12),
        )
        assert ok_p
        plain_sat += 1

        for _ in range(5):
            sig12 = {v: rng.randrange(2) for v in v2_12}
            sign_q += 1
            ok_s, _, _ = solve_sign_no_mono(
                n12,
                e12,
                sig12,
                extra_fn=lambda S, act, p12=p12, w12=w12: (
                    S.add_bichrom_deg2_clause(p12, act),
                    S.add_bichrom_deg2_clause(w12, act),
                ),
            )
            assert ok_s
            sign_sat += 1

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "corrected_twinc4_overlap": dict(corr_stats),
        "survivor_g12_bichrom_at_pw": {
            "survivors": len(survivors_exact),
            "plain_queries": plain_q,
            "plain_sat": plain_sat,
            "sign_plus_queries": sign_q,
            "sign_plus_sat": sign_sat,
        },
    }


# ---------------------------------------------------------------------------
# Part 21D: First-Trial Euler Failure Anatomy & |V2 cap K| Distribution
# ---------------------------------------------------------------------------


def run_part21d(rng: random.Random, gsplit_records) -> dict:
    t0 = time.monotonic()

    orig64_1st_ok = orig64_1st_fail = 0
    orig64_cyc_cls = Counter()
    orig64_odd_v2_hist = Counter()

    unsplit92_1st_ok = unsplit92_1st_fail = 0
    unsplit92_cyc_cls = Counter()
    unsplit92_odd_v2_hist = Counter()

    def _classify_trial1(nn: int, es: list[tuple[int, int]], gs: dict, unsplit_set: set[int], cyc_cls: Counter) -> bool:
        col = run_euler_coloring_once(nn, es, gs, rng)
        ok, _ = verify_2lf(nn, es, col)
        if ok:
            return True
        degs = graph_degrees(nn, es)
        v2_set = {v for v in range(nn) if degs[v] == 2}
        cycs = find_all_mono_cycles(nn, es, col)
        assert cycs, "verify_2lf failed yet find_all_mono_cycles empty"
        for _, cyc_edges in cycs:
            c_verts = set()
            for ei in cyc_edges:
                u, v = es[ei]
                c_verts.add(u)
                c_verts.add(v)
            tv2 = bool(c_verts & v2_set)
            tun = bool(c_verts & unsplit_set)
            if tv2:
                cyc_cls["touches_v2"] += 1
            elif tun:
                cyc_cls["touches_unsplit_R_only"] += 1
            else:
                cyc_cls["pure_R_clean_cycle"] += 1
                raise AssertionError("THEOREM VIOLATED: pure-R cycle avoiding unsplit_set detected!")
        return False

    for grp, nm, nn, es, orig_gs, final_gs, unsplit_seq in gsplit_records:
        # Original 64 with 0 pure-R odd comps
        if not any(c["is_odd"] and c["is_pure_R"] for c in orig_gs["comps"]):
            for c in orig_gs["comps"]:
                if c["is_odd"]:
                    orig64_odd_v2_hist[str(len(c["v2_nodes"]))] += 1
            if _classify_trial1(nn, es, orig_gs, set(), orig64_cyc_cls):
                orig64_1st_ok += 1
            else:
                orig64_1st_fail += 1

        # Post-unsplit 92
        for c in final_gs["comps"]:
            if c["is_odd"]:
                unsplit92_odd_v2_hist[str(len(c["v2_nodes"]))] += 1
        if _classify_trial1(nn, es, final_gs, set(unsplit_seq), unsplit92_cyc_cls):
            unsplit92_1st_ok += 1
        else:
            unsplit92_1st_fail += 1

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "orig_64_zero_pure_R_odd": {
            "graphs": orig64_1st_ok + orig64_1st_fail,
            "first_trial_2lf_ok": orig64_1st_ok,
            "first_trial_2lf_fail": orig64_1st_fail,
            "cycle_anatomy": dict(orig64_cyc_cls),
            "odd_comp_v2_count_hist": dict(orig64_odd_v2_hist),
        },
        "unsplit_92": {
            "graphs": unsplit92_1st_ok + unsplit92_1st_fail,
            "first_trial_2lf_ok": unsplit92_1st_ok,
            "first_trial_2lf_fail": unsplit92_1st_fail,
            "cycle_anatomy": dict(unsplit92_cyc_cls),
            "odd_comp_v2_count_hist": dict(unsplit92_odd_v2_hist),
        },
    }


def main():
    t0 = time.monotonic()
    rng = random.Random(SEED)
    bench, barriers, v2ind_suite, survivors_exact = load_phase20_suites()

    p21a, gsplit_records = run_part21a(rng, v2ind_suite, survivors_exact)
    p21b = run_part21b(rng, bench, barriers, survivors_exact)
    p21c = run_part21c(rng, bench, survivors_exact)
    p21d = run_part21d(rng, gsplit_records)

    report = {
        "seed": SEED,
        "total_runtime_sec": round(time.monotonic() - t0, 3),
        "part21a_gsplit_unsplit_and_subclasses": p21a,
        "part21b_v2eq3_existsmono_and_conflict_cliff": p21b,
        "part21c_corrected_overlap_and_survivor_bichrom": p21c,
        "part21d_euler_cycle_anatomy_and_v2_dist": p21d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    print(f"Phase 21 COMPLETE in {report['total_runtime_sec']}s -> {OUT_PATH}")
    print("Part 21A Coverage:", p21a["nono6202_subclass_coverage"])
    print("Part 21A Peel50:", p21a["random_peel_orders_on_28_pure_R_odd"])
    print("Part 21A Unsplit:", p21a["gsplit_unsplit_92"])
    print("Part 21B |V2|=3 SignBi2:", p21b["v2_eq_3_exhaustive_sign_bi2"])
    print("Part 21B ExistsMonoAtOne:", p21b["exists_mono_at_one"])
    print("Part 21B Conflict Cliff:", {k: (v["sat"], v["queries"], v["unsat_dual"]) for k, v in p21b["conflict_graph_not_both_mono_cliff"].items()})
    print("Part 21C Corrected Overlap:", p21c["corrected_twinc4_overlap"], p21c["survivor_g12_bichrom_at_pw"])
    print("Part 21D Anatomy:", p21d["orig_64_zero_pure_R_odd"], p21d["unsplit_92"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
