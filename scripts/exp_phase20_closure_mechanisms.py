#!/usr/bin/env python3
"""
Phase 20 Empirical Closure Mechanisms, G_split Eulerian Test, Multi-Pair Invariants,
and Long-Distance Gap S1/S2 Repair for arXiv:2007.06066:

  Part 20A: V_2-independent 2-degenerate {2,4}-regular barrier families (V2Ind_B15,
            V2Ind_TwoBlock24, V2Ind_ArmStar_3, V2Ind_ArmStar_4, plus 2-vertex-connected
            kappa >= 2 barriers), exact R_two_deg2_per_cycle coverage audit across all
            V_2-independent graphs & all 19 IsMinEvenDeg24CE survivors, and generalized
            G_split (d^-(x) = 2 split into x^-, x^+) Eulerian & Strict tests.
  Part 20B: Self-inductive multi-pair invariant screen:
            EvenDeg24SignBi2Prop (exhaustive on G_9 & V2Ind_B15, stressed on G_30, G_40,
            barriers, and all 19 survivors), TwoPairNotBothMono, MaxDisjointPairNotBothMono,
            Diag+NotBothMono, TwoDiag, and ForbidBi(v*).
  Part 20C: Long-distance GapS2 & GapS1 single-trail repair and exact min edge Hamming
            distance (up to max_k = 12) on g82_tube(5,7,10), tube_k22(5,8,12), G_30, G_40,
            Part 20A barriers, and all 19 IsMinEvenDeg24CE survivors' exact G_12 Twin-C4 pairs.
  Part 20D: Pivot-overlap inductive closure audit ({x,y} cap {v1,v2} != empty) across 50
            Non-Twin pivots and 50 Twin-C4 pivots.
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
from exp_phase16_alt_trail_and_even24_closure import (  # noqa: E402
    build_g82_tube,
    build_tube_k22,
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
    add_deg2_type_clause,
    assert_even24_connected,
    build_phase18_connected_benchmark,
    deg2_type_label,
    is_connected_graph,
    is_deg2_bichrom,
    solve_with_clauses,
)
from exp_phase19_g9_parity_and_closure_search import (  # noqa: E402
    _build_gaps1_clauses,
    _check_gaps1,
    _test_exact_min_mono_v2,
    build_g9,
    build_g15_c5,
    build_g16_two_g9,
    build_k_arm_star,
    min_edge_hamming_distance,
)

SEED = 202620066
ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PHASE17_JSON = os.path.join(ROOT_DIR, "data", "exp_phase17_sign_i2_and_mince_closure.json")
OUT_PATH = os.path.join(ROOT_DIR, "data", "exp_phase20_closure_mechanisms.json")


# ---------------------------------------------------------------------------
# Graph Utilities, Connectivity, V_2-Independence & Barrier Constructors
# ---------------------------------------------------------------------------


def is_v2_independent(n: int, edges: list[tuple[int, int]]) -> bool:
    degs = graph_degrees(n, edges)
    for u, v in edges:
        if degs[u] == 2 and degs[v] == 2:
            return False
    return True


def is_2_vertex_connected(n: int, edges: list[tuple[int, int]]) -> bool:
    if n <= 2:
        return False
    if not is_connected_graph(n, edges):
        return False
    for cut in range(n):
        nn, nes, _ = delete_verts_relabel(n, edges, {cut})
        if not is_connected_graph(nn, nes):
            return False
    return True


def shortest_path_dist(n: int, edges: list[tuple[int, int]], src: int, dst: int) -> int:
    if src == dst:
        return 0
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    dist = [-1] * n
    dist[src] = 0
    q = deque([src])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if dist[w] == -1:
                dist[w] = dist[u] + 1
                if w == dst:
                    return dist[w]
                q.append(w)
    return -1


def has_cycle_subgraph(verts: set[int], edges: list[tuple[int, int]]) -> bool:
    adj = {v: [] for v in verts}
    for u, v in edges:
        if u in verts and v in verts:
            adj[u].append(v)
            adj[v].append(u)
    seen = set()
    for s in verts:
        if s in seen:
            continue
        q = deque([(s, -1)])
        seen.add(s)
        while q:
            u, p = q.popleft()
            for w in adj[u]:
                if w == p:
                    continue
                if w in seen:
                    return True
                seen.add(w)
                q.append((w, u))
    return False


def check_r_two_deg2_per_cycle(n: int, edges: list[tuple[int, int]]) -> dict:
    """
    Exact check of NONO6202's condition on R = G[V_4]:
    Every cycle of R contains at least 2 vertices of degree 2 in R iff
      (i) R - S is acyclic, AND
      (ii) for every v in S, R - (S \\ {v}) is acyclic,
    where S = {w in V_4 : deg_R(w) == 2}.
    """
    degs = graph_degrees(n, edges)
    v4 = {v for v in range(n) if degs[v] == 4}
    r_edges = [(u, v) for u, v in edges if u in v4 and v in v4]
    r_deg = {v: 0 for v in v4}
    for u, v in r_edges:
        r_deg[u] += 1
        r_deg[v] += 1
    s_set = {v for v, d in r_deg.items() if d == 2}
    r_has_cycle = has_cycle_subgraph(v4, r_edges)
    if not r_has_cycle:
        return {
            "r_has_cycle": False,
            "r_minus_s_acyclic": True,
            "two_deg2_per_cycle": True,
            "s_size": len(s_set),
        }
    r_minus_s_acyclic = not has_cycle_subgraph(v4 - s_set, r_edges)
    if not r_minus_s_acyclic:
        return {
            "r_has_cycle": True,
            "r_minus_s_acyclic": False,
            "two_deg2_per_cycle": False,
            "s_size": len(s_set),
        }
    for v in s_set:
        if has_cycle_subgraph((v4 - s_set) | {v}, r_edges):
            return {
                "r_has_cycle": True,
                "r_minus_s_acyclic": True,
                "two_deg2_per_cycle": False,
                "s_size": len(s_set),
            }
    return {
        "r_has_cycle": True,
        "r_minus_s_acyclic": True,
        "two_deg2_per_cycle": True,
        "s_size": len(s_set),
    }


def _attach_k23e_at_hub(es: list[tuple[int, int]], hub: int, cur: int) -> int:
    """Attach a 4-vertex K_{2,3}+e gadget {y1,y2,a,b} at `hub` (consuming 2 deg at hub)."""
    y1, y2, a, b = cur, cur + 1, cur + 2, cur + 3
    es.extend([
        (hub, y1), (hub, y2),
        (y1, y2),
        (y1, a), (y2, a),
        (y1, b), (y2, b),
    ])
    return cur + 4


def build_v2ind_b15() -> tuple[str, int, list[tuple[int, int]]]:
    """K_3 hubs {0,1,2} with three K_{2,3}+e V_2-independent blocks (n=15, |V2|=6)."""
    es = [(0, 1), (1, 2), (0, 2)]
    cur = 3
    for h in (0, 1, 2):
        cur = _attach_k23e_at_hub(es, h, cur)
    es = normalize_edges(es)
    assert_even24_connected(cur, es, "V2Ind_B15")
    assert is_v2_independent(cur, es)
    return "V2Ind_B15", cur, es


def build_v2ind_two_block24() -> tuple[str, int, list[tuple[int, int]]]:
    """Bridge two V2Ind_B15-style K_3 blocks via a Twin-C4 (n=24, |V2|=10, V2-independent)."""
    es = [
        (0, 1), (1, 2), (0, 2),
        (2, 3), (2, 4), (7, 3), (7, 4),
        (5, 6), (6, 7), (5, 7),
    ]
    cur = 8
    for h in (0, 1, 5, 6):
        cur = _attach_k23e_at_hub(es, h, cur)
    es = normalize_edges(es)
    assert_even24_connected(cur, es, "V2Ind_TwoBlock24")
    assert is_v2_independent(cur, es)
    return "V2Ind_TwoBlock24", cur, es


def build_v2ind_arm_star(k_arms: int, name: str) -> tuple[str, int, list[tuple[int, int]]]:
    """Replace K_3 pendants in build_k_arm_star with K_{2,3}+e so V_2 is 100% independent."""
    es = [(i, (i + 1) % k_arms) for i in range(k_arms)]
    cur = k_arms
    for i in range(k_arms):
        b0, b1 = cur, cur + 1
        t0, t1, t2 = cur + 2, cur + 3, cur + 4
        es.extend([
            (i, b0), (i, b1), (t2, b0), (t2, b1),
            (t0, t1), (t1, t2), (t0, t2),
        ])
        cur += 5
        cur = _attach_k23e_at_hub(es, t0, cur)
        cur = _attach_k23e_at_hub(es, t1, cur)
    es = normalize_edges(es)
    assert_even24_connected(cur, es, name)
    assert is_v2_independent(cur, es)
    return name, cur, es


def build_v2ind_2conn_diamond_ring(q: int, name: str) -> tuple[str, int, list[tuple[int, int]]]:
    """
    2-vertex-connected (kappa >= 2) V_2-independent 2-degenerate {2,4}-regular ring:
    q copies of 5-vertex K_{2,3}+e-minus-edge blocks wired in a 2-edge-wide circle plus
    alternating K_4-e parity bridges. Explicitly verifies 2-connectivity & 2-degeneracy.
    """
    # Take q hubs h_0..h_{q-1} in a cycle? Better: use two parallel rings of degree-4 hubs + K_4-e rungs
    # Specifically: each block i in 0..q-1 has K_3={a_i,b_i,c_i}? Let's build q blocks of (K_4-e + V2Ind):
    # Actually simplest kappa>=2 construction with V2 independent & odd-parity switches:
    # Take a ladder of q blocks where block i has left pair (L0, L1) and right pair (R0, R1):
    # Wait: take 2-vertex-connected base C_{2q}: on hubs (u_i, v_i) i=0..q-1:
    # edges u_i - u_{i+1}, v_i - v_{i+1}, plus K_4-e bridge (u_i -- zL_i, zR_i -- v_i),
    # and attach TWO V2Ind gadgets between (u_i, v_{i+1})? No, avoid cut vertices!
    # In block i: use K_4-e bridge between u_i and v_i, AND replace one K_{2,3}+e edge by cross-links!
    # Let's build: vertices u_i, v_i for i=0..q-1, plus gadget verts x_i, y_i, s_i, t_i, a_i, b_i:
    # u_i connects to (u_{i+1}), (x_i), (y_i), (u_{i-1}) -> deg(u_i)=4? That leaves v_i unconnected to u_{i+1}.
    # Better: attach a 4-vertex K_4-e bridge D_i=(p_i, q_i, c_i, d_i) across (u_i, v_i), AND another K_4-e D'_i
    # across (u_i, v_{i+1})? Wait: check degs of (u_i, v_i):
    #   u_i connects to: u_{i-1}, u_{i+1}, p_i (in D_i), p'_i (in D'_i) -> deg 4!
    #   v_i connects to: v_{i-1}, v_{i+1}, q_i (in D_i), q'_{i-1} (in D'_{i-1}) -> deg 4!
    # Check 2-degeneracy: all c_i, d_i, c'_i, d'_i have deg 2 -> delete them -> p_i, q_i have deg 2 -> delete them ->
    # leaves u_i, v_i only forming 2 disjoint cycles C_q -> 2-degenerate!!
    es = []
    # indices: 0..2q-1 are u_i=2i, v_i=2i+1; then each i gets D_i (4 verts) and D'_i (4 verts): 10*q verts total!
    # Plus for min_mono_v2 >= 2 in a 2-connected graph: wait, let's check both ring AND a 2-connected 15-vert/26-vert block!
    for i in range(q):
        ni = (i + 1) % q
        ui, vi = 2 * i, 2 * i + 1
        uni, vni = 2 * ni, 2 * ni + 1
        es.extend([(ui, uni), (vi, vni)])
        base = 2 * q + 8 * i
        p, r, c, d = base, base + 1, base + 2, base + 3
        es.extend([(ui, p), (vi, r), (p, r), (p, c), (p, d), (r, c), (r, d)])
        p2, r2, c2, d2 = base + 4, base + 5, base + 6, base + 7
        es.extend([(ui, p2), (vni, r2), (p2, r2), (p2, c2), (p2, d2), (r2, c2), (r2, d2)])
    n_tot = 10 * q
    es = normalize_edges(es)
    assert_even24_connected(n_tot, es, name)
    assert is_v2_independent(n_tot, es)
    assert is_2_vertex_connected(n_tot, es)
    return name, n_tot, es


def build_v2ind_2conn_glued_b15() -> tuple[str, int, list[tuple[int, int]]]:
    """
    2-vertex-connected 28-vertex V_2-independent {2,4}-regular graph built by taking two copies
    of V2Ind_B15, deleting one (y1, y2) edge in each of the 3 blocks of copy A & copy B,
    and bridging A <-> B along those 3 pairs with alternating bridges.
    """
    _, n15, e15 = build_v2ind_b15()
    # In V2Ind_B15, block h in {0,1,2} has y1=3+4h, y2=4+4h, a=5+4h, b=6+4h, edge (3+4h, 4+4h).
    es = list(e15) + [(u + n15, v + n15) for u, v in e15]
    for h in (0, 1, 2):
        y1, y2 = 3 + 4 * h, 4 + 4 * h
        es.remove((y1, y2))
        es.remove((y1 + n15, y2 + n15))
        # Bridge across copies via two edges: makes G 2-vertex-connected!
        es.extend([(y1, y1 + n15), (y2, y2 + n15)])
    es = normalize_edges(es)
    n_tot = 2 * n15
    assert_even24_connected(n_tot, es, "V2Ind_2Conn_GluedB15")
    assert is_v2_independent(n_tot, es)
    assert is_2_vertex_connected(n_tot, es)
    return "V2Ind_2Conn_GluedB15", n_tot, es


def build_v2ind_2conn_odd_defect_chain(k_blocks: int, name: str) -> tuple[str, int, list[tuple[int, int]]]:
    """
    2-vertex-connected V_2-independent 2-degenerate {2,4}-regular ring of 2*k_blocks
    7-vertex parity-odd blocks (deg 3 ports p,q? Wait: 2 ports each side via 4-edge cut or
    taking V2Ind_B15 where hub 2 connects cleanly: replace hub 2's gadget with 2 bridges
    into a K_4-e parity gadget? Let's test k copies of B_15 with 2*k bridges replaced!).
    Actually: build a 2-connected ring where block i (i=0..k-1) is a 15-vert double-K3+K_{2,3}
    core joined by 2 vertex-disjoint edges to block i+1.
    """
    # Take k copies of modified V2Ind_B15 (each block has 0,1,2 hubs):
    # Wait: remove (0,1) edge? Only gives 1 port at 0 and 1 at 1 (bridge!).
    # Instead remove (y1_0, y2_0) in block i AND connect y1_{0,i} -- y1_{2, i-1}, y2_{0,i} -- y2_{2, i-1}!
    # Check: each block i keeps hub 0, 1, 2 in K_3; y1_{0,i}, y2_{0,i} connect to right of prev block!
    _, n15, e15 = build_v2ind_b15()
    es = []
    for i in range(k_blocks):
        off = i * n15
        block_e = [(u + off, v + off) for u, v in e15]
        block_e.remove((3 + off, 4 + off))      # hub 0's (y1_0, y2_0)
        block_e.remove((7 + off, 8 + off))      # hub 1's (y1_1, y2_1)
        block_e.remove((11 + off, 12 + off))    # hub 2's (y1_2, y2_2)
        es.extend(block_e)
    for i in range(k_blocks):
        ni = (i + 1) % k_blocks
        o1, o2 = i * n15, ni * n15
        es.extend([(11 + o1, 3 + o2), (12 + o1, 4 + o2), (7 + o1, 8 + o2)])
    n_tot = k_blocks * n15
    es = normalize_edges(es)
    assert_even24_connected(n_tot, es, name)
    assert is_v2_independent(n_tot, es)
    assert is_2_vertex_connected(n_tot, es)
    return name, n_tot, es


def find_small_2conn_v2ind_barriers(rng: random.Random) -> list[tuple[str, int, list[tuple[int, int]]]]:
    """
    Deterministic quick search (~150 trials) for any compact 2-vertex-connected V_2-independent
    {2,4}-regular 2-degenerate graph with min_mono_v2 >= 2 (e.g. combining small blocks or odd-hub cycles).
    """
    # Also test a direct 2-connected gadget: take 3 hubs {0,1,2} of a K_3; connect each hub h to
    # {y1_h, y2_h} where y1_0-y1_1, y2_1-y2_2, ...? Let's test k=2,3 of 2conn_glued variants + twin-C4 ring.
    found = []
    # Variant 1: 3-block K_3 of (K_{2,3}+e) where instead of (y1_h, y2_h), a K_4-e or cross-edges connect h=0,1,2:
    # Actually test inserting a K_4-e on ONLY 1 of the two cross-links or connecting 3 V2Ind_B15s in a 2-connected K_3!
    # Wait: what if we take V2Ind_B15 (cut vertices 0,1,2), split nothing, JUST add a K_4-e bridge between
    # y1_0 and y1_1? Still deg 5 unless we delete (y1_0, a_0)? No.
    # Replace one V_2 vertex a_h's connection: no, in B_h={y1_h,y2_h,a_h,b_h}, deleting b_h drops y1_h, y2_h to deg 3,
    # freeing ONE edge per y1_h, y2_h -> total 6 free edges on {y1_0,y2_0,y1_1,y2_1,y1_2,y2_2} while preserving a_h in V_2!
    # Pair those 6 free edges across the 3 blocks (creating 3 blocks of {y1,y2,a} connected in a 2-connected ring)!
    # Check: each {y1_h, y2_h, a_h} is K_3 (so a_h in V_2 is independent from a_{h'}!), wait: n_2(B_h)=1 (ODD)!
    #Wait: let's test BOTH odd and paired versions!
    # Version A (15 verts? 3 hubs + 3*(3 verts) = 12 verts!): hubs 0,1,2 in K_3; y1_h, y2_h, a_h; edges (h,y1_h),(h,y2_h),(y1_h,y2_h),(y1_h,a_h),(y2_h,a_h) + (y1_0,y1_1),(y2_1,y2_2),(y1_2,y2_0)... wait remaining free stubs: 6 stubs {y1_0,y2_0,y1_1,y2_1,y1_2,y2_2}: cycle y1_0-y2_1, y1_1-y2_2, y1_2-y2_0 -> EVERY vertex has deg 4 except a_0,a_1,a_2 (|V2|=3 ODD!!)!
    # Check if V2={a_0,a_1,a_2} independent (yes), 2-degenerate (delete a_h -> deg(y1_h,y2_h)=3? wait y1_0 connects to 0, y2_0, y2_1 (3) -> NOT 2-deg!).
    # Wait: to be 2-degenerate, need 1 extra V_2 on some edges OR subdivide one ring edge -> still 2-connected!
    # Better: just use a tiny constructive 2-connected V_2-ind builder (`add V_2-ind K_4-e or V_4 ears`) + SAT min_mono_v2 >= 2!
    # Actually let's test building 2-connected {2,4}-regular 2-degenerate graphs by:
    # Start with a 2-connected R_base of max deg <= 4 where every cycle has >= 1 deg<=3 vertex, lift pairs?
    # Look! Take q_1=3 hubs {0,1,2} in K_3? If we split each K_3 edge?
    # Check `V2Ind_2Conn_TripleRing` (connect 3 V2Ind_B15s in a ring as in glued/odd_defect_chain above): ALREADY 2-connected!
    # Also test: take 2-degenerate bipartite/non-bipartite 2-connected cubic graph (e.g. prism Y_3=K_3 x K_2, 6 verts, 9 edges),
    # pick a 2-factor / matching so remaining edges are subdivided or replaced by K_4-e -> V_2 independent!
    # Wait: Y_3 (prism on {0,1,2} and {3,4,5}): take 3 bridges (0,3),(1,4),(2,5) and attach K_4-e on (0,3),(1,4),(2,5) + K_{2,3}+e!
    # Even simpler: try 80 random 2-degenerate graphs (native + lifting) filtered by `is_2_vertex_connected` & `is_v2_independent`,
    # keeping up to 2 smallest ones with min_mono_v2 >= 2!
    cand_pool = []
    # Check if removing 2 edges from V2Ind_B15 and closing with a K_4-e bridge gives a small 2-connected barrier:
    # Specifically, take V2Ind_B15 (15 verts); replace ONLY ONE K_{2,3}+e (hub 2) or take TwinC4+B15:
    for trials in range(120):
        # Generate random 2-degenerate {2,4}-regular graphs via native builder + random local edge splits
        n0 = 12 + 2 * (trials % 8)
        nn, es = gen_native_even24_graph(n0, rng)
        if not is_v2_independent(nn, es):
            # Subdivide every V_2-V_2 edge by connecting? No, subdividing V_2-V_2 creates V_2-V_2;
            # instead filter native/lifted graphs where V_2 is already independent!
            continue
        if is_2_vertex_connected(nn, es) and is_2_degenerate(nn, es)[0] and set(graph_degrees(nn, es)) == {2, 4}:
            cand_pool.append((f"rand_2conn_v2ind_{trials}", nn, es))
    # Sort smallest first and check first 12 for min_mono_v2 >= 2
    cand_pool.sort(key=lambda x: (x[1], len(x[2])))
    seen = set()
    for nm, nn, es in cand_pool:
        key = (nn, tuple(es))
        if key in seen:
            continue
        seen.add(key)
        res = _test_exact_min_mono_v2(nn, es, 2)
        if res["min_mono_v2"] is None or res["min_mono_v2"] >= 2:
            found.append((nm, nn, es))
            if len(found) >= 2:
                break
        if len(seen) >= 15:
            break
    return found


# ---------------------------------------------------------------------------
# Generalized G_split Construction & Tests
# ---------------------------------------------------------------------------


def build_gsplit(n: int, edges: list[tuple[int, int]]) -> dict:
    """
    For a V_2-independent 2-degenerate {2,4}-regular graph G:
    Compute a 2-degeneracy peeling order of R = G[V_4].
    For each x in V_4 with forward (into later peeled vertices) R-degree d^-(x) = 2,
    split x into x^- (the 2 edges E^-(x)) and x^+ (the 2 remaining edges of x in G).
    Build G_split on vertex set (V_2 union unsplit V_4 union {x^-, x^+}) preserving exact edges.
    """
    degs = graph_degrees(n, edges)
    v2s = [v for v in range(n) if degs[v] == 2]
    v4s = [v for v in range(n) if degs[v] == 4]
    v4_set = set(v4s)
    r_edges = [(ei, u, v) for ei, (u, v) in enumerate(edges) if u in v4_set and v in v4_set]
    ok_r, peel_r = is_2_degenerate(len(v4s), [(v4s.index(u), v4s.index(v)) for _, u, v in r_edges])
    assert ok_r, "R = G[V_4] must be 2-degenerate!"
    pos_r = {v4s[idx]: pos for pos, idx in enumerate(peel_r)}

    e_minus_by_v4: dict[int, list[int]] = {v: [] for v in v4s}
    for ei, (u, v) in enumerate(edges):
        if u in v4_set and v in v4_set:
            if pos_r[u] < pos_r[v]:
                e_minus_by_v4[u].append(ei)
            else:
                e_minus_by_v4[v].append(ei)

    split_nodes = []
    # Map each half-edge (edge_idx, orig_vertex) -> split_vertex_id
    adj_orig = adj_list(n, edges)
    vert_map: dict[tuple[int, int], int] = {}
    split_roles: dict[int, tuple[str, int]] = {}
    split_pairs: list[tuple[int, int, int]] = []  # (orig_x, x_minus_id, x_plus_id)
    nxt = 0

    for v in v2s:
        vid = nxt
        nxt += 1
        split_roles[vid] = ("V2", v)
        for _, ei in adj_orig[v]:
            vert_map[(ei, v)] = vid

    for x in v4s:
        em = set(e_minus_by_v4[x])
        assert len(em) <= 2, f"peeling violated d^-(x)={len(em)} <= 2 at {x}"
        if len(em) == 2:
            xm, xp = nxt, nxt + 1
            nxt += 2
            split_roles[xm] = ("x_minus", x)
            split_roles[xp] = ("x_plus", x)
            split_pairs.append((x, xm, xp))
            for _, ei in adj_orig[x]:
                vert_map[(ei, x)] = xm if ei in em else xp
        else:
            xid = nxt
            nxt += 1
            split_roles[xid] = (f"V4_dminus_{len(em)}", x)
            for _, ei in adj_orig[x]:
                vert_map[(ei, x)] = xid

    n_split = nxt
    split_adj = [[] for _ in range(n_split)]
    for ei, (u, v) in enumerate(edges):
        su = vert_map[(ei, u)]
        sv = vert_map[(ei, v)]
        split_adj[su].append((sv, ei))
        split_adj[sv].append((su, ei))

    # Connected components of G_split
    vis = [False] * n_split
    comps = []
    for s in range(n_split):
        if vis[s]:
            continue
        q = deque([s])
        vis[s] = True
        c_verts = []
        c_edges = set()
        while q:
            u = q.popleft()
            c_verts.append(u)
            for w, ei in split_adj[u]:
                c_edges.add(ei)
                if not vis[w]:
                    vis[w] = True
                    q.append(w)
        v2_in_c = [v for v in c_verts if split_roles[v][0] == "V2"]
        comps.append({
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
        "e_minus_by_v4": e_minus_by_v4,
        "split_pairs": split_pairs,
        "n_split": n_split,
        "split_roles": split_roles,
        "split_adj": split_adj,
        "comps": comps,
    }


def add_gsplit_strict_clauses(S: IncrementalTwoLF, gsplit: dict, act: int):
    """
    Enforce x^- bichromatic AND x^+ bichromatic on every split x in V_4
    (meaning E^-(x) has 1 Red and 1 Blue edge).
    """
    for x, xm, xp in gsplit["split_pairs"]:
        e_minus = gsplit["e_minus_by_v4"][x]
        assert len(e_minus) == 2
        a, b = e_minus[0] + 1, e_minus[1] + 1
        S.solver.add_clause([-act, a, b])
        S.solver.add_clause([-act, -a, -b])


def check_gsplit_strict(edges: list[tuple[int, int]], gsplit: dict, col: list[int]) -> bool:
    for x, _, _ in gsplit["split_pairs"]:
        e0, e1 = gsplit["e_minus_by_v4"][x]
        if col[e0] == col[e1]:
            return False
    return True


def try_gsplit_euler_constructive(
    n: int,
    edges: list[tuple[int, int]],
    gsplit: dict,
    rng: random.Random,
    trials: int = 50,
) -> bool:
    """
    Direct polynomial-time Euler-circuit heuristic on G_split when G_split has NO pure-R
    odd components: decompose each component K into an Eulerian circuit (choosing a random
    deg-2 vertex in V_2 cap K as defect endpoint when |E(K)| is odd, or random pairing at
    unsplit deg-4 vertices), alternate colors, and verify with verify_2lf.
    """
    if any(c["is_odd"] and c["is_pure_R"] for c in gsplit["comps"]):
        return False

    split_adj = gsplit["split_adj"]
    m = len(edges)
    for _ in range(trials):
        col = [-1] * m
        ok_all = True
        for comp in gsplit["comps"]:
            c_edges = comp["edges"]
            if not c_edges:
                continue
            # Build local edge list for Euler tour
            edge_used = set()
            local_adj: dict[int, list[tuple[int, int]]] = {}
            for u in comp["verts"]:
                lst = list(split_adj[u])
                rng.shuffle(lst)
                local_adj[u] = lst

            if comp["is_odd"]:
                start_v = rng.choice(comp["v2_nodes"])
            else:
                start_v = comp["verts"][0]

            # Hierholzer Euler circuit from start_v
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
            if len(tour_edges) != len(c_edges):
                ok_all = False
                break
            tour_edges.reverse()
            c0 = rng.randrange(2)
            for idx_t, ei in enumerate(tour_edges):
                col[ei] = (c0 + idx_t) & 1
        if ok_all and all(c in (0, 1) for c in col) and verify_2lf(n, edges, col)[0]:
            return True
    return False


def run_part20a(rng: random.Random, bench) -> dict:
    t0 = time.monotonic()

    # 1. Construct & verify V2-independent barrier families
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
    for nm, nn, es in find_small_2conn_v2ind_barriers(rng):
        barriers.append((nm, nn, es))

    barrier_summary = {}
    for nm, nn, es in barriers:
        min_res = _test_exact_min_mono_v2(nn, es, 4)
        r_cov = check_r_two_deg2_per_cycle(nn, es)
        barrier_summary[nm] = {
            "n": nn,
            "m": len(es),
            "v2_count": min_res["v2_count"],
            "v2_indep": is_v2_independent(nn, es),
            "kappa_ge_2": is_2_vertex_connected(nn, es),
            "min_mono_v2": min_res["min_mono_v2"],
            "bounds": {k: v["sat"] for k, v in min_res["bounds"].items()},
            "r_two_deg2_per_cycle": r_cov["two_deg2_per_cycle"],
            "r_minus_s_acyclic": r_cov["r_minus_s_acyclic"],
        }

    # 2. Collect ALL 19 IsMinEvenDeg24CE survivors (exact Phase 19C pool) + all V2-independent benchmark graphs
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

    # Ensure all 19 IsMinEvenDeg24CE survivors from Phase 19C pool are included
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

    # 3. Audit R_two_deg2_per_cycle + Generalized G_split on EVERY graph in v2ind_suite
    r_cov_pass = 0
    r_cov_fail = 0
    r_cov_fail_examples = []
    surv_r_cov_pass = 0
    surv_r_cov_fail = 0

    gsplit_comp_stats = Counter()
    gsplit_strict_q = gsplit_strict_sat = gsplit_strict_unsat = 0
    gsplit_strict_first_ce = None
    gsplit_sign_q = gsplit_sign_sat = gsplit_sign_unsat = 0
    gsplit_sign_first_ce = None
    euler_construct_ok = 0

    for grp, nm, nn, es in v2ind_suite:
        rc = check_r_two_deg2_per_cycle(nn, es)
        if rc["two_deg2_per_cycle"]:
            r_cov_pass += 1
        else:
            r_cov_fail += 1
            if len(r_cov_fail_examples) < 8:
                r_cov_fail_examples.append({"name": nm, "group": grp, "n": nn, "m": len(es), **rc})

        gs = build_gsplit(nn, es)
        num_odd = sum(1 for c in gs["comps"] if c["is_odd"])
        num_pure_r_odd = sum(1 for c in gs["comps"] if c["is_odd"] and c["is_pure_R"])
        gsplit_comp_stats["total_graphs"] += 1
        if num_odd > 0:
            gsplit_comp_stats["has_odd_comp"] += 1
        if num_pure_r_odd > 0:
            gsplit_comp_stats["has_pure_R_odd_comp"] += 1
        gsplit_comp_stats["max_odd_comps"] = max(gsplit_comp_stats["max_odd_comps"], num_odd)
        gsplit_comp_stats["max_pure_R_odd_comps"] = max(gsplit_comp_stats["max_pure_R_odd_comps"], num_pure_r_odd)

        if try_gsplit_euler_constructive(nn, es, gs, rng, trials=40):
            euler_construct_ok += 1

        gsplit_strict_q += 1
        ok_st, _, _ = solve_with_clauses(
            nn,
            es,
            lambda S, act, gs=gs: add_gsplit_strict_clauses(S, gs, act),
            lambda col, es=es, gs=gs: check_gsplit_strict(es, gs, col),
        )
        if ok_st:
            gsplit_strict_sat += 1
        else:
            gsplit_strict_unsat += 1
            if gsplit_strict_first_ce is None or (nn, len(es)) < (gsplit_strict_first_ce["n"], gsplit_strict_first_ce["m"]):
                gsplit_strict_first_ce = {"name": nm, "group": grp, "n": nn, "m": len(es), "pure_R_odd": num_pure_r_odd}

        v2s = gs["v2s"]
        for _ in range(5):
            sig = {v: rng.randrange(2) for v in v2s}
            gsplit_sign_q += 1
            ok_ss, _, _ = solve_sign_no_mono(
                nn,
                es,
                sig,
                extra_fn=lambda S, act, gs=gs: add_gsplit_strict_clauses(S, gs, act),
            )
            if ok_ss:
                gsplit_sign_sat += 1
            else:
                gsplit_sign_unsat += 1
                if gsplit_sign_first_ce is None or (nn, len(es)) < (gsplit_sign_first_ce["n"], gsplit_sign_first_ce["m"]):
                    gsplit_sign_first_ce = {"name": nm, "group": grp, "n": nn, "m": len(es), "pure_R_odd": num_pure_r_odd}

    for _, _, nn, es in survivors_exact:
        if check_r_two_deg2_per_cycle(nn, es)["two_deg2_per_cycle"]:
            surv_r_cov_pass += 1
        else:
            surv_r_cov_fail += 1

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "barriers": barrier_summary,
        "v2ind_suite_total": len(v2ind_suite),
        "survivors_loaded": len(survivors_exact),
        "r_two_deg2_per_cycle_audit": {
            "total": len(v2ind_suite),
            "pass": r_cov_pass,
            "fail": r_cov_fail,
            "survivors_pass": surv_r_cov_pass,
            "survivors_fail": surv_r_cov_fail,
            "fail_examples": r_cov_fail_examples,
        },
        "gsplit_euler_and_strict": {
            "graphs": len(v2ind_suite),
            "comp_stats": dict(gsplit_comp_stats),
            "euler_constructive_ok": euler_construct_ok,
            "gsplit_strict_queries": gsplit_strict_q,
            "gsplit_strict_sat": gsplit_strict_sat,
            "gsplit_strict_unsat_dual": gsplit_strict_unsat,
            "gsplit_strict_smallest_ce": gsplit_strict_first_ce,
            "gsplit_strict_sign_queries": gsplit_sign_q,
            "gsplit_strict_sign_sat": gsplit_sign_sat,
            "gsplit_strict_sign_unsat_dual": gsplit_sign_unsat,
            "gsplit_strict_sign_smallest_ce": gsplit_sign_first_ce,
        },
    }, barriers, v2ind_suite, survivors_exact


# ---------------------------------------------------------------------------
# Part 20B: Self-Inductive Multi-Pair Invariants & EvenDeg24SignBi2Prop
# ---------------------------------------------------------------------------


def run_part20b(rng: random.Random, bench, barriers, survivors_exact) -> dict:
    t0 = time.monotonic()

    # 1. Exhaustive EvenDeg24SignBi2Prop on G_9 (all 15 pairs * 64 sigma = 960) and V2Ind_B15 (15 * 64 = 960)
    _, n9, e9 = build_g9()
    degs9 = graph_degrees(n9, e9)
    v2_g9 = [v for v in range(n9) if degs9[v] == 2]
    g9_bi2_q = g9_bi2_sat = 0
    for u, w in itertools.combinations(v2_g9, 2):
        for mask in range(1 << len(v2_g9)):
            sig = {v2_g9[i]: (mask >> i) & 1 for i in range(len(v2_g9))}
            g9_bi2_q += 1
            ok, _, _ = solve_sign_no_mono(
                n9,
                e9,
                sig,
                extra_fn=lambda S, act, u=u, w=w: (
                    S.add_bichrom_deg2_clause(u, act),
                    S.add_bichrom_deg2_clause(w, act),
                ),
            )
            if ok:
                g9_bi2_sat += 1

    _, nb15, eb15 = build_v2ind_b15()
    degsb15 = graph_degrees(nb15, eb15)
    v2_b15 = [v for v in range(nb15) if degsb15[v] == 2]
    b15_bi2_q = b15_bi2_sat = 0
    for u, w in itertools.combinations(v2_b15, 2):
        for mask in range(1 << len(v2_b15)):
            sig = {v2_b15[i]: (mask >> i) & 1 for i in range(len(v2_b15))}
            b15_bi2_q += 1
            ok, _, _ = solve_sign_no_mono(
                nb15,
                eb15,
                sig,
                extra_fn=lambda S, act, u=u, w=w: (
                    S.add_bichrom_deg2_clause(u, act),
                    S.add_bichrom_deg2_clause(w, act),
                ),
            )
            if ok:
                b15_bi2_sat += 1

    # 2. Screen 6 candidate invariants across parity anchors, barriers, survivors, and hard benchmarks
    _, n15, e15 = build_g15_c5()
    _, n16, e16 = build_g16_two_g9()
    _, n30, e30 = build_k_arm_star(3, "G_30_three_arm")
    _, n40, e40 = build_k_arm_star(4, "G_40_four_arm")

    suite = [
        ("parity_anchor", "G_9", n9, e9),
        ("parity_anchor", "G_15_C5", n15, e15),
        ("parity_anchor", "G_16_two_G9", n16, e16),
        ("parity_anchor", "G_30_three_arm", n30, e30),
        ("parity_anchor", "G_40_four_arm", n40, e40),
    ] + [("v2ind_barrier", nm, nn, es) for nm, nn, es in barriers] + [
        (grp, nm, nn, es) for grp, nm, nn, es in survivors_exact
    ]

    seen_s = {(nn, tuple(es)) for _, _, nn, es in suite}
    added_bench = 0
    for grp, nm, nn, es in bench:
        if added_bench >= 20:
            break
        k = (nn, tuple(es))
        if k not in seen_s and grp in ("tight_v2", "cycles_and_pendants", "stacked_twinc4", "native_even24"):
            seen_s.add(k)
            suite.append((grp, nm, nn, es))
            added_bench += 1

    candidates = [
        "EvenDeg24SignBi2Prop",
        "SignNoMono_plus_TwoPairNotBothMono",
        "SignNoMono_plus_MaxDisjointPairNotBothMono",
        "SignNoMono_plus_Diag_and_NotBothMono",
        "SignNoMono_plus_TwoDiag",
        "SignNoMono_plus_ForbidBi_single",
    ]
    res_map = {
        cname: {"queries": 0, "sat": 0, "unsat_dual": 0, "smallest_ce": None}
        for cname in candidates
    }

    for grp, nm, nn, es in suite:
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        if len(v2s) < 2:
            continue
        adj = adj_list(nn, es)
        n_trials = 6 if grp in ("parity_anchor", "v2ind_barrier", "mince_survivor", "native_even24") else 4
        if len(survivors_exact) and (nn, tuple(es)) in {(s[2], tuple(s[3])) for s in survivors_exact}:
            n_trials = 8

        for t_idx in range(n_trials):
            v2_shuf = list(v2s)
            rng.shuffle(v2_shuf)
            u1, w1 = v2_shuf[0], v2_shuf[1]
            sig = {v: rng.randrange(2) for v in v2s}

            # (1) EvenDeg24SignBi2Prop
            r = res_map["EvenDeg24SignBi2Prop"]
            r["queries"] += 1
            ok, _, _ = solve_sign_no_mono(
                nn,
                es,
                sig,
                extra_fn=lambda S, act, u1=u1, w1=w1: (
                    S.add_bichrom_deg2_clause(u1, act),
                    S.add_bichrom_deg2_clause(w1, act),
                ),
            )
            if ok:
                r["sat"] += 1
            else:
                r["unsat_dual"] += 1
                if r["smallest_ce"] is None or (nn, len(es)) < (r["smallest_ce"]["n"], r["smallest_ce"]["m"]):
                    r["smallest_ce"] = {"name": nm, "group": grp, "n": nn, "m": len(es), "u": u1, "w": w1}

            # (6) SignNoMono + ForbidBi(v*) (v* forced mono opp2(sig[v*]))
            r = res_map["SignNoMono_plus_ForbidBi_single"]
            r["queries"] += 1
            forbid_col = 1 - sig[u1]

            def _build_fbi(S: IncrementalTwoLF, act: int, u1=u1, sig=sig, fc=forbid_col):
                add_sign_no_mono(S, sig, act)
                add_deg2_type_clause(S, u1, f"mono_{fc}", act)

            ok, _, _ = solve_with_clauses(
                nn,
                es,
                _build_fbi,
                lambda col, nn=nn, es=es, adj=adj, u1=u1, sig=sig, fc=forbid_col: (
                    check_sign_no_mono(nn, es, col, sig) and is_deg2_mono_color(adj, col, u1, fc)
                ),
            )
            if ok:
                r["sat"] += 1
            else:
                r["unsat_dual"] += 1
                if r["smallest_ce"] is None or (nn, len(es)) < (r["smallest_ce"]["n"], r["smallest_ce"]["m"]):
                    r["smallest_ce"] = {"name": nm, "group": grp, "n": nn, "m": len(es), "vstar": u1}

            if len(v2s) >= 4:
                u2, w2 = v2_shuf[2], v2_shuf[3]
                a1 = (t_idx) & 1
                a2 = (t_idx >> 1) & 1

                # (2) SignNoMono + TwoPairNotBothMono
                sig_tp = dict(sig)
                sig_tp[u1] = 1 - a1
                sig_tp[w1] = 1 - a1
                sig_tp[u2] = 1 - a2
                sig_tp[w2] = 1 - a2
                r = res_map["SignNoMono_plus_TwoPairNotBothMono"]
                r["queries"] += 1
                ok, _, _ = solve_sign_no_mono(
                    nn,
                    es,
                    sig_tp,
                    extra_fn=lambda S, act, u1=u1, w1=w1, a1=a1, u2=u2, w2=w2, a2=a2: (
                        add_not_both_mono(S, u1, w1, a1, act),
                        add_not_both_mono(S, u2, w2, a2, act),
                    ),
                )
                if ok:
                    r["sat"] += 1
                else:
                    r["unsat_dual"] += 1
                    if r["smallest_ce"] is None or (nn, len(es)) < (r["smallest_ce"]["n"], r["smallest_ce"]["m"]):
                        r["smallest_ce"] = {"name": nm, "group": grp, "n": nn, "m": len(es)}

                # (3) SignNoMono + MaxDisjointPairNotBothMono
                num_p = len(v2_shuf) // 2
                pairs_all = []
                sig_mp = dict(sig)
                for p_i in range(num_p):
                    px, py = v2_shuf[2 * p_i], v2_shuf[2 * p_i + 1]
                    pa = rng.randrange(2)
                    sig_mp[px] = 1 - pa
                    sig_mp[py] = 1 - pa
                    pairs_all.append((px, py, pa))
                r = res_map["SignNoMono_plus_MaxDisjointPairNotBothMono"]
                r["queries"] += 1
                ok, _, _ = solve_sign_no_mono(
                    nn,
                    es,
                    sig_mp,
                    extra_fn=lambda S, act, pa_list=pairs_all: [
                        add_not_both_mono(S, px, py, pa, act) for px, py, pa in pa_list
                    ],
                )
                if ok:
                    r["sat"] += 1
                else:
                    r["unsat_dual"] += 1
                    if r["smallest_ce"] is None or (nn, len(es)) < (r["smallest_ce"]["n"], r["smallest_ce"]["m"]):
                        r["smallest_ce"] = {"name": nm, "group": grp, "n": nn, "m": len(es), "num_pairs": num_p}

                # (4) SignNoMono + Diag(u1, w1) + NotBothMono(u2, w2, a2)
                sig_dn = {v: sv for v, sv in sig.items() if v not in (u1, w1)}
                sig_dn[u2] = 1 - a2
                sig_dn[w2] = 1 - a2
                r = res_map["SignNoMono_plus_Diag_and_NotBothMono"]
                r["queries"] += 1

                def _build_dn(S: IncrementalTwoLF, act: int, u1=u1, w1=w1, u2=u2, w2=w2, a2=a2, sdn=sig_dn):
                    _build_gaps1_clauses(S, u1, w1, sdn, act)
                    add_not_both_mono(S, u2, w2, a2, act)

                ok, _, _ = solve_with_clauses(
                    nn,
                    es,
                    _build_dn,
                    lambda col, nn=nn, es=es, adj=adj, u1=u1, w1=w1, u2=u2, w2=w2, a2=a2, sdn=sig_dn: (
                        _check_gaps1(nn, es, adj, u1, w1, sdn, col)
                        and not (is_deg2_mono_color(adj, col, u2, a2) and is_deg2_mono_color(adj, col, w2, a2))
                    ),
                )
                if ok:
                    r["sat"] += 1
                else:
                    r["unsat_dual"] += 1
                    if r["smallest_ce"] is None or (nn, len(es)) < (r["smallest_ce"]["n"], r["smallest_ce"]["m"]):
                        r["smallest_ce"] = {"name": nm, "group": grp, "n": nn, "m": len(es)}

                # (5) SignNoMono + TwoDiag
                sig_2d = {v: sv for v, sv in sig.items() if v not in (u1, w1, u2, w2)}
                r = res_map["SignNoMono_plus_TwoDiag"]
                r["queries"] += 1

                def _build_2d(S: IncrementalTwoLF, act: int, u1=u1, w1=w1, u2=u2, w2=w2, s2d=sig_2d):
                    _build_gaps1_clauses(S, u1, w1, s2d, act)
                    s0, sb, s1 = S._new_var(), S._new_var(), S._new_var()
                    S.solver.add_clause([-act, s0, sb, s1])
                    add_deg2_type_clause(S, u2, "mono_0", s0)
                    add_deg2_type_clause(S, w2, "mono_0", s0)
                    add_deg2_type_clause(S, u2, "bi", sb)
                    add_deg2_type_clause(S, w2, "bi", sb)
                    add_deg2_type_clause(S, u2, "mono_1", s1)
                    add_deg2_type_clause(S, w2, "mono_1", s1)

                ok, _, _ = solve_with_clauses(
                    nn,
                    es,
                    _build_2d,
                    lambda col, nn=nn, es=es, adj=adj, u1=u1, w1=w1, u2=u2, w2=w2, s2d=sig_2d: (
                        check_sign_no_mono(nn, es, col, s2d)
                        and deg2_type_label(adj, col, u1) == deg2_type_label(adj, col, w1)
                        and deg2_type_label(adj, col, u2) == deg2_type_label(adj, col, w2)
                    ),
                )
                if ok:
                    r["sat"] += 1
                else:
                    r["unsat_dual"] += 1
                    if r["smallest_ce"] is None or (nn, len(es)) < (r["smallest_ce"]["n"], r["smallest_ce"]["m"]):
                        r["smallest_ce"] = {"name": nm, "group": grp, "n": nn, "m": len(es)}

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "exhaustive_g9_sign_bi2": {"queries": g9_bi2_q, "sat": g9_bi2_sat, "unsat_dual": g9_bi2_q - g9_bi2_sat},
        "exhaustive_v2ind_b15_sign_bi2": {"queries": b15_bi2_q, "sat": b15_bi2_sat, "unsat_dual": b15_bi2_q - b15_bi2_sat},
        "graphs_screened": len(suite),
        "candidate_invariants": res_map,
    }


# ---------------------------------------------------------------------------
# Part 20C: Long-Distance GapS2 & GapS1 Repair Radius & Survivor G_12 Stress
# ---------------------------------------------------------------------------


def run_part20c(rng: random.Random, barriers, survivors_exact) -> dict:
    t0 = time.monotonic()
    cases = []

    # Long tubes
    for L in (5, 7, 10):
        nt, et, _, p = build_g82_tube(L)
        degs = graph_degrees(nt, et)
        v2s = [v for v in range(nt) if degs[v] == 2 and v != p]
        cases.append(("g82_tube", f"g82_tube_L{L}", nt, et, p, v2s[0]))
    for L in (5, 8, 12):
        nk, ek, p = build_tube_k22(L)
        degs = graph_degrees(nk, ek)
        v2s = [v for v in range(nk) if degs[v] == 2]
        # pick farthest pair of V_2 in tube_k22
        best_pr = max(
            ((shortest_path_dist(nk, ek, u, w), u, w) for u, w in itertools.combinations(v2s, 2)),
            key=lambda x: x[0],
        )
        cases.append(("tube_k22", f"tube_k22_L{L}", nk, ek, best_pr[1], best_pr[2]))

    # G_30, G_40 & V2-independent barriers (farthest V_2 pair)
    _, n30, e30 = build_k_arm_star(3, "G_30_three_arm")
    _, n40, e40 = build_k_arm_star(4, "G_40_four_arm")
    for grp, nm, nn, es in [("parity", "G_30_three_arm", n30, e30), ("parity", "G_40_four_arm", n40, e40)] + [
        ("v2ind_barrier", nm, nn, es) for nm, nn, es in barriers[:6]
    ]:
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        best_pr = max(
            ((shortest_path_dist(nn, es, u, w), u, w) for u, w in itertools.combinations(v2s[:12], 2)),
            key=lambda x: x[0],
        )
        cases.append((grp, nm, nn, es, best_pr[1], best_pr[2]))

    # All 19 IsMinEvenDeg24CE survivors' exact G_12 Twin-C4 target pairs (u_piv', w_piv')
    for idx, (_, nm, nn, es) in enumerate(survivors_exact):
        tcs = find_twinc4_tuples_nonadj_p_w(nn, es)
        v1, v2, p_piv, w_piv = tcs[0]
        n12, e12, vmap12 = delete_verts_relabel(nn, es, {v1, v2})
        cases.append(("survivor_g12", f"surv{idx}_{nm}_g12", n12, e12, vmap12[p_piv], vmap12[w_piv]))

    s2_sat = s2_q = 0
    s1_sat = s1_q = 0
    s2_obs_cases = s2_trail_ok = 0
    s1_obs_cases = s1_trail_ok = 0
    s2_hamming_hist = Counter()
    s1_hamming_hist = Counter()
    s2_dist_records = []

    for grp, nm, nn, es, u, w in cases:
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        adj = adj_list(nn, es)
        d_uw = shortest_path_dist(nn, es, u, w)

        for ac in (0, 1):
            sig2 = {v: rng.randrange(2) for v in v2s}
            sig2[u] = 1 - ac
            sig2[w] = 1 - ac
            s2_q += 1
            ok2, _, _ = solve_sign_no_mono(
                nn, es, sig2, extra_fn=lambda S, act, u=u, w=w, ac=ac: add_not_both_mono(S, u, w, ac, act)
            )
            assert ok2, f"Part 20C GapS2 UNSAT on {nm} ({u},{w})"
            s2_sat += 1

            # Check repair if (u mono_a and w mono_a) is realizable under SignNoMono(sig2)
            ok_bad, col_bad, _ = solve_sign_no_mono(
                nn,
                es,
                sig2,
                extra_fn=lambda S, act, u=u, w=w, ac=ac: (
                    add_deg2_type_clause(S, u, f"mono_{ac}", act),
                    add_deg2_type_clause(S, w, f"mono_{ac}", act),
                ),
            )
            if ok_bad:
                s2_obs_cases += 1
                rep_ok, _ = find_single_alt_trail_repair(
                    nn,
                    es,
                    col_bad,
                    sig2,
                    lambda nc, adj=adj, u=u, w=w, ac=ac: not (
                        is_deg2_mono_color(adj, nc, u, ac) and is_deg2_mono_color(adj, nc, w, ac)
                    ),
                    preferred_starts=[u, w],
                    max_depth=22,
                )
                if rep_ok:
                    s2_trail_ok += 1
                hd = min_edge_hamming_distance(
                    nn,
                    es,
                    col_bad,
                    lambda S, act, sig2=sig2, u=u, w=w, ac=ac: (
                        add_sign_no_mono(S, sig2, act),
                        add_not_both_mono(S, u, w, ac, act),
                    ),
                    lambda col, nn=nn, es=es, adj=adj, sig2=sig2, u=u, w=w, ac=ac: (
                        check_sign_no_mono(nn, es, col, sig2)
                        and not (is_deg2_mono_color(adj, col, u, ac) and is_deg2_mono_color(adj, col, w, ac))
                    ),
                    max_k=12,
                )
                s2_hamming_hist[str(hd) if hd is not None else ">12"] += 1
                s2_dist_records.append({
                    "name": nm,
                    "group": grp,
                    "dist_uw": d_uw,
                    "trail_ok": rep_ok,
                    "min_hamming": hd if hd is not None else ">12",
                })

        # GapS1 check
        sig1_full = {v: rng.randrange(2) for v in v2s}
        sig1_off = {v: sv for v, sv in sig1_full.items() if v not in (u, w)}
        s1_q += 1
        ok1, _, _ = solve_with_clauses(
            nn,
            es,
            lambda S, act, u=u, w=w, so=sig1_off: _build_gaps1_clauses(S, u, w, so, act),
            lambda col, nn=nn, es=es, adj=adj, u=u, w=w, so=sig1_off: _check_gaps1(nn, es, adj, u, w, so, col),
        )
        assert ok1, f"Part 20C GapS1 UNSAT on {nm} ({u},{w})"
        s1_sat += 1

        ok_off, col_off, _ = solve_sign_no_mono(nn, es, sig1_full)
        if ok_off and deg2_type_label(adj, col_off, u) != deg2_type_label(adj, col_off, w):
            s1_obs_cases += 1
            rep1, _ = find_single_alt_trail_repair(
                nn,
                es,
                col_off,
                sig1_off,
                lambda nc, adj=adj, u=u, w=w: deg2_type_label(adj, nc, u) == deg2_type_label(adj, nc, w),
                preferred_starts=[u, w],
                max_depth=22,
            )
            if rep1:
                s1_trail_ok += 1
            hd1 = min_edge_hamming_distance(
                nn,
                es,
                col_off,
                lambda S, act, u=u, w=w, so=sig1_off: _build_gaps1_clauses(S, u, w, so, act),
                lambda col, nn=nn, es=es, adj=adj, u=u, w=w, so=sig1_off: _check_gaps1(nn, es, adj, u, w, so, col),
                max_k=12,
            )
            s1_hamming_hist[str(hd1) if hd1 is not None else ">12"] += 1

    max_hd_s2 = max((r["min_hamming"] for r in s2_dist_records if isinstance(r["min_hamming"], int)), default=0)
    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "cases_tested": len(cases),
        "gap_s2": {
            "queries": s2_q,
            "sat": s2_sat,
            "obstructed_cases": s2_obs_cases,
            "single_alt_trail_repaired": s2_trail_ok,
            "min_edge_hamming_dist_hist": dict(s2_hamming_hist),
            "max_observed_finite_hamming": max_hd_s2,
        },
        "gap_s1": {
            "queries": s1_q,
            "sat": s1_sat,
            "off_diag_cases": s1_obs_cases,
            "single_alt_trail_repaired": s1_trail_ok,
            "min_edge_hamming_dist_hist": dict(s1_hamming_hist),
        },
        "sample_long_distance_s2_records": [r for r in s2_dist_records if r["dist_uw"] >= 5][:20],
    }


# ---------------------------------------------------------------------------
# Part 20D: Pivot-Overlap Inductive Closure Audit ({x,y} cap {v1,v2} != empty)
# ---------------------------------------------------------------------------


def _try_extend_twinc4_any(
    n: int,
    edges: list[tuple[int, int]],
    p: int,
    w: int,
    v1: int,
    v2: int,
    col12: list[int],
    n12: int,
    e12: list[tuple[int, int]],
    vmap12: dict[int, int],
    target_pred,
) -> bool:
    emap = {e: idx for idx, e in enumerate(edges)}
    emap12 = {e: idx for idx, e in enumerate(e12)}
    base = [0] * len(edges)
    for idx, (x, y) in enumerate(edges):
        if x not in (v1, v2) and y not in (v1, v2):
            nx, ny = vmap12[x], vmap12[y]
            base[idx] = col12[emap12[(min(nx, ny), max(nx, ny))]]
    e_p1 = emap[(min(p, v1), max(p, v1))]
    e_w1 = emap[(min(w, v1), max(w, v1))]
    e_p2 = emap[(min(p, v2), max(p, v2))]
    e_w2 = emap[(min(w, v2), max(w, v2))]
    for bits in range(16):
        cand = list(base)
        cand[e_p1] = (bits >> 0) & 1
        cand[e_w1] = (bits >> 1) & 1
        cand[e_p2] = (bits >> 2) & 1
        cand[e_w2] = (bits >> 3) & 1
        if verify_2lf(n, edges, cand)[0] and target_pred(cand):
            return True
    return False


def _try_extend_nontwin_any(
    n: int,
    edges: list[tuple[int, int]],
    v1: int,
    v2: int,
    u: int,
    w1: int,
    w2: int,
    col_star: list[int],
    n_star: int,
    e_star: list[tuple[int, int]],
    vmap_star: dict[int, int],
    vstar: int,
    target_pred,
) -> bool:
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
        if verify_2lf(n, edges, cand)[0] and target_pred(cand):
            return True
    return False


def run_part20d(rng: random.Random, bench, survivors_exact) -> dict:
    t0 = time.monotonic()
    pool = [item for item in bench] + list(survivors_exact)
    nontwin_pivots = []
    twinc4_pivots = []

    for _, nm, nn, es in pool:
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        if len(v2s) < 3:
            continue
        if len(nontwin_pivots) < 50:
            for u, v1, v2, w1, w2 in find_nontwin_pivots(nn, es):
                if w1 in (v1, v2) or w2 in (v1, v2):
                    continue
                ns, es_s, vmap_s, vstar = make_star_pivot_graph(nn, es, v1, v2, w1, w2)
                if is_2_degenerate(ns, es_s)[0] and set(graph_degrees(ns, es_s)) <= {2, 4}:
                    nontwin_pivots.append((nm, nn, es, u, v1, v2, w1, w2, ns, es_s, vmap_s, vstar))
                    break
        if len(twinc4_pivots) < 50:
            for v1, v2, p, w in find_twinc4_tuples_nonadj_p_w(nn, es):
                n12, e12, vmap12 = delete_verts_relabel(nn, es, {v1, v2})
                if is_2_degenerate(n12, e12)[0] and set(graph_degrees(n12, e12)) <= {2, 4}:
                    twinc4_pivots.append((nm, nn, es, p, w, v1, v2, n12, e12, vmap12))
                    break
        if len(nontwin_pivots) >= 50 and len(twinc4_pivots) >= 50:
            break

    # Non-Twin overlap audit ({x,y} cap {v1,v2} != empty) under GapS1(u*, v*)
    nt_stats = Counter()
    for nm, nn, es, u, v1, v2, w1, w2, ns, es_s, vmap_s, vstar in nontwin_pivots:
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        adj = adj_list(nn, es)
        ext_z = [z for z in v2s if z not in (v1, v2)][0]

        # Test |cap| = 2: {x,y} = {v1,v2} under GapS2(v1, v2, a=0) and GapS1(v1, v2)
        sig_s2 = {v: rng.randrange(2) for v in v2s}
        sig_s2[v1] = 1
        sig_s2[v2] = 1
        sig_star = {vmap_s[v]: sv for v, sv in sig_s2.items() if v not in (v1, v2)}
        ok_s, col_s, _ = solve_with_clauses(
            ns,
            es_s,
            lambda S, act, us=vmap_s[u], vs=vstar, ss=sig_star: _build_gaps1_clauses(S, us, vs, ss, act),
            lambda col, ns=ns, es_s=es_s, us=vmap_s[u], vs=vstar, ss=sig_star: _check_gaps1(
                ns, es_s, adj_list(ns, es_s), us, vs, ss, col
            ),
        )
        assert ok_s
        nt_stats["nt_cap2_tested"] += 1
        if _try_extend_nontwin_any(
            nn, es, v1, v2, u, w1, w2, col_s, ns, es_s, vmap_s, vstar,
            lambda c, sig=sig_s2, adj=adj, v1=v1, v2=v2: (
                check_sign_no_mono(nn, es, c, sig)
                and not (is_deg2_mono_color(adj, c, v1, 0) and is_deg2_mono_color(adj, c, v2, 0))
            ),
        ):
            nt_stats["nt_cap2_gapS2_direct_ext"] += 1
        if _try_extend_nontwin_any(
            nn, es, v1, v2, u, w1, w2, col_s, ns, es_s, vmap_s, vstar,
            lambda c, sig_off={v: sv for v, sv in sig_s2.items() if v not in (v1, v2)}, adj=adj, v1=v1, v2=v2: (
                check_sign_no_mono(nn, es, c, sig_off)
                and deg2_type_label(adj, c, v1) == deg2_type_label(adj, c, v2)
            ),
        ):
            nt_stats["nt_cap2_gapS1_direct_ext"] += 1

        # Test |cap| = 1: {x,y} = {v1, ext_z}
        sig_s2[ext_z] = 1
        nt_stats["nt_cap1_tested"] += 1
        if _try_extend_nontwin_any(
            nn, es, v1, v2, u, w1, w2, col_s, ns, es_s, vmap_s, vstar,
            lambda c, sig=sig_s2, adj=adj, v1=v1, ez=ext_z: (
                check_sign_no_mono(nn, es, c, sig)
                and not (is_deg2_mono_color(adj, c, v1, 0) and is_deg2_mono_color(adj, c, ez, 0))
            ),
        ):
            nt_stats["nt_cap1_gapS2_direct_ext"] += 1
        if _try_extend_nontwin_any(
            nn, es, v1, v2, u, w1, w2, col_s, ns, es_s, vmap_s, vstar,
            lambda c, sig_off={v: sv for v, sv in sig_s2.items() if v not in (v1, ext_z)}, adj=adj, v1=v1, ez=ext_z: (
                check_sign_no_mono(nn, es, c, sig_off)
                and deg2_type_label(adj, c, v1) == deg2_type_label(adj, c, ez)
            ),
        ):
            nt_stats["nt_cap1_gapS1_direct_ext"] += 1

    # Twin-C4 overlap audit ({x,y} cap {v1,v2} != empty) under G_12 SignNoMono + GapS2(p, w)
    tc_stats = Counter()
    for nm, nn, es, p, w, v1, v2, n12, e12, vmap12 in twinc4_pivots:
        degs = graph_degrees(nn, es)
        v2s = [v for v in range(nn) if degs[v] == 2]
        adj = adj_list(nn, es)
        ext_z = [z for z in v2s if z not in (v1, v2)][0]

        sig = {v: rng.randrange(2) for v in v2s}
        sig[v1] = 1
        sig[v2] = 1
        sig[ext_z] = 1
        sig12 = {vmap12[v]: sv for v, sv in sig.items() if v not in (v1, v2)}
        sig12[vmap12[p]] = 1
        sig12[vmap12[w]] = 1

        ok12, col12, _ = solve_sign_no_mono(
            n12, e12, sig12, extra_fn=lambda S, act, p12=vmap12[p], w12=vmap12[w]: add_not_both_mono(S, p12, w12, 0, act)
        )
        assert ok12

        tc_stats["tc_cap2_tested"] += 1
        if _try_extend_twinc4_any(
            nn, es, p, w, v1, v2, col12, n12, e12, vmap12,
            lambda c, sig=sig, adj=adj, v1=v1, v2=v2: (
                check_sign_no_mono(nn, es, c, sig)
                and not (is_deg2_mono_color(adj, c, v1, 0) and is_deg2_mono_color(adj, c, v2, 0))
            ),
        ):
            tc_stats["tc_cap2_gapS2_direct_ext"] += 1
        if _try_extend_twinc4_any(
            nn, es, p, w, v1, v2, col12, n12, e12, vmap12,
            lambda c, sig_off={v: sv for v, sv in sig.items() if v not in (v1, v2)}, adj=adj, v1=v1, v2=v2: (
                check_sign_no_mono(nn, es, c, sig_off)
                and deg2_type_label(adj, c, v1) == deg2_type_label(adj, c, v2)
            ),
        ):
            tc_stats["tc_cap2_gapS1_direct_ext"] += 1

        tc_stats["tc_cap1_tested"] += 1
        if _try_extend_twinc4_any(
            nn, es, p, w, v1, v2, col12, n12, e12, vmap12,
            lambda c, sig=sig, adj=adj, v1=v1, ez=ext_z: (
                check_sign_no_mono(nn, es, c, sig)
                and not (is_deg2_mono_color(adj, c, v1, 0) and is_deg2_mono_color(adj, c, ez, 0))
            ),
        ):
            tc_stats["tc_cap1_gapS2_direct_ext"] += 1
        if _try_extend_twinc4_any(
            nn, es, p, w, v1, v2, col12, n12, e12, vmap12,
            lambda c, sig_off={v: sv for v, sv in sig.items() if v not in (v1, ext_z)}, adj=adj, v1=v1, ez=ext_z: (
                check_sign_no_mono(nn, es, c, sig_off)
                and deg2_type_label(adj, c, v1) == deg2_type_label(adj, c, ez)
            ),
        ):
            tc_stats["tc_cap1_gapS1_direct_ext"] += 1

        # Also check with arbitrary col12 where SignBi2 holds on {vmap12[p], vmap12[w]} (both bi)
        ok12_bi, col12_bi, _ = solve_sign_no_mono(
            n12,
            e12,
            sig12,
            extra_fn=lambda S, act, p12=vmap12[p], w12=vmap12[w]: (
                S.add_bichrom_deg2_clause(p12, act),
                S.add_bichrom_deg2_clause(w12, act),
            ),
        )
        assert ok12_bi
        if _try_extend_twinc4_any(
            nn, es, p, w, v1, v2, col12_bi, n12, e12, vmap12,
            lambda c, sig=sig, adj=adj, v1=v1, ez=ext_z: (
                check_sign_no_mono(nn, es, c, sig)
                and not (is_deg2_mono_color(adj, c, v1, 0) and is_deg2_mono_color(adj, c, ez, 0))
            ),
        ):
            tc_stats["tc_cap1_gapS2_from_bothbi_direct_ext"] += 1

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "nontwin_pivots": len(nontwin_pivots),
        "twinc4_pivots": len(twinc4_pivots),
        "nontwin_overlap": dict(nt_stats),
        "twinc4_overlap": dict(tc_stats),
    }


def main():
    t0 = time.monotonic()
    rng = random.Random(SEED)
    bench, _ = build_phase18_connected_benchmark(rng)

    p20a, barriers, _, survivors_exact = run_part20a(rng, bench)
    p20b = run_part20b(rng, bench, barriers, survivors_exact)
    p20c = run_part20c(rng, barriers, survivors_exact)
    p20d = run_part20d(rng, bench, survivors_exact)

    report = {
        "seed": SEED,
        "total_runtime_sec": round(time.monotonic() - t0, 3),
        "part20a_v2ind_barriers_and_gsplit": p20a,
        "part20b_multipair_invariants": p20b,
        "part20c_long_distance_gap_repair": p20c,
        "part20d_pivot_overlap_closure": p20d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    print(f"Phase 20 COMPLETE in {report['total_runtime_sec']}s -> {OUT_PATH}")
    print("Part 20A Barriers:", {k: (v["n"], v["kappa_ge_2"], v["min_mono_v2"], v["r_two_deg2_per_cycle"]) for k, v in p20a["barriers"].items()})
    print("Part 20A R_two_deg2_per_cycle:", p20a["r_two_deg2_per_cycle_audit"])
    print("Part 20A G_split:", p20a["gsplit_euler_and_strict"])
    print("Part 20B Exhaustive SignBi2:", p20b["exhaustive_g9_sign_bi2"], p20b["exhaustive_v2ind_b15_sign_bi2"])
    print("Part 20B Candidates:", {k: (v["sat"], v["queries"], v["unsat_dual"]) for k, v in p20b["candidate_invariants"].items()})
    print("Part 20C GapS2:", p20c["gap_s2"])
    print("Part 20C GapS1:", p20c["gap_s1"])
    print("Part 20D Overlap:", p20d["nontwin_overlap"], p20d["twinc4_overlap"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
