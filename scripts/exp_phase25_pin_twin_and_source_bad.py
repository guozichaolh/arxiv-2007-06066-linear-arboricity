"""
Phase 25 Experiments: Twin-Pair / Twin-C4 PinEscape, deg2-top Parity,
Source-BAD Cores, P8+ Torture Test, and Phase 26 c0>0 Recovery Bridge.

Follows Phase 25.2 plan:
- Part 25A: Audit all 11 Phase 25.1 invariants on the 12 Phase 23-24 non-maximal
  survivors + 1,500+-graph post-Phase-25 survivor hunt.
- Part 25B: Dual-solver (Cadical195 + Glucose42) audit of SourceBadEscape
  (all e_i vs exists e_i -> z_i mono-a, z_j!=i bichromatic) across 200+
  deduped source BAD cores (|E^+| = 3 vs |E^+| >= 5), checking |E(K_0)| + |E^+| = 2|K_0|.
- Part 25C: P8+ torture test (upward_eplus_backtrack_sat, max_dfs_nodes=250, n<=40)
  on 250+ multi-BAD adversarial graphs + twin_then_min_rank Pin-Forest +
  find_classified_alt_swap across 600+ graphs.
- Part 25D: Phase 26 bridge on c0 > 0 failures from Part 25C (and stress samples):
  test same-M re-pairing SAT, 1-pin swap in E^+(K), and strict PinForestEscape SAT.
"""

import json
import os
import random
import sys
import time
from collections import Counter, defaultdict, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sat_2lf  # noqa: E402  -- MUST precede any `from pysat...` import

from sat_2lf import (  # noqa: E402
    IncrementalTwoLF,
    adj_list,
    is_2_degenerate,
    normalize_edges,
    verify_2lf,
)
from exp_phase2_gates import graph_degrees  # noqa: E402
from exp_phase7_full_attack import (  # noqa: E402
    apply_pin,
    current_bad,
    eplus_candidates,
    euler_circuit,
    make_state,
)
from exp_phase8_pin_forest import (  # noqa: E402
    check_theorem_b_invariants,
    pin_color_trail,
)
from exp_phase9_cycle_proof import (  # noqa: E402
    build_pin_forest_smart,
    upward_eplus_backtrack_sat,
    upward_eplus_candidates,
)
from exp_phase14_general_swap_and_closure import (  # noqa: E402
    count_cycles,
    deg2_top_order,
)
from exp_phase15_eulerian_orient_and_closure import (  # noqa: E402
    gen_native_even24_graph,
    lift_to_evenDeg24,
)
from exp_phase16_alt_trail_and_even24_closure import (  # noqa: E402
    build_g82_2deg_witness,
    build_g82_tube,
)
from exp_phase17_sign_i2_and_mince_closure import (  # noqa: E402
    build_stacked_twinc4_chain,
    build_tight_v2_eq_3_even24,
    check_min_evendeg24_obstructions,
    find_twinc4_tuples_nonadj_p_w,
    is_deg2_mono_color,
)
from exp_phase18_virtual_links_and_sign_closure import (  # noqa: E402
    is_connected_graph,
)
from exp_phase20_closure_mechanisms import (  # noqa: E402
    build_v2ind_arm_star,
    build_v2ind_two_block24,
)
from exp_phase21_gsplit_and_closure import load_phase20_suites  # noqa: E402
from exp_phase22_nontwin_and_gsplit_refute import build_pure_nontwin_b21  # noqa: E402
from exp_phase24_alt_trail_and_contract import (  # noqa: E402
    build_twinc4_contract_graph,
    find_classified_alt_swap,
)

SEED = 202625066
ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_PATH = os.path.join(ROOT_DIR, "data", "exp_phase25_pin_twin_and_source_bad.json")


# ---------------------------------------------------------------------------
# Generic Helpers: Dual SAT, Orders, Pin-Forest twin_then_min_rank & Audits
# ---------------------------------------------------------------------------


def dual_solve_sat(n: int, edges: list[tuple[int, int]], add_fn, check_fn=None):
    """Run identical SAT query on Cadical195 and Glucose42; assert exact agreement."""
    results = {}
    models = {}
    for sname in ("cadical195", "glucose42"):
        with IncrementalTwoLF(n, edges, solver_name=sname) as S:
            assump = add_fn(S)
            sat, col = S.solve(assumptions=assump if assump else None)
            if sat and check_fn is not None:
                assert check_fn(col), f"Solution failed check_fn on {sname}"
            results[sname] = sat
            models[sname] = col
    assert results["cadical195"] == results["glucose42"], (
        f"Dual solver mismatch: {results}"
    )
    return results["cadical195"], models["cadical195"]


def random_deg2_top_order(n: int, edges: list[tuple[int, int]], rng: random.Random) -> list[int]:
    """Random 2-degenerate peel with ALL deg_G<=2 vertices peeled first (highest rank)."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    orig_deg = [len(adj[v]) for v in range(n)]
    rem = set(range(n))
    peel = []
    while rem:
        cands = [v for v in rem if len(adj[v] & rem) <= 2]
        assert cands, "Graph is not 2-degenerate"
        top_c = [v for v in cands if orig_deg[v] <= 2]
        pool = top_c if top_c else cands
        v = rng.choice(pool)
        peel.append(v)
        rem.remove(v)
    return peel[::-1]


def random_2deg_order(n: int, edges: list[tuple[int, int]], rng: random.Random) -> list[int]:
    """General random 2-degenerate reverse peel order."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    rem = set(range(n))
    peel = []
    while rem:
        cands = [v for v in rem if len(adj[v] & rem) <= 2]
        assert cands, "Graph is not 2-degenerate"
        v = rng.choice(cands)
        peel.append(v)
        rem.remove(v)
    return peel[::-1]


def is_deg2_top_rank(n: int, edges: list[tuple[int, int]], st: dict) -> bool:
    """Verify IsDeg2TopRank: every deg_G==2 vertex sits above all its neighbors."""
    deg_G = st["deg_G"]
    fwd_nbrs = st["fwd_nbrs"]
    return all(len(fwd_nbrs[v]) == 0 for v in range(n) if deg_G[v] == 2)


def active_l_components(st: dict) -> list[int]:
    """Indices of L-components containing >= 1 L-edge (InE)."""
    by_comp = defaultdict(int)
    for u, _v, _s, _o in st["l_edges"]:
        by_comp[st["comp_id"][u]] += 1
    return sorted(cid for cid, cnt in by_comp.items() if cnt > 0)


def comp_has_twinc4(adj_set: list[set[int]], deg_G: list[int], kverts: list[int]) -> tuple[bool, bool]:
    """
    Check if L-component vertex list kverts hosts a Twin-C4 (deg2 pair x1 != x2
    adjacent to distinct p, w in kverts):
    returns (has_twinc4_any_pw, has_twinc4_nonadj_pw).
    Lean HasTwinC4In only needs p != w in K with two deg-2 common neighbors.
    """
    kset = set(kverts)
    pair_map = defaultdict(list)
    for x in range(len(deg_G)):
        if deg_G[x] == 2:
            nbrs = sorted(adj_set[x])
            if len(nbrs) == 2 and nbrs[0] in kset and nbrs[1] in kset:
                pair_map[(nbrs[0], nbrs[1])].append(x)
    any_tc4 = False
    nonadj_tc4 = False
    for (p, w), xs in pair_map.items():
        if len(xs) >= 2:
            any_tc4 = True
            if w not in adj_set[p]:
                nonadj_tc4 = True
    return any_tc4, nonadj_tc4


def is_source_l_comp(st: dict, cid: int) -> bool:
    """IsSourceLComp: active all_deg4 L-component with all backNbrs inside K."""
    kverts = st["comps"][cid]
    kset = set(kverts)
    if not st["all_deg4"][cid]:
        return False
    has_edge = any(st["comp_id"][u] == cid for u, _v, _s, _o in st["l_edges"])
    if not has_edge:
        return False
    return all(u in kset for v in kverts for u in st["back_nbrs"][v])


def build_pin_forest_twin_then_min_rank(
    n: int, edges: list[tuple[int, int]], order: list[int], avoid_triangles: bool = False
):
    """
    Constructive Pin-Forest choosing upward pins with priority:
    0: Twin-C4 candidate (deg_G=2, another unpinned deg_G=2 shares back_nbrs),
    1: Twin-Pair candidate (another unpinned vertex of higher rank shares back_nbrs),
    2: minimum rank candidate in upward E^+(K) (avoiding triangle pairs first if avoid_triangles).
    """
    st = make_state(n, edges, order)
    rank = st["rank"]
    deg_G = st["deg_G"]
    back_nbrs = st["back_nbrs"]
    l_edges = st["l_edges"]
    comp_id = st["comp_id"]
    comps = st["comps"]
    all_deg4 = st["all_deg4"]
    parity = list(st["init_parity"])
    edge_set = set(edges)

    mono = set()
    pin_of_comp = {}
    is_pin = [False] * n

    # Index all length-2 back-neighbor pairs globally
    back_pair_owners = defaultdict(list)
    for x in range(n):
        if len(back_nbrs[x]) == 2:
            a, b = sorted(back_nbrs[x])
            back_pair_owners[(a, b)].append(x)

    comp_order_asc = sorted(range(len(comps)), key=lambda c: rank[st["comp_max_v"][c]])
    for cid in comp_order_asc:
        if all_deg4[cid] and parity[cid] == 1:
            cands = upward_eplus_candidates(st, cid, mono)
            assert cands, f"Empty upward E^+(K) on cid={cid}"

            def prio_key(cand: int):
                a, b = sorted(back_nbrs[cand])
                mates = [z for z in back_pair_owners[(a, b)] if z != cand and z not in mono]
                has_tc4 = (deg_G[cand] == 2) and any(deg_G[z] == 2 for z in mates)
                has_twin_hi = any(rank[z] > rank[cand] for z in mates)
                if has_tc4:
                    tier = 0
                elif has_twin_hi:
                    tier = 1
                else:
                    tier = 2
                if avoid_triangles:
                    y_edge = 1 if (a, b) in edge_set else 0
                    return (tier, y_edge, rank[cand])
                return (tier, rank[cand])

            cands.sort(key=prio_key)
            x = cands[0]
            mono.add(x)
            pin_of_comp[cid] = x
            parity[cid] ^= 1
            cx = comp_id[x]
            if deg_G[x] == 4:
                is_pin[x] = True
                if all_deg4[cx]:
                    parity[cx] ^= 1

    for cid in range(len(comps)):
        assert not (all_deg4[cid] and parity[cid] == 1)

    col, c0 = _euler_color_from_pins(n, edges, st, mono, pin_of_comp, is_pin, rng_shuffle=None)
    return col, mono, st, c0


def _euler_color_from_pins(
    n: int,
    edges: list[tuple[int, int]],
    st: dict,
    mono: set[int],
    pin_of_comp: dict[int, int],
    is_pin: list[bool],
    rng_shuffle: random.Random | None = None,
) -> tuple[list[int], int]:
    """Build Pin-Forest Euler-circuit coloring given fixed st, mono, pin_of_comp, is_pin."""
    deg_G = st["deg_G"]
    back_nbrs = st["back_nbrs"]
    fwd_nbrs = st["fwd_nbrs"]
    l_edges = st["l_edges"]
    comp_id = st["comp_id"]
    comps = st["comps"]

    by_comp = defaultdict(list)
    for lid, (u, _v, _s, _o) in enumerate(l_edges):
        by_comp[comp_id[u]].append(lid)

    eidx = {}
    for i, (u, v) in enumerate(edges):
        eidx[(u, v)] = i
        eidx[(v, u)] = i

    dep_adj = defaultdict(list)
    indeg_c = defaultdict(int)
    active_cids = [c for c in range(len(comps)) if by_comp[c]]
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

    col = [None] * len(edges)
    is_pin_ext = lambda w: (is_pin[w] if w < n else False)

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
            cands_s = [w for w in ldeg if deg_G[w] < 4]
            assert cands_s
            start = rng_shuffle.choice(cands_s) if rng_shuffle is not None else min(cands_s)
        else:
            start = rng_shuffle.choice(list(ldeg.keys())) if rng_shuffle is not None else min(ldeg)

        adj = defaultdict(list)
        for i, (u, v, _es, _o, _vi) in enumerate(comp_edges):
            adj[u].append((v, i))
            adj[v].append((u, i))
        if rng_shuffle is not None:
            for lst in adj.values():
                rng_shuffle.shuffle(lst)
        circ = euler_circuit(start, adj, len(comp_edges))
        assert len(circ) == len(comp_edges)

        def decode_trail(b0: bool):
            assigns = pin_color_trail(circ, comp_edges, is_pin_ext, n, b0)
            tcol = {}
            for frm, to, _es, owner, virt, cu, cv in assigns:
                if virt:
                    continue
                if len(back_nbrs[owner]) == 1:
                    y = to if frm == owner else frm
                    tcol[eidx[(owner, y)]] = 1 if cu else 0
                else:
                    tcol[eidx[(owner, frm)]] = 1 if cu else 0
                    tcol[eidx[(owner, to)]] = 1 if cv else 0
            return tcol

        init_b0 = rng_shuffle.choice([False, True]) if rng_shuffle is not None else False
        tcol = decode_trail(init_b0)
        px = pin_of_comp.get(cid)
        if px is not None:
            fwd_cols = [col[eidx[(px, z)]] for z in fwd_nbrs[px]]
            if fwd_cols:
                y1 = back_nbrs[px][0]
                if tcol[eidx[(px, y1)]] == fwd_cols[0]:
                    tcol = decode_trail(not init_b0)
                    assert tcol[eidx[(px, y1)]] != fwd_cols[0]
        for k, val in tcol.items():
            col[k] = val

    assert all(c is not None for c in col)
    c0 = check_theorem_b_invariants(n, edges, st, mono, col)
    return col, c0


def classify_pin_escapes(n: int, edges: list[tuple[int, int]], st: dict, mono: set[int], col: list[int]) -> dict:
    """
    Check Phase 25.1 escape properties on a valid Pin-Forest coloring
    (`hasTwoLF_of_pin_forest_twin_or_escape_fin` conditions).
    """
    rank = st["rank"]
    deg_G = st["deg_G"]
    back_nbrs = st["back_nbrs"]
    emap = {(min(u, v), max(u, v)): idx for idx, (u, v) in enumerate(edges)}

    def ec(u, v):
        return col[emap[(min(u, v), max(u, v))]]

    # Check degree <= 2 per color and back-neighbor rules
    deg_col = [[0] * n, [0] * n]
    adj_col = [[[] for _ in range(n)], [[] for _ in range(n)]]
    for idx, (u, v) in enumerate(edges):
        c = col[idx]
        deg_col[c][u] += 1
        deg_col[c][v] += 1
        adj_col[c][u].append(v)
        adj_col[c][v].append(u)
    max_deg_ok = all(deg_col[c][v] <= 2 for c in (0, 1) for v in range(n))

    hopp_ok = True
    for w in range(n):
        if w not in mono and len(back_nbrs[w]) == 2:
            y1, y2 = back_nbrs[w]
            if ec(w, y1) == ec(w, y2):
                hopp_ok = False
                break

    back_pair_owners = defaultdict(list)
    for x in range(n):
        if len(back_nbrs[x]) == 2:
            a, b = sorted(back_nbrs[x])
            back_pair_owners[(a, b)].append(x)

    pin_details = []
    all_pins_escape_or_twin = True
    all_pins_strict_upward_or_twin = True
    hmono_ok = True
    for x in sorted(mono):
        if len(back_nbrs[x]) != 2:
            hmono_ok = False
            all_pins_escape_or_twin = False
            all_pins_strict_upward_or_twin = False
            continue
        y1, y2 = back_nbrs[x]
        c1, c2 = ec(x, y1), ec(x, y2)
        if c1 != c2:
            hmono_ok = False
            all_pins_escape_or_twin = False
            all_pins_strict_upward_or_twin = False
            continue
        a = c1
        mates = [z for z in back_pair_owners[(min(y1, y2), max(y1, y2))] if z != x and z not in mono]
        is_twinc4 = (deg_G[x] == 2) and any(deg_G[z] == 2 for z in mates)
        is_twin_pair = any(rank[z] > rank[x] for z in mates)
        # BFS reachability in color a from x to (deg_a < 2) and/or (rank[z] > rank[x])
        vis = {x}
        q = deque([x])
        is_reach_escape = False
        is_strict_upward_reach = False
        while q:
            u = q.popleft()
            if deg_col[a][u] < 2:
                is_reach_escape = True
            if rank[u] > rank[x]:
                is_reach_escape = True
                is_strict_upward_reach = True
            for w in adj_col[a][u]:
                if w not in vis:
                    vis.add(w)
                    q.append(w)
        if not (is_twinc4 or is_twin_pair or is_reach_escape):
            all_pins_escape_or_twin = False
        if not (is_twinc4 or is_twin_pair or is_strict_upward_reach):
            all_pins_strict_upward_or_twin = False
        pin_details.append({
            "x": x,
            "is_twinc4": is_twinc4,
            "is_twin_pair": is_twin_pair,
            "is_reach_escape": is_reach_escape,
            "is_strict_upward_reach": is_strict_upward_reach,
        })

    return {
        "max_deg_ok": max_deg_ok,
        "hopp_ok": hopp_ok,
        "hmono_ok": hmono_ok,
        "all_pins_escape_or_twin": all_pins_escape_or_twin,
        "all_pins_strict_upward_or_twin": all_pins_strict_upward_or_twin,
        "pin_details": pin_details,
    }


def has_twodeg_twinc4_contract(n: int, edges: list[tuple[int, int]]) -> bool:
    """True iff some Twin-C4 (p,w) contraction keeps 2-degeneracy (Phase 24 eliminator)."""
    for v1, v2, p, w in find_twinc4_tuples_nonadj_p_w(n, edges):
        cg = build_twinc4_contract_graph(n, edges, p, w, v1, v2)
        if cg["disjoint"] and is_2_degenerate(cg["n_h"], cg["e_h"])[0]:
            return True
    return False


# ---------------------------------------------------------------------------
# Graph Generators for Diverse {2,4}-Regular & Multi-BAD Adversarial Pools
# ---------------------------------------------------------------------------


def _safe_add_edge(adj: list[set[int]], degs: list[int], edges: list[tuple[int, int]], u: int, v: int):
    if u != v and v not in adj[u]:
        adj[u].add(v)
        adj[v].add(u)
        degs[u] += 1
        degs[v] += 1
        edges.append((min(u, v), max(u, v)))
        return True
    return False


def gen_subdivided_core_even24(k: int, t_v2: int, allow_twinc4: bool, rng: random.Random):
    """
    Build a 2-degenerate {2,4}-regular graph from a random 2-degenerate core C
    on k vertices with deficit sum(4 - deg_C) = 2 * t_v2, capped by t_v2 new deg-2 vertices.
    """
    for _attempt in range(120):
        # Start with a 2-degenerate base on k vertices with m_c = 2*k - t_v2 edges
        target_mc = 2 * k - t_v2
        if target_mc < k - 1 or target_mc > 2 * k - 3:
            return None
        # Add edges in reverse peel order 0..k-1
        degs = [0] * k
        adj = [set() for _ in range(k)]
        edges = []
        # Ensure connected spine first: each v>=1 connects to 1..2 earlier vertices
        for v in range(1, k):
            max_back = min(2, v)
            # Reserve edges
            cands = [u for u in range(v) if degs[u] < 4]
            if not cands:
                break
            u = rng.choice(cands)
            _safe_add_edge(adj, degs, edges, u, v)
        # Add extra back-edges to vertices with back-deg < 2 up to target_mc
        back_deg = [sum(1 for u in adj[v] if u < v) for v in range(k)]
        # Collect pairs (u < v) where back_deg[v] < 2 and degs[u] < 4 and degs[v] < 4
        tries = 0
        while len(edges) < target_mc and tries < 200:
            tries += 1
            v = rng.randrange(1, k)
            if back_deg[v] >= 2 or degs[v] >= 4:
                continue
            u = rng.randrange(0, v)
            if degs[u] >= 4 or u in adj[v]:
                continue
            if _safe_add_edge(adj, degs, edges, u, v):
                back_deg[v] += 1
        if len(edges) != target_mc:
            continue
        # Stubs from deficits in C
        stubs = []
        for v in range(k):
            stubs.extend([v] * (4 - degs[v]))
        if len(stubs) != 2 * t_v2:
            continue
        # Pair stubs into t_v2 deg-2 vertices, avoiding self-loops and optionally Twin-C4s
        ok_pair = False
        cur_edges = None
        for _p_try in range(40):
            rng.shuffle(stubs)
            pairs = []
            seen_pairs = set()
            valid = True
            for i in range(t_v2):
                a, b = stubs[2 * i], stubs[2 * i + 1]
                if a == b:
                    valid = False
                    break
                pk = (min(a, b), max(a, b))
                if (not allow_twinc4) and (pk in seen_pairs):
                    valid = False
                    break
                seen_pairs.add(pk)
                pairs.append(pk)
            if valid:
                cur_edges = list(edges)
                for idx_z, (a, b) in enumerate(pairs):
                    z = k + idx_z
                    cur_edges.append((a, z))
                    cur_edges.append((b, z))
                ok_pair = True
                break
        if not ok_pair:
            continue
        nn = k + t_v2
        es = normalize_edges(cur_edges)
        if is_connected_graph(nn, es) and is_2_degenerate(nn, es)[0]:
            if set(graph_degrees(nn, es)) == {2, 4}:
                return nn, es
    return None


def glue_even24_components(g1: tuple[int, list[tuple[int, int]]], g2: tuple[int, list[tuple[int, int]]], rng: random.Random):
    """
    Glue two {2,4}-regular 2-degenerate graphs by merging a deg-2 vertex from g1
    and a deg-2 vertex from g2 into a single deg-4 bridge vertex, OR deleting a pair
    of edges and wiring, wait: merging v1 (deg 2 in g1) + v2 (deg 2 in g2) keeps
    {2,4}-regularity AND preserves 2-degeneracy if v1, v2 were top vertices!
    WAIT: check if v1's nbrs or v2's nbrs could overlap (they can't, disjoint!).
    Even simpler: peel g1 without v1? Wait: if (v1, p1, w1) and (v2, p2, w2) merge v1=v2 -> deg 4!
    Only 2-degenerate if merging doesn't break 2-deg; we verify with is_2_degenerate!
    """
    n1, e1 = g1
    n2, e2 = g2
    d1 = graph_degrees(n1, e1)
    d2 = graph_degrees(n2, e2)
    v2_1 = [v for v, d in enumerate(d1) if d == 2]
    v2_2 = [v for v, d in enumerate(d2) if d == 2]
    if not v2_1 or not v2_2:
        return None
    for _ in range(10):
        a = rng.choice(v2_1)
        b = rng.choice(v2_2)
        # Merge a and b into vertex 0? Or map b -> a!
        offset = n1
        mapping2 = {}
        nxt = offset
        for u in range(n2):
            if u == b:
                mapping2[u] = a
            else:
                mapping2[u] = nxt
                nxt += 1
        es = list(e1) + [(mapping2[u], mapping2[v]) for u, v in e2]
        nn = nxt
        es = normalize_edges(es)
        if is_connected_graph(nn, es) and is_2_degenerate(nn, es)[0]:
            if set(graph_degrees(nn, es)) == {2, 4}:
                return nn, es
    return None


def gen_twinc4_replaced_even24(base_n: int, base_e: list[tuple[int, int]], rng: random.Random):
    """
    Take a 2-degenerate {2,4}-regular graph and replace a suppressible or arbitrary
    deg-2 vertex or expand two deg-2 vertices via a Twin-C4 bridge to build non-trivial
    multi-BAD graphs passing local obstruction checks.
    """
    degs = graph_degrees(base_n, base_e)
    v2s = [v for v, d in enumerate(degs) if d == 2]
    if len(v2s) < 2:
        return None
    u, v = rng.sample(v2s, 2)
    adj_u = [x for a, b in base_e for x in ([b] if a == u else ([a] if b == u else []))]
    if v in adj_u:
        return None
    # Attach a Twin-C4 (x1, x2) sharing (u, v) -> bumps u, v from deg 2 to deg 4!
    x1, x2 = base_n, base_n + 1
    es = list(base_e) + [(u, x1), (v, x1), (u, x2), (v, x2)]
    nn = base_n + 2
    es = normalize_edges(es)
    if is_connected_graph(nn, es) and is_2_degenerate(nn, es)[0]:
        if set(graph_degrees(nn, es)) == {2, 4}:
            return nn, es
    return None


# ---------------------------------------------------------------------------
# Part 25A: 12 Non-Maximal Survivors Audit + 1,500+-Graph Survivor Hunt
# ---------------------------------------------------------------------------


def run_part25a(rng: random.Random, bench, barriers, v2ind_suite, survivors_exact):
    t0 = time.monotonic()
    nonmax_12 = [(nm, nn, es) for _, nm, nn, es in survivors_exact if len(es) <= 2 * nn - 4]
    assert len(nonmax_12) == 12, f"Expected 12 non-maximal survivors, got {len(nonmax_12)}"

    print(f"[25A] Auditing 12 Phase 23-24 non-maximal survivors...")
    nonmax_audit = []
    surv_12_killed_det = 0
    surv_12_killed_rand_tc4 = 0
    surv_12_killed_rand_pf = 0

    for nm, nn, es in nonmax_12:
        ord_det = deg2_top_order(nn, es)
        st = make_state(nn, es, ord_det)
        adj_set = [set() for _ in range(nn)]
        for u, v in es:
            adj_set[u].add(v)
            adj_set[v].add(u)
        v2_cnt = sum(1 for d in st["deg_G"] if d == 2)
        sym_tot = sum(st["sym_counts"])
        act_cids = active_l_components(st)
        bads = current_bad(st, st["init_parity"])

        deg2_top_ok = is_deg2_top_rank(nn, es, st)
        sym_parity_ok = (sym_tot % 2) == (v2_cnt % 2)
        l_disconnected_ok = len(act_cids) >= 2

        bad_without_tc4 = 0
        source_bads = 0
        for cid in bads:
            any_tc4, _ = comp_has_twinc4(adj_set, st["deg_G"], st["comps"][cid])
            if not any_tc4:
                bad_without_tc4 += 1
            if is_source_l_comp(st, cid):
                source_bads += 1

        # Deterministic Pin-Forest runs: 'first' vs 'twin_then_min_rank'
        col_f, mono_f, st_f, c0_f = build_pin_forest_smart(nn, es, ord_det, mode="first")
        esc_f = classify_pin_escapes(nn, es, st_f, mono_f, col_f)

        col_t, mono_t, st_t, c0_t = build_pin_forest_twin_then_min_rank(nn, es, ord_det)
        esc_t = classify_pin_escapes(nn, es, st_t, mono_t, col_t)

        if c0_f == 0 or c0_t == 0:
            surv_12_killed_det += 1

        # Random 50 deg2_top orders
        rand_all_bad_tc4 = 0
        rand_twin_c0_zero = 0
        rand_nobad = 0
        for _ in range(50):
            r_ord = random_deg2_top_order(nn, es, rng)
            rst = make_state(nn, es, r_ord)
            assert is_deg2_top_rank(nn, es, rst)
            assert (sum(rst["sym_counts"]) % 2) == (v2_cnt % 2)
            rbads = current_bad(rst, rst["init_parity"])
            if not rbads:
                rand_nobad += 1
            if all(comp_has_twinc4(adj_set, rst["deg_G"], rst["comps"][cid])[0] for cid in rbads):
                rand_all_bad_tc4 += 1
            _, _, _, rc0_t = build_pin_forest_twin_then_min_rank(nn, es, r_ord)
            if rc0_t == 0:
                rand_twin_c0_zero += 1

        if rand_all_bad_tc4 > 0:
            surv_12_killed_rand_tc4 += 1
        if rand_twin_c0_zero > 0:
            surv_12_killed_rand_pf += 1

        nonmax_audit.append({
            "name": nm,
            "n": nn,
            "m": len(es),
            "v2_count": v2_cnt,
            "deg2_top_ok": deg2_top_ok,
            "sym_tot": sym_tot,
            "sym_parity_ok": sym_parity_ok,
            "active_L_comps": len(act_cids),
            "l_disconnected_ok": l_disconnected_ok,
            "det_bads": len(bads),
            "det_source_bads": source_bads,
            "det_bad_without_twinc4": bad_without_tc4,
            "det_first_c0": c0_f,
            "det_first_all_escape": esc_f["all_pins_escape_or_twin"],
            "det_twin_c0": c0_t,
            "det_twin_all_escape": esc_t["all_pins_escape_or_twin"],
            "rand50_nobad": rand_nobad,
            "rand50_all_bad_twinc4": rand_all_bad_tc4,
            "rand50_twin_c0_zero": rand_twin_c0_zero,
        })

    # 25A.2: >= 1,500 unique connected 2-deg {2,4}-regular survivor hunt
    print("[25A] Building >= 1,500-graph {2,4}-reg 2-deg pool for post-Phase-25 survivor hunt...")
    pool = []
    seen = set()

    def _add_even24(grp: str, nm: str, nn: int, es: list[tuple[int, int]]):
        es = normalize_edges(es)
        key = (nn, tuple(es))
        if key in seen:
            return False
        if not is_connected_graph(nn, es) or not is_2_degenerate(nn, es)[0]:
            return False
        if set(graph_degrees(nn, es)) != {2, 4}:
            return False
        seen.add(key)
        pool.append((grp, nm, nn, es))
        return True

    # Seed existing suites
    for grp, nm, nn, es in bench:
        _add_even24(f"bench_{grp}", nm, nn, es)
    for nm, nn, es in barriers:
        _add_even24("barrier", nm, nn, es)
    for grp, nm, nn, es in v2ind_suite:
        _add_even24(f"v2ind_{grp}", nm, nn, es)
    for grp, nm, nn, es in survivors_exact:
        _add_even24(f"surv_{grp}", nm, nn, es)
    nm_b21, n_b21, e_b21 = build_pure_nontwin_b21()
    _add_even24("barrier_b21", nm_b21, n_b21, e_b21)
    g82_w = build_g82_2deg_witness()
    _add_even24("g82", "g82_14v", g82_w[0], g82_w[1])
    for L in range(1, 9):
        gt_w = build_g82_tube(L)
        _add_even24("g82_tube", f"g82_tube_L{L}", gt_w[0], gt_w[1])

    # Generate rich synthetic {2,4}-regular 2-deg families until len(pool) >= 1550
    for idx in range(700):
        nn, es = gen_native_even24_graph(10 + (idx % 28), rng)
        _add_even24("gen_native", f"nat25_{idx}", nn, es)

    for idx in range(320):
        k = 8 + (idx % 12)
        t_v2 = rng.choice([3, 4, 5, 6, 7])
        res = gen_subdivided_core_even24(k, t_v2, allow_twinc4=(idx % 2 == 0), rng=rng)
        if res is not None:
            _add_even24("subdiv_core", f"subc_{idx}", *res)

    for idx in range(180):
        ns, es = build_stacked_twinc4_chain(2 + (idx % 5), rng)
        _add_even24("stacked_tc4", f"stc25_{idx}", ns, es)

    for idx in range(120):
        nt, et = build_tight_v2_eq_3_even24(2 + (idx % 6), rng)
        _add_even24("tight_v2_3", f"tv3_{idx}", nt, et)

    # Random 2-deg sparse max<=4 graphs lifted to {2,4}-regular
    for idx in range(450):
        kn = 8 + (idx % 14)
        # Random 2-degenerate graph with deg<=4
        es_raw = []
        degs = [0] * kn
        for v in range(1, kn):
            cands = [u for u in range(v) if degs[u] < 4]
            if cands:
                u = rng.choice(cands)
                es_raw.append((u, v))
                degs[u] += 1
                degs[v] += 1
        for _ in range(kn * 2):
            v = rng.randrange(1, kn)
            back_c = sum(1 for a, b in es_raw if max(a, b) == v)
            if back_c >= 2 or degs[v] >= 4:
                continue
            u = rng.randrange(0, v)
            if degs[u] < 4 and (u, v) not in es_raw:
                es_raw.append((u, v))
                degs[u] += 1
                degs[v] += 1
        es_c = normalize_edges(es_raw)
        if is_connected_graph(kn, es_c) and is_2_degenerate(kn, es_c)[0] and max(graph_degrees(kn, es_c)) <= 4:
            try:
                ln, le = lift_to_evenDeg24(kn, es_c)
                _add_even24("lifted_rand", f"lift25_{idx}", ln, le)
            except AssertionError:
                pass

    # Glued & Twin-C4 expanded variants from early pool items to boost >= 1600
    base_snapshot = list(pool[:160])
    extra_idx = 0
    while len(pool) < 1620 and extra_idx < 1000:
        extra_idx += 1
        if extra_idx % 2 == 0 and len(base_snapshot) >= 2:
            _, _, n1, e1 = rng.choice(base_snapshot)
            _, _, n2, e2 = rng.choice(base_snapshot)
            if n1 + n2 <= 44:
                res = glue_even24_components((n1, e1), (n2, e2), rng)
                if res is not None:
                    _add_even24("glued_pair", f"glue25_{extra_idx}", *res)
        else:
            _, _, nb, eb = rng.choice(base_snapshot)
            if nb <= 36:
                res = gen_twinc4_replaced_even24(nb, eb, rng)
                if res is not None:
                    _add_even24("tc4_bump", f"bump25_{extra_idx}", *res)

    assert len(pool) >= 1500, f"Pool too small: {len(pool)}"
    print(f"[25A] Survivor hunt across {len(pool)} unique connected 2-deg {{2,4}}-reg graphs...")

    funnel = Counter()
    phase1_24_survivors = []
    post_phase25_survivors = []

    for grp, nm, nn, es in pool:
        funnel["0_total_unique"] += 1
        degs = graph_degrees(nn, es)
        # Step 1: edge_card <= 2n - 4 (|V2| >= 4)
        if len(es) > 2 * nn - 4:
            continue
        funnel["1_pass_v2_ge_4"] += 1

        # Step 2: deg2_indep
        adj = [set() for _ in range(nn)]
        for u, v in es:
            adj[u].add(v)
            adj[v].add(u)
        v2s = [v for v, d in enumerate(degs) if d == 2]
        if any(degs[u] == 2 for q in v2s for u in adj[q]):
            continue
        funnel["2_pass_deg2_indep"] += 1

        # Step 3: full obstruction check (all_pivots_twinC4, no_suppress, no_merge, no_tc4_bad)
        obs = check_min_evendeg24_obstructions(nn, es)
        if not obs["no_suppressible_v2"]:
            continue
        funnel["3_pass_no_suppress"] += 1
        if not obs["no_twodeg_v2_merge"]:
            continue
        funnel["4_pass_no_merge"] += 1
        if not obs["all_pivots_twinC4"]:
            continue
        funnel["5_pass_all_pivots_twinc4"] += 1
        if not obs["no_twinC4_tri_or_common"]:
            continue
        funnel["6_pass_no_tc4_tri_common"] += 1
        if has_twodeg_twinc4_contract(nn, es):
            continue
        funnel["7_pass_no_tc4_contract_phase24_survivor"] += 1
        phase1_24_survivors.append((grp, nm, nn, es))

        # Phase 25 filters:
        # (a) Deterministic + 30 random deg2_top orders: Twin-C4 lemma OR twin_then_min_rank c0==0 OR first c0==0
        ord0 = deg2_top_order(nn, es)
        orders_check = [ord0] + [random_deg2_top_order(nn, es, rng) for _ in range(30)]
        killed_by_tc4_lemma = False
        killed_by_twin_pf = False
        killed_by_any_pf = False
        for o in orders_check:
            ost = make_state(nn, es, o)
            assert is_deg2_top_rank(nn, es, ost)
            assert (sum(ost["sym_counts"]) % 2) == (len(v2s) % 2)
            obads = current_bad(ost, ost["init_parity"])
            if all(comp_has_twinc4(adj, ost["deg_G"], ost["comps"][cid])[0] for cid in obads):
                killed_by_tc4_lemma = True
            _, _, _, rc0_t = build_pin_forest_twin_then_min_rank(nn, es, o)
            if rc0_t == 0:
                killed_by_twin_pf = True
                killed_by_any_pf = True
            else:
                _, _, _, rc0_f = build_pin_forest_smart(nn, es, o, mode="first")
                if rc0_f == 0:
                    killed_by_any_pf = True
            if killed_by_tc4_lemma and killed_by_twin_pf:
                break

        if not killed_by_tc4_lemma:
            funnel["8a_fail_all_bad_twinc4_30rand"] += 1
        if not killed_by_twin_pf:
            funnel["8b_fail_twin_pf_30rand"] += 1
        if not (killed_by_tc4_lemma or killed_by_any_pf):
            funnel["9_post_phase25_survivors"] += 1
            post_phase25_survivors.append({"group": grp, "name": nm, "n": nn, "m": len(es)})

    elapsed = round(time.monotonic() - t0, 2)
    print(
        f"[25A] Done in {elapsed}s: 12/12 det_c0==0={surv_12_killed_det}/12, "
        f"pool={len(pool)}, phase24_surv={funnel['7_pass_no_tc4_contract_phase24_survivor']}, "
        f"post25_surv={funnel['9_post_phase25_survivors']}"
    )
    return {
        "runtime_sec": elapsed,
        "nonmax_12_audit": nonmax_audit,
        "nonmax_12_summary": {
            "count": 12,
            "all_deg2_top_ok": sum(1 for r in nonmax_audit if r["deg2_top_ok"]),
            "all_sym_parity_ok": sum(1 for r in nonmax_audit if r["sym_parity_ok"]),
            "all_l_disconnected_ok": sum(1 for r in nonmax_audit if r["l_disconnected_ok"]),
            "killed_det_pin_forest_c0_zero": surv_12_killed_det,
            "killed_rand50_all_bad_twinc4": surv_12_killed_rand_tc4,
            "killed_rand50_twin_pf_c0_zero": surv_12_killed_rand_pf,
        },
        "pool_size": len(pool),
        "survivor_hunt_funnel": dict(funnel),
        "phase24_survivor_names": [nm for _, nm, _, _ in phase1_24_survivors],
        "post_phase25_survivors": post_phase25_survivors,
    }, pool


# ---------------------------------------------------------------------------
# Part 25B: Dual-Solver Audit of SourceBadEscape Across 200+ Source BAD Cores
# ---------------------------------------------------------------------------


def _canonical_core_key(k_n: int, t_n: int, core_edges: list[tuple[int, int]]) -> tuple:
    """
    Invariant relabeling signature splitting vertices into K (0..k_n-1) and E^+ (k_n..k_n+t_n-1).
    Uses iterative 1-WL color refinement + sorted degrees to dedupe isomorphic copies cleanly.
    """
    tot = k_n + t_n
    adj = [set() for _ in range(tot)]
    for u, v in core_edges:
        adj[u].add(v)
        adj[v].add(u)
    labels = [(0 if v < k_n else 1, len(adj[v])) for v in range(tot)]
    for _ in range(4):
        new_labels = []
        for v in range(tot):
            nbr_sig = tuple(sorted(labels[u] for u in adj[v]))
            new_labels.append((labels[v], nbr_sig))
        uniq = {sig: idx for idx, sig in enumerate(sorted(set(new_labels)))}
        labels = [uniq[s] for s in new_labels]
    # Canonical signature by sorting K vertices and E^+ vertices by WL label + BFS tie-break
    order_k = sorted(range(k_n), key=lambda v: (labels[v], len(adj[v])))
    order_z = sorted(range(k_n, tot), key=lambda v: (labels[v], tuple(sorted(labels[u] for u in adj[v]))))
    # Compute WL multiset signature (fast exact dedup key up to isomorphism class on small cores)
    edge_wl = tuple(sorted((min(labels[u], labels[v]), max(labels[u], labels[v])) for u, v in core_edges))
    return (k_n, t_n, tuple(sorted(labels)), edge_wl, len(order_k), len(order_z))


def run_part25b(rng: random.Random, pool):
    t0 = time.monotonic()
    print("[25B] Harvesting 200+ deduped Source-BAD cores (K_0, E^+(K_0))...")

    cores = []
    seen_keys = set()

    def _harvest_from_graph(src_label: str, nn: int, es: list[tuple[int, int]], order: list[int]):
        st = make_state(nn, es, order)
        if not is_deg2_top_rank(nn, es, st):
            return
        for cid in range(len(st["comps"])):
            if st["sym_counts"][cid] % 2 != 1:
                continue
            if not is_source_l_comp(st, cid):
                continue
            kverts = st["comps"][cid]
            kset = set(kverts)
            # Build H(K_0) = K_0 union E^+(K_0)
            zverts = [
                x for x in range(nn)
                if (x not in kset)
                and len(st["back_nbrs"][x]) == 2
                and st["back_nbrs"][x][0] in kset
                and st["back_nbrs"][x][1] in kset
            ]
            # Sort K by rank ascending, Z by rank ascending
            k_sorted = sorted(kverts, key=lambda v: st["rank"][v])
            z_sorted = sorted(zverts, key=lambda v: st["rank"][v])
            vmap = {v: i for i, v in enumerate(k_sorted)}
            for j, z in enumerate(z_sorted):
                vmap[z] = len(k_sorted) + j

            e_k = [(u, v) for u, v in es if u in kset and v in kset]
            e_cross = []
            for z in z_sorted:
                y1, y2 = st["back_nbrs"][z]
                e_cross.append((y1, z))
                e_cross.append((y2, z))
            # Check exact SourceLComp equation |E(K)| + |E^+| = 2|K| & |E^+| >= 3 odd
            k_cnt = len(k_sorted)
            t_cnt = len(z_sorted)
            assert len(e_k) + t_cnt == 2 * k_cnt, (
                f"Equation failed on {src_label}: {len(e_k)}+{t_cnt} != 2*{k_cnt}"
            )
            assert t_cnt >= 3 and t_cnt % 2 == 1

            h_edges = normalize_edges([(vmap[u], vmap[v]) for u, v in (e_k + e_cross)])
            h_n = k_cnt + t_cnt
            degs_h = graph_degrees(h_n, h_edges)
            assert all(degs_h[v] == 4 for v in range(k_cnt))
            assert all(degs_h[v] == 2 for v in range(k_cnt, h_n))

            ckey = _canonical_core_key(k_cnt, t_cnt, h_edges)
            if ckey not in seen_keys:
                seen_keys.add(ckey)
                adj_h = [set() for _ in range(h_n)]
                for u, v in h_edges:
                    adj_h[u].add(v)
                    adj_h[v].add(u)
                # Count Twin-C4 inside core (two z in Z sharing same {y1, y2})
                z_pairs = Counter(tuple(sorted(adj_h[z])) for z in range(k_cnt, h_n))
                has_twinc4_eplus = any(c >= 2 for c in z_pairs.values())
                cores.append({
                    "source": src_label,
                    "k_size": k_cnt,
                    "e_k_size": len(e_k),
                    "eplus_size": t_cnt,
                    "h_n": h_n,
                    "h_edges": h_edges,
                    "has_twinc4_in_eplus": has_twinc4_eplus,
                })

    # Harvest from pool graphs (deterministic + up to 5 random deg2_top orders on smaller ones)
    for grp, nm, nn, es in pool:
        if nn > 42:
            continue
        _harvest_from_graph(nm, nn, es, deg2_top_order(nn, es))
        if len(cores) < 160 and nn <= 32:
            for r_i in range(4):
                _harvest_from_graph(f"{nm}#r{r_i}", nn, es, random_deg2_top_order(nn, es, rng))
        if len(cores) >= 180:
            break

    # Generate additional clean synthetic source cores (both |E^+|=3 and |E^+|=5,7,9; with and without Twin-C4)
    gen_idx = 0
    while len(cores) < 250 and gen_idx < 1200:
        gen_idx += 1
        t_v2 = rng.choice([3, 3, 5, 5, 7, 9])
        k = rng.randint(max(t_v2 + 2, 6), 16)
        allow_tc4 = (gen_idx % 3 == 0)
        res = gen_subdivided_core_even24(k, t_v2, allow_twinc4=allow_tc4, rng=rng)
        if res is None:
            continue
        gn, ge = res
        _harvest_from_graph(f"synth_t{t_v2}_{gen_idx}", gn, ge, deg2_top_order(gn, ge))

    assert len(cores) >= 200, f"Expected >=200 Source-BAD cores, got {len(cores)}"
    print(f"[25B] Auditing SourceBadEscape (dual SAT Cadical195+Glucose42) on {len(cores)} cores...")

    summary_by_eplus = {
        "eplus_eq_3": {"total": 0, "all_work": 0, "some_work": 0, "zero_work": 0, "total_pins_tested": 0, "total_pins_sat": 0},
        "eplus_ge_5": {"total": 0, "all_work": 0, "some_work": 0, "zero_work": 0, "total_pins_tested": 0, "total_pins_sat": 0},
    }
    twinc4_free_stats = {"total": 0, "all_work": 0, "some_work": 0, "zero_work": 0}
    zero_work_witnesses = []
    partial_witness_samples = []
    b1_parity_checked = 0
    non_triangle_pins_tested = 0
    non_triangle_pins_sat = 0
    triangle_pins_tested = 0
    triangle_pins_sat = 0

    for c_idx, core in enumerate(cores):
        h_n = core["h_n"]
        h_es = core["h_edges"]
        k_cnt = core["k_size"]
        t_cnt = core["eplus_size"]
        z_verts = list(range(k_cnt, h_n))
        h_es_set = set(h_es)
        adj_core = adj_list(h_n, h_es)

        # Check all-bichromatic is UNSAT (sanity check on every 10th core)
        if c_idx % 15 == 0:
            def _add_all_bichrom(S, zv=z_verts):
                for z in zv:
                    S.add_bichrom_deg2_clause(z)
                return []
            sat_all_bi, _ = dual_solve_sat(h_n, h_es, _add_all_bichrom)
            assert not sat_all_bi, f"Odd BAD core {core['source']} should not allow all-Z bichrom"

        working_pins = 0
        failed_pins = []
        failed_pins_tri = []
        for i_pos, z_pin in enumerate(z_verts):
            other_zs = [z for z in z_verts if z != z_pin]
            y1, y2 = adj_core[z_pin][0][0], adj_core[z_pin][1][0]
            is_tri_pin = (min(y1, y2), max(y1, y2)) in h_es_set

            def _add_source_escape(S, zp=z_pin, ozs=other_zs, col_bit=0):
                rz, bz = S.deg2_mono_vars(zp)
                for zj in ozs:
                    S.add_bichrom_deg2_clause(zj)
                return [rz if col_bit == 0 else bz]

            def _chk_escape(col_arr, h_es_=h_es, zp=z_pin, ozs=other_zs):
                adj_loc = adj_list(h_n, h_es_)
                if not is_deg2_mono_color(adj_loc, col_arr, zp, 0):
                    return False
                for zj in ozs:
                    e1, e2 = adj_loc[zj][0][1], adj_loc[zj][1][1]
                    if col_arr[e1] == col_arr[e2]:
                        return False
                return True

            sat_i, _ = dual_solve_sat(
                h_n, h_es,
                lambda S, zp=z_pin, ozs=other_zs: _add_source_escape(S, zp, ozs, 0),
                check_fn=_chk_escape,
            )
            # Verify color symmetry (a=1 gives identical SAT) on first 30 cores
            if c_idx < 30 and i_pos == 0:
                sat_b1, _ = dual_solve_sat(
                    h_n, h_es,
                    lambda S, zp=z_pin, ozs=other_zs: _add_source_escape(S, zp, ozs, 1),
                )
                assert sat_b1 == sat_i
                b1_parity_checked += 1

            if is_tri_pin:
                triangle_pins_tested += 1
                if sat_i:
                    triangle_pins_sat += 1
            else:
                non_triangle_pins_tested += 1
                if sat_i:
                    non_triangle_pins_sat += 1

            if sat_i:
                working_pins += 1
            else:
                failed_pins.append(i_pos)
                failed_pins_tri.append(is_tri_pin)

        bucket_key = "eplus_eq_3" if t_cnt == 3 else "eplus_ge_5"
        b = summary_by_eplus[bucket_key]
        b["total"] += 1
        b["total_pins_tested"] += t_cnt
        b["total_pins_sat"] += working_pins
        if working_pins == t_cnt:
            b["all_work"] += 1
        if working_pins >= 1:
            b["some_work"] += 1
        if working_pins == 0:
            b["zero_work"] += 1
            zero_work_witnesses.append({
                "source": core["source"],
                "k_size": k_cnt,
                "eplus_size": t_cnt,
                "edges": h_es,
            })

        if not core["has_twinc4_in_eplus"]:
            twinc4_free_stats["total"] += 1
            if working_pins == t_cnt:
                twinc4_free_stats["all_work"] += 1
            if working_pins >= 1:
                twinc4_free_stats["some_work"] += 1
            if working_pins == 0:
                twinc4_free_stats["zero_work"] += 1

        if 0 < working_pins < t_cnt and len(partial_witness_samples) < 10:
            entry_p = {
                "source": core["source"],
                "k_size": k_cnt,
                "eplus_size": t_cnt,
                "working_pins": working_pins,
                "failed_pin_indices": failed_pins,
                "failed_pins_are_triangles": all(failed_pins_tri),
                "has_twinc4_in_eplus": core["has_twinc4_in_eplus"],
            }
            if len(partial_witness_samples) < 3:
                entry_p["edges"] = h_es
            partial_witness_samples.append(entry_p)

    tot_cores = len(cores)
    tot_all = summary_by_eplus["eplus_eq_3"]["all_work"] + summary_by_eplus["eplus_ge_5"]["all_work"]
    tot_some = summary_by_eplus["eplus_eq_3"]["some_work"] + summary_by_eplus["eplus_ge_5"]["some_work"]
    tot_zero = summary_by_eplus["eplus_eq_3"]["zero_work"] + summary_by_eplus["eplus_ge_5"]["zero_work"]
    elapsed = round(time.monotonic() - t0, 2)
    print(
        f"[25B] Done in {elapsed}s: cores={tot_cores}, all_pins={tot_all}/{tot_cores}, "
        f"exists_pin={tot_some}/{tot_cores}, non_tri={non_triangle_pins_sat}/{non_triangle_pins_tested}, zero_work={tot_zero}"
    )
    return {
        "runtime_sec": elapsed,
        "total_cores": tot_cores,
        "eplus_equation_verified_all": tot_cores,
        "dual_solver_parity": "100% Cadical195 == Glucose42",
        "color_symmetry_checked_first_pins": b1_parity_checked,
        "non_triangle_pins_tested": non_triangle_pins_tested,
        "non_triangle_pins_sat": non_triangle_pins_sat,
        "triangle_pins_tested": triangle_pins_tested,
        "triangle_pins_sat": triangle_pins_sat,
        "overall": {
            "total_cores": tot_cores,
            "forall_e_i_sat": tot_all,
            "exists_e_i_sat": tot_some,
            "zero_e_i_unsat": tot_zero,
        },
        "by_eplus_size": summary_by_eplus,
        "twinc4_free_cores": twinc4_free_stats,
        "partial_witness_samples": partial_witness_samples,
        "zero_work_witnesses": zero_work_witnesses,
    }


# ---------------------------------------------------------------------------
# Part 25C: P8+ Torture Test (250+ Multi-BAD) & Pin-Forest + Swap Stress (600+)
# ---------------------------------------------------------------------------


def _run_classified_swap_loop(
    nn: int,
    es: list[tuple[int, int]],
    col: list[int],
    st: dict,
    mono: set[int],
    max_steps: int = 16,
) -> tuple[bool, list[int], list[str], int, int, int]:
    """Iteratively apply find_classified_alt_swap until c0 == 0 or budget exhausted."""
    cur = list(col)
    c_cur, _ = count_cycles(nn, es, cur)
    kinds = []
    max_plen = 0
    steps = 0
    big_budget_used = 0
    while c_cur > 0 and steps < max_steps:
        ok_s, col_new, plen, skind = find_classified_alt_swap(nn, es, cur, st, mono)
        if not ok_s:
            ok_s, col_new, plen, skind = find_classified_alt_swap(
                nn, es, cur, st, mono, max_len=40, max_checks=200000
            )
            if ok_s:
                big_budget_used += 1
        if not ok_s:
            return False, cur, kinds, steps, max_plen, big_budget_used
        c_next, _ = count_cycles(nn, es, col_new)
        assert c_next < c_cur, f"Swap {skind} did not decrease cycles ({c_next} vs {c_cur})"
        cur = col_new
        c_cur = c_next
        kinds.append(skind)
        max_plen = max(max_plen, plen)
        steps += 1
    if c_cur == 0:
        assert verify_2lf(nn, es, cur)[0]
        return True, cur, kinds, steps, max_plen, big_budget_used
    return False, cur, kinds, steps, max_plen, big_budget_used


def run_part25c(rng: random.Random, pool, bench):
    t0 = time.monotonic()

    # 25C.1: Build >= 250 fresh multi-BAD adversarial graphs (n <= 40) under deg2_top / 2deg orders
    print("[25C] Running P8+ torture test across >= 250 multi-BAD graphs (n<=40)...")
    p8_cases = []
    seen_p8 = set()

    # Collect multi-BAD states from pool (prioritizing nonmax survivors, barriers, g82, stacked, glued, native)
    # Test multiple random deg2_top orders / 2deg orders to guarantee len(init_bads) >= 2!
    candidate_graphs = [g for g in pool if g[2] <= 40]
    rng.shuffle(candidate_graphs)

    # First ensure barriers, 12 survivors, b21, g82 tubes are tested first if multi-BAD
    priority = [
        g for g in candidate_graphs
        if g[0].startswith(("surv_", "barrier", "g82", "glued_", "stacked_", "tight_v2"))
    ]
    others = [g for g in candidate_graphs if not g[0].startswith(("surv_", "barrier", "g82", "glued_", "stacked_", "tight_v2"))]
    ordered_cands = priority + others

    for grp, nm, nn, es in ordered_cands:
        if len(p8_cases) >= 280:
            break
        ords = [deg2_top_order(nn, es)] + [random_deg2_top_order(nn, es, rng) for _ in range(3)]
        for oi, ord_cand in enumerate(ords):
            st = make_state(nn, es, ord_cand)
            bads = current_bad(st, st["init_parity"])
            if len(bads) >= 2:
                key = (nn, tuple(es), tuple(ord_cand))
                if key not in seen_p8:
                    seen_p8.add(key)
                    p8_cases.append((grp, f"{nm}#o{oi}", nn, es, ord_cand, len(bads)))
                    break

    # If still under 270, glue two tight/subdiv graphs to produce guaranteed 2+ BAD components
    extra_g = 0
    small_with_bads = [g for g in pool if g[2] <= 19]
    while len(p8_cases) < 275 and extra_g < 600 and len(small_with_bads) >= 2:
        extra_g += 1
        _, _, n1, e1 = rng.choice(small_with_bads)
        _, _, n2, e2 = rng.choice(small_with_bads)
        if n1 + n2 - 1 > 40:
            continue
        res = glue_even24_components((n1, e1), (n2, e2), rng)
        if res is None:
            continue
        gn, ge = res
        ord_g = random_deg2_top_order(gn, ge, rng)
        st = make_state(gn, ge, ord_g)
        bads = current_bad(st, st["init_parity"])
        if len(bads) >= 2:
            key = (gn, tuple(ge), tuple(ord_g))
            if key not in seen_p8:
                seen_p8.add(key)
                p8_cases.append(("adv_multi_bad_glue", f"mb_glue_{extra_g}", gn, ge, ord_g, len(bads)))

    assert len(p8_cases) >= 250, f"Expected >=250 multi-BAD cases, got {len(p8_cases)}"

    p8_counts = Counter()
    p8_dfs_max = 0
    p8_anomalies = []
    bad_hist = Counter()

    for grp, nm, nn, es, ord_cand, nbads in p8_cases:
        bad_hist[str(nbads)] += 1
        status, visited = upward_eplus_backtrack_sat(nn, es, ord_cand, max_dfs_nodes=250)
        p8_counts[status] += 1
        if visited > p8_dfs_max:
            p8_dfs_max = visited
        if status in ("ALL_UNSAT", "CAPPED"):
            p8_anomalies.append({
                "group": grp,
                "name": nm,
                "n": nn,
                "m": len(es),
                "init_bads": nbads,
                "status": status,
                "visited": visited,
            })

    print(
        f"[25C] P8+ done in {round(time.monotonic() - t0, 2)}s: "
        f"{dict(p8_counts)} (max_dfs={p8_dfs_max})"
    )

    # 25C.2: Pin-Forest mode comparison + _run_classified_swap_loop stress across >= 650 graphs
    # Include general maxDeg in {3,4} benchmarks deduplicated with {2,4}-reg pool!
    print("[25C] Comparing Pin-Forest modes + classified alt-trail swap loops across >= 650 graphs...")
    stress_pool = []
    seen_sp = set()
    for grp, nm, nn, es in bench:
        es_n = normalize_edges(es)
        if not is_2_degenerate(nn, es_n)[0]:
            continue
        degs_n = graph_degrees(nn, es_n)
        if not (3 <= max(degs_n) <= 4):
            continue
        k = (nn, tuple(es_n))
        if k not in seen_sp:
            seen_sp.add(k)
            stress_pool.append((f"bench_{grp}", nm, nn, es_n))
    for grp, nm, nn, es in pool:
        if len(stress_pool) >= 680:
            break
        k = (nn, tuple(es))
        if k not in seen_sp:
            seen_sp.add(k)
            stress_pool.append((grp, nm, nn, es))
    assert len(stress_pool) >= 650

    mode_stats = {
        "first": {"c0_zero": 0, "c0_pos": 0, "all_escape_or_twin": 0, "all_strict_upward_or_twin": 0},
        "smart_eplus": {"c0_zero": 0, "c0_pos": 0, "all_escape_or_twin": 0, "all_strict_upward_or_twin": 0},
        "twin_then_min_rank": {"c0_zero": 0, "c0_pos": 0, "all_escape_or_twin": 0, "all_strict_upward_or_twin": 0},
        "twin_nontri_min_rank": {"c0_zero": 0, "c0_pos": 0, "all_escape_or_twin": 0, "all_strict_upward_or_twin": 0},
    }
    swap_kinds_twin = Counter()
    swap_kinds_twin_nontri = Counter()
    swap_kinds_first = Counter()
    swap_fails_twin = 0
    swap_fails_twin_nontri = 0
    swap_fails_first = 0
    big_budget_first = 0
    big_budget_twin = 0
    big_budget_twin_nontri = 0
    max_swap_steps_first = 0
    max_swap_steps_twin = 0
    max_swap_steps_twin_nontri = 0
    max_swap_plen_first = 0
    max_swap_plen_twin = 0
    max_swap_plen_twin_nontri = 0
    c0_pos_cases_for_25d = []

    for grp, nm, nn, es in stress_pool:
        ord0 = deg2_top_order(nn, es)

        # first
        col_f, mono_f, st_f, c0_f = build_pin_forest_smart(nn, es, ord0, mode="first")
        esc_f = classify_pin_escapes(nn, es, st_f, mono_f, col_f)
        if c0_f == 0:
            mode_stats["first"]["c0_zero"] += 1
        else:
            mode_stats["first"]["c0_pos"] += 1
            ok_s, _col_new, kinds_l, steps_u, plen_m, bb_u = _run_classified_swap_loop(nn, es, col_f, st_f, mono_f)
            big_budget_first += bb_u
            max_swap_steps_first = max(max_swap_steps_first, steps_u)
            max_swap_plen_first = max(max_swap_plen_first, plen_m)
            if ok_s:
                for sk in kinds_l:
                    swap_kinds_first[sk] += 1
            else:
                swap_fails_first += 1
            c0_pos_cases_for_25d.append({
                "group": grp, "name": nm, "n": nn, "edges": es, "order": ord0,
                "mode": "first", "c0": c0_f, "mono": sorted(mono_f),
            })
        if esc_f["all_pins_escape_or_twin"]:
            mode_stats["first"]["all_escape_or_twin"] += 1
        if esc_f["all_pins_strict_upward_or_twin"]:
            mode_stats["first"]["all_strict_upward_or_twin"] += 1

        # smart_eplus
        col_s, mono_s, st_s, c0_s = build_pin_forest_smart(nn, es, ord0, mode="smart_eplus")
        esc_s = classify_pin_escapes(nn, es, st_s, mono_s, col_s)
        if c0_s == 0:
            mode_stats["smart_eplus"]["c0_zero"] += 1
        else:
            mode_stats["smart_eplus"]["c0_pos"] += 1
        if esc_s["all_pins_escape_or_twin"]:
            mode_stats["smart_eplus"]["all_escape_or_twin"] += 1
        if esc_s["all_pins_strict_upward_or_twin"]:
            mode_stats["smart_eplus"]["all_strict_upward_or_twin"] += 1

        # twin_then_min_rank
        col_t, mono_t, st_t, c0_t = build_pin_forest_twin_then_min_rank(nn, es, ord0, avoid_triangles=False)
        esc_t = classify_pin_escapes(nn, es, st_t, mono_t, col_t)
        if c0_t == 0:
            mode_stats["twin_then_min_rank"]["c0_zero"] += 1
        else:
            mode_stats["twin_then_min_rank"]["c0_pos"] += 1
            ok_s, _col_new, kinds_l, steps_u, plen_m, bb_u = _run_classified_swap_loop(nn, es, col_t, st_t, mono_t)
            big_budget_twin += bb_u
            max_swap_steps_twin = max(max_swap_steps_twin, steps_u)
            max_swap_plen_twin = max(max_swap_plen_twin, plen_m)
            if ok_s:
                for sk in kinds_l:
                    swap_kinds_twin[sk] += 1
            else:
                swap_fails_twin += 1
            c0_pos_cases_for_25d.append({
                "group": grp, "name": nm, "n": nn, "edges": es, "order": ord0,
                "mode": "twin_then_min_rank", "c0": c0_t, "mono": sorted(mono_t),
            })
        if esc_t["all_pins_escape_or_twin"]:
            mode_stats["twin_then_min_rank"]["all_escape_or_twin"] += 1
        if esc_t["all_pins_strict_upward_or_twin"]:
            mode_stats["twin_then_min_rank"]["all_strict_upward_or_twin"] += 1

        # twin_nontri_min_rank
        col_t2, mono_t2, st_t2, c0_t2 = build_pin_forest_twin_then_min_rank(nn, es, ord0, avoid_triangles=True)
        esc_t2 = classify_pin_escapes(nn, es, st_t2, mono_t2, col_t2)
        if c0_t2 == 0:
            mode_stats["twin_nontri_min_rank"]["c0_zero"] += 1
        else:
            mode_stats["twin_nontri_min_rank"]["c0_pos"] += 1
            ok_s, _col_new, kinds_l, steps_u, plen_m, bb_u = _run_classified_swap_loop(nn, es, col_t2, st_t2, mono_t2)
            big_budget_twin_nontri += bb_u
            max_swap_steps_twin_nontri = max(max_swap_steps_twin_nontri, steps_u)
            max_swap_plen_twin_nontri = max(max_swap_plen_twin_nontri, plen_m)
            if ok_s:
                for sk in kinds_l:
                    swap_kinds_twin_nontri[sk] += 1
            else:
                swap_fails_twin_nontri += 1
            c0_pos_cases_for_25d.append({
                "group": grp, "name": nm, "n": nn, "edges": es, "order": ord0,
                "mode": "twin_nontri_min_rank", "c0": c0_t2, "mono": sorted(mono_t2),
            })
        if esc_t2["all_pins_escape_or_twin"]:
            mode_stats["twin_nontri_min_rank"]["all_escape_or_twin"] += 1
        if esc_t2["all_pins_strict_upward_or_twin"]:
            mode_stats["twin_nontri_min_rank"]["all_strict_upward_or_twin"] += 1

    elapsed = round(time.monotonic() - t0, 2)
    print(
        f"[25C] Done in {elapsed}s: P8+={dict(p8_counts)} (max_dfs={p8_dfs_max}), "
        f"stress={len(stress_pool)}, twin_c0_zero={mode_stats['twin_then_min_rank']['c0_zero']}/{len(stress_pool)}, "
        f"twin_nontri_c0_zero={mode_stats['twin_nontri_min_rank']['c0_zero']}/{len(stress_pool)}, "
        f"swap_fails=(first:{swap_fails_first}, twin:{swap_fails_twin}, nontri:{swap_fails_twin_nontri})"
    )
    return {
        "runtime_sec": elapsed,
        "p8_plus_torture": {
            "total_multi_bad_cases": len(p8_cases),
            "status_counts": dict(p8_counts),
            "max_dfs_visited": p8_dfs_max,
            "init_bads_hist": dict(bad_hist),
            "anomalies": p8_anomalies,
        },
        "pin_forest_stress": {
            "total_graphs": len(stress_pool),
            "mode_stats": mode_stats,
            "swap_first_kinds": dict(swap_kinds_first),
            "swap_first_fails": swap_fails_first,
            "big_budget_first": big_budget_first,
            "max_swap_steps_first": max_swap_steps_first,
            "max_swap_plen_first": max_swap_plen_first,
            "swap_twin_kinds": dict(swap_kinds_twin),
            "swap_twin_fails": swap_fails_twin,
            "big_budget_twin": big_budget_twin,
            "max_swap_steps_twin": max_swap_steps_twin,
            "max_swap_plen_twin": max_swap_plen_twin,
            "swap_twin_nontri_kinds": dict(swap_kinds_twin_nontri),
            "swap_twin_nontri_fails": swap_fails_twin_nontri,
            "big_budget_twin_nontri": big_budget_twin_nontri,
            "max_swap_steps_twin_nontri": max_swap_steps_twin_nontri,
            "max_swap_plen_twin_nontri": max_swap_plen_twin_nontri,
        },
    }, c0_pos_cases_for_25d


# ---------------------------------------------------------------------------
# Part 25D: Phase 26 Bridge on All c0 > 0 Failures from Part 25C
# ---------------------------------------------------------------------------


def solve_pinforest_constraints_sat(
    n: int, edges: list[tuple[int, int]], back_nbrs: list[list[int]], mono: set[int]
) -> tuple[bool, list[int] | None]:
    """
    Dual-solver check whether there exists a 2-LF coloring satisfying:
      - every w not in mono with |back_nbrs[w]|=2 has back-edges OPPOSITE colors,
      - every x in mono has |back_nbrs[x]|=2 and back-edges SAME color.
    Uses raw edge-variable clauses (works for any deg_G in {2, 3, 4}).
    """
    emap = {(min(u, v), max(u, v)): idx for idx, (u, v) in enumerate(edges)}

    def _add_pf(S):
        for w in range(n):
            if len(back_nbrs[w]) != 2:
                continue
            y1, y2 = back_nbrs[w]
            e1 = emap[(min(w, y1), max(w, y1))] + 1
            e2 = emap[(min(w, y2), max(w, y2))] + 1
            if w in mono:
                S.solver.add_clause([e1, -e2])
                S.solver.add_clause([-e1, e2])
            else:
                S.solver.add_clause([e1, e2])
                S.solver.add_clause([-e1, -e2])
        return []

    def _chk_pf(col):
        for w in range(n):
            if len(back_nbrs[w]) != 2:
                continue
            y1, y2 = back_nbrs[w]
            c1 = col[emap[(min(w, y1), max(w, y1))]]
            c2 = col[emap[(min(w, y2), max(w, y2))]]
            if w in mono and c1 != c2:
                return False
            if w not in mono and c1 == c2:
                return False
        return True

    return dual_solve_sat(n, edges, _add_pf, check_fn=_chk_pf)


def test_1pin_swap_in_eplus(
    n: int, edges: list[tuple[int, int]], st: dict, mono: set[int]
) -> dict:
    """
    Try replacing a single pin x in M with another x' in E^+(K_x) (keeping M_new valid
    for all components' parities & acyclicity).
    Note: removing x from E^+(K_x) removes its parity toggle at K_x AND at comp(x) if deg_G[x]=4;
    we test all x in mono -> any x' in E^+(comp_of_pin) that preserves final all_deg4 parities = 0.
    Wait: simpler exact characterization: map each x in mono to the BAD cid that picked x!
    """
    deg_G = st["deg_G"]
    comp_id = st["comp_id"]
    all_deg4 = st["all_deg4"]
    back_nbrs = st["back_nbrs"]

    # Reconstruct which cid was resolved by each x in mono if needed:
    # A valid upward pin set M' has size <= len(mono) (or exact 1-swap of one x -> x' in E^+(K)).
    # For each K whose E^+(K) intersects mono: try swapping x in mono cap E^+(K) -> x' in E^+(K) \ mono!
    mono_sorted = sorted(mono)
    found_same_parity_sat = False
    found_any_1swap_sat = False
    swap_witness = None

    for cid in range(len(st["comps"])):
        kset = set(st["comps"][cid])
        eplus_k = [
            z for z in range(n)
            if z not in kset
            and len(back_nbrs[z]) == 2
            and back_nbrs[z][0] in kset
            and back_nbrs[z][1] in kset
        ]
        pins_here = [x for x in eplus_k if x in mono]
        if not pins_here:
            continue
        for x in pins_here:
            for xp in eplus_k:
                if xp == x or xp in mono:
                    continue
                m_new = (mono - {x}) | {xp}
                # Check if parity constraint still holds on all all_deg4 components!
                par = list(st["init_parity"])
                # Each pin in m_new must toggle its parent K plus cx if deg_G==4
                # Verify cx match or re-solve cascade parity cleanly:
                same_target_parity = (
                    (deg_G[x] == 2 and deg_G[xp] == 2)
                    or (deg_G[x] == 4 and deg_G[xp] == 4 and comp_id[x] == comp_id[xp])
                )
                sat_sw, col_sw = solve_pinforest_constraints_sat(n, edges, back_nbrs, m_new)
                if sat_sw:
                    found_any_1swap_sat = True
                    if same_target_parity:
                        found_same_parity_sat = True
                        swap_witness = (cid, x, xp, "exact_parity_preserving")
                        break
                    elif swap_witness is None:
                        swap_witness = (cid, x, xp, "general_1swap")
            if found_same_parity_sat:
                break
        if found_same_parity_sat:
            break

    return {
        "sat_exact_parity_1swap": found_same_parity_sat,
        "sat_any_1swap_in_eplus": found_any_1swap_sat,
        "swap_witness": swap_witness,
    }


def search_strict_pinforest_escape(
    n: int, edges: list[tuple[int, int]], order: list[int], max_dfs: int = 250
) -> dict:
    """
    Search upward cascade pin-sets M* resolving all BAD components and check whether
    some 2-LF coloring satisfies `hasTwoLF_of_pin_forest_twin_or_escape_fin`!
    Prioritizes non-triangle pins (y_edge = 0) before triangle pins.
    """
    st = make_state(n, edges, order)
    back_nbrs = st["back_nbrs"]
    rank = st["rank"]
    deg_G = st["deg_G"]
    adj_set = [set() for _ in range(n)]
    for u, v in edges:
        adj_set[u].add(v)
        adj_set[v].add(u)

    visited = [0]
    found_sat_m = False
    found_strict_escape = False
    found_strict_upward = False

    def _cands(cid: int, mono_set: set[int]):
        cs = upward_eplus_candidates(st, cid, mono_set)
        def _k(x: int):
            y1, y2 = back_nbrs[x]
            y_edge = 1 if y2 in adj_set[y1] else 0
            return (y_edge, 0 if deg_G[x] == 2 else 1, rank[x])
        cs.sort(key=_k)
        return cs

    def dfs(parity, mono_fs: frozenset):
        nonlocal found_sat_m, found_strict_escape, found_strict_upward
        if visited[0] >= max_dfs or (found_strict_escape and found_strict_upward):
            return
        visited[0] += 1
        bads = current_bad(st, parity)
        if not bads:
            sat_m, col_m = solve_pinforest_constraints_sat(n, edges, back_nbrs, set(mono_fs))
            if sat_m:
                found_sat_m = True
                esc = classify_pin_escapes(n, edges, st, set(mono_fs), col_m)
                if esc["all_pins_escape_or_twin"]:
                    found_strict_escape = True
                if esc["all_pins_strict_upward_or_twin"]:
                    found_strict_upward = True
            return
        cid = bads[0]
        for x in _cands(cid, set(mono_fs)):
            dfs(apply_pin(st, parity, cid, x), mono_fs | {x})
            if found_strict_escape and found_strict_upward:
                return

    dfs(st["init_parity"], frozenset())
    return {
        "dfs_visited": visited[0],
        "capped": visited[0] >= max_dfs,
        "exists_M_pinforest_sat": found_sat_m,
        "exists_M_strict_pinforest_escape": found_strict_escape,
        "exists_M_strict_upward_or_twin": found_strict_upward,
    }


def _reconstruct_pin_map(st: dict, mono: set[int]) -> tuple[dict[int, int], list[bool]]:
    """Map each pin x in mono back to its unique resolved L-component cid."""
    pin_of_comp = {}
    is_pin = [False] * len(st["rank"])
    for x in mono:
        y1 = st["back_nbrs"][x][0]
        cid = st["comp_id"][y1]
        pin_of_comp[cid] = x
        if st["deg_G"][x] == 4:
            is_pin[x] = True
    assert len(pin_of_comp) == len(mono)
    return pin_of_comp, is_pin


def run_part25d(rng: random.Random, pool, c0_pos_cases_25c: list[dict]):
    t0 = time.monotonic()
    # Deduplicate (graph, order, mode) failures from Part 25C
    # AND collect extra c0>0 failure stress cases using random deg2_top orders if needed
    targets = list(c0_pos_cases_25c)
    seen_targets = {(c["name"], c["mode"], tuple(c["order"])) for c in targets}

    # Add up to 20 extra random-order c0>0 cases from pool to ensure thick 25D testing
    extra_added = 0
    for grp, nm, nn, es in pool[:120]:
        if extra_added >= 20 or len(targets) >= 90:
            break
        for r_i in range(4):
            r_ord = random_deg2_top_order(nn, es, rng)
            _, mono_t, _, c0_t = build_pin_forest_twin_then_min_rank(nn, es, r_ord)
            if c0_t > 0:
                k = (f"{nm}#r{r_i}", "twin_then_min_rank", tuple(r_ord))
                if k not in seen_targets:
                    seen_targets.add(k)
                    targets.append({
                        "group": grp, "name": f"{nm}#r{r_i}", "n": nn, "edges": es,
                        "order": r_ord, "mode": "twin_then_min_rank_rand",
                        "c0": c0_t, "mono": sorted(mono_t),
                    })
                    extra_added += 1
                    break

    print(f"[25D] Testing Phase 26 bridge on {len(targets)} c0>0 failures ({len(c0_pos_cases_25c)} from 25C + {extra_added} random-order)...")

    stats = Counter()
    twin_mode_stats = Counter()
    twin_nontri_mode_stats = Counter()
    first_mode_stats = Counter()
    all_failed_escape_examples = []

    for rec in targets:
        nn = rec["n"]
        es = rec["edges"]
        ord0 = rec["order"]
        mono = set(rec["mono"])
        mode = rec["mode"]
        st = make_state(nn, es, ord0)

        # (1a) Same-M randomized Euler circuit re-pairing (25 randomized traversals)
        pin_of_comp, is_pin = _reconstruct_pin_map(st, mono)
        euler_zero_ok = False
        for _ in range(25):
            _ec_col, ec_c0 = _euler_color_from_pins(nn, es, st, mono, pin_of_comp, is_pin, rng_shuffle=rng)
            if ec_c0 == 0:
                euler_zero_ok = True
                break

        # (1b) Same-M Pin-Forest SAT + check PinForestEscape on returned coloring
        sat_same, col_same = solve_pinforest_constraints_sat(nn, es, st["back_nbrs"], mono)
        esc_same_ok = False
        strict_up_same_ok = False
        if sat_same:
            esc_s = classify_pin_escapes(nn, es, st, mono, col_same)
            esc_same_ok = esc_s["all_pins_escape_or_twin"]
            strict_up_same_ok = esc_s["all_pins_strict_upward_or_twin"]

        # (2) 1-pin swap in E^+(K)
        res_1swap = test_1pin_swap_in_eplus(nn, es, st, mono)

        # (3) Strict PinForestEscape search for SOME upward pin set M*
        if esc_same_ok and strict_up_same_ok:
            res_esc = {
                "dfs_visited": 0,
                "capped": False,
                "exists_M_pinforest_sat": True,
                "exists_M_strict_pinforest_escape": True,
                "exists_M_strict_upward_or_twin": True,
            }
        else:
            res_esc = search_strict_pinforest_escape(nn, es, ord0, max_dfs=250)

        is_25c_twin = mode == "twin_then_min_rank"
        is_25c_twin_nontri = mode == "twin_nontri_min_rank"
        is_25c_first = mode == "first"

        bucket = stats
        bucket["total"] += 1
        if res_esc.get("capped"):
            bucket["capped_count"] += 1
        if euler_zero_ok:
            bucket["1a_same_M_random_euler_zero"] += 1
        if sat_same:
            bucket["1b_same_M_sat"] += 1
        if esc_same_ok:
            bucket["1c_same_M_strict_escape"] += 1
        if strict_up_same_ok:
            bucket["1d_same_M_strict_upward_or_twin"] += 1
        if res_1swap["sat_exact_parity_1swap"]:
            bucket["2a_exact_parity_1pin_swap_sat"] += 1
        if res_1swap["sat_any_1swap_in_eplus"]:
            bucket["2b_any_1pin_swap_in_eplus_sat"] += 1
        if res_esc["exists_M_pinforest_sat"]:
            bucket["3a_some_M_pinforest_sat"] += 1
        if res_esc["exists_M_strict_pinforest_escape"]:
            bucket["3b_some_M_strict_pinforest_escape"] += 1
        if res_esc["exists_M_strict_upward_or_twin"]:
            bucket["3c_some_M_strict_upward_or_twin"] += 1

        if is_25c_twin:
            twin_mode_stats["total"] += 1
            if res_esc.get("capped"):
                twin_mode_stats["capped_count"] += 1
            if euler_zero_ok:
                twin_mode_stats["1a_same_M_random_euler_zero"] += 1
            if sat_same:
                twin_mode_stats["1b_same_M_sat"] += 1
            if esc_same_ok:
                twin_mode_stats["1c_same_M_strict_escape"] += 1
            if strict_up_same_ok:
                twin_mode_stats["1d_same_M_strict_upward_or_twin"] += 1
            if res_1swap["sat_any_1swap_in_eplus"]:
                twin_mode_stats["2b_any_1pin_swap_in_eplus_sat"] += 1
            if res_esc["exists_M_pinforest_sat"]:
                twin_mode_stats["3a_some_M_pinforest_sat"] += 1
            if res_esc["exists_M_strict_pinforest_escape"]:
                twin_mode_stats["3b_some_M_strict_pinforest_escape"] += 1
            if res_esc["exists_M_strict_upward_or_twin"]:
                twin_mode_stats["3c_some_M_strict_upward_or_twin"] += 1
        elif is_25c_twin_nontri:
            twin_nontri_mode_stats["total"] += 1
            if res_esc.get("capped"):
                twin_nontri_mode_stats["capped_count"] += 1
            if euler_zero_ok:
                twin_nontri_mode_stats["1a_same_M_random_euler_zero"] += 1
            if sat_same:
                twin_nontri_mode_stats["1b_same_M_sat"] += 1
            if esc_same_ok:
                twin_nontri_mode_stats["1c_same_M_strict_escape"] += 1
            if strict_up_same_ok:
                twin_nontri_mode_stats["1d_same_M_strict_upward_or_twin"] += 1
            if res_1swap["sat_any_1swap_in_eplus"]:
                twin_nontri_mode_stats["2b_any_1pin_swap_in_eplus_sat"] += 1
            if res_esc["exists_M_pinforest_sat"]:
                twin_nontri_mode_stats["3a_some_M_pinforest_sat"] += 1
            if res_esc["exists_M_strict_pinforest_escape"]:
                twin_nontri_mode_stats["3b_some_M_strict_pinforest_escape"] += 1
            if res_esc["exists_M_strict_upward_or_twin"]:
                twin_nontri_mode_stats["3c_some_M_strict_upward_or_twin"] += 1
        elif is_25c_first:
            first_mode_stats["total"] += 1
            if res_esc.get("capped"):
                first_mode_stats["capped_count"] += 1
            if euler_zero_ok:
                first_mode_stats["1a_same_M_random_euler_zero"] += 1
            if sat_same:
                first_mode_stats["1b_same_M_sat"] += 1
            if esc_same_ok:
                first_mode_stats["1c_same_M_strict_escape"] += 1
            if strict_up_same_ok:
                first_mode_stats["1d_same_M_strict_upward_or_twin"] += 1
            if res_1swap["sat_any_1swap_in_eplus"]:
                first_mode_stats["2b_any_1pin_swap_in_eplus_sat"] += 1
            if res_esc["exists_M_pinforest_sat"]:
                first_mode_stats["3a_some_M_pinforest_sat"] += 1
            if res_esc["exists_M_strict_pinforest_escape"]:
                first_mode_stats["3b_some_M_strict_pinforest_escape"] += 1
            if res_esc["exists_M_strict_upward_or_twin"]:
                first_mode_stats["3c_some_M_strict_upward_or_twin"] += 1

        if not res_esc["exists_M_strict_pinforest_escape"] and len(all_failed_escape_examples) < 12:
            all_failed_escape_examples.append({
                "name": rec["name"],
                "mode": mode,
                "n": nn,
                "c0": rec["c0"],
                "capped": res_esc.get("capped", False),
                "euler_zero": euler_zero_ok,
                "sat_same_M": sat_same,
                "sat_1swap": res_1swap["sat_any_1swap_in_eplus"],
                "exists_M_pinforest_sat": res_esc["exists_M_pinforest_sat"],
            })

    elapsed = round(time.monotonic() - t0, 2)
    print(
        f"[25D] Done in {elapsed}s: total={stats['total']}, capped={stats['capped_count']}, "
        f"euler_zero={stats['1a_same_M_random_euler_zero']}, same_M={stats['1b_same_M_sat']}, "
        f"1swap={stats['2b_any_1pin_swap_in_eplus_sat']}, strict_escape={stats['3b_some_M_strict_pinforest_escape']}, "
        f"strict_upward={stats['3c_some_M_strict_upward_or_twin']}"
    )
    return {
        "runtime_sec": elapsed,
        "part25c_failures_count": len(c0_pos_cases_25c),
        "extra_random_order_failures": extra_added,
        "all_targets_stats": dict(stats),
        "part25c_twin_then_min_rank_failures": dict(twin_mode_stats),
        "part25c_twin_nontri_failures": dict(twin_nontri_mode_stats),
        "part25c_first_failures": dict(first_mode_stats),
        "strict_escape_fail_examples": all_failed_escape_examples,
    }


def main() -> None:
    t_all = time.monotonic()
    rng = random.Random(SEED)
    bench, barriers, v2ind_suite, survivors_exact = load_phase20_suites()

    part25a, pool = run_part25a(rng, bench, barriers, v2ind_suite, survivors_exact)
    part25b = run_part25b(rng, pool)
    part25c, c0_pos_cases = run_part25c(rng, pool, bench)
    part25d = run_part25d(rng, pool, c0_pos_cases)

    out = {
        "phase": 25,
        "seed": SEED,
        "total_runtime_sec": round(time.monotonic() - t_all, 2),
        "part25a": part25a,
        "part25b": part25b,
        "part25c": part25c,
        "part25d": part25d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Saved Phase 25 JSON -> {OUT_PATH} in {out['total_runtime_sec']}s")


if __name__ == "__main__":
    main()
