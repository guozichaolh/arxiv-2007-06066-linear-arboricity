#!/usr/bin/env python3
"""
Phase 17 Empirical Validation & Structural Closure Audit for arXiv:2007.06066:
  Part 17A: SignNoMono, NotBothMono (Gap S2 invariant), SignNoMono + BichromAtOne/Two,
            and G17 bipartite/non-bipartite {2,4}-regular negative controls.
  Part 17B: Gap S1 (non-twin opposite-sign) & Gap S2 (Twin-C4 same-sign) exact extension
            and alternating-trail repair audit across 100+100 pivots.
  Part 17C: IsMinEvenDeg24CE structural elimination closure audit across 300+200
            2-degenerate {2,4}-regular graphs (deg2_indep, all_pivots_twinC4,
            no_suppressible_v2, no_twodeg_v2_merge, no_twinC4_tri_or_common).
  Part 17D: Explicit H126 (n=126, m=249) verification matching EvenDeg24Sparse23CE.lean,
            plus SignNoMono & plain_2lf probe on 40 smaller non-2-degenerate (2,3)-sparse
            {2,4}-regular graphs.
"""

from __future__ import annotations

import json
import os
import random
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import sat_2lf  # noqa: E402  (adds E:/oma/pylibs for pysat)
from pysat.solvers import Cadical195  # noqa: E402

from sat_2lf import (  # noqa: E402
    IncrementalTwoLF,
    adj_list,
    is_2_degenerate,
    normalize_edges,
    verify_2lf,
)
from exp_phase2_gates import graph_degrees  # noqa: E402
from exp_phase4_kempe_and_parity import add_block, M6_EDGES  # noqa: E402
from exp_phase6_l_cascade import gen_twinc4_heavy_2deg, get_13_benchmarks  # noqa: E402
from exp_phase12_sparse23_and_bridge import (  # noqa: E402
    build_valid_submatching_for_s23,
    glue_3_copies_with_x0,
    is_23_sparse_exact,
    line_graph,
    make_truncated_fragment,
)
from exp_phase13_breakthrough_probe import (  # noqa: E402
    build_named_parity_graphs,
    cross_check_plain_2lf,
    cross_check_unsat,
)
from exp_phase14_general_swap_and_closure import gen_high_girth_2deg  # noqa: E402
from exp_phase15_eulerian_orient_and_closure import (  # noqa: E402
    find_twinc4_tuples,
    gen_native_even24_graph,
    lift_to_evenDeg24,
)
from exp_phase16_alt_trail_and_even24_closure import (  # noqa: E402
    _bounded_2lf_check,
    _random_3reg,
    build_g82_2deg_witness,
    build_g82_tube,
    build_tube_k22,
)

SEED = 202617066
OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase17_sign_i2_and_mince_closure.json",
)


# ---------------------------------------------------------------------------
# SignNoMono, Graph Reduction & Alternating-Trail Helpers
# ---------------------------------------------------------------------------


def is_deg2_mono_color(adj, colors: list[int], v: int, c_val: int) -> bool:
    assert len(adj[v]) == 2
    return colors[adj[v][0][1]] == c_val and colors[adj[v][1][1]] == c_val


def check_sign_no_mono(n: int, edges: list[tuple[int, int]], colors: list[int], sigma: dict[int, int]) -> bool:
    adj = adj_list(n, edges)
    for v, sv in sigma.items():
        if len(adj[v]) == 2 and is_deg2_mono_color(adj, colors, v, sv):
            return False
    return True


def add_sign_no_mono(S: IncrementalTwoLF, sigma: dict[int, int], act: int | None = None) -> int:
    if act is None:
        act = S._new_var()
    for v, sv in sigma.items():
        assert len(S.adj[v]) == 2
        a = S.adj[v][0][1] + 1
        b = S.adj[v][1][1] + 1
        if sv == 0:
            S.solver.add_clause([-act, -a, -b])
        else:
            S.solver.add_clause([-act, a, b])
    return act


def add_not_both_mono(S: IncrementalTwoLF, u: int, w: int, a_col: int, act: int):
    ru, bu = S.deg2_mono_vars(u)
    rw, bw = S.deg2_mono_vars(w)
    if a_col == 0:
        S.solver.add_clause([-act, -ru, -rw])
    else:
        S.solver.add_clause([-act, -bu, -bw])


def solve_sign_no_mono(
    n: int,
    edges: list[tuple[int, int]],
    sigma: dict[int, int],
    extra_fn=None,
) -> tuple[bool, list[int] | None, bool]:
    """
    Solve 2-LF with SignNoMono(sigma) (+ optional extra_fn(S, act)).
    Returns (sat, colors, dual_checked). Asserts verify_2lf & check_sign_no_mono on SAT,
    and Glucose42 cross-verification on UNSAT.
    """
    with IncrementalTwoLF(n, edges, "cadical195") as Sc:
        act = add_sign_no_mono(Sc, sigma)
        if extra_fn is not None:
            extra_fn(Sc, act)
        sat, col = Sc.solve(assumptions=[act])
        if sat:
            ok, msg = verify_2lf(n, edges, col)
            assert ok, f"verify_2lf failed: {msg}"
            assert check_sign_no_mono(n, edges, col, sigma), "SignNoMono check failed on SAT"
            return True, col, False

    def _build_dual(S: IncrementalTwoLF):
        act2 = add_sign_no_mono(S, sigma)
        if extra_fn is not None:
            extra_fn(S, act2)
        return [act2]

    ok2, _ = cross_check_unsat(n, edges, _build_dual)
    assert ok2 is False
    return False, None, True


def delete_verts_relabel(
    n: int, edges: list[tuple[int, int]], remove_set: set[int]
) -> tuple[int, list[tuple[int, int]], dict[int, int]]:
    keep = [v for v in range(n) if v not in remove_set]
    vmap = {old: i for i, old in enumerate(keep)}
    new_edges = normalize_edges([(vmap[u], vmap[v]) for u, v in edges if u in vmap and v in vmap])
    return len(keep), new_edges, vmap


def suppress_deg2_graph(
    n: int, edges: list[tuple[int, int]], q: int, u: int, v: int
) -> tuple[int, list[tuple[int, int]], dict[int, int]]:
    nn, nes, vmap = delete_verts_relabel(n, edges, {q})
    nes = normalize_edges(nes + [(vmap[u], vmap[v])])
    return nn, nes, vmap


def merge_deg2_graph(
    n: int, edges: list[tuple[int, int]], q1: int, q2: int
) -> tuple[int, list[tuple[int, int]], dict[int, int]]:
    adj = adj_list(n, edges)
    q2_nbrs = [w for w, _ in adj[q2]]
    nn, nes, vmap = delete_verts_relabel(n, edges, {q2})
    for w in q2_nbrs:
        if w != q1:
            nes.append((vmap[q1], vmap[w]))
    return nn, normalize_edges(nes), vmap


def make_star_pivot_graph(
    n: int, edges: list[tuple[int, int]], v1: int, v2: int, w1: int, w2: int
) -> tuple[int, list[tuple[int, int]], dict[int, int], int]:
    nn, nes, vmap = delete_verts_relabel(n, edges, {v1, v2})
    vstar = nn
    nes = normalize_edges(nes + [(vmap[w1], vstar), (vmap[w2], vstar)])
    return nn + 1, nes, vmap, vstar


def find_twinc4_tuples_nonadj_p_w(n: int, edges: list[tuple[int, int]]) -> list[tuple[int, int, int, int]]:
    """Return all Twin-C4 tuples (v1, v2, p, w) with deg(p)=deg(w)=4, deg(v1)=deg(v2)=2."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    out = []
    for v1, v2, p, w in find_twinc4_tuples(n, edges):
        if len(adj[p]) == 4 and len(adj[w]) == 4:
            out.append((v1, v2, p, w))
    return out


def find_nontwin_pivots(n: int, edges: list[tuple[int, int]]) -> list[tuple[int, int, int, int, int]]:
    """Return non-twin pivots (u, v1, v2, w1, w2) with deg(u)=4, deg(v1)=deg(v2)=2, w1!=w2."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    out = []
    for u in range(n):
        if len(adj[u]) != 4:
            continue
        v2s = sorted(v for v in adj[u] if len(adj[v]) == 2)
        for i in range(len(v2s)):
            for j in range(i + 1, len(v2s)):
                v1, v2 = v2s[i], v2s[j]
                w1 = next(z for z in adj[v1] if z != u)
                w2 = next(z for z in adj[v2] if z != u)
                if w1 != w2:
                    out.append((u, v1, v2, w1, w2))
    return out


def build_stacked_twinc4_chain(num_blocks: int, rng: random.Random) -> tuple[int, list[tuple[int, int]]]:
    """Construct a 2-degenerate {2,4}-regular graph built by chaining Twin-C4 / deg-2 ladders."""
    edges = [(0, 2), (0, 3), (1, 2), (1, 3)]
    n = 4
    pairs = [(0, 1)]
    for _ in range(num_blocks):
        p, w = rng.choice(pairs)
        a, b = n, n + 1
        n += 2
        edges.extend([(a, p), (a, w), (b, p), (b, w)])
        # Pair (p,w) now reached deg 4 -> remove from deg-2 frontier, keep (a,b) if needed
        if (p, w) in pairs:
            pairs.remove((p, w))
        pairs.append((a, b))
    # Cap remaining deg-2 vertices pairwise by subdivision/Twin-C4 or return valid 2-degenerate {2,4}
    es = normalize_edges(edges)
    degs = graph_degrees(n, es)
    if set(degs) <= {2, 4} and is_2_degenerate(n, es)[0]:
        return n, es
    return lift_to_evenDeg24(n, es)


def build_tight_v2_eq_3_even24(L: int, rng: random.Random) -> tuple[int, list[tuple[int, int]]]:
    """Construct g82-like {2,4}-regular graphs with small independent V2."""
    n, es, _, _ = build_g82_tube(L)
    if rng.random() < 0.5:
        return n, es
    # Rewire or take base g82
    ng, eg, _, _ = build_g82_2deg_witness()
    return ng, eg


def build_part17_even24_suites(rng: random.Random):
    nat80 = []
    seen = set()
    tries = 0
    while len(nat80) < 80 and tries < 800:
        tries += 1
        nn, es = gen_native_even24_graph(16 + (len(nat80) % 15), rng)
        key = (nn, tuple(es))
        if key in seen:
            continue
        degs = graph_degrees(nn, es)
        if is_2_degenerate(nn, es)[0] and set(degs) == {2, 4}:
            seen.add(key)
            nat80.append((f"nat_{len(nat80)}", nn, es))

    b13 = [(f"lift_{nm}", *lift_to_evenDeg24(n, es)) for nm, n, es in get_13_benchmarks()]

    hg40 = []
    for i in range(20):
        n5, e5 = gen_high_girth_2deg(16, 5, rng)
        hg40.append((f"lift_g5_{i}", *lift_to_evenDeg24(n5, e5)))
    for i in range(20):
        n7, e7 = gen_high_girth_2deg(18, 7, rng)
        hg40.append((f"lift_g7_{i}", *lift_to_evenDeg24(n7, e7)))

    adv = []
    ng, eg, _, _ = build_g82_2deg_witness()
    adv.append(("g82_14v", ng, eg))
    for L in (5, 7):
        nt, et, _, _ = build_g82_tube(L)
        adv.append((f"g82_tube_L{L}", nt, et))
    nk5, ek5, _ = build_tube_k22(5)
    adv.append(("tube_k22_L5", nk5, ek5))
    for nm, np0, ep0 in build_named_parity_graphs():
        if nm in ("G_15a",) and is_2_degenerate(np0, ep0)[0]:
            ln, le = lift_to_evenDeg24(np0, ep0)
            adv.append((f"lift_{nm}", ln, le))
    # Add two TwinC4-heavy lifted graphs
    for idx in range(4):
        nh, eh = gen_twinc4_heavy_2deg(14 + 2 * idx, rng)
        ln, le = lift_to_evenDeg24(nh, eh)
        if set(graph_degrees(ln, le)) <= {2, 4} and is_2_degenerate(ln, le)[0]:
            adv.append((f"lift_twinc4h_{idx}", ln, le))

    return [
        ("native_even24_80", nat80),
        ("lifted_benchmarks_13", b13),
        ("lifted_high_girth_40", hg40),
        ("adversarial_even24", adv),
    ]


# ---------------------------------------------------------------------------
# Part 17A: SignNoMono, NotBothMono, BichromAtOne/Two, G17 Controls
# ---------------------------------------------------------------------------


def run_part17a(rng: random.Random, suites) -> dict:
    t0 = time.monotonic()
    suite_stats = []
    bichrom2_unsat_witnesses = []

    for sname, cases in suites:
        g_cnt = len(cases)
        sign_queries = sign_sat = sign_unsat_dual = 0
        all0_sat = all1_sat = rand_sat = 0
        nbm_queries = nbm_sat = nbm_unsat_dual = 0
        bi1_queries = bi1_sat = bi1_unsat_dual = 0
        bi2_queries = bi2_sat = bi2_unsat_dual = 0

        for gname, n, edges in cases:
            degs = graph_degrees(n, edges)
            assert is_2_degenerate(n, edges)[0] and set(degs) <= {2, 4}
            v2s = [v for v in range(n) if degs[v] == 2]
            if not v2s:
                continue

            # 1. SignNoMono: all-0, all-1, and 5 random sigma
            sigmas = [{v: 0 for v in v2s}, {v: 1 for v in v2s}]
            for _ in range(5):
                sigmas.append({v: rng.randrange(2) for v in v2s})
            for idx, sig in enumerate(sigmas):
                sign_queries += 1
                ok, _, _ = solve_sign_no_mono(n, edges, sig)
                if ok:
                    sign_sat += 1
                    if idx == 0:
                        all0_sat += 1
                    elif idx == 1:
                        all1_sat += 1
                    else:
                        rand_sat += 1
                else:
                    sign_unsat_dual += 1

            # 2. SignNoMono + NotBothMono(u, w, a_col)
            if len(v2s) >= 2:
                pairs = []
                for _ in range(3):
                    u, w = rng.sample(v2s, 2)
                    pairs.append((u, w, rng.randrange(2)))
                for u, w, a_col in pairs:
                    sig = {v: rng.randrange(2) for v in v2s}
                    sig[u] = 1 - a_col
                    sig[w] = 1 - a_col
                    nbm_queries += 1
                    ok, _, _ = solve_sign_no_mono(
                        n, edges, sig, extra_fn=lambda S, act, u=u, w=w, ac=a_col: add_not_both_mono(S, u, w, ac, act)
                    )
                    if ok:
                        nbm_sat += 1
                    else:
                        nbm_unsat_dual += 1

            # 3. SignNoMono + BichromAtOne(v0)
            for v0 in rng.sample(v2s, min(3, len(v2s))):
                sig = {v: rng.randrange(2) for v in v2s if v != v0}
                bi1_queries += 1
                ok, _, _ = solve_sign_no_mono(
                    n, edges, sig, extra_fn=lambda S, act, v0=v0: S.add_bichrom_deg2_clause(v0, act)
                )
                if ok:
                    bi1_sat += 1
                else:
                    bi1_unsat_dual += 1

            # 4. SignNoMono + BichromAtTwo(v0, v1)
            if len(v2s) >= 2:
                for _ in range(min(3, len(v2s) * (len(v2s) - 1) // 2)):
                    v0, v1 = rng.sample(v2s, 2)
                    sig = {v: rng.randrange(2) for v in v2s if v not in (v0, v1)}
                    bi2_queries += 1

                    def _bi2_extra(S, act, v0=v0, v1=v1):
                        S.add_bichrom_deg2_clause(v0, act)
                        S.add_bichrom_deg2_clause(v1, act)

                    ok, _, _ = solve_sign_no_mono(n, edges, sig, extra_fn=_bi2_extra)
                    if ok:
                        bi2_sat += 1
                    else:
                        bi2_unsat_dual += 1
                        if len(bichrom2_unsat_witnesses) < 5:
                            bichrom2_unsat_witnesses.append({
                                "suite": sname,
                                "graph": gname,
                                "n": n,
                                "m": len(edges),
                                "v2_count": len(v2s),
                                "v0": v0,
                                "v1": v1,
                                "sigma_rest": sig,
                            })

        suite_stats.append({
            "suite": sname,
            "graphs": g_cnt,
            "sign_no_mono": {
                "queries": sign_queries,
                "sat": sign_sat,
                "unsat_dual": sign_unsat_dual,
                "all0_sat": all0_sat,
                "all1_sat": all1_sat,
                "rand_sat": rand_sat,
            },
            "sign_plus_not_both_mono": {
                "queries": nbm_queries,
                "sat": nbm_sat,
                "unsat_dual": nbm_unsat_dual,
            },
            "sign_plus_bichrom1": {
                "queries": bi1_queries,
                "sat": bi1_sat,
                "unsat_dual": bi1_unsat_dual,
            },
            "sign_plus_bichrom2": {
                "queries": bi2_queries,
                "sat": bi2_sat,
                "unsat_dual": bi2_unsat_dual,
            },
        })

    # 5. G17 bipartite & non-bipartite {2,4}-regular negative controls (|V2|=1: p=16)
    k44_2adj = [(u, 4 + v) for u in range(4) for v in range(4) if (u, v) not in ((0, 0), (0, 1))]
    es_g17_bip = normalize_edges(
        k44_2adj + [(u + 8, v + 8) for u, v in k44_2adj] + [(4, 12), (5, 16), (13, 16)]
    )
    grfeg = [
        (0, 4), (1, 4), (0, 5), (1, 5), (2, 5), (0, 6), (1, 6), (2, 6),
        (3, 6), (0, 7), (1, 7), (3, 7), (5, 7), (2, 3),
    ]
    es_g17_nonbip = normalize_edges(
        grfeg + [(u + 8, v + 8) for u, v in grfeg] + [(2, 10), (3, 16), (11, 16)]
    )
    g17_controls = []
    for nm, es17 in (("G17_bipartite_even24", es_g17_bip), ("G17_nonbipartite_even24", es_g17_nonbip)):
        ok0, _, _ = solve_sign_no_mono(17, es17, {16: 0})
        ok1, _, _ = solve_sign_no_mono(17, es17, {16: 1})
        g17_controls.append({
            "name": nm,
            "n": 17,
            "m": len(es17),
            "is_2_degenerate": is_2_degenerate(17, es17)[0],
            "is_23_sparse": is_23_sparse_exact(17, es17),
            "sign_no_mono_p0_sat": ok0,
            "sign_no_mono_p1_sat": ok1,
        })

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "suites": suite_stats,
        "bichrom2_unsat_witnesses": bichrom2_unsat_witnesses,
        "g17_controls": g17_controls,
    }


# ---------------------------------------------------------------------------
# Part 17B: Gap S1 & Gap S2 Extension + Alternating-Trail Repair Audit
# ---------------------------------------------------------------------------


def try_extend_twinc4_same_sign(
    n: int,
    edges: list[tuple[int, int]],
    u: int,
    w: int,
    v1: int,
    v2: int,
    col12: list[int],
    n12: int,
    e12: list[tuple[int, int]],
    vmap12: dict[int, int],
    a_col: int,
    sigma_full: dict[int, int],
) -> tuple[bool, bool, list[int] | None]:
    """
    Given a valid 2-LF col12 of G\\{v1, v2}, test both theoretical extensions from
    Lean theorem `signNoMono_twinC4_opp_sign_extend`-dual (here same-sign `sigma(v1)=sigma(v2)=a_col`):
    Notice theoretical iff: col12 is extendable preserving SignNoMono(sigma_full) iff
    NOT (u mono-a_col and w mono-a_col).
    Wait: try all 16 combinations on {(u,v1),(w,v1),(u,v2),(w,v2)} and return
    (condition_holds, extended_ok, full_col).
    """
    adj12 = adj_list(n12, e12)
    u12, w12 = vmap12[u], vmap12[w]
    u_mono_a = is_deg2_mono_color(adj12, col12, u12, a_col)
    w_mono_a = is_deg2_mono_color(adj12, col12, w12, a_col)
    cond_holds = not (u_mono_a and w_mono_a)

    emap = {e: idx for idx, e in enumerate(edges)}
    emap12 = {e: idx for idx, e in enumerate(e12)}
    base = [0] * len(edges)
    for idx, (x, y) in enumerate(edges):
        if x not in (v1, v2) and y not in (v1, v2):
            nx, ny = vmap12[x], vmap12[y]
            base[idx] = col12[emap12[(min(nx, ny), max(nx, ny))]]
    e_uv1 = emap[(min(u, v1), max(u, v1))]
    e_wv1 = emap[(min(w, v1), max(w, v1))]
    e_uv2 = emap[(min(u, v2), max(u, v2))]
    e_wv2 = emap[(min(w, v2), max(w, v2))]

    for bits in range(16):
        cand = list(base)
        cand[e_uv1] = (bits >> 0) & 1
        cand[e_wv1] = (bits >> 1) & 1
        cand[e_uv2] = (bits >> 2) & 1
        cand[e_wv2] = (bits >> 3) & 1
        if verify_2lf(n, edges, cand)[0] and check_sign_no_mono(n, edges, cand, sigma_full):
            return cond_holds, True, cand
    return cond_holds, False, None


def find_single_alt_trail_repair(
    n: int,
    edges: list[tuple[int, int]],
    col: list[int],
    sigma: dict[int, int],
    good_fn,
    preferred_starts: list[int] | None = None,
    max_depth: int = 16,
) -> tuple[bool, int]:
    """Search for an alternating simple/non-simple trail starting from preferred V2 vertices."""
    adj = adj_list(n, edges)
    degs = [len(adj[v]) for v in range(n)]
    v2_set = {v for v in range(n) if degs[v] == 2}
    if preferred_starts:
        starts = [v for v in preferred_starts if v in v2_set]
        starts.extend(v for v in v2_set if v not in starts)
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
                    if verify_2lf(n, edges, nc)[0] and check_sign_no_mono(n, edges, nc, sigma) and good_fn(nc):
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


def try_extend_nontwin_opp_sign(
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
    vstar: int,
    sigma_full: dict[int, int],
) -> tuple[bool, list[int] | None]:
    emap = {e: idx for idx, e in enumerate(edges)}
    emap_s = {e: idx for idx, e in enumerate(e_star)}
    base = [0] * len(edges)
    for idx, (x, y) in enumerate(edges):
        if x not in (v1, v2) and y not in (v1, v2):
            nx, ny = vmap_star[x], vmap_star[y]
            base[idx] = col_star[emap_s[(min(nx, ny), max(nx, ny))]]
    e_uv1 = emap[(min(u, v1), max(u, v1))]
    e_v1w1 = emap[(min(v1, w1), max(v1, w1))]
    e_uv2 = emap[(min(u, v2), max(u, v2))]
    e_v2w2 = emap[(min(v2, w2), max(v2, w2))]
    sw1 = vmap_star[w1]
    sw2 = vmap_star[w2]
    c1 = col_star[emap_s[(min(vstar, sw1), max(vstar, sw1))]]
    c2 = col_star[emap_s[(min(vstar, sw2), max(vstar, sw2))]]
    # Standard star reconstruction (matching EvenDeg24PivotAndSign_core): try both swaps if bichromatic too
    cands = [
        (0, c1, 1, c2),
        (1, c1, 0, c2),
    ]
    for bits in range(16):
        cands.append(((bits >> 0) & 1, (bits >> 1) & 1, (bits >> 2) & 1, (bits >> 3) & 1))
    for cu1, cw1, cu2, cw2 in cands:
        cand = list(base)
        cand[e_uv1] = cu1
        cand[e_v1w1] = cw1
        cand[e_uv2] = cu2
        cand[e_v2w2] = cw2
        if verify_2lf(n, edges, cand)[0] and check_sign_no_mono(n, edges, cand, sigma_full):
            return True, cand
    return False, None


def run_part17b(rng: random.Random, suites) -> dict:
    t0 = time.monotonic()

    # Collect ~100 Twin-C4 instances and ~100 non-twin instances
    twinc4_insts = []
    nontwin_insts = []
    pool = [item for _, cases in suites for item in cases]
    # Add extra native graphs if needed to hit 100 each
    extra_idx = 0
    while (len(twinc4_insts) < 100 or len(nontwin_insts) < 100) and extra_idx < 250:
        if extra_idx < len(pool):
            gname, n, edges = pool[extra_idx]
        else:
            n, edges = gen_native_even24_graph(18 + (extra_idx % 10), rng)
            gname = f"extra_nat_{extra_idx}"
        extra_idx += 1
        degs = graph_degrees(n, edges)
        if not is_2_degenerate(n, edges)[0] or not set(degs) <= {2, 4}:
            continue
        if len(twinc4_insts) < 100:
            tcs = find_twinc4_tuples_nonadj_p_w(n, edges)
            for tc in tcs:
                v1, v2, p, w = tc
                n12, e12, vmap12 = delete_verts_relabel(n, edges, {v1, v2})
                if is_2_degenerate(n12, e12)[0] and set(graph_degrees(n12, e12)) <= {2, 4}:
                    twinc4_insts.append((gname, n, edges, p, w, v1, v2))
                    if len(twinc4_insts) >= 100:
                        break
        if len(nontwin_insts) < 100:
            nts = find_nontwin_pivots(n, edges)
            for nt in nts:
                u, v1, v2, w1, w2 = nt
                ns, es, _, _ = make_star_pivot_graph(n, edges, v1, v2, w1, w2)
                if is_2_degenerate(ns, es)[0] and set(graph_degrees(ns, es)) <= {2, 4}:
                    nontwin_insts.append((gname, n, edges, u, v1, v2, w1, w2))
                    if len(nontwin_insts) >= 100:
                        break

    # Gap S2 audit on Twin-C4 (same sign a at v1, v2)
    s2_tested = len(twinc4_insts)
    s2_sign_sat = 0
    s2_direct_extend = 0
    s2_both_mono_a = 0
    s2_iff_exact_match = 0
    s2_notboth_sat = 0
    s2_notboth_extend_ok = 0
    s2_trail_repair_ok = 0

    for gname, n, edges, p, w, v1, v2 in twinc4_insts:
        a_col = rng.randrange(2)
        degs = graph_degrees(n, edges)
        sigma_full = {v: rng.randrange(2) for v in range(n) if degs[v] == 2}
        sigma_full[v1] = a_col
        sigma_full[v2] = a_col
        n12, e12, vmap12 = delete_verts_relabel(n, edges, {v1, v2})
        sigma12 = {vmap12[v]: sv for v, sv in sigma_full.items() if v not in (v1, v2)}
        sigma12[vmap12[p]] = 1 - a_col
        sigma12[vmap12[w]] = 1 - a_col

        ok, col12, _ = solve_sign_no_mono(n12, e12, sigma12)
        if ok:
            s2_sign_sat += 1
            cond_holds, ext_ok, _ = try_extend_twinc4_same_sign(
                n, edges, p, w, v1, v2, col12, n12, e12, vmap12, a_col, sigma_full
            )
            if cond_holds == ext_ok:
                s2_iff_exact_match += 1
            if ext_ok:
                s2_direct_extend += 1
            else:
                s2_both_mono_a += 1
                adj12 = adj_list(n12, e12)
                rep_ok, _ = find_single_alt_trail_repair(
                    n12,
                    e12,
                    col12,
                    sigma12,
                    lambda nc, p12=vmap12[p], w12=vmap12[w], ac=a_col: not (
                        is_deg2_mono_color(adj12, nc, p12, ac)
                        and is_deg2_mono_color(adj12, nc, w12, ac)
                    ),
                    preferred_starts=[vmap12[p], vmap12[w]],
                    max_depth=12,
                )
                if rep_ok:
                    s2_trail_repair_ok += 1

        # Also test SignNoMono(G12) + NotBothMono(p, w, a_col)
        ok_nbm, col_nbm, _ = solve_sign_no_mono(
            n12,
            e12,
            sigma12,
            extra_fn=lambda S, act, p12=vmap12[p], w12=vmap12[w], ac=a_col: add_not_both_mono(
                S, p12, w12, ac, act
            ),
        )
        if ok_nbm:
            s2_notboth_sat += 1
            cond_nbm, ext_nbm, _ = try_extend_twinc4_same_sign(
                n, edges, p, w, v1, v2, col_nbm, n12, e12, vmap12, a_col, sigma_full
            )
            assert cond_nbm and ext_nbm
            s2_notboth_extend_ok += 1

    # Gap S1 audit on non-twin pivots (sigma(v1)=0, sigma(v2)=1)
    s1_tested = len(nontwin_insts)
    four_signs_sat = Counter()
    four_signs_direct_ext = Counter()
    four_signs_ext_fail = Counter()
    four_signs_trail_repair_ok = Counter()
    i1_vstar_sat = [0, 0]
    i1_vstar_ext = [0, 0]
    i1_both_sat = 0
    i1_both_ext = 0

    for gname, n, edges, u, v1, v2, w1, w2 in nontwin_insts:
        degs = graph_degrees(n, edges)
        sigma_full = {v: rng.randrange(2) for v in range(n) if degs[v] == 2}
        sigma_full[v1] = 0
        sigma_full[v2] = 1
        ns, es, vmap, vstar = make_star_pivot_graph(n, edges, v1, v2, w1, w2)
        base_sig = {vmap[v]: sv for v, sv in sigma_full.items() if v not in (v1, v2)}

        for su in (0, 1):
            for sv in (0, 1):
                key = f"({su},{sv})"
                sig_s = dict(base_sig)
                sig_s[vmap[u]] = su
                sig_s[vstar] = sv
                ok, col_s, _ = solve_sign_no_mono(ns, es, sig_s)
                if ok:
                    four_signs_sat[key] += 1
                    ext_ok, _ = try_extend_nontwin_opp_sign(
                        n, edges, u, v1, v2, w1, w2, col_s, ns, es, vmap, vstar, sigma_full
                    )
                    if ext_ok:
                        four_signs_direct_ext[key] += 1
                    else:
                        four_signs_ext_fail[key] += 1
                        rep_ok, _ = find_single_alt_trail_repair(
                            ns,
                            es,
                            col_s,
                            sig_s,
                            lambda nc: try_extend_nontwin_opp_sign(
                                n, edges, u, v1, v2, w1, w2, nc, ns, es, vmap, vstar, sigma_full
                            )[0],
                            preferred_starts=[vmap[u], vstar],
                            max_depth=12,
                        )
                        if rep_ok:
                            four_signs_trail_repair_ok[key] += 1

        # I1(v*) + SignNoMono(G*) with sigma(u)=0 and sigma(u)=1
        for su in (0, 1):
            sig_s = dict(base_sig)
            sig_s[vmap[u]] = su
            ok, col_s, _ = solve_sign_no_mono(
                ns, es, sig_s, extra_fn=lambda S, act, vs=vstar: S.add_bichrom_deg2_clause(vs, act)
            )
            if ok:
                i1_vstar_sat[su] += 1
                ext_ok, _ = try_extend_nontwin_opp_sign(
                    n, edges, u, v1, v2, w1, w2, col_s, ns, es, vmap, vstar, sigma_full
                )
                if ext_ok:
                    i1_vstar_ext[su] += 1

        # I1(u) + I1(v*) + SignNoMono(G*)
        ok_b, col_b, _ = solve_sign_no_mono(
            ns,
            es,
            base_sig,
            extra_fn=lambda S, act, u_s=vmap[u], vs=vstar: (
                S.add_bichrom_deg2_clause(u_s, act),
                S.add_bichrom_deg2_clause(vs, act),
            ),
        )
        if ok_b:
            i1_both_sat += 1
            ext_b, _ = try_extend_nontwin_opp_sign(
                n, edges, u, v1, v2, w1, w2, col_b, ns, es, vmap, vstar, sigma_full
            )
            if ext_b:
                i1_both_ext += 1

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "gap_s2_twinc4_same_sign": {
            "instances_tested": s2_tested,
            "sign_no_mono_sat": s2_sign_sat,
            "direct_extend_ok": s2_direct_extend,
            "both_mono_a_obstructed": s2_both_mono_a,
            "iff_condition_exact_matches": s2_iff_exact_match,
            "not_both_mono_sat": s2_notboth_sat,
            "not_both_mono_extend_ok": s2_notboth_extend_ok,
            "trail_repair_ok": s2_trail_repair_ok,
        },
        "gap_s1_nontwin_opp_sign": {
            "instances_tested": s1_tested,
            "four_signs_sat": dict(four_signs_sat),
            "four_signs_direct_ext": dict(four_signs_direct_ext),
            "four_signs_ext_fail": dict(four_signs_ext_fail),
            "four_signs_trail_repair_ok": dict(four_signs_trail_repair_ok),
            "i1_vstar_u0_sat": i1_vstar_sat[0],
            "i1_vstar_u0_ext_ok": i1_vstar_ext[0],
            "i1_vstar_u1_sat": i1_vstar_sat[1],
            "i1_vstar_u1_ext_ok": i1_vstar_ext[1],
            "i1_both_sat": i1_both_sat,
            "i1_both_ext_ok": i1_both_ext,
        },
    }


# ---------------------------------------------------------------------------
# Part 17C: IsMinEvenDeg24CE Structural Elimination Closure Audit
# ---------------------------------------------------------------------------


def check_min_evendeg24_obstructions(n: int, edges: list[tuple[int, int]]) -> dict:
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    degs = [len(adj[v]) for v in range(n)]
    v2s = [v for v in range(n) if degs[v] == 2]

    # 1. deg2_indep
    deg2_indep = all(degs[v] != 2 for u in v2s for v in adj[u])

    # 2. all_pivots_twinC4
    nontwins = find_nontwin_pivots(n, edges)
    all_pivots_twinC4 = len(nontwins) == 0

    # 3. no_suppressible_v2
    no_suppressible = True
    suppressible_witness_ok = 0
    for q in v2s:
        u, v = sorted(adj[q])
        if v not in adj[u]:
            ns, es, _ = suppress_deg2_graph(n, edges, q, u, v)
            if is_2_degenerate(ns, es)[0]:
                no_suppressible = False
                suppressible_witness_ok += 1

    # 4. no_twodeg_v2_merge
    no_merge = True
    merge_witness_ok = 0
    for i in range(len(v2s)):
        q1 = v2s[i]
        for j in range(i + 1, len(v2s)):
            q2 = v2s[j]
            if adj[q1].isdisjoint(adj[q2]):
                nm, em, _ = merge_deg2_graph(n, edges, q1, q2)
                if is_2_degenerate(nm, em)[0]:
                    no_merge = False
                    merge_witness_ok += 1

    # 5. no_twinC4_tri_or_common
    no_tc4_bad = True
    tcs = find_twinc4_tuples_nonadj_p_w(n, edges)
    for v1, v2, p, w in tcs:
        if w in adj[p]:
            no_tc4_bad = False
            break
        # Check triangle on p or w
        for center in (p, w):
            cn = list(adj[center])
            found_tri = False
            for a_i in range(len(cn)):
                for b_i in range(a_i + 1, len(cn)):
                    if cn[b_i] in adj[cn[a_i]]:
                        found_tri = True
                        break
                if found_tri:
                    break
            if found_tri:
                no_tc4_bad = False
                break
        if not no_tc4_bad:
            break
        # Common outer neighbor x in N(p) cap N(w) \ {v1, v2}
        common_outer = (adj[p] & adj[w]) - {v1, v2}
        if common_outer:
            no_tc4_bad = False
            break

    return {
        "deg2_indep": deg2_indep,
        "all_pivots_twinC4": all_pivots_twinC4,
        "no_suppressible_v2": no_suppressible,
        "no_twodeg_v2_merge": no_merge,
        "no_twinC4_tri_or_common": no_tc4_bad,
        "suppressible_count": suppressible_witness_ok,
        "mergeable_count": merge_witness_ok,
    }


def make_non2deg_lifted_candidate(n_cubic: int, edges_cubic: list[tuple[int, int]], k: int, rng: random.Random):
    """Delete a sparse-valid k-edge matching from L(cubic) and subdivide each deleted edge."""
    nL, eL = line_graph(n_cubic, edges_cubic)
    # Build matching greedily (using build_valid_submatching_for_s23 or simple random matching)
    for _ in range(25):
        h_edges, match = build_valid_submatching_for_s23(nL, eL, k, rng)
        if h_edges is None:
            continue
        es = list(h_edges)
        cur = nL
        for u, v in match:
            es.extend([(cur, u), (cur, v)])
            cur += 1
        es = normalize_edges(es)
        degs = graph_degrees(cur, es)
        if set(degs) == {2, 4}:
            return cur, es
    return None


def run_part17c(rng: random.Random) -> dict:
    t0 = time.monotonic()

    # Part 17C-1: 300 diverse 2-degenerate {2,4}-regular graphs
    pool_300 = []
    seen = set()
    # 150 native_even24
    while len(pool_300) < 150:
        nn, es = gen_native_even24_graph(10 + (len(pool_300) % 24), rng)
        key = (nn, tuple(es))
        if key not in seen and is_2_degenerate(nn, es)[0] and set(graph_degrees(nn, es)) == {2, 4}:
            seen.add(key)
            pool_300.append(("native_even24", nn, es))
    # 50 lifted_high_girth (25 g5 + 25 g7)
    for idx in range(25):
        n5, e5 = gen_high_girth_2deg(16, 5, rng)
        ln, le = lift_to_evenDeg24(n5, e5)
        pool_300.append(("lifted_high_girth", ln, le))
    for idx in range(25):
        n7, e7 = gen_high_girth_2deg(18, 7, rng)
        ln, le = lift_to_evenDeg24(n7, e7)
        pool_300.append(("lifted_high_girth", ln, le))
    # 50 tight V2>=3 graphs (g82 variants & random deg-2-sparse graphs)
    cnt_t3 = 0
    tries = 0
    while cnt_t3 < 50 and tries < 500:
        tries += 1
        if cnt_t3 == 0:
            nn, es, _, _ = build_g82_2deg_witness()
        elif cnt_t3 <= 4:
            nn, es, _, _ = build_g82_tube(2 + cnt_t3)
        else:
            # Generate smaller native {2,4}-regular graph preferring few V2 vertices
            nn, es = gen_native_even24_graph(12 + (cnt_t3 % 12), rng)
            degs = graph_degrees(nn, es)
            v2c = sum(1 for d in degs if d == 2)
            if v2c > 6:
                continue
        key = (nn, tuple(es))
        if is_2_degenerate(nn, es)[0] and set(graph_degrees(nn, es)) == {2, 4} and (cnt_t3 < 5 or key not in seen):
            seen.add(key)
            pool_300.append(("tight_small_V2", nn, es))
            cnt_t3 += 1
    # 50 twinc4_heavy
    cnt_tc = 0
    while cnt_tc < 50:
        nh, eh = gen_twinc4_heavy_2deg(12 + (cnt_tc % 10), rng)
        ln, le = lift_to_evenDeg24(nh, eh)
        if is_2_degenerate(ln, le)[0] and set(graph_degrees(ln, le)) == {2, 4}:
            pool_300.append(("twinc4_heavy", ln, le))
            cnt_tc += 1

    indiv_pass = Counter()
    cum_surv = [0] * 5
    survivors_17c1 = []
    keys_order = [
        "deg2_indep",
        "all_pivots_twinC4",
        "no_suppressible_v2",
        "no_twodeg_v2_merge",
        "no_twinC4_tri_or_common",
    ]
    for grp, nn, es in pool_300:
        res = check_min_evendeg24_obstructions(nn, es)
        ok_so_far = True
        for i, k in enumerate(keys_order):
            if res[k]:
                indiv_pass[k] += 1
            else:
                ok_so_far = False
            if ok_so_far:
                cum_surv[i] += 1
        if ok_so_far and len(survivors_17c1) < 5:
            degs = graph_degrees(nn, es)
            survivors_17c1.append({
                "group": grp,
                "n": nn,
                "m": len(es),
                "v2_count": sum(1 for d in degs if d == 2),
                "edges": es if nn <= 30 else None,
            })

    # Part 17C-2: Targeted 200 search trials biasing |V2|=3 & independent V2
    targeted_trials = 200
    t_deg2_indep = 0
    t_pivots_tc4 = 0
    t_all5_surv = 0
    t_suppress_obstruct = 0
    t_merge_obstruct = 0
    t_surv_list = []
    for trial in range(targeted_trials):
        # Generate small 2-degenerate graph with high average degree (~4) by Henneberg steps and lifting
        if trial % 4 == 0:
            nn, es = build_stacked_twinc4_chain(3 + (trial % 5), rng)
        else:
            nn, es = gen_native_even24_graph(12 + (trial % 16), rng)
        if not is_2_degenerate(nn, es)[0] or set(graph_degrees(nn, es)) != {2, 4}:
            continue
        res = check_min_evendeg24_obstructions(nn, es)
        if not res["no_suppressible_v2"]:
            t_suppress_obstruct += 1
        if not res["no_twodeg_v2_merge"]:
            t_merge_obstruct += 1
        if res["deg2_indep"]:
            t_deg2_indep += 1
            if res["all_pivots_twinC4"]:
                t_pivots_tc4 += 1
                if res["no_suppressible_v2"] and res["no_twodeg_v2_merge"] and res["no_twinC4_tri_or_common"]:
                    t_all5_surv += 1
                    if len(t_surv_list) < 5:
                        degs = graph_degrees(nn, es)
                        t_surv_list.append({
                            "trial": trial,
                            "n": nn,
                            "m": len(es),
                            "v2_count": sum(1 for d in degs if d == 2),
                        })

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "part17c1_total": len(pool_300),
        "part17c1_individual_pass": dict(indiv_pass),
        "part17c1_cumulative_survivors": {
            "after_1_deg2_indep": cum_surv[0],
            "after_2_all_pivots_twinC4": cum_surv[1],
            "after_3_no_suppressible_v2": cum_surv[2],
            "after_4_no_twodeg_v2_merge": cum_surv[3],
            "after_5_no_twinC4_tri_or_common": cum_surv[4],
        },
        "part17c1_survivors_sample": survivors_17c1,
        "part17c2_targeted": {
            "trials": targeted_trials,
            "deg2_indep_pass": t_deg2_indep,
            "deg2_indep_and_twinC4_pivots_pass": t_pivots_tc4,
            "all_5_obstructions_survivors": t_all5_surv,
            "suppressible_obstruction_count": t_suppress_obstruct,
            "mergeable_obstruction_count": t_merge_obstruct,
            "survivors_sample": t_surv_list,
        },
    }


# ---------------------------------------------------------------------------
# Part 17D: H126 Verification & Smaller Non-2-Deg Sparse23 {2,4} SignNoMono Probe
# ---------------------------------------------------------------------------


def run_part17d(rng: random.Random) -> dict:
    t0 = time.monotonic()

    # 1. Explicit H126 from G82 matching H123 + 3 subdivision vertices
    fn27, fes27, ports27 = make_truncated_fragment(set(range(9)))
    n82, e82 = glue_3_copies_with_x0(fn27, fes27, ports27)
    n123, e_q123 = line_graph(n82, e82)
    assert n82 == 82 and len(e82) == 123 and n123 == 123 and len(e_q123) == 246
    e_h123, match3 = build_valid_submatching_for_s23(n123, e_q123, 3, rng)
    assert e_h123 is not None and len(match3) == 3

    e_h126 = list(e_h123)
    for k, (u, v) in enumerate(match3):
        w = 123 + k
        e_h126.extend([(w, u), (w, v)])
    e_h126 = normalize_edges(e_h126)
    n126 = 126
    degs126 = graph_degrees(n126, e_h126)
    deg_hist126 = dict(sorted(Counter(degs126).items()))
    is2d_126 = is_2_degenerate(n126, e_h126)[0]
    is23_126 = is_23_sparse_exact(n126, e_h126)
    # Check V4 induces H123
    v4_edges = normalize_edges([(u, v) for u, v in e_h126 if u < 123 and v < 123])
    assert v4_edges == normalize_edges(e_h123)
    assert len(e_h126) == 249
    assert deg_hist126 == {2: 3, 4: 123}
    assert is2d_126 is False and is23_126 is True

    h126_2lf_status = _bounded_2lf_check(n126, e_h126, timeout_s=1.5)

    # 2. 40 smaller non-2-degenerate (2,3)-sparse {2,4}-regular graphs (n <= 45)
    prism = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)]
    q3 = [(0, 1), (1, 2), (2, 3), (0, 3), (4, 5), (5, 6), (6, 7), (4, 7), (0, 4), (1, 5), (2, 6), (3, 7)]
    p10 = [
        (0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (5, 7), (7, 9), (6, 9),
        (6, 8), (5, 8), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ]
    cubic_seeds = [(6, prism), (8, q3), (10, p10)]
    for sz in (8, 10, 12, 14):
        for _ in range(12):
            r3 = _random_3reg(sz, rng)
            if r3 is not None and not is_2_degenerate(sz, r3)[0] and is_23_sparse_exact(sz, r3):
                cubic_seeds.append((sz, r3))

    small_pool = []
    seen_sm = set()
    attempts = 0
    while len(small_pool) < 40 and attempts < 800:
        attempts += 1
        cn, ces = rng.choice(cubic_seeds)
        cand = make_non2deg_lifted_candidate(cn, ces, 3, rng)
        if cand is None:
            continue
        sn, se = cand
        if sn > 45:
            continue
        key = (sn, tuple(se))
        if key in seen_sm:
            continue
        if not is_2_degenerate(sn, se)[0] and is_23_sparse_exact(sn, se) and set(graph_degrees(sn, se)) == {2, 4}:
            seen_sm.add(key)
            small_pool.append((sn, se))

    sm_plain_sat = sm_plain_unsat = 0
    sm_sign_queries = sm_sign_sat = sm_sign_unsat_dual = 0
    sm_unsat_witnesses = []
    for idx, (sn, se) in enumerate(small_pool):
        ok_pl, _ = cross_check_plain_2lf(sn, se)
        if ok_pl:
            sm_plain_sat += 1
        else:
            sm_plain_unsat += 1
        v2s = [v for v, d in enumerate(graph_degrees(sn, se)) if d == 2]
        sigs = [{v: 0 for v in v2s}, {v: 1 for v in v2s}] + [
            {v: rng.randrange(2) for v in v2s} for _ in range(3)
        ]
        for s_idx, sig in enumerate(sigs):
            sm_sign_queries += 1
            ok_s, _, _ = solve_sign_no_mono(sn, se, sig)
            if ok_s:
                sm_sign_sat += 1
            else:
                sm_sign_unsat_dual += 1
                if len(sm_unsat_witnesses) < 5:
                    sm_unsat_witnesses.append({
                        "index": idx,
                        "n": sn,
                        "m": len(se),
                        "sigma": sig,
                    })

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "h126_verification": {
            "n": n126,
            "m": len(e_h126),
            "deg_hist": deg_hist126,
            "is_23_sparse_exact": is23_126,
            "is_2_degenerate": is2d_126,
            "h123_v4_subgraph_exact": True,
            "bounded_2lf_status": h126_2lf_status,
        },
        "small_non2deg_sparse23_even24_probe": {
            "graphs_tested": len(small_pool),
            "min_n": min(sn for sn, _ in small_pool) if small_pool else 0,
            "max_n": max(sn for sn, _ in small_pool) if small_pool else 0,
            "plain_2lf_sat": sm_plain_sat,
            "plain_2lf_unsat_dual": sm_plain_unsat,
            "sign_no_mono_queries": sm_sign_queries,
            "sign_no_mono_sat": sm_sign_sat,
            "sign_no_mono_unsat_dual": sm_sign_unsat_dual,
            "unsat_witnesses": sm_unsat_witnesses,
        },
    }


def main():
    t_start = time.monotonic()
    rng = random.Random(SEED)
    suites = build_part17_even24_suites(rng)
    res_17a = run_part17a(rng, suites)
    res_17b = run_part17b(rng, suites)
    res_17c = run_part17c(rng)
    res_17d = run_part17d(rng)

    out = {
        "seed": SEED,
        "total_runtime_sec": round(time.monotonic() - t_start, 3),
        "part17a": res_17a,
        "part17b": res_17b,
        "part17c": res_17c,
        "part17d": res_17d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Phase 17 experiment completed in {out['total_runtime_sec']}s -> {OUT_PATH}")


if __name__ == "__main__":
    main()
