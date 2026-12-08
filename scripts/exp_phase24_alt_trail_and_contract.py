#!/usr/bin/env python3
"""
Phase 24 Empirical Validation & Phase 25 Bridge Probe for arXiv:2007.06066:

  Part 24A: Alternating-Trail Kempe (`OPEN_SIMPLE`, `CLOSED_EVEN`, `CLOSED_ODD_AT_START`)
            & `deg2_top_order` Pin-Forest Stress Across Suites + `2x_g82_14v` +
            `2x_g82_tube_L5` + 300 Random Native EvenDeg24 Graphs, plus Direct Twin-`C_4`
            `G_{12}` Alternating-Trail Repair Audit.
  Part 24B: 4-to-1 Twin-`C_4` Contraction (`twinC4ContractGraph`) & Common-Outer-Neighbor
            `H_z = starGraph H0 aH bH` Dual-Solver + Extension Verification Audit Across
            12 Non-Maximal Survivors, 200-Graph Twin-`C_4` Census, and 15 Common-Neighbor Witnesses.
  Part 24C: Complete Structural Audit of 12 Non-Maximal `IsMinEvenDeg24CE` Survivors,
            `V2Ind_ArmStar_k` (k=2,3,4) & `V2Ind_TwoBlock24`, plus Bounded Dual-Solver
            Probes on `H_126`, `H_126 - e`, and `H_127`.
  Part 24D: Phase 25 Bridge Probe — Dense 3-Core / Preimage Extraction on Every Failing
            Twin-`C_4` Contraction, Alternative 2-Degenerate Reductions (`H_pair1`,
            `H_pair2`, `G_{12}+pw`, Alternate Twin-`C_4`), and Global Disjunction Coverage.
"""

from __future__ import annotations

import itertools
import json
import os
import random
import sys
import threading
import time
from collections import Counter, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import sat_2lf  # noqa: E402  (must precede pysat imports)
from pysat.solvers import Solver  # noqa: E402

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
from exp_phase9_cycle_proof import build_pin_forest_smart  # noqa: E402
from exp_phase10_global_attack import partial_color_stats  # noqa: E402
from exp_phase12_sparse23_and_bridge import (  # noqa: E402
    build_valid_submatching_for_s23,
    glue_3_copies_with_x0,
    is_23_sparse_exact,
    line_graph,
    make_truncated_fragment,
)
from exp_phase13_breakthrough_probe import (  # noqa: E402
    cross_check_plain_2lf,
    cross_check_unsat,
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
    build_tube_k22,
)
from exp_phase17_sign_i2_and_mince_closure import (  # noqa: E402
    delete_verts_relabel,
    find_twinc4_tuples_nonadj_p_w,
    is_deg2_mono_color,
)
from exp_phase18_virtual_links_and_sign_closure import (  # noqa: E402
    is_connected_graph,
    is_deg2_bichrom,
    solve_with_clauses,
)
from exp_phase20_closure_mechanisms import (  # noqa: E402
    _attach_k23e_at_hub,
    assert_even24_connected,
    build_v2ind_arm_star,
    build_v2ind_two_block24,
    is_v2_independent,
)
from exp_phase21_gsplit_and_closure import load_phase20_suites  # noqa: E402
from exp_phase22_nontwin_and_gsplit_refute import build_pure_nontwin_b21  # noqa: E402
from exp_phase23_matching_nbm_and_kempe import _try_extend_twinc4_plain  # noqa: E402

SEED = 202624066
ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT_PATH = os.path.join(ROOT_DIR, "data", "exp_phase24_alt_trail_and_contract.json")


# ---------------------------------------------------------------------------
# Dual-Solver Helpers & Bounded Solver
# ---------------------------------------------------------------------------


def dual_solve_plain_2lf(n: int, edges: list[tuple[int, int]]) -> tuple[bool, list[int] | None]:
    ok, col = cross_check_plain_2lf(n, edges)
    if ok:
        assert verify_2lf(n, edges, col)[0]
    return ok, col


def dual_solve_constrained(
    n: int,
    edges: list[tuple[int, int]],
    add_fn,
    check_fn=None,
) -> tuple[bool, list[int] | None]:
    """Dual-solver verification with Cadical195 + Glucose42."""
    def _build_assump(S: IncrementalTwoLF):
        act = S._new_var()
        add_fn(S, act)
        return [act]

    with IncrementalTwoLF(n, edges, "cadical195") as Sc:
        assump = _build_assump(Sc)
        sat_c, col_c = Sc.solve(assumptions=assump)
        if sat_c:
            assert verify_2lf(n, edges, col_c)[0]
            if check_fn is not None:
                assert check_fn(col_c)
            return True, col_c
    with IncrementalTwoLF(n, edges, "glucose42") as Sg:
        assump_g = _build_assump(Sg)
        sat_g, _ = Sg.solve(assumptions=assump_g)
        assert sat_g is False, "SOLVER DISAGREEMENT: Cadical195 UNSAT vs Glucose42 SAT!"
    return False, None


def bounded_solver_2lf(
    n: int,
    edges: list[tuple[int, int]],
    solver_name: str,
    timeout_s: float = 5.0,
) -> tuple[str, int]:
    """
    Bounded incremental 2-LF solve:
      - For `cadical195`: chunked `conf_budget(25000)` + `solve_limited()` up to `timeout_s`
      - For `glucose42` / `glucose4`: `threading.Timer` + `interrupt()` + `solve_limited(expect_interrupt=True)`
    Returns (status in {'SAT', 'UNSAT', 'TIMEOUT'}, iterations).
    """
    t0 = time.monotonic()
    with IncrementalTwoLF(n, edges, solver_name=solver_name) as S:
        iters = 0
        while True:
            rem = timeout_s - (time.monotonic() - t0)
            if rem <= 0.01:
                return "TIMEOUT", iters
            iters += 1
            if solver_name.startswith("cadical"):
                S.solver.conf_budget(25000)
                res = S.solver.solve_limited()
            else:
                timer = threading.Timer(rem, S.solver.interrupt)
                timer.start()
                try:
                    res = S.solver.solve_limited(expect_interrupt=True)
                finally:
                    timer.cancel()
                S.solver.clear_interrupt()
            if res is None:
                continue
            if res is False:
                return "UNSAT", iters
            model = S.solver.get_model()
            val_map = {abs(lit): (lit > 0) for lit in model}
            colors = [0 if val_map.get(i + 1, True) else 1 for i in range(S.m)]
            cycs = find_all_mono_cycles(S.n, S.edges, colors)
            if not cycs:
                ok, msg = verify_2lf(n, edges, colors)
                assert ok, f"Invalid 2LF returned: {msg}"
                return "SAT", iters
            for c, cyc in cycs:
                if c == 0:
                    S.solver.add_clause([-(ei + 1) for ei in cyc])
                else:
                    S.solver.add_clause([(ei + 1) for ei in cyc])


def bounded_dual_probe(n: int, edges: list[tuple[int, int]], timeout_s: float = 5.0) -> dict:
    sc, ic = bounded_solver_2lf(n, edges, "cadical195", timeout_s=timeout_s)
    sg, ig = bounded_solver_2lf(n, edges, "glucose42", timeout_s=timeout_s)
    if sc in ("SAT", "UNSAT") and sg in ("SAT", "UNSAT"):
        assert sc == sg, f"Bounded dual-solver disagreement: cadical195={sc}, glucose42={sg}"
    return {
        "cadical195": {"status": sc, "iters": ic},
        "glucose42": {"status": sg, "iters": ig},
    }


# ---------------------------------------------------------------------------
# Graph Construction Helpers
# ---------------------------------------------------------------------------


def disjoint_copies(n: int, edges: list[tuple[int, int]], copies: int) -> tuple[int, list[tuple[int, int]]]:
    es = []
    for k in range(copies):
        off = k * n
        for u, v in edges:
            es.append((u + off, v + off))
    return copies * n, normalize_edges(es)


def build_v2ind_arm_star_2_subdiv() -> tuple[str, int, list[tuple[int, int]]]:
    """
    2-arm version of `build_v2ind_arm_star` (with subdivided parallel `C_2` rung
    so hub vertices {0,1} have degree 4 without collapsing parallel edges).
    """
    # Raw `build_v2ind_arm_star(2)` collapses (0,1) and (1,0) into 1 edge -> deg 3 hubs.
    # Replace one copy of (0,1) with subdivided path 0 - s - 1!
    es = [(0, 1), (0, 2), (1, 2)]
    cur = 3
    for i in range(2):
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
    assert_even24_connected(cur, es, "V2Ind_ArmStar_2_Subdiv")
    assert is_v2_independent(cur, es)
    return "V2Ind_ArmStar_2_Subdiv", cur, es


def build_twinc4_common_nbr_example(seed_idx: int, rng: random.Random) -> tuple[int, list[tuple[int, int]], tuple[int, int, int, int, int]]:
    """
    Build a connected 2-degenerate {2,4}-regular graph with an explicit Twin-C4
    (v1, v2, p, w) having a degree-4 common outer neighbor x (a != b, !adj(w,a), !adj(p,b)).
    """
    # Core on 7 vertices:
    # 0=p, 1=w, 2=v1, 3=v2, 4=x, 5=a, 6=b
    # Edges so far: Twin-C4 (p,w,v1,v2), x~(p,w), p~a, w~b.
    # Degrees: v1:2, v2:2, p:4, w:4, x:2, a:1, b:1.
    # Notice if we peel in reverse later: x, a, b are already connected to p,w? Wait:
    # To make x reach degree 4 while preserving 2-degeneracy:
    # attach a deg-2 pair (7,8) to (x, a) -> wait then deg(x)=3, deg(a)=2;
    # better: add deg-2 vertex 7 ~ (a, x) and deg-2 vertex 8 ~ (b, x)?
    # Check: deg(x)=4, deg(a)=2, deg(b)=2, deg(7)=2, deg(8)=2!
    # Check 2-degeneracy: 7, 8, v1, v2, a, b all have deg <= 2! Delete them -> p, w, x remaining with {p-x, w-x} -> 2-deg!
    # Then grow/lift random {2,4}-preserving gadgets on deg-2 vertices WITHOUT adding edges to {v1, v2, x}
    # (actually pick pairs among vertices with deg==2 != v1, v2, x; wait x has deg 4 already!).
    edges = [
        (0, 2), (1, 2), (0, 3), (1, 3),
        (0, 4), (1, 4),
        (0, 5), (1, 6),
        (5, 7), (4, 7),
        (6, 8), (4, 8),
    ]
    cur_n = 9
    degs = [4, 4, 2, 2, 4, 2, 2, 2, 2]
    extra_steps = 2 + (seed_idx % 6)
    for step in range(extra_steps):
        c2 = [u for u in range(4, cur_n) if degs[u] == 2]
        if len(c2) < 2:
            break
        u, v = rng.sample(c2, 2)
        if step % 2 == 0:
            a1, b1 = cur_n, cur_n + 1
            cur_n += 2
            edges.extend([(u, a1), (v, a1), (u, b1), (v, b1)])
            degs[u] += 2
            degs[v] += 2
            degs.extend([2, 2])
        else:
            w1, w2, w3 = cur_n, cur_n + 1, cur_n + 2
            cur_n += 3
            edges.extend([(u, w1), (w1, w2), (v, w2), (u, w3), (v, w3)])
            degs[u] += 2
            degs[v] += 2
            degs.extend([2, 2, 2])
    es = normalize_edges(edges)
    assert is_2_degenerate(cur_n, es)[0]
    assert set(graph_degrees(cur_n, es)) == {2, 4}
    # Verify tuple (v1=2, v2=3, p=0, w=1, x=4)
    return cur_n, es, (2, 3, 0, 1, 4)


# ---------------------------------------------------------------------------
# Part 24A: Alternating-Trail Classified Swaps & G_{12} Trail Repair
# ---------------------------------------------------------------------------


def find_classified_alt_swap(
    n: int,
    edges: list[tuple[int, int]],
    col: list[int],
    st,
    mono: set[int],
    max_len: int = 28,
    max_checks: int = 25000,
) -> tuple[bool, list[int], int, str]:
    """
    Search for an alternating trail flip reducing monochromatic cycle count `c0`
    and classify the winning trail as one of:
      - `OPEN_SIMPLE`: open trail with distinct endpoints `start_v != cur`
      - `CLOSED_EVEN`: closed even-length trail returning to `start_v`
      - `CLOSED_ODD_AT_START`: closed odd-length trail at monochromatic deg-2 `start_v`
    """
    c0_init, cycs = count_cycles(n, edges, col)
    if c0_init == 0:
        return True, col, 0, "ALREADY_ZERO"

    comp_max_set = {
        st["comp_max_v"][cid]
        for cid in range(len(st["comps"]))
        if st["all_deg4"][cid] and st["init_parity"][cid] == 1
    }

    adj = [[] for _ in range(n)]
    deg = [[0, 0] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        c = col[idx]
        adj[u].append((v, idx, c))
        adj[v].append((u, idx, c))
        deg[u][c] += 1
        deg[v][c] += 1

    start_edges = []
    other_cyc_edges = []
    for cc, ce, _ in cycs:
        for ei in ce:
            u, v = edges[ei]
            if u in mono or v in mono or u in comp_max_set or v in comp_max_set:
                start_edges.append((ei, cc))
            else:
                other_cyc_edges.append((ei, cc))
    cand_starts = start_edges + other_cyc_edges

    checks = 0
    for e_start, cc in cand_starts:
        if checks >= max_checks:
            break
        u0, v0 = edges[e_start]
        for start_v, other_v in ((u0, v0), (v0, u0)):
            if checks >= max_checks:
                break
            q = deque([(other_v, 1 - cc, [e_start], {e_start})])
            vis_states = {(other_v, 1 - cc)}
            while q and checks < max_checks:
                cur, next_col, path_edges, used_e = q.popleft()
                checks += 1
                old_last = col[path_edges[-1]]
                new_last = 1 - old_last

                if cur != start_v:
                    if deg[start_v][1 - cc] <= 1 and deg[cur][new_last] <= 1:
                        nc = list(col)
                        for pe in path_edges:
                            nc[pe] ^= 1
                        dok, c_now, _ = partial_color_stats(n, edges, nc)
                        if dok and c_now < c0_init:
                            return True, nc, len(path_edges), "OPEN_SIMPLE"
                else:
                    # Closed trail already ending back at start_v
                    plen = len(path_edges)
                    can_close = False
                    kind = None
                    if plen % 2 == 0:
                        can_close = True
                        kind = "CLOSED_EVEN"
                    elif len(adj[start_v]) == 2 and deg[start_v][cc] == 2 and deg[start_v][1 - cc] == 0:
                        can_close = True
                        kind = "CLOSED_ODD_AT_START"
                    if can_close:
                        nc = list(col)
                        for pe in path_edges:
                            nc[pe] ^= 1
                        dok, c_now, _ = partial_color_stats(n, edges, nc)
                        if dok and c_now < c0_init:
                            return True, nc, plen, kind

                if len(path_edges) >= max_len:
                    continue

                for nxt, ei, ec in adj[cur]:
                    if ei in used_e or ec != next_col:
                        continue
                    if nxt == start_v:
                        new_plen = len(path_edges) + 1
                        kind = None
                        if new_plen % 2 == 0:
                            kind = "CLOSED_EVEN"
                        elif len(adj[start_v]) == 2 and deg[start_v][cc] == 2 and deg[start_v][1 - cc] == 0:
                            kind = "CLOSED_ODD_AT_START"
                        if kind is not None:
                            nc = list(col)
                            for pe in path_edges:
                                nc[pe] ^= 1
                            nc[ei] ^= 1
                            dok, c_now, _ = partial_color_stats(n, edges, nc)
                            if dok and c_now < c0_init:
                                return True, nc, new_plen, kind
                    st_key = (nxt, 1 - next_col)
                    if st_key not in vis_states:
                        vis_states.add(st_key)
                        q.append((nxt, 1 - next_col, path_edges + [ei], used_e | {ei}))

    return False, col, -1, "NONE"


def find_g12_alt_trail_repair(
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
) -> tuple[bool, str | None, int]:
    """
    Search for an alternating trail repair (`OPEN_SIMPLE` or `CLOSED_ODD_AT_START`)
    on `G_{12}` starting at `p12` or `w12` with first edge in color `a_col`, matching
    `twinC4_extend_of_G12_altTrail_repair_fin`.
    """
    deg12 = [[0, 0] for _ in range(n12)]
    for idx, (u, v) in enumerate(e12):
        deg12[u][col12[idx]] += 1
        deg12[v][col12[idx]] += 1

    best = None
    for start in (p12, w12):
        # BFS over edge-simple alternating trails (distinct edges; allows closed odd at `start`)
        q = deque([(start, a_col, [], frozenset())])
        vis = {(start, a_col, 0)}  # (v, need_col, parity_len)
        checks = 0
        while q and checks < 15000:
            cur, need_c, pedges, used = q.popleft()
            checks += 1
            if pedges:
                plen = len(pedges)
                old_last = col12[pedges[-1]]
                new_last = 1 - old_last
                kind = None
                if cur != start:
                    if deg12[cur][new_last] <= 1:
                        kind = "OPEN_SIMPLE"
                else:
                    if plen % 2 == 1:
                        kind = "CLOSED_ODD_AT_START"
                if kind is not None:
                    nc = list(col12)
                    for ei in pedges:
                        nc[ei] ^= 1
                    if verify_2lf(n12, e12, nc)[0]:
                        same0 = is_deg2_mono_color(adj12, nc, p12, 0) and is_deg2_mono_color(adj12, nc, w12, 0)
                        same1 = is_deg2_mono_color(adj12, nc, p12, 1) and is_deg2_mono_color(adj12, nc, w12, 1)
                        if (not same0) and (not same1):
                            ext_ok, _ = _try_extend_twinc4_plain(n_g, e_g, p, w, v1, v2, nc, e12, vmap12)
                            if ext_ok:
                                cand = (plen, kind)
                                if best is None or cand[0] < best[0]:
                                    best = cand
                                break
            if len(pedges) >= 16:
                continue
            for nb, ei in adj12[cur]:
                if ei in used or col12[ei] != need_c:
                    continue
                if nb == start:
                    new_plen = len(pedges) + 1
                    if new_plen % 2 == 1:
                        nc = list(col12)
                        for pe in pedges:
                            nc[pe] ^= 1
                        nc[ei] ^= 1
                        if verify_2lf(n12, e12, nc)[0]:
                            same0 = is_deg2_mono_color(adj12, nc, p12, 0) and is_deg2_mono_color(adj12, nc, w12, 0)
                            same1 = is_deg2_mono_color(adj12, nc, p12, 1) and is_deg2_mono_color(adj12, nc, w12, 1)
                            if (not same0) and (not same1):
                                ext_ok, _ = _try_extend_twinc4_plain(n_g, e_g, p, w, v1, v2, nc, e12, vmap12)
                                if ext_ok:
                                    cand = (new_plen, "CLOSED_ODD_AT_START")
                                    if best is None or cand[0] < best[0]:
                                        best = cand
                                    break
                st_key = (nb, 1 - need_c, (len(pedges) + 1) % 2)
                if nb != start and st_key in vis and len(pedges) >= 6:
                    continue
                vis.add(st_key)
                q.append((nb, 1 - need_c, pedges + [ei], used | {ei}))
            if best is not None:
                break
    if best is not None:
        return True, best[1], best[0]
    return False, None, 0


def run_part24a(rng: random.Random, bench, barriers, v2ind_suite, survivors_exact) -> dict:
    t0 = time.monotonic()
    _, nb21, eb21 = build_pure_nontwin_b21()
    nw, ew, _, _ = build_g82_2deg_witness()
    n2w, e2w = disjoint_copies(nw, ew, 2)
    nt5, et5, _, _ = build_g82_tube(5)
    n2t5, e2t5 = disjoint_copies(nt5, et5, 2)

    raw_pool = (
        [("pure_nontwin", "PureNonTwin_B21", nb21, eb21)]
        + [("multi_witness", "2x_g82_14v", n2w, e2w)]
        + [("multi_witness", "g82_tube_L5", nt5, et5)]
        + [("multi_witness", "2x_g82_tube_L5", n2t5, e2t5)]
        + [(g[0], g[1], g[2], g[3]) for g in bench]
        + [("barrier", g[0], g[1], g[2]) for g in barriers]
        + [(g[0], g[1], g[2], g[3]) for g in v2ind_suite]
        + [(g[0], g[1], g[2], g[3]) for g in survivors_exact]
    )

    # 300 fresh seeded random native EvenDeg24 2-degenerate graphs (n = 14..38)
    rand_pool = []
    rand_seen = set()
    tries = 0
    while len(rand_pool) < 300 and tries < 2500:
        tries += 1
        target_n = 14 + (len(rand_pool) % 23)
        nn, es = gen_native_even24_graph(target_n, rng)
        es = normalize_edges(es)
        if not (14 <= nn <= 38):
            continue
        if not is_2_degenerate(nn, es)[0]:
            continue
        degs = graph_degrees(nn, es)
        if set(degs) != {2, 4}:
            continue
        key = (nn, tuple(es))
        if key in rand_seen:
            continue
        rand_seen.add(key)
        rand_pool.append(("rand_native_even24", f"rand_nat_{len(rand_pool)}", nn, es))

    assert len(rand_pool) == 300

    dedup = []
    seen = set()
    for grp, nm, nn, es in raw_pool + rand_pool:
        es = normalize_edges(es)
        if not is_2_degenerate(nn, es)[0] or max(graph_degrees(nn, es)) > 4:
            continue
        key = (nn, tuple(es))
        if key not in seen:
            seen.add(key)
            dedup.append((grp, nm, nn, es))

    stats = Counter()
    trail_kind_counts = Counter()
    max_swap_len = 0
    alt_pin_recovered = 0
    unrecovered = []

    def _run_classified_loop(nn: int, es: list[tuple[int, int]], col: list[int], st, mono: set[int]):
        cur = list(col)
        local_kinds = []
        mlen = 0
        steps = 0
        while count_cycles(nn, es, cur)[0] > 0 and steps < 64:
            ok_s, ncur, plen, kind = find_classified_alt_swap(nn, es, cur, st, mono)
            if not ok_s:
                return False, cur, local_kinds, mlen
            cur = ncur
            steps += 1
            local_kinds.append(kind)
            if plen > mlen:
                mlen = plen
        if count_cycles(nn, es, cur)[0] == 0:
            assert verify_2lf(nn, es, cur)[0]
            return True, cur, local_kinds, mlen
        return False, cur, local_kinds, mlen

    for grp, nm, nn, es in dedup:
        stats["total_graphs"] += 1
        order = deg2_top_order(nn, es)
        col, mono, st, c0 = build_pin_forest_smart(nn, es, order, mode="first")
        if c0 == 0:
            assert verify_2lf(nn, es, col)[0]
            stats["init_c0_zero"] += 1
            stats["solved_total"] += 1
            continue

        stats["has_initial_cycles"] += 1
        ok_sw, _, kinds, mlen = _run_classified_loop(nn, es, col, st, mono)
        if ok_sw:
            stats["first_mode_swap_ok"] += 1
            stats["solved_total"] += 1
            for knd in kinds:
                trail_kind_counts[knd] += 1
            max_swap_len = max(max_swap_len, mlen)
            continue

        stats["first_mode_swap_fail"] += 1
        rec = False
        for pmode_alt, pref3 in (("smart_eplus", False), ("first", True), ("smart_eplus", True)):
            ord2 = deg2_top_order(nn, es, prefer_deg3=pref3)
            col2, mono2, st2, c02 = build_pin_forest_smart(nn, es, ord2, mode=pmode_alt)
            if c02 == 0:
                assert verify_2lf(nn, es, col2)[0]
                rec = True
                break
            ok2, _, kinds2, mlen2 = _run_classified_loop(nn, es, col2, st2, mono2)
            if ok2:
                for knd in kinds2:
                    trail_kind_counts[knd] += 1
                max_swap_len = max(max_swap_len, mlen2)
                rec = True
                break
        if rec:
            alt_pin_recovered += 1
            stats["solved_total"] += 1
        else:
            unrecovered.append({"group": grp, "name": nm, "n": nn, "m": len(es)})

    # Direct Twin-C4 G12 alternating-trail repair (open simple OR closed odd at start)
    nonmax = [
        (nm, nn, es, find_twinc4_tuples_nonadj_p_w(nn, es)[0])
        for _, nm, nn, es in survivors_exact
        if len(es) <= 2 * nn - 4
    ]
    assert len(nonmax) == 12

    g12_per_surv = []
    g12_tot = Counter()
    for nm, nn, es, (v1, v2, p, w) in nonmax:
        n12, e12, vmap12 = delete_verts_relabel(nn, es, {v1, v2})
        p12, w12 = vmap12[p], vmap12[w]
        adj12 = adj_list(n12, e12)
        m12 = len(e12)

        sampled = repaired = failed = s_max_len = 0
        k_counts = Counter()
        with IncrementalTwoLF(n12, e12, solver_name="cadical195") as S:
            rp, bp = S.deg2_mono_vars(p12)
            rw, bw = S.deg2_mono_vars(w12)
            zr, zb = S._new_var(), S._new_var()
            S.solver.add_clause([-zr, rp])
            S.solver.add_clause([-zr, rw])
            S.solver.add_clause([-zb, bp])
            S.solver.add_clause([-zb, bw])
            act = S._new_var()
            S.solver.add_clause([-act, zr, zb])
            for _ in range(50):
                sat, col12 = S.solve([act])
                if not sat:
                    break
                assert verify_2lf(n12, e12, col12)[0]
                a_col = col12[adj12[p12][0][1]]
                assert is_deg2_mono_color(adj12, col12, p12, a_col)
                assert is_deg2_mono_color(adj12, col12, w12, a_col)
                sampled += 1
                g12_tot["sampled"] += 1
                ok_k, knd, plen = find_g12_alt_trail_repair(
                    n12, e12, adj12, col12, p12, w12, a_col, nn, es, p, w, v1, v2, vmap12
                )
                if ok_k:
                    repaired += 1
                    g12_tot["repaired"] += 1
                    k_counts[knd] += 1
                    g12_tot[knd] += 1
                    s_max_len = max(s_max_len, plen)
                else:
                    failed += 1
                    g12_tot["failed"] += 1
                S.solver.add_clause([-(i + 1) if col12[i] == 0 else (i + 1) for i in range(m12)])
        g12_per_surv.append({
            "name": nm,
            "sampled": sampled,
            "repaired": repaired,
            "failed": failed,
            "open_simple": k_counts["OPEN_SIMPLE"],
            "closed_odd_at_start": k_counts["CLOSED_ODD_AT_START"],
            "max_len": s_max_len,
        })

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "stress_stats": dict(stats),
        "trail_kind_counts": dict(trail_kind_counts),
        "max_swap_len": max_swap_len,
        "alt_pin_recovered": alt_pin_recovered,
        "unrecovered_count": len(unrecovered),
        "unrecovered_failures": unrecovered,
        "g12_twinc4_alt_trail_repair": {
            "totals": dict(g12_tot),
            "per_survivor": g12_per_surv,
        },
    }


# ---------------------------------------------------------------------------
# Part 24B Helpers & Runner: 4-to-1 Twin-C4 Contraction + Common-Nbr Star Hz
# ---------------------------------------------------------------------------


def build_twinc4_contract_graph(
    n: int, edges: list[tuple[int, int]], p: int, w: int, v1: int, v2: int
) -> dict:
    """
    Build `twinC4ContractGraph` matching Lean Section 3:
    If outer neighbors `{a1, a2}` of `p` and `{b1, b2}` of `w` are disjoint and `!adj(p,w)`,
    returns `{disjoint=True, n_h=n-3, e_h, c_star, vmap, a_pair=(a1,a2), b_pair=(b1,b2)}`.
    Otherwise returns `{disjoint=False, comm_nbrs=[...], pw_adj=bool}`.
    """
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert len(adj[p]) == 4 and len(adj[w]) == 4
    assert len(adj[v1]) == 2 and len(adj[v2]) == 2
    assert p in adj[v1] and w in adj[v1] and p in adj[v2] and w in adj[v2]
    pw_adj = w in adj[p]
    a_outer = sorted(z for z in adj[p] if z not in (v1, v2, w))
    b_outer = sorted(z for z in adj[w] if z not in (v1, v2, p))
    comm = sorted(set(a_outer) & set(b_outer))
    if pw_adj or comm:
        return {
            "disjoint": False,
            "pw_adj": pw_adj,
            "a_outer": a_outer,
            "b_outer": b_outer,
            "comm_nbrs": comm,
        }
    assert len(a_outer) == 2 and len(b_outer) == 2
    n0, e0, vmap = delete_verts_relabel(n, edges, {v1, v2, p, w})
    c_star = n0
    eh = normalize_edges(e0 + [(c_star, vmap[u]) for u in a_outer + b_outer])
    assert set(graph_degrees(n0 + 1, eh)) <= {2, 4}
    assert len(adj_list(n0 + 1, eh)[c_star]) == 4
    return {
        "disjoint": True,
        "n_h": n0 + 1,
        "e_h": eh,
        "c_star": c_star,
        "vmap": vmap,
        "a_pair": (a_outer[0], a_outer[1]),
        "b_pair": (b_outer[0], b_outer[1]),
    }


def extend_contract_coloring_lean(
    n: int,
    edges: list[tuple[int, int]],
    p: int,
    w: int,
    v1: int,
    v2: int,
    cinfo: dict,
    col_h: list[int],
) -> list[int]:
    """
    Exact Python witness matching `twinC4_contract_extend_fin`:
    constructs valid 2-LF on `G` directly from any 2-LF `col_h` on `twinC4ContractGraph`.
    """
    n_h = cinfo["n_h"]
    e_h = cinfo["e_h"]
    c_star = cinfo["c_star"]
    vmap = cinfo["vmap"]
    a1, a2 = cinfo["a_pair"]
    b1, b2 = cinfo["b_pair"]

    emap_h = {e: idx for idx, e in enumerate(e_h)}
    ca1 = col_h[emap_h[(min(c_star, vmap[a1]), max(c_star, vmap[a1]))]]
    ca2 = col_h[emap_h[(min(c_star, vmap[a2]), max(c_star, vmap[a2]))]]
    cb1 = col_h[emap_h[(min(c_star, vmap[b1]), max(c_star, vmap[b1]))]]
    cb2 = col_h[emap_h[(min(c_star, vmap[b2]), max(c_star, vmap[b2]))]]

    if ca1 == ca2:
        opp = 1 - ca1
        assert cb1 == opp and cb2 == opp
        c_pv1 = c_pv2 = opp
        c_wv1 = c_wv2 = ca1
    else:
        assert ca2 == 1 - ca1 and cb1 != cb2
        c_pv1, c_pv2 = ca1, ca2
        c_wv1, c_wv2 = ca1, ca2

    col_g = [0] * len(edges)
    for idx, (u, v) in enumerate(edges):
        if u not in (p, w, v1, v2) and v not in (p, w, v1, v2):
            col_g[idx] = col_h[emap_h[(min(vmap[u], vmap[v]), max(vmap[u], vmap[v]))]]
        else:
            s = frozenset((u, v))
            if s == frozenset((p, v1)):
                col_g[idx] = c_pv1
            elif s == frozenset((p, v2)):
                col_g[idx] = c_pv2
            elif s == frozenset((w, v1)):
                col_g[idx] = c_wv1
            elif s == frozenset((w, v2)):
                col_g[idx] = c_wv2
            elif s == frozenset((p, a1)):
                col_g[idx] = ca1
            elif s == frozenset((p, a2)):
                col_g[idx] = ca2
            elif s == frozenset((w, b1)):
                col_g[idx] = cb1
            elif s == frozenset((w, b2)):
                col_g[idx] = cb2
            else:
                raise RuntimeError(f"Unexpected edge {(u, v)} near Twin-C4")
    ok, msg = verify_2lf(n, edges, col_g)
    assert ok, f"Lean contractExtendColor failed verify_2lf: {msg}"
    return col_g


def build_common_nbr_star_graph(
    n: int, edges: list[tuple[int, int]], p: int, w: int, v1: int, v2: int, x: int
) -> dict:
    """
    Build `H_z = starGraph H0 aH bH` matching Section 4 of `EvenDeg24AltTrailAndContract_core.lean`.
    Requires deg(x)=4, unique common outer neighbor x (`a != b`), `!adj(p,w)`.
    """
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert (w not in adj[p]) and len(adj[x]) == 4
    a_outer = [z for z in adj[p] if z not in (v1, v2, x)]
    b_outer = [z for z in adj[w] if z not in (v1, v2, x)]
    assert len(a_outer) == 1 and len(b_outer) == 1
    a, b = a_outer[0], b_outer[0]
    if a == b or (a in adj[w]) or (b in adj[p]):
        return {"valid": False, "a": a, "b": b}
    n0, e0, vmap = delete_verts_relabel(n, edges, {v1, v2, p, w})
    z_star = n0
    aH, bH, xH = vmap[a], vmap[b], vmap[x]
    ehz = normalize_edges(e0 + [(z_star, aH), (z_star, bH)])
    degs_hz = graph_degrees(n0 + 1, ehz)
    assert degs_hz[z_star] == 2 and degs_hz[xH] == 2
    assert set(degs_hz) <= {2, 4}
    assert is_2_degenerate(n0 + 1, ehz)[0]
    return {
        "valid": True,
        "n_hz": n0 + 1,
        "e_hz": ehz,
        "n0": n0,
        "e0": e0,
        "vmap": vmap,
        "z_star": z_star,
        "aH": aH,
        "bH": bH,
        "xH": xH,
        "a": a,
        "b": b,
        "x": x,
    }


def _check_reachable_in_color(n0: int, e0: list[tuple[int, int]], col_h0: list[int], color: int, src: int, dst: int) -> bool:
    adj = [[] for _ in range(n0)]
    for idx, (u, v) in enumerate(e0):
        if col_h0[idx] == color:
            adj[u].append(v)
            adj[v].append(u)
    vis = [False] * n0
    vis[src] = True
    q = deque([src])
    while q:
        u = q.popleft()
        if u == dst:
            return True
        for v in adj[u]:
            if not vis[v]:
                vis[v] = True
                q.append(v)
    return False


def solve_hz_non_opp_mono_and_extend(
    n: int, edges: list[tuple[int, int]], p: int, w: int, v1: int, v2: int, hz_info: dict
) -> tuple[bool, list[int] | None, str | None]:
    """
    Dual-solver query for a 2-LF on `H_z` forbidding `opp_mono` (`deg_k(z_star)=2 & deg_{1-k}(xH)=2`),
    then reconstruct G's 2-LF via the exact Section 4 case split (`sub1a`, `mono_bichrom`,
    `opp_mono_x`, `opp_bichrom`) and verify with `verify_2lf`.
    """
    n_hz = hz_info["n_hz"]
    e_hz = hz_info["e_hz"]
    z_star = hz_info["z_star"]
    aH, bH, xH = hz_info["aH"], hz_info["bH"], hz_info["xH"]
    vmap = hz_info["vmap"]
    a, b, x = hz_info["a"], hz_info["b"], hz_info["x"]

    emap_hz = {e: i for i, e in enumerate(e_hz)}
    e_za = emap_hz[(min(z_star, aH), max(z_star, aH))]
    e_zb = emap_hz[(min(z_star, bH), max(z_star, bH))]
    adj_hz = adj_list(n_hz, e_hz)
    x_eids = [ei for _, ei in adj_hz[xH]]
    assert len(x_eids) == 2

    def _forbid_opp_mono(S: IncrementalTwoLF, act: int):
        la, lb = e_za + 1, e_zb + 1
        x0, x1 = x_eids[0] + 1, x_eids[1] + 1
        # k = 0 (Red on za, zb; Blue on x0, x1) -> forbid (la & lb & -x0 & -x1)
        S.solver.add_clause([-act, -la, -lb, x0, x1])
        # k = 1 (Blue on za, zb; Red on x0, x1) -> forbid (-la & -lb & x0 & x1)
        S.solver.add_clause([-act, la, lb, -x0, -x1])

    def _chk(col_hz: list[int]) -> bool:
        ca, cb = col_hz[e_za], col_hz[e_zb]
        cx0, cx1 = col_hz[x_eids[0]], col_hz[x_eids[1]]
        if ca == cb and cx0 == 1 - ca and cx1 == 1 - ca:
            return False
        return True

    sat, col_hz = dual_solve_constrained(n_hz, e_hz, _forbid_opp_mono, _chk)
    if not sat:
        return False, None, None

    ca, cb = col_hz[e_za], col_hz[e_zb]
    cx0, cx1 = col_hz[x_eids[0]], col_hz[x_eids[1]]
    opp_ca = 1 - ca
    dx_ca = (1 if cx0 == ca else 0) + (1 if cx1 == ca else 0)
    dx_opp = 2 - dx_ca

    # Extract H0 coloring
    n0 = hz_info["n0"]
    e0 = hz_info["e0"]
    emap_0 = {e: i for i, e in enumerate(e0)}
    col_h0 = [col_hz[emap_hz[e]] for e in e0]

    # Exact Section 4 assignments:
    # tuples: (c_pa, c_wb, c_px, c_wx, c_pv1, c_wv1, c_pv2, c_wv2), label
    if ca == cb:
        if dx_opp == 0:
            assign = (ca, ca, opp_ca, opp_ca, ca, opp_ca, opp_ca, ca)
            label = "sub1a"
        else:
            assert dx_opp == 1 and dx_ca == 1
            if not _check_reachable_in_color(n0, e0, col_h0, ca, xH, aH):
                assign = (ca, ca, ca, opp_ca, opp_ca, ca, opp_ca, opp_ca)
                label = "mono_bichrom_p"
            else:
                assert not _check_reachable_in_color(n0, e0, col_h0, ca, xH, bH)
                # Swapped (w, p) roles
                assign = (ca, ca, opp_ca, ca, ca, opp_ca, opp_ca, opp_ca)
                label = "mono_bichrom_w"
    else:
        assert cb == opp_ca
        if dx_opp == 0:
            assign = (ca, opp_ca, opp_ca, opp_ca, ca, ca, opp_ca, ca)
            label = "opp_mono_x_p"
        elif dx_ca == 0:
            assign = (ca, opp_ca, ca, ca, opp_ca, opp_ca, ca, ca)
            label = "opp_mono_x_w"
        else:
            assert dx_ca == 1 and dx_opp == 1
            assign = (ca, opp_ca, opp_ca, ca, ca, opp_ca, opp_ca, ca)
            label = "opp_bichrom"

    c_pa, c_wb, c_px, c_wx, c_pv1, c_wv1, c_pv2, c_wv2 = assign
    col_g = [0] * len(edges)
    for idx, (u, v) in enumerate(edges):
        if u not in (p, w, v1, v2) and v not in (p, w, v1, v2):
            col_g[idx] = col_h0[emap_0[(min(vmap[u], vmap[v]), max(vmap[u], vmap[v]))]]
        else:
            s = frozenset((u, v))
            if s == frozenset((p, v1)):
                col_g[idx] = c_pv1
            elif s == frozenset((p, v2)):
                col_g[idx] = c_pv2
            elif s == frozenset((w, v1)):
                col_g[idx] = c_wv1
            elif s == frozenset((w, v2)):
                col_g[idx] = c_wv2
            elif s == frozenset((p, x)):
                col_g[idx] = c_px
            elif s == frozenset((w, x)):
                col_g[idx] = c_wx
            elif s == frozenset((p, a)):
                col_g[idx] = c_pa
            elif s == frozenset((w, b)):
                col_g[idx] = c_wb
            else:
                raise RuntimeError(f"Unexpected edge {(u, v)} near Twin-C4 common nbr")
    ok, msg = verify_2lf(n, edges, col_g)
    assert ok, f"Section 4 star extension ({label}) failed verify_2lf: {msg}"
    return True, col_g, label


def run_part24b(rng: random.Random, survivors_exact) -> dict:
    t0 = time.monotonic()

    nonmax = [
        (nm, nn, es)
        for _, nm, nn, es in survivors_exact
        if len(es) <= 2 * nn - 4
    ]
    assert len(nonmax) == 12

    surv_stats = Counter()
    surv_details = []
    for nm, nn, es in nonmax:
        tcs = find_twinc4_tuples_nonadj_p_w(nn, es)
        disj = twodeg_c = non2d_c = comm_cnt = hz_sat = 0
        for v1, v2, p, w in tcs:
            cinfo = build_twinc4_contract_graph(nn, es, p, w, v1, v2)
            if cinfo["disjoint"]:
                disj += 1
                surv_stats["disjoint_tuples"] += 1
                if is_2_degenerate(cinfo["n_h"], cinfo["e_h"])[0]:
                    twodeg_c += 1
                    surv_stats["contract_2deg_tuples"] += 1
                    sat_h, col_h = dual_solve_plain_2lf(cinfo["n_h"], cinfo["e_h"])
                    assert sat_h
                    extend_contract_coloring_lean(nn, es, p, w, v1, v2, cinfo, col_h)
                    surv_stats["contract_extended_ok"] += 1
                else:
                    non2d_c += 1
                    surv_stats["contract_non2deg_tuples"] += 1
            else:
                if (not cinfo["pw_adj"]) and len(cinfo["comm_nbrs"]) == 1:
                    comm_cnt += 1
                    surv_stats["common_nbr_tuples"] += 1
                    x = cinfo["comm_nbrs"][0]
                    hz_info = build_common_nbr_star_graph(nn, es, p, w, v1, v2, x)
                    if hz_info["valid"]:
                        sat_hz, _col_g, _lbl = solve_hz_non_opp_mono_and_extend(nn, es, p, w, v1, v2, hz_info)
                        assert sat_hz
                        hz_sat += 1
                        surv_stats["hz_non_opp_mono_sat_and_ext"] += 1
        if twodeg_c >= 1:
            surv_stats["graphs_with_2deg_contract"] += 1
        if comm_cnt >= 1:
            surv_stats["graphs_with_common_nbr"] += 1
        surv_details.append({
            "name": nm,
            "n": nn,
            "m": len(es),
            "twinc4_tuples": len(tcs),
            "disjoint_tuples": disj,
            "twodeg_contract_tuples": twodeg_c,
            "non2deg_contract_tuples": non2d_c,
            "common_outer_nbr_tuples": comm_cnt,
            "hz_extended_ok": hz_sat,
        })

    # 200 seeded random Twin-C4 {2,4}-regular 2-degenerate census (n = 12..30)
    census_graphs = []
    seen = set()
    tries = 0
    while len(census_graphs) < 200 and tries < 4000:
        tries += 1
        choice = tries % 3
        if choice == 0:
            nn, es = lift_to_evenDeg24(*gen_twinc4_heavy_2deg(10 + 2 * (tries % 6), rng))
        else:
            nn, es = gen_native_even24_graph(12 + (tries % 18), rng)
        es = normalize_edges(es)
        if not (12 <= nn <= 30):
            continue
        if not is_2_degenerate(nn, es)[0] or set(graph_degrees(nn, es)) != {2, 4}:
            continue
        tcs = find_twinc4_tuples_nonadj_p_w(nn, es)
        nonadj_tcs = []
        adj = [set() for _ in range(nn)]
        for u, v in es:
            adj[u].add(v)
            adj[v].add(u)
        for v1, v2, p, w in tcs:
            if w not in adj[p]:
                nonadj_tcs.append((v1, v2, p, w))
        if not nonadj_tcs:
            continue
        key = (nn, tuple(es))
        if key in seen:
            continue
        seen.add(key)
        census_graphs.append((f"census_{len(census_graphs)}", nn, es, nonadj_tcs))
    assert len(census_graphs) == 200

    census_stats = Counter()
    hz_case_labels = Counter()
    for _nm, nn, es, tcs in census_graphs:
        census_stats["graphs"] += 1
        has_2deg_c = False
        has_comm = False
        has_any_valid_disj = False
        for v1, v2, p, w in tcs:
            census_stats["tuples_total"] += 1
            cinfo = build_twinc4_contract_graph(nn, es, p, w, v1, v2)
            if cinfo["disjoint"]:
                census_stats["disjoint_tuples"] += 1
                has_any_valid_disj = True
                if is_2_degenerate(cinfo["n_h"], cinfo["e_h"])[0]:
                    has_2deg_c = True
                    census_stats["contract_2deg_tuples"] += 1
                    sat_h, col_h = dual_solve_plain_2lf(cinfo["n_h"], cinfo["e_h"])
                    assert sat_h
                    extend_contract_coloring_lean(nn, es, p, w, v1, v2, cinfo, col_h)
                    census_stats["contract_extended_ok"] += 1
                else:
                    census_stats["contract_non2deg_tuples"] += 1
            else:
                if (not cinfo["pw_adj"]) and len(cinfo["comm_nbrs"]) == 1:
                    x = cinfo["comm_nbrs"][0]
                    hz_info = build_common_nbr_star_graph(nn, es, p, w, v1, v2, x)
                    if hz_info["valid"]:
                        has_comm = True
                        census_stats["common_nbr_valid_tuples"] += 1
                        sat_hz, _col_g, lbl = solve_hz_non_opp_mono_and_extend(nn, es, p, w, v1, v2, hz_info)
                        assert sat_hz
                        census_stats["hz_non_opp_mono_sat_and_ext"] += 1
                        hz_case_labels[lbl] += 1
        if has_2deg_c:
            census_stats["graphs_with_at_least_one_2deg_contract"] += 1
        if has_comm:
            census_stats["graphs_with_common_outer_nbr"] += 1
        if has_2deg_c or has_comm:
            census_stats["graphs_with_2deg_contract_or_hz"] += 1
        if has_any_valid_disj:
            census_stats["graphs_with_disjoint_twinc4"] += 1

    # Explicit common-outer-neighbor Twin-C4 witness stress (15 graphs)
    expl_comm_tested = expl_comm_ext = 0
    for idx in range(15):
        nn, es, (v1, v2, p, w, x) = build_twinc4_common_nbr_example(idx, rng)
        hz_info = build_common_nbr_star_graph(nn, es, p, w, v1, v2, x)
        assert hz_info["valid"]
        expl_comm_tested += 1
        sat_hz, _col_g, lbl = solve_hz_non_opp_mono_and_extend(nn, es, p, w, v1, v2, hz_info)
        assert sat_hz
        expl_comm_ext += 1
        hz_case_labels[f"explicit_{lbl}"] += 1

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "nonmaximal_12": {"stats": dict(surv_stats), "details": surv_details},
        "random_census_200": {
            "stats": dict(census_stats),
            "census_graphs_data": [(nm, nn, es, tcs) for nm, nn, es, tcs in census_graphs],
        },
        "explicit_common_nbr_15": {
            "tested": expl_comm_tested,
            "hz_non_opp_mono_sat_and_ext": expl_comm_ext,
        },
        "hz_case_labels": dict(hz_case_labels),
    }


# ---------------------------------------------------------------------------
# Part 24C: Structural Cuts on 12 Non-Maximal Survivors, V2Ind_ArmStar, H_126/127
# ---------------------------------------------------------------------------


def count_cut_structures(n: int, edges: list[tuple[int, int]]) -> tuple[int, int, int]:
    """Return (cut_vertices, nontrivial_2_vertex_cuts, nontrivial_2_edge_cuts)."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)

    def _comp_sizes(blocked_v: set[int], blocked_e: set[tuple[int, int]] | None = None) -> list[int]:
        vis = [v in blocked_v for v in range(n)]
        sizes = []
        for s in range(n):
            if vis[s]:
                continue
            q = deque([s])
            vis[s] = True
            sz = 0
            while q:
                u = q.popleft()
                sz += 1
                for w in adj[u]:
                    if vis[w]:
                        continue
                    if blocked_e and (min(u, w), max(u, w)) in blocked_e:
                        continue
                    vis[w] = True
                    q.append(w)
            sizes.append(sz)
        return sizes

    cut1 = 0
    for u in range(n):
        if len(_comp_sizes({u})) >= 2:
            cut1 += 1

    nt2v = 0
    for u, v in itertools.combinations(range(n), 2):
        szs = _comp_sizes({u, v})
        if sum(1 for s in szs if s >= 2) >= 2:
            nt2v += 1

    nt2e = 0
    for e1, e2 in itertools.combinations(edges, 2):
        szs = _comp_sizes(set(), {e1, e2})
        if sum(1 for s in szs if s >= 2) >= 2:
            nt2e += 1

    return cut1, nt2v, nt2e


def solve_no_same_mono_all_v2(n: int, edges: list[tuple[int, int]]) -> bool:
    """Dual-solver test of NoSameMono over ALL V_2 vertices simultaneously."""
    degs = graph_degrees(n, edges)
    v2s = [v for v, d in enumerate(degs) if d == 2]

    def _add(S: IncrementalTwoLF, act: int):
        for u, v in itertools.combinations(v2s, 2):
            S.add_pair_forbid(u, v, "same", act)

    sat, _ = dual_solve_constrained(n, edges, _add)
    return sat


def solve_g12_non_same_mono(n: int, edges: list[tuple[int, int]], p: int, w: int, v1: int, v2: int) -> bool:
    n12, e12, vmap12 = delete_verts_relabel(n, edges, {v1, v2})
    p12, w12 = vmap12[p], vmap12[w]

    def _add(S: IncrementalTwoLF, act: int):
        S.add_pair_forbid(p12, w12, "same", act)

    sat, _ = dual_solve_constrained(n12, e12, _add)
    return sat


def run_part24c(rng: random.Random, survivors_exact) -> dict:
    t0 = time.monotonic()
    nonmax = [
        (nm, nn, es)
        for _, nm, nn, es in survivors_exact
        if len(es) <= 2 * nn - 4
    ]
    assert len(nonmax) == 12

    surv_rows = []
    for nm, nn, es in nonmax:
        degs = graph_degrees(nn, es)
        v2_cnt = degs.count(2)
        tcs = find_twinc4_tuples_nonadj_p_w(nn, es)
        disj = twodeg_c = comm_cnt = 0
        g12_non_same_any = False
        for v1, v2, p, w in tcs:
            cinfo = build_twinc4_contract_graph(nn, es, p, w, v1, v2)
            if cinfo["disjoint"]:
                disj += 1
                if is_2_degenerate(cinfo["n_h"], cinfo["e_h"])[0]:
                    twodeg_c += 1
            elif (not cinfo["pw_adj"]) and len(cinfo["comm_nbrs"]) == 1:
                comm_cnt += 1
            if solve_g12_non_same_mono(nn, es, p, w, v1, v2):
                g12_non_same_any = True

        cut1, nt2v, nt2e = count_cut_structures(nn, es)
        order = deg2_top_order(nn, es)
        col, mono, st, c0 = build_pin_forest_smart(nn, es, order, mode="first")
        cur = list(col)
        steps = 0
        ok_sw = True
        while count_cycles(nn, es, cur)[0] > 0 and steps < 64:
            o1, ncur, _, _ = find_classified_alt_swap(nn, es, cur, st, mono)
            if not o1:
                ok_sw = False
                break
            cur = ncur
            steps += 1
        deg2_top_ok = (c0 == 0 or (ok_sw and count_cycles(nn, es, cur)[0] == 0))
        if deg2_top_ok:
            assert verify_2lf(nn, es, cur)[0]
        no_same_all = solve_no_same_mono_all_v2(nn, es)

        surv_rows.append({
            "name": nm,
            "n": nn,
            "m": len(es),
            "slack_2n_minus_3": (2 * nn - 3) - len(es),
            "v2_count": v2_cnt,
            "twinc4_count": len(tcs),
            "disjoint_twinc4_count": disj,
            "twodeg_contract_count": twodeg_c,
            "common_outer_nbr_twinc4_count": comm_cnt,
            "cut_vertices": cut1,
            "nt2vcuts": nt2v,
            "nt2ecuts": nt2e,
            "deg2_top_pins": len(mono),
            "deg2_top_success": deg2_top_ok,
            "no_same_mono_all_v2_dual_sat": no_same_all,
            "g12_non_same_mono_dual_sat": g12_non_same_any,
        })

    # V2Ind_ArmStar & TwoBlock24 audit
    raw_arm2_collapsed_note = "build_v2ind_arm_star(2) collapses C_2 parallel edges giving deg-3 hubs; V2Ind_ArmStar_2_Subdiv subdivides one (0,1) copy"
    arm_suite = [
        build_v2ind_two_block24(),
        build_v2ind_arm_star_2_subdiv(),
        build_v2ind_arm_star(3, "V2Ind_ArmStar_3"),
        build_v2ind_arm_star(4, "V2Ind_ArmStar_4"),
    ]
    arm_rows = []
    for nm, nn, es in arm_suite:
        degs = graph_degrees(nn, es)
        tcs = find_twinc4_tuples_nonadj_p_w(nn, es)
        disj = twodeg_c = 0
        for v1, v2, p, w in tcs:
            ci = build_twinc4_contract_graph(nn, es, p, w, v1, v2)
            if ci["disjoint"]:
                disj += 1
                if is_2_degenerate(ci["n_h"], ci["e_h"])[0]:
                    twodeg_c += 1
        order = deg2_top_order(nn, es)
        col, mono, st, c0 = build_pin_forest_smart(nn, es, order, mode="first")
        cur = list(col)
        steps = 0
        ok_sw = True
        while count_cycles(nn, es, cur)[0] > 0 and steps < 64:
            o1, ncur, _, _ = find_classified_alt_swap(nn, es, cur, st, mono)
            if not o1:
                ok_sw = False
                break
            cur = ncur
            steps += 1
        deg2_top_ok = (c0 == 0 or (ok_sw and count_cycles(nn, es, cur)[0] == 0))
        if deg2_top_ok:
            assert verify_2lf(nn, es, cur)[0]
        arm_rows.append({
            "name": nm,
            "n": nn,
            "m": len(es),
            "v2_count": degs.count(2),
            "twinc4_count": len(tcs),
            "disjoint_twinc4_count": disj,
            "twodeg_contract_count": twodeg_c,
            "deg2_top_pins": len(mono),
            "deg2_top_success": deg2_top_ok,
        })

    # H_126, H_126 - e, and H_127 bounded dual-solver probes
    fn27, fes27, ports27 = make_truncated_fragment(set(range(9)))
    n82, e82 = glue_3_copies_with_x0(fn27, fes27, ports27)
    n123, e_q123 = line_graph(n82, e82)
    assert n123 == 123 and len(e_q123) == 246

    rng17 = random.Random(202617066)
    e_h123, match3 = build_valid_submatching_for_s23(n123, e_q123, 3, rng17)
    assert e_h123 is not None and len(match3) == 3

    e_h126 = list(e_h123)
    v2_edges_126 = []
    for k_i, (u, v) in enumerate(match3):
        w = 123 + k_i
        e_h126.extend([(w, u), (w, v)])
        v2_edges_126.extend([(min(w, u), max(w, u)), (min(w, v), max(w, v))])
    e_h126 = normalize_edges(e_h126)
    assert len(e_h126) == 249
    assert is_2_degenerate(126, e_h126)[0] is False and is_23_sparse_exact(126, e_h126) is True

    h126_probe = {
        "n": 126,
        "m": len(e_h126),
        "deg_hist": dict(sorted(Counter(graph_degrees(126, e_h126)).items())),
        "is_23_sparse_exact": True,
        "is_2_degenerate": False,
        "probe": bounded_dual_probe(126, e_h126, timeout_s=5.0),
    }

    # Sample 3 V_2-incident deletions and 3 internal H_123 deletions
    v2_del_samples = sorted(set(v2_edges_126))[:3]
    h123_only_edges = [e for e in e_h126 if e[0] < 123 and e[1] < 123]
    h123_del_samples = rng.sample(h123_only_edges, 3)

    h126_del_probes = []
    for kind, target_e in [("v2_incident", e) for e in v2_del_samples] + [("h123_internal", e) for e in h123_del_samples]:
        es_sub = [e for e in e_h126 if e != target_e]
        assert len(es_sub) == 248
        h126_del_probes.append({
            "kind": kind,
            "deleted_edge": list(target_e),
            "n": 126,
            "m": len(es_sub),
            "is_2_degenerate": is_2_degenerate(126, es_sub)[0],
            "probe": bounded_dual_probe(126, es_sub, timeout_s=5.0),
        })

    # H_127: 4 subdivided independent edges of Q_123 -> {2: 4, 4: 123}, m = 250 = 2*127 - 4
    e_h123_4, match4 = build_valid_submatching_for_s23(n123, e_q123, 4, rng)
    assert e_h123_4 is not None and len(match4) == 4
    e_h127 = list(e_h123_4)
    for k_i, (u, v) in enumerate(match4):
        w = 123 + k_i
        e_h127.extend([(w, u), (w, v)])
    e_h127 = normalize_edges(e_h127)
    degs127 = graph_degrees(127, e_h127)
    assert len(e_h127) == 250 and set(degs127) == {2, 4} and degs127.count(2) == 4
    h127_probe = {
        "n": 127,
        "m": len(e_h127),
        "deg_hist": dict(sorted(Counter(degs127).items())),
        "is_23_sparse_exact": is_23_sparse_exact(127, e_h127),
        "is_2_degenerate": is_2_degenerate(127, e_h127)[0],
        "probe": bounded_dual_probe(127, e_h127, timeout_s=5.0),
    }

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "nonmaximal_12_audit": surv_rows,
        "arm_star_note": raw_arm2_collapsed_note,
        "arm_star_audit": arm_rows,
        "h126_probe": h126_probe,
        "h126_edge_deletions": h126_del_probes,
        "h127_probe": h127_probe,
    }


# ---------------------------------------------------------------------------
# Part 24D: Phase 25 Bridge Probe (Dense Obstruction Subsets + Alt Reductions)
# ---------------------------------------------------------------------------


def extract_minimal_non2deg_core(n_h: int, e_h: list[tuple[int, int]], c_star: int) -> dict:
    ok0, rem0 = is_2_degenerate(n_h, e_h)
    assert ok0 is False and len(rem0) >= 4
    rem_set = set(rem0)

    def _sub_edges(vs: set[int]) -> list[tuple[int, int]]:
        return [(u, v) for u, v in e_h if u in vs and v in vs]

    def _is_non2deg_induced(vs: set[int]) -> bool:
        if len(vs) < 4:
            return False
        ordered = sorted(vs)
        idx = {u: i for i, u in enumerate(ordered)}
        es_s = [(idx[u], idx[v]) for u, v in e_h if u in vs and v in vs]
        return not is_2_degenerate(len(ordered), es_s)[0]

    # Shrink rem_set greedily to minimal vertex-induced non-2-degenerate subset `S`
    cur_s = set(rem_set)
    changed = True
    while changed:
        changed = False
        # Prefer keeping c_star if possible unless non-c_star core already fails
        cand_list = sorted(cur_s, key=lambda v: (1 if v == c_star else 0, v))
        for v in cand_list:
            nxt = cur_s - {v}
            if _is_non2deg_induced(nxt):
                cur_s = nxt
                changed = True
                break

    es_rem = _sub_edges(rem_set)
    es_min = _sub_edges(cur_s)
    return {
        "full_3core_n": len(rem_set),
        "full_3core_m": len(es_rem),
        "full_3core_c_star_in": c_star in rem_set,
        "full_3core_exceeds_2k_sub_3": len(es_rem) > 2 * len(rem_set) - 3,
        "min_witness_n": len(cur_s),
        "min_witness_m": len(es_min),
        "min_witness_c_star_in": c_star in cur_s,
        "min_witness_exceeds_2k_sub_3": len(es_min) > 2 * len(cur_s) - 3,
        "min_witness_verts": sorted(cur_s),
        "full_3core_verts": sorted(rem_set),
    }


def _try_extend_h0_pair_to_g(
    n: int,
    edges: list[tuple[int, int]],
    p: int,
    w: int,
    v1: int,
    v2: int,
    a1: int,
    a2: int,
    b1: int,
    b2: int,
    vmap_h0: dict[int, int],
    e_h0: list[tuple[int, int]],
    col_h0: list[int],
) -> tuple[bool, list[int] | None]:
    """
    Given a valid 2-LF `col_h0` on `H0 = G - {p, w, v1, v2}`, test whether ANY
    of the 256 color assignments on the 8 removed edges extends cleanly to `G`.
    """
    emap_h0 = {e: idx for idx, e in enumerate(e_h0)}
    m = len(edges)
    base_col = [0] * m
    h0_deg = [{u: [0, 0] for u in (a1, a2, b1, b2)}]
    deg_h0_col = {u: [0, 0] for u in (a1, a2, b1, b2)}
    restored = {}
    for idx, (u, v) in enumerate(edges):
        if u not in (p, w, v1, v2) and v not in (p, w, v1, v2):
            c = col_h0[emap_h0[(min(vmap_h0[u], vmap_h0[v]), max(vmap_h0[u], vmap_h0[v]))]]
            base_col[idx] = c
            if u in deg_h0_col:
                deg_h0_col[u][c] += 1
            if v in deg_h0_col:
                deg_h0_col[v][c] += 1
        else:
            s = frozenset((u, v))
            if s == frozenset((p, a1)):
                restored["pa1"] = idx
            elif s == frozenset((p, a2)):
                restored["pa2"] = idx
            elif s == frozenset((w, b1)):
                restored["wb1"] = idx
            elif s == frozenset((w, b2)):
                restored["wb2"] = idx
            elif s == frozenset((p, v1)):
                restored["pv1"] = idx
            elif s == frozenset((p, v2)):
                restored["pv2"] = idx
            elif s == frozenset((w, v1)):
                restored["wv1"] = idx
            elif s == frozenset((w, v2)):
                restored["wv2"] = idx
    assert len(restored) == 8

    # Pre-filter valid local degrees at p, w, a1, a2, b1, b2 before full cycle check
    # Valid (pa1, pa2, pv1, pv2) has sum == 2; valid (wb1, wb2, wv1, wv2) has sum == 2.
    keys = ["pa1", "pa2", "wb1", "wb2", "pv1", "pv2", "wv1", "wv2"]
    for bits in range(256):
        vals = [(bits >> k) & 1 for k in range(8)]
        pa1, pa2, wb1, wb2, pv1, pv2, wv1, wv2 = vals
        if pa1 + pa2 + pv1 + pv2 != 2:
            continue
        if wb1 + wb2 + wv1 + wv2 != 2:
            continue
        if deg_h0_col[a1][pa1] >= 2 or deg_h0_col[a2][pa2] >= 2:
            continue
        if deg_h0_col[b1][wb1] >= 2 or deg_h0_col[b2][wb2] >= 2:
            continue
        cand = list(base_col)
        for kname, cval in zip(keys, vals):
            cand[restored[kname]] = cval
        if verify_2lf(n, edges, cand)[0]:
            return True, cand
    return False, None


def analyze_two_star_hpair_and_g12pw(
    n: int, edges: list[tuple[int, int]], p: int, w: int, v1: int, v2: int, cinfo: dict
) -> dict:
    a1, a2 = cinfo["a_pair"]
    b1, b2 = cinfo["b_pair"]
    n0, e0, vmap0 = delete_verts_relabel(n, edges, {v1, v2, p, w})
    assert is_2_degenerate(n0, e0)[0]

    # Pairing 1: z1~(a1,b1), z2~(a2,b2); Pairing 2: z1~(a1,b2), z2~(a2,b1)
    pairings = [
        ("pair1", ((a1, b1), (a2, b2))),
        ("pair2", ((a1, b2), (a2, b1))),
    ]
    pair_res = {}
    for pname, ((u1, v1p), (u2, v2p)) in pairings:
        z1, z2 = n0, n0 + 1
        ep = normalize_edges(
            e0 + [(z1, vmap0[u1]), (z1, vmap0[v1p]), (z2, vmap0[u2]), (z2, vmap0[v2p])]
        )
        np = n0 + 2
        assert np == n - 2 and is_2_degenerate(np, ep)[0] and set(graph_degrees(np, ep)) <= {2, 4}

        emap_p = {e: i for i, e in enumerate(ep)}
        # Dual-solver SAT test on H_pair
        sat_p, col_p = dual_solve_plain_2lf(np, ep)
        assert sat_p

        # Sample up to 10 colorings of H_pair (recording state + whether it extends to G)
        sampled = ext_ok = 0
        state_ext = Counter()
        state_fail = Counter()
        with IncrementalTwoLF(np, ep, "cadical195") as S:
            for _ in range(10):
                ok_s, col_s = S.solve()
                if not ok_s:
                    break
                sampled += 1
                col_h0 = [col_s[emap_p[e]] for e in e0]
                e_z1u = col_s[emap_p[(min(z1, vmap0[u1]), max(z1, vmap0[u1]))]]
                e_z1v = col_s[emap_p[(min(z1, vmap0[v1p]), max(z1, vmap0[v1p]))]]
                e_z2u = col_s[emap_p[(min(z2, vmap0[u2]), max(z2, vmap0[u2]))]]
                e_z2v = col_s[emap_p[(min(z2, vmap0[v2p]), max(z2, vmap0[v2p]))]]
                z1_mono = (e_z1u == e_z1v)
                z2_mono = (e_z2u == e_z2v)
                if z1_mono and z2_mono:
                    tag = "SAME_MONO" if e_z1u == e_z2u else "OPP_MONO"
                elif z1_mono or z2_mono:
                    tag = "ONE_MONO_ONE_BI"
                else:
                    tag = "BOTH_BI"

                ok_e, _ = _try_extend_h0_pair_to_g(
                    n, edges, p, w, v1, v2, a1, a2, b1, b2, vmap0, e0, col_h0
                )
                if ok_e:
                    ext_ok += 1
                    state_ext[tag] += 1
                else:
                    state_fail[tag] += 1
                S.solver.add_clause([-(i + 1) if col_s[i] == 0 else (i + 1) for i in range(len(ep))])

        # Check via dual-solver if ANY coloring extending OR avoiding SAME_MONO/BOTH_BI exists
        def _add_same_opp_only(S: IncrementalTwoLF, act: int):
            r1, b1v = S.deg2_mono_vars(z1)
            r2, b2v = S.deg2_mono_vars(z2)
            # forbid z1 bichrom & forbid z2 bichrom? No: allow ANY except SAME_MONO (`forbid z1,z2 same mono`)
            S.add_pair_forbid(z1, z2, "same", act)

        sat_no_same, col_ns = dual_solve_constrained(np, ep, _add_same_opp_only)
        no_same_ext = False
        if sat_no_same:
            col_h0_ns = [col_ns[emap_p[e]] for e in e0]
            no_same_ext, _ = _try_extend_h0_pair_to_g(
                n, edges, p, w, v1, v2, a1, a2, b1, b2, vmap0, e0, col_h0_ns
            )

        pair_res[pname] = {
            "sat": sat_p,
            "sampled": sampled,
            "extended": ext_ok,
            "state_ext": dict(state_ext),
            "state_fail": dict(state_fail),
            "no_same_mono_z12_sat": sat_no_same,
            "no_same_mono_z12_sample_ext": no_same_ext,
        }

    # Test G12 + (p, w)
    n12, e12, vmap12 = delete_verts_relabel(n, edges, {v1, v2})
    p12, w12 = vmap12[p], vmap12[w]
    e12pw = normalize_edges(e12 + [(p12, w12)])
    is2d_pw = is_2_degenerate(n12, e12pw)[0]
    sat_pw, col_pw = dual_solve_plain_2lf(n12, e12pw) if is2d_pw else (None, None)
    pw_ext = False
    if sat_pw:
        # Recover G12 coloring on e12 and test Twin-C4 extension
        emap12pw = {e: i for i, e in enumerate(e12pw)}
        col12_from_pw = [col_pw[emap12pw[e]] for e in e12]
        pw_ext, _ = _try_extend_twinc4_plain(n, edges, p, w, v1, v2, col12_from_pw, e12, vmap12)

    return {
        "h_pair": pair_res,
        "g12_plus_pw": {
            "is_2_degenerate": is2d_pw,
            "sat": sat_pw,
            "extended": pw_ext,
        },
    }


def run_part24d(survivors_exact, census_graphs_data) -> dict:
    t0 = time.monotonic()

    nonmax = [
        ("nonmax_survivor", nm, nn, es, find_twinc4_tuples_nonadj_p_w(nn, es))
        for _, nm, nn, es in survivors_exact
        if len(es) <= 2 * nn - 4
    ]
    census_items = [
        ("census_200", nm, nn, es, tcs)
        for nm, nn, es, tcs in census_graphs_data
    ]

    def _audit_collection(items):
        coll_stats = Counter()
        failing_records = []
        state_ext_agg = Counter()
        state_fail_agg = Counter()
        hpair_graphs_tested = 0
        hpair_both_sat_and_ext_sample = 0

        for grp, nm, nn, es, tcs in items:
            coll_stats["graphs"] += 1
            adj = [set() for _ in range(nn)]
            for u, v in es:
                adj[u].add(v)
                adj[v].add(u)
            edge_set = set(es)

            has_disj = False
            has_2deg_c = False
            has_comm_hz = False
            has_fail_c = False
            has_hpair_ext_sample = False

            for v1, v2, p, w in tcs:
                if w in adj[p]:
                    continue
                cinfo = build_twinc4_contract_graph(nn, es, p, w, v1, v2)
                if cinfo["disjoint"]:
                    has_disj = True
                    if is_2_degenerate(cinfo["n_h"], cinfo["e_h"])[0]:
                        has_2deg_c = True
                    else:
                        has_fail_c = True
                        coll_stats["failing_disjoint_contracts"] += 1
                        core_info = extract_minimal_non2deg_core(cinfo["n_h"], cinfo["e_h"], cinfo["c_star"])

                        # Inspect preimage B in G
                        rev_map = {v_h: v_g for v_g, v_h in cinfo["vmap"].items()}
                        pre_rem = set()
                        for uh in core_info["full_3core_verts"]:
                            if uh == cinfo["c_star"]:
                                pre_rem.update((p, w, v1, v2))
                            else:
                                pre_rem.add(rev_map[uh])
                        pre_edges = [(u, v) for u, v in es if u in pre_rem and v in pre_rem]
                        pre_slack = (2 * len(pre_rem) - 3) - len(pre_edges)

                        # Preimage of minimal witness S
                        pre_s = set()
                        for uh in core_info["min_witness_verts"]:
                            if uh == cinfo["c_star"]:
                                pre_s.update((p, w, v1, v2))
                            else:
                                pre_s.add(rev_map[uh])
                        pre_s_edges = [(u, v) for u, v in es if u in pre_s and v in pre_s]
                        pre_s_slack = (2 * len(pre_s) - 3) - len(pre_s_edges)

                        alt_res = analyze_two_star_hpair_and_g12pw(nn, es, p, w, v1, v2, cinfo)
                        hpair_graphs_tested += 1
                        tuple_hpair_ext = False
                        for pk in ("pair1", "pair2"):
                            pr = alt_res["h_pair"][pk]
                            if pr["extended"] > 0:
                                tuple_hpair_ext = True
                                has_hpair_ext_sample = True
                            for st_k, st_v in pr["state_ext"].items():
                                state_ext_agg[st_k] += st_v
                            for st_k, st_v in pr["state_fail"].items():
                                state_fail_agg[st_k] += st_v
                        if tuple_hpair_ext:
                            hpair_both_sat_and_ext_sample += 1

                        # Also check if ANOTHER Twin-C4 in G succeeds
                        other_2deg_c = False
                        other_comm_hz = False
                        for ov1, ov2, op, ow in tcs:
                            if (ov1, ov2, op, ow) == (v1, v2, p, w) or (ow in adj[op]):
                                continue
                            oci = build_twinc4_contract_graph(nn, es, op, ow, ov1, ov2)
                            if oci["disjoint"] and is_2_degenerate(oci["n_h"], oci["e_h"])[0]:
                                other_2deg_c = True
                            elif (not oci["disjoint"]) and len(oci["comm_nbrs"]) == 1:
                                ohz = build_common_nbr_star_graph(nn, es, op, ow, ov1, ov2, oci["comm_nbrs"][0])
                                if ohz["valid"]:
                                    other_comm_hz = True

                        failing_records.append({
                            "name": nm,
                            "n": nn,
                            "m": len(es),
                            "tuple": [v1, v2, p, w],
                            "core": {
                                "full_3core_n": core_info["full_3core_n"],
                                "full_3core_m": core_info["full_3core_m"],
                                "full_3core_c_star_in": core_info["full_3core_c_star_in"],
                                "full_3core_exceeds_2k_sub_3": core_info["full_3core_exceeds_2k_sub_3"],
                                "min_witness_n": core_info["min_witness_n"],
                                "min_witness_m": core_info["min_witness_m"],
                                "min_witness_c_star_in": core_info["min_witness_c_star_in"],
                                "min_witness_exceeds_2k_sub_3": core_info["min_witness_exceeds_2k_sub_3"],
                            },
                            "preimage_G_full_3core": {
                                "n_B": len(pre_rem),
                                "m_B": len(pre_edges),
                                "slack_2k_sub_3": pre_slack,
                            },
                            "preimage_G_min_witness": {
                                "n_S": len(pre_s),
                                "m_S": len(pre_s_edges),
                                "slack_2k_sub_3": pre_s_slack,
                            },
                            "other_twinc4_2deg_contract": other_2deg_c,
                            "other_twinc4_common_nbr_hz": other_comm_hz,
                            "alt_reductions": alt_res,
                        })
                elif (not cinfo["pw_adj"]) and len(cinfo["comm_nbrs"]) == 1:
                    hz = build_common_nbr_star_graph(nn, es, p, w, v1, v2, cinfo["comm_nbrs"][0])
                    if hz["valid"]:
                        has_comm_hz = True

            if has_2deg_c:
                coll_stats["graphs_with_2deg_contract"] += 1
            if has_comm_hz:
                coll_stats["graphs_with_common_nbr_hz"] += 1
            if has_2deg_c or has_comm_hz:
                coll_stats["graphs_covered_2deg_contract_or_hz"] += 1
            else:
                coll_stats["graphs_uncovered_by_2deg_or_hz"] += 1
                if not has_fail_c and has_disj is False:
                    coll_stats["graphs_uncovered_reason_no_valid_tuple"] += 1
            if has_fail_c:
                coll_stats["graphs_with_at_least_one_fail_contract"] += 1
                if has_2deg_c or has_comm_hz or has_hpair_ext_sample:
                    coll_stats["fail_graphs_covered_by_alt_twinc4_or_hpair"] += 1

        return {
            "stats": dict(coll_stats),
            "hpair_state_ext_agg": dict(state_ext_agg),
            "hpair_state_fail_agg": dict(state_fail_agg),
            "hpair_tuples_tested": hpair_graphs_tested,
            "hpair_tuples_with_extending_sample": hpair_both_sat_and_ext_sample,
            "failing_records_sample": failing_records[:25],
            "failing_records_total": len(failing_records),
            "failing_preimage_slack_hist": dict(
                sorted(Counter(r["preimage_G_min_witness"]["slack_2k_sub_3"] for r in failing_records).items())
            ),
            "failing_core_c_star_in": sum(1 for r in failing_records if r["core"]["min_witness_c_star_in"]),
            "failing_core_exceeds_2k_sub_3": sum(
                1 for r in failing_records if r["core"]["min_witness_exceeds_2k_sub_3"]
            ),
            "failing_g12_pw_2deg": sum(
                1 for r in failing_records if r["alt_reductions"]["g12_plus_pw"]["is_2_degenerate"]
            ),
            "failing_g12_pw_ext": sum(
                1 for r in failing_records if r["alt_reductions"]["g12_plus_pw"]["extended"]
            ),
        }

    nonmax_res = _audit_collection(nonmax)
    census_res = _audit_collection(census_items)

    return {
        "runtime_sec": round(time.monotonic() - t0, 3),
        "nonmaximal_12": nonmax_res,
        "census_200": census_res,
    }


def main() -> None:
    t_all = time.monotonic()
    rng = random.Random(SEED)
    bench, barriers, v2ind_suite, survivors_exact = load_phase20_suites()

    part24a = run_part24a(rng, bench, barriers, v2ind_suite, survivors_exact)
    print(
        f"[Part 24A] stress_solved={part24a['stress_stats']['solved_total']}/{part24a['stress_stats']['total_graphs']} "
        f"kinds={part24a['trail_kind_counts']} "
        f"g12_repair={part24a['g12_twinc4_alt_trail_repair']['totals']}"
    )

    part24b = run_part24b(rng, survivors_exact)
    print(
        f"[Part 24B] nonmax12_2deg_c={part24b['nonmaximal_12']['stats']} "
        f"census200={part24b['random_census_200']['stats']} "
        f"hz_labels={part24b['hz_case_labels']}"
    )

    part24c = run_part24c(rng, survivors_exact)
    print(
        f"[Part 24C] nonmax12_deg2top_ok={sum(1 for r in part24c['nonmaximal_12_audit'] if r['deg2_top_success'])}/12 "
        f"h126={part24c['h126_probe']['probe']} "
        f"h127={part24c['h127_probe']['probe']}"
    )

    census_graphs_data = part24b["random_census_200"].pop("census_graphs_data")
    part24d = run_part24d(survivors_exact, census_graphs_data)
    print(
        f"[Part 24D] nonmax12_fails={part24d['nonmaximal_12']['failing_records_total']} "
        f"census200_fails={part24d['census_200']['failing_records_total']} "
        f"census200_stats={part24d['census_200']['stats']}"
    )

    out = {
        "phase": 24,
        "seed": SEED,
        "runtime_sec": round(time.monotonic() - t_all, 3),
        "part24a": part24a,
        "part24b": part24b,
        "part24c": part24c,
        "part24d": part24d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Wrote {OUT_PATH} in {out['runtime_sec']}s")


if __name__ == "__main__":
    main()
