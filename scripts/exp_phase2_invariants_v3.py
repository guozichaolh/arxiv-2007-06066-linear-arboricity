import json
import os
import random
import sys
import time
from itertools import combinations, product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exp_phase2_automaton import (
    SHAPES,
    apply_perm_chunked,
    build_automaton_tables,
    make_canon_fn,
    run_part2_bfs,
    step_mask,
)
from sat_2lf import IncrementalTwoLF, adj_list, is_2_degenerate, normalize_edges, verify_2lf


OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase2_invariants_v3.json",
)


def graph_degrees(n: int, edges: list[tuple[int, int]]) -> list[int]:
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    return deg


def run_part1_33state_anatomy() -> dict:
    T = build_automaton_tables()
    canon_mask = make_canon_fn(T)
    bfs = run_part2_bfs(T, canon_mask, time_cap=10.0, state_cap=30000)
    assert bfs["stop_reason"] == "closed"
    all_states = list(bfs["parents"].keys())
    assert len(all_states) == 33, f"Expected 33 states, got {len(all_states)}"

    inv_names = [
        "DiffSlot",
        "SameSlot",
        "SameSlot_NoPath",
        "Prescribe3Slots",
        "Prescribe4Slots",
        "FreeFromV3",
        "Forbid2Pairs",
        "Forbid3Pairs",
    ]
    summary = {name: {"nonvacuous": 0, "passed": 0, "failed": 0, "failing_shapes": []} for name in inv_names}

    # Track exact 4-slot pattern coverage on (1,1,1,1,2)
    canon4_patterns = [(0, a, b, c) for a, b, c in product((0, 1), repeat=3)]
    prescribe4_coverage = {str(p): {"states_present": 0, "total_states": 0} for p in canon4_patterns}

    state_details = []

    for sh, mask in all_states:
        st = T["states"][sh]
        v3 = [v for v, d in enumerate(sh) if d == 1]
        v2 = [v for v, d in enumerate(sh) if d == 2]
        active = [st[i] for i in range(len(st)) if (mask >> i) & 1]

        res = {}

        # DiffSlot, SameSlot, SameSlot_NoPath
        if len(v3) >= 2:
            diff_ok = True
            same_ok = True
            same_np_ok = True
            for u, w in combinations(v3, 2):
                if not any((u in one) != (w in one) for one, _ in active):
                    diff_ok = False
                if not any((u in one) == (w in one) for one, _ in active):
                    same_ok = False
                if not any((u in one) == (w in one) and (u, w) != one and (u, w) not in two for one, two in active):
                    same_np_ok = False
            for k, val in (("DiffSlot", diff_ok), ("SameSlot", same_ok), ("SameSlot_NoPath", same_np_ok)):
                summary[k]["nonvacuous"] += 1
                summary[k]["passed" if val else "failed"] += 1
                if not val:
                    summary[k]["failing_shapes"].append((str(sh), hex(mask)))
            res["DiffSlot"] = diff_ok
            res["SameSlot"] = same_ok
            res["SameSlot_NoPath"] = same_np_ok

        # Prescribe3Slots
        if len(v3) >= 3:
            p3_ok = True
            target_pats = {(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1)}
            for u, v, w in combinations(v3, 3):
                seen = set()
                for one, _ in active:
                    b0, b1, b2 = int(u in one), int(v in one), int(w in one)
                    if b0 == 1:
                        b0, b1, b2 = 1 - b0, 1 - b1, 1 - b2
                    seen.add((b0, b1, b2))
                if seen != target_pats:
                    p3_ok = False
                    break
            summary["Prescribe3Slots"]["nonvacuous"] += 1
            summary["Prescribe3Slots"]["passed" if p3_ok else "failed"] += 1
            if not p3_ok:
                summary["Prescribe3Slots"]["failing_shapes"].append((str(sh), hex(mask)))
            res["Prescribe3Slots"] = p3_ok

        # Prescribe4Slots
        if len(v3) == 4:
            u0, u1, u2, u3 = v3
            seen4 = set()
            for one, _ in active:
                bits = [int(u0 in one), int(u1 in one), int(u2 in one), int(u3 in one)]
                if bits[0] == 1:
                    bits = [1 - b for b in bits]
                seen4.add(tuple(bits))
            for p in canon4_patterns:
                prescribe4_coverage[str(p)]["total_states"] += 1
                if p in seen4:
                    prescribe4_coverage[str(p)]["states_present"] += 1
            p4_ok = len(seen4) == 8
            summary["Prescribe4Slots"]["nonvacuous"] += 1
            summary["Prescribe4Slots"]["passed" if p4_ok else "failed"] += 1
            if not p4_ok and len(summary["Prescribe4Slots"]["failing_shapes"]) < 10:
                summary["Prescribe4Slots"]["failing_shapes"].append((str(sh), hex(mask), sorted(seen4)))
            res["Prescribe4Slots"] = p4_ok
            res["prescribe4_count"] = len(seen4)

        # FreeFromV3: every u in V3 has a state where its partner in one or two is in V2
        if v3 and v2:
            v2_set = set(v2)
            ff_ok = True
            for u in v3:
                found = False
                for one, (p1, p2) in active:
                    if u in one:
                        partner = one[1] if one[0] == u else one[0]
                        if partner in v2_set:
                            found = True
                            break
                    elif u in p1:
                        partner = p1[1] if p1[0] == u else p1[0]
                        if partner in v2_set:
                            found = True
                            break
                    elif u in p2:
                        partner = p2[1] if p2[0] == u else p2[0]
                        if partner in v2_set:
                            found = True
                            break
                if not found:
                    ff_ok = False
                    break
            summary["FreeFromV3"]["nonvacuous"] += 1
            summary["FreeFromV3"]["passed" if ff_ok else "failed"] += 1
            if not ff_ok:
                summary["FreeFromV3"]["failing_shapes"].append((str(sh), hex(mask)))
            res["FreeFromV3"] = ff_ok

        # Forbid2Pairs / Forbid3Pairs
        v3_pairs = list(combinations(v3, 2))
        if len(v3_pairs) >= 2:
            f2_ok = True
            for e1, e2 in combinations(v3_pairs, 2):
                if not any(
                    e1 != one and e1 not in two and e2 != one and e2 not in two
                    for one, two in active
                ):
                    f2_ok = False
                    break
            summary["Forbid2Pairs"]["nonvacuous"] += 1
            summary["Forbid2Pairs"]["passed" if f2_ok else "failed"] += 1
            if not f2_ok:
                summary["Forbid2Pairs"]["failing_shapes"].append((str(sh), hex(mask)))
            res["Forbid2Pairs"] = f2_ok

        if len(v3_pairs) >= 3:
            f3_ok = True
            for e1, e2, e3 in combinations(v3_pairs, 3):
                if not any(
                    e1 != one and e1 not in two and e2 != one and e2 not in two and e3 != one and e3 not in two
                    for one, two in active
                ):
                    f3_ok = False
                    break
            summary["Forbid3Pairs"]["nonvacuous"] += 1
            summary["Forbid3Pairs"]["passed" if f3_ok else "failed"] += 1
            if not f3_ok and len(summary["Forbid3Pairs"]["failing_shapes"]) < 10:
                summary["Forbid3Pairs"]["failing_shapes"].append((str(sh), hex(mask)))
            res["Forbid3Pairs"] = f3_ok

        state_details.append({"shape": str(sh), "mask_hex": hex(mask), "popcount": mask.bit_count(), "props": res})

    # Compute exact orbit-minimal antichain across the 33 states
    by_shape = {sh: [] for sh in SHAPES}
    for sh, mask in all_states:
        by_shape[sh].append(mask)

    minimal_by_shape = {}
    for sh in SHAPES:
        masks = by_shape[sh]
        ct = T["perm_chunk_tables"][sh]
        mins = []
        for m2 in masks:
            subsumed = False
            for m1 in masks:
                if m1 == m2:
                    continue
                if m1.bit_count() > m2.bit_count():
                    continue
                for c_tbl in ct:
                    rm1 = apply_perm_chunked(c_tbl, m1)
                    if (rm1 & m2) == rm1:
                        subsumed = True
                        break
                if subsumed:
                    break
            if not subsumed:
                mins.append(m2)
        minimal_by_shape[sh] = sorted(mins, key=lambda x: (x.bit_count(), x))

    # Verify closure of minimal_by_shape under all transitions
    closure_ok = True
    closure_checks = 0
    for sh, mins in minimal_by_shape.items():
        for m in mins:
            for u, w in T["pairs"][sh]:
                tr = T["trans"][(sh, u, w)]
                target_sh = tr[0]
                raw_out = step_mask(tr, m)
                ct_target = T["perm_chunk_tables"][target_sh]
                covered = False
                for m_min in minimal_by_shape[target_sh]:
                    for c_tbl in ct_target:
                        rm = apply_perm_chunked(c_tbl, m_min)
                        if (rm & raw_out) == rm:
                            covered = True
                            break
                    if covered:
                        break
                closure_checks += 1
                if not covered:
                    closure_ok = False

    # Cap failing_shapes lists in summary
    for k in summary:
        summary[k]["failing_shapes"] = summary[k]["failing_shapes"][:6]

    return {
        "total_states": len(all_states),
        "invariant_summary": summary,
        "prescribe4_coverage_on_11112": prescribe4_coverage,
        "minimal_antichain_sizes": {str(sh): len(v) for sh, v in minimal_by_shape.items()},
        "minimal_antichain_total": sum(len(v) for v in minimal_by_shape.values()),
        "minimal_antichain_masks": {
            str(sh): [{"mask_hex": hex(m), "popcount": m.bit_count()} for m in v]
            for sh, v in minimal_by_shape.items()
            if v
        },
        "minimal_antichain_closure_verified": closure_ok,
        "minimal_antichain_closure_checks": closure_checks,
    }


def add_deg3_slot_vars(S: IncrementalTwoLF, n: int, edges: list[tuple[int, int]]) -> dict[int, int]:
    al = adj_list(n, edges)
    slot_vars = {}
    for u in range(n):
        if len(al[u]) == 3:
            e1 = al[u][0][1] + 1
            e2 = al[u][1][1] + 1
            e3 = al[u][2][1] + 1
            s_u = S._new_var()
            # s_u = True <=> deg_R(u) = 1 (Red open slot), s_u = False <=> deg_R(u) = 2 (Blue open slot)
            S.solver.add_clause([-s_u, -e1, -e2])
            S.solver.add_clause([-s_u, -e1, -e3])
            S.solver.add_clause([-s_u, -e2, -e3])
            S.solver.add_clause([s_u, e1, e2])
            S.solver.add_clause([s_u, e1, e3])
            S.solver.add_clause([s_u, e2, e3])
            slot_vars[u] = s_u
    return slot_vars


def verify_slot_vars_on_solution(n: int, edges: list[tuple[int, int]], sol: list[int], expected_slots: dict[int, bool]) -> None:
    ok, msg = verify_2lf(n, edges, sol)
    assert ok, f"verify_2lf failed: {msg}"
    al = adj_list(n, edges)
    for u, want_red_open in expected_slots.items():
        deg_r = sum(1 for _, eidx in al[u] if sol[eidx] == 0)
        deg_b = sum(1 for _, eidx in al[u] if sol[eidx] == 1)
        assert deg_r + deg_b == 3
        if want_red_open:
            assert deg_r == 1 and deg_b == 2, f"Expected Red open slot at {u}, got deg_R={deg_r}"
        else:
            assert deg_r == 2 and deg_b == 1, f"Expected Blue open slot at {u}, got deg_R={deg_r}"


def build_k23(base: int, edges: list[tuple[int, int]], extra_hub_edge: bool = False) -> tuple[int, int, int]:
    a, b = base, base + 1
    u1, u2, u3 = base + 2, base + 3, base + 4
    for u in (u1, u2, u3):
        edges.append((a, u))
        edges.append((b, u))
    if extra_hub_edge:
        edges.append((a, b))
    return base + 5, a, b


def generate_non_maximal_suite(rng: random.Random) -> list[tuple[str, int, list[tuple[int, int]]]]:
    cases = []

    def add_case(name: str, n: int, edges: list[tuple[int, int]]):
        edges = normalize_edges(edges)
        deg = graph_degrees(n, edges)
        is_2d, _ = is_2_degenerate(n, edges)
        if not is_2d:
            raise AssertionError(f"{name}: not 2-degenerate")
        if max(deg) > 4:
            raise AssertionError(f"{name}: max deg {max(deg)} > 4")
        if len(edges) >= 2 * n - 3:
            raise AssertionError(f"{name}: not strictly non-maximal (m={len(edges)} >= 2n-3={2*n-3})")
        cases.append((name, n, edges))

    # 1. K2,3 & K2,4 & TwinC4
    e = []
    n, a, b = build_k23(0, e, False)
    add_case("K23", n, e)

    add_case("K24", 6, [(0, i) for i in range(2, 6)] + [(1, i) for i in range(2, 6)])
    add_case("TwinC4", 6, [(0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)])

    # 2. Chains and rings of K23 / K23+e with deg-3 vertices exposed
    # G10: two K23s with single bridge (b0, a1) leaving a0, b1 deg-3 (and a0, b1 bridged vs unbridged)
    for k_lobes in (2, 3, 4):
        e = []
        cur = 0
        hubs = []
        for _ in range(k_lobes):
            cur, a, b = build_k23(cur, e, False)
            hubs.append((a, b))
        for i in range(k_lobes - 1):
            e.append((hubs[i][1], hubs[i + 1][0]))
        add_case(f"K23_chain_{k_lobes}", cur, e)

        e2 = list(e) + [(hubs[-1][1], hubs[0][0])]
        add_case(f"K23_ring_{k_lobes}", cur, e2)

    # Chain of K23s joined at deg-2 twins so hubs STAY degree 3
    for k_lobes in (2, 3):
        e = []
        cur = 0
        # twins are base+2, base+3, base+4
        bases = []
        for _ in range(k_lobes):
            b_start = cur
            cur, _, _ = build_k23(cur, e, False)
            bases.append(b_start)
        for i in range(k_lobes - 1):
            e.append((bases[i] + 2, bases[i + 1] + 2))
            e.append((bases[i] + 3, bases[i + 1] + 3))
        add_case(f"K23_twin_linked_{k_lobes}", cur, e)

    # K3 with 3 K23s attached (hubs stay deg 3 or 4)
    for extra in (False, True):
        e = [(0, 1), (1, 2), (0, 2)]
        cur = 3
        for v in range(3):
            cur, a, b = build_k23(cur, e, False)
            e.append((v, a))
            if extra and v < 2:
                e.append((v, b))
        add_case(f"K3_3K23_extra{int(extra)}", cur, e)

    # C4 with K23s attached (cross and pendant leaving deg-3 hubs)
    e = [(0, 1), (1, 2), (2, 3), (0, 3)]
    cur = 4
    for v in range(4):
        cur, a, b = build_k23(cur, e, False)
        e.append((v, a))
    add_case("C4_4K23_deg3hubs", cur, e)

    # G15 plus a deg-3 splitter attachment (so V3 >= 2!)
    e = []
    cur = 0
    hubs = []
    for _ in range(3):
        cur, a, b = build_k23(cur, e, False)
        hubs.append((a, b))
    e.extend([(hubs[0][1], hubs[1][0]), (hubs[1][1], hubs[2][0]), (hubs[2][1], hubs[0][0])])
    # Note hubs are deg 4. Subdivide bridge (hubs[0][1], hubs[1][0])? No, subdivide creates deg-2.
    # Instead attach 2 more Twin-like deg-3 lobes sharing a bridge edge -> wait: attach a 4-vertex K4-e on 1 edge:
    # Easier: G15_bridge_split: leave bridge (hubs[2][1], hubs[0][0]) replaced by a new triangle-ish vertex?
    # Better: just leave (hubs[2][1], hubs[0][0]) unlinked, attach a new K4-e (vertices cur..cur+3) connecting hubs[2][1] and hubs[0][0] to deg-2 of K4-e!
    e2 = list(e[:-1])
    k4 = cur
    e2.extend([(k4, k4 + 1), (k4, k4 + 2), (k4, k4 + 3), (k4 + 1, k4 + 2), (k4 + 2, k4 + 3)])
    e2.append((hubs[2][1], k4 + 1))
    e2.append((hubs[0][0], k4 + 3))
    # Now k4, k4+2 stay deg 3! hubs[2][1] and hubs[0][0] deg 4!
    add_case("G15_with_K4e_deg3", cur + 4, e2)

    # Subdivided K4-e, K23, 3-sun, K3-pair leaving deg-3 vertices
    # Subdivide 2 edges of K4-e, then connect the 2 subdivision vertices to a deg-3 pair of a K23
    e = [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)]
    add_case("K4e_nonmax_if_pendant_skip", 6, [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (1, 4), (4, 5), (5, 3)])
    # K4e + K23 glued across deg-2 nodes
    e = [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)]
    cur, a, b = build_k23(4, e, False)
    e.extend([(1, a), (3, b)])
    add_case("K4e_plus_K23", cur, e)

    # Trees of deg-3/deg-4 vertices terminated by K23 lobes (leaving the b hubs at deg 3)
    for n_internal in (3, 4, 5):
        e = [(i, i + 1) for i in range(n_internal - 1)]
        cur = n_internal
        for i in range(n_internal):
            # attach 1 or 2 K23s to leave some deg-3 vertices
            cur, a, b = build_k23(cur, e, False)
            e.append((i, a))
            if i % 2 == 0:
                cur, a2, b2 = build_k23(cur, e, False)
                e.append((i, a2))
        add_case(f"Path{n_internal}_with_K23", cur, e)

    # Partial D01 / M111 wired networks leaving deg-3 vertices
    # D01 on (0, 1) where 0 and 1 are a K4-e's deg-3 vertices (already deg-3 in K4e -> total deg 4, leaving 1, 3 deg 2; or K23 hubs!)
    for g1 in ("M111", "D01"):
        e = []
        cur, a1, b1 = build_k23(0, e, False)
        cur, a2, b2 = build_k23(cur, e, False)
        # Attach g1 between a1 and a2? Connect (b1, b2) directly or leave b1, b2 deg 3!
        ga, gb = cur, cur + 1
        cur += 2
        e.extend([(a1, ga), (a2, gb)])
        if g1 == "M111":
            for _ in range(3):
                e.extend([(ga, cur), (gb, cur)])
                cur += 1
        else:
            for _ in range(3):
                e.extend([(ga, cur), (cur, cur + 1), (cur + 1, gb)])
                cur += 2
        add_case(f"TwoK23_wired_{g1}", cur, e)

    # 3. Random non-maximal 2-degenerate Delta<=4 graphs (n = 7..20)
    # Build via peeling order from 2..4 starting vertices (with possible disconnected births),
    # then add optional 2-deg-preserving edges keeping max_deg <= 4 and m < 2n - 3 and delta >= 2.
    rand_count = 0
    attempts = 0
    while rand_count < 130 and attempts < 800:
        attempts += 1
        n = rng.randint(7, 20)
        # Start with 2 vertices and 0 or 1 edge
        edges = [(0, 1)] if rng.random() < 0.5 else []
        deg = [len(edges)] * 2 + [0] * (n - 2)
        for v in range(2, n):
            # bias toward 2 neighbors, occasional 1 neighbor (will get hit later to reach deg >= 2)
            cands = [u for u in range(v) if deg[u] < 4]
            if not cands:
                break
            k_att = 2 if (len(cands) >= 2 and rng.random() < 0.78) else 1
            chosen = rng.sample(cands, k_att)
            for u in chosen:
                edges.append((u, v))
                deg[u] += 1
                deg[v] += 1
        # Promote any remaining deg <= 1 vertices (while maintaining 2-degeneracy and m < 2n - 3)
        for _ in range(25):
            if len(edges) >= 2 * n - 4:
                break
            low = [v for v in range(n) if deg[v] < 2]
            if low:
                u = rng.choice(low)
                cands = [w for w in range(n) if w != u and deg[w] < 4 and (min(u, w), max(u, w)) not in set(normalize_edges(edges))]
            else:
                cands_pairs = [
                    (u, w)
                    for u in range(n)
                    for w in range(u + 1, n)
                    if deg[u] < 4 and deg[w] < 4 and (u, w) not in set(normalize_edges(edges))
                ]
                if not cands_pairs or rng.random() < 0.4:
                    break
                u, w = rng.choice(cands_pairs)
                edges.append((u, w))
                if is_2_degenerate(n, edges)[0]:
                    deg[u] += 1
                    deg[w] += 1
                    continue
                else:
                    edges.pop()
                    break
            if not low:
                continue
            if not cands:
                break
            w = rng.choice(cands)
            edges.append((u, w))
            if is_2_degenerate(n, edges)[0]:
                deg[u] += 1
                deg[w] += 1
            else:
                edges.pop()
                break

        edges = normalize_edges(edges)
        deg = graph_degrees(n, edges)
        v3_cnt = sum(1 for d in deg if d == 3)
        if min(deg) >= 2 and max(deg) <= 4 and len(edges) < 2 * n - 3 and v3_cnt >= 2:
            if is_2_degenerate(n, edges)[0]:
                cases.append((f"rand_n{n}_{rand_count}", n, edges))
                rand_count += 1

    return cases


def verify_failure_glucose42(prop: str, name: str, n: int, edges: list[tuple[int, int]], detail: dict) -> dict:
    is_2d, _ = is_2_degenerate(n, edges)
    deg = graph_degrees(n, edges)
    assert is_2d and max(deg) <= 4 and len(edges) < 2 * n - 3

    S = IncrementalTwoLF(n, edges, solver_name="glucose42")
    slot_vars = add_deg3_slot_vars(S, n, edges)
    assumps = []

    if prop in ("DiffSlot", "SameSlot"):
        u, w = detail["pair"]
        assumps = [slot_vars[u], -slot_vars[w]] if prop == "DiffSlot" else [slot_vars[u], slot_vars[w]]
    elif prop == "Prescribe3Slots":
        u, v, w = detail["triple"]
        pat = detail["pattern"]
        assumps = [
            slot_vars[u] if pat[0] else -slot_vars[u],
            slot_vars[v] if pat[1] else -slot_vars[v],
            slot_vars[w] if pat[2] else -slot_vars[w],
        ]
    elif prop == "DiffSlot_plus_I1":
        u, w = detail["pair"]
        z = detail["z"]
        rz, bz = S.deg2_mono_vars(z)
        assumps = [slot_vars[u], -slot_vars[w], -rz, -bz]
    elif prop == "DiffSlot_plus_NoBlueMono":
        u, w = detail["pair"]
        v2 = [x for x, d in enumerate(deg) if d == 2]
        noblue = [-S.deg2_mono_vars(z)[1] for z in v2]
        s1, _ = S.solve(assumptions=[slot_vars[u], -slot_vars[w]] + noblue)
        s2, _ = S.solve(assumptions=[-slot_vars[u], slot_vars[w]] + noblue)
        assert not (s1 or s2)
        return {
            "property": prop,
            "graph": name,
            "n": n,
            "m": len(edges),
            "v2_count": len(v2),
            "v3_count": len(slot_vars),
            "is_2_degenerate": is_2d,
            "max_deg": max(deg),
            "detail": detail,
            "glucose42_sat_both_orientations": [s1, s2],
            "edges": edges,
        }
    elif prop == "OrderedSlot_plus_NoBlueMono":
        u, w = detail["pair"]
        ori = detail["orientation"]
        v2 = [x for x, d in enumerate(deg) if d == 2]
        noblue = [-S.deg2_mono_vars(z)[1] for z in v2]
        assumps = ([slot_vars[u], -slot_vars[w]] if ori == "RB" else [-slot_vars[u], slot_vars[w]]) + noblue
    elif prop == "DiffSlot_plus_SignNoMono":
        u, w = detail["pair"]
        sig = detail["sigma"]
        sig_a = [-S.deg2_mono_vars(int(z))[0] if s == 0 else -S.deg2_mono_vars(int(z))[1] for z, s in sig.items()]
        s1, _ = S.solve(assumptions=[slot_vars[u], -slot_vars[w]] + sig_a)
        s2, _ = S.solve(assumptions=[-slot_vars[u], slot_vars[w]] + sig_a)
        assert not (s1 or s2)
        return {
            "property": prop,
            "graph": name,
            "n": n,
            "m": len(edges),
            "v2_count": sum(1 for d in deg if d == 2),
            "v3_count": len(slot_vars),
            "is_2_degenerate": is_2d,
            "max_deg": max(deg),
            "detail": detail,
            "glucose42_sat_both_orientations": [s1, s2],
            "edges": edges,
        }

    sat, _ = S.solve(assumptions=assumps)
    assert sat is False, f"glucose42 did NOT confirm failure of {prop} on {name}"
    return {
        "property": prop,
        "graph": name,
        "n": n,
        "m": len(edges),
        "v2_count": sum(1 for d in deg if d == 2),
        "v3_count": len(slot_vars),
        "is_2_degenerate": is_2d,
        "max_deg": max(deg),
        "detail": detail,
        "glucose42_sat": sat,
        "edges": edges,
    }


def run_part2_nonmaximal(rng: random.Random) -> dict:
    cases = generate_non_maximal_suite(rng)
    props = [
        "DiffSlot",
        "SameSlot",
        "Prescribe3Slots",
        "DiffSlot_plus_I1",
        "DiffSlot_plus_NoBlueMono",
        "OrderedSlot_plus_NoBlueMono",
        "DiffSlot_plus_SignNoMono",
    ]
    stats = {p: {"graphs_tested": 0, "queries": 0, "passed": 0, "failed": 0} for p in props}
    failures = {p: [] for p in props}
    sanity_checks_sols = 0

    for g_idx, (name, n, edges) in enumerate(cases):
        deg = graph_degrees(n, edges)
        v3 = [u for u, d in enumerate(deg) if d == 3]
        v2 = [u for u, d in enumerate(deg) if d == 2]
        S = IncrementalTwoLF(n, edges, solver_name="cadical195")
        slot_vars = add_deg3_slot_vars(S, n, edges)
        mono2_vars = {z: S.deg2_mono_vars(z) for z in v2}

        # Pair list capped at 36
        all_pairs = list(combinations(v3, 2))
        if len(all_pairs) > 36:
            pairs = rng.sample(all_pairs, 36)
        else:
            pairs = all_pairs

        # DiffSlot & SameSlot
        if pairs:
            stats["DiffSlot"]["graphs_tested"] += 1
            stats["SameSlot"]["graphs_tested"] += 1
            for u, w in pairs:
                for p_name, lit_w in (("DiffSlot", -slot_vars[w]), ("SameSlot", slot_vars[w])):
                    stats[p_name]["queries"] += 1
                    sat, sol = S.solve(assumptions=[slot_vars[u], lit_w])
                    if sat:
                        stats[p_name]["passed"] += 1
                        if sanity_checks_sols < 60:
                            verify_slot_vars_on_solution(n, edges, sol, {u: True, w: (p_name == "SameSlot")})
                            sanity_checks_sols += 1
                    else:
                        stats[p_name]["failed"] += 1
                        if len(failures[p_name]) < 5:
                            failures[p_name].append((name, n, edges, {"pair": [u, w]}))

        # Prescribe3Slots
        all_triples = list(combinations(v3, 3))
        if all_triples:
            triples = rng.sample(all_triples, min(12, len(all_triples)))
            stats["Prescribe3Slots"]["graphs_tested"] += 1
            for u, v, w in triples:
                for pat in ((1, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)):
                    stats["Prescribe3Slots"]["queries"] += 1
                    assumps = [
                        slot_vars[u] if pat[0] else -slot_vars[u],
                        slot_vars[v] if pat[1] else -slot_vars[v],
                        slot_vars[w] if pat[2] else -slot_vars[w],
                    ]
                    sat, sol = S.solve(assumptions=assumps)
                    if sat:
                        stats["Prescribe3Slots"]["passed"] += 1
                        if sanity_checks_sols < 60:
                            verify_slot_vars_on_solution(
                                n, edges, sol, {u: bool(pat[0]), v: bool(pat[1]), w: bool(pat[2])}
                            )
                            sanity_checks_sols += 1
                    else:
                        stats["Prescribe3Slots"]["failed"] += 1
                        if len(failures["Prescribe3Slots"]) < 5:
                            failures["Prescribe3Slots"].append((name, n, edges, {"triple": [u, v, w], "pattern": list(pat)}))

        # DiffSlot_plus_I1
        if pairs and v2:
            p_sub = pairs[:12]
            z_sub = v2[:3]
            stats["DiffSlot_plus_I1"]["graphs_tested"] += 1
            for u, w in p_sub:
                for z in z_sub:
                    rz, bz = mono2_vars[z]
                    stats["DiffSlot_plus_I1"]["queries"] += 1
                    sat, _ = S.solve(assumptions=[slot_vars[u], -slot_vars[w], -rz, -bz])
                    if sat:
                        stats["DiffSlot_plus_I1"]["passed"] += 1
                    else:
                        stats["DiffSlot_plus_I1"]["failed"] += 1
                        if len(failures["DiffSlot_plus_I1"]) < 5:
                            failures["DiffSlot_plus_I1"].append((name, n, edges, {"pair": [u, w], "z": z}))

        # DiffSlot_plus_NoBlueMono & OrderedSlot_plus_NoBlueMono
        if pairs and v2:
            p_sub = pairs[:15]
            noblue = [-mono2_vars[z][1] for z in v2]
            stats["DiffSlot_plus_NoBlueMono"]["graphs_tested"] += 1
            stats["OrderedSlot_plus_NoBlueMono"]["graphs_tested"] += 1
            for u, w in p_sub:
                s1, _ = S.solve(assumptions=[slot_vars[u], -slot_vars[w]] + noblue)
                s2, _ = S.solve(assumptions=[-slot_vars[u], slot_vars[w]] + noblue)
                stats["DiffSlot_plus_NoBlueMono"]["queries"] += 1
                if s1 or s2:
                    stats["DiffSlot_plus_NoBlueMono"]["passed"] += 1
                else:
                    stats["DiffSlot_plus_NoBlueMono"]["failed"] += 1
                    if len(failures["DiffSlot_plus_NoBlueMono"]) < 5:
                        failures["DiffSlot_plus_NoBlueMono"].append((name, n, edges, {"pair": [u, w]}))

                stats["OrderedSlot_plus_NoBlueMono"]["queries"] += 2
                stats["OrderedSlot_plus_NoBlueMono"]["passed"] += int(s1) + int(s2)
                stats["OrderedSlot_plus_NoBlueMono"]["failed"] += int(not s1) + int(not s2)
                if not s1 and len(failures["OrderedSlot_plus_NoBlueMono"]) < 5:
                    failures["OrderedSlot_plus_NoBlueMono"].append(
                        (name, n, edges, {"pair": [u, w], "orientation": "RB"})
                    )
                if not s2 and len(failures["OrderedSlot_plus_NoBlueMono"]) < 5:
                    failures["OrderedSlot_plus_NoBlueMono"].append(
                        (name, n, edges, {"pair": [u, w], "orientation": "BR"})
                    )

        # DiffSlot_plus_SignNoMono
        if pairs and 1 <= len(v2) <= 4:
            p_sub = pairs[:8]
            if len(v2) <= 3:
                sigs = list(product((0, 1), repeat=len(v2)))
            else:
                sigs = [tuple(rng.choice((0, 1)) for _ in v2) for _ in range(8)]
            stats["DiffSlot_plus_SignNoMono"]["graphs_tested"] += 1
            for bits in sigs:
                sig_a = [-mono2_vars[z][0] if b == 0 else -mono2_vars[z][1] for z, b in zip(v2, bits)]
                for u, w in p_sub:
                    stats["DiffSlot_plus_SignNoMono"]["queries"] += 1
                    s1, _ = S.solve(assumptions=[slot_vars[u], -slot_vars[w]] + sig_a)
                    if s1:
                        stats["DiffSlot_plus_SignNoMono"]["passed"] += 1
                    else:
                        s2, _ = S.solve(assumptions=[-slot_vars[u], slot_vars[w]] + sig_a)
                        if s2:
                            stats["DiffSlot_plus_SignNoMono"]["passed"] += 1
                        else:
                            stats["DiffSlot_plus_SignNoMono"]["failed"] += 1
                            if len(failures["DiffSlot_plus_SignNoMono"]) < 5:
                                failures["DiffSlot_plus_SignNoMono"].append(
                                    (name, n, edges, {"pair": [u, w], "sigma": {str(z): b for z, b in zip(v2, bits)}})
                                )

    verified_failures = []
    for prop, items in failures.items():
        for name, n, edges, detail in items:
            verified_failures.append(verify_failure_glucose42(prop, name, n, edges, detail))

    return {
        "total_non_maximal_graphs": len(cases),
        "slot_var_sanity_sols_checked": sanity_checks_sols,
        "stats": stats,
        "verified_failures": verified_failures,
    }


def run_part3_adversarial_search(rng: random.Random, time_cap: float = 4.0) -> dict:
    t0 = time.perf_counter()
    graphs_tested = 0
    queries = {"DiffSlot": 0, "SameSlot": 0, "Prescribe3Slots": 0}
    failed_counts = {"DiffSlot": 0, "SameSlot": 0, "Prescribe3Slots": 0}
    raw_failures = {"DiffSlot": [], "SameSlot": [], "Prescribe3Slots": []}
    max_v4_ratio = 0.0

    # Build dense low-|V2| high-|V4| non-maximal 2-degenerate graphs by chaining/gluing K23 / K4e blocks + chord mutations
    while time.perf_counter() - t0 < time_cap:
        edges = []
        n = 0
        # Attach 2..5 K23/K4e blocks around a small core, saturating nearly all hubs to deg 4
        n_blocks = rng.randint(2, 5)
        ports = []
        for b_i in range(n_blocks):
            if rng.random() < 0.7:
                n, a, b = build_k23(n, edges, extra_hub_edge=(rng.random() < 0.3))
                ports.extend([a, b])
            else:
                k0 = n
                edges.extend([(k0, k0 + 1), (k0, k0 + 2), (k0, k0 + 3), (k0 + 1, k0 + 2), (k0 + 2, k0 + 3)])
                n += 4
                ports.extend([k0, k0 + 1, k0 + 2, k0 + 3])

        # Connect ports into a connected cycle/tree while checking degree <= 4 and 2-degeneracy
        rng.shuffle(ports)
        deg = graph_degrees(n, edges)
        edge_set = set(normalize_edges(edges))
        for i in range(len(ports)):
            u = ports[i]
            w = ports[(i + 1) % len(ports)]
            if u == w:
                continue
            ek = (min(u, w), max(u, w))
            if ek not in edge_set and deg[u] < 4 and deg[w] < 4:
                edges.append(ek)
                if len(edges) < 2 * n - 3 and is_2_degenerate(n, edges)[0]:
                    edge_set.add(ek)
                    deg[u] += 1
                    deg[w] += 1
                else:
                    edges.pop()

        # Optionally add chords between remaining deg < 4 nodes keeping V3 >= 2 and m < 2n - 3
        for _ in range(12):
            if len(edges) >= 2 * n - 4:
                break
            cands = [v for v in range(n) if deg[v] < 4]
            if len(cands) < 2:
                break
            u, w = rng.sample(cands, 2)
            ek = (min(u, w), max(u, w))
            if ek in edge_set:
                continue
            edges.append(ek)
            v3_now = sum(1 for x in range(n) if deg[x] + (1 if x in (u, w) else 0) == 3)
            if v3_now >= 2 and is_2_degenerate(n, edges)[0]:
                edge_set.add(ek)
                deg[u] += 1
                deg[w] += 1
            else:
                edges.pop()

        edges = normalize_edges(edges)
        deg = graph_degrees(n, edges)
        v3 = [v for v, d in enumerate(deg) if d == 3]
        if min(deg) < 2 or max(deg) > 4 or len(edges) >= 2 * n - 3 or len(v3) < 2:
            continue
        # Check connected via DFS
        al = adj_list(n, edges)
        seen = {0}
        st = [0]
        while st:
            x = st.pop()
            for y, _ in al[x]:
                if y not in seen:
                    seen.add(y)
                    st.append(y)
        if len(seen) != n:
            continue

        graphs_tested += 1
        v4_ratio = sum(1 for d in deg if d == 4) / n
        if v4_ratio > max_v4_ratio:
            max_v4_ratio = round(v4_ratio, 3)

        S = IncrementalTwoLF(n, edges, solver_name="cadical195")
        slot_vars = add_deg3_slot_vars(S, n, edges)
        pairs = list(combinations(v3, 2))
        if len(pairs) > 20:
            pairs = rng.sample(pairs, 20)
        for u, w in pairs:
            for p_name, lw in (("DiffSlot", -slot_vars[w]), ("SameSlot", slot_vars[w])):
                queries[p_name] += 1
                sat, _ = S.solve(assumptions=[slot_vars[u], lw])
                if not sat:
                    failed_counts[p_name] += 1
                    if len(raw_failures[p_name]) < 5:
                        raw_failures[p_name].append((f"adv_{graphs_tested}", n, edges, {"pair": [u, w]}))

        if len(v3) >= 3:
            triples = list(combinations(v3, 3))
            if len(triples) > 6:
                triples = rng.sample(triples, 6)
            for u, v, w in triples:
                for pat in ((1, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)):
                    queries["Prescribe3Slots"] += 1
                    assumps = [
                        slot_vars[u] if pat[0] else -slot_vars[u],
                        slot_vars[v] if pat[1] else -slot_vars[v],
                        slot_vars[w] if pat[2] else -slot_vars[w],
                    ]
                    sat, _ = S.solve(assumptions=assumps)
                    if not sat:
                        failed_counts["Prescribe3Slots"] += 1
                        if len(raw_failures["Prescribe3Slots"]) < 5:
                            raw_failures["Prescribe3Slots"].append(
                                (f"adv_{graphs_tested}", n, edges, {"triple": [u, v, w], "pattern": list(pat)})
                            )

    verified = []
    for prop, items in raw_failures.items():
        for name, n, edges, detail in items:
            verified.append(verify_failure_glucose42(prop, name, n, edges, detail))

    return {
        "elapsed_sec": round(time.perf_counter() - t0, 3),
        "graphs_tested": graphs_tested,
        "max_v4_ratio": max_v4_ratio,
        "queries": queries,
        "failed_counts": failed_counts,
        "verified_failures": verified,
    }


def main():
    t0 = time.perf_counter()
    rng = random.Random(20261205)
    part1 = run_part1_33state_anatomy()
    t1 = time.perf_counter()
    part2 = run_part2_nonmaximal(rng)
    t2 = time.perf_counter()
    part3 = run_part3_adversarial_search(rng, time_cap=4.0)
    t3 = time.perf_counter()

    report = {
        "total_runtime_sec": round(t3 - t0, 3),
        "part1_sec": round(t1 - t0, 3),
        "part2_sec": round(t2 - t1, 3),
        "part3_sec": round(t3 - t2, 3),
        "part1_33state_anatomy": part1,
        "part2_non_maximal": part2,
        "part3_adversarial_search": part3,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    print(
        json.dumps(
            {
                "total_runtime_sec": report["total_runtime_sec"],
                "part1_invariant_summary": {
                    k: {"nonvacuous": v["nonvacuous"], "passed": v["passed"], "failed": v["failed"]}
                    for k, v in part1["invariant_summary"].items()
                },
                "part1_minimal_antichain": {
                    "sizes": part1["minimal_antichain_sizes"],
                    "total": part1["minimal_antichain_total"],
                    "closure_verified": part1["minimal_antichain_closure_verified"],
                },
                "part2_non_maximal_graphs": part2["total_non_maximal_graphs"],
                "part2_stats": part2["stats"],
                "part2_verified_failures": len(part2["verified_failures"]),
                "part3_adversarial": {
                    "graphs_tested": part3["graphs_tested"],
                    "queries": part3["queries"],
                    "failed_counts": part3["failed_counts"],
                    "verified_failures": len(part3["verified_failures"]),
                },
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
