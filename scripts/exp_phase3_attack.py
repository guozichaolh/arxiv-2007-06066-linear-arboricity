import json
import os
import random
import sys
import time
from collections import deque
from itertools import combinations, product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exp_phase2_gates import (
    add_gate,
    check_sigmas_on_sol,
    graph_degrees,
    solve_sign_no_mono,
    validate_graph_and_sigmas,
)
from exp_phase2_invariants_v3 import (
    add_deg3_slot_vars,
    build_k23,
    verify_slot_vars_on_solution,
)
from sat_2lf import IncrementalTwoLF, adj_list, is_2_degenerate, normalize_edges, verify_2lf


OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase3_attack.json",
)


def make_g15() -> tuple[int, list[tuple[int, int]]]:
    edges = []
    for i in range(3):
        h0, h1, u, v, w = 5 * i, 5 * i + 1, 5 * i + 2, 5 * i + 3, 5 * i + 4
        edges.extend([(h0, h1), (h0, u), (h1, u), (h0, v), (h1, v), (h0, w), (h1, w)])
    edges.extend([(4, 9), (9, 14), (4, 14)])
    return 15, normalize_edges(edges)


def find_color_path_edges(
    n: int,
    al: list[list[tuple[int, int]]],
    colors: list[int],
    target_color: int,
    u: int,
    w: int,
) -> list[int] | None:
    """Return list of edge indices along a target_color path from u to w, or None."""
    parent = {u: None}
    q = deque([u])
    while q:
        cur = q.popleft()
        if cur == w:
            path = []
            while parent[cur] is not None:
                prev, eidx = parent[cur]
                path.append(eidx)
                cur = prev
            return path
        for nxt, eidx in al[cur]:
            if colors[eidx] == target_color and nxt not in parent:
                parent[nxt] = (cur, eidx)
                q.append(nxt)
    return None


def check_same_slot_nopath(
    n: int,
    edges: list[tuple[int, int]],
    u: int,
    w: int,
    sigmas: dict[int, int] | None = None,
    solver_name: str = "cadical195",
) -> tuple[bool, int | None, list[int] | None]:
    """Check if there exists c in {0, 1} and a 2-LF (respecting sigmas) with s(u)=s(w)=c and no c-path u~w."""
    al = adj_list(n, edges)
    for col_val in (0, 1):
        with IncrementalTwoLF(n, edges, solver_name=solver_name) as S:
            slots = add_deg3_slot_vars(S, n, edges)
            if sigmas:
                for v, s in sigmas.items():
                    rv, bv = S.deg2_mono_vars(v)
                    S.solver.add_clause([-rv] if s == 0 else [-bv])
            su, sw = slots[u], slots[w]
            assump = [su, sw] if col_val == 0 else [-su, -sw]

            def extra_cb(colors, tc=col_val):
                path = find_color_path_edges(n, al, colors, tc, u, w)
                if path is None:
                    return []
                if tc == 0:
                    return [[-(eidx + 1) for eidx in path]]
                return [[(eidx + 1) for eidx in path]]

            sat, sol = S.solve(assumptions=assump, extra_checker=extra_cb)
            if sat:
                verify_slot_vars_on_solution(n, edges, sol, {u: col_val == 0, w: col_val == 0})
                assert find_color_path_edges(n, al, sol, col_val, u, w) is None
                if sigmas:
                    ok, msg = check_sigmas_on_sol(n, edges, sol, sigmas)
                    assert ok, msg
                return True, col_val, sol
    return False, None, None


def verify_unsat_pair_glucose(
    n: int,
    edges: list[tuple[int, int]],
    u: int,
    w: int,
    want_slots: dict[int, bool],
    sigmas: dict[int, int],
) -> bool:
    """Confirm with independent glucose42 solver that (want_slots + sigmas) is UNSAT (returns True iff UNSAT)."""
    with IncrementalTwoLF(n, edges, solver_name="glucose42") as S:
        slots = add_deg3_slot_vars(S, n, edges)
        for v, s in sigmas.items():
            rv, bv = S.deg2_mono_vars(v)
            S.solver.add_clause([-rv] if s == 0 else [-bv])
        assump = [slots[v] if want_red else -slots[v] for v, want_red in want_slots.items()]
        sat, _ = S.solve(assumptions=assump)
        return not sat


def run_part1_gates_and_gstar(rng: random.Random) -> dict:
    # 1A. Build and test G* for OrderedSlot_plus_SignNoMono (testing both D01 and D10 bridges)
    gstar_results = {}
    for bridge in ("D10", "D01"):
        n = 2
        edges = []
        sigmas = {}
        n, edges, sigmas, _ = add_gate(n, edges, sigmas, "M111", 0, 0)
        n, edges, sigmas, _ = add_gate(n, edges, sigmas, "M000", 1, 1)
        n, edges, sigmas, _ = add_gate(n, edges, sigmas, bridge, 0, 1)
        edges = normalize_edges(edges)
        validate_graph_and_sigmas(n, edges, sigmas)

        sign_sat, _ = solve_sign_no_mono(n, edges, sigmas, solver_name="cadical195")
        slot_outcomes = {}
        with IncrementalTwoLF(n, edges, solver_name="cadical195") as S:
            slots = add_deg3_slot_vars(S, n, edges)
            for v, s in sigmas.items():
                rv, bv = S.deg2_mono_vars(v)
                S.solver.add_clause([-rv] if s == 0 else [-bv])
            for sa_red in (True, False):
                for sb_red in (True, False):
                    label = ("R" if sa_red else "B") + ("R" if sb_red else "B")
                    assump = [slots[0] if sa_red else -slots[0], slots[1] if sb_red else -slots[1]]
                    sat, sol = S.solve(assumptions=assump)
                    if sat:
                        verify_slot_vars_on_solution(n, edges, sol, {0: sa_red, 1: sb_red})
                        ok, msg = check_sigmas_on_sol(n, edges, sol, sigmas)
                        assert ok, msg
                    else:
                        assert verify_unsat_pair_glucose(n, edges, 0, 1, {0: sa_red, 1: sb_red}, sigmas)
                    slot_outcomes[label] = sat

        gstar_results[f"Gstar_{bridge}"] = {
            "n": n,
            "m": len(edges),
            "max_deg": max(graph_degrees(n, edges)),
            "is_2_degenerate": is_2_degenerate(n, edges)[0],
            "deg2_count": len(sigmas),
            "sigmas": {str(k): v for k, v in sorted(sigmas.items())},
            "edges": edges,
            "SignNoMono_sat": sign_sat,
            "slot_outcomes": slot_outcomes,
        }

    # Check DiffSlot_plus_SignNoMono, OrderedSlot_plus_NoBlueMono, SameSlot_NoPath_plus_SignNoMono,
    # Prescribe3Slots_plain, Prescribe3Slots_plus_NoBlueMono across adversarial wired networks.
    specs = {
        "DiffSlot_plus_SignNoMono": {"nonvac": 0, "passed": 0, "failed": 0, "witnesses": []},
        "OrderedSlot_plus_NoBlueMono": {"nonvac": 0, "passed": 0, "failed": 0, "witnesses": []},
        "SameSlot_NoPath_plus_SignNoMono": {"nonvac": 0, "passed": 0, "failed": 0, "witnesses": []},
        "Prescribe3Slots_plain": {"nonvac": 0, "passed": 0, "failed": 0, "witnesses": []},
        "Prescribe3Slots_plus_NoBlueMono": {"nonvac": 0, "passed": 0, "failed": 0, "witnesses": []},
    }

    networks = []
    # Fixed small structured wired cores (leaving 2..4 vertices of deg 3)
    gate_choices = ("M111", "M000", "D01", "D10")

    # Template A: 2 isolated vertices 0, 1; pair (0,0), (1,1), (0,1) -> deg(0)=3, deg(1)=3
    for gt0, gt1, gt2 in product(gate_choices, repeat=3):
        n = 2
        edges = []
        sigmas = {}
        n, edges, sigmas, _ = add_gate(n, edges, sigmas, gt0, 0, 0)
        n, edges, sigmas, _ = add_gate(n, edges, sigmas, gt1, 1, 1)
        n, edges, sigmas, _ = add_gate(n, edges, sigmas, gt2, 0, 1)
        edges = normalize_edges(edges)
        validate_graph_and_sigmas(n, edges, sigmas)
        networks.append((f"T2_{gt0}_{gt1}_{gt2}", n, edges, sigmas))

    # Template B: Triangle (0,1,2) with 1 port left per vertex + extra vertex 3 with 3 ports;
    # or K4-e (0..3) where 0,1 have 1 port, 2,3 have 2 ports -> attach 3 gates
    for idx in range(60):
        mode = idx % 3
        if mode == 0:
            # Edge (0,1) + 2 ports at 0, 2 ports at 1 -> 2 gates
            n = 2
            edges = [(0, 1)]
            sigmas = {}
            gts = (rng.choice(gate_choices), rng.choice(gate_choices))
            if idx % 2 == 0:
                n, edges, sigmas, _ = add_gate(n, edges, sigmas, gts[0], 0, 1)
                n, edges, sigmas, _ = add_gate(n, edges, sigmas, gts[1], 0, 1)
            else:
                n, edges, sigmas, _ = add_gate(n, edges, sigmas, gts[0], 0, 0)
                n, edges, sigmas, _ = add_gate(n, edges, sigmas, gts[1], 1, 1)
        elif mode == 1:
            # Triangle 0-1-2 + vertices 0,1,2 each need 1 more edge -> or add 1 extra gate each?
            # Triangle has deg 2 on each vertex -> pair 3 open slots across 0,1,2,3 (4 vertices, add 3 gates giving all deg 3)
            # 3 vertices of triangle + vertex 3 with 3 ports -> total 3*(1) + 3 = 6 ports -> 3 gates!
            n = 4
            edges = [(0, 1), (1, 2), (0, 2)]
            sigmas = {}
            pairs = [(0, 3), (1, 3), (2, 3)]
            if idx % 2 == 1:
                pairs = [(0, 1), (2, 3), (3, 3)]
            for hu, hv in pairs:
                n, edges, sigmas, _ = add_gate(n, edges, sigmas, rng.choice(gate_choices), hu, hv)
        else:
            # Diamond (K4-e) 0..3: degs (3,2,3,2), open slots (1,2,1,2) = 6 slots, add 3 gates hitting deg-3 target on a subset
            # Or just add 1 port to each of 0, 2, leaving 0, 2 deg-4 and 1, 3 deg-3? Attach a gate (0,2), then 1,3 get edge? No, deg-2 left:
            # Attach gate between (0, 1) and (2, 3), then add one extra port to 1? Better: K4-e + 2 vertices 4,5, edges (1,4),(3,5) leaving 0,1,2,3 deg3/4?
            # Simple: 4 vertices with 0-1, 1-2, 2-3, 3-0 (C4), attach 2 gates (0,2) and (1,3) -> ALL 0..3 are deg 3!
            n = 4
            edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
            sigmas = {}
            for hu, hv in [(0, 2), (1, 3)]:
                n, edges, sigmas, _ = add_gate(n, edges, sigmas, rng.choice(gate_choices), hu, hv)
        edges = normalize_edges(edges)
        validate_graph_and_sigmas(n, edges, sigmas)
        networks.append((f"RandW_{idx}", n, edges, sigmas))

    # Template C: Pure M111 wired networks (all internal sigmas == 1 => NoBlueMono) leaving deg-3 vertices
    for idx in range(40):
        k_v = rng.choice([2, 3, 4])
        n = k_v
        edges = []
        if k_v == 3:
            edges = [(0, 1), (1, 2)]  # degs 1,2,1 -> need 2,1,2 ports to reach deg 3? Sum=5 odd!
            # Instead degs via empty/single edge leaving odd/even:
            edges = [(0, 1)]
            pairs = [(0, 2), (1, 2), (0, 2)]  # degs: 0->3, 1->2, 2->3 -> attach (1, 3) wait
            pairs = [(0, 2), (1, 2), (0, 1)]  # Wait 0,1 already has (0,1) edge, add_gate (0,1) adds new hubs! Degs: 0->3,1->3,2->2
            # Give 2 one more port? Pair (0,0), (1,2), (2,2)? Sum=6: pair (0,2),(0,2),(1,2)? Degs: 0->3, 1->2, 2->3 -> No, want all deg 3:
            edges = [(0, 1), (1, 2), (0, 2)]
            pairs = [(0, 1), (2, 2)]  # impossible since degs become 3,3,4
            edges = []
            # 4 ports at 3 vertices: 3*3 = 9 odd! Need even # of deg-3 vertices (2 or 4).
            # 3 deg-3 + 1 deg-3 = 4 vertices:
            n = 4
            edges = [(0, 1), (2, 3)]
            pairs = [(0, 2), (1, 3), (0, 3), (1, 2)]
        elif k_v == 2:
            edges = []
            pairs = [(0, 0), (1, 1), (0, 1)]
        else:
            edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
            pairs = [(0, 2), (1, 3)]
        sigmas = {}
        for hu, hv in pairs:
            n, edges, sigmas, _ = add_gate(n, edges, sigmas, "M111", hu, hv)
        edges = normalize_edges(edges)
        validate_graph_and_sigmas(n, edges, sigmas)
        networks.append((f"PureM111_{idx}", n, edges, sigmas))

    for gname, n, edges, sigmas in networks:
        deg = graph_degrees(n, edges)
        v3 = [v for v, d in enumerate(deg) if d == 3]
        is_noblue = all(s == 1 for s in sigmas.values())

        # Check DiffSlot_plus_SignNoMono & OrderedSlot_plus_NoBlueMono
        if len(v3) >= 2:
            pairs_to_check = list(combinations(v3, 2))
            if len(pairs_to_check) > 3:
                pairs_to_check = rng.sample(pairs_to_check, 3)
            with IncrementalTwoLF(n, edges, solver_name="cadical195") as S:
                slots = add_deg3_slot_vars(S, n, edges)
                for v, s in sigmas.items():
                    rv, bv = S.deg2_mono_vars(v)
                    S.solver.add_clause([-rv] if s == 0 else [-bv])

                # DiffSlot_plus_SignNoMono
                diff_ok = True
                for u, w in pairs_to_check:
                    su, sw = slots[u], slots[w]
                    s1, sol1 = S.solve(assumptions=[su, -sw])
                    if s1:
                        verify_slot_vars_on_solution(n, edges, sol1, {u: True, w: False})
                        assert check_sigmas_on_sol(n, edges, sol1, sigmas)[0]
                    else:
                        s2, sol2 = S.solve(assumptions=[-su, sw])
                        if s2:
                            verify_slot_vars_on_solution(n, edges, sol2, {u: False, w: True})
                            assert check_sigmas_on_sol(n, edges, sol2, sigmas)[0]
                        else:
                            diff_ok = False
                            u1 = verify_unsat_pair_glucose(n, edges, u, w, {u: True, w: False}, sigmas)
                            u2 = verify_unsat_pair_glucose(n, edges, u, w, {u: False, w: True}, sigmas)
                            assert u1 and u2
                            if len(specs["DiffSlot_plus_SignNoMono"]["witnesses"]) < 3:
                                specs["DiffSlot_plus_SignNoMono"]["witnesses"].append((gname, n, u, w))
                            break
                specs["DiffSlot_plus_SignNoMono"]["nonvac"] += 1
                specs["DiffSlot_plus_SignNoMono"]["passed" if diff_ok else "failed"] += 1

                # OrderedSlot_plus_NoBlueMono
                if is_noblue:
                    ord_ok = True
                    for u, w in pairs_to_check:
                        for want_u, want_w in ((True, False), (False, True)):
                            su, sw = slots[u], slots[w]
                            a = [su if want_u else -su, sw if want_w else -sw]
                            sat, sol = S.solve(assumptions=a)
                            if sat:
                                verify_slot_vars_on_solution(n, edges, sol, {u: want_u, w: want_w})
                                assert check_sigmas_on_sol(n, edges, sol, sigmas)[0]
                            else:
                                ord_ok = False
                                assert verify_unsat_pair_glucose(n, edges, u, w, {u: want_u, w: want_w}, sigmas)
                                if len(specs["OrderedSlot_plus_NoBlueMono"]["witnesses"]) < 3:
                                    specs["OrderedSlot_plus_NoBlueMono"]["witnesses"].append((gname, n, u, w, want_u, want_w))
                                break
                        if not ord_ok:
                            break
                    specs["OrderedSlot_plus_NoBlueMono"]["nonvac"] += 1
                    specs["OrderedSlot_plus_NoBlueMono"]["passed" if ord_ok else "failed"] += 1

            # SameSlot_NoPath_plus_SignNoMono (test 1 pair per network to keep super fast)
            if gname.startswith("T2_") or int(gname.split("_")[-1]) < 20:
                u, w = pairs_to_check[0]
                ok_snp, col_v, _ = check_same_slot_nopath(n, edges, u, w, sigmas=sigmas)
                specs["SameSlot_NoPath_plus_SignNoMono"]["nonvac"] += 1
                specs["SameSlot_NoPath_plus_SignNoMono"]["passed" if ok_snp else "failed"] += 1
                if not ok_snp and len(specs["SameSlot_NoPath_plus_SignNoMono"]["witnesses"]) < 3:
                    specs["SameSlot_NoPath_plus_SignNoMono"]["witnesses"].append((gname, n, u, w))

        # Prescribe3Slots_plain and Prescribe3Slots_plus_NoBlueMono
        if len(v3) >= 3:
            a, b, c = v3[0], v3[1], v3[2]
            # plain
            with IncrementalTwoLF(n, edges, solver_name="cadical195") as Sp:
                slots = add_deg3_slot_vars(Sp, n, edges)
                p3_ok = True
                for b1, b2 in product((True, False), repeat=2):
                    sa, sb, sc = slots[a], slots[b], slots[c]
                    sat1, sol1 = Sp.solve(assumptions=[sa, sb if b1 else -sb, sc if b2 else -sc])
                    if sat1:
                        verify_slot_vars_on_solution(n, edges, sol1, {a: True, b: b1, c: b2})
                    else:
                        sat2, sol2 = Sp.solve(assumptions=[-sa, -sb if b1 else sb, -sc if b2 else sc])
                        if sat2:
                            verify_slot_vars_on_solution(n, edges, sol2, {a: False, b: not b1, c: not b2})
                        else:
                            p3_ok = False
                            if len(specs["Prescribe3Slots_plain"]["witnesses"]) < 3:
                                specs["Prescribe3Slots_plain"]["witnesses"].append((gname, n, (a, b, c), (True, b1, b2)))
                            break
                specs["Prescribe3Slots_plain"]["nonvac"] += 1
                specs["Prescribe3Slots_plain"]["passed" if p3_ok else "failed"] += 1

            # plus_NoBlueMono
            if is_noblue:
                with IncrementalTwoLF(n, edges, solver_name="cadical195") as Snb:
                    slots = add_deg3_slot_vars(Snb, n, edges)
                    for v, s in sigmas.items():
                        rv, bv = Snb.deg2_mono_vars(v)
                        Snb.solver.add_clause([-rv] if s == 0 else [-bv])
                    nb3_ok = True
                    for bits in product((True, False), repeat=3):
                        assump = [slots[v] if bit else -slots[v] for v, bit in zip((a, b, c), bits)]
                        sat, sol = Snb.solve(assumptions=assump)
                        if sat:
                            verify_slot_vars_on_solution(n, edges, sol, dict(zip((a, b, c), bits)))
                            assert check_sigmas_on_sol(n, edges, sol, sigmas)[0]
                        else:
                            nb3_ok = False
                            if len(specs["Prescribe3Slots_plus_NoBlueMono"]["witnesses"]) < 3:
                                specs["Prescribe3Slots_plus_NoBlueMono"]["witnesses"].append((gname, n, (a, b, c), bits))
                            break
                    specs["Prescribe3Slots_plus_NoBlueMono"]["nonvac"] += 1
                    specs["Prescribe3Slots_plus_NoBlueMono"]["passed" if nb3_ok else "failed"] += 1

    return {
        "Gstar": gstar_results,
        "wired_networks_tested": len(networks),
        "invariants": specs,
    }


def make_dense_2deg_graph(n: int, rng: random.Random) -> tuple[int, list[tuple[int, int]]]:
    """Generate a connected dense non-maximal 2-degenerate Delta<=4 graph."""
    adj = [set() for _ in range(n)]
    edges = [(0, 1)]
    adj[0].add(1); adj[1].add(0)
    for v in range(2, n):
        avail = [u for u in range(v) if len(adj[u]) < 4]
        k = 2 if (len(avail) >= 2 and rng.random() < 0.85) else min(1, len(avail))
        # bias toward lower indices / common neighbors to build diamonds & K23s
        if k == 2 and rng.random() < 0.65:
            u1 = rng.choice(avail)
            common_biased = [u for u in avail if u != u1 and (adj[u] & adj[u1])]
            u2 = rng.choice(common_biased) if common_biased else rng.choice([u for u in avail if u != u1])
            picks = [u1, u2]
        else:
            picks = rng.sample(avail, k)
        for u in picks:
            adj[v].add(u); adj[u].add(v)
            edges.append((u, v))
    edges = normalize_edges(edges)
    # Remove 1..3 edges to ensure strictly non-maximal if m == 2n-3, keeping min deg >= 2 if possible
    while len(edges) >= 2 * n - 3:
        cand = [e for e in edges if len(adj[e[0]]) >= 3 and len(adj[e[1]]) >= 3]
        drop = rng.choice(cand) if cand else rng.choice(edges)
        edges.remove(drop)
        adj[drop[0]].remove(drop[1]); adj[drop[1]].remove(drop[0])
    return n, edges


def run_part2_is_boundary(rng: random.Random) -> dict:
    cases = []

    def add_case(name, n, edges):
        edges = normalize_edges(edges)
        deg = graph_degrees(n, edges)
        assert is_2_degenerate(n, edges)[0], f"{name} not 2-deg"
        assert max(deg) <= 4, f"{name} maxdeg > 4"
        cases.append((name, n, edges))

    # Structured hard multi-lobe & small obstruction graphs
    add_case("k23e", 5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)])
    add_case("K23", 5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)])
    add_case("TwinC4", 6, [(0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)])
    g8_edges = [(0, 1), (0, 3), (0, 6), (0, 7), (1, 2), (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5)]
    add_case("G8", 8, g8_edges)
    n15, e15 = make_g15()
    add_case("G15", n15, e15)
    add_case("2xG15_bridge", 30, e15 + [(a + 15, b + 15) for a, b in e15] + [(2, 17)])
    add_case("gluedG15_3", 45, e15 + [(a + 15, b + 15) for a, b in e15] + [(a + 30, b + 30) for a, b in e15] + [(2, 17), (17, 32), (2, 32)])

    # G15_with_K4e_deg3 & K23 chains/rings
    for kl in (2, 3):
        e = []
        cur = 0
        hubs = []
        for _ in range(kl):
            cur, a, b = build_k23(cur, e, False)
            hubs.append((a, b))
        for i in range(kl - 1):
            e.append((hubs[i][1], hubs[i + 1][0]))
        add_case(f"K23_chain_{kl}", cur, e)
        if kl >= 2:
            add_case(f"K23_ring_{kl}", cur, e + [(hubs[-1][1], hubs[0][0])])

    # G15_with_K4e_deg3 (exact construction from exp_phase2_invariants_v3.py)
    e_gk = []
    cur_gk = 0
    hubs_gk = []
    for _ in range(3):
        cur_gk, a_gk, b_gk = build_k23(cur_gk, e_gk, False)
        hubs_gk.append((a_gk, b_gk))
    e_gk.extend([(hubs_gk[0][1], hubs_gk[1][0]), (hubs_gk[1][1], hubs_gk[2][0])])
    k4 = cur_gk
    e_gk.extend([(k4, k4 + 1), (k4, k4 + 2), (k4, k4 + 3), (k4 + 1, k4 + 2), (k4 + 2, k4 + 3)])
    e_gk.append((hubs_gk[2][1], k4 + 1))
    e_gk.append((hubs_gk[0][0], k4 + 3))
    add_case("G15_with_K4e_deg3", cur_gk + 4, e_gk)

    for idx in range(90):
        n_cur = rng.randint(7, 20)
        nn, ee = make_dense_2deg_graph(n_cur, rng)
        add_case(f"DenseRand_{idx}", nn, ee)

    invs = [
        "DiffSlot_one_pair_plus_IS",
        "DiffSlot_matching_T_plus_IS",
        "DiffSlot_matching_T_only",
        "I_disjoint_P3",
        "I_Case5C_triple",
        "I_disjoint_C3",
        "I_disjoint_K4",
        "I_maxdeg2_P4",
        "I_maxdeg2_C4",
        "I_S_plus_NoBlueMono",
    ]
    stats = {k: {"nonvac": 0, "passed": 0, "failed": 0, "first_ce": None} for k in invs}

    def solve_with_pairs(S: IncrementalTwoLF, pairs_mode: list[tuple[int, int, str]], slot_pairs=None, noblue_v2=None):
        act = S._new_var()
        for u, v, mode in pairs_mode:
            S.add_pair_forbid(u, v, mode, act)
        assump = [act]
        if noblue_v2:
            for v in noblue_v2:
                _, bv = S.deg2_mono_vars(v)
                S.solver.add_clause([-act, -bv])
        if slot_pairs:
            slots = S._slot_cache
            # force s(a) != s(b) via XOR
            for a, b in slot_pairs:
                sa, sb = slots[a], slots[b]
                S.solver.add_clause([-act, sa, sb])
                S.solver.add_clause([-act, -sa, -sb])
        sat, sol = S.solve(assumptions=assump)
        return sat, sol

    for gname, n, edges in cases:
        deg = graph_degrees(n, edges)
        v2 = [v for v, d in enumerate(deg) if d == 2]
        v3 = [v for v, d in enumerate(deg) if d == 3]

        with IncrementalTwoLF(n, edges, solver_name="cadical195") as S:
            S._slot_cache = add_deg3_slot_vars(S, n, edges)
            for v in v2:
                S.deg2_mono_vars(v)

            def check_inv(name, pairs_gen_fn, use_slots=False, noblue=False):
                # Test up to 5 adversarial/random configs per graph
                configs = pairs_gen_fn()
                if not configs:
                    return
                stats[name]["nonvac"] += 1
                for cfg in configs:
                    if use_slots:
                        slot_pairs, pairs_mode = cfg
                    else:
                        slot_pairs, pairs_mode = None, cfg
                    sat, sol = solve_with_pairs(S, pairs_mode, slot_pairs=slot_pairs, noblue_v2=(v2 if noblue else None))
                    if sat:
                        ok, msg = verify_2lf(n, edges, sol)
                        assert ok, msg
                    else:
                        # Cross-verify UNSAT with glucose42
                        with IncrementalTwoLF(n, edges, solver_name="glucose42") as Sg:
                            Sg._slot_cache = add_deg3_slot_vars(Sg, n, edges)
                            for v in v2:
                                Sg.deg2_mono_vars(v)
                            sat_g, _ = solve_with_pairs(Sg, pairs_mode, slot_pairs=slot_pairs, noblue_v2=(v2 if noblue else None))
                            assert not sat_g, f"Cadical/Glucose mismatch on {gname} {name}"
                        stats[name]["failed"] += 1
                        if stats[name]["first_ce"] is None:
                            stats[name]["first_ce"] = {
                                "graph": gname,
                                "n": n,
                                "m": len(edges),
                                "config": cfg,
                                "edges": edges if n <= 20 else f"({n}v,{len(edges)}e)",
                            }
                        return
                stats[name]["passed"] += 1

            # Helper random partitioners
            def rand_matching(verts):
                p = list(verts)
                rng.shuffle(p)
                return [(p[2 * i], p[2 * i + 1]) for i in range(len(p) // 2)]

            def gen_diff_one_pair_plus_IS():
                if len(v3) < 2:
                    return []
                out = []
                all_p = list(combinations(v3, 2))
                for _ in range(4):
                    sp = [rng.choice(all_p)]
                    S_pairs = [(a, b, "both") for a, b in rand_matching(v2)]
                    out.append((sp, S_pairs))
                return out

            def gen_diff_T_plus_IS():
                if len(v3) < 2:
                    return []
                return [(rand_matching(v3), [(a, b, "both") for a, b in rand_matching(v2)]) for _ in range(4)]

            def gen_diff_T_only():
                if len(v3) < 2:
                    return []
                return [(rand_matching(v3), []) for _ in range(4)]

            def gen_P3():
                if len(v2) < 3:
                    return []
                out = []
                iters = [list(v2)]
                for _ in range(4):
                    p = list(v2); rng.shuffle(p); iters.append(p)
                for p in iters:
                    pm = []
                    for i in range(0, len(p) - 2, 3):
                        a, mid, b = p[i], p[i + 1], p[i + 2]
                        pm.append((a, mid, "both"))
                        pm.append((mid, b, "both"))
                    out.append(pm)
                return out

            def gen_Case5C():
                if len(v2) < 3:
                    return []
                out = []
                for k_tr in range(5):
                    p = list(v2)
                    if k_tr > 0:
                        rng.shuffle(p)
                    # Special adversarial ordering on G15/gluedG15: spread across lobes
                    pm = []
                    for i in range(0, len(p) - 2, 3):
                        pv, u, z = p[i], p[i + 1], p[i + 2]
                        pm.append((pv, u, "both"))
                        pm.append((pv, z, "both"))
                        pm.append((u, z, "opp"))
                    out.append(pm)
                return out

            def gen_C3():
                if len(v2) < 3:
                    return []
                out = []
                for k_tr in range(5):
                    p = list(v2)
                    if k_tr > 0:
                        rng.shuffle(p)
                    pm = []
                    for i in range(0, len(p) - 2, 3):
                        a, b, c = p[i], p[i + 1], p[i + 2]
                        pm.extend([(a, b, "both"), (b, c, "both"), (a, c, "both")])
                    out.append(pm)
                return out

            def gen_K4():
                if len(v2) < 4:
                    return []
                out = []
                for k_tr in range(5):
                    p = list(v2)
                    if k_tr > 0:
                        rng.shuffle(p)
                    pm = []
                    for i in range(0, len(p) - 3, 4):
                        q = p[i : i + 4]
                        for x, y in combinations(q, 2):
                            pm.append((x, y, "both"))
                    out.append(pm)
                return out

            def gen_P4():
                if len(v2) < 4:
                    return []
                out = []
                for k_tr in range(5):
                    p = list(v2)
                    if k_tr > 0:
                        rng.shuffle(p)
                    pm = []
                    for i in range(0, len(p) - 3, 4):
                        a, b, c, d = p[i : i + 4]
                        pm.extend([(a, b, "both"), (b, c, "both"), (c, d, "both")])
                    out.append(pm)
                return out

            def gen_C4():
                if len(v2) < 4:
                    return []
                out = []
                for k_tr in range(5):
                    p = list(v2)
                    if k_tr > 0:
                        rng.shuffle(p)
                    pm = []
                    for i in range(0, len(p) - 3, 4):
                        a, b, c, d = p[i : i + 4]
                        pm.extend([(a, b, "both"), (b, c, "both"), (c, d, "both"), (d, a, "both")])
                    out.append(pm)
                return out

            def gen_IS_noblue():
                if not v2:
                    return []
                out = []
                for k_tr in range(4):
                    pm = [(a, b, "both") for a, b in rand_matching(v2)]
                    out.append(pm)
                return out

            check_inv("DiffSlot_one_pair_plus_IS", gen_diff_one_pair_plus_IS, use_slots=True)
            check_inv("DiffSlot_matching_T_plus_IS", gen_diff_T_plus_IS, use_slots=True)
            check_inv("DiffSlot_matching_T_only", gen_diff_T_only, use_slots=True)
            check_inv("I_disjoint_P3", gen_P3)
            check_inv("I_Case5C_triple", gen_Case5C)
            check_inv("I_disjoint_C3", gen_C3)
            check_inv("I_disjoint_K4", gen_K4)
            check_inv("I_maxdeg2_P4", gen_P4)
            check_inv("I_maxdeg2_C4", gen_C4)
            check_inv("I_S_plus_NoBlueMono", gen_IS_noblue, noblue=True)

    return {
        "graphs_tested": len(cases),
        "invariants": stats,
    }


def run_part3_g8_obstruction() -> dict:
    n = 8
    edges = normalize_edges([
        (0, 1), (0, 3), (0, 6), (0, 7),
        (1, 2), (1, 6), (1, 7),
        (2, 3), (2, 4), (2, 5),
        (3, 4), (3, 5),
    ])
    deg = graph_degrees(n, edges)
    is_2d, peel = is_2_degenerate(n, edges)
    assert is_2d and max(deg) == 4 and len(edges) == 12 < 2 * n - 3

    edge_set = set(edges)
    addable = []
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) in edge_set:
                continue
            cand = edges + [(u, v)]
            if max(graph_degrees(n, cand)) <= 4 and is_2_degenerate(n, cand)[0]:
                addable.append((u, v))

    with IncrementalTwoLF(n, edges, solver_name="cadical195") as S:
        sat, sol = S.solve()
        assert sat and verify_2lf(n, edges, sol)[0]

    return {
        "n": n,
        "m": len(edges),
        "maximal_edge_bound": 2 * n - 3,
        "degrees": deg,
        "is_2_degenerate": is_2d,
        "peel_order": peel,
        "addable_2deg_subquartic_nonedges": addable,
        "plain_2lf_sat": sat,
    }


def main():
    t0 = time.time()
    rng = random.Random(20261205)

    print("Running Part 1 (G* counterexample + wired gate adversaries)...", flush=True)
    p1 = run_part1_gates_and_gstar(rng)
    print(f"Part 1 done in {time.time() - t0:.2f}s", flush=True)

    t1 = time.time()
    print("Running Part 2 (I_S strengthening boundary)...", flush=True)
    p2 = run_part2_is_boundary(rng)
    print(f"Part 2 done in {time.time() - t1:.2f}s", flush=True)

    print("Running Part 3 (G8 maximal-embedding obstruction)...", flush=True)
    p3 = run_part3_g8_obstruction()

    res = {
        "total_runtime_sec": round(time.time() - t0, 3),
        "part1_gates_and_gstar": p1,
        "part2_is_boundary": p2,
        "part3_g8_obstruction": p3,
    }
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2)

    print("\n=== PART 1: G* ===")
    for k, v in p1["Gstar"].items():
        print(f"  {k}: n={v['n']}, m={v['m']}, SignNoMono={v['SignNoMono_sat']}, slots={v['slot_outcomes']}")
    print("=== PART 1: WIRED NETWORKS ===")
    for k, v in p1["invariants"].items():
        print(f"  {k}: {v['passed']}/{v['nonvac']} passed, {v['failed']} failed, witnesses={v['witnesses']}")

    print("\n=== PART 2: I_S BOUNDARY ===")
    for k, v in p2["invariants"].items():
        ce_info = f"{v['first_ce']['graph']} (n={v['first_ce']['n']}, m={v['first_ce']['m']})" if v["first_ce"] else "None"
        print(f"  {k}: {v['passed']}/{v['nonvac']} passed, {v['failed']} failed, first_ce={ce_info}")

    print("\n=== PART 3: G8 OBSTRUCTION ===")
    print(f"  G8 n={p3['n']}, m={p3['m']} (< {p3['maximal_edge_bound']}), addable={p3['addable_2deg_subquartic_nonedges']}, plain_sat={p3['plain_2lf_sat']}")
    print(f"\nSaved {OUT_PATH} in {res['total_runtime_sec']}s")


if __name__ == "__main__":
    main()
