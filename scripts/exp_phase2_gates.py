import json
import os
import random
import sys
import time
from itertools import product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sat_2lf import IncrementalTwoLF, adj_list, is_2_degenerate, normalize_edges, verify_2lf


OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase2_gates.json",
)


def graph_degrees(n: int, edges: list[tuple[int, int]]) -> list[int]:
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    return deg


def check_sigmas_on_sol(n: int, edges: list[tuple[int, int]], colors: list[int], sigmas: dict[int, int]) -> tuple[bool, str]:
    ok, msg = verify_2lf(n, edges, colors)
    if not ok:
        return False, f"verify_2lf failed: {msg}"
    al = adj_list(n, edges)
    for v, s in sigmas.items():
        inc = al[v]
        if len(inc) != 2:
            return False, f"vertex {v} expected deg 2, got {len(inc)}"
        c0 = colors[inc[0][1]]
        c1 = colors[inc[1][1]]
        if s == 0 and c0 == 0 and c1 == 0:
            return False, f"vertex {v} is Red-monochromatic violating sigma=0"
        if s == 1 and c0 == 1 and c1 == 1:
            return False, f"vertex {v} is Blue-monochromatic violating sigma=1"
    return True, "OK"


def add_gate(
    n: int,
    edges: list[tuple[int, int]],
    sigmas: dict[int, int],
    gate_type: str,
    host_u: int,
    host_v: int,
) -> tuple[int, list[tuple[int, int]], dict[int, int], tuple[int, int]]:
    a = n
    b = n + 1
    n += 2
    edges.append((host_u, a))
    edges.append((host_v, b))

    if gate_type in ("M111", "M000"):
        s = 1 if gate_type == "M111" else 0
        for _ in range(3):
            u = n
            n += 1
            edges.append((a, u))
            edges.append((b, u))
            sigmas[u] = s
    elif gate_type in ("D01", "D10"):
        su, sw = (0, 1) if gate_type == "D01" else (1, 0)
        for _ in range(3):
            u = n
            w = n + 1
            n += 2
            edges.append((a, u))
            edges.append((u, w))
            edges.append((w, b))
            sigmas[u] = su
            sigmas[w] = sw
    else:
        raise ValueError(f"Unknown gate_type: {gate_type}")

    return n, edges, sigmas, (a, b)


def build_wired_network(
    base_n: int,
    base_edges: list[tuple[int, int]],
    port_pairs: list[tuple[int, int]],
    gate_types: tuple[str, ...],
    core_sigmas: dict[int, int] | None = None,
) -> tuple[int, list[tuple[int, int]], dict[int, int]]:
    assert len(port_pairs) == len(gate_types)
    n = base_n
    edges = list(base_edges)
    sigmas = dict(core_sigmas or {})
    for (hu, hv), gt in zip(port_pairs, gate_types):
        n, edges, sigmas, _ = add_gate(n, edges, sigmas, gt, hu, hv)
    edges = normalize_edges(edges)
    return n, edges, sigmas


def validate_graph_and_sigmas(n: int, edges: list[tuple[int, int]], sigmas: dict[int, int]) -> None:
    deg = graph_degrees(n, edges)
    if max(deg) > 4:
        raise AssertionError(f"max degree {max(deg)} > 4")
    is_2d, _ = is_2_degenerate(n, edges)
    if not is_2d:
        raise AssertionError("graph is not 2-degenerate")
    deg2_verts = {v for v, d in enumerate(deg) if d == 2}
    if set(sigmas.keys()) != deg2_verts:
        raise AssertionError(f"sigma keys {sorted(sigmas.keys())} != deg2 verts {sorted(deg2_verts)}")


def solve_sign_no_mono(
    n: int,
    edges: list[tuple[int, int]],
    sigmas: dict[int, int],
    solver_name: str = "cadical195",
) -> tuple[bool, list[int] | None]:
    S = IncrementalTwoLF(n, edges, solver_name=solver_name)
    for v, s in sigmas.items():
        r_v, b_v = S.deg2_mono_vars(v)
        if s == 0:
            S.solver.add_clause([-r_v])
        elif s == 1:
            S.solver.add_clause([-b_v])
        else:
            raise ValueError(f"Invalid sigma {s}")
    sat, sol = S.solve()
    if sat:
        ok, msg = check_sigmas_on_sol(n, edges, sol, sigmas)
        if not ok:
            raise AssertionError(f"Invalid SAT solution from {solver_name}: {msg}")
    return sat, sol


def independent_audit_unsat(
    label: str,
    n: int,
    edges: list[tuple[int, int]],
    sigmas: dict[int, int],
) -> dict:
    deg = graph_degrees(n, edges)
    is_2d, order = is_2_degenerate(n, edges)
    max_d = max(deg) if deg else 0

    g_sign_sat, _ = solve_sign_no_mono(n, edges, sigmas, solver_name="glucose42")

    S_plain_cad = IncrementalTwoLF(n, edges, solver_name="cadical195")
    c_plain_sat, _ = S_plain_cad.solve()
    S_plain_glu = IncrementalTwoLF(n, edges, solver_name="glucose42")
    g_plain_sat, g_plain_sol = S_plain_glu.solve()
    if g_plain_sat:
        ok, msg = verify_2lf(n, edges, g_plain_sol)
        if not ok:
            raise AssertionError(f"glucose42 plain 2-LF invalid: {msg}")

    S_noblue = None
    if all(s == 1 for s in sigmas.values()):
        noblue_sat_glu = g_sign_sat
    else:
        noblue_sat_glu = None

    return {
        "label": label,
        "n": n,
        "m": len(edges),
        "max_deg": max_d,
        "is_2_degenerate": is_2d,
        "deg2_count": len(sigmas),
        "sigmas": {str(k): v for k, v in sorted(sigmas.items())},
        "edges": edges,
        "glucose42_SignNoMono_sat": g_sign_sat,
        "cadical195_plain_sat": c_plain_sat,
        "glucose42_plain_sat": g_plain_sat,
        "glucose42_NoBlueMono_sat": noblue_sat_glu,
    }


def run_part1_gate_sanity() -> dict:
    truth_tables = {}
    for gtype in ["M111", "M000", "D01", "D10"]:
        n = 2
        edges = []
        sigmas = {}
        n, edges, sigmas, (a, b) = add_gate(n, edges, sigmas, gtype, 0, 1)
        edges = normalize_edges(edges)
        validate_graph_and_sigmas(n, edges, sigmas)

        S = IncrementalTwoLF(n, edges, solver_name="cadical195")
        for v, s in sigmas.items():
            r_v, b_v = S.deg2_mono_vars(v)
            S.solver.add_clause([-r_v] if s == 0 else [-b_v])

        ea_var = S.edge_map[(min(0, a), max(0, a))] + 1
        eb_var = S.edge_map[(min(1, b), max(1, b))] + 1

        table = {}
        for ca, cb in [(0, 0), (0, 1), (1, 0), (1, 1)]:
            la = ea_var if ca == 0 else -ea_var
            lb = eb_var if cb == 0 else -eb_var
            sat, sol = S.solve(assumptions=[la, lb])
            if sat:
                assert sol[ea_var - 1] == ca and sol[eb_var - 1] == cb
                ok, msg = check_sigmas_on_sol(n, edges, sol, sigmas)
                if not ok:
                    raise AssertionError(f"Gate {gtype} ({ca},{cb}) invalid: {msg}")
            table[f"{ca}{cb}"] = sat

        # Also cross-check forbidden cell(s) with glucose42
        Sg = IncrementalTwoLF(n, edges, solver_name="glucose42")
        for v, s in sigmas.items():
            r_v, b_v = Sg.deg2_mono_vars(v)
            Sg.solver.add_clause([-r_v] if s == 0 else [-b_v])
        ea_g = Sg.edge_map[(min(0, a), max(0, a))] + 1
        eb_g = Sg.edge_map[(min(1, b), max(1, b))] + 1
        for k, val in table.items():
            ca, cb = int(k[0]), int(k[1])
            la = ea_g if ca == 0 else -ea_g
            lb = eb_g if cb == 0 else -eb_g
            sat_g, _ = Sg.solve(assumptions=[la, lb])
            assert sat_g == val, f"Solver mismatch on {gtype} {k}: {val} vs {sat_g}"

        truth_tables[gtype] = table

    assert truth_tables["M111"] == {"00": False, "01": True, "10": True, "11": True}
    assert truth_tables["M000"] == {"00": True, "01": True, "10": True, "11": False}
    for d in ("D01", "D10"):
        false_cells = [k for k, v in truth_tables[d].items() if not v]
        assert len(false_cells) == 1 and false_cells[0] in ("01", "10"), f"{d}: {truth_tables[d]}"
    assert truth_tables["D01"] != truth_tables["D10"]
    return truth_tables


def enumerate_pairings_greedy(slots: list[int], rng: random.Random, count: int) -> list[list[tuple[int, int]]]:
    assert len(slots) % 2 == 0
    out = []
    seen = set()
    for _ in range(count * 8):
        if len(out) >= count:
            break
        perm = list(slots)
        rng.shuffle(perm)
        pairs = [(min(perm[2 * i], perm[2 * i + 1]), max(perm[2 * i], perm[2 * i + 1])) for i in range(len(perm) // 2)]
        key = tuple(sorted(pairs))
        if key not in seen:
            seen.add(key)
            out.append(pairs)
    return out


def random_maximal_2deg_core(n_core: int, rng: random.Random) -> list[tuple[int, int]]:
    edges = [(0, 1)]
    deg = [0] * n_core
    deg[0] = 1
    deg[1] = 1
    for v in range(2, n_core):
        cands = [u for u in range(v) if deg[u] < 4]
        u1, u2 = rng.sample(cands, 2)
        edges.append((u1, v))
        edges.append((u2, v))
        deg[u1] += 1
        deg[u2] += 1
        deg[v] += 2
    return normalize_edges(edges)


def run_family_tests() -> dict:
    GATES = ["M111", "M000", "D01", "D10"]
    rng = random.Random(20261205)

    family_stats = {}
    unsat_witnesses = []
    plain_unsat_witnesses = []

    def test_case(fam_name: str, label: str, n: int, edges: list[tuple[int, int]], sigmas: dict[int, int], check_plain: bool = False):
        validate_graph_and_sigmas(n, edges, sigmas)
        rec = family_stats.setdefault(
            fam_name,
            {
                "tested": 0,
                "sign_sat": 0,
                "sign_unsat": 0,
                "noblue_tested": 0,
                "noblue_sat": 0,
                "noblue_unsat": 0,
                "plain_checked": 0,
                "plain_unsat": 0,
            },
        )
        rec["tested"] += 1
        is_noblue = all(s == 1 for s in sigmas.values())
        if is_noblue:
            rec["noblue_tested"] += 1

        sat, _ = solve_sign_no_mono(n, edges, sigmas, solver_name="cadical195")
        if sat:
            rec["sign_sat"] += 1
            if is_noblue:
                rec["noblue_sat"] += 1
            if check_plain:
                rec["plain_checked"] += 1
        else:
            rec["sign_unsat"] += 1
            if is_noblue:
                rec["noblue_unsat"] += 1
            audit = independent_audit_unsat(f"{fam_name}:{label}", n, edges, sigmas)
            if not audit["glucose42_plain_sat"]:
                rec["plain_unsat"] += 1
                plain_unsat_witnesses.append(audit)
            if check_plain:
                rec["plain_checked"] += 1
            if len(unsat_witnesses) < 50:
                unsat_witnesses.append(audit)

    # Family A: K3 core (6 free slots -> 3 gates)
    k3_n, k3_e = 3, [(0, 1), (1, 2), (0, 2)]
    k3_matchings = [
        ("self", [(0, 0), (1, 1), (2, 2)]),
        ("cross", [(0, 1), (1, 2), (0, 2)]),
        ("hybrid", [(0, 0), (1, 2), (1, 2)]),
    ]
    for mname, pairs in k3_matchings:
        for gt in product(GATES, repeat=3):
            n, e, sig = build_wired_network(k3_n, k3_e, pairs, gt)
            test_case(f"A_K3_{mname}", "_".join(gt), n, e, sig, check_plain=True)

    # Family B: K4-e core (6 free slots -> 3 gates)
    # 0,2 deg 3; 1,3 deg 2
    k4e_n, k4e_e = 4, [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3)]
    k4e_matchings = [
        ("sym", [(0, 2), (1, 1), (3, 3)]),
        ("cross1", [(0, 1), (2, 3), (1, 3)]),
        ("cross2", [(0, 1), (1, 2), (3, 3)]),
    ]
    for mname, pairs in k4e_matchings:
        for gt in product(GATES, repeat=3):
            n, e, sig = build_wired_network(k4e_n, k4e_e, pairs, gt)
            test_case(f"B_K4e_{mname}", "_".join(gt), n, e, sig, check_plain=True)

    # Family C: C4 core (8 free slots -> 4 gates)
    c4_n, c4_e = 4, [(0, 1), (1, 2), (2, 3), (0, 3)]
    c4_matchings = [
        ("self", [(0, 0), (1, 1), (2, 2), (3, 3)]),
        ("cycle", [(0, 1), (1, 2), (2, 3), (0, 3)]),
        ("diag", [(0, 2), (0, 2), (1, 3), (1, 3)]),
    ]
    for mname, pairs in c4_matchings:
        for gt in product(GATES, repeat=4):
            n, e, sig = build_wired_network(c4_n, c4_e, pairs, gt)
            test_case(f"C_C4_{mname}", "_".join(gt), n, e, sig)

    # Family D1: Single vertex deg-4 (2 gates)
    for gt in product(GATES, repeat=2):
        n, e, sig = build_wired_network(1, [], [(0, 0), (0, 0)], gt)
        test_case("D1_V1", "_".join(gt), n, e, sig, check_plain=True)

    # Family D2: K2 edge (6 free slots -> 3 gates)
    for mname, pairs in [("loop_cross", [(0, 0), (1, 1), (0, 1)]), ("all_cross", [(0, 1), (0, 1), (0, 1)])]:
        for gt in product(GATES, repeat=3):
            n, e, sig = build_wired_network(2, [(0, 1)], pairs, gt)
            test_case(f"D2_K2_{mname}", "_".join(gt), n, e, sig, check_plain=True)

    # Family D3: P3 (0-1-2, 8 free slots -> 4 gates)
    for mname, pairs in [("self_end", [(0, 0), (0, 1), (1, 2), (2, 2)]), ("no_self", [(0, 1), (0, 2), (0, 2), (1, 2)])]:
        for gt in product(GATES, repeat=4):
            n, e, sig = build_wired_network(3, [(0, 1), (1, 2)], pairs, gt)
            test_case(f"D3_P3_{mname}", "_".join(gt), n, e, sig)

    # Family D4: K1,3 star (10 free slots -> 5 gates) & 3-sun-like K3+3twigs (12 free slots -> 6 gates)
    k13_n, k13_e = 4, [(0, 1), (0, 2), (0, 3)]
    k13_slots = [0, 1, 1, 1, 2, 2, 2, 3, 3, 3]
    k13_pairings = enumerate_pairings_greedy(k13_slots, rng, 6)
    k13_pairings.append([(0, 1), (1, 2), (1, 3), (2, 2), (3, 3)])
    for pidx, pairs in enumerate(k13_pairings):
        # Always include pure M111, pure M000, pure D01, and random mixtures
        choices = [("M111",) * 5, ("M000",) * 5, ("D01",) * 5]
        for _ in range(16):
            choices.append(tuple(rng.choice(GATES) for _ in range(5)))
        for cidx, gt in enumerate(choices):
            n, e, sig = build_wired_network(k13_n, k13_e, pairs, gt)
            test_case("D4_K13_star", f"p{pidx}_c{cidx}", n, e, sig)

    # K3 + 3 twigs (12 free slots -> 6 gates)
    sun_n, sun_e = 6, [(0, 1), (1, 2), (0, 2), (0, 3), (1, 4), (2, 5)]
    sun_slots = [0, 1, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5]
    sun_pairings = enumerate_pairings_greedy(sun_slots, rng, 5)
    for pidx, pairs in enumerate(sun_pairings):
        choices = [("M111",) * 6, ("M000",) * 6, ("D01",) * 6, ("M111", "M000", "D01", "D10", "M111", "M000")]
        for _ in range(12):
            choices.append(tuple(rng.choice(GATES) for _ in range(6)))
        for cidx, gt in enumerate(choices):
            n, e, sig = build_wired_network(sun_n, sun_e, pairs, gt)
            test_case("D4_K3_twigs", f"p{pidx}_c{cidx}", n, e, sig)

    # Family D5: Random 2-degenerate cores of size 4..8, all remaining slots wired
    for nc in [4, 5, 6, 7, 8]:
        for t in range(30):
            ce = random_maximal_2deg_core(nc, rng)
            deg = graph_degrees(nc, ce)
            slots = []
            for v, d in enumerate(deg):
                slots.extend([v] * (4 - d))
            # sum(4-d) = 4n - 2(2n-3) = 6 ALWAYS!
            assert len(slots) % 2 == 0
            perm = list(slots)
            rng.shuffle(perm)
            pairs = [(perm[2 * i], perm[2 * i + 1]) for i in range(len(perm) // 2)]
            gt = ("M111",) * len(pairs) if t < 5 else tuple(rng.choice(GATES) for _ in range(len(pairs)))
            n, e, sig = build_wired_network(nc, ce, pairs, gt)
            test_case(f"D5_rand_core_n{nc}", f"t{t}", n, e, sig)

    # Family F: Pure M111 (NoBlueMono) larger networks on 2-deg cores / trees with 4..10 M111 gates
    f_cores = [
        ("C4", 4, [(0, 1), (1, 2), (2, 3), (0, 3)]),
        ("P4", 4, [(0, 1), (1, 2), (2, 3)]),
        ("K23", 5, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]),
        ("TwinC4", 6, [(0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)]),
        ("Bipartite6", 6, [(0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5)]),
        ("Tree6", 6, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5)]),
        ("Tree8", 8, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (3, 7)]),
    ]
    for cname, cn, ce in f_cores:
        deg = graph_degrees(cn, ce)
        slots = []
        for v, d in enumerate(deg):
            slots.extend([v] * (4 - d))
        pairings = enumerate_pairings_greedy(slots, rng, 15)
        for pidx, pairs in enumerate(pairings):
            gt = ("M111",) * len(pairs)
            n, e, sig = build_wired_network(cn, ce, pairs, gt)
            test_case(f"F_NoBlueMono_{cname}", f"p{pidx}", n, e, sig)

    # Family G: Partial gate wiring leaving 1..4 deg-2 vertices in the core, test ALL 2^k core sigmas
    for t in range(40):
        cn = rng.choice([4, 5, 6])
        ce = random_maximal_2deg_core(cn, rng)
        deg = graph_degrees(cn, ce)
        slots = []
        for v, d in enumerate(deg):
            slots.extend([v] * (4 - d))
        rng.shuffle(slots)
        k_gates = rng.choice([1, 2])
        chosen = slots[: 2 * k_gates]
        pairs = [(chosen[2 * i], chosen[2 * i + 1]) for i in range(k_gates)]
        gt = tuple(rng.choice(GATES) for _ in range(k_gates))
        n, e, base_sig = build_wired_network(cn, ce, pairs, gt)
        full_deg = graph_degrees(n, e)
        core_deg2 = [v for v in range(cn) if full_deg[v] == 2]
        assert len(core_deg2) <= 4
        if not core_deg2:
            test_case("G_partial", f"t{t}", n, e, base_sig)
        else:
            validate_graph_and_sigmas(n, e, {**base_sig, **{v: 0 for v in core_deg2}})
            S = IncrementalTwoLF(n, e, solver_name="cadical195")
            for v, s in base_sig.items():
                r_v, b_v = S.deg2_mono_vars(v)
                S.solver.add_clause([-r_v] if s == 0 else [-b_v])
            core_vars = {v: S.deg2_mono_vars(v) for v in core_deg2}
            rec = family_stats.setdefault(
                "G_partial",
                {
                    "tested": 0,
                    "sign_sat": 0,
                    "sign_unsat": 0,
                    "noblue_tested": 0,
                    "noblue_sat": 0,
                    "noblue_unsat": 0,
                    "plain_checked": 0,
                    "plain_unsat": 0,
                },
            )
            for bits in product([0, 1], repeat=len(core_deg2)):
                rec["tested"] += 1
                sig_full = dict(base_sig)
                assumps = []
                for v, b in zip(core_deg2, bits):
                    sig_full[v] = b
                    r_v, b_v = core_vars[v]
                    assumps.append(-r_v if b == 0 else -b_v)
                is_noblue = all(s == 1 for s in sig_full.values())
                if is_noblue:
                    rec["noblue_tested"] += 1
                sat, sol = S.solve(assumptions=assumps)
                if sat:
                    ok, msg = check_sigmas_on_sol(n, e, sol, sig_full)
                    if not ok:
                        raise AssertionError(f"G_partial invalid sol: {msg}")
                    rec["sign_sat"] += 1
                    if is_noblue:
                        rec["noblue_sat"] += 1
                else:
                    rec["sign_unsat"] += 1
                    if is_noblue:
                        rec["noblue_unsat"] += 1
                    audit = independent_audit_unsat(f"G_partial:t{t}_bits{bits}", n, e, sig_full)
                    if not audit["glucose42_plain_sat"]:
                        rec["plain_unsat"] += 1
                        plain_unsat_witnesses.append(audit)
                    if len(unsat_witnesses) < 50:
                        unsat_witnesses.append(audit)

    # Family H: Positive control to confirm detector catches forced contradictions
    # Wire 1 M111 gate across (0,1) AND 1 M000 gate forcing an impossible degree-3 edge conflict?
    # Better positive control: build M111 on pendant (0,1) + add a K4? No, keep 2-deg:
    # Two hubs 0,1 joined by 1 M111 AND 2 extra paths forcing (0,a),(1,b) both Red?
    # Simply run control on M111 with forced (R, R) assumptions to ensure UNSAT detector triggers cleanly.
    ctrl_n, ctrl_e, ctrl_sig = build_wired_network(2, [], [(0, 1)], ("M111",))
    S_ctrl = IncrementalTwoLF(ctrl_n, ctrl_e, solver_name="glucose42")
    for v, s in ctrl_sig.items():
        r_v, b_v = S_ctrl.deg2_mono_vars(v)
        S_ctrl.solver.add_clause([-r_v] if s == 0 else [-b_v])
    e0 = S_ctrl.edge_map[(min(0, 2), max(0, 2))] + 1
    e1 = S_ctrl.edge_map[(min(1, 3), max(1, 3))] + 1
    ctrl_sat, _ = S_ctrl.solve(assumptions=[e0, e1])
    assert ctrl_sat is False, "Positive control failed to detect UNSAT"

    totals = {
        "tested": sum(v["tested"] for v in family_stats.values()),
        "sign_sat": sum(v["sign_sat"] for v in family_stats.values()),
        "sign_unsat": sum(v["sign_unsat"] for v in family_stats.values()),
        "noblue_tested": sum(v["noblue_tested"] for v in family_stats.values()),
        "noblue_sat": sum(v["noblue_sat"] for v in family_stats.values()),
        "noblue_unsat": sum(v["noblue_unsat"] for v in family_stats.values()),
        "plain_unsat": sum(v["plain_unsat"] for v in family_stats.values()),
    }

    return {
        "positive_control_M111_forced_RR_sat": ctrl_sat,
        "totals": totals,
        "families": family_stats,
        "unsat_witnesses": unsat_witnesses,
        "plain_unsat_witnesses": plain_unsat_witnesses,
    }


def main():
    t0 = time.perf_counter()
    part1 = run_part1_gate_sanity()
    t1 = time.perf_counter()
    part2 = run_family_tests()
    t2 = time.perf_counter()

    report = {
        "runtime_sec": round(t2 - t0, 3),
        "part1_sec": round(t1 - t0, 3),
        "part2_sec": round(t2 - t1, 3),
        "part1_gate_truth_tables": part1,
        "part2_gate_networks": part2,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    print(
        json.dumps(
            {
                "runtime_sec": report["runtime_sec"],
                "part1_gate_truth_tables": part1,
                "totals": part2["totals"],
                "num_unsat_witnesses": len(part2["unsat_witnesses"]),
                "num_plain_unsat_witnesses": len(part2["plain_unsat_witnesses"]),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
