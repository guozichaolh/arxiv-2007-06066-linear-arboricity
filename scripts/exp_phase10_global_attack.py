import itertools
import json
import os
import random
import sys
import time
from collections import defaultdict, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, "E:/oma/pylibs")

from exp_phase2_gates import graph_degrees
from exp_phase4_kempe_and_parity import (
    M6_EDGES,
    P7_EDGES,
    add_block,
    count_cycles,
    gen_tight_2deg,
    has_bichrom_flip_from_v,
)
from exp_phase5_proof_mechanisms import get_path_edges, make_dense_2deg
from exp_phase6_l_cascade import (
    gen_twinc4_heavy_2deg,
    get_13_benchmarks,
    random_2deg_order,
)
from exp_phase7_full_attack import gen_glued, gen_k23e
from exp_phase8_pin_forest import build_twinc4_clash
from exp_phase9_cycle_proof import (
    build_phase8c_suites,
    build_pin_forest_smart,
    deg2_nonadj_first_order,
    upward_eplus_backtrack_sat,
)
from sat_2lf import IncrementalTwoLF, is_2_degenerate, normalize_edges, verify_2lf

OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase10_global_attack.json",
)

SEED = 202610066


# Exact 3 maximal 2-degenerate Delta<=4 min-CE-valid witnesses with 0 NoBadComp orderings
FOUND_ZERO_NOBAD_MINCE = [
    (
        "found0_n11_m19",
        11,
        normalize_edges([
            (0, 1), (2, 0), (2, 1), (3, 1), (3, 2), (4, 3), (4, 1),
            (5, 3), (5, 2), (6, 0), (6, 5), (7, 5), (7, 4), (8, 7),
            (8, 6), (9, 4), (9, 0), (10, 7), (10, 6),
        ]),
    ),
    (
        "found1_n12_m21",
        12,
        normalize_edges([
            (0, 1), (2, 1), (2, 0), (3, 0), (3, 1), (4, 2), (4, 3),
            (5, 4), (5, 3), (6, 5), (6, 0), (7, 1), (7, 4), (8, 5),
            (8, 6), (9, 2), (9, 6), (8, 10), (7, 10), (8, 11), (7, 11),
        ]),
    ),
    (
        "found2_n9_m15",
        9,
        normalize_edges([
            (0, 1), (2, 1), (2, 0), (3, 2), (3, 1), (4, 0), (4, 2),
            (5, 3), (5, 1), (6, 3), (6, 0), (4, 7), (5, 7), (4, 8), (5, 8),
        ]),
    ),
]


def adj_sets(n: int, edges: list[tuple[int, int]]):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def delete_vertices(n: int, edges: list[tuple[int, int]], del_vs: set[int]):
    kept = [v for v in range(n) if v not in del_vs]
    remap = {v: i for i, v in enumerate(kept)}
    nes = [(remap[u], remap[v]) for (u, v) in edges if u in remap and v in remap]
    return len(kept), normalize_edges(nes), remap


def build_parity_special_graphs():
    """Reconstruct named parity/Kempe graphs from Phase 4 and deleted-Twin-C4 G12 graphs."""
    out = []

    g15a = [(0, 1), (1, 2), (0, 2)]
    add_block(g15a, 3, M6_EDGES, 0, 0)
    add_block(g15a, 9, M6_EDGES, 1, 0)
    out.append(("G_15a", 15, normalize_edges(g15a)))

    g30 = list(g15a) + [(u + 15, v + 15) for u, v in g15a]
    out.append(("2xG_15a", 30, normalize_edges(g30)))

    c3_001 = [(0, 1), (1, 2), (0, 2)]
    add_block(c3_001, 3, M6_EDGES, 0, 0)
    add_block(c3_001, 9, M6_EDGES, 0, 0)
    add_block(c3_001, 15, M6_EDGES, 1, 0)
    out.append(("C3_001", 21, normalize_edges(c3_001)))

    g23 = [(0, 1), (1, 2), (0, 2)]
    add_block(g23, 3, P7_EDGES, 0, 0)
    add_block(g23, 10, M6_EDGES, 0, 0)
    add_block(g23, 16, P7_EDGES, 1, 0)
    out.append(("G_23", 23, normalize_edges(g23)))

    g82_red = [
        (0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (3, 6), (5, 7),
        (7, 9), (8, 10), (10, 11), (9, 11), (6, 12), (8, 13),
    ]
    g82_blue = [
        (0, 2), (0, 3), (1, 4), (2, 5), (1, 6), (3, 7), (6, 8),
        (7, 8), (5, 9), (9, 10), (4, 12), (10, 13),
    ]
    out.append(("g82", 14, normalize_edges(g82_red + g82_blue)))

    for nm, n, es in FOUND_ZERO_NOBAD_MINCE:
        out.append((nm, n, es))
        # Also include G \ {v1, v2} from every Twin-C4 in found0/1/2
        adj = adj_sets(n, es)
        degs = [len(adj[v]) for v in range(n)]
        seen_pairs = set()
        for p in range(n):
            d2 = [v for v in adj[p] if degs[v] == 2]
            if len(d2) == 2:
                v1, v2 = sorted(d2)
                if (v1, v2) not in seen_pairs:
                    seen_pairs.add((v1, v2))
                    rn, res, _ = delete_vertices(n, es, {v1, v2})
                    out.append((f"{nm}_G12_{v1}_{v2}", rn, res))

    # G_15a attached to a non-adjacent Twin-C4 (remove twins -> G12 stress)
    # Build two Twin-C4 hubs inside odd-block glues and remove one Twin-C4's twins
    cnm, cn, ces, _ = build_twinc4_clash()
    out.append((cnm, cn, ces))
    cadj = adj_sets(cn, ces)
    cdegs = [len(cadj[v]) for v in range(cn)]
    for p in range(cn):
        d2 = [v for v in cadj[p] if cdegs[v] == 2]
        if len(d2) == 2:
            rn, res, _ = delete_vertices(cn, ces, set(d2))
            out.append((f"{cnm}_G12_{p}", rn, res))
            break

    for nm, n, es in out:
        assert is_2_degenerate(n, es)[0] and max(graph_degrees(n, es)) <= 4, nm
    return out


def gen_part10a_adversarial(rng: random.Random, count: int = 150):
    """Generate 150 adversarial 2-degenerate Delta<=4 graphs with non-adjacent deg-2 pairs."""
    out = []
    block_templates = [
        ("m6", 6, M6_EDGES),
        ("p7", 7, P7_EDGES),
        ("k23e", 5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]),
    ]
    attempts = 0
    while len(out) < count and attempts < 2000:
        attempts += 1
        kind = len(out) % 4
        if kind == 0:
            # Glue 2-3 odd parity/k23e blocks with Twin-C4s and possibly delete one Twin-C4's twins
            nb = rng.choice([2, 3])
            n = 0
            edges = []
            offs = []
            for _ in range(nb):
                _bnm, bn, bes = rng.choice(block_templates)
                edges.extend((u + n, v + n) for u, v in bes)
                offs.append((n, bn))
                n += bn
            degs = [0] * n
            for u, v in edges:
                degs[u] += 1
                degs[v] += 1
            aset = set(edges)
            for i in range(1, nb):
                cands_a = [v for v in range(offs[i - 1][0], offs[i - 1][0] + offs[i - 1][1]) if degs[v] <= 2]
                cands_b = [v for v in range(offs[i][0], offs[i][0] + offs[i][1]) if degs[v] <= 2]
                if cands_a and cands_b:
                    pa = rng.choice(cands_a)
                    pb = rng.choice(cands_b)
                    # attach a Twin-C4 across (pa, pb)
                    v1, v2 = n, n + 1
                    n += 2
                    edges.extend([(pa, v1), (pb, v1), (pa, v2), (pb, v2)])
                    degs.extend([2, 2])
                    degs[pa] += 2
                    degs[pb] += 2
            # connect any leftover low-deg pairs with extra edges/deg-2 vertices
            lows = [v for v in range(n) if degs[v] <= 3]
            rng.shuffle(lows)
            while len(lows) >= 2 and len(edges) < 2 * n - 3 and rng.random() < 0.6:
                a, b = lows.pop(), lows.pop()
                if a == b or (a, b) in aset or (b, a) in aset:
                    continue
                if degs[a] < 4 and degs[b] < 4:
                    v = n
                    n += 1
                    edges.extend([(v, a), (v, b)])
                    degs[a] += 1
                    degs[b] += 1
                    degs.append(2)
            es = normalize_edges(edges)
        elif kind == 1:
            n, es = gen_k23e(rng.randint(10, 22), rng, p_single=0.15)
        elif kind == 2:
            n, es = gen_twinc4_heavy_2deg(rng.randint(10, 22), rng)
        else:
            n, es = make_dense_2deg(rng.randint(9, 18), rng)

        if not is_2_degenerate(n, es)[0] or max(graph_degrees(n, es)) > 4:
            continue
        # On half of the Twin-C4 graphs, extract G \ {v1, v2} to directly sample G12
        adj = adj_sets(n, es)
        degs = [len(adj[v]) for v in range(n)]
        if kind in (0, 2) and rng.random() < 0.5:
            twins = []
            for p in range(n):
                d2 = [v for v in adj[p] if degs[v] == 2]
                if len(d2) == 2:
                    v1, v2 = d2
                    w1 = next((x for x in adj[v1] if x != p), -1)
                    w2 = next((x for x in adj[v2] if x != p), -1)
                    if w1 != -1 and w1 == w2 and w1 not in adj[p]:
                        twins.append((p, w1, v1, v2))
            if twins:
                _p, _w, v1, v2 = rng.choice(twins)
                n, es, _ = delete_vertices(n, es, {v1, v2})
                adj = adj_sets(n, es)
                degs = [len(adj[v]) for v in range(n)]

        v2s = [v for v, d in enumerate(degs) if d == 2]
        nonadj_pairs = [
            (u, w)
            for idx_u, u in enumerate(v2s)
            for w in v2s[idx_u + 1 :]
            if w not in adj[u]
        ]
        if not nonadj_pairs:
            continue
        out.append((f"adv10a_{len(out)}", n, es))
    return out


def verify_cross_unsat(n: int, edges: list[tuple[int, int]], setup_fn):
    """Cross-check UNSAT claims with Glucose42."""
    with IncrementalTwoLF(n, edges, solver_name="glucose42") as sg:
        act = sg._new_var()
        setup_fn(sg, act)
        sat_g, _ = sg.solve(assumptions=[act])
        return sat_g


def run_part10a(rng: random.Random) -> dict:
    benches = [(nm, n, es) for nm, n, es in get_13_benchmarks()]
    specials = build_parity_special_graphs()
    advs = gen_part10a_adversarial(rng, count=150)
    all_graphs = [("bench", b) for b in benches] + [("special", s) for s in specials] + [("adv10a", a) for a in advs]

    i1_queries = 0
    i1_sat = 0
    i1_unsat = 0
    itc4_queries = 0
    itc4_sat = 0
    itc4_unsat = 0
    unsat_witnesses = []

    kempe_candidates = []  # (nm, n, edges, col, p, w)

    for grp, (nm, n, es) in all_graphs:
        adj = adj_sets(n, es)
        degs = [len(adj[v]) for v in range(n)]
        v2s = [v for v, d in enumerate(degs) if d == 2]
        nonadj_pairs = [
            (u, w)
            for idx_u, u in enumerate(v2s)
            for w in v2s[idx_u + 1 :]
            if w not in adj[u]
        ]

        with IncrementalTwoLF(n, es, solver_name="cadical195") as S:
            # 1) Plain 2-LF check + I1Prop on up to 6 deg-2 vertices
            sat0, _ = S.solve()
            if not sat0:
                sat_g = verify_cross_unsat(n, es, lambda _s, _a: None)
                unsat_witnesses.append({"type": "PLAIN_2LF", "group": grp, "name": nm, "n": n, "m": len(es), "glucose_sat": sat_g})
                continue

            for v in v2s[:6]:
                i1_queries += 1
                act = S._new_var()
                S.add_bichrom_deg2_clause(v, act_var=act)
                ok, _ = S.solve(assumptions=[act])
                if ok:
                    i1_sat += 1
                else:
                    i1_unsat += 1
                    sat_g = verify_cross_unsat(n, es, lambda sg, a, vv=v: sg.add_bichrom_deg2_clause(vv, act_var=a))
                    unsat_witnesses.append({"type": "I1Prop", "group": grp, "name": nm, "n": n, "m": len(es), "v": v, "glucose_sat": sat_g})

            # Prioritize G12 pairs where (p, w) have same common neighbor count <= 1 or random pairs
            for p, w in nonadj_pairs[:6]:
                itc4_queries += 1
                act = S._new_var()
                S.add_pair_forbid(p, w, mode="same", act_var=act)
                ok, _ = S.solve(assumptions=[act])
                if ok:
                    itc4_sat += 1
                else:
                    itc4_unsat += 1
                    sat_g = verify_cross_unsat(
                        n, es, lambda sg, a, pp=p, ww=w: sg.add_pair_forbid(pp, ww, mode="same", act_var=a)
                    )
                    unsat_witnesses.append(
                        {"type": "ITwinC4Prop", "group": grp, "name": nm, "n": n, "m": len(es), "p": p, "w": w, "glucose_sat": sat_g}
                    )

                # Collect mono-same states for Kempe test (up to 120)
                if len(kempe_candidates) < 120:
                    rp, bp = S.deg2_mono_vars(p)
                    rw, bw = S.deg2_mono_vars(w)
                    ok_m, col_m = S.solve(assumptions=[rp, rw])
                    if not ok_m:
                        ok_m, col_m = S.solve(assumptions=[bp, bw])
                    if ok_m:
                        kempe_candidates.append((nm, n, list(S.edges), col_m, p, w))

    # Test Kempe resolution on mono-same starting colorings
    k_total = len(kempe_candidates)
    k_simple_ok = 0
    k_trail_only_ok = 0
    k_fail = 0
    k_max_len = 0
    k_fail_examples = []

    for nm, n, es, col_m, p, w in kempe_candidates:
        # Either p or w flipped to bichromatic resolves ITwinC4Prop (even keeping the other mono!)
        ok_p, ln_p, _ = has_bichrom_flip_from_v(n, es, col_m, p, allow_trail=False, max_len=20, max_checks=25000)
        ok_w = False
        ln_w = 0
        if not ok_p:
            ok_w, ln_w, _ = has_bichrom_flip_from_v(n, es, col_m, w, allow_trail=False, max_len=20, max_checks=25000)
        if ok_p or ok_w:
            k_simple_ok += 1
            k_max_len = max(k_max_len, ln_p if ok_p else ln_w)
            continue

        tp, ltp, _ = has_bichrom_flip_from_v(n, es, col_m, p, allow_trail=True, max_len=24, max_checks=30000)
        tw = False
        ltw = 0
        if not tp:
            tw, ltw, _ = has_bichrom_flip_from_v(n, es, col_m, w, allow_trail=True, max_len=24, max_checks=30000)
        if tp or tw:
            k_trail_only_ok += 1
            k_max_len = max(k_max_len, ltp if tp else ltw)
        else:
            k_fail += 1
            if len(k_fail_examples) < 5:
                k_fail_examples.append({"name": nm, "n": n, "m": len(es), "p": p, "w": w})

    return {
        "graphs_tested": len(all_graphs),
        "i1": {"queries": i1_queries, "sat": i1_sat, "unsat": i1_unsat},
        "itwinc4": {"queries": itc4_queries, "sat": itc4_sat, "unsat": itc4_unsat},
        "unsat_witnesses": unsat_witnesses,
        "itwinc4_kempe": {
            "mono_same_states": k_total,
            "simple_ok": k_simple_ok,
            "trail_only_ok": k_trail_only_ok,
            "fail": k_fail,
            "max_flip_len": k_max_len,
            "fail_examples": k_fail_examples,
        },
    }


# ---------------------------------------------------------------------------
# Part 10B: Acyclic 2-Forest Degree-Balancing (Matroid-Exchange Attack)
# ---------------------------------------------------------------------------


def initial_acyclic_partition(n: int, edges: list[tuple[int, int]], order: list[int]):
    """Build acyclic (F0, F1) directly from a 2-degenerate peel ordering."""
    rank = [0] * n
    for r, v in enumerate(order):
        rank[v] = r
    eidx = {}
    for i, (u, v) in enumerate(edges):
        eidx[(u, v)] = i
        eidx[(v, u)] = i
    adj = adj_sets(n, edges)
    col = [0] * len(edges)
    for x in order:
        back = [y for y in adj[x] if rank[y] < rank[x]]
        assert len(back) <= 2
        if len(back) >= 1:
            col[eidx[(x, back[0])]] = 0
        if len(back) == 2:
            col[eidx[(x, back[1])]] = 1
    return col


def forest_info(n: int, edges: list[tuple[int, int]], col: tuple[int, ...] | list[int], c: int):
    """Return (deg_c, comp_id, parent_edge_map_or_bfs) via BFS over forest c."""
    adj = [[] for _ in range(n)]
    deg = [0] * n
    for i, (u, v) in enumerate(edges):
        if col[i] == c:
            adj[u].append((v, i))
            adj[v].append((u, i))
            deg[u] += 1
            deg[v] += 1
    comp = [-1] * n
    cid = 0
    for s in range(n):
        if comp[s] != -1:
            continue
        q = deque([s])
        comp[s] = cid
        while q:
            u = q.popleft()
            for v, _ in adj[u]:
                if comp[v] == -1:
                    comp[v] = cid
                    q.append(v)
        cid += 1
    return deg, comp, adj


def path_in_forest(adj, u: int, v: int):
    """Edge indices on unique tree path u -> v in acyclic forest, else None."""
    parent = {u: None}
    q = deque([u])
    while q:
        x = q.popleft()
        if x == v:
            pe = []
            while parent[x] is not None:
                px, ei = parent[x]
                pe.append(ei)
                x = px
            return pe
        for y, ei in adj[x]:
            if y not in parent:
                parent[y] = (x, ei)
                q.append(y)
    return None


def excess_phi(n: int, d0: list[int], d1: list[int]) -> int:
    return sum((d0[v] - 2 if d0[v] > 2 else 0) + (d1[v] - 2 if d1[v] > 2 else 0) for v in range(n))


def acyclic_neighbors(n: int, edges: list[tuple[int, int]], col_t: tuple[int, ...], allow_plateau: bool):
    """Yield (next_col_tuple, next_phi, move_kind) preserving strict acyclicity of BOTH F0 and F1."""
    d0, comp0, adj0 = forest_info(n, edges, col_t, 0)
    d1, comp1, adj1 = forest_info(n, edges, col_t, 1)
    phi0 = excess_phi(n, d0, d1)

    degs = [d0, d1]
    comps = [comp0, comp1]
    adjs = [adj0, adj1]

    seen_next = set()
    candidates = []

    # Candidate excess vertices, prioritizing endpoints with excess degree >= 3
    m = len(edges)
    for e_id, (u, v) in enumerate(edges):
        c = col_t[e_id]
        oc = 1 - c
        touch_excess = (degs[c][u] > 2) or (degs[c][v] > 2)
        if not allow_plateau and not touch_excess:
            continue

        # 1. Single-edge transfer: c -> oc allowed iff u, v in DIFFERENT components of F_{oc}
        if comps[oc][u] != comps[oc][v]:
            nc = list(col_t)
            nc[e_id] = oc
            nct = tuple(nc)
            if nct not in seen_next:
                # delta phi
                nd0 = list(d0)
                nd1 = list(d1)
                if c == 0:
                    nd0[u] -= 1; nd0[v] -= 1; nd1[u] += 1; nd1[v] += 1
                else:
                    nd1[u] -= 1; nd1[v] -= 1; nd0[u] += 1; nd0[v] += 1
                nphi = excess_phi(n, nd0, nd1)
                if nphi < phi0 or (allow_plateau and nphi == phi0):
                    seen_next.add(nct)
                    candidates.append((nct, nphi, "1edge"))
        else:
            # 2. Matroid 2-edge swap: move e_id: c->oc, and break F_{oc}'s cycle along path(u,v) by f_id: oc->c
            # Only edges f_id on unique path u->v in F_{oc} break F_{oc}'s cycle;
            # f_id can enter F_c \ {e_id} iff its endpoints are separated in F_c after removing e_id,
            # which holds iff u-v cycle in F_c... simpler: check in F_c whether e_id separates endpoints of f_id!
            # Removing e_id from F_c splits e_id's component T into T_u and T_v;
            # f_id=(a,b) creates no cycle in (F_c\{e_id})+{f_id} iff (a in T_u and b in T_v) or vice versa,
            # OR (comps[c][a] != comps[c][b])! Even simpler: compute path(a, b) in F_c or check side of e_id!
            # Let's mark T_u vertices reachable from u in F_c \ {e_id} ONCE per (e_id) that passes u-v connectivity test:
            cyc_path = path_in_forest(adjs[oc], u, v)
            assert cyc_path is not None
            # Mark reachable from u in F_c without e_id
            tu = {u}
            q = deque([u])
            while q:
                x = q.popleft()
                for y, ei in adjs[c][x]:
                    if ei != e_id and y not in tu:
                        tu.add(y)
                        q.append(y)
            comp_u = comps[c][u]
            for f_id in cyc_path:
                a, b = edges[f_id]
                # Can f_id be added to F_c \ {e_id} cleanly?
                # Safe iff NOT both in same side of (F_c \ {e_id}):
                # Note: vertices outside comp_u have comp_c != comp_u so separated from each other iff comp_c[a]!=comp_c[b]
                # Inside comp_u: separated iff one in tu and one not in tu!
                ca, cb = comps[c][a], comps[c][b]
                if ca == cb:
                    if ca != comp_u:
                        continue  # both in some other single component of F_c!
                    if (a in tu) == (b in tu):
                        continue  # both on same side of e_id in comp_u!
                # Swapping e_id <-> f_id preserves acyclicity of BOTH forests!
                nc = list(col_t)
                nc[e_id] = oc
                nc[f_id] = c
                nct = tuple(nc)
                if nct in seen_next:
                    continue
                nd0 = list(d0)
                nd1 = list(d1)
                if c == 0:
                    nd0[u] -= 1; nd0[v] -= 1; nd1[u] += 1; nd1[v] += 1
                    nd1[a] -= 1; nd1[b] -= 1; nd0[a] += 1; nd0[b] += 1
                else:
                    nd1[u] -= 1; nd1[v] -= 1; nd0[u] += 1; nd0[v] += 1
                    nd0[a] -= 1; nd0[b] -= 1; nd1[a] += 1; nd1[b] += 1
                nphi = excess_phi(n, nd0, nd1)
                if nphi < phi0 or (allow_plateau and nphi == phi0):
                    seen_next.add(nct)
                    candidates.append((nct, nphi, "2swap"))

    candidates.sort(key=lambda it: (it[1], 0 if it[2] == "1edge" else 1))
    return candidates


def solve_acyclic_balance(n: int, edges: list[tuple[int, int]], order: list[int], max_bfs_per_drop: int = 400):
    cur = tuple(initial_acyclic_partition(n, edges, order))
    d0, _, _ = forest_info(n, edges, cur, 0)
    d1, _, _ = forest_info(n, edges, cur, 1)
    phi = excess_phi(n, d0, d1)
    if phi == 0:
        assert verify_2lf(n, edges, cur)[0]
        return "INIT_ZERO", 0, 0

    greedy_only = True
    steps = 0
    max_plat = 0
    while phi > 0:
        # Try strict decreasing move first
        cands = acyclic_neighbors(n, edges, cur, allow_plateau=False)
        strict_cands = [it for it in cands if it[1] < phi]
        if strict_cands:
            cur, phi, _ = strict_cands[0]
            steps += 1
            continue

        # Otherwise plateau BFS (allow <= phi moves until reaching < phi)
        greedy_only = False
        vis = {cur}
        q = deque([(cur, 0)])
        improved = None
        while q and len(vis) < max_bfs_per_drop:
            st, dist = q.popleft()
            for nst, nphi, _mk in acyclic_neighbors(n, edges, st, allow_plateau=True):
                if nphi < phi:
                    improved = (nst, nphi, dist + 1)
                    break
                if nst not in vis:
                    vis.add(nst)
                    q.append((nst, dist + 1))
            if improved is not None:
                break
        if improved is None:
            return "STUCK", steps, max_plat
        cur, phi, pdist = improved
        steps += pdist
        max_plat = max(max_plat, pdist)

    assert verify_2lf(n, edges, cur)[0]
    return ("GREEDY_OK" if greedy_only else "PLATEAU_OK"), steps, max_plat


def run_part10b(rng: random.Random) -> dict:
    benches = get_13_benchmarks()
    bench_by_name = {nm: (nm, n, es) for nm, n, es in benches}
    cases = []
    for nm, n, es in benches:
        cases.append(("bench_13", nm, n, es, random_2deg_order(n, es, rng)))
    for nm, n, es in FOUND_ZERO_NOBAD_MINCE:
        cases.append(("zero_nobad_mince", nm, n, es, random_2deg_order(n, es, rng)))
    for i in range(40):
        n, es = gen_k23e(rng.randint(10, 22), rng, 0.0)
        cases.append(("k23e_max_40", f"k23e_{i}", n, es, random_2deg_order(n, es, rng)))
    for i in range(40):
        n, es = gen_k23e(rng.randint(10, 22), rng, 0.25)
        cases.append(("nonmax_40", f"nonmax_{i}", n, es, random_2deg_order(n, es, rng)))
    for i in range(40):
        n, es = gen_glued(rng, bench_by_name)
        cases.append(("glued_40", f"glued_{i}", n, es, random_2deg_order(n, es, rng)))
    for i in range(14):
        n, es = gen_twinc4_heavy_2deg(rng.randint(10, 22), rng)
        cases.append(("twinc4_14", f"tc4_{i}", n, es, random_2deg_order(n, es, rng)))

    stats = defaultdict(lambda: {"total": 0, "init_zero": 0, "greedy_ok": 0, "plateau_ok": 0, "stuck": 0, "max_plateau": 0})
    stuck_examples = []
    for grp, nm, n, es, ord_ in cases:
        status, _steps, mplat = solve_acyclic_balance(n, es, ord_, max_bfs_per_drop=400)
        s = stats[grp]
        s["total"] += 1
        s["max_plateau"] = max(s["max_plateau"], mplat)
        if status == "INIT_ZERO":
            s["init_zero"] += 1
        elif status == "GREEDY_OK":
            s["greedy_ok"] += 1
        elif status == "PLATEAU_OK":
            s["plateau_ok"] += 1
        else:
            s["stuck"] += 1
            if len(stuck_examples) < 3:
                stuck_examples.append({"group": grp, "name": nm, "n": n, "m": len(es)})

    tot = {
        "total": sum(v["total"] for v in stats.values()),
        "init_zero": sum(v["init_zero"] for v in stats.values()),
        "greedy_ok": sum(v["greedy_ok"] for v in stats.values()),
        "plateau_ok": sum(v["plateau_ok"] for v in stats.values()),
        "stuck": sum(v["stuck"] for v in stats.values()),
        "max_plateau": max((v["max_plateau"] for v in stats.values()), default=0),
    }
    return {"by_group": dict(stats), "total": tot, "stuck_examples": stuck_examples}


# ---------------------------------------------------------------------------
# Part 10C: Two-Gap Splitting + Pure Type-A Sliding on ALL 190 c0 > 0 States
# ---------------------------------------------------------------------------


def partial_color_stats(n: int, edges: list[tuple[int, int]], col: list[int] | tuple[int, ...]):
    """Return (deg_ok, c0_total, cycs_by_color) ignoring -1 uncolored edges."""
    deg = [[0, 0] for _ in range(n)]
    adj = [[[], []] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        c = col[i]
        if c == 0 or c == 1:
            deg[u][c] += 1
            deg[v][c] += 1
            if deg[u][c] > 2 or deg[v][c] > 2:
                return False, 999, None
            adj[u][c].append((v, i))
            adj[v][c].append((u, i))
    # Count disjoint cycles in sub-2-regular graphs
    c_cnt = [0, 0]
    for c in (0, 1):
        vis = [False] * n
        for s in range(n):
            if vis[s] or not adj[s][c]:
                continue
            cv = 0
            ce = set()
            st = [s]
            vis[s] = True
            while st:
                u = st.pop()
                cv += 1
                for w, ei in adj[u][c]:
                    ce.add(ei)
                    if not vis[w]:
                        vis[w] = True
                        st.append(w)
            if len(ce) >= cv:
                c_cnt[c] += 1
    return True, c_cnt[0] + c_cnt[1], c_cnt


def solve_one_cycle_typeA_multi(n: int, edges: list[tuple[int, int]], col_init: list[int], cyc_c: int, cyc_edges: set[int], max_states: int = 800):
    """Break one cycle at e0 in cyc_edges into <=2 gaps and slide via pure Type-A until c0 strictly drops."""
    dok0, c0_init, _ = partial_color_stats(n, edges, col_init)
    assert dok0 and c0_init >= 1
    target_c0 = c0_init - 1
    other_c = 1 - cyc_c

    v_inc = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        v_inc[a].append(i)
        v_inc[b].append(i)

    best_max_states = 0
    for e0 in sorted(cyc_edges):
        u, v = edges[e0]
        u_cands = [None] + [i for i in v_inc[u] if i != e0 and col_init[i] == other_c]
        v_cands = [None] + [i for i in v_inc[v] if i != e0 and col_init[i] == other_c]
        starts = []
        for bu in u_cands:
            for bv in v_cands:
                if bu is not None and bv is not None and bu == bv:
                    continue
                nc = list(col_init)
                nc[e0] = other_c
                gaps = []
                if bu is not None:
                    nc[bu] = -1
                    gaps.append(bu)
                if bv is not None:
                    nc[bv] = -1
                    gaps.append(bv)
                gaps_t = tuple(sorted(gaps))
                dok, c_now, _ = partial_color_stats(n, edges, nc)
                if dok and c_now <= target_c0:
                    if not gaps_t:
                        return True, nc, 0, "immediate", 1
                    starts.append((tuple(nc), gaps_t))
        if not starts:
            continue
        starts.sort(key=lambda x: len(x[1]))
        vis = set(starts)
        q = deque([(nc, gp, 0) for nc, gp in starts])
        while q and len(vis) < max_states:
            col, gaps, dist = q.popleft()
            deg = [[0, 0] for _ in range(n)]
            inc_c = [[[], []] for _ in range(n)]
            for i, (a, b) in enumerate(edges):
                c = col[i]
                if c != -1:
                    deg[a][c] += 1
                    deg[b][c] += 1
                    inc_c[a][c].append(i)
                    inc_c[b][c].append(i)

            # 1. Gap closure
            for idx_g, g in enumerate(gaps):
                gx, gy = edges[g]
                for c in (0, 1):
                    if deg[gx][c] <= 1 and deg[gy][c] <= 1 and get_path_edges(n, edges, col, c, gx, gy) is None:
                        nc = list(col)
                        nc[g] = c
                        rem_g = tuple(gaps[j] for j in range(len(gaps)) if j != idx_g)
                        if not rem_g:
                            dok, c_now, _ = partial_color_stats(n, edges, nc)
                            if dok and c_now <= target_c0:
                                return True, nc, dist + 1, "closure", len(vis)
                        else:
                            st = (tuple(nc), rem_g)
                            if st not in vis:
                                vis.add(st)
                                q.append((tuple(nc), rem_g, dist + 1))

            # 2. Gap collision / dual close when len(gaps) == 2
            if len(gaps) == 2:
                g1, g2 = gaps
                u1, v1 = edges[g1]
                u2, v2 = edges[g2]
                cand_flips = set()
                common = {u1, v1} & {u2, v2}
                if common:
                    cx = next(iter(common))
                    cand_flips.update(i for i in v_inc[cx] if i not in (g1, g2))
                for p in (u1, v1):
                    for i in v_inc[p]:
                        a, b = edges[i]
                        other = b if a == p else a
                        if other in (u2, v2) and i not in (g1, g2):
                            cand_flips.add(i)
                for f_edge in cand_flips:
                    fc_orig = col[f_edge]
                    for c1 in (0, 1):
                        for c2 in (0, 1):
                            nc = list(col)
                            nc[g1] = c1
                            nc[g2] = c2
                            nc[f_edge] = 1 - fc_orig
                            dok, c_now, _ = partial_color_stats(n, edges, nc)
                            if dok and c_now <= target_c0:
                                return True, nc, dist + 1, "collision", len(vis)
                if not common:
                    for c1 in (0, 1):
                        for c2 in (0, 1):
                            nc = list(col)
                            nc[g1] = c1
                            nc[g2] = c2
                            dok, c_now, _ = partial_color_stats(n, edges, nc)
                            if dok and c_now <= target_c0:
                                return True, nc, dist + 1, "dual_close", len(vis)

            # 3. Pure Type-A slide
            for idx_g, g in enumerate(gaps):
                gx, gy = edges[g]
                for x, y in ((gx, gy), (gy, gx)):
                    for c in (0, 1):
                        if deg[x][c] <= 1 and deg[y][c] == 2:
                            for e_out in inc_c[y][c]:
                                nc = list(col)
                                nc[g] = c
                                nc[e_out] = -1
                                dok, c_now, _ = partial_color_stats(n, edges, nc)
                                if dok and c_now <= target_c0:
                                    ng = tuple(sorted([gaps[j] for j in range(len(gaps)) if j != idx_g] + [e_out]))
                                    st = (tuple(nc), ng)
                                    if st not in vis:
                                        vis.add(st)
                                        q.append((tuple(nc), ng, dist + 1))

        best_max_states = max(best_max_states, len(vis))

    return False, None, -1, "STUCK", best_max_states


def run_part10c(suites_8c) -> dict:
    res = {}
    stuck_witnesses = []
    for label, cases in suites_8c:
        c0_pos = 0
        ok_cnt = 0
        stuck_cnt = 0
        max_slides = 0
        reasons = defaultdict(int)
        for nm, n, es, ord_ in cases:
            col, _mono, _st, c0 = build_pin_forest_smart(n, es, ord_, mode="first")
            if c0 == 0:
                continue
            c0_pos += 1
            cur = col[:]
            all_ok = True
            while True:
                c_now, cycs = count_cycles(n, es, cur)
                if c_now == 0:
                    assert verify_2lf(n, es, cur)[0]
                    break
                # Try breaking any cycle in cycs
                step_ok = False
                for cc, ce, _cv in cycs:
                    ok, ncur, slides, reason, _vis = solve_one_cycle_typeA_multi(
                        n, es, cur, cc, ce, max_states=800
                    )
                    if ok:
                        cur = ncur
                        max_slides = max(max_slides, slides)
                        reasons[reason] += 1
                        step_ok = True
                        break
                if not step_ok:
                    all_ok = False
                    reasons["STUCK"] += 1
                    if len(stuck_witnesses) < 5:
                        stuck_witnesses.append({"suite": label, "name": nm, "n": n, "m": len(es), "c0_rem": c_now})
                    break
            if all_ok:
                ok_cnt += 1
            else:
                stuck_cnt += 1
        res[label] = {
            "c0_pos": c0_pos,
            "typeA_all_cleared": ok_cnt,
            "typeA_stuck": stuck_cnt,
            "max_slides": max_slides,
            "reasons_hist": dict(reasons),
        }
    return {"suites": res, "stuck_witnesses": stuck_witnesses}


# ---------------------------------------------------------------------------
# Part 10D: Adversarial E^+(K) Stress & Twin-C4 Outer-Deg-3 Exact Frontier
# ---------------------------------------------------------------------------


def gen_part10d_coupled_graphs(rng: random.Random, bench_by_name, count: int = 60):
    """Build 60 tightly-coupled multi-BAD-component graphs gluing K23+e, zero_nobad, found0/1/2, twinc4_clash."""
    _cnm, cn, ces, _ = build_twinc4_clash()
    blocks = [
        ("found0", 11, FOUND_ZERO_NOBAD_MINCE[0][2]),
        ("found1", 12, FOUND_ZERO_NOBAD_MINCE[1][2]),
        ("found2", 9, FOUND_ZERO_NOBAD_MINCE[2][2]),
        ("G?rfeg", 8, bench_by_name["G?rfeg"][2]),
        ("I?Bed`gx?", 10, bench_by_name["I?Bed`gx?"][2]),
        ("I?BcrbgZ?", 10, bench_by_name["I?BcrbgZ?"][2]),
        ("twinc4_clash", cn, ces),
    ]
    out = []
    attempts = 0
    while len(out) < count and attempts < 600:
        attempts += 1
        k = rng.choice([2, 3])
        n = 0
        edges = []
        offs = []
        for _ in range(k):
            _bnm, bn, bes = rng.choice(blocks)
            edges.extend((u + n, v + n) for u, v in bes)
            offs.append((n, bn))
            n += bn
        degs = [0] * n
        for u, v in edges:
            degs[u] += 1
            degs[v] += 1
        eset = set(edges)
        for i in range(1, k):
            # Glue with 1-3 edges or a Twin-C4 bridge where low-degree vertices exist
            la = [v for v in range(offs[i - 1][0], offs[i - 1][0] + offs[i - 1][1]) if degs[v] < 4]
            lb = [v for v in range(offs[i][0], offs[i][0] + offs[i][1]) if degs[v] < 4]
            for _j in range(rng.randint(1, 2)):
                if not la or not lb:
                    break
                a = rng.choice(la)
                b = rng.choice(lb)
                if degs[a] < 4 and degs[b] < 4 and (a, b) not in eset and (b, a) not in eset:
                    eset.add((a, b))
                    edges.append((a, b))
                    degs[a] += 1
                    degs[b] += 1
        es = normalize_edges(edges)
        if is_2_degenerate(n, es)[0] and 3 <= max(graph_degrees(n, es)) <= 4:
            out.append((f"coupled_{len(out)}", n, es))
    return out


def _all_matchings(verts):
    verts = list(verts)
    if not verts:
        yield frozenset()
        return
    v = verts[0]
    rest = verts[1:]
    for m in _all_matchings(rest):
        yield m
    for i, u in enumerate(rest):
        rem = rest[:i] + rest[i + 1 :]
        for m in _all_matchings(rem):
            yield m | frozenset([(min(v, u), max(v, u))])


def _gen_frontier_states(caps):
    k = len(caps)
    deg_choices = [[(d0, d1) for d0 in range(3) for d1 in range(3) if d0 + d1 <= 4 - caps[t]] for t in range(k)]
    states = []
    for degs in itertools.product(*deg_choices):
        v0 = [t for t in range(k) if degs[t][0] == 1]
        v1 = [t for t in range(k) if degs[t][1] == 1]
        for m0 in _all_matchings(v0):
            for m1 in _all_matchings(v1):
                states.append((degs, m0, m1))
    return states


def _can_extend_frontier(state, k, gadget_n, gadget_edges):
    degs, m0, m1 = state
    tot_n = k + gadget_n
    E = list(gadget_edges)
    m = len(E)
    for mask in range(1 << m):
        ok = True
        for c, mc in ((0, m0), (1, m1)):
            d = [degs[t][c] for t in range(k)] + [0] * gadget_n
            parent = list(range(tot_n))

            def find(x):
                while parent[x] != x:
                    parent[x] = parent[parent[x]]
                    x = parent[x]
                return x

            for u, v in mc:
                parent[find(u)] = find(v)
            for idx, (u, v) in enumerate(E):
                if ((mask >> idx) & 1) != c:
                    continue
                d[u] += 1
                d[v] += 1
                if d[u] > 2 or d[v] > 2:
                    ok = False
                    break
                ru, rv = find(u), find(v)
                if ru == rv:
                    ok = False
                    break
                parent[ru] = rv
            if not ok:
                break
        if ok:
            return True
    return False


def _search_dominating_gadget(k, caps, forb_states, max_gn: int = 3):
    best_cov = 0
    best_g = None
    full_killers = []
    for gn in range(1, max_gn + 1):
        def rec(i, edges, t_used, i_deg):
            nonlocal best_cov, best_g
            if i == gn:
                killed = sum(1 for s in forb_states if not _can_extend_frontier(s, k, gn, edges))
                if killed > best_cov:
                    best_cov = killed
                    best_g = (gn, list(edges))
                if killed == len(forb_states):
                    full_killers.append((gn, list(edges)))
                return
            v = k + i
            cands = [t for t in range(k) if t_used[t] < caps[t]] + [k + j for j in range(i) if i_deg[j] < 4]
            for a, b in itertools.combinations(cands, 2):
                tu2 = list(t_used)
                id2 = list(i_deg)
                if a < k:
                    tu2[a] += 1
                else:
                    id2[a - k] += 1
                if b < k:
                    tu2[b] += 1
                else:
                    id2[b - k] += 1
                id2[i] = 2
                rec(i + 1, edges + [(v, a), (v, b)], tu2, id2)
                if len(full_killers) >= 2:
                    return

        rec(0, [], [0] * k, [0] * gn)
        if full_killers:
            break
    return best_cov, best_g, full_killers


def run_part10d(rng: random.Random, bench_by_name) -> dict:
    # 1. Upward E^+(K) stress on 60 tightly-coupled graphs (2 orderings each = 120 runs)
    coupled = gen_part10d_coupled_graphs(rng, bench_by_name, count=60)
    eplus_stats = {"runs": 0, "sat_ok": 0, "all_unsat": 0, "capped": 0}
    unsat_wits = []
    for nm, n, es in coupled:
        for mode_nm, ord_ in [("rand", random_2deg_order(n, es, rng)), ("canon", deg2_nonadj_first_order(n, es))]:
            status, nodes = upward_eplus_backtrack_sat(n, es, ord_, max_dfs_nodes=2000)
            eplus_stats["runs"] += 1
            if status.startswith("SAT"):
                eplus_stats["sat_ok"] += 1
            elif status == "ALL_UNSAT":
                eplus_stats["all_unsat"] += 1
                if len(unsat_wits) < 3:
                    unsat_wits.append({"name": f"{nm}_{mode_nm}", "n": n, "m": len(es), "nodes": nodes})
            else:
                eplus_stats["capped"] += 1

    # 2. Exact finite-frontier dominance check for Twin-C4 + outer degree-3 neighbors
    twinc4_case1 = (4, 4, [(4, 0), (4, 1), (5, 2), (5, 3), (6, 4), (6, 5), (7, 4), (7, 5)])
    twinc4_case2 = (3, 4, [(3, 0), (3, 1), (4, 0), (4, 2), (5, 3), (5, 4), (6, 3), (6, 4)])

    frontier_configs = [
        ("case1_x1_y1_deg3", 4, [2, 1, 2, 1], twinc4_case1, 2),
        ("case1_x1_x2_deg3", 4, [2, 2, 1, 1], twinc4_case1, 3),
        ("case1_x1_deg3_only", 4, [2, 1, 1, 1], twinc4_case1, 3),
        ("case2_x2_deg3", 3, [2, 2, 1], twinc4_case2, 2),
        ("case2_common_x_deg3", 3, [3, 1, 1], twinc4_case2, 3),
    ]
    frontier_res = {}
    for label, k, caps, gadget, max_gn in frontier_configs:
        states = _gen_frontier_states(caps)
        forb = [s for s in states if not _can_extend_frontier(s, k, gadget[1], gadget[2])]
        bcov, bg, fk = _search_dominating_gadget(k, caps, forb, max_gn=max_gn)
        frontier_res[label] = {
            "total_states": len(states),
            "forbidden_for_twinc4": len(forb),
            "best_cov": bcov,
            "best_gadget": bg,
            "full_dominator_found": len(fk) > 0,
            "full_dominators": fk,
        }

    # Check if Case 1 single deg-3 neighbor x1 forced-2-coloring constraints allow deleting x1 (5-vertex reduction)
    # Wait: in case1_x1_deg3_only, check which of the 146 forbidden states are eliminated when ALSO testing 2-vertex gadget on (x2,y1,y2) vs (x1,y1),(x1,y2)!
    s_1deg3 = _gen_frontier_states([2, 1, 1, 1])
    forb_1deg3 = [s for s in s_1deg3 if not _can_extend_frontier(s, *twinc4_case1)]
    g12_only = (4, 2, [(4, 0), (4, 1), (5, 2), (5, 3)])
    surv_g12 = [s for s in forb_1deg3 if _can_extend_frontier(s, *g12_only)]
    frontier_res["case1_x1_deg3_only"]["surviving_G12_count"] = len(surv_g12)
    frontier_res["case1_x1_deg3_only"]["surviving_G12_all_same_sat"] = all(
        all(s[0][t][0] == 2 for t in range(4)) or all(s[0][t][1] == 2 for t in range(4))
        for s in surv_g12
    )

    return {
        "coupled_eplus_stress": eplus_stats,
        "coupled_all_unsat_witnesses": unsat_wits,
        "twinc4_outer_deg3_frontier": frontier_res,
    }


def main():
    t0 = time.time()
    rng = random.Random(SEED)

    p10a = run_part10a(rng)
    t1 = time.time()
    p10b = run_part10b(rng)
    t2 = time.time()

    _zero_wits, suites_8c, benches, bench_by_name = build_phase8c_suites()
    p10c = run_part10c(suites_8c)
    t3 = time.time()

    p10d = run_part10d(rng, bench_by_name)
    t4 = time.time()

    out = {
        "seed": SEED,
        "runtime_sec": round(t4 - t0, 3),
        "timings_sec": {
            "part10a_itwinc4_sat_kempe": round(t1 - t0, 3),
            "part10b_acyclic_balance": round(t2 - t1, 3),
            "part10c_typeA_multi": round(t3 - t2, 3),
            "part10d_eplus_and_frontier": round(t4 - t3, 3),
        },
        "part10a": p10a,
        "part10b": p10b,
        "part10c": p10c,
        "part10d": p10d,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)

    print("Part 10A I1/ITwinC4:", json.dumps(p10a))
    print("Part 10B Acyclic Balance:", json.dumps(p10b))
    print("Part 10C Type-A Sliding:", json.dumps(p10c))
    print("Part 10D E+ & Frontier:", json.dumps(p10d))
    print(f"Total runtime: {out['runtime_sec']}s -> {OUT_PATH}")


if __name__ == "__main__":
    main()
