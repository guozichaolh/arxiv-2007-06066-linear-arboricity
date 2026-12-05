import itertools
import json
import random
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, r"E:\lunwen\arxiv-2007-06066\scripts")
from sat_2lf import IncrementalTwoLF, adj_list, is_2_degenerate, normalize_edges


def degrees(n: int, edges):
    d = [0] * n
    for u, v in edges:
        d[u] += 1
        d[v] += 1
    return d


def make_k23e():
    # Hubs 0,1 (deg 4); deg-2 twins 2,3,4
    return 5, normalize_edges([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)])


def make_g7():
    return 7, normalize_edges([
        (0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4),
        (2, 5), (2, 6), (3, 5), (3, 6),
    ])


def make_g15():
    edges = []
    for i in range(3):
        h0, h1, u, v, w = 5 * i, 5 * i + 1, 5 * i + 2, 5 * i + 3, 5 * i + 4
        edges.extend([(h0, h1), (h0, u), (h1, u), (h0, v), (h1, v), (h0, w), (h1, w)])
    edges.extend([(4, 9), (9, 14), (4, 14)])
    return 15, normalize_edges(edges)


def make_glued_g15_3():
    _, e1 = make_g15()
    es = list(e1) + [(a + 15, b + 15) for a, b in e1] + [(a + 30, b + 30) for a, b in e1]
    es.extend([(2, 17), (17, 32), (2, 32)])
    return 45, normalize_edges(es)


def make_named_hard_graphs():
    out = []
    out.append(("k23e", *make_k23e()))
    out.append(("G7", *make_g7()))
    out.append(("G15", *make_g15()))
    out.append(("gluedG15_3", *make_glued_g15_3()))

    _, e15 = make_g15()
    out.append(("2xG15_bridge", 30, normalize_edges(e15 + [(a + 15, b + 15) for a, b in e15] + [(2, 17)])))
    out.append(("2xG15_tc4", 32, normalize_edges(
        e15 + [(a + 15, b + 15) for a, b in e15] + [(30, 2), (30, 17), (31, 2), (31, 17)]
    )))

    # twin-C4 expanded K5
    twin_k5 = []
    for i in range(5):
        a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        twin_k5.extend([(a, c), (a, d), (b, c), (b, d)])
    for i in range(5):
        for j in range(i + 1, 5):
            hi = 4 * i if ((j - i) % 5 in (1, 2)) else 4 * i + 1
            hj = 4 * j if ((i - j) % 5 in (1, 2)) else 4 * j + 1
            twin_k5.append((hi, hj))
    out.append(("twinC4_K5", 20, normalize_edges(twin_k5)))

    # k23_ring4
    k23_ring = []
    for i in range(4):
        h0, h1 = 5 * i, 5 * i + 1
        for t in (5 * i + 2, 5 * i + 3, 5 * i + 4):
            k23_ring.extend([(h0, t), (h1, t)])
        k23_ring.append((h0, 5 * ((i + 1) % 4) + 1))
    out.append(("k23_ring4", 20, normalize_edges(k23_ring)))

    # g6_I?Bed`gx? (from exp_orientation_repair)
    out.append(("g6_IBedgx", 10, normalize_edges([
        (0, 5), (1, 5), (2, 5), (0, 6), (1, 6), (3, 6), (0, 7), (2, 7),
        (3, 7), (1, 8), (2, 8), (4, 8), (0, 9), (1, 9), (2, 9), (5, 9),
    ])))

    # Two K_{2,3}+e linked via an edge on deg-2 vertices or via Twin-C4
    _, ek = make_k23e()
    out.append(("2xk23e_edge", 10, normalize_edges(ek + [(a + 5, b + 5) for a, b in ek] + [(2, 7)])))
    out.append(("2xk23e_tc4", 12, normalize_edges(
        ek + [(a + 5, b + 5) for a, b in ek] + [(10, 2), (10, 7), (11, 2), (11, 7)]
    )))
    return out


def gen_maximal_2deg(rng: random.Random, n: int, mode: str):
    """Build maximal 2-degenerate graph (m = 2n - 3, Delta <= 4) from K3 or k23e."""
    if n >= 5 and mode == "k23e_seed":
        cur_n, edges = make_k23e()
    else:
        cur_n = 3
        edges = [(0, 1), (0, 2), (1, 2)]
    deg = degrees(cur_n, edges)
    edge_set = set(edges)

    while cur_n < n:
        elig = [v for v in range(cur_n) if deg[v] <= 3]
        assert len(elig) >= 2
        if mode == "high":
            elig.sort(key=lambda v: (-deg[v], rng.random()))
            u, w = elig[0], elig[1]
        elif mode == "low":
            elig.sort(key=lambda v: (deg[v], rng.random()))
            u, w = elig[0], elig[1]
        elif mode == "twin":
            # Look for existing pair (u, w) in elig that already share a twin or have an edge
            pairs = [(u, w) for idx, u in enumerate(elig) for w in elig[idx + 1:] if (u, w) in edge_set or (w, u) in edge_set]
            if pairs and rng.random() < 0.7:
                u, w = rng.choice(pairs)
            else:
                u, w = rng.sample(elig, 2)
        elif mode == "block3_greedy":
            # Pick u, w maximizing common neighbors + adjacency while keeping deg<=3
            u = max(elig, key=lambda v: (deg[v], rng.random()))
            pool = [v for v in elig if v != u]
            w = max(pool, key=lambda v: (((min(u, v), max(u, v)) in edge_set), deg[v], rng.random()))
        else:
            u, w = rng.sample(elig, 2)
        a, b = cur_n, cur_n
        edges.append((u, cur_n))
        edges.append((w, cur_n))
        edge_set.add((min(u, cur_n), max(u, cur_n)))
        edge_set.add((min(w, cur_n), max(w, cur_n)))
        deg.append(2)
        deg[u] += 1
        deg[w] += 1
        cur_n += 1

    edges = normalize_edges(edges)
    assert len(edges) == 2 * n - 3
    assert max(deg) <= 4
    assert is_2_degenerate(n, edges)[0]
    return n, edges


def gen_random_2deg_delta4(rng: random.Random, n: int, mode: str):
    if n <= 4:
        return 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
    if rng.random() < 0.5:
        cur_n, edges = make_k23e()
    else:
        cur_n = 4
        edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
    deg = degrees(cur_n, edges)

    while cur_n < n:
        elig = [v for v in range(cur_n) if deg[v] <= 3]
        if mode == "twin_heavy" and cur_n + 2 <= n and rng.random() < 0.45:
            low2 = [v for v in range(cur_n) if deg[v] <= 2]
            if len(low2) >= 2:
                u, w = rng.sample(low2, 2)
                a, b = cur_n, cur_n + 1
                edges.extend([(a, u), (a, w), (b, u), (b, w)])
                deg.extend([2, 2])
                deg[u] += 2
                deg[w] += 2
                cur_n += 2
                continue
        if len(elig) >= 2:
            if rng.random() < 0.7:
                elig.sort(key=lambda v: (-deg[v], rng.random()))
                u = elig[0]
                w = elig[1] if rng.random() < 0.6 else rng.choice(elig[1:])
            else:
                u, w = rng.sample(elig, 2)
            edges.extend([(u, cur_n), (w, cur_n)])
            deg.append(2)
            deg[u] += 1
            deg[w] += 1
            cur_n += 1
        else:
            break
    edges = normalize_edges(edges)
    return cur_n, edges


def count_solutions_capped(n: int, edges, setup_fn=None, cap: int = 32):
    with IncrementalTwoLF(n, edges) as S:
        assump = []
        if setup_fn is not None:
            assump = setup_fn(S)
        cnt = 0
        while cnt < cap:
            ok, col = S.solve(assumptions=assump)
            if not ok:
                break
            cnt += 1
            S.solver.add_clause([-(i + 1) if col[i] == 0 else (i + 1) for i in range(S.m)])
        return cnt


def independent_verify_unsat(n: int, edges, apply_clauses):
    ok_deg, _ = is_2_degenerate(n, edges)
    deg = degrees(n, edges)
    assert ok_deg, "Witness failed 2-degeneracy check!"
    assert max(deg) <= 4, "Witness failed maxDegree <= 4 check!"
    with IncrementalTwoLF(n, edges, solver_name="glucose42") as S2:
        apply_clauses(S2)
        sat, _ = S2.solve()
        assert sat is False, "INDEPENDENT SOLVER DISAGREEMENT: glucose42 found SAT!"
    return True


def run_sanity_checks():
    n, e = make_k23e()
    assert is_2_degenerate(n, e)[0] is True
    assert max(degrees(n, e)) == 4
    deg2 = [2, 3, 4]
    with IncrementalTwoLF(n, e) as S:
        assert S.solve()[0] is True
        # I_1 pass
        for v in deg2:
            act = S._new_var()
            S.add_bichrom_deg2_clause(v, act)
            assert S.solve([act])[0] is True
        # I_3 fail
        act3 = S._new_var()
        for v in deg2:
            S.add_bichrom_deg2_clause(v, act3)
        assert S.solve([act3])[0] is False
        # SignNoMono all 8 sigma pass on k23e
        for bits in range(8):
            act = S._new_var()
            for idx, v in enumerate(deg2):
                r_v, b_v = S.deg2_mono_vars(v)
                S.solver.add_clause([-act, -(r_v if ((bits >> idx) & 1) == 0 else b_v)])
            assert S.solve([act])[0] is True
    print("Sanity checks OK (k23e: 2-deg, I_1 pass, I_3 fail, all 8 SignNoMono pass).")


def run_maximal_sa(rng: random.Random, n: int, steps: int = 250, deadline: float = None):
    """Mutate a 2-deg maximal sequence (m = 2n-3, Delta <= 4) minimizing capped 2LF solutions."""
    def build_seq():
        verts = [(0, 1) for _ in range(3)]  # unused for <3
        cur_edges = [(0, 1), (0, 2), (1, 2)]
        deg = [2, 2, 2]
        choices = []
        for cur_n in range(3, n):
            elig = [v for v in range(cur_n) if deg[v] <= 3]
            elig.sort(key=lambda v: (-deg[v], rng.random()))
            u, w = elig[0], elig[1]
            choices.append((u, w))
            cur_edges.extend([(u, cur_n), (w, cur_n)])
            deg.append(2)
            deg[u] += 1
            deg[w] += 1
        return choices

    def materialize(choices):
        es = [(0, 1), (0, 2), (1, 2)]
        deg = [2, 2, 2]
        for idx, (u, w) in enumerate(choices):
            v = idx + 3
            if u >= v or w >= v or u == w or deg[u] >= 4 or deg[w] >= 4:
                return None
            es.extend([(u, v), (w, v)])
            deg.append(2)
            deg[u] += 1
            deg[w] += 1
        es = normalize_edges(es)
        if len(es) != 2 * n - 3 or max(deg) > 4:
            return None
        return es

    seq = build_seq()
    edges = materialize(seq)
    cur_sc = count_solutions_capped(n, edges, cap=32)
    best_sc, best_edges = cur_sc, edges

    for _ in range(steps):
        if best_sc == 0 or (deadline and time.time() > deadline):
            break
        cand_seq = list(seq)
        # Rewire one or two random steps at k >= 3
        k = rng.randrange(len(cand_seq))
        # Rebuild suffix from k greedily/randomly
        deg = [2, 2, 2]
        valid = True
        for i in range(k):
            u, w = cand_seq[i]
            if deg[u] >= 4 or deg[w] >= 4:
                valid = False
                break
            deg.append(2)
            deg[u] += 1
            deg[w] += 1
        if not valid:
            continue
        for i in range(k, len(cand_seq)):
            cur_n = i + 3
            elig = [v for v in range(cur_n) if deg[v] <= 3]
            if len(elig) < 2:
                valid = False
                break
            u, w = rng.sample(elig, 2)
            cand_seq[i] = (u, w)
            deg.append(2)
            deg[u] += 1
            deg[w] += 1
        if not valid:
            continue
        ce = materialize(cand_seq)
        if ce is None:
            continue
        sc = count_solutions_capped(n, ce, cap=32)
        if sc <= cur_sc or rng.random() < 0.15:
            seq, cur_sc = cand_seq, sc
        if sc < best_sc:
            best_sc, best_edges = sc, ce
    return best_sc, best_edges


def main():
    t0 = time.time()
    rng = random.Random(2026120599)
    run_sanity_checks()

    stats = Counter()
    failures = {}

    def record_fail(inv, gname, n, edges, detail, apply_fn=None):
        stats[f"{inv}_fail"] += 1
        prev = failures.get(inv)
        if prev is None or n < prev["n"] or (n == prev["n"] and len(edges) < prev["m"]):
            if apply_fn is not None:
                independent_verify_unsat(n, edges, apply_fn)
            failures[inv] = {
                "graph": gname,
                "n": n,
                "m": len(edges),
                "edges": edges,
                "detail": detail,
                "glucose42_verified": apply_fn is not None,
            }

    # --- Probe 1: Maximal 2-degenerate (m = 2n - 3, Delta <= 4) ---
    max_corpus = []
    modes = ["high", "low", "twin", "block3_greedy", "mixed", "k23e_seed"]
    for n in [6, 8, 10, 12, 15, 18, 22, 26, 30, 36]:
        for k in range(20):
            mode = modes[k % len(modes)]
            gn, ge = gen_maximal_2deg(rng, n, mode)
            max_corpus.append((f"max_{mode}_n{n}_{k}", gn, ge))

    sa_max_min_sols = {}
    for n_sa in [12, 16, 20]:
        sc, edges = run_maximal_sa(rng, n_sa, steps=200, deadline=t0 + 18.0)
        sa_max_min_sols[str(n_sa)] = sc
        max_corpus.append((f"max_SA_n{n_sa}", n_sa, edges))
        if sc == 0:
            record_fail("MAX_PLAIN_COUNTEREXAMPLE", f"max_SA_n{n_sa}", n_sa, edges, {"sc": 0}, lambda S: None)

    for gname, n, edges in max_corpus:
        deg = degrees(n, edges)
        deg2 = [v for v in range(n) if deg[v] == 2]
        with IncrementalTwoLF(n, edges) as S:
            stats["max_plain_tested"] += 1
            if not S.solve()[0]:
                record_fail("MAX_PLAIN_COUNTEREXAMPLE", gname, n, edges, "UNSAT", lambda S2: None)
                continue
            stats["max_plain_pass"] += 1
            for v in deg2:
                act = S._new_var()
                S.add_bichrom_deg2_clause(v, act)
                stats["max_I_1_tested"] += 1
                if not S.solve([act])[0]:
                    record_fail("max_I_1", gname, n, edges, {"v": v},
                                lambda S2, vv=v: S2.add_bichrom_deg2_clause(vv))
                else:
                    stats["max_I_1_pass"] += 1
            pairs2 = list(itertools.combinations(deg2, 2))
            if len(pairs2) > 20:
                pairs2 = rng.sample(pairs2, 20)
            for u, v in pairs2:
                act = S._new_var()
                S.add_bichrom_deg2_clause(u, act)
                S.add_bichrom_deg2_clause(v, act)
                stats["max_I_2_both_tested"] += 1
                if not S.solve([act])[0]:
                    record_fail("max_I_2_both", gname, n, edges, {"pair": [u, v]},
                                lambda S2, uu=u, vv=v: (S2.add_bichrom_deg2_clause(uu), S2.add_bichrom_deg2_clause(vv)))
                else:
                    stats["max_I_2_both_pass"] += 1

    # --- General adversarial corpus for Probes 2, 3, 4 ---
    adv_corpus = make_named_hard_graphs()
    for gname, n, edges in max_corpus[:100]:
        if n <= 22:
            adv_corpus.append((gname, n, edges))
    for n in [6, 7, 8, 9, 10, 12, 14, 16, 20]:
        for k in range(10):
            mode = "twin_heavy" if k % 2 == 0 else "dense"
            cn, ce = gen_random_2deg_delta4(rng, n, mode)
            if is_2_degenerate(cn, ce)[0] and max(degrees(cn, ce)) <= 4:
                adv_corpus.append((f"rand_{mode}_n{cn}_{k}", cn, ce))

    for gname, n, edges in adv_corpus:
        if time.time() - t0 > 38.0:
            break
        deg = degrees(n, edges)
        adj = adj_list(n, edges)
        deg2 = [v for v in range(n) if deg[v] == 2]
        if not deg2:
            continue

        # Identify twin groups (same neighborhood pair)
        twin_groups = defaultdict(list)
        for v in deg2:
            nbrs = tuple(sorted(u for u, _ in adj[v]))
            twin_groups[nbrs].append(v)

        with IncrementalTwoLF(n, edges) as S:
            stats["adv_plain_tested"] += 1
            if not S.solve()[0]:
                record_fail("ADV_PLAIN_COUNTEREXAMPLE", gname, n, edges, "UNSAT", lambda S2: None)
                continue
            stats["adv_plain_pass"] += 1

            # Probe 2: SignNoMono
            sigmas = []
            if len(deg2) <= 7:
                for bits in range(1 << len(deg2)):
                    sigmas.append((f"all_{bits}", [(bits >> i) & 1 for i in range(len(deg2))]))
            else:
                sigmas.append(("all_0", [0] * len(deg2)))
                sigmas.append(("all_1", [1] * len(deg2)))
                sigmas.append(("alt_01", [i % 2 for i in range(len(deg2))]))
                sigmas.append(("alt_10", [1 - (i % 2) for i in range(len(deg2))]))
                # twin-matched and twin-alternating
                idx_map = {v: i for i, v in enumerate(deg2)}
                sm = [0] * len(deg2)
                so = [0] * len(deg2)
                for g_idx, grp in enumerate(twin_groups.values()):
                    for j, v in enumerate(grp):
                        sm[idx_map[v]] = g_idx % 2
                        so[idx_map[v]] = (g_idx + j) % 2
                sigmas.append(("twin_matched", sm))
                sigmas.append(("twin_opp", so))
                for t in range(25):
                    sigmas.append((f"rand_{t}", [rng.randint(0, 1) for _ in range(len(deg2))]))

            for sname, sig in sigmas:
                act = S._new_var()
                for v, sv in zip(deg2, sig):
                    r_v, b_v = S.deg2_mono_vars(v)
                    S.solver.add_clause([-act, -(r_v if sv == 0 else b_v)])
                stats["SignNoMono_tested"] += 1
                if not S.solve([act])[0]:
                    def apply_sig(S2, d2=deg2, svec=sig):
                        for vv, ssv in zip(d2, svec):
                            rr, bb = S2.deg2_mono_vars(vv)
                            S2.solver.add_clause([-(rr if ssv == 0 else bb)])
                    record_fail("SignNoMono", gname, n, edges,
                                {"deg2": deg2, "sigma_name": sname, "sigma": sig}, apply_sig)
                else:
                    stats["SignNoMono_pass"] += 1

            # Probe 3: NoBlueMono_plus_I1 & NoBlueMono_plus_I2
            # NoBlueMono = no deg-2 vertex is mono color 1 (b_v is False for all v in deg2)
            for v in deg2:
                act = S._new_var()
                for w in deg2:
                    _, bw = S.deg2_mono_vars(w)
                    S.solver.add_clause([-act, -bw])
                S.add_bichrom_deg2_clause(v, act)
                stats["NoBlueMono_plus_I1_tested"] += 1
                if not S.solve([act])[0]:
                    def apply_nbm1(S2, d2=deg2, vv=v):
                        for w in d2:
                            _, bw2 = S2.deg2_mono_vars(w)
                            S2.solver.add_clause([-bw2])
                        S2.add_bichrom_deg2_clause(vv)
                    record_fail("NoBlueMono_plus_I1", gname, n, edges, {"v": v, "deg2": deg2}, apply_nbm1)
                else:
                    stats["NoBlueMono_plus_I1_pass"] += 1

            if len(deg2) >= 2:
                pairs2 = list(itertools.combinations(deg2, 2))
                if len(pairs2) > 25:
                    pairs2 = rng.sample(pairs2, 25)
                for u, v in pairs2:
                    act = S._new_var()
                    for w in deg2:
                        _, bw = S.deg2_mono_vars(w)
                        S.solver.add_clause([-act, -bw])
                    S.add_bichrom_deg2_clause(u, act)
                    S.add_bichrom_deg2_clause(v, act)
                    stats["NoBlueMono_plus_I2_tested"] += 1
                    if not S.solve([act])[0]:
                        def apply_nbm2(S2, d2=deg2, uu=u, vv=v):
                            for w in d2:
                                _, bw2 = S2.deg2_mono_vars(w)
                                S2.solver.add_clause([-bw2])
                            S2.add_bichrom_deg2_clause(uu)
                            S2.add_bichrom_deg2_clause(vv)
                        record_fail("NoBlueMono_plus_I2", gname, n, edges, {"pair": [u, v], "deg2": deg2}, apply_nbm2)
                    else:
                        stats["NoBlueMono_plus_I2_pass"] += 1

            # Probe 4: Constraint-graph threshold F_both & ForbidSamePair_plus_I1
            if len(deg2) >= 3:
                triples = []
                if len(deg2) <= 5:
                    for w in deg2:
                        rem = [x for x in deg2 if x != w]
                        for u, v in itertools.combinations(rem, 2):
                            triples.append((w, u, v))
                else:
                    for _ in range(20):
                        triples.append(tuple(rng.sample(deg2, 3)))
                for w, u, v in triples:
                    act = S._new_var()
                    S.add_bichrom_deg2_clause(w, act)
                    S.add_pair_forbid(u, v, "same", act)
                    stats["ForbidSamePair_plus_I1_tested"] += 1
                    if not S.solve([act])[0]:
                        def apply_fsp(S2, ww=w, uu=u, vv=v):
                            S2.add_bichrom_deg2_clause(ww)
                            ru, bu = S2.deg2_mono_vars(uu)
                            rv, bv = S2.deg2_mono_vars(vv)
                            S2.solver.add_clause([-ru, -rv])
                            S2.solver.add_clause([-bu, -bv])
                        record_fail("ForbidSamePair_plus_I1", gname, n, edges, {"w": w, "same_pair": [u, v]}, apply_fsp)
                    else:
                        stats["ForbidSamePair_plus_I1_pass"] += 1

            if len(deg2) >= 4:
                def test_f_both(inv_name, edge_list):
                    act = S._new_var()
                    for a, b in edge_list:
                        S.add_pair_forbid(a, b, "both", act)
                    stats[f"{inv_name}_tested"] += 1
                    if not S.solve([act])[0]:
                        def apply_fb(S2, el=edge_list):
                            for a, b in el:
                                ra, ba = S2.deg2_mono_vars(a)
                                rb, bb = S2.deg2_mono_vars(b)
                                S2.solver.add_clause([-ra, -rb])
                                S2.solver.add_clause([-ba, -bb])
                                S2.solver.add_clause([-ra, -bb])
                                S2.solver.add_clause([-ba, -rb])
                        record_fail(inv_name, gname, n, edges, {"F_edges": edge_list}, apply_fb)
                    else:
                        stats[f"{inv_name}_pass"] += 1

                # C4_both, K13_both, P4_both
                quads = list(itertools.combinations(deg2, 4))
                if len(quads) > 15:
                    quads = rng.sample(quads, 15)
                for q in quads:
                    a, b, c, d = q
                    test_f_both("C4_both", [(a, b), (b, c), (c, d), (d, a)])
                    test_f_both("K13_both", [(a, b), (a, c), (a, d)])
                    test_f_both("P4_both", [(a, b), (b, c), (c, d)])

                # Tree_both (random spanning tree on all deg2)
                for _ in range(5):
                    perm = deg2[:]
                    rng.shuffle(perm)
                    tree_e = [(perm[rng.randrange(i)], perm[i]) for i in range(1, len(perm))]
                    test_f_both("Tree_both", tree_e)

                # MaxDeg2_both (partition into C3s / C4s / P)
                for _ in range(5):
                    perm = deg2[:]
                    rng.shuffle(perm)
                    m2_e = []
                    i = 0
                    while i + 3 <= len(perm):
                        a, b, c = perm[i], perm[i + 1], perm[i + 2]
                        m2_e.extend([(a, b), (b, c), (c, a)])
                        i += 3
                    while i + 1 < len(perm):
                        m2_e.append((perm[i], perm[i + 1]))
                        i += 1
                    if m2_e:
                        test_f_both("MaxDeg2_both", m2_e)

    # --- Short targeted SA for SignNoMono ---
    sign_sa_min = {}
    for n_sa in [8, 10, 12, 14]:
        if time.time() - t0 > 46.0:
            break
        cur_n, cur_e = gen_random_2deg_delta4(rng, n_sa, "twin_heavy")
        best_sc = 999
        best_witness = None
        for _ in range(80):
            if time.time() - t0 > 46.0 or best_sc == 0:
                break
            d = degrees(cur_n, cur_e)
            d2 = [v for v in range(cur_n) if d[v] == 2]
            if d2:
                sig = [rng.randint(0, 1) for _ in d2]
                def sig_setup(S, dd=d2, svec=sig):
                    act = S._new_var()
                    for vv, ssv in zip(dd, svec):
                        rr, bb = S.deg2_mono_vars(vv)
                        S.solver.add_clause([-act, -(rr if ssv == 0 else bb)])
                    return [act]
                sc = count_solutions_capped(cur_n, cur_e, setup_fn=sig_setup, cap=16)
                if sc < best_sc:
                    best_sc = sc
                    best_witness = (cur_e, d2, sig)
                if sc == 0:
                    def apply_sa_sig(S2, dd=d2, svec=sig):
                        for vv, ssv in zip(dd, svec):
                            rr, bb = S2.deg2_mono_vars(vv)
                            S2.solver.add_clause([-(rr if ssv == 0 else bb)])
                    record_fail("SignNoMono_SA", f"SA_sign_n{cur_n}", cur_n, cur_e,
                                {"deg2": d2, "sigma": sig}, apply_sa_sig)
                    break
            # Try a degree-preserving / 2-deg-preserving mutation
            cand = list(cur_e)
            if len(cand) > cur_n:
                cand.pop(rng.randrange(len(cand)))
                d_c = degrees(cur_n, cand)
                elig = [v for v in range(cur_n) if d_c[v] < 4]
                if len(elig) >= 2:
                    a, b = rng.sample(elig, 2)
                    cand = normalize_edges(cand + [(a, b)])
                    d_c2 = degrees(cur_n, cand)
                    if min(d_c2) >= 2 and max(d_c2) <= 4 and is_2_degenerate(cur_n, cand)[0]:
                        cur_e = cand
        sign_sa_min[str(n_sa)] = best_sc

    elapsed = round(time.time() - t0, 2)
    out = {
        "elapsed_sec": elapsed,
        "max_corpus_size": len(max_corpus),
        "adv_corpus_size": len(adv_corpus),
        "sa_max_min_sols": sa_max_min_sols,
        "sign_sa_min_sols": sign_sa_min,
        "stats": dict(sorted(stats.items())),
        "failures": failures,
    }
    out_path = Path(r"E:\lunwen\arxiv-2007-06066\data\exp_phase2_probe.json")
    out_path.write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding="utf-8")

    print(f"Phase 2 probe finished in {elapsed}s (max={len(max_corpus)}, adv={len(adv_corpus)})")
    invs = sorted({k.rsplit("_", 1)[0] for k in stats})
    for inv in invs:
        t_c = stats.get(f"{inv}_tested", 0)
        p_c = stats.get(f"{inv}_pass", 0)
        f_c = stats.get(f"{inv}_fail", 0)
        print(f"  {inv:26s}: {p_c:5d}/{t_c:<5d} pass | fail={f_c}")
    if failures:
        print("FAILURES:")
        for inv, info in failures.items():
            print(f"  - {inv}: {info['graph']} (n={info['n']}, m={info['m']}) glucose42={info['glucose42_verified']} detail={info['detail']}")


if __name__ == "__main__":
    main()
