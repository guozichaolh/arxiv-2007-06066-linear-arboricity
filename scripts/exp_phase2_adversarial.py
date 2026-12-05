import itertools
import json
import random
import sys
import time
from collections import Counter, defaultdict, deque
from pathlib import Path

sys.path.insert(0, r"E:\lunwen\arxiv-2007-06066\scripts")
from sat_2lf import IncrementalTwoLF, adj_list, is_2_degenerate, normalize_edges


def degrees(n: int, edges):
    d = [0] * n
    for u, v in edges:
        d[u] += 1
        d[v] += 1
    return d


def is_connected(n: int, edges):
    if n == 0:
        return True
    adj = adj_list(n, edges)
    vis = [False] * n
    q = deque([0])
    vis[0] = True
    cnt = 0
    while q:
        u = q.popleft()
        cnt += 1
        for w, _ in adj[u]:
            if not vis[w]:
                vis[w] = True
                q.append(w)
    return cnt == n


def make_k23e():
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


def independent_verify_unsat(n: int, edges, apply_clauses):
    ok_deg, _ = is_2_degenerate(n, edges)
    deg = degrees(n, edges)
    assert ok_deg, "Witness not 2-degenerate!"
    assert max(deg) <= 4, f"Witness maxDegree {max(deg)} > 4!"
    with IncrementalTwoLF(n, edges, solver_name="glucose42") as S2:
        apply_clauses(S2)
        sat, _ = S2.solve()
        assert sat is False, "INDEPENDENT SOLVER DISAGREEMENT: glucose42 returned SAT!"
    return True


def build_suite1_small_graphs(rng: random.Random):
    """Diverse connected 2-deg Delta<=4 graphs on n=5,6,7 including deg-1, adj deg-2 paths, twin-C4s."""
    out = []
    # n=5 exhaustive bucketed sample (all C(10, m) with 4 <= m <= 7)
    pairs5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    seen_buckets = Counter()
    for mask in range(1 << len(pairs5)):
        es = [pairs5[k] for k in range(len(pairs5)) if (mask >> k) & 1]
        if len(es) < 4 or len(es) > 7:
            continue
        ds = degrees(5, es)
        if min(ds) < 1 or max(ds) > 4:
            continue
        if not is_connected(5, es):
            continue
        if not is_2_degenerate(5, es)[0]:
            continue
        adj_d2 = sum(1 for u, v in es if ds[u] == 2 and ds[v] == 2)
        key = (5, len(es), tuple(sorted(ds)), adj_d2 > 0)
        if seen_buckets[key] < 3:
            seen_buckets[key] += 1
            out.append((f"small5_{len(out)}", 5, es))

    # n=6,7 structured random generation via 2-deg peel-order + edge deletions/subdivisions
    for n in (6, 7):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        bcount = Counter()
        attempts = 0
        while attempts < 5000 and sum(v for k, v in bcount.items() if k[0] == n) < 55:
            attempts += 1
            # Start with a random edge or K3 or C4, attach deg-1/deg-2 vertices or subdivide
            cur_n = 2
            es = [(0, 1)]
            ds = [1, 1]
            while cur_n < n:
                mode = rng.random()
                elig = [v for v in range(cur_n) if ds[v] <= 3]
                if mode < 0.25 and elig:
                    u = rng.choice(elig)
                    es.append((u, cur_n))
                    ds.append(1)
                    ds[u] += 1
                    cur_n += 1
                elif mode < 0.45 and es:
                    # Subdivide an existing edge (creates adjacent/new deg-2!)
                    idx = rng.randrange(len(es))
                    a, b = es.pop(idx)
                    es.extend([(a, cur_n), (b, cur_n)])
                    ds.append(2)
                    cur_n += 1
                elif len(elig) >= 2:
                    u, w = rng.sample(elig, 2)
                    es.extend([(u, cur_n), (w, cur_n)])
                    ds.append(2)
                    ds[u] += 1
                    ds[w] += 1
                    cur_n += 1
                elif elig:
                    u = elig[0]
                    es.append((u, cur_n))
                    ds.append(1)
                    ds[u] += 1
                    cur_n += 1
            es = normalize_edges(es)
            ds = degrees(n, es)
            if min(ds) >= 1 and max(ds) <= 4 and is_connected(n, es) and is_2_degenerate(n, es)[0]:
                adj_d2 = sum(1 for u, v in es if ds[u] == 2 and ds[v] == 2)
                key = (n, tuple(sorted(ds)), adj_d2 > 0)
                if bcount[key] < 2:
                    bcount[key] += 1
                    out.append((f"small{n}_{len(out)}", n, es))
    return out


def build_suite2_obstacle_graphs(rng: random.Random):
    """Build multi-lobe graphs with adj deg-2 paths b-u-a-z and chained Twin-C4s."""
    out = []  # tuples: (name, n, edges, adj_pairs, tc4_pairs)
    _, e15 = make_g15()
    _, eg7 = make_g7()
    _, ek5 = make_k23e()

    # 1. Multi-lobe G15 / 2xG15 / 3xG15 / 4xG15 / 4-lobe cores
    out.append(("G15", 15, e15, [], []))
    out.append(("2xG15_bridge", 30, normalize_edges(e15 + [(a + 15, b + 15) for a, b in e15] + [(2, 17)]), [], []))
    out.append(("2xG15_tc4", 32, normalize_edges(
        e15 + [(a + 15, b + 15) for a, b in e15] + [(30, 2), (30, 17), (31, 2), (31, 17)]
    ), [], [(30, 31)]))

    gl3 = list(e15) + [(a + 15, b + 15) for a, b in e15] + [(a + 30, b + 30) for a, b in e15]
    gl3.extend([(2, 17), (17, 32), (2, 32)])
    out.append(("gluedG15_3", 45, normalize_edges(gl3), [], []))

    star3 = list(e15) + [(a + 15, b + 15) for a, b in e15] + [(a + 30, b + 30) for a, b in e15]
    star3.extend([(2, 45), (17, 45), (32, 45)])
    out.append(("3xG15_star", 46, normalize_edges(star3), [], []))

    # 3xG15 linked by chained Twin-C4s
    tc3 = list(e15) + [(a + 15, b + 15) for a, b in e15] + [(a + 30, b + 30) for a, b in e15]
    tc3.extend([(45, 2), (45, 17), (46, 2), (46, 17), (47, 18), (47, 32), (48, 18), (48, 32)])
    out.append(("3xG15_tc4", 49, normalize_edges(tc3), [], [(45, 46), (47, 48)]))

    # 4xG15 on C4
    es4 = []
    for k in range(4):
        es4.extend([(a + 15 * k, b + 15 * k) for a, b in e15])
        es4.append((2 + 15 * k, 60 + k))
    es4.extend([(60, 61), (61, 62), (62, 63), (63, 60)])
    out.append(("4xG15_C4", 64, normalize_edges(es4), [], []))

    # 4-lobe C4 and twinC4_triangles
    es4l = []
    for i in range(4):
        h0, h1, u, v, w = 5 * i, 5 * i + 1, 5 * i + 2, 5 * i + 3, 5 * i + 4
        es4l.extend([(h0, h1), (h0, u), (h1, u), (h0, v), (h1, v), (h0, w), (h1, w)])
    out.append(("4lobe_C4", 20, normalize_edges(es4l + [(4, 9), (9, 14), (14, 19), (19, 4)]), [], []))
    out.append(("4lobe_twinC4_tri", 24, normalize_edges(
        es4l + [(20, 22), (20, 23), (21, 22), (21, 23), (4, 20), (9, 20), (14, 21), (19, 21), (4, 9), (14, 19)]
    ), [], [(22, 23)]))

    # twinC4_K5 and k23_ring4
    twin_k5 = []
    tc_pairs_k5 = []
    for i in range(5):
        a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        twin_k5.extend([(a, c), (a, d), (b, c), (b, d)])
        tc_pairs_k5.append((c, d))
    for i in range(5):
        for j in range(i + 1, 5):
            hi = 4 * i if ((j - i) % 5 in (1, 2)) else 4 * i + 1
            hj = 4 * j if ((i - j) % 5 in (1, 2)) else 4 * j + 1
            twin_k5.append((hi, hj))
    out.append(("twinC4_K5", 20, normalize_edges(twin_k5), [], tc_pairs_k5))

    k23_ring = []
    for i in range(4):
        h0, h1 = 5 * i, 5 * i + 1
        for t in (5 * i + 2, 5 * i + 3, 5 * i + 4):
            k23_ring.extend([(h0, t), (h1, t)])
        k23_ring.append((h0, 5 * ((i + 1) % 4) + 1))
    out.append(("k23_ring4", 20, normalize_edges(k23_ring), [], []))

    # 2. Obstacle 1: b-u-a-z (adjacent deg-2 paths) on k23e, G7, G15, 2xG15, 4lobe_C4
    bases = [
        ("k23e", 5, ek5, [2, 3, 4]),
        ("G7", 7, eg7, [4, 5, 6]),
        ("G15", 15, e15, [2, 3, 7, 8, 12, 13]),
    ]
    for bname, bn, be, bd2 in bases:
        # Join two copies with 1, 2, or 3 b-u-a-z paths!
        for k_paths in (1, 2, 3):
            if k_paths > len(bd2):
                continue
            es = list(be) + [(a + bn, b + bn) for a, b in be]
            cur_n = 2 * bn
            adj_pairs = []
            for p_idx in range(k_paths):
                b_v = bd2[p_idx]
                z_v = bd2[p_idx] + bn
                u, a = cur_n, cur_n + 1
                es.extend([(b_v, u), (u, a), (a, z_v)])
                adj_pairs.append((u, a))
                cur_n += 2
            es = normalize_edges(es)
            if is_2_degenerate(cur_n, es)[0] and max(degrees(cur_n, es)) <= 4:
                out.append((f"buaz_{bname}_p{k_paths}", cur_n, es, adj_pairs, []))

        # Subdivide edges incident to deg-2 vertices in G15 / G7 / k23e to create adj deg-2 paths directly!
        for t in range(5):
            es = list(be)
            cur_n = bn
            adj_pairs = []
            # Subdivide 1 or 2 edges touching a deg-2 vertex
            cand_edges = [e for e in es if (e[0] in bd2 or e[1] in bd2)]
            picked = rng.sample(cand_edges, min(len(cand_edges), rng.choice([1, 2])))
            for (x, y) in picked:
                es.remove((x, y))
                u = cur_n
                es.extend([(x, u), (u, y)])
                # if x in bd2, (x, u) is adj deg-2 unless x got deg increased (it didn't!)
                if x in bd2:
                    adj_pairs.append((x, u))
                elif y in bd2:
                    adj_pairs.append((y, u))
                cur_n += 1
            es = normalize_edges(es)
            if is_2_degenerate(cur_n, es)[0] and max(degrees(cur_n, es)) <= 4:
                out.append((f"subdiv_{bname}_{t}", cur_n, es, adj_pairs, []))

    # 3. Obstacle 2: Chained Twin-C4s and G7 networks with Twin-C4s & b-u-a-z
    for k_g7 in (2, 3, 4):
        for t in range(8):
            es = []
            for c in range(k_g7):
                off = 7 * c
                es.extend([(a + off, b + off) for a, b in eg7])
            cur_n = 7 * k_g7
            tc4_pairs = []
            adj_pairs = []
            if t % 3 == 0:
                # Attach Twin-C4 between every consecutive G7 pair
                for c in range(k_g7):
                    nc = (c + 1) % k_g7
                    p0 = 4 + 7 * c
                    p1 = 5 + 7 * nc
                    u, w = cur_n, cur_n + 1
                    es.extend([(u, p0), (u, p1), (w, p0), (w, p1)])
                    tc4_pairs.append((u, w))
                    cur_n += 2
            elif t % 3 == 1:
                # Mix Twin-C4 on pairs + chain another Twin-C4 ON TOP of first Twin-C4's twins!
                u, w = cur_n, cur_n + 1
                es.extend([(u, 4), (u, 7 + 4), (w, 4), (w, 7 + 4)])
                tc4_pairs.append((u, w))
                cur_n += 2
                # Chain 2nd Twin-C4 on (u, w)
                u2, w2 = cur_n, cur_n + 1
                es.extend([(u2, u), (u2, w), (w2, u), (w2, w)])
                tc4_pairs.append((u2, w2))
                cur_n += 2
                if k_g7 >= 3:
                    u3, w3 = cur_n, cur_n + 1
                    es.extend([(u3, 5), (u3, 14 + 5), (w3, 5), (w3, 14 + 5)])
                    tc4_pairs.append((u3, w3))
                    cur_n += 2
            else:
                # Attach Twin-C4 AND b-u-a-z path linking copies
                u, w = cur_n, cur_n + 1
                es.extend([(u, 4), (u, 7 + 5), (w, 4), (w, 7 + 5)])
                tc4_pairs.append((u, w))
                cur_n += 2
                a, b = cur_n, cur_n + 1
                es.extend([(6, a), (a, b), (b, 7 + 6)])
                adj_pairs.append((a, b))
                cur_n += 2
            es = normalize_edges(es)
            if is_2_degenerate(cur_n, es)[0] and max(degrees(cur_n, es)) <= 4:
                out.append((f"G7chain_k{k_g7}_{t}", cur_n, es, adj_pairs, tc4_pairs))

    # 4. Pure chained Twin-C4s on G15 & k23e (twin-C4 attached directly onto twins of K_{2,3}+e!)
    for chain_len in (1, 2, 3, 4):
        es = list(ek5)
        cur_n = 5
        last_pair = (2, 3)
        tc4_pairs = []
        for _ in range(chain_len):
            u, w = cur_n, cur_n + 1
            p0, p1 = last_pair
            es.extend([(u, p0), (u, p1), (w, p0), (w, p1)])
            tc4_pairs.append((u, w))
            last_pair = (u, w)
            cur_n += 2
        es = normalize_edges(es)
        assert is_2_degenerate(cur_n, es)[0] and max(degrees(cur_n, es)) <= 4
        out.append((f"k23e_tc4chain_{chain_len}", cur_n, es, [], tc4_pairs))

    return out


def gen_adv_sigmas(deg2, adj_pairs, tc4_pairs, twin_groups, rng: random.Random):
    if len(deg2) <= 7:
        for bits in range(1 << len(deg2)):
            yield f"all_{bits}", [(bits >> i) & 1 for i in range(len(deg2))]
        return
    idx_map = {v: i for i, v in enumerate(deg2)}
    yield "all_0", [0] * len(deg2)
    yield "all_1", [1] * len(deg2)
    yield "alt_01", [i % 2 for i in range(len(deg2))]
    yield "alt_10", [1 - (i % 2) for i in range(len(deg2))]

    # Twin matched / twin opp
    sm = [0] * len(deg2)
    so = [0] * len(deg2)
    for g_idx, grp in enumerate(twin_groups.values()):
        for j, v in enumerate(grp):
            sm[idx_map[v]] = g_idx % 2
            so[idx_map[v]] = (g_idx + j) % 2
    yield "twin_matched", sm
    yield "twin_opp", so

    # Obstacle 1: opposite signs on adj_pairs (0,1) + rest 0, rest 1, rest rand
    if adj_pairs:
        for base in (0, 1, "rand"):
            for trial in (range(6) if base == "rand" else [0]):
                sig = [base if base != "rand" else rng.randint(0, 1) for _ in deg2]
                for idx, (u, a) in enumerate(adj_pairs):
                    if u in idx_map:
                        sig[idx_map[u]] = idx % 2
                    if a in idx_map:
                        sig[idx_map[a]] = 1 - (idx % 2)
                yield f"adj_opp_{base}_{trial}", sig

    # Obstacle 2: equal signs (1,1) or (0,0) on tc4_pairs + rest adversarial
    if tc4_pairs:
        for tval in (0, 1):
            for base in (0, 1, "rand"):
                for trial in (range(6) if base == "rand" else [0]):
                    sig = [base if base != "rand" else rng.randint(0, 1) for _ in deg2]
                    for (u, w) in tc4_pairs:
                        if u in idx_map:
                            sig[idx_map[u]] = tval
                        if w in idx_map:
                            sig[idx_map[w]] = tval
                    yield f"tc4_{tval}_{base}_{trial}", sig

    for t in range(15):
        yield f"rand_{t}", [rng.randint(0, 1) for _ in range(len(deg2))]


def count_solutions_capped(n: int, edges, setup_fn, cap: int = 16):
    with IncrementalTwoLF(n, edges) as S:
        assump = setup_fn(S)
        cnt = 0
        while cnt < cap:
            ok, col = S.solve(assumptions=assump)
            if not ok:
                break
            cnt += 1
            S.solver.add_clause([-(i + 1) if col[i] == 0 else (i + 1) for i in range(S.m)])
        return cnt


def main():
    t0 = time.time()
    rng = random.Random(2026120577)

    stats = Counter()
    failures = {}

    def rec(inv, gname, n, edges, detail, apply_fn=None):
        stats[f"{inv}_fail"] += 1
        prev = failures.get(inv)
        if prev is None or n < prev["n"] or (n == prev["n"] and len(edges) < prev["m"]):
            if apply_fn is not None:
                independent_verify_unsat(n, edges, apply_fn)
            ds = degrees(n, edges)
            failures[inv] = {
                "graph": gname,
                "n": n,
                "m": len(edges),
                "min_deg": min(ds) if ds else 0,
                "max_deg": max(ds) if ds else 0,
                "edges": edges,
                "detail": detail,
                "glucose42_verified": apply_fn is not None,
            }

    def test_sign_and_plus_i1(gname, n, edges, adj_pairs, tc4_pairs, suite_tag, check_plus_i1_exhaustive=False):
        deg = degrees(n, edges)
        adj = adj_list(n, edges)
        deg2 = [v for v in range(n) if deg[v] == 2]
        if not deg2:
            return
        twin_groups = defaultdict(list)
        for v in deg2:
            nbrs = tuple(sorted(u for u, _ in adj[v]))
            twin_groups[nbrs].append(v)

        with IncrementalTwoLF(n, edges) as S:
            stats[f"{suite_tag}_plain_tested"] += 1
            if not S.solve()[0]:
                rec("PLAIN_COUNTEREXAMPLE", gname, n, edges, "UNSAT", lambda S2: None)
                return
            stats[f"{suite_tag}_plain_pass"] += 1

            # 1. SignNoMono
            for sname, sig in gen_adv_sigmas(deg2, adj_pairs, tc4_pairs, twin_groups, rng):
                act = S._new_var()
                for v, sv in zip(deg2, sig):
                    r_v, b_v = S.deg2_mono_vars(v)
                    S.solver.add_clause([-act, -(r_v if sv == 0 else b_v)])
                stats[f"{suite_tag}_SignNoMono_tested"] += 1
                if not S.solve([act])[0]:
                    def apply_s(S2, d2=deg2, sv_list=sig):
                        for vv, ssv in zip(d2, sv_list):
                            rr, bb = S2.deg2_mono_vars(vv)
                            S2.solver.add_clause([-(rr if ssv == 0 else bb)])
                    rec(f"{suite_tag}_SignNoMono", gname, n, edges,
                        {"deg2": deg2, "sigma_name": sname, "sigma": sig}, apply_s)
                else:
                    stats[f"{suite_tag}_SignNoMono_pass"] += 1

            # 2. NoBlueMono
            act_nb = S._new_var()
            for v in deg2:
                _, bv = S.deg2_mono_vars(v)
                S.solver.add_clause([-act_nb, -bv])
            stats[f"{suite_tag}_NoBlueMono_tested"] += 1
            if not S.solve([act_nb])[0]:
                def apply_nb(S2, d2=deg2):
                    for vv in d2:
                        _, bb = S2.deg2_mono_vars(vv)
                        S2.solver.add_clause([-bb])
                rec(f"{suite_tag}_NoBlueMono", gname, n, edges, {"deg2": deg2}, apply_nb)
            else:
                stats[f"{suite_tag}_NoBlueMono_pass"] += 1

            # 3. SignNoMono_plus_I1
            v_stars = deg2 if check_plus_i1_exhaustive else (deg2[:6] + [v for pair in (adj_pairs + tc4_pairs) for v in pair if v in deg2])
            v_stars = list(dict.fromkeys(v_stars))
            for vstar in v_stars:
                rem = [v for v in deg2 if v != vstar]
                if not rem:
                    continue
                if check_plus_i1_exhaustive and len(rem) <= 5:
                    sub_sigs = [(f"all_{b}", [(b >> i) & 1 for i in range(len(rem))]) for b in range(1 << len(rem))]
                else:
                    sub_sigs = list(gen_adv_sigmas(rem, adj_pairs, tc4_pairs, {k: [x for x in grp if x != vstar] for k, grp in twin_groups.items()}, rng))[:16]
                for sname, sig in sub_sigs:
                    act = S._new_var()
                    S.add_bichrom_deg2_clause(vstar, act)
                    for v, sv in zip(rem, sig):
                        r_v, b_v = S.deg2_mono_vars(v)
                        S.solver.add_clause([-act, -(r_v if sv == 0 else b_v)])
                    stats[f"{suite_tag}_SignNoMono_plus_I1_tested"] += 1
                    if not S.solve([act])[0]:
                        def apply_s1(S2, vs=vstar, r=rem, sv_list=sig):
                            S2.add_bichrom_deg2_clause(vs)
                            for vv, ssv in zip(r, sv_list):
                                rr, bb = S2.deg2_mono_vars(vv)
                                S2.solver.add_clause([-(rr if ssv == 0 else bb)])
                        rec(f"{suite_tag}_SignNoMono_plus_I1", gname, n, edges,
                            {"vstar": vstar, "rem": rem, "sigma_name": sname, "sigma": sig}, apply_s1)
                    else:
                        stats[f"{suite_tag}_SignNoMono_plus_I1_pass"] += 1

    # --- Suite 1: Small graphs n=5,6,7 ---
    small_graphs = build_suite1_small_graphs(rng)
    for gname, n, es in small_graphs:
        if time.time() - t0 > 12.0:
            break
        test_sign_and_plus_i1(gname, n, es, [], [], "S1", check_plus_i1_exhaustive=True)

    # --- Suite 2: Obstacles 1 & 2 ---
    obs_graphs = build_suite2_obstacle_graphs(rng)
    for gname, n, es, adj_pairs, tc4_pairs in obs_graphs:
        if time.time() - t0 > 26.0:
            break
        test_sign_and_plus_i1(gname, n, es, adj_pairs, tc4_pairs, "S2", check_plus_i1_exhaustive=False)

    # Targeted SA for SignNoMono on Twin-C4 / adj-deg2 graphs
    sa_sign_best = {}
    for n_sa in (10, 12, 16):
        if time.time() - t0 > 33.0:
            break
        # Seed with k23e + Twin-C4 or adj-deg2
        _, ek = make_k23e()
        cur_e = list(ek)
        cur_n = 5
        while cur_n < n_sa:
            ds = degrees(cur_n, cur_e)
            if cur_n + 2 <= n_sa and rng.random() < 0.6:
                low = [v for v in range(cur_n) if ds[v] <= 2]
                if len(low) >= 2:
                    u, w = rng.sample(low, 2)
                    cur_e.extend([(cur_n, u), (cur_n, w), (cur_n + 1, u), (cur_n + 1, w)])
                    cur_n += 2
                    continue
            elig = [v for v in range(cur_n) if ds[v] <= 3]
            if len(elig) >= 2:
                u, w = rng.sample(elig, 2)
                cur_e.extend([(cur_n, u), (cur_n, w)])
                cur_n += 1
            else:
                break
        cur_e = normalize_edges(cur_e)
        best_sc = 999
        for _ in range(70):
            if time.time() - t0 > 33.0 or best_sc == 0:
                break
            ds = degrees(cur_n, cur_e)
            d2 = [v for v in range(cur_n) if ds[v] == 2]
            if d2:
                sig = [rng.randint(0, 1) for _ in d2]
                def sig_setup(S, dd=d2, sv=sig):
                    act = S._new_var()
                    for vv, ssv in zip(dd, sv):
                        rr, bb = S.deg2_mono_vars(vv)
                        S.solver.add_clause([-act, -(rr if ssv == 0 else bb)])
                    return [act]
                sc = count_solutions_capped(cur_n, cur_e, sig_setup, cap=16)
                if sc < best_sc:
                    best_sc = sc
                if sc == 0:
                    def apply_sa(S2, dd=d2, sv=sig):
                        for vv, ssv in zip(dd, sv):
                            rr, bb = S2.deg2_mono_vars(vv)
                            S2.solver.add_clause([-(rr if ssv == 0 else bb)])
                    rec("S2_SA_SignNoMono", f"SA_obs_n{cur_n}", cur_n, cur_e, {"deg2": d2, "sigma": sig}, apply_sa)
                    break
            cand = list(cur_e)
            if len(cand) > cur_n:
                cand.pop(rng.randrange(len(cand)))
                dc = degrees(cur_n, cand)
                elig = [v for v in range(cur_n) if dc[v] < 4]
                if len(elig) >= 2:
                    a, b = rng.sample(elig, 2)
                    cand = normalize_edges(cand + [(a, b)])
                    dc2 = degrees(cur_n, cand)
                    if min(dc2) >= 2 and max(dc2) <= 4 and is_2_degenerate(cur_n, cand)[0]:
                        cur_e = cand
        sa_sign_best[str(n_sa)] = best_sc

    # --- Suite 3: Adversarial multi-lobe placement of F_both ---
    f_targets = []
    # Disconnected control: 2 x k23e
    _, ek = make_k23e()
    f_targets.append(("CTRL_2xk23e_disjoint", 10, normalize_edges(ek + [(a + 5, b + 5) for a, b in ek])))
    f_targets.append(("2xk23e_edge", 10, normalize_edges(ek + [(a + 5, b + 5) for a, b in ek] + [(2, 7)])))
    f_targets.append(("2xk23e_tc4", 12, normalize_edges(ek + [(a + 5, b + 5) for a, b in ek] + [(10, 2), (10, 7), (11, 2), (11, 7)])))
    for gname, n, es, _, _ in obs_graphs:
        deg = degrees(n, es)
        if sum(1 for d in deg if d == 2) >= 4:
            f_targets.append((gname, n, es))

    def get_lobe_clusters(n, edges, deg2):
        # Connected components in G - {deg>=3? no: group deg-2 verts within dist <= 2 in G}
        adj = adj_list(n, edges)
        d2_set = set(deg2)
        d2_adj = {v: set() for v in deg2}
        for v in deg2:
            nbrs_v = {u for u, _ in adj[v]}
            for u in deg2:
                if u != v:
                    if u in nbrs_v or (nbrs_v & {w for w, _ in adj[u]}):
                        d2_adj[v].add(u)
        vis = set()
        clusters = []
        for v in deg2:
            if v in vis:
                continue
            comp = []
            q = deque([v])
            vis.add(v)
            while q:
                cur = q.popleft()
                comp.append(cur)
                for nxt in d2_adj[cur]:
                    if nxt not in vis:
                        vis.add(nxt)
                        q.append(nxt)
            clusters.append(comp)
        return clusters

    for gname, n, edges in f_targets:
        if time.time() - t0 > 42.0:
            break
        deg = degrees(n, edges)
        deg2 = [v for v in range(n) if deg[v] == 2]
        if len(deg2) < 4:
            continue
        clusters = get_lobe_clusters(n, edges, deg2)
        is_ctrl = gname.startswith("CTRL_")
        prefix = "S3ctrl" if is_ctrl else "S3"

        with IncrementalTwoLF(n, edges) as S:
            def run_f(inv_name, f_edges, tag_desc):
                f_edges = list({(min(a, b), max(a, b)) for a, b in f_edges if a != b})
                act = S._new_var()
                for a, b in f_edges:
                    S.add_pair_forbid(a, b, "both", act)
                stats[f"{prefix}_{inv_name}_tested"] += 1
                if not S.solve([act])[0]:
                    def apply_f(S2, el=f_edges):
                        for a, b in el:
                            ra, ba = S2.deg2_mono_vars(a)
                            rb, bb = S2.deg2_mono_vars(b)
                            S2.solver.add_clause([-ra, -rb])
                            S2.solver.add_clause([-ba, -bb])
                            S2.solver.add_clause([-ra, -bb])
                            S2.solver.add_clause([-ba, -rb])
                    rec(f"{prefix}_{inv_name}", gname, n, edges, {"desc": tag_desc, "F_edges": f_edges, "clusters": clusters}, apply_f)
                else:
                    stats[f"{prefix}_{inv_name}_pass"] += 1

            # Lobe-aligned K33 and K23 (partition deg2 into A and B trying to separate clusters)
            if len(deg2) >= 6:
                # Bipartition 1: put half of clusters in A, half in B; Bipartition 2: half of each cluster in A vs B!
                A1, B1 = [], []
                for c in sorted(clusters, key=len, reverse=True):
                    if len(A1) <= len(B1):
                        A1.extend(c)
                    else:
                        B1.extend(c)
                A2, B2 = [], []
                for idx, v in enumerate([x for c in clusters for x in c]):
                    (A2 if idx % 2 == 0 else B2).append(v)
                for btag, A, B in [("by_cluster", A1, B1), ("split_clusters", A2, B2)]:
                    if len(A) >= 3 and len(B) >= 3:
                        run_f("K33_both", [(a, b) for a in A[:3] for b in B[:3]], btag)
                    if len(A) >= 2 and len(B) >= 3:
                        run_f("K23_both", [(a, b) for a in A[:2] for b in B[:3]], btag)

            # Lobe-aligned C4, K13, P4
            if len(clusters) >= 2:
                # Pick pairs from distinct clusters
                for i in range(min(len(clusters), 4)):
                    for j in range(i + 1, min(len(clusters), 4)):
                        ci, cj = clusters[i], clusters[j]
                        if len(ci) >= 2 and len(cj) >= 2:
                            a, b = ci[0], ci[1]
                            c, d = cj[0], cj[1]
                            run_f("C4_both", [(a, c), (c, b), (b, d), (d, a)], "cross_2x2")
                            run_f("C4_both", [(a, b), (b, c), (c, d), (d, a)], "twin_cross")
                            run_f("K13_both", [(a, b), (a, c), (a, d)], "cluster_star")
                            run_f("P4_both", [(a, b), (b, c), (c, d)], "cluster_P4")
                if len(clusters) >= 4:
                    q = [clusters[0][0], clusters[1][0], clusters[2][0], clusters[3][0]]
                    run_f("C4_both", [(q[0], q[1]), (q[1], q[2]), (q[2], q[3]), (q[3], q[0])], "4distinct_clusters")
                    run_f("K13_both", [(q[0], q[1]), (q[0], q[2]), (q[0], q[3])], "4distinct_clusters")

            # Random + Adversarial Tree_both (double-star / caterpillar / random spanning tree)
            flat = [x for c in clusters for x in c]
            # Adversarial star/caterpillar tree
            if len(clusters) >= 2:
                h_edges = []
                hub = clusters[0][0]
                for c in clusters:
                    for x in c:
                        if x != hub:
                            h_edges.append((hub, x))
                run_f("Tree_both", h_edges, "full_star")
                # Double-star linking cluster[0][0] and cluster[1][0]
                h2 = clusters[1][0]
                ds_edges = [(hub, h2)]
                for idx_c, c in enumerate(clusters):
                    for x in c:
                        if x not in (hub, h2):
                            ds_edges.append((hub if idx_c % 2 == 0 else h2, x))
                run_f("Tree_both", ds_edges, "double_star")
                # Chain of stars per cluster
                cs_edges = []
                reps = [c[0] for c in clusters]
                for c in clusters:
                    for x in c[1:]:
                        cs_edges.append((c[0], x))
                for k in range(len(reps) - 1):
                    cs_edges.append((reps[k], reps[k + 1]))
                run_f("Tree_both", cs_edges, "cluster_star_chain")
            for _ in range(4):
                perm = deg2[:]
                rng.shuffle(perm)
                run_f("Tree_both", [(perm[rng.randrange(k)], perm[k]) for k in range(1, len(perm))], "rand_tree")

            # MaxDeg2_both: full cycle alternating clusters + disjoint triangles
            if len(flat) >= 4:
                run_f("MaxDeg2_both", [(flat[k], flat[(k + 1) % len(flat)]) for k in range(len(flat))], "full_cycle")
                # alternating cluster cycle
                interleaved = []
                max_len = max(len(c) for c in clusters)
                for pos in range(max_len):
                    for c in clusters:
                        if pos < len(c):
                            interleaved.append(c[pos])
                run_f("MaxDeg2_both", [(interleaved[k], interleaved[(k + 1) % len(interleaved)]) for k in range(len(interleaved))], "interleaved_cycle")

    elapsed = round(time.time() - t0, 2)
    out = {
        "elapsed_sec": elapsed,
        "small_count": len(small_graphs),
        "obs_count": len(obs_graphs),
        "f_target_count": len(f_targets),
        "sa_sign_best": sa_sign_best,
        "stats": dict(sorted(stats.items())),
        "failures": failures,
    }
    out_path = Path(r"E:\lunwen\arxiv-2007-06066\data\exp_phase2_adversarial.json")
    out_path.write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding="utf-8")

    print(f"Adversarial suite finished in {elapsed}s (S1={len(small_graphs)}, S2={len(obs_graphs)}, S3={len(f_targets)})")
    invs = sorted({k.rsplit("_", 1)[0] for k in stats})
    for inv in invs:
        t_c = stats.get(f"{inv}_tested", 0)
        p_c = stats.get(f"{inv}_pass", 0)
        f_c = stats.get(f"{inv}_fail", 0)
        print(f"  {inv:32s}: {p_c:5d}/{t_c:<5d} pass | fail={f_c}")
    if failures:
        print("FAILURES:")
        for inv, info in failures.items():
            print(f"  - {inv}: {info['graph']} (n={info['n']}, m={info['m']}, min_deg={info['min_deg']}, max_deg={info['max_deg']}) g42={info['glucose42_verified']} detail={info['detail']}")


if __name__ == "__main__":
    main()
