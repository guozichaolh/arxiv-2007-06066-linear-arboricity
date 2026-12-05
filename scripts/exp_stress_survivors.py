import itertools
import json
import random
import sys
import time
from collections import Counter
from pathlib import Path

sys.path.insert(0, r"E:\lunwen\arxiv-2007-06066\scripts")
from exp_invariants import degrees, random_2deg_delta4
from exp_invariants_deep import make_g15
from sat_2lf import IncrementalTwoLF, is_2_degenerate, normalize_edges


def make_g7():
    """K_{2,3}+e (0,1 hubs, 2,3,4 twins) + Twin-C4 (5,6 attached to twins 2,3)."""
    edges = [
        (0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4),
        (2, 5), (2, 6), (3, 5), (3, 6),
    ]
    return 7, normalize_edges(edges)


def build_stress_corpus(rng: random.Random):
    corpus = []

    # 1. G7 and networks of 2, 3, 4 copies of G7 (attaching via deg-2 vertices 4, 5, 6)
    g7_n, g7_e = make_g7()
    corpus.append(("G7", g7_n, g7_e))

    for k_copies in [2, 3, 4]:
        for t in range(10):
            es = []
            for c in range(k_copies):
                off = c * 7
                es.extend([(a + off, b + off) for a, b in g7_e])
            # Attach copies via their deg-2 vertices (4, 5, 6) in cycles / triangles / stars / chains
            if t % 3 == 0:
                for c in range(k_copies):
                    nc = (c + 1) % k_copies
                    es.append((4 + 7 * c, 5 + 7 * nc))
                    if k_copies >= 3:
                        es.append((6 + 7 * c, 6 + 7 * ((c + 1) % k_copies)))
                nn = 7 * k_copies
            elif t % 3 == 1:
                # Attach via a central K_{2,3}+e or Twin-C4 on 7*k_copies..
                nn = 7 * k_copies
                for c in range(k_copies):
                    es.append((4 + 7 * c, nn))
                nn += 1
            else:
                # Attach a Twin-C4 across pairs of deg-2 vertices from different G7s
                nn = 7 * k_copies
                for c in range(k_copies - 1):
                    a, b = 5 + 7 * c, 6 + 7 * (c + 1)
                    x, y = nn, nn + 1
                    es.extend([(x, a), (x, b), (y, a), (y, b)])
                    nn += 2
            es = normalize_edges(es)
            if is_2_degenerate(nn, es)[0] and max(degrees(nn, es)) <= 4:
                corpus.append((f"G7net_k{k_copies}_{t}", nn, es))

    # 2. G15 + Twin-C4s attached to 1, 2, or 3 pairs of deg-2 vertices!
    g15_n, g15_e = make_g15()
    deg2_g15 = [2, 3, 7, 8, 12, 13]
    for num_tc4 in [1, 2, 3]:
        for t in range(15):
            es = list(g15_e)
            nn = g15_n
            pool = deg2_g15[:]
            rng.shuffle(pool)
            for j in range(num_tc4):
                u, w = pool[2 * j], pool[2 * j + 1]
                a, b = nn, nn + 1
                es.extend([(a, u), (a, w), (b, u), (b, w)])
                nn += 2
            es = normalize_edges(es)
            if is_2_degenerate(nn, es)[0] and max(degrees(nn, es)) <= 4:
                corpus.append((f"G15_tc4_{num_tc4}_{t}", nn, es))

    # 3. 2xG15 and 3xG15 with Twin-C4s and extra edges
    for t in range(25):
        es = list(g15_e) + [(a + 15, b + 15) for a, b in g15_e]
        nn = 30
        d2a = [2, 3, 7, 8, 12, 13]
        d2b = [17, 18, 22, 23, 27, 28]
        # Connect 1 or 2 Twin-C4s across A and B, plus optional edge
        for _ in range(rng.choice([1, 2])):
            u = rng.choice(d2a)
            w = rng.choice(d2b)
            d2a.remove(u)
            d2b.remove(w)
            es.extend([(nn, u), (nn, w), (nn + 1, u), (nn + 1, w)])
            nn += 2
        if rng.random() < 0.6 and d2a and d2b:
            es.append((rng.choice(d2a), rng.choice(d2b)))
        es = normalize_edges(es)
        if is_2_degenerate(nn, es)[0] and max(degrees(nn, es)) <= 4:
            corpus.append((f"2xG15_tc4_{t}", nn, es))

    # 4. Dense saturated 2-deg Delta<=4 graphs with few deg-2 vertices (n=8..22)
    for n in [8, 9, 10, 12, 14, 16, 20]:
        for t in range(25):
            gn, ge = random_2deg_delta4(rng, n, mode="twin_heavy" if t % 2 == 0 else "eulerian_odd")
            # Try adding Twin-C4s to reduce deg-2 count if many deg-2 vertices
            deg = degrees(gn, ge)
            d2 = [v for v in range(gn) if deg[v] == 2]
            if len(d2) >= 4 and rng.random() < 0.5:
                u, w = rng.sample(d2, 2)
                ge = normalize_edges(ge + [(gn, u), (gn, w), (gn + 1, u), (gn + 1, w)])
                gn += 2
            if is_2_degenerate(gn, ge)[0] and max(degrees(gn, ge)) <= 4:
                corpus.append((f"sat_n{gn}_{t}", gn, ge))

    # 5. Fixed-n SA evolution at n in [10, 14, 18] minimizing solution count for I_1_plus_matching / NoBlueMono
    def fixed_n_sa(n_target: int, target_mode: str, trials=40):
        cur_n, cur_e = random_2deg_delta4(rng, n_target, mode="twin_heavy")
        best_n, best_e = cur_n, cur_e
        best_sc = 999

        def score_g(n, edges):
            deg = degrees(n, edges)
            d2 = [v for v in range(n) if deg[v] == 2]
            if len(d2) < 3:
                return 999
            with IncrementalTwoLF(n, edges) as S:
                if not S.solve()[0]:
                    return -1
                if target_mode == "NoBlueMono":
                    act = S._new_var()
                    for a, b in itertools.combinations(d2, 2):
                        S.add_pair_forbid(a, b, "opp", act)
                    # count up to 16
                    g = S._new_var()
                    c = 0
                    while c < 16:
                        ok, col = S.solve(assumptions=[act, g])
                        if not ok:
                            break
                        c += 1
                        S.solver.add_clause([-g] + [-(i + 1) if col[i] == 0 else (i + 1) for i in range(S.m)])
                    S.solver.add_clause([-g])
                    return c
                else:
                    min_c = 999
                    for _ in range(4):
                        perm = d2[:]
                        rng.shuffle(perm)
                        b1 = perm[0]
                        rem = perm[1:]
                        act = S._new_var()
                        S.add_bichrom_deg2_clause(b1, act_var=act)
                        for i in range(len(rem) // 2):
                            S.add_pair_forbid(rem[2 * i], rem[2 * i + 1], "both", act)
                        g = S._new_var()
                        c = 0
                        while c < 16:
                            ok, col = S.solve(assumptions=[act, g])
                            if not ok:
                                break
                            c += 1
                            S.solver.add_clause([-g] + [-(i + 1) if col[i] == 0 else (i + 1) for i in range(S.m)])
                        S.solver.add_clause([-g])
                        min_c = min(min_c, c)
                        if min_c == 0:
                            return 0
                    return min_c

        cur_sc = score_g(cur_n, cur_e)
        best_sc = cur_sc
        for _ in range(trials):
            if best_sc <= 0:
                break
            ne = list(cur_e)
            # Fixed-n edge swap preserving min_deg>=2, max_deg<=4, 2-deg
            for _ in range(15):
                if len(ne) <= cur_n:
                    break
                cand = list(ne)
                cand.pop(rng.randrange(len(cand)))
                d = degrees(cur_n, cand)
                cands = [v for v in range(cur_n) if d[v] < 4]
                if len(cands) >= 2:
                    a, b = rng.sample(cands, 2)
                    e = (min(a, b), max(a, b))
                    if e not in cand:
                        cand.append(e)
                        cand = normalize_edges(cand)
                        d2 = degrees(cur_n, cand)
                        if min(d2) >= 2 and max(d2) <= 4 and is_2_degenerate(cur_n, cand)[0]:
                            sc = score_g(cur_n, cand)
                            if sc <= cur_sc or rng.random() < 0.15:
                                cur_e, cur_sc = cand, sc
                            if sc < best_sc:
                                best_sc, best_e = sc, cand
                            break
        return best_n, best_e

    for nt in [10, 14, 18]:
        for tm in ["NoBlueMono", "I1_match"]:
            bn, be = fixed_n_sa(nt, tm, trials=35)
            corpus.append((f"SA_n{nt}_{tm}", bn, be))

    return corpus


def main():
    t0 = time.time()
    rng = random.Random(2026120588)
    corpus = build_stress_corpus(rng)
    print(f"Stress corpus size: {len(corpus)}")

    stats = Counter()
    failures = {}

    def rec(inv, gname, n, edges, detail):
        stats[f"{inv}_fail"] += 1
        prev = failures.get(inv)
        if prev is None or n < prev["n"] or (n == prev["n"] and len(edges) < len(prev["edges"])):
            failures[inv] = {"graph": gname, "n": n, "m": len(edges), "edges": edges, "detail": detail}

    for gname, n, edges in corpus:
        deg = degrees(n, edges)
        deg2 = [v for v in range(n) if deg[v] == 2]

        with IncrementalTwoLF(n, edges) as S:
            stats["plain_tested"] += 1
            if not S.solve()[0]:
                rec("PLAIN_COUNTEREXAMPLE", gname, n, edges, "UNSAT!")
                print("!!! PLAIN COUNTEREXAMPLE FOUND !!!", gname, n, edges)
                break
            stats["plain_pass"] += 1

            # 1. I_1
            for u in deg2:
                act = S._new_var()
                S.add_bichrom_deg2_clause(u, act_var=act)
                stats["I_1_tested"] += 1
                if not S.solve(assumptions=[act])[0]:
                    rec("I_1", gname, n, edges, {"u": u})
                else:
                    stats["I_1_pass"] += 1

            # 2. I_2_both
            if len(deg2) >= 2:
                p2 = list(itertools.combinations(deg2, 2))
                if len(p2) > 25:
                    p2 = rng.sample(p2, 25)
                for a, b in p2:
                    act = S._new_var()
                    S.add_bichrom_deg2_clause(a, act_var=act)
                    S.add_bichrom_deg2_clause(b, act_var=act)
                    stats["I_2_both_tested"] += 1
                    if not S.solve(assumptions=[act])[0]:
                        rec("I_2_both", gname, n, edges, {"pair": [a, b]})
                    else:
                        stats["I_2_both_pass"] += 1

            # 3. NoBlueMono (clique_opp)
            if len(deg2) >= 2:
                act = S._new_var()
                for a, b in itertools.combinations(deg2, 2):
                    S.add_pair_forbid(a, b, "opp", act)
                stats["NoBlueMono_tested"] += 1
                if not S.solve(assumptions=[act])[0]:
                    rec("NoBlueMono", gname, n, edges, {"deg2": deg2})
                else:
                    stats["NoBlueMono_pass"] += 1

            # 4. I_1 + signed matching on remaining deg2 (both, same, opp, mixed)
            if len(deg2) >= 3:
                for trial in range(min(12, len(deg2) * 2)):
                    perm = deg2[:]
                    rng.shuffle(perm)
                    b1 = perm[0]
                    rem = perm[1:]
                    pairs = [(rem[2 * i], rem[2 * i + 1]) for i in range(len(rem) // 2)]
                    for mode in ("both", "same", "opp", "mixed"):
                        act = S._new_var()
                        S.add_bichrom_deg2_clause(b1, act_var=act)
                        ass = []
                        for a, b in pairs:
                            mu = rng.choice(["same", "opp"]) if mode == "mixed" else mode
                            S.add_pair_forbid(a, b, mu, act)
                            ass.append([a, b, mu])
                        key = f"I_1_plus_matching_{mode}"
                        stats[key + "_tested"] += 1
                        if not S.solve(assumptions=[act])[0]:
                            rec(key, gname, n, edges, {"b1": b1, "matching": ass})
                        else:
                            stats[key + "_pass"] += 1

            # 5. I_2 + signed matching on remaining deg2 (both, same, opp, mixed)
            if len(deg2) >= 4:
                for trial in range(min(12, len(deg2) * 2)):
                    perm = deg2[:]
                    rng.shuffle(perm)
                    b1, b2 = perm[0], perm[1]
                    rem = perm[2:]
                    pairs = [(rem[2 * i], rem[2 * i + 1]) for i in range(len(rem) // 2)]
                    for mode in ("both", "same", "opp", "mixed"):
                        act = S._new_var()
                        S.add_bichrom_deg2_clause(b1, act_var=act)
                        S.add_bichrom_deg2_clause(b2, act_var=act)
                        ass = []
                        for a, b in pairs:
                            mu = rng.choice(["same", "opp"]) if mode == "mixed" else mode
                            S.add_pair_forbid(a, b, mu, act)
                            ass.append([a, b, mu])
                        key = f"I_2_plus_matching_{mode}"
                        stats[key + "_tested"] += 1
                        if not S.solve(assumptions=[act])[0]:
                            rec(key, gname, n, edges, {"b": [b1, b2], "matching": ass})
                        else:
                            stats[key + "_pass"] += 1

            # 6. Max-degree-2 constraint graph on ALL deg2 vertices: disjoint C3s/cycles & paths
            if len(deg2) >= 3:
                for trial in range(8):
                    perm = deg2[:]
                    rng.shuffle(perm)
                    # Partition into chunks of 3 (triangles) + remaining cycle/path
                    edges_c = []
                    idx = 0
                    while idx + 3 <= len(perm):
                        x, y, z = perm[idx], perm[idx + 1], perm[idx + 2]
                        edges_c.extend([(x, y), (y, z), (z, x)])
                        idx += 3
                    if len(perm) - idx == 2:
                        edges_c.append((perm[idx], perm[idx + 1]))
                    for mode in ("both", "mixed", "same", "opp"):
                        act = S._new_var()
                        ass = []
                        for a, b in edges_c:
                            mu = rng.choice(["same", "opp"]) if mode == "mixed" else mode
                            S.add_pair_forbid(a, b, mu, act)
                            ass.append([a, b, mu])
                        key = f"I_maxdeg2_C3s_{mode}"
                        stats[key + "_tested"] += 1
                        if not S.solve(assumptions=[act])[0]:
                            rec(key, gname, n, edges, {"constraints": ass})
                        else:
                            stats[key + "_pass"] += 1

    elapsed = time.time() - t0
    out = {
        "elapsed_sec": round(elapsed, 2),
        "corpus_size": len(corpus),
        "stats": dict(sorted(stats.items())),
        "smallest_failures": failures,
    }
    out_path = Path(r"E:\lunwen\arxiv-2007-06066\data\exp_stress_survivors.json")
    out_path.write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding="utf-8")

    print(f"\nStress test completed in {elapsed:.2f}s. Saved to {out_path}")
    invs = sorted({k.rsplit("_", 1)[0] for k in stats})
    for inv in invs:
        t = stats.get(f"{inv}_tested", 0)
        p = stats.get(f"{inv}_pass", 0)
        fl = stats.get(f"{inv}_fail", 0)
        fstr = ""
        if inv in failures:
            f0 = failures[inv]
            fstr = f" | SMALLEST FAIL: {f0['graph']} (n={f0['n']}, m={f0['m']}) detail={f0['detail']}"
        print(f"  {inv:28s}: {p}/{t} passed ({fl} failed){fstr}")


if __name__ == "__main__":
    main()
