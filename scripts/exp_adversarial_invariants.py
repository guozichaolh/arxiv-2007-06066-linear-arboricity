import itertools
import json
import random
import sys
import time
from collections import Counter
from pathlib import Path

sys.path.insert(0, r"E:\lunwen\arxiv-2007-06066\scripts")
from exp_invariants import build_named_hard_graphs, degrees, random_2deg_delta4, test_deg3_nonlinked
from sat_2lf import IncrementalTwoLF, adj_list, is_2_degenerate, normalize_edges, solve_2lf


def make_odd_eulerian_glued(rng: random.Random, num_lobes: int):
    """
    Build a 2-degenerate Delta<=4 graph by gluing K_{2,3}+e / diamond / twin-C4 lobes
    at deg-2 vertices or cut-vertices, plus saturating edges.
    """
    # Start with K_{2,3} (no hub edge, hubs 0,1 deg 3, twins 2,3,4 deg 2)
    # Attach lobes at vertices of deg <= 2!
    edges = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    cur_n = 5
    deg = [3, 3, 2, 2, 2]
    # Add hub edge on first lobe or connect hubs across lobes
    for l in range(1, num_lobes):
        # Create a K_{2,3} lobe on cur_n..cur_n+4
        h0, h1 = cur_n, cur_n + 1
        t0, t1, t2 = cur_n + 2, cur_n + 3, cur_n + 4
        edges.extend([(h0, t0), (h0, t1), (h0, t2), (h1, t0), (h1, t1), (h1, t2)])
        deg.extend([3, 3, 2, 2, 2])
        cur_n += 5
        # Connect h0, h1 to available deg <= 3 vertices (preferring previous hubs or twins)
        cands = [v for v in range(cur_n - 5) if deg[v] < 4]
        if len(cands) >= 2:
            a, b = rng.sample(cands, 2)
            edges.extend([(a, h0), (b, h1)])
            deg[a] += 1
            deg[b] += 1
            deg[h0] += 1
            deg[h1] += 1
    # Close remaining deg-3 vertices with edges or twin pairs while preserving 2-degeneracy
    edge_set = set(normalize_edges(edges))
    for _ in range(cur_n * 2):
        cands = [v for v in range(cur_n) if deg[v] == 3]
        if len(cands) < 2:
            cands = [v for v in range(cur_n) if deg[v] < 4]
        if len(cands) < 2:
            break
        rng.shuffle(cands)
        added = False
        for i in range(len(cands)):
            for j in range(i + 1, len(cands)):
                a, b = cands[i], cands[j]
                e = (min(a, b), max(a, b))
                if e not in edge_set:
                    ne = list(edge_set) + [e]
                    if is_2_degenerate(cur_n, ne)[0]:
                        edge_set.add(e)
                        deg[a] += 1
                        deg[b] += 1
                        added = True
                        break
            if added:
                break
        if not added:
            break
    edges = sorted(edge_set)
    assert is_2_degenerate(cur_n, edges)[0]
    assert max(degrees(cur_n, edges)) <= 4
    return cur_n, edges


def main():
    t0 = time.time()
    rng = random.Random(99887766)

    corpus = build_named_hard_graphs()
    # Add lobe-glued graphs
    for lobes in [2, 3, 4, 5]:
        for k in range(30):
            n, e = make_odd_eulerian_glued(rng, lobes)
            corpus.append((f"lobe{lobes}_{k}", n, e))

    # Add tough random graphs on n=7..28
    for n in [7, 8, 9, 10, 11, 13, 15, 18, 22, 26]:
        for k in range(30):
            mode = ["dense", "twin_heavy", "eulerian_odd"][k % 3]
            cn, ce = random_2deg_delta4(rng, n, mode=mode)
            corpus.append((f"hard_{mode}_n{n}_{k}", cn, ce))

    # Also build maximal 2-degenerate graphs (2n-3 edges) on n=7,8,9,10 via Henneberg type I
    # Wait: in 2n-3 edges, Delta<=4 means almost all vertices have deg 3 or 4!
    # Wait: sum deg = 4n - 6, so avg deg = 4 - 6/n! For n>=7, min_deg=2 leaves almost ALL other vertices deg 4!
    for n in [7, 8, 9, 10, 11, 12]:
        for k in range(40):
            # Start with K3: (0,1),(1,2),(0,2)
            edges = [(0, 1), (0, 2), (1, 2)]
            deg = [2, 2, 2]
            for v in range(3, n):
                cands = [u for u in range(v) if deg[u] < 4]
                if len(cands) < 2:
                    break
                # Prioritize vertices with deg 3 first, then deg 2!
                cands.sort(key=lambda u: (-deg[u], rng.random()))
                u, w = cands[0], cands[1]
                edges.extend([(u, v), (w, v)])
                deg[u] += 1
                deg[w] += 1
                deg.append(2)
            if len(deg) == n:
                corpus.append((f"max2deg_n{n}_{k}", n, normalize_edges(edges)))

    print(f"Adversarial corpus size: {len(corpus)}")

    stats = Counter()
    failures = {}

    def record_fail(inv_name, gname, n, edges, detail):
        stats[f"{inv_name}_fail"] += 1
        prev = failures.get(inv_name)
        if prev is None or n < prev["n"] or (n == prev["n"] and len(edges) < len(prev["edges"])):
            failures[inv_name] = {
                "graph": gname,
                "n": n,
                "m": len(edges),
                "edges": edges,
                "detail": detail,
            }

    for gidx, (gname, n, edges) in enumerate(corpus):
        deg = degrees(n, edges)
        adj = adj_list(n, edges)
        deg2 = [v for v in range(n) if deg[v] == 2]
        deg3 = [v for v in range(n) if deg[v] == 3]

        with IncrementalTwoLF(n, edges) as S:
            # 0. Plain check
            stats["plain_tested"] += 1
            sat0, _ = S.solve()
            if not sat0:
                record_fail("PLAIN_COUNTEREXAMPLE", gname, n, edges, "UNSAT!")
                print("!!! COUNTEREXAMPLE FOUND !!!", gname, n, edges)
                break
            stats["plain_pass"] += 1

            # 1. ALL deg-2 vertices bichromatic simultaneously (sanity check: K_{2,3}+e should fail this!)
            if deg2:
                act_all = S._new_var()
                for u in deg2:
                    S.add_bichrom_deg2_clause(u, act_var=act_all)
                stats["all_deg2_bichrom_tested"] += 1
                ok, _ = S.solve(assumptions=[act_all])
                if not ok:
                    record_fail("all_deg2_bichrom", gname, n, edges, {"deg2": deg2})
                else:
                    stats["all_deg2_bichrom_pass"] += 1

            # 2. ALL EXCEPT ONE deg-2 vertex bichromatic (test each v in deg2 as allowed mono)
            if len(deg2) >= 3 and len(deg2) <= 10:
                acts_u = {}
                for u in deg2:
                    a = S._new_var()
                    S.add_bichrom_deg2_clause(u, act_var=a)
                    acts_u[u] = a
                for skip in deg2:
                    stats["all_but_one_deg2_bichrom_tested"] += 1
                    assump = [acts_u[u] for u in deg2 if u != skip]
                    ok, _ = S.solve(assumptions=assump)
                    if not ok:
                        record_fail("all_but_one_deg2_bichrom", gname, n, edges, {"skip": skip, "deg2": deg2})
                    else:
                        stats["all_but_one_deg2_bichrom_pass"] += 1

            # 3. I_2_both (all pairs of deg2 vertices BOTH bichromatic)
            if len(deg2) >= 2:
                pairs2 = list(itertools.combinations(deg2, 2))
                if len(pairs2) > 25:
                    pairs2 = rng.sample(pairs2, 25)
                for u, v in pairs2:
                    act = S._new_var()
                    S.add_bichrom_deg2_clause(u, act_var=act)
                    S.add_bichrom_deg2_clause(v, act_var=act)
                    stats["I_2_both_tested"] += 1
                    ok, _ = S.solve(assumptions=[act])
                    if not ok:
                        record_fail("I_2_both", gname, n, edges, {"pair": [u, v]})
                    else:
                        stats["I_2_both_pass"] += 1

            # 4. I_3_all (triples of deg2 vertices ALL 3 bichromatic)
            if len(deg2) >= 3:
                triples3 = list(itertools.combinations(deg2, 3))
                if len(triples3) > 20:
                    triples3 = rng.sample(triples3, 20)
                for u, v, w in triples3:
                    act = S._new_var()
                    S.add_bichrom_deg2_clause(u, act_var=act)
                    S.add_bichrom_deg2_clause(v, act_var=act)
                    S.add_bichrom_deg2_clause(w, act_var=act)
                    stats["I_3_all_tested"] += 1
                    ok, _ = S.solve(assumptions=[act])
                    if not ok:
                        record_fail("I_3_all", gname, n, edges, {"triple": [u, v, w]})
                    else:
                        stats["I_3_all_pass"] += 1

            # 5. Stress test I_signed_matching (opp, both, mixed, same) + P3 + C3
            if len(deg2) >= 2:
                for trial in range(min(10, len(deg2) * 2)):
                    perm = deg2[:]
                    rng.shuffle(perm)
                    matching = [(perm[2 * i], perm[2 * i + 1]) for i in range(len(perm) // 2)]
                    for mode in ("same", "opp", "both", "mixed"):
                        act = S._new_var()
                        assigned = []
                        for a, b in matching:
                            m_use = rng.choice(["same", "opp"]) if mode == "mixed" else mode
                            S.add_pair_forbid(a, b, m_use, act)
                            assigned.append([a, b, m_use])
                        key = f"I_signed_matching_{mode}"
                        stats[key + "_tested"] += 1
                        ok, _ = S.solve(assumptions=[act])
                        if not ok:
                            record_fail(key, gname, n, edges, {"matching": assigned})
                        else:
                            stats[key + "_pass"] += 1

            # 6. Stress test ALL deg2 vertices in ONE global P3/path/cycle or star!
            # What if we test a STAR of 'both' constraints on deg2: one center c forbidden from being mono together with ANY other deg2?
            # Wait: that's trivially satisfiable if c is bichromatic! Wait: what if we pick TWO centers or a P3 of 'both'?
            # Better: test a 2-regular cycle or maximal path on ALL deg2 vertices with 'both' (forbids any two consecutive deg2 on cycle from both being mono)
            if len(deg2) >= 3:
                act_cyc = S._new_var()
                for idx in range(len(deg2)):
                    a, b = deg2[idx], deg2[(idx + 1) % len(deg2)]
                    if idx < len(deg2) - 1 or len(deg2) >= 3:
                        S.add_pair_forbid(a, b, "both", act_cyc)
                stats["cycle_all_deg2_both_tested"] += 1
                ok, _ = S.solve(assumptions=[act_cyc])
                if not ok:
                    record_fail("cycle_all_deg2_both", gname, n, edges, {"deg2": deg2})
                else:
                    stats["cycle_all_deg2_both_pass"] += 1

                # Also test CLIQUE of 'same' on ALL deg2 vertices (at most 1 mono Red and at most 1 mono Blue!)
                act_clq = S._new_var()
                for a, b in itertools.combinations(deg2, 2):
                    S.add_pair_forbid(a, b, "same", act_clq)
                stats["clique_all_deg2_same_tested"] += 1
                ok, _ = S.solve(assumptions=[act_clq])
                if not ok:
                    record_fail("clique_all_deg2_same", gname, n, edges, {"deg2": deg2})
                else:
                    stats["clique_all_deg2_same_pass"] += 1

                # And CLIQUE of 'both' on ALL deg2 vertices (at most ONE deg2 vertex monochromatic total!)
                act_clq_both = S._new_var()
                for a, b in itertools.combinations(deg2, 2):
                    S.add_pair_forbid(a, b, "both", act_clq_both)
                stats["clique_all_deg2_both_tested"] += 1
                ok, _ = S.solve(assumptions=[act_clq_both])
                if not ok:
                    record_fail("clique_all_deg2_both", gname, n, edges, {"deg2": deg2})
                else:
                    stats["clique_all_deg2_both_pass"] += 1

                # And CLIQUE of 'opp' on ALL deg2 vertices (all mono deg2 vertices must have SAME color!)
                act_clq_opp = S._new_var()
                for a, b in itertools.combinations(deg2, 2):
                    S.add_pair_forbid(a, b, "opp", act_clq_opp)
                stats["clique_all_deg2_opp_tested"] += 1
                ok, _ = S.solve(assumptions=[act_clq_opp])
                if not ok:
                    record_fail("clique_all_deg2_opp", gname, n, edges, {"deg2": deg2})
                else:
                    stats["clique_all_deg2_opp_pass"] += 1

        # 7. deg3 nonlinked pair & matching on n<=16
        if len(deg3) >= 2 and n <= 16 and gidx < 300:
            pairs3 = list(itertools.combinations(deg3, 2))
            if len(pairs3) > 6:
                pairs3 = rng.sample(pairs3, 6)
            for a, b in pairs3:
                stats["I_deg3_nonlinked_pair_tested"] += 1
                ok, _ = test_deg3_nonlinked(n, edges, [(a, b)])
                if not ok:
                    record_fail("I_deg3_nonlinked_pair", gname, n, edges, {"pair": [a, b]})
                else:
                    stats["I_deg3_nonlinked_pair_pass"] += 1

    elapsed = time.time() - t0
    out = {
        "elapsed_sec": round(elapsed, 2),
        "corpus_size": len(corpus),
        "stats": dict(sorted(stats.items())),
        "smallest_failures": failures,
    }
    out_path = Path(r"E:\lunwen\arxiv-2007-06066\data\exp_adversarial_invariants.json")
    out_path.write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding="utf-8")

    print(f"\nAdversarial sweep done in {elapsed:.2f}s. Saved to {out_path}")
    invs = sorted({k.rsplit("_", 1)[0] for k in stats})
    for inv in invs:
        t = stats.get(f"{inv}_tested", 0)
        p = stats.get(f"{inv}_pass", 0)
        fl = stats.get(f"{inv}_fail", 0)
        fail_str = ""
        if inv in failures:
            f0 = failures[inv]
            fail_str = f" | SMALLEST FAIL: {f0['graph']} (n={f0['n']}, m={f0['m']}) detail={f0['detail']}"
        print(f"  {inv:34s}: {p}/{t} passed ({fl} failed){fail_str}")


if __name__ == "__main__":
    main()
