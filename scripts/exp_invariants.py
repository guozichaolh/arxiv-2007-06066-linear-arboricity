import itertools
import json
import random
import sys
import time
from collections import Counter, deque
from pathlib import Path

sys.path.insert(0, r"E:\lunwen\arxiv-2007-06066\scripts")
from sat_2lf import IncrementalTwoLF, adj_list, is_2_degenerate, normalize_edges, solve_2lf, verify_2lf


def degrees(n, edges):
    d = [0] * n
    for u, v in edges:
        d[u] += 1
        d[v] += 1
    return d


def random_2deg_delta4(rng: random.Random, n: int, mode: str = "dense"):
    """
    Generate a connected 2-degenerate graph with Delta <= 4 and min_deg >= 2 (where possible).
    Modes:
      - 'dense': start with K4 or K_{2,3}+e, iteratively attach deg-2 vertices to pairs with deg <= 3.
      - 'twin_heavy': frequently insert twin-C4 gadgets and K_{2,3} lobes.
      - 'sparse': mix attaching deg-2 and deg-1 vertices, then peel deg-1 or close them.
      - 'eulerian_odd': target many deg-4 and deg-2 vertices + odd number of deg-3/1 or odd cuts.
    """
    if n <= 4:
        if n == 3:
            return 3, [(0, 1), (1, 2), (0, 2)]
        return 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]

    seed_choice = rng.random()
    if seed_choice < 0.45:
        # K_{2,3} + hub edge (5 vertices, degs: 4,4,2,2,2)
        cur_n = 5
        edges = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    elif seed_choice < 0.8:
        # Diamond K4 - e (4 vertices, degs: 3,3,2,2 -> 2-degenerate)
        cur_n = 4
        edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
    else:
        # C4
        cur_n = 4
        edges = [(0, 1), (1, 2), (2, 3), (3, 0)]

    deg = degrees(cur_n, edges)
    edge_set = set(edges)

    while cur_n < n:
        cands = [v for v in range(cur_n) if deg[v] < 4]
        if mode == "twin_heavy" and cur_n + 2 <= n and rng.random() < 0.45:
            # Find two non-adjacent (or adjacent) vertices of deg <= 2 to form a twin C4!
            low2 = [v for v in range(cur_n) if deg[v] <= 2]
            if len(low2) >= 2:
                u, w = rng.sample(low2, 2)
                a, b = cur_n, cur_n + 1
                edges.extend([(a, u), (a, w), (b, u), (b, w)])
                edge_set.update([(min(a, u), max(a, u)), (min(a, w), max(a, w)),
                                 (min(b, u), max(b, u)), (min(b, w), max(b, w))])
                deg.extend([2, 2])
                deg[u] += 2
                deg[w] += 2
                cur_n += 2
                continue
        if len(cands) >= 2:
            # Bias toward higher-deg candidates so we create hubs of deg 4!
            if mode in ("dense", "twin_heavy", "eulerian_odd") and rng.random() < 0.7:
                cands_sorted = sorted(cands, key=lambda v: (-deg[v], rng.random()))
                u = cands_sorted[0]
                pool = [v for v in cands_sorted[1:] if v != u]
                w = pool[0] if rng.random() < 0.6 else rng.choice(pool)
            else:
                u, w = rng.sample(cands, 2)
            v_new = cur_n
            edges.append((u, v_new))
            edges.append((w, v_new))
            edge_set.add((u, v_new))
            edge_set.add((w, v_new))
            deg.append(2)
            deg[u] += 1
            deg[w] += 1
            cur_n += 1
        elif len(cands) == 1 and mode == "sparse":
            u = cands[0]
            v_new = cur_n
            edges.append((u, v_new))
            edge_set.add((u, v_new))
            deg.append(1)
            deg[u] += 1
            cur_n += 1
        else:
            # Subdivide an edge? Wait: subdividing an edge keeps Delta<=4 and 2-degeneracy!
            e_idx = rng.randrange(len(edges))
            a, b = edges.pop(e_idx)
            edge_set.discard((min(a, b), max(a, b)))
            v_new = cur_n
            edges.append((min(a, v_new), max(a, v_new)))
            edges.append((min(b, v_new), max(b, v_new)))
            edge_set.add((min(a, v_new), max(a, v_new)))
            edge_set.add((min(b, v_new), max(b, v_new)))
            deg.append(2)
            cur_n += 1

    # Optionally saturate deg-1 or low-deg non-adjacent pairs while keeping 2-degeneracy
    if mode in ("dense", "eulerian_odd"):
        for _ in range(n):
            low = [v for v in range(cur_n) if deg[v] < 4]
            if len(low) < 2:
                break
            rng.shuffle(low)
            added = False
            for i in range(min(len(low), 6)):
                for j in range(i + 1, min(len(low), 8)):
                    a, b = low[i], low[j]
                    e = (a, b) if a < b else (b, a)
                    if e not in edge_set:
                        cand_edges = edges + [e]
                        ok, _ = is_2_degenerate(cur_n, cand_edges)
                        if ok:
                            edges = cand_edges
                            edge_set.add(e)
                            deg[a] += 1
                            deg[b] += 1
                            added = True
                            break
                if added:
                    break
            if not added:
                break

    edges = normalize_edges(edges)
    ok, _ = is_2_degenerate(cur_n, edges)
    assert ok
    assert max(degrees(cur_n, edges)) <= 4
    return cur_n, edges


def build_named_hard_graphs():
    """Known tough benchmark graphs from literature/notes + twin-C4 & K_{2,3} compositions."""
    graphs = []
    # 1. hkvst 8-vertex flexible-rescue failure
    g_hkvst8 = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 6), (3, 7), (5, 6), (5, 7)]
    graphs.append(("hkvst_8", 8, normalize_edges(g_hkvst8)))

    # 2. K_{2,3}+e
    g_k23e = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    graphs.append(("k23e", 5, normalize_edges(g_k23e)))

    # 3. 7fff-zip G?rfeg (n=8) - decode graph6 "G?rfeg"
    def decode_g6(s):
        vals = [ord(c) - 63 for c in s]
        n = vals[0]
        bits = []
        for v in vals[1:]:
            for b in range(5, -1, -1):
                bits.append((v >> b) & 1)
        edges = []
        k = 0
        for j in range(1, n):
            for i in range(j):
                if bits[k]:
                    edges.append((i, j))
                k += 1
        return n, edges

    for g6 in ["G?rfeg", "I?Bed`gx?", "I?BcrbgZ?"]:
        try:
            n_g, e_g = decode_g6(g6)
            if is_2_degenerate(n_g, e_g)[0] and max(degrees(n_g, e_g)) <= 4:
                graphs.append((f"g6_{g6}", n_g, normalize_edges(e_g)))
        except Exception:
            pass

    # 4. Twin-C4 expanded K5 (20v, 30e)
    twin_k5 = []
    for i in range(5):
        a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        twin_k5.extend([(a, c), (a, d), (b, c), (b, d)])
    for i in range(5):
        for j in range(i + 1, 5):
            hi = 4 * i if ((j - i) % 5 in (1, 2)) else 4 * i + 1
            hj = 4 * j if ((i - j) % 5 in (1, 2)) else 4 * j + 1
            twin_k5.append((hi, hj))
    graphs.append(("twinC4_K5", 20, normalize_edges(twin_k5)))

    # 5. Twin-C4 chain & 4-copies of K_{2,3}+e linked into a ring of 4 lobes
    # Each lobe i in 0..3: hubs 5i, 5i+1 (deg 3 inside + 1 external = 4?), wait K_{2,3}+e has hubs at deg 4!
    # Take K_{2,3} (no hub edge): hubs 5i, 5i+1 have deg 3 inside, twins 5i+2,5i+3,5i+4 have deg 2.
    # Link 5i to 5((i+1)%4)+1 -> 4-regular at hubs! Still 2-degenerate because twins peel first, then hubs!
    k23_ring = []
    for i in range(4):
        h0, h1 = 5 * i, 5 * i + 1
        for t in (5 * i + 2, 5 * i + 3, 5 * i + 4):
            k23_ring.extend([(h0, t), (h1, t)])
        nh1 = 5 * ((i + 1) % 4) + 1
        k23_ring.append((h0, nh1))
    graphs.append(("k23_ring4", 20, normalize_edges(k23_ring)))

    # 6. Take K4 or K5 or K_{3,3} or Petersen and replace EVERY edge by a K_{2,3} or twin-C4?
    # Better: take K5, subdivide 3 edges? No, K5 has 10 edges -> 4-regular.
    # Take K_{4,4} minus a matching (3-regular) or K_{4,4} (4-regular, 16 edges):
    # Replace 2 vertices of K5? Wait: replace 2 opposite vertices of K5 by twin-C4s?
    # Actually replace ALL vertices of K_{3,3}+... or replace vertices of any 4-regular graph on 6..10 vertices by twin-C4!
    # Let's build 4-regular circulant C_n(1, 2) for n=5, 6, 7, 8, 9 and expand vertices by twin-C4s!
    for cn in (5, 6, 7):
        edges_exp = []
        for i in range(cn):
            a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
            edges_exp.extend([(a, c), (a, d), (b, c), (b, d)])
        for i in range(cn):
            # step 1 connects hub a of i to hub a of (i+1) wait: deg 2 per hub
            edges_exp.append((4 * i, 4 * ((i + 1) % cn)))
            # step 2 connects hub b of i to hub b of (i+2)
            edges_exp.append((4 * i + 1, 4 * ((i + 2) % cn) + 1))
        graphs.append((f"twinC4_C{cn}_1_2", 4 * cn, normalize_edges(edges_exp)))

    return graphs


def test_deg3_nonlinked(n, edges, pairs):
    """Check if there is a 2-linear coloring where no (a,b) in pairs are endpoints of same mono path."""
    adj = adj_list(n, edges)
    with IncrementalTwoLF(n, edges) as S:
        def checker(colors):
            blocks = []
            for c in (0, 1):
                c_adj = [[] for _ in range(n)]
                for eidx, (u, v) in enumerate(edges):
                    if colors[eidx] == c:
                        c_adj[u].append((v, eidx))
                        c_adj[v].append((u, eidx))
                for a, b in pairs:
                    if len(c_adj[a]) == 1 and len(c_adj[b]) == 1:
                        # Trace path from a
                        cur = a
                        prev_e = -1
                        path_e = []
                        while True:
                            nxt = [x for x in c_adj[cur] if x[1] != prev_e]
                            if not nxt:
                                break
                            v, eidx = nxt[0]
                            path_e.append(eidx)
                            prev_e = eidx
                            cur = v
                        if cur == b:
                            # Block this path + opposite color on other edges at a, b
                            other_a = [eidx for _, eidx in adj[a] if eidx not in path_e]
                            other_b = [eidx for _, eidx in adj[b] if eidx not in path_e]
                            lit = lambda eidx, col: (eidx + 1) if col == 0 else -(eidx + 1)
                            cl = [-lit(eidx, c) for eidx in path_e] + [-lit(eidx, 1 - c) for eidx in set(other_a + other_b)]
                            blocks.append(cl)
            return blocks

        sat, col = S.solve(extra_checker=checker)
        return sat, col


def main():
    t0 = time.time()
    rng = random.Random(20261205)

    corpus = build_named_hard_graphs()
    for n in [6, 7, 8, 9, 10, 12, 14, 16, 20, 24]:
        for k in range(30):
            mode = ["dense", "twin_heavy", "eulerian_odd", "sparse"][k % 4]
            cn, ce = random_2deg_delta4(rng, n, mode=mode)
            corpus.append((f"rand_{mode}_n{n}_{k}", cn, ce))

    # Also add diverse 2-deg Delta<=4 min_deg>=2 graphs from exhaustive n=5, 6 (capped per degree-seq bucket to avoid 6! relabeling bloat)
    for n in (5, 6):
        all_pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        buckets = Counter()
        found = 0
        for mask in range(1 << len(all_pairs)):
            es = [all_pairs[i] for i in range(len(all_pairs)) if (mask >> i) & 1]
            if len(es) < n or len(es) > 2 * n - 3:
                continue
            ds = degrees(n, es)
            if min(ds) < 2 or max(ds) > 4:
                continue
            if 4 not in ds and 3 not in ds:
                continue
            bkey = (len(es), tuple(sorted(ds)))
            if buckets[bkey] >= 12:
                continue
            if is_2_degenerate(n, es)[0]:
                buckets[bkey] += 1
                corpus.append((f"exh_n{n}_{found}", n, es))
                found += 1

    print(f"Total corpus size: {len(corpus)} graphs")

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
            stats["plain_tested"] += 1
            sat_plain, _ = S.solve()
            if not sat_plain:
                record_fail("PLAIN_COUNTEREXAMPLE", gname, n, edges, "NO 2-linear coloring!")
                print("!!! COUNTEREXAMPLE TO MAIN FOUND !!!", gname, n, edges)
                break
            stats["plain_pass"] += 1

            # 1. I_1: every deg-2 vertex bichromatic
            for u in deg2:
                nbrs = [w for w, _ in adj[u]]
                subkey = "I_1_deg44" if (deg[nbrs[0]] == 4 and deg[nbrs[1]] == 4) else "I_1_le3"
                act = S._new_var()
                S.add_bichrom_deg2_clause(u, act_var=act)
                stats["I_1_tested"] += 1
                stats[subkey + "_tested"] += 1
                ok, _ = S.solve(assumptions=[act])
                if not ok:
                    record_fail("I_1", gname, n, edges, {"u": u, "nbrs": nbrs, "nbr_degs": [deg[nbrs[0]], deg[nbrs[1]]]})
                    record_fail(subkey, gname, n, edges, {"u": u, "nbrs": nbrs})
                else:
                    stats["I_1_pass"] += 1
                    stats[subkey + "_pass"] += 1

            # 2. I_2_both: every pair of deg-2 vertices BOTH bichromatic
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

            # 3. I_signed_matching: disjoint matchings on deg2 vertices
            if len(deg2) >= 2:
                for trial in range(min(12, max(2, len(deg2)))):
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

            # 4. I_deg2_constraint_graph: P3 (3 deg-2 vertices with 2 constraints sharing center)
            if len(deg2) >= 3:
                triples = list(itertools.permutations(deg2, 3))
                # deduplicate by (center, {a, b})
                seen_p3 = set()
                p3_list = []
                for a, c, b in triples:
                    k_p3 = (c, min(a, b), max(a, b))
                    if k_p3 not in seen_p3:
                        seen_p3.add(k_p3)
                        p3_list.append((a, c, b))
                if len(p3_list) > 20:
                    p3_list = rng.sample(p3_list, 20)
                for a, c, b in p3_list:
                    for m_key, m1, m2 in [
                        ("P3_same_same", "same", "same"),
                        ("P3_same_opp", "same", "opp"),
                        ("P3_opp_opp", "opp", "opp"),
                        ("P3_both_both", "both", "both"),
                    ]:
                        act = S._new_var()
                        S.add_pair_forbid(a, c, m1, act)
                        S.add_pair_forbid(c, b, m2, act)
                        stats[m_key + "_tested"] += 1
                        ok, _ = S.solve(assumptions=[act])
                        if not ok:
                            record_fail(m_key, gname, n, edges, {"p3": [a, c, b], "modes": [m1, m2]})
                        else:
                            stats[m_key + "_pass"] += 1

            # 4c. C3 on deg-2 vertices
            if len(deg2) >= 3:
                c3_list = list(itertools.combinations(deg2, 3))
                if len(c3_list) > 15:
                    c3_list = rng.sample(c3_list, 15)
                for a, b, c in c3_list:
                    for m_key, ms in [
                        ("C3_all_same", ("same", "same", "same")),
                        ("C3_all_both", ("both", "both", "both")),
                        ("C3_two_same_one_opp", ("same", "same", "opp")),
                    ]:
                        act = S._new_var()
                        S.add_pair_forbid(a, b, ms[0], act)
                        S.add_pair_forbid(b, c, ms[1], act)
                        S.add_pair_forbid(c, a, ms[2], act)
                        stats[m_key + "_tested"] += 1
                        ok, _ = S.solve(assumptions=[act])
                        if not ok:
                            record_fail(m_key, gname, n, edges, {"c3": [a, b, c], "modes": list(ms)})
                        else:
                            stats[m_key + "_pass"] += 1

            # 6. Precolor one edge of deg-2 u + forbid same-mono on another pair / matching
            if len(deg2) >= 3:
                u = rng.choice(deg2)
                rem = [v for v in deg2 if v != u]
                e0 = adj[u][0][1]
                act = S._new_var()
                # Force e0 red (e0+1) and force other deg2 pairs same-mono
                rng.shuffle(rem)
                pairs_rem = [(rem[2 * i], rem[2 * i + 1]) for i in range(len(rem) // 2)]
                for a, b in pairs_rem:
                    S.add_pair_forbid(a, b, "same", act)
                stats["I_precolor1_plus_same_matching_tested"] += 1
                ok, _ = S.solve(assumptions=[act, e0 + 1])
                if not ok:
                    record_fail("I_precolor1_plus_same_matching", gname, n, edges, {"u": u, "e0": edges[e0], "pairs": pairs_rem})
                else:
                    stats["I_precolor1_plus_same_matching_pass"] += 1

                # Also test u bichromatic + same-mono matching on rem
                act2 = S._new_var()
                S.add_bichrom_deg2_clause(u, act_var=act2)
                for a, b in pairs_rem:
                    S.add_pair_forbid(a, b, "same", act2)
                stats["I_bichrom_plus_same_matching_tested"] += 1
                ok2, _ = S.solve(assumptions=[act2])
                if not ok2:
                    record_fail("I_bichrom_plus_same_matching", gname, n, edges, {"u": u, "pairs": pairs_rem})
                else:
                    stats["I_bichrom_plus_same_matching_pass"] += 1

        # 5. I_deg3_nonlinked (only on subset of graphs up to n<=16 to stay fast)
        if len(deg3) >= 2 and n <= 16 and gidx < 250:
            pairs3 = list(itertools.combinations(deg3, 2))
            if len(pairs3) > 8:
                pairs3 = rng.sample(pairs3, 8)
            for a, b in pairs3:
                stats["I_deg3_nonlinked_pair_tested"] += 1
                ok, _ = test_deg3_nonlinked(n, edges, [(a, b)])
                if not ok:
                    record_fail("I_deg3_nonlinked_pair", gname, n, edges, {"pair": [a, b]})
                else:
                    stats["I_deg3_nonlinked_pair_pass"] += 1

            if len(deg3) >= 4:
                perm3 = deg3[:]
                rng.shuffle(perm3)
                m3 = [(perm3[2 * i], perm3[2 * i + 1]) for i in range(len(perm3) // 2)]
                stats["I_deg3_nonlinked_matching_tested"] += 1
                ok, _ = test_deg3_nonlinked(n, edges, m3)
                if not ok:
                    record_fail("I_deg3_nonlinked_matching", gname, n, edges, {"matching": m3})
                else:
                    stats["I_deg3_nonlinked_matching_pass"] += 1

    elapsed = time.time() - t0
    out = {
        "elapsed_sec": round(elapsed, 2),
        "corpus_size": len(corpus),
        "stats": dict(sorted(stats.items())),
        "smallest_failures": failures,
    }
    out_path = Path(r"E:\lunwen\arxiv-2007-06066\data\exp_invariants.json")
    out_path.write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding="utf-8")

    print(f"\nDone in {elapsed:.2f}s. Results saved to {out_path}")
    print("=== SUMMARY ===")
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
