import itertools
import json
import random
import sys
import time
from collections import Counter
from pathlib import Path

sys.path.insert(0, r"E:\lunwen\arxiv-2007-06066\scripts")
from exp_invariants import degrees, random_2deg_delta4
from sat_2lf import IncrementalTwoLF, adj_list, is_2_degenerate, normalize_edges, solve_2lf


def make_g15():
    """3 K_{2,3}+e lobes joined by a triangle on their 3rd twins w_0, w_1, w_2."""
    edges = []
    for i in range(3):
        h0, h1, u, v, w = 5 * i, 5 * i + 1, 5 * i + 2, 5 * i + 3, 5 * i + 4
        edges.extend([(h0, h1), (h0, u), (h1, u), (h0, v), (h1, v), (h0, w), (h1, w)])
    edges.extend([(4, 9), (9, 14), (4, 14)])
    return 15, normalize_edges(edges)


def make_connected_2g15():
    """Two G_15 joined by an edge between u_0 (2) and u'_0 (17)."""
    _, e1 = make_g15()
    e2 = [(a + 15, b + 15) for a, b in e1]
    return 30, normalize_edges(e1 + e2 + [(2, 17)])


def make_double_obstruction_test():
    """
    What if two G_15 copies share a cut-vertex or are linked at a deg-2 vertex via TWO edges,
    or we attach a 4th K_{2,3}+e lobe to u_0?
    Test several hand-crafted multi-lobe 2-degenerate Delta<=4 graphs!
    """
    out = []
    out.append(("G15", *make_g15()))
    out.append(("2xG15_bridge", *make_connected_2g15()))

    # 3xG15: connect u_0 of each G15 to a central deg-3 hub c (vertex 45)
    _, e1 = make_g15()
    es = []
    for k in range(3):
        es.extend([(a + 15 * k, b + 15 * k) for a, b in e1])
        es.append((2 + 15 * k, 45))
    out.append(("3xG15_star", 46, normalize_edges(es)))

    # 4xG15 joined to central C4 (4 verts): wait, attach u_0 of each to vertex 60..63 of C4!
    # Wait: in C4, each vertex has deg 2 + 1 = 3. What if we add two K_{2,3}+e on the C4?
    es4 = []
    for k in range(4):
        es4.extend([(a + 15 * k, b + 15 * k) for a, b in e1])
        es4.append((2 + 15 * k, 60 + k))
    es4.extend([(60, 61), (61, 62), (62, 63), (63, 60)])
    out.append(("4xG15_C4", 64, normalize_edges(es4)))

    # 4 lobes K_{2,3}+e on a K4-e core (60..63 with 5 edges -> two deg-3, two deg-2 -> attach 4 lobes!)
    # Wait: if we connect w_0..w_3 of 4 lobes to a 4-regular core? No, then core doesn't peel unless core is 2-deg!
    # Connect w_0..w_3 of 4 lobes via K4-e: w_0-w_1-w_2-w_3-w_0 + w_0-w_2! Still 2-degenerate!
    es_4l = []
    for i in range(4):
        h0, h1, u, v, w = 5 * i, 5 * i + 1, 5 * i + 2, 5 * i + 3, 5 * i + 4
        es_4l.extend([(h0, h1), (h0, u), (h1, u), (h0, v), (h1, v), (h0, w), (h1, w)])
    # w's are 4, 9, 14, 19. Give 4, 14 one more edge (4, 14)? No, they already have deg 2 inside lobe!
    # So on 4, 9, 14, 19 we can add a 2-regular graph (C4)!
    es_4l.extend([(4, 9), (9, 14), (14, 19), (19, 4)])
    out.append(("4lobe_C4", 20, normalize_edges(es_4l)))

    # What about connecting 4,9,14,19 as TWO triangles sharing edge (4, 14)? Wait: then 4, 14 would have deg 2+3=5 > 4!
    # What if we use TWO deg-3 vertices in a lobe (u_i and v_i)? No, then fewer deg-2.
    # What about attaching 4 K_{2,3}+e lobes to ONE twin-C4?!
    # Wait: a twin-C4 has 2 deg-2 vertices and 2 hubs (deg 2 internal).
    # Connect 4, 9 to hub A, and 14, 19 to hub B!
    es_tc4 = list(es_4l[:-4])  # remove C4
    # add twin-C4 on 20,21 (hubs) and 22,23 (twins)
    es_tc4.extend([(20, 22), (20, 23), (21, 22), (21, 23), (4, 20), (9, 20), (14, 21), (19, 21)])
    # Wait: 4, 9, 14, 19 now only have deg 3! Add edges (4, 9) and (14, 19)!
    es_tc4.extend([(4, 9), (14, 19)])
    out.append(("4lobe_twinC4_triangles", 24, normalize_edges(es_tc4)))

    return out


def check_graph_all_invs(gname, n, edges, rng, stats, failures):
    assert is_2_degenerate(n, edges)[0], f"{gname} not 2-deg!"
    deg = degrees(n, edges)
    assert max(deg) <= 4, f"{gname} max deg > 4!"
    deg2 = [v for v in range(n) if deg[v] == 2]

    def rec(inv, detail):
        stats[f"{inv}_fail"] += 1
        prev = failures.get(inv)
        if prev is None or n < prev["n"]:
            failures[inv] = {"graph": gname, "n": n, "m": len(edges), "edges": edges, "detail": detail}

    with IncrementalTwoLF(n, edges) as S:
        stats["plain_tested"] += 1
        ok, _ = S.solve()
        if not ok:
            rec("PLAIN_COUNTEREXAMPLE", "UNSAT")
            return False
        stats["plain_pass"] += 1

        if deg2:
            # I_1
            for u in deg2:
                act = S._new_var()
                S.add_bichrom_deg2_clause(u, act_var=act)
                stats["I_1_tested"] += 1
                if not S.solve(assumptions=[act])[0]:
                    rec("I_1", {"u": u})
                else:
                    stats["I_1_pass"] += 1

            # clique_all_deg2_both (at most 1 mono deg-2 in whole graph)
            if len(deg2) >= 2:
                act_cb = S._new_var()
                for a, b in itertools.combinations(deg2, 2):
                    S.add_pair_forbid(a, b, "both", act_cb)
                stats["clique_both_tested"] += 1
                if not S.solve(assumptions=[act_cb])[0]:
                    rec("clique_both", {"deg2": deg2})
                else:
                    stats["clique_both_pass"] += 1

                # clique_all_deg2_same
                act_cs = S._new_var()
                for a, b in itertools.combinations(deg2, 2):
                    S.add_pair_forbid(a, b, "same", act_cs)
                stats["clique_same_tested"] += 1
                if not S.solve(assumptions=[act_cs])[0]:
                    rec("clique_same", {"deg2": deg2})
                else:
                    stats["clique_same_pass"] += 1

                # clique_all_deg2_opp
                act_co = S._new_var()
                for a, b in itertools.combinations(deg2, 2):
                    S.add_pair_forbid(a, b, "opp", act_co)
                stats["clique_opp_tested"] += 1
                if not S.solve(assumptions=[act_co])[0]:
                    rec("clique_opp", {"deg2": deg2})
                else:
                    stats["clique_opp_pass"] += 1

            # I_2_both
            pairs2 = list(itertools.combinations(deg2, 2))
            if len(pairs2) > 30:
                pairs2 = rng.sample(pairs2, 30)
            for a, b in pairs2:
                act = S._new_var()
                S.add_bichrom_deg2_clause(a, act_var=act)
                S.add_bichrom_deg2_clause(b, act_var=act)
                stats["I_2_both_tested"] += 1
                if not S.solve(assumptions=[act])[0]:
                    rec("I_2_both", {"pair": [a, b]})
                else:
                    stats["I_2_both_pass"] += 1

            # Random signed matchings (opp, mixed, both, same)
            for _ in range(15):
                perm = deg2[:]
                rng.shuffle(perm)
                m = [(perm[2 * i], perm[2 * i + 1]) for i in range(len(perm) // 2)]
                for mode in ("same", "opp", "both", "mixed"):
                    act = S._new_var()
                    ass = []
                    for a, b in m:
                        mu = rng.choice(["same", "opp"]) if mode == "mixed" else mode
                        S.add_pair_forbid(a, b, mu, act)
                        ass.append([a, b, mu])
                    stats[f"matching_{mode}_tested"] += 1
                    if not S.solve(assumptions=[act])[0]:
                        rec(f"matching_{mode}", {"matching": ass})
                    else:
                        stats[f"matching_{mode}_pass"] += 1
    return True


def main():
    t0 = time.time()
    rng = random.Random(1234567)
    stats = Counter()
    failures = {}

    tests = make_double_obstruction_test()
    # Also glue two G15 copies in 50 random 2-degenerate ways (attach 2..3 edges or new deg-2 vertices or deg-4 mergers)
    _, g15_e = make_g15()
    for trial in range(100):
        # Take two copies of G15, pick 1..3 deg-2 vertices in each, either connect them or connect via a K_{2,3}+e or triangle!
        es = list(g15_e) + [(a + 15, b + 15) for a, b in g15_e]
        deg2_a = [2, 3, 7, 8, 12, 13]
        deg2_b = [17, 18, 22, 23, 27, 28]
        # Pick 2 deg-2 vertices from A and 2 from B, attach a twin-C4 or K_{2,3} or edges between them!
        k_mode = trial % 4
        if k_mode == 0:
            # 2 independent edges between A and B
            a1, a2 = rng.sample(deg2_a, 2)
            b1, b2 = rng.sample(deg2_b, 2)
            es.extend([(a1, b1), (a2, b2)])
            n_cur = 30
        elif k_mode == 1:
            # Join a1, b1 to a new C4 or diamond
            a1, a2 = rng.sample(deg2_a, 2)
            b1, b2 = rng.sample(deg2_b, 2)
            es.extend([(a1, 30), (a2, 30), (b1, 31), (b2, 31), (30, 31)])
            n_cur = 32
        elif k_mode == 2:
            # Replace ALL u_i, v_i? No, attach a K_{2,3}+e? Connect 2 deg-2 from A to hubs of new K_{2,3} and 2 from B to its hubs
            a1 = rng.choice(deg2_a)
            b1 = rng.choice(deg2_b)
            # New K_{2,3} on 30..34 (hubs 30,31; twins 32,33,34), connect a1-30, b1-31
            es.extend([(30, 32), (30, 33), (30, 34), (31, 32), (31, 33), (31, 34), (a1, 30), (b1, 31)])
            n_cur = 35
        else:
            # 3 copies of G15 linked via deg-3 vertex or triangle on 1 deg-2 each
            es = list(g15_e) + [(a + 15, b + 15) for a, b in g15_e] + [(a + 30, b + 30) for a, b in g15_e]
            es.extend([(2, 17), (17, 32), (2, 32)])
            n_cur = 45
        es = normalize_edges(es)
        if is_2_degenerate(n_cur, es)[0] and max(degrees(n_cur, es)) <= 4:
            tests.append((f"gluedG15_{trial}", n_cur, es))

    # Also build graphs with MANY K_{2,3}+e lobes connected via deg-2 connectors (where each lobe attaches via ONE edge, not 2!)
    # Wait: what if we take a 3-regular graph (e.g. K4, Petersen, prism) and replace EVERY vertex by a K_{2,3}+e where
    # the 3 external edges attach to u, v, w (all 3 twins -> now u, v, w have deg 3)!
    # Wait: if all 3 twins have deg 3, there are NO deg-2 vertices left!
    # What if we replace SOME vertices of a 3-regular graph by K_{2,3}+e (3 external edges at u,v,w), and SOME by Twin-C4?
    # Wait: if you attach 3 edges to u,v,w of K_{2,3}+e, then u,v,w have deg 3, hubs have deg 4, SO IT IS NOT 2-DEGENERATE (min deg = 3)!
    # AHA! THAT'S WHY YOU CAN'T JUST PLUG 3 EDGES INTO K_{2,3}+e!
    # Wait: what if 2 vertices have deg 3 (u,v) and w has deg 2? Then only 2 ports! So K_{2,3}+e with 2 external edges at u,v is just a 2-port gadget!
    # Let's test plugging 2-port K_{2,3}+e (ports u,v) into EVERY edge of K4, K5, K_{3,3}, and Twin-C4 graphs!
    # Wait: in a 4-regular graph, if you replace EVERY edge with a 2-port K_{2,3}+e, hubs have deg 4, u,v have deg 3, w has deg 2 -> 2-degenerate?
    # Let's check: peel w (deg 2) -> hubs drop to deg 3 -> NOT <= 2!! Wait: so K_{2,3}+e with ports on u, v is NOT relatively 2-degenerate either!

    for gname, n, edges in tests:
        check_graph_all_invs(gname, n, edges, rng, stats, failures)

    elapsed = time.time() - t0
    out = {"elapsed_sec": round(elapsed, 2), "tested": len(tests), "stats": dict(sorted(stats.items())), "failures": failures}
    out_path = Path(r"E:\lunwen\arxiv-2007-06066\data\exp_invariants_deep.json")
    out_path.write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding="utf-8")
    print(f"Deep test done in {elapsed:.2f}s on {len(tests)} graphs.")
    invs = sorted({k.rsplit("_", 1)[0] for k in stats})
    for inv in invs:
        t = stats.get(f"{inv}_tested", 0)
        p = stats.get(f"{inv}_pass", 0)
        fl = stats.get(f"{inv}_fail", 0)
        fstr = f" | SMALLEST FAIL: {failures[inv]['graph']} (n={failures[inv]['n']})" if inv in failures else ""
        print(f"  {inv:26s}: {p}/{t} passed ({fl} failed){fstr}")


if __name__ == "__main__":
    main()
