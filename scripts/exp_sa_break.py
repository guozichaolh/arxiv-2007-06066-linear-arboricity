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
from sat_2lf import IncrementalTwoLF, adj_list, is_2_degenerate, normalize_edges


def count_solutions(S: IncrementalTwoLF, assumptions, limit=32):
    """Count distinct valid 2LF colorings satisfying assumptions, up to `limit`.
    Returns (count, last_coloring). Uses temporary blocking clauses guarded by fresh var!"""
    guard = S._new_var()
    found = 0
    last_col = None
    while found < limit:
        ok, col = S.solve(assumptions=assumptions + [guard])
        if not ok:
            break
        found += 1
        last_col = col
        # Block this exact coloring ONLY when guard is True
        block = [-guard] + [-(i + 1) if col[i] == 0 else (i + 1) for i in range(S.m)]
        S.solver.add_clause(block)
    # Permanently falsify guard so those blocking clauses vanish!
    S.solver.add_clause([-guard])
    return found, last_col


def test_sa_target(rng: random.Random, target_name: str, init_graphs, steps=150):
    """
    Search via local mutations (edge rewiring / adding / lobe attaching) for a graph
    that breaks `target_name` or minimizes its solution count.
    """
    best_score = 9999
    best_graph = None
    fail_witness = None

    def eval_graph(n, edges):
        deg = degrees(n, edges)
        deg2 = [v for v in range(n) if deg[v] == 2]
        if len(deg2) < 2 and target_name != "I_1":
            return 9999, None
        if not deg2:
            return 9999, None
        with IncrementalTwoLF(n, edges) as S:
            # First check plain SAT
            if not S.solve()[0]:
                return -1, {"PLAIN_UNSAT": True}

            if target_name == "I_1":
                min_c = 999
                min_u = None
                for u in deg2:
                    act = S._new_var()
                    S.add_bichrom_deg2_clause(u, act_var=act)
                    c, _ = count_solutions(S, [act], limit=24)
                    if c == 0:
                        return 0, {"u": u}
                    if c < min_c:
                        min_c = c
                        min_u = u
                return min_c, {"u": min_u}

            elif target_name == "I_2_both":
                min_c = 999
                min_pair = None
                pairs = list(itertools.combinations(deg2, 2))
                if len(pairs) > 20:
                    pairs = rng.sample(pairs, 20)
                for a, b in pairs:
                    act = S._new_var()
                    S.add_bichrom_deg2_clause(a, act_var=act)
                    S.add_bichrom_deg2_clause(b, act_var=act)
                    c, _ = count_solutions(S, [act], limit=24)
                    if c == 0:
                        return 0, {"pair": [a, b]}
                    if c < min_c:
                        min_c = c
                        min_pair = [a, b]
                return min_c, {"pair": min_pair}

            elif target_name in ("matching_opp", "matching_both", "matching_mixed", "matching_same"):
                mode_base = target_name.split("_")[1]
                min_c = 999
                min_m = None
                for _ in range(10):
                    perm = deg2[:]
                    rng.shuffle(perm)
                    m = [(perm[2 * i], perm[2 * i + 1]) for i in range(len(perm) // 2)]
                    act = S._new_var()
                    ass = []
                    for a, b in m:
                        mu = rng.choice(["same", "opp"]) if mode_base == "mixed" else mode_base
                        S.add_pair_forbid(a, b, mu, act)
                        ass.append([a, b, mu])
                    c, _ = count_solutions(S, [act], limit=24)
                    if c == 0:
                        return 0, {"matching": ass}
                    if c < min_c:
                        min_c = c
                        min_m = ass
                return min_c, {"matching": min_m}

            elif target_name == "clique_opp":
                act = S._new_var()
                for a, b in itertools.combinations(deg2, 2):
                    S.add_pair_forbid(a, b, "opp", act)
                c, _ = count_solutions(S, [act], limit=24)
                return c, {"deg2": deg2}

            elif target_name == "P3_both_both":
                if len(deg2) < 3:
                    return 9999, None
                min_c = 999
                min_p3 = None
                for _ in range(12):
                    a, b, c_v = rng.sample(deg2, 3)
                    act = S._new_var()
                    S.add_pair_forbid(a, b, "both", act)
                    S.add_pair_forbid(b, c_v, "both", act)
                    cnt, _ = count_solutions(S, [act], limit=24)
                    if cnt == 0:
                        return 0, {"p3": [a, b, c_v]}
                    if cnt < min_c:
                        min_c = cnt
                        min_p3 = [a, b, c_v]
                return min_c, {"p3": min_p3}

        return 9999, None

    def mutate(n, edges):
        deg = degrees(n, edges)
        eset = set(edges)
        for _ in range(20):
            op = rng.random()
            ne = list(edges)
            nn = n
            if op < 0.35 and len(ne) > n:
                # remove an edge and add another edge between low-deg vertices
                idx = rng.randrange(len(ne))
                u, v = ne.pop(idx)
                eset2 = set(ne)
                cands = [x for x in range(nn) if degrees(nn, ne)[x] < 4]
                if len(cands) >= 2:
                    a, b = rng.sample(cands, 2)
                    e = (min(a, b), max(a, b))
                    if e not in eset2:
                        ne.append(e)
            elif op < 0.6 and nn < 26:
                # attach a new deg-2 vertex to 2 low-deg vertices
                cands = [x for x in range(nn) if deg[x] < 4]
                if len(cands) >= 2:
                    a, b = rng.sample(cands, 2)
                    ne.extend([(a, nn), (b, nn)])
                    nn += 1
            elif op < 0.8 and nn < 23:
                # attach a K_{2,3}+e lobe via 1 edge to a low-deg vertex
                cands = [x for x in range(nn) if deg[x] < 4]
                if cands:
                    anchor = rng.choice(cands)
                    h0, h1, u, v, w = nn, nn + 1, nn + 2, nn + 3, nn + 4
                    ne.extend([(h0, h1), (h0, u), (h1, u), (h0, v), (h1, v), (h0, w), (h1, w), (anchor, w)])
                    nn += 5
            else:
                # add a valid edge
                cands = [x for x in range(nn) if deg[x] < 4]
                if len(cands) >= 2:
                    a, b = rng.sample(cands, 2)
                    e = (min(a, b), max(a, b))
                    if e not in eset:
                        ne.append(e)
            ne = normalize_edges(ne)
            if max(degrees(nn, ne)) <= 4 and min(degrees(nn, ne)) >= 2 and is_2_degenerate(nn, ne)[0]:
                return nn, ne
        return n, edges

    for gname, n0, e0 in init_graphs:
        cur_n, cur_e = n0, e0
        cur_s, cur_det = eval_graph(cur_n, cur_e)
        if cur_s <= 0:
            return cur_s, {"n": cur_n, "m": len(cur_e), "edges": cur_e, "detail": cur_det}
        if cur_s < best_score:
            best_score = cur_s
            best_graph = {"n": cur_n, "m": len(cur_e), "edges": cur_e, "detail": cur_det}

        for _ in range(steps // len(init_graphs)):
            cand_n, cand_e = mutate(cur_n, cur_e)
            cand_s, cand_det = eval_graph(cand_n, cand_e)
            if cand_s <= 0:
                return cand_s, {"n": cand_n, "m": len(cand_e), "edges": cand_e, "detail": cand_det}
            if cand_s <= cur_s or rng.random() < 0.15:
                cur_n, cur_e, cur_s, cur_det = cand_n, cand_e, cand_s, cand_det
            if cand_s < best_score:
                best_score = cand_s
                best_graph = {"n": cand_n, "m": len(cand_e), "edges": cand_e, "detail": cand_det}

    return best_score, best_graph


def main():
    t0 = time.time()
    rng = random.Random(2026120599)

    seeds = [
        ("G15", *make_g15()),
        ("k23e", 5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]),
        ("hkvst8", 8, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 6), (3, 7), (5, 6), (5, 7)]),
    ]
    for k in range(3):
        seeds.append((f"rand_{k}", *random_2deg_delta4(rng, 10, mode="twin_heavy")))

    targets = [
        "clique_opp",
        "I_2_both",
        "matching_opp",
        "matching_mixed",
        "matching_both",
        "P3_both_both",
        "I_1",
    ]
    results = {}
    for tgt in targets:
        sc, info = test_sa_target(rng, tgt, seeds, steps=180)
        results[tgt] = {"min_sol_count": sc, "witness": info}
        print(f"  {tgt:16s}: min_sol_count={sc} (n={info['n']}, m={info['m']}, detail={info['detail']})")

    elapsed = time.time() - t0
    out = {"elapsed_sec": round(elapsed, 2), "results": results}
    Path(r"E:\lunwen\arxiv-2007-06066\data\exp_sa_break.json").write_text(
        json.dumps(out, ensure_ascii=False, indent=2), encoding="utf-8"
    )
    print(f"SA search completed in {elapsed:.2f}s.")


if __name__ == "__main__":
    main()
