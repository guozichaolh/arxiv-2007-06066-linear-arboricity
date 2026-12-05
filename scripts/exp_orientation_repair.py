import json
import random
import sys
import time
from collections import Counter, deque
from pathlib import Path

sys.path.insert(0, r"E:\lunwen\arxiv-2007-06066\scripts")
from exp_invariants import build_named_hard_graphs, degrees, random_2deg_delta4
from sat_2lf import IncrementalTwoLF, adj_list, is_2_degenerate, normalize_edges, verify_2lf


def build_multigraph_L(n: int, edges, peel_order):
    """
    Given peel_order [v_0, ..., v_{n-1}] (removal order),
    back-neighbors of v_i are neighbors appearing AFTER v_i in peel_order (earlier in build order).
    Each vertex x with 2 back-neighbors y, y' adds ordinary edge (y, y') in L.
    Each vertex z with 1 back-neighbor y adds symmetric edge (z, y) in L.
    Returns (L_adj, back_nbrs, sym_edges_count_per_comp, odd_deg4_components).
    """
    pos = {v: i for i, v in enumerate(peel_order)}
    deg = degrees(n, edges)
    back_nbrs = [[] for _ in range(n)]
    for u, v in edges:
        if pos[u] < pos[v]:
            back_nbrs[u].append(v)
        else:
            back_nbrs[v].append(u)

    L_adj = [[] for _ in range(n)]
    ord_edges = []
    sym_edges = []
    for x in range(n):
        bn = back_nbrs[x]
        assert len(bn) <= 2, f"Not a 2-degeneracy order at {x}: {bn}"
        if len(bn) == 2:
            y, y2 = bn[0], bn[1]
            L_adj[y].append((y2, "ord", x))
            L_adj[y2].append((y, "ord", x))
            ord_edges.append((y, y2, x))
        elif len(bn) == 1:
            y = bn[0]
            L_adj[x].append((y, "sym", x))
            L_adj[y].append((x, "sym", x))
            sym_edges.append((x, y))

    # Connected components of L
    vis = [False] * n
    comps = []
    for s in range(n):
        if vis[s]:
            continue
        q = deque([s])
        vis[s] = True
        cv = []
        while q:
            u = q.popleft()
            cv.append(u)
            for w, _, _ in L_adj[u]:
                if not vis[w]:
                    vis[w] = True
                    q.append(w)
        cset = set(cv)
        c_sym = [(x, y) for (x, y) in sym_edges if x in cset and y in cset]
        c_ord = [(y, y2, x) for (y, y2, x) in ord_edges if y in cset and y2 in cset]
        all_deg4 = all(deg[v] == 4 for v in cv)
        is_odd_defect = all_deg4 and (len(c_sym) % 2 == 1)
        comps.append({
            "verts": cv,
            "all_deg4": all_deg4,
            "sym_edges": c_sym,
            "ord_edges": c_ord,
            "is_odd_defect": is_odd_defect,
        })
    return back_nbrs, comps


def all_peel_orders_sample(n: int, edges, limit=64, rng=None):
    """Find diverse 2-degeneracy peel orders (exhaustive for small n or randomized priority)."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    results = []
    seen = set()

    def run_order(mode, seed=0):
        r = random.Random(seed)
        rem_adj = [set(adj[v]) for v in range(n)]
        deg = [len(rem_adj[v]) for v in range(n)]
        alive = [True] * n
        order = []
        for _ in range(n):
            cands = [v for v in range(n) if alive[v] and deg[v] <= 2]
            if not cands:
                return None
            if mode == "min_deg":
                v = min(cands, key=lambda x: (deg[x], len(adj[x]), x))
            elif mode == "max_orig_deg":
                v = min(cands, key=lambda x: (-len(adj[x]), deg[x], x))
            elif mode == "min_orig_deg":
                v = min(cands, key=lambda x: (len(adj[x]), deg[x], x))
            else:
                v = r.choice(cands)
            alive[v] = False
            order.append(v)
            for w in rem_adj[v]:
                if alive[w]:
                    rem_adj[w].remove(v)
                    deg[w] -= 1
        return tuple(order)

    for mode in ("min_deg", "max_orig_deg", "min_orig_deg"):
        o = run_order(mode)
        if o and o not in seen:
            seen.add(o)
            results.append(list(o))
    for s in range(limit):
        o = run_order("rand", s)
        if o and o not in seen:
            seen.add(o)
            results.append(list(o))
    return results


def analyze_coloring_mono_back_vertices(n, edges, colors, back_nbrs):
    """Identify which vertices with 2 back-neighbors received the SAME color on both back-edges."""
    edge_map = {e: i for i, e in enumerate(edges)}
    mono_back = []
    for x in range(n):
        bn = back_nbrs[x]
        if len(bn) == 2:
            y1, y2 = bn[0], bn[1]
            e1 = edge_map[(min(x, y1), max(x, y1))]
            e2 = edge_map[(min(x, y2), max(x, y2))]
            if colors[e1] == colors[e2]:
                mono_back.append(x)
    return mono_back


def min_mono_back_coloring(n, edges, back_nbrs):
    """
    Find a valid 2-linear coloring minimizing the number of 2-back-edge vertices
    whose two back-edges have the same color.
    """
    edge_map = {e: i for i, e in enumerate(edges)}
    two_bn_verts = [x for x in range(n) if len(back_nbrs[x]) == 2]
    with IncrementalTwoLF(n, edges) as S:
        # Check 0 mono_back first
        acts = []
        for x in two_bn_verts:
            y1, y2 = back_nbrs[x]
            v1 = edge_map[(min(x, y1), max(x, y1))] + 1
            v2 = edge_map[(min(x, y2), max(x, y2))] + 1
            # force v1 != v2
            act = S._new_var()
            S.solver.add_clause([-act, v1, v2])
            S.solver.add_clause([-act, -v1, -v2])
            acts.append((x, act))

        # k = 0
        ok0, col0 = S.solve(assumptions=[a for _, a in acts])
        if ok0:
            return 0, [], col0

        # k = 1, 2, ... up to 4 using subsets
        import itertools
        for k in range(1, min(5, len(two_bn_verts) + 1)):
            for skip_idxs in itertools.combinations(range(len(acts)), k):
                skip_set = set(skip_idxs)
                assump = [acts[i][1] for i in range(len(acts)) if i not in skip_set]
                ok, col = S.solve(assumptions=assump)
                if ok:
                    return k, [acts[i][0] for i in skip_idxs], col
    return None, None, None


def main():
    t0 = time.time()
    rng = random.Random(7771205)

    corpus = build_named_hard_graphs()
    for n in [8, 9, 10, 12, 14, 16, 20]:
        for k in range(25):
            mode = ["dense", "twin_heavy", "eulerian_odd"][k % 3]
            cn, ce = random_2deg_delta4(rng, n, mode=mode)
            corpus.append((f"rand_{mode}_n{n}_{k}", cn, ce))

    summary = Counter()
    examples_needing_ge2 = []
    max_mono_needed_best_order = 0
    deg_of_flipped_verts = Counter()
    all_odd_repairable_by_one_each = 0
    not_one_each = []

    for gname, n, edges in corpus:
        deg = degrees(n, edges)
        orders = all_peel_orders_sample(n, edges, limit=30, rng=rng)
        best_k = 999
        best_info = None
        min_odd_comps = 999

        for o in orders[:15]:
            back_nbrs, comps = build_multigraph_L(n, edges, o)
            odd_comps = [c for c in comps if c["is_odd_defect"]]
            min_odd_comps = min(min_odd_comps, len(odd_comps))

        # Test min_mono_back_coloring on the order with fewest odd_comps (and also the first order)
        best_o = min(orders, key=lambda o: sum(1 for c in build_multigraph_L(n, edges, o)[1] if c["is_odd_defect"]))
        back_nbrs, comps = build_multigraph_L(n, edges, best_o)
        odd_comps = [c for c in comps if c["is_odd_defect"]]

        if n <= 16:
            k_need, flipped, col = min_mono_back_coloring(n, edges, back_nbrs)
        else:
            # For larger n, check k=0 and random single-vertex relaxations or just k=0
            k_need, flipped, col = min_mono_back_coloring(n, edges, back_nbrs) if n <= 20 else (None, None, None)

        if k_need is not None:
            summary[f"min_mono_needed={k_need}"] += 1
            summary[f"odd_comps={len(odd_comps)}__min_mono={k_need}"] += 1
            if k_need > max_mono_needed_best_order:
                max_mono_needed_best_order = k_need
            if flipped:
                for x in flipped:
                    deg_of_flipped_verts[deg[x]] += 1
            if k_need >= 2:
                examples_needing_ge2.append({
                    "graph": gname,
                    "n": n,
                    "m": len(edges),
                    "odd_comps": len(odd_comps),
                    "k_need": k_need,
                    "flipped": flipped,
                    "flipped_degs": [deg[x] for x in flipped],
                    "edges": edges,
                })
            if len(odd_comps) > 0 and k_need <= len(odd_comps):
                all_odd_repairable_by_one_each += 1
            elif k_need > len(odd_comps):
                not_one_each.append({"graph": gname, "odd_comps": len(odd_comps), "k_need": k_need, "edges": edges})

    elapsed = time.time() - t0
    out = {
        "elapsed_sec": round(elapsed, 2),
        "tested_graphs": len(corpus),
        "max_mono_needed_best_order": max_mono_needed_best_order,
        "deg_of_flipped_verts": dict(deg_of_flipped_verts),
        "summary": dict(sorted(summary.items())),
        "not_one_each_count": len(not_one_each),
        "not_one_each_examples": not_one_each[:5],
        "examples_needing_ge2": examples_needing_ge2[:10],
    }
    out_path = Path(r"E:\lunwen\arxiv-2007-06066\data\exp_orientation_repair.json")
    out_path.write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding="utf-8")

    print(f"Orientation repair done in {elapsed:.2f}s. Saved to {out_path}")
    print("Summary:", json.dumps(out["summary"], indent=2))
    print("Max mono needed (best order):", max_mono_needed_best_order)
    print("Degrees of flipped 2-back-edge vertices:", dict(deg_of_flipped_verts))
    print("Cases where k_need > len(odd_comps):", len(not_one_each))


if __name__ == "__main__":
    main()
