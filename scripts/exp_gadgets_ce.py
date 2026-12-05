import itertools
import json
import random
import sys
import time
from collections import Counter, deque
from pathlib import Path

sys.path.insert(0, r"E:\lunwen\arxiv-2007-06066\scripts")
from exp_invariants import degrees
from sat_2lf import IncrementalTwoLF, adj_list, is_2_degenerate, normalize_edges, solve_2lf, verify_2lf


def all_exterior_states(k_ports: int):
    """Enumerate all valid (colors_tuple, matching_tuple) exterior states for k ports (76 for k=4)."""
    states = []
    for cols in itertools.product((0, 1), repeat=k_ports):
        # Generate all partial matchings among same-color ports
        def gen_matchings(rem):
            if not rem:
                yield ()
                return
            first = rem[0]
            rest = rem[1:]
            # option 1: first unmatched
            for m in gen_matchings(rest):
                yield m
            # option 2: match first with some j in rest having cols[j] == cols[first]
            for idx, j in enumerate(rest):
                if cols[j] == cols[first]:
                    nxt = rest[:idx] + rest[idx + 1 :]
                    for m in gen_matchings(nxt):
                        yield ((first, j),) + m

        for m in gen_matchings(list(range(k_ports))):
            states.append((cols, tuple(sorted(m))))
    return states


def compute_gadget_realizable_states(n_internal: int, internal_edges, port_attach, ext_states):
    """
    port_attach: list of length k_ports giving internal vertex index for each port.
    Attach dummy leaf vertices n_internal .. n_internal + k - 1 to port_attach[p].
    Returns set of realizable indices in ext_states.
    """
    k = len(port_attach)
    total_n = n_internal + k
    port_edges = [(port_attach[p], n_internal + p) for p in range(k)]
    all_edges = normalize_edges(list(internal_edges) + port_edges)
    # Map each port p to its edge index in all_edges
    e_map = {e: idx for idx, e in enumerate(all_edges)}
    port_eidx = [e_map[(min(a, b), max(a, b))] for (a, b) in port_edges]

    # Pre-check internal degrees <= 4
    ds = degrees(total_n, all_edges)
    if max(ds) > 4:
        return None

    realizable = set()
    # We test each state with an activation-guarded solver or fresh solver per coloring?
    # Better: for each of the 2^k color assignments, use ONE IncrementalTwoLF with fixed port colors!
    # That makes 16 solver setups for k=4, each checking 1..10 matchings cleanly!
    by_cols = {}
    for sidx, (cols, m) in enumerate(ext_states):
        by_cols.setdefault(cols, []).append((sidx, m))

    for cols, group in by_cols.items():
        with IncrementalTwoLF(total_n, all_edges) as S:
            base_assump = [(port_eidx[p] + 1) if cols[p] == 0 else -(port_eidx[p] + 1) for p in range(k)]
            # First check if cols alone is satisfiable
            ok0, col0 = S.solve(assumptions=base_assump)
            if not ok0:
                continue
            for sidx, matching in group:
                if not matching:
                    realizable.add(sidx)
                    continue
                # Check if col0 already satisfies matching (no matched (i, j) connected in H)
                def find_bad_path(colors):
                    blocks = []
                    for i, j in matching:
                        c = cols[i]
                        li, lj = n_internal + i, n_internal + j
                        # BFS in color c from li
                        c_adj = [[] for _ in range(total_n)]
                        for eidx, (u, v) in enumerate(all_edges):
                            if colors[eidx] == c:
                                c_adj[u].append((v, eidx))
                                c_adj[v].append((u, eidx))
                        parent_v = [-1] * total_n
                        parent_e = [-1] * total_n
                        vis = [False] * total_n
                        q = deque([li])
                        vis[li] = True
                        while q and not vis[lj]:
                            u = q.popleft()
                            for w, eidx in c_adj[u]:
                                if not vis[w]:
                                    vis[w] = True
                                    parent_v[w] = u
                                    parent_e[w] = eidx
                                    q.append(w)
                        if vis[lj]:
                            path_e = []
                            cur = lj
                            while cur != li:
                                path_e.append(parent_e[cur])
                                cur = parent_v[cur]
                            # Clause: cannot have all path_e in color c (activated by act!)
                            lit = lambda eidx: (eidx + 1) if c == 0 else -(eidx + 1)
                            blocks.append([-lit(eidx) for eidx in path_e])
                    return blocks

                if not find_bad_path(col0):
                    realizable.add(sidx)
                    continue

                # Solve with an activation variable for this specific matching
                act = S._new_var()

                def extra(colors):
                    cls = find_bad_path(colors)
                    return [[-act] + cl for cl in cls]

                ok_m, _ = S.solve(assumptions=base_assump + [act], extra_checker=extra)
                if ok_m:
                    realizable.add(sidx)
    return realizable


def is_relatively_2_degenerate(n_internal: int, internal_edges, port_attach):
    """Every nonempty subset S of internal vertices has v in S with deg_S(v) + ports(v) <= 2."""
    adj = [set() for _ in range(n_internal)]
    for u, v in internal_edges:
        adj[u].add(v)
        adj[v].add(u)
    pcount = [0] * n_internal
    for a in port_attach:
        pcount[a] += 1
    deg = [len(adj[v]) + pcount[v] for v in range(n_internal)]
    alive = [True] * n_internal
    q = deque(v for v in range(n_internal) if deg[v] <= 2)
    removed = 0
    while q:
        v = q.popleft()
        if not alive[v]:
            continue
        alive[v] = False
        removed += 1
        for w in adj[v]:
            if alive[w]:
                deg[w] -= 1
                if deg[w] <= 2:
                    q.append(w)
    return removed == n_internal


def canon_perm_table(ext_states, realizable, k_ports=4):
    """Canonical representation of realizable state set up to port permutation and color flip."""
    idx_of = {s: i for i, s in enumerate(ext_states)}
    best = None
    for perm in itertools.permutations(range(k_ports)):
        for flip in (0, 1):
            mapped = []
            for sidx in realizable:
                cols, matching = ext_states[sidx]
                # If new port p comes from old port perm[p]
                inv = [0] * k_ports
                for p in range(k_ports):
                    inv[perm[p]] = p
                ncols = tuple((cols[perm[p]] ^ flip) for p in range(k_ports))
                nmatch = tuple(sorted(tuple(sorted((inv[i], inv[j]))) for (i, j) in matching))
                mapped.append(idx_of[(ncols, nmatch)])
            t = tuple(sorted(mapped))
            if best is None or t < best:
                best = t
    return best


def random_4port_gadget(rng: random.Random, n_internal: int, rel_2deg: bool = True):
    """Generate a connected subquartic 4-port gadget (either rel_2deg or globally 2deg)."""
    for _ in range(200):
        # Start with a 2-degenerate core on n_internal vertices
        # Reverse-build: add vertices one by one, attaching to 1 or 2 earlier vertices
        edges = [(0, 1)]
        deg = [1, 1]
        for v in range(2, n_internal):
            cands = [u for u in range(v) if deg[u] < 4]
            if not cands:
                break
            k_conn = 2 if (len(cands) >= 2 and rng.random() < 0.85) else 1
            nbrs = rng.sample(cands, k_conn)
            for u in nbrs:
                edges.append((u, v))
                deg[u] += 1
            deg.append(k_conn)
        if len(deg) != n_internal:
            continue
        # Try to saturate internal edges while keeping 2-degenerate and deg <= 4
        # Now pick 4 port attachments among vertices with deg < 4
        avail = []
        for v in range(n_internal):
            avail.extend([v] * (4 - deg[v]))
        if len(avail) < 4:
            continue
        port_attach = rng.sample(avail, 4)
        # Check relative 2-degeneracy if requested
        if rel_2deg:
            if not is_relatively_2_degenerate(n_internal, edges, port_attach):
                continue
        else:
            # Check total graph (internal + 4 leaves) is 2-degenerate and connected
            total_edges = edges + [(port_attach[p], n_internal + p) for p in range(4)]
            if not is_2_degenerate(n_internal + 4, total_edges)[0]:
                continue
        return normalize_edges(edges), tuple(port_attach)
    return None


def main():
    t0 = time.time()
    rng = random.Random(31415926)

    ext4 = all_exterior_states(4)
    assert len(ext4) == 76

    # Baseline templates: twin C4 and K_{2,3}
    # Twin C4: internal 0,1 (hubs), 2,3 (deg-2 twins); ports on (0,0,1,1)
    twin_c4_edges = [(0, 2), (0, 3), (1, 2), (1, 3)]
    twin_c4_ports = (0, 0, 1, 1)
    r_tc4 = compute_gadget_realizable_states(4, twin_c4_edges, twin_c4_ports, ext4)
    print(f"Twin-C4 realizable states: {len(r_tc4)}/76")

    # K_{2,3}: hubs 0,1; deg-2 vertices 2,3,4; ports at (0, 1, 2, 2)? Wait: @LDJAI had:
    # "K_{2,3} with one port at each degree-3 vertex and two at one degree-2 vertex"
    # Wait: hubs 0,1 have deg 3 inside, so 1 port each -> total deg 4. Vertex 2 has deg 2 inside + 2 ports -> total deg 4!
    k23_edges = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    k23_ports = (0, 1, 2, 2)
    r_k23 = compute_gadget_realizable_states(5, k23_edges, k23_ports, ext4)
    print(f"K_2,3 (1+1+2 ports) realizable states: {len(r_k23)}/76")

    # Also K_{2,3}+e? Hubs 0,1 already deg 4! So ports on 2, 2, 3, 4 (or 2,3,4)!
    k23e_edges = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    k23e_ports = (2, 2, 3, 4)
    r_k23e = compute_gadget_realizable_states(5, k23e_edges, k23e_ports, ext4)
    print(f"K_2,3+e (2+1+1 ports) realizable states: {len(r_k23e)}/76")

    # Canonical state sets of baselines
    def all_perm_versions(realizable):
        idx_of = {s: i for i, s in enumerate(ext4)}
        versions = []
        for perm in itertools.permutations(range(4)):
            inv = [0] * 4
            for p in range(4):
                inv[perm[p]] = p
            s_mapped = set()
            for sidx in realizable:
                cols, matching = ext4[sidx]
                ncols = tuple(cols[perm[p]] for p in range(4))
                nmatch = tuple(sorted(tuple(sorted((inv[i], inv[j]))) for (i, j) in matching))
                s_mapped.add(idx_of[(ncols, nmatch)])
            versions.append(s_mapped)
        return versions

    baseline_versions = all_perm_versions(r_tc4) + all_perm_versions(r_k23)

    def dominates_baseline(realizable):
        """True if realizable is a superset of some port-permuted Twin-C4 or K_{2,3}."""
        return any(b.issubset(realizable) for b in baseline_versions)

    # Search 4-port gadgets for n_internal = 6..13
    strict_gadgets_rel = []
    strict_gadgets_glob = []
    min_states_rel = 76
    min_states_glob = 76
    tested_rel = 0
    tested_glob = 0

    for n_int in [6, 7, 8, 9, 10, 11, 12]:
        for _ in range(30):
            g = random_4port_gadget(rng, n_int, rel_2deg=True)
            if g is not None:
                tested_rel += 1
                ies, pa = g
                r = compute_gadget_realizable_states(n_int, ies, pa, ext4)
                if r is not None:
                    if len(r) < min_states_rel:
                        min_states_rel = len(r)
                    if not dominates_baseline(r) or len(r) < 42:
                        strict_gadgets_rel.append({
                            "n_internal": n_int,
                            "edges": ies,
                            "ports": list(pa),
                            "num_states": len(r),
                            "dominates_baseline": dominates_baseline(r),
                        })
        for _ in range(30):
            g = random_4port_gadget(rng, n_int, rel_2deg=False)
            if g is not None:
                tested_glob += 1
                ies, pa = g
                r = compute_gadget_realizable_states(n_int, ies, pa, ext4)
                if r is not None:
                    if len(r) < min_states_glob:
                        min_states_glob = len(r)
                    if not dominates_baseline(r) or len(r) < 42:
                        strict_gadgets_glob.append({
                            "n_internal": n_int,
                            "edges": ies,
                            "ports": list(pa),
                            "num_states": len(r),
                            "dominates_baseline": dominates_baseline(r),
                        })

    # Also test 2-port globally 2-degenerate gadgets! (Can any 2-port gadget force ports same/opp color or block matching?)
    ext2 = all_exterior_states(2)
    tested_2port = 0
    strict_2port = []
    for n_int in [4, 5, 6, 7, 8, 9, 10]:
        for _ in range(40):
            # Build 2-deg graph and attach 2 ports
            edges = [(0, 1)]
            deg = [1, 1]
            for v in range(2, n_int):
                cands = [u for u in range(v) if deg[u] < 4]
                if not cands:
                    break
                k_conn = 2 if (len(cands) >= 2 and rng.random() < 0.85) else 1
                for u in rng.sample(cands, k_conn):
                    edges.append((u, v))
                    deg[u] += 1
                deg.append(k_conn)
            if len(deg) != n_int:
                continue
            avail = [v for v in range(n_int) for _ in range(4 - deg[v])]
            if len(avail) < 2:
                continue
            pa = tuple(rng.sample(avail, 2))
            tot_e = edges + [(pa[0], n_int), (pa[1], n_int + 1)]
            if not is_2_degenerate(n_int + 2, tot_e)[0]:
                continue
            tested_2port += 1
            r2 = compute_gadget_realizable_states(n_int, edges, pa, ext2)
            if r2 is not None and len(r2) < len(ext2):
                strict_2port.append({
                    "n_internal": n_int,
                    "edges": normalize_edges(edges),
                    "ports": list(pa),
                    "num_states": len(r2),
                    "missing": [ext2[i] for i in range(len(ext2)) if i not in r2],
                })

    # Part 2: Adversarial large-graph counterexample hunt (n=16..60)
    ce_found = None
    tested_large = 0

    def expand_4reg_with_gadgets(n4, edges4, gadget_edges, gadget_ports, n_int):
        # Replace each vertex of 4-reg graph with a copy of the 4-port gadget
        all_e = []
        port_cursor = [0] * n4
        for v in range(n4):
            off = v * n_int
            for a, b in gadget_edges:
                all_e.append((off + a, off + b))
        for u, v in edges4:
            pu = u * n_int + gadget_ports[port_cursor[u]]
            pv = v * n_int + gadget_ports[port_cursor[v]]
            port_cursor[u] += 1
            port_cursor[v] += 1
            all_e.append((pu, pv))
        return n4 * n_int, normalize_edges(all_e)

    # Generate 4-regular graphs on n4 = 5..15 via random 2-factor unions or pairing
    templates = [
        ("twinC4", 4, twin_c4_edges, twin_c4_ports),
        ("K23", 5, k23_edges, k23_ports),
        ("K23e", 5, k23e_edges, k23e_ports),
    ]
    if strict_gadgets_rel:
        best_g = min(strict_gadgets_rel, key=lambda x: x["num_states"])
        templates.append(("strict_rel", best_g["n_internal"], best_g["edges"], tuple(best_g["ports"])))

    for n4 in [5, 6, 7, 8, 9, 10, 12]:
        for trial in range(15):
            # Random 4-regular simple graph via stub matching
            stubs = [v for v in range(n4) for _ in range(4)]
            for _ in range(50):
                rng.shuffle(stubs)
                e4 = []
                bad = False
                seen4 = set()
                for i in range(0, len(stubs), 2):
                    a, b = stubs[i], stubs[i + 1]
                    if a == b:
                        bad = True
                        break
                    e = (a, b) if a < b else (b, a)
                    if e in seen4:
                        bad = True
                        break
                    seen4.add(e)
                    e4.append(e)
                if not bad:
                    break
            else:
                continue

            for tname, tn, te, tp in templates:
                gn, ge = expand_4reg_with_gadgets(n4, e4, te, tp, tn)
                if not is_2_degenerate(gn, ge)[0]:
                    continue
                if max(degrees(gn, ge)) > 4:
                    continue
                tested_large += 1
                sat, _ = solve_2lf(gn, ge)
                if not sat:
                    ce_found = {"kind": "4reg_expansion", "template": tname, "n": gn, "m": len(ge), "edges": ge}
                    break
            if ce_found:
                break
        if ce_found:
            break

    elapsed = time.time() - t0
    out = {
        "elapsed_sec": round(elapsed, 2),
        "twin_c4_states": len(r_tc4),
        "k23_states": len(r_k23),
        "k23e_states": len(r_k23e),
        "tested_rel_4port": tested_rel,
        "min_states_rel_4port": min_states_rel,
        "strict_rel_count": len(strict_gadgets_rel),
        "strict_rel_sample": sorted(strict_gadgets_rel, key=lambda x: x["num_states"])[:5],
        "tested_glob_4port": tested_glob,
        "min_states_glob_4port": min_states_glob,
        "strict_glob_count": len(strict_gadgets_glob),
        "strict_glob_sample": sorted(strict_gadgets_glob, key=lambda x: x["num_states"])[:5],
        "tested_2port": tested_2port,
        "strict_2port_count": len(strict_2port),
        "strict_2port_sample": sorted(strict_2port, key=lambda x: x["num_states"])[:5],
        "tested_large_expansions": tested_large,
        "counterexample_found": ce_found,
    }
    out_path = Path(r"E:\lunwen\arxiv-2007-06066\data\exp_gadgets_ce.json")
    out_path.write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding="utf-8")

    print(f"Gadget & CE experiment done in {elapsed:.2f}s. Saved to {out_path}")
    print(f"  Baselines: Twin-C4={len(r_tc4)}/76, K23={len(r_k23)}/76, K23+e={len(r_k23e)}/76")
    print(f"  Rel 4-port tested={tested_rel}, min_states={min_states_rel}, non-dominated/<42={len(strict_gadgets_rel)}")
    print(f"  Glob 4-port tested={tested_glob}, min_states={min_states_glob}, non-dominated/<42={len(strict_gadgets_glob)}")
    print(f"  2-port tested={tested_2port}, strict(<6)={len(strict_2port)}")
    print(f"  Large expansions tested={tested_large}, CE found={ce_found is not None}")


if __name__ == "__main__":
    main()
