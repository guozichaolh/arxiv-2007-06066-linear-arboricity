import heapq
import json
import os
import random
import sys
import time
from collections import deque
from itertools import permutations, product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sat_2lf import IncrementalTwoLF, adj_list, is_2_degenerate, normalize_edges, verify_2lf


OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "exp_phase2_automaton.json",
)

SHAPES = (
    (3, 3),
    (2, 2, 2),
    (1, 1, 2, 2),
    (1, 1, 1, 1, 2),
    (1, 1, 1, 1, 1, 1),
)
EXPECTED_STATE_COUNTS = {
    (3, 3): 1,
    (2, 2, 2): 3,
    (1, 1, 2, 2): 8,
    (1, 1, 1, 1, 2): 18,
    (1, 1, 1, 1, 1, 1): 45,
}


def enumerate_states(shape: tuple[int, ...]) -> list[tuple[tuple[int, int], tuple[tuple[int, int], tuple[int, int]]]]:
    k = len(shape)
    states = []
    for a in range(k):
        for b in range(a + 1, k):
            one = (a, b)
            for c in range(k):
                for d in range(c, k):
                    p1 = (c, d)
                    for e in range(k):
                        for f in range(e, k):
                            p2 = (e, f)
                            if p1 > p2:
                                continue
                            if c == e or c == f or d == e or d == f:
                                continue
                            cnt = [0] * k
                            for x in (a, b, c, d, e, f):
                                cnt[x] += 1
                            if tuple(cnt) == shape:
                                states.append((one, (p1, p2)))
    return states


def build_automaton_tables():
    states_by_shape = {}
    state_idx_by_shape = {}
    for sh in SHAPES:
        st = enumerate_states(sh)
        assert len(st) == EXPECTED_STATE_COUNTS[sh], f"{sh}: got {len(st)}"
        states_by_shape[sh] = st
        state_idx_by_shape[sh] = {s: i for i, s in enumerate(st)}

    # Transitions: trans_table[(shape, u, w)] = (target_shape, old_to_new_tuple, tuple_of_out_masks)
    trans_table = {}
    pairs_by_shape = {}
    for sh in SHAPES:
        k = len(sh)
        pairs = []
        sh_states = states_by_shape[sh]
        for u in range(k):
            for w in range(u + 1, k):
                pairs.append((u, w))
                rem = list(sh)
                rem[u] -= 1
                rem[w] -= 1
                items = [(rem[i], i) for i in range(k) if rem[i] > 0] + [(2, k)]
                items.sort()
                target_sh = tuple(d for d, _ in items)
                assert target_sh in states_by_shape, f"unexpected target shape {target_sh}"
                old_to_new = {old_i: new_i for new_i, (_, old_i) in enumerate(items)}
                old_to_new_tup = tuple(old_to_new.get(i, -1) for i in range(k + 1))
                t_idx_map = state_idx_by_shape[target_sh]
                t_states = states_by_shape[target_sh]
                v_new = old_to_new[k]

                out_masks = []
                for s_idx, (one, two) in enumerate(sh_states):
                    m = 0
                    # Move 1 (e_u in C1, e_w in C2) and Move 2 (e_w in C1, e_u in C2)
                    for x1, x2 in ((u, w), (w, u)):
                        if x1 in one:
                            other_one = one[1] if one[0] == x1 else one[0]
                            for j in (0, 1):
                                if x2 in two[j]:
                                    o_mapped = old_to_new[other_one]
                                    new_one = (o_mapped, v_new) if o_mapped < v_new else (v_new, o_mapped)
                                    other_two = two[j][1] if two[j][0] == x2 else two[j][0]
                                    ot_mapped = old_to_new[other_two]
                                    replaced_pair = (ot_mapped, v_new) if ot_mapped < v_new else (v_new, ot_mapped)
                                    oa = old_to_new[two[1 - j][0]]
                                    ob = old_to_new[two[1 - j][1]]
                                    other_pair = (oa, ob) if oa <= ob else (ob, oa)
                                    new_two = (replaced_pair, other_pair) if replaced_pair <= other_pair else (other_pair, replaced_pair)
                                    assert set(new_two[0]).isdisjoint(set(new_two[1]))
                                    ns = (new_one, new_two)
                                    m |= 1 << t_idx_map[ns]

                    # Move 3: both e_u, e_w in C2 (must hit different components of two)
                    for j in (0, 1):
                        if u in two[j] and w in two[1 - j]:
                            p_other = two[j][1] if two[j][0] == u else two[j][0]
                            q_other = two[1 - j][1] if two[1 - j][0] == w else two[1 - j][0]
                            pm, qm = old_to_new[p_other], old_to_new[q_other]
                            assert pm != qm
                            new_one = (pm, qm) if pm < qm else (qm, pm)
                            ooa = old_to_new[one[0]]
                            oob = old_to_new[one[1]]
                            assert ooa != oob
                            old_one_mapped = (ooa, oob) if ooa < oob else (oob, ooa)
                            vnew_pair = (v_new, v_new)
                            new_two = (old_one_mapped, vnew_pair) if old_one_mapped <= vnew_pair else (vnew_pair, old_one_mapped)
                            assert set(new_two[0]).isdisjoint(set(new_two[1]))
                            ns = (new_one, new_two)
                            m |= 1 << t_idx_map[ns]

                    out_masks.append(m)
                trans_table[(sh, u, w)] = (target_sh, old_to_new_tup, tuple(out_masks))
        pairs_by_shape[sh] = tuple(pairs)

    # Symmetry group permutations & fast state bitmaps for each shape
    aut_perms = {}
    perm_state_maps = {}
    perm_chunk_tables = {}  # for fast application of perm to mask using 9-bit chunks (or direct for small)
    for sh in SHAPES:
        k = len(sh)
        st = states_by_shape[sh]
        st_idx = state_idx_by_shape[sh]
        num_st = len(st)
        valid_ps = [p for p in permutations(range(k)) if all(sh[i] == sh[p[i]] for i in range(k))]
        aut_perms[sh] = tuple(valid_ps)

        s_maps = []
        for p in valid_ps:
            sm = [0] * num_st
            for idx, (one, (p1, p2)) in enumerate(st):
                no = (p[one[0]], p[one[1]])
                if no[0] > no[1]:
                    no = (no[1], no[0])
                np1 = (p[p1[0]], p[p1[1]])
                if np1[0] > np1[1]:
                    np1 = (np1[1], np1[0])
                np2 = (p[p2[0]], p[p2[1]])
                if np2[0] > np2[1]:
                    np2 = (np2[1], np2[0])
                nt = (np1, np2) if np1 <= np2 else (np2, np1)
                sm[idx] = st_idx[(no, nt)]
            s_maps.append(tuple(sm))
        perm_state_maps[sh] = tuple(s_maps)

        # Chunk tables (for k==6, 5 chunks of 9 bits; for k<6, direct chunk of 9 bits)
        # Splitting num_st bits into 9-bit slices
        n_chunks = (num_st + 8) // 9
        chunks_for_perm = []
        for sm in s_maps:
            c_tables = []
            for c_idx in range(n_chunks):
                base = c_idx * 9
                limit = min(9, num_st - base)
                tbl = [0] * (1 << limit)
                for b in range(limit):
                    bit_val = 1 << sm[base + b]
                    step = 1 << b
                    for val in range(step, 1 << limit):
                        if val & step:
                            tbl[val] |= bit_val
                c_tables.append(tuple(tbl))
            chunks_for_perm.append(tuple(c_tables))
        perm_chunk_tables[sh] = tuple(chunks_for_perm)

    # Precompute permutation-equivariant vertex score masks for (1,1,1,1,1,1)
    sh6 = (1, 1, 1, 1, 1, 1)
    st6 = states_by_shape[sh6]
    mask_in_one_6 = [0] * 6
    pair_one_6 = [[0] * 6 for _ in range(6)]
    pair_two_6 = [[0] * 6 for _ in range(6)]
    for idx, (one, (p1, p2)) in enumerate(st6):
        bit = 1 << idx
        a, b = one
        mask_in_one_6[a] |= bit
        mask_in_one_6[b] |= bit
        pair_one_6[a][b] |= bit
        pair_one_6[b][a] |= bit
        for x, y in (p1, p2):
            pair_two_6[x][y] |= bit
            pair_two_6[y][x] |= bit

    # Precompute property masks for each shape
    prop_masks = {}
    for sh in SHAPES:
        st = states_by_shape[sh]
        v2 = tuple(i for i, d in enumerate(sh) if d == 2)
        v_bichrom = {}
        for v in v2:
            m = 0
            for idx, (one, _) in enumerate(st):
                if v in one:
                    m |= 1 << idx
            v_bichrom[v] = m
        pair_bichrom = {}
        for i in range(len(v2)):
            for j in range(i + 1, len(v2)):
                u, v = v2[i], v2[j]
                m = 0
                for idx, (one, _) in enumerate(st):
                    if u in one and v in one:
                        m |= 1 << idx
                pair_bichrom[(u, v)] = m

        sigma_masks = {}
        if v2:
            for bits in product((0, 1), repeat=len(v2)):
                sig = dict(zip(v2, bits))
                m = 0
                for idx, (_, (p1, p2)) in enumerate(st):
                    ok_a = True
                    ok_b = True
                    for pair in (p1, p2):
                        if pair[0] == pair[1] and pair[0] in sig:
                            s = sig[pair[0]]
                            if s != 1:
                                ok_a = False
                            if s != 0:
                                ok_b = False
                    if ok_a or ok_b:
                        m |= 1 << idx
                sigma_masks[bits] = m
        prop_masks[sh] = {
            "v2": v2,
            "v_bichrom": v_bichrom,
            "pair_bichrom": pair_bichrom,
            "sigma_masks": sigma_masks,
        }

    return {
        "states": states_by_shape,
        "state_idx": state_idx_by_shape,
        "trans": trans_table,
        "pairs": pairs_by_shape,
        "aut_perms": aut_perms,
        "perm_state_maps": perm_state_maps,
        "perm_chunk_tables": perm_chunk_tables,
        "mask_in_one_6": tuple(mask_in_one_6),
        "pair_one_6": tuple(tuple(r) for r in pair_one_6),
        "pair_two_6": tuple(tuple(r) for r in pair_two_6),
        "prop_masks": prop_masks,
    }


def apply_perm_chunked(chunks_tbl: tuple, mask: int) -> int:
    res = 0
    for tbl in chunks_tbl:
        if mask & 0x1FF:
            res |= tbl[mask & 0x1FF]
        mask >>= 9
        if not mask:
            break
    return res


def make_canon_fn(T: dict):
    sh6 = (1, 1, 1, 1, 1, 1)
    aut6 = T["aut_perms"][sh6]
    perm_to_idx6 = {p: i for i, p in enumerate(aut6)}
    chunks_all = T["perm_chunk_tables"]
    auts_all = T["aut_perms"]
    m1_6 = T["mask_in_one_6"]
    p1_6 = T["pair_one_6"]
    p2_6 = T["pair_two_6"]
    all6_mask = (1 << 45) - 1

    def canon_mask(sh: tuple[int, ...], mask: int) -> tuple[int, tuple[int, ...]]:
        if mask == 0:
            return 0, auts_all[sh][0]
        if sh != sh6:
            ps = auts_all[sh]
            ct = chunks_all[sh]
            best_m = None
            best_p = None
            for p, c_tbl in zip(ps, ct):
                nm = apply_perm_chunked(c_tbl, mask)
                if best_m is None or nm < best_m:
                    best_m = nm
                    best_p = p
            return best_m, best_p

        if mask == all6_mask:
            return all6_mask, aut6[0]

        # Exact bucketed canonicalization via permutation-equivariant vertex scores
        s1 = [(mask & m1_6[v]).bit_count() for v in range(6)]
        scores = []
        for v in range(6):
            nbr_sigs = tuple(
                sorted(
                    (
                        (mask & p1_6[v][u]).bit_count(),
                        (mask & p2_6[v][u]).bit_count(),
                        s1[u],
                    )
                    for u in range(6)
                    if u != v
                )
            )
            scores.append((s1[v], nbr_sigs))

        # Order vertices by score ascending; ties form buckets
        verts = sorted(range(6), key=lambda v: scores[v])
        buckets = []
        cur = [verts[0]]
        for v in verts[1:]:
            if scores[v] == scores[cur[-1]]:
                cur.append(v)
            else:
                buckets.append(cur)
                cur = [v]
        buckets.append(cur)

        # All perms mapping bucket j into the j-th contiguous slot range
        if all(len(b) == 1 for b in buckets):
            # Unique labeling
            # new_label = p[old_label], where verts[new_label] = old_label
            p = [0] * 6
            for new_i, old_v in enumerate(verts):
                p[old_v] = new_i
            p_tup = tuple(p)
            ct6 = chunks_all[sh6][perm_to_idx6[p_tup]]
            return apply_perm_chunked(ct6, mask), p_tup

        bucket_perms = [list(permutations(b)) for b in buckets]
        best_m = None
        best_p = None
        ct6_all = chunks_all[sh6]
        for combo in product(*bucket_perms):
            # ordered old vertices at new positions 0..5
            ordered = []
            for seg in combo:
                ordered.extend(seg)
            p = [0] * 6
            for new_i, old_v in enumerate(ordered):
                p[old_v] = new_i
            p_tup = tuple(p)
            nm = apply_perm_chunked(ct6_all[perm_to_idx6[p_tup]], mask)
            if best_m is None or nm < best_m:
                best_m = nm
                best_p = p_tup
        return best_m, best_p

    return canon_mask


def step_mask(trans_entry: tuple, mask: int) -> int:
    out_masks = trans_entry[2]
    res = 0
    m = mask
    while m:
        lsb = m & -m
        idx = lsb.bit_length() - 1
        res |= out_masks[idx]
        m ^= lsb
    return res


def verify_canonicalizer_self_test(T: dict, canon_mask) -> dict:
    rng = random.Random(20261205)
    checks = 0
    for sh in SHAPES[1:]:
        num_st = len(T["states"][sh])
        full = (1 << num_st) - 1
        ps = T["aut_perms"][sh]
        ct = T["perm_chunk_tables"][sh]
        trials = 100 if sh == (1, 1, 1, 1, 1, 1) else 30
        for _ in range(trials):
            if sh == (1, 1, 1, 1, 1, 1):
                k_bits = rng.randint(1, 20)
                mask = 0
                for b in rng.sample(range(45), k_bits):
                    mask |= 1 << b
            else:
                mask = rng.randint(0, full)
            cm1, p1 = canon_mask(sh, mask)
            assert apply_perm_chunked(ct[ps.index(p1)], mask) == cm1
            q_idx = rng.randrange(len(ps))
            rot_mask = apply_perm_chunked(ct[q_idx], mask)
            cm2, p2 = canon_mask(sh, rot_mask)
            assert cm1 == cm2, f"Canonicalizer orbit mismatch on {sh}: {cm1} != {cm2}"
            assert apply_perm_chunked(ct[ps.index(p2)], rot_mask) == cm2
            checks += 1
    return {"canonicalizer_checks": checks, "status": "OK"}


def reconstruct_graph(key, parents: dict, T: dict) -> tuple[int, list[tuple[int, int]], list[int]]:
    # Trace from root ((3,3), 1) down to key
    chain = []
    cur = key
    while parents[cur] is not None:
        prev_key, u, w, perm = parents[cur]
        chain.append((prev_key[0], u, w, perm))
        cur = prev_key
    chain.reverse()

    n = 2
    edges = [(0, 1)]
    frontier = [0, 1]  # frontier[canon_loc] = graph vertex id

    for prev_sh, u, w, perm in chain:
        target_sh, old_to_new_tup, _ = T["trans"][(prev_sh, u, w)]
        k_prev = len(prev_sh)
        v_new = n
        n += 1
        edges.append((frontier[u], v_new))
        edges.append((frontier[w], v_new))

        raw_F = [0] * len(target_sh)
        for old_i in range(k_prev):
            ni = old_to_new_tup[old_i]
            if ni >= 0:
                raw_F[ni] = frontier[old_i]
        raw_F[old_to_new_tup[k_prev]] = v_new

        # perm maps old local idx -> canon local idx
        new_F = [0] * len(target_sh)
        for old_ni, canon_ni in enumerate(perm):
            new_F[canon_ni] = raw_F[old_ni]
        frontier = new_F

    edges = normalize_edges(edges)
    return n, edges, frontier


def extract_frontier_state(
    n: int,
    edges: list[tuple[int, int]],
    colors: list[int],
    frontier: list[int],
    shape: tuple[int, ...],
    state_idx_map: dict,
) -> int:
    deg_c = [[0] * n, [0] * n]
    cnt = [0, 0]
    for idx, (u, v) in enumerate(edges):
        c = colors[idx]
        cnt[c] += 1
        deg_c[c][u] += 1
        deg_c[c][v] += 1

    assert (cnt[0] == n - 1 and cnt[1] == n - 2) or (cnt[1] == n - 1 and cnt[0] == n - 2)
    c_one = 0 if cnt[0] == n - 1 else 1
    c_two = 1 - c_one

    gid_to_loc = {gid: loc for loc, gid in enumerate(frontier)}
    one_eps = []
    for loc, gid in enumerate(frontier):
        need = 2 - deg_c[c_one][gid]
        assert need >= 0
        one_eps.extend([loc] * need)
    assert len(one_eps) == 2 and one_eps[0] < one_eps[1]
    one = (one_eps[0], one_eps[1])

    # Connected components in c_two
    adj2 = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        if colors[idx] == c_two:
            adj2[u].append(v)
            adj2[v].append(u)

    seen = [False] * n
    comp_pairs = []
    for start in range(n):
        if not seen[start]:
            stack = [start]
            seen[start] = True
            eps = []
            while stack:
                x = stack.pop()
                need = 2 - deg_c[c_two][x]
                if need > 0:
                    loc = gid_to_loc[x]
                    eps.extend([loc] * need)
                else:
                    assert need == 0
                for y in adj2[x]:
                    if not seen[y]:
                        seen[y] = True
                        stack.append(y)
            assert len(eps) == 2
            eps.sort()
            comp_pairs.append((eps[0], eps[1]))

    assert len(comp_pairs) == 2
    comp_pairs.sort()
    st = (one, (comp_pairs[0], comp_pairs[1]))
    return state_idx_map[st]


def enumerate_sat_frontier_mask(
    n: int,
    edges: list[tuple[int, int]],
    frontier: list[int],
    shape: tuple[int, ...],
    state_idx_map: dict,
) -> tuple[int, int]:
    S = IncrementalTwoLF(n, edges, solver_name="cadical195")
    sat_mask = 0
    sol_count = 0
    while True:
        sat, sol = S.solve()
        if not sat:
            break
        ok, msg = verify_2lf(n, edges, sol)
        assert ok, f"SAT solution failed verify_2lf: {msg}"
        sol_count += 1
        s_bit = extract_frontier_state(n, edges, sol, frontier, shape, state_idx_map)
        sat_mask |= 1 << s_bit
        # Block this exact coloring
        S.solver.add_clause([-(i + 1) if sol[i] == 0 else (i + 1) for i in range(len(edges))])
    return sat_mask, sol_count


def run_part1_sat_cross_check(T: dict, canon_mask) -> dict:
    # Small exact BFS up to depth n=7 collecting diverse graphs covering all 5 shapes
    root = ((3, 3), 1)
    parents = {root: None}
    depth = {root: 2}
    q = deque([root])
    picked_by_shape = {sh: [] for sh in SHAPES}
    picked_by_shape[(3, 3)].append(root)

    while q:
        cur = q.popleft()
        sh, mask = cur
        d = depth[cur]
        if d >= 7:
            continue
        for u, w in T["pairs"][sh]:
            tr = T["trans"][(sh, u, w)]
            target_sh = tr[0]
            raw_m = step_mask(tr, mask)
            cm, perm = canon_mask(target_sh, raw_m)
            nxt = (target_sh, cm)
            if nxt not in parents:
                parents[nxt] = (cur, u, w, perm)
                depth[nxt] = d + 1
                q.append(nxt)
                if len(picked_by_shape[target_sh]) < 10:
                    picked_by_shape[target_sh].append(nxt)

    checked = 0
    total_sols = 0
    per_shape_checked = {}
    for sh in SHAPES:
        cnt = 0
        for key in picked_by_shape[sh]:
            n, edges, frontier = reconstruct_graph(key, parents, T)
            is_2d, _ = is_2_degenerate(n, edges)
            assert is_2d
            assert len(edges) == 2 * n - 3
            deg = [0] * n
            for a, b in edges:
                deg[a] += 1
                deg[b] += 1
            assert max(deg) <= 4
            actual_defs = tuple(4 - deg[g] for g in frontier)
            assert actual_defs == sh, f"{actual_defs} != {sh}"
            sat_mask, nsols = enumerate_sat_frontier_mask(n, edges, frontier, sh, T["state_idx"][sh])
            assert sat_mask == key[1], f"SAT mask {sat_mask:#x} != automaton {key[1]:#x} for n={n}, sh={sh}"
            cnt += 1
            checked += 1
            total_sols += nsols
        per_shape_checked[str(sh)] = cnt

    return {
        "graphs_checked": checked,
        "total_2lf_solutions_enumerated": total_sols,
        "per_shape_checked": per_shape_checked,
        "bit_for_bit_match": True,
    }


def eval_properties(sh: tuple[int, ...], mask: int, pm: dict) -> dict:
    v2 = pm["v2"]
    plain_ok = mask != 0
    i1_failing_vs = [v for v in v2 if (mask & pm["v_bichrom"][v]) == 0]
    i1_forall_ok = len(i1_failing_vs) == 0
    i1_exists_ok = True if not v2 else (len(i1_failing_vs) < len(v2))
    failing_sigmas = [bits for bits, smask in pm["sigma_masks"].items() if (mask & smask) == 0]
    sign_no_mono_ok = len(failing_sigmas) == 0
    failing_pairs = [pr for pr, pmask in pm["pair_bichrom"].items() if (mask & pmask) == 0]
    i2_pair_ok = len(failing_pairs) == 0
    return {
        "plain_ok": plain_ok,
        "i1_forall_ok": i1_forall_ok,
        "i1_exists_ok": i1_exists_ok,
        "sign_no_mono_ok": sign_no_mono_ok,
        "i2_pair_ok": i2_pair_ok,
        "i1_failing_vs": i1_failing_vs,
        "failing_sigmas": failing_sigmas,
        "failing_pairs": failing_pairs,
    }


def run_part2_bfs(T: dict, canon_mask, time_cap: float = 10.0, state_cap: int = 30000) -> dict:
    t0 = time.perf_counter()
    root = ((3, 3), 1)
    parents = {root: None}
    depth = {root: 2}
    q = deque([root])

    stats_by_shape = {
        sh: {"count": 0, "min_pop": None, "min_pop_key": None, "min_pop_n": None}
        for sh in SHAPES
    }
    failures = {
        "plain": [],
        "i1_exists": [],
        "i1_forall": [],
        "sign_no_mono": [],
        "i2_pair": [],
    }
    nonvacuous_counts = {"i1": 0, "sign": 0, "i2": 0}
    max_depth_reached = 2
    stop_reason = "closed"

    def record_node(key):
        sh, mask = key
        d = depth[key]
        pop = mask.bit_count()
        rec = stats_by_shape[sh]
        rec["count"] += 1
        if rec["min_pop"] is None or pop < rec["min_pop"]:
            rec["min_pop"] = pop
            rec["min_pop_key"] = key
            rec["min_pop_n"] = d
        pm = T["prop_masks"][sh]
        ev = eval_properties(sh, mask, pm)
        if pm["v2"]:
            nonvacuous_counts["i1"] += 1
            nonvacuous_counts["sign"] += 1
        if pm["pair_bichrom"]:
            nonvacuous_counts["i2"] += 1
        if not ev["plain_ok"] and len(failures["plain"]) < 10:
            failures["plain"].append((key, d, ev))
        if not ev["i1_exists_ok"] and len(failures["i1_exists"]) < 10:
            failures["i1_exists"].append((key, d, ev))
        if not ev["i1_forall_ok"] and len(failures["i1_forall"]) < 10:
            failures["i1_forall"].append((key, d, ev))
        if not ev["sign_no_mono_ok"] and len(failures["sign_no_mono"]) < 10:
            failures["sign_no_mono"].append((key, d, ev))
        if not ev["i2_pair_ok"] and len(failures["i2_pair"]) < 10:
            failures["i2_pair"].append((key, d, ev))
        return ev

    record_node(root)

    while q:
        if (len(parents) & 0xFF) == 0:
            if time.perf_counter() - t0 > time_cap:
                stop_reason = "time_cap"
                break
        if len(parents) >= state_cap:
            stop_reason = "state_cap"
            break

        cur = q.popleft()
        sh, mask = cur
        d = depth[cur]
        if d > max_depth_reached:
            max_depth_reached = d

        for u, w in T["pairs"][sh]:
            tr = T["trans"][(sh, u, w)]
            target_sh = tr[0]
            raw_m = step_mask(tr, mask)
            cm, perm = canon_mask(target_sh, raw_m)
            nxt = (target_sh, cm)
            if nxt not in parents:
                parents[nxt] = (cur, u, w, perm)
                depth[nxt] = d + 1
                ev = record_node(nxt)
                q.append(nxt)
                if not ev["plain_ok"]:
                    stop_reason = "plain_unsat_found"
                    break
        if stop_reason == "plain_unsat_found":
            break
    else:
        stop_reason = "closed"

    elapsed = time.perf_counter() - t0
    return {
        "elapsed_sec": round(elapsed, 3),
        "stop_reason": stop_reason,
        "states_discovered": len(parents),
        "queue_remaining": len(q),
        "max_depth_n": max_depth_reached,
        "nonvacuous_counts": nonvacuous_counts,
        "stats_by_shape": {
            str(sh): {k: (v if k != "min_pop_key" else (str(v[0]), hex(v[1])) if v else None) for k, v in rec.items()}
            for sh, rec in stats_by_shape.items()
        },
        "raw_stats_by_shape": stats_by_shape,
        "failures": failures,
        "parents": parents,
    }


def run_part3_best_first_subsumption(T: dict, canon_mask, time_cap: float = 8.0, state_cap: int = 15000) -> dict:
    t0 = time.perf_counter()
    root = ((3, 3), 1)
    parents = {root: None}
    depth = {root: 2}
    # Minimal canonical masks seen per shape; also track orbit-subsumption for sh != (1,1,1,1,1,1) and small masks
    seen_canon = {root}
    antichain_by_shape = {sh: [] for sh in SHAPES}
    antichain_by_shape[(3, 3)].append(1)

    heap = [(1, 2, root)]
    min_pop_by_shape = {sh: None for sh in SHAPES}
    min_pop_key_by_shape = {sh: None for sh in SHAPES}
    min_pop_by_shape[(3, 3)] = 1
    min_pop_key_by_shape[(3, 3)] = root

    failures = {
        "plain": [],
        "i1_exists": [],
        "i1_forall": [],
        "sign_no_mono": [],
        "i2_pair": [],
    }
    pruned_by_subsumption = 0
    expanded = 0
    stop_reason = "closed"

    def is_subsumed(sh: tuple[int, ...], cm: int, pop: int) -> bool:
        ac = antichain_by_shape[sh]
        # Fast direct canonical subset check + full orbit subset check for small groups
        if sh != (1, 1, 1, 1, 1, 1):
            ct = T["perm_chunk_tables"][sh]
            for prev_m in ac:
                if (prev_m & cm) == prev_m:
                    return True
            if len(ac) <= 300:
                for prev_m in ac:
                    if prev_m.bit_count() <= pop:
                        for c_tbl in ct:
                            rm = apply_perm_chunked(c_tbl, prev_m)
                            if (rm & cm) == rm:
                                return True
        else:
            # Canonical subset check (sound) + orbit check against very small popcount masks
            for prev_m in ac:
                if (prev_m & cm) == prev_m:
                    return True
            # Small-pop orbit check (pop <= 5) for tight pruning without quadratic blowup
            ct6 = T["perm_chunk_tables"][sh]
            for prev_m in ac:
                if prev_m.bit_count() <= min(4, pop):
                    for c_tbl in ct6:
                        rm = apply_perm_chunked(c_tbl, prev_m)
                        if (rm & cm) == rm:
                            return True
        return False

    while heap:
        if (expanded & 0x7F) == 0:
            if time.perf_counter() - t0 > time_cap:
                stop_reason = "time_cap"
                break
        if len(parents) >= state_cap:
            stop_reason = "state_cap"
            break

        pop_cur, d_cur, cur = heapq.heappop(heap)
        expanded += 1
        sh, mask = cur

        for u, w in T["pairs"][sh]:
            tr = T["trans"][(sh, u, w)]
            target_sh = tr[0]
            raw_m = step_mask(tr, mask)
            cm, perm = canon_mask(target_sh, raw_m)
            nxt = (target_sh, cm)
            if nxt in seen_canon:
                continue
            seen_canon.add(nxt)
            npop = cm.bit_count()
            if is_subsumed(target_sh, cm, npop):
                pruned_by_subsumption += 1
                continue

            parents[nxt] = (cur, u, w, perm)
            nd = d_cur + 1
            depth[nxt] = nd
            antichain_by_shape[target_sh].append(cm)

            if min_pop_by_shape[target_sh] is None or npop < min_pop_by_shape[target_sh]:
                min_pop_by_shape[target_sh] = npop
                min_pop_key_by_shape[target_sh] = nxt

            pm = T["prop_masks"][target_sh]
            ev = eval_properties(target_sh, cm, pm)
            if not ev["plain_ok"] and len(failures["plain"]) < 10:
                failures["plain"].append((nxt, nd, ev))
            if not ev["i1_exists_ok"] and len(failures["i1_exists"]) < 10:
                failures["i1_exists"].append((nxt, nd, ev))
            if not ev["i1_forall_ok"] and len(failures["i1_forall"]) < 10:
                failures["i1_forall"].append((nxt, nd, ev))
            if not ev["sign_no_mono_ok"] and len(failures["sign_no_mono"]) < 10:
                failures["sign_no_mono"].append((nxt, nd, ev))
            if not ev["i2_pair_ok"] and len(failures["i2_pair"]) < 10:
                failures["i2_pair"].append((nxt, nd, ev))

            heapq.heappush(heap, (npop, nd, nxt))
            if not ev["plain_ok"]:
                stop_reason = "plain_unsat_found"
                break
        if stop_reason == "plain_unsat_found":
            break
    else:
        stop_reason = "closed"

    elapsed = time.perf_counter() - t0
    return {
        "elapsed_sec": round(elapsed, 3),
        "stop_reason": stop_reason,
        "unsubsumed_states": len(parents),
        "expanded": expanded,
        "pruned_by_subsumption": pruned_by_subsumption,
        "heap_remaining": len(heap),
        "min_pop_by_shape": {str(sh): min_pop_by_shape[sh] for sh in SHAPES},
        "antichain_sizes": {str(sh): len(antichain_by_shape[sh]) for sh in SHAPES},
        "min_pop_key_by_shape": min_pop_key_by_shape,
        "failures": failures,
        "parents": parents,
    }


def verify_witness_with_glucose42(
    prop_name: str,
    key,
    d: int,
    ev: dict,
    parents: dict,
    T: dict,
) -> dict:
    sh, mask = key
    n, edges, frontier = reconstruct_graph(key, parents, T)
    assert n == d
    assert len(edges) == 2 * n - 3
    is_2d, _ = is_2_degenerate(n, edges)
    assert is_2d
    deg = [0] * n
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    assert max(deg) <= 4

    v2_gids = {loc: frontier[loc] for loc in T["prop_masks"][sh]["v2"]}
    rec = {
        "property": prop_name,
        "shape": str(sh),
        "mask_hex": hex(mask),
        "popcount": mask.bit_count(),
        "n": n,
        "m": len(edges),
        "is_2_degenerate": is_2d,
        "max_deg": max(deg),
        "frontier": frontier,
        "v2_vertices": list(v2_gids.values()),
        "edges": edges,
    }

    if prop_name == "plain":
        S = IncrementalTwoLF(n, edges, solver_name="glucose42")
        sat, _ = S.solve()
        rec["glucose42_sat"] = sat
        assert sat is False
    elif prop_name == "i1_forall":
        loc_v = ev["i1_failing_vs"][0]
        gid = v2_gids[loc_v]
        S = IncrementalTwoLF(n, edges, solver_name="glucose42")
        r_v, b_v = S.deg2_mono_vars(gid)
        S.solver.add_clause([-r_v])
        S.solver.add_clause([-b_v])
        sat, _ = S.solve()
        rec["tested_vertex"] = gid
        rec["glucose42_bichrom_sat"] = sat
        assert sat is False
    elif prop_name == "i1_exists":
        S = IncrementalTwoLF(n, edges, solver_name="glucose42")
        for loc_v in v2_gids:
            gid = v2_gids[loc_v]
            # Wait: to forbid ANY v2 being bichromatic, force each deg-2 vertex to be mono? No, i1_exists fails iff FOR EACH v, v cannot be bichrom, wait: or each single v individually fails!
            pass
        indiv = {}
        for loc_v, gid in v2_gids.items():
            S2 = IncrementalTwoLF(n, edges, solver_name="glucose42")
            r_v, b_v = S2.deg2_mono_vars(gid)
            S2.solver.add_clause([-r_v])
            S2.solver.add_clause([-b_v])
            sat, _ = S2.solve()
            assert sat is False
            indiv[str(gid)] = sat
        rec["glucose42_indiv_bichrom_sat"] = indiv
    elif prop_name == "sign_no_mono":
        bits = ev["failing_sigmas"][0]
        v2_locs = T["prop_masks"][sh]["v2"]
        sig_map = {frontier[loc]: b for loc, b in zip(v2_locs, bits)}
        S = IncrementalTwoLF(n, edges, solver_name="glucose42")
        for gid, s in sig_map.items():
            r_v, b_v = S.deg2_mono_vars(gid)
            S.solver.add_clause([-r_v] if s == 0 else [-b_v])
        sat, _ = S.solve()
        rec["failing_sigma"] = {str(k): v for k, v in sig_map.items()}
        rec["glucose42_sign_sat"] = sat
        assert sat is False
    elif prop_name == "i2_pair":
        l1, l2 = ev["failing_pairs"][0]
        g1, g2 = frontier[l1], frontier[l2]
        S = IncrementalTwoLF(n, edges, solver_name="glucose42")
        r1, b1 = S.deg2_mono_vars(g1)
        r2, b2 = S.deg2_mono_vars(g2)
        S.solver.add_clause([-r1])
        S.solver.add_clause([-b1])
        S.solver.add_clause([-r2])
        S.solver.add_clause([-b2])
        sat, _ = S.solve()
        rec["failing_pair"] = [g1, g2]
        rec["glucose42_pair_bichrom_sat"] = sat
        assert sat is False

    return rec


def verify_extremal_min_pop_witnesses(T: dict, stats_dict: dict, parents: dict, key_field: str) -> dict:
    out = {}
    for sh in SHAPES[1:]:
        rec = stats_dict[sh] if isinstance(stats_dict, dict) and sh in stats_dict else None
        key = rec["min_pop_key"] if rec and "min_pop_key" in rec else key_field[sh]
        if key is None:
            continue
        n, edges, frontier = reconstruct_graph(key, parents, T)
        is_2d, _ = is_2_degenerate(n, edges)
        assert is_2d
        assert len(edges) == 2 * n - 3
        deg = [0] * n
        for a, b in edges:
            deg[a] += 1
            deg[b] += 1
        assert max(deg) <= 4
        S = IncrementalTwoLF(n, edges, solver_name="glucose42")
        sat, sol = S.solve()
        assert sat == (key[1] != 0)
        if sat:
            ok, msg = verify_2lf(n, edges, sol)
            assert ok, msg
        out[str(sh)] = {
            "n": n,
            "m": len(edges),
            "popcount": key[1].bit_count(),
            "mask_hex": hex(key[1]),
            "max_deg": max(deg),
            "is_2_degenerate": is_2d,
            "glucose42_plain_sat": sat,
            "frontier": frontier,
            "edges": edges,
        }
    return out


def main():
    t0 = time.perf_counter()
    T = build_automaton_tables()
    canon_mask = make_canon_fn(T)
    t_prep = time.perf_counter()

    canon_self = verify_canonicalizer_self_test(T, canon_mask)
    part1 = run_part1_sat_cross_check(T, canon_mask)
    t_p1 = time.perf_counter()

    part2 = run_part2_bfs(T, canon_mask, time_cap=10.0, state_cap=30000)
    t_p2 = time.perf_counter()

    if part2["stop_reason"] == "closed":
        part3 = {"skipped": True, "reason": "Part 2 BFS already closed completely"}
        t_p3 = t_p2
    else:
        part3 = run_part3_best_first_subsumption(T, canon_mask, time_cap=8.0, state_cap=15000)
        t_p3 = time.perf_counter()

    # Part 4: verify all failures (up to 5 per property across Part 2 & Part 3) + min-popcount witnesses
    verified_failures = []
    seen_fail_keys = set()
    for src_name, src_fails, src_parents in [
        ("part2_bfs", part2["failures"], part2["parents"]),
        ("part3_subsumption", part3.get("failures", {}), part3.get("parents", {})),
    ]:
        for prop_name, items in src_fails.items():
            cnt = 0
            for key, d, ev in items:
                tag = (prop_name, key)
                if tag in seen_fail_keys:
                    continue
                seen_fail_keys.add(tag)
                vf = verify_witness_with_glucose42(prop_name, key, d, ev, src_parents, T)
                vf["source"] = src_name
                verified_failures.append(vf)
                cnt += 1
                if cnt >= 5:
                    break

    extremal_p2 = verify_extremal_min_pop_witnesses(T, part2["raw_stats_by_shape"], part2["parents"], {})
    extremal_p3 = (
        verify_extremal_min_pop_witnesses(T, {}, part3["parents"], part3["min_pop_key_by_shape"])
        if not part3.get("skipped")
        else {}
    )
    t_end = time.perf_counter()

    # Strip large internal parents dicts before serializing
    part2_summary = {
        k: v for k, v in part2.items() if k not in ("parents", "raw_stats_by_shape", "failures")
    }
    part2_summary["failure_counts"] = {k: len(v) for k, v in part2["failures"].items()}

    if part3.get("skipped"):
        part3_summary = part3
    else:
        part3_summary = {
            k: v for k, v in part3.items() if k not in ("parents", "min_pop_key_by_shape", "failures")
        }
        part3_summary["failure_counts"] = {k: len(v) for k, v in part3["failures"].items()}

    report = {
        "total_runtime_sec": round(t_end - t0, 3),
        "precompute_sec": round(t_prep - t0, 3),
        "part1_sec": round(t_p1 - t_prep, 3),
        "part2_sec": round(t_p2 - t_p1, 3),
        "part3_sec": round(t_p3 - t_p2, 3),
        "part4_sec": round(t_end - t_p3, 3),
        "canonicalizer_self_test": canon_self,
        "part1_sat_cross_check": part1,
        "part2_bfs": part2_summary,
        "part3_best_first_subsumption": part3_summary,
        "part4_verified_failures": verified_failures,
        "part4_extremal_part2": extremal_p2,
        "part4_extremal_part3": extremal_p3,
    }

    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    print(
        json.dumps(
            {
                "total_runtime_sec": report["total_runtime_sec"],
                "part1": part1,
                "part2": {
                    "stop_reason": part2_summary["stop_reason"],
                    "states_discovered": part2_summary["states_discovered"],
                    "max_depth_n": part2_summary["max_depth_n"],
                    "failure_counts": part2_summary["failure_counts"],
                    "min_pop": {k: v["min_pop"] for k, v in part2_summary["stats_by_shape"].items()},
                },
                "part3": (
                    part3_summary
                    if part3_summary.get("skipped")
                    else {
                        "stop_reason": part3_summary["stop_reason"],
                        "unsubsumed_states": part3_summary["unsubsumed_states"],
                        "pruned_by_subsumption": part3_summary["pruned_by_subsumption"],
                        "min_pop_by_shape": part3_summary["min_pop_by_shape"],
                        "failure_counts": part3_summary["failure_counts"],
                    }
                ),
                "verified_failures_count": len(verified_failures),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
