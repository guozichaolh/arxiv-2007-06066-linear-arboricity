import json
import os
import sys
import time
from itertools import product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exp_phase2_automaton import (
    SHAPES,
    apply_perm_chunked,
    build_automaton_tables,
    make_canon_fn,
    run_part2_bfs,
    step_mask,
)


OUT_PATH = os.path.join(
    os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
    "data",
    "max2deg_cert.json",
)


def compute_target_and_map(sh: tuple[int, ...], u: int, w: int) -> tuple[tuple[int, ...], list[int]]:
    k = len(sh)
    rem = list(sh)
    rem[u] -= 1
    rem[w] -= 1
    items = [(rem[i], i) for i in range(k) if rem[i] > 0] + [(2, k)]
    items.sort()
    target_sh = tuple(d for d, _ in items)
    o2n = [-1] * (k + 1)
    for new_i, (_, old_i) in enumerate(items):
        o2n[old_i] = new_i
    return target_sh, o2n


def norm_pstate(a: int, b: int, c: int, d: int, e: int, f: int) -> tuple[int, int, int, int, int, int]:
    if a > b:
        a, b = b, a
    assert a < b
    p1 = (c, d) if c <= d else (d, c)
    p2 = (e, f) if e <= f else (f, e)
    assert p1[0] != p2[0] and p1[0] != p2[1] and p1[1] != p2[0] and p1[1] != p2[1]
    if p1 > p2:
        p1, p2 = p2, p1
    return (a, b, p1[0], p1[1], p2[0], p2[1])


def perm_pstate(perm: list[int], st: tuple[int, int, int, int, int, int]) -> tuple[int, int, int, int, int, int]:
    a, b, c, d, e, f = st
    return norm_pstate(perm[a], perm[b], perm[c], perm[d], perm[e], perm[f])


def step_one_pstate(
    sh: tuple[int, ...],
    u: int,
    w: int,
    st: tuple[int, int, int, int, int, int],
) -> list[tuple[int, int, int, int, int, int]]:
    k = len(sh)
    _, o2n = compute_target_and_map(sh, u, w)
    vn = o2n[k]
    a, b, c, d, e, f = st
    one = (a, b)
    two = ((c, d), (e, f))
    out = []

    # Moves 1 & 2: one -> x1, two -> x2
    for x1, x2 in ((u, w), (w, u)):
        if x1 == one[0] or x1 == one[1]:
            other_one = one[1] if one[0] == x1 else one[0]
            for j in (0, 1):
                pj = two[j]
                pk = two[1 - j]
                if x2 == pj[0] or x2 == pj[1]:
                    other_two = pj[1] if pj[0] == x2 else pj[0]
                    na, nb = o2n[other_one], vn
                    nc, nd = o2n[other_two], vn
                    ne, nf = o2n[pk[0]], o2n[pk[1]]
                    assert na >= 0 and nc >= 0 and ne >= 0 and nf >= 0
                    out.append(norm_pstate(na, nb, nc, nd, ne, nf))

    # Move 3: both u and w in two across different components
    for j in (0, 1):
        pj = two[j]
        pk = two[1 - j]
        if (u == pj[0] or u == pj[1]) and (w == pk[0] or w == pk[1]):
            p_other = pj[1] if pj[0] == u else pj[0]
            q_other = pk[1] if pk[0] == w else pk[0]
            na, nb = o2n[p_other], o2n[q_other]
            nc, nd = o2n[one[0]], o2n[one[1]]
            ne, nf = vn, vn
            assert na >= 0 and nb >= 0 and nc >= 0 and nd >= 0
            out.append(norm_pstate(na, nb, nc, nd, ne, nf))

    return out


def main():
    t0 = time.perf_counter()
    T = build_automaton_tables()
    canon_mask = make_canon_fn(T)
    bfs = run_part2_bfs(T, canon_mask, time_cap=10.0, state_cap=30000)
    assert bfs["stop_reason"] == "closed"
    all_states = list(bfs["parents"].keys())
    assert len(all_states) == 33

    by_shape = {sh: [] for sh in SHAPES}
    for sh, mask in all_states:
        by_shape[sh].append(mask)

    minimal_nodes = []
    for sh in SHAPES:
        masks = by_shape[sh]
        ct = T["perm_chunk_tables"][sh]
        mins = []
        for m2 in masks:
            subsumed = False
            for m1 in masks:
                if m1 == m2 or m1.bit_count() > m2.bit_count():
                    continue
                for c_tbl in ct:
                    rm1 = apply_perm_chunked(c_tbl, m1)
                    if (rm1 & m2) == rm1:
                        subsumed = True
                        break
                if subsumed:
                    break
            if not subsumed:
                mins.append(m2)
        for m in sorted(mins, key=lambda x: (x.bit_count(), x)):
            minimal_nodes.append((sh, m))

    assert len(minimal_nodes) == 10, f"Expected 10 minimal nodes, got {len(minimal_nodes)}"

    node_records = []
    pstates_by_idx = []
    for idx, (sh, mask) in enumerate(minimal_nodes):
        st_list = T["states"][sh]
        pstates = []
        for b in range(len(st_list)):
            if (mask >> b) & 1:
                (a, bb), ((c, d), (e, f)) = st_list[b]
                pstates.append((a, bb, c, d, e, f))
        assert len(pstates) == mask.bit_count()
        pstates_by_idx.append(pstates)
        node_records.append(
            {
                "id": idx,
                "shape": list(sh),
                "mask_hex": hex(mask),
                "popcount": len(pstates),
                "pstates": [list(ps) for ps in pstates],
            }
        )

    transitions = []
    for i, (sh_i, mask_i) in enumerate(minimal_nodes):
        k = len(sh_i)
        for u in range(k):
            for w in range(u + 1, k):
                tr = T["trans"][(sh_i, u, w)]
                target_sh = tr[0]
                raw_out_mask = step_mask(tr, mask_i)
                ct_target = T["perm_chunk_tables"][target_sh]
                auts_target = T["aut_perms"][target_sh]

                matched = None
                for j, (sh_j, mask_j) in enumerate(minimal_nodes):
                    if sh_j != target_sh:
                        continue
                    for perm, c_tbl in zip(auts_target, ct_target):
                        rm = apply_perm_chunked(c_tbl, mask_j)
                        if (rm & raw_out_mask) == rm:
                            matched = (j, list(perm))
                            break
                    if matched is not None:
                        break
                assert matched is not None, f"No covering minimal state for ({i}, {u}, {w})"
                j, perm = matched
                transitions.append(
                    {
                        "from_id": i,
                        "u": u,
                        "w": w,
                        "to_id": j,
                        "target_shape": list(target_sh),
                        "perm": perm,
                    }
                )

    assert len(transitions) == 76, f"Expected 76 transitions, got {len(transitions)}"

    # Pure-PState independent verification (mirroring Lean 4 checker logic)
    for t in transitions:
        i = t["from_id"]
        u = t["u"]
        w = t["w"]
        j = t["to_id"]
        perm = t["perm"]
        sh_i = tuple(node_records[i]["shape"])
        sh_j = tuple(node_records[j]["shape"])
        target_sh, _ = compute_target_and_map(sh_i, u, w)
        assert sh_j == target_sh
        assert len(perm) == len(sh_j)
        assert sorted(perm) == list(range(len(sh_j)))
        assert all(sh_j[perm[v]] == sh_j[v] for v in range(len(sh_j)))

        step_set = set()
        for st in pstates_by_idx[i]:
            for nxt in step_one_pstate(sh_i, u, w, st):
                step_set.add(nxt)

        for st_j in pstates_by_idx[j]:
            mapped = perm_pstate(perm, st_j)
            assert mapped in step_set, f"Transition ({i},{u},{w})->{j} failed pure-PState check for {st_j}"

    # Verify Plain, I1, and SignNoMono on all 10 minimal nodes directly on pstates
    prop_checks = []
    for i, rec in enumerate(node_records):
        sh = tuple(rec["shape"])
        pstates = pstates_by_idx[i]
        assert len(pstates) > 0
        v2 = [v for v, d in enumerate(sh) if d == 2]
        i1_ok = all(any(v == st[0] or v == st[1] for st in pstates) for v in v2)
        assert i1_ok, f"I1 failed on node {i}"
        sign_ok = True
        if v2:
            for bits in product((0, 1), repeat=len(v2)):
                sig = dict(zip(v2, bits))
                found = False
                for _, _, c, d, e, f in pstates:
                    ok_a = True
                    ok_b = True
                    for x, y in ((c, d), (e, f)):
                        if x == y and x in sig:
                            if sig[x] != 1:
                                ok_a = False
                            if sig[x] != 0:
                                ok_b = False
                    if ok_a or ok_b:
                        found = True
                        break
                if not found:
                    sign_ok = False
                    break
        assert sign_ok, f"SignNoMono failed on node {i}"
        prop_checks.append(
            {
                "id": i,
                "shape": rec["shape"],
                "popcount": rec["popcount"],
                "plain_ok": True,
                "i1_ok": i1_ok,
                "sign_no_mono_ok": sign_ok,
            }
        )

    elapsed = round(time.perf_counter() - t0, 3)
    cert = {
        "runtime_sec": elapsed,
        "num_minimal_nodes": len(node_records),
        "num_transitions": len(transitions),
        "all_76_verified": True,
        "all_10_plain_I1_SignNoMono_verified": True,
        "perm_convention": "perm maps target node j canonical index v -> raw_out vertex index perm[v]",
        "prop_checks": prop_checks,
        "nodes": node_records,
        "transitions": transitions,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2)

    print(
        json.dumps(
            {
                "runtime_sec": elapsed,
                "num_minimal_nodes": cert["num_minimal_nodes"],
                "num_transitions": cert["num_transitions"],
                "all_76_verified": cert["all_76_verified"],
                "all_10_plain_I1_SignNoMono_verified": cert["all_10_plain_I1_SignNoMono_verified"],
                "node_sizes": [(r["id"], r["shape"], r["popcount"]) for r in node_records],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
