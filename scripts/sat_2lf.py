import sys
from collections import deque

sys.path.insert(0, "E:/oma/pylibs")
from pysat.solvers import Cadical195


def adj_list(n: int, edges):
    adj = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    return adj


def normalize_edges(edges):
    out = []
    seen = set()
    for u, v in edges:
        if u == v:
            raise ValueError(f"Self-loop ({u}, {v})")
        a, b = (u, v) if u < v else (v, u)
        if (a, b) not in seen:
            seen.add((a, b))
            out.append((a, b))
    return out


def is_2_degenerate(n: int, edges):
    """Return (True, peel_order) if 2-degenerate, else (False, remaining_vertices)."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    deg = [len(adj[v]) for v in range(n)]
    alive = [True] * n
    q = deque(v for v in range(n) if deg[v] <= 2)
    order = []
    while q:
        v = q.popleft()
        if not alive[v]:
            continue
        alive[v] = False
        order.append(v)
        for w in list(adj[v]):
            if alive[w]:
                adj[w].remove(v)
                deg[w] -= 1
                if deg[w] <= 2:
                    q.append(w)
    if len(order) == n:
        return True, order
    rem = [v for v in range(n) if alive[v]]
    return False, rem


def find_mono_cycles(n: int, edges, colors):
    """Return list of edge-index lists for any cycle in color 0 or color 1."""
    cycles = []
    for c in (0, 1):
        adj = [[] for _ in range(n)]
        for idx, (u, v) in enumerate(edges):
            if colors[idx] == c:
                adj[u].append((v, idx))
                adj[v].append((u, idx))
        state = [0] * n  # 0=unvisited, 1=visiting, 2=done
        parent_v = [-1] * n
        parent_e = [-1] * n
        for start in range(n):
            if state[start] != 0 or not adj[start]:
                continue
            stack = [(start, 0)]
            state[start] = 1
            while stack:
                u, pos = stack[-1]
                if pos < len(adj[u]):
                    stack[-1] = (u, pos + 1)
                    v, eidx = adj[u][pos]
                    if eidx == parent_e[u]:
                        continue
                    if state[v] == 0:
                        parent_v[v] = u
                        parent_e[v] = eidx
                        state[v] = 1
                        stack.append((v, 0))
                    elif state[v] == 1:
                        # Back edge u -> v closes a cycle
                        cyc = [eidx]
                        cur = u
                        while cur != v and cur != -1:
                            cyc.append(parent_e[cur])
                            cur = parent_v[cur]
                        cycles.append((c, cyc))
                        return cycles  # one cycle per solve is fast, or find more
                else:
                    state[u] = 2
                    stack.pop()
    return cycles


def find_all_mono_cycles(n: int, edges, colors):
    """Find disjoint cycles across components in both colors."""
    cycles = []
    for c in (0, 1):
        adj = [[] for _ in range(n)]
        for idx, (u, v) in enumerate(edges):
            if colors[idx] == c:
                adj[u].append((v, idx))
                adj[v].append((u, idx))
        visited = [False] * n
        for start in range(n):
            if visited[start] or not adj[start]:
                continue
            # Component has max deg <= 2, so every component is either a path or a cycle!
            # Collect component vertices and edges
            comp_v = []
            comp_e = set()
            q = deque([start])
            visited[start] = True
            while q:
                u = q.popleft()
                comp_v.append(u)
                for v, eidx in adj[u]:
                    comp_e.add(eidx)
                    if not visited[v]:
                        visited[v] = True
                        q.append(v)
            if len(comp_e) >= len(comp_v):
                # Must contain a cycle (if max deg <= 2 and |E| == |V| it IS a cycle;
                # if a vertex has deg >= 3 we still fall back to DFS cycle finder)
                if all(len(adj[v]) == 2 for v in comp_v):
                    cycles.append((c, list(comp_e)))
                else:
                    return find_mono_cycles(n, edges, colors)
    return cycles


def verify_2lf(n: int, edges, colors):
    """Independent verifier: returns (True, 'ok') or (False, reason)."""
    if len(colors) != len(edges):
        return False, "wrong coloring length"
    for c in (0, 1):
        deg = [0] * n
        adj = [[] for _ in range(n)]
        for idx, (u, v) in enumerate(edges):
            if colors[idx] == c:
                deg[u] += 1
                deg[v] += 1
                adj[u].append((v, idx))
                adj[v].append((u, idx))
        for v in range(n):
            if deg[v] > 2:
                return False, f"vertex {v} has degree {deg[v]} > 2 in color {c}"
        vis = [False] * n
        for s in range(n):
            if vis[s] or not adj[s]:
                continue
            # Check component edge count < vertex count (tree/path)
            cv = 0
            ce = set()
            q = deque([s])
            vis[s] = True
            while q:
                u = q.popleft()
                cv += 1
                for w, eidx in adj[u]:
                    ce.add(eidx)
                    if not vis[w]:
                        vis[w] = True
                        q.append(w)
            if len(ce) >= cv:
                return False, f"cycle detected in color {c}"
    return True, "ok"


class IncrementalTwoLF:
    """Reusable SAT solver for 2-linear-coloring of a fixed graph G=(V, E)."""

    def __init__(self, n: int, edges, solver_name="cadical195"):
        self.n = n
        self.edges = normalize_edges(edges)
        self.m = len(self.edges)
        self.adj = adj_list(n, self.edges)
        self.edge_map = {e: idx for idx, e in enumerate(self.edges)}
        if solver_name == "cadical195":
            self.solver = Cadical195()
        else:
            from pysat.solvers import Solver
            self.solver = Solver(name=solver_name)
        self.next_var = self.m + 1
        self._mono_vars = {}  # v -> (r_v, b_v)
        self._init_degree_clauses()

    def _new_var(self):
        v = self.next_var
        self.next_var += 1
        return v

    def _init_degree_clauses(self):
        for v in range(self.n):
            evars = [eidx + 1 for _, eidx in self.adj[v]]
            d = len(evars)
            if d > 4:
                # Impossible for any 2-linear coloring if Delta > 4
                self.solver.add_clause([])
                return
            if d == 3:
                a, b, c = evars
                self.solver.add_clause([-a, -b, -c])
                self.solver.add_clause([a, b, c])
            elif d == 4:
                for i in range(4):
                    triple = [evars[j] for j in range(4) if j != i]
                    self.solver.add_clause([-x for x in triple])
                    self.solver.add_clause([x for x in triple])

    def deg2_mono_vars(self, v: int):
        """Return (r_v, b_v) where r_v <=> both edges Red, b_v <=> both edges Blue."""
        if v in self._mono_vars:
            return self._mono_vars[v]
        if len(self.adj[v]) != 2:
            raise ValueError(f"Vertex {v} has degree {len(self.adj[v])} != 2")
        a = self.adj[v][0][1] + 1
        b = self.adj[v][1][1] + 1
        r_v = self._new_var()
        b_v = self._new_var()
        # r_v <=> a & b
        self.solver.add_clause([-r_v, a])
        self.solver.add_clause([-r_v, b])
        self.solver.add_clause([r_v, -a, -b])
        # b_v <=> -a & -b
        self.solver.add_clause([-b_v, -a])
        self.solver.add_clause([-b_v, -b])
        self.solver.add_clause([b_v, a, b])
        self._mono_vars[v] = (r_v, b_v)
        return r_v, b_v

    def add_bichrom_deg2_clause(self, v: int, act_var: int = None):
        """Force deg-2 vertex v to be bichromatic (if act_var is True)."""
        a = self.adj[v][0][1] + 1
        b = self.adj[v][1][1] + 1
        if act_var is None:
            self.solver.add_clause([a, b])
            self.solver.add_clause([-a, -b])
        else:
            self.solver.add_clause([-act_var, a, b])
            self.solver.add_clause([-act_var, -a, -b])

    def add_pair_forbid(self, u: int, v: int, mode: str, act_var: int):
        """
        mode in {'same', 'opp', 'both'}:
        - 'same': forbid (u mono red & v mono red) and (u mono blue & v mono blue)
        - 'opp':  forbid (u mono red & v mono blue) and (u mono blue & v mono red)
        - 'both': forbid both u and v monochromatic (any colors)
        """
        ru, bu = self.deg2_mono_vars(u)
        rv, bv = self.deg2_mono_vars(v)
        if mode in ("same", "both"):
            self.solver.add_clause([-act_var, -ru, -rv])
            self.solver.add_clause([-act_var, -bu, -bv])
        if mode in ("opp", "both"):
            self.solver.add_clause([-act_var, -ru, -bv])
            self.solver.add_clause([-act_var, -bu, -rv])
        if mode not in ("same", "opp", "both"):
            raise ValueError(f"Invalid mode: {mode}")

    def solve(self, assumptions=None, extra_checker=None):
        """
        Solve with optional assumptions and optional extra_checker(colors) -> list_of_blocking_clauses.
        Returns (True, colors) or (False, None).
        """
        assump = list(assumptions) if assumptions else []
        while True:
            sat = self.solver.solve(assumptions=assump)
            if not sat:
                return False, None
            model = self.solver.get_model()
            val_map = {abs(lit): (lit > 0) for lit in model}
            colors = [0 if val_map.get(i + 1, True) else 1 for i in range(self.m)]
            cycles = find_all_mono_cycles(self.n, self.edges, colors)
            if cycles:
                for c, cyc in cycles:
                    if c == 0:
                        self.solver.add_clause([-(eidx + 1) for eidx in cyc])
                    else:
                        self.solver.add_clause([+(eidx + 1) for eidx in cyc])
                continue
            if extra_checker is not None:
                blocks = extra_checker(colors)
                if blocks:
                    for cl in blocks:
                        self.solver.add_clause(cl)
                    continue
            ok, msg = verify_2lf(self.n, self.edges, colors)
            if not ok:
                raise RuntimeError(f"Internal error: solver returned invalid 2LF: {msg}")
            return True, colors

    def close(self):
        self.solver.delete()

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc, tb):
        self.close()


def solve_2lf(n: int, edges, forced_edges=None):
    """One-shot solver for plain 2-linear coloring (optionally fixing some edge colors)."""
    with IncrementalTwoLF(n, edges) as S:
        assump = []
        if forced_edges:
            for (u, v), col in forced_edges.items():
                a, b = (u, v) if u < v else (v, u)
                eidx = S.edge_map[(a, b)]
                assump.append((eidx + 1) if col == 0 else -(eidx + 1))
        return S.solve(assumptions=assump)


def _run_tests():
    # 1. K4: 4 vertices, 6 edges, 3-regular -> SAT
    k4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    assert is_2_degenerate(4, k4)[0] is False
    sat, col = solve_2lf(4, k4)
    assert sat is True and verify_2lf(4, k4, col)[0]

    # 2. K5: 5 vertices, 10 edges, 4-regular -> UNSAT
    k5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    sat, _ = solve_2lf(5, k5)
    assert sat is False

    # 3. K_{2,3} + hub edge: 5 vertices, 2-degenerate, Delta=4 -> SAT
    k23e = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    assert is_2_degenerate(5, k23e)[0] is True
    sat, col = solve_2lf(5, k23e)
    assert sat is True and verify_2lf(5, k23e, col)[0]

    # 4. Twin-C4 expanded K5 (20 vertices, 30 edges, 2-degenerate, Delta=4)
    # 5 hubs (0..4), for each pair i<j add 2 vertices? Wait: K5 has deg 4.
    # Replace each edge of K5 by a twin-C4? No, @LDJAI replaced each vertex of K5 by a twin-C4!
    # Check 2-degenerate K5-of-twin-C4: 5 twin-C4s (each 4 vertices: two deg-4 hubs a,b and two deg-2 twins c,d;
    # wait each twin C4 has 4 external ports: 2 on a, 2 on b; 5*4 = 20 external ports, 10 K5 edges -> 20 vertices, 30 edges!)
    # Actually let's test a twin-C4 on 5 hubs or test K_{2,3}+e forced mono behavior:
    # In K_{2,3}+e (hubs 0,1, twins 2,3,4), can 0 and 1 BOTH be monochromatic? No, 0-1 is an edge!
    # Wait: in K_{2,3} (without 0-1), hubs 0,1 have deg 3; if we attach two deg-1 leaves to 0 and 1,
    # wait: in K_{2,3}, 2,3,4 have deg 2. Test if all three of 2,3,4 can be bichromatic simultaneously!
    k23 = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    with IncrementalTwoLF(5, k23) as S:
        act = S._new_var()
        for u in (2, 3, 4):
            S.add_bichrom_deg2_clause(u, act_var=act)
        sat3, col3 = S.solve(assumptions=[act])
        # 2,3,4 bichromatic => each of 0,1 gets 3 half-edges, wait total deg=3, 3 edges per color! Impossible without >2?
        # Wait: if 2,3,4 are bichromatic, 0 gets >=1 Red and 1 gets >=1 Red? Actually each of 2,3,4 sends 1 Red and 1 Blue to {0,1}.
        # Can 0 get 2 Red + 1 Blue and 1 get 1 Red + 2 Blue? Yes! 3+3=6 edges, 3 Red 3 Blue!
        assert sat3 is True

    # Test K5 expanded by 5 twin-C4s (each vertex i in 0..4 becomes hubs (4i, 4i+1) and deg-2 twins (4i+2, 4i+3)):
    # Wait: twin C4 has hubs A, B with internal edges (A,C),(A,D),(B,C),(B,D) and 2 external ports at A, 2 at B.
    # Connect K5 edges across the 5 gadgets! Wait: in a twin C4, C and D are deg-2, so after removing C,D, A and B have deg 2 -> 2-degenerate!
    twin_edges = []
    for i in range(5):
        a, b, c, d = 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3
        twin_edges.extend([(a, c), (a, d), (b, c), (b, d)])
    # Pair the 10 edges of K5: at vertex i, partner vertices are (i+1,i+2) on hub a, (i+3,i+4) on hub b
    # Specifically connect i-th gadget to j-th gadget for each i<j
    for i in range(5):
        for j in range(i + 1, 5):
            # pick hub a if (j-i)%5 in {1,2} else hub b on i, and symmetrically on j
            hi = 4 * i if ((j - i) % 5 in (1, 2)) else 4 * i + 1
            hj = 4 * j if ((i - j) % 5 in (1, 2)) else 4 * j + 1
            twin_edges.append((hi, hj))
    assert len(twin_edges) == 30
    assert is_2_degenerate(20, twin_edges)[0] is True
    sat_tc4, col_tc4 = solve_2lf(20, twin_edges)
    assert sat_tc4 is True and verify_2lf(20, twin_edges, col_tc4)[0]

    print("All sat_2lf unit tests PASSED!")


if __name__ == "__main__":
    _run_tests()
