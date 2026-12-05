# Phase 2 Research Progress Report (`arxiv-2007.06066`)

> **Problem**: Open conjecture of Basavaraju, Bishnu, Francis, and Pattanayak (*arXiv:2007.06066*), formalized as `OMA.S_arxiv_2007_06066.main`:
> For every $2$-degenerate graph $G$ with $\Delta(G) \in \{3, 4\}$, $\operatorname{la}(G) = 2$.
> *(Recall Phase 1 already proved $\Delta = 3$ unconditionally in Lean 4 and reduced the full $\Delta \in \{3, 4\}$ theorem to `I1Prop` via `Arxiv200706066Bridge.main_of_I1`.)*

---

## 1. Main Structural Breakthrough: Exact 33-State Closure & 10-State Minimal Antichain for Maximal 2-Degenerate Graphs

Let $\mathcal{M}$ denote the infinite class of all **maximal $2$-degenerate graphs** on $n \ge 2$ vertices with $\Delta(G) \le 4$ ($|E(G)| = 2n - 3$, equivalently constructible from $G_2 = K_2$ by repeatedly adding a vertex $v_{t+1}$ adjacent to two distinct frontier vertices $u, w \in F_t = \{v : d_t(v) < 4\}$).

### 1.1 Exact Finite-State Frontier Compression (`exp_phase2_automaton.py`, `exp_phase2_automaton.json`)

- **Edge-count rigidity**: For every $2$-linear-forest coloring $(R, B)$ of $G_t \in \mathcal{M}$, $|E(R)| + |E(B)| = 2n - 3$ and each linear forest has $\le n - 1$ edges, so one color class $C_1$ is a **Hamiltonian path** ($n - 1$ edges, $1$ endpoint pair `one = (a, b)`) and the other color class $C_2$ is a **2-component linear forest** ($n - 2$ edges, $2$ vertex-disjoint endpoint pairs `two = ((c, d), (e, f))`, allowing `(v, v)` for isolated vertices).
- **Deficiency conservation**: $\sum_{v \in F_t} (4 - d_t(v)) = 6$, yielding only $5$ sorted frontier deficiency shapes: `(3,3)` ($1$ state), `(2,2,2)` ($3$ states), `(1,1,2,2)` ($8$ states), `(1,1,1,1,2)` ($18$ states), and `(1,1,1,1,1,1)` ($45$ states).
- **Exact transition automaton (`0.688s` total runtime)**:
  - Canonicalizer passed `190/190` random orbit-invariance self-tests.
  - **Bit-for-bit SAT cross-verification (`part1_sat_cross_check`)**: Across `15` graphs up to $n = 7$ spanning all reachable shapes and `458` exhaustively enumerated $2$-linear forests (`cadical195`), the automaton bitmasks match the SAT-realized frontier states **bit-for-bit** (`bit_for_bit_match: true`).
  - **Complete finite BFS closure (`part2_bfs`)**: Starting from $K_2$ (`(3,3), 0x1`), exact BFS **terminates cleanly (`stop_reason: "closed"`)** in `0.001s` at `max_depth_n = 10` with only **`33` reachable canonical states**:
    - `(3, 3)`: `1` state (`min_pop = 1` at $n = 2$)
    - `(2, 2, 2)`: `1` state (`min_pop = 3` at $n = 3$, `0x7`)
    - `(1, 1, 2, 2)`: `3` states (`min_pop = 6` at $n = 4$, `0xde`)
    - `(1, 1, 1, 1, 2)`: `28` states (`min_pop = 13` at $n = 5$, `0x1ddb7`)
    - `(1, 1, 1, 1, 1, 1)`: **`0` states** (provably unreachable: creating six `1`s requires picking two `2`s from `(1,1,1,1,2)`, which only contains one `2`).

### 1.2 Verified Consequences Across All 33 Closed States (`exp_phase2_invariants_v3.json`)

Every $G \in \mathcal{M}$ of any size $n \ge 2$ satisfies (with `0` failures across all `33` states, and extremal witnesses independently verified with `glucose42`):

| Property | Non-vacuous States | Passed | Failed |
|---|---:|---:|---:|
| `plain` (existence of 2-LF: Hamiltonian path + 2-path LF) | 33 | 33 | 0 |
| `I1_exists` & `I1_forall` (every deg-2 vertex can be bichromatic) | 32 | 32 | 0 |
| `SignNoMono` (all $\sigma \in \{0,1\}^{|V_2|}$ avoids monochromatic $\sigma(v)$ at deg-2) | 32 | 32 | 0 |
| `I2_pair` (any 2 deg-2 vertices simultaneously bichromatic) | 4 | 4 | 0 |
| `DiffSlot` / `SameSlot` / `SameSlot_NoPath` on all pairs in $V_3$ | 31 | 31 | 0 |
| `FreeFromV3` (every $u \in V_3$ pairs with a $V_2$ vertex in some 2-LF) | 31 | 31 | 0 |
| `Prescribe3Slots` (all 4 relative colorings on any triple in $V_3$) | 28 | 28 | 0 |
| `Forbid2Pairs` & `Forbid3Pairs` on $V_3$ | 28 | 28 | 0 |
| `Prescribe4Slots` on `(1,1,1,1,2)` | 28 | 0 | 28 |

- **Exact `Prescribe4Slots` signature**: `(0, 0, 0, 0)` (all $4$ vertices of $V_3$ taking open slots in $C_2$) fails `28/28` because $|one| = 2$ and $|V_2| = 1$ forces at least one vertex of $V_3$ into `one`; all remaining $7$ non-trivial patterns `(0,0,0,1)` through `(0,1,1,1)` hold **`28/28`**.
- **10-State Orbit-Minimal Closed Antichain**: Under `Aut(shape)`-orbit inclusion, the $33$ states compress to just **`10` minimal states** (`(3,3): 1 [0x1]`, `(2,2,2): 1 [0x7]`, `(1,1,2,2): 2 [0x7e, 0xde]`, `(1,1,1,1,2): 6 [0x1bd6f, 0x1ddb7, 0x1bbdf, 0x1bbfb, 0x1bdf7, 0x1d5ff]`), verified **closed** across all **`76` transitions** (`minimal_antichain_closure_verified: true`).

---

## 2. Structural Reduction for Non-Maximal 2-Degenerate Graphs: Universal Greedy Extension Lemma

For general (non-maximal, $|E(G)| < 2n - 3$) $2$-degenerate graphs with $\Delta(G) \le 4$:
Let $v$ be a degree-2 vertex with neighbors $u \ne w$, and suppose $G - v$ admits a $2$-linear-forest coloring $(R, B)$. Since $\Delta(G) \le 4$, $\deg_{G-v}(u), \deg_{G-v}(w) \le 3$:
1. **If $\deg_{G-v}(u) \le 2$ (or $\deg_{G-v}(w) \le 2$)**: Since $\deg_{G-v}(w) \le 3$, pick an open color $c_w \in \{R, B\}$ at $w$ with $\deg_{c_w}(w) \le 1$. If $\deg_{1-c_w}(u) \le 1$, color $(w,v)$ with $c_w$ and $(u,v)$ with $1-c_w$ (always degree $\le 2$ and acyclic since $v$ has degree $1$ in each color). Otherwise $\deg_{1-c_w}(u) = 2$, hence $\deg_{G-v}(u) = 2$ and $\deg_{c_w}(u) = 0$; coloring both $(u,v)$ and $(w,v)$ with $c_w$ attaches an isolated vertex $u$ to $w$ in $c_w$, which preserves degree $\le 2$ and acyclicity.
2. **If $\deg_{G-v}(u) = \deg_{G-v}(w) = 3$**: Each of $u, w$ has a unique open slot color $s(u), s(w) \in \{R, B\}$. Extension succeeds iff either $s(u) \ne s(w)$ (`DiffSlot(u, w)`), or $s(u) = s(w) = s$ and $u, w$ do not lie in the same path component of color $s$ (`SameSlot_NoPath(u, w)`).

Hence **any obstacle to extending across a minimal counterexample is localized exclusively to pairs $(u, w)$ of degree-3 neighbors of a degree-2 vertex that force identical slot colors in the same monochromatic path component**.

---

## 3. Non-Maximal Computational Boundary (`0` Failures Found Across All Stronger Invariants)

1. **Discovery & Adversarial Probes** (`exp_phase2_probe.json`, `6.56s`; `exp_phase2_adversarial.json`, `1.77s`):
   - `SignNoMono` (`1211/1211` in `probe`, `1460/1460` in `S1`, `2758/2758` in `S2`), `NoBlueMono_plus_I1` (`482/482`), `NoBlueMono_plus_I2` (`424/424`), `ForbidSamePair_plus_I1` (`299/299`), and `S3` pair/triple path avoidance (`C4_both: 218/218`, `K13_both: 127/127`, `K23_both: 91/91`, `K33_both: 91/91`, `Tree_both: 412/412`, `MaxDeg2_both: 122/122`): **`0` failures** on all connected test graphs (with sanity control `CTRL_2xk23e_disjoint` failing `S3ctrl_K33_both` as expected).
2. **Wired 2-Port `SignNoMono` Logic Gates** (`exp_phase2_gates.py`, `exp_phase2_gates.json`, `1.949s`):
   - Constructed exact 2-port `SignNoMono` gadgets `M(1,1,1)` (forbids `RR`), `M(0,0,0)` (forbids `BB`), `D(0,1)` (forbids `BR`), `D(1,0)` (forbids `RB`), truth tables cross-checked with both `cadical195` and `glucose42`.
   - Across `2,329` wired $2$-degenerate $\Delta \le 4$ gate networks (`K_3`, `K_4-e`, `C_4`, `V_1`, `K_2`, `P_3`, `K_{1,3}`, `3-sun`, random cores $n \le 8$, pure-`M111` `NoBlueMono` networks `167/167`, partial gates): **`2,329 / 2,329` SAT** (`0` failures).
3. **Non-Maximal Slot-Color Benchmark & Adversarial Search** (`exp_phase2_invariants_v3.py`, `exp_phase2_invariants_v3.json`, `6.031s`):
   - Across `152` structured + random non-maximal $2$-degenerate $\Delta \le 4$ graphs (`slot_var_sanity_sols_checked: 60`) plus `1,450` dense adversarial graphs (`max_v4_ratio: 0.783`):
     - `DiffSlot`: `846/846` (Part 2) + `8,606/8,606` (Part 3) = **`9,452 / 9,452`** (`0` failures)
     - `SameSlot`: `846/846` + `8,606/8,606` = **`9,452 / 9,452`** (`0` failures)
     - `Prescribe3Slots`: `1,968/1,968` + `15,952/15,952` = **`17,920 / 17,920`** (`0` failures)
     - `DiffSlot_plus_I1`: **`1,722 / 1,722`** (`0` failures)
     - `DiffSlot_plus_NoBlueMono`: **`739 / 739`** (`0` failures)
     - `OrderedSlot_plus_NoBlueMono`: **`1,478 / 1,478`** (`0` failures)
     - `DiffSlot_plus_SignNoMono`: **`2,800 / 2,800`** (`0` failures)

---

## 4. Next Steps

1. Generate the machine-verified `10`-state / `76`-transition certificate (`data/max2deg_cert.json`) and formalize the full **Maximal 2-Degenerate $\Delta \le 4$ Theorem** unconditionally in Lean 4 (`lean/MaximalTwoDegenerate.lean`).
2. Attack the **general non-maximal inductive invariant** (`Prescribe3Slots` / `SameSlot_NoPath` / `OrderedSlot_plus_NoBlueMono` / 2-deg-preserving augmentation or discharging) to close `I1Prop` and complete `OMA.S_arxiv_2007_06066.main`.
