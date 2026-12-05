# arXiv:2007.06066 — Linear Arboricity of 2-Degenerate Graphs with $\Delta \in \{3, 4\}$

Formalization in **Lean 4** (v4.33.1) and structural/SAT investigation attacking the open conjecture of Manu Basavaraju, Arijit Bishnu, Mathew Francis, and Drimit Pattanayak (*The linear arboricity conjecture for graphs of low degeneracy*, [arXiv:2007.06066](https://arxiv.org/abs/2007.06066)), tracked as [`OMA.S_arxiv_2007_06066.main`](https://lefttosolve.com/p/arxiv-2007.06066):

> Every finite $2$-degenerate graph $G$ with $\Delta(G) \in \{3, 4\}$ satisfies $\operatorname{la}(G) = 2$.

---

## Current Status (In Progress)

| Component | Status | Verification |
|---|---|---|
| $\Delta = 3$ case (`delta_three_case`) | **PROVED** | **Lean 4 kernel-verified** (`sorry`-free; axioms only `propext`, `Classical.choice`, `Quot.sound`) |
| Minimal counterexample reduction (`main_of_I1`) | **PROVED** | **Lean 4 kernel-verified** (`sorry`-free; axioms only `propext`, `Classical.choice`, `Quot.sound`) |
| **Maximal 2-degenerate** ($m = 2n-3, n \ge 2, \Delta \in \{3, 4\}$) + `I1` | **PROVED** | **Lean 4 kernel-verified** (`sorry`-free; axioms only `propext`, `Classical.choice`, `Quot.sound`) |
| **Bipartite 2-degenerate** ($\Delta \in \{3, 4\}$) | **PROVED** | **Lean 4 kernel-verified** (`sorry`-free; axioms only `propext`, `Classical.choice`, `Quot.sound`) |
| **Zero-bad-component orderings** (any 2-degenerate $\Delta \in \{3,4\}$ graph admitting a peel ordering with `NoBadComp`) | **PROVED** | **Lean 4 kernel-verified** (`sorry`-free; axioms only `propext`, `Classical.choice`, `Quot.sound`) |
| **Universal Upward Pin-Forest decomposition** (ALL 2-degenerate $\Delta \in \{3, 4\}$: sub-2-regularity + bichromatic back-pairs off `M` + every monochromatic cycle has max-rank vertex in `M`) | **PROVED** | **Lean 4 kernel-verified** (`sorry`-free; axioms only `propext`, `Classical.choice`, `Quot.sound`) |
| General non-maximal non-bipartite $\Delta = 4$ cycle elimination ($c(R)+c(B)=0$) | **OPEN / Active Attack** | Phase 8 reduces the full conjecture unconditionally to eliminating monochromatic cycles whose max-rank vertex lies in `M` (`la_eq_two_of_pin_forest_no_cycle`); `NoBadComp` ordering refuted (`G?rfeg`, ``I?Bed`gx?``, `I?BcrbgZ?`, `16/200` random graphs); single Kempe flips reduced `190/190` $c_0 > 0$ pin-forest states (`0` stuck) |

---

## Kernel-Verified Lean 4 Artifacts

Every `.lean` file passes `scripts/lean_check.py` cleanly with zero `sorry`, zero custom axioms, zero `native_decide`, and axioms audited strictly within `{propext, Classical.choice, Quot.sound}`:

### 1. Phase 1 — $\Delta = 3$ & Minimal Counterexample Reduction
- [`lean/MinimalCounterexample_core.lean`](lean/MinimalCounterexample_core.lean) (`Arxiv200706066Core`):
  - `exists_two_linear_coloring_of_le_three`: every finite $2$-degenerate graph with $\Delta(G) \le 3$ admits a $2$-linear coloring (`HasTwoLF G`).
  - `min_deg_ge_two`, `deg2_nbrs_deg4`, `exists_pivot`, `pivot_deg2_share_nbr`: any vertex-minimal counterexample satisfies $\delta(G) \ge 2$, $\Delta(G) = 4$, all neighbors of degree-2 vertices have degree $4$, and under `I1Prop` any two degree-2 neighbors of a degree-4 pivot must share their second neighbor (forming a twin-$C_4$), proved via vertex-merge graph construction.
  - `main_of_I1_V`: proves that `I1Prop` implies the full conjecture.
- [`lean/MinimalCounterexample.lean`](lean/MinimalCounterexample.lean) (`Arxiv200706066Bridge`):
  - `delta_three_case`: proves `linearArboricity G = 2` for all $2$-degenerate graphs on `Fin n` with `G.maxDegree = 3`.
  - `main_of_I1`: proves `I1Prop` implies `OMA.S_arxiv_2007_06066.main`.

### 2. Phase 2 — Maximal 2-Degenerate $\Delta \in \{3, 4\}$ Unconditional Proof
- [`lean/MaximalTwoDegenerate_cert.lean`](lean/MaximalTwoDegenerate_cert.lean) (`Arxiv200706066MaxCert`, pure Lean 4 core, generated from [`data/max2deg_cert.json`](data/max2deg_cert.json)):
  - Kernel-checked by `decide`: `cert_transitions_ok`, `cert_plain_ok`, `cert_I1_ok`, `cert_targetItems_ok`, `cert_nodeStates_valid` (10 minimal canonical frontier states closed under 76 transitions, compressed from the exact 33-state reachable BFS closure).
- [`lean/MaximalTwoDegenerate_core.lean`](lean/MaximalTwoDegenerate_core.lean) (`Arxiv200706066MaxCore`):
  - `maximal_two_deg_invariant`, `maximal_two_deg_hasTwoLF_V`, `maximal_two_deg_I1_V`: soundness proof showing every maximal $2$-degenerate graph on $n \ge 2$ vertices ($|E(G)| = 2n - 3$) with $\Delta(G) \le 4$ realizes one of the 10 certified frontier states.
- [`lean/MaximalTwoDegenerate.lean`](lean/MaximalTwoDegenerate.lean) (`Arxiv200706066Maximal`):
  - `maximal_two_degenerate_la_eq_two`: unconditional proof that `linearArboricity G = 2` for all maximal $2$-degenerate graphs on `Fin n` ($n \ge 2$, `G.edgeFinset.card = 2 * n - 3`) with `G.maxDegree ∈ {3, 4}`.
  - `maximal_two_degenerate_I1`: unconditional proof of the `I1` bichromatic degree-2 vertex property for all such maximal $2$-degenerate graphs with `G.maxDegree ≤ 4`.

### 3. Phase 6 — Bipartite 2-Degenerate $\Delta \in \{3, 4\}$ Unconditional Proof
- [`lean/BipartiteTwoDegenerate_core.lean`](lean/BipartiteTwoDegenerate_core.lean) (`Arxiv200706066BipCore`):
  - `exists_balanced_orientation`: constructive Euler-trail decomposition (`walkTrail`) orienting any finite `LEdge V` list so every vertex satisfies `-1 ≤ balL O w ∧ balL O w ≤ 1`.
  - `exists_two_deg_rank` & `isAcyclic_of_back_deg_le_one`: converts `IsDegenerateV G 2` into an injective peel ordering and proves acyclicity whenever every vertex has monochromatic back-degree at most `1`.
  - `bipartite_two_deg_hasTwoLF_V`: constructs `bipColor O rank side` via the balanced orientation `O` on the back-pair multigraph `mkLList G rank` shifted by the bipartition bit `side`, proving `HasTwoLF G` (`0` monochromatic back-pairs, degree $\le 2$ per color).
- [`lean/BipartiteTwoDegenerate.lean`](lean/BipartiteTwoDegenerate.lean) (`Arxiv200706066Bipartite`):
  - `bipartite_two_degenerate_la_eq_two`: unconditional proof that every finite bipartite $2$-degenerate `SimpleGraph (Fin n)` with `G.maxDegree ∈ ({3, 4} : Finset ℕ)` satisfies `linearArboricity G = 2`.

### 4. Phase 7 — Zero-Bad-Component Theorem (kernel-verified)
- [`lean/ZeroBadTwoDegenerate_core.lean`](lean/ZeroBadTwoDegenerate_core.lean) (`Arxiv200706066ZeroBadCore`):
  - Signed Euler-trail machinery: `colorTrail` (alternating colour assignment along a trail; a symmetric edge keeps the colour at both ends, a non-symmetric edge flips it), `sbal_colorTrail`, Hierholzer splicing (`splice_rem_aux`, `exists_euler_cycle`), and an `Option V` virtual vertex joined to every odd-degree vertex so that every component admits an Eulerian circuit.
  - `exists_signed_balance`: if every connected component of a signed edge list contains a vertex with property `P` or has an even number of symmetric edges (`NoBadCompList P E`), there is a colouring with `|sbal| <= 1` everywhere, and `|sbal| <= 2` at vertices satisfying `P`.
  - `zero_bad_two_deg_hasTwoLF_V`: for a 2-degenerate graph with $\Delta \le 4$, an injective rank with at most 2 back-neighbours per vertex and `NoBadComp G rank` give `HasTwoLF G`.
- [`lean/ZeroBadTwoDegenerate.lean`](lean/ZeroBadTwoDegenerate.lean) (`Arxiv200706066ZeroBad`):
  - `zero_bad_two_degenerate_la_eq_two`: for every `G : SimpleGraph (Fin n)` that is 2-degenerate with `G.maxDegree ∈ ({3, 4} : Finset ℕ)`, if some injective `rank` has at most 2 back-neighbours per vertex and satisfies `NoBadComp G rank`, then `linearArboricity G = 2`.
  - `NoBadComp G rank`: in the signed multigraph `mkSLList G rank` (a vertex `x` with two back-neighbours `y1, y2` contributes the non-symmetric edge `y1–y2`; a vertex `x` with one back-neighbour `y` contributes the symmetric edge `x–y`), every connected component either contains a vertex of degree `< 4` in `G` or has an even number of symmetric edges.
  - **The full conjecture remains OPEN.** What is left is the case where no admissible ordering is free of BAD components, i.e. a component whose vertices all have degree 4 and which has an odd number of symmetric edges.

### 5. Phase 8 — Universal Upward Pin-Forest Decomposition (kernel-verified, all 2-degenerate $\Delta \le 4$)
- [`lean/PinForestTwoDegenerate_core.lean`](lean/PinForestTwoDegenerate_core.lean) (`Arxiv200706066PinForestCore`):
  - `pinColorTrail` (generalizing `colorTrail`: when exiting through a pinned degree-4 vertex, `nextB = cv` preserves the trail parity bit instead of negating it, forcing `|sbal| = 2` at pinned degree-4 vertices while flipping component trail parity via `pinVerts`), `sbal_pinColorTrail`, and `sbal_closed_pinColorTrail`.
  - `exists_pinned_signed_balance_connected`: for every connected `E : List (SEdge V)`, `isPin : V → Bool`, and `P : V → Prop` where every pinned vertex lies in `E` with `sdeg E w = 2` and `¬ P w`, and `(∃ w, InE E w ∧ P w) ∨ (∃ w, sdeg E w % 2 = 1) ∨ (symCount E + pinVerts isPin E) % 2 = 0`, constructs a signed edge coloring `C` with `-1 ≤ sbal C w ≤ 1` or `P w ∧ -2 ≤ sbal C w ≤ 2` off `isPin`, and `sbal C w = 2 ∨ sbal C w = -2` on `isPin`.
  - `pinForestAux` and `two_degenerate_pin_forest_V`: bottom-up component induction (`u0` minimizing `compMaxRank rank (compOf E_rem u0)`) building an upward pin set `M` unconditionally for EVERY finite $2$-degenerate graph `G` with `G.maxDegree ≤ 4`, proving sub-2-regularity (`sColor_degree_le_two_pin`), bichromatic back-pairs off `M`, and that every monochromatic simple cycle has its max-rank vertex in `M`.
- [`lean/PinForestTwoDegenerate.lean`](lean/PinForestTwoDegenerate.lean) (`Arxiv200706066PinForest`):
  - `two_degenerate_pin_forest_sub2reg`: unconditionally for every finite $2$-degenerate `G : SimpleGraph (Fin n)` with `G.maxDegree ≤ 4` (no bipartite or `NoBadComp` assumption), produces an injective `rank`, pin set `M`, and 2-edge-coloring with degree $\le 2$ per color class, bichromatic back-pairs off `M`, and every monochromatic cycle having a max-rank vertex in `M`.
  - `la_eq_two_of_pin_forest_no_cycle`: for `G.maxDegree ∈ ({3, 4} : Finset ℕ)`, derives `linearArboricity G = 2` whenever no monochromatic simple cycle has its max-rank vertex in `M`.
  - **The full conjecture remains OPEN.** Phase 8 unconditionally establishes sub-2-regularity and reduces the entire conjecture ($c(R) + c(B) = 0$) to eliminating monochromatic cycles whose max-rank vertex lies in `M`.

### Reproducing Lean Checks

```powershell
python -I -X utf8 scripts/lean_check.py lean/MinimalCounterexample.lean --out lean/build/MinimalCounterexample.olean --axioms Arxiv200706066Bridge.delta_three_case Arxiv200706066Bridge.main_of_I1
python -I -X utf8 scripts/lean_check.py lean/MaximalTwoDegenerate_cert.lean --out lean/build/MaximalTwoDegenerate_cert.olean --axioms Arxiv200706066MaxCert.cert_transitions_ok Arxiv200706066MaxCert.cert_I1_ok Arxiv200706066MaxCert.cert_plain_ok Arxiv200706066MaxCert.cert_targetItems_ok Arxiv200706066MaxCert.cert_nodeStates_valid
python -I -X utf8 scripts/lean_check.py lean/MaximalTwoDegenerate.lean --out lean/build/MaximalTwoDegenerate.olean --axioms Arxiv200706066Maximal.maximal_two_degenerate_la_eq_two Arxiv200706066Maximal.maximal_two_degenerate_I1
python -I -X utf8 scripts/lean_check.py lean/BipartiteTwoDegenerate_core.lean --out lean/build/BipartiteTwoDegenerate_core.olean --axioms Arxiv200706066BipCore.exists_balanced_orientation Arxiv200706066BipCore.bipartite_two_deg_hasTwoLF_V
python -I -X utf8 scripts/lean_check.py lean/BipartiteTwoDegenerate.lean --out lean/build/BipartiteTwoDegenerate.olean --axioms Arxiv200706066Bipartite.bipartite_two_degenerate_la_eq_two
python -I -X utf8 scripts/lean_check.py lean/ZeroBadTwoDegenerate_core.lean --out lean/build/ZeroBadTwoDegenerate_core.olean --axioms Arxiv200706066ZeroBadCore.exists_signed_balance Arxiv200706066ZeroBadCore.zero_bad_two_deg_hasTwoLF_V
python -I -X utf8 scripts/lean_check.py lean/ZeroBadTwoDegenerate.lean --out lean/build/ZeroBadTwoDegenerate.olean --axioms Arxiv200706066ZeroBad.zero_bad_two_degenerate_la_eq_two
python -I -X utf8 scripts/lean_check.py lean/PinForestTwoDegenerate_core.lean --out lean/build/PinForestTwoDegenerate_core.olean --axioms Arxiv200706066PinForestCore.exists_pinned_signed_balance_connected Arxiv200706066PinForestCore.two_degenerate_pin_forest_V
python -I -X utf8 scripts/lean_check.py lean/PinForestTwoDegenerate.lean --out lean/build/PinForestTwoDegenerate.olean --axioms Arxiv200706066PinForest.two_degenerate_pin_forest_sub2reg Arxiv200706066PinForest.la_eq_two_of_pin_forest_no_cycle
```

The two Phase 7 checks and two Phase 8 checks each exited with code `0`; the axiom audit reported only `[propext, Classical.choice, Quot.sound]` for `exists_signed_balance`, `zero_bad_two_deg_hasTwoLF_V`, `zero_bad_two_degenerate_la_eq_two`, `exists_pinned_signed_balance_connected`, `two_degenerate_pin_forest_V`, `two_degenerate_pin_forest_sub2reg`, and `la_eq_two_of_pin_forest_no_cycle`.

*(Note: build artifacts depend on the OMA Lean/Mathlib environment configured in `scripts/lean_check.py`.)*

---

## Research Notes & Experimental Boundary

- [`notes/phase1_report.md`](notes/phase1_report.md): Minimal counterexample structural results and empirical separation of refuted candidates (`all_deg2_bichrom`, `I_3_all`, `clique_both` via `G15`, `clique_same` via `gluedG15_3`, single-vertex parity repair) vs. unbroken invariants (`I_1`, `I_2_both`, `NoBlueMono`, signed matchings, `I_1_plus_matching_*`, `I_2_plus_matching_*`).
- [`notes/phase2_progress.md`](notes/phase2_progress.md): Complete finite-automaton frontier characterization of maximal $2$-degenerate $\Delta \le 4$ graphs (33 closed canonical states, 10 minimal antichain states, 76 verified transitions), the Universal Greedy Extension Lemma reducing non-maximal extension obstacles to degree-3 same-component slots, 2-port `SignNoMono` logic gates (`M111`, `M000`, `D01`, `D10`, 2,329/2,329 SAT), and non-maximal slot-color tests (`DiffSlot`, `SameSlot`, `Prescribe3Slots`, `DiffSlot_plus_SignNoMono`: 0 failures found).
- Phase 3 ([`scripts/exp_phase3_attack.py`](scripts/exp_phase3_attack.py), [`data/exp_phase3_attack.json`](data/exp_phase3_attack.json)): Cross-solver refutation of `OrderedSlot_plus_SignNoMono` via `Gstar_D10` ($n=20, m=27$, `BR` UNSAT on `Cadical195` & `Glucose42`), proof & witness `G_8` ($n=8, m=12$) that arbitrary $2$-degenerate $\Delta \le 4$ graphs cannot embed into maximal $2$-degenerate $\Delta \le 4$ supergraphs, `164`-network gate checks, and `I_S` boundary stress tests (`102` dense/multi-lobe graphs).
- Phase 4 ([`scripts/exp_phase4_kempe_and_parity.py`](scripts/exp_phase4_kempe_and_parity.py), [`data/exp_phase4_kempe_and_parity.json`](data/exp_phase4_kempe_and_parity.json)):
  - **Cross-solver parity refutations (`Cadical195` & `Glucose42`)**: 1-port parity gadgets `m6` ($6\text{v},9\text{e}$) and `p7` ($7\text{v},10\text{e}$) yield `G_15a` ($15\text{v}$, `bichrom=False`), `2xG_15a` ($30\text{v}$, refutes `DiffSlot_matching_T_plus_IS` & `both_v2_same_v3`), `C3_001` ($21\text{v}$, pure-$V_3$ `6 same + 2 opp` UNSAT, refutes `U_signed`), and `G_23` ($23\text{v}$, pure-$V_3$ `10 same` UNSAT, refutes `U_same` & `DiffSlot_matching_T_only`).
  - **Global sub-2-regular Kempe cycle-breaking**: Single simple alternating path/cycle flips strictly reduced $c(R)+c(B)$ with **0 stuck** across all named benchmarks (including `G8`, `K5_TwinC4`, `Oct_TwinC4`, `grid_4x4`, `grid_5x5`, `tight16`, ``I?Bed`gx?`` variants) and `2,000/2,000` cycle colorings on `200` diverse random $2$-degenerate graphs (`OPEN`: `2,000/2,000`), while negative controls (`K5-e`, `K5_sub1`, `K4,4-e`, `K4,4_sub1`) hit `STUCK`; reproduced `CLOSED`-only `c0=1` witnesses (`rnd_11_sample_22`, `rnd_37_sample_8`, broken by length-4 alternating cycles, where every `OPEN` cycle-breaking move landed in a 1-step `OPEN`-reducible state).
  - **`I1-Kempe` reconfiguration**: Zero trail failures across all benchmarks (`0/492`) and `200` hard random deg-4-neighbor instances (`0/769`); `simple_ok=False, trail_ok=True` on $2$-degenerate witnesses `g82` ($14\text{v}, 25\text{e}$, trail len `12`) and `g82_TwinC4` ($16\text{v}, 29\text{e}$, trail len `10`), plus $(2,3)$-sparse bottleneck witnesses `2x_g82` ($27\text{v}$) and `3x_g82` ($40\text{v}$).
  - **`(2,3)`-sparse $\Delta=4, \delta=3$ & `c0=1` single-edge structure**: `298/298` non-$2$-degenerate $(2,3)$-sparse $\Delta=4,\delta=3$ graphs (random pebble-tight, circulants$-3e$, `2..5`$\times K_{3,3}$ wirings, `Petersen+M-3e`) admitted 2-linear colorings (`la3_count=0`) and `520/520` sampled cycle colorings reduced via `OPEN` simple flips (`0` stuck). On `300` `c0=1` colorings (`200` $2$-degenerate + `100` $(2,3)$-sparse), `300/300` reduced via a single simple alternating path/cycle intersecting $E(C)$ in **exactly 1 edge** (`|P ∩ E(C)| = 1`).
- Phase 5 ([`scripts/exp_phase5_proof_mechanisms.py`](scripts/exp_phase5_proof_mechanisms.py), [`data/exp_phase5_proof_mechanisms.json`](data/exp_phase5_proof_mechanisms.json)):
  - **Extended $I_S$ $P_3$/$C_3$ tests**: `155/155` $2$-degenerate graphs passed all 5 invariants (`I_Case5C_single_P3_signed`: `1,200`, `I_Case5C_single_P3_both`: `1,200`, `I_disjoint_P3_signed`: `900`, `I_disjoint_C3_same`: `850`, `I_disjoint_C3_both`: `850` configs, `0` failures); negative control `4xC3_disjoint` with three $K_{1,3}$ stars confirmed UNSAT on both `Cadical195` & `Glucose42`.
  - **Two-gap splitting + pure Type-A sliding**: `55/55` `c0=1` colorings solved (`0` stuck) across `rnd_11_sample_22` & `rnd_37_sample_8` (1 slide/`collision` each), `tight16_alldeg4` (`20/20`), `K5_TwinC4` (`8/8`), `PG23_m3_girth6` (`15/15`), and `grid_5x5` (`10/10`).
  - **`Gstar_D10` closures & `SignNoMono`**: `19/19` `Gstar_D10` closures passed, `105/105` graphs (`596/596` $\sigma$-checks) passed `SignNoMono`, and non-traceable $(2,3)$-tight multigraph/gadget instances (`4xPet_chain_40v`, `Star_4xK33_24v`, `NonTraceable_3PetLeaf_28v`) all satisfied `la2=true`.
- Phase 6 ([`scripts/exp_phase6_l_cascade.py`](scripts/exp_phase6_l_cascade.py), [`data/exp_phase6_l_cascade.json`](data/exp_phase6_l_cascade.json)):
  - **Constructive bipartite $L$-orientation**: `50/50` random bipartite $2$-degenerate $\Delta \le 4$ graphs had `bad_comps_zero = 50`, and balanced Euler-trail orientation + `side` shift yielded verified 2-LFs (`constructive_2lf_ok = 50/50`) with `0` monochromatic back-pairs (`zero_mono_back_ok = 50/50`).
  - **Strict upward `L`-cascade (`only_from_max_w = True`, SAT-verified)**: `0` failures across all `1,195` runs — `benchmarks_13x15` (`195`: `NO_BAD: 133, FIRST_OK: 57, OTHER_OK: 5, FAIL: 0`), `random_500` (`500`: `NO_BAD: 194, FIRST_OK: 251, OTHER_OK: 55, FAIL: 0`), `twinc4_heavy_300` (`300`: `NO_BAD: 106, FIRST_OK: 191, OTHER_OK: 3, FAIL: 0`), and `trap8v_ext_200` (`200`: `NO_BAD: 107, FIRST_OK: 79, OTHER_OK: 14, FAIL: 0`), with `no_bad_sat_fails = 0` on every `NO_BAD` run.
  - **Parity-only greedy without backtracking**: `190/195` OK (`5` fail) on `benchmarks_13x15` and `454/500` OK (`46` fail) on `random_500` (`max_pinned_in_comp = 1`), demonstrating that backtracking over `N^+(w*)` (`OTHER_OK`) or parity coordination is needed on naive rank orderings.
  - **Twin-$C_4$ $R \leftrightarrow B$ clash witness (`2x(K_{2,3}+e)+TwinC4`, $12\text{v}, 18\text{e}$)**: BAD components `[0, 1]` and `[5, 6]` pinning `v1=2` and `v2=7` both `mono-0` is UNSAT on `Cadical195` & `Glucose42` (monochromatic $C_4$ `(2, 10, 7, 11)`), whereas swapping $R \leftrightarrow B$ on $K_2$ (`v2=7` `mono-1`) is SAT on both solvers with `resolved_2lf_verified = true`.
- Phase 7 ([`scripts/exp_phase7_full_attack.py`](scripts/exp_phase7_full_attack.py), [`data/exp_phase7_full_attack.json`](data/exp_phase7_full_attack.json), seed `202607066`, runtime `2.025s`):
  - **`E^+(K)` cascade** (candidates `x` outside the BAD component `K` with both back-neighbours in `K`; SAT-verified): `0` failures across `1,795` runs — `benchmarks_13x15` (`195`: `NO_BAD: 138, FIRST_OK: 51, OTHER_OK: 6, FAIL: 0`), `k23e_maximal_500` (`NO_BAD: 61, FIRST_OK: 268, OTHER_OK: 171, FAIL: 0`), `nonmax_500` (`NO_BAD: 247, FIRST_OK: 224, OTHER_OK: 29, FAIL: 0`), `glued_blocks_100` (`NO_BAD: 0, FIRST_OK: 69, OTHER_OK: 31, FAIL: 0`), `random_500` (`NO_BAD: 190, FIRST_OK: 237, OTHER_OK: 73, FAIL: 0`); `no_bad_sat_fails = 0` on every suite; max pinned vertices per run `3 / 8 / 5 / 7 / 8`.
  - **Zero-SAT constructive mirror of the Lean theorem** (signed Euler circuit with a virtual vertex, no SAT solver): on every `NO_BAD` ordering (`138 + 61 + 247 + 0 + 190 = 636` runs) the constructed colouring passed `verify_2lf` (`0` failures); the maximum $|\mathrm{sbal}|$ at degree-4 vertices was `0`.
  - **Source-BAD audit** (`300` `K_{2,3}+e`-seeded maximal graphs, `253` BAD components): `|E^+(K)| >= 3` for all `253` (histogram `{3: 234, 4: 11, 5: 7, 6: 1}`). Under the stricter *local* test (pin one `x \in E^+(K)`, then continue the first-choice `E^+` cascade and SAT-check) the number of successful `x` per BAD component was `0` for `26`, `1` for `66`, `2` for `79`, `3` for `81`, `4` for `1` component; i.e. a single first-choice pin does **not** always suffice, and the backtracking (`OTHER_OK`) in the cascade is really needed. These are experimental observations only, not a proof of the general case.
- Phase 8 ([`scripts/exp_phase8_pin_forest.py`](scripts/exp_phase8_pin_forest.py), [`data/exp_phase8_pin_forest.json`](data/exp_phase8_pin_forest.json), seed `202608066`, runtime `1.54s`):
  - **Part 8A — Refutation of universal `NoBadComp` ordering**: Across benchmark orderings, `G8` (`62, 62, 0`), `hkvst_8v` (`18, 4, 0`), whereas `G?rfeg` (`10, 0, 1`), ``I?Bed`gx?`` (`14, 0, 1`), and `I?BcrbgZ?` (`10, 0, 1`) each have `0` `NoBadComp` orderings. Among `200` random $2$-degenerate $\Delta \le 4$ graphs (`truncated = 0`), `16` have `zero_nobad_count = 16` (`5` with $K_{2,3}+e$, `11` without $K_{2,3}+e$).
  - **Part 8B — Unconditional Upward Pin-Forest mirror (`all_asserts_ok = total` across `1,796/1,796` instances)**:
    - `benchmarks_13x15` (`total = 195`): `all_asserts_ok = 195`, `c0_hist = {0: 168, 1: 27}`, `max_M = 2`, `immediate_2lf_count = 168` (`immediate_2lf_rate = 0.8615`).
    - `k23e_maximal_500` (`total = 500`): `all_asserts_ok = 500`, `c0_hist = {0: 323, 1: 147, 2: 29, 3: 1}`, `max_M = 6`, `immediate_2lf_count = 323` (`immediate_2lf_rate = 0.646`).
    - `nonmax_500` (`total = 500`): `all_asserts_ok = 500`, `c0_hist = {0: 460, 1: 38, 2: 2}`, `max_M = 4`, `immediate_2lf_count = 460` (`immediate_2lf_rate = 0.92`).
    - `glued_blocks_100` (`total = 100`): `all_asserts_ok = 100`, `c0_hist = {0: 26, 1: 43, 2: 29, 3: 2}`, `max_M = 5`, `immediate_2lf_count = 26` (`immediate_2lf_rate = 0.26`).
    - `random_500` (`total = 500`): `all_asserts_ok = 500`, `c0_hist = {0: 415, 1: 74, 2: 11}`, `max_M = 8`, `immediate_2lf_count = 415` (`immediate_2lf_rate = 0.83`).
    - `twinc4_clash_1` (`total = 1`): `all_asserts_ok = 1`, `c0_hist = {0: 1}`, `max_M = 2`, `immediate_2lf_count = 1` (`immediate_2lf_rate = 1.0`).
  - **Part 8C — Remaining $c_0 > 0$ cycle-elimination structure**:
    - `benchmarks_13x15` (`c0_pos = 27` of `195`): `fixed_M_sat = 19`, `fixed_M_unsat = 8`, `rand_same_M_zero_ok = 19`, `rand_eplus_zero_ok = 27`, `rand_eplus_fail = 0`, `kempe_ok = 27`, `kempe_stuck = 0`, `open_flips = 27`, `closed_flips = 0`, `total_flips = 27`, `flips_touch_M = 27`, `flips_touch_cyc_xmax = 27` (`frac_flips_touch_M = 1.0`, `frac_flips_touch_cyc_xmax = 1.0`).
    - `k23e_maximal_200` (`c0_pos = 68` of `200`): `fixed_M_sat = 1`, `fixed_M_unsat = 67`, `rand_same_M_zero_ok = 1`, `rand_eplus_zero_ok = 68`, `rand_eplus_fail = 0`, `kempe_ok = 68`, `kempe_stuck = 0`, `open_flips = 71`, `closed_flips = 7`, `total_flips = 78`, `flips_touch_M = 74`, `flips_touch_cyc_xmax = 75` (`frac_flips_touch_M = 0.9487`, `frac_flips_touch_cyc_xmax = 0.9615`).
    - `nonmax_200` (`c0_pos = 21` of `200`): `fixed_M_sat = 0`, `fixed_M_unsat = 21`, `rand_same_M_zero_ok = 0`, `rand_eplus_zero_ok = 21`, `rand_eplus_fail = 0`, `kempe_ok = 21`, `kempe_stuck = 0`, `open_flips = 22`, `closed_flips = 0`, `total_flips = 22`, `flips_touch_M = 22`, `flips_touch_cyc_xmax = 22` (`frac_flips_touch_M = 1.0`, `frac_flips_touch_cyc_xmax = 1.0`).
    - `glued_blocks_100` (`c0_pos = 74` of `100`): `fixed_M_sat = 13`, `fixed_M_unsat = 61`, `rand_same_M_zero_ok = 13`, `rand_eplus_zero_ok = 74`, `rand_eplus_fail = 0`, `kempe_ok = 74`, `kempe_stuck = 0`, `open_flips = 107`, `closed_flips = 0`, `total_flips = 107`, `flips_touch_M = 107`, `flips_touch_cyc_xmax = 107` (`frac_flips_touch_M = 1.0`, `frac_flips_touch_cyc_xmax = 1.0`).
- [`scripts/`](scripts/) & [`data/`](data/): Reproducible SAT verification scripts (`sat_2lf.py` + `Cadical195`/`Glucose42`), certificate generators (`gen_max2deg_lean_cert.py`, `emit_max2deg_cert_lean.py`), and JSON experiment logs.
