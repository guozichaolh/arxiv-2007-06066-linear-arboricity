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
| General non-maximal $\Delta = 4$ case ($m < 2n - 3$) | **OPEN / Active Attack** | Structural reduction to `I1Prop` proved; parity/$V_3$-matching barriers mapped (`2xG_15a`, `C3_001`, `G_23`); single-flip Kempe cycle-breaking (`0` stuck across `2,970+` colorings) under attack |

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

### Reproducing Lean Checks

```powershell
python -I -X utf8 scripts/lean_check.py lean/MinimalCounterexample.lean --out lean/build/MinimalCounterexample.olean --axioms Arxiv200706066Bridge.delta_three_case Arxiv200706066Bridge.main_of_I1
python -I -X utf8 scripts/lean_check.py lean/MaximalTwoDegenerate_cert.lean --out lean/build/MaximalTwoDegenerate_cert.olean --axioms Arxiv200706066MaxCert.cert_transitions_ok Arxiv200706066MaxCert.cert_I1_ok Arxiv200706066MaxCert.cert_plain_ok Arxiv200706066MaxCert.cert_targetItems_ok Arxiv200706066MaxCert.cert_nodeStates_valid
python -I -X utf8 scripts/lean_check.py lean/MaximalTwoDegenerate.lean --out lean/build/MaximalTwoDegenerate.olean --axioms Arxiv200706066Maximal.maximal_two_degenerate_la_eq_two Arxiv200706066Maximal.maximal_two_degenerate_I1
```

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
- [`scripts/`](scripts/) & [`data/`](data/): Reproducible SAT verification scripts (`sat_2lf.py` + `Cadical195`/`Glucose42`), certificate generators (`gen_max2deg_lean_cert.py`, `emit_max2deg_cert_lean.py`), and JSON experiment logs.
