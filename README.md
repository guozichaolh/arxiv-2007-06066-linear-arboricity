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
| General non-maximal $\Delta = 4$ case ($m < 2n - 3$) | **OPEN / Active Attack** | Structural reduction to bichromatic deg-2 invariant `I1Prop` proved; invariant search in progress |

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
- [`scripts/`](scripts/) & [`data/`](data/): Reproducible SAT verification scripts (`sat_2lf.py` + `Cadical195`/`Glucose42`), certificate generators (`gen_max2deg_lean_cert.py`, `emit_max2deg_cert_lean.py`), and JSON experiment logs.
