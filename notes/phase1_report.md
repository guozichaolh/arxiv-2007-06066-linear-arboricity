# arXiv:2007.06066 — Phase 1 Research & Formalization Milestone Report

- **Problem**: `arxiv-2007.06066` — Basavaraju, Bishnu, Francis, Pattanayak, *The linear arboricity conjecture for graphs of low degeneracy*.
- **Target Theorem** (`OMAStatements.S_arxiv_2007_06066` / `OMA.S_arxiv_2007_06066.main`):
  ```lean
  theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2
  ```
- **Verification Legend**: `[Lean 4核验]` = compiled cleanly against Lean v4.33.1 with `sorry`-free proof and audited axioms within `{propext, Classical.choice, Quot.sound}`; `[计算]` = verified by SAT solver (`Cadical195`) + independent verifier (`verify_2lf`) with reproducible scripts and JSON outputs in this directory.

---

## 1. Kernel-Verified Lean 4 Results `[Lean 4核验]`

Two Lean 4 modules have been built, verified, and axiom-audited with zero `sorry`s, zero `axiom` declarations, zero `native_decide`, zero `#`-commands, and zero double-quotes (OMA lint clean):

1. **`MinimalCounterexample_core.lean`** (`Arxiv200706066Core`, compiled to `MinimalCounterexample_core.olean`):
   - `exists_two_linear_coloring_of_le_three`: Every finite 2-degenerate graph with `maxDegree ≤ 3` admits a 2-linear coloring (`HasTwoLF G`).
   - `min_deg_ge_two`: Every vertex in a vertex-minimal counterexample (`IsMinCounterexample G`) satisfies `2 ≤ G.degree v`.
   - `deg2_nbrs_deg4`: Both neighbors of any degree-2 vertex in a vertex-minimal counterexample have degree `4`.
   - `exists_pivot`: Every vertex-minimal counterexample has `G.maxDegree = 4` and contains a pivot `v` of degree `4` adjacent to two distinct degree-2 vertices `u, w`.
   - `pivot_deg2_share_nbr`: Under `I1Prop` (existence of a 2-linear coloring making any given degree-2 vertex bichromatic for 2-degenerate graphs with `maxDegree ≤ 4`), any two degree-2 neighbors `u, w` of a degree-4 pivot `v` must share their second neighbor (`x = y`, forming a twin-$C_4$), proved via vertex-merge graph `H = mergeGraph G v u w y` on `{a : V // a ≠ w}` and pendant unmerging lifts.
   - `main_of_I1_V`: `I1Prop` implies `HasTwoLF G` for all finite 2-degenerate graphs with `G.maxDegree ≤ 4` (completing the reduction by deleting one twin vertex `u` and extending from the `I1Prop`-bichromatic coloring at the remaining twin `w`).

2. **`MinimalCounterexample.lean`** (`Arxiv200706066Bridge`, importing `OMAStatements.S_arxiv_2007_06066` and `MinimalCounterexample_core`):
   - `delta_three_case`: Unconditionally proves `linearArboricity G = 2` whenever `IsDegenerate G 2` and `G.maxDegree = 3` (full closure of the $\Delta = 3$ half of `OMA.S_arxiv_2007_06066.main`).
   - `main_of_I1`: Proves `I1Prop → ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2`.

### Exact Axiom Audit Outputs
- From `lean_check.py MinimalCounterexample_core.lean --out build/MinimalCounterexample_core.olean --axioms ...`:
  - `'Arxiv200706066Core.exists_two_linear_coloring_of_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Arxiv200706066Core.min_deg_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Arxiv200706066Core.deg2_nbrs_deg4' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Arxiv200706066Core.exists_pivot' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Arxiv200706066Core.pivot_deg2_share_nbr' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Arxiv200706066Core.main_of_I1_V' depends on axioms: [propext, Classical.choice, Quot.sound]`
- From `lean_check.py MinimalCounterexample.lean --axioms ...`:
  - `'Arxiv200706066Bridge.delta_three_case' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'Arxiv200706066Bridge.main_of_I1' depends on axioms: [propext, Classical.choice, Quot.sound]`

---

## 2. Computational Boundary Map & Counterexamples to Candidate Invariants `[计算]`

Using `sat_2lf.py` (`IncrementalTwoLF` over `Cadical195` with lazy monochromatic cycle blocking and `verify_2lf`), six focused computational studies (`exp_invariants.py`, `exp_adversarial_invariants.py`, `exp_gadgets_ce.py`, `exp_orientation_repair.py`, `exp_invariants_deep.py`, `exp_sa_break.py`, `exp_stress_survivors.py`) established a sharp separation between falsified and unbroken inductive invariants:

### A. Refuted Candidate Invariants & Exact Witnesses

| Candidate Hypothesis | Result | Smallest / Key Witness | Source JSON |
|---|---|---|---|
| `all_deg2_bichrom` (all deg-2 vertices bichromatic simultaneously) | **REFUTED** (450/670 pass, **220 fail**) | `k23e` ($K_{2,3}+e$, $n=5, m=7$: deg-2 vertices `{2,3,4}`) | `exp_adversarial_invariants.json` |
| `I_3_all` (all triples of deg-2 vertices bichromatic) | **REFUTED** (1839/2059 pass, **220 fail**) | `k23e` ($n=5, m=7$, triple `{2,3,4}`) | `exp_adversarial_invariants.json` |
| `clique_both` (at most 1 monochromatic deg-2 vertex) | **REFUTED** (0/56 pass, **56 fail**) | **`G15`** ($n=15, m=24$: three $K_{2,3}+e$ lobes linked by a triangle `(4,9,14)`, forcing $\ge 2$ mono deg-2 vertices) | `exp_invariants_deep.json` |
| `clique_same` (all mono deg-2 vertices cannot share the same color / pairwise `same`-forbidding) | **REFUTED** (29/56 pass, **27 fail**) | **`gluedG15_3`** ($n=45, m=75$: 3 glued copies of `G15` force two mono deg-2 vertices of color `0` and two of color `1`) | `exp_invariants_deep.json` |
| 1-vertex-per-odd-component parity repair (`odd_comps=1 => k_need=1`) | **REFUTED** (**60 cases** needed $k \ge 2$; max $k=4$ across 185 graphs) | `g6_I?Bed\`gx?` ($n=10, m=16$, `odd_comps=1`, `k_need=2`) | `exp_orientation_repair.json` |

### B. Unbroken Candidate Invariants (0 Failures Observed)

| Invariant | Summary Across Experiments | Source JSONs |
|---|---|---|
| Plain 2-linear coloring (`plain`) | 464/464, 670/670, 56/56, 270/270 (plus 90 large 4-reg expansions) — **0 fail** | all `exp_*.json` |
| **`I_1`** (every single deg-2 vertex can be bichromatic) | 1204/1204 (`I_1_deg44` 641/641, `I_1_le3` 563/563), 769/769, 1127/1127 — **0 fail** | `exp_invariants`, `exp_invariants_deep`, `exp_stress_survivors` |
| **`I_2_both`** (every pair of deg-2 vertices simultaneously bichromatic) | 1172/1172, 3000/3000, 1663/1663, 2011/2011 — **0 fail** | `exp_invariants`, `exp_adversarial_invariants`, `exp_invariants_deep`, `exp_stress_survivors` |
| **`NoBlueMono` (`clique_opp`)** (all monochromatic deg-2 vertices share the same color, i.e., color `1` has NO mono deg-2 vertex) | 372/372, 56/56, 266/266 (including `G15`, `G7net`, `2xG15+tc4`, SA graphs $n \in \{10,14,18\}$) — **0 fail** | `exp_adversarial_invariants`, `exp_invariants_deep`, `exp_stress_survivors` |
| **`I_signed_matching_*`** (`same`, `opp`, `both`, `mixed` on disjoint deg-2 matchings) | 1156/1156 each, 3830/3830 each, 840/840 each — **0 fail** | `exp_invariants`, `exp_adversarial_invariants`, `exp_invariants_deep` |
| **`I_1_plus_matching_*`** (fixed bichrom deg-2 vertex + disjoint matching) | 1544/1544 each (`both`, `mixed`, `opp`, `same`) — **0 fail** | `exp_stress_survivors.json` |
| **`I_2_plus_matching_*`** (fixed bichrom pair + disjoint matching) | 1130/1130 each (`both`, `mixed`, `opp`, `same`) — **0 fail** | `exp_stress_survivors.json` |
| **`I_maxdeg2_C3s_*`** (constraint graph with disjoint $C_3$s on deg-2 vertices) | 533/533 each, 1336/1336 each — **0 fail** | `exp_invariants`, `exp_stress_survivors` |
| `I_deg3_nonlinked_pair` / `matching`, `P3_*` | 291/291, 234/234, 1354/1354 each — **0 fail** | `exp_invariants`, `exp_adversarial_invariants` |
| 4-port / 2-port gadget counterexample search (`exp_gadgets_ce.json`) | `strict_rel_count = 0` (`min_states_rel_4port = 42`, matching Twin-$C_4$); 0 CEs | `exp_gadgets_ce.json` |

---

## 3. Concrete Phase 2 Plan

Because `MinimalCounterexample.lean` unconditionally reduces the open theorem `OMA.S_arxiv_2007_06066.main` to `I1Prop`, Phase 2 attacks the remaining gap directly along two tight tracks:
1. **Primary Track (Proof)**: Prove `I1Prop` (or a stronger surviving inductive invariant such as `NoBlueMono`, `I_1_plus_matching_*`, or `I_2_both`) inductively via Kempe-chain / local recoloring / $I_S$-style discharging to close the twin-$C_4$ / multi-lobe cases, and formalize `I1Prop` in Lean 4 to complete `OMA.S_arxiv_2007_06066.main`.
2. **Dual Adversary Track (Refutation Check)**: Run targeted SAT/gadget searches for a minimal counterexample to `NoBlueMono` (two lobes forcing both a red-mono deg-2 vertex and a blue-mono deg-2 vertex simultaneously? Wait: `gluedG15_3` forced 2 red-mono + 2 blue-mono when color-blind `clique_same` forbade `(0,0)` on pairs; check `NoBlueMono` vs multi-gadget interlocking!) and `I_1` / `I_2_both` at larger structured graphs ($n \ge 16$) so any hidden obstruction is caught immediately.
