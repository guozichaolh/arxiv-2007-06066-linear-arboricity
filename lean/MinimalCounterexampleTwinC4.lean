import OMAStatements.S_arxiv_2007_06066
import MinimalCounterexample
import MinimalCounterexampleTwinC4_core

/-!
# Bridge to OMA Statement S_arxiv_2007_06066 for Unconditional Twin-C4 & I_TwinC4

Connects the unconditional minimal-counterexample Twin-C4, no-diamond,
no-K_{2,3}, and `ITwinC4Prop` reduction in `MinimalCounterexampleTwinC4_core`
directly to `OMA.S_arxiv_2007_06066`:
1. `exists_induced_twinC4_fin`: every vertex-minimal counterexample `G` on `Fin n`
   contains an induced Twin-C4 `(p, w, v1, v2)` with `¬ G.Adj p w` and degree-2
   neighbor count 2 at `p`, without any `I1Prop` assumption.
2. `main_of_ITwinC4`: proves that `ITwinC4Prop` implies the full open conjecture
   (`∀ (n : ℕ) (G : SimpleGraph (Fin n)) ..., IsDegenerate G 2 → G.maxDegree ∈ {3, 4} → linearArboricity G = 2`).
-/

namespace Arxiv200706066TwinC4

open OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066TwinC4Core Arxiv200706066Bridge

theorem exists_induced_twinC4_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinCounterexample G) :
    ∃ p w v1 v2 : Fin n,
      G.degree p = 4 ∧ G.degree w = 4 ∧ G.degree v1 = 2 ∧ G.degree v2 = 2 ∧
      G.Adj p v1 ∧ G.Adj w v1 ∧ G.Adj p v2 ∧ G.Adj w v2 ∧
      v1 ≠ v2 ∧ p ≠ w ∧ ¬ G.Adj p w ∧
      ((G.neighborFinset p).filter (fun z => G.degree z = 2)).card = 2 :=
  exists_induced_twinC4_of_min hmin

theorem main_of_ITwinC4 (hIT : ITwinC4Prop) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 := by
  intro n G _ hdeg hmem
  have hmax : G.maxDegree = 3 ∨ G.maxDegree = 4 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hle4 : G.maxDegree ≤ 4 := by omega
  have hge3 : 3 ≤ G.maxDegree := by omega
  obtain ⟨c, hc⟩ := main_of_ITwinC4_V hIT (Fin n) G hdeg hle4
  exact la_eq_two_of_coloringV G hge3 c hc

end Arxiv200706066TwinC4
