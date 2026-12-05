import OMAStatements.S_arxiv_2007_06066
import MinimalCounterexample_core

/-!
# Bridge to OMA Statement S_arxiv_2007_06066

Connects the universe-general minimal counterexample reduction in
`MinimalCounterexample_core` directly to `OMA.S_arxiv_2007_06066`:
1. `delta_three_case`: unconditionally proves `linearArboricity G = 2` for every
   2-degenerate graph on `Fin n` with `maxDegree = 3`.
2. `main_of_I1`: proves that `I1Prop` implies the full open conjecture
   `OMA.S_arxiv_2007_06066.main`.
-/

namespace Arxiv200706066Bridge

open OMA.S_arxiv_2007_06066 Arxiv200706066Core

lemma isDegenerate_eq_V {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) :
    IsDegenerate G t = IsDegenerateV G t := rfl

lemma isLinearColoring_eq_V {n k : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin k) :
    IsLinearColoring G c = IsLinearColoringV G c := rfl

lemma linearArboricity_eq_V {n : ℕ} (G : SimpleGraph (Fin n)) :
    linearArboricity G = linearArboricityV G := rfl

theorem delta_three_case :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree = 3 → linearArboricity G = 2 := by
  intro n G _ hdeg hmax
  obtain ⟨c, hc⟩ := exists_two_linear_coloring_of_le_three n (Fin n) G
    (Fintype.card_fin n) hdeg (le_of_eq hmax)
  exact la_eq_two_of_coloringV G (by omega) c hc

theorem main_of_I1 (hI1 : I1Prop) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 := by
  intro n G _ hdeg hmem
  have hmax : G.maxDegree = 3 ∨ G.maxDegree = 4 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hle4 : G.maxDegree ≤ 4 := by omega
  have hge3 : 3 ≤ G.maxDegree := by omega
  obtain ⟨c, hc⟩ := main_of_I1_V hI1 (Fin n) G hdeg hle4
  exact la_eq_two_of_coloringV G hge3 c hc

end Arxiv200706066Bridge
