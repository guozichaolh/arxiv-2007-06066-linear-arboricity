import OMAStatements.S_arxiv_2007_06066
import MinimalCounterexampleTwinC4
import MinimalCounterexampleSparse23_core

namespace Arxiv200706066Sparse23

open OMA.S_arxiv_2007_06066 SimpleGraph Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066TwinC4 Arxiv200706066Sparse23Core

theorem min_ce_edge_card_le_two_n_sub_four_fin {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hmin : IsMinCounterexample G) :
    G.edgeFinset.card ≤ 2 * n - 4 :=
  (min_ce_edge_card_le_two_n_sub_four hmin).trans (by rw [Fintype.card_fin])

theorem main_of_non2deg_sparse23
    (hnon2 : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      IsSparse23V H → ¬ IsDegenerateV H 2 → H.maxDegree ≤ 4 → HasTwoLF H) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 := by
  intro n G _ hdeg hmem
  have hmax : G.maxDegree = 3 ∨ G.maxDegree = 4 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hle4 : G.maxDegree ≤ 4 := by omega
  have hge3 : 3 ≤ G.maxDegree := by omega
  obtain ⟨c, hc⟩ := main_of_non2deg_sparse23_V hnon2 (Fin n) G hdeg hle4
  exact la_eq_two_of_coloringV G hge3 c hc

end Arxiv200706066Sparse23
