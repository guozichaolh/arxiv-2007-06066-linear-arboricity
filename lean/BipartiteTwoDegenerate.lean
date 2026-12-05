import OMAStatements.S_arxiv_2007_06066
import MinimalCounterexample
import BipartiteTwoDegenerate_core

/-!
# Bipartite 2-Degenerate Delta in {3, 4} Theorem for OMA Statement S_arxiv_2007_06066

Unconditionally proves that every finite bipartite 2-degenerate graph on `Fin n`
with `G.maxDegree in {3, 4}` satisfies `linearArboricity G = 2`.
-/

namespace Arxiv200706066Bipartite

open OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066BipCore Arxiv200706066Bridge

theorem bipartite_two_degenerate_la_eq_two :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 →
      G.maxDegree ∈ ({3, 4} : Finset ℕ) →
      (∃ side : Fin n → Bool, ∀ u v, G.Adj u v → side u ≠ side v) →
      linearArboricity G = 2 := by
  intro n G _ hdeg hmem ⟨side, hbip⟩
  have hmax : G.maxDegree = 3 ∨ G.maxDegree = 4 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hle4 : G.maxDegree ≤ 4 := by omega
  have hge3 : 3 ≤ G.maxDegree := by omega
  obtain ⟨c, hc⟩ := bipartite_two_deg_hasTwoLF_V G hdeg hle4 side hbip
  exact la_eq_two_of_coloringV G hge3 c hc

end Arxiv200706066Bipartite
