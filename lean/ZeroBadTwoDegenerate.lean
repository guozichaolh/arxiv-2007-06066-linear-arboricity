import OMAStatements.S_arxiv_2007_06066
import MinimalCounterexample
import ZeroBadTwoDegenerate_core

/-!
# Zero-Bad-Component 2-Degenerate Delta in {3, 4} Theorem for OMA Statement S_arxiv_2007_06066

Unconditionally proves that every finite 2-degenerate graph on `Fin n` with
`G.maxDegree in {3, 4}` that admits an injective 2-degenerate vertex ordering
whose signed back-pair multigraph satisfies `NoBadComp` (no all-degree-4 connected
component with an odd count of symmetric edges) has `linearArboricity G = 2`.
-/

namespace Arxiv200706066ZeroBad

open OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066BipCore Arxiv200706066ZeroBadCore Arxiv200706066Bridge

theorem zero_bad_two_degenerate_la_eq_two :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 →
      G.maxDegree ∈ ({3, 4} : Finset ℕ) →
      (∃ rank : Fin n → ℕ, Function.Injective rank ∧
        (∀ x : Fin n, (backNbrs G rank x).card ≤ 2) ∧
        NoBadComp G rank) →
      linearArboricity G = 2 := by
  intro n G _ hdeg hmem ⟨rank, hinj, hback, hnb⟩
  have hmax : G.maxDegree = 3 ∨ G.maxDegree = 4 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hle4 : G.maxDegree ≤ 4 := by omega
  have hge3 : 3 ≤ G.maxDegree := by omega
  obtain ⟨c, hc⟩ := zero_bad_two_deg_hasTwoLF_V G hdeg hle4 rank hinj hback hnb
  exact la_eq_two_of_coloringV G hge3 c hc

end Arxiv200706066ZeroBad
