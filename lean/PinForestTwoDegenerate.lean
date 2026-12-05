import OMAStatements.S_arxiv_2007_06066
import MinimalCounterexample
import PinForestTwoDegenerate_core

/-!
# Universal Upward Pin-Forest Decomposition for 2-Degenerate Graphs with Delta <= 4

Top-level theorem `two_degenerate_pin_forest_sub2reg`: for every finite 2-degenerate
graph `G : SimpleGraph (Fin n)` with `G.maxDegree <= 4`, there exist an injective rank
ordering `rank : Fin n -> N`, a pin set `M : Finset (Fin n)`, and a 2-edge-coloring
`c : Sym2 (Fin n) -> Fin 2` such that every color class has maximum degree <= 2,
back-pairs off `M` are bichromatic, and every monochromatic simple cycle has its
unique maximum-rank vertex inside `M`.

Hence if no monochromatic cycle attains its max rank inside `M` (for instance `M = ∅`),
`linearArboricity G = 2`.
-/

namespace Arxiv200706066PinForest

open OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066BipCore Arxiv200706066PinForestCore Arxiv200706066Bridge

theorem two_degenerate_pin_forest_sub2reg :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 →
      G.maxDegree ≤ 4 →
      ∃ (rank : Fin n → ℕ) (M : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 2),
        Function.Injective rank ∧
        (∀ x : Fin n, (backNbrs G rank x).card ≤ 2) ∧
        (∀ i : Fin 2, ∀ w : Fin n, (colorClassV G c i).degree w ≤ 2) ∧
        (∀ x : Fin n, x ∉ M → ∀ y1 y2 : Fin n, y1 ≠ y2 →
          y1 ∈ backNbrs G rank x → y2 ∈ backNbrs G rank x → c s(x, y1) ≠ c s(x, y2)) ∧
        (∀ (i : Fin 2) (v : Fin n) (p : (colorClassV G c i).Walk v v), p.IsCycle →
          ∃ x ∈ p.support, (∀ y ∈ p.support, rank y ≤ rank x) ∧ x ∈ M) := by
  intro n G _ hdeg hmax
  exact two_degenerate_pin_forest_V G hdeg hmax

theorem la_eq_two_of_pin_forest_no_cycle :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ∈ ({3, 4} : Finset ℕ) →
      (∃ (rank : Fin n → ℕ) (M : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 2),
        (∀ i : Fin 2, ∀ w : Fin n, (colorClassV G c i).degree w ≤ 2) ∧
        (∀ (i : Fin 2) (v : Fin n) (p : (colorClassV G c i).Walk v v), p.IsCycle →
          ∃ x ∈ p.support, (∀ y ∈ p.support, rank y ≤ rank x) ∧ x ∈ M) ∧
        (∀ (i : Fin 2) (v : Fin n) (p : (colorClassV G c i).Walk v v), p.IsCycle →
          ¬ (∃ x ∈ p.support, (∀ y ∈ p.support, rank y ≤ rank x) ∧ x ∈ M))) →
      linearArboricity G = 2 := by
  intro n G _ hmem ⟨rank, M, c, hdeg2, hcyc, hno⟩
  have hmax : G.maxDegree = 3 ∨ G.maxDegree = 4 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hge3 : 3 ≤ G.maxDegree := by omega
  have h2lf : HasTwoLF G := hasTwoLF_of_pin_forest_acyclic G rank M c hdeg2 hno hcyc
  obtain ⟨c', hc'⟩ := h2lf
  exact la_eq_two_of_coloringV G hge3 c' hc'

end Arxiv200706066PinForest
