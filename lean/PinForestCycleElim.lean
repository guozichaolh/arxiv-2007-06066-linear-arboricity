import OMAStatements.S_arxiv_2007_06066
import MinimalCounterexample
import PinForestCycleElim_core

/-!
# Bridge to OMA Statement S_arxiv_2007_06066 for Pin-Forest Escape & G12 Obstructions

Exports the `Fin n` specializations of `PinForestCycleElim_core`:
1. `la_eq_two_of_pin_forest_escape` & `main_of_pin_forest_escape`: unconditionally reduces
   `OMA.S_arxiv_2007_06066.main` to proving `PinForestEscape G` for `maxDegree = 4`.
2. `bipartite_I1_fin`: every bipartite 2-degenerate graph with `maxDegree <= 4` satisfies `I1`
   at every degree-2 vertex.
3. `min_ce_G12_not_bipartite_fin` & `min_ce_G12_no_NoBadComp_top_fin`: any vertex-minimal
   counterexample `G` leaves `G12 := G \ {v1, v2}` non-bipartite and without any `NoBadComp`
   peel ordering placing `p12` or `w12` at full back-degree `2`.
-/

namespace Arxiv200706066PinElim

open OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066BipCore
  Arxiv200706066ZeroBadCore Arxiv200706066PinForestCore Arxiv200706066TwinC4Core
  Arxiv200706066Bridge Arxiv200706066PinElimCore

theorem la_eq_two_of_pin_forest_escape :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ∈ ({3, 4} : Finset ℕ) →
      PinForestEscape G →
      linearArboricity G = 2 := by
  intro n G _ hmem hesc
  have hmax : G.maxDegree = 3 ∨ G.maxDegree = 4 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hge3 : 3 ≤ G.maxDegree := by omega
  obtain ⟨c, hc⟩ := hasTwoLF_of_pin_forest_escape G hesc
  exact la_eq_two_of_coloringV G hge3 c hc

theorem main_of_pin_forest_escape
    (h4 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree = 4 → PinForestEscape G) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 := by
  intro n G _ hdeg hmem
  have hmax : G.maxDegree = 3 ∨ G.maxDegree = 4 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hmax with h3 | h4_eq
  · exact delta_three_case n G hdeg h3
  · exact la_eq_two_of_pin_forest_escape n G hmem (h4 n G hdeg h4_eq)

theorem bipartite_I1_fin :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ≤ 4 →
      (∃ side : Fin n → Bool, ∀ u v, G.Adj u v → side u ≠ side v) →
      ∀ v : Fin n, G.degree v = 2 →
      ∀ u1 u2 : Fin n, G.Adj v u1 → G.Adj v u2 → u1 ≠ u2 →
      ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c ∧ c s(v, u1) ≠ c s(v, u2) := by
  intro n G _ hdeg hle4 ⟨side, hbip⟩ v hv2 u1 u2 h1 h2 hne
  obtain ⟨c, hc, hdeg_le1⟩ := bipartite_deg2_bichrom_V G hdeg hle4 side hbip hv2
  refine ⟨c, hc, ?_⟩
  intro heq
  let a := c s(v, u1)
  have h1_mem : u1 ∈ (colorClassV G c a).neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset, colorClassV_adj]
    exact ⟨h1, rfl⟩
  have h2_mem : u2 ∈ (colorClassV G c a).neighborFinset v := by
    rw [SimpleGraph.mem_neighborFinset, colorClassV_adj]
    exact ⟨h2, heq.symm⟩
  have hcard2 : 2 ≤ ((colorClassV G c a).neighborFinset v).card :=
    Finset.one_lt_card.mpr ⟨u1, h1_mem, u2, h2_mem, hne⟩
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard2
  have h1_le := hdeg_le1 a
  omega

theorem min_ce_G12_not_bipartite_fin {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ¬ ∃ side : {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} //
        x ∈ ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)} → Bool,
      ∀ u v,
        ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
          ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)).Adj u v →
          side u ≠ side v :=
  min_ce_G12_not_bipartite hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw

theorem min_ce_G12_no_NoBadComp_top_fin {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ¬ ∃ rank : {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} //
        x ∈ ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)} → ℕ,
      Function.Injective rank ∧
      (∀ x, (backNbrs ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
          ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) rank x).card ≤ 2) ∧
      NoBadComp ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
          ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) rank ∧
      ((backNbrs ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
          ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) rank
            ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩).card = 2 ∨
       (backNbrs ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
          ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) rank
            ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩).card = 2) :=
  min_ce_G12_no_NoBadComp_top hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw

end Arxiv200706066PinElim
