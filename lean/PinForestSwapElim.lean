import OMAStatements.S_arxiv_2007_06066
import MinimalCounterexample
import MinimalCounterexampleTwinC4
import PinForestCycleElim
import PinForestSwapElim_core

/-!
# Bridge to OMA Statement S_arxiv_2007_06066 for Degree-2 Pin-Swap Multi-BAD Elimination

Exports the `Fin n` specializations of `PinForestSwapElim_core`:
1. `deg2_pair_bad_comp_la_eq_two`: unconditional proof that `linearArboricity G = 2` for
   every finite `2`-degenerate `G : SimpleGraph (Fin n)` with `G.maxDegree ∈ {3, 4}` whose
   peel ordering satisfies `Deg2PairBadComp G rank` (allowing arbitrarily many BAD components).
2. `deg2_pair_bad_comp_I1_fin`: proves `I1` at any avoided degree-2 vertex placed at
   back-degree `2`.
3. `min_ce_G12_no_deg2_pair_bad_avoiding_fin`: excludes `Deg2PairBadCompAvoiding` on
   `G12` avoiding `p12` or `w12` in any minimal counterexample.
-/

namespace Arxiv200706066PinSwap

open OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066BipCore
  Arxiv200706066ZeroBadCore Arxiv200706066PinForestCore Arxiv200706066TwinC4Core
  Arxiv200706066Bridge Arxiv200706066PinElimCore Arxiv200706066PinSwapCore

theorem deg2_pair_bad_comp_la_eq_two :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) →
      (∃ rank : Fin n → ℕ, Function.Injective rank ∧
        (∀ x : Fin n, (backNbrs G rank x).card ≤ 2) ∧
        Deg2PairBadComp G rank) →
      linearArboricity G = 2 := by
  intro n G _ hdeg hmem ⟨rank, hinj, hback, hbad⟩
  have hmax : G.maxDegree = 3 ∨ G.maxDegree = 4 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hle4 : G.maxDegree ≤ 4 := by omega
  have hge3 : 3 ≤ G.maxDegree := by omega
  obtain ⟨c, hc⟩ := deg2_pair_bad_comp_hasTwoLF_V G hdeg hle4 rank hinj hback hbad
  exact la_eq_two_of_coloringV G hge3 c hc

theorem deg2_pair_bad_comp_I1_fin :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ≤ 4 →
      ∀ v : Fin n, G.degree v = 2 →
      (∃ rank : Fin n → ℕ, Function.Injective rank ∧
        (∀ x : Fin n, (backNbrs G rank x).card ≤ 2) ∧
        (backNbrs G rank v).card = 2 ∧
        Deg2PairBadCompAvoiding G rank {v}) →
      ∀ u1 u2 : Fin n, G.Adj v u1 → G.Adj v u2 → u1 ≠ u2 →
      ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoring G c ∧ c s(v, u1) ≠ c s(v, u2) := by
  intro n G _ hdeg hle4 v hv2 ⟨rank, hinj, hback, hbv, hbad⟩ u1 u2 h1 h2 hne
  obtain ⟨c, hc, hopp⟩ := deg2_pair_bad_comp_bichrom_avoiding_V G hdeg hle4 rank hinj hback {v} hbad
  have hsub : backNbrs G rank v ⊆ G.neighborFinset v := fun z hz => by
    rw [mem_backNbrs] at hz; exact (SimpleGraph.mem_neighborFinset G v z).mpr hz.1
  have heq : backNbrs G rank v = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hv2, hbv])
  have hu1_b : u1 ∈ backNbrs G rank v := heq ▸ (SimpleGraph.mem_neighborFinset G v u1).mpr h1
  have hu2_b : u2 ∈ backNbrs G rank v := heq ▸ (SimpleGraph.mem_neighborFinset G v u2).mpr h2
  exact ⟨c, hc, hopp v (by simp) u1 u2 hne hu1_b hu2_b⟩

theorem min_ce_G12_no_deg2_pair_bad_avoiding_fin {n : ℕ}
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
      (((backNbrs ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) rank
              ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩).card = 2 ∧
        Deg2PairBadCompAvoiding ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) rank
              {⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩}) ∨
       ((backNbrs ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) rank
              ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩).card = 2 ∧
        Deg2PairBadCompAvoiding ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) rank
              {⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩})) :=
  min_ce_G12_no_deg2_pair_bad_avoiding hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw

end Arxiv200706066PinSwap
