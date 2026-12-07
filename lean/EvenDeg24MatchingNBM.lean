import EvenDeg24MatchingNBM_core

/-!
Phase 23 Milestone 23.1 Exports (`EvenDeg24MatchingNBM` on `Fin n`):
- `main_of_evenDeg24_matchingNBM`
- `exists_twoReg_disjointK4_no_nbm_fin`
- `exists_twoReg_delta2_conflict_no_nbm_fin`
- `matchingNBM_of_all_deg2_fin`
- `matchingNBM_adj_v2_extend_fin`
- `matchingNBM_twinC4_extend_fin`
- `matchingNBM_degR0_extend_fin`
- `matchingNBM_nontwin_no_ext_extend_fin`
- `evenDeg24_matchingNBM_of_nontwin_ext_step`
- `main_of_matchingNBM_nontwin_ext_step`
-/

namespace Arxiv200706066Even24MatchingNBM

open SimpleGraph OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066MinElimCore
  Arxiv200706066Even24PivotCore Arxiv200706066Even24UnivCore
  Arxiv200706066Even24SignMatchingCore Arxiv200706066Even24MatchingNBMCore

theorem main_of_evenDeg24_matchingNBM (hMN : EvenDeg24MatchingNBMProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_evenDeg24_matchingNBM_core hMN

theorem exists_twoReg_disjointK4_no_nbm_fin :
    ∃ (G F : SimpleGraph (Fin 12)) (_ : DecidableRel G.Adj) (_ : DecidableRel F.Adj),
      IsDegenerate G 2 ∧ (∀ v : Fin 12, G.degree v = 2) ∧ (∀ v : Fin 12, F.degree v ≤ 3) ∧
      ∀ c : Sym2 (Fin 12) → Fin 2, IsLinearColoringV G c →
        ∃ a b : Fin 12, F.Adj a b ∧ IsMonoAt G c a ∧ IsMonoAt G c b :=
  exists_twoReg_disjointK4_no_nbm

theorem exists_twoReg_delta2_conflict_no_nbm_fin :
    ∃ (G F : SimpleGraph (Fin 21)) (_ : DecidableRel G.Adj) (_ : DecidableRel F.Adj),
      IsDegenerate G 2 ∧ (∀ v : Fin 21, G.degree v = 2) ∧ (∀ v : Fin 21, F.degree v ≤ 2) ∧
      ∀ c : Sym2 (Fin 21) → Fin 2, IsLinearColoringV G c →
        ∃ a b : Fin 21, F.Adj a b ∧ IsMonoAt G c a ∧ IsMonoAt G c b :=
  exists_twoReg_delta2_conflict_no_nbm

theorem matchingNBM_of_all_deg2_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hall2 : ∀ v : Fin n, G.degree v = 2)
    (mate : Fin n → Option (Fin n)) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 (Fin n) → Fin 2, SatisfiesMatchingNBM G mate c :=
  matchingNBM_of_all_deg2 G hall2 mate hmate

theorem matchingNBM_adj_v2_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : IsDegenerate G 2) (heven : IsEvenDeg24 G)
    (ih : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj],
      Fintype.card U < n → IsDegenerateV H 2 → IsEvenDeg24 H →
      ∀ (mateH : U → Option U), IsV2Matching H mateH →
      ∃ cH : Sym2 U → Fin 2, SatisfiesMatchingNBM H mateH cH)
    {v1 v2 : Fin n} (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2) (hv12 : G.Adj v1 v2)
    (mate : Fin n → Option (Fin n)) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 (Fin n) → Fin 2, SatisfiesMatchingNBM G mate c :=
  matchingNBM_adj_v2_extend hdeg heven
    (fun H _ hlt => ih H (by simpa using hlt)) hv1 hv2 hv12 mate hmate

theorem matchingNBM_twinC4_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : IsDegenerate G 2) (heven : IsEvenDeg24 G)
    (ih : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj],
      Fintype.card U < n → IsDegenerateV H 2 → IsEvenDeg24 H →
      ∀ (mateH : U → Option U), IsV2Matching H mateH →
      ∃ cH : Sym2 U → Fin 2, SatisfiesMatchingNBM H mateH cH)
    {u w v1 v2 : Fin n}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (mate : Fin n → Option (Fin n)) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 (Fin n) → Fin 2, SatisfiesMatchingNBM G mate c :=
  matchingNBM_twinC4_extend hdeg heven
    (fun H _ hlt => ih H (by simpa using hlt))
    hu4 hw4 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw mate hmate

theorem matchingNBM_degR0_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : IsDegenerate G 2) (heven : IsEvenDeg24 G)
    (ih : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj],
      Fintype.card U < n → IsDegenerateV H 2 → IsEvenDeg24 H →
      ∀ (mateH : U → Option U), IsV2Matching H mateH →
      ∃ cH : Sym2 U → Fin 2, SatisfiesMatchingNBM H mateH cH)
    {u : Fin n} (hu4 : G.degree u = 4)
    {v w : Fin 4 → Fin n}
    (hv_inj : Function.Injective v) (hv_deg : ∀ i : Fin 4, G.degree (v i) = 2)
    (huv : ∀ i : Fin 4, G.Adj u (v i))
    (hw_ne_u : ∀ i : Fin 4, w i ≠ u) (hvw : ∀ i : Fin 4, G.Adj (v i) (w i))
    (honly : ∀ i : Fin 4, ∀ z : Fin n, G.Adj (v i) z → z = u ∨ z = w i)
    (hw_inj : Function.Injective w) (hw_ne_v : ∀ i j : Fin 4, w i ≠ v j)
    (mate : Fin n → Option (Fin n)) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 (Fin n) → Fin 2, SatisfiesMatchingNBM G mate c :=
  matchingNBM_degR0_extend hdeg heven
    (fun H _ hlt => ih H (by simpa using hlt))
    hu4 hv_inj hv_deg huv hw_ne_u hvw honly hw_inj hw_ne_v mate hmate

theorem matchingNBM_nontwin_no_ext_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : IsDegenerate G 2) (heven : IsEvenDeg24 G)
    (ih : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj],
      Fintype.card U < n → IsDegenerateV H 2 → IsEvenDeg24 H →
      ∀ (mateH : U → Option U), IsV2Matching H mateH →
      ∃ cH : Sym2 U → Fin 2, SatisfiesMatchingNBM H mateH cH)
    {u v1 v2 w1 w2 : Fin n}
    (hu4 : G.degree u = 4) (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (h12 : v1 ≠ v2) (hn12 : ¬ G.Adj v1 v2)
    (hw1u : w1 ≠ u) (hv1w1 : G.Adj v1 w1) (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w1)
    (hw2u : w2 ≠ u) (hv2w2 : G.Adj v2 w2) (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w2)
    (hw12 : w1 ≠ w2)
    (mate : Fin n → Option (Fin n)) (hmate : IsV2Matching G mate)
    (hno1 : ∀ z : Fin n, mate v1 = some z → z = v2)
    (hno2 : ∀ z : Fin n, mate v2 = some z → z = v1) :
    ∃ c : Sym2 (Fin n) → Fin 2, SatisfiesMatchingNBM G mate c :=
  matchingNBM_nontwin_no_ext_extend hdeg heven
    (fun H _ hlt => ih H (by simpa using hlt))
    hu4 hv1 hv2 huv1 huv2 h12 hn12 hw1u hv1w1 honly1 hw2u hv2w2 honly2 hw12 mate hmate hno1 hno2

theorem evenDeg24_matchingNBM_of_nontwin_ext_step (hNT : NonTwinExtMatchingStepProp) :
    EvenDeg24MatchingNBMProp :=
  evenDeg24_matchingNBM_of_nontwin_ext_step_core hNT

theorem main_of_matchingNBM_nontwin_ext_step (hNT : NonTwinExtMatchingStepProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_matchingNBM_nontwin_ext_step_core hNT

end Arxiv200706066Even24MatchingNBM
