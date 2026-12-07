import EvenDeg24SignMatching_core

/-!
Phase 22 Milestone 22.1 Exports (`EvenDeg24SignMatching` on `Fin n`):
- `gapS2_of_signMatching`
- `evenDeg24_signNoMono_of_signMatching`
- `main_of_evenDeg24_signMatching`
- `signMatching_of_all_deg2_fin`
- `signMatching_k3_pendant_extend_fin`
- `signMatching_c4_pendant_extend_fin`
- `signMatching_twinC4_extend_fin`
- `evenDeg24_signMatching_of_nontwin_step`
- `main_of_signMatching_nontwin_step`
-/

namespace Arxiv200706066Even24SignMatching

open SimpleGraph OMA.S_arxiv_2007_06066 Arxiv200706066Core
  Arxiv200706066Even24PivotCore Arxiv200706066Even24UnivCore
  Arxiv200706066Even24SignMatchingCore

theorem gapS2_of_signMatching (hSM : EvenDeg24SignMatchingNBMProp) : GapS2NotBothMonoProp :=
  gapS2_of_signMatching_core hSM

theorem evenDeg24_signNoMono_of_signMatching (hSM : EvenDeg24SignMatchingNBMProp) :
    EvenDeg24SignNoMonoProp :=
  evenDeg24_signNoMono_of_signMatching_core hSM

theorem main_of_evenDeg24_signMatching (hSM : EvenDeg24SignMatchingNBMProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_evenDeg24_signMatching_core hSM

theorem signMatching_of_all_deg2_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hall2 : ∀ v : Fin n, G.degree v = 2)
    (σ : Fin n → Fin 2) (mate : Fin n → Option (Fin n)) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 (Fin n) → Fin 2, SatisfiesSignMatching G σ mate c :=
  signMatching_of_all_deg2 G hall2 σ mate hmate

theorem signMatching_k3_pendant_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v1 v2 : Fin n}
    (hu4 : G.degree u = 4) (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (hv12 : G.Adj v1 v2)
    (ih12 : ∀ (σ12 : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩} → Fin 2)
        (mate12 : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩} →
          Option {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩}),
        IsV2Matching
          ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) mate12 →
        ∃ c12, SatisfiesSignMatching
          ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) σ12 mate12 c12)
    (σ : Fin n → Fin 2) (mate : Fin n → Option (Fin n)) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 (Fin n) → Fin 2, SatisfiesSignMatching G σ mate c :=
  signMatching_k3_pendant_extend hu4 hv1 hv2 huv1 huv2 hv12 ih12 σ mate hmate

theorem signMatching_c4_pendant_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u w v1 v2 : Fin n}
    (hu4 : G.degree u = 4) (hw2 : G.degree w = 2)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (ih123 : ∀ (σ123 : {z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
        z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} → Fin 2)
        (mate123 : {z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
          z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} →
          Option {z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
            z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩}),
        IsV2Matching
          (((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
            ({z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} |
              z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)) mate123 →
        ∃ c123, SatisfiesSignMatching
          (((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
            ({z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} |
              z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)) σ123 mate123 c123)
    (σ : Fin n → Fin 2) (mate : Fin n → Option (Fin n)) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 (Fin n) → Fin 2, SatisfiesSignMatching G σ mate c :=
  signMatching_c4_pendant_extend hu4 hw2 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw ih123 σ mate hmate

theorem signMatching_twinC4_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u w v1 v2 : Fin n}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (ih12 : ∀ (σ12 : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2)
        (mate12 : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} →
          Option {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩}),
        IsV2Matching
          ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)) mate12 →
        ∃ c12, SatisfiesSignMatching
          ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)) σ12 mate12 c12)
    (σ : Fin n → Fin 2) (mate : Fin n → Option (Fin n)) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 (Fin n) → Fin 2, SatisfiesSignMatching G σ mate c :=
  signMatching_twinC4_extend hu4 hw4 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw ih12 σ mate hmate

theorem evenDeg24_signMatching_of_nontwin_step (hNT : NonTwinSignMatchingStepProp) :
    EvenDeg24SignMatchingNBMProp :=
  evenDeg24_signMatching_of_nontwin_step_core hNT

theorem main_of_signMatching_nontwin_step (hNT : NonTwinSignMatchingStepProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_signMatching_nontwin_step_core hNT

end Arxiv200706066Even24SignMatching
