import EvenDeg24UniversalPivot_core

/-!
Phase 19 Milestone 19.1 Exports (`EvenDeg24UniversalPivot` on `Fin n`):
- `exists_deg4_two_deg2_nbrs_fin`
- `forest_maxDeg2_all_deg2_bichrom_fin`
- `signNoMono_of_all_deg2_fin`
- `signNoMono_k3_pendant_extend_fin`
- `signNoMono_c4_pendant_extend_fin`
- `signNoMono_nontwin_same_mono_extend_fin`
- `evenDeg24_signNoMono_of_two_gaps`
- `main_of_evenDeg24_two_sign_gaps`
-/

namespace Arxiv200706066Even24Univ

open SimpleGraph OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElimCore Arxiv200706066Even24MinCECore Arxiv200706066Even24PivotCore
  Arxiv200706066Even24SignExtCore Arxiv200706066Even24BaseCore Arxiv200706066Even24UnivCore

theorem exists_deg4_two_deg2_nbrs_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : IsDegenerate G 2) (heven : IsEvenDeg24 G) (hv4 : ∃ v : Fin n, G.degree v = 4) :
    ∃ u v1 v2 : Fin n, G.degree u = 4 ∧ G.degree v1 = 2 ∧ G.degree v2 = 2 ∧
      G.Adj u v1 ∧ G.Adj u v2 ∧ v1 ≠ v2 :=
  exists_deg4_two_deg2_nbrs G hdeg heven hv4

theorem forest_maxDeg2_all_deg2_bichrom_fin {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hac : H.IsAcyclic) (hmax : ∀ v : Fin n, H.degree v ≤ 2) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV H c ∧
      ∀ v : Fin n, H.degree v = 2 → ∃ y1 y2 : Fin n, H.Adj v y1 ∧ H.Adj v y2 ∧ c s(v, y1) ≠ c s(v, y2) :=
  forest_maxDeg2_all_deg2_bichrom n (by simp [Fintype.card_fin]) H hac hmax

theorem signNoMono_of_all_deg2_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hall2 : ∀ v : Fin n, G.degree v = 2) (σ : Fin n → Fin 2) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV G c ∧
      (∀ v : Fin n, G.degree v = 2 → ¬ (∀ y : Fin n, G.Adj v y → c s(v, y) = σ v)) :=
  signNoMono_of_all_deg2 n (by simp [Fintype.card_fin]) G hall2 σ

theorem signNoMono_k3_pendant_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v1 v2 : Fin n}
    (hu4 : G.degree u = 4) (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (hv12 : G.Adj v1 v2)
    (σ : Fin n → Fin 2)
    (c12 : Sym2 {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) c12)
    (hsign12 : ∀ z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩},
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1)) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV G c ∧
      (∀ v : Fin n, G.degree v = 2 → ¬ (∀ y : Fin n, G.Adj v y → c s(v, y) = σ v)) :=
  signNoMono_k3_pendant_extend hu4 hv1 hv2 huv1 huv2 hv12 σ c12 hc12 hsign12

theorem signNoMono_c4_pendant_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u w v1 v2 : Fin n}
    (hu4 : G.degree u = 4) (hw2 : G.degree w = 2)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (σ : Fin n → Fin 2)
    (c123 : Sym2 {z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
      z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} → Fin 2)
    (hc123 : IsLinearColoringV
      (((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)) c123)
    (hsign123 : ∀ z : {z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
      z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩},
      (((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).degree z = 2 →
      let σ123 := fun x : {z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
        z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} =>
        if x.1.1.1 = u then σ w else σ x.1.1.1
      ¬ (∀ y, (((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).Adj z y →
        c123 s(z, y) = σ123 z)) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV G c ∧
      (∀ v : Fin n, G.degree v = 2 → ¬ (∀ y : Fin n, G.Adj v y → c s(v, y) = σ v)) :=
  signNoMono_c4_pendant_extend hu4 hw2 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ c123 hc123 hsign123

theorem signNoMono_nontwin_same_mono_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v1 v2 w1 w2 : Fin n}
    (hu4 : G.degree u = 4)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (h12 : v1 ≠ v2)
    (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w1)
    (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w2)
    (hw1u : w1 ≠ u) (hv1w1 : G.Adj v1 w1)
    (hw2u : w2 ≠ u) (hv2w2 : G.Adj v2 w2)
    (hw12 : w1 ≠ w2) (hw1v2 : w1 ≠ v2) (hw2v1 : w2 ≠ v1)
    (σ : Fin n → Fin 2)
    (a : Fin 2)
    (cstar : Sym2 (Option {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩}) → Fin 2)
    (hcstar : IsLinearColoringV
      (starGraph ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩) cstar)
    (hmono_u : ∀ y : Option {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      (starGraph ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).Adj
          (some ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩) y →
      cstar s(some ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y) = a)
    (hmono_vs : ∀ y : Option {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      (starGraph ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).Adj none y →
      cstar s(none, y) = a)
    (hsign : ∀ z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩}, z.1.1 ≠ u →
      (starGraph ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).degree (some z) = 2 →
      ¬ (∀ y, (starGraph ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).Adj (some z) y →
        cstar s(some z, y) = σ z.1.1)) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV G c ∧
      (∀ v : Fin n, G.degree v = 2 → ¬ (∀ y : Fin n, G.Adj v y → c s(v, y) = σ v)) :=
  signNoMono_nontwin_same_mono_extend hu4 huv1 huv2 h12 honly1 honly2 hw1u hv1w1 hw2u hv2w2
    hw12 hw1v2 hw2v1 σ a cstar hcstar hmono_u hmono_vs hsign

theorem evenDeg24_signNoMono_of_two_gaps
    (hGap1 : GapS1DiagProp) (hGap2 : GapS2NotBothMonoProp) :
    EvenDeg24SignNoMonoProp :=
  Arxiv200706066Even24UnivCore.evenDeg24_signNoMono_of_two_gaps hGap1 hGap2

theorem main_of_evenDeg24_two_sign_gaps
    (hGap1 : GapS1DiagProp) (hGap2 : GapS2NotBothMonoProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_evenDeg24_two_sign_gaps_core hGap1 hGap2

end Arxiv200706066Even24Univ
