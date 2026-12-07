import EvenDeg24SignBi2Ext_core

/-!
Phase 21 Milestone 21.1 Exports (`EvenDeg24SignBi2Ext` on `Fin n`):
- `even24Prop_of_v2_indep`
- `main_of_v2_indep_evenDeg24`
- `signNoMono_k3_pendant_bichrom_v1_fin`
- `signNoMono_c4_pendant_bichrom_all_fin`
- `signNoMono_twinC4_bichrom_agree_extend_fin`
- `signNoMono_twinC4_notBothMono_bichrom_v1_fin`
- `signNoMono_nontwin_bichrom_agree_extend_fin`
-/

namespace Arxiv200706066Even24SignBi2Ext

open SimpleGraph OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElimCore Arxiv200706066MinElim Arxiv200706066Sparse23Core
  Arxiv200706066Even24MinCECore Arxiv200706066Even24PivotCore Arxiv200706066Even24SignExtCore
  Arxiv200706066Even24BaseCore Arxiv200706066Even24UnivCore Arxiv200706066Even24Univ
  Arxiv200706066Even24GapBaseCore Arxiv200706066Even24GapBase Arxiv200706066Even24SignBi2ExtCore

theorem even24Prop_of_v2_indep (hInd : EvenDeg24V2IndepProp) : EvenDeg24Prop :=
  even24Prop_of_v2_indep_core hInd

theorem main_of_v2_indep_evenDeg24 (hInd : EvenDeg24V2IndepProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_v2_indep_evenDeg24_core hInd

theorem signNoMono_k3_pendant_bichrom_v1_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v1 v2 : Fin n}
    (hu4 : G.degree u = 4) (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (hv12 : G.Adj v1 v2)
    (σ : Fin n → Fin 2)
    (c12 : Sym2 {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) c12)
    (hbichrom_u : ∃ y1 y2 : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩},
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y1 ∧
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y2 ∧
      c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y1) ≠
        c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y2))
    (hsign_rest : ∀ z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩}, z.1.1 ≠ u →
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1)) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      c s(v1, u) ≠ c s(v1, v2) ∧
      (∀ v : Fin n, G.degree v = 2 → ¬ (∀ y : Fin n, G.Adj v y → c s(v, y) = σ v)) :=
  signNoMono_k3_pendant_bichrom_v1 hu4 hv1 hv2 huv1 huv2 hv12 σ c12 hc12 hbichrom_u hsign_rest

theorem signNoMono_c4_pendant_bichrom_all_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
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
    (hbichrom_u : ∃ y1 y2 : {z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
      z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩},
      (((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).Adj
          ⟨⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, fun h => huw (congrArg (fun a => a.1.1) h)⟩ y1 ∧
      (((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).Adj
          ⟨⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, fun h => huw (congrArg (fun a => a.1.1) h)⟩ y2 ∧
      c123 s(⟨⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, fun h => huw (congrArg (fun a => a.1.1) h)⟩, y1) ≠
        c123 s(⟨⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, fun h => huw (congrArg (fun a => a.1.1) h)⟩, y2))
    (hsign_rest : ∀ z : {z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
      z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩},
      z.1.1.1 ≠ u →
      (((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, (((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).Adj z y →
        c123 s(z, y) = σ z.1.1.1)) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
        z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩}, c s(x.1.1.1, y.1.1.1) = c123 s(x, y)) ∧
      c s(v1, u) ≠ c s(v1, w) ∧ c s(v2, u) ≠ c s(v2, w) ∧ c s(w, v1) ≠ c s(w, v2) ∧
      (∀ v : Fin n, G.degree v = 2 → ¬ (∀ y : Fin n, G.Adj v y → c s(v, y) = σ v)) :=
  signNoMono_c4_pendant_bichrom_all hu4 hw2 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ c123 hc123 hbichrom_u hsign_rest

theorem signNoMono_twinC4_bichrom_agree_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u w v1 v2 : Fin n}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (σ : Fin n → Fin 2)
    (c12 : Sym2 {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    (hbichrom_u : ∃ y1 y2 : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y1 ∧
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y2 ∧
      c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y1) ≠
        c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y2))
    (hbichrom_w : ∃ y1 y2 : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y1 ∧
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y2 ∧
      c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y1) ≠
        c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y2))
    (hsign_rest : ∀ z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      z.1.1 ≠ u → z.1.1 ≠ w →
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1)) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      c s(v1, u) ≠ c s(v1, w) ∧ c s(v2, u) ≠ c s(v2, w) ∧
      (∀ v : Fin n, G.degree v = 2 → ¬ (∀ y : Fin n, G.Adj v y → c s(v, y) = σ v)) :=
  signNoMono_twinC4_bichrom_agree_extend hu4 hw4 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ
    c12 hc12 hbichrom_u hbichrom_w hsign_rest

theorem signNoMono_twinC4_notBothMono_bichrom_v1_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u w v1 v2 : Fin n}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (σ : Fin n → Fin 2) (hσ_eq : σ v1 = σ v2)
    (c12 : Sym2 {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    (hsign_u : ¬ (∀ y, ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
      ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
        ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y →
      c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y) = opp2 (σ v1)))
    (hsign_w : ¬ (∀ y, ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
      ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
        ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y →
      c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y) = opp2 (σ v1)))
    (hnbm : ¬ ((∀ y, ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y →
        c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y) = σ v1) ∧
      (∀ y, ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y →
        c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y) = σ v1)))
    (hsign_rest : ∀ z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      z.1.1 ≠ u → z.1.1 ≠ w →
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1)) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      c s(v1, u) ≠ c s(v1, w) ∧
      (∀ v : Fin n, G.degree v = 2 → ¬ (∀ y : Fin n, G.Adj v y → c s(v, y) = σ v)) :=
  signNoMono_twinC4_notBothMono_bichrom_v1 hu4 hw4 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ hσ_eq
    c12 hc12 hsign_u hsign_w hnbm hsign_rest

theorem signNoMono_nontwin_bichrom_agree_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v1 v2 w1 w2 : Fin n}
    (hu4 : G.degree u = 4)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (h12 : v1 ≠ v2)
    (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w1)
    (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w2)
    (hw1u : w1 ≠ u) (hv1w1 : G.Adj v1 w1)
    (hw2u : w2 ≠ u) (hv2w2 : G.Adj v2 w2)
    (hw12 : w1 ≠ w2) (hw1v2 : w1 ≠ v2) (hw2v1 : w2 ≠ v1)
    (σ : Fin n → Fin 2)
    (cstar : Sym2 (Option {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩}) → Fin 2)
    (hcstar : IsLinearColoringV
      (starGraph ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩) cstar)
    (hbichrom_u : ∃ y1 y2 : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y1 ∧
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y2 ∧
      cstar s(some ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, some y1) ≠
        cstar s(some ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, some y2))
    (hbichrom_vstar :
      cstar s(none, some ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩) ≠
        cstar s(none, some ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩))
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
      (∀ x y : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩},
        c s(x.1.1, y.1.1) = cstar s(some x, some y)) ∧
      c s(v1, u) ≠ c s(v1, w1) ∧ c s(v2, u) ≠ c s(v2, w2) ∧
      (∀ v : Fin n, G.degree v = 2 → ¬ (∀ y : Fin n, G.Adj v y → c s(v, y) = σ v)) :=
  signNoMono_nontwin_bichrom_agree_extend hu4 huv1 huv2 h12 honly1 honly2 hw1u hv1w1 hw2u hv2w2
    hw12 hw1v2 hw2v1 σ cstar hcstar hbichrom_u hbichrom_vstar hsign

end Arxiv200706066Even24SignBi2Ext
