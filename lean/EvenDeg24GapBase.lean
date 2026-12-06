import EvenDeg24GapBase_core

/-!
Phase 20 Milestone 20.1 Exports (`EvenDeg24GapBase` on `Fin n`):
- `gapS1_of_signBi2`
- `gapS2_of_signBi2`
- `evenDeg24_signNoMono_of_signBi2`
- `main_of_evenDeg24_signBi2`
- `signNoMono_bichrom_two_of_all_deg2_fin`
- `gapS1_of_all_deg2_fin`
- `gapS2_of_all_deg2_fin`
- `signNoMono_flip_adj_deg2_mono_fin`
- `gapS2_repair_of_adj_fin`
-/

namespace Arxiv200706066Even24GapBase

open SimpleGraph OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElimCore Arxiv200706066Even24MinCECore Arxiv200706066Even24PivotCore
  Arxiv200706066Even24SignExtCore Arxiv200706066Even24BaseCore Arxiv200706066Even24UnivCore
  Arxiv200706066Even24Univ Arxiv200706066Even24GapBaseCore

theorem gapS1_of_signBi2 (hBi2 : EvenDeg24SignBi2Prop) : GapS1DiagProp :=
  Arxiv200706066Even24GapBaseCore.gapS1_of_signBi2 hBi2

theorem gapS2_of_signBi2 (hBi2 : EvenDeg24SignBi2Prop) : GapS2NotBothMonoProp :=
  Arxiv200706066Even24GapBaseCore.gapS2_of_signBi2 hBi2

theorem evenDeg24_signNoMono_of_signBi2 (hBi2 : EvenDeg24SignBi2Prop) :
    EvenDeg24SignNoMonoProp :=
  Arxiv200706066Even24GapBaseCore.evenDeg24_signNoMono_of_signBi2 hBi2

theorem main_of_evenDeg24_signBi2 (hBi2 : EvenDeg24SignBi2Prop) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_evenDeg24_signBi2_core hBi2

theorem signNoMono_bichrom_two_of_all_deg2_fin {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hall2 : ∀ v : Fin n, H.degree v = 2)
    (u w : Fin n) (huw : u ≠ w) (σ : Fin n → Fin 2) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV H c ∧
      (∀ z : Fin n, H.degree z = 2 → ¬ (∀ y : Fin n, H.Adj z y → c s(z, y) = σ z)) ∧
      (∃ y1 y2 : Fin n, H.Adj u y1 ∧ H.Adj u y2 ∧ c s(u, y1) ≠ c s(u, y2)) ∧
      (∃ y1 y2 : Fin n, H.Adj w y1 ∧ H.Adj w y2 ∧ c s(w, y1) ≠ c s(w, y2)) :=
  signNoMono_bichrom_two_of_all_deg2_fin_core H hall2 u w huw σ

theorem gapS1_of_all_deg2_fin {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hall2 : ∀ v : Fin n, H.degree v = 2)
    (u vstar : Fin n) (huv : u ≠ vstar) (σ : Fin n → Fin 2) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV H c ∧
      (∀ z : Fin n, z ≠ u → z ≠ vstar → H.degree z = 2 →
        ¬ (∀ y : Fin n, H.Adj z y → c s(z, y) = σ z)) ∧
      (((∀ y : Fin n, H.Adj u y → c s(u, y) = 0) ∧ (∀ y : Fin n, H.Adj vstar y → c s(vstar, y) = 0)) ∨
       ((∃ y1 y2 : Fin n, H.Adj u y1 ∧ H.Adj u y2 ∧ c s(u, y1) ≠ c s(u, y2)) ∧
        (∃ y1 y2 : Fin n, H.Adj vstar y1 ∧ H.Adj vstar y2 ∧ c s(vstar, y1) ≠ c s(vstar, y2))) ∨
       ((∀ y : Fin n, H.Adj u y → c s(u, y) = 1) ∧ (∀ y : Fin n, H.Adj vstar y → c s(vstar, y) = 1))) :=
  gapS1_of_all_deg2_fin_core H hall2 u vstar huv σ

theorem gapS2_of_all_deg2_fin {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hall2 : ∀ v : Fin n, H.degree v = 2)
    (u w : Fin n) (huw : u ≠ w) (a : Fin 2) (σ : Fin n → Fin 2) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV H c ∧
      (∀ z : Fin n, H.degree z = 2 → ¬ (∀ y : Fin n, H.Adj z y → c s(z, y) = σ z)) ∧
      ¬ ((∀ y : Fin n, H.Adj u y → c s(u, y) = a) ∧ (∀ y : Fin n, H.Adj w y → c s(w, y) = a)) :=
  gapS2_of_all_deg2_fin_core H hall2 u w huw a σ

theorem signNoMono_flip_adj_deg2_mono_fin {n : ℕ}
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoringV H c)
    {σ : Fin n → Fin 2}
    (hsign : ∀ x : Fin n, H.degree x = 2 → ¬ (∀ y : Fin n, H.Adj x y → c s(x, y) = σ x))
    {u z : Fin n} (huz : H.Adj u z) (hu2 : H.degree u = 2) (hz2 : H.degree z = 2)
    {a : Fin 2}
    (hu_mono : ∀ y : Fin n, H.Adj u y → c s(u, y) = a)
    (hz_ok : (∀ y : Fin n, H.Adj z y → c s(z, y) = a) ∨ σ z ≠ opp2 a) :
    ∃ c' : Sym2 (Fin n) → Fin 2, IsLinearColoringV H c' ∧
      (∀ x : Fin n, H.degree x = 2 → ¬ (∀ y : Fin n, H.Adj x y → c' s(x, y) = σ x)) ∧
      (∃ y1 y2 : Fin n, H.Adj u y1 ∧ H.Adj u y2 ∧ c' s(u, y1) ≠ c' s(u, y2)) :=
  signNoMono_flip_adj_deg2_mono_fin_core hc hsign huz hu2 hz2 hu_mono hz_ok

theorem gapS2_repair_of_adj_fin {n : ℕ}
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {u w : Fin n} (huw : H.Adj u w) (hu2 : H.degree u = 2) (hw2 : H.degree w = 2)
    (a : Fin 2) (σ : Fin n → Fin 2)
    {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoringV H c)
    (hsign : ∀ z : Fin n, H.degree z = 2 → ¬ (∀ y : Fin n, H.Adj z y → c s(z, y) = σ z)) :
    ∃ c' : Sym2 (Fin n) → Fin 2, IsLinearColoringV H c' ∧
      (∀ z : Fin n, H.degree z = 2 → ¬ (∀ y : Fin n, H.Adj z y → c' s(z, y) = σ z)) ∧
      ¬ ((∀ y : Fin n, H.Adj u y → c' s(u, y) = a) ∧ (∀ y : Fin n, H.Adj w y → c' s(w, y) = a)) :=
  gapS2_repair_of_adj_core huw hu2 hw2 a σ hc hsign

end Arxiv200706066Even24GapBase
