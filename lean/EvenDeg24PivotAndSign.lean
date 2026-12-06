import OMAStatements.S_arxiv_2007_06066
import EvenDeg24PivotAndSign_core

/-!
Bridge exports on `Fin n` for `EvenDeg24PivotAndSign_core`:
1. `evenDeg24_v2_bichrom_even_fin`: Even number of bichromatic degree-2 vertices in any 2-LF.
2. `evenDeg24_nontwin_pivot_extend_fin`: Universal non-twin pivot reduction & 2-LF extension.
3. `min_evenDeg24_all_pivots_twinC4_fin`: Every `V_4`-pivot with `>= 2` `V_2`-neighbors is a Twin-C4.
4. `min_evenDeg24_no_suppressible_v2_fin`: No suppressible degree-2 vertex in `IsMinEvenDeg24CE`.
5. `min_evenDeg24_no_twodeg_v2_merge_fin`: No 2-degenerate disjoint `V_2`-merge in `IsMinEvenDeg24CE`.
6. `evenDeg24_I1_of_adj_v2_fin`: Unconditional `I_1` at adjacent degree-2 vertices.
7. `main_of_evenDeg24_signNoMono`: Reduces `OMA.S_arxiv_2007_06066.main` to `EvenDeg24SignNoMonoProp`.
8. `signNoMono_nontwin_same_sign_extend_fin`: Exact `SignNoMono` extension across non-twin same-sign pivots.
9. `signNoMono_twinC4_opp_sign_extend_fin`: Exact `SignNoMono` extension across Twin-C4 opposite-sign pivots.
-/

namespace Arxiv200706066Even24Pivot

open SimpleGraph OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElimCore Arxiv200706066Even24MinCECore Arxiv200706066Even24PivotCore

theorem evenDeg24_v2_bichrom_even_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (heven : IsEvenDeg24 G) (c : Sym2 (Fin n) → Fin 2) (hc : IsLinearColoringV G c) :
    Even (Finset.univ.filter (fun v : Fin n => G.degree v = 2 ∧
      ∃ u w : Fin n, G.Adj v u ∧ G.Adj v w ∧ c s(v, u) ≠ c s(v, w))).card :=
  by convert evenDeg24_v2_bichrom_even G heven c hc

theorem evenDeg24_nontwin_pivot_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v1 v2 w1 w2 : Fin n}
    (hu4 : G.degree u = 4)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (h12 : v1 ≠ v2)
    (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w1)
    (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w2)
    (hw1u : w1 ≠ u) (hv1w1 : G.Adj v1 w1)
    (hw2u : w2 ≠ u) (hv2w2 : G.Adj v2 w2)
    (hw12 : w1 ≠ w2) (hw1v2 : w1 ≠ v2) (hw2v1 : w2 ≠ v1)
    (cstar : Sym2 (Option {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩}) → Fin 2)
    (hcstar : IsLinearColoringV
      (starGraph ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩) cstar) :
    let V1 := {y : Fin n // y ≠ v2}
    let G1 := G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))
    let G12 := G1.induce ({x : V1 | x ≠ ⟨v1, h12⟩} : Set V1)
    let u12 : {x : V1 // x ≠ ⟨v1, h12⟩} := ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩
    let w1_12 : {x : V1 // x ≠ ⟨v1, h12⟩} := ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
    let w2_12 : {x : V1 // x ≠ ⟨v1, h12⟩} := ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩
    let c12 : Sym2 {x : V1 // x ≠ ⟨v1, h12⟩} → Fin 2 := fun e => cstar (Sym2.map some e)
    let c1 := cstar s(none, some w1_12)
    let c2 := cstar s(none, some w2_12)
    ∃ c : Sym2 (Fin n) → Fin 2,
      IsLinearColoringV G c ∧
      (∀ x y : {x : V1 // x ≠ ⟨v1, h12⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      c s(v1, w1) = c1 ∧ c s(v2, w2) = c2 ∧
      (∀ a : Fin 2, c s(u, v1) = a ∧ c s(v1, w1) = a →
        (c1 = c2 ∧ a = c1) ∨ (c1 ≠ c2 ∧ a = c1 ∧ (colorClassV G12 c12 (opp2 c1)).degree u12 = 2)) ∧
      (∀ a : Fin 2, c s(u, v2) = a ∧ c s(v2, w2) = a →
        (c1 = c2 ∧ a = c2) ∨ (c1 ≠ c2 ∧ a = c2 ∧ (colorClassV G12 c12 (opp2 c2)).degree u12 = 2)) :=
  evenDeg24_nontwin_pivot_extend_V hu4 huv1 huv2 h12 honly1 honly2 hw1u hv1w1 hw2u hv2w2 hw12 hw1v2 hw2v1 cstar hcstar

theorem min_evenDeg24_all_pivots_twinC4_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) (u : Fin n) (hu4 : G.degree u = 4)
    (hge2 : 2 ≤ (Finset.univ.filter (fun v => G.Adj u v ∧ G.degree v = 2)).card) :
    (Finset.univ.filter (fun v => G.Adj u v ∧ G.degree v = 2)).card = 2 ∧
    ∃ v1 v2 w : Fin n,
      v1 ≠ v2 ∧ G.degree v1 = 2 ∧ G.degree v2 = 2 ∧ G.degree w = 4 ∧
      u ≠ w ∧ ¬ G.Adj u w ∧
      G.Adj u v1 ∧ G.Adj w v1 ∧ G.Adj u v2 ∧ G.Adj w v2 :=
  min_evenDeg24_all_pivots_twinC4 G hmin u hu4 hge2

theorem min_evenDeg24_no_suppressible_v2_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G)
    {q u v : Fin n} (hq2 : G.degree q = 2) (hqu : G.Adj q u) (hqv : G.Adj q v)
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ¬ IsDegenerateV (suppressGraph G q u v huv) 2 :=
  min_evenDeg24_no_suppressible_v2 G hmin hq2 hqu hqv huv hnadj

theorem min_evenDeg24_no_twodeg_v2_merge_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G)
    {q1 q2 : Fin n} (hq1 : G.degree q1 = 2) (hq2 : G.degree q2 = 2) (hq12 : q1 ≠ q2)
    (hdisj : ∀ x : Fin n, ¬ (G.Adj q1 x ∧ G.Adj q2 x)) :
    ¬ IsDegenerateV (mergeV2Graph G q1 q2) 2 :=
  min_evenDeg24_no_twodeg_v2_merge G hmin hq1 hq2 hq12 hdisj

theorem evenDeg24_I1_of_adj_v2_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hlf : HasTwoLF G) {p q : Fin n}
    (hp : G.degree p = 2) (hq : G.degree q = 2) (hpq : G.Adj p q) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV G c ∧
      ∃ u w : Fin n, G.Adj p u ∧ G.Adj p w ∧ c s(p, u) ≠ c s(p, w) :=
  evenDeg24_I1_of_adj_v2 G hlf hp hq hpq

theorem main_of_evenDeg24_signNoMono (hS : EvenDeg24SignNoMonoProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_evenDeg24_signNoMono_V hS

theorem signNoMono_nontwin_same_sign_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v1 v2 w1 w2 : Fin n}
    (hu4 : G.degree u = 4) (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (h12 : v1 ≠ v2)
    (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w1)
    (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w2)
    (hw1u : w1 ≠ u) (hv1w1 : G.Adj v1 w1)
    (hw2u : w2 ≠ u) (hv2w2 : G.Adj v2 w2)
    (hw12 : w1 ≠ w2) (hw1v2 : w1 ≠ v2) (hw2v1 : w2 ≠ v1)
    (σ : Fin n → Fin 2) (hσ_eq : σ v1 = σ v2)
    (cstar : Sym2 (Option {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩}) → Fin 2)
    (hcstar : IsLinearColoringV
      (starGraph ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩) cstar)
    (hsign : ∀ z : Option {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      (starGraph ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).degree z = 2 →
      let σ' : Option {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2 := fun x =>
        match x with
        | none => σ v1
        | some t => if t.1.1 = u then opp2 (σ v1) else σ t.1.1
      ¬ (∀ y, (starGraph ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).Adj z y →
        cstar s(z, y) = σ' z)) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV G c ∧
      ∀ v : Fin n, G.degree v = 2 → ¬ (∀ w : Fin n, G.Adj v w → c s(v, w) = σ v) :=
  signNoMono_nontwin_same_sign_extend hu4 hv1 hv2 huv1 huv2 h12 honly1 honly2 hw1u hv1w1 hw2u hv2w2 hw12 hw1v2 hw2v1 σ hσ_eq cstar hcstar
    (fun z hz h => hsign z hz (fun y hy => by cases z <;> exact h y hy))

theorem signNoMono_twinC4_opp_sign_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u w v1 v2 : Fin n}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (σ : Fin n → Fin 2) (hσ_opp : σ v1 ≠ σ v2)
    (c12 : Sym2 {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    (hsign12 : ∀ z : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).degree z = 2 →
      let σ12 : {x : {y : Fin n // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2 := fun x =>
        if x.1.1 = u then 0 else if x.1.1 = w then 1 else σ x.1.1
      ¬ (∀ y, ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj z y →
        c12 s(z, y) = σ12 z)) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV G c ∧
      ∀ v : Fin n, G.degree v = 2 → ¬ (∀ y : Fin n, G.Adj v y → c s(v, y) = σ v) :=
  signNoMono_twinC4_opp_sign_extend hu4 hw4 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ hσ_opp c12 hc12 hsign12

end Arxiv200706066Even24Pivot
