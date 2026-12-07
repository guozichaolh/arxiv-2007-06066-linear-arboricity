import EvenDeg24GapBase

/-!
Phase 21 Milestone 21.1 -- `V_2`-Independent Reduction & Agreement-Preserving `SignBi2` Extensions
(`EvenDeg24SignBi2Ext_core`):

1. `EvenDeg24V2IndepProp` & `main_of_v2_indep_evenDeg24_core`: unconditional reduction of
   `OMA.S_arxiv_2007_06066.main` to `V_2`-independent `2`-degenerate `{2, 4}`-regular graphs.
2. `signNoMono_k3_pendant_bichrom_v1`: `K_3` pendant agreement-preserving extension making `v1` bichromatic.
3. `signNoMono_c4_pendant_bichrom_all`: `C_4` pendant agreement-preserving extension making all of
   `v1, v2, w` bichromatic.
4. `signNoMono_twinC4_bichrom_agree_extend`, `signNoMono_twinC4_notBothMono_bichrom_v1`, &
   `signNoMono_nontwin_bichrom_agree_extend`: agreement-preserving Twin-`C_4` and Non-Twin extensions.
-/

namespace Arxiv200706066Even24SignBi2ExtCore

open SimpleGraph Finset OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElimCore Arxiv200706066MinElim Arxiv200706066Sparse23Core
  Arxiv200706066Even24MinCECore Arxiv200706066Even24PivotCore Arxiv200706066Even24SignExtCore
  Arxiv200706066Even24BaseCore Arxiv200706066Even24UnivCore Arxiv200706066Even24Univ
  Arxiv200706066Even24GapBaseCore Arxiv200706066Even24GapBase

section V2IndepReduction

/-- Every `V_2`-independent finite `2`-degenerate `{2, 4}`-regular graph admits a `2`-LF. -/
def EvenDeg24V2IndepProp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegenerateV G 2 → IsEvenDeg24 G →
    (∀ u v : Fin n, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v) →
    HasTwoLF G

theorem even24Prop_of_v2_indep_core (hInd : EvenDeg24V2IndepProp) : EvenDeg24Prop := by
  by_contra hnot
  dsimp only [EvenDeg24Prop] at hnot
  push Not at hnot
  let P : ℕ → Prop := fun m =>
    ∃ (G : SimpleGraph (Fin m)) (_ : DecidableRel G.Adj),
      IsDegenerateV G 2 ∧ IsEvenDeg24 G ∧ ¬ HasTwoLF G
  have hexP : ∃ m, P m := hnot
  classical
  let n := Nat.find hexP
  obtain ⟨G, _, hdegG, hevenG, hnoG⟩ := Nat.find_spec hexP
  have hmin : IsMinEvenDeg24CE G := by
    refine ⟨hdegG, hevenG, hnoG, fun m H _ hm hdegH hevenH => ?_⟩
    by_contra hnoH
    exact Nat.find_min hexP hm ⟨H, inferInstance, hdegH, hevenH, hnoH⟩
  exact hnoG (hInd n G hdegG hevenG (min_evenDeg24_deg2_indep G hmin))

theorem main_of_v2_indep_evenDeg24_core (hInd : EvenDeg24V2IndepProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_evenDeg24 (even24Prop_of_v2_indep_core hInd)

end V2IndepReduction

section K3AndC4BichromAgreeExtensions

/-- `K_3` pendant agreement-preserving extension: when `u` is bichromatic in `G \ {v1, v2}`,
extends preserving `c12` on `V_{12}`, maintaining `SignNoMono(G, σ)`, and making `v1` bichromatic. -/
theorem signNoMono_k3_pendant_bichrom_v1 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v1 v2 : V}
    (hu4 : G.degree u = 4) (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (hv12 : G.Adj v1 v2)
    (σ : V → Fin 2)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) c12)
    (hbichrom_u : ∃ y1 y2 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩},
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y1 ∧
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y2 ∧
      c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y1) ≠
        c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y2))
    (hsign_rest : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩}, z.1.1 ≠ u →
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      c s(v1, u) ≠ c s(v1, v2) ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) := by
  classical
  let h12 : v1 ≠ v2 := hv12.ne
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ≠ v1_1}
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
  have honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = v2 := by
    obtain ⟨_, _, _, _, _, ho⟩ := exists_pair_of_degree_eq_two G hv1
    intro z hz
    rcases (ho u).mp huv1.symm with rfl | rfl <;> rcases (ho v2).mp hv12 with rfl | rfl
    · exact False.elim (huv2.ne rfl)
    · exact (ho z).mp hz
    · exact ((ho z).mp hz).symm
    · exact False.elim (huv2.ne rfl)
  have honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = v1 := by
    obtain ⟨_, _, _, _, _, ho⟩ := exists_pair_of_degree_eq_two G hv2
    intro z hz
    rcases (ho u).mp huv2.symm with rfl | rfl <;> rcases (ho v1).mp hv12.symm with rfl | rfl
    · exact False.elim (huv1.ne rfl)
    · exact (ho z).mp hz
    · exact ((ho z).mp hz).symm
    · exact False.elim (huv1.ne rfl)
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 := fun z hz => by
    rcases honly1 z.1 hz with h | h
    · exact Subtype.ext h
    · exact False.elim (z.2 h)
  have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
  have hdeg_u12 : G12.degree u12 = 2 := by
    convert degree_induce2_eq_two G h12 huv1 huv2 hu4
  have hdeg_v1 : G1.degree v1_1 = 1 := by
    have h1 : G1.degree v1_1 + 1 = G.degree v1 := by
      convert degree_induce_ne_add_one G hv12.symm using 2
    omega
  have hu_le1 : ∀ i : Fin 2, (colorClassV G12 c12 i).degree u12 ≤ 1 := by
    intro i
    obtain ⟨y1, y2, hy1, hy2, hyne⟩ := hbichrom_u
    have hpos : 1 ≤ (colorClassV G12 c12 (opp2 i)).degree u12 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      rcases fin2_eq_or_eq (c12 s(u12, y1)) (opp2 i) with h1 | h1
      · exact Finset.card_pos.mpr ⟨y1, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy1, h1⟩)⟩
      · have h2 : c12 s(u12, y2) = opp2 i := by
          rcases fin2_eq_or_eq (c12 s(u12, y2)) (opp2 i) with ha | hb
          · exact ha
          · exact False.elim (hyne (h1.trans hb.symm))
        exact Finset.card_pos.mpr ⟨y2, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy2, h2⟩)⟩
    have hsum := colorClassV_degree_add G12 c12 u12 i
    omega
  let a := σ v2
  let b := opp2 a
  let col1 : V1 → Fin 2 := fun _ => a
  let col2 : V → Fin 2 := fun _ => b
  let c1_ext := extendColoring v1_1 c12 col1
  let c := extendColoring v2 c1_ext col2
  have hc1 : IsLinearColoringV G1 c1_ext :=
    isLinearColoringV_extend_deg1 G1 hG1_vu hG1_only1 c12 hc12 a (hu_le1 a)
  have hu_b : (colorClassV G1 c1_ext b).degree u1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hu1_v1
    change (colorClassV G1 c1_ext b).degree u1 =
      (colorClassV G12 c12 b).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = b then 1 else 0) at heq
    have hne : col1 u1 ≠ b := (opp2_ne a).symm
    rw [if_neg (fun h => hne h.2), Nat.add_zero] at heq
    rw [heq]; exact hu_le1 b
  have hv1_b_zero : (colorClassV G1 c1_ext b).degree v1_1 = 0 := by
    have hpos_a : 1 ≤ (colorClassV G1 c1_ext a).degree v1_1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u1, (mem_neighborFinset _ v1_1 u1).mpr
        ((colorClassV_adj _ _ _ _ _).mpr ⟨hG1_vu, extendColoring_self_left v1_1 u1 c12 col1⟩)⟩
    have hs := colorClassV_degree_add G1 c1_ext v1_1 a
    change (colorClassV G1 c1_ext a).degree v1_1 + (colorClassV G1 c1_ext b).degree v1_1 = G1.degree v1_1 at hs
    omega
  have hnr : ¬ (colorClassV G1 c1_ext b).Reachable u1 v1_1 :=
    fun h => not_reachable_of_degree_zero hv1_b_zero hu1_v1.symm h.symm
  have hc : IsLinearColoringV G c :=
    isLinearColoringV_extend_deg2_same G huv1.ne huv2.symm hv12.symm honly2 c1_ext hc1 b
      hu_b (hv1_b_zero.le.trans (Nat.zero_le 1)) hnr
  have hagree : ∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y) := fun x y => by
    dsimp only [c, c1_ext]
    rw [extendColoring_ne v2 x.1.1 y.1.1 _ col2 x.1.2 y.1.2]
    exact extendColoring_ne v1_1 x.1 y.1 c12 col1 x.2 y.2
  have hv1u : c s(v1, u) = a := by
    dsimp only [c, c1_ext]
    rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
    exact extendColoring_self_left v1_1 u1 c12 col1
  have hv1v2 : c s(v1, v2) = b := by
    dsimp only [c]
    rw [Sym2.eq_swap]
    exact extendColoring_self_left v2 v1 c1_ext col2
  have hbi1 : c s(v1, u) ≠ c s(v1, v2) := by
    rw [hv1u, hv1v2]
    exact (opp2_ne a).symm
  refine ⟨c, hc, hagree, hbi1, fun z hz hall => ?_⟩
  by_cases hz2 : z = v2
  · rw [hz2] at hall
    have he := hall u huv2.symm
    have hvu : c s(v2, u) = b := extendColoring_self_left v2 u c1_ext col2
    rw [hvu] at he
    exact opp2_ne a he
  · by_cases hz1 : z = v1
    · rw [hz1] at hall
      exact hbi1 ((hall u huv1.symm).trans (hall v2 hv12).symm)
    · have hzu : z ≠ u := fun h => by rw [h] at hz; omega
      let z12 : V12 := ⟨⟨z, hz2⟩, fun h => hz1 (congrArg Subtype.val h)⟩
      have hnot_zv1 : ¬ G1.Adj z12.1 v1_1 := fun hadj => by
        rcases honly1 z hadj.symm with h | h <;> [exact hzu h; exact hz2 h]
      have hd1 : G12.degree z12 = G1.degree z12.1 :=
        degree_induce_ne_eq_of_not_adj G1 z12.2 hnot_zv1
      have hnot_zv2 : ¬ G.Adj z v2 := fun hadj => by
        rcases honly2 z hadj.symm with h | h <;> [exact hzu h; exact hz1 h]
      have hd0 : G1.degree z12.1 = G.degree z :=
        degree_induce_ne_eq_of_not_adj G hz2 hnot_zv2
      have hdeg_z12 : G12.degree z12 = 2 := hd1.trans (hd0.trans hz)
      refine hsign_rest z12 hzu hdeg_z12 fun y hy => ?_
      rw [← hagree z12 y]
      exact hall y.1.1 hy

/-- `C_4` pendant (`G.degree w = 2`) agreement-preserving extension: when `u` is bichromatic in
`G \ {v1, v2, w}`, extends preserving `c123` on `V_{123}`, maintaining `SignNoMono(G, σ)`, and making
all three of `v1, v2, w` bichromatic. -/
theorem signNoMono_c4_pendant_bichrom_all {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v1 v2 : V}
    (hu4 : G.degree u = 4) (hw2 : G.degree w = 2)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (σ : V → Fin 2)
    (c123 : Sym2 {z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
      z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} → Fin 2)
    (hc123 : IsLinearColoringV
      (((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)) c123)
    (hbichrom_u : ∃ y1 y2 : {z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
      z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩},
      (((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).Adj
          ⟨⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, fun h => huw (congrArg (fun a => a.1.1) h)⟩ y1 ∧
      (((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).Adj
          ⟨⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, fun h => huw (congrArg (fun a => a.1.1) h)⟩ y2 ∧
      c123 s(⟨⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, fun h => huw (congrArg (fun a => a.1.1) h)⟩, y1) ≠
        c123 s(⟨⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, fun h => huw (congrArg (fun a => a.1.1) h)⟩, y2))
    (hsign_rest : ∀ z : {z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
      z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩},
      z.1.1.1 ≠ u →
      (((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, (((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).Adj z y →
        c123 s(z, y) = σ z.1.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
        z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩}, c s(x.1.1.1, y.1.1.1) = c123 s(x, y)) ∧
      c s(v1, u) ≠ c s(v1, w) ∧ c s(v2, u) ≠ c s(v2, w) ∧ c s(w, v1) ≠ c s(w, v2) ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) := by
  classical
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let V12 := {x : V1 // x ≠ v1_1}
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  let V123 := {z : V12 // z ≠ w12}
  let G123 := G12.induce ({z : V12 | z ≠ w12} : Set V12)
  let u123 : V123 := ⟨u12, fun h => huw (congrArg (fun x : V12 => x.1.1) h)⟩
  have huw1 : u1 ≠ w1 := fun h => huw (congrArg Subtype.val h)
  have huw12 : u12 ≠ w12 := fun h => huw (congrArg (fun x : V12 => x.1.1) h)
  have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
  have hw1_v1 : w1 ≠ v1_1 := fun h => hwv1.ne (congrArg Subtype.val h)
  have honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w := by
    obtain ⟨_, _, _, _, _, ho⟩ := exists_pair_of_degree_eq_two G hv1
    intro z hz
    rcases (ho u).mp huv1.symm with rfl | rfl <;> rcases (ho w).mp hwv1.symm with rfl | rfl
    · exact False.elim (huw rfl)
    · exact (ho z).mp hz
    · exact ((ho z).mp hz).symm
    · exact False.elim (huw rfl)
  have honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w := by
    obtain ⟨_, _, _, _, _, ho⟩ := exists_pair_of_degree_eq_two G hv2
    intro z hz
    rcases (ho u).mp huv2.symm with rfl | rfl <;> rcases (ho w).mp hwv2.symm with rfl | rfl
    · exact False.elim (huw rfl)
    · exact (ho z).mp hz
    · exact ((ho z).mp hz).symm
    · exact False.elim (huw rfl)
  have honlyw : ∀ z, G.Adj w z → z = v1 ∨ z = v2 := by
    obtain ⟨_, _, _, _, _, ho⟩ := exists_pair_of_degree_eq_two G hw2
    intro z hz
    rcases (ho v1).mp hwv1 with rfl | rfl <;> rcases (ho v2).mp hwv2 with rfl | rfl
    · exact False.elim (h12 rfl)
    · exact (ho z).mp hz
    · exact ((ho z).mp hz).symm
    · exact False.elim (h12 rfl)
  have hdeg_w12 : G12.degree w12 = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_neighborFinset] at hy
    rcases honlyw y.1.1 hy with h | h
    · exact y.2 (Subtype.ext h)
    · exact y.1.2 h
  have hdeg_u12 : G12.degree u12 = 2 := by
    convert degree_induce2_eq_two G h12 huv1 huv2 hu4
  have hnot_adj_uw : ¬ G12.Adj u12 w12 := fun h => by
    rcases honlyw u h.symm with rfl | rfl <;> [exact huv1.ne rfl; exact huv2.ne rfl]
  have hdeg_u123 : G123.degree u123 = 2 :=
    (degree_induce_ne_eq_of_not_adj G12 huw12 hnot_adj_uw).trans hdeg_u12
  let c12 := extendColoring w12 c123 (fun _ => 0)
  have hc12 : IsLinearColoringV G12 c12 := isLinearColoringV_extend_deg0 G12 hdeg_w12 c123 hc123
  have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
  have hG1_vw : G1.Adj v1_1 w1 := hwv1.symm
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 ∨ z = w1 := fun z hz => by
    rcases honly1 z.1 hz with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
  have h_w12_zero : ∀ i : Fin 2, (colorClassV G12 c12 i).degree w12 = 0 := fun i => by
    have := degree_le_of_le (colorClassV_le G12 c12 i) w12; omega
  have h_u12_eq : ∀ i : Fin 2, (colorClassV G12 c12 i).degree u12 = (colorClassV G123 c123 i).degree u123 := fun i => by
    have heq := degree_colorClassV_extendColoring_ne G12 w12 c123 (fun _ => 0) i huw12
    change (colorClassV G12 c12 i).degree u12 =
      (colorClassV G123 c123 i).degree u123 + (if G12.Adj w12 u12 ∧ (0 : Fin 2) = i then 1 else 0) at heq
    rw [if_neg (fun h => hnot_adj_uw h.1.symm), Nat.add_zero] at heq
    exact heq
  have hu_le1 : ∀ i : Fin 2, (colorClassV G123 c123 i).degree u123 ≤ 1 := by
    intro i
    obtain ⟨y1, y2, hy1, hy2, hyne⟩ := hbichrom_u
    have hpos : 1 ≤ (colorClassV G123 c123 (opp2 i)).degree u123 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      rcases fin2_eq_or_eq (c123 s(u123, y1)) (opp2 i) with h1 | h1
      · exact Finset.card_pos.mpr ⟨y1, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy1, h1⟩)⟩
      · have h2 : c123 s(u123, y2) = opp2 i := by
          rcases fin2_eq_or_eq (c123 s(u123, y2)) (opp2 i) with ha | hb
          · exact ha
          · exact False.elim (hyne (h1.trans hb.symm))
        exact Finset.card_pos.mpr ⟨y2, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy2, h2⟩)⟩
    have hsum := colorClassV_degree_add G123 c123 u123 i
    omega
  let col1 : V1 → Fin 2 := fun z => if z = u1 then 0 else 1
  let col2 : V → Fin 2 := fun z => if z = u then 1 else 0
  let c1_ext := extendColoring v1_1 c12 col1
  let c := extendColoring v2 c1_ext col2
  have hc1 : IsLinearColoringV G1 c1_ext :=
    isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 0 1 (by decide)
      (by change (colorClassV G12 c12 0).degree u12 ≤ 1; rw [h_u12_eq 0]; exact hu_le1 0)
      (by change (colorClassV G12 c12 1).degree w12 ≤ 1; rw [h_w12_zero 1]; exact Nat.zero_le 1)
  have hu_1 : (colorClassV G1 c1_ext 1).degree u1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 1 hu1_v1
    change (colorClassV G1 c1_ext 1).degree u1 =
      (colorClassV G12 c12 1).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = 1 then 1 else 0) at heq
    have hne01 : col1 u1 ≠ 1 := by simp [col1]
    rw [h_u12_eq 1, if_neg (fun h => hne01 h.2), Nat.add_zero] at heq
    rw [heq]; exact hu_le1 1
  have hw_0 : (colorClassV G1 c1_ext 0).degree w1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 0 hw1_v1
    change (colorClassV G1 c1_ext 0).degree w1 =
      (colorClassV G12 c12 0).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = 0 then 1 else 0) at heq
    have hne10 : col1 w1 ≠ 0 := by simp [col1, huw1.symm]
    rw [h_w12_zero 0, if_neg (fun h => hne10 h.2)] at heq
    omega
  have hc : IsLinearColoringV G c :=
    isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 1 0 (by decide) hu_1 hw_0
  have hagree : ∀ x y : V123, c s(x.1.1.1, y.1.1.1) = c123 s(x, y) := fun x y => by
    dsimp only [c, c1_ext, c12]
    rw [extendColoring_ne v2 x.1.1.1 y.1.1.1 _ col2 x.1.1.2 y.1.1.2]
    rw [extendColoring_ne v1_1 x.1.1 y.1.1 _ col1 x.1.2 y.1.2]
    exact extendColoring_ne w12 x.1 y.1 c123 (fun _ => 0) x.2 y.2
  have hv1u : c s(v1, u) = 0 := by
    dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
    exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
  have hv1w : c s(v1, w) = 1 := by
    dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
    exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
  have hv2u : c s(v2, u) = 1 := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
  have hv2w : c s(v2, w) = 0 := (extendColoring_self_left v2 w c1_ext col2).trans (if_neg huw.symm)
  have hbi1 : c s(v1, u) ≠ c s(v1, w) := by rw [hv1u, hv1w]; decide
  have hbi2 : c s(v2, u) ≠ c s(v2, w) := by rw [hv2u, hv2w]; decide
  have hbiw : c s(w, v1) ≠ c s(w, v2) := by
    rw [Sym2.eq_swap, hv1w, Sym2.eq_swap, hv2w]; decide
  refine ⟨c, hc, hagree, hbi1, hbi2, hbiw, fun z hz hall => ?_⟩
  by_cases hz2 : z = v2
  · rw [hz2] at hall; exact hbi2 ((hall u huv2.symm).trans (hall w hwv2.symm).symm)
  · by_cases hz1 : z = v1
    · rw [hz1] at hall; exact hbi1 ((hall u huv1.symm).trans (hall w hwv1.symm).symm)
    · by_cases hzw : z = w
      · rw [hzw] at hall; exact hbiw ((hall v1 hwv1).trans (hall v2 hwv2).symm)
      · have hzu : z ≠ u := fun h => by rw [h] at hz; omega
        let z123 : V123 := ⟨⟨⟨z, hz2⟩, fun h => hz1 (congrArg Subtype.val h)⟩,
          fun h => hzw (congrArg (fun a : V12 => a.1.1) h)⟩
        have hnot_zw : ¬ G12.Adj z123.1 w12 := fun hadj => by
          rcases honlyw z hadj.symm with h | h <;> [exact hz1 h; exact hz2 h]
        have hd2 : G123.degree z123 = G12.degree z123.1 :=
          degree_induce_ne_eq_of_not_adj G12 z123.2 hnot_zw
        have hnot_zv1 : ¬ G1.Adj z123.1.1 v1_1 := fun hadj => by
          rcases honly1 z hadj.symm with h | h <;> [exact hzu h; exact hzw h]
        have hd1 : G12.degree z123.1 = G1.degree z123.1.1 :=
          degree_induce_ne_eq_of_not_adj G1 z123.1.2 hnot_zv1
        have hnot_zv2 : ¬ G.Adj z v2 := fun hadj => by
          rcases honly2 z hadj.symm with h | h <;> [exact hzu h; exact hzw h]
        have hd0 : G1.degree z123.1.1 = G.degree z :=
          degree_induce_ne_eq_of_not_adj G hz2 hnot_zv2
        have hdeg_z123 :
            (((G.induce ({y : V | y ≠ v2} : Set V)).induce
              ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
              ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).degree z123 = 2 := by
          convert (hd2.trans (hd1.trans (hd0.trans hz)))
        refine hsign_rest z123 hzu hdeg_z123 fun y hy => ?_
        rw [← hagree z123 y]
        exact hall y.1.1.1 hy

end K3AndC4BichromAgreeExtensions

section PivotAgreeExtensions

private lemma twinC4_finish_sign_p21 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v1 v2 : V}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2)
    (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w)
    (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w)
    (σ : V → Fin 2)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hsign_rest : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      z.1.1 ≠ u → z.1.1 ≠ w →
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1))
    (c : Sym2 V → Fin 2)
    (hagree : ∀ x y : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}, c s(x.1.1, y.1.1) = c12 s(x, y))
    (hv1_ok : ¬ (∀ y : V, G.Adj v1 y → c s(v1, y) = σ v1))
    (hv2_ok : ¬ (∀ y : V, G.Adj v2 y → c s(v2, y) = σ v2)) :
    ∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v) := by
  classical
  intro z hz2
  by_cases hzv1 : z = v1
  · subst hzv1; exact hv1_ok
  · by_cases hzv2 : z = v2
    · subst hzv2; exact hv2_ok
    · have hzu : z ≠ u := fun h => by rw [h, hu4] at hz2; omega
      have hzw : z ≠ w := fun h => by rw [h, hw4] at hz2; omega
      have hnzv1 : ¬ G.Adj z v1 := fun hadj => (honly1 z hadj.symm).elim hzu hzw
      have hnzv2 : ¬ G.Adj z v2 := fun hadj => (honly2 z hadj.symm).elim hzu hzw
      let z12 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} :=
        ⟨⟨z, hzv2⟩, fun h => hzv1 (congrArg Subtype.val h)⟩
      let G1 := G.induce ({y : V | y ≠ v2} : Set V)
      let G12 := G1.induce ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)
      have hdeg12 : G12.degree z12 = 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hz2, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ => y.1.1) ?_ (fun _ _ _ _ h => Subtype.ext (Subtype.ext h)) ?_
        · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
        · intro x hx
          rw [mem_neighborFinset] at hx
          have hxv1 : x ≠ v1 := fun h => hnzv1 (h ▸ hx)
          have hxv2 : x ≠ v2 := fun h => hnzv2 (h ▸ hx)
          exact ⟨⟨⟨x, hxv2⟩, fun h => hxv1 (congrArg Subtype.val h)⟩, (mem_neighborFinset _ _ _).mpr hx, rfl⟩
      intro hall
      refine hsign_rest z12 hzu hzw hdeg12 fun y hy => ?_
      rw [← hagree z12 y]
      exact hall y.1.1 hy

private lemma not_reachable_isolated_edge_p21 {W : Type} {H : SimpleGraph W}
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha_only : ∀ y : W, H.Adj a y → y = b)
    (hb_only : ∀ y : W, H.Adj b y → y = a) :
    ¬ H.Reachable a c := by
  intro ⟨q⟩
  have hclosed : ∀ {x z : W}, H.Walk x z → (x = a ∨ x = b) → (z = a ∨ z = b) := by
    intro x z p
    induction p with
    | nil => exact fun h => h
    | @cons x y z hxy _ ih =>
      intro hx
      apply ih
      rcases hx with rfl | rfl
      · exact Or.inr (ha_only y hxy)
      · exact Or.inl (hb_only y hxy)
  rcases hclosed q (Or.inl rfl) with h | h
  · exact hac.symm h
  · exact hbc.symm h

/-- Twin-`C_4` bichromatic extension explicitly preserving `c12` on `V_{12}`. -/
theorem signNoMono_twinC4_bichrom_agree_extend {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v1 v2 : V}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (σ : V → Fin 2)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    (hbichrom_u : ∃ y1 y2 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y1 ∧
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y2 ∧
      c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y1) ≠
        c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y2))
    (hbichrom_w : ∃ y1 y2 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y1 ∧
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y2 ∧
      c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y1) ≠
        c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y2))
    (hsign_rest : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      z.1.1 ≠ u → z.1.1 ≠ w →
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      c s(v1, u) ≠ c s(v1, w) ∧ c s(v2, u) ≠ c s(v2, w) ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) := by
  classical
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ≠ v1_1}
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have huw1 : u1 ≠ w1 := fun h => huw (congrArg Subtype.val h)
  have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
  have hw1_v1 : w1 ≠ v1_1 := fun h => hwv1.ne (congrArg Subtype.val h)
  obtain ⟨_, _, _, _, _, ho1⟩ := exists_pair_of_degree_eq_two G hv1
  have honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w := fun z hz => by
    rcases (ho1 u).mp huv1.symm with rfl | rfl <;> rcases (ho1 w).mp hwv1.symm with rfl | rfl
    · exact False.elim (huw rfl)
    · exact (ho1 z).mp hz
    · exact ((ho1 z).mp hz).symm
    · exact False.elim (huw rfl)
  obtain ⟨_, _, _, _, _, ho2⟩ := exists_pair_of_degree_eq_two G hv2
  have honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w := fun z hz => by
    rcases (ho2 u).mp huv2.symm with rfl | rfl <;> rcases (ho2 w).mp hwv2.symm with rfl | rfl
    · exact False.elim (huw rfl)
    · exact (ho2 z).mp hz
    · exact ((ho2 z).mp hz).symm
    · exact False.elim (huw rfl)
  have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
  have hG1_vw : G1.Adj v1_1 w1 := hwv1.symm
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 ∨ z = w1 := fun z hz => by
    rcases honly1 z.1 hz with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hdeg_u12 : G12.degree u12 = 2 := degree_induce2_eq_two G h12 huv1 huv2 hu4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hu_le1 : ∀ a : Fin 2, (colorClassV G12 c12 a).degree u12 ≤ 1 := by
    intro a
    obtain ⟨y1, y2, hy1, hy2, hyne⟩ := hbichrom_u
    have hpos : 1 ≤ (colorClassV G12 c12 (opp2 a)).degree u12 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      rcases fin2_eq_or_eq (c12 s(u12, y1)) (opp2 a) with h1 | h1
      · exact Finset.card_pos.mpr ⟨y1, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy1, h1⟩)⟩
      · have h2 : c12 s(u12, y2) = opp2 a := by
          rcases fin2_eq_or_eq (c12 s(u12, y2)) (opp2 a) with ha | hb
          · exact ha
          · exact False.elim (hyne (h1.trans hb.symm))
        exact Finset.card_pos.mpr ⟨y2, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy2, h2⟩)⟩
    have hsum := colorClassV_degree_add G12 c12 u12 a
    omega
  have hw_le1 : ∀ a : Fin 2, (colorClassV G12 c12 a).degree w12 ≤ 1 := by
    intro a
    obtain ⟨y1, y2, hy1, hy2, hyne⟩ := hbichrom_w
    have hpos : 1 ≤ (colorClassV G12 c12 (opp2 a)).degree w12 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      rcases fin2_eq_or_eq (c12 s(w12, y1)) (opp2 a) with h1 | h1
      · exact Finset.card_pos.mpr ⟨y1, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy1, h1⟩)⟩
      · have h2 : c12 s(w12, y2) = opp2 a := by
          rcases fin2_eq_or_eq (c12 s(w12, y2)) (opp2 a) with ha | hb
          · exact ha
          · exact False.elim (hyne (h1.trans hb.symm))
        exact Finset.card_pos.mpr ⟨y2, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy2, h2⟩)⟩
    have hsum := colorClassV_degree_add G12 c12 w12 a
    omega
  let col1 : V1 → Fin 2 := fun z => if z = u1 then 0 else 1
  let col2 : V → Fin 2 := fun z => if z = u then 1 else 0
  let c1_ext := extendColoring v1_1 c12 col1
  let c := extendColoring v2 c1_ext col2
  have hc1 : IsLinearColoringV G1 c1_ext :=
    isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 0 1 (by decide)
      (hu_le1 0) (hw_le1 1)
  have hu_G1 : (colorClassV G1 c1_ext 1).degree u1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 1 hu1_v1
    change (colorClassV G1 c1_ext 1).degree u1 =
      (colorClassV G12 c12 1).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = 1 then 1 else 0) at heq
    have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = 1) := fun ⟨_, h⟩ => by simp [col1] at h
    rw [if_neg hcf, Nat.add_zero] at heq
    rw [heq]; exact hu_le1 1
  have hw_G1 : (colorClassV G1 c1_ext 0).degree w1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 0 hw1_v1
    change (colorClassV G1 c1_ext 0).degree w1 =
      (colorClassV G12 c12 0).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = 0 then 1 else 0) at heq
    have hcf : ¬ (G1.Adj v1_1 w1 ∧ col1 w1 = 0) := fun ⟨_, h⟩ => by simp [col1, huw1.symm] at h
    rw [if_neg hcf, Nat.add_zero] at heq
    rw [heq]; exact hw_le1 0
  have hc : IsLinearColoringV G c :=
    isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 1 0 (by decide)
      hu_G1 hw_G1
  have hagree : ∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y) := fun x y => by
    change extendColoring v2 c1_ext col2 s(x.1.1, y.1.1) = c12 s(x, y)
    rw [extendColoring_ne v2 x.1.1 y.1.1 c1_ext col2 x.1.2 y.1.2]
    exact extendColoring_ne v1_1 x.1 y.1 c12 col1 x.2 y.2
  have hv1u : c s(v1, u) = 0 := by
    change extendColoring v2 c1_ext col2 s(v1, u) = 0
    rw [extendColoring_ne v2 v1 u c1_ext col2 h12 huv2.ne]
    exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
  have hv1w : c s(v1, w) = 1 := by
    change extendColoring v2 c1_ext col2 s(v1, w) = 1
    rw [extendColoring_ne v2 v1 w c1_ext col2 h12 hwv2.ne]
    exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
  have hv2u : c s(v2, u) = 1 := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
  have hv2w : c s(v2, w) = 0 := (extendColoring_self_left v2 w c1_ext col2).trans (if_neg huw.symm)
  have hbi1 : c s(v1, u) ≠ c s(v1, w) := by rw [hv1u, hv1w]; decide
  have hbi2 : c s(v2, u) ≠ c s(v2, w) := by rw [hv2u, hv2w]; decide
  refine ⟨c, hc, hagree, hbi1, hbi2,
    twinC4_finish_sign_p21 hu4 hw4 huv1 hwv1 huv2 hwv2 h12 honly1 honly2 σ c12 hsign_rest c hagree ?_ ?_⟩
  · intro hall; exact hbi1 ((hall u huv1.symm).trans (hall w hwv1.symm).symm)
  · intro hall; exact hbi2 ((hall u huv2.symm).trans (hall w hwv2.symm).symm)

/-- Strengthened Twin-`C_4` `NotBothMono` extension explicitly preserving `c12` on `V_{12}` AND
always making `v1` bichromatic. -/
theorem signNoMono_twinC4_notBothMono_bichrom_v1 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v1 v2 : V}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (σ : V → Fin 2) (hσ_eq : σ v1 = σ v2)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    (hsign_u : ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
        ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y →
      c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y) = opp2 (σ v1)))
    (hsign_w : ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
        ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y →
      c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y) = opp2 (σ v1)))
    (hnbm : ¬ ((∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y →
        c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y) = σ v1) ∧
      (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y →
        c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y) = σ v1)))
    (hsign_rest : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      z.1.1 ≠ u → z.1.1 ≠ w →
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      c s(v1, u) ≠ c s(v1, w) ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) := by
  classical
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ≠ v1_1}
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have huw1 : u1 ≠ w1 := fun h => huw (congrArg Subtype.val h)
  have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
  have hw1_v1 : w1 ≠ v1_1 := fun h => hwv1.ne (congrArg Subtype.val h)
  obtain ⟨_, _, _, _, _, ho1⟩ := exists_pair_of_degree_eq_two G hv1
  have honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w := fun z hz => by
    rcases (ho1 u).mp huv1.symm with rfl | rfl <;> rcases (ho1 w).mp hwv1.symm with rfl | rfl
    · exact False.elim (huw rfl)
    · exact (ho1 z).mp hz
    · exact ((ho1 z).mp hz).symm
    · exact False.elim (huw rfl)
  obtain ⟨_, _, _, _, _, ho2⟩ := exists_pair_of_degree_eq_two G hv2
  have honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w := fun z hz => by
    rcases (ho2 u).mp huv2.symm with rfl | rfl <;> rcases (ho2 w).mp hwv2.symm with rfl | rfl
    · exact False.elim (huw rfl)
    · exact (ho2 z).mp hz
    · exact ((ho2 z).mp hz).symm
    · exact False.elim (huw rfl)
  have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
  have hG1_vw : G1.Adj v1_1 w1 := hwv1.symm
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 ∨ z = w1 := fun z hz => by
    rcases honly1 z.1 hz with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  let a := σ v1
  let b := opp2 a
  have hba : b ≠ a := opp2_ne a
  have hab : a ≠ b := hba.symm
  have hdeg_u12 : G12.degree u12 = 2 := degree_induce2_eq_two G h12 huv1 huv2 hu4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hu_pos_a : 1 ≤ (colorClassV G12 c12 a).degree u12 := by
    push Not at hsign_u
    obtain ⟨y, hy_adj, hy_ne⟩ := hsign_u
    have hy_a : c12 s(u12, y) = a := by
      have : c12 s(u12, y) ≠ opp2 a := hy_ne
      rwa [fin2_ne_iff_eq_opp2, opp2_opp2] at this
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy_adj, hy_a⟩)⟩
  have hw_pos_a : 1 ≤ (colorClassV G12 c12 a).degree w12 := by
    push Not at hsign_w
    obtain ⟨y, hy_adj, hy_ne⟩ := hsign_w
    have hy_a : c12 s(w12, y) = a := by
      have : c12 s(w12, y) ≠ opp2 a := hy_ne
      rwa [fin2_ne_iff_eq_opp2, opp2_opp2] at this
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy_adj, hy_a⟩)⟩
  have hu_b_le1 : (colorClassV G12 c12 b).degree u12 ≤ 1 := by
    have hsum := colorClassV_degree_add G12 c12 u12 a
    change (colorClassV G12 c12 a).degree u12 + (colorClassV G12 c12 b).degree u12 = G12.degree u12 at hsum
    omega
  have hw_b_le1 : (colorClassV G12 c12 b).degree w12 ≤ 1 := by
    have hsum := colorClassV_degree_add G12 c12 w12 a
    change (colorClassV G12 c12 a).degree w12 + (colorClassV G12 c12 b).degree w12 = G12.degree w12 at hsum
    omega
  have build_agree : ∀ (col1 : V1 → Fin 2) (col2 : V → Fin 2) (x y : V12),
      extendColoring v2 (extendColoring v1_1 c12 col1) col2 s(x.1.1, y.1.1) = c12 s(x, y) := fun col1 col2 x y => by
    rw [extendColoring_ne v2 x.1.1 y.1.1 _ col2 x.1.2 y.1.2]
    exact extendColoring_ne v1_1 x.1 y.1 c12 col1 x.2 y.2
  by_cases hu_m : ∀ y, G12.Adj u12 y → c12 s(u12, y) = a
  · have hw_nm : ¬ (∀ y, G12.Adj w12 y → c12 s(w12, y) = a) := fun hw => hnbm ⟨hu_m, hw⟩
    push Not at hw_nm
    obtain ⟨yw, hyw_adj, hyw_ne⟩ := hw_nm
    have hyw_b : c12 s(w12, yw) = b := (fin2_ne_iff_eq_opp2).mp hyw_ne
    have hw_pos_b : 1 ≤ (colorClassV G12 c12 b).degree w12 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨yw, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyw_adj, hyw_b⟩)⟩
    have hw_a_eq1 : (colorClassV G12 c12 a).degree w12 = 1 := by
      have hsum := colorClassV_degree_add G12 c12 w12 a
      change (colorClassV G12 c12 a).degree w12 + (colorClassV G12 c12 b).degree w12 = G12.degree w12 at hsum
      omega
    have hu_b_zero : (colorClassV G12 c12 b).degree u12 = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_neighborFinset, colorClassV_adj] at hy
      exact hba (hy.2.symm.trans (hu_m y hy.1))
    let col1 : V1 → Fin 2 := fun z => if z = u1 then b else a
    let col2 : V → Fin 2 := fun _ => b
    let c1_ext := extendColoring v1_1 c12 col1
    let c := extendColoring v2 c1_ext col2
    have hc1 : IsLinearColoringV G1 c1_ext :=
      isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 b a hba
        hu_b_le1 (by change (colorClassV G12 c12 a).degree w12 ≤ 1; omega)
    have hu_G1 : (colorClassV G1 c1_ext b).degree u1 ≤ 1 := by
      have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hu1_v1
      change (colorClassV G1 c1_ext b).degree u1 =
        (colorClassV G12 c12 b).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = b then 1 else 0) at heq
      rw [if_pos ⟨hG1_vu, if_pos rfl⟩, hu_b_zero] at heq; omega
    have hw_G1 : (colorClassV G1 c1_ext b).degree w1 ≤ 1 := by
      have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hw1_v1
      change (colorClassV G1 c1_ext b).degree w1 =
        (colorClassV G12 c12 b).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = b then 1 else 0) at heq
      have hcf : ¬ (G1.Adj v1_1 w1 ∧ col1 w1 = b) := fun ⟨_, h⟩ => by simp [col1, huw1.symm, hab] at h
      rw [if_neg hcf, Nat.add_zero] at heq
      rw [heq]; exact hw_b_le1
    have hnr : ¬ (colorClassV G1 c1_ext b).Reachable u1 w1 := by
      refine not_reachable_isolated_edge_p21 hu1_v1 huw1 hw1_v1.symm ?_ ?_
      · intro y hy
        rw [colorClassV_adj] at hy
        by_contra hyv1
        have hy12 : G12.Adj u12 ⟨y, hyv1⟩ := hy.1
        have hcol : c12 s(u12, ⟨y, hyv1⟩) = b := by
          rw [← extendColoring_ne v1_1 u1 y c12 col1 hu1_v1 hyv1]
          exact hy.2
        exact hba (hcol.symm.trans (hu_m ⟨y, hyv1⟩ hy12))
      · intro y hy
        rw [colorClassV_adj] at hy
        rcases hG1_only1 y hy.1 with rfl | rfl
        · rfl
        · exfalso
          have heq : c1_ext s(v1_1, w1) = a :=
            (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
          exact hab (heq.symm.trans hy.2)
    have hc : IsLinearColoringV G c :=
      isLinearColoringV_extend_deg2_same G huw huv2.symm hwv2.symm honly2 c1_ext hc1 b
        hu_G1 hw_G1 hnr
    have hv1u : c s(v1, u) = b := by
      dsimp only [c, c1_ext]
      rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
      exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
    have hv1w : c s(v1, w) = a := by
      dsimp only [c, c1_ext]
      rw [extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
      exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
    have hbi1 : c s(v1, u) ≠ c s(v1, w) := by rw [hv1u, hv1w]; exact hba
    refine ⟨c, hc, build_agree col1 col2, hbi1,
      twinC4_finish_sign_p21 hu4 hw4 huv1 hwv1 huv2 hwv2 h12 honly1 honly2 σ c12 hsign_rest c
        (build_agree col1 col2) ?_ ?_⟩
    · intro hall; exact hbi1 ((hall u huv1.symm).trans (hall w hwv1.symm).symm)
    · intro hall
      have h2u : c s(v2, u) = b := extendColoring_self_left v2 u c1_ext col2
      rw [← hσ_eq] at hall
      exact hba (h2u.symm.trans (hall u huv2.symm))
  · by_cases hw_m : ∀ y, G12.Adj w12 y → c12 s(w12, y) = a
    · push Not at hu_m
      obtain ⟨yu, hyu_adj, hyu_ne⟩ := hu_m
      have hyu_b : c12 s(u12, yu) = b := (fin2_ne_iff_eq_opp2).mp hyu_ne
      have hu_pos_b : 1 ≤ (colorClassV G12 c12 b).degree u12 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨yu, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyu_adj, hyu_b⟩)⟩
      have hu_a_eq1 : (colorClassV G12 c12 a).degree u12 = 1 := by
        have hsum := colorClassV_degree_add G12 c12 u12 a
        change (colorClassV G12 c12 a).degree u12 + (colorClassV G12 c12 b).degree u12 = G12.degree u12 at hsum
        omega
      have hw_b_zero : (colorClassV G12 c12 b).degree w12 = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_neighborFinset, colorClassV_adj] at hy
        exact hba (hy.2.symm.trans (hw_m y hy.1))
      let col1 : V1 → Fin 2 := fun z => if z = u1 then a else b
      let col2 : V → Fin 2 := fun _ => b
      let c1_ext := extendColoring v1_1 c12 col1
      let c := extendColoring v2 c1_ext col2
      have hc1 : IsLinearColoringV G1 c1_ext :=
        isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 a b hab
          (by change (colorClassV G12 c12 a).degree u12 ≤ 1; omega) hw_b_le1
      have hu_G1 : (colorClassV G1 c1_ext b).degree u1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hu1_v1
        change (colorClassV G1 c1_ext b).degree u1 =
          (colorClassV G12 c12 b).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = b then 1 else 0) at heq
        have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = b) := fun ⟨_, h⟩ => by simp [col1, hab] at h
        rw [if_neg hcf, Nat.add_zero] at heq
        rw [heq]; exact hu_b_le1
      have hw_G1 : (colorClassV G1 c1_ext b).degree w1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hw1_v1
        change (colorClassV G1 c1_ext b).degree w1 =
          (colorClassV G12 c12 b).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = b then 1 else 0) at heq
        rw [if_pos ⟨hG1_vw, if_neg huw1.symm⟩, hw_b_zero] at heq; omega
      have hnr : ¬ (colorClassV G1 c1_ext b).Reachable u1 w1 := fun h => by
        refine not_reachable_isolated_edge_p21 hw1_v1 huw1.symm hu1_v1.symm ?_ ?_ h.symm
        · intro y hy
          rw [colorClassV_adj] at hy
          by_contra hyv1
          have hy12 : G12.Adj w12 ⟨y, hyv1⟩ := hy.1
          have hcol : c12 s(w12, ⟨y, hyv1⟩) = b := by
            rw [← extendColoring_ne v1_1 w1 y c12 col1 hw1_v1 hyv1]
            exact hy.2
          exact hba (hcol.symm.trans (hw_m ⟨y, hyv1⟩ hy12))
        · intro y hy
          rw [colorClassV_adj] at hy
          rcases hG1_only1 y hy.1 with rfl | rfl
          · exfalso
            have heq : c1_ext s(v1_1, u1) = a :=
              (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
            exact hab (heq.symm.trans hy.2)
          · rfl
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_same G huw huv2.symm hwv2.symm honly2 c1_ext hc1 b
          hu_G1 hw_G1 hnr
      have hv1u : c s(v1, u) = a := by
        dsimp only [c, c1_ext]
        rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
        exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
      have hv1w : c s(v1, w) = b := by
        dsimp only [c, c1_ext]
        rw [extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
        exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
      have hbi1 : c s(v1, u) ≠ c s(v1, w) := by rw [hv1u, hv1w]; exact hab
      refine ⟨c, hc, build_agree col1 col2, hbi1,
        twinC4_finish_sign_p21 hu4 hw4 huv1 hwv1 huv2 hwv2 h12 honly1 honly2 σ c12 hsign_rest c
          (build_agree col1 col2) ?_ ?_⟩
      · intro hall; exact hbi1 ((hall u huv1.symm).trans (hall w hwv1.symm).symm)
      · intro hall
        have h2w : c s(v2, w) = b := extendColoring_self_left v2 w c1_ext col2
        rw [← hσ_eq] at hall
        exact hba (h2w.symm.trans (hall w hwv2.symm))
    · push Not at hu_m hw_m
      obtain ⟨yu, hyu_adj, hyu_ne⟩ := hu_m
      obtain ⟨yw, hyw_adj, hyw_ne⟩ := hw_m
      have hyu_b : c12 s(u12, yu) = b := (fin2_ne_iff_eq_opp2).mp hyu_ne
      have hyw_b : c12 s(w12, yw) = b := (fin2_ne_iff_eq_opp2).mp hyw_ne
      have hu_pos_b : 1 ≤ (colorClassV G12 c12 b).degree u12 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨yu, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyu_adj, hyu_b⟩)⟩
      have hw_pos_b : 1 ≤ (colorClassV G12 c12 b).degree w12 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨yw, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyw_adj, hyw_b⟩)⟩
      have hu_a_le1 : (colorClassV G12 c12 a).degree u12 ≤ 1 := by
        have hsum := colorClassV_degree_add G12 c12 u12 a
        change (colorClassV G12 c12 a).degree u12 + (colorClassV G12 c12 b).degree u12 = G12.degree u12 at hsum
        omega
      have hw_a_le1 : (colorClassV G12 c12 a).degree w12 ≤ 1 := by
        have hsum := colorClassV_degree_add G12 c12 w12 a
        change (colorClassV G12 c12 a).degree w12 + (colorClassV G12 c12 b).degree w12 = G12.degree w12 at hsum
        omega
      let col1 : V1 → Fin 2 := fun z => if z = u1 then b else a
      let col2 : V → Fin 2 := fun z => if z = u then a else b
      let c1_ext := extendColoring v1_1 c12 col1
      let c := extendColoring v2 c1_ext col2
      have hc1 : IsLinearColoringV G1 c1_ext :=
        isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 b a hba
          hu_b_le1 hw_a_le1
      have hu_G1 : (colorClassV G1 c1_ext a).degree u1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hu1_v1
        change (colorClassV G1 c1_ext a).degree u1 =
          (colorClassV G12 c12 a).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = a then 1 else 0) at heq
        have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = a) := fun ⟨_, h⟩ => by simp [col1, hba] at h
        rw [if_neg hcf, Nat.add_zero] at heq; exact heq ▸ hu_a_le1
      have hw_G1 : (colorClassV G1 c1_ext b).degree w1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hw1_v1
        change (colorClassV G1 c1_ext b).degree w1 =
          (colorClassV G12 c12 b).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = b then 1 else 0) at heq
        have hcf : ¬ (G1.Adj v1_1 w1 ∧ col1 w1 = b) := fun ⟨_, h⟩ => by simp [col1, huw1.symm, hab] at h
        rw [if_neg hcf, Nat.add_zero] at heq; exact heq ▸ hw_b_le1
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 a b hab
          hu_G1 hw_G1
      have hv1u : c s(v1, u) = b := by
        dsimp only [c, c1_ext]
        rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
        exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
      have hv1w : c s(v1, w) = a := by
        dsimp only [c, c1_ext]
        rw [extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
        exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
      have hbi1 : c s(v1, u) ≠ c s(v1, w) := by rw [hv1u, hv1w]; exact hba
      refine ⟨c, hc, build_agree col1 col2, hbi1,
        twinC4_finish_sign_p21 hu4 hw4 huv1 hwv1 huv2 hwv2 h12 honly1 honly2 σ c12 hsign_rest c
          (build_agree col1 col2) ?_ ?_⟩
      · intro hall; exact hbi1 ((hall u huv1.symm).trans (hall w hwv1.symm).symm)
      · intro hall
        have h2w : c s(v2, w) = b := (extendColoring_self_left v2 w c1_ext col2).trans (if_neg huw.symm)
        rw [← hσ_eq] at hall
        exact hba (h2w.symm.trans (hall w hwv2.symm))

/-- Non-Twin bichromatic extension explicitly preserving `cstar` on `V_{12}`. -/
theorem signNoMono_nontwin_bichrom_agree_extend {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v1 v2 w1 w2 : V}
    (hu4 : G.degree u = 4)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (h12 : v1 ≠ v2)
    (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w1)
    (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w2)
    (hw1u : w1 ≠ u) (hv1w1 : G.Adj v1 w1)
    (hw2u : w2 ≠ u) (hv2w2 : G.Adj v2 w2)
    (hw12 : w1 ≠ w2) (hw1v2 : w1 ≠ v2) (hw2v1 : w2 ≠ v1)
    (σ : V → Fin 2)
    (cstar : Sym2 (Option {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}) → Fin 2)
    (hcstar : IsLinearColoringV
      (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩) cstar)
    (hbichrom_u : ∃ y1 y2 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y1 ∧
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y2 ∧
      cstar s(some ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, some y1) ≠
        cstar s(some ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, some y2))
    (hbichrom_vstar :
      cstar s(none, some ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩) ≠
        cstar s(none, some ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩))
    (hsign : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}, z.1.1 ≠ u →
      (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).degree (some z) = 2 →
      ¬ (∀ y, (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).Adj (some z) y →
        cstar s(some z, y) = σ z.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
        c s(x.1.1, y.1.1) = cstar s(some x, some y)) ∧
      c s(v1, u) ≠ c s(v1, w1) ∧ c s(v2, u) ≠ c s(v2, w2) ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) := by
  classical
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ≠ v1_1}
  let u12 : V12 := ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w1_12 : V12 := ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
  let w2_12 : V12 := ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩
  let c12 : Sym2 V12 → Fin 2 := fun e => cstar (Sym2.map some e)
  let c1 := cstar s(none, some w1_12)
  let c2 := cstar s(none, some w2_12)
  obtain ⟨c, hc, hagree, hcw1, hcw2, hmono1, hmono2⟩ :=
    evenDeg24_nontwin_pivot_extend_V hu4 huv1 huv2 h12 honly1 honly2 hw1u hv1w1 hw2u hv2w2
      hw12 hw1v2 hw2v1 cstar hcstar
  have hdeg_u12 : G12.degree u12 = 2 := degree_induce2_eq_two G h12 huv1 huv2 hu4
  obtain ⟨y1, y2, hy1, hy2, hyne⟩ := hbichrom_u
  have hu_pos : ∀ a : Fin 2, 1 ≤ (colorClassV G12 c12 a).degree u12 := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hex : ∃ y, G12.Adj u12 y ∧ c12 s(u12, y) = a := by
      rcases fin2_eq_or_eq (cstar s(some u12, some y1)) a with h1 | h1
      · exact ⟨y1, hy1, h1⟩
      · have h2 : c12 s(u12, y2) = a := by
          rcases fin2_eq_or_eq (cstar s(some u12, some y2)) a with ha | hb
          · exact ha
          · exact False.elim (hyne (h1.trans hb.symm))
        exact ⟨y2, hy2, h2⟩
    obtain ⟨y, hy_adj, hy_col⟩ := hex
    exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy_adj, hy_col⟩)⟩
  have hbi1 : c s(v1, u) ≠ c s(v1, w1) := by
    intro heq
    have hc_u : c s(u, v1) = c s(v1, w1) := by rw [Sym2.eq_swap]; exact heq
    rcases hmono1 (c s(v1, w1)) ⟨hc_u, rfl⟩ with ⟨he, _⟩ | ⟨_, _, h2⟩
    · exact hbichrom_vstar he
    · change (colorClassV G12 c12 (opp2 c1)).degree u12 = 2 at h2
      have hsum := colorClassV_degree_add G12 c12 u12 c1
      have hpos := hu_pos c1
      rw [hdeg_u12] at hsum
      omega
  have hbi2 : c s(v2, u) ≠ c s(v2, w2) := by
    intro heq
    have hc_u : c s(u, v2) = c s(v2, w2) := by rw [Sym2.eq_swap]; exact heq
    rcases hmono2 (c s(v2, w2)) ⟨hc_u, rfl⟩ with ⟨he, _⟩ | ⟨_, _, h2⟩
    · exact hbichrom_vstar he
    · change (colorClassV G12 c12 (opp2 c2)).degree u12 = 2 at h2
      have hsum := colorClassV_degree_add G12 c12 u12 c2
      have hpos := hu_pos c2
      rw [hdeg_u12] at hsum
      omega
  refine ⟨c, hc, hagree, hbi1, hbi2, fun z hz2 => ?_⟩
  by_cases hzv1 : z = v1
  · subst hzv1
    intro hall
    exact hbi1 ((hall u huv1.symm).trans (hall w1 hv1w1).symm)
  · by_cases hzv2 : z = v2
    · subst hzv2
      intro hall
      exact hbi2 ((hall u huv2.symm).trans (hall w2 hv2w2).symm)
    · have hzu : z ≠ u := fun h => by rw [h, hu4] at hz2; omega
      let z12 : V12 := ⟨⟨z, hzv2⟩, fun h => hzv1 (congrArg Subtype.val h)⟩
      have hdeg_star : (starGraph G12 w1_12 w2_12).degree (some z12) = 2 :=
        (starGraph_degree_some_eq_p19 G honly1 honly2 h12 hw1u hv1w1 hw2u hv2w2
          hw12 hw1v2 hw2v1 hzv1 hzv2 hzu).trans hz2
      intro hall
      refine hsign z12 hzu hdeg_star fun y hy => ?_
      cases y with
      | none =>
        rcases (starGraph_some_none G12 w1_12 w2_12 z12).mp hy with h | h
        · have hzw1 : z = w1 := congrArg (fun a => a.1.1) h
          have hsub : s(some z12, none) = s(none, some w1_12) := by rw [h, Sym2.eq_swap]
          have hcs : cstar s(some z12, none) = c1 := congrArg cstar hsub
          rw [hcs]
          change c s(v1, w1) = c1 at hcw1
          rw [← hcw1, Sym2.eq_swap, ← hzw1]
          exact hall v1 (hzw1 ▸ hv1w1.symm)
        · have hzw2 : z = w2 := congrArg (fun a => a.1.1) h
          have hsub : s(some z12, none) = s(none, some w2_12) := by rw [h, Sym2.eq_swap]
          have hcs : cstar s(some z12, none) = c2 := congrArg cstar hsub
          rw [hcs]
          change c s(v2, w2) = c2 at hcw2
          rw [← hcw2, Sym2.eq_swap, ← hzw2]
          exact hall v2 (hzw2 ▸ hv2w2.symm)
      | some y12 =>
        have ha : c s(z, y12.1.1) = cstar s(some z12, some y12) := hagree z12 y12
        rw [← ha]
        exact hall y12.1.1 hy

end PivotAgreeExtensions

end Arxiv200706066Even24SignBi2ExtCore
