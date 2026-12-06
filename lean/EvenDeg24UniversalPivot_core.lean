import EvenDeg24Base_core

/-!
Phase 19 Milestone 19.1b -- Universal Pivot `SignNoMono` Closure & Reduction
(`EvenDeg24UniversalPivot_core`):

1. `signNoMono_k3_pendant_extend`: unconditional `K_3` pendant `SignNoMono` extension from `G \ {v1, v2}`.
2. `signNoMono_c4_pendant_extend`: unconditional `C_4` pendant (`deg(w) = 2`) `SignNoMono` extension
   from `G \ {v1, v2, w}`.
3. `signNoMono_nontwin_same_mono_extend`: `Gap S1` same-mono diagonal closure (`H*` -> `G`).
4. `GapS1DiagProp` & `GapS2NotBothMonoProp`: the two isolated leaf obligations.
5. `evenDeg24_signNoMono_of_two_gaps` & `main_of_evenDeg24_two_sign_gaps_core`:
   unconditional Master Reduction of `OMA.S_arxiv_2007_06066.main` to those two leaf obligations.
-/

namespace Arxiv200706066Even24UnivCore

open SimpleGraph Finset OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElimCore Arxiv200706066Sparse23Core Arxiv200706066Even24MinCECore
  Arxiv200706066Even24PivotCore Arxiv200706066Even24SignExtCore Arxiv200706066Even24BaseCore

section K3AndC4PendantClosure

/-- Unconditional `K_3` pendant `SignNoMono` extension from `G \ {v1, v2}` to `G`. -/
theorem signNoMono_k3_pendant_extend {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v1 v2 : V}
    (hu4 : G.degree u = 4) (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (hv12 : G.Adj v1 v2)
    (σ : V → Fin 2)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) c12)
    (hsign12 : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩},
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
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
  have build_agree : ∀ (col1 : V1 → Fin 2) (col2 : V → Fin 2) (x y : V12),
      extendColoring v2 (extendColoring v1_1 c12 col1) col2 s(x.1.1, y.1.1) = c12 s(x, y) := fun col1 col2 x y => by
    rw [extendColoring_ne v2 x.1.1 y.1.1 _ col2 x.1.2 y.1.2]
    exact extendColoring_ne v1_1 x.1 y.1 c12 col1 x.2 y.2
  have finish_off : ∀ (c : Sym2 V → Fin 2), IsLinearColoringV G c →
      (∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y)) →
      (¬ (∀ y, G.Adj v1 y → c s(v1, y) = σ v1)) →
      (¬ (∀ y, G.Adj v2 y → c s(v2, y) = σ v2)) →
      ∃ c' : Sym2 V → Fin 2, IsLinearColoringV G c' ∧
        (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c' s(v, y) = σ v)) := by
    intro c hc hagree hs1 hs2
    refine ⟨c, hc, fun z hz hall => ?_⟩
    by_cases hz2 : z = v2
    · rw [hz2] at hall; exact hs2 hall
    · by_cases hz1 : z = v1
      · rw [hz1] at hall; exact hs1 hall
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
        refine hsign12 z12 hdeg_z12 fun y hy => ?_
        rw [← hagree z12 y]
        exact hall y.1.1 hy
  have hu_split : (∃ b : Fin 2, (colorClassV G12 c12 b).degree u12 = 0) ∨
      ((colorClassV G12 c12 0).degree u12 = 1 ∧ (colorClassV G12 c12 1).degree u12 = 1) := by
    have hs := sum_colorClass_degrees G12 c12 u12
    by_cases h0 : (colorClassV G12 c12 0).degree u12 = 0
    · exact Or.inl ⟨0, h0⟩
    · by_cases h1 : (colorClassV G12 c12 1).degree u12 = 0
      · exact Or.inl ⟨1, h1⟩
      · exact Or.inr ⟨by omega, by omega⟩
  rcases hu_split with ⟨b, hb0⟩ | ⟨hu_deg0, hu_deg1⟩
  · let a := opp2 b
    let col1 : V1 → Fin 2 := fun _ => b
    let col2 : V → Fin 2 := fun z => if z = u then b else a
    let c1_ext := extendColoring v1_1 c12 col1
    let c := extendColoring v2 c1_ext col2
    have hc1 : IsLinearColoringV G1 c1_ext :=
      isLinearColoringV_extend_deg1 G1 hG1_vu hG1_only1 c12 hc12 b (hb0.le.trans (Nat.zero_le 1))
    have hu_b : (colorClassV G1 c1_ext b).degree u1 ≤ 1 := by
      have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hu1_v1
      change (colorClassV G1 c1_ext b).degree u1 =
        (colorClassV G12 c12 b).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = b then 1 else 0) at heq
      rw [if_pos ⟨hG1_vu, rfl⟩, hb0] at heq; omega
    have hv1_a : (colorClassV G1 c1_ext a).degree v1_1 ≤ 1 := by
      have hpos_b : 1 ≤ (colorClassV G1 c1_ext b).degree v1_1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u1, (mem_neighborFinset _ v1_1 u1).mpr
          ((colorClassV_adj _ _ _ _ _).mpr ⟨hG1_vu, extendColoring_self_left v1_1 u1 c12 col1⟩)⟩
      have hs := colorClassV_degree_add G1 c1_ext v1_1 b
      change (colorClassV G1 c1_ext b).degree v1_1 + (colorClassV G1 c1_ext a).degree v1_1 = G1.degree v1_1 at hs
      omega
    have hc : IsLinearColoringV G c :=
      isLinearColoringV_extend_deg2_diff G huv1.ne huv2.symm hv12.symm honly2 c1_ext hc1 b a (opp2_ne b).symm hu_b hv1_a
    refine finish_off c hc (build_agree col1 col2) ?_ ?_
    · intro hall
      have h1 : c s(v1, u) = b := by
        dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
        exact extendColoring_self_left v1_1 u1 c12 col1
      have h2 : c s(v1, v2) = a := by
        dsimp only [c]; rw [Sym2.eq_swap]; exact (extendColoring_self_left v2 v1 c1_ext col2).trans (if_neg huv1.ne.symm)
      have e1 := hall u huv1.symm; have e2 := hall v2 hv12
      rw [h1] at e1; rw [h2] at e2
      exact (opp2_ne b).symm (e1.trans e2.symm)
    · intro hall
      have h1 : c s(v2, u) = b := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
      have h2 : c s(v2, v1) = a := (extendColoring_self_left v2 v1 c1_ext col2).trans (if_neg huv1.ne.symm)
      have e1 := hall u huv2.symm; have e2 := hall v1 hv12.symm
      rw [h1] at e1; rw [h2] at e2
      exact (opp2_ne b).symm (e1.trans e2.symm)
  · let col_u1 := opp2 (σ v1)
    let c_u2 := σ v1
    let c_12 := opp2 (σ v2)
    let col1 : V1 → Fin 2 := fun _ => col_u1
    let c1_ext := extendColoring v1_1 c12 col1
    have hcol1_le : (colorClassV G12 c12 col_u1).degree u12 ≤ 1 := by
      by_cases h0 : col_u1 = 0
      · rw [h0]; exact hu_deg0.le
      · rw [show col_u1 = 1 from fin2_ne_iff_eq_opp2.mp h0]; exact hu_deg1.le
    have hc1 : IsLinearColoringV G1 c1_ext :=
      isLinearColoringV_extend_deg1 G1 hG1_vu hG1_only1 c12 hc12 col_u1 hcol1_le
    have hu_c2 : (colorClassV G1 c1_ext c_u2).degree u1 ≤ 1 := by
      have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 c_u2 hu1_v1
      change (colorClassV G1 c1_ext c_u2).degree u1 =
        (colorClassV G12 c12 c_u2).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = c_u2 then 1 else 0) at heq
      have hne_c : col_u1 ≠ c_u2 := opp2_ne (σ v1)
      rw [if_neg (fun h => hne_c h.2)] at heq
      have hcu2_le : (colorClassV G12 c12 c_u2).degree u12 ≤ 1 := by
        by_cases h0 : c_u2 = 0
        · rw [h0]; exact hu_deg0.le
        · rw [show c_u2 = 1 from fin2_ne_iff_eq_opp2.mp h0]; exact hu_deg1.le
      omega
    have hv1_col1 : (colorClassV G1 c1_ext col_u1).degree v1_1 = 1 := by
      have hpos : 1 ≤ (colorClassV G1 c1_ext col_u1).degree v1_1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u1, (mem_neighborFinset _ v1_1 u1).mpr
          ((colorClassV_adj _ _ _ _ _).mpr ⟨hG1_vu, extendColoring_self_left v1_1 u1 c12 col1⟩)⟩
      have hle := degree_le_of_le (colorClassV_le G1 c1_ext col_u1) v1_1
      omega
    have hv1_other : (colorClassV G1 c1_ext c_u2).degree v1_1 = 0 := by
      have hs := colorClassV_degree_add G1 c1_ext v1_1 c_u2
      change (colorClassV G1 c1_ext c_u2).degree v1_1 + (colorClassV G1 c1_ext col_u1).degree v1_1 = G1.degree v1_1 at hs
      omega
    by_cases hσ_eq : σ v1 = σ v2
    · let col2 : V → Fin 2 := fun z => if z = u then c_u2 else c_12
      let c := extendColoring v2 c1_ext col2
      have hdiff : c_u2 ≠ c_12 := by
        dsimp [c_u2, c_12]
        rw [← hσ_eq]
        exact (opp2_ne (σ v1)).symm
      have h12_eq : c_12 = col_u1 := by simp [c_12, col_u1, hσ_eq]
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_diff G huv1.ne huv2.symm hv12.symm honly2 c1_ext hc1 c_u2 c_12 hdiff
          hu_c2 (by rw [h12_eq]; exact hv1_col1.le)
      refine finish_off c hc (build_agree col1 col2) ?_ ?_
      · intro hall
        have h1 := hall u huv1.symm
        have heq1 : c s(v1, u) = col_u1 := by
          dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
          exact extendColoring_self_left v1_1 u1 c12 col1
        rw [heq1] at h1
        exact opp2_ne (σ v1) h1
      · intro hall
        have h1 : c s(v2, u) = c_u2 := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
        have h2 : c s(v2, v1) = c_12 := (extendColoring_self_left v2 v1 c1_ext col2).trans (if_neg huv1.ne.symm)
        have e1 := hall u huv2.symm; have e2 := hall v1 hv12.symm
        rw [h1] at e1; rw [h2] at e2
        exact hdiff (e1.trans e2.symm)
    · have hc12_eq : c_12 = c_u2 := (fin2_ne_iff_eq_opp2.mp hσ_eq).symm
      let col2 : V → Fin 2 := fun _ => c_u2
      let c := extendColoring v2 c1_ext col2
      have hnr : ¬ (colorClassV G1 c1_ext c_u2).Reachable u1 v1_1 :=
        fun h => not_reachable_of_degree_zero hv1_other hu1_v1.symm h.symm
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_same G huv1.ne huv2.symm hv12.symm honly2 c1_ext hc1 c_u2
          hu_c2 (hv1_other.le.trans (Nat.zero_le 1)) hnr
      refine finish_off c hc (build_agree col1 col2) ?_ ?_
      · intro hall
        have h1 : c s(v1, u) = col_u1 := by
          dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
          exact extendColoring_self_left v1_1 u1 c12 col1
        have h2 : c s(v1, v2) = c_u2 := by
          dsimp only [c]; rw [Sym2.eq_swap]; exact extendColoring_self_left v2 v1 c1_ext col2
        have e1 := hall u huv1.symm; have e2 := hall v2 hv12
        rw [h1] at e1; rw [h2] at e2
        exact opp2_ne (σ v1) (e1.trans e2.symm)
      · intro hall
        have h1 : c s(v2, u) = c_u2 := extendColoring_self_left v2 u c1_ext col2
        have e1 := hall u huv2.symm
        rw [h1] at e1
        exact hσ_eq e1

/-- Unconditional `C_4` pendant (`G.degree w = 2`) `SignNoMono` extension from `G \ {v1, v2, w}` to `G`. -/
theorem signNoMono_c4_pendant_extend {V : Type} [Fintype V] [DecidableEq V]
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
    (hsign123 : ∀ z : {z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
      z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩},
      (((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).degree z = 2 →
      let σ123 := fun x : {z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
        z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} =>
        if x.1.1.1 = u then σ w else σ x.1.1.1
      ¬ (∀ y, (((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).Adj z y →
        c123 s(z, y) = σ123 z)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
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
  have build_agree : ∀ (col1 : V1 → Fin 2) (col2 : V → Fin 2) (x y : V123),
      extendColoring v2 (extendColoring v1_1 c12 col1) col2 s(x.1.1.1, y.1.1.1) = c123 s(x, y) := fun col1 col2 x y => by
    rw [extendColoring_ne v2 x.1.1.1 y.1.1.1 _ col2 x.1.1.2 y.1.1.2]
    rw [extendColoring_ne v1_1 x.1.1 y.1.1 _ col1 x.1.2 y.1.2]
    exact extendColoring_ne w12 x.1 y.1 c123 (fun _ => 0) x.2 y.2
  have finish_off : ∀ (c : Sym2 V → Fin 2), IsLinearColoringV G c →
      (∀ x y : V123, c s(x.1.1.1, y.1.1.1) = c123 s(x, y)) →
      (¬ (∀ y, G.Adj v1 y → c s(v1, y) = σ v1)) →
      (¬ (∀ y, G.Adj v2 y → c s(v2, y) = σ v2)) →
      (¬ (∀ y, G.Adj w y → c s(w, y) = σ w)) →
      ∃ c' : Sym2 V → Fin 2, IsLinearColoringV G c' ∧
        (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c' s(v, y) = σ v)) := by
    intro c hc hagree hs1 hs2 hsw
    refine ⟨c, hc, fun z hz hall => ?_⟩
    by_cases hz2 : z = v2
    · rw [hz2] at hall; exact hs2 hall
    · by_cases hz1 : z = v1
      · rw [hz1] at hall; exact hs1 hall
      · by_cases hzw : z = w
        · rw [hzw] at hall; exact hsw hall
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
          refine hsign123 z123 hdeg_z123 fun y hy => ?_
          dsimp only
          have hσz : (if z123.1.1.1 = u then σ w else σ z123.1.1.1) = σ z := if_neg hzu
          rw [hσz, ← hagree z123 y]
          exact hall y.1.1.1 hy
  have hu_split : (∃ b : Fin 2, (colorClassV G123 c123 b).degree u123 = 0) ∨
      ((colorClassV G123 c123 0).degree u123 = 1 ∧ (colorClassV G123 c123 1).degree u123 = 1) := by
    have hs := sum_colorClass_degrees G123 c123 u123
    by_cases h0 : (colorClassV G123 c123 0).degree u123 = 0
    · exact Or.inl ⟨0, h0⟩
    · by_cases h1 : (colorClassV G123 c123 1).degree u123 = 0
      · exact Or.inl ⟨1, h1⟩
      · exact Or.inr ⟨by omega, by omega⟩
  rcases hu_split with ⟨b, hb0⟩ | ⟨hu0, hu1⟩
  · let a := opp2 b
    have hba : b ≠ a := (opp2_ne b).symm
    have ha_all : ∀ y : V123, G123.Adj u123 y → c123 s(u123, y) = a := by
      intro y hy
      by_contra hne
      have hcb : c123 s(u123, y) = b := by simpa [a, opp2_opp2] using fin2_ne_iff_eq_opp2.mp hne
      have hpos : 1 ≤ (colorClassV G123 c123 b).degree u123 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ u123 y).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy, hcb⟩)⟩
      omega
    have hσw_ne : a ≠ σ w := fun heq => by
      have hdeg_u123' :
          (((G.induce ({y : V | y ≠ v2} : Set V)).induce
            ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
            ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).degree u123 = 2 := by
        convert hdeg_u123
      refine hsign123 u123 hdeg_u123' fun y hy => ?_
      change c123 s(u123, y) = if u123.1.1.1 = u then σ w else σ u123.1.1.1
      rw [if_pos rfl, ← heq]
      exact ha_all y hy
    have hσw_eq : σ w = b := by simpa [a, opp2_opp2] using fin2_ne_iff_eq_opp2.mp hσw_ne.symm
    let col1 : V1 → Fin 2 := fun z => if z = u1 then b else a
    let col2 : V → Fin 2 := fun z => if z = u then b else a
    let c1_ext := extendColoring v1_1 c12 col1
    let c := extendColoring v2 c1_ext col2
    have hc1 : IsLinearColoringV G1 c1_ext :=
      isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 b a hba
        (by change (colorClassV G12 c12 b).degree u12 ≤ 1; rw [h_u12_eq b]; exact hb0.le.trans (Nat.zero_le 1))
        (by change (colorClassV G12 c12 a).degree w12 ≤ 1; rw [h_w12_zero a]; exact Nat.zero_le 1)
    have hu_b : (colorClassV G1 c1_ext b).degree u1 ≤ 1 := by
      have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hu1_v1
      change (colorClassV G1 c1_ext b).degree u1 =
        (colorClassV G12 c12 b).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = b then 1 else 0) at heq
      rw [h_u12_eq b, if_pos ⟨hG1_vu, if_pos rfl⟩, hb0] at heq; omega
    have hw_a : (colorClassV G1 c1_ext a).degree w1 ≤ 1 := by
      have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hw1_v1
      change (colorClassV G1 c1_ext a).degree w1 =
        (colorClassV G12 c12 a).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = a then 1 else 0) at heq
      rw [h_w12_zero a, if_pos ⟨hG1_vw, if_neg huw1.symm⟩] at heq; omega
    have hc : IsLinearColoringV G c :=
      isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 b a hba hu_b hw_a
    refine finish_off c hc (build_agree col1 col2) ?_ ?_ ?_
    · intro hall
      have h1 : c s(v1, u) = b := by
        dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
        exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
      have h2 : c s(v1, w) = a := by
        dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
        exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
      have e1 := hall u huv1.symm; have e2 := hall w hwv1.symm
      rw [h1] at e1; rw [h2] at e2
      exact hba (e1.trans e2.symm)
    · intro hall
      have h1 : c s(v2, u) = b := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
      have h2 : c s(v2, w) = a := (extendColoring_self_left v2 w c1_ext col2).trans (if_neg huw.symm)
      have e1 := hall u huv2.symm; have e2 := hall w hwv2.symm
      rw [h1] at e1; rw [h2] at e2
      exact hba (e1.trans e2.symm)
    · intro hall
      have h1 : c s(w, v1) = a := by
        dsimp only [c, c1_ext]; rw [Sym2.eq_swap, extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
        exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
      have e1 := hall v1 hwv1
      rw [h1, hσw_eq] at e1
      exact hba e1.symm
  · let col1 : V1 → Fin 2 := fun z => if z = u1 then 0 else 1
    let col2 : V → Fin 2 := fun z => if z = u then 1 else 0
    let c1_ext := extendColoring v1_1 c12 col1
    let c := extendColoring v2 c1_ext col2
    have hc1 : IsLinearColoringV G1 c1_ext :=
      isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 0 1 (by decide)
        (by change (colorClassV G12 c12 0).degree u12 ≤ 1; rw [h_u12_eq 0]; exact hu0.le)
        (by change (colorClassV G12 c12 1).degree w12 ≤ 1; rw [h_w12_zero 1]; exact Nat.zero_le 1)
    have hu_1 : (colorClassV G1 c1_ext 1).degree u1 ≤ 1 := by
      have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 1 hu1_v1
      change (colorClassV G1 c1_ext 1).degree u1 =
        (colorClassV G12 c12 1).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = 1 then 1 else 0) at heq
      have hne01 : col1 u1 ≠ 1 := by simp [col1]
      rw [h_u12_eq 1, hu1, if_neg (fun h => hne01 h.2)] at heq
      omega
    have hw_0 : (colorClassV G1 c1_ext 0).degree w1 ≤ 1 := by
      have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 0 hw1_v1
      change (colorClassV G1 c1_ext 0).degree w1 =
        (colorClassV G12 c12 0).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = 0 then 1 else 0) at heq
      have hne10 : col1 w1 ≠ 0 := by simp [col1, huw1.symm]
      rw [h_w12_zero 0, if_neg (fun h => hne10 h.2)] at heq
      omega
    have hc : IsLinearColoringV G c :=
      isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 1 0 (by decide) hu_1 hw_0
    refine finish_off c hc (build_agree col1 col2) ?_ ?_ ?_
    · intro hall
      have h1 : c s(v1, u) = 0 := by
        dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
        exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
      have h2 : c s(v1, w) = 1 := by
        dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
        exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
      have e1 := hall u huv1.symm; have e2 := hall w hwv1.symm
      rw [h1] at e1; rw [h2] at e2
      exact (by decide : (0 : Fin 2) ≠ 1) (e1.trans e2.symm)
    · intro hall
      have h1 : c s(v2, u) = 1 := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
      have h2 : c s(v2, w) = 0 := (extendColoring_self_left v2 w c1_ext col2).trans (if_neg huw.symm)
      have e1 := hall u huv2.symm; have e2 := hall w hwv2.symm
      rw [h1] at e1; rw [h2] at e2
      exact (by decide : (1 : Fin 2) ≠ 0) (e1.trans e2.symm)
    · intro hall
      have h1 : c s(w, v1) = 1 := by
        dsimp only [c, c1_ext]; rw [Sym2.eq_swap, extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
        exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
      have h2 : c s(w, v2) = 0 := by
        dsimp only [c]; rw [Sym2.eq_swap]; exact (extendColoring_self_left v2 w c1_ext col2).trans (if_neg huw.symm)
      have e1 := hall v1 hwv1; have e2 := hall v2 hwv2
      rw [h1] at e1; rw [h2] at e2
      exact (by decide : (1 : Fin 2) ≠ 0) (e1.trans e2.symm)

end K3AndC4PendantClosure

section NonTwinSameMonoClosure

/-- Gap S1 Same-Mono Diagonal Closure: on a non-twin pivot `(u, v1, v2)`, any `2`-LF `cstar` of
`H* = starGraph G12 w1 w2` satisfying `SignNoMono` off `{u, v*}` in which BOTH `u` and `v*` are
monochromatic of the SAME color `a` extends unconditionally to a full `SignNoMono` coloring of `G`
making BOTH `v1` and `v2` bichromatic. -/
theorem signNoMono_nontwin_same_mono_extend {V : Type} [Fintype V] [DecidableEq V]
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
    (a : Fin 2)
    (cstar : Sym2 (Option {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}) → Fin 2)
    (hcstar : IsLinearColoringV
      (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩) cstar)
    (hmono_u : ∀ y : Option {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).Adj
          (some ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩) y →
      cstar s(some ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y) = a)
    (hmono_vs : ∀ y : Option {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).Adj none y →
      cstar s(none, y) = a)
    (hsign : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}, z.1.1 ≠ u →
      (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).degree (some z) = 2 →
      ¬ (∀ y, (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).Adj (some z) y →
        cstar s(some z, y) = σ z.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) := by
  classical
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let w1_1 : V1 := ⟨w1, hw1v2⟩
  let w2_1 : V1 := ⟨w2, hv2w2.ne.symm⟩
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ≠ v1_1}
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w1_12 : V12 := ⟨w1_1, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
  let w2_12 : V12 := ⟨w2_1, fun h => hw2v1 (congrArg Subtype.val h)⟩
  let Hstar := starGraph G12 w1_12 w2_12
  let c12 : Sym2 V12 → Fin 2 := fun s => cstar (Sym2.map some s)
  have hc12 : IsLinearColoringV G12 c12 := isLinearColoringV_of_starGraph_p19 w1_12 w2_12 cstar hcstar
  let b := opp2 a
  have hba : b ≠ a := opp2_ne a
  have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
  have hw2_v1 : w2_1 ≠ v1_1 := fun h => hw2v1 (congrArg Subtype.val h)
  have huw1_1 : u1 ≠ w1_1 := fun h => hw1u (congrArg Subtype.val h).symm
  have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
  have hG1_vw1 : G1.Adj v1_1 w1_1 := hv1w1
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 ∨ z = w1_1 := fun z hz => by
    rcases honly1 z.1 hz with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
  have hu_b_zero : (colorClassV G12 c12 b).degree u12 = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_neighborFinset, colorClassV_adj] at hy
    have heq := hmono_u (some y) hy.1
    exact hba (hy.2.symm.trans heq)
  have hdeg_wi_a : ∀ wi : V12, (wi = w1_12 ∨ wi = w2_12) → (colorClassV G12 c12 a).degree wi ≤ 1 := fun wi hwi =>
    colorClassV_starGraph_degree_le_sub_one G12 cstar c12 (fun _ => rfl) a hwi
      (hmono_vs (some wi) (by rw [starGraph_none_some]; exact hwi))
      (((isLinearColoringV_iff_degree _ _).mp hcstar a).2 (some wi))
  let col1 : V1 → Fin 2 := fun z => if z = u1 then b else a
  let col2 : V → Fin 2 := fun z => if z = u then b else a
  let c1_ext := extendColoring v1_1 c12 col1
  let c := extendColoring v2 c1_ext col2
  have hc1 : IsLinearColoringV G1 c1_ext :=
    isLinearColoringV_extend_deg2_diff G1 huw1_1 hG1_vu hG1_vw1 hG1_only1 c12 hc12 b a hba
      (hu_b_zero.le.trans (Nat.zero_le 1)) (hdeg_wi_a w1_12 (Or.inl rfl))
  have hu_b : (colorClassV G1 c1_ext b).degree u1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hu1_v1
    change (colorClassV G1 c1_ext b).degree u1 =
      (colorClassV G12 c12 b).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = b then 1 else 0) at heq
    rw [hu_b_zero, if_pos ⟨hG1_vu, if_pos rfl⟩] at heq; omega
  have hw2_a : (colorClassV G1 c1_ext a).degree w2_1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hw2_v1
    change (colorClassV G1 c1_ext a).degree w2_1 =
      (colorClassV G12 c12 a).degree w2_12 + (if G1.Adj v1_1 w2_1 ∧ col1 w2_1 = a then 1 else 0) at heq
    have hnot : ¬ G1.Adj v1_1 w2_1 := fun hadj => by
      rcases honly1 w2 hadj with h | h <;> [exact hw2u h; exact hw12 h.symm]
    rw [if_neg (fun h => hnot h.1), Nat.add_zero] at heq
    rw [heq]; exact hdeg_wi_a w2_12 (Or.inr rfl)
  have hc : IsLinearColoringV G c :=
    isLinearColoringV_extend_deg2_diff G hw2u.symm huv2.symm hv2w2 honly2 c1_ext hc1 b a hba hu_b hw2_a
  refine ⟨c, hc, fun z hz hall => ?_⟩
  by_cases hz2 : z = v2
  · rw [hz2] at hall
    have h1 : c s(v2, u) = b := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
    have h2 : c s(v2, w2) = a := (extendColoring_self_left v2 w2 c1_ext col2).trans (if_neg hw2u)
    have e1 := hall u huv2.symm; have e2 := hall w2 hv2w2
    rw [h1] at e1; rw [h2] at e2
    exact hba (e1.trans e2.symm)
  · by_cases hz1 : z = v1
    · rw [hz1] at hall
      have h1 : c s(v1, u) = b := by
        dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
        exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
      have h2 : c s(v1, w1) = a := by
        dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 w1 _ col2 h12 hw1v2]
        exact (extendColoring_self_left v1_1 w1_1 c12 col1).trans (if_neg huw1_1.symm)
      have e1 := hall u huv1.symm; have e2 := hall w1 hv1w1
      rw [h1] at e1; rw [h2] at e2
      exact hba (e1.trans e2.symm)
    · have hzu : z ≠ u := fun h => by rw [h] at hz; omega
      let z12 : V12 := ⟨⟨z, hz2⟩, fun h => hz1 (congrArg Subtype.val h)⟩
      have hdeg_z : Hstar.degree (some z12) = 2 := by
        rw [starGraph_degree_some_eq_p19 G honly1 honly2 h12 hw1u hv1w1 hw2u hv2w2 hw12 hw1v2 hw2v1 hz1 hz2 hzu]
        exact hz
      refine hsign z12 hzu hdeg_z fun y hy => ?_
      cases y with
      | none =>
        rcases (starGraph_some_none G12 w1_12 w2_12 z12).mp hy with h | h
        · have hzw1 : z = w1 := congrArg (fun x => x.1.1) h
          have hc_eq : c s(z, v1) = a := by
            dsimp only [c, c1_ext]; rw [hzw1, Sym2.eq_swap, extendColoring_ne v2 v1 w1 _ col2 h12 hw1v2]
            exact (extendColoring_self_left v1_1 w1_1 c12 col1).trans (if_neg huw1_1.symm)
          have hvs : cstar s(some z12, none) = a := by
            rw [Sym2.eq_swap]; exact hmono_vs (some z12) hy.symm
          have hadj_z : G.Adj z v1 := by rw [hzw1]; exact hv1w1.symm
          rw [hvs, ← hc_eq]
          exact hall v1 hadj_z
        · have hzw2 : z = w2 := congrArg (fun x => x.1.1) h
          have hc_eq : c s(z, v2) = a := by
            dsimp only [c]; rw [hzw2, Sym2.eq_swap]
            exact (extendColoring_self_left v2 w2 c1_ext col2).trans (if_neg hw2u)
          have hvs : cstar s(some z12, none) = a := by
            rw [Sym2.eq_swap]; exact hmono_vs (some z12) hy.symm
          have hadj_z : G.Adj z v2 := by rw [hzw2]; exact hv2w2.symm
          rw [hvs, ← hc_eq]
          exact hall v2 hadj_z
      | some y12 =>
        have hagree : c s(z, y12.1.1) = cstar s(some z12, some y12) := by
          dsimp only [c, c1_ext, c12]
          rw [extendColoring_ne v2 z y12.1.1 _ col2 hz2 y12.1.2]
          exact extendColoring_ne v1_1 ⟨z, hz2⟩ ⟨y12.1.1, y12.1.2⟩ _ col1 z12.2 y12.2
        rw [← hagree]
        exact hall y12.1.1 hy

end NonTwinSameMonoClosure

section UniversalReduction

/-- Diagonal `Gap S1` target: in any 2-degenerate `{2, 4}`-regular graph `H` on `Fin n` with
distinct degree-2 vertices `u, vstar`, and any sign target `σ` off `{u, vstar}`, there exists
a `2`-LF preserving `SignNoMono` off `{u, vstar}` where `(u, vstar)` lies on the diagonal
`{(mono_0, mono_0), (bi, bi), (mono_1, mono_1)}`. -/
def GapS1DiagProp : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    IsDegenerate H 2 → IsEvenDeg24 H →
    ∀ (u vstar : Fin n), u ≠ vstar → H.degree u = 2 → H.degree vstar = 2 →
    ∀ σ : Fin n → Fin 2,
      ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV H c ∧
        (∀ z : Fin n, z ≠ u → z ≠ vstar → H.degree z = 2 →
          ¬ (∀ y : Fin n, H.Adj z y → c s(z, y) = σ z)) ∧
        (((∀ y : Fin n, H.Adj u y → c s(u, y) = 0) ∧ (∀ y : Fin n, H.Adj vstar y → c s(vstar, y) = 0)) ∨
         ((∃ y1 y2 : Fin n, H.Adj u y1 ∧ H.Adj u y2 ∧ c s(u, y1) ≠ c s(u, y2)) ∧
          (∃ y1 y2 : Fin n, H.Adj vstar y1 ∧ H.Adj vstar y2 ∧ c s(vstar, y1) ≠ c s(vstar, y2))) ∨
         ((∀ y : Fin n, H.Adj u y → c s(u, y) = 1) ∧ (∀ y : Fin n, H.Adj vstar y → c s(vstar, y) = 1)))

/-- `Gap S2` `NotBothMono` target: in any 2-degenerate `{2, 4}`-regular graph `H` on `Fin n` with
distinct degree-2 vertices `u, w`, `a : Fin 2`, and `σ` with `σ u = opp2 a ∧ σ w = opp2 a`, there
exists a `2`-LF satisfying `SignNoMono` everywhere and avoiding `(u mono a ∧ w mono a)`. -/
def GapS2NotBothMonoProp : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    IsDegenerate H 2 → IsEvenDeg24 H →
    ∀ (u w : Fin n), u ≠ w → H.degree u = 2 → H.degree w = 2 →
    ∀ (a : Fin 2) (σ : Fin n → Fin 2), σ u = opp2 a → σ w = opp2 a →
      ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV H c ∧
        (∀ z : Fin n, H.degree z = 2 → ¬ (∀ y : Fin n, H.Adj z y → c s(z, y) = σ z)) ∧
        ¬ ((∀ y : Fin n, H.Adj u y → c s(u, y) = a) ∧ (∀ y : Fin n, H.Adj w y → c s(w, y) = a))

/-- Master Inductive Theorem: `GapS1DiagProp` and `GapS2NotBothMonoProp` imply
`EvenDeg24SignNoMonoProp`. -/
theorem evenDeg24_signNoMono_of_two_gaps
    (hGap1 : GapS1DiagProp) (hGap2 : GapS2NotBothMonoProp) :
    EvenDeg24SignNoMonoProp := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hdeg heven σ
    classical
    have ih_U : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj],
        Fintype.card U < n → IsDegenerateV H 2 → IsEvenDeg24 H → ∀ σU : U → Fin 2,
        ∃ cU : Sym2 U → Fin 2, IsLinearColoringV H cU ∧
          (∀ v : U, H.degree v = 2 → ¬ (∀ w : U, H.Adj v w → cU s(v, w) = σU v)) := by
      intro U _ _ H _ hlt hdegH hevenH σU
      let m := Fintype.card U
      let e : U ≃ Fin m := Fintype.equivFin U
      let Hm : SimpleGraph (Fin m) := H.comap e.symm
      have hadj : ∀ u1 u2, Hm.Adj (e u1) (e u2) ↔ H.Adj u1 u2 := fun u1 u2 => by simp [Hm]
      have hdegHm : IsDegenerate Hm 2 := isDegenerateV_map_equiv_p19 e H Hm hadj hdegH
      have hevenHm : IsEvenDeg24 Hm := fun y => by
        rw [← e.apply_symm_apply y, ← degree_map_equiv_p19 e H Hm hadj (e.symm y)]
        exact hevenH (e.symm y)
      obtain ⟨cm, hcm, hsigm⟩ := ih m hlt Hm hdegHm hevenHm (fun i => σU (e.symm i))
      refine ⟨fun s => cm (Sym2.map e s), isLinearColoringV_map_equiv_p19 e H Hm hadj cm hcm,
        fun v hv2 hall => ?_⟩
      have hv_m : Hm.degree (e v) = 2 := by rw [← degree_map_equiv_p19 e H Hm hadj v]; exact hv2
      refine hsigm (e v) hv_m fun w hw => ?_
      rw [← e.apply_symm_apply w]
      have hHw : H.Adj v (e.symm w) := (hadj v (e.symm w)).mp (by simpa using hw)
      simpa using hall (e.symm w) hHw
    by_cases hv4 : ∃ v : Fin n, G.degree v = 4
    · obtain ⟨u, v1, v2, hu4, hv1, hv2, huv1, huv2, h12⟩ :=
        exists_deg4_two_deg2_nbrs G hdeg heven hv4
      obtain ⟨a1, b1, ha1b1, h1a, h1b, ho1⟩ := exists_pair_of_degree_eq_two G hv1
      have h_ex1 : ∃ w1 : Fin n, w1 ≠ u ∧ G.Adj v1 w1 ∧ ∀ z, G.Adj v1 z → z = u ∨ z = w1 := by
        rcases (ho1 u).mp huv1.symm with rfl | rfl
        · exact ⟨b1, ha1b1.symm, h1b, fun z hz => (ho1 z).mp hz⟩
        · exact ⟨a1, ha1b1, h1a, fun z hz => ((ho1 z).mp hz).symm⟩
      obtain ⟨w1, hw1u, hv1w1, honly1⟩ := h_ex1
      obtain ⟨a2, b2, ha2b2, h2a, h2b, ho2⟩ := exists_pair_of_degree_eq_two G hv2
      have h_ex2 : ∃ w2 : Fin n, w2 ≠ u ∧ G.Adj v2 w2 ∧ ∀ z, G.Adj v2 z → z = u ∨ z = w2 := by
        rcases (ho2 u).mp huv2.symm with rfl | rfl
        · exact ⟨b2, ha2b2.symm, h2b, fun z hz => (ho2 z).mp hz⟩
        · exact ⟨a2, ha2b2, h2a, fun z hz => ((ho2 z).mp hz).symm⟩
      obtain ⟨w2, hw2u, hv2w2, honly2⟩ := h_ex2
      by_cases hv12_adj : G.Adj v1 v2
      · -- Case 1: K_3 pendant
        let V1 := {y : Fin n // y ≠ v2}
        let G1 := G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))
        let v1_1 : V1 := ⟨v1, hv12_adj.ne⟩
        let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
        let V12 := {x : V1 // x ≠ v1_1}
        have hlt12 : Fintype.card V12 < n := by
          have h1 := card_induce2_lt hv12_adj.ne
          have hc12 : Fintype.card V12 =
              Fintype.card {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, hv12_adj.ne⟩} :=
            Fintype.card_congr (Equiv.refl _)
          rw [Fintype.card_fin] at h1
          omega
        have hdeg12 : IsDegenerateV G12 2 := isDegenerateV_induce G1 (isDegenerateV_induce G hdeg _) _
        have honly1' : ∀ z, G.Adj v1 z → z = u ∨ z = v2 := by
          intro z hz
          rcases (ho1 u).mp huv1.symm with rfl | rfl <;> rcases (ho1 v2).mp hv12_adj with rfl | rfl
          · exact False.elim (huv2.ne rfl)
          · exact (ho1 z).mp hz
          · exact ((ho1 z).mp hz).symm
          · exact False.elim (huv2.ne rfl)
        have honly2' : ∀ z, G.Adj v2 z → z = u ∨ z = v1 := by
          intro z hz
          rcases (ho2 u).mp huv2.symm with rfl | rfl <;> rcases (ho2 v1).mp hv12_adj.symm with rfl | rfl
          · exact False.elim (huv1.ne rfl)
          · exact (ho2 z).mp hz
          · exact ((ho2 z).mp hz).symm
          · exact False.elim (huv1.ne rfl)
        have heven12 : IsEvenDeg24 G12 := fun z => by
          by_cases hzu : z.1.1 = u
          · have heq : z = ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ := Subtype.ext (Subtype.ext hzu)
            have hdeg_u12 : G12.degree ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ = 2 := by
              convert degree_induce2_eq_two G hv12_adj.ne huv1 huv2 hu4
            rw [heq, hdeg_u12]; exact Or.inl rfl
          · have hnot1 : ¬ G1.Adj z.1 v1_1 := fun hadj => by
              rcases honly1' z.1.1 hadj.symm with h | h <;> [exact hzu h; exact z.1.2 h]
            have hd1 : G12.degree z = G1.degree z.1 := degree_induce_ne_eq_of_not_adj G1 z.2 hnot1
            have hnot0 : ¬ G.Adj z.1.1 v2 := fun hadj => by
              rcases honly2' z.1.1 hadj.symm with h | h <;> [exact hzu h; exact z.2 (Subtype.ext h)]
            have hd0 : G1.degree z.1 = G.degree z.1.1 := degree_induce_ne_eq_of_not_adj G z.1.2 hnot0
            rw [hd1, hd0]; exact heven z.1.1
        obtain ⟨c12, hc12, hsig12⟩ := ih_U G12 hlt12 hdeg12 heven12 (fun x => σ x.1.1)
        exact signNoMono_k3_pendant_extend hu4 hv1 hv2 huv1 huv2 hv12_adj σ c12 hc12 hsig12
      · have hw1v2 : w1 ≠ v2 := fun h => hv12_adj (h ▸ hv1w1)
        have hw2v1 : w2 ≠ v1 := fun h => hv12_adj (h ▸ hv2w2).symm
        by_cases hw12 : w1 = w2
        · -- Case 2: w1 = w2 = w
          subst hw12
          let w := w1
          rcases heven w with hw2 | hw4
          · -- Subcase 2a: C_4 pendant (`G.degree w = 2`)
            let V1 := {y : Fin n // y ≠ v2}
            let G1 := G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))
            let v1_1 : V1 := ⟨v1, h12⟩
            let V12 := {x : V1 // x ≠ v1_1}
            let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
            let w12 : V12 := ⟨⟨w, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
            let V123 := {z : V12 // z ≠ w12}
            let G123 := G12.induce ({z : V12 | z ≠ w12} : Set V12)
            have hlt123 : Fintype.card V123 < n := by
              have h1 := card_induce_ne_add_one w12
              have h2 := card_induce2_lt h12
              have hc123 : Fintype.card V123 =
                  Fintype.card {x : V12 // x ∈ ({z : V12 | z ≠ w12} : Set V12)} :=
                Fintype.card_congr (Equiv.refl _)
              have hc12 : Fintype.card V12 =
                  Fintype.card {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} :=
                Fintype.card_congr (Equiv.refl _)
              rw [Fintype.card_fin] at h2
              omega
            have hdeg123 : IsDegenerateV G123 2 :=
              isDegenerateV_induce G12 (isDegenerateV_induce G1 (isDegenerateV_induce G hdeg _) _) _
            have honlyw : ∀ z, G.Adj w z → z = v1 ∨ z = v2 := by
              obtain ⟨_, _, _, _, _, ho⟩ := exists_pair_of_degree_eq_two G hw2
              intro z hz
              rcases (ho v1).mp hv1w1.symm with rfl | rfl <;> rcases (ho v2).mp hv2w2.symm with rfl | rfl
              · exact False.elim (h12 rfl)
              · exact (ho z).mp hz
              · exact ((ho z).mp hz).symm
              · exact False.elim (h12 rfl)
            have heven123 : IsEvenDeg24 G123 := fun z => by
              have hnot2 : ¬ G12.Adj z.1 w12 := fun hadj => by
                rcases honlyw z.1.1.1 hadj.symm with h | h <;>
                  [exact z.1.2 (Subtype.ext h); exact z.1.1.2 h]
              have hd2 : G123.degree z = G12.degree z.1 := degree_induce_ne_eq_of_not_adj G12 z.2 hnot2
              by_cases hzu : z.1.1.1 = u
              · have heq : z.1 = ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ :=
                  Subtype.ext (Subtype.ext hzu)
                have hdeg_u12 : G12.degree ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ = 2 := by
                  convert degree_induce2_eq_two G h12 huv1 huv2 hu4
                rw [hd2, heq, hdeg_u12]; exact Or.inl rfl
              · have hnot1 : ¬ G1.Adj z.1.1 v1_1 := fun hadj => by
                  rcases honly1 z.1.1.1 hadj.symm with h | h <;>
                    [exact hzu h; exact z.2 (Subtype.ext (Subtype.ext h))]
                have hd1 : G12.degree z.1 = G1.degree z.1.1 := degree_induce_ne_eq_of_not_adj G1 z.1.2 hnot1
                have hnot0 : ¬ G.Adj z.1.1.1 v2 := fun hadj => by
                  rcases honly2 z.1.1.1 hadj.symm with h | h <;>
                    [exact hzu h; exact z.2 (Subtype.ext (Subtype.ext h))]
                have hd0 : G1.degree z.1.1 = G.degree z.1.1.1 := degree_induce_ne_eq_of_not_adj G z.1.1.2 hnot0
                rw [hd2, hd1, hd0]; exact heven z.1.1.1
            let σ123 : V123 → Fin 2 := fun x => if x.1.1.1 = u then σ w else σ x.1.1.1
            obtain ⟨c123, hc123, hsig123⟩ := ih_U G123 hlt123 hdeg123 heven123 σ123
            exact signNoMono_c4_pendant_extend hu4 hw2 hv1 hv2 huv1 hv1w1.symm huv2 hv2w2.symm h12 hw1u.symm σ c123 hc123
              (by
                dsimp only [G123, G12, G1, V123, V12, V1, v1_1, w12, σ123, w] at hsig123
                intro z hz2
                dsimp only
                intro hall
                exact hsig123 z (by convert hz2) fun y hy => hall y hy)
          · -- Subcase 2b: Twin-C_4 (`G.degree w = 4`)
            let V1 := {y : Fin n // y ≠ v2}
            let G1 := G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))
            let v1_1 : V1 := ⟨v1, h12⟩
            let V12 := {x : V1 // x ≠ v1_1}
            let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
            let u12 : V12 := ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩
            let w12 : V12 := ⟨⟨w, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
            have hlt12 : Fintype.card V12 < n := by
              have h1 := card_induce2_lt h12
              have hc12 : Fintype.card V12 =
                  Fintype.card {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} :=
                Fintype.card_congr (Equiv.refl _)
              rw [Fintype.card_fin] at h1
              omega
            have hdeg12 : IsDegenerateV G12 2 := isDegenerateV_induce G1 (isDegenerateV_induce G hdeg _) _
            have hdu : G12.degree u12 = 2 := by
              convert degree_induce2_eq_two G h12 huv1 huv2 hu4
            have hdw : G12.degree w12 = 2 := by
              convert degree_induce2_eq_two G h12 hv1w1.symm hv2w2.symm hw4
            have heven12 : IsEvenDeg24 G12 := fun z => by
              by_cases hzu : z.1.1 = u
              · have heq : z = u12 := Subtype.ext (Subtype.ext hzu)
                rw [heq, hdu]; exact Or.inl rfl
              · by_cases hzw : z.1.1 = w
                · have heq : z = w12 := Subtype.ext (Subtype.ext hzw)
                  rw [heq, hdw]; exact Or.inl rfl
                · have hnot1 : ¬ G1.Adj z.1 v1_1 := fun hadj => by
                    rcases honly1 z.1.1 hadj.symm with h | h <;> [exact hzu h; exact hzw h]
                  have hd1 : G12.degree z = G1.degree z.1 := degree_induce_ne_eq_of_not_adj G1 z.2 hnot1
                  have hnot0 : ¬ G.Adj z.1.1 v2 := fun hadj => by
                    rcases honly2 z.1.1 hadj.symm with h | h <;> [exact hzu h; exact hzw h]
                  have hd0 : G1.degree z.1 = G.degree z.1.1 := degree_induce_ne_eq_of_not_adj G z.1.2 hnot0
                  rw [hd1, hd0]; exact heven z.1.1
            have huw12 : u12 ≠ w12 := fun h => hw1u (congrArg (fun x : V12 => x.1.1) h).symm
            by_cases hσ_eq : σ v1 = σ v2
            · let m := Fintype.card V12
              let e : V12 ≃ Fin m := Fintype.equivFin V12
              let Gm : SimpleGraph (Fin m) := G12.comap e.symm
              have hadj : ∀ a1 a2, Gm.Adj (e a1) (e a2) ↔ G12.Adj a1 a2 := fun a1 a2 => by simp [Gm]
              have hdegGm : IsDegenerate Gm 2 := isDegenerateV_map_equiv_p19 e G12 Gm hadj hdeg12
              have hevenGm : IsEvenDeg24 Gm := fun y => by
                rw [← e.apply_symm_apply y, ← degree_map_equiv_p19 e G12 Gm hadj (e.symm y)]
                exact heven12 (e.symm y)
              let a := σ v1
              let σm : Fin m → Fin 2 := fun y =>
                let x := e.symm y
                if x.1.1 = u ∨ x.1.1 = w then opp2 a else σ x.1.1
              have hσm_u : σm (e u12) = opp2 a := by simp [σm, u12]
              have hσm_w : σm (e w12) = opp2 a := by simp [σm, w12]
              have hdu_m : Gm.degree (e u12) = 2 := by rw [← degree_map_equiv_p19 e G12 Gm hadj u12]; exact hdu
              have hdw_m : Gm.degree (e w12) = 2 := by rw [← degree_map_equiv_p19 e G12 Gm hadj w12]; exact hdw
              obtain ⟨cm, hcm, hsigm, hnbm⟩ :=
                hGap2 m Gm hdegGm hevenGm (e u12) (e w12) (fun h => huw12 (e.injective h)) hdu_m hdw_m a σm hσm_u hσm_w
              let c12 : Sym2 V12 → Fin 2 := fun s => cm (Sym2.map e s)
              have hc12 : IsLinearColoringV G12 c12 := isLinearColoringV_map_equiv_p19 e G12 Gm hadj cm hcm
              have hsu : ¬ (∀ y, G12.Adj u12 y → c12 s(u12, y) = opp2 (σ v1)) := fun h =>
                hsigm (e u12) hdu_m fun y hy => by
                  rw [← e.apply_symm_apply y]
                  have hy12 : G12.Adj u12 (e.symm y) := (hadj u12 (e.symm y)).mp (by simpa using hy)
                  rw [hσm_u]; exact h (e.symm y) hy12
              have hsw : ¬ (∀ y, G12.Adj w12 y → c12 s(w12, y) = opp2 (σ v1)) := fun h =>
                hsigm (e w12) hdw_m fun y hy => by
                  rw [← e.apply_symm_apply y]
                  have hy12 : G12.Adj w12 (e.symm y) := (hadj w12 (e.symm y)).mp (by simpa using hy)
                  rw [hσm_w]; exact h (e.symm y) hy12
              have hnbm12 : ¬ ((∀ y, G12.Adj u12 y → c12 s(u12, y) = σ v1) ∧
                  (∀ y, G12.Adj w12 y → c12 s(w12, y) = σ v1)) := fun ⟨hu_m, hw_m⟩ =>
                hnbm ⟨fun y hy => by rw [← e.apply_symm_apply y]; exact hu_m _ ((hadj u12 _).mp (by simpa using hy)),
                      fun y hy => by rw [← e.apply_symm_apply y]; exact hw_m _ ((hadj w12 _).mp (by simpa using hy))⟩
              have hrest : ∀ z : V12, z.1.1 ≠ u → z.1.1 ≠ w → G12.degree z = 2 →
                  ¬ (∀ y, G12.Adj z y → c12 s(z, y) = σ z.1.1) := fun z hzu hzw hz2 hall =>
                hsigm (e z) (by rw [← degree_map_equiv_p19 e G12 Gm hadj z]; exact hz2) fun y hy => by
                  rw [← e.apply_symm_apply y]
                  have hσ_eq' : σm (e z) = σ z.1.1 := by simp [σm, hzu, hzw]
                  rw [hσ_eq']
                  exact hall _ ((hadj z _).mp (by simpa using hy))
              exact signNoMono_twinC4_notBothMono_extend hu4 hw4 hv1 hv2 huv1 hv1w1.symm huv2 hv2w2.symm h12 hw1u.symm
                σ hσ_eq c12 hc12 hsu hsw hnbm12 hrest
            · let σ12 : V12 → Fin 2 := fun x => if x.1.1 = u then 0 else if x.1.1 = w then 1 else σ x.1.1
              obtain ⟨c12, hc12, hsig12⟩ := ih_U G12 hlt12 hdeg12 heven12 σ12
              exact signNoMono_twinC4_opp_sign_extend hu4 hw4 hv1 hv2 huv1 hv1w1.symm huv2 hv2w2.symm h12 hw1u.symm
                σ hσ_eq c12 hc12 hsig12
        · -- Case 3: Non-Twin Pivot (`w1 ≠ w2`)
          let V1 := {y : Fin n // y ≠ v2}
          let G1 := G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))
          let v1_1 : V1 := ⟨v1, h12⟩
          let V12 := {x : V1 // x ≠ v1_1}
          let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
          let u12 : V12 := ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩
          let w1_12 : V12 := ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
          let w2_12 : V12 := ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩
          let Hstar := starGraph G12 w1_12 w2_12
          have hltStar : Fintype.card (Option V12) < n := by
            have h1 := card_induce2_add_two h12
            have hc12 : Fintype.card V12 =
                Fintype.card {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} :=
              Fintype.card_congr (Equiv.refl _)
            have hadd : Fintype.card (Option V12) = Fintype.card V12 + 1 := Fintype.card_option
            rw [Fintype.card_fin] at h1
            omega
          have hdeg12 : IsDegenerateV G12 2 := isDegenerateV_induce G1 (isDegenerateV_induce G hdeg _) _
          have hdegStar : IsDegenerateV Hstar 2 := isDegenerateV_starGraph w1_12 w2_12 hdeg12
          have hw12_12 : w1_12 ≠ w2_12 := fun h => hw12 (congrArg (fun a : V12 => a.1.1) h)
          have hdu : Hstar.degree (some u12) = 2 := by
            have hd := starGraph_degree_some_le G12 w1_12 w2_12 u12
            have hnot : ¬ (u12 = w1_12 ∨ u12 = w2_12) := by
              rintro (h | h)
              · exact hw1u (congrArg (fun a : V12 => a.1.1) h).symm
              · exact hw2u (congrArg (fun a : V12 => a.1.1) h).symm
            have hge : G12.degree u12 ≤ Hstar.degree (some u12) := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_le_card_of_injOn some (fun y hy => by
                rw [Finset.mem_coe, mem_neighborFinset] at hy ⊢; exact hy) (Option.some_injective V12).injOn
            have hu12_deg : G12.degree u12 = 2 := by
              convert degree_induce2_eq_two G h12 huv1 huv2 hu4
            simp only [if_neg hnot, Nat.add_zero] at hd
            dsimp only [Hstar] at hge ⊢
            omega
          have hdvs : Hstar.degree none = 2 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hset : Hstar.neighborFinset none = {some w1_12, some w2_12} := by
              ext y; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
              cases y <;> simp [Hstar]
            rw [hset, Finset.card_pair (fun h => hw12_12 (Option.some.inj h))]
          have hevenStar : IsEvenDeg24 Hstar := fun x => by
            cases x with
            | none => exact Or.inl hdvs
            | some z =>
              by_cases hzu : z.1.1 = u
              · left
                have heq : z = u12 := Subtype.ext (Subtype.ext hzu)
                rw [heq]; exact hdu
              · have := starGraph_degree_some_eq_p19 G honly1 honly2 h12 hw1u hv1w1 hw2u hv2w2
                  hw12 hw1v2 hw2v1 (fun h => z.2 (Subtype.ext h)) z.1.2 hzu
                rw [this]; exact heven z.1.1
          by_cases hσ_eq : σ v1 = σ v2
          · let σ' : Option V12 → Fin 2 := fun x =>
              match x with
              | none => σ v1
              | some t => if t.1.1 = u then opp2 (σ v1) else σ t.1.1
            obtain ⟨cstar, hcstar, hsigstar⟩ := ih_U Hstar hltStar hdegStar hevenStar σ'
            exact signNoMono_nontwin_same_sign_extend hu4 hv1 hv2 huv1 huv2 h12 honly1 honly2
              hw1u hv1w1 hw2u hv2w2 hw12 hw1v2 hw2v1 σ hσ_eq cstar hcstar
              (by
                dsimp only [Hstar, v1_1, V1, G1, G12, w1_12, w2_12, σ'] at hsigstar
                intro z hz2
                dsimp only
                intro hall
                refine hsigstar z (by convert hz2) fun y hy => ?_
                have hxy := hall y hy
                cases z with
                | none => exact hxy
                | some t =>
                  dsimp only at hxy ⊢
                  by_cases ht : t.1.1 = u
                  · simp only [ht, ↓reduceIte] at hxy ⊢
                    exact hxy
                  · simp only [ht, ↓reduceIte] at hxy ⊢
                    exact hxy)
          · let m := Fintype.card (Option V12)
            let e : Option V12 ≃ Fin m := Fintype.equivFin (Option V12)
            let Hm : SimpleGraph (Fin m) := Hstar.comap e.symm
            have hadj : ∀ a1 a2, Hm.Adj (e a1) (e a2) ↔ Hstar.Adj a1 a2 := fun a1 a2 => by simp [Hm]
            have hdegHm : IsDegenerate Hm 2 := isDegenerateV_map_equiv_p19 e Hstar Hm hadj hdegStar
            have hevenHm : IsEvenDeg24 Hm := fun y => by
              rw [← e.apply_symm_apply y, ← degree_map_equiv_p19 e Hstar Hm hadj (e.symm y)]
              exact hevenStar (e.symm y)
            let σm : Fin m → Fin 2 := fun y =>
              match e.symm y with
              | none => 0
              | some t => σ t.1.1
            have hdu_m : Hm.degree (e (some u12)) = 2 := by
              rw [← degree_map_equiv_p19 e Hstar Hm hadj (some u12)]; exact hdu
            have hdvs_m : Hm.degree (e none) = 2 := by
              rw [← degree_map_equiv_p19 e Hstar Hm hadj none]; exact hdvs
            have hne_m : e (some u12) ≠ e none := fun h => absurd (e.injective h) (Option.some_ne_none _)
            obtain ⟨cm, hcm, hsigm, hdiag⟩ :=
              hGap1 m Hm hdegHm hevenHm (e (some u12)) (e none) hne_m hdu_m hdvs_m σm
            let cstar : Sym2 (Option V12) → Fin 2 := fun s => cm (Sym2.map e s)
            have hcstar : IsLinearColoringV Hstar cstar := isLinearColoringV_map_equiv_p19 e Hstar Hm hadj cm hcm
            have hrest : ∀ z : V12, z.1.1 ≠ u → Hstar.degree (some z) = 2 →
                ¬ (∀ y, Hstar.Adj (some z) y → cstar s(some z, y) = σ z.1.1) := fun z hzu hz2 hall => by
              refine hsigm (e (some z)) (fun h => hzu (congrArg (fun a : V12 => a.1.1) (Option.some.inj (e.injective h))))
                (fun h => absurd (e.injective h) (Option.some_ne_none _))
                (by rw [← degree_map_equiv_p19 e Hstar Hm hadj (some z)]; exact hz2) fun y hy => ?_
              rw [← e.apply_symm_apply y]
              have hσz : σm (e (some z)) = σ z.1.1 := by simp [σm]
              rw [hσz]
              exact hall _ ((hadj (some z) _).mp (by simpa using hy))
            rcases hdiag with ⟨hu0, hvs0⟩ | ⟨⟨y1, y2, hy1, hy2, hbiu⟩, ⟨z1, z2, hz1, hz2, hbivs⟩⟩ | ⟨hu1, hvs1⟩
            · exact signNoMono_nontwin_same_mono_extend hu4 huv1 huv2 h12 honly1 honly2
                hw1u hv1w1 hw2u hv2w2 hw12 hw1v2 hw2v1 σ 0 cstar hcstar
                (fun y hy => hu0 (e y) ((hadj (some u12) y).mpr hy))
                (fun y hy => hvs0 (e y) ((hadj none y).mpr hy)) hrest
            · have hy1' : ∃ y1' : V12, G12.Adj u12 y1' ∧ some y1' = e.symm y1 := by
                have had : Hstar.Adj (some u12) (e.symm y1) := (hadj _ _).mp (by simpa using hy1)
                cases hopt : e.symm y1 with
                | none =>
                  rw [hopt] at had
                  rcases (starGraph_some_none G12 w1_12 w2_12 u12).mp had with h | h <;>
                    [exact False.elim (hw1u (congrArg (fun a : V12 => a.1.1) h).symm);
                     exact False.elim (hw2u (congrArg (fun a : V12 => a.1.1) h).symm)]
                | some t => rw [hopt] at had; exact ⟨t, had, rfl⟩
              have hy2' : ∃ y2' : V12, G12.Adj u12 y2' ∧ some y2' = e.symm y2 := by
                have had : Hstar.Adj (some u12) (e.symm y2) := (hadj _ _).mp (by simpa using hy2)
                cases hopt : e.symm y2 with
                | none =>
                  rw [hopt] at had
                  rcases (starGraph_some_none G12 w1_12 w2_12 u12).mp had with h | h <;>
                    [exact False.elim (hw1u (congrArg (fun a : V12 => a.1.1) h).symm);
                     exact False.elim (hw2u (congrArg (fun a : V12 => a.1.1) h).symm)]
                | some t => rw [hopt] at had; exact ⟨t, had, rfl⟩
              obtain ⟨y1', hy1a, hy1eq⟩ := hy1'
              obtain ⟨y2', hy2a, hy2eq⟩ := hy2'
              have hbi_u_star : ∃ y1' y2' : V12, G12.Adj u12 y1' ∧ G12.Adj u12 y2' ∧
                  cstar s(some u12, some y1') ≠ cstar s(some u12, some y2') := by
                have he1 : e (some y1') = y1 := by rw [hy1eq, e.apply_symm_apply]
                have he2 : e (some y2') = y2 := by rw [hy2eq, e.apply_symm_apply]
                refine ⟨y1', y2', hy1a, hy2a, ?_⟩
                simpa [cstar, he1, he2] using hbiu
              have hz1' : Hstar.Adj none (e.symm z1) := (hadj _ _).mp (by simpa using hz1)
              have hz2' : Hstar.Adj none (e.symm z2) := (hadj _ _).mp (by simpa using hz2)
              have hne_z12 : e.symm z1 ≠ e.symm z2 :=
                fun h => hbivs (by rw [show z1 = z2 from e.symm.injective h])
              have hbi_vs_star : cstar s(none, some w1_12) ≠ cstar s(none, some w2_12) := by
                cases hz1t : e.symm z1 with
                | none => rw [hz1t] at hz1'; exact False.elim (starGraph_none_none G12 w1_12 w2_12 hz1')
                | some a1 =>
                  cases hz2t : e.symm z2 with
                  | none => rw [hz2t] at hz2'; exact False.elim (starGraph_none_none G12 w1_12 w2_12 hz2')
                  | some a2 =>
                    rw [hz1t] at hz1'; rw [hz2t] at hz2'
                    have ha12 : a1 ≠ a2 := fun h => hne_z12 (hz1t.trans ((congrArg some h).trans hz2t.symm))
                    have hz1e : e (some a1) = z1 := by rw [← hz1t, e.apply_symm_apply]
                    have hz2e : e (some a2) = z2 := by rw [← hz2t, e.apply_symm_apply]
                    have hdiff_a : cstar s(none, some a1) ≠ cstar s(none, some a2) := by
                      simpa [cstar, hz1e, hz2e] using hbivs
                    rcases (starGraph_none_some G12 w1_12 w2_12 a1).mp hz1' with rfl | rfl <;>
                      rcases (starGraph_none_some G12 w1_12 w2_12 a2).mp hz2' with rfl | rfl
                    · exact False.elim (ha12 rfl)
                    · exact hdiff_a
                    · exact hdiff_a.symm
                    · exact False.elim (ha12 rfl)
              obtain ⟨c, hc, _, _, hsig_c⟩ :=
                signNoMono_nontwin_bichrom_extend hu4 huv1 huv2 h12 honly1 honly2
                  hw1u hv1w1 hw2u hv2w2 hw12 hw1v2 hw2v1 σ cstar hcstar hbi_u_star hbi_vs_star hrest
              exact ⟨c, hc, hsig_c⟩
            · exact signNoMono_nontwin_same_mono_extend hu4 huv1 huv2 h12 honly1 honly2
                hw1u hv1w1 hw2u hv2w2 hw12 hw1v2 hw2v1 σ 1 cstar hcstar
                (fun y hy => hu1 (e y) ((hadj (some u12) y).mpr hy))
                (fun y hy => hvs1 (e y) ((hadj none y).mpr hy)) hrest
    · push Not at hv4
      have hall2 : ∀ v : Fin n, G.degree v = 2 := fun v => (heven v).resolve_right (hv4 v)
      exact signNoMono_of_all_deg2 n (by simp [Fintype.card_fin]) G hall2 σ

/-- Conditional Master Theorem: proving `GapS1DiagProp` and `GapS2NotBothMonoProp` resolves
`OMA.S_arxiv_2007_06066.main`. -/
theorem main_of_evenDeg24_two_sign_gaps_core
    (hGap1 : GapS1DiagProp) (hGap2 : GapS2NotBothMonoProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_evenDeg24_signNoMono_V (evenDeg24_signNoMono_of_two_gaps hGap1 hGap2)

end UniversalReduction

end Arxiv200706066Even24UnivCore
