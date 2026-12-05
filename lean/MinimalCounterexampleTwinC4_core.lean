import MinimalCounterexample_core

/-!
# Unconditional Minimal Counterexample Twin-C4 and I_TwinC4 Reduction (Core)

Proves unconditionally (with NO `I1Prop` assumption) for every vertex-minimal
counterexample `G` to `HasTwoLF G` among finite 2-degenerate graphs with
`maxDegree <= 4`:
1. `pivot_twinC4_unconditional`: any two degree-2 neighbors `v1, v2` of a
   degree-4 pivot `p` share their second neighbor `w` (`w != p`), forming a Twin-C4.
2. `twinC4_forced_same_mono`: in EVERY 2-linear coloring `c12` of
   `G12 := G \ {v1, v2}`, both `p` and `w` must have degree 2 in the SAME color.
3. `pivot_twinC4_nonadj`: `p` and `w` are non-adjacent in `G` (Diamond / K4-e reduction).
4. `pivot_not_three_deg2_nbrs` & `pivot_deg2_card_eq_two`: a degree-4 pivot `p`
   has NO third degree-2 neighbor (No K_{2,3} with three degree-2 vertices), so any
   pivot with at least 2 degree-2 neighbors has exactly 2.
5. `twinC4_same_comp` & `twinC4_no_two_common_nbrs`: in `G12`, `p` and `w` lie in the
   same connected component and share at most 1 common neighbor.
6. `main_of_ITwinC4_V`: reduces `HasTwoLF` for all 2-degenerate `maxDegree <= 4` graphs
   to `ITwinC4Prop` (strictly weaker than `I1Prop`).
-/

namespace Arxiv200706066TwinC4Core

open SimpleGraph Finset Arxiv200706066Core

section ExtensionHelpers

def opp2 (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

@[simp] lemma opp2_ne (a : Fin 2) : opp2 a ≠ a := by
  fin_cases a <;> decide

@[simp] lemma opp2_opp2 (a : Fin 2) : opp2 (opp2 a) = a := by
  fin_cases a <;> decide

lemma fin2_eq_or_eq (a b : Fin 2) : a = b ∨ a = opp2 b := by
  fin_cases a <;> fin_cases b <;> decide

lemma fin2_ne_iff_eq_opp2 {a b : Fin 2} : a ≠ b ↔ a = opp2 b := by
  fin_cases a <;> fin_cases b <;> decide

lemma colorClassV_degree_add {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 2) (v : V) (a : Fin 2) :
    (colorClassV G c a).degree v + (colorClassV G c (opp2 a)).degree v = G.degree v := by
  fin_cases a
  · exact sum_colorClass_degrees G c v
  · rw [add_comm]
    exact sum_colorClass_degrees G c v

lemma degree_induce2_sub_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v1 v2 u : V}
    (h12 : v1 ≠ v2) (hu1 : G.Adj u v1) (hu2 : G.Adj u v2) :
    ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)).degree
        ⟨⟨u, hu2.ne⟩, fun h => hu1.ne (congrArg Subtype.val h)⟩ + 2 = G.degree u := by
  have h1 : (G.induce ({y : V | y ≠ v2} : Set V)).degree ⟨u, hu2.ne⟩ + 1 = G.degree u :=
    degree_induce_ne_add_one G hu2.symm
  have h2 : ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)).degree
        ⟨⟨u, hu2.ne⟩, fun h => hu1.ne (congrArg Subtype.val h)⟩ + 1 =
      (G.induce ({y : V | y ≠ v2} : Set V)).degree ⟨u, hu2.ne⟩ :=
    degree_induce_ne_add_one (G.induce ({y : V | y ≠ v2} : Set V))
      (show (G.induce ({y : V | y ≠ v2} : Set V)).Adj ⟨v1, h12⟩ ⟨u, hu2.ne⟩ from hu1.symm)
  omega

lemma degree_induce2_eq_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v1 v2 u : V}
    (h12 : v1 ≠ v2) (hu1 : G.Adj u v1) (hu2 : G.Adj u v2) (hu4 : G.degree u = 4) :
    ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)).degree
        ⟨⟨u, hu2.ne⟩, fun h => hu1.ne (congrArg Subtype.val h)⟩ = 2 := by
  have h := degree_induce2_sub_two G h12 hu1 hu2
  omega

lemma card_induce_ne_add_one {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V // x ∈ ({x : V | x ≠ v} : Set V)} + 1 = Fintype.card V := by
  have heq : Fintype.card {x : V // x ∈ ({x : V | x ≠ v} : Set V)} =
      Fintype.card (Finset.univ.erase v : Finset V) := by
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_erase.mp hx).1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [heq, Fintype.card_coe, Finset.card_erase_add_one (Finset.mem_univ v), Finset.card_univ]

lemma card_induce2_add_two {V : Type} [Fintype V] [DecidableEq V]
    {v1 v2 : V} (h12 : v1 ≠ v2) :
    Fintype.card {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} + 2 =
      Fintype.card V := by
  have h1 := card_induce_ne_add_one v2
  have h2 := card_induce_ne_add_one (⟨v1, h12⟩ : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)})
  change Fintype.card {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} + 1 =
    Fintype.card {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} at h2
  omega

lemma card_induce2_lt {V : Type} [Fintype V] [DecidableEq V]
    {v1 v2 : V} (h12 : v1 ≠ v2) :
    Fintype.card {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} <
      Fintype.card V := by
  have h := card_induce2_add_two h12
  omega

lemma colorClassV_extend_adj {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (v : V)
    (c' : Sym2 {x : V // x ≠ v} → Fin 2) (col : V → Fin 2) (i : Fin 2)
    {x y : V} (hx : x ≠ v) (hy : y ≠ v)
    (hxy : (colorClassV G (extendColoring v c' col) i).Adj x y) :
    (colorClassV (G.induce ({z : V | z ≠ v} : Set V)) c' i).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [colorClassV_adj] at hxy ⊢
  rw [induce_adj]
  exact ⟨hxy.1, (extendColoring_ne v x y c' col hx hy).symm.trans hxy.2⟩

lemma degree_colorClassV_extendColoring_ne {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (c' : Sym2 {x : V // x ≠ v} → Fin 2) (col : V → Fin 2) (i : Fin 2)
    {z : V} (hzv : z ≠ v) :
    (colorClassV G (extendColoring v c' col) i).degree z =
      (colorClassV (G.induce ({x : V | x ≠ v} : Set V)) c' i).degree ⟨z, hzv⟩ +
        (if G.Adj v z ∧ col z = i then 1 else 0) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let S : Finset {x : V // x ∈ ({x : V | x ≠ v} : Set V)} :=
    (colorClassV (G.induce ({x : V | x ≠ v} : Set V)) c' i).neighborFinset ⟨z, hzv⟩
  let S' : Finset V := S.image Subtype.val
  have hS'card : S'.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
  have hvS' : v ∉ S' := by
    simp only [S', Finset.mem_image]
    rintro ⟨x, _, hx⟩
    exact x.2 hx
  by_cases hinc : G.Adj v z ∧ col z = i
  · rw [if_pos hinc]
    have heq : (colorClassV G (extendColoring v c' col) i).neighborFinset z = insert v S' := by
      ext w
      simp only [mem_neighborFinset, colorClassV_adj, Finset.mem_insert, S', Finset.mem_image,
        S, induce_adj]
      by_cases hwv : w = v
      · rw [hwv, extendColoring_self_right]
        constructor
        · intro _; exact Or.inl rfl
        · rintro (_ | ⟨x, _, hxv⟩)
          · exact ⟨hinc.1.symm, hinc.2⟩
          · exact False.elim (x.2 hxv)
      · rw [extendColoring_ne v z w c' col hzv hwv]
        constructor
        · intro ⟨hadj, hc⟩
          exact Or.inr ⟨⟨w, hwv⟩, ⟨hadj, hc⟩, rfl⟩
        · rintro (rfl | ⟨x, ⟨hadj, hc⟩, rfl⟩)
          · exact False.elim (hwv rfl)
          · exact ⟨hadj, hc⟩
    rw [heq, Finset.card_insert_of_notMem hvS', hS'card]
  · rw [if_neg hinc, Nat.add_zero]
    have heq : (colorClassV G (extendColoring v c' col) i).neighborFinset z = S' := by
      ext w
      simp only [mem_neighborFinset, colorClassV_adj, S', Finset.mem_image, S, induce_adj]
      by_cases hwv : w = v
      · rw [hwv, extendColoring_self_right]
        constructor
        · rintro ⟨hadj, hc⟩
          exact False.elim (hinc ⟨hadj.symm, hc⟩)
        · rintro ⟨x, _, hxv⟩
          exact False.elim (x.2 hxv)
      · rw [extendColoring_ne v z w c' col hzv hwv]
        constructor
        · intro ⟨hadj, hc⟩
          exact ⟨⟨w, hwv⟩, ⟨hadj, hc⟩, rfl⟩
        · rintro ⟨x, ⟨hadj, hc⟩, rfl⟩
          exact ⟨hadj, hc⟩
    rw [heq, hS'card]

lemma not_reachable_of_degree_zero {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {x y : V}
    (hx0 : H.degree x = 0) (hne : x ≠ y) : ¬ H.Reachable x y := by
  rintro ⟨p⟩
  have hadj := p.adj_snd (Walk.not_nil_of_ne hne)
  have hmem := (mem_neighborFinset H x _).mpr hadj
  have hcard := Finset.card_pos.mpr ⟨_, hmem⟩
  rw [SimpleGraph.card_neighborFinset_eq_degree, hx0] at hcard
  omega

lemma isAcyclic_of_sup_edge_deg_zero {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hH : H.IsAcyclic) [DecidableRel H.Adj]
    {x y : V} (hx0 : H.degree x = 0) (hne : x ≠ y) :
    (H ⊔ SimpleGraph.edge x y).IsAcyclic :=
  hH.sup_edge_of_not_reachable (not_reachable_of_degree_zero hx0 hne)

lemma not_reachable_extend_deg2_same_of_deg_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v p w1 w2 : V}
    (hpv : p ≠ v) (hw1v : w1 ≠ v) (hw2v : w2 ≠ v) (hpw1 : p ≠ w1) (hpw2 : p ≠ w2)
    (honly : ∀ z, G.Adj v z → z = p ∨ z = w1)
    (c' : Sym2 {x : V // x ≠ v} → Fin 2) (a : Fin 2)
    (hp0 : (colorClassV (G.induce ({x : V | x ≠ v} : Set V)) c' a).degree ⟨p, hpv⟩ = 0)
    (hnr : ¬ (colorClassV (G.induce ({x : V | x ≠ v} : Set V)) c' a).Reachable ⟨w1, hw1v⟩ ⟨w2, hw2v⟩) :
    ¬ (colorClassV G (extendColoring v c' (fun _ => a)) a).Reachable p w2 := by
  let H := colorClassV G (extendColoring v c' (fun _ => a)) a
  let H' := colorClassV (G.induce ({x : V | x ≠ v} : Set V)) c' a
  have hp_uniq : ∀ z : V, H.Adj p z → z = v := by
    intro z hz
    by_contra hzv
    have hadj' : H'.Adj ⟨p, hpv⟩ ⟨z, hzv⟩ :=
      colorClassV_extend_adj G v c' (fun _ => a) a hpv hzv hz
    have hmem := (mem_neighborFinset H' ⟨p, hpv⟩ ⟨z, hzv⟩).mpr hadj'
    have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree, hp0] at hpos
    omega
  have hv_pair : ∀ z : V, H.Adj v z → z = p ∨ z = w1 := fun z hz =>
    honly z (colorClassV_le G _ a hz)
  have hwalk : ∀ {x y : V} (q : H.Walk x y) (hyv : y ≠ v), p ≠ y →
      (x = p ∨ x = v → H'.Reachable ⟨w1, hw1v⟩ ⟨y, hyv⟩) ∧
      (∀ (hxv : x ≠ v) (_ : x ≠ p),
        H'.Reachable ⟨x, hxv⟩ ⟨y, hyv⟩ ∨ H'.Reachable ⟨w1, hw1v⟩ ⟨y, hyv⟩) := by
    intro x y q
    induction q with
    | nil =>
      intro hyv hpy
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        · exact False.elim (hpy rfl)
        · exact False.elim (hyv rfl)
      · intro _ _
        exact Or.inl (Reachable.refl _)
    | @cons x y z hxy _ ih =>
      intro hzv hpz
      have ih' := ih hzv hpz
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        · exact ih'.1 (Or.inr (hp_uniq y hxy))
        · rcases hv_pair y hxy with rfl | rfl
          · exact ih'.1 (Or.inl rfl)
          · rcases ih'.2 hw1v hpw1.symm with h | h <;> exact h
      · intro hxv _
        by_cases hyv : y = v
        · exact Or.inr (ih'.1 (Or.inr hyv))
        · by_cases hyp : y = p
          · exact Or.inr (ih'.1 (Or.inl hyp))
          · rcases ih'.2 hyv hyp with hyr | hwr
            · have hadj' : H'.Adj ⟨x, hxv⟩ ⟨y, hyv⟩ :=
                colorClassV_extend_adj G v c' (fun _ => a) a hxv hyv hxy
              exact Or.inl (hadj'.reachable.trans hyr)
            · exact Or.inr hwr
  rintro ⟨q⟩
  exact hnr ((hwalk q hw2v hpw2).1 (Or.inl rfl))

lemma not_reachable_extend_deg2_diff_of_deg_zero {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v p w1 w2 : V}
    (hpv : p ≠ v) (hpw1 : p ≠ w1) (hpw2 : p ≠ w2) (hvw2 : v ≠ w2)
    (honly : ∀ z, G.Adj v z → z = p ∨ z = w1)
    (c' : Sym2 {x : V // x ≠ v} → Fin 2) {a b : Fin 2} (hab : a ≠ b)
    (hp0 : (colorClassV (G.induce ({x : V | x ≠ v} : Set V)) c' b).degree ⟨p, hpv⟩ = 0) :
    ¬ (colorClassV G (extendColoring v c' (fun z => if z = p then b else a)) b).Reachable p w2 := by
  let col : V → Fin 2 := fun z => if z = p then b else a
  let H := colorClassV G (extendColoring v c' col) b
  let H' := colorClassV (G.induce ({x : V | x ≠ v} : Set V)) c' b
  have hp_uniq : ∀ z : V, H.Adj p z → z = v := by
    intro z hz
    by_contra hzv
    have hadj' : H'.Adj ⟨p, hpv⟩ ⟨z, hzv⟩ :=
      colorClassV_extend_adj G v c' col b hpv hzv hz
    have hmem := (mem_neighborFinset H' ⟨p, hpv⟩ ⟨z, hzv⟩).mpr hadj'
    have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree, hp0] at hpos
    omega
  have hv_uniq : ∀ z : V, H.Adj v z → z = p := by
    intro z hz
    rw [colorClassV_adj] at hz
    rcases honly z hz.1 with rfl | rfl
    · rfl
    · exfalso
      rw [extendColoring_self_left] at hz
      have hcolz : col z = a := by simp [col, hpw1.symm]
      exact hab (hcolz.symm.trans hz.2)
  exact not_reachable_of_unique_adj_pair hpw2.symm hvw2.symm hp_uniq hv_uniq

lemma two_step_extend_diff_diff {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v1 v2 p w1 w2 : V}
    (hpv1 : G.Adj p v1) (hpv2 : G.Adj p v2) (h12 : v1 ≠ v2)
    (hw1p : w1 ≠ p) (hv1w1 : G.Adj v1 w1)
    (hw2p : w2 ≠ p) (hv2w2 : G.Adj v2 w2)
    (hw1v2 : w1 ≠ v2) (hw2v1 : w2 ≠ v1)
    (honly1 : ∀ z, G.Adj v1 z → z = p ∨ z = w1)
    (honly2 : ∀ z, G.Adj v2 z → z = p ∨ z = w2)
    (c12 : Sym2 {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    {a1 b1 a2 b2 : Fin 2} (hdiff1 : a1 ≠ b1) (hdiff2 : a2 ≠ b2)
    (hp_a1 : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a1).degree
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ ≤ 1)
    (hw1_b1 : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 b1).degree
      ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩ ≤ 1)
    (hp_a2 : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a2).degree
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ + (if a1 = a2 then 1 else 0) ≤ 1)
    (hw2_b2 : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 b2).degree
      ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩ +
        (if w1 = w2 ∧ b1 = b2 then 1 else 0) ≤ 1) :
    HasTwoLF G := by
  let S1 : Set V := {y : V | y ≠ v2}
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1_1 : V1 := ⟨w1, hw1v2⟩
  let w2_1 : V1 := ⟨w2, hv2w2.ne.symm⟩
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = p1 ∨ z = w1_1 := by
    intro z hz
    rcases honly1 z.1 hz with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
  let col1 : V1 → Fin 2 := fun z => if z = p1 then a1 else b1
  let c1_ext := extendColoring v1_1 c12 col1
  have hG1_vp : G1.Adj v1_1 p1 := hpv1.symm
  have hG1_vw : G1.Adj v1_1 w1_1 := hv1w1
  have hc1_ext : IsLinearColoringV G1 c1_ext :=
    isLinearColoringV_extend_deg2_diff G1 (fun h => hw1p (congrArg Subtype.val h).symm)
      hG1_vp hG1_vw hG1_only1 c12 hc12 a1 b1 hdiff1 hp_a1 hw1_b1
  have hp1_a2 : (colorClassV G1 c1_ext a2).degree p1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a2
      (show p1 ≠ v1_1 from fun h => hpv1.ne (congrArg Subtype.val h))
    by_cases h12eq : a1 = a2
    · rw [if_pos h12eq] at hp_a2
      have hcond : G1.Adj v1_1 p1 ∧ col1 p1 = a2 := ⟨hG1_vp, by simp [col1, h12eq]⟩
      rw [if_pos hcond] at heq
      dsimp only [c1_ext]
      rw [heq]
      exact hp_a2
    · rw [if_neg h12eq, Nat.add_zero] at hp_a2
      have hcond : ¬ (G1.Adj v1_1 p1 ∧ col1 p1 = a2) := by simp [col1, h12eq]
      rw [if_neg hcond, Nat.add_zero] at heq
      dsimp only [c1_ext]
      rw [heq]
      exact hp_a2
  have hw2_b2' : (colorClassV G1 c1_ext b2).degree w2_1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b2
      (show w2_1 ≠ v1_1 from fun h => hw2v1 (congrArg Subtype.val h))
    have hw2p1 : w2_1 ≠ p1 := fun h => hw2p (congrArg Subtype.val h)
    by_cases hsame : w1 = w2 ∧ b1 = b2
    · rw [if_pos hsame] at hw2_b2
      have hw12 : w1_1 = w2_1 := Subtype.ext hsame.1
      have hcond : G1.Adj v1_1 w2_1 ∧ col1 w2_1 = b2 :=
        ⟨hw12 ▸ hG1_vw, by simp [col1, hw2p1, hsame.2]⟩
      rw [if_pos hcond] at heq
      dsimp only [c1_ext]
      rw [heq]
      exact hw2_b2
    · rw [if_neg hsame, Nat.add_zero] at hw2_b2
      have hcond : ¬ (G1.Adj v1_1 w2_1 ∧ col1 w2_1 = b2) := by
        rintro ⟨hadj, hcol⟩
        rcases hG1_only1 w2_1 hadj with hp_eq | hw_eq
        · exact hw2p1 hp_eq
        · have hw_val : w2 = w1 := congrArg Subtype.val hw_eq
          have hcol_val : col1 w2_1 = b1 := by simp [col1, hw2p1]
          exact hsame ⟨hw_val.symm, hcol_val.symm.trans hcol⟩
      rw [if_neg hcond, Nat.add_zero] at heq
      dsimp only [c1_ext]
      rw [heq]
      exact hw2_b2
  exact ⟨_, isLinearColoringV_extend_deg2_diff G hw2p.symm hpv2.symm hv2w2 honly2
    c1_ext hc1_ext a2 b2 hdiff2 hp1_a2 hw2_b2'⟩

end ExtensionHelpers

section UnconditionalPivotTwinC4

def starGraph {U : Type} (H : SimpleGraph U) (a b : U) : SimpleGraph (Option U) where
  Adj x y := match x, y with
    | none, some z => z = a ∨ z = b
    | some z, none => z = a ∨ z = b
    | some z1, some z2 => H.Adj z1 z2
    | none, none => False
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp at h ⊢
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h => by
    cases x
    · simp at h
    · exact H.loopless.irrefl _ h⟩

instance instDecidableRelStarGraph {U : Type} [DecidableEq U] (H : SimpleGraph U)
    [DecidableRel H.Adj] (a b : U) : DecidableRel (starGraph H a b).Adj :=
  fun x y => match x, y with
    | none, none => isFalse (by simp [starGraph])
    | none, some z => decidable_of_iff (z = a ∨ z = b) (by simp [starGraph])
    | some z, none => decidable_of_iff (z = a ∨ z = b) (by simp [starGraph])
    | some z1, some z2 => decidable_of_iff (H.Adj z1 z2) (by simp [starGraph])

@[simp] lemma starGraph_none_some {U : Type} (H : SimpleGraph U) (a b z : U) :
    (starGraph H a b).Adj none (some z) ↔ z = a ∨ z = b := Iff.rfl

@[simp] lemma starGraph_some_none {U : Type} (H : SimpleGraph U) (a b z : U) :
    (starGraph H a b).Adj (some z) none ↔ z = a ∨ z = b := Iff.rfl

@[simp] lemma starGraph_some_some {U : Type} (H : SimpleGraph U) (a b z1 z2 : U) :
    (starGraph H a b).Adj (some z1) (some z2) ↔ H.Adj z1 z2 := Iff.rfl

@[simp] lemma starGraph_none_none {U : Type} (H : SimpleGraph U) (a b : U) :
    ¬ (starGraph H a b).Adj none none := fun h => h

lemma isDegenerateV_starGraph {U : Type} [Fintype U] [DecidableEq U]
    {H : SimpleGraph U} [DecidableRel H.Adj] (a b : U)
    (hH : IsDegenerateV H 2) : IsDegenerateV (starGraph H a b) 2 := by
  intro s hs
  by_cases hn : none ∈ s
  · refine ⟨none, hn, ?_⟩
    have hsub : s.filter ((starGraph H a b).Adj none) ⊆ {some a, some b} := by
      intro x hx
      rw [Finset.mem_filter] at hx
      cases x with
      | none => exact False.elim (starGraph_none_none H a b hx.2)
      | some z =>
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases (starGraph_none_some H a b z).mp hx.2 with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · let sU : Finset U := Finset.univ.filter (fun u => some u ∈ s)
    have hsU : sU.Nonempty := by
      obtain ⟨x, hx⟩ := hs
      cases x with
      | none => exact False.elim (hn hx)
      | some u => exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hx⟩⟩
    obtain ⟨u, huU, hcard⟩ := hH sU hsU
    have hu_s : some u ∈ s := (Finset.mem_filter.mp huU).2
    refine ⟨some u, hu_s, ?_⟩
    have hle : (s.filter ((starGraph H a b).Adj (some u))).card ≤ (sU.filter (H.Adj u)).card := by
      refine Finset.card_le_card_of_injOn (fun x => x.getD u) ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
        cases x with
        | none => exact False.elim (hn hx.1)
        | some z =>
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hx.1⟩, hx.2⟩
      · intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        cases x with
        | none => exact False.elim (hn hx.1)
        | some zx =>
          cases y with
          | none => exact False.elim (hn hy.1)
          | some zy =>
            simp only [Option.getD_some] at hxy
            exact congrArg some hxy
    exact hle.trans hcard

lemma starGraph_degree_none_le {U : Type} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (a b : U) :
    (starGraph H a b).degree none ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (starGraph H a b).neighborFinset none ⊆ {some a, some b} := by
    intro x hx
    rw [mem_neighborFinset] at hx
    cases x with
    | none => exact False.elim (starGraph_none_none H a b hx)
    | some z =>
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (starGraph_none_some H a b z).mp hx with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma starGraph_degree_some_le {U : Type} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (a b z : U) :
    (starGraph H a b).degree (some z) ≤ H.degree z + if z = a ∨ z = b then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let S' : Finset (Option U) := (H.neighborFinset z).image some
  have hS' : S'.card = (H.neighborFinset z).card := Finset.card_image_of_injective _ (Option.some_injective U)
  by_cases hz : z = a ∨ z = b
  · rw [if_pos hz]
    have hsub : (starGraph H a b).neighborFinset (some z) ⊆ insert none S' := by
      intro x hx
      rw [mem_neighborFinset] at hx
      rw [Finset.mem_insert, Finset.mem_image]
      cases x with
      | none => exact Or.inl rfl
      | some w => exact Or.inr ⟨w, (mem_neighborFinset H z w).mpr hx, rfl⟩
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by rw [hS']))
  · rw [if_neg hz, Nat.add_zero]
    have hsub : (starGraph H a b).neighborFinset (some z) ⊆ S' := by
      intro x hx
      rw [mem_neighborFinset] at hx
      rw [Finset.mem_image]
      cases x with
      | none => exact False.elim (hz hx)
      | some w => exact ⟨w, (mem_neighborFinset H z w).mpr hx, rfl⟩
    exact (Finset.card_le_card hsub).trans (by rw [hS'])

lemma not_reachable_of_starGraph_acyclic {U : Type} [DecidableEq U]
    (H : SimpleGraph U) {a b : U} (hab : a ≠ b)
    (cstar : Sym2 (Option U) → Fin 2)
    (c12 : Sym2 U → Fin 2) (hc12_eq : ∀ e : Sym2 U, c12 e = cstar (Sym2.map some e))
    (i : Fin 2) (hacyc : (colorClassV (starGraph H a b) cstar i).IsAcyclic)
    (ha_col : cstar s(none, some a) = i) (hb_col : cstar s(none, some b) = i) :
    ¬ (colorClassV H c12 i).Reachable a b := by
  rintro ⟨q⟩
  let qp := q.toPath
  let hs := colorClassV (starGraph H a b) cstar i
  let f : colorClassV H c12 i →g hs :=
    { toFun := some
      map_rel' := by
        intro x y hxy
        rw [colorClassV_adj] at hxy ⊢
        refine ⟨hxy.1, ?_⟩
        rw [← hxy.2, hc12_eq]
        rfl }
  have h1 : hs.Adj none (some a) := (colorClassV_adj _ _ _ _ _).mpr ⟨Or.inl rfl, ha_col⟩
  have h2 : hs.Adj (some b) none := by
    rw [colorClassV_adj, Sym2.eq_swap]
    exact ⟨Or.inr rfl, hb_col⟩
  let p_some : hs.Walk (some a) (some b) := qp.1.map f
  let w_full : hs.Walk none none := (Walk.cons h1 p_some).concat h2
  have hnodup_p : p_some.support.Nodup := by
    dsimp only [p_some]
    rw [Walk.support_map]
    exact qp.2.support_nodup.map (Option.some_injective U)
  have hnone_p : none ∉ p_some.support := by
    intro hn
    dsimp only [p_some] at hn
    rw [Walk.support_map, List.mem_map] at hn
    rcases hn with ⟨u, _, hu⟩
    simp [f] at hu
  have hsupp_tail : w_full.support.tail.Nodup := by
    have hsup : w_full.support = none :: (p_some.support ++ [none]) := by
      simp [w_full, Walk.support_concat, Walk.support_cons]
    rw [hsup, List.tail_cons, List.nodup_append]
    refine ⟨hnodup_p, by simp, ?_⟩
    intro x hx1 x' hx2 hxx'
    simp only [List.mem_singleton] at hx2
    subst hx2
    subst hxx'
    exact hnone_p hx1
  have hedge_p : p_some.edges.Nodup := by
    have hp_path : p_some.IsPath := by
      rw [Walk.isPath_def]
      exact hnodup_p
    exact hp_path.isTrail.edges_nodup
  have hnot_e1 : s(none, some a) ∉ p_some.edges := by
    intro hm
    exact hnone_p (Walk.fst_mem_support_of_mem_edges _ hm)
  have hnot_e2 : s(some b, none) ∉ p_some.edges := by
    intro hm
    exact hnone_p (Walk.snd_mem_support_of_mem_edges _ hm)
  have he12_ne : s(none, some a) ≠ s(some b, none) := by
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h0, _⟩ | ⟨_, h0⟩
    · simp at h0
    · exact hab (Option.some.inj h0)
  have hedges_nd : w_full.edges.Nodup := by
    have he : w_full.edges = s(none, some a) :: (p_some.edges ++ [s(some b, none)]) := by
      simp [w_full, Walk.edges_concat, Walk.edges_cons]
    rw [he, List.nodup_cons, List.mem_append, List.mem_singleton, List.nodup_append]
    refine ⟨not_or.mpr ⟨hnot_e1, he12_ne⟩, hedge_p, by simp, ?_⟩
    intro e he1 e' he2 hee'
    simp only [List.mem_singleton] at he2
    subst he2 hee'
    exact hnot_e2 he1
  have hnil : w_full ≠ Walk.nil := by simp [w_full]
  have hcyc : w_full.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨hedges_nd, hnil, hsupp_tail⟩
  exact hacyc w_full hcyc

lemma colorClassV_starGraph_degree_le_sub_one {U : Type} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {a b z : U}
    (cstar : Sym2 (Option U) → Fin 2)
    (c12 : Sym2 U → Fin 2) (hc12_eq : ∀ e : Sym2 U, c12 e = cstar (Sym2.map some e))
    (i : Fin 2) (hz : z = a ∨ z = b) (hz_col : cstar s(none, some z) = i)
    (hdeg2 : (colorClassV (starGraph H a b) cstar i).degree (some z) ≤ 2) :
    (colorClassV H c12 i).degree z ≤ 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg2
  let M : Finset (Option U) := ((colorClassV H c12 i).neighborFinset z).map ⟨some, Option.some_injective U⟩
  let S : Finset (Option U) := insert none M
  have hnone_not : none ∉ M := by simp [M]
  have hsub : S ⊆ (colorClassV (starGraph H a b) cstar i).neighborFinset (some z) := by
    intro x hx
    rw [mem_neighborFinset, colorClassV_adj]
    rcases Finset.mem_insert.mp hx with rfl | hxm
    · refine ⟨hz, ?_⟩
      rw [Sym2.eq_swap]
      exact hz_col
    · simp only [M, Finset.mem_map, Function.Embedding.coeFn_mk] at hxm
      rcases hxm with ⟨u, hu, rfl⟩
      rw [mem_neighborFinset, colorClassV_adj] at hu
      refine ⟨hu.1, ?_⟩
      rw [← hu.2, hc12_eq]
      rfl
  have hScard := (Finset.card_le_card hsub).trans hdeg2
  dsimp only [S, M] at hScard
  rw [Finset.card_insert_of_notMem hnone_not, Finset.card_map] at hScard
  omega

private lemma pivot_twinC4_case_c1_ne_c2 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {p v1 v2 w1 w2 : V}
    (hp4 : G.degree p = 4)
    (hpv1 : G.Adj p v1) (hpv2 : G.Adj p v2) (h12 : v1 ≠ v2)
    (hw1p : w1 ≠ p) (hv1w1 : G.Adj v1 w1)
    (hw2p : w2 ≠ p) (hv2w2 : G.Adj v2 w2)
    (hw12 : w1 ≠ w2) (hw1v2 : w1 ≠ v2) (hw2v1 : w2 ≠ v1)
    (honly1 : ∀ z, G.Adj v1 z → z = p ∨ z = w1)
    (honly2 : ∀ z, G.Adj v2 z → z = p ∨ z = w2)
    (c12 : Sym2 {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    {c1 c2 : Fin 2} (hc12_ne : c1 ≠ c2)
    (hw1_le : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 c1).degree
      ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩ ≤ 1)
    (hw2_le : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 c2).degree
      ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩ ≤ 1)
    (hp_c2_le : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 c2).degree
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ ≤ 1) :
    HasTwoLF G := by
  let S1 : Set V := {y : V | y ≠ v2}
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1_1 : V1 := ⟨w1, hw1v2⟩
  let w2_1 : V1 := ⟨w2, hv2w2.ne.symm⟩
  let S12 : Set V1 := {x : V1 | x ≠ v1_1}
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w2_12 : V12 := ⟨w2_1, fun h => hw2v1 (congrArg Subtype.val h)⟩
  have hp_c2_le' : (colorClassV G12 c12 c2).degree p12 ≤ 1 := hp_c2_le
  have hw2_le' : (colorClassV G12 c12 c2).degree w2_12 ≤ 1 := hw2_le
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = p1 ∨ z = w1_1 := by
    intro z hz
    rcases honly1 z.1 hz with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
  have hG1_vp : G1.Adj v1_1 p1 := hpv1.symm
  have hG1_vw : G1.Adj v1_1 w1_1 := hv1w1
  let col1 : V1 → Fin 2 := fun z => if z = p1 then c2 else c1
  let c1_ext := extendColoring v1_1 c12 col1
  have hc1_ext : IsLinearColoringV G1 c1_ext :=
    isLinearColoringV_extend_deg2_diff G1 (fun h => hw1p (congrArg Subtype.val h).symm)
      hG1_vp hG1_vw hG1_only1 c12 hc12 c2 c1 hc12_ne.symm hp_c2_le hw1_le
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hG1_p1 : G1.degree p1 = 3 := by
    have h1 := degree_induce_ne_add_one G hpv2.symm
    change G1.degree p1 + 1 = G.degree p at h1
    omega
  have hw2_1_c2_le : (colorClassV G1 c1_ext c2).degree w2_1 ≤ 1 := by
    have hnw12 : ¬ G1.Adj v1_1 w2_1 := by
      intro hadj
      rcases hG1_only1 w2_1 hadj with h | h
      · exact hw2p (congrArg Subtype.val h)
      · exact hw12 (congrArg Subtype.val h).symm
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 c2
      (show w2_1 ≠ v1_1 from fun h => hw2v1 (congrArg Subtype.val h))
    change (colorClassV G1 c1_ext c2).degree w2_1 =
      (colorClassV G12 c12 c2).degree w2_12 + (if G1.Adj v1_1 w2_1 ∧ col1 w2_1 = c2 then 1 else 0) at heq
    have hcond : ¬ (G1.Adj v1_1 w2_1 ∧ col1 w2_1 = c2) := fun h => hnw12 h.1
    rw [if_neg hcond, Nat.add_zero] at heq
    rw [heq]
    exact hw2_le'
  have hp1_c2_eq : (colorClassV G1 c1_ext c2).degree p1 =
      (colorClassV G12 c12 c2).degree p12 + 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 c2
      (show p1 ≠ v1_1 from fun h => hpv1.ne (congrArg Subtype.val h))
    change (colorClassV G1 c1_ext c2).degree p1 =
      (colorClassV G12 c12 c2).degree p12 + (if G1.Adj v1_1 p1 ∧ col1 p1 = c2 then 1 else 0) at heq
    have hcond : G1.Adj v1_1 p1 ∧ col1 p1 = c2 := ⟨hG1_vp, by simp [col1]⟩
    rw [if_pos hcond] at heq
    exact heq
  have hp1_sum : (colorClassV G1 c1_ext c2).degree p1 +
      (colorClassV G1 c1_ext (opp2 c2)).degree p1 = G1.degree p1 :=
    colorClassV_degree_add G1 c1_ext p1 c2
  have hopp2_c2 : opp2 c2 = c1 := (fin2_ne_iff_eq_opp2.mp hc12_ne).symm
  by_cases hp12_eq1 : (colorClassV G12 c12 c2).degree p12 = 1
  · have hp1_c1_le : (colorClassV G1 c1_ext c1).degree p1 ≤ 1 := by
      rw [← hopp2_c2]
      omega
    exact ⟨_, isLinearColoringV_extend_deg2_diff G hw2p.symm hpv2.symm hv2w2 honly2
      c1_ext hc1_ext c1 c2 hc12_ne hp1_c1_le hw2_1_c2_le⟩
  · have hp0 : (colorClassV G12 c12 c2).degree p12 = 0 := by omega
    have hp0_in : (colorClassV (G1.induce ({x : V1 | x ≠ v1_1} : Set V1)) c12 c2).degree
        ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩ = 0 := hp0
    have hp1_c2_le : (colorClassV G1 c1_ext c2).degree p1 ≤ 1 := by omega
    have hnr : ¬ (colorClassV G1 c1_ext c2).Reachable p1 w2_1 :=
      not_reachable_extend_deg2_diff_of_deg_zero G1
        (show p1 ≠ v1_1 from fun h => hpv1.ne (congrArg Subtype.val h))
        (show p1 ≠ w1_1 from fun h => hw1p (congrArg Subtype.val h).symm)
        (show p1 ≠ w2_1 from fun h => hw2p (congrArg Subtype.val h).symm)
        (show v1_1 ≠ w2_1 from fun h => hw2v1 (congrArg Subtype.val h).symm)
        hG1_only1 c12 hc12_ne hp0_in
    exact ⟨_, isLinearColoringV_extend_deg2_same G hw2p.symm hpv2.symm hv2w2 honly2
      c1_ext hc1_ext c2 hp1_c2_le hw2_1_c2_le hnr⟩

private lemma pivot_twinC4_case_c1_eq_c2_bichrom {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {p v1 v2 w1 w2 : V}
    (hp4 : G.degree p = 4)
    (hpv1 : G.Adj p v1) (hpv2 : G.Adj p v2) (h12 : v1 ≠ v2)
    (hw1p : w1 ≠ p) (hv1w1 : G.Adj v1 w1)
    (hw2p : w2 ≠ p) (hv2w2 : G.Adj v2 w2)
    (hw12 : w1 ≠ w2) (hw1v2 : w1 ≠ v2) (hw2v1 : w2 ≠ v1)
    (honly1 : ∀ z, G.Adj v1 z → z = p ∨ z = w1)
    (honly2 : ∀ z, G.Adj v2 z → z = p ∨ z = w2)
    (c12 : Sym2 {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    (a : Fin 2)
    (hp_a1 : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ = 1)
    (hw1_le : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
      ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩ ≤ 1)
    (hw2_le : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
      ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩ ≤ 1)
    (hnr1 : ¬ (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).Reachable
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
      ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩) :
    HasTwoLF G := by
  let S1 : Set V := {y : V | y ≠ v2}
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1_1 : V1 := ⟨w1, hw1v2⟩
  let w2_1 : V1 := ⟨w2, hv2w2.ne.symm⟩
  let S12 : Set V1 := {x : V1 | x ≠ v1_1}
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w2_12 : V12 := ⟨w2_1, fun h => hw2v1 (congrArg Subtype.val h)⟩
  have hp_a1' : (colorClassV G12 c12 a).degree p12 = 1 := hp_a1
  have hw2_le' : (colorClassV G12 c12 a).degree w2_12 ≤ 1 := hw2_le
  let c1_ext := extendColoring v1_1 c12 (fun _ => a)
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = p1 ∨ z = w1_1 := by
    intro z hz
    rcases honly1 z.1 hz with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
  have hG1_vp : G1.Adj v1_1 p1 := hpv1.symm
  have hG1_vw : G1.Adj v1_1 w1_1 := hv1w1
  have hp_a1_in : (colorClassV (G1.induce ({x : V1 | x ≠ v1_1} : Set V1)) c12 a).degree
      ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩ ≤ 1 := hp_a1.le
  have hc1_ext : IsLinearColoringV G1 c1_ext :=
    isLinearColoringV_extend_deg2_same G1 (fun h => hw1p (congrArg Subtype.val h).symm)
      hG1_vp hG1_vw hG1_only1 c12 hc12 a hp_a1_in hw1_le hnr1
  have hG1_p1 : G1.degree p1 = 3 := by
    have h1 := degree_induce_ne_add_one G hpv2.symm
    change G1.degree p1 + 1 = G.degree p at h1
    omega
  have hp1_a_eq : (colorClassV G1 c1_ext a).degree p1 = 2 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 (fun _ => a) a
      (show p1 ≠ v1_1 from fun h => hpv1.ne (congrArg Subtype.val h))
    change (colorClassV G1 c1_ext a).degree p1 =
      (colorClassV G12 c12 a).degree p12 + (if G1.Adj v1_1 p1 ∧ (fun _ : V1 => a) p1 = a then 1 else 0) at heq
    have hcond : G1.Adj v1_1 p1 ∧ (fun _ : V1 => a) p1 = a := ⟨hG1_vp, rfl⟩
    rw [if_pos hcond, hp_a1'] at heq
    exact heq
  have hp1_b_le : (colorClassV G1 c1_ext (opp2 a)).degree p1 ≤ 1 := by
    have hsum := colorClassV_degree_add G1 c1_ext p1 a
    omega
  have hw2_a_le : (colorClassV G1 c1_ext a).degree w2_1 ≤ 1 := by
    have hnw12 : ¬ G1.Adj v1_1 w2_1 := by
      intro hadj
      rcases hG1_only1 w2_1 hadj with h | h
      · exact hw2p (congrArg Subtype.val h)
      · exact hw12 (congrArg Subtype.val h).symm
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 (fun _ => a) a
      (show w2_1 ≠ v1_1 from fun h => hw2v1 (congrArg Subtype.val h))
    change (colorClassV G1 c1_ext a).degree w2_1 =
      (colorClassV G12 c12 a).degree w2_12 + (if G1.Adj v1_1 w2_1 ∧ (fun _ : V1 => a) w2_1 = a then 1 else 0) at heq
    have hcond : ¬ (G1.Adj v1_1 w2_1 ∧ (fun _ : V1 => a) w2_1 = a) := fun h => hnw12 h.1
    rw [if_neg hcond, Nat.add_zero] at heq
    rw [heq]
    exact hw2_le'
  exact ⟨_, isLinearColoringV_extend_deg2_diff G hw2p.symm hpv2.symm hv2w2 honly2
    c1_ext hc1_ext (opp2 a) a (opp2_ne a) hp1_b_le hw2_a_le⟩

private lemma swap_induce2_transport {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v1 v2 : V} (h12 : v1 ≠ v2)
    (c12 : Sym2 {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12) :
    ∃ (c12' : Sym2 {x : {y : V // y ∈ ({y : V | y ≠ v1} : Set V)} // x ≠ ⟨v2, h12.symm⟩} → Fin 2),
      IsLinearColoringV
        ((G.induce ({y : V | y ≠ v1} : Set V)).induce
          ({x : {y : V // y ∈ ({y : V | y ≠ v1} : Set V)} | x ≠ ⟨v2, h12.symm⟩} : Set _)) c12' ∧
      (∀ (i : Fin 2) (z : V) (hz1 : z ≠ v1) (hz2 : z ≠ v2)
        (h1' : (⟨z, hz1⟩ : {y : V // y ∈ ({y : V | y ≠ v1} : Set V)}) ≠ ⟨v2, h12.symm⟩)
        (h2' : (⟨z, hz2⟩ : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)}) ≠ ⟨v1, h12⟩),
        (colorClassV
          ((G.induce ({y : V | y ≠ v1} : Set V)).induce
            ({x : {y : V // y ∈ ({y : V | y ≠ v1} : Set V)} | x ≠ ⟨v2, h12.symm⟩} : Set _)) c12' i).degree
          ⟨⟨z, hz1⟩, h1'⟩ =
        (colorClassV
          ((G.induce ({y : V | y ≠ v2} : Set V)).induce
            ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 i).degree
          ⟨⟨z, hz2⟩, h2'⟩) ∧
      (∀ (i : Fin 2) (a b : V) (ha1 : a ≠ v1) (ha2 : a ≠ v2) (hb1 : b ≠ v1) (hb2 : b ≠ v2)
        (ha1' : (⟨a, ha1⟩ : {y : V // y ∈ ({y : V | y ≠ v1} : Set V)}) ≠ ⟨v2, h12.symm⟩)
        (hb1' : (⟨b, hb1⟩ : {y : V // y ∈ ({y : V | y ≠ v1} : Set V)}) ≠ ⟨v2, h12.symm⟩)
        (ha2' : (⟨a, ha2⟩ : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)}) ≠ ⟨v1, h12⟩)
        (hb2' : (⟨b, hb2⟩ : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)}) ≠ ⟨v1, h12⟩),
        ((colorClassV
          ((G.induce ({y : V | y ≠ v1} : Set V)).induce
            ({x : {y : V // y ∈ ({y : V | y ≠ v1} : Set V)} | x ≠ ⟨v2, h12.symm⟩} : Set _)) c12' i).Reachable
          ⟨⟨a, ha1⟩, ha1'⟩ ⟨⟨b, hb1⟩, hb1'⟩ ↔
        (colorClassV
          ((G.induce ({y : V | y ≠ v2} : Set V)).induce
            ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 i).Reachable
          ⟨⟨a, ha2⟩, ha2'⟩ ⟨⟨b, hb2⟩, hb2'⟩)) := by
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let V12 := {x : V1 // x ≠ v1_1}
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let S1' := ({y : V | y ≠ v1} : Set V)
  let V1' := {y : V // y ∈ S1'}
  let G1' := G.induce S1'
  let v2_1' : V1' := ⟨v2, h12.symm⟩
  let V12' := {x : V1' // x ≠ v2_1'}
  let G12' := G1'.induce ({x : V1' | x ≠ v2_1'} : Set V1')
  let to12 : V12' ≃ V12 :=
    { toFun := fun ⟨⟨x, hx1⟩, hx2⟩ =>
        ⟨⟨x, fun h => hx2 (Subtype.ext h)⟩, fun h => hx1 (congrArg Subtype.val h)⟩
      invFun := fun ⟨⟨x, hx2⟩, hx1⟩ =>
        ⟨⟨x, fun h => hx1 (Subtype.ext h)⟩, fun h => hx2 (congrArg Subtype.val h)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let c12' : Sym2 V12' → Fin 2 := fun e => c12 (Sym2.map to12 e)
  have hadj_iff : ∀ (i : Fin 2) (x y : V12'),
      (colorClassV G12' c12' i).Adj x y ↔ (colorClassV G12 c12 i).Adj (to12 x) (to12 y) := by
    intro i x y
    rw [colorClassV_adj, colorClassV_adj]
    rfl
  have hadj_sym_iff : ∀ (i : Fin 2) (x : V12') (y : V12),
      (colorClassV G12' c12' i).Adj x (to12.symm y) ↔ (colorClassV G12 c12 i).Adj (to12 x) y := by
    intro i x y
    rw [hadj_iff i x (to12.symm y), Equiv.apply_symm_apply]
  have hc12' : IsLinearColoringV G12' c12' := by
    rw [isLinearColoringV_iff_degree]
    have hc12d := (isLinearColoringV_iff_degree G12 c12).mp hc12
    intro i
    refine ⟨?_, ?_⟩
    · refine isAcyclic_of_inj_hom (fun x => to12 x) to12.injective
        (fun x y h => (hadj_iff i x y).mp h) (hc12d i).1
    · intro z
      have hle : (colorClassV G12' c12' i).degree z ≤ (colorClassV G12 c12 i).degree (to12 z) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn (fun u => to12 u) ?_ ?_
        · intro u hu
          rw [Finset.mem_coe, mem_neighborFinset] at hu ⊢
          exact (hadj_iff i z u).mp hu
        · intro _ _ _ _ h; exact to12.injective h
      exact hle.trans ((hc12d i).2 (to12 z))
  refine ⟨c12', hc12', ?_, ?_⟩
  · intro i z hz1 hz2 _ _
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => to12 u) ?_ ?_ ?_
    · intro u hu
      rw [mem_neighborFinset] at hu ⊢
      exact (hadj_iff i _ u).mp hu
    · intro _ _ _ _ h; exact to12.injective h
    · intro b hb
      rw [mem_neighborFinset] at hb
      refine ⟨to12.symm b, ?_, Equiv.apply_symm_apply to12 b⟩
      rw [mem_neighborFinset]
      exact (hadj_sym_iff i _ b).mpr hb
  · intro i a b ha1 ha2 hb1 hb2 _ _ _ _
    constructor
    · rintro ⟨p⟩
      let f : colorClassV G12' c12' i →g colorClassV G12 c12 i :=
        { toFun := to12
          map_rel' := fun h => (hadj_iff i _ _).mp h }
      exact (p.map f).reachable
    · rintro ⟨p⟩
      let g : colorClassV G12 c12 i →g colorClassV G12' c12' i :=
        { toFun := to12.symm
          map_rel' := by
            intro x y h
            rw [hadj_iff i (to12.symm x) (to12.symm y), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact h }
      exact (p.map g).reachable

theorem pivot_twinC4_unconditional {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p v1 v2 w1 w2 : V}
    (hp4 : G.degree p = 4) (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hpv2 : G.Adj p v2) (h12 : v1 ≠ v2)
    (hw1p : w1 ≠ p) (hv1w1 : G.Adj v1 w1)
    (hw2p : w2 ≠ p) (hv2w2 : G.Adj v2 w2) :
    w1 = w2 := by
  by_contra hw12
  obtain ⟨a1, b1, hab1, ha1, hb1, honly1⟩ := exists_pair_of_degree_eq_two G hv1
  have honly_v1 : ∀ z, G.Adj v1 z → z = p ∨ z = w1 := by
    intro z hz
    rcases (honly1 p).mp hpv1.symm with rfl | rfl <;> rcases (honly1 w1).mp hv1w1 with rfl | rfl
    · exact False.elim (hw1p rfl)
    · exact (honly1 z).mp hz
    · exact ((honly1 z).mp hz).symm
    · exact False.elim (hw1p rfl)
  obtain ⟨a2, b2, hab2, ha2, hb2, honly2⟩ := exists_pair_of_degree_eq_two G hv2
  have honly_v2 : ∀ z, G.Adj v2 z → z = p ∨ z = w2 := by
    intro z hz
    rcases (honly2 p).mp hpv2.symm with rfl | rfl <;> rcases (honly2 w2).mp hv2w2 with rfl | rfl
    · exact False.elim (hw2p rfl)
    · exact (honly2 z).mp hz
    · exact ((honly2 z).mp hz).symm
    · exact False.elim (hw2p rfl)
  have hn12 : ¬ G.Adj v1 v2 := by
    intro hadj
    have h4 := (deg2_nbrs_deg4 hmin hv1 hpv1.symm hadj (fun h => hpv2.ne h)).2
    omega
  have hw1v2 : w1 ≠ v2 := fun h => hn12 (h ▸ hv1w1)
  have hw2v1 : w2 ≠ v1 := fun h => hn12 (h ▸ hv2w2.symm)
  let S1 : Set V := {y : V | y ≠ v2}
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1_1 : V1 := ⟨w1, hw1v2⟩
  let w2_1 : V1 := ⟨w2, hv2w2.ne.symm⟩
  let S12 : Set V1 := {x : V1 | x ≠ v1_1}
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w1_12 : V12 := ⟨w1_1, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
  let w2_12 : V12 := ⟨w2_1, fun h => hw2v1 (congrArg Subtype.val h)⟩
  have hw12_12 : w1_12 ≠ w2_12 := fun h => hw12 (congrArg Subtype.val (congrArg Subtype.val h))
  let Gstar := starGraph G12 w1_12 w2_12
  let _ : DecidableRel Gstar.Adj := instDecidableRelStarGraph G12 w1_12 w2_12
  have hcard_lt : Fintype.card (Option V12) < Fintype.card V := by
    have hc := card_induce2_add_two h12
    rw [Fintype.card_option]
    change Fintype.card {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} + 1 < Fintype.card V
    omega
  have hdeg_G12 : IsDegenerateV G12 2 :=
    isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12
  have hdeg_star : IsDegenerateV Gstar 2 := isDegenerateV_starGraph w1_12 w2_12 hdeg_G12
  have hmax_star : Gstar.maxDegree ≤ 4 := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x => ?_
    cases x with
    | none => exact (starGraph_degree_none_le G12 w1_12 w2_12).trans (by decide)
    | some z =>
      have hle := starGraph_degree_some_le G12 w1_12 w2_12 z
      by_cases hzw1 : z = w1_12
      · subst hzw1
        have h1 : G12.degree w1_12 + 1 = G1.degree w1_1 :=
          degree_induce_ne_add_one G1 (show G1.Adj v1_1 w1_1 from hv1w1)
        have h2 : G1.degree w1_1 ≤ G.degree w1 := degree_induce_le G S1 w1_1
        have h3 : G.degree w1 ≤ 4 := (G.degree_le_maxDegree w1).trans hmin.2.1
        rw [if_pos (Or.inl rfl)] at hle
        change Gstar.degree (some w1_12) ≤ G12.degree w1_12 + 1 at hle
        omega
      · by_cases hzw2 : z = w2_12
        · subst hzw2
          have h1 : G12.degree w2_12 ≤ G1.degree w2_1 := degree_induce_le G1 S12 w2_12
          have h2 : G1.degree w2_1 + 1 = G.degree w2 := degree_induce_ne_add_one G hv2w2
          have h3 : G.degree w2 ≤ 4 := (G.degree_le_maxDegree w2).trans hmin.2.1
          rw [if_pos (Or.inr rfl)] at hle
          change Gstar.degree (some w2_12) ≤ G12.degree w2_12 + 1 at hle
          omega
        · have hz_nor : ¬ (z = w1_12 ∨ z = w2_12) := not_or.mpr ⟨hzw1, hzw2⟩
          rw [if_neg hz_nor, Nat.add_zero] at hle
          have h1 : G12.degree z ≤ G1.degree z.1 := degree_induce_le G1 S12 z
          have h2 : G1.degree z.1 ≤ G.degree z.1.1 := degree_induce_le G S1 z.1
          have h3 : G.degree z.1.1 ≤ 4 := (G.degree_le_maxDegree z.1.1).trans hmin.2.1
          change Gstar.degree (some z) ≤ G12.degree z at hle
          omega
  obtain ⟨cstar, hcstar⟩ := hmin.2.2.2 (Option V12) Gstar hcard_lt hdeg_star hmax_star
  let c12 : Sym2 V12 → Fin 2 := fun e => cstar (Sym2.map some e)
  have hc12_eq : ∀ e : Sym2 V12, c12 e = cstar (Sym2.map some e) := fun _ => rfl
  have hc12 : IsLinearColoringV G12 c12 := by
    rw [isLinearColoringV_iff_degree]
    have hcstar_d := (isLinearColoringV_iff_degree Gstar cstar).mp hcstar
    intro i
    refine ⟨?_, ?_⟩
    · refine isAcyclic_of_inj_hom some (Option.some_injective V12) (fun x y hxy => by
        rw [colorClassV_adj] at hxy ⊢
        exact ⟨hxy.1, hxy.2⟩) (hcstar_d i).1
    · intro z
      have hz_le : (colorClassV G12 c12 i).degree z ≤
          (colorClassV (starGraph G12 w1_12 w2_12) cstar i).degree (some z) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn some ?_ ?_
        · intro u hu
          rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hu ⊢
          exact ⟨hu.1, hu.2⟩
        · intro _ _ _ _ h
          exact Option.some.inj h
      exact hz_le.trans ((hcstar_d i).2 (some z))
  have hcstar_d := (isLinearColoringV_iff_degree Gstar cstar).mp hcstar
  let c1 : Fin 2 := cstar s(none, some w1_12)
  let c2 : Fin 2 := cstar s(none, some w2_12)
  have hw1_le : (colorClassV G12 c12 c1).degree w1_12 ≤ 1 :=
    colorClassV_starGraph_degree_le_sub_one G12 cstar c12 hc12_eq c1 (Or.inl rfl) rfl ((hcstar_d c1).2 (some w1_12))
  have hw2_le : (colorClassV G12 c12 c2).degree w2_12 ≤ 1 :=
    colorClassV_starGraph_degree_le_sub_one G12 cstar c12 hc12_eq c2 (Or.inr rfl) rfl ((hcstar_d c2).2 (some w2_12))
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  by_cases hc_eq : c1 = c2
  · have hw2_le' : (colorClassV G12 c12 c1).degree w2_12 ≤ 1 := hc_eq ▸ hw2_le
    have hnr_w : ¬ (colorClassV G12 c12 c1).Reachable w1_12 w2_12 :=
      not_reachable_of_starGraph_acyclic G12 hw12_12 cstar c12 hc12_eq c1 (hcstar_d c1).1 rfl hc_eq.symm
    let b := opp2 c1
    have hp_sum := colorClassV_degree_add G12 c12 p12 c1
    by_cases hp_2 : (colorClassV G12 c12 c1).degree p12 = 2
    · have hp_b0 : (colorClassV G12 c12 b).degree p12 = 0 := by
        dsimp only [b]
        omega
      exact hmin.2.2.1 (two_step_extend_diff_diff hpv1 hpv2 h12 hw1p hv1w1 hw2p hv2w2 hw1v2 hw2v1
        honly_v1 honly_v2 c12 hc12 (a1 := b) (b1 := c1) (a2 := b) (b2 := c1)
        (opp2_ne c1) (opp2_ne c1)
        (by change (colorClassV G12 c12 b).degree p12 ≤ 1; omega)
        hw1_le
        (by rw [if_pos rfl]; change (colorClassV G12 c12 b).degree p12 + 1 ≤ 1; omega)
        (by rw [if_neg (fun h => hw12 h.1), Nat.add_zero]; exact hw2_le'))
    · by_cases hp_0 : (colorClassV G12 c12 c1).degree p12 = 0
      · have hnr_p1 : ¬ (colorClassV G12 c12 c1).Reachable p12 w1_12 :=
          not_reachable_of_degree_zero hp_0 (fun h => hw1p (congrArg Subtype.val (congrArg Subtype.val h)).symm)
        let c1_ext := extendColoring v1_1 c12 (fun _ => c1)
        have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = p1 ∨ z = w1_1 := by
          intro z hz
          rcases honly_v1 z.1 hz with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
        have hG1_vp : G1.Adj v1_1 p1 := hpv1.symm
        have hG1_vw : G1.Adj v1_1 w1_1 := hv1w1
        have hc1_ext : IsLinearColoringV G1 c1_ext :=
          isLinearColoringV_extend_deg2_same G1 (fun h => hw1p (congrArg Subtype.val h).symm)
            hG1_vp hG1_vw hG1_only1 c12 hc12 c1
            (by change (colorClassV G12 c12 c1).degree p12 ≤ 1; omega)
            hw1_le hnr_p1
        have hp1_le : (colorClassV G1 c1_ext c1).degree p1 ≤ 1 := by
          have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 (fun _ => c1) c1
            (show p1 ≠ v1_1 from fun h => hpv1.ne (congrArg Subtype.val h))
          change (colorClassV G1 c1_ext c1).degree p1 =
            (colorClassV G12 c12 c1).degree p12 + (if G1.Adj v1_1 p1 ∧ (fun _ : V1 => c1) p1 = c1 then 1 else 0) at heq
          have hcond : G1.Adj v1_1 p1 ∧ (fun _ : V1 => c1) p1 = c1 := ⟨hG1_vp, rfl⟩
          rw [if_pos hcond, hp_0] at heq
          omega
        have hw2_1_le : (colorClassV G1 c1_ext c1).degree w2_1 ≤ 1 := by
          have hnw12 : ¬ G1.Adj v1_1 w2_1 := by
            intro hadj
            rcases hG1_only1 w2_1 hadj with h | h
            · exact hw2p (congrArg Subtype.val h)
            · exact hw12 (congrArg Subtype.val h).symm
          have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 (fun _ => c1) c1
            (show w2_1 ≠ v1_1 from fun h => hw2v1 (congrArg Subtype.val h))
          change (colorClassV G1 c1_ext c1).degree w2_1 =
            (colorClassV G12 c12 c1).degree w2_12 + (if G1.Adj v1_1 w2_1 ∧ (fun _ : V1 => c1) w2_1 = c1 then 1 else 0) at heq
          have hcond : ¬ (G1.Adj v1_1 w2_1 ∧ (fun _ : V1 => c1) w2_1 = c1) := fun h => hnw12 h.1
          rw [if_neg hcond, Nat.add_zero] at heq
          rw [heq]
          exact hw2_le'
        have hnr_p2 : ¬ (colorClassV G1 c1_ext c1).Reachable p1 w2_1 :=
          not_reachable_extend_deg2_same_of_deg_zero G1
            (show p1 ≠ v1_1 from fun h => hpv1.ne (congrArg Subtype.val h))
            (show w1_1 ≠ v1_1 from fun h => hv1w1.ne (congrArg Subtype.val h).symm)
            (show w2_1 ≠ v1_1 from fun h => hw2v1 (congrArg Subtype.val h))
            (show p1 ≠ w1_1 from fun h => hw1p (congrArg Subtype.val h).symm)
            (show p1 ≠ w2_1 from fun h => hw2p (congrArg Subtype.val h).symm)
            hG1_only1 c12 c1 hp_0 hnr_w
        exact hmin.2.2.1 ⟨_, isLinearColoringV_extend_deg2_same G hw2p.symm hpv2.symm hv2w2 honly_v2
          c1_ext hc1_ext c1 hp1_le hw2_1_le hnr_p2⟩
      · have hp_1 : (colorClassV G12 c12 c1).degree p12 = 1 := by omega
        by_cases hreach1 : (colorClassV G12 c12 c1).Reachable p12 w1_12
        · have hnr2 : ¬ (colorClassV G12 c12 c1).Reachable p12 w2_12 := by
            intro hreach2
            exact hnr_w (hreach1.symm.trans hreach2)
          obtain ⟨c12', hc12', hdeg_map, hreach_map⟩ := swap_induce2_transport h12 c12 hc12
          have hnr2' : ¬ (colorClassV
              ((G.induce ({y : V | y ≠ v1} : Set V)).induce
                ({x : {y : V // y ∈ ({y : V | y ≠ v1} : Set V)} | x ≠ ⟨v2, h12.symm⟩} : Set _))
              c12' c1).Reachable
              ⟨⟨p, hpv1.ne⟩, fun h => hpv2.ne (congrArg Subtype.val h)⟩
              ⟨⟨w2, hw2v1⟩, fun h => hv2w2.ne (congrArg Subtype.val h).symm⟩ := by
            rw [hreach_map]
            exact hnr2
          exact hmin.2.2.1 (pivot_twinC4_case_c1_eq_c2_bichrom hp4 hpv2 hpv1 h12.symm
            hw2p hv2w2 hw1p hv1w1 (Ne.symm hw12) hw2v1 hw1v2 honly_v2 honly_v1 c12' hc12' c1
            (by rw [hdeg_map]; exact hp_1) (by rw [hdeg_map]; exact hw2_le')
            (by rw [hdeg_map]; exact hw1_le) hnr2')
        · exact hmin.2.2.1 (pivot_twinC4_case_c1_eq_c2_bichrom hp4 hpv1 hpv2 h12
            hw1p hv1w1 hw2p hv2w2 hw12 hw1v2 hw2v1 honly_v1 honly_v2 c12 hc12 c1
            hp_1 hw1_le hw2_le' hreach1)
  · have hp_sum := colorClassV_degree_add G12 c12 p12 c2
    have hopp : opp2 c2 = c1 := (fin2_ne_iff_eq_opp2.mp hc_eq).symm
    by_cases hp_c2_le : (colorClassV G12 c12 c2).degree p12 ≤ 1
    · exact hmin.2.2.1 (pivot_twinC4_case_c1_ne_c2 hp4 hpv1 hpv2 h12 hw1p hv1w1 hw2p hv2w2
        hw12 hw1v2 hw2v1 honly_v1 honly_v2 c12 hc12 hc_eq hw1_le hw2_le hp_c2_le)
    · have hp_c1_le : (colorClassV G12 c12 c1).degree p12 ≤ 1 := by
        rw [← hopp]
        omega
      obtain ⟨c12', hc12', hdeg_map, _⟩ := swap_induce2_transport h12 c12 hc12
      exact hmin.2.2.1 (pivot_twinC4_case_c1_ne_c2 hp4 hpv2 hpv1 h12.symm hw2p hv2w2 hw1p hv1w1
        (Ne.symm hw12) hw2v1 hw1v2 honly_v2 honly_v1 c12' hc12' (Ne.symm hc_eq)
        (by rw [hdeg_map]; exact hw2_le) (by rw [hdeg_map]; exact hw1_le)
        (by rw [hdeg_map]; exact hp_c1_le))

end UnconditionalPivotTwinC4

section TwinC4StructureAndReduction

private lemma contra_opposite_two_in_G12 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (_hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (c12 : Sym2 {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    (a : Fin 2)
    (hp_a2 : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ = 2)
    (hw_a0 : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
      ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ = 0) :
    False := by
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let S12 := ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have hp_a2' : (colorClassV G12 c12 a).degree p12 = 2 := hp_a2
  have hw_a0' : (colorClassV G12 c12 a).degree w12 = 0 := hw_a0
  have honly1 : ∀ z, G.Adj v1 z → z = p ∨ z = w := by
    obtain ⟨_, _, _, _, _, ho1⟩ := exists_pair_of_degree_eq_two G hv1
    intro z hz
    rcases (ho1 p).mp hpv1.symm with rfl | rfl <;> rcases (ho1 w).mp hwv1.symm with rfl | rfl
    · exact False.elim (hpw rfl)
    · exact (ho1 z).mp hz
    · exact ((ho1 z).mp hz).symm
    · exact False.elim (hpw rfl)
  have honly2 : ∀ z, G.Adj v2 z → z = p ∨ z = w := by
    obtain ⟨_, _, _, _, _, ho2⟩ := exists_pair_of_degree_eq_two G hv2
    intro z hz
    rcases (ho2 p).mp hpv2.symm with rfl | rfl <;> rcases (ho2 w).mp hwv2.symm with rfl | rfl
    · exact False.elim (hpw rfl)
    · exact (ho2 z).mp hz
    · exact ((ho2 z).mp hz).symm
    · exact False.elim (hpw rfl)
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hp_sum := colorClassV_degree_add G12 c12 p12 a
  let b := opp2 a
  have hp_b0 : (colorClassV G12 c12 b).degree p12 = 0 := by
    dsimp only [b]
    omega
  exact hmin.2.2.1 (two_step_extend_diff_diff hpv1 hpv2 h12 hpw.symm hwv1.symm hpw.symm hwv2.symm
    hwv2.ne hwv1.ne honly1 honly2 c12 hc12 (a1 := b) (b1 := a) (a2 := b) (b2 := a)
    (opp2_ne a) (opp2_ne a)
    (by change (colorClassV G12 c12 b).degree p12 ≤ 1; omega)
    (by change (colorClassV G12 c12 a).degree w12 ≤ 1; omega)
    (by rw [if_pos rfl]; change (colorClassV G12 c12 b).degree p12 + 1 ≤ 1; omega)
    (by rw [if_pos ⟨rfl, rfl⟩]; change (colorClassV G12 c12 a).degree w12 + 1 ≤ 1; omega))

private lemma contra_two_and_bichrom_in_G12 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (c12 : Sym2 {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    (a : Fin 2)
    (hp_a2 : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ = 2)
    (hw_b1 : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 (opp2 a)).degree
      ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ = 1) :
    False := by
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let S12 : Set V1 := {x : V1 | x ≠ v1_1}
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have honly1 : ∀ z, G.Adj v1 z → z = p ∨ z = w := by
    obtain ⟨_, _, _, _, _, ho1⟩ := exists_pair_of_degree_eq_two G hv1
    intro z hz
    rcases (ho1 p).mp hpv1.symm with rfl | rfl <;> rcases (ho1 w).mp hwv1.symm with rfl | rfl
    · exact False.elim (hpw rfl)
    · exact (ho1 z).mp hz
    · exact ((ho1 z).mp hz).symm
    · exact False.elim (hpw rfl)
  have honly2 : ∀ z, G.Adj v2 z → z = p ∨ z = w := by
    obtain ⟨_, _, _, _, _, ho2⟩ := exists_pair_of_degree_eq_two G hv2
    intro z hz
    rcases (ho2 p).mp hpv2.symm with rfl | rfl <;> rcases (ho2 w).mp hwv2.symm with rfl | rfl
    · exact False.elim (hpw rfl)
    · exact (ho2 z).mp hz
    · exact ((ho2 z).mp hz).symm
    · exact False.elim (hpw rfl)
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = p1 ∨ z = w1 := by
    intro z hz
    rcases honly1 z.1 hz with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
  have hp_a2' : (colorClassV G12 c12 a).degree p12 = 2 := hp_a2
  have hw_b1' : (colorClassV G12 c12 (opp2 a)).degree w12 = 1 := hw_b1
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  let b := opp2 a
  have hp_sum := colorClassV_degree_add G12 c12 p12 a
  have hw_sum := colorClassV_degree_add G12 c12 w12 a
  have hp_b0 : (colorClassV G12 c12 b).degree p12 = 0 := by
    dsimp only [b]
    omega
  have hw_a1 : (colorClassV G12 c12 a).degree w12 = 1 := by
    have hw_b1'' : (colorClassV G12 c12 b).degree w12 = 1 := hw_b1'
    omega
  have hG1_vp : G1.Adj v1_1 p1 := hpv1.symm
  have hG1_vw : G1.Adj v1_1 w1 := hwv1.symm
  let col1 : V1 → Fin 2 := fun z => if z = p1 then b else a
  let c1_ext := extendColoring v1_1 c12 col1
  have hc1_ext : IsLinearColoringV G1 c1_ext :=
    isLinearColoringV_extend_deg2_diff G1 (fun h => hpw.symm (congrArg Subtype.val h).symm)
      hG1_vp hG1_vw hG1_only1 c12 hc12 b a (opp2_ne a)
      (by change (colorClassV G12 c12 b).degree p12 ≤ 1; omega)
      (by change (colorClassV G12 c12 a).degree w12 ≤ 1; omega)
  have hp1_b : (colorClassV G1 c1_ext b).degree p1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b
      (show p1 ≠ v1_1 from fun h => hpv1.ne (congrArg Subtype.val h))
    change (colorClassV G1 c1_ext b).degree p1 =
      (colorClassV G12 c12 b).degree p12 + (if G1.Adj v1_1 p1 ∧ col1 p1 = b then 1 else 0) at heq
    have hcond : G1.Adj v1_1 p1 ∧ col1 p1 = b := ⟨hG1_vp, by simp [col1]⟩
    rw [if_pos hcond, hp_b0] at heq
    omega
  have hw1_b : (colorClassV G1 c1_ext b).degree w1 ≤ 1 := by
    have hw1p1 : w1 ≠ p1 := fun h => hpw (congrArg Subtype.val h).symm
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b
      (show w1 ≠ v1_1 from fun h => hwv1.ne (congrArg Subtype.val h))
    change (colorClassV G1 c1_ext b).degree w1 =
      (colorClassV G12 c12 b).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = b then 1 else 0) at heq
    have hcond : ¬ (G1.Adj v1_1 w1 ∧ col1 w1 = b) := by
      rintro ⟨_, hc⟩
      have hcw : col1 w1 = a := by simp [col1, hw1p1]
      exact (opp2_ne a).symm (hcw.symm.trans hc)
    rw [if_neg hcond, Nat.add_zero] at heq
    rw [heq]
    exact le_of_eq hw_b1'
  have hnr : ¬ (colorClassV G1 c1_ext b).Reachable p1 w1 :=
    not_reachable_extend_deg2_diff_of_deg_zero G1
      (show p1 ≠ v1_1 from fun h => hpv1.ne (congrArg Subtype.val h))
      (show p1 ≠ w1 from fun h => hpw (congrArg Subtype.val h))
      (show p1 ≠ w1 from fun h => hpw (congrArg Subtype.val h))
      (show v1_1 ≠ w1 from fun h => hwv1.ne (congrArg Subtype.val h).symm)
      hG1_only1 c12 (opp2_ne a).symm hp_b0
  exact hmin.2.2.1 ⟨_, isLinearColoringV_extend_deg2_same G hpw hpv2.symm hwv2.symm honly2
    c1_ext hc1_ext b hp1_b hw1_b hnr⟩

theorem twinC4_forced_same_mono {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (c12 : Sym2 {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12) :
    ∃ a : Fin 2,
      (colorClassV
        ((G.induce ({y : V | y ≠ v2} : Set V)).induce
          ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
        ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ = 2 ∧
      (colorClassV
        ((G.induce ({y : V | y ≠ v2} : Set V)).induce
          ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
        ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ = 2 := by
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let S12 : Set V1 := {x : V1 | x ≠ v1_1}
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hp_sum := sum_colorClass_degrees G12 c12 p12
  have hw_sum := sum_colorClass_degrees G12 c12 w12
  have hopp0 : opp2 (0 : Fin 2) = 1 := rfl
  have hopp1 : opp2 (1 : Fin 2) = 0 := rfl
  by_cases hp0_2 : (colorClassV G12 c12 0).degree p12 = 2
  · by_cases hw0_2 : (colorClassV G12 c12 0).degree w12 = 2
    · exact ⟨0, hp0_2, hw0_2⟩
    · exfalso
      by_cases hw0_0 : (colorClassV G12 c12 0).degree w12 = 0
      · exact contra_opposite_two_in_G12 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12 0 hp0_2 hw0_0
      · have hw1_1 : (colorClassV G12 c12 (opp2 0)).degree w12 = 1 := by rw [hopp0]; omega
        exact contra_two_and_bichrom_in_G12 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12 0 hp0_2 hw1_1
  · by_cases hp0_0 : (colorClassV G12 c12 0).degree p12 = 0
    · have hp1_2 : (colorClassV G12 c12 1).degree p12 = 2 := by omega
      by_cases hw1_2 : (colorClassV G12 c12 1).degree w12 = 2
      · exact ⟨1, hp1_2, hw1_2⟩
      · exfalso
        by_cases hw1_0 : (colorClassV G12 c12 1).degree w12 = 0
        · exact contra_opposite_two_in_G12 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12 1 hp1_2 hw1_0
        · have hw0_1 : (colorClassV G12 c12 (opp2 1)).degree w12 = 1 := by rw [hopp1]; omega
          exact contra_two_and_bichrom_in_G12 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12 1 hp1_2 hw0_1
    · exfalso
      have hp0_1 : (colorClassV G12 c12 0).degree p12 = 1 := by omega
      have hp1_1 : (colorClassV G12 c12 1).degree p12 = 1 := by omega
      by_cases hw0_2 : (colorClassV G12 c12 0).degree w12 = 2
      · exact contra_two_and_bichrom_in_G12 hmin hw4 hp4 hv1 hv2 hwv1 hpv1 hwv2 hpv2 h12 hpw.symm c12 hc12 0
          hw0_2 (by rw [hopp0]; exact hp1_1)
      · by_cases hw0_0 : (colorClassV G12 c12 0).degree w12 = 0
        · have hw1_2 : (colorClassV G12 c12 1).degree w12 = 2 := by omega
          exact contra_two_and_bichrom_in_G12 hmin hw4 hp4 hv1 hv2 hwv1 hpv1 hwv2 hpv2 h12 hpw.symm c12 hc12 1
            hw1_2 (by rw [hopp1]; exact hp0_1)
        · have hw0_1 : (colorClassV G12 c12 0).degree w12 = 1 := by omega
          have hw1_1 : (colorClassV G12 c12 1).degree w12 = 1 := by omega
          have honly1 : ∀ z, G.Adj v1 z → z = p ∨ z = w := by
            obtain ⟨_, _, _, _, _, ho1⟩ := exists_pair_of_degree_eq_two G hv1
            intro z hz
            rcases (ho1 p).mp hpv1.symm with rfl | rfl <;> rcases (ho1 w).mp hwv1.symm with rfl | rfl
            · exact False.elim (hpw rfl)
            · exact (ho1 z).mp hz
            · exact ((ho1 z).mp hz).symm
            · exact False.elim (hpw rfl)
          have honly2 : ∀ z, G.Adj v2 z → z = p ∨ z = w := by
            obtain ⟨_, _, _, _, _, ho2⟩ := exists_pair_of_degree_eq_two G hv2
            intro z hz
            rcases (ho2 p).mp hpv2.symm with rfl | rfl <;> rcases (ho2 w).mp hwv2.symm with rfl | rfl
            · exact False.elim (hpw rfl)
            · exact (ho2 z).mp hz
            · exact ((ho2 z).mp hz).symm
            · exact False.elim (hpw rfl)
          exact hmin.2.2.1 (two_step_extend_diff_diff hpv1 hpv2 h12 hpw.symm hwv1.symm hpw.symm hwv2.symm
            hwv2.ne hwv1.ne honly1 honly2 c12 hc12 (a1 := 0) (b1 := 1) (a2 := 1) (b2 := 0)
            (by decide) (by decide)
            (by change (colorClassV G12 c12 0).degree p12 ≤ 1; omega)
            (by change (colorClassV G12 c12 1).degree w12 ≤ 1; omega)
            (by rw [if_neg (by decide : (0 : Fin 2) ≠ 1), Nat.add_zero]
                change (colorClassV G12 c12 1).degree p12 ≤ 1; omega)
            (by rw [if_neg (fun h => absurd h.2 (by decide : (1 : Fin 2) ≠ 0)), Nat.add_zero]
                change (colorClassV G12 c12 0).degree w12 ≤ 1; omega))

theorem pivot_twinC4_nonadj {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ¬ G.Adj p w := by
  intro hadj_pw
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let S12 := ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have h12_pw : G12.Adj p12 w12 := hadj_pw
  let Gdel := G12.deleteEdges {s(p12, w12)}
  let _ : DecidableRel Gdel.Adj := fun x y =>
    decidable_of_iff (G12.Adj x y ∧ s(x, y) ≠ s(p12, w12))
      (by simp only [Gdel, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff])
  have hcard_lt : Fintype.card V12 < Fintype.card V := card_induce2_lt h12
  have hdeg_del : IsDegenerateV Gdel 2 :=
    isDegenerateV_le (SimpleGraph.deleteEdges_le _)
      (isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12)
  have hmax_del : Gdel.maxDegree ≤ 4 := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun z => ?_
    exact (degree_le_of_le (SimpleGraph.deleteEdges_le _) z).trans
      ((degree_induce_le G1 S12 z).trans ((degree_induce_le G S1 z.1).trans
        ((G.degree_le_maxDegree z.1.1).trans hmin.2.1)))
  obtain ⟨cdel, hcdel⟩ := hmin.2.2.2 V12 Gdel hcard_lt hdeg_del hmax_del
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hdel_le : ∀ {x y : V12}, G12.Adj x y → G12.degree x = 2 → s(x, y) = s(p12, w12) →
      Gdel.degree x ≤ 1 := by
    intro x y hxy hdx heq
    have hsub : Gdel.neighborFinset x ⊆ (G12.neighborFinset x).erase y := by
      intro z hz
      rw [mem_neighborFinset] at hz
      have hdz : G12.Adj x z ∧ s(x, z) ∉ ({s(p12, w12)} : Set (Sym2 V12)) :=
        SimpleGraph.deleteEdges_adj.mp hz
      refine Finset.mem_erase.mpr ⟨?_, (mem_neighborFinset _ _ _).mpr hdz.1⟩
      rintro rfl
      exact hdz.2 (Set.mem_singleton_iff.mpr heq)
    have hy_in : y ∈ G12.neighborFinset x := (mem_neighborFinset _ _ _).mpr hxy
    have hlt := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hy_in)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree, hdx] at hlt
    omega
  have hdel_p : Gdel.degree p12 ≤ 1 := hdel_le h12_pw hdeg_p12 rfl
  have hdel_w : Gdel.degree w12 ≤ 1 := hdel_le h12_pw.symm hdeg_w12 Sym2.eq_swap
  have hsum_p := sum_colorClass_degrees Gdel cdel p12
  have hex_bp : ∃ bp : Fin 2, (colorClassV Gdel cdel bp).degree p12 = 0 := by
    by_cases h0 : (colorClassV Gdel cdel 0).degree p12 = 0
    · exact ⟨0, h0⟩
    · exact ⟨1, by omega⟩
  obtain ⟨bp, hbp0⟩ := hex_bp
  let c12 : Sym2 V12 → Fin 2 := fun e => if e = s(p12, w12) then bp else cdel e
  have hcdel_d := (isLinearColoringV_iff_degree Gdel cdel).mp hcdel
  have hc12 : IsLinearColoringV G12 c12 := by
    rw [isLinearColoringV_iff_degree]
    intro i
    by_cases hibp : i = bp
    · subst hibp
      have hle : colorClassV G12 c12 i ≤ colorClassV Gdel cdel i ⊔ SimpleGraph.edge p12 w12 := by
        intro x y hxy
        rw [colorClassV_adj] at hxy
        by_cases he : s(x, y) = s(p12, w12)
        · rw [Sym2.eq_iff] at he
          exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨he, hxy.1.ne⟩)
        · refine Or.inl ?_
          rw [colorClassV_adj]
          have hdxy : Gdel.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy.1, Set.mem_singleton_iff.not.mpr he⟩
          have hcxy : cdel s(x, y) = i := by simpa [c12, he] using hxy.2
          exact ⟨hdxy, hcxy⟩
      refine ⟨?_, ?_⟩
      · exact (isAcyclic_of_sup_edge_deg_zero (hcdel_d i).1 hbp0 h12_pw.ne).anti hle
      · intro z
        classical
        refine (degree_le_of_le hle z).trans ((degree_sup_edge_le _ p12 w12 z).trans ?_)
        by_cases hzp : z = p12
        · subst hzp
          simp only [true_or, ↓reduceIte]
          have hbp0' : (colorClassV Gdel cdel i).degree p12 = 0 := by convert hbp0
          rw [hbp0']
          decide
        · by_cases hzw : z = w12
          · subst hzw
            simp only [hzp, or_true, ↓reduceIte]
            have hw_le : (colorClassV Gdel cdel i).degree w12 ≤ Gdel.degree w12 := by
              convert degree_le_of_le (colorClassV_le Gdel cdel i) w12
            have hw1 : Gdel.degree w12 ≤ 1 := by convert hdel_w
            omega
          · simp only [hzp, hzw, or_self, ↓reduceIte, Nat.add_zero]
            convert (hcdel_d i).2 z
    · have hle : colorClassV G12 c12 i ≤ colorClassV Gdel cdel i := by
        intro x y hxy
        rw [colorClassV_adj] at hxy ⊢
        have hne : s(x, y) ≠ s(p12, w12) := by
          intro he
          have : c12 s(x, y) = bp := if_pos he
          exact hibp (hxy.2.symm.trans this)
        exact ⟨SimpleGraph.deleteEdges_adj.mpr ⟨hxy.1, Set.mem_singleton_iff.not.mpr hne⟩,
          (if_neg hne).symm.trans hxy.2⟩
      exact ⟨(hcdel_d i).1.anti hle, fun z => (degree_le_of_le hle z).trans ((hcdel_d i).2 z)⟩
  have h12_p_eq1 : (colorClassV G12 c12 bp).degree p12 = 1 := by
    have hpos : 1 ≤ (colorClassV G12 c12 bp).degree p12 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_pos.mpr ⟨w12, ?_⟩
      rw [mem_neighborFinset, colorClassV_adj]
      exact ⟨h12_pw, by simp [c12]⟩
    have hle1 : (colorClassV G12 c12 bp).degree p12 ≤ 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : (colorClassV G12 c12 bp).neighborFinset p12 ⊆ {w12} := by
        intro z hz
        rw [mem_neighborFinset, colorClassV_adj] at hz
        rw [Finset.mem_singleton]
        by_contra hzw
        have hne : s(p12, z) ≠ s(p12, w12) := by
          intro he
          rw [Sym2.eq_iff] at he
          rcases he with ⟨_, h⟩ | ⟨h, _⟩
          · exact hzw h
          · exact h12_pw.ne h
        have hdel_z : (colorClassV Gdel cdel bp).Adj p12 z := by
          rw [colorClassV_adj]
          exact ⟨SimpleGraph.deleteEdges_adj.mpr ⟨hz.1, Set.mem_singleton_iff.not.mpr hne⟩,
            (if_neg hne).symm.trans hz.2⟩
        have hmem := (mem_neighborFinset _ p12 z).mpr hdel_z
        have hcp := Finset.card_pos.mpr ⟨z, hmem⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree, hbp0] at hcp
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  obtain ⟨a, ha_p, _⟩ := twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
  have ha_p' : (colorClassV G12 c12 a).degree p12 = 2 := ha_p
  have hp_sum12 := colorClassV_degree_add G12 c12 p12 a
  rcases fin2_eq_or_eq bp a with rfl | rfl <;> omega

theorem pivot_not_three_deg2_nbrs {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p v1 v2 v3 : V} (hp4 : G.degree p = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2) (hv3 : G.degree v3 = 2)
    (hpv1 : G.Adj p v1) (hpv2 : G.Adj p v2) (hpv3 : G.Adj p v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) : False := by
  obtain ⟨a1, b1, hab1, ha1, hb1, ho1⟩ := exists_pair_of_degree_eq_two G hv1
  obtain ⟨w, hwp, hv1w, _⟩ : ∃ w, w ≠ p ∧ G.Adj v1 w ∧ ∀ z, G.Adj v1 z → z = p ∨ z = w := by
    rcases (ho1 p).mp hpv1.symm with rfl | rfl
    · exact ⟨b1, hab1.symm, hb1, fun z hz => (ho1 z).mp hz⟩
    · exact ⟨a1, hab1, ha1, fun z hz => ((ho1 z).mp hz).symm⟩
  obtain ⟨a2, b2, hab2, ha2, hb2, ho2⟩ := exists_pair_of_degree_eq_two G hv2
  obtain ⟨w2, hw2p, hv2w2⟩ : ∃ w2, w2 ≠ p ∧ G.Adj v2 w2 := by
    rcases (ho2 p).mp hpv2.symm with rfl | rfl
    · exact ⟨b2, hab2.symm, hb2⟩
    · exact ⟨a2, hab2, ha2⟩
  obtain ⟨a3, b3, hab3, ha3, hb3, ho3⟩ := exists_pair_of_degree_eq_two G hv3
  obtain ⟨w3, hw3p, hv3w3⟩ : ∃ w3, w3 ≠ p ∧ G.Adj v3 w3 := by
    rcases (ho3 p).mp hpv3.symm with rfl | rfl
    · exact ⟨b3, hab3.symm, hb3⟩
    · exact ⟨a3, hab3, ha3⟩
  have hw2_eq := pivot_twinC4_unconditional hmin hp4 hv1 hv2 hpv1 hpv2 h12 hwp hv1w hw2p hv2w2
  have hw3_eq := pivot_twinC4_unconditional hmin hp4 hv1 hv3 hpv1 hpv3 h13 hwp hv1w hw3p hv3w3
  subst hw2_eq
  subst hw3_eq
  have hw4 : G.degree w = 4 := (deg2_nbrs_deg4 hmin hv1 hpv1.symm hv1w hwp.symm).2
  have honly3 : ∀ z, G.Adj v3 z → z = p ∨ z = w := by
    intro z hz
    rcases (ho3 p).mp hpv3.symm with rfl | rfl <;> rcases (ho3 w).mp hv3w3 with rfl | rfl
    · exact False.elim (hwp rfl)
    · exact (ho3 z).mp hz
    · exact ((ho3 z).mp hz).symm
    · exact False.elim (hwp rfl)
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hv2w2.ne.symm⟩
  let v3_1 : V1 := ⟨v3, h23.symm⟩
  let S12 := ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hv1w.ne (congrArg Subtype.val h).symm⟩
  let v3_12 : V12 := ⟨v3_1, fun h => h13 (congrArg Subtype.val h).symm⟩
  let S123 := ({x : V12 | x ≠ v3_12} : Set V12)
  let V123 := {x : V12 // x ∈ S123}
  let G123 := G12.induce S123
  have h12_pv3 : G12.Adj v3_12 p12 := hpv3.symm
  have h12_wv3 : G12.Adj v3_12 w12 := hv3w3
  let p123 : V123 := ⟨p12, h12_pv3.ne.symm⟩
  let w123 : V123 := ⟨w12, h12_wv3.ne.symm⟩
  have hcard_lt : Fintype.card V123 < Fintype.card V :=
    (card_induce_ne_lt v3_12).trans (card_induce2_lt h12)
  have hdeg123 : IsDegenerateV G123 2 :=
    isDegenerateV_induce G12 (isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12) S123
  have hmax123 : G123.maxDegree ≤ 4 :=
    (maxDegree_induce_le G12 S123).trans ((maxDegree_induce_le G1 S12).trans ((maxDegree_induce_le G S1).trans hmin.2.1))
  obtain ⟨c123, hc123⟩ := hmin.2.2.2 V123 G123 hcard_lt hdeg123 hmax123
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hv1w.symm hv2w2.symm hw4
  have hdeg_p123 : G123.degree p123 = 1 := by
    have h3 := degree_induce_ne_add_one G12 h12_pv3
    change G123.degree p123 + 1 = G12.degree p12 at h3
    omega
  have hdeg_w123 : G123.degree w123 = 1 := by
    have h3 := degree_induce_ne_add_one G12 h12_wv3
    change G123.degree w123 + 1 = G12.degree w12 at h3
    omega
  have hs_p := sum_colorClass_degrees G123 c123 p123
  have hs_w := sum_colorClass_degrees G123 c123 w123
  obtain ⟨bp, hbp0⟩ : ∃ bp : Fin 2, (colorClassV G123 c123 bp).degree p123 = 0 := by
    by_cases h0 : (colorClassV G123 c123 0).degree p123 = 0
    · exact ⟨0, h0⟩
    · exact ⟨1, by omega⟩
  obtain ⟨bw, hbw0⟩ : ∃ bw : Fin 2, (colorClassV G123 c123 bw).degree w123 = 0 := by
    by_cases h0 : (colorClassV G123 c123 0).degree w123 = 0
    · exact ⟨0, h0⟩
    · exact ⟨1, by omega⟩
  have h12_only3 : ∀ z : V12, G12.Adj v3_12 z → z = p12 ∨ z = w12 := by
    intro z hz
    rcases honly3 z.1.1 hz with h | h
    · exact Or.inl (Subtype.ext (Subtype.ext h))
    · exact Or.inr (Subtype.ext (Subtype.ext h))
  have hpw12 : p12 ≠ w12 := fun h => hwp (congrArg Subtype.val (congrArg Subtype.val h)).symm
  have hpw123 : p123 ≠ w123 := fun h => hpw12 (congrArg Subtype.val h)
  by_cases hbpw : bp = bw
  · subst hbpw
    have hnr := not_reachable_of_degree_zero hbp0 hpw123
    let c12 := extendColoring v3_12 c123 (fun _ => bp)
    have hc12 : IsLinearColoringV G12 c12 :=
      isLinearColoringV_extend_deg2_same G12 hpw12 h12_pv3 h12_wv3 h12_only3 c123 hc123 bp
        (by change (colorClassV G123 c123 bp).degree p123 ≤ 1; omega)
        (by change (colorClassV G123 c123 bp).degree w123 ≤ 1; omega) hnr
    have hp_bp_eq1 : (colorClassV G12 c12 bp).degree p12 = 1 := by
      have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 (fun _ => bp) bp h12_pv3.ne.symm
      change (colorClassV G12 c12 bp).degree p12 =
        (colorClassV G123 c123 bp).degree p123 + (if G12.Adj v3_12 p12 ∧ (fun _ : V12 => bp) p12 = bp then 1 else 0) at heq
      have hcond : G12.Adj v3_12 p12 ∧ (fun _ : V12 => bp) p12 = bp := ⟨h12_pv3, rfl⟩
      rw [if_pos hcond, hbp0] at heq
      exact heq
    obtain ⟨a, ha_p, _⟩ := twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hv1w.symm hpv2 hv2w2.symm h12 hwp.symm c12 hc12
    have ha_p12 : (colorClassV G12 c12 a).degree p12 = 2 := ha_p
    have hsp12 := colorClassV_degree_add G12 c12 p12 a
    rcases fin2_eq_or_eq bp a with rfl | rfl <;> omega
  · let col3 : V12 → Fin 2 := fun z => if z = p12 then bp else bw
    let c12 := extendColoring v3_12 c123 col3
    have hc12 : IsLinearColoringV G12 c12 :=
      isLinearColoringV_extend_deg2_diff G12 hpw12 h12_pv3 h12_wv3 h12_only3 c123 hc123 bp bw hbpw
        (by change (colorClassV G123 c123 bp).degree p123 ≤ 1; omega)
        (by change (colorClassV G123 c123 bw).degree w123 ≤ 1; omega)
    have hp_bp_eq1 : (colorClassV G12 c12 bp).degree p12 = 1 := by
      have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 col3 bp h12_pv3.ne.symm
      change (colorClassV G12 c12 bp).degree p12 =
        (colorClassV G123 c123 bp).degree p123 + (if G12.Adj v3_12 p12 ∧ col3 p12 = bp then 1 else 0) at heq
      have hcond : G12.Adj v3_12 p12 ∧ col3 p12 = bp := ⟨h12_pv3, by simp [col3]⟩
      rw [if_pos hcond, hbp0] at heq
      exact heq
    obtain ⟨a, ha_p, _⟩ := twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hv1w.symm hpv2 hv2w2.symm h12 hwp.symm c12 hc12
    have ha_p12 : (colorClassV G12 c12 a).degree p12 = 2 := ha_p
    have hsp12 := colorClassV_degree_add G12 c12 p12 a
    rcases fin2_eq_or_eq bp a with rfl | rfl <;> omega

theorem pivot_deg2_card_eq_two {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p : V} (hp4 : G.degree p = 4)
    (hge2 : 2 ≤ ((G.neighborFinset p).filter (fun z => G.degree z = 2)).card) :
    ((G.neighborFinset p).filter (fun z => G.degree z = 2)).card = 2 := by
  let T := (G.neighborFinset p).filter (fun z => G.degree z = 2)
  change 2 ≤ T.card at hge2
  change T.card = 2
  by_contra hne2
  have hge3 : 3 ≤ T.card := by omega
  obtain ⟨v1, hv1T, v2, hv2T, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
  have hrem_pos : 0 < ((T.erase v1).erase v2).card := by
    have hv1_in : v1 ∈ T := hv1T
    have hv2_in : v2 ∈ T.erase v1 := Finset.mem_erase.mpr ⟨h12.symm, hv2T⟩
    rw [Finset.card_erase_of_mem hv2_in, Finset.card_erase_of_mem hv1_in]
    omega
  obtain ⟨v3, hv3T⟩ := Finset.card_pos.mp hrem_pos
  have hv3' := Finset.mem_erase.mp hv3T
  have hv3'' := Finset.mem_erase.mp hv3'.2
  have h23 : v2 ≠ v3 := hv3'.1.symm
  have h13 : v1 ≠ v3 := hv3''.1.symm
  simp only [T, Finset.mem_filter, mem_neighborFinset] at hv1T hv2T hv3''
  exact pivot_not_three_deg2_nbrs hmin hp4 hv1T.2 hv2T.2 hv3''.2.2
    hv1T.1 hv2T.1 hv3''.2.1 h12 h13 h23

theorem twinC4_same_comp {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)).Reachable
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
      ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ := by
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let S12 := ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  by_contra hnr
  have hcard_lt : Fintype.card V12 < Fintype.card V := card_induce2_lt h12
  have hdeg12 : IsDegenerateV G12 2 :=
    isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12
  have hmax12 : G12.maxDegree ≤ 4 :=
    (maxDegree_induce_le G1 S12).trans ((maxDegree_induce_le G S1).trans hmin.2.1)
  obtain ⟨c12, hc12⟩ := hmin.2.2.2 V12 G12 hcard_lt hdeg12 hmax12
  obtain ⟨a, ha_p, ha_w⟩ :=
    twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
  let c12' : Sym2 V12 → Fin 2 := Sym2.lift ⟨fun x y =>
    @ite _ (G12.Reachable w12 x ∧ G12.Reachable w12 y) (Classical.propDecidable _)
      (opp2 (c12 s(x, y))) (c12 s(x, y)), by
    intro x y
    by_cases hx : G12.Reachable w12 x <;> by_cases hy : G12.Reachable w12 y <;>
      simp [hx, hy, Sym2.eq_swap]⟩
  have hc12'_reach : ∀ {x y : V12}, G12.Adj x y → G12.Reachable w12 x →
      c12' s(x, y) = opp2 (c12 s(x, y)) := by
    intro x y hxy hrx
    have hry : G12.Reachable w12 y := hrx.trans hxy.reachable
    change @ite _ (G12.Reachable w12 x ∧ G12.Reachable w12 y) (Classical.propDecidable _)
      (opp2 (c12 s(x, y))) (c12 s(x, y)) = opp2 (c12 s(x, y))
    rw [if_pos ⟨hrx, hry⟩]
  have hc12'_nreach : ∀ {x y : V12}, G12.Adj x y → ¬ G12.Reachable w12 x →
      c12' s(x, y) = c12 s(x, y) := by
    intro x y hxy hnrx
    have hnot : ¬ (G12.Reachable w12 x ∧ G12.Reachable w12 y) := fun h => hnrx h.1
    change @ite _ (G12.Reachable w12 x ∧ G12.Reachable w12 y) (Classical.propDecidable _)
      (opp2 (c12 s(x, y))) (c12 s(x, y)) = c12 s(x, y)
    rw [if_neg hnot]
  have hc12_d := (isLinearColoringV_iff_degree G12 c12).mp hc12
  have hc12' : IsLinearColoringV G12 c12' := by
    rw [isLinearColoringV_iff_degree]
    intro i
    refine ⟨?_, ?_⟩
    · intro v cyc hcyc
      by_cases hrv : G12.Reachable w12 v
      · let S : Set V12 := {z | G12.Reachable w12 z}
        have hmem : ∀ z ∈ cyc.support, z ∈ S := by
          intro z hz
          have hrz : (colorClassV G12 c12' i).Reachable v z :=
            (cyc.takeUntil z hz).reachable
          exact hrv.trans (hrz.mono (colorClassV_le G12 c12' i))
        let cyc' := cyc.induce S hmem
        have hcyc'_map : cyc'.map (Embedding.induce S).toHom = cyc := Walk.map_induce cyc hmem
        have hcyc'_cyc : cyc'.IsCycle :=
          isCycle_of_map_inj (Embedding.induce S).toHom Subtype.val_injective (hcyc'_map.symm ▸ hcyc)
        let f : (colorClassV G12 c12' i).induce S →g colorClassV G12 c12 (opp2 i) :=
          { toFun := Subtype.val
            map_rel' := by
              intro x y hxy
              rw [induce_adj, colorClassV_adj] at hxy
              rw [colorClassV_adj]
              refine ⟨hxy.1, ?_⟩
              have heq := hc12'_reach hxy.1 x.2
              rw [hxy.2] at heq
              rw [heq, opp2_opp2] }
        exact (hc12_d (opp2 i)).1 (cyc'.map f) (hcyc'_cyc.map Subtype.val_injective)
      · let S : Set V12 := {z | ¬ G12.Reachable w12 z}
        have hmem : ∀ z ∈ cyc.support, z ∈ S := by
          intro z hz hrz
          have hvz : G12.Reachable v z :=
            ((cyc.takeUntil z hz).reachable).mono (colorClassV_le G12 c12' i)
          exact hrv (hrz.trans hvz.symm)
        let cyc' := cyc.induce S hmem
        have hcyc'_map : cyc'.map (Embedding.induce S).toHom = cyc := Walk.map_induce cyc hmem
        have hcyc'_cyc : cyc'.IsCycle :=
          isCycle_of_map_inj (Embedding.induce S).toHom Subtype.val_injective (hcyc'_map.symm ▸ hcyc)
        let f : (colorClassV G12 c12' i).induce S →g colorClassV G12 c12 i :=
          { toFun := Subtype.val
            map_rel' := by
              intro x y hxy
              rw [induce_adj, colorClassV_adj] at hxy
              rw [colorClassV_adj]
              refine ⟨hxy.1, ?_⟩
              have heq := hc12'_nreach hxy.1 x.2
              exact heq.symm.trans hxy.2 }
        exact (hc12_d i).1 (cyc'.map f) (hcyc'_cyc.map Subtype.val_injective)
    · intro z
      by_cases hrz : G12.Reachable w12 z
      · have heq : (colorClassV G12 c12' i).neighborFinset z =
            (colorClassV G12 c12 (opp2 i)).neighborFinset z := by
          ext u
          simp only [mem_neighborFinset, colorClassV_adj]
          constructor <;> rintro ⟨hadj, hc⟩
          · refine ⟨hadj, ?_⟩
            have hce := hc12'_reach hadj hrz
            rw [hc] at hce
            rw [hce, opp2_opp2]
          · refine ⟨hadj, ?_⟩
            rw [hc12'_reach hadj hrz, hc, opp2_opp2]
        rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
          SimpleGraph.card_neighborFinset_eq_degree]
        exact (hc12_d (opp2 i)).2 z
      · have heq : (colorClassV G12 c12' i).neighborFinset z =
            (colorClassV G12 c12 i).neighborFinset z := by
          ext u
          simp only [mem_neighborFinset, colorClassV_adj]
          constructor <;> rintro ⟨hadj, hc⟩
          · exact ⟨hadj, (hc12'_nreach hadj hrz).symm.trans hc⟩
          · exact ⟨hadj, (hc12'_nreach hadj hrz).trans hc⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
          SimpleGraph.card_neighborFinset_eq_degree]
        exact (hc12_d i).2 z
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hnr_wp : ¬ G12.Reachable w12 p12 := fun h => hnr h.symm
  have hp_a' : (colorClassV G12 c12' a).degree p12 = 2 := by
    have heq : (colorClassV G12 c12' a).neighborFinset p12 =
        (colorClassV G12 c12 a).neighborFinset p12 := by
      ext u
      simp only [mem_neighborFinset, colorClassV_adj]
      constructor <;> rintro ⟨hadj, hc⟩
      · exact ⟨hadj, (hc12'_nreach hadj hnr_wp).symm.trans hc⟩
      · exact ⟨hadj, (hc12'_nreach hadj hnr_wp).trans hc⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, SimpleGraph.card_neighborFinset_eq_degree]
    exact ha_p
  have hw_opp_a' : (colorClassV G12 c12' (opp2 a)).degree w12 = 2 := by
    have heq : (colorClassV G12 c12' (opp2 a)).neighborFinset w12 =
        (colorClassV G12 c12 a).neighborFinset w12 := by
      ext u
      simp only [mem_neighborFinset, colorClassV_adj]
      constructor <;> rintro ⟨hadj, hc⟩
      · refine ⟨hadj, ?_⟩
        have hce := hc12'_reach hadj (Reachable.refl w12)
        rw [hc] at hce
        rw [← opp2_opp2 (c12 s(w12, u)), ← hce, opp2_opp2]
      · exact ⟨hadj, by rw [hc12'_reach hadj (Reachable.refl w12), hc]⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, SimpleGraph.card_neighborFinset_eq_degree]
    exact ha_w
  obtain ⟨a', ha'_p, ha'_w⟩ :=
    twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12' hc12'
  have ha'_p12 : (colorClassV G12 c12' a').degree p12 = 2 := ha'_p
  have ha'_w12 : (colorClassV G12 c12' a').degree w12 = 2 := ha'_w
  have hp_sum' := colorClassV_degree_add G12 c12' p12 a
  have hw_sum' := colorClassV_degree_add G12 c12' w12 a
  rcases fin2_eq_or_eq a' a with rfl | rfl <;> omega

theorem twinC4_no_two_common_nbrs {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ¬ ∃ x y : {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} // x ≠ ⟨v1, h12⟩},
      x ≠ y ∧
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
        ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ x ∧
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
        ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ y ∧
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
        ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ x ∧
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
        ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y := by
  rintro ⟨x, y, hxy, hpx, hpy, hwx, hwy⟩
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let S12 := ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have hcard_lt : Fintype.card V12 < Fintype.card V := card_induce2_lt h12
  have hdeg12 : IsDegenerateV G12 2 :=
    isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12
  have hmax12 : G12.maxDegree ≤ 4 :=
    (maxDegree_induce_le G1 S12).trans ((maxDegree_induce_le G S1).trans hmin.2.1)
  obtain ⟨c12, hc12⟩ := hmin.2.2.2 V12 G12 hcard_lt hdeg12 hmax12
  obtain ⟨a, ha_p, ha_w⟩ :=
    twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  let H := colorClassV G12 c12 a
  have hsub_deg2 : ∀ (z : V12), G12.degree z = 2 → H.degree z = 2 →
      ∀ u, G12.Adj z u → H.Adj z u := by
    intro z hz2 hHa u hzu
    have hnf : H.neighborFinset z = G12.neighborFinset z := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro m hm
        rw [mem_neighborFinset] at hm ⊢
        exact colorClassV_le G12 c12 a hm
      · rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
          hz2, hHa]
    rw [← mem_neighborFinset, hnf, mem_neighborFinset]
    exact hzu
  have hH_px : H.Adj p12 x := hsub_deg2 p12 hdeg_p12 ha_p x hpx
  have hH_py : H.Adj p12 y := hsub_deg2 p12 hdeg_p12 ha_p y hpy
  have hH_wx : H.Adj w12 x := hsub_deg2 w12 hdeg_w12 ha_w x hwx
  have hH_wy : H.Adj w12 y := hsub_deg2 w12 hdeg_w12 ha_w y hwy
  have hpw12 : p12 ≠ w12 := fun h => hpw (congrArg Subtype.val (congrArg Subtype.val h))
  let cyc : H.Walk p12 p12 :=
    Walk.cons hH_px (Walk.cons hH_wx.symm (Walk.cons hH_wy (Walk.cons hH_py.symm Walk.nil)))
  have hc12_d := (isLinearColoringV_iff_degree G12 c12).mp hc12
  refine (hc12_d a).1 cyc ?_
  rw [Walk.isCycle_def, Walk.isTrail_def]
  have hp_ne_x : p12 ≠ x := hpx.ne
  have hp_ne_y : p12 ≠ y := hpy.ne
  have hw_ne_x : w12 ≠ x := hwx.ne
  have hw_ne_y : w12 ≠ y := hwy.ne
  have hedge_ne : ∀ {u1 v1 u2 v2 : V12}, (u1 ≠ u2 ∨ v1 ≠ v2) → (u1 ≠ v2 ∨ v1 ≠ u2) →
      s(u1, v1) ≠ s(u2, v2) := by
    intro u1 v1 u2 v2 h1 h2 he
    rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h1 with h | h <;> exact h rfl
    · rcases h2 with h | h <;> exact h rfl
  refine ⟨?_, by simp [cyc], ?_⟩
  · simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨?_, ?_, ?_⟩
    · rintro (h | h | h)
      · exact hedge_ne (Or.inl hp_ne_x) (Or.inl hpw12) h
      · exact hedge_ne (Or.inl hpw12) (Or.inl hp_ne_y) h
      · exact hedge_ne (Or.inl hp_ne_y) (Or.inr hxy) h
    · rintro (h | h)
      · exact hedge_ne (Or.inl hw_ne_x.symm) (Or.inl hxy) h
      · exact hedge_ne (Or.inl hxy) (Or.inl hp_ne_x.symm) h
    · intro h
      exact hedge_ne (Or.inl hw_ne_y) (Or.inl hpw12.symm) h
  · simp only [cyc, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨?_, ?_, hp_ne_y.symm⟩
    · rintro (h | h | h)
      · exact hw_ne_x h.symm
      · exact hxy h
      · exact hp_ne_x h.symm
    · rintro (h | h)
      · exact hw_ne_y h
      · exact hpw12 h.symm

/-- Strictly weaker than `I1Prop`: for a non-adjacent degree-2 pair `p, w`, avoid having both `p` and `w` reach degree 2 in the SAME color class. -/
def ITwinC4Prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsDegenerateV G 2 → G.maxDegree ≤ 4 →
    ∀ p w : V, p ≠ w → ¬ G.Adj p w → G.degree p = 2 → G.degree w = 2 →
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      ¬ (∃ a : Fin 2, (colorClassV G c a).degree p = 2 ∧ (colorClassV G c a).degree w = 2)

theorem exists_induced_twinC4_of_min {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G) :
    ∃ p w v1 v2 : V,
      G.degree p = 4 ∧ G.degree w = 4 ∧ G.degree v1 = 2 ∧ G.degree v2 = 2 ∧
      G.Adj p v1 ∧ G.Adj w v1 ∧ G.Adj p v2 ∧ G.Adj w v2 ∧
      v1 ≠ v2 ∧ p ≠ w ∧ ¬ G.Adj p w ∧
      ((G.neighborFinset p).filter (fun z => G.degree z = 2)).card = 2 := by
  obtain ⟨p, v1, v2, hp4, hv1, hv2, hpv1, hpv2, h12⟩ := exists_pivot hmin
  obtain ⟨a1, b1, hab1, ha1, hb1, ho1⟩ := exists_pair_of_degree_eq_two G hv1
  obtain ⟨w, hwp, hv1w⟩ : ∃ w, w ≠ p ∧ G.Adj v1 w := by
    rcases (ho1 p).mp hpv1.symm with rfl | rfl
    · exact ⟨b1, hab1.symm, hb1⟩
    · exact ⟨a1, hab1, ha1⟩
  obtain ⟨a2, b2, hab2, ha2, hb2, ho2⟩ := exists_pair_of_degree_eq_two G hv2
  obtain ⟨w2, hw2p, hv2w2⟩ : ∃ w2, w2 ≠ p ∧ G.Adj v2 w2 := by
    rcases (ho2 p).mp hpv2.symm with rfl | rfl
    · exact ⟨b2, hab2.symm, hb2⟩
    · exact ⟨a2, hab2, ha2⟩
  have hw_eq := pivot_twinC4_unconditional hmin hp4 hv1 hv2 hpv1 hpv2 h12 hwp hv1w hw2p hv2w2
  subst hw_eq
  have hw4 : G.degree w = 4 := (deg2_nbrs_deg4 hmin hv1 hpv1.symm hv1w hwp.symm).2
  have hn_pw : ¬ G.Adj p w :=
    pivot_twinC4_nonadj hmin hp4 hw4 hv1 hv2 hpv1 hv1w.symm hpv2 hv2w2.symm h12 hwp.symm
  have hge2 : 2 ≤ ((G.neighborFinset p).filter (fun z => G.degree z = 2)).card := by
    have hv1_in : v1 ∈ (G.neighborFinset p).filter (fun z => G.degree z = 2) :=
      Finset.mem_filter.mpr ⟨(mem_neighborFinset G p v1).mpr hpv1, hv1⟩
    have hv2_in : v2 ∈ (G.neighborFinset p).filter (fun z => G.degree z = 2) :=
      Finset.mem_filter.mpr ⟨(mem_neighborFinset G p v2).mpr hpv2, hv2⟩
    exact Finset.one_lt_card.mpr ⟨v1, hv1_in, v2, hv2_in, h12⟩
  exact ⟨p, w, v1, v2, hp4, hw4, hv1, hv2, hpv1, hv1w.symm, hpv2, hv2w2.symm,
    h12, hwp.symm, hn_pw, pivot_deg2_card_eq_two hmin hp4 hge2⟩

theorem main_of_ITwinC4_V (hIT : ITwinC4Prop) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsDegenerateV G 2 → G.maxDegree ≤ 4 → HasTwoLF G := by
  intro V _ _ G _ hdeg hmax
  suffices hstrong : ∀ m (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = m → IsDegenerateV H 2 → H.maxDegree ≤ 4 → HasTwoLF H from
    hstrong (Fintype.card V) V G rfl hdeg hmax
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W _ _ H _ hm hHdeg hHmax
    by_contra hnot
    have hmin : IsMinCounterexample H := by
      refine ⟨hHdeg, hHmax, hnot, fun U _ _ K _ hcard hKdeg hKmax => ?_⟩
      exact ih (Fintype.card U) (hm ▸ hcard) U K rfl hKdeg hKmax
    obtain ⟨p, w, v1, v2, hp4, hw4, hv1, hv2, hpv1, hwv1, hpv2, hwv2,
      h12, hpw, hn_pw, _⟩ := exists_induced_twinC4_of_min hmin
    let S1 := ({y : W | y ≠ v2} : Set W)
    let W1 := {y : W // y ∈ S1}
    let H1 := H.induce S1
    let v1_1 : W1 := ⟨v1, h12⟩
    let p1 : W1 := ⟨p, hpv2.ne⟩
    let w1 : W1 := ⟨w, hwv2.ne⟩
    let S12 := ({x : W1 | x ≠ v1_1} : Set W1)
    let W12 := {x : W1 // x ∈ S12}
    let H12 := H1.induce S12
    let p12 : W12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
    let w12 : W12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
    have hdeg12 : IsDegenerateV H12 2 :=
      isDegenerateV_induce H1 (isDegenerateV_induce H hHdeg S1) S12
    have hmax12 : H12.maxDegree ≤ 4 :=
      (maxDegree_induce_le H1 S12).trans ((maxDegree_induce_le H S1).trans hHmax)
    have hpw12 : p12 ≠ w12 := fun h => hpw (congrArg Subtype.val (congrArg Subtype.val h))
    have hnpw12 : ¬ H12.Adj p12 w12 := hn_pw
    have hdeg_p12 : H12.degree p12 = 2 := degree_induce2_eq_two H h12 hpv1 hpv2 hp4
    have hdeg_w12 : H12.degree w12 = 2 := degree_induce2_eq_two H h12 hwv1 hwv2 hw4
    obtain ⟨c12, hc12, hno_same⟩ := hIT W12 H12 hdeg12 hmax12 p12 w12 hpw12 hnpw12 hdeg_p12 hdeg_w12
    exact hno_same (twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12)

end TwinC4StructureAndReduction

end Arxiv200706066TwinC4Core
