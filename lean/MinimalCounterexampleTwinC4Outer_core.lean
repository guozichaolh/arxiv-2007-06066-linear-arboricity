import MinimalCounterexampleTwinC4_core

/-!
Phase 10 — Unconditional Twin-C4 Outer-Neighborhood Degree-4 Forcing Theorems.

In any minimal counterexample `G` (a smallest 2-degenerate graph with `maxDegree <= 4`
that lacks a 2-linear coloring) containing an induced Twin-C4 `(p, w; v1, v2)` where
`deg(p) = deg(w) = 4`, `deg(v1) = deg(v2) = 2`, `p` and `w` non-adjacent:
1. `twinC4_common_nbr_deg4`: Every common neighbor `x` of `p` and `w` outside `{v1, v2}`
   has `G.degree x = 4`.
2. `twinC4_outer_not_both_deg3_same`: No vertex `p` of the Twin-C4 has two distinct
   degree-3 neighbors outside `{v1, v2}`.
3. `twinC4_outer_not_both_deg3_opp`: It cannot be that `p` has a degree-3 outer neighbor
   `x1` and `w` has a degree-3 outer neighbor `y1`.
4. `twinC4_common_nbr_all_outer_deg4`: If `p` and `w` share a common neighbor outside
   `{v1, v2}`, then EVERY outer neighbor of `p` or `w` has degree `4`.
5. `twinC4_outer_deg3_le_one`: Combined cardinality bound (`<= 1` outer neighbor of `p`
   or `w` has degree `!= 4`, and every outer neighbor has degree `3` or `4`).
-/

namespace Arxiv200706066TwinC4OuterCore

open SimpleGraph Arxiv200706066Core Arxiv200706066TwinC4Core

section Helpers

private lemma opp_fin2_ne (a : Fin 2) : (1 - a : Fin 2) ≠ a := by
  omega

private lemma opp_fin2_opp (a : Fin 2) : (1 - (1 - a) : Fin 2) = a := by
  omega

private lemma sym2_map_inj {U W : Type} {f : U → W} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h
  induction a using Sym2.ind with | _ a1 a2 =>
  induction b using Sym2.ind with | _ b1 b2 =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

private lemma isAcyclic_of_inj_hom {U W : Type} {H : SimpleGraph U} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) (hG : G.IsAcyclic) : H.IsAcyclic := by
  intro v p hp
  rw [Walk.isCycle_def, Walk.isTrail_def] at hp
  refine hG (p.map f) ?_
  rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_map, Walk.support_map, ← List.map_tail]
  refine ⟨hp.1.map (sym2_map_inj hf), ?_, hp.2.2.map hf⟩
  cases p with
  | nil => exact False.elim (hp.2.1 rfl)
  | cons _ _ => simp

private lemma card_subtype_ne_add_one_set {W : Type} [Fintype W] [DecidableEq W] (v : W) :
    Fintype.card {x : W // x ∈ ({x : W | x ≠ v} : Set W)} + 1 = Fintype.card W := by
  have heq : Fintype.card {x : W // x ∈ ({x : W | x ≠ v} : Set W)} =
      Fintype.card (Finset.univ.erase v : Finset W) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_erase.mp hx).1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [heq, Fintype.card_coe, Finset.card_erase_add_one (Finset.mem_univ v), Finset.card_univ]

private lemma degree_induce_ne_add_one_set {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v u : W} (hadj : H.Adj v u) :
    (H.induce ({x : W | x ≠ v} : Set W)).degree ⟨u, hadj.ne'⟩ + 1 = H.degree u := by
  let H' := H.induce ({x : W | x ≠ v} : Set W)
  have hvmem : v ∈ H.neighborFinset u := (mem_neighborFinset H u v).mpr hadj.symm
  have hcard : H'.degree ⟨u, hadj.ne'⟩ = ((H.neighborFinset u).erase v).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      rw [mem_neighborFinset, induce_adj] at hx
      exact Finset.mem_erase.mpr ⟨x.2, (mem_neighborFinset H u x.1).mpr hx⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro y hy
      rw [Finset.mem_erase, mem_neighborFinset] at hy
      exact ⟨⟨y, hy.1⟩, (mem_neighborFinset H' ⟨u, hadj.ne'⟩ ⟨y, hy.1⟩).mpr hy.2, rfl⟩
  rw [hcard, Finset.card_erase_add_one hvmem, SimpleGraph.card_neighborFinset_eq_degree]

private lemma exists_pair_from_adj_deg_two {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v u1 : W}
    (hv : H.degree v = 2) (h1 : H.Adj v u1) :
    ∃ u2 : W, u1 ≠ u2 ∧ H.Adj v u2 ∧ (∀ w, H.Adj v w → w = u1 ∨ w = u2) := by
  obtain ⟨a, b, hab, ha, hb, honly⟩ := exists_pair_of_degree_eq_two H hv
  rcases (honly u1).mp h1 with rfl | rfl
  · exact ⟨b, hab, hb, fun w hw => (honly w).mp hw⟩
  · exact ⟨a, hab.symm, ha, fun w hw => ((honly w).mp hw).symm⟩

private lemma exists_le_one_color_of_deg_le_three {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (c : Sym2 W → Fin 2) {u : W}
    (hu : H.degree u ≤ 3) :
    ∃ a : Fin 2, (colorClassV H c a).degree u ≤ 1 := by
  have hsum := sum_colorClass_degrees H c u
  by_cases h0 : (colorClassV H c 0).degree u ≤ 1
  · exact ⟨0, h0⟩
  · exact ⟨1, by omega⟩

private lemma exists_zero_color_of_deg_le_one {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (c : Sym2 W → Fin 2) {u : W}
    (hu : H.degree u ≤ 1) :
    ∃ a : Fin 2, (colorClassV H c a).degree u = 0 ∧ (colorClassV H c (1 - a)).degree u ≤ 1 := by
  have hsum := sum_colorClass_degrees H c u
  by_cases h0 : (colorClassV H c 0).degree u = 0
  · refine ⟨0, h0, ?_⟩
    have h1 : (1 - 0 : Fin 2) = 1 := by omega
    rw [h1]
    omega
  · refine ⟨1, by omega, ?_⟩
    have h0' : (1 - 1 : Fin 2) = 0 := by omega
    rw [h0']
    omega

private lemma degree_colorClassV_extend_of_not_adj {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v z : W}
    (hzv : z ≠ v) (hnadj : ¬ H.Adj v z)
    (c' : Sym2 {x : W // x ≠ v} → Fin 2) (col : W → Fin 2) (i : Fin 2) :
    (colorClassV H (extendColoring v c' col) i).degree z =
      (colorClassV (H.induce ({x : W | x ≠ v} : Set W)) c' i).degree ⟨z, hzv⟩ := by
  let Gc := colorClassV H (extendColoring v c' col) i
  let Gc' := colorClassV (H.induce ({x : W | x ≠ v} : Set W)) c' i
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (x : W) hx => ⟨x, fun hxv => by
    rw [mem_neighborFinset, colorClassV_adj] at hx
    subst hxv
    exact hnadj hx.1.symm⟩) ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset, colorClassV_adj] at hx
    have hxv : x ≠ v := fun hxv => hnadj (hxv ▸ hx.1.symm)
    rw [mem_neighborFinset, colorClassV_adj, induce_adj]
    have h2 := hx.2
    rw [extendColoring_ne v z x c' col hzv hxv] at h2
    exact ⟨hx.1, h2⟩
  · intro x _ y _ hxy
    exact congrArg Subtype.val hxy
  · rintro ⟨y, hy_ne⟩ hy
    rw [mem_neighborFinset, colorClassV_adj, induce_adj] at hy
    refine ⟨y, (mem_neighborFinset Gc z y).mpr ?_, Subtype.ext rfl⟩
    rw [colorClassV_adj]
    exact ⟨hy.1, (extendColoring_ne v z y c' col hzv hy_ne).trans hy.2⟩

private lemma degree_colorClassV_extend_of_adj_ne_col {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v z : W}
    (hzv : z ≠ v) (c' : Sym2 {x : W // x ≠ v} → Fin 2) (col : W → Fin 2) (i : Fin 2)
    (hcol : col z ≠ i) :
    (colorClassV H (extendColoring v c' col) i).degree z =
      (colorClassV (H.induce ({x : W | x ≠ v} : Set W)) c' i).degree ⟨z, hzv⟩ := by
  let Gc := colorClassV H (extendColoring v c' col) i
  let Gc' := colorClassV (H.induce ({x : W | x ≠ v} : Set W)) c' i
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (x : W) hx => ⟨x, fun hxv => by
    rw [mem_neighborFinset, colorClassV_adj] at hx
    subst hxv
    have hc := hx.2
    rw [extendColoring_self_right] at hc
    exact hcol hc⟩) ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset, colorClassV_adj] at hx
    have hxv : x ≠ v := fun hxv => by
      subst hxv
      have hc := hx.2
      rw [extendColoring_self_right] at hc
      exact hcol hc
    rw [mem_neighborFinset, colorClassV_adj, induce_adj]
    have h2 := hx.2
    rw [extendColoring_ne v z x c' col hzv hxv] at h2
    exact ⟨hx.1, h2⟩
  · intro x _ y _ hxy
    exact congrArg Subtype.val hxy
  · rintro ⟨y, hy_ne⟩ hy
    rw [mem_neighborFinset, colorClassV_adj, induce_adj] at hy
    refine ⟨y, (mem_neighborFinset Gc z y).mpr ?_, Subtype.ext rfl⟩
    rw [colorClassV_adj]
    exact ⟨hy.1, (extendColoring_ne v z y c' col hzv hy_ne).trans hy.2⟩

private lemma degree_colorClassV_extend_of_adj_eq_col {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v z : W}
    (hadj : H.Adj v z) (c' : Sym2 {x : W // x ≠ v} → Fin 2) (col : W → Fin 2) (i : Fin 2)
    (hcol : col z = i) :
    (colorClassV H (extendColoring v c' col) i).degree z =
      (colorClassV (H.induce ({x : W | x ≠ v} : Set W)) c' i).degree ⟨z, hadj.ne'⟩ + 1 := by
  let Gc := colorClassV H (extendColoring v c' col) i
  let Gc' := colorClassV (H.induce ({x : W | x ≠ v} : Set W)) c' i
  have hvmem : v ∈ Gc.neighborFinset z := by
    rw [mem_neighborFinset, colorClassV_adj, extendColoring_self_right]
    exact ⟨hadj.symm, hcol⟩
  have hcard : Gc'.degree ⟨z, hadj.ne'⟩ = ((Gc.neighborFinset z).erase v).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (x : {x : W // x ≠ v}) _ => x.1) ?_ ?_ ?_
    · intro x hx
      rw [mem_neighborFinset, colorClassV_adj, induce_adj] at hx
      rw [Finset.mem_erase, mem_neighborFinset, colorClassV_adj,
        extendColoring_ne v z x.1 c' col hadj.ne' x.2]
      exact ⟨x.2, hx⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro y hy
      rw [Finset.mem_erase, mem_neighborFinset, colorClassV_adj] at hy
      rw [extendColoring_ne v z y c' col hadj.ne' hy.1] at hy
      exact ⟨⟨y, hy.1⟩, (mem_neighborFinset Gc' ⟨z, hadj.ne'⟩ ⟨y, hy.1⟩).mpr (by
        rw [colorClassV_adj]
        exact hy.2), rfl⟩
  rw [hcard, Finset.card_erase_add_one hvmem, SimpleGraph.card_neighborFinset_eq_degree]

private lemma degree_colorClassV_extend_deg2_diff_at_v {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v u1 u2 : W}
    (hne : u1 ≠ u2) (h1 : H.Adj v u1) (h2 : H.Adj v u2)
    (honly : ∀ w, H.Adj v w → w = u1 ∨ w = u2)
    (c' : Sym2 {x : W // x ≠ v} → Fin 2) (i1 i2 : Fin 2) (hdiff : i1 ≠ i2) :
    ∀ i : Fin 2,
      (colorClassV H (extendColoring v c' (fun w => if w = u1 then i1 else i2)) i).degree v = 1 := by
  intro i
  let col : W → Fin 2 := fun w => if w = u1 then i1 else i2
  let Gc := colorClassV H (extendColoring v c' col) i
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hi1 : i = i1
  · subst hi1
    have hset : Gc.neighborFinset v = {u1} := by
      ext w
      rw [mem_neighborFinset, colorClassV_adj, Finset.mem_singleton, extendColoring_self_left]
      dsimp only [col]
      constructor
      · rintro ⟨_, hcw⟩
        by_cases hwu1 : w = u1
        · exact hwu1
        · rw [if_neg hwu1] at hcw
          exact False.elim (hdiff hcw.symm)
      · rintro rfl
        rw [if_pos rfl]
        exact ⟨h1, rfl⟩
    rw [hset, Finset.card_singleton]
  · have hi2 : i = i2 := by omega
    subst hi2
    have hset : Gc.neighborFinset v = {u2} := by
      ext w
      rw [mem_neighborFinset, colorClassV_adj, Finset.mem_singleton, extendColoring_self_left]
      dsimp only [col]
      constructor
      · rintro ⟨hw, hcw⟩
        by_cases hwu1 : w = u1
        · rw [if_pos hwu1] at hcw
          exact False.elim (hi1 hcw.symm)
        · rcases honly w hw with rfl | rfl
          · exact False.elim (hwu1 rfl)
          · rfl
      · rintro rfl
        rw [if_neg hne.symm]
        exact ⟨h2, rfl⟩
    rw [hset, Finset.card_singleton]

private lemma degree_colorClassV_extend_deg2_opp_at_v {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : W)
    (c' : Sym2 {x : W // x ≠ v} → Fin 2) (k : Fin 2) :
    (colorClassV H (extendColoring v c' (fun _ => k)) (1 - k)).degree v = 0 := by
  let Gc := colorClassV H (extendColoring v c' (fun _ => k)) (1 - k)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_neighborFinset, colorClassV_adj, extendColoring_self_left] at hw
  exact opp_fin2_ne k hw.2.symm

end Helpers

section DoubleStarGadget

def doubleStarGraph {W : Type} (H : SimpleGraph W) (a b : W) : SimpleGraph (Sum W Bool) where
  Adj u v :=
    match u, v with
    | Sum.inl x, Sum.inl y => H.Adj x y
    | Sum.inl x, Sum.inr _ => x = a ∨ x = b
    | Sum.inr _, Sum.inl y => y = a ∨ y = b
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h => by
    cases u <;> cases v <;> simp only at h ⊢
    · exact h.symm
    · exact h
    · exact h⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl x => exact H.ne_of_adj h rfl
    | inr _ => exact h⟩

private instance instDecidableRelDoubleStarGraph {W : Type} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a b : W) :
    DecidableRel (doubleStarGraph H a b).Adj := fun u v =>
  match u, v with
  | Sum.inl x, Sum.inl y =>
    if h : H.Adj x y then isTrue h else isFalse h
  | Sum.inl x, Sum.inr _ =>
    if h : x = a ∨ x = b then isTrue h else isFalse h
  | Sum.inr _, Sum.inl y =>
    if h : y = a ∨ y = b then isTrue h else isFalse h
  | Sum.inr _, Sum.inr _ => isFalse id

private lemma isDegenerateV_doubleStarGraph {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : IsDegenerateV H 2) {a b : W} :
    IsDegenerateV (doubleStarGraph H a b) 2 := by
  intro S hS
  by_cases hright : ∃ s : Bool, Sum.inr s ∈ S
  · rcases hright with ⟨s, hs⟩
    refine ⟨Sum.inr s, hs, ?_⟩
    have hsub : S.filter ((doubleStarGraph H a b).Adj (Sum.inr s)) ⊆
        ({Sum.inl a, Sum.inl b} : Finset (Sum W Bool)) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rcases z with x | t
      · have hadj : x = a ∨ x = b := hz.2
        rcases hadj with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact False.elim hz.2
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hno : ∀ s : Bool, Sum.inr s ∉ S := fun s hs => hright ⟨s, hs⟩
    let S0 : Finset W := Finset.univ.filter (fun x => Sum.inl x ∈ S)
    have hS0 : S0.Nonempty := by
      obtain ⟨z, hz⟩ := hS
      rcases z with x | s
      · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hz⟩⟩
      · exact False.elim (hno s hz)
    obtain ⟨v, hv0, hvcard⟩ := hdeg S0 hS0
    have hvS : Sum.inl v ∈ S := (Finset.mem_filter.mp hv0).2
    refine ⟨Sum.inl v, hvS, ?_⟩
    have hcard : (S.filter ((doubleStarGraph H a b).Adj (Sum.inl v))).card ≤
        (S0.filter (H.Adj v)).card := by
      refine le_of_eq (Finset.card_bij (fun (z : Sum W Bool) hz =>
          match z with
          | Sum.inl x => x
          | Sum.inr s => False.elim (hno s (Finset.mem_filter.mp hz).1)) ?_ ?_ ?_)
      · intro z hz
        rw [Finset.mem_filter] at hz
        rcases z with x | s
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hz.1⟩, hz.2⟩
        · exact False.elim (hno s hz.1)
      · intro z1 hz1 z2 hz2 heq
        rcases z1 with x1 | s1
        · rcases z2 with x2 | s2
          · exact congrArg Sum.inl heq
          · exact False.elim (hno s2 (Finset.mem_filter.mp hz2).1)
        · exact False.elim (hno s1 (Finset.mem_filter.mp hz1).1)
      · intro x hx
        rw [Finset.mem_filter] at hx
        have hxS : Sum.inl x ∈ S := (Finset.mem_filter.mp hx.1).2
        refine ⟨Sum.inl x, Finset.mem_filter.mpr ⟨hxS, hx.2⟩, rfl⟩
    exact hcard.trans hvcard

private lemma doubleStarGraph_degree_inr_le {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a b : W) (s : Bool) :
    (doubleStarGraph H a b).degree (Sum.inr s) ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (doubleStarGraph H a b).neighborFinset (Sum.inr s) ⊆
      ({Sum.inl a, Sum.inl b} : Finset (Sum W Bool)) := by
    intro z hz
    rw [mem_neighborFinset] at hz
    rcases z with x | t
    · change x = a ∨ x = b at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact False.elim hz
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma doubleStarGraph_degree_inl_not_mem {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {a b z : W} (hza : z ≠ a) (hzb : z ≠ b) :
    (doubleStarGraph H a b).degree (Sum.inl z) ≤ H.degree z := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine le_of_eq (Finset.card_bij (fun (u : Sum W Bool) hu =>
      match u with
      | Sum.inl x => x
      | Sum.inr _ => False.elim (by
          rw [mem_neighborFinset] at hu
          change z = a ∨ z = b at hu
          rcases hu with rfl | rfl <;> contradiction)) ?_ ?_ ?_)
  · intro u hu
    rw [mem_neighborFinset] at hu
    rcases u with x | _
    · exact (mem_neighborFinset H z x).mpr hu
    · change z = a ∨ z = b at hu
      rcases hu with rfl | rfl <;> contradiction
  · intro u1 hu1 u2 hu2 heq
    rcases u1 with x1 | _
    · rcases u2 with x2 | _
      · exact congrArg Sum.inl heq
      · rw [mem_neighborFinset] at hu2
        change z = a ∨ z = b at hu2
        rcases hu2 with rfl | rfl <;> contradiction
    · rw [mem_neighborFinset] at hu1
      change z = a ∨ z = b at hu1
      rcases hu1 with rfl | rfl <;> contradiction
  · intro x hx
    rw [mem_neighborFinset] at hx
    exact ⟨Sum.inl x, (mem_neighborFinset _ (Sum.inl z) (Sum.inl x)).mpr hx, rfl⟩

private lemma doubleStarGraph_degree_inl_mem_le {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (a b z : W) :
    (doubleStarGraph H a b).degree (Sum.inl z) ≤ H.degree z + 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (doubleStarGraph H a b).neighborFinset (Sum.inl z) ⊆
      (H.neighborFinset z).image Sum.inl ∪ ({Sum.inr false, Sum.inr true} : Finset (Sum W Bool)) := by
    intro u hu
    rw [mem_neighborFinset] at hu
    rw [Finset.mem_union]
    rcases u with x | s
    · exact Or.inl (Finset.mem_image.mpr ⟨x, (mem_neighborFinset H z x).mpr hu, rfl⟩)
    · refine Or.inr ?_
      cases s <;> simp
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add Finset.card_image_le Finset.card_le_two

private lemma doubleStarGraph_maxDegree_le {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hmax : H.maxDegree ≤ 4)
    {a b : W} (ha : H.degree a ≤ 2) (hb : H.degree b ≤ 2) :
    (doubleStarGraph H a b).maxDegree ≤ 4 := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u => ?_
  rcases u with z | s
  · by_cases hza : z = a
    · subst hza
      exact (doubleStarGraph_degree_inl_mem_le H z b z).trans (by omega)
    · by_cases hzb : z = b
      · subst hzb
        exact (doubleStarGraph_degree_inl_mem_le H a z z).trans (by omega)
      · exact (doubleStarGraph_degree_inl_not_mem H hza hzb).trans ((H.degree_le_maxDegree z).trans hmax)
  · exact (doubleStarGraph_degree_inr_le H a b s).trans (by omega)

private def BothLe1 {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (c : Sym2 W → Fin 2) (u : W) : Prop :=
  ∀ i : Fin 2, (colorClassV H c i).degree u ≤ 1

private def StarProp {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (c : Sym2 W → Fin 2) (u : W) : Prop :=
  BothLe1 H c u ∨ ∃ k : Fin 2, (colorClassV H c k).degree u = 0

private def DoubleStarCond {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (c : Sym2 W → Fin 2) (a b : W) : Prop :=
  (BothLe1 H c a ∧ StarProp H c b) ∨
  (StarProp H c a ∧ BothLe1 H c b) ∨
  (∃ k : Fin 2, (colorClassV H c k).degree a = 0 ∧ (colorClassV H c (1 - k)).degree b = 0)

private lemma DoubleStarCond.exists_diff_le_one {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c : Sym2 W → Fin 2} {a b : W}
    (h : DoubleStarCond H c a b) :
    ∃ i : Fin 2, (colorClassV H c i).degree a ≤ 1 ∧ (colorClassV H c (1 - i)).degree b ≤ 1 := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨k, hak, hbk⟩
  · rcases hb with hb_both | ⟨kb, hkb⟩
    · exact ⟨0, ha 0, hb_both (1 - 0)⟩
    · refine ⟨1 - kb, ha (1 - kb), ?_⟩
      rw [opp_fin2_opp kb, hkb]
      omega
  · rcases ha with ha_both | ⟨ka, hka⟩
    · exact ⟨0, ha_both 0, hb (1 - 0)⟩
    · refine ⟨ka, ?_, hb (1 - ka)⟩
      rw [hka]
      omega
  · exact ⟨k, by rw [hak]; omega, by rw [hbk]; omega⟩

private lemma colorClassV_doubleStar_deg_add_of_mem {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {a b u : W} (hu : u = a ∨ u = b)
    (cstar : Sym2 (Sum W Bool) → Fin 2) (i : Fin 2)
    (s_set : Finset Bool)
    (hs : ∀ s ∈ s_set, cstar s(Sum.inl u, Sum.inr s) = i) :
    (colorClassV H (fun e => cstar (Sym2.map Sum.inl e)) i).degree u + s_set.card ≤
      (colorClassV (doubleStarGraph H a b) cstar i).degree (Sum.inl u) := by
  let cH : Sym2 W → Fin 2 := fun e => cstar (Sym2.map Sum.inl e)
  let Gstar := doubleStarGraph H a b
  let S_L : Finset (Sum W Bool) := ((colorClassV H cH i).neighborFinset u).image Sum.inl
  let S_R : Finset (Sum W Bool) := s_set.image Sum.inr
  have hdisj : Disjoint S_L S_R := by
    rw [Finset.disjoint_left]
    intro z hL hR
    rcases Finset.mem_image.mp hL with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hR with ⟨_, _, hcon⟩
    exact Sum.inr_ne_inl hcon
  have hsub : S_L ∪ S_R ⊆ (colorClassV Gstar cstar i).neighborFinset (Sum.inl u) := by
    intro z hz
    rw [Finset.mem_union] at hz
    rw [mem_neighborFinset, colorClassV_adj]
    rcases hz with hL | hR
    · rcases Finset.mem_image.mp hL with ⟨y, hy, rfl⟩
      rw [mem_neighborFinset, colorClassV_adj] at hy
      exact ⟨hy.1, hy.2⟩
    · rcases Finset.mem_image.mp hR with ⟨s, hsmem, rfl⟩
      exact ⟨hu, hs s hsmem⟩
  have hcardL : S_L.card = (colorClassV H cH i).degree u := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, SimpleGraph.card_neighborFinset_eq_degree]
  have hcardR : S_R.card = s_set.card := Finset.card_image_of_injective _ Sum.inr_injective
  have hsum : S_L.card + S_R.card = (S_L ∪ S_R).card := (Finset.card_union_of_disjoint hdisj).symm
  rw [← hcardL, ← hcardR, hsum]
  exact (Finset.card_le_card hsub).trans (by rw [SimpleGraph.card_neighborFinset_eq_degree])

private lemma doubleStar_vertex_dichotomy {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {a b u : W} (hu : u = a ∨ u = b)
    (cstar : Sym2 (Sum W Bool) → Fin 2)
    (hcstar : IsLinearColoringV (doubleStarGraph H a b) cstar) :
    let cH : Sym2 W → Fin 2 := fun e => cstar (Sym2.map Sum.inl e)
    let cf := cstar s(Sum.inl u, Sum.inr false)
    let ct := cstar s(Sum.inl u, Sum.inr true)
    (cf ≠ ct → BothLe1 H cH u) ∧
    (cf = ct → (colorClassV H cH cf).degree u = 0) := by
  let cH : Sym2 W → Fin 2 := fun e => cstar (Sym2.map Sum.inl e)
  let Gstar := doubleStarGraph H a b
  let cf := cstar s(Sum.inl u, Sum.inr false)
  let ct := cstar s(Sum.inl u, Sum.inr true)
  rw [isLinearColoringV_iff_degree] at hcstar
  refine ⟨fun hdiff i => ?_, fun hsame => ?_⟩
  · have hdeg2 : (colorClassV Gstar cstar i).degree (Sum.inl u) ≤ 2 := (hcstar i).2 (Sum.inl u)
    by_cases hicf : i = cf
    · have hle := colorClassV_doubleStar_deg_add_of_mem H hu cstar i ({false} : Finset Bool)
        (fun s hs => by rw [Finset.mem_singleton] at hs; subst hs; exact hicf.symm)
      rw [Finset.card_singleton] at hle
      dsimp only [cH, Gstar] at hle hdeg2 ⊢
      omega
    · have hict : i = ct := by dsimp only [cf, ct] at hdiff hicf ⊢; omega
      have hle := colorClassV_doubleStar_deg_add_of_mem H hu cstar i ({true} : Finset Bool)
        (fun s hs => by rw [Finset.mem_singleton] at hs; subst hs; exact hict.symm)
      rw [Finset.card_singleton] at hle
      dsimp only [cH, Gstar] at hle hdeg2 ⊢
      omega
  · have hdeg2 : (colorClassV Gstar cstar cf).degree (Sum.inl u) ≤ 2 := (hcstar cf).2 (Sum.inl u)
    have hle := colorClassV_doubleStar_deg_add_of_mem H hu cstar cf ({false, true} : Finset Bool)
      (fun s hs => by
        rcases Finset.mem_insert.mp hs with rfl | hst
        · rfl
        · rw [Finset.mem_singleton] at hst; subst hst; exact hsame.symm)
    have hcard : ({false, true} : Finset Bool).card = 2 := by
      rw [Finset.card_pair (fun h => by cases h)]
    rw [hcard] at hle
    dsimp only [cH, Gstar, cf] at hle hdeg2 ⊢
    omega

private lemma doubleStarGraph_c4_not_mono {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {a b : W} (hab : a ≠ b)
    (cstar : Sym2 (Sum W Bool) → Fin 2)
    (hcstar : IsLinearColoringV (doubleStarGraph H a b) cstar) (k : Fin 2) :
    ¬ (cstar s(Sum.inl a, Sum.inr false) = k ∧
       cstar s(Sum.inl a, Sum.inr true) = k ∧
       cstar s(Sum.inl b, Sum.inr false) = k ∧
       cstar s(Sum.inl b, Sum.inr true) = k) := by
  rintro ⟨haf, hat, hbf, hbt⟩
  let Gstar := doubleStarGraph H a b
  let Gc := colorClassV Gstar cstar k
  rw [isLinearColoringV_iff_degree] at hcstar
  have hadj1 : Gc.Adj (Sum.inl a) (Sum.inr false) := by
    rw [colorClassV_adj]
    exact ⟨show Gstar.Adj (Sum.inl a) (Sum.inr false) from Or.inl rfl, haf⟩
  have hadj2 : Gc.Adj (Sum.inr false) (Sum.inl b) := by
    rw [colorClassV_adj]
    exact ⟨show Gstar.Adj (Sum.inr false) (Sum.inl b) from Or.inr rfl,
      by rw [Sym2.eq_swap]; exact hbf⟩
  have hadj3 : Gc.Adj (Sum.inl b) (Sum.inr true) := by
    rw [colorClassV_adj]
    exact ⟨show Gstar.Adj (Sum.inl b) (Sum.inr true) from Or.inr rfl, hbt⟩
  have hadj4 : Gc.Adj (Sum.inr true) (Sum.inl a) := by
    rw [colorClassV_adj]
    exact ⟨show Gstar.Adj (Sum.inr true) (Sum.inl a) from Or.inl rfl,
      by rw [Sym2.eq_swap]; exact hat⟩
  let w : Gc.Walk (Sum.inl a) (Sum.inl a) :=
    Walk.cons hadj1 (Walk.cons hadj2 (Walk.cons hadj3 (Walk.cons hadj4 Walk.nil)))
  have hwcyc : w.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    have hs2 : ∀ {x1 y1 x2 y2 : Sum W Bool},
        (x1 ≠ x2 ∨ y1 ≠ y2) → (x1 ≠ y2 ∨ y1 ≠ x2) → s(x1, y1) ≠ s(x2, y2) := by
      intro x1 y1 x2 y2 h1 h2 heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases h1 with h | h <;> exact h rfl
      · rcases h2 with h | h <;> exact h rfl
    have hab_inl : (Sum.inl a : Sum W Bool) ≠ Sum.inl b := fun h => hab (Sum.inl.inj h)
    have hba_inl : (Sum.inl b : Sum W Bool) ≠ Sum.inl a := fun h => hab.symm (Sum.inl.inj h)
    have hft : (Sum.inr false : Sum W Bool) ≠ Sum.inr true := fun h => by cases h
    have htf : (Sum.inr true : Sum W Bool) ≠ Sum.inr false := fun h => by cases h
    have hnodup_edges : w.edges.Nodup := by
      dsimp only [w]
      simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_⟩
      · rintro (h | h | h)
        · exact hs2 (Or.inl Sum.inl_ne_inr) (Or.inl hab_inl) h
        · exact hs2 (Or.inl hab_inl) (Or.inl Sum.inl_ne_inr) h
        · exact hs2 (Or.inl Sum.inl_ne_inr) (Or.inr hft) h
      · rintro (h | h)
        · exact hs2 (Or.inl Sum.inr_ne_inl) (Or.inl hft) h
        · exact hs2 (Or.inl hft) (Or.inl Sum.inr_ne_inl) h
      · intro h
        exact hs2 (Or.inl Sum.inl_ne_inr) (Or.inl hba_inl) h
    have hnodup_supp : w.support.tail.Nodup := by
      dsimp only [w]
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_⟩
      · rintro (h | h | h)
        · exact Sum.inr_ne_inl h
        · exact hft h
        · exact Sum.inr_ne_inl h
      · rintro (h | h)
        · exact Sum.inl_ne_inr h
        · exact hba_inl h
      · intro h
        exact Sum.inr_ne_inl h
    exact ⟨hnodup_edges, by simp [w], hnodup_supp⟩
  exact (hcstar k).1 w hwcyc

private lemma doubleStarGraph_restrict_dichotomy {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {a b : W} (hab : a ≠ b)
    (cstar : Sym2 (Sum W Bool) → Fin 2)
    (hcstar : IsLinearColoringV (doubleStarGraph H a b) cstar) :
    let cH : Sym2 W → Fin 2 := fun e => cstar (Sym2.map Sum.inl e)
    IsLinearColoringV H cH ∧ DoubleStarCond H cH a b := by
  let cH : Sym2 W → Fin 2 := fun e => cstar (Sym2.map Sum.inl e)
  let Gstar := doubleStarGraph H a b
  have hcH : IsLinearColoringV H cH := by
    rw [isLinearColoringV_iff_degree] at hcstar ⊢
    intro i
    let f : colorClassV H cH i →g colorClassV Gstar cstar i :=
      { toFun := Sum.inl
        map_rel' := fun {x y} hxy => by
          rw [colorClassV_adj] at hxy ⊢
          exact ⟨hxy.1, hxy.2⟩ }
    refine ⟨isAcyclic_of_inj_hom f Sum.inl_injective (hcstar i).1, fun u => ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hle : ((colorClassV H cH i).neighborFinset u).card ≤
        ((colorClassV Gstar cstar i).neighborFinset (Sum.inl u)).card := by
      refine Finset.card_le_card_of_injOn Sum.inl ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hx
        exact Finset.mem_coe.mpr ((mem_neighborFinset _ (Sum.inl u) (Sum.inl x)).mpr (by
          rw [colorClassV_adj]
          exact ⟨hx.1, hx.2⟩))
      · intro x _ y _ hxy
        exact Sum.inl_injective hxy
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact hle.trans ((hcstar i).2 (Sum.inl u))
  refine ⟨hcH, ?_⟩
  obtain ⟨hadiff, hasame⟩ := doubleStar_vertex_dichotomy H (Or.inl rfl) cstar hcstar
  obtain ⟨hbdiff, hbsame⟩ := doubleStar_vertex_dichotomy H (Or.inr rfl) cstar hcstar
  let cfa := cstar s(Sum.inl a, Sum.inr false)
  let cta := cstar s(Sum.inl a, Sum.inr true)
  let cfb := cstar s(Sum.inl b, Sum.inr false)
  let ctb := cstar s(Sum.inl b, Sum.inr true)
  have hstar_b : StarProp H cH b := by
    by_cases hcb : cfb = ctb
    · exact Or.inr ⟨cfb, hbsame hcb⟩
    · exact Or.inl (hbdiff hcb)
  by_cases hca : cfa = cta
  · have hstar_a : StarProp H cH a := Or.inr ⟨cfa, hasame hca⟩
    by_cases hcb : cfb = ctb
    · have hne_k : cfb ≠ cfa := by
        intro heq
        exact doubleStarGraph_c4_not_mono H hab cstar hcstar cfa
          ⟨rfl, hca.symm, heq, hcb.symm.trans heq⟩
      have hcb' : cfb = 1 - cfa := by dsimp only [cfb, cfa] at hne_k ⊢; omega
      refine Or.inr (Or.inr ⟨cfa, hasame hca, ?_⟩)
      rw [← hcb']
      exact hbsame hcb
    · exact Or.inr (Or.inl ⟨hstar_a, hbdiff hcb⟩)
  · exact Or.inl ⟨hadiff hca, hstar_b⟩

end DoubleStarGadget

section Deg2ExtensionHelpers

private lemma extend_deg2_bichrom {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v u1 u2 : W}
    (hne : u1 ≠ u2) (h1 : H.Adj v u1) (h2 : H.Adj v u2)
    (honly : ∀ w, H.Adj v w → w = u1 ∨ w = u2)
    (c' : Sym2 {x : W // x ≠ v} → Fin 2)
    (hc' : IsLinearColoringV (H.induce ({x : W | x ≠ v} : Set W)) c')
    (hu1_both : BothLe1 (H.induce ({x : W | x ≠ v} : Set W)) c' ⟨u1, h1.ne'⟩)
    (hu2_deg : (H.induce ({x : W | x ≠ v} : Set W)).degree ⟨u2, h2.ne'⟩ ≤ 3) :
    ∃ c : Sym2 W → Fin 2,
      IsLinearColoringV H c ∧
      (∀ i : Fin 2, (colorClassV H c i).degree v = 1) ∧
      (∃ j : Fin 2, (colorClassV H c j).degree u1 ≤ 1) ∧
      (∀ (z : W) (hzv : z ≠ v), ¬ H.Adj v z → ∀ i : Fin 2,
        (colorClassV H c i).degree z =
          (colorClassV (H.induce ({x : W | x ≠ v} : Set W)) c' i).degree ⟨z, hzv⟩) := by
  obtain ⟨c2, hc2⟩ := exists_le_one_color_of_deg_le_three _ c' hu2_deg
  let i1 : Fin 2 := 1 - c2
  let col : W → Fin 2 := fun w => if w = u1 then i1 else c2
  let c := extendColoring v c' col
  have hdiff : i1 ≠ c2 := opp_fin2_ne c2
  have hc : IsLinearColoringV H c :=
    isLinearColoringV_extend_deg2_diff H hne h1 h2 honly c' hc' i1 c2 hdiff (hu1_both i1) hc2
  refine ⟨c, hc, degree_colorClassV_extend_deg2_diff_at_v H hne h1 h2 honly c' i1 c2 hdiff, ?_, ?_⟩
  · refine ⟨c2, ?_⟩
    have hcolu1 : col u1 ≠ c2 := by
      dsimp only [col]
      rw [if_pos rfl]
      exact hdiff
    rw [degree_colorClassV_extend_of_adj_ne_col H h1.ne' c' col c2 hcolu1]
    exact hu1_both c2
  · intro z hzv hnadj i
    exact degree_colorClassV_extend_of_not_adj H hzv hnadj c' col i

private lemma extend_deg2_avoid_opp {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v u1 u2 : W}
    (hne : u1 ≠ u2) (h1 : H.Adj v u1) (h2 : H.Adj v u2)
    (honly : ∀ w, H.Adj v w → w = u1 ∨ w = u2)
    (c' : Sym2 {x : W // x ≠ v} → Fin 2)
    (hc' : IsLinearColoringV (H.induce ({x : W | x ≠ v} : Set W)) c')
    (k : Fin 2)
    (hu1_zero : (colorClassV (H.induce ({x : W | x ≠ v} : Set W)) c' k).degree ⟨u1, h1.ne'⟩ = 0)
    (hu2_deg : (H.induce ({x : W | x ≠ v} : Set W)).degree ⟨u2, h2.ne'⟩ ≤ 3) :
    ∃ c : Sym2 W → Fin 2,
      IsLinearColoringV H c ∧
      (colorClassV H c (1 - k)).degree v ≠ 2 ∧
      (colorClassV H c k).degree u1 = 1 ∧
      (∀ (z : W) (hzv : z ≠ v), ¬ H.Adj v z → ∀ i : Fin 2,
        (colorClassV H c i).degree z =
          (colorClassV (H.induce ({x : W | x ≠ v} : Set W)) c' i).degree ⟨z, hzv⟩) := by
  obtain ⟨c2, hc2⟩ := exists_le_one_color_of_deg_le_three _ c' hu2_deg
  by_cases hck : c2 = k
  · subst hck
    let c := extendColoring v c' (fun _ => c2)
    have hnr : ¬ (colorClassV (H.induce ({x : W | x ≠ v} : Set W)) c' c2).Reachable
        ⟨u1, h1.ne'⟩ ⟨u2, h2.ne'⟩ :=
      not_reachable_of_degree_zero hu1_zero (fun h => hne (congrArg Subtype.val h))
    have hc : IsLinearColoringV H c :=
      isLinearColoringV_extend_deg2_same H hne h1 h2 honly c' hc' c2
        (by rw [hu1_zero]; omega) hc2 hnr
    refine ⟨c, hc, ?_, ?_, ?_⟩
    · rw [degree_colorClassV_extend_deg2_opp_at_v]
      omega
    · rw [degree_colorClassV_extend_of_adj_eq_col H h1 c' _ c2 rfl, hu1_zero]
    · intro z hzv hnadj i
      exact degree_colorClassV_extend_of_not_adj H hzv hnadj c' _ i
  · let col : W → Fin 2 := fun w => if w = u1 then k else c2
    let c := extendColoring v c' col
    have hdiff : k ≠ c2 := fun h => hck h.symm
    have hc : IsLinearColoringV H c :=
      isLinearColoringV_extend_deg2_diff H hne h1 h2 honly c' hc' k c2 hdiff
        (by rw [hu1_zero]; omega) hc2
    refine ⟨c, hc, ?_, ?_, ?_⟩
    · have hv1 := degree_colorClassV_extend_deg2_diff_at_v H hne h1 h2 honly c' k c2 hdiff (1 - k)
      change (colorClassV H c (1 - k)).degree v = 1 at hv1
      omega
    · have hcolu1 : col u1 = k := by dsimp only [col]; exact if_pos rfl
      rw [degree_colorClassV_extend_of_adj_eq_col H h1 c' col k hcolu1, hu1_zero]
    · intro z hzv hnadj i
      exact degree_colorClassV_extend_of_not_adj H hzv hnadj c' col i

private lemma extend_deg2_of_star_any {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v u1 u2 : W}
    (hne : u1 ≠ u2) (h1 : H.Adj v u1) (h2 : H.Adj v u2)
    (honly : ∀ w, H.Adj v w → w = u1 ∨ w = u2)
    (c' : Sym2 {x : W // x ≠ v} → Fin 2)
    (hc' : IsLinearColoringV (H.induce ({x : W | x ≠ v} : Set W)) c')
    (hstar : StarProp (H.induce ({x : W | x ≠ v} : Set W)) c' ⟨u1, h1.ne'⟩)
    (hu2_deg : (H.induce ({x : W | x ≠ v} : Set W)).degree ⟨u2, h2.ne'⟩ ≤ 3) :
    ∃ c : Sym2 W → Fin 2,
      IsLinearColoringV H c ∧
      (∀ (z : W) (hzv : z ≠ v), ¬ H.Adj v z → ∀ i : Fin 2,
        (colorClassV H c i).degree z =
          (colorClassV (H.induce ({x : W | x ≠ v} : Set W)) c' i).degree ⟨z, hzv⟩) := by
  rcases hstar with hboth | ⟨k, hzero⟩
  · obtain ⟨c, hc, _, _, hinv⟩ := extend_deg2_bichrom H hne h1 h2 honly c' hc' hboth hu2_deg
    exact ⟨c, hc, hinv⟩
  · obtain ⟨c, hc, _, _, hinv⟩ := extend_deg2_avoid_opp H hne h1 h2 honly c' hc' k hzero hu2_deg
    exact ⟨c, hc, hinv⟩

private lemma extend_deg2_of_le1_and_star {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v u1 u2 : W}
    (hne : u1 ≠ u2) (h1 : H.Adj v u1) (h2 : H.Adj v u2)
    (honly : ∀ w, H.Adj v w → w = u1 ∨ w = u2)
    (c' : Sym2 {x : W // x ≠ v} → Fin 2)
    (hc' : IsLinearColoringV (H.induce ({x : W | x ≠ v} : Set W)) c')
    {j : Fin 2}
    (hu1_j : (colorClassV (H.induce ({x : W | x ≠ v} : Set W)) c' j).degree ⟨u1, h1.ne'⟩ ≤ 1)
    (hu2_star : StarProp (H.induce ({x : W | x ≠ v} : Set W)) c' ⟨u2, h2.ne'⟩) :
    ∃ c : Sym2 W → Fin 2,
      IsLinearColoringV H c ∧
      (∀ (z : W) (hzv : z ≠ v), ¬ H.Adj v z → ∀ i : Fin 2,
        (colorClassV H c i).degree z =
          (colorClassV (H.induce ({x : W | x ≠ v} : Set W)) c' i).degree ⟨z, hzv⟩) := by
  rcases hu2_star with hu2_both | ⟨k2, hu2_zero⟩
  · let col : W → Fin 2 := fun w => if w = u1 then j else 1 - j
    let c := extendColoring v c' col
    have hdiff : j ≠ 1 - j := (opp_fin2_ne j).symm
    have hc : IsLinearColoringV H c :=
      isLinearColoringV_extend_deg2_diff H hne h1 h2 honly c' hc' j (1 - j) hdiff hu1_j (hu2_both (1 - j))
    exact ⟨c, hc, fun z hzv hnadj i => degree_colorClassV_extend_of_not_adj H hzv hnadj c' col i⟩
  · by_cases hkj : k2 = j
    · subst hkj
      let c := extendColoring v c' (fun _ => k2)
      have hnr : ¬ (colorClassV (H.induce ({x : W | x ≠ v} : Set W)) c' k2).Reachable
          ⟨u1, h1.ne'⟩ ⟨u2, h2.ne'⟩ := by
        intro hreach
        exact not_reachable_of_degree_zero hu2_zero
          (fun h => hne (congrArg Subtype.val h).symm) hreach.symm
      have hc : IsLinearColoringV H c :=
        isLinearColoringV_extend_deg2_same H hne h1 h2 honly c' hc' k2 hu1_j (by rw [hu2_zero]; omega) hnr
      exact ⟨c, hc, fun z hzv hnadj i => degree_colorClassV_extend_of_not_adj H hzv hnadj c' _ i⟩
    · let col : W → Fin 2 := fun w => if w = u1 then j else k2
      let c := extendColoring v c' col
      have hdiff : j ≠ k2 := fun h => hkj h.symm
      have hc : IsLinearColoringV H c :=
        isLinearColoringV_extend_deg2_diff H hne h1 h2 honly c' hc' j k2 hdiff hu1_j (by rw [hu2_zero]; omega)
      exact ⟨c, hc, fun z hzv hnadj i => degree_colorClassV_extend_of_not_adj H hzv hnadj c' col i⟩

end Deg2ExtensionHelpers

section AbstractTwinC4Layer

private lemma abstract_common_nbr_deg4_coloring {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : IsDegenerateV H 2) (hmax : H.maxDegree ≤ 4)
    (hsub : ∀ (U : Type) [Fintype U] [DecidableEq U] (K : SimpleGraph U) [DecidableRel K.Adj],
      Fintype.card U ≤ Fintype.card W → IsDegenerateV K 2 → K.maxDegree ≤ 4 → HasTwoLF K)
    {p w x : W} (hp2 : H.degree p = 2) (hw2 : H.degree w = 2)
    (hpw : p ≠ w) (hnpw : ¬ H.Adj p w)
    (hpx : H.Adj p x) (hwx : H.Adj w x) (hx_le3 : H.degree x ≤ 3) :
    ∃ c : Sym2 W → Fin 2, IsLinearColoringV H c ∧
      (∀ i : Fin 2, (colorClassV H c i).degree w = 1) := by
  let Sp := ({z : W | z ≠ p} : Set W)
  let Vp := {z : W // z ∈ Sp}
  let Hp := H.induce Sp
  let wp : Vp := ⟨w, hpw.symm⟩
  let xp : Vp := ⟨x, hpx.ne'⟩
  let S4 := ({z : Vp | z ≠ wp} : Set Vp)
  let V4 := {z : Vp // z ∈ S4}
  let H4 := Hp.induce S4
  let x4 : V4 := ⟨xp, fun h => hwx.ne' (congrArg Subtype.val h)⟩
  have hcard4 : Fintype.card V4 ≤ Fintype.card W := by
    have h1 : Fintype.card Vp + 1 = Fintype.card W := card_subtype_ne_add_one_set p
    have h2 : Fintype.card V4 + 1 = Fintype.card Vp := card_subtype_ne_add_one_set wp
    omega
  have hdegp : IsDegenerateV Hp 2 := isDegenerateV_induce H hdeg Sp
  have hdeg4 : IsDegenerateV H4 2 := isDegenerateV_induce Hp hdegp S4
  have hmaxp : Hp.maxDegree ≤ 4 := (maxDegree_induce_le H Sp).trans hmax
  have hmax4 : H4.maxDegree ≤ 4 := (maxDegree_induce_le Hp S4).trans hmaxp
  obtain ⟨c4, hc4⟩ := hsub V4 H4 hcard4 hdeg4 hmax4
  have hdeg_xp : Hp.degree xp + 1 = H.degree x := degree_induce_ne_add_one_set H hpx
  have hwxp : Hp.Adj wp xp := hwx
  have hdeg_x4_eq : H4.degree x4 + 1 = Hp.degree xp := degree_induce_ne_add_one_set Hp hwxp
  have hdeg_x4 : H4.degree x4 ≤ 1 := by omega
  obtain ⟨kx, hkx_zero, hkx_opp⟩ := exists_zero_color_of_deg_le_one H4 c4 hdeg_x4
  have hdeg_wp : Hp.degree wp = 2 := by
    rw [degree_induce_ne_of_not_adj H hpw.symm hnpw, hw2]
  obtain ⟨y2p, hxy2p, hwy2p, honly_wp⟩ := exists_pair_from_adj_deg_two Hp hdeg_wp hwxp
  have hy2p_deg : H4.degree ⟨y2p, hwy2p.ne'⟩ ≤ 3 := by
    have h1y : H4.degree ⟨y2p, hwy2p.ne'⟩ + 1 = Hp.degree y2p := degree_induce_ne_add_one_set Hp hwy2p
    have hmax_y : Hp.degree y2p ≤ 4 := (Hp.degree_le_maxDegree y2p).trans hmaxp
    omega
  obtain ⟨cy2, hcy2⟩ := exists_le_one_color_of_deg_le_three H4 c4 hy2p_deg
  have hw_bichrom : ∃ cp : Sym2 Vp → Fin 2, IsLinearColoringV Hp cp ∧
      (∀ i : Fin 2, (colorClassV Hp cp i).degree wp = 1) ∧
      ((colorClassV Hp cp kx).degree xp = 0 ∨ BothLe1 Hp cp xp) := by
    by_cases hcy : cy2 = kx
    · subst hcy
      let colw : Vp → Fin 2 := fun z => if z = xp then 1 - cy2 else cy2
      let cp := extendColoring wp c4 colw
      have hdiff : 1 - cy2 ≠ cy2 := opp_fin2_ne cy2
      have hcp : IsLinearColoringV Hp cp :=
        isLinearColoringV_extend_deg2_diff Hp hxy2p hwxp hwy2p honly_wp c4 hc4
          (1 - cy2) cy2 hdiff hkx_opp hcy2
      refine ⟨cp, hcp,
        degree_colorClassV_extend_deg2_diff_at_v Hp hxy2p hwxp hwy2p honly_wp c4 (1 - cy2) cy2 hdiff,
        Or.inl ?_⟩
      have hcolx : colw xp ≠ cy2 := by dsimp only [colw]; rw [if_pos rfl]; exact hdiff
      rw [degree_colorClassV_extend_of_adj_ne_col Hp hwxp.ne' c4 colw cy2 hcolx]
      exact hkx_zero
    · let colw : Vp → Fin 2 := fun z => if z = xp then kx else cy2
      let cp := extendColoring wp c4 colw
      have hdiff : kx ≠ cy2 := fun h => hcy h.symm
      have hcp : IsLinearColoringV Hp cp :=
        isLinearColoringV_extend_deg2_diff Hp hxy2p hwxp hwy2p honly_wp c4 hc4
          kx cy2 hdiff (by rw [hkx_zero]; omega) hcy2
      refine ⟨cp, hcp,
        degree_colorClassV_extend_deg2_diff_at_v Hp hxy2p hwxp hwy2p honly_wp c4 kx cy2 hdiff,
        Or.inr fun i => ?_⟩
      by_cases hik : i = kx
      · subst hik
        have hcolx : colw xp = i := by dsimp only [colw]; exact if_pos rfl
        rw [degree_colorClassV_extend_of_adj_eq_col Hp hwxp c4 colw i hcolx, hkx_zero]
      · have hcolx : colw xp ≠ i := by
          dsimp only [colw]; rw [if_pos rfl]; exact fun h => hik h.symm
        have hiopp : i = 1 - kx := by omega
        subst hiopp
        rw [degree_colorClassV_extend_of_adj_ne_col Hp hwxp.ne' c4 colw (1 - kx) hcolx]
        exact hkx_opp
  rcases hw_bichrom with ⟨cp, hcp, hwp_deg, hxp_cond⟩
  obtain ⟨x2, hxx2, hpx2, honly_p⟩ := exists_pair_from_adj_deg_two H hp2 hpx
  have hx2p_deg : Hp.degree ⟨x2, hpx2.ne'⟩ ≤ 3 := by
    have h1x2 : Hp.degree ⟨x2, hpx2.ne'⟩ + 1 = H.degree x2 := degree_induce_ne_add_one_set H hpx2
    have hmax_x2 : H.degree x2 ≤ 4 := (H.degree_le_maxDegree x2).trans hmax
    omega
  rcases hxp_cond with hx_zero | hx_both
  · obtain ⟨c, hc, _, _, hinv⟩ :=
      extend_deg2_avoid_opp H hxx2 hpx hpx2 honly_p cp hcp kx hx_zero hx2p_deg
    refine ⟨c, hc, fun i => ?_⟩
    rw [hinv w hpw.symm hnpw i]
    exact hwp_deg i
  · obtain ⟨c, hc, _, _, hinv⟩ :=
      extend_deg2_bichrom H hxx2 hpx hpx2 honly_p cp hcp hx_both hx2p_deg
    refine ⟨c, hc, fun i => ?_⟩
    rw [hinv w hpw.symm hnpw i]
    exact hwp_deg i

private lemma abstract_opp_deg3_coloring {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : IsDegenerateV H 2) (hmax : H.maxDegree ≤ 4)
    (hsub : ∀ (U : Type) [Fintype U] [DecidableEq U] (K : SimpleGraph U) [DecidableRel K.Adj],
      Fintype.card U ≤ Fintype.card W → IsDegenerateV K 2 → K.maxDegree ≤ 4 → HasTwoLF K)
    {p w x1 y1 : W} (hp2 : H.degree p = 2) (hw2 : H.degree w = 2)
    (hpw : p ≠ w) (hnpw : ¬ H.Adj p w)
    (hpx1 : H.Adj p x1) (hwy1 : H.Adj w y1)
    (hnwx1 : ¬ H.Adj w x1)
    (hxy : x1 ≠ y1) (hx1_le3 : H.degree x1 ≤ 3) (hy1_le3 : H.degree y1 ≤ 3) :
    ∃ c : Sym2 W → Fin 2, IsLinearColoringV H c ∧
      ¬ (∃ a : Fin 2, (colorClassV H c a).degree p = 2 ∧ (colorClassV H c a).degree w = 2) := by
  have hx1w : x1 ≠ w := fun h => hnpw (h ▸ hpx1)
  have hy1p : y1 ≠ p := fun h => hnpw (h ▸ hwy1.symm)
  let Sp := ({z : W | z ≠ p} : Set W)
  let Vp := {z : W // z ∈ Sp}
  let Hp := H.induce Sp
  let wp : Vp := ⟨w, hpw.symm⟩
  let x1p : Vp := ⟨x1, hpx1.ne'⟩
  let y1p : Vp := ⟨y1, hy1p⟩
  let S4 := ({z : Vp | z ≠ wp} : Set Vp)
  let V4 := {z : Vp // z ∈ S4}
  let H4 := Hp.induce S4
  let x1_4 : V4 := ⟨x1p, fun h => hx1w (congrArg Subtype.val h)⟩
  let y1_4 : V4 := ⟨y1p, fun h => hwy1.ne' (congrArg Subtype.val h)⟩
  have hyx4 : y1_4 ≠ x1_4 := fun h => hxy.symm (congrArg Subtype.val (congrArg Subtype.val h))
  have hdegp : IsDegenerateV Hp 2 := isDegenerateV_induce H hdeg Sp
  have hdeg4 : IsDegenerateV H4 2 := isDegenerateV_induce Hp hdegp S4
  have hmaxp : Hp.maxDegree ≤ 4 := (maxDegree_induce_le H Sp).trans hmax
  have hmax4 : H4.maxDegree ≤ 4 := (maxDegree_induce_le Hp S4).trans hmaxp
  have hx1p_le : Hp.degree x1p ≤ 2 := by
    have h1 : Hp.degree x1p + 1 = H.degree x1 := degree_induce_ne_add_one_set H hpx1
    omega
  have hx1_4_le : H4.degree x1_4 ≤ 2 := (degree_induce_le Hp S4 x1_4).trans hx1p_le
  have hwy1p : Hp.Adj wp y1p := hwy1
  have hy1_4_le : H4.degree y1_4 ≤ 2 := by
    have h1 : H4.degree y1_4 + 1 = Hp.degree y1p := degree_induce_ne_add_one_set Hp hwy1p
    have h2 : Hp.degree y1p ≤ H.degree y1 := degree_induce_le H Sp y1p
    omega
  let Gstar := doubleStarGraph H4 y1_4 x1_4
  have hcard_star : Fintype.card (Sum V4 Bool) ≤ Fintype.card W := by
    have h1 : Fintype.card Vp + 1 = Fintype.card W := card_subtype_ne_add_one_set p
    have h2 : Fintype.card V4 + 1 = Fintype.card Vp := card_subtype_ne_add_one_set wp
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  have hdeg_star : IsDegenerateV Gstar 2 := isDegenerateV_doubleStarGraph H4 hdeg4
  have hmax_star : Gstar.maxDegree ≤ 4 :=
    doubleStarGraph_maxDegree_le H4 hmax4 hy1_4_le hx1_4_le
  obtain ⟨cstar, hcstar⟩ := hsub (Sum V4 Bool) Gstar hcard_star hdeg_star hmax_star
  obtain ⟨hc4, hcond⟩ := doubleStarGraph_restrict_dichotomy H4 hyx4 cstar hcstar
  let c4 : Sym2 V4 → Fin 2 := fun e => cstar (Sym2.map Sum.inl e)
  have hdeg_wp : Hp.degree wp = 2 := by
    rw [degree_induce_ne_of_not_adj H hpw.symm hnpw, hw2]
  obtain ⟨y2p, hy12p, hwy2p, honly_wp⟩ := exists_pair_from_adj_deg_two Hp hdeg_wp hwy1p
  have hy2p_deg : H4.degree ⟨y2p, hwy2p.ne'⟩ ≤ 3 := by
    have h1y : H4.degree ⟨y2p, hwy2p.ne'⟩ + 1 = Hp.degree y2p := degree_induce_ne_add_one_set Hp hwy2p
    have hmax_y : Hp.degree y2p ≤ 4 := (Hp.degree_le_maxDegree y2p).trans hmaxp
    omega
  obtain ⟨x2, hx12, hpx2, honly_p⟩ := exists_pair_from_adj_deg_two H hp2 hpx1
  have hx2p_deg : Hp.degree ⟨x2, hpx2.ne'⟩ ≤ 3 := by
    have h1x : Hp.degree ⟨x2, hpx2.ne'⟩ + 1 = H.degree x2 := degree_induce_ne_add_one_set H hpx2
    have hmax_x : H.degree x2 ≤ 4 := (H.degree_le_maxDegree x2).trans hmax
    omega
  have hx1pw : x1p ≠ wp := fun h => hx1w (congrArg Subtype.val h)
  have hnwpx1 : ¬ Hp.Adj wp x1p := hnwx1
  rcases hcond with ⟨hy_both, hx_star⟩ | ⟨hy_star, hx_both⟩ | ⟨k, hy_zero, hx_opp_zero⟩
  · obtain ⟨cp, hcp, hw_bichrom, _, hinv_w⟩ :=
      extend_deg2_bichrom Hp hy12p hwy1p hwy2p honly_wp c4 hc4 hy_both hy2p_deg
    have hx_star_p : StarProp Hp cp x1p := by
      rcases hx_star with hx_b | ⟨kx, hkx⟩
      · exact Or.inl (fun i => by rw [hinv_w x1p hx1pw hnwpx1 i]; exact hx_b i)
      · exact Or.inr ⟨kx, by rw [hinv_w x1p hx1pw hnwpx1 kx]; exact hkx⟩
    obtain ⟨c, hc, hinv_p⟩ :=
      extend_deg2_of_star_any H hx12 hpx1 hpx2 honly_p cp hcp hx_star_p hx2p_deg
    refine ⟨c, hc, ?_⟩
    rintro ⟨a, _, haw⟩
    have ha1 := hinv_p w hpw.symm hnpw a
    rw [hw_bichrom a] at ha1
    omega
  · obtain ⟨cp, hcp, hinv_w⟩ :=
      extend_deg2_of_star_any Hp hy12p hwy1p hwy2p honly_wp c4 hc4 hy_star hy2p_deg
    have hx_both_p : BothLe1 Hp cp x1p := fun i => by
      rw [hinv_w x1p hx1pw hnwpx1 i]
      exact hx_both i
    obtain ⟨c, hc, hp_bichrom, _, _⟩ :=
      extend_deg2_bichrom H hx12 hpx1 hpx2 honly_p cp hcp hx_both_p hx2p_deg
    refine ⟨c, hc, ?_⟩
    rintro ⟨a, hap, _⟩
    have ha1 := hp_bichrom a
    omega
  · obtain ⟨cp, hcp, hw_ne2, _, hinv_w⟩ :=
      extend_deg2_avoid_opp Hp hy12p hwy1p hwy2p honly_wp c4 hc4 k hy_zero hy2p_deg
    have hx_zero_p : (colorClassV Hp cp (1 - k)).degree x1p = 0 := by
      rw [hinv_w x1p hx1pw hnwpx1 (1 - k)]
      exact hx_opp_zero
    obtain ⟨c, hc, hp_ne2, _, hinv_p⟩ :=
      extend_deg2_avoid_opp H hx12 hpx1 hpx2 honly_p cp hcp (1 - k) hx_zero_p hx2p_deg
    refine ⟨c, hc, ?_⟩
    rintro ⟨a, hap, haw⟩
    by_cases hak : a = k
    · subst hak
      rw [opp_fin2_opp] at hp_ne2
      exact hp_ne2 hap
    · have haopp : a = 1 - k := by omega
      subst haopp
      rw [hinv_p w hpw.symm hnpw (1 - k)] at haw
      exact hw_ne2 haw

private lemma abstract_common_nbr_outer_deg4_coloring {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : IsDegenerateV H 2) (hmax : H.maxDegree ≤ 4)
    (hsub : ∀ (U : Type) [Fintype U] [DecidableEq U] (K : SimpleGraph U) [DecidableRel K.Adj],
      Fintype.card U ≤ Fintype.card W → IsDegenerateV K 2 → K.maxDegree ≤ 4 → HasTwoLF K)
    {p w x x2 : W} (hp2 : H.degree p = 2) (hw2 : H.degree w = 2)
    (hpw : p ≠ w) (hnpw : ¬ H.Adj p w)
    (hpx : H.Adj p x) (hwx : H.Adj w x)
    (hpx2 : H.Adj p x2) (hnwx2 : ¬ H.Adj w x2) (hxx2 : x ≠ x2) (hx2_le3 : H.degree x2 ≤ 3) :
    ∃ c : Sym2 W → Fin 2, IsLinearColoringV H c ∧
      ¬ (∃ a : Fin 2, (colorClassV H c a).degree p = 2 ∧ (colorClassV H c a).degree w = 2) := by
  have hx2w : x2 ≠ w := fun h => hnpw (h ▸ hpx2)
  let Sp := ({z : W | z ≠ p} : Set W)
  let Vp := {z : W // z ∈ Sp}
  let Hp := H.induce Sp
  let wp : Vp := ⟨w, hpw.symm⟩
  let xp : Vp := ⟨x, hpx.ne'⟩
  let x2p : Vp := ⟨x2, hpx2.ne'⟩
  let S4 := ({z : Vp | z ≠ wp} : Set Vp)
  let V4 := {z : Vp // z ∈ S4}
  let H4 := Hp.induce S4
  let x4 : V4 := ⟨xp, fun h => hwx.ne' (congrArg Subtype.val h)⟩
  let x2_4 : V4 := ⟨x2p, fun h => hx2w (congrArg Subtype.val h)⟩
  have hxx2_4 : x4 ≠ x2_4 := fun h => hxx2 (congrArg Subtype.val (congrArg Subtype.val h))
  have hdegp : IsDegenerateV Hp 2 := isDegenerateV_induce H hdeg Sp
  have hdeg4 : IsDegenerateV H4 2 := isDegenerateV_induce Hp hdegp S4
  have hmaxp : Hp.maxDegree ≤ 4 := (maxDegree_induce_le H Sp).trans hmax
  have hmax4 : H4.maxDegree ≤ 4 := (maxDegree_induce_le Hp S4).trans hmaxp
  have hwxp : Hp.Adj wp xp := hwx
  have hx_4_le : H4.degree x4 ≤ 2 := by
    have h1 : Hp.degree xp + 1 = H.degree x := degree_induce_ne_add_one_set H hpx
    have h2 : H4.degree x4 + 1 = Hp.degree xp := degree_induce_ne_add_one_set Hp hwxp
    have hmx : H.degree x ≤ 4 := (H.degree_le_maxDegree x).trans hmax
    omega
  have hx2_4_le : H4.degree x2_4 ≤ 2 := by
    have h1 : Hp.degree x2p + 1 = H.degree x2 := degree_induce_ne_add_one_set H hpx2
    have h2 : H4.degree x2_4 ≤ Hp.degree x2p := degree_induce_le Hp S4 x2_4
    omega
  let Gstar := doubleStarGraph H4 x4 x2_4
  have hcard_star : Fintype.card (Sum V4 Bool) ≤ Fintype.card W := by
    have h1 : Fintype.card Vp + 1 = Fintype.card W := card_subtype_ne_add_one_set p
    have h2 : Fintype.card V4 + 1 = Fintype.card Vp := card_subtype_ne_add_one_set wp
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  have hdeg_star : IsDegenerateV Gstar 2 := isDegenerateV_doubleStarGraph H4 hdeg4
  have hmax_star : Gstar.maxDegree ≤ 4 :=
    doubleStarGraph_maxDegree_le H4 hmax4 hx_4_le hx2_4_le
  obtain ⟨cstar, hcstar⟩ := hsub (Sum V4 Bool) Gstar hcard_star hdeg_star hmax_star
  obtain ⟨hc4, hcond⟩ := doubleStarGraph_restrict_dichotomy H4 hxx2_4 cstar hcstar
  let c4 : Sym2 V4 → Fin 2 := fun e => cstar (Sym2.map Sum.inl e)
  have hdeg_wp : Hp.degree wp = 2 := by
    rw [degree_induce_ne_of_not_adj H hpw.symm hnpw, hw2]
  obtain ⟨y2p, hxy2p, hwy2p, honly_wp⟩ := exists_pair_from_adj_deg_two Hp hdeg_wp hwxp
  have hy2p_deg : H4.degree ⟨y2p, hwy2p.ne'⟩ ≤ 3 := by
    have h1y : H4.degree ⟨y2p, hwy2p.ne'⟩ + 1 = Hp.degree y2p := degree_induce_ne_add_one_set Hp hwy2p
    have hmax_y : Hp.degree y2p ≤ 4 := (Hp.degree_le_maxDegree y2p).trans hmaxp
    omega
  have honly_p : ∀ z : W, H.Adj p z → z = x ∨ z = x2 := by
    obtain ⟨u2, hxu2, hpu2, ho⟩ := exists_pair_from_adj_deg_two H hp2 hpx
    intro z hz
    rcases (ho x2) hpx2 with h21 | h22
    · exact False.elim (hxx2 h21.symm)
    · rcases ho z hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr h22.symm
  have hx2pw : x2p ≠ wp := fun h => hx2w (congrArg Subtype.val h)
  have hnwpx2 : ¬ Hp.Adj wp x2p := hnwx2
  have hsplit : (BothLe1 H4 c4 x4 ∧ StarProp H4 c4 x2_4) ∨
      (∃ kx : Fin 2, (colorClassV H4 c4 kx).degree x4 = 0 ∧
        (colorClassV H4 c4 (1 - kx)).degree x2_4 ≤ 1) := by
    rcases hcond with ⟨hb, hs⟩ | ⟨hs, hb⟩ | ⟨kx, hkx, hkx2⟩
    · exact Or.inl ⟨hb, hs⟩
    · rcases hs with hbx | ⟨kx, hkx⟩
      · exact Or.inl ⟨hbx, Or.inl hb⟩
      · exact Or.inr ⟨kx, hkx, hb (1 - kx)⟩
    · exact Or.inr ⟨kx, hkx, by rw [hkx2]; omega⟩
  rcases hsplit with ⟨hx_both, hx2_star⟩ | ⟨kx, hkx_zero, hkx2_le1⟩
  · obtain ⟨cp, hcp, hw_bichrom, ⟨j, hxj⟩, hinv_w⟩ :=
      extend_deg2_bichrom Hp hxy2p hwxp hwy2p honly_wp c4 hc4 hx_both hy2p_deg
    have hx2_star_p : StarProp Hp cp x2p := by
      rcases hx2_star with hb2 | ⟨k2, hk2⟩
      · exact Or.inl (fun i => by rw [hinv_w x2p hx2pw hnwpx2 i]; exact hb2 i)
      · exact Or.inr ⟨k2, by rw [hinv_w x2p hx2pw hnwpx2 k2]; exact hk2⟩
    obtain ⟨c, hc, hinv_p⟩ :=
      extend_deg2_of_le1_and_star H hxx2 hpx hpx2 honly_p cp hcp hxj hx2_star_p
    refine ⟨c, hc, ?_⟩
    rintro ⟨a, _, haw⟩
    have ha1 := hinv_p w hpw.symm hnpw a
    rw [hw_bichrom a] at ha1
    omega
  · obtain ⟨cp, hcp, _, hx_one, hinv_w⟩ :=
      extend_deg2_avoid_opp Hp hxy2p hwxp hwy2p honly_wp c4 hc4 kx hkx_zero hy2p_deg
    have hx2_le1_p : (colorClassV Hp cp (1 - kx)).degree x2p ≤ 1 := by
      rw [hinv_w x2p hx2pw hnwpx2 (1 - kx)]
      exact hkx2_le1
    have hdiff : kx ≠ 1 - kx := (opp_fin2_ne kx).symm
    let col : W → Fin 2 := fun z => if z = x then kx else 1 - kx
    let c := extendColoring p cp col
    have hc : IsLinearColoringV H c :=
      isLinearColoringV_extend_deg2_diff H hxx2 hpx hpx2 honly_p cp hcp
        kx (1 - kx) hdiff (by rw [hx_one]) hx2_le1_p
    have hp_deg1 := degree_colorClassV_extend_deg2_diff_at_v H hxx2 hpx hpx2 honly_p cp kx (1 - kx) hdiff
    refine ⟨c, hc, ?_⟩
    rintro ⟨a, hap, _⟩
    have ha1 : (colorClassV H c a).degree p = 1 := hp_deg1 a
    omega

end AbstractTwinC4Layer

section TwinC4OuterTheorems

/-- Every outer neighbor of `p` (a deg-4 vertex with deg-2 neighbors `v1, v2`) has degree `3` or `4`. -/
lemma outer_nbr_deg_three_or_four {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p v1 v2 x : V} (hp4 : G.degree p = 4) (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hpv2 : G.Adj p v2) (h12 : v1 ≠ v2)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) :
    G.degree x = 3 ∨ G.degree x = 4 := by
  have hmax : G.degree x ≤ 4 := (G.degree_le_maxDegree x).trans hmin.2.1
  have hmin2 : 2 ≤ G.degree x := min_deg_ge_two hmin x
  by_cases hxdeg2 : G.degree x = 2
  · exfalso
    let T := (G.neighborFinset p).filter (fun z => G.degree z = 2)
    have hpair_sub : ({v1, v2} : Finset V) ⊆ T := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzv2
      · exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G p _).mpr hpv1, hv1⟩
      · rw [Finset.mem_singleton] at hzv2
        subst hzv2
        exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G p _).mpr hpv2, hv2⟩
    have hge2 : 2 ≤ T.card := by
      have hcard_pair : ({v1, v2} : Finset V).card = 2 := Finset.card_pair h12
      exact hcard_pair ▸ Finset.card_le_card hpair_sub
    have hT2 : T.card = 2 := pivot_deg2_card_eq_two hmin hp4 hge2
    have hTeq : ({v1, v2} : Finset V) = T :=
      Finset.eq_of_subset_of_card_le hpair_sub (by rw [hT2, Finset.card_pair h12])
    have hxT : x ∈ T := Finset.mem_filter.mpr ⟨(mem_neighborFinset G p x).mpr hpx, hxdeg2⟩
    rw [← hTeq] at hxT
    rcases Finset.mem_insert.mp hxT with rfl | hxv2
    · exact hx1 rfl
    · rw [Finset.mem_singleton] at hxv2
      exact hx2 hxv2
  · omega

/-- Unconditional Theorem 1: Any common neighbor `x` of `p` and `w` off `{v1, v2}` has degree `4`. -/
theorem twinC4_common_nbr_deg4 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 x : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) (hwx : G.Adj w x) :
    G.degree x = 4 := by
  by_contra hne4
  have hx_le4 : G.degree x ≤ 4 := (G.degree_le_maxDegree x).trans hmin.2.1
  have hx_le3 : G.degree x ≤ 3 := by omega
  have hnpw : ¬ G.Adj p w :=
    pivot_twinC4_nonadj hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let x1 : V1 := ⟨x, hx2⟩
  let S12 := ({z : V1 | z ≠ v1_1} : Set V1)
  let V12 := {z : V1 // z ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  let x12 : V12 := ⟨x1, fun h => hx1 (congrArg Subtype.val h)⟩
  have hcard12 : Fintype.card V12 + 2 = Fintype.card V := by
    have h1 : Fintype.card V1 + 1 = Fintype.card V := card_subtype_ne_add_one_set v2
    have h2 : Fintype.card V12 + 1 = Fintype.card V1 := card_subtype_ne_add_one_set v1_1
    omega
  have hsub12 : ∀ (U : Type) [Fintype U] [DecidableEq U] (K : SimpleGraph U) [DecidableRel K.Adj],
      Fintype.card U ≤ Fintype.card V12 → IsDegenerateV K 2 → K.maxDegree ≤ 4 → HasTwoLF K :=
    fun U _ _ K _ hcard hKdeg hKmax => hmin.2.2.2 U K (by omega) hKdeg hKmax
  have hdeg12 : IsDegenerateV G12 2 :=
    isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12
  have hmax12 : G12.maxDegree ≤ 4 :=
    (maxDegree_induce_le G1 S12).trans ((maxDegree_induce_le G S1).trans hmin.2.1)
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hpw12 : p12 ≠ w12 := fun h => hpw (congrArg Subtype.val (congrArg Subtype.val h))
  have hdeg_x12 : G12.degree x12 ≤ 3 :=
    (degree_induce_le G1 S12 x12).trans ((degree_induce_le G S1 x1).trans hx_le3)
  obtain ⟨c12, hc12, hw12_deg1⟩ :=
    abstract_common_nbr_deg4_coloring G12 hdeg12 hmax12 hsub12 hdeg_p12 hdeg_w12 hpw12 hnpw
      (show G12.Adj p12 x12 from hpx) (show G12.Adj w12 x12 from hwx) hdeg_x12
  have hmono := twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
  change ∃ a : Fin 2, (colorClassV G12 c12 a).degree p12 = 2 ∧ (colorClassV G12 c12 a).degree w12 = 2 at hmono
  rcases hmono with ⟨a, _, haw⟩
  have ha1 := hw12_deg1 a
  omega

private lemma twinC4_outer_not_both_le3_same {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 x1 x2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1_1 : x1 ≠ v1) (hx1_2 : x1 ≠ v2) (hpx1 : G.Adj p x1)
    (hx2_1 : x2 ≠ v1) (hx2_2 : x2 ≠ v2) (hpx2 : G.Adj p x2)
    (hx12 : x1 ≠ x2) :
    ¬ (G.degree x1 ≤ 3 ∧ G.degree x2 ≤ 3) := by
  rintro ⟨hx1_le3, hx2_le3⟩
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let x1_1 : V1 := ⟨x1, hx1_2⟩
  let x2_1 : V1 := ⟨x2, hx2_2⟩
  let S12 := ({z : V1 | z ≠ v1_1} : Set V1)
  let V12 := {z : V1 // z ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  let x1_12 : V12 := ⟨x1_1, fun h => hx1_1 (congrArg Subtype.val h)⟩
  let x2_12 : V12 := ⟨x2_1, fun h => hx2_1 (congrArg Subtype.val h)⟩
  let S12p := ({z : V12 | z ≠ p12} : Set V12)
  let V12p := {z : V12 // z ∈ S12p}
  let G12p := G12.induce S12p
  let x1_p : V12p := ⟨x1_12, fun h => hpx1.ne' (congrArg Subtype.val (congrArg Subtype.val h))⟩
  let x2_p : V12p := ⟨x2_12, fun h => hpx2.ne' (congrArg Subtype.val (congrArg Subtype.val h))⟩
  have hx12_p : x1_p ≠ x2_p := fun h =>
    hx12 (congrArg Subtype.val (congrArg Subtype.val (congrArg Subtype.val h)))
  have hdeg12 : IsDegenerateV G12 2 :=
    isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12
  have hdeg12p : IsDegenerateV G12p 2 := isDegenerateV_induce G12 hdeg12 S12p
  have hmax12 : G12.maxDegree ≤ 4 :=
    (maxDegree_induce_le G1 S12).trans ((maxDegree_induce_le G S1).trans hmin.2.1)
  have hmax12p : G12p.maxDegree ≤ 4 := (maxDegree_induce_le G12 S12p).trans hmax12
  have hx1_12_le : G12.degree x1_12 ≤ 3 :=
    (degree_induce_le G1 S12 x1_12).trans ((degree_induce_le G S1 x1_1).trans hx1_le3)
  have hx2_12_le : G12.degree x2_12 ≤ 3 :=
    (degree_induce_le G1 S12 x2_12).trans ((degree_induce_le G S1 x2_1).trans hx2_le3)
  have hpx1_12 : G12.Adj p12 x1_12 := hpx1
  have hpx2_12 : G12.Adj p12 x2_12 := hpx2
  have hx1p_le : G12p.degree x1_p ≤ 2 := by
    have h1 : G12p.degree x1_p + 1 = G12.degree x1_12 := degree_induce_ne_add_one_set G12 hpx1_12
    omega
  have hx2p_le : G12p.degree x2_p ≤ 2 := by
    have h1 : G12p.degree x2_p + 1 = G12.degree x2_12 := degree_induce_ne_add_one_set G12 hpx2_12
    omega
  let Gstar := doubleStarGraph G12p x1_p x2_p
  have hcard_star : Fintype.card (Sum V12p Bool) < Fintype.card V := by
    have h1 : Fintype.card V1 + 1 = Fintype.card V := card_subtype_ne_add_one_set v2
    have h2 : Fintype.card V12 + 1 = Fintype.card V1 := card_subtype_ne_add_one_set v1_1
    have h3 : Fintype.card V12p + 1 = Fintype.card V12 := card_subtype_ne_add_one_set p12
    rw [Fintype.card_sum, Fintype.card_bool]
    omega
  have hdeg_star : IsDegenerateV Gstar 2 := isDegenerateV_doubleStarGraph G12p hdeg12p
  have hmax_star : Gstar.maxDegree ≤ 4 :=
    doubleStarGraph_maxDegree_le G12p hmax12p hx1p_le hx2p_le
  obtain ⟨cstar, hcstar⟩ := hmin.2.2.2 (Sum V12p Bool) Gstar hcard_star hdeg_star hmax_star
  obtain ⟨hc12p, hcond⟩ := doubleStarGraph_restrict_dichotomy G12p hx12_p cstar hcstar
  obtain ⟨i₀, hi1, hi2⟩ := hcond.exists_diff_le_one
  let c12p : Sym2 V12p → Fin 2 := fun e => cstar (Sym2.map Sum.inl e)
  change (colorClassV G12p c12p i₀).degree x1_p ≤ 1 at hi1
  change (colorClassV G12p c12p (1 - i₀)).degree x2_p ≤ 1 at hi2
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hx12_12 : x1_12 ≠ x2_12 := fun h =>
    hx12 (congrArg Subtype.val (congrArg Subtype.val h))
  have honly_p12 : ∀ z : V12, G12.Adj p12 z → z = x1_12 ∨ z = x2_12 := by
    obtain ⟨u2, hx1u2, hpu2, ho⟩ := exists_pair_from_adj_deg_two G12 hdeg_p12 hpx1_12
    intro z hz
    rcases (ho x2_12) hpx2_12 with h21 | h22
    · exact False.elim (hx12_12 h21.symm)
    · rcases ho z hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr h22.symm
  have hdiff : i₀ ≠ 1 - i₀ := (opp_fin2_ne i₀).symm
  let col : V12 → Fin 2 := fun w => if w = x1_12 then i₀ else 1 - i₀
  let c12 := extendColoring p12 c12p col
  have hc12 : IsLinearColoringV G12 c12 :=
    isLinearColoringV_extend_deg2_diff G12 hx12_12 hpx1_12 hpx2_12 honly_p12 c12p hc12p
      i₀ (1 - i₀) hdiff hi1 hi2
  have hp_deg1 := degree_colorClassV_extend_deg2_diff_at_v G12 hx12_12 hpx1_12 hpx2_12 honly_p12
    c12p i₀ (1 - i₀) hdiff
  have hmono := twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
  change ∃ a : Fin 2, (colorClassV G12 c12 a).degree p12 = 2 ∧ (colorClassV G12 c12 a).degree w12 = 2 at hmono
  rcases hmono with ⟨a, hap, _⟩
  have ha1 : (colorClassV G12 c12 a).degree p12 = 1 := hp_deg1 a
  omega

/-- Unconditional Theorem 2: No Twin-C4 degree-4 vertex has two distinct degree-3 outer neighbors. -/
theorem twinC4_outer_not_both_deg3_same {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 x1 x2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1_1 : x1 ≠ v1) (hx1_2 : x1 ≠ v2) (hpx1 : G.Adj p x1)
    (hx2_1 : x2 ≠ v1) (hx2_2 : x2 ≠ v2) (hpx2 : G.Adj p x2)
    (hx12 : x1 ≠ x2) :
    ¬ (G.degree x1 = 3 ∧ G.degree x2 = 3) := by
  rintro ⟨h1, h2⟩
  exact twinC4_outer_not_both_le3_same hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    hx1_1 hx1_2 hpx1 hx2_1 hx2_2 hpx2 hx12 ⟨by omega, by omega⟩

private lemma twinC4_outer_not_both_le3_opp {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 x1 y1 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1_1 : x1 ≠ v1) (hx1_2 : x1 ≠ v2) (hpx1 : G.Adj p x1)
    (hy1_1 : y1 ≠ v1) (hy1_2 : y1 ≠ v2) (hwy1 : G.Adj w y1) :
    ¬ (G.degree x1 ≤ 3 ∧ G.degree y1 ≤ 3) := by
  rintro ⟨hx1_le3, hy1_le3⟩
  have hnw_x1 : ¬ G.Adj w x1 := by
    intro hwx1
    have h4 := twinC4_common_nbr_deg4 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      hx1_1 hx1_2 hpx1 hwx1
    omega
  have hxy_ne : x1 ≠ y1 := by
    rintro rfl
    exact hnw_x1 hwy1
  have hnpw : ¬ G.Adj p w :=
    pivot_twinC4_nonadj hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let x1_1 : V1 := ⟨x1, hx1_2⟩
  let y1_1 : V1 := ⟨y1, hy1_2⟩
  let S12 := ({z : V1 | z ≠ v1_1} : Set V1)
  let V12 := {z : V1 // z ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  let x1_12 : V12 := ⟨x1_1, fun h => hx1_1 (congrArg Subtype.val h)⟩
  let y1_12 : V12 := ⟨y1_1, fun h => hy1_1 (congrArg Subtype.val h)⟩
  have hcard12 : Fintype.card V12 + 2 = Fintype.card V := by
    have h1 : Fintype.card V1 + 1 = Fintype.card V := card_subtype_ne_add_one_set v2
    have h2 : Fintype.card V12 + 1 = Fintype.card V1 := card_subtype_ne_add_one_set v1_1
    omega
  have hsub12 : ∀ (U : Type) [Fintype U] [DecidableEq U] (K : SimpleGraph U) [DecidableRel K.Adj],
      Fintype.card U ≤ Fintype.card V12 → IsDegenerateV K 2 → K.maxDegree ≤ 4 → HasTwoLF K :=
    fun U _ _ K _ hcard hKdeg hKmax => hmin.2.2.2 U K (by omega) hKdeg hKmax
  have hdeg12 : IsDegenerateV G12 2 :=
    isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12
  have hmax12 : G12.maxDegree ≤ 4 :=
    (maxDegree_induce_le G1 S12).trans ((maxDegree_induce_le G S1).trans hmin.2.1)
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hpw12 : p12 ≠ w12 := fun h => hpw (congrArg Subtype.val (congrArg Subtype.val h))
  have hxy12 : x1_12 ≠ y1_12 := fun h => hxy_ne (congrArg Subtype.val (congrArg Subtype.val h))
  have hx1_12_le : G12.degree x1_12 ≤ 3 :=
    (degree_induce_le G1 S12 x1_12).trans ((degree_induce_le G S1 x1_1).trans hx1_le3)
  have hy1_12_le : G12.degree y1_12 ≤ 3 :=
    (degree_induce_le G1 S12 y1_12).trans ((degree_induce_le G S1 y1_1).trans hy1_le3)
  obtain ⟨c12, hc12, hno_same⟩ :=
    abstract_opp_deg3_coloring G12 hdeg12 hmax12 hsub12 hdeg_p12 hdeg_w12 hpw12 hnpw
      (show G12.Adj p12 x1_12 from hpx1) (show G12.Adj w12 y1_12 from hwy1)
      hnw_x1 hxy12 hx1_12_le hy1_12_le
  exact hno_same (twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12)

/-- Unconditional Theorem 3: `p` and `w` cannot each have a degree-3 outer neighbor. -/
theorem twinC4_outer_not_both_deg3_opp {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 x1 y1 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1_1 : x1 ≠ v1) (hx1_2 : x1 ≠ v2) (hpx1 : G.Adj p x1)
    (hy1_1 : y1 ≠ v1) (hy1_2 : y1 ≠ v2) (hwy1 : G.Adj w y1) :
    ¬ (G.degree x1 = 3 ∧ G.degree y1 = 3) := by
  rintro ⟨h1, h2⟩
  exact twinC4_outer_not_both_le3_opp hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    hx1_1 hx1_2 hpx1 hy1_1 hy1_2 hwy1 ⟨by omega, by omega⟩

private lemma p_side_common_nbr_outer_deg4 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 x x2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hx2_1 : x2 ≠ v1) (hx2_2 : x2 ≠ v2) (hpx2 : G.Adj p x2) :
    G.degree x2 = 4 := by
  by_contra hne4
  have hx2_le4 : G.degree x2 ≤ 4 := (G.degree_le_maxDegree x2).trans hmin.2.1
  have hx2_le3 : G.degree x2 ≤ 3 := by omega
  have hx_deg4 : G.degree x = 4 :=
    twinC4_common_nbr_deg4 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw hx1 hx2 hpx hwx
  have hxx2 : x ≠ x2 := by
    rintro rfl
    omega
  have hnw_x2 : ¬ G.Adj w x2 := by
    intro hwx2
    have h4 := twinC4_common_nbr_deg4 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      hx2_1 hx2_2 hpx2 hwx2
    omega
  have hnpw : ¬ G.Adj p w :=
    pivot_twinC4_nonadj hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let x_1 : V1 := ⟨x, hx2⟩
  let x2_1 : V1 := ⟨x2, hx2_2⟩
  let S12 := ({z : V1 | z ≠ v1_1} : Set V1)
  let V12 := {z : V1 // z ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  let x_12 : V12 := ⟨x_1, fun h => hx1 (congrArg Subtype.val h)⟩
  let x2_12 : V12 := ⟨x2_1, fun h => hx2_1 (congrArg Subtype.val h)⟩
  have hcard12 : Fintype.card V12 + 2 = Fintype.card V := by
    have h1 : Fintype.card V1 + 1 = Fintype.card V := card_subtype_ne_add_one_set v2
    have h2 : Fintype.card V12 + 1 = Fintype.card V1 := card_subtype_ne_add_one_set v1_1
    omega
  have hsub12 : ∀ (U : Type) [Fintype U] [DecidableEq U] (K : SimpleGraph U) [DecidableRel K.Adj],
      Fintype.card U ≤ Fintype.card V12 → IsDegenerateV K 2 → K.maxDegree ≤ 4 → HasTwoLF K :=
    fun U _ _ K _ hcard hKdeg hKmax => hmin.2.2.2 U K (by omega) hKdeg hKmax
  have hdeg12 : IsDegenerateV G12 2 :=
    isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12
  have hmax12 : G12.maxDegree ≤ 4 :=
    (maxDegree_induce_le G1 S12).trans ((maxDegree_induce_le G S1).trans hmin.2.1)
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hpw12 : p12 ≠ w12 := fun h => hpw (congrArg Subtype.val (congrArg Subtype.val h))
  have hxx2_12 : x_12 ≠ x2_12 := fun h => hxx2 (congrArg Subtype.val (congrArg Subtype.val h))
  have hx2_12_le : G12.degree x2_12 ≤ 3 :=
    (degree_induce_le G1 S12 x2_12).trans ((degree_induce_le G S1 x2_1).trans hx2_le3)
  obtain ⟨c12, hc12, hno_same⟩ :=
    abstract_common_nbr_outer_deg4_coloring G12 hdeg12 hmax12 hsub12 hdeg_p12 hdeg_w12 hpw12 hnpw
      (show G12.Adj p12 x_12 from hpx) (show G12.Adj w12 x_12 from hwx)
      (show G12.Adj p12 x2_12 from hpx2) hnw_x2 hxx2_12 hx2_12_le
  exact hno_same (twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12)

/-- Unconditional Theorem 4: If `p` and `w` share a common outer neighbor `x`, EVERY outer neighbor of `p` or `w` has degree `4`. -/
theorem twinC4_common_nbr_all_outer_deg4 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 x u : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hu1 : u ≠ v1) (hu2 : u ≠ v2) (hu_adj : G.Adj p u ∨ G.Adj w u) :
    G.degree u = 4 := by
  rcases hu_adj with hpu | hwu
  · exact p_side_common_nbr_outer_deg4 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      hx1 hx2 hpx hwx hu1 hu2 hpu
  · exact p_side_common_nbr_outer_deg4 hmin hw4 hp4 hv1 hv2 hwv1 hpv1 hwv2 hpv2 h12 hpw.symm
      hx1 hx2 hwx hpx hu1 hu2 hwu

/-- Unified Summary: Across the entire outer neighborhood of `p` and `w` off `{v1, v2}`,
at most one vertex has degree `≠ 4`, and every outer neighbor has degree `3` or `4`. -/
theorem twinC4_outer_deg3_le_one {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ((G.neighborFinset p ∪ G.neighborFinset w).filter
      (fun z => z ≠ v1 ∧ z ≠ v2 ∧ G.degree z ≠ 4)).card ≤ 1 ∧
    (∀ u : V, (G.Adj p u ∨ G.Adj w u) → u ≠ v1 → u ≠ v2 →
      G.degree u = 3 ∨ G.degree u = 4) := by
  have hall : ∀ u : V, (G.Adj p u ∨ G.Adj w u) → u ≠ v1 → u ≠ v2 →
      G.degree u = 3 ∨ G.degree u = 4 := by
    intro u hu hu1 hu2
    rcases hu with hpu | hwu
    · exact outer_nbr_deg_three_or_four hmin hp4 hv1 hv2 hpv1 hpv2 h12 hu1 hu2 hpu
    · exact outer_nbr_deg_three_or_four hmin hw4 hv1 hv2 hwv1 hwv2 h12 hu1 hu2 hwu
  refine ⟨?_, hall⟩
  by_contra hgt
  have h1lt : 1 < ((G.neighborFinset p ∪ G.neighborFinset w).filter
      (fun z => z ≠ v1 ∧ z ≠ v2 ∧ G.degree z ≠ 4)).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
  rw [Finset.mem_filter, Finset.mem_union, mem_neighborFinset, mem_neighborFinset] at ha hb
  rcases ha with ⟨ha_adj, ha1, ha2, ha_ne4⟩
  rcases hb with ⟨hb_adj, hb1, hb2, hb_ne4⟩
  have ha3 : G.degree a = 3 := by
    rcases hall a ha_adj ha1 ha2 with h3 | h4
    · exact h3
    · exact False.elim (ha_ne4 h4)
  have hb3 : G.degree b = 3 := by
    rcases hall b hb_adj hb1 hb2 with h3 | h4
    · exact h3
    · exact False.elim (hb_ne4 h4)
  rcases ha_adj with hpa | hwa <;> rcases hb_adj with hpb | hwb
  · exact twinC4_outer_not_both_deg3_same hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      ha1 ha2 hpa hb1 hb2 hpb hab ⟨ha3, hb3⟩
  · exact twinC4_outer_not_both_deg3_opp hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      ha1 ha2 hpa hb1 hb2 hwb ⟨ha3, hb3⟩
  · exact twinC4_outer_not_both_deg3_opp hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      hb1 hb2 hpb ha1 ha2 hwa ⟨hb3, ha3⟩
  · exact twinC4_outer_not_both_deg3_same hmin hw4 hp4 hv1 hv2 hwv1 hpv1 hwv2 hpv2 h12 hpw.symm
      ha1 ha2 hwa hb1 hb2 hwb hab ⟨ha3, hb3⟩

end TwinC4OuterTheorems

end Arxiv200706066TwinC4OuterCore
