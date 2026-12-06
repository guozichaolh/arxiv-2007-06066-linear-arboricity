import MinimalCounterexampleTwinC4Outer_core
import MinimalCounterexampleSparse23_core

/-!
Phase 15 — Even-Degree {2,4} Reduction, Twin-C4 Triangle-Freedom, and
Common-Outer-Neighbor Eliminations in Minimal Counterexamples.

1. Section A (`IsEvenDeg24`, `EvenDeg24Prop`, `exists_evenDeg24_supergraph_fin`,
   `main_of_evenDeg24_V`): Unconditionally reduces `HasTwoLF` for all 2-degenerate
   graphs with `maxDegree <= 4` to `{2, 4}`-regular 2-degenerate graphs.
2. Section B (`triangle_swap_preserves_2lf`, `twinC4_outer_nonadj_same`,
   `twinC4_no_triangle`): Proves reusable 3-edge triangle-swap and shows no minimal
   counterexample Twin-C4 vertex belongs to a triangle.
3. Section C (`twinC4_common_nbr_H_forced_mono`, `twinC4_common_nbr_outer_indep`,
   `twinC4_common_nbr_no_triangle`, `twinC4_common_nbr_other_deg_ge_three`): Proves
   every common outer neighbor `x` of a Twin-C4 forces a 3-vertex mono-I1 violation
   on `H = G \ {v1, v2, p, w}`, makes `{x, x1, y1}` independent, prevents any triangle
   at `x`, and forces `G.degree u >= 3` for every neighbor `u` of `x`.
-/

namespace Arxiv200706066MinElimCore

open SimpleGraph Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066TwinC4OuterCore Arxiv200706066Sparse23Core

section Helpers

private lemma opp_fin2_ne_elim (a : Fin 2) : (1 - a : Fin 2) ≠ a := by
  omega

private lemma eq_opp_of_ne_fin2 {i a : Fin 2} (h : i ≠ a) : i = 1 - a := by
  fin_cases i <;> fin_cases a <;> simp_all

private lemma sym2_map_inj_elim {U W : Type} {f : U → W} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h
  induction a using Sym2.ind with | _ a1 a2 =>
  induction b using Sym2.ind with | _ b1 b2 =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

private lemma isAcyclic_of_inj_hom_elim {U W : Type} {H : SimpleGraph U} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) (hG : G.IsAcyclic) : H.IsAcyclic := by
  intro v p hp
  rw [Walk.isCycle_def, Walk.isTrail_def] at hp
  refine hG (p.map f) ?_
  rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_map, Walk.support_map, ← List.map_tail]
  refine ⟨hp.1.map (sym2_map_inj_elim hf), ?_, hp.2.2.map hf⟩
  cases p with
  | nil => exact False.elim (hp.2.1 rfl)
  | cons _ _ => simp

private lemma isLinearColoringV_of_inj_hom {U W : Type} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] {H : SimpleGraph U} {G : SimpleGraph W}
    [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H →g G) (hf : Function.Injective f)
    (cG : Sym2 W → Fin 2) (hcG : IsLinearColoringV G cG) :
    IsLinearColoringV H (fun e => cG (Sym2.map f e)) := by
  let cH : Sym2 U → Fin 2 := fun e => cG (Sym2.map f e)
  rw [isLinearColoringV_iff_degree] at hcG ⊢
  intro i
  let gHom : colorClassV H cH i →g colorClassV G cG i :=
    { toFun := f
      map_rel' := fun {x y} hxy => by
        rw [colorClassV_adj] at hxy ⊢
        exact ⟨f.map_rel hxy.1, hxy.2⟩ }
  refine ⟨isAcyclic_of_inj_hom_elim gHom hf (hcG i).1, fun u => ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hle : ((colorClassV H cH i).neighborFinset u).card ≤
      ((colorClassV G cG i).neighborFinset (f u)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro z hz
      rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hz ⊢
      exact ⟨f.map_rel hz.1, hz.2⟩
    · intro z1 _ z2 _ hzz
      exact hf hzz
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
  exact hle.trans ((hcG i).2 (f u))

private lemma hasTwoLF_of_iso {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    (e : U ≃ W) {H : SimpleGraph U} {G : SimpleGraph W}
    (his : ∀ u1 u2, H.Adj u1 u2 → G.Adj (e u1) (e u2))
    (hhas : HasTwoLF G) : HasTwoLF H := by
  classical
  obtain ⟨cG, hcG⟩ := hhas
  let f : H →g G := ⟨e, fun h => his _ _ h⟩
  exact ⟨fun s => cG (Sym2.map f s), isLinearColoringV_of_inj_hom f e.injective cG hcG⟩

private lemma hasTwoLF_of_starGraph {U : Type} [Fintype U] [DecidableEq U]
    {H : SimpleGraph U} {a b : U}
    (hstar : HasTwoLF (starGraph H a b)) : HasTwoLF H := by
  classical
  obtain ⟨cstar, hcstar⟩ := hstar
  let f : H →g starGraph H a b :=
    { toFun := some
      map_rel' := fun {x y} hxy => (starGraph_some_some H a b x y).mpr hxy }
  exact ⟨fun e => cstar (Sym2.map f e), isLinearColoringV_of_inj_hom f (Option.some_injective U) cstar hcstar⟩

private lemma exists_pair_from_adj_deg_two_elim {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v u1 : W}
    (hv : H.degree v = 2) (h1 : H.Adj v u1) :
    ∃ u2 : W, u1 ≠ u2 ∧ H.Adj v u2 ∧ (∀ w, H.Adj v w → w = u1 ∨ w = u2) := by
  obtain ⟨a, b, hab, ha, hb, honly⟩ := exists_pair_of_degree_eq_two H hv
  rcases (honly u1).mp h1 with rfl | rfl
  · exact ⟨b, hab, hb, fun w hw => (honly w).mp hw⟩
  · exact ⟨a, hab.symm, ha, fun w hw => ((honly w).mp hw).symm⟩

private lemma colorClassV_degree_add_elim {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (c : Sym2 W → Fin 2) (a : W) (k : Fin 2) :
    ((colorClassV H c k).degree a + (colorClassV H c (1 - k)).degree a) = H.degree a := by
  have hsum := sum_colorClass_degrees H c a
  by_cases hk : k = 0
  · subst hk
    have h1 : (1 - 0 : Fin 2) = 1 := rfl
    rw [h1]
    exact hsum
  · have hk1 : k = 1 := by omega
    subst hk1
    have h0 : (1 - 1 : Fin 2) = 0 := rfl
    rw [h0]
    omega

end Helpers

section EvenDeg24Reduction

/-- Every vertex has degree 2 or degree 4. -/
def IsEvenDeg24 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v = 2 ∨ G.degree v = 4

/-- Target reduction: every 2-degenerate `{2, 4}`-regular graph possesses a 2-linear forest decomposition. -/
def EvenDeg24Prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegenerateV G 2 → IsEvenDeg24 G → HasTwoLF G

private def optionFinEquiv (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun
    | none => 0
    | some i => i.succ
  invFun j := Fin.cases none some j
  left_inv x := by cases x <;> simp
  right_inv j := by
    induction j using Fin.cases with
    | zero => simp
    | succ i => simp

private lemma starGraph_degree_none_eq {U : Type} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {a b : U} (hab : a ≠ b) :
    (starGraph H a b).degree none = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : (starGraph H a b).neighborFinset none = {some a, some b} := by
    ext x
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    cases x with
    | none => simp
    | some z =>
      rw [starGraph_none_some]
      constructor
      · rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl]
      · rintro (h | h)
        · exact Or.inl (Option.some.inj h)
        · exact Or.inr (Option.some.inj h)
  rw [heq, Finset.card_pair (fun h => hab (Option.some.inj h))]

private lemma starGraph_degree_some_eq {U : Type} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (a b z : U) :
    (starGraph H a b).degree (some z) = H.degree z + if z = a ∨ z = b then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let S' : Finset (Option U) := (H.neighborFinset z).image some
  have hS' : S'.card = (H.neighborFinset z).card :=
    Finset.card_image_of_injective _ (Option.some_injective U)
  by_cases hz : z = a ∨ z = b
  · rw [if_pos hz]
    have hnone_not : none ∉ S' := by simp [S']
    have heq : (starGraph H a b).neighborFinset (some z) = insert none S' := by
      ext x
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
      cases x with
      | none =>
        rw [starGraph_some_none]
        exact ⟨fun _ => Or.inl rfl, fun _ => hz⟩
      | some w =>
        rw [starGraph_some_some]
        constructor
        · intro hzw
          exact Or.inr ⟨w, (mem_neighborFinset H z w).mpr hzw, rfl⟩
        · rintro (h | ⟨w', hw', hw_eq⟩)
          · cases h
          · have : w' = w := Option.some.inj hw_eq
            subst this
            exact (mem_neighborFinset H z w').mp hw'
    rw [heq, Finset.card_insert_of_notMem hnone_not, hS']
  · rw [if_neg hz, Nat.add_zero]
    have heq : (starGraph H a b).neighborFinset (some z) = S' := by
      ext x
      rw [mem_neighborFinset, Finset.mem_image]
      cases x with
      | none =>
        rw [starGraph_some_none]
        exact ⟨fun h => False.elim (hz h), by rintro ⟨_, _, h⟩; cases h⟩
      | some w =>
        rw [starGraph_some_some]
        constructor
        · intro hzw
          exact ⟨w, (mem_neighborFinset H z w).mpr hzw, rfl⟩
        · rintro ⟨w', hw', hw_eq⟩
          have : w' = w := Option.some.inj hw_eq
          subst this
          exact (mem_neighborFinset H z w').mp hw'
    rw [heq, hS']

private lemma degree_map_equiv {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (e : U ≃ W) (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hadj : ∀ u1 u2, G.Adj (e u1) (e u2) ↔ H.Adj u1 u2) (u : U) :
    G.degree (e u) = H.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    rw [← hadj u (e.symm w), e.apply_symm_apply]
    exact hw
  · intro w1 _ w2 _ h12
    exact e.symm.injective h12
  · intro u' hu'
    rw [mem_neighborFinset] at hu'
    refine ⟨e u', (mem_neighborFinset G (e u) (e u')).mpr ((hadj u u').mpr hu'), e.symm_apply_apply u'⟩

private lemma degree_colorClassV_map_equiv {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (e : U ≃ W) (H1 : SimpleGraph U) [DecidableRel H1.Adj] (H2 : SimpleGraph W) [DecidableRel H2.Adj]
    (hadj : ∀ u1 u2, H2.Adj (e u1) (e u2) ↔ H1.Adj u1 u2) (c2 : Sym2 W → Fin 2) (i : Fin 2) (u : U) :
    (colorClassV H2 c2 i).degree (e u) = (colorClassV H1 (fun s => c2 (Sym2.map e s)) i).degree u :=
  degree_map_equiv e (colorClassV H1 (fun s => c2 (Sym2.map e s)) i) (colorClassV H2 c2 i)
    (fun a b => by simp only [colorClassV_adj, Sym2.map_mk]; exact and_congr_left' (hadj a b)) u

private lemma exists_adj_of_mem_edges_elim {W : Type} {K : SimpleGraph W} {u v : W}
    {w : K.Walk u v} {e : Sym2 W} (he : e ∈ w.edges) :
    ∃ a b : W, K.Adj a b ∧ e = s(a, b) := by
  induction w with
  | nil => simp at he
  | @cons a b _ hab q ih =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · exact ⟨a, b, hab, rfl⟩
    · exact ih hq

private lemma walk_cons_of_ne_elim {W : Type} {K : SimpleGraph W} {u v : W}
    (hne : u ≠ v) (p : K.Walk u v) :
    ∃ (m : W) (h : K.Adj u m) (r : K.Walk m v), p = Walk.cons h r := by
  cases p with
  | nil => exact False.elim (hne rfl)
  | @cons _ m _ h r => exact ⟨m, h, r, rfl⟩

private def wDeg (d : ℕ) : ℕ :=
  if d = 1 then 2 else if d = 3 then 1 else 0

private def phiDeg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, wDeg (G.degree v)

private lemma phiDeg_starGraph_lt {U : Type} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] {a b : U} (hab : a ≠ b)
    (ha : H.degree a = 1 ∨ H.degree a = 3)
    (hb : H.degree b = 1 ∨ H.degree b = 2 ∨ H.degree b = 3)
    (hbad_ab : ¬ (H.degree a = 3 ∧ H.degree b = 2)) :
    phiDeg (starGraph H a b) < phiDeg H := by
  let H' := starGraph H a b
  have hsum_opt : phiDeg H' = wDeg (H'.degree none) + ∑ x : U, wDeg (H'.degree (some x)) := by
    dsimp only [phiDeg]
    exact Fintype.sum_option (fun x => wDeg (H'.degree x))
  have hnone0 : wDeg (H'.degree none) = 0 := by
    rw [starGraph_degree_none_eq H hab]
    rfl
  rw [hnone0, Nat.zero_add] at hsum_opt
  let rest := (Finset.univ.erase a).erase b
  have ha_mem : a ∈ (Finset.univ : Finset U) := Finset.mem_univ a
  have hb_er : b ∈ (Finset.univ : Finset U).erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hsplit_H : phiDeg H = wDeg (H.degree a) + wDeg (H.degree b) + ∑ x ∈ rest, wDeg (H.degree x) := by
    dsimp only [phiDeg]
    rw [← Finset.add_sum_erase Finset.univ (fun x => wDeg (H.degree x)) ha_mem]
    rw [← Finset.add_sum_erase (Finset.univ.erase a) (fun x => wDeg (H.degree x)) hb_er]
    dsimp only [rest]
    omega
  have hsplit_H' : ∑ x : U, wDeg (H'.degree (some x)) =
      wDeg (H'.degree (some a)) + wDeg (H'.degree (some b)) + ∑ x ∈ rest, wDeg (H'.degree (some x)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun x => wDeg (H'.degree (some x))) ha_mem]
    rw [← Finset.add_sum_erase (Finset.univ.erase a) (fun x => wDeg (H'.degree (some x))) hb_er]
    dsimp only [rest]
    omega
  have hrest_eq : ∑ x ∈ rest, wDeg (H'.degree (some x)) = ∑ x ∈ rest, wDeg (H.degree x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    rw [starGraph_degree_some_eq H a b x, if_neg (not_or.mpr ⟨hxa, hxb⟩), Nat.add_zero]
  have ha_eq : H'.degree (some a) = H.degree a + 1 := by
    rw [starGraph_degree_some_eq H a b a, if_pos (Or.inl rfl)]
  have hb_eq : H'.degree (some b) = H.degree b + 1 := by
    rw [starGraph_degree_some_eq H a b b, if_pos (Or.inr rfl)]
  rw [hsum_opt, hsplit_H', hrest_eq, hsplit_H, ha_eq, hb_eq]
  rcases ha with ha1 | ha3 <;> rcases hb with hb1 | hb2 | hb3
  · simp [ha1, hb1, wDeg]
  · simp [ha1, hb2, wDeg]
  · simp [ha1, hb3, wDeg]
  · simp [ha3, hb1, wDeg]
  · exact False.elim (hbad_ab ⟨ha3, hb2⟩)
  · simp [ha3, hb3, wDeg]

private lemma exists_other_le_three_of_deg_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (hmax : G.maxDegree ≤ 4) {u : Fin n} (hu : G.degree u = 1) :
    ∃ v : Fin n, v ≠ u ∧ G.degree v ≤ 3 := by
  by_contra hnone
  push Not at hnone
  have hge2 : 2 ≤ n := by
    have hadj : ∃ w, G.Adj u w := by
      have hpos : 0 < (G.neighborFinset u).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hu]
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨w, (mem_neighborFinset G u w).mp hw⟩
    obtain ⟨w, hw⟩ := hadj
    have hne : w ≠ u := hw.ne.symm
    have hcard : ({u, w} : Finset (Fin n)).card = 2 := Finset.card_pair hne.symm
    have hle := Finset.card_le_univ ({u, w} : Finset (Fin n))
    rw [hcard, Fintype.card_fin] at hle
    exact hle
  have hsp : inducedEdgeCount G Finset.univ ≤ 2 * (Finset.univ : Finset (Fin n)).card - 3 :=
    isSparse23V_of_isDegenerateV_two hdeg Finset.univ (by simp [hge2])
  have he_eq : inducedEdgeCount G Finset.univ = G.edgeFinset.card := by
    dsimp only [inducedEdgeCount]
    congr 1
    ext e
    simp
  have h2m : 2 * G.edgeFinset.card ≤ 4 * n - 6 := by
    simp only [Finset.card_univ, Fintype.card_fin] at hsp
    omega
  have hsum_deg := G.sum_degrees_eq_twice_card_edges
  have hforall4 : ∀ v ∈ (Finset.univ.erase u : Finset (Fin n)), G.degree v = 4 := by
    intro v hv
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hgt3 : 3 < G.degree v := hnone v hvu
    have hle4 : G.degree v ≤ 4 := (G.degree_le_maxDegree v).trans hmax
    omega
  have hsum_val : ∑ v : Fin n, G.degree v = 4 * (n - 1) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun v => G.degree v) (Finset.mem_univ u), hu]
    have hrest : ∑ v ∈ (Finset.univ.erase u : Finset (Fin n)), G.degree v =
        ∑ _v ∈ (Finset.univ.erase u : Finset (Fin n)), 4 :=
      Finset.sum_congr rfl hforall4
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  omega

private lemma exists_other_deg_three_of_no_deg_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmax : G.maxDegree ≤ 4) (hne0 : ∀ v : Fin n, 1 ≤ G.degree v)
    (hne1 : ∀ v : Fin n, G.degree v ≠ 1) {u : Fin n} (hu : G.degree u = 3) :
    ∃ v : Fin n, v ≠ u ∧ G.degree v = 3 := by
  by_contra hnone
  push Not at hnone
  have hsum_deg := G.sum_degrees_eq_twice_card_edges
  rw [← Finset.add_sum_erase Finset.univ (fun v => G.degree v) (Finset.mem_univ u), hu] at hsum_deg
  have heven_rest : 2 ∣ ∑ v ∈ (Finset.univ.erase u : Finset (Fin n)), G.degree v := by
    refine Finset.dvd_sum fun v hv => ?_
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hv_ne3 : G.degree v ≠ 3 := hnone v hvu
    have hv_ge1 : 1 ≤ G.degree v := hne0 v
    have hv_ne1 : G.degree v ≠ 1 := hne1 v
    have hv_le4 : G.degree v ≤ 4 := (G.degree_le_maxDegree v).trans hmax
    have hcases : G.degree v = 2 ∨ G.degree v = 4 := by omega
    rcases hcases with h2 | h4
    · simp [h2]
    · simp [h4]
  rcases heven_rest with ⟨k, hk⟩
  rw [hk] at hsum_deg
  omega

/-- Any 2-degenerate graph on `Fin n` with `maxDegree <= 4` and minimum degree >= 1 embeds
into a 2-degenerate `{2, 4}`-regular graph `G'` on `Fin m` such that `HasTwoLF G' -> HasTwoLF G`. -/
theorem exists_evenDeg24_supergraph_fin :
    ∀ (k n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      phiDeg G = k → IsDegenerateV G 2 → G.maxDegree ≤ 4 → (∀ v, 1 ≤ G.degree v) →
      ∃ (m : ℕ) (G' : SimpleGraph (Fin m)) (_ : DecidableRel G'.Adj),
        IsDegenerateV G' 2 ∧ IsEvenDeg24 G' ∧ (HasTwoLF G' → HasTwoLF G) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n G _ hphi hdeg hmax hge1
    by_cases h1 : ∃ u : Fin n, G.degree u = 1
    · obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hvu, hv3⟩ := exists_other_le_three_of_deg_one G hdeg hmax hu
      let Gstar := starGraph G u v
      let e := optionFinEquiv n
      let G' : SimpleGraph (Fin (n + 1)) := Gstar.comap e.symm
      have hadj_iso : ∀ x y, G'.Adj (e x) (e y) ↔ Gstar.Adj x y := by
        intro x y
        simp [G']
      have hdeg_eq : ∀ x, G'.degree (e x) = Gstar.degree x :=
        fun x => degree_map_equiv e Gstar G' hadj_iso x
      have hdeg_star : IsDegenerateV Gstar 2 := isDegenerateV_starGraph u v hdeg
      have hdeg' : IsDegenerateV G' 2 := by
        intro s hs
        let sO : Finset (Option (Fin n)) := s.image e.symm
        obtain ⟨x, hxO, hcard⟩ := hdeg_star sO (hs.image e.symm)
        have hmem : e x ∈ s := by
          rcases Finset.mem_image.mp hxO with ⟨y, hy, rfl⟩
          simpa using hy
        refine ⟨e x, hmem, ?_⟩
        have hle : (s.filter (G'.Adj (e x))).card ≤ (sO.filter (Gstar.Adj x)).card := by
          refine Finset.card_le_card_of_injOn e.symm ?_ e.symm.injective.injOn
          intro z hz
          rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
          refine ⟨Finset.mem_image_of_mem e.symm hz.1, ?_⟩
          simpa [G'] using hz.2
        exact hle.trans hcard
      have hmax' : G'.maxDegree ≤ 4 := by
        refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun y => ?_
        rw [← e.apply_symm_apply y, hdeg_eq (e.symm y)]
        cases hx : e.symm y with
        | none =>
          rw [starGraph_degree_none_eq G hvu.symm]
          omega
        | some z =>
          rw [starGraph_degree_some_eq G u v z]
          by_cases hzu : z = u
          · subst hzu; simp [hu]
          · by_cases hzv : z = v
            · subst hzv; rw [if_pos (Or.inr rfl)]; omega
            · rw [if_neg (not_or.mpr ⟨hzu, hzv⟩)]; have := (G.degree_le_maxDegree z).trans hmax; omega
      have hge1' : ∀ y : Fin (n + 1), 1 ≤ G'.degree y := by
        intro y
        rw [← e.apply_symm_apply y, hdeg_eq (e.symm y)]
        cases hx : e.symm y with
        | none => rw [starGraph_degree_none_eq G hvu.symm]; omega
        | some z =>
          rw [starGraph_degree_some_eq G u v z]
          have := hge1 z
          omega
      have hv_cases : G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3 := by
        have := hge1 v; omega
      have hphi_lt : phiDeg G' < k := by
        have hphi_iso : phiDeg G' = phiDeg Gstar := by
          dsimp only [phiDeg]
          rw [← Fintype.sum_equiv e (fun x => wDeg (Gstar.degree x)) (fun y => wDeg (G'.degree y))
            fun x => congrArg wDeg (hdeg_eq x).symm]
        rw [hphi_iso, ← hphi]
        exact phiDeg_starGraph_lt G hvu.symm (Or.inl hu) hv_cases (by omega)
      obtain ⟨m, G'', _, hdeg'', heven'', himp''⟩ :=
        ih (phiDeg G') hphi_lt (n + 1) G' rfl hdeg' hmax' hge1'
      refine ⟨m, G'', inferInstance, hdeg'', heven'', fun h2 => ?_⟩
      have hstar2 : HasTwoLF Gstar := hasTwoLF_of_iso e (fun x y h => (hadj_iso x y).mpr h) (himp'' h2)
      exact hasTwoLF_of_starGraph hstar2
    · by_cases h3 : ∃ u : Fin n, G.degree u = 3
      · obtain ⟨u, hu⟩ := h3
        push Not at h1
        obtain ⟨v, hvu, hv3⟩ := exists_other_deg_three_of_no_deg_one G hmax hge1 h1 hu
        let Gstar := starGraph G u v
        let e := optionFinEquiv n
        let G' : SimpleGraph (Fin (n + 1)) := Gstar.comap e.symm
        have hadj_iso : ∀ x y, G'.Adj (e x) (e y) ↔ Gstar.Adj x y := fun x y => by simp [G']
        have hdeg_eq : ∀ x, G'.degree (e x) = Gstar.degree x :=
          fun x => degree_map_equiv e Gstar G' hadj_iso x
        have hdeg_star : IsDegenerateV Gstar 2 := isDegenerateV_starGraph u v hdeg
        have hdeg' : IsDegenerateV G' 2 := by
          intro s hs
          let sO : Finset (Option (Fin n)) := s.image e.symm
          obtain ⟨x, hxO, hcard⟩ := hdeg_star sO (hs.image e.symm)
          have hmem : e x ∈ s := by
            rcases Finset.mem_image.mp hxO with ⟨y, hy, rfl⟩
            simpa using hy
          refine ⟨e x, hmem, ?_⟩
          have hle : (s.filter (G'.Adj (e x))).card ≤ (sO.filter (Gstar.Adj x)).card := by
            refine Finset.card_le_card_of_injOn e.symm ?_ e.symm.injective.injOn
            intro z hz
            rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
            refine ⟨Finset.mem_image_of_mem e.symm hz.1, ?_⟩
            simpa [G'] using hz.2
          exact hle.trans hcard
        have hmax' : G'.maxDegree ≤ 4 := by
          refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun y => ?_
          rw [← e.apply_symm_apply y, hdeg_eq (e.symm y)]
          cases hx : e.symm y with
          | none => rw [starGraph_degree_none_eq G hvu.symm]; omega
          | some z =>
            rw [starGraph_degree_some_eq G u v z]
            by_cases hzu : z = u
            · subst hzu; simp [hu]
            · by_cases hzv : z = v
              · subst hzv; rw [if_pos (Or.inr rfl)]; omega
              · rw [if_neg (not_or.mpr ⟨hzu, hzv⟩)]; have := (G.degree_le_maxDegree z).trans hmax; omega
        have hge1' : ∀ y : Fin (n + 1), 1 ≤ G'.degree y := by
          intro y
          rw [← e.apply_symm_apply y, hdeg_eq (e.symm y)]
          cases hx : e.symm y with
          | none => rw [starGraph_degree_none_eq G hvu.symm]; omega
          | some z =>
            rw [starGraph_degree_some_eq G u v z]
            have := hge1 z
            omega
        have hphi_lt : phiDeg G' < k := by
          have hphi_iso : phiDeg G' = phiDeg Gstar := by
            dsimp only [phiDeg]
            rw [← Fintype.sum_equiv e (fun x => wDeg (Gstar.degree x)) (fun y => wDeg (G'.degree y))
              fun x => congrArg wDeg (hdeg_eq x).symm]
          rw [hphi_iso, ← hphi]
          exact phiDeg_starGraph_lt G hvu.symm (Or.inr hu) (Or.inr (Or.inr hv3)) (by omega)
        obtain ⟨m, G'', _, hdeg'', heven'', himp''⟩ :=
          ih (phiDeg G') hphi_lt (n + 1) G' rfl hdeg' hmax' hge1'
        refine ⟨m, G'', inferInstance, hdeg'', heven'', fun h2 => ?_⟩
        have hstar2 : HasTwoLF Gstar := hasTwoLF_of_iso e (fun x y h => (hadj_iso x y).mpr h) (himp'' h2)
        exact hasTwoLF_of_starGraph hstar2
      · push Not at h1 h3
        refine ⟨n, G, inferInstance, hdeg, fun z => ?_, id⟩
        have hz1 := hge1 z
        have hzne1 := h1 z
        have hzne3 := h3 z
        have hz4 := (G.degree_le_maxDegree z).trans hmax
        omega

/-- Unconditional Reduction: `EvenDeg24Prop` implies `HasTwoLF G` for ALL 2-degenerate
graphs on `Fin n` with `maxDegree <= 4`. -/
theorem main_of_evenDeg24_V (hE : EvenDeg24Prop) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerateV G 2 → G.maxDegree ≤ 4 → HasTwoLF G := by
  intro n G _ hdeg hmax
  let S : Set (Fin n) := {v : Fin n | G.degree v ≠ 0}
  let HS := G.induce S
  let m := Fintype.card {v : Fin n // v ∈ S}
  let e : {v : Fin n // v ∈ S} ≃ Fin m := Fintype.equivFin _
  let Gm : SimpleGraph (Fin m) := HS.comap e.symm
  have hadj_iso : ∀ x y, Gm.Adj (e x) (e y) ↔ HS.Adj x y := fun x y => by simp [Gm]
  have hdeg_HS : IsDegenerateV HS 2 := isDegenerateV_induce G hdeg S
  have hdeg_Gm : IsDegenerateV Gm 2 := by
    intro s hs
    let sH := s.image e.symm
    obtain ⟨x, hxH, hcard⟩ := hdeg_HS sH (hs.image e.symm)
    have hmem : e x ∈ s := by
      rcases Finset.mem_image.mp hxH with ⟨y, hy, rfl⟩
      simpa using hy
    refine ⟨e x, hmem, ?_⟩
    have hle : (s.filter (Gm.Adj (e x))).card ≤ (sH.filter (HS.Adj x)).card := by
      refine Finset.card_le_card_of_injOn e.symm ?_ e.symm.injective.injOn
      intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_image_of_mem e.symm hz.1, ?_⟩
      simpa [Gm] using hz.2
    exact hle.trans hcard
  have hdeg_HS_eq : ∀ x : {v : Fin n // v ∈ S}, HS.degree x = G.degree x.1 := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro y hy
      rw [mem_neighborFinset] at hy ⊢
      exact hy
    · intro u hu
      rw [mem_neighborFinset] at hu
      have huS : u ∈ S := by
        intro h0
        have hm := Finset.card_pos.mpr ⟨x.1, (mem_neighborFinset G u x.1).mpr hu.symm⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree, h0] at hm
        omega
      exact ⟨⟨u, huS⟩, (mem_neighborFinset HS x ⟨u, huS⟩).mpr hu, rfl⟩
  have hdeg_Gm_eq : ∀ x : {v : Fin n // v ∈ S}, Gm.degree (e x) = HS.degree x :=
    fun x => degree_map_equiv e HS Gm hadj_iso x
  have hmax_Gm : Gm.maxDegree ≤ 4 := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun y => ?_
    rw [← e.apply_symm_apply y, hdeg_Gm_eq (e.symm y), hdeg_HS_eq (e.symm y)]
    exact (G.degree_le_maxDegree (e.symm y).1).trans hmax
  have hge1_Gm : ∀ y : Fin m, 1 ≤ Gm.degree y := by
    intro y
    rw [← e.apply_symm_apply y, hdeg_Gm_eq (e.symm y), hdeg_HS_eq (e.symm y)]
    have hne : G.degree (e.symm y).1 ≠ 0 := (e.symm y).2
    omega
  obtain ⟨m', G', _, hdeg', heven', himp'⟩ :=
    exists_evenDeg24_supergraph_fin (phiDeg Gm) m Gm rfl hdeg_Gm hmax_Gm hge1_Gm
  have hGm_2lf : HasTwoLF Gm := himp' (hE m' G' hdeg' heven')
  obtain ⟨cGm, hcGm⟩ := hGm_2lf
  have hcHS : HasTwoLF HS := hasTwoLF_of_iso e (fun x y h => (hadj_iso x y).mpr h) ⟨cGm, hcGm⟩
  obtain ⟨cHS, hcHS_lin⟩ := hcHS
  let cG : Sym2 (Fin n) → Fin 2 := Sym2.lift ⟨fun u v =>
    if hu : u ∈ S then
      if hv : v ∈ S then cHS s(⟨u, hu⟩, ⟨v, hv⟩) else 0
    else 0, by
    intro u v
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, Sym2.eq_swap]⟩
  refine ⟨cG, (isLinearColoringV_iff_degree G cG).mpr fun i => ⟨?_, ?_⟩⟩
  · intro v cyc hcyc
    have hmem : ∀ z ∈ cyc.support, z ∈ S := by
      intro z hz
      obtain ⟨y, hy⟩ := mem_support_adj_of_not_nil cyc hcyc.not_nil hz
      have hpos : 0 < G.degree z := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset G z y).mpr (colorClassV_le G cG i hy)⟩
      exact hpos.ne'
    let cyc' := cyc.induce S hmem
    have hcyc'_map : cyc'.map (Embedding.induce S).toHom = cyc := Walk.map_induce cyc hmem
    have hcyc'_cyc : cyc'.IsCycle :=
      isCycle_of_map_inj (Embedding.induce S).toHom Subtype.val_injective (hcyc'_map.symm ▸ hcyc)
    let fH : (colorClassV G cG i).induce S →g colorClassV HS cHS i :=
      { toFun := fun x => x
        map_rel' := fun {a b} hab => by
          rw [induce_adj, colorClassV_adj] at hab
          rw [colorClassV_adj]
          refine ⟨hab.1, ?_⟩
          have hc_eq : cG s(a.1, b.1) = cHS s(a, b) := by
            change (if ha : a.1 ∈ S then if hb : b.1 ∈ S then cHS s(⟨a.1, ha⟩, ⟨b.1, hb⟩) else 0 else 0) = cHS s(a, b)
            rw [dif_pos a.2, dif_pos b.2]
          exact hc_eq.symm.trans hab.2 }
    exact ((isLinearColoringV_iff_degree HS cHS).mp hcHS_lin i).1 (cyc'.map fH) (hcyc'_cyc.map fun _ _ h => h)
  · intro u
    by_cases hu : u ∈ S
    · have hle : (colorClassV G cG i).degree u ≤ (colorClassV HS cHS i).degree ⟨u, hu⟩ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn (fun v => if hv : v ∈ S then ⟨v, hv⟩ else ⟨u, hu⟩) ?_ ?_
        · intro v hv_mem
          rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hv_mem
          have hvS : v ∈ S := by
            intro h0
            have hm := Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v u).mpr hv_mem.1.symm⟩
            rw [SimpleGraph.card_neighborFinset_eq_degree, h0] at hm
            omega
          dsimp only
          rw [dif_pos hvS, Finset.mem_coe, mem_neighborFinset, colorClassV_adj]
          refine ⟨hv_mem.1, ?_⟩
          have hc_eq : cG s(u, v) = cHS s(⟨u, hu⟩, ⟨v, hvS⟩) := by
            change (if hu' : u ∈ S then if hv' : v ∈ S then cHS s(⟨u, hu'⟩, ⟨v, hv'⟩) else 0 else 0) = _
            rw [dif_pos hu, dif_pos hvS]
          exact hc_eq.symm.trans hv_mem.2
        · intro v1 hv1 v2 hv2 hv_eq
          rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hv1 hv2
          have hv1S : v1 ∈ S := by
            intro h0
            have hm := Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v1 u).mpr hv1.1.symm⟩
            rw [SimpleGraph.card_neighborFinset_eq_degree, h0] at hm
            omega
          have hv2S : v2 ∈ S := by
            intro h0
            have hm := Finset.card_pos.mpr ⟨u, (mem_neighborFinset G v2 u).mpr hv2.1.symm⟩
            rw [SimpleGraph.card_neighborFinset_eq_degree, h0] at hm
            omega
          dsimp only at hv_eq
          rw [dif_pos hv1S, dif_pos hv2S] at hv_eq
          exact congrArg Subtype.val hv_eq
      exact hle.trans (((isLinearColoringV_iff_degree HS cHS).mp hcHS_lin i).2 ⟨u, hu⟩)
    · have hu0 : G.degree u = 0 := Classical.not_not.mp hu
      exact (degree_le_of_le (colorClassV_le G cG i) u).trans (by omega)

end EvenDeg24Reduction

section TriangleSwap

private lemma triangle_swap_preserves_2lf {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (c : Sym2 W → Fin 2) (hc : IsLinearColoringV H c)
    {p x1 x2 : W} (hne_px1 : p ≠ x1) (hne_px2 : p ≠ x2) (hne_x12 : x1 ≠ x2)
    (hp2 : H.degree p = 2) (hpx1 : H.Adj p x1) (hpx2 : H.Adj p x2) (hx12 : H.Adj x1 x2)
    {a : Fin 2} (hpa : (colorClassV H c a).degree p = 2) :
    let c' : Sym2 W → Fin 2 := fun e =>
      if e = s(x1, x2) then a
      else if e = s(p, x1) ∨ e = s(p, x2) then 1 - a
      else c e
    IsLinearColoringV H c' ∧
    (colorClassV H c' (1 - a)).degree p = 2 ∧
    (colorClassV H c' a).degree p = 0 ∧
    (∀ z : W, z ≠ p → z ≠ x1 → z ≠ x2 → ∀ i : Fin 2,
      (colorClassV H c' i).degree z = (colorClassV H c i).degree z) := by
  intro c'
  have hcol_sub : (colorClassV H c a).neighborFinset p ⊆ H.neighborFinset p := by
    intro z hz
    rw [mem_neighborFinset] at hz ⊢
    exact colorClassV_le H c a hz
  have hnf_eq : (colorClassV H c a).neighborFinset p = H.neighborFinset p :=
    Finset.eq_of_subset_of_card_le hcol_sub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree, hpa, hp2])
  have hc_px1 : c s(p, x1) = a := by
    have hm : x1 ∈ (colorClassV H c a).neighborFinset p := by
      rw [hnf_eq, mem_neighborFinset]; exact hpx1
    exact ((colorClassV_adj H c a p x1).mp ((mem_neighborFinset _ p x1).mp hm)).2
  have hc_px2 : c s(p, x2) = a := by
    have hm : x2 ∈ (colorClassV H c a).neighborFinset p := by
      rw [hnf_eq, mem_neighborFinset]; exact hpx2
    exact ((colorClassV_adj H c a p x2).mp ((mem_neighborFinset _ p x2).mp hm)).2
  have hc_d := (isLinearColoringV_iff_degree H c).mp hc
  have hsym2_ne : ∀ {a1 b1 a2 b2 : W}, (a1 ≠ a2 ∨ b1 ≠ b2) → (a1 ≠ b2 ∨ b1 ≠ a2) →
      s(a1, b1) ≠ s(a2, b2) := by
    intro a1 b1 a2 b2 h1 h2 he
    rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have hx12_opp : c s(x1, x2) = 1 - a := by
    by_contra hne_opp
    have hc_x12_a : c s(x1, x2) = a := by omega
    let cyc : (colorClassV H c a).Walk p p :=
      Walk.cons ((colorClassV_adj H c a p x1).mpr ⟨hpx1, hc_px1⟩)
        (Walk.cons ((colorClassV_adj H c a x1 x2).mpr ⟨hx12, hc_x12_a⟩)
          (Walk.cons ((colorClassV_adj H c a x2 p).mpr ⟨hpx2.symm, by rw [Sym2.eq_swap]; exact hc_px2⟩) Walk.nil))
    refine (hc_d a).1 cyc ?_
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, by simp [cyc], ?_⟩
    · simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨?_, ?_⟩
      · rintro (h | h)
        · exact hsym2_ne (Or.inr hne_x12) (Or.inl hne_px2) h
        · exact hsym2_ne (Or.inl hne_px2) (Or.inr hne_x12) h
      · intro h
        exact hsym2_ne (Or.inl hne_x12) (Or.inl hne_px1.symm) h
    · simp only [cyc, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨by rintro (h | h); exact hne_x12 h; exact hne_px1 h.symm, fun h => hne_px2 h.symm⟩
  have honly_p : ∀ z, H.Adj p z → z = x1 ∨ z = x2 := by
    obtain ⟨u1, u2, _, _, _, honly⟩ := exists_pair_of_degree_eq_two H hp2
    rcases (honly x1).mp hpx1 with rfl | rfl <;> rcases (honly x2).mp hpx2 with h2 | h2
    · exact False.elim (hne_x12 h2.symm)
    · subst h2; exact fun z hz => (honly z).mp hz
    · subst h2; exact fun z hz => ((honly z).mp hz).symm
    · exact False.elim (hne_x12 h2.symm)
  have hs_ne1 : s(p, x1) ≠ s(x1, x2) := hsym2_ne (Or.inl hne_px1) (Or.inl hne_px2)
  have hs_ne2 : s(p, x2) ≠ s(x1, x2) := hsym2_ne (Or.inl hne_px1) (Or.inl hne_px2)
  have hc'_x12 : c' s(x1, x2) = a := by dsimp only [c']; rw [if_pos rfl]
  have hc'_px1 : c' s(p, x1) = 1 - a := by
    dsimp only [c']; rw [if_neg hs_ne1, if_pos (Or.inl rfl)]
  have hc'_px2 : c' s(p, x2) = 1 - a := by
    dsimp only [c']; rw [if_neg hs_ne2, if_pos (Or.inr rfl)]
  have hc'_other : ∀ u v : W, s(u, v) ≠ s(x1, x2) → s(u, v) ≠ s(p, x1) → s(u, v) ≠ s(p, x2) →
      c' s(u, v) = c s(u, v) := by
    intro u v h1 h2 h3
    dsimp only [c']
    rw [if_neg h1, if_neg (not_or.mpr ⟨h2, h3⟩)]
  have hdeg_p_opp : (colorClassV H c' (1 - a)).degree p = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : (colorClassV H c' (1 - a)).neighborFinset p = {x1, x2} := by
      ext z
      rw [mem_neighborFinset, colorClassV_adj, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        exact honly_p z h.1
      · rintro (rfl | rfl)
        · exact ⟨hpx1, hc'_px1⟩
        · exact ⟨hpx2, hc'_px2⟩
    rw [heq, Finset.card_pair hne_x12]
  have hdeg_p_a : (colorClassV H c' a).degree p = 0 := by
    have hsum := colorClassV_degree_add_elim H c' p a
    omega
  have hp_a_no_adj : ∀ z, ¬ (colorClassV H c' a).Adj p z := by
    intro z hz
    have hc_pos := Finset.card_pos.mpr ⟨z, (mem_neighborFinset _ p z).mpr hz⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_p_a] at hc_pos
    omega
  let Hdel_a : SimpleGraph W := liftSubgraph p ((colorClassV H c a).induce {z : W | z ≠ p})
  have hHdel_a_acyc : Hdel_a.IsAcyclic :=
    liftSubgraph_isAcyclic p (isAcyclic_of_inj_hom_elim (Embedding.induce _).toHom Subtype.val_injective (hc_d a).1)
  have hnr_x12_a : ¬ Hdel_a.Reachable x1 x2 := by
    rintro ⟨q⟩
    let qp := q.toPath
    have hp_not_mem : p ∉ qp.1.support := by
      intro hm
      obtain ⟨y, hy⟩ := mem_support_adj_of_not_nil qp.1 (Walk.not_nil_of_ne hne_x12) hm
      exact hy.1 rfl
    let f : Hdel_a →g colorClassV H c a :=
      { toFun := id
        map_rel' := fun {u v} huv => huv.2.2 }
    let p_in_c : (colorClassV H c a).Walk x1 x2 := qp.1.map f
    let hpx1_c : (colorClassV H c a).Adj p x1 := (colorClassV_adj H c a p x1).mpr ⟨hpx1, hc_px1⟩
    let hx2p_c : (colorClassV H c a).Adj x2 p := (colorClassV_adj H c a x2 p).mpr ⟨hpx2.symm, by rw [Sym2.eq_swap]; exact hc_px2⟩
    let cyc_c : (colorClassV H c a).Walk p p := (Walk.cons hpx1_c p_in_c).concat hx2p_c
    refine (hc_d a).1 cyc_c ?_
    rw [Walk.isCycle_def, Walk.isTrail_def]
    have hsupp_nd : p_in_c.support.Nodup := by
      dsimp only [p_in_c]
      rw [Walk.support_map]
      exact qp.2.support_nodup.map (fun _ _ h => h)
    have hp_not_in_c : p ∉ p_in_c.support := by
      intro hm
      dsimp only [p_in_c, f] at hm
      rw [Walk.support_map, List.mem_map] at hm
      rcases hm with ⟨u, hu, heq⟩
      exact hp_not_mem (heq ▸ hu)
    have hnot_e1 : s(p, x1) ∉ p_in_c.edges := fun hm => hp_not_in_c (Walk.fst_mem_support_of_mem_edges _ hm)
    have hnot_e2 : s(x2, p) ∉ p_in_c.edges := fun hm => hp_not_in_c (Walk.snd_mem_support_of_mem_edges _ hm)
    have he12_ne : s(p, x1) ≠ s(x2, p) := hsym2_ne (Or.inl hne_px2) (Or.inr hne_x12)
    refine ⟨?_, ?_, ?_⟩
    · have he : cyc_c.edges = s(p, x1) :: (p_in_c.edges ++ [s(x2, p)]) := by
        simp [cyc_c, Walk.edges_concat, Walk.edges_cons]
      rw [he, List.nodup_cons, List.mem_append, List.mem_singleton, List.nodup_append]
      refine ⟨not_or.mpr ⟨hnot_e1, he12_ne⟩, ?_, by simp, ?_⟩
      · exact (Walk.isPath_def _ |>.mpr hsupp_nd).isTrail.edges_nodup
      · intro e he1 e' he2 hee'
        simp only [List.mem_singleton] at he2
        subst he2 hee'
        exact hnot_e2 he1
    · simp [cyc_c]
    · have hsup : cyc_c.support = p :: (p_in_c.support ++ [p]) := by
        simp [cyc_c, Walk.support_concat, Walk.support_cons]
      rw [hsup, List.tail_cons, List.nodup_append]
      refine ⟨hsupp_nd, by simp, ?_⟩
      intro x hx1 x' hx2 hxx'
      simp only [List.mem_singleton] at hx2
      subst hx2 hxx'
      exact hp_not_in_c hx1
  have hacyc_c'_a : (colorClassV H c' a).IsAcyclic := by
    have hle : colorClassV H c' a ≤ Hdel_a ⊔ SimpleGraph.edge x1 x2 := by
      intro u v huv
      by_cases he : s(u, v) = s(x1, x2)
      · rw [Sym2.eq_iff] at he
        exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨he, huv.ne⟩)
      · have hup : u ≠ p := fun h => hp_a_no_adj v (h ▸ huv)
        have hvp : v ≠ p := fun h => hp_a_no_adj u (h ▸ huv.symm)
        have hns1 : s(u, v) ≠ s(p, x1) := fun h => by
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hup h1
          · exact hvp h2
        have hns2 : s(u, v) ≠ s(p, x2) := fun h => by
          rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hup h1
          · exact hvp h2
        rw [colorClassV_adj, hc'_other u v he hns1 hns2] at huv
        exact Or.inl ⟨hup, hvp, (colorClassV_adj H c a u v).mpr huv⟩
    exact (hHdel_a_acyc.sup_edge_of_not_reachable hnr_x12_a).anti hle
  let H0 : SimpleGraph W := (colorClassV H c (1 - a)).deleteEdges {s(x1, x2)}
  have hH0_le : H0 ≤ colorClassV H c (1 - a) := fun _ _ huv => huv.1
  have hH0_acyc : H0.IsAcyclic := (hc_d (1 - a)).1.anti hH0_le
  have hp_opp0 : (colorClassV H c (1 - a)).degree p = 0 := by
    have hsum := colorClassV_degree_add_elim H c p a
    omega
  have hH0_p0 : H0.degree p = 0 := by
    have := degree_le_of_le hH0_le p
    omega
  have hnr_px1_H0 : ¬ H0.Reachable p x1 := not_reachable_of_degree_zero hH0_p0 hne_px1
  have hH1_acyc : (H0 ⊔ SimpleGraph.edge p x1).IsAcyclic :=
    hH0_acyc.sup_edge_of_not_reachable hnr_px1_H0
  have hnr_px2_H1 : ¬ (H0 ⊔ SimpleGraph.edge p x1).Reachable p x2 := by
    rintro ⟨q⟩
    have hcollapse : ∀ {u v : W} (w : (H0 ⊔ SimpleGraph.edge p x1).Walk u v),
        H0.Reachable (if u = p then x1 else u) (if v = p then x1 else v) := by
      intro u v w
      induction w with
      | nil => exact Reachable.refl _
      | @cons u m v hum _ ih =>
        rcases hum with hL | hE
        · have hup : u ≠ p := by
            intro h
            rw [h] at hL
            have hm := Finset.card_pos.mpr ⟨m, (mem_neighborFinset H0 p m).mpr hL⟩
            rw [SimpleGraph.card_neighborFinset_eq_degree, hH0_p0] at hm
            omega
          have hmp : m ≠ p := by
            intro h
            rw [h] at hL
            have hm := Finset.card_pos.mpr ⟨u, (mem_neighborFinset H0 p u).mpr hL.symm⟩
            rw [SimpleGraph.card_neighborFinset_eq_degree, hH0_p0] at hm
            omega
          simp only [hup, hmp, ↓reduceIte] at ih ⊢
          exact hL.reachable.trans ih
        · rw [SimpleGraph.edge_adj] at hE
          rcases hE with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
          · simpa only [↓reduceIte, hne_px1.symm] using ih
          · simpa only [↓reduceIte, hne_px1.symm] using ih
    have hreach_x12 : H0.Reachable x1 x2 := by
      have hr := hcollapse q
      simpa only [↓reduceIte, hne_px2.symm] using hr
    obtain ⟨w⟩ := hreach_x12
    let wp := w.toPath
    let wp_c : (colorClassV H c (1 - a)).Walk x1 x2 := wp.1.mapLe hH0_le
    have hnot_x12_wp : s(x2, x1) ∉ wp_c.edges := by
      intro hm
      have hm_le : s(x2, x1) ∈ (wp.1.mapLe hH0_le).edges := hm
      rw [Walk.edges_map] at hm_le
      rcases List.mem_map.mp hm_le with ⟨e0, he0, he0_eq⟩
      induction e0 using Sym2.ind with | _ a0 b0 =>
      change s(a0, b0) = s(x2, x1) at he0_eq
      rw [he0_eq] at he0
      obtain ⟨y1, y2, hadj0, hmk⟩ := exists_adj_of_mem_edges_elim he0
      have hadj0' : (colorClassV H c (1 - a)).Adj y1 y2 ∧ ¬ (SimpleGraph.fromEdgeSet {s(x1, x2)}).Adj y1 y2 := hadj0
      exact hadj0'.2 ⟨by change s(y1, y2) = s(x1, x2); rw [← hmk, Sym2.eq_swap], hadj0'.1.ne⟩
    have hx21_c : (colorClassV H c (1 - a)).Adj x2 x1 :=
      (colorClassV_adj H c (1 - a) x2 x1).mpr ⟨hx12.symm, by rw [Sym2.eq_swap]; exact hx12_opp⟩
    let cyc_1a : (colorClassV H c (1 - a)).Walk x1 x1 := wp_c.concat hx21_c
    refine (hc_d (1 - a)).1 cyc_1a ?_
    rw [Walk.isCycle_def, Walk.isTrail_def]
    have hsupp_nd : wp_c.support.Nodup := by
      dsimp only [wp_c]
      rw [Walk.support_map]
      simp [wp.2.support_nodup]
    have hpos : ∀ {u v : W} (q : H0.Walk u v), u ≠ v → 0 < q.length := fun q h => by
      cases q with
      | nil => exact False.elim (h rfl)
      | cons _ _ => simp
    have hlen_pos : 0 < wp_c.length := by
      dsimp only [wp_c]
      rw [Walk.length_map]
      exact hpos wp.1 hne_x12
    have hcyc_1a_len : 1 ≤ cyc_1a.length := by
      dsimp only [cyc_1a]; rw [Walk.length_concat]; omega
    have hcyc_nil : cyc_1a ≠ Walk.nil := by
      intro hn; rw [hn, Walk.length_nil] at hcyc_1a_len; omega
    have hedges_nd : cyc_1a.edges.Nodup := by
      dsimp only [cyc_1a]
      rw [Walk.edges_concat, List.concat_eq_append, List.nodup_append]
      refine ⟨(Walk.isPath_def _ |>.mpr hsupp_nd).isTrail.edges_nodup, by simp, ?_⟩
      intro e he1 e' he2 hee'
      simp only [List.mem_singleton] at he2
      subst he2 hee'
      exact hnot_x12_wp he1
    have hsupp_tail : cyc_1a.support.tail.Nodup := by
      cases hw_c : wp_c with
      | nil => rw [hw_c, Walk.length_nil] at hlen_pos; omega
      | @cons x1 m x2 h1m rest =>
        have hsup_cyc : cyc_1a.support = x1 :: (rest.support ++ [x1]) := by
          dsimp only [cyc_1a]
          rw [Walk.support_concat, hw_c, Walk.support_cons]
          rfl
        rw [hsup_cyc, List.tail_cons]
        rw [hw_c, Walk.support_cons] at hsupp_nd
        exact (List.nodup_cons.mp hsupp_nd).2 |> fun hr =>
          List.nodup_append.mpr ⟨hr, by simp, fun z hz z' hz' hzz' => by
            simp only [List.mem_singleton] at hz'
            subst hz' hzz'
            exact (List.nodup_cons.mp hsupp_nd).1 hz⟩
    exact ⟨hedges_nd, hcyc_nil, hsupp_tail⟩
  have hacyc_c'_opp : (colorClassV H c' (1 - a)).IsAcyclic := by
    have hle : colorClassV H c' (1 - a) ≤ (H0 ⊔ SimpleGraph.edge p x1) ⊔ SimpleGraph.edge p x2 := by
      intro u v huv
      rw [colorClassV_adj] at huv
      by_cases h1 : s(u, v) = s(p, x1)
      · rw [Sym2.eq_iff] at h1
        exact Or.inl (Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨h1, huv.1.ne⟩))
      · by_cases h2 : s(u, v) = s(p, x2)
        · rw [Sym2.eq_iff] at h2
          exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨h2, huv.1.ne⟩)
        · have hx12_ne : s(u, v) ≠ s(x1, x2) := by
            intro h
            have hce := huv.2
            rw [h, hc'_x12] at hce
            exact opp_fin2_ne_elim a hce.symm
          have hce := huv.2
          rw [hc'_other u v hx12_ne h1 h2] at hce
          exact Or.inl (Or.inl ⟨(colorClassV_adj H c (1 - a) u v).mpr ⟨huv.1, hce⟩, fun h => hx12_ne h.1⟩)
    exact (hH1_acyc.sup_edge_of_not_reachable hnr_px2_H1).anti hle
  have hdeg_preserve : ∀ z : W, z ≠ p → z ≠ x1 → z ≠ x2 → ∀ i : Fin 2,
      (colorClassV H c' i).degree z = (colorClassV H c i).degree z := by
    intro z hzp hzx1 hzx2 i
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [mem_neighborFinset, colorClassV_adj]
    have h1 : s(z, w) ≠ s(x1, x2) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hzx1 rfl; exact hzx2 rfl]
    have h2 : s(z, w) ≠ s(p, x1) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hzp rfl; exact hzx1 rfl]
    have h3 : s(z, w) ≠ s(p, x2) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hzp rfl; exact hzx2 rfl]
    rw [hc'_other z w h1 h2 h3]
  have hdeg_x1_a : (colorClassV H c' a).degree x1 = (colorClassV H c a).degree x1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hp_mem : p ∈ (colorClassV H c a).neighborFinset x1 :=
      (mem_neighborFinset _ x1 p).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hpx1.symm, by rw [Sym2.eq_swap]; exact hc_px1⟩)
    have hx2_not : x2 ∉ ((colorClassV H c a).neighborFinset x1).erase p := by
      intro hm
      have := (mem_neighborFinset _ x1 x2).mp (Finset.mem_erase.mp hm).2
      rw [colorClassV_adj] at this
      exact opp_fin2_ne_elim a (this.2.symm.trans hx12_opp).symm
    have heq : (colorClassV H c' a).neighborFinset x1 = insert x2 (((colorClassV H c a).neighborFinset x1).erase p) := by
      ext z
      rw [Finset.mem_insert, Finset.mem_erase, mem_neighborFinset, mem_neighborFinset, colorClassV_adj, colorClassV_adj]
      constructor
      · rintro ⟨hz, hcz⟩
        by_cases hzx2 : z = x2
        · exact Or.inl hzx2
        · right
          have hzp : z ≠ p := by
            rintro rfl
            rw [Sym2.eq_swap, hc'_px1] at hcz
            exact opp_fin2_ne_elim a hcz
          have hs1 : s(x1, z) ≠ s(x1, x2) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h⟩ | ⟨h1, _⟩ <;> [exact hzx2 h; exact hne_x12 h1]
          have hs2 : s(x1, z) ≠ s(p, x1) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hne_px1 h.symm; exact hzp h]
          have hs3 : s(x1, z) ≠ s(p, x2) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h, _⟩ | ⟨h1, _⟩ <;> [exact hne_px1 h.symm; exact hne_x12 h1]
          exact ⟨hzp, hz, (hc'_other x1 z hs1 hs2 hs3).symm.trans hcz⟩
      · rintro (rfl | ⟨hzp, hz, hcz⟩)
        · exact ⟨hx12, hc'_x12⟩
        · have hzx2 : z ≠ x2 := by
            rintro rfl
            exact opp_fin2_ne_elim a (hcz.symm.trans hx12_opp).symm
          have hs1 : s(x1, z) ≠ s(x1, x2) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h⟩ | ⟨h1, _⟩ <;> [exact hzx2 h; exact hne_x12 h1]
          have hs2 : s(x1, z) ≠ s(p, x1) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hne_px1 h.symm; exact hzp h]
          have hs3 : s(x1, z) ≠ s(p, x2) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h, _⟩ | ⟨h1, _⟩ <;> [exact hne_px1 h.symm; exact hne_x12 h1]
          exact ⟨hz, (hc'_other x1 z hs1 hs2 hs3).trans hcz⟩
    rw [heq, Finset.card_insert_of_notMem hx2_not, Finset.card_erase_add_one hp_mem]
  have hdeg_x1_opp : (colorClassV H c' (1 - a)).degree x1 = (colorClassV H c (1 - a)).degree x1 := by
    have hs1 := colorClassV_degree_add_elim H c' x1 a
    have hs2 := colorClassV_degree_add_elim H c x1 a
    omega
  have hdeg_x2_a : (colorClassV H c' a).degree x2 = (colorClassV H c a).degree x2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hp_mem : p ∈ (colorClassV H c a).neighborFinset x2 :=
      (mem_neighborFinset _ x2 p).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hpx2.symm, by rw [Sym2.eq_swap]; exact hc_px2⟩)
    have hx1_not : x1 ∉ ((colorClassV H c a).neighborFinset x2).erase p := by
      intro hm
      have := (mem_neighborFinset _ x2 x1).mp (Finset.mem_erase.mp hm).2
      rw [colorClassV_adj] at this
      exact opp_fin2_ne_elim a (by rw [← hx12_opp, Sym2.eq_swap]; exact this.2)
    have heq : (colorClassV H c' a).neighborFinset x2 = insert x1 (((colorClassV H c a).neighborFinset x2).erase p) := by
      ext z
      rw [Finset.mem_insert, Finset.mem_erase, mem_neighborFinset, mem_neighborFinset, colorClassV_adj, colorClassV_adj]
      constructor
      · rintro ⟨hz, hcz⟩
        by_cases hzx1 : z = x1
        · exact Or.inl hzx1
        · right
          have hzp : z ≠ p := by
            rintro rfl
            rw [Sym2.eq_swap, hc'_px2] at hcz
            exact opp_fin2_ne_elim a hcz
          have hs1 : s(x2, z) ≠ s(x1, x2) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hne_x12 h.symm; exact hzx1 h]
          have hs2 : s(x2, z) ≠ s(p, x1) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hne_px2 h1.symm; exact hne_x12 h1.symm]
          have hs3 : s(x2, z) ≠ s(p, x2) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hne_px2 h.symm; exact hzp h]
          exact ⟨hzp, hz, (hc'_other x2 z hs1 hs2 hs3).symm.trans hcz⟩
      · rintro (rfl | ⟨hzp, hz, hcz⟩)
        · exact ⟨hx12.symm, by rw [Sym2.eq_swap]; exact hc'_x12⟩
        · have hzx1 : z ≠ x1 := by
            rintro rfl
            exact opp_fin2_ne_elim a (by rw [← hx12_opp, Sym2.eq_swap]; exact hcz)
          have hs1 : s(x2, z) ≠ s(x1, x2) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hne_x12 h.symm; exact hzx1 h]
          have hs2 : s(x2, z) ≠ s(p, x1) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hne_px2 h1.symm; exact hne_x12 h1.symm]
          have hs3 : s(x2, z) ≠ s(p, x2) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hne_px2 h.symm; exact hzp h]
          exact ⟨hz, (hc'_other x2 z hs1 hs2 hs3).trans hcz⟩
    rw [heq, Finset.card_insert_of_notMem hx1_not, Finset.card_erase_add_one hp_mem]
  have hdeg_x2_opp : (colorClassV H c' (1 - a)).degree x2 = (colorClassV H c (1 - a)).degree x2 := by
    have hs1 := colorClassV_degree_add_elim H c' x2 a
    have hs2 := colorClassV_degree_add_elim H c x2 a
    omega
  have hlin' : IsLinearColoringV H c' := by
    rw [isLinearColoringV_iff_degree]
    intro i
    refine ⟨?_, fun z => ?_⟩
    · by_cases hi : i = a
      · rw [hi]; exact hacyc_c'_a
      · rw [eq_opp_of_ne_fin2 hi]; exact hacyc_c'_opp
    · by_cases hzp : z = p
      · rw [hzp]
        by_cases hi : i = a
        · rw [hi, hdeg_p_a]; omega
        · rw [eq_opp_of_ne_fin2 hi, hdeg_p_opp]
      · by_cases hzx1 : z = x1
        · rw [hzx1]
          by_cases hi : i = a
          · rw [hi, hdeg_x1_a]; exact (hc_d a).2 x1
          · rw [eq_opp_of_ne_fin2 hi, hdeg_x1_opp]; exact (hc_d (1 - a)).2 x1
        · by_cases hzx2 : z = x2
          · rw [hzx2]
            by_cases hi : i = a
            · rw [hi, hdeg_x2_a]; exact (hc_d a).2 x2
            · rw [eq_opp_of_ne_fin2 hi, hdeg_x2_opp]; exact (hc_d (1 - a)).2 x2
          · rw [hdeg_preserve z hzp hzx1 hzx2 i]; exact (hc_d i).2 z
  exact ⟨hlin', hdeg_p_opp, hdeg_p_a, hdeg_preserve⟩

/-- Unconditional Twin-C4 Outer Non-Adjacency: two outer neighbors of `p` off `{v1, v2}`
cannot be adjacent in any minimal counterexample. -/
theorem twinC4_outer_nonadj_same {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 x1 x2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1_1 : x1 ≠ v1) (hx1_2 : x1 ≠ v2) (hpx1 : G.Adj p x1)
    (hx2_1 : x2 ≠ v1) (hx2_2 : x2 ≠ v2) (hpx2 : G.Adj p x2)
    (hx12_ne : x1 ≠ x2) :
    ¬ G.Adj x1 x2 := by
  intro hx12_adj
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let S12 := ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  let x1_12 : V12 := ⟨⟨x1, hx1_2⟩, fun h => hx1_1 (congrArg Subtype.val h)⟩
  let x2_12 : V12 := ⟨⟨x2, hx2_2⟩, fun h => hx2_1 (congrArg Subtype.val h)⟩
  have hcard_lt : Fintype.card V12 < Fintype.card V := card_induce2_lt h12
  have hdeg12 : IsDegenerateV G12 2 :=
    isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12
  have hmax12 : G12.maxDegree ≤ 4 :=
    (maxDegree_induce_le G1 S12).trans ((maxDegree_induce_le G S1).trans hmin.2.1)
  obtain ⟨c12, hc12⟩ := hmin.2.2.2 V12 G12 hcard_lt hdeg12 hmax12
  obtain ⟨a, ha_p, ha_w⟩ :=
    twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
  have hp12_deg : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hnpw : ¬ G.Adj p w :=
    pivot_twinC4_nonadj hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
  have hw_ne_p : w12 ≠ p12 := fun h => hpw.symm (congrArg Subtype.val (congrArg Subtype.val h))
  have hw_ne_x1 : w12 ≠ x1_12 := by
    rintro h
    have he : w = x1 := congrArg Subtype.val (congrArg Subtype.val h)
    subst he
    exact hnpw hpx1
  have hw_ne_x2 : w12 ≠ x2_12 := by
    rintro h
    have he : w = x2 := congrArg Subtype.val (congrArg Subtype.val h)
    subst he
    exact hnpw hpx2
  have hpx1_12 : G12.Adj p12 x1_12 := hpx1
  have hpx2_12 : G12.Adj p12 x2_12 := hpx2
  have hx12_12 : G12.Adj x1_12 x2_12 := hx12_adj
  have hne_px1 : p12 ≠ x1_12 := hpx1_12.ne
  have hne_px2 : p12 ≠ x2_12 := hpx2_12.ne
  have hne_x12 : x1_12 ≠ x2_12 := hx12_12.ne
  let c' : Sym2 V12 → Fin 2 := fun e =>
    if e = s(x1_12, x2_12) then a
    else if e = s(p12, x1_12) ∨ e = s(p12, x2_12) then 1 - a
    else c12 e
  have hswap :=
    triangle_swap_preserves_2lf G12 c12 hc12 hne_px1 hne_px2 hne_x12 hp12_deg hpx1_12 hpx2_12 hx12_12 ha_p
  change IsLinearColoringV G12 c' ∧
    (colorClassV G12 c' (1 - a)).degree p12 = 2 ∧
    (colorClassV G12 c' a).degree p12 = 0 ∧
    (∀ z : V12, z ≠ p12 → z ≠ x1_12 → z ≠ x2_12 → ∀ i : Fin 2,
      (colorClassV G12 c' i).degree z = (colorClassV G12 c12 i).degree z) at hswap
  rcases hswap with ⟨hc', hp_opp, hp_a, hpres⟩
  obtain ⟨b, hb_p, hb_w⟩ :=
    twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c' hc'
  change (colorClassV G12 c' b).degree p12 = 2 at hb_p
  change (colorClassV G12 c' b).degree w12 = 2 at hb_w
  have hw_a' : (colorClassV G12 c' a).degree w12 = 2 := by
    rw [hpres w12 hw_ne_p hw_ne_x1 hw_ne_x2 a]
    exact ha_w
  have hw_opp0' : (colorClassV G12 c' (1 - a)).degree w12 = 0 := by
    have hsum := colorClassV_degree_add_elim G12 c' w12 a
    have hw_deg : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
    omega
  by_cases hba : b = a
  · rw [hba] at hb_p; omega
  · rw [eq_opp_of_ne_fin2 hba] at hb_w; omega

/-- Unconditional Twin-C4 Triangle-Freedom: no vertex of `{p, w, v1, v2}` lies on a triangle in `G`. -/
theorem twinC4_no_triangle {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ∀ z ∈ ({p, w, v1, v2} : Finset V), ∀ u v : V, G.Adj z u → G.Adj z v → ¬ G.Adj u v := by
  have hnpw : ¬ G.Adj p w :=
    pivot_twinC4_nonadj hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
  have honly1 : ∀ z, G.Adj v1 z → z = p ∨ z = w := by
    obtain ⟨a, b, _, ha, hb, honly⟩ := exists_pair_of_degree_eq_two G hv1
    rcases (honly p).mp hpv1.symm with rfl | rfl <;> rcases (honly w).mp hwv1.symm with h2 | h2
    · exact False.elim (hpw h2.symm)
    · subst h2; exact fun z hz => (honly z).mp hz
    · subst h2; exact fun z hz => ((honly z).mp hz).symm
    · exact False.elim (hpw h2.symm)
  have honly2 : ∀ z, G.Adj v2 z → z = p ∨ z = w := by
    obtain ⟨a, b, _, ha, hb, honly⟩ := exists_pair_of_degree_eq_two G hv2
    rcases (honly p).mp hpv2.symm with rfl | rfl <;> rcases (honly w).mp hwv2.symm with h2 | h2
    · exact False.elim (hpw h2.symm)
    · subst h2; exact fun z hz => (honly z).mp hz
    · subst h2; exact fun z hz => ((honly z).mp hz).symm
    · exact False.elim (hpw h2.symm)
  have hp_tri : ∀ u v : V, G.Adj p u → G.Adj p v → ¬ G.Adj u v := by
    intro u v hpu hpv huv
    by_cases hu1 : u = v1
    · subst hu1
      rcases honly1 v huv with rfl | rfl
      · exact G.loopless.irrefl _ hpv
      · exact hnpw hpv
    · by_cases hu2 : u = v2
      · subst hu2
        rcases honly2 v huv with rfl | rfl
        · exact G.loopless.irrefl _ hpv
        · exact hnpw hpv
      · by_cases hv_1 : v = v1
        · subst hv_1
          rcases honly1 u huv.symm with rfl | rfl
          · exact G.loopless.irrefl _ hpu
          · exact hnpw hpu
        · by_cases hv_2 : v = v2
          · subst hv_2
            rcases honly2 u huv.symm with rfl | rfl
            · exact G.loopless.irrefl _ hpu
            · exact hnpw hpu
          · exact twinC4_outer_nonadj_same hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
              hu1 hu2 hpu hv_1 hv_2 hpv huv.ne huv
  have hw_tri : ∀ u v : V, G.Adj w u → G.Adj w v → ¬ G.Adj u v := by
    intro u v hwu hwv huv
    by_cases hu1 : u = v1
    · subst hu1
      rcases honly1 v huv with rfl | rfl
      · exact hnpw hwv.symm
      · exact G.loopless.irrefl _ hwv
    · by_cases hu2 : u = v2
      · subst hu2
        rcases honly2 v huv with rfl | rfl
        · exact hnpw hwv.symm
        · exact G.loopless.irrefl _ hwv
      · by_cases hv_1 : v = v1
        · subst hv_1
          rcases honly1 u huv.symm with rfl | rfl
          · exact hnpw hwu.symm
          · exact G.loopless.irrefl _ hwu
        · by_cases hv_2 : v = v2
          · subst hv_2
            rcases honly2 u huv.symm with rfl | rfl
            · exact hnpw hwu.symm
            · exact G.loopless.irrefl _ hwu
          · exact twinC4_outer_nonadj_same hmin hw4 hp4 hv1 hv2 hwv1 hpv1 hwv2 hpv2 h12 hpw.symm
              hu1 hu2 hwu hv_1 hv_2 hwv huv.ne huv
  intro z hz u v hzu hzv huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact hp_tri u v hzu hzv huv
  · exact hw_tri u v hzu hzv huv
  · rcases honly1 u hzu with rfl | rfl <;> rcases honly1 v hzv with rfl | rfl
    · exact G.loopless.irrefl _ huv
    · exact hnpw huv
    · exact hnpw huv.symm
    · exact G.loopless.irrefl _ huv
  · rcases honly2 u hzu with rfl | rfl <;> rcases honly2 v hzv with rfl | rfl
    · exact G.loopless.irrefl _ huv
    · exact hnpw huv
    · exact hnpw huv.symm
    · exact G.loopless.irrefl _ huv

end TriangleSwap

section CommonOuterNeighborElim

private lemma not_both_reachable_of_deg_one_aux :
    ∀ (k : ℕ) (U : Type) [Fintype U] [DecidableEq U] (F : SimpleGraph U) [DecidableRel F.Adj],
      (∀ w : U, F.degree w ≤ 2) → ∀ {x y z : U},
      x ≠ y → x ≠ z → y ≠ z →
      F.degree x = 1 → F.degree y ≤ 1 → F.degree z ≤ 1 →
      ∀ (p1 : F.Walk x y), p1.IsPath → ∀ (p2 : F.Walk x z), p2.IsPath →
      p1.length ≤ k → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro U _ _ F _ hmax2 x y z hxy hxz hyz hx1 hy1 hz1 p1 hp1 p2 hp2 hlen
    cases p1 with
    | nil => exact hxy rfl
    | @cons x u1 _ h1 q1 =>
      cases p2 with
      | nil => exact hxz rfl
      | @cons _ u2 _ h2 q2 =>
        have hu12 : u1 = u2 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one] at hx1
          rcases hx1 with ⟨u0, hu0⟩
          have m1 : u1 ∈ F.neighborFinset x := (mem_neighborFinset F x u1).mpr h1
          have m2 : u2 ∈ F.neighborFinset x := (mem_neighborFinset F x u2).mpr h2
          rw [hu0, Finset.mem_singleton] at m1 m2
          exact m1.trans m2.symm
        subst hu12
        by_cases huy : u1 = y
        · subst huy
          cases q1 with
          | cons h q1' =>
            have hnd := hp1.support_nodup
            simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
            exact hnd.2.1 q1'.end_mem_support
          | nil =>
            cases q2 with
            | nil => exact hyz rfl
            | @cons _ v _ huv q2' =>
              have hvx : v ≠ x := by
                intro h
                subst h
                have hnd := hp2.support_nodup
                simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                exact hnd.1 (Or.inr q2'.start_mem_support)
              have hsub : ({x, v} : Finset U) ⊆ F.neighborFinset u1 := by
                intro w hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl <;> rw [mem_neighborFinset]
                · exact h1.symm
                · exact huv
              have hc := Finset.card_le_card hsub
              rw [Finset.card_pair hvx.symm, SimpleGraph.card_neighborFinset_eq_degree] at hc
              omega
        · by_cases huz : u1 = z
          · subst huz
            cases q2 with
            | cons h q2' =>
              have hnd := hp2.support_nodup
              simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
              exact hnd.2.1 q2'.end_mem_support
            | nil =>
              cases q1 with
              | nil => exact hyz.symm rfl
              | @cons _ v _ huv q1' =>
                have hvx : v ≠ x := by
                  intro h
                  subst h
                  have hnd := hp1.support_nodup
                  simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                  exact hnd.1 (Or.inr q1'.start_mem_support)
                have hsub : ({x, v} : Finset U) ⊆ F.neighborFinset u1 := by
                  intro w hw
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl <;> rw [mem_neighborFinset]
                  · exact h1.symm
                  · exact huv
                have hc := Finset.card_le_card hsub
                rw [Finset.card_pair hvx.symm, SimpleGraph.card_neighborFinset_eq_degree] at hc
                omega
          · let S' : Set U := {w : U | w ≠ x}
            let F' := F.induce S'
            have hmem_q1 : ∀ w ∈ q1.support, w ∈ S' := by
              intro w hw heq
              subst heq
              have hnd := hp1.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 hw
            have hmem_q2 : ∀ w ∈ q2.support, w ∈ S' := by
              intro w hw heq
              subst heq
              have hnd := hp2.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 hw
            let u1' : {w : U // w ∈ S'} := ⟨u1, h1.ne'⟩
            let y' : {w : U // w ∈ S'} := ⟨y, hxy.symm⟩
            let z' : {w : U // w ∈ S'} := ⟨z, hxz.symm⟩
            let q1' : F'.Walk u1' y' := q1.induce S' hmem_q1
            let q2' : F'.Walk u1' z' := q2.induce S' hmem_q2
            have hq1_path : q1'.IsPath := by
              rw [Walk.isPath_def]
              have hmap : (q1'.map (Embedding.induce S').toHom).support = q1.support :=
                congrArg Walk.support (Walk.map_induce q1 hmem_q1)
              rw [Walk.support_map] at hmap
              have hnd1 : q1.support.Nodup := by
                have hnd := hp1.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.2
              rw [← hmap] at hnd1
              exact List.Nodup.of_map _ hnd1
            have hq2_path : q2'.IsPath := by
              rw [Walk.isPath_def]
              have hmap : (q2'.map (Embedding.induce S').toHom).support = q2.support :=
                congrArg Walk.support (Walk.map_induce q2 hmem_q2)
              rw [Walk.support_map] at hmap
              have hnd2 : q2.support.Nodup := by
                have hnd := hp2.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.2
              rw [← hmap] at hnd2
              exact List.Nodup.of_map _ hnd2
            have hlen_lt : q1'.length < k := by
              have hl : q1'.length = q1.length := by
                have hm := congrArg Walk.length (Walk.map_induce q1 hmem_q1)
                rw [Walk.length_map] at hm
                exact hm
              rw [Walk.length_cons] at hlen
              omega
            have hmax2' : ∀ w : {w : U // w ∈ S'}, F'.degree w ≤ 2 :=
              fun w => (degree_induce_le F S' w).trans (hmax2 w.1)
            have hu1_deg_le : F'.degree u1' ≤ 1 := by
              have hadd := degree_induce_ne_add_one F h1
              have hm := hmax2 u1
              dsimp only [F', S', u1'] at *
              omega
            have hu1_deg_pos : 0 < F'.degree u1' := by
              have hne_uy : u1' ≠ y' := fun h => huy (congrArg Subtype.val h)
              have hadj_u := q1'.adj_snd (Walk.not_nil_of_ne hne_uy)
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset F' u1' _).mpr hadj_u⟩
            have hu1_deg1 : F'.degree u1' = 1 := by omega
            have hy1' : F'.degree y' ≤ 1 := (degree_induce_le F S' y').trans hy1
            have hz1' : F'.degree z' ≤ 1 := (degree_induce_le F S' z').trans hz1
            exact ih q1'.length hlen_lt {w : U // w ∈ S'} F' hmax2'
              (fun h => huy (congrArg Subtype.val h))
              (fun h => huz (congrArg Subtype.val h))
              (fun h => hyz (congrArg Subtype.val h))
              hu1_deg1 hy1' hz1' q1' hq1_path q2' hq2_path le_rfl

private lemma not_both_reachable_of_deg_one {U : Type} [Fintype U] [DecidableEq U]
    (F : SimpleGraph U) [DecidableRel F.Adj] (hmax2 : ∀ w : U, F.degree w ≤ 2)
    {x y z : U} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx1 : F.degree x = 1) (hy1 : F.degree y ≤ 1) (hz1 : F.degree z ≤ 1) :
    ¬ (F.Reachable x y ∧ F.Reachable x z) := by
  rintro ⟨⟨p1⟩, ⟨p2⟩⟩
  exact not_both_reachable_of_deg_one_aux p1.toPath.1.length U F hmax2
    hxy hxz hyz hx1 hy1 hz1 p1.toPath.1 p1.toPath.2 p2.toPath.1 p2.toPath.2 le_rfl

private lemma sup_edge_not_reachable_of_base {U : Type} [DecidableEq U]
    (F : SimpleGraph U) (w y x1 x2 : U)
    (hx1w : x1 ≠ w) (hx2w : x2 ≠ w)
    (hF_w0 : ∀ z, ¬ F.Adj w z)
    (hnr : ¬ F.Reachable x1 x2) :
    ¬ (F ⊔ SimpleGraph.edge w y).Reachable x1 x2 := by
  rintro ⟨q⟩
  have hcol : ∀ {a b : U} (p : (F ⊔ SimpleGraph.edge w y).Walk a b),
      F.Reachable (if a = w then y else a) (if b = w then y else b) := by
    intro a b p
    induction p with
    | nil => exact Reachable.refl _
    | @cons a m b ham _ ih =>
      rcases ham with hF | hE
      · have haw : a ≠ w := fun h => hF_w0 m (h ▸ hF)
        have hmw : m ≠ w := fun h => hF_w0 a (h ▸ hF.symm)
        simp only [haw, hmw, ↓reduceIte] at ih ⊢
        exact hF.reachable.trans ih
      · rw [SimpleGraph.edge_adj] at hE
        rcases hE with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩
        · simpa only [↓reduceIte, hne.symm] using ih
        · simpa only [↓reduceIte, hne] using ih
  have hr := hcol q
  simp only [hx1w, hx2w, ↓reduceIte] at hr
  exact hnr hr

private lemma exists_unique_fourth_nbr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {p v1 v2 x : V} (hp4 : G.degree p = 4)
    (hpv1 : G.Adj p v1) (hpv2 : G.Adj p v2) (hpx : G.Adj p x)
    (h12 : v1 ≠ v2) (hx1 : x ≠ v1) (hx2 : x ≠ v2) :
    ∃ x1 : V, x1 ≠ v1 ∧ x1 ≠ v2 ∧ x1 ≠ x ∧ G.Adj p x1 ∧
      (∀ z : V, G.Adj p z → z = v1 ∨ z = v2 ∨ z = x ∨ z = x1) := by
  let S3 : Finset V := {v1, v2, x}
  have hS3_sub : S3 ⊆ G.neighborFinset p := by
    intro z hz
    simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> rw [mem_neighborFinset] <;> assumption
  have hS3_card : S3.card = 3 := by
    dsimp only [S3]
    rw [Finset.card_insert_of_notMem (by simp [h12, hx1.symm]), Finset.card_pair hx2.symm]
  have hrem_card : ((G.neighborFinset p) \ S3).card = 1 := by
    rw [Finset.card_sdiff_of_subset hS3_sub, SimpleGraph.card_neighborFinset_eq_degree, hp4, hS3_card]
  rw [Finset.card_eq_one] at hrem_card
  rcases hrem_card with ⟨x1, hx1_eq⟩
  have hx1_mem : x1 ∈ (G.neighborFinset p) \ S3 := by rw [hx1_eq]; simp
  rw [Finset.mem_sdiff, mem_neighborFinset] at hx1_mem
  have hx1_not : x1 ∉ S3 := hx1_mem.2
  simp only [S3, Finset.mem_insert, Finset.mem_singleton, not_or] at hx1_not
  refine ⟨x1, hx1_not.1, hx1_not.2.1, hx1_not.2.2, hx1_mem.1, fun z hz => ?_⟩
  by_cases hzS : z ∈ S3
  · simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with rfl | rfl | rfl <;> tauto
  · have hzm : z ∈ (G.neighborFinset p) \ S3 :=
      Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G p z).mpr hz, hzS⟩
    rw [hx1_eq, Finset.mem_singleton] at hzm
    exact Or.inr (Or.inr (Or.inr hzm))

private lemma card_induce_four_lt {V : Type} [Fintype V] [DecidableEq V]
    {S : Set V} [Fintype {z : V // z ∈ S}] {v : V} (hv : v ∉ S) :
    Fintype.card {z : V // z ∈ S} < Fintype.card V := by
  have heq : Fintype.card {z : V // z ∈ S} ≤ Fintype.card {z : V // z ≠ v} := by
    refine Fintype.card_le_of_injective (fun z => ⟨z.1, fun h => hv (by rw [← h]; exact z.2)⟩) ?_
    intro a b h
    exact Subtype.ext (congrArg (fun z : {z : V // z ≠ v} => z.1) h)
  exact heq.trans_lt (card_subtype_ne_lt v)

private lemma not_deg2_adj_v {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v1 p w x : V}
    (hv1 : G.degree v1 = 2) (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1) (hpw : p ≠ w)
    (hxp : x ≠ p) (hxw : x ≠ w) : ¬ G.Adj x v1 := by
  intro h
  obtain ⟨u, hpu, hvw, honly⟩ := exists_pair_from_adj_deg_two_elim G hv1 hpv1.symm
  rcases honly w hwv1.symm with rfl | rfl
  · rcases honly x h.symm with rfl | rfl
    · exact hpw rfl
    · exact hpw rfl
  · rcases honly x h.symm with rfl | rfl
    · exact hxp rfl
    · exact hxw rfl

private lemma deg_in_induced_pw {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v u : W} (hne : u ≠ v)
    (c' : Sym2 {x : W // x ≠ v} → Fin 2) (col : W → Fin 2) (i : Fin 2)
    (hcol_ne : col u ≠ i) :
    (colorClassV H (extendColoring v c' col) i).degree u =
      (colorClassV (H.induce {x : W | x ≠ v}) c' i).degree ⟨u, hne⟩ := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x hx => ⟨x, fun hxv => by
    rw [mem_neighborFinset, colorClassV_adj] at hx
    subst hxv
    have hc := hx.2
    rw [extendColoring_self_right] at hc
    exact hcol_ne hc⟩) ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset, colorClassV_adj] at hx
    have hxv : x ≠ v := by
      rintro rfl
      have hc := hx.2
      rw [extendColoring_self_right] at hc
      exact hcol_ne hc
    rw [mem_neighborFinset, colorClassV_adj, induce_adj]
    have h2 := hx.2
    rw [extendColoring_ne v u x c' col hne hxv] at h2
    exact ⟨hx.1, h2⟩
  · intro a _ b _ h
    exact congrArg Subtype.val h
  · intro y hy
    rw [mem_neighborFinset, colorClassV_adj, induce_adj] at hy
    refine ⟨y.1, (mem_neighborFinset _ u y.1).mpr ?_, Subtype.ext rfl⟩
    rw [colorClassV_adj]
    exact ⟨hy.1, (extendColoring_ne v u y.1 c' col hne y.2).trans hy.2⟩

private lemma deg_in_induced_pw_eq_col {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v u : W} (hadj : H.Adj v u)
    (c' : Sym2 {x : W // x ≠ v} → Fin 2) (col : W → Fin 2) (i : Fin 2)
    (hcol_eq : col u = i) :
    (colorClassV H (extendColoring v c' col) i).degree u =
      (colorClassV (H.induce {x : W | x ≠ v}) c' i).degree ⟨u, hadj.ne'⟩ + 1 := by
  classical
  let Gc := colorClassV H (extendColoring v c' col) i
  let Gc' := colorClassV (H.induce {x : W | x ≠ v}) c' i
  have hvmem : v ∈ Gc.neighborFinset u := by
    rw [mem_neighborFinset, colorClassV_adj, extendColoring_self_right]
    exact ⟨hadj.symm, hcol_eq⟩
  have hcard : Gc'.degree ⟨u, hadj.ne'⟩ = ((Gc.neighborFinset u).erase v).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      rw [mem_neighborFinset, colorClassV_adj, induce_adj] at hx
      rw [Finset.mem_erase, mem_neighborFinset, colorClassV_adj,
        extendColoring_ne v u x.1 c' col hadj.ne' x.2]
      exact ⟨x.2, hx⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro y hy
      rw [Finset.mem_erase, mem_neighborFinset, colorClassV_adj] at hy
      rw [extendColoring_ne v u y c' col hadj.ne' hy.1] at hy
      exact ⟨⟨y, hy.1⟩, (mem_neighborFinset Gc' ⟨u, hadj.ne'⟩ ⟨y, hy.1⟩).mpr (by
        rw [colorClassV_adj]; exact hy.2), rfl⟩
  rw [hcard, Finset.card_erase_add_one hvmem, SimpleGraph.card_neighborFinset_eq_degree]

private lemma deg_in_induced_pw_not_adj {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v u : W} (hne : u ≠ v) (hnadj : ¬ H.Adj v u)
    (c' : Sym2 {x : W // x ≠ v} → Fin 2) (col : W → Fin 2) (i : Fin 2) :
    (colorClassV H (extendColoring v c' col) i).degree u =
      (colorClassV (H.induce {x : W | x ≠ v}) c' i).degree ⟨u, hne⟩ := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x hx => ⟨x, fun hxv => by
    rw [mem_neighborFinset, colorClassV_adj] at hx
    subst hxv
    exact hnadj hx.1.symm⟩) ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset, colorClassV_adj] at hx
    have hxv : x ≠ v := fun h => hnadj (h ▸ hx.1.symm)
    rw [mem_neighborFinset, colorClassV_adj, induce_adj]
    have h2 := hx.2
    rw [extendColoring_ne v u x c' col hne hxv] at h2
    exact ⟨hx.1, h2⟩
  · intro a _ b _ h
    exact congrArg Subtype.val h
  · intro y hy
    rw [mem_neighborFinset, colorClassV_adj, induce_adj] at hy
    refine ⟨y.1, (mem_neighborFinset _ u y.1).mpr ?_, Subtype.ext rfl⟩
    rw [colorClassV_adj]
    exact ⟨hy.1, (extendColoring_ne v u y.1 c' col hne y.2).trans hy.2⟩

private lemma exists_le_one_color_elim {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (c : Sym2 W → Fin 2) {u : W}
    (hu : H.degree u ≤ 3) :
    ∃ a : Fin 2, (colorClassV H c a).degree u ≤ 1 := by
  have hsum := sum_colorClass_degrees H c u
  by_cases h0 : (colorClassV H c 0).degree u ≤ 1
  · exact ⟨0, h0⟩
  · exact ⟨1, by omega⟩

private lemma degree_colorClassV_extend_deg2_diff_at_v {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {v u1 u2 : W}
    (hne : u1 ≠ u2) (h1 : H.Adj v u1) (h2 : H.Adj v u2)
    (honly : ∀ z : W, H.Adj v z → z = u1 ∨ z = u2)
    (c' : Sym2 {x : W // x ≠ v} → Fin 2) (i1 i2 : Fin 2) (hdiff : i1 ≠ i2)
    (i : Fin 2) :
    (colorClassV H (extendColoring v c' (fun z => if z = u1 then i1 else i2)) i).degree v = 1 := by
  let col : W → Fin 2 := fun z => if z = u1 then i1 else i2
  change (colorClassV H (extendColoring v c' col) i).degree v = 1
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hi1 : i = i1
  · have hi2 : i ≠ i2 := fun h => hdiff (hi1.symm.trans h)
    have heq : (colorClassV H (extendColoring v c' col) i).neighborFinset v = {u1} := by
      ext z
      rw [mem_neighborFinset, colorClassV_adj, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, hcz⟩
        rcases honly z hz with rfl | rfl
        · rfl
        · rw [extendColoring_self_left] at hcz
          dsimp only [col] at hcz
          rw [if_neg hne.symm] at hcz
          exact False.elim (hi2 hcz.symm)
      · rintro rfl
        refine ⟨h1, ?_⟩
        rw [extendColoring_self_left]
        dsimp only [col]
        rw [if_pos rfl, hi1]
    rw [heq, Finset.card_singleton]
  · have hi2 : i = i2 := by fin_cases i <;> fin_cases i1 <;> fin_cases i2 <;> simp_all
    have heq : (colorClassV H (extendColoring v c' col) i).neighborFinset v = {u2} := by
      ext z
      rw [mem_neighborFinset, colorClassV_adj, Finset.mem_singleton]
      constructor
      · rintro ⟨hz, hcz⟩
        rcases honly z hz with rfl | rfl
        · rw [extendColoring_self_left] at hcz
          dsimp only [col] at hcz
          rw [if_pos rfl] at hcz
          exact False.elim (hi1 hcz.symm)
        · rfl
      · rintro rfl
        refine ⟨h2, ?_⟩
        rw [extendColoring_self_left]
        dsimp only [col]
        rw [if_neg hne.symm, hi2]
    rw [heq, Finset.card_singleton]

private lemma abstract_two_deg2_common_nbr_H_mono {U : Type} [Fintype U] [DecidableEq U]
    (K : SimpleGraph U) [DecidableRel K.Adj]
    {p w x x1 y1 : U}
    (hpw : p ≠ w) (hnpw : ¬ K.Adj p w)
    (hp2 : K.degree p = 2) (hw2 : K.degree w = 2)
    (hx4 : K.degree x = 4) (hx1_deg4 : K.degree x1 ≤ 4) (hy1_deg4 : K.degree y1 ≤ 4)
    (hpx : K.Adj p x) (hpx1 : K.Adj p x1)
    (hwx : K.Adj w x) (hwy1 : K.Adj w y1)
    (hx1_x : x1 ≠ x) (hy1_x : y1 ≠ x) (hx1_ne_y1 : x1 ≠ y1)
    (hx1_not_w : ¬ K.Adj w x1)
    (hforced : ∀ (cK : Sym2 U → Fin 2), IsLinearColoringV K cK →
      ∃ b : Fin 2, (colorClassV K cK b).degree p = 2 ∧ (colorClassV K cK b).degree w = 2)
    (c_pw : Sym2 {z : {z : U // z ≠ p} // z ≠ (⟨w, hpw.symm⟩ : {z : U // z ≠ p})} → Fin 2)
    (hc_pw : IsLinearColoringV
      ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ ⟨w, hpw.symm⟩}) c_pw) :
    ∃ a : Fin 2,
      (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ ⟨w, hpw.symm⟩}) c_pw a).degree
        ⟨⟨x, hpx.ne'⟩, fun h => hwx.ne' (congrArg Subtype.val h)⟩ = 2 ∧
      (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ ⟨w, hpw.symm⟩}) c_pw a).degree
        ⟨⟨x1, hpx1.ne'⟩, fun h => hnpw (by have heq : x1 = w := congrArg Subtype.val h; exact heq ▸ hpx1)⟩ = 2 := by
  have hy1_pw1 : y1 ≠ p := fun h => hnpw (h ▸ hwy1).symm
  let w_p : {z : U // z ≠ p} := ⟨w, hpw.symm⟩
  let x_p : {z : U // z ≠ p} := ⟨x, hpx.ne'⟩
  let x1_p : {z : U // z ≠ p} := ⟨x1, hpx1.ne'⟩
  let y1_p : {z : U // z ≠ p} := ⟨y1, hy1_pw1⟩
  let x_pw : {z : {z : U // z ≠ p} // z ≠ w_p} := ⟨x_p, fun h => hwx.ne' (congrArg Subtype.val h)⟩
  let x1_pw : {z : {z : U // z ≠ p} // z ≠ w_p} :=
    ⟨x1_p, fun h => hnpw (by have heq : x1 = w := congrArg Subtype.val h; exact heq ▸ hpx1)⟩
  let y1_pw : {z : {z : U // z ≠ p} // z ≠ w_p} := ⟨y1_p, fun h => hwy1.ne' (congrArg Subtype.val h)⟩
  change IsLinearColoringV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw at hc_pw
  have hK_adj_wx : (K.induce {z : U | z ≠ p}).Adj w_p x_p := hwx
  have hK_adj_wy1 : (K.induce {z : U | z ≠ p}).Adj w_p y1_p := hwy1
  have hdeg_p_w : (K.induce {z : U | z ≠ p}).degree w_p = 2 := by
    rw [degree_induce_ne_of_not_adj K w_p.2 (fun h => hnpw h), hw2]
  have hdeg_x_p : (K.induce {z : U | z ≠ p}).degree x_p + 1 = K.degree x :=
    degree_induce_ne_add_one K hpx
  have hdeg_x_pw : ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}).degree x_pw + 1 =
      (K.induce {z : U | z ≠ p}).degree x_p :=
    degree_induce_ne_add_one (K.induce {z : U | z ≠ p}) hK_adj_wx
  have hx_pw_eq2 : ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}).degree x_pw = 2 := by omega
  have hdeg_x1_p : (K.induce {z : U | z ≠ p}).degree x1_p ≤ 3 := by
    have hadd := degree_induce_ne_add_one K hpx1
    change (K.induce {z : U | z ≠ p}).degree x1_p + 1 = K.degree x1 at hadd
    omega
  have hx1_not_w_p : ¬ (K.induce {z : U | z ≠ p}).Adj w_p x1_p := fun h => hx1_not_w h
  have hdeg_x1_pw : ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}).degree x1_pw ≤ 3 := by
    have hx1_ne_wp : x1_p ≠ w_p := x1_pw.2
    have h1 : ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}).degree ⟨x1_p, hx1_ne_wp⟩ =
        (K.induce {z : U | z ≠ p}).degree x1_p := by
      convert degree_induce_ne_of_not_adj (K.induce {z : U | z ≠ p}) hx1_ne_wp hx1_not_w_p
    exact h1.trans_le hdeg_x1_p
  have hdeg_y1_pw : ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}).degree y1_pw ≤ 3 := by
    have hadd := degree_induce_ne_add_one (K.induce {z : U | z ≠ p}) hK_adj_wy1
    change ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}).degree y1_pw + 1 =
      (K.induce {z : U | z ≠ p}).degree y1_p at hadd
    have hy1_p_le : (K.induce {z : U | z ≠ p}).degree y1_p ≤ K.degree y1 :=
      degree_induce_le K {z : U | z ≠ p} y1_p
    omega
  have honly_wp : ∀ z, (K.induce {z : U | z ≠ p}).Adj w_p z → z = x_p ∨ z = y1_p := by
    obtain ⟨u, _, _, honly⟩ := exists_pair_from_adj_deg_two_elim (K.induce {z : U | z ≠ p}) hdeg_p_w hK_adj_wx
    rcases honly y1_p hK_adj_wy1 with hyx | rfl
    · exact False.elim (hy1_x (congrArg Subtype.val hyx))
    · exact honly
  have honly_p : ∀ z, K.Adj p z → z = x ∨ z = x1 := by
    obtain ⟨u, _, _, honly⟩ := exists_pair_from_adj_deg_two_elim K hp2 hpx
    rcases honly x1 hpx1 with hxx | rfl
    · exact False.elim (hx1_x hxx)
    · exact honly
  have hne_xy_p : x_p ≠ y1_p := fun h => hy1_x (congrArg Subtype.val h).symm
  have hx_ne_x1_pw : x_pw ≠ x1_pw := fun h => hx1_x (congrArg Subtype.val (congrArg Subtype.val h)).symm
  have hx_ne_y1_pw : x_pw ≠ y1_pw := fun h => hy1_x (congrArg Subtype.val (congrArg Subtype.val h)).symm
  have hx1_ne_y1_pw : x1_pw ≠ y1_pw := fun h => hx1_ne_y1 (congrArg Subtype.val (congrArg Subtype.val h))
  have hc_pw_d := (isLinearColoringV_iff_degree
    ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw).mp hc_pw
  by_cases hmono_x : ∃ a : Fin 2,
      (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw a).degree x_pw = 2
  · obtain ⟨a, ha_x⟩ := hmono_x
    have hx_opp0 :
        (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw (1 - a)).degree x_pw = 0 := by
      have hs := colorClassV_degree_add_elim
        ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw x_pw a
      omega
    by_cases hx1_eq2 :
        (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw a).degree x1_pw = 2
    · exact ⟨a, ha_x, hx1_eq2⟩
    · have hx1_le1 :
          (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw a).degree x1_pw ≤ 1 := by
        have hle := (hc_pw_d a).2 x1_pw
        omega
      obtain ⟨c2, hc2⟩ := exists_le_one_color_elim
        ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw hdeg_y1_pw
      have hcp_ext : ∃ c_p : Sym2 {z : U // z ≠ p} → Fin 2,
          IsLinearColoringV (K.induce {z : U | z ≠ p}) c_p ∧
          (colorClassV (K.induce {z : U | z ≠ p}) c_p (1 - a)).degree x_p = 1 ∧
          (colorClassV (K.induce {z : U | z ≠ p}) c_p a).degree x1_p ≤ 1 := by
        by_cases hc2_opp : c2 = 1 - a
        · rw [hc2_opp] at hc2
          let colw : {z : U // z ≠ p} → Fin 2 := fun _ => 1 - a
          let c_p := extendColoring w_p c_pw colw
          have hnr : ¬ (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw (1 - a)).Reachable
              x_pw y1_pw :=
            not_reachable_of_degree_zero hx_opp0 (fun h => hne_xy_p (congrArg Subtype.val h))
          have hc_p : IsLinearColoringV (K.induce {z : U | z ≠ p}) c_p :=
            isLinearColoringV_extend_deg2_same (K.induce {z : U | z ≠ p}) hne_xy_p hK_adj_wx hK_adj_wy1 honly_wp
              c_pw hc_pw (1 - a) (by change (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw (1 - a)).degree x_pw ≤ 1; omega) hc2 hnr
          refine ⟨c_p, hc_p, ?_, ?_⟩
          · change (colorClassV (K.induce {z : U | z ≠ p}) (extendColoring w_p c_pw colw) (1 - a)).degree x_p = 1
            rw [deg_in_induced_pw_eq_col (K.induce {z : U | z ≠ p}) hK_adj_wx c_pw colw (1 - a) rfl]
            exact congrArg (· + 1) hx_opp0
          · rw [deg_in_induced_pw_not_adj (K.induce {z : U | z ≠ p}) x1_pw.2 hx1_not_w_p c_pw colw a]
            exact hx1_le1
        · let colw : {z : U // z ≠ p} → Fin 2 := fun z => if z = x_p then 1 - a else c2
          let c_p := extendColoring w_p c_pw colw
          have hdiff : 1 - a ≠ c2 := fun h => hc2_opp h.symm
          have hc_p : IsLinearColoringV (K.induce {z : U | z ≠ p}) c_p :=
            isLinearColoringV_extend_deg2_diff (K.induce {z : U | z ≠ p}) hne_xy_p hK_adj_wx hK_adj_wy1 honly_wp
              c_pw hc_pw (1 - a) c2 hdiff
              (by change (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw (1 - a)).degree x_pw ≤ 1; omega) hc2
          refine ⟨c_p, hc_p, ?_, ?_⟩
          · have hcolx : colw x_p = 1 - a := by dsimp only [colw]; exact if_pos rfl
            change (colorClassV (K.induce {z : U | z ≠ p}) (extendColoring w_p c_pw colw) (1 - a)).degree x_p = 1
            rw [deg_in_induced_pw_eq_col (K.induce {z : U | z ≠ p}) hK_adj_wx c_pw colw (1 - a) hcolx]
            exact congrArg (· + 1) hx_opp0
          · rw [deg_in_induced_pw_not_adj (K.induce {z : U | z ≠ p}) x1_pw.2 hx1_not_w_p c_pw colw a]
            exact hx1_le1
      obtain ⟨c_p, hc_p, hxp_opp1, hx1p_a1⟩ := hcp_ext
      let colp : U → Fin 2 := fun z => if z = x then 1 - a else a
      let cK := extendColoring p c_p colp
      have hcK : IsLinearColoringV K cK :=
        isLinearColoringV_extend_deg2_diff K hx1_x.symm hpx hpx1 honly_p c_p hc_p
          (1 - a) a (opp_fin2_ne_elim a) (by change (colorClassV (K.induce {z : U | z ≠ p}) c_p (1 - a)).degree x_p ≤ 1; omega) hx1p_a1
      obtain ⟨b, hb_p, _⟩ := hforced cK hcK
      have hp_a_eq1 : (colorClassV K cK a).degree p = 1 :=
        degree_colorClassV_extend_deg2_diff_at_v K hx1_x.symm hpx hpx1 honly_p c_p
          (1 - a) a (opp_fin2_ne_elim a) a
      have hp_opp_eq1 : (colorClassV K cK (1 - a)).degree p = 1 :=
        degree_colorClassV_extend_deg2_diff_at_v K hx1_x.symm hpx hpx1 honly_p c_p
          (1 - a) a (opp_fin2_ne_elim a) (1 - a)
      exfalso
      by_cases hba : b = a
      · rw [hba] at hb_p; omega
      · rw [eq_opp_of_ne_fin2 hba] at hb_p; omega
  · push Not at hmono_x
    have hx_0_eq1 :
        (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw 0).degree x_pw = 1 := by
      have h0le := (hc_pw_d 0).2 x_pw
      have h1le := (hc_pw_d 1).2 x_pw
      have hsum := sum_colorClass_degrees ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw x_pw
      have hn0 := hmono_x 0
      have hn1 := hmono_x 1
      omega
    have hx_1_eq1 :
        (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw 1).degree x_pw = 1 := by
      have hsum := sum_colorClass_degrees ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw x_pw
      omega
    have hx_both1 : ∀ j : Fin 2,
        (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw j).degree x_pw = 1 := fun j => by
      fin_cases j <;> assumption
    obtain ⟨c1, hc1⟩ := exists_le_one_color_elim
      ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw hdeg_x1_pw
    obtain ⟨c2, hc2⟩ := exists_le_one_color_elim
      ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw hdeg_y1_pw
    exfalso
    by_cases hc12_ne : c1 ≠ c2
    · let colw : {z : U // z ≠ p} → Fin 2 := fun z => if z = x_p then c1 else c2
      let c_p := extendColoring w_p c_pw colw
      have hc_p : IsLinearColoringV (K.induce {z : U | z ≠ p}) c_p :=
        isLinearColoringV_extend_deg2_diff (K.induce {z : U | z ≠ p}) hne_xy_p hK_adj_wx hK_adj_wy1 honly_wp
          c_pw hc_pw c1 c2 hc12_ne
          (by change (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw c1).degree x_pw ≤ 1; rw [hx_both1 c1]) hc2
      have hxp_c2 : (colorClassV (K.induce {z : U | z ≠ p}) c_p c2).degree x_p = 1 := by
        have hcol : colw x_p ≠ c2 := by dsimp only [colw]; rw [if_pos rfl]; exact hc12_ne
        change (colorClassV (K.induce {z : U | z ≠ p}) (extendColoring w_p c_pw colw) c2).degree x_p = 1
        rw [deg_in_induced_pw (K.induce {z : U | z ≠ p}) x_pw.2 c_pw colw c2 hcol]
        exact hx_both1 c2
      have hx1p_c1 : (colorClassV (K.induce {z : U | z ≠ p}) c_p c1).degree x1_p ≤ 1 := by
        change (colorClassV (K.induce {z : U | z ≠ p}) (extendColoring w_p c_pw colw) c1).degree x1_p ≤ 1
        rw [deg_in_induced_pw_not_adj (K.induce {z : U | z ≠ p}) x1_pw.2 hx1_not_w_p c_pw colw c1]
        exact hc1
      let colp : U → Fin 2 := fun z => if z = x then c2 else c1
      let cK := extendColoring p c_p colp
      have hcK : IsLinearColoringV K cK :=
        isLinearColoringV_extend_deg2_diff K hx1_x.symm hpx hpx1 honly_p c_p hc_p
          c2 c1 hc12_ne.symm (by change (colorClassV (K.induce {z : U | z ≠ p}) c_p c2).degree x_p ≤ 1; omega) hx1p_c1
      obtain ⟨b, hb_p, _⟩ := hforced cK hcK
      have hp_b : (colorClassV K cK b).degree p = 1 :=
        degree_colorClassV_extend_deg2_diff_at_v K hx1_x.symm hpx hpx1 honly_p c_p
          c2 c1 hc12_ne.symm b
      omega
    · have hc12_eq : c1 = c2 := Classical.not_not.mp hc12_ne
      subst hc12_eq
      have hnot_both := not_both_reachable_of_deg_one
        (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw c1)
        (fun z => (hc_pw_d c1).2 z) hx_ne_x1_pw hx_ne_y1_pw hx1_ne_y1_pw (hx_both1 c1) hc1 hc2
      by_cases hxy1 :
          (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw c1).Reachable x_pw y1_pw
      · have hnr_x_x1 : ¬ (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw c1).Reachable
            x_pw x1_pw :=
          fun h => hnot_both ⟨h, hxy1⟩
        let c_opp : Fin 2 := 1 - c1
        have hdiff_o : c_opp ≠ c1 := opp_fin2_ne_elim c1
        let colw : {z : U // z ≠ p} → Fin 2 := fun z => if z = x_p then c_opp else c1
        let c_p := extendColoring w_p c_pw colw
        have hc_p : IsLinearColoringV (K.induce {z : U | z ≠ p}) c_p :=
          isLinearColoringV_extend_deg2_diff (K.induce {z : U | z ≠ p}) hne_xy_p hK_adj_wx hK_adj_wy1 honly_wp
            c_pw hc_pw c_opp c1 hdiff_o
            (by change (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw c_opp).degree x_pw ≤ 1; rw [hx_both1 c_opp]) hc2
        have hxp_c1 : (colorClassV (K.induce {z : U | z ≠ p}) c_p c1).degree x_p ≤ 1 := by
          have hcol : colw x_p ≠ c1 := by dsimp only [colw]; rw [if_pos rfl]; exact hdiff_o
          have hx_ne_wp : x_p ≠ w_p := x_pw.2
          change (colorClassV (K.induce {z : U | z ≠ p}) (extendColoring w_p c_pw colw) c1).degree x_p ≤ 1
          rw [deg_in_induced_pw (K.induce {z : U | z ≠ p}) hx_ne_wp c_pw colw c1 hcol]
          exact le_of_eq (hx_both1 c1)
        have hx1p_c1 : (colorClassV (K.induce {z : U | z ≠ p}) c_p c1).degree x1_p ≤ 1 := by
          change (colorClassV (K.induce {z : U | z ≠ p}) (extendColoring w_p c_pw colw) c1).degree x1_p ≤ 1
          rw [deg_in_induced_pw_not_adj (K.induce {z : U | z ≠ p}) x1_pw.2 hx1_not_w_p c_pw colw c1]
          exact hc1
        have hnr_xp_x1p : ¬ (colorClassV (K.induce {z : U | z ≠ p}) c_p c1).Reachable x_p x1_p := by
          let L := liftSubgraph w_p
            (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw c1)
          have hle : colorClassV (K.induce {z : U | z ≠ p}) c_p c1 ≤ L ⊔ SimpleGraph.edge w_p y1_p := by
            refine colorClassV_extend_le_sup_edge (K.induce {z : U | z ≠ p}) w_p y1_p c_pw colw c1 fun z hz hcolz => ?_
            rcases honly_wp z hz with rfl | rfl
            · dsimp only [colw] at hcolz; rw [if_pos rfl] at hcolz; exact False.elim (hdiff_o hcolz)
            · rfl
          have hnr_L : ¬ L.Reachable x_p x1_p := by
            intro hrl
            exact hnr_x_x1 ((liftSubgraph_reachable_iff w_p _ x_pw.2 x1_pw.2).mp hrl)
          have hnr_sup : ¬ (L ⊔ SimpleGraph.edge w_p y1_p).Reachable x_p x1_p :=
            sup_edge_not_reachable_of_base L w_p y1_p x_p x1_p x_pw.2 x1_pw.2 (fun _ h => h.1 rfl) hnr_L
          exact fun h => hnr_sup (h.mono hle)
        let cK := extendColoring p c_p (fun _ => c1)
        have hcK : IsLinearColoringV K cK :=
          isLinearColoringV_extend_deg2_same K hx1_x.symm hpx hpx1 honly_p c_p hc_p
            c1 (by change (colorClassV (K.induce {z : U | z ≠ p}) c_p c1).degree x_p ≤ 1; omega) hx1p_c1 hnr_xp_x1p
        obtain ⟨b, _, hb_w⟩ := hforced cK hcK
        have hw_b : (colorClassV K cK b).degree w = 1 := by
          change (colorClassV K (extendColoring p c_p (fun _ => c1)) b).degree w = 1
          rw [deg_in_induced_pw_not_adj K w_p.2 hnpw c_p (fun _ => c1) b]
          exact degree_colorClassV_extend_deg2_diff_at_v (K.induce {z : U | z ≠ p}) hne_xy_p hK_adj_wx hK_adj_wy1
            honly_wp c_pw c_opp c1 hdiff_o b
        omega
      · let colw : {z : U // z ≠ p} → Fin 2 := fun _ => c1
        let c_p := extendColoring w_p c_pw colw
        have hc_p : IsLinearColoringV (K.induce {z : U | z ≠ p}) c_p :=
          isLinearColoringV_extend_deg2_same (K.induce {z : U | z ≠ p}) hne_xy_p hK_adj_wx hK_adj_wy1 honly_wp
            c_pw hc_pw c1
            (by change (colorClassV ((K.induce {z : U | z ≠ p}).induce {z : {z : U // z ≠ p} | z ≠ w_p}) c_pw c1).degree x_pw ≤ 1; rw [hx_both1 c1])
            hc2 hxy1
        let c_opp : Fin 2 := 1 - c1
        have hdiff_o : c_opp ≠ c1 := opp_fin2_ne_elim c1
        have hxp_opp : (colorClassV (K.induce {z : U | z ≠ p}) c_p c_opp).degree x_p ≤ 1 := by
          have hx_ne_wp : x_p ≠ w_p := x_pw.2
          change (colorClassV (K.induce {z : U | z ≠ p}) (extendColoring w_p c_pw colw) c_opp).degree x_p ≤ 1
          rw [deg_in_induced_pw (K.induce {z : U | z ≠ p}) hx_ne_wp c_pw colw c_opp hdiff_o.symm]
          exact le_of_eq (hx_both1 c_opp)
        have hx1p_c1 : (colorClassV (K.induce {z : U | z ≠ p}) c_p c1).degree x1_p ≤ 1 := by
          change (colorClassV (K.induce {z : U | z ≠ p}) (extendColoring w_p c_pw colw) c1).degree x1_p ≤ 1
          rw [deg_in_induced_pw_not_adj (K.induce {z : U | z ≠ p}) x1_pw.2 hx1_not_w_p c_pw colw c1]
          exact hc1
        let colp : U → Fin 2 := fun z => if z = x then c_opp else c1
        let cK := extendColoring p c_p colp
        have hcK : IsLinearColoringV K cK :=
          isLinearColoringV_extend_deg2_diff K hx1_x.symm hpx hpx1 honly_p c_p hc_p
            c_opp c1 hdiff_o (by change (colorClassV (K.induce {z : U | z ≠ p}) c_p c_opp).degree x_p ≤ 1; omega) hx1p_c1
        obtain ⟨b, hb_p, _⟩ := hforced cK hcK
        have hp_b : (colorClassV K cK b).degree p = 1 :=
          degree_colorClassV_extend_deg2_diff_at_v K hx1_x.symm hpx hpx1 honly_p c_p
            c_opp c1 hdiff_o b
        omega

private lemma twinC4_common_nbr_H_forced_mono_side {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 x x1 y1 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hx1_1 : x1 ≠ v1) (hx1_2 : x1 ≠ v2) (hx1_x : x1 ≠ x) (hpx1 : G.Adj p x1)
    (hy1_1 : y1 ≠ v1) (hy1_2 : y1 ≠ v2) (hy1_x : y1 ≠ x) (hwy1 : G.Adj w y1)
    (cH : Sym2 {z : V // z ∈ ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)} → Fin 2)
    (hcH : IsLinearColoringV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH) :
    let SH : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
    have hnpw : ¬ G.Adj p w := pivot_twinC4_nonadj hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    have hx1_pw : x1 ≠ p ∧ x1 ≠ w := ⟨hpx1.ne', fun h => hnpw (h ▸ hpx1)⟩
    ∃ a : Fin 2,
      (colorClassV (G.induce SH) cH a).degree ⟨x, hx1, hx2, hpx.ne', hwx.ne'⟩ = 2 ∧
      (colorClassV (G.induce SH) cH a).degree ⟨x1, hx1_1, hx1_2, hx1_pw.1, hx1_pw.2⟩ = 2 := by
  intro SH hnpw hx1_pw
  let H := G.induce SH
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let S12 := ({z : V1 | z ≠ v1_1} : Set V1)
  let V12 := {z : V1 // z ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  let x_12 : V12 := ⟨⟨x, hx2⟩, fun h => hx1 (congrArg Subtype.val h)⟩
  let x1_12 : V12 := ⟨⟨x1, hx1_2⟩, fun h => hx1_1 (congrArg Subtype.val h)⟩
  let y1_12 : V12 := ⟨⟨y1, hy1_2⟩, fun h => hy1_1 (congrArg Subtype.val h)⟩
  have hpw12 : p12 ≠ w12 := fun h => hpw (congrArg Subtype.val (congrArg Subtype.val h))
  let Sp12 : Set V12 := {z : V12 | z ≠ p12}
  let V12_p := {z : V12 // z ∈ Sp12}
  let w_p : V12_p := ⟨w12, hpw12.symm⟩
  let Sw_p : Set V12_p := {z : V12_p | z ≠ w_p}
  let V12_pw := {z : V12_p // z ∈ Sw_p}
  let G12_pw := (G12.induce Sp12).induce Sw_p
  let e : V12_pw ≃ {z : V // z ∈ SH} :=
    { toFun := fun z => ⟨z.1.1.1.1,
        fun h => z.1.1.2 (Subtype.ext h),
        z.1.1.1.2,
        fun h => z.1.2 (Subtype.ext (Subtype.ext h)),
        fun h => z.2 (Subtype.ext (Subtype.ext (Subtype.ext h)))⟩
      invFun := fun z => ⟨⟨⟨⟨z.1, z.2.2.1⟩, fun h => z.2.1 (congrArg Subtype.val h)⟩,
        fun h => z.2.2.2.1 (congrArg Subtype.val (congrArg Subtype.val h))⟩,
        fun h => z.2.2.2.2 (congrArg Subtype.val (congrArg Subtype.val (congrArg Subtype.val h)))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let c_pw : Sym2 V12_pw → Fin 2 := fun s => cH (Sym2.map e s)
  have hc_pw : IsLinearColoringV G12_pw c_pw :=
    isLinearColoringV_of_inj_hom ⟨e, fun h => h⟩ e.injective cH hcH
  have hmax12 : G12.maxDegree ≤ 4 :=
    (maxDegree_induce_le G1 S12).trans ((maxDegree_induce_le G S1).trans hmin.2.1)
  have hdeg_G12_w : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hdeg_G12_p : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hnpw_12 : ¬ G12.Adj p12 w12 := hnpw
  have hx1_ne_y1 : x1 ≠ y1 := by
    intro heq
    subst heq
    exact twinC4_no_two_common_nbrs hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      ⟨x_12, x1_12, fun h => hx1_x (congrArg Subtype.val (congrArg Subtype.val h)).symm,
        hpx, hpx1, hwx, hwy1⟩
  have hx1_not_w_12 : ¬ G12.Adj w12 x1_12 := fun hadj =>
    twinC4_no_two_common_nbrs hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      ⟨x_12, x1_12, fun h => hx1_x (congrArg Subtype.val (congrArg Subtype.val h)).symm, hpx, hpx1, hwx, hadj⟩
  have hx4_G : G.degree x = 4 := twinC4_common_nbr_deg4 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw hx1 hx2 hpx hwx
  have hx_not_v1 : ¬ G.Adj x v1 := not_deg2_adj_v hv1 hpv1 hwv1 hpw hpx.ne' hwx.ne'
  have hx_not_v2 : ¬ G.Adj x v2 := not_deg2_adj_v hv2 hpv2 hwv2 hpw hpx.ne' hwx.ne'
  have hdeg_x_G1 : G1.degree ⟨x, hx2⟩ = 4 := by
    rw [degree_induce_ne_of_not_adj G hx2 (fun h => hx_not_v2 h.symm), hx4_G]
  have hdeg_x_G12 : G12.degree x_12 = 4 := by
    rw [degree_induce_ne_of_not_adj G1 x_12.2 (fun h => hx_not_v1 h.symm), hdeg_x_G1]
  have hdeg_x1_12 : G12.degree x1_12 ≤ 4 := (G12.degree_le_maxDegree x1_12).trans hmax12
  have hdeg_y1_12 : G12.degree y1_12 ≤ 4 := (G12.degree_le_maxDegree y1_12).trans hmax12
  have hx1_x_12 : x1_12 ≠ x_12 := fun h => hx1_x (congrArg Subtype.val (congrArg Subtype.val h))
  have hy1_x_12 : y1_12 ≠ x_12 := fun h => hy1_x (congrArg Subtype.val (congrArg Subtype.val h))
  have hx1_ne_y1_12 : x1_12 ≠ y1_12 := fun h => hx1_ne_y1 (congrArg Subtype.val (congrArg Subtype.val h))
  obtain ⟨a, ha_x, ha_x1⟩ :=
    abstract_two_deg2_common_nbr_H_mono G12 hpw12 hnpw_12 hdeg_G12_p hdeg_G12_w
      hdeg_x_G12 hdeg_x1_12 hdeg_y1_12 hpx hpx1 hwx hwy1 hx1_x_12 hy1_x_12 hx1_ne_y1_12 hx1_not_w_12
      (fun cK hcK => twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw cK hcK)
      c_pw hc_pw
  refine ⟨a, ?_, ?_⟩
  · let u_x : V12_pw := ⟨⟨x_12, show x_12 ≠ p12 from fun h => hpx.ne' (congrArg Subtype.val (congrArg Subtype.val h))⟩,
        fun h => hwx.ne' (congrArg Subtype.val (congrArg Subtype.val (congrArg Subtype.val h)))⟩
    have hmap_x := degree_colorClassV_map_equiv e G12_pw H (fun _ _ => Iff.rfl) cH a u_x
    have hx_pw_eq : e u_x = ⟨x, hx1, hx2, hpx.ne', hwx.ne'⟩ := rfl
    rw [← hx_pw_eq]
    exact hmap_x.trans (by convert ha_x)
  · let u_x1 : V12_pw := ⟨⟨x1_12, show x1_12 ≠ p12 from fun h => hpx1.ne' (congrArg Subtype.val (congrArg Subtype.val h))⟩,
        fun h => hnpw_12 (by have heq : x1_12 = w12 := congrArg Subtype.val h; exact heq ▸ hpx1)⟩
    have hmap_x1 := degree_colorClassV_map_equiv e G12_pw H (fun _ _ => Iff.rfl) cH a u_x1
    have hx1_pw_eq : e u_x1 = ⟨x1, hx1_1, hx1_2, hx1_pw.1, hx1_pw.2⟩ := rfl
    rw [← hx1_pw_eq]
    exact hmap_x1.trans (by convert ha_x1)

/-- Unconditional Common-Outer-Neighbor Forced Monochromaticity on `H = G \ {v1, v2, p, w}`:
in every 2-linear coloring of `H`, all three vertices `x, x1, y1` must have degree 2 in the SAME color. -/
theorem twinC4_common_nbr_H_forced_mono {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 x x1 y1 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hx1_1 : x1 ≠ v1) (hx1_2 : x1 ≠ v2) (hx1_x : x1 ≠ x) (hpx1 : G.Adj p x1)
    (hy1_1 : y1 ≠ v1) (hy1_2 : y1 ≠ v2) (hy1_x : y1 ≠ x) (hwy1 : G.Adj w y1)
    (cH : Sym2 {z : V // z ∈ ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)} → Fin 2)
    (hcH : IsLinearColoringV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH) :
    let SH : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
    have hnpw : ¬ G.Adj p w := pivot_twinC4_nonadj hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    have hx1_pw : x1 ≠ p ∧ x1 ≠ w := ⟨hpx1.ne', fun h => hnpw (h ▸ hpx1)⟩
    have hy1_pw : y1 ≠ p ∧ y1 ≠ w := ⟨fun h => hnpw (h ▸ hwy1).symm, hwy1.ne'⟩
    ∃ a : Fin 2,
      (colorClassV (G.induce SH) cH a).degree ⟨x, hx1, hx2, hpx.ne', hwx.ne'⟩ = 2 ∧
      (colorClassV (G.induce SH) cH a).degree ⟨x1, hx1_1, hx1_2, hx1_pw.1, hx1_pw.2⟩ = 2 ∧
      (colorClassV (G.induce SH) cH a).degree ⟨y1, hy1_1, hy1_2, hy1_pw.1, hy1_pw.2⟩ = 2 := by
  intro SH hnpw hx1_pw hy1_pw
  obtain ⟨a, ha_x, ha_x1⟩ :=
    twinC4_common_nbr_H_forced_mono_side hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      hx1 hx2 hpx hwx hx1_1 hx1_2 hx1_x hpx1 hy1_1 hy1_2 hy1_x hwy1 cH hcH
  let SH' : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ w ∧ z ≠ p}
  let eSwap : {z : V // z ∈ SH'} ≃ {z : V // z ∈ SH} :=
    { toFun := fun z => ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.2, z.2.2.2.1⟩
      invFun := fun z => ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.2, z.2.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let cH' : Sym2 {z : V // z ∈ SH'} → Fin 2 := fun s => cH (Sym2.map eSwap s)
  have hcH' : IsLinearColoringV (G.induce SH') cH' :=
    isLinearColoringV_of_inj_hom ⟨eSwap, fun h => h⟩ eSwap.injective cH hcH
  obtain ⟨b, hb_x, hb_y1⟩ :=
    twinC4_common_nbr_H_forced_mono_side hmin hw4 hp4 hv1 hv2 hwv1 hpv1 hwv2 hpv2 h12 hpw.symm
      hx1 hx2 hwx hpx hy1_1 hy1_2 hy1_x hwy1 hx1_1 hx1_2 hx1_x hpx1 cH' hcH'
  have hdeg_eq_swap : ∀ (z : {z : V // z ∈ SH'}) (i : Fin 2),
      (colorClassV (G.induce SH) cH i).degree (eSwap z) =
      (colorClassV (G.induce SH') cH' i).degree z := by
    intro z i
    exact degree_map_equiv eSwap (colorClassV (G.induce SH') cH' i) (colorClassV (G.induce SH) cH i)
      (fun u v => by simp [colorClassV_adj, cH']; rfl) z
  have hb_x_H : (colorClassV (G.induce SH) cH b).degree ⟨x, hx1, hx2, hpx.ne', hwx.ne'⟩ = 2 :=
    (hdeg_eq_swap ⟨x, hx1, hx2, hwx.ne', hpx.ne'⟩ b).trans hb_x
  have hb_y1_H : (colorClassV (G.induce SH) cH b).degree ⟨y1, hy1_1, hy1_2, hy1_pw.1, hy1_pw.2⟩ = 2 :=
    (hdeg_eq_swap ⟨y1, hy1_1, hy1_2, hy1_pw.2, hy1_pw.1⟩ b).trans hb_y1
  have hba : b = a := by
    by_cases hba : b = a
    · exact hba
    · exfalso
      have hs := colorClassV_degree_add_elim (G.induce SH) cH ⟨x, hx1, hx2, hpx.ne', hwx.ne'⟩ a
      have hx4 : G.degree x = 4 :=
        twinC4_common_nbr_deg4 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw hx1 hx2 hpx hwx
      have hle_deg_x2 : (G.induce SH).degree ⟨x, hx1, hx2, hpx.ne', hwx.ne'⟩ ≤ 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : ((G.induce SH).neighborFinset ⟨x, hx1, hx2, hpx.ne', hwx.ne'⟩).image Subtype.val ⊆
            ((G.neighborFinset x).erase p).erase w := by
          intro z hz
          rw [Finset.mem_image] at hz; rcases hz with ⟨z', hz', rfl⟩
          rw [mem_neighborFinset, induce_adj] at hz'
          rw [Finset.mem_erase, Finset.mem_erase, mem_neighborFinset]
          exact ⟨z'.2.2.2.2, z'.2.2.2.1, hz'⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
        have hp_m : p ∈ G.neighborFinset x := (mem_neighborFinset G x p).mpr hpx.symm
        have hw_m : w ∈ (G.neighborFinset x).erase p :=
          Finset.mem_erase.mpr ⟨hpw.symm, (mem_neighborFinset G x w).mpr hwx.symm⟩
        have hx_card : (G.neighborFinset x).card = 4 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hx4]
        rw [Finset.card_erase_of_mem hw_m, Finset.card_erase_of_mem hp_m, hx_card] at hc
        exact hc
      rw [eq_opp_of_ne_fin2 hba] at hb_x_H
      rw [ha_x, hb_x_H] at hs
      omega
  rw [hba] at hb_y1_H
  exact ⟨a, ha_x, ha_x1, hb_y1_H⟩

/-- Unconditional Common-Outer-Neighbor Independence: `{x, x1, y1}` forms an independent set in `G`. -/
theorem twinC4_common_nbr_outer_indep {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 x x1 y1 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hx1_1 : x1 ≠ v1) (hx1_2 : x1 ≠ v2) (hx1_x : x1 ≠ x) (hpx1 : G.Adj p x1)
    (hy1_1 : y1 ≠ v1) (hy1_2 : y1 ≠ v2) (hy1_x : y1 ≠ x) (hwy1 : G.Adj w y1) :
    ¬ G.Adj x x1 ∧ ¬ G.Adj x y1 ∧ ¬ G.Adj x1 y1 := by
  have hnx_x1 : ¬ G.Adj x x1 :=
    twinC4_outer_nonadj_same hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      hx1 hx2 hpx hx1_1 hx1_2 hpx1 hx1_x.symm
  have hnx_y1 : ¬ G.Adj x y1 :=
    twinC4_outer_nonadj_same hmin hw4 hp4 hv1 hv2 hwv1 hpv1 hwv2 hpv2 h12 hpw.symm
      hx1 hx2 hwx hy1_1 hy1_2 hwy1 hy1_x.symm
  refine ⟨hnx_x1, hnx_y1, fun hx1y1 => ?_⟩
  have hnpw : ¬ G.Adj p w := pivot_twinC4_nonadj hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
  have hx1_pw : x1 ≠ p ∧ x1 ≠ w := ⟨hpx1.ne', fun h => hnpw (h ▸ hpx1)⟩
  have hy1_pw : y1 ≠ p ∧ y1 ≠ w := ⟨fun h => hnpw (h ▸ hwy1).symm, hwy1.ne'⟩
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let S12 := ({z : V1 | z ≠ v1_1} : Set V1)
  let V12 := {z : V1 // z ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  let x_12 : V12 := ⟨⟨x, hx2⟩, fun h => hx1 (congrArg Subtype.val h)⟩
  let x1_12 : V12 := ⟨⟨x1, hx1_2⟩, fun h => hx1_1 (congrArg Subtype.val h)⟩
  let y1_12 : V12 := ⟨⟨y1, hy1_2⟩, fun h => hy1_1 (congrArg Subtype.val h)⟩
  have hcard12 : Fintype.card V12 < Fintype.card V := card_induce2_lt h12
  have hdeg12 : IsDegenerateV G12 2 := isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12
  have hmax12 : G12.maxDegree ≤ 4 :=
    (maxDegree_induce_le G1 S12).trans ((maxDegree_induce_le G S1).trans hmin.2.1)
  obtain ⟨c12, hc12⟩ := hmin.2.2.2 V12 G12 hcard12 hdeg12 hmax12
  have hc12_d := (isLinearColoringV_iff_degree G12 c12).mp hc12
  obtain ⟨b, hb_p, hb_w⟩ :=
    twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hmono_adj : ∀ {z : V12}, G12.degree z = 2 → (colorClassV G12 c12 b).degree z = 2 →
      ∀ u, G12.Adj z u → c12 s(z, u) = b := by
    intro z hz2 hbz u hzu
    have hsub : (colorClassV G12 c12 b).neighborFinset z ⊆ G12.neighborFinset z := by
      intro m hm; rw [mem_neighborFinset] at hm ⊢; exact colorClassV_le G12 c12 b hm
    have hnf : (colorClassV G12 c12 b).neighborFinset z = G12.neighborFinset z :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree, hbz, hz2])
    have hu_mem : u ∈ (colorClassV G12 c12 b).neighborFinset z := by
      rw [hnf, mem_neighborFinset]; exact hzu
    exact ((colorClassV_adj G12 c12 b z u).mp ((mem_neighborFinset _ z u).mp hu_mem)).2
  have hc_px : c12 s(p12, x_12) = b := hmono_adj hdeg_p12 hb_p x_12 hpx
  have hc_px1 : c12 s(p12, x1_12) = b := hmono_adj hdeg_p12 hb_p x1_12 hpx1
  have hc_wx : c12 s(w12, x_12) = b := hmono_adj hdeg_w12 hb_w x_12 hwx
  have hc_wy1 : c12 s(w12, y1_12) = b := hmono_adj hdeg_w12 hb_w y1_12 hwy1
  let SH : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
  let H := G.induce SH
  let fH12 : H →g G12 :=
    { toFun := fun z => ⟨⟨z.1, z.2.2.1⟩, fun h => z.2.1 (congrArg Subtype.val h)⟩
      map_rel' := fun h => h }
  have hfH12_inj : Function.Injective fH12 := fun u v h => Subtype.ext (congrArg (fun z : V12 => z.1.1) h)
  let cH : Sym2 {z : V // z ∈ SH} → Fin 2 := fun s => c12 (Sym2.map fH12 s)
  have hcH : IsLinearColoringV H cH := isLinearColoringV_of_inj_hom fH12 hfH12_inj c12 hc12
  let x_H : {z : V // z ∈ SH} := ⟨x, hx1, hx2, hpx.ne', hwx.ne'⟩
  let x1_H : {z : V // z ∈ SH} := ⟨x1, hx1_1, hx1_2, hx1_pw.1, hx1_pw.2⟩
  let y1_H : {z : V // z ∈ SH} := ⟨y1, hy1_1, hy1_2, hy1_pw.1, hy1_pw.2⟩
  have hx_H_b0 : (colorClassV H cH b).degree x_H = 0 := by
    have hsub_pw : ({p12, w12} : Finset V12) ⊆ (colorClassV G12 c12 b).neighborFinset x_12 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> rw [mem_neighborFinset, colorClassV_adj]
      · exact ⟨hpx.symm, by rw [Sym2.eq_swap]; exact hc_px⟩
      · exact ⟨hwx.symm, by rw [Sym2.eq_swap]; exact hc_wx⟩
    have hpw_ne12 : p12 ≠ w12 := fun h => hpw (congrArg Subtype.val (congrArg Subtype.val h))
    have hxb2 : (colorClassV G12 c12 b).neighborFinset x_12 = {p12, w12} :=
      (Finset.eq_of_subset_of_card_le hsub_pw (by
        rw [Finset.card_pair hpw_ne12, SimpleGraph.card_neighborFinset_eq_degree]
        exact (hc12_d b).2 x_12)).symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    rw [mem_neighborFinset, colorClassV_adj] at hz
    have hm : fH12 z ∈ (colorClassV G12 c12 b).neighborFinset x_12 := by
      rw [mem_neighborFinset, colorClassV_adj]
      exact ⟨hz.1, hz.2⟩
    rw [hxb2, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hp | hw
    · exact z.2.2.2.1 (congrArg Subtype.val (congrArg Subtype.val hp))
    · exact z.2.2.2.2 (congrArg Subtype.val (congrArg Subtype.val hw))
  obtain ⟨a, ha_x, ha_x1, ha_y1⟩ :=
    twinC4_common_nbr_H_forced_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      hx1 hx2 hpx hwx hx1_1 hx1_2 hx1_x hpx1 hy1_1 hy1_2 hy1_x hwy1 cH hcH
  change (colorClassV H cH a).degree x_H = 2 at ha_x
  change (colorClassV H cH a).degree x1_H = 2 at ha_x1
  change (colorClassV H cH a).degree y1_H = 2 at ha_y1
  have ha_opp : a = 1 - b := by
    refine eq_opp_of_ne_fin2 fun hab => ?_
    rw [hab] at ha_x
    omega
  subst ha_opp
  have hx1_ne_y1_G : x1 ≠ y1 := by
    intro heq
    subst heq
    exact twinC4_no_two_common_nbrs hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      ⟨x_12, x1_12, fun h => hx1_x (congrArg Subtype.val (congrArg Subtype.val h)).symm,
        hpx, hpx1, hwx, hwy1⟩
  have h12_x1_ne_y1 : x1_12 ≠ y1_12 := fun h => hx1y1.ne (congrArg Subtype.val (congrArg Subtype.val h))
  have hx1_ne_y1_H : x1_H ≠ y1_H := fun h => h12_x1_ne_y1 (congrArg fH12 h)
  have hpw_12 : p12 ≠ w12 := fun h => hpw (congrArg Subtype.val (congrArg Subtype.val h))
  have hpx_12 : p12 ≠ x_12 := fun h => hpx.ne (congrArg Subtype.val (congrArg Subtype.val h))
  have hpx1_12 : p12 ≠ x1_12 := fun h => hpx1.ne (congrArg Subtype.val (congrArg Subtype.val h))
  have hpy1_12 : p12 ≠ y1_12 := fun h => hy1_pw.1 (congrArg Subtype.val (congrArg Subtype.val h)).symm
  have hxw_12 : x_12 ≠ w12 := fun h => hwx.ne' (congrArg Subtype.val (congrArg Subtype.val h))
  have hxx1_12 : x_12 ≠ x1_12 := fun h => hx1_x (congrArg Subtype.val (congrArg Subtype.val h)).symm
  have hxy1_12 : x_12 ≠ y1_12 := fun h => hy1_x (congrArg Subtype.val (congrArg Subtype.val h)).symm
  have hwx1_12 : w12 ≠ x1_12 := fun h => hx1_pw.2 (congrArg Subtype.val (congrArg Subtype.val h)).symm
  have hwy1_12 : w12 ≠ y1_12 := fun h => hwy1.ne (congrArg Subtype.val (congrArg Subtype.val h))
  have hedge_ne : ∀ {a1 b1 a2 b2 : V12}, (a1 ≠ a2 ∨ b1 ≠ b2) → (a1 ≠ b2 ∨ b1 ≠ a2) →
      s(a1, b1) ≠ s(a2, b2) := by
    intro a1 b1 a2 b2 h1 h2 he
    rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h1 with h | h <;> exact h rfl
    · rcases h2 with h | h <;> exact h rfl
  have hx1y1_opp : cH s(x1_H, y1_H) = 1 - b := by
    by_contra hne
    have hb_edge : c12 s(x1_12, y1_12) = b := by
      change cH s(x1_H, y1_H) = b
      by_contra hne2
      exact hne (eq_opp_of_ne_fin2 hne2)
    let Hb := colorClassV G12 c12 b
    let cyc5 : Hb.Walk p12 p12 :=
      Walk.cons ((colorClassV_adj G12 c12 b p12 x_12).mpr ⟨hpx, hc_px⟩)
        (Walk.cons ((colorClassV_adj G12 c12 b x_12 w12).mpr ⟨hwx.symm, by rw [Sym2.eq_swap]; exact hc_wx⟩)
          (Walk.cons ((colorClassV_adj G12 c12 b w12 y1_12).mpr ⟨hwy1, hc_wy1⟩)
            (Walk.cons ((colorClassV_adj G12 c12 b y1_12 x1_12).mpr ⟨hx1y1.symm, by rw [Sym2.eq_swap]; exact hb_edge⟩)
              (Walk.cons ((colorClassV_adj G12 c12 b x1_12 p12).mpr ⟨hpx1.symm, by rw [Sym2.eq_swap]; exact hc_px1⟩) Walk.nil))))
    refine (hc12_d b).1 cyc5 ?_
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, by simp [cyc5], ?_⟩
    · simp only [cyc5, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro (h | h | h | h)
        · exact hedge_ne (Or.inl hpx_12) (Or.inl hpw_12) h
        · exact hedge_ne (Or.inl hpw_12) (Or.inl hpy1_12) h
        · exact hedge_ne (Or.inl hpy1_12) (Or.inl hpx1_12) h
        · exact hedge_ne (Or.inl hpx1_12) (Or.inr hxx1_12) h
      · rintro (h | h | h)
        · exact hedge_ne (Or.inl hxw_12) (Or.inl hxy1_12) h
        · exact hedge_ne (Or.inl hxy1_12) (Or.inl hxx1_12) h
        · exact hedge_ne (Or.inl hxx1_12) (Or.inl hpx_12.symm) h
      · rintro (h | h)
        · exact hedge_ne (Or.inl hwy1_12) (Or.inl hwx1_12) h
        · exact hedge_ne (Or.inl hwx1_12) (Or.inl hpw_12.symm) h
      · intro h
        exact hedge_ne (Or.inl h12_x1_ne_y1.symm) (Or.inl hpy1_12.symm) h
    · simp only [cyc5, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨by rintro (h | h | h | h); exact hxw_12 h; exact hxy1_12 h; exact hxx1_12 h; exact hpx_12 h.symm,
        by rintro (h | h | h); exact hwy1_12 h; exact hwx1_12 h; exact hpw_12 h.symm,
        by rintro (h | h); exact h12_x1_ne_y1 h.symm; exact hpy1_12 h.symm,
        fun h => hpx1_12 h.symm⟩
  have hnr_x1y1 : ¬ (colorClassV H cH b).Reachable x1_H y1_H := by
    rintro ⟨q⟩
    let qp := q.toPath
    let Hb := colorClassV G12 c12 b
    let gHom : colorClassV H cH b →g Hb :=
      { toFun := fH12
        map_rel' := fun {u v} huv => by
          rw [colorClassV_adj] at huv ⊢
          exact ⟨huv.1, huv.2⟩ }
    let qp_g : Hb.Walk x1_12 y1_12 := qp.1.map gHom
    have hx_not_in_qp : x_H ∉ qp.1.support := by
      intro hm
      obtain ⟨u, hu⟩ := mem_support_adj_of_not_nil qp.1 (Walk.not_nil_of_ne hx1_ne_y1_H) hm
      have hpos := Finset.card_pos.mpr ⟨u, (mem_neighborFinset _ x_H u).mpr hu⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree, hx_H_b0] at hpos
      omega
    have hnot_mem_qp_g : ∀ z : V12, z ∈ qp_g.support → z ≠ p12 ∧ z ≠ w12 ∧ z ≠ x_12 := by
      intro z hz
      dsimp only [qp_g] at hz
      rw [Walk.support_map, List.mem_map] at hz
      rcases hz with ⟨u, hu, rfl⟩
      refine ⟨fun h => u.2.2.2.1 (congrArg Subtype.val (congrArg Subtype.val h)),
        fun h => u.2.2.2.2 (congrArg Subtype.val (congrArg Subtype.val h)), fun h => ?_⟩
      have heu : u = x_H := hfH12_inj (Subtype.ext (Subtype.ext (congrArg Subtype.val (congrArg Subtype.val h))))
      subst heu
      exact hx_not_in_qp hu
    have hwy1_b : Hb.Adj y1_12 w12 := (colorClassV_adj _ _ _ _ _).mpr ⟨hwy1.symm, by rw [Sym2.eq_swap]; exact hc_wy1⟩
    have hwx_b : Hb.Adj w12 x_12 := (colorClassV_adj _ _ _ _ _).mpr ⟨hwx, hc_wx⟩
    have hpx_b : Hb.Adj x_12 p12 := (colorClassV_adj _ _ _ _ _).mpr ⟨hpx.symm, by rw [Sym2.eq_swap]; exact hc_px⟩
    have hpx1_b : Hb.Adj p12 x1_12 := (colorClassV_adj _ _ _ _ _).mpr ⟨hpx1, hc_px1⟩
    let tail_w : Hb.Walk y1_12 x1_12 :=
      Walk.cons hwy1_b (Walk.cons hwx_b (Walk.cons hpx_b (Walk.cons hpx1_b Walk.nil)))
    let cyc_b : Hb.Walk x1_12 x1_12 := qp_g.append tail_w
    refine (hc12_d b).1 cyc_b ?_
    rw [Walk.isCycle_def, Walk.isTrail_def]
    have hqp_g_supp_nd : qp_g.support.Nodup := by
      dsimp only [qp_g]; rw [Walk.support_map]
      exact qp.2.support_nodup.map hfH12_inj
    have hqp_g_edges_nd : qp_g.edges.Nodup := (Walk.isPath_def _ |>.mpr hqp_g_supp_nd).isTrail.edges_nodup
    have htail_edges_nd : tail_w.edges.Nodup := by
      simp only [tail_w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_⟩
      · rintro (h | h | h)
        · exact hedge_ne (Or.inl hwy1_12.symm) (Or.inl hxy1_12.symm) h
        · exact hedge_ne (Or.inl hxy1_12.symm) (Or.inl hpy1_12.symm) h
        · exact hedge_ne (Or.inl hpy1_12.symm) (Or.inr hpw_12.symm) h
      · rintro (h | h)
        · exact hedge_ne (Or.inl hxw_12.symm) (Or.inl hpw_12.symm) h
        · exact hedge_ne (Or.inl hpw_12.symm) (Or.inl hwx1_12) h
      · intro h
        exact hedge_ne (Or.inl hpx_12.symm) (Or.inl hxx1_12) h
    have he_disj : ∀ e1 ∈ qp_g.edges, ∀ e2 ∈ tail_w.edges, e1 ≠ e2 := by
      intro e1 he1 e2 he2 heq
      subst heq
      obtain ⟨u, v, _, heq_e⟩ := exists_adj_of_mem_edges_elim he1
      subst heq_e
      have hu_m := hnot_mem_qp_g u (Walk.fst_mem_support_of_mem_edges _ he1)
      have hv_m := hnot_mem_qp_g v (Walk.snd_mem_support_of_mem_edges _ he1)
      simp only [tail_w, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he2
      rcases he2 with h | h | h | h <;> rw [Sym2.eq_iff] at h
      · rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hv_m.2.1 h; exact hu_m.2.1 h]
      · rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hu_m.2.1 h; exact hv_m.2.1 h]
      · rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hv_m.1 h; exact hu_m.1 h]
      · rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hu_m.1 h; exact hv_m.1 h]
    have hedges_nd : cyc_b.edges.Nodup := by
      dsimp only [cyc_b]; rw [Walk.edges_append]
      exact List.nodup_append.mpr ⟨hqp_g_edges_nd, htail_edges_nd, he_disj⟩
    have hnil : cyc_b ≠ Walk.nil := by
      intro hn
      have hl : cyc_b.length = qp_g.length + tail_w.length := Walk.length_append qp_g tail_w
      have ht : tail_w.length = 4 := rfl
      rw [hn, Walk.length_nil] at hl
      omega
    have hsupp_tail : cyc_b.support.tail.Nodup := by
      have hsup_ap : cyc_b.support = qp_g.support ++ [w12, x_12, p12, x1_12] := by
        dsimp only [cyc_b]
        rw [Walk.support_append]
        rfl
      obtain ⟨m, h1m, r_g, hqp_eq⟩ := walk_cons_of_ne_elim h12_x1_ne_y1 qp_g
      have hst : cyc_b.support.tail = r_g.support ++ [w12, x_12, p12, x1_12] := by
        rw [hsup_ap, hqp_eq, Walk.support_cons, List.cons_append, List.tail_cons]
      have hr_nd : r_g.support.Nodup := by
        rw [hqp_eq, Walk.support_cons] at hqp_g_supp_nd
        exact (List.nodup_cons.mp hqp_g_supp_nd).2
      have hx1_not_tail : x1_12 ∉ r_g.support := by
        rw [hqp_eq, Walk.support_cons] at hqp_g_supp_nd
        exact (List.nodup_cons.mp hqp_g_supp_nd).1
      have htail_w_nd : ([w12, x_12, p12, x1_12] : List V12).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨by rintro (h | h | h); exact hxw_12 h.symm; exact hpw_12 h.symm; exact hwx1_12 h,
          by rintro (h | h); exact hpx_12 h.symm; exact hxx1_12 h,
          fun h => hpx1_12 h⟩
      rw [hst, List.nodup_append]
      refine ⟨hr_nd, htail_w_nd, fun a ha b hb hab => ?_⟩
      subst hab
      have ha_g : a ∈ qp_g.support := by
        rw [hqp_eq, Walk.support_cons]
        exact List.mem_cons_of_mem _ ha
      have hm := hnot_mem_qp_g a ha_g
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact hm.2.1 rfl
      · exact hm.2.2 rfl
      · exact hm.1 rfl
      · exact hx1_not_tail ha
    exact ⟨hedges_nd, hnil, hsupp_tail⟩
  -- Flip s(x1_H, y1_H) from 1 - b to b in H
  let cH' : Sym2 {z : V // z ∈ SH} → Fin 2 := fun e =>
    if e = s(x1_H, y1_H) then b else cH e
  have hcH_d := (isLinearColoringV_iff_degree H cH).mp hcH
  have hdeg_H_le3 : ∀ {u : V} (hu_H : u ∈ SH) (hu_p_or_w : G.Adj p u ∨ G.Adj w u),
      H.degree ⟨u, hu_H⟩ ≤ 3 := by
    intro u hu_H hu_pw
    have h4 : G.degree u ≤ 4 := (G.degree_le_maxDegree u).trans hmin.2.1
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h4 ⊢
    rcases hu_pw with hpu | hwu
    · have hsub : (H.neighborFinset ⟨u, hu_H⟩).image Subtype.val ⊆ (G.neighborFinset u).erase p := by
        intro z hz
        rw [Finset.mem_image] at hz; rcases hz with ⟨z', hz', rfl⟩
        rw [mem_neighborFinset] at hz'; rw [Finset.mem_erase, mem_neighborFinset]
        exact ⟨z'.2.2.2.1, hz'⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_erase_of_mem ((mem_neighborFinset G u p).mpr hpu.symm)] at hc
      omega
    · have hsub : (H.neighborFinset ⟨u, hu_H⟩).image Subtype.val ⊆ (G.neighborFinset u).erase w := by
        intro z hz
        rw [Finset.mem_image] at hz; rcases hz with ⟨z', hz', rfl⟩
        rw [mem_neighborFinset] at hz'; rw [Finset.mem_erase, mem_neighborFinset]
        exact ⟨z'.2.2.2.2, hz'⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_erase_of_mem ((mem_neighborFinset G u w).mpr hwu.symm)] at hc
      omega
  have hx1_b_le1 : (colorClassV H cH b).degree x1_H ≤ 1 := by
    have hs := colorClassV_degree_add_elim H cH x1_H b
    have h3 : H.degree x1_H ≤ 3 := hdeg_H_le3 x1_H.2 (Or.inl hpx1)
    omega
  have hy1_b_le1 : (colorClassV H cH b).degree y1_H ≤ 1 := by
    have hs := colorClassV_degree_add_elim H cH y1_H b
    have h3 : H.degree y1_H ≤ 3 := hdeg_H_le3 y1_H.2 (Or.inr hwy1)
    omega
  have hcH' : IsLinearColoringV H cH' := by
    rw [isLinearColoringV_iff_degree]
    intro i
    by_cases hi : i = b
    · subst hi
      have hle : colorClassV H cH' i ≤ colorClassV H cH i ⊔ SimpleGraph.edge x1_H y1_H := by
        intro u v huv
        rw [colorClassV_adj] at huv
        by_cases he : s(u, v) = s(x1_H, y1_H)
        · rw [Sym2.eq_iff] at he
          exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨he, huv.1.ne⟩)
        · have hc_eq : cH' s(u, v) = cH s(u, v) := by dsimp only [cH']; rw [if_neg he]
          exact Or.inl ((colorClassV_adj H cH i u v).mpr ⟨huv.1, hc_eq.symm.trans huv.2⟩)
      refine ⟨((hcH_d i).1.sup_edge_of_not_reachable hnr_x1y1).anti hle, fun z => ?_⟩
      refine (degree_le_of_le hle z).trans ((degree_sup_edge_le _ x1_H y1_H z).trans ?_)
      by_cases hzx1 : z = x1_H
      · subst hzx1; simp [hx1_b_le1]
      · by_cases hzy1 : z = y1_H
        · subst hzy1; simp [hy1_b_le1]
        · simp [hzx1, hzy1, (hcH_d i).2 z]
    · have hi_opp : i = 1 - b := eq_opp_of_ne_fin2 hi
      subst hi_opp
      have hle : colorClassV H cH' (1 - b) ≤ colorClassV H cH (1 - b) := by
        intro u v huv
        rw [colorClassV_adj] at huv ⊢
        by_cases he : s(u, v) = s(x1_H, y1_H)
        · have hc_eq := huv.2
          dsimp only [cH'] at hc_eq
          rw [if_pos he] at hc_eq
          exact False.elim (opp_fin2_ne_elim b hc_eq.symm)
        · have hc_eq : cH' s(u, v) = cH s(u, v) := by dsimp only [cH']; rw [if_neg he]
          exact ⟨huv.1, hc_eq.symm.trans huv.2⟩
      exact ⟨(hcH_d (1 - b)).1.anti hle, fun z => (degree_le_of_le hle z).trans ((hcH_d (1 - b)).2 z)⟩
  obtain ⟨a', ha'_x, ha'_x1, _⟩ :=
    twinC4_common_nbr_H_forced_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      hx1 hx2 hpx hwx hx1_1 hx1_2 hx1_x hpx1 hy1_1 hy1_2 hy1_x hwy1 cH' hcH'
  change (colorClassV H cH' a').degree x_H = 2 at ha'_x
  change (colorClassV H cH' a').degree x1_H = 2 at ha'_x1
  have hx_H_opp2 : (colorClassV H cH' (1 - b)).degree x_H = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at ha_x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf_eq : (colorClassV H cH' (1 - b)).neighborFinset x_H =
        (colorClassV H cH (1 - b)).neighborFinset x_H := by
      ext z
      simp only [mem_neighborFinset, colorClassV_adj]
      have hs_ne : s(x_H, z) ≠ s(x1_H, y1_H) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hx1_x (congrArg Subtype.val h1).symm; exact hy1_x (congrArg Subtype.val h1).symm]
      have hce : cH' s(x_H, z) = cH s(x_H, z) := by dsimp only [cH']; rw [if_neg hs_ne]
      rw [hce]
    rw [hnf_eq]
    exact ha_x
  have hx_H_b' : (colorClassV H cH' b).degree x_H = 0 := by
    have hsum := colorClassV_degree_add_elim H cH' x_H b
    have hdeg_xH : H.degree x_H ≤ 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hx4 := twinC4_common_nbr_deg4 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw hx1 hx2 hpx hwx
      have hsub : (H.neighborFinset x_H).image Subtype.val ⊆ ((G.neighborFinset x).erase p).erase w := by
        intro z hz
        rw [Finset.mem_image] at hz; rcases hz with ⟨z', hz', rfl⟩
        rw [mem_neighborFinset] at hz'; rw [Finset.mem_erase, Finset.mem_erase, mem_neighborFinset]
        exact ⟨z'.2.2.2.2, z'.2.2.2.1, hz'⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
      have hp_m : p ∈ G.neighborFinset x := (mem_neighborFinset G x p).mpr hpx.symm
      have hw_m : w ∈ (G.neighborFinset x).erase p :=
        Finset.mem_erase.mpr ⟨hpw.symm, (mem_neighborFinset G x w).mpr hwx.symm⟩
      have hx_card : (G.neighborFinset x).card = 4 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hx4]
      rw [Finset.card_erase_of_mem hw_m, Finset.card_erase_of_mem hp_m, hx_card] at hc
      exact hc
    omega
  have ha'_opp : a' = 1 - b := by
    refine eq_opp_of_ne_fin2 fun ha'b => ?_
    rw [ha'b] at ha'_x
    omega
  subst ha'_opp
  have hy1_not_in_new : y1_H ∉ (colorClassV H cH' (1 - b)).neighborFinset x1_H := by
    intro hm
    rw [mem_neighborFinset, colorClassV_adj] at hm
    have hc_eq : cH' s(x1_H, y1_H) = b := by dsimp only [cH']; rw [if_pos rfl]
    exact opp_fin2_ne_elim b (hc_eq.symm.trans hm.2).symm
  have hy1_in_old : y1_H ∈ (colorClassV H cH (1 - b)).neighborFinset x1_H := by
    rw [mem_neighborFinset, colorClassV_adj]
    exact ⟨hx1y1, hx1y1_opp⟩
  have hx1_new_sub : (colorClassV H cH' (1 - b)).neighborFinset x1_H ⊆
      ((colorClassV H cH (1 - b)).neighborFinset x1_H).erase y1_H := by
    intro z hz
    rw [Finset.mem_erase]
    refine ⟨fun h => hy1_not_in_new (h ▸ hz), ?_⟩
    rw [mem_neighborFinset, colorClassV_adj] at hz ⊢
    by_cases he : s(x1_H, z) = s(x1_H, y1_H)
    · have hc_eq := hz.2
      dsimp only [cH'] at hc_eq; rw [if_pos he] at hc_eq
      exact False.elim (opp_fin2_ne_elim b hc_eq.symm)
    · refine ⟨hz.1, ?_⟩
      have hce : cH' s(x1_H, z) = cH s(x1_H, z) := by dsimp only [cH']; rw [if_neg he]
      exact hce.symm.trans hz.2
  have hlt := Finset.card_le_card hx1_new_sub
  change (colorClassV H cH' (1 - b)).degree x1_H = 2 at ha'_x1
  change (colorClassV H cH (1 - b)).degree x1_H = 2 at ha_x1
  rw [Finset.card_erase_of_mem hy1_in_old, SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.card_neighborFinset_eq_degree, ha'_x1, ha_x1] at hlt
  omega

/-- Unconditional Common-Outer-Neighbor No-Triangle: no triangle contains the common outer neighbor `x`. -/
theorem twinC4_common_nbr_no_triangle {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 x u1 u2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hx_u1 : G.Adj x u1) (hx_u2 : G.Adj x u2) (_hu12 : u1 ≠ u2) :
    ¬ G.Adj u1 u2 := by
  intro hu12_adj
  have htri := twinC4_no_triangle hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
  by_cases hu1p : u1 = p
  · rw [hu1p] at hu12_adj
    exact htri p (by simp) x u2 hpx hu12_adj hx_u2
  · by_cases hu2p : u2 = p
    · rw [hu2p] at hu12_adj
      exact htri p (by simp) x u1 hpx hu12_adj.symm hx_u1
    · by_cases hu1w : u1 = w
      · rw [hu1w] at hu12_adj
        exact htri w (by simp) x u2 hwx hu12_adj hx_u2
      · by_cases hu2w : u2 = w
        · rw [hu2w] at hu12_adj
          exact htri w (by simp) x u1 hwx hu12_adj.symm hx_u1
        · have hu1_v1 : u1 ≠ v1 := fun h => not_deg2_adj_v hv1 hpv1 hwv1 hpw hpx.ne' hwx.ne' (h ▸ hx_u1)
          have hu1_v2 : u1 ≠ v2 := fun h => not_deg2_adj_v hv2 hpv2 hwv2 hpw hpx.ne' hwx.ne' (h ▸ hx_u1)
          have hu2_v1 : u2 ≠ v1 := fun h => not_deg2_adj_v hv1 hpv1 hwv1 hpw hpx.ne' hwx.ne' (h ▸ hx_u2)
          have hu2_v2 : u2 ≠ v2 := fun h => not_deg2_adj_v hv2 hpv2 hwv2 hpw hpx.ne' hwx.ne' (h ▸ hx_u2)
          obtain ⟨x1, hx1_1, hx1_2, hx1_x, hpx1, _⟩ :=
            exists_unique_fourth_nbr G hp4 hpv1 hpv2 hpx h12 hx1 hx2
          obtain ⟨y1, hy1_1, hy1_2, hy1_x, hwy1, _⟩ :=
            exists_unique_fourth_nbr G hw4 hwv1 hwv2 hwx h12 hx1 hx2
          have hnpw : ¬ G.Adj p w :=
            pivot_twinC4_nonadj hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
          have hx1_pw : x1 ≠ p ∧ x1 ≠ w := ⟨hpx1.ne', fun h => hnpw (h ▸ hpx1)⟩
          have hy1_pw : y1 ≠ p ∧ y1 ≠ w := ⟨fun h => hnpw (h ▸ hwy1).symm, hwy1.ne'⟩
          let SH : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
          let H := G.induce SH
          have hcard_lt : Fintype.card {z : V // z ∈ SH} < Fintype.card V :=
            card_induce_four_lt (by simp [SH] : p ∉ SH)
          have hdegH : IsDegenerateV H 2 := isDegenerateV_induce G hmin.1 SH
          have hmaxH : H.maxDegree ≤ 4 := (maxDegree_induce_le G SH).trans hmin.2.1
          obtain ⟨cH, hcH⟩ := hmin.2.2.2 _ H hcard_lt hdegH hmaxH
          obtain ⟨a, ha_x, ha_x1, _⟩ :=
            twinC4_common_nbr_H_forced_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
              hx1 hx2 hpx hwx hx1_1 hx1_2 hx1_x hpx1 hy1_1 hy1_2 hy1_x hwy1 cH hcH
          let x_H : {z : V // z ∈ SH} := ⟨x, hx1, hx2, hpx.ne', hwx.ne'⟩
          let x1_H : {z : V // z ∈ SH} := ⟨x1, hx1_1, hx1_2, hx1_pw.1, hx1_pw.2⟩
          let u1_H : {z : V // z ∈ SH} := ⟨u1, hu1_v1, hu1_v2, hu1p, hu1w⟩
          let u2_H : {z : V // z ∈ SH} := ⟨u2, hu2_v1, hu2_v2, hu2p, hu2w⟩
          have hx4 := twinC4_common_nbr_deg4 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw hx1 hx2 hpx hwx
          have hHx2 : H.degree x_H = 2 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have heq : (H.neighborFinset x_H).image Subtype.val = ((G.neighborFinset x).erase p).erase w := by
              ext z
              rw [Finset.mem_image, Finset.mem_erase, Finset.mem_erase, mem_neighborFinset]
              constructor
              · rintro ⟨z', hz', rfl⟩
                rw [mem_neighborFinset] at hz'
                exact ⟨z'.2.2.2.2, z'.2.2.2.1, hz'⟩
              · rintro ⟨hzw, hzp, hxz⟩
                have hzv1 : z ≠ v1 := fun h => not_deg2_adj_v hv1 hpv1 hwv1 hpw hpx.ne' hwx.ne' (h ▸ hxz)
                have hzv2 : z ≠ v2 := fun h => not_deg2_adj_v hv2 hpv2 hwv2 hpw hpx.ne' hwx.ne' (h ▸ hxz)
                exact ⟨⟨z, hzv1, hzv2, hzp, hzw⟩, (mem_neighborFinset H x_H _).mpr hxz, rfl⟩
            have hx_card : (G.neighborFinset x).card = 4 := by
              rw [SimpleGraph.card_neighborFinset_eq_degree, hx4]
            have hc := congrArg Finset.card heq
            rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
            have hp_m : p ∈ G.neighborFinset x := (mem_neighborFinset G x p).mpr hpx.symm
            have hw_m : w ∈ (G.neighborFinset x).erase p :=
              Finset.mem_erase.mpr ⟨hpw.symm, (mem_neighborFinset G x w).mpr hwx.symm⟩
            rw [Finset.card_erase_of_mem hw_m, Finset.card_erase_of_mem hp_m, hx_card] at hc
            exact hc
          have hHx_u1 : H.Adj x_H u1_H := hx_u1
          have hHx_u2 : H.Adj x_H u2_H := hx_u2
          have hHu12 : H.Adj u1_H u2_H := hu12_adj
          let cH' : Sym2 {z : V // z ∈ SH} → Fin 2 := fun e =>
            if e = s(u1_H, u2_H) then a
            else if e = s(x_H, u1_H) ∨ e = s(x_H, u2_H) then 1 - a
            else cH e
          have hswap := triangle_swap_preserves_2lf H cH hcH hHx_u1.ne hHx_u2.ne hHu12.ne
            hHx2 hHx_u1 hHx_u2 hHu12 ha_x
          change IsLinearColoringV H cH' ∧
            (colorClassV H cH' (1 - a)).degree x_H = 2 ∧
            (colorClassV H cH' a).degree x_H = 0 ∧
            (∀ z : {z : V // z ∈ SH}, z ≠ x_H → z ≠ u1_H → z ≠ u2_H → ∀ i : Fin 2,
              (colorClassV H cH' i).degree z = (colorClassV H cH i).degree z) at hswap
          rcases hswap with ⟨hcH', _, hx_a0, hpres⟩
          obtain ⟨hn_xx1, _, _⟩ :=
            twinC4_common_nbr_outer_indep hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
              hx1 hx2 hpx hwx hx1_1 hx1_2 hx1_x hpx1 hy1_1 hy1_2 hy1_x hwy1
          have hx1_ne_xH : x1_H ≠ x_H := fun h => hx1_x (congrArg Subtype.val h)
          have hx1_ne_u1H : x1_H ≠ u1_H := fun h => hn_xx1 (by have hv : x1 = u1 := congrArg Subtype.val h; exact hv ▸ hx_u1)
          have hx1_ne_u2H : x1_H ≠ u2_H := fun h => hn_xx1 (by have hv : x1 = u2 := congrArg Subtype.val h; exact hv ▸ hx_u2)
          have ha'_x1 : (colorClassV H cH' a).degree x1_H = 2 := by
            rw [hpres x1_H hx1_ne_xH hx1_ne_u1H hx1_ne_u2H a]
            exact ha_x1
          obtain ⟨b, hb_x, hb_x1, _⟩ :=
            twinC4_common_nbr_H_forced_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
              hx1 hx2 hpx hwx hx1_1 hx1_2 hx1_x hpx1 hy1_1 hy1_2 hy1_x hwy1 cH' hcH'
          change (colorClassV H cH' b).degree x_H = 2 at hb_x
          change (colorClassV H cH' b).degree x1_H = 2 at hb_x1
          have hb_opp : b = 1 - a := by
            refine eq_opp_of_ne_fin2 fun hba => ?_
            rw [hba] at hb_x
            omega
          subst hb_opp
          have hs_x1 : (colorClassV H cH' a).degree x1_H + (colorClassV H cH' (1 - a)).degree x1_H = H.degree x1_H :=
            colorClassV_degree_add_elim H cH' x1_H a
          have hx1_H_le3 : H.degree x1_H ≤ 3 := by
            have h4 : G.degree x1 ≤ 4 := (G.degree_le_maxDegree x1).trans hmin.2.1
            rw [← SimpleGraph.card_neighborFinset_eq_degree] at h4 ⊢
            have hsub : (H.neighborFinset x1_H).image Subtype.val ⊆ (G.neighborFinset x1).erase p := by
              intro z hz
              rw [Finset.mem_image] at hz; rcases hz with ⟨z', hz', rfl⟩
              rw [mem_neighborFinset] at hz'; rw [Finset.mem_erase, mem_neighborFinset]
              exact ⟨z'.2.2.2.1, hz'⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ Subtype.val_injective,
              Finset.card_erase_of_mem ((mem_neighborFinset G x1 p).mpr hpx1.symm)] at hc
            omega
          rw [ha'_x1, hb_x1] at hs_x1
          omega

/-- Unconditional Common-Outer-Neighbor Neighbor Degree Bound: every neighbor `u` of `x` has degree >= 3. -/
theorem twinC4_common_nbr_other_deg_ge_three {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 x u : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hxu : G.Adj x u) :
    3 ≤ G.degree u := by
  by_contra hlt
  have hu2 : G.degree u ≤ 2 := by omega
  have hup : u ≠ p := fun h => by subst h; omega
  have huw : u ≠ w := fun h => by subst h; omega
  have huv1 : u ≠ v1 := fun h => not_deg2_adj_v hv1 hpv1 hwv1 hpw hpx.ne' hwx.ne' (h ▸ hxu)
  have huv2 : u ≠ v2 := fun h => not_deg2_adj_v hv2 hpv2 hwv2 hpw hpx.ne' hwx.ne' (h ▸ hxu)
  obtain ⟨x1, hx1_1, hx1_2, hx1_x, hpx1, _⟩ :=
    exists_unique_fourth_nbr G hp4 hpv1 hpv2 hpx h12 hx1 hx2
  obtain ⟨y1, hy1_1, hy1_2, hy1_x, hwy1, _⟩ :=
    exists_unique_fourth_nbr G hw4 hwv1 hwv2 hwx h12 hx1 hx2
  have hnpw : ¬ G.Adj p w :=
    pivot_twinC4_nonadj hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
  let SH : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
  let H := G.induce SH
  have hcard_lt : Fintype.card {z : V // z ∈ SH} < Fintype.card V :=
    card_induce_four_lt (by simp [SH] : p ∉ SH)
  have hdegH : IsDegenerateV H 2 := isDegenerateV_induce G hmin.1 SH
  have hmaxH : H.maxDegree ≤ 4 := (maxDegree_induce_le G SH).trans hmin.2.1
  obtain ⟨cH, hcH⟩ := hmin.2.2.2 _ H hcard_lt hdegH hmaxH
  obtain ⟨a, ha_x, _, _⟩ :=
    twinC4_common_nbr_H_forced_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      hx1 hx2 hpx hwx hx1_1 hx1_2 hx1_x hpx1 hy1_1 hy1_2 hy1_x hwy1 cH hcH
  let x_H : {z : V // z ∈ SH} := ⟨x, hx1, hx2, hpx.ne', hwx.ne'⟩
  change (colorClassV H cH a).degree x_H = 2 at ha_x
  let u_H : {z : V // z ∈ SH} := ⟨u, huv1, huv2, hup, huw⟩
  have hHxu : H.Adj x_H u_H := hxu
  have hx4 := twinC4_common_nbr_deg4 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw hx1 hx2 hpx hwx
  have hHx2 : H.degree x_H = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : (H.neighborFinset x_H).image Subtype.val = ((G.neighborFinset x).erase p).erase w := by
      ext z
      rw [Finset.mem_image, Finset.mem_erase, Finset.mem_erase, mem_neighborFinset]
      constructor
      · rintro ⟨z', hz', rfl⟩
        rw [mem_neighborFinset] at hz'
        exact ⟨z'.2.2.2.2, z'.2.2.2.1, hz'⟩
      · rintro ⟨hzw, hzp, hxz⟩
        have hzv1 : z ≠ v1 := fun h => not_deg2_adj_v hv1 hpv1 hwv1 hpw hpx.ne' hwx.ne' (h ▸ hxz)
        have hzv2 : z ≠ v2 := fun h => not_deg2_adj_v hv2 hpv2 hwv2 hpw hpx.ne' hwx.ne' (h ▸ hxz)
        exact ⟨⟨z, hzv1, hzv2, hzp, hzw⟩, (mem_neighborFinset H x_H _).mpr hxz, rfl⟩
    have hx_card : (G.neighborFinset x).card = 4 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hx4]
    have hc := congrArg Finset.card heq
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
    have hp_m : p ∈ G.neighborFinset x := (mem_neighborFinset G x p).mpr hpx.symm
    have hw_m : w ∈ (G.neighborFinset x).erase p :=
      Finset.mem_erase.mpr ⟨hpw.symm, (mem_neighborFinset G x w).mpr hwx.symm⟩
    rw [Finset.card_erase_of_mem hw_m, Finset.card_erase_of_mem hp_m, hx_card] at hc
    exact hc
  have hx_H_opp0 : (colorClassV H cH (1 - a)).degree x_H = 0 := by
    have hs := colorClassV_degree_add_elim H cH x_H a
    omega
  have hcH_xu : cH s(x_H, u_H) = a := by
    have hsub : (colorClassV H cH a).neighborFinset x_H ⊆ H.neighborFinset x_H := by
      intro z hz; rw [mem_neighborFinset] at hz ⊢; exact colorClassV_le H cH a hz
    have hnf := Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree, ha_x, hHx2])
    have hu_m : u_H ∈ (colorClassV H cH a).neighborFinset x_H := by
      rw [hnf, mem_neighborFinset]; exact hHxu
    exact ((colorClassV_adj H cH a x_H u_H).mp ((mem_neighborFinset _ x_H u_H).mp hu_m)).2
  have hu_a_pos : 1 ≤ (colorClassV H cH a).degree u_H := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x_H, (mem_neighborFinset _ u_H x_H).mpr
      ((colorClassV_adj H cH a u_H x_H).mpr ⟨hHxu.symm, by rw [Sym2.eq_swap]; exact hcH_xu⟩)⟩
  have hu_opp_le1 : (colorClassV H cH (1 - a)).degree u_H ≤ 1 := by
    have hsum := colorClassV_degree_add_elim H cH u_H a
    have hHu2 : H.degree u_H ≤ 2 := (degree_induce_le G SH u_H).trans hu2
    omega
  let cH' : Sym2 {z : V // z ∈ SH} → Fin 2 := fun e =>
    if e = s(x_H, u_H) then 1 - a else cH e
  have hcH_d := (isLinearColoringV_iff_degree H cH).mp hcH
  have hnr_xu : ¬ (colorClassV H cH (1 - a)).Reachable x_H u_H :=
    not_reachable_of_degree_zero hx_H_opp0 hHxu.ne
  have hcH' : IsLinearColoringV H cH' := by
    rw [isLinearColoringV_iff_degree]
    intro i
    by_cases hi : i = a
    · subst hi
      have hle : colorClassV H cH' i ≤ colorClassV H cH i := by
        intro z1 z2 hz
        rw [colorClassV_adj] at hz ⊢
        by_cases he : s(z1, z2) = s(x_H, u_H)
        · have hc_eq := hz.2; dsimp only [cH'] at hc_eq; rw [if_pos he] at hc_eq
          exact False.elim (opp_fin2_ne_elim i hc_eq)
        · have hce : cH' s(z1, z2) = cH s(z1, z2) := by dsimp only [cH']; rw [if_neg he]
          exact ⟨hz.1, hce.symm.trans hz.2⟩
      exact ⟨(hcH_d i).1.anti hle, fun z => (degree_le_of_le hle z).trans ((hcH_d i).2 z)⟩
    · have hi_opp : i = 1 - a := by fin_cases i <;> fin_cases a <;> simp_all
      subst hi_opp
      have hle : colorClassV H cH' (1 - a) ≤ colorClassV H cH (1 - a) ⊔ SimpleGraph.edge x_H u_H := by
        intro z1 z2 hz
        rw [colorClassV_adj] at hz
        by_cases he : s(z1, z2) = s(x_H, u_H)
        · rw [Sym2.eq_iff] at he
          exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨he, hz.1.ne⟩)
        · have hce : cH' s(z1, z2) = cH s(z1, z2) := by dsimp only [cH']; rw [if_neg he]
          exact Or.inl ((colorClassV_adj H cH (1 - a) z1 z2).mpr ⟨hz.1, hce.symm.trans hz.2⟩)
      refine ⟨((hcH_d (1 - a)).1.sup_edge_of_not_reachable hnr_xu).anti hle, fun z => ?_⟩
      refine (degree_le_of_le hle z).trans ((degree_sup_edge_le _ x_H u_H z).trans ?_)
      by_cases hzx : z = x_H
      · subst hzx; simp [hx_H_opp0]
      · by_cases hzu : z = u_H
        · subst hzu; simp [hu_opp_le1]
        · simp [hzx, hzu, (hcH_d (1 - a)).2 z]
  obtain ⟨b, hb_x, _, _⟩ :=
    twinC4_common_nbr_H_forced_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      hx1 hx2 hpx hwx hx1_1 hx1_2 hx1_x hpx1 hy1_1 hy1_2 hy1_x hwy1 cH' hcH'
  change (colorClassV H cH' b).degree x_H = 2 at hb_x
  have hx_a_le1 : (colorClassV H cH' a).degree x_H ≤ 1 := by
    have hu_not : u_H ∉ (colorClassV H cH' a).neighborFinset x_H := by
      intro hm
      rw [mem_neighborFinset, colorClassV_adj] at hm
      have hce : cH' s(x_H, u_H) = 1 - a := by dsimp only [cH']; rw [if_pos rfl]
      exact opp_fin2_ne_elim a (hce.symm.trans hm.2)
    have hu_in : u_H ∈ (colorClassV H cH a).neighborFinset x_H := by
      rw [mem_neighborFinset, colorClassV_adj]; exact ⟨hHxu, hcH_xu⟩
    have hsub : (colorClassV H cH' a).neighborFinset x_H ⊆ ((colorClassV H cH a).neighborFinset x_H).erase u_H := by
      intro z hz
      rw [Finset.mem_erase]
      refine ⟨fun h => hu_not (h ▸ hz), ?_⟩
      rw [mem_neighborFinset, colorClassV_adj] at hz ⊢
      by_cases he : s(x_H, z) = s(x_H, u_H)
      · have hce := hz.2; dsimp only [cH'] at hce; rw [if_pos he] at hce
        exact False.elim (opp_fin2_ne_elim a hce)
      · have hce : cH' s(x_H, z) = cH s(x_H, z) := by dsimp only [cH']; rw [if_neg he]
        exact ⟨hz.1, hce.symm.trans hz.2⟩
    have hlt := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu_in, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree, ha_x] at hlt
    omega
  have hx_opp_le1 : (colorClassV H cH' (1 - a)).degree x_H ≤ 1 := by
    have hle : colorClassV H cH' (1 - a) ≤ colorClassV H cH (1 - a) ⊔ SimpleGraph.edge x_H u_H := by
      intro z1 z2 hz
      rw [colorClassV_adj] at hz
      by_cases he : s(z1, z2) = s(x_H, u_H)
      · rw [Sym2.eq_iff] at he
        exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨he, hz.1.ne⟩)
      · have hce : cH' s(z1, z2) = cH s(z1, z2) := by dsimp only [cH']; rw [if_neg he]
        exact Or.inl ((colorClassV_adj H cH (1 - a) z1 z2).mpr ⟨hz.1, hce.symm.trans hz.2⟩)
    refine (degree_le_of_le hle x_H).trans ((degree_sup_edge_le _ x_H u_H x_H).trans ?_)
    simp [hx_H_opp0]
  by_cases hba : b = a
  · rw [hba] at hb_x; omega
  · rw [eq_opp_of_ne_fin2 hba] at hb_x; omega

end CommonOuterNeighborElim

end Arxiv200706066MinElimCore

