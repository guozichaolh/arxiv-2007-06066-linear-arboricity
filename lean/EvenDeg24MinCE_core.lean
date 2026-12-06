import MinimalCounterexampleElim_core
import EvenDeg24Orient_core

/-!
Phase 16 -- Minimal Counterexamples in `{2, 4}`-Regular 2-Degenerate Graphs (`EvenDeg24MinCE_core`).

1. `IsMinEvenDeg24CE`, `EvenDeg24I1Prop`: Minimal counterexample predicate within `IsEvenDeg24`
   and the `I_1` property at degree-2 vertices of 2-degenerate `{2, 4}`-regular graphs.
2. `min_evenDeg24_deg2_indep`: Degree-2 vertices form an independent set in any `IsMinEvenDeg24CE`.
3. `even24_twinC4_forced_same_mono` & `even24_twinC4_nonadj`: Removing a Twin-C4 `{v1, v2}`
   from `IsMinEvenDeg24CE` forces both `(p, w)` monochromatic of the same color and `¬ G.Adj p w`.
4. `min_evenDeg24_pivot_twinC4` & `exists_pivot_twinC4_of_min_evenDeg24`: Every pivot with two
   degree-2 neighbors forms a non-adjacent Twin-C4, and every `IsMinEvenDeg24CE` contains one.
5. `min_evenDeg24_exists_c0_eq_one`: Constructive sub-2-regular coloring with one acyclic color
   class and one monochromatic `C_4` cycle `{p, v1, w, v2}`.
6. `main_of_evenDeg24_I1_V`: Unconditional reduction from `EvenDeg24I1Prop` to `EvenDeg24Prop`.
-/

namespace Arxiv200706066Even24MinCECore

open SimpleGraph Finset Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElimCore Arxiv200706066Even24OrientCore

section Definitions

/-- A vertex-minimal counterexample among 2-degenerate `{2, 4}`-regular graphs on `Fin n`. -/
def IsMinEvenDeg24CE {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  IsDegenerateV G 2 ∧ IsEvenDeg24 G ∧ ¬ HasTwoLF G ∧
    ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      m < n → IsDegenerateV H 2 → IsEvenDeg24 H → HasTwoLF H

/-- `I_1` hypothesis restricted to `{2, 4}`-regular 2-degenerate graphs having a 2-LF. -/
def EvenDeg24I1Prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegenerateV G 2 → IsEvenDeg24 G → HasTwoLF G →
      ∀ v : Fin n, G.degree v = 2 →
        ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV G c ∧
          ∀ i : Fin 2, (colorClassV G c i).degree v = 1

end Definitions

section LocalHelpers

private lemma isDegenerateV_map_equiv {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W]
    (e : U ≃ W) (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hadj : ∀ u1 u2, G.Adj (e u1) (e u2) ↔ H.Adj u1 u2)
    (hdeg : IsDegenerateV H 2) : IsDegenerateV G 2 := by
  intro s hs
  let sU : Finset U := s.image e.symm
  obtain ⟨x, hxU, hcard⟩ := hdeg sU (hs.image e.symm)
  have hmem : e x ∈ s := by
    rcases Finset.mem_image.mp hxU with ⟨y, hy, rfl⟩
    simpa using hy
  refine ⟨e x, hmem, ?_⟩
  have hle : (s.filter (G.Adj (e x))).card ≤ (sU.filter (H.Adj x)).card := by
    refine Finset.card_le_card_of_injOn e.symm ?_ e.symm.injective.injOn
    intro z hz
    rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_image_of_mem e.symm hz.1, ?_⟩
    rw [← hadj x (e.symm z), e.apply_symm_apply]
    exact hz.2
  exact hle.trans hcard

private lemma degree_map_equiv_e24 {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W]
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
    refine ⟨e u', (mem_neighborFinset G (e u) (e u')).mpr ((hadj u u').mpr hu'),
      e.symm_apply_apply u'⟩

private lemma isAcyclic_of_inj_hom_e24 {U W : Type} {H : SimpleGraph U} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) (hG : G.IsAcyclic) : H.IsAcyclic := by
  intro v p hp
  rw [Walk.isCycle_def, Walk.isTrail_def] at hp
  refine hG (p.map f) ?_
  rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_map, Walk.support_map, ← List.map_tail]
  have hsym2 : Function.Injective (Sym2.map f) := by
    intro a b h
    induction a using Sym2.ind with | _ a1 a2 =>
    induction b using Sym2.ind with | _ b1 b2 =>
    simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hf h1, hf h2⟩
    · exact Or.inr ⟨hf h1, hf h2⟩
  refine ⟨hp.1.map hsym2, ?_, hp.2.2.map hf⟩
  cases p with
  | nil => exact False.elim (hp.2.1 rfl)
  | cons _ _ => simp

private lemma hasTwoLF_transport_equiv {U W : Type} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W]
    (e : U ≃ W) (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hadj : ∀ u1 u2, G.Adj (e u1) (e u2) ↔ H.Adj u1 u2)
    (hG : HasTwoLF G) : HasTwoLF H := by
  classical
  obtain ⟨cG, hcG⟩ := hG
  let cH : Sym2 U → Fin 2 := fun s => cG (Sym2.map e s)
  rw [isLinearColoringV_iff_degree] at hcG
  refine ⟨cH, (isLinearColoringV_iff_degree H cH).mpr fun i => ?_⟩
  let fHom : colorClassV H cH i →g colorClassV G cG i :=
    { toFun := e
      map_rel' := fun {x y} hxy => by
        rw [colorClassV_adj] at hxy ⊢
        exact ⟨(hadj x y).mpr hxy.1, hxy.2⟩ }
  refine ⟨isAcyclic_of_inj_hom_e24 fHom e.injective (hcG i).1, fun u => ?_⟩
  have hle : (colorClassV H cH i).degree u ≤ (colorClassV G cG i).degree (e u) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
    intro z hz
    rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hz ⊢
    exact ⟨(hadj u z).mpr hz.1, hz.2⟩
  exact hle.trans ((hcG i).2 (e u))

private lemma hasTwoLF_of_min_sub {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G)
    {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (hlt : Fintype.card U < n) (hdegH : IsDegenerateV H 2) (hevenH : IsEvenDeg24 H) :
    HasTwoLF H := by
  let m := Fintype.card U
  let e : U ≃ Fin m := Fintype.equivFin U
  let Hm : SimpleGraph (Fin m) := H.comap e.symm
  have hadj : ∀ u1 u2, Hm.Adj (e u1) (e u2) ↔ H.Adj u1 u2 := fun u1 u2 => by simp [Hm]
  have hdegHm : IsDegenerateV Hm 2 := isDegenerateV_map_equiv e H Hm hadj hdegH
  have hevenHm : IsEvenDeg24 Hm := fun y => by
    rw [← e.apply_symm_apply y, degree_map_equiv_e24 e H Hm hadj (e.symm y)]
    exact hevenH (e.symm y)
  exact hasTwoLF_transport_equiv e H Hm hadj (hmin.2.2.2 m Hm hlt hdegHm hevenHm)

private lemma starGraph_degree_none_eq_e24 {U : Type} [Fintype U] [DecidableEq U]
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

private lemma starGraph_degree_some_eq_e24 {U : Type} [Fintype U] [DecidableEq U]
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
        · intro hzw; exact Or.inr ⟨w, (mem_neighborFinset H z w).mpr hzw, rfl⟩
        · rintro (h | ⟨w', hw', hw_eq⟩)
          · cases h
          · have : w' = w := Option.some.inj hw_eq
            subst this; exact (mem_neighborFinset H z w').mp hw'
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
        · intro hzw; exact ⟨w, (mem_neighborFinset H z w).mpr hzw, rfl⟩
        · rintro ⟨w', hw', hw_eq⟩
          have : w' = w := Option.some.inj hw_eq
          subst this; exact (mem_neighborFinset H z w').mp hw'
    rw [heq, hS']

private lemma isLinearColoringV_of_starGraph {U : Type} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (a b : U)
    (cstar : Sym2 (Option U) → Fin 2) (hcstar : IsLinearColoringV (starGraph H a b) cstar) :
    IsLinearColoringV H (fun e => cstar (Sym2.map some e)) := by
  let cH : Sym2 U → Fin 2 := fun e => cstar (Sym2.map some e)
  have hlin := hcstar
  rw [isLinearColoringV_iff_degree] at hlin ⊢
  intro i
  let fHom : colorClassV H cH i →g colorClassV (starGraph H a b) cstar i :=
    { toFun := some
      map_rel' := fun {_ _} h => by
        rw [colorClassV_adj] at h ⊢
        exact ⟨h.1, h.2⟩ }
  refine ⟨isAcyclic_of_inj_hom_e24 fHom (Option.some_injective _) (hlin i).1, fun z => ?_⟩
  have hle : (colorClassV H cH i).degree z ≤ (colorClassV (starGraph H a b) cstar i).degree (some z) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn some ?_ (Option.some_injective _).injOn
    intro y hy
    rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy ⊢
    exact ⟨hy.1, hy.2⟩
  exact hle.trans ((hlin i).2 (some z))

private lemma deg_induce_drop_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [DecidablePred (· ∈ S)] (z : {x : V // x ∈ S}) :
    ((G.induce S).degree z) + (Finset.univ.filter (fun y => y ∉ S ∧ G.Adj z.1 y)).card = G.degree z.1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let A : Finset V := (G.induce S).neighborFinset z |>.image Subtype.val
  let B : Finset V := Finset.univ.filter (fun y => y ∉ S ∧ G.Adj z.1 y)
  have hA : A.card = ((G.induce S).neighborFinset z).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hyA hyB
    rcases Finset.mem_image.mp hyA with ⟨y', _, rfl⟩
    exact (Finset.mem_filter.mp hyB).2.1 y'.2
  have hunion : A ∪ B = G.neighborFinset z.1 := by
    ext y
    simp only [Finset.mem_union, A, B, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_neighborFinset]
    constructor
    · rintro (⟨y', hy', rfl⟩ | ⟨_, hadj⟩)
      · exact hy'
      · exact hadj
    · intro hadj
      by_cases hyS : y ∈ S
      · exact Or.inl ⟨⟨y, hyS⟩, hadj, rfl⟩
      · exact Or.inr ⟨hyS, hadj⟩
  rw [← hA, ← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_sub_two_filter_lt {V : Type} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    Fintype.card {x : V // x ≠ u ∧ x ≠ v} + 2 = Fintype.card V := by
  classical
  let s : Finset V := Finset.univ.filter (fun x => x ≠ u ∧ x ≠ v)
  have hcard : Fintype.card {x : V // x ≠ u ∧ x ≠ v} = s.card := by
    rw [Fintype.card_subtype]
  have hs_eq : s = (Finset.univ.erase u).erase v := by
    ext x
    simp [s, and_comm]
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [hcard, hs_eq, Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ]
  have hge : 2 ≤ Fintype.card V := by
    have hp := Finset.card_le_card (Finset.subset_univ ({u, v} : Finset V))
    rw [Finset.card_pair huv, Finset.card_univ] at hp
    exact hp
  omega

private lemma card_subtype_lt_of_notMem {V : Type} [Fintype V] (P : V → Prop)
    [Fintype {x : V // P x}] {v : V} (hv : ¬ P v) :
    Fintype.card {x : V // P x} < Fintype.card V :=
  Fintype.card_lt_of_injective_of_notMem (b := v) Subtype.val Subtype.val_injective
    fun ⟨⟨_, hx⟩, h⟩ => hv (h ▸ hx)

private def induce_one_two_equiv {V : Type} [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    {x : {y : V // y ∈ ({y : V | y ≠ u} : Set V)} // x ≠ ⟨v, huv.symm⟩} ≃
      {y : V // y ≠ u ∧ y ≠ v} where
  toFun x := ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, fun h => y.2.2 (congrArg Subtype.val h)⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl

private def induce_one_two_swap {V : Type} [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    {x : {y : V // y ∈ ({y : V | y ≠ u} : Set V)} // x ≠ ⟨v, huv.symm⟩} ≃
      {x : {y : V // y ∈ ({y : V | y ≠ v} : Set V)} // x ≠ ⟨u, huv⟩} where
  toFun x := ⟨⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩, fun h => x.1.2 (congrArg Subtype.val h)⟩
  invFun x := ⟨⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩, fun h => x.1.2 (congrArg Subtype.val h)⟩
  left_inv x := by ext; rfl
  right_inv x := by ext; rfl

end LocalHelpers

section Deg2Independent

/-- In any minimal `{2, 4}`-regular 2-degenerate counterexample, no two degree-2 vertices
are adjacent. -/
theorem min_evenDeg24_deg2_indep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) :
    ∀ u v : Fin n, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v := by
  intro u v hu2 hv2 huv
  have hex_a : ∃ a : Fin n, a ≠ v ∧ G.Adj u a ∧ ∀ w, G.Adj u w → w = v ∨ w = a := by
    have h2 : ((G.neighborFinset u).erase v).card = 1 := by
      have hv_mem : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr huv
      rw [Finset.card_erase_of_mem hv_mem, SimpleGraph.card_neighborFinset_eq_degree, hu2]
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h2
    have ha_mem : a ∈ (G.neighborFinset u).erase v := ha_eq ▸ Finset.mem_singleton_self a
    obtain ⟨hav, hua⟩ := Finset.mem_erase.mp ha_mem
    refine ⟨a, hav, (mem_neighborFinset G u a).mp hua, fun w hw => ?_⟩
    by_cases hwv : w = v
    · exact Or.inl hwv
    · have hwa : w ∈ ({a} : Finset (Fin n)) :=
        ha_eq ▸ Finset.mem_erase.mpr ⟨hwv, (mem_neighborFinset G u w).mpr hw⟩
      exact Or.inr (Finset.mem_singleton.mp hwa)
  have hex_b : ∃ b : Fin n, b ≠ u ∧ G.Adj v b ∧ ∀ w, G.Adj v w → w = u ∨ w = b := by
    have h2 : ((G.neighborFinset v).erase u).card = 1 := by
      have hu_mem : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr huv.symm
      rw [Finset.card_erase_of_mem hu_mem, SimpleGraph.card_neighborFinset_eq_degree, hv2]
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h2
    have hb_mem : b ∈ (G.neighborFinset v).erase u := hb_eq ▸ Finset.mem_singleton_self b
    obtain ⟨hbu, hvb⟩ := Finset.mem_erase.mp hb_mem
    refine ⟨b, hbu, (mem_neighborFinset G v b).mp hvb, fun w hw => ?_⟩
    by_cases hwu : w = u
    · exact Or.inl hwu
    · have hwb : w ∈ ({b} : Finset (Fin n)) :=
        hb_eq ▸ Finset.mem_erase.mpr ⟨hwu, (mem_neighborFinset G v w).mpr hw⟩
      exact Or.inr (Finset.mem_singleton.mp hwb)
  obtain ⟨a, hav, hua, honly_u⟩ := hex_a
  obtain ⟨b, hbu, hvb, honly_v⟩ := hex_b
  have hau : a ≠ u := hua.ne'
  have hbv : b ≠ v := hvb.ne'
  let S1 : Set (Fin n) := {x : Fin n | x ≠ u}
  let G1 := G.induce S1
  let v1 : {x : Fin n // x ∈ S1} := ⟨v, huv.ne'⟩
  let S12 : Set {x : Fin n // x ∈ S1} := {x | x ≠ v1}
  let G12 := G1.induce S12
  let SH : Set (Fin n) := {x : Fin n | x ≠ u ∧ x ≠ v}
  let H := G.induce SH
  let eqH : {x : {y : Fin n // y ∈ S1} // x ≠ v1} ≃ {y : Fin n // y ≠ u ∧ y ≠ v} :=
    induce_one_two_equiv huv.ne
  have hH_card : Fintype.card {x : Fin n // x ∈ SH} < n :=
    lt_of_lt_of_eq (card_subtype_lt_of_notMem (fun x => x ∈ SH) (fun h => h.1 rfl))
      (Fintype.card_fin n)
  have hH_deg : IsDegenerateV H 2 := isDegenerateV_induce G hmin.1 SH
  have hH_deg_eq : ∀ z : {x : Fin n // x ∈ SH}, H.degree z +
      (if G.Adj z.1 u then 1 else 0) + (if G.Adj z.1 v then 1 else 0) = G.degree z.1 := by
    intro z
    have hd := deg_induce_drop_exact G SH z
    have hfilt : Finset.univ.filter (fun y => y ∉ SH ∧ G.Adj z.1 y) =
        ({u, v} : Finset (Fin n)).filter (fun y => G.Adj z.1 y) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hadj⟩
        by_cases hyu : y = u
        · exact ⟨Or.inl hyu, hadj⟩
        · by_cases hyv : y = v
          · exact ⟨Or.inr hyv, hadj⟩
          · exact False.elim (hy ⟨hyu, hyv⟩)
      · rintro ⟨rfl | rfl, hadj⟩
        · exact ⟨fun h => h.1 rfl, hadj⟩
        · exact ⟨fun h => h.2 rfl, hadj⟩
    have hc_sum : (({u, v} : Finset (Fin n)).filter (fun y => G.Adj z.1 y)).card =
        (if G.Adj z.1 u then 1 else 0) + (if G.Adj z.1 v then 1 else 0) := by
      by_cases hadju : G.Adj z.1 u <;> by_cases hadjv : G.Adj z.1 v <;>
        simp [Finset.filter_insert, Finset.filter_singleton, huv.ne, hadju, hadjv]
    rw [hfilt, hc_sum, ← Nat.add_assoc] at hd
    exact hd
  by_cases hab : a = b
  · subst hab
    have hG1_v1_only : ∀ z : {x : Fin n // x ∈ S1}, G1.Adj v1 z → z = ⟨a, hau⟩ := by
      intro z hz
      rcases honly_v z.1 hz with h | h
      · exact False.elim (z.2 h)
      · exact Subtype.ext h
    have lift_from_cH : ∀ (cH : Sym2 {x : Fin n // x ∈ SH} → Fin 2),
        IsLinearColoringV H cH → HasTwoLF G := by
      intro cH hcH
      let c12 : Sym2 {x : {y : Fin n // y ∈ S1} // x ≠ v1} → Fin 2 := fun s => cH (Sym2.map eqH s)
      have hc12 : IsLinearColoringV G12 c12 := by
        rw [isLinearColoringV_iff_degree] at hcH ⊢
        intro i
        let fHom : colorClassV G12 c12 i →g colorClassV H cH i :=
          { toFun := eqH
            map_rel' := fun {x y} hxy => by
              rw [colorClassV_adj] at hxy ⊢
              exact ⟨hxy.1, hxy.2⟩ }
        refine ⟨isAcyclic_of_inj_hom_e24 fHom eqH.injective (hcH i).1, fun w => ?_⟩
        rw [degree_map_equiv_e24 eqH (colorClassV G12 c12 i) (colorClassV H cH i)
          (fun _ _ => by rw [colorClassV_adj, colorClassV_adj]; simp only [c12, Sym2.map_mk]; exact Iff.rfl) w |>.symm]
        exact (hcH i).2 (eqH w)
      have hH_a_deg : H.degree ⟨a, hau, hav⟩ = G.degree a - 2 := by
        have hd := hH_deg_eq ⟨a, hau, hav⟩
        dsimp only at hd
        rw [if_pos hua.symm, if_pos hvb.symm] at hd
        omega
      have ha_le2_H : H.degree ⟨a, hau, hav⟩ ≤ 2 := by
        rcases hmin.2.1 a with ha2 | ha4 <;> omega
      have ha_sum := sum_colorClass_degrees H cH ⟨a, hau, hav⟩
      obtain ⟨i0, hi0_le⟩ : ∃ i0 : Fin 2, (colorClassV H cH i0).degree ⟨a, hau, hav⟩ ≤ 1 := by
        by_cases h0 : (colorClassV H cH 0).degree ⟨a, hau, hav⟩ ≤ 1
        · exact ⟨0, h0⟩
        · exact ⟨1, by omega⟩
      have hi0_le12 : (colorClassV G12 c12 i0).degree ⟨⟨a, hau⟩, fun h => hav (congrArg Subtype.val h)⟩ ≤ 1 := by
        have hdeq := degree_map_equiv_e24 eqH (colorClassV G12 c12 i0) (colorClassV H cH i0)
          (fun _ _ => by rw [colorClassV_adj, colorClassV_adj]; simp only [c12, Sym2.map_mk]; exact Iff.rfl)
          ⟨⟨a, hau⟩, fun h => hav (congrArg Subtype.val h)⟩
        rw [← hdeq]
        exact hi0_le
      let c1 := extendColoring v1 c12 (fun _ => i0)
      have hc1 : IsLinearColoringV G1 c1 :=
        isLinearColoringV_extend_deg1 G1 (show G1.Adj v1 ⟨a, hau⟩ from hvb)
          hG1_v1_only c12 hc12 i0 hi0_le12
      have ha_G1_sum := sum_colorClass_degrees G1 c1 ⟨a, hau⟩
      have ha_G1_deg : G1.degree ⟨a, hau⟩ = G.degree a - 1 := by
        have := degree_induce_ne_add_one G hua
        change G1.degree ⟨a, hau⟩ + 1 = G.degree a at this
        omega
      have ha_G1_le3 : G1.degree ⟨a, hau⟩ ≤ 3 := by
        rcases hmin.2.1 a with ha2 | ha4 <;> omega
      obtain ⟨kcol, hk_le⟩ : ∃ kcol : Fin 2, (colorClassV G1 c1 kcol).degree ⟨a, hau⟩ ≤ 1 := by
        by_cases h0 : (colorClassV G1 c1 0).degree ⟨a, hau⟩ ≤ 1
        · exact ⟨0, h0⟩
        · exact ⟨1, by omega⟩
      have hv_deg1 : G1.degree v1 = 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have heq : G1.neighborFinset v1 = {⟨a, hau⟩} := by
          ext z
          rw [mem_neighborFinset, Finset.mem_singleton]
          exact ⟨hG1_v1_only z, fun h => h ▸ hvb⟩
        rw [heq, Finset.card_singleton]
      have hv_le : (colorClassV G1 c1 (opp2 kcol)).degree v1 ≤ 1 := by
        have hle := degree_le_of_le (colorClassV_le G1 c1 (opp2 kcol)) v1
        omega
      have hG_u_only : ∀ w : Fin n, G.Adj u w → w = a ∨ w = v := fun w hw => (honly_u w hw).symm
      exact ⟨_, isLinearColoringV_extend_deg2_diff G hav hua huv hG_u_only c1 hc1
        kcol (opp2 kcol) (opp2_ne kcol).symm hk_le hv_le⟩
    rcases hmin.2.1 a with ha2 | ha4
    · -- Disconnected K_3 `{u, v, a}`: delete `{u, v, a}` -> size `n - 3 < n`
      let S3 : Set (Fin n) := {x : Fin n | x ≠ u ∧ x ≠ v ∧ x ≠ a}
      let H3 := G.induce S3
      have ha_only : ∀ z : Fin n, G.Adj a z → z = u ∨ z = v := by
        intro z hz
        by_contra hnone
        push Not at hnone
        have ha_mem_u : u ∈ G.neighborFinset a := (mem_neighborFinset G a u).mpr hua.symm
        have ha_mem_v : v ∈ G.neighborFinset a := (mem_neighborFinset G a v).mpr hvb.symm
        have ha_mem_z : z ∈ G.neighborFinset a := (mem_neighborFinset G a z).mpr hz
        have hsub : ({u, v, z} : Finset (Fin n)) ⊆ G.neighborFinset a := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have hcard3 : ({u, v, z} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hnone.2.symm]
          simp [huv.ne, hnone.1.symm]
        have hle := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree, ha2, hcard3] at hle
        omega
      have h3_card : Fintype.card {x : Fin n // x ∈ S3} < n :=
        lt_of_lt_of_eq (card_subtype_lt_of_notMem (fun x => x ∈ S3) (fun h => h.1 rfl))
          (Fintype.card_fin n)
      have h3_deg : IsDegenerateV H3 2 := isDegenerateV_induce G hmin.1 S3
      have h3_even : IsEvenDeg24 H3 := fun z => by
        have hd := deg_induce_drop_exact G S3 z
        have hzero : (Finset.univ.filter (fun y => y ∉ S3 ∧ G.Adj z.1 y)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro y _ ⟨hy, hadj⟩
          by_cases hyu : y = u
          · subst hyu
            rcases honly_u z.1 hadj.symm with h | h
            · exact z.2.2.1 h
            · exact z.2.2.2 h
          · by_cases hyv : y = v
            · subst hyv
              rcases honly_v z.1 hadj.symm with h | h
              · exact z.2.1 h
              · exact z.2.2.2 h
            · have hya : y = a := by
                by_contra hya
                exact hy ⟨hyu, hyv, hya⟩
              subst hya
              rcases ha_only z.1 hadj.symm with h | h
              · exact z.2.1 h
              · exact z.2.2.1 h
        rw [hzero, Nat.add_zero] at hd
        rw [hd]
        exact hmin.2.1 z.1
      obtain ⟨c3, hc3⟩ := hasTwoLF_of_min_sub hmin H3 h3_card h3_deg h3_even
      let aH : {x : Fin n // x ∈ SH} := ⟨a, hau, hav⟩
      let eq3 : {x : {y : Fin n // y ∈ SH} // x ≠ aH} ≃ {x : Fin n // x ∈ S3} :=
        { toFun := fun x => ⟨x.1.1, x.1.2.1, x.1.2.2, fun h => x.2 (Subtype.ext h)⟩
          invFun := fun x => ⟨⟨x.1, x.2.1, x.2.2.1⟩, fun h => x.2.2.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let c3' : Sym2 {x : {y : Fin n // y ∈ SH} // x ≠ aH} → Fin 2 := fun s => c3 (Sym2.map eq3 s)
      have hc3' : IsLinearColoringV (H.induce {x | x ≠ aH}) c3' := by
        rw [isLinearColoringV_iff_degree] at hc3 ⊢
        intro i
        let fHom : colorClassV (H.induce {x | x ≠ aH}) c3' i →g colorClassV H3 c3 i :=
          { toFun := eq3
            map_rel' := fun {_ _} h => by
              rw [colorClassV_adj] at h ⊢
              exact ⟨h.1, h.2⟩ }
        refine ⟨isAcyclic_of_inj_hom_e24 fHom eq3.injective (hc3 i).1, fun w => ?_⟩
        rw [degree_map_equiv_e24 eq3 (colorClassV (H.induce {x | x ≠ aH}) c3' i)
          (colorClassV H3 c3 i)
          (fun _ _ => by rw [colorClassV_adj, colorClassV_adj]; simp only [c3', Sym2.map_mk]; exact Iff.rfl)
          w |>.symm]
        exact (hc3 i).2 (eq3 w)
      have haH_none : ∀ w : {x : Fin n // x ∈ SH}, ¬ H.Adj aH w := by
        intro w hw
        rcases ha_only w.1 hw with h | h
        · exact w.2.1 h
        · exact w.2.2 h
      have haH_deg0 : H.degree aH = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro w hw
        exact haH_none w ((mem_neighborFinset H aH w).mp hw)
      have hcH : IsLinearColoringV H (extendColoring aH c3' (fun _ => 0)) :=
        isLinearColoringV_extend_deg0 H haH_deg0 c3' hc3'
      exact hmin.2.2.1 (lift_from_cH _ hcH)
    · have hH_even : IsEvenDeg24 H := fun z => by
        have hd := hH_deg_eq z
        by_cases hza : z.1 = a
        · rw [hza, if_pos hua.symm, if_pos hvb.symm] at hd
          left; omega
        · have hznu : ¬ G.Adj z.1 u := by
            intro h
            rcases honly_u z.1 h.symm with h' | h'
            · exact z.2.2 h'
            · exact hza h'
          have hznv : ¬ G.Adj z.1 v := by
            intro h
            rcases honly_v z.1 h.symm with h' | h'
            · exact z.2.1 h'
            · exact hza h'
          simp only [if_neg hznu, if_neg hznv, Nat.add_zero] at hd
          rw [hd]
          exact hmin.2.1 z.1
      obtain ⟨cH, hcH⟩ := hasTwoLF_of_min_sub hmin H hH_card hH_deg hH_even
      exact hmin.2.2.1 (lift_from_cH cH hcH)
  · -- `a ≠ b`: replace `{u, v}` with `starGraph H a b` (cardinality `n - 1 < n`)
    let aH : {x : Fin n // x ∈ SH} := ⟨a, hau, hav⟩
    let bH : {x : Fin n // x ∈ SH} := ⟨b, hbu, hbv⟩
    have habH : aH ≠ bH := fun h => hab (congrArg Subtype.val h)
    let Gstar := starGraph H aH bH
    have hstar_card : Fintype.card (Option {x : Fin n // x ∈ SH}) < n := by
      have h2 := card_sub_two_filter_lt huv.ne
      rw [Fintype.card_fin] at h2
      have heq : Fintype.card {x : Fin n // x ∈ SH} = Fintype.card {x : Fin n // x ≠ u ∧ x ≠ v} :=
        Fintype.card_congr ⟨fun x => ⟨x.1, x.2⟩, fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
      rw [Fintype.card_option, heq]
      omega
    have hstar_deg : IsDegenerateV Gstar 2 := isDegenerateV_starGraph aH bH hH_deg
    have hstar_even : IsEvenDeg24 Gstar := by
      intro x
      cases x with
      | none =>
        left
        exact starGraph_degree_none_eq_e24 H habH
      | some z =>
        rw [starGraph_degree_some_eq_e24 H aH bH z]
        have hd := hH_deg_eq z
        by_cases hza : z.1 = a
        · have hznb : z.1 ≠ b := fun h => hab (hza.symm.trans h)
          have hznv : ¬ G.Adj z.1 v := fun h =>
            (honly_v z.1 h.symm).elim z.2.1 hznb
          rw [hza, if_pos hua.symm, if_neg (hza ▸ hznv), Nat.add_zero] at hd
          have hif : z = aH ∨ z = bH := Or.inl (Subtype.ext hza)
          rw [if_pos hif]
          have : H.degree z + 1 = G.degree a := by omega
          rw [this]
          exact hmin.2.1 a
        · by_cases hzb : z.1 = b
          · have hznu : ¬ G.Adj z.1 u := fun h =>
              (honly_u z.1 h.symm).elim z.2.2 hza
            rw [hzb, if_neg (hzb ▸ hznu), if_pos hvb.symm, Nat.add_zero] at hd
            have hif : z = aH ∨ z = bH := Or.inr (Subtype.ext hzb)
            rw [if_pos hif]
            have : H.degree z + 1 = G.degree b := by omega
            rw [this]
            exact hmin.2.1 b
          · have hznu : ¬ G.Adj z.1 u := fun h =>
              (honly_u z.1 h.symm).elim z.2.2 hza
            have hznv : ¬ G.Adj z.1 v := fun h =>
              (honly_v z.1 h.symm).elim z.2.1 hzb
            simp only [if_neg hznu, if_neg hznv, Nat.add_zero] at hd
            have hnot : ¬ (z = aH ∨ z = bH) := by
              rintro (h | h)
              · exact hza (congrArg Subtype.val h)
              · exact hzb (congrArg Subtype.val h)
            rw [if_neg hnot, Nat.add_zero, hd]
            exact hmin.2.1 z.1
    obtain ⟨cstar, hcstar⟩ := hasTwoLF_of_min_sub hmin Gstar hstar_card hstar_deg hstar_even
    let cH : Sym2 {x : Fin n // x ∈ SH} → Fin 2 := fun e => cstar (Sym2.map some e)
    have hcH : IsLinearColoringV H cH := by
      have hlin := hcstar
      rw [isLinearColoringV_iff_degree] at hlin ⊢
      intro i
      let fHom : colorClassV H cH i →g colorClassV Gstar cstar i :=
        { toFun := some
          map_rel' := fun {x y} h => by
            rw [colorClassV_adj] at h ⊢
            exact ⟨h.1, h.2⟩ }
      refine ⟨isAcyclic_of_inj_hom_e24 fHom (Option.some_injective _) (hlin i).1, fun z => ?_⟩
      have hle : (colorClassV H cH i).degree z ≤ (colorClassV Gstar cstar i).degree (some z) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn some ?_ (Option.some_injective _).injOn
        intro w hw
        rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hw ⊢
        exact ⟨hw.1, hw.2⟩
      exact hle.trans ((hlin i).2 (some z))
    let i1 : Fin 2 := cstar s(none, some aH)
    let i2 : Fin 2 := cstar s(none, some bH)
    have hcstar_deg := (isLinearColoringV_iff_degree Gstar cstar).mp hcstar
    have ha_le1 : (colorClassV H cH i1).degree aH ≤ 1 :=
      colorClassV_starGraph_degree_le_sub_one H cstar cH (fun _ => rfl) i1
        (Or.inl rfl) rfl (hcstar_deg i1 |>.2 (some aH))
    have hb_le1 : (colorClassV H cH i2).degree bH ≤ 1 :=
      colorClassV_starGraph_degree_le_sub_one H cstar cH (fun _ => rfl) i2
        (Or.inr rfl) rfl (hcstar_deg i2 |>.2 (some bH))
    let c12 : Sym2 {x : {y : Fin n // y ∈ S1} // x ≠ v1} → Fin 2 := fun s => cH (Sym2.map eqH s)
    have hc12 : IsLinearColoringV G12 c12 := by
      rw [isLinearColoringV_iff_degree] at hcH ⊢
      intro i
      let fHom : colorClassV G12 c12 i →g colorClassV H cH i :=
        { toFun := eqH
          map_rel' := fun {_ _} h => by
            rw [colorClassV_adj] at h ⊢
            exact ⟨h.1, h.2⟩ }
      refine ⟨isAcyclic_of_inj_hom_e24 fHom eqH.injective (hcH i).1, fun w => ?_⟩
      rw [degree_map_equiv_e24 eqH (colorClassV G12 c12 i) (colorClassV H cH i)
        (fun _ _ => by rw [colorClassV_adj, colorClassV_adj]; simp only [c12, Sym2.map_mk]; exact Iff.rfl) w |>.symm]
      exact (hcH i).2 (eqH w)
    have hb_le1_12 : (colorClassV G12 c12 i2).degree
        ⟨⟨b, hbu⟩, fun h => hbv (congrArg Subtype.val h)⟩ ≤ 1 := by
      have hdeq := degree_map_equiv_e24 eqH (colorClassV G12 c12 i2) (colorClassV H cH i2)
        (fun _ _ => by rw [colorClassV_adj, colorClassV_adj]; simp only [c12, Sym2.map_mk]; exact Iff.rfl)
        ⟨⟨b, hbu⟩, fun h => hbv (congrArg Subtype.val h)⟩
      rw [← hdeq]
      exact hb_le1
    have hG1_v1_only : ∀ z : {x : Fin n // x ∈ S1}, G1.Adj v1 z → z = ⟨b, hbu⟩ := by
      intro z hz
      rcases honly_v z.1 hz with h | h
      · exact False.elim (z.2 h)
      · exact Subtype.ext h
    let c1 := extendColoring v1 c12 (fun _ => i2)
    have hc1 : IsLinearColoringV G1 c1 :=
      isLinearColoringV_extend_deg1 G1 (show G1.Adj v1 ⟨b, hbu⟩ from hvb)
        hG1_v1_only c12 hc12 i2 hb_le1_12
    have ha_G1_le : (colorClassV G1 c1 i1).degree ⟨a, hau⟩ ≤ 1 := by
      have hna : ¬ G1.Adj v1 ⟨a, hau⟩ := fun h => by
        have := hG1_v1_only ⟨a, hau⟩ h
        exact hab (congrArg Subtype.val this)
      have heq := degree_colorClassV_extendColoring_ne G1 v1 c12 (fun _ => i2) i1
        (show (⟨a, hau⟩ : {x : Fin n // x ∈ S1}) ≠ v1 from fun h => hav (congrArg Subtype.val h))
      change (colorClassV G1 c1 i1).degree ⟨a, hau⟩ =
        (colorClassV G12 c12 i1).degree ⟨⟨a, hau⟩, fun h => hav (congrArg Subtype.val h)⟩ +
          (if G1.Adj v1 ⟨a, hau⟩ ∧ i2 = i1 then 1 else 0) at heq
      have hcond : ¬ (G1.Adj v1 ⟨a, hau⟩ ∧ i2 = i1) := fun h => hna h.1
      rw [if_neg hcond, Nat.add_zero] at heq
      have hdeq := degree_map_equiv_e24 eqH (colorClassV G12 c12 i1) (colorClassV H cH i1)
        (fun _ _ => by rw [colorClassV_adj, colorClassV_adj]; simp only [c12, Sym2.map_mk]; exact Iff.rfl)
        ⟨⟨a, hau⟩, fun h => hav (congrArg Subtype.val h)⟩
      rw [heq, ← hdeq]
      exact ha_le1
    have hv_deg1 : G1.degree v1 = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have heq : G1.neighborFinset v1 = {⟨b, hbu⟩} := by
        ext z
        rw [mem_neighborFinset, Finset.mem_singleton]
        exact ⟨hG1_v1_only z, fun h => h ▸ hvb⟩
      rw [heq, Finset.card_singleton]
    have hv_le : (colorClassV G1 c1 (opp2 i1)).degree v1 ≤ 1 := by
      have hle := degree_le_of_le (colorClassV_le G1 c1 (opp2 i1)) v1
      omega
    have hG_u_only : ∀ w : Fin n, G.Adj u w → w = a ∨ w = v := fun w hw => (honly_u w hw).symm
    exact hmin.2.2.1 ⟨_, isLinearColoringV_extend_deg2_diff G hav hua huv hG_u_only
      c1 hc1 i1 (opp2 i1) (opp2_ne i1).symm ha_G1_le hv_le⟩

end Deg2Independent

section TwinC4Elimination

private lemma even24_contra_opp_two {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hno : ¬ HasTwoLF G)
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
  exact hno (two_step_extend_diff_diff hpv1 hpv2 h12 hpw.symm hwv1.symm hpw.symm hwv2.symm
    hwv2.ne hwv1.ne honly1 honly2 c12 hc12 (a1 := b) (b1 := a) (a2 := b) (b2 := a)
    (opp2_ne a) (opp2_ne a)
    (by change (colorClassV G12 c12 b).degree p12 ≤ 1; omega)
    (by change (colorClassV G12 c12 a).degree w12 ≤ 1; omega)
    (by rw [if_pos rfl]; change (colorClassV G12 c12 b).degree p12 + 1 ≤ 1; omega)
    (by rw [if_pos ⟨rfl, rfl⟩]; change (colorClassV G12 c12 a).degree w12 + 1 ≤ 1; omega))

private lemma even24_contra_two_and_bichrom {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hno : ¬ HasTwoLF G)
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
  let S12 := ({x : V1 | x ≠ v1_1} : Set V1)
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
    dsimp only [b]; omega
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
  exact hno ⟨_, isLinearColoringV_extend_deg2_same G hpw hpv2.symm hwv2.symm honly2
    c1_ext hc1_ext b hp1_b hw1_b hnr⟩

/-- Every valid 2-LF on `G \ {v1, v2}` when `¬ HasTwoLF G` forces both Twin-C4 outer
pivots `(p, w)` to be monochromatic of the same color. -/
theorem even24_twinC4_forced_same_mono {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hno : ¬ HasTwoLF G)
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
  let S12 := ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hp_sum := sum_colorClass_degrees G12 c12 p12
  have hw_sum := sum_colorClass_degrees G12 c12 w12
  have hp0_le : (colorClassV G12 c12 0).degree p12 ≤ 2 := by omega
  have hw0_le : (colorClassV G12 c12 0).degree w12 ≤ 2 := by omega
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
  by_cases hp0_2 : (colorClassV G12 c12 0).degree p12 = 2
  · by_cases hw0_2 : (colorClassV G12 c12 0).degree w12 = 2
    · exact ⟨0, hp0_2, hw0_2⟩
    · by_cases hw0_0 : (colorClassV G12 c12 0).degree w12 = 0
      · exact False.elim (even24_contra_opp_two hno hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12 0 hp0_2 hw0_0)
      · have hw1_1 : (colorClassV G12 c12 (opp2 0)).degree w12 = 1 := by
          change (colorClassV G12 c12 1).degree w12 = 1
          omega
        exact False.elim (even24_contra_two_and_bichrom hno hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12 0 hp0_2 hw1_1)
  · by_cases hp0_0 : (colorClassV G12 c12 0).degree p12 = 0
    · have hp1_2 : (colorClassV G12 c12 1).degree p12 = 2 := by omega
      by_cases hw0_0 : (colorClassV G12 c12 0).degree w12 = 0
      · have hw1_2 : (colorClassV G12 c12 1).degree w12 = 2 := by omega
        exact ⟨1, hp1_2, hw1_2⟩
      · by_cases hw0_2 : (colorClassV G12 c12 0).degree w12 = 2
        · have hw1_0 : (colorClassV G12 c12 1).degree w12 = 0 := by omega
          exact False.elim (even24_contra_opp_two hno hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12 1 hp1_2 hw1_0)
        · have hw0_1 : (colorClassV G12 c12 (opp2 1)).degree w12 = 1 := by
            change (colorClassV G12 c12 0).degree w12 = 1
            omega
          exact False.elim (even24_contra_two_and_bichrom hno hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12 1 hp1_2 hw0_1)
    · have hp0_1 : (colorClassV G12 c12 0).degree p12 = 1 := by omega
      by_cases hw0_2 : (colorClassV G12 c12 0).degree w12 = 2
      · have hp1_1 : (colorClassV G12 c12 (opp2 0)).degree p12 = 1 := by
          change (colorClassV G12 c12 1).degree p12 = 1
          omega
        exact False.elim (even24_contra_two_and_bichrom hno hw4 hp4 hv1 hv2 hwv1 hpv1 hwv2 hpv2 h12 hpw.symm c12 hc12 0 hw0_2 hp1_1)
      · by_cases hw0_0 : (colorClassV G12 c12 0).degree w12 = 0
        · have hw1_2 : (colorClassV G12 c12 1).degree w12 = 2 := by omega
          have hp0_1' : (colorClassV G12 c12 (opp2 1)).degree p12 = 1 := by
            change (colorClassV G12 c12 0).degree p12 = 1
            exact hp0_1
          exact False.elim (even24_contra_two_and_bichrom hno hw4 hp4 hv1 hv2 hwv1 hpv1 hwv2 hpv2 h12 hpw.symm c12 hc12 1 hw1_2 hp0_1')
        · have hw0_1 : (colorClassV G12 c12 0).degree w12 = 1 := by omega
          have hcontra := two_step_extend_diff_diff hpv1 hpv2 h12 hpw.symm hwv1.symm hpw.symm hwv2.symm
            hwv2.ne hwv1.ne honly1 honly2 c12 hc12 (a1 := 0) (b1 := 1) (a2 := 1) (b2 := 0)
            (by decide) (by decide)
            (by change (colorClassV G12 c12 0).degree p12 ≤ 1; omega)
            (by change (colorClassV G12 c12 1).degree w12 ≤ 1; omega)
            (by rw [if_neg (by decide)]; change (colorClassV G12 c12 1).degree p12 + 0 ≤ 1; omega)
            (by rw [if_neg (by simp)]; change (colorClassV G12 c12 0).degree w12 + 0 ≤ 1; omega)
          exact False.elim (hno hcontra)

/-- In any `IsMinEvenDeg24CE G`, Twin-C4 `(p, w, v1, v2)` satisfies `¬ G.Adj p w` and
removing `{v1, v2}` yields a smaller `{2, 4}`-regular 2-degenerate graph. -/
theorem even24_twinC4_nonadj_and_sub {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G)
    {p w v1 v2 : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ¬ G.Adj p w ∧
      IsDegenerateV ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) 2 ∧
      IsEvenDeg24 ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) := by
  let S1 := ({y : Fin n | y ≠ v2} : Set (Fin n))
  let V1 := {y : Fin n // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let S12 := ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  have hdeg12 : IsDegenerateV G12 2 :=
    isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12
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
  have heven12 : IsEvenDeg24 G12 := by
    intro z
    by_cases hzp : z.1.1 = p
    · have hp_eq : z = ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ :=
        Subtype.ext (Subtype.ext hzp)
      rw [hp_eq, degree_induce2_eq_two G h12 hpv1 hpv2 hp4]
      exact Or.inl rfl
    · by_cases hzw : z.1.1 = w
      · have hw_eq : z = ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ :=
          Subtype.ext (Subtype.ext hzw)
        rw [hw_eq, degree_induce2_eq_two G h12 hwv1 hwv2 hw4]
        exact Or.inl rfl
      · have hz_deg_eq : G12.degree z = G.degree z.1.1 := by
          let eqH := induce_one_two_equiv h12.symm
          let SH : Set (Fin n) := {x | x ≠ v2 ∧ x ≠ v1}
          let H := G.induce SH
          have hiso1 : G12.degree z = H.degree (eqH z) :=
            (degree_map_equiv_e24 eqH G12 H (fun _ _ => Iff.rfl) z).symm
          have hdrop := deg_induce_drop_exact G SH (eqH z)
          have hzero : (Finset.univ.filter (fun y => y ∉ SH ∧ G.Adj (eqH z).1 y)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            rintro y _ ⟨hy, hadj⟩
            by_cases hy2 : y = v2
            · subst hy2
              rcases honly2 (eqH z).1 hadj.symm with h | h
              · exact hzp h
              · exact hzw h
            · have hy1 : y = v1 := by
                by_contra h
                exact hy ⟨hy2, h⟩
              subst hy1
              rcases honly1 (eqH z).1 hadj.symm with h | h
              · exact hzp h
              · exact hzw h
          rw [hzero, Nat.add_zero] at hdrop
          exact hiso1.trans hdrop
        rw [hz_deg_eq]
        exact hmin.2.1 z.1.1
  have hcard12 : Fintype.card V12 < n :=
    lt_of_lt_of_eq
      (Fintype.card_lt_of_injective_of_notMem (b := v2) (fun x : V12 => x.1.1)
        (fun _ _ h => Subtype.ext (Subtype.ext h)) fun ⟨x, hx⟩ => x.1.2 hx)
      (Fintype.card_fin n)
  have hnonadj : ¬ G.Adj p w := by
    intro hadj_pw
    obtain ⟨c12, hc12⟩ := hasTwoLF_of_min_sub hmin G12 hcard12 hdeg12 heven12
    obtain ⟨a, hp_a2, hw_a2⟩ :=
      even24_twinC4_forced_same_mono hmin.2.2.1 hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
    let p12 : V12 := ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
    let w12 : V12 := ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩
    have hp_a2' : (colorClassV G12 c12 a).degree p12 = 2 := hp_a2
    have hw_a2' : (colorClassV G12 c12 a).degree w12 = 2 := hw_a2
    have hp12_w12 : G12.Adj p12 w12 := hadj_pw
    have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
    have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
    have hp_b0 : (colorClassV G12 c12 (opp2 a)).degree p12 = 0 := by
      have := colorClassV_degree_add G12 c12 p12 a
      omega
    have hw_b0 : (colorClassV G12 c12 (opp2 a)).degree w12 = 0 := by
      have := colorClassV_degree_add G12 c12 w12 a
      omega
    let c12' : Sym2 V12 → Fin 2 := fun e => if e = s(p12, w12) then opp2 a else c12 e
    have hc12_deg := (isLinearColoringV_iff_degree G12 c12).mp hc12
    have hle_b : colorClassV G12 c12' (opp2 a) ≤
        colorClassV G12 c12 (opp2 a) ⊔ SimpleGraph.edge p12 w12 := by
      intro x y hxy
      rw [colorClassV_adj] at hxy
      by_cases he : s(x, y) = s(p12, w12)
      · rw [Sym2.eq_iff] at he
        exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨he, hxy.1.ne⟩)
      · refine Or.inl ?_
        rw [colorClassV_adj]
        have hcxy : c12 s(x, y) = opp2 a := by simpa [c12', he] using hxy.2
        exact ⟨hxy.1, hcxy⟩
    have hc12' : IsLinearColoringV G12 c12' := by
      rw [isLinearColoringV_iff_degree]
      intro i
      by_cases hi : i = opp2 a
      · subst hi
        refine ⟨(isAcyclic_of_sup_edge_deg_zero (hc12_deg (opp2 a)).1 hp_b0 hp12_w12.ne).anti hle_b,
          fun z => ?_⟩
        refine (degree_le_of_le hle_b z).trans ?_
        classical
        refine (degree_sup_edge_le _ p12 w12 z).trans ?_
        by_cases hzp : z = p12
        · subst hzp; simp [hp_b0]
        · by_cases hzw : z = w12
          · subst hzw; simp [hw_b0, hzp]
          · simp [hzp, hzw, (hc12_deg (opp2 a)).2 z]
      · have ha_eq : i = a := (fin2_eq_or_eq i a).resolve_right hi
        subst i
        have hle : colorClassV G12 c12' a ≤ colorClassV G12 c12 a := by
          intro x y hxy
          rw [colorClassV_adj] at hxy ⊢
          refine ⟨hxy.1, ?_⟩
          by_cases he : s(x, y) = s(p12, w12)
          · have hval := hxy.2
            simp [c12', he] at hval
          · simpa [c12', he] using hxy.2
        exact ⟨(hc12_deg a).1.anti hle, fun z => (degree_le_of_le hle z).trans ((hc12_deg a).2 z)⟩
    have hp_b1 : 1 ≤ (colorClassV G12 c12' (opp2 a)).degree p12 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_pos.mpr ⟨w12, (mem_neighborFinset _ _ _).mpr ?_⟩
      rw [colorClassV_adj]
      exact ⟨hp12_w12, by simp [c12']⟩
    have hp_a_le1 : (colorClassV G12 c12' a).degree p12 ≤ 1 := by
      have := colorClassV_degree_add G12 c12' p12 a
      omega
    have hp_b_le1 : (colorClassV G12 c12' (opp2 a)).degree p12 ≤ 1 := by
      classical
      have h1 := (degree_le_of_le hle_b p12).trans (degree_sup_edge_le _ p12 w12 p12)
      simp [hp_b0] at h1
      exact h1
    obtain ⟨b, hbp, _⟩ :=
      even24_twinC4_forced_same_mono hmin.2.2.1 hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12' hc12'
    have hbp' : (colorClassV G12 c12' b).degree p12 = 2 := hbp
    rcases fin2_eq_or_eq b a with rfl | rfl <;> omega
  exact ⟨hnonadj, hdeg12, heven12⟩

private lemma even24_pivot_case_c1_ne_c2 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hno : ¬ HasTwoLF G)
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
    False := by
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
      rw [← hopp2_c2]; omega
    exact hno ⟨_, isLinearColoringV_extend_deg2_diff G hw2p.symm hpv2.symm hv2w2 honly2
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
    exact hno ⟨_, isLinearColoringV_extend_deg2_same G hw2p.symm hpv2.symm hv2w2 honly2
      c1_ext hc1_ext c2 hp1_c2_le hw2_1_c2_le hnr⟩

private lemma even24_pivot_case_c1_eq_c2_bichrom {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hno : ¬ HasTwoLF G)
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
    False := by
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
  exact hno ⟨_, isLinearColoringV_extend_deg2_diff G hw2p.symm hpv2.symm hv2w2 honly2
    c1_ext hc1_ext (opp2 a) a (opp2_ne a) hp1_b_le hw2_a_le⟩

/-- In any `IsMinEvenDeg24CE G`, if pivot `p` has two distinct degree-2 neighbors `v1 ≠ v2`,
they share the exact same other neighbor `w` (`w ≠ p`, `¬ G.Adj p w`, `G.degree p = 4`,
`G.degree w = 4`). -/
theorem min_evenDeg24_pivot_twinC4 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G)
    {p v1 v2 w1 w2 : Fin n}
    (hp4 : G.degree p = 4) (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hpv2 : G.Adj p v2) (h12 : v1 ≠ v2)
    (hw1p : w1 ≠ p) (hv1w1 : G.Adj v1 w1)
    (hw2p : w2 ≠ p) (hv2w2 : G.Adj v2 w2) :
    w1 = w2 ∧ ¬ G.Adj p w1 ∧ G.degree w1 = 4 := by
  have hw1_deg4 : G.degree w1 = 4 := by
    have hne2 := fun h => min_evenDeg24_deg2_indep G hmin v1 w1 hv1 h hv1w1
    exact (hmin.2.1 w1).resolve_left hne2
  have hw2_deg4 : G.degree w2 = 4 := by
    have hne2 := fun h => min_evenDeg24_deg2_indep G hmin v2 w2 hv2 h hv2w2
    exact (hmin.2.1 w2).resolve_left hne2
  have hw12 : w1 = w2 := by
    by_contra hne_w
    have hn12 : ¬ G.Adj v1 v2 := min_evenDeg24_deg2_indep G hmin v1 v2 hv1 hv2
    have hw1v2 : w1 ≠ v2 := fun h => hn12 (h ▸ hv1w1)
    have hw2v1 : w2 ≠ v1 := fun h => hn12 (h ▸ hv2w2.symm)
    obtain ⟨_, _, _, _, _, ho1⟩ := exists_pair_of_degree_eq_two G hv1
    have honly1 : ∀ z, G.Adj v1 z → z = p ∨ z = w1 := by
      intro z hz
      rcases (ho1 p).mp hpv1.symm with rfl | rfl <;> rcases (ho1 w1).mp hv1w1 with rfl | rfl
      · exact False.elim (hw1p rfl)
      · exact (ho1 z).mp hz
      · exact ((ho1 z).mp hz).symm
      · exact False.elim (hw1p rfl)
    obtain ⟨_, _, _, _, _, ho2⟩ := exists_pair_of_degree_eq_two G hv2
    have honly2 : ∀ z, G.Adj v2 z → z = p ∨ z = w2 := by
      intro z hz
      rcases (ho2 p).mp hpv2.symm with rfl | rfl <;> rcases (ho2 w2).mp hv2w2 with rfl | rfl
      · exact False.elim (hw2p rfl)
      · exact (ho2 z).mp hz
      · exact ((ho2 z).mp hz).symm
      · exact False.elim (hw2p rfl)
    let S1 : Set (Fin n) := {y : Fin n | y ≠ v2}
    let V1 := {y : Fin n // y ∈ S1}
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
    have hw12_12 : w1_12 ≠ w2_12 := fun h => hne_w (congrArg (fun x : V12 => x.1.1) h)
    let Gstar := starGraph G12 w1_12 w2_12
    have hstar_card : Fintype.card (Option V12) < n := by
      have h2 : Fintype.card V12 + 2 = Fintype.card (Fin n) := card_induce2_add_two h12
      rw [Fintype.card_fin] at h2
      rw [Fintype.card_option]
      omega
    have hdeg12 : IsDegenerateV G12 2 :=
      isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12
    have hstar_deg : IsDegenerateV Gstar 2 := isDegenerateV_starGraph w1_12 w2_12 hdeg12
    let SH : Set (Fin n) := {x | x ≠ v2 ∧ x ≠ v1}
    let H := G.induce SH
    let eqH := induce_one_two_equiv h12.symm
    have hG12_deg_eq : ∀ z : V12, G12.degree z + (if G.Adj z.1.1 v2 then 1 else 0) +
        (if G.Adj z.1.1 v1 then 1 else 0) = G.degree z.1.1 := by
      intro z
      have hiso := degree_map_equiv_e24 eqH G12 H (fun _ _ => Iff.rfl) z
      have hd := deg_induce_drop_exact G SH (eqH z)
      have hfilt : Finset.univ.filter (fun y => y ∉ SH ∧ G.Adj (eqH z).1 y) =
          ({v2, v1} : Finset (Fin n)).filter (fun y => G.Adj (eqH z).1 y) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hy, hadj⟩
          by_cases hy2 : y = v2
          · exact ⟨Or.inl hy2, hadj⟩
          · by_cases hy1 : y = v1
            · exact ⟨Or.inr hy1, hadj⟩
            · exact False.elim (hy ⟨hy2, hy1⟩)
        · rintro ⟨rfl | rfl, hadj⟩
          · exact ⟨fun h => h.1 rfl, hadj⟩
          · exact ⟨fun h => h.2 rfl, hadj⟩
      have hc_sum : (({v2, v1} : Finset (Fin n)).filter (fun y => G.Adj (eqH z).1 y)).card =
          (if G.Adj z.1.1 v2 then 1 else 0) + (if G.Adj z.1.1 v1 then 1 else 0) := by
        change (({v2, v1} : Finset (Fin n)).filter (fun y => G.Adj z.1.1 y)).card =
          (if G.Adj z.1.1 v2 then 1 else 0) + (if G.Adj z.1.1 v1 then 1 else 0)
        by_cases hadj2 : G.Adj z.1.1 v2 <;> by_cases hadj1 : G.Adj z.1.1 v1 <;>
          simp [Finset.filter_insert, Finset.filter_singleton, h12.symm, hadj2, hadj1]
      change H.degree (eqH z) + (Finset.univ.filter (fun y => y ∉ SH ∧ G.Adj (eqH z).1 y)).card =
        G.degree z.1.1 at hd
      rw [hiso, hfilt, hc_sum, ← Nat.add_assoc] at hd
      exact hd
    have hstar_even : IsEvenDeg24 Gstar := by
      intro x
      cases x with
      | none =>
        left
        exact starGraph_degree_none_eq_e24 G12 hw12_12
      | some z =>
        rw [starGraph_degree_some_eq_e24 G12 w1_12 w2_12 z]
        have hd := hG12_deg_eq z
        by_cases hzp : z.1.1 = p
        · have hz_ne1 : z ≠ w1_12 := fun h => hw1p (hzp.symm.trans (congrArg (fun a => a.1.1) h)).symm
          have hz_ne2 : z ≠ w2_12 := fun h => hw2p (hzp.symm.trans (congrArg (fun a => a.1.1) h)).symm
          rw [hzp, if_pos hpv2, if_pos hpv1] at hd
          rw [if_neg (not_or.mpr ⟨hz_ne1, hz_ne2⟩), Nat.add_zero]
          left; omega
        · by_cases hzw1 : z = w1_12
          · subst hzw1
            have hnv2 : ¬ G.Adj w1 v2 := fun h =>
              (honly2 w1 h.symm).elim (hw1p ·) hne_w
            change G12.degree w1_12 + (if G.Adj w1 v2 then 1 else 0) +
              (if G.Adj w1 v1 then 1 else 0) = G.degree w1 at hd
            rw [if_neg hnv2, if_pos hv1w1.symm] at hd
            rw [if_pos (Or.inl rfl)]
            right; omega
          · by_cases hzw2 : z = w2_12
            · subst hzw2
              have hnv1 : ¬ G.Adj w2 v1 := fun h =>
                (honly1 w2 h.symm).elim (hw2p ·) (Ne.symm hne_w)
              change G12.degree w2_12 + (if G.Adj w2 v2 then 1 else 0) +
                (if G.Adj w2 v1 then 1 else 0) = G.degree w2 at hd
              rw [if_pos hv2w2.symm, if_neg hnv1] at hd
              rw [if_pos (Or.inr rfl)]
              right; omega
            · have hz_ne_w1 : z.1.1 ≠ w1 := fun h => hzw1 (Subtype.ext (Subtype.ext h))
              have hz_ne_w2 : z.1.1 ≠ w2 := fun h => hzw2 (Subtype.ext (Subtype.ext h))
              have hnv2 : ¬ G.Adj z.1.1 v2 := fun h =>
                (honly2 z.1.1 h.symm).elim hzp hz_ne_w2
              have hnv1 : ¬ G.Adj z.1.1 v1 := fun h =>
                (honly1 z.1.1 h.symm).elim hzp hz_ne_w1
              simp only [if_neg hnv2, if_neg hnv1, Nat.add_zero] at hd
              rw [if_neg (not_or.mpr ⟨hzw1, hzw2⟩), Nat.add_zero, hd]
              exact hmin.2.1 z.1.1
    obtain ⟨cstar, hcstar⟩ := hasTwoLF_of_min_sub hmin Gstar hstar_card hstar_deg hstar_even
    let c12 : Sym2 V12 → Fin 2 := fun e => cstar (Sym2.map some e)
    have hc12 : IsLinearColoringV G12 c12 := isLinearColoringV_of_starGraph G12 w1_12 w2_12 cstar hcstar
    let c1 := cstar s(none, some w1_12)
    let c2 := cstar s(none, some w2_12)
    have hstar_deg := (isLinearColoringV_iff_degree Gstar cstar).mp hcstar
    have hw1_le : (colorClassV G12 c12 c1).degree w1_12 ≤ 1 :=
      colorClassV_starGraph_degree_le_sub_one G12 cstar c12 (fun _ => rfl) c1
        (Or.inl rfl) rfl (hstar_deg c1 |>.2 (some w1_12))
    have hw2_le : (colorClassV G12 c12 c2).degree w2_12 ≤ 1 :=
      colorClassV_starGraph_degree_le_sub_one G12 cstar c12 (fun _ => rfl) c2
        (Or.inr rfl) rfl (hstar_deg c2 |>.2 (some w2_12))
    have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
    by_cases hceq : c1 = c2
    · have hw2_c1 : (colorClassV G12 c12 c1).degree w2_12 ≤ 1 := hceq ▸ hw2_le
      have hnr_w12 : ¬ (colorClassV G12 c12 c1).Reachable w1_12 w2_12 :=
        not_reachable_of_starGraph_acyclic G12 hw12_12 cstar c12 (fun _ => rfl) c1
          (hstar_deg c1).1 rfl hceq.symm
      have hp_sum := colorClassV_degree_add G12 c12 p12 c1
      by_cases hp0 : (colorClassV G12 c12 c1).degree p12 = 0
      · have hc1_ext : IsLinearColoringV G1 (extendColoring v1_1 c12 (fun _ => c1)) := by
          have hnr1 := not_reachable_of_degree_zero hp0
            (show p12 ≠ w1_12 from fun h => hw1p (congrArg (fun x => x.1.1) h).symm)
          exact isLinearColoringV_extend_deg2_same G1
            (fun h => hw1p (congrArg Subtype.val h).symm)
            (show G1.Adj v1_1 p1 from hpv1.symm)
            (show G1.Adj v1_1 w1_1 from hv1w1)
            (fun z hz => (honly1 z.1 hz).elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h)))
            c12 hc12 c1 (by change (colorClassV G12 c12 c1).degree p12 ≤ 1; omega) hw1_le hnr1
        have hp1_le : (colorClassV G1 (extendColoring v1_1 c12 (fun _ => c1)) c1).degree p1 ≤ 1 := by
          have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 (fun _ => c1) c1
            (show p1 ≠ v1_1 from fun h => hpv1.ne (congrArg Subtype.val h))
          change (colorClassV G1 (extendColoring v1_1 c12 (fun _ => c1)) c1).degree p1 =
            (colorClassV G12 c12 c1).degree p12 +
              (if G1.Adj v1_1 p1 ∧ (fun _ : V1 => c1) p1 = c1 then 1 else 0) at heq
          rw [if_pos ⟨hpv1.symm, rfl⟩, hp0] at heq
          omega
        have hw2_1_le : (colorClassV G1 (extendColoring v1_1 c12 (fun _ => c1)) c1).degree w2_1 ≤ 1 := by
          have hnw : ¬ G1.Adj v1_1 w2_1 := fun h =>
            (honly1 w2_1.1 h).elim (hw2p ·) (Ne.symm hne_w)
          have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 (fun _ => c1) c1
            (show w2_1 ≠ v1_1 from fun h => hw2v1 (congrArg Subtype.val h))
          change (colorClassV G1 (extendColoring v1_1 c12 (fun _ => c1)) c1).degree w2_1 =
            (colorClassV G12 c12 c1).degree w2_12 +
              (if G1.Adj v1_1 w2_1 ∧ (fun _ : V1 => c1) w2_1 = c1 then 1 else 0) at heq
          rw [if_neg (fun h => hnw h.1), Nat.add_zero] at heq
          rw [heq]
          exact hw2_c1
        have hnr2 := not_reachable_extend_deg2_same_of_deg_zero G1
          (show p1 ≠ v1_1 from fun h => hpv1.ne (congrArg Subtype.val h))
          (show w1_1 ≠ v1_1 from fun h => hv1w1.ne (congrArg Subtype.val h).symm)
          (show w2_1 ≠ v1_1 from fun h => hw2v1 (congrArg Subtype.val h))
          (show p1 ≠ w1_1 from fun h => hw1p (congrArg Subtype.val h).symm)
          (show p1 ≠ w2_1 from fun h => hw2p (congrArg Subtype.val h).symm)
          (fun z hz => (honly1 z.1 hz).elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h)))
          c12 c1 hp0 hnr_w12
        exact hmin.2.2.1 ⟨_, isLinearColoringV_extend_deg2_same G hw2p.symm hpv2.symm hv2w2 honly2
          (extendColoring v1_1 c12 (fun _ => c1)) hc1_ext c1 hp1_le hw2_1_le hnr2⟩
      · by_cases hp2 : (colorClassV G12 c12 c1).degree p12 = 2
        · let b1 := opp2 c1
          have hpb : (colorClassV G12 c12 b1).degree p12 = 0 := by
            dsimp only [b1]; omega
          have hcontra := two_step_extend_diff_diff hpv1 hpv2 h12 hw1p hv1w1 hw2p hv2w2 hw1v2 hw2v1
            honly1 honly2 c12 hc12 (a1 := b1) (b1 := c1) (a2 := b1) (b2 := c1)
            (opp2_ne c1) (opp2_ne c1)
            (by change (colorClassV G12 c12 b1).degree p12 ≤ 1; omega) hw1_le
            (by rw [if_pos rfl]; change (colorClassV G12 c12 b1).degree p12 + 1 ≤ 1; omega)
            (by rw [if_neg (by rintro ⟨h, _⟩; exact hne_w h)]; exact Nat.le_trans hw2_c1 (by omega))
          exact hmin.2.2.1 hcontra
        · have hp1 : (colorClassV G12 c12 c1).degree p12 = 1 := by omega
          by_cases hnr_p1 : ¬ (colorClassV G12 c12 c1).Reachable p12 w1_12
          · exact even24_pivot_case_c1_eq_c2_bichrom hmin.2.2.1 hp4 hpv1 hpv2 h12 hw1p hv1w1 hw2p hv2w2
              hne_w hw1v2 hw2v1 honly1 honly2 c12 hc12 c1 hp1 hw1_le hw2_c1 hnr_p1
          · push Not at hnr_p1
            have hnr_p2 : ¬ (colorClassV G12 c12 c1).Reachable p12 w2_12 := fun hr =>
              hnr_w12 (hnr_p1.symm.trans hr)
            let c12_s : Sym2 {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v1} : Set (Fin n))} //
                x ≠ ⟨v2, h12.symm⟩} → Fin 2 :=
              fun e => c12 (Sym2.map (induce_one_two_swap h12) e)
            let e_swap :
                {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v1} : Set (Fin n))} // x ≠ ⟨v2, h12.symm⟩} ≃
                {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} // x ≠ ⟨v1, h12⟩} :=
              induce_one_two_swap h12
            let G12_s := ((G.induce ({y : Fin n | y ≠ v1} : Set (Fin n))).induce
              ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v1} : Set (Fin n))} | x ≠ ⟨v2, h12.symm⟩} : Set _))
            have hc12_s : IsLinearColoringV G12_s c12_s := by
              rw [isLinearColoringV_iff_degree]
              intro i
              have hlin := (isLinearColoringV_iff_degree G12 c12).mp hc12 i
              let fHom : colorClassV G12_s c12_s i →g colorClassV G12 c12 i :=
                { toFun := e_swap
                  map_rel' := fun {_ _} h => by
                    rw [colorClassV_adj] at h ⊢; exact ⟨h.1, h.2⟩ }
              refine ⟨isAcyclic_of_inj_hom_e24 fHom e_swap.injective hlin.1, fun z => ?_⟩
              rw [degree_map_equiv_e24 e_swap (colorClassV G12_s c12_s i) (colorClassV G12 c12 i)
                (fun _ _ => by rw [colorClassV_adj, colorClassV_adj]; simp only [c12_s, e_swap, Sym2.map_mk]; exact Iff.rfl) z |>.symm]
              exact hlin.2 (e_swap z)
            have hp1_s : (colorClassV G12_s c12_s c1).degree
                ⟨⟨p, hpv1.ne⟩, fun h => hpv2.ne (congrArg Subtype.val h)⟩ = 1 := by
              have hdeq := degree_map_equiv_e24 e_swap (colorClassV G12_s c12_s c1) (colorClassV G12 c12 c1)
                (fun _ _ => by rw [colorClassV_adj, colorClassV_adj]; simp only [c12_s, e_swap, Sym2.map_mk]; exact Iff.rfl)
                ⟨⟨p, hpv1.ne⟩, fun h => hpv2.ne (congrArg Subtype.val h)⟩
              change (colorClassV G12 c12 c1).degree p12 = _ at hdeq; rw [← hdeq]; exact hp1
            have hw2_s : (colorClassV G12_s c12_s c1).degree
                ⟨⟨w2, hw2v1⟩, fun h => hv2w2.ne (congrArg Subtype.val h).symm⟩ ≤ 1 := by
              have hdeq := degree_map_equiv_e24 e_swap (colorClassV G12_s c12_s c1) (colorClassV G12 c12 c1)
                (fun _ _ => by rw [colorClassV_adj, colorClassV_adj]; simp only [c12_s, e_swap, Sym2.map_mk]; exact Iff.rfl)
                ⟨⟨w2, hw2v1⟩, fun h => hv2w2.ne (congrArg Subtype.val h).symm⟩
              change (colorClassV G12 c12 c1).degree w2_12 = _ at hdeq; rw [← hdeq]; exact hw2_c1
            have hw1_s : (colorClassV G12_s c12_s c1).degree
                ⟨⟨w1, hv1w1.ne.symm⟩, fun h => hw1v2 (congrArg Subtype.val h)⟩ ≤ 1 := by
              have hdeq := degree_map_equiv_e24 e_swap (colorClassV G12_s c12_s c1) (colorClassV G12 c12 c1)
                (fun _ _ => by rw [colorClassV_adj, colorClassV_adj]; simp only [c12_s, e_swap, Sym2.map_mk]; exact Iff.rfl)
                ⟨⟨w1, hv1w1.ne.symm⟩, fun h => hw1v2 (congrArg Subtype.val h)⟩
              change (colorClassV G12 c12 c1).degree w1_12 = _ at hdeq; rw [← hdeq]; exact hw1_le
            have hnr_s : ¬ (colorClassV G12_s c12_s c1).Reachable
                ⟨⟨p, hpv1.ne⟩, fun h => hpv2.ne (congrArg Subtype.val h)⟩
                ⟨⟨w2, hw2v1⟩, fun h => hv2w2.ne (congrArg Subtype.val h).symm⟩ := by
              rintro ⟨q⟩
              let fHom : colorClassV G12_s c12_s c1 →g colorClassV G12 c12 c1 :=
                { toFun := e_swap
                  map_rel' := fun {_ _} h => by rw [colorClassV_adj] at h ⊢; exact ⟨h.1, h.2⟩ }
              exact hnr_p2 (q.map fHom).reachable
            exact even24_pivot_case_c1_eq_c2_bichrom hmin.2.2.1 hp4 hpv2 hpv1 h12.symm
              hw2p hv2w2 hw1p hv1w1 (Ne.symm hne_w) hw2v1 hw1v2 honly2 honly1
              c12_s hc12_s c1 hp1_s hw2_s hw1_s hnr_s
    · have hp_sum := colorClassV_degree_add G12 c12 p12 c2
      by_cases hpc2 : (colorClassV G12 c12 c2).degree p12 ≤ 1
      · exact even24_pivot_case_c1_ne_c2 hmin.2.2.1 hp4 hpv1 hpv2 h12 hw1p hv1w1 hw2p hv2w2
          hne_w hw1v2 hw2v1 honly1 honly2 c12 hc12 hceq hw1_le hw2_le hpc2
      · have hpc1 : (colorClassV G12 c12 c1).degree p12 ≤ 1 := by
          have hopp : opp2 c2 = c1 := (fin2_ne_iff_eq_opp2.mp hceq).symm
          rw [← hopp]
          omega
        let e_swap :
            {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v1} : Set (Fin n))} // x ≠ ⟨v2, h12.symm⟩} ≃
            {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} // x ≠ ⟨v1, h12⟩} :=
          induce_one_two_swap h12
        let G12_s := ((G.induce ({y : Fin n | y ≠ v1} : Set (Fin n))).induce
          ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v1} : Set (Fin n))} | x ≠ ⟨v2, h12.symm⟩} : Set _))
        let c12_s : Sym2 _ → Fin 2 := fun e => c12 (Sym2.map e_swap e)
        have hc12_s : IsLinearColoringV G12_s c12_s := by
          rw [isLinearColoringV_iff_degree]
          intro i
          have hlin := (isLinearColoringV_iff_degree G12 c12).mp hc12 i
          let fHom : colorClassV G12_s c12_s i →g colorClassV G12 c12 i :=
            { toFun := e_swap
              map_rel' := fun {_ _} h => by rw [colorClassV_adj] at h ⊢; exact ⟨h.1, h.2⟩ }
          refine ⟨isAcyclic_of_inj_hom_e24 fHom e_swap.injective hlin.1, fun z => ?_⟩
          rw [degree_map_equiv_e24 e_swap (colorClassV G12_s c12_s i) (colorClassV G12 c12 i)
            (fun _ _ => by rw [colorClassV_adj, colorClassV_adj]; simp only [c12_s, e_swap, Sym2.map_mk]; exact Iff.rfl) z |>.symm]
          exact hlin.2 (e_swap z)
        have hw2_s : (colorClassV G12_s c12_s c2).degree
            ⟨⟨w2, hw2v1⟩, fun h => hv2w2.ne (congrArg Subtype.val h).symm⟩ ≤ 1 := by
          have hdeq := degree_map_equiv_e24 e_swap (colorClassV G12_s c12_s c2) (colorClassV G12 c12 c2)
            (fun _ _ => by rw [colorClassV_adj, colorClassV_adj]; simp only [c12_s, e_swap, Sym2.map_mk]; exact Iff.rfl)
            ⟨⟨w2, hw2v1⟩, fun h => hv2w2.ne (congrArg Subtype.val h).symm⟩
          change (colorClassV G12 c12 c2).degree w2_12 = _ at hdeq; rw [← hdeq]; exact hw2_le
        have hw1_s : (colorClassV G12_s c12_s c1).degree
            ⟨⟨w1, hv1w1.ne.symm⟩, fun h => hw1v2 (congrArg Subtype.val h)⟩ ≤ 1 := by
          have hdeq := degree_map_equiv_e24 e_swap (colorClassV G12_s c12_s c1) (colorClassV G12 c12 c1)
            (fun _ _ => by rw [colorClassV_adj, colorClassV_adj]; simp only [c12_s, e_swap, Sym2.map_mk]; exact Iff.rfl)
            ⟨⟨w1, hv1w1.ne.symm⟩, fun h => hw1v2 (congrArg Subtype.val h)⟩
          change (colorClassV G12 c12 c1).degree w1_12 = _ at hdeq; rw [← hdeq]; exact hw1_le
        have hp_s : (colorClassV G12_s c12_s c1).degree
            ⟨⟨p, hpv1.ne⟩, fun h => hpv2.ne (congrArg Subtype.val h)⟩ ≤ 1 := by
          have hdeq := degree_map_equiv_e24 e_swap (colorClassV G12_s c12_s c1) (colorClassV G12 c12 c1)
            (fun _ _ => by rw [colorClassV_adj, colorClassV_adj]; simp only [c12_s, e_swap, Sym2.map_mk]; exact Iff.rfl)
            ⟨⟨p, hpv1.ne⟩, fun h => hpv2.ne (congrArg Subtype.val h)⟩
          change (colorClassV G12 c12 c1).degree p12 = _ at hdeq; rw [← hdeq]; exact hpc1
        exact even24_pivot_case_c1_ne_c2 hmin.2.2.1 hp4 hpv2 hpv1 h12.symm hw2p hv2w2 hw1p hv1w1
          (Ne.symm hne_w) hw2v1 hw1v2 honly2 honly1 c12_s hc12_s (Ne.symm hceq) hw2_s hw1_s hp_s
  subst hw12
  have hnonadj := (even24_twinC4_nonadj_and_sub G hmin hp4 hw1_deg4 hv1 hv2 hpv1 hv1w1.symm
    hpv2 hv2w2.symm h12 hw1p.symm).1
  exact ⟨rfl, hnonadj, hw1_deg4⟩

/-- Every `IsMinEvenDeg24CE G` contains an induced non-adjacent Twin-C4 `(p, w, v1, v2)`. -/
theorem exists_pivot_twinC4_of_min_evenDeg24 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) :
    ∃ p w v1 v2 : Fin n,
      G.degree p = 4 ∧ G.degree w = 4 ∧ G.degree v1 = 2 ∧ G.degree v2 = 2 ∧
      G.Adj p v1 ∧ G.Adj w v1 ∧ G.Adj p v2 ∧ G.Adj w v2 ∧
      v1 ≠ v2 ∧ p ≠ w ∧ ¬ G.Adj p w := by
  have hpos : 0 < n := by
    by_contra hzero
    have hn0 : n = 0 := by omega
    subst hn0
    exact hmin.2.2.1 ⟨fun _ => 0, (isLinearColoringV_iff_degree G _).mpr fun _ =>
      ⟨fun v => v.elim0, fun v => v.elim0⟩⟩
  let V4 : Finset (Fin n) := Finset.univ.filter (fun v => G.degree v = 4)
  have hV4_ne : V4.Nonempty := by
    by_contra hV4_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hV4_empty
    have hall2 : ∀ x : Fin n, G.degree x = 2 := by
      intro x
      rcases hmin.2.1 x with h2 | h4
      · exact h2
      · exfalso
        have hm : x ∈ V4 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h4⟩
        rw [hV4_empty] at hm
        exact Finset.notMem_empty x hm
    let v0 : Fin n := ⟨0, hpos⟩
    have hv0_pos : 0 < (G.neighborFinset v0).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hall2 v0]
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hv0_pos
    rw [mem_neighborFinset] at hu
    exact min_evenDeg24_deg2_indep G hmin v0 u (hall2 v0) (hall2 u) hu
  obtain ⟨p, hpV4, hp_le⟩ := hmin.1 V4 hV4_ne
  have hp4 : G.degree p = 4 := (Finset.mem_filter.mp hpV4).2
  let P4 : Finset (Fin n) := V4.filter (G.Adj p)
  let P2 : Finset (Fin n) := (G.neighborFinset p).filter (fun z => G.degree z = 2)
  have hpart : G.neighborFinset p ⊆ P4 ∪ P2 := by
    intro z hz
    rw [mem_neighborFinset] at hz
    rw [Finset.mem_union]
    rcases hmin.2.1 z with hz2 | hz4
    · exact Or.inr (Finset.mem_filter.mpr ⟨(mem_neighborFinset G p z).mpr hz, hz2⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz4⟩, hz⟩)
  have hcard_p : 4 ≤ P4.card + P2.card := by
    have h1 := (Finset.card_le_card hpart).trans (Finset.card_union_le P4 P2)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hp4] at h1
    exact h1
  have hP4_le : P4.card ≤ 2 := hp_le
  have hP2_ge2 : 2 ≤ P2.card := by omega
  obtain ⟨v1, hv1P, v2, hv2P, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < P2.card)
  rw [Finset.mem_filter, mem_neighborFinset] at hv1P hv2P
  have hex_w1 : ∃ w1 : Fin n, w1 ≠ p ∧ G.Adj v1 w1 := by
    have h1 : ((G.neighborFinset v1).erase p).card = 1 := by
      have hpm : p ∈ G.neighborFinset v1 := (mem_neighborFinset G v1 p).mpr hv1P.1.symm
      rw [Finset.card_erase_of_mem hpm, SimpleGraph.card_neighborFinset_eq_degree, hv1P.2]
    obtain ⟨w1, hw1_eq⟩ := Finset.card_eq_one.mp h1
    have hw1_mem : w1 ∈ (G.neighborFinset v1).erase p := hw1_eq ▸ Finset.mem_singleton_self w1
    obtain ⟨hwp, hvw⟩ := Finset.mem_erase.mp hw1_mem
    exact ⟨w1, hwp, (mem_neighborFinset G v1 w1).mp hvw⟩
  have hex_w2 : ∃ w2 : Fin n, w2 ≠ p ∧ G.Adj v2 w2 := by
    have h2 : ((G.neighborFinset v2).erase p).card = 1 := by
      have hpm : p ∈ G.neighborFinset v2 := (mem_neighborFinset G v2 p).mpr hv2P.1.symm
      rw [Finset.card_erase_of_mem hpm, SimpleGraph.card_neighborFinset_eq_degree, hv2P.2]
    obtain ⟨w2, hw2_eq⟩ := Finset.card_eq_one.mp h2
    have hw2_mem : w2 ∈ (G.neighborFinset v2).erase p := hw2_eq ▸ Finset.mem_singleton_self w2
    obtain ⟨hwp, hvw⟩ := Finset.mem_erase.mp hw2_mem
    exact ⟨w2, hwp, (mem_neighborFinset G v2 w2).mp hvw⟩
  obtain ⟨w1, hw1p, hv1w1⟩ := hex_w1
  obtain ⟨w2, hw2p, hv2w2⟩ := hex_w2
  obtain ⟨rfl, hnpw, hw4⟩ := min_evenDeg24_pivot_twinC4 G hmin hp4 hv1P.2 hv2P.2
    hv1P.1 hv2P.1 h12 hw1p hv1w1 hw2p hv2w2
  exact ⟨p, w1, v1, v2, hp4, hw4, hv1P.2, hv2P.2, hv1P.1, hv1w1.symm, hv2P.1, hv2w2.symm,
    h12, hw1p.symm, hnpw⟩

end TwinC4Elimination

section CycleOneAndReduction

/-- Every `IsMinEvenDeg24CE G` possesses a sub-2-regular coloring with one acyclic color class `a`
and a single monochromatic 4-cycle `p - v1 - w - v2 - p` in color `1 - a`. -/
theorem min_evenDeg24_exists_c0_eq_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) :
    ∃ (c : Sym2 (Fin n) → Fin 2) (a : Fin 2) (p w v1 v2 : Fin n),
      p ≠ w ∧ v1 ≠ v2 ∧ ¬ G.Adj p w ∧
      (∀ i : Fin 2, ∀ v : Fin n, (colorClassV G c i).degree v ≤ 2) ∧
      (colorClassV G c a).IsAcyclic ∧
      (∃ cyc : (colorClassV G c (1 - a)).Walk p p, cyc.IsCycle ∧
        cyc.support = [p, v1, w, v2, p]) ∧
      (∀ {u : Fin n} (q : (colorClassV G c (1 - a)).Walk u u), q.IsCycle →
        ∀ x ∈ q.support, x = p ∨ x = w ∨ x = v1 ∨ x = v2) := by
  obtain ⟨p, w, v1, v2, hp4, hw4, hv1, hv2, hpv1, hwv1, hpv2, hwv2, h12, hpw, hnpw⟩ :=
    exists_pivot_twinC4_of_min_evenDeg24 G hmin
  obtain ⟨_, hdeg12, heven12⟩ :=
    even24_twinC4_nonadj_and_sub G hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
  let S1 : Set (Fin n) := {y : Fin n | y ≠ v2}
  let V1 := {y : Fin n // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let S12 : Set V1 := {x : V1 | x ≠ v1_1}
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have hcard12 : Fintype.card V12 < n :=
    lt_of_lt_of_eq
      (Fintype.card_lt_of_injective_of_notMem (b := v2) (fun x : V12 => x.1.1)
        (fun _ _ h => Subtype.ext (Subtype.ext h)) fun ⟨x, hx⟩ => x.1.2 hx)
      (Fintype.card_fin n)
  obtain ⟨c12, hc12⟩ := hasTwoLF_of_min_sub hmin G12 hcard12 hdeg12 heven12
  obtain ⟨a, hp_a2, hw_a2⟩ :=
    even24_twinC4_forced_same_mono hmin.2.2.1 hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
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
  let c1_ext := extendColoring v1_1 c12 (fun _ => 1 - a)
  let c := extendColoring v2 c1_ext (fun _ => 1 - a)
  have hc12_deg := (isLinearColoringV_iff_degree G12 c12).mp hc12
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hp_a2' : (colorClassV G12 c12 a).degree p12 = 2 := hp_a2
  have hw_a2' : (colorClassV G12 c12 a).degree w12 = 2 := hw_a2
  have h1sub_eq : 1 - a = opp2 a := by fin_cases a <;> decide
  have hp_b0 : (colorClassV G12 c12 (1 - a)).degree p12 = 0 := by
    rw [h1sub_eq]
    have := colorClassV_degree_add G12 c12 p12 a
    omega
  have hw_b0 : (colorClassV G12 c12 (1 - a)).degree w12 = 0 := by
    rw [h1sub_eq]
    have := colorClassV_degree_add G12 c12 w12 a
    omega
  have hsub_a_G1 : colorClassV G1 c1_ext a ≤ liftSubgraph v1_1 (colorClassV G12 c12 a) :=
    colorClassV_extend_le_lift G1 v1_1 c12 (fun _ => 1 - a) a
      (fun _ _ h => by rw [h1sub_eq] at h; exact opp2_ne a h)
  have hacyc_a_G1 : (colorClassV G1 c1_ext a).IsAcyclic :=
    (liftSubgraph_isAcyclic v1_1 (hc12_deg a).1).anti hsub_a_G1
  have hsub_a_G : colorClassV G c a ≤ liftSubgraph v2 (colorClassV G1 c1_ext a) :=
    colorClassV_extend_le_lift G v2 c1_ext (fun _ => 1 - a) a
      (fun _ _ h => by rw [h1sub_eq] at h; exact opp2_ne a h)
  have hacyc_a_G : (colorClassV G c a).IsAcyclic :=
    (liftSubgraph_isAcyclic v2 hacyc_a_G1).anti hsub_a_G
  have hsub_deg : ∀ i : Fin 2, ∀ v : Fin n, (colorClassV G c i).degree v ≤ 2 := by
    intro i v
    by_cases hv_eq2 : v = v2
    · subst hv_eq2
      refine (degree_le_of_le (colorClassV_le G c i) v).trans ?_
      omega
    · have hc_deg_ne2 := degree_colorClassV_extendColoring_ne G v2 c1_ext (fun _ => 1 - a) i hv_eq2
      change (colorClassV G c i).degree v =
        (colorClassV G1 c1_ext i).degree ⟨v, hv_eq2⟩ +
          (if G.Adj v2 v ∧ 1 - a = i then 1 else 0) at hc_deg_ne2
      by_cases hv_eq1 : (⟨v, hv_eq2⟩ : V1) = v1_1
      · have hv_v1 : v = v1 := congrArg Subtype.val hv_eq1
        have hnv12 : ¬ G.Adj v2 v := fun h =>
          min_evenDeg24_deg2_indep G hmin v2 v1 hv2 hv1 (hv_v1 ▸ h)
        have hdeg_v1 : (colorClassV G1 c1_ext i).degree v1_1 ≤ 2 :=
          (degree_le_of_le (colorClassV_le G1 c1_ext i) v1_1).trans
            ((degree_induce_le G S1 v1_1).trans (le_of_eq hv1))
        rw [hv_eq1, if_neg (fun h => hnv12 h.1), Nat.add_zero] at hc_deg_ne2
        omega
      · have hc_deg_ne1 := degree_colorClassV_extendColoring_ne G1 v1_1 c12 (fun _ => 1 - a) i hv_eq1
        change (colorClassV G1 c1_ext i).degree ⟨v, hv_eq2⟩ =
          (colorClassV G12 c12 i).degree ⟨⟨v, hv_eq2⟩, hv_eq1⟩ +
            (if G1.Adj v1_1 ⟨v, hv_eq2⟩ ∧ 1 - a = i then 1 else 0) at hc_deg_ne1
        by_cases hvp : v = p
        · have h12eq : (⟨⟨v, hv_eq2⟩, hv_eq1⟩ : V12) = p12 := Subtype.ext (Subtype.ext hvp)
          rw [h12eq] at hc_deg_ne1
          by_cases hi : i = a
          · subst hi
            have hne : 1 - i ≠ i := by rw [h1sub_eq]; exact opp2_ne i
            rw [if_neg (fun h => hne h.2), Nat.add_zero] at hc_deg_ne1 hc_deg_ne2
            omega
          · have hi_eq : i = 1 - a := by rw [h1sub_eq]; exact fin2_ne_iff_eq_opp2.mp hi
            subst hi_eq
            split_ifs at hc_deg_ne1 hc_deg_ne2 <;> omega
        · by_cases hvw : v = w
          · have h12eq : (⟨⟨v, hv_eq2⟩, hv_eq1⟩ : V12) = w12 := Subtype.ext (Subtype.ext hvw)
            rw [h12eq] at hc_deg_ne1
            by_cases hi : i = a
            · subst hi
              have hne : 1 - i ≠ i := by rw [h1sub_eq]; exact opp2_ne i
              rw [if_neg (fun h => hne h.2), Nat.add_zero] at hc_deg_ne1 hc_deg_ne2
              omega
            · have hi_eq : i = 1 - a := by rw [h1sub_eq]; exact fin2_ne_iff_eq_opp2.mp hi
              subst hi_eq
              split_ifs at hc_deg_ne1 hc_deg_ne2 <;> omega
          · have hn1 : ¬ G1.Adj v1_1 ⟨v, hv_eq2⟩ := fun h =>
              (honly1 v h).elim hvp hvw
            have hn2 : ¬ G.Adj v2 v := fun h =>
              (honly2 v h).elim hvp hvw
            simp [hn1] at hc_deg_ne1
            simp [hn2] at hc_deg_ne2
            rw [hc_deg_ne2, hc_deg_ne1]
            exact (hc12_deg i).2 _
  let Hc := colorClassV G c (1 - a)
  have hc_edges : Hc.Adj p v1 ∧ Hc.Adj v1 w ∧ Hc.Adj w v2 ∧ Hc.Adj v2 p := by
    refine ⟨(colorClassV_adj _ _ _ _ _).mpr ⟨hpv1, ?_⟩,
            (colorClassV_adj _ _ _ _ _).mpr ⟨hwv1.symm, ?_⟩,
            (colorClassV_adj _ _ _ _ _).mpr ⟨hwv2, ?_⟩,
            (colorClassV_adj _ _ _ _ _).mpr ⟨hpv2.symm, ?_⟩⟩
    · dsimp only [c, c1_ext]
      rw [extendColoring_ne v2 p v1 _ _ hpv2.ne h12]
      exact extendColoring_self_right v1_1 p1 c12 (fun _ => 1 - a)
    · dsimp only [c, c1_ext]
      rw [extendColoring_ne v2 v1 w _ _ h12 hwv2.ne]
      exact extendColoring_self_left v1_1 w1 c12 (fun _ => 1 - a)
    · exact extendColoring_self_right v2 w c1_ext (fun _ => 1 - a)
    · exact extendColoring_self_left v2 p c1_ext (fun _ => 1 - a)
  let cyc : Hc.Walk p p :=
    Walk.cons hc_edges.1 (Walk.cons hc_edges.2.1 (Walk.cons hc_edges.2.2.1
      (Walk.cons hc_edges.2.2.2 Walk.nil)))
  have hcyc_isCyc : cyc.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, by simp [cyc], ?_⟩
    · simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hpv1.ne h1; exact hpw h1]
      · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hpw h1; exact hpv2.ne h1]
      · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hpv2.ne h1; exact h12 h2]
      · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hwv1.ne.symm h1; exact h12 h1]
      · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h12 h1; exact hpv1.ne.symm h1]
      · intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hwv2.ne h1; exact hpw.symm h1]
    · simp only [cyc, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hwv1.ne.symm, h12, hpv1.ne.symm⟩, ⟨hwv2.ne, hpw.symm⟩, hpv2.ne.symm⟩
  have honly_b_pw : ∀ z : Fin n, Hc.Adj p z → z = v1 ∨ z = v2 := by
    intro z hz
    rw [colorClassV_adj] at hz
    by_cases hz2 : z = v2
    · exact Or.inr hz2
    · by_cases hz1 : z = v1
      · exact Or.inl hz1
      · exfalso
        have hc_eq : c s(p, z) = c12 s(p12, ⟨⟨z, hz2⟩, fun h => hz1 (congrArg Subtype.val h)⟩) := by
          dsimp only [c, c1_ext]
          rw [extendColoring_ne v2 p z _ _ hpv2.ne hz2]
          exact extendColoring_ne v1_1 p1 ⟨z, hz2⟩ c12 _
            (fun h => hpv1.ne (congrArg Subtype.val h)) (fun h => hz1 (congrArg Subtype.val h))
        have hadj12 : (colorClassV G12 c12 (1 - a)).Adj p12
            ⟨⟨z, hz2⟩, fun h => hz1 (congrArg Subtype.val h)⟩ := by
          rw [colorClassV_adj]
          exact ⟨hz.1, hc_eq ▸ hz.2⟩
        have hpos := Finset.card_pos.mpr ⟨_, (mem_neighborFinset _ _ _).mpr hadj12⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree, hp_b0] at hpos
        omega
  have honly_b_w : ∀ z : Fin n, Hc.Adj w z → z = v1 ∨ z = v2 := by
    intro z hz
    rw [colorClassV_adj] at hz
    by_cases hz2 : z = v2
    · exact Or.inr hz2
    · by_cases hz1 : z = v1
      · exact Or.inl hz1
      · exfalso
        have hc_eq : c s(w, z) = c12 s(w12, ⟨⟨z, hz2⟩, fun h => hz1 (congrArg Subtype.val h)⟩) := by
          dsimp only [c, c1_ext]
          rw [extendColoring_ne v2 w z _ _ hwv2.ne hz2]
          exact extendColoring_ne v1_1 w1 ⟨z, hz2⟩ c12 _
            (fun h => hwv1.ne (congrArg Subtype.val h)) (fun h => hz1 (congrArg Subtype.val h))
        have hadj12 : (colorClassV G12 c12 (1 - a)).Adj w12
            ⟨⟨z, hz2⟩, fun h => hz1 (congrArg Subtype.val h)⟩ := by
          rw [colorClassV_adj]
          exact ⟨hz.1, hc_eq ▸ hz.2⟩
        have hpos := Finset.card_pos.mpr ⟨_, (mem_neighborFinset _ _ _).mpr hadj12⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree, hw_b0] at hpos
        omega
  have hno_cross : ∀ {x y : Fin n}, Hc.Adj x y →
      ((x = p ∨ x = w ∨ x = v1 ∨ x = v2) ↔ (y = p ∨ y = w ∨ y = v1 ∨ y = v2)) := by
    have hstep : ∀ {x y : Fin n}, Hc.Adj x y →
        (x = p ∨ x = w ∨ x = v1 ∨ x = v2) → (y = p ∨ y = w ∨ y = v1 ∨ y = v2) := by
      intro x y hxy hx
      rcases hx with rfl | rfl | rfl | rfl
      · rcases honly_b_pw y hxy with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rcases honly_b_w y hxy with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rcases honly1 y ((colorClassV_adj _ _ _ _ _).mp hxy).1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases honly2 y ((colorClassV_adj _ _ _ _ _).mp hxy).1 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    intro x y hxy
    exact ⟨hstep hxy, hstep hxy.symm⟩
  have hcyc_sub : ∀ {u : Fin n} (q : Hc.Walk u u), q.IsCycle →
      ∀ x ∈ q.support, x = p ∨ x = w ∨ x = v1 ∨ x = v2 := by
    intro u q hq
    by_contra hnot
    push Not at hnot
    obtain ⟨x0, hx0_supp, hx0_out⟩ := hnot
    have hall_out : ∀ y ∈ q.support, ¬ (y = p ∨ y = w ∨ y = v1 ∨ y = v2) := by
      -- Walk connectivity on `q`: since `x0` is out, by `hno_cross` every `y ∈ q.support` is out
      have hwalk_out : ∀ {a0 b0 : Fin n} (r : Hc.Walk a0 b0),
          (¬ (a0 = p ∨ a0 = w ∨ a0 = v1 ∨ a0 = v2) → ∀ y ∈ r.support, ¬ (y = p ∨ y = w ∨ y = v1 ∨ y = v2)) ∧
          (∀ y ∈ r.support, ¬ (y = p ∨ y = w ∨ y = v1 ∨ y = v2) → ∀ z ∈ r.support, ¬ (z = p ∨ z = w ∨ z = v1 ∨ z = v2)) := by
        intro a0 b0 r
        induction r with
        | nil =>
          refine ⟨fun ha y hy => ?_, fun y hy hyo z hz => ?_⟩
          · rw [Walk.support_nil, List.mem_singleton] at hy
            rwa [hy]
          · rw [Walk.support_nil, List.mem_singleton] at hy hz
            rw [hz, ← hy]
            exact hyo
        | @cons a0 c0 b0 h rq ih =>
          constructor
          · intro ha y hy
            rw [Walk.support_cons, List.mem_cons] at hy
            rcases hy with rfl | hyr
            · exact ha
            · have hc : ¬ (c0 = p ∨ c0 = w ∨ c0 = v1 ∨ c0 = v2) := fun hc => ha ((hno_cross h).mpr hc)
              exact ih.1 hc y hyr
          · intro y hy hyo z hz
            rw [Walk.support_cons, List.mem_cons] at hy hz
            rcases hy with rfl | hyr
            · rcases hz with rfl | hzr
              · exact hyo
              · exact ih.1 (fun hc => hyo ((hno_cross h).mpr hc)) z hzr
            · have hc : ¬ (c0 = p ∨ c0 = w ∨ c0 = v1 ∨ c0 = v2) := ih.2 y hyr hyo c0 (Walk.start_mem_support rq)
              have ha : ¬ (a0 = p ∨ a0 = w ∨ a0 = v1 ∨ a0 = v2) := fun ha => hc ((hno_cross h).mp ha)
              rcases hz with rfl | hzr
              · exact ha
              · exact ih.1 hc z hzr
      have hx0_neg : ¬ (x0 = p ∨ x0 = w ∨ x0 = v1 ∨ x0 = v2) :=
        fun h => h.elim hx0_out.1 fun h => h.elim hx0_out.2.1 fun h => h.elim hx0_out.2.2.1 hx0_out.2.2.2
      exact fun y hy => (hwalk_out q).2 x0 hx0_supp hx0_neg y hy
    have hmem12 : ∀ y ∈ q.support, y ∈ {z : Fin n | z ≠ v2 ∧ z ≠ v1} := by
      intro y hy
      have ho := hall_out y hy
      exact ⟨fun h => ho (Or.inr (Or.inr (Or.inr h))), fun h => ho (Or.inr (Or.inr (Or.inl h)))⟩
    have hmem1 : ∀ y ∈ q.support, y ∈ S1 := fun y hy => (hmem12 y hy).1
    let q1 := q.induce S1 hmem1
    have hmem1_v1 : ∀ y ∈ q1.support, y ∈ S12 := by
      intro y hy
      have hyq : y.1 ∈ q.support := by
        have hmap : y.1 ∈ (q1.map (Embedding.induce S1).toHom).support := by
          rw [Walk.support_map]
          exact List.mem_map.mpr ⟨y, hy, rfl⟩
        have hsupp : (q1.map (Embedding.induce S1).toHom).support = q.support :=
          congrArg Walk.support (Walk.map_induce q hmem1)
        exact hsupp ▸ hmap
      exact fun h => (hmem12 y.1 hyq).2 (congrArg Subtype.val h)
    let q12 := q1.induce S12 hmem1_v1
    have hq1_map : q1.map (Embedding.induce S1).toHom = q := Walk.map_induce q hmem1
    have hq1_cyc : q1.IsCycle := isCycle_of_map_inj (Embedding.induce S1).toHom Subtype.val_injective (hq1_map.symm ▸ hq)
    have hq12_map : q12.map (Embedding.induce S12).toHom = q1 := Walk.map_induce q1 hmem1_v1
    have hq12_cyc : q12.IsCycle := isCycle_of_map_inj (Embedding.induce S12).toHom Subtype.val_injective (hq12_map.symm ▸ hq1_cyc)
    let f12 : (Hc.induce S1).induce S12 →g colorClassV G12 c12 (1 - a) :=
      { toFun := fun x => x
        map_rel' := fun {x y} hxy => by
          change Hc.Adj x.1.1 y.1.1 at hxy
          rw [colorClassV_adj] at hxy ⊢
          refine ⟨hxy.1, ?_⟩
          have hx2 : x.1.1 ≠ v2 := x.1.2
          have hy2 : y.1.1 ≠ v2 := y.1.2
          have hceq : c s(x.1.1, y.1.1) = c12 s(x, y) := by
            dsimp only [c, c1_ext]
            rw [extendColoring_ne v2 x.1.1 y.1.1 _ _ hx2 hy2]
            exact extendColoring_ne v1_1 x.1 y.1 c12 _ x.2 y.2
          exact hceq ▸ hxy.2 }
    have hf12_inj : Function.Injective f12 := fun _ _ h => h
    exact isAcyclic_of_inj_hom_e24 f12 hf12_inj (hc12_deg (1 - a)).1 q12 hq12_cyc
  exact ⟨c, a, p, w, v1, v2, hpw, h12, hnpw, hsub_deg, hacyc_a_G, ⟨cyc, hcyc_isCyc, by simp [cyc]⟩,
    hcyc_sub⟩

/-- Reduction from `EvenDeg24I1Prop` to `EvenDeg24Prop`. -/
theorem even24Prop_of_I1 (hI1 : EvenDeg24I1Prop) : EvenDeg24Prop := by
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
  obtain ⟨p, w, v1, v2, hp4, hw4, hv1, hv2, hpv1, hwv1, hpv2, hwv2, h12, hpw, _⟩ :=
    exists_pivot_twinC4_of_min_evenDeg24 G hmin
  obtain ⟨_, hdeg12, heven12⟩ :=
    even24_twinC4_nonadj_and_sub G hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
  let S1 := ({y : Fin n | y ≠ v2} : Set (Fin n))
  let V1 := {y : Fin n // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let S12 := ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let m := Fintype.card V12
  let e : V12 ≃ Fin m := Fintype.equivFin V12
  let Gm : SimpleGraph (Fin m) := G12.comap e.symm
  have hadj : ∀ u1 u2, Gm.Adj (e u1) (e u2) ↔ G12.Adj u1 u2 := fun u1 u2 => by simp [Gm]
  have hdeg_Gm : IsDegenerateV Gm 2 := isDegenerateV_map_equiv e G12 Gm hadj hdeg12
  have heven_Gm : IsEvenDeg24 Gm := fun y => by
    rw [← e.apply_symm_apply y, degree_map_equiv_e24 e G12 Gm hadj (e.symm y)]
    exact heven12 (e.symm y)
  have hcard12 : m < n :=
    lt_of_lt_of_eq
      (Fintype.card_lt_of_injective_of_notMem (b := v2) (fun x : V12 => x.1.1)
        (fun _ _ h => Subtype.ext (Subtype.ext h)) fun ⟨x, hx⟩ => x.1.2 hx)
      (Fintype.card_fin n)
  have hhas_Gm : HasTwoLF Gm := hmin.2.2.2 m Gm hcard12 hdeg_Gm heven_Gm
  have hp_Gm_deg : Gm.degree (e p12) = 2 := by
    rw [degree_map_equiv_e24 e G12 Gm hadj p12]
    exact degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  obtain ⟨cm, hcm, hp_bichrom⟩ := hI1 m Gm hdeg_Gm heven_Gm hhas_Gm (e p12) hp_Gm_deg
  let c12 : Sym2 V12 → Fin 2 := fun s => cm (Sym2.map e s)
  have hc12 : IsLinearColoringV G12 c12 := by
    rw [isLinearColoringV_iff_degree] at hcm ⊢
    intro i
    let fHom : colorClassV G12 c12 i →g colorClassV Gm cm i :=
      { toFun := e, map_rel' := fun {_ _} h => by rw [colorClassV_adj] at h ⊢; exact ⟨(hadj _ _).mpr h.1, h.2⟩ }
    refine ⟨isAcyclic_of_inj_hom_e24 fHom e.injective (hcm i).1, fun z => ?_⟩
    have hdeq := degree_map_equiv_e24 e (colorClassV G12 c12 i) (colorClassV Gm cm i)
      (fun u1 u2 => by simp [colorClassV_adj, hadj u1 u2, c12]) z
    rw [← hdeq]
    exact (hcm i).2 (e z)
  obtain ⟨a, hp_a2, _⟩ :=
    even24_twinC4_forced_same_mono hmin.2.2.1 hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
  have hp_mono_Gm : (colorClassV Gm cm a).degree (e p12) = 2 := by
    have hdeq := degree_map_equiv_e24 e (colorClassV G12 c12 a) (colorClassV Gm cm a)
      (fun u1 u2 => by simp [colorClassV_adj, hadj u1 u2, c12]) p12
    exact hdeq.trans hp_a2
  have hp_eq1 := hp_bichrom a
  omega

end CycleOneAndReduction

end Arxiv200706066Even24MinCECore
