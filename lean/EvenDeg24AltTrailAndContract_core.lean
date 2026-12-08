import EvenDeg24MinCE_core
import MaximalTwoDegenerate_core
import MinimalCounterexampleSparse23_core
import EvenDeg24MatchingNBM_core

/-!
Phase 24 Milestone 24.1 -- Alternating-Trail Kempe Reconfiguration Library,
Min-CE Edge & `|V_2| >= 4` Bounds, Unconditional Twin-C4 4-to-1 Contraction (`twinC4ContractGraph`),
and Complementary Common-Outer-Neighbor `H_z` Reduction (`EvenDeg24AltTrailAndContract_core`).

1. Alternating-Trail Kempe Reconfiguration:
   - `IsAltWalk`, `altEndColor`, `flipEdgeColor`, `flipWalkColor`
   - `flipEdgeColor_deg_int` & `flipAltTrail_deg_int` (telescoping endpoint-only degree delta on `Z`)
   - `flipAltTrail_closed_even_deg`, `flipAltTrail_closed_odd_sub2reg`, `flipAltTrail_open_sub2reg`
   - `twinC4_extend_of_G12_altTrail_repair` & `min_evenDeg24_G12_no_altTrail_repair`
2. Minimal `{2, 4}`-Regular Counterexample Bounds:
   - `min_evenDeg24_edge_card_le_two_n_sub_four` (`G.edgeFinset.card <= 2 * n - 4`)
   - `min_evenDeg24_v2_card_ge_four` (`4 <= |V_2(G)|`)
3. Unconditional 4-to-1 Twin-C4 Contraction (`twinC4ContractGraph`):
   - `twinC4ContractGraph_card_lt`, `twinC4ContractGraph_isEvenDeg24`
   - `twinC4_contract_extend_V` & `min_evenDeg24_no_twodeg_twinC4_contract`
4. Complementary Common-Outer-Neighbor `H_z` Reduction:
   - `twinC4_common_nbr_star_isDeg_and_even24`
   - `twinC4_common_nbr_star_extend_V` & `min_evenDeg24_common_nbr_star_opp_mono`
-/

namespace Arxiv200706066Even24AltContractCore

open SimpleGraph Finset Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElimCore Arxiv200706066MaxCore Arxiv200706066Sparse23Core
  Arxiv200706066Even24MinCECore Arxiv200706066Even24PivotCore

section SharedLocalHelpers

private lemma isDegenerateV_map_equiv_p24 {U W : Type} [Fintype U] [Fintype W]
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

private lemma degree_map_equiv_p24 {U W : Type} [Fintype U] [Fintype W]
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
  · intro _ _ _ _ h12
    exact e.symm.injective h12
  · intro u' hu'
    rw [mem_neighborFinset] at hu'
    refine ⟨e u', (mem_neighborFinset G (e u) (e u')).mpr ((hadj u u').mpr hu'),
      e.symm_apply_apply u'⟩

private lemma isAcyclic_of_inj_hom_p24 {U W : Type} {H : SimpleGraph U} {G : SimpleGraph W}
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

private lemma hasTwoLF_transport_equiv_p24 {U W : Type} [Fintype U] [DecidableEq U]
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
  refine ⟨isAcyclic_of_inj_hom_p24 fHom e.injective (hcG i).1, fun u => ?_⟩
  have hle : (colorClassV H cH i).degree u ≤ (colorClassV G cG i).degree (e u) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
    intro z hz
    rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hz ⊢
    exact ⟨(hadj u z).mpr hz.1, hz.2⟩
  exact hle.trans ((hcG i).2 (e u))

private lemma hasTwoLF_of_min_sub_p24 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G)
    {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (hlt : Fintype.card U < n) (hdegH : IsDegenerateV H 2) (hevenH : IsEvenDeg24 H) :
    HasTwoLF H := by
  let m := Fintype.card U
  let e : U ≃ Fin m := Fintype.equivFin U
  let Hm : SimpleGraph (Fin m) := H.comap e.symm
  have hadj : ∀ u1 u2, Hm.Adj (e u1) (e u2) ↔ H.Adj u1 u2 := fun u1 u2 => by simp [Hm]
  have hdegHm : IsDegenerateV Hm 2 := isDegenerateV_map_equiv_p24 e H Hm hadj hdegH
  have hevenHm : IsEvenDeg24 Hm := fun y => by
    rw [← e.apply_symm_apply y, degree_map_equiv_p24 e H Hm hadj (e.symm y)]
    exact hevenH (e.symm y)
  exact hasTwoLF_transport_equiv_p24 e H Hm hadj (hmin.2.2.2 m Hm hlt hdegHm hevenHm)

private lemma starGraph_degree_none_eq_p24 {U : Type} [Fintype U] [DecidableEq U]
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

private lemma starGraph_degree_some_eq_p24 {U : Type} [Fintype U] [DecidableEq U]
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

private lemma isLinearColoringV_of_starGraph_p24 {U : Type} [Fintype U] [DecidableEq U]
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
  refine ⟨isAcyclic_of_inj_hom_p24 fHom (Option.some_injective _) (hlin i).1, fun z => ?_⟩
  have hle : (colorClassV H cH i).degree z ≤ (colorClassV (starGraph H a b) cstar i).degree (some z) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn some ?_ (Option.some_injective U).injOn
    intro w hw
    rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hw ⊢
    exact ⟨hw.1, hw.2⟩
  exact hle.trans ((hlin i).2 (some z))

private lemma exists_two_adj_mem_support_of_cycle {V : Type} [DecidableEq V] {K : SimpleGraph V}
    {u0 z : V} (q : K.Walk u0 u0) (hq : q.IsCycle) (hz : z ∈ q.support) :
    ∃ a1 a2 : V, a1 ∈ q.support ∧ a2 ∈ q.support ∧ a1 ≠ a2 ∧ K.Adj z a1 ∧ K.Adj z a2 := by
  let q' := q.rotate z hz
  have hq' : q'.IsCycle := hq.rotate hz
  have hlen : 3 ≤ q'.length := hq'.three_le_length
  cases hq_eq : q' with
  | nil => simp [hq_eq] at hlen
  | @cons _ a1 _ hza1 r1 =>
    have hr1_len : 2 ≤ r1.length := by
      rw [hq_eq] at hlen
      simp only [Walk.length_cons] at hlen
      omega
    have hr1_rev_len : 2 ≤ r1.reverse.length := by simpa using hr1_len
    cases hrev_eq : r1.reverse with
    | nil => simp [hrev_eq] at hr1_rev_len
    | @cons _ a2 _ hza2 r2 =>
      have hr1_form : r1 = r2.reverse.append (Walk.cons hza2.symm Walk.nil) := by
        have h := congrArg Walk.reverse hrev_eq
        simpa [Walk.reverse_reverse, Walk.reverse_cons] using h
      have hq'_edges : q'.edges = s(z, a1) :: (r2.reverse.edges ++ [s(a2, z)]) := by
        rw [hq_eq, Walk.edges_cons, hr1_form, Walk.edges_append]
        simp
      have hnd : (s(z, a1) :: (r2.reverse.edges ++ [s(a2, z)])).Nodup := by
        rw [← hq'_edges]
        exact hq'.isTrail.edges_nodup
      have hne_e : s(z, a1) ≠ s(a2, z) := fun h => by
        have hmem : s(z, a1) ∈ r2.reverse.edges ++ [s(a2, z)] := by simp [h]
        exact (List.nodup_cons.mp hnd).1 hmem
      have ha12 : a1 ≠ a2 := fun h => by
        subst h
        exact hne_e Sym2.eq_swap
      have ha1_q' : a1 ∈ q'.support.tail := by
        rw [hq_eq, Walk.support_cons, List.tail_cons]
        exact Walk.start_mem_support r1
      have ha2_q' : a2 ∈ q'.support.tail := by
        rw [hq_eq, Walk.support_cons, hr1_form, Walk.support_append, List.tail_cons]
        refine List.mem_append_left _ ?_
        exact Walk.end_mem_support r2.reverse
      rw [(q.support_rotate z hz).perm.mem_iff] at ha1_q' ha2_q'
      exact ⟨a1, a2, List.mem_of_mem_tail ha1_q', List.mem_of_mem_tail ha2_q', ha12, hza1, hza2⟩

private lemma not_mem_cycle_of_nbrs_subset {V : Type} [DecidableEq V] {K : SimpleGraph V}
    {u0 z y : V} (q : K.Walk u0 u0) (hq : q.IsCycle)
    (hbad : ∀ b : V, K.Adj z b → b ∈ q.support → b = y) :
    z ∉ q.support := by
  intro hz
  obtain ⟨a1, a2, ha1, ha2, hne, hadj1, hadj2⟩ := exists_two_adj_mem_support_of_cycle q hq hz
  exact hne ((hbad a1 hadj1 ha1).trans (hbad a2 hadj2 ha2).symm)

private lemma not_mem_cycle_of_nbrs_zero {V : Type} [DecidableEq V] {K : SimpleGraph V}
    {u0 z : V} (q : K.Walk u0 u0) (hq : q.IsCycle)
    (hno : ∀ b : V, K.Adj z b → b ∉ q.support) :
    z ∉ q.support := by
  intro hz
  obtain ⟨a1, _, ha1, _, _, hadj1, _⟩ := exists_two_adj_mem_support_of_cycle q hq hz
  exact hno a1 hadj1 ha1

private lemma not_mem_cycle_of_nbrs_pair_bad {V : Type} [DecidableEq V] {K : SimpleGraph V}
    {u0 z y1 y2 : V} (q : K.Walk u0 u0) (hq : q.IsCycle)
    (honly : ∀ b : V, K.Adj z b → b = y1 ∨ b = y2)
    (hy1 : y1 ∉ q.support) (hy2 : y2 ∉ q.support) :
    z ∉ q.support :=
  not_mem_cycle_of_nbrs_zero q hq fun b hb hmem => by
    rcases honly b hb with rfl | rfl <;> contradiction

private lemma cycle_ends_of_deg2_cut {V : Type} [DecidableEq V] {K : SimpleGraph V}
    {u0 z : V} (q : K.Walk u0 u0) (hq : q.IsCycle) (hz : z ∈ q.support) :
    ∃ a1 a2 : V, ∃ mid : K.Walk a1 a2,
      a1 ≠ a2 ∧ K.Adj z a1 ∧ K.Adj z a2 ∧ z ∉ mid.support ∧
      mid.IsPath ∧ (∀ x ∈ mid.support, x ∈ q.support) := by
  let q' := q.rotate z hz
  have hq' : q'.IsCycle := hq.rotate hz
  have hlen : 3 ≤ q'.length := hq'.three_le_length
  cases hq_eq : q' with
  | nil => simp [hq_eq] at hlen
  | @cons _ a1 _ hza1 r1 =>
    have hr1_len : 2 ≤ r1.length := by
      rw [hq_eq] at hlen
      simp only [Walk.length_cons] at hlen
      omega
    have hr1_rev_len : 2 ≤ r1.reverse.length := by simpa using hr1_len
    cases hrev_eq : r1.reverse with
    | nil => simp [hrev_eq] at hr1_rev_len
    | @cons _ a2 _ hza2 r2 =>
      have hr1_form : r1 = r2.reverse.append (Walk.cons hza2.symm Walk.nil) := by
        have h := congrArg Walk.reverse hrev_eq
        simpa [Walk.reverse_reverse, Walk.reverse_cons] using h
      have hq'_edges : q'.edges = s(z, a1) :: (r2.reverse.edges ++ [s(a2, z)]) := by
        rw [hq_eq, Walk.edges_cons, hr1_form, Walk.edges_append]
        simp
      have hnd : (s(z, a1) :: (r2.reverse.edges ++ [s(a2, z)])).Nodup := by
        rw [← hq'_edges]
        exact hq'.isTrail.edges_nodup
      have ha12 : a1 ≠ a2 := fun h => by
        subst h
        exact (List.nodup_cons.mp hnd).1 (by simp)
      have hq'_sup : q'.support = z :: (r2.reverse.support ++ [z]) := by
        rw [hq_eq, Walk.support_cons, hr1_form, Walk.support_append]
        simp
      have htail_nd : (r2.reverse.support ++ [z]).Nodup := by
        have ht := hq'.support_nodup
        rw [hq'_sup, List.tail_cons] at ht
        exact ht
      have hz_not_mid : z ∉ r2.reverse.support := by
        rw [List.nodup_append] at htail_nd
        intro hmem
        exact htail_nd.2.2 z hmem z (List.mem_singleton_self z) rfl
      have hmid_path : r2.reverse.IsPath := by
        rw [Walk.isPath_def]
        exact htail_nd.of_append_left
      have hsub : ∀ x ∈ r2.reverse.support, x ∈ q.support := by
        intro x hx
        have hxq' : x ∈ q'.support.tail := by
          rw [hq'_sup, List.tail_cons]
          exact List.mem_append_left _ hx
        rw [(q.support_rotate z hz).perm.mem_iff] at hxq'
        exact List.mem_of_mem_tail hxq'
      exact ⟨a1, a2, r2.reverse, ha12, hza1, hza2, hz_not_mid, hmid_path, hsub⟩

end SharedLocalHelpers

section AlternatingTrailKempe

/-- A walk whose consecutive edges alternate colors starting with `a`, using `opp2` at each step. -/
def IsAltWalk {V : Type*} (G : SimpleGraph V) (c : Sym2 V → Fin 2) :
    ∀ {u v : V}, Fin 2 → G.Walk u v → Prop
  | _, _, _, .nil => True
  | u, _, a, .cons (v := w) _ p => c s(u, w) = a ∧ IsAltWalk G c (opp2 a) p

/-- Color of the last edge of an alternating walk of length `k >= 1` starting with color `a`. -/
def altEndColor (a : Fin 2) (k : ℕ) : Fin 2 :=
  if k % 2 = 0 then opp2 a else a

lemma altEndColor_succ (a : Fin 2) (k : ℕ) :
    altEndColor (opp2 a) k = altEndColor a (k + 1) := by
  dsimp [altEndColor]
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmod0 : k % 2 = 0 := by omega
    have hmod1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos hmod0, if_neg hmod1, opp2_opp2]
  · have hmod1 : k % 2 ≠ 0 := by omega
    have hmod0 : (k + 1) % 2 = 0 := by omega
    rw [if_neg hmod1, if_pos hmod0]

/-- Flip a single undirected edge color. -/
def flipEdgeColor {V : Type*} [DecidableEq V] (c : Sym2 V → Fin 2) (e0 : Sym2 V) : Sym2 V → Fin 2 :=
  fun e => if e = e0 then opp2 (c e) else c e

/-- Flip every edge color along a walk `p`. -/
def flipWalkColor {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    (c : Sym2 V → Fin 2) {u v : V} (p : G.Walk u v) : Sym2 V → Fin 2 :=
  fun e => if e ∈ p.edges then opp2 (c e) else c e

lemma flipEdgeColor_apply_ne {V : Type*} [DecidableEq V] {c : Sym2 V → Fin 2} {e0 e : Sym2 V}
    (hne : e ≠ e0) :
    flipEdgeColor c e0 e = c e := by
  simp [flipEdgeColor, hne]

lemma flipEdgeColor_apply_self {V : Type*} [DecidableEq V] (c : Sym2 V → Fin 2) (e0 : Sym2 V) :
    flipEdgeColor c e0 e0 = opp2 (c e0) := by
  simp [flipEdgeColor]

lemma flipEdgeColor_deg_int {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 2)
    {u w : V} (hadj : G.Adj u w) {a : Fin 2} (hcol : c s(u, w) = a)
    (i : Fin 2) (z : V) :
    ((colorClassV G (flipEdgeColor c s(u, w)) i).degree z : ℤ) -
      ((colorClassV G c i).degree z : ℤ) =
      (if z = u then (if i = a then -1 else 1) else 0) +
      (if z = w then (if i = a then -1 else 1) else 0) := by
  classical
  have huw : u ≠ w := hadj.ne
  let c' := flipEdgeColor c s(u, w)
  let N := (colorClassV G c i).neighborFinset z
  let N' := (colorClassV G c' i).neighborFinset z
  change (N'.card : ℤ) - (N.card : ℤ) = _
  by_cases hzu : z = u
  · subst hzu
    rw [if_pos rfl, if_neg huw]
    by_cases hia : i = a
    · subst hia
      rw [if_pos rfl]
      have hw_mem : w ∈ N := (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hadj, hcol⟩)
      have hN' : N' = N.erase w := by
        ext y
        rw [Finset.mem_erase, mem_neighborFinset, mem_neighborFinset, colorClassV_adj, colorClassV_adj]
        by_cases hyw : y = w
        · subst hyw
          simp [c', flipEdgeColor_apply_self, hcol]
        · have hne_e : s(z, y) ≠ s(z, w) := fun h => by
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, hyw'⟩ | ⟨hzw, _⟩
            · exact hyw hyw'
            · exact hadj.ne hzw
          simp [hyw, c', flipEdgeColor_apply_ne hne_e]
      rw [hN']
      have hcard := Finset.card_erase_add_one hw_mem
      omega
    · rw [if_neg hia]
      have hia_opp : opp2 a = i := by
        rcases fin2_eq_or_eq i a with rfl | rfl
        · exact False.elim (hia rfl)
        · simp
      have hw_not : w ∉ N := fun h => by
        rw [mem_neighborFinset, colorClassV_adj] at h
        exact hia (hcol.symm.trans h.2).symm
      have hN' : N' = insert w N := by
        ext y
        rw [Finset.mem_insert, mem_neighborFinset, mem_neighborFinset, colorClassV_adj, colorClassV_adj]
        by_cases hyw : y = w
        · subst hyw
          simp [c', flipEdgeColor_apply_self, hcol, hia_opp, hadj]
        · have hne_e : s(z, y) ≠ s(z, w) := fun h => by
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, hyw'⟩ | ⟨hzw, _⟩
            · exact hyw hyw'
            · exact hadj.ne hzw
          simp [hyw, c', flipEdgeColor_apply_ne hne_e]
      rw [hN', Finset.card_insert_of_notMem hw_not]
      omega
  · by_cases hzw : z = w
    · subst hzw
      rw [if_neg hzu, if_pos rfl]
      have hcol' : c s(z, u) = a := by
        rw [Sym2.eq_swap]
        exact hcol
      have hsw : s(u, z) = s(z, u) := Sym2.eq_swap
      by_cases hia : i = a
      · subst hia
        rw [if_pos rfl]
        have hu_mem : u ∈ N := (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hadj.symm, hcol'⟩)
        have hN' : N' = N.erase u := by
          ext y
          rw [Finset.mem_erase, mem_neighborFinset, mem_neighborFinset, colorClassV_adj, colorClassV_adj]
          by_cases hyu : y = u
          · subst hyu
            simp [c', hsw, flipEdgeColor_apply_self, hcol']
          · have hne_e : s(z, y) ≠ s(u, z) := fun h => by
              rw [hsw, Sym2.eq_iff] at h
              rcases h with ⟨_, hyu'⟩ | ⟨hzu', _⟩
              · exact hyu hyu'
              · exact hadj.ne.symm hzu'
            simp [hyu, c', flipEdgeColor_apply_ne hne_e]
        rw [hN']
        have hcard := Finset.card_erase_add_one hu_mem
        omega
      · rw [if_neg hia]
        have hia_opp : opp2 a = i := by
          rcases fin2_eq_or_eq i a with rfl | rfl
          · exact False.elim (hia rfl)
          · simp
        have hu_not : u ∉ N := fun h => by
          rw [mem_neighborFinset, colorClassV_adj] at h
          exact hia (hcol'.symm.trans h.2).symm
        have hN' : N' = insert u N := by
          ext y
          rw [Finset.mem_insert, mem_neighborFinset, mem_neighborFinset, colorClassV_adj, colorClassV_adj]
          by_cases hyu : y = u
          · subst hyu
            simp [c', hsw, flipEdgeColor_apply_self, hcol', hia_opp, hadj.symm]
          · have hne_e : s(z, y) ≠ s(u, z) := fun h => by
              rw [hsw, Sym2.eq_iff] at h
              rcases h with ⟨_, hyu'⟩ | ⟨hzu', _⟩
              · exact hyu hyu'
              · exact hadj.ne.symm hzu'
            simp [hyu, c', flipEdgeColor_apply_ne hne_e]
        rw [hN', Finset.card_insert_of_notMem hu_not]
        omega
    · rw [if_neg hzu, if_neg hzw]
      have hN' : N' = N := by
        ext y
        rw [mem_neighborFinset, mem_neighborFinset, colorClassV_adj, colorClassV_adj]
        have hne_e : s(z, y) ≠ s(u, w) := fun h => by
          rw [Sym2.eq_iff] at h
          rcases h with ⟨hz1, _⟩ | ⟨hz2, _⟩
          · exact hzu hz1
          · exact hzw hz2
        simp [c', flipEdgeColor_apply_ne hne_e]
      rw [hN']
      omega

/-- Fundamental Telescoping Kempe Degree Theorem for alternating trails of length >= 1. -/
theorem flipAltTrail_deg_int {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 2)
    {s t : V} (p : G.Walk s t) (htr : p.IsTrail) (hlen : 1 ≤ p.length)
    {a : Fin 2} (halt : IsAltWalk G c a p) (i : Fin 2) (z : V) :
    ((colorClassV G (flipWalkColor c p) i).degree z : ℤ) - ((colorClassV G c i).degree z : ℤ) =
      (if z = s then (if i = a then -1 else 1) else 0) +
      (if z = t then (if i = altEndColor a p.length then -1 else 1) else 0) := by
  induction p generalizing a with
  | nil => simp at hlen
  | @cons s w t hadj q ih =>
    rcases halt with ⟨hcsw, hqalt⟩
    have hqtr : q.IsTrail := by
      rw [Walk.isTrail_def]
      have hd := htr.edges_nodup
      rw [Walk.edges_cons] at hd
      exact hd.of_cons
    cases q with
    | nil =>
      have hlen1 : (Walk.cons hadj (.nil : G.Walk w w)).length = 1 := rfl
      have hfa : altEndColor a 1 = a := by simp [altEndColor]
      have hc_eq : flipWalkColor c (Walk.cons hadj (.nil : G.Walk w w)) = flipEdgeColor c s(s, w) := by
        funext e
        simp [flipWalkColor, flipEdgeColor]
      rw [hlen1, hfa, hc_eq]
      exact flipEdgeColor_deg_int G c hadj hcsw i z
    | @cons w w2 t hadj2 q2 =>
      let q := Walk.cons hadj2 q2
      have hlen_q : 1 ≤ q.length := by simp [q]
      have hnodup : s(s, w) ∉ q.edges := by
        have hd := htr.edges_nodup
        rw [Walk.edges_cons] at hd
        exact (List.nodup_cons.mp hd).1
      have hcq_self : flipWalkColor c q s(s, w) = c s(s, w) := by
        simp [flipWalkColor, hnodup]
      have hstep_eq : flipWalkColor c (Walk.cons hadj q) =
          flipEdgeColor (flipWalkColor c q) s(s, w) := by
        funext e
        by_cases he : e = s(s, w)
        · subst he
          simp [flipWalkColor, flipEdgeColor, hnodup]
        · by_cases heq : e ∈ q.edges
          · simp [flipWalkColor, flipEdgeColor, he, heq]
          · simp [flipWalkColor, flipEdgeColor, he, heq]
      have hdeg_step := flipEdgeColor_deg_int G (flipWalkColor c q) hadj (hcq_self.trans hcsw) i z
      have hdeg_ih := ih hqtr hlen_q hqalt
      have hlen_succ : (Walk.cons hadj q).length = q.length + 1 := rfl
      have hend_eq : altEndColor (opp2 a) q.length = altEndColor a (Walk.cons hadj q).length := by
        rw [hlen_succ]
        exact altEndColor_succ a q.length
      rw [hstep_eq]
      have htot :
          ((colorClassV G (flipEdgeColor (flipWalkColor c q) s(s, w)) i).degree z : ℤ) -
            ((colorClassV G c i).degree z : ℤ) =
          (((colorClassV G (flipEdgeColor (flipWalkColor c q) s(s, w)) i).degree z : ℤ) -
            ((colorClassV G (flipWalkColor c q) i).degree z : ℤ)) +
          (((colorClassV G (flipWalkColor c q) i).degree z : ℤ) -
            ((colorClassV G c i).degree z : ℤ)) := by ring
      have hrew :
          ((if z = s then (if i = a then (-1 : ℤ) else 1) else 0) +
           (if z = w then (if i = a then (-1 : ℤ) else 1) else 0)) +
          ((if z = w then (if i = opp2 a then (-1 : ℤ) else 1) else 0) +
           (if z = t then (if i = altEndColor (opp2 a) q.length then (-1 : ℤ) else 1) else 0)) =
          (if z = s then (if i = a then (-1 : ℤ) else 1) else 0) +
          (if z = t then (if i = altEndColor a (Walk.cons hadj q).length then (-1 : ℤ) else 1) else 0) := by
        rw [← hend_eq]
        by_cases hzw : z = w
        · subst hzw
          fin_cases i <;> fin_cases a <;> simp [opp2]
        · simp [hzw]
      rw [htot, hdeg_step, hdeg_ih, hrew]

lemma flipAltTrail_closed_even_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 2)
    {s : V} (p : G.Walk s s) (htr : p.IsTrail) (hlen : 1 ≤ p.length)
    (heven : Even p.length) {a : Fin 2} (halt : IsAltWalk G c a p) (i : Fin 2) (z : V) :
    (colorClassV G (flipWalkColor c p) i).degree z = (colorClassV G c i).degree z := by
  have h := flipAltTrail_deg_int G c p htr hlen halt i z
  obtain ⟨m, hm⟩ := heven
  have hmod : p.length % 2 = 0 := by omega
  have hend : altEndColor a p.length = opp2 a := by simp [altEndColor, hmod]
  rw [hend] at h
  by_cases hzs : z = s
  · subst hzs
    by_cases hia : i = a
    · subst hia
      have hs_eq : (if z = z then if i = i then (-1 : ℤ) else 1 else 0) = -1 := by simp
      have ho_eq : (if z = z then if i = opp2 i then (-1 : ℤ) else 1 else 0) = 1 := by
        simp [(opp2_ne i).symm]
      rw [hs_eq, ho_eq] at h
      omega
    · have heq : i = opp2 a := fin2_ne_iff_eq_opp2.mp hia
      have hs_eq : (if z = z then if i = a then (-1 : ℤ) else 1 else 0) = 1 := by simp [hia]
      have ho_eq : (if z = z then if i = opp2 a then (-1 : ℤ) else 1 else 0) = -1 := by simp [heq]
      rw [hs_eq, ho_eq] at h
      omega
  · simp only [if_neg hzs] at h
    omega

lemma flipAltTrail_closed_odd_sub2reg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 2)
    (hsub : ∀ j : Fin 2, ∀ v : V, (colorClassV G c j).degree v ≤ 2)
    {s : V} (hs2 : G.degree s = 2) {a : Fin 2}
    (hsa : (colorClassV G c a).degree s = 2)
    (p : G.Walk s s) (htr : p.IsTrail) (hlen : 1 ≤ p.length)
    (hodd : Odd p.length) (halt : IsAltWalk G c a p) :
    (∀ j : Fin 2, ∀ v : V, (colorClassV G (flipWalkColor c p) j).degree v ≤ 2) ∧
    (colorClassV G (flipWalkColor c p) (opp2 a)).degree s = 2 ∧
    (∀ j : Fin 2, ∀ v : V, v ≠ s →
      (colorClassV G (flipWalkColor c p) j).degree v = (colorClassV G c j).degree v) := by
  have hmod : p.length % 2 ≠ 0 := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have hend : altEndColor a p.length = a := by simp [altEndColor, hmod]
  have hs_sum := colorClassV_degree_add G c s a
  have hs_opp : (colorClassV G c (opp2 a)).degree s = 0 := by omega
  refine ⟨fun j v => ?_, ?_, fun j v hvs => ?_⟩
  · have h := flipAltTrail_deg_int G c p htr hlen halt j v
    rw [hend] at h
    by_cases hvs : v = s
    · subst hvs
      rcases fin2_eq_or_eq j a with rfl | rfl
      · simp at h; omega
      · simp [opp2_ne] at h; omega
    · simp [hvs] at h
      have hjv := hsub j v
      omega
  · have h := flipAltTrail_deg_int G c p htr hlen halt (opp2 a) s
    rw [hend] at h
    simp [opp2_ne] at h
    omega
  · have h := flipAltTrail_deg_int G c p htr hlen halt j v
    rw [hend] at h
    simp [hvs] at h
    omega

lemma flipAltTrail_open_sub2reg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 2)
    (hsub : ∀ j : Fin 2, ∀ v : V, (colorClassV G c j).degree v ≤ 2)
    {s t : V} (hst : s ≠ t) {a : Fin 2}
    (p : G.Walk s t) (htr : p.IsTrail) (hlen : 1 ≤ p.length) (halt : IsAltWalk G c a p)
    (hsa_opp : (colorClassV G c (opp2 a)).degree s ≤ 1)
    (ht_opp : (colorClassV G c (opp2 (altEndColor a p.length))).degree t ≤ 1) :
    (∀ j : Fin 2, ∀ v : V, (colorClassV G (flipWalkColor c p) j).degree v ≤ 2) ∧
    ((colorClassV G c a).degree s = 2 →
      (colorClassV G c (opp2 a)).degree s = 0 →
      (colorClassV G (flipWalkColor c p) a).degree s = 1 ∧
      (colorClassV G (flipWalkColor c p) (opp2 a)).degree s = 1) := by
  refine ⟨fun j v => ?_, fun hsa hsa0 => ?_⟩
  · have h := flipAltTrail_deg_int G c p htr hlen halt j v
    have hjv := hsub j v
    by_cases hvs : v = s
    · subst hvs
      rw [if_pos rfl, if_neg hst] at h
      rcases fin2_eq_or_eq j a with rfl | rfl
      · simp at h; omega
      · simp [opp2_ne] at h; omega
    · by_cases hvt : v = t
      · subst hvt
        rw [if_neg hvs, if_pos rfl] at h
        rcases fin2_eq_or_eq j (altEndColor a p.length) with rfl | rfl
        · simp at h; omega
        · simp [opp2_ne] at h; omega
      · rw [if_neg hvs, if_neg hvt] at h
        omega
  · have h1 := flipAltTrail_deg_int G c p htr hlen halt a s
    have h2 := flipAltTrail_deg_int G c p htr hlen halt (opp2 a) s
    rw [if_pos rfl, if_neg hst] at h1 h2
    rw [if_pos rfl] at h1
    rw [if_neg (opp2_ne a)] at h2
    omega

private lemma twinC4_altTrail_repair_aux {U : Type} [Fintype U] [DecidableEq U]
    (H : SimpleGraph U) [DecidableRel H.Adj]
    (c : Sym2 U → Fin 2) (hc : IsLinearColoringV H c)
    {p w : U} (hpw : p ≠ w) (hp2 : H.degree p = 2) (hw2 : H.degree w = 2) {a : Fin 2}
    (hp_a2 : (colorClassV H c a).degree p = 2)
    (hw_a2 : (colorClassV H c a).degree w = 2)
    (hforced : ∀ c' : Sym2 U → Fin 2, IsLinearColoringV H c' →
      ∃ b : Fin 2, (colorClassV H c' b).degree p = 2 ∧ (colorClassV H c' b).degree w = 2)
    {t : U} (T : H.Walk p t) (htr : T.IsTrail) (hlen : 1 ≤ T.length)
    (halt : IsAltWalk H c a T)
    (hacyc : ∀ j : Fin 2, (colorClassV H (flipWalkColor c T) j).IsAcyclic)
    (hcond : (∃ htp : t = p, Odd (htp ▸ T : H.Walk p p).length) ∨
      (t ≠ p ∧ (colorClassV H c (opp2 (altEndColor a T.length))).degree t ≤ 1)) :
    False := by
  have hsub := fun i => ((isLinearColoringV_iff_degree H c).mp hc i).2
  have hp_sum := colorClassV_degree_add H c p a
  have hp_opp : (colorClassV H c (opp2 a)).degree p = 0 := by omega
  have hp_opp_le1 : (colorClassV H c (opp2 a)).degree p ≤ 1 := by omega
  let c' := flipWalkColor c T
  have hsub' : ∀ j z, (colorClassV H c' j).degree z ≤ 2 := by
    rcases hcond with ⟨rfl, hodd⟩ | ⟨hpt, htopp⟩
    · exact (flipAltTrail_closed_odd_sub2reg H c hsub hp2 hp_a2 T htr hlen hodd halt).1
    · exact (flipAltTrail_open_sub2reg H c hsub hpt.symm T htr hlen halt hp_opp_le1 htopp).1
  have hc' : IsLinearColoringV H c' :=
    (isLinearColoringV_iff_degree H c').mpr fun j => ⟨hacyc j, hsub' j⟩
  obtain ⟨b, hp_b, hw_b⟩ := hforced c' hc'
  rcases hcond with ⟨rfl, hodd⟩ | ⟨hpt, htopp⟩
  · obtain ⟨_, hp_opp2, hother⟩ :=
      flipAltTrail_closed_odd_sub2reg H c hsub hp2 hp_a2 T htr hlen hodd halt
    have hp_opp2' : (colorClassV H c' (opp2 a)).degree t = 2 := hp_opp2
    have hw_a2' : (colorClassV H c' a).degree w = 2 := by
      rw [hother a w hpw.symm]
      exact hw_a2
    have hp_sum' := colorClassV_degree_add H c' t a
    have hw_sum' := colorClassV_degree_add H c' w a
    rcases fin2_eq_or_eq b a with rfl | rfl <;> omega
  · obtain ⟨hbi_a, hbi_opp⟩ :=
      (flipAltTrail_open_sub2reg H c hsub hpt.symm T htr hlen halt hp_opp_le1 htopp).2 hp_a2 hp_opp
    have hbi_a' : (colorClassV H c' a).degree p = 1 := hbi_a
    have hbi_opp' : (colorClassV H c' (opp2 a)).degree p = 1 := hbi_opp
    rcases fin2_eq_or_eq b a with rfl | rfl <;> omega

/-- In a graph `G` with Twin-C4 `(p, w, v1, v2)`, any acyclic alternating Kempe trail repair in `G12`
breaking same-color monochromaticity at `(p12, w12)` yields `HasTwoLF G`. -/
theorem twinC4_extend_of_G12_altTrail_repair {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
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
    {a : Fin 2}
    (hp_a2 : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ = 2)
    (hw_a2 : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
      ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ = 2)
    {t : {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} // x ≠ ⟨v1, h12⟩}}
    (T : ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)).Walk
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ t)
    (htr : T.IsTrail) (hlen : 1 ≤ T.length)
    (halt : IsAltWalk
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a T)
    (hacyc : ∀ j : Fin 2, (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _))
      (flipWalkColor c12 T) j).IsAcyclic)
    (hcond : (∃ htp : t = ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩,
        Odd (htp ▸ T : ((G.induce ({y : V | y ≠ v2} : Set V)).induce
          ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)).Walk
          ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
          ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩).length) ∨
      (t ≠ ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ ∧
        (colorClassV
          ((G.induce ({y : V | y ≠ v2} : Set V)).induce
            ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _))
          c12 (opp2 (altEndColor a T.length))).degree t ≤ 1)) :
    HasTwoLF G := by
  by_contra hno
  let V1 := {y : V // y ∈ ({y : V | y ≠ v2} : Set V)}
  let G12 := (G.induce ({y : V | y ≠ v2} : Set V)).induce ({x : V1 | x ≠ ⟨v1, h12⟩} : Set V1)
  let p12 : {x : V1 // x ∈ ({x : V1 | x ≠ ⟨v1, h12⟩} : Set V1)} :=
    ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : {x : V1 // x ∈ ({x : V1 | x ≠ ⟨v1, h12⟩} : Set V1)} :=
    ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have hpw_ne : p12 ≠ w12 := fun h => hpw (congrArg (fun x => x.1.1) h)
  have hdeg_p : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  exact twinC4_altTrail_repair_aux G12 c12 hc12 hpw_ne hdeg_p hdeg_w hp_a2 hw_a2
    (fun c' hc' => even24_twinC4_forced_same_mono hno hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c' hc')
    T htr hlen halt hacyc hcond

lemma min_evenDeg24_G12_no_altTrail_repair {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G)
    {p w v1 v2 : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (c12 : Sym2 {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    {a : Fin 2}
    (hp_a2 : (colorClassV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ = 2)
    (hw_a2 : (colorClassV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
      ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ = 2) :
    ¬ ∃ (t : {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} // x ≠ ⟨v1, h12⟩})
        (T : ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
          ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)).Walk
          ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ t),
        T.IsTrail ∧ 1 ≤ T.length ∧
        IsAltWalk
          ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a T ∧
        (∀ j : Fin 2, (colorClassV
          ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _))
          (flipWalkColor c12 T) j).IsAcyclic) ∧
        ((∃ htp : t = ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩,
            Odd (htp ▸ T : ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
              ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)).Walk
              ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
              ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩).length) ∨
          (t ≠ ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ ∧
            (colorClassV
              ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
                ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _))
              c12 (opp2 (altEndColor a T.length))).degree t ≤ 1)) := by
  rintro ⟨t, T, htr, hlen, halt, hacyc, hcond⟩
  exact hmin.2.2.1 (twinC4_extend_of_G12_altTrail_repair hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    c12 hc12 hp_a2 hw_a2 T htr hlen halt hacyc hcond)

end AlternatingTrailKempe

section MinEvenDeg24CardAndV2

lemma min_evenDeg24_edge_card_le_two_n_sub_four {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) :
    2 ≤ n ∧ G.edgeFinset.card ≤ 2 * n - 4 := by
  obtain ⟨p, w, v1, v2, _, _, _, _, _, _, _, _, h12, hpw, _⟩ :=
    exists_pivot_twinC4_of_min_evenDeg24 G hmin
  have hn2 : 2 ≤ n := by
    have hp_lt := p.2
    have hpw_ne := hpw
    by_contra hlt
    have hle1 : n ≤ 1 := by omega
    have hpe : p.1 = w.1 := by omega
    exact hpw (Fin.ext hpe)
  have hsp := isSparse23V_of_isDegenerateV_two hmin.1 Finset.univ (by simpa using hn2)
  have he_univ : inducedEdgeCount G Finset.univ = G.edgeFinset.card := by
    simp [inducedEdgeCount]
  rw [he_univ, Finset.card_univ, Fintype.card_fin] at hsp
  have hne : G.edgeFinset.card ≠ 2 * n - 3 := by
    intro heq
    have hmax : G.maxDegree ≤ 4 := SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => by
      rcases hmin.2.1 v with h2 | h4 <;> omega
    exact hmin.2.2.1 (maximal_two_deg_hasTwoLF_V G hmin.1 hmax (by simpa using hn2) (by simpa using heq))
  exact ⟨hn2, by omega⟩

lemma min_evenDeg24_v2_card_ge_four {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) :
    4 ≤ (Finset.univ.filter (fun v : Fin n => G.degree v = 2)).card := by
  obtain ⟨hn2, hed_le⟩ := min_evenDeg24_edge_card_le_two_n_sub_four G hmin
  let V2 := Finset.univ.filter (fun v : Fin n => G.degree v = 2)
  let V4 := Finset.univ.filter (fun v : Fin n => G.degree v ≠ 2)
  have hsplit : (∑ v : Fin n, G.degree v) = (∑ v ∈ V2, G.degree v) + (∑ v ∈ V4, G.degree v) := by
    simpa [V2, V4] using (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin n => G.degree v = 2)
      (fun v => G.degree v)).symm
  have hsum2 : ∑ v ∈ V2, G.degree v = 2 * V2.card := by
    calc
      ∑ v ∈ V2, G.degree v = ∑ _ ∈ V2, 2 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
      _ = 2 * V2.card := by simp [Nat.mul_comm]
  have hsum4 : ∑ v ∈ V4, G.degree v = 4 * V4.card := by
    calc
      ∑ v ∈ V4, G.degree v = ∑ _ ∈ V4, 4 := Finset.sum_congr rfl fun v hv => by
        rcases hmin.2.1 v with h2 | h4
        · exact False.elim ((Finset.mem_filter.mp hv).2 h2)
        · exact h4
      _ = 4 * V4.card := by simp [Nat.mul_comm]
  have hcards : V2.card + V4.card = n := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun v : Fin n => G.degree v = 2) (fun _ => (1 : ℕ))
    simpa [V2, V4] using h
  have hdeg_sum := G.sum_degrees_eq_twice_card_edges
  show 4 ≤ V2.card
  omega

end MinEvenDeg24CardAndV2

section TwinC4Contraction

/-- Complement of a Twin-C4 `{p, w, v1, v2}` inside `V`. -/
abbrev Rem4 {V : Type} (p w v1 v2 : V) : Type :=
  {z : V // z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}

def twinC4ContractAdj {V : Type} (G : SimpleGraph V) (p w v1 v2 : V) :
    Option (Rem4 p w v1 v2) → Option (Rem4 p w v1 v2) → Prop
  | none, none => False
  | none, some x => G.Adj p x.1 ∨ G.Adj w x.1
  | some x, none => G.Adj p x.1 ∨ G.Adj w x.1
  | some x, some y => G.Adj x.1 y.1

/-- 4-to-1 Twin-C4 contraction: delete `{v1, v2, p, w}` and insert `none` adjacent to outer neighbors. -/
def twinC4ContractGraph {V : Type} (G : SimpleGraph V) (p w v1 v2 : V) :
    SimpleGraph (Option (Rem4 p w v1 v2)) where
  Adj := twinC4ContractAdj G p w v1 v2
  symm := ⟨by
    intro u v huv
    cases u <;> cases v <;> simp only [twinC4ContractAdj] at huv ⊢
    · exact huv
    · exact huv
    · exact huv.symm⟩
  loopless := ⟨by
    intro u hu
    cases u <;> simp only [twinC4ContractAdj] at hu
    · exact G.ne_of_adj hu rfl⟩

instance instDecidableRelTwinC4ContractGraph {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p w v1 v2 : V) :
    DecidableRel (twinC4ContractGraph G p w v1 v2).Adj := fun u v =>
  match u, v with
  | none, none => isFalse id
  | none, some x => inferInstanceAs (Decidable (G.Adj p x.1 ∨ G.Adj w x.1))
  | some x, none => inferInstanceAs (Decidable (G.Adj p x.1 ∨ G.Adj w x.1))
  | some x, some y => inferInstanceAs (Decidable (G.Adj x.1 y.1))

lemma twinC4ContractGraph_card_lt {V : Type} [Fintype V] [DecidableEq V]
    {p w v1 v2 : V} (hpv1 : p ≠ v1) :
    Fintype.card (Option (Rem4 p w v1 v2)) < Fintype.card V := by
  classical
  let f : Option (Rem4 p w v1 v2) → {z : V // z ≠ v1} := fun
    | none => ⟨p, hpv1⟩
    | some x => ⟨x.1, x.2.1⟩
  have hfinj : Function.Injective f := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some y => exact False.elim (y.2.2.2.1 (congrArg Subtype.val h).symm)
    | some x =>
      cases b with
      | none => exact False.elim (x.2.2.2.1 (congrArg Subtype.val h))
      | some y => exact congrArg some (Subtype.ext (congrArg (fun u : {z : V // z ≠ v1} => u.1) h))
  exact (Fintype.card_le_of_injective f hfinj).trans_lt (card_subtype_ne_lt v1)

private lemma outer_pair_of_twinC4 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hpv1 : G.Adj p v1) (hpv2 : G.Adj p v2) (h12 : v1 ≠ v2)
    (_hpw : p ≠ w) (hnpw : ¬ G.Adj p w) :
    ∃ a1 a2 : Rem4 p w v1 v2, a1 ≠ a2 ∧ G.Adj p a1.1 ∧ G.Adj p a2.1 ∧
      ∀ z : V, G.Adj p z → z = v1 ∨ z = v2 ∨ z = a1.1 ∨ z = a2.1 := by
  let S : Finset V := ((G.neighborFinset p).erase v1).erase v2
  have hv1_m : v1 ∈ G.neighborFinset p := (mem_neighborFinset G p v1).mpr hpv1
  have hv2_m : v2 ∈ (G.neighborFinset p).erase v1 :=
    Finset.mem_erase.mpr ⟨h12.symm, (mem_neighborFinset G p v2).mpr hpv2⟩
  have hcard : S.card = 2 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem hv2_m, Finset.card_erase_of_mem hv1_m,
      SimpleGraph.card_neighborFinset_eq_degree, hp4]
  obtain ⟨u1, u2, hu12, hS_eq⟩ := Finset.card_eq_two.mp hcard
  have hu1S : u1 ∈ S := by rw [hS_eq]; simp
  have hu2S : u2 ∈ S := by rw [hS_eq]; simp
  have hmemS : ∀ {u : V}, u ∈ S → u ≠ v1 ∧ u ≠ v2 ∧ u ≠ p ∧ u ≠ w ∧ G.Adj p u := by
    intro u hu
    dsimp [S] at hu
    rw [Finset.mem_erase, Finset.mem_erase, mem_neighborFinset] at hu
    refine ⟨hu.2.1, hu.1, hu.2.2.ne', fun h => hnpw (h ▸ hu.2.2), hu.2.2⟩
  obtain ⟨h1v1, h1v2, h1p, h1w, hadj1⟩ := hmemS hu1S
  obtain ⟨h2v1, h2v2, h2p, h2w, hadj2⟩ := hmemS hu2S
  refine ⟨⟨u1, h1v1, h1v2, h1p, h1w⟩, ⟨u2, h2v1, h2v2, h2p, h2w⟩,
    fun h => hu12 (congrArg Subtype.val h), hadj1, hadj2, fun z hz => ?_⟩
  by_cases hz1 : z = v1
  · exact Or.inl hz1
  · by_cases hz2 : z = v2
    · exact Or.inr (Or.inl hz2)
    · have hzS : z ∈ S := by
        dsimp [S]
        rw [Finset.mem_erase, Finset.mem_erase, mem_neighborFinset]
        exact ⟨hz2, hz1, hz⟩
      rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl <;> simp

private lemma outer_pair_w_of_twinC4 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p w v1 v2 : V}
    (hw4 : G.degree w = 4) (hwv1 : G.Adj w v1) (hwv2 : G.Adj w v2) (h12 : v1 ≠ v2)
    (hpw : p ≠ w) (hnpw : ¬ G.Adj p w) :
    ∃ b1 b2 : Rem4 p w v1 v2, b1 ≠ b2 ∧ G.Adj w b1.1 ∧ G.Adj w b2.1 ∧
      ∀ z : V, G.Adj w z → z = v1 ∨ z = v2 ∨ z = b1.1 ∨ z = b2.1 := by
  obtain ⟨b1, b2, hb12, hwb1, hwb2, hwo⟩ :=
    outer_pair_of_twinC4 G hw4 hwv1 hwv2 h12 hpw.symm (fun h => hnpw h.symm)
  let mapW : Rem4 w p v1 v2 → Rem4 p w v1 v2 := fun u =>
    ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.2, u.2.2.2.1⟩
  refine ⟨mapW b1, mapW b2,
    fun h => hb12 (Subtype.ext (congrArg (fun u : Rem4 p w v1 v2 => u.1) h)),
    hwb1, hwb2, fun z hz => hwo z hz⟩

private lemma twinC4ContractGraph_degree_none_eq {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) (hnpw : ¬ G.Adj p w)
    (hdisj : ∀ z : V, G.Adj p z → G.Adj w z → z = v1 ∨ z = v2) :
    (twinC4ContractGraph G p w v1 v2).degree none = 4 := by
  classical
  let H := twinC4ContractGraph G p w v1 v2
  obtain ⟨a1, a2, ha12, hpa1, hpa2, hp_only⟩ :=
    outer_pair_of_twinC4 G hp4 hpv1 hpv2 h12 hpw hnpw
  obtain ⟨b1, b2, hb12, hwb1, hwb2, hw_only⟩ :=
    outer_pair_w_of_twinC4 G hw4 hwv1 hwv2 h12 hpw hnpw
  have hdisj_ab : ∀ (a b : Rem4 p w v1 v2), G.Adj p a.1 → G.Adj w b.1 → a ≠ b := by
    intro a b hpa hwb heq
    subst heq
    rcases hdisj a.1 hpa hwb with h | h
    · exact a.2.1 h
    · exact a.2.2.1 h
  have ha1b1 : a1 ≠ b1 := hdisj_ab a1 b1 hpa1 hwb1
  have ha1b2 : a1 ≠ b2 := hdisj_ab a1 b2 hpa1 hwb2
  have ha2b1 : a2 ≠ b1 := hdisj_ab a2 b1 hpa2 hwb1
  have ha2b2 : a2 ≠ b2 := hdisj_ab a2 b2 hpa2 hwb2
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnf : H.neighborFinset none = {some a1, some a2, some b1, some b2} := by
    ext y
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    cases y with
    | none => simp [H, twinC4ContractGraph]
    | some z =>
      change G.Adj p z.1 ∨ G.Adj w z.1 ↔ _
      constructor
      · rintro (hpz | hwz)
        · rcases hp_only z.1 hpz with h | h | h | h
          · exact False.elim (z.2.1 h)
          · exact False.elim (z.2.2.1 h)
          · exact Or.inl (congrArg some (Subtype.ext h))
          · exact Or.inr (Or.inl (congrArg some (Subtype.ext h)))
        · rcases hw_only z.1 hwz with h | h | h | h
          · exact False.elim (z.2.1 h)
          · exact False.elim (z.2.2.1 h)
          · exact Or.inr (Or.inr (Or.inl (congrArg some (Subtype.ext h))))
          · exact Or.inr (Or.inr (Or.inr (congrArg some (Subtype.ext h))))
      · rintro (h | h | h | h) <;> rcases Option.some.inj h with rfl
        · exact Or.inl hpa1
        · exact Or.inl hpa2
        · exact Or.inr hwb1
        · exact Or.inr hwb2
  rw [hnf, Finset.card_insert_of_notMem (by simp [ha12, ha1b1, ha1b2]),
    Finset.card_insert_of_notMem (by simp [ha2b1, ha2b2]),
    Finset.card_pair (fun h => hb12 (Option.some.inj h))]

lemma twinC4ContractGraph_isEvenDeg24 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (heven : IsEvenDeg24 G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) (hnpw : ¬ G.Adj p w)
    (hdisj : ∀ z : V, G.Adj p z → G.Adj w z → z = v1 ∨ z = v2) :
    IsEvenDeg24 (twinC4ContractGraph G p w v1 v2) := by
  classical
  let H := twinC4ContractGraph G p w v1 v2
  have honly1 : ∀ z : V, G.Adj v1 z → z = p ∨ z = w := by
    obtain ⟨_, _, _, _, _, ho1⟩ := exists_pair_of_degree_eq_two G hv1
    intro z hz
    rcases (ho1 p).mp hpv1.symm with rfl | rfl <;> rcases (ho1 w).mp hwv1.symm with rfl | rfl
    · exact False.elim (hpw rfl)
    · exact (ho1 z).mp hz
    · exact ((ho1 z).mp hz).symm
    · exact False.elim (hpw rfl)
  have honly2 : ∀ z : V, G.Adj v2 z → z = p ∨ z = w := by
    obtain ⟨_, _, _, _, _, ho2⟩ := exists_pair_of_degree_eq_two G hv2
    intro z hz
    rcases (ho2 p).mp hpv2.symm with rfl | rfl <;> rcases (ho2 w).mp hwv2.symm with rfl | rfl
    · exact False.elim (hpw rfl)
    · exact (ho2 z).mp hz
    · exact ((ho2 z).mp hz).symm
    · exact False.elim (hpw rfl)
  intro u
  cases u with
  | none =>
    exact Or.inr (twinC4ContractGraph_degree_none_eq hp4 hw4 hpv1 hwv1 hpv2 hwv2 h12 hpw hnpw hdisj)
  | some x =>
    have hdeg_eq : H.degree (some x) = G.degree x.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y hy => match y with
        | none => if G.Adj p x.1 then p else w
        | some z => z.1) ?_ ?_ ?_
      · intro y hy
        rw [mem_neighborFinset] at hy
        cases y with
        | none =>
          change G.Adj p x.1 ∨ G.Adj w x.1 at hy
          dsimp
          split_ifs with hpx
          · exact (mem_neighborFinset G x.1 p).mpr hpx.symm
          · exact (mem_neighborFinset G x.1 w).mpr (hy.resolve_left hpx).symm
        | some z =>
          exact (mem_neighborFinset G x.1 z.1).mpr hy
      · intro y1 hy1 y2 hy2 h12'
        rw [mem_neighborFinset] at hy1 hy2
        cases y1 with
        | none =>
          cases y2 with
          | none => rfl
          | some z =>
            dsimp at h12'
            split_ifs at h12' with hpx
            · exact False.elim (z.2.2.2.1 h12'.symm)
            · exact False.elim (z.2.2.2.2 h12'.symm)
        | some z1 =>
          cases y2 with
          | none =>
            dsimp at h12'
            split_ifs at h12' with hpx
            · exact False.elim (z1.2.2.2.1 h12')
            · exact False.elim (z1.2.2.2.2 h12')
          | some z2 => exact congrArg some (Subtype.ext h12')
      · intro z hz
        rw [mem_neighborFinset] at hz
        by_cases hzp : z = p
        · subst hzp
          refine ⟨none, (mem_neighborFinset H (some x) none).mpr (Or.inl hz.symm), ?_⟩
          simp [hz.symm]
        · by_cases hzw : z = w
          · subst hzw
            have hnpx : ¬ G.Adj p x.1 := fun h => by
              rcases hdisj x.1 h hz.symm with h1 | h2
              · exact x.2.1 h1
              · exact x.2.2.1 h2
            refine ⟨none, (mem_neighborFinset H (some x) none).mpr (Or.inr hz.symm), ?_⟩
            simp [hnpx]
          · have hzv1 : z ≠ v1 := by
              rintro rfl
              rcases honly1 x.1 hz.symm with h | h
              · exact x.2.2.2.1 h
              · exact x.2.2.2.2 h
            have hzv2 : z ≠ v2 := by
              rintro rfl
              rcases honly2 x.1 hz.symm with h | h
              · exact x.2.2.2.1 h
              · exact x.2.2.2.2 h
            exact ⟨some ⟨z, hzv1, hzv2, hzp, hzw⟩,
              (mem_neighborFinset H (some x) _).mpr hz, rfl⟩
    rw [hdeg_eq]
    exact heven x.1

private def liftWalkToInduce {V : Type} (K : SimpleGraph V) (S : Set V) :
    ∀ {x y : V} (w : K.Walk x y), (hx : x ∈ S) → (hy : y ∈ S) → (∀ z ∈ w.support, z ∈ S) →
      (K.induce S).Walk ⟨x, hx⟩ ⟨y, hy⟩
  | _, _, .nil, _hx, _, _ => .nil
  | _, _, .cons hadj r, _hx, hy, hall =>
    have hw_S : _ ∈ S := hall _ (List.mem_cons_of_mem _ (Walk.start_mem_support r))
    .cons (induce_adj.mpr hadj)
      (liftWalkToInduce K S r hw_S hy fun z hz => hall z (List.mem_cons_of_mem _ hz))

private lemma liftWalkToInduce_support_map {V : Type} (K : SimpleGraph V) (S : Set V) :
    ∀ {x y : V} (w : K.Walk x y) (_hx : x ∈ S) (hy : y ∈ S) (hall : ∀ z ∈ w.support, z ∈ S),
      (liftWalkToInduce K S w _hx hy hall).support.map Subtype.val = w.support
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ r, _hx, hy, hall => by
    simp only [liftWalkToInduce, Walk.support_cons, List.map_cons]
    congr 1
    exact liftWalkToInduce_support_map K S r _ hy _

private lemma liftWalkToInduce_edges_map {V : Type} (K : SimpleGraph V) (S : Set V) :
    ∀ {x y : V} (w : K.Walk x y) (_hx : x ∈ S) (hy : y ∈ S) (hall : ∀ z ∈ w.support, z ∈ S),
      (liftWalkToInduce K S w _hx hy hall).edges.map (Sym2.map Subtype.val) = w.edges
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ r, _hx, hy, hall => by
    simp only [liftWalkToInduce, Walk.edges_cons, List.map_cons, Sym2.map_mk]
    congr 1
    exact liftWalkToInduce_edges_map K S r _ hy _

private lemma liftWalkToInduce_isPath {V : Type} {K : SimpleGraph V} {S : Set V}
    {x y : V} {w : K.Walk x y} (hw : w.IsPath) (hx : x ∈ S) (hy : y ∈ S)
    (hall : ∀ z ∈ w.support, z ∈ S) :
    (liftWalkToInduce K S w hx hy hall).IsPath := by
  rw [Walk.isPath_def]
  have hnd : ((liftWalkToInduce K S w hx hy hall).support.map Subtype.val).Nodup := by
    rw [liftWalkToInduce_support_map]
    exact hw.support_nodup
  exact hnd.of_map

private lemma isCycle_none_of_path_some {U : Type} {KH : SimpleGraph (Option U)}
    {a b : U} (hab : a ≠ b)
    (h1 : KH.Adj none (some a)) (h2 : KH.Adj (some b) none)
    (p_some : KH.Walk (some a) (some b)) (hp : p_some.IsPath)
    (hnone : none ∉ p_some.support) :
    ∃ cyc : KH.Walk none none, cyc.IsCycle := by
  let w_full : KH.Walk none none := (Walk.cons h1 p_some).concat h2
  have hsup : w_full.support = none :: (p_some.support ++ [none]) := by
    simp [w_full, Walk.support_concat, Walk.support_cons]
  have hsupp_tail : w_full.support.tail.Nodup := by
    rw [hsup, List.tail_cons, List.nodup_append]
    refine ⟨hp.support_nodup, by simp, ?_⟩
    intro x hx1 x' hx2 hxx'
    simp only [List.mem_singleton] at hx2
    subst hx2 hxx'
    exact hnone hx1
  have hnot_e1 : s(none, some a) ∉ p_some.edges := fun hm =>
    hnone (Walk.fst_mem_support_of_mem_edges _ hm)
  have hnot_e2 : s(some b, none) ∉ p_some.edges := fun hm =>
    hnone (Walk.snd_mem_support_of_mem_edges _ hm)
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
    refine ⟨not_or.mpr ⟨hnot_e1, he12_ne⟩, hp.isTrail.edges_nodup, by simp, ?_⟩
    intro e he1 e' he2 hee'
    simp only [List.mem_singleton] at he2
    subst he2 hee'
    exact hnot_e2 he1
  have hnil : w_full ≠ Walk.nil := by simp [w_full]
  refine ⟨w_full, ?_⟩
  rw [Walk.isCycle_def, Walk.isTrail_def]
  exact ⟨hedges_nd, hnil, hsupp_tail⟩

private lemma isCycle_sub_induce_of_forall_mem {V : Type} {K : SimpleGraph V} {S : Set V}
    {u0 : V} (q : K.Walk u0 u0) (hq : q.IsCycle)
    (hall : ∀ z ∈ q.support, z ∈ S) :
    ∃ q' : (K.induce S).Walk ⟨u0, hall u0 (Walk.start_mem_support q)⟩
      ⟨u0, hall u0 (Walk.start_mem_support q)⟩, q'.IsCycle := by
  let hu0 := hall u0 (Walk.start_mem_support q)
  refine ⟨liftWalkToInduce K S q hu0 hu0 hall, ?_⟩
  have hne : liftWalkToInduce K S q hu0 hu0 hall ≠ .nil := by
    cases q with
    | nil => exact False.elim (hq.ne_nil rfl)
    | cons _ _ => simp [liftWalkToInduce]
  have hmap_sup : (liftWalkToInduce K S q hu0 hu0 hall).support.tail.map Subtype.val =
      q.support.tail := by
    cases q with
    | nil => exact False.elim (hq.ne_nil rfl)
    | cons _ r =>
      simp only [liftWalkToInduce, Walk.support_cons, List.tail_cons]
      exact liftWalkToInduce_support_map K S r _ hu0 _
  have htail_nd : (liftWalkToInduce K S q hu0 hu0 hall).support.tail.Nodup := by
    refine List.Nodup.of_map Subtype.val ?_
    rw [hmap_sup]
    exact hq.support_nodup
  have hedges_map : (liftWalkToInduce K S q hu0 hu0 hall).edges.map (Sym2.map Subtype.val) = q.edges :=
    liftWalkToInduce_edges_map K S q hu0 hu0 hall
  have hedges_nd : (liftWalkToInduce K S q hu0 hu0 hall).edges.Nodup := by
    refine List.Nodup.of_map (Sym2.map Subtype.val) ?_
    rw [hedges_map]
    exact hq.isTrail.edges_nodup
  rw [Walk.isCycle_def, Walk.isTrail_def]
  exact ⟨hedges_nd, hne, htail_nd⟩

/-- Shared acyclicity bridge for Twin-C4 contraction Case 2: mapping the 3-edge chain
`a1 - p - v1 - w - b1` to `some a1 - none - some b1` preserves acyclicity. -/
private lemma isAcyclic_of_subdiv3_chain {V : Type} [DecidableEq V]
    {KG : SimpleGraph V} {p w v1 v2 a1 b1 : V}
    (v_act v_zero : V) (hpair : (v_act = v1 ∧ v_zero = v2) ∨ (v_act = v2 ∧ v_zero = v1))
    (KH : SimpleGraph (Option (Rem4 p w v1 v2))) (hKH : KH.IsAcyclic)
    (hpw : p ≠ w)
    (ha1 : a1 ≠ v1 ∧ a1 ≠ v2 ∧ a1 ≠ p ∧ a1 ≠ w)
    (hb1 : b1 ≠ v1 ∧ b1 ≠ v2 ∧ b1 ≠ p ∧ b1 ≠ w)
    (ha1b1 : a1 ≠ b1)
    (hvzero_zero : ∀ z : V, ¬ KG.Adj v_zero z)
    (hvact_only : ∀ z : V, KG.Adj v_act z → z = p ∨ z = w)
    (hp_only : ∀ z : V, KG.Adj p z → z = v_act ∨ z = a1)
    (hw_only : ∀ z : V, KG.Adj w z → z = v_act ∨ z = b1)
    (hmap_rem : ∀ x y : Rem4 p w v1 v2, KG.Adj x.1 y.1 → KH.Adj (some x) (some y))
    (hKH_a1 : KH.Adj none (some ⟨a1, ha1⟩))
    (hKH_b1 : KH.Adj none (some ⟨b1, hb1⟩)) :
    KG.IsAcyclic := by
  let S : Set V := {z : V | z ≠ v_act ∧ z ≠ v_zero ∧ z ≠ p ∧ z ≠ w}
  have hS_to_rem : ∀ {z : V}, z ∈ S → z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w := fun hz => by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hz
    · exact ⟨hz.2.1, hz.1, hz.2.2⟩
  have ha1_S : a1 ∈ S := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ha1
    · exact ⟨ha1.2.1, ha1.1, ha1.2.2⟩
  have hb1_S : b1 ∈ S := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb1
    · exact ⟨hb1.2.1, hb1.1, hb1.2.2⟩
  let fH : KG.induce S →g KH :=
    { toFun := fun z => some ⟨z.1, hS_to_rem z.2⟩
      map_rel' := fun {_ _} h => hmap_rem _ _ h }
  intro u0 q hq
  have hvzero_not : v_zero ∉ q.support := not_mem_cycle_of_nbrs_zero q hq fun _ hz => False.elim (hvzero_zero _ hz)
  by_cases hvact : v_act ∈ q.support
  · obtain ⟨x1, x2, mid, hx12, hv1x1, hv1x2, hvact_mid, hmid_path, hmid_sub⟩ :=
      cycle_ends_of_deg2_cut q hq hvact
    have hstep : ∀ mid_pw : KG.Walk p w, v_act ∉ mid_pw.support → mid_pw.IsPath →
        (∀ z ∈ mid_pw.support, z ∈ q.support) → False := by
      intro mid_pw hvact_pw hpath_pw hsub_pw
      cases mid_pw with
      | nil => exact hpw rfl
      | @cons _ y1 _ hpy1 m1 =>
        have hy1_ne_vact : y1 ≠ v_act := by
          intro h
          apply hvact_pw
          rw [Walk.support_cons]
          exact List.mem_cons_of_mem _ (h ▸ Walk.start_mem_support m1)
        have hy1_eq : y1 = a1 := (hp_only y1 hpy1).resolve_left hy1_ne_vact
        subst hy1_eq
        have hp_not_m1 : p ∉ m1.support := by
          have hnd := hpath_pw.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hvact_not_m1 : v_act ∉ m1.support := fun h => hvact_pw (by simp [h])
        have hm1_path : m1.IsPath := by
          rw [Walk.isPath_def]
          have hnd := hpath_pw.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2
        have hsub_m1 : ∀ z ∈ m1.support, z ∈ q.support := fun z hz => hsub_pw z (by simp [hz])
        cases hm1_rev : m1.reverse with
        | nil =>
          have hnil : m1.reverse = Walk.nil := hm1_rev
          have hlen0 : m1.length = 0 := by
            have := congrArg Walk.length hnil
            simpa using this
          cases m1 with
          | nil => exact ha1.2.2.2 rfl
          | cons _ _ => simp at hlen0
        | @cons _ y2 _ hwy2 m2 =>
          have hy2_m1 : y2 ∈ m1.support := by
            rw [← List.mem_reverse, ← Walk.support_reverse, hm1_rev]
            exact List.mem_cons_of_mem _ (Walk.start_mem_support m2)
          have hy2_ne_vact : y2 ≠ v_act := fun h => hvact_not_m1 (h ▸ hy2_m1)
          have hy2_eq : y2 = b1 := (hw_only y2 hwy2).resolve_left hy2_ne_vact
          subst hy2_eq
          have hm1_rev_path : m1.reverse.IsPath := hm1_path.reverse
          have hw_not_m2 : w ∉ m2.support := by
            have hnd := hm1_rev_path.support_nodup
            rw [hm1_rev, Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1
          have hm2_path : m2.IsPath := by
            rw [Walk.isPath_def]
            have hnd := hm1_rev_path.support_nodup
            rw [hm1_rev, Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.2
          have hall_m2 : ∀ z ∈ m2.reverse.support, z ∈ S := by
            intro z hz
            rw [Walk.support_reverse, List.mem_reverse] at hz
            have hz_m1 : z ∈ m1.support := by
              rw [← List.mem_reverse, ← Walk.support_reverse, hm1_rev]
              exact List.mem_cons_of_mem _ hz
            refine ⟨?_, ?_, ?_, ?_⟩
            · exact fun h => hvact_not_m1 (h ▸ hz_m1)
            · exact fun h => hvzero_not (h ▸ hsub_m1 z hz_m1)
            · exact fun h => hp_not_m1 (h ▸ hz_m1)
            · exact fun h => hw_not_m2 (h ▸ hz)
          let p_ind := liftWalkToInduce KG S m2.reverse ha1_S hb1_S hall_m2
          have hp_ind_path : p_ind.IsPath := liftWalkToInduce_isPath hm2_path.reverse ha1_S hb1_S hall_m2
          let p_some := p_ind.map fH
          have hfinj_fH : Function.Injective fH := fun x y h =>
            Subtype.ext (congrArg (fun u : Rem4 p w v1 v2 => u.1) (Option.some.inj h))
          have hp_some_path : p_some.IsPath := by
            rw [Walk.isPath_def, Walk.support_map]
            exact hp_ind_path.support_nodup.map hfinj_fH
          have hnone_p : none ∉ p_some.support := by
            intro hn
            rw [Walk.support_map, List.mem_map] at hn
            rcases hn with ⟨u, _, hu⟩
            simp [fH] at hu
          obtain ⟨cyc, hcyc⟩ := isCycle_none_of_path_some
            (fun h => ha1b1 (congrArg (fun u : Rem4 p w v1 v2 => u.1) h))
            hKH_a1 hKH_b1.symm p_some hp_some_path hnone_p
          exact hKH cyc hcyc
    rcases hvact_only x1 hv1x1 with rfl | rfl <;> rcases hvact_only x2 hv1x2 with rfl | rfl
    · exact hx12 rfl
    · exact hstep mid hvact_mid hmid_path hmid_sub
    · exact hstep mid.reverse (by simpa using hvact_mid) hmid_path.reverse
        (fun z hz => hmid_sub z (by simpa using hz))
    · exact hx12 rfl
  · have hp_not : p ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun b hb hmem =>
      (hp_only b hb).resolve_left fun h => hvact (h ▸ hmem)
    have hw_not : w ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun b hb hmem =>
      (hw_only b hb).resolve_left fun h => hvact (h ▸ hmem)
    have hall : ∀ z ∈ q.support, z ∈ S := fun z hz =>
      ⟨fun h => hvact (h ▸ hz), fun h => hvzero_not (h ▸ hz),
        fun h => hp_not (h ▸ hz), fun h => hw_not (h ▸ hz)⟩
    obtain ⟨q', hq'⟩ := isCycle_sub_induce_of_forall_mem q hq hall
    have hfinj : Function.Injective fH := fun x y h =>
      Subtype.ext (congrArg (fun u : Rem4 p w v1 v2 => u.1) (Option.some.inj h))
    exact absurd (isAcyclic_of_inj_hom_p24 fH hfinj hKH) (fun h => h q' hq')

private def contractExtendColor {V : Type} [DecidableEq V]
    (p w v1 v2 : V)
    (cH : Sym2 (Option (Rem4 p w v1 v2)) → Fin 2)
    (cpv1 cpv2 cwv1 cwv2 : Fin 2) : Sym2 V → Fin 2 := fun e =>
  if e = s(p, v1) then cpv1
  else if e = s(p, v2) then cpv2
  else if e = s(w, v1) then cwv1
  else if e = s(w, v2) then cwv2
  else
    let phi : V → Option (Rem4 p w v1 v2) := fun z =>
      if hz : z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w then some ⟨z, hz⟩ else none
    cH (Sym2.map phi e)

private lemma contractExtendColor_rem {V : Type} [DecidableEq V]
    {p w v1 v2 : V} {cH : Sym2 (Option (Rem4 p w v1 v2)) → Fin 2}
    {cpv1 cpv2 cwv1 cwv2 : Fin 2} (x y : Rem4 p w v1 v2) :
    contractExtendColor p w v1 v2 cH cpv1 cpv2 cwv1 cwv2 s(x.1, y.1) = cH s(some x, some y) := by
  have hne1 : s(x.1, y.1) ≠ s(p, v1) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact x.2.2.2.1 h1
    · exact x.2.1 h1
  have hne2 : s(x.1, y.1) ≠ s(p, v2) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact x.2.2.2.1 h1
    · exact x.2.2.1 h1
  have hne3 : s(x.1, y.1) ≠ s(w, v1) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact x.2.2.2.2 h1
    · exact x.2.1 h1
  have hne4 : s(x.1, y.1) ≠ s(w, v2) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact x.2.2.2.2 h1
    · exact x.2.2.1 h1
  dsimp only [contractExtendColor]
  rw [if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4]
  simp only [Sym2.map_mk, dif_pos x.2, dif_pos y.2]

private lemma contractExtendColor_p_rem {V : Type} [DecidableEq V]
    {p w v1 v2 : V} {cH : Sym2 (Option (Rem4 p w v1 v2)) → Fin 2}
    {cpv1 cpv2 cwv1 cwv2 : Fin 2}
    (hpw : p ≠ w) (hpv1 : p ≠ v1) (hpv2 : p ≠ v2)
    (x : Rem4 p w v1 v2) :
    contractExtendColor p w v1 v2 cH cpv1 cpv2 cwv1 cwv2 s(p, x.1) = cH s(none, some x) := by
  have hne1 : s(p, x.1) ≠ s(p, v1) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact x.2.1 h2
    · exact hpv1 h1
  have hne2 : s(p, x.1) ≠ s(p, v2) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact x.2.2.1 h2
    · exact hpv2 h1
  have hne3 : s(p, x.1) ≠ s(w, v1) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hpw h1
    · exact hpv1 h1
  have hne4 : s(p, x.1) ≠ s(w, v2) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hpw h1
    · exact hpv2 h1
  dsimp only [contractExtendColor]
  rw [if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4]
  have hnp : ¬ (p ≠ v1 ∧ p ≠ v2 ∧ p ≠ p ∧ p ≠ w) := fun h => h.2.2.1 rfl
  simp only [Sym2.map_mk, dif_neg hnp, dif_pos x.2]

private lemma contractExtendColor_w_rem {V : Type} [DecidableEq V]
    {p w v1 v2 : V} {cH : Sym2 (Option (Rem4 p w v1 v2)) → Fin 2}
    {cpv1 cpv2 cwv1 cwv2 : Fin 2}
    (hpw : p ≠ w) (hwv1 : w ≠ v1) (hwv2 : w ≠ v2)
    (x : Rem4 p w v1 v2) :
    contractExtendColor p w v1 v2 cH cpv1 cpv2 cwv1 cwv2 s(w, x.1) = cH s(none, some x) := by
  have hne1 : s(w, x.1) ≠ s(p, v1) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hpw.symm h1
    · exact hwv1 h1
  have hne2 : s(w, x.1) ≠ s(p, v2) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hpw.symm h1
    · exact hwv2 h1
  have hne3 : s(w, x.1) ≠ s(w, v1) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact x.2.1 h2
    · exact hwv1 h1
  have hne4 : s(w, x.1) ≠ s(w, v2) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact x.2.2.1 h2
    · exact hwv2 h1
  dsimp only [contractExtendColor]
  rw [if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4]
  have hnw : ¬ (w ≠ v1 ∧ w ≠ v2 ∧ w ≠ p ∧ w ≠ w) := fun h => h.2.2.2 rfl
  simp only [Sym2.map_mk, dif_neg hnw, dif_pos x.2]

/-- Every 2-LF of the 4-to-1 Twin-C4 contraction `twinC4ContractGraph` extends unconditionally to `G`. -/
theorem twinC4_contract_extend_V {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) (hnpw : ¬ G.Adj p w)
    (hdisj : ∀ z : V, G.Adj p z → G.Adj w z → z = v1 ∨ z = v2)
    (cH : Sym2 (Option (Rem4 p w v1 v2)) → Fin 2)
    (hcH : IsLinearColoringV (twinC4ContractGraph G p w v1 v2) cH) :
    HasTwoLF G := by
  classical
  let H := twinC4ContractGraph G p w v1 v2
  obtain ⟨a1, a2, ha12, hpa1, hpa2, hp_only⟩ :=
    outer_pair_of_twinC4 G hp4 hpv1 hpv2 h12 hpw hnpw
  obtain ⟨b1, b2, hb12, hwb1, hwb2, hw_only⟩ :=
    outer_pair_w_of_twinC4 G hw4 hwv1 hwv2 h12 hpw hnpw
  have hdisj_ab : ∀ (a b : Rem4 p w v1 v2), G.Adj p a.1 → G.Adj w b.1 → a ≠ b := by
    intro a b hpa hwb heq
    subst heq
    rcases hdisj a.1 hpa hwb with h | h
    · exact a.2.1 h
    · exact a.2.2.1 h
  have ha1b1 : a1 ≠ b1 := hdisj_ab a1 b1 hpa1 hwb1
  have ha1b2 : a1 ≠ b2 := hdisj_ab a1 b2 hpa1 hwb2
  have ha2b1 : a2 ≠ b1 := hdisj_ab a2 b1 hpa2 hwb1
  have ha2b2 : a2 ≠ b2 := hdisj_ab a2 b2 hpa2 hwb2
  have honly1 : ∀ z : V, G.Adj v1 z → z = p ∨ z = w := by
    obtain ⟨_, _, _, _, _, ho1⟩ := exists_pair_of_degree_eq_two G hv1
    intro z hz
    rcases (ho1 p).mp hpv1.symm with rfl | rfl <;> rcases (ho1 w).mp hwv1.symm with rfl | rfl
    · exact False.elim (hpw rfl)
    · exact (ho1 z).mp hz
    · exact ((ho1 z).mp hz).symm
    · exact False.elim (hpw rfl)
  have honly2 : ∀ z : V, G.Adj v2 z → z = p ∨ z = w := by
    obtain ⟨_, _, _, _, _, ho2⟩ := exists_pair_of_degree_eq_two G hv2
    intro z hz
    rcases (ho2 p).mp hpv2.symm with rfl | rfl <;> rcases (ho2 w).mp hwv2.symm with rfl | rfl
    · exact False.elim (hpw rfl)
    · exact (ho2 z).mp hz
    · exact ((ho2 z).mp hz).symm
    · exact False.elim (hpw rfl)
  have hlinH := (isLinearColoringV_iff_degree H cH).mp hcH
  have hpv1_ne_pv2 : s(p, v1) ≠ s(p, v2) := fun h => by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact h12 h
    · exact hpv2.ne h
  have hpv1_ne_wv1 : s(p, v1) ≠ s(w, v1) := fun h => by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact hpw h
    · exact hpv1.ne h
  have hpv1_ne_wv2 : s(p, v1) ≠ s(w, v2) := fun h => by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact hpw h
    · exact hpv2.ne h
  have hpv2_ne_wv1 : s(p, v2) ≠ s(w, v1) := fun h => by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact hpw h
    · exact hpv1.ne h
  have hpv2_ne_wv2 : s(p, v2) ≠ s(w, v2) := fun h => by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩
    · exact hpw h
    · exact hpv2.ne h
  have hwv1_ne_wv2 : s(w, v1) ≠ s(w, v2) := fun h => by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact h12 h
    · exact hwv2.ne h
  have hrem_deg : ∀ (c : Sym2 V → Fin 2)
      (hc_rem : ∀ x y : Rem4 p w v1 v2, c s(x.1, y.1) = cH s(some x, some y))
      (hc_p : ∀ x : Rem4 p w v1 v2, c s(p, x.1) = cH s(none, some x))
      (hc_w : ∀ x : Rem4 p w v1 v2, c s(w, x.1) = cH s(none, some x))
      (i : Fin 2) (x : Rem4 p w v1 v2),
      (colorClassV G c i).degree x.1 ≤ 2 := by
    intro c hc_rem hc_p hc_w i x
    have hle : (colorClassV G c i).degree x.1 ≤ (colorClassV H cH i).degree (some x) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn (fun y =>
        if y = p ∨ y = w then none else if hy : y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w then some ⟨y, hy⟩ else none)
        ?_ ?_
      · intro y hy
        rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy
        dsimp only
        by_cases hypw : y = p ∨ y = w
        · rw [if_pos hypw, Finset.mem_coe, mem_neighborFinset, colorClassV_adj]
          rcases hypw with hyp | hyw
          · subst hyp
            refine ⟨Or.inl hy.1.symm, ?_⟩
            rw [← hy.2, show s(x.1, y) = s(y, x.1) from Sym2.eq_swap, hc_p x, Sym2.eq_swap]
          · subst hyw
            refine ⟨Or.inr hy.1.symm, ?_⟩
            rw [← hy.2, show s(x.1, y) = s(y, x.1) from Sym2.eq_swap, hc_w x, Sym2.eq_swap]
        · have hy_rem : y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · rintro rfl; rcases honly1 x.1 hy.1.symm with h | h <;> [exact x.2.2.2.1 h; exact x.2.2.2.2 h]
            · rintro rfl; rcases honly2 x.1 hy.1.symm with h | h <;> [exact x.2.2.2.1 h; exact x.2.2.2.2 h]
            · exact fun h => hypw (Or.inl h)
            · exact fun h => hypw (Or.inr h)
          rw [if_neg hypw, dif_pos hy_rem, Finset.mem_coe, mem_neighborFinset, colorClassV_adj]
          refine ⟨hy.1, ?_⟩
          rw [← hy.2, show s(x.1, y) = s(y, x.1) from Sym2.eq_swap, hc_rem ⟨y, hy_rem⟩ x, Sym2.eq_swap]
      · intro y1 hy1 y2 hy2 heq
        rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy1 hy2
        dsimp only at heq
        by_cases h1pw : y1 = p ∨ y1 = w
        · by_cases h2pw : y2 = p ∨ y2 = w
          · rcases h1pw with rfl | rfl <;> rcases h2pw with rfl | rfl
            · rfl
            · exact False.elim ((hdisj x.1 hy1.1.symm hy2.1.symm).elim x.2.1 x.2.2.1)
            · exact False.elim ((hdisj x.1 hy2.1.symm hy1.1.symm).elim x.2.1 x.2.2.1)
            · rfl
          · have h2r : y2 ≠ v1 ∧ y2 ≠ v2 ∧ y2 ≠ p ∧ y2 ≠ w := by
              refine ⟨?_, ?_, fun h => h2pw (Or.inl h), fun h => h2pw (Or.inr h)⟩
              · rintro rfl; rcases honly1 x.1 hy2.1.symm with h | h <;> [exact x.2.2.2.1 h; exact x.2.2.2.2 h]
              · rintro rfl; rcases honly2 x.1 hy2.1.symm with h | h <;> [exact x.2.2.2.1 h; exact x.2.2.2.2 h]
            rw [if_pos h1pw, if_neg h2pw, dif_pos h2r] at heq
            cases heq
        · have h1r : y1 ≠ v1 ∧ y1 ≠ v2 ∧ y1 ≠ p ∧ y1 ≠ w := by
            refine ⟨?_, ?_, fun h => h1pw (Or.inl h), fun h => h1pw (Or.inr h)⟩
            · rintro rfl; rcases honly1 x.1 hy1.1.symm with h | h <;> [exact x.2.2.2.1 h; exact x.2.2.2.2 h]
            · rintro rfl; rcases honly2 x.1 hy1.1.symm with h | h <;> [exact x.2.2.2.1 h; exact x.2.2.2.2 h]
          by_cases h2pw : y2 = p ∨ y2 = w
          · rw [if_neg h1pw, dif_pos h1r, if_pos h2pw] at heq
            cases heq
          · have h2r : y2 ≠ v1 ∧ y2 ≠ v2 ∧ y2 ≠ p ∧ y2 ≠ w := by
              refine ⟨?_, ?_, fun h => h2pw (Or.inl h), fun h => h2pw (Or.inr h)⟩
              · rintro rfl; rcases honly1 x.1 hy2.1.symm with h | h <;> [exact x.2.2.2.1 h; exact x.2.2.2.2 h]
              · rintro rfl; rcases honly2 x.1 hy2.1.symm with h | h <;> [exact x.2.2.2.1 h; exact x.2.2.2.2 h]
            rw [if_neg h1pw, dif_pos h1r, if_neg h2pw, dif_pos h2r] at heq
            exact congrArg Subtype.val (Option.some.inj heq)
    exact hle.trans ((hlinH i).2 (some x))
  have hcol_sum_none := sum_colorClass_degrees H cH none
  have hdeg_none : H.degree none = 4 :=
    twinC4ContractGraph_degree_none_eq hp4 hw4 hpv1 hwv1 hpv2 hwv2 h12 hpw hnpw hdisj
  have hnone0 : (colorClassV H cH 0).degree none = 2 := by
    have h0 := (hlinH 0).2 none
    have h1 := (hlinH 1).2 none
    omega
  have hnone1 : (colorClassV H cH 1).degree none = 2 := by
    have h0 := (hlinH 0).2 none
    have h1 := (hlinH 1).2 none
    omega
  have hnone_exact : ∀ i : Fin 2, (colorClassV H cH i).degree none = 2 := fun i => by
    fin_cases i <;> [exact hnone0; exact hnone1]
  have hcard2 : ∀ u v : V, ({u, v} : Finset V).card ≤ 2 := fun u v =>
    (Finset.card_insert_le u {v}).trans (by simp)
  by_cases ha_eq : cH s(none, some a1) = cH s(none, some a2)
  · let col0 := cH s(none, some a1)
    let opp0 := opp2 col0
    have hnf_col0 : (colorClassV H cH col0).neighborFinset none = {some a1, some a2} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [mem_neighborFinset, colorClassV_adj]
        rcases hy with rfl | rfl
        · exact ⟨Or.inl hpa1, rfl⟩
        · exact ⟨Or.inl hpa2, ha_eq.symm⟩
      · rw [SimpleGraph.card_neighborFinset_eq_degree, hnone_exact col0,
          Finset.card_pair (fun h => ha12 (Option.some.inj h))]
    have hb1_col : cH s(none, some b1) = opp0 := by
      refine fin2_ne_iff_eq_opp2.mp fun hb => ?_
      have hmem : some b1 ∈ (colorClassV H cH col0).neighborFinset none :=
        (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨Or.inr hwb1, hb⟩)
      rw [hnf_col0, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact ha1b1.symm (Option.some.inj h)
      · exact ha2b1.symm (Option.some.inj h)
    have hb2_col : cH s(none, some b2) = opp0 := by
      refine fin2_ne_iff_eq_opp2.mp fun hb => ?_
      have hmem : some b2 ∈ (colorClassV H cH col0).neighborFinset none :=
        (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨Or.inr hwb2, hb⟩)
      rw [hnf_col0, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact ha1b2.symm (Option.some.inj h)
      · exact ha2b2.symm (Option.some.inj h)
    let c := contractExtendColor p w v1 v2 cH opp0 opp0 col0 col0
    have hc_rem : ∀ x y : Rem4 p w v1 v2, c s(x.1, y.1) = cH s(some x, some y) :=
      fun x y => contractExtendColor_rem x y
    have hc_p : ∀ x : Rem4 p w v1 v2, c s(p, x.1) = cH s(none, some x) :=
      fun x => contractExtendColor_p_rem hpw hpv1.ne hpv2.ne x
    have hc_w : ∀ x : Rem4 p w v1 v2, c s(w, x.1) = cH s(none, some x) :=
      fun x => contractExtendColor_w_rem hpw hwv1.ne hwv2.ne x
    refine ⟨c, (isLinearColoringV_iff_degree G c).mpr fun i => ⟨?_, fun v => ?_⟩⟩
    · -- Acyclicity in Case 1:
      intro u0 q hq
      rcases fin2_eq_or_eq i col0 with rfl | rfl
      · have hv1_not : v1 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun b hb _ => by
          rw [colorClassV_adj] at hb
          rcases honly1 b hb.1 with hbp | hbw
          · exfalso
            have hc1 : c s(v1, p) = col0 := hbp ▸ hb.2
            rw [Sym2.eq_swap] at hc1
            dsimp only [c, contractExtendColor] at hc1
            rw [if_pos rfl] at hc1
            exact opp2_ne col0 hc1
          · exact hbw
        have hv2_not : v2 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun b hb _ => by
          rw [colorClassV_adj] at hb
          rcases honly2 b hb.1 with hbp | hbw
          · exfalso
            have hc2 : c s(v2, p) = col0 := hbp ▸ hb.2
            rw [Sym2.eq_swap] at hc2
            dsimp only [c, contractExtendColor] at hc2
            rw [if_neg hpv1_ne_pv2.symm, if_pos rfl] at hc2
            exact opp2_ne col0 hc2
          · exact hbw
        have hw_not : w ∉ q.support := not_mem_cycle_of_nbrs_zero q hq fun b hb hmem => by
          rw [colorClassV_adj] at hb
          rcases hw_only b hb.1 with hbv1 | hbv2 | hbb1 | hbb2
          · exact hv1_not (hbv1 ▸ hmem)
          · exact hv2_not (hbv2 ▸ hmem)
          · exfalso
            have hcb : c s(w, b1.1) = col0 := hbb1 ▸ hb.2
            rw [hc_w b1] at hcb
            exact opp2_ne col0 (hb1_col.symm.trans hcb)
          · exfalso
            have hcb : c s(w, b2.1) = col0 := hbb2 ▸ hb.2
            rw [hc_w b2] at hcb
            exact opp2_ne col0 (hb2_col.symm.trans hcb)
        let Sp : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ w}
        have hall : ∀ z ∈ q.support, z ∈ Sp := fun z hz =>
          ⟨fun h => hv1_not (h ▸ hz), fun h => hv2_not (h ▸ hz), fun h => hw_not (h ▸ hz)⟩
        obtain ⟨q', hq'⟩ := isCycle_sub_induce_of_forall_mem q hq hall
        let fHom : (colorClassV G c col0).induce Sp →g colorClassV H cH col0 :=
          { toFun := fun z => if hz : z.1 = p then none else some ⟨z.1, z.2.1, z.2.2.1, hz, z.2.2.2⟩
            map_rel' := fun {x y} hxy => by
              rw [induce_adj, colorClassV_adj] at hxy
              rw [colorClassV_adj]
              by_cases hxp : x.1 = p
              · have hyp : y.1 ≠ p := hxp ▸ hxy.1.ne'
                rw [dif_pos hxp, dif_neg hyp]
                refine ⟨Or.inl (hxp ▸ hxy.1), ?_⟩
                rw [← hxy.2, congrArg (fun u => c s(u, y.1)) hxp,
                  (hc_p ⟨y.1, y.2.1, y.2.2.1, hyp, y.2.2.2⟩).symm]
              · by_cases hyp : y.1 = p
                · rw [dif_neg hxp, dif_pos hyp, Sym2.eq_swap]
                  refine ⟨Or.inl (hyp ▸ hxy.1.symm), ?_⟩
                  rw [← hxy.2, congrArg (fun u => c s(x.1, u)) hyp,
                    show s(x.1, p) = s(p, x.1) from Sym2.eq_swap,
                    (hc_p ⟨x.1, x.2.1, x.2.2.1, hxp, x.2.2.2⟩).symm]
                · rw [dif_neg hxp, dif_neg hyp]
                  refine ⟨hxy.1, ?_⟩
                  rw [← hxy.2, (hc_rem ⟨x.1, x.2.1, x.2.2.1, hxp, x.2.2.2⟩
                    ⟨y.1, y.2.1, y.2.2.1, hyp, y.2.2.2⟩).symm] }
        have hfinj : Function.Injective fHom := by
          intro x y h
          change (if hz : x.1 = p then none else some (⟨x.1, x.2.1, x.2.2.1, hz, x.2.2.2⟩ : Rem4 p w v1 v2)) =
            (if hz : y.1 = p then none else some (⟨y.1, y.2.1, y.2.2.1, hz, y.2.2.2⟩ : Rem4 p w v1 v2)) at h
          by_cases hxp : x.1 = p <;> by_cases hyp : y.1 = p
          · exact Subtype.ext (hxp.trans hyp.symm)
          · rw [dif_pos hxp, dif_neg hyp] at h; cases h
          · rw [dif_neg hxp, dif_pos hyp] at h; cases h
          · rw [dif_neg hxp, dif_neg hyp] at h
            exact Subtype.ext (congrArg (fun u : Rem4 p w v1 v2 => u.1) (Option.some.inj h))
        exact absurd (isAcyclic_of_inj_hom_p24 fHom hfinj (hlinH col0).1) fun h => h q' hq'
      · have hv1_not : v1 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun b hb _ => by
          rw [colorClassV_adj] at hb
          rcases honly1 b hb.1 with hbp | hbw
          · exact hbp
          · exfalso
            have hc1 : c s(v1, w) = opp2 col0 := hbw ▸ hb.2
            rw [Sym2.eq_swap] at hc1
            dsimp only [c, contractExtendColor] at hc1
            rw [if_neg hpv1_ne_wv1.symm, if_neg hpv2_ne_wv1.symm, if_pos rfl] at hc1
            exact opp2_ne col0 hc1.symm
        have hv2_not : v2 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun b hb _ => by
          rw [colorClassV_adj] at hb
          rcases honly2 b hb.1 with hbp | hbw
          · exact hbp
          · exfalso
            have hc2 : c s(v2, w) = opp2 col0 := hbw ▸ hb.2
            rw [Sym2.eq_swap] at hc2
            dsimp only [c, contractExtendColor] at hc2
            rw [if_neg hpv1_ne_wv2.symm, if_neg hpv2_ne_wv2.symm, if_neg hwv1_ne_wv2.symm, if_pos rfl] at hc2
            exact opp2_ne col0 hc2.symm
        have hp_not : p ∉ q.support := not_mem_cycle_of_nbrs_zero q hq fun b hb hmem => by
          rw [colorClassV_adj] at hb
          rcases hp_only b hb.1 with hbv1 | hbv2 | hba1 | hba2
          · exact hv1_not (hbv1 ▸ hmem)
          · exact hv2_not (hbv2 ▸ hmem)
          · exfalso
            have hca : c s(p, a1.1) = opp2 col0 := hba1 ▸ hb.2
            rw [hc_p a1] at hca
            exact opp2_ne col0 hca.symm
          · exfalso
            have hca : c s(p, a2.1) = opp2 col0 := hba2 ▸ hb.2
            rw [hc_p a2] at hca
            exact (opp2_ne col0).symm (ha_eq.trans hca)
        let Sw : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p}
        have hall : ∀ z ∈ q.support, z ∈ Sw := fun z hz =>
          ⟨fun h => hv1_not (h ▸ hz), fun h => hv2_not (h ▸ hz), fun h => hp_not (h ▸ hz)⟩
        obtain ⟨q', hq'⟩ := isCycle_sub_induce_of_forall_mem q hq hall
        let fHom : (colorClassV G c (opp2 col0)).induce Sw →g colorClassV H cH (opp2 col0) :=
          { toFun := fun z => if hz : z.1 = w then none else some ⟨z.1, z.2.1, z.2.2.1, z.2.2.2, hz⟩
            map_rel' := fun {x y} hxy => by
              rw [induce_adj, colorClassV_adj] at hxy
              rw [colorClassV_adj]
              by_cases hxw : x.1 = w
              · have hyw : y.1 ≠ w := hxw ▸ hxy.1.ne'
                rw [dif_pos hxw, dif_neg hyw]
                refine ⟨Or.inr (hxw ▸ hxy.1), ?_⟩
                rw [← hxy.2, congrArg (fun u => c s(u, y.1)) hxw,
                  (hc_w ⟨y.1, y.2.1, y.2.2.1, y.2.2.2, hyw⟩).symm]
              · by_cases hyw : y.1 = w
                · rw [dif_neg hxw, dif_pos hyw, Sym2.eq_swap]
                  refine ⟨Or.inr (hyw ▸ hxy.1.symm), ?_⟩
                  rw [← hxy.2, congrArg (fun u => c s(x.1, u)) hyw,
                    show s(x.1, w) = s(w, x.1) from Sym2.eq_swap,
                    (hc_w ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, hxw⟩).symm]
                · rw [dif_neg hxw, dif_neg hyw]
                  refine ⟨hxy.1, ?_⟩
                  rw [← hxy.2, (hc_rem ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, hxw⟩
                    ⟨y.1, y.2.1, y.2.2.1, y.2.2.2, hyw⟩).symm] }
        have hfinj : Function.Injective fHom := by
          intro x y h
          change (if hz : x.1 = w then none else some (⟨x.1, x.2.1, x.2.2.1, x.2.2.2, hz⟩ : Rem4 p w v1 v2)) =
            (if hz : y.1 = w then none else some (⟨y.1, y.2.1, y.2.2.1, y.2.2.2, hz⟩ : Rem4 p w v1 v2)) at h
          by_cases hxw : x.1 = w <;> by_cases hyw : y.1 = w
          · exact Subtype.ext (hxw.trans hyw.symm)
          · rw [dif_pos hxw, dif_neg hyw] at h; cases h
          · rw [dif_neg hxw, dif_pos hyw] at h; cases h
          · rw [dif_neg hxw, dif_neg hyw] at h
            exact Subtype.ext (congrArg (fun u : Rem4 p w v1 v2 => u.1) (Option.some.inj h))
        exact absurd (isAcyclic_of_inj_hom_p24 fHom hfinj (hlinH (opp2 col0)).1) fun h => h q' hq'
    · -- Degree bound `<= 2` in Case 1:
      by_cases hv_v1 : v = v1
      · subst hv_v1
        exact (degree_le_of_le (colorClassV_le G c i) v).trans (by omega)
      · by_cases hv_v2 : v = v2
        · subst hv_v2
          exact (degree_le_of_le (colorClassV_le G c i) v).trans (by omega)
        · by_cases hvp : v = p
          · have hsub : (colorClassV G c i).neighborFinset v ⊆
                if i = col0 then {a1.1, a2.1} else {v1, v2} := by
              intro y hy
              rw [mem_neighborFinset, colorClassV_adj] at hy
              rcases hp_only y (hvp ▸ hy.1) with hy1 | hy2 | hya1 | hya2
              · have hc1 : c s(p, v1) = i := hvp ▸ hy1 ▸ hy.2
                dsimp only [c, contractExtendColor] at hc1
                rw [if_pos rfl] at hc1
                have hne : i ≠ col0 := by rw [← hc1]; exact opp2_ne col0
                simp [hne, hy1]
              · have hc2 : c s(p, v2) = i := hvp ▸ hy2 ▸ hy.2
                dsimp only [c, contractExtendColor] at hc2
                rw [if_neg hpv1_ne_pv2.symm, if_pos rfl] at hc2
                have hne : i ≠ col0 := by rw [← hc2]; exact opp2_ne col0
                simp [hne, hy2]
              · have hc3 : c s(p, a1.1) = i := hvp ▸ hya1 ▸ hy.2
                rw [hc_p a1] at hc3
                have heq : i = col0 := hc3.symm
                simp [heq, hya1]
              · have hc4 : c s(p, a2.1) = i := hvp ▸ hya2 ▸ hy.2
                rw [hc_p a2] at hc4
                have heq : i = col0 := hc4.symm.trans ha_eq.symm
                simp [heq, hya2]
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact (Finset.card_le_card hsub).trans (by split_ifs <;> exact hcard2 _ _)
          · by_cases hvw : v = w
            · have hsub : (colorClassV G c i).neighborFinset v ⊆
                  if i = col0 then {v1, v2} else {b1.1, b2.1} := by
                intro y hy
                rw [mem_neighborFinset, colorClassV_adj] at hy
                rcases hw_only y (hvw ▸ hy.1) with hy1 | hy2 | hyb1 | hyb2
                · have hc1 : c s(w, v1) = i := hvw ▸ hy1 ▸ hy.2
                  dsimp only [c, contractExtendColor] at hc1
                  rw [if_neg hpv1_ne_wv1.symm, if_neg hpv2_ne_wv1.symm, if_pos rfl] at hc1
                  have heq : i = col0 := hc1.symm
                  simp [heq, hy1]
                · have hc2 : c s(w, v2) = i := hvw ▸ hy2 ▸ hy.2
                  dsimp only [c, contractExtendColor] at hc2
                  rw [if_neg hpv1_ne_wv2.symm, if_neg hpv2_ne_wv2.symm, if_neg hwv1_ne_wv2.symm, if_pos rfl] at hc2
                  have heq : i = col0 := hc2.symm
                  simp [heq, hy2]
                · have hc3 : c s(w, b1.1) = i := hvw ▸ hyb1 ▸ hy.2
                  rw [hc_w b1] at hc3
                  have hne : i ≠ col0 := by rw [← hc3, hb1_col]; exact opp2_ne col0
                  simp [hne, hyb1]
                · have hc4 : c s(w, b2.1) = i := hvw ▸ hyb2 ▸ hy.2
                  rw [hc_w b2] at hc4
                  have hne : i ≠ col0 := by rw [← hc4, hb2_col]; exact opp2_ne col0
                  simp [hne, hyb2]
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact (Finset.card_le_card hsub).trans (by split_ifs <;> exact hcard2 _ _)
            · exact hrem_deg c hc_rem hc_p hc_w i ⟨v, hv_v1, hv_v2, hvp, hvw⟩
  · -- Case 2: `cH(none, some a1) != cH(none, some a2)`
    let c_a1 := cH s(none, some a1)
    let c_a2 := opp2 c_a1
    have ha2_col : cH s(none, some a2) = c_a2 := fin2_ne_iff_eq_opp2.mp (Ne.symm ha_eq)
    have hnf_exact : (H.neighborFinset none).card = 4 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_none]
    have hnot_both_b : ¬ (cH s(none, some b1) = c_a1 ∧ cH s(none, some b2) = c_a1) := by
      rintro ⟨hb1', hb2'⟩
      have hsub : {some a1, some b1, some b2} ⊆ (colorClassV H cH c_a1).neighborFinset none := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
        rw [mem_neighborFinset, colorClassV_adj]
        rcases hy with rfl | rfl | rfl
        · exact ⟨Or.inl hpa1, rfl⟩
        · exact ⟨Or.inr hwb1, hb1'⟩
        · exact ⟨Or.inr hwb2, hb2'⟩
      have h3 : 3 ≤ ((colorClassV H cH c_a1).neighborFinset none).card := by
        refine (Finset.card_le_card hsub).trans' ?_
        rw [Finset.card_insert_of_notMem (by simp [ha1b1, ha1b2]),
          Finset.card_pair (fun h => hb12 (Option.some.inj h))]
      rw [SimpleGraph.card_neighborFinset_eq_degree, hnone_exact c_a1] at h3
      omega
    have hnot_both_b_opp : ¬ (cH s(none, some b1) = c_a2 ∧ cH s(none, some b2) = c_a2) := by
      rintro ⟨hb1', hb2'⟩
      have hsub : {some a2, some b1, some b2} ⊆ (colorClassV H cH c_a2).neighborFinset none := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy
        rw [mem_neighborFinset, colorClassV_adj]
        rcases hy with rfl | rfl | rfl
        · exact ⟨Or.inl hpa2, ha2_col⟩
        · exact ⟨Or.inr hwb1, hb1'⟩
        · exact ⟨Or.inr hwb2, hb2'⟩
      have h3 : 3 ≤ ((colorClassV H cH c_a2).neighborFinset none).card := by
        refine (Finset.card_le_card hsub).trans' ?_
        rw [Finset.card_insert_of_notMem (by simp [ha2b1, ha2b2]),
          Finset.card_pair (fun h => hb12 (Option.some.inj h))]
      rw [SimpleGraph.card_neighborFinset_eq_degree, hnone_exact c_a2] at h3
      omega
    have hbm_ex : ∃ bm bo : Rem4 p w v1 v2, (bm = b1 ∧ bo = b2 ∨ bm = b2 ∧ bo = b1) ∧
        cH s(none, some bm) = c_a1 ∧ cH s(none, some bo) = c_a2 := by
      rcases fin2_eq_or_eq (cH s(none, some b1)) c_a1 with hb1_1 | hb1_2
      · rcases fin2_eq_or_eq (cH s(none, some b2)) c_a1 with hb2_1 | hb2_2
        · exact False.elim (hnot_both_b ⟨hb1_1, hb2_1⟩)
        · exact ⟨b1, b2, Or.inl ⟨rfl, rfl⟩, hb1_1, hb2_2⟩
      · rcases fin2_eq_or_eq (cH s(none, some b2)) c_a1 with hb2_1 | hb2_2
        · exact ⟨b2, b1, Or.inr ⟨rfl, rfl⟩, hb2_1, hb1_2⟩
        · exact False.elim (hnot_both_b_opp ⟨hb1_2, hb2_2⟩)
    obtain ⟨bm, bo, hbm_cases, hbm_col, hbo_col⟩ := hbm_ex
    have hw_only' : ∀ z : V, G.Adj w z → z = v1 ∨ z = v2 ∨ z = bm.1 ∨ z = bo.1 := fun z hz => by
      rcases hbm_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hw_only z hz
      · rcases hw_only z hz with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
    have hbm_bo_ne : bm ≠ bo := by
      rcases hbm_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hb12; exact hb12.symm]
    have ha1bm : a1 ≠ bm := by
      rcases hbm_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ha1b1; exact ha1b2]
    have ha2bo : a2 ≠ bo := by
      rcases hbm_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact ha2b2; exact ha2b1]
    let c := contractExtendColor p w v1 v2 cH c_a1 c_a2 c_a1 c_a2
    have hc_rem : ∀ x y : Rem4 p w v1 v2, c s(x.1, y.1) = cH s(some x, some y) :=
      fun x y => contractExtendColor_rem x y
    have hc_p : ∀ x : Rem4 p w v1 v2, c s(p, x.1) = cH s(none, some x) :=
      fun x => contractExtendColor_p_rem hpw hpv1.ne hpv2.ne x
    have hc_w : ∀ x : Rem4 p w v1 v2, c s(w, x.1) = cH s(none, some x) :=
      fun x => contractExtendColor_w_rem hpw hwv1.ne hwv2.ne x
    refine ⟨c, (isLinearColoringV_iff_degree G c).mpr fun i => ⟨?_, fun v => ?_⟩⟩
    · rcases fin2_eq_or_eq i c_a1 with rfl | rfl
      · refine isAcyclic_of_subdiv3_chain v1 v2 (Or.inl ⟨rfl, rfl⟩)
          (colorClassV H cH c_a1) (hlinH c_a1).1 hpw
          a1.2 bm.2 (fun h => ha1bm (Subtype.ext h)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro z hz
          rw [colorClassV_adj] at hz
          rcases honly2 z hz.1 with hzp | hzw
          · have hcp : c s(p, v2) = c_a1 := by
              rw [Sym2.eq_swap]; exact hzp ▸ hz.2
            dsimp only [c, contractExtendColor] at hcp
            rw [if_neg hpv1_ne_pv2.symm, if_pos rfl] at hcp
            exact opp2_ne c_a1 hcp
          · have hcw : c s(w, v2) = c_a1 := by
              rw [Sym2.eq_swap]; exact hzw ▸ hz.2
            dsimp only [c, contractExtendColor] at hcw
            rw [if_neg hpv1_ne_wv2.symm, if_neg hpv2_ne_wv2.symm, if_neg hwv1_ne_wv2.symm, if_pos rfl] at hcw
            exact opp2_ne c_a1 hcw
        · intro z hz
          exact honly1 z ((colorClassV_adj _ _ _ _ _).mp hz).1
        · intro z hz
          rw [colorClassV_adj] at hz
          rcases hp_only z hz.1 with hzv1 | hzv2 | hza1 | hza2
          · exact Or.inl hzv1
          · exfalso
            have hcp : c s(p, v2) = c_a1 := hzv2 ▸ hz.2
            dsimp only [c, contractExtendColor] at hcp
            rw [if_neg hpv1_ne_pv2.symm, if_pos rfl] at hcp
            exact opp2_ne c_a1 hcp
          · exact Or.inr hza1
          · exfalso
            have hca : c s(p, a2.1) = c_a1 := hza2 ▸ hz.2
            rw [hc_p a2, ha2_col] at hca
            exact opp2_ne c_a1 hca
        · intro z hz
          rw [colorClassV_adj] at hz
          rcases hw_only' z hz.1 with hzv1 | hzv2 | hzbm | hzbo
          · exact Or.inl hzv1
          · exfalso
            have hcw : c s(w, v2) = c_a1 := hzv2 ▸ hz.2
            dsimp only [c, contractExtendColor] at hcw
            rw [if_neg hpv1_ne_wv2.symm, if_neg hpv2_ne_wv2.symm, if_neg hwv1_ne_wv2.symm, if_pos rfl] at hcw
            exact opp2_ne c_a1 hcw
          · exact Or.inr hzbm
          · exfalso
            have hcb : c s(w, bo.1) = c_a1 := hzbo ▸ hz.2
            rw [hc_w bo, hbo_col] at hcb
            exact opp2_ne c_a1 hcb
        · intro x y hxy
          rw [colorClassV_adj] at hxy ⊢
          refine ⟨hxy.1, ?_⟩
          rw [← hxy.2, hc_rem x y]
        · rw [colorClassV_adj]
          exact ⟨Or.inl hpa1, rfl⟩
        · rw [colorClassV_adj]
          refine ⟨Or.inr ?_, hbm_col⟩
          rcases hbm_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      · refine isAcyclic_of_subdiv3_chain v2 v1 (Or.inr ⟨rfl, rfl⟩)
          (colorClassV H cH c_a2) (hlinH c_a2).1 hpw
          a2.2 bo.2 (fun h => ha2bo (Subtype.ext h)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro z hz
          rw [colorClassV_adj] at hz
          rcases honly1 z hz.1 with hzp | hzw
          · have hcp : c s(p, v1) = c_a2 := by
              rw [Sym2.eq_swap]; exact hzp ▸ hz.2
            dsimp only [c, contractExtendColor] at hcp
            rw [if_pos rfl] at hcp
            exact opp2_ne c_a1 hcp.symm
          · have hcw : c s(w, v1) = c_a2 := by
              rw [Sym2.eq_swap]; exact hzw ▸ hz.2
            dsimp only [c, contractExtendColor] at hcw
            rw [if_neg hpv1_ne_wv1.symm, if_neg hpv2_ne_wv1.symm, if_pos rfl] at hcw
            exact opp2_ne c_a1 hcw.symm
        · intro z hz
          exact honly2 z ((colorClassV_adj _ _ _ _ _).mp hz).1
        · intro z hz
          rw [colorClassV_adj] at hz
          rcases hp_only z hz.1 with hzv1 | hzv2 | hza1 | hza2
          · exfalso
            have hcp : c s(p, v1) = c_a2 := hzv1 ▸ hz.2
            dsimp only [c, contractExtendColor] at hcp
            rw [if_pos rfl] at hcp
            exact opp2_ne c_a1 hcp.symm
          · exact Or.inl hzv2
          · exfalso
            have hca : c s(p, a1.1) = c_a2 := hza1 ▸ hz.2
            rw [hc_p a1] at hca
            exact opp2_ne c_a1 hca.symm
          · exact Or.inr hza2
        · intro z hz
          rw [colorClassV_adj] at hz
          rcases hw_only' z hz.1 with hzv1 | hzv2 | hzbm | hzbo
          · exfalso
            have hcw : c s(w, v1) = c_a2 := hzv1 ▸ hz.2
            dsimp only [c, contractExtendColor] at hcw
            rw [if_neg hpv1_ne_wv1.symm, if_neg hpv2_ne_wv1.symm, if_pos rfl] at hcw
            exact opp2_ne c_a1 hcw.symm
          · exact Or.inl hzv2
          · exfalso
            have hcb : c s(w, bm.1) = c_a2 := hzbm ▸ hz.2
            rw [hc_w bm, hbm_col] at hcb
            exact opp2_ne c_a1 hcb.symm
          · exact Or.inr hzbo
        · intro x y hxy
          rw [colorClassV_adj] at hxy ⊢
          refine ⟨hxy.1, ?_⟩
          change _ = opp2 c_a1
          rw [← hxy.2, hc_rem x y]
        · rw [colorClassV_adj]
          exact ⟨Or.inl hpa2, ha2_col⟩
        · rw [colorClassV_adj]
          refine ⟨Or.inr ?_, hbo_col⟩
          rcases hbm_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · by_cases hv_v1 : v = v1
      · subst hv_v1; exact (degree_le_of_le (colorClassV_le G c i) v).trans (by omega)
      · by_cases hv_v2 : v = v2
        · subst hv_v2; exact (degree_le_of_le (colorClassV_le G c i) v).trans (by omega)
        · by_cases hvp : v = p
          · have hsub : (colorClassV G c i).neighborFinset v ⊆
                if i = c_a1 then {v1, a1.1} else {v2, a2.1} := by
              intro y hy
              rw [mem_neighborFinset, colorClassV_adj] at hy
              rcases hp_only y (hvp ▸ hy.1) with hy1 | hy2 | hya1 | hya2
              · have hc1 : c s(p, v1) = i := hvp ▸ hy1 ▸ hy.2
                dsimp only [c, contractExtendColor] at hc1
                rw [if_pos rfl] at hc1
                have heq : i = c_a1 := hc1.symm
                rw [heq]; simp [hy1]
              · have hc2 : c s(p, v2) = i := hvp ▸ hy2 ▸ hy.2
                dsimp only [c, contractExtendColor] at hc2
                rw [if_neg hpv1_ne_pv2.symm, if_pos rfl] at hc2
                have hne : i ≠ c_a1 := by rw [← hc2]; exact opp2_ne c_a1
                simp [hne, hy2]
              · have hc3 : c s(p, a1.1) = i := hvp ▸ hya1 ▸ hy.2
                rw [hc_p a1] at hc3
                have heq : i = c_a1 := hc3.symm
                rw [heq]; simp [hya1]
              · have hc4 : c s(p, a2.1) = i := hvp ▸ hya2 ▸ hy.2
                rw [hc_p a2, ha2_col] at hc4
                have hne : i ≠ c_a1 := by rw [← hc4]; exact opp2_ne c_a1
                simp [hne, hya2]
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact (Finset.card_le_card hsub).trans (by split_ifs <;> exact hcard2 _ _)
          · by_cases hvw : v = w
            · have hsub : (colorClassV G c i).neighborFinset v ⊆
                  if i = c_a1 then {v1, bm.1} else {v2, bo.1} := by
                intro y hy
                rw [mem_neighborFinset, colorClassV_adj] at hy
                rcases hw_only' y (hvw ▸ hy.1) with hy1 | hy2 | hybm | hybo
                · have hc1 : c s(w, v1) = i := hvw ▸ hy1 ▸ hy.2
                  dsimp only [c, contractExtendColor] at hc1
                  rw [if_neg hpv1_ne_wv1.symm, if_neg hpv2_ne_wv1.symm, if_pos rfl] at hc1
                  have heq : i = c_a1 := hc1.symm
                  rw [heq]; simp [hy1]
                · have hc2 : c s(w, v2) = i := hvw ▸ hy2 ▸ hy.2
                  dsimp only [c, contractExtendColor] at hc2
                  rw [if_neg hpv1_ne_wv2.symm, if_neg hpv2_ne_wv2.symm, if_neg hwv1_ne_wv2.symm, if_pos rfl] at hc2
                  have hne : i ≠ c_a1 := by rw [← hc2]; exact opp2_ne c_a1
                  simp [hne, hy2]
                · have hc3 : c s(w, bm.1) = i := hvw ▸ hybm ▸ hy.2
                  rw [hc_w bm, hbm_col] at hc3
                  have heq : i = c_a1 := hc3.symm
                  rw [heq]; simp [hybm]
                · have hc4 : c s(w, bo.1) = i := hvw ▸ hybo ▸ hy.2
                  rw [hc_w bo, hbo_col] at hc4
                  have hne : i ≠ c_a1 := by rw [← hc4]; exact opp2_ne c_a1
                  simp [hne, hybo]
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact (Finset.card_le_card hsub).trans (by split_ifs <;> exact hcard2 _ _)
            · exact hrem_deg c hc_rem hc_p hc_w i ⟨v, hv_v1, hv_v2, hvp, hvw⟩

lemma min_evenDeg24_no_twodeg_twinC4_contract {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) {p w v1 v2 : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hdisj : ∀ z : Fin n, G.Adj p z → G.Adj w z → z = v1 ∨ z = v2) :
    ¬ IsDegenerateV (twinC4ContractGraph G p w v1 v2) 2 := by
  intro hdegH
  obtain ⟨hnpw, _, _⟩ := even24_twinC4_nonadj_and_sub G hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
  have hevenH := twinC4ContractGraph_isEvenDeg24 hmin.2.1 hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw hnpw hdisj
  have hlt := @twinC4ContractGraph_card_lt _ _ _ p w v1 v2 hpv1.ne
  rw [Fintype.card_fin] at hlt
  obtain ⟨cH, hcH⟩ := hasTwoLF_of_min_sub_p24 hmin (twinC4ContractGraph G p w v1 v2) hlt hdegH hevenH
  exact hmin.2.2.1 (twinC4_contract_extend_V hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw hnpw hdisj cH hcH)

end TwinC4Contraction

section TwinC4CommonNbrStar

private lemma sym2_ne_of_four_p24 {V : Type} {x1 y1 x2 y2 : V}
    (h1 : x1 ≠ x2 ∨ y1 ≠ y2) (h2 : x1 ≠ y2 ∨ y1 ≠ x2) :
    s(x1, y1) ≠ s(x2, y2) := by
  intro h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h11, h12⟩ | ⟨h21, h22⟩
  · exact h1.elim (fun hn => hn h11) (fun hn => hn h12)
  · exact h2.elim (fun hn => hn h21) (fun hn => hn h22)

private lemma sym2_ne_shared {V : Type} {a b c : V} (hbc : b ≠ c) : s(a, b) ≠ s(a, c) := by
  intro h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, h⟩ | ⟨hac, hba⟩
  · exact hbc h
  · exact hbc (hba.trans hac)

private lemma sym2_ne_shared_right {V : Type} {a b c : V} (hab : a ≠ b) : s(a, c) ≠ s(b, c) := by
  rw [Sym2.eq_swap (a := a) (b := c), Sym2.eq_swap (a := b) (b := c)]
  exact sym2_ne_shared hab

private lemma sym2_ne_first_disj {V : Type} {a b c d : V} (hac : a ≠ c) (had : a ≠ d) :
    s(a, b) ≠ s(c, d) :=
  sym2_ne_of_four_p24 (Or.inl hac) (Or.inl had)

private lemma exists_fourth_nbr_of_twinC4 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p w v1 v2 x : V}
    (hp4 : G.degree p = 4) (hpv1 : G.Adj p v1) (hpv2 : G.Adj p v2) (hpx : G.Adj p x)
    (h12 : v1 ≠ v2) (hxv1 : x ≠ v1) (hxv2 : x ≠ v2) (hnpw : ¬ G.Adj p w) :
    ∃ a : V, a ≠ v1 ∧ a ≠ v2 ∧ a ≠ x ∧ a ≠ p ∧ a ≠ w ∧ G.Adj p a ∧
      ∀ z : V, G.Adj p z → z = v1 ∨ z = v2 ∨ z = x ∨ z = a := by
  let S : Finset V := (((G.neighborFinset p).erase v1).erase v2).erase x
  have hv1_m : v1 ∈ G.neighborFinset p := (mem_neighborFinset G p v1).mpr hpv1
  have hv2_m : v2 ∈ (G.neighborFinset p).erase v1 :=
    Finset.mem_erase.mpr ⟨h12.symm, (mem_neighborFinset G p v2).mpr hpv2⟩
  have hx_m : x ∈ ((G.neighborFinset p).erase v1).erase v2 :=
    Finset.mem_erase.mpr ⟨hxv2, Finset.mem_erase.mpr ⟨hxv1, (mem_neighborFinset G p x).mpr hpx⟩⟩
  have hcard : S.card = 1 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem hx_m, Finset.card_erase_of_mem hv2_m,
      Finset.card_erase_of_mem hv1_m, SimpleGraph.card_neighborFinset_eq_degree, hp4]
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard
  have haS : a ∈ S := by rw [ha_eq]; simp
  dsimp [S] at haS
  rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, mem_neighborFinset] at haS
  have haw : a ≠ w := fun h => hnpw (h ▸ haS.2.2.2)
  refine ⟨a, haS.2.2.1, haS.2.1, haS.1, haS.2.2.2.ne', haw, haS.2.2.2, fun z hz => ?_⟩
  by_cases hz1 : z = v1
  · exact Or.inl hz1
  · by_cases hz2 : z = v2
    · exact Or.inr (Or.inl hz2)
    · by_cases hzx : z = x
      · exact Or.inr (Or.inr (Or.inl hzx))
      · have hzS : z ∈ S := by
          dsimp [S]
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase, mem_neighborFinset]
          exact ⟨hzx, hz2, hz1, hz⟩
        rw [ha_eq, Finset.mem_singleton] at hzS
        exact Or.inr (Or.inr (Or.inr hzS))

private lemma deg2_only_two_nbrs {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v p w : V}
    (hv2 : G.degree v = 2) (hpv : G.Adj p v) (hwv : G.Adj w v) (hpw : p ≠ w) :
    ∀ z : V, G.Adj v z → z = p ∨ z = w := by
  obtain ⟨_, _, _, _, _, ho⟩ := exists_pair_of_degree_eq_two G hv2
  intro z hz
  rcases (ho p).mp hpv.symm with rfl | rfl <;> rcases (ho w).mp hwv.symm with rfl | rfl
  · exact False.elim (hpw rfl)
  · exact (ho z).mp hz
  · exact ((ho z).mp hz).symm
  · exact False.elim (hpw rfl)

private lemma H0_degree_eq_of_induce_drop {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p w v1 v2 : V}
    (z : Rem4 p w v1 v2) :
    (G.induce ({u : V | u ≠ v1 ∧ u ≠ v2 ∧ u ≠ p ∧ u ≠ w} : Set V)).degree z +
      (Finset.univ.filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w) ∧ G.Adj z.1 y)).card =
      G.degree z.1 := by
  let SH : Set V := {u : V | u ≠ v1 ∧ u ≠ v2 ∧ u ≠ p ∧ u ≠ w}
  have h1 : (G.induce SH).degree z =
      ((G.neighborFinset z.1).filter (fun y : V => y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu
      rw [mem_neighborFinset, induce_adj] at hu
      exact Finset.mem_filter.mpr ⟨(mem_neighborFinset G z.1 u.1).mpr hu, u.2⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro y hy
      rw [Finset.mem_filter, mem_neighborFinset] at hy
      exact ⟨⟨y, hy.2⟩, (mem_neighborFinset (G.induce SH) z ⟨y, hy.2⟩).mpr hy.1, rfl⟩
  have h2 : (Finset.univ.filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w) ∧ G.Adj z.1 y)).card =
      ((G.neighborFinset z.1).filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w))).card := by
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
    exact and_comm
  have hdisj : Disjoint ((G.neighborFinset z.1).filter (fun y : V => y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w))
      ((G.neighborFinset z.1).filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w))) :=
    Finset.disjoint_left.mpr fun _ hy1 hy2 => (Finset.mem_filter.mp hy2).2 (Finset.mem_filter.mp hy1).2
  have hunion : (G.neighborFinset z.1).filter (fun y : V => y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w) ∪
      (G.neighborFinset z.1).filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w)) = G.neighborFinset z.1 := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hsum_card := Finset.card_union_of_disjoint hdisj
  rw [hunion, SimpleGraph.card_neighborFinset_eq_degree] at hsum_card
  change (G.induce SH).degree z + _ = G.degree z.1
  rw [h1, h2, hsum_card]

private lemma drop_filter_card_two_pw {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p w v1 v2 x : V}
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hpw : p ≠ w) (hxv1 : x ≠ v1) (hxv2 : x ≠ v2) :
    (Finset.univ.filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w) ∧ G.Adj x y)).card = 2 := by
  have ho1 := deg2_only_two_nbrs G hv1 hpv1 hwv1 hpw
  have ho2 := deg2_only_two_nbrs G hv2 hpv2 hwv2 hpw
  have heq : Finset.univ.filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w) ∧ G.Adj x y) = {p, w} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hnot, hadj⟩
      by_cases hyp : y = p
      · exact Or.inl hyp
      · by_cases hyw : y = w
        · exact Or.inr hyw
        · by_cases hy1 : y = v1
          · subst hy1
            rcases ho1 x hadj.symm with rfl | rfl
            · exact False.elim (hpx.ne' rfl)
            · exact False.elim (hwx.ne' rfl)
          · have hy2 : y = v2 := by by_contra h; exact hnot ⟨hy1, h, hyp, hyw⟩
            subst hy2
            rcases ho2 x hadj.symm with rfl | rfl
            · exact False.elim (hpx.ne' rfl)
            · exact False.elim (hwx.ne' rfl)
    · rintro (rfl | rfl)
      · exact ⟨fun h => h.2.2.1 rfl, hpx.symm⟩
      · exact ⟨fun h => h.2.2.2 rfl, hwx.symm⟩
  rw [heq, Finset.card_pair hpw]

private lemma drop_filter_card_one_p {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p w v1 v2 a : V}
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (hpa : G.Adj p a) (hnwa : ¬ G.Adj w a)
    (hpw : p ≠ w) (hnpw : ¬ G.Adj p w) :
    (Finset.univ.filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w) ∧ G.Adj a y)).card = 1 := by
  have ho1 := deg2_only_two_nbrs G hv1 hpv1 hwv1 hpw
  have ho2 := deg2_only_two_nbrs G hv2 hpv2 hwv2 hpw
  have heq : Finset.univ.filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w) ∧ G.Adj a y) = {p} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hnot, hadj⟩
      by_cases hyp : y = p
      · exact hyp
      · by_cases hyw : y = w
        · subst hyw; exact False.elim (hnwa hadj.symm)
        · by_cases hy1 : y = v1
          · subst hy1
            rcases ho1 a hadj.symm with rfl | rfl
            · exact False.elim (hpa.ne' rfl)
            · exact False.elim (hnpw (hpa))
          · have hy2 : y = v2 := by by_contra h; exact hnot ⟨hy1, h, hyp, hyw⟩
            subst hy2
            rcases ho2 a hadj.symm with rfl | rfl
            · exact False.elim (hpa.ne' rfl)
            · exact False.elim (hnpw hpa)
    · rintro rfl
      exact ⟨fun h => h.2.2.1 rfl, hpa.symm⟩
  rw [heq, Finset.card_singleton]

private lemma drop_filter_card_zero_other {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p w v1 v2 x a b : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (hpx : G.Adj p x) (hwx : G.Adj w x) (hpa : G.Adj p a) (hwb : G.Adj w b)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) (hnpw : ¬ G.Adj p w)
    (hxv1 : x ≠ v1) (hxv2 : x ≠ v2)
    (ha_ne : a ≠ v1 ∧ a ≠ v2 ∧ a ≠ x) (hb_ne : b ≠ v1 ∧ b ≠ v2 ∧ b ≠ x)
    (z : Rem4 p w v1 v2) (hzx : z.1 ≠ x) (hza : z.1 ≠ a) (hzb : z.1 ≠ b) :
    (Finset.univ.filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w) ∧ G.Adj z.1 y)).card = 0 := by
  obtain ⟨a', ha'1, ha'2, ha'x, _, _, hpa', hp_only'⟩ :=
    exists_fourth_nbr_of_twinC4 G hp4 hpv1 hpv2 hpx h12 hxv1 hxv2 hnpw
  have ha'eq : a' = a := by
    rcases hp_only' a hpa with h | h | h | h
    · exact False.elim (ha_ne.1 h)
    · exact False.elim (ha_ne.2.1 h)
    · exact False.elim (ha_ne.2.2 h)
    · exact h.symm
  subst ha'eq
  obtain ⟨b', hb'1, hb'2, hb'x, _, _, hwb', hw_only'⟩ :=
    exists_fourth_nbr_of_twinC4 G hw4 hwv1 hwv2 hwx h12 hxv1 hxv2 (fun h => hnpw h.symm)
  have hb'eq : b' = b := by
    rcases hw_only' b hwb with h | h | h | h
    · exact False.elim (hb_ne.1 h)
    · exact False.elim (hb_ne.2.1 h)
    · exact False.elim (hb_ne.2.2 h)
    · exact h.symm
  subst hb'eq
  have ho1 := deg2_only_two_nbrs G hv1 hpv1 hwv1 hpw
  have ho2 := deg2_only_two_nbrs G hv2 hpv2 hwv2 hpw
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro y _ ⟨hnot, hadj⟩
  by_cases hyp : y = p
  · subst hyp
    rcases hp_only' z.1 hadj.symm with h | h | h | h
    · exact z.2.1 h
    · exact z.2.2.1 h
    · exact hzx h
    · exact hza h
  · by_cases hyw : y = w
    · subst hyw
      rcases hw_only' z.1 hadj.symm with h | h | h | h
      · exact z.2.1 h
      · exact z.2.2.1 h
      · exact hzx h
      · exact hzb h
    · by_cases hy1 : y = v1
      · subst hy1
        rcases ho1 z.1 hadj.symm with h | h
        · exact z.2.2.2.1 h
        · exact z.2.2.2.2 h
      · have hy2 : y = v2 := by by_contra h; exact hnot ⟨hy1, h, hyp, hyw⟩
        subst hy2
        rcases ho2 z.1 hadj.symm with h | h
        · exact z.2.2.2.1 h
        · exact z.2.2.2.2 h

theorem twinC4_common_nbr_star_isDeg_and_even24 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (heven : IsEvenDeg24 G)
    {p w v1 v2 x a b : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2) (hx4 : G.degree x = 4)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hpa : G.Adj p a) (hwb : G.Adj w b)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) (hnpw : ¬ G.Adj p w)
    (hxv1 : x ≠ v1) (hxv2 : x ≠ v2)
    (ha_ne : a ≠ v1 ∧ a ≠ v2 ∧ a ≠ x) (hna_w : ¬ G.Adj w a)
    (hb_ne : b ≠ v1 ∧ b ≠ v2 ∧ b ≠ x) (hnb_p : ¬ G.Adj p b) (hab : a ≠ b) :
    let SH : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
    let H0 := G.induce SH
    let xH : Rem4 p w v1 v2 := ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩
    let aH : Rem4 p w v1 v2 := ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩
    let bH : Rem4 p w v1 v2 := ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩
    let Hz := starGraph H0 aH bH
    Fintype.card (Option (Rem4 p w v1 v2)) < Fintype.card V ∧
      IsDegenerateV Hz 2 ∧ IsEvenDeg24 Hz ∧ Hz.degree (some xH) = 2 ∧ H0.degree xH = 2 := by
  let SH : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
  let H0 := G.induce SH
  let xH : Rem4 p w v1 v2 := ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩
  let aH : Rem4 p w v1 v2 := ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩
  let bH : Rem4 p w v1 v2 := ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩
  let Hz := starGraph H0 aH bH
  have habH : aH ≠ bH := fun h => hab (congrArg (fun u : Rem4 p w v1 v2 => u.1) h)
  have hlt : Fintype.card (Option (Rem4 p w v1 v2)) < Fintype.card V :=
    @twinC4ContractGraph_card_lt _ _ _ p w v1 v2 hpv1.ne
  have hdegHz : IsDegenerateV Hz 2 :=
    isDegenerateV_starGraph aH bH (isDegenerateV_induce G hdeg SH)
  have hdx0 : H0.degree xH = 2 := by
    have hsum := H0_degree_eq_of_induce_drop G xH
    have hd2 := drop_filter_card_two_pw G hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpw hxv1 hxv2
    change H0.degree xH +
      (Finset.univ.filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w) ∧ G.Adj x y)).card = G.degree x at hsum
    omega
  have hdxz : Hz.degree (some xH) = 2 := by
    rw [starGraph_degree_some_eq_p24]
    have hne : ¬ (xH = aH ∨ xH = bH) := by
      rintro (h | h)
      · exact ha_ne.2.2 (congrArg (fun u : Rem4 p w v1 v2 => u.1) h).symm
      · exact hb_ne.2.2 (congrArg (fun u : Rem4 p w v1 v2 => u.1) h).symm
    rw [if_neg hne, Nat.add_zero, hdx0]
  have hda0 : H0.degree aH + 1 = G.degree a := by
    have hsum := H0_degree_eq_of_induce_drop G aH
    have hd1 := drop_filter_card_one_p G hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpa hna_w hpw hnpw
    change H0.degree aH +
      (Finset.univ.filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w) ∧ G.Adj a y)).card = G.degree a at hsum
    omega
  have hdb0 : H0.degree bH + 1 = G.degree b := by
    have hsum := H0_degree_eq_of_induce_drop G bH
    have hsum_swap : (Finset.univ.filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w) ∧ G.Adj b y)).card = 1 := by
      have hd1 := drop_filter_card_one_p G hv1 hv2 hwv1 hpv1 hwv2 hpv2 hwb hnb_p hpw.symm (fun h => hnpw h.symm)
      have heqf : Finset.univ.filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w) ∧ G.Adj b y) =
          Finset.univ.filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ w ∧ y ≠ p) ∧ G.Adj b y) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [heqf]
      exact hd1
    change H0.degree bH +
      (Finset.univ.filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w) ∧ G.Adj b y)).card = G.degree b at hsum
    omega
  have hevenHz : IsEvenDeg24 Hz := by
    intro u
    cases u with
    | none => exact Or.inl (starGraph_degree_none_eq_p24 H0 habH)
    | some z =>
      by_cases hzx : z = xH
      · subst hzx; exact Or.inl hdxz
      · by_cases hza : z = aH
        · subst hza
          rw [starGraph_degree_some_eq_p24, if_pos (Or.inl rfl), hda0]
          exact heven a
        · by_cases hzb : z = bH
          · subst hzb
            rw [starGraph_degree_some_eq_p24, if_pos (Or.inr rfl), hdb0]
            exact heven b
          · have hneq : ¬ (z = aH ∨ z = bH) := not_or.mpr ⟨hza, hzb⟩
            have hz0 : H0.degree z = G.degree z.1 := by
              have hsum := H0_degree_eq_of_induce_drop G z
              have hd0 := drop_filter_card_zero_other G hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpa hwb
                h12 hpw hnpw hxv1 hxv2 ha_ne hb_ne z
                (fun h => hzx (Subtype.ext h)) (fun h => hza (Subtype.ext h)) (fun h => hzb (Subtype.ext h))
              change H0.degree z + _ = G.degree z.1 at hsum
              omega
            rw [starGraph_degree_some_eq_p24, if_neg hneq, Nat.add_zero, hz0]
            exact heven z.1
  exact ⟨hlt, hdegHz, hevenHz, hdxz, hdx0⟩

private def starExtendColor {V : Type} [DecidableEq V]
    (p w v1 v2 a b x : V) (fallback : Rem4 p w v1 v2)
    (cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2)
    (c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2 : Fin 2) : Sym2 V → Fin 2 := fun e =>
  if e = s(p, v1) then c_pv1
  else if e = s(p, v2) then c_pv2
  else if e = s(w, v1) then c_wv1
  else if e = s(w, v2) then c_wv2
  else if e = s(p, x) then c_px
  else if e = s(w, x) then c_wx
  else if e = s(p, a) then c_pa
  else if e = s(w, b) then c_wb
  else
    let phi : V → Rem4 p w v1 v2 := fun z =>
      if hz : z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w then ⟨z, hz⟩ else fallback
    cH0 (Sym2.map phi e)

private lemma starExtendColor_rem {V : Type} [DecidableEq V]
    {p w v1 v2 a b x : V} {fallback : Rem4 p w v1 v2}
    {cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2}
    {c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2 : Fin 2}
    (u1 u2 : Rem4 p w v1 v2) :
    starExtendColor p w v1 v2 a b x fallback cH0 c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2
      s(u1.1, u2.1) = cH0 s(u1, u2) := by
  have h1 : s(u1.1, u2.1) ≠ s(p, v1) :=
    sym2_ne_of_four_p24 (Or.inl u1.2.2.2.1) (Or.inr u2.2.2.2.1)
  have h2 : s(u1.1, u2.1) ≠ s(p, v2) :=
    sym2_ne_of_four_p24 (Or.inl u1.2.2.2.1) (Or.inr u2.2.2.2.1)
  have h3 : s(u1.1, u2.1) ≠ s(w, v1) :=
    sym2_ne_of_four_p24 (Or.inl u1.2.2.2.2) (Or.inr u2.2.2.2.2)
  have h4 : s(u1.1, u2.1) ≠ s(w, v2) :=
    sym2_ne_of_four_p24 (Or.inl u1.2.2.2.2) (Or.inr u2.2.2.2.2)
  have h5 : s(u1.1, u2.1) ≠ s(p, x) :=
    sym2_ne_of_four_p24 (Or.inl u1.2.2.2.1) (Or.inr u2.2.2.2.1)
  have h6 : s(u1.1, u2.1) ≠ s(w, x) :=
    sym2_ne_of_four_p24 (Or.inl u1.2.2.2.2) (Or.inr u2.2.2.2.2)
  have h7 : s(u1.1, u2.1) ≠ s(p, a) :=
    sym2_ne_of_four_p24 (Or.inl u1.2.2.2.1) (Or.inr u2.2.2.2.1)
  have h8 : s(u1.1, u2.1) ≠ s(w, b) :=
    sym2_ne_of_four_p24 (Or.inl u1.2.2.2.2) (Or.inr u2.2.2.2.2)
  dsimp only [starExtendColor]
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8]
  simp only [Sym2.map_mk, dif_pos u1.2, dif_pos u2.2]

private lemma starExtendColor_pv1 {V : Type} [DecidableEq V]
    {p w v1 v2 a b x : V} {fallback : Rem4 p w v1 v2}
    {cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2}
    {c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2 : Fin 2} :
    starExtendColor p w v1 v2 a b x fallback cH0 c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2
      s(p, v1) = c_pv1 := by
  simp [starExtendColor]

private lemma starExtendColor_pv2 {V : Type} [DecidableEq V]
    {p w v1 v2 a b x : V} {fallback : Rem4 p w v1 v2}
    {cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2}
    {c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2 : Fin 2}
    (h12 : v1 ≠ v2) :
    starExtendColor p w v1 v2 a b x fallback cH0 c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2
      s(p, v2) = c_pv2 := by
  have hne : s(p, v2) ≠ s(p, v1) := sym2_ne_shared h12.symm
  dsimp only [starExtendColor]
  rw [if_neg hne, if_pos rfl]

private lemma starExtendColor_wv1 {V : Type} [DecidableEq V]
    {p w v1 v2 a b x : V} {fallback : Rem4 p w v1 v2}
    {cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2}
    {c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2 : Fin 2}
    (hpw : p ≠ w) (hpv1 : p ≠ v1) :
    starExtendColor p w v1 v2 a b x fallback cH0 c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2
      s(w, v1) = c_wv1 := by
  have h1 : s(w, v1) ≠ s(p, v1) := sym2_ne_shared_right hpw.symm
  have h2 : s(w, v1) ≠ s(p, v2) := sym2_ne_of_four_p24 (Or.inl hpw.symm) (Or.inr hpv1.symm)
  dsimp only [starExtendColor]
  rw [if_neg h1, if_neg h2, if_pos rfl]

private lemma starExtendColor_wv2 {V : Type} [DecidableEq V]
    {p w v1 v2 a b x : V} {fallback : Rem4 p w v1 v2}
    {cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2}
    {c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2 : Fin 2}
    (h12 : v1 ≠ v2) (hpw : p ≠ w) (hpv2 : p ≠ v2) :
    starExtendColor p w v1 v2 a b x fallback cH0 c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2
      s(w, v2) = c_wv2 := by
  have h1 : s(w, v2) ≠ s(p, v1) := sym2_ne_of_four_p24 (Or.inl hpw.symm) (Or.inr hpv2.symm)
  have h2 : s(w, v2) ≠ s(p, v2) := sym2_ne_shared_right hpw.symm
  have h3 : s(w, v2) ≠ s(w, v1) := sym2_ne_shared h12.symm
  dsimp only [starExtendColor]
  rw [if_neg h1, if_neg h2, if_neg h3, if_pos rfl]

private lemma starExtendColor_px {V : Type} [DecidableEq V]
    {p w v1 v2 a b x : V} {fallback : Rem4 p w v1 v2}
    {cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2}
    {c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2 : Fin 2}
    (hpw : p ≠ w) (hxv1 : x ≠ v1) (hxv2 : x ≠ v2) (hxw : x ≠ w) :
    starExtendColor p w v1 v2 a b x fallback cH0 c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2
      s(p, x) = c_px := by
  have h1 : s(p, x) ≠ s(p, v1) := sym2_ne_shared hxv1
  have h2 : s(p, x) ≠ s(p, v2) := sym2_ne_shared hxv2
  have h3 : s(p, x) ≠ s(w, v1) := sym2_ne_of_four_p24 (Or.inl hpw) (Or.inr hxw)
  have h4 : s(p, x) ≠ s(w, v2) := sym2_ne_of_four_p24 (Or.inl hpw) (Or.inr hxw)
  dsimp only [starExtendColor]
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos rfl]

private lemma starExtendColor_wx {V : Type} [DecidableEq V]
    {p w v1 v2 a b x : V} {fallback : Rem4 p w v1 v2}
    {cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2}
    {c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2 : Fin 2}
    (hpw : p ≠ w) (hxv1 : x ≠ v1) (hxv2 : x ≠ v2) (hxp : x ≠ p) :
    starExtendColor p w v1 v2 a b x fallback cH0 c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2
      s(w, x) = c_wx := by
  have h1 : s(w, x) ≠ s(p, v1) := sym2_ne_of_four_p24 (Or.inl hpw.symm) (Or.inr hxp)
  have h2 : s(w, x) ≠ s(p, v2) := sym2_ne_of_four_p24 (Or.inl hpw.symm) (Or.inr hxp)
  have h3 : s(w, x) ≠ s(w, v1) := sym2_ne_shared hxv1
  have h4 : s(w, x) ≠ s(w, v2) := sym2_ne_shared hxv2
  have h5 : s(w, x) ≠ s(p, x) := sym2_ne_shared_right hpw.symm
  dsimp only [starExtendColor]
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos rfl]

private lemma starExtendColor_pa {V : Type} [DecidableEq V]
    {p w v1 v2 a b x : V} {fallback : Rem4 p w v1 v2}
    {cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2}
    {c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2 : Fin 2}
    (hpw : p ≠ w) (haw : a ≠ w) (ha_ne : a ≠ v1 ∧ a ≠ v2 ∧ a ≠ x) :
    starExtendColor p w v1 v2 a b x fallback cH0 c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2
      s(p, a) = c_pa := by
  have h1 : s(p, a) ≠ s(p, v1) := sym2_ne_shared ha_ne.1
  have h2 : s(p, a) ≠ s(p, v2) := sym2_ne_shared ha_ne.2.1
  have h3 : s(p, a) ≠ s(w, v1) := sym2_ne_of_four_p24 (Or.inl hpw) (Or.inr haw)
  have h4 : s(p, a) ≠ s(w, v2) := sym2_ne_of_four_p24 (Or.inl hpw) (Or.inr haw)
  have h5 : s(p, a) ≠ s(p, x) := sym2_ne_shared ha_ne.2.2
  have h6 : s(p, a) ≠ s(w, x) := sym2_ne_of_four_p24 (Or.inl hpw) (Or.inr haw)
  dsimp only [starExtendColor]
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos rfl]

private lemma starExtendColor_wb {V : Type} [DecidableEq V]
    {p w v1 v2 a b x : V} {fallback : Rem4 p w v1 v2}
    {cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2}
    {c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2 : Fin 2}
    (hpw : p ≠ w) (hbp : b ≠ p) (hb_ne : b ≠ v1 ∧ b ≠ v2 ∧ b ≠ x) :
    starExtendColor p w v1 v2 a b x fallback cH0 c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2
      s(w, b) = c_wb := by
  have h1 : s(w, b) ≠ s(p, v1) := sym2_ne_of_four_p24 (Or.inl hpw.symm) (Or.inr hbp)
  have h2 : s(w, b) ≠ s(p, v2) := sym2_ne_of_four_p24 (Or.inl hpw.symm) (Or.inr hbp)
  have h3 : s(w, b) ≠ s(w, v1) := sym2_ne_shared hb_ne.1
  have h4 : s(w, b) ≠ s(w, v2) := sym2_ne_shared hb_ne.2.1
  have h5 : s(w, b) ≠ s(p, x) := sym2_ne_of_four_p24 (Or.inl hpw.symm) (Or.inr hbp)
  have h6 : s(w, b) ≠ s(w, x) := sym2_ne_shared hb_ne.2.2
  have h7 : s(w, b) ≠ s(p, a) := sym2_ne_of_four_p24 (Or.inl hpw.symm) (Or.inr hbp)
  dsimp only [starExtendColor]
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_pos rfl]

private lemma isAcyclic_rem4_of_avoid_pwv12 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p w v1 v2 a b x : V} {fallback : Rem4 p w v1 v2}
    {cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2}
    {c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2 : Fin 2}
    (i : Fin 2)
    (hacyc0 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 i).IsAcyclic)
    {u0 : V} (q : (colorClassV G (starExtendColor p w v1 v2 a b x fallback cH0
      c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2) i).Walk u0 u0)
    (hq : q.IsCycle)
    (hv1 : v1 ∉ q.support) (hv2 : v2 ∉ q.support) (hp : p ∉ q.support) (hw : w ∉ q.support) :
    False := by
  let S : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
  have hall : ∀ z ∈ q.support, z ∈ S := fun z hz =>
    ⟨fun h => hv1 (h ▸ hz), fun h => hv2 (h ▸ hz), fun h => hp (h ▸ hz), fun h => hw (h ▸ hz)⟩
  obtain ⟨q', hq'⟩ := isCycle_sub_induce_of_forall_mem q hq hall
  let fHom : (colorClassV G (starExtendColor p w v1 v2 a b x fallback cH0
      c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2) i).induce S →g colorClassV (G.induce S) cH0 i :=
    { toFun := id
      map_rel' := fun {u v} huv => by
        rw [induce_adj, colorClassV_adj] at huv
        rw [colorClassV_adj, induce_adj]
        exact ⟨huv.1, (starExtendColor_rem u v).symm.trans huv.2⟩ }
  exact absurd (isAcyclic_of_inj_hom_p24 fHom Function.injective_id hacyc0) fun h => h q' hq'

private lemma starExtend_deg_rem4_a_b_v1_v2 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {p w v1 v2 x a b : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (hpx : G.Adj p x) (hwx : G.Adj w x) (hpa : G.Adj p a) (hwb : G.Adj w b)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) (hnpw : ¬ G.Adj p w)
    (hxv1 : x ≠ v1) (hxv2 : x ≠ v2)
    (ha_ne : a ≠ v1 ∧ a ≠ v2 ∧ a ≠ x) (hna_w : ¬ G.Adj w a)
    (hb_ne : b ≠ v1 ∧ b ≠ v2 ∧ b ≠ x) (hnb_p : ¬ G.Adj p b) (_hab : a ≠ b)
    (cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2)
    (hcH0 : IsLinearColoringV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0)
    (c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2 : Fin 2)
    (ha_le1 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 c_pa).degree
      ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩ ≤ 1)
    (hb_le1 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 c_wb).degree
      ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩ ≤ 1) :
    ∀ (i : Fin 2) (v : V), v ≠ p → v ≠ w → v ≠ x →
      (colorClassV G (starExtendColor p w v1 v2 a b x ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩ cH0
        c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2) i).degree v ≤ 2 := by
  let S : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
  let H0 := G.induce S
  let xH : Rem4 p w v1 v2 := ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩
  let aH : Rem4 p w v1 v2 := ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩
  let bH : Rem4 p w v1 v2 := ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩
  let c := starExtendColor p w v1 v2 a b x xH cH0 c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2
  have hc_rem : ∀ u1 u2 : Rem4 p w v1 v2, c s(u1.1, u2.1) = cH0 s(u1, u2) :=
    fun u1 u2 => starExtendColor_rem u1 u2
  have hc_pa : c s(p, a) = c_pa := starExtendColor_pa hpw aH.2.2.2.2 ha_ne
  have hc_wb : c s(w, b) = c_wb := starExtendColor_wb hpw bH.2.2.2.1 hb_ne
  have ha_le1' : (colorClassV H0 cH0 c_pa).degree aH ≤ 1 := ha_le1
  have hb_le1' : (colorClassV H0 cH0 c_wb).degree bH ≤ 1 := hb_le1
  have hlin0 := (isLinearColoringV_iff_degree H0 cH0).mp hcH0
  have ho1 := deg2_only_two_nbrs G hv1 hpv1 hwv1 hpw
  have ho2 := deg2_only_two_nbrs G hv2 hpv2 hwv2 hpw
  have hcard_a : ∀ (i : Fin 2), (colorClassV G c i).degree a ≤ 2 := by
    intro i
    let Sa : Finset V := ((colorClassV H0 cH0 i).neighborFinset aH).image Subtype.val
    have hSa_card : Sa.card ≤ (colorClassV H0 cH0 i).degree aH := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_image_le
    by_cases hia : i = c_pa
    · have hdeg_i : (colorClassV H0 cH0 i).degree aH ≤ 1 := hia ▸ ha_le1'
      have hsub : (colorClassV G c i).neighborFinset a ⊆ insert p Sa := by
        intro y hy
        rw [mem_neighborFinset, colorClassV_adj] at hy
        by_cases hyp : y = p
        · rw [Finset.mem_insert]; exact Or.inl hyp
        · have hyw : y ≠ w := fun h => hna_w (h ▸ hy.1.symm)
          have hy1 : y ≠ v1 := by
            intro hy_eq
            rcases ho1 a (hy_eq ▸ hy.1).symm with hp_eq | hw_eq
            · exact hpa.ne' hp_eq
            · exact hnpw (hw_eq ▸ hpa)
          have hy2 : y ≠ v2 := by
            intro hy_eq
            rcases ho2 a (hy_eq ▸ hy.1).symm with hp_eq | hw_eq
            · exact hpa.ne' hp_eq
            · exact hnpw (hw_eq ▸ hpa)
          let yR : Rem4 p w v1 v2 := ⟨y, hy1, hy2, hyp, hyw⟩
          have hy_H0 : yR ∈ (colorClassV H0 cH0 i).neighborFinset aH := by
            rw [mem_neighborFinset, colorClassV_adj, induce_adj]
            exact ⟨hy.1, (hc_rem aH yR).symm.trans hy.2⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hy_H0)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le p Sa).trans (by omega))
    · have hsub : (colorClassV G c i).neighborFinset a ⊆ Sa := by
        intro y hy
        rw [mem_neighborFinset, colorClassV_adj] at hy
        have hyp : y ≠ p := by
          intro hy_eq
          have hc : c s(a, p) = i := hy_eq ▸ hy.2
          rw [Sym2.eq_swap, hc_pa] at hc
          exact hia hc.symm
        have hyw : y ≠ w := fun h => hna_w (h ▸ hy.1.symm)
        have hy1 : y ≠ v1 := by
          intro hy_eq
          rcases ho1 a (hy_eq ▸ hy.1).symm with hp_eq | hw_eq
          · exact hpa.ne' hp_eq
          · exact hnpw (hw_eq ▸ hpa)
        have hy2 : y ≠ v2 := by
          intro hy_eq
          rcases ho2 a (hy_eq ▸ hy.1).symm with hp_eq | hw_eq
          · exact hpa.ne' hp_eq
          · exact hnpw (hw_eq ▸ hpa)
        let yR : Rem4 p w v1 v2 := ⟨y, hy1, hy2, hyp, hyw⟩
        have hy_H0 : yR ∈ (colorClassV H0 cH0 i).neighborFinset aH := by
          rw [mem_neighborFinset, colorClassV_adj, induce_adj]
          exact ⟨hy.1, (hc_rem aH yR).symm.trans hy.2⟩
        exact Finset.mem_image_of_mem Subtype.val hy_H0
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (hSa_card.trans ((hlin0 i).2 aH))
  have hcard_b : ∀ (i : Fin 2), (colorClassV G c i).degree b ≤ 2 := by
    intro i
    let Sb : Finset V := ((colorClassV H0 cH0 i).neighborFinset bH).image Subtype.val
    have hSb_card : Sb.card ≤ (colorClassV H0 cH0 i).degree bH := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_image_le
    by_cases hib : i = c_wb
    · have hdeg_i : (colorClassV H0 cH0 i).degree bH ≤ 1 := hib ▸ hb_le1'
      have hsub : (colorClassV G c i).neighborFinset b ⊆ insert w Sb := by
        intro y hy
        rw [mem_neighborFinset, colorClassV_adj] at hy
        by_cases hyw : y = w
        · rw [Finset.mem_insert]; exact Or.inl hyw
        · have hyp : y ≠ p := fun h => hnb_p (h ▸ hy.1.symm)
          have hy1 : y ≠ v1 := by
            intro hy_eq
            rcases ho1 b (hy_eq ▸ hy.1).symm with hp_eq | hw_eq
            · exact hnpw (hp_eq ▸ hwb.symm)
            · exact hwb.ne' hw_eq
          have hy2 : y ≠ v2 := by
            intro hy_eq
            rcases ho2 b (hy_eq ▸ hy.1).symm with hp_eq | hw_eq
            · exact hnpw (hp_eq ▸ hwb.symm)
            · exact hwb.ne' hw_eq
          let yR : Rem4 p w v1 v2 := ⟨y, hy1, hy2, hyp, hyw⟩
          have hy_H0 : yR ∈ (colorClassV H0 cH0 i).neighborFinset bH := by
            rw [mem_neighborFinset, colorClassV_adj, induce_adj]
            exact ⟨hy.1, (hc_rem bH yR).symm.trans hy.2⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hy_H0)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le w Sb).trans (by omega))
    · have hsub : (colorClassV G c i).neighborFinset b ⊆ Sb := by
        intro y hy
        rw [mem_neighborFinset, colorClassV_adj] at hy
        have hyw : y ≠ w := by
          intro hy_eq
          have hc : c s(b, w) = i := hy_eq ▸ hy.2
          rw [Sym2.eq_swap, hc_wb] at hc
          exact hib hc.symm
        have hyp : y ≠ p := fun h => hnb_p (h ▸ hy.1.symm)
        have hy1 : y ≠ v1 := by
          intro hy_eq
          rcases ho1 b (hy_eq ▸ hy.1).symm with hp_eq | hw_eq
          · exact hnpw (hp_eq ▸ hwb.symm)
          · exact hwb.ne' hw_eq
        have hy2 : y ≠ v2 := by
          intro hy_eq
          rcases ho2 b (hy_eq ▸ hy.1).symm with hp_eq | hw_eq
          · exact hnpw (hp_eq ▸ hwb.symm)
          · exact hwb.ne' hw_eq
        let yR : Rem4 p w v1 v2 := ⟨y, hy1, hy2, hyp, hyw⟩
        have hy_H0 : yR ∈ (colorClassV H0 cH0 i).neighborFinset bH := by
          rw [mem_neighborFinset, colorClassV_adj, induce_adj]
          exact ⟨hy.1, (hc_rem bH yR).symm.trans hy.2⟩
        exact Finset.mem_image_of_mem Subtype.val hy_H0
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (hSb_card.trans ((hlin0 i).2 bH))
  obtain ⟨a', _, _, _, _, _, _, hp_only_raw⟩ :=
    exists_fourth_nbr_of_twinC4 G hp4 hpv1 hpv2 hpx h12 hxv1 hxv2 hnpw
  have ha'eq : a' = a := by
    rcases hp_only_raw a hpa with h | h | h | h
    · exact False.elim (ha_ne.1 h)
    · exact False.elim (ha_ne.2.1 h)
    · exact False.elim (ha_ne.2.2 h)
    · exact h.symm
  have hp_only' : ∀ z : V, G.Adj p z → z = v1 ∨ z = v2 ∨ z = x ∨ z = a := by
    simpa [ha'eq] using hp_only_raw
  obtain ⟨b', _, _, _, _, _, _, hw_only_raw⟩ :=
    exists_fourth_nbr_of_twinC4 G hw4 hwv1 hwv2 hwx h12 hxv1 hxv2 (fun h => hnpw h.symm)
  have hb'eq : b' = b := by
    rcases hw_only_raw b hwb with h | h | h | h
    · exact False.elim (hb_ne.1 h)
    · exact False.elim (hb_ne.2.1 h)
    · exact False.elim (hb_ne.2.2 h)
    · exact h.symm
  have hw_only' : ∀ z : V, G.Adj w z → z = v1 ∨ z = v2 ∨ z = x ∨ z = b := by
    simpa [hb'eq] using hw_only_raw
  intro i v hvp hvw hvx
  change (colorClassV G c i).degree v ≤ 2
  by_cases hv_1 : v = v1
  · rw [hv_1]; exact (degree_le_of_le (colorClassV_le G c i) v1).trans (by omega)
  · by_cases hv_2 : v = v2
    · rw [hv_2]; exact (degree_le_of_le (colorClassV_le G c i) v2).trans (by omega)
    · by_cases hva : v = a
      · rw [hva]; exact hcard_a i
      · by_cases hvb : v = b
        · rw [hvb]; exact hcard_b i
        · let vR : Rem4 p w v1 v2 := ⟨v, hv_1, hv_2, hvp, hvw⟩
          have hle : (colorClassV G c i).degree v ≤ (colorClassV H0 cH0 i).degree vR := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_le_card_of_injOn (fun y =>
              if hy : y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w then ⟨y, hy⟩ else xH) ?_ ?_
            · intro y hy
              rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy
              have hyp : y ≠ p := by
                intro hy_eq
                rcases hp_only' v (hy_eq ▸ hy.1).symm with h | h | h | h
                · exact hv_1 h
                · exact hv_2 h
                · exact hvx h
                · exact hva h
              have hyw : y ≠ w := by
                intro hy_eq
                rcases hw_only' v (hy_eq ▸ hy.1).symm with h | h | h | h
                · exact hv_1 h
                · exact hv_2 h
                · exact hvx h
                · exact hvb h
              have hy1 : y ≠ v1 := by
                intro hy_eq
                rcases ho1 v (hy_eq ▸ hy.1).symm with h | h
                · exact hvp h
                · exact hvw h
              have hy2 : y ≠ v2 := by
                intro hy_eq
                rcases ho2 v (hy_eq ▸ hy.1).symm with h | h
                · exact hvp h
                · exact hvw h
              have hyS : y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w := ⟨hy1, hy2, hyp, hyw⟩
              dsimp only
              rw [dif_pos hyS, Finset.mem_coe, mem_neighborFinset, colorClassV_adj, induce_adj]
              exact ⟨hy.1, (hc_rem vR ⟨y, hyS⟩).symm.trans hy.2⟩
            · intro y1 hy1 y2 hy2 heq
              rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy1 hy2
              have h1S : y1 ≠ v1 ∧ y1 ≠ v2 ∧ y1 ≠ p ∧ y1 ≠ w := by
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro h1eq; rcases ho1 v (h1eq ▸ hy1.1).symm with h | h <;> [exact hvp h; exact hvw h]
                · intro h1eq; rcases ho2 v (h1eq ▸ hy1.1).symm with h | h <;> [exact hvp h; exact hvw h]
                · intro h1eq; rcases hp_only' v (h1eq ▸ hy1.1).symm with h | h | h | h <;>
                    first | exact hv_1 h | exact hv_2 h | exact hvx h | exact hva h
                · intro h1eq; rcases hw_only' v (h1eq ▸ hy1.1).symm with h | h | h | h <;>
                    first | exact hv_1 h | exact hv_2 h | exact hvx h | exact hvb h
              have h2S : y2 ≠ v1 ∧ y2 ≠ v2 ∧ y2 ≠ p ∧ y2 ≠ w := by
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro h2eq; rcases ho1 v (h2eq ▸ hy2.1).symm with h | h <;> [exact hvp h; exact hvw h]
                · intro h2eq; rcases ho2 v (h2eq ▸ hy2.1).symm with h | h <;> [exact hvp h; exact hvw h]
                · intro h2eq; rcases hp_only' v (h2eq ▸ hy2.1).symm with h | h | h | h <;>
                    first | exact hv_1 h | exact hv_2 h | exact hvx h | exact hva h
                · intro h2eq; rcases hw_only' v (h2eq ▸ hy2.1).symm with h | h | h | h <;>
                    first | exact hv_1 h | exact hv_2 h | exact hvx h | exact hvb h
              dsimp only at heq
              rw [dif_pos h1S, dif_pos h2S] at heq
              exact congrArg (fun u : Rem4 p w v1 v2 => u.1) heq
          exact hle.trans ((hlin0 i).2 vR)

private lemma starExtend_deg_x_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {p w v1 v2 x : V} (a b : V)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hpw : p ≠ w) (hxv1 : x ≠ v1) (hxv2 : x ≠ v2)
    (cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2)
    (c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2 : Fin 2) (i : Fin 2) :
    (colorClassV G (starExtendColor p w v1 v2 a b x ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩ cH0
      c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2) i).degree x ≤
      (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 i).degree
        ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩ +
      (if c_px = i then 1 else 0) + (if c_wx = i then 1 else 0) := by
  let S : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
  let H0 := G.induce S
  let xH : Rem4 p w v1 v2 := ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩
  let c := starExtendColor p w v1 v2 a b x xH cH0 c_pa c_wb c_px c_wx c_pv1 c_wv1 c_pv2 c_wv2
  have hc_rem : ∀ u1 u2 : Rem4 p w v1 v2, c s(u1.1, u2.1) = cH0 s(u1, u2) :=
    fun u1 u2 => starExtendColor_rem u1 u2
  have hc_px : c s(p, x) = c_px := starExtendColor_px hpw hxv1 hxv2 hwx.ne'
  have hc_wx : c s(w, x) = c_wx := starExtendColor_wx hpw hxv1 hxv2 hpx.ne'
  have ho1 := deg2_only_two_nbrs G hv1 hpv1 hwv1 hpw
  have ho2 := deg2_only_two_nbrs G hv2 hpv2 hwv2 hpw
  let Sx : Finset V := ((colorClassV H0 cH0 i).neighborFinset xH).image Subtype.val
  have hSx_card : Sx.card ≤ (colorClassV H0 cH0 i).degree xH := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_image_le
  let T : Finset V := (if c_px = i then {p} else ∅) ∪ (if c_wx = i then {w} else ∅) ∪ Sx
  have hT_card : T.card ≤ (colorClassV H0 cH0 i).degree xH +
      (if c_px = i then 1 else 0) + (if c_wx = i then 1 else 0) := by
    have h1 := Finset.card_union_le ((if c_px = i then {p} else ∅) ∪ (if c_wx = i then {w} else ∅)) Sx
    have h2 := Finset.card_union_le (if c_px = i then {p} else (∅ : Finset V)) (if c_wx = i then {w} else ∅)
    have hc1 : (if c_px = i then ({p} : Finset V) else ∅).card = if c_px = i then 1 else 0 := by
      split_ifs <;> simp
    have hc2 : (if c_wx = i then ({w} : Finset V) else ∅).card = if c_wx = i then 1 else 0 := by
      split_ifs <;> simp
    dsimp only [T]
    omega
  have hsub : (colorClassV G c i).neighborFinset x ⊆ T := by
    intro y hy
    rw [mem_neighborFinset, colorClassV_adj] at hy
    dsimp only [T]
    by_cases hyp : y = p
    · have hc : c s(x, p) = i := hyp ▸ hy.2
      rw [Sym2.eq_swap, hc_px] at hc
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      simp [hyp, hc]
    · by_cases hyw : y = w
      · have hc : c s(x, w) = i := hyw ▸ hy.2
        rw [Sym2.eq_swap, hc_wx] at hc
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        simp [hyw, hc]
      · have hy1 : y ≠ v1 := by
          intro hy_eq
          rcases ho1 x (hy_eq ▸ hy.1).symm with hxp | hxw
          · exact hpx.ne' hxp
          · exact hwx.ne' hxw
        have hy2 : y ≠ v2 := by
          intro hy_eq
          rcases ho2 x (hy_eq ▸ hy.1).symm with hxp | hxw
          · exact hpx.ne' hxp
          · exact hwx.ne' hxw
        let yR : Rem4 p w v1 v2 := ⟨y, hy1, hy2, hyp, hyw⟩
        have hy_H0 : yR ∈ (colorClassV H0 cH0 i).neighborFinset xH := by
          rw [mem_neighborFinset, colorClassV_adj, induce_adj]
          exact ⟨hy.1, (hc_rem xH yR).symm.trans hy.2⟩
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val hy_H0)
  change (colorClassV G c i).degree x ≤ (colorClassV H0 cH0 i).degree xH +
    (if c_px = i then 1 else 0) + (if c_wx = i then 1 else 0)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans hT_card

private lemma twinC4_star_extend_sub1a {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p w v1 v2 x a b : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (hpx : G.Adj p x) (hwx : G.Adj w x) (hpa : G.Adj p a) (hwb : G.Adj w b)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) (hnpw : ¬ G.Adj p w)
    (hxv1 : x ≠ v1) (hxv2 : x ≠ v2)
    (ha_ne : a ≠ v1 ∧ a ≠ v2 ∧ a ≠ x) (hna_w : ¬ G.Adj w a)
    (hb_ne : b ≠ v1 ∧ b ≠ v2 ∧ b ≠ x) (hnb_p : ¬ G.Adj p b) (_hab : a ≠ b)
    (cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2)
    (hcH0 : IsLinearColoringV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0)
    (k : Fin 2)
    (ha_le1 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 k).degree
      ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩ ≤ 1)
    (hb_le1 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 k).degree
      ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩ ≤ 1)
    (hx_opp0 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 (opp2 k)).degree
      ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩ = 0) :
    HasTwoLF G := by
  let S : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
  let H0 := G.induce S
  let xH : Rem4 p w v1 v2 := ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩
  let aH : Rem4 p w v1 v2 := ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩
  let bH : Rem4 p w v1 v2 := ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩
  let c := starExtendColor p w v1 v2 a b x xH cH0 k k (opp2 k) (opp2 k) k (opp2 k) (opp2 k) k
  have hc_pv1 : c s(p, v1) = k := starExtendColor_pv1
  have hc_pv2 : c s(p, v2) = opp2 k := starExtendColor_pv2 h12
  have hc_wv1 : c s(w, v1) = opp2 k := starExtendColor_wv1 hpw hpv1.ne
  have hc_wv2 : c s(w, v2) = k := starExtendColor_wv2 h12 hpw hpv2.ne
  have hc_px : c s(p, x) = opp2 k := starExtendColor_px hpw hxv1 hxv2 hwx.ne'
  have hc_wx : c s(w, x) = opp2 k := starExtendColor_wx hpw hxv1 hxv2 hpx.ne'
  have hc_pa : c s(p, a) = k := starExtendColor_pa hpw aH.2.2.2.2 ha_ne
  have hc_wb : c s(w, b) = k := starExtendColor_wb hpw bH.2.2.2.1 hb_ne
  have hlin0 := (isLinearColoringV_iff_degree H0 cH0).mp hcH0
  have ho1 := deg2_only_two_nbrs G hv1 hpv1 hwv1 hpw
  have ho2 := deg2_only_two_nbrs G hv2 hpv2 hwv2 hpw
  obtain ⟨a', _, _, _, _, _, _, hp_only_raw⟩ := exists_fourth_nbr_of_twinC4 G hp4 hpv1 hpv2 hpx h12 hxv1 hxv2 hnpw
  have ha'eq : a' = a := by
    rcases hp_only_raw a hpa with h | h | h | h
    · exact False.elim (ha_ne.1 h)
    · exact False.elim (ha_ne.2.1 h)
    · exact False.elim (ha_ne.2.2 h)
    · exact h.symm
  have hp_only' : ∀ z : V, G.Adj p z → z = v1 ∨ z = v2 ∨ z = x ∨ z = a := by
    simpa [ha'eq] using hp_only_raw
  obtain ⟨b', _, _, _, _, _, _, hw_only_raw⟩ := exists_fourth_nbr_of_twinC4 G hw4 hwv1 hwv2 hwx h12 hxv1 hxv2 (fun h => hnpw h.symm)
  have hb'eq : b' = b := by
    rcases hw_only_raw b hwb with h | h | h | h
    · exact False.elim (hb_ne.1 h)
    · exact False.elim (hb_ne.2.1 h)
    · exact False.elim (hb_ne.2.2 h)
    · exact h.symm
  have hw_only' : ∀ z : V, G.Adj w z → z = v1 ∨ z = v2 ∨ z = x ∨ z = b := by
    simpa [hb'eq] using hw_only_raw
  have hdeg_other := starExtend_deg_rem4_a_b_v1_v2 hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpa hwb
    h12 hpw hnpw hxv1 hxv2 ha_ne hna_w hb_ne hnb_p _hab cH0 hcH0
    k k (opp2 k) (opp2 k) k (opp2 k) (opp2 k) k ha_le1 hb_le1
  have hcard2 : ∀ u v : V, ({u, v} : Finset V).card ≤ 2 := fun u v =>
    (Finset.card_insert_le u {v}).trans (by simp)
  refine ⟨c, (isLinearColoringV_iff_degree G c).mpr fun i => ⟨?_, fun v => ?_⟩⟩
  · intro u0 q hq
    rcases fin2_eq_or_eq i k with rfl | rfl
    · have hv1_not : v1 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy _ => by
        rw [colorClassV_adj] at hy
        rcases ho1 y hy.1 with hy_p | hy_w
        · exact hy_p
        · exfalso
          have hc : c s(v1, w) = i := hy_w ▸ hy.2
          rw [Sym2.eq_swap, hc_wv1] at hc
          exact opp2_ne i hc
      have hv2_not : v2 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy _ => by
        rw [colorClassV_adj] at hy
        rcases ho2 y hy.1 with hy_p | hy_w
        · exfalso
          have hc : c s(v2, p) = i := hy_p ▸ hy.2
          rw [Sym2.eq_swap, hc_pv2] at hc
          exact opp2_ne i hc
        · exact hy_w
      have hp_not2 : p ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hp_only' y hy.1 with hy1 | hy2 | hyx | hya
        · exact False.elim (hv1_not (hy1 ▸ hyq))
        · exfalso; have hc : c s(p, v2) = i := hy2 ▸ hy.2; rw [hc_pv2] at hc; exact opp2_ne i hc
        · exfalso; have hc : c s(p, x) = i := hyx ▸ hy.2; rw [hc_px] at hc; exact opp2_ne i hc
        · exact hya
      have hw_not2 : w ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hw_only' y hy.1 with hy1 | hy2 | hyx | hyb
        · exfalso; have hc : c s(w, v1) = i := hy1 ▸ hy.2; rw [hc_wv1] at hc; exact opp2_ne i hc
        · exact False.elim (hv2_not (hy2 ▸ hyq))
        · exfalso; have hc : c s(w, x) = i := hyx ▸ hy.2; rw [hc_wx] at hc; exact opp2_ne i hc
        · exact hyb
      exact isAcyclic_rem4_of_avoid_pwv12 i (hlin0 i).1 q hq hv1_not hv2_not hp_not2 hw_not2
    · have hv1_not : v1 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy _ => by
        rw [colorClassV_adj] at hy
        rcases ho1 y hy.1 with hy_p | hy_w
        · exfalso; have hc : c s(v1, p) = opp2 k := hy_p ▸ hy.2; rw [Sym2.eq_swap, hc_pv1] at hc; exact opp2_ne k hc.symm
        · exact hy_w
      have hv2_not : v2 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy _ => by
        rw [colorClassV_adj] at hy
        rcases ho2 y hy.1 with hy_p | hy_w
        · exact hy_p
        · exfalso; have hc : c s(v2, w) = opp2 k := hy_w ▸ hy.2; rw [Sym2.eq_swap, hc_wv2] at hc; exact opp2_ne k hc.symm
      have hp_not : p ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hp_only' y hy.1 with hy1 | hy2 | hyx | hya
        · exfalso; have hc : c s(p, v1) = opp2 k := hy1 ▸ hy.2; rw [hc_pv1] at hc; exact opp2_ne k hc.symm
        · exact False.elim (hv2_not (hy2 ▸ hyq))
        · exact hyx
        · exfalso; have hc : c s(p, a) = opp2 k := hya ▸ hy.2; rw [hc_pa] at hc; exact opp2_ne k hc.symm
      have hw_not : w ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hw_only' y hy.1 with hy1 | hy2 | hyx | hyb
        · exact False.elim (hv1_not (hy1 ▸ hyq))
        · exfalso; have hc : c s(w, v2) = opp2 k := hy2 ▸ hy.2; rw [hc_wv2] at hc; exact opp2_ne k hc.symm
        · exact hyx
        · exfalso; have hc : c s(w, b) = opp2 k := hyb ▸ hy.2; rw [hc_wb] at hc; exact opp2_ne k hc.symm
      exact isAcyclic_rem4_of_avoid_pwv12 (opp2 k) (hlin0 (opp2 k)).1 q hq hv1_not hv2_not hp_not hw_not
  · by_cases hvp : v = p
    · rw [hvp]
      have hsub : (colorClassV G c i).neighborFinset p ⊆ if i = k then {v1, a} else {v2, x} := by
        intro y hy
        rw [mem_neighborFinset, colorClassV_adj] at hy
        rcases hp_only' y hy.1 with hy1 | hy2 | hyx | hya
        · have hc : c s(p, v1) = i := hy1 ▸ hy.2; rw [hc_pv1] at hc; simp [hc.symm, hy1]
        · have hc : c s(p, v2) = i := hy2 ▸ hy.2; rw [hc_pv2] at hc
          have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
          simp [hne, hy2]
        · have hc : c s(p, x) = i := hyx ▸ hy.2; rw [hc_px] at hc
          have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
          simp [hne, hyx]
        · have hc : c s(p, a) = i := hya ▸ hy.2; rw [hc_pa] at hc; simp [hc.symm, hya]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (by split_ifs <;> exact hcard2 _ _)
    · by_cases hvw : v = w
      · rw [hvw]
        have hsub : (colorClassV G c i).neighborFinset w ⊆ if i = k then {v2, b} else {v1, x} := by
          intro y hy
          rw [mem_neighborFinset, colorClassV_adj] at hy
          rcases hw_only' y hy.1 with hy1 | hy2 | hyx | hyb
          · have hc : c s(w, v1) = i := hy1 ▸ hy.2; rw [hc_wv1] at hc
            have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
            simp [hne, hy1]
          · have hc : c s(w, v2) = i := hy2 ▸ hy.2; rw [hc_wv2] at hc; simp [hc.symm, hy2]
          · have hc : c s(w, x) = i := hyx ▸ hy.2; rw [hc_wx] at hc
            have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
            simp [hne, hyx]
          · have hc : c s(w, b) = i := hyb ▸ hy.2; rw [hc_wb] at hc; simp [hc.symm, hyb]
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans (by split_ifs <;> exact hcard2 _ _)
      · by_cases hvx : v = x
        · rw [hvx]
          have hle := starExtend_deg_x_le a b hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpw hxv1 hxv2
            cH0 k k (opp2 k) (opp2 k) k (opp2 k) (opp2 k) k i
          change (colorClassV G c i).degree x ≤ (colorClassV H0 cH0 i).degree xH +
            (if opp2 k = i then 1 else 0) + (if opp2 k = i then 1 else 0) at hle
          have h0le := (hlin0 i).2 xH
          rcases fin2_eq_or_eq i k with hik | hiopp
          · rw [hik] at hle h0le ⊢
            have hne : opp2 k ≠ k := opp2_ne k
            simp only [hne, ↓reduceIte, Nat.add_zero] at hle
            exact hle.trans h0le
          · have hx0' : (colorClassV H0 cH0 (opp2 k)).degree xH = 0 := hx_opp0
            rw [hiopp] at hle ⊢
            simp only [hx0', ↓reduceIte] at hle
            omega
        · exact hdeg_other i v hvp hvw hvx

private lemma twinC4_star_extend_mono_bichrom {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p w v1 v2 x a b : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (hpx : G.Adj p x) (hwx : G.Adj w x) (hpa : G.Adj p a) (hwb : G.Adj w b)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) (hnpw : ¬ G.Adj p w)
    (hxv1 : x ≠ v1) (hxv2 : x ≠ v2)
    (ha_ne : a ≠ v1 ∧ a ≠ v2 ∧ a ≠ x) (hna_w : ¬ G.Adj w a)
    (hb_ne : b ≠ v1 ∧ b ≠ v2 ∧ b ≠ x) (hnb_p : ¬ G.Adj p b) (_hab : a ≠ b)
    (cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2)
    (hcH0 : IsLinearColoringV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0)
    (k : Fin 2)
    (ha_le1 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 k).degree
      ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩ ≤ 1)
    (hb_le1 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 k).degree
      ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩ ≤ 1)
    (hx_k1 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 k).degree
      ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩ = 1)
    (hx_opp1 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 (opp2 k)).degree
      ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩ = 1)
    (hno_reach : ¬ (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 k).Reachable
      ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩ ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩) :
    HasTwoLF G := by
  let S : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
  let H0 := G.induce S
  let xH : Rem4 p w v1 v2 := ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩
  let aH : Rem4 p w v1 v2 := ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩
  let bH : Rem4 p w v1 v2 := ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩
  let c := starExtendColor p w v1 v2 a b x xH cH0 k k k (opp2 k) (opp2 k) k (opp2 k) (opp2 k)
  have hc_rem : ∀ u1 u2 : Rem4 p w v1 v2, c s(u1.1, u2.1) = cH0 s(u1, u2) :=
    fun u1 u2 => starExtendColor_rem u1 u2
  have hc_pv1 : c s(p, v1) = opp2 k := starExtendColor_pv1
  have hc_pv2 : c s(p, v2) = opp2 k := starExtendColor_pv2 h12
  have hc_wv1 : c s(w, v1) = k := starExtendColor_wv1 hpw hpv1.ne
  have hc_wv2 : c s(w, v2) = opp2 k := starExtendColor_wv2 h12 hpw hpv2.ne
  have hc_px : c s(p, x) = k := starExtendColor_px hpw hxv1 hxv2 hwx.ne'
  have hc_wx : c s(w, x) = opp2 k := starExtendColor_wx hpw hxv1 hxv2 hpx.ne'
  have hc_pa : c s(p, a) = k := starExtendColor_pa hpw aH.2.2.2.2 ha_ne
  have hc_wb : c s(w, b) = k := starExtendColor_wb hpw bH.2.2.2.1 hb_ne
  have hlin0 := (isLinearColoringV_iff_degree H0 cH0).mp hcH0
  have ho1 := deg2_only_two_nbrs G hv1 hpv1 hwv1 hpw
  have ho2 := deg2_only_two_nbrs G hv2 hpv2 hwv2 hpw
  obtain ⟨a', _, _, _, _, _, _, hp_only_raw⟩ := exists_fourth_nbr_of_twinC4 G hp4 hpv1 hpv2 hpx h12 hxv1 hxv2 hnpw
  have ha'eq : a' = a := by
    rcases hp_only_raw a hpa with h | h | h | h <;>
      first | exact False.elim (ha_ne.1 h) | exact False.elim (ha_ne.2.1 h) | exact False.elim (ha_ne.2.2 h) | exact h.symm
  have hp_only' : ∀ z : V, G.Adj p z → z = v1 ∨ z = v2 ∨ z = x ∨ z = a := by
    simpa [ha'eq] using hp_only_raw
  obtain ⟨b', _, _, _, _, _, _, hw_only_raw⟩ := exists_fourth_nbr_of_twinC4 G hw4 hwv1 hwv2 hwx h12 hxv1 hxv2 (fun h => hnpw h.symm)
  have hb'eq : b' = b := by
    rcases hw_only_raw b hwb with h | h | h | h <;>
      first | exact False.elim (hb_ne.1 h) | exact False.elim (hb_ne.2.1 h) | exact False.elim (hb_ne.2.2 h) | exact h.symm
  have hw_only' : ∀ z : V, G.Adj w z → z = v1 ∨ z = v2 ∨ z = x ∨ z = b := by
    simpa [hb'eq] using hw_only_raw
  have hdeg_other := starExtend_deg_rem4_a_b_v1_v2 hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpa hwb
    h12 hpw hnpw hxv1 hxv2 ha_ne hna_w hb_ne hnb_p _hab cH0 hcH0
    k k k (opp2 k) (opp2 k) k (opp2 k) (opp2 k) ha_le1 hb_le1
  have hcard2 : ∀ u v : V, ({u, v} : Finset V).card ≤ 2 := fun u v =>
    (Finset.card_insert_le u {v}).trans (by simp)
  refine ⟨c, (isLinearColoringV_iff_degree G c).mpr fun i => ⟨?_, fun v => ?_⟩⟩
  · intro u0 q hq
    rcases fin2_eq_or_eq i k with rfl | rfl
    · have hv2_not : v2 ∉ q.support := not_mem_cycle_of_nbrs_zero q hq fun y hy _ => by
        rw [colorClassV_adj] at hy
        rcases ho2 y hy.1 with hy_p | hy_w
        · have hc : c s(v2, p) = i := hy_p ▸ hy.2; rw [Sym2.eq_swap, hc_pv2] at hc; exact opp2_ne i hc
        · have hc : c s(v2, w) = i := hy_w ▸ hy.2; rw [Sym2.eq_swap, hc_wv2] at hc; exact opp2_ne i hc
      have hv1_not : v1 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy _ => by
        rw [colorClassV_adj] at hy
        rcases ho1 y hy.1 with hy_p | hy_w
        · exfalso; have hc : c s(v1, p) = i := hy_p ▸ hy.2; rw [Sym2.eq_swap, hc_pv1] at hc; exact opp2_ne i hc
        · exact hy_w
      have hw_not2 : w ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hw_only' y hy.1 with hy1 | hy2 | hyx | hyb
        · exact False.elim (hv1_not (hy1 ▸ hyq))
        · exact False.elim (hv2_not (hy2 ▸ hyq))
        · exfalso; have hc : c s(w, x) = i := hyx ▸ hy.2; rw [hc_wx] at hc; exact opp2_ne i hc
        · exact hyb
      by_cases hp_in : p ∈ q.support
      · obtain ⟨y1, y2, mid, hy12, hpy1, hpy2, hp_mid, _hmid_path, hmid_sub⟩ :=
          cycle_ends_of_deg2_cut q hq hp_in
        have hpy_only : ∀ y : V, (colorClassV G c i).Adj p y → y = a ∨ y = x := by
          intro y hy
          rw [colorClassV_adj] at hy
          rcases hp_only' y hy.1 with hy1 | hy2 | hyx | hya
          · exfalso; have hc : c s(p, v1) = i := hy1 ▸ hy.2; rw [hc_pv1] at hc; exact opp2_ne i hc
          · exfalso; have hc : c s(p, v2) = i := hy2 ▸ hy.2; rw [hc_pv2] at hc; exact opp2_ne i hc
          · exact Or.inr hyx
          · exact Or.inl hya
        have hmid_S : ∀ z ∈ mid.support, z ∈ S := fun z hz => by
          have hzq := hmid_sub z hz
          refine ⟨fun h => hv1_not (h ▸ hzq), fun h => hv2_not (h ▸ hzq),
            fun h => hp_mid (h ▸ hz), fun h => hw_not2 (h ▸ hzq)⟩
        let fLift : (colorClassV G c i).induce S →g colorClassV H0 cH0 i :=
          { toFun := id
            map_rel' := fun {u v} huv => by
              rw [induce_adj, colorClassV_adj] at huv
              rw [colorClassV_adj, induce_adj]
              exact ⟨huv.1, (hc_rem u v).symm.trans huv.2⟩ }
        rcases hpy_only y1 hpy1 with hy1a | hy1x <;> rcases hpy_only y2 hpy2 with hy2a | hy2x
        · exact hy12 (hy1a.trans hy2a.symm)
        · let m_ind := liftWalkToInduce (colorClassV G c i) S mid (hy1a ▸ aH.2) (hy2x ▸ xH.2) hmid_S
          have hr : (colorClassV H0 cH0 i).Reachable ⟨y1, hy1a ▸ aH.2⟩ ⟨y2, hy2x ▸ xH.2⟩ :=
            (m_ind.map fLift).reachable
          have hy1_eq : (⟨y1, hy1a ▸ aH.2⟩ : Rem4 p w v1 v2) = aH := Subtype.ext hy1a
          have hy2_eq : (⟨y2, hy2x ▸ xH.2⟩ : Rem4 p w v1 v2) = xH := Subtype.ext hy2x
          rw [hy1_eq, hy2_eq] at hr
          exact absurd hr.symm hno_reach
        · let m_ind := liftWalkToInduce (colorClassV G c i) S mid (hy1x ▸ xH.2) (hy2a ▸ aH.2) hmid_S
          have hr : (colorClassV H0 cH0 i).Reachable ⟨y1, hy1x ▸ xH.2⟩ ⟨y2, hy2a ▸ aH.2⟩ :=
            (m_ind.map fLift).reachable
          have hy1_eq : (⟨y1, hy1x ▸ xH.2⟩ : Rem4 p w v1 v2) = xH := Subtype.ext hy1x
          have hy2_eq : (⟨y2, hy2a ▸ aH.2⟩ : Rem4 p w v1 v2) = aH := Subtype.ext hy2a
          rw [hy1_eq, hy2_eq] at hr
          exact absurd hr hno_reach
        · exact hy12 (hy1x.trans hy2x.symm)
      · exact isAcyclic_rem4_of_avoid_pwv12 i (hlin0 i).1 q hq hv1_not hv2_not hp_in hw_not2
    · have hv1_not : v1 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy _ => by
        rw [colorClassV_adj] at hy
        rcases ho1 y hy.1 with hy_p | hy_w
        · exact hy_p
        · exfalso; have hc : c s(v1, w) = opp2 k := hy_w ▸ hy.2; rw [Sym2.eq_swap, hc_wv1] at hc; exact opp2_ne k hc.symm
      have hp_not : p ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hp_only' y hy.1 with hy1 | hy2 | hyx | hya
        · exact False.elim (hv1_not (hy1 ▸ hyq))
        · exact hy2
        · exfalso; have hc : c s(p, x) = opp2 k := hyx ▸ hy.2; rw [hc_px] at hc; exact opp2_ne k hc.symm
        · exfalso; have hc : c s(p, a) = opp2 k := hya ▸ hy.2; rw [hc_pa] at hc; exact opp2_ne k hc.symm
      have hv2_not : v2 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases ho2 y hy.1 with hy_p | hy_w
        · exact False.elim (hp_not (hy_p ▸ hyq))
        · exact hy_w
      have hw_not : w ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hw_only' y hy.1 with hy1 | hy2 | hyx | hyb
        · exact False.elim (hv1_not (hy1 ▸ hyq))
        · exact False.elim (hv2_not (hy2 ▸ hyq))
        · exact hyx
        · exfalso; have hc : c s(w, b) = opp2 k := hyb ▸ hy.2; rw [hc_wb] at hc; exact opp2_ne k hc.symm
      exact isAcyclic_rem4_of_avoid_pwv12 (opp2 k) (hlin0 (opp2 k)).1 q hq hv1_not hv2_not hp_not hw_not
  · by_cases hvp : v = p
    · rw [hvp]
      have hsub : (colorClassV G c i).neighborFinset p ⊆ if i = k then {x, a} else {v1, v2} := by
        intro y hy
        rw [mem_neighborFinset, colorClassV_adj] at hy
        rcases hp_only' y hy.1 with hy1 | hy2 | hyx | hya
        · have hc : c s(p, v1) = i := hy1 ▸ hy.2; rw [hc_pv1] at hc
          have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
          simp [hne, hy1]
        · have hc : c s(p, v2) = i := hy2 ▸ hy.2; rw [hc_pv2] at hc
          have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
          simp [hne, hy2]
        · have hc : c s(p, x) = i := hyx ▸ hy.2; rw [hc_px] at hc; simp [hc.symm, hyx]
        · have hc : c s(p, a) = i := hya ▸ hy.2; rw [hc_pa] at hc; simp [hc.symm, hya]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (by split_ifs <;> exact hcard2 _ _)
    · by_cases hvw : v = w
      · rw [hvw]
        have hsub : (colorClassV G c i).neighborFinset w ⊆ if i = k then {v1, b} else {v2, x} := by
          intro y hy
          rw [mem_neighborFinset, colorClassV_adj] at hy
          rcases hw_only' y hy.1 with hy1 | hy2 | hyx | hyb
          · have hc : c s(w, v1) = i := hy1 ▸ hy.2; rw [hc_wv1] at hc; simp [hc.symm, hy1]
          · have hc : c s(w, v2) = i := hy2 ▸ hy.2; rw [hc_wv2] at hc
            have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
            simp [hne, hy2]
          · have hc : c s(w, x) = i := hyx ▸ hy.2; rw [hc_wx] at hc
            have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
            simp [hne, hyx]
          · have hc : c s(w, b) = i := hyb ▸ hy.2; rw [hc_wb] at hc; simp [hc.symm, hyb]
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans (by split_ifs <;> exact hcard2 _ _)
      · by_cases hvx : v = x
        · rw [hvx]
          have hle := starExtend_deg_x_le a b hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpw hxv1 hxv2
            cH0 k k k (opp2 k) (opp2 k) k (opp2 k) (opp2 k) i
          change (colorClassV G c i).degree x ≤ (colorClassV H0 cH0 i).degree xH +
            (if k = i then 1 else 0) + (if opp2 k = i then 1 else 0) at hle
          rcases fin2_eq_or_eq i k with hik | hiopp
          · have hxk1' : (colorClassV H0 cH0 k).degree xH = 1 := hx_k1
            have hne : opp2 k ≠ k := opp2_ne k
            rw [hik] at hle ⊢
            simp only [hxk1', hne, ↓reduceIte] at hle
            omega
          · have hxopp1' : (colorClassV H0 cH0 (opp2 k)).degree xH = 1 := hx_opp1
            have hne : k ≠ opp2 k := (opp2_ne k).symm
            rw [hiopp] at hle ⊢
            simp only [hxopp1', hne, ↓reduceIte] at hle
            omega
        · exact hdeg_other i v hvp hvw hvx

private lemma twinC4_star_extend_opp_mono_x {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p w v1 v2 x a b : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (hpx : G.Adj p x) (hwx : G.Adj w x) (hpa : G.Adj p a) (hwb : G.Adj w b)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) (hnpw : ¬ G.Adj p w)
    (hxv1 : x ≠ v1) (hxv2 : x ≠ v2)
    (ha_ne : a ≠ v1 ∧ a ≠ v2 ∧ a ≠ x) (hna_w : ¬ G.Adj w a)
    (hb_ne : b ≠ v1 ∧ b ≠ v2 ∧ b ≠ x) (hnb_p : ¬ G.Adj p b) (_hab : a ≠ b)
    (cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2)
    (hcH0 : IsLinearColoringV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0)
    (k : Fin 2)
    (ha_le1 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 k).degree
      ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩ ≤ 1)
    (hb_le1 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 (opp2 k)).degree
      ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩ ≤ 1)
    (hx_opp0 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 (opp2 k)).degree
      ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩ = 0) :
    HasTwoLF G := by
  let S : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
  let H0 := G.induce S
  let xH : Rem4 p w v1 v2 := ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩
  let aH : Rem4 p w v1 v2 := ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩
  let bH : Rem4 p w v1 v2 := ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩
  let c := starExtendColor p w v1 v2 a b x xH cH0 k (opp2 k) (opp2 k) (opp2 k) k k (opp2 k) k
  have hc_rem : ∀ u1 u2 : Rem4 p w v1 v2, c s(u1.1, u2.1) = cH0 s(u1, u2) :=
    fun u1 u2 => starExtendColor_rem u1 u2
  have hc_pv1 : c s(p, v1) = k := starExtendColor_pv1
  have hc_pv2 : c s(p, v2) = opp2 k := starExtendColor_pv2 h12
  have hc_wv1 : c s(w, v1) = k := starExtendColor_wv1 hpw hpv1.ne
  have hc_wv2 : c s(w, v2) = k := starExtendColor_wv2 h12 hpw hpv2.ne
  have hc_px : c s(p, x) = opp2 k := starExtendColor_px hpw hxv1 hxv2 hwx.ne'
  have hc_wx : c s(w, x) = opp2 k := starExtendColor_wx hpw hxv1 hxv2 hpx.ne'
  have hc_pa : c s(p, a) = k := starExtendColor_pa hpw aH.2.2.2.2 ha_ne
  have hc_wb : c s(w, b) = opp2 k := starExtendColor_wb hpw bH.2.2.2.1 hb_ne
  have hlin0 := (isLinearColoringV_iff_degree H0 cH0).mp hcH0
  have ho1 := deg2_only_two_nbrs G hv1 hpv1 hwv1 hpw
  have ho2 := deg2_only_two_nbrs G hv2 hpv2 hwv2 hpw
  obtain ⟨a', _, _, _, _, _, _, hp_only_raw⟩ := exists_fourth_nbr_of_twinC4 G hp4 hpv1 hpv2 hpx h12 hxv1 hxv2 hnpw
  have ha'eq : a' = a := by
    rcases hp_only_raw a hpa with h | h | h | h <;>
      first | exact False.elim (ha_ne.1 h) | exact False.elim (ha_ne.2.1 h) | exact False.elim (ha_ne.2.2 h) | exact h.symm
  have hp_only' : ∀ z : V, G.Adj p z → z = v1 ∨ z = v2 ∨ z = x ∨ z = a := by
    simpa [ha'eq] using hp_only_raw
  obtain ⟨b', _, _, _, _, _, _, hw_only_raw⟩ := exists_fourth_nbr_of_twinC4 G hw4 hwv1 hwv2 hwx h12 hxv1 hxv2 (fun h => hnpw h.symm)
  have hb'eq : b' = b := by
    rcases hw_only_raw b hwb with h | h | h | h <;>
      first | exact False.elim (hb_ne.1 h) | exact False.elim (hb_ne.2.1 h) | exact False.elim (hb_ne.2.2 h) | exact h.symm
  have hw_only' : ∀ z : V, G.Adj w z → z = v1 ∨ z = v2 ∨ z = x ∨ z = b := by
    simpa [hb'eq] using hw_only_raw
  have hdeg_other := starExtend_deg_rem4_a_b_v1_v2 hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpa hwb
    h12 hpw hnpw hxv1 hxv2 ha_ne hna_w hb_ne hnb_p _hab cH0 hcH0
    k (opp2 k) (opp2 k) (opp2 k) k k (opp2 k) k ha_le1 hb_le1
  have hcard2 : ∀ u v : V, ({u, v} : Finset V).card ≤ 2 := fun u v =>
    (Finset.card_insert_le u {v}).trans (by simp)
  refine ⟨c, (isLinearColoringV_iff_degree G c).mpr fun i => ⟨?_, fun v => ?_⟩⟩
  · intro u0 q hq
    rcases fin2_eq_or_eq i k with rfl | rfl
    · have hv2_not : v2 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy _ => by
        rw [colorClassV_adj] at hy
        rcases ho2 y hy.1 with hy_p | hy_w
        · exfalso; have hc : c s(v2, p) = i := hy_p ▸ hy.2; rw [Sym2.eq_swap, hc_pv2] at hc; exact opp2_ne i hc
        · exact hy_w
      have hw_not : w ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hw_only' y hy.1 with hy1 | hy2 | hyx | hyb
        · exact hy1
        · exact False.elim (hv2_not (hy2 ▸ hyq))
        · exfalso; have hc : c s(w, x) = i := hyx ▸ hy.2; rw [hc_wx] at hc; exact opp2_ne i hc
        · exfalso; have hc : c s(w, b) = i := hyb ▸ hy.2; rw [hc_wb] at hc; exact opp2_ne i hc
      have hv1_not : v1 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases ho1 y hy.1 with hy_p | hy_w
        · exact hy_p
        · exact False.elim (hw_not (hy_w ▸ hyq))
      have hp_not : p ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hp_only' y hy.1 with hy1 | hy2 | hyx | hya
        · exact False.elim (hv1_not (hy1 ▸ hyq))
        · exfalso; have hc : c s(p, v2) = i := hy2 ▸ hy.2; rw [hc_pv2] at hc; exact opp2_ne i hc
        · exfalso; have hc : c s(p, x) = i := hyx ▸ hy.2; rw [hc_px] at hc; exact opp2_ne i hc
        · exact hya
      exact isAcyclic_rem4_of_avoid_pwv12 i (hlin0 i).1 q hq hv1_not hv2_not hp_not hw_not
    · have hv1_not : v1 ∉ q.support := not_mem_cycle_of_nbrs_zero q hq fun y hy _ => by
        rw [colorClassV_adj] at hy
        rcases ho1 y hy.1 with hy_p | hy_w
        · have hc : c s(v1, p) = opp2 k := hy_p ▸ hy.2; rw [Sym2.eq_swap, hc_pv1] at hc; exact opp2_ne k hc.symm
        · have hc : c s(v1, w) = opp2 k := hy_w ▸ hy.2; rw [Sym2.eq_swap, hc_wv1] at hc; exact opp2_ne k hc.symm
      have hv2_not : v2 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy _ => by
        rw [colorClassV_adj] at hy
        rcases ho2 y hy.1 with hy_p | hy_w
        · exact hy_p
        · exfalso; have hc : c s(v2, w) = opp2 k := hy_w ▸ hy.2; rw [Sym2.eq_swap, hc_wv2] at hc; exact opp2_ne k hc.symm
      have hp_not : p ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hp_only' y hy.1 with hy1 | hy2 | hyx | hya
        · exact False.elim (hv1_not (hy1 ▸ hyq))
        · exact False.elim (hv2_not (hy2 ▸ hyq))
        · exact hyx
        · exfalso; have hc : c s(p, a) = opp2 k := hya ▸ hy.2; rw [hc_pa] at hc; exact opp2_ne k hc.symm
      have hx_opp0' : (colorClassV H0 cH0 (opp2 k)).degree xH = 0 := hx_opp0
      have hx_not : x ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        by_cases hyp : y = p
        · exact False.elim (hp_not (hyp ▸ hyq))
        · by_cases hyw : y = w
          · exact hyw
          · have hy1 : y ≠ v1 := by
              intro hy_eq
              rcases ho1 x (hy_eq ▸ hy.1).symm with hxp | hxw
              · exact hpx.ne' hxp
              · exact hwx.ne' hxw
            have hy2 : y ≠ v2 := by
              intro hy_eq
              rcases ho2 x (hy_eq ▸ hy.1).symm with hxp | hxw
              · exact hpx.ne' hxp
              · exact hwx.ne' hxw
            let yR : Rem4 p w v1 v2 := ⟨y, hy1, hy2, hyp, hyw⟩
            have hy_mem : yR ∈ (colorClassV H0 cH0 (opp2 k)).neighborFinset xH := by
              rw [mem_neighborFinset, colorClassV_adj, induce_adj]
              exact ⟨hy.1, (hc_rem xH yR).symm.trans hy.2⟩
            have hcpos := Finset.card_pos.mpr ⟨_, hy_mem⟩
            rw [SimpleGraph.card_neighborFinset_eq_degree, hx_opp0'] at hcpos
            omega
      have hw_not : w ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hw_only' y hy.1 with hy1 | hy2 | hyx | hyb
        · exact False.elim (hv1_not (hy1 ▸ hyq))
        · exact False.elim (hv2_not (hy2 ▸ hyq))
        · exact False.elim (hx_not (hyx ▸ hyq))
        · exact hyb
      exact isAcyclic_rem4_of_avoid_pwv12 (opp2 k) (hlin0 (opp2 k)).1 q hq hv1_not hv2_not hp_not hw_not
  · by_cases hvp : v = p
    · rw [hvp]
      have hsub : (colorClassV G c i).neighborFinset p ⊆ if i = k then {v1, a} else {v2, x} := by
        intro y hy
        rw [mem_neighborFinset, colorClassV_adj] at hy
        rcases hp_only' y hy.1 with hy1 | hy2 | hyx | hya
        · have hc : c s(p, v1) = i := hy1 ▸ hy.2; rw [hc_pv1] at hc; simp [hc.symm, hy1]
        · have hc : c s(p, v2) = i := hy2 ▸ hy.2; rw [hc_pv2] at hc
          have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
          simp [hne, hy2]
        · have hc : c s(p, x) = i := hyx ▸ hy.2; rw [hc_px] at hc
          have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
          simp [hne, hyx]
        · have hc : c s(p, a) = i := hya ▸ hy.2; rw [hc_pa] at hc; simp [hc.symm, hya]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (by split_ifs <;> exact hcard2 _ _)
    · by_cases hvw : v = w
      · rw [hvw]
        have hsub : (colorClassV G c i).neighborFinset w ⊆ if i = k then {v1, v2} else {x, b} := by
          intro y hy
          rw [mem_neighborFinset, colorClassV_adj] at hy
          rcases hw_only' y hy.1 with hy1 | hy2 | hyx | hyb
          · have hc : c s(w, v1) = i := hy1 ▸ hy.2; rw [hc_wv1] at hc; simp [hc.symm, hy1]
          · have hc : c s(w, v2) = i := hy2 ▸ hy.2; rw [hc_wv2] at hc; simp [hc.symm, hy2]
          · have hc : c s(w, x) = i := hyx ▸ hy.2; rw [hc_wx] at hc
            have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
            simp [hne, hyx]
          · have hc : c s(w, b) = i := hyb ▸ hy.2; rw [hc_wb] at hc
            have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
            simp [hne, hyb]
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans (by split_ifs <;> exact hcard2 _ _)
      · by_cases hvx : v = x
        · rw [hvx]
          have hle := starExtend_deg_x_le a b hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpw hxv1 hxv2
            cH0 k (opp2 k) (opp2 k) (opp2 k) k k (opp2 k) k i
          change (colorClassV G c i).degree x ≤ (colorClassV H0 cH0 i).degree xH +
            (if opp2 k = i then 1 else 0) + (if opp2 k = i then 1 else 0) at hle
          have h0le := (hlin0 i).2 xH
          rcases fin2_eq_or_eq i k with hik | hiopp
          · rw [hik] at hle h0le ⊢
            have hne : opp2 k ≠ k := opp2_ne k
            simp only [hne, ↓reduceIte, Nat.add_zero] at hle
            exact hle.trans h0le
          · have hx_opp0' : (colorClassV H0 cH0 (opp2 k)).degree xH = 0 := hx_opp0
            rw [hiopp] at hle ⊢
            simp only [hx_opp0', ↓reduceIte] at hle
            omega
        · exact hdeg_other i v hvp hvw hvx

private lemma twinC4_star_extend_opp_bichrom {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p w v1 v2 x a b : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (hpx : G.Adj p x) (hwx : G.Adj w x) (hpa : G.Adj p a) (hwb : G.Adj w b)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) (hnpw : ¬ G.Adj p w)
    (hxv1 : x ≠ v1) (hxv2 : x ≠ v2)
    (ha_ne : a ≠ v1 ∧ a ≠ v2 ∧ a ≠ x) (hna_w : ¬ G.Adj w a)
    (hb_ne : b ≠ v1 ∧ b ≠ v2 ∧ b ≠ x) (hnb_p : ¬ G.Adj p b) (_hab : a ≠ b)
    (cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2)
    (hcH0 : IsLinearColoringV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0)
    (k : Fin 2)
    (ha_le1 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 k).degree
      ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩ ≤ 1)
    (hb_le1 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 (opp2 k)).degree
      ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩ ≤ 1)
    (hx_k1 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 k).degree
      ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩ = 1)
    (hx_opp1 : (colorClassV (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V)) cH0 (opp2 k)).degree
      ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩ = 1) :
    HasTwoLF G := by
  let S : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
  let H0 := G.induce S
  let xH : Rem4 p w v1 v2 := ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩
  let aH : Rem4 p w v1 v2 := ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩
  let bH : Rem4 p w v1 v2 := ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩
  let c := starExtendColor p w v1 v2 a b x xH cH0 k (opp2 k) (opp2 k) k k (opp2 k) (opp2 k) k
  have hc_pv1 : c s(p, v1) = k := starExtendColor_pv1
  have hc_pv2 : c s(p, v2) = opp2 k := starExtendColor_pv2 h12
  have hc_wv1 : c s(w, v1) = opp2 k := starExtendColor_wv1 hpw hpv1.ne
  have hc_wv2 : c s(w, v2) = k := starExtendColor_wv2 h12 hpw hpv2.ne
  have hc_px : c s(p, x) = opp2 k := starExtendColor_px hpw hxv1 hxv2 hwx.ne'
  have hc_wx : c s(w, x) = k := starExtendColor_wx hpw hxv1 hxv2 hpx.ne'
  have hc_pa : c s(p, a) = k := starExtendColor_pa hpw aH.2.2.2.2 ha_ne
  have hc_wb : c s(w, b) = opp2 k := starExtendColor_wb hpw bH.2.2.2.1 hb_ne
  have hlin0 := (isLinearColoringV_iff_degree H0 cH0).mp hcH0
  have ho1 := deg2_only_two_nbrs G hv1 hpv1 hwv1 hpw
  have ho2 := deg2_only_two_nbrs G hv2 hpv2 hwv2 hpw
  obtain ⟨a', _, _, _, _, _, _, hp_only_raw⟩ := exists_fourth_nbr_of_twinC4 G hp4 hpv1 hpv2 hpx h12 hxv1 hxv2 hnpw
  have ha'eq : a' = a := by
    rcases hp_only_raw a hpa with h | h | h | h <;>
      first | exact False.elim (ha_ne.1 h) | exact False.elim (ha_ne.2.1 h) | exact False.elim (ha_ne.2.2 h) | exact h.symm
  have hp_only' : ∀ z : V, G.Adj p z → z = v1 ∨ z = v2 ∨ z = x ∨ z = a := by
    simpa [ha'eq] using hp_only_raw
  obtain ⟨b', _, _, _, _, _, _, hw_only_raw⟩ := exists_fourth_nbr_of_twinC4 G hw4 hwv1 hwv2 hwx h12 hxv1 hxv2 (fun h => hnpw h.symm)
  have hb'eq : b' = b := by
    rcases hw_only_raw b hwb with h | h | h | h <;>
      first | exact False.elim (hb_ne.1 h) | exact False.elim (hb_ne.2.1 h) | exact False.elim (hb_ne.2.2 h) | exact h.symm
  have hw_only' : ∀ z : V, G.Adj w z → z = v1 ∨ z = v2 ∨ z = x ∨ z = b := by
    simpa [hb'eq] using hw_only_raw
  have hdeg_other := starExtend_deg_rem4_a_b_v1_v2 hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpa hwb
    h12 hpw hnpw hxv1 hxv2 ha_ne hna_w hb_ne hnb_p _hab cH0 hcH0
    k (opp2 k) (opp2 k) k k (opp2 k) (opp2 k) k ha_le1 hb_le1
  have hcard2 : ∀ u v : V, ({u, v} : Finset V).card ≤ 2 := fun u v =>
    (Finset.card_insert_le u {v}).trans (by simp)
  refine ⟨c, (isLinearColoringV_iff_degree G c).mpr fun i => ⟨?_, fun v => ?_⟩⟩
  · intro u0 q hq
    rcases fin2_eq_or_eq i k with rfl | rfl
    · have hv1_not : v1 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy _ => by
        rw [colorClassV_adj] at hy
        rcases ho1 y hy.1 with hy_p | hy_w
        · exact hy_p
        · exfalso; have hc : c s(v1, w) = i := hy_w ▸ hy.2; rw [Sym2.eq_swap, hc_wv1] at hc; exact opp2_ne i hc
      have hv2_not : v2 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy _ => by
        rw [colorClassV_adj] at hy
        rcases ho2 y hy.1 with hy_p | hy_w
        · exfalso; have hc : c s(v2, p) = i := hy_p ▸ hy.2; rw [Sym2.eq_swap, hc_pv2] at hc; exact opp2_ne i hc
        · exact hy_w
      have hp_not : p ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hp_only' y hy.1 with hy1 | hy2 | hyx | hya
        · exact False.elim (hv1_not (hy1 ▸ hyq))
        · exfalso; have hc : c s(p, v2) = i := hy2 ▸ hy.2; rw [hc_pv2] at hc; exact opp2_ne i hc
        · exfalso; have hc : c s(p, x) = i := hyx ▸ hy.2; rw [hc_px] at hc; exact opp2_ne i hc
        · exact hya
      have hw_not : w ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hw_only' y hy.1 with hy1 | hy2 | hyx | hyb
        · exfalso; have hc : c s(w, v1) = i := hy1 ▸ hy.2; rw [hc_wv1] at hc; exact opp2_ne i hc
        · exact False.elim (hv2_not (hy2 ▸ hyq))
        · exact hyx
        · exfalso; have hc : c s(w, b) = i := hyb ▸ hy.2; rw [hc_wb] at hc; exact opp2_ne i hc
      exact isAcyclic_rem4_of_avoid_pwv12 i (hlin0 i).1 q hq hv1_not hv2_not hp_not hw_not
    · have hv1_not : v1 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy _ => by
        rw [colorClassV_adj] at hy
        rcases ho1 y hy.1 with hy_p | hy_w
        · exfalso; have hc : c s(v1, p) = opp2 k := hy_p ▸ hy.2; rw [Sym2.eq_swap, hc_pv1] at hc; exact opp2_ne k hc.symm
        · exact hy_w
      have hv2_not : v2 ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy _ => by
        rw [colorClassV_adj] at hy
        rcases ho2 y hy.1 with hy_p | hy_w
        · exact hy_p
        · exfalso; have hc : c s(v2, w) = opp2 k := hy_w ▸ hy.2; rw [Sym2.eq_swap, hc_wv2] at hc; exact opp2_ne k hc.symm
      have hp_not : p ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hp_only' y hy.1 with hy1 | hy2 | hyx | hya
        · exfalso; have hc : c s(p, v1) = opp2 k := hy1 ▸ hy.2; rw [hc_pv1] at hc; exact opp2_ne k hc.symm
        · exact False.elim (hv2_not (hy2 ▸ hyq))
        · exact hyx
        · exfalso; have hc : c s(p, a) = opp2 k := hya ▸ hy.2; rw [hc_pa] at hc; exact opp2_ne k hc.symm
      have hw_not : w ∉ q.support := not_mem_cycle_of_nbrs_subset q hq fun y hy hyq => by
        rw [colorClassV_adj] at hy
        rcases hw_only' y hy.1 with hy1 | hy2 | hyx | hyb
        · exact False.elim (hv1_not (hy1 ▸ hyq))
        · exfalso; have hc : c s(w, v2) = opp2 k := hy2 ▸ hy.2; rw [hc_wv2] at hc; exact opp2_ne k hc.symm
        · exfalso; have hc : c s(w, x) = opp2 k := hyx ▸ hy.2; rw [hc_wx] at hc; exact opp2_ne k hc.symm
        · exact hyb
      exact isAcyclic_rem4_of_avoid_pwv12 (opp2 k) (hlin0 (opp2 k)).1 q hq hv1_not hv2_not hp_not hw_not
  · by_cases hvp : v = p
    · rw [hvp]
      have hsub : (colorClassV G c i).neighborFinset p ⊆ if i = k then {v1, a} else {v2, x} := by
        intro y hy
        rw [mem_neighborFinset, colorClassV_adj] at hy
        rcases hp_only' y hy.1 with hy1 | hy2 | hyx | hya
        · have hc : c s(p, v1) = i := hy1 ▸ hy.2; rw [hc_pv1] at hc; simp [hc.symm, hy1]
        · have hc : c s(p, v2) = i := hy2 ▸ hy.2; rw [hc_pv2] at hc
          have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
          simp [hne, hy2]
        · have hc : c s(p, x) = i := hyx ▸ hy.2; rw [hc_px] at hc
          have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
          simp [hne, hyx]
        · have hc : c s(p, a) = i := hya ▸ hy.2; rw [hc_pa] at hc; simp [hc.symm, hya]
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (by split_ifs <;> exact hcard2 _ _)
    · by_cases hvw : v = w
      · rw [hvw]
        have hsub : (colorClassV G c i).neighborFinset w ⊆ if i = k then {v2, x} else {v1, b} := by
          intro y hy
          rw [mem_neighborFinset, colorClassV_adj] at hy
          rcases hw_only' y hy.1 with hy1 | hy2 | hyx | hyb
          · have hc : c s(w, v1) = i := hy1 ▸ hy.2; rw [hc_wv1] at hc
            have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
            simp [hne, hy1]
          · have hc : c s(w, v2) = i := hy2 ▸ hy.2; rw [hc_wv2] at hc; simp [hc.symm, hy2]
          · have hc : c s(w, x) = i := hyx ▸ hy.2; rw [hc_wx] at hc; simp [hc.symm, hyx]
          · have hc : c s(w, b) = i := hyb ▸ hy.2; rw [hc_wb] at hc
            have hne : i ≠ k := by rw [← hc]; exact opp2_ne k
            simp [hne, hyb]
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans (by split_ifs <;> exact hcard2 _ _)
      · by_cases hvx : v = x
        · rw [hvx]
          have hle := starExtend_deg_x_le a b hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpw hxv1 hxv2
            cH0 k (opp2 k) (opp2 k) k k (opp2 k) (opp2 k) k i
          change (colorClassV G c i).degree x ≤ (colorClassV H0 cH0 i).degree xH +
            (if opp2 k = i then 1 else 0) + (if k = i then 1 else 0) at hle
          rcases fin2_eq_or_eq i k with hik | hiopp
          · have hxk1' : (colorClassV H0 cH0 k).degree xH = 1 := hx_k1
            have hne : opp2 k ≠ k := opp2_ne k
            rw [hik] at hle ⊢
            simp only [hxk1', hne, ↓reduceIte] at hle
            omega
          · have hxopp1' : (colorClassV H0 cH0 (opp2 k)).degree xH = 1 := hx_opp1
            have hne : k ≠ opp2 k := (opp2_ne k).symm
            rw [hiopp] at hle ⊢
            simp only [hxopp1', hne, ↓reduceIte] at hle
            omega
        · exact hdeg_other i v hvp hvw hvx

theorem twinC4_common_nbr_star_extend_V {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {p w v1 v2 x a b : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2) (hx4 : G.degree x = 4)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hpa : G.Adj p a) (hwb : G.Adj w b)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) (hnpw : ¬ G.Adj p w)
    (hxv1 : x ≠ v1) (hxv2 : x ≠ v2)
    (ha_ne : a ≠ v1 ∧ a ≠ v2 ∧ a ≠ x) (hna_w : ¬ G.Adj w a)
    (hb_ne : b ≠ v1 ∧ b ≠ v2 ∧ b ≠ x) (hnb_p : ¬ G.Adj p b) (hab : a ≠ b)
    (cstar : Sym2 (Option (Rem4 p w v1 v2)) → Fin 2)
    (hcstar : IsLinearColoringV
      (starGraph (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V))
        ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩
        ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩) cstar)
    (hnot_opp_mono : ¬ ∃ k : Fin 2,
      cstar s(none, some ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩) = k ∧
      cstar s(none, some ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩) = k ∧
      (colorClassV (starGraph (G.induce ({z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set V))
        ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩
        ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩) cstar (opp2 k)).degree
        (some ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩) = 2) :
    HasTwoLF G := by
  let S : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
  let H0 := G.induce S
  let xH : Rem4 p w v1 v2 := ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩
  let aH : Rem4 p w v1 v2 := ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩
  let bH : Rem4 p w v1 v2 := ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩
  let Hz := starGraph H0 aH bH
  let cH0 : Sym2 (Rem4 p w v1 v2) → Fin 2 := fun e => cstar (Sym2.map some e)
  have hcH0 : IsLinearColoringV H0 cH0 := isLinearColoringV_of_starGraph_p24 H0 aH bH cstar hcstar
  have hlinStar := (isLinearColoringV_iff_degree Hz cstar).mp hcstar
  have hdx0 : H0.degree xH = 2 := by
    have hsum := H0_degree_eq_of_induce_drop G xH
    have hd2 := drop_filter_card_two_pw G hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpw hxv1 hxv2
    change H0.degree xH +
      (Finset.univ.filter (fun y : V => ¬ (y ≠ v1 ∧ y ≠ v2 ∧ y ≠ p ∧ y ≠ w) ∧ G.Adj x y)).card = G.degree x at hsum
    omega
  let ca := cstar s(none, some aH)
  let cb := cstar s(none, some bH)
  have hsum_ca : (colorClassV H0 cH0 ca).degree xH +
      (colorClassV H0 cH0 (opp2 ca)).degree xH = H0.degree xH :=
    colorClassV_degree_add H0 cH0 xH ca
  have hdeg_x_star_eq : ∀ j : Fin 2,
      (colorClassV Hz cstar j).degree (some xH) = (colorClassV H0 cH0 j).degree xH := by
    intro j
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => match y with | none => xH | some z => z) ?_ ?_ ?_
    · intro y hy
      rw [mem_neighborFinset, colorClassV_adj] at hy
      cases y with
      | none =>
        rw [starGraph_some_none] at hy
        rcases hy.1 with h | h
        · exact False.elim (ha_ne.2.2 (congrArg (fun u : Rem4 p w v1 v2 => u.1) h).symm)
        · exact False.elim (hb_ne.2.2 (congrArg (fun u : Rem4 p w v1 v2 => u.1) h).symm)
      | some z =>
        rw [mem_neighborFinset, colorClassV_adj]
        exact hy
    · intro y1 hy1 y2 hy2 heq
      rw [mem_neighborFinset, colorClassV_adj] at hy1 hy2
      cases y1 with
      | none =>
        rw [starGraph_some_none] at hy1
        rcases hy1.1 with h | h <;> first | exact False.elim (ha_ne.2.2 (congrArg (fun u : Rem4 p w v1 v2 => u.1) h).symm) | exact False.elim (hb_ne.2.2 (congrArg (fun u : Rem4 p w v1 v2 => u.1) h).symm)
      | some z1 =>
        cases y2 with
        | none =>
          rw [starGraph_some_none] at hy2
          rcases hy2.1 with h | h <;> first | exact False.elim (ha_ne.2.2 (congrArg (fun u : Rem4 p w v1 v2 => u.1) h).symm) | exact False.elim (hb_ne.2.2 (congrArg (fun u : Rem4 p w v1 v2 => u.1) h).symm)
        | some z2 => exact congrArg some heq
    · intro z hz
      rw [mem_neighborFinset, colorClassV_adj] at hz
      exact ⟨some z, (mem_neighborFinset (colorClassV Hz cstar j) (some xH) (some z)).mpr
        ((colorClassV_adj _ _ _ _ _).mpr hz), rfl⟩
  have ha_le1 : (colorClassV H0 cH0 ca).degree aH ≤ 1 :=
    colorClassV_starGraph_degree_le_sub_one H0 cstar cH0 (fun _ => rfl) ca (Or.inl rfl) rfl
      ((hlinStar ca).2 (some aH))
  have hb_le1 : (colorClassV H0 cH0 cb).degree bH ≤ 1 :=
    colorClassV_starGraph_degree_le_sub_one H0 cstar cH0 (fun _ => rfl) cb (Or.inr rfl) rfl
      ((hlinStar cb).2 (some bH))
  have habH : aH ≠ bH := fun h => hab (congrArg (fun u : Rem4 p w v1 v2 => u.1) h)
  let swapRem : Rem4 w p v1 v2 → Rem4 p w v1 v2 := fun u => ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.2, u.2.2.2.1⟩
  let S_wp : Set V := {z : V | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ w ∧ z ≠ p}
  let H0_wp := G.induce S_wp
  let cH0_wp : Sym2 (Rem4 w p v1 v2) → Fin 2 := fun e => cH0 (Sym2.map swapRem e)
  let eSw : Rem4 w p v1 v2 ≃ Rem4 p w v1 v2 :=
    { toFun := swapRem
      invFun := fun u => ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.2, u.2.2.2.1⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
  have hcH0_wp : IsLinearColoringV H0_wp cH0_wp := by
    rw [isLinearColoringV_iff_degree]
    intro j
    let fHom : colorClassV H0_wp cH0_wp j →g colorClassV H0 cH0 j :=
      { toFun := swapRem
        map_rel' := fun {_ _} h => by
          simp only [colorClassV_adj, induce_adj, H0_wp, H0, cH0_wp, Sym2.map_mk, swapRem] at h ⊢
          exact h }
    refine ⟨isAcyclic_of_inj_hom_p24 fHom (fun _ _ h => Subtype.ext (congrArg (fun u : Rem4 p w v1 v2 => u.1) h))
      ((isLinearColoringV_iff_degree H0 cH0).mp hcH0 j).1, fun z => ?_⟩
    have hdeg : (colorClassV H0_wp cH0_wp j).degree z = (colorClassV H0 cH0 j).degree (swapRem z) :=
      (degree_map_equiv_p24 eSw (colorClassV H0_wp cH0_wp j) (colorClassV H0 cH0 j)
        (fun _ _ => by simp [colorClassV_adj, H0_wp, H0, cH0_wp, eSw, swapRem]) z).symm
    rw [hdeg]
    exact ((isLinearColoringV_iff_degree H0 cH0).mp hcH0 j).2 (swapRem z)
  have hdeg_wp : ∀ j (z : Rem4 w p v1 v2),
      (colorClassV H0_wp cH0_wp j).degree z = (colorClassV H0 cH0 j).degree (swapRem z) := fun j z =>
    (degree_map_equiv_p24 eSw (colorClassV H0_wp cH0_wp j) (colorClassV H0 cH0 j)
      (fun _ _ => by simp [colorClassV_adj, H0_wp, H0, cH0_wp, eSw, swapRem]) z).symm
  by_cases hcab : ca = cb
  · have h_not_opp2 : (colorClassV H0 cH0 (opp2 ca)).degree xH ≠ 2 := by
      intro h2
      apply hnot_opp_mono
      refine ⟨ca, rfl, hcab.symm, ?_⟩
      rw [hdeg_x_star_eq (opp2 ca)]
      exact h2
    have hdx_le := ((isLinearColoringV_iff_degree H0 cH0).mp hcH0 (opp2 ca)).2 xH
    by_cases hdx_opp0 : (colorClassV H0 cH0 (opp2 ca)).degree xH = 0
    · exact twinC4_star_extend_sub1a hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpa hwb
        h12 hpw hnpw hxv1 hxv2 ha_ne hna_w hb_ne hnb_p hab cH0 hcH0 ca ha_le1
        (by rw [hcab]; exact hb_le1) hdx_opp0
    · have hdx_opp1 : (colorClassV H0 cH0 (opp2 ca)).degree xH = 1 := by omega
      have hdx_ca1 : (colorClassV H0 cH0 ca).degree xH = 1 := by omega
      have hnr_ab : ¬ (colorClassV H0 cH0 ca).Reachable aH bH :=
        not_reachable_of_starGraph_acyclic H0 habH cstar cH0 (fun _ => rfl) ca
          (hlinStar ca).1 rfl hcab.symm
      by_cases hnr_xa : (colorClassV H0 cH0 ca).Reachable xH aH
      · have hnr_xb : ¬ (colorClassV H0 cH0 ca).Reachable xH bH :=
          fun h => hnr_ab (hnr_xa.symm.trans h)
        let xHw : Rem4 w p v1 v2 := ⟨x, hxv1, hxv2, hwx.ne', hpx.ne'⟩
        let aHw : Rem4 w p v1 v2 := ⟨a, ha_ne.1, ha_ne.2.1, fun h => hnpw (h ▸ hpa), hpa.ne'⟩
        let bHw : Rem4 w p v1 v2 := ⟨b, hb_ne.1, hb_ne.2.1, hwb.ne', fun h => hnpw (h ▸ hwb).symm⟩
        have hb_le_wp : (colorClassV H0_wp cH0_wp ca).degree bHw ≤ 1 := by
          rw [hdeg_wp ca bHw, hcab]; exact hb_le1
        have ha_le_wp : (colorClassV H0_wp cH0_wp ca).degree aHw ≤ 1 := by
          rw [hdeg_wp ca aHw]; exact ha_le1
        have hxk_wp : (colorClassV H0_wp cH0_wp ca).degree xHw = 1 := by
          rw [hdeg_wp ca xHw]; exact hdx_ca1
        have hxopp_wp : (colorClassV H0_wp cH0_wp (opp2 ca)).degree xHw = 1 := by
          rw [hdeg_wp (opp2 ca) xHw]; exact hdx_opp1
        have hnr_xb_wp : ¬ (colorClassV H0_wp cH0_wp ca).Reachable xHw bHw := by
          rintro ⟨q⟩
          let fHom : colorClassV H0_wp cH0_wp ca →g colorClassV H0 cH0 ca :=
            { toFun := swapRem
              map_rel' := fun {_ _} h => by
                simp only [colorClassV_adj, induce_adj, H0_wp, H0, cH0_wp, Sym2.map_mk, swapRem] at h ⊢
                exact h }
          exact hnr_xb ⟨q.map fHom⟩
        exact twinC4_star_extend_mono_bichrom hw4 hp4 hv1 hv2 hwv1 hpv1 hwv2 hpv2 hwx hpx hwb hpa
          h12 hpw.symm (fun h => hnpw h.symm) hxv1 hxv2 hb_ne hnb_p ha_ne hna_w hab.symm
          cH0_wp hcH0_wp ca hb_le_wp ha_le_wp hxk_wp hxopp_wp hnr_xb_wp
      · exact twinC4_star_extend_mono_bichrom hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpa hwb
          h12 hpw hnpw hxv1 hxv2 ha_ne hna_w hb_ne hnb_p hab cH0 hcH0 ca ha_le1
          (by rw [hcab]; exact hb_le1) hdx_ca1 hdx_opp1 hnr_xa
  · have hcb_eq : cb = opp2 ca := fin2_ne_iff_eq_opp2.mp (Ne.symm hcab)
    have hdx_opp_le := ((isLinearColoringV_iff_degree H0 cH0).mp hcH0 (opp2 ca)).2 xH
    have hdx_ca_le := ((isLinearColoringV_iff_degree H0 cH0).mp hcH0 ca).2 xH
    by_cases hdx_opp0 : (colorClassV H0 cH0 (opp2 ca)).degree xH = 0
    · exact twinC4_star_extend_opp_mono_x hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpa hwb
        h12 hpw hnpw hxv1 hxv2 ha_ne hna_w hb_ne hnb_p hab cH0 hcH0 ca ha_le1
        (by rw [← hcb_eq]; exact hb_le1) hdx_opp0
    · by_cases hdx_ca0 : (colorClassV H0 cH0 ca).degree xH = 0
      · let xHw : Rem4 w p v1 v2 := ⟨x, hxv1, hxv2, hwx.ne', hpx.ne'⟩
        let aHw : Rem4 w p v1 v2 := ⟨a, ha_ne.1, ha_ne.2.1, fun h => hnpw (h ▸ hpa), hpa.ne'⟩
        let bHw : Rem4 w p v1 v2 := ⟨b, hb_ne.1, hb_ne.2.1, hwb.ne', fun h => hnpw (h ▸ hwb).symm⟩
        have hb_le_wp : (colorClassV H0_wp cH0_wp cb).degree bHw ≤ 1 := by
          rw [hdeg_wp cb bHw]; exact hb_le1
        have ha_le_wp : (colorClassV H0_wp cH0_wp (opp2 cb)).degree aHw ≤ 1 := by
          rw [hdeg_wp (opp2 cb) aHw, hcb_eq, opp2_opp2]; exact ha_le1
        have hxopp_wp : (colorClassV H0_wp cH0_wp (opp2 cb)).degree xHw = 0 := by
          rw [hdeg_wp (opp2 cb) xHw, hcb_eq, opp2_opp2]; exact hdx_ca0
        exact twinC4_star_extend_opp_mono_x hw4 hp4 hv1 hv2 hwv1 hpv1 hwv2 hpv2 hwx hpx hwb hpa
          h12 hpw.symm (fun h => hnpw h.symm) hxv1 hxv2 hb_ne hnb_p ha_ne hna_w hab.symm
          cH0_wp hcH0_wp cb hb_le_wp ha_le_wp hxopp_wp
      · have hdx_ca1 : (colorClassV H0 cH0 ca).degree xH = 1 := by omega
        have hdx_opp1 : (colorClassV H0 cH0 (opp2 ca)).degree xH = 1 := by omega
        exact twinC4_star_extend_opp_bichrom hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 hpx hwx hpa hwb
          h12 hpw hnpw hxv1 hxv2 ha_ne hna_w hb_ne hnb_p hab cH0 hcH0 ca ha_le1
          (by rw [← hcb_eq]; exact hb_le1) hdx_ca1 hdx_opp1

theorem min_evenDeg24_common_nbr_star_opp_mono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) {p w v1 v2 x : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hpx : G.Adj p x) (hwx : G.Adj w x) (hxv1 : x ≠ v1) (hxv2 : x ≠ v2) :
    have hnpw : ¬ G.Adj p w :=
      (even24_twinC4_nonadj_and_sub G hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw).1
    ∃ (a b : Fin n) (ha_ne : a ≠ v1 ∧ a ≠ v2 ∧ a ≠ x) (hb_ne : b ≠ v1 ∧ b ≠ v2 ∧ b ≠ x)
      (hpa : G.Adj p a) (hwb : G.Adj w b),
      ¬ G.Adj w a ∧ ¬ G.Adj p b ∧ a ≠ b ∧
      let H0 := G.induce ({z : Fin n | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set (Fin n))
      let xH : Rem4 p w v1 v2 := ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩
      let aH : Rem4 p w v1 v2 := ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩
      let bH : Rem4 p w v1 v2 := ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩
      let Hz := starGraph H0 aH bH
      (∃ cstar : Sym2 (Option (Rem4 p w v1 v2)) → Fin 2, IsLinearColoringV Hz cstar) ∧
      (∀ cstar : Sym2 (Option (Rem4 p w v1 v2)) → Fin 2, IsLinearColoringV Hz cstar →
        ∃ k : Fin 2,
          (colorClassV Hz cstar k).degree none = 2 ∧
          (colorClassV Hz cstar (opp2 k)).degree (some xH) = 2) := by
  have hsub := even24_twinC4_nonadj_and_sub G hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
  have hnpw : ¬ G.Adj p w := hsub.1
  have hx4 : G.degree x = 4 := by
    by_contra hne4
    have hx2 : G.degree x = 2 := (hmin.2.1 x).resolve_right hne4
    let P2 : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => G.Adj p v ∧ G.degree v = 2)
    have hsubP2 : ({v1, v2, x} : Finset (Fin n)) ⊆ P2 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]
      rcases hz with rfl | rfl | rfl
      · exact ⟨Finset.mem_univ _, hpv1, hv1⟩
      · exact ⟨Finset.mem_univ _, hpv2, hv2⟩
      · exact ⟨Finset.mem_univ _, hpx, hx2⟩
    have hge3 : 3 ≤ P2.card := by
      refine (Finset.card_le_card hsubP2).trans' ?_
      rw [Finset.card_insert_of_notMem (by simp [h12, hxv1.symm]),
        Finset.card_pair hxv2.symm]
    dsimp only [P2] at hge3
    have heq2 : (Finset.univ.filter (fun v : Fin n => G.Adj p v ∧ G.degree v = 2)).card = 2 :=
      (min_evenDeg24_all_pivots_twinC4 G hmin p hp4 (by omega)).1
    omega
  obtain ⟨a, ha1, ha2, hax, hap, haw, hpa, hp_only⟩ :=
    exists_fourth_nbr_of_twinC4 G hp4 hpv1 hpv2 hpx h12 hxv1 hxv2 hnpw
  obtain ⟨b, hb1, hb2, hbx, hbw, hbp, hwb, hw_only⟩ :=
    exists_fourth_nbr_of_twinC4 G hw4 hwv1 hwv2 hwx h12 hxv1 hxv2 (fun h => hnpw h.symm)
  have hab : a ≠ b := by
    intro heq
    subst heq
    let S1 : Set (Fin n) := {y : Fin n | y ≠ v2}
    let V1 := {y : Fin n // y ∈ S1}
    let G1 := G.induce S1
    let v1_1 : V1 := ⟨v1, h12⟩
    let S12 : Set V1 := {u : V1 | u ≠ v1_1}
    let V12 := {u : V1 // u ∈ S12}
    let G12 := G1.induce S12
    have hlt12 : Fintype.card V12 < n := lt_of_lt_of_eq (card_induce2_lt h12) (Fintype.card_fin n)
    obtain ⟨c12, hc12⟩ := hasTwoLF_of_min_sub_p24 hmin G12 hlt12 hsub.2.1 hsub.2.2
    obtain ⟨i, hpi, hwi⟩ :=
      even24_twinC4_forced_same_mono hmin.2.2.1 hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
    let p12 : V12 := ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
    let w12 : V12 := ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩
    let x12 : V12 := ⟨⟨x, hxv2⟩, fun h => hxv1 (congrArg Subtype.val h)⟩
    let a12 : V12 := ⟨⟨a, ha2⟩, fun h => ha1 (congrArg Subtype.val h)⟩
    have hp_deg2 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
    have hw_deg2 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
    have hpi' : (colorClassV G12 c12 i).degree p12 = 2 := hpi
    have hwi' : (colorClassV G12 c12 i).degree w12 = 2 := hwi
    have hp_opp0 : (colorClassV G12 c12 (opp2 i)).degree p12 = 0 := by
      have hsum_p := colorClassV_degree_add G12 c12 p12 i
      omega
    have hw_opp0 : (colorClassV G12 c12 (opp2 i)).degree w12 = 0 := by
      have hsum_w := colorClassV_degree_add G12 c12 w12 i
      omega
    have hcol_all_p : ∀ u : V12, G12.Adj p12 u → c12 s(p12, u) = i := by
      intro u hu
      by_contra hne
      have hopp : c12 s(p12, u) = opp2 i := fin2_ne_iff_eq_opp2.mp hne
      have hmem : u ∈ (colorClassV G12 c12 (opp2 i)).neighborFinset p12 :=
        (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hu, hopp⟩)
      have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree, hp_opp0] at hpos
      omega
    have hcol_all_w : ∀ u : V12, G12.Adj w12 u → c12 s(w12, u) = i := by
      intro u hu
      by_contra hne
      have hopp : c12 s(w12, u) = opp2 i := fin2_ne_iff_eq_opp2.mp hne
      have hmem : u ∈ (colorClassV G12 c12 (opp2 i)).neighborFinset w12 :=
        (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hu, hopp⟩)
      have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree, hw_opp0] at hpos
      omega
    let K := colorClassV G12 c12 i
    have h1 : K.Adj p12 x12 := (colorClassV_adj _ _ _ _ _).mpr ⟨hpx, hcol_all_p x12 hpx⟩
    have h2 : K.Adj x12 w12 := by
      rw [colorClassV_adj, Sym2.eq_swap]
      exact ⟨hwx.symm, hcol_all_w x12 hwx⟩
    have h3 : K.Adj w12 a12 := (colorClassV_adj _ _ _ _ _).mpr ⟨hwb, hcol_all_w a12 hwb⟩
    have h4 : K.Adj a12 p12 := by
      rw [colorClassV_adj, Sym2.eq_swap]
      exact ⟨hpa.symm, hcol_all_p a12 hpa⟩
    let cyc : K.Walk p12 p12 := .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))
    have hpx12 : p12 ≠ x12 := fun h => hpx.ne (congrArg (fun u => u.1.1) h)
    have hpw12 : p12 ≠ w12 := fun h => hpw (congrArg (fun u => u.1.1) h)
    have hpa12 : p12 ≠ a12 := fun h => hpa.ne (congrArg (fun u => u.1.1) h)
    have hxw12 : x12 ≠ w12 := fun h => hwx.ne' (congrArg (fun u => u.1.1) h)
    have hxa12 : x12 ≠ a12 := fun h => hax.symm (congrArg (fun u => u.1.1) h)
    have hwa12 : w12 ≠ a12 := fun h => hwb.ne (congrArg (fun u => u.1.1) h)
    have hsup_nd : cyc.support.tail.Nodup := by
      simp only [cyc, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hxw12, hxa12, hpx12.symm⟩, ⟨hwa12, hpw12.symm⟩, hpa12.symm⟩
    have hedge_nd : cyc.edges.Nodup := by
      simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨sym2_ne_of_four_p24 (Or.inl hpx12) (Or.inl hpw12),
        sym2_ne_first_disj hpw12 hpa12,
        sym2_ne_of_four_p24 (Or.inl hpa12) (Or.inr hxa12)⟩,
        ⟨sym2_ne_of_four_p24 (Or.inl hxw12) (Or.inl hxa12),
        sym2_ne_first_disj hxa12 hpx12.symm⟩,
        sym2_ne_of_four_p24 (Or.inl hwa12) (Or.inl hpw12.symm)⟩
    have hcyc : cyc.IsCycle := by
      rw [Walk.isCycle_def, Walk.isTrail_def]
      exact ⟨hedge_nd, by simp [cyc], hsup_nd⟩
    exact ((isLinearColoringV_iff_degree G12 c12).mp hc12 i).1 cyc hcyc
  have hna_w : ¬ G.Adj w a := by
    intro hwa
    rcases hw_only a hwa with h | h | h | h
    · exact ha1 h
    · exact ha2 h
    · exact hax h
    · exact hab h
  have hnb_p : ¬ G.Adj p b := by
    intro hpb
    rcases hp_only b hpb with h | h | h | h
    · exact hb1 h
    · exact hb2 h
    · exact hbx h
    · exact hab h.symm
  have ha_ne : a ≠ v1 ∧ a ≠ v2 ∧ a ≠ x := ⟨ha1, ha2, hax⟩
  have hb_ne : b ≠ v1 ∧ b ≠ v2 ∧ b ≠ x := ⟨hb1, hb2, hbx⟩
  refine ⟨a, b, ha_ne, hb_ne, hpa, hwb, hna_w, hnb_p, hab, ?_⟩
  let H0 := G.induce ({z : Fin n | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set (Fin n))
  let xH : Rem4 p w v1 v2 := ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩
  let aH : Rem4 p w v1 v2 := ⟨a, ha1, ha2, hap, haw⟩
  let bH : Rem4 p w v1 v2 := ⟨b, hb1, hb2, hbp, hbw⟩
  let Hz := starGraph H0 aH bH
  obtain ⟨hlt, hdegHz, hevenHz, _, _⟩ :=
    twinC4_common_nbr_star_isDeg_and_even24 hmin.1 hmin.2.1 hp4 hw4 hv1 hv2 hx4
      hpv1 hwv1 hpv2 hwv2 hpx hwx hpa hwb h12 hpw hnpw hxv1 hxv2 ha_ne hna_w hb_ne hnb_p hab
  rw [Fintype.card_fin] at hlt
  refine ⟨hasTwoLF_of_min_sub_p24 hmin Hz hlt hdegHz hevenHz, ?_⟩
  intro cstar hcstar
  by_contra hnone
  apply hmin.2.2.1
  refine twinC4_common_nbr_star_extend_V hp4 hw4 hv1 hv2 hx4 hpv1 hwv1 hpv2 hwv2 hpx hwx hpa hwb
    h12 hpw hnpw hxv1 hxv2 ha_ne hna_w hb_ne hnb_p hab cstar hcstar ?_
  rintro ⟨k, hka, hkb, hkx⟩
  apply hnone
  refine ⟨k, ?_, hkx⟩
  have hle : (colorClassV Hz cstar k).degree none ≤ 2 :=
    ((isLinearColoringV_iff_degree Hz cstar).mp hcstar k).2 none
  have habH : aH ≠ bH := fun h => hab (congrArg (fun u : Rem4 p w v1 v2 => u.1) h)
  have hsub_none : {some aH, some bH} ⊆ (colorClassV Hz cstar k).neighborFinset none := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_neighborFinset, colorClassV_adj]
    rcases hy with rfl | rfl
    · exact ⟨Or.inl rfl, hka⟩
    · exact ⟨Or.inr rfl, hkb⟩
  have hge2 : 2 ≤ (colorClassV Hz cstar k).degree none := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub_none).trans' (by rw [Finset.card_pair (fun h => habH (Option.some.inj h))])
  dsimp only [Hz, H0, aH, bH] at hle hge2
  omega

end TwinC4CommonNbrStar

end Arxiv200706066Even24AltContractCore


