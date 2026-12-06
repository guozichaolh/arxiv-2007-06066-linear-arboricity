import EvenDeg24MinCE

/-!
Phase 17 Milestone 17.1 -- Structural Parity, Non-Twin Pivot Reduction, Adjacency I_1,
Sharpened Minimal-Counterexample Obstructions, and `EvenDeg24SignNoMonoProp` (`EvenDeg24PivotAndSign_core`).

1. `evenDeg24_v2_bichrom_even`: In any `{2, 4}`-regular graph with a valid 2-LF, the number of
   bichromatic degree-2 vertices is even.
2. `evenDeg24_nontwin_pivot_extend`: Unconditional non-twin pivot reduction `(G \ {v1, v2}) + v*`
   and universal 2-LF extension preserving colors on `G \ {v1, v2}`.
3. `min_evenDeg24_all_pivots_twinC4`, `min_evenDeg24_no_suppressible_v2`,
   `min_evenDeg24_no_twodeg_v2_merge`: Full structural elimination of every reducible configuration
   in any `IsMinEvenDeg24CE`.
4. `evenDeg24_I1_of_adj_v2`: Unconditional `I_1` whenever a degree-2 vertex has a degree-2 neighbor.
5. `EvenDeg24SignNoMonoProp`, `main_of_evenDeg24_signNoMono_V`,
   `signNoMono_nontwin_same_sign_extend`, `signNoMono_twinC4_opp_sign_extend`:
   Reduction of `arXiv:2007.06066` to `EvenDeg24SignNoMonoProp` with exact pivot dualities.
-/

namespace Arxiv200706066Even24PivotCore

open SimpleGraph Finset OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElimCore Arxiv200706066MinElim Arxiv200706066Even24MinCECore

section GeneralHelpers

private lemma isDegenerateV_map_equiv_p17 {U W : Type} [Fintype U] [Fintype W]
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
    have h1 : G.Adj (e x) (e (e.symm z)) := by simpa using hz.2
    exact (hadj x (e.symm z)).mp h1
  exact hle.trans hcard

private lemma degree_map_equiv_p17 {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W]
    (e : U ≃ W) (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hadj : ∀ u1 u2, G.Adj (e u1) (e u2) ↔ H.Adj u1 u2) (u : U) :
    H.degree u = G.degree (e u) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro x hx
    rw [mem_neighborFinset] at hx ⊢
    exact (hadj u x).mpr hx
  · intro y hy
    rw [mem_neighborFinset] at hy
    refine ⟨e.symm y, (mem_neighborFinset H u (e.symm y)).mpr ((hadj u (e.symm y)).mp (by simpa using hy)), by simp⟩

private lemma sym2_map_inj_p17 {U W : Type} {f : U → W} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h
  induction a using Sym2.ind with | _ a1 a2 =>
  induction b using Sym2.ind with | _ b1 b2 =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

private lemma isAcyclic_of_inj_hom_p17 {U W : Type} {H : SimpleGraph U} {G : SimpleGraph W}
    (f : H →g G) (hinj : Function.Injective f) (hG : G.IsAcyclic) : H.IsAcyclic := by
  intro u p hp
  rw [Walk.isCycle_def, Walk.isTrail_def] at hp
  refine hG (p.map f) ?_
  rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_map, Walk.support_map, ← List.map_tail]
  refine ⟨hp.1.map (sym2_map_inj_p17 hinj), ?_, hp.2.2.map hinj⟩
  cases p with
  | nil => exact False.elim (hp.2.1 rfl)
  | cons _ _ => simp

private lemma hasTwoLF_transport_equiv_p17 {U W : Type} [Fintype U] [DecidableEq U]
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
  refine ⟨isAcyclic_of_inj_hom_p17 fHom e.injective (hcG i).1, fun u => ?_⟩
  have hle : (colorClassV H cH i).degree u ≤ (colorClassV G cG i).degree (e u) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
    intro z hz
    rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hz ⊢
    exact ⟨(hadj u z).mpr hz.1, hz.2⟩
  exact hle.trans ((hcG i).2 (e u))

private lemma hasTwoLF_of_min_sub_p17 {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G)
    {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]
    (hlt : Fintype.card U < n) (hdegH : IsDegenerateV H 2) (hevenH : IsEvenDeg24 H) :
    HasTwoLF H := by
  let m := Fintype.card U
  let e : U ≃ Fin m := Fintype.equivFin U
  let Hm : SimpleGraph (Fin m) := H.comap e.symm
  have hadj : ∀ u1 u2, Hm.Adj (e u1) (e u2) ↔ H.Adj u1 u2 := fun u1 u2 => by simp [Hm]
  have hdegHm : IsDegenerateV Hm 2 := isDegenerateV_map_equiv_p17 e H Hm hadj hdegH
  have hevenHm : IsEvenDeg24 Hm := fun y => by
    rw [← e.apply_symm_apply y, ← degree_map_equiv_p17 e H Hm hadj (e.symm y)]
    exact hevenH (e.symm y)
  exact hasTwoLF_transport_equiv_p17 e H Hm hadj (hmin.2.2.2 m Hm hlt hdegHm hevenHm)

private lemma deg_induce_drop_p17 {V : Type} [Fintype V] [DecidableEq V]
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

private lemma starGraph_degree_none_eq_p17 {U : Type} [Fintype U] [DecidableEq U]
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

private lemma starGraph_degree_some_eq_p17 {U : Type} [Fintype U] [DecidableEq U]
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

private lemma isLinearColoringV_of_starGraph_p17 {U : Type} [Fintype U] [DecidableEq U]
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
  refine ⟨isAcyclic_of_inj_hom_p17 fHom (Option.some_injective _) (hlin i).1, fun z => ?_⟩
  have hle : (colorClassV H cH i).degree z ≤ (colorClassV (starGraph H a b) cstar i).degree (some z) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn some ?_ (Option.some_injective _).injOn
    intro y hy
    rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy ⊢
    exact ⟨hy.1, hy.2⟩
  exact hle.trans ((hlin i).2 (some z))

private lemma fin2_cases_eq (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma not_reachable_of_sub_adj_acyclic {V : Type} [DecidableEq V]
    {G H : SimpleGraph V} (hle : H ≤ G) (hacyc : G.IsAcyclic)
    {u v : V} (hadj : G.Adj u v) (hnH : ¬ H.Adj u v) :
    ¬ H.Reachable u v := by
  rintro ⟨w⟩
  let p := w.toPath
  have hpe : ∀ e ∈ p.1.edges, e ≠ s(u, v) := by
    intro e he hEq
    rw [hEq] at he
    have hadj_p := Walk.adj_of_mem_edges _ he
    exact hnH (by simpa using hadj_p)
  let fId : H →g G := { toFun := id, map_rel' := @fun _ _ h => hle h }
  let pG : G.Walk u v := p.1.map fId
  have hpG_path : pG.IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact p.2.support_nodup.map (fun _ _ h => h)
  have hpG_edges : s(u, v) ∉ pG.edges := by
    intro hm
    rw [Walk.edges_map] at hm
    rcases List.mem_map.mp hm with ⟨e, he, hEq⟩
    have : e = s(u, v) := by simpa [fId] using hEq
    exact hpe e he this
  have hq : (Walk.cons hadj pG.reverse).IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, by simp, ?_⟩
    · rw [Walk.edges_cons, Walk.edges_reverse, List.nodup_cons, List.mem_reverse, List.nodup_reverse]
      exact ⟨hpG_edges, hpG_path.isTrail.edges_nodup⟩
    · simp only [Walk.support_cons, List.tail_cons, Walk.support_reverse, List.nodup_reverse]
      exact hpG_path.support_nodup
  exact hacyc (Walk.cons hadj pG.reverse) hq

private lemma not_nil_of_ne_p17 {V : Type} {G : SimpleGraph V} {a b : V}
    (hab : a ≠ b) (p : G.Walk a b) : ¬ p.Nil := fun h => by
  cases h
  exact hab rfl

private lemma first_edge_of_not_nil {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hne : ¬ p.Nil) : ∃ y : V, G.Adj a y ∧ s(a, y) ∈ p.edges := by
  cases p with
  | nil => simp at hne
  | cons hadj _ => exact ⟨_, hadj, List.mem_cons_self⟩

private lemma last_edge_of_not_nil {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hne : ¬ p.Nil) : ∃ x : V, G.Adj x b ∧ s(x, b) ∈ p.edges := by
  induction p with
  | nil => simp at hne
  | @cons a u b hadj p ih =>
    cases p with
    | nil => exact ⟨a, hadj, List.mem_cons_self⟩
    | cons hadj2 p2 =>
      obtain ⟨x, hx, hxmem⟩ := ih (by simp)
      exact ⟨x, hx, List.mem_cons_of_mem _ hxmem⟩

private lemma not_reachable_extend_deg2_diff_a_of_not_reach {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v p w1 w2 : V}
    (hpv : p ≠ v) (hw2v : w2 ≠ v) (_hpw1 : p ≠ w1) (_hw12 : w1 ≠ w2)
    (honly : ∀ z, G.Adj v z → z = p ∨ z = w1)
    (c' : Sym2 {x : V // x ≠ v} → Fin 2) {a b : Fin 2} (hab : b ≠ a)
    (hnr : ¬ (colorClassV (G.induce ({x : V | x ≠ v} : Set V)) c' a).Reachable ⟨p, hpv⟩ ⟨w2, hw2v⟩) :
    ¬ (colorClassV G (extendColoring v c' (fun z => if z = p then b else a)) a).Reachable p w2 := by
  let col : V → Fin 2 := fun z => if z = p then b else a
  let H := colorClassV G (extendColoring v c' col) a
  let H' := colorClassV (G.induce ({x : V | x ≠ v} : Set V)) c' a
  have hv_only : ∀ z : V, H.Adj v z → z = w1 := by
    intro z hz
    rw [colorClassV_adj] at hz
    rcases honly z hz.1 with rfl | rfl
    · exfalso
      rw [extendColoring_self_left] at hz
      have hcol : col z = b := if_pos rfl
      exact hab (hcol.symm.trans hz.2)
    · rfl
  have hwalk : ∀ (n : ℕ) {x y : V} (q : H.Walk x y), q.length ≤ n →
      ∀ (hxv : x ≠ v) (hyv : y ≠ v), H'.Reachable ⟨x, hxv⟩ ⟨y, hyv⟩ := by
    intro n
    induction n with
    | zero =>
      intro x y q hlen hxv hyv
      cases q with
      | nil => exact Reachable.refl _
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro x y q hlen hxv hyv
      cases q with
      | nil => exact Reachable.refl _
      | @cons _ y0 _ hxy0 q0 =>
        by_cases hy0v : y0 = v
        · subst y0
          have hx_w1 : x = w1 := hv_only x hxy0.symm
          cases q0 with
          | nil => exact False.elim (hyv rfl)
          | @cons _ y1 _ hy0y1 q1 =>
            have hy1_w1 : y1 = w1 := hv_only y1 hy0y1
            have hxy1 : x = y1 := hx_w1.trans hy1_w1.symm
            have hy1v : y1 ≠ v := fun h => hxv (hxy1.trans h)
            have heq_sub : (⟨x, hxv⟩ : {z : V // z ≠ v}) = ⟨y1, hy1v⟩ := Subtype.ext hxy1
            exact heq_sub ▸ ih q1 (by simp at hlen; omega) hy1v hyv
        · exact (colorClassV_extend_adj G v c' col a hxv hy0v hxy0).reachable.trans
            (ih q0 (by simp at hlen; omega) hy0v hyv)
  rintro ⟨q⟩
  exact hnr (hwalk q.length q (le_refl _) hpv hw2v)

private lemma mem_support_of_mem_edges_p17 {V : Type} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} {e : Sym2 V} (he : e ∈ p.edges) {z : V} (hz : z ∈ e) :
    z ∈ p.support := by
  induction p with
  | nil => simp at he
  | @cons a u b hadj p ih =>
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact Walk.start_mem_support _
      · exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
    · exact List.mem_cons_of_mem _ (ih he')

private lemma isCycle_map_of_injOn {V W : Type} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) {u : V} {w : G.Walk u u} (hw : w.IsCycle)
    (hinj : Set.InjOn f {x | x ∈ w.support}) : (w.map f).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def] at hw ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.edges_map]
    refine hw.1.map_on ?_
    intro e1 he1 e2 he2 hEq
    induction e1 using Sym2.ind with | _ a1 b1 =>
    induction e2 using Sym2.ind with | _ a2 b2 =>
    have ha1 : a1 ∈ w.support := mem_support_of_mem_edges_p17 he1 (Sym2.mem_mk_left _ _)
    have hb1 : b1 ∈ w.support := mem_support_of_mem_edges_p17 he1 (Sym2.mem_mk_right _ _)
    have ha2 : a2 ∈ w.support := mem_support_of_mem_edges_p17 he2 (Sym2.mem_mk_left _ _)
    have hb2 : b2 ∈ w.support := mem_support_of_mem_edges_p17 he2 (Sym2.mem_mk_right _ _)
    simp only [Sym2.map_mk, Sym2.eq_iff] at hEq ⊢
    rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hinj ha1 ha2 h1, hinj hb1 hb2 h2⟩
    · exact Or.inr ⟨hinj ha1 hb2 h1, hinj hb1 ha2 h2⟩
  · cases w with
    | nil => exact False.elim (hw.2.1 rfl)
    | cons _ _ => simp
  · cases w with
    | nil => exact False.elim (hw.2.1 rfl)
    | cons hadj w' =>
      simp only [Walk.support_cons, List.tail_cons] at hw
      simp only [Walk.map_cons, Walk.support_cons, List.tail_cons, Walk.support_map]
      refine hw.2.2.map_on ?_
      intro x hx y hy hxy
      exact hinj (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy) hxy

private lemma exists_two_adj_of_mem_cycle {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {w : G.Walk u u} (hw : w.IsCycle) (hv : v ∈ w.support) :
    ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b := by
  by_cases hvu : v = u
  · subst hvu
    have hlen : 3 ≤ w.length := hw.three_le_length
    cases w with
    | nil => simp at hlen
    | @cons _ x _ hux w' =>
      have hw'ne : ¬ w'.Nil := by
        intro hnil
        cases w' with
        | nil => simp at hlen
        | cons _ _ => cases hnil
      obtain ⟨y, hyu, hymem⟩ := last_edge_of_not_nil w' hw'ne
      have hnodup : (s(v, x) :: w'.edges).Nodup := by
        simpa [Walk.edges_cons] using hw.isTrail.edges_nodup
      have hne_e : s(v, x) ≠ s(y, v) := fun h => (List.nodup_cons.mp hnodup).1 (h ▸ hymem)
      have hxy : x ≠ y := fun h => by
        subst h
        exact hne_e Sym2.eq_swap
      exact ⟨x, y, hxy, hux, hyu.symm⟩
  · let p1 := w.takeUntil v hv
    let p2 := w.dropUntil v hv
    have hp1_ne : ¬ p1.Nil := not_nil_of_ne_p17 (Ne.symm hvu) p1
    have hp2_ne : ¬ p2.Nil := not_nil_of_ne_p17 hvu p2
    obtain ⟨x, hxv, hxmem⟩ := last_edge_of_not_nil p1 hp1_ne
    obtain ⟨y, hvy, hymem⟩ := first_edge_of_not_nil p2 hp2_ne
    have he_app : (p1.append p2).edges = w.edges := congrArg Walk.edges (w.take_spec hv)
    have hnodup : (p1.edges ++ p2.edges).Nodup := by
      rw [← Walk.edges_append, he_app]
      exact hw.isTrail.edges_nodup
    have hdisj := List.disjoint_of_nodup_append hnodup
    have hne_e : s(x, v) ≠ s(v, y) := fun h => hdisj hxmem (h ▸ hymem)
    have hxy : x ≠ y := fun h => by
      subst h
      exact hne_e Sym2.eq_swap
    exact ⟨x, y, hxy, hxv.symm, hvy⟩

end GeneralHelpers

section ParityTheorem

private lemma sum_mod_two_eq_filter_card_mod_two {V : Type} (s : Finset V) (f : V → ℕ) :
    (∑ v ∈ s, f v) % 2 = (s.filter (fun v => f v % 2 = 1)).card % 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.filter_insert]
    by_cases hfx : f x % 2 = 1
    · have hxn : x ∉ s.filter (fun v => f v % 2 = 1) := fun h => hx (Finset.mem_filter.mp h).1
      rw [if_pos hfx, Finset.card_insert_of_notMem hxn]
      omega
    · rw [if_neg hfx]
      omega

private lemma colorClass0_odd_iff_bichrom {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : IsEvenDeg24 G)
    (c : Sym2 V → Fin 2) (hc : IsLinearColoringV G c) (v : V) :
    (colorClassV G c 0).degree v % 2 = 1 ↔
      G.degree v = 2 ∧ ∃ u w : V, G.Adj v u ∧ G.Adj v w ∧ c s(v, u) ≠ c s(v, w) := by
  have hs := sum_colorClass_degrees G c v
  have hlin := (isLinearColoringV_iff_degree G c).mp hc
  have hd0 : (colorClassV G c 0).degree v ≤ 2 := (hlin 0).2 v
  have hd1 : (colorClassV G c 1).degree v ≤ 2 := (hlin 1).2 v
  rcases heven v with hv2 | hv4
  · obtain ⟨a, b, hab, ha, hb, honly⟩ := exists_pair_of_degree_eq_two G hv2
    have hnb_eq : (colorClassV G c 0).neighborFinset v =
        ({a, b} : Finset V).filter (fun z => c s(v, z) = 0) := by
      ext z
      rw [mem_neighborFinset, colorClassV_adj, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hz, hc0⟩ => ⟨(honly z).mp hz, hc0⟩,
        fun ⟨hz, hc0⟩ => ⟨hz.elim (fun h => h ▸ ha) (fun h => h ▸ hb), hc0⟩⟩
    have hdeg0_eq : (colorClassV G c 0).degree v =
        (if c s(v, a) = 0 then 1 else 0) + (if c s(v, b) = 0 then 1 else 0) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_eq]
      by_cases hca : c s(v, a) = 0 <;> by_cases hcb : c s(v, b) = 0 <;>
        simp [Finset.filter_insert, Finset.filter_singleton, hab, hca, hcb]
    by_cases hca : c s(v, a) = 0 <;> by_cases hcb : c s(v, b) = 0
    · constructor
      · intro hmod; exfalso; rw [hdeg0_eq, if_pos hca, if_pos hcb] at hmod; omega
      · rintro ⟨_, u, w, hvu, hvw, hne⟩
        exfalso
        rcases (honly u).mp hvu with rfl | rfl <;> rcases (honly w).mp hvw with rfl | rfl <;>
          exact hne (by simp [hca, hcb])
    · constructor
      · intro _; exact ⟨hv2, a, b, ha, hb, fun h => hcb (h ▸ hca)⟩
      · intro _; rw [hdeg0_eq, if_pos hca, if_neg hcb]
    · constructor
      · intro _; exact ⟨hv2, a, b, ha, hb, fun h => hca (h ▸ hcb)⟩
      · intro _; rw [hdeg0_eq, if_neg hca, if_pos hcb]
    · have hca1 : c s(v, a) = 1 := by
        rcases fin2_cases_eq (c s(v, a)) with h0 | h1; exact False.elim (hca h0); exact h1
      have hcb1 : c s(v, b) = 1 := by
        rcases fin2_cases_eq (c s(v, b)) with h0 | h1; exact False.elim (hcb h0); exact h1
      constructor
      · intro hmod; exfalso; rw [hdeg0_eq, if_neg hca, if_neg hcb] at hmod; omega
      · rintro ⟨_, u, w, hvu, hvw, hne⟩
        exfalso
        rcases (honly u).mp hvu with rfl | rfl <;> rcases (honly w).mp hvw with rfl | rfl <;>
          exact hne (by simp [hca1, hcb1])
  · constructor
    · intro hmod; exfalso; omega
    · rintro ⟨h2, _⟩; exfalso; omega

/-- Parity Theorem: in any `{2, 4}`-regular graph with a valid 2-LF, the number of
bichromatic degree-2 vertices is even. -/
theorem evenDeg24_v2_bichrom_even {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : IsEvenDeg24 G)
    (c : Sym2 V → Fin 2) (hc : IsLinearColoringV G c) :
    Even (Finset.univ.filter (fun v => G.degree v = 2 ∧
      ∃ u w : V, G.Adj v u ∧ G.Adj v w ∧ c s(v, u) ≠ c s(v, w))).card := by
  let G0 := colorClassV G c 0
  have hsum := G0.sum_degrees_eq_twice_card_edges
  have hmod := sum_mod_two_eq_filter_card_mod_two (Finset.univ : Finset V) (fun v => G0.degree v)
  have heq_f : Finset.univ.filter (fun v => G0.degree v % 2 = 1) =
      Finset.univ.filter (fun v => G.degree v = 2 ∧
        ∃ u w : V, G.Adj v u ∧ G.Adj v w ∧ c s(v, u) ≠ c s(v, w)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact colorClass0_odd_iff_bichrom G heven c hc v
  rw [heq_f, hsum] at hmod
  have hcard0 : (Finset.univ.filter (fun v => G.degree v = 2 ∧
      ∃ u w : V, G.Adj v u ∧ G.Adj v w ∧ c s(v, u) ≠ c s(v, w))).card % 2 = 0 := by
    omega
  exact Nat.even_iff.mpr hcard0

end ParityTheorem

section NonTwinPivotReduction

private lemma nontwin_star_evenDeg24 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (heven : IsEvenDeg24 G)
    {u v1 v2 w1 w2 : V}
    (hu4 : G.degree u = 4)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (h12 : v1 ≠ v2)
    (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w1)
    (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w2)
    (hw1u : w1 ≠ u) (hv1w1 : G.Adj v1 w1)
    (hw2u : w2 ≠ u) (hv2w2 : G.Adj v2 w2)
    (hw12 : w1 ≠ w2) (hw1v2 : w1 ≠ v2) (hw2v1 : w2 ≠ v1) :
    IsEvenDeg24 (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
      ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
      ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩) := by
  let S1 : Set V := {y : V | y ≠ v2}
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let S12 : Set V1 := {x : V1 | x ≠ v1_1}
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let w1_12 : V12 := ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
  let w2_12 : V12 := ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩
  have hw12_12 : w1_12 ≠ w2_12 := fun h => hw12 (congrArg (fun a : V12 => a.1.1) h)
  let SH : Set V := {x | x ≠ v2 ∧ x ≠ v1}
  let H := G.induce SH
  let eqH : V12 ≃ {x : V // x ∈ SH} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, fun h => z.2 (Subtype.ext h)⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, fun h => z.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hG12_deg_eq : ∀ z : V12, G12.degree z + (if G.Adj z.1.1 v2 then 1 else 0) +
      (if G.Adj z.1.1 v1 then 1 else 0) = G.degree z.1.1 := by
    intro z
    have hiso := degree_map_equiv_p17 eqH G12 H (fun _ _ => Iff.rfl) z
    have hd := deg_induce_drop_p17 G SH (eqH z)
    have hfilt : Finset.univ.filter (fun y => y ∉ SH ∧ G.Adj (eqH z).1 y) =
        ({v2, v1} : Finset V).filter (fun y => G.Adj (eqH z).1 y) := by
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
    have hc_sum : (({v2, v1} : Finset V).filter (fun y => G.Adj (eqH z).1 y)).card =
        (if G.Adj z.1.1 v2 then 1 else 0) + (if G.Adj z.1.1 v1 then 1 else 0) := by
      change (({v2, v1} : Finset V).filter (fun y => G.Adj z.1.1 y)).card =
        (if G.Adj z.1.1 v2 then 1 else 0) + (if G.Adj z.1.1 v1 then 1 else 0)
      by_cases hadj2 : G.Adj z.1.1 v2 <;> by_cases hadj1 : G.Adj z.1.1 v1 <;>
        simp [Finset.filter_insert, Finset.filter_singleton, h12.symm, hadj2, hadj1]
    change H.degree (eqH z) + (Finset.univ.filter (fun y => y ∉ SH ∧ G.Adj (eqH z).1 y)).card =
      G.degree z.1.1 at hd
    rw [← hiso, hfilt, hc_sum, ← Nat.add_assoc] at hd
    exact hd
  intro x
  cases x with
  | none =>
    left
    exact starGraph_degree_none_eq_p17 G12 hw12_12
  | some z =>
    change (starGraph G12 w1_12 w2_12).degree (some z) = 2 ∨ (starGraph G12 w1_12 w2_12).degree (some z) = 4
    rw [starGraph_degree_some_eq_p17 G12 w1_12 w2_12 z]
    have hd := hG12_deg_eq z
    by_cases hzu : z.1.1 = u
    · have hz_ne1 : z ≠ w1_12 := fun h => hw1u (hzu.symm.trans (congrArg (fun a => a.1.1) h)).symm
      have hz_ne2 : z ≠ w2_12 := fun h => hw2u (hzu.symm.trans (congrArg (fun a => a.1.1) h)).symm
      rw [hzu, if_pos huv2, if_pos huv1] at hd
      rw [if_neg (not_or.mpr ⟨hz_ne1, hz_ne2⟩), Nat.add_zero]
      left; omega
    · by_cases hzw1 : z = w1_12
      · subst hzw1
        have hnv2 : ¬ G.Adj w1 v2 := fun h => (honly2 w1 h.symm).elim hw1u hw12
        change G12.degree w1_12 + (if G.Adj w1 v2 then 1 else 0) +
          (if G.Adj w1 v1 then 1 else 0) = G.degree w1 at hd
        rw [if_neg hnv2, if_pos hv1w1.symm] at hd
        rw [if_pos (Or.inl rfl)]
        have : G12.degree w1_12 + 1 = G.degree w1 := by omega
        rw [this]; exact heven w1
      · by_cases hzw2 : z = w2_12
        · subst hzw2
          have hnv1 : ¬ G.Adj w2 v1 := fun h => (honly1 w2 h.symm).elim hw2u hw12.symm
          change G12.degree w2_12 + (if G.Adj w2 v2 then 1 else 0) +
            (if G.Adj w2 v1 then 1 else 0) = G.degree w2 at hd
          rw [if_pos hv2w2.symm, if_neg hnv1] at hd
          rw [if_pos (Or.inr rfl)]
          have : G12.degree w2_12 + 1 = G.degree w2 := by omega
          rw [this]; exact heven w2
        · have hzw1' : z.1.1 ≠ w1 := fun h => hzw1 (Subtype.ext (Subtype.ext h))
          have hzw2' : z.1.1 ≠ w2 := fun h => hzw2 (Subtype.ext (Subtype.ext h))
          have hnv2 : ¬ G.Adj z.1.1 v2 := fun h => (honly2 z.1.1 h.symm).elim hzu hzw2'
          have hnv1 : ¬ G.Adj z.1.1 v1 := fun h => (honly1 z.1.1 h.symm).elim hzu hzw1'
          simp only [if_neg hnv2, if_neg hnv1, Nat.add_zero] at hd
          rw [if_neg (not_or.mpr ⟨hzw1, hzw2⟩), Nat.add_zero, hd]
          exact heven z.1.1

/-- Universal Non-Twin Pivot Extension (unconditional): ANY valid 2-LF `cstar` on
`H = starGraph (G \ {v1, v2}) w1 w2` extends to a valid 2-LF `c` on `G` preserving all
edges of `G \ {v1, v2}` and exact endpoint color invariants at `v1, v2, w1, w2`. -/
theorem evenDeg24_nontwin_pivot_extend_V {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v1 v2 w1 w2 : V}
    (hu4 : G.degree u = 4)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (h12 : v1 ≠ v2)
    (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w1)
    (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w2)
    (hw1u : w1 ≠ u) (hv1w1 : G.Adj v1 w1)
    (hw2u : w2 ≠ u) (hv2w2 : G.Adj v2 w2)
    (hw12 : w1 ≠ w2) (hw1v2 : w1 ≠ v2) (hw2v1 : w2 ≠ v1)
    (cstar : Sym2 (Option {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}) → Fin 2)
    (hcstar : IsLinearColoringV
      (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩) cstar) :
    let V1 := {y : V // y ≠ v2}
    let G1 := G.induce ({y : V | y ≠ v2} : Set V)
    let G12 := G1.induce ({x : V1 | x ≠ ⟨v1, h12⟩} : Set V1)
    let u12 : {x : V1 // x ≠ ⟨v1, h12⟩} := ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩
    let w1_12 : {x : V1 // x ≠ ⟨v1, h12⟩} := ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
    let w2_12 : {x : V1 // x ≠ ⟨v1, h12⟩} := ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩
    let c12 : Sym2 {x : V1 // x ≠ ⟨v1, h12⟩} → Fin 2 := fun e => cstar (Sym2.map some e)
    let c1 := cstar s(none, some w1_12)
    let c2 := cstar s(none, some w2_12)
    ∃ c : Sym2 V → Fin 2,
      IsLinearColoringV G c ∧
      (∀ x y : {x : V1 // x ≠ ⟨v1, h12⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      c s(v1, w1) = c1 ∧ c s(v2, w2) = c2 ∧
      (∀ a : Fin 2, c s(u, v1) = a ∧ c s(v1, w1) = a →
        (c1 = c2 ∧ a = c1) ∨ (c1 ≠ c2 ∧ a = c1 ∧ (colorClassV G12 c12 (opp2 c1)).degree u12 = 2)) ∧
      (∀ a : Fin 2, c s(u, v2) = a ∧ c s(v2, w2) = a →
        (c1 = c2 ∧ a = c2) ∨ (c1 ≠ c2 ∧ a = c2 ∧ (colorClassV G12 c12 (opp2 c2)).degree u12 = 2)) := by
  classical
  let S1 : Set V := {y : V | y ≠ v2}
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let w1_1 : V1 := ⟨w1, hw1v2⟩
  let w2_1 : V1 := ⟨w2, hv2w2.ne.symm⟩
  let S12 : Set V1 := {x : V1 | x ≠ v1_1}
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w1_12 : V12 := ⟨w1_1, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
  let w2_12 : V12 := ⟨w2_1, fun h => hw2v1 (congrArg Subtype.val h)⟩
  have hw12_12 : w1_12 ≠ w2_12 := fun h => hw12 (congrArg (fun a : V12 => a.1.1) h)
  let c12 : Sym2 V12 → Fin 2 := fun e => cstar (Sym2.map some e)
  have hc12 : IsLinearColoringV G12 c12 := isLinearColoringV_of_starGraph_p17 G12 w1_12 w2_12 cstar hcstar
  let c1 := cstar s(none, some w1_12)
  let c2 := cstar s(none, some w2_12)
  have hstar_deg := (isLinearColoringV_iff_degree (starGraph G12 w1_12 w2_12) cstar).mp hcstar
  have hw1_le : (colorClassV G12 c12 c1).degree w1_12 ≤ 1 :=
    colorClassV_starGraph_degree_le_sub_one G12 cstar c12 (fun _ => rfl) c1
      (Or.inl rfl) rfl (hstar_deg c1 |>.2 (some w1_12))
  have hw2_le : (colorClassV G12 c12 c2).degree w2_12 ≤ 1 :=
    colorClassV_starGraph_degree_le_sub_one G12 cstar c12 (fun _ => rfl) c2
      (Or.inr rfl) rfl (hstar_deg c2 |>.2 (some w2_12))
  have hdeg_u12 : G12.degree u12 = 2 := degree_induce2_eq_two G h12 huv1 huv2 hu4
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 ∨ z = w1_1 := fun z hz => by
    rcases honly1 z.1 hz with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
  have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
  have hG1_vw : G1.Adj v1_1 w1_1 := hv1w1
  have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
  have hw1_v1 : w1_1 ≠ v1_1 := fun h => hv1w1.ne (congrArg Subtype.val h).symm
  have hw2_v1 : w2_1 ≠ v1_1 := fun h => hw2v1 (congrArg Subtype.val h)
  have hnw2_v1 : ¬ G1.Adj v1_1 w2_1 := fun hadj =>
    (hG1_only1 w2_1 hadj).elim (fun h => hw2u (congrArg Subtype.val h)) (fun h => hw12 (congrArg Subtype.val h).symm)
  -- Helper: agree on G12 edges and color v1, v2 via two extendColoring steps
  let buildExt := fun (col1 : V1 → Fin 2) (col2 : V → Fin 2) =>
    extendColoring v2 (extendColoring v1_1 c12 col1) col2
  have hbuild_agree : ∀ col1 col2 (x y : V12),
      buildExt col1 col2 s(x.1.1, y.1.1) = c12 s(x, y) := by
    intro col1 col2 x y
    dsimp only [buildExt]
    rw [extendColoring_ne v2 x.1.1 y.1.1 _ col2 x.1.2 y.1.2]
    exact extendColoring_ne v1_1 x.1 y.1 c12 col1 x.2 y.2
  have hbuild_v1 : ∀ col1 col2 (z : V1) (_ : z ≠ v1_1),
      buildExt col1 col2 s(v1, z.1) = col1 z := by
    intro col1 col2 z _
    dsimp only [buildExt]
    rw [extendColoring_ne v2 v1 z.1 _ col2 h12 z.2]
    exact extendColoring_self_left v1_1 z c12 col1
  have hbuild_v2 : ∀ col1 col2 (z : V) (_ : z ≠ v2),
      buildExt col1 col2 s(v2, z) = col2 z := by
    intro col1 col2 z _
    dsimp only [buildExt]
    exact extendColoring_self_left v2 z _ col2
  by_cases hceq : c1 = c2
  · have hw2_c1 : (colorClassV G12 c12 c1).degree w2_12 ≤ 1 := hceq ▸ hw2_le
    have hnr_w12 : ¬ (colorClassV G12 c12 c1).Reachable w1_12 w2_12 :=
      not_reachable_of_starGraph_acyclic G12 hw12_12 cstar c12 (fun _ => rfl) c1
        (hstar_deg c1).1 rfl hceq.symm
    have hp_sum := colorClassV_degree_add G12 c12 u12 c1
    by_cases hu0 : (colorClassV G12 c12 c1).degree u12 = 0
    · let col1 : V1 → Fin 2 := fun _ => c1
      let col2 : V → Fin 2 := fun _ => c1
      let c := buildExt col1 col2
      have hc1 : IsLinearColoringV G1 (extendColoring v1_1 c12 col1) :=
        isLinearColoringV_extend_deg2_same G1 (fun h => hw1u (congrArg Subtype.val h).symm)
          hG1_vu hG1_vw hG1_only1 c12 hc12 c1 (by change (colorClassV G12 c12 c1).degree u12 ≤ 1; omega) hw1_le
          (not_reachable_of_degree_zero hu0 (fun h => hw1u (congrArg (fun a : V12 => a.1.1) h).symm))
      have hu_c1_le : (colorClassV G1 (extendColoring v1_1 c12 col1) c1).degree u1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 c1 hu1_v1
        change (colorClassV G1 _ c1).degree u1 =
          (colorClassV G12 c12 c1).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = c1 then 1 else 0) at heq
        rw [if_pos ⟨hG1_vu, rfl⟩, hu0] at heq; omega
      have hw2_1_le : (colorClassV G1 (extendColoring v1_1 c12 col1) c1).degree w2_1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 c1 hw2_v1
        change (colorClassV G1 _ c1).degree w2_1 =
          (colorClassV G12 c12 c1).degree w2_12 + (if G1.Adj v1_1 w2_1 ∧ col1 w2_1 = c1 then 1 else 0) at heq
        rw [if_neg (fun h => hnw2_v1 h.1), Nat.add_zero] at heq; rw [heq]; exact hw2_c1
      have hnr2 := not_reachable_extend_deg2_same_of_deg_zero G1 hu1_v1 hw1_v1 hw2_v1
        (fun h => hw1u (congrArg Subtype.val h).symm) (fun h => hw2u (congrArg Subtype.val h).symm)
        hG1_only1 c12 c1 hu0 hnr_w12
      refine ⟨c, isLinearColoringV_extend_deg2_same G hw2u.symm huv2.symm hv2w2 honly2
        (extendColoring v1_1 c12 col1) hc1 c1 hu_c1_le hw2_1_le hnr2, hbuild_agree col1 col2, ?_, ?_, ?_, ?_⟩
      · dsimp only [c]; rw [hbuild_v1 col1 col2 w1_1 hw1_v1]
      · dsimp only [c]; rw [hbuild_v2 col1 col2 w2 hv2w2.ne.symm]; exact hceq
      · intro a ⟨huv, _⟩
        dsimp only [c] at huv
        rw [Sym2.eq_swap, hbuild_v1 col1 col2 u1 hu1_v1] at huv
        exact Or.inl ⟨hceq, huv.symm⟩
      · intro a ⟨huv, _⟩
        dsimp only [c] at huv
        rw [Sym2.eq_swap, hbuild_v2 col1 col2 u huv2.ne] at huv
        exact Or.inl ⟨hceq, huv.symm.trans hceq⟩
    · by_cases hu2 : (colorClassV G12 c12 c1).degree u12 = 2
      · let b1 := opp2 c1
        have hub : (colorClassV G12 c12 b1).degree u12 = 0 := by dsimp only [b1]; omega
        let col1 : V1 → Fin 2 := fun z => if z = u1 then b1 else c1
        let col2 : V → Fin 2 := fun z => if z = u then b1 else c1
        let c := buildExt col1 col2
        have hc1 : IsLinearColoringV G1 (extendColoring v1_1 c12 col1) :=
          isLinearColoringV_extend_deg2_diff G1 (fun h => hw1u (congrArg Subtype.val h).symm)
            hG1_vu hG1_vw hG1_only1 c12 hc12 b1 c1 (opp2_ne c1)
            (by change (colorClassV G12 c12 b1).degree u12 ≤ 1; omega) hw1_le
        have hu_b1_le : (colorClassV G1 (extendColoring v1_1 c12 col1) b1).degree u1 ≤ 1 := by
          have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b1 hu1_v1
          change (colorClassV G1 _ b1).degree u1 =
            (colorClassV G12 c12 b1).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = b1 then 1 else 0) at heq
          rw [if_pos ⟨hG1_vu, by simp [col1]⟩, hub] at heq; omega
        have hw2_1_le : (colorClassV G1 (extendColoring v1_1 c12 col1) c1).degree w2_1 ≤ 1 := by
          have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 c1 hw2_v1
          change (colorClassV G1 _ c1).degree w2_1 =
            (colorClassV G12 c12 c1).degree w2_12 + (if G1.Adj v1_1 w2_1 ∧ col1 w2_1 = c1 then 1 else 0) at heq
          rw [if_neg (fun h => hnw2_v1 h.1), Nat.add_zero] at heq; rw [heq]; exact hw2_c1
        refine ⟨c, isLinearColoringV_extend_deg2_diff G hw2u.symm huv2.symm hv2w2 honly2
          (extendColoring v1_1 c12 col1) hc1 b1 c1 (opp2_ne c1) hu_b1_le hw2_1_le, hbuild_agree col1 col2, ?_, ?_, ?_, ?_⟩
        · dsimp only [c]; rw [hbuild_v1 col1 col2 w1_1 hw1_v1]; exact if_neg (fun h => hw1u (congrArg Subtype.val h))
        · dsimp only [c]; rw [hbuild_v2 col1 col2 w2 hv2w2.ne.symm]; dsimp only [col2]; rw [if_neg hw2u]; exact hceq
        · intro a ⟨huv, hvw⟩
          exfalso
          dsimp only [c] at huv hvw
          rw [Sym2.eq_swap, hbuild_v1 col1 col2 u1 hu1_v1] at huv
          rw [hbuild_v1 col1 col2 w1_1 hw1_v1] at hvw
          have hcolu : col1 u1 = b1 := if_pos rfl
          have hcolw : col1 w1_1 = c1 := if_neg (fun h => hw1u (congrArg Subtype.val h))
          rw [hcolu] at huv; rw [hcolw] at hvw
          exact opp2_ne c1 (huv.trans hvw.symm)
        · intro a ⟨huv, hvw⟩
          exfalso
          dsimp only [c] at huv hvw
          rw [Sym2.eq_swap, hbuild_v2 col1 col2 u huv2.ne] at huv
          rw [hbuild_v2 col1 col2 w2 hv2w2.ne.symm] at hvw
          have hcolu : col2 u = b1 := if_pos rfl
          have hcolw : col2 w2 = c1 := if_neg hw2u
          rw [hcolu] at huv; rw [hcolw] at hvw
          exact opp2_ne c1 (huv.trans hvw.symm)
      · have hu1_eq : (colorClassV G12 c12 c1).degree u12 = 1 := by omega
        by_cases hnr_u1 : ¬ (colorClassV G12 c12 c1).Reachable u12 w1_12
        · let col1 : V1 → Fin 2 := fun _ => c1
          let col2 : V → Fin 2 := fun z => if z = u then opp2 c1 else c1
          let c := buildExt col1 col2
          have hc1 : IsLinearColoringV G1 (extendColoring v1_1 c12 col1) :=
            isLinearColoringV_extend_deg2_same G1 (fun h => hw1u (congrArg Subtype.val h).symm)
              hG1_vu hG1_vw hG1_only1 c12 hc12 c1
              (by change (colorClassV G12 c12 c1).degree u12 ≤ 1; omega) hw1_le hnr_u1
          have hu1_c1_eq : (colorClassV G1 (extendColoring v1_1 c12 col1) c1).degree u1 = 2 := by
            have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 c1 hu1_v1
            change (colorClassV G1 _ c1).degree u1 =
              (colorClassV G12 c12 c1).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = c1 then 1 else 0) at heq
            rw [if_pos ⟨hG1_vu, rfl⟩, hu1_eq] at heq; exact heq
          have hG1_u1 : G1.degree u1 = 3 := by
            have hd := degree_induce_ne_add_one G huv2.symm
            change G1.degree u1 + 1 = G.degree u at hd; omega
          have hu1_opp_le : (colorClassV G1 (extendColoring v1_1 c12 col1) (opp2 c1)).degree u1 ≤ 1 := by
            have hs := colorClassV_degree_add G1 (extendColoring v1_1 c12 col1) u1 c1
            omega
          have hw2_1_le : (colorClassV G1 (extendColoring v1_1 c12 col1) c1).degree w2_1 ≤ 1 := by
            have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 c1 hw2_v1
            change (colorClassV G1 _ c1).degree w2_1 =
              (colorClassV G12 c12 c1).degree w2_12 + (if G1.Adj v1_1 w2_1 ∧ col1 w2_1 = c1 then 1 else 0) at heq
            rw [if_neg (fun h => hnw2_v1 h.1), Nat.add_zero] at heq; rw [heq]; exact hw2_c1
          refine ⟨c, isLinearColoringV_extend_deg2_diff G hw2u.symm huv2.symm hv2w2 honly2
            (extendColoring v1_1 c12 col1) hc1 (opp2 c1) c1 (opp2_ne c1) hu1_opp_le hw2_1_le,
            hbuild_agree col1 col2, ?_, ?_, ?_, ?_⟩
          · dsimp only [c]; rw [hbuild_v1 col1 col2 w1_1 hw1_v1]
          · dsimp only [c]; rw [hbuild_v2 col1 col2 w2 hv2w2.ne.symm]; dsimp only [col2]; rw [if_neg hw2u]; exact hceq
          · intro a ⟨huv, _⟩
            dsimp only [c] at huv
            rw [Sym2.eq_swap, hbuild_v1 col1 col2 u1 hu1_v1] at huv
            exact Or.inl ⟨hceq, huv.symm⟩
          · intro a ⟨huv, hvw⟩
            exfalso
            dsimp only [c] at huv hvw
            rw [Sym2.eq_swap, hbuild_v2 col1 col2 u huv2.ne] at huv
            rw [hbuild_v2 col1 col2 w2 hv2w2.ne.symm] at hvw
            have hcolu : col2 u = opp2 c1 := if_pos rfl
            have hcolw : col2 w2 = c1 := if_neg hw2u
            rw [hcolu] at huv; rw [hcolw] at hvw
            exact opp2_ne c1 (huv.trans hvw.symm)
        · push Not at hnr_u1
          have hnr_u2 : ¬ (colorClassV G12 c12 c1).Reachable u12 w2_12 := fun hr =>
            hnr_w12 (hnr_u1.symm.trans hr)
          let col1 : V1 → Fin 2 := fun z => if z = u1 then opp2 c1 else c1
          let col2 : V → Fin 2 := fun _ => c1
          let c := buildExt col1 col2
          have hc1 : IsLinearColoringV G1 (extendColoring v1_1 c12 col1) :=
            isLinearColoringV_extend_deg2_diff G1 (fun h => hw1u (congrArg Subtype.val h).symm)
              hG1_vu hG1_vw hG1_only1 c12 hc12 (opp2 c1) c1 (opp2_ne c1)
              (by change (colorClassV G12 c12 (opp2 c1)).degree u12 ≤ 1; omega) hw1_le
          have hu1_c1_eq : (colorClassV G1 (extendColoring v1_1 c12 col1) c1).degree u1 = 1 := by
            have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 c1 hu1_v1
            change (colorClassV G1 _ c1).degree u1 =
              (colorClassV G12 c12 c1).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = c1 then 1 else 0) at heq
            have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = c1) := fun ⟨_, h⟩ => by simp [col1] at h
            rw [if_neg hcf, hu1_eq, Nat.add_zero] at heq; exact heq
          have hw2_1_le : (colorClassV G1 (extendColoring v1_1 c12 col1) c1).degree w2_1 ≤ 1 := by
            have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 c1 hw2_v1
            change (colorClassV G1 _ c1).degree w2_1 =
              (colorClassV G12 c12 c1).degree w2_12 + (if G1.Adj v1_1 w2_1 ∧ col1 w2_1 = c1 then 1 else 0) at heq
            rw [if_neg (fun h => hnw2_v1 h.1), Nat.add_zero] at heq; rw [heq]; exact hw2_c1
          have hnr_ext : ¬ (colorClassV G1 (extendColoring v1_1 c12 col1) c1).Reachable u1 w2_1 :=
            not_reachable_extend_deg2_diff_a_of_not_reach G1 hu1_v1 hw2_v1
              (fun h => hw1u (congrArg Subtype.val h).symm) (fun h => hw12 (congrArg Subtype.val h))
              hG1_only1 c12 (opp2_ne c1) hnr_u2
          refine ⟨c, isLinearColoringV_extend_deg2_same G hw2u.symm huv2.symm hv2w2 honly2
            (extendColoring v1_1 c12 col1) hc1 c1
            (by change (colorClassV G1 (extendColoring v1_1 c12 col1) c1).degree u1 ≤ 1; omega)
            hw2_1_le hnr_ext, hbuild_agree col1 col2, ?_, ?_, ?_, ?_⟩
          · dsimp only [c]; rw [hbuild_v1 col1 col2 w1_1 hw1_v1]; exact if_neg (fun h => hw1u (congrArg Subtype.val h))
          · dsimp only [c]; rw [hbuild_v2 col1 col2 w2 hv2w2.ne.symm]; exact hceq
          · intro a ⟨huv, hvw⟩
            exfalso
            dsimp only [c] at huv hvw
            rw [Sym2.eq_swap, hbuild_v1 col1 col2 u1 hu1_v1] at huv
            rw [hbuild_v1 col1 col2 w1_1 hw1_v1] at hvw
            have hcolu : col1 u1 = opp2 c1 := if_pos rfl
            have hcolw : col1 w1_1 = c1 := if_neg (fun h => hw1u (congrArg Subtype.val h))
            rw [hcolu] at huv; rw [hcolw] at hvw
            exact opp2_ne c1 (huv.trans hvw.symm)
          · intro a ⟨huv, _⟩
            dsimp only [c] at huv
            rw [Sym2.eq_swap, hbuild_v2 col1 col2 u huv2.ne] at huv
            exact Or.inl ⟨hceq, huv.symm.trans hceq⟩
  · -- c1 ≠ c2
    have hopp21 : opp2 c2 = c1 := (fin2_ne_iff_eq_opp2.mp hceq).symm
    have hopp12 : opp2 c1 = c2 := (fin2_ne_iff_eq_opp2.mp (Ne.symm hceq)).symm
    have hu_sum := colorClassV_degree_add G12 c12 u12 c2
    by_cases huc2 : (colorClassV G12 c12 c2).degree u12 ≤ 1
    · let col1 : V1 → Fin 2 := fun z => if z = u1 then c2 else c1
      have hc1 : IsLinearColoringV G1 (extendColoring v1_1 c12 col1) :=
        isLinearColoringV_extend_deg2_diff G1 (fun h => hw1u (congrArg Subtype.val h).symm)
          hG1_vu hG1_vw hG1_only1 c12 hc12 c2 c1 (Ne.symm hceq) huc2 hw1_le
      have hu1_c2_eq : (colorClassV G1 (extendColoring v1_1 c12 col1) c2).degree u1 =
          (colorClassV G12 c12 c2).degree u12 + 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 c2 hu1_v1
        change (colorClassV G1 _ c2).degree u1 =
          (colorClassV G12 c12 c2).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = c2 then 1 else 0) at heq
        rw [if_pos ⟨hG1_vu, by simp [col1]⟩] at heq; exact heq
      have hG1_u1 : G1.degree u1 = 3 := by
        have hd := degree_induce_ne_add_one G huv2.symm
        change G1.degree u1 + 1 = G.degree u at hd; omega
      have hu1_sum := colorClassV_degree_add G1 (extendColoring v1_1 c12 col1) u1 c2
      have hw2_1_le : (colorClassV G1 (extendColoring v1_1 c12 col1) c2).degree w2_1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 c2 hw2_v1
        change (colorClassV G1 _ c2).degree w2_1 =
          (colorClassV G12 c12 c2).degree w2_12 + (if G1.Adj v1_1 w2_1 ∧ col1 w2_1 = c2 then 1 else 0) at heq
        rw [if_neg (fun h => hnw2_v1 h.1), Nat.add_zero] at heq; rw [heq]; exact hw2_le
      by_cases huc2_1 : (colorClassV G12 c12 c2).degree u12 = 1
      · let col2 : V → Fin 2 := fun z => if z = u then c1 else c2
        let c := buildExt col1 col2
        have hu1_c1_le : (colorClassV G1 (extendColoring v1_1 c12 col1) c1).degree u1 ≤ 1 := by
          rw [← hopp21]; omega
        refine ⟨c, isLinearColoringV_extend_deg2_diff G hw2u.symm huv2.symm hv2w2 honly2
          (extendColoring v1_1 c12 col1) hc1 c1 c2 hceq hu1_c1_le hw2_1_le, hbuild_agree col1 col2, ?_, ?_, ?_, ?_⟩
        · dsimp only [c]; rw [hbuild_v1 col1 col2 w1_1 hw1_v1]; exact if_neg (fun h => hw1u (congrArg Subtype.val h))
        · dsimp only [c]; rw [hbuild_v2 col1 col2 w2 hv2w2.ne.symm]; exact if_neg hw2u
        · intro a ⟨huv, hvw⟩
          exfalso
          dsimp only [c] at huv hvw
          rw [Sym2.eq_swap, hbuild_v1 col1 col2 u1 hu1_v1] at huv
          rw [hbuild_v1 col1 col2 w1_1 hw1_v1] at hvw
          have h1 : col1 u1 = c2 := if_pos rfl
          have h2 : col1 w1_1 = c1 := if_neg (fun h => hw1u (congrArg Subtype.val h))
          rw [h1] at huv; rw [h2] at hvw
          exact (Ne.symm hceq) (huv.trans hvw.symm)
        · intro a ⟨huv, hvw⟩
          exfalso
          dsimp only [c] at huv hvw
          rw [Sym2.eq_swap, hbuild_v2 col1 col2 u huv2.ne] at huv
          rw [hbuild_v2 col1 col2 w2 hv2w2.ne.symm] at hvw
          have h1 : col2 u = c1 := if_pos rfl
          have h2 : col2 w2 = c2 := if_neg hw2u
          rw [h1] at huv; rw [h2] at hvw
          exact hceq (huv.trans hvw.symm)
      · have huc2_0 : (colorClassV G12 c12 c2).degree u12 = 0 := by omega
        have hu_c1_2 : (colorClassV G12 c12 (opp2 c2)).degree u12 = 2 := by omega
        let col2 : V → Fin 2 := fun _ => c2
        let c := buildExt col1 col2
        have hnr2 := not_reachable_extend_deg2_diff_of_deg_zero G1 hu1_v1
          (fun h => hw1u (congrArg Subtype.val h).symm) (fun h => hw2u (congrArg Subtype.val h).symm)
          hw2_v1.symm hG1_only1 c12 hceq (by exact huc2_0)
        refine ⟨c, isLinearColoringV_extend_deg2_same G hw2u.symm huv2.symm hv2w2 honly2
          (extendColoring v1_1 c12 col1) hc1 c2
          (by change (colorClassV G1 (extendColoring v1_1 c12 col1) c2).degree u1 ≤ 1; omega)
          hw2_1_le hnr2, hbuild_agree col1 col2, ?_, ?_, ?_, ?_⟩
        · dsimp only [c]; rw [hbuild_v1 col1 col2 w1_1 hw1_v1]; exact if_neg (fun h => hw1u (congrArg Subtype.val h))
        · dsimp only [c]; rw [hbuild_v2 col1 col2 w2 hv2w2.ne.symm]
        · intro a ⟨huv, hvw⟩
          exfalso
          dsimp only [c] at huv hvw
          rw [Sym2.eq_swap, hbuild_v1 col1 col2 u1 hu1_v1] at huv
          rw [hbuild_v1 col1 col2 w1_1 hw1_v1] at hvw
          have h1 : col1 u1 = c2 := if_pos rfl
          have h2 : col1 w1_1 = c1 := if_neg (fun h => hw1u (congrArg Subtype.val h))
          rw [h1] at huv; rw [h2] at hvw
          exact (Ne.symm hceq) (huv.trans hvw.symm)
        · intro a ⟨huv, _⟩
          dsimp only [c] at huv
          rw [Sym2.eq_swap, hbuild_v2 col1 col2 u huv2.ne] at huv
          exact Or.inr ⟨hceq, huv.symm, hu_c1_2⟩
    · -- `(colorClassV G12 c12 c2).degree u12 = 2`, so `deg_c1(u12) = 0`, `deg_{opp2 c1}(u12) = 2`!
      have huc1_0 : (colorClassV G12 c12 c1).degree u12 = 0 := by rw [← hopp21]; omega
      have huc2_2 : (colorClassV G12 c12 (opp2 c1)).degree u12 = 2 := by rw [hopp12]; omega
      let col1 : V1 → Fin 2 := fun _ => c1
      let col2 : V → Fin 2 := fun z => if z = u then c1 else c2
      let c := buildExt col1 col2
      have hc1 : IsLinearColoringV G1 (extendColoring v1_1 c12 col1) :=
        isLinearColoringV_extend_deg2_same G1 (fun h => hw1u (congrArg Subtype.val h).symm)
          hG1_vu hG1_vw hG1_only1 c12 hc12 c1
          (by change (colorClassV G12 c12 c1).degree u12 ≤ 1; omega) hw1_le
          (not_reachable_of_degree_zero huc1_0 (fun h => hw1u (congrArg (fun a : V12 => a.1.1) h).symm))
      have hu1_c1_le : (colorClassV G1 (extendColoring v1_1 c12 col1) c1).degree u1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 c1 hu1_v1
        change (colorClassV G1 _ c1).degree u1 =
          (colorClassV G12 c12 c1).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = c1 then 1 else 0) at heq
        rw [if_pos ⟨hG1_vu, rfl⟩, huc1_0] at heq; omega
      have hw2_1_le : (colorClassV G1 (extendColoring v1_1 c12 col1) c2).degree w2_1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 c2 hw2_v1
        change (colorClassV G1 _ c2).degree w2_1 =
          (colorClassV G12 c12 c2).degree w2_12 + (if G1.Adj v1_1 w2_1 ∧ col1 w2_1 = c2 then 1 else 0) at heq
        rw [if_neg (fun h => hnw2_v1 h.1), Nat.add_zero] at heq; rw [heq]; exact hw2_le
      refine ⟨c, isLinearColoringV_extend_deg2_diff G hw2u.symm huv2.symm hv2w2 honly2
        (extendColoring v1_1 c12 col1) hc1 c1 c2 hceq hu1_c1_le hw2_1_le, hbuild_agree col1 col2, ?_, ?_, ?_, ?_⟩
      · dsimp only [c]; rw [hbuild_v1 col1 col2 w1_1 hw1_v1]
      · dsimp only [c]; rw [hbuild_v2 col1 col2 w2 hv2w2.ne.symm]; exact if_neg hw2u
      · intro a ⟨huv, _⟩
        dsimp only [c] at huv
        rw [Sym2.eq_swap, hbuild_v1 col1 col2 u1 hu1_v1] at huv
        exact Or.inr ⟨hceq, huv.symm, huc2_2⟩
      · intro a ⟨huv, hvw⟩
        exfalso
        dsimp only [c] at huv hvw
        rw [Sym2.eq_swap, hbuild_v2 col1 col2 u huv2.ne] at huv
        rw [hbuild_v2 col1 col2 w2 hv2w2.ne.symm] at hvw
        have h1 : col2 u = c1 := if_pos rfl
        have h2 : col2 w2 = c2 := if_neg hw2u
        rw [h1] at huv; rw [h2] at hvw
        exact hceq (huv.trans hvw.symm)

end NonTwinPivotReduction

section MinCounterexampleEliminations

private lemma two_step_extend_diff_diff_p17 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {p v1 v2 w1 w2 : V}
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
    {a1 b1 a2 b2 : Fin 2} (h1 : a1 ≠ b1) (h2 : a2 ≠ b2)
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
  exact two_step_extend_diff_diff hpv1 hpv2 h12 hw1p hv1w1 hw2p hv2w2 hw1v2 hw2v1 honly1 honly2
    c12 hc12 h1 h2 hp_a1 hw1_b1 hp_a2 hw2_b2

/-- In any `IsMinEvenDeg24CE G`, every `u ∈ V_4` with `≥ 2` degree-2 neighbors has
EXACTLY `2` degree-2 neighbors, and those two form a non-adjacent Twin-C4 with `u`. -/
theorem min_evenDeg24_all_pivots_twinC4 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) (u : Fin n) (hu4 : G.degree u = 4)
    (hge2 : 2 ≤ (Finset.univ.filter (fun v => G.Adj u v ∧ G.degree v = 2)).card) :
    (Finset.univ.filter (fun v => G.Adj u v ∧ G.degree v = 2)).card = 2 ∧
    ∃ v1 v2 w : Fin n,
      v1 ≠ v2 ∧ G.degree v1 = 2 ∧ G.degree v2 = 2 ∧ G.degree w = 4 ∧
      u ≠ w ∧ ¬ G.Adj u w ∧
      G.Adj u v1 ∧ G.Adj w v1 ∧ G.Adj u v2 ∧ G.Adj w v2 := by
  let P2 : Finset (Fin n) := Finset.univ.filter (fun v => G.Adj u v ∧ G.degree v = 2)
  have hP2_le2 : P2.card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ P2.card := by omega
    obtain ⟨v1, hv1P, hcard_er⟩ : ∃ v1 ∈ P2, 2 ≤ (P2.erase v1).card := by
      obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by omega : 0 < P2.card)
      refine ⟨v1, hv1, ?_⟩
      rw [Finset.card_erase_of_mem hv1]
      omega
    obtain ⟨v2, hv2E, v3, hv3E, h23⟩ := Finset.one_lt_card.mp (by omega : 1 < (P2.erase v1).card)
    obtain ⟨h12_ne, hv2P⟩ := Finset.mem_erase.mp hv2E
    obtain ⟨h13_ne, hv3P⟩ := Finset.mem_erase.mp hv3E
    have h12 : v1 ≠ v2 := h12_ne.symm
    have h13 : v1 ≠ v3 := h13_ne.symm
    obtain ⟨_, huv1, hv1_deg⟩ := Finset.mem_filter.mp hv1P
    obtain ⟨_, huv2, hv2_deg⟩ := Finset.mem_filter.mp hv2P
    obtain ⟨_, huv3, hv3_deg⟩ := Finset.mem_filter.mp hv3P
    have hex_w : ∀ {vi : Fin n}, G.Adj u vi → G.degree vi = 2 →
        ∃ wi : Fin n, wi ≠ u ∧ G.Adj vi wi ∧ ∀ z, G.Adj vi z → z = u ∨ z = wi := by
      intro vi huvi hvi2
      obtain ⟨a, b, hab, ha, hb, ho⟩ := exists_pair_of_degree_eq_two G hvi2
      rcases (ho u).mp huvi.symm with rfl | rfl
      · exact ⟨b, hab.symm, hb, fun z hz => (ho z).mp hz⟩
      · exact ⟨a, hab, ha, fun z hz => ((ho z).mp hz).symm⟩
    obtain ⟨w1, hw1u, hv1w1, honly1⟩ := hex_w huv1 hv1_deg
    obtain ⟨w2, hw2u, hv2w2, honly2⟩ := hex_w huv2 hv2_deg
    obtain ⟨w3, hw3u, hv3w3, honly3⟩ := hex_w huv3 hv3_deg
    obtain ⟨rfl, hnuw1, hw1_deg4⟩ := min_evenDeg24_pivot_twinC4 G hmin hu4 hv1_deg hv2_deg
      huv1 huv2 h12 hw1u hv1w1 hw2u hv2w2
    obtain ⟨hw13, _, _⟩ := min_evenDeg24_pivot_twinC4 G hmin hu4 hv1_deg hv3_deg
      huv1 huv3 h13 hw1u hv1w1 hw3u hv3w3
    subst hw13
    -- Delete v1, v2, v3 and add edge (u, w1) on 3-step induced graph -> contradicts ¬ HasTwoLF G!
    let S1 : Set (Fin n) := {y : Fin n | y ≠ v2}
    let V1 := {y : Fin n // y ∈ S1}
    let G1 := G.induce S1
    let v1_1 : V1 := ⟨v1, h12⟩
    let u1 : V1 := ⟨u, huv2.ne⟩
    let w1_1 : V1 := ⟨w1, hv2w2.ne.symm⟩
    let v3_1 : V1 := ⟨v3, h23.symm⟩
    let S12 : Set V1 := {x : V1 | x ≠ v1_1}
    let V12 := {x : V1 // x ∈ S12}
    let G12 := G1.induce S12
    let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
    let w1_12 : V12 := ⟨w1_1, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
    let v3_12 : V12 := ⟨v3_1, fun h => h13 (congrArg Subtype.val h).symm⟩
    let S123 : Set V12 := {x : V12 | x ≠ v3_12}
    let V123 := {x : V12 // x ∈ S123}
    let G123 := G12.induce S123
    have h12_uv3 : G12.Adj v3_12 u12 := huv3.symm
    have h12_wv3 : G12.Adj v3_12 w1_12 := hv3w3
    let u123 : V123 := ⟨u12, h12_uv3.ne.symm⟩
    let w123 : V123 := ⟨w1_12, h12_wv3.ne.symm⟩
    have huw123 : u123 ≠ w123 := fun h => hw1u (congrArg (fun a : V123 => a.1.1.1) h).symm
    have hnuw123 : ¬ G123.Adj u123 w123 := fun h => hnuw1 h
    let G123p : SimpleGraph V123 :=
      { Adj := fun x y => G123.Adj x y ∨ (x = u123 ∧ y = w123) ∨ (x = w123 ∧ y = u123)
        symm := ⟨fun x y h => h.elim (fun h => Or.inl h.symm)
          (fun h => Or.inr (h.elim (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩) (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩)))⟩
        loopless := ⟨fun x h => h.elim (G123.loopless.irrefl x)
          (fun h => h.elim (fun ⟨hx, hy⟩ => huw123 (hx.symm.trans hy)) (fun ⟨hx, hy⟩ => huw123 (hy.symm.trans hx)))⟩ }
    let : DecidableRel G123p.Adj := fun x y => inferInstanceAs (Decidable (_ ∨ _ ∨ _))
    have hcard_lt : Fintype.card V123 < n := by
      have h3 : Fintype.card V123 + 1 = Fintype.card V12 := card_induce_ne_add_one v3_12
      have h2 : Fintype.card V12 + 2 = Fintype.card (Fin n) := card_induce2_add_two h12
      rw [Fintype.card_fin] at h2
      omega
    have hdeg123 : IsDegenerateV G123 2 :=
      isDegenerateV_induce G12 (isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12) S123
    have hG12_deg_u : G12.degree u12 = 2 := degree_induce2_eq_two G h12 huv1 huv2 hu4
    have hG12_deg_w : G12.degree w1_12 = 2 := degree_induce2_eq_two G h12 hv1w1.symm hv2w2.symm hw1_deg4
    have hG123_deg_u : G123.degree u123 = 1 := by
      have h3 := degree_induce_ne_add_one G12 h12_uv3
      change G123.degree u123 + 1 = G12.degree u12 at h3
      omega
    have hG123_deg_w : G123.degree w123 = 1 := by
      have h3 := degree_induce_ne_add_one G12 h12_wv3
      change G123.degree w123 + 1 = G12.degree w1_12 at h3
      omega
    have hp_deg_eq : ∀ z : V123,
        G123p.degree z = G123.degree z + (if z = u123 ∨ z = w123 then 1 else 0) := by
      intro z
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      by_cases hzu : z = u123
      · subst hzu
        have hm : w123 ∉ G123.neighborFinset u123 := fun hm =>
          hnuw123 ((mem_neighborFinset G123 u123 w123).mp hm)
        have heq : G123p.neighborFinset u123 = insert w123 (G123.neighborFinset u123) := by
          ext x
          rw [mem_neighborFinset, Finset.mem_insert, mem_neighborFinset]
          constructor
          · rintro (h | ⟨_, rfl⟩ | ⟨h, _⟩)
            · exact Or.inr h
            · exact Or.inl rfl
            · exact False.elim (huw123 h)
          · rintro (rfl | hx)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inl hx
        rw [heq, Finset.card_insert_of_notMem hm, if_pos (Or.inl rfl)]
      · by_cases hzw : z = w123
        · subst hzw
          have hm : u123 ∉ G123.neighborFinset w123 := fun hm =>
            hnuw123 ((mem_neighborFinset G123 w123 u123).mp hm).symm
          have heq : G123p.neighborFinset w123 = insert u123 (G123.neighborFinset w123) := by
            ext x
            rw [mem_neighborFinset, Finset.mem_insert, mem_neighborFinset]
            constructor
            · rintro (h | ⟨h, _⟩ | ⟨_, rfl⟩)
              · exact Or.inr h
              · exact False.elim (huw123 h.symm)
              · exact Or.inl rfl
            · rintro (rfl | hx)
              · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
              · exact Or.inl hx
          rw [heq, Finset.card_insert_of_notMem hm, if_pos (Or.inr rfl)]
        · have heq : G123p.neighborFinset z = G123.neighborFinset z := by
            ext x
            rw [mem_neighborFinset, mem_neighborFinset]
            exact ⟨fun h => h.elim id (fun h => h.elim (fun ⟨hx, _⟩ => False.elim (hzu hx))
              (fun ⟨hx, _⟩ => False.elim (hzw hx))), Or.inl⟩
          rw [heq, if_neg (not_or.mpr ⟨hzu, hzw⟩), Nat.add_zero]
    have hdegp : IsDegenerateV G123p 2 := by
      intro s hs
      by_cases hu_mem : u123 ∈ s
      · refine ⟨u123, hu_mem, ?_⟩
        have hle : (s.filter (G123p.Adj u123)).card ≤ (G123p.neighborFinset u123).card := by
          refine Finset.card_le_card fun x hx => ?_
          exact (mem_neighborFinset G123p u123 x).mpr (Finset.mem_filter.mp hx).2
        rw [SimpleGraph.card_neighborFinset_eq_degree, hp_deg_eq u123, if_pos (Or.inl rfl), hG123_deg_u] at hle
        exact hle
      · by_cases hw_mem : w123 ∈ s
        · refine ⟨w123, hw_mem, ?_⟩
          have hsub : s.filter (G123p.Adj w123) ⊆ G123.neighborFinset w123 := by
            intro x hx
            rw [Finset.mem_filter] at hx
            rw [mem_neighborFinset]
            rcases hx.2 with h | ⟨h, _⟩ | ⟨_, rfl⟩
            · exact h
            · exact False.elim (huw123 h.symm)
            · exact False.elim (hu_mem hx.1)
          have hle := Finset.card_le_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree, hG123_deg_w] at hle
          omega
        · obtain ⟨x, hx, hcard⟩ := hdeg123 s hs
          refine ⟨x, hx, ?_⟩
          have heq : s.filter (G123p.Adj x) = s.filter (G123.Adj x) := by
            ext y
            rw [Finset.mem_filter, Finset.mem_filter]
            refine and_congr_right fun hy => ⟨fun hadj => ?_, Or.inl⟩
            rcases hadj with h | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact h
            · exact False.elim (hu_mem hx)
            · exact False.elim (hw_mem hx)
          rw [heq]; exact hcard
    have hevenp : IsEvenDeg24 G123p := by
      intro z
      rw [hp_deg_eq z]
      by_cases hzu : z = u123
      · subst hzu; rw [hG123_deg_u, if_pos (Or.inl rfl)]; left; rfl
      · by_cases hzw : z = w123
        · subst hzw; rw [hG123_deg_w, if_pos (Or.inr rfl)]; left; rfl
        · rw [if_neg (not_or.mpr ⟨hzu, hzw⟩), Nat.add_zero]
          have h123_eq := deg_induce_drop_p17 G12 S123 z
          have hv3_nz : ¬ G12.Adj z.1 v3_12 := fun hadj => by
            rcases (honly3 z.1.1.1 hadj.symm) with h | h
            · exact hzu (Subtype.ext (Subtype.ext (Subtype.ext h)))
            · exact hzw (Subtype.ext (Subtype.ext (Subtype.ext h)))
          have hf_empty : Finset.univ.filter (fun y => y ∉ S123 ∧ G12.Adj z.1 y) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            rintro y _ ⟨hy, hadj⟩
            have : y = v3_12 := by by_contra hne; exact hy hne
            subst this; exact hv3_nz hadj
          rw [hf_empty, Finset.card_empty, Nat.add_zero] at h123_eq
          have hz_nv2 : ¬ G.Adj z.1.1.1 v2 := fun hadj =>
            (honly2 z.1.1.1 hadj.symm).elim (fun h => hzu (Subtype.ext (Subtype.ext (Subtype.ext h))))
              (fun h => hzw (Subtype.ext (Subtype.ext (Subtype.ext h))))
          have hz_nv1 : ¬ G.Adj z.1.1.1 v1 := fun hadj =>
            (honly1 z.1.1.1 hadj.symm).elim (fun h => hzu (Subtype.ext (Subtype.ext (Subtype.ext h))))
              (fun h => hzw (Subtype.ext (Subtype.ext (Subtype.ext h))))
          have hG12_deg : G12.degree z.1 = G.degree z.1.1.1 := by
            have hd1 := deg_induce_drop_p17 G S1 z.1.1
            have hf1 : Finset.univ.filter (fun y => y ∉ S1 ∧ G.Adj z.1.1.1 y) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              rintro y _ ⟨hy, hadj⟩
              have : y = v2 := by by_contra hne; exact hy hne
              subst this; exact hz_nv2 hadj
            rw [hf1, Finset.card_empty, Nat.add_zero] at hd1
            have hd2 := deg_induce_drop_p17 G1 S12 z.1
            have hf2 : Finset.univ.filter (fun y => y ∉ S12 ∧ G1.Adj z.1.1 y) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              rintro y _ ⟨hy, hadj⟩
              have : y = v1_1 := by by_contra hne; exact hy hne
              subst this; exact hz_nv1 hadj
            rw [hf2, Finset.card_empty, Nat.add_zero] at hd2
            exact hd2.trans hd1
          rw [h123_eq, hG12_deg]
          exact hmin.2.1 z.1.1.1
    obtain ⟨cp, hcp⟩ := hasTwoLF_of_min_sub_p17 hmin G123p hcard_lt hdegp hevenp
    let a := cp s(u123, w123)
    have hp_lin := (isLinearColoringV_iff_degree G123p cp).mp hcp
    let c123 : Sym2 V123 → Fin 2 := cp
    have hle123 : G123 ≤ G123p := fun _ _ h => Or.inl h
    have hcle123 : ∀ i : Fin 2, colorClassV G123 c123 i ≤ colorClassV G123p cp i := fun i _ _ h => by
      rw [colorClassV_adj] at h ⊢
      exact ⟨hle123 h.1, h.2⟩
    have hc123 : IsLinearColoringV G123 c123 := by
      rw [isLinearColoringV_iff_degree]
      intro i
      let fHom : colorClassV G123 c123 i →g colorClassV G123p cp i :=
        { toFun := id
          map_rel' := @fun _ _ h => hcle123 i h }
      refine ⟨isAcyclic_of_inj_hom_p17 fHom Function.injective_id (hp_lin i).1, fun z => ?_⟩
      exact (degree_le_of_le (hcle123 i) z).trans ((hp_lin i).2 z)
    -- Removing (u123, w123) leaves u123 and w123 non-reachable in color `a`
    have hnr_a : ¬ (colorClassV G123 c123 a).Reachable u123 w123 := by
      refine not_reachable_of_sub_adj_acyclic (H := colorClassV G123 c123 a) (G := colorClassV G123p cp a)
        (hcle123 a) (hp_lin a).1 ((colorClassV_adj G123p cp a u123 w123).mpr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩) ?_
      intro h
      rw [colorClassV_adj] at h
      exact hnuw123 h.1
    -- Note in `G123p`, edge `(u123, w123)` has color `a`, and `G123` lost that edge!
    have hu_a_le1 : (colorClassV G123 c123 a).degree u123 ≤ 1 := by
      have hadj_a : (colorClassV G123p cp a).Adj u123 w123 :=
        (colorClassV_adj G123p cp a u123 w123).mpr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
      have heq_sub : (colorClassV G123 c123 a).degree u123 + 1 ≤ (colorClassV G123p cp a).degree u123 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : insert w123 ((colorClassV G123 c123 a).neighborFinset u123) ⊆
            (colorClassV G123p cp a).neighborFinset u123 := by
          intro x hx
          rw [Finset.mem_insert, mem_neighborFinset] at hx
          rw [mem_neighborFinset]
          rcases hx with rfl | hx
          · exact hadj_a
          · exact hcle123 a hx
        have hnw : w123 ∉ (colorClassV G123 c123 a).neighborFinset u123 := fun h => by
          rw [mem_neighborFinset, colorClassV_adj] at h
          exact hnuw123 h.1
        rw [← Finset.card_insert_of_notMem hnw]
        exact Finset.card_le_card hsub
      have := (hp_lin a).2 u123
      omega
    have hw_a_le1 : (colorClassV G123 c123 a).degree w123 ≤ 1 := by
      have hadj_a : (colorClassV G123p cp a).Adj w123 u123 :=
        (colorClassV_adj G123p cp a w123 u123).mpr ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), by rw [Sym2.eq_swap]⟩
      have heq_sub : (colorClassV G123 c123 a).degree w123 + 1 ≤ (colorClassV G123p cp a).degree w123 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : insert u123 ((colorClassV G123 c123 a).neighborFinset w123) ⊆
            (colorClassV G123p cp a).neighborFinset w123 := by
          intro x hx
          rw [Finset.mem_insert, mem_neighborFinset] at hx
          rw [mem_neighborFinset]
          rcases hx with rfl | hx
          · exact hadj_a
          · exact hcle123 a hx
        have hnu : u123 ∉ (colorClassV G123 c123 a).neighborFinset w123 := fun h => by
          rw [mem_neighborFinset, colorClassV_adj] at h
          exact hnuw123 h.1.symm
        rw [← Finset.card_insert_of_notMem hnu]
        exact Finset.card_le_card hsub
      have := (hp_lin a).2 w123
      omega
    have h12_only3 : ∀ z : V12, G12.Adj v3_12 z → z = u12 ∨ z = w1_12 := fun z hz => by
      rcases honly3 z.1.1 hz with h | h <;> [exact Or.inl (Subtype.ext (Subtype.ext h)); exact Or.inr (Subtype.ext (Subtype.ext h))]
    have huw12 : u12 ≠ w1_12 := fun h => hw1u (congrArg (fun x : V12 => x.1.1) h).symm
    let b := opp2 a
    have hab : a ≠ b := (opp2_ne a).symm
    have hs_u : (colorClassV G123 c123 a).degree u123 + (colorClassV G123 c123 b).degree u123 = 1 := by
      simpa [b, hG123_deg_u] using colorClassV_degree_add G123 c123 u123 a
    have hs_w : (colorClassV G123 c123 a).degree w123 + (colorClassV G123 c123 b).degree w123 = 1 := by
      simpa [b, hG123_deg_w] using colorClassV_degree_add G123 c123 w123 a
    -- Pick a valid coloring `c12` on `G12` making `u12` and `w1_12` each have `(color a <= 1, color b <= 1)` or zero-reach!
    -- Even better: extend `v3_12` with `(u12 -> a, w1_12 -> a)`! Wait: `¬ Reachable u123 w123` in `a` gives `c12` valid on `G12` with `u12` and `w1_12` gaining `a`, AND if we instead extend with `(a, b)` when `deg_a(u123)=1` or `deg_a(w123)=1`, OR check both cases:
    -- Let `hu0 : deg_a(u123) = 0 ∨ deg_a(u123) = 1` and `hw0 : deg_a(w123) = 0 ∨ deg_a(w123) = 1`.
    -- Actually in EVERY case, extend `v3_12` with `col3 := (u12 => b, w1_12 => b)`? No, `deg_b` might already be `1`!
    -- Case 1: `deg_a(u123) = 1` and `deg_a(w123) = 1` (`deg_b = 0` at both `u123, w123`!):
    --   `v3 := (b, b)` (`deg_b` becomes 1), `v1 := (a, b)` (`v1` bichrom), `v2 := (b, a)` (`v2` bichrom) -> `two_step_extend_diff_diff_p17`!
    -- Case 2: `deg_a(u123) = 1` and `deg_a(w123) = 0` (`deg_b(u123) = 0, deg_b(w123) = 1`!):
    --   `v3 := (b, a)` (`(u,v3)=b, (w,v3)=a`, bichrom `v3` -> `u12` becomes `(1a, 1b)`, `w1_12` becomes `(1a, 1b)`!),
    --   then `v1 := (a, b)`, `v2 := (b, a)` (`two_step_extend_diff_diff_p17` with `a1=a, b1=b, a2=b, b2=a`!)!
    -- Case 3: `deg_a(u123) = 0` and `deg_a(w123) = 1` (symmetric: `v3 := (a, b)`, `u12, w1_12` become `(1a, 1b)`!):
    -- Case 4: `deg_a(u123) = 0` and `deg_a(w123) = 0` (`deg_b = 1` at BOTH `u123, w123`):
    --   `v3 := (a, a)` (both `deg_a = 0`, acyclic!), so `u12, w1_12` become `(1a, 1b)`, then `v1 := (a, b), v2 := (b, a)`!
    -- WOW! ALL 4 CASES LAND IN `(deg_a(u12) = 1, deg_b(u12) = 1, deg_a(w1_12) = 1, deg_b(w1_12) = 1)`!!
    have hcontra_12 : ∃ c12 : Sym2 V12 → Fin 2, IsLinearColoringV G12 c12 ∧
        (colorClassV G12 c12 a).degree u12 ≤ 1 ∧ (colorClassV G12 c12 b).degree u12 ≤ 1 ∧
        (colorClassV G12 c12 a).degree w1_12 ≤ 1 ∧ (colorClassV G12 c12 b).degree w1_12 ≤ 1 := by
      by_cases hua1 : (colorClassV G123 c123 a).degree u123 = 1 <;>
        by_cases hwa1 : (colorClassV G123 c123 a).degree w123 = 1
      · have hub0 : (colorClassV G123 c123 b).degree u123 = 0 := by omega
        have hwb0 : (colorClassV G123 c123 b).degree w123 = 0 := by omega
        let c12 := extendColoring v3_12 c123 (fun _ => b)
        refine ⟨c12, isLinearColoringV_extend_deg2_same G12 huw12 h12_uv3 h12_wv3 h12_only3 c123 hc123 b
          (by change (colorClassV G123 c123 b).degree u123 ≤ 1; omega)
          (by change (colorClassV G123 c123 b).degree w123 ≤ 1; omega)
          (not_reachable_of_degree_zero hub0 huw123), ?_, ?_, ?_, ?_⟩
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 (fun _ => b) a h12_uv3.ne.symm
          change (colorClassV G12 c12 a).degree u12 =
            (colorClassV G123 c123 a).degree u123 + (if G12.Adj v3_12 u12 ∧ b = a then 1 else 0) at heq
          rw [if_neg (fun h => hab h.2.symm), Nat.add_zero] at heq; omega
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 (fun _ => b) b h12_uv3.ne.symm
          change (colorClassV G12 c12 b).degree u12 =
            (colorClassV G123 c123 b).degree u123 + (if G12.Adj v3_12 u12 ∧ b = b then 1 else 0) at heq
          rw [if_pos ⟨h12_uv3, rfl⟩] at heq; omega
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 (fun _ => b) a h12_wv3.ne.symm
          change (colorClassV G12 c12 a).degree w1_12 =
            (colorClassV G123 c123 a).degree w123 + (if G12.Adj v3_12 w1_12 ∧ b = a then 1 else 0) at heq
          rw [if_neg (fun h => hab h.2.symm), Nat.add_zero] at heq; omega
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 (fun _ => b) b h12_wv3.ne.symm
          change (colorClassV G12 c12 b).degree w1_12 =
            (colorClassV G123 c123 b).degree w123 + (if G12.Adj v3_12 w1_12 ∧ b = b then 1 else 0) at heq
          rw [if_pos ⟨h12_wv3, rfl⟩] at heq; omega
      · have hw0 : (colorClassV G123 c123 a).degree w123 = 0 := by omega
        have hub0 : (colorClassV G123 c123 b).degree u123 = 0 := by omega
        let col3 : V12 → Fin 2 := fun z => if z = u12 then b else a
        let c12 := extendColoring v3_12 c123 col3
        refine ⟨c12, isLinearColoringV_extend_deg2_diff G12 huw12 h12_uv3 h12_wv3 h12_only3 c123 hc123 b a hab.symm
          (by change (colorClassV G123 c123 b).degree u123 ≤ 1; omega)
          (by change (colorClassV G123 c123 a).degree w123 ≤ 1; omega), ?_, ?_, ?_, ?_⟩
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 col3 a h12_uv3.ne.symm
          change (colorClassV G12 c12 a).degree u12 =
            (colorClassV G123 c123 a).degree u123 + (if G12.Adj v3_12 u12 ∧ col3 u12 = a then 1 else 0) at heq
          have hcf : ¬ (G12.Adj v3_12 u12 ∧ col3 u12 = a) := fun h => by simp [col3] at h; exact hab h.2.symm
          rw [if_neg hcf, Nat.add_zero] at heq; omega
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 col3 b h12_uv3.ne.symm
          change (colorClassV G12 c12 b).degree u12 =
            (colorClassV G123 c123 b).degree u123 + (if G12.Adj v3_12 u12 ∧ col3 u12 = b then 1 else 0) at heq
          rw [if_pos ⟨h12_uv3, if_pos rfl⟩] at heq; omega
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 col3 a h12_wv3.ne.symm
          change (colorClassV G12 c12 a).degree w1_12 =
            (colorClassV G123 c123 a).degree w123 + (if G12.Adj v3_12 w1_12 ∧ col3 w1_12 = a then 1 else 0) at heq
          rw [if_pos ⟨h12_wv3, if_neg huw12.symm⟩] at heq; omega
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 col3 b h12_wv3.ne.symm
          change (colorClassV G12 c12 b).degree w1_12 =
            (colorClassV G123 c123 b).degree w123 + (if G12.Adj v3_12 w1_12 ∧ col3 w1_12 = b then 1 else 0) at heq
          have hcf : ¬ (G12.Adj v3_12 w1_12 ∧ col3 w1_12 = b) := fun h => by
            simp [col3, huw12.symm] at h; exact hab h.2
          rw [if_neg hcf, Nat.add_zero] at heq; have := (hp_lin b).2 w123; omega
      · have hu0 : (colorClassV G123 c123 a).degree u123 = 0 := by omega
        have hwb0 : (colorClassV G123 c123 b).degree w123 = 0 := by omega
        let col3 : V12 → Fin 2 := fun z => if z = u12 then a else b
        let c12 := extendColoring v3_12 c123 col3
        refine ⟨c12, isLinearColoringV_extend_deg2_diff G12 huw12 h12_uv3 h12_wv3 h12_only3 c123 hc123 a b hab
          (by change (colorClassV G123 c123 a).degree u123 ≤ 1; omega)
          (by change (colorClassV G123 c123 b).degree w123 ≤ 1; omega), ?_, ?_, ?_, ?_⟩
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 col3 a h12_uv3.ne.symm
          change (colorClassV G12 c12 a).degree u12 =
            (colorClassV G123 c123 a).degree u123 + (if G12.Adj v3_12 u12 ∧ col3 u12 = a then 1 else 0) at heq
          rw [if_pos ⟨h12_uv3, if_pos rfl⟩] at heq; omega
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 col3 b h12_uv3.ne.symm
          change (colorClassV G12 c12 b).degree u12 =
            (colorClassV G123 c123 b).degree u123 + (if G12.Adj v3_12 u12 ∧ col3 u12 = b then 1 else 0) at heq
          have hcf : ¬ (G12.Adj v3_12 u12 ∧ col3 u12 = b) := fun h => by simp [col3] at h; exact hab h.2
          rw [if_neg hcf, Nat.add_zero] at heq; have := (hp_lin b).2 u123; omega
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 col3 a h12_wv3.ne.symm
          change (colorClassV G12 c12 a).degree w1_12 =
            (colorClassV G123 c123 a).degree w123 + (if G12.Adj v3_12 w1_12 ∧ col3 w1_12 = a then 1 else 0) at heq
          have hcf : ¬ (G12.Adj v3_12 w1_12 ∧ col3 w1_12 = a) := fun h => by
            simp [col3, huw12.symm] at h; exact hab h.2.symm
          rw [if_neg hcf, Nat.add_zero] at heq; omega
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 col3 b h12_wv3.ne.symm
          change (colorClassV G12 c12 b).degree w1_12 =
            (colorClassV G123 c123 b).degree w123 + (if G12.Adj v3_12 w1_12 ∧ col3 w1_12 = b then 1 else 0) at heq
          rw [if_pos ⟨h12_wv3, if_neg huw12.symm⟩] at heq; omega
      · have hu0 : (colorClassV G123 c123 a).degree u123 = 0 := by omega
        have hw0 : (colorClassV G123 c123 a).degree w123 = 0 := by omega
        let c12 := extendColoring v3_12 c123 (fun _ => a)
        refine ⟨c12, isLinearColoringV_extend_deg2_same G12 huw12 h12_uv3 h12_wv3 h12_only3 c123 hc123 a
          (by change (colorClassV G123 c123 a).degree u123 ≤ 1; omega)
          (by change (colorClassV G123 c123 a).degree w123 ≤ 1; omega)
          (not_reachable_of_degree_zero hu0 huw123), ?_, ?_, ?_, ?_⟩
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 (fun _ => a) a h12_uv3.ne.symm
          change (colorClassV G12 c12 a).degree u12 =
            (colorClassV G123 c123 a).degree u123 + (if G12.Adj v3_12 u12 ∧ a = a then 1 else 0) at heq
          rw [if_pos ⟨h12_uv3, rfl⟩] at heq; omega
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 (fun _ => a) b h12_uv3.ne.symm
          change (colorClassV G12 c12 b).degree u12 =
            (colorClassV G123 c123 b).degree u123 + (if G12.Adj v3_12 u12 ∧ a = b then 1 else 0) at heq
          rw [if_neg (fun h => hab h.2), Nat.add_zero] at heq; have := (hp_lin b).2 u123; omega
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 (fun _ => a) a h12_wv3.ne.symm
          change (colorClassV G12 c12 a).degree w1_12 =
            (colorClassV G123 c123 a).degree w123 + (if G12.Adj v3_12 w1_12 ∧ a = a then 1 else 0) at heq
          rw [if_pos ⟨h12_wv3, rfl⟩] at heq; omega
        · have heq := degree_colorClassV_extendColoring_ne G12 v3_12 c123 (fun _ => a) b h12_wv3.ne.symm
          change (colorClassV G12 c12 b).degree w1_12 =
            (colorClassV G123 c123 b).degree w123 + (if G12.Adj v3_12 w1_12 ∧ a = b then 1 else 0) at heq
          rw [if_neg (fun h => hab h.2), Nat.add_zero] at heq; have := (hp_lin b).2 w123; omega
    obtain ⟨c12, hc12, hua1, hub1, hwa1, hwb1⟩ := hcontra_12
    have hcontra_lf : HasTwoLF G := by
      refine two_step_extend_diff_diff_p17 huv1 huv2 h12 hw1u hv1w1 hw1u hv2w2 hv2w2.ne.symm hv1w1.ne.symm
        honly1 honly2 c12 hc12 (a1 := a) (b1 := b) (a2 := b) (b2 := a) hab hab.symm hua1 hwb1
        (by rw [if_neg hab]; exact Nat.le_trans hub1 (by omega))
        (by rw [if_neg (fun h => hab.symm h.2)]; exact Nat.le_trans hwa1 (by omega))
    exact hmin.2.2.1 hcontra_lf
  -- Now P2.card = 2 by hP2_le2 + hge2!
  have hP2_eq2 : P2.card = 2 := le_antisymm hP2_le2 hge2
  obtain ⟨v1, v2, h12, hP2_set⟩ := Finset.card_eq_two.mp hP2_eq2
  have hv1P : v1 ∈ P2 := hP2_set ▸ Finset.mem_insert_self v1 {v2}
  have hv2P : v2 ∈ P2 := hP2_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v2)
  obtain ⟨_, huv1, hv1_deg⟩ := Finset.mem_filter.mp hv1P
  obtain ⟨_, huv2, hv2_deg⟩ := Finset.mem_filter.mp hv2P
  have hex_w : ∀ {vi : Fin n}, G.Adj u vi → G.degree vi = 2 → ∃ wi : Fin n, wi ≠ u ∧ G.Adj vi wi := by
    intro vi huvi hvi2
    obtain ⟨a, b, hab, ha, hb, ho⟩ := exists_pair_of_degree_eq_two G hvi2
    rcases (ho u).mp huvi.symm with rfl | rfl
    · exact ⟨b, hab.symm, hb⟩
    · exact ⟨a, hab, ha⟩
  obtain ⟨w1, hw1u, hv1w1⟩ := hex_w huv1 hv1_deg
  obtain ⟨w2, hw2u, hv2w2⟩ := hex_w huv2 hv2_deg
  obtain ⟨rfl, hnuw, hw4⟩ := min_evenDeg24_pivot_twinC4 G hmin hu4 hv1_deg hv2_deg
    huv1 huv2 h12 hw1u hv1w1 hw2u hv2w2
  exact ⟨hP2_eq2, v1, v2, w1, h12, hv1_deg, hv2_deg, hw4, hw1u.symm, hnuw, huv1, hv1w1.symm, huv2, hv2w2.symm⟩

def suppressGraph {V : Type} (G : SimpleGraph V) (q u v : V) (huv : u ≠ v) :
    SimpleGraph {x : V // x ≠ q} where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = u ∧ y.1 = v) ∨ (x.1 = v ∧ y.1 = u)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm)
    (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inr ⟨hy, hx⟩))
      (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)))⟩
  loopless := ⟨fun x h => h.elim (G.loopless.irrefl x.1)
    (fun h => h.elim (fun ⟨hx, hy⟩ => huv (hx.symm.trans hy))
      (fun ⟨hx, hy⟩ => huv (hy.symm.trans hx)))⟩

instance instDecidableRelSuppressGraph {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q u v : V) (huv : u ≠ v) : DecidableRel (suppressGraph G q u v huv).Adj := fun x y =>
  if h : G.Adj x.1 y.1 ∨ (x.1 = u ∧ y.1 = v) ∨ (x.1 = v ∧ y.1 = u) then isTrue h else isFalse h

/-- Suppressing a degree-2 vertex `q` with non-adjacent neighbors `u, v` cannot stay 2-degenerate
in any `IsMinEvenDeg24CE`. -/
theorem min_evenDeg24_no_suppressible_v2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G)
    {q u v : Fin n} (hq2 : G.degree q = 2) (hqu : G.Adj q u) (hqv : G.Adj q v)
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    ¬ IsDegenerateV (suppressGraph G q u v huv) 2 := by
  classical
  let V' := {x : Fin n // x ≠ q}
  let H : SimpleGraph V' := suppressGraph G q u v huv
  intro hdegH
  obtain ⟨_, _, _, _, _, hoq⟩ := exists_pair_of_degree_eq_two G hq2
  have honly : ∀ z, G.Adj q z → z = u ∨ z = v := by
    intro z hz
    rcases (hoq u).mp hqu with rfl | rfl <;> rcases (hoq v).mp hqv with rfl | rfl
    · exact False.elim (huv rfl)
    · exact (hoq z).mp hz
    · exact ((hoq z).mp hz).symm
    · exact False.elim (huv rfl)
  let u' : V' := ⟨u, hqu.ne.symm⟩
  let v' : V' := ⟨v, hqv.ne.symm⟩
  have hevenH : IsEvenDeg24 H := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hxu : x.1 = u
    · have hxu' : x = u' := Subtype.ext hxu
      subst hxu'
      have hbij : (H.neighborFinset u').card = (G.neighborFinset u).card := by
        refine Finset.card_bij (fun y _ => if y.1 = v then q else y.1) ?_ ?_ ?_
        · intro y hy
          rw [mem_neighborFinset] at hy ⊢
          by_cases hyv : y.1 = v
          · rw [if_pos hyv]; exact hqu.symm
          · rw [if_neg hyv]
            rcases hy with hadj | ⟨_, hvy⟩ | ⟨huv', _⟩
            · exact hadj
            · exact False.elim (hyv hvy)
            · exact False.elim (huv huv')
        · intro y1 _ y2 _ h
          by_cases h1 : y1.1 = v <;> by_cases h2 : y2.1 = v
          · exact Subtype.ext (h1.trans h2.symm)
          · simp only [if_pos h1, if_neg h2] at h; exact False.elim (y2.2 h.symm)
          · simp only [if_neg h1, if_pos h2] at h; exact False.elim (y1.2 h)
          · simp only [if_neg h1, if_neg h2] at h; exact Subtype.ext h
        · intro w hw
          rw [mem_neighborFinset] at hw
          by_cases hwq : w = q
          · refine ⟨v', (mem_neighborFinset H u' v').mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
            rw [if_pos rfl, hwq]
          · have hwv : w ≠ v := fun h => hnadj (h ▸ hw)
            refine ⟨⟨w, hwq⟩, (mem_neighborFinset H u' ⟨w, hwq⟩).mpr (Or.inl hw), if_neg hwv⟩
      rw [hbij, SimpleGraph.card_neighborFinset_eq_degree]
      exact hmin.2.1 u
    · by_cases hxv : x.1 = v
      · have hxv' : x = v' := Subtype.ext hxv
        subst hxv'
        have hbij : (H.neighborFinset v').card = (G.neighborFinset v).card := by
          refine Finset.card_bij (fun y _ => if y.1 = u then q else y.1) ?_ ?_ ?_
          · intro y hy
            rw [mem_neighborFinset] at hy ⊢
            by_cases hyu : y.1 = u
            · rw [if_pos hyu]; exact hqv.symm
            · rw [if_neg hyu]
              rcases hy with hadj | ⟨hvu', _⟩ | ⟨_, huy⟩
              · exact hadj
              · exact False.elim (huv hvu'.symm)
              · exact False.elim (hyu huy)
          · intro y1 _ y2 _ h
            by_cases h1 : y1.1 = u <;> by_cases h2 : y2.1 = u
            · exact Subtype.ext (h1.trans h2.symm)
            · simp only [if_pos h1, if_neg h2] at h; exact False.elim (y2.2 h.symm)
            · simp only [if_neg h1, if_pos h2] at h; exact False.elim (y1.2 h)
            · simp only [if_neg h1, if_neg h2] at h; exact Subtype.ext h
          · intro w hw
            rw [mem_neighborFinset] at hw
            by_cases hwq : w = q
            · refine ⟨u', (mem_neighborFinset H v' u').mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
              rw [if_pos rfl, hwq]
            · have hwu : w ≠ u := fun h => hnadj (h ▸ hw).symm
              refine ⟨⟨w, hwq⟩, (mem_neighborFinset H v' ⟨w, hwq⟩).mpr (Or.inl hw), if_neg hwu⟩
        rw [hbij, SimpleGraph.card_neighborFinset_eq_degree]
        exact hmin.2.1 v
      · have hnq : ¬ G.Adj q x.1 := fun hadj => (honly x.1 hadj).elim hxu hxv
        have hbij : (H.neighborFinset x).card = (G.neighborFinset x.1).card := by
          refine Finset.card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro y hy
            rw [mem_neighborFinset] at hy ⊢
            rcases hy with h | ⟨hx, _⟩ | ⟨hx, _⟩
            · exact h
            · exact False.elim (hxu hx)
            · exact False.elim (hxv hx)
          · intro z hz
            rw [mem_neighborFinset] at hz
            have hzq : z ≠ q := fun h => hnq (h ▸ hz.symm)
            exact ⟨⟨z, hzq⟩, (mem_neighborFinset H x ⟨z, hzq⟩).mpr (Or.inl hz), rfl⟩
        rw [hbij, SimpleGraph.card_neighborFinset_eq_degree]
        exact hmin.2.1 x.1
  have hlt : Fintype.card V' < n := by
    have := card_subtype_ne_lt q
    rwa [Fintype.card_fin] at this
  obtain ⟨cH, hcH⟩ := hasTwoLF_of_min_sub_p17 hmin H hlt hdegH hevenH
  let a := cH s(u', v')
  let cG1 : Sym2 {x : Fin n // x ≠ q} → Fin 2 := cH
  let G1 := G.induce ({x : Fin n | x ≠ q} : Set (Fin n))
  have hleG1 : G1 ≤ H := fun _ _ h => Or.inl h
  have hcH_deg := (isLinearColoringV_iff_degree H cH).mp hcH
  have hcleG1 : ∀ i : Fin 2, colorClassV G1 cG1 i ≤ colorClassV H cH i := fun i _ _ h => by
    rw [colorClassV_adj] at h ⊢
    exact ⟨hleG1 h.1, h.2⟩
  have hcG1 : IsLinearColoringV G1 cG1 := by
    rw [isLinearColoringV_iff_degree]
    intro i
    let fHom : colorClassV G1 cG1 i →g colorClassV H cH i :=
      { toFun := id
        map_rel' := @fun _ _ h => hcleG1 i h }
    refine ⟨isAcyclic_of_inj_hom_p17 fHom Function.injective_id (hcH_deg i).1, fun z => ?_⟩
    exact (degree_le_of_le (hcleG1 i) z).trans ((hcH_deg i).2 z)
  have hnr_a : ¬ (colorClassV G1 cG1 a).Reachable u' v' := by
    refine not_reachable_of_sub_adj_acyclic (H := colorClassV G1 cG1 a) (G := colorClassV H cH a)
      (hcleG1 a) (hcH_deg a).1 ((colorClassV_adj H cH a u' v').mpr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩) ?_
    intro h
    rw [colorClassV_adj] at h
    exact hnadj h.1
  have hu_le : (colorClassV G1 cG1 a).degree u' ≤ 1 := by
    have heq_sub : (colorClassV G1 cG1 a).degree u' + 1 ≤ (colorClassV H cH a).degree u' := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : insert v' ((colorClassV G1 cG1 a).neighborFinset u') ⊆ (colorClassV H cH a).neighborFinset u' := by
        intro x hx
        rw [Finset.mem_insert, mem_neighborFinset] at hx
        rw [mem_neighborFinset]
        rcases hx with rfl | hx
        · exact (colorClassV_adj H cH a u' v').mpr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
        · exact hcleG1 a hx
      have hnv : v' ∉ (colorClassV G1 cG1 a).neighborFinset u' := fun h => by
        rw [mem_neighborFinset, colorClassV_adj] at h
        exact hnadj h.1
      rw [← Finset.card_insert_of_notMem hnv]
      exact Finset.card_le_card hsub
    have := (hcH_deg a).2 u'
    omega
  have hv_le : (colorClassV G1 cG1 a).degree v' ≤ 1 := by
    have heq_sub : (colorClassV G1 cG1 a).degree v' + 1 ≤ (colorClassV H cH a).degree v' := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : insert u' ((colorClassV G1 cG1 a).neighborFinset v') ⊆ (colorClassV H cH a).neighborFinset v' := by
        intro x hx
        rw [Finset.mem_insert, mem_neighborFinset] at hx
        rw [mem_neighborFinset]
        rcases hx with rfl | hx
        · exact (colorClassV_adj H cH a v' u').mpr ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), by rw [Sym2.eq_swap]⟩
        · exact hcleG1 a hx
      have hnu : u' ∉ (colorClassV G1 cG1 a).neighborFinset v' := fun h => by
        rw [mem_neighborFinset, colorClassV_adj] at h
        exact hnadj h.1.symm
      rw [← Finset.card_insert_of_notMem hnu]
      exact Finset.card_le_card hsub
    have := (hcH_deg a).2 v'
    omega
  exact hmin.2.2.1 ⟨_, isLinearColoringV_extend_deg2_same G huv hqu hqv honly cG1 hcG1 a hu_le hv_le hnr_a⟩

def mergeV2Graph {V : Type} (G : SimpleGraph V) (q1 q2 : V) :
    SimpleGraph {x : V // x ≠ q2} where
  Adj x y := x ≠ y ∧ (G.Adj x.1 y.1 ∨ (x.1 = q1 ∧ G.Adj q2 y.1) ∨ (y.1 = q1 ∧ G.Adj q2 x.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun h => Or.inl h.symm)
    (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inr ⟨hx, hy⟩))
      (fun ⟨hy, hx⟩ => Or.inr (Or.inl ⟨hy, hx⟩)))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelMergeV2Graph {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q1 q2 : V) : DecidableRel (mergeV2Graph G q1 q2).Adj := fun x y =>
  if h : x ≠ y ∧ (G.Adj x.1 y.1 ∨ (x.1 = q1 ∧ G.Adj q2 y.1) ∨ (y.1 = q1 ∧ G.Adj q2 x.1)) then
    isTrue h
  else
    isFalse h

/-- Merging two distinct degree-2 vertices `q1, q2` with disjoint neighborhoods cannot stay
2-degenerate in any `IsMinEvenDeg24CE`. -/
theorem min_evenDeg24_no_twodeg_v2_merge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G)
    {q1 q2 : Fin n} (hq1 : G.degree q1 = 2) (hq2 : G.degree q2 = 2) (hq12 : q1 ≠ q2)
    (hdisj : ∀ x : Fin n, ¬ (G.Adj q1 x ∧ G.Adj q2 x)) :
    ¬ IsDegenerateV (mergeV2Graph G q1 q2) 2 := by
  classical
  let V' := {x : Fin n // x ≠ q2}
  let H : SimpleGraph V' := mergeV2Graph G q1 q2
  intro hdegH
  have hnadj : ¬ G.Adj q1 q2 := fun hadj => min_evenDeg24_deg2_indep G hmin q1 q2 hq1 hq2 hadj
  let q1' : V' := ⟨q1, hq12⟩
  have hevenH : IsEvenDeg24 H := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hxq1 : x.1 = q1
    · have hxq1' : x = q1' := Subtype.ext hxq1
      subst hxq1'
      have hbij : (H.neighborFinset q1').card = (G.neighborFinset q1 ∪ G.neighborFinset q2).card := by
        refine Finset.card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro y hy
          rw [mem_neighborFinset] at hy
          rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
          rcases hy.2 with h1 | ⟨_, h2⟩ | ⟨hy1, _⟩
          · exact Or.inl h1
          · exact Or.inr h2
          · exact False.elim (hy.1 (Subtype.ext hy1).symm)
        · intro w hw
          rcases Finset.mem_union.mp hw with hw1 | hw2
          · have hadj : G.Adj q1 w := (mem_neighborFinset G q1 w).mp hw1
            have hwq2 : w ≠ q2 := fun h => hnadj (h ▸ hadj)
            refine ⟨⟨w, hwq2⟩, (mem_neighborFinset H q1' ⟨w, hwq2⟩).mpr ⟨?_, Or.inl hadj⟩, rfl⟩
            intro h
            have hq1w : q1 = w := congrArg (fun a : V' => a.1) h
            exact G.ne_of_adj hadj hq1w
          · have hadj : G.Adj q2 w := (mem_neighborFinset G q2 w).mp hw2
            have hwq2 : w ≠ q2 := (G.ne_of_adj hadj).symm
            refine ⟨⟨w, hwq2⟩, (mem_neighborFinset H q1' ⟨w, hwq2⟩).mpr ⟨?_, Or.inr (Or.inl ⟨rfl, hadj⟩)⟩, rfl⟩
            intro h
            have hq1w : q1 = w := congrArg (fun a : V' => a.1) h
            exact hnadj (by rw [hq1w]; exact hadj.symm)
      have hdisj_fin : Disjoint (G.neighborFinset q1) (G.neighborFinset q2) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 =>
          hdisj z ⟨(mem_neighborFinset G q1 z).mp hz1, (mem_neighborFinset G q2 z).mp hz2⟩
      rw [hbij, Finset.card_union_of_disjoint hdisj_fin, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree, hq1, hq2]
      right; rfl
    · by_cases hxq2_adj : G.Adj q2 x.1
      · have hnq1_adj : ¬ G.Adj q1 x.1 := fun h1 => hdisj x.1 ⟨h1, hxq2_adj⟩
        have hbij : (H.neighborFinset x).card = (G.neighborFinset x.1).card := by
          refine Finset.card_bij (fun y _ => if y.1 = q1 then q2 else y.1) ?_ ?_ ?_
          · intro y hy
            rw [mem_neighborFinset] at hy ⊢
            rcases hy with ⟨hne, hadj⟩
            rcases hadj with h | ⟨hx, _⟩ | ⟨hyq1, _⟩
            · by_cases hy1 : y.1 = q1
              · rw [if_pos hy1]; exact False.elim (hnq1_adj (hy1 ▸ h.symm))
              · rw [if_neg hy1]; exact h
            · exact False.elim (hxq1 hx)
            · rw [if_pos hyq1]; exact hxq2_adj.symm
          · intro y1 hy1 y2 hy2 hEq
            rw [mem_neighborFinset] at hy1 hy2
            by_cases h1 : y1.1 = q1 <;> by_cases h2 : y2.1 = q1
            · exact Subtype.ext (h1.trans h2.symm)
            · rw [if_pos h1, if_neg h2] at hEq
              exact False.elim (y2.2 hEq.symm)
            · rw [if_neg h1, if_pos h2] at hEq
              exact False.elim (y1.2 hEq)
            · rw [if_neg h1, if_neg h2] at hEq
              exact Subtype.ext hEq
          · intro z hz
            rw [mem_neighborFinset] at hz
            by_cases hzq2 : z = q2
            · subst hzq2
              refine ⟨q1', (mem_neighborFinset H x q1').mpr ⟨fun h => hxq1 (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hxq2_adj⟩)⟩, ?_⟩
              simp [q1']
            · have hzq1 : z ≠ q1 := fun h => hnq1_adj (h ▸ hz.symm)
              refine ⟨⟨z, hzq2⟩, (mem_neighborFinset H x ⟨z, hzq2⟩).mpr ⟨fun h => G.loopless.irrefl x.1 ((congrArg Subtype.val h) ▸ hz), Or.inl hz⟩, ?_⟩
              simp [hzq1]
        rw [hbij, SimpleGraph.card_neighborFinset_eq_degree]
        exact hmin.2.1 x.1
      · have hbij : (H.neighborFinset x).card = (G.neighborFinset x.1).card := by
          refine Finset.card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro y hy
            rw [mem_neighborFinset] at hy ⊢
            rcases hy.2 with h | ⟨hx, _⟩ | ⟨_, hqx⟩
            · exact h
            · exact False.elim (hxq1 hx)
            · exact False.elim (hxq2_adj hqx)
          · intro z hz
            rw [mem_neighborFinset] at hz
            have hzq2 : z ≠ q2 := fun h => hxq2_adj (h ▸ hz.symm)
            exact ⟨⟨z, hzq2⟩, (mem_neighborFinset H x ⟨z, hzq2⟩).mpr
              ⟨fun h => G.loopless.irrefl x.1 ((congrArg Subtype.val h) ▸ hz), Or.inl hz⟩, rfl⟩
        rw [hbij, SimpleGraph.card_neighborFinset_eq_degree]
        exact hmin.2.1 x.1
  have hlt : Fintype.card V' < n := by
    have := card_subtype_ne_lt q2
    rwa [Fintype.card_fin] at this
  obtain ⟨cH, hcH⟩ := hasTwoLF_of_min_sub_p17 hmin H hlt hdegH hevenH
  have hcH_deg := (isLinearColoringV_iff_degree H cH).mp hcH
  let mapq : Fin n → V' := fun x => if hx : x = q2 then q1' else ⟨x, hx⟩
  have hmapq_eq : ∀ {x : Fin n} (hx : x ≠ q2), mapq x = ⟨x, hx⟩ := fun hx => dif_neg hx
  have hmapq_q2 : mapq q2 = q1' := dif_pos rfl
  have hmapq_adj : ∀ {x y : Fin n}, G.Adj x y → H.Adj (mapq x) (mapq y) := by
    intro x y hadj
    by_cases hx2 : x = q2
    · have hadj' : G.Adj q2 y := hx2 ▸ hadj
      have hy2 : y ≠ q2 := hadj'.ne.symm
      have hy1 : y ≠ q1 := fun h => hnadj (h ▸ hadj'.symm)
      rw [hx2, hmapq_q2, hmapq_eq hy2]
      exact ⟨fun h => hy1 (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, hadj'⟩)⟩
    · by_cases hy2 : y = q2
      · have hadj' : G.Adj x q2 := hy2 ▸ hadj
        have hx1 : x ≠ q1 := fun h => hnadj (h ▸ hadj')
        rw [hy2, hmapq_eq hx2, hmapq_q2]
        exact ⟨fun h => hx1 (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hadj'.symm⟩)⟩
      · rw [hmapq_eq hx2, hmapq_eq hy2]
        exact ⟨fun h => hadj.ne (congrArg Subtype.val h), Or.inl hadj⟩
  let c : Sym2 (Fin n) → Fin 2 := fun e => cH (Sym2.map mapq e)
  have hcG : IsLinearColoringV G c := by
    rw [isLinearColoringV_iff_degree]
    intro i
    let fHom : colorClassV G c i →g colorClassV H cH i :=
      { toFun := mapq
        map_rel' := fun {_ _} h => by
          rw [colorClassV_adj] at h ⊢
          exact ⟨hmapq_adj h.1, by simp only [c, Sym2.map_mk] at h ⊢; exact h.2⟩ }
    refine ⟨fun u w hw => ?_, fun z => ?_⟩
    · by_cases hboth : q1 ∈ w.support ∧ q2 ∈ w.support
      · obtain ⟨a1, b1, hab1, ha1, hb1⟩ := exists_two_adj_of_mem_cycle hw hboth.1
        obtain ⟨a2, b2, hab2, ha2, hb2⟩ := exists_two_adj_of_mem_cycle hw hboth.2
        have h_n2 : ∀ x, (colorClassV G c i).Adj q1 x → x ≠ q2 := fun x hx hEq =>
          hnadj (hEq ▸ ((colorClassV_adj G c i q1 x).mp hx).1)
        have h_n2' : ∀ x, (colorClassV G c i).Adj q2 x → x ≠ q2 := fun x hx =>
          ((colorClassV_adj G c i q2 x).mp hx).1.ne.symm
        let fa1 : V' := ⟨a1, h_n2 a1 ha1⟩
        let fb1 : V' := ⟨b1, h_n2 b1 hb1⟩
        let fa2 : V' := ⟨a2, h_n2' a2 ha2⟩
        let fb2 : V' := ⟨b2, h_n2' b2 hb2⟩
        have hS4 : ({fa1, fb1, fa2, fb2} : Finset V') ⊆ (colorClassV H cH i).neighborFinset q1' := by
          intro y hy
          rw [mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl
          · have hf := fHom.map_rel ha1; change (colorClassV H cH i).Adj (mapq q1) (mapq a1) at hf
            rwa [hmapq_eq hq12, hmapq_eq (h_n2 a1 ha1)] at hf
          · have hf := fHom.map_rel hb1; change (colorClassV H cH i).Adj (mapq q1) (mapq b1) at hf
            rwa [hmapq_eq hq12, hmapq_eq (h_n2 b1 hb1)] at hf
          · have hf := fHom.map_rel ha2; change (colorClassV H cH i).Adj (mapq q2) (mapq a2) at hf
            rwa [hmapq_q2, hmapq_eq (h_n2' a2 ha2)] at hf
          · have hf := fHom.map_rel hb2; change (colorClassV H cH i).Adj (mapq q2) (mapq b2) at hf
            rwa [hmapq_q2, hmapq_eq (h_n2' b2 hb2)] at hf
        have h12_ne : fa1 ≠ fb1 := fun h => hab1 (congrArg Subtype.val h)
        have h34_ne : fa2 ≠ fb2 := fun h => hab2 (congrArg Subtype.val h)
        have h13_ne : fa1 ≠ fa2 := fun h =>
          have heq : a1 = a2 := congrArg Subtype.val h
          hdisj a1 ⟨((colorClassV_adj G c i q1 a1).mp ha1).1, heq ▸ ((colorClassV_adj G c i q2 a2).mp ha2).1⟩
        have h14_ne : fa1 ≠ fb2 := fun h =>
          have heq : a1 = b2 := congrArg Subtype.val h
          hdisj a1 ⟨((colorClassV_adj G c i q1 a1).mp ha1).1, heq ▸ ((colorClassV_adj G c i q2 b2).mp hb2).1⟩
        have h23_ne : fb1 ≠ fa2 := fun h =>
          have heq : b1 = a2 := congrArg Subtype.val h
          hdisj b1 ⟨((colorClassV_adj G c i q1 b1).mp hb1).1, heq ▸ ((colorClassV_adj G c i q2 a2).mp ha2).1⟩
        have h24_ne : fb1 ≠ fb2 := fun h =>
          have heq : b1 = b2 := congrArg Subtype.val h
          hdisj b1 ⟨((colorClassV_adj G c i q1 b1).mp hb1).1, heq ▸ ((colorClassV_adj G c i q2 b2).mp hb2).1⟩
        have hcard4 : ({fa1, fb1, fa2, fb2} : Finset V').card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [h12_ne, h13_ne, h14_ne]),
            Finset.card_insert_of_notMem (by simp [h23_ne, h24_ne]),
            Finset.card_pair h34_ne]
        have hle := Finset.card_le_card hS4
        rw [hcard4, SimpleGraph.card_neighborFinset_eq_degree] at hle
        have := (hcH_deg i).2 q1'
        omega
      · have hinj : Set.InjOn fHom {x | x ∈ w.support} := by
          intro x hx y hy hxy
          by_cases hxy_eq : x = y
          · exact hxy_eq
          · exfalso
            have hx2 : x = q2 ∨ x ≠ q2 := em _
            have hy2 : y = q2 ∨ y ≠ q2 := em _
            rcases hx2 with rfl | hx_ne <;> rcases hy2 with rfl | hy_ne
            · exact hxy_eq rfl
            · have hmap : mapq y = q1' := hxy.symm.trans hmapq_q2
              rw [hmapq_eq hy_ne] at hmap
              have hy1 : y = q1 := congrArg Subtype.val hmap
              exact hboth ⟨hy1 ▸ hy, hx⟩
            · have hmap : mapq x = q1' := hxy.trans hmapq_q2
              rw [hmapq_eq hx_ne] at hmap
              have hx1 : x = q1 := congrArg Subtype.val hmap
              exact hboth ⟨hx1 ▸ hx, hy⟩
            · apply hxy_eq
              change mapq x = mapq y at hxy
              rw [hmapq_eq hx_ne, hmapq_eq hy_ne] at hxy
              exact congrArg Subtype.val hxy
        exact (hcH_deg i).1 (w.map fHom) (isCycle_map_of_injOn fHom hw hinj)
    · by_cases hzq1 : z = q1
      · rw [hzq1]
        exact (degree_le_of_le (colorClassV_le G c i) q1).trans hq1.le
      · by_cases hzq2 : z = q2
        · rw [hzq2]
          exact (degree_le_of_le (colorClassV_le G c i) q2).trans hq2.le
        · have hle : (colorClassV G c i).degree z ≤ (colorClassV H cH i).degree ⟨z, hzq2⟩ := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_le_card_of_injOn mapq ?_ ?_
            · intro y hy
              rw [Finset.mem_coe, mem_neighborFinset] at hy ⊢
              have hf := fHom.map_rel hy
              change (colorClassV H cH i).Adj (mapq z) (mapq y) at hf
              rwa [hmapq_eq hzq2] at hf
            · intro y1 hy1 y2 hy2 hxy
              rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy1 hy2
              by_cases h1 : y1 = q2 <;> by_cases h2 : y2 = q2
              · exact h1.trans h2.symm
              · have hmap : mapq y2 = q1' := by rw [← hmapq_q2, ← h1]; exact hxy.symm
                rw [hmapq_eq h2] at hmap
                have hy2_q1 : y2 = q1 := congrArg Subtype.val hmap
                exact False.elim (hdisj z ⟨hy2_q1 ▸ hy2.1.symm, h1 ▸ hy1.1.symm⟩)
              · have hmap : mapq y1 = q1' := by rw [← hmapq_q2, ← h2]; exact hxy
                rw [hmapq_eq h1] at hmap
                have hy1_q1 : y1 = q1 := congrArg Subtype.val hmap
                exact False.elim (hdisj z ⟨hy1_q1 ▸ hy1.1.symm, h2 ▸ hy2.1.symm⟩)
              · change mapq y1 = mapq y2 at hxy
                rw [hmapq_eq h1, hmapq_eq h2] at hxy
                exact congrArg Subtype.val hxy
          exact hle.trans ((hcH_deg i).2 ⟨z, hzq2⟩)
  exact hmin.2.2.1 ⟨c, hcG⟩

end MinCounterexampleEliminations

section AdjV2I1

/-- Unconditional `I_1`: if a `{2, 4}`-regular graph has a 2-LF and a degree-2 vertex `p`
has a degree-2 neighbor `q`, then `G` admits a 2-LF making `p` bichromatic. -/
theorem evenDeg24_I1_of_adj_v2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hlf : HasTwoLF G) {p q : V}
    (hp : G.degree p = 2) (hq : G.degree q = 2) (hpq : G.Adj p q) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      ∃ u w : V, G.Adj p u ∧ G.Adj p w ∧ c s(p, u) ≠ c s(p, w) := by
  classical
  obtain ⟨c, hc⟩ := hlf
  obtain ⟨u, w, huw, hpu, hpw, honly⟩ := exists_pair_of_degree_eq_two G hp
  by_cases hne : c s(p, u) ≠ c s(p, w)
  · exact ⟨c, hc, u, w, hpu, hpw, hne⟩
  · push Not at hne
    let a := c s(p, q)
    let b := opp2 a
    have hab : a ≠ b := (opp2_ne a).symm
    have hcpu : c s(p, u) = a := by
      rcases (honly q).mp hpq with rfl | rfl
      · rfl
      · exact hne
    have hcpw : c s(p, w) = a := by
      rcases (honly q).mp hpq with rfl | rfl
      · exact hne.symm
      · rfl
    let c' : Sym2 V → Fin 2 := fun e => if e = s(p, q) then b else c e
    have hc_lin := (isLinearColoringV_iff_degree G c).mp hc
    have hdeg_p_b : (colorClassV G c' b).degree p ≤ 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : (colorClassV G c' b).neighborFinset p ⊆ {q} := by
        intro z hz
        rw [mem_neighborFinset, colorClassV_adj] at hz
        rw [Finset.mem_singleton]
        by_contra hzq
        have hne_s : s(p, z) ≠ s(p, q) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨_, hz'⟩ | ⟨hpq', _⟩
          · exact hzq hz'
          · exact hpq.ne hpq'
        dsimp only [c'] at hz
        rw [if_neg hne_s] at hz
        rcases (honly z).mp hz.1 with rfl | rfl
        · exact hab (hcpu.symm.trans hz.2)
        · exact hab (hcpw.symm.trans hz.2)
      exact (Finset.card_le_card hsub).trans (Finset.card_singleton q).le
    have hdeg_q_b : (colorClassV G c' b).degree q ≤ 2 :=
      (degree_le_of_le (colorClassV_le G c' b) q).trans hq.le
    have hc' : IsLinearColoringV G c' := by
      rw [isLinearColoringV_iff_degree]
      intro i
      rcases fin2_eq_or_eq i a with rfl | rfl
      · have hle_a : colorClassV G c' a ≤ colorClassV G c a := by
          intro x y h
          rw [colorClassV_adj] at h ⊢
          refine ⟨h.1, ?_⟩
          have hcol := h.2
          dsimp only [c'] at hcol
          by_cases hsq : s(x, y) = s(p, q)
          · rw [if_pos hsq] at hcol; exact False.elim (hab hcol.symm)
          · rwa [if_neg hsq] at hcol
        let fHom : colorClassV G c' a →g colorClassV G c a :=
          { toFun := id, map_rel' := @fun _ _ h => hle_a h }
        refine ⟨fun z p0 hp0 => (hc_lin a).1 (p0.map fHom)
          (isCycle_map_of_injOn fHom hp0 Function.injective_id.injOn),
          fun z => (degree_le_of_le hle_a z).trans ((hc_lin a).2 z)⟩
      · have hbi : opp2 a = b := rfl
        rw [hbi]
        refine ⟨fun z p0 hp0 => ?_, fun z => ?_⟩
        · by_cases hp_in : p ∈ p0.support
          · obtain ⟨x, y, hxy, hx, hy⟩ := exists_two_adj_of_mem_cycle hp0 hp_in
            have hc2 : 2 ≤ (colorClassV G c' b).degree p := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              have hsub : ({x, y} : Finset V) ⊆ (colorClassV G c' b).neighborFinset p := by
                intro t ht
                rw [Finset.mem_insert, Finset.mem_singleton] at ht
                rw [mem_neighborFinset]
                rcases ht with rfl | rfl <;> assumption
              exact le_trans (Nat.le_of_eq (Finset.card_pair hxy).symm) (Finset.card_le_card hsub)
            omega
          · let S : Set V := {x | x ≠ p}
            have hmem : ∀ x ∈ p0.support, x ∈ S := fun x hx hEq => hp_in (hEq ▸ hx)
            let p0_ind := p0.induce S hmem
            have hp0_map : p0_ind.map (Embedding.induce S).toHom = p0 := Walk.map_induce p0 hmem
            have hp0_cyc : p0_ind.IsCycle :=
              isCycle_of_map_inj (Embedding.induce S).toHom Subtype.val_injective (hp0_map.symm ▸ hp0)
            let fHom : (colorClassV G c' b).induce S →g colorClassV G c b :=
              { toFun := Subtype.val
                map_rel' := fun {x y} hxy => by
                  rw [induce_adj, colorClassV_adj] at hxy
                  rw [colorClassV_adj]
                  refine ⟨hxy.1, ?_⟩
                  have hne_sq : s(x.1, y.1) ≠ s(p, q) := fun h => by
                    rcases Sym2.eq_iff.mp h with ⟨hx, _⟩ | ⟨_, hy⟩
                    · exact x.2 hx
                    · exact y.2 hy
                  simpa [c', hne_sq] using hxy.2 }
            exact (hc_lin b).1 (p0_ind.map fHom) (isCycle_map_of_injOn fHom hp0_cyc Subtype.val_injective.injOn)
        · by_cases hzp : z = p
          · subst hzp; exact hdeg_p_b.trans (by omega)
          · by_cases hzq : z = q
            · subst hzq; exact hdeg_q_b
            · have hle : (colorClassV G c' b).degree z ≤ (colorClassV G c b).degree z := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
                refine Finset.card_le_card fun y hy => ?_
                rw [mem_neighborFinset, colorClassV_adj] at hy ⊢
                refine ⟨hy.1, ?_⟩
                have hne_sq : s(z, y) ≠ s(p, q) := fun h => by
                  rcases Sym2.eq_iff.mp h with ⟨hzp', _⟩ | ⟨hzq', _⟩
                  · exact hzp hzp'
                  · exact hzq hzq'
                simpa [c', hne_sq] using hy.2
              exact hle.trans ((hc_lin b).2 z)
    obtain ⟨v_oth, hvu_oth, hpo⟩ : ∃ v_oth : V, v_oth ≠ q ∧ G.Adj p v_oth := by
      rcases (honly q).mp hpq with rfl | rfl
      · exact ⟨w, huw.symm, hpw⟩
      · exact ⟨u, huw, hpu⟩
    refine ⟨c', hc', q, v_oth, hpq, hpo, ?_⟩
    have hcq : c' s(p, q) = b := if_pos rfl
    have hne_s : s(p, v_oth) ≠ s(p, q) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hvu_oth h
      · exact hpq.ne h
    have hco : c' s(p, v_oth) = a := by
      dsimp only [c']
      rw [if_neg hne_s]
      rcases (honly v_oth).mp hpo with rfl | rfl <;> [exact hcpu; exact hcpw]
    rw [hcq, hco]
    exact hab.symm

end AdjV2I1

section SignNoMonoReduction

/-- Signed `V_2` invariant for 2-degenerate `{2, 4}`-regular graphs: every vertex in `V_2`
can simultaneously avoid one prescribed monochromatic sign `σ v`. -/
def EvenDeg24SignNoMonoProp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegenerate G 2 → IsEvenDeg24 G → ∀ σ : Fin n → Fin 2,
      ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV G c ∧
        ∀ v : Fin n, G.degree v = 2 → ¬ (∀ w : Fin n, G.Adj v w → c s(v, w) = σ v)

/-- Unconditional reduction of `OMA.S_arxiv_2007_06066.main` to `EvenDeg24SignNoMonoProp`. -/
theorem main_of_evenDeg24_signNoMono_V (hS : EvenDeg24SignNoMonoProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 := by
  refine main_of_evenDeg24 ?_
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih G _ hdeg heven
  by_contra hno
  have hmin : IsMinEvenDeg24CE G := ⟨hdeg, heven, hno, fun m H _ hlt hd he => ih m hlt H hd he⟩
  obtain ⟨p, w, v1, v2, hp4, hw4, hv1, hv2, hpv1, hwv1, hpv2, hwv2, h12, hpw, _⟩ :=
    exists_pivot_twinC4_of_min_evenDeg24 G hmin
  obtain ⟨_, hdeg12, heven12⟩ := even24_twinC4_nonadj_and_sub G hmin hp4 hw4 hv1 hv2
    hpv1 hwv1 hpv2 hwv2 h12 hpw
  let S1 : Set (Fin n) := {y : Fin n | y ≠ v2}
  let V1 := {y : Fin n // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let S12 : Set V1 := {x : V1 | x ≠ v1_1}
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  let m := Fintype.card V12
  let e : V12 ≃ Fin m := Fintype.equivFin V12
  let Gm : SimpleGraph (Fin m) := G12.comap e.symm
  have hadj : ∀ u1 u2, Gm.Adj (e u1) (e u2) ↔ G12.Adj u1 u2 := fun u1 u2 => by simp [Gm]
  have hdeg_Gm : IsDegenerate Gm 2 := isDegenerateV_map_equiv_p17 e G12 Gm hadj hdeg12
  have heven_Gm : IsEvenDeg24 Gm := fun y => by
    rw [← e.apply_symm_apply y, ← degree_map_equiv_p17 e G12 Gm hadj (e.symm y)]
    exact heven12 (e.symm y)
  let σ : Fin m → Fin 2 := fun y => if y = e w12 then 1 else 0
  obtain ⟨cm, hcm, havoid⟩ := hS m Gm hdeg_Gm heven_Gm σ
  let c12 : Sym2 V12 → Fin 2 := fun s => cm (Sym2.map e s)
  have hc12 : IsLinearColoringV G12 c12 := by
    rw [isLinearColoringV_iff_degree] at hcm ⊢
    intro i
    let fHom : colorClassV G12 c12 i →g colorClassV Gm cm i :=
      { toFun := e
        map_rel' := fun {x y} hxy => by
          rw [colorClassV_adj] at hxy ⊢
          exact ⟨(hadj x y).mpr hxy.1, hxy.2⟩ }
    refine ⟨isAcyclic_of_inj_hom_p17 fHom e.injective (hcm i).1, fun z => ?_⟩
    have hle : (colorClassV G12 c12 i).degree z ≤ (colorClassV Gm cm i).degree (e z) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
      intro y hy
      rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy ⊢
      exact ⟨(hadj z y).mpr hy.1, hy.2⟩
    exact hle.trans ((hcm i).2 (e z))
  obtain ⟨a, hap, haw⟩ := even24_twinC4_forced_same_mono hno hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hpw12 : p12 ≠ w12 := fun h => hpw (congrArg (fun x : V12 => x.1.1) h)
  have ha_all : ∀ z : V12, (colorClassV G12 c12 a).degree z = 2 →
      G12.degree z = 2 → ∀ y : V12, G12.Adj z y → c12 s(z, y) = a := by
    intro z hza hz2 y hy
    have hs := colorClassV_degree_add G12 c12 z a
    have hc_le : (colorClassV G12 c12 (opp2 a)).degree z = 0 := by omega
    by_contra hne
    have hopp : c12 s(z, y) = opp2 a := fin2_ne_iff_eq_opp2.mp hne
    have hm : y ∈ (colorClassV G12 c12 (opp2 a)).neighborFinset z :=
      (mem_neighborFinset _ z y).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy, hopp⟩)
    have hc_pos : 0 < (colorClassV G12 c12 (opp2 a)).degree z := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, hm⟩
    omega
  rcases fin2_cases_eq a with rfl | rfl
  · have hp_deg2 : Gm.degree (e p12) = 2 := by
      rw [← degree_map_equiv_p17 e G12 Gm hadj p12]; exact hdeg_p12
    refine havoid (e p12) hp_deg2 fun y hy => ?_
    rw [← e.apply_symm_apply y]
    have hy12 : G12.Adj p12 (e.symm y) := (hadj p12 (e.symm y)).mp (by simpa using hy)
    have hσp : σ (e p12) = 0 := if_neg (fun h => hpw12 (e.injective h))
    rw [hσp]
    exact ha_all p12 hap hdeg_p12 (e.symm y) hy12
  · have hw_deg2 : Gm.degree (e w12) = 2 := by
      rw [← degree_map_equiv_p17 e G12 Gm hadj w12]; exact hdeg_w12
    refine havoid (e w12) hw_deg2 fun y hy => ?_
    rw [← e.apply_symm_apply y]
    have hy12 : G12.Adj w12 (e.symm y) := (hadj w12 (e.symm y)).mp (by simpa using hy)
    have hσw : σ (e w12) = 1 := if_pos rfl
    rw [hσw]
    exact ha_all w12 haw hdeg_w12 (e.symm y) hy12

/-- Non-twin pivot SignNoMono extension: on a non-twin pivot `(u, v1, v2)` with `σ v1 = σ v2`,
any `SignNoMono` coloring of `(G \ {v1, v2}) + v*` avoiding `1 - σ v1` at `u` and `σ v1` at `v*`
extends to a full `SignNoMono` coloring of `(G, σ)`. -/
theorem signNoMono_nontwin_same_sign_extend {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v1 v2 w1 w2 : V}
    (hu4 : G.degree u = 4) (_hv1 : G.degree v1 = 2) (_hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (h12 : v1 ≠ v2)
    (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w1)
    (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w2)
    (hw1u : w1 ≠ u) (hv1w1 : G.Adj v1 w1)
    (hw2u : w2 ≠ u) (hv2w2 : G.Adj v2 w2)
    (hw12 : w1 ≠ w2) (hw1v2 : w1 ≠ v2) (hw2v1 : w2 ≠ v1)
    (σ : V → Fin 2) (hσ_eq : σ v1 = σ v2)
    (cstar : Sym2 (Option {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}) → Fin 2)
    (hcstar : IsLinearColoringV
      (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩) cstar)
    (hsign : ∀ z : Option {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).degree z = 2 →
      let σ' : Option {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2 := fun x =>
        match x with
        | none => σ v1
        | some t => if t.1.1 = u then opp2 (σ v1) else σ t.1.1
      ¬ (∀ y, (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).Adj z y →
        cstar s(z, y) = σ' z)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      ∀ v : V, G.degree v = 2 → ¬ (∀ w : V, G.Adj v w → c s(v, w) = σ v) := by
  classical
  let S1 : Set V := {y : V | y ≠ v2}
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ≠ v1_1}
  let u12 : V12 := ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w1_12 : V12 := ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
  let w2_12 : V12 := ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩
  let Hstar := starGraph G12 w1_12 w2_12
  let c12 : Sym2 V12 → Fin 2 := fun e => cstar (Sym2.map some e)
  let c1 := cstar s(none, some w1_12)
  let c2 := cstar s(none, some w2_12)
  obtain ⟨c, hc, hagree, hc_w1, hc_w2, hmono1, hmono2⟩ :=
    evenDeg24_nontwin_pivot_extend_V hu4 huv1 huv2 h12 honly1 honly2 hw1u hv1w1 hw2u hv2w2 hw12 hw1v2 hw2v1 cstar hcstar
  have hw12_12 : w1_12 ≠ w2_12 := fun h => hw12 (congrArg (fun a : V12 => a.1.1) h)
  have hnone_deg2 : Hstar.degree none = 2 := starGraph_degree_none_eq_p17 G12 hw12_12
  have hnot_both_s : ¬ (c1 = σ v1 ∧ c2 = σ v1) := by
    rintro ⟨hc1s, hc2s⟩
    refine hsign none hnone_deg2 fun y hy => ?_
    cases y with
    | none => exact False.elim (starGraph_none_none G12 w1_12 w2_12 hy)
    | some z =>
      rcases (starGraph_none_some G12 w1_12 w2_12 z).mp hy with rfl | rfl
      · exact hc1s
      · exact hc2s
  have hdeg_u12 : G12.degree u12 = 2 := degree_induce2_eq_two G h12 huv1 huv2 hu4
  have hu_star_deg2 : Hstar.degree (some u12) = 2 := by
    rw [starGraph_degree_some_eq_p17 G12 w1_12 w2_12 u12]
    have hnu1 : u12 ≠ w1_12 := fun h => hw1u (congrArg (fun a : V12 => a.1.1) h).symm
    have hnu2 : u12 ≠ w2_12 := fun h => hw2u (congrArg (fun a : V12 => a.1.1) h).symm
    rw [if_neg (not_or.mpr ⟨hnu1, hnu2⟩), Nat.add_zero, hdeg_u12]
  have hu_not_opp : (colorClassV G12 c12 (opp2 (σ v1))).degree u12 < 2 := by
    by_contra hge
    have hlin12 := (isLinearColoringV_iff_degree G12 c12).mp (isLinearColoringV_of_starGraph_p17 G12 w1_12 w2_12 cstar hcstar)
    have hle2 := (hlin12 (opp2 (σ v1))).2 u12
    have heq2 : (colorClassV G12 c12 (opp2 (σ v1))).degree u12 = 2 := le_antisymm hle2 (by omega)
    have hs := colorClassV_degree_add G12 c12 u12 (σ v1)
    have hc_pos : (colorClassV G12 c12 (σ v1)).degree u12 = 0 := by omega
    refine hsign (some u12) hu_star_deg2 fun y hy => ?_
    cases y with
    | none =>
      exfalso
      rcases (starGraph_some_none G12 w1_12 w2_12 u12).mp hy with h | h
      · exact hw1u (congrArg (fun a : V12 => a.1.1) h).symm
      · exact hw2u (congrArg (fun a : V12 => a.1.1) h).symm
    | some z =>
      have hadj12 : G12.Adj u12 z := hy
      change c12 s(u12, z) = if u = u then opp2 (σ v1) else σ u
      rw [if_pos rfl]
      by_contra hne
      have hcol_s : c12 s(u12, z) = σ v1 := (fin2_ne_iff_eq_opp2.mp hne).trans (opp2_opp2 _)
      have hm : z ∈ (colorClassV G12 c12 (σ v1)).neighborFinset u12 :=
        (mem_neighborFinset _ u12 z).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hadj12, hcol_s⟩)
      have hpos : 0 < (colorClassV G12 c12 (σ v1)).degree u12 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, hm⟩
      omega
  refine ⟨c, hc, fun z hz2 hall => ?_⟩
  by_cases hzv1 : z = v1
  · have hc_u : c s(u, v1) = σ v1 := by rw [Sym2.eq_swap, ← hzv1]; exact hall u (hzv1 ▸ huv1.symm)
    have hc_w : c s(v1, w1) = σ v1 := by rw [← hzv1]; exact hall w1 (hzv1 ▸ hv1w1)
    rcases hmono1 (σ v1) ⟨hc_u, hc_w⟩ with ⟨hceq, hc1s⟩ | ⟨_, hc1s, hu2⟩
    · exact hnot_both_s ⟨hc1s.symm, hceq.symm.trans hc1s.symm⟩
    · change σ v1 = c1 at hc1s
      change (colorClassV G12 c12 (opp2 c1)).degree u12 = 2 at hu2
      rw [hc1s] at hu_not_opp
      omega
  · by_cases hzv2 : z = v2
    · have hc_u : c s(u, v2) = σ v1 := by rw [Sym2.eq_swap, hσ_eq, ← hzv2]; exact hall u (hzv2 ▸ huv2.symm)
      have hc_w : c s(v2, w2) = σ v1 := by rw [hσ_eq, ← hzv2]; exact hall w2 (hzv2 ▸ hv2w2)
      rcases hmono2 (σ v1) ⟨hc_u, hc_w⟩ with ⟨hceq, hc2s⟩ | ⟨_, hc2s, hu2⟩
      · exact hnot_both_s ⟨hceq.trans hc2s.symm, hc2s.symm⟩
      · change σ v1 = c2 at hc2s
        change (colorClassV G12 c12 (opp2 c2)).degree u12 = 2 at hu2
        rw [hc2s] at hu_not_opp
        omega
    · let z12 : V12 := ⟨⟨z, hzv2⟩, fun h => hzv1 (congrArg Subtype.val h)⟩
      have hzu : z ≠ u := fun h => by
        rw [h] at hz2; omega
      have hdeg_star_z : Hstar.degree (some z12) = 2 := by
        rw [starGraph_degree_some_eq_p17 G12 w1_12 w2_12 z12]
        have hnz1_eq := deg_induce_drop_p17 G {x : V | x ≠ v2 ∧ x ≠ v1} ⟨z, hzv2, hzv1⟩
        let eqH : V12 ≃ {x : V // x ≠ v2 ∧ x ≠ v1} :=
          { toFun := fun a => ⟨a.1.1, ⟨a.1.2, fun h => a.2 (Subtype.ext h)⟩⟩
            invFun := fun a => ⟨⟨a.1, a.2.1⟩, fun h => a.2.2 (congrArg Subtype.val h)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hiso := degree_map_equiv_p17 eqH G12 (G.induce {x : V | x ≠ v2 ∧ x ≠ v1}) (fun _ _ => Iff.rfl) z12
        change (G.induce {x : V | x ≠ v2 ∧ x ≠ v1}).degree (eqH z12) + _ = G.degree z at hnz1_eq
        rw [← hiso] at hnz1_eq
        by_cases hzw1 : z = w1
        · have hnw2_v2 : ¬ G.Adj w1 v2 := fun hadj => (honly2 w1 hadj.symm).elim hw1u hw12
          have hf : Finset.univ.filter (fun y => y ∉ ({x : V | x ≠ v2 ∧ x ≠ v1} : Set V) ∧ G.Adj z y) = {v1} := by
            rw [hzw1]
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred, Finset.mem_singleton, not_and_or, not_not]
            exact ⟨fun ⟨h21, hadj⟩ => h21.elim (fun h => False.elim (hnw2_v2 (h ▸ hadj))) id,
              fun h => ⟨Or.inr h, h ▸ hv1w1.symm⟩⟩
          rw [hf, Finset.card_singleton, hz2] at hnz1_eq
          have hzs : z12 = w1_12 := Subtype.ext (Subtype.ext hzw1)
          rw [if_pos (Or.inl hzs)]; omega
        · by_cases hzw2 : z = w2
          · have hnw1_v1 : ¬ G.Adj w2 v1 := fun hadj => (honly1 w2 hadj.symm).elim hw2u hw12.symm
            have hf : Finset.univ.filter (fun y => y ∉ ({x : V | x ≠ v2 ∧ x ≠ v1} : Set V) ∧ G.Adj z y) = {v2} := by
              rw [hzw2]
              ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred, Finset.mem_singleton, not_and_or, not_not]
              exact ⟨fun ⟨h21, hadj⟩ => h21.elim id (fun h => False.elim (hnw1_v1 (h ▸ hadj))),
                fun h => ⟨Or.inl h, h ▸ hv2w2.symm⟩⟩
            rw [hf, Finset.card_singleton, hz2] at hnz1_eq
            have hzs : z12 = w2_12 := Subtype.ext (Subtype.ext hzw2)
            rw [if_pos (Or.inr hzs)]; omega
          · have hnv1 : ¬ G.Adj z v1 := fun hadj => (honly1 z hadj.symm).elim hzu hzw1
            have hnv2 : ¬ G.Adj z v2 := fun hadj => (honly2 z hadj.symm).elim hzu hzw2
            have hf : Finset.univ.filter (fun y => y ∉ ({x : V | x ≠ v2 ∧ x ≠ v1} : Set V) ∧ G.Adj z y) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              rintro y _ ⟨hy, hadj⟩
              simp only [Set.mem_ofPred, not_and_or, not_not] at hy
              exact hy.elim (fun h => hnv2 (h ▸ hadj)) (fun h => hnv1 (h ▸ hadj))
            rw [hf, Finset.card_empty, Nat.add_zero, hz2] at hnz1_eq
            have hnot : ¬ (z12 = w1_12 ∨ z12 = w2_12) := by
              rintro (h | h) <;> [exact hzw1 (congrArg (fun a : V12 => a.1.1) h); exact hzw2 (congrArg (fun a : V12 => a.1.1) h)]
            rw [if_neg hnot, Nat.add_zero]; exact hnz1_eq
      refine hsign (some z12) hdeg_star_z fun y hy => ?_
      change cstar s(some z12, y) = if z = u then opp2 (σ v1) else σ z
      rw [if_neg hzu]
      cases y with
      | none =>
        rcases (starGraph_some_none G12 w1_12 w2_12 z12).mp hy with h | h
        · have hzw1 : z = w1 := congrArg (fun a : V12 => a.1.1) h
          have hsub : s(some z12, none) = s(none, some w1_12) := by rw [h, Sym2.eq_swap]
          have hcs : cstar s(some z12, none) = c1 := congrArg cstar hsub
          rw [hcs]
          change c s(v1, w1) = c1 at hc_w1
          rw [← hc_w1, Sym2.eq_swap, ← hzw1]
          exact hall v1 (hzw1 ▸ hv1w1.symm)
        · have hzw2 : z = w2 := congrArg (fun a : V12 => a.1.1) h
          have hsub : s(some z12, none) = s(none, some w2_12) := by rw [h, Sym2.eq_swap]
          have hcs : cstar s(some z12, none) = c2 := congrArg cstar hsub
          rw [hcs]
          change c s(v2, w2) = c2 at hc_w2
          rw [← hc_w2, Sym2.eq_swap, ← hzw2]
          exact hall v2 (hzw2 ▸ hv2w2.symm)
      | some w0 =>
        have hadj : G.Adj z w0.1.1 := hy
        have heq := hall w0.1.1 hadj
        rw [hagree z12 w0] at heq
        exact heq

private lemma reach_closed_in_pair {U : Type} [DecidableEq U]
    (K : SimpleGraph U) {p v : U}
    (hp : ∀ y, K.Adj p y → y = v) (hv : ∀ y, K.Adj v y → y = p)
    {a b : U} (ha : a = p ∨ a = v) (w : K.Walk a b) : b = p ∨ b = v := by
  induction w with
  | nil => exact ha
  | @cons x y z hadj _ ih =>
    apply ih
    rcases ha with rfl | rfl
    · exact Or.inr (hp y hadj)
    · exact Or.inl (hv y hadj)

/-- Twin-C4 opposite-sign SignNoMono extension: on a non-adjacent Twin-C4 `(u, w, v1, v2)`
with `σ v1 ≠ σ v2`, any `SignNoMono` coloring of `G \ {v1, v2}` with `σ' u = 0, σ' w = 1`
extends to a full `SignNoMono` coloring of `(G, σ)`. -/
theorem signNoMono_twinC4_opp_sign_extend {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v1 v2 : V}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (σ : V → Fin 2) (hσ_opp : σ v1 ≠ σ v2)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    (hsign12 : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).degree z = 2 →
      let σ12 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2 := fun x =>
        if x.1.1 = u then 0 else if x.1.1 = w then 1 else σ x.1.1
      ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj z y →
        c12 s(z, y) = σ12 z)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      ∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v) := by
  classical
  let S1 : Set V := {y : V | y ≠ v2}
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let S12 : Set V1 := {x : V1 | x ≠ v1_1}
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have huw1 : u1 ≠ w1 := fun h => huw (congrArg Subtype.val h)
  have hdeg_u12 : G12.degree u12 = 2 := degree_induce2_eq_two G h12 huv1 huv2 hu4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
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
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 ∨ z = w1 := fun z hz => by
    rcases honly1 z.1 hz with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
  have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
  have hG1_vw : G1.Adj v1_1 w1 := hwv1.symm
  have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
  have hw1_v1 : w1 ≠ v1_1 := fun h => hwv1.ne (congrArg Subtype.val h)
  have hc12_lin := (isLinearColoringV_iff_degree G12 c12).mp hc12
  have hu_not_0 : (colorClassV G12 c12 0).degree u12 < 2 := by
    by_contra hge
    have heq2 : (colorClassV G12 c12 0).degree u12 = 2 := le_antisymm ((hc12_lin 0).2 u12) (by omega)
    have hs := sum_colorClass_degrees G12 c12 u12
    have h1_0 : (colorClassV G12 c12 1).degree u12 = 0 := by omega
    refine hsign12 u12 hdeg_u12 fun y hy => ?_
    change c12 s(u12, y) = if u = u then 0 else if u = w then 1 else σ u
    rw [if_pos rfl]
    by_contra hne
    have h1 : c12 s(u12, y) = 1 := by rcases fin2_cases_eq (c12 s(u12, y)) with h | h; exact False.elim (hne h); exact h
    have hm : y ∈ (colorClassV G12 c12 1).neighborFinset u12 :=
      (mem_neighborFinset _ u12 y).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy, h1⟩)
    have hpos : 0 < (colorClassV G12 c12 1).degree u12 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y, hm⟩
    omega
  have hw_not_1 : (colorClassV G12 c12 1).degree w12 < 2 := by
    by_contra hge
    have heq2 : (colorClassV G12 c12 1).degree w12 = 2 := le_antisymm ((hc12_lin 1).2 w12) (by omega)
    have hs := sum_colorClass_degrees G12 c12 w12
    have h0_0 : (colorClassV G12 c12 0).degree w12 = 0 := by omega
    refine hsign12 w12 hdeg_w12 fun y hy => ?_
    change c12 s(w12, y) = if w = u then 0 else if w = w then 1 else σ w
    rw [if_neg huw.symm, if_pos rfl]
    by_contra hne
    have h0 : c12 s(w12, y) = 0 := by rcases fin2_cases_eq (c12 s(w12, y)) with h | h; exact h; exact False.elim (hne h)
    have hm : y ∈ (colorClassV G12 c12 0).neighborFinset w12 :=
      (mem_neighborFinset _ w12 y).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy, h0⟩)
    have hpos : 0 < (colorClassV G12 c12 0).degree w12 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y, hm⟩
    omega
  have hu_sum := sum_colorClass_degrees G12 c12 u12
  have hw_sum := sum_colorClass_degrees G12 c12 w12
  have finish_sign : ∀ (c : Sym2 V → Fin 2), IsLinearColoringV G c →
      (∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y)) →
      (¬ (∀ y, G.Adj v1 y → c s(v1, y) = σ v1)) →
      (¬ (∀ y, G.Adj v2 y → c s(v2, y) = σ v2)) →
      ∃ c' : Sym2 V → Fin 2, IsLinearColoringV G c' ∧
        ∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c' s(v, y) = σ v) := by
    intro c hc hagree hv1_ok hv2_ok
    refine ⟨c, hc, fun z hz2 hall => ?_⟩
    by_cases hzv1 : z = v1
    · exact hv1_ok (hzv1 ▸ hall)
    · by_cases hzv2 : z = v2
      · exact hv2_ok (hzv2 ▸ hall)
      · have hzu : z ≠ u := fun h => by subst h; omega
        have hzw : z ≠ w := fun h => by subst h; omega
        have hnv1 : ¬ G.Adj z v1 := fun hadj => (honly1 z hadj.symm).elim hzu hzw
        have hnv2 : ¬ G.Adj z v2 := fun hadj => (honly2 z hadj.symm).elim hzu hzw
        let z12 : V12 := ⟨⟨z, hzv2⟩, fun h => hzv1 (congrArg Subtype.val h)⟩
        have hz12_deg2 : G12.degree z12 = 2 := by
          let eqH : V12 ≃ {x : V // x ≠ v2 ∧ x ≠ v1} :=
            { toFun := fun a => ⟨a.1.1, ⟨a.1.2, fun h => a.2 (Subtype.ext h)⟩⟩
              invFun := fun a => ⟨⟨a.1, a.2.1⟩, fun h => a.2.2 (congrArg Subtype.val h)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          have hiso := degree_map_equiv_p17 eqH G12 (G.induce {x : V | x ≠ v2 ∧ x ≠ v1}) (fun _ _ => Iff.rfl) z12
          have hd := deg_induce_drop_p17 G {x : V | x ≠ v2 ∧ x ≠ v1} (eqH z12)
          have hf : Finset.univ.filter (fun y => y ∉ ({x : V | x ≠ v2 ∧ x ≠ v1} : Set V) ∧ G.Adj z y) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            rintro y _ ⟨hy, hadj⟩
            simp only [Set.mem_ofPred, not_and_or, not_not] at hy
            exact hy.elim (fun h => hnv2 (h ▸ hadj)) (fun h => hnv1 (h ▸ hadj))
          rw [← hiso] at hd
          change G12.degree z12 + (Finset.univ.filter (fun y => y ∉ ({x : V | x ≠ v2 ∧ x ≠ v1} : Set V) ∧ G.Adj z y)).card = G.degree z at hd
          rw [hf, Finset.card_empty, Nat.add_zero] at hd
          exact hd.trans hz2
        refine hsign12 z12 hz12_deg2 fun y hy => ?_
        change c12 s(z12, y) = if z = u then 0 else if z = w then 1 else σ z
        rw [if_neg hzu, if_neg hzw, ← hagree z12 y]
        exact hall y.1.1 hy
  -- Helper proving `¬ Reachable p_top w_top` in `colorClassV G1 (extendColoring v1_1 c12 col) a` when `deg_a(p_top) = 0` & `col q_top = opp2 a`
  have huw12 : u12 ≠ w12 := fun h => huw (congrArg (fun a : V12 => a.1.1) h)
  have build_agree : ∀ (col1 : V1 → Fin 2) (col2 : V → Fin 2) (x y : V12),
      extendColoring v2 (extendColoring v1_1 c12 col1) col2 s(x.1.1, y.1.1) = c12 s(x, y) := fun col1 col2 x y => by
    rw [extendColoring_ne v2 x.1.1 y.1.1 _ col2 x.1.2 y.1.2]
    exact extendColoring_ne v1_1 ⟨x.1.1, x.1.2⟩ ⟨y.1.1, y.1.2⟩ c12 col1 x.2 y.2
  have build_v1u : ∀ (col1 : V1 → Fin 2) (col2 : V → Fin 2),
      extendColoring v2 (extendColoring v1_1 c12 col1) col2 s(v1, u) = col1 u1 := fun col1 col2 => by
    rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
    exact extendColoring_self_left v1_1 u1 c12 col1
  have build_v1w : ∀ (col1 : V1 → Fin 2) (col2 : V → Fin 2),
      extendColoring v2 (extendColoring v1_1 c12 col1) col2 s(v1, w) = col1 w1 := fun col1 col2 => by
    rw [extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
    exact extendColoring_self_left v1_1 w1 c12 col1
  have nr_pair : ∀ (a : Fin 2) (p1 q1 : V1) (hpq : p1 ≠ q1)
      (hpv : p1 ≠ v1_1) (hqv : q1 ≠ v1_1)
      (hGp : G1.Adj v1_1 p1) (hGq : G1.Adj v1_1 q1)
      (hdeg0 : (colorClassV G12 c12 a).degree ⟨p1, hpv⟩ = 0)
      (col : V1 → Fin 2) (hq_col : col q1 = opp2 a),
      ¬ (colorClassV G1 (extendColoring v1_1 c12 col) a).Reachable p1 q1 := by
    intro a p1 q1 hpq hpv hqv _hGp _hGq hdeg0 col hq_col ⟨walk⟩
    let K := colorClassV G1 (extendColoring v1_1 c12 col) a
    have hK_p : ∀ y, K.Adj p1 y → y = v1_1 := by
      intro y hKy
      rw [colorClassV_adj] at hKy
      rcases hKy with ⟨hy, hcol⟩
      by_contra hyv
      let y12 : V12 := ⟨y, hyv⟩
      have hagree : extendColoring v1_1 c12 col s(p1, y) = c12 s(⟨p1, hpv⟩, y12) :=
        extendColoring_ne v1_1 p1 y c12 col hpv hyv
      rw [hagree] at hcol
      have hm : y12 ∈ (colorClassV G12 c12 a).neighborFinset ⟨p1, hpv⟩ :=
        (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy, hcol⟩)
      have hpos : 0 < (colorClassV G12 c12 a).degree ⟨p1, hpv⟩ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨y12, hm⟩
      omega
    have hK_v : ∀ y, K.Adj v1_1 y → y = p1 := by
      intro y hKy
      rw [colorClassV_adj] at hKy
      rcases hKy with ⟨hy, hcol⟩
      rw [extendColoring_self_left v1_1 y c12 col] at hcol
      have : y = p1 ∨ y = q1 := by
        rcases hG1_only1 y hy with rfl | rfl <;>
          rcases hG1_only1 p1 _hGp with hpu | hpu <;>
          rcases hG1_only1 q1 _hGq with hqu | hqu
        · exact False.elim (hpq (hpu.trans hqu.symm))
        · exact Or.inl hpu.symm
        · exact Or.inr hqu.symm
        · exact False.elim (hpq (hpu.trans hqu.symm))
        · exact False.elim (hpq (hpu.trans hqu.symm))
        · exact Or.inr hqu.symm
        · exact Or.inl hpu.symm
        · exact False.elim (hpq (hpu.trans hqu.symm))
      rcases this with rfl | rfl
      · rfl
      · exfalso; rw [hq_col] at hcol; exact opp2_ne a hcol
    have hm := reach_closed_in_pair K hK_p hK_v (Or.inl rfl) walk
    exact hm.elim hpq.symm hqv
  by_cases hu0 : (colorClassV G12 c12 0).degree u12 = 0 <;>
    by_cases hw1 : (colorClassV G12 c12 1).degree w12 = 0
  · -- Case 1: u mono 1, w mono 0 -> both v1, v2 get (0, 1)
    let col1 : V1 → Fin 2 := fun z => if z = u1 then 0 else 1
    let col2 : V → Fin 2 := fun z => if z = u then 0 else 1
    let c1_ext := extendColoring v1_1 c12 col1
    let c := extendColoring v2 c1_ext col2
    have hc1 : IsLinearColoringV G1 c1_ext :=
      isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 0 1 (by decide)
        (by change (colorClassV G12 c12 0).degree u12 ≤ 1; omega)
        (by change (colorClassV G12 c12 1).degree w12 ≤ 1; omega)
    have hu_le : (colorClassV G1 c1_ext 0).degree u1 ≤ 1 := by
      have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 0 hu1_v1
      change (colorClassV G1 c1_ext 0).degree u1 =
        (colorClassV G12 c12 0).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = 0 then 1 else 0) at heq
      rw [if_pos ⟨hG1_vu, if_pos rfl⟩, hu0] at heq; omega
    have hw_le : (colorClassV G1 c1_ext 1).degree w1 ≤ 1 := by
      have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 1 hw1_v1
      change (colorClassV G1 c1_ext 1).degree w1 =
        (colorClassV G12 c12 1).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = 1 then 1 else 0) at heq
      rw [if_pos ⟨hG1_vw, if_neg huw1.symm⟩, hw1] at heq; omega
    have hc : IsLinearColoringV G c :=
      isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 0 1 (by decide) hu_le hw_le
    refine finish_sign c hc (build_agree col1 col2) ?_ ?_
    · intro hall
      have h0 : c s(v1, u) = 0 := by
        dsimp only [c, c1_ext]; rw [build_v1u col1 col2]; exact if_pos rfl
      have h1 : c s(v1, w) = 1 := by
        dsimp only [c, c1_ext]; rw [build_v1w col1 col2]; exact if_neg huw1.symm
      have hu_s := hall u huv1.symm
      have hw_s := hall w hwv1.symm
      rw [h0] at hu_s; rw [h1] at hw_s
      exact (by decide : (0 : Fin 2) ≠ 1) (hu_s.trans hw_s.symm)
    · intro hall
      have h0 : c s(v2, u) = 0 := by dsimp only [c]; rw [extendColoring_self_left v2 u _ col2]; exact if_pos rfl
      have h1 : c s(v2, w) = 1 := by dsimp only [c]; rw [extendColoring_self_left v2 w _ col2]; exact if_neg huw.symm
      have hu_s := hall u huv2.symm
      have hw_s := hall w hwv2.symm
      rw [h0] at hu_s; rw [h1] at hw_s
      exact (by decide : (0 : Fin 2) ≠ 1) (hu_s.trans hw_s.symm)
  · -- Case 2: u mono 1 (deg_0=0), w bichrom (deg_1=1, deg_0=1)
    have hw_1_1 : (colorClassV G12 c12 1).degree w12 = 1 := by omega
    have hw_0_1 : (colorClassV G12 c12 0).degree w12 = 1 := by omega
    rcases fin2_cases_eq (σ v1) with hσ1 | hσ1
    · have hσ2 : σ v2 = 1 := by rcases fin2_cases_eq (σ v2) with h | h; exact False.elim (hσ_opp (hσ1.trans h.symm)); exact h
      let col1 : V1 → Fin 2 := fun z => if z = u1 then 0 else 1
      let col2 : V → Fin 2 := fun _ => 0
      let c1_ext := extendColoring v1_1 c12 col1
      let c := extendColoring v2 c1_ext col2
      have hc1 : IsLinearColoringV G1 c1_ext :=
        isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 0 1 (by decide)
          (by change (colorClassV G12 c12 0).degree u12 ≤ 1; omega)
          (by change (colorClassV G12 c12 1).degree w12 ≤ 1; omega)
      have hu_le : (colorClassV G1 c1_ext 0).degree u1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 0 hu1_v1
        change (colorClassV G1 c1_ext 0).degree u1 =
          (colorClassV G12 c12 0).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = 0 then 1 else 0) at heq
        rw [if_pos ⟨hG1_vu, if_pos rfl⟩, hu0] at heq; omega
      have hw_le : (colorClassV G1 c1_ext 0).degree w1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 0 hw1_v1
        change (colorClassV G1 c1_ext 0).degree w1 =
          (colorClassV G12 c12 0).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = 0 then 1 else 0) at heq
        have hcf : ¬ (G1.Adj v1_1 w1 ∧ col1 w1 = 0) := fun ⟨_, h⟩ => by simp [col1, huw1.symm] at h
        rw [if_neg hcf, hw_0_1, Nat.add_zero] at heq; omega
      have hnr : ¬ (colorClassV G1 c1_ext 0).Reachable u1 w1 :=
        nr_pair 0 u1 w1 huw1 hu1_v1 hw1_v1 hG1_vu hG1_vw hu0 col1 (if_neg huw1.symm)
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_same G huw huv2.symm hwv2.symm honly2 c1_ext hc1 0 hu_le hw_le hnr
      refine finish_sign c hc (build_agree col1 col2) ?_ ?_
      · intro hall
        have h1 : c s(v1, w) = 1 := by
          dsimp only [c, c1_ext]; rw [build_v1w col1 col2]; exact if_neg huw1.symm
        have hw_s := hall w hwv1.symm
        rw [h1, hσ1] at hw_s
        exact (by decide : (1 : Fin 2) ≠ 0) hw_s
      · intro hall
        have h0 : c s(v2, u) = 0 := by dsimp only [c]; rw [extendColoring_self_left v2 u _ col2]
        have hu_s := hall u huv2.symm
        rw [h0, hσ2] at hu_s
        exact (by decide : (0 : Fin 2) ≠ 1) hu_s
    · -- σ v1 = 1, σ v2 = 0: v1 gets (0, 0) (same), v2 gets (0, 1) (diff)
      let col1 : V1 → Fin 2 := fun _ => 0
      let col2 : V → Fin 2 := fun z => if z = u then 0 else 1
      let c1_ext := extendColoring v1_1 c12 col1
      let c := extendColoring v2 c1_ext col2
      have hnr1 : ¬ (colorClassV G12 c12 0).Reachable u12 w12 :=
        not_reachable_of_degree_zero hu0 huw12
      have hc1 : IsLinearColoringV G1 c1_ext :=
        isLinearColoringV_extend_deg2_same G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 0
          (by change (colorClassV G12 c12 0).degree u12 ≤ 1; omega)
          (by change (colorClassV G12 c12 0).degree w12 ≤ 1; omega) hnr1
      have hu_le : (colorClassV G1 c1_ext 0).degree u1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 0 hu1_v1
        change (colorClassV G1 c1_ext 0).degree u1 =
          (colorClassV G12 c12 0).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = 0 then 1 else 0) at heq
        rw [if_pos ⟨hG1_vu, rfl⟩, hu0] at heq; omega
      have hw_le : (colorClassV G1 c1_ext 1).degree w1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 1 hw1_v1
        change (colorClassV G1 c1_ext 1).degree w1 =
          (colorClassV G12 c12 1).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = 1 then 1 else 0) at heq
        have hcf : ¬ (G1.Adj v1_1 w1 ∧ col1 w1 = 1) := fun ⟨_, h⟩ => (by decide : (0 : Fin 2) ≠ 1) h
        rw [if_neg hcf, hw_1_1, Nat.add_zero] at heq; omega
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 0 1 (by decide) hu_le hw_le
      refine finish_sign c hc (build_agree col1 col2) ?_ ?_
      · intro hall
        have h0 : c s(v1, u) = 0 := by
          dsimp only [c, c1_ext]; rw [build_v1u col1 col2]
        have hu_s := hall u huv1.symm
        rw [h0, hσ1] at hu_s
        exact (by decide : (0 : Fin 2) ≠ 1) hu_s
      · intro hall
        have h0 : c s(v2, u) = 0 := by dsimp only [c]; rw [extendColoring_self_left v2 u _ col2]; exact if_pos rfl
        have h1 : c s(v2, w) = 1 := by dsimp only [c]; rw [extendColoring_self_left v2 w _ col2]; exact if_neg huw.symm
        have hu_s := hall u huv2.symm
        have hw_s := hall w hwv2.symm
        rw [h0] at hu_s; rw [h1] at hw_s
        exact (by decide : (0 : Fin 2) ≠ 1) (hu_s.trans hw_s.symm)
  · -- Case 3: u bichrom (deg_0=1, deg_1=1), w mono 0 (deg_1=0, deg_0=2)
    have hu_0_1 : (colorClassV G12 c12 0).degree u12 = 1 := by omega
    have hu_1_1 : (colorClassV G12 c12 1).degree u12 = 1 := by omega
    rcases fin2_cases_eq (σ v1) with hσ1 | hσ1
    · -- σ v1 = 0, σ v2 = 1: v1 gets (1, 1) (same), v2 gets (0, 1) (diff)
      let col1 : V1 → Fin 2 := fun _ => 1
      let col2 : V → Fin 2 := fun z => if z = u then 0 else 1
      let c1_ext := extendColoring v1_1 c12 col1
      let c := extendColoring v2 c1_ext col2
      have hc1 : IsLinearColoringV G1 c1_ext :=
        isLinearColoringV_extend_deg2_same G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 1
          (by change (colorClassV G12 c12 1).degree u12 ≤ 1; omega)
          (by change (colorClassV G12 c12 1).degree w12 ≤ 1; omega)
          (fun hr => (not_reachable_of_degree_zero hw1 huw12.symm) hr.symm)
      have hu_le : (colorClassV G1 c1_ext 0).degree u1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 0 hu1_v1
        change (colorClassV G1 c1_ext 0).degree u1 =
          (colorClassV G12 c12 0).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = 0 then 1 else 0) at heq
        have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = 0) := fun ⟨_, h⟩ => (by decide : (1 : Fin 2) ≠ 0) h
        rw [if_neg hcf, hu_0_1, Nat.add_zero] at heq; omega
      have hw_le : (colorClassV G1 c1_ext 1).degree w1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 1 hw1_v1
        change (colorClassV G1 c1_ext 1).degree w1 =
          (colorClassV G12 c12 1).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = 1 then 1 else 0) at heq
        rw [if_pos ⟨hG1_vw, rfl⟩, hw1] at heq; omega
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 0 1 (by decide) hu_le hw_le
      refine finish_sign c hc (build_agree col1 col2) ?_ ?_
      · intro hall
        have h1 : c s(v1, u) = 1 := by
          dsimp only [c, c1_ext]; rw [build_v1u col1 col2]
        have hu_s := hall u huv1.symm
        rw [h1, hσ1] at hu_s
        exact (by decide : (1 : Fin 2) ≠ 0) hu_s
      · intro hall
        have h0 : c s(v2, u) = 0 := by dsimp only [c]; rw [extendColoring_self_left v2 u _ col2]; exact if_pos rfl
        have h1 : c s(v2, w) = 1 := by dsimp only [c]; rw [extendColoring_self_left v2 w _ col2]; exact if_neg huw.symm
        have hu_s := hall u huv2.symm
        have hw_s := hall w hwv2.symm
        rw [h0] at hu_s; rw [h1] at hw_s
        exact (by decide : (0 : Fin 2) ≠ 1) (hu_s.trans hw_s.symm)
    · have hσ2 : σ v2 = 0 := by rcases fin2_cases_eq (σ v2) with h | h; exact h; exact False.elim (hσ_opp (hσ1.trans h.symm))
      -- σ v1 = 1, σ v2 = 0: v1 gets (0, 1) (diff), v2 gets (1, 1) (same)
      let col1 : V1 → Fin 2 := fun z => if z = u1 then 0 else 1
      let col2 : V → Fin 2 := fun _ => 1
      let c1_ext := extendColoring v1_1 c12 col1
      let c := extendColoring v2 c1_ext col2
      have hc1 : IsLinearColoringV G1 c1_ext :=
        isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 0 1 (by decide)
          (by change (colorClassV G12 c12 0).degree u12 ≤ 1; omega)
          (by change (colorClassV G12 c12 1).degree w12 ≤ 1; omega)
      have hu_le : (colorClassV G1 c1_ext 1).degree u1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 1 hu1_v1
        change (colorClassV G1 c1_ext 1).degree u1 =
          (colorClassV G12 c12 1).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = 1 then 1 else 0) at heq
        have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = 1) := fun ⟨_, h⟩ => by simp [col1] at h
        rw [if_neg hcf, hu_1_1, Nat.add_zero] at heq; omega
      have hw_le : (colorClassV G1 c1_ext 1).degree w1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 1 hw1_v1
        change (colorClassV G1 c1_ext 1).degree w1 =
          (colorClassV G12 c12 1).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = 1 then 1 else 0) at heq
        rw [if_pos ⟨hG1_vw, if_neg huw1.symm⟩, hw1] at heq; omega
      have hnr : ¬ (colorClassV G1 c1_ext 1).Reachable u1 w1 := fun hr =>
        (nr_pair 1 w1 u1 huw1.symm hw1_v1 hu1_v1 hG1_vw hG1_vu hw1 col1 (if_pos rfl)) hr.symm
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_same G huw huv2.symm hwv2.symm honly2 c1_ext hc1 1 hu_le hw_le hnr
      refine finish_sign c hc (build_agree col1 col2) ?_ ?_
      · intro hall
        have h0 : c s(v1, u) = 0 := by
          dsimp only [c, c1_ext]; rw [build_v1u col1 col2]; exact if_pos rfl
        have hu_s := hall u huv1.symm
        rw [h0, hσ1] at hu_s
        exact (by decide : (0 : Fin 2) ≠ 1) hu_s
      · intro hall
        have h1 : c s(v2, u) = 1 := by dsimp only [c]; rw [extendColoring_self_left v2 u _ col2]
        have hu_s := hall u huv2.symm
        rw [h1, hσ2] at hu_s
        exact (by decide : (1 : Fin 2) ≠ 0) hu_s
  · -- Case 4: u bichrom (deg_0=1, deg_1=1), w bichrom (deg_0=1, deg_1=1): v1 := (0, 1), v2 := (1, 0)
    have hu_0_1 : (colorClassV G12 c12 0).degree u12 = 1 := by omega
    have hu_1_1 : (colorClassV G12 c12 1).degree u12 = 1 := by omega
    have hw_0_1 : (colorClassV G12 c12 0).degree w12 = 1 := by omega
    have hw_1_1 : (colorClassV G12 c12 1).degree w12 = 1 := by omega
    let col1 : V1 → Fin 2 := fun z => if z = u1 then 0 else 1
    let col2 : V → Fin 2 := fun z => if z = u then 1 else 0
    let c1_ext := extendColoring v1_1 c12 col1
    let c := extendColoring v2 c1_ext col2
    have hc1 : IsLinearColoringV G1 c1_ext :=
      isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 0 1 (by decide)
        (by change (colorClassV G12 c12 0).degree u12 ≤ 1; omega)
        (by change (colorClassV G12 c12 1).degree w12 ≤ 1; omega)
    have hu_le : (colorClassV G1 c1_ext 1).degree u1 ≤ 1 := by
      have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 1 hu1_v1
      change (colorClassV G1 c1_ext 1).degree u1 =
        (colorClassV G12 c12 1).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = 1 then 1 else 0) at heq
      have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = 1) := fun ⟨_, h⟩ => by simp [col1] at h
      rw [if_neg hcf, hu_1_1, Nat.add_zero] at heq; omega
    have hw_le : (colorClassV G1 c1_ext 0).degree w1 ≤ 1 := by
      have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 0 hw1_v1
      change (colorClassV G1 c1_ext 0).degree w1 =
        (colorClassV G12 c12 0).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = 0 then 1 else 0) at heq
      have hcf : ¬ (G1.Adj v1_1 w1 ∧ col1 w1 = 0) := fun ⟨_, h⟩ => by simp [col1, huw1.symm] at h
      rw [if_neg hcf, hw_0_1, Nat.add_zero] at heq; omega
    have hc : IsLinearColoringV G c :=
      isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 1 0 (by decide) hu_le hw_le
    refine finish_sign c hc (build_agree col1 col2) ?_ ?_
    · intro hall
      have h0 : c s(v1, u) = 0 := by
        dsimp only [c, c1_ext]; rw [build_v1u col1 col2]; exact if_pos rfl
      have h1 : c s(v1, w) = 1 := by
        dsimp only [c, c1_ext]; rw [build_v1w col1 col2]; exact if_neg huw1.symm
      have hu_s := hall u huv1.symm
      have hw_s := hall w hwv1.symm
      rw [h0] at hu_s; rw [h1] at hw_s
      exact (by decide : (0 : Fin 2) ≠ 1) (hu_s.trans hw_s.symm)
    · intro hall
      have h1 : c s(v2, u) = 1 := by dsimp only [c]; rw [extendColoring_self_left v2 u _ col2]; exact if_pos rfl
      have h0 : c s(v2, w) = 0 := by dsimp only [c]; rw [extendColoring_self_left v2 w _ col2]; exact if_neg huw.symm
      have hu_s := hall u huv2.symm
      have hw_s := hall w hwv2.symm
      rw [h1] at hu_s; rw [h0] at hw_s
      exact (by decide : (1 : Fin 2) ≠ 0) (hu_s.trans hw_s.symm)

end SignNoMonoReduction

end Arxiv200706066Even24PivotCore

