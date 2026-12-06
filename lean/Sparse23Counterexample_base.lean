import MinimalCounterexampleSparse23_core

/-!
Phase 12 Base Infrastructure:
1. `IsOneEdgeFromTwoDegV` and `main_of_d2_one_sparse23_V`: sharpens Phase 11's
   unconditional reduction from non-2-degenerate `(2,3)`-sparse graphs down to
   those that are 1 edge away from 2-degeneracy (`d2(H) = 1`).
2. Tight-graph traceability (`HasHamPath`): any 2-linear-colorable graph on `n` vertices
   with `2n - 3` edges has a Hamiltonian path (`exists_hamPath_of_hasTwoLF_tight`).
3. Line graph `lineGraph`, `IsThreeVertexConn`, and `(2,3)`-sparsity + non-2-degeneracy
   of `(lineGraph G) \ M` when `G` is 3-connected cubic and `M` is a 3-edge matching
   (`lineGraph_3conn_cubic_minus_3matching_isSparse23`).
4. List-based dominating trails (`IsDomTrail`), 1-direction Harary-Nash-Williams
   (`lineGraph_hamPath_implies_domTrail`), and parity of subset crossings
   (`even_crossings_of_endpoints_outside`).
-/

namespace Arxiv200706066Sparse23Base

open SimpleGraph Arxiv200706066Core Arxiv200706066TwinC4Core Arxiv200706066Sparse23Core

section D2OneReduction

private lemma isDegenerateV_congr {V : Type} [Fintype V]
    {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj]
    (hiff : ∀ x y : V, A.Adj x y ↔ B.Adj x y) {t : ℕ}
    (hA : IsDegenerateV A t) : IsDegenerateV B t := by
  intro s hs
  obtain ⟨v, hv, hcard⟩ := hA s hs
  refine ⟨v, hv, ?_⟩
  have hfeq : s.filter (B.Adj v) = s.filter (A.Adj v) := by
    ext w
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hw, hb⟩ => ⟨hw, (hiff v w).mpr hb⟩, fun ⟨hw, ha⟩ => ⟨hw, (hiff v w).mp ha⟩⟩
  rw [hfeq]
  exact hcard

private instance instDecidableRelEdgeBase {W : Type} [DecidableEq W] (a b : W) :
    DecidableRel (SimpleGraph.edge a b).Adj := fun x y =>
  if h : ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧ x ≠ y then
    isTrue (by rw [SimpleGraph.edge_adj]; exact h)
  else
    isFalse (by rw [SimpleGraph.edge_adj]; exact h)

private instance instDecidableRelSdiffBase {W : Type} (A B : SimpleGraph W)
    [DecidableRel A.Adj] [DecidableRel B.Adj] : DecidableRel (A \ B).Adj := fun x y =>
  if h : A.Adj x y ∧ ¬ B.Adj x y then
    isTrue ((SimpleGraph.sdiff_adj A B x y).mpr h)
  else
    isFalse (by rw [SimpleGraph.sdiff_adj]; exact h)

def IsOneEdgeFromTwoDegV {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∃ (a b : V), H.Adj a b ∧ IsDegenerateV (H \ SimpleGraph.edge a b) 2

theorem twinC4_tri_isOneEdgeFromTwoDegV {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v2 : V} (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (hpw : p ≠ w) (hn_pw : ¬ G.Adj p w) :
    IsOneEdgeFromTwoDegV (twinC4TriGraph G hpv2.ne hwv2.ne) := by
  let S1 : Set V := {y : V | y ≠ v2}
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let G_tri := twinC4TriGraph G hpv2.ne hwv2.ne
  have hpw1 : p1 ≠ w1 := fun h => hpw (congrArg Subtype.val h)
  have hadj_pw : G_tri.Adj p1 w1 :=
    Or.inr ((SimpleGraph.edge_adj p1 w1 p1 w1).mpr ⟨Or.inl ⟨rfl, rfl⟩, hpw1⟩)
  have hdeg1 : IsDegenerateV G1 2 := isDegenerateV_induce G hmin.1 S1
  refine ⟨p1, w1, hadj_pw, isDegenerateV_congr ?_ hdeg1⟩
  intro x y
  rw [SimpleGraph.sdiff_adj]
  constructor
  · intro hG1
    refine ⟨Or.inl hG1, ?_⟩
    intro hed
    rw [SimpleGraph.edge_adj] at hed
    rcases hed.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hn_pw hG1
    · exact hn_pw hG1.symm
  · rintro ⟨hsup, hne⟩
    rcases hsup with hG1 | hed
    · exact hG1
    · exact False.elim (hne hed)

theorem main_of_d2_one_sparse23_V
    (hd2 : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      IsSparse23V H → ¬ IsDegenerateV H 2 → IsOneEdgeFromTwoDegV H → H.maxDegree ≤ 4 → HasTwoLF H) :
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
    obtain ⟨p, w, v1, v2, hp4, hw4, hv1, hv2, hpv1, hwv1, hpv2, hwv2, h12, hpw, hn_pw, _⟩ :=
      exists_induced_twinC4_of_min hmin
    have hsp := twinC4_tri_isSparse23V hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    have hnd := twinC4_tri_not_isDegenerateV_two hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    have hd2_1 := twinC4_tri_isOneEdgeFromTwoDegV hmin hpv2 hwv2 hpw hn_pw
    have hmx := twinC4_tri_maxDegree_le_four hmin hp4 hw4 hpv2 hwv2
    exact twinC4_tri_not_hasTwoLF hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      (hd2 _ (twinC4TriGraph H hpv2.ne hwv2.ne) hsp hnd hd2_1 hmx)

end D2OneReduction

section TraceabilityOfTightGraphs

def HasHamPath {V : Type} [Fintype V] (H : SimpleGraph V) : Prop :=
  ∃ (f : Fin (Fintype.card V) ≃ V),
    ∀ (i : ℕ) (hi : i + 1 < Fintype.card V), H.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)

private lemma walk_adj_of_consecutive {V : Type} {G : SimpleGraph V} {u w : V}
    (p : G.Walk u w) (i : ℕ) (hi : i + 1 < p.support.length) :
    G.Adj (p.support[i]'(by omega)) (p.support[i + 1]'hi) := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons a b c hab q ih =>
    cases i with
    | zero =>
      simpa [Walk.support_getElem_zero] using hab
    | succ k =>
      simp only [Walk.support_cons, List.getElem_cons_succ]
      exact ih k (by simpa using hi)

private lemma internal_has_two_support_nbrs {V : Type} {G : SimpleGraph V} {u w : V}
    (p : G.Walk u w) (hp : p.IsPath) {x : V}
    (hx : x ∈ p.support) (hxu : x ≠ u) (hxw : x ≠ w) :
    ∃ a ∈ p.support, ∃ b ∈ p.support, a ≠ b ∧ G.Adj x a ∧ G.Adj x b := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact False.elim (hxu hx)
  | @cons a b c hab q ih =>
    have hpq : q.IsPath := hp.of_cons
    have ha_not : a ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact False.elim (hxu rfl)
    · by_cases hxb : x = b
      · subst hxb
        cases q with
        | nil => exact False.elim (hxw rfl)
        | @cons b' z c' hbz q' =>
          have hz_in : z ∈ (Walk.cons hbz q').support := by
            simp only [Walk.support_cons, List.mem_cons]
            exact Or.inr q'.start_mem_support
          have haz : a ≠ z := fun h => ha_not (h ▸ hz_in)
          refine ⟨a, List.mem_cons_self, z, List.mem_cons_of_mem a hz_in, haz, hab.symm, hbz⟩
      · obtain ⟨u1, hu1, u2, hu2, hne, ha1, ha2⟩ := ih hpq hxq hxb hxw
        exact ⟨u1, List.mem_cons_of_mem a hu1, u2, List.mem_cons_of_mem a hu2, hne, ha1, ha2⟩

theorem exists_hamPath_of_acyclic_maxDeg2_card_edges {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj]
    (hcard2 : 2 ≤ Fintype.card V) (hF : F.IsAcyclic)
    (hdeg : ∀ v : V, F.degree v ≤ 2)
    (hedges : F.edgeFinset.card = Fintype.card V - 1) :
    HasHamPath F := by
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, w, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length F
  let S : Finset V := p.support.toFinset
  have huS : u ∈ S := List.mem_toFinset.mpr p.start_mem_support
  have hS_closed : ∀ x ∈ S, ∀ y : V, F.Adj x y → y ∈ S := by
    intro x hx y hadj
    by_contra hyS
    have hy_not : y ∉ p.support := fun h => hyS (List.mem_toFinset.mpr h)
    have hx_sup : x ∈ p.support := List.mem_toFinset.mp hx
    by_cases hxu : x = u
    · subst hxu
      let q := Walk.cons hadj.symm p
      have hq : q.IsPath := Walk.IsPath.cons hp hy_not
      have hlen := hmax y w q hq
      simp only [q, Walk.length_cons] at hlen
      omega
    · by_cases hxw : x = w
      · subst hxw
        have hprev_path : p.reverse.IsPath := by
          rw [Walk.isPath_def, Walk.support_reverse, List.nodup_reverse]
          exact hp.support_nodup
        have hy_rev : y ∉ p.reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse]
          exact hy_not
        let q := Walk.cons hadj.symm p.reverse
        have hq : q.IsPath := Walk.IsPath.cons hprev_path hy_rev
        have hlen := hmax y u q hq
        simp only [q, Walk.length_cons, Walk.length_reverse] at hlen
        omega
      · obtain ⟨a, ha, b, hb, hab, hxa, hxb⟩ := internal_has_two_support_nbrs p hp hx_sup hxu hxw
        have ha_S : a ∈ S := List.mem_toFinset.mpr ha
        have hb_S : b ∈ S := List.mem_toFinset.mpr hb
        have hya : y ≠ a := fun h => hyS (h ▸ ha_S)
        have hyb : y ≠ b := fun h => hyS (h ▸ hb_S)
        have hsub : ({a, b, y} : Finset V) ⊆ F.neighborFinset x := by
          intro z hz
          rw [mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hxa
          · exact hxb
          · exact hadj
        have h3 : ({a, b, y} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · exact Finset.notMem_singleton.mpr hyb.symm
          · simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl)
            · exact hab rfl
            · exact hya.symm rfl
        have hle := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree, h3] at hle
        have hd := hdeg x
        omega
  have hSuniv : S = Finset.univ := by
    by_contra hne
    let T : Finset V := Finset.univ \ S
    have hTne : T.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hT0
      apply hne
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hT0] at this
      exact Finset.notMem_empty x this
    have hST_card : S.card + T.card = Fintype.card V := by
      have hd : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro z hz1 hzT
        exact (Finset.mem_sdiff.mp hzT).2 hz1
      have hu : S ∪ T = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]
    have hpart : F.edgeFinset.card = inducedEdgeCount F S + inducedEdgeCount F T := by
      let ES := F.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S)
      let ET := F.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ T)
      have hdisj : Disjoint ES ET := by
        rw [Finset.disjoint_left]
        intro e heS heT
        induction e using Sym2.ind with | _ x y =>
        have hxS : x ∈ S := (Finset.mem_filter.mp heS).2 x (Sym2.mem_mk_left x y)
        have hxT : x ∈ T := (Finset.mem_filter.mp heT).2 x (Sym2.mem_mk_left x y)
        exact (Finset.mem_sdiff.mp hxT).2 hxS
      have hunion : ES ∪ ET = F.edgeFinset := by
        ext e
        induction e using Sym2.ind with | _ x y =>
        simp only [ES, ET, Finset.mem_union, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro hadj
          by_cases hx : x ∈ S
          · refine Or.inl ⟨hadj, fun z hz => ?_⟩
            rcases Sym2.mem_iff.mp hz with hzx | hzy
            · exact hzx ▸ hx
            · exact hzy ▸ hS_closed x hx y hadj
          · refine Or.inr ⟨hadj, fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩⟩
            rcases Sym2.mem_iff.mp hz with hzx | hzy
            · exact hzx ▸ hx
            · intro hyS
              exact hx (hS_closed y (hzy ▸ hyS) x hadj.symm)
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion] at hc
      exact hc
    have hS1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
    have hT1 : 1 ≤ T.card := Finset.card_pos.mpr hTne
    have hbS := inducedEdgeCount_le_of_isAcyclic F hF hS1
    have hbT := inducedEdgeCount_le_of_isAcyclic F hF hT1
    omega
  have hlen : p.support.length = Fintype.card V := by
    have hc : S.card = p.support.length := List.toFinset_card_of_nodup hp.support_nodup
    rw [hSuniv, Finset.card_univ] at hc
    exact hc.symm
  let g : Fin (Fintype.card V) → V := fun i => p.support[i.1]'(by rw [hlen]; exact i.2)
  have hg_inj : Function.Injective g := by
    intro i j hij
    have heq : (⟨i.1, by rw [hlen]; exact i.2⟩ : Fin p.support.length) =
        ⟨j.1, by rw [hlen]; exact j.2⟩ :=
      List.nodup_iff_injective_getElem.mp hp.support_nodup hij
    exact Fin.ext (@congrArg (Fin p.support.length) ℕ _ _ Fin.val heq)
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp⟩
  let f : Fin (Fintype.card V) ≃ V := Equiv.ofBijective g hg_bij
  refine ⟨f, fun i hi => ?_⟩
  change F.Adj (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩)
  exact walk_adj_of_consecutive p i (by rw [hlen]; exact hi)

theorem exists_hamPath_of_hasTwoLF_tight {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hcard2 : 2 ≤ Fintype.card V) (hedges : H.edgeFinset.card = 2 * Fintype.card V - 3)
    (hlf : HasTwoLF H) : HasHamPath H := by
  obtain ⟨c, hc⟩ := hlf
  have hdeg0 : ∀ v : V, (colorClassV H c 0).degree v ≤ 2 := by
    intro v
    have hnc := (hc 0).2 v
    rw [Set.ncard_eq_toFinset_card'] at hnc
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    simpa [SimpleGraph.neighborFinset] using hnc
  have hdeg1 : ∀ v : V, (colorClassV H c 1).degree v ≤ 2 := by
    intro v
    have hnc := (hc 1).2 v
    rw [Set.ncard_eq_toFinset_card'] at hnc
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    simpa [SimpleGraph.neighborFinset] using hnc
  have hadd := inducedEdgeCount_colorClassV_add H c Finset.univ 0
  have huniv_H : inducedEdgeCount H Finset.univ = H.edgeFinset.card := by
    dsimp [inducedEdgeCount]; simp
  have huniv_0 : inducedEdgeCount (colorClassV H c 0) Finset.univ =
      (colorClassV H c 0).edgeFinset.card := by
    dsimp [inducedEdgeCount]; simp
  have huniv_1 : inducedEdgeCount (colorClassV H c 1) Finset.univ =
      (colorClassV H c 1).edgeFinset.card := by
    dsimp [inducedEdgeCount]; simp
  have hb0 := inducedEdgeCount_le_of_isAcyclic (colorClassV H c 0) (hc 0).1 (S := Finset.univ)
    (by rw [Finset.card_univ]; omega)
  have hb1 := inducedEdgeCount_le_of_isAcyclic (colorClassV H c 1) (hc 1).1 (S := Finset.univ)
    (by rw [Finset.card_univ]; omega)
  have h10 : (1 : Fin 2) - 0 = 1 := rfl
  rw [huniv_H, huniv_0, h10, huniv_1] at hadd
  rw [huniv_0, Finset.card_univ] at hb0
  rw [huniv_1, Finset.card_univ] at hb1
  by_cases hfull0 : (colorClassV H c 0).edgeFinset.card = Fintype.card V - 1
  · obtain ⟨f, hf⟩ := exists_hamPath_of_acyclic_maxDeg2_card_edges
      (colorClassV H c 0) hcard2 (hc 0).1 hdeg0 hfull0
    exact ⟨f, fun i hi => colorClassV_le H c 0 (hf i hi)⟩
  · have hfull1 : (colorClassV H c 1).edgeFinset.card = Fintype.card V - 1 := by omega
    obtain ⟨f, hf⟩ := exists_hamPath_of_acyclic_maxDeg2_card_edges
      (colorClassV H c 1) hcard2 (hc 1).1 hdeg1 hfull1
    exact ⟨f, fun i hi => colorClassV_le H c 1 (hf i hi)⟩

end TraceabilityOfTightGraphs

section LineGraphSparsity

def lineGraph {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph {e : Sym2 V // e ∈ G.edgeFinset} where
  Adj e1 e2 := e1 ≠ e2 ∧ ∃ v : V, v ∈ e1.1 ∧ v ∈ e2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hv => ⟨hv.2, hv.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelLineGraph {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (lineGraph G).Adj := fun e1 e2 =>
  if h : e1 ≠ e2 ∧ ∃ v : V, v ∈ e1.1 ∧ v ∈ e2.1 then
    isTrue h
  else
    isFalse h

def IsThreeVertexConn {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  4 ≤ Fintype.card V ∧
    ∀ (B : Finset V), B.card ≤ 2 → ∀ (u v : V) (hu : u ∉ B) (hv : v ∉ B),
      (G.induce {x : V | x ∉ B}).Reachable ⟨u, hu⟩ ⟨v, hv⟩

def deleteEdgeFinset {W : Type} [DecidableEq W]
    (G : SimpleGraph W) (M : Finset (Sym2 W)) : SimpleGraph W where
  Adj x y := G.Adj x y ∧ s(x, y) ∉ M
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance instDecidableRelDeleteEdgeFinset {W : Type} [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (M : Finset (Sym2 W)) :
    DecidableRel (deleteEdgeFinset G M).Adj := fun x y =>
  if h : G.Adj x y ∧ s(x, y) ∉ M then isTrue h else isFalse h

def IsEdgeMatching {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (M : Finset (Sym2 W)) : Prop :=
  M ⊆ G.edgeFinset ∧
    ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → ∀ x : W, ¬ (x ∈ e1 ∧ x ∈ e2)

private lemma sym2_eq_mk_of_mem_ne {V : Type} {e : Sym2 V} {u v : V}
    (hu : u ∈ e) (hv : v ∈ e) (hne : u ≠ v) : e = s(u, v) := by
  induction e using Sym2.ind with | _ a b =>
  simp only [Sym2.mem_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact False.elim (hne rfl)
  · rfl
  · exact Sym2.eq_swap
  · exact False.elim (hne rfl)

lemma lineGraph_degree_four {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3)
    (e : {e : Sym2 V // e ∈ G.edgeFinset}) :
    (lineGraph G).degree e = 4 := by
  rcases e with ⟨ee, hee⟩
  induction ee using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := (mem_edgeSet G).mp ((mem_edgeFinset).mp hee)
  have hne : u ≠ v := huv.ne
  let A : Finset {e : Sym2 V // e ∈ G.edgeFinset} :=
    ((G.neighborFinset u).erase v).attach.map
      ⟨fun x => ⟨s(u, x.1), (mem_edgeFinset).mpr ((mem_edgeSet G).mpr
        ((mem_neighborFinset G u x.1).mp (Finset.mem_erase.mp x.2).2))⟩,
        by
          rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
          have heq := congrArg Subtype.val hxy
          dsimp at heq
          rw [Sym2.eq_iff] at heq
          have hx_ne : x ≠ u := ((mem_neighborFinset G u x).mp (Finset.mem_erase.mp hx).2).ne.symm
          rcases heq with ⟨_, rfl⟩ | ⟨_, hxu⟩
          · rfl
          · exact False.elim (hx_ne hxu)⟩
  let B : Finset {e : Sym2 V // e ∈ G.edgeFinset} :=
    ((G.neighborFinset v).erase u).attach.map
      ⟨fun x => ⟨s(v, x.1), (mem_edgeFinset).mpr ((mem_edgeSet G).mpr
        ((mem_neighborFinset G v x.1).mp (Finset.mem_erase.mp x.2).2))⟩,
        by
          rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
          have heq := congrArg Subtype.val hxy
          dsimp at heq
          rw [Sym2.eq_iff] at heq
          have hx_ne : x ≠ v := ((mem_neighborFinset G v x).mp (Finset.mem_erase.mp hx).2).ne.symm
          rcases heq with ⟨_, rfl⟩ | ⟨_, hxv⟩
          · rfl
          · exact False.elim (hx_ne hxv)⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    rcases Finset.mem_map.mp hzA with ⟨⟨x, hx⟩, _, rfl⟩
    rcases Finset.mem_map.mp hzB with ⟨⟨y, hy⟩, _, hyz⟩
    have heq : s(v, y) = s(u, x) := congrArg Subtype.val hyz
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact (Finset.mem_erase.mp hy).1 rfl
  have hnbr : (lineGraph G).neighborFinset ⟨s(u, v), hee⟩ = A ∪ B := by
    ext z
    rw [mem_neighborFinset, Finset.mem_union]
    constructor
    · rcases z with ⟨zz, hzz⟩
      rintro ⟨hzne, w, hw1, hw2⟩
      simp only [Sym2.mem_iff] at hw1
      rcases hw1 with rfl | rfl
      · refine Or.inl (Finset.mem_map.mpr ?_)
        induction zz using Sym2.ind with | _ x1 x2 =>
        have hadj : G.Adj x1 x2 := (mem_edgeSet G).mp ((mem_edgeFinset).mp hzz)
        simp only [Sym2.mem_iff] at hw2
        rcases hw2 with rfl | rfl
        · have hx2v : x2 ≠ v := by
            intro hvx
            subst hvx
            exact hzne rfl
          refine ⟨⟨x2, Finset.mem_erase.mpr ⟨hx2v, (mem_neighborFinset G _ _).mpr hadj⟩⟩,
            Finset.mem_attach _ _, Subtype.ext rfl⟩
        · have hx1v : x1 ≠ v := by
            intro hvx
            subst hvx
            exact hzne (Subtype.ext Sym2.eq_swap)
          refine ⟨⟨x1, Finset.mem_erase.mpr ⟨hx1v, (mem_neighborFinset G _ _).mpr hadj.symm⟩⟩,
            Finset.mem_attach _ _, Subtype.ext Sym2.eq_swap⟩
      · refine Or.inr (Finset.mem_map.mpr ?_)
        induction zz using Sym2.ind with | _ x1 x2 =>
        have hadj : G.Adj x1 x2 := (mem_edgeSet G).mp ((mem_edgeFinset).mp hzz)
        simp only [Sym2.mem_iff] at hw2
        rcases hw2 with rfl | rfl
        · have hx2u : x2 ≠ u := by
            intro hux
            subst hux
            exact hzne (Subtype.ext Sym2.eq_swap)
          refine ⟨⟨x2, Finset.mem_erase.mpr ⟨hx2u, (mem_neighborFinset G _ _).mpr hadj⟩⟩,
            Finset.mem_attach _ _, Subtype.ext rfl⟩
        · have hx1u : x1 ≠ u := by
            intro hux
            subst hux
            exact hzne rfl
          refine ⟨⟨x1, Finset.mem_erase.mpr ⟨hx1u, (mem_neighborFinset G _ _).mpr hadj.symm⟩⟩,
            Finset.mem_attach _ _, Subtype.ext Sym2.eq_swap⟩
    · rintro (hzA | hzB)
      · rcases Finset.mem_map.mp hzA with ⟨⟨x, hx⟩, _, rfl⟩
        have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
        refine ⟨fun heq => hxv ?_, u, Sym2.mem_mk_left u v, Sym2.mem_mk_left u x⟩
        have hv1 : s(u, v) = s(u, x) := congrArg Subtype.val heq
        rw [Sym2.eq_iff] at hv1
        rcases hv1 with ⟨_, hvx⟩ | ⟨_, hvu⟩
        · exact hvx.symm
        · exact False.elim (hne hvu.symm)
      · rcases Finset.mem_map.mp hzB with ⟨⟨x, hx⟩, _, rfl⟩
        have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
        refine ⟨fun heq => hxu ?_, v, Sym2.mem_mk_right u v, Sym2.mem_mk_left v x⟩
        have hv1 : s(u, v) = s(v, x) := congrArg Subtype.val heq
        rw [Sym2.eq_iff] at hv1
        rcases hv1 with ⟨huv', _⟩ | ⟨hux', _⟩
        · exact False.elim (hne huv')
        · exact hux'.symm
  have hAcard : A.card = 2 := by
    rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem ((mem_neighborFinset G u v).mpr huv),
      SimpleGraph.card_neighborFinset_eq_degree, hreg u]
  have hBcard : B.card = 2 := by
    rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem ((mem_neighborFinset G v u).mpr huv.symm),
      SimpleGraph.card_neighborFinset_eq_degree, hreg v]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_union_of_disjoint hdisj, hAcard, hBcard]

lemma lineGraph_edgeFinset_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) :
    (lineGraph G).edgeFinset.card = 2 * G.edgeFinset.card ∧
      2 * G.edgeFinset.card = 3 * Fintype.card V := by
  have hG : 2 * G.edgeFinset.card = 3 * Fintype.card V := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hconst : ∑ _v : V, 3 = 2 * G.edgeFinset.card := by
      calc ∑ _v : V, 3 = ∑ v : V, G.degree v := Finset.sum_congr rfl fun v _ => (hreg v).symm
      _ = 2 * G.edgeFinset.card := hsum
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hconst
    omega
  have hLG : (lineGraph G).edgeFinset.card = 2 * G.edgeFinset.card := by
    have hsum := (lineGraph G).sum_degrees_eq_twice_card_edges
    have hconst : ∑ _e : {e : Sym2 V // e ∈ G.edgeFinset}, 4 = 2 * (lineGraph G).edgeFinset.card := by
      calc ∑ _e, 4 = ∑ e, (lineGraph G).degree e :=
            Finset.sum_congr rfl fun e _ => (lineGraph_degree_four G hreg e).symm
      _ = 2 * (lineGraph G).edgeFinset.card := hsum
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hconst
    omega
  exact ⟨hLG, hG⟩

private lemma inducedEdgeCount_eq_induce_card {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) :
    inducedEdgeCount G S = (G.induce (S : Set W)).edgeFinset.card := by
  by_cases hS : S.Nonempty
  · obtain ⟨w0, hw0⟩ := hS
    dsimp [inducedEdgeCount]
    refine Finset.card_bij (fun e _ =>
        Sym2.map (fun x : W => if hx : x ∈ S then (⟨x, hx⟩ : {z : W // z ∈ (S : Set W)})
          else ⟨w0, hw0⟩) e)
      ?_ ?_ ?_
    · intro e he
      induction e using Sym2.ind with | _ x y =>
      simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
      have hx : x ∈ S := he.2 x (Sym2.mem_mk_left x y)
      have hy : y ∈ S := he.2 y (Sym2.mem_mk_right x y)
      simp only [Sym2.map_mk, dif_pos hx, dif_pos hy, mem_edgeFinset, mem_edgeSet, induce_adj]
      exact he.1
    · intro e1 he1 e2 he2 hmap
      induction e1 using Sym2.ind with | _ x1 y1 =>
      induction e2 using Sym2.ind with | _ x2 y2 =>
      simp only [Finset.mem_filter] at he1 he2
      have hx1 : x1 ∈ S := he1.2 x1 (Sym2.mem_mk_left x1 y1)
      have hy1 : y1 ∈ S := he1.2 y1 (Sym2.mem_mk_right x1 y1)
      have hx2 : x2 ∈ S := he2.2 x2 (Sym2.mem_mk_left x2 y2)
      have hy2 : y2 ∈ S := he2.2 y2 (Sym2.mem_mk_right x2 y2)
      simp only [Sym2.map_mk, dif_pos hx1, dif_pos hy1, dif_pos hx2, dif_pos hy2,
        Sym2.eq_iff, Subtype.mk.injEq] at hmap ⊢
      exact hmap
    · intro e' he'
      induction e' using Sym2.ind with | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, induce_adj] at he'
      refine ⟨s(x.1, y.1), Finset.mem_filter.mpr
        ⟨(mem_edgeFinset).mpr ((mem_edgeSet G).mpr he'), ?_⟩, ?_⟩
      · intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact x.2
        · exact y.2
      · simp only [Sym2.map_mk, dif_pos x.2, dif_pos y.2, Subtype.coe_eta]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    rw [inducedEdgeCount_eq_zero_of_card_le_one G (S := ∅) (by simp)]
    symm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e _
    induction e using Sym2.ind with | _ x _ =>
    exact Finset.notMem_empty x.1 x.2

private lemma sum_filter_adj_eq_twice_inducedEdgeCount {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) :
    ∑ x ∈ S, (S.filter (G.Adj x)).card = 2 * inducedEdgeCount G S := by
  rw [inducedEdgeCount_eq_induce_card, ← (G.induce (S : Set W)).sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_attach (s := S)]
  have heq : (∑ x : {z : W // z ∈ (S : Set W)}, (G.induce (S : Set W)).degree x) =
      ∑ x ∈ S.attach, (G.induce (S : Set W)).degree ⟨x.1, x.2⟩ := by
    refine Finset.sum_bij (fun x _ => ⟨x.1, x.2⟩) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_attach S ⟨x.1, x.2⟩
    · intro a _ b _ h; ext; exact congrArg Subtype.val h
    · intro b _; exact ⟨⟨b.1, b.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro x _; rfl
  rw [heq]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y hy => ⟨y, (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
  · intro y hy
    rw [mem_neighborFinset, induce_adj]
    exact (Finset.mem_filter.mp hy).2
  · intro y1 _ y2 _ h; exact congrArg Subtype.val h
  · intro y hy
    rw [mem_neighborFinset, induce_adj] at hy
    exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hy⟩, Subtype.ext rfl⟩

private lemma lineGraph_cut_eq_twice_boundary {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ v : V, G.degree v = 3)
    (S : Finset {e : Sym2 V // e ∈ G.edgeFinset}) :
    2 * inducedEdgeCount (lineGraph G) S +
      ((S ×ˢ (Finset.univ \ S)).filter (fun p => (lineGraph G).Adj p.1 p.2)).card =
      4 * S.card := by
  let W := {e : Sym2 V // e ∈ G.edgeFinset}
  let LG := lineGraph G
  let Cut := (S ×ˢ (Finset.univ \ S)).filter (fun p => LG.Adj p.1 p.2)
  have hcut_eq : Cut.card = ∑ e1 ∈ S, ((Finset.univ \ S).filter (LG.Adj e1)).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_congr rfl fun e1 _ => Finset.card_eq_sum_ones _]
    have hbij : Cut.card = (S.sigma (fun e1 => (Finset.univ \ S).filter (LG.Adj e1))).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hadj⟩
        rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
        exact Finset.mem_sigma.mpr ⟨hp1, Finset.mem_filter.mpr ⟨hp2, hadj⟩⟩
      · intro a _ b _ h
        have h1 : a.1 = b.1 := congrArg Sigma.fst h
        have h2 : a.2 = b.2 := by cases a; cases b; cases h; rfl
        exact Prod.ext h1 h2
      · intro q hq
        rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
        rcases Finset.mem_filter.mp hq2 with ⟨hq2', hadj⟩
        exact ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq1, hq2'⟩, hadj⟩, rfl⟩
    rw [Finset.card_sigma] at hbij
    simp only [Finset.card_eq_sum_ones] at hbij ⊢
    exact hbij
  have hsum4 : ∑ e1 ∈ S, 4 = 4 * S.card := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsum4, hcut_eq, ← sum_filter_adj_eq_twice_inducedEdgeCount LG S, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e1 _ => ?_
  have hdisj : Disjoint (S.filter (LG.Adj e1)) ((Finset.univ \ S).filter (LG.Adj e1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_filter.mp hx1).1
  have hunion : S.filter (LG.Adj e1) ∪ (Finset.univ \ S).filter (LG.Adj e1) = LG.neighborFinset e1 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and, mem_neighborFinset]
    tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion, SimpleGraph.card_neighborFinset_eq_degree,
    lineGraph_degree_four G hreg e1]

private lemma lineGraph_cut_card_eq_twice_vbdry {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ v : V, G.degree v = 3)
    (S : Finset {e : Sym2 V // e ∈ G.edgeFinset}) :
    ((S ×ˢ (Finset.univ \ S)).filter (fun p => (lineGraph G).Adj p.1 p.2)).card =
      2 * (Finset.univ.filter (fun v : V =>
        (∃ e1 ∈ S, v ∈ e1.1) ∧ (∃ e2 ∉ S, v ∈ e2.1))).card := by
  let W := {e : Sym2 V // e ∈ G.edgeFinset}
  let LG := lineGraph G
  let Cut := (S ×ˢ (Finset.univ \ S)).filter (fun p => LG.Adj p.1 p.2)
  let B : Finset V := Finset.univ.filter (fun v : V =>
    (∃ e1 ∈ S, v ∈ e1.1) ∧ (∃ e2 ∉ S, v ∈ e2.1))
  let fiber := fun v : V => Cut.filter (fun p => v ∈ p.1.1 ∧ v ∈ p.2.1)
  have hpart : Cut.card = ∑ v ∈ B, (fiber v).card := by
    have hdisj : (B : Set V).PairwiseDisjoint fiber := by
      intro v1 _ v2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hpa := (Finset.mem_filter.mp hp1).1
      have hadj : p.1 ≠ p.2 := (Finset.mem_filter.mp hpa).2.1
      have hv1 := (Finset.mem_filter.mp hp1).2
      have hv2 := (Finset.mem_filter.mp hp2).2
      have he1 : p.1.1 = s(v1, v2) := sym2_eq_mk_of_mem_ne hv1.1 hv2.1 hne
      have he2 : p.2.1 = s(v1, v2) := sym2_eq_mk_of_mem_ne hv1.2 hv2.2 hne
      exact hadj (Subtype.ext (he1.trans he2.symm))
    have hbiu : B.biUnion fiber = Cut := by
      ext p
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨v, _, hv⟩
        exact (Finset.mem_filter.mp hv).1
      · intro hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, _, v, hv1, hv2⟩
        rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
        have hp2' : p.2 ∉ S := (Finset.mem_sdiff.mp hp2).2
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨p.1, hp1, hv1⟩, ⟨p.2, hp2', hv2⟩⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨hp, hv1, hv2⟩
    rw [← hbiu, Finset.card_biUnion hdisj]
  have hfib2 : ∀ v ∈ B, (fiber v).card = 2 := by
    intro v hvB
    let Inc : Finset W := (G.neighborFinset v).attach.map
      ⟨fun x => ⟨s(v, x.1), (mem_edgeFinset).mpr ((mem_edgeSet G).mpr
        ((mem_neighborFinset G v x.1).mp x.2))⟩,
        by
          rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
          have heq := congrArg Subtype.val hxy
          dsimp at heq
          rw [Sym2.eq_iff] at heq
          have hxne : x ≠ v := ((mem_neighborFinset G v x).mp hx).ne.symm
          rcases heq with ⟨_, rfl⟩ | ⟨_, hxv⟩
          · rfl
          · exact False.elim (hxne hxv)⟩
    have hInc_card : Inc.card = 3 := by
      rw [Finset.card_map, Finset.card_attach, SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    have hv_mem_Inc : ∀ e : W, v ∈ e.1 ↔ e ∈ Inc := by
      rintro ⟨ee, hee⟩
      induction ee using Sym2.ind with | _ a b =>
      have hadj : G.Adj a b := (mem_edgeSet G).mp ((mem_edgeFinset).mp hee)
      constructor
      · intro hv
        simp only [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_map.mpr ⟨⟨b, (mem_neighborFinset G _ _).mpr hadj⟩,
            Finset.mem_attach _ _, Subtype.ext rfl⟩
        · exact Finset.mem_map.mpr ⟨⟨a, (mem_neighborFinset G _ _).mpr hadj.symm⟩,
            Finset.mem_attach _ _, Subtype.ext Sym2.eq_swap⟩
      · intro hInc
        rcases Finset.mem_map.mp hInc with ⟨⟨x, _⟩, _, hxe⟩
        change v ∈ s(a, b)
        have hval : s(v, x) = s(a, b) := congrArg Subtype.val hxe
        rw [← hval]
        exact Sym2.mem_mk_left v x
    let I1 := Inc.filter (fun e => e ∈ S)
    let I2 := Inc.filter (fun e => e ∉ S)
    have hdisjI : Disjoint I1 I2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hI_add : I1.card + I2.card = 3 := by
      rw [← Finset.card_union_of_disjoint hdisjI]
      have hu : I1 ∪ I2 = Inc := by
        ext e; simp only [I1, I2, Finset.mem_union, Finset.mem_filter]; tauto
      rw [hu, hInc_card]
    rcases (Finset.mem_filter.mp hvB).2 with ⟨⟨e1, he1S, hv1⟩, ⟨e2, he2S, hv2⟩⟩
    have hI1_pos : 1 ≤ I1.card := Finset.card_pos.mpr
      ⟨e1, Finset.mem_filter.mpr ⟨(hv_mem_Inc e1).mp hv1, he1S⟩⟩
    have hI2_pos : 1 ≤ I2.card := Finset.card_pos.mpr
      ⟨e2, Finset.mem_filter.mpr ⟨(hv_mem_Inc e2).mp hv2, he2S⟩⟩
    have hfib_prod : fiber v = I1 ×ˢ I2 := by
      ext p
      simp only [fiber, Cut, I1, I2, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hp1, hp2⟩, _⟩, hv_1, hv_2⟩
        exact ⟨⟨(hv_mem_Inc p.1).mp hv_1, hp1⟩, ⟨(hv_mem_Inc p.2).mp hv_2, hp2⟩⟩
      · rintro ⟨⟨hInc1, hp1⟩, ⟨hInc2, hp2⟩⟩
        have hv_1 : v ∈ p.1.1 := (hv_mem_Inc p.1).mpr hInc1
        have hv_2 : v ∈ p.2.1 := (hv_mem_Inc p.2).mpr hInc2
        have hne : p.1 ≠ p.2 := fun h => hp2 (h ▸ hp1)
        exact ⟨⟨⟨hp1, hp2⟩, hne, v, hv_1, hv_2⟩, hv_1, hv_2⟩
    rw [hfib_prod, Finset.card_product]
    have hcases : I1.card = 1 ∨ I1.card = 2 := by omega
    rcases hcases with h | h <;> (rw [h]; omega)
  rw [hpart, Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma walk_induce_uniform_side {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset {e : Sym2 V // e ∈ G.edgeFinset})
    (B : Finset V)
    (hB : B = Finset.univ.filter (fun v : V =>
      (∃ e1 ∈ S, v ∈ e1.1) ∧ (∃ e2 ∉ S, v ∈ e2.1)))
    {x y : {z : V // z ∈ ({z : V | z ∉ B} : Set V)}}
    (p : (G.induce ({z : V | z ∉ B} : Set V)).Walk x y)
    {ex : {e : Sym2 V // e ∈ G.edgeFinset}} (hexS : ex ∈ S) (hx : x.1 ∈ ex.1) :
    ∀ {ey : {e : Sym2 V // e ∈ G.edgeFinset}}, y.1 ∈ ey.1 → ey ∈ S := by
  have hside : ∀ {z : V}, z ∉ B →
      ∀ {e1 e2 : {e : Sym2 V // e ∈ G.edgeFinset}},
      z ∈ e1.1 → z ∈ e2.1 → e1 ∈ S → e2 ∈ S := by
    intro z hz e1 e2 hz1 hz2 he1S
    by_contra he2S
    apply hz
    rw [hB]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨e1, he1S, hz1⟩, ⟨e2, he2S, hz2⟩⟩
  induction p generalizing ex with
  | @nil a =>
    intro ey hy
    exact hside a.2 hx hy hexS
  | @cons a b c hab q ih =>
    intro ey hy
    have hG_ab : G.Adj a.1 b.1 := hab
    let e_ab : {e : Sym2 V // e ∈ G.edgeFinset} :=
      ⟨s(a.1, b.1), (mem_edgeFinset).mpr ((mem_edgeSet G).mpr hG_ab)⟩
    have he_ab_S : e_ab ∈ S :=
      hside a.2 hx (Sym2.mem_mk_left a.1 b.1) hexS
    exact ih he_ab_S (Sym2.mem_mk_right a.1 b.1) hy

private lemma exists_edge_endpoint_not_in_B {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset {e : Sym2 V // e ∈ G.edgeFinset}) (hT2 : 2 ≤ T.card)
    (B : Finset V) (hB2 : B.card ≤ 2) :
    ∃ e ∈ T, ∃ x : V, x ∈ e.1 ∧ x ∉ B := by
  by_contra hnone
  push Not at hnone
  have hsub : T ⊆ (G.edgeFinset.attach).filter (fun e => ∀ z ∈ e.1, z ∈ B) := by
    intro e heT
    exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, fun z hz => hnone e heT z hz⟩
  have hfilter_card : ((G.edgeFinset.attach).filter (fun e => ∀ z ∈ e.1, z ∈ B)).card ≤
      inducedEdgeCount G B := by
    dsimp [inducedEdgeCount]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨_, hall⟩
      exact Finset.mem_filter.mpr ⟨e.2, hall⟩
    · intro a _ b _ h; exact Subtype.ext h
  have hle1 : inducedEdgeCount G B ≤ 1 := by
    by_cases hB0 : B.card ≤ 1
    · exact (inducedEdgeCount_eq_zero_of_card_le_one G hB0).trans_le (by omega)
    · exact inducedEdgeCount_le_one_of_card_eq_two G (by omega)
  have hTc := (Finset.card_le_card hsub).trans hfilter_card
  omega

private lemma deleteEdgeFinset_edgeFinset {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (M : Finset (Sym2 W)) :
    (deleteEdgeFinset G M).edgeFinset = G.edgeFinset \ M := by
  ext e
  induction e using Sym2.ind with | _ x y =>
  simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_sdiff]
  rfl

private lemma deleteEdgeFinset_matching_deg {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (M : Finset (Sym2 W))
    (hM : IsEdgeMatching G M) (e : W) :
    G.degree e - 1 ≤ (deleteEdgeFinset G M).degree e ∧
      (deleteEdgeFinset G M).degree e ≤ G.degree e := by
  let H := deleteEdgeFinset G M
  have hsub : H.neighborFinset e ⊆ G.neighborFinset e := by
    intro x hx
    rw [mem_neighborFinset] at hx ⊢
    exact hx.1
  have hle : H.degree e ≤ G.degree e := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  have hdiff_le : (G.neighborFinset e \ H.neighborFinset e).card ≤ 1 := by
    by_contra hgt
    have h1lt : 1 < (G.neighborFinset e \ H.neighborFinset e).card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt
    rcases Finset.mem_sdiff.mp hx with ⟨hxG, hxH⟩
    rcases Finset.mem_sdiff.mp hy with ⟨hyG, hyH⟩
    rw [mem_neighborFinset] at hxG hyG hxH hyH
    have hxM : s(e, x) ∈ M := by by_contra hn; exact hxH ⟨hxG, hn⟩
    have hyM : s(e, y) ∈ M := by by_contra hn; exact hyH ⟨hyG, hn⟩
    have hne : s(e, x) ≠ s(e, y) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨hxe, _⟩
      · exact hxy rfl
      · exact hyG.ne hxe
    exact hM.2 s(e, x) hxM s(e, y) hyM hne e ⟨Sym2.mem_mk_left e x, Sym2.mem_mk_left e y⟩
  have hs := Finset.card_sdiff_add_card_inter (G.neighborFinset e) (H.neighborFinset e)
  have hinter : G.neighborFinset e ∩ H.neighborFinset e = H.neighborFinset e :=
    Finset.inter_eq_right.mpr hsub
  rw [hinter, SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hs
  change (G.neighborFinset e \ H.neighborFinset e).card + H.degree e = G.degree e at hs
  change G.degree e - 1 ≤ H.degree e ∧ H.degree e ≤ G.degree e
  exact ⟨by omega, hle⟩

private lemma lineGraph_minus_matching_sparse_N_sub_1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ v : V, G.degree v = 3)
    (M : Finset (Sym2 {e : Sym2 V // e ∈ G.edgeFinset}))
    (hM : IsEdgeMatching (lineGraph G) M) (hM3 : M.card = 3)
    (S : Finset {e : Sym2 V // e ∈ G.edgeFinset})
    (hSN1 : S.card = G.edgeFinset.card - 1) (hN2 : 2 ≤ G.edgeFinset.card) :
    inducedEdgeCount (deleteEdgeFinset (lineGraph G) M) S ≤ 2 * S.card - 3 := by
  let W := {e : Sym2 V // e ∈ G.edgeFinset}
  let LG := lineGraph G
  let H := deleteEdgeFinset LG M
  have hW_card : Fintype.card W = G.edgeFinset.card := Fintype.card_coe _
  have hcomp_card : (Finset.univ \ S).card = 1 := by
    have hc := Finset.card_sdiff_add_card_inter Finset.univ S
    simp only [Finset.univ_inter] at hc
    rw [Finset.card_univ, hW_card] at hc
    omega
  obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hcomp_card
  have hM_out : (M.filter (fun m => e0 ∈ m)).card ≤ 1 := by
    by_contra hgt
    have h1lt : 1 < (M.filter (fun m => e0 ∈ m)).card := by omega
    obtain ⟨m1, hm1, m2, hm2, hne⟩ := Finset.one_lt_card.mp h1lt
    have h1 := Finset.mem_filter.mp hm1
    have h2 := Finset.mem_filter.mp hm2
    exact hM.2 m1 h1.1 m2 h2.1 hne e0 ⟨h1.2, h2.2⟩
  let M_in := M.filter (fun m => ∀ z ∈ m, z ∈ S)
  have hM_part : M_in.card + (M.filter (fun m => e0 ∈ m)).card = M.card := by
    have hd : Disjoint M_in (M.filter (fun m => e0 ∈ m)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      exact (Finset.mem_sdiff.mp (he0 ▸ Finset.mem_singleton_self e0)).2
        ((Finset.mem_filter.mp hm1).2 e0 (Finset.mem_filter.mp hm2).2)
    have hu : M_in ∪ M.filter (fun m => e0 ∈ m) = M := by
      ext m
      simp only [M_in, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hm
        by_cases he0m : e0 ∈ m
        · exact Or.inr ⟨hm, he0m⟩
        · refine Or.inl ⟨hm, fun z hz => ?_⟩
          by_contra hzS
          have hzs : z ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩
          rw [he0, Finset.mem_singleton] at hzs
          exact he0m (hzs ▸ hz)
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hM_in_2 : 2 ≤ M_in.card := by omega
  let ES_LG := LG.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S)
  let ES_H := H.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S)
  have hsubM : M_in ⊆ ES_LG := fun m hm =>
    Finset.mem_filter.mpr ⟨hM.1 (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  have hES_eq : ES_H = ES_LG \ M_in := by
    ext e
    simp only [ES_H, ES_LG, M_in, Finset.mem_sdiff, Finset.mem_filter]
    rw [deleteEdgeFinset_edgeFinset, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨heLG, hnM⟩, hS⟩
      exact ⟨⟨heLG, hS⟩, fun hm => hnM hm.1⟩
    · rintro ⟨⟨heLG, hS⟩, hnMin⟩
      refine ⟨⟨heLG, fun hm => hnMin ⟨hm, hS⟩⟩, hS⟩
  have hES_H_card : inducedEdgeCount H S = ES_LG.card - M_in.card := by
    have hsdiff := Finset.card_sdiff_of_subset hsubM
    dsimp [inducedEdgeCount]
    change ES_H.card = ES_LG.card - M_in.card
    rw [hES_eq, hsdiff]
  have hES_LG_le : ES_LG.card ≤ 2 * G.edgeFinset.card - 4 := by
    have hS_er : S = Finset.univ.erase e0 := by
      ext x
      have hxs : x ∉ S ↔ x = e0 := by
        have hm1 : x ∈ Finset.univ \ S ↔ x ∈ ({e0} : Finset W) := by rw [he0]
        simpa [Finset.mem_sdiff, Finset.mem_singleton] using hm1
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
      constructor
      · intro hx hx0; exact (hxs.mpr hx0) hx
      · intro hne; by_contra hnx; exact hne (hxs.mp hnx)
    have her := inducedEdgeCount_erase_add LG (Finset.mem_univ e0)
    rw [← hS_er] at her
    have huniv : inducedEdgeCount LG Finset.univ = LG.edgeFinset.card := by
      dsimp [inducedEdgeCount]; simp
    have hcard_LG := (lineGraph_edgeFinset_card G hreg).1
    have hdeg_e0 : (Finset.univ.filter (LG.Adj e0)).card = 4 := by
      have hf : Finset.univ.filter (LG.Adj e0) = LG.neighborFinset e0 := by
        ext x; simp [mem_neighborFinset]
      rw [hf, SimpleGraph.card_neighborFinset_eq_degree]
      exact lineGraph_degree_four G hreg e0
    have heq_ES : ES_LG.card = inducedEdgeCount LG S := rfl
    rw [huniv, hcard_LG, hdeg_e0, ← heq_ES] at her
    omega
  rw [hES_H_card]
  omega

private lemma lineGraph_minus_matching_sparse_mid {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ v : V, G.degree v = 3)
    (h3 : IsThreeVertexConn G)
    (M : Finset (Sym2 {e : Sym2 V // e ∈ G.edgeFinset}))
    (S : Finset {e : Sym2 V // e ∈ G.edgeFinset})
    (hS2 : 2 ≤ S.card) (hSN2 : S.card ≤ G.edgeFinset.card - 2) :
    inducedEdgeCount (deleteEdgeFinset (lineGraph G) M) S ≤ 2 * S.card - 3 := by
  let W := {e : Sym2 V // e ∈ G.edgeFinset}
  let LG := lineGraph G
  let H := deleteEdgeFinset LG M
  have hW_card : Fintype.card W = G.edgeFinset.card := Fintype.card_coe _
  have hcomp2 : 2 ≤ (Finset.univ \ S).card := by
    have hc := Finset.card_sdiff_add_card_inter Finset.univ S
    simp only [Finset.univ_inter] at hc
    rw [Finset.card_univ, hW_card] at hc
    omega
  let B : Finset V := Finset.univ.filter (fun v : V =>
    (∃ e1 ∈ S, v ∈ e1.1) ∧ (∃ e2 ∉ S, v ∈ e2.1))
  have hB3 : 3 ≤ B.card := by
    by_contra hB2
    have hB2' : B.card ≤ 2 := by omega
    obtain ⟨e1, he1S, x1, hx1e, hx1B⟩ := exists_edge_endpoint_not_in_B G S hS2 B hB2'
    obtain ⟨e2, he2T, x2, hx2e, hx2B⟩ :=
      exists_edge_endpoint_not_in_B G (Finset.univ \ S) hcomp2 B hB2'
    have he2_notS : e2 ∉ S := (Finset.mem_sdiff.mp he2T).2
    have hreach := h3.2 B hB2' x1 x2 hx1B hx2B
    obtain ⟨p⟩ := hreach
    exact he2_notS (walk_induce_uniform_side G S B rfl p he1S hx1e hx2e)
  have hcut := lineGraph_cut_eq_twice_boundary G hreg S
  have hbdry := lineGraph_cut_card_eq_twice_vbdry G hreg S
  rw [hbdry] at hcut
  have hH_le_LG_cnt : inducedEdgeCount H S ≤ inducedEdgeCount LG S := by
    dsimp [inducedEdgeCount]
    refine Finset.card_le_card fun e he => ?_
    rw [Finset.mem_filter] at he ⊢
    rw [deleteEdgeFinset_edgeFinset, Finset.mem_sdiff] at he
    exact ⟨he.1.1, he.2⟩
  have hcnt_le : inducedEdgeCount (deleteEdgeFinset (lineGraph G) M) S ≤
      inducedEdgeCount (lineGraph G) S := hH_le_LG_cnt
  change 2 * inducedEdgeCount (lineGraph G) S + 2 * B.card = 4 * S.card at hcut
  omega

theorem lineGraph_3conn_cubic_minus_3matching_isSparse23 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3)
    (h3 : IsThreeVertexConn G) (h7 : 7 ≤ G.edgeFinset.card)
    (M : Finset (Sym2 {e : Sym2 V // e ∈ G.edgeFinset}))
    (hM : IsEdgeMatching (lineGraph G) M) (hM3 : M.card = 3) :
    let H := deleteEdgeFinset (lineGraph G) M
    IsSparse23V H ∧
      H.edgeFinset.card = 2 * G.edgeFinset.card - 3 ∧
      (∀ e, 3 ≤ H.degree e ∧ H.degree e ≤ 4) ∧
      ¬ IsDegenerateV H 2 ∧
      H.maxDegree = 4 := by
  let W := {e : Sym2 V // e ∈ G.edgeFinset}
  let LG := lineGraph G
  let H := deleteEdgeFinset LG M
  have hcard_LG := lineGraph_edgeFinset_card G hreg
  have hV4 : 4 ≤ Fintype.card V := h3.1
  have hW_eq : Fintype.card W = G.edgeFinset.card := Fintype.card_coe _
  have hH_edges_card : H.edgeFinset.card = 2 * G.edgeFinset.card - 3 := by
    rw [deleteEdgeFinset_edgeFinset, Finset.card_sdiff_of_subset hM.1, hcard_LG.1, hM3]
  have hH_sp : IsSparse23V H := by
    intro S hS2
    by_cases hSN : S.card = G.edgeFinset.card
    · have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hW_eq]; exact hSN)
      have hcnt : inducedEdgeCount H S = H.edgeFinset.card := by
        dsimp [inducedEdgeCount]; rw [hSuniv]; simp
      rw [hcnt, hH_edges_card, hSN]
    · by_cases hSN1 : S.card = G.edgeFinset.card - 1
      · exact lineGraph_minus_matching_sparse_N_sub_1 G hreg M hM hM3 S hSN1 (by omega)
      · have hleU : S.card ≤ G.edgeFinset.card := by
          rw [← hW_eq]; exact Finset.card_le_univ S
        exact lineGraph_minus_matching_sparse_mid G hreg h3 M S hS2 (by omega)
  have hH_deg : ∀ e : W, 3 ≤ H.degree e ∧ H.degree e ≤ 4 := by
    intro e
    have hLG4 : LG.degree e = 4 := lineGraph_degree_four G hreg e
    have hmd := deleteEdgeFinset_matching_deg LG M hM e
    rw [hLG4] at hmd
    change 4 - 1 ≤ H.degree e ∧ H.degree e ≤ 4 at hmd
    exact ⟨by omega, hmd.2⟩
  have hH_not2deg : ¬ IsDegenerateV H 2 := by
    intro hdeg
    have hne : (Finset.univ : Finset W).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, hW_eq]; omega)
    obtain ⟨e, _, he2⟩ := hdeg Finset.univ hne
    have hf_eq : Finset.univ.filter (H.Adj e) = H.neighborFinset e := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
    rw [hf_eq, SimpleGraph.card_neighborFinset_eq_degree] at he2
    have h3e := (hH_deg e).1
    omega
  have hH_max4 : H.maxDegree = 4 := by
    have hle4 : H.maxDegree ≤ 4 :=
      SimpleGraph.maxDegree_le_of_forall_degree_le H 4 fun e => (hH_deg e).2
    have hge4 : 4 ≤ H.maxDegree := by
      have hex_ge4 : ∃ e : W, H.degree e = 4 := by
        by_contra hnone
        push Not at hnone
        have hle3 : ∀ e : W, H.degree e ≤ 3 := fun e => by
          have := (hH_deg e).2
          have := hnone e
          omega
        have hsum_le : ∑ e : W, H.degree e ≤ 3 * Fintype.card W := by
          calc ∑ e : W, H.degree e ≤ ∑ _e : W, 3 := Finset.sum_le_sum fun e _ => hle3 e
          _ = 3 * Fintype.card W := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        rw [H.sum_degrees_eq_twice_card_edges, hH_edges_card, hW_eq] at hsum_le
        omega
      obtain ⟨e, he4⟩ := hex_ge4
      exact he4 ▸ H.degree_le_maxDegree e
    exact le_antisymm hle4 hge4
  exact ⟨hH_sp, hH_edges_card, hH_deg, hH_not2deg, hH_max4⟩

end LineGraphSparsity

section DominatingTrailAndCrossings

def trailEdges {V : Type} : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: t => s(a, b) :: trailEdges (b :: t)

def IsDomTrail {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : List V) : Prop :=
  L ≠ [] ∧
    (∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) (L[i + 1]'hi)) ∧
    (trailEdges L).Nodup ∧
    (∀ e ∈ G.edgeFinset, ∃ v ∈ L, v ∈ e)

def dedupAdj {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: t => if a = b then dedupAdj (b :: t) else a :: dedupAdj (b :: t)

private lemma mem_dedupAdj {α : Type} [DecidableEq α] (L : List α) {x : α} (hx : x ∈ L) :
    x ∈ dedupAdj L := by
  induction L with
  | nil => cases hx
  | cons a t ih =>
    cases t with
    | nil => simpa [dedupAdj] using hx
    | cons b r =>
      dsimp [dedupAdj]
      by_cases hab : a = b
      · rw [if_pos hab]
        apply ih
        simp only [List.mem_cons] at hx ⊢
        rcases hx with rfl | hb | hr
        · exact Or.inl hab
        · exact Or.inl hb
        · exact Or.inr hr
      · rw [if_neg hab]
        simp only [List.mem_cons] at hx ⊢
        rcases hx with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr (ih (List.mem_cons.mpr hrest))

private def subFn {α : Type} (g : ℕ → α) (start : ℕ) : ℕ → List α
  | 0 => []
  | k + 1 => g start :: subFn g (start + 1) k

private lemma dedupAdj_subFn_head_ne {α : Type} [DecidableEq α]
    (g : ℕ → α) (start k : ℕ) :
    ∃ (h : dedupAdj (subFn g start (k + 1)) ≠ []),
      (dedupAdj (subFn g start (k + 1))).head h = g start := by
  induction k generalizing start with
  | zero =>
    refine ⟨by simp [subFn, dedupAdj], ?_⟩
    simp [subFn, dedupAdj]
  | succ k ih =>
    dsimp [subFn, dedupAdj]
    by_cases heq : g start = g (start + 1)
    · rw [if_pos heq, heq]
      exact ih (start + 1)
    · rw [if_neg heq]
      exact ⟨List.cons_ne_nil _ _, rfl⟩

private def TrailSubOk {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {N : ℕ} (f : Fin N ≃ {e : Sym2 V // e ∈ G.edgeFinset})
    (start len : ℕ) (L : List V) : Prop :=
  L ≠ [] ∧
    (∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) (L[i + 1]'hi)) ∧
    (trailEdges L).Nodup ∧
    (∀ e ∈ trailEdges L,
      ∃ (j : ℕ) (hjN : j < N), start < j ∧ j < start + len ∧ e = (f ⟨j, hjN⟩).1)

private lemma trailEdges_subFn_props {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {N : ℕ} (f : Fin N ≃ {e : Sym2 V // e ∈ G.edgeFinset})
    (g : ℕ → V)
    (hstep : ∀ k (hk : k + 1 < N), k + 2 < N → g k ≠ g (k + 1) →
      s(g k, g (k + 1)) = (f ⟨k + 1, by omega⟩).1)
    (start len : ℕ) (hlen : 1 ≤ len) (hbound : start + len ≤ N - 1) :
    TrailSubOk G f start len (dedupAdj (subFn g start len)) := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    cases len with
    | zero =>
      dsimp [TrailSubOk, subFn, dedupAdj, trailEdges]
      refine ⟨List.cons_ne_nil _ _, fun i hi => by simp at hi, List.nodup_nil, fun e he => by simp at he⟩
    | succ m =>
      have hsub_next := ih (start + 1) (by omega) (by omega)
      rcases hsub_next with ⟨hL_ne, hL_adj, hL_nodup, hL_idx⟩
      obtain ⟨h_hd_ne, h_hd⟩ := dedupAdj_subFn_head_ne g (start + 1) m
      by_cases heq : g start = g (start + 1)
      · have hEqL : dedupAdj (subFn g start (m + 2)) = dedupAdj (subFn g (start + 1) (m + 1)) := by
          dsimp [subFn, dedupAdj]
          rw [if_pos heq]
        rw [show m + 1 + 1 = m + 2 from rfl, hEqL]
        refine ⟨hL_ne, hL_adj, hL_nodup, fun e he => ?_⟩
        obtain ⟨j, hjN, hj1, hj2, hfj⟩ := hL_idx e he
        exact ⟨j, hjN, by omega, by omega, hfj⟩
      · have hConsL : dedupAdj (subFn g start (m + 2)) =
            g start :: dedupAdj (subFn g (start + 1) (m + 1)) := by
          dsimp [subFn, dedupAdj]
          rw [if_neg heq]
        let L1 := dedupAdj (subFn g (start + 1) (m + 1))
        have hL1_cons : ∃ x t, L1 = x :: t ∧ x = g (start + 1) := by
          cases hL1 : L1 with
          | nil => exact False.elim (h_hd_ne hL1)
          | cons x t =>
            have hxh : L1.head h_hd_ne = x := by simp [hL1]
            exact ⟨x, t, rfl, hxh.symm.trans h_hd⟩
        rcases hL1_cons with ⟨x, t, hL1_eq, hxeq⟩
        have hEdge0 : s(g start, x) = (f ⟨start + 1, by omega⟩).1 := by
          rw [hxeq]
          exact hstep start (by omega) (by omega) heq
        have hAdj0 : G.Adj (g start) x := by
          have hm0 : s(g start, x) ∈ G.edgeFinset := by
            rw [hEdge0]
            exact (f ⟨start + 1, by omega⟩).2
          exact (mem_edgeSet G).mp ((mem_edgeFinset).mp hm0)
        rw [show m + 1 + 1 = m + 2 from rfl, hConsL]
        have hTrail_eq : trailEdges (g start :: L1) = s(g start, x) :: trailEdges L1 := by
          rw [hL1_eq]
          rfl
        refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero]
            have h1eq : L1[0]'(by simpa [L1] using hi) = x := by simp [hL1_eq]
            simp only [List.getElem_cons_succ]
            change G.Adj (g start) (L1[0]'(by simpa [L1] using hi))
            rw [h1eq]
            exact hAdj0
          | succ k =>
            simp only [List.getElem_cons_succ]
            exact hL_adj k (by simpa using hi)
        · rw [hTrail_eq, List.nodup_cons]
          refine ⟨?_, hL_nodup⟩
          intro hmem
          obtain ⟨j, hjN, hj1, _, hfj⟩ := hL_idx _ hmem
          have hfeq : f ⟨start + 1, by omega⟩ = f ⟨j, hjN⟩ :=
            Subtype.ext (hEdge0.symm.trans hfj)
          have hinj := congrArg Fin.val (f.injective hfeq)
          dsimp at hinj
          omega
        · intro e he
          rw [hTrail_eq, List.mem_cons] at he
          rcases he with rfl | het
          · exact ⟨start + 1, by omega, by omega, by omega, hEdge0⟩
          · obtain ⟨j, hjN, hj1, hj2, hfj⟩ := hL_idx e het
            exact ⟨j, hjN, by omega, by omega, hfj⟩

theorem lineGraph_hamPath_implies_domTrail {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG2 : 2 ≤ G.edgeFinset.card) (hhp : HasHamPath (lineGraph G)) :
    ∃ L : List V, IsDomTrail G L := by
  let N := G.edgeFinset.card
  have hN_card : Fintype.card {e : Sym2 V // e ∈ G.edgeFinset} = N := Fintype.card_coe _
  obtain ⟨f0, hf0⟩ := hhp
  let f : Fin N ≃ {e : Sym2 V // e ∈ G.edgeFinset} := (finCongr hN_card.symm).trans f0
  have hf : ∀ (i : ℕ) (hi : i + 1 < N), (lineGraph G).Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
    intro i hi
    have hi0 : i + 1 < Fintype.card {e : Sym2 V // e ∈ G.edgeFinset} := hN_card ▸ hi
    exact hf0 i hi0
  let u_pair : ∀ (i : ℕ) (hi : i + 1 < N),
      { v : V // v ∈ (f ⟨i, by omega⟩).1 ∧ v ∈ (f ⟨i + 1, hi⟩).1 } := fun i hi =>
    Classical.indefiniteDescription _ (hf i hi).2
  let g : ℕ → V := fun i => if hi : i + 1 < N then (u_pair i hi).1 else (u_pair 0 (by omega)).1
  have hg_step : ∀ k (hk : k + 1 < N), k + 2 < N → g k ≠ g (k + 1) →
      s(g k, g (k + 1)) = (f ⟨k + 1, by omega⟩).1 := by
    intro k hk hk2 hne
    have hk1 : (k + 1) + 1 < N := by omega
    have hgk : g k ∈ (f ⟨k + 1, hk⟩).1 := by
      dsimp [g]; rw [dif_pos hk]; exact (u_pair k hk).2.2
    have hgk1 : g (k + 1) ∈ (f ⟨k + 1, hk⟩).1 := by
      dsimp [g]; rw [dif_pos hk1]; exact (u_pair (k + 1) hk1).2.1
    exact (sym2_eq_mk_of_mem_ne hgk hgk1 hne).symm
  have hsub_props := trailEdges_subFn_props G f g hg_step 0 (N - 1) (by omega) (by omega)
  rcases hsub_props with ⟨hL_ne, hL_adj, hL_nodup, _⟩
  refine ⟨dedupAdj (subFn g 0 (N - 1)), hL_ne, hL_adj, hL_nodup, fun e he => ?_⟩
  obtain ⟨idx, hidx⟩ := f.surjective ⟨e, he⟩
  have hsub_mem : ∀ j (hj : j < N - 1), g j ∈ subFn g 0 (N - 1) := by
    intro j hj
    suffices hmem : ∀ s l k, k < l → g (s + k) ∈ subFn g s l by
      simpa using hmem 0 (N - 1) j hj
    intro s l
    induction l generalizing s with
    | zero => intro _ hk; omega
    | succ l ih =>
      intro k hk
      cases k with
      | zero => exact List.mem_cons_self
      | succ k' =>
        have : s + (k' + 1) = (s + 1) + k' := by omega
        rw [this]
        exact List.mem_cons_of_mem _ (ih (s + 1) k' (by omega))
  by_cases hiz : idx.1 = 0
  · have hmem : g 0 ∈ (f ⟨0, by omega⟩).1 := by
      dsimp [g]; rw [dif_pos (by omega)]; exact (u_pair 0 (by omega)).2.1
    have hf0_e : f ⟨0, by omega⟩ = ⟨e, he⟩ := by
      have hidx0 : idx = ⟨0, by omega⟩ := Fin.ext hiz
      exact hidx0 ▸ hidx
    rw [hf0_e] at hmem
    exact ⟨g 0, mem_dedupAdj _ (hsub_mem 0 (by omega)), hmem⟩
  · have hjm : idx.1 - 1 + 1 < N := by omega
    have hmem : g (idx.1 - 1) ∈ (f ⟨idx.1 - 1 + 1, hjm⟩).1 := by
      dsimp [g]; rw [dif_pos hjm]; exact (u_pair (idx.1 - 1) hjm).2.2
    have hidx_eq : (⟨idx.1 - 1 + 1, hjm⟩ : Fin N) = idx := Fin.ext (by dsimp; omega)
    rw [hidx_eq, hidx] at hmem
    exact ⟨g (idx.1 - 1), mem_dedupAdj _ (hsub_mem (idx.1 - 1) (by omega)), hmem⟩

def crossings {V : Type} (S : V → Bool) : List V → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if S a ≠ S b then 1 else 0) + crossings S (b :: t)

private lemma crossings_mod_two {V : Type} (S : V → Bool) (a : V) (t : List V) :
    crossings S (a :: t) % 2 =
      if S a ≠ S ((a :: t).getLast (List.cons_ne_nil a t)) then 1 else 0 := by
  induction t generalizing a with
  | nil => simp [crossings]
  | cons b r ih =>
    have ihb := ih b
    have hlast : (a :: b :: r).getLast (List.cons_ne_nil a (b :: r)) =
        (b :: r).getLast (List.cons_ne_nil b r) := rfl
    rw [hlast]
    dsimp [crossings]
    rw [Nat.add_mod, ihb]
    by_cases ha : S a = true <;> by_cases hb : S b = true <;>
      by_cases hc : S ((b :: r).getLast (List.cons_ne_nil b r)) = true <;>
      simp [ha, hb, hc]

lemma even_crossings_of_endpoints_outside {V : Type} (S : V → Bool) (L : List V) (hL : L ≠ [])
    (hhead : S (L.head hL) = false) (hlast : S (L.getLast hL) = false) :
    Even (crossings S L) := by
  cases L with
  | nil => exact False.elim (hL rfl)
  | cons a t =>
    have hm := crossings_mod_two S a t
    simp only [List.head_cons] at hhead
    rw [hhead, hlast] at hm
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hm
    exact Nat.even_iff.mpr hm

end DominatingTrailAndCrossings

end Arxiv200706066Sparse23Base
