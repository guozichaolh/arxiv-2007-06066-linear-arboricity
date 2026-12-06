import MinimalCounterexampleTwinC4_core

/-!
Phase 11 — Unconditional `(2,3)`-Sparsity Bound, `2n - 4` Edge Bound,
and Reduction of `arXiv:2007.06066` to Non-2-Degenerate `(2,3)`-Sparse Graphs.

1. `isSparse23V_of_isDegenerateV_two`: Every 2-degenerate graph is `(2,3)`-sparse
   (`inducedEdgeCount G S <= 2 * S.card - 3` for all `2 <= S.card`).
2. `twinC4_subgraph_edge_le_two_card_sub_four`: In any minimal counterexample `G` with
   Twin-C4 `(p, w; v1, v2)`, every vertex subset `S` with `{p, w} <= S`, `{v1, v2} disjoint S`,
   and `3 <= S.card` satisfies `inducedEdgeCount G S <= 2 * S.card - 4`.
3. `min_ce_edge_card_le_two_n_sub_four`: Every minimal counterexample satisfies
   `G.edgeFinset.card <= 2 * Fintype.card V - 4`.
4. `twinC4_triGraph`: Deleting `v2` and adding edge `(p, w)` gives `twinC4TriGraph`,
   which unconditionally satisfies `IsSparse23V`, `maxDegree <= 4`, `¬ HasTwoLF`,
   and `¬ IsDegenerateV _ 2` (`twinC4_tri_isSparse23V`, `twinC4_tri_maxDegree_le_four`,
   `twinC4_tri_not_hasTwoLF`, `twinC4_tri_not_isDegenerateV_two`).
5. `main_of_non2deg_sparse23_V`: Reduces the full conjecture on 2-degenerate graphs
   with `maxDegree <= 4` unconditionally to non-2-degenerate `(2,3)`-sparse graphs
   with `maxDegree <= 4`.
-/

namespace Arxiv200706066Sparse23Core

open SimpleGraph Arxiv200706066Core Arxiv200706066TwinC4Core

section Definitions

def inducedEdgeCount {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)).card

def IsSparse23V {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ S : Finset V, 2 ≤ S.card → inducedEdgeCount G S ≤ 2 * S.card - 3

def twinC4TriGraph {V : Type} (G : SimpleGraph V) {v2 p w : V} (hp : p ≠ v2) (hw : w ≠ v2) :
    SimpleGraph {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} :=
  (G.induce ({y : V | y ≠ v2} : Set V)) ⊔
    SimpleGraph.edge (⟨p, hp⟩ : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)}) ⟨w, hw⟩

private instance instDecidableRelEdgeLocal {W : Type} [DecidableEq W] (a b : W) :
    DecidableRel (SimpleGraph.edge a b).Adj := fun x y =>
  if h : ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧ x ≠ y then
    isTrue (by rw [SimpleGraph.edge_adj]; exact h)
  else
    isFalse (by rw [SimpleGraph.edge_adj]; exact h)

private instance instDecidableRelSupLocal {W : Type} (A B : SimpleGraph W)
    [DecidableRel A.Adj] [DecidableRel B.Adj] : DecidableRel (A ⊔ B).Adj := fun x y =>
  if h : A.Adj x y ∨ B.Adj x y then isTrue h else isFalse h

private instance instDecidableRelTwinC4TriGraph {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v2 p w : V} (hp : p ≠ v2) (hw : w ≠ v2) :
    DecidableRel (twinC4TriGraph G hp hw).Adj := fun x y =>
  if h : (G.induce ({y : V | y ≠ v2} : Set V)).Adj x y ∨
      (SimpleGraph.edge (⟨p, hp⟩ : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)}) ⟨w, hw⟩).Adj x y then
    isTrue h
  else
    isFalse h

end Definitions

section CountingAndAcyclic

private lemma sym2_map_inj_local {U W : Type} {f : U → W} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h
  induction a using Sym2.ind with | _ a1 a2 =>
  induction b using Sym2.ind with | _ b1 b2 =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

private lemma isAcyclic_of_inj_hom_local {U W : Type} {H : SimpleGraph U} {G : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) (hG : G.IsAcyclic) : H.IsAcyclic := by
  intro v p hp
  rw [Walk.isCycle_def, Walk.isTrail_def] at hp
  refine hG (p.map f) ?_
  rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_map, Walk.support_map, ← List.map_tail]
  refine ⟨hp.1.map (sym2_map_inj_local hf), ?_, hp.2.2.map hf⟩
  cases p with
  | nil => exact False.elim (hp.2.1 rfl)
  | cons _ _ => simp

lemma inducedEdgeCount_erase_add {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    inducedEdgeCount G S = inducedEdgeCount G (S.erase v) + (S.filter (G.Adj v)).card := by
  let ES : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S)
  let E_yes : Finset (Sym2 V) := ES.filter (fun e => v ∈ e)
  let E_no : Finset (Sym2 V) := ES.filter (fun e => v ∉ e)
  have hpart : E_yes.card + E_no.card = ES.card := by
    dsimp only [E_yes, E_no]
    exact Finset.card_filter_add_card_filter_not (fun e => v ∈ e)
  have hno : E_no = G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ S.erase v) := by
    ext e
    simp only [E_no, ES, Finset.mem_filter]
    constructor
    · rintro ⟨⟨heG, heS⟩, hvne⟩
      refine ⟨heG, fun u hu => Finset.mem_erase.mpr ⟨?_, heS u hu⟩⟩
      rintro rfl
      exact hvne hu
    · rintro ⟨heG, heE⟩
      refine ⟨⟨heG, fun u hu => (Finset.mem_erase.mp (heE u hu)).2⟩, fun hve => ?_⟩
      exact (Finset.mem_erase.mp (heE v hve)).1 rfl
  have hyes : (S.filter (G.Adj v)).card = E_yes.card := by
    refine Finset.card_bij (fun u _ => s(v, u)) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu
      simp only [E_yes, ES, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
      refine ⟨⟨hu.2, fun z hz => ?_⟩, Sym2.mem_mk_left v u⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hv
      · exact hu.1
    · intro u1 hu1 u2 hu2 heq
      rw [Finset.mem_filter] at hu1 hu2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact False.elim (G.ne_of_adj hu2.2 h1)
    · intro e he
      induction e using Sym2.ind with | _ x y =>
      simp only [E_yes, ES, Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
      rcases he with ⟨⟨hxy, hSxy⟩, hve⟩
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · refine ⟨y, Finset.mem_filter.mpr ⟨hSxy y (Sym2.mem_mk_right _ _), hxy⟩, rfl⟩
      · refine ⟨x, Finset.mem_filter.mpr ⟨hSxy x (Sym2.mem_mk_left _ _), hxy.symm⟩, Sym2.eq_swap⟩
  have hes : ES.card = inducedEdgeCount G S := rfl
  have hno_c : E_no.card = inducedEdgeCount G (S.erase v) := by rw [hno]; rfl
  omega

lemma inducedEdgeCount_eq_zero_of_card_le_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hcard : S.card ≤ 1) :
    inducedEdgeCount G S = 0 := by
  dsimp only [inducedEdgeCount]
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.ind with | _ x y =>
  simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
  have hne : x ≠ y := G.ne_of_adj he.1
  have hx : x ∈ S := he.2 x (Sym2.mem_mk_left x y)
  have hy : y ∈ S := he.2 y (Sym2.mem_mk_right x y)
  have h2 : 1 < S.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hne⟩
  omega

lemma inducedEdgeCount_le_one_of_card_eq_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hcard : S.card = 2) :
    inducedEdgeCount G S ≤ 1 := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hne
  rw [inducedEdgeCount_erase_add G hv]
  have h1 : (S.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv, hcard]
  have hz : inducedEdgeCount G (S.erase v) = 0 := inducedEdgeCount_eq_zero_of_card_le_one G (by omega)
  have hsub : S.filter (G.Adj v) ⊆ S.erase v := by
    intro u hu
    rw [Finset.mem_filter] at hu
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, hu.1⟩
  have hfc : (S.filter (G.Adj v)).card ≤ (S.erase v).card := Finset.card_le_card hsub
  omega

lemma inducedEdgeCount_le_three_of_card_eq_three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hcard : S.card = 3) :
    inducedEdgeCount G S ≤ 3 := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  rw [inducedEdgeCount_erase_add G hv]
  have h2 : (S.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hcard]
  have he : inducedEdgeCount G (S.erase v) ≤ 1 := inducedEdgeCount_le_one_of_card_eq_two G h2
  have hsub : S.filter (G.Adj v) ⊆ S.erase v := by
    intro u hu
    rw [Finset.mem_filter] at hu
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, hu.1⟩
  have hfc : (S.filter (G.Adj v)).card ≤ (S.erase v).card := Finset.card_le_card hsub
  omega

theorem isSparse23V_of_isDegenerateV_two {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : IsDegenerateV G 2) :
    IsSparse23V G := by
  intro S hS2
  suffices hstrong : ∀ m (T : Finset V), T.card = m → 2 ≤ m → inducedEdgeCount G T ≤ 2 * m - 3 from
    hstrong S.card S rfl hS2
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro T hm hm2
    by_cases hm2eq : m = 2
    · subst hm2eq
      exact (inducedEdgeCount_le_one_of_card_eq_two G hm).trans (by omega)
    · have hm3 : 3 ≤ m := by omega
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvT, hvdeg⟩ := hdeg T hTne
      have hcard_er : (T.erase v).card = m - 1 := by rw [Finset.card_erase_of_mem hvT, hm]
      have hih := ih (m - 1) (by omega) (T.erase v) hcard_er (by omega)
      rw [inducedEdgeCount_erase_add G hvT]
      omega

lemma exists_deg_le_one_of_isAcyclic {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hF : F.IsAcyclic)
    {S : Finset V} (hS : S.Nonempty) :
    ∃ v ∈ S, (S.filter (F.Adj v)).card ≤ 1 := by
  let F' := F.induce (S : Set V)
  have hF' : F'.IsAcyclic :=
    isAcyclic_of_inj_hom_local (Embedding.induce (S : Set V)).toHom Subtype.val_injective hF
  have : Nonempty ↑(S : Set V) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  obtain ⟨u, _, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length F'
  have hdeg_le1 : F'.degree u ≤ 1 := by
    by_cases hnil : p.Nil
    · have hadj_false : ∀ w : ↑(S : Set V), ¬ F'.Adj u w := by
        intro w hadj
        let q : F'.Walk w u := Walk.cons hadj.symm Walk.nil
        have hq : q.IsPath := by
          refine Walk.IsPath.cons Walk.IsPath.nil ?_
          simp only [Walk.support_nil, List.mem_singleton]
          exact hadj.ne'
        have hlen := hmax w u q hq
        rw [hnil.length_eq_zero] at hlen
        simp only [q, Walk.length_cons, Walk.length_nil] at hlen
        omega
      have hzero : F'.degree u = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [mem_neighborFinset] at hw
        exact hadj_false w hw
      omega
    · have huniq : ∀ w : ↑(S : Set V), F'.Adj u w → w = p.snd := by
        intro w hadj
        by_cases hw_supp : w ∈ p.support
        · exact hF'.eq_snd_of_adj_start hp hadj hw_supp
        · have hq : (Walk.cons hadj.symm p).IsPath := Walk.IsPath.cons hp hw_supp
          have hlen := hmax w _ (Walk.cons hadj.symm p) hq
          rw [Walk.length_cons] at hlen
          omega
      have hsub : F'.neighborFinset u ⊆ {p.snd} := by
        intro w hw
        rw [mem_neighborFinset] at hw
        exact Finset.mem_singleton.mpr (huniq w hw)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (by simp)
  have hcard_eq : (S.filter (F.Adj u.1)).card = F'.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (x : V) hx => ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact (mem_neighborFinset F' u ⟨x, hx.1⟩).mpr hx.2
    · intro x1 _ x2 _ hxy
      exact congrArg Subtype.val hxy
    · intro y hy
      rw [mem_neighborFinset, induce_adj] at hy
      exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hy⟩, Subtype.ext rfl⟩
  exact ⟨u.1, u.2, hcard_eq ▸ hdeg_le1⟩

lemma inducedEdgeCount_le_of_isAcyclic {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hF : F.IsAcyclic)
    {S : Finset V} (hS : 1 ≤ S.card) :
    inducedEdgeCount F S ≤ S.card - 1 := by
  suffices hstrong : ∀ m (T : Finset V), T.card = m → 1 ≤ m → inducedEdgeCount F T ≤ m - 1 from
    hstrong S.card S rfl hS
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro T hm hm1
    by_cases hm1eq : m = 1
    · subst hm1eq
      have h0 : inducedEdgeCount F T = 0 := inducedEdgeCount_eq_zero_of_card_le_one F (by omega)
      omega
    · have hm2 : 2 ≤ m := by omega
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvT, hvdeg⟩ := exists_deg_le_one_of_isAcyclic F hF hTne
      have hcard_er : (T.erase v).card = m - 1 := by rw [Finset.card_erase_of_mem hvT, hm]
      have hih := ih (m - 1) (by omega) (T.erase v) hcard_er (by omega)
      have hinc := inducedEdgeCount_erase_add F hvT
      omega

lemma inducedEdgeCount_colorClassV_add {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 2) (S : Finset V) (a : Fin 2) :
    inducedEdgeCount G S =
      inducedEdgeCount (colorClassV G c a) S + inducedEdgeCount (colorClassV G c (1 - a)) S := by
  let ES : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)
  let E0 := ES.filter (fun e => c e = a)
  let E1 := ES.filter (fun e => ¬ c e = a)
  have hpart : E0.card + E1.card = ES.card := by
    dsimp only [E0, E1]
    exact Finset.card_filter_add_card_filter_not (fun e => c e = a)
  have h0 : E0 = (colorClassV G c a).edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S) := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [E0, ES, Finset.mem_filter, mem_edgeFinset, mem_edgeSet, colorClassV_adj]
    tauto
  have h1 : E1 = (colorClassV G c (1 - a)).edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S) := by
    ext e
    induction e using Sym2.ind with | _ x y =>
    simp only [E1, ES, Finset.mem_filter, mem_edgeFinset, mem_edgeSet, colorClassV_adj]
    constructor
    · rintro ⟨⟨hadj, hS⟩, hne⟩
      exact ⟨⟨hadj, by have := hne; omega⟩, hS⟩
    · rintro ⟨⟨hadj, hcol⟩, hS⟩
      exact ⟨⟨hadj, hS⟩, by omega⟩
  have hes : ES.card = inducedEdgeCount G S := rfl
  have h0c : E0.card = inducedEdgeCount (colorClassV G c a) S := by rw [h0]; rfl
  have h1c : E1.card = inducedEdgeCount (colorClassV G c (1 - a)) S := by rw [h1]; rfl
  omega

lemma inducedEdgeCount_erase_of_deg_zero {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {S : Finset V} {v : V}
    (hv : v ∈ S) (hdeg0 : F.degree v = 0) :
    inducedEdgeCount F S = inducedEdgeCount F (S.erase v) := by
  have h0 : (S.filter (F.Adj v)).card = 0 := by
    have hsub : S.filter (F.Adj v) ⊆ F.neighborFinset v := by
      intro u hu
      exact (mem_neighborFinset F v u).mpr (Finset.mem_filter.mp hu).2
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg0] at hle
    omega
  rw [inducedEdgeCount_erase_add F hv, h0, Nat.add_zero]

lemma inducedEdgeCount_induce {W : Type} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (P : Set W)
    [Fintype {x : W // x ∈ P}] [DecidableEq {x : W // x ∈ P}]
    (S : Finset {x : W // x ∈ P}) :
    inducedEdgeCount (H.induce P) S = inducedEdgeCount H (S.image Subtype.val) := by
  dsimp only [inducedEdgeCount]
  refine Finset.card_bij (fun (e : Sym2 {x : W // x ∈ P}) _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, induce_adj, Sym2.map_mk] at he ⊢
    refine ⟨he.1, fun z hz => ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact Finset.mem_image_of_mem Subtype.val (he.2 x (Sym2.mem_mk_left _ _))
    · exact Finset.mem_image_of_mem Subtype.val (he.2 y (Sym2.mem_mk_right _ _))
  · intro e1 _ e2 _ heq
    exact sym2_map_inj_local Subtype.val_injective heq
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
    rcases Finset.mem_image.mp (he.2 x (Sym2.mem_mk_left _ _)) with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.mp (he.2 y (Sym2.mem_mk_right _ _)) with ⟨y', hy', rfl⟩
    refine ⟨s(x', y'), ?_, rfl⟩
    simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, induce_adj]
    refine ⟨he.1, fun z hz => ?_⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact hx'
    · exact hy'

end CountingAndAcyclic

section MainReduction

private lemma twinC4_induced_pair_ne {V : Type} {G : SimpleGraph V}
    {p w v1 v2 : V} (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2) :
    p ≠ v1 ∧ p ≠ v2 ∧ w ≠ v1 ∧ w ≠ v2 :=
  ⟨hpv1.ne, hpv2.ne, hwv1.ne, hwv2.ne⟩

/-- Unconditional Theorem 1: In any minimal counterexample `G` with Twin-C4 `(p, w; v1, v2)`,
every subset `S` containing `{p, w}` and avoiding `{v1, v2}` with `3 ≤ S.card` has
`inducedEdgeCount G S ≤ 2 * S.card - 4`. -/
theorem twinC4_subgraph_edge_le_two_card_sub_four {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    {S : Finset V} (hpS : p ∈ S) (hwS : w ∈ S)
    (hv1_not : v1 ∉ S) (hv2_not : v2 ∉ S) (hcard : 3 ≤ S.card) :
    inducedEdgeCount G S ≤ 2 * S.card - 4 := by
  let S1_set := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1_set}
  let G1 := G.induce S1_set
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let S12_set := ({z : V1 | z ≠ v1_1} : Set V1)
  let V12 := {z : V1 // z ∈ S12_set}
  let G12 := G1.induce S12_set
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have hcard12 : Fintype.card V12 < Fintype.card V := by
    have h1 : Fintype.card V1 < Fintype.card V := card_subtype_ne_lt v2
    have h2 : Fintype.card V12 < Fintype.card V1 := card_subtype_ne_lt v1_1
    exact h2.trans h1
  have hdeg12 : IsDegenerateV G12 2 :=
    isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1_set) S12_set
  have hmax12 : G12.maxDegree ≤ 4 :=
    (maxDegree_induce_le G1 S12_set).trans ((maxDegree_induce_le G S1_set).trans hmin.2.1)
  obtain ⟨c12, hc12⟩ := hmin.2.2.2 V12 G12 hcard12 hdeg12 hmax12
  have hmono := twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
  change ∃ a : Fin 2, (colorClassV G12 c12 a).degree p12 = 2 ∧
    (colorClassV G12 c12 a).degree w12 = 2 at hmono
  rcases hmono with ⟨a, hap, haw⟩
  have hdeg_p12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hsum_p := sum_colorClass_degrees G12 c12 p12
  have hsum_w := sum_colorClass_degrees G12 c12 w12
  have hopp_p0 : (colorClassV G12 c12 (1 - a)).degree p12 = 0 := by
    by_cases ha0 : a = 0
    · subst ha0
      have h1 : (1 - 0 : Fin 2) = 1 := by omega
      rw [h1]
      omega
    · have ha1 : a = 1 := by omega
      have h0 : (1 - 1 : Fin 2) = 0 := by omega
      rw [ha1] at hap
      rw [ha1, h0]
      omega
  have hopp_w0 : (colorClassV G12 c12 (1 - a)).degree w12 = 0 := by
    by_cases ha0 : a = 0
    · subst ha0
      have h1 : (1 - 0 : Fin 2) = 1 := by omega
      rw [h1]
      omega
    · have ha1 : a = 1 := by omega
      have h0 : (1 - 1 : Fin 2) = 0 := by omega
      rw [ha1] at haw
      rw [ha1, h0]
      omega
  let S1 : Finset V1 := S.subtype (fun y => y ∈ S1_set)
  have hS1_img : S1.image Subtype.val = S := by
    ext y
    simp only [S1, Finset.mem_image, Finset.mem_subtype]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      have hyv2 : y ≠ v2 := fun h => hv2_not (h ▸ hy)
      exact ⟨⟨y, hyv2⟩, hy, rfl⟩
  have hv1_not_S1 : v1_1 ∉ S1 := fun h => hv1_not (Finset.mem_subtype.mp h)
  let S12 : Finset V12 := S1.subtype (fun z => z ∈ S12_set)
  have hS12_img : S12.image Subtype.val = S1 := by
    ext z
    simp only [S12, Finset.mem_image, Finset.mem_subtype]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      have hzv1 : z ≠ v1_1 := fun h => hv1_not_S1 (h ▸ hz)
      exact ⟨⟨z, hzv1⟩, hz, rfl⟩
  have hS1_card : S1.card = S.card := by
    rw [← hS1_img, Finset.card_image_of_injective _ Subtype.val_injective]
  have hS12_card : S12.card = S.card := by
    rw [← hS1_card, ← hS12_img, Finset.card_image_of_injective _ Subtype.val_injective]
  have hec_eq : inducedEdgeCount G S = inducedEdgeCount G12 S12 := by
    rw [inducedEdgeCount_induce G1 S12_set S12, hS12_img, inducedEdgeCount_induce G S1_set S1, hS1_img]
  have hp12_mem : p12 ∈ S12 := Finset.mem_subtype.mpr (Finset.mem_subtype.mpr hpS)
  have hw12_mem : w12 ∈ S12 := Finset.mem_subtype.mpr (Finset.mem_subtype.mpr hwS)
  have hpw12 : p12 ≠ w12 := fun h => hpw (congrArg Subtype.val (congrArg Subtype.val h))
  rw [hec_eq, inducedEdgeCount_colorClassV_add G12 c12 S12 a]
  rw [isLinearColoringV_iff_degree] at hc12
  have ha_le : inducedEdgeCount (colorClassV G12 c12 a) S12 ≤ S12.card - 1 :=
    inducedEdgeCount_le_of_isAcyclic _ (hc12 a).1 (by omega)
  have hb_er_p : inducedEdgeCount (colorClassV G12 c12 (1 - a)) S12 =
      inducedEdgeCount (colorClassV G12 c12 (1 - a)) (S12.erase p12) :=
    inducedEdgeCount_erase_of_deg_zero _ hp12_mem hopp_p0
  have hw12_er : w12 ∈ S12.erase p12 := Finset.mem_erase.mpr ⟨hpw12.symm, hw12_mem⟩
  have hb_er_pw : inducedEdgeCount (colorClassV G12 c12 (1 - a)) (S12.erase p12) =
      inducedEdgeCount (colorClassV G12 c12 (1 - a)) ((S12.erase p12).erase w12) :=
    inducedEdgeCount_erase_of_deg_zero _ hw12_er hopp_w0
  have hcard_pw : ((S12.erase p12).erase w12).card = S.card - 2 := by
    rw [Finset.card_erase_of_mem hw12_er, Finset.card_erase_of_mem hp12_mem, hS12_card]
    omega
  have hb_le : inducedEdgeCount (colorClassV G12 c12 (1 - a)) S12 ≤ S.card - 3 := by
    rw [hb_er_p, hb_er_pw]
    exact (inducedEdgeCount_le_of_isAcyclic _ (hc12 (1 - a)).1 (by omega)).trans (by omega)
  omega

/-- Unconditional Theorem 2: Any minimal counterexample `G` has `G.edgeFinset.card ≤ 2 * |V| - 4`. -/
theorem min_ce_edge_card_le_two_n_sub_four {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 4 := by
  obtain ⟨p, w, v1, v2, hp4, hw4, hv1, hv2, hpv1, hwv1, hpv2, hwv2, h12, hpw, _, _⟩ :=
    exists_induced_twinC4_of_min hmin
  have hV5 : 5 ≤ Fintype.card V := by
    have hsub : insert p (G.neighborFinset p) ⊆ Finset.univ := Finset.subset_univ _
    have hp_not : p ∉ G.neighborFinset p := G.notMem_neighborFinset_self p
    have hcard_ins : (insert p (G.neighborFinset p)).card = 5 := by
      rw [Finset.card_insert_of_notMem hp_not, SimpleGraph.card_neighborFinset_eq_degree, hp4]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, hcard_ins] at hle
    exact hle
  let S2 : Finset V := Finset.univ.erase v2
  let S : Finset V := S2.erase v1
  have hv1_S2 : v1 ∈ S2 := Finset.mem_erase.mpr ⟨h12, Finset.mem_univ v1⟩
  have hpS : p ∈ S := Finset.mem_erase.mpr ⟨hpv1.ne, Finset.mem_erase.mpr ⟨hpv2.ne, Finset.mem_univ p⟩⟩
  have hwS : w ∈ S := Finset.mem_erase.mpr ⟨hwv1.ne, Finset.mem_erase.mpr ⟨hwv2.ne, Finset.mem_univ w⟩⟩
  have hv1_not : v1 ∉ S := Finset.notMem_erase v1 S2
  have hv2_not : v2 ∉ S := fun h => Finset.notMem_erase v2 Finset.univ (Finset.mem_erase.mp h).2
  have hS2_card : S2.card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v2), Finset.card_univ]
  have hS_card : S.card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem hv1_S2, hS2_card]
    omega
  have hS3 : 3 ≤ S.card := by omega
  have hsub4 := twinC4_subgraph_edge_le_two_card_sub_four hmin hp4 hw4 hv1 hv2
    hpv1 hwv1 hpv2 hwv2 h12 hpw hpS hwS hv1_not hv2_not hS3
  have huniv : inducedEdgeCount G Finset.univ = G.edgeFinset.card := by
    dsimp only [inducedEdgeCount]
    congr 1
    ext e
    simp
  have hstep2 := inducedEdgeCount_erase_add G (Finset.mem_univ v2)
  have hstep1 := inducedEdgeCount_erase_add G hv1_S2
  have hdeg_v2_le : (Finset.univ.filter (G.Adj v2)).card ≤ 2 := by
    have hsub : Finset.univ.filter (G.Adj v2) ⊆ G.neighborFinset v2 := by
      intro x hx
      exact (mem_neighborFinset G v2 x).mpr (Finset.mem_filter.mp hx).2
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hv2] at hle
    exact hle
  have hdeg_v1_le : (S2.filter (G.Adj v1)).card ≤ 2 := by
    have hsub : S2.filter (G.Adj v1) ⊆ G.neighborFinset v1 := by
      intro x hx
      exact (mem_neighborFinset G v1 x).mpr (Finset.mem_filter.mp hx).2
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hv1] at hle
    exact hle
  change inducedEdgeCount G Finset.univ = inducedEdgeCount G S2 + (Finset.univ.filter (G.Adj v2)).card at hstep2
  change inducedEdgeCount G S2 = inducedEdgeCount G S + (S2.filter (G.Adj v1)).card at hstep1
  omega

/-- Unconditional Theorem 3: `twinC4TriGraph` (deleting `v2` and adding edge `(p, w)`) is `(2,3)`-sparse. -/
theorem twinC4_tri_isSparse23V {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    IsSparse23V (twinC4TriGraph G hpv2.ne hwv2.ne) := by
  let S1_set := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1_set}
  let G1 := G.induce S1_set
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let G_tri := twinC4TriGraph G hpv2.ne hwv2.ne
  intro S hS2
  let SV : Finset V := S.image Subtype.val
  have hSV_card : SV.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
  have hv2_not_SV : v2 ∉ SV := by
    intro h
    rcases Finset.mem_image.mp h with ⟨x, _, hxv⟩
    exact x.2 hxv
  have hG1_SV : inducedEdgeCount G1 S = inducedEdgeCount G SV :=
    inducedEdgeCount_induce G S1_set S
  have hle_plus_one : inducedEdgeCount G_tri S ≤
      inducedEdgeCount G1 S + if p1 ∈ S ∧ w1 ∈ S then 1 else 0 := by
    let ET := G_tri.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S)
    let E1 := G1.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S)
    by_cases hpwS : p1 ∈ S ∧ w1 ∈ S
    · rw [if_pos hpwS]
      have hsub : ET ⊆ insert s(p1, w1) E1 := by
        intro e he
        induction e using Sym2.ind with | _ x y =>
        simp only [ET, Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
        have hadj : G1.Adj x y ∨ (SimpleGraph.edge p1 w1).Adj x y := he.1
        rcases hadj with hG1 | hed
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨(mem_edgeFinset).mpr ((mem_edgeSet G1).mpr hG1), he.2⟩)
        · rw [SimpleGraph.edge_adj] at hed
          rcases hed.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Finset.mem_insert_self _ _
          · rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · rw [if_neg hpwS]
      have hsub : ET ⊆ E1 := by
        intro e he
        induction e using Sym2.ind with | _ x y =>
        simp only [ET, Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
        have hadj : G1.Adj x y ∨ (SimpleGraph.edge p1 w1).Adj x y := he.1
        rcases hadj with hG1 | hed
        · exact Finset.mem_filter.mpr
            ⟨(mem_edgeFinset).mpr ((mem_edgeSet G1).mpr hG1), he.2⟩
        · rw [SimpleGraph.edge_adj] at hed
          exfalso
          apply hpwS
          rcases hed.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨he.2 p1 (Sym2.mem_mk_left _ _), he.2 w1 (Sym2.mem_mk_right _ _)⟩
          · exact ⟨he.2 p1 (Sym2.mem_mk_right _ _), he.2 w1 (Sym2.mem_mk_left _ _)⟩
      have hle : ET.card ≤ E1.card := Finset.card_le_card hsub
      change ET.card ≤ E1.card + 0
      omega
  by_cases hpwS : p1 ∈ S ∧ w1 ∈ S
  · rw [if_pos hpwS] at hle_plus_one
    have hp_SV : p ∈ SV := Finset.mem_image_of_mem Subtype.val hpwS.1
    have hw_SV : w ∈ SV := Finset.mem_image_of_mem Subtype.val hpwS.2
    by_cases hv1S : v1_1 ∈ S
    · by_cases hS2eq : S.card = 2
      · exact (inducedEdgeCount_le_one_of_card_eq_two G_tri hS2eq).trans (by omega)
      · by_cases hS3eq : S.card = 3
        · exact (inducedEdgeCount_le_three_of_card_eq_three G_tri hS3eq).trans (by omega)
        · have hS4 : 4 ≤ S.card := by omega
          have hv1_SV : v1 ∈ SV := Finset.mem_image_of_mem Subtype.val hv1S
          let SV' := SV.erase v1
          have hSV'_card : SV'.card = S.card - 1 := by
            rw [Finset.card_erase_of_mem hv1_SV, hSV_card]
          have hp_SV' : p ∈ SV' := Finset.mem_erase.mpr ⟨hpv1.ne, hp_SV⟩
          have hw_SV' : w ∈ SV' := Finset.mem_erase.mpr ⟨hwv1.ne, hw_SV⟩
          have hv1_not_SV' : v1 ∉ SV' := Finset.notMem_erase v1 SV
          have hv2_not_SV' : v2 ∉ SV' := fun h => hv2_not_SV (Finset.mem_erase.mp h).2
          have hsub4 := twinC4_subgraph_edge_le_two_card_sub_four hmin hp4 hw4 hv1 hv2
            hpv1 hwv1 hpv2 hwv2 h12 hpw hp_SV' hw_SV' hv1_not_SV' hv2_not_SV' (by omega)
          have her := inducedEdgeCount_erase_add G hv1_SV
          have hv1_deg_le : (SV.filter (G.Adj v1)).card ≤ 2 := by
            have hsub : SV.filter (G.Adj v1) ⊆ G.neighborFinset v1 := by
              intro x hx
              exact (mem_neighborFinset G v1 x).mpr (Finset.mem_filter.mp hx).2
            have hle := Finset.card_le_card hsub
            rw [SimpleGraph.card_neighborFinset_eq_degree, hv1] at hle
            exact hle
          dsimp only [G_tri, SV'] at *
          omega
    · by_cases hS2eq : S.card = 2
      · exact (inducedEdgeCount_le_one_of_card_eq_two G_tri hS2eq).trans (by omega)
      · have hS3 : 3 ≤ S.card := by omega
        have hv1_not_SV : v1 ∉ SV := by
          intro h
          rcases Finset.mem_image.mp h with ⟨x, hx, hxv⟩
          apply hv1S
          have : x = v1_1 := Subtype.ext hxv
          exact this ▸ hx
        have hsub4 := twinC4_subgraph_edge_le_two_card_sub_four hmin hp4 hw4 hv1 hv2
          hpv1 hwv1 hpv2 hwv2 h12 hpw hp_SV hw_SV hv1_not_SV hv2_not_SV (by omega)
        dsimp only [G_tri] at *
        omega
  · rw [if_neg hpwS, Nat.add_zero] at hle_plus_one
    have hsp := isSparse23V_of_isDegenerateV_two hmin.1 SV (by omega)
    dsimp only [G_tri] at *
    omega

/-- Unconditional Theorem 4: `twinC4TriGraph` preserves `maxDegree ≤ 4`. -/
theorem twinC4_tri_maxDegree_le_four {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2) :
    (twinC4TriGraph G hpv2.ne hwv2.ne).maxDegree ≤ 4 := by
  let S1_set := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1_set}
  let G1 := G.induce S1_set
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let G_tri := twinC4TriGraph G hpv2.ne hwv2.ne
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u => ?_
  by_cases hup : u = p1
  · subst hup
    have hG1_p : G1.degree p1 = 3 := by
      have h1 := degree_induce_ne_add_one G hpv2.symm
      change G1.degree p1 + 1 = G.degree p at h1
      omega
    have hsub : G_tri.neighborFinset p1 ⊆ insert w1 (G1.neighborFinset p1) := by
      intro z hz
      rw [mem_neighborFinset] at hz
      rcases hz with hG1 | hed
      · exact Finset.mem_insert_of_mem ((mem_neighborFinset G1 p1 z).mpr hG1)
      · rw [SimpleGraph.edge_adj] at hed
        rcases hed.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Finset.mem_insert_self _ _
        · exact False.elim (hed.2 rfl)
    change G_tri.degree p1 ≤ 4
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega
  · by_cases huw : u = w1
    · subst huw
      have hG1_w : G1.degree w1 = 3 := by
        have h1 := degree_induce_ne_add_one G hwv2.symm
        change G1.degree w1 + 1 = G.degree w at h1
        omega
      have hsub : G_tri.neighborFinset w1 ⊆ insert p1 (G1.neighborFinset w1) := by
        intro z hz
        rw [mem_neighborFinset] at hz
        rcases hz with hG1 | hed
        · exact Finset.mem_insert_of_mem ((mem_neighborFinset G1 w1 z).mpr hG1)
        · rw [SimpleGraph.edge_adj] at hed
          rcases hed.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact False.elim (hed.2 rfl)
          · exact Finset.mem_insert_self _ _
      change G_tri.degree w1 ≤ 4
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hle
      omega
    · have hsub : G_tri.neighborFinset u ⊆ G1.neighborFinset u := by
        intro z hz
        rw [mem_neighborFinset] at hz
        rcases hz with hG1 | hed
        · exact (mem_neighborFinset G1 u z).mpr hG1
        · rw [SimpleGraph.edge_adj] at hed
          rcases hed.1 with ⟨hup', _⟩ | ⟨huw', _⟩
          · exact False.elim (hup hup')
          · exact False.elim (huw huw')
      change G_tri.degree u ≤ 4
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hle := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
      exact hle.trans ((degree_induce_le G S1_set u).trans ((G.degree_le_maxDegree u.1).trans hmin.2.1))

private lemma no_extra_color_of_deg2_sat {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v2 v1 p w : V}
    (H : SimpleGraph {y : V // y ∈ ({y : V | y ≠ v2} : Set V)}) [DecidableRel H.Adj]
    (hG1_sub : ∀ x y, (G.induce ({y : V | y ≠ v2} : Set V)).Adj x y → H.Adj x y)
    (hp : p ≠ v2) (hw : w ≠ v2) (h12 : v1 ≠ v2) (hpv1 : p ≠ v1)
    (hnpw : ¬ G.Adj p w)
    (c : Sym2 {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} → Fin 2)
    (a : Fin 2)
    (hc_deg : ∀ v, (colorClassV H c a).degree v ≤ 2)
    (hsat : (colorClassV ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({z | z ≠ (⟨v1, h12⟩ : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)})} : Set _))
        (fun e => c (Sym2.map Subtype.val e)) a).degree
        ⟨⟨p, hp⟩, fun h => hpv1 (congrArg Subtype.val h)⟩ = 2)
    {z : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)}}
    (hz_adj : H.Adj ⟨p, hp⟩ z)
    (hz_out : z = ⟨v1, h12⟩ ∨ z = ⟨w, hw⟩) :
    c s(⟨p, hp⟩, z) ≠ a := by
  intro hca
  let S1_set := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1_set}
  let G1 := G.induce S1_set
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hp⟩
  let S12_set := ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ∈ S12_set}
  let G12 := G1.induce S12_set
  let p12 : V12 := ⟨p1, fun h => hpv1 (congrArg Subtype.val h)⟩
  let c12 : Sym2 V12 → Fin 2 := fun e => c (Sym2.map Subtype.val e)
  let S_in : Finset V1 := ((colorClassV G12 c12 a).neighborFinset p12).image Subtype.val
  have hz_not_in : z ∉ S_in := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hxz⟩
    rcases hz_out with rfl | rfl
    · exact x.2 hxz
    · rw [mem_neighborFinset, colorClassV_adj, induce_adj, induce_adj] at hx
      have hxw : x.1.1 = w := congrArg Subtype.val hxz
      rw [hxw] at hx
      exact hnpw hx.1
  have hsub : insert z S_in ⊆ (colorClassV H c a).neighborFinset p1 := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu_in
    · rw [mem_neighborFinset, colorClassV_adj]
      exact ⟨hz_adj, hca⟩
    · rcases Finset.mem_image.mp hu_in with ⟨x, hx, rfl⟩
      rw [mem_neighborFinset, colorClassV_adj, induce_adj] at hx
      rw [mem_neighborFinset, colorClassV_adj]
      exact ⟨hG1_sub _ _ hx.1, hx.2⟩
  have hS_card : S_in.card = 2 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, SimpleGraph.card_neighborFinset_eq_degree]
    exact hsat
  have hcard3 : (insert z S_in).card = 3 := by rw [Finset.card_insert_of_notMem hz_not_in, hS_card]
  have hle := Finset.card_le_card hsub
  rw [hcard3, SimpleGraph.card_neighborFinset_eq_degree] at hle
  have h2 := hc_deg p1
  omega

/-- Unconditional Theorem 5: `twinC4TriGraph` has NO 2-linear coloring. -/
theorem twinC4_tri_not_hasTwoLF {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ¬ HasTwoLF (twinC4TriGraph G hpv2.ne hwv2.ne) := by
  rintro ⟨c, hc⟩
  have hnpw : ¬ G.Adj p w :=
    pivot_twinC4_nonadj hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
  let S1_set := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1_set}
  let G1 := G.induce S1_set
  let v1_1 : V1 := ⟨v1, h12⟩
  let p1 : V1 := ⟨p, hpv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let S12_set := ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ∈ S12_set}
  let G12 := G1.induce S12_set
  let p12 : V12 := ⟨p1, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  let G_tri := twinC4TriGraph G hpv2.ne hwv2.ne
  let c12 : Sym2 V12 → Fin 2 := fun e => c (Sym2.map Subtype.val e)
  rw [isLinearColoringV_iff_degree] at hc
  have hc12 : IsLinearColoringV G12 c12 := by
    rw [isLinearColoringV_iff_degree]
    intro i
    let f : colorClassV G12 c12 i →g colorClassV G_tri c i :=
      { toFun := Subtype.val
        map_rel' := fun {x y} hxy => by
          rw [colorClassV_adj] at hxy ⊢
          exact ⟨Or.inl hxy.1, hxy.2⟩ }
    refine ⟨isAcyclic_of_inj_hom_local f Subtype.val_injective (hc i).1, fun u => ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hle : ((colorClassV G12 c12 i).neighborFinset u).card ≤
        ((colorClassV G_tri c i).neighborFinset u.1).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hx
        exact Finset.mem_coe.mpr ((mem_neighborFinset _ u.1 x.1).mpr (by
          rw [colorClassV_adj]
          exact ⟨Or.inl hx.1, hx.2⟩))
      · intro x _ y _ hxy
        exact Subtype.val_injective hxy
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact hle.trans ((hc i).2 u.1)
  have hmono := twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
  change ∃ a : Fin 2, (colorClassV G12 c12 a).degree p12 = 2 ∧
    (colorClassV G12 c12 a).degree w12 = 2 at hmono
  rcases hmono with ⟨a, hap, haw⟩
  have hpw1 : p1 ≠ w1 := fun h => hpw (congrArg Subtype.val h)
  have htri_pw : G_tri.Adj p1 w1 := Or.inr ((SimpleGraph.edge_adj p1 w1 p1 w1).mpr ⟨Or.inl ⟨rfl, rfl⟩, hpw1⟩)
  have htri_pv1 : G_tri.Adj p1 v1_1 := Or.inl hpv1
  have htri_wv1 : G_tri.Adj w1 v1_1 := Or.inl hwv1
  have hsub_G1 : ∀ x y : V1, G1.Adj x y → G_tri.Adj x y := fun _ _ h => Or.inl h
  have hne_pw : c s(p1, w1) ≠ a :=
    no_extra_color_of_deg2_sat G_tri hsub_G1 hpv2.ne hwv2.ne h12 hpv1.ne hnpw c a (hc a).2 hap
      htri_pw (Or.inr rfl)
  have hne_pv1 : c s(p1, v1_1) ≠ a :=
    no_extra_color_of_deg2_sat G_tri hsub_G1 hpv2.ne hwv2.ne h12 hpv1.ne hnpw c a (hc a).2 hap
      htri_pv1 (Or.inl rfl)
  have hne_wv1 : c s(w1, v1_1) ≠ a :=
    no_extra_color_of_deg2_sat G_tri hsub_G1 hwv2.ne hpv2.ne h12 hwv1.ne (fun h => hnpw h.symm)
      c a (hc a).2 haw htri_wv1 (Or.inl rfl)
  have hcol_pw : c s(p1, w1) = 1 - a := by omega
  have hcol_pv1 : c s(p1, v1_1) = 1 - a := by omega
  have hcol_wv1 : c s(w1, v1_1) = 1 - a := by omega
  let Gc := colorClassV G_tri c (1 - a)
  have hadj1 : Gc.Adj p1 w1 := by rw [colorClassV_adj]; exact ⟨htri_pw, hcol_pw⟩
  have hadj2 : Gc.Adj w1 v1_1 := by rw [colorClassV_adj]; exact ⟨htri_wv1, hcol_wv1⟩
  have hadj3 : Gc.Adj v1_1 p1 := by
    rw [colorClassV_adj]
    exact ⟨htri_pv1.symm, by rw [Sym2.eq_swap]; exact hcol_pv1⟩
  let cyc : Gc.Walk p1 p1 := Walk.cons hadj1 (Walk.cons hadj2 (Walk.cons hadj3 Walk.nil))
  have hcyc : cyc.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    have hs2 : ∀ {x1 y1 x2 y2 : V1},
        (x1 ≠ x2 ∨ y1 ≠ y2) → (x1 ≠ y2 ∨ y1 ≠ x2) → s(x1, y1) ≠ s(x2, y2) := by
      intro x1 y1 x2 y2 h1 h2 heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases h1 with h | h <;> exact h rfl
      · rcases h2 with h | h <;> exact h rfl
    have hpv1_1 : p1 ≠ v1_1 := fun h => hpv1.ne (congrArg Subtype.val h)
    have hwv1_1 : w1 ≠ v1_1 := fun h => hwv1.ne (congrArg Subtype.val h)
    have hnodup_e : cyc.edges.Nodup := by
      dsimp only [cyc]
      simp only [Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨?_, ?_⟩
      · rintro (h | h)
        · exact hs2 (Or.inl hpw1) (Or.inl hpv1_1) h
        · exact hs2 (Or.inl hpv1_1) (Or.inr hwv1_1) h
      · intro h
        exact hs2 (Or.inl hwv1_1) (Or.inl hpw1.symm) h
    have hnodup_s : cyc.support.tail.Nodup := by
      dsimp only [cyc]
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨?_, ?_⟩
      · rintro (h | h)
        · exact hwv1_1 h
        · exact hpw1.symm h
      · intro h
        exact hpv1_1.symm h
    exact ⟨hnodup_e, by simp [cyc], hnodup_s⟩
  exact (hc (1 - a)).1 cyc hcyc

/-- Unconditional Theorem 6: `twinC4TriGraph` is NOT 2-degenerate. -/
theorem twinC4_tri_not_isDegenerateV_two {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ¬ IsDegenerateV (twinC4TriGraph G hpv2.ne hwv2.ne) 2 := by
  intro hdeg
  have hmax := twinC4_tri_maxDegree_le_four hmin hp4 hw4 hpv2 hwv2
  have hcard : Fintype.card {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} < Fintype.card V :=
    card_subtype_ne_lt v2
  exact twinC4_tri_not_hasTwoLF hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    (hmin.2.2.2 _ (twinC4TriGraph G hpv2.ne hwv2.ne) hcard hdeg hmax)

/-- Unconditional Reduction: If every non-2-degenerate `(2,3)`-sparse graph with `maxDegree ≤ 4`
has a 2-linear coloring, then every 2-degenerate graph with `maxDegree ≤ 4` has a 2-linear coloring. -/
theorem main_of_non2deg_sparse23_V
    (hnon2 : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      IsSparse23V H → ¬ IsDegenerateV H 2 → H.maxDegree ≤ 4 → HasTwoLF H) :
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
    obtain ⟨p, w, v1, v2, hp4, hw4, hv1, hv2, hpv1, hwv1, hpv2, hwv2, h12, hpw, _, _⟩ :=
      exists_induced_twinC4_of_min hmin
    have hsp := twinC4_tri_isSparse23V hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    have hnd := twinC4_tri_not_isDegenerateV_two hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    have hmx := twinC4_tri_maxDegree_le_four hmin hp4 hw4 hpv2 hwv2
    exact twinC4_tri_not_hasTwoLF hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
      (hnon2 _ (twinC4TriGraph H hpv2.ne hwv2.ne) hsp hnd hmx)

end MainReduction

end Arxiv200706066Sparse23Core
