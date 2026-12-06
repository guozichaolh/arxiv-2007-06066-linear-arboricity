import EvenDeg24SignExt

/-!
Phase 19 Milestone 19.1a -- Universal Pivot Existence & All-Degree-2 Base Case
(`EvenDeg24Base_core`):

1. Equiv & induced-degree helpers (`isDegenerateV_map_equiv_p19`, `degree_map_equiv_p19`,
   `isAcyclic_of_inj_hom_p19`, `isLinearColoringV_map_equiv_p19`, `isLinearColoringV_swap_p19`,
   `degree_induce_ne_eq_of_not_adj`, `degree_induce_eq_of_closed`,
   `isLinearColoringV_of_starGraph_p19`, `starGraph_degree_some_eq_p19`).
2. `exists_deg4_two_deg2_nbrs`: Every finite 2-degenerate `{2, 4}`-regular graph with `V_4 ≠ ∅`
   contains a degree-4 vertex `u` with at least 2 distinct degree-2 neighbors.
3. `forest_maxDeg2_all_deg2_bichrom`: Every finite acyclic graph of max degree `≤ 2` admits a
   `2`-LF making all degree-2 vertices bichromatic.
4. `signNoMono_of_all_deg2`: Every finite `2`-regular graph satisfies `SignNoMono`.
-/

namespace Arxiv200706066Even24BaseCore

open SimpleGraph Finset OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElimCore Arxiv200706066Sparse23Core Arxiv200706066Even24MinCECore
  Arxiv200706066Even24PivotCore Arxiv200706066Even24SignExtCore

section EquivAndDegreeHelpers

lemma isDegenerateV_map_equiv_p19 {U W : Type} [Fintype U] [Fintype W]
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
    exact (hadj x (e.symm z)).mp (by simpa using hz.2)
  exact hle.trans hcard

lemma degree_map_equiv_p19 {U W : Type} [Fintype U] [Fintype W]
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
    refine ⟨e.symm y, (mem_neighborFinset H u (e.symm y)).mpr
      ((hadj u (e.symm y)).mp (by simpa using hy)), by simp⟩

lemma sym2_map_inj_p19 {U W : Type} {f : U → W} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h
  induction a using Sym2.ind with | _ a1 a2 =>
  induction b using Sym2.ind with | _ b1 b2 =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

lemma isAcyclic_of_inj_hom_p19 {U W : Type} {H : SimpleGraph U} {G : SimpleGraph W}
    (f : H →g G) (hinj : Function.Injective f) (hG : G.IsAcyclic) : H.IsAcyclic := by
  intro u p hp
  rw [Walk.isCycle_def, Walk.isTrail_def] at hp
  refine hG (p.map f) ?_
  rw [Walk.isCycle_def, Walk.isTrail_def, Walk.edges_map, Walk.support_map, ← List.map_tail]
  refine ⟨hp.1.map (sym2_map_inj_p19 hinj), ?_, hp.2.2.map hinj⟩
  cases p with
  | nil => exact False.elim (hp.2.1 rfl)
  | cons _ _ => simp

lemma isLinearColoringV_map_equiv_p19 {U W : Type} [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W]
    (e : U ≃ W) (H : SimpleGraph U) [DecidableRel H.Adj]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hadj : ∀ u1 u2, G.Adj (e u1) (e u2) ↔ H.Adj u1 u2)
    (cG : Sym2 W → Fin 2) (hcG : IsLinearColoringV G cG) :
    IsLinearColoringV H (fun s => cG (Sym2.map e s)) := by
  classical
  let cH : Sym2 U → Fin 2 := fun s => cG (Sym2.map e s)
  rw [isLinearColoringV_iff_degree] at hcG ⊢
  intro i
  let fHom : colorClassV H cH i →g colorClassV G cG i :=
    { toFun := e
      map_rel' := fun {x y} hxy => by
        rw [colorClassV_adj] at hxy ⊢
        exact ⟨(hadj x y).mpr hxy.1, hxy.2⟩ }
  refine ⟨isAcyclic_of_inj_hom_p19 fHom e.injective (hcG i).1, fun u => ?_⟩
  have hle : (colorClassV H cH i).degree u ≤ (colorClassV G cG i).degree (e u) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
    intro z hz
    rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hz ⊢
    exact ⟨(hadj u z).mpr hz.1, hz.2⟩
  exact hle.trans ((hcG i).2 (e u))

lemma isLinearColoringV_swap_p19 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Sym2 V → Fin 2} (hc : IsLinearColoringV G c) :
    IsLinearColoringV G (fun s => opp2 (c s)) := by
  rw [isLinearColoringV_iff_degree] at hc ⊢
  intro i
  let fHom : colorClassV G (fun s => opp2 (c s)) i →g colorClassV G c (opp2 i) :=
    { toFun := id
      map_rel' := fun {x y} hxy => by
        rw [colorClassV_adj] at hxy ⊢
        exact ⟨hxy.1, by simpa [opp2_opp2] using congrArg opp2 hxy.2⟩ }
  refine ⟨isAcyclic_of_inj_hom_p19 fHom Function.injective_id (hc (opp2 i)).1, fun u => ?_⟩
  have hle : (colorClassV G (fun s => opp2 (c s)) i).degree u ≤ (colorClassV G c (opp2 i)).degree u := by
    classical
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn id ?_ Function.injective_id.injOn
    intro z hz
    rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hz ⊢
    exact ⟨hz.1, by simpa [opp2_opp2] using congrArg opp2 hz.2⟩
  exact hle.trans ((hc (opp2 i)).2 u)

lemma degree_induce_le_p19 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    [Fintype {x : V // x ∈ S}] [DecidableRel (G.induce S).Adj]
    (z : {x : V // x ∈ S}) : (G.induce S).degree z ≤ G.degree z.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun x hx => by rw [Finset.mem_coe, mem_neighborFinset] at hx ⊢; exact hx)
    Subtype.val_injective.injOn

lemma degree_induce_ne_eq_of_not_adj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v z : V} (hzv : z ≠ v) (hn : ¬ G.Adj z v)
    [Fintype {x : V // x ∈ ({y : V | y ≠ v} : Set V)}]
    [DecidableRel (G.induce ({y : V | y ≠ v} : Set V)).Adj] :
    (G.induce ({y : V | y ≠ v} : Set V)).degree ⟨z, hzv⟩ = G.degree z := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro x hx; rw [mem_neighborFinset] at hx ⊢; exact hx
  · intro y hy; rw [mem_neighborFinset] at hy
    have hyv : y ≠ v := fun h => hn (h ▸ hy)
    exact ⟨⟨y, hyv⟩, (mem_neighborFinset _ _ _).mpr hy, rfl⟩

lemma degree_induce_eq_of_closed {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V)
    [Fintype {x : V // x ∈ S}] [DecidableRel (G.induce S).Adj]
    (z : {x : V // x ∈ S}) (hclosed : ∀ y, G.Adj z.1 y → y ∈ S) :
    (G.induce S).degree z = G.degree z.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro x hx; rw [mem_neighborFinset] at hx ⊢; exact hx
  · intro y hy; rw [mem_neighborFinset] at hy
    exact ⟨⟨y, hclosed y hy⟩, (mem_neighborFinset _ _ _).mpr hy, rfl⟩

lemma isLinearColoringV_of_starGraph_p19 {U : Type} [Fintype U] [DecidableEq U]
    {H : SimpleGraph U} [DecidableRel H.Adj] (w1 w2 : U)
    (cstar : Sym2 (Option U) → Fin 2)
    (hcstar : IsLinearColoringV (starGraph H w1 w2) cstar) :
    IsLinearColoringV H (fun s => cstar (Sym2.map some s)) := by
  classical
  let cH : Sym2 U → Fin 2 := fun s => cstar (Sym2.map some s)
  rw [isLinearColoringV_iff_degree] at hcstar ⊢
  intro i
  let fHom : colorClassV H cH i →g colorClassV (starGraph H w1 w2) cstar i :=
    { toFun := some
      map_rel' := fun {x y} hxy => by
        rw [colorClassV_adj] at hxy ⊢
        exact ⟨hxy.1, hxy.2⟩ }
  refine ⟨isAcyclic_of_inj_hom_p19 fHom (Option.some_injective U) (hcstar i).1, fun u => ?_⟩
  have hle : (colorClassV H cH i).degree u ≤ (colorClassV (starGraph H w1 w2) cstar i).degree (some u) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn some ?_ (Option.some_injective U).injOn
    intro z hz
    rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hz ⊢
    exact ⟨hz.1, hz.2⟩
  exact hle.trans ((hcstar i).2 (some u))

lemma starGraph_degree_some_eq_p19 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v1 v2 w1 w2 z : V}
    (honly1 : ∀ x, G.Adj v1 x → x = u ∨ x = w1)
    (honly2 : ∀ x, G.Adj v2 x → x = u ∨ x = w2)
    (h12 : v1 ≠ v2) (_hw1u : w1 ≠ u) (hv1w1 : G.Adj v1 w1)
    (_hw2u : w2 ≠ u) (hv2w2 : G.Adj v2 w2)
    (hw12 : w1 ≠ w2) (hw1v2 : w1 ≠ v2) (hw2v1 : w2 ≠ v1)
    (hz1 : z ≠ v1) (hz2 : z ≠ v2) (hzu : z ≠ u) :
    let V1 := {y : V // y ≠ v2}
    let G1 := G.induce ({y : V | y ≠ v2} : Set V)
    let G12 := G1.induce ({x : V1 | x ≠ ⟨v1, h12⟩} : Set V1)
    let w1_12 : {x : V1 | x ≠ ⟨v1, h12⟩} := ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
    let w2_12 : {x : V1 | x ≠ ⟨v1, h12⟩} := ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩
    let z12 : {x : V1 | x ≠ ⟨v1, h12⟩} := ⟨⟨z, hz2⟩, fun h => hz1 (congrArg Subtype.val h)⟩
    (starGraph G12 w1_12 w2_12).degree (some z12) = G.degree z := by
  classical
  intro V1 G1 G12 w1_12 w2_12 z12
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => match y with | none => if z = w1 then v1 else v2 | some t => t.1.1) ?_ ?_ ?_
  · intro y hy
    rw [mem_neighborFinset] at hy ⊢
    cases y with
    | none =>
      rcases (starGraph_some_none G12 w1_12 w2_12 z12).mp hy with h | h
      · have hzw1 : z = w1 := congrArg (fun a => a.1.1) h
        rw [if_pos hzw1, hzw1]; exact hv1w1.symm
      · have hzw2 : z = w2 := congrArg (fun a => a.1.1) h
        have hne : z ≠ w1 := fun hs => hw12 (hs.symm.trans hzw2)
        rw [if_neg hne, hzw2]; exact hv2w2.symm
    | some t => exact hy
  · intro y1 hy1 y2 hy2 heq
    rw [mem_neighborFinset] at hy1 hy2
    cases y1 with
    | none =>
      cases y2 with
      | none => rfl
      | some t2 =>
        exfalso
        by_cases hzw1 : z = w1
        · rw [if_pos hzw1] at heq; exact t2.2 (Subtype.ext heq.symm)
        · rw [if_neg hzw1] at heq; exact t2.1.2 heq.symm
    | some t1 =>
      cases y2 with
      | none =>
        exfalso
        by_cases hzw1 : z = w1
        · rw [if_pos hzw1] at heq; exact t1.2 (Subtype.ext heq)
        · rw [if_neg hzw1] at heq; exact t1.1.2 heq
      | some t2 => exact congrArg some (Subtype.ext (Subtype.ext heq))
  · intro x hx
    rw [mem_neighborFinset] at hx
    by_cases hxv1 : x = v1
    · subst hxv1
      have hzw1 : z = w1 := (honly1 z hx.symm).resolve_left hzu
      refine ⟨none, (mem_neighborFinset _ _ _).mpr ?_, if_pos hzw1⟩
      rw [starGraph_some_none]; exact Or.inl (Subtype.ext (Subtype.ext hzw1))
    · by_cases hxv2 : x = v2
      · subst hxv2
        have hzw2 : z = w2 := (honly2 z hx.symm).resolve_left hzu
        have hnw1 : z ≠ w1 := fun h => hw12 (h.symm.trans hzw2)
        refine ⟨none, (mem_neighborFinset _ _ _).mpr ?_, if_neg hnw1⟩
        rw [starGraph_some_none]; exact Or.inr (Subtype.ext (Subtype.ext hzw2))
      · let x12 : {x : V1 | x ≠ ⟨v1, h12⟩} := ⟨⟨x, hxv2⟩, fun h => hxv1 (congrArg Subtype.val h)⟩
        exact ⟨some x12, (mem_neighborFinset _ _ _).mpr hx, rfl⟩

end EquivAndDegreeHelpers

section UniversalPivot

/-- In every finite 2-degenerate `{2, 4}`-regular graph with `V_4 ≠ ∅`, some degree-4 vertex `u`
has at least 2 distinct degree-2 neighbors. -/
theorem exists_deg4_two_deg2_nbrs {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (heven : IsEvenDeg24 G) (hv4 : ∃ v : V, G.degree v = 4) :
    ∃ u v1 v2 : V, G.degree u = 4 ∧ G.degree v1 = 2 ∧ G.degree v2 = 2 ∧
      G.Adj u v1 ∧ G.Adj u v2 ∧ v1 ≠ v2 := by
  classical
  let S4 : Finset V := Finset.univ.filter (fun v => G.degree v = 4)
  have hS4 : S4.Nonempty := by
    obtain ⟨v0, hv0⟩ := hv4
    exact ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ v0, hv0⟩⟩
  obtain ⟨u, huS4, hu_le2⟩ := hdeg S4 hS4
  have hu4 : G.degree u = 4 := (Finset.mem_filter.mp huS4).2
  let N := G.neighborFinset u
  let A := N.filter (fun v => G.degree v = 4)
  let B := N.filter (fun v => G.degree v = 2)
  have hA_sub : A ⊆ S4.filter (G.Adj u) := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.2⟩, (mem_neighborFinset G u v).mp hv.1⟩
  have hA_le : A.card ≤ 2 := (Finset.card_le_card hA_sub).trans hu_le2
  have hunion : A ∪ B = N := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, A, B]
    constructor
    · rintro (⟨hN, _⟩ | ⟨hN, _⟩) <;> exact hN
    · intro hN
      rcases heven v with h2 | h4
      · exact Or.inr ⟨hN, h2⟩
      · exact Or.inl ⟨hN, h4⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rw [Finset.mem_filter] at hvA hvB
    omega
  have hN_card : N.card = 4 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hu4]
  have hsum : A.card + B.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hN_card]
  have hB_ge2 : 2 ≤ B.card := by omega
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v1, hv1B⟩ := hB_ne
  have hBe_pos : 0 < (B.erase v1).card := by
    rw [Finset.card_erase_of_mem hv1B]
    omega
  obtain ⟨v2, hv2Be⟩ := Finset.card_pos.mp hBe_pos
  have hv12 : v1 ≠ v2 := (Finset.ne_of_mem_erase hv2Be).symm
  have hv2B := Finset.mem_of_mem_erase hv2Be
  rw [Finset.mem_filter, mem_neighborFinset] at hv1B hv2B
  exact ⟨u, v1, v2, hu4, hv1B.2, hv2B.2, hv1B.1, hv2B.1, hv12⟩

end UniversalPivot

section ForestBichromatic

/-- Every finite acyclic graph of maximum degree `≤ 2` admits a `2`-LF making all degree-2
vertices bichromatic. -/
theorem forest_maxDeg2_all_deg2_bichrom : ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V ≤ n → ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
    H.IsAcyclic → (∀ v : V, H.degree v ≤ 2) →
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV H c ∧
      ∀ v : V, H.degree v = 2 → ∃ y1 y2 : V, H.Adj v y1 ∧ H.Adj v y2 ∧ c s(v, y1) ≠ c s(v, y2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ hcard H _ hac hmax
    by_cases hpos : ∃ v : V, 1 ≤ H.degree v
    · let S : Finset V := Finset.univ.filter (fun v => 1 ≤ H.degree v)
      have hS : S.Nonempty := by
        obtain ⟨v0, hv0⟩ := hpos
        exact ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ v0, hv0⟩⟩
      obtain ⟨x, hxS, hx_le1⟩ := exists_deg_le_one_of_isAcyclic H hac hS
      have hx_pos : 1 ≤ H.degree x := (Finset.mem_filter.mp hxS).2
      have hN_sub : H.neighborFinset x ⊆ S.filter (H.Adj x) := by
        intro y hy
        rw [mem_neighborFinset] at hy
        have hy_pos : 1 ≤ H.degree y := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset H y x).mpr hy.symm⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_pos⟩, hy⟩
      have hx1 : H.degree x = 1 := by
        have hle := (SimpleGraph.card_neighborFinset_eq_degree H x).symm.le.trans
          ((Finset.card_le_card hN_sub).trans hx_le1)
        omega
      have hx_ne : (H.neighborFinset x).Nonempty :=
        Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
      obtain ⟨y, hyN⟩ := hx_ne
      have hxy : H.Adj x y := (mem_neighborFinset H x y).mp hyN
      have honly_x : ∀ w : V, H.Adj x w → w = y := by
        intro w hw
        have hcard1 : (H.neighborFinset x).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hx1]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        have hy_eq : y = z := Finset.mem_singleton.mp (hz ▸ hyN)
        have hw_eq : w = z := Finset.mem_singleton.mp (hz ▸ (mem_neighborFinset H x w).mpr hw)
        exact hw_eq.trans hy_eq.symm
      let V' := {z : V // z ≠ x}
      let H' := H.induce ({z : V | z ≠ x} : Set V)
      have hcard' : Fintype.card V' + 1 = Fintype.card V := by
        simpa [V'] using card_induce_ne_add_one x
      have hlt : Fintype.card V' < n := by omega
      have hac' : H'.IsAcyclic :=
        isAcyclic_of_inj_hom_p19 (Embedding.induce ({z : V | z ≠ x} : Set V)).toHom
          Subtype.val_injective hac
      have hmax' : ∀ z : V', H'.degree z ≤ 2 :=
        fun z => (degree_induce_le_p19 H ({z : V | z ≠ x} : Set V) z).trans (hmax z.1)
      obtain ⟨c', hc', hbi'⟩ := ih (Fintype.card V') hlt (le_refl _) H' hac' hmax'
      let y' : V' := ⟨y, hxy.ne'⟩
      have hdeg_y' : H'.degree y' + 1 = H.degree y := degree_induce_ne_add_one H hxy
      have hy'_le1 : H'.degree y' ≤ 1 := by
        have := hmax y
        omega
      by_cases hy'_zero : H'.degree y' = 0
      · have hroom : (colorClassV H' c' 0).degree y' ≤ 1 := by
          have := degree_le_of_le (colorClassV_le H' c' 0) y'
          omega
        let c := extendColoring x c' (fun _ => 0)
        refine ⟨c, isLinearColoringV_extend_deg1 H hxy honly_x c' hc' 0 hroom, fun v hv2 => ?_⟩
        have hvx : v ≠ x := fun h => by rw [h] at hv2; omega
        have hvy : v ≠ y := fun h => by rw [h] at hv2; omega
        let v' : V' := ⟨v, hvx⟩
        have hnot_vx : ¬ H.Adj v x := fun hadj => hvy (honly_x v hadj.symm)
        have hdeg_v' : H'.degree v' = H.degree v := degree_induce_ne_eq_of_not_adj H hvx hnot_vx
        obtain ⟨y1', y2', hy1', hy2', hdiff'⟩ := hbi' v' (by omega)
        refine ⟨y1'.1, y2'.1, hy1', hy2', ?_⟩
        dsimp only [c]
        rw [extendColoring_ne x v y1'.1 c' _ hvx y1'.2,
          extendColoring_ne x v y2'.1 c' _ hvx y2'.2]
        exact hdiff'
      · have hy'_one : H'.degree y' = 1 := by omega
        have hy2 : H.degree y = 2 := by omega
        have hy'_ne : (H'.neighborFinset y').Nonempty :=
          Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hy'_one]; omega)
        obtain ⟨w', hw'⟩ := hy'_ne
        have hyw' : H'.Adj y' w' := (mem_neighborFinset H' y' w').mp hw'
        let cy := c' s(y', w')
        let i0 := opp2 cy
        have hcw_pos : 1 ≤ (colorClassV H' c' cy).degree y' := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w', (mem_neighborFinset _ y' w').mpr ((colorClassV_adj H' c' cy y' w').mpr ⟨hyw', rfl⟩)⟩
        have hi0_room : (colorClassV H' c' i0).degree y' ≤ 1 := by
          have hs := colorClassV_degree_add H' c' y' cy
          change (colorClassV H' c' cy).degree y' + (colorClassV H' c' i0).degree y' = H'.degree y' at hs
          omega
        let c := extendColoring x c' (fun _ => i0)
        refine ⟨c, isLinearColoringV_extend_deg1 H hxy honly_x c' hc' i0 hi0_room, fun v hv2 => ?_⟩
        have hvx : v ≠ x := fun h => by rw [h] at hv2; omega
        by_cases hvy : v = y
        · rw [hvy]
          refine ⟨w'.1, x, hyw', hxy.symm, ?_⟩
          have h1 : c s(y, w'.1) = cy := by
            dsimp only [c]; exact extendColoring_ne x y w'.1 c' _ hxy.ne' w'.2
          have h2 : c s(y, x) = i0 := by
            dsimp only [c]; exact extendColoring_self_right x y c' _
          rw [h1, h2]
          exact (opp2_ne cy).symm
        · let v' : V' := ⟨v, hvx⟩
          have hnot_vx : ¬ H.Adj v x := fun hadj => hvy (honly_x v hadj.symm)
          have hdeg_v' : H'.degree v' = H.degree v := degree_induce_ne_eq_of_not_adj H hvx hnot_vx
          obtain ⟨y1', y2', hy1', hy2', hdiff'⟩ := hbi' v' (by omega)
          refine ⟨y1'.1, y2'.1, hy1', hy2', ?_⟩
          dsimp only [c]
          rw [extendColoring_ne x v y1'.1 c' _ hvx y1'.2,
            extendColoring_ne x v y2'.1 c' _ hvx y2'.2]
          exact hdiff'
    · push Not at hpos
      have hall0 : ∀ v : V, H.degree v = 0 := fun v => Nat.lt_one_iff.mp (hpos v)
      have hnone : ∀ u v : V, ¬ H.Adj u v := fun u v huv => by
        have := Finset.card_pos.mpr ⟨v, (mem_neighborFinset H u v).mpr huv⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree, hall0 u] at this
        omega
      refine ⟨fun _ => 0, (isLinearColoringV_iff_degree H (fun _ => 0)).mpr fun i => ⟨?_, ?_⟩, fun v hv2 => ?_⟩
      · intro u p hp
        have hlen := hp.three_le_length
        cases p with
        | nil => simp at hlen
        | cons huv _ => exact hnone _ _ ((colorClassV_adj H _ i _ _).mp huv).1
      · intro v
        exact (degree_le_of_le (colorClassV_le H (fun _ => 0) i) v).trans (by rw [hall0 v]; omega)
      · rw [hall0 v] at hv2; omega

end ForestBichromatic

section AllDeg2BaseCase

private lemma walk_first_edge_adj_p19 {W : Type} {H : SimpleGraph W} {a b : W}
    (w : H.Walk a b) (hne : a ≠ b) :
    ∃ y ∈ w.support, H.Adj a y ∧ s(a, y) ∈ w.edges := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons hadj r => exact ⟨_, List.mem_cons_of_mem _ (Walk.start_mem_support r), hadj, by simp⟩

private lemma trail_two_adj_mid_p19 {W : Type} {H : SimpleGraph W} :
    ∀ {a b : W} (w : H.Walk a b), w.IsTrail → ∀ x ∈ w.support, x ≠ a → x ≠ b →
    ∃ y1 y2 : W, y1 ∈ w.support ∧ y2 ∈ w.support ∧ y1 ≠ y2 ∧ H.Adj x y1 ∧ H.Adj x y2 := by
  intro a b w
  induction w with
  | nil =>
    intro _ x hx hxa _
    simp at hx
    exact False.elim (hxa hx)
  | @cons a c b hadj r ih =>
    intro hw x hx hxa hxb
    have hx_r : x ∈ r.support := by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact False.elim (hxa rfl)
      · exact hx'
    by_cases hxc : x = c
    · subst hxc
      obtain ⟨y2, hy2_r, hcy2, hed2⟩ := walk_first_edge_adj_p19 r hxb
      have hnodup : s(a, x) ∉ r.edges := (List.nodup_cons.mp hw.edges_nodup).1
      have hne12 : a ≠ y2 := by
        intro heq
        subst heq
        rw [Sym2.eq_swap] at hed2
        exact hnodup hed2
      exact ⟨a, y2, by simp, List.mem_cons_of_mem _ hy2_r, hne12, hadj.symm, hcy2⟩
    · obtain ⟨y1, y2, hy1, hy2, h12, ha1, ha2⟩ := ih hw.of_cons x hx_r hxc hxb
      exact ⟨y1, y2, List.mem_cons_of_mem _ hy1, List.mem_cons_of_mem _ hy2, h12, ha1, ha2⟩

private lemma isCycle_two_adj_in_support_p19 {W : Type} {H : SimpleGraph W} {z0 : W}
    (p : H.Walk z0 z0) (hp : p.IsCycle) (x : W) (hx : x ∈ p.support) :
    ∃ y1 y2 : W, y1 ∈ p.support ∧ y2 ∈ p.support ∧ y1 ≠ y2 ∧ H.Adj x y1 ∧ H.Adj x y2 := by
  have hlen := hp.three_le_length
  have htr : p.IsTrail := by
    have h := hp
    rw [Walk.isCycle_def] at h
    exact h.1
  cases p with
  | nil => simp at hlen
  | @cons _ c _ hadj q =>
    have hcz : c ≠ z0 := by
      intro h
      subst h
      cases q with
      | nil => simp at hlen
      | cons _ r =>
        have hnd : (c :: c :: r.support.tail).Nodup := by
          simpa using hp.support_nodup
        simp at hnd
    by_cases hxz0 : x = z0
    · subst hxz0
      obtain ⟨y2, hy2_rev, hzy2, hed2⟩ := walk_first_edge_adj_p19 q.reverse hcz.symm
      rw [Walk.edges_reverse, List.mem_reverse] at hed2
      rw [Walk.support_reverse, List.mem_reverse] at hy2_rev
      have hnodup : s(x, c) ∉ q.edges := (List.nodup_cons.mp htr.edges_nodup).1
      have hne : c ≠ y2 := by
        intro heq
        subst heq
        exact hnodup hed2
      exact ⟨c, y2, List.mem_cons_of_mem _ (Walk.start_mem_support q),
        List.mem_cons_of_mem _ hy2_rev, hne, hadj, hzy2⟩
    · have hxq : x ∈ q.support := (List.mem_cons.mp hx).resolve_left hxz0
      by_cases hxc : x = c
      · subst hxc
        obtain ⟨y2, hy2_q, hcy2, hed2⟩ := walk_first_edge_adj_p19 q hcz
        have hnodup : s(z0, x) ∉ q.edges := (List.nodup_cons.mp htr.edges_nodup).1
        have hne : z0 ≠ y2 := by
          intro heq
          subst heq
          rw [Sym2.eq_swap] at hed2
          exact hnodup hed2
        exact ⟨z0, y2, by simp, List.mem_cons_of_mem _ hy2_q, hne, hadj.symm, hcy2⟩
      · obtain ⟨y1, y2, hy1, hy2, h12, ha1, ha2⟩ :=
          trail_two_adj_mid_p19 q htr.of_cons x hxq hxc hxz0
        exact ⟨y1, y2, List.mem_cons_of_mem _ hy1, List.mem_cons_of_mem _ hy2, h12, ha1, ha2⟩

private lemma induce_reachable_drop_isAcyclic_p19 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hall2 : ∀ v : V, G.degree v = 2) (v0 : V) :
    ((G.induce ({x : V | G.Reachable v0 x} : Set V)).induce
      ({z : {x : V | G.Reachable v0 x} | z ≠ ⟨v0, Reachable.refl v0⟩} : Set _)).IsAcyclic := by
  let VC := {x : V | G.Reachable v0 x}
  intro z0 p hp
  have hinj : Function.Injective (fun z : {z : VC // z ≠ ⟨v0, Reachable.refl v0⟩} => z.1.1) :=
    fun a b h => Subtype.ext (Subtype.ext h)
  classical
  let S : Finset V := p.support.toFinset.image (fun z => z.1.1)
  have hclosed : ∀ x ∈ S, ∀ y : V, G.Adj x y → y ∈ S := by
    intro x hx y hxy
    rcases Finset.mem_image.mp hx with ⟨zx, hzx_p, rfl⟩
    rw [List.mem_toFinset] at hzx_p
    obtain ⟨y1, y2, hy1_p, hy2_p, h12, ha1, ha2⟩ := isCycle_two_adj_in_support_p19 p hp zx hzx_p
    have hsub : ({y1.1.1, y2.1.1} : Finset V) ⊆ G.neighborFinset zx.1.1 := by
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl <;> assumption
    have hcard_pair : ({y1.1.1, y2.1.1} : Finset V).card = 2 :=
      Finset.card_pair (fun h => h12 (hinj h))
    have heq_set : ({y1.1.1, y2.1.1} : Finset V) = G.neighborFinset zx.1.1 := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [SimpleGraph.card_neighborFinset_eq_degree, hall2 zx.1.1, hcard_pair]
    have hyN : y ∈ ({y1.1.1, y2.1.1} : Finset V) := by
      rw [heq_set, mem_neighborFinset]; exact hxy
    rw [Finset.mem_insert, Finset.mem_singleton] at hyN
    rw [Finset.mem_image]
    rcases hyN with rfl | rfl
    · exact ⟨y1, List.mem_toFinset.mpr hy1_p, rfl⟩
    · exact ⟨y2, List.mem_toFinset.mpr hy2_p, rfl⟩
  have hwalk_closed : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S := by
    intro a b q
    induction q with
    | nil => exact fun h => h
    | @cons a c b hac _ ih => exact fun ha => ih (hclosed a ha c hac)
  obtain ⟨q_walk⟩ := z0.1.2.symm
  have hv0_S : v0 ∈ S :=
    hwalk_closed q_walk (Finset.mem_image.mpr ⟨z0, List.mem_toFinset.mpr (Walk.start_mem_support p), rfl⟩)
  rcases Finset.mem_image.mp hv0_S with ⟨zv0, _, hzv0⟩
  exact zv0.2 (Subtype.ext hzv0)

private lemma exists_liftSubgraphWalk_p19 {W : Type} {H1 : SimpleGraph W} {S : Set W}
    {H2 : SimpleGraph {x : W // x ∈ S}}
    (hm : ∀ x y : {w : W // w ∈ S}, H1.Adj x.1 y.1 → H2.Adj x y)
    (hm' : ∀ x y : {w : W // w ∈ S}, H2.Adj x y → H1.Adj x.1 y.1) :
    ∀ {a b : W} (q : H1.Walk a b) (ha : a ∈ S) (hb : b ∈ S),
      (∀ x ∈ q.support, x ∈ S) →
      ∃ p : H2.Walk ⟨a, ha⟩ ⟨b, hb⟩,
        p.map ({ toFun := Subtype.val, map_rel' := fun {x y} h => hm' x y h } : H2 →g H1) = q := by
  intro a b q
  induction q with
  | nil => intro ha hb _; exact ⟨.nil, rfl⟩
  | @cons a c b hadj r ih =>
    intro ha hb hsupp
    have hc : c ∈ S := hsupp c (List.mem_cons_of_mem _ (Walk.start_mem_support r))
    obtain ⟨pr, hpr⟩ := ih hc hb (fun x hx => hsupp x (List.mem_cons_of_mem _ hx))
    exact ⟨.cons (hm ⟨a, ha⟩ ⟨c, hc⟩ hadj) pr, congrArg (Walk.cons hadj) hpr⟩

/-- Base case `V_4 = ∅`: every finite `2`-regular graph satisfies `SignNoMono` for every `σ`. -/
theorem signNoMono_of_all_deg2 : ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V ≤ n → ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 2) → ∀ σ : V → Fin 2,
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ hcard G _ hall2 σ
    by_cases hne : IsEmpty V
    · refine ⟨fun _ => 0, (isLinearColoringV_iff_degree G (fun _ => 0)).mpr fun i => ⟨?_, ?_⟩, ?_⟩
      · intro u; exact hne.elim u
      · intro u; exact hne.elim u
      · intro u; exact hne.elim u
    · rw [not_isEmpty_iff] at hne
      obtain ⟨v0⟩ := hne
      classical
      let C : Set V := {x : V | G.Reachable v0 x}
      let CR : Set V := {x : V | ¬ G.Reachable v0 x}
      let VC := {x : V // x ∈ C}
      let VCR := {x : V // x ∈ CR}
      let GC := G.induce C
      let GCR := G.induce CR
      have hGC_deg2 : ∀ z : VC, GC.degree z = 2 := fun z =>
        (degree_induce_eq_of_closed G C z fun y hy => z.2.trans (Adj.reachable hy)).trans (hall2 z.1)
      have hGCR_deg2 : ∀ z : VCR, GCR.degree z = 2 := fun z =>
        (degree_induce_eq_of_closed G CR z fun y hy hvy => z.2 (hvy.trans (Adj.reachable hy.symm))).trans (hall2 z.1)
      have hcardR : Fintype.card VCR < Fintype.card V := by
        rw [Fintype.card_subtype]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
          have hv0 : v0 ∈ Finset.univ.filter (fun x : V => x ∈ CR) := by rw [heq]; exact Finset.mem_univ v0
          exact (Finset.mem_filter.mp hv0).2 (Reachable.refl v0)⟩)
      obtain ⟨cR, hcR, hsigR⟩ :=
        ih (Fintype.card VCR) (lt_of_lt_of_le hcardR hcard) (le_refl _) GCR hGCR_deg2 (fun x => σ x.1)
      let v0c : VC := ⟨v0, Reachable.refl v0⟩
      let S0 : Set VC := {z : VC | z ≠ v0c}
      let V0 := {z : VC // z ∈ S0}
      let H0 := GC.induce S0
      have hac0 : H0.IsAcyclic := induce_reachable_drop_isAcyclic_p19 G hall2 v0
      have hmax0 : ∀ z : V0, H0.degree z ≤ 2 := fun z => (degree_induce_le_p19 GC S0 z).trans (by rw [hGC_deg2 z.1])
      obtain ⟨c0, hc0, hbi0⟩ := forest_maxDeg2_all_deg2_bichrom (Fintype.card V0) (le_refl _) H0 hac0 hmax0
      obtain ⟨u, w, huw, huv0, hwv0, honly0⟩ := exists_pair_of_degree_eq_two GC (hGC_deg2 v0c)
      let u0 : V0 := ⟨u, huv0.ne'⟩
      let w0 : V0 := ⟨w, hwv0.ne'⟩
      have huw0 : u0 ≠ w0 := fun h => huw (congrArg Subtype.val h)
      have hdeg_u0 : H0.degree u0 = 1 := by
        have h1 : H0.degree u0 + 1 = GC.degree u := by convert degree_induce_ne_add_one GC huv0 using 2
        have h2 := hGC_deg2 u
        omega
      have hdeg_w0 : H0.degree w0 = 1 := by
        have h1 : H0.degree w0 + 1 = GC.degree w := by convert degree_induce_ne_add_one GC hwv0 using 2
        have h2 := hGC_deg2 w
        omega
      have hne_u0 : (H0.neighborFinset u0).Nonempty :=
        Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_u0]; omega)
      have hne_w0 : (H0.neighborFinset w0).Nonempty :=
        Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_w0]; omega)
      obtain ⟨yu, hyu⟩ := hne_u0
      obtain ⟨yw, hyw⟩ := hne_w0
      have hyu_adj : H0.Adj u0 yu := (mem_neighborFinset H0 u0 yu).mp hyu
      have hyw_adj : H0.Adj w0 yw := (mem_neighborFinset H0 w0 yw).mp hyw
      have hC_sol : ∃ cC : Sym2 VC → Fin 2, IsLinearColoringV GC cC ∧
          (∀ z : VC, ¬ (∀ y : VC, GC.Adj z y → cC s(z, y) = σ z.1)) := by
        let cu := c0 s(u0, yu)
        let cw := c0 s(w0, yw)
        have hcu_deg : (colorClassV H0 c0 cu).degree u0 = 1 := by
          have hpos : 1 ≤ (colorClassV H0 c0 cu).degree u0 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨yu, (mem_neighborFinset _ u0 yu).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyu_adj, rfl⟩)⟩
          have hle := degree_le_of_le (colorClassV_le H0 c0 cu) u0
          omega
        have hcw_deg : (colorClassV H0 c0 cw).degree w0 = 1 := by
          have hpos : 1 ≤ (colorClassV H0 c0 cw).degree w0 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨yw, (mem_neighborFinset _ w0 yw).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyw_adj, rfl⟩)⟩
          have hle := degree_le_of_le (colorClassV_le H0 c0 cw) w0
          omega
        by_cases hdiff : cu = cw
        · let b0 := σ v0
          let c0' : Sym2 V0 → Fin 2 := if cu = b0 then c0 else fun s => opp2 (c0 s)
          have hc0' : IsLinearColoringV H0 c0' := by
            by_cases hcb : cu = b0
            · simpa [c0', hcb] using hc0
            · simpa [c0', hcb] using isLinearColoringV_swap_p19 H0 hc0
          have hc0'_u : c0' s(u0, yu) = b0 := by
            by_cases hcb : cu = b0
            · have h1 : c0' s(u0, yu) = cu := by simp [c0', hcb, cu]
              exact h1.trans hcb
            · have h1 : c0' s(u0, yu) = opp2 cu := by simp [c0', hcb, cu]
              have hopp : opp2 cu = b0 := by
                simpa [opp2_opp2] using congrArg opp2 (fin2_ne_iff_eq_opp2.mp hcb)
              exact h1.trans hopp
          have hc0'_w : c0' s(w0, yw) = b0 := by
            by_cases hcb : cu = b0
            · have h1 : c0' s(w0, yw) = cw := by simp [c0', hcb, cw]
              exact h1.trans (hdiff.symm.trans hcb)
            · have h1 : c0' s(w0, yw) = opp2 cw := by simp [c0', hcb, cw]
              have hopp : opp2 cu = b0 := by
                simpa [opp2_opp2] using congrArg opp2 (fin2_ne_iff_eq_opp2.mp hcb)
              rw [← hdiff] at h1
              exact h1.trans hopp
          have hdeg_u_zero : (colorClassV H0 c0' (opp2 b0)).degree u0 = 0 := by
            have hu_b : 1 ≤ (colorClassV H0 c0' b0).degree u0 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨yu, (mem_neighborFinset _ u0 yu).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyu_adj, hc0'_u⟩)⟩
            have hs := colorClassV_degree_add H0 c0' u0 b0
            omega
          have hdeg_w_zero : (colorClassV H0 c0' (opp2 b0)).degree w0 = 0 := by
            have hw_b : 1 ≤ (colorClassV H0 c0' b0).degree w0 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨yw, (mem_neighborFinset _ w0 yw).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyw_adj, hc0'_w⟩)⟩
            have hs := colorClassV_degree_add H0 c0' w0 b0
            omega
          have hnr := not_reachable_of_degree_zero hdeg_u_zero huw0
          let cC := extendColoring v0c c0' (fun _ => opp2 b0)
          refine ⟨cC, isLinearColoringV_extend_deg2_same GC huw huv0 hwv0 (fun z hz => (honly0 z).mp hz) c0' hc0' (opp2 b0)
            (hdeg_u_zero.le.trans (Nat.zero_le 1))
            (hdeg_w_zero.le.trans (Nat.zero_le 1))
            hnr, fun z hall => ?_⟩
          by_cases hzv : z = v0c
          · rw [hzv] at hall
            have he := hall u huv0
            have hx : cC s(v0c, u) = opp2 b0 := extendColoring_self_left v0c u c0' _
            rw [hx] at he
            exact opp2_ne b0 he
          · by_cases hzu : z = u
            · rw [hzu] at hall
              have h1 := hall v0c huv0.symm
              have h2 := hall yu.1 hyu_adj
              have h1eq : cC s(u, v0c) = opp2 b0 := extendColoring_self_right v0c u c0' _
              have h2eq : cC s(u, yu.1) = b0 := by
                dsimp only [cC]; rw [extendColoring_ne v0c u yu.1 c0' _ huv0.ne' yu.2]; exact hc0'_u
              rw [h1eq] at h1; rw [h2eq] at h2
              exact opp2_ne b0 (h1.trans h2.symm)
            · by_cases hzw : z = w
              · rw [hzw] at hall
                have h1 := hall v0c hwv0.symm
                have h2 := hall yw.1 hyw_adj
                have h1eq : cC s(w, v0c) = opp2 b0 := extendColoring_self_right v0c w c0' _
                have h2eq : cC s(w, yw.1) = b0 := by
                  dsimp only [cC]; rw [extendColoring_ne v0c w yw.1 c0' _ hwv0.ne' yw.2]; exact hc0'_w
                rw [h1eq] at h1; rw [h2eq] at h2
                exact opp2_ne b0 (h1.trans h2.symm)
              · let z0 : V0 := ⟨z, hzv⟩
                have hnot_zv : ¬ GC.Adj z v0c := fun hadj => by
                  rcases (honly0 z).mp hadj.symm with h | h <;> [exact hzu h; exact hzw h]
                have hdeg_z0 : H0.degree z0 = 2 :=
                  (degree_induce_ne_eq_of_not_adj GC hzv hnot_zv).trans (hGC_deg2 z)
                obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbi0 z0 hdeg_z0
                have hy12' : c0' s(z0, y1) ≠ c0' s(z0, y2) := by
                  by_cases hcb : cu = b0
                  · simpa [c0', hcb] using hy12
                  · simp only [c0', hcb, ↓reduceIte]
                    intro heq
                    exact hy12 (by simpa [opp2_opp2] using congrArg opp2 heq)
                have h1 := hall y1.1 hy1
                have h2 := hall y2.1 hy2
                have h1eq : cC s(z, y1.1) = c0' s(z0, y1) := extendColoring_ne v0c z y1.1 c0' _ hzv y1.2
                have h2eq : cC s(z, y2.1) = c0' s(z0, y2) := extendColoring_ne v0c z y2.1 c0' _ hzv y2.2
                rw [h1eq] at h1; rw [h2eq] at h2
                exact hy12' (h1.trans h2.symm)
        · have hu_room : (colorClassV H0 c0 (opp2 cu)).degree u0 ≤ 1 := by
            have hs := colorClassV_degree_add H0 c0 u0 cu
            omega
          have hw_room : (colorClassV H0 c0 (opp2 cw)).degree w0 ≤ 1 := by
            have hs := colorClassV_degree_add H0 c0 w0 cw
            omega
          have hcol_ne : opp2 cu ≠ opp2 cw := fun h => hdiff (by simpa [opp2_opp2] using congrArg opp2 h)
          let cC := extendColoring v0c c0 (fun z => if z = u then opp2 cu else opp2 cw)
          refine ⟨cC, isLinearColoringV_extend_deg2_diff GC huw huv0 hwv0 (fun z hz => (honly0 z).mp hz) c0 hc0 (opp2 cu) (opp2 cw)
            hcol_ne hu_room hw_room, fun z hall => ?_⟩
          by_cases hzv : z = v0c
          · rw [hzv] at hall
            have h1 := hall u huv0
            have h2 := hall w hwv0
            have h1eq : cC s(v0c, u) = opp2 cu := by dsimp only [cC]; rw [extendColoring_self_left]; exact if_pos rfl
            have h2eq : cC s(v0c, w) = opp2 cw := by dsimp only [cC]; rw [extendColoring_self_left]; exact if_neg huw.symm
            rw [h1eq] at h1; rw [h2eq] at h2
            exact hcol_ne (h1.trans h2.symm)
          · by_cases hzu : z = u
            · rw [hzu] at hall
              have h1 := hall v0c huv0.symm
              have h2 := hall yu.1 hyu_adj
              have h1eq : cC s(u, v0c) = opp2 cu := by dsimp only [cC]; rw [extendColoring_self_right]; exact if_pos rfl
              have h2eq : cC s(u, yu.1) = cu := extendColoring_ne v0c u yu.1 c0 _ huv0.ne' yu.2
              rw [h1eq] at h1; rw [h2eq] at h2
              exact opp2_ne cu (h1.trans h2.symm)
            · by_cases hzw : z = w
              · rw [hzw] at hall
                have h1 := hall v0c hwv0.symm
                have h2 := hall yw.1 hyw_adj
                have h1eq : cC s(w, v0c) = opp2 cw := by dsimp only [cC]; rw [extendColoring_self_right]; exact if_neg huw.symm
                have h2eq : cC s(w, yw.1) = cw := extendColoring_ne v0c w yw.1 c0 _ hwv0.ne' yw.2
                rw [h1eq] at h1; rw [h2eq] at h2
                exact opp2_ne cw (h1.trans h2.symm)
              · let z0 : V0 := ⟨z, hzv⟩
                have hnot_zv : ¬ GC.Adj z v0c := fun hadj => by
                  rcases (honly0 z).mp hadj.symm with h | h <;> [exact hzu h; exact hzw h]
                have hdeg_z0 : H0.degree z0 = 2 :=
                  (degree_induce_ne_eq_of_not_adj GC hzv hnot_zv).trans (hGC_deg2 z)
                obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbi0 z0 hdeg_z0
                have h1 := hall y1.1 hy1
                have h2 := hall y2.1 hy2
                have h1eq : cC s(z, y1.1) = c0 s(z0, y1) := extendColoring_ne v0c z y1.1 c0 _ hzv y1.2
                have h2eq : cC s(z, y2.1) = c0 s(z0, y2) := extendColoring_ne v0c z y2.1 c0 _ hzv y2.2
                rw [h1eq] at h1; rw [h2eq] at h2
                exact hy12 (h1.trans h2.symm)
      obtain ⟨cC, hcC, hsigC⟩ := hC_sol
      let f : V → V → Fin 2 := fun x y =>
        if hx : G.Reachable v0 x then
          if hy : G.Reachable v0 y then cC s(⟨x, hx⟩, ⟨y, hy⟩) else 0
        else
          if hy : ¬ G.Reachable v0 y then cR s(⟨x, hx⟩, ⟨y, hy⟩) else 0
      have hsymm : ∀ x y : V, f x y = f y x := fun x y => by
        by_cases hx : G.Reachable v0 x <;> by_cases hy : G.Reachable v0 y <;>
          simp [f, hx, hy, Sym2.eq_swap]
      let c : Sym2 V → Fin 2 := Sym2.lift ⟨f, hsymm⟩
      have hc_C : ∀ x y : VC, c s(x.1, y.1) = cC s(x, y) := fun x y => by
        change f x.1 y.1 = cC s(x, y)
        dsimp only [f]
        rw [dif_pos (show G.Reachable v0 x.1 from x.2), dif_pos (show G.Reachable v0 y.1 from y.2)]
      have hc_R : ∀ x y : VCR, c s(x.1, y.1) = cR s(x, y) := fun x y => by
        change f x.1 y.1 = cR s(x, y)
        dsimp only [f]
        rw [dif_neg (show ¬ G.Reachable v0 x.1 from x.2), dif_pos (show ¬ G.Reachable v0 y.1 from y.2)]
      refine ⟨c, (isLinearColoringV_iff_degree G c).mpr fun i => ⟨?_, ?_⟩, fun v _ hall => ?_⟩
      · rw [isLinearColoringV_iff_degree] at hcC hcR
        intro z p hp
        by_cases hz : G.Reachable v0 z
        · have hwalk_C : ∀ {a b : V}, (colorClassV G c i).Walk a b → a ∈ C → b ∈ C := by
            intro a b q
            induction q with
            | nil => exact fun h => h
            | @cons a c' b hac _ ihq =>
              exact fun ha => ihq (ha.trans (Adj.reachable ((colorClassV_adj G c i a c').mp hac).1))
          have hsupp : ∀ x ∈ p.support, x ∈ C := fun x hx =>
            hwalk_C (p.takeUntil x hx) hz
          have hm : ∀ x y : VC, (colorClassV G c i).Adj x.1 y.1 → (colorClassV GC cC i).Adj x y :=
            fun x y h => by
              rw [colorClassV_adj] at h ⊢
              exact ⟨h.1, (hc_C x y).symm.trans h.2⟩
          have hm' : ∀ x y : VC, (colorClassV GC cC i).Adj x y → (colorClassV G c i).Adj x.1 y.1 :=
            fun x y h => by
              rw [colorClassV_adj] at h ⊢
              exact ⟨h.1, (hc_C x y).trans h.2⟩
          obtain ⟨pC, hpC_eq⟩ := exists_liftSubgraphWalk_p19 hm hm' p hz hz hsupp
          have hpC : pC.IsCycle :=
            isCycle_of_map_inj ({ toFun := Subtype.val, map_rel' := fun h => hm' _ _ h } :
              colorClassV GC cC i →g colorClassV G c i) Subtype.val_injective (hpC_eq.symm ▸ hp)
          exact (hcC i).1 pC hpC
        · have hwalk_R : ∀ {a b : V}, (colorClassV G c i).Walk a b → a ∈ CR → b ∈ CR := by
            intro a b q
            induction q with
            | nil => exact fun h => h
            | @cons a c' b hac _ ihq =>
              exact fun ha => ihq (fun hvc' => ha (hvc'.trans (Adj.reachable ((colorClassV_adj G c i a c').mp hac).1.symm)))
          have hsupp : ∀ x ∈ p.support, x ∈ CR := fun x hx =>
            hwalk_R (p.takeUntil x hx) hz
          have hm : ∀ x y : VCR, (colorClassV G c i).Adj x.1 y.1 → (colorClassV GCR cR i).Adj x y :=
            fun x y h => by
              rw [colorClassV_adj] at h ⊢
              exact ⟨h.1, (hc_R x y).symm.trans h.2⟩
          have hm' : ∀ x y : VCR, (colorClassV GCR cR i).Adj x y → (colorClassV G c i).Adj x.1 y.1 :=
            fun x y h => by
              rw [colorClassV_adj] at h ⊢
              exact ⟨h.1, (hc_R x y).trans h.2⟩
          obtain ⟨pR, hpR_eq⟩ := exists_liftSubgraphWalk_p19 hm hm' p hz hz hsupp
          have hpR : pR.IsCycle :=
            isCycle_of_map_inj ({ toFun := Subtype.val, map_rel' := fun h => hm' _ _ h } :
              colorClassV GCR cR i →g colorClassV G c i) Subtype.val_injective (hpR_eq.symm ▸ hp)
          exact (hcR i).1 pR hpR
      · rw [isLinearColoringV_iff_degree] at hcC hcR
        intro z
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        by_cases hz : G.Reachable v0 z
        · have hle : ((colorClassV G c i).neighborFinset z).card ≤
              ((colorClassV GC cC i).neighborFinset ⟨z, hz⟩).card := by
            refine Finset.card_le_card_of_injOn (fun y =>
              if hy : G.Reachable v0 y then ⟨y, hy⟩ else ⟨z, hz⟩) ?_ ?_
            · intro y hy
              rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy
              have hyC : G.Reachable v0 y := hz.trans (Adj.reachable hy.1)
              dsimp only
              rw [dif_pos hyC, Finset.mem_coe, mem_neighborFinset, colorClassV_adj]
              exact ⟨hy.1, (hc_C ⟨z, hz⟩ ⟨y, hyC⟩).symm.trans hy.2⟩
            · intro y1 hy1 y2 hy2 heq
              rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy1 hy2
              have h1 := hz.trans (Adj.reachable hy1.1)
              have h2 := hz.trans (Adj.reachable hy2.1)
              dsimp only at heq
              rw [dif_pos h1, dif_pos h2] at heq
              exact congrArg Subtype.val heq
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
          exact hle.trans ((hcC i).2 ⟨z, hz⟩)
        · have hle : ((colorClassV G c i).neighborFinset z).card ≤
              ((colorClassV GCR cR i).neighborFinset ⟨z, hz⟩).card := by
            refine Finset.card_le_card_of_injOn (fun y =>
              if hy : ¬ G.Reachable v0 y then ⟨y, hy⟩ else ⟨z, hz⟩) ?_ ?_
            · intro y hy
              rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy
              have hyR : ¬ G.Reachable v0 y := fun hvy => hz (hvy.trans (Adj.reachable hy.1.symm))
              dsimp only
              rw [dif_pos hyR, Finset.mem_coe, mem_neighborFinset, colorClassV_adj]
              exact ⟨hy.1, (hc_R ⟨z, hz⟩ ⟨y, hyR⟩).symm.trans hy.2⟩
            · intro y1 hy1 y2 hy2 heq
              rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy1 hy2
              have h1 : ¬ G.Reachable v0 y1 := fun h => hz (h.trans (Adj.reachable hy1.1.symm))
              have h2 : ¬ G.Reachable v0 y2 := fun h => hz (h.trans (Adj.reachable hy2.1.symm))
              dsimp only at heq
              rw [dif_pos h1, dif_pos h2] at heq
              exact congrArg Subtype.val heq
          rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
          exact hle.trans ((hcR i).2 ⟨z, hz⟩)
      · by_cases hv : G.Reachable v0 v
        · refine hsigC ⟨v, hv⟩ fun y hy => ?_
          rw [← hc_C ⟨v, hv⟩ y]
          exact hall y.1 hy
        · refine hsigR ⟨v, hv⟩ (hGCR_deg2 ⟨v, hv⟩) fun y hy => ?_
          rw [← hc_R ⟨v, hv⟩ y]
          exact hall y.1 hy

end AllDeg2BaseCase

end Arxiv200706066Even24BaseCore
