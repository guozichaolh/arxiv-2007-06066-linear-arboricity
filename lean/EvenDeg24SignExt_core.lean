import EvenDeg24PivotAndSign
import MinimalCounterexampleSparse23_core

/-!
Phase 18 Milestone 18.1 -- Virtual-Link Fork Lemma, Degree-2 Count Lower Bound (`|V_2| ≥ 3`),
and Full `SignNoMono` Pivot Closure (`Gap S1` bichromatic & `Gap S2` `NotBothMono`) (`EvenDeg24SignExt_core`).

1. `freeEnds_fork`: Any finite acyclic graph of max degree `≤ 2` with three distinct degree-`≤ 1`
   vertices `x, y, z` allows adding `edge x y` or `edge x z` without creating a cycle.
2. `evenDeg24_v2_card_ge_three`: Every `2`-degenerate `{2, 4}`-regular graph on `≥ 2` vertices has
   at least `3` degree-`2` vertices (matching `H_{126}` tightly).
3. `signNoMono_nontwin_bichrom_extend`: Closes Gap S1 whenever both `u` and `v*` in `H*` are
   bichromatic (no `σ v1 = σ v2` assumption).
4. `signNoMono_twinC4_notBothMono_extend` & `signNoMono_twinC4_bichrom_extend`: Close Gap S2
   unconditionally under the `NotBothMono` (and bichromatic) `G_{12}` invariants.
-/

namespace Arxiv200706066Even24SignExtCore

open SimpleGraph Finset OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElimCore Arxiv200706066Sparse23Core Arxiv200706066Even24MinCECore
  Arxiv200706066Even24PivotCore

section FreeEndsFork

private lemma not_three_freeEnds {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (co : G.Connected) (maxD : ∀ v, G.degree v ≤ 2) {x y z : V}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : G.degree x ≤ 1) (hy : G.degree y ≤ 1) (hz : G.degree z ≤ 1) : False := by
  classical
  have row (v : V) : G.degree v + (if x = v then 1 else 0) +
      (if y = v then 1 else 0) + (if z = v then 1 else 0) ≤ 2 := by
    by_cases hxv : x = v <;> by_cases hyv : y = v <;> by_cases hzv : z = v
    · exact False.elim (xy (hxv.trans hyv.symm))
    · exact False.elim (xy (hxv.trans hyv.symm))
    · exact False.elim (xz (hxv.trans hzv.symm))
    · subst hxv; simp only [ite_true, hyv, hzv, ite_false]; omega
    · exact False.elim (yz (hyv.trans hzv.symm))
    · subst hyv; simp only [ite_true, hxv, hzv, ite_false]; omega
    · subst hzv; simp only [ite_true, hxv, hyv, ite_false]; omega
    · have := maxD v; simp only [hxv, hyv, hzv, ite_false]; omega
  have s := Finset.sum_le_sum (s := Finset.univ) (fun v _ => row v)
  simp only [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, smul_eq_mul] at s
  have h := co.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at h
  omega

/-- Virtual-link fork lemma: in any finite forest of max degree `≤ 2`, among three distinct
free ends (`degree ≤ 1`), at least one of `{x y}` or `{x z}` joins distinct components and
preserves acyclicity. -/
theorem freeEnds_fork {V : Type} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) (hac : F.IsAcyclic)
    (hcap : ∀ v : V, (F.neighborSet v).ncard ≤ 2)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : (F.neighborSet x).ncard ≤ 1)
    (hy : (F.neighborSet y).ncard ≤ 1)
    (hz : (F.neighborSet z).ncard ≤ 1) :
    (¬ F.Reachable x y ∧ (F ⊔ SimpleGraph.edge x y).IsAcyclic) ∨
    (¬ F.Reachable x z ∧ (F ⊔ SimpleGraph.edge x z).IsAcyclic) := by
  classical
  by_cases ry : F.Reachable x y
  · by_cases rz : F.Reachable x z
    · let S := (F.connectedComponentMk x).supp
      let H := F.induce S
      have co : H.Connected := (F.connectedComponentMk x).maximal_connected_induce_supp.1
      let a : S := ⟨x, rfl⟩
      let b : S := ⟨y, ConnectedComponent.eq.mpr ry.symm⟩
      let c : S := ⟨z, ConnectedComponent.eq.mpr rz.symm⟩
      have deg (v : S) : H.degree v ≤ (F.neighborSet v.val).ncard := by
        rw [← H.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Set.ncard]
        exact Nat.card_le_card_of_injective
          (fun w : H.neighborSet v => (⟨w.val.val, w.property⟩ : F.neighborSet v.val))
          (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun q : F.neighborSet v.val => q.val) h)))
      exact False.elim (not_three_freeEnds co (fun v => (deg v).trans (hcap v.val))
        (fun h => hxy (congrArg Subtype.val h))
        (fun h => hxz (congrArg Subtype.val h))
        (fun h => hyz (congrArg Subtype.val h))
        ((deg a).trans hx) ((deg b).trans hy) ((deg c).trans hz))
    · exact Or.inr ⟨rz, hac.sup_edge_of_not_reachable rz⟩
  · exact Or.inl ⟨ry, hac.sup_edge_of_not_reachable ry⟩

end FreeEndsFork

section Degree2LowerBound

/-- Every `2`-degenerate `{2, 4}`-regular graph on `≥ 2` vertices has at least `3` degree-`2` vertices. -/
theorem evenDeg24_v2_card_ge_three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (heven : IsEvenDeg24 G) (hcard : 2 ≤ Fintype.card V) :
    3 ≤ (Finset.univ.filter (fun v : V => G.degree v = 2)).card := by
  let V2 : Finset V := Finset.univ.filter (fun v : V => G.degree v = 2)
  let V4 : Finset V := Finset.univ.filter (fun v : V => G.degree v = 4)
  have hunion : V2 ∪ V4 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, V2, V4]
    exact heven v
  have hdisj : Disjoint V2 V4 := by
    rw [Finset.disjoint_left]
    intro v hv2 hv4
    simp only [Finset.mem_filter, V2, V4] at hv2 hv4
    omega
  have hvc : V2.card + V4.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hsum2 : ∑ v ∈ V2, G.degree v = 2 * V2.card := by
    rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum4 : ∑ v ∈ V4, G.degree v = 4 * V4.card := by
    rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hdegsum : 2 * G.edgeFinset.card = 2 * V2.card + 4 * V4.card := by
    calc 2 * G.edgeFinset.card
        = ∑ v : V, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
      _ = ∑ v ∈ V2 ∪ V4, G.degree v := by rw [hunion]
      _ = ∑ v ∈ V2, G.degree v + ∑ v ∈ V4, G.degree v := Finset.sum_union hdisj
      _ = 2 * V2.card + 4 * V4.card := by rw [hsum2, hsum4]
  have hsp := isSparse23V_of_isDegenerateV_two hdeg Finset.univ (by simpa using hcard)
  have hind : inducedEdgeCount G Finset.univ = G.edgeFinset.card := by
    dsimp only [inducedEdgeCount]
    rw [Finset.filter_eq_self.mpr (fun _ _ _ _ => Finset.mem_univ _)]
  rw [hind, Finset.card_univ] at hsp
  show 3 ≤ V2.card
  omega

end Degree2LowerBound

section SignNoMonoPivotClosure

/-- Helper: degree of `some z12` in `starGraph G12 w1_12 w2_12` equals `G.degree z` when `z ≠ u, v1, v2`. -/
private lemma starGraph_degree_some_eq_p18 {V : Type} [Fintype V] [DecidableEq V]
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
    | some t =>
      exact hy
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
      | some t2 =>
        exact congrArg some (Subtype.ext (Subtype.ext heq))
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

/-- Gap S1 Bichromatic Closure: on a non-twin pivot `(u, v1, v2)`, any `2`-LF `cstar` of
`H* = starGraph (G \ {v1, v2}) w1 w2` satisfying `SignNoMono` off `{u, v*}` for which BOTH `u`
and `v*` are bichromatic lifts to a full `SignNoMono` coloring of `(G, σ)` (for ANY `σ`) with
both `v1` and `v2` bichromatic. -/
theorem signNoMono_nontwin_bichrom_extend {V : Type} [Fintype V] [DecidableEq V]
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
    (cstar : Sym2 (Option {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}) → Fin 2)
    (hcstar : IsLinearColoringV
      (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩) cstar)
    (hbichrom_u : ∃ y1 y2 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y1 ∧
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y2 ∧
      cstar s(some ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, some y1) ≠
        cstar s(some ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, some y2))
    (hbichrom_vstar :
      cstar s(none, some ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩) ≠
        cstar s(none, some ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩))
    (hsign : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}, z.1.1 ≠ u →
      (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).degree (some z) = 2 →
      ¬ (∀ y, (starGraph ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
        ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
        ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩).Adj (some z) y →
        cstar s(some z, y) = σ z.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      c s(v1, u) ≠ c s(v1, w1) ∧ c s(v2, u) ≠ c s(v2, w2) ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) := by
  classical
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let G12 := G1.induce ({x : V1 | x ≠ ⟨v1, h12⟩} : Set V1)
  let V12 := {x : V1 // x ≠ ⟨v1, h12⟩}
  let u12 : V12 := ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w1_12 : V12 := ⟨⟨w1, hw1v2⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
  let w2_12 : V12 := ⟨⟨w2, hv2w2.ne.symm⟩, fun h => hw2v1 (congrArg Subtype.val h)⟩
  let c12 : Sym2 V12 → Fin 2 := fun e => cstar (Sym2.map some e)
  let c1 := cstar s(none, some w1_12)
  let c2 := cstar s(none, some w2_12)
  obtain ⟨c, hc, hagree, hcw1, hcw2, hmono1, hmono2⟩ :=
    evenDeg24_nontwin_pivot_extend_V hu4 huv1 huv2 h12 honly1 honly2 hw1u hv1w1 hw2u hv2w2
      hw12 hw1v2 hw2v1 cstar hcstar
  have hdeg_u12 : G12.degree u12 = 2 := degree_induce2_eq_two G h12 huv1 huv2 hu4
  obtain ⟨y1, y2, hy1, hy2, hyne⟩ := hbichrom_u
  have hu_pos : ∀ a : Fin 2, 1 ≤ (colorClassV G12 c12 a).degree u12 := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hex : ∃ y, G12.Adj u12 y ∧ c12 s(u12, y) = a := by
      rcases fin2_eq_or_eq (cstar s(some u12, some y1)) a with h1 | h1
      · exact ⟨y1, hy1, h1⟩
      · have h2 : c12 s(u12, y2) = a := by
          rcases fin2_eq_or_eq (cstar s(some u12, some y2)) a with ha | hb
          · exact ha
          · exact False.elim (hyne (h1.trans hb.symm))
        exact ⟨y2, hy2, h2⟩
    obtain ⟨y, hy_adj, hy_col⟩ := hex
    exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy_adj, hy_col⟩)⟩
  have hbi1 : c s(v1, u) ≠ c s(v1, w1) := by
    intro heq
    have hc_u : c s(u, v1) = c s(v1, w1) := by rw [Sym2.eq_swap]; exact heq
    rcases hmono1 (c s(v1, w1)) ⟨hc_u, rfl⟩ with ⟨he, _⟩ | ⟨_, _, h2⟩
    · exact hbichrom_vstar he
    · change (colorClassV G12 c12 (opp2 c1)).degree u12 = 2 at h2
      have hsum := colorClassV_degree_add G12 c12 u12 c1
      have hpos := hu_pos c1
      rw [hdeg_u12] at hsum
      omega
  have hbi2 : c s(v2, u) ≠ c s(v2, w2) := by
    intro heq
    have hc_u : c s(u, v2) = c s(v2, w2) := by rw [Sym2.eq_swap]; exact heq
    rcases hmono2 (c s(v2, w2)) ⟨hc_u, rfl⟩ with ⟨he, _⟩ | ⟨_, _, h2⟩
    · exact hbichrom_vstar he
    · change (colorClassV G12 c12 (opp2 c2)).degree u12 = 2 at h2
      have hsum := colorClassV_degree_add G12 c12 u12 c2
      have hpos := hu_pos c2
      rw [hdeg_u12] at hsum
      omega
  refine ⟨c, hc, hbi1, hbi2, fun z hz2 => ?_⟩
  by_cases hzv1 : z = v1
  · subst hzv1
    intro hall
    exact hbi1 ((hall u huv1.symm).trans (hall w1 hv1w1).symm)
  · by_cases hzv2 : z = v2
    · subst hzv2
      intro hall
      exact hbi2 ((hall u huv2.symm).trans (hall w2 hv2w2).symm)
    · have hzu : z ≠ u := fun h => by rw [h, hu4] at hz2; omega
      let z12 : V12 := ⟨⟨z, hzv2⟩, fun h => hzv1 (congrArg Subtype.val h)⟩
      have hdeg_star : (starGraph G12 w1_12 w2_12).degree (some z12) = 2 := by
        have h := starGraph_degree_some_eq_p18 G honly1 honly2 h12 hw1u hv1w1 hw2u hv2w2 hw12 hw1v2 hw2v1 hzv1 hzv2 hzu
        exact h.trans hz2
      intro hall
      refine hsign z12 hzu hdeg_star fun y hy => ?_
      cases y with
      | none =>
        rcases (starGraph_some_none G12 w1_12 w2_12 z12).mp hy with h | h
        · have hzw1 : z = w1 := congrArg (fun a => a.1.1) h
          have hsub : s(some z12, none) = s(none, some w1_12) := by rw [h, Sym2.eq_swap]
          have hcs : cstar s(some z12, none) = c1 := congrArg cstar hsub
          rw [hcs]
          change c s(v1, w1) = c1 at hcw1
          rw [← hcw1, Sym2.eq_swap, ← hzw1]
          exact hall v1 (hzw1 ▸ hv1w1.symm)
        · have hzw2 : z = w2 := congrArg (fun a => a.1.1) h
          have hsub : s(some z12, none) = s(none, some w2_12) := by rw [h, Sym2.eq_swap]
          have hcs : cstar s(some z12, none) = c2 := congrArg cstar hsub
          rw [hcs]
          change c s(v2, w2) = c2 at hcw2
          rw [← hcw2, Sym2.eq_swap, ← hzw2]
          exact hall v2 (hzw2 ▸ hv2w2.symm)
      | some y12 =>
        have ha : c s(z, y12.1.1) = cstar s(some z12, some y12) := hagree z12 y12
        rw [← ha]
        exact hall y12.1.1 hy

private lemma twinC4_finish_sign {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v1 v2 : V}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2)
    (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w)
    (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w)
    (σ : V → Fin 2)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hsign_rest : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      z.1.1 ≠ u → z.1.1 ≠ w →
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1))
    (c : Sym2 V → Fin 2)
    (hagree : ∀ x y : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}, c s(x.1.1, y.1.1) = c12 s(x, y))
    (hv1_ok : ¬ (∀ y : V, G.Adj v1 y → c s(v1, y) = σ v1))
    (hv2_ok : ¬ (∀ y : V, G.Adj v2 y → c s(v2, y) = σ v2)) :
    ∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v) := by
  classical
  intro z hz2
  by_cases hzv1 : z = v1
  · subst hzv1; exact hv1_ok
  · by_cases hzv2 : z = v2
    · subst hzv2; exact hv2_ok
    · have hzu : z ≠ u := fun h => by rw [h, hu4] at hz2; omega
      have hzw : z ≠ w := fun h => by rw [h, hw4] at hz2; omega
      have hnzv1 : ¬ G.Adj z v1 := fun hadj => (honly1 z hadj.symm).elim hzu hzw
      have hnzv2 : ¬ G.Adj z v2 := fun hadj => (honly2 z hadj.symm).elim hzu hzw
      let z12 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} :=
        ⟨⟨z, hzv2⟩, fun h => hzv1 (congrArg Subtype.val h)⟩
      let G1 := G.induce ({y : V | y ≠ v2} : Set V)
      let G12 := G1.induce ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)
      have hdeg12 : G12.degree z12 = 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hz2, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ => y.1.1) ?_ (fun _ _ _ _ h => Subtype.ext (Subtype.ext h)) ?_
        · intro y hy
          rw [mem_neighborFinset] at hy ⊢
          exact hy
        · intro x hx
          rw [mem_neighborFinset] at hx
          have hxv1 : x ≠ v1 := fun h => hnzv1 (h ▸ hx)
          have hxv2 : x ≠ v2 := fun h => hnzv2 (h ▸ hx)
          exact ⟨⟨⟨x, hxv2⟩, fun h => hxv1 (congrArg Subtype.val h)⟩, (mem_neighborFinset _ _ _).mpr hx, rfl⟩
      intro hall
      refine hsign_rest z12 hzu hzw hdeg12 fun y hy => ?_
      rw [← hagree z12 y]
      exact hall y.1.1 hy

/-- Gap S2 Bichromatic Closure: on a Twin-`C_4` `(u, w, v1, v2)`, any `2`-LF `c12` of
`G \ {v1, v2}` with both `u` and `w` bichromatic and `SignNoMono` off `{u, w}` extends to a
full `SignNoMono` coloring of `(G, σ)` (for ANY `σ`) with both `v1` and `v2` bichromatic. -/
theorem signNoMono_twinC4_bichrom_extend {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v1 v2 : V}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (σ : V → Fin 2)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    (hbichrom_u : ∃ y1 y2 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y1 ∧
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y2 ∧
      c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y1) ≠
        c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y2))
    (hbichrom_w : ∃ y1 y2 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y1 ∧
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y2 ∧
      c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y1) ≠
        c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y2))
    (hsign_rest : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      z.1.1 ≠ u → z.1.1 ≠ w →
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      c s(v1, u) ≠ c s(v1, w) ∧ c s(v2, u) ≠ c s(v2, w) ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) := by
  classical
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ≠ v1_1}
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have huw1 : u1 ≠ w1 := fun h => huw (congrArg Subtype.val h)
  have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
  have hw1_v1 : w1 ≠ v1_1 := fun h => hwv1.ne (congrArg Subtype.val h)
  obtain ⟨_, _, _, _, _, ho1⟩ := exists_pair_of_degree_eq_two G hv1
  have honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w := fun z hz => by
    rcases (ho1 u).mp huv1.symm with rfl | rfl <;> rcases (ho1 w).mp hwv1.symm with rfl | rfl
    · exact False.elim (huw rfl)
    · exact (ho1 z).mp hz
    · exact ((ho1 z).mp hz).symm
    · exact False.elim (huw rfl)
  obtain ⟨_, _, _, _, _, ho2⟩ := exists_pair_of_degree_eq_two G hv2
  have honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w := fun z hz => by
    rcases (ho2 u).mp huv2.symm with rfl | rfl <;> rcases (ho2 w).mp hwv2.symm with rfl | rfl
    · exact False.elim (huw rfl)
    · exact (ho2 z).mp hz
    · exact ((ho2 z).mp hz).symm
    · exact False.elim (huw rfl)
  have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
  have hG1_vw : G1.Adj v1_1 w1 := hwv1.symm
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 ∨ z = w1 := fun z hz => by
    rcases honly1 z.1 hz with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hdeg_u12 : G12.degree u12 = 2 := degree_induce2_eq_two G h12 huv1 huv2 hu4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hu_le1 : ∀ a : Fin 2, (colorClassV G12 c12 a).degree u12 ≤ 1 := by
    intro a
    obtain ⟨y1, y2, hy1, hy2, hyne⟩ := hbichrom_u
    have hpos : 1 ≤ (colorClassV G12 c12 (opp2 a)).degree u12 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      rcases fin2_eq_or_eq (c12 s(u12, y1)) (opp2 a) with h1 | h1
      · exact Finset.card_pos.mpr ⟨y1, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy1, h1⟩)⟩
      · have h2 : c12 s(u12, y2) = opp2 a := by
          rcases fin2_eq_or_eq (c12 s(u12, y2)) (opp2 a) with ha | hb
          · exact ha
          · exact False.elim (hyne (h1.trans hb.symm))
        exact Finset.card_pos.mpr ⟨y2, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy2, h2⟩)⟩
    have hsum := colorClassV_degree_add G12 c12 u12 a
    omega
  have hw_le1 : ∀ a : Fin 2, (colorClassV G12 c12 a).degree w12 ≤ 1 := by
    intro a
    obtain ⟨y1, y2, hy1, hy2, hyne⟩ := hbichrom_w
    have hpos : 1 ≤ (colorClassV G12 c12 (opp2 a)).degree w12 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      rcases fin2_eq_or_eq (c12 s(w12, y1)) (opp2 a) with h1 | h1
      · exact Finset.card_pos.mpr ⟨y1, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy1, h1⟩)⟩
      · have h2 : c12 s(w12, y2) = opp2 a := by
          rcases fin2_eq_or_eq (c12 s(w12, y2)) (opp2 a) with ha | hb
          · exact ha
          · exact False.elim (hyne (h1.trans hb.symm))
        exact Finset.card_pos.mpr ⟨y2, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy2, h2⟩)⟩
    have hsum := colorClassV_degree_add G12 c12 w12 a
    omega
  let col1 : V1 → Fin 2 := fun z => if z = u1 then 0 else 1
  let col2 : V → Fin 2 := fun z => if z = u then 1 else 0
  let c1_ext := extendColoring v1_1 c12 col1
  let c := extendColoring v2 c1_ext col2
  have hc1 : IsLinearColoringV G1 c1_ext :=
    isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 0 1 (by decide)
      (hu_le1 0) (hw_le1 1)
  have hu_G1 : (colorClassV G1 c1_ext 1).degree u1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 1 hu1_v1
    change (colorClassV G1 c1_ext 1).degree u1 =
      (colorClassV G12 c12 1).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = 1 then 1 else 0) at heq
    have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = 1) := fun ⟨_, h⟩ => by simp [col1] at h
    rw [if_neg hcf, Nat.add_zero] at heq
    rw [heq]; exact hu_le1 1
  have hw_G1 : (colorClassV G1 c1_ext 0).degree w1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 0 hw1_v1
    change (colorClassV G1 c1_ext 0).degree w1 =
      (colorClassV G12 c12 0).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = 0 then 1 else 0) at heq
    have hcf : ¬ (G1.Adj v1_1 w1 ∧ col1 w1 = 0) := fun ⟨_, h⟩ => by simp [col1, huw1.symm] at h
    rw [if_neg hcf, Nat.add_zero] at heq
    rw [heq]; exact hw_le1 0
  have hc : IsLinearColoringV G c :=
    isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 1 0 (by decide)
      hu_G1 hw_G1
  have hagree : ∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y) := fun x y => by
    change extendColoring v2 c1_ext col2 s(x.1.1, y.1.1) = c12 s(x, y)
    rw [extendColoring_ne v2 x.1.1 y.1.1 c1_ext col2 x.1.2 y.1.2]
    exact extendColoring_ne v1_1 x.1 y.1 c12 col1 x.2 y.2
  have hv1u : c s(v1, u) = 0 := by
    change extendColoring v2 c1_ext col2 s(v1, u) = 0
    rw [extendColoring_ne v2 v1 u c1_ext col2 h12 huv2.ne]
    change extendColoring v1_1 c12 col1 s(v1_1, u1) = 0
    rw [extendColoring_self_left v1_1 u1 c12 col1]
    exact if_pos rfl
  have hv1w : c s(v1, w) = 1 := by
    change extendColoring v2 c1_ext col2 s(v1, w) = 1
    rw [extendColoring_ne v2 v1 w c1_ext col2 h12 hwv2.ne]
    change extendColoring v1_1 c12 col1 s(v1_1, w1) = 1
    rw [extendColoring_self_left v1_1 w1 c12 col1]
    exact if_neg huw1.symm
  have hv2u : c s(v2, u) = 1 := by
    change extendColoring v2 c1_ext col2 s(v2, u) = 1
    rw [extendColoring_self_left v2 u c1_ext col2]
    exact if_pos rfl
  have hv2w : c s(v2, w) = 0 := by
    change extendColoring v2 c1_ext col2 s(v2, w) = 0
    rw [extendColoring_self_left v2 w c1_ext col2]
    exact if_neg huw.symm
  have hbi1 : c s(v1, u) ≠ c s(v1, w) := by rw [hv1u, hv1w]; decide
  have hbi2 : c s(v2, u) ≠ c s(v2, w) := by rw [hv2u, hv2w]; decide
  refine ⟨c, hc, hbi1, hbi2, twinC4_finish_sign hu4 hw4 huv1 hwv1 huv2 hwv2 h12 honly1 honly2 σ c12 hsign_rest c hagree ?_ ?_⟩
  · intro hall; exact hbi1 ((hall u huv1.symm).trans (hall w hwv1.symm).symm)
  · intro hall; exact hbi2 ((hall u huv2.symm).trans (hall w hwv2.symm).symm)

/-- Gap S2 Same-Sign `NotBothMono` Closure: on a Twin-`C_4` `(u, w, v1, v2)` with
`σ v1 = σ v2 = a`, ANY `2`-LF `c12` of `G \ {v1, v2}` satisfying `SignNoMono` off `{u, w}` and
not `(u mono-a ∧ w mono-a)` extends to a full `SignNoMono` coloring of `(G, σ)`. -/
theorem signNoMono_twinC4_notBothMono_extend {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v1 v2 : V}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (σ : V → Fin 2) (hσ_eq : σ v1 = σ v2)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    (hsign_u : ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
        ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y →
      c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y) = opp2 (σ v1)))
    (hsign_w : ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
        ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y →
      c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y) = opp2 (σ v1)))
    (hnbm : ¬ ((∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y →
        c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y) = σ v1) ∧
      (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y →
        c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y) = σ v1)))
    (hsign_rest : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      z.1.1 ≠ u → z.1.1 ≠ w →
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) := by
  classical
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ≠ v1_1}
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have huw1 : u1 ≠ w1 := fun h => huw (congrArg Subtype.val h)
  have huw12 : u12 ≠ w12 := fun h => huw (congrArg (fun x : V12 => x.1.1) h)
  have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
  have hw1_v1 : w1 ≠ v1_1 := fun h => hwv1.ne (congrArg Subtype.val h)
  obtain ⟨_, _, _, _, _, ho1⟩ := exists_pair_of_degree_eq_two G hv1
  have honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w := fun z hz => by
    rcases (ho1 u).mp huv1.symm with rfl | rfl <;> rcases (ho1 w).mp hwv1.symm with rfl | rfl
    · exact False.elim (huw rfl)
    · exact (ho1 z).mp hz
    · exact ((ho1 z).mp hz).symm
    · exact False.elim (huw rfl)
  obtain ⟨_, _, _, _, _, ho2⟩ := exists_pair_of_degree_eq_two G hv2
  have honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w := fun z hz => by
    rcases (ho2 u).mp huv2.symm with rfl | rfl <;> rcases (ho2 w).mp hwv2.symm with rfl | rfl
    · exact False.elim (huw rfl)
    · exact (ho2 z).mp hz
    · exact ((ho2 z).mp hz).symm
    · exact False.elim (huw rfl)
  have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
  have hG1_vw : G1.Adj v1_1 w1 := hwv1.symm
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 ∨ z = w1 := fun z hz => by
    rcases honly1 z.1 hz with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  let a := σ v1
  let b := opp2 a
  have hba : b ≠ a := opp2_ne a
  have hab : a ≠ b := hba.symm
  have hdeg_u12 : G12.degree u12 = 2 := degree_induce2_eq_two G h12 huv1 huv2 hu4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hu_pos_a : 1 ≤ (colorClassV G12 c12 a).degree u12 := by
    push Not at hsign_u
    obtain ⟨y, hy_adj, hy_ne⟩ := hsign_u
    have hy_a : c12 s(u12, y) = a := by
      have : c12 s(u12, y) ≠ opp2 a := hy_ne
      rwa [fin2_ne_iff_eq_opp2, opp2_opp2] at this
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy_adj, hy_a⟩)⟩
  have hw_pos_a : 1 ≤ (colorClassV G12 c12 a).degree w12 := by
    push Not at hsign_w
    obtain ⟨y, hy_adj, hy_ne⟩ := hsign_w
    have hy_a : c12 s(w12, y) = a := by
      have : c12 s(w12, y) ≠ opp2 a := hy_ne
      rwa [fin2_ne_iff_eq_opp2, opp2_opp2] at this
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy_adj, hy_a⟩)⟩
  have hu_b_le1 : (colorClassV G12 c12 b).degree u12 ≤ 1 := by
    have hsum := colorClassV_degree_add G12 c12 u12 a
    change (colorClassV G12 c12 a).degree u12 + (colorClassV G12 c12 b).degree u12 = G12.degree u12 at hsum
    omega
  have hw_b_le1 : (colorClassV G12 c12 b).degree w12 ≤ 1 := by
    have hsum := colorClassV_degree_add G12 c12 w12 a
    change (colorClassV G12 c12 a).degree w12 + (colorClassV G12 c12 b).degree w12 = G12.degree w12 at hsum
    omega
  have build_agree : ∀ (col1 : V1 → Fin 2) (col2 : V → Fin 2) (x y : V12),
      extendColoring v2 (extendColoring v1_1 c12 col1) col2 s(x.1.1, y.1.1) = c12 s(x, y) := fun col1 col2 x y => by
    rw [extendColoring_ne v2 x.1.1 y.1.1 _ col2 x.1.2 y.1.2]
    exact extendColoring_ne v1_1 x.1 y.1 c12 col1 x.2 y.2
  by_cases hu_m : ∀ y, G12.Adj u12 y → c12 s(u12, y) = a
  · have hw_nm : ¬ (∀ y, G12.Adj w12 y → c12 s(w12, y) = a) := fun hw => hnbm ⟨hu_m, hw⟩
    push Not at hw_nm
    obtain ⟨yw, hyw_adj, hyw_ne⟩ := hw_nm
    have hyw_b : c12 s(w12, yw) = b := (fin2_ne_iff_eq_opp2).mp hyw_ne
    have hw_pos_b : 1 ≤ (colorClassV G12 c12 b).degree w12 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨yw, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyw_adj, hyw_b⟩)⟩
    have hw_a_eq1 : (colorClassV G12 c12 a).degree w12 = 1 := by
      have hsum := colorClassV_degree_add G12 c12 w12 a
      change (colorClassV G12 c12 a).degree w12 + (colorClassV G12 c12 b).degree w12 = G12.degree w12 at hsum
      omega
    have hu_b_zero : (colorClassV G12 c12 b).degree u12 = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_neighborFinset, colorClassV_adj] at hy
      exact hba (hy.2.symm.trans (hu_m y hy.1))
    have hnr : ¬ (colorClassV G12 c12 b).Reachable u12 w12 :=
      not_reachable_of_degree_zero hu_b_zero huw12
    let col1 : V1 → Fin 2 := fun _ => b
    let col2 : V → Fin 2 := fun z => if z = u then b else a
    let c1_ext := extendColoring v1_1 c12 col1
    let c := extendColoring v2 c1_ext col2
    have hc1 : IsLinearColoringV G1 c1_ext :=
      isLinearColoringV_extend_deg2_same G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 b
        (by change (colorClassV G12 c12 b).degree u12 ≤ 1; omega) hw_b_le1 hnr
    have hu_G1 : (colorClassV G1 c1_ext b).degree u1 ≤ 1 := by
      have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hu1_v1
      change (colorClassV G1 c1_ext b).degree u1 =
        (colorClassV G12 c12 b).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = b then 1 else 0) at heq
      rw [if_pos ⟨hG1_vu, rfl⟩, hu_b_zero] at heq; omega
    have hw_G1 : (colorClassV G1 c1_ext a).degree w1 ≤ 1 := by
      have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hw1_v1
      change (colorClassV G1 c1_ext a).degree w1 =
        (colorClassV G12 c12 a).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = a then 1 else 0) at heq
      have hcf : ¬ (G1.Adj v1_1 w1 ∧ col1 w1 = a) := fun ⟨_, h⟩ => hba h
      rw [if_neg hcf, hw_a_eq1, Nat.add_zero] at heq; omega
    have hc : IsLinearColoringV G c :=
      isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 b a hba
        hu_G1 hw_G1
    refine ⟨c, hc, twinC4_finish_sign hu4 hw4 huv1 hwv1 huv2 hwv2 h12 honly1 honly2 σ c12 hsign_rest c (build_agree col1 col2) ?_ ?_⟩
    · intro hall
      have hc1u : c s(v1, u) = b := by
        change extendColoring v2 c1_ext col2 s(v1, u) = b
        rw [extendColoring_ne v2 v1 u c1_ext col2 h12 huv2.ne]
        exact extendColoring_self_left v1_1 u1 c12 col1
      exact hba (hc1u.symm.trans (hall u huv1.symm))
    · intro hall
      have h2u : c s(v2, u) = b := by
        change extendColoring v2 c1_ext col2 s(v2, u) = b
        rw [extendColoring_self_left v2 u c1_ext col2]
        exact if_pos rfl
      rw [← hσ_eq] at hall
      exact hba (h2u.symm.trans (hall u huv2.symm))
  · by_cases hw_m : ∀ y, G12.Adj w12 y → c12 s(w12, y) = a
    · push Not at hu_m
      obtain ⟨yu, hyu_adj, hyu_ne⟩ := hu_m
      have hyu_b : c12 s(u12, yu) = b := (fin2_ne_iff_eq_opp2).mp hyu_ne
      have hu_pos_b : 1 ≤ (colorClassV G12 c12 b).degree u12 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨yu, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyu_adj, hyu_b⟩)⟩
      have hu_a_eq1 : (colorClassV G12 c12 a).degree u12 = 1 := by
        have hsum := colorClassV_degree_add G12 c12 u12 a
        change (colorClassV G12 c12 a).degree u12 + (colorClassV G12 c12 b).degree u12 = G12.degree u12 at hsum
        omega
      have hw_b_zero : (colorClassV G12 c12 b).degree w12 = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_neighborFinset, colorClassV_adj] at hy
        exact hba (hy.2.symm.trans (hw_m y hy.1))
      have hnr : ¬ (colorClassV G12 c12 b).Reachable u12 w12 :=
        fun h => not_reachable_of_degree_zero hw_b_zero huw12.symm h.symm
      let col1 : V1 → Fin 2 := fun _ => b
      let col2 : V → Fin 2 := fun z => if z = u then a else b
      let c1_ext := extendColoring v1_1 c12 col1
      let c := extendColoring v2 c1_ext col2
      have hc1 : IsLinearColoringV G1 c1_ext :=
        isLinearColoringV_extend_deg2_same G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 b
          hu_b_le1 (by change (colorClassV G12 c12 b).degree w12 ≤ 1; omega) hnr
      have hu_G1 : (colorClassV G1 c1_ext a).degree u1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hu1_v1
        change (colorClassV G1 c1_ext a).degree u1 =
          (colorClassV G12 c12 a).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = a then 1 else 0) at heq
        have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = a) := fun ⟨_, h⟩ => hba h
        rw [if_neg hcf, hu_a_eq1, Nat.add_zero] at heq; omega
      have hw_G1 : (colorClassV G1 c1_ext b).degree w1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hw1_v1
        change (colorClassV G1 c1_ext b).degree w1 =
          (colorClassV G12 c12 b).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = b then 1 else 0) at heq
        rw [if_pos ⟨hG1_vw, rfl⟩, hw_b_zero] at heq; omega
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 a b hab
          hu_G1 hw_G1
      refine ⟨c, hc, twinC4_finish_sign hu4 hw4 huv1 hwv1 huv2 hwv2 h12 honly1 honly2 σ c12 hsign_rest c (build_agree col1 col2) ?_ ?_⟩
      · intro hall
        have hc1u : c s(v1, u) = b := by
          change extendColoring v2 c1_ext col2 s(v1, u) = b
          rw [extendColoring_ne v2 v1 u c1_ext col2 h12 huv2.ne]
          exact extendColoring_self_left v1_1 u1 c12 col1
        exact hba (hc1u.symm.trans (hall u huv1.symm))
      · intro hall
        have h2w : c s(v2, w) = b := by
          change extendColoring v2 c1_ext col2 s(v2, w) = b
          rw [extendColoring_self_left v2 w c1_ext col2]
          exact if_neg huw.symm
        rw [← hσ_eq] at hall
        exact hba (h2w.symm.trans (hall w hwv2.symm))
    · push Not at hu_m hw_m
      obtain ⟨yu, hyu_adj, hyu_ne⟩ := hu_m
      obtain ⟨yw, hyw_adj, hyw_ne⟩ := hw_m
      have hyu_b : c12 s(u12, yu) = b := (fin2_ne_iff_eq_opp2).mp hyu_ne
      have hyw_b : c12 s(w12, yw) = b := (fin2_ne_iff_eq_opp2).mp hyw_ne
      have hu_pos_b : 1 ≤ (colorClassV G12 c12 b).degree u12 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨yu, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyu_adj, hyu_b⟩)⟩
      have hw_pos_b : 1 ≤ (colorClassV G12 c12 b).degree w12 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨yw, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyw_adj, hyw_b⟩)⟩
      have hu_a_le1 : (colorClassV G12 c12 a).degree u12 ≤ 1 := by
        have hsum := colorClassV_degree_add G12 c12 u12 a
        change (colorClassV G12 c12 a).degree u12 + (colorClassV G12 c12 b).degree u12 = G12.degree u12 at hsum
        omega
      have hw_a_le1 : (colorClassV G12 c12 a).degree w12 ≤ 1 := by
        have hsum := colorClassV_degree_add G12 c12 w12 a
        change (colorClassV G12 c12 a).degree w12 + (colorClassV G12 c12 b).degree w12 = G12.degree w12 at hsum
        omega
      let col1 : V1 → Fin 2 := fun z => if z = u1 then b else a
      let col2 : V → Fin 2 := fun z => if z = u then a else b
      let c1_ext := extendColoring v1_1 c12 col1
      let c := extendColoring v2 c1_ext col2
      have hc1 : IsLinearColoringV G1 c1_ext :=
        isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 b a hba
          hu_b_le1 hw_a_le1
      have hu_G1 : (colorClassV G1 c1_ext a).degree u1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hu1_v1
        change (colorClassV G1 c1_ext a).degree u1 =
          (colorClassV G12 c12 a).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = a then 1 else 0) at heq
        have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = a) := fun ⟨_, h⟩ => by simp [col1, hba] at h
        rw [if_neg hcf, Nat.add_zero] at heq; exact heq ▸ hu_a_le1
      have hw_G1 : (colorClassV G1 c1_ext b).degree w1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hw1_v1
        change (colorClassV G1 c1_ext b).degree w1 =
          (colorClassV G12 c12 b).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = b then 1 else 0) at heq
        have hcf : ¬ (G1.Adj v1_1 w1 ∧ col1 w1 = b) := fun ⟨_, h⟩ => by simp [col1, huw1.symm, hab] at h
        rw [if_neg hcf, Nat.add_zero] at heq; exact heq ▸ hw_b_le1
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 a b hab
          hu_G1 hw_G1
      refine ⟨c, hc, twinC4_finish_sign hu4 hw4 huv1 hwv1 huv2 hwv2 h12 honly1 honly2 σ c12 hsign_rest c (build_agree col1 col2) ?_ ?_⟩
      · intro hall
        have hc1u : c s(v1, u) = b := by
          change extendColoring v2 c1_ext col2 s(v1, u) = b
          rw [extendColoring_ne v2 v1 u c1_ext col2 h12 huv2.ne]
          exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
        exact hba (hc1u.symm.trans (hall u huv1.symm))
      · intro hall
        have h2w : c s(v2, w) = b := by
          change extendColoring v2 c1_ext col2 s(v2, w) = b
          rw [extendColoring_self_left v2 w c1_ext col2]
          exact if_neg huw.symm
        rw [← hσ_eq] at hall
        exact hba (h2w.symm.trans (hall w hwv2.symm))

end SignNoMonoPivotClosure

end Arxiv200706066Even24SignExtCore
