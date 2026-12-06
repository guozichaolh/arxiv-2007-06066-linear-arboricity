import EvenDeg24UniversalPivot

/-!
Phase 20 Milestone 20.1 -- Base Cases, `SignBi2` Reduction, and Degree-2 Leaf-Flip `Gap S2` Repair
(`EvenDeg24GapBase_core`):

1. `EvenDeg24SignBi2Prop` & unconditional reduction (`gapS1_of_signBi2`, `gapS2_of_signBi2`,
   `evenDeg24_signNoMono_of_signBi2`, `main_of_evenDeg24_signBi2_core`).
2. `2`-regular base case for `SignNoMono + BichromAtTwo` (`signNoMono_bichrom_two_of_all_deg2`),
   yielding unconditional `2`-regular proofs of `GapS1DiagProp` and `GapS2NotBothMonoProp`.
3. Single-edge degree-2 leaf-flip theorem (`signNoMono_flip_adj_deg2_mono`) and unconditional
   adjacent-pair `Gap S2` repair (`gapS2_repair_of_adj_core`).
-/

namespace Arxiv200706066Even24GapBaseCore

open SimpleGraph Finset OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElimCore Arxiv200706066Sparse23Core Arxiv200706066Even24MinCECore
  Arxiv200706066Even24PivotCore Arxiv200706066Even24SignExtCore Arxiv200706066Even24BaseCore
  Arxiv200706066Even24UnivCore Arxiv200706066Even24Univ

section SignBi2Reduction

/-- Joint `SignNoMono` + bichromatic-at-two-degree-2-vertices invariant. -/
def EvenDeg24SignBi2Prop : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    IsDegenerate H 2 → IsEvenDeg24 H →
    ∀ (u w : Fin n), u ≠ w → H.degree u = 2 → H.degree w = 2 →
    ∀ σ : Fin n → Fin 2,
      ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV H c ∧
        (∀ z : Fin n, H.degree z = 2 → ¬ (∀ y : Fin n, H.Adj z y → c s(z, y) = σ z)) ∧
        (∃ y1 y2 : Fin n, H.Adj u y1 ∧ H.Adj u y2 ∧ c s(u, y1) ≠ c s(u, y2)) ∧
        (∃ y1 y2 : Fin n, H.Adj w y1 ∧ H.Adj w y2 ∧ c s(w, y1) ≠ c s(w, y2))

theorem gapS1_of_signBi2 (hBi2 : EvenDeg24SignBi2Prop) : GapS1DiagProp := by
  intro n H _ hdeg heven u vstar huv hu2 hv2 σ
  obtain ⟨c, hc, hsign, hbi_u, hbi_v⟩ := hBi2 n H hdeg heven u vstar huv hu2 hv2 σ
  exact ⟨c, hc, fun z _ _ hz2 => hsign z hz2, Or.inr (Or.inl ⟨hbi_u, hbi_v⟩)⟩

theorem gapS2_of_signBi2 (hBi2 : EvenDeg24SignBi2Prop) : GapS2NotBothMonoProp := by
  intro n H _ hdeg heven u w huw hu2 hw2 a σ _ _
  obtain ⟨c, hc, hsign, ⟨y1, y2, hy1, hy2, hne⟩, _⟩ := hBi2 n H hdeg heven u w huw hu2 hw2 σ
  exact ⟨c, hc, hsign, fun ⟨hu_mono, _⟩ => hne ((hu_mono y1 hy1).trans (hu_mono y2 hy2).symm)⟩

theorem evenDeg24_signNoMono_of_signBi2 (hBi2 : EvenDeg24SignBi2Prop) :
    EvenDeg24SignNoMonoProp :=
  Arxiv200706066Even24Univ.evenDeg24_signNoMono_of_two_gaps
    (gapS1_of_signBi2 hBi2) (gapS2_of_signBi2 hBi2)

theorem main_of_evenDeg24_signBi2_core (hBi2 : EvenDeg24SignBi2Prop) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_evenDeg24_two_sign_gaps (gapS1_of_signBi2 hBi2) (gapS2_of_signBi2 hBi2)

end SignBi2Reduction

section AllDeg2SignBi2Base

private lemma walk_first_edge_adj_p20 {W : Type} {H : SimpleGraph W} {a b : W}
    (w : H.Walk a b) (hne : a ≠ b) :
    ∃ y ∈ w.support, H.Adj a y ∧ s(a, y) ∈ w.edges := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons hadj r => exact ⟨_, List.mem_cons_of_mem _ (Walk.start_mem_support r), hadj, by simp⟩

private lemma trail_two_adj_mid_p20 {W : Type} {H : SimpleGraph W} :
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
      obtain ⟨y2, hy2_r, hcy2, hed2⟩ := walk_first_edge_adj_p20 r hxb
      have hnodup : s(a, x) ∉ r.edges := (List.nodup_cons.mp hw.edges_nodup).1
      have hne12 : a ≠ y2 := by
        intro heq
        subst heq
        rw [Sym2.eq_swap] at hed2
        exact hnodup hed2
      exact ⟨a, y2, by simp, List.mem_cons_of_mem _ hy2_r, hne12, hadj.symm, hcy2⟩
    · obtain ⟨y1, y2, hy1, hy2, h12, ha1, ha2⟩ := ih hw.of_cons x hx_r hxc hxb
      exact ⟨y1, y2, List.mem_cons_of_mem _ hy1, List.mem_cons_of_mem _ hy2, h12, ha1, ha2⟩

private lemma isCycle_two_adj_in_support_p20 {W : Type} {H : SimpleGraph W} {z0 : W}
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
      obtain ⟨y2, hy2_rev, hzy2, hed2⟩ := walk_first_edge_adj_p20 q.reverse hcz.symm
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
        obtain ⟨y2, hy2_q, hcy2, hed2⟩ := walk_first_edge_adj_p20 q hcz
        have hnodup : s(z0, x) ∉ q.edges := (List.nodup_cons.mp htr.edges_nodup).1
        have hne : z0 ≠ y2 := by
          intro heq
          subst heq
          rw [Sym2.eq_swap] at hed2
          exact hnodup hed2
        exact ⟨z0, y2, by simp, List.mem_cons_of_mem _ hy2_q, hne, hadj.symm, hcy2⟩
      · obtain ⟨y1, y2, hy1, hy2, h12, ha1, ha2⟩ :=
          trail_two_adj_mid_p20 q htr.of_cons x hxq hxc hxz0
        exact ⟨y1, y2, List.mem_cons_of_mem _ hy1, List.mem_cons_of_mem _ hy2, h12, ha1, ha2⟩

private lemma exists_liftSubgraphWalk_p20 {W : Type} {H1 : SimpleGraph W} {S : Set W}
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

private lemma induce_connected_drop_isAcyclic_p20 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : ∀ x y : V, G.Reachable x y)
    (hall2 : ∀ v : V, G.degree v = 2) (u : V) :
    (G.induce ({x : V | x ≠ u} : Set V)).IsAcyclic := by
  intro z0 p hp
  classical
  let S : Finset V := p.support.toFinset.image Subtype.val
  have hclosed : ∀ x ∈ S, ∀ y : V, G.Adj x y → y ∈ S := by
    intro x hx y hxy
    rcases Finset.mem_image.mp hx with ⟨zx, hzx_p, rfl⟩
    rw [List.mem_toFinset] at hzx_p
    obtain ⟨y1, y2, hy1_p, hy2_p, h12, ha1, ha2⟩ := isCycle_two_adj_in_support_p20 p hp zx hzx_p
    have hsub : ({y1.1, y2.1} : Finset V) ⊆ G.neighborFinset zx.1 := by
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl <;> assumption
    have hcard_pair : ({y1.1, y2.1} : Finset V).card = 2 :=
      Finset.card_pair (fun h => h12 (Subtype.ext h))
    have heq_set : ({y1.1, y2.1} : Finset V) = G.neighborFinset zx.1 := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [SimpleGraph.card_neighborFinset_eq_degree, hall2 zx.1, hcard_pair]
    have hyN : y ∈ ({y1.1, y2.1} : Finset V) := by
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
  obtain ⟨q_walk⟩ := hconn z0.1 u
  have hu_S : u ∈ S :=
    hwalk_closed q_walk (Finset.mem_image.mpr ⟨z0, List.mem_toFinset.mpr (Walk.start_mem_support p), rfl⟩)
  rcases Finset.mem_image.mp hu_S with ⟨zu, _, hzu⟩
  exact zu.2 hzu

private lemma glue_reachable_coloring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v0 : V)
    (cC : Sym2 {x : V // x ∈ ({y : V | G.Reachable v0 y} : Set V)} → Fin 2)
    (hcC : IsLinearColoringV (G.induce ({y : V | G.Reachable v0 y} : Set V)) cC)
    (cR : Sym2 {x : V // x ∈ ({y : V | ¬ G.Reachable v0 y} : Set V)} → Fin 2)
    (hcR : IsLinearColoringV (G.induce ({y : V | ¬ G.Reachable v0 y} : Set V)) cR) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : V // x ∈ ({y : V | G.Reachable v0 y} : Set V)}, c s(x.1, y.1) = cC s(x, y)) ∧
      (∀ x y : {x : V // x ∈ ({y : V | ¬ G.Reachable v0 y} : Set V)}, c s(x.1, y.1) = cR s(x, y)) := by
  classical
  let C : Set V := {x : V | G.Reachable v0 x}
  let CR : Set V := {x : V | ¬ G.Reachable v0 x}
  let VC := {x : V // x ∈ C}
  let VCR := {x : V // x ∈ CR}
  let GC := G.induce C
  let GCR := G.induce CR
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
  refine ⟨c, (isLinearColoringV_iff_degree G c).mpr fun i => ⟨?_, ?_⟩, hc_C, hc_R⟩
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
      obtain ⟨pC, hpC_eq⟩ := exists_liftSubgraphWalk_p20 hm hm' p hz hz hsupp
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
      obtain ⟨pR, hpR_eq⟩ := exists_liftSubgraphWalk_p20 hm hm' p hz hz hsupp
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

private theorem signNoMono_bichrom_two_of_connected_deg2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : ∀ x y : V, G.Reachable x y)
    (hall2 : ∀ v : V, G.degree v = 2)
    (u w : V) (huw : u ≠ w) (σ : V → Fin 2) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ z : V, ¬ (∀ y : V, G.Adj z y → c s(z, y) = σ z)) ∧
      (∃ y1 y2 : V, G.Adj u y1 ∧ G.Adj u y2 ∧ c s(u, y1) ≠ c s(u, y2)) ∧
      (∃ y1 y2 : V, G.Adj w y1 ∧ G.Adj w y2 ∧ c s(w, y1) ≠ c s(w, y2)) := by
  classical
  let S0 : Set V := {x : V | x ≠ u}
  let V0 := {x : V // x ∈ S0}
  let H0 := G.induce S0
  have hac0 : H0.IsAcyclic := induce_connected_drop_isAcyclic_p20 G hconn hall2 u
  have hmax0 : ∀ z : V0, H0.degree z ≤ 2 := fun z =>
    (degree_induce_le_p19 G S0 z).trans (by rw [hall2 z.1])
  obtain ⟨c0, hc0, hbi0⟩ := forest_maxDeg2_all_deg2_bichrom (Fintype.card V0) (le_refl _) H0 hac0 hmax0
  obtain ⟨a, b, hab, hua, hub, honly_u⟩ := exists_pair_of_degree_eq_two G (hall2 u)
  let a0 : V0 := ⟨a, hua.ne'⟩
  let b0 : V0 := ⟨b, hub.ne'⟩
  have hdeg_a0 : H0.degree a0 = 1 := by
    have h1 : H0.degree a0 + 1 = G.degree a := by convert degree_induce_ne_add_one G hua using 2
    have h2 := hall2 a
    omega
  have hdeg_b0 : H0.degree b0 = 1 := by
    have h1 : H0.degree b0 + 1 = G.degree b := by convert degree_induce_ne_add_one G hub using 2
    have h2 := hall2 b
    omega
  have hne_a0 : (H0.neighborFinset a0).Nonempty :=
    Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_a0]; omega)
  have hne_b0 : (H0.neighborFinset b0).Nonempty :=
    Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_b0]; omega)
  obtain ⟨a', ha'⟩ := hne_a0
  obtain ⟨b', hb'⟩ := hne_b0
  have ha'_adj : H0.Adj a0 a' := (mem_neighborFinset H0 a0 a').mp ha'
  have hb'_adj : H0.Adj b0 b' := (mem_neighborFinset H0 b0 b').mp hb'
  have ext_deg2 : ∀ (p q : V) (hpq : p ≠ q) (hup : G.Adj u p) (huq : G.Adj u q)
      (honly : ∀ z, G.Adj u z → z = p ∨ z = q)
      (c0' : Sym2 V0 → Fin 2) (hc0' : IsLinearColoringV H0 c0')
      (i1 i2 : Fin 2) (hdiff : i1 ≠ i2),
      IsLinearColoringV G (extendColoring u c0' (fun z => if z = p then i1 else i2)) := by
    intro p q hpq hup huq honly c0' hc0' i1 i2 hdiff
    have hp0_deg : H0.degree ⟨p, hup.ne'⟩ = 1 := by
      have h1 : H0.degree ⟨p, hup.ne'⟩ + 1 = G.degree p := by
        convert degree_induce_ne_add_one G hup using 2
      have h2 := hall2 p
      omega
    have hq0_deg : H0.degree ⟨q, huq.ne'⟩ = 1 := by
      have h1 : H0.degree ⟨q, huq.ne'⟩ + 1 = G.degree q := by
        convert degree_induce_ne_add_one G huq using 2
      have h2 := hall2 q
      omega
    have hr1 : (colorClassV (G.induce {x : V | x ≠ u}) c0' i1).degree ⟨p, hup.ne'⟩ ≤ 1 := by
      refine (degree_le_of_le (colorClassV_le _ c0' i1) ⟨p, hup.ne'⟩).trans ?_
      convert hp0_deg.le
    have hr2 : (colorClassV (G.induce {x : V | x ≠ u}) c0' i2).degree ⟨q, huq.ne'⟩ ≤ 1 := by
      refine (degree_le_of_le (colorClassV_le _ c0' i2) ⟨q, huq.ne'⟩).trans ?_
      convert hq0_deg.le
    exact isLinearColoringV_extend_deg2_diff G hpq hup huq honly c0' hc0' i1 i2 hdiff hr1 hr2
  by_cases hadj_uw : G.Adj u w
  · have h_choice : ∃ (other : V) (hwo : w ≠ other) (huo : G.Adj u other)
        (honly : ∀ z, G.Adj u z → z = w ∨ z = other)
        (o0 : V0) (ho0_eq : o0.1 = other) (w' o' : V0)
        (hw'_adj : H0.Adj ⟨w, hadj_uw.ne'⟩ w') (ho'_adj : H0.Adj o0 o'), True := by
      rcases (honly_u w).mp hadj_uw with rfl | rfl
      · exact ⟨b, hab, hub, fun z hz => (honly_u z).mp hz, b0, rfl, a', b', ha'_adj, hb'_adj, trivial⟩
      · exact ⟨a, hab.symm, hua, fun z hz => ((honly_u z).mp hz).symm, a0, rfl, b', a', hb'_adj, ha'_adj, trivial⟩
    obtain ⟨other, hwo, huo, honly_wo, o0, ho0_eq, w', o', hw'_adj, ho'_adj, _⟩ := h_choice
    let w0 : V0 := ⟨w, hadj_uw.ne'⟩
    let co_orig := c0 s(o0, o')
    let target_o := opp2 (σ other)
    let c0' : Sym2 V0 → Fin 2 := if co_orig = target_o then c0 else fun s => opp2 (c0 s)
    have hc0' : IsLinearColoringV H0 c0' := by
      by_cases hco : co_orig = target_o
      · simpa [c0', hco] using hc0
      · simpa [c0', hco] using isLinearColoringV_swap_p19 H0 hc0
    have hc0'_o : c0' s(o0, o') = target_o := by
      by_cases hco : co_orig = target_o
      · have h1 : c0' s(o0, o') = co_orig := by simp [c0', hco, co_orig]
        exact h1.trans hco
      · have h1 : c0' s(o0, o') = opp2 co_orig := by simp [c0', hco, co_orig]
        have hopp : opp2 co_orig = target_o := by
          simpa [opp2_opp2] using congrArg opp2 (fin2_ne_iff_eq_opp2.mp hco)
        exact h1.trans hopp
    have hbi0' : ∀ z : V0, H0.degree z = 2 →
        ∃ y1 y2 : V0, H0.Adj z y1 ∧ H0.Adj z y2 ∧ c0' s(z, y1) ≠ c0' s(z, y2) := by
      intro z hz
      obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbi0 z hz
      refine ⟨y1, y2, hy1, hy2, ?_⟩
      by_cases hco : co_orig = target_o
      · simpa [c0', hco] using hy12
      · simp only [c0', hco, ↓reduceIte]
        intro heq
        exact hy12 (by simpa [opp2_opp2] using congrArg opp2 heq)
    let cw := c0' s(w0, w')
    let c := extendColoring u c0' (fun z => if z = w then opp2 cw else cw)
    have hc : IsLinearColoringV G c :=
      ext_deg2 w other hwo hadj_uw huo honly_wo c0' hc0' (opp2 cw) cw (opp2_ne cw)
    have hcuw : c s(u, w) = opp2 cw := by
      dsimp only [c]; rw [extendColoring_self_left]; exact if_pos rfl
    have hcuo : c s(u, other) = cw := by
      dsimp only [c]; rw [extendColoring_self_left]; exact if_neg hwo.symm
    have hcw_w' : c s(w, w'.1) = cw := by
      dsimp only [c]
      rw [extendColoring_ne u w w'.1 c0' _ hadj_uw.ne' w'.2]
      rfl
    have hco_o' : c s(other, o'.1) = target_o := by
      have ho_ne : other ≠ u := huo.ne.symm
      have ho_ext : extendColoring u c0' (fun z => if z = w then opp2 cw else cw) s(other, o'.1) =
          c0' s(⟨other, ho_ne⟩, o') :=
        extendColoring_ne u other o'.1 c0' _ ho_ne o'.2
      have ho0_sub : (⟨other, ho_ne⟩ : V0) = o0 := Subtype.ext ho0_eq.symm
      dsimp only [c]
      rw [ho_ext, ho0_sub]
      exact hc0'_o
    refine ⟨c, hc, fun z hall => ?_, ⟨w, other, hadj_uw, huo, by rw [hcuw, hcuo]; exact opp2_ne cw⟩,
      ⟨u, w'.1, hadj_uw.symm, hw'_adj, by rw [Sym2.eq_swap, hcuw, hcw_w']; exact opp2_ne cw⟩⟩
    by_cases hzu : z = u
    · rw [hzu] at hall
      have h1 := (hall w hadj_uw).trans (hall other huo).symm
      rw [hcuw, hcuo] at h1
      exact opp2_ne cw h1
    · by_cases hzw : z = w
      · rw [hzw] at hall
        have h1 := (hall u hadj_uw.symm).trans (hall w'.1 hw'_adj).symm
        rw [Sym2.eq_swap, hcuw, hcw_w'] at h1
        exact opp2_ne cw h1
      · by_cases hzo : z = other
        · rw [hzo] at hall
          have h1 := hall o'.1 (ho0_eq ▸ ho'_adj)
          rw [hco_o'] at h1
          exact opp2_ne (σ other) h1
        · let z0 : V0 := ⟨z, hzu⟩
          have hnot_zu : ¬ G.Adj z u := fun hadj => by
            rcases honly_wo z hadj.symm with h | h <;> [exact hzw h; exact hzo h]
          have hdeg_z0 : H0.degree z0 = 2 :=
            (degree_induce_ne_eq_of_not_adj G hzu hnot_zu).trans (hall2 z)
          obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbi0' z0 hdeg_z0
          have h1 := (hall y1.1 hy1).trans (hall y2.1 hy2).symm
          have h1eq : c s(z, y1.1) = c0' s(z0, y1) := extendColoring_ne u z y1.1 c0' _ hzu y1.2
          have h2eq : c s(z, y2.1) = c0' s(z0, y2) := extendColoring_ne u z y2.1 c0' _ hzu y2.2
          rw [h1eq, h2eq] at h1
          exact hy12 h1
  · let cb_orig := c0 s(b0, b')
    let target_b := opp2 (σ b)
    let c0' : Sym2 V0 → Fin 2 := if cb_orig = target_b then c0 else fun s => opp2 (c0 s)
    have hc0' : IsLinearColoringV H0 c0' := by
      by_cases hcb : cb_orig = target_b
      · simpa [c0', hcb] using hc0
      · simpa [c0', hcb] using isLinearColoringV_swap_p19 H0 hc0
    have hc0'_b : c0' s(b0, b') = target_b := by
      by_cases hcb : cb_orig = target_b
      · have h1 : c0' s(b0, b') = cb_orig := by simp [c0', hcb, cb_orig]
        exact h1.trans hcb
      · have h1 : c0' s(b0, b') = opp2 cb_orig := by simp [c0', hcb, cb_orig]
        have hopp : opp2 cb_orig = target_b := by
          simpa [opp2_opp2] using congrArg opp2 (fin2_ne_iff_eq_opp2.mp hcb)
        exact h1.trans hopp
    have hbi0' : ∀ z : V0, H0.degree z = 2 →
        ∃ y1 y2 : V0, H0.Adj z y1 ∧ H0.Adj z y2 ∧ c0' s(z, y1) ≠ c0' s(z, y2) := by
      intro z hz
      obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbi0 z hz
      refine ⟨y1, y2, hy1, hy2, ?_⟩
      by_cases hcb : cb_orig = target_b
      · simpa [c0', hcb] using hy12
      · simp only [c0', hcb, ↓reduceIte]
        intro heq
        exact hy12 (by simpa [opp2_opp2] using congrArg opp2 heq)
    let target_a := opp2 (σ a)
    let c := extendColoring u c0' (fun z => if z = a then target_a else σ a)
    have hc : IsLinearColoringV G c :=
      ext_deg2 a b hab hua hub (fun z hz => (honly_u z).mp hz) c0' hc0' target_a (σ a) (opp2_ne (σ a))
    have hcua : c s(u, a) = target_a := by
      dsimp only [c]; rw [extendColoring_self_left]; exact if_pos rfl
    have hcub : c s(u, b) = σ a := by
      dsimp only [c]; rw [extendColoring_self_left]; exact if_neg hab.symm
    have hcb_b' : c s(b, b'.1) = target_b := by
      dsimp only [c]
      rw [extendColoring_ne u b b'.1 c0' _ hub.ne' b'.2]
      exact hc0'_b
    have hnot_wu : ¬ G.Adj w u := fun h => hadj_uw h.symm
    let w0 : V0 := ⟨w, huw.symm⟩
    have hdeg_w0 : H0.degree w0 = 2 :=
      (degree_induce_ne_eq_of_not_adj G huw.symm hnot_wu).trans (hall2 w)
    obtain ⟨wy1, wy2, hwy1, hwy2, hwy12⟩ := hbi0' w0 hdeg_w0
    have hw_bi : ∃ y1 y2 : V, G.Adj w y1 ∧ G.Adj w y2 ∧ c s(w, y1) ≠ c s(w, y2) := by
      refine ⟨wy1.1, wy2.1, hwy1, hwy2, ?_⟩
      have h1eq : c s(w, wy1.1) = c0' s(w0, wy1) := extendColoring_ne u w wy1.1 c0' _ huw.symm wy1.2
      have h2eq : c s(w, wy2.1) = c0' s(w0, wy2) := extendColoring_ne u w wy2.1 c0' _ huw.symm wy2.2
      rw [h1eq, h2eq]
      exact hwy12
    refine ⟨c, hc, fun z hall => ?_, ⟨a, b, hua, hub, by rw [hcua, hcub]; exact opp2_ne (σ a)⟩, hw_bi⟩
    by_cases hzu : z = u
    · rw [hzu] at hall
      have h1 := (hall a hua).trans (hall b hub).symm
      rw [hcua, hcub] at h1
      exact opp2_ne (σ a) h1
    · by_cases hza : z = a
      · rw [hza] at hall
        have h1 := hall u hua.symm
        rw [Sym2.eq_swap, hcua] at h1
        exact opp2_ne (σ a) h1
      · by_cases hzb : z = b
        · rw [hzb] at hall
          have h1 := hall b'.1 hb'_adj
          rw [hcb_b'] at h1
          exact opp2_ne (σ b) h1
        · let z0 : V0 := ⟨z, hzu⟩
          have hnot_zu : ¬ G.Adj z u := fun hadj => by
            rcases (honly_u z).mp hadj.symm with h | h <;> [exact hza h; exact hzb h]
          have hdeg_z0 : H0.degree z0 = 2 :=
            (degree_induce_ne_eq_of_not_adj G hzu hnot_zu).trans (hall2 z)
          obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbi0' z0 hdeg_z0
          have h1 := (hall y1.1 hy1).trans (hall y2.1 hy2).symm
          have h1eq : c s(z, y1.1) = c0' s(z0, y1) := extendColoring_ne u z y1.1 c0' _ hzu y1.2
          have h2eq : c s(z, y2.1) = c0' s(z0, y2) := extendColoring_ne u z y2.1 c0' _ hzu y2.2
          rw [h1eq, h2eq] at h1
          exact hy12 h1

private theorem signNoMono_bichrom_one_of_all_deg2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hall2 : ∀ v : V, G.degree v = 2)
    (u : V) (σ : V → Fin 2) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ z : V, ¬ (∀ y : V, G.Adj z y → c s(z, y) = σ z)) ∧
      (∃ y1 y2 : V, G.Adj u y1 ∧ G.Adj u y2 ∧ c s(u, y1) ≠ c s(u, y2)) := by
  classical
  let C : Set V := {x : V | G.Reachable u x}
  let CR : Set V := {x : V | ¬ G.Reachable u x}
  let VC := {x : V // x ∈ C}
  let VCR := {x : V // x ∈ CR}
  let GC := G.induce C
  let GCR := G.induce CR
  have hGC_conn : ∀ x y : VC, GC.Reachable x y := fun x y => by
    have lift_to_u : ∀ (z : VC), GC.Reachable ⟨u, Reachable.refl u⟩ z := fun z => by
      obtain ⟨q⟩ := show G.Reachable u z.1 from z.2
      have hm : ∀ a b : VC, G.Adj a.1 b.1 → GC.Adj a b := fun a b h => h
      have hm' : ∀ a b : VC, GC.Adj a b → G.Adj a.1 b.1 := fun a b h => h
      obtain ⟨pC, _⟩ := exists_liftSubgraphWalk_p20 hm hm' q (Reachable.refl u) z.2
        (fun t ht => (Reachable.refl u).trans (Walk.reachable (q.takeUntil t ht)))
      exact ⟨pC⟩
    exact (lift_to_u x).symm.trans (lift_to_u y)
  have hGC_deg2 : ∀ z : VC, GC.degree z = 2 := fun z =>
    (degree_induce_eq_of_closed G C z fun y hy => z.2.trans (Adj.reachable hy)).trans (hall2 z.1)
  have hGCR_deg2 : ∀ z : VCR, GCR.degree z = 2 := fun z =>
    (degree_induce_eq_of_closed G CR z fun y hy hvy => z.2 (hvy.trans (Adj.reachable hy.symm))).trans (hall2 z.1)
  let uC : VC := ⟨u, Reachable.refl u⟩
  obtain ⟨u1, _, _, hu1_adj, _, _⟩ := exists_pair_of_degree_eq_two GC (hGC_deg2 uC)
  obtain ⟨cC, hcC, hsigC, hbiC, _⟩ :=
    signNoMono_bichrom_two_of_connected_deg2 GC hGC_conn hGC_deg2 uC u1 hu1_adj.ne (fun x => σ x.1)
  obtain ⟨cR, hcR, hsigR⟩ :=
    signNoMono_of_all_deg2 (Fintype.card VCR) (le_refl _) GCR hGCR_deg2 (fun x => σ x.1)
  obtain ⟨c, hc, hc_C, hc_R⟩ := glue_reachable_coloring G u cC hcC cR hcR
  refine ⟨c, hc, fun z hall => ?_, ?_⟩
  · by_cases hz : G.Reachable u z
    · refine hsigC ⟨z, hz⟩ fun y hy => ?_
      rw [← hc_C ⟨z, hz⟩ y]
      exact hall y.1 hy
    · refine hsigR ⟨z, hz⟩ (hGCR_deg2 ⟨z, hz⟩) fun y hy => ?_
      rw [← hc_R ⟨z, hz⟩ y]
      exact hall y.1 hy
  · obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbiC
    refine ⟨y1.1, y2.1, hy1, hy2, ?_⟩
    rw [hc_C uC y1, hc_C uC y2]
    exact hy12

theorem signNoMono_bichrom_two_of_all_deg2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hall2 : ∀ v : V, G.degree v = 2)
    (u w : V) (huw : u ≠ w) (σ : V → Fin 2) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ z : V, G.degree z = 2 → ¬ (∀ y : V, G.Adj z y → c s(z, y) = σ z)) ∧
      (∃ y1 y2 : V, G.Adj u y1 ∧ G.Adj u y2 ∧ c s(u, y1) ≠ c s(u, y2)) ∧
      (∃ y1 y2 : V, G.Adj w y1 ∧ G.Adj w y2 ∧ c s(w, y1) ≠ c s(w, y2)) := by
  classical
  let C : Set V := {x : V | G.Reachable u x}
  let CR : Set V := {x : V | ¬ G.Reachable u x}
  let VC := {x : V // x ∈ C}
  let VCR := {x : V // x ∈ CR}
  let GC := G.induce C
  let GCR := G.induce CR
  have hGC_conn : ∀ x y : VC, GC.Reachable x y := fun x y => by
    have lift_to_u : ∀ (z : VC), GC.Reachable ⟨u, Reachable.refl u⟩ z := fun z => by
      obtain ⟨q⟩ := show G.Reachable u z.1 from z.2
      have hm : ∀ a b : VC, G.Adj a.1 b.1 → GC.Adj a b := fun a b h => h
      have hm' : ∀ a b : VC, GC.Adj a b → G.Adj a.1 b.1 := fun a b h => h
      obtain ⟨pC, _⟩ := exists_liftSubgraphWalk_p20 hm hm' q (Reachable.refl u) z.2
        (fun t ht => (Reachable.refl u).trans (Walk.reachable (q.takeUntil t ht)))
      exact ⟨pC⟩
    exact (lift_to_u x).symm.trans (lift_to_u y)
  have hGC_deg2 : ∀ z : VC, GC.degree z = 2 := fun z =>
    (degree_induce_eq_of_closed G C z fun y hy => z.2.trans (Adj.reachable hy)).trans (hall2 z.1)
  have hGCR_deg2 : ∀ z : VCR, GCR.degree z = 2 := fun z =>
    (degree_induce_eq_of_closed G CR z fun y hy hvy => z.2 (hvy.trans (Adj.reachable hy.symm))).trans (hall2 z.1)
  let uC : VC := ⟨u, Reachable.refl u⟩
  by_cases hreach : G.Reachable u w
  · let wC : VC := ⟨w, hreach⟩
    have huwC : uC ≠ wC := fun h => huw (congrArg Subtype.val h)
    obtain ⟨cC, hcC, hsigC, hbi_u, hbi_w⟩ :=
      signNoMono_bichrom_two_of_connected_deg2 GC hGC_conn hGC_deg2 uC wC huwC (fun x => σ x.1)
    obtain ⟨cR, hcR, hsigR⟩ :=
      signNoMono_of_all_deg2 (Fintype.card VCR) (le_refl _) GCR hGCR_deg2 (fun x => σ x.1)
    obtain ⟨c, hc, hc_C, hc_R⟩ := glue_reachable_coloring G u cC hcC cR hcR
    refine ⟨c, hc, fun z _ hall => ?_, ?_, ?_⟩
    · by_cases hz : G.Reachable u z
      · refine hsigC ⟨z, hz⟩ fun y hy => ?_
        rw [← hc_C ⟨z, hz⟩ y]
        exact hall y.1 hy
      · refine hsigR ⟨z, hz⟩ (hGCR_deg2 ⟨z, hz⟩) fun y hy => ?_
        rw [← hc_R ⟨z, hz⟩ y]
        exact hall y.1 hy
    · obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbi_u
      refine ⟨y1.1, y2.1, hy1, hy2, ?_⟩
      rw [hc_C uC y1, hc_C uC y2]
      exact hy12
    · obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbi_w
      refine ⟨y1.1, y2.1, hy1, hy2, ?_⟩
      rw [hc_C wC y1, hc_C wC y2]
      exact hy12
  · obtain ⟨u1, _, _, hu1_adj, _, _⟩ := exists_pair_of_degree_eq_two GC (hGC_deg2 uC)
    obtain ⟨cC, hcC, hsigC, hbi_u, _⟩ :=
      signNoMono_bichrom_two_of_connected_deg2 GC hGC_conn hGC_deg2 uC u1 hu1_adj.ne (fun x => σ x.1)
    let wR : VCR := ⟨w, hreach⟩
    obtain ⟨cR, hcR, hsigR, hbi_w⟩ :=
      signNoMono_bichrom_one_of_all_deg2 GCR hGCR_deg2 wR (fun x => σ x.1)
    obtain ⟨c, hc, hc_C, hc_R⟩ := glue_reachable_coloring G u cC hcC cR hcR
    refine ⟨c, hc, fun z _ hall => ?_, ?_, ?_⟩
    · by_cases hz : G.Reachable u z
      · refine hsigC ⟨z, hz⟩ fun y hy => ?_
        rw [← hc_C ⟨z, hz⟩ y]
        exact hall y.1 hy
      · refine hsigR ⟨z, hz⟩ fun y hy => ?_
        rw [← hc_R ⟨z, hz⟩ y]
        exact hall y.1 hy
    · obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbi_u
      refine ⟨y1.1, y2.1, hy1, hy2, ?_⟩
      rw [hc_C uC y1, hc_C uC y2]
      exact hy12
    · obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbi_w
      refine ⟨y1.1, y2.1, hy1, hy2, ?_⟩
      rw [hc_R wR y1, hc_R wR y2]
      exact hy12

theorem signNoMono_bichrom_two_of_all_deg2_fin_core {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hall2 : ∀ v : Fin n, H.degree v = 2)
    (u w : Fin n) (huw : u ≠ w) (σ : Fin n → Fin 2) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV H c ∧
      (∀ z : Fin n, H.degree z = 2 → ¬ (∀ y : Fin n, H.Adj z y → c s(z, y) = σ z)) ∧
      (∃ y1 y2 : Fin n, H.Adj u y1 ∧ H.Adj u y2 ∧ c s(u, y1) ≠ c s(u, y2)) ∧
      (∃ y1 y2 : Fin n, H.Adj w y1 ∧ H.Adj w y2 ∧ c s(w, y1) ≠ c s(w, y2)) :=
  signNoMono_bichrom_two_of_all_deg2 H hall2 u w huw σ

theorem gapS1_of_all_deg2_fin_core {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hall2 : ∀ v : Fin n, H.degree v = 2)
    (u vstar : Fin n) (huv : u ≠ vstar) (σ : Fin n → Fin 2) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV H c ∧
      (∀ z : Fin n, z ≠ u → z ≠ vstar → H.degree z = 2 →
        ¬ (∀ y : Fin n, H.Adj z y → c s(z, y) = σ z)) ∧
      (((∀ y : Fin n, H.Adj u y → c s(u, y) = 0) ∧ (∀ y : Fin n, H.Adj vstar y → c s(vstar, y) = 0)) ∨
       ((∃ y1 y2 : Fin n, H.Adj u y1 ∧ H.Adj u y2 ∧ c s(u, y1) ≠ c s(u, y2)) ∧
        (∃ y1 y2 : Fin n, H.Adj vstar y1 ∧ H.Adj vstar y2 ∧ c s(vstar, y1) ≠ c s(vstar, y2))) ∨
       ((∀ y : Fin n, H.Adj u y → c s(u, y) = 1) ∧ (∀ y : Fin n, H.Adj vstar y → c s(vstar, y) = 1))) := by
  obtain ⟨c, hc, hsign, hbi_u, hbi_v⟩ := signNoMono_bichrom_two_of_all_deg2 H hall2 u vstar huv σ
  exact ⟨c, hc, fun z _ _ hz2 => hsign z hz2, Or.inr (Or.inl ⟨hbi_u, hbi_v⟩)⟩

theorem gapS2_of_all_deg2_fin_core {n : ℕ}
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (hall2 : ∀ v : Fin n, H.degree v = 2)
    (u w : Fin n) (huw : u ≠ w) (a : Fin 2) (σ : Fin n → Fin 2) :
    ∃ c : Sym2 (Fin n) → Fin 2, IsLinearColoringV H c ∧
      (∀ z : Fin n, H.degree z = 2 → ¬ (∀ y : Fin n, H.Adj z y → c s(z, y) = σ z)) ∧
      ¬ ((∀ y : Fin n, H.Adj u y → c s(u, y) = a) ∧ (∀ y : Fin n, H.Adj w y → c s(w, y) = a)) := by
  obtain ⟨c, hc, hsign, ⟨y1, y2, hy1, hy2, hne⟩, _⟩ :=
    signNoMono_bichrom_two_of_all_deg2 H hall2 u w huw σ
  exact ⟨c, hc, hsign, fun ⟨hu_mono, _⟩ => hne ((hu_mono y1 hy1).trans (hu_mono y2 hy2).symm)⟩

end AllDeg2SignBi2Base

section LeafFlipRepair

/-- Single-edge leaf-flip repair: in any `2`-LF `c` of `H` satisfying `SignNoMono(H, σ)`, if `u` is
monochromatic of color `a` (`deg u = 2`) and adjacent to `z` (`deg z = 2`) with
`(z mono_a ∨ σ z ≠ opp2 a)`, then flipping `s(u, z)` from `a` to `opp2 a` preserves
`IsLinearColoringV H` and `SignNoMono(H, σ)` while making `u` bichromatic. -/
theorem signNoMono_flip_adj_deg2_mono {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {c : Sym2 V → Fin 2} (hc : IsLinearColoringV H c)
    {σ : V → Fin 2}
    (hsign : ∀ x : V, H.degree x = 2 → ¬ (∀ y : V, H.Adj x y → c s(x, y) = σ x))
    {u z : V} (huz : H.Adj u z) (hu2 : H.degree u = 2) (hz2 : H.degree z = 2)
    {a : Fin 2}
    (hu_mono : ∀ y : V, H.Adj u y → c s(u, y) = a)
    (hz_ok : (∀ y : V, H.Adj z y → c s(z, y) = a) ∨ σ z ≠ opp2 a) :
    ∃ c' : Sym2 V → Fin 2, IsLinearColoringV H c' ∧
      (∀ x : V, H.degree x = 2 → ¬ (∀ y : V, H.Adj x y → c' s(x, y) = σ x)) ∧
      (∃ y1 y2 : V, H.Adj u y1 ∧ H.Adj u y2 ∧ c' s(u, y1) ≠ c' s(u, y2)) := by
  classical
  let c' : Sym2 V → Fin 2 := fun e => if e = s(u, z) then opp2 a else c e
  have hc'_edge : ∀ {x y : V}, s(x, y) ≠ s(u, z) → c' s(x, y) = c s(x, y) := fun hne => by
    simp [c', hne]
  have hc'_uz : c' s(u, z) = opp2 a := by simp [c']
  have hc' : IsLinearColoringV H c' := by
    rw [isLinearColoringV_iff_degree] at hc ⊢
    intro i
    by_cases hia : i = a
    · have hle : colorClassV H c' i ≤ colorClassV H c i := fun x y hxy => by
        rw [colorClassV_adj] at hxy ⊢
        refine ⟨hxy.1, ?_⟩
        by_cases he : s(x, y) = s(u, z)
        · exfalso
          have h1 : c' s(x, y) = opp2 a := by simp [c', he]
          rw [hxy.2, hia] at h1
          exact opp2_ne a h1.symm
        · exact (hc'_edge he).symm.trans hxy.2
      exact ⟨(hc i).1.anti hle, fun x => (degree_le_of_le hle x).trans ((hc i).2 x)⟩
    · have hi_eq : i = opp2 a := fin2_ne_iff_eq_opp2.mp hia
      have hu0 : (colorClassV H c i).degree u = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_neighborFinset, colorClassV_adj] at hy
        have hcol : a = opp2 a := (hu_mono y hy.1).symm.trans (hy.2.trans hi_eq)
        exact opp2_ne a hcol.symm
      have hle : colorClassV H c' i ≤ colorClassV H c i ⊔ SimpleGraph.edge u z := fun x y hxy => by
        rw [colorClassV_adj] at hxy
        by_cases he : s(x, y) = s(u, z)
        · exact Or.inr ((SimpleGraph.edge_adj u z x y).mpr ⟨Sym2.eq_iff.mp he, hxy.1.ne⟩)
        · exact Or.inl ((colorClassV_adj H c i x y).mpr ⟨hxy.1, (hc'_edge he).symm.trans hxy.2⟩)
      refine ⟨(isAcyclic_of_sup_edge_deg_zero (hc i).1 hu0 huz.ne).anti hle, fun x => ?_⟩
      by_cases hxu : x = u
      · subst hxu
        exact (degree_le_of_le (colorClassV_le H c' i) x).trans (by rw [hu2])
      · by_cases hxz : x = z
        · subst hxz
          exact (degree_le_of_le (colorClassV_le H c' i) x).trans (by rw [hz2])
        · have hsub : (colorClassV H c' i).neighborFinset x ⊆ (colorClassV H c i).neighborFinset x := by
            intro y hy
            rw [mem_neighborFinset, colorClassV_adj] at hy ⊢
            have hne : s(x, y) ≠ s(u, z) := by
              intro he
              rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxu h1
              · exact hxz h1
            exact ⟨hy.1, (hc'_edge hne).symm.trans hy.2⟩
          have hcard_le : ((colorClassV H c' i).neighborFinset x).card ≤
              ((colorClassV H c i).neighborFinset x).card := Finset.card_le_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hcard_le
          exact hcard_le.trans ((hc i).2 x)
  obtain ⟨u1, u2, hu12, h1u, h2u, hou⟩ := exists_pair_of_degree_eq_two H hu2
  have hu_other : ∃ u' : V, u' ≠ z ∧ H.Adj u u' := by
    rcases (hou z).mp huz with rfl | rfl
    · exact ⟨u2, hu12.symm, h2u⟩
    · exact ⟨u1, hu12, h1u⟩
  obtain ⟨u', hu'z, huu'⟩ := hu_other
  have hne_uu' : s(u, u') ≠ s(u, z) := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨_, h⟩ | ⟨h, _⟩
    · exact hu'z h
    · exact huz.ne h
  have hc'_uu' : c' s(u, u') = a := (hc'_edge hne_uu').trans (hu_mono u' huu')
  have hbi_u : ∃ y1 y2 : V, H.Adj u y1 ∧ H.Adj u y2 ∧ c' s(u, y1) ≠ c' s(u, y2) :=
    ⟨z, u', huz, huu', by rw [hc'_uz, hc'_uu']; exact opp2_ne a⟩
  refine ⟨c', hc', fun x hx2 hall => ?_, hbi_u⟩
  by_cases hxu : x = u
  · subst hxu
    obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbi_u
    exact hy12 ((hall y1 hy1).trans (hall y2 hy2).symm)
  · by_cases hxz : x = z
    · subst hxz
      rcases hz_ok with hz_mono | hsig_z
      · obtain ⟨z1, z2, hz12, h1z, h2z, hoz⟩ := exists_pair_of_degree_eq_two H hz2
        have hz_other : ∃ z' : V, z' ≠ u ∧ H.Adj x z' := by
          rcases (hoz u).mp huz.symm with rfl | rfl
          · exact ⟨z2, hz12.symm, h2z⟩
          · exact ⟨z1, hz12, h1z⟩
        obtain ⟨z', hz'u, hxz'⟩ := hz_other
        have hne_xz' : s(x, z') ≠ s(u, x) := by
          intro he
          rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨_, h⟩
          · exact huz.ne h.symm
          · exact hz'u h
        have h1 : c' s(x, u) = opp2 a := by rw [Sym2.eq_swap]; exact hc'_uz
        have h2 : c' s(x, z') = a := (hc'_edge hne_xz').trans (hz_mono z' hxz')
        exact opp2_ne a ((h1.symm.trans (hall u huz.symm)).trans ((hall z' hxz').symm.trans h2))
      · have h1 : c' s(x, u) = opp2 a := by rw [Sym2.eq_swap]; exact hc'_uz
        exact hsig_z ((hall u huz.symm).symm.trans h1)
    · refine hsign x hx2 fun y hy => ?_
      have hne : s(x, y) ≠ s(u, z) := by
        intro he
        rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hxu h1
        · exact hxz h1
      exact (hc'_edge hne).symm.trans (hall y hy)

theorem signNoMono_flip_adj_deg2_mono_fin_core {n : ℕ}
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoringV H c)
    {σ : Fin n → Fin 2}
    (hsign : ∀ x : Fin n, H.degree x = 2 → ¬ (∀ y : Fin n, H.Adj x y → c s(x, y) = σ x))
    {u z : Fin n} (huz : H.Adj u z) (hu2 : H.degree u = 2) (hz2 : H.degree z = 2)
    {a : Fin 2}
    (hu_mono : ∀ y : Fin n, H.Adj u y → c s(u, y) = a)
    (hz_ok : (∀ y : Fin n, H.Adj z y → c s(z, y) = a) ∨ σ z ≠ opp2 a) :
    ∃ c' : Sym2 (Fin n) → Fin 2, IsLinearColoringV H c' ∧
      (∀ x : Fin n, H.degree x = 2 → ¬ (∀ y : Fin n, H.Adj x y → c' s(x, y) = σ x)) ∧
      (∃ y1 y2 : Fin n, H.Adj u y1 ∧ H.Adj u y2 ∧ c' s(u, y1) ≠ c' s(u, y2)) :=
  signNoMono_flip_adj_deg2_mono hc hsign huz hu2 hz2 hu_mono hz_ok

/-- Unconditional `Gap S2` repair for adjacent degree-2 vertices `{u, w}` starting from ANY
`SignNoMono(H, σ)` coloring `c`. -/
theorem gapS2_repair_of_adj_core {n : ℕ}
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {u w : Fin n} (huw : H.Adj u w) (hu2 : H.degree u = 2) (hw2 : H.degree w = 2)
    (a : Fin 2) (σ : Fin n → Fin 2)
    {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoringV H c)
    (hsign : ∀ z : Fin n, H.degree z = 2 → ¬ (∀ y : Fin n, H.Adj z y → c s(z, y) = σ z)) :
    ∃ c' : Sym2 (Fin n) → Fin 2, IsLinearColoringV H c' ∧
      (∀ z : Fin n, H.degree z = 2 → ¬ (∀ y : Fin n, H.Adj z y → c' s(z, y) = σ z)) ∧
      ¬ ((∀ y : Fin n, H.Adj u y → c' s(u, y) = a) ∧ (∀ y : Fin n, H.Adj w y → c' s(w, y) = a)) := by
  by_cases hboth : (∀ y : Fin n, H.Adj u y → c s(u, y) = a) ∧
      (∀ y : Fin n, H.Adj w y → c s(w, y) = a)
  · obtain ⟨c', hc', hsign', y1, y2, hy1, hy2, hy12⟩ :=
      signNoMono_flip_adj_deg2_mono hc hsign huw hu2 hw2 hboth.1 (Or.inl hboth.2)
    exact ⟨c', hc', hsign', fun ⟨hu_mono, _⟩ => hy12 ((hu_mono y1 hy1).trans (hu_mono y2 hy2).symm)⟩
  · exact ⟨c, hc, hsign, hboth⟩

end LeafFlipRepair

end Arxiv200706066Even24GapBaseCore
