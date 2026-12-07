import EvenDeg24SignBi2Ext

/-!
Phase 22 Milestone 22.1 -- `EvenDeg24SignMatchingNBMProp` Universal Reduction & Base/Pendant/Twin-C4 Closure
(`EvenDeg24SignMatching_core`):

1. `IsV2Matching`, `SatisfiesSignMatching`, `EvenDeg24SignMatchingNBMProp`, & unconditional reductions
   to `GapS2NotBothMonoProp`, `EvenDeg24SignNoMonoProp`, and `OMA.S_arxiv_2007_06066.main`.
2. `signMatching_of_all_deg2`: full `2`-regular base case proved via connected all-bichrom-except-one
   (`signNoMono_all_bichrom_except_one_of_connected_deg2`) and an extremal component transversal lemma
   (`exists_indep_transversal_matching`).
3. `signMatching_k3_pendant_extend` & `signMatching_c4_pendant_extend`: unconditional `K_3` and `C_4`
   pendant closures for `SatisfiesSignMatching`.
4. `signMatching_twinC4_extend`: full Twin-`C_4` pivot closure for BOTH `σ v1 = σ v2` and `σ v1 ≠ σ v2`.
5. `NonTwinSignMatchingStepProp`, `evenDeg24_signMatching_of_nontwin_step_core`, &
   `main_of_signMatching_nontwin_step_core`: unconditional reduction of the full conjecture to ONLY
   the single Non-Twin step `NonTwinSignMatchingStepProp`.
-/

namespace Arxiv200706066Even24SignMatchingCore

open SimpleGraph Finset OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElimCore Arxiv200706066MinElim Arxiv200706066Sparse23Core
  Arxiv200706066Even24MinCECore Arxiv200706066Even24PivotCore Arxiv200706066Even24SignExtCore
  Arxiv200706066Even24BaseCore Arxiv200706066Even24UnivCore Arxiv200706066Even24Univ
  Arxiv200706066Even24GapBaseCore Arxiv200706066Even24GapBase
  Arxiv200706066Even24SignBi2ExtCore Arxiv200706066Even24SignBi2Ext

section DefinitionsAndReductions

/-- A symmetric involution-style matching on `V_2(G)`. -/
def IsV2Matching {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (mate : V → Option V) : Prop :=
  ∀ v w : V, mate v = some w → v ≠ w ∧ G.degree v = 2 ∧ G.degree w = 2 ∧ mate w = some v

lemma isV2Matching_inj {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {mate : V → Option V}
    (hmate : IsV2Matching G mate) {v1 v2 w : V}
    (h1 : mate v1 = some w) (h2 : mate v2 = some w) : v1 = v2 := by
  have hw1 := (hmate v1 w h1).2.2.2
  have hw2 := (hmate v2 w h2).2.2.2
  exact Option.some.inj (hw1.symm.trans hw2)

lemma not_mono_of_bichrom_p22 {V : Type} {G : SimpleGraph V} {c : Sym2 V → Fin 2} {v : V}
    (hbi : ∃ y1 y2 : V, G.Adj v y1 ∧ G.Adj v y2 ∧ c s(v, y1) ≠ c s(v, y2)) (a : Fin 2) :
    ¬ (∀ y : V, G.Adj v y → c s(v, y) = a) := fun hall => by
  obtain ⟨y1, y2, hy1, hy2, hne⟩ := hbi
  exact hne ((hall y1 hy1).trans (hall y2 hy2).symm)

/-- Joint `SignNoMono(G, σ)` + `NotBothMono(M)` predicate for matching `mate` on `V_2(G)`. -/
def SatisfiesSignMatching {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → Fin 2) (mate : V → Option V) (c : Sym2 V → Fin 2) : Prop :=
  IsLinearColoringV G c ∧
  (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) ∧
  (∀ v w : V, mate v = some w →
    ¬ ((∀ y : V, G.Adj v y → c s(v, y) = opp2 (σ v)) ∧
       (∀ y : V, G.Adj w y → c s(w, y) = opp2 (σ w))))

/-- Universal `SignNoMono + MatchingNotBothMono` invariant on `2`-degenerate `{2, 4}`-regular graphs. -/
def EvenDeg24SignMatchingNBMProp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegenerate G 2 → IsEvenDeg24 G →
    ∀ (σ : Fin n → Fin 2) (mate : Fin n → Option (Fin n)),
      IsV2Matching G mate → ∃ c : Sym2 (Fin n) → Fin 2, SatisfiesSignMatching G σ mate c

theorem gapS2_of_signMatching_core (hSM : EvenDeg24SignMatchingNBMProp) :
    GapS2NotBothMonoProp := by
  intro n H _ hdeg heven u w huw hu2 hw2 a σ hσu hσw
  classical
  let mate : Fin n → Option (Fin n) := fun x =>
    if x = u then some w else if x = w then some u else none
  have hmate : IsV2Matching H mate := by
    intro v z hvz
    dsimp only [mate] at hvz
    by_cases hvu : v = u
    · rw [if_pos hvu] at hvz
      rcases Option.some.inj hvz with rfl
      refine ⟨hvu ▸ huw, hvu ▸ hu2, hw2, ?_⟩
      simp [mate, huw.symm, hvu]
    · rw [if_neg hvu] at hvz
      by_cases hvw : v = w
      · rw [if_pos hvw] at hvz
        rcases Option.some.inj hvz with rfl
        refine ⟨hvw ▸ huw.symm, hvw ▸ hw2, hu2, ?_⟩
        simp [mate, hvw]
      · rw [if_neg hvw] at hvz
        cases hvz
  obtain ⟨c, hc, hsign, hnbm⟩ := hSM n H hdeg heven σ mate hmate
  refine ⟨c, hc, hsign, ?_⟩
  have hmu : mate u = some w := by simp [mate]
  intro ⟨hu_m, hw_m⟩
  refine hnbm u w hmu ⟨?_, ?_⟩
  · intro y hy
    rw [hσu, opp2_opp2]
    exact hu_m y hy
  · intro y hy
    rw [hσw, opp2_opp2]
    exact hw_m y hy

theorem evenDeg24_signNoMono_of_signMatching_core (hSM : EvenDeg24SignMatchingNBMProp) :
    EvenDeg24SignNoMonoProp := by
  intro n G _ hdeg heven σ
  obtain ⟨c, hc, hsign, _⟩ := hSM n G hdeg heven σ (fun _ => none) (fun _ _ h => by cases h)
  exact ⟨c, hc, hsign⟩

theorem main_of_evenDeg24_signMatching_core (hSM : EvenDeg24SignMatchingNBMProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_evenDeg24_signNoMono_V (evenDeg24_signNoMono_of_signMatching_core hSM)

end DefinitionsAndReductions

section AllDeg2SignMatchingBase

private lemma walk_first_edge_adj_p22 {W : Type} {H : SimpleGraph W} {a b : W}
    (w : H.Walk a b) (hne : a ≠ b) :
    ∃ y ∈ w.support, H.Adj a y ∧ s(a, y) ∈ w.edges := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons hadj r => exact ⟨_, List.mem_cons_of_mem _ (Walk.start_mem_support r), hadj, by simp⟩

private lemma trail_two_adj_mid_p22 {W : Type} {H : SimpleGraph W} :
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
      obtain ⟨y2, hy2_r, hcy2, hed2⟩ := walk_first_edge_adj_p22 r hxb
      have hnodup : s(a, x) ∉ r.edges := (List.nodup_cons.mp hw.edges_nodup).1
      have hne12 : a ≠ y2 := by
        intro heq
        subst heq
        rw [Sym2.eq_swap] at hed2
        exact hnodup hed2
      exact ⟨a, y2, by simp, List.mem_cons_of_mem _ hy2_r, hne12, hadj.symm, hcy2⟩
    · obtain ⟨y1, y2, hy1, hy2, h12, ha1, ha2⟩ := ih hw.of_cons x hx_r hxc hxb
      exact ⟨y1, y2, List.mem_cons_of_mem _ hy1, List.mem_cons_of_mem _ hy2, h12, ha1, ha2⟩

private lemma isCycle_two_adj_in_support_p22 {W : Type} {H : SimpleGraph W} {z0 : W}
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
      obtain ⟨y2, hy2_rev, hzy2, hed2⟩ := walk_first_edge_adj_p22 q.reverse hcz.symm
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
        obtain ⟨y2, hy2_q, hcy2, hed2⟩ := walk_first_edge_adj_p22 q hcz
        have hnodup : s(z0, x) ∉ q.edges := (List.nodup_cons.mp htr.edges_nodup).1
        have hne : z0 ≠ y2 := by
          intro heq
          subst heq
          rw [Sym2.eq_swap] at hed2
          exact hnodup hed2
        exact ⟨z0, y2, by simp, List.mem_cons_of_mem _ hy2_q, hne, hadj.symm, hcy2⟩
      · obtain ⟨y1, y2, hy1, hy2, h12, ha1, ha2⟩ :=
          trail_two_adj_mid_p22 q htr.of_cons x hxq hxc hxz0
        exact ⟨y1, y2, List.mem_cons_of_mem _ hy1, List.mem_cons_of_mem _ hy2, h12, ha1, ha2⟩

private lemma exists_liftSubgraphWalk_p22 {W : Type} {H1 : SimpleGraph W} {S : Set W}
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

private lemma induce_connected_drop_isAcyclic_p22 {V : Type} [Fintype V] [DecidableEq V]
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
    obtain ⟨y1, y2, hy1_p, hy2_p, h12, ha1, ha2⟩ := isCycle_two_adj_in_support_p22 p hp zx hzx_p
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

private lemma glue_reachable_coloring_p22 {V : Type} [Fintype V] [DecidableEq V]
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
      obtain ⟨pC, hpC_eq⟩ := exists_liftSubgraphWalk_p22 hm hm' p hz hz hsupp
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
      obtain ⟨pR, hpR_eq⟩ := exists_liftSubgraphWalk_p22 hm hm' p hz hz hsupp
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

/-- Every connected `2`-regular graph admits a `SignNoMono` `2`-LF making EVERY vertex
other than a chosen root `r` bichromatic. -/
private theorem signNoMono_all_bichrom_except_one_of_connected_deg2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : ∀ x y : V, G.Reachable x y)
    (hall2 : ∀ v : V, G.degree v = 2)
    (r : V) (σ : V → Fin 2) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ z : V, ¬ (∀ y : V, G.Adj z y → c s(z, y) = σ z)) ∧
      (∀ z : V, z ≠ r → ∃ y1 y2 : V, G.Adj z y1 ∧ G.Adj z y2 ∧ c s(z, y1) ≠ c s(z, y2)) := by
  classical
  obtain ⟨u, _, _, hru, _, _⟩ := exists_pair_of_degree_eq_two G (hall2 r)
  obtain ⟨a, b, hab, hua, hub, honly_u⟩ := exists_pair_of_degree_eq_two G (hall2 u)
  have hw_choice : ∃ w : V, w ≠ r ∧ G.Adj u w ∧ ∀ z : V, G.Adj u z → z = w ∨ z = r := by
    rcases (honly_u r).mp hru.symm with rfl | rfl
    · exact ⟨b, hab.symm, hub, fun z hz => ((honly_u z).mp hz).symm⟩
    · exact ⟨a, hab, hua, fun z hz => (honly_u z).mp hz⟩
  obtain ⟨w, hwr, huw, honly_wr⟩ := hw_choice
  let S0 : Set V := {x : V | x ≠ u}
  let V0 := {x : V // x ∈ S0}
  let H0 := G.induce S0
  have hac0 : H0.IsAcyclic := induce_connected_drop_isAcyclic_p22 G hconn hall2 u
  have hmax0 : ∀ z : V0, H0.degree z ≤ 2 := fun z =>
    (degree_induce_le_p19 G S0 z).trans (by rw [hall2 z.1])
  obtain ⟨c0, hc0, hbi0⟩ := forest_maxDeg2_all_deg2_bichrom (Fintype.card V0) (le_refl _) H0 hac0 hmax0
  let r0 : V0 := ⟨r, hru.ne⟩
  let w0 : V0 := ⟨w, huw.ne.symm⟩
  have hdeg_r0 : H0.degree r0 = 1 := by
    have h1 : H0.degree r0 + 1 = G.degree r := by convert degree_induce_ne_add_one G hru.symm using 2
    have h2 := hall2 r
    omega
  have hdeg_w0 : H0.degree w0 = 1 := by
    have h1 : H0.degree w0 + 1 = G.degree w := by convert degree_induce_ne_add_one G huw using 2
    have h2 := hall2 w
    omega
  have hne_r0 : (H0.neighborFinset r0).Nonempty :=
    Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_r0]; omega)
  have hne_w0 : (H0.neighborFinset w0).Nonempty :=
    Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_w0]; omega)
  obtain ⟨r', hr'⟩ := hne_r0
  obtain ⟨w', hw'⟩ := hne_w0
  have hr'_adj : H0.Adj r0 r' := (mem_neighborFinset H0 r0 r').mp hr'
  have hw'_adj : H0.Adj w0 w' := (mem_neighborFinset H0 w0 w').mp hw'
  let cr_orig := c0 s(r0, r')
  let target_r := opp2 (σ r)
  let c0' : Sym2 V0 → Fin 2 := if cr_orig = target_r then c0 else fun s => opp2 (c0 s)
  have hc0' : IsLinearColoringV H0 c0' := by
    by_cases hcr : cr_orig = target_r
    · simpa [c0', hcr] using hc0
    · simpa [c0', hcr] using isLinearColoringV_swap_p19 H0 hc0
  have hc0'_r : c0' s(r0, r') = target_r := by
    by_cases hcr : cr_orig = target_r
    · have h1 : c0' s(r0, r') = cr_orig := by simp [c0', hcr, cr_orig]
      exact h1.trans hcr
    · have h1 : c0' s(r0, r') = opp2 cr_orig := by simp [c0', hcr, cr_orig]
      have hopp : opp2 cr_orig = target_r := by
        simpa [opp2_opp2] using congrArg opp2 (fin2_ne_iff_eq_opp2.mp hcr)
      exact h1.trans hopp
  have hbi0' : ∀ z : V0, H0.degree z = 2 →
      ∃ y1 y2 : V0, H0.Adj z y1 ∧ H0.Adj z y2 ∧ c0' s(z, y1) ≠ c0' s(z, y2) := by
    intro z hz
    obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbi0 z hz
    refine ⟨y1, y2, hy1, hy2, ?_⟩
    by_cases hcr : cr_orig = target_r
    · simpa [c0', hcr] using hy12
    · simp only [c0', hcr, ↓reduceIte]
      intro heq
      exact hy12 (by simpa [opp2_opp2] using congrArg opp2 heq)
  let cw := c0' s(w0, w')
  let c := extendColoring u c0' (fun z => if z = w then opp2 cw else cw)
  have hr_le : (colorClassV H0 c0' cw).degree r0 ≤ 1 :=
    (degree_le_of_le (colorClassV_le _ c0' cw) r0).trans hdeg_r0.le
  have hw_le : (colorClassV H0 c0' (opp2 cw)).degree w0 ≤ 1 :=
    (degree_le_of_le (colorClassV_le _ c0' (opp2 cw)) w0).trans hdeg_w0.le
  have hc : IsLinearColoringV G c :=
    isLinearColoringV_extend_deg2_diff G hwr huw hru.symm honly_wr c0' hc0' (opp2 cw) cw (opp2_ne cw)
      hw_le hr_le
  have hcuw : c s(u, w) = opp2 cw := by
    dsimp only [c]; rw [extendColoring_self_left]; exact if_pos rfl
  have hcur : c s(u, r) = cw := by
    dsimp only [c]; rw [extendColoring_self_left]; exact if_neg hwr.symm
  have hcw_w' : c s(w, w'.1) = cw := by
    dsimp only [c]
    rw [extendColoring_ne u w w'.1 c0' _ huw.ne.symm w'.2]
    rfl
  have hcr_r' : c s(r, r'.1) = target_r := by
    dsimp only [c]
    rw [extendColoring_ne u r r'.1 c0' _ hru.ne r'.2]
    exact hc0'_r
  have hbi_all : ∀ z : V, z ≠ r → ∃ y1 y2 : V, G.Adj z y1 ∧ G.Adj z y2 ∧ c s(z, y1) ≠ c s(z, y2) := by
    intro z hzr
    by_cases hzu : z = u
    · subst hzu
      exact ⟨w, r, huw, hru.symm, by rw [hcuw, hcur]; exact opp2_ne cw⟩
    · by_cases hzw : z = w
      · subst hzw
        exact ⟨u, w'.1, huw.symm, hw'_adj, by rw [Sym2.eq_swap, hcuw, hcw_w']; exact opp2_ne cw⟩
      · let z0 : V0 := ⟨z, hzu⟩
        have hnot_zu : ¬ G.Adj z u := fun hadj => by
          rcases honly_wr z hadj.symm with h | h <;> [exact hzw h; exact hzr h]
        have hdeg_z0 : H0.degree z0 = 2 :=
          (degree_induce_ne_eq_of_not_adj G hzu hnot_zu).trans (hall2 z)
        obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbi0' z0 hdeg_z0
        have h1eq : c s(z, y1.1) = c0' s(z0, y1) := extendColoring_ne u z y1.1 c0' _ hzu y1.2
        have h2eq : c s(z, y2.1) = c0' s(z0, y2) := extendColoring_ne u z y2.1 c0' _ hzu y2.2
        exact ⟨y1.1, y2.1, hy1, hy2, by rw [h1eq, h2eq]; exact hy12⟩
  refine ⟨c, hc, fun z hall => ?_, hbi_all⟩
  by_cases hzr : z = r
  · subst hzr
    have h1 := hall r'.1 hr'_adj
    rw [hcr_r'] at h1
    exact opp2_ne (σ z) h1
  · exact not_mono_of_bichrom_p22 (hbi_all z hzr) (σ z) hall

private lemma reflTransGen_iff_nat_chain_p22 {α : Type} (R : α → α → Prop) (a b : α) :
    Relation.ReflTransGen R a b ↔
      ∃ (k : ℕ) (f : ℕ → α), f 0 = a ∧ f k = b ∧ ∀ i : ℕ, i < k → R (f i) (f (i + 1)) := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨0, fun _ => b, rfl, rfl, fun i hi => by omega⟩
    | @head x y hx _ ih =>
      obtain ⟨k, f, hf0, hfl, hstep⟩ := ih
      let g : ℕ → α := fun i => match i with | 0 => x | j + 1 => f j
      refine ⟨k + 1, g, rfl, hfl, fun i hi => ?_⟩
      cases i with
      | zero => simpa [g, hf0] using hx
      | succ j => exact hstep j (by omega)
  · intro ⟨k, f, hf0, hfl, hstep⟩
    suffices h : ∀ m : ℕ, m ≤ k → Relation.ReflTransGen R (f 0) (f m) by
      rw [← hf0, ← hfl]
      exact h k (le_refl k)
    intro m
    induction m with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ m ihm =>
      intro hm
      exact (ihm (Nat.le_of_succ_le hm)).tail (hstep m (by omega))

/-- Extremal Independent Component Transversal: in any `2`-regular graph equipped with matching `mate`,
there exists a subset `T` picking exactly one vertex from each connected component such that `T` is
`mate`-independent. -/
theorem exists_indep_transversal_matching {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hall2 : ∀ v : V, G.degree v = 2)
    (mate : V → Option V) (hmate : IsV2Matching G mate) :
    ∃ T : Finset V,
      (∀ x ∈ T, ∀ y ∈ T, mate x ≠ some y) ∧
      (∀ x ∈ T, ∀ y ∈ T, G.Reachable x y → x = y) ∧
      (∀ v : V, ∃ r ∈ T, G.Reachable v r) := by
  classical
  let Good : Finset V → Prop := fun T =>
    (∀ x ∈ T, ∀ y ∈ T, mate x ≠ some y) ∧
    (∀ x ∈ T, ∀ y ∈ T, G.Reachable x y → x = y)
  let cands : Finset (Finset V) := Finset.univ.filter Good
  have hne_cands : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩⟩⟩
  obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image cands Finset.card hne_cands
  obtain ⟨hT_mate, hT_comp⟩ := (Finset.mem_filter.mp hT_mem).2
  have hT_good : Good T := ⟨hT_mate, hT_comp⟩
  refine ⟨T, hT_mate, hT_comp, ?_⟩
  by_contra hmiss
  push Not at hmiss
  obtain ⟨v0, hv0⟩ := hmiss
  let StepC : G.ConnectedComponent → G.ConnectedComponent → Prop := fun C1 C2 =>
    ∃ v t : V, G.connectedComponentMk v = C1 ∧ v ∉ T ∧ t ∈ T ∧ mate v = some t ∧
      G.connectedComponentMk t = C2
  let C0 : G.ConnectedComponent := G.connectedComponentMk v0
  let RC : Finset G.ConnectedComponent :=
    Finset.univ.filter (fun C => Relation.ReflTransGen StepC C0 C)
  let W : Finset V := Finset.univ.filter (fun v => G.connectedComponentMk v ∈ RC ∧ v ∉ T)
  let TR : Finset V := T.filter (fun t => G.connectedComponentMk t ∈ RC)
  have hW_match : ∀ v ∈ W, ∃ t ∈ T, mate v = some t := by
    by_contra hbad
    push Not at hbad
    let Q : ℕ → Prop := fun k =>
      ∃ (v : V) (f : ℕ → G.ConnectedComponent),
        f 0 = C0 ∧ f k = G.connectedComponentMk v ∧
        v ∉ T ∧ (∀ t ∈ T, mate v ≠ some t) ∧
        ∀ i : ℕ, i < k → StepC (f i) (f (i + 1))
    have hexQ : ∃ k, Q k := by
      obtain ⟨v, hvW, hvn⟩ := hbad
      have hvmem := (Finset.mem_filter.mp hvW).2
      have hrc := (Finset.mem_filter.mp hvmem.1).2
      obtain ⟨k, f, hf0, hfl, hstep⟩ := (reflTransGen_iff_nat_chain_p22 StepC C0 _).mp hrc
      exact ⟨k, v, f, hf0, hfl, hvmem.2, hvn, hstep⟩
    let kmin := Nat.find hexQ
    obtain ⟨v, f, hf0, hfl, hv_not_T, hv_no_mate, hstep⟩ := Nat.find_spec hexQ
    have hf_inj : ∀ i j : ℕ, i ≤ kmin → j ≤ kmin → f i = f j → i = j := by
      intro i j hik hjk hij
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exfalso
        let k' := i + (kmin - j)
        have hk_lt : k' < kmin := by dsimp only [k']; omega
        let g : ℕ → G.ConnectedComponent := fun p =>
          if p ≤ i then f p else f (j + (p - i))
        have hg0 : g 0 = C0 := by dsimp only [g]; rw [if_pos (Nat.zero_le _)]; exact hf0
        have hgl : g k' = G.connectedComponentMk v := by
          dsimp only [g, k']
          by_cases hle : i + (kmin - j) ≤ i
          · rw [if_pos hle]
            have h1 : i + (kmin - j) = i := by omega
            have h2 : j = kmin := by omega
            rw [h1, hij, h2]; exact hfl
          · rw [if_neg hle]
            exact (congrArg f (by omega)).trans hfl
        have hg_step : ∀ p : ℕ, p < k' → StepC (g p) (g (p + 1)) := by
          intro p hp
          dsimp only [k'] at hp
          by_cases hpi : p < i
          · dsimp only [g]; rw [if_pos (by omega), if_pos (by omega)]
            exact hstep p (by omega)
          · by_cases hpeq : p = i
            · subst hpeq
              dsimp only [g]; rw [if_pos (le_refl _), if_neg (by omega)]
              have hidx : j + (p + 1 - p) = j + 1 := by omega
              rw [hidx, hij]
              exact hstep j (by omega)
            · dsimp only [g]; rw [if_neg (by omega), if_neg (by omega)]
              have hidx : j + (p + 1 - i) = (j + (p - i)) + 1 := by omega
              rw [hidx]
              exact hstep (j + (p - i)) (by omega)
        exact Nat.find_min hexQ hk_lt ⟨v, g, hg0, hgl, hv_not_T, hv_no_mate, hg_step⟩
      · exact heq
      · exfalso
        let k' := j + (kmin - i)
        have hk_lt : k' < kmin := by dsimp only [k']; omega
        let g : ℕ → G.ConnectedComponent := fun p =>
          if p ≤ j then f p else f (i + (p - j))
        have hg0 : g 0 = C0 := by dsimp only [g]; rw [if_pos (Nat.zero_le _)]; exact hf0
        have hgl : g k' = G.connectedComponentMk v := by
          dsimp only [g, k']
          by_cases hle : j + (kmin - i) ≤ j
          · rw [if_pos hle]
            have h1 : j + (kmin - i) = j := by omega
            have h2 : i = kmin := by omega
            rw [h1, ← hij, h2]; exact hfl
          · rw [if_neg hle]
            exact (congrArg f (by omega)).trans hfl
        have hg_step : ∀ p : ℕ, p < k' → StepC (g p) (g (p + 1)) := by
          intro p hp
          dsimp only [k'] at hp
          by_cases hpj : p < j
          · dsimp only [g]; rw [if_pos (by omega), if_pos (by omega)]
            exact hstep p (by omega)
          · by_cases hpeq : p = j
            · subst hpeq
              dsimp only [g]; rw [if_pos (le_refl _), if_neg (by omega)]
              have hidx : i + (p + 1 - p) = i + 1 := by omega
              rw [hidx, ← hij]
              exact hstep i (by omega)
            · dsimp only [g]; rw [if_neg (by omega), if_neg (by omega)]
              have hidx : i + (p + 1 - j) = (i + (p - j)) + 1 := by omega
              rw [hidx]
              exact hstep (i + (p - j)) (by omega)
        exact Nat.find_min hexQ hk_lt ⟨v, g, hg0, hgl, hv_not_T, hv_no_mate, hg_step⟩
    have hstep_fin : ∀ i : Fin kmin, StepC (f i.1) (f (i.1 + 1)) := fun i => hstep i.1 i.2
    choose vi ti hvi_c hvi_not hti_T hvi_mate hti_c using hstep_fin
    let vseq : Fin (kmin + 1) → V := fun j =>
      if h : j.1 < kmin then vi ⟨j.1, h⟩ else v
    have hvseq_c : ∀ j : Fin (kmin + 1), G.connectedComponentMk (vseq j) = f j.1 := fun j => by
      dsimp only [vseq]
      by_cases hj : j.1 < kmin
      · rw [dif_pos hj]; exact hvi_c ⟨j.1, hj⟩
      · rw [dif_neg hj]; have hlast : j.1 = kmin := by omega
        rw [hlast]; exact hfl.symm
    have hvseq_not_T : ∀ j : Fin (kmin + 1), vseq j ∉ T := fun j => by
      dsimp only [vseq]
      by_cases hj : j.1 < kmin
      · rw [dif_pos hj]; exact hvi_not ⟨j.1, hj⟩
      · rw [dif_neg hj]; exact hv_not_T
    have hvseq_inj : Function.Injective vseq := fun j1 j2 h =>
      Fin.ext (hf_inj j1.1 j2.1 (by omega) (by omega)
        ((hvseq_c j1).symm.trans ((congrArg G.connectedComponentMk h).trans (hvseq_c j2))))
    have hti_inj : Function.Injective ti := fun i1 i2 h =>
      Fin.ext (by
        have h1 := hf_inj (i1.1 + 1) (i2.1 + 1) (by omega) (by omega)
          ((hti_c i1).symm.trans ((congrArg G.connectedComponentMk h).trans (hti_c i2)))
        omega)
    let Rem : Finset V := Finset.univ.image ti
    let Add : Finset V := Finset.univ.image vseq
    have hRem_sub : Rem ⊆ T := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hti_T i
    have hAdd_disj : Disjoint Add T := Finset.disjoint_left.mpr fun x hxA hxT => by
      rcases Finset.mem_image.mp hxA with ⟨j, _, rfl⟩
      exact hvseq_not_T j hxT
    let T' : Finset V := (T \ Rem) ∪ Add
    have hT'_good : Good T' := by
      have hcomp' : ∀ x ∈ T', ∀ y ∈ T', G.Reachable x y → x = y := by
        intro x hx y hy hxy
        have hmk_eq : G.connectedComponentMk x = G.connectedComponentMk y :=
          ConnectedComponent.sound hxy
        rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
          rcases Finset.mem_union.mp hy with hy1 | hy2
        · exact hT_comp x (Finset.sdiff_subset hx1) y (Finset.sdiff_subset hy1) hxy
        · exfalso
          rcases Finset.mem_sdiff.mp hx1 with ⟨hxT, hxRem⟩
          rcases Finset.mem_image.mp hy2 with ⟨j, _, rfl⟩
          rw [hvseq_c j] at hmk_eq
          by_cases hj0 : j.1 = 0
          · rw [hj0, hf0] at hmk_eq
            exact hv0 x hxT (ConnectedComponent.exact hmk_eq.symm)
          · let i : Fin kmin := ⟨j.1 - 1, by omega⟩
            have hj_eq : j.1 = i.1 + 1 := by simp [i]; omega
            rw [hj_eq, ← hti_c i] at hmk_eq
            have heq_xt : x = ti i := hT_comp x hxT (ti i) (hti_T i) (ConnectedComponent.exact hmk_eq)
            exact hxRem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq_xt.symm⟩)
        · exfalso
          rcases Finset.mem_sdiff.mp hy1 with ⟨hyT, hyRem⟩
          rcases Finset.mem_image.mp hx2 with ⟨j, _, rfl⟩
          rw [hvseq_c j] at hmk_eq
          by_cases hj0 : j.1 = 0
          · rw [hj0, hf0] at hmk_eq
            exact hv0 y hyT (ConnectedComponent.exact hmk_eq)
          · let i : Fin kmin := ⟨j.1 - 1, by omega⟩
            have hj_eq : j.1 = i.1 + 1 := by simp [i]; omega
            rw [hj_eq, ← hti_c i] at hmk_eq
            have heq_yt : y = ti i := hT_comp y hyT (ti i) (hti_T i) (ConnectedComponent.exact hmk_eq.symm)
            exact hyRem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq_yt.symm⟩)
        · rcases Finset.mem_image.mp hx2 with ⟨j1, _, rfl⟩
          rcases Finset.mem_image.mp hy2 with ⟨j2, _, rfl⟩
          rw [hvseq_c j1, hvseq_c j2] at hmk_eq
          exact congrArg vseq (Fin.ext (hf_inj j1.1 j2.1 (by omega) (by omega) hmk_eq))
      refine ⟨fun x hx y hy hmx => ?_, hcomp'⟩
      have not_Add_match : ∀ z ∈ Add, ∀ w ∈ T', mate z ≠ some w := fun z hz w hw hzw => by
        rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
        by_cases hj : j.1 < kmin
        · have hvj : vseq j = vi ⟨j.1, hj⟩ := by dsimp only [vseq]; rw [dif_pos hj]
          rw [hvj, hvi_mate ⟨j.1, hj⟩] at hzw
          have hwt : w = ti ⟨j.1, hj⟩ := Option.some.inj hzw.symm
          rw [hwt] at hw
          rcases Finset.mem_union.mp hw with hw1 | hw2
          · exact (Finset.mem_sdiff.mp hw1).2 (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩)
          · exact Finset.disjoint_left.mp hAdd_disj hw2 (hti_T ⟨j.1, hj⟩)
        · have hvlast : vseq j = v := by dsimp only [vseq]; rw [dif_neg hj]
          rw [hvlast] at hzw
          rcases Finset.mem_union.mp hw with hw1 | hw2
          · exact hv_no_mate w (Finset.sdiff_subset hw1) hzw
          · rcases Finset.mem_image.mp hw2 with ⟨j2, _, rfl⟩
            by_cases hj2 : j2.1 < kmin
            · have hvj2 : vseq j2 = vi ⟨j2.1, hj2⟩ := by dsimp only [vseq]; rw [dif_pos hj2]
              rw [hvj2] at hzw
              have hback := (hmate v _ hzw).2.2.2
              rw [hvi_mate ⟨j2.1, hj2⟩] at hback
              have hv_eq : v = ti ⟨j2.1, hj2⟩ := Option.some.inj hback.symm
              exact hv_not_T (hv_eq ▸ hti_T ⟨j2.1, hj2⟩)
            · have hvlast2 : vseq j2 = v := by dsimp only [vseq]; rw [dif_neg hj2]
              rw [hvlast2] at hzw
              exact (hmate v v hzw).1 rfl
      rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact hT_mate x (Finset.sdiff_subset hx1) y (Finset.sdiff_subset hy1) hmx
      · exact not_Add_match y hy2 x hx (hmate x y hmx).2.2.2
      · exact not_Add_match x hx2 y hy hmx
      · exact not_Add_match x hx2 y hy hmx
    have hT'_mem : T' ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'_good⟩
    have hcard_le := hT_max T' hT'_mem
    have hdisj_diff : Disjoint (T \ Rem) Add := Finset.disjoint_of_subset_left Finset.sdiff_subset hAdd_disj.symm
    have hT'_card : T'.card = (T \ Rem).card + Add.card := Finset.card_union_of_disjoint hdisj_diff
    have hdiff_card : (T \ Rem).card = T.card - Rem.card := Finset.card_sdiff_of_subset hRem_sub
    have hRem_card : Rem.card = kmin := by
      rw [Finset.card_image_of_injective _ hti_inj, Finset.card_fin]
    have hAdd_card : Add.card = kmin + 1 := by
      rw [Finset.card_image_of_injective _ hvseq_inj, Finset.card_fin]
    have hRem_le : Rem.card ≤ T.card := Finset.card_le_card hRem_sub
    omega
  have hW_to_TR : ∀ v ∈ W, ∃ t ∈ TR, mate v = some t := fun v hvW => by
    obtain ⟨t, htT, hvt⟩ := hW_match v hvW
    have hvmem := (Finset.mem_filter.mp hvW).2
    have hrc_v := (Finset.mem_filter.mp hvmem.1).2
    have hstep_vt : StepC (G.connectedComponentMk v) (G.connectedComponentMk t) :=
      ⟨v, t, rfl, hvmem.2, htT, hvt, rfl⟩
    refine ⟨t, Finset.mem_filter.mpr ⟨htT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc_v.tail hstep_vt⟩⟩, hvt⟩
  have hW_le_TR : W.card ≤ TR.card := by
    choose f hfTR hfv using fun v : {v : V // v ∈ W} => hW_to_TR v.1 v.2
    refine Finset.card_le_card_of_injOn
      (fun v => if hv : v ∈ W then f ⟨v, hv⟩ else v) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe] at hv ⊢
      rw [dif_pos hv]
      exact hfTR ⟨v, hv⟩
    · intro v1 hv1 v2 hv2 heq
      simp only [Finset.mem_coe] at hv1 hv2
      dsimp only at heq
      rw [dif_pos hv1, dif_pos hv2] at heq
      have hm1 := hfv ⟨v1, hv1⟩
      have hm2 := hfv ⟨v2, hv2⟩
      rw [heq] at hm1
      exact isV2Matching_inj hmate hm1 hm2
  have hTR_le_RC : TR.card + 1 ≤ RC.card := by
    have hC0_mem : C0 ∈ RC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hTR_img : TR.card = (TR.image G.connectedComponentMk).card := by
      refine (Finset.card_image_of_injOn fun t1 ht1 t2 ht2 hmk => ?_).symm
      exact hT_comp t1 (Finset.mem_filter.mp ht1).1 t2 (Finset.mem_filter.mp ht2).1
        (ConnectedComponent.exact hmk)
    have hsub_erase : TR.image G.connectedComponentMk ⊆ RC.erase C0 := fun C hC => by
      rcases Finset.mem_image.mp hC with ⟨t, htTR, rfl⟩
      obtain ⟨htT, htRC⟩ := Finset.mem_filter.mp htTR
      refine Finset.mem_erase.mpr ⟨fun h0 => ?_, htRC⟩
      exact hv0 t htT (ConnectedComponent.exact h0.symm)
    have h1 := hTR_img ▸ Finset.card_le_card hsub_erase
    rw [Finset.card_erase_of_mem hC0_mem] at h1
    have hpos : 1 ≤ RC.card := Finset.card_pos.mpr ⟨C0, hC0_mem⟩
    omega
  have hRC_W : 2 * RC.card ≤ W.card := by
    have hmap : ∀ v ∈ W, G.connectedComponentMk v ∈ RC := fun v hv => (Finset.mem_filter.mp hv).2.1
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    have hfib : ∀ C ∈ RC, 2 ≤ (W.filter (fun v => G.connectedComponentMk v = C)).card := by
      intro C hC
      obtain ⟨u, hu_rep⟩ := C.exists_rep
      obtain ⟨a, b, hab, hua, hub, _⟩ := exists_pair_of_degree_eq_two G (hall2 u)
      let S3 : Finset V := {u, a, b}
      have hS3_card : S3.card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hab]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hua.ne, hub.ne⟩
      let S3_notT := S3.filter (fun x => x ∉ T)
      have hS3_sub_fib : S3_notT ⊆ W.filter (fun v => G.connectedComponentMk v = C) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hx3, hxnot⟩
        have hxu : G.connectedComponentMk x = C := by
          rw [← hu_rep]
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx3
          rcases hx3 with rfl | rfl | rfl
          · rfl
          · exact ConnectedComponent.sound (Adj.reachable hua.symm)
          · exact ConnectedComponent.sound (Adj.reachable hub.symm)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu ▸ hC, hxnot⟩, hxu⟩
      have hS3_T_le1 : (S3.filter (fun x => x ∈ T)).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
        have hx1 := Finset.mem_filter.mp hx
        have hy1 := Finset.mem_filter.mp hy
        have hrx : G.Reachable u x := by
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1.1 with rfl | rfl | rfl
          · exact Reachable.refl _
          · exact Adj.reachable hua
          · exact Adj.reachable hub
        have hry : G.Reachable u y := by
          simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hy1
          rcases hy1.1 with rfl | rfl | rfl
          · exact Reachable.refl _
          · exact Adj.reachable hua
          · exact Adj.reachable hub
        exact hT_comp x hx1.2 y hy1.2 (hrx.symm.trans hry)
      have hpart := Finset.card_filter_add_card_filter_not (s := S3) (p := fun x => x ∈ T)
      have hle := Finset.card_le_card hS3_sub_fib
      change S3_notT.card ≤ (W.filter (fun v => G.connectedComponentMk v = C)).card at hle
      dsimp only [S3_notT] at hle
      omega
    calc
      2 * RC.card = ∑ _ ∈ RC, 2 := by simp [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ C ∈ RC, (W.filter (fun v => G.connectedComponentMk v = C)).card :=
        Finset.sum_le_sum hfib
  have hpos : 1 ≤ RC.card := Finset.card_pos.mpr ⟨C0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
  omega

private theorem signNoMono_bichrom_except_T_of_all_deg2 : ∀ (n : ℕ) {V : Type} [Fintype V] [DecidableEq V],
    Fintype.card V ≤ n →
    ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v : V, G.degree v = 2) → (σ : V → Fin 2) → (T : Finset V) →
      (∀ v : V, ∃ r ∈ T, G.Reachable v r) →
      ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
        (∀ v : V, ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) ∧
        (∀ v : V, v ∉ T → ∃ y1 y2 : V, G.Adj v y1 ∧ G.Adj v y2 ∧ c s(v, y1) ≠ c s(v, y2)) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ hcard G _ _ _ _ _
    have h0 : Fintype.card V = 0 := Nat.le_zero.mp hcard
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    refine ⟨fun _ => 0, (isLinearColoringV_iff_degree G _).mpr fun i =>
      ⟨fun z => IsEmpty.elim ‹_› z, fun z => IsEmpty.elim ‹_› z⟩,
      fun v => IsEmpty.elim ‹_› v, fun v => IsEmpty.elim ‹_› v⟩
  | succ n ih =>
    intro V _ _ hcard G _ hall2 σ T hT
    classical
    by_cases hne : Nonempty V
    · obtain ⟨v0⟩ := hne
      let C : Set V := {x : V | G.Reachable v0 x}
      let CR : Set V := {x : V | ¬ G.Reachable v0 x}
      let VC := {x : V // x ∈ C}
      let VCR := {x : V // x ∈ CR}
      let GC := G.induce C
      let GCR := G.induce CR
      have hVCR_lt : Fintype.card VCR ≤ n := by
        have hv0C : v0 ∈ C := Reachable.refl v0
        have hlt := Fintype.card_subtype_lt (p := fun x : V => x ∈ CR) (x := v0) (fun h => h hv0C)
        change Fintype.card VCR < Fintype.card V at hlt
        omega
      have hGC_conn : ∀ x y : VC, GC.Reachable x y := fun x y => by
        have lift_to_v0 : ∀ (z : VC), GC.Reachable ⟨v0, Reachable.refl v0⟩ z := fun z => by
          obtain ⟨q⟩ := show G.Reachable v0 z.1 from z.2
          have hm : ∀ a b : VC, G.Adj a.1 b.1 → GC.Adj a b := fun a b h => h
          have hm' : ∀ a b : VC, GC.Adj a b → G.Adj a.1 b.1 := fun a b h => h
          obtain ⟨pC, _⟩ := exists_liftSubgraphWalk_p22 hm hm' q (Reachable.refl v0) z.2
            (fun t ht => (Reachable.refl v0).trans (Walk.reachable (q.takeUntil t ht)))
          exact ⟨pC⟩
        exact (lift_to_v0 x).symm.trans (lift_to_v0 y)
      have hGC_deg2 : ∀ z : VC, GC.degree z = 2 := fun z =>
        (degree_induce_eq_of_closed G C z fun y hy => z.2.trans (Adj.reachable hy)).trans (hall2 z.1)
      have hGCR_deg2 : ∀ z : VCR, GCR.degree z = 2 := fun z =>
        (degree_induce_eq_of_closed G CR z fun y hy hvy => z.2 (hvy.trans (Adj.reachable hy.symm))).trans (hall2 z.1)
      obtain ⟨r0, hr0_T, hr0_reach⟩ := hT v0
      let rC : VC := ⟨r0, hr0_reach⟩
      obtain ⟨cC, hcC, hsigC, hbiC⟩ :=
        signNoMono_all_bichrom_except_one_of_connected_deg2 GC hGC_conn hGC_deg2 rC (fun x => σ x.1)
      let TR : Finset VCR := Finset.univ.filter (fun z : VCR => z.1 ∈ T)
      have hTR : ∀ z : VCR, ∃ r' ∈ TR, GCR.Reachable z r' := fun z => by
        obtain ⟨rz, hrzT, hrz_reach⟩ := hT z.1
        have hrzCR : rz ∈ CR := fun h => z.2 (h.trans hrz_reach.symm)
        obtain ⟨qz⟩ := hrz_reach
        have hsupp : ∀ w ∈ qz.support, w ∈ CR := fun w hw =>
          fun hv0w => z.2 (hv0w.trans (Walk.reachable (qz.takeUntil w hw)).symm)
        obtain ⟨pR, _⟩ := exists_liftSubgraphWalk_p22 (H1 := G) (S := CR) (H2 := GCR)
          (fun _ _ h => h) (fun _ _ h => h) qz z.2 hrzCR hsupp
        exact ⟨⟨rz, hrzCR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrzT⟩, ⟨pR⟩⟩
      obtain ⟨cR, hcR, hsigR, hbiR⟩ := ih hVCR_lt GCR hGCR_deg2 (fun x => σ x.1) TR hTR
      obtain ⟨c, hc, hc_C, hc_R⟩ := glue_reachable_coloring_p22 G v0 cC hcC cR hcR
      refine ⟨c, hc, fun z hall => ?_, fun z hznT => ?_⟩
      · by_cases hz : G.Reachable v0 z
        · refine hsigC ⟨z, hz⟩ fun y hy => ?_
          rw [← hc_C ⟨z, hz⟩ y]; exact hall y.1 hy
        · refine hsigR ⟨z, hz⟩ fun y hy => ?_
          rw [← hc_R ⟨z, hz⟩ y]; exact hall y.1 hy
      · by_cases hz : G.Reachable v0 z
        · have hne_r : (⟨z, hz⟩ : VC) ≠ rC := fun h => by
            have hzr : z = r0 := congrArg Subtype.val h
            exact hznT (hzr ▸ hr0_T)
          obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbiC ⟨z, hz⟩ hne_r
          exact ⟨y1.1, y2.1, hy1, hy2, by rw [hc_C ⟨z, hz⟩ y1, hc_C ⟨z, hz⟩ y2]; exact hy12⟩
        · have hne_TR : (⟨z, hz⟩ : VCR) ∉ TR := fun h => hznT (Finset.mem_filter.mp h).2
          obtain ⟨y1, y2, hy1, hy2, hy12⟩ := hbiR ⟨z, hz⟩ hne_TR
          exact ⟨y1.1, y2.1, hy1, hy2, by rw [hc_R ⟨z, hz⟩ y1, hc_R ⟨z, hz⟩ y2]; exact hy12⟩
    · have : IsEmpty V := not_nonempty_iff.mp hne
      refine ⟨fun _ => 0, (isLinearColoringV_iff_degree G _).mpr fun i =>
        ⟨fun z => IsEmpty.elim ‹_› z, fun z => IsEmpty.elim ‹_› z⟩,
        fun v => IsEmpty.elim ‹_› v, fun v => IsEmpty.elim ‹_› v⟩

/-- Full `2`-regular base case for `SatisfiesSignMatching` on arbitrary `V` and arbitrary `IsV2Matching`. -/
theorem signMatching_of_all_deg2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hall2 : ∀ v : V, G.degree v = 2)
    (σ : V → Fin 2) (mate : V → Option V) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 V → Fin 2, SatisfiesSignMatching G σ mate c := by
  obtain ⟨T, hT_mate, _, hT_cov⟩ := exists_indep_transversal_matching G hall2 mate hmate
  obtain ⟨c, hc, hsign, hbi⟩ :=
    signNoMono_bichrom_except_T_of_all_deg2 (Fintype.card V) (le_refl _) G hall2 σ T hT_cov
  refine ⟨c, hc, fun z _ => hsign z, fun v w hvw ⟨hmv, hmw⟩ => ?_⟩
  have hvT : v ∈ T := by
    by_contra hvn
    exact not_mono_of_bichrom_p22 (hbi v hvn) (opp2 (σ v)) hmv
  have hwT : w ∈ T := by
    by_contra hwn
    exact not_mono_of_bichrom_p22 (hbi w hwn) (opp2 (σ w)) hmw
  exact hT_mate v hvT w hwT hvw

end AllDeg2SignMatchingBase

section MatchingCombinators

/-- Insert a symmetric disjoint pair `(a, b)` into any existing `IsV2Matching`. -/
private def addMatchPair {W : Type} [DecidableEq W]
    (m : W → Option W) (a b : W) : W → Option W := fun x =>
  if x = a then some b else if x = b then some a else m x

private lemma isV2Matching_addMatchPair {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {m : W → Option W} (hm : IsV2Matching H m)
    {a b : W} (hab : a ≠ b) (ha2 : H.degree a = 2) (hb2 : H.degree b = 2)
    (hma : m a = none) (hmb : m b = none) :
    IsV2Matching H (addMatchPair m a b) := by
  intro x y hxy
  dsimp only [addMatchPair] at hxy ⊢
  by_cases hxa : x = a
  · rw [if_pos hxa] at hxy
    rcases Option.some.inj hxy with rfl
    refine ⟨hxa ▸ hab, hxa ▸ ha2, hb2, ?_⟩
    rw [if_neg hab.symm, if_pos rfl, hxa]
  · rw [if_neg hxa] at hxy
    by_cases hxb : x = b
    · rw [if_pos hxb] at hxy
      rcases Option.some.inj hxy with rfl
      refine ⟨hxb ▸ hab.symm, hxb ▸ hb2, ha2, ?_⟩
      rw [if_pos rfl, hxb]
    · rw [if_neg hxb] at hxy
      have hinfo := hm x y hxy
      have hya : y ≠ a := fun h => by
        have hback := hinfo.2.2.2; rw [h, hma] at hback; cases hback
      have hyb : y ≠ b := fun h => by
        have hback := hinfo.2.2.2; rw [h, hmb] at hback; cases hback
      refine ⟨hinfo.1, hinfo.2.1, hinfo.2.2.1, ?_⟩
      rw [if_neg hya, if_neg hyb]
      exact hinfo.2.2.2

private def liftOptionV12 {V : Type} [DecidableEq V] (v1 v2 : V) (h12 : v1 ≠ v2)
    (y : Option V) : Option {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} :=
  match y with
  | none => none
  | some w =>
    if hw2 : w ≠ v2 then
      if hw1 : (⟨w, hw2⟩ : {y : V // y ≠ v2}) ≠ ⟨v1, h12⟩ then
        some ⟨⟨w, hw2⟩, hw1⟩
      else none
    else none

private lemma liftOptionV12_eq_some {V : Type} [DecidableEq V] {v1 v2 : V} {h12 : v1 ≠ v2}
    {m : V → Option V} {x y : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}}
    (h : liftOptionV12 v1 v2 h12 (m x.1.1) = some y) :
    m x.1.1 = some y.1.1 := by
  dsimp only [liftOptionV12] at h
  cases hm : m x.1.1 with
  | none => simp [hm] at h
  | some w =>
    rw [hm] at h
    dsimp only at h
    by_cases hw2 : w ≠ v2
    · rw [dif_pos hw2] at h
      by_cases hw1 : (⟨w, hw2⟩ : {y : V // y ≠ v2}) ≠ ⟨v1, h12⟩
      · rw [dif_pos hw1] at h
        rcases Option.some.inj h with rfl
        rfl
      · rw [dif_neg hw1] at h; cases h
    · rw [dif_neg hw2] at h; cases h

private lemma isV2Matching_liftOptionV12 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v1 v2 : V} {h12 : v1 ≠ v2}
    {mate : V → Option V} (hmate : IsV2Matching G mate)
    (hdeg_eq : ∀ x : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      G.degree x.1.1 = 2 →
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).degree x = 2) :
    IsV2Matching
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _))
      (fun x => liftOptionV12 v1 v2 h12 (mate x.1.1)) := by
  intro x y hxy
  have hmx := liftOptionV12_eq_some hxy
  have hinfo := hmate x.1.1 y.1.1 hmx
  refine ⟨fun h => hinfo.1 (congrArg (fun a => a.1.1) h),
    hdeg_eq x hinfo.2.1, hdeg_eq y hinfo.2.2.1, ?_⟩
  dsimp only [liftOptionV12]
  rw [hinfo.2.2.2]
  dsimp only
  have hx2 : x.1.1 ≠ v2 := x.1.2
  have hx1 : (⟨x.1.1, hx2⟩ : {y : V // y ≠ v2}) ≠ ⟨v1, h12⟩ := x.2
  rw [dif_pos hx2, dif_pos hx1]
  exact congrArg some (Subtype.ext (Subtype.ext rfl))

private def swapV12Equiv {V : Type} [DecidableEq V] {v1 v2 : V} (h12 : v1 ≠ v2) :
    {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} ≃ {x : {y : V // y ≠ v1} // x ≠ ⟨v2, h12.symm⟩} where
  toFun x := ⟨⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩, fun h => x.1.2 (congrArg Subtype.val h)⟩
  invFun y := ⟨⟨y.1.1, fun h => y.2 (Subtype.ext h)⟩, fun h => y.1.2 (congrArg Subtype.val h)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

end MatchingCombinators

section K3AndC4SignMatchingClosure

/-- Agreement-preserving `u`-mono `K_3` pendant helper making BOTH `v1` and `v2` bichromatic. -/
private theorem signNoMono_k3_pendant_mono_u_bichrom_both {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v1 v2 : V}
    (hu4 : G.degree u = 4) (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (hv12 : G.Adj v1 v2)
    (σ : V → Fin 2)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) c12)
    (b : Fin 2)
    (hb0 : (colorClassV ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) c12 b).degree
        ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ = 0)
    (hsign_rest : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩}, z.1.1 ≠ u →
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      c s(v1, u) ≠ c s(v1, v2) ∧ c s(v2, u) ≠ c s(v2, v1) ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) := by
  classical
  let h12 : v1 ≠ v2 := hv12.ne
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let V12 := {x : V1 // x ≠ v1_1}
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
  have honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = v2 := by
    obtain ⟨_, _, _, _, _, ho⟩ := exists_pair_of_degree_eq_two G hv1
    intro z hz
    rcases (ho u).mp huv1.symm with rfl | rfl <;> rcases (ho v2).mp hv12 with rfl | rfl
    · exact False.elim (huv2.ne rfl)
    · exact (ho z).mp hz
    · exact ((ho z).mp hz).symm
    · exact False.elim (huv2.ne rfl)
  have honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = v1 := by
    obtain ⟨_, _, _, _, _, ho⟩ := exists_pair_of_degree_eq_two G hv2
    intro z hz
    rcases (ho u).mp huv2.symm with rfl | rfl <;> rcases (ho v1).mp hv12.symm with rfl | rfl
    · exact False.elim (huv1.ne rfl)
    · exact (ho z).mp hz
    · exact ((ho z).mp hz).symm
    · exact False.elim (huv1.ne rfl)
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 := fun z hz => by
    rcases honly1 z.1 hz with h | h
    · exact Subtype.ext h
    · exact False.elim (z.2 h)
  have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
  have hdeg_v1 : G1.degree v1_1 = 1 := by
    have h1 : G1.degree v1_1 + 1 = G.degree v1 := by
      convert degree_induce_ne_add_one G hv12.symm using 2
    omega
  have hb0' : (colorClassV G12 c12 b).degree u12 = 0 := hb0
  let a := opp2 b
  let col1 : V1 → Fin 2 := fun _ => b
  let col2 : V → Fin 2 := fun z => if z = u then b else a
  let c1_ext := extendColoring v1_1 c12 col1
  let c := extendColoring v2 c1_ext col2
  have hc1 : IsLinearColoringV G1 c1_ext :=
    isLinearColoringV_extend_deg1 G1 hG1_vu hG1_only1 c12 hc12 b (hb0'.le.trans (Nat.zero_le 1))
  have hu_b : (colorClassV G1 c1_ext b).degree u1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hu1_v1
    change (colorClassV G1 c1_ext b).degree u1 =
      (colorClassV G12 c12 b).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = b then 1 else 0) at heq
    rw [if_pos ⟨hG1_vu, rfl⟩, hb0'] at heq; omega
  have hv1_a : (colorClassV G1 c1_ext a).degree v1_1 ≤ 1 := by
    have hpos_b : 1 ≤ (colorClassV G1 c1_ext b).degree v1_1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u1, (mem_neighborFinset _ v1_1 u1).mpr
        ((colorClassV_adj _ _ _ _ _).mpr ⟨hG1_vu, extendColoring_self_left v1_1 u1 c12 col1⟩)⟩
    have hs := colorClassV_degree_add G1 c1_ext v1_1 b
    change (colorClassV G1 c1_ext b).degree v1_1 + (colorClassV G1 c1_ext a).degree v1_1 = G1.degree v1_1 at hs
    omega
  have hc : IsLinearColoringV G c :=
    isLinearColoringV_extend_deg2_diff G huv1.ne huv2.symm hv12.symm honly2 c1_ext hc1 b a (opp2_ne b).symm hu_b hv1_a
  have hagree : ∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y) := fun x y => by
    dsimp only [c, c1_ext]
    rw [extendColoring_ne v2 x.1.1 y.1.1 _ col2 x.1.2 y.1.2]
    exact extendColoring_ne v1_1 x.1 y.1 c12 col1 x.2 y.2
  have hv1u : c s(v1, u) = b := by
    dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
    exact extendColoring_self_left v1_1 u1 c12 col1
  have hv1v2 : c s(v1, v2) = a := by
    dsimp only [c]; rw [Sym2.eq_swap]; exact (extendColoring_self_left v2 v1 c1_ext col2).trans (if_neg huv1.ne.symm)
  have hv2u : c s(v2, u) = b := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
  have hv2v1 : c s(v2, v1) = a := (extendColoring_self_left v2 v1 c1_ext col2).trans (if_neg huv1.ne.symm)
  have hbi1 : c s(v1, u) ≠ c s(v1, v2) := by rw [hv1u, hv1v2]; exact (opp2_ne b).symm
  have hbi2 : c s(v2, u) ≠ c s(v2, v1) := by rw [hv2u, hv2v1]; exact (opp2_ne b).symm
  refine ⟨c, hc, hagree, hbi1, hbi2, fun z hz hall => ?_⟩
  by_cases hz2 : z = v2
  · rw [hz2] at hall; exact hbi2 ((hall u huv2.symm).trans (hall v1 hv12.symm).symm)
  · by_cases hz1 : z = v1
    · rw [hz1] at hall; exact hbi1 ((hall u huv1.symm).trans (hall v2 hv12).symm)
    · have hzu : z ≠ u := fun h => by rw [h, hu4] at hz; omega
      let z12 : V12 := ⟨⟨z, hz2⟩, fun h => hz1 (congrArg Subtype.val h)⟩
      have hnot_zv1 : ¬ G1.Adj z12.1 v1_1 := fun hadj => by
        rcases honly1 z hadj.symm with h | h <;> [exact hzu h; exact hz2 h]
      have hd1 : G12.degree z12 = G1.degree z12.1 := degree_induce_ne_eq_of_not_adj G1 z12.2 hnot_zv1
      have hnot_zv2 : ¬ G.Adj z v2 := fun hadj => by
        rcases honly2 z hadj.symm with h | h <;> [exact hzu h; exact hz1 h]
      have hd0 : G1.degree z12.1 = G.degree z := degree_induce_ne_eq_of_not_adj G hz2 hnot_zv2
      have hdeg_z12 : G12.degree z12 = 2 := hd1.trans (hd0.trans hz)
      refine hsign_rest z12 hzu hdeg_z12 fun y hy => ?_
      rw [← hagree z12 y]
      exact hall y.1.1 hy

private lemma signNoMono_k3_pendant_bichrom_v2 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v1 v2 : V}
    (hu4 : G.degree u = 4) (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (hv12 : G.Adj v1 v2)
    (σ : V → Fin 2)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) c12)
    (hbichrom_u : ∃ y1 y2 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩},
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y1 ∧
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y2 ∧
      c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y1) ≠
        c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y2))
    (hsign_rest : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩}, z.1.1 ≠ u →
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      c s(v2, u) ≠ c s(v2, v1) ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) := by
  classical
  let G12 := (G.induce ({y : V | y ≠ v2} : Set V)).induce ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)
  let G21 := (G.induce ({y : V | y ≠ v1} : Set V)).induce ({x : {y : V | y ≠ v1} | x ≠ ⟨v2, hv12.symm.ne⟩} : Set _)
  let e := swapV12Equiv hv12.ne
  let c21 : Sym2 {x : {y : V // y ≠ v1} // x ≠ ⟨v2, hv12.symm.ne⟩} → Fin 2 := fun s => c12 (Sym2.map e.symm s)
  have hc21 : IsLinearColoringV G21 c21 :=
    isLinearColoringV_map_equiv_p19 e.symm G21 G12 (fun _ _ => Iff.rfl) c12 hc12
  obtain ⟨y1, y2, hy1, hy2, hyne⟩ := hbichrom_u
  have hbi21 : ∃ z1 z2, G21.Adj ⟨⟨u, huv1.ne⟩, fun h => huv2.ne (congrArg Subtype.val h)⟩ z1 ∧
      G21.Adj ⟨⟨u, huv1.ne⟩, fun h => huv2.ne (congrArg Subtype.val h)⟩ z2 ∧
      c21 s(⟨⟨u, huv1.ne⟩, fun h => huv2.ne (congrArg Subtype.val h)⟩, z1) ≠
        c21 s(⟨⟨u, huv1.ne⟩, fun h => huv2.ne (congrArg Subtype.val h)⟩, z2) := by
    refine ⟨e y1, e y2, hy1, hy2, ?_⟩
    simpa [c21, e, swapV12Equiv] using hyne
  have hrest21 : ∀ z, z.1.1 ≠ u → G21.degree z = 2 → ¬ (∀ y, G21.Adj z y → c21 s(z, y) = σ z.1.1) := by
    intro z hzu hz2 hall
    have hdeg12 : G12.degree (e.symm z) = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hz2, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => e w) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro w hw; rw [mem_neighborFinset] at hw ⊢; exact hw
      · intro w hw; rw [mem_neighborFinset] at hw
        exact ⟨e.symm w, (mem_neighborFinset _ _ _).mpr hw, by simp⟩
    refine hsign_rest (e.symm z) hzu hdeg12 fun y hy => ?_
    have h1 := hall (e y) hy
    simpa [c21, e, swapV12Equiv] using h1
  obtain ⟨c, hc, hagree21, hbi2, hsign⟩ :=
    signNoMono_k3_pendant_bichrom_v1 hu4 hv2 hv1 huv2 huv1 hv12.symm σ c21 hc21 hbi21 hrest21
  refine ⟨c, hc, fun x y => ?_, hbi2, hsign⟩
  have heq := hagree21 (e x) (e y)
  simpa [c21, e, swapV12Equiv] using heq

/-- Full `K_3` pendant closure for `SatisfiesSignMatching`. -/
theorem signMatching_k3_pendant_extend {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v1 v2 : V}
    (hu4 : G.degree u = 4) (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (hv12 : G.Adj v1 v2)
    (ih12 : ∀ (σ12 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩} → Fin 2)
        (mate12 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩} →
          Option {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩}),
        IsV2Matching
          ((G.induce ({y : V | y ≠ v2} : Set V)).induce
            ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) mate12 →
        ∃ c12, SatisfiesSignMatching
          ((G.induce ({y : V | y ≠ v2} : Set V)).induce
            ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) σ12 mate12 c12)
    (σ : V → Fin 2) (mate : V → Option V) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 V → Fin 2, SatisfiesSignMatching G σ mate c := by
  classical
  let h12 : v1 ≠ v2 := hv12.ne
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let V12 := {x : V1 // x ≠ v1_1}
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let u12 : V12 := ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩
  have honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = v2 := by
    obtain ⟨_, _, _, _, _, ho⟩ := exists_pair_of_degree_eq_two G hv1
    intro z hz
    rcases (ho u).mp huv1.symm with rfl | rfl <;> rcases (ho v2).mp hv12 with rfl | rfl
    · exact False.elim (huv2.ne rfl)
    · exact (ho z).mp hz
    · exact ((ho z).mp hz).symm
    · exact False.elim (huv2.ne rfl)
  have honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = v1 := by
    obtain ⟨_, _, _, _, _, ho⟩ := exists_pair_of_degree_eq_two G hv2
    intro z hz
    rcases (ho u).mp huv2.symm with rfl | rfl <;> rcases (ho v1).mp hv12.symm with rfl | rfl
    · exact False.elim (huv1.ne rfl)
    · exact (ho z).mp hz
    · exact ((ho z).mp hz).symm
    · exact False.elim (huv1.ne rfl)
  have hdeg12_eq : ∀ z : V12, G.degree z.1.1 = 2 → G12.degree z = 2 := fun z hz2 => by
    have hzu : z.1.1 ≠ u := fun h => by rw [h, hu4] at hz2; omega
    have hnot1 : ¬ G1.Adj z.1 v1_1 := fun hadj => by
      rcases honly1 z.1.1 hadj.symm with h | h <;> [exact hzu h; exact z.1.2 h]
    have hnot2 : ¬ G.Adj z.1.1 v2 := fun hadj => by
      rcases honly2 z.1.1 hadj.symm with h | h <;> [exact hzu h; exact z.2 (Subtype.ext h)]
    exact (degree_induce_ne_eq_of_not_adj G1 z.2 hnot1).trans
      ((degree_induce_ne_eq_of_not_adj G z.1.2 hnot2).trans hz2)
  let m_res : V12 → Option V12 := fun x => liftOptionV12 v1 v2 h12 (mate x.1.1)
  have hm_res : IsV2Matching G12 m_res := isV2Matching_liftOptionV12 hmate hdeg12_eq
  have hdeg_u12 : G12.degree u12 = 2 := by
    convert degree_induce2_eq_two G h12 huv1 huv2 hu4
  have hres_eq_none : ∀ (p w : V12), mate p.1.1 = some v1 ∨ mate p.1.1 = some v2 → m_res p = none := by
    intro p w h
    dsimp only [m_res, liftOptionV12]
    rcases h with hp | hp <;> rw [hp]
    · simp [v1_1]
    · simp
  have hnbm_res : ∀ (c12 : Sym2 V12 → Fin 2) (c : Sym2 V → Fin 2),
      (∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y)) →
      (∀ x y : V12, m_res x = some y →
        ¬ ((∀ z, G12.Adj x z → c12 s(x, z) = opp2 (σ x.1.1)) ∧
           (∀ z, G12.Adj y z → c12 s(y, z) = opp2 (σ y.1.1)))) →
      ∀ a b : V, a ≠ v1 → a ≠ v2 → b ≠ v1 → b ≠ v2 → mate a = some b →
        ¬ ((∀ y : V, G.Adj a y → c s(a, y) = opp2 (σ a)) ∧
           (∀ y : V, G.Adj b y → c s(b, y) = opp2 (σ b))) := by
    intro c12 c hagree hres a b ha1 ha2 hb1 hb2 hab ⟨hma, hmb⟩
    let a12 : V12 := ⟨⟨a, ha2⟩, fun h => ha1 (congrArg Subtype.val h)⟩
    let b12 : V12 := ⟨⟨b, hb2⟩, fun h => hb1 (congrArg Subtype.val h)⟩
    have hrm : m_res a12 = some b12 := by
      dsimp only [m_res, liftOptionV12, a12, b12]
      rw [hab]; dsimp only; rw [dif_pos hb2, dif_pos (fun h => hb1 (congrArg Subtype.val h))]
    refine hres a12 b12 hrm ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [← hagree a12 z]; exact hma z.1.1 hz
    · rw [← hagree b12 z]; exact hmb z.1.1 hz
  have hu_dich : ∀ (c12 : Sym2 V12 → Fin 2),
      (∃ b : Fin 2, (colorClassV G12 c12 b).degree u12 = 0) ∨
      (∃ y1 y2 : V12, G12.Adj u12 y1 ∧ G12.Adj u12 y2 ∧ c12 s(u12, y1) ≠ c12 s(u12, y2)) := by
    intro c12
    have hsum := sum_colorClass_degrees G12 c12 u12
    by_cases h0 : (colorClassV G12 c12 0).degree u12 = 0
    · exact Or.inl ⟨0, h0⟩
    · by_cases h1 : (colorClassV G12 c12 1).degree u12 = 0
      · exact Or.inl ⟨1, h1⟩
      · obtain ⟨y1, hy1⟩ := Finset.card_pos.mp
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < ((colorClassV G12 c12 0).neighborFinset u12).card)
        obtain ⟨y2, hy2⟩ := Finset.card_pos.mp
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < ((colorClassV G12 c12 1).neighborFinset u12).card)
        rw [mem_neighborFinset, colorClassV_adj] at hy1 hy2
        exact Or.inr ⟨y1, y2, hy1.1, hy2.1, fun h => (by decide : (0 : Fin 2) ≠ 1) (hy1.2.symm.trans (h.trans hy2.2))⟩
  by_cases hm1 : ∃ z1 : V, z1 ≠ v2 ∧ mate v1 = some z1
  · obtain ⟨z1, hz1_v2, hmv1⟩ := hm1
    have hz1_v1 : z1 ≠ v1 := (hmate v1 z1 hmv1).1.symm
    let z1_12 : V12 := ⟨⟨z1, hz1_v2⟩, fun h => hz1_v1 (congrArg Subtype.val h)⟩
    have hmz1_none : m_res z1_12 = none :=
      hres_eq_none z1_12 z1_12 (Or.inl (hmate v1 z1 hmv1).2.2.2)
    by_cases hm2 : ∃ z2 : V, z2 ≠ v1 ∧ mate v2 = some z2
    · obtain ⟨z2, hz2_v1, hmv2⟩ := hm2
      have hz2_v2 : z2 ≠ v2 := (hmate v2 z2 hmv2).1.symm
      have hz12 : z1 ≠ z2 := fun h => h12 (isV2Matching_inj hmate hmv1 (h ▸ hmv2))
      let z2_12 : V12 := ⟨⟨z2, hz2_v2⟩, fun h => hz2_v1 (congrArg Subtype.val h)⟩
      have hmz2_none : m_res z2_12 = none :=
        hres_eq_none z2_12 z2_12 (Or.inr (hmate v2 z2 hmv2).2.2.2)
      let mate12 := addMatchPair m_res z1_12 z2_12
      have hmate12 : IsV2Matching G12 mate12 :=
        isV2Matching_addMatchPair hm_res (fun h => hz12 (congrArg (fun a => a.1.1) h))
          (hdeg12_eq z1_12 (hmate v1 z1 hmv1).2.2.1) (hdeg12_eq z2_12 (hmate v2 z2 hmv2).2.2.1)
          hmz1_none hmz2_none
      obtain ⟨c12, hc12, hsign12, hnbm12⟩ := ih12 (fun x => σ x.1.1) mate12 hmate12
      have hsign_rest : ∀ z : V12, z.1.1 ≠ u → G12.degree z = 2 →
          ¬ (∀ y, G12.Adj z y → c12 s(z, y) = σ z.1.1) := fun z _ hz2 => hsign12 z hz2
      have hnbm_rest : ∀ x y : V12, m_res x = some y →
          ¬ ((∀ z, G12.Adj x z → c12 s(x, z) = opp2 (σ x.1.1)) ∧
             (∀ z, G12.Adj y z → c12 s(y, z) = opp2 (σ y.1.1))) := fun x y hres => by
        have hxz1 : x ≠ z1_12 := fun h => by rw [h, hmz1_none] at hres; cases hres
        have hxz2 : x ≠ z2_12 := fun h => by rw [h, hmz2_none] at hres; cases hres
        refine hnbm12 x y ?_
        dsimp only [mate12, addMatchPair]
        rw [if_neg hxz1, if_neg hxz2]; exact hres
      have hnbm_z12 : ¬ ((∀ y, G12.Adj z1_12 y → c12 s(z1_12, y) = opp2 (σ z1)) ∧
          (∀ y, G12.Adj z2_12 y → c12 s(z2_12, y) = opp2 (σ z2))) :=
        hnbm12 z1_12 z2_12 (by dsimp only [mate12, addMatchPair]; rw [if_pos rfl])
      rcases hu_dich c12 with ⟨b, hb0⟩ | hbi_u
      · obtain ⟨c, hc, hagree, hbi1, hbi2, hsign⟩ :=
          signNoMono_k3_pendant_mono_u_bichrom_both hu4 hv1 hv2 huv1 huv2 hv12 σ c12 hc12 b hb0 hsign_rest
        refine ⟨c, hc, hsign, fun a b' hab ⟨hma, hmb⟩ => ?_⟩
        by_cases ha1 : a = v1
        · rw [ha1] at hma; exact not_mono_of_bichrom_p22 ⟨u, v2, huv1.symm, hv12, hbi1⟩ (opp2 (σ v1)) hma
        · by_cases ha2 : a = v2
          · rw [ha2] at hma; exact not_mono_of_bichrom_p22 ⟨u, v1, huv2.symm, hv12.symm, hbi2⟩ (opp2 (σ v2)) hma
          · by_cases hb1 : b' = v1
            · rw [hb1] at hmb; exact not_mono_of_bichrom_p22 ⟨u, v2, huv1.symm, hv12, hbi1⟩ (opp2 (σ v1)) hmb
            · by_cases hb2 : b' = v2
              · rw [hb2] at hmb; exact not_mono_of_bichrom_p22 ⟨u, v1, huv2.symm, hv12.symm, hbi2⟩ (opp2 (σ v2)) hmb
              · exact hnbm_res c12 c hagree hnbm_rest a b' ha1 ha2 hb1 hb2 hab ⟨hma, hmb⟩
      · by_cases hz2_bad : ∀ y, G12.Adj z2_12 y → c12 s(z2_12, y) = opp2 (σ z2)
        · have hz1_ok : ¬ (∀ y, G12.Adj z1_12 y → c12 s(z1_12, y) = opp2 (σ z1)) :=
            fun h => hnbm_z12 ⟨h, hz2_bad⟩
          obtain ⟨c, hc, hagree, hbi2, hsign⟩ :=
            signNoMono_k3_pendant_bichrom_v2 hu4 hv1 hv2 huv1 huv2 hv12 σ c12 hc12 hbi_u hsign_rest
          refine ⟨c, hc, hsign, fun a b' hab ⟨hma, hmb⟩ => ?_⟩
          by_cases ha2 : a = v2
          · rw [ha2] at hma; exact not_mono_of_bichrom_p22 ⟨u, v1, huv2.symm, hv12.symm, hbi2⟩ (opp2 (σ v2)) hma
          · by_cases hb2 : b' = v2
            · rw [hb2] at hmb; exact not_mono_of_bichrom_p22 ⟨u, v1, huv2.symm, hv12.symm, hbi2⟩ (opp2 (σ v2)) hmb
            · by_cases ha1 : a = v1
              · rw [ha1] at hab
                have hb'_eq : b' = z1 := Option.some.inj (hab.symm.trans hmv1)
                rw [hb'_eq] at hmb
                exact hz1_ok fun y hy => (hagree z1_12 y).symm.trans (hmb y.1.1 hy)
              · by_cases hb1 : b' = v1
                · rw [hb1] at hab
                  have ha_eq : a = z1 := Option.some.inj ((hmate a v1 hab).2.2.2.symm.trans hmv1)
                  rw [ha_eq] at hma
                  exact hz1_ok fun y hy => (hagree z1_12 y).symm.trans (hma y.1.1 hy)
                · exact hnbm_res c12 c hagree hnbm_rest a b' ha1 ha2 hb1 hb2 hab ⟨hma, hmb⟩
        · obtain ⟨c, hc, hagree, hbi1, hsign⟩ :=
            signNoMono_k3_pendant_bichrom_v1 hu4 hv1 hv2 huv1 huv2 hv12 σ c12 hc12 hbi_u hsign_rest
          refine ⟨c, hc, hsign, fun a b' hab ⟨hma, hmb⟩ => ?_⟩
          by_cases ha1 : a = v1
          · rw [ha1] at hma; exact not_mono_of_bichrom_p22 ⟨u, v2, huv1.symm, hv12, hbi1⟩ (opp2 (σ v1)) hma
          · by_cases hb1 : b' = v1
            · rw [hb1] at hmb; exact not_mono_of_bichrom_p22 ⟨u, v2, huv1.symm, hv12, hbi1⟩ (opp2 (σ v1)) hmb
            · by_cases ha2 : a = v2
              · rw [ha2] at hab
                have hb'_eq : b' = z2 := Option.some.inj (hab.symm.trans hmv2)
                rw [hb'_eq] at hmb
                exact hz2_bad fun y hy => (hagree z2_12 y).symm.trans (hmb y.1.1 hy)
              · by_cases hb2 : b' = v2
                · rw [hb2] at hab
                  have ha_eq : a = z2 := Option.some.inj ((hmate a v2 hab).2.2.2.symm.trans hmv2)
                  rw [ha_eq] at hma
                  exact hz2_bad fun y hy => (hagree z2_12 y).symm.trans (hma y.1.1 hy)
                · exact hnbm_res c12 c hagree hnbm_rest a b' ha1 ha2 hb1 hb2 hab ⟨hma, hmb⟩
    · obtain ⟨c12, hc12, hsign12, hnbm12⟩ := ih12 (fun x => σ x.1.1) m_res hm_res
      have hsign_rest : ∀ z : V12, z.1.1 ≠ u → G12.degree z = 2 →
          ¬ (∀ y, G12.Adj z y → c12 s(z, y) = σ z.1.1) := fun z _ hz2 => hsign12 z hz2
      have hno_v2_ext : ∀ z : V, mate v2 = some z → z = v1 := fun z h => by
        by_contra hzv1; exact hm2 ⟨z, hzv1, h⟩
      rcases hu_dich c12 with ⟨b, hb0⟩ | hbi_u
      · obtain ⟨c, hc, hagree, hbi1, hbi2, hsign⟩ :=
          signNoMono_k3_pendant_mono_u_bichrom_both hu4 hv1 hv2 huv1 huv2 hv12 σ c12 hc12 b hb0 hsign_rest
        refine ⟨c, hc, hsign, fun a b' hab ⟨hma, hmb⟩ => ?_⟩
        by_cases ha1 : a = v1
        · rw [ha1] at hma; exact not_mono_of_bichrom_p22 ⟨u, v2, huv1.symm, hv12, hbi1⟩ (opp2 (σ v1)) hma
        · by_cases ha2 : a = v2
          · rw [ha2] at hma; exact not_mono_of_bichrom_p22 ⟨u, v1, huv2.symm, hv12.symm, hbi2⟩ (opp2 (σ v2)) hma
          · by_cases hb1 : b' = v1
            · rw [hb1] at hmb; exact not_mono_of_bichrom_p22 ⟨u, v2, huv1.symm, hv12, hbi1⟩ (opp2 (σ v1)) hmb
            · by_cases hb2 : b' = v2
              · rw [hb2] at hmb; exact not_mono_of_bichrom_p22 ⟨u, v1, huv2.symm, hv12.symm, hbi2⟩ (opp2 (σ v2)) hmb
              · exact hnbm_res c12 c hagree hnbm12 a b' ha1 ha2 hb1 hb2 hab ⟨hma, hmb⟩
      · obtain ⟨c, hc, hagree, hbi1, hsign⟩ :=
          signNoMono_k3_pendant_bichrom_v1 hu4 hv1 hv2 huv1 huv2 hv12 σ c12 hc12 hbi_u hsign_rest
        refine ⟨c, hc, hsign, fun a b' hab ⟨hma, hmb⟩ => ?_⟩
        by_cases ha1 : a = v1
        · rw [ha1] at hma; exact not_mono_of_bichrom_p22 ⟨u, v2, huv1.symm, hv12, hbi1⟩ (opp2 (σ v1)) hma
        · by_cases hb1 : b' = v1
          · rw [hb1] at hmb; exact not_mono_of_bichrom_p22 ⟨u, v2, huv1.symm, hv12, hbi1⟩ (opp2 (σ v1)) hmb
          · by_cases ha2 : a = v2
            · rw [ha2] at hab; exact hb1 (hno_v2_ext b' hab)
            · by_cases hb2 : b' = v2
              · rw [hb2] at hab; exact ha1 (hno_v2_ext a (hmate a v2 hab).2.2.2)
              · exact hnbm_res c12 c hagree hnbm12 a b' ha1 ha2 hb1 hb2 hab ⟨hma, hmb⟩
  · obtain ⟨c12, hc12, hsign12, hnbm12⟩ := ih12 (fun x => σ x.1.1) m_res hm_res
    have hsign_rest : ∀ z : V12, z.1.1 ≠ u → G12.degree z = 2 →
        ¬ (∀ y, G12.Adj z y → c12 s(z, y) = σ z.1.1) := fun z _ hz2 => hsign12 z hz2
    have hno_v1_ext : ∀ z : V, mate v1 = some z → z = v2 := fun z h => by
      by_contra hzv2; exact hm1 ⟨z, hzv2, h⟩
    rcases hu_dich c12 with ⟨b, hb0⟩ | hbi_u
    · obtain ⟨c, hc, hagree, hbi1, hbi2, hsign⟩ :=
        signNoMono_k3_pendant_mono_u_bichrom_both hu4 hv1 hv2 huv1 huv2 hv12 σ c12 hc12 b hb0 hsign_rest
      refine ⟨c, hc, hsign, fun a b' hab ⟨hma, hmb⟩ => ?_⟩
      by_cases ha1 : a = v1
      · rw [ha1] at hma; exact not_mono_of_bichrom_p22 ⟨u, v2, huv1.symm, hv12, hbi1⟩ (opp2 (σ v1)) hma
      · by_cases ha2 : a = v2
        · rw [ha2] at hma; exact not_mono_of_bichrom_p22 ⟨u, v1, huv2.symm, hv12.symm, hbi2⟩ (opp2 (σ v2)) hma
        · by_cases hb1 : b' = v1
          · rw [hb1] at hmb; exact not_mono_of_bichrom_p22 ⟨u, v2, huv1.symm, hv12, hbi1⟩ (opp2 (σ v1)) hmb
          · by_cases hb2 : b' = v2
            · rw [hb2] at hmb; exact not_mono_of_bichrom_p22 ⟨u, v1, huv2.symm, hv12.symm, hbi2⟩ (opp2 (σ v2)) hmb
            · exact hnbm_res c12 c hagree hnbm12 a b' ha1 ha2 hb1 hb2 hab ⟨hma, hmb⟩
    · obtain ⟨c, hc, hagree, hbi2, hsign⟩ :=
        signNoMono_k3_pendant_bichrom_v2 hu4 hv1 hv2 huv1 huv2 hv12 σ c12 hc12 hbi_u hsign_rest
      refine ⟨c, hc, hsign, fun a b' hab ⟨hma, hmb⟩ => ?_⟩
      by_cases ha2 : a = v2
      · rw [ha2] at hma; exact not_mono_of_bichrom_p22 ⟨u, v1, huv2.symm, hv12.symm, hbi2⟩ (opp2 (σ v2)) hma
      · by_cases hb2 : b' = v2
        · rw [hb2] at hmb; exact not_mono_of_bichrom_p22 ⟨u, v1, huv2.symm, hv12.symm, hbi2⟩ (opp2 (σ v2)) hmb
        · by_cases ha1 : a = v1
          · rw [ha1] at hab; exact hb2 (hno_v1_ext b' hab)
          · by_cases hb1 : b' = v1
            · rw [hb1] at hab; exact ha2 (hno_v1_ext a (hmate a v1 hab).2.2.2)
            · exact hnbm_res c12 c hagree hnbm12 a b' ha1 ha2 hb1 hb2 hab ⟨hma, hmb⟩

/-- Agreement-preserving `u`-mono `C_4` pendant helper making BOTH `v1` and `v2` bichromatic. -/
private theorem signNoMono_c4_pendant_mono_u_bichrom_v12 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v1 v2 : V}
    (hu4 : G.degree u = 4) (hw2 : G.degree w = 2)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (σ : V → Fin 2)
    (c123 : Sym2 {z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
      z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} → Fin 2)
    (hc123 : IsLinearColoringV
      (((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)) c123)
    (hu_mono : ∀ y,
      (((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).Adj
          ⟨⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, fun h => huw (congrArg (fun a => a.1.1) h)⟩ y →
      c123 s(⟨⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, fun h => huw (congrArg (fun a => a.1.1) h)⟩, y) = opp2 (σ w))
    (hsign_rest : ∀ z : {z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
      z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩},
      z.1.1.1 ≠ u →
      (((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, (((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
        ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} | z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)).Adj z y →
        c123 s(z, y) = σ z.1.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
        z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩}, c s(x.1.1.1, y.1.1.1) = c123 s(x, y)) ∧
      c s(v1, u) ≠ c s(v1, w) ∧ c s(v2, u) ≠ c s(v2, w) ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) := by
  classical
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let V12 := {x : V1 // x ≠ v1_1}
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  let V123 := {z : V12 // z ≠ w12}
  let G123 := G12.induce ({z : V12 | z ≠ w12} : Set V12)
  let u123 : V123 := ⟨u12, fun h => huw (congrArg (fun x : V12 => x.1.1) h)⟩
  have huw1 : u1 ≠ w1 := fun h => huw (congrArg Subtype.val h)
  have huw12 : u12 ≠ w12 := fun h => huw (congrArg (fun x : V12 => x.1.1) h)
  have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
  have hw1_v1 : w1 ≠ v1_1 := fun h => hwv1.ne (congrArg Subtype.val h)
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
  have honlyw : ∀ z, G.Adj w z → z = v1 ∨ z = v2 := by
    obtain ⟨_, _, _, _, _, ho⟩ := exists_pair_of_degree_eq_two G hw2
    intro z hz
    rcases (ho v1).mp hwv1 with rfl | rfl <;> rcases (ho v2).mp hwv2 with rfl | rfl
    · exact False.elim (h12 rfl)
    · exact (ho z).mp hz
    · exact ((ho z).mp hz).symm
    · exact False.elim (h12 rfl)
  have hdeg_w12 : G12.degree w12 = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy; rw [mem_neighborFinset] at hy
    rcases honlyw y.1.1 hy with h | h
    · exact y.2 (Subtype.ext h)
    · exact y.1.2 h
  have hnot_adj_uw : ¬ G12.Adj u12 w12 := fun h => by
    rcases honlyw u h.symm with rfl | rfl <;> [exact huv1.ne rfl; exact huv2.ne rfl]
  let c12 := extendColoring w12 c123 (fun _ => 0)
  have hc12 : IsLinearColoringV G12 c12 := isLinearColoringV_extend_deg0 G12 hdeg_w12 c123 hc123
  have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
  have hG1_vw : G1.Adj v1_1 w1 := hwv1.symm
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 ∨ z = w1 := fun z hz => by
    rcases honly1 z.1 hz with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
  have h_w12_zero : ∀ i : Fin 2, (colorClassV G12 c12 i).degree w12 = 0 := fun i => by
    have := degree_le_of_le (colorClassV_le G12 c12 i) w12; omega
  have h_u12_eq : ∀ i : Fin 2, (colorClassV G12 c12 i).degree u12 = (colorClassV G123 c123 i).degree u123 := fun i => by
    have heq := degree_colorClassV_extendColoring_ne G12 w12 c123 (fun _ => 0) i huw12
    change (colorClassV G12 c12 i).degree u12 =
      (colorClassV G123 c123 i).degree u123 + (if G12.Adj w12 u12 ∧ (0 : Fin 2) = i then 1 else 0) at heq
    rw [if_neg (fun h => hnot_adj_uw h.1.symm), Nat.add_zero] at heq
    exact heq
  let b := σ w
  let a := opp2 b
  have hba : b ≠ a := (opp2_ne b).symm
  have hb0 : (colorClassV G123 c123 b).degree u123 = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_neighborFinset, colorClassV_adj] at hy
    exact hba (hy.2.symm.trans (hu_mono y hy.1))
  let col1 : V1 → Fin 2 := fun z => if z = u1 then b else a
  let col2 : V → Fin 2 := fun z => if z = u then b else a
  let c1_ext := extendColoring v1_1 c12 col1
  let c := extendColoring v2 c1_ext col2
  have hc1 : IsLinearColoringV G1 c1_ext :=
    isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 b a hba
      (by change (colorClassV G12 c12 b).degree u12 ≤ 1; rw [h_u12_eq b]; exact hb0.le.trans (Nat.zero_le 1))
      (by change (colorClassV G12 c12 a).degree w12 ≤ 1; rw [h_w12_zero a]; exact Nat.zero_le 1)
  have hu_b : (colorClassV G1 c1_ext b).degree u1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hu1_v1
    change (colorClassV G1 c1_ext b).degree u1 =
      (colorClassV G12 c12 b).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = b then 1 else 0) at heq
    rw [h_u12_eq b, if_pos ⟨hG1_vu, if_pos rfl⟩, hb0] at heq; omega
  have hw_a : (colorClassV G1 c1_ext a).degree w1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hw1_v1
    change (colorClassV G1 c1_ext a).degree w1 =
      (colorClassV G12 c12 a).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = a then 1 else 0) at heq
    rw [h_w12_zero a, if_pos ⟨hG1_vw, if_neg huw1.symm⟩] at heq; omega
  have hc : IsLinearColoringV G c :=
    isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 b a hba hu_b hw_a
  have hagree : ∀ x y : V123, c s(x.1.1.1, y.1.1.1) = c123 s(x, y) := fun x y => by
    dsimp only [c, c1_ext, c12]
    rw [extendColoring_ne v2 x.1.1.1 y.1.1.1 _ col2 x.1.1.2 y.1.1.2]
    rw [extendColoring_ne v1_1 x.1.1 y.1.1 _ col1 x.1.2 y.1.2]
    exact extendColoring_ne w12 x.1 y.1 c123 (fun _ => 0) x.2 y.2
  have hv1u : c s(v1, u) = b := by
    dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
    exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
  have hv1w : c s(v1, w) = a := by
    dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
    exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
  have hv2u : c s(v2, u) = b := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
  have hv2w : c s(v2, w) = a := (extendColoring_self_left v2 w c1_ext col2).trans (if_neg huw.symm)
  have hbi1 : c s(v1, u) ≠ c s(v1, w) := by rw [hv1u, hv1w]; exact hba
  have hbi2 : c s(v2, u) ≠ c s(v2, w) := by rw [hv2u, hv2w]; exact hba
  refine ⟨c, hc, hagree, hbi1, hbi2, fun z hz hall => ?_⟩
  by_cases hz2 : z = v2
  · rw [hz2] at hall; exact hbi2 ((hall u huv2.symm).trans (hall w hwv2.symm).symm)
  · by_cases hz1 : z = v1
    · rw [hz1] at hall; exact hbi1 ((hall u huv1.symm).trans (hall w hwv1.symm).symm)
    · by_cases hzw : z = w
      · rw [hzw] at hall
        have h1 := hall v1 hwv1
        rw [Sym2.eq_swap, hv1w] at h1
        exact hba.symm h1
      · have hzu : z ≠ u := fun h => by rw [h, hu4] at hz; omega
        let z123 : V123 := ⟨⟨⟨z, hz2⟩, fun h => hz1 (congrArg Subtype.val h)⟩,
          fun h => hzw (congrArg (fun x : V12 => x.1.1) h)⟩
        have hnot_zw : ¬ G12.Adj z123.1 w12 := fun hadj => by
          rcases honlyw z hadj.symm with h | h <;> [exact hz1 h; exact hz2 h]
        have hd2 : G123.degree z123 = G12.degree z123.1 := degree_induce_ne_eq_of_not_adj G12 z123.2 hnot_zw
        have hnot_zv1 : ¬ G1.Adj z123.1.1 v1_1 := fun hadj => by
          rcases honly1 z hadj.symm with h | h <;> [exact hzu h; exact hzw h]
        have hd1 : G12.degree z123.1 = G1.degree z123.1.1 := degree_induce_ne_eq_of_not_adj G1 z123.1.2 hnot_zv1
        have hnot_zv2 : ¬ G.Adj z v2 := fun hadj => by
          rcases honly2 z hadj.symm with h | h <;> [exact hzu h; exact hzw h]
        have hd0 : G1.degree z123.1.1 = G.degree z := degree_induce_ne_eq_of_not_adj G hz2 hnot_zv2
        have hdeg_z123 : G123.degree z123 = 2 := hd2.trans (hd1.trans (hd0.trans hz))
        refine hsign_rest z123 hzu hdeg_z123 fun y hy => ?_
        rw [← hagree z123 y]
        exact hall y.1.1.1 hy

private def liftOptionV123 {V : Type} [DecidableEq V] {v1 v2 w : V}
    (h12 : v1 ≠ v2) (hwv1 : w ≠ v1) (hwv2 : w ≠ v2)
    (y : Option V) :
    Option {z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
      z ≠ ⟨⟨w, hwv2⟩, fun h => hwv1 (congrArg Subtype.val h)⟩} :=
  match y with
  | none => none
  | some q =>
    if hq2 : q ≠ v2 then
      if hq1 : (⟨q, hq2⟩ : {y : V // y ≠ v2}) ≠ ⟨v1, h12⟩ then
        if hqw : (⟨⟨q, hq2⟩, hq1⟩ : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}) ≠
            ⟨⟨w, hwv2⟩, fun h => hwv1 (congrArg Subtype.val h)⟩ then
          some ⟨⟨⟨q, hq2⟩, hq1⟩, hqw⟩
        else none
      else none
    else none

private lemma liftOptionV123_eq_some {V : Type} [DecidableEq V] {v1 v2 w : V}
    {h12 : v1 ≠ v2} {hwv1 : w ≠ v1} {hwv2 : w ≠ v2}
    {m : V → Option V}
    {x y : {z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
      z ≠ ⟨⟨w, hwv2⟩, fun h => hwv1 (congrArg Subtype.val h)⟩}}
    (h : liftOptionV123 h12 hwv1 hwv2 (m x.1.1.1) = some y) :
    m x.1.1.1 = some y.1.1.1 := by
  dsimp only [liftOptionV123] at h
  cases hm : m x.1.1.1 with
  | none => simp [hm] at h
  | some q =>
    rw [hm] at h
    dsimp only at h
    by_cases hq2 : q ≠ v2
    · rw [dif_pos hq2] at h
      by_cases hq1 : (⟨q, hq2⟩ : {y : V // y ≠ v2}) ≠ ⟨v1, h12⟩
      · rw [dif_pos hq1] at h
        by_cases hqw : (⟨⟨q, hq2⟩, hq1⟩ : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}) ≠
            ⟨⟨w, hwv2⟩, fun h => hwv1 (congrArg Subtype.val h)⟩
        · rw [dif_pos hqw] at h
          rcases Option.some.inj h with rfl
          rfl
        · rw [dif_neg hqw] at h; cases h
      · rw [dif_neg hq1] at h; cases h
    · rw [dif_neg hq2] at h; cases h

/-- Full `C_4` pendant closure for `SatisfiesSignMatching`. -/
theorem signMatching_c4_pendant_extend {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v1 v2 : V}
    (hu4 : G.degree u = 4) (hw2 : G.degree w = 2)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (ih123 : ∀ (σ123 : {z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
        z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} → Fin 2)
        (mate123 : {z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
          z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} →
          Option {z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} //
            z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩}),
        IsV2Matching
          (((G.induce ({y : V | y ≠ v2} : Set V)).induce
            ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
            ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} |
              z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)) mate123 →
        ∃ c123, SatisfiesSignMatching
          (((G.induce ({y : V | y ≠ v2} : Set V)).induce
            ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).induce
            ({z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} |
              z ≠ ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩} : Set _)) σ123 mate123 c123)
    (σ : V → Fin 2) (mate : V → Option V) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 V → Fin 2, SatisfiesSignMatching G σ mate c := by
  classical
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let V12 := {x : V1 // x ≠ v1_1}
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨w1, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  let V123 := {z : V12 // z ≠ w12}
  let G123 := G12.induce ({z : V12 | z ≠ w12} : Set V12)
  let u123 : V123 := ⟨u12, fun h => huw (congrArg (fun a : V12 => a.1.1) h)⟩
  have huw12 : u12 ≠ w12 := fun h => huw (congrArg (fun a : V12 => a.1.1) h)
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
  have honlyw : ∀ z, G.Adj w z → z = v1 ∨ z = v2 := by
    obtain ⟨_, _, _, _, _, ho⟩ := exists_pair_of_degree_eq_two G hw2
    intro z hz
    rcases (ho v1).mp hwv1 with rfl | rfl <;> rcases (ho v2).mp hwv2 with rfl | rfl
    · exact False.elim (h12 rfl)
    · exact (ho z).mp hz
    · exact ((ho z).mp hz).symm
    · exact False.elim (h12 rfl)
  have hnot_adj_uw : ¬ G12.Adj u12 w12 := fun h => by
    rcases honlyw u h.symm with rfl | rfl <;> [exact huv1.ne rfl; exact huv2.ne rfl]
  have hdeg_u12 : G12.degree u12 = 2 := by
    convert degree_induce2_eq_two G h12 huv1 huv2 hu4
  have hdeg_u123 : G123.degree u123 = 2 :=
    (degree_induce_ne_eq_of_not_adj G12 huw12 hnot_adj_uw).trans hdeg_u12
  have hdeg123_eq : ∀ z : V123, z.1.1.1 ≠ u → G.degree z.1.1.1 = 2 → G123.degree z = 2 := fun z hzu hz2 => by
    have hnot2 : ¬ G12.Adj z.1 w12 := fun hadj => by
      rcases honlyw z.1.1.1 hadj.symm with h | h <;> [exact z.1.2 (Subtype.ext h); exact z.1.1.2 h]
    have hnot1 : ¬ G1.Adj z.1.1 v1_1 := fun hadj => by
      rcases honly1 z.1.1.1 hadj.symm with h | h <;> [exact hzu h; exact z.2 (Subtype.ext (Subtype.ext h))]
    have hnot0 : ¬ G.Adj z.1.1.1 v2 := fun hadj => by
      rcases honly2 z.1.1.1 hadj.symm with h | h <;> [exact hzu h; exact z.2 (Subtype.ext (Subtype.ext h))]
    exact ((degree_induce_ne_eq_of_not_adj G12 z.2 hnot2).trans
      ((degree_induce_ne_eq_of_not_adj G1 z.1.2 hnot1).trans
        (degree_induce_ne_eq_of_not_adj G z.1.1.2 hnot0))).trans hz2
  let m_res3 : V123 → Option V123 := fun x => liftOptionV123 h12 hwv1.ne hwv2.ne (mate x.1.1.1)
  have hm_res3 : IsV2Matching G123 m_res3 := by
    intro x y hxy
    have hmx := liftOptionV123_eq_some hxy
    have hinfo := hmate x.1.1.1 y.1.1.1 hmx
    have hxu : x.1.1.1 ≠ u := fun h => by rw [h, hu4] at hinfo; omega
    have hyu : y.1.1.1 ≠ u := fun h => by rw [h, hu4] at hinfo; omega
    refine ⟨fun h => hinfo.1 (congrArg (fun a => a.1.1.1) h),
      hdeg123_eq x hxu hinfo.2.1, hdeg123_eq y hyu hinfo.2.2.1, ?_⟩
    dsimp only [m_res3, liftOptionV123]
    rw [hinfo.2.2.2]
    dsimp only
    have hx2 : x.1.1.1 ≠ v2 := x.1.1.2
    have hx1 : (⟨x.1.1.1, hx2⟩ : {y : V // y ≠ v2}) ≠ ⟨v1, h12⟩ := x.1.2
    have hxw : (⟨⟨x.1.1.1, hx2⟩, hx1⟩ : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}) ≠
        ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ := x.2
    rw [dif_pos hx2, dif_pos hx1, dif_pos hxw]
    exact congrArg some (Subtype.ext (Subtype.ext (Subtype.ext rfl)))
  let σ123 : V123 → Fin 2 := fun x => if x.1.1.1 = u then σ w else σ x.1.1.1
  have hu_case : ∀ (c123 : Sym2 V123 → Fin 2),
      (∃ y1 y2 : V123, G123.Adj u123 y1 ∧ G123.Adj u123 y2 ∧ c123 s(u123, y1) ≠ c123 s(u123, y2)) ∨
      (∃ a : Fin 2, ∀ y : V123, G123.Adj u123 y → c123 s(u123, y) = a) := by
    intro c123
    have hs := sum_colorClass_degrees G123 c123 u123
    by_cases h0 : (colorClassV G123 c123 0).degree u123 = 0
    · refine Or.inr ⟨1, fun y hy => ?_⟩
      by_contra hne
      have hc0 : c123 s(u123, y) = 0 := (fin2_ne_iff_eq_opp2).mp hne
      have hpos : 1 ≤ (colorClassV G123 c123 0).degree u123 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy, hc0⟩)⟩
      omega
    · by_cases h1 : (colorClassV G123 c123 1).degree u123 = 0
      · refine Or.inr ⟨0, fun y hy => ?_⟩
        by_contra hne
        have hc1 : c123 s(u123, y) = 1 := (fin2_ne_iff_eq_opp2).mp hne
        have hpos : 1 ≤ (colorClassV G123 c123 1).degree u123 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy, hc1⟩)⟩
        omega
      · obtain ⟨y1, hy1⟩ := Finset.card_pos.mp
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < ((colorClassV G123 c123 0).neighborFinset u123).card)
        obtain ⟨y2, hy2⟩ := Finset.card_pos.mp
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 0 < ((colorClassV G123 c123 1).neighborFinset u123).card)
        rw [mem_neighborFinset, colorClassV_adj] at hy1 hy2
        exact Or.inl ⟨y1, y2, hy1.1, hy2.1, fun h => (by decide : (0 : Fin 2) ≠ 1) (hy1.2.symm.trans (h.trans hy2.2))⟩
  have hnbm_of_res3 : ∀ (c123 : Sym2 V123 → Fin 2) (c : Sym2 V → Fin 2),
      (∀ x y : V123, c s(x.1.1.1, y.1.1.1) = c123 s(x, y)) →
      (∀ x y : V123, m_res3 x = some y →
        ¬ ((∀ z, G123.Adj x z → c123 s(x, z) = opp2 (σ123 x)) ∧
           (∀ z, G123.Adj y z → c123 s(y, z) = opp2 (σ123 y)))) →
      ∀ a b : V, a ≠ v1 → a ≠ v2 → a ≠ w → b ≠ v1 → b ≠ v2 → b ≠ w → mate a = some b →
        ¬ ((∀ y : V, G.Adj a y → c s(a, y) = opp2 (σ a)) ∧
           (∀ y : V, G.Adj b y → c s(b, y) = opp2 (σ b))) := by
    intro c123 c hagree hres a b ha1 ha2 haw hb1 hb2 hbw hab ⟨hma, hmb⟩
    let a123 : V123 := ⟨⟨⟨a, ha2⟩, fun h => ha1 (congrArg Subtype.val h)⟩,
      fun h => haw (congrArg (fun t : V12 => t.1.1) h)⟩
    let b123 : V123 := ⟨⟨⟨b, hb2⟩, fun h => hb1 (congrArg Subtype.val h)⟩,
      fun h => hbw (congrArg (fun t : V12 => t.1.1) h)⟩
    have hau : a ≠ u := fun h => by have hd := (hmate a b hab).2.1; rw [h, hu4] at hd; omega
    have hbu : b ≠ u := fun h => by have hd := (hmate a b hab).2.2.1; rw [h, hu4] at hd; omega
    have hrm : m_res3 a123 = some b123 := by
      dsimp only [m_res3, liftOptionV123, a123, b123]
      rw [hab]; dsimp only; rw [dif_pos hb2, dif_pos (fun h => hb1 (congrArg Subtype.val h)),
        dif_pos (fun h => hbw (congrArg (fun t : V12 => t.1.1) h))]
    refine hres a123 b123 hrm ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rw [← hagree a123 z]; change _ = opp2 (if a = u then σ w else σ a); rw [if_neg hau]; exact hma z.1.1.1 hz
    · rw [← hagree b123 z]; change _ = opp2 (if b = u then σ w else σ b); rw [if_neg hbu]; exact hmb z.1.1.1 hz
  have hm_u123_none : m_res3 u123 = none := by
    dsimp only [m_res3, liftOptionV123, u123]
    cases hm : mate u with
    | none => simp
    | some z => exfalso; have hd := (hmate u z hm).2.1; rw [hu4] at hd; omega
  by_cases hmw : ∃ zw : V, zw ≠ v1 ∧ zw ≠ v2 ∧ mate w = some zw
  · obtain ⟨zw, hzw1, hzw2, hmw_eq⟩ := hmw
    have hzw_w : zw ≠ w := (hmate w zw hmw_eq).1.symm
    have hzw_u : zw ≠ u := fun h => by have hd := (hmate w zw hmw_eq).2.2.1; rw [h, hu4] at hd; omega
    let zw123 : V123 := ⟨⟨⟨zw, hzw2⟩, fun h => hzw1 (congrArg Subtype.val h)⟩,
      fun h => hzw_w (congrArg (fun t : V12 => t.1.1) h)⟩
    have hm_zw_none : m_res3 zw123 = none := by
      dsimp only [m_res3, liftOptionV123, zw123]
      rw [(hmate w zw hmw_eq).2.2.2]
      dsimp only
      rw [dif_pos hwv2.ne, dif_pos (fun h => hwv1.ne (congrArg Subtype.val h)), dif_neg (by simp)]
    let mate123 := addMatchPair m_res3 u123 zw123
    have hmate123 : IsV2Matching G123 mate123 :=
      isV2Matching_addMatchPair hm_res3 (fun h => hzw_u (congrArg (fun a => a.1.1.1) h).symm)
        hdeg_u123 (hdeg123_eq zw123 hzw_u (hmate w zw hmw_eq).2.2.1) hm_u123_none hm_zw_none
    obtain ⟨c123, hc123, hsign123, hnbm123⟩ := ih123 σ123 mate123 hmate123
    have hsign_rest : ∀ z : V123, z.1.1.1 ≠ u → G123.degree z = 2 →
        ¬ (∀ y, G123.Adj z y → c123 s(z, y) = σ z.1.1.1) := fun z hzu hz2 hall => by
      refine hsign123 z hz2 fun y hy => ?_
      change _ = if z.1.1.1 = u then σ w else σ z.1.1.1
      rw [if_neg hzu]; exact hall y hy
    have hres3_ok : ∀ x y : V123, m_res3 x = some y →
        ¬ ((∀ z, G123.Adj x z → c123 s(x, z) = opp2 (σ123 x)) ∧
           (∀ z, G123.Adj y z → c123 s(y, z) = opp2 (σ123 y))) := fun x y hres => by
      have hxu : x ≠ u123 := fun h => by rw [h, hm_u123_none] at hres; cases hres
      have hxzw : x ≠ zw123 := fun h => by rw [h, hm_zw_none] at hres; cases hres
      refine hnbm123 x y ?_
      dsimp only [mate123, addMatchPair]; rw [if_neg hxu, if_neg hxzw]; exact hres
    rcases hu_case c123 with hbi_u | ⟨a, ha_mono⟩
    · obtain ⟨c, hc, hagree, hbi1, hbi2, hbiw, hsign⟩ :=
        signNoMono_c4_pendant_bichrom_all hu4 hw2 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ c123 hc123 hbi_u hsign_rest
      refine ⟨c, hc, hsign, fun a b' hab ⟨hma, hmb⟩ => ?_⟩
      by_cases ha1 : a = v1
      · rw [ha1] at hma; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hma
      · by_cases ha2 : a = v2
        · rw [ha2] at hma; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hma
        · by_cases haw : a = w
          · rw [haw] at hma; exact not_mono_of_bichrom_p22 ⟨v1, v2, hwv1, hwv2, hbiw⟩ (opp2 (σ w)) hma
          · by_cases hb1 : b' = v1
            · rw [hb1] at hmb; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hmb
            · by_cases hb2 : b' = v2
              · rw [hb2] at hmb; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hmb
              · by_cases hbw : b' = w
                · rw [hbw] at hmb; exact not_mono_of_bichrom_p22 ⟨v1, v2, hwv1, hwv2, hbiw⟩ (opp2 (σ w)) hmb
                · exact hnbm_of_res3 c123 c hagree hres3_ok a b' ha1 ha2 haw hb1 hb2 hbw hab ⟨hma, hmb⟩
    · have ha_opp : a = opp2 (σ w) := by
        by_contra hne
        have ha_eq : a = σ w := by simpa [opp2_opp2] using fin2_ne_iff_eq_opp2.mp hne
        refine hsign123 u123 hdeg_u123 fun y hy => ?_
        change c123 s(u123, y) = if u123.1.1.1 = u then σ w else _
        rw [if_pos rfl, ← ha_eq]; exact ha_mono y hy
      have hu_mono_opp : ∀ y, G123.Adj u123 y → c123 s(u123, y) = opp2 (σ w) := fun y hy =>
        (ha_mono y hy).trans ha_opp
      have hzw_ok : ¬ (∀ y, G123.Adj zw123 y → c123 s(zw123, y) = opp2 (σ zw)) := fun h => by
        refine hnbm123 u123 zw123 (by dsimp only [mate123, addMatchPair]; rw [if_pos rfl]) ⟨fun y hy => ?_, fun y hy => ?_⟩
        · change _ = opp2 (if u123.1.1.1 = u then σ w else _); rw [if_pos rfl]; exact hu_mono_opp y hy
        · change _ = opp2 (if zw123.1.1.1 = u then σ w else _); rw [if_neg hzw_u]; exact h y hy
      obtain ⟨c, hc, hagree, hbi1, hbi2, hsign⟩ :=
        signNoMono_c4_pendant_mono_u_bichrom_v12 hu4 hw2 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ c123 hc123
          hu_mono_opp hsign_rest
      refine ⟨c, hc, hsign, fun a' b' hab ⟨hma, hmb⟩ => ?_⟩
      by_cases ha1 : a' = v1
      · rw [ha1] at hma; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hma
      · by_cases ha2 : a' = v2
        · rw [ha2] at hma; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hma
        · by_cases hb1 : b' = v1
          · rw [hb1] at hmb; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hmb
          · by_cases hb2 : b' = v2
            · rw [hb2] at hmb; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hmb
            · by_cases haw : a' = w
              · rw [haw] at hab
                have hb'_eq : b' = zw := Option.some.inj (hab.symm.trans hmw_eq)
                rw [hb'_eq] at hmb
                exact hzw_ok fun y hy => (hagree zw123 y).symm.trans (hmb y.1.1.1 hy)
              · by_cases hbw : b' = w
                · rw [hbw] at hab
                  have ha'_eq : a' = zw := Option.some.inj ((hmate a' w hab).2.2.2.symm.trans hmw_eq)
                  rw [ha'_eq] at hma
                  exact hzw_ok fun y hy => (hagree zw123 y).symm.trans (hma y.1.1.1 hy)
                · exact hnbm_of_res3 c123 c hagree hres3_ok a' b' ha1 ha2 haw hb1 hb2 hbw hab ⟨hma, hmb⟩
  · obtain ⟨c123, hc123, hsign123, hnbm123⟩ := ih123 σ123 m_res3 hm_res3
    have hsign_rest : ∀ z : V123, z.1.1.1 ≠ u → G123.degree z = 2 →
        ¬ (∀ y, G123.Adj z y → c123 s(z, y) = σ z.1.1.1) := fun z hzu hz2 hall => by
      refine hsign123 z hz2 fun y hy => ?_
      change _ = if z.1.1.1 = u then σ w else σ z.1.1.1
      rw [if_neg hzu]; exact hall y hy
    have hw_only_v12 : ∀ z : V, mate w = some z → z = v1 ∨ z = v2 := fun z h => by
      by_cases hz1 : z = v1
      · exact Or.inl hz1
      · by_cases hz2 : z = v2
        · exact Or.inr hz2
        · exact False.elim (hmw ⟨z, hz1, hz2, h⟩)
    rcases hu_case c123 with hbi_u | ⟨a, ha_mono⟩
    · obtain ⟨c, hc, hagree, hbi1, hbi2, hbiw, hsign⟩ :=
        signNoMono_c4_pendant_bichrom_all hu4 hw2 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ c123 hc123 hbi_u hsign_rest
      refine ⟨c, hc, hsign, fun a b' hab ⟨hma, hmb⟩ => ?_⟩
      by_cases ha1 : a = v1
      · rw [ha1] at hma; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hma
      · by_cases ha2 : a = v2
        · rw [ha2] at hma; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hma
        · by_cases haw : a = w
          · rw [haw] at hma; exact not_mono_of_bichrom_p22 ⟨v1, v2, hwv1, hwv2, hbiw⟩ (opp2 (σ w)) hma
          · by_cases hb1 : b' = v1
            · rw [hb1] at hmb; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hmb
            · by_cases hb2 : b' = v2
              · rw [hb2] at hmb; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hmb
              · by_cases hbw : b' = w
                · rw [hbw] at hmb; exact not_mono_of_bichrom_p22 ⟨v1, v2, hwv1, hwv2, hbiw⟩ (opp2 (σ w)) hmb
                · exact hnbm_of_res3 c123 c hagree hnbm123 a b' ha1 ha2 haw hb1 hb2 hbw hab ⟨hma, hmb⟩
    · have ha_opp : a = opp2 (σ w) := by
        by_contra hne
        have ha_eq : a = σ w := by simpa [opp2_opp2] using fin2_ne_iff_eq_opp2.mp hne
        refine hsign123 u123 hdeg_u123 fun y hy => ?_
        change c123 s(u123, y) = if u123.1.1.1 = u then σ w else _
        rw [if_pos rfl, ← ha_eq]; exact ha_mono y hy
      have hu_mono_opp : ∀ y, G123.Adj u123 y → c123 s(u123, y) = opp2 (σ w) := fun y hy =>
        (ha_mono y hy).trans ha_opp
      obtain ⟨c, hc, hagree, hbi1, hbi2, hsign⟩ :=
        signNoMono_c4_pendant_mono_u_bichrom_v12 hu4 hw2 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ c123 hc123
          hu_mono_opp hsign_rest
      refine ⟨c, hc, hsign, fun a' b' hab ⟨hma, hmb⟩ => ?_⟩
      by_cases ha1 : a' = v1
      · rw [ha1] at hma; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hma
      · by_cases ha2 : a' = v2
        · rw [ha2] at hma; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hma
        · by_cases hb1 : b' = v1
          · rw [hb1] at hmb; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hmb
          · by_cases hb2 : b' = v2
            · rw [hb2] at hmb; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hmb
            · by_cases haw : a' = w
              · rw [haw] at hab
                rcases hw_only_v12 b' hab with h | h <;> [exact hb1 h; exact hb2 h]
              · by_cases hbw : b' = w
                · rw [hbw] at hab
                  rcases hw_only_v12 a' (hmate a' w hab).2.2.2 with h | h <;> [exact ha1 h; exact ha2 h]
                · exact hnbm_of_res3 c123 c hagree hnbm123 a' b' ha1 ha2 haw hb1 hb2 hbw hab ⟨hma, hmb⟩

end K3AndC4SignMatchingClosure

section TwinC4SignMatchingClosure

private lemma not_reachable_isolated_edge_p22 {W : Type} {H : SimpleGraph W}
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha_only : ∀ y : W, H.Adj a y → y = b)
    (hb_only : ∀ y : W, H.Adj b y → y = a) :
    ¬ H.Reachable a c := by
  intro ⟨q⟩
  have hclosed : ∀ {x z : W}, H.Walk x z → (x = a ∨ x = b) → (z = a ∨ z = b) := by
    intro x z p
    induction p with
    | nil => exact fun h => h
    | @cons x y z hxy _ ih =>
      intro hx
      apply ih
      rcases hx with rfl | rfl
      · exact Or.inr (ha_only y hxy)
      · exact Or.inl (hb_only y hxy)
  rcases hclosed q (Or.inl rfl) with h | h
  · exact hac.symm h
  · exact hbc.symm h

private lemma not_reachable_deg0_p22 {W : Type} {H : SimpleGraph W}
    {a c : W} (hac : a ≠ c) (ha0 : ∀ y : W, ¬ H.Adj a y) :
    ¬ H.Reachable a c := by
  intro ⟨q⟩
  cases q with
  | nil => exact hac rfl
  | cons hadj _ => exact ha0 _ hadj

private theorem signNoMono_twinC4_notBothMono_bichrom_v2 {V : Type} [Fintype V] [DecidableEq V]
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
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    (hsign_u : ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
        ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y →
      c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y) = opp2 (σ v1)))
    (hsign_w : ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
        ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y →
      c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y) = opp2 (σ v1)))
    (hnbm : ¬ ((∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y →
        c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y) = σ v1) ∧
      (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
          ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y →
        c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y) = σ v1)))
    (hsign_rest : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      z.1.1 ≠ u → z.1.1 ≠ w →
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      c s(v2, u) ≠ c s(v2, w) ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) := by
  classical
  let G12 := (G.induce ({y : V | y ≠ v2} : Set V)).induce ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)
  let G21 := (G.induce ({y : V | y ≠ v1} : Set V)).induce ({x : {y : V | y ≠ v1} | x ≠ ⟨v2, h12.symm⟩} : Set _)
  let e := swapV12Equiv h12
  let c21 : Sym2 {x : {y : V // y ≠ v1} // x ≠ ⟨v2, h12.symm⟩} → Fin 2 := fun s => c12 (Sym2.map e.symm s)
  have hc21 : IsLinearColoringV G21 c21 :=
    isLinearColoringV_map_equiv_p19 e.symm G21 G12 (fun _ _ => Iff.rfl) c12 hc12
  have hsu21 : ¬ (∀ y, G21.Adj ⟨⟨u, huv1.ne⟩, fun h => huv2.ne (congrArg Subtype.val h)⟩ y →
      c21 s(⟨⟨u, huv1.ne⟩, fun h => huv2.ne (congrArg Subtype.val h)⟩, y) = opp2 (σ v2)) := by
    intro hall
    refine hsign_u fun y hy => ?_
    have h1 := hall (e y) hy
    simpa [c21, e, swapV12Equiv, ← hσ_eq] using h1
  have hsw21 : ¬ (∀ y, G21.Adj ⟨⟨w, hwv1.ne⟩, fun h => hwv2.ne (congrArg Subtype.val h)⟩ y →
      c21 s(⟨⟨w, hwv1.ne⟩, fun h => hwv2.ne (congrArg Subtype.val h)⟩, y) = opp2 (σ v2)) := by
    intro hall
    refine hsign_w fun y hy => ?_
    have h1 := hall (e y) hy
    simpa [c21, e, swapV12Equiv, ← hσ_eq] using h1
  have hnbm21 : ¬ ((∀ y, G21.Adj ⟨⟨u, huv1.ne⟩, fun h => huv2.ne (congrArg Subtype.val h)⟩ y →
      c21 s(⟨⟨u, huv1.ne⟩, fun h => huv2.ne (congrArg Subtype.val h)⟩, y) = σ v2) ∧
      (∀ y, G21.Adj ⟨⟨w, hwv1.ne⟩, fun h => hwv2.ne (congrArg Subtype.val h)⟩ y →
      c21 s(⟨⟨w, hwv1.ne⟩, fun h => hwv2.ne (congrArg Subtype.val h)⟩, y) = σ v2)) := by
    intro ⟨hu, hw⟩
    refine hnbm ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have h1 := hu (e y) hy; simpa [c21, e, swapV12Equiv, ← hσ_eq] using h1
    · have h1 := hw (e y) hy; simpa [c21, e, swapV12Equiv, ← hσ_eq] using h1
  have hrest21 : ∀ z, z.1.1 ≠ u → z.1.1 ≠ w → G21.degree z = 2 →
      ¬ (∀ y, G21.Adj z y → c21 s(z, y) = σ z.1.1) := by
    intro z hzu hzw hz2 hall
    have hdeg12 : G12.degree (e.symm z) = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hz2, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ => e y) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
      · intro y hy; rw [mem_neighborFinset] at hy; exact ⟨e.symm y, (mem_neighborFinset _ _ _).mpr hy, by simp⟩
    refine hsign_rest (e.symm z) hzu hzw hdeg12 fun y hy => ?_
    have h1 := hall (e y) hy
    simpa [c21, e, swapV12Equiv] using h1
  obtain ⟨c, hc, hagree21, hbi2, hsign⟩ :=
    signNoMono_twinC4_notBothMono_bichrom_v1 hu4 hw4 hv2 hv1 huv2 hwv2 huv1 hwv1 h12.symm huw σ hσ_eq.symm
      c21 hc21 hsu21 hsw21 hnbm21 hrest21
  refine ⟨c, hc, fun x y => ?_, hbi2, hsign⟩
  have heq := hagree21 (e x) (e y)
  simpa [c21, e, swapV12Equiv] using heq

/-- Opposite-sign (`σ v1 ≠ σ v2`) agreement-preserving Twin-`C_4` extension classifying which of
`(v1, v2)` are bichromatic vs. whether `u` or `w` is monochromatic in `G12`. -/
private theorem signNoMono_twinC4_opp_sign_bichrom_agree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v1 v2 : V}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (σ : V → Fin 2) (hσ_ne : σ v1 ≠ σ v2)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    (hsign_u : ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
        ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y →
      c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y) = σ v1))
    (hsign_w : ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
      ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
        ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y →
      c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y) = σ v2))
    (hsign_rest : ∀ z : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩},
      z.1.1 ≠ u → z.1.1 ≠ w →
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).degree z = 2 →
      ¬ (∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj z y → c12 s(z, y) = σ z.1.1)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      (∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v)) ∧
      ((c s(v1, u) ≠ c s(v1, w) ∧ c s(v2, u) ≠ c s(v2, w)) ∨
       (c s(v1, u) ≠ c s(v1, w) ∧
        ∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
          ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
            ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y →
          c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y) = opp2 (σ v1)) ∨
       (c s(v2, u) ≠ c s(v2, w) ∧
        ∀ y, ((G.induce ({y : V | y ≠ v2} : Set V)).induce
          ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)).Adj
            ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ y →
          c12 s(⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩, y) = opp2 (σ v2))) := by
  classical
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let w1 : V1 := ⟨w, hwv2.ne⟩
  let V12 := {x : V1 // x ≠ v1_1}
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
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
  let a := σ v1
  let b := opp2 a
  have hba : b ≠ a := opp2_ne a
  have hab : a ≠ b := hba.symm
  have hσv2 : σ v2 = b := fin2_ne_iff_eq_opp2.mp hσ_ne.symm
  have hopp_σv2 : opp2 (σ v2) = a := by rw [hσv2, opp2_opp2]
  have hu_pos_b : 1 ≤ (colorClassV G12 c12 b).degree u12 := by
    push Not at hsign_u
    obtain ⟨y, hy_adj, hy_ne⟩ := hsign_u
    have hy_b : c12 s(u12, y) = b := (fin2_ne_iff_eq_opp2).mp hy_ne
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy_adj, hy_b⟩)⟩
  have hu_a_le1 : (colorClassV G12 c12 a).degree u12 ≤ 1 := by
    have hsum := colorClassV_degree_add G12 c12 u12 a
    change (colorClassV G12 c12 a).degree u12 + (colorClassV G12 c12 b).degree u12 = G12.degree u12 at hsum
    omega
  have hw_pos_a : 1 ≤ (colorClassV G12 c12 a).degree w12 := by
    push Not at hsign_w
    obtain ⟨y, hy_adj, hy_ne⟩ := hsign_w
    have hy_a : c12 s(w12, y) = a := by
      rw [hσv2] at hy_ne
      have : c12 s(w12, y) ≠ opp2 a := hy_ne
      rwa [fin2_ne_iff_eq_opp2, opp2_opp2] at this
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy_adj, hy_a⟩)⟩
  have hw_b_le1 : (colorClassV G12 c12 b).degree w12 ≤ 1 := by
    have hsum := colorClassV_degree_add G12 c12 w12 a
    change (colorClassV G12 c12 a).degree w12 + (colorClassV G12 c12 b).degree w12 = G12.degree w12 at hsum
    omega
  have build_agree : ∀ (col1 : V1 → Fin 2) (col2 : V → Fin 2) (x y : V12),
      extendColoring v2 (extendColoring v1_1 c12 col1) col2 s(x.1.1, y.1.1) = c12 s(x, y) := fun col1 col2 x y => by
    rw [extendColoring_ne v2 x.1.1 y.1.1 _ col2 x.1.2 y.1.2]
    exact extendColoring_ne v1_1 x.1 y.1 c12 col1 x.2 y.2
  have finish_sign : ∀ (c : Sym2 V → Fin 2)
      (hagree : ∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y))
      (hv1_ok : ¬ (∀ y : V, G.Adj v1 y → c s(v1, y) = σ v1))
      (hv2_ok : ¬ (∀ y : V, G.Adj v2 y → c s(v2, y) = σ v2)),
      ∀ v : V, G.degree v = 2 → ¬ (∀ y : V, G.Adj v y → c s(v, y) = σ v) := fun c hagree hv1_ok hv2_ok z hz hall => by
    by_cases hz1 : z = v1
    · rw [hz1] at hall; exact hv1_ok hall
    · by_cases hz2 : z = v2
      · rw [hz2] at hall; exact hv2_ok hall
      · have hzu : z ≠ u := fun h => by rw [h, hu4] at hz; omega
        have hzw : z ≠ w := fun h => by rw [h, hw4] at hz; omega
        let z12 : V12 := ⟨⟨z, hz2⟩, fun h => hz1 (congrArg Subtype.val h)⟩
        have hnot1 : ¬ G1.Adj z12.1 v1_1 := fun hadj => by
          rcases honly1 z hadj.symm with h | h <;> [exact hzu h; exact hzw h]
        have hnot2 : ¬ G.Adj z v2 := fun hadj => by
          rcases honly2 z hadj.symm with h | h <;> [exact hzu h; exact hzw h]
        have hdeg12 : G12.degree z12 = 2 :=
          (degree_induce_ne_eq_of_not_adj G1 z12.2 hnot1).trans
            ((degree_induce_ne_eq_of_not_adj G hz2 hnot2).trans hz)
        refine hsign_rest z12 hzu hzw hdeg12 fun y hy => ?_
        rw [← hagree z12 y]; exact hall y.1.1 hy
  by_cases hu_m : ∀ y, G12.Adj u12 y → c12 s(u12, y) = b
  · have hu_a_zero : (colorClassV G12 c12 a).degree u12 = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy; rw [mem_neighborFinset, colorClassV_adj] at hy
      exact hab (hy.2.symm.trans (hu_m y hy.1))
    by_cases hw_m : ∀ y, G12.Adj w12 y → c12 s(w12, y) = a
    · have hw_b_zero : (colorClassV G12 c12 b).degree w12 = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy; rw [mem_neighborFinset, colorClassV_adj] at hy
        exact hba (hy.2.symm.trans (hw_m y hy.1))
      let col1 : V1 → Fin 2 := fun z => if z = u1 then a else b
      let col2 : V → Fin 2 := fun z => if z = u then a else b
      let c1_ext := extendColoring v1_1 c12 col1
      let c := extendColoring v2 c1_ext col2
      have hc1 : IsLinearColoringV G1 c1_ext :=
        isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 a b hab
          (hu_a_zero.le.trans (Nat.zero_le 1)) (hw_b_zero.le.trans (Nat.zero_le 1))
      have hu_G1 : (colorClassV G1 c1_ext a).degree u1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hu1_v1
        change (colorClassV G1 c1_ext a).degree u1 =
          (colorClassV G12 c12 a).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = a then 1 else 0) at heq
        rw [if_pos ⟨hG1_vu, if_pos rfl⟩, hu_a_zero] at heq; omega
      have hw_G1 : (colorClassV G1 c1_ext b).degree w1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hw1_v1
        change (colorClassV G1 c1_ext b).degree w1 =
          (colorClassV G12 c12 b).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = b then 1 else 0) at heq
        rw [if_pos ⟨hG1_vw, if_neg huw1.symm⟩, hw_b_zero] at heq; omega
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 a b hab hu_G1 hw_G1
      have hagree := build_agree col1 col2
      have hv1u : c s(v1, u) = a := by
        dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
        exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
      have hv1w : c s(v1, w) = b := by
        dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
        exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
      have hv2u : c s(v2, u) = a := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
      have hv2w : c s(v2, w) = b := (extendColoring_self_left v2 w c1_ext col2).trans (if_neg huw.symm)
      have hbi1 : c s(v1, u) ≠ c s(v1, w) := by rw [hv1u, hv1w]; exact hab
      have hbi2 : c s(v2, u) ≠ c s(v2, w) := by rw [hv2u, hv2w]; exact hab
      exact ⟨c, hc, hagree,
        finish_sign c hagree (not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ _)
          (not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ _),
        Or.inl ⟨hbi1, hbi2⟩⟩
    · push Not at hw_m
      obtain ⟨yw, hyw_adj, hyw_ne⟩ := hw_m
      have hyw_b : c12 s(w12, yw) = b := fin2_ne_iff_eq_opp2.mp hyw_ne
      have hw_pos_b : 1 ≤ (colorClassV G12 c12 b).degree w12 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨yw, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyw_adj, hyw_b⟩)⟩
      have hw_a_eq1 : (colorClassV G12 c12 a).degree w12 = 1 := by
        have hsum := colorClassV_degree_add G12 c12 w12 a
        change (colorClassV G12 c12 a).degree w12 + (colorClassV G12 c12 b).degree w12 = G12.degree w12 at hsum
        omega
      let col1 : V1 → Fin 2 := fun z => if z = u1 then a else b
      let col2 : V → Fin 2 := fun _ => a
      let c1_ext := extendColoring v1_1 c12 col1
      let c := extendColoring v2 c1_ext col2
      have hc1 : IsLinearColoringV G1 c1_ext :=
        isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 a b hab
          (hu_a_zero.le.trans (Nat.zero_le 1)) hw_b_le1
      have hu_G1 : (colorClassV G1 c1_ext a).degree u1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hu1_v1
        change (colorClassV G1 c1_ext a).degree u1 =
          (colorClassV G12 c12 a).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = a then 1 else 0) at heq
        rw [if_pos ⟨hG1_vu, if_pos rfl⟩, hu_a_zero] at heq; omega
      have hw_G1 : (colorClassV G1 c1_ext a).degree w1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hw1_v1
        change (colorClassV G1 c1_ext a).degree w1 =
          (colorClassV G12 c12 a).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = a then 1 else 0) at heq
        have hcf : ¬ (G1.Adj v1_1 w1 ∧ col1 w1 = a) := fun ⟨_, h⟩ => by simp [col1, huw1.symm, hba] at h
        rw [if_neg hcf, Nat.add_zero] at heq; omega
      have hnr : ¬ (colorClassV G1 c1_ext a).Reachable u1 w1 := by
        refine not_reachable_isolated_edge_p22 hu1_v1 huw1 hw1_v1.symm ?_ ?_
        · intro y hy; rw [colorClassV_adj] at hy; by_contra hyv1
          have hcol : c12 s(u12, ⟨y, hyv1⟩) = a := by
            rw [← extendColoring_ne v1_1 u1 y c12 col1 hu1_v1 hyv1]; exact hy.2
          exact hab (hcol.symm.trans (hu_m ⟨y, hyv1⟩ hy.1))
        · intro y hy; rw [colorClassV_adj] at hy
          rcases hG1_only1 y hy.1 with rfl | rfl
          · rfl
          · exfalso
            have heq : c1_ext s(v1_1, w1) = b :=
              (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
            exact hba (heq.symm.trans hy.2)
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_same G huw huv2.symm hwv2.symm honly2 c1_ext hc1 a hu_G1 hw_G1 hnr
      have hagree := build_agree col1 col2
      have hv1u : c s(v1, u) = a := by
        dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
        exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
      have hv1w : c s(v1, w) = b := by
        dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
        exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
      have hbi1 : c s(v1, u) ≠ c s(v1, w) := by rw [hv1u, hv1w]; exact hab
      have hv2_ok : ¬ (∀ y : V, G.Adj v2 y → c s(v2, y) = σ v2) := fun hall => by
        have h2u : c s(v2, u) = a := extendColoring_self_left v2 u c1_ext col2
        rw [hσv2] at hall
        exact hab (h2u.symm.trans (hall u huv2.symm))
      exact ⟨c, hc, hagree,
        finish_sign c hagree (not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ _) hv2_ok,
        Or.inr (Or.inl ⟨hbi1, hu_m⟩)⟩
  · push Not at hu_m
    obtain ⟨yu, hyu_adj, hyu_ne⟩ := hu_m
    have hyu_a : c12 s(u12, yu) = a := by
      have : c12 s(u12, yu) ≠ opp2 a := hyu_ne
      rwa [fin2_ne_iff_eq_opp2, opp2_opp2] at this
    have hu_pos_a : 1 ≤ (colorClassV G12 c12 a).degree u12 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨yu, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyu_adj, hyu_a⟩)⟩
    have hu_b_eq1 : (colorClassV G12 c12 b).degree u12 = 1 := by
      have hsum := colorClassV_degree_add G12 c12 u12 a
      change (colorClassV G12 c12 a).degree u12 + (colorClassV G12 c12 b).degree u12 = G12.degree u12 at hsum
      omega
    by_cases hw_m : ∀ y, G12.Adj w12 y → c12 s(w12, y) = a
    · have hw_b_zero : (colorClassV G12 c12 b).degree w12 = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy; rw [mem_neighborFinset, colorClassV_adj] at hy
        exact hba (hy.2.symm.trans (hw_m y hy.1))
      let col1 : V1 → Fin 2 := fun _ => b
      let col2 : V → Fin 2 := fun z => if z = u then a else b
      let c1_ext := extendColoring v1_1 c12 col1
      let c := extendColoring v2 c1_ext col2
      have hnr12 : ¬ (colorClassV G12 c12 b).Reachable u12 w12 := fun h =>
        not_reachable_deg0_p22
          (show w12 ≠ u12 from fun h' => huw (congrArg (fun t : V12 => t.1.1) h').symm)
          (fun y hy => by
            rw [colorClassV_adj] at hy; exact hba (hy.2.symm.trans (hw_m y hy.1))) h.symm
      have hc1 : IsLinearColoringV G1 c1_ext :=
        isLinearColoringV_extend_deg2_same G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 b
          (by change (colorClassV G12 c12 b).degree u12 ≤ 1; omega)
          (hw_b_zero.le.trans (Nat.zero_le 1)) hnr12
      have hu_G1 : (colorClassV G1 c1_ext a).degree u1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hu1_v1
        change (colorClassV G1 c1_ext a).degree u1 =
          (colorClassV G12 c12 a).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = a then 1 else 0) at heq
        have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = a) := fun ⟨_, h⟩ => hba h
        rw [if_neg hcf, Nat.add_zero] at heq
        rw [heq]; exact hu_a_le1
      have hw_G1 : (colorClassV G1 c1_ext b).degree w1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hw1_v1
        change (colorClassV G1 c1_ext b).degree w1 =
          (colorClassV G12 c12 b).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = b then 1 else 0) at heq
        rw [if_pos ⟨hG1_vw, rfl⟩, hw_b_zero] at heq; omega
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 a b hab hu_G1 hw_G1
      have hagree := build_agree col1 col2
      have hv2u : c s(v2, u) = a := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
      have hv2w : c s(v2, w) = b := (extendColoring_self_left v2 w c1_ext col2).trans (if_neg huw.symm)
      have hbi2 : c s(v2, u) ≠ c s(v2, w) := by rw [hv2u, hv2w]; exact hab
      have hv1_ok : ¬ (∀ y : V, G.Adj v1 y → c s(v1, y) = σ v1) := fun hall => by
        have h1u : c s(v1, u) = b := by
          dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
          exact extendColoring_self_left v1_1 u1 c12 col1
        exact hba (h1u.symm.trans (hall u huv1.symm))
      exact ⟨c, hc, hagree,
        finish_sign c hagree hv1_ok (not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ _),
        Or.inr (Or.inr ⟨hbi2, fun y hy => by rw [hopp_σv2]; exact hw_m y hy⟩)⟩
    · push Not at hw_m
      obtain ⟨yw, hyw_adj, hyw_ne⟩ := hw_m
      have hyw_b : c12 s(w12, yw) = b := fin2_ne_iff_eq_opp2.mp hyw_ne
      have hw_pos_b : 1 ≤ (colorClassV G12 c12 b).degree w12 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨yw, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hyw_adj, hyw_b⟩)⟩
      have hbi_u : ∃ y1 y2 : V12, G12.Adj u12 y1 ∧ G12.Adj u12 y2 ∧ c12 s(u12, y1) ≠ c12 s(u12, y2) := by
        obtain ⟨yb, hyb⟩ := Finset.card_pos.mp
          (by rw [SimpleGraph.card_neighborFinset_eq_degree, hu_b_eq1]; omega :
            0 < ((colorClassV G12 c12 b).neighborFinset u12).card)
        rw [mem_neighborFinset, colorClassV_adj] at hyb
        exact ⟨yu, yb, hyu_adj, hyb.1, fun h => hab (hyu_a.symm.trans (h.trans hyb.2))⟩
      have hbi_w : ∃ y1 y2 : V12, G12.Adj w12 y1 ∧ G12.Adj w12 y2 ∧ c12 s(w12, y1) ≠ c12 s(w12, y2) := by
        obtain ⟨ya, hya⟩ := Finset.card_pos.mp
          (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega :
            0 < ((colorClassV G12 c12 a).neighborFinset w12).card)
        rw [mem_neighborFinset, colorClassV_adj] at hya
        exact ⟨ya, yw, hya.1, hyw_adj, fun h => hab (hya.2.symm.trans (h.trans hyw_b))⟩
      obtain ⟨c, hc, hagree, hbi1, hbi2, hsign⟩ :=
        signNoMono_twinC4_bichrom_agree_extend hu4 hw4 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ c12 hc12
          hbi_u hbi_w hsign_rest
      exact ⟨c, hc, hagree, hsign, Or.inl ⟨hbi1, hbi2⟩⟩

/-- Full Twin-`C_4` pivot closure for `SatisfiesSignMatching` (both `σ v1 = σ v2` and `σ v1 ≠ σ v2`,
for arbitrary `IsV2Matching`). -/
theorem signMatching_twinC4_extend {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u w v1 v2 : V}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (ih12 : ∀ (σ12 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} → Fin 2)
        (mate12 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩} →
          Option {x : {y : V // y ≠ v2} // x ≠ ⟨v1, h12⟩}),
        IsV2Matching
          ((G.induce ({y : V | y ≠ v2} : Set V)).induce
            ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)) mate12 →
        ∃ c12, SatisfiesSignMatching
          ((G.induce ({y : V | y ≠ v2} : Set V)).induce
            ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, h12⟩} : Set _)) σ12 mate12 c12)
    (σ : V → Fin 2) (mate : V → Option V) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 V → Fin 2, SatisfiesSignMatching G σ mate c := by
  classical
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let V12 := {x : V1 // x ≠ v1_1}
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let u12 : V12 := ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have huw12 : u12 ≠ w12 := fun h => huw (congrArg (fun a : V12 => a.1.1) h)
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
  have hdeg12_eq : ∀ z : V12, G.degree z.1.1 = 2 → G12.degree z = 2 := fun z hz2 => by
    have hzu : z.1.1 ≠ u := fun h => by rw [h, hu4] at hz2; omega
    have hzw : z.1.1 ≠ w := fun h => by rw [h, hw4] at hz2; omega
    have hnot1 : ¬ G1.Adj z.1 v1_1 := fun hadj => by
      rcases honly1 z.1.1 hadj.symm with h | h <;> [exact hzu h; exact hzw h]
    have hnot2 : ¬ G.Adj z.1.1 v2 := fun hadj => by
      rcases honly2 z.1.1 hadj.symm with h | h <;> [exact hzu h; exact hzw h]
    exact (degree_induce_ne_eq_of_not_adj G1 z.2 hnot1).trans
      ((degree_induce_ne_eq_of_not_adj G z.1.2 hnot2).trans hz2)
  have hdeg_u12 : G12.degree u12 = 2 := degree_induce2_eq_two G h12 huv1 huv2 hu4
  have hdeg_w12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  let m_res : V12 → Option V12 := fun x => liftOptionV12 v1 v2 h12 (mate x.1.1)
  have hm_res : IsV2Matching G12 m_res := isV2Matching_liftOptionV12 hmate hdeg12_eq
  have hm_res_u_none : m_res u12 = none := by
    dsimp only [m_res, liftOptionV12, u12]
    cases hm : mate u with
    | none => simp
    | some z => exfalso; have hd := (hmate u z hm).2.1; rw [hu4] at hd; omega
  have hm_res_w_none : m_res w12 = none := by
    dsimp only [m_res, liftOptionV12, w12]
    cases hm : mate w with
    | none => simp
    | some z => exfalso; have hd := (hmate w z hm).2.1; rw [hw4] at hd; omega
  have hm_res_none_of_v12 : ∀ p : V12, mate p.1.1 = some v1 ∨ mate p.1.1 = some v2 → m_res p = none := by
    intro p h
    dsimp only [m_res, liftOptionV12]
    rcases h with hp | hp <;> rw [hp]
    · simp [v1_1]
    · simp
  by_cases hσ_eq : σ v1 = σ v2
  · let a := σ v1
    let σ12 : V12 → Fin 2 := fun x => if x.1.1 = u ∨ x.1.1 = w then opp2 a else σ x.1.1
    let m_uw := addMatchPair m_res u12 w12
    have hm_uw : IsV2Matching G12 m_uw :=
      isV2Matching_addMatchPair hm_res huw12 hdeg_u12 hdeg_w12 hm_res_u_none hm_res_w_none
    have hnbm_of_restrict_same : ∀ (c12 : Sym2 V12 → Fin 2) (c : Sym2 V → Fin 2),
        (∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y)) →
        (∀ x y : V12, m_res x = some y →
          ¬ ((∀ z, G12.Adj x z → c12 s(x, z) = opp2 (σ12 x)) ∧
             (∀ z, G12.Adj y z → c12 s(y, z) = opp2 (σ12 y)))) →
        ∀ p1 p2 : V, p1 ≠ v1 → p1 ≠ v2 → p2 ≠ v1 → p2 ≠ v2 → mate p1 = some p2 →
          ¬ ((∀ y : V, G.Adj p1 y → c s(p1, y) = opp2 (σ p1)) ∧
             (∀ y : V, G.Adj p2 y → c s(p2, y) = opp2 (σ p2))) := by
      intro c12 c hagree hres p1 p2 hp11 hp12 hp21 hp22 hp ⟨hm1, hm2⟩
      have hp1u : p1 ≠ u := fun h => by have hd := (hmate p1 p2 hp).2.1; rw [h, hu4] at hd; omega
      have hp1w : p1 ≠ w := fun h => by have hd := (hmate p1 p2 hp).2.1; rw [h, hw4] at hd; omega
      have hp2u : p2 ≠ u := fun h => by have hd := (hmate p1 p2 hp).2.2.1; rw [h, hu4] at hd; omega
      have hp2w : p2 ≠ w := fun h => by have hd := (hmate p1 p2 hp).2.2.1; rw [h, hw4] at hd; omega
      let q1 : V12 := ⟨⟨p1, hp12⟩, fun h => hp11 (congrArg Subtype.val h)⟩
      let q2 : V12 := ⟨⟨p2, hp22⟩, fun h => hp21 (congrArg Subtype.val h)⟩
      have hrm : m_res q1 = some q2 := by
        dsimp only [m_res, liftOptionV12, q1, q2]
        rw [hp]; dsimp only; rw [dif_pos hp22, dif_pos (fun h => hp21 (congrArg Subtype.val h))]
      refine hres q1 q2 hrm ⟨fun z hz => ?_, fun z hz => ?_⟩
      · rw [← hagree q1 z]; change _ = opp2 (if p1 = u ∨ p1 = w then opp2 a else σ p1)
        rw [if_neg (not_or.mpr ⟨hp1u, hp1w⟩)]; exact hm1 z.1.1 hz
      · rw [← hagree q2 z]; change _ = opp2 (if p2 = u ∨ p2 = w then opp2 a else σ p2)
        rw [if_neg (not_or.mpr ⟨hp2u, hp2w⟩)]; exact hm2 z.1.1 hz
    have hm_uw_res_ok : ∀ (c12 : Sym2 V12 → Fin 2)
        (hnbm : ∀ x y : V12, m_uw x = some y →
          ¬ ((∀ z, G12.Adj x z → c12 s(x, z) = opp2 (σ12 x)) ∧
             (∀ z, G12.Adj y z → c12 s(y, z) = opp2 (σ12 y)))),
        ∀ x y : V12, m_res x = some y →
          ¬ ((∀ z, G12.Adj x z → c12 s(x, z) = opp2 (σ12 x)) ∧
             (∀ z, G12.Adj y z → c12 s(y, z) = opp2 (σ12 y))) := fun c12 hnbm x y hres => by
      have hxu : x ≠ u12 := fun h => by rw [h, hm_res_u_none] at hres; cases hres
      have hxw : x ≠ w12 := fun h => by rw [h, hm_res_w_none] at hres; cases hres
      refine hnbm x y ?_; dsimp only [m_uw, addMatchPair]; rw [if_neg hxu, if_neg hxw]; exact hres
    have mk_nbm_uw : ∀ (c12 : Sym2 V12 → Fin 2)
        (hmu : ∀ x : V12, (m_uw x = some w12 → x = u12) → True)
        (h_at_u : m_uw u12 = some w12)
        (hnbm : ∀ x y : V12, m_uw x = some y →
          ¬ ((∀ z, G12.Adj x z → c12 s(x, z) = opp2 (σ12 x)) ∧
             (∀ z, G12.Adj y z → c12 s(y, z) = opp2 (σ12 y)))),
        ¬ ((∀ y, G12.Adj u12 y → c12 s(u12, y) = a) ∧
           (∀ y, G12.Adj w12 y → c12 s(w12, y) = a)) := fun c12 _ h_at_u hnbm ⟨hu_a, hw_a⟩ => by
      refine hnbm u12 w12 h_at_u ⟨fun y hy => ?_, fun y hy => ?_⟩
      · change _ = opp2 (if u12.1.1 = u ∨ u12.1.1 = w then opp2 a else _); simp [u12, opp2_opp2]; exact hu_a y hy
      · change _ = opp2 (if w12.1.1 = u ∨ w12.1.1 = w then opp2 a else _); simp [w12, opp2_opp2]; exact hw_a y hy
    by_cases hm1 : ∃ z1 : V, z1 ≠ v2 ∧ mate v1 = some z1
    · obtain ⟨z1, hz1_v2, hmv1⟩ := hm1
      have hz1_v1 : z1 ≠ v1 := (hmate v1 z1 hmv1).1.symm
      have hz1_u : z1 ≠ u := fun h => by have hd := (hmate v1 z1 hmv1).2.2.1; rw [h, hu4] at hd; omega
      have hz1_w : z1 ≠ w := fun h => by have hd := (hmate v1 z1 hmv1).2.2.1; rw [h, hw4] at hd; omega
      let z1_12 : V12 := ⟨⟨z1, hz1_v2⟩, fun h => hz1_v1 (congrArg Subtype.val h)⟩
      have hmz1_none : m_res z1_12 = none :=
        hm_res_none_of_v12 z1_12 (Or.inl (hmate v1 z1 hmv1).2.2.2)
      by_cases hm2 : ∃ z2 : V, z2 ≠ v1 ∧ mate v2 = some z2
      · obtain ⟨z2, hz2_v1, hmv2⟩ := hm2
        have hz2_v2 : z2 ≠ v2 := (hmate v2 z2 hmv2).1.symm
        have hz2_u : z2 ≠ u := fun h => by have hd := (hmate v2 z2 hmv2).2.2.1; rw [h, hu4] at hd; omega
        have hz2_w : z2 ≠ w := fun h => by have hd := (hmate v2 z2 hmv2).2.2.1; rw [h, hw4] at hd; omega
        have hz12 : z1 ≠ z2 := fun h => h12 (isV2Matching_inj hmate hmv1 (h ▸ hmv2))
        let z2_12 : V12 := ⟨⟨z2, hz2_v2⟩, fun h => hz2_v1 (congrArg Subtype.val h)⟩
        have hmz2_none : m_res z2_12 = none :=
          hm_res_none_of_v12 z2_12 (Or.inr (hmate v2 z2 hmv2).2.2.2)
        have hmuw_z1 : m_uw z1_12 = none := by
          dsimp only [m_uw, addMatchPair]
          rw [if_neg (fun h => hz1_u (congrArg (fun t : V12 => t.1.1) h)),
            if_neg (fun h => hz1_w (congrArg (fun t : V12 => t.1.1) h))]
          exact hmz1_none
        have hmuw_z2 : m_uw z2_12 = none := by
          dsimp only [m_uw, addMatchPair]
          rw [if_neg (fun h => hz2_u (congrArg (fun t : V12 => t.1.1) h)),
            if_neg (fun h => hz2_w (congrArg (fun t : V12 => t.1.1) h))]
          exact hmz2_none
        let mate12 := addMatchPair m_uw z1_12 z2_12
        have hmate12 : IsV2Matching G12 mate12 :=
          isV2Matching_addMatchPair hm_uw (fun h => hz12 (congrArg (fun t : V12 => t.1.1) h))
            (hdeg12_eq z1_12 (hmate v1 z1 hmv1).2.2.1) (hdeg12_eq z2_12 (hmate v2 z2 hmv2).2.2.1)
            hmuw_z1 hmuw_z2
        obtain ⟨c12, hc12, hsign12, hnbm12⟩ := ih12 σ12 mate12 hmate12
        have hsu : ¬ (∀ y, G12.Adj u12 y → c12 s(u12, y) = opp2 a) := fun hall =>
          hsign12 u12 hdeg_u12 fun y hy => (hall y hy).trans (by simp [σ12, u12])
        have hsw : ¬ (∀ y, G12.Adj w12 y → c12 s(w12, y) = opp2 a) := fun hall =>
          hsign12 w12 hdeg_w12 fun y hy => (hall y hy).trans (by simp [σ12, w12])
        have hu12_z1 : u12 ≠ z1_12 := fun h => hz1_u (congrArg (fun t : V12 => t.1.1) h).symm
        have hu12_z2 : u12 ≠ z2_12 := fun h => hz2_u (congrArg (fun t : V12 => t.1.1) h).symm
        have hm12_uw : mate12 u12 = some w12 := by
          dsimp only [mate12, addMatchPair, m_uw]
          rw [if_neg hu12_z1, if_neg hu12_z2, if_pos rfl]
        have hnbm_uw : ¬ ((∀ y, G12.Adj u12 y → c12 s(u12, y) = a) ∧
            (∀ y, G12.Adj w12 y → c12 s(w12, y) = a)) := fun ⟨hu_a, hw_a⟩ => by
          refine hnbm12 u12 w12 hm12_uw ⟨fun y hy => ?_, fun y hy => ?_⟩
          · change _ = opp2 (if u12.1.1 = u ∨ u12.1.1 = w then opp2 a else _); simp [u12, opp2_opp2]; exact hu_a y hy
          · change _ = opp2 (if w12.1.1 = u ∨ w12.1.1 = w then opp2 a else _); simp [w12, opp2_opp2]; exact hw_a y hy
        have hsign_rest : ∀ z : V12, z.1.1 ≠ u → z.1.1 ≠ w → G12.degree z = 2 →
            ¬ (∀ y, G12.Adj z y → c12 s(z, y) = σ z.1.1) := fun z hzu hzw hz2 hall =>
          hsign12 z hz2 fun y hy => (hall y hy).trans (by simp [σ12, hzu, hzw])
        have hres_ok : ∀ x y : V12, m_res x = some y →
            ¬ ((∀ z, G12.Adj x z → c12 s(x, z) = opp2 (σ12 x)) ∧
               (∀ z, G12.Adj y z → c12 s(y, z) = opp2 (σ12 y))) := fun x y hres => by
          have hxz1 : x ≠ z1_12 := fun h => by rw [h, hmz1_none] at hres; cases hres
          have hxz2 : x ≠ z2_12 := fun h => by rw [h, hmz2_none] at hres; cases hres
          refine hm_uw_res_ok c12 (fun x' y' hx' => hnbm12 x' y' (by
            have hxz1' : x' ≠ z1_12 := fun h => by
              rw [h, hmuw_z1] at hx'; cases hx'
            have hxz2' : x' ≠ z2_12 := fun h => by
              rw [h, hmuw_z2] at hx'; cases hx'
            dsimp only [mate12, addMatchPair]; rw [if_neg hxz1', if_neg hxz2']; exact hx')) x y hres
        have hnbm_z12 : ¬ ((∀ y, G12.Adj z1_12 y → c12 s(z1_12, y) = opp2 (σ z1)) ∧
            (∀ y, G12.Adj z2_12 y → c12 s(z2_12, y) = opp2 (σ z2))) := by
          refine hnbm12 z1_12 z2_12 (by dsimp only [mate12, addMatchPair]; rw [if_pos rfl]) |> fun h ⟨h1, h2⟩ => h ⟨?_, ?_⟩
          · intro y hy; change _ = opp2 (if z1 = u ∨ z1 = w then opp2 a else σ z1)
            rw [if_neg (not_or.mpr ⟨hz1_u, hz1_w⟩)]; exact h1 y hy
          · intro y hy; change _ = opp2 (if z2 = u ∨ z2 = w then opp2 a else σ z2)
            rw [if_neg (not_or.mpr ⟨hz2_u, hz2_w⟩)]; exact h2 y hy
        by_cases hz2_bad : ∀ y, G12.Adj z2_12 y → c12 s(z2_12, y) = opp2 (σ z2)
        · have hz1_ok : ¬ (∀ y, G12.Adj z1_12 y → c12 s(z1_12, y) = opp2 (σ z1)) :=
            fun h => hnbm_z12 ⟨h, hz2_bad⟩
          obtain ⟨c, hc, hagree, hbi2, hsign⟩ :=
            signNoMono_twinC4_notBothMono_bichrom_v2 hu4 hw4 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ hσ_eq
              c12 hc12 hsu hsw hnbm_uw hsign_rest
          refine ⟨c, hc, hsign, fun p1 p2 hp ⟨hm_1, hm_2⟩ => ?_⟩
          by_cases hp12 : p1 = v2
          · rw [hp12] at hm_1; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hm_1
          · by_cases hp22 : p2 = v2
            · rw [hp22] at hm_2; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hm_2
            · by_cases hp11 : p1 = v1
              · rw [hp11] at hp
                have hp2_eq : p2 = z1 := Option.some.inj (hp.symm.trans hmv1)
                rw [hp2_eq] at hm_2
                exact hz1_ok fun y hy => (hagree z1_12 y).symm.trans (hm_2 y.1.1 hy)
              · by_cases hp21 : p2 = v1
                · rw [hp21] at hp
                  have hp1_eq : p1 = z1 := Option.some.inj ((hmate p1 v1 hp).2.2.2.symm.trans hmv1)
                  rw [hp1_eq] at hm_1
                  exact hz1_ok fun y hy => (hagree z1_12 y).symm.trans (hm_1 y.1.1 hy)
                · exact hnbm_of_restrict_same c12 c hagree hres_ok p1 p2 hp11 hp12 hp21 hp22 hp ⟨hm_1, hm_2⟩
        · obtain ⟨c, hc, hagree, hbi1, hsign⟩ :=
            signNoMono_twinC4_notBothMono_bichrom_v1 hu4 hw4 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ hσ_eq
              c12 hc12 hsu hsw hnbm_uw hsign_rest
          refine ⟨c, hc, hsign, fun p1 p2 hp ⟨hm_1, hm_2⟩ => ?_⟩
          by_cases hp11 : p1 = v1
          · rw [hp11] at hm_1; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hm_1
          · by_cases hp21 : p2 = v1
            · rw [hp21] at hm_2; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hm_2
            · by_cases hp12 : p1 = v2
              · rw [hp12] at hp
                have hp2_eq : p2 = z2 := Option.some.inj (hp.symm.trans hmv2)
                rw [hp2_eq] at hm_2
                exact hz2_bad fun y hy => (hagree z2_12 y).symm.trans (hm_2 y.1.1 hy)
              · by_cases hp22 : p2 = v2
                · rw [hp22] at hp
                  have hp1_eq : p1 = z2 := Option.some.inj ((hmate p1 v2 hp).2.2.2.symm.trans hmv2)
                  rw [hp1_eq] at hm_1
                  exact hz2_bad fun y hy => (hagree z2_12 y).symm.trans (hm_1 y.1.1 hy)
                · exact hnbm_of_restrict_same c12 c hagree hres_ok p1 p2 hp11 hp12 hp21 hp22 hp ⟨hm_1, hm_2⟩
      · obtain ⟨c12, hc12, hsign12, hnbm12⟩ := ih12 σ12 m_uw hm_uw
        have hsu : ¬ (∀ y, G12.Adj u12 y → c12 s(u12, y) = opp2 a) := fun hall =>
          hsign12 u12 hdeg_u12 fun y hy => (hall y hy).trans (by simp [σ12, u12])
        have hsw : ¬ (∀ y, G12.Adj w12 y → c12 s(w12, y) = opp2 a) := fun hall =>
          hsign12 w12 hdeg_w12 fun y hy => (hall y hy).trans (by simp [σ12, w12])
        have hnbm_uw := mk_nbm_uw c12 (fun _ _ => trivial) (by dsimp only [m_uw, addMatchPair]; rw [if_pos rfl]) hnbm12
        have hsign_rest : ∀ z : V12, z.1.1 ≠ u → z.1.1 ≠ w → G12.degree z = 2 →
            ¬ (∀ y, G12.Adj z y → c12 s(z, y) = σ z.1.1) := fun z hzu hzw hz2 hall =>
          hsign12 z hz2 fun y hy => (hall y hy).trans (by simp [σ12, hzu, hzw])
        have hres_ok := hm_uw_res_ok c12 hnbm12
        have hno_v2_ext : ∀ z : V, mate v2 = some z → z = v1 := fun z h => by
          by_contra hzv1; exact hm2 ⟨z, hzv1, h⟩
        obtain ⟨c, hc, hagree, hbi1, hsign⟩ :=
          signNoMono_twinC4_notBothMono_bichrom_v1 hu4 hw4 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ hσ_eq
            c12 hc12 hsu hsw hnbm_uw hsign_rest
        refine ⟨c, hc, hsign, fun p1 p2 hp ⟨hm_1, hm_2⟩ => ?_⟩
        by_cases hp11 : p1 = v1
        · rw [hp11] at hm_1; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hm_1
        · by_cases hp21 : p2 = v1
          · rw [hp21] at hm_2; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hm_2
          · by_cases hp12 : p1 = v2
            · rw [hp12] at hp; exact hp21 (hno_v2_ext p2 hp)
            · by_cases hp22 : p2 = v2
              · rw [hp22] at hp; exact hp11 (hno_v2_ext p1 (hmate p1 v2 hp).2.2.2)
              · exact hnbm_of_restrict_same c12 c hagree hres_ok p1 p2 hp11 hp12 hp21 hp22 hp ⟨hm_1, hm_2⟩
    · obtain ⟨c12, hc12, hsign12, hnbm12⟩ := ih12 σ12 m_uw hm_uw
      have hsu : ¬ (∀ y, G12.Adj u12 y → c12 s(u12, y) = opp2 a) := fun hall =>
        hsign12 u12 hdeg_u12 fun y hy => (hall y hy).trans (by simp [σ12, u12])
      have hsw : ¬ (∀ y, G12.Adj w12 y → c12 s(w12, y) = opp2 a) := fun hall =>
        hsign12 w12 hdeg_w12 fun y hy => (hall y hy).trans (by simp [σ12, w12])
      have hnbm_uw := mk_nbm_uw c12 (fun _ _ => trivial) (by dsimp only [m_uw, addMatchPair]; rw [if_pos rfl]) hnbm12
      have hsign_rest : ∀ z : V12, z.1.1 ≠ u → z.1.1 ≠ w → G12.degree z = 2 →
          ¬ (∀ y, G12.Adj z y → c12 s(z, y) = σ z.1.1) := fun z hzu hzw hz2 hall =>
        hsign12 z hz2 fun y hy => (hall y hy).trans (by simp [σ12, hzu, hzw])
      have hres_ok := hm_uw_res_ok c12 hnbm12
      have hno_v1_ext : ∀ z : V, mate v1 = some z → z = v2 := fun z h => by
        by_contra hzv2; exact hm1 ⟨z, hzv2, h⟩
      obtain ⟨c, hc, hagree, hbi2, hsign⟩ :=
        signNoMono_twinC4_notBothMono_bichrom_v2 hu4 hw4 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ hσ_eq
          c12 hc12 hsu hsw hnbm_uw hsign_rest
      refine ⟨c, hc, hsign, fun p1 p2 hp ⟨hm_1, hm_2⟩ => ?_⟩
      by_cases hp12 : p1 = v2
      · rw [hp12] at hm_1; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hm_1
      · by_cases hp22 : p2 = v2
        · rw [hp22] at hm_2; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hm_2
        · by_cases hp11 : p1 = v1
          · rw [hp11] at hp; exact hp22 (hno_v1_ext p2 hp)
          · by_cases hp21 : p2 = v1
            · rw [hp21] at hp; exact hp12 (hno_v1_ext p1 (hmate p1 v1 hp).2.2.2)
            · exact hnbm_of_restrict_same c12 c hagree hres_ok p1 p2 hp11 hp12 hp21 hp22 hp ⟨hm_1, hm_2⟩
  · -- Branch 2: σ v1 ≠ σ v2 (use addMatchPair once or twice cleanly!)
    let σ12 : V12 → Fin 2 := fun x => if x.1.1 = u then σ v1 else if x.1.1 = w then σ v2 else σ x.1.1
    let mv1_opt : Option V12 := liftOptionV12 v1 v2 h12 (mate v1)
    let mv2_opt : Option V12 := liftOptionV12 v1 v2 h12 (mate v2)
    let m_1 : V12 → Option V12 := match mv1_opt with
      | none => m_res
      | some z1 => addMatchPair m_res w12 z1
    let mate12 : V12 → Option V12 := match mv2_opt with
      | none => m_1
      | some z2 => addMatchPair m_1 u12 z2
    have hmv1_prop : ∀ z1 : V12, mv1_opt = some z1 →
        mate v1 = some z1.1.1 ∧ z1.1.1 ≠ u ∧ z1.1.1 ≠ w ∧ G.degree z1.1.1 = 2 ∧
        m_res z1 = none ∧ w12 ≠ z1 := by
      intro z1 hz1
      dsimp only [mv1_opt, liftOptionV12] at hz1
      cases hm : mate v1 with
      | none => simp [hm] at hz1
      | some y =>
        rw [hm] at hz1; dsimp only at hz1
        by_cases hy2 : y ≠ v2
        · rw [dif_pos hy2] at hz1
          by_cases hy1 : (⟨y, hy2⟩ : V1) ≠ v1_1
          · rw [dif_pos hy1] at hz1; rcases Option.some.inj hz1 with rfl
            have hinfo := hmate v1 y hm
            refine ⟨rfl, fun h => by dsimp only at h; rw [h, hu4] at hinfo; omega,
              fun h => by dsimp only at h; rw [h, hw4] at hinfo; omega, hinfo.2.2.1,
              hm_res_none_of_v12 _ (Or.inl hinfo.2.2.2),
              fun h => by have : w = y := congrArg (fun t : V12 => t.1.1) h; rw [← this, hw4] at hinfo; omega⟩
          · rw [dif_neg hy1] at hz1; cases hz1
        · rw [dif_neg hy2] at hz1; cases hz1
    have hmv2_prop : ∀ z2 : V12, mv2_opt = some z2 →
        mate v2 = some z2.1.1 ∧ z2.1.1 ≠ u ∧ z2.1.1 ≠ w ∧ G.degree z2.1.1 = 2 ∧
        m_res z2 = none ∧ u12 ≠ z2 ∧ (∀ z1 : V12, mv1_opt = some z1 → z1 ≠ z2) := by
      intro z2 hz2
      dsimp only [mv2_opt, liftOptionV12] at hz2
      cases hm : mate v2 with
      | none => simp [hm] at hz2
      | some y =>
        rw [hm] at hz2; dsimp only at hz2
        by_cases hy2 : y ≠ v2
        · rw [dif_pos hy2] at hz2
          by_cases hy1 : (⟨y, hy2⟩ : V1) ≠ v1_1
          · rw [dif_pos hy1] at hz2; rcases Option.some.inj hz2 with rfl
            have hinfo := hmate v2 y hm
            refine ⟨rfl, fun h => by dsimp only at h; rw [h, hu4] at hinfo; omega,
              fun h => by dsimp only at h; rw [h, hw4] at hinfo; omega, hinfo.2.2.1,
              hm_res_none_of_v12 _ (Or.inr hinfo.2.2.2),
              fun h => by have : u = y := congrArg (fun t : V12 => t.1.1) h; rw [← this, hu4] at hinfo; omega,
              fun z1 hz1 => ?_⟩
            have hmv1 := (hmv1_prop z1 hz1).1
            intro heq
            have hy_eq : z1.1.1 = y := congrArg (fun t : V12 => t.1.1) heq
            exact h12 (isV2Matching_inj hmate hmv1 (hy_eq ▸ hm))
          · rw [dif_neg hy1] at hz2; cases hz2
        · rw [dif_neg hy2] at hz2; cases hz2
    have hm1_valid : IsV2Matching G12 m_1 := by
      dsimp only [m_1]
      cases hm1 : mv1_opt with
      | none => exact hm_res
      | some z1 =>
        obtain ⟨_, _, _, hdz1, hmn1, hwz1⟩ := hmv1_prop z1 hm1
        exact isV2Matching_addMatchPair hm_res hwz1 hdeg_w12 (hdeg12_eq z1 hdz1) hm_res_w_none hmn1
    have hmate12 : IsV2Matching G12 mate12 := by
      dsimp only [mate12]
      cases hm2 : mv2_opt with
      | none => exact hm1_valid
      | some z2 =>
        obtain ⟨_, _, hzw2, hdz2, hmn2, huz2, hnz1⟩ := hmv2_prop z2 hm2
        have hm1_u : m_1 u12 = none := by
          dsimp only [m_1]
          cases hm1 : mv1_opt with
          | none => exact hm_res_u_none
          | some z1 =>
            have hzu1 : u12 ≠ z1 := fun h => (hmv1_prop z1 hm1).2.1 (congrArg (fun t : V12 => t.1.1) h).symm
            dsimp only [addMatchPair]
            rw [if_neg huw12, if_neg hzu1]
            exact hm_res_u_none
        have hm1_z2 : m_1 z2 = none := by
          dsimp only [m_1]
          cases hm1 : mv1_opt with
          | none => exact hmn2
          | some z1 =>
            have hwz2 : z2 ≠ w12 := fun h => hzw2 (congrArg (fun t : V12 => t.1.1) h)
            have hz12 : z2 ≠ z1 := (hnz1 z1 hm1).symm
            dsimp only [addMatchPair]
            rw [if_neg hwz2, if_neg hz12]
            exact hmn2
        exact isV2Matching_addMatchPair hm1_valid huz2 hdeg_u12 (hdeg12_eq z2 hdz2) hm1_u hm1_z2
    obtain ⟨c12, hc12, hsign12, hnbm12⟩ := ih12 σ12 mate12 hmate12
    have hsu : ¬ (∀ y, G12.Adj u12 y → c12 s(u12, y) = σ v1) := fun hall =>
      hsign12 u12 hdeg_u12 fun y hy => (hall y hy).trans (by simp [σ12, u12])
    have hsw : ¬ (∀ y, G12.Adj w12 y → c12 s(w12, y) = σ v2) := fun hall =>
      hsign12 w12 hdeg_w12 fun y hy => (hall y hy).trans (by simp [σ12, w12, huw.symm])
    have hsign_rest : ∀ z : V12, z.1.1 ≠ u → z.1.1 ≠ w → G12.degree z = 2 →
        ¬ (∀ y, G12.Adj z y → c12 s(z, y) = σ z.1.1) := fun z hzu hzw hz2 hall =>
      hsign12 z hz2 fun y hy => (hall y hy).trans (by simp [σ12, hzu, hzw])
    obtain ⟨c, hc, hagree, hsign, hcases⟩ :=
      signNoMono_twinC4_opp_sign_bichrom_agree hu4 hw4 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw σ hσ_eq
        c12 hc12 hsu hsw hsign_rest
    have hm12_of_res : ∀ x y : V12, m_res x = some y → mate12 x = some y := fun x y hres => by
      have hxu : x ≠ u12 := fun h => by rw [h, hm_res_u_none] at hres; cases hres
      have hxw : x ≠ w12 := fun h => by rw [h, hm_res_w_none] at hres; cases hres
      have hm1_eq : m_1 x = some y := by
        dsimp only [m_1]
        cases hm1 : mv1_opt with
        | none => exact hres
        | some z1 =>
          have hxz1 : x ≠ z1 := fun h => by rw [h, (hmv1_prop z1 hm1).2.2.2.2.1] at hres; cases hres
          dsimp only [addMatchPair]; rw [if_neg hxw, if_neg hxz1]; exact hres
      dsimp only [mate12]
      cases hm2 : mv2_opt with
      | none => exact hm1_eq
      | some z2 =>
        have hxz2 : x ≠ z2 := fun h => by rw [h, (hmv2_prop z2 hm2).2.2.2.2.1] at hres; cases hres
        dsimp only [addMatchPair]; rw [if_neg hxu, if_neg hxz2]; exact hm1_eq
    have hres_ok : ∀ p1 p2 : V, p1 ≠ v1 → p1 ≠ v2 → p2 ≠ v1 → p2 ≠ v2 → mate p1 = some p2 →
        ¬ ((∀ y : V, G.Adj p1 y → c s(p1, y) = opp2 (σ p1)) ∧
           (∀ y : V, G.Adj p2 y → c s(p2, y) = opp2 (σ p2))) := by
      intro p1 p2 hp11 hp12 hp21 hp22 hp ⟨hm_1, hm_2⟩
      have hp1u : p1 ≠ u := fun h => by have hd := (hmate p1 p2 hp).2.1; rw [h, hu4] at hd; omega
      have hp1w : p1 ≠ w := fun h => by have hd := (hmate p1 p2 hp).2.1; rw [h, hw4] at hd; omega
      have hp2u : p2 ≠ u := fun h => by have hd := (hmate p1 p2 hp).2.2.1; rw [h, hu4] at hd; omega
      have hp2w : p2 ≠ w := fun h => by have hd := (hmate p1 p2 hp).2.2.1; rw [h, hw4] at hd; omega
      let q1 : V12 := ⟨⟨p1, hp12⟩, fun h => hp11 (congrArg Subtype.val h)⟩
      let q2 : V12 := ⟨⟨p2, hp22⟩, fun h => hp21 (congrArg Subtype.val h)⟩
      have hrm : m_res q1 = some q2 := by
        dsimp only [m_res, liftOptionV12, q1, q2]
        rw [hp]; dsimp only; rw [dif_pos hp22, dif_pos (fun h => hp21 (congrArg Subtype.val h))]
      refine hnbm12 q1 q2 (hm12_of_res q1 q2 hrm) ⟨fun z hz => ?_, fun z hz => ?_⟩
      · refine (hagree q1 z).symm.trans ?_
        change c s(p1, z.1.1) = opp2 (if p1 = u then σ v1 else if p1 = w then σ v2 else σ p1)
        rw [if_neg hp1u, if_neg hp1w]; exact hm_1 z.1.1 hz
      · refine (hagree q2 z).symm.trans ?_
        change c s(p2, z.1.1) = opp2 (if p2 = u then σ v1 else if p2 = w then σ v2 else σ p2)
        rw [if_neg hp2u, if_neg hp2w]; exact hm_2 z.1.1 hz
    have hm12_w_of : ∀ q : V12, mv1_opt = some q → mate12 w12 = some q := fun q hmq => by
      dsimp only [mate12]
      have hmw1 : m_1 w12 = some q := by
        dsimp only [m_1]; rw [hmq]; dsimp only [addMatchPair]; rw [if_pos rfl]
      cases hm2 : mv2_opt with
      | none => exact hmw1
      | some z2 =>
        have hwz2 : w12 ≠ z2 := fun h => (hmv2_prop z2 hm2).2.2.1 (congrArg (fun t : V12 => t.1.1) h).symm
        dsimp only [addMatchPair]; rw [if_neg huw12.symm, if_neg hwz2]; exact hmw1
    have hm12_u_of : ∀ q : V12, mv2_opt = some q → mate12 u12 = some q := fun q hmq => by
      dsimp only [mate12]; rw [hmq]; dsimp only [addMatchPair]; rw [if_pos rfl]
    refine ⟨c, hc, hsign, fun p1 p2 hp ⟨hm_1, hm_2⟩ => ?_⟩
    rcases hcases with ⟨hbi1, hbi2⟩ | ⟨hbi1, hu_m⟩ | ⟨hbi2, hw_m⟩
    · by_cases hp11 : p1 = v1
      · rw [hp11] at hm_1; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hm_1
      · by_cases hp12 : p1 = v2
        · rw [hp12] at hm_1; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hm_1
        · by_cases hp21 : p2 = v1
          · rw [hp21] at hm_2; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hm_2
          · by_cases hp22 : p2 = v2
            · rw [hp22] at hm_2; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hm_2
            · exact hres_ok p1 p2 hp11 hp12 hp21 hp22 hp ⟨hm_1, hm_2⟩
    · by_cases hp11 : p1 = v1
      · rw [hp11] at hm_1; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hm_1
      · by_cases hp21 : p2 = v1
        · rw [hp21] at hm_2; exact not_mono_of_bichrom_p22 ⟨u, w, huv1.symm, hwv1.symm, hbi1⟩ (opp2 (σ v1)) hm_2
        · by_cases hp12 : p1 = v2
          · have hp' : mate v2 = some p2 := hp12 ▸ hp
            have hp2u : p2 ≠ u := fun h => by have hd := (hmate v2 p2 hp').2.2.1; rw [h, hu4] at hd; omega
            have hp2w : p2 ≠ w := fun h => by have hd := (hmate v2 p2 hp').2.2.1; rw [h, hw4] at hd; omega
            let q2 : V12 := ⟨⟨p2, (hmate v2 p2 hp').1.symm⟩, fun h => hp21 (congrArg Subtype.val h)⟩
            have hmv2_q2 : mv2_opt = some q2 := by
              dsimp only [mv2_opt, liftOptionV12, q2]
              rw [hp']; dsimp only; rw [dif_pos (hmate v2 p2 hp').1.symm, dif_pos (fun h => hp21 (congrArg Subtype.val h))]
            refine hnbm12 u12 q2 (hm12_u_of q2 hmv2_q2) ⟨fun z hz => ?_, fun z hz => ?_⟩
            · change _ = opp2 (if u12.1.1 = u then σ v1 else _); simp [u12]; exact hu_m z hz
            · refine (hagree q2 z).symm.trans ?_
              change c s(p2, z.1.1) = opp2 (if p2 = u then σ v1 else if p2 = w then σ v2 else σ p2)
              rw [if_neg hp2u, if_neg hp2w]; exact hm_2 z.1.1 hz
          · by_cases hp22 : p2 = v2
            · have hpback := (hmate p1 p2 hp).2.2.2
              have hp' : mate v2 = some p1 := hp22 ▸ hpback
              have hp1u : p1 ≠ u := fun h => by have hd := (hmate v2 p1 hp').2.2.1; rw [h, hu4] at hd; omega
              have hp1w : p1 ≠ w := fun h => by have hd := (hmate v2 p1 hp').2.2.1; rw [h, hw4] at hd; omega
              let q1 : V12 := ⟨⟨p1, hp12⟩, fun h => hp11 (congrArg Subtype.val h)⟩
              have hmv2_q1 : mv2_opt = some q1 := by
                dsimp only [mv2_opt, liftOptionV12, q1]
                rw [hp']; dsimp only; rw [dif_pos (show p1 ≠ v2 from hp12), dif_pos (fun h => hp11 (congrArg Subtype.val h))]
              refine hnbm12 u12 q1 (hm12_u_of q1 hmv2_q1) ⟨fun z hz => ?_, fun z hz => ?_⟩
              · change _ = opp2 (if u12.1.1 = u then σ v1 else _); simp [u12]; exact hu_m z hz
              · refine (hagree q1 z).symm.trans ?_
                change c s(p1, z.1.1) = opp2 (if p1 = u then σ v1 else if p1 = w then σ v2 else σ p1)
                rw [if_neg hp1u, if_neg hp1w]; exact hm_1 z.1.1 hz
            · exact hres_ok p1 p2 hp11 hp12 hp21 hp22 hp ⟨hm_1, hm_2⟩
    · by_cases hp12 : p1 = v2
      · rw [hp12] at hm_1; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hm_1
      · by_cases hp22 : p2 = v2
        · rw [hp22] at hm_2; exact not_mono_of_bichrom_p22 ⟨u, w, huv2.symm, hwv2.symm, hbi2⟩ (opp2 (σ v2)) hm_2
        · by_cases hp11 : p1 = v1
          · have hp' : mate v1 = some p2 := hp11 ▸ hp
            have hp2u : p2 ≠ u := fun h => by have hd := (hmate v1 p2 hp').2.2.1; rw [h, hu4] at hd; omega
            have hp2w : p2 ≠ w := fun h => by have hd := (hmate v1 p2 hp').2.2.1; rw [h, hw4] at hd; omega
            let q2 : V12 := ⟨⟨p2, hp22⟩, fun h => (hmate v1 p2 hp').1 (congrArg Subtype.val h).symm⟩
            have hmv1_q2 : mv1_opt = some q2 := by
              dsimp only [mv1_opt, liftOptionV12, q2]
              rw [hp']; dsimp only; rw [dif_pos (show p2 ≠ v2 from hp22), dif_pos (fun h => (hmate v1 p2 hp').1 (congrArg Subtype.val h).symm)]
            refine hnbm12 w12 q2 (hm12_w_of q2 hmv1_q2) ⟨fun z hz => ?_, fun z hz => ?_⟩
            · change _ = opp2 (if w12.1.1 = u then σ v1 else if w12.1.1 = w then σ v2 else _)
              simp [w12, huw.symm]; exact hw_m z hz
            · refine (hagree q2 z).symm.trans ?_
              change c s(p2, z.1.1) = opp2 (if p2 = u then σ v1 else if p2 = w then σ v2 else σ p2)
              rw [if_neg hp2u, if_neg hp2w]; exact hm_2 z.1.1 hz
          · by_cases hp21 : p2 = v1
            · have hpback := (hmate p1 p2 hp).2.2.2
              have hp' : mate v1 = some p1 := hp21 ▸ hpback
              have hp1u : p1 ≠ u := fun h => by have hd := (hmate v1 p1 hp').2.2.1; rw [h, hu4] at hd; omega
              have hp1w : p1 ≠ w := fun h => by have hd := (hmate v1 p1 hp').2.2.1; rw [h, hw4] at hd; omega
              let q1 : V12 := ⟨⟨p1, hp12⟩, fun h => hp11 (congrArg Subtype.val h)⟩
              have hmv1_q1 : mv1_opt = some q1 := by
                dsimp only [mv1_opt, liftOptionV12, q1]
                rw [hp']; dsimp only; rw [dif_pos (show p1 ≠ v2 from hp12), dif_pos (fun h => hp11 (congrArg Subtype.val h))]
              refine hnbm12 w12 q1 (hm12_w_of q1 hmv1_q1) ⟨fun z hz => ?_, fun z hz => ?_⟩
              · change _ = opp2 (if w12.1.1 = u then σ v1 else if w12.1.1 = w then σ v2 else _)
                simp [w12, huw.symm]; exact hw_m z hz
              · refine (hagree q1 z).symm.trans ?_
                change c s(p1, z.1.1) = opp2 (if p1 = u then σ v1 else if p1 = w then σ v2 else σ p1)
                rw [if_neg hp1u, if_neg hp1w]; exact hm_1 z.1.1 hz
            · exact hres_ok p1 p2 hp11 hp12 hp21 hp22 hp ⟨hm_1, hm_2⟩

end TwinC4SignMatchingClosure

section MasterReduction

/-- Single remaining inductive gap for `EvenDeg24SignMatchingNBMProp`: Non-Twin pivot (`w1 ≠ w2`). -/
def NonTwinSignMatchingStepProp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegenerate G 2 → IsEvenDeg24 G →
    (∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      m < n → IsDegenerate H 2 → IsEvenDeg24 H →
      ∀ (σH : Fin m → Fin 2) (mateH : Fin m → Option (Fin m)),
        IsV2Matching H mateH → ∃ cH : Sym2 (Fin m) → Fin 2, SatisfiesSignMatching H σH mateH cH) →
    ∀ (u v1 v2 w1 w2 : Fin n),
      G.degree u = 4 → G.degree v1 = 2 → G.degree v2 = 2 →
      G.Adj u v1 → G.Adj u v2 → v1 ≠ v2 → ¬ G.Adj v1 v2 →
      w1 ≠ u → G.Adj v1 w1 → (∀ z, G.Adj v1 z → z = u ∨ z = w1) →
      w2 ≠ u → G.Adj v2 w2 → (∀ z, G.Adj v2 z → z = u ∨ z = w2) →
      w1 ≠ w2 →
      ∀ (σ : Fin n → Fin 2) (mate : Fin n → Option (Fin n)),
        IsV2Matching G mate → ∃ c : Sym2 (Fin n) → Fin 2, SatisfiesSignMatching G σ mate c

theorem evenDeg24_signMatching_of_nontwin_step_core
    (hNT : NonTwinSignMatchingStepProp) :
    EvenDeg24SignMatchingNBMProp := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hdeg heven σ mate hmate
    classical
    have ih_U : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj],
        Fintype.card U < n → IsDegenerateV H 2 → IsEvenDeg24 H →
        ∀ (σU : U → Fin 2) (mateU : U → Option U), IsV2Matching H mateU →
        ∃ cU : Sym2 U → Fin 2, SatisfiesSignMatching H σU mateU cU := by
      intro U _ _ H _ hlt hdegH hevenH σU mateU hmateU
      let m := Fintype.card U
      let e : U ≃ Fin m := Fintype.equivFin U
      let Hm : SimpleGraph (Fin m) := H.comap e.symm
      have hadj : ∀ u1 u2, Hm.Adj (e u1) (e u2) ↔ H.Adj u1 u2 := fun u1 u2 => by simp [Hm]
      have hdegHm : IsDegenerate Hm 2 := isDegenerateV_map_equiv_p19 e H Hm hadj hdegH
      have hevenHm : IsEvenDeg24 Hm := fun y => by
        rw [← e.apply_symm_apply y, ← degree_map_equiv_p19 e H Hm hadj (e.symm y)]
        exact hevenH (e.symm y)
      let mateM : Fin m → Option (Fin m) := fun i => (mateU (e.symm i)).map e
      have hmateM : IsV2Matching Hm mateM := by
        intro i j hij
        dsimp only [mateM] at hij
        cases hm : mateU (e.symm i) with
        | none => simp [hm] at hij
        | some w =>
          rw [hm] at hij
          simp only [Option.map_some] at hij
          rcases Option.some.inj hij with rfl
          have hinfo := hmateU (e.symm i) w hm
          refine ⟨fun h => hinfo.1 (e.symm_apply_eq.mpr h),
            ?_, ?_, ?_⟩
          · rw [← e.apply_symm_apply i, ← degree_map_equiv_p19 e H Hm hadj (e.symm i)]; exact hinfo.2.1
          · rw [← degree_map_equiv_p19 e H Hm hadj w]; exact hinfo.2.2.1
          · dsimp only [mateM]; rw [e.symm_apply_apply, hinfo.2.2.2]; simp
      obtain ⟨cm, hcm, hsigm, hnbmm⟩ := ih m hlt Hm hdegHm hevenHm (fun i => σU (e.symm i)) mateM hmateM
      refine ⟨fun s => cm (Sym2.map e s), isLinearColoringV_map_equiv_p19 e H Hm hadj cm hcm,
        fun v hv2 hall => ?_, fun a b hab ⟨hma, hmb⟩ => ?_⟩
      · have hv_m : Hm.degree (e v) = 2 := by rw [← degree_map_equiv_p19 e H Hm hadj v]; exact hv2
        refine hsigm (e v) hv_m fun w hw => ?_
        rw [← e.apply_symm_apply w]
        have hHw : H.Adj v (e.symm w) := (hadj v (e.symm w)).mp (by simpa using hw)
        simpa using hall (e.symm w) hHw
      · have hme : mateM (e a) = some (e b) := by
          dsimp only [mateM]; rw [e.symm_apply_apply, hab]; simp
        refine hnbmm (e a) (e b) hme ⟨fun y hy => ?_, fun y hy => ?_⟩
        · rw [← e.apply_symm_apply y]
          have hHa : H.Adj a (e.symm y) := (hadj a (e.symm y)).mp (by simpa using hy)
          simpa using hma (e.symm y) hHa
        · rw [← e.apply_symm_apply y]
          have hHb : H.Adj b (e.symm y) := (hadj b (e.symm y)).mp (by simpa using hy)
          simpa using hmb (e.symm y) hHb
    by_cases hv4 : ∃ v : Fin n, G.degree v = 4
    · obtain ⟨u, v1, v2, hu4, hv1, hv2, huv1, huv2, h12⟩ :=
        exists_deg4_two_deg2_nbrs G hdeg heven hv4
      obtain ⟨a1, b1, ha1b1, h1a, h1b, ho1⟩ := exists_pair_of_degree_eq_two G hv1
      have h_ex1 : ∃ w1 : Fin n, w1 ≠ u ∧ G.Adj v1 w1 ∧ ∀ z, G.Adj v1 z → z = u ∨ z = w1 := by
        rcases (ho1 u).mp huv1.symm with rfl | rfl
        · exact ⟨b1, ha1b1.symm, h1b, fun z hz => (ho1 z).mp hz⟩
        · exact ⟨a1, ha1b1, h1a, fun z hz => ((ho1 z).mp hz).symm⟩
      obtain ⟨w1, hw1u, hv1w1, honly1⟩ := h_ex1
      obtain ⟨a2, b2, ha2b2, h2a, h2b, ho2⟩ := exists_pair_of_degree_eq_two G hv2
      have h_ex2 : ∃ w2 : Fin n, w2 ≠ u ∧ G.Adj v2 w2 ∧ ∀ z, G.Adj v2 z → z = u ∨ z = w2 := by
        rcases (ho2 u).mp huv2.symm with rfl | rfl
        · exact ⟨b2, ha2b2.symm, h2b, fun z hz => (ho2 z).mp hz⟩
        · exact ⟨a2, ha2b2, h2a, fun z hz => ((ho2 z).mp hz).symm⟩
      obtain ⟨w2, hw2u, hv2w2, honly2⟩ := h_ex2
      by_cases hv12_adj : G.Adj v1 v2
      · -- Case 1: K_3 pendant
        let V1 := {y : Fin n // y ≠ v2}
        let G1 := G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))
        let v1_1 : V1 := ⟨v1, hv12_adj.ne⟩
        let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
        let V12 := {x : V1 // x ≠ v1_1}
        have hlt12 : Fintype.card V12 < n := by
          have h1 := card_induce2_lt hv12_adj.ne
          have hc12 : Fintype.card V12 =
              Fintype.card {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, hv12_adj.ne⟩} :=
            Fintype.card_congr (Equiv.refl _)
          rw [Fintype.card_fin] at h1
          omega
        have hdeg12 : IsDegenerateV G12 2 := isDegenerateV_induce G1 (isDegenerateV_induce G hdeg _) _
        have honly1' : ∀ z, G.Adj v1 z → z = u ∨ z = v2 := by
          intro z hz
          rcases (ho1 u).mp huv1.symm with rfl | rfl <;> rcases (ho1 v2).mp hv12_adj with rfl | rfl
          · exact False.elim (huv2.ne rfl)
          · exact (ho1 z).mp hz
          · exact ((ho1 z).mp hz).symm
          · exact False.elim (huv2.ne rfl)
        have honly2' : ∀ z, G.Adj v2 z → z = u ∨ z = v1 := by
          intro z hz
          rcases (ho2 u).mp huv2.symm with rfl | rfl <;> rcases (ho2 v1).mp hv12_adj.symm with rfl | rfl
          · exact False.elim (huv1.ne rfl)
          · exact (ho2 z).mp hz
          · exact ((ho2 z).mp hz).symm
          · exact False.elim (huv1.ne rfl)
        have heven12 : IsEvenDeg24 G12 := fun z => by
          by_cases hzu : z.1.1 = u
          · have heq : z = ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ := Subtype.ext (Subtype.ext hzu)
            have hdeg_u12 : G12.degree ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ = 2 := by
              convert degree_induce2_eq_two G hv12_adj.ne huv1 huv2 hu4
            rw [heq, hdeg_u12]; exact Or.inl rfl
          · have hnot1 : ¬ G1.Adj z.1 v1_1 := fun hadj => by
              rcases honly1' z.1.1 hadj.symm with h | h <;> [exact hzu h; exact z.1.2 h]
            have hd1 : G12.degree z = G1.degree z.1 := degree_induce_ne_eq_of_not_adj G1 z.2 hnot1
            have hnot0 : ¬ G.Adj z.1.1 v2 := fun hadj => by
              rcases honly2' z.1.1 hadj.symm with h | h <;> [exact hzu h; exact z.2 (Subtype.ext h)]
            have hd0 : G1.degree z.1 = G.degree z.1.1 := degree_induce_ne_eq_of_not_adj G z.1.2 hnot0
            rw [hd1, hd0]; exact heven z.1.1
        exact signMatching_k3_pendant_extend hu4 hv1 hv2 huv1 huv2 hv12_adj
          (fun σ12 mate12 hm12 => ih_U G12 hlt12 hdeg12 heven12 σ12 mate12 hm12) σ mate hmate
      · by_cases hw12 : w1 = w2
        · subst hw12
          let w := w1
          rcases heven w with hw2 | hw4
          · -- Subcase 2a: C_4 pendant (`G.degree w = 2`)
            let V1 := {y : Fin n // y ≠ v2}
            let G1 := G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))
            let v1_1 : V1 := ⟨v1, h12⟩
            let V12 := {x : V1 // x ≠ v1_1}
            let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
            let w12 : V12 := ⟨⟨w, hv2w2.ne.symm⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
            let V123 := {z : V12 // z ≠ w12}
            let G123 := G12.induce ({z : V12 | z ≠ w12} : Set V12)
            have hlt123 : Fintype.card V123 < n := by
              have h1 := card_induce_ne_add_one w12
              have h2 := card_induce2_lt h12
              have hc123 : Fintype.card V123 =
                  Fintype.card {x : V12 // x ∈ ({z : V12 | z ≠ w12} : Set V12)} :=
                Fintype.card_congr (Equiv.refl _)
              have hc12 : Fintype.card V12 =
                  Fintype.card {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} :=
                Fintype.card_congr (Equiv.refl _)
              rw [Fintype.card_fin] at h2
              omega
            have hdeg123 : IsDegenerateV G123 2 :=
              isDegenerateV_induce G12 (isDegenerateV_induce G1 (isDegenerateV_induce G hdeg _) _) _
            have honlyw : ∀ z, G.Adj w z → z = v1 ∨ z = v2 := by
              obtain ⟨_, _, _, _, _, ho⟩ := exists_pair_of_degree_eq_two G hw2
              intro z hz
              rcases (ho v1).mp hv1w1.symm with rfl | rfl <;> rcases (ho v2).mp hv2w2.symm with rfl | rfl
              · exact False.elim (h12 rfl)
              · exact (ho z).mp hz
              · exact ((ho z).mp hz).symm
              · exact False.elim (h12 rfl)
            have heven123 : IsEvenDeg24 G123 := fun z => by
              have hnot2 : ¬ G12.Adj z.1 w12 := fun hadj => by
                rcases honlyw z.1.1.1 hadj.symm with h | h <;>
                  [exact z.1.2 (Subtype.ext h); exact z.1.1.2 h]
              have hd2 : G123.degree z = G12.degree z.1 := degree_induce_ne_eq_of_not_adj G12 z.2 hnot2
              by_cases hzu : z.1.1.1 = u
              · have heq : z.1 = ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ :=
                  Subtype.ext (Subtype.ext hzu)
                have hdeg_u12 : G12.degree ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ = 2 := by
                  convert degree_induce2_eq_two G h12 huv1 huv2 hu4
                rw [hd2, heq, hdeg_u12]; exact Or.inl rfl
              · have hnot1 : ¬ G1.Adj z.1.1 v1_1 := fun hadj => by
                  rcases honly1 z.1.1.1 hadj.symm with h | h <;>
                    [exact hzu h; exact z.2 (Subtype.ext (Subtype.ext h))]
                have hd1 : G12.degree z.1 = G1.degree z.1.1 := degree_induce_ne_eq_of_not_adj G1 z.1.2 hnot1
                have hnot0 : ¬ G.Adj z.1.1.1 v2 := fun hadj => by
                  rcases honly2 z.1.1.1 hadj.symm with h | h <;>
                    [exact hzu h; exact z.2 (Subtype.ext (Subtype.ext h))]
                have hd0 : G1.degree z.1.1 = G.degree z.1.1.1 := degree_induce_ne_eq_of_not_adj G z.1.1.2 hnot0
                rw [hd2, hd1, hd0]; exact heven z.1.1.1
            exact signMatching_c4_pendant_extend hu4 hw2 hv1 hv2 huv1 hv1w1.symm huv2 hv2w2.symm h12 hw1u.symm
              (fun σ123 mate123 hm123 => ih_U G123 hlt123 hdeg123 heven123 σ123 mate123 hm123) σ mate hmate
          · -- Subcase 2b: Twin-C_4 (`G.degree w = 4`)
            let V1 := {y : Fin n // y ≠ v2}
            let G1 := G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))
            let v1_1 : V1 := ⟨v1, h12⟩
            let V12 := {x : V1 // x ≠ v1_1}
            let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
            let u12 : V12 := ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩
            let w12 : V12 := ⟨⟨w, hv2w2.ne.symm⟩, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
            have hlt12 : Fintype.card V12 < n := by
              have h1 := card_induce2_lt h12
              have hc12 : Fintype.card V12 =
                  Fintype.card {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} :=
                Fintype.card_congr (Equiv.refl _)
              rw [Fintype.card_fin] at h1
              omega
            have hdeg12 : IsDegenerateV G12 2 := isDegenerateV_induce G1 (isDegenerateV_induce G hdeg _) _
            have hdu : G12.degree u12 = 2 := by
              convert degree_induce2_eq_two G h12 huv1 huv2 hu4
            have hdw : G12.degree w12 = 2 := by
              convert degree_induce2_eq_two G h12 hv1w1.symm hv2w2.symm hw4
            have heven12 : IsEvenDeg24 G12 := fun z => by
              by_cases hzu : z.1.1 = u
              · have heq : z = u12 := Subtype.ext (Subtype.ext hzu)
                rw [heq, hdu]; exact Or.inl rfl
              · by_cases hzw : z.1.1 = w
                · have heq : z = w12 := Subtype.ext (Subtype.ext hzw)
                  rw [heq, hdw]; exact Or.inl rfl
                · have hnot1 : ¬ G1.Adj z.1 v1_1 := fun hadj => by
                    rcases honly1 z.1.1 hadj.symm with h | h <;> [exact hzu h; exact hzw h]
                  have hd1 : G12.degree z = G1.degree z.1 := degree_induce_ne_eq_of_not_adj G1 z.2 hnot1
                  have hnot0 : ¬ G.Adj z.1.1 v2 := fun hadj => by
                    rcases honly2 z.1.1 hadj.symm with h | h <;> [exact hzu h; exact hzw h]
                  have hd0 : G1.degree z.1 = G.degree z.1.1 := degree_induce_ne_eq_of_not_adj G z.1.2 hnot0
                  rw [hd1, hd0]; exact heven z.1.1
            exact signMatching_twinC4_extend hu4 hw4 hv1 hv2 huv1 hv1w1.symm huv2 hv2w2.symm h12 hw1u.symm
              (fun σ12 mate12 hm12 => ih_U G12 hlt12 hdeg12 heven12 σ12 mate12 hm12) σ mate hmate
        · -- Case 3: Non-Twin pivot (`w1 ≠ w2`)
          exact hNT n G hdeg heven
            (fun m H _ hlt hdegH hevenH σH mateH hmH => ih m hlt H hdegH hevenH σH mateH hmH)
            u v1 v2 w1 w2 hu4 hv1 hv2 huv1 huv2 h12 hv12_adj hw1u hv1w1 honly1 hw2u hv2w2 honly2 hw12
            σ mate hmate
    · push Not at hv4
      have hall2 : ∀ v : Fin n, G.degree v = 2 := fun v => (heven v).resolve_right (hv4 v)
      exact signMatching_of_all_deg2 G hall2 σ mate hmate

theorem main_of_signMatching_nontwin_step_core
    (hNT : NonTwinSignMatchingStepProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_evenDeg24_signMatching_core (evenDeg24_signMatching_of_nontwin_step_core hNT)

end MasterReduction

end Arxiv200706066Even24SignMatchingCore
