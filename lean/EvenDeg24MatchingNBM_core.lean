import EvenDeg24SignMatching_core

/-!
Phase 23 Milestone 23.1 -- Unconditional `EvenDeg24MatchingNBMProp` Closures (`sigma`-free)
& Sharp Conflict-Graph Cliff (`EvenDeg24MatchingNBM_core`):

1. `IsMonoAt`, `SatisfiesMatchingNBM`, `EvenDeg24MatchingNBMProp`, & unconditional reductions
   to `EvenDeg24SignMatchingNBMProp` and `OMA.S_arxiv_2007_06066.main`.
2. Sharp Conflict-Graph Cliff (pure kernel proofs, no external SAT or native evaluation):
   - `exists_twoReg_disjointK4_no_nbm`: `4 x C_3` on `Fin 12` fails `DisjointK4` (`Delta(F) = 3`).
   - `exists_twoReg_delta2_conflict_no_nbm`: `7 x C_3` on `Fin 21` fails a `Delta(F) = 2` bipartite
     conflict graph (`4 C_4 + P_3 + K_2`, matching Szabo-Tardos).
3. Five unconditional `sigma`-free inductive closures of `EvenDeg24MatchingNBMProp`:
   - `matchingNBM_of_all_deg2` (`2`-regular base via `signMatching_of_all_deg2`)
   - `matchingNBM_adj_v2_extend` (isolated `C_3`, `K_3` pendant, and `P_4` contraction `a-v1-v2-b`)
   - `matchingNBM_twinC4_extend` (full Twin-`C_4` closure via `G \ {v1, v2}` + `{u, w}`)
   - `matchingNBM_degR0_extend` (`deg_R(u) = 0` pivot closure via 3-vertex contraction + `{p1, p2}`)
   - `matchingNBM_nontwin_no_ext_extend` (Non-Twin pivot without external mates via `H*` + `{u, v*}`)
4. Priority Master Reduction (`NonTwinExtMatchingStepProp`,
   `evenDeg24_matchingNBM_of_nontwin_ext_step_core`, `main_of_matchingNBM_nontwin_ext_step_core`):
   unconditionally reduces `OMA.S_arxiv_2007_06066.main` to Non-Twin pivots with external mates in
   `V_2`-independent Twin-`C_4`-free graphs with `deg_R(v) >= 1` for all `v in V_4`.
-/

namespace Arxiv200706066Even24MatchingNBMCore

open SimpleGraph Finset OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElim Arxiv200706066MinElimCore Arxiv200706066Sparse23Core Arxiv200706066Even24MinCECore
  Arxiv200706066Even24PivotCore Arxiv200706066Even24SignExtCore
  Arxiv200706066Even24BaseCore Arxiv200706066Even24UnivCore Arxiv200706066Even24Univ
  Arxiv200706066Even24GapBaseCore Arxiv200706066Even24GapBase
  Arxiv200706066Even24SignBi2ExtCore Arxiv200706066Even24SignBi2Ext
  Arxiv200706066Even24SignMatchingCore

section DefinitionsAndReductions

/-- Vertex `v` is monochromatic in graph `G` under `2`-coloring `c`. -/
def IsMonoAt {V : Type} (G : SimpleGraph V) (c : Sym2 V → Fin 2) (v : V) : Prop :=
  ∃ a : Fin 2, ∀ y : V, G.Adj v y → c s(v, y) = a

/-- Pure `sigma`-free `2`-LF + matching-not-both-monochromatic predicate. -/
def SatisfiesMatchingNBM {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (mate : V → Option V) (c : Sym2 V → Fin 2) : Prop :=
  IsLinearColoringV G c ∧
  ∀ a b : V, mate a = some b → ¬ (IsMonoAt G c a ∧ IsMonoAt G c b)

/-- Universal `MatchingNotBothMono` invariant on `2`-degenerate `{2, 4}`-regular graphs. -/
def EvenDeg24MatchingNBMProp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegenerate G 2 → IsEvenDeg24 G →
    ∀ (mate : Fin n → Option (Fin n)),
      IsV2Matching G mate → ∃ c : Sym2 (Fin n) → Fin 2, SatisfiesMatchingNBM G mate c

theorem evenDeg24_matchingNBM_of_signMatching_core (hSM : EvenDeg24SignMatchingNBMProp) :
    EvenDeg24MatchingNBMProp := by
  intro n G _ hdeg heven mate hmate
  obtain ⟨c, hc, hsign, hnbm⟩ := hSM n G hdeg heven (fun _ => 0) mate hmate
  refine ⟨c, hc, fun a b hab ⟨⟨ca, hca⟩, ⟨cb, hcb⟩⟩ => ?_⟩
  have hinfo := hmate a b hab
  have hca_eq : ca = opp2 0 := fin2_ne_iff_eq_opp2.mp fun h0 =>
    hsign a hinfo.2.1 (fun y hy => (hca y hy).trans h0)
  have hcb_eq : cb = opp2 0 := fin2_ne_iff_eq_opp2.mp fun h0 =>
    hsign b hinfo.2.2.1 (fun y hy => (hcb y hy).trans h0)
  exact hnbm a b hab ⟨fun y hy => (hca y hy).trans hca_eq, fun y hy => (hcb y hy).trans hcb_eq⟩

theorem main_of_evenDeg24_matchingNBM_core (hMN : EvenDeg24MatchingNBMProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 := by
  refine main_of_evenDeg24 ?_
  intro n G _ hdeg heven
  obtain ⟨c, hc, _⟩ := hMN n G hdeg heven (fun _ => none) (fun _ _ h => by cases h)
  exact ⟨c, hc⟩

lemma not_isMonoAt_of_bichrom_p23 {V : Type} {G : SimpleGraph V} {c : Sym2 V → Fin 2} {v : V}
    (hbi : ∃ y1 y2 : V, G.Adj v y1 ∧ G.Adj v y2 ∧ c s(v, y1) ≠ c s(v, y2)) :
    ¬ IsMonoAt G c v := fun ⟨a, hall⟩ => by
  obtain ⟨y1, y2, hy1, hy2, hne⟩ := hbi
  exact hne ((hall y1 hy1).trans (hall y2 hy2).symm)

lemma isMonoAt_of_deg_eq_two_same {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : Sym2 V → Fin 2} {v y1 y2 : V}
    (_hne : y1 ≠ y2) (hy1 : G.Adj v y1) (hy2 : G.Adj v y2)
    (honly : ∀ z : V, G.Adj v z → z = y1 ∨ z = y2)
    (hcol : c s(v, y1) = c s(v, y2)) :
    IsMonoAt G c v :=
  ⟨c s(v, y1), fun z hz => by
    rcases honly z hz with rfl | rfl
    · rfl
    · exact hcol.symm⟩

private lemma walk_first_edge_adj_p23 {W : Type} {H : SimpleGraph W} {a b : W}
    (w : H.Walk a b) (hne : a ≠ b) :
    ∃ y ∈ w.support, H.Adj a y ∧ s(a, y) ∈ w.edges := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons hadj r => exact ⟨_, List.mem_cons_of_mem _ (Walk.start_mem_support r), hadj, by simp⟩

private lemma trail_two_adj_mid_p23 {W : Type} {H : SimpleGraph W} :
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
      obtain ⟨y2, hy2_r, hcy2, hed2⟩ := walk_first_edge_adj_p23 r hxb
      have hnodup : s(a, x) ∉ r.edges := (List.nodup_cons.mp hw.edges_nodup).1
      have hne12 : a ≠ y2 := by
        intro heq
        subst heq
        rw [Sym2.eq_swap] at hed2
        exact hnodup hed2
      exact ⟨a, y2, by simp, List.mem_cons_of_mem _ hy2_r, hne12, hadj.symm, hcy2⟩
    · obtain ⟨y1, y2, hy1, hy2, h12, ha1, ha2⟩ := ih hw.of_cons x hx_r hxc hxb
      exact ⟨y1, y2, List.mem_cons_of_mem _ hy1, List.mem_cons_of_mem _ hy2, h12, ha1, ha2⟩

private lemma isCycle_two_adj_in_support_p23 {W : Type} {H : SimpleGraph W} {z0 : W}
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
      obtain ⟨y2, hy2_rev, hzy2, hed2⟩ := walk_first_edge_adj_p23 q.reverse hcz.symm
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
        obtain ⟨y2, hy2_q, hcy2, hed2⟩ := walk_first_edge_adj_p23 q hcz
        have hnodup : s(z0, x) ∉ q.edges := (List.nodup_cons.mp htr.edges_nodup).1
        have hne : z0 ≠ y2 := by
          intro heq
          subst heq
          rw [Sym2.eq_swap] at hed2
          exact hnodup hed2
        exact ⟨z0, y2, by simp, List.mem_cons_of_mem _ hy2_q, hne, hadj.symm, hcy2⟩
      · obtain ⟨y1, y2, hy1, hy2, h12, ha1, ha2⟩ :=
          trail_two_adj_mid_p23 q htr.of_cons x hxq hxc hxz0
        exact ⟨y1, y2, List.mem_cons_of_mem _ hy1, List.mem_cons_of_mem _ hy2, h12, ha1, ha2⟩

private lemma exists_liftSubgraphWalk_p23 {W : Type} {H1 : SimpleGraph W} {S : Set W}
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

private lemma not_reachable_isolated_edge_p23 {W : Type} {H : SimpleGraph W}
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

private lemma exists_walk_avoiding_deg_le_one_p23 {W : Type} {H : SimpleGraph W} {v : W}
    (hv1 : ∀ x y : W, H.Adj v x → H.Adj v y → x = y) :
    ∀ (k : ℕ) {a b : W} (q : H.Walk a b), q.length ≤ k → a ≠ v → b ≠ v →
    ∃ q' : H.Walk a b, ∀ z ∈ q'.support, z ≠ v := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b q hlen ha hb
    cases q with
    | nil =>
      refine ⟨.nil, fun z hz => ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ ha
    | @cons a c b hac r =>
      by_cases hcv : c = v
      · subst hcv
        cases r with
        | nil => exact False.elim (hb rfl)
        | @cons _ d b hvd s =>
          have had : a = d := hv1 a d hac.symm hvd
          subst had
          have hslen : s.length < k := by simp only [Walk.length_cons] at hlen; omega
          exact ih s.length hslen s (le_refl _) ha hb
      · have hrlen : r.length < k := by simp only [Walk.length_cons] at hlen; omega
        obtain ⟨r', hr'⟩ := ih r.length hrlen r (le_refl _) hcv hb
        refine ⟨Walk.cons hac r', fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact ha
        · exact hr' z hzr

private lemma not_reachable_of_deg_le_one_lift_p23 {W : Type} {H1 H2 : SimpleGraph W}
    {v a b : W} (hva : a ≠ v) (hvb : b ≠ v)
    (hv1 : ∀ x y : W, H1.Adj v x → H1.Adj v y → x = y)
    (hoff : ∀ x y : W, x ≠ v → y ≠ v → H1.Adj x y → H2.Adj x y)
    (hnr : ¬ H2.Reachable a b) :
    ¬ H1.Reachable a b := fun ⟨q⟩ => by
  obtain ⟨q', hq'⟩ := exists_walk_avoiding_deg_le_one_p23 hv1 q.length q (le_refl _) hva hvb
  have hwalk2 : ∀ {x y : W} (p : H1.Walk x y), (∀ z ∈ p.support, z ≠ v) → H2.Walk x y := by
    intro x y p
    induction p with
    | nil => intro _; exact .nil
    | @cons x z y hxz r ih =>
      intro hsupp
      have hx : x ≠ v := hsupp x (Walk.start_mem_support _)
      have hz : z ≠ v := hsupp z (List.mem_cons_of_mem _ (Walk.start_mem_support r))
      exact .cons (hoff x z hx hz hxz) (ih fun w hw => hsupp w (List.mem_cons_of_mem _ hw))
  exact hnr ⟨hwalk2 q' hq'⟩

private lemma not_reachable_of_deg_le_one_subtype_p23 {W : Type} {H1 : SimpleGraph W}
    {v a b : W} (hva : a ≠ v) (hvb : b ≠ v)
    (hv1 : ∀ x y : W, H1.Adj v x → H1.Adj v y → x = y)
    {H2 : SimpleGraph {x : W // x ≠ v}}
    (hoff : ∀ (x y : W) (hx : x ≠ v) (hy : y ≠ v), H1.Adj x y → H2.Adj ⟨x, hx⟩ ⟨y, hy⟩)
    (hnr : ¬ H2.Reachable ⟨a, hva⟩ ⟨b, hvb⟩) :
    ¬ H1.Reachable a b := fun ⟨q⟩ => by
  obtain ⟨q', hq'⟩ := exists_walk_avoiding_deg_le_one_p23 hv1 q.length q (le_refl _) hva hvb
  have hwalk2 : ∀ {x y : W} (p : H1.Walk x y) (hx : x ≠ v) (hy : y ≠ v),
      (∀ z ∈ p.support, z ≠ v) → H2.Walk ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y p
    induction p with
    | nil => intro hx hy _; exact .nil
    | @cons x z y hxz r ih =>
      intro hx hy hsupp
      have hz : z ≠ v := hsupp z (List.mem_cons_of_mem _ (Walk.start_mem_support r))
      exact .cons (hoff x z hx hz hxz) (ih hz hy fun w hw => hsupp w (List.mem_cons_of_mem _ hw))
  exact hnr ⟨hwalk2 q' hva hvb hq'⟩

private def addMatchPair_p23 {W : Type} [DecidableEq W]
    (m : W → Option W) (a b : W) : W → Option W := fun x =>
  if x = a then some b else if x = b then some a else m x

private lemma isV2Matching_addMatchPair_p23 {W : Type} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {m : W → Option W} (hm : IsV2Matching H m)
    {a b : W} (hab : a ≠ b) (ha2 : H.degree a = 2) (hb2 : H.degree b = 2)
    (hma : m a = none) (hmb : m b = none) :
    IsV2Matching H (addMatchPair_p23 m a b) := by
  intro x y hxy
  dsimp only [addMatchPair_p23] at hxy ⊢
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

private def restrictMatch_p23 {V : Type} (S : Set V) [DecidablePred (· ∈ S)]
    (mate : V → Option V) (x : {y : V // y ∈ S}) : Option {y : V // y ∈ S} :=
  match mate x.1 with
  | none => none
  | some w => if hw : w ∈ S then some ⟨w, hw⟩ else none

private lemma restrictMatch_eq_some_p23 {V : Type} {S : Set V} [DecidablePred (· ∈ S)]
    {mate : V → Option V} {x y : {y : V // y ∈ S}}
    (h : restrictMatch_p23 S mate x = some y) : mate x.1 = some y.1 := by
  dsimp only [restrictMatch_p23] at h
  cases hm : mate x.1 with
  | none => simp [hm] at h
  | some w =>
    rw [hm] at h
    dsimp only at h
    by_cases hw : w ∈ S
    · rw [dif_pos hw] at h
      rcases Option.some.inj h with rfl
      rfl
    · rw [dif_neg hw] at h; cases h

private lemma fin2_cases_eq (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma restrictMatch_none_of_ext_p23 {V : Type} {S : Set V} [DecidablePred (· ∈ S)]
    {mate : V → Option V} {x : {y : V // y ∈ S}} {w : V}
    (hx : mate x.1 = some w) (hw : w ∉ S) :
    restrictMatch_p23 S mate x = none := by
  dsimp only [restrictMatch_p23]
  rw [hx]; dsimp only; exact dif_neg hw

private lemma three_elem_eq_other {V : Type} {a b d x0 x1 x2 z : V}
    (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx12 : x1 ≠ x2)
    (hx0 : x0 = a ∨ x0 = b ∨ x0 = d) (hx1 : x1 = a ∨ x1 = b ∨ x1 = d)
    (hx2 : x2 = a ∨ x2 = b ∨ x2 = d) (hz : z = a ∨ z = b ∨ z = d)
    (hz1 : z ≠ x1) (hz2 : z ≠ x2) : z = x0 := by
  rcases hx0 with rfl | rfl | rfl <;> rcases hx1 with p1 | p1 | p1 <;>
    rcases hx2 with p2 | p2 | p2 <;> rcases hz with rfl | rfl | rfl <;>
    first | rfl | exact False.elim (hx01 p1.symm) | exact False.elim (hx02 p2.symm) |
      exact False.elim (hx12 (p1.trans p2.symm)) | exact False.elim (hz1 p1.symm) |
      exact False.elim (hz2 p2.symm)

private lemma isV2Matching_restrictMatch_p23 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [DecidablePred (· ∈ S)] [Fintype {y : V // y ∈ S}] [DecidableEq {y : V // y ∈ S}]
    {H : SimpleGraph {y : V // y ∈ S}} [DecidableRel H.Adj]
    {mate : V → Option V} (hmate : IsV2Matching G mate)
    (hdeg : ∀ x : {y : V // y ∈ S}, G.degree x.1 = 2 → H.degree x = 2) :
    IsV2Matching H (restrictMatch_p23 S mate) := by
  intro x y hxy
  have hmx := restrictMatch_eq_some_p23 hxy
  have hinfo := hmate x.1 y.1 hmx
  refine ⟨fun h => hinfo.1 (congrArg Subtype.val h), hdeg x hinfo.2.1, hdeg y hinfo.2.2.1, ?_⟩
  dsimp only [restrictMatch_p23]
  rw [hinfo.2.2.2]
  dsimp only
  rw [dif_pos x.2]

private lemma nbm_finish_pair_p23 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {mate : V → Option V} (hmate : IsV2Matching G mate)
    {c : Sym2 V → Fin 2} {v1 v2 : V}
    (hv1_ok : ∀ z : V, mate v1 = some z → z = v2 → ¬ (IsMonoAt G c v1 ∧ IsMonoAt G c v2))
    (hv1_ext : ∀ z : V, z ≠ v2 → mate v1 = some z → ¬ (IsMonoAt G c v1 ∧ IsMonoAt G c z))
    (hv2_ext : ∀ z : V, z ≠ v1 → mate v2 = some z → ¬ (IsMonoAt G c v2 ∧ IsMonoAt G c z))
    (hother : ∀ a b : V, a ≠ v1 → a ≠ v2 → b ≠ v1 → b ≠ v2 → mate a = some b →
      ¬ (IsMonoAt G c a ∧ IsMonoAt G c b)) :
    ∀ a b : V, mate a = some b → ¬ (IsMonoAt G c a ∧ IsMonoAt G c b) := by
  intro a b hab hmono
  by_cases ha1 : a = v1
  · subst ha1
    by_cases hb2 : b = v2
    · subst hb2; exact hv1_ok b hab rfl hmono
    · exact hv1_ext b hb2 hab hmono
  · by_cases ha2 : a = v2
    · by_cases hb1 : b = v1
      · have hm' : mate v1 = some v2 := by rw [← hb1, ← ha2]; exact (hmate a b hab).2.2.2
        exact hv1_ok v2 hm' rfl ⟨hb1 ▸ hmono.2, ha2 ▸ hmono.1⟩
      · exact hv2_ext b hb1 (ha2 ▸ hab) ⟨ha2 ▸ hmono.1, hmono.2⟩
    · by_cases hb1 : b = v1
      · exact hv1_ext a ha2 (hb1 ▸ (hmate a b hab).2.2.2) ⟨hb1 ▸ hmono.2, hmono.1⟩
      · by_cases hb2 : b = v2
        · exact hv2_ext a ha1 (hb2 ▸ (hmate a b hab).2.2.2) ⟨hb2 ▸ hmono.2, hmono.1⟩
        · exact hother a b ha1 ha2 hb1 hb2 hab hmono

end DefinitionsAndReductions

section SharpConflictCliff

/-- Disjoint union of `k` triangles on `Fin (3 * k)`. -/
def triGraph (k : ℕ) : SimpleGraph (Fin (3 * k)) where
  Adj i j := i.1 / 3 = j.1 / 3 ∧ i ≠ j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance instDecidableRelTriGraph (k : ℕ) : DecidableRel (triGraph k).Adj := fun i j =>
  decidable_of_iff (i.1 / 3 = j.1 / 3 ∧ i ≠ j) Iff.rfl

lemma triGraph_degree (k : ℕ) (v : Fin (3 * k)) : (triGraph k).degree v = 2 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let q := v.1 / 3
  let r := v.1 % 3
  have hdiv : v.1 = 3 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  let v0 : Fin (3 * k) := ⟨3 * q, by omega⟩
  let v1 : Fin (3 * k) := ⟨3 * q + 1, by omega⟩
  let v2 : Fin (3 * k) := ⟨3 * q + 2, by omega⟩
  have hmem_iff : ∀ w : Fin (3 * k), w ∈ (triGraph k).neighborFinset v ↔
      w.1 / 3 = q ∧ w ≠ v := fun w => by
    rw [mem_neighborFinset]
    change (v.1 / 3 = w.1 / 3 ∧ v ≠ w) ↔ w.1 / 3 = q ∧ w ≠ v
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  have hthree : ∀ w : Fin (3 * k), w.1 / 3 = q → w = v0 ∨ w = v1 ∨ w = v2 := fun w hw => by
    have hcases : w.1 = 3 * q ∨ w.1 = 3 * q + 1 ∨ w.1 = 3 * q + 2 := by omega
    rcases hcases with hw0 | hw1 | hw2
    · exact Or.inl (Fin.ext hw0)
    · exact Or.inr (Or.inl (Fin.ext hw1))
    · exact Or.inr (Or.inr (Fin.ext hw2))
  rcases hr with hr0 | hr1 | hr2
  · have hv0 : v = v0 := Fin.ext (by dsimp [v0]; omega)
    have h12 : v1 ≠ v2 := fun h => by have := congrArg Fin.val h; dsimp [v1, v2] at this; omega
    have hset : (triGraph k).neighborFinset v = {v1, v2} := by
      ext w
      rw [hmem_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hnv⟩
        rcases hthree w hq with rfl | rfl | rfl
        · exact False.elim (hnv hv0.symm)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨by dsimp [v1]; omega, fun h => by rw [hv0] at h; have := congrArg Fin.val h; simp [v1, v0] at this⟩
        · exact ⟨by dsimp [v2]; omega, fun h => by rw [hv0] at h; have := congrArg Fin.val h; simp [v2, v0] at this⟩
    rw [hset, Finset.card_pair h12]
  · have hv1 : v = v1 := Fin.ext (by dsimp [v1]; omega)
    have h02 : v0 ≠ v2 := fun h => by have := congrArg Fin.val h; dsimp [v0, v2] at this; omega
    have hset : (triGraph k).neighborFinset v = {v0, v2} := by
      ext w
      rw [hmem_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hnv⟩
        rcases hthree w hq with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (hnv hv1.symm)
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨by dsimp [v0]; omega, fun h => by rw [hv1] at h; have := congrArg Fin.val h; simp [v0, v1] at this⟩
        · exact ⟨by dsimp [v2]; omega, fun h => by rw [hv1] at h; have := congrArg Fin.val h; simp [v2, v1] at this⟩
    rw [hset, Finset.card_pair h02]
  · have hv2 : v = v2 := Fin.ext (by dsimp [v2]; omega)
    have h01 : v0 ≠ v1 := fun h => by have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
    have hset : (triGraph k).neighborFinset v = {v0, v1} := by
      ext w
      rw [hmem_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hnv⟩
        rcases hthree w hq with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hnv hv2.symm)
      · rintro (rfl | rfl)
        · exact ⟨by dsimp [v0]; omega, fun h => by rw [hv2] at h; have := congrArg Fin.val h; simp [v0, v2] at this⟩
        · exact ⟨by dsimp [v1]; omega, fun h => by rw [hv2] at h; have := congrArg Fin.val h; simp [v1, v2] at this⟩
    rw [hset, Finset.card_pair h01]

lemma triGraph_isDegenerate (k : ℕ) : IsDegenerate (triGraph k) 2 := by
  intro s hs
  obtain ⟨v, hv⟩ := hs
  refine ⟨v, hv, ?_⟩
  have hsub : s.filter ((triGraph k).Adj v) ⊆ (triGraph k).neighborFinset v := fun w hw => by
    rw [Finset.mem_filter] at hw
    exact (mem_neighborFinset _ _ _).mpr hw.2
  have hcard := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, triGraph_degree] at hcard
  exact hcard

lemma exists_mono_on_isolated_triangle {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b d : V} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha_b : G.Adj a b) (hb_d : G.Adj b d) (ha_d : G.Adj a d)
    (ha_only : ∀ w, G.Adj a w → w = b ∨ w = d)
    (hb_only : ∀ w, G.Adj b w → w = a ∨ w = d)
    (hd_only : ∀ w, G.Adj d w → w = a ∨ w = b)
    {c : Sym2 V → Fin 2} (hc : IsLinearColoringV G c) :
    IsMonoAt G c a ∨ IsMonoAt G c b ∨ IsMonoAt G c d := by
  have no_tri_mono : ∀ col : Fin 2,
      ¬ (c s(a, b) = col ∧ c s(b, d) = col ∧ c s(a, d) = col) := by
    intro col ⟨h1, h2, h3⟩
    let C := colorClassV G c col
    have e1 : C.Adj a b := (colorClassV_adj _ _ _ _ _).mpr ⟨ha_b, h1⟩
    have e2 : C.Adj b d := (colorClassV_adj _ _ _ _ _).mpr ⟨hb_d, h2⟩
    have e3 : C.Adj d a := (colorClassV_adj _ _ _ _ _).mpr ⟨ha_d.symm, by rw [Sym2.eq_swap]; exact h3⟩
    let w : C.Walk a a := Walk.cons e1 (Walk.cons e2 (Walk.cons e3 .nil))
    have hw_cyc : w.IsCycle := by
      rw [Walk.isCycle_def, Walk.isTrail_def]
      refine ⟨?_, by simp [w], ?_⟩
      · simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases h with h | h <;> rw [Sym2.eq_iff] at h
          · rcases h with ⟨h1', _⟩ | ⟨h1', _⟩ <;> [exact hab h1'; exact had h1']
          · rcases h with ⟨h1', _⟩ | ⟨_, h2'⟩ <;> [exact had h1'; exact hbd h2']
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1', _⟩ | ⟨h1', _⟩ <;> [exact hbd h1'; exact hab h1'.symm]
      · simp only [w, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hbd, hab.symm⟩, had.symm⟩
    exact (hc col).1 w hw_cyc
  rcases fin2_cases_eq (c s(a, b)) with h1 | h1 <;>
    rcases fin2_cases_eq (c s(b, d)) with h2 | h2 <;>
    rcases fin2_cases_eq (c s(a, d)) with h3 | h3
  · exact False.elim (no_tri_mono 0 ⟨h1, h2, h3⟩)
  · right; left; exact isMonoAt_of_deg_eq_two_same had ha_b.symm hb_d hb_only (by rw [Sym2.eq_swap, h1, h2])
  · left; exact isMonoAt_of_deg_eq_two_same hbd ha_b ha_d ha_only (by rw [h1, h3])
  · right; right; exact isMonoAt_of_deg_eq_two_same hab ha_d.symm hb_d.symm hd_only (by rw [Sym2.eq_swap, h3, Sym2.eq_swap, h2])
  · right; right; exact isMonoAt_of_deg_eq_two_same hab ha_d.symm hb_d.symm hd_only (by rw [Sym2.eq_swap, h3, Sym2.eq_swap, h2])
  · left; exact isMonoAt_of_deg_eq_two_same hbd ha_b ha_d ha_only (by rw [h1, h3])
  · right; left; exact isMonoAt_of_deg_eq_two_same had ha_b.symm hb_d hb_only (by rw [Sym2.eq_swap, h1, h2])
  · exact False.elim (no_tri_mono 1 ⟨h1, h2, h3⟩)

private lemma triGraph_iso_mono {k : ℕ} (t : Fin k) {c : Sym2 (Fin (3 * k)) → Fin 2}
    (hc : IsLinearColoringV (triGraph k) c) :
    ∃ v : Fin (3 * k), v.1 / 3 = t.1 ∧ IsMonoAt (triGraph k) c v := by
  let a : Fin (3 * k) := ⟨3 * t.1, by omega⟩
  let b : Fin (3 * k) := ⟨3 * t.1 + 1, by omega⟩
  let d : Fin (3 * k) := ⟨3 * t.1 + 2, by omega⟩
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have had : a ≠ d := fun h => by have := congrArg Fin.val h; dsimp [a, d] at this; omega
  have hbd : b ≠ d := fun h => by have := congrArg Fin.val h; dsimp [b, d] at this; omega
  have ha_b : (triGraph k).Adj a b := show a.1 / 3 = b.1 / 3 ∧ a ≠ b from ⟨by dsimp [a, b]; omega, hab⟩
  have hb_d : (triGraph k).Adj b d := show b.1 / 3 = d.1 / 3 ∧ b ≠ d from ⟨by dsimp [b, d]; omega, hbd⟩
  have ha_d : (triGraph k).Adj a d := show a.1 / 3 = d.1 / 3 ∧ a ≠ d from ⟨by dsimp [a, d]; omega, had⟩
  have honly : ∀ {x : Fin (3 * k)} (_ : x.1 / 3 = t.1),
      x = a ∨ x = b ∨ x = d := fun {x} hx => by
    have hcases : x.1 = 3 * t.1 ∨ x.1 = 3 * t.1 + 1 ∨ x.1 = 3 * t.1 + 2 := by omega
    rcases hcases with hx0 | hx1 | hx2
    · exact Or.inl (Fin.ext hx0)
    · exact Or.inr (Or.inl (Fin.ext hx1))
    · exact Or.inr (Or.inr (Fin.ext hx2))
  have ha_o : ∀ w, (triGraph k).Adj a w → w = b ∨ w = d := fun w h => by
    change a.1 / 3 = w.1 / 3 ∧ a ≠ w at h
    have ha3 : a.1 / 3 = t.1 := by dsimp [a]; omega
    have hq' : w.1 / 3 = t.1 := h.1.symm.trans ha3
    rcases honly hq' with rfl | rfl | rfl
    · exact False.elim (h.2 rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hb_o : ∀ w, (triGraph k).Adj b w → w = a ∨ w = d := fun w h => by
    change b.1 / 3 = w.1 / 3 ∧ b ≠ w at h
    have hb3 : b.1 / 3 = t.1 := by dsimp [b]; omega
    have hq' : w.1 / 3 = t.1 := h.1.symm.trans hb3
    rcases honly hq' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (h.2 rfl)
    · exact Or.inr rfl
  have hd_o : ∀ w, (triGraph k).Adj d w → w = a ∨ w = b := fun w h => by
    change d.1 / 3 = w.1 / 3 ∧ d ≠ w at h
    have hd3 : d.1 / 3 = t.1 := by dsimp [d]; omega
    have hq' : w.1 / 3 = t.1 := h.1.symm.trans hd3
    rcases honly hq' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (h.2 rfl)
  rcases exists_mono_on_isolated_triangle hab had hbd ha_b hb_d ha_d ha_o hb_o hd_o hc with
    hm | hm | hm
  · exact ⟨a, by simp [a], hm⟩
  · exact ⟨b, by simp [b]; omega, hm⟩
  · exact ⟨d, by simp [d]; omega, hm⟩

/-- Explicit sharp conflict-graph barrier `DisjointK4`: `4 x C_3` (`Fin 12`, `2`-regular,
`2`-degenerate) fails `AtMostOneMono` across `3` disjoint `K_4` blocks (`Delta(F) = 3`). -/
theorem exists_twoReg_disjointK4_no_nbm :
    ∃ (G F : SimpleGraph (Fin 12)) (_ : DecidableRel G.Adj) (_ : DecidableRel F.Adj),
      IsDegenerate G 2 ∧ (∀ v : Fin 12, G.degree v = 2) ∧ (∀ v : Fin 12, F.degree v ≤ 3) ∧
      ∀ c : Sym2 (Fin 12) → Fin 2, IsLinearColoringV G c →
        ∃ a b : Fin 12, F.Adj a b ∧ IsMonoAt G c a ∧ IsMonoAt G c b := by
  let G : SimpleGraph (Fin 12) := triGraph 4
  let F : SimpleGraph (Fin 12) :=
    { Adj := fun i j => i ≠ j ∧ i.1 / 4 = j.1 / 4
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let instF : DecidableRel F.Adj := fun i j => decidable_of_iff (i ≠ j ∧ i.1 / 4 = j.1 / 4) Iff.rfl
  refine ⟨G, F, instDecidableRelTriGraph 4, instF, ?_, ?_, ?_, ?_⟩
  · simpa [G] using triGraph_isDegenerate 4
  · intro v; simpa [G] using triGraph_degree 4 v
  · intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let S4 : Finset (Fin 12) := Finset.univ.filter (fun w : Fin 12 => w.1 / 4 = v.1 / 4)
    have hcard4 : S4.card ≤ 4 := by
      refine (Finset.card_le_card_of_injOn (t := Finset.range 4)
        (fun w : Fin 12 => w.1 % 4) ?_ ?_).trans (Finset.card_range 4).le
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_range]
        exact Nat.mod_lt w.1 (by decide)
      · intro w1 hw1 w2 hw2 heq
        rw [Finset.mem_coe, Finset.mem_filter] at hw1 hw2
        dsimp only at heq
        have hdiv : w1.1 / 4 = w2.1 / 4 := hw1.2.trans hw2.2.symm
        exact Fin.ext (by rw [← Nat.div_add_mod w1.1 4, ← Nat.div_add_mod w2.1 4, hdiv, heq])
    have hvS : v ∈ S4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    refine (Finset.card_le_card (t := S4.erase v) fun w hw => ?_).trans ?_
    · rw [mem_neighborFinset] at hw
      change v ≠ w ∧ v.1 / 4 = w.1 / 4 at hw
      exact Finset.mem_erase.mpr ⟨hw.1.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2.symm⟩⟩
    · rw [Finset.card_erase_of_mem hvS]; omega
  · intro c hc
    have hchoose : ∀ t : Fin 4, ∃ v : Fin 12, v.1 / 3 = t.1 ∧ IsMonoAt G c v := fun t =>
      triGraph_iso_mono t (by simpa [G] using hc)
    choose m hm_tri hm_mono using hchoose
    let blk : Fin 4 → Fin 3 := fun t => ⟨(m t).1 / 4, by omega⟩
    have hnot : ¬ Function.Injective blk := fun hinj => by
      have hle := Fintype.card_le_of_injective blk hinj
      simp at hle
    rw [Function.Injective] at hnot
    push Not at hnot
    obtain ⟨t1, t2, hblk, ht12⟩ := hnot
    have hdiv4 : (m t1).1 / 4 = (m t2).1 / 4 := congrArg Fin.val hblk
    have hne : m t1 ≠ m t2 := fun h => by
      have h3 := (hm_tri t1).symm.trans ((congrArg (fun x : Fin 12 => x.1 / 3) h).trans (hm_tri t2))
      exact ht12 (Fin.ext h3)
    exact ⟨m t1, m t2, show m t1 ≠ m t2 ∧ (m t1).1 / 4 = (m t2).1 / 4 from ⟨hne, hdiv4⟩,
      hm_mono t1, hm_mono t2⟩

private def c7Nbrs (x : ℕ) : Finset ℕ :=
  match x with
  | 0 => {3, 4}
  | 1 => {3, 4}
  | 2 => {6, 7}
  | 3 => {0, 1}
  | 4 => {0, 1}
  | 5 => {6, 7}
  | 6 => {2, 5}
  | 7 => {2, 5}
  | 8 => {18, 19}
  | 9 => {12, 13}
  | 10 => {12, 13}
  | 11 => {15, 16}
  | 12 => {9, 10}
  | 13 => {9, 10}
  | 14 => {15, 16}
  | 15 => {11, 14}
  | 16 => {11, 14}
  | 17 => {20}
  | 18 => {8}
  | 19 => {8}
  | 20 => {17}
  | _ => ∅

private lemma c7Nbrs_card_le (v : Fin 21) : (c7Nbrs v.1).card ≤ 2 := by
  fin_cases v <;> decide

/-- Explicit sharp `Delta(F) = 2` bipartite conflict-graph barrier (`4 C_4 + P_3 + K_2` on `7 x C_3`
over `Fin 21`, matching Szabo-Tardos): `Delta(F) <= 2` is ALREADY UNSAT for `MatchingNBM`! -/
theorem exists_twoReg_delta2_conflict_no_nbm :
    ∃ (G F : SimpleGraph (Fin 21)) (_ : DecidableRel G.Adj) (_ : DecidableRel F.Adj),
      IsDegenerate G 2 ∧ (∀ v : Fin 21, G.degree v = 2) ∧ (∀ v : Fin 21, F.degree v ≤ 2) ∧
      ∀ c : Sym2 (Fin 21) → Fin 2, IsLinearColoringV G c →
        ∃ a b : Fin 21, F.Adj a b ∧ IsMonoAt G c a ∧ IsMonoAt G c b := by
  let G : SimpleGraph (Fin 21) := triGraph 7
  let F : SimpleGraph (Fin 21) :=
    { Adj := fun i j => i ≠ j ∧ i.1 ∈ c7Nbrs j.1 ∧ j.1 ∈ c7Nbrs i.1
      symm := ⟨fun _ _ ⟨hne, h1, h2⟩ => ⟨hne.symm, h2, h1⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let instF : DecidableRel F.Adj := fun i j =>
    decidable_of_iff (i ≠ j ∧ i.1 ∈ c7Nbrs j.1 ∧ j.1 ∈ c7Nbrs i.1) Iff.rfl
  refine ⟨G, F, instDecidableRelTriGraph 7, instF, ?_, ?_, ?_, ?_⟩
  · simpa [G] using triGraph_isDegenerate 7
  · intro v; simpa [G] using triGraph_degree 7 v
  · intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine (Finset.card_le_card_of_injOn (t := c7Nbrs v.1) (fun w : Fin 21 => w.1)
      (fun w hw => ?_) (fun _ _ _ _ h => Fin.ext h)).trans (c7Nbrs_card_le v)
    rw [Finset.mem_coe, mem_neighborFinset] at hw
    change v ≠ w ∧ v.1 ∈ c7Nbrs w.1 ∧ w.1 ∈ c7Nbrs v.1 at hw
    exact Finset.mem_coe.mpr hw.2.2
  · intro c hc
    have tri_at : ∀ t : Fin 7, IsMonoAt G c ⟨3 * t.1, by omega⟩ ∨
        IsMonoAt G c ⟨3 * t.1 + 1, by omega⟩ ∨ IsMonoAt G c ⟨3 * t.1 + 2, by omega⟩ := fun t => by
      obtain ⟨v, hv, hm⟩ := triGraph_iso_mono t (by simpa [G] using hc)
      have hcases : v.1 = 3 * t.1 ∨ v.1 = 3 * t.1 + 1 ∨ v.1 = 3 * t.1 + 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have hv0 : v = (⟨3 * t.1, by omega⟩ : Fin 21) := Fin.ext h0; exact Or.inl (hv0 ▸ hm)
      · have hv1 : v = (⟨3 * t.1 + 1, by omega⟩ : Fin 21) := Fin.ext h1; exact Or.inr (Or.inl (hv1 ▸ hm))
      · have hv2 : v = (⟨3 * t.1 + 2, by omega⟩ : Fin 21) := Fin.ext h2; exact Or.inr (Or.inr (hv2 ▸ hm))
    have step_pair : ∀ (a0 a1 a2 b0 b1 b2 : Fin 21),
        (IsMonoAt G c a0 ∨ IsMonoAt G c a1 ∨ IsMonoAt G c a2) →
        (IsMonoAt G c b0 ∨ IsMonoAt G c b1 ∨ IsMonoAt G c b2) →
        F.Adj a0 b0 → F.Adj a0 b1 → F.Adj a1 b0 → F.Adj a1 b1 →
        (IsMonoAt G c a2 ∨ IsMonoAt G c b2) ∨ ∃ x y : Fin 21, F.Adj x y ∧ IsMonoAt G c x ∧ IsMonoAt G c y := by
      intro a0 a1 a2 b0 b1 b2 ha hb f00 f01 f10 f11
      rcases ha with ha0 | ha1 | ha2
      · rcases hb with hb0 | hb1 | hb2
        · exact Or.inr ⟨a0, b0, f00, ha0, hb0⟩
        · exact Or.inr ⟨a0, b1, f01, ha0, hb1⟩
        · exact Or.inl (Or.inr hb2)
      · rcases hb with hb0 | hb1 | hb2
        · exact Or.inr ⟨a1, b0, f10, ha1, hb0⟩
        · exact Or.inr ⟨a1, b1, f11, ha1, hb1⟩
        · exact Or.inl (Or.inr hb2)
      · exact Or.inl (Or.inl ha2)
    have step_next : ∀ (a2 b2 c0 c1 c2 : Fin 21),
        (IsMonoAt G c a2 ∨ IsMonoAt G c b2) →
        (IsMonoAt G c c0 ∨ IsMonoAt G c c1 ∨ IsMonoAt G c c2) →
        F.Adj a2 c0 → F.Adj a2 c1 → F.Adj b2 c0 → F.Adj b2 c1 →
        IsMonoAt G c c2 ∨ ∃ x y : Fin 21, F.Adj x y ∧ IsMonoAt G c x ∧ IsMonoAt G c y := by
      intro a2 b2 c0 c1 c2 hab hc3 f00 f01 f10 f11
      rcases hab with ha2 | hb2 <;> rcases hc3 with hc0 | hc1 | hc2
      · exact Or.inr ⟨a2, c0, f00, ha2, hc0⟩
      · exact Or.inr ⟨a2, c1, f01, ha2, hc1⟩
      · exact Or.inl hc2
      · exact Or.inr ⟨b2, c0, f10, hb2, hc0⟩
      · exact Or.inr ⟨b2, c1, f11, hb2, hc1⟩
      · exact Or.inl hc2
    have h01 := step_pair 0 1 2 3 4 5 (tri_at 0) (tri_at 1)
      (by dsimp [F]; decide) (by dsimp [F]; decide) (by dsimp [F]; decide) (by dsimp [F]; decide)
    have hm8 : IsMonoAt G c 8 ∨ ∃ x y : Fin 21, F.Adj x y ∧ IsMonoAt G c x ∧ IsMonoAt G c y := by
      rcases h01 with h25 | hwin
      · exact step_next 2 5 6 7 8 h25 (tri_at 2)
          (by dsimp [F]; decide) (by dsimp [F]; decide) (by dsimp [F]; decide) (by dsimp [F]; decide)
      · exact Or.inr hwin
    have h34 := step_pair 9 10 11 12 13 14 (tri_at 3) (tri_at 4)
      (by dsimp [F]; decide) (by dsimp [F]; decide) (by dsimp [F]; decide) (by dsimp [F]; decide)
    have hm17 : IsMonoAt G c 17 ∨ ∃ x y : Fin 21, F.Adj x y ∧ IsMonoAt G c x ∧ IsMonoAt G c y := by
      rcases h34 with h11_14 | hwin
      · exact step_next 11 14 15 16 17 h11_14 (tri_at 5)
          (by dsimp [F]; decide) (by dsimp [F]; decide) (by dsimp [F]; decide) (by dsimp [F]; decide)
      · exact Or.inr hwin
    rcases hm8 with hm8_m | hwin
    · rcases hm17 with hm17_m | hwin
      · rcases tri_at 6 with h18 | h19 | h20
        · exact ⟨8, 18, by dsimp [F]; decide, hm8_m, h18⟩
        · exact ⟨8, 19, by dsimp [F]; decide, hm8_m, h19⟩
        · exact ⟨17, 20, by dsimp [F]; decide, hm17_m, h20⟩
      · exact hwin
    · exact hwin

end SharpConflictCliff

section InductiveClosuresMatchingNBM

/-- Case 1: Full `2`-regular base case for `SatisfiesMatchingNBM`. -/
theorem matchingNBM_of_all_deg2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hall2 : ∀ v : V, G.degree v = 2)
    (mate : V → Option V) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 V → Fin 2, SatisfiesMatchingNBM G mate c := by
  obtain ⟨c, hc, hsign, hnbm⟩ := signMatching_of_all_deg2 G hall2 (fun _ => 0) mate hmate
  refine ⟨c, hc, fun a b hab ⟨⟨ca, hca⟩, ⟨cb, hcb⟩⟩ => ?_⟩
  have hinfo := hmate a b hab
  have hca_eq : ca = opp2 0 := fin2_ne_iff_eq_opp2.mp fun h0 =>
    hsign a hinfo.2.1 (fun y hy => (hca y hy).trans h0)
  have hcb_eq : cb = opp2 0 := fin2_ne_iff_eq_opp2.mp fun h0 =>
    hsign b hinfo.2.2.1 (fun y hy => (hcb y hy).trans h0)
  exact hnbm a b hab ⟨fun y hy => (hca y hy).trans hca_eq, fun y hy => (hcb y hy).trans hcb_eq⟩

private lemma k3_pendant_extend_bi_v1_p23 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v1 v2 : V}
    (hu4 : G.degree u = 4) (_hv1 : G.degree v1 = 2) (_hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (hv12 : G.Adj v1 v2)
    (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = v2)
    (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = v1)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) c12)
    (hbi_u : ∃ y1 y2 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩},
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y1 ∧
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y2 ∧
      c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y1) ≠
        c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y2)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      ¬ IsMonoAt G c v1 := by
  classical
  let h12 : v1 ≠ v2 := hv12.ne
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let V12 := {x : V1 // x ≠ v1_1}
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
  have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 := fun z hz => by
    rcases honly1 z.1 hz with h | h
    · exact Subtype.ext h
    · exact False.elim (z.2 h)
  have hu_le1 : ∀ a : Fin 2, (colorClassV G12 c12 a).degree u12 ≤ 1 := by
    intro a
    obtain ⟨y1, y2, hy1, hy2, hyne⟩ := hbi_u
    have hpos : 1 ≤ (colorClassV G12 c12 (opp2 a)).degree u12 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      rcases fin2_eq_or_eq (c12 s(u12, y1)) (opp2 a) with h1 | h1
      · exact Finset.card_pos.mpr ⟨y1, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy1, h1⟩)⟩
      · have h2 : c12 s(u12, y2) = opp2 a := by
          rcases fin2_eq_or_eq (c12 s(u12, y2)) (opp2 a) with ha | hb
          · exact ha
          · exact False.elim (hyne (h1.trans hb.symm))
        exact Finset.card_pos.mpr ⟨y2, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy2, h2⟩)⟩
    have hdeg_u12 : G12.degree u12 = 2 := by convert degree_induce2_eq_two G h12 huv1 huv2 hu4
    have hsum := colorClassV_degree_add G12 c12 u12 a
    omega
  let col1 : V1 → Fin 2 := fun _ => 0
  let col2 : V → Fin 2 := fun _ => 1
  let c1_ext := extendColoring v1_1 c12 col1
  let c := extendColoring v2 c1_ext col2
  have hc1 : IsLinearColoringV G1 c1_ext :=
    isLinearColoringV_extend_deg1 G1 hG1_vu hG1_only1 c12 hc12 0 (hu_le1 0)
  have hu_G1 : (colorClassV G1 c1_ext 1).degree u1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 1 hu1_v1
    change (colorClassV G1 c1_ext 1).degree u1 =
      (colorClassV G12 c12 1).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = 1 then 1 else 0) at heq
    have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = 1) := fun ⟨_, h⟩ => by simp [col1] at h
    rw [if_neg hcf, Nat.add_zero] at heq
    rw [heq]; exact hu_le1 1
  have hv1_G1 : (colorClassV G1 c1_ext 1).degree v1_1 = 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [mem_neighborFinset, colorClassV_adj] at hy
    rcases hG1_only1 y hy.1 with rfl
    have heq : c1_ext s(v1_1, u1) = 0 := extendColoring_self_left v1_1 u1 c12 col1
    exact (by decide : (0 : Fin 2) ≠ 1) (heq.symm.trans hy.2)
  have hnr : ¬ (colorClassV G1 c1_ext 1).Reachable u1 v1_1 :=
    fun h => not_reachable_of_degree_zero hv1_G1 hu1_v1.symm h.symm
  have hc : IsLinearColoringV G c :=
    isLinearColoringV_extend_deg2_same G huv1.ne huv2.symm hv12.symm honly2 c1_ext hc1 1
      hu_G1 (hv1_G1.le.trans (Nat.zero_le 1)) hnr
  refine ⟨c, hc, fun x y => ?_, not_isMonoAt_of_bichrom_p23 ⟨u, v2, huv1.symm, hv12, ?_⟩⟩
  · dsimp only [c, c1_ext]
    rw [extendColoring_ne v2 x.1.1 y.1.1 _ col2 x.1.2 y.1.2]
    exact extendColoring_ne v1_1 x.1 y.1 c12 col1 x.2 y.2
  · have h1 : c s(v1, u) = 0 := by
      dsimp only [c, c1_ext]
      rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
      exact extendColoring_self_left v1_1 u1 c12 col1
    have h2 : c s(v1, v2) = 1 := by
      dsimp only [c]
      rw [Sym2.eq_swap]
      exact extendColoring_self_left v2 v1 c1_ext col2
    rw [h1, h2]; decide

private lemma k3_pendant_extend_bi_v2_p23 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v1 v2 : V}
    (hu4 : G.degree u = 4) (_hv1 : G.degree v1 = 2) (_hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (hv12 : G.Adj v1 v2)
    (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = v2)
    (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = v1)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) c12)
    (hbi_u : ∃ y1 y2 : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩},
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y1 ∧
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)).Adj
          ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ y2 ∧
      c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y1) ≠
        c12 s(⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩, y2)) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      ¬ IsMonoAt G c v2 := by
  classical
  let h12 : v1 ≠ v2 := hv12.ne
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let V12 := {x : V1 // x ≠ v1_1}
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
  have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 := fun z hz => by
    rcases honly1 z.1 hz with h | h
    · exact Subtype.ext h
    · exact False.elim (z.2 h)
  have hu_le1 : ∀ a : Fin 2, (colorClassV G12 c12 a).degree u12 ≤ 1 := by
    intro a
    obtain ⟨y1, y2, hy1, hy2, hyne⟩ := hbi_u
    have hpos : 1 ≤ (colorClassV G12 c12 (opp2 a)).degree u12 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      rcases fin2_eq_or_eq (c12 s(u12, y1)) (opp2 a) with h1 | h1
      · exact Finset.card_pos.mpr ⟨y1, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy1, h1⟩)⟩
      · have h2 : c12 s(u12, y2) = opp2 a := by
          rcases fin2_eq_or_eq (c12 s(u12, y2)) (opp2 a) with ha | hb
          · exact ha
          · exact False.elim (hyne (h1.trans hb.symm))
        exact Finset.card_pos.mpr ⟨y2, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy2, h2⟩)⟩
    have hdeg_u12 : G12.degree u12 = 2 := by convert degree_induce2_eq_two G h12 huv1 huv2 hu4
    have hsum := colorClassV_degree_add G12 c12 u12 a
    omega
  let col1 : V1 → Fin 2 := fun _ => 0
  let col2 : V → Fin 2 := fun z => if z = u then 1 else 0
  let c1_ext := extendColoring v1_1 c12 col1
  let c := extendColoring v2 c1_ext col2
  have hc1 : IsLinearColoringV G1 c1_ext :=
    isLinearColoringV_extend_deg1 G1 hG1_vu hG1_only1 c12 hc12 0 (hu_le1 0)
  have hu_G1 : (colorClassV G1 c1_ext 1).degree u1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 1 hu1_v1
    change (colorClassV G1 c1_ext 1).degree u1 =
      (colorClassV G12 c12 1).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = 1 then 1 else 0) at heq
    have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = 1) := fun ⟨_, h⟩ => by simp [col1] at h
    rw [if_neg hcf, Nat.add_zero] at heq
    rw [heq]; exact hu_le1 1
  have hv1_G1 : (colorClassV G1 c1_ext 0).degree v1_1 ≤ 1 := by
    have hle := degree_le_of_le (colorClassV_le G1 c1_ext 0) v1_1
    have hdeg1 : G1.degree v1_1 = 1 := by
      have hsub : G1.neighborFinset v1_1 ⊆ {u1} := fun z hz => by
        rw [mem_neighborFinset] at hz; exact Finset.mem_singleton.mpr (hG1_only1 z hz)
      exact le_antisymm ((SimpleGraph.card_neighborFinset_eq_degree G1 v1_1).symm ▸
        (Finset.card_le_card hsub).trans (Finset.card_singleton _).le)
        (by rw [← SimpleGraph.card_neighborFinset_eq_degree G1 v1_1]
            exact Finset.card_pos.mpr ⟨u1, (mem_neighborFinset _ _ _).mpr hG1_vu⟩)
    omega
  have hc : IsLinearColoringV G c :=
    isLinearColoringV_extend_deg2_diff G huv1.ne huv2.symm hv12.symm honly2 c1_ext hc1 1 0
      (by decide) hu_G1 hv1_G1
  refine ⟨c, hc, fun x y => ?_, not_isMonoAt_of_bichrom_p23 ⟨u, v1, huv2.symm, hv12.symm, ?_⟩⟩
  · dsimp only [c, c1_ext]
    rw [extendColoring_ne v2 x.1.1 y.1.1 _ col2 x.1.2 y.1.2]
    exact extendColoring_ne v1_1 x.1 y.1 c12 col1 x.2 y.2
  · have h1 : c s(v2, u) = 1 := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
    have h2 : c s(v2, v1) = 0 := (extendColoring_self_left v2 v1 c1_ext col2).trans (if_neg huv1.ne.symm)
    rw [h1, h2]; decide

private lemma k3_pendant_extend_mono_u_p23 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v1 v2 : V}
    (_hu4 : G.degree u = 4) (_hv1 : G.degree v1 = 2) (_hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (hv12 : G.Adj v1 v2)
    (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = v2)
    (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = v1)
    (c12 : Sym2 {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) c12)
    (b : Fin 2) (hb0 : (colorClassV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V | y ≠ v2} | x ≠ ⟨v1, hv12.ne⟩} : Set _)) c12 b).degree
      ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩ = 0) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {x : {y : V // y ≠ v2} // x ≠ ⟨v1, hv12.ne⟩}, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
      ¬ IsMonoAt G c v1 ∧ ¬ IsMonoAt G c v2 := by
  classical
  let h12 : v1 ≠ v2 := hv12.ne
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let V12 := {x : V1 // x ≠ v1_1}
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
  have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
  have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 := fun z hz => by
    rcases honly1 z.1 hz with h | h
    · exact Subtype.ext h
    · exact False.elim (z.2 h)
  let a := opp2 b
  let col1 : V1 → Fin 2 := fun _ => b
  let col2 : V → Fin 2 := fun z => if z = u then b else a
  let c1_ext := extendColoring v1_1 c12 col1
  let c := extendColoring v2 c1_ext col2
  have hc1 : IsLinearColoringV G1 c1_ext :=
    isLinearColoringV_extend_deg1 G1 hG1_vu hG1_only1 c12 hc12 b (hb0.le.trans (Nat.zero_le 1))
  have hu_b : (colorClassV G1 c1_ext b).degree u1 ≤ 1 := by
    have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 b hu1_v1
    change (colorClassV G1 c1_ext b).degree u1 =
      (colorClassV G12 c12 b).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = b then 1 else 0) at heq
    change (colorClassV G12 c12 b).degree u12 = 0 at hb0
    rw [if_pos ⟨hG1_vu, rfl⟩, hb0] at heq; omega
  have hv1_a : (colorClassV G1 c1_ext a).degree v1_1 ≤ 1 := by
    have hdeg1 : G1.degree v1_1 = 1 := by
      have hsub : G1.neighborFinset v1_1 ⊆ {u1} := fun z hz => by
        rw [mem_neighborFinset] at hz; exact Finset.mem_singleton.mpr (hG1_only1 z hz)
      exact le_antisymm ((SimpleGraph.card_neighborFinset_eq_degree G1 v1_1).symm ▸
        (Finset.card_le_card hsub).trans (Finset.card_singleton _).le)
        (by rw [← SimpleGraph.card_neighborFinset_eq_degree G1 v1_1]
            exact Finset.card_pos.mpr ⟨u1, (mem_neighborFinset _ _ _).mpr hG1_vu⟩)
    have hle := degree_le_of_le (colorClassV_le G1 c1_ext a) v1_1
    omega
  have hc : IsLinearColoringV G c :=
    isLinearColoringV_extend_deg2_diff G huv1.ne huv2.symm hv12.symm honly2 c1_ext hc1 b a (opp2_ne b).symm
      hu_b hv1_a
  refine ⟨c, hc, fun x y => ?_,
    not_isMonoAt_of_bichrom_p23 ⟨u, v2, huv1.symm, hv12, ?_⟩,
    not_isMonoAt_of_bichrom_p23 ⟨u, v1, huv2.symm, hv12.symm, ?_⟩⟩
  · dsimp only [c, c1_ext]
    rw [extendColoring_ne v2 x.1.1 y.1.1 _ col2 x.1.2 y.1.2]
    exact extendColoring_ne v1_1 x.1 y.1 c12 col1 x.2 y.2
  · have h1 : c s(v1, u) = b := by
      dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
      exact extendColoring_self_left v1_1 u1 c12 col1
    have h2 : c s(v1, v2) = a := by
      dsimp only [c]; rw [Sym2.eq_swap]; exact (extendColoring_self_left v2 v1 c1_ext col2).trans (if_neg huv1.ne.symm)
    rw [h1, h2]; exact (opp2_ne b).symm
  · have h1 : c s(v2, u) = b := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
    have h2 : c s(v2, v1) = a := (extendColoring_self_left v2 v1 c1_ext col2).trans (if_neg huv1.ne.symm)
    rw [h1, h2]; exact (opp2_ne b).symm

private lemma adj_v2_iso_c3_build_p23 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {a v1 v2 : V}
    (_hva1 : a ≠ v1) (_hva2 : a ≠ v2) (h12 : v1 ≠ v2)
    (hv1a : G.Adj v1 a) (hv2a : G.Adj v2 a) (hv12 : G.Adj v1 v2)
    (ha_only : ∀ z, G.Adj a z → z = v1 ∨ z = v2)
    (hv1_only : ∀ z, G.Adj v1 z → z = v2 ∨ z = a)
    (hv2_only : ∀ z, G.Adj v2 z → z = v1 ∨ z = a)
    {x0 x1 x2 : V} (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx12 : x1 ≠ x2)
    (hx0_in : x0 = a ∨ x0 = v1 ∨ x0 = v2)
    (hx1_in : x1 = a ∨ x1 = v1 ∨ x1 = v2)
    (hx2_in : x2 = a ∨ x2 = v1 ∨ x2 = v2)
    (cH : Sym2 {y : V // y ∈ ({y : V | y ≠ a ∧ y ≠ v1 ∧ y ≠ v2} : Set V)} → Fin 2)
    (hcH : IsLinearColoringV
      (G.induce ({y : V | y ≠ a ∧ y ≠ v1 ∧ y ≠ v2} : Set V)) cH) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      (∀ x y : {y : V // y ∈ ({y : V | y ≠ a ∧ y ≠ v1 ∧ y ≠ v2} : Set V)}, c s(x.1, y.1) = cH s(x, y)) ∧
      ¬ IsMonoAt G c x1 ∧ ¬ IsMonoAt G c x2 := by
  classical
  let S : Set V := {y : V | y ≠ a ∧ y ≠ v1 ∧ y ≠ v2}
  let VS := {y : V // y ∈ S}
  let H := G.induce S
  have hS_closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := fun x hx y hxy =>
    ⟨fun h => by subst h; exact (ha_only x hxy.symm).elim hx.2.1 hx.2.2,
     fun h => by subst h; exact (hv1_only x hxy.symm).elim hx.2.2 hx.1,
     fun h => by subst h; exact (hv2_only x hxy.symm).elim hx.2.1 hx.1⟩
  have hT_closed : ∀ u w : V, u ∉ S → G.Adj u w → w ∉ S := fun u w hu hadj hw =>
    hu (hS_closed w hw u hadj.symm)
  have hallT : ∀ z : V, z ∉ S → z = x0 ∨ z = x1 ∨ z = x2 := fun z hz => by
    have hmem : z = a ∨ z = v1 ∨ z = v2 := by by_contra h; push Not at h; exact hz h
    by_cases h0 : z = x0
    · exact Or.inl h0
    · by_cases h1 : z = x1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : z = x2
        · exact Or.inr (Or.inr h2)
        · exact Or.inl (three_elem_eq_other hx01 hx02 hx12 hx0_in hx1_in hx2_in hmem h1 h2)
  have hxT : ∀ t : V, (t = a ∨ t = v1 ∨ t = v2) → t ∉ S := fun t ht => by
    rcases ht with rfl | rfl | rfl <;> simp [S]
  have hx0T : x0 ∉ S := hxT x0 hx0_in
  have hx1T : x1 ∉ S := hxT x1 hx1_in
  have hx2T : x2 ∉ S := hxT x2 hx2_in
  let f : V → V → Fin 2 := fun u w =>
    if hu : u ∈ S then
      if hw : w ∈ S then cH s(⟨u, hu⟩, ⟨w, hw⟩) else 0
    else
      if (u = x1 ∧ w = x2) ∨ (u = x2 ∧ w = x1) then 1 else 0
  have hsymm : ∀ u w : V, f u w = f w u := fun u w => by
    by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
    · simp [f, hu, hw, Sym2.eq_swap]
    · simp only [f, hu, hw, ↓reduceDIte]
      split_ifs with h12'
      · exfalso; rcases h12' with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hx2T hu
        · exact hx1T hu
      · rfl
    · simp only [f, hu, hw, ↓reduceDIte]
      split_ifs with h12'
      · exfalso; rcases h12' with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hx2T hw
        · exact hx1T hw
      · rfl
    · simp only [f, hu, hw, ↓reduceDIte]
      by_cases h1 : (u = x1 ∧ w = x2) ∨ (u = x2 ∧ w = x1)
      · have h2 : (w = x1 ∧ u = x2) ∨ (w = x2 ∧ u = x1) :=
          h1.elim (fun ⟨p, q⟩ => Or.inr ⟨q, p⟩) (fun ⟨p, q⟩ => Or.inl ⟨q, p⟩)
        rw [if_pos h1, if_pos h2]
      · have nh2 : ¬ ((w = x1 ∧ u = x2) ∨ (w = x2 ∧ u = x1)) := fun h2 =>
          h1 (h2.elim (fun ⟨p, q⟩ => Or.inr ⟨q, p⟩) (fun ⟨p, q⟩ => Or.inl ⟨q, p⟩))
        rw [if_neg h1, if_neg nh2]
  let c : Sym2 V → Fin 2 := Sym2.lift ⟨f, hsymm⟩
  have hagree : ∀ x y : VS, c s(x.1, y.1) = cH s(x, y) := fun x y => by
    change f x.1 y.1 = cH s(x, y)
    dsimp only [f]; rw [dif_pos x.2, dif_pos y.2]
  have hadjT : ∀ u w : V, (u = a ∨ u = v1 ∨ u = v2) → (w = a ∨ w = v1 ∨ w = v2) → u ≠ w → G.Adj u w := by
    intro u w hu hw huw
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
    · exact False.elim (huw rfl)
    · exact hv1a.symm
    · exact hv2a.symm
    · exact hv1a
    · exact False.elim (huw rfl)
    · exact hv12
    · exact hv2a
    · exact hv12.symm
    · exact False.elim (huw rfl)
  have hc_off : ∀ {u w : V}, u ∉ S → w ∉ S →
      c s(u, w) = if (u = x1 ∧ w = x2) ∨ (u = x2 ∧ w = x1) then 1 else 0 := fun {u w} hu hw => by
    change f u w = _; dsimp only [f]; rw [dif_neg hu]
  have hc01 : c s(x0, x1) = 0 := by
    rw [hc_off hx0T hx1T, if_neg (fun h => h.elim (fun p => hx01 p.1) (fun p => hx02 p.1))]
  have hc02 : c s(x0, x2) = 0 := by
    rw [hc_off hx0T hx2T, if_neg (fun h => h.elim (fun p => hx01 p.1) (fun p => hx02 p.1))]
  have hc12 : c s(x1, x2) = 1 := by
    rw [hc_off hx1T hx2T, if_pos (Or.inl ⟨rfl, rfl⟩)]
  have hc : IsLinearColoringV G c := by
    rw [isLinearColoringV_iff_degree]
    rw [isLinearColoringV_iff_degree] at hcH
    intro i
    refine ⟨fun z0 p hp => ?_, fun z => ?_⟩
    · by_cases hz0 : z0 ∈ S
      · have hwalk_S : ∀ {u w : V}, (colorClassV G c i).Walk u w → u ∈ S → w ∈ S := by
          intro u w q
          induction q with
          | nil => exact fun h => h
          | @cons u c' w huc _ ihq =>
            exact fun hu => ihq (hS_closed u hu c' ((colorClassV_adj _ _ _ _ _).mp huc).1)
        have hsupp : ∀ x ∈ p.support, x ∈ S := fun x hx => hwalk_S (p.takeUntil x hx) hz0
        have hm : ∀ x y : VS, (colorClassV G c i).Adj x.1 y.1 → (colorClassV H cH i).Adj x y :=
          fun x y h => by
            rw [colorClassV_adj] at h ⊢
            exact ⟨h.1, (hagree x y).symm.trans h.2⟩
        have hm' : ∀ x y : VS, (colorClassV H cH i).Adj x y → (colorClassV G c i).Adj x.1 y.1 :=
          fun x y h => by
            rw [colorClassV_adj] at h ⊢
            exact ⟨h.1, (hagree x y).trans h.2⟩
        obtain ⟨pS, hpS_eq⟩ := exists_liftSubgraphWalk_p23 hm hm' p hz0 hz0 hsupp
        have hpS : pS.IsCycle :=
          isCycle_of_map_inj ({ toFun := Subtype.val, map_rel' := fun h => hm' _ _ h } :
            colorClassV H cH i →g colorClassV G c i) Subtype.val_injective (hpS_eq.symm ▸ hp)
        exact (hcH i).1 pS hpS
      · have hsupp_notS : ∀ x ∈ p.support, x ∉ S := fun x hx hxS => by
          have hwalk_S : ∀ {u w : V}, (colorClassV G c i).Walk u w → u ∈ S → w ∈ S := by
            intro u w q
            induction q with
            | nil => exact fun h => h
            | @cons u c' w huc _ ihq =>
              exact fun hu => ihq (hS_closed u hu c' ((colorClassV_adj _ _ _ _ _).mp huc).1)
          exact hz0 (hwalk_S (p.dropUntil x hx) hxS)
        rcases fin2_cases_eq i with rfl | rfl
        · have hx1_not : x1 ∉ p.support := fun hx1 => by
            obtain ⟨y1, y2, hy1, hy2, hne, ha1, ha2⟩ := isCycle_two_adj_in_support_p23 p hp x1 hx1
            rw [colorClassV_adj] at ha1 ha2
            have hy1_mem := hallT y1 (hsupp_notS y1 hy1)
            have hy2_mem := hallT y2 (hsupp_notS y2 hy2)
            rcases hy1_mem with rfl | rfl | rfl <;> rcases hy2_mem with rfl | rfl | rfl
            · exact hne rfl
            · exact ha2.1.ne rfl
            · rw [hc12] at ha2; exact (by decide : (1 : Fin 2) ≠ 0) ha2.2
            · exact ha1.1.ne rfl
            · exact ha1.1.ne rfl
            · exact ha1.1.ne rfl
            · rw [hc12] at ha1; exact (by decide : (1 : Fin 2) ≠ 0) ha1.2
            · exact ha2.1.ne rfl
            · exact hne rfl
          have hx2_not : x2 ∉ p.support := fun hx2 => by
            obtain ⟨y1, y2, hy1, hy2, hne, ha1, ha2⟩ := isCycle_two_adj_in_support_p23 p hp x2 hx2
            rw [colorClassV_adj] at ha1 ha2
            have hy1_mem := hallT y1 (hsupp_notS y1 hy1)
            have hy2_mem := hallT y2 (hsupp_notS y2 hy2)
            rcases hy1_mem with rfl | rfl | rfl <;> rcases hy2_mem with rfl | rfl | rfl
            · exact hne rfl
            · rw [Sym2.eq_swap, hc12] at ha2; exact (by decide : (1 : Fin 2) ≠ 0) ha2.2
            · exact ha2.1.ne rfl
            · rw [Sym2.eq_swap, hc12] at ha1; exact (by decide : (1 : Fin 2) ≠ 0) ha1.2
            · exact hne rfl
            · exact ha2.1.ne rfl
            · exact ha1.1.ne rfl
            · exact ha1.1.ne rfl
            · exact ha1.1.ne rfl
          obtain ⟨y1, _, hy1, _, _, ha1, _⟩ :=
            isCycle_two_adj_in_support_p23 p hp z0 (Walk.start_mem_support p)
          rcases hallT y1 (hsupp_notS y1 hy1) with rfl | rfl | rfl
          · rcases hallT z0 hz0 with rfl | rfl | rfl
            · exact ((colorClassV_adj _ _ _ _ _).mp ha1).1.ne rfl
            · exact hx1_not (Walk.start_mem_support p)
            · exact hx2_not (Walk.start_mem_support p)
          · exact hx1_not hy1
          · exact hx2_not hy1
        · obtain ⟨y1, y2, hy1, hy2, hne, ha1, ha2⟩ :=
            isCycle_two_adj_in_support_p23 p hp z0 (Walk.start_mem_support p)
          rw [colorClassV_adj] at ha1 ha2
          have hy1T := hsupp_notS y1 hy1
          have hy2T := hsupp_notS y2 hy2
          rcases hallT z0 hz0 with rfl | rfl | rfl
          · rcases hallT y1 hy1T with rfl | rfl | rfl
            · exact ha1.1.ne rfl
            · rw [hc01] at ha1; exact (by decide : (0 : Fin 2) ≠ 1) ha1.2
            · rw [hc02] at ha1; exact (by decide : (0 : Fin 2) ≠ 1) ha1.2
          · rcases hallT y1 hy1T with rfl | rfl | rfl <;> rcases hallT y2 hy2T with rfl | rfl | rfl
            · exact hne rfl
            · exact ha2.1.ne rfl
            · rw [Sym2.eq_swap, hc01] at ha1; exact (by decide : (0 : Fin 2) ≠ 1) ha1.2
            · exact ha1.1.ne rfl
            · exact ha1.1.ne rfl
            · exact ha1.1.ne rfl
            · rw [Sym2.eq_swap, hc01] at ha2; exact (by decide : (0 : Fin 2) ≠ 1) ha2.2
            · exact ha2.1.ne rfl
            · exact hne rfl
          · rcases hallT y1 hy1T with rfl | rfl | rfl <;> rcases hallT y2 hy2T with rfl | rfl | rfl
            · exact hne rfl
            · rw [Sym2.eq_swap, hc02] at ha1; exact (by decide : (0 : Fin 2) ≠ 1) ha1.2
            · exact ha2.1.ne rfl
            · rw [Sym2.eq_swap, hc02] at ha2; exact (by decide : (0 : Fin 2) ≠ 1) ha2.2
            · exact hne rfl
            · exact ha2.1.ne rfl
            · exact ha1.1.ne rfl
            · exact ha1.1.ne rfl
            · exact ha1.1.ne rfl
    · by_cases hzS : z ∈ S
      · have hle : (colorClassV G c i).degree z ≤ (colorClassV H cH i).degree ⟨z, hzS⟩ := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_le_card_of_injOn (fun w => if hw : w ∈ S then ⟨w, hw⟩ else ⟨z, hzS⟩) ?_ ?_
          · intro w hw
            rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hw
            have hwS : w ∈ S := hS_closed z hzS w hw.1
            dsimp only; rw [dif_pos hwS, Finset.mem_coe, mem_neighborFinset, colorClassV_adj]
            exact ⟨hw.1, (hagree ⟨z, hzS⟩ ⟨w, hwS⟩).symm.trans hw.2⟩
          · intro w1 hw1 w2 hw2 heq
            rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hw1 hw2
            have h1 := hS_closed z hzS w1 hw1.1
            have h2 := hS_closed z hzS w2 hw2.1
            dsimp only at heq; rw [dif_pos h1, dif_pos h2] at heq
            exact congrArg Subtype.val heq
        exact hle.trans ((hcH i).2 ⟨z, hzS⟩)
      · refine (degree_le_of_le (colorClassV_le G c i) z).trans ?_
        have hsub : G.neighborFinset z ⊆ ({x0, x1, x2} : Finset V).erase z := fun w hw => by
          rw [mem_neighborFinset] at hw
          have hwT := hT_closed z w hzS hw
          refine Finset.mem_erase.mpr ⟨hw.ne.symm, ?_⟩
          rcases hallT w hwT with rfl | rfl | rfl <;> simp
        have hle := Finset.card_le_card hsub
        have hz_in : z ∈ ({x0, x1, x2} : Finset V) := by
          rcases hallT z hzS with rfl | rfl | rfl <;> simp
        have hcard3 : ({x0, x1, x2} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hx01, hx02]), Finset.card_pair hx12]
        rw [Finset.card_erase_of_mem hz_in, hcard3] at hle
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        omega
  have hx0_adj1 : G.Adj x1 x0 := hadjT x1 x0 hx1_in hx0_in hx01.symm
  have hx0_adj2 : G.Adj x2 x0 := hadjT x2 x0 hx2_in hx0_in hx02.symm
  have hx1_adj2 : G.Adj x1 x2 := hadjT x1 x2 hx1_in hx2_in hx12
  refine ⟨c, hc, hagree,
    not_isMonoAt_of_bichrom_p23 ⟨x0, x2, hx0_adj1, hx1_adj2, ?_⟩,
    not_isMonoAt_of_bichrom_p23 ⟨x0, x1, hx0_adj2, hx1_adj2.symm, ?_⟩⟩
  · rw [Sym2.eq_swap, hc01, hc12]; decide
  · rw [Sym2.eq_swap, hc02, Sym2.eq_swap, hc12]; decide

private lemma adj_v2_p4_contract_extend_p23 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (heven : IsEvenDeg24 G)
    (ih : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj],
      Fintype.card U < Fintype.card V → IsDegenerateV H 2 → IsEvenDeg24 H →
      ∀ (mateH : U → Option U), IsV2Matching H mateH →
      ∃ cH : Sym2 U → Fin 2, SatisfiesMatchingNBM H mateH cH)
    {v1 v2 a b : V}
    (hv1 : G.degree v1 = 2) (_hv2 : G.degree v2 = 2) (hv12 : G.Adj v1 v2)
    (hab : a ≠ b) (hav2 : a ≠ v2) (hbv1 : b ≠ v1)
    (hv1a : G.Adj v1 a) (hv2b : G.Adj v2 b)
    (honly1 : ∀ z, G.Adj v1 z → z = v2 ∨ z = a)
    (honly2 : ∀ z, G.Adj v2 z → z = v1 ∨ z = b)
    (mate : V → Option V) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 V → Fin 2, SatisfiesMatchingNBM G mate c := by
  classical
  have h12 : v1 ≠ v2 := hv12.ne
  have hav1 : a ≠ v1 := hv1a.ne.symm
  have hbv2 : b ≠ v2 := hv2b.ne.symm
  have hnv1b : ¬ G.Adj v1 b := fun h => (honly1 b h).elim hbv2 hab.symm
  let S1 : Set V := {y : V | y ≠ v2}
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let H : SimpleGraph V1 := suppressGraph G v2 v1 b hbv1.symm
  let v1_1 : V1 := ⟨v1, h12⟩
  let a_1 : V1 := ⟨a, hav2⟩
  let b_1 : V1 := ⟨b, hbv2⟩
  have hlt1 : Fintype.card V1 < Fintype.card V := card_subtype_ne_lt v2
  have hH_v1_only : ∀ z : V1, H.Adj v1_1 z → z = a_1 ∨ z = b_1 := fun z hz => by
    rcases hz with hG | ⟨_, hzb⟩ | ⟨h1b, _⟩
    · rcases honly1 z.1 hG with hz2 | hza
      · exact False.elim (z.2 hz2)
      · exact Or.inl (Subtype.ext hza)
    · exact Or.inr (Subtype.ext hzb)
    · exact False.elim (hbv1.symm h1b)
  have hdeg_v1 : H.degree v1_1 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset v1_1 = {a_1, b_1} := by
      ext z
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact hH_v1_only z
      · rintro (rfl | rfl)
        · exact Or.inl hv1a
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    rw [hset, Finset.card_pair (fun h => hab (congrArg Subtype.val h))]
  have hdeg_eq : ∀ z : V1, H.degree z = G.degree z.1 := by
    intro z
    by_cases hzv1 : z = v1_1
    · rw [hzv1, hdeg_v1, hv1]
    · by_cases hzb : z = b_1
      · subst hzb
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ => if y = v1_1 then v2 else y.1) ?_ ?_ ?_
        · intro y hy
          rw [mem_neighborFinset] at hy ⊢
          by_cases hyv1 : y = v1_1
          · rw [if_pos hyv1]; exact hv2b.symm
          · rw [if_neg hyv1]
            rcases hy with hG | ⟨hbv, _⟩ | ⟨_, hyv⟩
            · exact hG
            · exact False.elim (hbv1 hbv)
            · exact False.elim (hyv1 (Subtype.ext hyv))
        · intro y1 _ y2 _ heq
          by_cases h1 : y1 = v1_1 <;> by_cases h2 : y2 = v1_1
          · exact h1.trans h2.symm
          · simp only [if_pos h1, if_neg h2] at heq; exact False.elim (y2.2 heq.symm)
          · simp only [if_neg h1, if_pos h2] at heq; exact False.elim (y1.2 heq)
          · simp only [if_neg h1, if_neg h2] at heq; exact Subtype.ext heq
        · intro w hw
          rw [mem_neighborFinset] at hw
          by_cases hw2 : w = v2
          · refine ⟨v1_1, (mem_neighborFinset H b_1 v1_1).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
            rw [if_pos rfl, hw2]
          · have hw1 : w ≠ v1 := fun h => hnv1b (h ▸ hw.symm)
            refine ⟨⟨w, hw2⟩, (mem_neighborFinset H b_1 ⟨w, hw2⟩).mpr (Or.inl hw), ?_⟩
            rw [if_neg (fun h => hw1 (congrArg Subtype.val h))]
      · have hnv2 : ¬ G.Adj z.1 v2 := fun hadj =>
          (honly2 z.1 hadj.symm).elim (fun h => hzv1 (Subtype.ext h)) (fun h => hzb (Subtype.ext h))
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
        · intro y hy
          rw [mem_neighborFinset] at hy ⊢
          rcases hy with h | ⟨hz1, _⟩ | ⟨hzb', _⟩
          · exact h
          · exact False.elim (hzv1 (Subtype.ext hz1))
          · exact False.elim (hzb (Subtype.ext hzb'))
        · intro w hw
          rw [mem_neighborFinset] at hw
          have hw2 : w ≠ v2 := fun h => hnv2 (h ▸ hw)
          exact ⟨⟨w, hw2⟩, (mem_neighborFinset H z ⟨w, hw2⟩).mpr (Or.inl hw), rfl⟩
  have hevenH : IsEvenDeg24 H := fun z => (hdeg_eq z).symm ▸ heven z.1
  have hdegH : IsDegenerateV H 2 := fun s hs => by
    by_cases hv1_s : v1_1 ∈ s
    · refine ⟨v1_1, hv1_s, ?_⟩
      have hsub : s.filter (H.Adj v1_1) ⊆ H.neighborFinset v1_1 := fun w hw =>
        (mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2
      have hle := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg_v1] at hle
      exact hle
    · let sV : Finset V := s.image Subtype.val
      obtain ⟨w, hwV, hw_card⟩ := hdeg sV (hs.image Subtype.val)
      rcases Finset.mem_image.mp hwV with ⟨w1, hw1_s, rfl⟩
      have hw1_ne : w1.1 ≠ v1 := fun h => hv1_s ((Subtype.ext h : w1 = v1_1) ▸ hw1_s)
      refine ⟨w1, hw1_s, ?_⟩
      have hle : (s.filter (H.Adj w1)).card ≤ (sV.filter (G.Adj w1.1)).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
        intro y hy
        rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_image_of_mem Subtype.val hy.1, ?_⟩
        rcases hy.2 with hG | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hG
        · exact False.elim (hw1_ne h1)
        · exact False.elim (hv1_s ((Subtype.ext h2 : y = v1_1) ▸ hy.1))
      exact hle.trans hw_card
  let m_res0 : V1 → Option V1 := restrictMatch_p23 S1 mate
  let m_res : V1 → Option V1 := fun x =>
    if x = v1_1 then none
    else match m_res0 x with
      | none => none
      | some y => if y = v1_1 then none else some y
  have hm_res : IsV2Matching H m_res := by
    have hm0 : IsV2Matching H m_res0 :=
      isV2Matching_restrictMatch_p23 (H := H) hmate (fun x hx => (hdeg_eq x).trans hx)
    intro x y hxy
    dsimp only [m_res] at hxy ⊢
    by_cases hxv : x = v1_1
    · rw [if_pos hxv] at hxy; cases hxy
    · rw [if_neg hxv] at hxy
      cases hm : m_res0 x with
      | none => simp [hm] at hxy
      | some w =>
        rw [hm] at hxy; dsimp only at hxy
        by_cases hwv : w = v1_1
        · rw [if_pos hwv] at hxy; cases hxy
        · rw [if_neg hwv] at hxy
          rcases Option.some.inj hxy with rfl
          have hinfo := hm0 x w hm
          refine ⟨hinfo.1, hinfo.2.1, hinfo.2.2.1, ?_⟩
          rw [if_neg hwv]
          rw [hinfo.2.2.2]; simp [hxv]
  have hle_G1 : G1 ≤ H := fun _ _ h => Or.inl h
  have extend_cH : ∀ (cH : Sym2 V1 → Fin 2), IsLinearColoringV H cH →
      ∀ (mode : Fin 3),
        (mode = 0 → cH s(v1_1, a_1) = cH s(v1_1, b_1)) →
        (mode = 1 → cH s(v1_1, a_1) ≠ cH s(v1_1, b_1)) →
        (mode = 2 → cH s(v1_1, a_1) ≠ cH s(v1_1, b_1)) →
        ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
          (∀ x y : V1, x ≠ v1_1 → y ≠ v1_1 → c s(x.1, y.1) = cH s(x, y)) ∧
          c s(v1, a) = cH s(v1_1, a_1) ∧ c s(v2, b) = cH s(v1_1, b_1) ∧
          (mode = 0 → ¬ IsMonoAt G c v1 ∧ ¬ IsMonoAt G c v2) ∧
          (mode = 1 → ¬ IsMonoAt G c v1) ∧
          (mode = 2 → ¬ IsMonoAt G c v2) := by
    intro cH hcH mode hm0 hm1 hm2
    let c1 := cH s(v1_1, a_1)
    let c2 := cH s(v1_1, b_1)
    let G1_adj_eq : ∀ i, colorClassV G1 cH i ≤ colorClassV H cH i := fun i x y h => by
      rw [colorClassV_adj] at h ⊢
      exact ⟨hle_G1 h.1, h.2⟩
    have hcH_deg := (isLinearColoringV_iff_degree H cH).mp hcH
    have hcG1 : IsLinearColoringV G1 cH := (isLinearColoringV_iff_degree G1 cH).mpr fun i =>
      ⟨(hcH_deg i).1.anti (G1_adj_eq i), fun z => (degree_le_of_le (G1_adj_eq i) z).trans ((hcH_deg i).2 z)⟩
    have hb_deg_sub : (colorClassV G1 cH c2).degree b_1 ≤ 1 := by
      have heq_sub : (colorClassV G1 cH c2).degree b_1 + 1 ≤ (colorClassV H cH c2).degree b_1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : insert v1_1 ((colorClassV G1 cH c2).neighborFinset b_1) ⊆
            (colorClassV H cH c2).neighborFinset b_1 := fun x hx => by
          rw [Finset.mem_insert, mem_neighborFinset] at hx
          rw [mem_neighborFinset]
          rcases hx with rfl | hx
          · exact (colorClassV_adj H cH c2 b_1 v1_1).mpr ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), by rw [Sym2.eq_swap]⟩
          · exact G1_adj_eq c2 hx
        have hnv : v1_1 ∉ (colorClassV G1 cH c2).neighborFinset b_1 := fun h => by
          rw [mem_neighborFinset, colorClassV_adj] at h
          exact hnv1b h.1.symm
        rw [← Finset.card_insert_of_notMem hnv]
        exact Finset.card_le_card hsub
      have := (hcH_deg c2).2 b_1
      omega
    fin_cases mode
    · have hce : c1 = c2 := hm0 rfl
      let col2 : V → Fin 2 := fun z => if z = v1 then opp2 c1 else c2
      let c := extendColoring v2 cH col2
      have hv1_zero : (colorClassV G1 cH (opp2 c1)).degree v1_1 = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_neighborFinset, colorClassV_adj] at hy
        rcases honly1 y.1 hy.1 with h2 | ha'
        · exact y.2 h2
        · have hy_a : y = a_1 := Subtype.ext ha'
          rw [hy_a] at hy
          exact (opp2_ne c1).symm (hy.2 : c1 = opp2 c1)
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_diff G hbv1.symm hv12.symm hv2b honly2 cH hcG1
          (opp2 c1) c2 (hce ▸ opp2_ne c1) (hv1_zero.le.trans (Nat.zero_le 1)) hb_deg_sub
      refine ⟨c, hc, fun x y _ _ => extendColoring_ne v2 x.1 y.1 cH col2 x.2 y.2,
        extendColoring_ne v2 v1 a cH col2 h12 hav2,
        (extendColoring_self_left v2 b cH col2).trans (if_neg hbv1),
        fun _ => ⟨not_isMonoAt_of_bichrom_p23 ⟨a, v2, hv1a, hv12, ?_⟩,
          not_isMonoAt_of_bichrom_p23 ⟨b, v1, hv2b, hv12.symm, ?_⟩⟩,
        fun h => by simp at h, fun h => by simp at h⟩
      · have h1 : c s(v1, a) = c1 := extendColoring_ne v2 v1 a cH col2 h12 hav2
        have h2 : c s(v1, v2) = opp2 c1 := by
          rw [Sym2.eq_swap]; exact (extendColoring_self_left v2 v1 cH col2).trans (if_pos rfl)
        rw [h1, h2]; exact (opp2_ne c1).symm
      · have h1 : c s(v2, b) = c2 := (extendColoring_self_left v2 b cH col2).trans (if_neg hbv1)
        have h2 : c s(v2, v1) = opp2 c1 := (extendColoring_self_left v2 v1 cH col2).trans (if_pos rfl)
        rw [h1, h2, hce]; exact (opp2_ne c2).symm
    · have hne : c1 ≠ c2 := hm1 rfl
      let col2 : V → Fin 2 := fun _ => c2
      let c := extendColoring v2 cH col2
      have hv1_zero : (colorClassV G1 cH c2).degree v1_1 = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_neighborFinset, colorClassV_adj] at hy
        rcases honly1 y.1 hy.1 with h2 | ha'
        · exact y.2 h2
        · have hy_a : y = a_1 := Subtype.ext ha'
          rw [hy_a] at hy
          exact hne hy.2
      have hnr : ¬ (colorClassV G1 cH c2).Reachable v1_1 b_1 :=
        not_reachable_of_degree_zero hv1_zero (fun h => hbv1 (congrArg Subtype.val h).symm)
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_same G hbv1.symm hv12.symm hv2b honly2 cH hcG1 c2
          (hv1_zero.le.trans (Nat.zero_le 1)) hb_deg_sub hnr
      refine ⟨c, hc, fun x y _ _ => extendColoring_ne v2 x.1 y.1 cH col2 x.2 y.2,
        extendColoring_ne v2 v1 a cH col2 h12 hav2,
        extendColoring_self_left v2 b cH col2,
        fun h => by simp at h,
        fun _ => not_isMonoAt_of_bichrom_p23 ⟨a, v2, hv1a, hv12, ?_⟩,
        fun h => by simp at h⟩
      have h1 : c s(v1, a) = c1 := extendColoring_ne v2 v1 a cH col2 h12 hav2
      have h2 : c s(v1, v2) = c2 := by rw [Sym2.eq_swap]; exact extendColoring_self_left v2 v1 cH col2
      rw [h1, h2]; exact hne
    · have hne : c1 ≠ c2 := hm2 rfl
      let col2 : V → Fin 2 := fun z => if z = v1 then c1 else c2
      let c := extendColoring v2 cH col2
      have hv1_deg1 : (colorClassV G1 cH c1).degree v1_1 ≤ 1 := by
        have hsub : (colorClassV G1 cH c1).neighborFinset v1_1 ⊆ {a_1} := fun y hy => by
          rw [mem_neighborFinset, colorClassV_adj] at hy
          rw [Finset.mem_singleton]
          rcases honly1 y.1 hy.1 with h2 | ha'
          · exact False.elim (y.2 h2)
          · exact Subtype.ext ha'
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_diff G hbv1.symm hv12.symm hv2b honly2 cH hcG1
          c1 c2 hne hv1_deg1 hb_deg_sub
      refine ⟨c, hc, fun x y _ _ => extendColoring_ne v2 x.1 y.1 cH col2 x.2 y.2,
        extendColoring_ne v2 v1 a cH col2 h12 hav2,
        (extendColoring_self_left v2 b cH col2).trans (if_neg hbv1),
        fun h => by simp at h, fun h => by simp at h,
        fun _ => not_isMonoAt_of_bichrom_p23 ⟨b, v1, hv2b, hv12.symm, ?_⟩⟩
      have h1 : c s(v2, b) = c2 := (extendColoring_self_left v2 b cH col2).trans (if_neg hbv1)
      have h2 : c s(v2, v1) = c1 := (extendColoring_self_left v2 v1 cH col2).trans (if_pos rfl)
      rw [h1, h2]; exact hne.symm
  have hkeep_mono : ∀ (cH : Sym2 V1 → Fin 2) (c : Sym2 V → Fin 2),
      (∀ x y : V1, x ≠ v1_1 → y ≠ v1_1 → c s(x.1, y.1) = cH s(x, y)) →
      c s(v1, a) = cH s(v1_1, a_1) → c s(v2, b) = cH s(v1_1, b_1) →
      ∀ z : V1, z ≠ v1_1 → G.degree z.1 = 2 → IsMonoAt G c z.1 → IsMonoAt H cH z := by
    intro cH c hagree hca hcb z hzv1 _ ⟨col, hcol⟩
    refine ⟨col, fun y hy => ?_⟩
    by_cases hyv1 : y = v1_1
    · subst hyv1
      rcases hy with hG | ⟨hz1, _⟩ | ⟨hzb, _⟩
      · have hza : z = a_1 := Subtype.ext ((honly1 z.1 hG.symm).resolve_left z.2)
        rw [hza] at hcol ⊢
        rw [Sym2.eq_swap, ← hca, Sym2.eq_swap]
        exact hcol v1 hv1a.symm
      · exact False.elim (hzv1 (Subtype.ext hz1))
      · have hz_b : z = b_1 := Subtype.ext hzb
        rw [hz_b] at hcol ⊢
        rw [Sym2.eq_swap, ← hcb, Sym2.eq_swap]
        exact hcol v2 hv2b.symm
    · rcases hy with hG | ⟨hz1, _⟩ | ⟨_, hyb⟩
      · rw [← hagree z y hzv1 hyv1]; exact hcol y.1 hG
      · exact False.elim (hzv1 (Subtype.ext hz1))
      · exact False.elim (hyv1 (Subtype.ext hyb))
  have hres_ok : ∀ (cH : Sym2 V1 → Fin 2) (c : Sym2 V → Fin 2),
      (∀ x y : V1, x ≠ v1_1 → y ≠ v1_1 → c s(x.1, y.1) = cH s(x, y)) →
      c s(v1, a) = cH s(v1_1, a_1) → c s(v2, b) = cH s(v1_1, b_1) →
      (∀ x y : V1, m_res x = some y → ¬ (IsMonoAt H cH x ∧ IsMonoAt H cH y)) →
      ∀ p1 p2 : V, p1 ≠ v1 → p1 ≠ v2 → p2 ≠ v1 → p2 ≠ v2 → mate p1 = some p2 →
      ¬ (IsMonoAt G c p1 ∧ IsMonoAt G c p2) := by
    intro cH c hagree hca hcb hres p1 p2 hp11 hp12 hp21 hp22 hp ⟨hm_1, hm_2⟩
    let q1 : V1 := ⟨p1, hp12⟩
    let q2 : V1 := ⟨p2, hp22⟩
    have hq1v : q1 ≠ v1_1 := fun h => hp11 (congrArg Subtype.val h)
    have hq2v : q2 ≠ v1_1 := fun h => hp21 (congrArg Subtype.val h)
    have hm0 : m_res0 q1 = some q2 := by
      dsimp only [m_res0, restrictMatch_p23, q1, q2]
      rw [hp]; dsimp only; rw [dif_pos (show p2 ∈ S1 from hp22)]
    have hrm : m_res q1 = some q2 := by
      dsimp only [m_res]; rw [if_neg hq1v, hm0]; dsimp only; exact if_neg hq2v
    exact hres q1 q2 hrm
      ⟨hkeep_mono cH c hagree hca hcb q1 hq1v (hmate p1 p2 hp).2.1 hm_1,
       hkeep_mono cH c hagree hca hcb q2 hq2v (hmate p1 p2 hp).2.2.1 hm_2⟩
  by_cases hm1 : ∃ z1 : V, z1 ≠ v2 ∧ mate v1 = some z1
  · obtain ⟨z1, hz1_v2, hmv1⟩ := hm1
    have hz1_v1 : z1 ≠ v1 := (hmate v1 z1 hmv1).1.symm
    let z1_1 : V1 := ⟨z1, hz1_v2⟩
    have hz1v1 : z1_1 ≠ v1_1 := fun h => hz1_v1 (congrArg Subtype.val h)
    have hmz1_none : m_res z1_1 = none := by
      dsimp only [m_res, m_res0, restrictMatch_p23]
      rw [if_neg hz1v1, (hmate v1 z1 hmv1).2.2.2]
      dsimp only; rw [dif_pos (show v1 ∈ S1 from h12)]; dsimp only; exact if_pos rfl
    by_cases hm2 : ∃ z2 : V, z2 ≠ v1 ∧ mate v2 = some z2
    · obtain ⟨z2, hz2_v1, hmv2⟩ := hm2
      have hz2_v2 : z2 ≠ v2 := (hmate v2 z2 hmv2).1.symm
      have hz12 : z1 ≠ z2 := fun h => h12 (isV2Matching_inj hmate hmv1 (h ▸ hmv2))
      let z2_1 : V1 := ⟨z2, hz2_v2⟩
      have hz2v1 : z2_1 ≠ v1_1 := fun h => hz2_v1 (congrArg Subtype.val h)
      have hmz2_none : m_res z2_1 = none := by
        dsimp only [m_res, m_res0, restrictMatch_p23]
        rw [if_neg hz2v1, (hmate v2 z2 hmv2).2.2.2]
        dsimp only; rw [dif_neg (show v2 ∉ S1 from fun h => h rfl)]
      let mateH := addMatchPair_p23 m_res z1_1 z2_1
      have hmateH : IsV2Matching H mateH :=
        isV2Matching_addMatchPair_p23 hm_res (fun h => hz12 (congrArg Subtype.val h))
          ((hdeg_eq z1_1).trans (hmate v1 z1 hmv1).2.2.1)
          ((hdeg_eq z2_1).trans (hmate v2 z2 hmv2).2.2.1) hmz1_none hmz2_none
      obtain ⟨cH, hcH, hnbmH⟩ := ih H hlt1 hdegH hevenH mateH hmateH
      have hres_sub : ∀ x y : V1, m_res x = some y → ¬ (IsMonoAt H cH x ∧ IsMonoAt H cH y) :=
        fun x y hres => by
          have hx1 : x ≠ z1_1 := fun h => by rw [h, hmz1_none] at hres; cases hres
          have hx2 : x ≠ z2_1 := fun h => by rw [h, hmz2_none] at hres; cases hres
          refine hnbmH x y ?_; dsimp only [mateH, addMatchPair_p23]; rw [if_neg hx1, if_neg hx2]; exact hres
      have hnbm_z12 : ¬ (IsMonoAt H cH z1_1 ∧ IsMonoAt H cH z2_1) :=
        hnbmH z1_1 z2_1 (by dsimp only [mateH, addMatchPair_p23]; rw [if_pos rfl])
      by_cases hceq : cH s(v1_1, a_1) = cH s(v1_1, b_1)
      · obtain ⟨c, hc, hagree, hca, hcb, hm0, _, _⟩ :=
          extend_cH cH hcH 0 (fun _ => hceq) (fun h => by cases h) (fun h => by cases h)
        obtain ⟨hbi1, hbi2⟩ := hm0 rfl
        refine ⟨c, hc, nbm_finish_pair_p23 hmate
          (fun _ _ _ ⟨h1, _⟩ => hbi1 h1) (fun _ _ _ ⟨h1, _⟩ => hbi1 h1)
          (fun _ _ _ ⟨h2, _⟩ => hbi2 h2) (hres_ok cH c hagree hca hcb hres_sub)⟩
      · by_cases hz2m : IsMonoAt H cH z2_1
        · have hz1_bi : ¬ IsMonoAt H cH z1_1 := fun h => hnbm_z12 ⟨h, hz2m⟩
          obtain ⟨c, hc, hagree, hca, hcb, _, _, hm2'⟩ :=
            extend_cH cH hcH 2 (fun h => by cases h) (fun h => by cases h) (fun _ => hceq)
          have hbi2 := hm2' rfl
          refine ⟨c, hc, nbm_finish_pair_p23 hmate
            (fun _ _ _ ⟨_, h2⟩ => hbi2 h2)
            (fun z hz hmz ⟨_, hmz'⟩ => by
              have hzq : z = z1 := Option.some.inj (hmz.symm.trans hmv1)
              subst hzq
              exact hz1_bi (hkeep_mono cH c hagree hca hcb z1_1 hz1v1 (hmate v1 z hmv1).2.2.1 hmz'))
            (fun _ _ _ ⟨h2, _⟩ => hbi2 h2)
            (hres_ok cH c hagree hca hcb hres_sub)⟩
        · obtain ⟨c, hc, hagree, hca, hcb, _, hm1', _⟩ :=
            extend_cH cH hcH 1 (fun h => by cases h) (fun _ => hceq) (fun h => by cases h)
          have hbi1 := hm1' rfl
          refine ⟨c, hc, nbm_finish_pair_p23 hmate
            (fun _ _ _ ⟨h1, _⟩ => hbi1 h1)
            (fun _ _ _ ⟨h1, _⟩ => hbi1 h1)
            (fun z hz hmz ⟨_, hmz'⟩ => by
              have hzq : z = z2 := Option.some.inj (hmz.symm.trans hmv2)
              subst hzq
              exact hz2m (hkeep_mono cH c hagree hca hcb z2_1 hz2v1 (hmate v2 z hmv2).2.2.1 hmz'))
            (hres_ok cH c hagree hca hcb hres_sub)⟩
    · obtain ⟨cH, hcH, hnbmH⟩ := ih H hlt1 hdegH hevenH m_res hm_res
      have hno_v2 : ∀ z : V, mate v2 = some z → z = v1 := fun z h => by
        by_contra hne; exact hm2 ⟨z, hne, h⟩
      by_cases hceq : cH s(v1_1, a_1) = cH s(v1_1, b_1)
      · obtain ⟨c, hc, hagree, hca, hcb, hm0, _, _⟩ :=
          extend_cH cH hcH 0 (fun _ => hceq) (fun h => by cases h) (fun h => by cases h)
        obtain ⟨hbi1, hbi2⟩ := hm0 rfl
        refine ⟨c, hc, nbm_finish_pair_p23 hmate
          (fun _ _ _ ⟨h1, _⟩ => hbi1 h1) (fun _ _ _ ⟨h1, _⟩ => hbi1 h1)
          (fun _ _ _ ⟨h2, _⟩ => hbi2 h2) (hres_ok cH c hagree hca hcb hnbmH)⟩
      · obtain ⟨c, hc, hagree, hca, hcb, _, hm1', _⟩ :=
          extend_cH cH hcH 1 (fun h => by cases h) (fun _ => hceq) (fun h => by cases h)
        have hbi1 := hm1' rfl
        refine ⟨c, hc, nbm_finish_pair_p23 hmate
          (fun _ _ _ ⟨h1, _⟩ => hbi1 h1) (fun _ _ _ ⟨h1, _⟩ => hbi1 h1)
          (fun z hz h => False.elim (hz (hno_v2 z h)))
          (hres_ok cH c hagree hca hcb hnbmH)⟩
  · obtain ⟨cH, hcH, hnbmH⟩ := ih H hlt1 hdegH hevenH m_res hm_res
    have hno_v1 : ∀ z : V, mate v1 = some z → z = v2 := fun z h => by
      by_contra hne; exact hm1 ⟨z, hne, h⟩
    by_cases hceq : cH s(v1_1, a_1) = cH s(v1_1, b_1)
    · obtain ⟨c, hc, hagree, hca, hcb, hm0, _, _⟩ :=
        extend_cH cH hcH 0 (fun _ => hceq) (fun h => by cases h) (fun h => by cases h)
      obtain ⟨hbi1, hbi2⟩ := hm0 rfl
      refine ⟨c, hc, nbm_finish_pair_p23 hmate
        (fun _ _ _ ⟨h1, _⟩ => hbi1 h1) (fun _ _ _ ⟨h1, _⟩ => hbi1 h1)
        (fun _ _ _ ⟨h2, _⟩ => hbi2 h2) (hres_ok cH c hagree hca hcb hnbmH)⟩
    · obtain ⟨c, hc, hagree, hca, hcb, _, _, hm2'⟩ :=
        extend_cH cH hcH 2 (fun h => by cases h) (fun h => by cases h) (fun _ => hceq)
      have hbi2 := hm2' rfl
      refine ⟨c, hc, nbm_finish_pair_p23 hmate
        (fun _ _ _ ⟨_, h2⟩ => hbi2 h2)
        (fun z hz h => False.elim (hz (hno_v1 z h)))
        (fun _ _ _ ⟨h2, _⟩ => hbi2 h2)
        (hres_ok cH c hagree hca hcb hnbmH)⟩

/-- Case 2 (`matchingNBM_adj_v2_extend`): ANY adjacent degree-2 pair `{v1, v2}` reduces cleanly to
smaller `2`-degenerate `{2, 4}`-regular graphs for `SatisfiesMatchingNBM`. -/
theorem matchingNBM_adj_v2_extend {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (heven : IsEvenDeg24 G)
    (ih : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj],
      Fintype.card U < Fintype.card V → IsDegenerateV H 2 → IsEvenDeg24 H →
      ∀ (mateH : U → Option U), IsV2Matching H mateH →
      ∃ cH : Sym2 U → Fin 2, SatisfiesMatchingNBM H mateH cH)
    {v1 v2 : V}
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2) (hv12 : G.Adj v1 v2)
    (mate : V → Option V) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 V → Fin 2, SatisfiesMatchingNBM G mate c := by
  classical
  have h12 : v1 ≠ v2 := hv12.ne
  obtain ⟨x1, x2, hx12, h1x1, h1x2, ho1⟩ := exists_pair_of_degree_eq_two G hv1
  have h_ex1 : ∃ a : V, a ≠ v2 ∧ G.Adj v1 a ∧ ∀ z, G.Adj v1 z → z = v2 ∨ z = a := by
    rcases (ho1 v2).mp hv12 with rfl | rfl
    · exact ⟨x2, hx12.symm, h1x2, fun z hz => (ho1 z).mp hz⟩
    · exact ⟨x1, hx12, h1x1, fun z hz => ((ho1 z).mp hz).symm⟩
  obtain ⟨a, hav2, hv1a, honly1⟩ := h_ex1
  obtain ⟨y1, y2, hy12, h2y1, h2y2, ho2⟩ := exists_pair_of_degree_eq_two G hv2
  have h_ex2 : ∃ b : V, b ≠ v1 ∧ G.Adj v2 b ∧ ∀ z, G.Adj v2 z → z = v1 ∨ z = b := by
    rcases (ho2 v1).mp hv12.symm with rfl | rfl
    · exact ⟨y2, hy12.symm, h2y2, fun z hz => (ho2 z).mp hz⟩
    · exact ⟨y1, hy12, h2y1, fun z hz => ((ho2 z).mp hz).symm⟩
  obtain ⟨b, hbv1, hv2b, honly2⟩ := h_ex2
  by_cases hab : a = b
  · subst hab
    have hav1 : a ≠ v1 := hv1a.ne.symm
    rcases heven a with ha2 | ha4
    · -- Subcase 2a: isolated `C_3` `{a, v1, v2}`
      obtain ⟨_, _, _, _, _, hoa⟩ := exists_pair_of_degree_eq_two G ha2
      have honlya : ∀ z, G.Adj a z → z = v1 ∨ z = v2 := fun z hz => by
        rcases (hoa v1).mp hv1a.symm with rfl | rfl <;> rcases (hoa v2).mp hv2b.symm with rfl | rfl
        · exact False.elim (h12 rfl)
        · exact (hoa z).mp hz
        · exact ((hoa z).mp hz).symm
        · exact False.elim (h12 rfl)
      let S : Set V := {y : V | y ≠ a ∧ y ≠ v1 ∧ y ≠ v2}
      let VS := {y : V // y ∈ S}
      let H := G.induce S
      have hltS : Fintype.card VS < Fintype.card V :=
        Fintype.card_subtype_lt (p := fun y : V => y ∈ S) (x := a) (fun h => h.1 rfl)
      have hdegH : IsDegenerateV H 2 := isDegenerateV_induce G hdeg S
      have hS_closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := fun x hx y hxy =>
        ⟨fun h => by subst h; exact (honlya x hxy.symm).elim hx.2.1 hx.2.2,
         fun h => by subst h; exact (honly1 x hxy.symm).elim hx.2.2 hx.1,
         fun h => by subst h; exact (honly2 x hxy.symm).elim hx.2.1 hx.1⟩
      have hdeg_eq : ∀ x : VS, H.degree x = G.degree x.1 := fun x =>
        degree_induce_eq_of_closed G S x (hS_closed x.1 x.2)
      have hevenH : IsEvenDeg24 H := fun x => (hdeg_eq x).symm ▸ heven x.1
      let m_res : VS → Option VS := restrictMatch_p23 S mate
      have hm_res : IsV2Matching H m_res :=
        isV2Matching_restrictMatch_p23 hmate (fun x hx => (hdeg_eq x).trans hx)
      have hkeep_mono : ∀ (cH : Sym2 VS → Fin 2) (c : Sym2 V → Fin 2),
          (∀ x y : VS, c s(x.1, y.1) = cH s(x, y)) →
          ∀ z : VS, G.degree z.1 = 2 → IsMonoAt G c z.1 → IsMonoAt H cH z := by
        intro cH c hagree z _ ⟨col, hcol⟩
        refine ⟨col, fun y hy => ?_⟩
        rw [← hagree z y]; exact hcol y.1 hy
      have solve_with_no_ext : ∀ (x0 x1 x2 : V) (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx12 : x1 ≠ x2)
          (hx0_in : x0 = a ∨ x0 = v1 ∨ x0 = v2)
          (hx1_in : x1 = a ∨ x1 = v1 ∨ x1 = v2)
          (hx2_in : x2 = a ∨ x2 = v1 ∨ x2 = v2)
          (hx0_no : ∀ z : V, z ∈ S → mate x0 ≠ some z),
          ∃ c : Sym2 V → Fin 2, SatisfiesMatchingNBM G mate c := by
        intro x0 x1 x2 hx01 hx02 hx12 hx0_in hx1_in hx2_in hx0_no
        obtain ⟨cH, hcH, hnbmH⟩ := ih H hltS hdegH hevenH m_res hm_res
        obtain ⟨c, hc, hagree, hbi1, hbi2⟩ :=
          adj_v2_iso_c3_build_p23 hav1 hav2 h12 hv1a hv2b hv12 honlya honly1 honly2
            hx01 hx02 hx12 hx0_in hx1_in hx2_in cH hcH
        have notS : ∀ t : V, (t = a ∨ t = v1 ∨ t = v2) → t ∉ S := fun t ht => by
          rcases ht with rfl | rfl | rfl <;> simp [S]
        have hx0_ext : ∀ z : V, mate x0 = some z → ¬ (IsMonoAt G c x0 ∧ IsMonoAt G c z) := fun z hz ⟨_, hmz⟩ => by
          by_cases hzS : z ∈ S
          · exact hx0_no z hzS hz
          · have hzT : z = a ∨ z = v1 ∨ z = v2 := by by_contra h; push Not at h; exact hzS h
            by_cases hz1 : z = x1
            · exact hbi1 (hz1 ▸ hmz)
            · by_cases hz2 : z = x2
              · exact hbi2 (hz2 ▸ hmz)
              · have hz_eq : z = x0 := three_elem_eq_other hx01 hx02 hx12 hx0_in hx1_in hx2_in hzT hz1 hz2
                exact (hmate x0 z (hz_eq ▸ hz)).1 hz_eq.symm
        refine ⟨c, hc, fun p1 p2 hp ⟨hm_1, hm_2⟩ => ?_⟩
        by_cases hp1S : p1 ∈ S
        · by_cases hp2S : p2 ∈ S
          · have hrm : m_res ⟨p1, hp1S⟩ = some ⟨p2, hp2S⟩ := by
              dsimp only [m_res, restrictMatch_p23]; rw [hp]; dsimp only; rw [dif_pos hp2S]
            exact hnbmH ⟨p1, hp1S⟩ ⟨p2, hp2S⟩ hrm
              ⟨hkeep_mono cH c hagree ⟨p1, hp1S⟩ (hmate p1 p2 hp).2.1 hm_1,
               hkeep_mono cH c hagree ⟨p2, hp2S⟩ (hmate p1 p2 hp).2.2.1 hm_2⟩
          · have hp2_not : p2 = a ∨ p2 = v1 ∨ p2 = v2 := by by_contra h; push Not at h; exact hp2S h
            by_cases h21 : p2 = x1
            · exact hbi1 (h21 ▸ hm_2)
            · by_cases h22 : p2 = x2
              · exact hbi2 (h22 ▸ hm_2)
              · have hp20 : p2 = x0 := three_elem_eq_other hx01 hx02 hx12 hx0_in hx1_in hx2_in hp2_not h21 h22
                exact hx0_ext p1 (hp20 ▸ (hmate p1 p2 hp).2.2.2) ⟨hp20 ▸ hm_2, hm_1⟩
        · by_cases h11 : p1 = x1
          · exact hbi1 (h11 ▸ hm_1)
          · by_cases h12' : p1 = x2
            · exact hbi2 (h12' ▸ hm_1)
            · have hp1_not : p1 = a ∨ p1 = v1 ∨ p1 = v2 := by by_contra h; push Not at h; exact hp1S h
              have hp10 : p1 = x0 := three_elem_eq_other hx01 hx02 hx12 hx0_in hx1_in hx2_in hp1_not h11 h12'
              exact hx0_ext p2 (hp10 ▸ hp) ⟨hp10 ▸ hm_1, hm_2⟩
      have solve_two_ext : ∀ (y0 y1 y2 : V) (hy01 : y0 ≠ y1) (hy02 : y0 ≠ y2) (hy12 : y1 ≠ y2)
          (hy0_in : y0 = a ∨ y0 = v1 ∨ y0 = v2)
          (hy1_in : y1 = a ∨ y1 = v1 ∨ y1 = v2)
          (hy2_in : y2 = a ∨ y2 = v1 ∨ y2 = v2)
          {z0 z1 : V} (hz0S : z0 ∈ S) (hz1S : z1 ∈ S)
          (hm0 : mate y0 = some z0) (hm1 : mate y1 = some z1),
          ∃ c : Sym2 V → Fin 2, SatisfiesMatchingNBM G mate c := by
        intro y0 y1 y2 hy01 hy02 hy12 hy0_in hy1_in hy2_in z0 z1 hz0S hz1S hm0 hm1
        have hz01 : z0 ≠ z1 := fun h => hy01 (isV2Matching_inj hmate hm0 (h ▸ hm1))
        let z0_S : VS := ⟨z0, hz0S⟩
        let z1_S : VS := ⟨z1, hz1S⟩
        have hy0T : y0 ∉ S := by rcases hy0_in with rfl | rfl | rfl <;> simp [S]
        have hy1T : y1 ∉ S := by rcases hy1_in with rfl | rfl | rfl <;> simp [S]
        have hmz0 : m_res z0_S = none :=
          restrictMatch_none_of_ext_p23 (hmate y0 z0 hm0).2.2.2 hy0T
        have hmz1 : m_res z1_S = none :=
          restrictMatch_none_of_ext_p23 (hmate y1 z1 hm1).2.2.2 hy1T
        let mateH := addMatchPair_p23 m_res z0_S z1_S
        have hmateH : IsV2Matching H mateH :=
          isV2Matching_addMatchPair_p23 hm_res (fun h => hz01 (congrArg Subtype.val h))
            ((hdeg_eq z0_S).trans (hmate y0 z0 hm0).2.2.1)
            ((hdeg_eq z1_S).trans (hmate y1 z1 hm1).2.2.1) hmz0 hmz1
        obtain ⟨cH, hcH, hnbmH⟩ := ih H hltS hdegH hevenH mateH hmateH
        have hres_sub : ∀ x y : VS, m_res x = some y → ¬ (IsMonoAt H cH x ∧ IsMonoAt H cH y) :=
          fun x y hres => by
            have hx0 : x ≠ z0_S := fun h => by rw [h, hmz0] at hres; cases hres
            have hx1 : x ≠ z1_S := fun h => by rw [h, hmz1] at hres; cases hres
            refine hnbmH x y ?_; dsimp only [mateH, addMatchPair_p23]; rw [if_neg hx0, if_neg hx1]; exact hres
        have hnbm_z01 : ¬ (IsMonoAt H cH z0_S ∧ IsMonoAt H cH z1_S) :=
          hnbmH z0_S z1_S (by dsimp only [mateH, addMatchPair_p23]; rw [if_pos rfl])
        have finish_chosen : ∀ (x0 x1 x2 : V) (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx12 : x1 ≠ x2)
            (hx0_in : x0 = a ∨ x0 = v1 ∨ x0 = v2) (hx1_in : x1 = a ∨ x1 = v1 ∨ x1 = v2)
            (hx2_in : x2 = a ∨ x2 = v1 ∨ x2 = v2) (zx : VS),
            G.degree zx.1 = 2 → mate x0 = some zx.1 → ¬ IsMonoAt H cH zx →
            ∃ c : Sym2 V → Fin 2, SatisfiesMatchingNBM G mate c := by
          intro x0 x1 x2 hx01 hx02 hx12 hx0_i hx1_i hx2_i zx hdz hmx0 hzx_bi
          obtain ⟨c, hc, hagree, hbi1, hbi2⟩ :=
            adj_v2_iso_c3_build_p23 hav1 hav2 h12 hv1a hv2b hv12 honlya honly1 honly2
              hx01 hx02 hx12 hx0_i hx1_i hx2_i cH hcH
          refine ⟨c, hc, fun p1 p2 hp ⟨hm_1, hm_2⟩ => ?_⟩
          by_cases hp1S : p1 ∈ S
          · by_cases hp2S : p2 ∈ S
            · have hrm : m_res ⟨p1, hp1S⟩ = some ⟨p2, hp2S⟩ := by
                dsimp only [m_res, restrictMatch_p23]; rw [hp]; dsimp only; rw [dif_pos hp2S]
              exact hres_sub ⟨p1, hp1S⟩ ⟨p2, hp2S⟩ hrm
                ⟨hkeep_mono cH c hagree ⟨p1, hp1S⟩ (hmate p1 p2 hp).2.1 hm_1,
                 hkeep_mono cH c hagree ⟨p2, hp2S⟩ (hmate p1 p2 hp).2.2.1 hm_2⟩
            · have hp2_not : p2 = a ∨ p2 = v1 ∨ p2 = v2 := by by_contra h; push Not at h; exact hp2S h
              by_cases h21 : p2 = x1
              · exact hbi1 (h21 ▸ hm_2)
              · by_cases h22 : p2 = x2
                · exact hbi2 (h22 ▸ hm_2)
                · have hp20 : p2 = x0 := three_elem_eq_other hx01 hx02 hx12 hx0_i hx1_i hx2_i hp2_not h21 h22
                  have hp1z : p1 = zx.1 := Option.some.inj ((hmate p1 p2 hp).2.2.2.symm.trans (hp20 ▸ hmx0))
                  exact hzx_bi (hkeep_mono cH c hagree zx hdz (hp1z ▸ hm_1))
          · by_cases h11 : p1 = x1
            · exact hbi1 (h11 ▸ hm_1)
            · by_cases h12' : p1 = x2
              · exact hbi2 (h12' ▸ hm_1)
              · have hp1_not : p1 = a ∨ p1 = v1 ∨ p1 = v2 := by by_contra h; push Not at h; exact hp1S h
                have hp10 : p1 = x0 := three_elem_eq_other hx01 hx02 hx12 hx0_i hx1_i hx2_i hp1_not h11 h12'
                have hp2z : p2 = zx.1 := Option.some.inj (hp.symm.trans (hp10 ▸ hmx0))
                exact hzx_bi (hkeep_mono cH c hagree zx hdz (hp2z ▸ hm_2))
        by_cases hz1m : IsMonoAt H cH z1_S
        · exact finish_chosen y0 y1 y2 hy01 hy02 hy12 hy0_in hy1_in hy2_in z0_S
            (hmate y0 z0 hm0).2.2.1 hm0 (fun h => hnbm_z01 ⟨h, hz1m⟩)
        · exact finish_chosen y1 y0 y2 hy01.symm hy12 hy02 hy1_in hy0_in hy2_in z1_S
            (hmate y1 z1 hm1).2.2.1 hm1 hz1m
      by_cases hea : ∃ za ∈ S, mate a = some za
      · obtain ⟨za, hzaS, hma⟩ := hea
        by_cases he1 : ∃ z1 ∈ S, mate v1 = some z1
        · obtain ⟨z1, hz1S, hmv1⟩ := he1
          exact solve_two_ext a v1 v2 hav1 hav2 h12 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
            hzaS hz1S hma hmv1
        · by_cases he2 : ∃ z2 ∈ S, mate v2 = some z2
          · obtain ⟨z2, hz2S, hmv2⟩ := he2
            exact solve_two_ext a v2 v1 hav2 hav1 h12.symm (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
              hzaS hz2S hma hmv2
          · exact solve_with_no_ext v1 a v2 hav1.symm h12 hav2
              (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl))
              (fun z hzS hm => by push Not at he1; exact he1 z hzS hm)
      · by_cases he1 : ∃ z1 ∈ S, mate v1 = some z1
        · obtain ⟨z1, hz1S, hmv1⟩ := he1
          by_cases he2 : ∃ z2 ∈ S, mate v2 = some z2
          · obtain ⟨z2, hz2S, hmv2⟩ := he2
            exact solve_two_ext v1 v2 a h12 hav1.symm hav2.symm
              (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) hz1S hz2S hmv1 hmv2
          · exact solve_with_no_ext a v1 v2 hav1 hav2 h12
              (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
              (fun z hzS hm => by push Not at hea; exact hea z hzS hm)
        · exact solve_with_no_ext a v1 v2 hav1 hav2 h12
            (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
            (fun z hzS hm => by push Not at hea; exact hea z hzS hm)
    · -- Subcase 2b: `K_3` pendant (`G.degree a = 4`)
      let u := a
      have hu4 : G.degree u = 4 := ha4
      have huv1 : G.Adj u v1 := hv1a.symm
      have huv2 : G.Adj u v2 := hv2b.symm
      have honly1' : ∀ z, G.Adj v1 z → z = u ∨ z = v2 := fun z hz => (honly1 z hz).symm
      have honly2' : ∀ z, G.Adj v2 z → z = u ∨ z = v1 := fun z hz => (honly2 z hz).symm
      let V1 := {y : V // y ≠ v2}
      let G1 := G.induce ({y : V | y ≠ v2} : Set V)
      let v1_1 : V1 := ⟨v1, h12⟩
      let V12 := {x : V1 // x ≠ v1_1}
      let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
      let u12 : V12 := ⟨⟨u, huv2.ne⟩, fun h => huv1.ne (congrArg Subtype.val h)⟩
      have hlt12 : Fintype.card V12 < Fintype.card V :=
        (card_subtype_ne_lt v1_1).trans (card_subtype_ne_lt v2)
      have hdeg12 : IsDegenerateV G12 2 := isDegenerateV_induce G1 (isDegenerateV_induce G hdeg _) _
      have hdeg12_eq : ∀ z : V12, G.degree z.1.1 = 2 → G12.degree z = 2 := fun z hz2 => by
        have hzu : z.1.1 ≠ u := fun h => by rw [h, hu4] at hz2; omega
        have hnot1 : ¬ G1.Adj z.1 v1_1 := fun hadj => by
          rcases honly1' z.1.1 hadj.symm with h | h <;> [exact hzu h; exact z.1.2 h]
        have hnot2 : ¬ G.Adj z.1.1 v2 := fun hadj => by
          rcases honly2' z.1.1 hadj.symm with h | h <;> [exact hzu h; exact z.2 (Subtype.ext h)]
        exact (degree_induce_ne_eq_of_not_adj G1 z.2 hnot1).trans
          ((degree_induce_ne_eq_of_not_adj G z.1.2 hnot2).trans hz2)
      have hdeg_u12 : G12.degree u12 = 2 := by
        convert degree_induce2_eq_two G h12 huv1 huv2 hu4
      have heven12 : IsEvenDeg24 G12 := fun z => by
        by_cases hzu : z = u12
        · rw [hzu, hdeg_u12]; exact Or.inl rfl
        · have hzu' : z.1.1 ≠ u := fun h => hzu (Subtype.ext (Subtype.ext h))
          have hnot1 : ¬ G1.Adj z.1 v1_1 := fun hadj => by
            rcases honly1' z.1.1 hadj.symm with h | h <;> [exact hzu' h; exact z.1.2 h]
          have hnot2 : ¬ G.Adj z.1.1 v2 := fun hadj => by
            rcases honly2' z.1.1 hadj.symm with h | h <;> [exact hzu' h; exact z.2 (Subtype.ext h)]
          have hd1 : G12.degree z = G1.degree z.1 := degree_induce_ne_eq_of_not_adj G1 z.2 hnot1
          have hd0 : G1.degree z.1 = G.degree z.1.1 := degree_induce_ne_eq_of_not_adj G z.1.2 hnot2
          rw [hd1, hd0]
          exact heven z.1.1
      let SV12 : Set V := {x : V | x ≠ v2 ∧ x ≠ v1}
      let eqV12 : V12 ≃ {x : V // x ∈ SV12} :=
        { toFun := fun z => ⟨z.1.1, ⟨z.1.2, fun h => z.2 (Subtype.ext h)⟩⟩
          invFun := fun z => ⟨⟨z.1, z.2.1⟩, fun h => z.2.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let m_res : V12 → Option V12 := fun x =>
        (restrictMatch_p23 SV12 mate (eqV12 x)).map eqV12.symm
      have hm_res : IsV2Matching G12 m_res := by
        have hmS : IsV2Matching (G.induce SV12) (restrictMatch_p23 SV12 mate) :=
          isV2Matching_restrictMatch_p23 hmate (fun x hx => by
            have := hdeg12_eq (eqV12.symm x) hx
            rwa [degree_map_equiv_p19 eqV12 G12 (G.induce SV12) (fun _ _ => Iff.rfl) (eqV12.symm x)] at this)
        intro x y hxy
        dsimp only [m_res] at hxy
        cases hm : restrictMatch_p23 SV12 mate (eqV12 x) with
        | none => simp [hm] at hxy
        | some w =>
          rw [hm, Option.map_some] at hxy
          rcases Option.some.inj hxy with rfl
          have hinfo := hmS (eqV12 x) w hm
          refine ⟨fun h => hinfo.1 (congrArg eqV12 h),
            hdeg12_eq x (hmate x.1.1 w.1 (restrictMatch_eq_some_p23 hm)).2.1,
            hdeg12_eq (eqV12.symm w) (hmate x.1.1 w.1 (restrictMatch_eq_some_p23 hm)).2.2.1, ?_⟩
          dsimp only [m_res]; rw [eqV12.apply_symm_apply w, hinfo.2.2.2]; simp
      have hres_eq_some : ∀ {x y : V12}, m_res x = some y → mate x.1.1 = some y.1.1 := fun {x y} h => by
        dsimp only [m_res] at h
        cases hm : restrictMatch_p23 SV12 mate (eqV12 x) with
        | none => simp [hm] at h
        | some w =>
          rw [hm, Option.map_some] at h; rcases Option.some.inj h with rfl
          exact restrictMatch_eq_some_p23 (S := SV12) hm
      have hkeep_mono : ∀ (c12 : Sym2 V12 → Fin 2) (c : Sym2 V → Fin 2),
          (∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y)) →
          ∀ z : V12, G.degree z.1.1 = 2 → IsMonoAt G c z.1.1 → IsMonoAt G12 c12 z := by
        intro c12 c hagree z hz2 ⟨col, hcol⟩
        have hzu : z.1.1 ≠ u := fun h => by rw [h, hu4] at hz2; omega
        have hnot1 : ¬ G.Adj z.1.1 v1 := fun hadj => (honly1' z.1.1 hadj.symm).elim hzu z.1.2
        have hnot2 : ¬ G.Adj z.1.1 v2 := fun hadj => (honly2' z.1.1 hadj.symm).elim hzu (fun h => z.2 (Subtype.ext h))
        refine ⟨col, fun y hy => ?_⟩
        exact (hagree z y).symm.trans (hcol y.1.1 hy)
      have hres_ok : ∀ (c12 : Sym2 V12 → Fin 2) (c : Sym2 V → Fin 2),
          (∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y)) →
          (∀ x y : V12, m_res x = some y → ¬ (IsMonoAt G12 c12 x ∧ IsMonoAt G12 c12 y)) →
          ∀ p1 p2 : V, p1 ≠ v1 → p1 ≠ v2 → p2 ≠ v1 → p2 ≠ v2 → mate p1 = some p2 →
          ¬ (IsMonoAt G c p1 ∧ IsMonoAt G c p2) := by
        intro c12 c hagree hres p1 p2 hp11 hp12 hp21 hp22 hp ⟨hm_1, hm_2⟩
        let q1 : V12 := ⟨⟨p1, hp12⟩, fun h => hp11 (congrArg Subtype.val h)⟩
        let q2 : V12 := ⟨⟨p2, hp22⟩, fun h => hp21 (congrArg Subtype.val h)⟩
        have hrm : m_res q1 = some q2 := by
          dsimp only [m_res, restrictMatch_p23]
          change Option.map eqV12.symm (match mate p1 with | none => none | some w => if hw : w ∈ SV12 then some ⟨w, hw⟩ else none) = some q2
          rw [hp]; dsimp only; rw [dif_pos ⟨hp22, hp21⟩]; rfl
        exact hres q1 q2 hrm
          ⟨hkeep_mono c12 c hagree q1 (hmate p1 p2 hp).2.1 hm_1,
           hkeep_mono c12 c hagree q2 (hmate p1 p2 hp).2.2.1 hm_2⟩
      have hu_dich : ∀ c12 : Sym2 V12 → Fin 2,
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
        have hmz1_none : m_res z1_12 = none := by
          dsimp only [m_res, restrictMatch_p23]
          change Option.map eqV12.symm (match mate z1 with | none => none | some w => if hw : w ∈ SV12 then some ⟨w, hw⟩ else none) = none
          rw [(hmate v1 z1 hmv1).2.2.2]; dsimp only; rw [dif_neg (fun h => h.2 rfl)]; rfl
        by_cases hm2 : ∃ z2 : V, z2 ≠ v1 ∧ mate v2 = some z2
        · obtain ⟨z2, hz2_v1, hmv2⟩ := hm2
          have hz2_v2 : z2 ≠ v2 := (hmate v2 z2 hmv2).1.symm
          have hz12 : z1 ≠ z2 := fun h => h12 (isV2Matching_inj hmate hmv1 (h ▸ hmv2))
          let z2_12 : V12 := ⟨⟨z2, hz2_v2⟩, fun h => hz2_v1 (congrArg Subtype.val h)⟩
          have hmz2_none : m_res z2_12 = none := by
            dsimp only [m_res, restrictMatch_p23]
            change Option.map eqV12.symm (match mate z2 with | none => none | some w => if hw : w ∈ SV12 then some ⟨w, hw⟩ else none) = none
            rw [(hmate v2 z2 hmv2).2.2.2]; dsimp only; rw [dif_neg (fun h => h.1 rfl)]; rfl
          let mate12 := addMatchPair_p23 m_res z1_12 z2_12
          have hmate12 : IsV2Matching G12 mate12 :=
            isV2Matching_addMatchPair_p23 hm_res (fun h => hz12 (congrArg (fun t : V12 => t.1.1) h))
              (hdeg12_eq z1_12 (hmate v1 z1 hmv1).2.2.1) (hdeg12_eq z2_12 (hmate v2 z2 hmv2).2.2.1)
              hmz1_none hmz2_none
          obtain ⟨c12, hc12, hnbm12⟩ := ih G12 hlt12 hdeg12 heven12 mate12 hmate12
          have hres_sub : ∀ x y : V12, m_res x = some y → ¬ (IsMonoAt G12 c12 x ∧ IsMonoAt G12 c12 y) :=
            fun x y hres => by
              have hx1 : x ≠ z1_12 := fun h => by rw [h, hmz1_none] at hres; cases hres
              have hx2 : x ≠ z2_12 := fun h => by rw [h, hmz2_none] at hres; cases hres
              refine hnbm12 x y ?_; dsimp only [mate12, addMatchPair_p23]; rw [if_neg hx1, if_neg hx2]; exact hres
          have hnbm_z12 : ¬ (IsMonoAt G12 c12 z1_12 ∧ IsMonoAt G12 c12 z2_12) :=
            hnbm12 z1_12 z2_12 (by dsimp only [mate12, addMatchPair_p23]; rw [if_pos rfl])
          rcases hu_dich c12 with ⟨b, hb0⟩ | hbi_u
          · obtain ⟨c, hc, hagree, hbi1, hbi2⟩ :=
              k3_pendant_extend_mono_u_p23 hu4 hv1 hv2 huv1 huv2 hv12 honly1' honly2' c12 hc12 b hb0
            exact ⟨c, hc, nbm_finish_pair_p23 hmate
              (fun _ _ _ ⟨h1, _⟩ => hbi1 h1) (fun _ _ _ ⟨h1, _⟩ => hbi1 h1)
              (fun _ _ _ ⟨h2, _⟩ => hbi2 h2) (hres_ok c12 c hagree hres_sub)⟩
          · by_cases hz2m : IsMonoAt G12 c12 z2_12
            · have hz1_bi : ¬ IsMonoAt G12 c12 z1_12 := fun h => hnbm_z12 ⟨h, hz2m⟩
              obtain ⟨c, hc, hagree, hbi2⟩ :=
                k3_pendant_extend_bi_v2_p23 hu4 hv1 hv2 huv1 huv2 hv12 honly1' honly2' c12 hc12 hbi_u
              refine ⟨c, hc, nbm_finish_pair_p23 hmate
                (fun _ _ _ ⟨_, h2⟩ => hbi2 h2)
                (fun z _ hmz ⟨_, hmz'⟩ => by
                  have hzq : z = z1 := Option.some.inj (hmz.symm.trans hmv1)
                  subst hzq
                  exact hz1_bi (hkeep_mono c12 c hagree z1_12 (hmate v1 z hmv1).2.2.1 hmz'))
                (fun _ _ _ ⟨h2, _⟩ => hbi2 h2)
                (hres_ok c12 c hagree hres_sub)⟩
            · obtain ⟨c, hc, hagree, hbi1⟩ :=
                k3_pendant_extend_bi_v1_p23 hu4 hv1 hv2 huv1 huv2 hv12 honly1' honly2' c12 hc12 hbi_u
              refine ⟨c, hc, nbm_finish_pair_p23 hmate
                (fun _ _ _ ⟨h1, _⟩ => hbi1 h1) (fun _ _ _ ⟨h1, _⟩ => hbi1 h1)
                (fun z _ hmz ⟨_, hmz'⟩ => by
                  have hzq : z = z2 := Option.some.inj (hmz.symm.trans hmv2)
                  subst hzq
                  exact hz2m (hkeep_mono c12 c hagree z2_12 (hmate v2 z hmv2).2.2.1 hmz'))
                (hres_ok c12 c hagree hres_sub)⟩
        · obtain ⟨c12, hc12, hnbm12⟩ := ih G12 hlt12 hdeg12 heven12 m_res hm_res
          have hno_v2 : ∀ z : V, mate v2 = some z → z = v1 := fun z h => by
            by_contra hne; exact hm2 ⟨z, hne, h⟩
          rcases hu_dich c12 with ⟨b, hb0⟩ | hbi_u
          · obtain ⟨c, hc, hagree, hbi1, hbi2⟩ :=
              k3_pendant_extend_mono_u_p23 hu4 hv1 hv2 huv1 huv2 hv12 honly1' honly2' c12 hc12 b hb0
            exact ⟨c, hc, nbm_finish_pair_p23 hmate
              (fun _ _ _ ⟨h1, _⟩ => hbi1 h1) (fun _ _ _ ⟨h1, _⟩ => hbi1 h1)
              (fun _ _ _ ⟨h2, _⟩ => hbi2 h2) (hres_ok c12 c hagree hnbm12)⟩
          · obtain ⟨c, hc, hagree, hbi1⟩ :=
              k3_pendant_extend_bi_v1_p23 hu4 hv1 hv2 huv1 huv2 hv12 honly1' honly2' c12 hc12 hbi_u
            exact ⟨c, hc, nbm_finish_pair_p23 hmate
              (fun _ _ _ ⟨h1, _⟩ => hbi1 h1) (fun _ _ _ ⟨h1, _⟩ => hbi1 h1)
              (fun z hz h => False.elim (hz (hno_v2 z h))) (hres_ok c12 c hagree hnbm12)⟩
      · obtain ⟨c12, hc12, hnbm12⟩ := ih G12 hlt12 hdeg12 heven12 m_res hm_res
        have hno_v1 : ∀ z : V, mate v1 = some z → z = v2 := fun z h => by
          by_contra hne; exact hm1 ⟨z, hne, h⟩
        rcases hu_dich c12 with ⟨b, hb0⟩ | hbi_u
        · obtain ⟨c, hc, hagree, hbi1, hbi2⟩ :=
            k3_pendant_extend_mono_u_p23 hu4 hv1 hv2 huv1 huv2 hv12 honly1' honly2' c12 hc12 b hb0
          exact ⟨c, hc, nbm_finish_pair_p23 hmate
            (fun _ _ _ ⟨h1, _⟩ => hbi1 h1) (fun _ _ _ ⟨h1, _⟩ => hbi1 h1)
            (fun _ _ _ ⟨h2, _⟩ => hbi2 h2) (hres_ok c12 c hagree hnbm12)⟩
        · obtain ⟨c, hc, hagree, hbi2⟩ :=
            k3_pendant_extend_bi_v2_p23 hu4 hv1 hv2 huv1 huv2 hv12 honly1' honly2' c12 hc12 hbi_u
          exact ⟨c, hc, nbm_finish_pair_p23 hmate
            (fun _ _ _ ⟨_, h2⟩ => hbi2 h2) (fun z hz h => False.elim (hz (hno_v1 z h)))
            (fun _ _ _ ⟨h2, _⟩ => hbi2 h2) (hres_ok c12 c hagree hnbm12)⟩
  · exact adj_v2_p4_contract_extend_p23 hdeg heven ih hv1 hv2 hv12 hab hav2 hbv1 hv1a hv2b honly1 honly2 mate hmate


/-- Case 3 (`matchingNBM_twinC4_extend`): Full Twin-`C_4` pivot closure for `SatisfiesMatchingNBM`
with zero `sigma` assumptions and zero degree growth. -/
theorem matchingNBM_twinC4_extend {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (heven : IsEvenDeg24 G)
    (ih : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj],
      Fintype.card U < Fintype.card V → IsDegenerateV H 2 → IsEvenDeg24 H →
      ∀ (mateH : U → Option U), IsV2Matching H mateH →
      ∃ cH : Sym2 U → Fin 2, SatisfiesMatchingNBM H mateH cH)
    {u w v1 v2 : V}
    (hu4 : G.degree u = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (hwv1 : G.Adj w v1)
    (huv2 : G.Adj u v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (huw : u ≠ w)
    (mate : V → Option V) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 V → Fin 2, SatisfiesMatchingNBM G mate c := by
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
  have huw12 : u12 ≠ w12 := fun h => huw (congrArg (fun a : V12 => a.1.1) h)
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
  have hlt12 : Fintype.card V12 < Fintype.card V :=
    (card_subtype_ne_lt v1_1).trans (card_subtype_ne_lt v2)
  have hdeg12 : IsDegenerateV G12 2 := isDegenerateV_induce G1 (isDegenerateV_induce G hdeg _) _
  have hdeg_u12 : G12.degree u12 = 2 := by convert degree_induce2_eq_two G h12 huv1 huv2 hu4
  have hdeg_w12 : G12.degree w12 = 2 := by convert degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  have hdeg12_eq : ∀ z : V12, G.degree z.1.1 = 2 → G12.degree z = 2 := fun z hz2 => by
    have hzu : z.1.1 ≠ u := fun h => by rw [h, hu4] at hz2; omega
    have hzw : z.1.1 ≠ w := fun h => by rw [h, hw4] at hz2; omega
    have hnot1 : ¬ G1.Adj z.1 v1_1 := fun hadj => by
      rcases honly1 z.1.1 hadj.symm with h | h <;> [exact hzu h; exact hzw h]
    have hnot2 : ¬ G.Adj z.1.1 v2 := fun hadj => by
      rcases honly2 z.1.1 hadj.symm with h | h <;> [exact hzu h; exact hzw h]
    exact (degree_induce_ne_eq_of_not_adj G1 z.2 hnot1).trans
      ((degree_induce_ne_eq_of_not_adj G z.1.2 hnot2).trans hz2)
  have heven12 : IsEvenDeg24 G12 := fun z => by
    by_cases hzu : z = u12
    · rw [hzu, hdeg_u12]; exact Or.inl rfl
    · by_cases hzw : z = w12
      · rw [hzw, hdeg_w12]; exact Or.inl rfl
      · have hzu' : z.1.1 ≠ u := fun h => hzu (Subtype.ext (Subtype.ext h))
        have hzw' : z.1.1 ≠ w := fun h => hzw (Subtype.ext (Subtype.ext h))
        have hnot1 : ¬ G1.Adj z.1 v1_1 := fun hadj => by
          rcases honly1 z.1.1 hadj.symm with h | h <;> [exact hzu' h; exact hzw' h]
        have hnot2 : ¬ G.Adj z.1.1 v2 := fun hadj => by
          rcases honly2 z.1.1 hadj.symm with h | h <;> [exact hzu' h; exact hzw' h]
        have hd1 : G12.degree z = G1.degree z.1 := degree_induce_ne_eq_of_not_adj G1 z.2 hnot1
        have hd0 : G1.degree z.1 = G.degree z.1.1 := degree_induce_ne_eq_of_not_adj G z.1.2 hnot2
        rw [hd1, hd0]
        exact heven z.1.1
  let SV12 : Set V := {x : V | x ≠ v2 ∧ x ≠ v1}
  let eqV12 : V12 ≃ {x : V // x ∈ SV12} :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, fun h => z.2 (Subtype.ext h)⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, fun h => z.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let m_res : V12 → Option V12 := fun x =>
    (restrictMatch_p23 SV12 mate (eqV12 x)).map eqV12.symm
  have hm_res : IsV2Matching G12 m_res := by
    have hmS : IsV2Matching (G.induce SV12) (restrictMatch_p23 SV12 mate) :=
      isV2Matching_restrictMatch_p23 hmate (fun x hx => by
        have := hdeg12_eq (eqV12.symm x) hx
        rwa [degree_map_equiv_p19 eqV12 G12 (G.induce SV12) (fun _ _ => Iff.rfl) (eqV12.symm x)] at this)
    intro x y hxy
    dsimp only [m_res] at hxy
    cases hm : restrictMatch_p23 SV12 mate (eqV12 x) with
    | none => simp [hm] at hxy
    | some z =>
      rw [hm, Option.map_some] at hxy
      rcases Option.some.inj hxy with rfl
      have hinfo := hmS (eqV12 x) z hm
      refine ⟨fun h => hinfo.1 (congrArg eqV12 h),
        hdeg12_eq x (hmate x.1.1 z.1 (restrictMatch_eq_some_p23 hm)).2.1,
        hdeg12_eq (eqV12.symm z) (hmate x.1.1 z.1 (restrictMatch_eq_some_p23 hm)).2.2.1, ?_⟩
      dsimp only [m_res]; rw [eqV12.apply_symm_apply z, hinfo.2.2.2]; simp
  have hm_res_u_none : m_res u12 = none := by
    dsimp only [m_res, restrictMatch_p23, eqV12, u12]
    cases hm : mate u with
    | none => simp
    | some z => exfalso; have hd := (hmate u z hm).2.1; rw [hu4] at hd; omega
  have hm_res_w_none : m_res w12 = none := by
    dsimp only [m_res, restrictMatch_p23, eqV12, w12]
    cases hm : mate w with
    | none => simp
    | some z => exfalso; have hd := (hmate w z hm).2.1; rw [hw4] at hd; omega
  let m_uw := addMatchPair_p23 m_res u12 w12
  have hm_uw : IsV2Matching G12 m_uw :=
    isV2Matching_addMatchPair_p23 hm_res huw12 hdeg_u12 hdeg_w12 hm_res_u_none hm_res_w_none
  have hkeep_mono : ∀ (c12 : Sym2 V12 → Fin 2) (c : Sym2 V → Fin 2),
      (∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y)) →
      ∀ z : V12, G.degree z.1.1 = 2 → IsMonoAt G c z.1.1 → IsMonoAt G12 c12 z := by
    intro c12 c hagree z _ ⟨col, hcol⟩
    refine ⟨col, fun y hy => ?_⟩
    exact (hagree z y).symm.trans (hcol y.1.1 hy)
  have hres_ok : ∀ (c12 : Sym2 V12 → Fin 2) (c : Sym2 V → Fin 2),
      (∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y)) →
      (∀ x y : V12, m_res x = some y → ¬ (IsMonoAt G12 c12 x ∧ IsMonoAt G12 c12 y)) →
      ∀ p1 p2 : V, p1 ≠ v1 → p1 ≠ v2 → p2 ≠ v1 → p2 ≠ v2 → mate p1 = some p2 →
      ¬ (IsMonoAt G c p1 ∧ IsMonoAt G c p2) := by
    intro c12 c hagree hres p1 p2 hp11 hp12 hp21 hp22 hp ⟨hm_1, hm_2⟩
    let q1 : V12 := ⟨⟨p1, hp12⟩, fun h => hp11 (congrArg Subtype.val h)⟩
    let q2 : V12 := ⟨⟨p2, hp22⟩, fun h => hp21 (congrArg Subtype.val h)⟩
    have hrm : m_res q1 = some q2 := by
      dsimp only [m_res, restrictMatch_p23]
      change Option.map eqV12.symm (match mate p1 with | none => none | some w => if hw : w ∈ SV12 then some ⟨w, hw⟩ else none) = some q2
      rw [hp]; dsimp only; rw [dif_pos ⟨hp22, hp21⟩]; rfl
    exact hres q1 q2 hrm
      ⟨hkeep_mono c12 c hagree q1 (hmate p1 p2 hp).2.1 hm_1,
       hkeep_mono c12 c hagree q2 (hmate p1 p2 hp).2.2.1 hm_2⟩
  have build_agree : ∀ (col1 : V1 → Fin 2) (col2 : V → Fin 2) (c12 : Sym2 V12 → Fin 2) (x y : V12),
      extendColoring v2 (extendColoring v1_1 c12 col1) col2 s(x.1.1, y.1.1) = c12 s(x, y) := by
    intro col1 col2 c12 x y
    rw [extendColoring_ne v2 x.1.1 y.1.1 _ col2 x.1.2 y.1.2]
    exact extendColoring_ne v1_1 x.1 y.1 c12 col1 x.2 y.2
  -- Hub color extension lemma: from `c12` on `G12` with `¬ (IsMonoAt u12 ∧ IsMonoAt w12)`,
  -- any choice of `pref_v1 : Bool` produces a 2-LF `c` agreeing with `c12` off `{v1, v2}`
  -- where either BOTH `v1, v2` are BI (if both `u12, w12` BI), or the preferred `v_i` is BI!
  have extend_twinC4 : ∀ (c12 : Sym2 V12 → Fin 2), IsLinearColoringV G12 c12 →
      ¬ (IsMonoAt G12 c12 u12 ∧ IsMonoAt G12 c12 w12) →
      ∀ (prefer_v2 : Bool),
        ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
          (∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y)) ∧
          (prefer_v2 = false → ¬ IsMonoAt G c v1) ∧
          (prefer_v2 = true → ¬ IsMonoAt G c v2) := by
    intro c12 hc12 hnbm_uw prefer_v2
    have hub_dich : ∀ (z12 : V12) (hzd : G12.degree z12 = 2),
        (∃ a : Fin 2, ∀ y, G12.Adj z12 y → c12 s(z12, y) = a) ∨
        (∀ a : Fin 2, (colorClassV G12 c12 a).degree z12 ≤ 1) := by
      intro z12 hzd
      have hs := sum_colorClass_degrees G12 c12 z12
      by_cases h0 : (colorClassV G12 c12 0).degree z12 = 0
      · left; refine ⟨1, fun y hy => (fin2_ne_iff_eq_opp2.mp fun hy0 => ?_).trans (by decide : opp2 0 = 1)⟩
        have hpos : 0 < (colorClassV G12 c12 0).degree z12 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy, hy0⟩)⟩
        omega
      · by_cases h1 : (colorClassV G12 c12 1).degree z12 = 0
        · left; refine ⟨0, fun y hy => (fin2_ne_iff_eq_opp2.mp fun hy1 => ?_).trans (by decide : opp2 1 = 0)⟩
          have hpos : 0 < (colorClassV G12 c12 1).degree z12 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ _ _).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hy, hy1⟩)⟩
          omega
        · right; intro a; rcases fin2_cases_eq a with rfl | rfl <;> omega
    have deg_col_zero_of_mono : ∀ (z12 : V12) {k : Fin 2},
        (∀ y, G12.Adj z12 y → c12 s(z12, y) = k) →
        (colorClassV G12 c12 (opp2 k)).degree z12 = 0 := fun z12 {k} hk => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rw [mem_neighborFinset, colorClassV_adj] at hy
      exact (opp2_ne k) (hy.2.symm.trans (hk y hy.1))
    have deg_col_one_of_bi : ∀ (z12 : V12) (hzd : G12.degree z12 = 2)
        (hle : ∀ a, (colorClassV G12 c12 a).degree z12 ≤ 1) (a : Fin 2),
        (colorClassV G12 c12 a).degree z12 = 1 := fun z12 hzd hle a => by
      have h0 := hle 0; have h1 := hle 1
      have hs := sum_colorClass_degrees G12 c12 z12
      rcases fin2_cases_eq a with rfl | rfl <;> omega
    rcases hub_dich u12 hdeg_u12 with ⟨ku, hku⟩ | hbi_u
    · have hw_nmono : ¬ IsMonoAt G12 c12 w12 := fun h => hnbm_uw ⟨⟨ku, hku⟩, h⟩
      rcases hub_dich w12 hdeg_w12 with ⟨kw, hkw⟩ | hbi_w
      · exact False.elim (hw_nmono ⟨kw, hkw⟩)
      · let bu := opp2 ku
        have hbu_ku : bu ≠ ku := opp2_ne ku
        have hu_bu0 : (colorClassV G12 c12 bu).degree u12 = 0 := deg_col_zero_of_mono u12 hku
        have hw_bu1 : (colorClassV G12 c12 bu).degree w12 = 1 := deg_col_one_of_bi w12 hdeg_w12 hbi_w bu
        have hw_ku1 : (colorClassV G12 c12 ku).degree w12 = 1 := deg_col_one_of_bi w12 hdeg_w12 hbi_w ku
        cases prefer_v2
        · -- `prefer_v2 = false`: make `v1` BI (`(v1,u)=bu, (v1,w)=ku`), `v2` mono-`bu`
          let col1 : V1 → Fin 2 := fun z => if z = u1 then bu else ku
          let col2 : V → Fin 2 := fun _ => bu
          let c1_ext := extendColoring v1_1 c12 col1
          let c := extendColoring v2 c1_ext col2
          have hc1 : IsLinearColoringV G1 c1_ext :=
            isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 bu ku
              hbu_ku (show (colorClassV G12 c12 bu).degree u12 ≤ 1 from hu_bu0.le.trans (Nat.zero_le 1)) hw_ku1.le
          have hu_G1 : (colorClassV G1 c1_ext bu).degree u1 ≤ 1 := by
            have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 bu hu1_v1
            change (colorClassV G1 c1_ext bu).degree u1 =
              (colorClassV G12 c12 bu).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = bu then 1 else 0) at heq
            rw [if_pos ⟨hG1_vu, if_pos rfl⟩, hu_bu0] at heq; omega
          have hw_G1 : (colorClassV G1 c1_ext bu).degree w1 ≤ 1 := by
            have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 bu hw1_v1
            change (colorClassV G1 c1_ext bu).degree w1 =
              (colorClassV G12 c12 bu).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = bu then 1 else 0) at heq
            have hcf : ¬ (G1.Adj v1_1 w1 ∧ col1 w1 = bu) := fun ⟨_, h⟩ => by simp [col1, huw1.symm, hbu_ku.symm] at h
            rw [if_neg hcf, hw_bu1] at heq; omega
          have hnr : ¬ (colorClassV G1 c1_ext bu).Reachable u1 w1 := by
            refine not_reachable_isolated_edge_p23 hu1_v1 huw1 hw1_v1.symm ?_ ?_
            · intro y hy
              rw [colorClassV_adj] at hy
              by_contra hyv1
              have hy12 : G12.Adj u12 ⟨y, hyv1⟩ := hy.1
              have hcol : c12 s(u12, ⟨y, hyv1⟩) = bu := by
                rw [← extendColoring_ne v1_1 u1 y c12 col1 hu1_v1 hyv1]; exact hy.2
              exact hbu_ku (hcol.symm.trans (hku ⟨y, hyv1⟩ hy12))
            · intro y hy
              rw [colorClassV_adj] at hy
              rcases hG1_only1 y hy.1 with rfl | rfl
              · rfl
              · exfalso
                have heq : c1_ext s(v1_1, w1) = ku :=
                  (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
                exact hbu_ku.symm (heq.symm.trans hy.2)
          have hc : IsLinearColoringV G c :=
            isLinearColoringV_extend_deg2_same G huw huv2.symm hwv2.symm honly2 c1_ext hc1 bu hu_G1 hw_G1 hnr
          refine ⟨c, hc, build_agree col1 col2 c12, fun _ => not_isMonoAt_of_bichrom_p23 ⟨u, w, huv1.symm, hwv1.symm, ?_⟩, fun h => by simp at h⟩
          have h1 : c s(v1, u) = bu := by
            dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
            exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
          have h2 : c s(v1, w) = ku := by
            dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
            exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
          rw [h1, h2]; exact hbu_ku
        · -- `prefer_v2 = true`: make `v1` mono-`bu` (`deg_bu(u12)=0` -> `¬ Reachable`), `v2` BI (`(v2,u)=bu, (v2,w)=ku`)
          let col1 : V1 → Fin 2 := fun _ => bu
          let col2 : V → Fin 2 := fun z => if z = u then bu else ku
          let c1_ext := extendColoring v1_1 c12 col1
          let c := extendColoring v2 c1_ext col2
          have hnr : ¬ (colorClassV G12 c12 bu).Reachable u12 w12 :=
            not_reachable_of_degree_zero hu_bu0 huw12
          have hc1 : IsLinearColoringV G1 c1_ext := by
            refine isLinearColoringV_extend_deg2_same G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 bu ?_ ?_ hnr
            · exact show (colorClassV G12 c12 bu).degree u12 ≤ 1 from hu_bu0.le.trans (Nat.zero_le 1)
            · exact show (colorClassV G12 c12 bu).degree w12 ≤ 1 from hw_bu1.le
          have hu_G1 : (colorClassV G1 c1_ext bu).degree u1 ≤ 1 := by
            have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 bu hu1_v1
            change (colorClassV G1 c1_ext bu).degree u1 =
              (colorClassV G12 c12 bu).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = bu then 1 else 0) at heq
            rw [if_pos ⟨hG1_vu, rfl⟩, hu_bu0] at heq; omega
          have hw_G1 : (colorClassV G1 c1_ext ku).degree w1 ≤ 1 := by
            have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 ku hw1_v1
            change (colorClassV G1 c1_ext ku).degree w1 =
              (colorClassV G12 c12 ku).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = ku then 1 else 0) at heq
            have hcf : ¬ (G1.Adj v1_1 w1 ∧ col1 w1 = ku) := fun ⟨_, h⟩ => hbu_ku h
            rw [if_neg hcf, hw_ku1] at heq; omega
          have hc : IsLinearColoringV G c :=
            isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 bu ku
              hbu_ku hu_G1 hw_G1
          refine ⟨c, hc, build_agree col1 col2 c12, fun h => by simp at h, fun _ => not_isMonoAt_of_bichrom_p23 ⟨u, w, huv2.symm, hwv2.symm, ?_⟩⟩
          have h1 : c s(v2, u) = bu := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
          have h2 : c s(v2, w) = ku := (extendColoring_self_left v2 w c1_ext col2).trans (if_neg huw.symm)
          rw [h1, h2]; exact hbu_ku
    · rcases hub_dich w12 hdeg_w12 with ⟨kw, hkw⟩ | hbi_w
      · let bw := opp2 kw
        have hbw_kw : bw ≠ kw := opp2_ne kw
        have hw_bw0 : (colorClassV G12 c12 bw).degree w12 = 0 := deg_col_zero_of_mono w12 hkw
        have hu_bw1 : (colorClassV G12 c12 bw).degree u12 = 1 := deg_col_one_of_bi u12 hdeg_u12 hbi_u bw
        have hu_kw1 : (colorClassV G12 c12 kw).degree u12 = 1 := deg_col_one_of_bi u12 hdeg_u12 hbi_u kw
        cases prefer_v2
        · -- `prefer_v2 = false`: `v1` BI (`(v1,u)=kw, (v1,w)=bw`), `v2` mono-`bw`
          let col1 : V1 → Fin 2 := fun z => if z = u1 then kw else bw
          let col2 : V → Fin 2 := fun _ => bw
          let c1_ext := extendColoring v1_1 c12 col1
          let c := extendColoring v2 c1_ext col2
          have hc1 : IsLinearColoringV G1 c1_ext := by
            refine isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 kw bw
              hbw_kw.symm ?_ ?_
            · exact show (colorClassV G12 c12 kw).degree u12 ≤ 1 from hu_kw1.le
            · exact show (colorClassV G12 c12 bw).degree w12 ≤ 1 from hw_bw0.le.trans (Nat.zero_le 1)
          have hu_G1 : (colorClassV G1 c1_ext bw).degree u1 ≤ 1 := by
            have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 bw hu1_v1
            change (colorClassV G1 c1_ext bw).degree u1 =
              (colorClassV G12 c12 bw).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = bw then 1 else 0) at heq
            have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = bw) := fun ⟨_, h⟩ => by simp [col1, hbw_kw.symm] at h
            rw [if_neg hcf, hu_bw1] at heq; omega
          have hw_G1 : (colorClassV G1 c1_ext bw).degree w1 ≤ 1 := by
            have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 bw hw1_v1
            change (colorClassV G1 c1_ext bw).degree w1 =
              (colorClassV G12 c12 bw).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = bw then 1 else 0) at heq
            rw [if_pos ⟨hG1_vw, if_neg huw1.symm⟩, hw_bw0] at heq; omega
          have hnr : ¬ (colorClassV G1 c1_ext bw).Reachable u1 w1 := fun h => by
            refine not_reachable_isolated_edge_p23 hw1_v1 huw1.symm hu1_v1.symm ?_ ?_ h.symm
            · intro y hy
              rw [colorClassV_adj] at hy
              by_contra hyv1
              have hy12 : G12.Adj w12 ⟨y, hyv1⟩ := hy.1
              have hcol : c12 s(w12, ⟨y, hyv1⟩) = bw := by
                rw [← extendColoring_ne v1_1 w1 y c12 col1 hw1_v1 hyv1]; exact hy.2
              exact hbw_kw (hcol.symm.trans (hkw ⟨y, hyv1⟩ hy12))
            · intro y hy
              rw [colorClassV_adj] at hy
              rcases hG1_only1 y hy.1 with rfl | rfl
              · exfalso
                have heq : c1_ext s(v1_1, u1) = kw :=
                  (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
                exact hbw_kw.symm (heq.symm.trans hy.2)
              · rfl
          have hc : IsLinearColoringV G c :=
            isLinearColoringV_extend_deg2_same G huw huv2.symm hwv2.symm honly2 c1_ext hc1 bw hu_G1 hw_G1 hnr
          refine ⟨c, hc, build_agree col1 col2 c12, fun _ => not_isMonoAt_of_bichrom_p23 ⟨u, w, huv1.symm, hwv1.symm, ?_⟩, fun h => by simp at h⟩
          have h1 : c s(v1, u) = kw := by
            dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
            exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
          have h2 : c s(v1, w) = bw := by
            dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
            exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
          rw [h1, h2]; exact hbw_kw.symm
        · -- `prefer_v2 = true`: `v1` mono-`bw` (`deg_bw(w12)=0` -> `¬ Reachable`), `v2` BI (`(v2,u)=kw, (v2,w)=bw`)
          let col1 : V1 → Fin 2 := fun _ => bw
          let col2 : V → Fin 2 := fun z => if z = u then kw else bw
          let c1_ext := extendColoring v1_1 c12 col1
          let c := extendColoring v2 c1_ext col2
          have hnr : ¬ (colorClassV G12 c12 bw).Reachable u12 w12 := fun h =>
            not_reachable_of_degree_zero hw_bw0 huw12.symm h.symm
          have hc1 : IsLinearColoringV G1 c1_ext := by
            refine isLinearColoringV_extend_deg2_same G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 bw ?_ ?_ hnr
            · exact show (colorClassV G12 c12 bw).degree u12 ≤ 1 from hu_bw1.le
            · exact show (colorClassV G12 c12 bw).degree w12 ≤ 1 from hw_bw0.le.trans (Nat.zero_le 1)
          have hu_G1 : (colorClassV G1 c1_ext kw).degree u1 ≤ 1 := by
            have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 kw hu1_v1
            change (colorClassV G1 c1_ext kw).degree u1 =
              (colorClassV G12 c12 kw).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = kw then 1 else 0) at heq
            have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = kw) := fun ⟨_, h⟩ => hbw_kw h
            rw [if_neg hcf, hu_kw1] at heq; omega
          have hw_G1 : (colorClassV G1 c1_ext bw).degree w1 ≤ 1 := by
            have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 bw hw1_v1
            change (colorClassV G1 c1_ext bw).degree w1 =
              (colorClassV G12 c12 bw).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = bw then 1 else 0) at heq
            rw [if_pos ⟨hG1_vw, rfl⟩, hw_bw0] at heq; omega
          have hc : IsLinearColoringV G c :=
            isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 kw bw
              hbw_kw.symm hu_G1 hw_G1
          refine ⟨c, hc, build_agree col1 col2 c12, fun h => by simp at h, fun _ => not_isMonoAt_of_bichrom_p23 ⟨u, w, huv2.symm, hwv2.symm, ?_⟩⟩
          have h1 : c s(v2, u) = kw := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
          have h2 : c s(v2, w) = bw := (extendColoring_self_left v2 w c1_ext col2).trans (if_neg huw.symm)
          rw [h1, h2]; exact hbw_kw.symm
      · -- Both `u12` and `w12` are BI: BOTH `v1` and `v2` become BI regardless of `prefer_v2`!
        let col1 : V1 → Fin 2 := fun z => if z = u1 then 0 else 1
        let col2 : V → Fin 2 := fun z => if z = u then 1 else 0
        let c1_ext := extendColoring v1_1 c12 col1
        let c := extendColoring v2 c1_ext col2
        have hc1 : IsLinearColoringV G1 c1_ext :=
          isLinearColoringV_extend_deg2_diff G1 huw1 hG1_vu hG1_vw hG1_only1 c12 hc12 0 1 (by decide)
            (hbi_u 0) (hbi_w 1)
        have hu_G1 : (colorClassV G1 c1_ext 1).degree u1 ≤ 1 := by
          have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 1 hu1_v1
          change (colorClassV G1 c1_ext 1).degree u1 =
            (colorClassV G12 c12 1).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = 1 then 1 else 0) at heq
          have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = 1) := fun ⟨_, h⟩ => by simp [col1] at h
          rw [if_neg hcf, Nat.add_zero] at heq; rw [heq]; exact hbi_u 1
        have hw_G1 : (colorClassV G1 c1_ext 0).degree w1 ≤ 1 := by
          have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 0 hw1_v1
          change (colorClassV G1 c1_ext 0).degree w1 =
            (colorClassV G12 c12 0).degree w12 + (if G1.Adj v1_1 w1 ∧ col1 w1 = 0 then 1 else 0) at heq
          have hcf : ¬ (G1.Adj v1_1 w1 ∧ col1 w1 = 0) := fun ⟨_, h⟩ => by simp [col1, huw1.symm] at h
          rw [if_neg hcf, Nat.add_zero] at heq; rw [heq]; exact hbi_w 0
        have hc : IsLinearColoringV G c :=
          isLinearColoringV_extend_deg2_diff G huw huv2.symm hwv2.symm honly2 c1_ext hc1 1 0 (by decide)
            hu_G1 hw_G1
        refine ⟨c, hc, build_agree col1 col2 c12,
          fun _ => not_isMonoAt_of_bichrom_p23 ⟨u, w, huv1.symm, hwv1.symm, ?_⟩,
          fun _ => not_isMonoAt_of_bichrom_p23 ⟨u, w, huv2.symm, hwv2.symm, ?_⟩⟩
        · have h1 : c s(v1, u) = 0 := by
            dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 u _ col2 h12 huv2.ne]
            exact (extendColoring_self_left v1_1 u1 c12 col1).trans (if_pos rfl)
          have h2 : c s(v1, w) = 1 := by
            dsimp only [c, c1_ext]; rw [extendColoring_ne v2 v1 w _ col2 h12 hwv2.ne]
            exact (extendColoring_self_left v1_1 w1 c12 col1).trans (if_neg huw1.symm)
          rw [h1, h2]; decide
        · have h1 : c s(v2, u) = 1 := (extendColoring_self_left v2 u c1_ext col2).trans (if_pos rfl)
          have h2 : c s(v2, w) = 0 := (extendColoring_self_left v2 w c1_ext col2).trans (if_neg huw.symm)
          rw [h1, h2]; decide
  by_cases hm1 : ∃ z1 : V, z1 ≠ v2 ∧ mate v1 = some z1
  · obtain ⟨z1, hz1_v2, hmv1⟩ := hm1
    have hz1_v1 : z1 ≠ v1 := (hmate v1 z1 hmv1).1.symm
    let z1_12 : V12 := ⟨⟨z1, hz1_v2⟩, fun h => hz1_v1 (congrArg Subtype.val h)⟩
    have hz1_u : z1 ≠ u := fun h => by have hd := (hmate v1 z1 hmv1).2.2.1; rw [h, hu4] at hd; omega
    have hz1_w : z1 ≠ w := fun h => by have hd := (hmate v1 z1 hmv1).2.2.1; rw [h, hw4] at hd; omega
    have hmz1_res : m_res z1_12 = none := by
      dsimp only [m_res, restrictMatch_p23]
      change Option.map eqV12.symm (match mate z1 with | none => none | some w => if hw : w ∈ SV12 then some ⟨w, hw⟩ else none) = none
      rw [(hmate v1 z1 hmv1).2.2.2]; dsimp only; rw [dif_neg (fun h => h.2 rfl)]; rfl
    have hmz1_uw : m_uw z1_12 = none := by
      dsimp only [m_uw, addMatchPair_p23]
      rw [if_neg (fun h => hz1_u (congrArg (fun t : V12 => t.1.1) h)),
          if_neg (fun h => hz1_w (congrArg (fun t : V12 => t.1.1) h))]
      exact hmz1_res
    by_cases hm2 : ∃ z2 : V, z2 ≠ v1 ∧ mate v2 = some z2
    · obtain ⟨z2, hz2_v1, hmv2⟩ := hm2
      have hz2_v2 : z2 ≠ v2 := (hmate v2 z2 hmv2).1.symm
      have hz12 : z1 ≠ z2 := fun h => h12 (isV2Matching_inj hmate hmv1 (h ▸ hmv2))
      have hz2_u : z2 ≠ u := fun h => by have hd := (hmate v2 z2 hmv2).2.2.1; rw [h, hu4] at hd; omega
      have hz2_w : z2 ≠ w := fun h => by have hd := (hmate v2 z2 hmv2).2.2.1; rw [h, hw4] at hd; omega
      let z2_12 : V12 := ⟨⟨z2, hz2_v2⟩, fun h => hz2_v1 (congrArg Subtype.val h)⟩
      have hmz2_res : m_res z2_12 = none := by
        dsimp only [m_res, restrictMatch_p23]
        change Option.map eqV12.symm (match mate z2 with | none => none | some w => if hw : w ∈ SV12 then some ⟨w, hw⟩ else none) = none
        rw [(hmate v2 z2 hmv2).2.2.2]; dsimp only; rw [dif_neg (fun h => h.1 rfl)]; rfl
      have hmz2_uw : m_uw z2_12 = none := by
        dsimp only [m_uw, addMatchPair_p23]
        rw [if_neg (fun h => hz2_u (congrArg (fun t : V12 => t.1.1) h)),
            if_neg (fun h => hz2_w (congrArg (fun t : V12 => t.1.1) h))]
        exact hmz2_res
      let mate12 := addMatchPair_p23 m_uw z1_12 z2_12
      have hmate12 : IsV2Matching G12 mate12 :=
        isV2Matching_addMatchPair_p23 hm_uw (fun h => hz12 (congrArg (fun t : V12 => t.1.1) h))
          (hdeg12_eq z1_12 (hmate v1 z1 hmv1).2.2.1) (hdeg12_eq z2_12 (hmate v2 z2 hmv2).2.2.1)
          hmz1_uw hmz2_uw
      obtain ⟨c12, hc12, hnbm12⟩ := ih G12 hlt12 hdeg12 heven12 mate12 hmate12
      have hu12_z1 : u12 ≠ z1_12 := fun h => hz1_u (congrArg (fun t : V12 => t.1.1) h).symm
      have hu12_z2 : u12 ≠ z2_12 := fun h => hz2_u (congrArg (fun t : V12 => t.1.1) h).symm
      have hnbm_uw : ¬ (IsMonoAt G12 c12 u12 ∧ IsMonoAt G12 c12 w12) :=
        hnbm12 u12 w12 (by dsimp only [mate12, addMatchPair_p23, m_uw]; rw [if_neg hu12_z1, if_neg hu12_z2, if_pos rfl])
      have hnbm_z12 : ¬ (IsMonoAt G12 c12 z1_12 ∧ IsMonoAt G12 c12 z2_12) :=
        hnbm12 z1_12 z2_12 (by dsimp only [mate12, addMatchPair_p23]; rw [if_pos rfl])
      have hres_sub : ∀ x y : V12, m_res x = some y → ¬ (IsMonoAt G12 c12 x ∧ IsMonoAt G12 c12 y) :=
        fun x y hres => by
          have hx1 : x ≠ z1_12 := fun h => by rw [h, hmz1_res] at hres; cases hres
          have hx2 : x ≠ z2_12 := fun h => by rw [h, hmz2_res] at hres; cases hres
          have hxu : x ≠ u12 := fun h => by rw [h, hm_res_u_none] at hres; cases hres
          have hxw : x ≠ w12 := fun h => by rw [h, hm_res_w_none] at hres; cases hres
          refine hnbm12 x y ?_
          dsimp only [mate12, addMatchPair_p23, m_uw]
          rw [if_neg hx1, if_neg hx2, if_neg hxu, if_neg hxw]; exact hres
      by_cases hz2m : IsMonoAt G12 c12 z2_12
      · have hz1_bi : ¬ IsMonoAt G12 c12 z1_12 := fun h => hnbm_z12 ⟨h, hz2m⟩
        obtain ⟨c, hc, hagree, _, hbi2⟩ := extend_twinC4 c12 hc12 hnbm_uw true
        have hv2_bi := hbi2 rfl
        refine ⟨c, hc, nbm_finish_pair_p23 hmate
          (fun _ _ _ ⟨_, h2⟩ => hv2_bi h2)
          (fun z _ hmz ⟨_, hmz'⟩ => by
            have hzq : z = z1 := Option.some.inj (hmz.symm.trans hmv1)
            subst hzq
            exact hz1_bi (hkeep_mono c12 c hagree z1_12 (hmate v1 z hmv1).2.2.1 hmz'))
          (fun _ _ _ ⟨h2, _⟩ => hv2_bi h2)
          (hres_ok c12 c hagree hres_sub)⟩
      · obtain ⟨c, hc, hagree, hbi1, _⟩ := extend_twinC4 c12 hc12 hnbm_uw false
        have hv1_bi := hbi1 rfl
        refine ⟨c, hc, nbm_finish_pair_p23 hmate
          (fun _ _ _ ⟨h1, _⟩ => hv1_bi h1) (fun _ _ _ ⟨h1, _⟩ => hv1_bi h1)
          (fun z _ hmz ⟨_, hmz'⟩ => by
            have hzq : z = z2 := Option.some.inj (hmz.symm.trans hmv2)
            subst hzq
            exact hz2m (hkeep_mono c12 c hagree z2_12 (hmate v2 z hmv2).2.2.1 hmz'))
          (hres_ok c12 c hagree hres_sub)⟩
    · obtain ⟨c12, hc12, hnbm12⟩ := ih G12 hlt12 hdeg12 heven12 m_uw hm_uw
      have hnbm_uw : ¬ (IsMonoAt G12 c12 u12 ∧ IsMonoAt G12 c12 w12) :=
        hnbm12 u12 w12 (by dsimp only [m_uw, addMatchPair_p23]; rw [if_pos rfl])
      have hres_sub : ∀ x y : V12, m_res x = some y → ¬ (IsMonoAt G12 c12 x ∧ IsMonoAt G12 c12 y) :=
        fun x y hres => by
          have hxu : x ≠ u12 := fun h => by rw [h, hm_res_u_none] at hres; cases hres
          have hxw : x ≠ w12 := fun h => by rw [h, hm_res_w_none] at hres; cases hres
          refine hnbm12 x y ?_; dsimp only [m_uw, addMatchPair_p23]; rw [if_neg hxu, if_neg hxw]; exact hres
      have hno_v2 : ∀ z : V, mate v2 = some z → z = v1 := fun z h => by
        by_contra hne; exact hm2 ⟨z, hne, h⟩
      obtain ⟨c, hc, hagree, hbi1, _⟩ := extend_twinC4 c12 hc12 hnbm_uw false
      have hv1_bi := hbi1 rfl
      refine ⟨c, hc, nbm_finish_pair_p23 hmate
        (fun _ _ _ ⟨h1, _⟩ => hv1_bi h1) (fun _ _ _ ⟨h1, _⟩ => hv1_bi h1)
        (fun z hz h => False.elim (hz (hno_v2 z h)))
        (hres_ok c12 c hagree hres_sub)⟩
  · obtain ⟨c12, hc12, hnbm12⟩ := ih G12 hlt12 hdeg12 heven12 m_uw hm_uw
    have hnbm_uw : ¬ (IsMonoAt G12 c12 u12 ∧ IsMonoAt G12 c12 w12) :=
      hnbm12 u12 w12 (by dsimp only [m_uw, addMatchPair_p23]; rw [if_pos rfl])
    have hres_sub : ∀ x y : V12, m_res x = some y → ¬ (IsMonoAt G12 c12 x ∧ IsMonoAt G12 c12 y) :=
      fun x y hres => by
        have hxu : x ≠ u12 := fun h => by rw [h, hm_res_u_none] at hres; cases hres
        have hxw : x ≠ w12 := fun h => by rw [h, hm_res_w_none] at hres; cases hres
        refine hnbm12 x y ?_; dsimp only [m_uw, addMatchPair_p23]; rw [if_neg hxu, if_neg hxw]; exact hres
    have hno_v1 : ∀ z : V, mate v1 = some z → z = v2 := fun z h => by
      by_contra hne; exact hm1 ⟨z, hne, h⟩
    obtain ⟨c, hc, hagree, _, hbi2⟩ := extend_twinC4 c12 hc12 hnbm_uw true
    have hv2_bi := hbi2 rfl
    refine ⟨c, hc, nbm_finish_pair_p23 hmate
      (fun _ _ _ ⟨_, h2⟩ => hv2_bi h2) (fun z hz h => False.elim (hz (hno_v1 z h)))
      (fun _ _ _ ⟨h2, _⟩ => hv2_bi h2)
      (hres_ok c12 c hagree hres_sub)⟩

/-- Case 4 (`matchingNBM_degR0_extend`): Any degree-4 vertex `u` whose 4 neighbors `v1, v2, v3, v4`
all have degree 2, are pairwise non-adjacent, and have pairwise distinct outer neighbors `w1, w2, w3, w4`
(`w_i ∉ {v1, v2, v3, v4}`) reduces cleanly via `3`-vertex contraction to `SatisfiesMatchingNBM`. -/
theorem matchingNBM_degR0_extend {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (heven : IsEvenDeg24 G)
    (ih : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj],
      Fintype.card U < Fintype.card V → IsDegenerateV H 2 → IsEvenDeg24 H →
      ∀ (mateH : U → Option U), IsV2Matching H mateH →
      ∃ cH : Sym2 U → Fin 2, SatisfiesMatchingNBM H mateH cH)
    {u : V} (hu4 : G.degree u = 4)
    {v : Fin 4 → V} {w : Fin 4 → V}
    (hv_inj : Function.Injective v)
    (hv_deg : ∀ i : Fin 4, G.degree (v i) = 2)
    (huv : ∀ i : Fin 4, G.Adj u (v i))
    (hw_ne_u : ∀ i : Fin 4, w i ≠ u)
    (hvw : ∀ i : Fin 4, G.Adj (v i) (w i))
    (honly : ∀ i : Fin 4, ∀ z : V, G.Adj (v i) z → z = u ∨ z = w i)
    (hw_inj : Function.Injective w)
    (hw_ne_v : ∀ i j : Fin 4, w i ≠ v j)
    (mate : V → Option V) (hmate : IsV2Matching G mate) :
    ∃ c : Sym2 V → Fin 2, SatisfiesMatchingNBM G mate c := by
  classical
  have hu_only : ∀ z : V, G.Adj u z → ∃ i : Fin 4, z = v i := fun z hz => by
    let img : Finset V := Finset.univ.image v
    have hsub : img ⊆ G.neighborFinset u := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact (mem_neighborFinset _ _ _).mpr (huv i)
    have hcard4 : img.card = 4 := by
      rw [Finset.card_image_of_injective _ hv_inj, Finset.card_fin]
    have heq : img = G.neighborFinset u := by
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [SimpleGraph.card_neighborFinset_eq_degree, hu4, hcard4]
    have hz' : z ∈ img := heq ▸ (mem_neighborFinset G u z).mpr hz
    rcases Finset.mem_image.mp hz' with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  have hvv_nadj : ∀ i j : Fin 4, ¬ G.Adj (v i) (v j) := fun i j hadj => by
    rcases honly i (v j) hadj with h | h
    · exact (huv j).ne.symm h
    · exact hw_ne_v i j h.symm
  have hvw_only : ∀ i j : Fin 4, G.Adj (v i) (w j) → i = j := fun i j hadj => by
    rcases honly i (w j) hadj with h | h
    · exact False.elim (hw_ne_u j h)
    · exact hw_inj h.symm
  let S : Set V := {y : V | y ≠ u ∧ y ≠ v 1 ∧ y ≠ v 3}
  let VH := {y : V // y ∈ S}
  have hltH : Fintype.card VH < Fintype.card V :=
    Fintype.card_subtype_lt (p := fun y : V => y ∈ S) (x := u) (fun h => h.1 rfl)
  have hS_v0 : v 0 ∈ S := ⟨(huv 0).ne.symm, fun h => absurd (hv_inj h) (by decide), fun h => absurd (hv_inj h) (by decide)⟩
  have hS_v2 : v 2 ∈ S := ⟨(huv 2).ne.symm, fun h => absurd (hv_inj h) (by decide), fun h => absurd (hv_inj h) (by decide)⟩
  have hS_w : ∀ i : Fin 4, w i ∈ S := fun i => ⟨hw_ne_u i, hw_ne_v i 1, hw_ne_v i 3⟩
  let p1 : VH := ⟨v 0, hS_v0⟩
  let p2 : VH := ⟨v 2, hS_v2⟩
  let q : Fin 4 → VH := fun i => ⟨w i, hS_w i⟩
  have hp12 : p1 ≠ p2 := fun h => by have := hv_inj (congrArg Subtype.val h); cases this
  have hS_not_v13 : ∀ (x : VH), x ≠ p1 → x ≠ p2 → ∀ i : Fin 4, x.1 ≠ v i := fun x hp1x hp2x i hxi => by
    fin_cases i
    · exact hp1x (Subtype.ext hxi)
    · exact x.2.2.1 hxi
    · exact hp2x (Subtype.ext hxi)
    · exact x.2.2.2 hxi
  let H : SimpleGraph VH :=
    { Adj := fun x y => G.Adj x.1 y.1 ∨
        (x = p1 ∧ y = q 1) ∨ (x = q 1 ∧ y = p1) ∨
        (x = p2 ∧ y = q 3) ∨ (x = q 3 ∧ y = p2)
      symm := ⟨fun _ _ h => by
        rcases h with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl hG.symm
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      loopless := ⟨fun x h => by
        rcases h with hG | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact G.loopless.irrefl x.1 hG
        · exact hw_ne_v 1 0 (congrArg Subtype.val h).symm
        · exact hw_ne_v 1 0 (congrArg Subtype.val h)
        · exact hw_ne_v 3 2 (congrArg Subtype.val h).symm
        · exact hw_ne_v 3 2 (congrArg Subtype.val h)⟩ }
  have : DecidableRel H.Adj := fun x y =>
    decidable_of_iff (G.Adj x.1 y.1 ∨
        (x = p1 ∧ y = q 1) ∨ (x = q 1 ∧ y = p1) ∨
        (x = p2 ∧ y = q 3) ∨ (x = q 3 ∧ y = p2)) Iff.rfl
  have hH_p1 : ∀ z : VH, H.Adj p1 z → z = q 0 ∨ z = q 1 := fun z hz => by
    rcases hz with hG | ⟨_, rfl⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · rcases honly 0 z.1 hG with h | h
      · exact False.elim (z.2.1 h)
      · exact Or.inl (Subtype.ext h)
    · exact Or.inr rfl
    · exact False.elim (hw_ne_v 1 0 (congrArg Subtype.val h').symm)
    · exact False.elim (hp12 h')
    · exact False.elim (hw_ne_v 3 0 (congrArg Subtype.val h').symm)
  have hH_p2 : ∀ z : VH, H.Adj p2 z → z = q 2 ∨ z = q 3 := fun z hz => by
    rcases hz with hG | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, rfl⟩ | ⟨h', _⟩
    · rcases honly 2 z.1 hG with h | h
      · exact False.elim (z.2.1 h)
      · exact Or.inl (Subtype.ext h)
    · exact False.elim (hp12 h'.symm)
    · exact False.elim (hw_ne_v 1 2 (congrArg Subtype.val h').symm)
    · exact Or.inr rfl
    · exact False.elim (hw_ne_v 3 2 (congrArg Subtype.val h').symm)
  have hdeg_p1 : H.degree p1 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset p1 = {q 0, q 1} := by
      ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hH_p1 z, fun h => h.elim (fun hz => hz ▸ Or.inl (hvw 0)) (fun hz => hz ▸ Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    rw [hset, Finset.card_pair (fun h => by have := hw_inj (congrArg Subtype.val h); cases this)]
  have hdeg_p2 : H.degree p2 = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset p2 = {q 2, q 3} := by
      ext z; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hH_p2 z, fun h => h.elim (fun hz => hz ▸ Or.inl (hvw 2)) (fun hz => hz ▸ Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    rw [hset, Finset.card_pair (fun h => by have := hw_inj (congrArg Subtype.val h); cases this)]
  have hdeg_eq : ∀ z : VH, H.degree z = G.degree z.1 := by
    intro z
    by_cases hzp1 : z = p1
    · rw [hzp1, hdeg_p1, hv_deg 0]
    · by_cases hzp2 : z = p2
      · rw [hzp2, hdeg_p2, hv_deg 2]
      · have hnz_v : ∀ i : Fin 4, z.1 ≠ v i := hS_not_v13 z hzp1 hzp2
        have hnz_u_adj : ¬ G.Adj z.1 u := fun h => by
          obtain ⟨i, hi⟩ := hu_only z.1 h.symm
          exact hnz_v i hi
        by_cases hzq1 : z = q 1
        · subst hzq1
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun y _ => if y = p1 then v 1 else y.1) ?_ ?_ ?_
          · intro y hy
            rw [mem_neighborFinset] at hy ⊢
            by_cases hyp1 : y = p1
            · rw [if_pos hyp1]; exact (hvw 1).symm
            · rw [if_neg hyp1]
              rcases hy with hG | ⟨hq, _⟩ | ⟨_, h2⟩ | ⟨hq, _⟩ | ⟨h1, _⟩
              · exact hG
              · exact False.elim (hw_ne_v 1 0 (congrArg Subtype.val hq))
              · exact False.elim (hyp1 h2)
              · exact False.elim (hw_ne_v 1 2 (congrArg Subtype.val hq))
              · exact False.elim (by have := hw_inj (congrArg Subtype.val h1); cases this)
          · intro y1 _ y2 _ heq
            by_cases h1 : y1 = p1 <;> by_cases h2 : y2 = p1
            · exact h1.trans h2.symm
            · simp only [if_pos h1, if_neg h2] at heq; exact False.elim (y2.2.2.1 heq.symm)
            · simp only [if_neg h1, if_pos h2] at heq; exact False.elim (y1.2.2.1 heq)
            · simp only [if_neg h1, if_neg h2] at heq; exact Subtype.ext heq
          · intro x hx
            rw [mem_neighborFinset] at hx
            by_cases hxv1 : x = v 1
            · exact ⟨p1, (mem_neighborFinset H (q 1) p1).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), by rw [if_pos rfl, hxv1]⟩
            · have hxu : x ≠ u := fun h => hnz_u_adj (h ▸ hx)
              have hxv3 : x ≠ v 3 := fun h => by
                have := hvw_only 3 1 (h ▸ hx.symm); cases this
              have hxS : x ∈ S := ⟨hxu, hxv1, hxv3⟩
              have hxp1 : (⟨x, hxS⟩ : VH) ≠ p1 := fun h => by
                have hx0 : x = v 0 := congrArg Subtype.val h
                have := hvw_only 0 1 (hx0 ▸ hx.symm); cases this
              exact ⟨⟨x, hxS⟩, (mem_neighborFinset H (q 1) ⟨x, hxS⟩).mpr (Or.inl hx), if_neg hxp1⟩
        · by_cases hzq3 : z = q 3
          · subst hzq3
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun y _ => if y = p2 then v 3 else y.1) ?_ ?_ ?_
            · intro y hy
              rw [mem_neighborFinset] at hy ⊢
              by_cases hyp2 : y = p2
              · rw [if_pos hyp2]; exact (hvw 3).symm
              · rw [if_neg hyp2]
                rcases hy with hG | ⟨hq, _⟩ | ⟨h1, _⟩ | ⟨hq, _⟩ | ⟨_, h2⟩
                · exact hG
                · exact False.elim (hw_ne_v 3 0 (congrArg Subtype.val hq))
                · exact False.elim (by have := hw_inj (congrArg Subtype.val h1); cases this)
                · exact False.elim (hw_ne_v 3 2 (congrArg Subtype.val hq))
                · exact False.elim (hyp2 h2)
            · intro y1 _ y2 _ heq
              by_cases h1 : y1 = p2 <;> by_cases h2 : y2 = p2
              · exact h1.trans h2.symm
              · simp only [if_pos h1, if_neg h2] at heq; exact False.elim (y2.2.2.2 heq.symm)
              · simp only [if_neg h1, if_pos h2] at heq; exact False.elim (y1.2.2.2 heq)
              · simp only [if_neg h1, if_neg h2] at heq; exact Subtype.ext heq
            · intro x hx
              rw [mem_neighborFinset] at hx
              by_cases hxv3 : x = v 3
              · exact ⟨p2, (mem_neighborFinset H (q 3) p2).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), by rw [if_pos rfl, hxv3]⟩
              · have hxu : x ≠ u := fun h => hnz_u_adj (h ▸ hx)
                have hxv1 : x ≠ v 1 := fun h => by
                  have := hvw_only 1 3 (h ▸ hx.symm); cases this
                have hxS : x ∈ S := ⟨hxu, hxv1, hxv3⟩
                have hxp2 : (⟨x, hxS⟩ : VH) ≠ p2 := fun h => by
                  have hx2 : x = v 2 := congrArg Subtype.val h
                  have := hvw_only 2 3 (hx2 ▸ hx.symm); cases this
                exact ⟨⟨x, hxS⟩, (mem_neighborFinset H (q 3) ⟨x, hxS⟩).mpr (Or.inl hx), if_neg hxp2⟩
          · have hnv1 : ¬ G.Adj z.1 (v 1) := fun h => hzq1 (Subtype.ext ((honly 1 z.1 h.symm).resolve_left z.2.1))
            have hnv3 : ¬ G.Adj z.1 (v 3) := fun h => hzq3 (Subtype.ext ((honly 3 z.1 h.symm).resolve_left z.2.1))
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun y _ => y.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
            · intro y hy
              rw [mem_neighborFinset] at hy ⊢
              rcases hy with hG | ⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩
              · exact hG
              · exact False.elim (hzp1 hz)
              · exact False.elim (hzq1 hz)
              · exact False.elim (hzp2 hz)
              · exact False.elim (hzq3 hz)
            · intro x hx
              rw [mem_neighborFinset] at hx
              have hxu : x ≠ u := fun h => hnz_u_adj (h ▸ hx)
              have hxv1 : x ≠ v 1 := fun h => hnv1 (h ▸ hx)
              have hxv3 : x ≠ v 3 := fun h => hnv3 (h ▸ hx)
              exact ⟨⟨x, hxu, hxv1, hxv3⟩, (mem_neighborFinset H z ⟨x, hxu, hxv1, hxv3⟩).mpr (Or.inl hx), rfl⟩
  have hevenH : IsEvenDeg24 H := fun z => (hdeg_eq z).symm ▸ heven z.1
  have hdegH : IsDegenerateV H 2 := fun s hs => by
    by_cases hp1s : p1 ∈ s
    · refine ⟨p1, hp1s, ?_⟩
      have hsub : s.filter (H.Adj p1) ⊆ H.neighborFinset p1 := fun y hy =>
        (mem_neighborFinset H p1 y).mpr (Finset.mem_filter.mp hy).2
      have hle := Finset.card_le_card hsub
      rwa [SimpleGraph.card_neighborFinset_eq_degree, hdeg_p1] at hle
    · by_cases hp2s : p2 ∈ s
      · refine ⟨p2, hp2s, ?_⟩
        have hsub : s.filter (H.Adj p2) ⊆ H.neighborFinset p2 := fun y hy =>
          (mem_neighborFinset H p2 y).mpr (Finset.mem_filter.mp hy).2
        have hle := Finset.card_le_card hsub
        rwa [SimpleGraph.card_neighborFinset_eq_degree, hdeg_p2] at hle
      · let sV : Finset V := s.image Subtype.val
        obtain ⟨x, hxV, hx_card⟩ := hdeg sV (hs.image Subtype.val)
        rcases Finset.mem_image.mp hxV with ⟨xH, hxH_s, rfl⟩
        have hnxp1 : xH ≠ p1 := fun h => hp1s (h ▸ hxH_s)
        have hnxp2 : xH ≠ p2 := fun h => hp2s (h ▸ hxH_s)
        refine ⟨xH, hxH_s, ?_⟩
        have hle : (s.filter (H.Adj xH)).card ≤ (sV.filter (G.Adj xH.1)).card := by
          refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
          intro y hy
          rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
          refine ⟨Finset.mem_image_of_mem Subtype.val hy.1, ?_⟩
          rcases hy.2 with hG | ⟨h', _⟩ | ⟨_, h'⟩ | ⟨h', _⟩ | ⟨_, h'⟩
          · exact hG
          · exact False.elim (hnxp1 h')
          · exact False.elim (hp1s (h' ▸ hy.1))
          · exact False.elim (hnxp2 h')
          · exact False.elim (hp2s (h' ▸ hy.1))
        exact hle.trans hx_card
  let m_res0 : VH → Option VH := restrictMatch_p23 S mate
  let m_res : VH → Option VH := fun x =>
    if x = p1 ∨ x = p2 then none
    else match m_res0 x with
      | none => none
      | some y => if y = p1 ∨ y = p2 then none else some y
  have hm_res : IsV2Matching H m_res := by
    have hm0 : IsV2Matching H m_res0 :=
      isV2Matching_restrictMatch_p23 (H := H) hmate (fun x hx => (hdeg_eq x).trans hx)
    intro x y hxy
    dsimp only [m_res] at hxy ⊢
    by_cases hxp : x = p1 ∨ x = p2
    · rw [if_pos hxp] at hxy; cases hxy
    · rw [if_neg hxp] at hxy
      cases hm : m_res0 x with
      | none => simp [hm] at hxy
      | some z =>
        rw [hm] at hxy; dsimp only at hxy
        by_cases hzp : z = p1 ∨ z = p2
        · rw [if_pos hzp] at hxy; cases hxy
        · rw [if_neg hzp] at hxy
          rcases Option.some.inj hxy with rfl
          have hinfo := hm0 x z hm
          refine ⟨hinfo.1, hinfo.2.1, hinfo.2.2.1, ?_⟩
          rw [if_neg hzp, hinfo.2.2.2]; dsimp only; exact if_neg hxp
  have hm_res_none_off : ∀ x : VH, (∃ i : Fin 4, mate x.1 = some (v i)) → m_res x = none := by
    intro x ⟨i, hi⟩
    dsimp only [m_res, m_res0, restrictMatch_p23]
    by_cases hxp : x = p1 ∨ x = p2
    · exact if_pos hxp
    · rw [if_neg hxp, hi]; dsimp only
      fin_cases i
      · change (match if hw : v 0 ∈ S then some ⟨v 0, hw⟩ else none with
          | none => none | some y => if y = p1 ∨ y = p2 then none else some y) = none
        rw [dif_pos hS_v0]; exact if_pos (Or.inl rfl)
      · rw [dif_neg (fun h => h.2.1 rfl)]
      · change (match if hw : v 2 ∈ S then some ⟨v 2, hw⟩ else none with
          | none => none | some y => if y = p1 ∨ y = p2 then none else some y) = none
        rw [dif_pos hS_v2]; exact if_pos (Or.inr rfl)
      · rw [dif_neg (fun h => h.2.2 rfl)]
  let m1 := addMatchPair_p23 m_res p1 p2
  have hm1 : IsV2Matching H m1 :=
    isV2Matching_addMatchPair_p23 hm_res hp12 hdeg_p1 hdeg_p2
      (by simp [m_res]) (by simp [m_res])
  let S0 : Set V := {y : V | y ≠ u ∧ ∀ i : Fin 4, y ≠ v i}
  have hS0_sub_S : ∀ {x : V}, x ∈ S0 → x ∈ S := fun hx => ⟨hx.1, hx.2 1, hx.2 3⟩
  let VS0 := {y : V // y ∈ S0}
  have build_color_from_H : ∀ (cH : Sym2 VH → Fin 2) (hcH : IsLinearColoringV H cH)
      (e : Fin 4 → Fin 2)
      -- Condition per color `col`: either NO `v i` has both `e i = col` and `k i = col`,
      -- OR at most one `j` has both `e j = col ∧ k j = col` and at most one `b ≠ j` has `e b = col`:
      (hgood : ∀ col : Fin 2,
        (∃ m0 : Fin 4, e m0 = col ∧ cH s(if m0.1 < 2 then p1 else p2, q m0) = col ∧
          (∀ m : Fin 4, m ≠ m0 → ¬ (e m = col ∧ cH s(if m.1 < 2 then p1 else p2, q m) = col)) ∧
          ∃ b0 : Fin 4, b0 ≠ m0 ∧ ∀ m : Fin 4, e m = col → m = m0 ∨ m = b0) ∨
        ((∀ m : Fin 4, ¬ (e m = col ∧ cH s(if m.1 < 2 then p1 else p2, q m) = col)) ∧
          (Finset.univ.filter (fun m : Fin 4 => e m = col)).card ≤ 2)),
      ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
        (∀ x y : VS0, c s(x.1, y.1) = cH s(⟨x.1, hS0_sub_S x.2⟩, ⟨y.1, hS0_sub_S y.2⟩)) ∧
        (∀ i : Fin 4, c s(u, v i) = e i ∧ c s(v i, w i) = cH s(if i.1 < 2 then p1 else p2, q i)) := by
    intro cH hcH e hgood
    let k : Fin 4 → Fin 2 := fun i => cH s(if i.1 < 2 then p1 else p2, q i)
    let val_v : V → Fin 2 := fun y =>
      if y = v 0 then k 0 else if y = v 1 then k 1 else
      if y = v 2 then k 2 else if y = v 3 then k 3 else 0
    let val_e : V → Fin 2 := fun y =>
      if y = v 0 then e 0 else if y = v 1 then e 1 else
      if y = v 2 then e 2 else if y = v 3 then e 3 else 0
    let f : V → V → Fin 2 := fun x y =>
      if hx : x ∈ S0 then
        if hy : y ∈ S0 then cH s(⟨x, hS0_sub_S hx⟩, ⟨y, hS0_sub_S hy⟩)
        else val_v y
      else
        if hy : y ∈ S0 then val_v x
        else if x = u then val_e y else if y = u then val_e x else 0
    have hsymm : ∀ x y : V, f x y = f y x := fun x y => by
      by_cases hx : x ∈ S0 <;> by_cases hy : y ∈ S0
      · dsimp only [f]; rw [dif_pos hx, dif_pos hy, dif_pos hy, dif_pos hx, Sym2.eq_swap]
      · dsimp only [f]; rw [dif_pos hx, dif_neg hy, dif_neg hy, dif_pos hx]
      · dsimp only [f]; rw [dif_neg hx, dif_pos hy, dif_pos hy, dif_neg hx]
      · dsimp only [f]; rw [dif_neg hx, dif_neg hy, dif_neg hy, dif_neg hx]
        by_cases hxu : x = u <;> by_cases hyu : y = u
        · subst hxu hyu; rfl
        · subst hxu; simp [hyu]
        · subst hyu; simp [hxu]
        · simp [hxu, hyu]
    let c : Sym2 V → Fin 2 := Sym2.lift ⟨f, hsymm⟩
    have hagree : ∀ x y : VS0, c s(x.1, y.1) = cH s(⟨x.1, hS0_sub_S x.2⟩, ⟨y.1, hS0_sub_S y.2⟩) := fun x y => by
      change f x.1 y.1 = _; dsimp only [f]; rw [dif_pos x.2, dif_pos y.2]
    have hv_val_e : ∀ i : Fin 4, val_e (v i) = e i := fun i => by
      dsimp only [val_e]
      simp only [hv_inj.eq_iff]
      fin_cases i <;> (simp [Fin.ext_iff]; try rfl)
    have hv_val_v : ∀ i : Fin 4, val_v (v i) = k i := fun i => by
      dsimp only [val_v]
      simp only [hv_inj.eq_iff]
      fin_cases i <;> (simp [Fin.ext_iff]; try rfl)
    have hcu : ∀ i : Fin 4, c s(u, v i) = e i := fun i => by
      have huS : u ∉ S0 := fun h => h.1 rfl
      have hvS : v i ∉ S0 := fun h => h.2 i rfl
      change f u (v i) = e i
      dsimp only [f]; rw [dif_neg huS, dif_neg hvS, if_pos rfl]
      exact hv_val_e i
    have hcw : ∀ i : Fin 4, c s(v i, w i) = k i := fun i => by
      have hvS : v i ∉ S0 := fun h => h.2 i rfl
      have hwS : w i ∈ S0 := ⟨hw_ne_u i, fun j => hw_ne_v i j⟩
      change f (v i) (w i) = k i
      dsimp only [f]; rw [dif_neg hvS, dif_pos hwS]
      exact hv_val_v i
    have hS0_closed_in_S0 : ∀ x ∈ S0, ∀ y, G.Adj x y → (y ∈ S0 ∨ ∃ i : Fin 4, y = v i) := fun x hx y hxy => by
      by_cases hyu : y = u
      · obtain ⟨i, hi⟩ := hu_only x (hyu ▸ hxy.symm)
        exact False.elim (hx.2 i hi)
      · by_cases hyv : ∃ i : Fin 4, y = v i
        · exact Or.inr hyv
        · push Not at hyv; exact Or.inl ⟨hyu, hyv⟩
    have hc : IsLinearColoringV G c := by
      rw [isLinearColoringV_iff_degree]
      have hcH_deg := (isLinearColoringV_iff_degree H cH).mp hcH
      let VS := {x : V // x ∈ S}
      intro col
      have v_not_in_cycle_of_deg1 : ∀ {z0 : V} (p : (colorClassV G c col).Walk z0 z0),
          p.IsCycle → ∀ i : Fin 4, ¬ (e i = col ∧ k i = col) → v i ∉ p.support := by
        intro z0 p hp i hnot hmem
        obtain ⟨y1, y2, hy1, hy2, hne, ha1, ha2⟩ := isCycle_two_adj_in_support_p23 p hp (v i) hmem
        rw [colorClassV_adj] at ha1 ha2
        rcases honly i y1 ha1.1 with hy1u | hy1w <;> rcases honly i y2 ha2.1 with hy2u | hy2w
        · exact hne (hy1u.trans hy2u.symm)
        · rw [hy1u] at ha1; rw [hy2w] at ha2
          exact hnot ⟨(by rw [Sym2.eq_swap]; exact hcu i : c s(v i, u) = e i).symm.trans ha1.2,
            (hcw i).symm.trans ha2.2⟩
        · rw [hy1w] at ha1; rw [hy2u] at ha2
          exact hnot ⟨(by rw [Sym2.eq_swap]; exact hcu i : c s(v i, u) = e i).symm.trans ha2.2,
            (hcw i).symm.trans ha1.2⟩
        · exact hne (hy1w.trans hy2w.symm)
      refine ⟨fun z0 p hp => ?_, fun z => ?_⟩
      · have hnot_v_all : ∀ i : Fin 4, v i ∉ p.support := by
          rcases hgood col with ⟨m0, hm0e, hm0k, hm_other, b0, hb0m0, hb_only⟩ | ⟨hnone, _⟩
          · have hnot_other : ∀ m : Fin 4, m ≠ m0 → v m ∉ p.support := fun m hm =>
              v_not_in_cycle_of_deg1 p hp m (hm_other m hm)
            have hu_not : u ∉ p.support := fun hu_mem => by
              obtain ⟨y1, y2, hy1, hy2, hne, ha1, ha2⟩ := isCycle_two_adj_in_support_p23 p hp u hu_mem
              rw [colorClassV_adj] at ha1 ha2
              obtain ⟨i1, hi1⟩ := hu_only y1 ha1.1
              obtain ⟨i2, hi2⟩ := hu_only y2 ha2.1
              have hi1_col : e i1 = col := (hcu i1).symm.trans (hi1 ▸ ha1.2)
              have hi2_col : e i2 = col := (hcu i2).symm.trans (hi2 ▸ ha2.2)
              rcases hb_only i1 hi1_col with hi1m | hi1b <;> rcases hb_only i2 hi2_col with hi2m | hi2b
              · exact hne (hi1.trans ((congrArg v (hi1m.trans hi2m.symm)).trans hi2.symm))
              · exact hnot_other b0 hb0m0 (hi2b ▸ hi2 ▸ hy2)
              · exact hnot_other b0 hb0m0 (hi1b ▸ hi1 ▸ hy1)
              · exact hne (hi1.trans ((congrArg v (hi1b.trans hi2b.symm)).trans hi2.symm))
            intro i
            by_cases him0 : i = m0
            · rw [him0]
              intro hm0_mem
              obtain ⟨y1, y2, hy1, hy2, hne, ha1, ha2⟩ := isCycle_two_adj_in_support_p23 p hp (v m0) hm0_mem
              rw [colorClassV_adj] at ha1 ha2
              rcases honly m0 y1 ha1.1 with hy1u | hy1w <;> rcases honly m0 y2 ha2.1 with hy2u | hy2w
              · exact hne (hy1u.trans hy2u.symm)
              · exact hu_not (hy1u ▸ hy1)
              · exact hu_not (hy2u ▸ hy2)
              · exact hne (hy1w.trans hy2w.symm)
            · exact hnot_other i him0
          · intro i; exact v_not_in_cycle_of_deg1 p hp i (hnone i)
        have hu_not : u ∉ p.support := fun hu_mem => by
          obtain ⟨y1, _, hy1, _, _, ha1, _⟩ := isCycle_two_adj_in_support_p23 p hp u hu_mem
          obtain ⟨i, rfl⟩ := hu_only y1 ((colorClassV_adj _ _ _ _ _).mp ha1).1
          exact hnot_v_all i hy1
        have hsupp_S0 : ∀ x ∈ p.support, x ∈ S0 := fun x hx =>
          ⟨fun h => hu_not (h ▸ hx), fun i h => hnot_v_all i (h ▸ hx)⟩
        have hz0_S0 : z0 ∈ S0 := hsupp_S0 z0 (Walk.start_mem_support p)
        let C0 := (colorClassV G c col).induce S0
        have hm0 : ∀ x y : VS0, (colorClassV G c col).Adj x.1 y.1 → C0.Adj x y := fun _ _ h => h
        have hm0' : ∀ x y : VS0, C0.Adj x y → (colorClassV G c col).Adj x.1 y.1 := fun _ _ h => h
        obtain ⟨p0, hp0_eq⟩ := exists_liftSubgraphWalk_p23 hm0 hm0' p hz0_S0 hz0_S0 hsupp_S0
        have hp0 : p0.IsCycle :=
          isCycle_of_map_inj ({ toFun := Subtype.val, map_rel' := fun h => hm0' _ _ h } :
            C0 →g colorClassV G c col) Subtype.val_injective (hp0_eq.symm ▸ hp)
        let fHom : C0 →g colorClassV H cH col :=
          { toFun := fun x => ⟨x.1, hS0_sub_S x.2⟩
            map_rel' := fun {x y} hxy => by
              change (colorClassV G c col).Adj x.1 y.1 at hxy
              rw [colorClassV_adj] at hxy ⊢
              exact ⟨Or.inl hxy.1, (hagree x y).symm.trans hxy.2⟩ }
        have hinj : Function.Injective fHom := fun _ _ h => Subtype.ext (congrArg (fun z : VH => z.1) h)
        have hmap_cyc : (p0.map fHom).IsCycle := by
          rw [Walk.isCycle_def, Walk.isTrail_def] at hp0 ⊢
          rw [Walk.edges_map, Walk.support_map, ← List.map_tail]
          refine ⟨hp0.1.map ?_, ?_, hp0.2.2.map hinj⟩
          · intro a b hab
            induction a using Sym2.ind with | _ a1 a2 =>
            induction b using Sym2.ind with | _ b1 b2 =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hab ⊢
            rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨hinj h1, hinj h2⟩
            · exact Or.inr ⟨hinj h1, hinj h2⟩
          · cases p0 with
            | nil => exact False.elim (hp0.2.1 rfl)
            | cons _ _ => simp
        exact (hcH_deg col).1 (p0.map fHom) hmap_cyc
      · by_cases hzS0 : z ∈ S0
        · let zH : VH := ⟨z, hS0_sub_S hzS0⟩
          by_cases hzw : ∃ i : Fin 4, z = w i
          · obtain ⟨i, rfl⟩ := hzw
            let p_nbr : VH := if i.1 < 2 then p1 else p2
            have hp_adj : H.Adj zH p_nbr := by
              fin_cases i
              · change H.Adj ⟨w 0, hS0_sub_S hzS0⟩ p1; exact Or.inl (hvw 0).symm
              · change H.Adj (q 1) p1; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
              · change H.Adj ⟨w 2, hS0_sub_S hzS0⟩ p2; exact Or.inl (hvw 2).symm
              · change H.Adj (q 3) p2; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
            have hle : (colorClassV G c col).degree (w i) ≤ (colorClassV H cH col).degree zH := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
              refine Finset.card_le_card_of_injOn
                (fun y => if hy : y ∈ S0 then ⟨y, hS0_sub_S hy⟩ else p_nbr) ?_ ?_
              · intro y hy
                rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy
                dsimp only
                by_cases hyS0 : y ∈ S0
                · rw [dif_pos hyS0, Finset.mem_coe, mem_neighborFinset, colorClassV_adj]
                  exact ⟨Or.inl hy.1, (hagree ⟨w i, hzS0⟩ ⟨y, hyS0⟩).symm.trans hy.2⟩
                · rw [dif_neg hyS0, Finset.mem_coe, mem_neighborFinset, colorClassV_adj]
                  have hy_vi : y = v i := by
                    rcases hS0_closed_in_S0 (w i) hzS0 y hy.1 with h | ⟨j, rfl⟩
                    · exact False.elim (hyS0 h)
                    · exact congrArg v (hvw_only j i hy.1.symm)
                  subst hy_vi
                  refine ⟨hp_adj, ?_⟩
                  rw [Sym2.eq_swap]
                  change k i = col
                  rw [← hcw i, Sym2.eq_swap]
                  exact hy.2
              · intro y1 hy1 y2 hy2 heq
                rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy1 hy2
                dsimp only at heq
                by_cases h1 : y1 ∈ S0 <;> by_cases h2 : y2 ∈ S0
                · rw [dif_pos h1, dif_pos h2] at heq
                  exact congrArg Subtype.val heq
                · rw [dif_pos h1, dif_neg h2] at heq
                  exfalso
                  have heqv : y1 = if i.1 < 2 then v 0 else v 2 := by
                    have hval := congrArg Subtype.val heq
                    dsimp only [p_nbr] at hval; split_ifs at hval ⊢ <;> exact hval
                  split_ifs at heqv <;> exact h1.2 _ heqv
                · rw [dif_neg h1, dif_pos h2] at heq
                  exfalso
                  have heqv : (if i.1 < 2 then v 0 else v 2) = y2 := by
                    have hval := congrArg Subtype.val heq
                    dsimp only [p_nbr] at hval; split_ifs at hval ⊢ <;> exact hval
                  split_ifs at heqv <;> exact h2.2 _ heqv.symm
                · have h_only_vi : ∀ y, y ∉ S0 → G.Adj (w i) y → y = v i := fun y hyS hadj => by
                    rcases hS0_closed_in_S0 (w i) hzS0 y hadj with h | ⟨j, rfl⟩
                    · exact False.elim (hyS h)
                    · exact congrArg v (hvw_only j i hadj.symm)
                  exact (h_only_vi y1 h1 hy1.1).trans (h_only_vi y2 h2 hy2.1).symm
            exact hle.trans ((hcH_deg col).2 zH)
          · push Not at hzw
            have hclosed_z : ∀ y, G.Adj z y → y ∈ S0 := fun y hy => by
              rcases hS0_closed_in_S0 z hzS0 y hy with h | ⟨j, rfl⟩
              · exact h
              · exact False.elim (hzw j ((honly j z hy.symm).resolve_left hzS0.1))
            have hle : (colorClassV G c col).degree z ≤ (colorClassV H cH col).degree zH := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
              refine Finset.card_le_card_of_injOn
                (fun y => if hy : y ∈ S0 then ⟨y, hS0_sub_S hy⟩ else zH) ?_ ?_
              · intro y hy
                rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy
                have hyS0 := hclosed_z y hy.1
                dsimp only; rw [dif_pos hyS0, Finset.mem_coe, mem_neighborFinset, colorClassV_adj]
                exact ⟨Or.inl hy.1, (hagree ⟨z, hzS0⟩ ⟨y, hyS0⟩).symm.trans hy.2⟩
              · intro y1 hy1 y2 hy2 heq
                rw [Finset.mem_coe, mem_neighborFinset, colorClassV_adj] at hy1 hy2
                dsimp only at heq
                rw [dif_pos (hclosed_z y1 hy1.1), dif_pos (hclosed_z y2 hy2.1)] at heq
                exact congrArg Subtype.val heq
            exact hle.trans ((hcH_deg col).2 zH)
        · have hz_cases : z = u ∨ ∃ i : Fin 4, z = v i := by
            by_cases hzu : z = u
            · exact Or.inl hzu
            · right; by_contra h; push Not at h; exact hzS0 ⟨hzu, h⟩
          rcases hz_cases with hzu | ⟨i, hzi⟩
          · rw [hzu, ← SimpleGraph.card_neighborFinset_eq_degree]
            have hsub : (colorClassV G c col).neighborFinset u ⊆
                ((Finset.univ.filter (fun m : Fin 4 => e m = col)).image v) := fun y hy => by
              rw [mem_neighborFinset, colorClassV_adj] at hy
              obtain ⟨m, rfl⟩ := hu_only y hy.1
              exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcu m).symm.trans hy.2⟩, rfl⟩
            have hcard_le : ((Finset.univ.filter (fun m : Fin 4 => e m = col)).image v).card ≤ 2 := by
              refine (Finset.card_image_le).trans ?_
              rcases hgood col with ⟨m0, _, _, _, b0, _, hb_only⟩ | ⟨_, hcard2⟩
              · have hfsub : Finset.univ.filter (fun m : Fin 4 => e m = col) ⊆ {m0, b0} := fun m hm => by
                  rw [Finset.mem_filter] at hm
                  rcases hb_only m hm.2 with rfl | rfl <;> simp
                exact (Finset.card_le_card hfsub).trans ((Finset.card_insert_le _ _).trans (by simp))
              · exact hcard2
            exact (Finset.card_le_card hsub).trans hcard_le
          · rw [hzi]; exact (degree_le_of_le (colorClassV_le G c col) (v i)).trans (hv_deg i).le
    exact ⟨c, hc, hagree, fun i => ⟨hcu i, hcw i⟩⟩
  have hkeep_mono : ∀ (cH : Sym2 VH → Fin 2) (c : Sym2 V → Fin 2),
      (∀ x y : VS0, c s(x.1, y.1) = cH s(⟨x.1, hS0_sub_S x.2⟩, ⟨y.1, hS0_sub_S y.2⟩)) →
      (∀ i : Fin 4, c s(v i, w i) = cH s(if i.1 < 2 then p1 else p2, q i)) →
      ∀ z : VS0, G.degree z.1 = 2 → IsMonoAt G c z.1 → IsMonoAt H cH ⟨z.1, hS0_sub_S z.2⟩ := by
    intro cH c hagree hcw z _ ⟨col, hcol⟩
    let zH : VH := ⟨z.1, hS0_sub_S z.2⟩
    refine ⟨col, fun y hy => ?_⟩
    by_cases hyS0 : y.1 ∈ S0
    · rw [← hagree z ⟨y.1, hyS0⟩]
      rcases hy with hG | ⟨hzp, hq⟩ | ⟨hzq, hp⟩ | ⟨hzp, hq⟩ | ⟨hzq, hp⟩
      · exact hcol y.1 hG
      · exact False.elim (z.2.2 0 (congrArg Subtype.val hzp))
      · exact False.elim (hyS0.2 0 (congrArg Subtype.val hp))
      · exact False.elim (z.2.2 2 (congrArg Subtype.val hzp))
      · exact False.elim (hyS0.2 2 (congrArg Subtype.val hp))
    · have hy_p : ∃ i : Fin 4, z.1 = w i ∧ y = (if i.1 < 2 then p1 else p2) := by
        rcases hy with hG | ⟨hzp, hq⟩ | ⟨hzq, hp⟩ | ⟨hzp, hq⟩ | ⟨hzq, hp⟩
        · have hyu : y.1 ≠ u := fun h => by
            obtain ⟨i, hi⟩ := hu_only z.1 (h ▸ hG.symm)
            exact z.2.2 i hi
          have hy_v : ∃ i : Fin 4, y.1 = v i := by
            by_contra hnot; push Not at hnot; exact hyS0 ⟨hyu, hnot⟩
          obtain ⟨i, hyvi⟩ := hy_v
          have hzi := (honly i z.1 (hyvi ▸ hG.symm)).resolve_left z.2.1
          have hy_eq : y = if i.1 < 2 then p1 else p2 := by
            fin_cases i <;>
              first | exact Subtype.ext hyvi | exact False.elim (y.2.2.1 hyvi) | exact False.elim (y.2.2.2 hyvi)
          exact ⟨i, hzi, hy_eq⟩
        · exact False.elim (z.2.2 0 (congrArg Subtype.val hzp))
        · exact ⟨1, congrArg Subtype.val hzq, by simpa using hp⟩
        · exact False.elim (z.2.2 2 (congrArg Subtype.val hzp))
        · exact ⟨3, congrArg Subtype.val hzq, by simpa using hp⟩
      obtain ⟨i, hzw, rfl⟩ := hy_p
      have hcw' := hcw i
      rw [← hzw] at hcw'
      have hed : s(zH, if i.1 < 2 then p1 else p2) = s(if i.1 < 2 then p1 else p2, q i) := by
        rw [Sym2.eq_swap]; congr 2; exact Subtype.ext hzw
      rw [hed, ← hcw', Sym2.eq_swap]
      exact hcol (v i) (hzw ▸ (hvw i).symm)
  -- Helper packaging the 3-step choice over ANY valid `mH` extending `m1` with optional `{z0,z1}` & `{z2,z3}`:
  have solve_degR0_with_mH : ∀ (mH : VH → Option VH), IsV2Matching H mH →
      (mH p1 = some p2) →
      (∀ x y : VH, m_res x = some y → mH x = some y) →
      (∀ z0 z1 : V, (hz0 : z0 ∈ S0) → (hz1 : z1 ∈ S0) →
        mate (v 0) = some z0 → mate (v 1) = some z1 → mH ⟨z0, hS0_sub_S hz0⟩ = some ⟨z1, hS0_sub_S hz1⟩) →
      (∀ z2 z3 : V, (hz2 : z2 ∈ S0) → (hz3 : z3 ∈ S0) →
        mate (v 2) = some z2 → mate (v 3) = some z3 → mH ⟨z2, hS0_sub_S hz2⟩ = some ⟨z3, hS0_sub_S hz3⟩) →
      ∃ c : Sym2 V → Fin 2, SatisfiesMatchingNBM G mate c := by
    intro mH hmH hmH_p12 hmH_res hmH_01 hmH_23
    obtain ⟨cH, hcH, hnbmH⟩ := ih H hltH hdegH hevenH mH hmH
    let k : Fin 4 → Fin 2 := fun i => cH s(if i.1 < 2 then p1 else p2, q i)
    have hp1_mono_iff : k 0 = k 1 → IsMonoAt H cH p1 := fun h =>
      isMonoAt_of_deg_eq_two_same (fun hq => by have := hw_inj (congrArg Subtype.val hq); cases this)
        (Or.inl (hvw 0)) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hH_p1 h
    have hp2_mono_iff : k 2 = k 3 → IsMonoAt H cH p2 := fun h =>
      isMonoAt_of_deg_eq_two_same (fun hq => by have := hw_inj (congrArg Subtype.val hq); cases this)
        (Or.inl (hvw 2)) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hH_p2 h
    have hnot_both_p : ¬ (k 0 = k 1 ∧ k 2 = k 3) := fun ⟨h01, h23⟩ =>
      hnbmH p1 p2 hmH_p12 ⟨hp1_mono_iff h01, hp2_mono_iff h23⟩
    have finish_e : ∀ (e : Fin 4 → Fin 2)
        (hgood : ∀ col : Fin 2,
          (∃ m0 : Fin 4, e m0 = col ∧ cH s(if m0.1 < 2 then p1 else p2, q m0) = col ∧
            (∀ m : Fin 4, m ≠ m0 → ¬ (e m = col ∧ cH s(if m.1 < 2 then p1 else p2, q m) = col)) ∧
            ∃ b0 : Fin 4, b0 ≠ m0 ∧ ∀ m : Fin 4, e m = col → m = m0 ∨ m = b0) ∨
          ((∀ m : Fin 4, ¬ (e m = col ∧ cH s(if m.1 < 2 then p1 else p2, q m) = col)) ∧
            (Finset.univ.filter (fun m : Fin 4 => e m = col)).card ≤ 2))
        (hnbm_v : ∀ i j : Fin 4, mate (v i) = some (v j) → e i ≠ k i ∨ e j ≠ k j)
        (hnbm_ext : ∀ i : Fin 4, ∀ z : V, (hz : z ∈ S0) → mate (v i) = some z →
          e i ≠ k i ∨ ¬ IsMonoAt H cH ⟨z, hS0_sub_S hz⟩),
        ∃ c : Sym2 V → Fin 2, SatisfiesMatchingNBM G mate c := by
      intro e hgood hnbm_v hnbm_ext
      obtain ⟨c, hc, hagree, hcuw⟩ := build_color_from_H cH hcH e hgood
      have hv_bi : ∀ i : Fin 4, e i ≠ k i → ¬ IsMonoAt G c (v i) := fun i hne =>
        not_isMonoAt_of_bichrom_p23 ⟨u, w i, (huv i).symm, hvw i, by
          rw [Sym2.eq_swap, (hcuw i).1, (hcuw i).2]; exact hne⟩
      refine ⟨c, hc, fun a b hab ⟨hma, hmb⟩ => ?_⟩
      by_cases haS0 : a ∈ S0
      · by_cases hbS0 : b ∈ S0
        · have ha_ne_p : ∀ j : Fin 4, a ≠ v j := haS0.2
          have hb_ne_p : ∀ j : Fin 4, b ≠ v j := hbS0.2
          have haH_ne : ⟨a, hS0_sub_S haS0⟩ ≠ p1 ∧ ⟨a, hS0_sub_S haS0⟩ ≠ p2 :=
            ⟨fun h => ha_ne_p 0 (congrArg Subtype.val h), fun h => ha_ne_p 2 (congrArg Subtype.val h)⟩
          have hbH_ne : ⟨b, hS0_sub_S hbS0⟩ ≠ p1 ∧ ⟨b, hS0_sub_S hbS0⟩ ≠ p2 :=
            ⟨fun h => hb_ne_p 0 (congrArg Subtype.val h), fun h => hb_ne_p 2 (congrArg Subtype.val h)⟩
          have hrm : m_res ⟨a, hS0_sub_S haS0⟩ = some ⟨b, hS0_sub_S hbS0⟩ := by
            dsimp only [m_res, m_res0, restrictMatch_p23]
            rw [if_neg (not_or.mpr haH_ne), hab]; dsimp only
            rw [dif_pos (hS0_sub_S hbS0)]; dsimp only
            exact if_neg (not_or.mpr hbH_ne)
          exact hnbmH ⟨a, hS0_sub_S haS0⟩ ⟨b, hS0_sub_S hbS0⟩ (hmH_res _ _ hrm)
            ⟨hkeep_mono cH c hagree (fun i => (hcuw i).2) ⟨a, haS0⟩ (hmate a b hab).2.1 hma,
             hkeep_mono cH c hagree (fun i => (hcuw i).2) ⟨b, hbS0⟩ (hmate a b hab).2.2.1 hmb⟩
        · have hbu : b ≠ u := fun h => by have hd := (hmate a b hab).2.2.1; rw [h, hu4] at hd; omega
          obtain ⟨i, rfl⟩ : ∃ i : Fin 4, b = v i := by by_contra h; push Not at h; exact hbS0 ⟨hbu, h⟩
          rcases hnbm_ext i a haS0 (hmate a (v i) hab).2.2.2 with hbi | ha_bi
          · exact hv_bi i hbi hmb
          · exact ha_bi (hkeep_mono cH c hagree (fun j => (hcuw j).2) ⟨a, haS0⟩ (hmate a (v i) hab).2.1 hma)
      · have hau : a ≠ u := fun h => by have hd := (hmate a b hab).2.1; rw [h, hu4] at hd; omega
        obtain ⟨i, rfl⟩ : ∃ i : Fin 4, a = v i := by by_contra h; push Not at h; exact haS0 ⟨hau, h⟩
        by_cases hbS0 : b ∈ S0
        · rcases hnbm_ext i b hbS0 hab with hbi | hb_bi
          · exact hv_bi i hbi hma
          · exact hb_bi (hkeep_mono cH c hagree (fun j => (hcuw j).2) ⟨b, hbS0⟩ (hmate (v i) b hab).2.2.1 hmb)
        · have hbu : b ≠ u := fun h => by have hd := (hmate (v i) b hab).2.2.1; rw [h, hu4] at hd; omega
          obtain ⟨j, rfl⟩ : ∃ j : Fin 4, b = v j := by by_contra h; push Not at h; exact hbS0 ⟨hbu, h⟩
          rcases hnbm_v i j hab with h1 | h2
          · exact hv_bi i h1 hma
          · exact hv_bi j h2 hmb
    have fin4_card_le_two : ∀ (P : Fin 4 → Prop) [DecidablePred P] (a b : Fin 4),
        (∀ m : Fin 4, P m → m = a ∨ m = b) →
        (Finset.univ.filter P).card ≤ 2 := fun P _ a b h => by
      have hfsub : Finset.univ.filter P ⊆ ({a, b} : Finset (Fin 4)) := fun m hm => by
        rcases h m (Finset.mem_filter.mp hm).2 with rfl | rfl <;> simp
      exact (Finset.card_le_card hfsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    by_cases h01 : k 0 = k 1
    · have h23 : k 2 ≠ k 3 := fun h => hnot_both_p ⟨h01, h⟩
      let km := k 0
      let kb := opp2 km
      have hk1 : k 1 = km := h01.symm
      have hkm_kb : km ≠ kb := (opp2_ne km).symm
      let e01 : Bool → Fin 4 → Fin 2 := fun pick_v1 i => match i.1 with
        | 0 => if pick_v1 then kb else km
        | 1 => if pick_v1 then km else kb
        | 2 => opp2 (k 2)
        | _ => opp2 (k 3)
      have hgood01 : ∀ (pick_v1 : Bool) (col : Fin 2),
          (∃ m0 : Fin 4, e01 pick_v1 m0 = col ∧ cH s(if m0.1 < 2 then p1 else p2, q m0) = col ∧
            (∀ m : Fin 4, m ≠ m0 → ¬ (e01 pick_v1 m = col ∧ cH s(if m.1 < 2 then p1 else p2, q m) = col)) ∧
            ∃ b0 : Fin 4, b0 ≠ m0 ∧ ∀ m : Fin 4, e01 pick_v1 m = col → m = m0 ∨ m = b0) ∨
          ((∀ m : Fin 4, ¬ (e01 pick_v1 m = col ∧ cH s(if m.1 < 2 then p1 else p2, q m) = col)) ∧
            (Finset.univ.filter (fun m : Fin 4 => e01 pick_v1 m = col)).card ≤ 2) := by
        intro pick_v1 col
        rcases fin2_eq_or_eq col km with hcol_km | hcol_kb
        · subst hcol_km
          left
          let m0 : Fin 4 := if pick_v1 then 1 else 0
          let b0 : Fin 4 := if k 2 = kb then 2 else 3
          have hb_ne : b0 ≠ m0 := by cases pick_v1 <;> dsimp only [b0, m0] <;> split_ifs <;> decide
          have hk23_opp : (k 2 = km ∧ k 3 = kb) ∨ (k 2 = kb ∧ k 3 = km) := by
            rcases fin2_eq_or_eq (k 2) km with h2 | h2
            · exact Or.inl ⟨h2, fin2_ne_iff_eq_opp2.mp (fun h3 => h23 (h2.trans h3.symm))⟩
            · have h3c : k 3 = km := by
                rcases fin2_eq_or_eq (k 3) km with h3 | h3
                · exact h3
                · exact False.elim (h23 (h2.trans h3.symm))
              exact Or.inr ⟨h2, h3c⟩
          refine ⟨m0, ?_, ?_, ?_, b0, hb_ne, ?_⟩
          · cases pick_v1 <;> simp [m0, e01]
          · cases pick_v1
            · simp [m0]; exact rfl
            · simp [m0]; exact h01.symm
          · intro m hm ⟨hem, hkm⟩
            change e01 pick_v1 m = km at hem
            change k m = km at hkm
            fin_cases m <;> cases pick_v1 <;> simp [m0, e01] at hm hem
            all_goals first | exact hm rfl | exact hkm_kb hem | exact hkm_kb.symm hem |
              exact opp2_ne (k _) (hem.trans hkm.symm)
          · intro m hm
            change e01 pick_v1 m = km at hm
            fin_cases m <;> cases pick_v1 <;> simp [m0, b0, e01] at hm ⊢
            all_goals first | exact False.elim (hkm_kb.symm hm) |
              (rcases hk23_opp with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> simp [h2, h3, kb, hkm_kb, opp2_opp2] at hm ⊢)
        · change col = kb at hcol_kb; subst hcol_kb
          right
          refine ⟨fun m ⟨hem, hkm⟩ => ?_, ?_⟩
          · change e01 pick_v1 m = kb at hem
            change k m = kb at hkm
            fin_cases m <;> cases pick_v1 <;> simp [e01] at hem
            all_goals first
              | exact hkm_kb hkm
              | exact hkm_kb (hk1.symm.trans hkm)
              | exact opp2_ne (k _) (hem.trans hkm.symm)
          · let a0 : Fin 4 := if pick_v1 then 0 else 1
            let a2 : Fin 4 := if k 2 = km then 2 else 3
            refine fin4_card_le_two _ a0 a2 fun m hm => ?_
            fin_cases m <;> cases pick_v1 <;> simp [a0, a2, e01] at hm ⊢
            all_goals first | exact False.elim (hkm_kb hm) |
              (rcases fin2_eq_or_eq (k 2) km with h2 | h2
               · have h3 : k 3 = kb := fin2_ne_iff_eq_opp2.mp (fun h => h23 (h2.trans h.symm))
                 simp [h2, h3, kb, opp2_opp2, hkm_kb] at hm ⊢
               · have h3 : k 3 = km := by
                   rcases fin2_eq_or_eq (k 3) km with h3 | h3
                   · exact h3
                   · exact False.elim (h23 (h2.trans h3.symm))
                 simp [h2, h3, kb, opp2_opp2, hkm_kb] at hm ⊢)
      have he01_ne : ∀ (pick_v1 : Bool) (i : Fin 4), i ≠ (if pick_v1 then 1 else 0) → e01 pick_v1 i ≠ k i := by
        intro pick_v1 i hi heq
        fin_cases i <;> cases pick_v1 <;> simp [e01] at hi heq
        all_goals first
          | exact hkm_kb heq
          | exact hkm_kb.symm heq
          | exact hkm_kb.symm (heq.trans hk1)
      by_cases h0ext : ∃ z0 : V, ∃ hz0 : z0 ∈ S0, mate (v 0) = some z0 ∧ IsMonoAt H cH ⟨z0, hS0_sub_S hz0⟩
      · obtain ⟨z0, hz0, hm0, hz0m⟩ := h0ext
        refine finish_e (e01 true) (hgood01 true) ?_ ?_
        · intro i j hab
          by_cases hi1 : i = 1
          · have hj1 : j ≠ 1 := fun h => (hmate (v i) (v j) hab).1 (by rw [hi1, h])
            exact Or.inr (he01_ne true j (by simpa using hj1))
          · exact Or.inl (he01_ne true i (by simpa using hi1))
        · intro i z hz hmz
          by_cases hi1 : i = 1
          · subst hi1
            right
            intro hzm
            exact hnbmH ⟨z0, hS0_sub_S hz0⟩ ⟨z, hS0_sub_S hz⟩ (hmH_01 z0 z hz0 hz hm0 hmz) ⟨hz0m, hzm⟩
          · exact Or.inl (he01_ne true i (by simpa using hi1))
      · refine finish_e (e01 false) (hgood01 false) ?_ ?_
        · intro i j hab
          by_cases hi0 : i = 0
          · have hj0 : j ≠ 0 := fun h => (hmate (v i) (v j) hab).1 (by rw [hi0, h])
            exact Or.inr (he01_ne false j (by simpa using hj0))
          · exact Or.inl (he01_ne false i (by simpa using hi0))
        · intro i z hz hmz
          by_cases hi0 : i = 0
          · subst hi0; exact Or.inr fun hzm => h0ext ⟨z, hz, hmz, hzm⟩
          · exact Or.inl (he01_ne false i (by simpa using hi0))
    · by_cases h23 : k 2 = k 3
      · let km := k 2
        let kb := opp2 km
        have hk3 : k 3 = km := h23.symm
        have hkm_kb : km ≠ kb := (opp2_ne km).symm
        let e23 : Bool → Fin 4 → Fin 2 := fun pick_v3 i => match i.1 with
          | 0 => opp2 (k 0)
          | 1 => opp2 (k 1)
          | 2 => if pick_v3 then kb else km
          | _ => if pick_v3 then km else kb
        have hgood23 : ∀ (pick_v3 : Bool) (col : Fin 2),
            (∃ m0 : Fin 4, e23 pick_v3 m0 = col ∧ cH s(if m0.1 < 2 then p1 else p2, q m0) = col ∧
              (∀ m : Fin 4, m ≠ m0 → ¬ (e23 pick_v3 m = col ∧ cH s(if m.1 < 2 then p1 else p2, q m) = col)) ∧
              ∃ b0 : Fin 4, b0 ≠ m0 ∧ ∀ m : Fin 4, e23 pick_v3 m = col → m = m0 ∨ m = b0) ∨
            ((∀ m : Fin 4, ¬ (e23 pick_v3 m = col ∧ cH s(if m.1 < 2 then p1 else p2, q m) = col)) ∧
              (Finset.univ.filter (fun m : Fin 4 => e23 pick_v3 m = col)).card ≤ 2) := by
          intro pick_v3 col
          rcases fin2_eq_or_eq col km with hcol_km | hcol_kb
          · subst hcol_km
            left
            let m0 : Fin 4 := if pick_v3 then 3 else 2
            let b0 : Fin 4 := if k 0 = kb then 0 else 1
            have hb_ne : b0 ≠ m0 := by cases pick_v3 <;> dsimp only [b0, m0] <;> split_ifs <;> decide
            have hk01_opp : (k 0 = km ∧ k 1 = kb) ∨ (k 0 = kb ∧ k 1 = km) := by
              rcases fin2_eq_or_eq (k 0) km with h0 | h0
              · exact Or.inl ⟨h0, fin2_ne_iff_eq_opp2.mp (fun h1 => h01 (h0.trans h1.symm))⟩
              · have h1c : k 1 = km := by
                  rcases fin2_eq_or_eq (k 1) km with h1 | h1
                  · exact h1
                  · exact False.elim (h01 (h0.trans h1.symm))
                exact Or.inr ⟨h0, h1c⟩
            refine ⟨m0, ?_, ?_, ?_, b0, hb_ne, ?_⟩
            · cases pick_v3 <;> simp [m0, e23]
            · cases pick_v3
              · simp [m0]; exact rfl
              · simp [m0]; exact h23.symm
            · intro m hm ⟨hem, hkm⟩
              change e23 pick_v3 m = km at hem
              change k m = km at hkm
              fin_cases m <;> cases pick_v3 <;> simp [m0, e23] at hm hem
              all_goals first | exact hm rfl | exact hkm_kb hem | exact hkm_kb.symm hem |
                exact opp2_ne (k _) (hem.trans hkm.symm)
            · intro m hm
              change e23 pick_v3 m = km at hm
              fin_cases m <;> cases pick_v3 <;> simp [m0, b0, e23] at hm ⊢
              all_goals first | exact False.elim (hkm_kb.symm hm) |
                (rcases hk01_opp with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, kb, hkm_kb, opp2_opp2] at hm ⊢)
          · change col = kb at hcol_kb; subst hcol_kb
            right
            refine ⟨fun m ⟨hem, hkm⟩ => ?_, ?_⟩
            · change e23 pick_v3 m = kb at hem
              change k m = kb at hkm
              fin_cases m <;> cases pick_v3 <;> simp [e23] at hem
              all_goals first
                | exact opp2_ne (k _) (hem.trans hkm.symm)
                | exact hkm_kb hkm
                | exact hkm_kb (hk3.symm.trans hkm)
            · let a2 : Fin 4 := if pick_v3 then 2 else 3
              let a0 : Fin 4 := if k 0 = km then 0 else 1
              refine fin4_card_le_two _ a0 a2 fun m hm => ?_
              fin_cases m <;> cases pick_v3 <;> simp [a0, a2, e23] at hm ⊢
              all_goals first | exact False.elim (hkm_kb hm) |
                (rcases fin2_eq_or_eq (k 0) km with h0 | h0
                 · have h1 : k 1 = kb := fin2_ne_iff_eq_opp2.mp (fun h => h01 (h0.trans h.symm))
                   simp [h0, h1, kb, opp2_opp2, hkm_kb] at hm ⊢
                 · have h1 : k 1 = km := by
                     rcases fin2_eq_or_eq (k 1) km with h1 | h1
                     · exact h1
                     · exact False.elim (h01 (h0.trans h1.symm))
                   simp [h0, h1, kb, opp2_opp2, hkm_kb] at hm ⊢)
        have he23_ne : ∀ (pick_v3 : Bool) (i : Fin 4), i ≠ (if pick_v3 then 3 else 2) → e23 pick_v3 i ≠ k i := by
          intro pick_v3 i hi heq
          fin_cases i <;> cases pick_v3 <;> simp [e23] at hi heq
          all_goals first
            | exact opp2_ne (k _) heq
            | exact hkm_kb heq
            | exact hkm_kb.symm heq
            | exact hkm_kb.symm (heq.trans hk3)
        by_cases h2ext : ∃ z2 : V, ∃ hz2 : z2 ∈ S0, mate (v 2) = some z2 ∧ IsMonoAt H cH ⟨z2, hS0_sub_S hz2⟩
        · obtain ⟨z2, hz2, hm2, hz2m⟩ := h2ext
          refine finish_e (e23 true) (hgood23 true) ?_ ?_
          · intro i j hab
            by_cases hi3 : i = 3
            · have hj3 : j ≠ 3 := fun h => (hmate (v i) (v j) hab).1 (by rw [hi3, h])
              exact Or.inr (he23_ne true j (by simpa using hj3))
            · exact Or.inl (he23_ne true i (by simpa using hi3))
          · intro i z hz hmz
            by_cases hi3 : i = 3
            · subst hi3
              right
              intro hzm
              exact hnbmH ⟨z2, hS0_sub_S hz2⟩ ⟨z, hS0_sub_S hz⟩ (hmH_23 z2 z hz2 hz hm2 hmz) ⟨hz2m, hzm⟩
            · exact Or.inl (he23_ne true i (by simpa using hi3))
        · refine finish_e (e23 false) (hgood23 false) ?_ ?_
          · intro i j hab
            by_cases hi2 : i = 2
            · have hj2 : j ≠ 2 := fun h => (hmate (v i) (v j) hab).1 (by rw [hi2, h])
              exact Or.inr (he23_ne false j (by simpa using hj2))
            · exact Or.inl (he23_ne false i (by simpa using hi2))
          · intro i z hz hmz
            by_cases hi2 : i = 2
            · subst hi2; exact Or.inr fun hzm => h2ext ⟨z, hz, hmz, hzm⟩
            · exact Or.inl (he23_ne false i (by simpa using hi2))
      · let eBI : Fin 4 → Fin 2 := fun i => opp2 (k i)
        refine finish_e eBI (fun col => Or.inr ⟨fun m ⟨hem, hkm⟩ =>
            opp2_ne (k m) (hem.trans hkm.symm), ?_⟩)
          (fun i _ _ => Or.inl (opp2_ne (k i)))
          (fun i _ _ _ => Or.inl (opp2_ne (k i)))
        let a01 : Fin 4 := if k 0 = opp2 col then 0 else 1
        let a23 : Fin 4 := if k 2 = opp2 col then 2 else 3
        refine fin4_card_le_two _ a01 a23 fun m hm => ?_
        have hkm_eq : k m = opp2 col := fin2_ne_iff_eq_opp2.mp fun h1 => by
          change opp2 (k m) = col at hm
          rw [h1] at hm
          exact opp2_ne col hm
        fin_cases m <;> dsimp only [a01, a23]
        · left; split_ifs with h0 <;> [rfl; exact False.elim (h0 hkm_eq)]
        · left; have h0n : k 0 ≠ opp2 col := fun h => h01 (h.trans hkm_eq.symm)
          split_ifs with h0 <;> [exact False.elim (h0n h0); rfl]
        · right; split_ifs with h2 <;> [rfl; exact False.elim (h2 hkm_eq)]
        · right; have h2n : k 2 ≠ opp2 col := fun h => h23 (h.trans hkm_eq.symm)
          split_ifs with h2 <;> [exact False.elim (h2n h2); rfl]
  have hm_z_none_m1 : ∀ (i : Fin 4) (z : V) (hz : z ∈ S0), mate (v i) = some z →
      m1 ⟨z, hS0_sub_S hz⟩ = none := by
    intro i z hz hmv
    have hmz_v : mate z = some (v i) := (hmate (v i) z hmv).2.2.2
    have hzH_ne1 : ⟨z, hS0_sub_S hz⟩ ≠ p1 := fun h => hz.2 0 (congrArg Subtype.val h)
    have hzH_ne2 : ⟨z, hS0_sub_S hz⟩ ≠ p2 := fun h => hz.2 2 (congrArg Subtype.val h)
    dsimp only [m1, addMatchPair_p23]
    rw [if_neg hzH_ne1, if_neg hzH_ne2]
    exact hm_res_none_off ⟨z, hS0_sub_S hz⟩ ⟨i, hmz_v⟩
  have finish_m2 : ∀ (m2 : VH → Option VH), IsV2Matching H m2 →
      m2 p1 = some p2 →
      (∀ x y : VH, m_res x = some y → m2 x = some y) →
      (∀ z0 z1 : V, (hz0 : z0 ∈ S0) → (hz1 : z1 ∈ S0) →
        mate (v 0) = some z0 → mate (v 1) = some z1 → m2 ⟨z0, hS0_sub_S hz0⟩ = some ⟨z1, hS0_sub_S hz1⟩) →
      (∀ i : Fin 4, i = 2 ∨ i = 3 → ∀ z : V, (hz : z ∈ S0) → mate (v i) = some z →
        m2 ⟨z, hS0_sub_S hz⟩ = none) →
      ∃ c : Sym2 V → Fin 2, SatisfiesMatchingNBM G mate c := by
    intro m2 hm2 hm2_p12 hm2_res hm2_01 hm2_23_none
    by_cases hm23 : ∃ z2 z3 : V, ∃ (hz2 : z2 ∈ S0) (hz3 : z3 ∈ S0),
        mate (v 2) = some z2 ∧ mate (v 3) = some z3
    · obtain ⟨z2, z3, hz2, hz3, hmv2, hmv3⟩ := hm23
      let z2H : VH := ⟨z2, hS0_sub_S hz2⟩
      let z3H : VH := ⟨z3, hS0_sub_S hz3⟩
      have hz23 : z2 ≠ z3 := fun h => by
        have := hv_inj (isV2Matching_inj hmate hmv2 (h ▸ hmv3)); cases this
      have hz23H : z2H ≠ z3H := fun h => hz23 (congrArg Subtype.val h)
      have hz2_deg : H.degree z2H = 2 := (hdeg_eq z2H).trans (hmate (v 2) z2 hmv2).2.2.1
      have hz3_deg : H.degree z3H = 2 := (hdeg_eq z3H).trans (hmate (v 3) z3 hmv3).2.2.1
      have hm2_z2 : m2 z2H = none := hm2_23_none 2 (Or.inl rfl) z2 hz2 hmv2
      have hm2_z3 : m2 z3H = none := hm2_23_none 3 (Or.inr rfl) z3 hz3 hmv3
      let mH := addMatchPair_p23 m2 z2H z3H
      have hmH : IsV2Matching H mH :=
        isV2Matching_addMatchPair_p23 hm2 hz23H hz2_deg hz3_deg hm2_z2 hm2_z3
      have hp1_nz2 : p1 ≠ z2H := fun h => hz2.2 0 (congrArg Subtype.val h.symm)
      have hp1_nz3 : p1 ≠ z3H := fun h => hz3.2 0 (congrArg Subtype.val h.symm)
      refine solve_degR0_with_mH mH hmH ?_ ?_ ?_ ?_
      · dsimp only [mH, addMatchPair_p23]
        rw [if_neg hp1_nz2, if_neg hp1_nz3]; exact hm2_p12
      · intro x y hxy
        have hx2 : x ≠ z2H := fun h => by rw [h] at hxy; have := hm2_res z2H y hxy; rw [this] at hm2_z2; cases hm2_z2
        have hx3 : x ≠ z3H := fun h => by rw [h] at hxy; have := hm2_res z3H y hxy; rw [this] at hm2_z3; cases hm2_z3
        dsimp only [mH, addMatchPair_p23]
        rw [if_neg hx2, if_neg hx3]; exact hm2_res x y hxy
      · intro z0 z1 hz0 hz1 h0 h1
        have hz0_2 : z0 ≠ z2 := fun h => by have := hv_inj (isV2Matching_inj hmate h0 (h ▸ hmv2)); cases this
        have hz0_3 : z0 ≠ z3 := fun h => by have := hv_inj (isV2Matching_inj hmate h0 (h ▸ hmv3)); cases this
        dsimp only [mH, addMatchPair_p23]
        rw [if_neg (fun h => hz0_2 (congrArg Subtype.val h)), if_neg (fun h => hz0_3 (congrArg Subtype.val h))]
        exact hm2_01 z0 z1 hz0 hz1 h0 h1
      · intro z2' z3' _ _ h2' h3'
        have hz2eq : z2' = z2 := Option.some.inj (h2'.symm.trans hmv2)
        have hz3eq : z3' = z3 := Option.some.inj (h3'.symm.trans hmv3)
        subst hz2eq; subst hz3eq
        dsimp only [mH, addMatchPair_p23]; exact if_pos rfl
    · refine solve_degR0_with_mH m2 hm2 hm2_p12 hm2_res hm2_01 ?_
      intro z2 z3 hz2 hz3 h2 h3
      exact False.elim (hm23 ⟨z2, z3, hz2, hz3, h2, h3⟩)
  by_cases hm01 : ∃ z0 z1 : V, ∃ (hz0 : z0 ∈ S0) (hz1 : z1 ∈ S0),
      mate (v 0) = some z0 ∧ mate (v 1) = some z1
  · obtain ⟨z0, z1, hz0, hz1, hmv0, hmv1⟩ := hm01
    let z0H : VH := ⟨z0, hS0_sub_S hz0⟩
    let z1H : VH := ⟨z1, hS0_sub_S hz1⟩
    have hz01 : z0 ≠ z1 := fun h => by
      have := hv_inj (isV2Matching_inj hmate hmv0 (h ▸ hmv1)); cases this
    have hz01H : z0H ≠ z1H := fun h => hz01 (congrArg Subtype.val h)
    have hz0_deg : H.degree z0H = 2 := (hdeg_eq z0H).trans (hmate (v 0) z0 hmv0).2.2.1
    have hz1_deg : H.degree z1H = 2 := (hdeg_eq z1H).trans (hmate (v 1) z1 hmv1).2.2.1
    have hm1_z0 : m1 z0H = none := hm_z_none_m1 0 z0 hz0 hmv0
    have hm1_z1 : m1 z1H = none := hm_z_none_m1 1 z1 hz1 hmv1
    let m2 := addMatchPair_p23 m1 z0H z1H
    have hm2 : IsV2Matching H m2 :=
      isV2Matching_addMatchPair_p23 hm1 hz01H hz0_deg hz1_deg hm1_z0 hm1_z1
    have hp1_nz0 : p1 ≠ z0H := fun h => hz0.2 0 (congrArg Subtype.val h.symm)
    have hp1_nz1 : p1 ≠ z1H := fun h => hz1.2 0 (congrArg Subtype.val h.symm)
    have hm1_p12 : m1 p1 = some p2 := by dsimp only [m1, addMatchPair_p23]; exact if_pos rfl
    have hm1_res : ∀ x y : VH, m_res x = some y → m1 x = some y := fun x y hxy => by
      have hxp1 : x ≠ p1 := fun h => by rw [h] at hxy; simp [m_res] at hxy
      have hxp2 : x ≠ p2 := fun h => by rw [h] at hxy; simp [m_res] at hxy
      dsimp only [m1, addMatchPair_p23]; rw [if_neg hxp1, if_neg hxp2]; exact hxy
    refine finish_m2 m2 hm2 ?_ ?_ ?_ ?_
    · dsimp only [m2, addMatchPair_p23]; rw [if_neg hp1_nz0, if_neg hp1_nz1]; exact hm1_p12
    · intro x y hxy
      have hx0 : x ≠ z0H := fun h => by rw [h] at hxy; have := hm1_res z0H y hxy; rw [this] at hm1_z0; cases hm1_z0
      have hx1 : x ≠ z1H := fun h => by rw [h] at hxy; have := hm1_res z1H y hxy; rw [this] at hm1_z1; cases hm1_z1
      dsimp only [m2, addMatchPair_p23]; rw [if_neg hx0, if_neg hx1]; exact hm1_res x y hxy
    · intro z0' z1' _ _ h0' h1'
      have hz0eq : z0' = z0 := Option.some.inj (h0'.symm.trans hmv0)
      have hz1eq : z1' = z1 := Option.some.inj (h1'.symm.trans hmv1)
      subst hz0eq; subst hz1eq
      dsimp only [m2, addMatchPair_p23]; exact if_pos rfl
    · intro i hi z hz hmz
      have hne0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
      have hne1 : i ≠ 1 := by rcases hi with rfl | rfl <;> decide
      have hzz0 : z ≠ z0 := fun h => hne0 (hv_inj (isV2Matching_inj hmate hmz (h ▸ hmv0)))
      have hzz1 : z ≠ z1 := fun h => hne1 (hv_inj (isV2Matching_inj hmate hmz (h ▸ hmv1)))
      dsimp only [m2, addMatchPair_p23]
      rw [if_neg (fun h => hzz0 (congrArg Subtype.val h)), if_neg (fun h => hzz1 (congrArg Subtype.val h))]
      exact hm_z_none_m1 i z hz hmz
  · have hm1_p12 : m1 p1 = some p2 := by dsimp only [m1, addMatchPair_p23]; exact if_pos rfl
    have hm1_res : ∀ x y : VH, m_res x = some y → m1 x = some y := fun x y hxy => by
      have hxp1 : x ≠ p1 := fun h => by rw [h] at hxy; simp [m_res] at hxy
      have hxp2 : x ≠ p2 := fun h => by rw [h] at hxy; simp [m_res] at hxy
      dsimp only [m1, addMatchPair_p23]; rw [if_neg hxp1, if_neg hxp2]; exact hxy
    refine finish_m2 m1 hm1 hm1_p12 hm1_res ?_ (fun i _ z hz hmz => hm_z_none_m1 i z hz hmz)
    intro z0 z1 hz0 hz1 h0 h1
    exact False.elim (hm01 ⟨z0, z1, hz0, hz1, h0, h1⟩)

/-- Case 5 (`matchingNBM_nontwin_no_ext_extend`): Non-Twin pivot `(u, v1, v2, w1, w2)` where `v1, v2`
have no external mates (`mate v1 ∈ {none, some v2}`, `mate v2 ∈ {none, some v1}`) reduces via
`H* = starGraph (G \ {v1, v2}) w1 w2` + `{some u, none}` to `SatisfiesMatchingNBM`. -/
theorem matchingNBM_nontwin_no_ext_extend {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (heven : IsEvenDeg24 G)
    (ih : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj],
      Fintype.card U < Fintype.card V → IsDegenerateV H 2 → IsEvenDeg24 H →
      ∀ (mateH : U → Option U), IsV2Matching H mateH →
      ∃ cH : Sym2 U → Fin 2, SatisfiesMatchingNBM H mateH cH)
    {u v1 v2 w1 w2 : V}
    (hu4 : G.degree u = 4) (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (huv1 : G.Adj u v1) (huv2 : G.Adj u v2) (h12 : v1 ≠ v2) (hn12 : ¬ G.Adj v1 v2)
    (hw1u : w1 ≠ u) (hv1w1 : G.Adj v1 w1) (honly1 : ∀ z, G.Adj v1 z → z = u ∨ z = w1)
    (hw2u : w2 ≠ u) (hv2w2 : G.Adj v2 w2) (honly2 : ∀ z, G.Adj v2 z → z = u ∨ z = w2)
    (hw12 : w1 ≠ w2)
    (mate : V → Option V) (hmate : IsV2Matching G mate)
    (hno1 : ∀ z : V, mate v1 = some z → z = v2)
    (hno2 : ∀ z : V, mate v2 = some z → z = v1) :
    ∃ c : Sym2 V → Fin 2, SatisfiesMatchingNBM G mate c := by
  classical
  have hw1v2 : w1 ≠ v2 := fun h => hn12 (h ▸ hv1w1)
  have hw2v1 : w2 ≠ v1 := fun h => hn12 (h ▸ hv2w2.symm)
  let V1 := {y : V // y ≠ v2}
  let G1 := G.induce ({y : V | y ≠ v2} : Set V)
  let v1_1 : V1 := ⟨v1, h12⟩
  let u1 : V1 := ⟨u, huv2.ne⟩
  let w1_1 : V1 := ⟨w1, hw1v2⟩
  let w2_1 : V1 := ⟨w2, hv2w2.ne.symm⟩
  let V12 := {x : V1 // x ≠ v1_1}
  let G12 := G1.induce ({x : V1 | x ≠ v1_1} : Set V1)
  let u12 : V12 := ⟨u1, fun h => huv1.ne (congrArg Subtype.val h)⟩
  let w1_12 : V12 := ⟨w1_1, fun h => hv1w1.ne (congrArg Subtype.val h).symm⟩
  let w2_12 : V12 := ⟨w2_1, fun h => hw2v1 (congrArg Subtype.val h)⟩
  have hw12_12 : w1_12 ≠ w2_12 := fun h => hw12 (congrArg (fun t : V12 => t.1.1) h)
  let Hstar := starGraph G12 w1_12 w2_12
  have hlt1 : Fintype.card V1 < Fintype.card V :=
    Fintype.card_subtype_lt (p := fun y : V => y ≠ v2) (x := v2) (fun h => h rfl)
  have hlt12 : Fintype.card V12 < Fintype.card V1 :=
    Fintype.card_subtype_lt (p := fun x : V1 => x ≠ v1_1) (x := v1_1) (fun h => h rfl)
  have hlt : Fintype.card (Option V12) < Fintype.card V := by
    rw [Fintype.card_option]; omega
  have hdeg12 : IsDegenerateV G12 2 := isDegenerateV_induce G1 (isDegenerateV_induce G hdeg _) _
  have hdeg_star : IsDegenerateV Hstar 2 := isDegenerateV_starGraph w1_12 w2_12 hdeg12
  have hnone_deg2 : Hstar.degree none = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : Hstar.neighborFinset none = {some w1_12, some w2_12} := by
      ext y
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      cases y with
      | none => simp [Hstar]
      | some z =>
        rw [starGraph_none_some]
        constructor
        · rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl]
        · rintro (h | h) <;> [exact Or.inl (Option.some.inj h); exact Or.inr (Option.some.inj h)]
    rw [hset, Finset.card_pair (fun h => hw12_12 (Option.some.inj h))]
  have hdeg_u12 : G12.degree u12 = 2 := degree_induce2_eq_two G h12 huv1 huv2 hu4
  have hu_star_deg2 : Hstar.degree (some u12) = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : Hstar.neighborFinset (some u12) = (G12.neighborFinset u12).image some := by
      ext y
      rw [mem_neighborFinset, Finset.mem_image]
      cases y with
      | none =>
        constructor
        · intro hy
          rcases (starGraph_some_none G12 w1_12 w2_12 u12).mp hy with h | h
          · exact False.elim (hw1u (congrArg (fun t : V12 => t.1.1) h).symm)
          · exact False.elim (hw2u (congrArg (fun t : V12 => t.1.1) h).symm)
        · rintro ⟨_, _, h⟩; cases h
      | some t =>
        constructor
        · intro hy; exact ⟨t, (mem_neighborFinset G12 u12 t).mpr hy, rfl⟩
        · rintro ⟨z, hz, hzq⟩; rcases Option.some.inj hzq with rfl; exact (mem_neighborFinset G12 u12 z).mp hz
    rw [hset, Finset.card_image_of_injective _ (Option.some_injective V12),
        SimpleGraph.card_neighborFinset_eq_degree, hdeg_u12]
  have heven_star : IsEvenDeg24 Hstar := fun x => by
    cases x with
    | none => exact Or.inl hnone_deg2
    | some z =>
      by_cases hzu : z = u12
      · rw [hzu]; exact Or.inl hu_star_deg2
      · have hzu' : z.1.1 ≠ u := fun h => hzu (Subtype.ext (Subtype.ext h))
        have hzv1 : z.1.1 ≠ v1 := fun h => z.2 (Subtype.ext h)
        have hzv2 : z.1.1 ≠ v2 := z.1.2
        have hdeq : Hstar.degree (some z) = G.degree z.1.1 := by
          convert starGraph_degree_some_eq_p19 G honly1 honly2 h12 hw1u hv1w1 hw2u hv2w2 hw12 hw1v2 hw2v1
            hzv1 hzv2 hzu'
        rw [hdeq]; exact heven z.1.1
  have hx_mate_in : ∀ (x y : V), x ≠ v2 → x ≠ v1 → x ≠ u → mate x = some y →
      y ≠ v2 ∧ y ≠ v1 ∧ y ≠ u := fun x y hxv2 hxv1 _ hmx =>
    ⟨fun h => hxv1 (hno2 x ((hmate x y hmx).2.2.2 ▸ h ▸ rfl)),
     fun h => hxv2 (hno1 x ((hmate x y hmx).2.2.2 ▸ h ▸ rfl)),
     fun h => by have hd := (hmate x y hmx).2.2.1; rw [h, hu4] at hd; omega⟩
  let m_off : Option V12 → Option (Option V12) := fun x => match x with
    | none => none
    | some z => if z = u12 then none else match mate z.1.1 with
      | none => none
      | some y => if hy : y ≠ v2 ∧ y ≠ v1 ∧ y ≠ u then
          some (some ⟨⟨y, hy.1⟩, fun h => hy.2.1 (congrArg Subtype.val h)⟩)
        else none
  have hm_off : IsV2Matching Hstar m_off := fun a b hab => by
    cases a with
    | none => simp [m_off] at hab
    | some z =>
      dsimp only [m_off] at hab
      by_cases hzu : z = u12
      · rw [if_pos hzu] at hab; cases hab
      · rw [if_neg hzu] at hab
        cases hm : mate z.1.1 with
        | none => simp [hm] at hab
        | some y =>
          rw [hm] at hab; dsimp only at hab
          have hy_in := hx_mate_in z.1.1 y z.1.2 (fun h => z.2 (Subtype.ext h))
            (fun h => hzu (Subtype.ext (Subtype.ext h))) hm
          rw [dif_pos hy_in] at hab
          rcases Option.some.inj hab with rfl
          have hinfo := hmate z.1.1 y hm
          let y12 : V12 := ⟨⟨y, hy_in.1⟩, fun h => hy_in.2.1 (congrArg Subtype.val h)⟩
          have hyu : y12 ≠ u12 := fun h => hy_in.2.2 (congrArg (fun t : V12 => t.1.1) h)
          have hdz : Hstar.degree (some z) = 2 := by
            have hd := starGraph_degree_some_eq_p19 G honly1 honly2 h12 hw1u hv1w1 hw2u hv2w2 hw12 hw1v2 hw2v1
              (fun h => z.2 (Subtype.ext h)) z.1.2 (fun h => hzu (Subtype.ext (Subtype.ext h)))
            change Hstar.degree (some z) = G.degree z.1.1 at hd
            exact hd.trans hinfo.2.1
          have hdy : Hstar.degree (some y12) = 2 := by
            have hd := starGraph_degree_some_eq_p19 G honly1 honly2 h12 hw1u hv1w1 hw2u hv2w2 hw12 hw1v2 hw2v1
              hy_in.2.1 hy_in.1 hy_in.2.2
            change Hstar.degree (some y12) = G.degree y at hd
            exact hd.trans hinfo.2.2.1
          refine ⟨fun h => hinfo.1 (congrArg (fun t : Option V12 => match t with | none => z.1.1 | some w => w.1.1) h),
            hdz, hdy, ?_⟩
          dsimp only [m_off]
          rw [if_neg hyu, hinfo.2.2.2]
          dsimp only
          have hzin : z.1.1 ≠ v2 ∧ z.1.1 ≠ v1 ∧ z.1.1 ≠ u :=
            ⟨z.1.2, fun h => z.2 (Subtype.ext h), fun h => hzu (Subtype.ext (Subtype.ext h))⟩
          rw [dif_pos hzin]
          exact rfl
  let mateH := addMatchPair_p23 m_off (some u12) none
  have hmateH : IsV2Matching Hstar mateH :=
    isV2Matching_addMatchPair_p23 hm_off (Option.some_ne_none u12) hu_star_deg2 hnone_deg2
      (by simp [m_off]) rfl
  obtain ⟨cstar, hcstar, hnbmH⟩ := ih Hstar hlt hdeg_star heven_star mateH hmateH
  let c12 : Sym2 V12 → Fin 2 := fun e => cstar (Sym2.map some e)
  have hc12 : IsLinearColoringV G12 c12 := isLinearColoringV_of_starGraph_p19 w1_12 w2_12 cstar hcstar
  let c1 := cstar s(none, some w1_12)
  let c2 := cstar s(none, some w2_12)
  have hstar_deg := (isLinearColoringV_iff_degree Hstar cstar).mp hcstar
  have hw1_le : (colorClassV G12 c12 c1).degree w1_12 ≤ 1 :=
    colorClassV_starGraph_degree_le_sub_one G12 cstar c12 (fun _ => rfl) c1
      (Or.inl rfl) rfl ((hstar_deg c1).2 (some w1_12))
  have hw2_le : (colorClassV G12 c12 c2).degree w2_12 ≤ 1 :=
    colorClassV_starGraph_degree_le_sub_one G12 cstar c12 (fun _ => rfl) c2
      (Or.inr rfl) rfl ((hstar_deg c2).2 (some w2_12))
  have hkeep_mono : ∀ (c : Sym2 V → Fin 2),
      (∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y)) →
      c s(v1, w1) = c1 → c s(v2, w2) = c2 →
      ∀ x : V12, x ≠ u12 → IsMonoAt G c x.1.1 → IsMonoAt Hstar cstar (some x) := by
    intro c hagree hcw1 hcw2 x hxu ⟨col, hcol⟩
    refine ⟨col, fun y hy => ?_⟩
    cases y with
    | none =>
      rcases (starGraph_some_none G12 w1_12 w2_12 x).mp hy with rfl | rfl
      · rw [Sym2.eq_swap]; change c1 = col
        rw [← hcw1, Sym2.eq_swap]; exact hcol v1 hv1w1.symm
      · rw [Sym2.eq_swap]; change c2 = col
        rw [← hcw2, Sym2.eq_swap]; exact hcol v2 hv2w2.symm
    | some z =>
      have hadj : G.Adj x.1.1 z.1.1 := hy
      exact (hagree x z).symm.trans (hcol z.1.1 hadj)
  have finish_with_ext : ∀ (c : Sym2 V → Fin 2), IsLinearColoringV G c →
      (∀ x y : V12, c s(x.1.1, y.1.1) = c12 s(x, y)) →
      c s(v1, w1) = c1 → c s(v2, w2) = c2 →
      ¬ (IsMonoAt G c v1 ∧ IsMonoAt G c v2) →
      ∃ c' : Sym2 V → Fin 2, SatisfiesMatchingNBM G mate c' := by
    intro c hc hagree hcw1 hcw2 hnbm_12
    refine ⟨c, hc, fun a b hab ⟨hma, hmb⟩ => ?_⟩
    by_cases ha1 : a = v1
    · subst ha1; rcases hno1 b hab with rfl; exact hnbm_12 ⟨hma, hmb⟩
    · by_cases ha2 : a = v2
      · subst ha2; rcases hno2 b hab with rfl; exact hnbm_12 ⟨hmb, hma⟩
      · by_cases hb1 : b = v1
        · subst hb1; rcases hno1 a (hmate a b hab).2.2.2 with rfl; exact hnbm_12 ⟨hmb, hma⟩
        · by_cases hb2 : b = v2
          · subst hb2; rcases hno2 a (hmate a b hab).2.2.2 with rfl; exact hnbm_12 ⟨hma, hmb⟩
          · have hau : a ≠ u := fun h => by have hd := (hmate a b hab).2.1; rw [h, hu4] at hd; omega
            have hbu : b ≠ u := fun h => by have hd := (hmate a b hab).2.2.1; rw [h, hu4] at hd; omega
            let a12 : V12 := ⟨⟨a, ha2⟩, fun h => ha1 (congrArg Subtype.val h)⟩
            let b12 : V12 := ⟨⟨b, hb2⟩, fun h => hb1 (congrArg Subtype.val h)⟩
            have ha_u : a12 ≠ u12 := fun h => hau (congrArg (fun t : V12 => t.1.1) h)
            have hb_u : b12 ≠ u12 := fun h => hbu (congrArg (fun t : V12 => t.1.1) h)
            have hmH : mateH (some a12) = some (some b12) := by
              dsimp only [mateH, addMatchPair_p23, m_off]
              rw [if_neg (fun h => ha_u (Option.some.inj h)), if_neg (Option.some_ne_none a12),
                  if_neg ha_u, hab]
              dsimp only
              have hbin : b ≠ v2 ∧ b ≠ v1 ∧ b ≠ u := ⟨hb2, hb1, hbu⟩
              rw [dif_pos hbin]
            exact hnbmH (some a12) (some b12) hmH
              ⟨hkeep_mono c hagree hcw1 hcw2 a12 ha_u hma,
               hkeep_mono c hagree hcw1 hcw2 b12 hb_u hmb⟩
  by_cases hc12_ne : c1 ≠ c2
  · obtain ⟨c, hc, hagree, hc_w1, hc_w2, hmono1, hmono2⟩ :=
      evenDeg24_nontwin_pivot_extend_V hu4 huv1 huv2 h12 honly1 honly2 hw1u hv1w1 hw2u hv2w2 hw12 hw1v2 hw2v1
        cstar hcstar
    refine finish_with_ext c hc hagree hc_w1 hc_w2 fun ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩ => ?_
    have hm1 := hmono1 a1 ⟨(Sym2.eq_swap ▸ ha1 u huv1.symm), ha1 w1 hv1w1⟩
    have hm2 := hmono2 a2 ⟨(Sym2.eq_swap ▸ ha2 u huv2.symm), ha2 w2 hv2w2⟩
    rcases hm1 with ⟨h, _⟩ | ⟨_, _, hd1⟩
    · exact hc12_ne h
    · rcases hm2 with ⟨h, _⟩ | ⟨_, _, hd2⟩
      · exact hc12_ne h
      · have hopp : opp2 c2 = opp2 (opp2 c1) :=
          congrArg opp2 (fin2_ne_iff_eq_opp2.mp hc12_ne.symm)
        change (colorClassV G12 c12 (opp2 c1)).degree u12 = 2 at hd1
        change (colorClassV G12 c12 (opp2 c2)).degree u12 = 2 at hd2
        rw [hopp] at hd2
        have hsum := colorClassV_degree_add G12 c12 u12 (opp2 c1)
        omega
  · push Not at hc12_ne
    let a := c1
    let b := opp2 c1
    have hc2a : c2 = a := hc12_ne.symm
    have hab : a ≠ b := (opp2_ne a).symm
    have hnone_mono : IsMonoAt Hstar cstar none := ⟨a, fun y hy => by
      cases y with
      | none => exact False.elim (starGraph_none_none G12 w1_12 w2_12 hy)
      | some z =>
        rcases (starGraph_none_some G12 w1_12 w2_12 z).mp hy with rfl | rfl
        · rfl
        · exact hc2a⟩
    have hm_u_none : mateH (some u12) = some none := by
      dsimp only [mateH, addMatchPair_p23]; exact if_pos rfl
    have hu_nmono_H : ¬ IsMonoAt Hstar cstar (some u12) := fun h =>
      hnbmH (some u12) none hm_u_none ⟨h, hnone_mono⟩
    have hu_nmono_12 : ¬ IsMonoAt G12 c12 u12 := fun ⟨col, hcol⟩ => by
      apply hu_nmono_H
      refine ⟨col, fun y hy => ?_⟩
      cases y with
      | none =>
        rcases (starGraph_some_none G12 w1_12 w2_12 u12).mp hy with h | h
        · exact False.elim (hw1u (congrArg (fun t : V12 => t.1.1) h).symm)
        · exact False.elim (hw2u (congrArg (fun t : V12 => t.1.1) h).symm)
      | some z => exact hcol z hy
    have hdeg_le1_col : ∀ col : Fin 2, (colorClassV G12 c12 col).degree u12 ≤ 1 := fun col => by
      by_contra hgt
      have hle2 := ((isLinearColoringV_iff_degree G12 c12).mp hc12 col).2 u12
      have heq2 : (colorClassV G12 c12 col).degree u12 = 2 := le_antisymm hle2 (by omega)
      have hs := colorClassV_degree_add G12 c12 u12 col
      have hzero : (colorClassV G12 c12 (opp2 col)).degree u12 = 0 := by omega
      refine hu_nmono_12 ⟨col, fun z hz => ?_⟩
      by_contra hne
      have hopp : c12 s(u12, z) = opp2 col := fin2_ne_iff_eq_opp2.mp hne
      have hm : z ∈ (colorClassV G12 c12 (opp2 col)).neighborFinset u12 :=
        (mem_neighborFinset _ u12 z).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hz, hopp⟩)
      have hpos : 0 < (colorClassV G12 c12 (opp2 col)).degree u12 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨z, hm⟩
      omega
    have hu_a1 : (colorClassV G12 c12 a).degree u12 = 1 := by
      have hs := colorClassV_degree_add G12 c12 u12 a
      have ha_le := hdeg_le1_col a
      have hb_le := hdeg_le1_col b
      rw [hdeg_u12] at hs
      change (colorClassV G12 c12 a).degree u12 + (colorClassV G12 c12 b).degree u12 = 2 at hs
      omega
    have hu_b1 : (colorClassV G12 c12 b).degree u12 = 1 := by
      have hs := colorClassV_degree_add G12 c12 u12 a
      rw [hdeg_u12] at hs
      change (colorClassV G12 c12 a).degree u12 + (colorClassV G12 c12 b).degree u12 = 2 at hs
      omega
    have hw2_a_le : (colorClassV G12 c12 a).degree w2_12 ≤ 1 := hc2a ▸ hw2_le
    have hnr_w12 : ¬ (colorClassV G12 c12 a).Reachable w1_12 w2_12 :=
      not_reachable_of_starGraph_acyclic G12 hw12_12 cstar c12 (fun _ => rfl) a
        (hstar_deg a).1 rfl hc2a
    have hG1_only1 : ∀ z : V1, G1.Adj v1_1 z → z = u1 ∨ z = w1_1 := fun z hz => by
      rcases honly1 z.1 hz with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
    have hG1_vu : G1.Adj v1_1 u1 := huv1.symm
    have hG1_vw : G1.Adj v1_1 w1_1 := hv1w1
    have hu1_v1 : u1 ≠ v1_1 := fun h => huv1.ne (congrArg Subtype.val h)
    have hw1_v1 : w1_1 ≠ v1_1 := fun h => hv1w1.ne (congrArg Subtype.val h).symm
    have hw2_v1 : w2_1 ≠ v1_1 := fun h => hw2v1 (congrArg Subtype.val h)
    have hnw2_v1 : ¬ G1.Adj v1_1 w2_1 := fun hadj =>
      (hG1_only1 w2_1 hadj).elim (fun h => hw2u (congrArg Subtype.val h)) (fun h => hw12 (congrArg Subtype.val h).symm)
    let buildExt := fun (col1 : V1 → Fin 2) (col2 : V → Fin 2) =>
      extendColoring v2 (extendColoring v1_1 c12 col1) col2
    have hbuild_agree : ∀ col1 col2 (x y : V12),
        buildExt col1 col2 s(x.1.1, y.1.1) = c12 s(x, y) := by
      intro col1 col2 x y
      dsimp only [buildExt]
      rw [extendColoring_ne v2 x.1.1 y.1.1 _ col2 x.1.2 y.1.2]
      exact extendColoring_ne v1_1 x.1 y.1 c12 col1 x.2 y.2
    have hbuild_v1 : ∀ col1 col2 (z : V1) (_ : z ≠ v1_1),
        buildExt col1 col2 s(v1, z.1) = col1 z := fun col1 col2 z _ => by
      dsimp only [buildExt]
      rw [extendColoring_ne v2 v1 z.1 _ col2 h12 z.2]
      exact extendColoring_self_left v1_1 z c12 col1
    have hbuild_v2 : ∀ col1 col2 (z : V) (_ : z ≠ v2),
        buildExt col1 col2 s(v2, z) = col2 z := fun col1 col2 z _ => by
      dsimp only [buildExt]
      exact extendColoring_self_left v2 z _ col2
    by_cases hr2 : (colorClassV G12 c12 a).Reachable u12 w2_12
    · have hnr_u1 : ¬ (colorClassV G12 c12 a).Reachable u12 w1_12 := fun h => hnr_w12 (h.symm.trans hr2)
      let col1 : V1 → Fin 2 := fun _ => a
      let col2 : V → Fin 2 := fun z => if z = u then b else a
      let c := buildExt col1 col2
      have hc1 : IsLinearColoringV G1 (extendColoring v1_1 c12 col1) :=
        isLinearColoringV_extend_deg2_same G1 (fun h => hw1u (congrArg Subtype.val h).symm)
          hG1_vu hG1_vw hG1_only1 c12 hc12 a hu_a1.le hw1_le hnr_u1
      have hu1_a_eq : (colorClassV G1 (extendColoring v1_1 c12 col1) a).degree u1 = 2 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hu1_v1
        change (colorClassV G1 _ a).degree u1 =
          (colorClassV G12 c12 a).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = a then 1 else 0) at heq
        rw [if_pos ⟨hG1_vu, rfl⟩, hu_a1] at heq; exact heq
      have hG1_u1 : G1.degree u1 = 3 := by
        have hd := degree_induce_ne_add_one G huv2.symm
        change G1.degree u1 + 1 = G.degree u at hd; omega
      have hu1_b_le : (colorClassV G1 (extendColoring v1_1 c12 col1) b).degree u1 ≤ 1 := by
        have hs := colorClassV_degree_add G1 (extendColoring v1_1 c12 col1) u1 a
        rw [hG1_u1] at hs
        change (colorClassV G1 (extendColoring v1_1 c12 col1) a).degree u1 +
          (colorClassV G1 (extendColoring v1_1 c12 col1) b).degree u1 = 3 at hs
        omega
      have hw2_1_le : (colorClassV G1 (extendColoring v1_1 c12 col1) a).degree w2_1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hw2_v1
        change (colorClassV G1 _ a).degree w2_1 =
          (colorClassV G12 c12 a).degree w2_12 + (if G1.Adj v1_1 w2_1 ∧ col1 w2_1 = a then 1 else 0) at heq
        rw [if_neg (fun h => hnw2_v1 h.1), Nat.add_zero] at heq; rw [heq]; exact hw2_a_le
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_diff G hw2u.symm huv2.symm hv2w2 honly2
          (extendColoring v1_1 c12 col1) hc1 b a hab.symm hu1_b_le hw2_1_le
      have hc_w1 : c s(v1, w1) = c1 := hbuild_v1 col1 col2 w1_1 hw1_v1
      have hc_w2 : c s(v2, w2) = c2 := by
        rw [hc2a]; refine (hbuild_v2 col1 col2 w2 hv2w2.ne.symm).trans (if_neg hw2u)
      have hv2_bi : ¬ IsMonoAt G c v2 := not_isMonoAt_of_bichrom_p23 ⟨u, w2, huv2.symm, hv2w2, by
        dsimp only [c]
        rw [hbuild_v2 col1 col2 u huv2.ne, hbuild_v2 col1 col2 w2 hv2w2.ne.symm]
        simp [col2, hw2u, hab.symm]⟩
      exact finish_with_ext c hc (hbuild_agree col1 col2) hc_w1 hc_w2 fun ⟨_, h2⟩ => hv2_bi h2
    · let col1 : V1 → Fin 2 := fun z => if z = u1 then b else a
      let col2 : V → Fin 2 := fun _ => a
      let c := buildExt col1 col2
      have hc1 : IsLinearColoringV G1 (extendColoring v1_1 c12 col1) :=
        isLinearColoringV_extend_deg2_diff G1 (fun h => hw1u (congrArg Subtype.val h).symm)
          hG1_vu hG1_vw hG1_only1 c12 hc12 b a hab.symm hu_b1.le hw1_le
      have hnr_G1 : ¬ (colorClassV G1 (extendColoring v1_1 c12 col1) a).Reachable u1 w2_1 := by
        refine not_reachable_of_deg_le_one_subtype_p23 (H2 := colorClassV G12 c12 a)
          hu1_v1 hw2_v1 ?_ ?_ hr2
        · intro x y hx hy
          rw [colorClassV_adj] at hx hy
          rcases hG1_only1 x hx.1 with rfl | rfl
          · exfalso
            have hcol := (extendColoring_self_left v1_1 u1 c12 col1).symm.trans hx.2
            simp [col1] at hcol; exact hab.symm hcol
          · rcases hG1_only1 y hy.1 with rfl | rfl
            · exfalso
              have hcol := (extendColoring_self_left v1_1 u1 c12 col1).symm.trans hy.2
              simp [col1] at hcol; exact hab.symm hcol
            · rfl
        · intro x y hx hy hxy
          rw [colorClassV_adj] at hxy ⊢
          exact ⟨hxy.1, (extendColoring_ne v1_1 x y c12 col1 hx hy).symm.trans hxy.2⟩
      have hu1_a_le : (colorClassV G1 (extendColoring v1_1 c12 col1) a).degree u1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hu1_v1
        change (colorClassV G1 _ a).degree u1 =
          (colorClassV G12 c12 a).degree u12 + (if G1.Adj v1_1 u1 ∧ col1 u1 = a then 1 else 0) at heq
        have hcf : ¬ (G1.Adj v1_1 u1 ∧ col1 u1 = a) := fun ⟨_, h⟩ => by simp [col1, hab.symm] at h
        rw [if_neg hcf, Nat.add_zero] at heq; rw [heq]; exact hu_a1.le
      have hw2_1_le : (colorClassV G1 (extendColoring v1_1 c12 col1) a).degree w2_1 ≤ 1 := by
        have heq := degree_colorClassV_extendColoring_ne G1 v1_1 c12 col1 a hw2_v1
        change (colorClassV G1 _ a).degree w2_1 =
          (colorClassV G12 c12 a).degree w2_12 + (if G1.Adj v1_1 w2_1 ∧ col1 w2_1 = a then 1 else 0) at heq
        rw [if_neg (fun h => hnw2_v1 h.1), Nat.add_zero] at heq; rw [heq]; exact hw2_a_le
      have hc : IsLinearColoringV G c :=
        isLinearColoringV_extend_deg2_same G hw2u.symm huv2.symm hv2w2 honly2
          (extendColoring v1_1 c12 col1) hc1 a hu1_a_le hw2_1_le hnr_G1
      have hc_w1 : c s(v1, w1) = c1 :=
        (hbuild_v1 col1 col2 w1_1 hw1_v1).trans (if_neg (fun h => hw1u (congrArg Subtype.val h)))
      have hc_w2 : c s(v2, w2) = c2 := by
        rw [hc2a]; exact hbuild_v2 col1 col2 w2 hv2w2.ne.symm
      have hv1_bi : ¬ IsMonoAt G c v1 := not_isMonoAt_of_bichrom_p23 ⟨u, w1, huv1.symm, hv1w1, by
        dsimp only [c]
        rw [hbuild_v1 col1 col2 u1 hu1_v1, hbuild_v1 col1 col2 w1_1 hw1_v1]
        have hw1u1 : w1_1 ≠ u1 := fun h => hw1u (congrArg Subtype.val h)
        simp [col1, hw1u1, hab.symm]⟩
      exact finish_with_ext c hc (hbuild_agree col1 col2) hc_w1 hc_w2 fun ⟨h1, _⟩ => hv1_bi h1

end InductiveClosuresMatchingNBM

section PriorityMasterReduction

/-- Single remaining inductive gap for `EvenDeg24MatchingNBMProp`: Non-Twin pivot `(u, v1, v2, w1, w2)`
with an external mate `mate v1 = some z1` (`z1 ≠ v2`) inside a `V_2`-independent, Twin-`C_4`-free graph
where every degree-4 vertex has at least one degree-4 neighbor (`deg_R(v) ≥ 1`). -/
def NonTwinExtMatchingStepProp : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    IsDegenerate G 2 → IsEvenDeg24 G →
    (∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      m < n → IsDegenerate H 2 → IsEvenDeg24 H →
      ∀ (mateH : Fin m → Option (Fin m)),
        IsV2Matching H mateH → ∃ cH : Sym2 (Fin m) → Fin 2, SatisfiesMatchingNBM H mateH cH) →
    (∀ a b : Fin n, G.degree a = 2 → G.degree b = 2 → ¬ G.Adj a b) →
    (∀ a b x1 x2 : Fin n, a ≠ b → x1 ≠ x2 →
      G.degree a = 4 → G.degree b = 4 → G.degree x1 = 2 → G.degree x2 = 2 →
      G.Adj a x1 → G.Adj a x2 → G.Adj b x1 → G.Adj b x2 → False) →
    (∀ a : Fin n, G.degree a = 4 → ∃ b : Fin n, G.Adj a b ∧ G.degree b = 4) →
    ∀ (u v1 v2 w1 w2 z1 : Fin n),
      G.degree u = 4 → G.degree v1 = 2 → G.degree v2 = 2 →
      G.Adj u v1 → G.Adj u v2 → v1 ≠ v2 → ¬ G.Adj v1 v2 →
      w1 ≠ u → G.Adj v1 w1 → (∀ z, G.Adj v1 z → z = u ∨ z = w1) →
      w2 ≠ u → G.Adj v2 w2 → (∀ z, G.Adj v2 z → z = u ∨ z = w2) →
      w1 ≠ w2 →
      ∀ (mate : Fin n → Option (Fin n)), IsV2Matching G mate →
        z1 ≠ v2 → mate v1 = some z1 →
        ∃ c : Sym2 (Fin n) → Fin 2, SatisfiesMatchingNBM G mate c

theorem evenDeg24_matchingNBM_of_nontwin_ext_step_core
    (hNT : NonTwinExtMatchingStepProp) :
    EvenDeg24MatchingNBMProp := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ hdeg heven mate hmate
    classical
    have ih_U : ∀ {U : Type} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj],
        Fintype.card U < n → IsDegenerateV H 2 → IsEvenDeg24 H →
        ∀ (mateU : U → Option U), IsV2Matching H mateU →
        ∃ cU : Sym2 U → Fin 2, SatisfiesMatchingNBM H mateU cU := by
      intro U _ _ H _ hlt hdegH hevenH mateU hmateU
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
          refine ⟨fun h => hinfo.1 (e.symm_apply_eq.mpr h), ?_, ?_, ?_⟩
          · rw [← e.apply_symm_apply i, ← degree_map_equiv_p19 e H Hm hadj (e.symm i)]; exact hinfo.2.1
          · rw [← degree_map_equiv_p19 e H Hm hadj w]; exact hinfo.2.2.1
          · dsimp only [mateM]; rw [e.symm_apply_apply, hinfo.2.2.2]; simp
      obtain ⟨cm, hcm, hnbmm⟩ := ih m hlt Hm hdegHm hevenHm mateM hmateM
      refine ⟨fun s => cm (Sym2.map e s), isLinearColoringV_map_equiv_p19 e H Hm hadj cm hcm,
        fun a b hab ⟨⟨ca, hca⟩, ⟨cb, hcb⟩⟩ => ?_⟩
      have hme : mateM (e a) = some (e b) := by
        dsimp only [mateM]; rw [e.symm_apply_apply, hab]; simp
      refine hnbmm (e a) (e b) hme ⟨⟨ca, fun y hy => ?_⟩, ⟨cb, fun y hy => ?_⟩⟩
      · rw [← e.apply_symm_apply y]
        have hHa : H.Adj a (e.symm y) := (hadj a (e.symm y)).mp (by simpa using hy)
        simpa using hca (e.symm y) hHa
      · rw [← e.apply_symm_apply y]
        have hHb : H.Adj b (e.symm y) := (hadj b (e.symm y)).mp (by simpa using hy)
        simpa using hcb (e.symm y) hHb
    by_cases hv4 : ∃ v : Fin n, G.degree v = 4
    · by_cases h_adj_v2 : ∃ v1 v2 : Fin n, G.degree v1 = 2 ∧ G.degree v2 = 2 ∧ G.Adj v1 v2
      · obtain ⟨v1, v2, hv1, hv2, hv12⟩ := h_adj_v2
        exact matchingNBM_adj_v2_extend hdeg heven
          (fun H _ hlt => ih_U H (by simpa using hlt))
          hv1 hv2 hv12 mate hmate
      · have hV2_ind : ∀ a b : Fin n, G.degree a = 2 → G.degree b = 2 → ¬ G.Adj a b := fun a b ha hb hadj =>
          h_adj_v2 ⟨a, b, ha, hb, hadj⟩
        by_cases h_twin : ∃ u w v1 v2 : Fin n, u ≠ w ∧ v1 ≠ v2 ∧
            G.degree u = 4 ∧ G.degree w = 4 ∧ G.degree v1 = 2 ∧ G.degree v2 = 2 ∧
            G.Adj u v1 ∧ G.Adj u v2 ∧ G.Adj w v1 ∧ G.Adj w v2
        · obtain ⟨u, w, v1, v2, huw, h12, hu4, hw4, hv1, hv2, huv1, huv2, hwv1, hwv2⟩ := h_twin
          exact matchingNBM_twinC4_extend hdeg heven
            (fun H _ hlt => ih_U H (by simpa using hlt))
            hu4 hw4 hv1 hv2 huv1 hwv1 huv2 hwv2 h12 huw mate hmate
        · have hNoTwin : ∀ a b x1 x2 : Fin n, a ≠ b → x1 ≠ x2 →
              G.degree a = 4 → G.degree b = 4 → G.degree x1 = 2 → G.degree x2 = 2 →
              G.Adj a x1 → G.Adj a x2 → G.Adj b x1 → G.Adj b x2 → False := fun a b x1 x2 hab h12 ha hb h1 h2 ha1 ha2 hb1 hb2 =>
            h_twin ⟨a, b, x1, x2, hab, h12, ha, hb, h1, h2, ha1, ha2, hb1, hb2⟩
          by_cases h_degR0 : ∃ u : Fin n, G.degree u = 4 ∧ ∀ y : Fin n, G.Adj u y → G.degree y = 2
          · obtain ⟨u, hu4, hu_all2⟩ := h_degR0
            have hc4 : Fintype.card (G.neighborFinset u) = 4 := by
              rw [Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree, hu4]
            let eN : Fin 4 ≃ G.neighborFinset u := (Fintype.equivFinOfCardEq hc4).symm
            let v : Fin 4 → Fin n := fun i => (eN i).1
            have hv_inj : Function.Injective v := fun i j hij =>
              eN.injective (Subtype.ext hij)
            have huv : ∀ i : Fin 4, G.Adj u (v i) := fun i =>
              (mem_neighborFinset G u (v i)).mp (eN i).2
            have hv_deg : ∀ i : Fin 4, G.degree (v i) = 2 := fun i => hu_all2 (v i) (huv i)
            have hw_data : ∀ i : Fin 4, ∃ w0 : Fin n, w0 ≠ u ∧ G.Adj (v i) w0 ∧
                ∀ z : Fin n, G.Adj (v i) z → z = u ∨ z = w0 := fun i => by
              obtain ⟨a, b, hab, ha, hb, ho⟩ := exists_pair_of_degree_eq_two G (hv_deg i)
              rcases (ho u).mp (huv i).symm with rfl | rfl
              · exact ⟨b, hab.symm, hb, fun z hz => (ho z).mp hz⟩
              · exact ⟨a, hab, ha, fun z hz => ((ho z).mp hz).symm⟩
            let w : Fin 4 → Fin n := fun i => (hw_data i).choose
            have hw_spec : ∀ i : Fin 4, w i ≠ u ∧ G.Adj (v i) (w i) ∧
                ∀ z : Fin n, G.Adj (v i) z → z = u ∨ z = w i := fun i => (hw_data i).choose_spec
            have hw_ne_u : ∀ i : Fin 4, w i ≠ u := fun i => (hw_spec i).1
            have hvw : ∀ i : Fin 4, G.Adj (v i) (w i) := fun i => (hw_spec i).2.1
            have honly : ∀ i : Fin 4, ∀ z : Fin n, G.Adj (v i) z → z = u ∨ z = w i := fun i => (hw_spec i).2.2
            have hw_ne_v : ∀ i j : Fin 4, w i ≠ v j := fun i j heq =>
              hV2_ind (v i) (v j) (hv_deg i) (hv_deg j) (heq ▸ hvw i)
            have hw_inj : Function.Injective w := fun i j hij => by
              by_contra hne
              rcases heven (w i) with hw2 | hw4
              · exact hV2_ind (v i) (w i) (hv_deg i) hw2 (hvw i)
              · exact hNoTwin u (w i) (v i) (v j) (hw_ne_u i).symm (fun h => hne (hv_inj h))
                  hu4 hw4 (hv_deg i) (hv_deg j) (huv i) (huv j) (hvw i).symm (hij ▸ (hvw j).symm)
            exact matchingNBM_degR0_extend hdeg heven
              (fun H _ hlt => ih_U H (by simpa using hlt))
              hu4 hv_inj hv_deg huv hw_ne_u hvw honly hw_inj hw_ne_v mate hmate
          · have hDegR1 : ∀ a : Fin n, G.degree a = 4 → ∃ b : Fin n, G.Adj a b ∧ G.degree b = 4 := by
              intro a ha
              by_contra hnone
              apply h_degR0
              refine ⟨a, ha, fun y hy => (heven y).resolve_right fun hy4 => hnone ⟨y, hy, hy4⟩⟩
            obtain ⟨u, v1, v2, hu4, hv1, hv2, huv1, huv2, h12⟩ :=
              exists_deg4_two_deg2_nbrs G hdeg heven hv4
            have h_ex1 : ∃ w1 : Fin n, w1 ≠ u ∧ G.Adj v1 w1 ∧ ∀ z, G.Adj v1 z → z = u ∨ z = w1 := by
              obtain ⟨a, b, hab, ha, hb, ho⟩ := exists_pair_of_degree_eq_two G hv1
              rcases (ho u).mp huv1.symm with rfl | rfl
              · exact ⟨b, hab.symm, hb, fun z hz => (ho z).mp hz⟩
              · exact ⟨a, hab, ha, fun z hz => ((ho z).mp hz).symm⟩
            obtain ⟨w1, hw1u, hv1w1, honly1⟩ := h_ex1
            have h_ex2 : ∃ w2 : Fin n, w2 ≠ u ∧ G.Adj v2 w2 ∧ ∀ z, G.Adj v2 z → z = u ∨ z = w2 := by
              obtain ⟨a, b, hab, ha, hb, ho⟩ := exists_pair_of_degree_eq_two G hv2
              rcases (ho u).mp huv2.symm with rfl | rfl
              · exact ⟨b, hab.symm, hb, fun z hz => (ho z).mp hz⟩
              · exact ⟨a, hab, ha, fun z hz => ((ho z).mp hz).symm⟩
            obtain ⟨w2, hw2u, hv2w2, honly2⟩ := h_ex2
            have hn12 : ¬ G.Adj v1 v2 := hV2_ind v1 v2 hv1 hv2
            have hw12 : w1 ≠ w2 := fun h => by
              subst h
              rcases heven w1 with hw2 | hw4
              · exact hV2_ind v1 w1 hv1 hw2 hv1w1
              · exact hNoTwin u w1 v1 v2 hw1u.symm h12 hu4 hw4 hv1 hv2 huv1 huv2 hv1w1.symm hv2w2.symm
            by_cases hm1 : ∃ z1 : Fin n, z1 ≠ v2 ∧ mate v1 = some z1
            · obtain ⟨z1, hz1, hmv1⟩ := hm1
              exact hNT n G hdeg heven
                (fun m H _ hlt hdegH hevenH mH hmH => ih m hlt H hdegH hevenH mH hmH)
                hV2_ind hNoTwin hDegR1 u v1 v2 w1 w2 z1 hu4 hv1 hv2 huv1 huv2 h12 hn12
                hw1u hv1w1 honly1 hw2u hv2w2 honly2 hw12 mate hmate hz1 hmv1
            · by_cases hm2 : ∃ z2 : Fin n, z2 ≠ v1 ∧ mate v2 = some z2
              · obtain ⟨z2, hz2, hmv2⟩ := hm2
                exact hNT n G hdeg heven
                  (fun m H _ hlt hdegH hevenH mH hmH => ih m hlt H hdegH hevenH mH hmH)
                  hV2_ind hNoTwin hDegR1 u v2 v1 w2 w1 z2 hu4 hv2 hv1 huv2 huv1 h12.symm (fun h => hn12 h.symm)
                  hw2u hv2w2 honly2 hw1u hv1w1 honly1 hw12.symm mate hmate hz2 hmv2
              · have hno1 : ∀ z : Fin n, mate v1 = some z → z = v2 := fun z h => by
                  by_contra hne; exact hm1 ⟨z, hne, h⟩
                have hno2 : ∀ z : Fin n, mate v2 = some z → z = v1 := fun z h => by
                  by_contra hne; exact hm2 ⟨z, hne, h⟩
                exact matchingNBM_nontwin_no_ext_extend hdeg heven
                  (fun H _ hlt => ih_U H (by simpa using hlt))
                  hu4 hv1 hv2 huv1 huv2 h12 hn12 hw1u hv1w1 honly1 hw2u hv2w2 honly2 hw12
                  mate hmate hno1 hno2
    · push Not at hv4
      have hall2 : ∀ v : Fin n, G.degree v = 2 := fun v => (heven v).resolve_right (hv4 v)
      exact matchingNBM_of_all_deg2 G hall2 mate hmate

theorem main_of_matchingNBM_nontwin_ext_step_core
    (hNT : NonTwinExtMatchingStepProp) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_evenDeg24_matchingNBM_core (evenDeg24_matchingNBM_of_nontwin_ext_step_core hNT)

end PriorityMasterReduction

end Arxiv200706066Even24MatchingNBMCore

