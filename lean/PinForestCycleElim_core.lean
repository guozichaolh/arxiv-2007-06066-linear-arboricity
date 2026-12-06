import MinimalCounterexample_core
import BipartiteTwoDegenerate_core
import ZeroBadTwoDegenerate_core
import PinForestTwoDegenerate_core
import MinimalCounterexampleTwinC4_core

/-!
# Pin-Forest Escape / Trigger-Leaf Acyclicity & Minimal-Counterexample G12 Obstructions

Formalizes in Lean 4:
1. Sub-2-regular cycle component closure (`cycle_reachable_mem_support_of_deg_le_two`).
2. `pin_not_maxRank_of_escape` & `pin_not_maxRank_of_trigger_min_fwd` (Trigger-Leaf Theorem):
   a pinned vertex `x` whose common back-color `a` reaches a color-`a` vertex of degree `< 2`
   or strictly higher rank cannot be the max-rank vertex of any monochromatic cycle; in
   particular, choosing `x = min_rank(fwd(x1))` at a trigger `x1` unconditionally escapes
   via the second forward neighbor `x2` of `x1`.
3. `PinForestEscape` & `hasTwoLF_of_pin_forest_escape`: global reduction of `HasTwoLF G`
   to `PinForestEscape G`.
4. `exists_two_deg_rank_top_deg2`, `bipartite_deg2_bichrom_V`, `zero_bad_back2_bichrom_V`,
   and the unconditional minimal-counterexample `G12` obstructions:
   - `min_ce_G12_not_bipartite`
   - `min_ce_G12_no_NoBadComp_top`
   - `min_ce_G12_acyclic_pinForest_both_in_M`
-/

namespace Arxiv200706066PinElimCore

open SimpleGraph Finset Arxiv200706066Core Arxiv200706066BipCore
  Arxiv200706066ZeroBadCore Arxiv200706066PinForestCore Arxiv200706066TwinC4Core

section EscapeAndTriggerLeaf

lemma cycle_mem_two_nbrs {V : Type} {H : SimpleGraph V} {u : V}
    {p : H.Walk u u} (hp : p.IsCycle) {x : V} (hx : x ∈ p.support) :
    ∃ y1 y2 : V, y1 ≠ y2 ∧ H.Adj x y1 ∧ H.Adj x y2 ∧ y1 ∈ p.support ∧ y2 ∈ p.support := by
  by_cases hxu : x = u
  · subst hxu
    exact cycle_start_two_nbrs hp
  · exact exists_two_nbrs_interior_trail p hp.isTrail hx hxu hxu

lemma cycle_adj_mem_support_of_deg_le_two {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hdeg2 : ∀ w : V, H.degree w ≤ 2)
    {u : V} {p : H.Walk u u} (hp : p.IsCycle) {x : V} (hx : x ∈ p.support) :
    H.degree x = 2 ∧ ∀ b : V, H.Adj x b → b ∈ p.support := by
  obtain ⟨y1, y2, hne, ha1, ha2, hy1, hy2⟩ := cycle_mem_two_nbrs hp hx
  have hsub : ({y1, y2} : Finset V) ⊆ H.neighborFinset x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> rw [SimpleGraph.mem_neighborFinset] <;> assumption
  have hpair : ({y1, y2} : Finset V).card = 2 := Finset.card_pair hne
  have hle : (H.neighborFinset x).card ≤ 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact hdeg2 x
  have heq : ({y1, y2} : Finset V) = H.neighborFinset x :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨?_, fun b hb => ?_⟩
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← heq, hpair]
  · have hmem : b ∈ ({y1, y2} : Finset V) := by
      rw [heq, SimpleGraph.mem_neighborFinset]
      exact hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl <;> assumption

private lemma cycle_walk_mem_support_of_deg_le_two {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hdeg2 : ∀ w : V, H.degree w ≤ 2)
    {u : V} {p : H.Walk u u} (hp : p.IsCycle) :
    ∀ {x z : V} (_q : H.Walk x z), x ∈ p.support → z ∈ p.support := by
  intro x z q
  induction q with
  | nil => exact fun hx => hx
  | @cons a b c hab _ ih =>
    intro ha
    exact ih ((cycle_adj_mem_support_of_deg_le_two hdeg2 hp ha).2 b hab)

lemma cycle_reachable_mem_support_of_deg_le_two {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hdeg2 : ∀ w : V, H.degree w ≤ 2)
    {u : V} {p : H.Walk u u} (hp : p.IsCycle) {x z : V}
    (hx : x ∈ p.support) (hreach : H.Reachable x z) :
    z ∈ p.support ∧ H.degree z = 2 := by
  rcases hreach with ⟨q⟩
  have hz : z ∈ p.support := cycle_walk_mem_support_of_deg_le_two hdeg2 hp q hx
  exact ⟨hz, (cycle_adj_mem_support_of_deg_le_two hdeg2 hp hz).1⟩

theorem pin_not_maxRank_of_escape {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (hinj : Function.Injective rank) (c : Sym2 V → Fin 2)
    (hdeg2 : ∀ i : Fin 2, ∀ w : V, (colorClassV G c i).degree w ≤ 2)
    (x : V) (a : Fin 2)
    (hback_col : ∀ y ∈ backNbrs G rank x, c s(x, y) = a)
    (hesc : ∃ z : V, (colorClassV G c a).Reachable x z ∧
      ((colorClassV G c a).degree z < 2 ∨ rank x < rank z)) :
    ∀ (i : Fin 2) (u : V) (p : (colorClassV G c i).Walk u u), p.IsCycle →
      ¬ (x ∈ p.support ∧ ∀ y ∈ p.support, rank y ≤ rank x) := by
  intro i u p hp ⟨hx_supp, hxmax⟩
  obtain ⟨y1, _, _, ha1, _, hy1, _⟩ := cycle_mem_two_nbrs hp hx_supp
  rw [colorClassV_adj] at ha1
  have hle : rank y1 ≤ rank x := hxmax y1 hy1
  have hne : rank y1 ≠ rank x := fun h => ha1.1.ne' (hinj h)
  have hy1_back : y1 ∈ backNbrs G rank x := (mem_backNbrs G rank x y1).mpr ⟨ha1.1, by omega⟩
  have hia : i = a := ha1.2.symm.trans (hback_col y1 hy1_back)
  subst hia
  rcases hesc with ⟨z, hreach, hcond⟩
  obtain ⟨hz_supp, hz_deg⟩ := cycle_reachable_mem_support_of_deg_le_two (hdeg2 i) hp hx_supp hreach
  rcases hcond with hlt | hrlt
  · omega
  · have hle_z : rank z ≤ rank x := hxmax z hz_supp
    omega

theorem pin_not_maxRank_of_trigger_min_fwd {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (hinj : Function.Injective rank) (c : Sym2 V → Fin 2)
    (hdeg2 : ∀ i : Fin 2, ∀ w : V, (colorClassV G c i).degree w ≤ 2)
    {x1 x : V} {a : Fin 2}
    (hx1_deg4 : G.degree x1 = 4)
    (hx1_back2 : (backNbrs G rank x1).card = 2)
    (hx1_back_col : ∀ y ∈ backNbrs G rank x1, c s(x1, y) = 1 - a)
    (hadj_x1x : G.Adj x1 x) (hrank_lt : rank x1 < rank x)
    (hx_back_col : ∀ y ∈ backNbrs G rank x, c s(x, y) = a)
    (hmin_fwd : ∀ z : V, G.Adj x1 z → rank x1 < rank z → z ≠ x → rank x < rank z) :
    ∀ (i : Fin 2) (u : V) (p : (colorClassV G c i).Walk u u), p.IsCycle →
      ¬ (x ∈ p.support ∧ ∀ y ∈ p.support, rank y ≤ rank x) := by
  let fwdSet : Finset V := (G.neighborFinset x1).filter (fun z => rank x1 < rank z)
  have hback_sub : backNbrs G rank x1 ⊆ G.neighborFinset x1 := by
    intro y hy
    rw [mem_backNbrs] at hy
    exact (SimpleGraph.mem_neighborFinset G x1 y).mpr hy.1
  have hdisj : Disjoint (backNbrs G rank x1) fwdSet := by
    rw [Finset.disjoint_left]
    intro y hyb hyf
    rw [mem_backNbrs] at hyb
    simp only [fwdSet, Finset.mem_filter] at hyf
    omega
  have hunion : backNbrs G rank x1 ∪ fwdSet = G.neighborFinset x1 := by
    ext z
    simp only [Finset.mem_union, mem_backNbrs, fwdSet, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : rank z ≠ rank x1 := fun hr => h.ne' (hinj hr)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hcard_union : (backNbrs G rank x1).card + fwdSet.card = G.degree x1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, SimpleGraph.card_neighborFinset_eq_degree]
  have hfwd_card : fwdSet.card = 2 := by omega
  have hx_fwd : x ∈ fwdSet := by
    simp only [fwdSet, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨hadj_x1x, hrank_lt⟩
  obtain ⟨y1, hy1, y2, hy2, hne_y⟩ := Finset.one_lt_card.mp (by omega : 1 < fwdSet.card)
  obtain ⟨x2, hx2_fwd, hx2_ne⟩ : ∃ x2 ∈ fwdSet, x2 ≠ x := by
    by_cases h1 : y1 = x
    · subst h1; exact ⟨y2, hy2, hne_y.symm⟩
    · exact ⟨y1, hy1, h1⟩
  have hx2_mem := hx2_fwd
  simp only [fwdSet, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx2_mem
  have hrank_x_x2 : rank x < rank x2 := hmin_fwd x2 hx2_mem.1 hx2_mem.2 hx2_ne
  have hback_eq_opp : backNbrs G rank x1 = (colorClassV G c (1 - a)).neighborFinset x1 := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rw [mem_backNbrs] at hy
      rw [SimpleGraph.mem_neighborFinset, colorClassV_adj]
      exact ⟨hy.1, hx1_back_col y ((mem_backNbrs G rank x1 y).mpr hy)⟩
    · have hle := hdeg2 (1 - a) x1
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hle
      omega
  have hcol_fwd : ∀ z ∈ fwdSet, c s(x1, z) = a := by
    intro z hz
    have hz_adj : G.Adj x1 z := by
      simp only [fwdSet, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz
      exact hz.1
    have hz_not_back : z ∉ backNbrs G rank x1 := by
      intro hmem
      rw [mem_backNbrs] at hmem
      simp only [fwdSet, Finset.mem_filter] at hz
      omega
    rw [hback_eq_opp, SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz_not_back
    have hne_opp : c s(x1, z) ≠ 1 - a := fun hEq => hz_not_back ⟨hz_adj, hEq⟩
    have hc_lt : (c s(x1, z)).val < 2 := (c s(x1, z)).isLt
    fin_cases a <;> omega
  have hadj_a1 : (colorClassV G c a).Adj x x1 := by
    rw [colorClassV_adj, Sym2.eq_swap]
    exact ⟨hadj_x1x.symm, hcol_fwd x hx_fwd⟩
  have hadj_a2 : (colorClassV G c a).Adj x1 x2 := by
    rw [colorClassV_adj]
    exact ⟨hx2_mem.1, hcol_fwd x2 hx2_fwd⟩
  have hreach : (colorClassV G c a).Reachable x x2 :=
    ⟨Walk.cons hadj_a1 (Walk.cons hadj_a2 Walk.nil)⟩
  exact pin_not_maxRank_of_escape G rank hinj c hdeg2 x a hx_back_col ⟨x2, hreach, Or.inr hrank_x_x2⟩

def PinForestEscape {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (rank : V → ℕ) (M : Finset V) (c : Sym2 V → Fin 2),
    Function.Injective rank ∧
    (∀ i : Fin 2, ∀ w : V, (colorClassV G c i).degree w ≤ 2) ∧
    (∀ x : V, x ∉ M → ∀ y1 y2 : V, y1 ≠ y2 →
      y1 ∈ backNbrs G rank x → y2 ∈ backNbrs G rank x → c s(x, y1) ≠ c s(x, y2)) ∧
    (∀ x ∈ M, ∃ a : Fin 2,
      (∀ y ∈ backNbrs G rank x, c s(x, y) = a) ∧
      (∃ z : V, (colorClassV G c a).Reachable x z ∧
        ((colorClassV G c a).degree z < 2 ∨ rank x < rank z)))

theorem hasTwoLF_of_pin_forest_escape {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hesc : PinForestEscape G) :
    HasTwoLF G := by
  obtain ⟨rank, M, c, hinj, hdeg2, hopp, hpin_esc⟩ := hesc
  have hcyc : ∀ (i : Fin 2) (v : V) (p : (colorClassV G c i).Walk v v), p.IsCycle →
      ∃ x ∈ p.support, (∀ y ∈ p.support, rank y ≤ rank x) ∧ x ∈ M :=
    fun i v p hp => cycle_max_rank_mem_M_of_opp G rank M hinj c hopp p hp
  have hno_cyc : ∀ (i : Fin 2) (v : V) (p : (colorClassV G c i).Walk v v), p.IsCycle →
      ¬ (∃ x ∈ p.support, (∀ y ∈ p.support, rank y ≤ rank x) ∧ x ∈ M) := by
    intro i v p hp ⟨x, hx_supp, hxmax, hxM⟩
    obtain ⟨a, hback_col, hEsc⟩ := hpin_esc x hxM
    exact pin_not_maxRank_of_escape G rank hinj c hdeg2 x a hback_col hEsc i v p hp
      ⟨hx_supp, hxmax⟩
  exact hasTwoLF_of_pin_forest_acyclic G rank M c hdeg2 hno_cyc hcyc

end EscapeAndTriggerLeaf

section BipartiteZeroBadAndG12Obstructions

lemma exists_two_deg_rank_top_deg2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : IsDegenerateV G 2)
    {p : V} (hp2 : G.degree p = 2) :
    ∃ rank : V → ℕ, Function.Injective rank ∧
      (∀ x : V, (backNbrs G rank x).card ≤ 2) ∧
      (backNbrs G rank p).card = 2 := by
  let s : Finset V := Finset.univ.erase p
  let k : ℕ := s.card
  obtain ⟨r0, hr0_lt, hr0_inj, hr0_back⟩ := exists_two_deg_rank_sub G hdeg k s rfl
  let rank : V → ℕ := fun x => if x = p then k else r0 x
  have hinj : Function.Injective rank := by
    intro x y hxy
    by_cases hxp : x = p <;> by_cases hyp : y = p
    · exact hxp.trans hyp.symm
    · exfalso
      have hy_s : y ∈ s := Finset.mem_erase.mpr ⟨hyp, Finset.mem_univ y⟩
      have hlt := hr0_lt y hy_s
      simp only [rank, hxp, hyp, ↓reduceIte] at hxy
      omega
    · exfalso
      have hx_s : x ∈ s := Finset.mem_erase.mpr ⟨hxp, Finset.mem_univ x⟩
      have hlt := hr0_lt x hx_s
      simp only [rank, hxp, hyp, ↓reduceIte] at hxy
      omega
    · have hx_s : x ∈ s := Finset.mem_erase.mpr ⟨hxp, Finset.mem_univ x⟩
      have hy_s : y ∈ s := Finset.mem_erase.mpr ⟨hyp, Finset.mem_univ y⟩
      exact hr0_inj (Finset.mem_coe.mpr hx_s) (Finset.mem_coe.mpr hy_s)
        (by simpa [rank, hxp, hyp] using hxy)
  have hback_p_eq : backNbrs G rank p = G.neighborFinset p := by
    ext y
    simp only [mem_backNbrs, SimpleGraph.mem_neighborFinset]
    constructor
    · exact fun h => h.1
    · intro hadj
      have hyp : y ≠ p := hadj.ne'
      have hy_s : y ∈ s := Finset.mem_erase.mpr ⟨hyp, Finset.mem_univ y⟩
      have hlt := hr0_lt y hy_s
      refine ⟨hadj, ?_⟩
      simpa [rank, hyp] using hlt
  have hcard_p : (backNbrs G rank p).card = 2 := by
    rw [hback_p_eq, SimpleGraph.card_neighborFinset_eq_degree, hp2]
  have hback : ∀ x : V, (backNbrs G rank x).card ≤ 2 := by
    intro x
    by_cases hxp : x = p
    · subst hxp; omega
    · have hx_s : x ∈ s := Finset.mem_erase.mpr ⟨hxp, Finset.mem_univ x⟩
      refine (Finset.card_le_card fun y hy => ?_).trans (hr0_back x hx_s)
      rw [mem_backNbrs] at hy
      rw [Finset.mem_filter]
      have hyp : y ≠ p := by
        intro hEq
        subst hEq
        have hlt := hr0_lt x hx_s
        simp only [rank, hxp, ↓reduceIte] at hy
        omega
      refine ⟨Finset.mem_erase.mpr ⟨hyp, Finset.mem_univ y⟩, hy.1, ?_⟩
      simpa [rank, hxp, hyp] using hy.2
  exact ⟨rank, hinj, hback, hcard_p⟩

lemma colorClass_deg_le_one_of_opp_back2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (c : Sym2 V → Fin 2) {p : V} (hp2 : G.degree p = 2)
    (hback2 : (backNbrs G rank p).card = 2)
    (hopp : ∀ y1 y2 : V, y1 ≠ y2 → y1 ∈ backNbrs G rank p → y2 ∈ backNbrs G rank p →
      c s(p, y1) ≠ c s(p, y2)) :
    ∀ a : Fin 2, (colorClassV G c a).degree p ≤ 1 := by
  intro a
  have hsub : backNbrs G rank p ⊆ G.neighborFinset p := by
    intro y hy
    rw [mem_backNbrs] at hy
    exact (SimpleGraph.mem_neighborFinset G p y).mpr hy.1
  have heq : backNbrs G rank p = G.neighborFinset p := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree, hp2, hback2]
  by_contra hgt
  obtain ⟨y1, hy1, y2, hy2, hne⟩ := Finset.one_lt_card.mp (by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    omega : 1 < ((colorClassV G c a).neighborFinset p).card)
  rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hy1 hy2
  have hb1 : y1 ∈ backNbrs G rank p := heq.symm ▸ ((SimpleGraph.mem_neighborFinset G p y1).mpr hy1.1)
  have hb2 : y2 ∈ backNbrs G rank p := heq.symm ▸ ((SimpleGraph.mem_neighborFinset G p y2).mpr hy2.1)
  exact hopp y1 y2 hne hb1 hb2 (hy1.2.trans hy2.2.symm)

theorem bipartite_deg2_bichrom_V {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (hΔ : G.maxDegree ≤ 4)
    (side : V → Bool) (hbip : ∀ u v : V, G.Adj u v → side u ≠ side v)
    {p : V} (hp2 : G.degree p = 2) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      ∀ a : Fin 2, (colorClassV G c a).degree p ≤ 1 := by
  obtain ⟨rank, hinj, hback, hback_p⟩ := exists_two_deg_rank_top_deg2 G hdeg hp2
  obtain ⟨O, hre, hbal⟩ := exists_balanced_orientation (mkLList G rank)
  have hndO : (O.map Prod.fst).Nodup := hre.nodup_fst (mkLList_nodup_fst G rank hback)
  let c := bipColor O rank side
  have hlin : IsLinearColoringV G c := by
    rw [isLinearColoringV_iff_degree]
    intro i
    refine ⟨bipColor_isAcyclic G rank hinj side hbip hback hre hndO i, fun w => ?_⟩
    exact bipColor_degree_le_two G rank hinj side hbip hback
      (fun v => (G.degree_le_maxDegree v).trans hΔ) hre hbal i w
  have hopp : ∀ y1 y2 : V, y1 ≠ y2 → y1 ∈ backNbrs G rank p → y2 ∈ backNbrs G rank p →
      c s(p, y1) ≠ c s(p, y2) :=
    fun y1 y2 hne hy1 hy2 => bipColor_opp_of_backNbrs_pair G rank side hbip hback hre hndO hne hy1 hy2
  exact ⟨c, hlin, colorClass_deg_le_one_of_opp_back2 G rank c hp2 hback_p hopp⟩

theorem zero_bad_back2_bichrom_V {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hdeg : IsDegenerateV G 2) (hΔ : G.maxDegree ≤ 4)
    (rank : V → ℕ) (hinj : Function.Injective rank)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    (hnb : NoBadComp G rank) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧
      ∀ x y1 y2 : V, y1 ≠ y2 → y1 ∈ backNbrs G rank x → y2 ∈ backNbrs G rank x →
        c s(x, y1) ≠ c s(x, y2) := by
  obtain ⟨C, hcol, hbal⟩ := exists_signed_balance (fun w => G.degree w < 4) (mkSLList G rank) hnb
  have hndSL : ((mkSLList G rank).map SEdge.owner).Nodup := by
    rw [map_owner_mkSLList]
    exact mkLList_nodup_fst G rank hback
  have hndC : (C.map CSEdge.owner).Nodup := IsColoredOf.nodup_owner hcol hndSL
  let c := sColor C rank
  have hlin : IsLinearColoringV G c := by
    rw [isLinearColoringV_iff_degree]
    intro i
    refine ⟨sColor_isAcyclic G rank hinj hback hcol hndC i, fun w => ?_⟩
    exact sColor_degree_le_two G rank hinj hback
      (fun v => (G.degree_le_maxDegree v).trans hΔ) hcol hbal i w
  refine ⟨c, hlin, fun x y1 y2 hne hy1 hy2 => ?_⟩
  exact sColor_opp_of_backNbrs_pair G rank hback hcol hndC hne hy1 hy2

theorem min_ce_G12_not_bipartite {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ¬ ∃ side : {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} //
        x ∈ ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)} → Bool,
      ∀ u v,
        ((G.induce ({y : V | y ≠ v2} : Set V)).induce
          ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)).Adj u v →
          side u ≠ side v := by
  rintro ⟨side, hbip⟩
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let S12 : Set V1 := {x : V1 | x ≠ v1_1}
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  have hdeg12 : IsDegenerateV G12 2 :=
    isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12
  have hmax12 : G12.maxDegree ≤ 4 :=
    (maxDegree_induce_le G1 S12).trans ((maxDegree_induce_le G S1).trans hmin.2.1)
  have hp12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  obtain ⟨c12, hc12, hp_le1⟩ := bipartite_deg2_bichrom_V G12 hdeg12 hmax12 side hbip hp12
  obtain ⟨a, ha_p, _⟩ := twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
  have h1 := hp_le1 a
  rw [ha_p] at h1
  omega

theorem min_ce_G12_no_NoBadComp_top {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ¬ ∃ rank : {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} //
        x ∈ ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)} → ℕ,
      Function.Injective rank ∧
      (∀ x, (backNbrs ((G.induce ({y : V | y ≠ v2} : Set V)).induce
          ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank x).card ≤ 2) ∧
      NoBadComp ((G.induce ({y : V | y ≠ v2} : Set V)).induce
          ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank ∧
      ((backNbrs ((G.induce ({y : V | y ≠ v2} : Set V)).induce
          ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank
            ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩).card = 2 ∨
       (backNbrs ((G.induce ({y : V | y ≠ v2} : Set V)).induce
          ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank
            ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩).card = 2) := by
  rintro ⟨rank, hinj, hback, hnb, htop⟩
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let S12 : Set V1 := {x : V1 | x ≠ v1_1}
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have hdeg12 : IsDegenerateV G12 2 :=
    isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12
  have hmax12 : G12.maxDegree ≤ 4 :=
    (maxDegree_induce_le G1 S12).trans ((maxDegree_induce_le G S1).trans hmin.2.1)
  have hp12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hw12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  obtain ⟨c12, hc12, hopp⟩ := zero_bad_back2_bichrom_V G12 hdeg12 hmax12 rank hinj hback hnb
  obtain ⟨a, ha_p, ha_w⟩ := twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
  rcases htop with hbp | hbw
  · have hp_le1 := colorClass_deg_le_one_of_opp_back2 G12 rank c12 hp12 hbp (hopp p12) a
    rw [ha_p] at hp_le1
    omega
  · have hw_le1 := colorClass_deg_le_one_of_opp_back2 G12 rank c12 hw12 hbw (hopp w12) a
    rw [ha_w] at hw_le1
    omega

theorem min_ce_G12_acyclic_pinForest_both_in_M {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (rank : {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} //
        x ∈ ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)} → ℕ)
    (M : Finset {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} //
        x ∈ ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)})
    (c12 : Sym2 {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} //
        x ∈ ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    (hopp : ∀ x, x ∉ M → ∀ y1 y2, y1 ≠ y2 →
      y1 ∈ backNbrs ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank x →
      y2 ∈ backNbrs ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank x →
      c12 s(x, y1) ≠ c12 s(x, y2))
    (hbp : (backNbrs ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank
          ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩).card = 2)
    (hbw : (backNbrs ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank
          ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩).card = 2) :
    let p12 : {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} //
        x ∈ ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)} :=
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
    let w12 : {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} //
        x ∈ ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)} :=
      ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩
    p12 ∈ M ∧ w12 ∈ M ∧ ∃ a : Fin 2,
      (∀ y ∈ backNbrs ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank p12,
        c12 s(p12, y) = a) ∧
      (∀ y ∈ backNbrs ((G.induce ({y : V | y ≠ v2} : Set V)).induce
        ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank w12,
        c12 s(w12, y) = a) := by
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let S12 : Set V1 := {x : V1 | x ≠ v1_1}
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have hp12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hw12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  obtain ⟨a, ha_p, ha_w⟩ := twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
  have hpM : p12 ∈ M := by
    by_contra hp_nM
    have hle := colorClass_deg_le_one_of_opp_back2 G12 rank c12 hp12 hbp (hopp p12 hp_nM) a
    rw [ha_p] at hle
    omega
  have hwM : w12 ∈ M := by
    by_contra hw_nM
    have hle := colorClass_deg_le_one_of_opp_back2 G12 rank c12 hw12 hbw (hopp w12 hw_nM) a
    rw [ha_w] at hle
    omega
  have hp_back_eq_col : backNbrs G12 rank p12 = (colorClassV G12 c12 a).neighborFinset p12 := by
    have hsub1 : backNbrs G12 rank p12 ⊆ G12.neighborFinset p12 := fun y hy =>
      (SimpleGraph.mem_neighborFinset G12 p12 y).mpr ((mem_backNbrs G12 rank p12 y).mp hy).1
    have hsub2 : (colorClassV G12 c12 a).neighborFinset p12 ⊆ G12.neighborFinset p12 := fun y hy => by
      rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hy
      exact (SimpleGraph.mem_neighborFinset G12 p12 y).mpr hy.1
    have heq1 : backNbrs G12 rank p12 = G12.neighborFinset p12 :=
      Finset.eq_of_subset_of_card_le hsub1 (by rw [SimpleGraph.card_neighborFinset_eq_degree, hp12, hbp])
    have heq2 : (colorClassV G12 c12 a).neighborFinset p12 = G12.neighborFinset p12 :=
      Finset.eq_of_subset_of_card_le hsub2 (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree, hp12, ha_p])
    exact heq1.trans heq2.symm
  have hw_back_eq_col : backNbrs G12 rank w12 = (colorClassV G12 c12 a).neighborFinset w12 := by
    have hsub1 : backNbrs G12 rank w12 ⊆ G12.neighborFinset w12 := fun y hy =>
      (SimpleGraph.mem_neighborFinset G12 w12 y).mpr ((mem_backNbrs G12 rank w12 y).mp hy).1
    have hsub2 : (colorClassV G12 c12 a).neighborFinset w12 ⊆ G12.neighborFinset w12 := fun y hy => by
      rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hy
      exact (SimpleGraph.mem_neighborFinset G12 w12 y).mpr hy.1
    have heq1 : backNbrs G12 rank w12 = G12.neighborFinset w12 :=
      Finset.eq_of_subset_of_card_le hsub1 (by rw [SimpleGraph.card_neighborFinset_eq_degree, hw12, hbw])
    have heq2 : (colorClassV G12 c12 a).neighborFinset w12 = G12.neighborFinset w12 :=
      Finset.eq_of_subset_of_card_le hsub2 (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree, hw12, ha_w])
    exact heq1.trans heq2.symm
  refine ⟨hpM, hwM, a, fun y hy => ?_, fun y hy => ?_⟩
  · rw [hp_back_eq_col, SimpleGraph.mem_neighborFinset, colorClassV_adj] at hy
    exact hy.2
  · rw [hw_back_eq_col, SimpleGraph.mem_neighborFinset, colorClassV_adj] at hy
    exact hy.2

end BipartiteZeroBadAndG12Obstructions

end Arxiv200706066PinElimCore
