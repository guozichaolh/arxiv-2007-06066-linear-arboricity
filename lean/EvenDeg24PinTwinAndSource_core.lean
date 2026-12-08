import MinimalCounterexample_core
import BipartiteTwoDegenerate_core
import ZeroBadTwoDegenerate_core
import PinForestTwoDegenerate_core
import PinForestCycleElim_core
import MinimalCounterexampleSparse23_core
import MinimalCounterexampleElim_core
import EvenDeg24MinCE_core
import EvenDeg24PivotAndSign_core

/-!
# Phase 25 — Twin-Pair / Twin-C4 Pin-Escape, Connected-L Impossibility & Source-BAD |E^+(K)| >= 3 Odd (Core)

Formalizes in Lean 4:
1. Section 1 (`twin_pair_pin_not_maxRank`, `twinc4_pin_not_on_mono_cycle`,
   `hasTwoLF_of_pin_forest_twin_or_escape`):
   Any pinned vertex `x1 ∈ M` sharing its two back-neighbors with an unpinned partner `x2 ∉ M`
   of strictly higher rank cannot be max-rank on any monochromatic cycle; any pinned degree-2
   vertex of a Twin-C4 with an unpinned Twin-C4 partner lies on NO monochromatic cycle at all.
2. Section 2 (`IsDeg2TopRank`, `exists_deg2_top_rank`, `deg2_top_v2_backNbrs_eq`,
   `deg2_top_inE_deg4`, `deg2_top_symCount_parity`):
   For `V_2`-independent 2-degenerate `{2, 4}`-regular graphs, constructs `deg2_top_rank` placing
   all `V_2` above `V_4`, localizes `mkSLList G rank` vertices strictly to `V_4`, and proves
   the exact parity identity `symCount (mkSLList G rank) % 2 = |V_2(G)| % 2`.
3. Section 3 (`hasTwoLF_of_deg2_top_each_bad_comp_has_twinc4`,
   `min_evenDeg24_exists_bad_comp_no_twinc4`, `min_evenDeg24_L_not_connected`):
   Unconditionally resolves `HasTwoLF G` whenever every BAD `L`-component under `deg2_top_rank`
   contains a Twin-C4 pivot `p`, proving that in every `IsMinEvenDeg24CE`, `L` is disconnected and
   possesses a BAD component containing zero Twin-C4s.
4. Section 4 (`IsSourceLComp`, `sourceEPlus`, `source_comp_edge_add_eplus_eq`,
   `source_bad_comp_eplus_ge_three_odd`, `source_comp_eplus_eq_three_maximal`):
   Exact incidence identity `|E(G[K])| + |E^+(K)| = 2|K|`, forcing `|E^+(K)| >= 3` and odd
   for every source BAD component `K` (and maximal `2|K| - 3` whenever `|E^+(K)| = 3`).
-/

namespace Arxiv200706066Even24PinTwinCore

open SimpleGraph Finset Arxiv200706066Core Arxiv200706066BipCore
  Arxiv200706066ZeroBadCore Arxiv200706066PinForestCore Arxiv200706066PinElimCore
  Arxiv200706066Sparse23Core Arxiv200706066MinElimCore Arxiv200706066Even24MinCECore

section TwinPairPinEscape

lemma exists_match_color_of_ne_fin2 {V : Type} (c : Sym2 V → Fin 2)
    (a : Fin 2) {x2 y1 y2 : V} (hne_col : c s(x2, y1) ≠ c s(x2, y2)) :
    c s(x2, y1) = a ∨ c s(x2, y2) = a := by
  have h1 := (c s(x2, y1)).isLt
  have h2 := (c s(x2, y2)).isLt
  fin_cases a <;>
    · by_contra hno
      push Not at hno
      apply hne_col
      apply Fin.ext
      omega

theorem twin_pair_pin_not_maxRank {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (hinj : Function.Injective rank) (c : Sym2 V → Fin 2)
    (hdeg2 : ∀ i : Fin 2, ∀ w : V, (colorClassV G c i).degree w ≤ 2)
    {x1 x2 y1 y2 : V} {a : Fin 2}
    (_hne : y1 ≠ y2)
    (hbn1 : backNbrs G rank x1 = {y1, y2})
    (hbn2 : backNbrs G rank x2 = {y1, y2})
    (hx1a : c s(x1, y1) = a ∧ c s(x1, y2) = a)
    (hx2opp : c s(x2, y1) ≠ c s(x2, y2))
    (hlt : rank x1 < rank x2) :
    ∀ (i : Fin 2) (u : V) (p : (colorClassV G c i).Walk u u), p.IsCycle →
      ¬ (x1 ∈ p.support ∧ ∀ z ∈ p.support, rank z ≤ rank x1) := by
  have hback_col : ∀ y ∈ backNbrs G rank x1, c s(x1, y) = a := by
    intro y hy
    rw [hbn1, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hx1a.1
    · exact hx1a.2
  have hy1_1 : G.Adj x1 y1 := ((mem_backNbrs G rank x1 y1).mp (by rw [hbn1]; simp)).1
  have hy2_1 : G.Adj x1 y2 := ((mem_backNbrs G rank x1 y2).mp (by rw [hbn1]; simp)).1
  have hy1_2 : G.Adj x2 y1 := ((mem_backNbrs G rank x2 y1).mp (by rw [hbn2]; simp)).1
  have hy2_2 : G.Adj x2 y2 := ((mem_backNbrs G rank x2 y2).mp (by rw [hbn2]; simp)).1
  have hreach : (colorClassV G c a).Reachable x1 x2 := by
    rcases exists_match_color_of_ne_fin2 c a hx2opp with hc1 | hc2
    · have s1 : (colorClassV G c a).Adj x1 y1 := (colorClassV_adj G c a x1 y1).mpr ⟨hy1_1, hx1a.1⟩
      have s2 : (colorClassV G c a).Adj y1 x2 :=
        (colorClassV_adj G c a y1 x2).mpr ⟨hy1_2.symm, by rw [Sym2.eq_swap]; exact hc1⟩
      exact ⟨Walk.cons s1 (Walk.cons s2 Walk.nil)⟩
    · have s1 : (colorClassV G c a).Adj x1 y2 := (colorClassV_adj G c a x1 y2).mpr ⟨hy2_1, hx1a.2⟩
      have s2 : (colorClassV G c a).Adj y2 x2 :=
        (colorClassV_adj G c a y2 x2).mpr ⟨hy2_2.symm, by rw [Sym2.eq_swap]; exact hc2⟩
      exact ⟨Walk.cons s1 (Walk.cons s2 Walk.nil)⟩
  exact pin_not_maxRank_of_escape G rank hinj c hdeg2 x1 a hback_col ⟨x2, hreach, Or.inr hlt⟩

theorem twinc4_pin_not_on_mono_cycle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 2)
    (hdeg2 : ∀ i : Fin 2, ∀ w : V, (colorClassV G c i).degree w ≤ 2)
    {x1 x2 y1 y2 : V} {a : Fin 2}
    (_hne : y1 ≠ y2)
    (hx1_deg : G.degree x1 = 2) (hx2_deg : G.degree x2 = 2)
    (h11 : G.Adj x1 y1) (h12 : G.Adj x1 y2)
    (h21 : G.Adj x2 y1) (h22 : G.Adj x2 y2)
    (hx1a : c s(x1, y1) = a ∧ c s(x1, y2) = a)
    (hx2opp : c s(x2, y1) ≠ c s(x2, y2)) :
    ∀ (i : Fin 2) (u : V) (p : (colorClassV G c i).Walk u u), p.IsCycle →
      x1 ∉ p.support := by
  intro i u p hp hx1_supp
  have hdeg_xi : (colorClassV G c i).degree x1 = 2 :=
    (cycle_adj_mem_support_of_deg_le_two (hdeg2 i) hp hx1_supp).1
  have hsub1 : (colorClassV G c i).neighborFinset x1 ⊆ G.neighborFinset x1 := by
    intro z hz
    rw [mem_neighborFinset, colorClassV_adj] at hz
    exact (mem_neighborFinset G x1 z).mpr hz.1
  have heq1 : (colorClassV G c i).neighborFinset x1 = G.neighborFinset x1 := by
    refine Finset.eq_of_subset_of_card_le hsub1 ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hx1_deg, hdeg_xi]
  have hy1_col : y1 ∈ (colorClassV G c i).neighborFinset x1 := by
    rw [heq1, mem_neighborFinset]
    exact h11
  rw [mem_neighborFinset, colorClassV_adj] at hy1_col
  have hia : i = a := hy1_col.2.symm.trans hx1a.1
  rcases hia with rfl
  have hreach : (colorClassV G c i).Reachable x1 x2 := by
    rcases exists_match_color_of_ne_fin2 c i hx2opp with hc1 | hc2
    · have s1 : (colorClassV G c i).Adj x1 y1 := (colorClassV_adj G c i x1 y1).mpr ⟨h11, hx1a.1⟩
      have s2 : (colorClassV G c i).Adj y1 x2 :=
        (colorClassV_adj G c i y1 x2).mpr ⟨h21.symm, by rw [Sym2.eq_swap]; exact hc1⟩
      exact ⟨Walk.cons s1 (Walk.cons s2 Walk.nil)⟩
    · have s1 : (colorClassV G c i).Adj x1 y2 := (colorClassV_adj G c i x1 y2).mpr ⟨h12, hx1a.2⟩
      have s2 : (colorClassV G c i).Adj y2 x2 :=
        (colorClassV_adj G c i y2 x2).mpr ⟨h22.symm, by rw [Sym2.eq_swap]; exact hc2⟩
      exact ⟨Walk.cons s1 (Walk.cons s2 Walk.nil)⟩
  obtain ⟨_, hdeg_x2⟩ :=
    cycle_reachable_mem_support_of_deg_le_two (hdeg2 i) hp hx1_supp hreach
  have hsub2 : (colorClassV G c i).neighborFinset x2 ⊆ G.neighborFinset x2 := by
    intro z hz
    rw [mem_neighborFinset, colorClassV_adj] at hz
    exact (mem_neighborFinset G x2 z).mpr hz.1
  have heq2 : (colorClassV G c i).neighborFinset x2 = G.neighborFinset x2 := by
    refine Finset.eq_of_subset_of_card_le hsub2 ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
      hx2_deg, hdeg_x2]
  have hy1_2col : y1 ∈ (colorClassV G c i).neighborFinset x2 := by
    rw [heq2, mem_neighborFinset]; exact h21
  have hy2_2col : y2 ∈ (colorClassV G c i).neighborFinset x2 := by
    rw [heq2, mem_neighborFinset]; exact h22
  rw [mem_neighborFinset, colorClassV_adj] at hy1_2col hy2_2col
  exact hx2opp (hy1_2col.2.trans hy2_2col.2.symm)

theorem hasTwoLF_of_pin_forest_twin_or_escape {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (M : Finset V) (c : Sym2 V → Fin 2)
    (hinj : Function.Injective rank)
    (hdeg2 : ∀ i : Fin 2, ∀ w : V, (colorClassV G c i).degree w ≤ 2)
    (hopp : ∀ x : V, x ∉ M → ∀ y1 y2 : V, y1 ≠ y2 →
      y1 ∈ backNbrs G rank x → y2 ∈ backNbrs G rank x → c s(x, y1) ≠ c s(x, y2))
    (hpin : ∀ x ∈ M, ∃ a : Fin 2,
      (∀ y ∈ backNbrs G rank x, c s(x, y) = a) ∧
      ((∃ z : V, (colorClassV G c a).Reachable x z ∧
          ((colorClassV G c a).degree z < 2 ∨ rank x < rank z)) ∨
       (∃ x2 : V, x2 ∉ M ∧ backNbrs G rank x2 = backNbrs G rank x ∧
          (backNbrs G rank x).card = 2 ∧ rank x < rank x2) ∨
       (∃ x2 : V, x2 ∉ M ∧ G.degree x = 2 ∧ G.degree x2 = 2 ∧
          backNbrs G rank x2 = backNbrs G rank x ∧ (backNbrs G rank x).card = 2))) :
    HasTwoLF G := by
  have hcyc : ∀ (i : Fin 2) (v : V) (p : (colorClassV G c i).Walk v v), p.IsCycle →
      ∃ x ∈ p.support, (∀ y ∈ p.support, rank y ≤ rank x) ∧ x ∈ M :=
    fun i v p hp => cycle_max_rank_mem_M_of_opp G rank M hinj c hopp p hp
  refine hasTwoLF_of_pin_forest_acyclic G rank M c hdeg2 (fun i v p hp => ?_) hcyc
  rintro ⟨x, hx_supp, hx_max, hxM⟩
  obtain ⟨a, hback_col, hcond⟩ := hpin x hxM
  rcases hcond with hesc | ⟨x2, hx2M, hbn2, hcard2, hlt⟩ | ⟨x2, hx2M, hxdeg, hx2deg, hbn2, hcard2⟩
  · exact pin_not_maxRank_of_escape G rank hinj c hdeg2 x a hback_col hesc i v p hp
      ⟨hx_supp, hx_max⟩
  · obtain ⟨y1, y2, hne, heq⟩ := Finset.card_eq_two.mp hcard2
    have hbn1 : backNbrs G rank x = {y1, y2} := heq
    have hx1a : c s(x, y1) = a ∧ c s(x, y2) = a :=
      ⟨hback_col y1 (by rw [hbn1]; simp), hback_col y2 (by rw [hbn1]; simp)⟩
    have hx2opp : c s(x2, y1) ≠ c s(x2, y2) :=
      hopp x2 hx2M y1 y2 hne (by rw [hbn2, hbn1]; simp) (by rw [hbn2, hbn1]; simp)
    exact twin_pair_pin_not_maxRank G rank hinj c hdeg2 hne hbn1 (hbn2.trans hbn1) hx1a hx2opp hlt
      i v p hp ⟨hx_supp, hx_max⟩
  · obtain ⟨y1, y2, hne, heq⟩ := Finset.card_eq_two.mp hcard2
    have hbn1 : backNbrs G rank x = {y1, y2} := heq
    have h11 : G.Adj x y1 := ((mem_backNbrs G rank x y1).mp (by rw [hbn1]; simp)).1
    have h12 : G.Adj x y2 := ((mem_backNbrs G rank x y2).mp (by rw [hbn1]; simp)).1
    have h21 : G.Adj x2 y1 := ((mem_backNbrs G rank x2 y1).mp (by rw [hbn2, hbn1]; simp)).1
    have h22 : G.Adj x2 y2 := ((mem_backNbrs G rank x2 y2).mp (by rw [hbn2, hbn1]; simp)).1
    have hx1a : c s(x, y1) = a ∧ c s(x, y2) = a :=
      ⟨hback_col y1 (by rw [hbn1]; simp), hback_col y2 (by rw [hbn1]; simp)⟩
    have hx2opp : c s(x2, y1) ≠ c s(x2, y2) :=
      hopp x2 hx2M y1 y2 hne (by rw [hbn2, hbn1]; simp) (by rw [hbn2, hbn1]; simp)
    exact twinc4_pin_not_on_mono_cycle G c hdeg2 hne hxdeg hx2deg h11 h12 h21 h22 hx1a hx2opp
      i v p hp hx_supp

end TwinPairPinEscape

section Deg2TopOrderAndParity

def IsDeg2TopRank {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) : Prop :=
  Function.Injective rank ∧
  (∀ x : V, (backNbrs G rank x).card ≤ 2) ∧
  (∀ u v : V, G.degree u = 4 → G.degree v = 2 → rank u < rank v)

theorem exists_deg2_top_rank {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (h24 : IsEvenDeg24 G)
    (_hv2_indep : ∀ u v : V, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v) :
    ∃ rank : V → ℕ, IsDeg2TopRank G rank := by
  classical
  let V4 : Finset V := Finset.univ.filter (fun v => G.degree v = 4)
  obtain ⟨r0, hr0_lt, hr0_inj, hr0_back⟩ := exists_two_deg_rank_sub G hdeg V4.card V4 rfl
  let equivV := Fintype.equivFin V
  let rank : V → ℕ := fun v => if v ∈ V4 then r0 v else V4.card + (equivV v).val
  have hinj : Function.Injective rank := by
    intro u v huv
    by_cases hu : u ∈ V4 <;> by_cases hv : v ∈ V4
    · exact hr0_inj hu hv (by simpa [rank, hu, hv] using huv)
    · exfalso
      have h1 := hr0_lt u hu
      simp only [rank, hu, hv, ↓reduceIte] at huv
      omega
    · exfalso
      have h1 := hr0_lt v hv
      simp only [rank, hu, hv, ↓reduceIte] at huv
      omega
    · simp only [rank, hu, hv, ↓reduceIte] at huv
      have hval : (equivV u).val = (equivV v).val := by omega
      exact equivV.injective (Fin.ext hval)
  have hback : ∀ x : V, (backNbrs G rank x).card ≤ 2 := by
    intro x
    by_cases hx : x ∈ V4
    · refine (Finset.card_le_card fun y hy => ?_).trans (hr0_back x hx)
      rw [mem_backNbrs] at hy
      rw [Finset.mem_filter]
      have hx_lt := hr0_lt x hx
      have hy4 : y ∈ V4 := by
        by_contra hny
        simp only [rank, hx, hny, ↓reduceIte] at hy
        omega
      refine ⟨hy4, hy.1, ?_⟩
      simpa [rank, hx, hy4] using hy.2
    · have hdx : G.degree x = 2 := by
        rcases h24 x with h2 | h4
        · exact h2
        · exfalso; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h4⟩)
      have hsub : backNbrs G rank x ⊆ G.neighborFinset x := by
        intro y hy
        rw [mem_backNbrs] at hy
        exact (mem_neighborFinset G x y).mpr hy.1
      calc
        (backNbrs G rank x).card ≤ (G.neighborFinset x).card := Finset.card_le_card hsub
        _ = G.degree x := SimpleGraph.card_neighborFinset_eq_degree G x
        _ = 2 := hdx
  have htop : ∀ u v : V, G.degree u = 4 → G.degree v = 2 → rank u < rank v := by
    intro u v hu4 hv2
    have hu : u ∈ V4 := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu4⟩
    have hv : v ∉ V4 := by
      intro hmem
      simp only [V4, Finset.mem_filter] at hmem
      omega
    have hlt := hr0_lt u hu
    simp only [rank, hu, hv, ↓reduceIte]
    omega
  exact ⟨rank, hinj, hback, htop⟩

lemma deg2_top_v2_backNbrs_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {rank : V → ℕ}
    (h24 : IsEvenDeg24 G) (hv2_indep : ∀ u v : V, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank)
    {v : V} (hv2 : G.degree v = 2) :
    backNbrs G rank v = G.neighborFinset v ∧ (backNbrs G rank v).card = 2 := by
  have heq : backNbrs G rank v = G.neighborFinset v := by
    ext y
    simp only [mem_backNbrs, mem_neighborFinset]
    constructor
    · exact fun h => h.1
    · intro hadj
      have hy4 : G.degree y = 4 := by
        rcases h24 y with hy2 | hy4
        · exact False.elim (hv2_indep v y hv2 hy2 hadj)
        · exact hy4
      exact ⟨hadj, hrank.2.2 y v hy4 hv2⟩
  refine ⟨heq, ?_⟩
  rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hv2]

lemma deg2_top_inE_deg4 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {rank : V → ℕ}
    (h24 : IsEvenDeg24 G) (hv2_indep : ∀ u v : V, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank)
    {w : V} (hw : InE (mkSLList G rank) w) :
    G.degree w = 4 := by
  rcases hw with ⟨e, he, hor⟩
  have hsp : e ∈ mkSLList G rank := he
  unfold mkSLList at hsp
  rw [List.mem_map] at hsp
  rcases hsp with ⟨le, hle, rfl⟩
  rw [mkLList, List.mem_flatMap] at hle
  rcases hle with ⟨x, _, hx_item⟩
  have hx_sp := edgeItem_spec G rank x (hrank.2.1 x)
  have hfst := (hx_sp.2.1 le hx_item).1
  have hprod : le = (x, le.2.1, le.2.2) := by ext <;> [exact hfst; rfl; rfl]
  have horig := hx_sp.2.2 le.2.1 le.2.2 (hprod ▸ hx_item)
  by_contra hnw4
  have hw2 : G.degree w = 2 := by
    rcases h24 w with h2 | h4
    · exact h2
    · exact False.elim (hnw4 h4)
  rcases horig with ⟨ha, hset⟩ | ⟨_, hset⟩
  · have hc1 : (backNbrs G rank x).card = 1 := by rw [hset]; simp
    have hx4 : G.degree x = 4 := by
      rcases h24 x with hx2 | hx4
      · have h2c := (deg2_top_v2_backNbrs_eq G h24 hv2_indep hrank hx2).2
        omega
      · exact hx4
    have hm : le.2.2 ∈ backNbrs G rank x := by rw [hset]; simp
    have hlt := ((mem_backNbrs G rank x le.2.2).mp hm).2
    rcases hor with hu | hv
    · have hwx : w = x := by simp [leToSEdge, ha] at hu; exact hu.symm
      rw [hwx] at hw2
      omega
    · have hw22 : w = le.2.2 := by simp [leToSEdge] at hv; exact hv.symm
      rw [← hw22] at hlt
      have := hrank.2.2 x w hx4 hw2
      omega
  · have hm1 : le.2.1 ∈ backNbrs G rank x := by rw [hset]; simp
    have hm2 : le.2.2 ∈ backNbrs G rank x := by rw [hset]; simp
    have hlt1 := ((mem_backNbrs G rank x le.2.1).mp hm1).2
    have hlt2 := ((mem_backNbrs G rank x le.2.2).mp hm2).2
    have hadj1 := ((mem_backNbrs G rank x le.2.1).mp hm1).1
    have hadj2 := ((mem_backNbrs G rank x le.2.2).mp hm2).1
    have hneq_deg : ∀ z, G.Adj x z → rank z < rank x → G.degree z = 4 := by
      intro z hadjz hltz
      rcases h24 z with hz2 | hz4
      · exfalso
        rcases h24 x with hx2 | hx4
        · exact hv2_indep x z hx2 hz2 hadjz
        · have := hrank.2.2 x z hx4 hz2
          omega
      · exact hz4
    rcases hor with hu | hv
    · have hwl : w = le.2.1 := by simp [leToSEdge] at hu; exact hu.symm
      rw [hwl] at hnw4
      exact hnw4 (hneq_deg _ hadj1 hlt1)
    · have hwl : w = le.2.2 := by simp [leToSEdge] at hv; exact hv.symm
      rw [hwl] at hnw4
      exact hnw4 (hneq_deg _ hadj2 hlt2)

lemma mkSLList_isSym_iff_card_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    {e : SEdge V} (he : e ∈ mkSLList G rank) :
    e.isSym = true ↔ (backNbrs G rank e.owner).card = 1 := by
  have hpos : 1 ≤ (backNbrs G rank e.owner).card := by
    by_contra h0
    have hz : (backNbrs G rank e.owner).card = 0 := by omega
    unfold mkSLList at he
    rw [List.mem_map] at he
    rcases he with ⟨le, hle, rfl⟩
    rw [mkLList, List.mem_flatMap] at hle
    rcases hle with ⟨x, _, hx_item⟩
    have hsp := edgeItem_spec G rank x (hback x)
    have hfst := (hsp.2.1 le hx_item).1
    have heq_own : (leToSEdge le).owner = x := by simp [leToSEdge, hfst]
    rw [heq_own] at hz
    have hx_tl : (backNbrs G rank x).toList = [] := by
      rw [Finset.card_eq_zero] at hz
      simp [hz]
    unfold edgeItem at hx_item
    rw [hx_tl] at hx_item
    simp at hx_item
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  obtain ⟨e', he', hown', _, _, hs1, hs2⟩ := mkSLList_edge_of_backNbr G rank hback hw
  have hnd : ((mkSLList G rank).map SEdge.owner).Nodup := by
    rw [map_owner_mkSLList]
    exact mkLList_nodup_fst G rank hback
  have heq : e = e' := eq_of_nodup_map SEdge.owner hnd he he' hown'.symm
  subst heq
  constructor
  · intro hs
    have hle := hback e.owner
    by_contra hne1
    have hc2 : (backNbrs G rank e.owner).card = 2 := by omega
    have hf := hs2 hc2
    rw [hs] at hf
    simp at hf
  · intro hc1
    exact (hs1 hc1).1

private noncomputable def maxRankEndpointInj {V : Type} [DecidableEq V] (rank : V → ℕ)
    (hinj : Function.Injective rank) : Sym2 V → V :=
  Sym2.lift ⟨fun a b => if rank b < rank a then a else b, fun a b => by
    by_cases h1 : rank b < rank a <;> by_cases h2 : rank a < rank b
    · omega
    · simp [h1, h2]
    · simp [h1, h2]
    · have hab : a = b := hinj (by omega)
      subst hab; simp⟩

private lemma maxRankEndpointInj_mk {V : Type} [DecidableEq V] (rank : V → ℕ)
    (hinj : Function.Injective rank) (a b : V) :
    maxRankEndpointInj rank hinj s(a, b) = if rank b < rank a then a else b := rfl

lemma inducedEdgeCount_eq_sum_backNbrs {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) (hinj : Function.Injective rank)
    (S : Finset V) (hclosed : ∀ x ∈ S, backNbrs G rank x ⊆ S) :
    inducedEdgeCount G S = ∑ x ∈ S, (backNbrs G rank x).card := by
  classical
  let ES : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)
  have hmaps : ∀ e ∈ ES, maxRankEndpointInj rank hinj e ∈ S := by
    intro e he
    simp only [ES, Finset.mem_filter] at he
    induction e using Sym2.ind with | _ a b =>
    rw [maxRankEndpointInj_mk]
    by_cases hlt : rank b < rank a
    · simp only [hlt, ↓reduceIte]; exact he.2 a (by simp)
    · simp only [hlt, ↓reduceIte]; exact he.2 b (by simp)
  change ES.card = ∑ x ∈ S, (backNbrs G rank x).card
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun x hx => ?_
  symm
  refine Finset.card_bij (fun y _ => s(x, y)) ?_ ?_ ?_
  · intro y hy
    have hyS : y ∈ S := hclosed x hx hy
    rw [mem_backNbrs] at hy
    simp only [Finset.mem_filter, ES, mem_edgeFinset]
    refine ⟨⟨hy.1, fun z hz => ?_⟩, ?_⟩
    · simp only [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [maxRankEndpointInj_mk]
      simp [hy.2]
  · intro y1 hy1 y2 hy2 hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, rfl⟩ | ⟨hxy, _⟩
    · rfl
    · exfalso
      have hr2 := ((mem_backNbrs G rank x y2).mp hy2).2
      rw [← hxy] at hr2
      omega
  · intro e he
    simp only [Finset.mem_filter, ES, mem_edgeFinset] at he
    induction e using Sym2.ind with | _ a b =>
    have hadj : G.Adj a b := he.1.1
    have hne_ab : rank a ≠ rank b := fun hr => hadj.ne (hinj hr)
    rw [maxRankEndpointInj_mk] at he
    rcases he with ⟨_, hmax⟩
    by_cases hlt : rank b < rank a
    · simp only [hlt, ↓reduceIte] at hmax
      subst hmax
      refine ⟨b, (mem_backNbrs G rank a b).mpr ⟨hadj, hlt⟩, rfl⟩
    · have hgt : rank a < rank b := by omega
      simp only [hlt, ↓reduceIte] at hmax
      subst hmax
      refine ⟨a, (mem_backNbrs G rank b a).mpr ⟨hadj.symm, hgt⟩, Sym2.eq_swap⟩

lemma symCount_filter_owner_eq_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2) (S : Finset V) :
    symCount ((mkSLList G rank).filter (fun e => decide (e.owner ∈ S))) =
      (S.filter (fun x => (backNbrs G rank x).card = 1)).card := by
  classical
  let L_sym : List (SEdge V) :=
    ((mkSLList G rank).filter (fun e => decide (e.owner ∈ S))).filter (fun e => e.isSym)
  have hndSL : ((mkSLList G rank).map SEdge.owner).Nodup := by
    rw [map_owner_mkSLList]
    exact mkLList_nodup_fst G rank hback
  have hsub : L_sym.Sublist (mkSLList G rank) :=
    (List.filter_sublist).trans List.filter_sublist
  have hnd_own : (L_sym.map SEdge.owner).Nodup :=
    (hsub.map SEdge.owner).nodup hndSL
  have hlen_sym : symCount ((mkSLList G rank).filter (fun e => decide (e.owner ∈ S))) =
      (L_sym.map SEdge.owner).toFinset.card := by
    unfold symCount
    change L_sym.length = _
    rw [← List.length_map SEdge.owner, list_toFinset_card_of_nodup hnd_own]
  rw [hlen_sym]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_map, L_sym, List.mem_filter, decide_eq_true_eq,
    Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨⟨he, hxS⟩, hsym⟩, rfl⟩
    exact ⟨hxS, (mkSLList_isSym_iff_card_one G rank hback he).mp hsym⟩
  · rintro ⟨hxS, hc1⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (backNbrs G rank x).card)
    obtain ⟨e, he, hown, _, _, hs1, _⟩ := mkSLList_edge_of_backNbr G rank hback hw
    exact ⟨e, ⟨⟨he, hown ▸ hxS⟩, (hs1 hc1).1⟩, hown⟩

lemma symCount_filter_owner_mod_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2) (S : Finset V) :
    symCount ((mkSLList G rank).filter (fun e => decide (e.owner ∈ S))) % 2 =
      (∑ x ∈ S, (backNbrs G rank x).card) % 2 := by
  rw [symCount_filter_owner_eq_card G rank hback S]
  have hmod_sum : (∑ x ∈ S, (backNbrs G rank x).card) % 2 =
      (∑ x ∈ S, (backNbrs G rank x).card % 2) % 2 := by
    rw [Finset.sum_nat_mod]
  rw [hmod_sum]
  have hpt : ∀ x ∈ S, (backNbrs G rank x).card % 2 =
      if (backNbrs G rank x).card = 1 then 1 else 0 := by
    intro x _
    have hle := hback x
    by_cases h1 : (backNbrs G rank x).card = 1
    · simp [h1]
    · have h02 : (backNbrs G rank x).card = 0 ∨ (backNbrs G rank x).card = 2 := by omega
      rcases h02 with h0 | h2
      · simp [h0]
      · simp [h2]
  rw [Finset.sum_congr rfl hpt]
  simp [Finset.sum_boole]

private lemma list_filter_eq_self {α : Type} (q : α → Bool) :
    ∀ (L : List α), (∀ x ∈ L, q x = true) → L.filter q = L
  | [], _ => rfl
  | a :: rest, hL => by
    simp only [List.filter_cons, hL a List.mem_cons_self, ↓reduceIte]
    rw [list_filter_eq_self q rest (fun b hb => hL b (List.mem_cons_of_mem a hb))]

theorem deg2_top_symCount_parity {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {rank : V → ℕ}
    (h24 : IsEvenDeg24 G) (hv2_indep : ∀ u v : V, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank) :
    symCount (mkSLList G rank) % 2 =
      (Finset.univ.filter (fun v : V => G.degree v = 2)).card % 2 := by
  classical
  let V2 : Finset V := Finset.univ.filter (fun v => G.degree v = 2)
  let V4 : Finset V := Finset.univ.filter (fun v => G.degree v = 4)
  have hsym_eq : symCount (mkSLList G rank) =
      symCount ((mkSLList G rank).filter (fun e => decide (e.owner ∈ V4))) := by
    unfold symCount
    congr 1
    rw [List.filter_comm]
    symm
    refine list_filter_eq_self (fun e => decide (e.owner ∈ V4))
      ((mkSLList G rank).filter SEdge.isSym) ?_
    intro e he
    rw [List.mem_filter] at he
    have hc1 := (mkSLList_isSym_iff_card_one G rank hrank.2.1 he.1).mp he.2
    have hnw2 : G.degree e.owner ≠ 2 := by
      intro h2
      have h2c := (deg2_top_v2_backNbrs_eq G h24 hv2_indep hrank h2).2
      omega
    rcases h24 e.owner with h2 | h4
    · exact False.elim (hnw2 h2)
    · simp [V4, h4]
  have hV2_eq : Finset.univ.filter (fun v : V => G.degree v = 2) = V2 := by
    ext v
    simp [V2]
  rw [hV2_eq, hsym_eq, symCount_filter_owner_mod_two G rank hrank.2.1 V4]
  have hclosedV4 : ∀ x ∈ V4, backNbrs G rank x ⊆ V4 := by
    intro x hx y hy
    have hx4 : G.degree x = 4 := (Finset.mem_filter.mp hx).2
    rw [mem_backNbrs] at hy
    rcases h24 y with hy2 | hy4
    · have := hrank.2.2 x y hx4 hy2
      omega
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy4⟩
  rw [← inducedEdgeCount_eq_sum_backNbrs G rank hrank.1 V4 hclosedV4]
  let EV4 : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ V4)
  let E24 : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ¬ ∀ z ∈ e, z ∈ V4)
  have hE_split : G.edgeFinset.card = EV4.card + E24.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [Finset.mem_union, EV4, E24, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [EV4, E24, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
  let Pairs24 : Finset (V × V) := (V2 ×ˢ Finset.univ).filter (fun p => G.Adj p.1 p.2)
  have hP_card : Pairs24.card = 2 * V2.card := by
    have hmapsP : ∀ p ∈ Pairs24, p.1 ∈ V2 := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    rw [Finset.card_eq_sum_card_fiberwise hmapsP]
    have hfib : ∀ v ∈ V2, (Pairs24.filter (fun p => p.1 = v)).card = 2 := by
      intro v hv
      have hv2 : G.degree v = 2 := (Finset.mem_filter.mp hv).2
      rw [← hv2, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpP, hpf⟩
        rw [Finset.mem_filter, Finset.mem_product] at hpP
        exact (mem_neighborFinset G v p.2).mpr (hpf ▸ hpP.2)
      · intro p1 hp1 p2 hp2 h2eq
        rw [Finset.mem_filter] at hp1 hp2
        ext <;> [exact hp1.2.trans hp2.2.symm; exact h2eq]
      · intro w hw
        rw [mem_neighborFinset] at hw
        exact ⟨(v, w), by
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨⟨hv, Finset.mem_univ w⟩, hw⟩, rfl⟩, rfl⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    ring
  have hE24_card : E24.card = 2 * V2.card := by
    rw [← hP_card]
    symm
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      have hp1_2 : G.degree p.1 = 2 := (Finset.mem_filter.mp hp.1.1).2
      simp only [E24, Finset.mem_filter, mem_edgeFinset]
      refine ⟨hp.2, fun hall => ?_⟩
      have hp1_4 : p.1 ∈ V4 := hall p.1 (by simp)
      simp only [V4, Finset.mem_filter] at hp1_4
      omega
    · intro p1 hp1 p2 hp2 hEq
      rw [Finset.mem_filter, Finset.mem_product] at hp1 hp2
      have h1_2 : G.degree p1.1 = 2 := (Finset.mem_filter.mp hp1.1.1).2
      have h2_2 : G.degree p2.1 = 2 := (Finset.mem_filter.mp hp2.1.1).2
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have h_adj : G.Adj p2.1 p1.1 := (h2 ▸ hp1.2).symm
        exact hv2_indep p2.1 p1.1 h2_2 h1_2 h_adj
    · intro e he
      simp only [E24, Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a b := he.1
      have hnot : ¬ (G.degree a = 4 ∧ G.degree b = 4) := by
        intro ⟨ha4, hb4⟩
        apply he.2
        intro z hz
        simp only [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
      rcases h24 a with ha2 | ha4
      · refine ⟨(a, b), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha2⟩, Finset.mem_univ b⟩, hadj⟩
      · rcases h24 b with hb2 | hb4
        · refine ⟨(b, a), ?_, Sym2.eq_swap⟩
          rw [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb2⟩, Finset.mem_univ a⟩, hadj.symm⟩
        · exact False.elim (hnot ⟨ha4, hb4⟩)
  have hsum_deg : ∑ v : V, G.degree v = 4 * V4.card + 2 * V2.card := by
    have hdisj : Disjoint V4 V2 := by
      rw [Finset.disjoint_left]
      intro v hv4 hv2
      simp only [V4, V2, Finset.mem_filter] at hv4 hv2
      omega
    have hunion : Finset.univ = V4 ∪ V2 := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, V4, V2, Finset.mem_filter, true_and, true_iff]
      exact (h24 v).symm
    rw [hunion, Finset.sum_union hdisj]
    have hsum4 : ∑ v ∈ V4, G.degree v = 4 * V4.card := by
      have hpt : ∀ v ∈ V4, G.degree v = 4 := fun v hv => (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
      ring
    have hsum2 : ∑ v ∈ V2, G.degree v = 2 * V2.card := by
      have hpt : ∀ v ∈ V2, G.degree v = 2 := fun v hv => (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul]
      ring
    rw [hsum4, hsum2]
  have hhand := G.sum_degrees_eq_twice_card_edges
  rw [hsum_deg, hE_split, hE24_card] at hhand
  have heq_sum : inducedEdgeCount G V4 + V2.card = 2 * V4.card := by
    change EV4.card + V2.card = 2 * V4.card
    omega
  omega

end Deg2TopOrderAndParity

section BadCompTwinC4AndNotConnected

noncomputable def compVerts {V : Type} [Fintype V] [DecidableEq V]
    (E : List (SEdge V)) (u : V) : Finset V :=
  Finset.univ.filter (fun w => @decide (InE (compOf E u) w) (Classical.propDecidable _))

private lemma inE_of_sReach_rev {V : Type} {E : List (SEdge V)} :
    ∀ {a b : V}, SReach E a b → InE E b → InE E a := by
  intro a b hr
  induction hr with
  | refl => exact fun h => h
  | @tail y z _ hst ih =>
    intro hz
    apply ih
    rcases hst with ⟨e, he, hor⟩
    rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨e, he, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr rfl⟩

lemma inE_compOf_iff {V : Type} (E : List (SEdge V)) (u w : V) :
    InE (compOf E u) w ↔ InE E u ∧ SReach E u w := by
  constructor
  · rintro ⟨e, he, hor⟩
    simp only [compOf, List.mem_filter, decide_eq_true_eq] at he
    have huE : InE E u := inE_of_sReach_rev he.2 ⟨e, he.1, Or.inl rfl⟩
    have hr_w : SReach E u w := by
      rcases hor with rfl | rfl
      · exact he.2
      · exact Relation.ReflTransGen.tail he.2 ⟨e, he.1, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨huE, hr_w⟩
  · rintro ⟨huE, hr⟩
    induction hr with
    | refl =>
      rcases huE with ⟨e, he, hor⟩
      have hr_eu : SReach E u e.u := by
        rcases hor with rfl | rfl
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
      exact ⟨e, by simp only [compOf, List.mem_filter, decide_eq_true_eq]; exact ⟨he, hr_eu⟩, hor⟩
    | @tail y z hre hst _ =>
      rcases hst with ⟨e, he, hor⟩
      have hr_eu : SReach E u e.u := by
        rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hre
        · exact Relation.ReflTransGen.tail hre ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
      have he_comp : e ∈ compOf E u := by
        simp only [compOf, List.mem_filter, decide_eq_true_eq]
        exact ⟨he, hr_eu⟩
      rcases hor with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨e, he_comp, Or.inr rfl⟩
      · exact ⟨e, he_comp, Or.inl rfl⟩

lemma mem_compVerts_iff {V : Type} [Fintype V] [DecidableEq V]
    (E : List (SEdge V)) (u w : V) :
    w ∈ compVerts E u ↔ InE E u ∧ SReach E u w := by
  simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  exact inE_compOf_iff E u w

lemma compVerts_eq_of_mem {V : Type} [Fintype V] [DecidableEq V]
    {E : List (SEdge V)} {u1 u2 p : V}
    (hp1 : p ∈ compVerts E u1) (hp2 : p ∈ compVerts E u2) :
    compVerts E u1 = compVerts E u2 := by
  rw [mem_compVerts_iff] at hp1 hp2
  ext w
  rw [mem_compVerts_iff, mem_compVerts_iff]
  have hu12 : SReach E u1 u2 := Relation.ReflTransGen.trans hp1.2 (sReach_symm hp2.2)
  exact ⟨fun ⟨_, h⟩ => ⟨hp2.1, Relation.ReflTransGen.trans (sReach_symm hu12) h⟩,
         fun ⟨_, h⟩ => ⟨hp1.1, Relation.ReflTransGen.trans hu12 h⟩⟩

lemma compOf_eq_of_compVerts_eq {V : Type} [Fintype V] [DecidableEq V]
    {E : List (SEdge V)} {u1 u2 : V} (hu1 : InE E u1)
    (heq : compVerts E u1 = compVerts E u2) :
    compOf E u1 = compOf E u2 := by
  have hu1_mem : u1 ∈ compVerts E u2 := by
    rw [← heq, mem_compVerts_iff]
    exact ⟨hu1, Relation.ReflTransGen.refl⟩
  rw [mem_compVerts_iff] at hu1_mem
  unfold compOf
  refine List.filter_congr fun e _ => ?_
  simp only [decide_eq_decide]
  exact ⟨fun h => Relation.ReflTransGen.trans hu1_mem.2 h,
         fun h => Relation.ReflTransGen.trans (sReach_symm hu1_mem.2) h⟩

private lemma cedge_spec_deg2_pin {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) (M : Finset V)
    (h24 : IsEvenDeg24 G) (hv2_indep : ∀ u v : V, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank)
    {C : List (CSEdge V)} (hcol : IsColoredOf C ((mkSLList G rank).map (flipSym M)))
    (hndC : (C.map CSEdge.owner).Nodup)
    {x : V} (hxM : x ∈ M) (hx2 : G.degree x = 2) :
    ∃ a : Fin 2, ∀ y ∈ backNbrs G rank x, sColor C rank s(x, y) = a := by
  have hcard2 := (deg2_top_v2_backNbrs_eq G h24 hv2_indep hrank hx2).2
  obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < (backNbrs G rank x).card)
  obtain ⟨c, hcC, hown, _, hbr⟩ := cedge_spec_of_flipSym G rank M hrank.2.1 hcol hy0
  have hspec : backNbrs G rank x = {c.u, c.v} ∧ c.isSym = true := by
    rcases hbr with (⟨_, hs, _⟩ | ⟨_, hs, _⟩) | ⟨hs, hm⟩
    · exfalso; rw [hs] at hcard2; simp at hcard2
    · exfalso; rw [hs] at hcard2; simp at hcard2
    · exact ⟨hs, by simpa [hxM] using hm⟩
  refine ⟨boolToFin2 c.cu, fun y hy => ?_⟩
  have hlt : rank y < rank x := ((mem_backNbrs G rank x y).mp hy).2
  rw [sColor_lt C rank hlt]
  have hc_find : C.find? (fun p => decide (p.owner = x)) = some c := by
    rw [← hown]
    exact find_cowner_eq_some C c hndC hcC
  unfold dirSColor
  rw [hc_find]
  dsimp only
  have hcv : c.cv = c.cu := by simp [CSEdge.cv, hspec.2]
  split <;> simp [hcv]

theorem hasTwoLF_of_deg2_top_all_bad_twinc4 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {rank : V → ℕ}
    (h24 : IsEvenDeg24 G) (hv2_indep : ∀ u v : V, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank)
    (M : Finset V)
    (hM_twin : ∀ x ∈ M, G.degree x = 2 ∧
      ∃ x2 : V, x2 ∉ M ∧ G.degree x2 = 2 ∧ G.neighborFinset x2 = G.neighborFinset x)
    (hnb : NoBadCompList (fun w : V => G.degree w < 4) ((mkSLList G rank).map (flipSym M))) :
    HasTwoLF G := by
  obtain ⟨C, hcol, hbal⟩ :=
    exists_signed_balance (fun w : V => G.degree w < 4) ((mkSLList G rank).map (flipSym M)) hnb
  have hndSL : (((mkSLList G rank).map (flipSym M)).map SEdge.owner).Nodup := by
    rw [List.map_map]
    change ((mkSLList G rank).map SEdge.owner).Nodup
    rw [map_owner_mkSLList]
    exact mkLList_nodup_fst G rank hrank.2.1
  have hndC : (C.map CSEdge.owner).Nodup := IsColoredOf.nodup_owner hcol hndSL
  have hMb : ∀ x ∈ M, (backNbrs G rank x).card = 2 := fun x hx =>
    (deg2_top_v2_backNbrs_eq G h24 hv2_indep hrank (hM_twin x hx).1).2
  have hΔ : ∀ v : V, G.degree v ≤ 4 := fun v => by
    rcases h24 v with h2 | h4 <;> omega
  have hcnt : ∀ c ∈ C, c.owner ∈ M → cntCol C c.owner c.cu = 0 := by
    intro c _ hcm
    have hc2 : G.degree c.owner = 2 := (hM_twin c.owner hcm).1
    have hnot_in : ¬ InE (mkSLList G rank) c.owner := fun hin => by
      have hc4 := deg2_top_inE_deg4 G h24 hv2_indep hrank hin
      omega
    have hnot_flip : ¬ InE ((mkSLList G rank).map (flipSym M)) c.owner :=
      (inE_map_flipSym M (mkSLList G rank) c.owner).not.mpr hnot_in
    exact (cdeg_zero_of_not_inE hcol hnot_flip).2.2 c.cu
  have hdeg2 : ∀ i : Fin 2, ∀ w : V, (colorClassV G (sColor C rank) i).degree w ≤ 2 :=
    sColor_degree_le_two_pin G rank M hrank.1 hrank.2.1 hΔ hcol hMb
      (fun w _ => hbal w) hcnt
  have hopp : ∀ x : V, x ∉ M → ∀ y1 y2 : V, y1 ≠ y2 →
      y1 ∈ backNbrs G rank x → y2 ∈ backNbrs G rank x →
      sColor C rank s(x, y1) ≠ sColor C rank s(x, y2) :=
    fun x hxM y1 y2 hne hy1 hy2 =>
      sColor_opp_of_backNbrs_off_M G rank M hrank.2.1 hcol hndC hxM hne hy1 hy2
  refine hasTwoLF_of_pin_forest_twin_or_escape G rank M (sColor C rank) hrank.1 hdeg2 hopp ?_
  intro x hxM
  obtain ⟨hx2, x2, hx2M, hx2_deg, hx2_nbr⟩ := hM_twin x hxM
  obtain ⟨a, ha_col⟩ := cedge_spec_deg2_pin G rank M h24 hv2_indep hrank hcol hndC hxM hx2
  refine ⟨a, ha_col, Or.inr (Or.inr ⟨x2, hx2M, hx2, hx2_deg, ?_, hMb x hxM⟩)⟩
  rw [(deg2_top_v2_backNbrs_eq G h24 hv2_indep hrank hx2).1,
      (deg2_top_v2_backNbrs_eq G h24 hv2_indep hrank hx2_deg).1]
  exact hx2_nbr

def HasTwinC4In {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∃ p w v1 v2 : V,
    p ∈ S ∧ G.degree p = 4 ∧ G.degree w = 4 ∧ G.degree v1 = 2 ∧ G.degree v2 = 2 ∧
    G.Adj p v1 ∧ G.Adj w v1 ∧ G.Adj p v2 ∧ G.Adj w v2 ∧ v1 ≠ v2 ∧ p ≠ w

noncomputable def chosenTwinV1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Option V := by
  classical
  exact if h : HasTwinC4In G S then
    some (Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
  else none

lemma chosenTwinV1_spec {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V}
    (hx : chosenTwinV1 G S = some x) :
    ∃ p w v2 : V, p ∈ S ∧ G.degree p = 4 ∧ G.degree w = 4 ∧ G.degree x = 2 ∧ G.degree v2 = 2 ∧
      G.Adj p x ∧ G.Adj w x ∧ G.Adj p v2 ∧ G.Adj w v2 ∧ x ≠ v2 ∧ p ≠ w := by
  classical
  unfold chosenTwinV1 at hx
  split_ifs at hx with h
  · have hEq : x = Classical.choose (Classical.choose_spec (Classical.choose_spec h)) :=
      (Option.some.inj hx).symm
    subst hEq
    exact ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))),
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))⟩

lemma twinC4_edge_in_mkSLList {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {rank : V → ℕ}
    (h24 : IsEvenDeg24 G) (hv2_indep : ∀ u v : V, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank)
    {p w v : V} (hv2 : G.degree v = 2) (hpv : G.Adj p v) (hwv : G.Adj w v) (hpw : p ≠ w) :
    ∃ e ∈ mkSLList G rank, e.owner = v ∧
      ((e.u = p ∧ e.v = w) ∨ (e.u = w ∧ e.v = p)) ∧ e.isSym = false := by
  have hbn_eq := (deg2_top_v2_backNbrs_eq G h24 hv2_indep hrank hv2).1
  have hbn_c := (deg2_top_v2_backNbrs_eq G h24 hv2_indep hrank hv2).2
  have hp_bn : p ∈ backNbrs G rank v := by rw [hbn_eq, mem_neighborFinset]; exact hpv.symm
  have hw_bn : w ∈ backNbrs G rank v := by rw [hbn_eq, mem_neighborFinset]; exact hwv.symm
  obtain ⟨e1, he1, hown1, _, hor1, _, hf1⟩ := mkSLList_edge_of_backNbr G rank hrank.2.1 hp_bn
  obtain ⟨e2, he2, hown2, _, hor2, _, _⟩ := mkSLList_edge_of_backNbr G rank hrank.2.1 hw_bn
  have hnd : ((mkSLList G rank).map SEdge.owner).Nodup := by
    rw [map_owner_mkSLList]
    exact mkLList_nodup_fst G rank hrank.2.1
  have heq : e2 = e1 := eq_of_nodup_map SEdge.owner hnd he2 he1 (hown2.trans hown1.symm)
  rw [heq] at hor2
  refine ⟨e1, he1, hown1, ?_, hf1 hbn_c⟩
  rcases hor1 with hu1 | hv1 <;> rcases hor2 with hu2 | hv2'
  · exact False.elim (hpw (hu1.symm.trans hu2))
  · exact Or.inl ⟨hu1, hv2'⟩
  · exact Or.inr ⟨hu2, hv1⟩
  · exact False.elim (hpw (hv1.symm.trans hv2'))

lemma twinC4_neighborFinset_pair {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v p w : V} (hv2 : G.degree v = 2)
    (hpv : G.Adj p v) (hwv : G.Adj w v) (hpw : p ≠ w) :
    G.neighborFinset v = {p, w} := by
  have hsub : ({p, w} : Finset V) ⊆ G.neighborFinset v := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> rw [mem_neighborFinset] <;> [exact hpv.symm; exact hwv.symm]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_pair hpw, SimpleGraph.card_neighborFinset_eq_degree, hv2]

private lemma compOf_map_flipSym {V : Type} [DecidableEq V] (M : Finset V) (L : List (SEdge V)) (u : V) :
    compOf (L.map (flipSym M)) u = (compOf L u).map (flipSym M) := by
  unfold compOf
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun e _ => ?_
  by_cases h1 : SReach (L.map (flipSym M)) u (flipSym M e).u <;>
    by_cases h2 : SReach L u e.u <;>
    simp only [flipSym_u] at h1
  · simp [h1, h2]
  · exfalso; exact h2 ((sReach_map_flipSym M L u e.u).mp h1)
  · exfalso; exact h1 ((sReach_map_flipSym M L u e.u).mpr h2)
  · simp [h1, h2]

def IsBadCompSet {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) (S : Finset V) : Prop :=
  ∃ u : V, InE (mkSLList G rank) u ∧ S = compVerts (mkSLList G rank) u ∧
    symCount (compOf (mkSLList G rank) u) % 2 = 1

theorem hasTwoLF_of_deg2_top_each_bad_comp_has_twinc4 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {rank : V → ℕ}
    (h24 : IsEvenDeg24 G) (hv2_indep : ∀ u v : V, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank)
    (hbad_tc4 : ∀ u : V, InE (mkSLList G rank) u →
      symCount (compOf (mkSLList G rank) u) % 2 = 1 →
      HasTwinC4In G (compVerts (mkSLList G rank) u)) :
    HasTwoLF G := by
  classical
  let L := mkSLList G rank
  let M : Finset V := Finset.univ.filter (fun x : V =>
    ∃ S : Finset V, IsBadCompSet G rank S ∧ chosenTwinV1 G S = some x)
  have hS_unique : ∀ {S1 S2 : Finset V} {p : V},
      IsBadCompSet G rank S1 → IsBadCompSet G rank S2 → p ∈ S1 → p ∈ S2 → S1 = S2 := by
    rintro S1 S2 p ⟨u1, _, rfl, _⟩ ⟨u2, _, rfl, _⟩ hp1 hp2
    exact compVerts_eq_of_mem hp1 hp2
  have hM_twin : ∀ x ∈ M, G.degree x = 2 ∧
      ∃ x2 : V, x2 ∉ M ∧ G.degree x2 = 2 ∧ G.neighborFinset x2 = G.neighborFinset x := by
    intro x hxM
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hxM
    rcases hxM with ⟨S, hS_bad, hx_eq⟩
    obtain ⟨p, w, v2, hpS, _, _, hx2, hv2, hpx, hwx, hpv2, hwv2, hxv2, hpw⟩ :=
      chosenTwinV1_spec G S hx_eq
    refine ⟨hx2, v2, ?_, hv2, ?_⟩
    · intro hv2M
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hv2M
      rcases hv2M with ⟨S', hS'_bad, hv2_eq⟩
      obtain ⟨p', _, _, hp'S', _, _, _, _, hp'v2, _, _, _, _, _⟩ :=
        chosenTwinV1_spec G S' hv2_eq
      have hnb_eq : G.neighborFinset v2 = {p, w} :=
        twinC4_neighborFinset_pair G hv2 hpv2 hwv2 hpw
      have hp'_mem : p' ∈ ({p, w} : Finset V) := by
        rw [← hnb_eq, mem_neighborFinset]; exact hp'v2.symm
      obtain ⟨e, he, _, hor_pw, _⟩ :=
        twinC4_edge_in_mkSLList G h24 hv2_indep hrank hv2 hpv2 hwv2 hpw
      rcases hS_bad with ⟨u, huL, hS_eq0, hodd0⟩
      rw [hS_eq0] at hpS hx_eq
      have hp_cw : p ∈ compVerts L u := hpS
      rw [mem_compVerts_iff] at hp_cw
      have hw_reach : SReach L u w := by
        rcases hor_pw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Relation.ReflTransGen.tail hp_cw.2 ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
        · exact Relation.ReflTransGen.tail hp_cw.2 ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
      have hwS : w ∈ compVerts L u := (mem_compVerts_iff L u w).mpr ⟨hp_cw.1, hw_reach⟩
      have hp'_in_S : p' ∈ compVerts L u := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp'_mem
        rcases hp'_mem with rfl | rfl <;> [exact hpS; exact hwS]
      have hS_eq : compVerts L u = S' :=
        hS_unique ⟨u, huL, rfl, hodd0⟩ hS'_bad hp'_in_S hp'S'
      rw [hS_eq, hv2_eq] at hx_eq
      exact hxv2 (Option.some.inj hx_eq).symm
    · rw [twinC4_neighborFinset_pair G hx2 hpx hwx hpw,
          twinC4_neighborFinset_pair G hv2 hpv2 hwv2 hpw]
  have hnb : NoBadCompList (fun w : V => G.degree w < 4) (L.map (flipSym M)) := by
    intro u hu_flip
    have huL : InE L u := (inE_map_flipSym M L u).mp hu_flip
    right
    rw [compOf_map_flipSym]
    have hndL : (L.map SEdge.owner).Nodup := by
      change ((mkSLList G rank).map SEdge.owner).Nodup
      rw [map_owner_mkSLList]
      exact mkLList_nodup_fst G rank hrank.2.1
    have hsubK : compOf L u ⊆ L := fun e he => (List.mem_filter.mp he).1
    have hnd_subK : ((compOf L u).map SEdge.owner).Nodup :=
      ((List.filter_sublist).map SEdge.owner).nodup hndL
    have hnd_K : (compOf L u).Nodup := List.Nodup.of_map SEdge.owner hnd_subK
    have hf_sym : ∀ e ∈ compOf L u, e.owner ∈ M → e.isSym = false := by
      intro e he hownM
      have hc2 : G.degree e.owner = 2 := (hM_twin e.owner hownM).1
      exact mkSLList_back2_isSym_false G rank hrank.2.1 (hsubK he)
        (deg2_top_v2_backNbrs_eq G h24 hv2_indep hrank hc2).2
    rw [symCount_map_flipSym M (compOf L u) hf_sym]
    have h_owner_mem_comp : ∀ {e : SEdge V}, e ∈ compOf L u → e.owner ∈ M →
        ∃ S : Finset V, IsBadCompSet G rank S ∧ S = compVerts L u ∧ chosenTwinV1 G S = some e.owner := by
      intro e he hownM
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hownM
      rcases hownM with ⟨S, hS_bad, he_eq⟩
      obtain ⟨p, w, _, hpS, _, _, hx2, _, hpx, hwx, _, _, _, hpw⟩ :=
        chosenTwinV1_spec G S he_eq
      obtain ⟨e', he', hown', hor_pw, _⟩ :=
        twinC4_edge_in_mkSLList G h24 hv2_indep hrank hx2 hpx hwx hpw
      have he_eq' : e = e' := eq_of_nodup_map SEdge.owner hndL (hsubK he) he' hown'.symm
      have he'K : e' ∈ compOf L u := he_eq' ▸ he
      have hp_comp : p ∈ compVerts L u := by
        rw [mem_compVerts_iff]
        refine ⟨huL, ?_⟩
        have he_f := (List.mem_filter.mp he'K)
        simp only [decide_eq_true_eq] at he_f
        rcases hor_pw with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact he_f.2
        · exact Relation.ReflTransGen.tail he_f.2 ⟨e', he', Or.inl ⟨rfl, rfl⟩⟩
      rcases hS_bad with ⟨u0, hu0, rfl, hodd0⟩
      have hS_eq : compVerts L u0 = compVerts L u := compVerts_eq_of_mem hpS hp_comp
      exact ⟨compVerts L u0, ⟨u0, hu0, rfl, hodd0⟩, hS_eq, he_eq⟩
    by_cases hodd : symCount (compOf L u) % 2 = 1
    · have hS_bad : IsBadCompSet G rank (compVerts L u) := ⟨u, huL, rfl, hodd⟩
      have htc4 : HasTwinC4In G (compVerts L u) := hbad_tc4 u huL hodd
      have hch_ne : chosenTwinV1 G (compVerts L u) ≠ none := by
        unfold chosenTwinV1
        rw [dif_pos htc4]
        simp
      obtain ⟨v1, hv1_eq⟩ := Option.ne_none_iff_exists'.mp hch_ne
      obtain ⟨p, w, _, hpS, _, _, hv1_2, _, hpv1, hwv1, _, _, _, hpw⟩ :=
        chosenTwinV1_spec G (compVerts L u) hv1_eq
      obtain ⟨e1, he1L, hown1, hor_pw1, _⟩ :=
        twinC4_edge_in_mkSLList G h24 hv2_indep hrank hv1_2 hpv1 hwv1 hpw
      have hp_in_K : InE (compOf L u) p := by
        have := hpS
        simp only [compVerts, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at this
        exact this
      have he1K : e1 ∈ compOf L u := by
        refine mem_compOf_of_inE_endpoint L u he1L ?_
        rcases hor_pw1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact Or.inl hp_in_K; exact Or.inr hp_in_K]
      have hv1M : v1 ∈ M := by
        simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨compVerts L u, hS_bad, hv1_eq⟩
      let F := (compOf L u).filter (fun e => decide (e.owner ∈ M))
      have hnd_F : F.Nodup := List.Nodup.filter _ hnd_K
      have hF_toF : F.toFinset = {e1} := by
        ext e
        simp only [List.mem_toFinset, F, List.mem_filter, decide_eq_true_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨heK, heM⟩
          obtain ⟨S, _, hS_eq, he_eq⟩ := h_owner_mem_comp heK heM
          rw [hS_eq, hv1_eq] at he_eq
          have he_own : e.owner = e1.owner := (Option.some.inj he_eq).symm.trans hown1.symm
          exact eq_of_nodup_map SEdge.owner hnd_subK heK he1K he_own
        · rintro rfl
          exact ⟨he1K, hown1 ▸ hv1M⟩
      have hF_len : F.length = 1 := by
        rw [← list_toFinset_card_of_nodup hnd_F, hF_toF, Finset.card_singleton]
      change (symCount (compOf L u) + F.length) % 2 = 0
      omega
    · have hF_nil : (compOf L u).filter (fun e => decide (e.owner ∈ M)) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro e heF
        rw [List.mem_filter, decide_eq_true_eq] at heF
        obtain ⟨S, hS_bad, hS_eq, _⟩ := h_owner_mem_comp heF.1 heF.2
        rcases hS_bad with ⟨u', hu'L, hS'_eq, hodd'⟩
        have hce : compOf L u' = compOf L u :=
          compOf_eq_of_compVerts_eq hu'L (hS'_eq.symm.trans hS_eq)
        rw [hce] at hodd'
        omega
      rw [hF_nil, List.length_nil, add_zero]
      omega
  exact hasTwoLF_of_deg2_top_all_bad_twinc4 G h24 hv2_indep hrank M hM_twin hnb

theorem min_evenDeg24_exists_bad_comp_no_twinc4 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) {rank : Fin n → ℕ} (hrank : IsDeg2TopRank G rank) :
    ∃ u : Fin n, InE (mkSLList G rank) u ∧
      symCount (compOf (mkSLList G rank) u) % 2 = 1 ∧
      ¬ HasTwinC4In G (compVerts (mkSLList G rank) u) := by
  by_contra hno
  push Not at hno
  have hv2_indep := min_evenDeg24_deg2_indep G hmin
  exact hmin.2.2.1 (hasTwoLF_of_deg2_top_each_bad_comp_has_twinc4 G hmin.2.1 hv2_indep hrank hno)

theorem min_evenDeg24_L_not_connected {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) {rank : Fin n → ℕ} (hrank : IsDeg2TopRank G rank) :
    ¬ SConnected (mkSLList G rank) := by
  intro hconn
  have hv2_indep := min_evenDeg24_deg2_indep G hmin
  obtain ⟨u, huL, _, hno_tc4⟩ := min_evenDeg24_exists_bad_comp_no_twinc4 G hmin hrank
  obtain ⟨p, w, v1, v2, hp4, hw4, hv1_2, hv2_2, hpv1, hwv1, hpv2, hwv2, h12, hpw, _⟩ :=
    exists_pivot_twinC4_of_min_evenDeg24 G hmin
  obtain ⟨e, heL, _, hor_pw, _⟩ :=
    twinC4_edge_in_mkSLList G hmin.2.1 hv2_indep hrank hv1_2 hpv1 hwv1 hpw
  have hpL : InE (mkSLList G rank) p := by
    refine ⟨e, heL, ?_⟩
    rcases hor_pw with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hp_in_S : p ∈ compVerts (mkSLList G rank) u := by
    rw [mem_compVerts_iff]
    exact ⟨huL, hconn u p huL hpL⟩
  exact hno_tc4 ⟨p, w, v1, v2, hp_in_S, hp4, hw4, hv1_2, hv2_2, hpv1, hwv1, hpv2, hwv2, h12, hpw⟩

end BadCompTwinC4AndNotConnected

section SourceBadEPlusOdd

def IsSourceLComp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) (K : Finset V) : Prop :=
  2 ≤ K.card ∧
  (∀ v ∈ K, InE (mkSLList G rank) v) ∧
  (∀ v ∈ K, ∀ w : V, SReach (mkSLList G rank) v w → w ∈ K) ∧
  (∀ v ∈ K, backNbrs G rank v ⊆ K)

def sourceEPlus {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) (K : Finset V) : Finset V :=
  Finset.univ.filter (fun x => x ∉ K ∧ (backNbrs G rank x).card = 2 ∧ backNbrs G rank x ⊆ K)

theorem source_comp_edge_add_eplus_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {rank : V → ℕ}
    (h24 : IsEvenDeg24 G) (hv2_indep : ∀ u v : V, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank)
    {K : Finset V} (hsrc : IsSourceLComp G rank K) :
    inducedEdgeCount G K + (sourceEPlus G rank K).card = 2 * K.card := by
  classical
  let L := mkSLList G rank
  let PairsK : Finset (V × V) := (K ×ˢ Finset.univ).filter (fun p => G.Adj p.1 p.2)
  let PairsIn : Finset (V × V) := PairsK.filter (fun p => p.2 ∈ K)
  let PairsOut : Finset (V × V) := PairsK.filter (fun p => p.2 ∉ K)
  have hP_split : PairsK.card = PairsIn.card + PairsOut.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext p
      simp only [Finset.mem_union, PairsIn, PairsOut, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [PairsIn, PairsOut, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
  have hP_card : PairsK.card = 4 * K.card := by
    have hmaps : ∀ p ∈ PairsK, p.1 ∈ K := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ v ∈ K, (PairsK.filter (fun p => p.1 = v)).card = 4 := by
      intro v hv
      have hv4 : G.degree v = 4 := deg2_top_inE_deg4 G h24 hv2_indep hrank (hsrc.2.1 v hv)
      rw [← hv4, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rcases hp with ⟨hpK, hpf⟩
        rw [Finset.mem_filter, Finset.mem_product] at hpK
        exact (mem_neighborFinset G v p.2).mpr (hpf ▸ hpK.2)
      · intro p1 hp1 p2 hp2 h2eq
        rw [Finset.mem_filter] at hp1 hp2
        ext <;> [exact hp1.2.trans hp2.2.symm; exact h2eq]
      · intro w hw
        rw [mem_neighborFinset] at hw
        refine ⟨(v, w), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hv, Finset.mem_univ w⟩, hw⟩, rfl⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    ring
  have hIn_card : PairsIn.card = 2 * inducedEdgeCount G K := by
    let EK : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ K)
    have hmaps : ∀ p ∈ PairsIn, s(p.1, p.2) ∈ EK := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp with ⟨hpK, hp2K⟩
      rw [Finset.mem_filter, Finset.mem_product] at hpK
      simp only [EK, Finset.mem_filter, mem_edgeFinset]
      refine ⟨hpK.2, fun z hz => ?_⟩
      simp only [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> [exact hpK.1.1; exact hp2K]
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ e ∈ EK, (PairsIn.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
      intro e he
      simp only [EK, Finset.mem_filter, mem_edgeFinset] at he
      induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a b := he.1
      have haK : a ∈ K := he.2 a (by simp)
      have hbK : b ∈ K := he.2 b (by simp)
      have hab : a ≠ b := hadj.ne
      have heq_set : PairsIn.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext p
        simp only [Finset.mem_filter, PairsIn, PairsK, Finset.mem_product, Finset.mem_univ,
          and_true, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.ext_iff]
        constructor
        · rintro ⟨_, hEq⟩
          exact hEq
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨haK, hadj⟩, hbK⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨hbK, hadj.symm⟩, haK⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [heq_set, Finset.card_pair]
      intro hEq
      exact hab (congrArg Prod.fst hEq)
    change ∑ e ∈ EK, (PairsIn.filter (fun p => s(p.1, p.2) = e)).card = 2 * EK.card
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    ring
  have hOut_card : PairsOut.card = 2 * (sourceEPlus G rank K).card := by
    have hmaps : ∀ p ∈ PairsOut, p.2 ∈ sourceEPlus G rank K := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rcases hp with ⟨hpK, hw_notK⟩
      rw [Finset.mem_filter, Finset.mem_product] at hpK
      have hvK : p.1 ∈ K := hpK.1.1
      have hvw : G.Adj p.1 p.2 := hpK.2
      have hne_rk : rank p.1 ≠ rank p.2 := fun h => hvw.ne (hrank.1 h)
      have hv_lt_w : rank p.1 < rank p.2 := by
        by_contra hnot
        have hlt_v : rank p.2 < rank p.1 := by omega
        exact hw_notK (hsrc.2.2.2 p.1 hvK ((mem_backNbrs G rank p.1 p.2).mpr ⟨hvw, hlt_v⟩))
      have hv_bn : p.1 ∈ backNbrs G rank p.2 := (mem_backNbrs G rank p.2 p.1).mpr ⟨hvw.symm, hv_lt_w⟩
      have hc_pos : 1 ≤ (backNbrs G rank p.2).card := Finset.card_pos.mpr ⟨p.1, hv_bn⟩
      have hc_le : (backNbrs G rank p.2).card ≤ 2 := hrank.2.1 p.2
      have hc_eq2 : (backNbrs G rank p.2).card = 2 := by
        by_contra hne2
        have hc1 : (backNbrs G rank p.2).card = 1 := by omega
        obtain ⟨e, heL, _, _, _, hs1, _⟩ := mkSLList_edge_of_backNbr G rank hrank.2.1 hv_bn
        have hpair1 := (hs1 hc1).2
        have hr_vw : SReach L p.1 p.2 := by
          rcases hpair1 with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · exact Relation.ReflTransGen.single ⟨e, heL, Or.inr ⟨hv, hu⟩⟩
          · exact Relation.ReflTransGen.single ⟨e, heL, Or.inl ⟨hu, hv⟩⟩
        exact hw_notK (hsrc.2.2.1 p.1 hvK p.2 hr_vw)
      have hbn_sub : backNbrs G rank p.2 ⊆ K := by
        intro y hy
        by_cases hyv : y = p.1
        · subst hyv; exact hvK
        · obtain ⟨e1, he1L, hown1, _, hor1, _, _⟩ :=
            mkSLList_edge_of_backNbr G rank hrank.2.1 hv_bn
          obtain ⟨e2, he2L, hown2, _, hor2, _, _⟩ :=
            mkSLList_edge_of_backNbr G rank hrank.2.1 hy
          have hndL : (L.map SEdge.owner).Nodup := by
            change ((mkSLList G rank).map SEdge.owner).Nodup
            rw [map_owner_mkSLList]
            exact mkLList_nodup_fst G rank hrank.2.1
          have heq : e2 = e1 := eq_of_nodup_map SEdge.owner hndL he2L he1L (hown2.trans hown1.symm)
          rw [heq] at hor2
          have hr_vy : SReach L p.1 y := by
            rcases hor1 with hu1 | hv1 <;> rcases hor2 with hu2 | hv2'
            · rw [← hu1, ← hu2]; exact Relation.ReflTransGen.refl
            · exact Relation.ReflTransGen.single ⟨e1, he1L, Or.inl ⟨hu1, hv2'⟩⟩
            · exact Relation.ReflTransGen.single ⟨e1, he1L, Or.inr ⟨hv1, hu2⟩⟩
            · rw [← hv1, ← hv2']; exact Relation.ReflTransGen.refl
          exact hsrc.2.2.1 p.1 hvK y hr_vy
      simp only [sourceEPlus, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hw_notK, hc_eq2, hbn_sub⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ x ∈ sourceEPlus G rank K, (PairsOut.filter (fun p => p.2 = x)).card = 2 := by
      intro x hx
      simp only [sourceEPlus, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [← hx.2.1]
      symm
      refine Finset.card_bij (fun v _ => (v, x)) ?_ ?_ ?_
      · intro v hv
        have hvK : v ∈ K := hx.2.2 hv
        rw [mem_backNbrs] at hv
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨⟨hvK, Finset.mem_univ x⟩, hv.1.symm⟩, hx.1⟩, rfl⟩
      · intro v1 _ v2 _ hEq
        exact congrArg Prod.fst hEq
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨⟨⟨hp1K, _⟩, hadj⟩, _⟩, hpx⟩
        subst hpx
        refine ⟨p.1, (mem_backNbrs G rank p.2 p.1).mpr ⟨hadj.symm, ?_⟩, rfl⟩
        by_contra hnot
        have hne_rk : rank p.1 ≠ rank p.2 := fun h => hadj.ne (hrank.1 h)
        have hlt_v : rank p.2 < rank p.1 := by omega
        exact hx.1 (hsrc.2.2.2 p.1 hp1K ((mem_backNbrs G rank p.1 p.2).mpr ⟨hadj, hlt_v⟩))
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    ring
  omega

theorem source_bad_comp_eplus_ge_three_odd {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {rank : V → ℕ}
    (hdeg : IsDegenerateV G 2) (h24 : IsEvenDeg24 G)
    (hv2_indep : ∀ u v : V, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank)
    {K : Finset V} (hsrc : IsSourceLComp G rank K) :
    3 ≤ (sourceEPlus G rank K).card ∧
    (symCount ((mkSLList G rank).filter (fun e => decide (e.u ∈ K))) % 2 = 1 →
      inducedEdgeCount G K % 2 = 1 ∧ (sourceEPlus G rank K).card % 2 = 1) := by
  have hsum := source_comp_edge_add_eplus_eq G h24 hv2_indep hrank hsrc
  have hsp : inducedEdgeCount G K ≤ 2 * K.card - 3 :=
    isSparse23V_of_isDegenerateV_two hdeg K hsrc.1
  have hK2 := hsrc.1
  have hge3 : 3 ≤ (sourceEPlus G rank K).card := by omega
  refine ⟨hge3, fun hsym_odd => ?_⟩
  have hsym_eq : symCount ((mkSLList G rank).filter (fun e => decide (e.u ∈ K))) =
      symCount ((mkSLList G rank).filter (fun e => decide (e.owner ∈ K))) := by
    unfold symCount
    congr 1
    rw [list_filter_filter_eq, list_filter_filter_eq]
    refine List.filter_congr fun e he => ?_
    cases hsym : e.isSym
    · simp
    · simp only [Bool.and_true, decide_eq_decide]
      have hc1 := (mkSLList_isSym_iff_card_one G rank hrank.2.1 he).mp hsym
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (backNbrs G rank e.owner).card)
      obtain ⟨e', he', hown', _, _, hs1, _⟩ := mkSLList_edge_of_backNbr G rank hrank.2.1 hw
      have hnd : ((mkSLList G rank).map SEdge.owner).Nodup := by
        rw [map_owner_mkSLList]
        exact mkLList_nodup_fst G rank hrank.2.1
      have heq : e = e' := eq_of_nodup_map SEdge.owner hnd he he' hown'.symm
      rw [heq]
      have hpair := (hs1 hc1).2
      rcases hpair with ⟨hu, _⟩ | ⟨hv, _⟩
      · rw [hu, hown']
      · have hr_uv : SReach (mkSLList G rank) e'.u e'.v :=
          Relation.ReflTransGen.single ⟨e', he', Or.inl ⟨rfl, rfl⟩⟩
        rw [hown', ← hv]
        exact ⟨fun huK => hsrc.2.2.1 e'.u huK e'.v hr_uv,
               fun hvK => hsrc.2.2.1 e'.v hvK e'.u (sReach_symm hr_uv)⟩
  rw [hsym_eq, symCount_filter_owner_mod_two G rank hrank.2.1 K] at hsym_odd
  rw [← inducedEdgeCount_eq_sum_backNbrs G rank hrank.1 K hsrc.2.2.2] at hsym_odd
  exact ⟨hsym_odd, by omega⟩

theorem source_comp_eplus_eq_three_maximal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {rank : V → ℕ}
    (h24 : IsEvenDeg24 G) (hv2_indep : ∀ u v : V, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank)
    {K : Finset V} (hsrc : IsSourceLComp G rank K)
    (h3 : (sourceEPlus G rank K).card = 3) :
    inducedEdgeCount G K = 2 * K.card - 3 := by
  have hsum := source_comp_edge_add_eplus_eq G h24 hv2_indep hrank hsrc
  have hK2 := hsrc.1
  omega

end SourceBadEPlusOdd

end Arxiv200706066Even24PinTwinCore
