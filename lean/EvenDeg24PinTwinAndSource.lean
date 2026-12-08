import OMAStatements.S_arxiv_2007_06066
import EvenDeg24PinTwinAndSource_core

/-!
Bridge exports on `Fin n` for `EvenDeg24PinTwinAndSource_core`:
1. `twin_pair_pin_not_maxRank_fin`
2. `twinc4_pin_not_on_mono_cycle_fin`
3. `hasTwoLF_of_pin_forest_twin_or_escape_fin`
4. `exists_deg2_top_rank_fin`
5. `deg2_top_symCount_parity_fin`
6. `hasTwoLF_of_deg2_top_each_bad_comp_has_twinc4_fin`
7. `min_evenDeg24_exists_bad_comp_no_twinc4_fin`
8. `min_evenDeg24_L_not_connected_fin`
9. `source_comp_edge_add_eplus_eq_fin`
10. `source_bad_comp_eplus_ge_three_odd_fin`
11. `source_comp_eplus_eq_three_maximal_fin`
-/

namespace Arxiv200706066Even24PinTwin

open SimpleGraph OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066BipCore
  Arxiv200706066ZeroBadCore Arxiv200706066Sparse23Core Arxiv200706066MinElimCore
  Arxiv200706066Even24MinCECore Arxiv200706066Even24PinTwinCore

theorem twin_pair_pin_not_maxRank_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rank : Fin n → ℕ) (hinj : Function.Injective rank) (c : Sym2 (Fin n) → Fin 2)
    (hdeg2 : ∀ i : Fin 2, ∀ w : Fin n, (colorClassV G c i).degree w ≤ 2)
    {x1 x2 y1 y2 : Fin n} {a : Fin 2}
    (hne : y1 ≠ y2)
    (hbn1 : backNbrs G rank x1 = {y1, y2})
    (hbn2 : backNbrs G rank x2 = {y1, y2})
    (hx1a : c s(x1, y1) = a ∧ c s(x1, y2) = a)
    (hx2opp : c s(x2, y1) ≠ c s(x2, y2))
    (hlt : rank x1 < rank x2) :
    ∀ (i : Fin 2) (u : Fin n) (p : (colorClassV G c i).Walk u u), p.IsCycle →
      ¬ (x1 ∈ p.support ∧ ∀ z ∈ p.support, rank z ≤ rank x1) :=
  twin_pair_pin_not_maxRank G rank hinj c hdeg2 hne hbn1 hbn2 hx1a hx2opp hlt

theorem twinc4_pin_not_on_mono_cycle_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Sym2 (Fin n) → Fin 2)
    (hdeg2 : ∀ i : Fin 2, ∀ w : Fin n, (colorClassV G c i).degree w ≤ 2)
    {x1 x2 y1 y2 : Fin n} {a : Fin 2}
    (hne : y1 ≠ y2)
    (hx1_deg : G.degree x1 = 2) (hx2_deg : G.degree x2 = 2)
    (h11 : G.Adj x1 y1) (h12 : G.Adj x1 y2)
    (h21 : G.Adj x2 y1) (h22 : G.Adj x2 y2)
    (hx1a : c s(x1, y1) = a ∧ c s(x1, y2) = a)
    (hx2opp : c s(x2, y1) ≠ c s(x2, y2)) :
    ∀ (i : Fin 2) (u : Fin n) (p : (colorClassV G c i).Walk u u), p.IsCycle →
      x1 ∉ p.support :=
  twinc4_pin_not_on_mono_cycle G c hdeg2 hne hx1_deg hx2_deg h11 h12 h21 h22 hx1a hx2opp

theorem hasTwoLF_of_pin_forest_twin_or_escape_fin {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rank : Fin n → ℕ) (M : Finset (Fin n)) (c : Sym2 (Fin n) → Fin 2)
    (hinj : Function.Injective rank)
    (hdeg2 : ∀ i : Fin 2, ∀ w : Fin n, (colorClassV G c i).degree w ≤ 2)
    (hopp : ∀ x : Fin n, x ∉ M → ∀ y1 y2 : Fin n, y1 ≠ y2 →
      y1 ∈ backNbrs G rank x → y2 ∈ backNbrs G rank x → c s(x, y1) ≠ c s(x, y2))
    (hpin : ∀ x ∈ M, ∃ a : Fin 2,
      (∀ y ∈ backNbrs G rank x, c s(x, y) = a) ∧
      ((∃ z : Fin n, (colorClassV G c a).Reachable x z ∧
          ((colorClassV G c a).degree z < 2 ∨ rank x < rank z)) ∨
       (∃ x2 : Fin n, x2 ∉ M ∧ backNbrs G rank x2 = backNbrs G rank x ∧
          (backNbrs G rank x).card = 2 ∧ rank x < rank x2) ∨
       (∃ x2 : Fin n, x2 ∉ M ∧ G.degree x = 2 ∧ G.degree x2 = 2 ∧
          backNbrs G rank x2 = backNbrs G rank x ∧ (backNbrs G rank x).card = 2))) :
    HasTwoLF G :=
  hasTwoLF_of_pin_forest_twin_or_escape G rank M c hinj hdeg2 hopp hpin

theorem exists_deg2_top_rank_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (h24 : IsEvenDeg24 G)
    (hv2_indep : ∀ u v : Fin n, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v) :
    ∃ rank : Fin n → ℕ, IsDeg2TopRank G rank :=
  exists_deg2_top_rank G hdeg h24 hv2_indep

theorem deg2_top_symCount_parity_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {rank : Fin n → ℕ} (h24 : IsEvenDeg24 G)
    (hv2_indep : ∀ u v : Fin n, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank) :
    symCount (mkSLList G rank) % 2 =
      (Finset.univ.filter (fun v : Fin n => G.degree v = 2)).card % 2 :=
  deg2_top_symCount_parity G h24 hv2_indep hrank

theorem hasTwoLF_of_deg2_top_each_bad_comp_has_twinc4_fin {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {rank : Fin n → ℕ}
    (h24 : IsEvenDeg24 G)
    (hv2_indep : ∀ u v : Fin n, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank)
    (hbad_tc4 : ∀ u : Fin n, InE (mkSLList G rank) u →
      symCount (compOf (mkSLList G rank) u) % 2 = 1 →
      HasTwinC4In G (compVerts (mkSLList G rank) u)) :
    HasTwoLF G :=
  hasTwoLF_of_deg2_top_each_bad_comp_has_twinc4 G h24 hv2_indep hrank hbad_tc4

theorem min_evenDeg24_exists_bad_comp_no_twinc4_fin {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) {rank : Fin n → ℕ} (hrank : IsDeg2TopRank G rank) :
    ∃ u : Fin n, InE (mkSLList G rank) u ∧
      symCount (compOf (mkSLList G rank) u) % 2 = 1 ∧
      ¬ HasTwinC4In G (compVerts (mkSLList G rank) u) :=
  min_evenDeg24_exists_bad_comp_no_twinc4 G hmin hrank

theorem min_evenDeg24_L_not_connected_fin {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) {rank : Fin n → ℕ} (hrank : IsDeg2TopRank G rank) :
    ¬ SConnected (mkSLList G rank) :=
  min_evenDeg24_L_not_connected G hmin hrank

theorem source_comp_edge_add_eplus_eq_fin {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {rank : Fin n → ℕ}
    (h24 : IsEvenDeg24 G)
    (hv2_indep : ∀ u v : Fin n, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank)
    {K : Finset (Fin n)} (hsrc : IsSourceLComp G rank K) :
    inducedEdgeCount G K + (sourceEPlus G rank K).card = 2 * K.card :=
  source_comp_edge_add_eplus_eq G h24 hv2_indep hrank hsrc

theorem source_bad_comp_eplus_ge_three_odd_fin {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {rank : Fin n → ℕ}
    (hdeg : IsDegenerateV G 2) (h24 : IsEvenDeg24 G)
    (hv2_indep : ∀ u v : Fin n, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank)
    {K : Finset (Fin n)} (hsrc : IsSourceLComp G rank K) :
    3 ≤ (sourceEPlus G rank K).card ∧
    (symCount ((mkSLList G rank).filter (fun e => decide (e.u ∈ K))) % 2 = 1 →
      inducedEdgeCount G K % 2 = 1 ∧ (sourceEPlus G rank K).card % 2 = 1) :=
  source_bad_comp_eplus_ge_three_odd G hdeg h24 hv2_indep hrank hsrc

theorem source_comp_eplus_eq_three_maximal_fin {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {rank : Fin n → ℕ}
    (h24 : IsEvenDeg24 G)
    (hv2_indep : ∀ u v : Fin n, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v)
    (hrank : IsDeg2TopRank G rank)
    {K : Finset (Fin n)} (hsrc : IsSourceLComp G rank K)
    (h3 : (sourceEPlus G rank K).card = 3) :
    inducedEdgeCount G K = 2 * K.card - 3 :=
  source_comp_eplus_eq_three_maximal G h24 hv2_indep hrank hsrc h3

end Arxiv200706066Even24PinTwin
