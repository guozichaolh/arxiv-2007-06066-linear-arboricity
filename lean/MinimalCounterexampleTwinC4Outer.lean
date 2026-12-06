import OMAStatements.S_arxiv_2007_06066
import MinimalCounterexampleTwinC4
import MinimalCounterexampleTwinC4Outer_core

namespace Arxiv200706066TwinC4Outer

open SimpleGraph Arxiv200706066Core Arxiv200706066TwinC4Core Arxiv200706066TwinC4
  Arxiv200706066TwinC4OuterCore

theorem twinC4_common_nbr_deg4_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinCounterexample G) {p w v1 v2 x : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) (hwx : G.Adj w x) :
    G.degree x = 4 :=
  twinC4_common_nbr_deg4 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw hx1 hx2 hpx hwx

theorem twinC4_common_nbr_all_outer_deg4_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinCounterexample G) {p w v1 v2 x u : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hu1 : u ≠ v1) (hu2 : u ≠ v2) (hu_adj : G.Adj p u ∨ G.Adj w u) :
    G.degree u = 4 :=
  twinC4_common_nbr_all_outer_deg4 hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    hx1 hx2 hpx hwx hu1 hu2 hu_adj

theorem twinC4_outer_deg3_le_one_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinCounterexample G) {p w v1 v2 : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ((G.neighborFinset p ∪ G.neighborFinset w).filter
      (fun z => z ≠ v1 ∧ z ≠ v2 ∧ G.degree z ≠ 4)).card ≤ 1 ∧
    (∀ u : Fin n, (G.Adj p u ∨ G.Adj w u) → u ≠ v1 → u ≠ v2 →
      G.degree u = 3 ∨ G.degree u = 4) :=
  twinC4_outer_deg3_le_one hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw

end Arxiv200706066TwinC4Outer
