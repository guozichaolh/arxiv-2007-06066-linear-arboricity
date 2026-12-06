import OMAStatements.S_arxiv_2007_06066
import MinimalCounterexampleTwinC4Outer
import MinimalCounterexampleElim_core

/-!
# Bridge to OMA Statement S_arxiv_2007_06066 for Even-Degree {2,4} Reduction & Twin-C4 Eliminations

1. `main_of_evenDeg24`: Even-degree {2,4} reduction for `OMA.S_arxiv_2007_06066.main`.
2. `twinC4_no_triangle_fin`: No minimal-counterexample Twin-C4 vertex lies on a triangle.
3. `twinC4_common_nbr_H_forced_mono_fin`: Common outer neighbor `x` forces 3-vertex mono-I1 violation on `G \ {v1, v2, p, w}`.
4. `twinC4_common_nbr_outer_indep_fin`: Outer triple `{x, x1, y1}` is independent.
5. `twinC4_common_nbr_no_triangle_fin`: Common outer neighbor `x` lies on no triangle.
6. `twinC4_common_nbr_other_deg_ge_three_fin`: Every neighbor `u` of `x` has degree >= 3.
-/

namespace Arxiv200706066MinElim

open SimpleGraph OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066Bridge
  Arxiv200706066TwinC4Core Arxiv200706066TwinC4OuterCore Arxiv200706066MinElimCore

theorem main_of_evenDeg24 (hE : EvenDeg24Prop) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 := by
  intro n G _ hdeg hmem
  have hmax : G.maxDegree = 3 ∨ G.maxDegree = 4 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hle4 : G.maxDegree ≤ 4 := by omega
  have hge3 : 3 ≤ G.maxDegree := by omega
  obtain ⟨c, hc⟩ := main_of_evenDeg24_V hE n G hdeg hle4
  exact la_eq_two_of_coloringV G hge3 c hc

theorem twinC4_no_triangle_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinCounterexample G) {p w v1 v2 : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ∀ z ∈ ({p, w, v1, v2} : Finset (Fin n)), ∀ u v : Fin n,
      G.Adj z u → G.Adj z v → ¬ G.Adj u v :=
  twinC4_no_triangle hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw

theorem twinC4_common_nbr_H_forced_mono_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinCounterexample G) {p w v1 v2 x x1 y1 : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hx1_1 : x1 ≠ v1) (hx1_2 : x1 ≠ v2) (hx1_x : x1 ≠ x) (hpx1 : G.Adj p x1)
    (hy1_1 : y1 ≠ v1) (hy1_2 : y1 ≠ v2) (hy1_x : y1 ≠ x) (hwy1 : G.Adj w y1)
    (cH : Sym2 {z : Fin n // z ∈ ({z : Fin n | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set (Fin n))} → Fin 2)
    (hcH : IsLinearColoringV
      (G.induce ({z : Fin n | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set (Fin n))) cH) :
    let SH : Set (Fin n) := {z : Fin n | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w}
    have hnpw : ¬ G.Adj p w := pivot_twinC4_nonadj hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    have hx1_pw : x1 ≠ p ∧ x1 ≠ w := ⟨hpx1.ne', fun h => hnpw (h ▸ hpx1)⟩
    have hy1_pw : y1 ≠ p ∧ y1 ≠ w := ⟨fun h => hnpw (h ▸ hwy1).symm, hwy1.ne'⟩
    ∃ a : Fin 2,
      (colorClassV (G.induce SH) cH a).degree ⟨x, hx1, hx2, hpx.ne', hwx.ne'⟩ = 2 ∧
      (colorClassV (G.induce SH) cH a).degree ⟨x1, hx1_1, hx1_2, hx1_pw.1, hx1_pw.2⟩ = 2 ∧
      (colorClassV (G.induce SH) cH a).degree ⟨y1, hy1_1, hy1_2, hy1_pw.1, hy1_pw.2⟩ = 2 :=
  twinC4_common_nbr_H_forced_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    hx1 hx2 hpx hwx hx1_1 hx1_2 hx1_x hpx1 hy1_1 hy1_2 hy1_x hwy1 cH hcH

theorem twinC4_common_nbr_outer_indep_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinCounterexample G) {p w v1 v2 x x1 y1 : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hx1_1 : x1 ≠ v1) (hx1_2 : x1 ≠ v2) (hx1_x : x1 ≠ x) (hpx1 : G.Adj p x1)
    (hy1_1 : y1 ≠ v1) (hy1_2 : y1 ≠ v2) (hy1_x : y1 ≠ x) (hwy1 : G.Adj w y1) :
    ¬ G.Adj x x1 ∧ ¬ G.Adj x y1 ∧ ¬ G.Adj x1 y1 :=
  twinC4_common_nbr_outer_indep hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    hx1 hx2 hpx hwx hx1_1 hx1_2 hx1_x hpx1 hy1_1 hy1_2 hy1_x hwy1

theorem twinC4_common_nbr_no_triangle_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinCounterexample G) {p w v1 v2 x u1 u2 : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hx_u1 : G.Adj x u1) (hx_u2 : G.Adj x u2) (hu12 : u1 ≠ u2) :
    ¬ G.Adj u1 u2 :=
  twinC4_common_nbr_no_triangle hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    hx1 hx2 hpx hwx hx_u1 hx_u2 hu12

theorem twinC4_common_nbr_other_deg_ge_three_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinCounterexample G) {p w v1 v2 x u : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hx1 : x ≠ v1) (hx2 : x ≠ v2) (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hxu : G.Adj x u) :
    3 ≤ G.degree u :=
  twinC4_common_nbr_other_deg_ge_three hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    hx1 hx2 hpx hwx hxu

end Arxiv200706066MinElim
