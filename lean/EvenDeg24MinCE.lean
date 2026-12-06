import OMAStatements.S_arxiv_2007_06066
import MinimalCounterexampleElim
import EvenDeg24MinCE_core

/-!
Bridge exports on `Fin n` for `EvenDeg24MinCE_core`:
1. `min_evenDeg24_deg2_indep_fin`: Degree-2 vertices form an independent set in any `IsMinEvenDeg24CE`.
2. `exists_pivot_twinC4_of_min_evenDeg24_fin`: Every `IsMinEvenDeg24CE` contains a non-adjacent Twin-C4.
3. `min_evenDeg24_exists_c0_eq_one_fin`: Sub-2-regular coloring with one acyclic color class and
   a single monochromatic `C_4` cycle.
4. `main_of_evenDeg24_I1`: Reduces `OMA.S_arxiv_2007_06066.main` unconditionally to `EvenDeg24I1Prop`.
-/

namespace Arxiv200706066Even24MinCE

open SimpleGraph OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066Bridge
  Arxiv200706066MinElimCore Arxiv200706066MinElim Arxiv200706066Even24MinCECore

theorem min_evenDeg24_deg2_indep_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) :
    ∀ u v : Fin n, G.degree u = 2 → G.degree v = 2 → ¬ G.Adj u v :=
  min_evenDeg24_deg2_indep G hmin

theorem exists_pivot_twinC4_of_min_evenDeg24_fin {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hmin : IsMinEvenDeg24CE G) :
    ∃ p w v1 v2 : Fin n,
      G.degree p = 4 ∧ G.degree w = 4 ∧ G.degree v1 = 2 ∧ G.degree v2 = 2 ∧
      G.Adj p v1 ∧ G.Adj w v1 ∧ G.Adj p v2 ∧ G.Adj w v2 ∧
      v1 ≠ v2 ∧ p ≠ w ∧ ¬ G.Adj p w :=
  exists_pivot_twinC4_of_min_evenDeg24 G hmin

theorem min_evenDeg24_exists_c0_eq_one_fin {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hmin : IsMinEvenDeg24CE G) :
    ∃ (c : Sym2 (Fin n) → Fin 2) (a : Fin 2) (p w v1 v2 : Fin n),
      p ≠ w ∧ v1 ≠ v2 ∧ ¬ G.Adj p w ∧
      (∀ i : Fin 2, ∀ v : Fin n, (colorClassV G c i).degree v ≤ 2) ∧
      (colorClassV G c a).IsAcyclic ∧
      (∃ cyc : (colorClassV G c (1 - a)).Walk p p, cyc.IsCycle ∧
        cyc.support = [p, v1, w, v2, p]) ∧
      (∀ {u : Fin n} (q : (colorClassV G c (1 - a)).Walk u u), q.IsCycle →
        ∀ x ∈ q.support, x = p ∨ x = w ∨ x = v1 ∨ x = v2) :=
  min_evenDeg24_exists_c0_eq_one G hmin

theorem main_of_evenDeg24_I1 (hI1 : EvenDeg24I1Prop) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 :=
  main_of_evenDeg24 (even24Prop_of_I1 hI1)

end Arxiv200706066Even24MinCE
