import OMAStatements.S_arxiv_2007_06066
import MinimalCounterexample
import EvenDeg24Orient_core

/-!
Bridge exports on `Fin n` for `EvenDeg24Orient_core`:
1. `exists_balanced_in2_out2_fin`: Balanced `(outdeg <= 2, indeg <= 2)` orientation on `Fin n`.
2. `exists_orient_compatible_coloring_fin`: Compatible `(hout1, hin1)` coloring on `Fin n`.
3. `even24_hasTwoLF_iff_eulerian_no_mono_dircycle_fin`: Eulerian directed-cycle equivalence.
4. `alt_reach_hits_deg2_of_evenDeg24_fin`: Alternating reachability from mono cycles to `V_2`.
-/

namespace Arxiv200706066Even24Orient

open SimpleGraph OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066Bridge
  Arxiv200706066MinElimCore Arxiv200706066OrientNoBadCore Arxiv200706066Even24OrientCore

theorem exists_balanced_in2_out2_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : IsDegenerate G 2) (hmax : G.maxDegree ≤ 4) :
    ∃ (dir : Fin n → Fin n → Prop) (_ : DecidableRel dir),
      IsOrient G dir ∧
      (∀ v : Fin n, outdeg dir v ≤ 2 ∧ indeg dir v ≤ 2) ∧
      (∀ v : Fin n, G.degree v = 4 → outdeg dir v = 2 ∧ indeg dir v = 2) :=
  exists_balanced_in2_out2 G hdeg hmax

theorem exists_orient_compatible_coloring_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {dir : Fin n → Fin n → Prop} [DecidableRel dir] (horient : IsOrient G dir)
    (hbal : ∀ v : Fin n, outdeg dir v ≤ 2 ∧ indeg dir v ≤ 2) :
    ∃ c : Sym2 (Fin n) → Fin 2,
      (∀ (i : Fin 2) (v : Fin n),
        (Finset.univ.filter (fun w => dir v w ∧ c s(v, w) = i)).card ≤ 1) ∧
      (∀ (i : Fin 2) (v : Fin n),
        (Finset.univ.filter (fun w => dir w v ∧ c s(w, v) = i)).card ≤ 1) ∧
      (∀ (i : Fin 2) (v : Fin n), (colorClassV G c i).degree v ≤ 2) :=
  exists_orient_compatible_coloring G horient hbal

theorem even24_hasTwoLF_iff_eulerian_no_mono_dircycle_fin {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (heven : IsEvenDeg24 G) :
    HasTwoLF G ↔
      ∃ (dir : Fin n → Fin n → Prop) (_ : DecidableRel dir) (c : Sym2 (Fin n) → Fin 2),
        IsOrient G dir ∧
        (∀ v : Fin n, outdeg dir v = indeg dir v) ∧
        (∀ (i : Fin 2) (v : Fin n),
          (Finset.univ.filter (fun w => dir v w ∧ c s(v, w) = i)).card ≤ 1) ∧
        (∀ (i : Fin 2) (v : Fin n),
          (Finset.univ.filter (fun w => dir w v ∧ c s(w, v) = i)).card ≤ 1) ∧
        HasNoMonoDirCycle G dir c :=
  even24_hasTwoLF_iff_eulerian_no_mono_dircycle G heven

theorem alt_reach_hits_deg2_of_evenDeg24_fin {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : IsDegenerate G 2) (heven : IsEvenDeg24 G)
    (c : Sym2 (Fin n) → Fin 2)
    (hsub : ∀ i : Fin 2, ∀ v : Fin n, (colorClassV G c i).degree v ≤ 2)
    (a : Fin 2) {v0 : Fin n} (p : (colorClassV G c a).Walk v0 v0) (hp : p.IsCycle) :
    ∃ z : Fin n, (AltReach G c a p.support.toFinset 0 z ∨
      AltReach G c a p.support.toFinset 1 z) ∧ G.degree z = 2 :=
  alt_reach_hits_deg2_of_evenDeg24 G hdeg heven c hsub a p hp

end Arxiv200706066Even24Orient
