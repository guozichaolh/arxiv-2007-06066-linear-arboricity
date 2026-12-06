import OMAStatements.S_arxiv_2007_06066
import MinimalCounterexample
import OrientNoBad_core

/-!
Bridge to OMA Statement S_arxiv_2007_06066 for `OrientNoBad`:
1. `exists_outdeg_le_two_v4_eq_two_fin`: Universal `NoBadComp` orientation for all
   2-degenerate graphs on `Fin n` with `maxDegree <= 4`.
2. `la_eq_two_of_orient_no_mono_dircycle`: Directed-cycle acyclicity reduction proving
   `linearArboricity G = 2`.
-/

namespace Arxiv200706066OrientNoBad

open SimpleGraph OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066Bridge
  Arxiv200706066OrientNoBadCore

theorem exists_outdeg_le_two_v4_eq_two_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : IsDegenerate G 2) (hmax : G.maxDegree ≤ 4) :
    ∃ (dir : Fin n → Fin n → Prop) (_ : DecidableRel dir),
      IsOrient G dir ∧ (∀ v : Fin n, outdeg dir v ≤ 2) ∧ (∀ v : Fin n, G.degree v = 4 → outdeg dir v = 2) :=
  exists_outdeg_le_two_v4_eq_two G hdeg hmax

theorem hasTwoLF_of_orient_no_mono_dircycle_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (dir : Fin n → Fin n → Prop) [DecidableRel dir] (horient : IsOrient G dir)
    (c : Sym2 (Fin n) → Fin 2)
    (hout1 : ∀ (i : Fin 2) (v : Fin n), (Finset.univ.filter (fun w => dir v w ∧ c s(v, w) = i)).card ≤ 1)
    (hin1 : ∀ (i : Fin 2) (v : Fin n), (Finset.univ.filter (fun w => dir w v ∧ c s(w, v) = i)).card ≤ 1)
    (hnocyc : HasNoMonoDirCycle G dir c) :
    IsLinearColoringV G c ∧ HasTwoLF G :=
  hasTwoLF_of_orient_no_mono_dircycle G dir horient c hout1 hin1 hnocyc

theorem la_eq_two_of_orient_no_mono_dircycle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hge3 : 3 ≤ G.maxDegree)
    (dir : Fin n → Fin n → Prop) [DecidableRel dir] (horient : IsOrient G dir)
    (c : Sym2 (Fin n) → Fin 2)
    (hout1 : ∀ (i : Fin 2) (v : Fin n), (Finset.univ.filter (fun w => dir v w ∧ c s(v, w) = i)).card ≤ 1)
    (hin1 : ∀ (i : Fin 2) (v : Fin n), (Finset.univ.filter (fun w => dir w v ∧ c s(w, v) = i)).card ≤ 1)
    (hnocyc : HasNoMonoDirCycle G dir c) :
    linearArboricity G = 2 := by
  have hc := (hasTwoLF_of_orient_no_mono_dircycle G dir horient c hout1 hin1 hnocyc).1
  exact la_eq_two_of_coloringV G hge3 c hc

end Arxiv200706066OrientNoBad
