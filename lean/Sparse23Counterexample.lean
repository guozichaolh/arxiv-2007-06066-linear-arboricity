import OMAStatements.S_arxiv_2007_06066
import MinimalCounterexampleSparse23
import Sparse23Counterexample_g82
import Mathlib.Data.Fintype.Card

/-!
Phase 12 Export & Bridge:
1. `exists_non2deg_sparse23_maxDeg4_not_hasTwoLF`: constructs an explicit finite simple graph
   `H123` on `Fin 123` that is `(2,3)`-sparse (`IsSparse23V`), non-2-degenerate
   (`¬ IsDegenerateV _ 2`), satisfies `maxDegree = 4`, and has no 2-linear forest coloring
   (`¬ HasTwoLF`), disproving the naive strengthening `(2,3)-sparse ∧ Δ ≤ 4 ⇒ la ≤ 2`.
2. `main_of_d2_one_sparse23`: sharpens Phase 11's unconditional reduction from
   non-2-degenerate `(2,3)`-sparse graphs down to the `d2(H) = 1` boundary (`IsOneEdgeFromTwoDegV`).
-/

namespace Arxiv200706066Sparse23CE

open OMA.S_arxiv_2007_06066 SimpleGraph Arxiv200706066Core Arxiv200706066Sparse23Core
  Arxiv200706066Sparse23Base Arxiv200706066Sparse23G82

section ComapTransport

private lemma sym2_map_inj {U W : Type} {f : U → W} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h
  induction a using Sym2.ind with | _ a1 a2 =>
  induction b using Sym2.ind with | _ b1 b2 =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

private lemma inducedEdgeCount_comap {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
    [DecidableEq V] (e : W ≃ V) (H : SimpleGraph V) [DecidableRel H.Adj]
    [DecidableRel (H.comap e).Adj] (S : Finset W) :
    inducedEdgeCount (H.comap e) S = inducedEdgeCount H (S.image e) := by
  dsimp [inducedEdgeCount]
  refine Finset.card_bij (fun p _ => Sym2.map e p) ?_ ?_ ?_
  · intro p hp
    induction p using Sym2.ind with | _ x y =>
    simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.map_mk, comap_adj,
      Sym2.mem_iff] at hp ⊢
    refine ⟨hp.1, fun z hz => Finset.mem_image.mpr ?_⟩
    rcases hz with rfl | rfl
    · exact ⟨x, hp.2 x (Or.inl rfl), rfl⟩
    · exact ⟨y, hp.2 y (Or.inr rfl), rfl⟩
  · intro p1 _ p2 _ h
    exact sym2_map_inj e.injective h
  · intro q hq
    induction q using Sym2.ind with | _ u v =>
    simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff] at hq
    refine ⟨Sym2.map e.symm s(u, v), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.map_mk, comap_adj,
        Equiv.apply_symm_apply, Sym2.mem_iff]
      refine ⟨hq.1, fun z hz => ?_⟩
      rcases hz with rfl | rfl
      · rcases Finset.mem_image.mp (hq.2 u (Or.inl rfl)) with ⟨x, hx, hxu⟩
        rwa [← hxu, e.symm_apply_apply]
      · rcases Finset.mem_image.mp (hq.2 v (Or.inr rfl)) with ⟨y, hy, hyv⟩
        rwa [← hyv, e.symm_apply_apply]
    · simp [Sym2.map_mk]

private lemma isSparse23V_comap {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
    [DecidableEq V] (e : W ≃ V) {H : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel (H.comap e).Adj] (hsp : IsSparse23V H) :
    IsSparse23V (H.comap e) := by
  intro S hS2
  rw [inducedEdgeCount_comap e H S]
  have hcard : (S.image e).card = S.card := Finset.card_image_of_injective S e.injective
  rw [← hcard]
  exact hsp (S.image e) (hcard ▸ hS2)

private lemma not_isDegenerateV_comap {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
    [DecidableEq V] (e : W ≃ V) {H : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel (H.comap e).Adj] (hnd : ¬ IsDegenerateV H 2) :
    ¬ IsDegenerateV (H.comap e) 2 := by
  intro hd
  apply hnd
  intro T hT
  let S : Finset W := T.image e.symm
  have hS : S.Nonempty := by
    obtain ⟨v, hv⟩ := hT
    exact ⟨e.symm v, Finset.mem_image_of_mem _ hv⟩
  obtain ⟨x, hxS, hcard⟩ := hd S hS
  obtain ⟨v, hvT, hvx⟩ := Finset.mem_image.mp hxS
  have hx_eq : e x = v := by rw [← hvx, e.apply_symm_apply]
  refine ⟨v, hvT, ?_⟩
  have hbij : (T.filter (H.Adj v)).card = (S.filter ((H.comap e).Adj x)).card := by
    refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, S, Finset.mem_image, comap_adj, e.apply_symm_apply, hx_eq] at hy ⊢
      exact ⟨⟨y, hy.1, rfl⟩, hy.2⟩
    · intro y1 _ y2 _ h
      exact e.symm.injective h
    · intro z hz
      simp only [Finset.mem_filter, S, Finset.mem_image, comap_adj, hx_eq] at hz
      obtain ⟨w, hwT, hwz⟩ := hz.1
      have hwz' : e z = w := by rw [← hwz, e.apply_symm_apply]
      have hadj : H.Adj v w := by rw [← hwz']; exact hz.2
      refine ⟨w, Finset.mem_filter.mpr ⟨hwT, hadj⟩, hwz⟩
  rw [hbij]
  exact hcard

private lemma degree_comap {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
    (e : W ≃ V) (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel (H.comap e).Adj] (x : W) :
    (H.comap e).degree x = H.degree (e x) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
  · intro y hy
    rw [mem_neighborFinset] at hy ⊢
    exact hy
  · intro y1 _ y2 _ h
    exact e.injective h
  · intro z hz
    rw [mem_neighborFinset] at hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    rw [mem_neighborFinset, comap_adj, e.apply_symm_apply]
    exact hz

private lemma maxDegree_comap {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
    (e : W ≃ V) (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel (H.comap e).Adj] :
    (H.comap e).maxDegree = H.maxDegree := by
  unfold SimpleGraph.maxDegree
  have himg : (Finset.univ.image (fun x : W => (H.comap e).degree x)) =
      Finset.univ.image (fun v : V => H.degree v) := by
    ext d
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨e x, (degree_comap e H x).symm⟩
    · rintro ⟨v, rfl⟩; refine ⟨e.symm v, ?_⟩; rw [degree_comap, e.apply_symm_apply]
  rw [himg]

private lemma not_hasTwoLF_comap {W V : Type} [Fintype W] [Fintype V] (e : W ≃ V)
    {H : SimpleGraph V} (hnlf : ¬ HasTwoLF H) : ¬ HasTwoLF (H.comap e) := by
  rintro ⟨c, hc⟩
  apply hnlf
  let c' : Sym2 V → Fin 2 := fun q => c (Sym2.map e.symm q)
  refine ⟨c', fun i => ⟨?_, ?_⟩⟩
  · have hcc_iso : ∀ x y : W,
        (colorClassV (H.comap e) c i).Adj x y ↔ (colorClassV H c' i).Adj (e x) (e y) := by
      intro x y
      simp only [colorClassV_adj, comap_adj, c', Sym2.map_mk, e.symm_apply_apply]
    let iso : colorClassV (H.comap e) c i ≃g colorClassV H c' i :=
      { toEquiv := e
        map_rel_iff' := by
          intro x y
          exact (hcc_iso x y).symm }
    intro v p hp
    exact (hc i).1 (p.map iso.symm.toHom) (hp.map iso.symm.injective)
  · intro v
    classical
    rw [Set.ncard_eq_toFinset_card']
    have hnc := (hc i).2 (e.symm v)
    rw [Set.ncard_eq_toFinset_card'] at hnc
    have hbij : ((colorClassV H c' i).neighborSet v).toFinset.card =
        ((colorClassV (H.comap e) c i).neighborSet (e.symm v)).toFinset.card := by
      refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
      · intro y hy
        simpa [Set.mem_toFinset, mem_neighborSet, colorClassV_adj, c', Sym2.map_mk,
          comap_adj, e.apply_symm_apply] using hy
      · intro y1 _ y2 _ h
        exact e.symm.injective h
      · intro z hz
        simp only [Set.mem_toFinset, mem_neighborSet, colorClassV_adj, comap_adj] at hz
        refine ⟨e z, ?_, e.symm_apply_apply z⟩
        simpa [Set.mem_toFinset, mem_neighborSet, colorClassV_adj, c', Sym2.map_mk,
          e.symm_apply_apply] using hz
    rw [hbij]
    exact hnc

end ComapTransport

noncomputable def h123Equiv : Fin 123 ≃ {x : Sym2 G82Vert // x ∈ g82Graph.edgeFinset} :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, g82_edgeFinset_card])).symm

noncomputable abbrev h123Fin : SimpleGraph (Fin 123) :=
  h123Graph.comap h123Equiv

private noncomputable instance instDecidableRelH123Fin : DecidableRel h123Fin.Adj := fun x y =>
  inferInstanceAs (Decidable (h123Graph.Adj (h123Equiv x) (h123Equiv y)))

theorem exists_non2deg_sparse23_maxDeg4_not_hasTwoLF :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsSparse23V H ∧ ¬ IsDegenerateV H 2 ∧ H.maxDegree = 4 ∧ ¬ HasTwoLF H :=
  ⟨123, h123Fin, instDecidableRelH123Fin,
    isSparse23V_comap h123Equiv h123_isSparse23V,
    not_isDegenerateV_comap h123Equiv h123_not_isDegenerateV_two,
    (maxDegree_comap h123Equiv h123Graph).trans h123_maxDegree_eq_four,
    not_hasTwoLF_comap h123Equiv h123_not_hasTwoLF⟩

theorem main_of_d2_one_sparse23
    (hd2 : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      IsSparse23V H → ¬ IsDegenerateV H 2 → IsOneEdgeFromTwoDegV H →
        H.maxDegree ≤ 4 → HasTwoLF H) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsDegenerate G 2 → G.maxDegree ∈ ({3, 4} : Finset ℕ) → linearArboricity G = 2 := by
  intro n G _ hdeg hmem
  have hmax : G.maxDegree = 3 ∨ G.maxDegree = 4 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hle4 : G.maxDegree ≤ 4 := by omega
  have hge3 : 3 ≤ G.maxDegree := by omega
  obtain ⟨c, hc⟩ := main_of_d2_one_sparse23_V hd2 (Fin n) G hdeg hle4
  exact la_eq_two_of_coloringV G hge3 c hc

end Arxiv200706066Sparse23CE
