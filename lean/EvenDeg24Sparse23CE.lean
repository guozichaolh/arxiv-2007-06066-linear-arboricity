import OMAStatements.S_arxiv_2007_06066
import Sparse23Counterexample_g82
import EvenDeg24MinCE_core
import Mathlib.Data.Fintype.Card

/-!
Phase 17 Milestone 17.2 -- Explicit `{2, 4}`-Regular `(2, 3)`-Sparse Non-2-Degenerate
Non-2-Linear-Forest Counterexample `H_{126}` (`n = 126, m = 249`).

Subdividing each of the 3 deleted matching edges `g82Matching` of `H_{123}` preserves
`(2, 3)`-sparsity (`h126_isSparse23V`), `{2, 4}`-regularity (`h126_isEvenDeg24`),
non-2-degeneracy (`h126_not_isDegenerateV_two`), and `¬ HasTwoLF` (`h126_not_hasTwoLF`).
-/

namespace Arxiv200706066Even24Sparse23CE

open OMA.S_arxiv_2007_06066 SimpleGraph Arxiv200706066Core Arxiv200706066Sparse23Core
  Arxiv200706066Sparse23Base Arxiv200706066Sparse23G82 Arxiv200706066MinElimCore
  Arxiv200706066Even24MinCECore

abbrev H123Vert : Type := {e : Sym2 G82Vert // e ∈ g82Graph.edgeFinset}

abbrev H126Vert : Type := H123Vert ⊕ Fin 3

def h126Adj : H126Vert → H126Vert → Prop
  | Sum.inl x, Sum.inl y => h123Graph.Adj x y
  | Sum.inl x, Sum.inr k => x = g82eA k ∨ x = g82eB k
  | Sum.inr k, Sum.inl y => y = g82eA k ∨ y = g82eB k
  | Sum.inr _, Sum.inr _ => False

def h126Graph : SimpleGraph H126Vert where
  Adj := h126Adj
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp only [h126Adj] at h ⊢
    · exact h.symm
    · exact h
    · exact h⟩
  loopless := ⟨by
    intro u h
    cases u <;> simp only [h126Adj] at h
    · exact h123Graph.ne_of_adj h rfl⟩

instance instDecidableRelH126Graph : DecidableRel h126Graph.Adj := fun u v =>
  match u, v with
  | Sum.inl x, Sum.inl y => inferInstanceAs (Decidable (h123Graph.Adj x y))
  | Sum.inl x, Sum.inr k => inferInstanceAs (Decidable (x = g82eA k ∨ x = g82eB k))
  | Sum.inr k, Sum.inl y => inferInstanceAs (Decidable (y = g82eA k ∨ y = g82eB k))
  | Sum.inr _, Sum.inr _ => isFalse id

instance instDecidableEqSym2H126Vert : DecidableEq (Sym2 H126Vert) :=
  @Sym2.instDecidableEq _ inferInstance

section G82PortSeparation

private lemma g82eA_inj {k1 k2 : Fin 3} (h : g82eA k1 = g82eA k2) : k1 = k2 := by
  have h1 := Sym2.eq_iff.mp (congrArg Subtype.val h)
  rcases h1 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact (Prod.ext_iff.mp (Option.some.inj ha)).1

private lemma g82eB_inj {k1 k2 : Fin 3} (h : g82eB k1 = g82eB k2) : k1 = k2 := by
  have h1 := Sym2.eq_iff.mp (congrArg Subtype.val h)
  rcases h1 with ⟨hb, _⟩ | ⟨hb, _⟩ <;> exact (Prod.ext_iff.mp (Option.some.inj hb)).1

private lemma g82eA_ne_eB_all (k1 k2 : Fin 3) : g82eA k1 ≠ g82eB k2 := by
  intro h
  have h1 := congrArg Subtype.val h
  dsimp [g82eA, g82eB] at h1
  rw [Sym2.eq_iff] at h1
  rcases h1 with ⟨_, h2⟩ | ⟨h2, _⟩ <;> simp at h2

private lemma g82_match_unique {e : H123Vert} {k1 k2 : Fin 3}
    (h1 : e = g82eA k1 ∨ e = g82eB k1) (h2 : e = g82eA k2 ∨ e = g82eB k2) : k1 = k2 := by
  rcases h1 with rfl | rfl <;> rcases h2 with h | h
  · exact g82eA_inj h
  · exact False.elim (g82eA_ne_eB_all k1 k2 h)
  · exact False.elim (g82eA_ne_eB_all k2 k1 h.symm)
  · exact g82eB_inj h

end G82PortSeparation

theorem h126_card : Fintype.card H126Vert = 126 := by
  rw [Fintype.card_sum, Fintype.card_coe, g82_edgeFinset_card, Fintype.card_fin]

theorem h126_isEvenDeg24 : IsEvenDeg24 h126Graph := by
  intro v
  cases v with
  | inr k =>
    have hnbr : h126Graph.neighborFinset (Sum.inr k) = {Sum.inl (g82eA k), Sum.inl (g82eB k)} := by
      ext y
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      cases y with
      | inl x => simp [h126Graph, h126Adj]
      | inr j => simp [h126Graph, h126Adj]
    have hne : (Sum.inl (g82eA k) : H126Vert) ≠ Sum.inl (g82eB k) :=
      fun h => g82eA_ne_eB k (Sum.inl.inj h)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hne]
    left; rfl
  | inl e =>
    have hbij : (h126Graph.neighborFinset (Sum.inl e)).card =
        ((Arxiv200706066Sparse23Base.lineGraph g82Graph).neighborFinset e).card := by
      refine Finset.card_bij
        (fun w _ => match w with
          | Sum.inl y => y
          | Sum.inr k => if e = g82eA k then g82eB k else g82eA k) ?_ ?_ ?_
      · intro w hw
        rw [mem_neighborFinset] at hw ⊢
        cases w with
        | inl y => exact hw.1
        | inr k =>
          change e = g82eA k ∨ e = g82eB k at hw
          by_cases hA : e = g82eA k
          · dsimp only; rw [if_pos hA, hA]; exact g82_matching_adj k
          · have hB : e = g82eB k := hw.resolve_left hA
            dsimp only; rw [if_neg hA, hB]; exact (g82_matching_adj k).symm
      · intro w1 hw1 w2 hw2 heq
        rw [mem_neighborFinset] at hw1 hw2
        cases w1 with
        | inl y1 =>
          cases w2 with
          | inl y2 => exact congrArg Sum.inl heq
          | inr k2 =>
            exfalso
            change h123Graph.Adj e y1 at hw1
            change e = g82eA k2 ∨ e = g82eB k2 at hw2
            apply hw1.2
            by_cases hA : e = g82eA k2
            · dsimp only at heq; rw [if_pos hA] at heq
              rw [hA, heq]
              exact Finset.mem_image.mpr ⟨k2, Finset.mem_univ k2, rfl⟩
            · have hB : e = g82eB k2 := hw2.resolve_left hA
              dsimp only at heq; rw [if_neg hA] at heq
              rw [hB, heq, Sym2.eq_swap]
              exact Finset.mem_image.mpr ⟨k2, Finset.mem_univ k2, rfl⟩
        | inr k1 =>
          cases w2 with
          | inl y2 =>
            exfalso
            change e = g82eA k1 ∨ e = g82eB k1 at hw1
            change h123Graph.Adj e y2 at hw2
            apply hw2.2
            by_cases hA : e = g82eA k1
            · dsimp only at heq; rw [if_pos hA] at heq
              rw [hA, ← heq]
              exact Finset.mem_image.mpr ⟨k1, Finset.mem_univ k1, rfl⟩
            · have hB : e = g82eB k1 := hw1.resolve_left hA
              dsimp only at heq; rw [if_neg hA] at heq
              rw [hB, ← heq, Sym2.eq_swap]
              exact Finset.mem_image.mpr ⟨k1, Finset.mem_univ k1, rfl⟩
          | inr k2 =>
            have hk : k1 = k2 := g82_match_unique hw1 hw2
            subst hk; rfl
      · intro y hy
        rw [mem_neighborFinset] at hy
        by_cases hm : s(e, y) ∈ g82Matching
        · rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
          rw [Sym2.eq_iff] at hk
          rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨Sum.inr k, (mem_neighborFinset h126Graph _ _).mpr (Or.inl h1.symm), ?_⟩
            dsimp only; rw [if_pos h1.symm, h2]
          · refine ⟨Sum.inr k, (mem_neighborFinset h126Graph _ _).mpr (Or.inr h2.symm), ?_⟩
            dsimp only
            have hne : e ≠ g82eA k := fun h => g82eA_ne_eB k (h.symm.trans h2.symm)
            rw [if_neg hne, h1]
        · exact ⟨Sum.inl y, (mem_neighborFinset h126Graph _ _).mpr ⟨hy, hm⟩, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij,
      SimpleGraph.card_neighborFinset_eq_degree, lineGraph_degree_four g82Graph g82_degree_three e]
    right; rfl

theorem h126_isSparse23V : IsSparse23V h126Graph := by
  classical
  intro S hS2
  let S0 : Finset H123Vert := Finset.univ.filter (fun x : H123Vert => Sum.inl x ∈ S)
  let S1 : Finset (Fin 3) := Finset.univ.filter (fun k : Fin 3 => Sum.inr k ∈ S)
  have hU : S = S0.image Sum.inl ∪ S1.image Sum.inr := by
    ext z; cases z <;> simp [S0, S1]
  have hdisjS : Disjoint (S0.image Sum.inl) (S1.image Sum.inr) := by
    rw [Finset.disjoint_left]
    rintro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨k, _, h⟩
    cases h
  have hcardS : S.card = S0.card + S1.card := by
    rw [hU, Finset.card_union_of_disjoint hdisjS,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  let E_S : Finset (Sym2 H126Vert) := h126Graph.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S)
  let P : Sym2 H126Vert → Prop := fun e => ∀ z ∈ e, z.isLeft = true
  let E_inl := E_S.filter P
  let E_cross := E_S.filter (fun e => ¬ P e)
  have hpart : E_inl.card + E_cross.card = E_S.card :=
    Finset.card_filter_add_card_filter_not (s := E_S) P
  have hinl_le : E_inl.card ≤ inducedEdgeCount h123Graph S0 := by
    have hsub : E_inl ⊆ (h123Graph.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S0)).image (Sym2.map Sum.inl) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heS, heP⟩
      rcases Finset.mem_filter.mp heS with ⟨heE, hallS⟩
      induction e using Sym2.ind with | _ u v =>
      have huL : u.isLeft = true := heP u (Sym2.mem_mk_left u v)
      have hvL : v.isLeft = true := heP v (Sym2.mem_mk_right u v)
      cases u with
      | inr _ => simp at huL
      | inl x =>
        cases v with
        | inr _ => simp at hvL
        | inl y =>
          rw [Finset.mem_image]
          refine ⟨s(x, y), Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
          · rw [mem_edgeFinset, mem_edgeSet] at heE ⊢; exact heE
          · intro z hz
            rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hallS (Sum.inl z) (Sym2.mem_mk_left _ _)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hallS (Sum.inl z) (Sym2.mem_mk_right _ _)⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcross_sub : E_cross ⊆ S1.biUnion (fun k => {s(Sum.inl (g82eA k), Sum.inr k), s(Sum.inl (g82eB k), Sum.inr k)}) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heS, hnP⟩
    rcases Finset.mem_filter.mp heS with ⟨heE, hallS⟩
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at heE
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        exfalso; apply hnP
        intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> rfl
      | inr k =>
        have hkS : k ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hallS (Sum.inr k) (Sym2.mem_mk_right _ _)⟩
        rw [Finset.mem_biUnion]
        refine ⟨k, hkS, ?_⟩
        rw [Finset.mem_insert, Finset.mem_singleton]
        change x = g82eA k ∨ x = g82eB k at heE
        rcases heE with rfl | rfl <;> simp
    | inr k =>
      cases v with
      | inl y =>
        have hkS : k ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hallS (Sum.inr k) (Sym2.mem_mk_left _ _)⟩
        rw [Finset.mem_biUnion]
        refine ⟨k, hkS, ?_⟩
        rw [Finset.mem_insert, Finset.mem_singleton]
        change y = g82eA k ∨ y = g82eB k at heE
        rcases heE with rfl | rfl <;> [left; right] <;> exact Sym2.eq_swap
      | inr _ => exact False.elim heE
  have hcross_le : E_cross.card ≤ 2 * S1.card := by
    have h1 := (Finset.card_le_card hcross_sub).trans Finset.card_biUnion_le
    have h2 : ∑ k ∈ S1, ({s(Sum.inl (g82eA k), Sum.inr k), s(Sum.inl (g82eB k), Sum.inr k)} : Finset (Sym2 H126Vert)).card ≤ ∑ _k ∈ S1, 2 :=
      Finset.sum_le_sum fun k _ => Finset.card_le_two
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h2
    exact h1.trans h2
  change E_S.card ≤ 2 * S.card - 3
  by_cases hS00 : S0.card = 0
  · have hES_empty : E_S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hallS⟩
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at heE
      have h0 : ∀ x : H123Vert, Sum.inl x ∉ S := fun x hx => by
        have hm : x ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        rw [Finset.card_eq_zero] at hS00
        simp [hS00] at hm
      cases u with
      | inl x => exact h0 x (hallS (Sum.inl x) (Sym2.mem_mk_left _ _))
      | inr k =>
        cases v with
        | inl y => exact h0 y (hallS (Sum.inl y) (Sym2.mem_mk_right _ _))
        | inr _ => exact heE
    rw [hES_empty, Finset.card_empty]; omega
  · by_cases hS01 : S0.card = 1
    · obtain ⟨x0, hx0⟩ := Finset.card_eq_one.mp hS01
      have hinl_empty : E_inl = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heS, heP⟩
        rcases Finset.mem_filter.mp heS with ⟨heE, hallS⟩
        induction e using Sym2.ind with | _ u v =>
        have huL : u.isLeft = true := heP u (Sym2.mem_mk_left _ _)
        have hvL : v.isLeft = true := heP v (Sym2.mem_mk_right _ _)
        cases u with
        | inr _ => simp at huL
        | inl x =>
          cases v with
          | inr _ => simp at hvL
          | inl y =>
            have hx : x ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hallS _ (Sym2.mem_mk_left _ _)⟩
            have hy : y ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hallS _ (Sym2.mem_mk_right _ _)⟩
            rw [hx0, Finset.mem_singleton] at hx hy
            subst hx; subst hy
            rw [mem_edgeFinset, mem_edgeSet] at heE
            exact h126Graph.ne_of_adj heE rfl
      have hcross_le1 : E_cross.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e1 he1 e2 he2
        have extract_k : ∀ e ∈ E_cross, ∃ k : Fin 3, e = s(Sum.inl x0, Sum.inr k) ∧ (x0 = g82eA k ∨ x0 = g82eB k) := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heS, hnP⟩
          rcases Finset.mem_filter.mp heS with ⟨heE, hallS⟩
          induction e using Sym2.ind with | _ u v =>
          rw [mem_edgeFinset, mem_edgeSet] at heE
          cases u with
          | inl x =>
            cases v with
            | inl y =>
              exfalso; apply hnP
              intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl <;> rfl
            | inr k =>
              have hx : x ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hallS _ (Sym2.mem_mk_left _ _)⟩
              rw [hx0, Finset.mem_singleton] at hx
              subst hx
              exact ⟨k, rfl, heE⟩
          | inr k =>
            cases v with
            | inl y =>
              have hy : y ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hallS _ (Sym2.mem_mk_right _ _)⟩
              rw [hx0, Finset.mem_singleton] at hy
              subst hy
              exact ⟨k, Sym2.eq_swap, heE⟩
            | inr _ => exact False.elim heE
        obtain ⟨k1, hk1_eq, hk1_adj⟩ := extract_k e1 he1
        obtain ⟨k2, hk2_eq, hk2_adj⟩ := extract_k e2 he2
        have hk : k1 = k2 := g82_match_unique hk1_adj hk2_adj
        rw [hk1_eq, hk2_eq, hk]
      rw [← hpart, hinl_empty, Finset.card_empty, Nat.zero_add]
      omega
    · have hS02 : 2 ≤ S0.card := by omega
      have hsp := h123_isSparse23V S0 hS02
      omega

theorem h126_not_isDegenerateV_two : ¬ IsDegenerateV h126Graph 2 := by
  intro hd
  apply h123_not_isDegenerateV_two
  intro T hT
  let S : Finset H126Vert := T.image Sum.inl
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := hT
    exact ⟨Sum.inl x, Finset.mem_image_of_mem _ hx⟩
  obtain ⟨u, huS, hcard⟩ := hd S hS
  rcases Finset.mem_image.mp huS with ⟨x, hxT, rfl⟩
  refine ⟨x, hxT, ?_⟩
  have hle : (T.filter (h123Graph.Adj x)).card ≤ (S.filter (h126Graph.Adj (Sum.inl x))).card := by
    refine Finset.card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ h => Sum.inl.inj h)
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hyT, hadj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hyT, hadj⟩
  exact hle.trans hcard

theorem h126_not_hasTwoLF : ¬ HasTwoLF h126Graph := by
  rintro ⟨c, hc⟩
  apply h123_not_hasTwoLF
  let c' : Sym2 H123Vert → Fin 2 := fun q => c (Sym2.map Sum.inl q)
  refine ⟨c', fun i => ⟨?_, ?_⟩⟩
  · let hom : colorClassV h123Graph c' i →g colorClassV h126Graph c i :=
      { toFun := Sum.inl
        map_rel' := fun h => by simpa [colorClassV_adj, h126Graph, h126Adj, c', Sym2.map_mk] using h }
    intro v p hp
    exact (hc i).1 (p.map hom) (hp.map Sum.inl_injective)
  · intro v
    classical
    rw [Set.ncard_eq_toFinset_card']
    have hnc := (hc i).2 (Sum.inl v)
    rw [Set.ncard_eq_toFinset_card'] at hnc
    have hle : ((colorClassV h123Graph c' i).neighborSet v).toFinset.card ≤
        ((colorClassV h126Graph c i).neighborSet (Sum.inl v)).toFinset.card := by
      refine Finset.card_le_card_of_injOn Sum.inl ?_ (fun _ _ _ _ h => Sum.inl.inj h)
      intro y hy
      rw [Finset.mem_coe, Set.mem_toFinset, mem_neighborSet, colorClassV_adj] at hy ⊢
      simpa [h126Graph, h126Adj, c', Sym2.map_mk] using hy
    exact hle.trans hnc

section ComapFin126

private lemma sym2_map_inj_e24 {U W : Type} {f : U → W} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro a b h
  induction a using Sym2.ind with | _ a1 a2 =>
  induction b using Sym2.ind with | _ b1 b2 =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

private lemma inducedEdgeCount_comap_e24 {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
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
    exact sym2_map_inj_e24 e.injective h
  · intro q hq
    induction q using Sym2.ind with | _ u v =>
    simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff] at hq
    refine ⟨Sym2.map e.symm s(u, v), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.map_mk, comap_adj,
        Equiv.apply_symm_apply, Sym2.mem_iff]
      refine ⟨hq.1, fun z hz => ?_⟩
      rcases hz with rfl | rfl
      · rcases Finset.mem_image.mp (hq.2 u (Or.inl rfl)) with ⟨x, _, hxu⟩
        rwa [← hxu, e.symm_apply_apply]
      · rcases Finset.mem_image.mp (hq.2 v (Or.inr rfl)) with ⟨y, _, hyv⟩
        rwa [← hyv, e.symm_apply_apply]
    · simp [Sym2.map_mk]

private lemma isSparse23V_comap_e24 {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
    [DecidableEq V] (e : W ≃ V) {H : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel (H.comap e).Adj] (hsp : IsSparse23V H) :
    IsSparse23V (H.comap e) := by
  intro S hS2
  rw [inducedEdgeCount_comap_e24 e H S]
  have hcard : (S.image e).card = S.card := Finset.card_image_of_injective S e.injective
  rw [← hcard]
  exact hsp (S.image e) (hcard ▸ hS2)

private lemma degree_comap_e24 {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
    (e : W ≃ V) (H : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel (H.comap e).Adj] (x : W) :
    (H.comap e).degree x = H.degree (e x) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
  · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
  · intro _ _ _ _ h; exact e.injective h
  · intro z hz
    rw [mem_neighborFinset] at hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    rw [mem_neighborFinset, comap_adj, e.apply_symm_apply]
    exact hz

private lemma isEvenDeg24_comap_e24 {W V : Type} [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
    (e : W ≃ V) {H : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel (H.comap e).Adj]
    (heven : IsEvenDeg24 H) : IsEvenDeg24 (H.comap e) := fun x => by
  rw [degree_comap_e24 e H x]
  exact heven (e x)

private lemma not_isDegenerateV_comap_e24 {W V : Type} [Fintype W] [Fintype V] [DecidableEq W]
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
    · intro _ _ _ _ h; exact e.symm.injective h
    · intro z hz
      simp only [Finset.mem_filter, S, Finset.mem_image, comap_adj, hx_eq] at hz
      obtain ⟨w, hwT, hwz⟩ := hz.1
      have hwz' : e z = w := by rw [← hwz, e.apply_symm_apply]
      have hadj : H.Adj v w := by rw [← hwz']; exact hz.2
      exact ⟨w, Finset.mem_filter.mpr ⟨hwT, hadj⟩, hwz⟩
  rw [hbij]
  exact hcard

private lemma not_hasTwoLF_comap_e24 {W V : Type} [Fintype W] [Fintype V] (e : W ≃ V)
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
        map_rel_iff' := by intro x y; exact (hcc_iso x y).symm }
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
      · intro _ _ _ _ h; exact e.symm.injective h
      · intro z hz
        simp only [Set.mem_toFinset, mem_neighborSet, colorClassV_adj, comap_adj] at hz
        refine ⟨e z, ?_, e.symm_apply_apply z⟩
        simpa [Set.mem_toFinset, mem_neighborSet, colorClassV_adj, c', Sym2.map_mk,
          e.symm_apply_apply] using hz
    rw [hbij]
    exact hnc

end ComapFin126

noncomputable def h126Equiv : Fin 126 ≃ H126Vert :=
  (Fintype.equivFinOfCardEq h126_card).symm

noncomputable abbrev h126Fin : SimpleGraph (Fin 126) :=
  h126Graph.comap h126Equiv

private noncomputable instance instDecidableRelH126Fin : DecidableRel h126Fin.Adj := fun x y =>
  inferInstanceAs (Decidable (h126Graph.Adj (h126Equiv x) (h126Equiv y)))

theorem exists_non2deg_sparse23_evenDeg24_not_hasTwoLF :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      IsSparse23V H ∧ IsEvenDeg24 H ∧ ¬ IsDegenerateV H 2 ∧ ¬ HasTwoLF H :=
  ⟨126, h126Fin, instDecidableRelH126Fin,
    isSparse23V_comap_e24 h126Equiv h126_isSparse23V,
    isEvenDeg24_comap_e24 h126Equiv h126_isEvenDeg24,
    not_isDegenerateV_comap_e24 h126Equiv h126_not_isDegenerateV_two,
    not_hasTwoLF_comap_e24 h126Equiv h126_not_hasTwoLF⟩

end Arxiv200706066Even24Sparse23CE
