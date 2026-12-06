import OrientNoBad_core
import MinimalCounterexampleElim_core

/-!
Phase 16 -- Balanced `(outdeg <= 2, indeg <= 2)` Orientations, 2-Matching Compatible
Colorings, `{2, 4}`-Regular Eulerian Characterization, and Alternating-Reachability Hitting `V_2`.

1. `exists_balanced_in2_out2`: Every finite 2-degenerate graph with `maxDegree <= 4` has an
   orientation with `outdeg v <= 2`, `indeg v <= 2` everywhere, and `(2, 2)` on all `deg = 4`.
2. `exists_two_coloring_of_two_matchings` & `exists_orient_compatible_coloring`: Any finite set
   with two disjoint unique-valued symmetric irreflexive matchings is 2-colorable; hence
   any balanced `(outdeg <= 2, indeg <= 2)` orientation has a coloring satisfying `(hout1, hin1)`.
3. `even24_hasTwoLF_iff_eulerian_no_mono_dircycle`: For 2-degenerate `{2, 4}`-regular graphs,
   `HasTwoLF G` is equivalent to an Eulerian orientation + `(hout1, hin1)` coloring with
   no monochromatic directed cycle.
4. `alt_reach_hits_deg2_of_evenDeg24`: Any monochromatic cycle in a sub-2-regular coloring of a
   2-degenerate `{2, 4}`-regular graph reaches a degree-2 vertex via alternating edges.
-/

namespace Arxiv200706066Even24OrientCore

open SimpleGraph Finset Arxiv200706066Core Arxiv200706066Sparse23Core
  Arxiv200706066MinElimCore Arxiv200706066OrientNoBadCore

section BalancedIn2Out2

lemma indeg_flipEdge {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {dir : V → V → Prop} [DecidableRel dir]
    (horient : IsOrient G dir) {a c : V} (hac : dir a c) (z : V) :
    indeg (flipEdge dir a c) z + (if z = c then 1 else 0) =
      indeg dir z + (if z = a then 1 else 0) := by
  have h1 := outdeg_add_indeg_eq_degree G horient z
  have h2 := outdeg_add_indeg_eq_degree G (isOrient_flipEdge horient a c) z
  have h3 := outdeg_flipEdge horient hac z
  omega

private lemma exists_low_indeg_reach_of_indeg_gt_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsp : IsSparse23V G)
    {dir : V → V → Prop} [DecidableRel dir] (horient : IsOrient G dir)
    {v : V} (hv_gt : 2 < indeg dir v) :
    ∃ (u : V) (p : G.Walk u v), u ≠ v ∧ indeg dir u ≤ 1 ∧ WalkForward dir p := by
  classical
  let R : Finset V := Finset.univ.filter (fun x => ∃ p : G.Walk x v, WalkForward dir p)
  have hvR : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨Walk.nil, .nil⟩⟩
  have hclosed : ∀ ⦃x y : V⦄, x ∈ R → dir y x → y ∈ R := by
    intro x y hx hyx
    rw [Finset.mem_filter] at hx ⊢
    rcases hx.2 with ⟨p, hp⟩
    exact ⟨Finset.mem_univ y, ⟨Walk.cons (horient.adj hyx) p, .cons hyx hp⟩⟩
  have hR_card2 : 2 ≤ R.card := by
    have hpos : 0 < (Finset.univ.filter (fun y => dir y v)).card := by
      change 0 < indeg dir v
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hy
    have hyR : y ∈ R := hclosed hvR hy.2
    have hyv : y ≠ v := (horient.adj hy.2).ne
    have hsub : ({v, y} : Finset V) ⊆ R := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hyv.symm] at hc
    exact hc
  by_contra hnone
  have hrest : ∀ x ∈ R.erase v, 2 ≤ indeg dir x := by
    intro x hx
    obtain ⟨hx_ne, hxR⟩ := Finset.mem_erase.mp hx
    have hxp := (Finset.mem_filter.mp hxR).2
    rcases hxp with ⟨p, hp⟩
    by_contra hlt
    exact hnone ⟨x, p, hx_ne, by omega, hp⟩
  have hsum_lb : 2 * R.card + 1 ≤ ∑ x ∈ R, indeg dir x := by
    rw [← Finset.add_sum_erase R (fun x => indeg dir x) hvR]
    have hsum_rest : ∑ _x ∈ R.erase v, 2 ≤ ∑ x ∈ R.erase v, indeg dir x :=
      Finset.sum_le_sum hrest
    have hconst : ∑ _x ∈ R.erase v, 2 = 2 * (R.erase v).card := by
      rw [Finset.sum_const, smul_eq_mul]
      omega
    have her : (R.erase v).card + 1 = R.card := Finset.card_erase_add_one hvR
    omega
  have hsum_ub : ∑ x ∈ R, indeg dir x ≤ inducedEdgeCount G R :=
    sum_indeg_le_inducedEdgeCount_of_closed G horient R hclosed
  have hsp_R : inducedEdgeCount G R ≤ 2 * R.card - 3 := hsp R hR_card2
  omega

private lemma exists_balanced_in2_out2_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsp : IsSparse23V G) (hmax : G.maxDegree ≤ 4) :
    ∀ (k : ℕ) (dir : V → V → Prop) [DecidableRel dir],
      IsOrient G dir →
      (∀ x : V, outdeg dir x ≤ 2) →
      (∀ x : V, G.degree x = 4 → outdeg dir x = 2) →
      (Finset.univ.filter (fun x => 2 < indeg dir x)).card ≤ k →
      ∃ (dir' : V → V → Prop) (_ : DecidableRel dir'),
        IsOrient G dir' ∧
        (∀ x : V, outdeg dir' x ≤ 2 ∧ indeg dir' x ≤ 2) ∧
        (∀ x : V, G.degree x = 4 → outdeg dir' x = 2 ∧ indeg dir' x = 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro dir _ horient hout hv4 hk
    by_cases hbad : ∃ v : V, 2 < indeg dir v
    · obtain ⟨v, hv_gt⟩ := hbad
      obtain ⟨u, p, huv, hu_le, hp_fwd⟩ :=
        exists_low_indeg_reach_of_indeg_gt_two G hsp horient hv_gt
      obtain ⟨q, hqp, hqf⟩ := exists_simple_dir_path p hp_fwd
      obtain ⟨dir', _, horient', hout_eq⟩ :=
        reverse_dir_path_orient G q hqp.isTrail dir horient hqf
      have hind_eq : ∀ z : V, indeg dir' z + (if z = v then 1 else 0) =
          indeg dir z + (if z = u then 1 else 0) := by
        intro z
        have hdeg1 := outdeg_add_indeg_eq_degree G horient z
        have hdeg2 := outdeg_add_indeg_eq_degree G horient' z
        have hoz := hout_eq z
        omega
      have hv_deg_lt : G.degree v < 4 := by
        by_contra hge
        have hv_max := (G.degree_le_maxDegree v).trans hmax
        have hv4_eq : G.degree v = 4 := by omega
        have hov := hv4 v hv4_eq
        have hsumv := outdeg_add_indeg_eq_degree G horient v
        omega
      have hv_deg_sum := outdeg_add_indeg_eq_degree G horient v
      have hu_deg_ne : G.degree u ≠ 4 := by
        intro hu4
        have hou := hv4 u hu4
        have hsumu := outdeg_add_indeg_eq_degree G horient u
        omega
      have hout' : ∀ x : V, outdeg dir' x ≤ 2 := by
        intro x
        have hx := hout_eq x
        have hox := hout x
        by_cases hxu : x = u
        · subst hxu
          simp only [↓reduceIte, huv] at hx
          omega
        · by_cases hxv : x = v
          · subst hxv
            simp only [hxu, ↓reduceIte] at hx
            omega
          · simp only [hxu, hxv, ↓reduceIte] at hx
            omega
      have hv4' : ∀ x : V, G.degree x = 4 → outdeg dir' x = 2 := by
        intro x hx4
        have hx := hout_eq x
        have hxu : x ≠ u := fun h => hu_deg_ne (h ▸ hx4)
        have hxv : x ≠ v := fun h => by subst h; omega
        simp only [hxu, hxv, ↓reduceIte] at hx
        have hox := hv4 x hx4
        omega
      have hv_in' : indeg dir' v ≤ 2 := by
        have hv_eq := hind_eq v
        simp only [↓reduceIte, huv.symm] at hv_eq
        omega
      have hu_in' : indeg dir' u ≤ 2 := by
        have hu_eq := hind_eq u
        simp only [↓reduceIte, huv] at hu_eq
        omega
      have hbad_sub : Finset.univ.filter (fun x => 2 < indeg dir' x) ⊆
          (Finset.univ.filter (fun x => 2 < indeg dir x)).erase v := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Finset.mem_erase, Finset.mem_filter]
        have hxv : x ≠ v := fun h => by subst h; omega
        have hxu : x ≠ u := fun h => by subst h; omega
        have hx_in := hind_eq x
        simp only [hxv, hxu, ↓reduceIte] at hx_in
        refine ⟨hxv, Finset.mem_univ x, by omega⟩
      have hv_mem : v ∈ Finset.univ.filter (fun x => 2 < indeg dir x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_gt⟩
      have hlt_card : (Finset.univ.filter (fun x => 2 < indeg dir' x)).card <
          (Finset.univ.filter (fun x => 2 < indeg dir x)).card := by
        have hc1 := Finset.card_le_card hbad_sub
        have hc2 := Finset.card_erase_lt_of_mem hv_mem
        omega
      have hk' : (Finset.univ.filter (fun x => 2 < indeg dir' x)).card ≤
          (Finset.univ.filter (fun x => 2 < indeg dir x)).card - 1 := by omega
      exact ih ((Finset.univ.filter (fun x => 2 < indeg dir x)).card - 1) (by omega)
        dir' horient' hout' hv4' hk'
    · push Not at hbad
      refine ⟨dir, inferInstance, horient, fun x => ⟨hout x, hbad x⟩, fun x hx4 => ?_⟩
      have ho := hv4 x hx4
      have hs := outdeg_add_indeg_eq_degree G horient x
      exact ⟨ho, by omega⟩

/-- Every finite 2-degenerate graph with `maxDegree <= 4` possesses an orientation with
`outdeg <= 2` and `indeg <= 2` everywhere (and `outdeg = indeg = 2` on degree-4 vertices). -/
theorem exists_balanced_in2_out2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (hmax : G.maxDegree ≤ 4) :
    ∃ (dir : V → V → Prop) (_ : DecidableRel dir),
      IsOrient G dir ∧
      (∀ v : V, outdeg dir v ≤ 2 ∧ indeg dir v ≤ 2) ∧
      (∀ v : V, G.degree v = 4 → outdeg dir v = 2 ∧ indeg dir v = 2) := by
  have hsp : IsSparse23V G := isSparse23V_of_isDegenerateV_two hdeg
  obtain ⟨dir0, _, horient0, hout0, hv40⟩ := exists_outdeg_le_two_v4_eq_two G hdeg hmax
  exact exists_balanced_in2_out2_aux G hsp hmax (Fintype.card V) dir0 horient0 hout0 hv40
    (by simpa using Finset.card_filter_le Finset.univ (fun x => 2 < indeg dir0 x))

end BalancedIn2Out2

section TwoMatchingColoring

private lemma card_union_filter_le_two {A : Type} [DecidableEq A] (S : Finset A)
    (M0 M1 : A → A → Prop) [DecidableRel M0] [DecidableRel M1]
    (h0_fun : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, M0 x y → M0 x z → y = z)
    (h1_fun : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, M1 x y → M1 x z → y = z)
    {x : A} (hx : x ∈ S) :
    (S.filter (fun y => M0 x y)).card ≤ 1 ∧ (S.filter (fun y => M1 x y)).card ≤ 1 := by
  constructor
  · rw [Finset.card_le_one]
    intro y hy z hz
    rw [Finset.mem_filter] at hy hz
    exact h0_fun x hx y hy.1 z hz.1 hy.2 hz.2
  · rw [Finset.card_le_one]
    intro y hy z hz
    rw [Finset.mem_filter] at hy hz
    exact h1_fun x hx y hy.1 z hz.1 hy.2 hz.2

private lemma two_matching_invol_orbit_step {A : Type}
    (S : Finset A) (step0 step1 : A → A)
    (h0_mem : ∀ x ∈ S, step0 x ∈ S) (h1_mem : ∀ x ∈ S, step1 x ∈ S)
    (h0_invol : ∀ x ∈ S, step0 (step0 x) = x)
    (h1_invol : ∀ x ∈ S, step1 (step1 x) = x)
    (h0_ne : ∀ x ∈ S, step0 x ≠ x) (h1_ne : ∀ x ∈ S, step1 x ≠ x) :
    let g : A → A := fun x => step1 (step0 x)
    let ginv : A → A := fun x => step0 (step1 x)
    (∀ k : ℕ, ∀ x ∈ S, g^[k] x ∈ S ∧ ginv^[k] x ∈ S) ∧
    (∀ x ∈ S, ginv (g x) = x ∧ g (ginv x) = x) ∧
    (∀ i j : ℕ, ∀ a0 ∈ S, g^[i] a0 ≠ step0 (g^[j] a0)) := by
  intro g ginv
  have hg_mem : ∀ x ∈ S, g x ∈ S := fun x hx => h1_mem _ (h0_mem x hx)
  have hgi_mem : ∀ x ∈ S, ginv x ∈ S := fun x hx => h0_mem _ (h1_mem x hx)
  have hmem_k : ∀ k : ℕ, ∀ x ∈ S, g^[k] x ∈ S ∧ ginv^[k] x ∈ S := by
    intro k
    induction k with
    | zero => intro x hx; exact ⟨hx, hx⟩
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨hg_mem _ (ih x hx).1, hgi_mem _ (ih x hx).2⟩
  have hinv : ∀ x ∈ S, ginv (g x) = x ∧ g (ginv x) = x := by
    intro x hx
    constructor
    · dsimp only [ginv, g]
      rw [h1_invol (step0 x) (h0_mem x hx), h0_invol x hx]
    · dsimp only [g, ginv]
      rw [h0_invol (step1 x) (h1_mem x hx), h1_invol x hx]
  have horb_ne : ∀ i j : ℕ, ∀ a0 ∈ S, g^[i] a0 ≠ step0 (g^[j] a0) := by
    suffices h : ∀ d i j : ℕ, (if i ≤ j then j - i else i - j) ≤ d →
        ∀ a0 ∈ S, g^[i] a0 ≠ step0 (g^[j] a0) by
      intro i j a0 ha0
      exact h (if i ≤ j then j - i else i - j) i j le_rfl a0 ha0
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i j hd a0 ha0 heq
      have hiS : g^[i] a0 ∈ S := (hmem_k i a0 ha0).1
      have hjS : g^[j] a0 ∈ S := (hmem_k j a0 ha0).1
      by_cases hij : i = j
      · subst hij
        exact h0_ne (g^[i] a0) hiS heq.symm
      · by_cases hi1 : i = j + 1
        · subst hi1
          rw [Function.iterate_succ_apply'] at heq
          dsimp only [g] at heq
          exact h1_ne (step0 (g^[j] a0)) (h0_mem _ hjS) heq
        · by_cases hj1 : j = i + 1
          · subst hj1
            have heq2 := congrArg step0 heq
            rw [h0_invol _ hjS, Function.iterate_succ_apply'] at heq2
            dsimp only [g] at heq2
            exact h1_ne (step0 (g^[i] a0)) (h0_mem _ hiS) heq2.symm
          · by_cases hle : i ≤ j
            · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
              have heq2 := congrArg g heq
              rw [← Function.iterate_succ_apply' g i a0] at heq2
              have hstep_r : g (step0 (g^[k + 2] a0)) = step0 (g^[k + 1] a0) := by
                have hk1S : g^[k + 1] a0 ∈ S := (hmem_k (k + 1) a0 ha0).1
                rw [Function.iterate_succ_apply' g (k + 1) a0]
                dsimp only [g]
                rw [h0_invol _ (hg_mem _ hk1S), h1_invol _ (h0_mem _ hk1S)]
              rw [hstep_r] at heq2
              have hdist : (if i + 1 ≤ k + 1 then k + 1 - (i + 1) else i + 1 - (k + 1)) < d := by
                split_ifs at hd ⊢ <;> omega
              exact ih _ hdist (i + 1) (k + 1) le_rfl a0 ha0 heq2
            · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
              have heq2 := congrArg ginv heq
              have hk1S : g^[k + 1] a0 ∈ S := (hmem_k (k + 1) a0 ha0).1
              have hstep_l : ginv (g^[k + 2] a0) = g^[k + 1] a0 := by
                rw [Function.iterate_succ_apply' g (k + 1) a0]
                exact (hinv _ hk1S).1
              have hstep_r : ginv (step0 (g^[j] a0)) = step0 (g^[j + 1] a0) := by
                dsimp only [ginv]
                exact congrArg step0 (Function.iterate_succ_apply' g j a0).symm
              rw [hstep_l, hstep_r] at heq2
              have hdist : (if k + 1 ≤ j + 1 then j + 1 - (k + 1) else k + 1 - (j + 1)) < d := by
                split_ifs at hd ⊢ <;> omega
              exact ih _ hdist (k + 1) (j + 1) le_rfl a0 ha0 heq2
  exact ⟨hmem_k, hinv, horb_ne⟩

private lemma exists_two_coloring_of_two_matchings_aux {A : Type} [DecidableEq A]
    (M0 M1 : A → A → Prop) :
    ∀ (k : ℕ) (S : Finset A),
      S.card ≤ k →
      (∀ x ∈ S, ∀ y ∈ S, M0 x y → M0 y x) →
      (∀ x ∈ S, ¬ M0 x x) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, M0 x y → M0 x z → y = z) →
      (∀ x ∈ S, ∀ y ∈ S, M1 x y → M1 y x) →
      (∀ x ∈ S, ¬ M1 x x) →
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, M1 x y → M1 x z → y = z) →
      (∀ x ∈ S, ∀ y ∈ S, ¬ (M0 x y ∧ M1 x y)) →
      ∃ c : A → Fin 2,
        (∀ x ∈ S, ∀ y ∈ S, M0 x y → c x ≠ c y) ∧
        (∀ x ∈ S, ∀ y ∈ S, M1 x y → c x ≠ c y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hk h0_sym h0_irr h0_fun h1_sym h1_irr h1_fun hdisj
    classical
    by_cases hS_empty : S = ∅
    · subst hS_empty
      exact ⟨fun _ => 0, fun _ hx => by simp at hx, fun _ hx => by simp at hx⟩
    · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
      by_cases hlow : ∃ a ∈ S, (S.filter (fun y => M0 a y ∨ M1 a y)).card ≤ 1
      · obtain ⟨a, haS, hcard⟩ := hlow
        have hsub : S.erase a ⊆ S := Finset.erase_subset a S
        have hlt_k : (S.erase a).card < k := by
          have := Finset.card_erase_lt_of_mem haS
          omega
        obtain ⟨c', hc'0, hc'1⟩ := ih (S.erase a).card hlt_k (S.erase a) le_rfl
          (fun x hx y hy => h0_sym x (hsub hx) y (hsub hy))
          (fun x hx => h0_irr x (hsub hx))
          (fun x hx y hy z hz => h0_fun x (hsub hx) y (hsub hy) z (hsub hz))
          (fun x hx y hy => h1_sym x (hsub hx) y (hsub hy))
          (fun x hx => h1_irr x (hsub hx))
          (fun x hx y hy z hz => h1_fun x (hsub hx) y (hsub hy) z (hsub hz))
          (fun x hx y hy => hdisj x (hsub hx) y (hsub hy))
        let N := S.filter (fun y => M0 a y ∨ M1 a y)
        let ca : Fin 2 :=
          if hN : N.Nonempty then 1 - c' (Classical.choose hN) else 0
        let c : A → Fin 2 := fun x => if x = a then ca else c' x
        have hcN : ∀ y ∈ S, (M0 a y ∨ M1 a y) → c' y ≠ ca := by
          intro y hyS hry
          have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyS, hry⟩
          have hN : N.Nonempty := ⟨y, hyN⟩
          have hch := Classical.choose_spec hN
          have hy_eq : y = Classical.choose hN := Finset.card_le_one.mp hcard y hyN _ hch
          dsimp only [ca]
          rw [dif_pos hN, ← hy_eq]
          omega
        refine ⟨c, ?_, ?_⟩
        · intro x hx y hy hxy
          by_cases hxa : x = a
          · subst hxa
            have hya : y ≠ x := fun h => h0_irr x hx (h ▸ hxy)
            dsimp only [c]
            simp only [↓reduceIte, hya]
            exact (hcN y hy (Or.inl hxy)).symm
          · by_cases hya : y = a
            · subst hya
              dsimp only [c]
              simp only [↓reduceIte, hxa]
              exact hcN x hx (Or.inl (h0_sym x hx y hy hxy))
            · dsimp only [c]
              simp only [hxa, hya, ↓reduceIte]
              exact hc'0 x (Finset.mem_erase.mpr ⟨hxa, hx⟩) y (Finset.mem_erase.mpr ⟨hya, hy⟩) hxy
        · intro x hx y hy hxy
          by_cases hxa : x = a
          · subst hxa
            have hya : y ≠ x := fun h => h1_irr x hx (h ▸ hxy)
            dsimp only [c]
            simp only [↓reduceIte, hya]
            exact (hcN y hy (Or.inr hxy)).symm
          · by_cases hya : y = a
            · subst hya
              dsimp only [c]
              simp only [↓reduceIte, hxa]
              exact hcN x hx (Or.inr (h1_sym x hx y hy hxy))
            · dsimp only [c]
              simp only [hxa, hya, ↓reduceIte]
              exact hc'1 x (Finset.mem_erase.mpr ⟨hxa, hx⟩) y (Finset.mem_erase.mpr ⟨hya, hy⟩) hxy
      · push Not at hlow
        have hex0 : ∀ x ∈ S, ∃ y ∈ S, M0 x y := by
          intro x hx
          have h2 : 2 ≤ (S.filter (fun y => M0 x y ∨ M1 x y)).card := hlow x hx
          have hsub : S.filter (fun y => M0 x y ∨ M1 x y) ⊆
              S.filter (fun y => M0 x y) ∪ S.filter (fun y => M1 x y) := by
            intro y hy
            rw [Finset.mem_filter] at hy
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            rcases hy.2 with hm | hm
            · exact Or.inl ⟨hy.1, hm⟩
            · exact Or.inr ⟨hy.1, hm⟩
          have hc_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hbounds := card_union_filter_le_two S M0 M1 h0_fun h1_fun hx
          have hpos0 : 0 < (S.filter (fun y => M0 x y)).card := by omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos0
          rw [Finset.mem_filter] at hy
          exact ⟨y, hy.1, hy.2⟩
        have hex1 : ∀ x ∈ S, ∃ y ∈ S, M1 x y := by
          intro x hx
          have h2 : 2 ≤ (S.filter (fun y => M0 x y ∨ M1 x y)).card := hlow x hx
          have hsub : S.filter (fun y => M0 x y ∨ M1 x y) ⊆
              S.filter (fun y => M0 x y) ∪ S.filter (fun y => M1 x y) := by
            intro y hy
            rw [Finset.mem_filter] at hy
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            rcases hy.2 with hm | hm
            · exact Or.inl ⟨hy.1, hm⟩
            · exact Or.inr ⟨hy.1, hm⟩
          have hc_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hbounds := card_union_filter_le_two S M0 M1 h0_fun h1_fun hx
          have hpos1 : 0 < (S.filter (fun y => M1 x y)).card := by omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos1
          rw [Finset.mem_filter] at hy
          exact ⟨y, hy.1, hy.2⟩
        let step0 : A → A := fun x => if hx : x ∈ S then Classical.choose (hex0 x hx) else x
        let step1 : A → A := fun x => if hx : x ∈ S then Classical.choose (hex1 x hx) else x
        have h0_mem : ∀ x ∈ S, step0 x ∈ S := fun x hx => by
          dsimp only [step0]
          rw [dif_pos hx]
          exact (Classical.choose_spec (hex0 x hx)).1
        have h0_rel : ∀ x ∈ S, M0 x (step0 x) := fun x hx => by
          dsimp only [step0]
          rw [dif_pos hx]
          exact (Classical.choose_spec (hex0 x hx)).2
        have h1_mem : ∀ x ∈ S, step1 x ∈ S := fun x hx => by
          dsimp only [step1]
          rw [dif_pos hx]
          exact (Classical.choose_spec (hex1 x hx)).1
        have h1_rel : ∀ x ∈ S, M1 x (step1 x) := fun x hx => by
          dsimp only [step1]
          rw [dif_pos hx]
          exact (Classical.choose_spec (hex1 x hx)).2
        have h0_uniq : ∀ x ∈ S, ∀ y ∈ S, M0 x y → step0 x = y := fun x hx y hy hxy =>
          h0_fun x hx (step0 x) (h0_mem x hx) y hy (h0_rel x hx) hxy
        have h1_uniq : ∀ x ∈ S, ∀ y ∈ S, M1 x y → step1 x = y := fun x hx y hy hxy =>
          h1_fun x hx (step1 x) (h1_mem x hx) y hy (h1_rel x hx) hxy
        have h0_invol : ∀ x ∈ S, step0 (step0 x) = x := fun x hx =>
          h0_uniq (step0 x) (h0_mem x hx) x hx (h0_sym x hx _ (h0_mem x hx) (h0_rel x hx))
        have h1_invol : ∀ x ∈ S, step1 (step1 x) = x := fun x hx =>
          h1_uniq (step1 x) (h1_mem x hx) x hx (h1_sym x hx _ (h1_mem x hx) (h1_rel x hx))
        have h0_ne : ∀ x ∈ S, step0 x ≠ x := fun x hx heq => by
          have h := h0_rel x hx
          rw [heq] at h
          exact h0_irr x hx h
        have h1_ne : ∀ x ∈ S, step1 x ≠ x := fun x hx heq => by
          have h := h1_rel x hx
          rw [heq] at h
          exact h1_irr x hx h
        obtain ⟨a0, ha0⟩ := hS_ne
        let g : A → A := fun x => step1 (step0 x)
        let ginv : A → A := fun x => step0 (step1 x)
        obtain ⟨hmem_k, hinv, horb_ne⟩ :=
          two_matching_invol_orbit_step S step0 step1 h0_mem h1_mem h0_invol h1_invol h0_ne h1_ne
        let E_orb : Finset A := (Finset.range (S.card + 1)).image (fun t => g^[t] a0)
        let O_orb : Finset A := E_orb.image step0
        let C : Finset A := E_orb ∪ O_orb
        have hE_sub : E_orb ⊆ S := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
          exact (hmem_k t a0 ha0).1
        have hO_sub : O_orb ⊆ S := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          exact h0_mem y (hE_sub hy)
        have hC_sub : C ⊆ S := Finset.union_subset hE_sub hO_sub
        have ha0_E : a0 ∈ E_orb :=
          Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩
        have ha0_C : a0 ∈ C := Finset.mem_union_left _ ha0_E
        have hEO_disj : Disjoint E_orb O_orb := by
          rw [Finset.disjoint_left]
          intro x hxE hxO
          rcases Finset.mem_image.mp hxE with ⟨i, _, hi_eq⟩
          rcases Finset.mem_image.mp hxO with ⟨y, hyE, hy_eq⟩
          rcases Finset.mem_image.mp hyE with ⟨j, _, hj_eq⟩
          rw [← hi_eq, ← hj_eq] at hy_eq
          exact horb_ne i j a0 ha0 hy_eq.symm
        -- Periodicity of `g` on `a0` via pigeonhole on `Fin (S.card + 1) -> S`
        have hex_per : ∃ p : ℕ, 1 ≤ p ∧ p ≤ S.card ∧ g^[p] a0 = a0 := by
          let f : Fin (S.card + 1) → S := fun t => ⟨g^[t.1] a0, (hmem_k t.1 a0 ha0).1⟩
          have hcard_lt : Fintype.card S < Fintype.card (Fin (S.card + 1)) := by
            simp only [Fintype.card_coe, Fintype.card_fin]
            omega
          obtain ⟨t1, t2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
          have hveq : g^[t1.1] a0 = g^[t2.1] a0 := congrArg Subtype.val heq
          have hginv_g : ∀ m r : ℕ, ginv^[m] (g^[m + r] a0) = g^[r] a0 := by
            intro m
            induction m with
            | zero => intro r; simp
            | succ m ihm =>
              intro r
              rw [Function.iterate_succ_apply ginv m]
              rw [show m + 1 + r = (m + r) + 1 from by omega]
              rw [Function.iterate_succ_apply' g (m + r) a0]
              have hinv_s : ginv (g (g^[m + r] a0)) = g^[m + r] a0 :=
                (hinv _ (hmem_k (m + r) a0 ha0).1).1
              rw [hinv_s]
              exact ihm r
          have hne_val : t1.1 ≠ t2.1 := fun h => hne (Fin.ext h)
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · refine ⟨t2.1 - t1.1, by omega, by omega, ?_⟩
            have hadd : t2.1 = t1.1 + (t2.1 - t1.1) := by omega
            have hleft : ginv^[t1.1] (g^[t2.1] a0) = g^[t2.1 - t1.1] a0 := by
              calc ginv^[t1.1] (g^[t2.1] a0)
                  = ginv^[t1.1] (g^[t1.1 + (t2.1 - t1.1)] a0) := by rw [← hadd]
                _ = g^[t2.1 - t1.1] a0 := hginv_g t1.1 (t2.1 - t1.1)
            have hright : ginv^[t1.1] (g^[t1.1] a0) = a0 := by
              simpa using hginv_g t1.1 0
            calc g^[t2.1 - t1.1] a0 = ginv^[t1.1] (g^[t2.1] a0) := hleft.symm
              _ = ginv^[t1.1] (g^[t1.1] a0) := by rw [hveq]
              _ = a0 := hright
          · refine ⟨t1.1 - t2.1, by omega, by omega, ?_⟩
            have hadd : t1.1 = t2.1 + (t1.1 - t2.1) := by omega
            have hleft : ginv^[t2.1] (g^[t1.1] a0) = g^[t1.1 - t2.1] a0 := by
              calc ginv^[t2.1] (g^[t1.1] a0)
                  = ginv^[t2.1] (g^[t2.1 + (t1.1 - t2.1)] a0) := by rw [← hadd]
                _ = g^[t1.1 - t2.1] a0 := hginv_g t2.1 (t1.1 - t2.1)
            have hright : ginv^[t2.1] (g^[t2.1] a0) = a0 := by
              simpa using hginv_g t2.1 0
            calc g^[t1.1 - t2.1] a0 = ginv^[t2.1] (g^[t1.1] a0) := hleft.symm
              _ = ginv^[t2.1] (g^[t2.1] a0) := by rw [hveq]
              _ = a0 := hright
        obtain ⟨per, hp1, hp_le, hper_eq⟩ := hex_per
        have hg_S_mem : g^[S.card + 1] a0 ∈ E_orb := by
          refine Finset.mem_image.mpr ⟨S.card + 1 - per, Finset.mem_range.mpr (by omega), ?_⟩
          have hsplit : S.card + 1 = (S.card + 1 - per) + per := by omega
          calc g^[S.card + 1 - per] a0 = g^[S.card + 1 - per] (g^[per] a0) := by rw [hper_eq]
            _ = g^[(S.card + 1 - per) + per] a0 := (Function.iterate_add_apply g _ _ a0).symm
            _ = g^[S.card + 1] a0 := by rw [← hsplit]
        have hstep0_EO : ∀ x ∈ E_orb, step0 x ∈ O_orb :=
          fun x hx => Finset.mem_image_of_mem step0 hx
        have hstep0_OE : ∀ x ∈ O_orb, step0 x ∈ E_orb := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rw [h0_invol y (hE_sub hy)]
          exact hy
        have hstep1_OE : ∀ x ∈ O_orb, step1 x ∈ E_orb := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
          rw [Finset.mem_range] at ht
          have hge : step1 (step0 (g^[t] a0)) = g^[t + 1] a0 := by
            rw [Function.iterate_succ_apply']
          rw [hge]
          by_cases hlt : t + 1 < S.card + 1
          · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr hlt, rfl⟩
          · have heq : t + 1 = S.card + 1 := by omega
            rw [heq]
            exact hg_S_mem
        have hstep1_EO : ∀ x ∈ E_orb, step1 x ∈ O_orb := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
          rw [Finset.mem_range] at ht
          cases t with
          | zero =>
            rw [Function.iterate_zero_apply, ← hper_eq]
            have hp_add : per = (per - 1) + 1 := by omega
            rw [hp_add, Function.iterate_succ_apply']
            dsimp only [g]
            rw [h1_invol _ (h0_mem _ (hmem_k (per - 1) a0 ha0).1)]
            refine Finset.mem_image_of_mem step0 ?_
            exact Finset.mem_image.mpr ⟨per - 1, Finset.mem_range.mpr (by omega), rfl⟩
          | succ t =>
            rw [Function.iterate_succ_apply']
            dsimp only [g]
            rw [h1_invol _ (h0_mem _ (hmem_k t a0 ha0).1)]
            refine Finset.mem_image_of_mem step0 ?_
            exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
        -- Recurse on `S \ C`
        have hlt_rem : (S \ C).card < k := by
          have h1 : (S \ C).card < S.card := by
            refine Finset.card_lt_card ?_
            rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
            exact ⟨a0, ha0, fun h => (Finset.mem_sdiff.mp h).2 ha0_C⟩
          omega
        have hsdiff_sub : S \ C ⊆ S := Finset.sdiff_subset
        obtain ⟨c', hc'0, hc'1⟩ := ih (S \ C).card hlt_rem (S \ C) le_rfl
          (fun x hx y hy => h0_sym x (hsdiff_sub hx) y (hsdiff_sub hy))
          (fun x hx => h0_irr x (hsdiff_sub hx))
          (fun x hx y hy z hz => h0_fun x (hsdiff_sub hx) y (hsdiff_sub hy) z (hsdiff_sub hz))
          (fun x hx y hy => h1_sym x (hsdiff_sub hx) y (hsdiff_sub hy))
          (fun x hx => h1_irr x (hsdiff_sub hx))
          (fun x hx y hy z hz => h1_fun x (hsdiff_sub hx) y (hsdiff_sub hy) z (hsdiff_sub hz))
          (fun x hx y hy => hdisj x (hsdiff_sub hx) y (hsdiff_sub hy))
        let c : A → Fin 2 := fun x => if x ∈ E_orb then 0 else if x ∈ O_orb then 1 else c' x
        refine ⟨c, ?_, ?_⟩
        · intro x hx y hy hxy
          have hy_eq : step0 x = y := h0_uniq x hx y hy hxy
          subst hy_eq
          by_cases hxE : x ∈ E_orb
          · have hsO : step0 x ∈ O_orb := hstep0_EO x hxE
            have hsE : step0 x ∉ E_orb := Finset.disjoint_right.mp hEO_disj hsO
            dsimp only [c]
            simp [hxE, hsO, hsE]
          · by_cases hxO : x ∈ O_orb
            · have hsE : step0 x ∈ E_orb := hstep0_OE x hxO
              dsimp only [c]
              simp [hxE, hxO, hsE]
            · have hxC : x ∉ C := fun h => (Finset.mem_union.mp h).elim hxE hxO
              have hsC : step0 x ∉ C := by
                intro hs
                rcases Finset.mem_union.mp hs with hsE | hsO
                · have : step0 (step0 x) ∈ O_orb := hstep0_EO _ hsE
                  rw [h0_invol x hx] at this
                  exact hxO this
                · have : step0 (step0 x) ∈ E_orb := hstep0_OE _ hsO
                  rw [h0_invol x hx] at this
                  exact hxE this
              have hsE : step0 x ∉ E_orb := fun h => hsC (Finset.mem_union_left _ h)
              have hsO : step0 x ∉ O_orb := fun h => hsC (Finset.mem_union_right _ h)
              dsimp only [c]
              simp only [hxE, hxO, hsE, hsO, ↓reduceIte]
              exact hc'0 x (Finset.mem_sdiff.mpr ⟨hx, hxC⟩) (step0 x)
                (Finset.mem_sdiff.mpr ⟨h0_mem x hx, hsC⟩) hxy
        · intro x hx y hy hxy
          have hy_eq : step1 x = y := h1_uniq x hx y hy hxy
          subst hy_eq
          by_cases hxE : x ∈ E_orb
          · have hsO : step1 x ∈ O_orb := hstep1_EO x hxE
            have hsE : step1 x ∉ E_orb := Finset.disjoint_right.mp hEO_disj hsO
            dsimp only [c]
            simp [hxE, hsO, hsE]
          · by_cases hxO : x ∈ O_orb
            · have hsE : step1 x ∈ E_orb := hstep1_OE x hxO
              dsimp only [c]
              simp [hxE, hxO, hsE]
            · have hxC : x ∉ C := fun h => (Finset.mem_union.mp h).elim hxE hxO
              have hsC : step1 x ∉ C := by
                intro hs
                rcases Finset.mem_union.mp hs with hsE | hsO
                · have : step1 (step1 x) ∈ O_orb := hstep1_EO _ hsE
                  rw [h1_invol x hx] at this
                  exact hxO this
                · have : step1 (step1 x) ∈ E_orb := hstep1_OE _ hsO
                  rw [h1_invol x hx] at this
                  exact hxE this
              have hsE : step1 x ∉ E_orb := fun h => hsC (Finset.mem_union_left _ h)
              have hsO : step1 x ∉ O_orb := fun h => hsC (Finset.mem_union_right _ h)
              dsimp only [c]
              simp only [hxE, hxO, hsE, hsO, ↓reduceIte]
              exact hc'1 x (Finset.mem_sdiff.mpr ⟨hx, hxC⟩) (step1 x)
                (Finset.mem_sdiff.mpr ⟨h1_mem x hx, hsC⟩) hxy

/-- Abstract 2-matching coloring lemma: any finite set equipped with two symmetric,
irreflexive, unique-valued, disjoint relations possesses a proper 2-coloring. -/
theorem exists_two_coloring_of_two_matchings {A : Type} [DecidableEq A]
    (S : Finset A) (M0 M1 : A → A → Prop)
    (h0_sym : ∀ x ∈ S, ∀ y ∈ S, M0 x y → M0 y x)
    (h0_irr : ∀ x ∈ S, ¬ M0 x x)
    (h0_fun : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, M0 x y → M0 x z → y = z)
    (h1_sym : ∀ x ∈ S, ∀ y ∈ S, M1 x y → M1 y x)
    (h1_irr : ∀ x ∈ S, ¬ M1 x x)
    (h1_fun : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, M1 x y → M1 x z → y = z)
    (hdisj : ∀ x ∈ S, ∀ y ∈ S, ¬ (M0 x y ∧ M1 x y)) :
    ∃ c : A → Fin 2,
      (∀ x ∈ S, ∀ y ∈ S, M0 x y → c x ≠ c y) ∧
      (∀ x ∈ S, ∀ y ∈ S, M1 x y → c x ≠ c y) :=
  exists_two_coloring_of_two_matchings_aux M0 M1 S.card S le_rfl
    h0_sym h0_irr h0_fun h1_sym h1_irr h1_fun hdisj

/-- Every orientation `dir` with `outdeg <= 2` and `indeg <= 2` everywhere possesses a
compatible edge 2-coloring satisfying `(hout1, hin1)` and hence sub-2-regularity. -/
theorem exists_orient_compatible_coloring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {dir : V → V → Prop} [DecidableRel dir] (horient : IsOrient G dir)
    (hbal : ∀ v : V, outdeg dir v ≤ 2 ∧ indeg dir v ≤ 2) :
    ∃ c : Sym2 V → Fin 2,
      (∀ (i : Fin 2) (v : V), (Finset.univ.filter (fun w => dir v w ∧ c s(v, w) = i)).card ≤ 1) ∧
      (∀ (i : Fin 2) (v : V), (Finset.univ.filter (fun w => dir w v ∧ c s(w, v) = i)).card ≤ 1) ∧
      (∀ (i : Fin 2) (v : V), (colorClassV G c i).degree v ≤ 2) := by
  let S : Finset (V × V) := Finset.univ.filter (fun p => dir p.1 p.2)
  let M0 : (V × V) → (V × V) → Prop := fun a b => a ≠ b ∧ a.1 = b.1
  let M1 : (V × V) → (V × V) → Prop := fun a b => a ≠ b ∧ a.2 = b.2
  have h0_fun : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, M0 x y → M0 x z → y = z := by
    rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy ⟨z1, z2⟩ hz ⟨hxy, h1⟩ ⟨hxz, h2⟩
    rw [Finset.mem_filter] at hx hy hz
    dsimp only at h1 h2
    subst h1; subst h2
    by_contra hyz
    have hxy2 : x2 ≠ y2 := fun h => hxy (by ext <;> simp [h])
    have hxz2 : x2 ≠ z2 := fun h => hxz (by ext <;> simp [h])
    have hyz2 : y2 ≠ z2 := fun h => hyz (by ext <;> simp [h])
    have hsub : ({x2, y2, z2} : Finset V) ⊆ Finset.univ.filter (fun w => dir x1 w) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_filter]
      rcases hw with rfl | rfl | rfl
      · exact ⟨Finset.mem_univ _, hx.2⟩
      · exact ⟨Finset.mem_univ _, hy.2⟩
      · exact ⟨Finset.mem_univ _, hz.2⟩
    have hc := Finset.card_le_card hsub
    have htri : ({x2, y2, z2} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyz2]
      simp [hxy2, hxz2]
    have hob := (hbal x1).1
    change (Finset.univ.filter (fun w => dir x1 w)).card ≤ 2 at hob
    omega
  have h1_fun : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, M1 x y → M1 x z → y = z := by
    rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy ⟨z1, z2⟩ hz ⟨hxy, h1⟩ ⟨hxz, h2⟩
    rw [Finset.mem_filter] at hx hy hz
    dsimp only at h1 h2
    subst h1; subst h2
    by_contra hyz
    have hxy1 : x1 ≠ y1 := fun h => hxy (by ext <;> simp [h])
    have hxz1 : x1 ≠ z1 := fun h => hxz (by ext <;> simp [h])
    have hyz1 : y1 ≠ z1 := fun h => hyz (by ext <;> simp [h])
    have hsub : ({x1, y1, z1} : Finset V) ⊆ Finset.univ.filter (fun w => dir w x2) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_filter]
      rcases hw with rfl | rfl | rfl
      · exact ⟨Finset.mem_univ _, hx.2⟩
      · exact ⟨Finset.mem_univ _, hy.2⟩
      · exact ⟨Finset.mem_univ _, hz.2⟩
    have hc := Finset.card_le_card hsub
    have htri : ({x1, y1, z1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyz1]
      simp [hxy1, hxz1]
    have hib := (hbal x2).2
    change (Finset.univ.filter (fun w => dir w x2)).card ≤ 2 at hib
    omega
  obtain ⟨k, hk0, hk1⟩ := exists_two_coloring_of_two_matchings S M0 M1
    (fun _ _ _ _ h => ⟨h.1.symm, h.2.symm⟩)
    (fun _ _ h => h.1 rfl)
    h0_fun
    (fun _ _ _ _ h => ⟨h.1.symm, h.2.symm⟩)
    (fun _ _ h => h.1 rfl)
    h1_fun
    (fun a _ b _ ⟨h0, h1⟩ => h0.1 (Prod.ext h0.2 h1.2))
  let kSym : V → V → Fin 2 := fun x y =>
    if dir x y then k (x, y) else if dir y x then k (y, x) else 0
  have hkSym : ∀ x y : V, kSym x y = kSym y x := by
    intro x y
    dsimp only [kSym]
    by_cases hxy : dir x y <;> by_cases hyx : dir y x
    · exact False.elim (horient.antisym hxy hyx)
    · simp [hxy, hyx]
    · simp [hxy, hyx]
    · simp [hxy, hyx]
  let c : Sym2 V → Fin 2 := Sym2.lift ⟨kSym, hkSym⟩
  have hout1 : ∀ (i : Fin 2) (v : V),
      (Finset.univ.filter (fun w => dir v w ∧ c s(v, w) = i)).card ≤ 1 := by
    intro i v
    rw [Finset.card_le_one]
    intro w1 hw1 w2 hw2
    rw [Finset.mem_filter] at hw1 hw2
    by_contra hne
    have hm : M0 (v, w1) (v, w2) := ⟨fun h => hne (congrArg Prod.snd h), rfl⟩
    have hkn := hk0 (v, w1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1.2.1⟩)
      (v, w2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2.2.1⟩) hm
    have hc1 : c s(v, w1) = k (v, w1) := by dsimp only [c]; rw [Sym2.lift_mk]; simp [kSym, hw1.2.1]
    have hc2 : c s(v, w2) = k (v, w2) := by dsimp only [c]; rw [Sym2.lift_mk]; simp [kSym, hw2.2.1]
    exact hkn (hc1.symm.trans (hw1.2.2.trans hw2.2.2.symm |>.trans hc2))
  have hin1 : ∀ (i : Fin 2) (v : V),
      (Finset.univ.filter (fun w => dir w v ∧ c s(w, v) = i)).card ≤ 1 := by
    intro i v
    rw [Finset.card_le_one]
    intro w1 hw1 w2 hw2
    rw [Finset.mem_filter] at hw1 hw2
    by_contra hne
    have hm : M1 (w1, v) (w2, v) := ⟨fun h => hne (congrArg Prod.fst h), rfl⟩
    have hkn := hk1 (w1, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1.2.1⟩)
      (w2, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2.2.1⟩) hm
    have hc1 : c s(w1, v) = k (w1, v) := by dsimp only [c]; rw [Sym2.lift_mk]; simp [kSym, hw1.2.1]
    have hc2 : c s(w2, v) = k (w2, v) := by dsimp only [c]; rw [Sym2.lift_mk]; simp [kSym, hw2.2.1]
    exact hkn (hc1.symm.trans (hw1.2.2.trans hw2.2.2.symm |>.trans hc2))
  refine ⟨c, hout1, hin1, fun i v => ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let outS := Finset.univ.filter (fun w => dir v w ∧ c s(v, w) = i)
  let inS := Finset.univ.filter (fun w => dir w v ∧ c s(w, v) = i)
  have hsub : (colorClassV G c i).neighborFinset v ⊆ outS ∪ inS := by
    intro w hw
    rw [mem_neighborFinset, colorClassV_adj] at hw
    rw [Finset.mem_union]
    rcases horient.cover hw.1 with hf | hr
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hf, hw.2⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hr, by rw [Sym2.eq_swap]; exact hw.2⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le outS inS)
  have ho : outS.card ≤ 1 := hout1 i v
  have hi : inS.card ≤ 1 := hin1 i v
  omega

end TwoMatchingColoring

section EulerianCharacterization

private def sameTailPair {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 2) :
    (V × V) → (V × V) → Prop
  | (u1, v1), (u2, v2) =>
      u1 = u2 ∧ v1 ≠ v2 ∧ G.Adj u1 v1 ∧ G.Adj u1 v2 ∧
      (c s(u1, v1) = c s(u1, v2) ∨ G.degree u1 = 2)

/-- For `{2, 4}`-regular graphs, `HasTwoLF G` is equivalent to possessing an Eulerian
orientation (`outdeg = indeg`) and a compatible `(hout1, hin1)` coloring with no mono directed cycle. -/
theorem even24_hasTwoLF_iff_eulerian_no_mono_dircycle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : IsEvenDeg24 G) :
    HasTwoLF G ↔
      ∃ (dir : V → V → Prop) (_ : DecidableRel dir) (c : Sym2 V → Fin 2),
        IsOrient G dir ∧
        (∀ v : V, outdeg dir v = indeg dir v) ∧
        (∀ (i : Fin 2) (v : V),
          (Finset.univ.filter (fun w => dir v w ∧ c s(v, w) = i)).card ≤ 1) ∧
        (∀ (i : Fin 2) (v : V),
          (Finset.univ.filter (fun w => dir w v ∧ c s(w, v) = i)).card ≤ 1) ∧
        HasNoMonoDirCycle G dir c := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    have hcdeg := (isLinearColoringV_iff_degree G c).mp hc
    let S : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
    let Mrev : (V × V) → (V × V) → Prop :=
      fun a b => G.Adj a.1 a.2 ∧ b.1 = a.2 ∧ b.2 = a.1
    let Mpair : (V × V) → (V × V) → Prop := sameTailPair G c
    have hm_pair_fun : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, Mpair x y → Mpair x z → y = z := by
      rintro ⟨u, v1⟩ hx ⟨u2, v2⟩ hy ⟨u3, v3⟩ hz ⟨hu2, hne12, hadj1, hadj2, hor2⟩ ⟨hu3, hne13, _, hadj3, hor3⟩
      subst hu2; subst hu3
      suffices hv23 : v2 = v3 by exact Prod.ext rfl hv23
      by_cases hdeg2 : G.degree u = 2
      · have hsub : ({v1, v2, v3} : Finset V) ⊆ G.neighborFinset u := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [mem_neighborFinset]
          rcases hw with rfl | rfl | rfl <;> assumption
        by_contra hvne
        have htri : ({v1, v2, v3} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hvne]
          simp [hne12, hne13]
        have hcard := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2] at hcard
        omega
      · have hc2 : c s(u, v1) = c s(u, v2) := hor2.resolve_right hdeg2
        have hc3 : c s(u, v1) = c s(u, v3) := hor3.resolve_right hdeg2
        let col := c s(u, v1)
        have hsub : ({v1, v2, v3} : Finset V) ⊆ (colorClassV G c col).neighborFinset u := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rw [mem_neighborFinset, colorClassV_adj]
          rcases hw with rfl | rfl | rfl
          · exact ⟨hadj1, rfl⟩
          · exact ⟨hadj2, hc2.symm⟩
          · exact ⟨hadj3, hc3.symm⟩
        by_contra hvne
        have htri : ({v1, v2, v3} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hvne]
          simp [hne12, hne13]
        have hcard := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
        have hle2 := (hcdeg col).2 u
        omega
    obtain ⟨k, hkrev, hkpair⟩ := exists_two_coloring_of_two_matchings S Mrev Mpair
      (fun _ _ _ _ ⟨ha, h1, h2⟩ => ⟨by rw [h1, h2]; exact ha.symm, h2.symm, h1.symm⟩)
      (fun ⟨a1, a2⟩ _ ⟨ha, h1, _⟩ => ha.ne h1)
      (fun x _ y _ z _ ⟨_, h1⟩ ⟨_, h2⟩ => Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm))
      (fun ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ ⟨hu, hv, ha1, ha2, hor⟩ => by
        subst hu
        refine ⟨rfl, hv.symm, ha2, ha1, hor.imp (fun h => h.symm) id⟩)
      (fun ⟨u, v⟩ _ ⟨_, hv, _⟩ => hv rfl)
      hm_pair_fun
      (fun ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ ⟨⟨ha1, h1, _⟩, ⟨h2, _⟩⟩ => ha1.ne (h2.trans h1))
    let dir : V → V → Prop := fun u v => G.Adj u v ∧ k (u, v) = 0
    have horient : IsOrient G dir := by
      refine ⟨fun h => h.1, fun {u v} huv => ?_, fun {u v} h1 h2 => ?_⟩
      · have hne := hkrev (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
          (v, u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩) ⟨huv, rfl, rfl⟩
        have hlt1 := (k (u, v)).isLt
        have hlt2 := (k (v, u)).isLt
        by_cases hk0 : k (u, v) = 0
        · exact Or.inl ⟨huv, hk0⟩
        · have hk1 : k (v, u) = 0 := by omega
          exact Or.inr ⟨huv.symm, hk1⟩
      · have hne := hkrev (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩)
          (v, u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1⟩) ⟨h1.1, rfl, rfl⟩
        exact hne (h1.2.trans h2.2.symm)
    have hpair_opp : ∀ u v1 v2 : V, G.Adj u v1 → G.Adj u v2 → v1 ≠ v2 →
        (c s(u, v1) = c s(u, v2) ∨ G.degree u = 2) → (dir u v1 ↔ dir v2 u) := by
      intro u v1 v2 h1 h2 hne hor
      have hm : Mpair (u, v1) (u, v2) := ⟨rfl, hne, h1, h2, hor⟩
      have hk_ne := hkpair (u, v1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        (u, v2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩) hm
      have hrev := hkrev (u, v2) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
        (v2, u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.symm⟩) ⟨h2, rfl, rfl⟩
      dsimp only [dir]
      constructor
      · intro ha1
        refine ⟨h2.symm, ?_⟩
        omega
      · intro ha2
        refine ⟨h1, ?_⟩
        omega
    have hdeg_split4 : ∀ u : V, G.degree u = 4 →
        (colorClassV G c 0).degree u = 2 ∧ (colorClassV G c 1).degree u = 2 := by
      intro u hu4
      have hsum := sum_colorClass_degrees G c u
      have h0 := (hcdeg 0).2 u
      have h1 := (hcdeg 1).2 u
      omega
    have heul_and_one : ∀ u : V,
        outdeg dir u = indeg dir u ∧
        (∀ i : Fin 2, (Finset.univ.filter (fun w => dir u w ∧ c s(u, w) = i)).card ≤ 1) ∧
        (∀ i : Fin 2, (Finset.univ.filter (fun w => dir w u ∧ c s(w, u) = i)).card ≤ 1) := by
      intro u
      rcases heven u with hu2 | hu4
      · have hc2 : (G.neighborFinset u).card = 2 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hu2]
        obtain ⟨v1, v2, hvne, hpair⟩ := Finset.card_eq_two.mp hc2
        have h1 : G.Adj u v1 := ((mem_neighborFinset ..).mp (hpair ▸ Finset.mem_insert_self _ _))
        have h2 : G.Adj u v2 := ((mem_neighborFinset ..).mp
          (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hopp := hpair_opp u v1 v2 h1 h2 hvne (Or.inr hu2)
        have hdis1 : ¬ (dir u v1 ∧ dir v1 u) := fun h => horient.antisym h.1 h.2
        have hdis2 : ¬ (dir u v2 ∧ dir v2 u) := fun h => horient.antisym h.1 h.2
        have hout1_c : outdeg dir u = 1 := by
          rcases horient.cover h1 with h1f | h1r
          · have h2r : dir v2 u := hopp.mp h1f
            have h2f : ¬ dir u v2 := fun h => hdis2 ⟨h, h2r⟩
            have hset : Finset.univ.filter (fun w => dir u w) = {v1} := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hw
                have hmem : w ∈ ({v1, v2} : Finset V) :=
                  hpair ▸ (mem_neighborFinset ..).mpr (horient.adj hw)
                rcases Finset.mem_insert.mp hmem with rfl | hmem2
                · rfl
                · rw [Finset.mem_singleton] at hmem2
                  subst hmem2
                  exact False.elim (h2f hw)
              · rintro rfl; exact h1f
            rw [outdeg, hset, Finset.card_singleton]
          · have h2f : dir u v2 := by
              by_contra hnf
              have h2r : dir v2 u := (horient.cover h2).resolve_left hnf
              exact hdis1 ⟨hopp.mpr h2r, h1r⟩
            have h1f : ¬ dir u v1 := fun h => hdis1 ⟨h, h1r⟩
            have hset : Finset.univ.filter (fun w => dir u w) = {v2} := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hw
                have hmem : w ∈ ({v1, v2} : Finset V) :=
                  hpair ▸ (mem_neighborFinset ..).mpr (horient.adj hw)
                rcases Finset.mem_insert.mp hmem with rfl | hmem2
                · exact False.elim (h1f hw)
                · exact Finset.mem_singleton.mp hmem2
              · rintro rfl; exact h2f
            rw [outdeg, hset, Finset.card_singleton]
        have hsum_d := outdeg_add_indeg_eq_degree G horient u
        have hind1_c : indeg dir u = 1 := by omega
        refine ⟨by omega, fun i => ?_, fun i => ?_⟩
        · have hsub : Finset.univ.filter (fun w => dir u w ∧ c s(u, w) = i) ⊆
              Finset.univ.filter (fun w => dir u w) := by
            intro w hw
            rw [Finset.mem_filter] at hw ⊢
            exact ⟨hw.1, hw.2.1⟩
          have := Finset.card_le_card hsub
          change (Finset.univ.filter (fun w => dir u w ∧ c s(u, w) = i)).card ≤ outdeg dir u at this
          omega
        · have hsub : Finset.univ.filter (fun w => dir w u ∧ c s(w, u) = i) ⊆
              Finset.univ.filter (fun w => dir w u) := by
            intro w hw
            rw [Finset.mem_filter] at hw ⊢
            exact ⟨hw.1, hw.2.1⟩
          have := Finset.card_le_card hsub
          change (Finset.univ.filter (fun w => dir w u ∧ c s(w, u) = i)).card ≤ indeg dir u at this
          omega
      · have hci_1 : ∀ i : Fin 2,
            (Finset.univ.filter (fun w => dir u w ∧ c s(u, w) = i)).card = 1 ∧
            (Finset.univ.filter (fun w => dir w u ∧ c s(w, u) = i)).card = 1 := by
          intro i
          have hdi : ((colorClassV G c i).neighborFinset u).card = 2 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            fin_cases i
            · exact (hdeg_split4 u hu4).1
            · exact (hdeg_split4 u hu4).2
          obtain ⟨v1, v2, hvne, hpair⟩ := Finset.card_eq_two.mp hdi
          have h1c := (mem_neighborFinset ..).mp (hpair ▸ Finset.mem_insert_self _ _)
          have h2c := (mem_neighborFinset ..).mp
            (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rw [colorClassV_adj] at h1c h2c
          have hopp := hpair_opp u v1 v2 h1c.1 h2c.1 hvne (Or.inl (h1c.2.trans h2c.2.symm))
          have hdis1 : ¬ (dir u v1 ∧ dir v1 u) := fun h => horient.antisym h.1 h.2
          have hdis2 : ¬ (dir u v2 ∧ dir v2 u) := fun h => horient.antisym h.1 h.2
          rcases horient.cover h1c.1 with h1f | h1r
          · have h2r : dir v2 u := hopp.mp h1f
            have h2f : ¬ dir u v2 := fun h => hdis2 ⟨h, h2r⟩
            have h1r' : ¬ dir v1 u := fun h => hdis1 ⟨h1f, h⟩
            have hset_o : Finset.univ.filter (fun w => dir u w ∧ c s(u, w) = i) = {v1} := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨hw, hcw⟩
                have hmem : w ∈ ({v1, v2} : Finset V) :=
                  hpair ▸ (mem_neighborFinset ..).mpr ((colorClassV_adj G c i u w).mpr ⟨horient.adj hw, hcw⟩)
                rcases Finset.mem_insert.mp hmem with rfl | hmem2
                · rfl
                · rw [Finset.mem_singleton] at hmem2
                  subst hmem2
                  exact False.elim (h2f hw)
              · rintro rfl; exact ⟨h1f, h1c.2⟩
            have hset_i : Finset.univ.filter (fun w => dir w u ∧ c s(w, u) = i) = {v2} := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨hw, hcw⟩
                have hmem : w ∈ ({v1, v2} : Finset V) :=
                  hpair ▸ (mem_neighborFinset ..).mpr
                    ((colorClassV_adj G c i u w).mpr ⟨(horient.adj hw).symm, by rw [Sym2.eq_swap]; exact hcw⟩)
                rcases Finset.mem_insert.mp hmem with rfl | hmem2
                · exact False.elim (h1r' hw)
                · exact Finset.mem_singleton.mp hmem2
              · rintro rfl; exact ⟨h2r, by rw [Sym2.eq_swap]; exact h2c.2⟩
            rw [hset_o, hset_i, Finset.card_singleton, Finset.card_singleton]
            exact ⟨rfl, rfl⟩
          · have h2f : dir u v2 := by
              by_contra hnf
              exact hdis1 ⟨hopp.mpr ((horient.cover h2c.1).resolve_left hnf), h1r⟩
            have h1f' : ¬ dir u v1 := fun h => hdis1 ⟨h, h1r⟩
            have h2r' : ¬ dir v2 u := fun h => hdis2 ⟨h2f, h⟩
            have hset_o : Finset.univ.filter (fun w => dir u w ∧ c s(u, w) = i) = {v2} := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨hw, hcw⟩
                have hmem : w ∈ ({v1, v2} : Finset V) :=
                  hpair ▸ (mem_neighborFinset ..).mpr ((colorClassV_adj G c i u w).mpr ⟨horient.adj hw, hcw⟩)
                rcases Finset.mem_insert.mp hmem with rfl | hmem2
                · exact False.elim (h1f' hw)
                · exact Finset.mem_singleton.mp hmem2
              · rintro rfl; exact ⟨h2f, h2c.2⟩
            have hset_i : Finset.univ.filter (fun w => dir w u ∧ c s(w, u) = i) = {v1} := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨hw, hcw⟩
                have hmem : w ∈ ({v1, v2} : Finset V) :=
                  hpair ▸ (mem_neighborFinset ..).mpr
                    ((colorClassV G c i).adj_symm ((colorClassV_adj G c i w u).mpr ⟨horient.adj hw, hcw⟩))
                rcases Finset.mem_insert.mp hmem with rfl | hmem2
                · rfl
                · rw [Finset.mem_singleton] at hmem2
                  subst hmem2
                  exact False.elim (h2r' hw)
              · rintro rfl; exact ⟨h1r, by rw [Sym2.eq_swap]; exact h1c.2⟩
            rw [hset_o, hset_i, Finset.card_singleton, Finset.card_singleton]
            exact ⟨rfl, rfl⟩
        have ho_eq2 : outdeg dir u = 2 := by
          let s0 := Finset.univ.filter (fun w => dir u w ∧ c s(u, w) = 0)
          let s1 := Finset.univ.filter (fun w => dir u w ∧ c s(u, w) = 1)
          have hdisj_s : Disjoint s0 s1 := by
            rw [Finset.disjoint_left]
            intro w h0 h1
            rw [Finset.mem_filter] at h0 h1
            have : (0 : Fin 2) = 1 := h0.2.2.symm.trans h1.2.2
            omega
          have hu_eq : Finset.univ.filter (fun w => dir u w) = s0 ∪ s1 := by
            ext w
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, s0, s1]
            constructor
            · intro hw
              by_cases h0 : c s(u, w) = 0
              · exact Or.inl ⟨hw, h0⟩
              · exact Or.inr ⟨hw, by omega⟩
            · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
          rw [outdeg, hu_eq, Finset.card_union_of_disjoint hdisj_s, (hci_1 0).1, (hci_1 1).1]
        have hsum_d := outdeg_add_indeg_eq_degree G horient u
        refine ⟨by omega, fun i => ?_, fun i => ?_⟩
        · exact le_of_eq (hci_1 i).1
        · exact le_of_eq (hci_1 i).2
    refine ⟨dir, inferInstance, c, horient, fun v => (heul_and_one v).1,
      fun i v => (heul_and_one v).2.1 i, fun i v => (heul_and_one v).2.2 i,
      fun i _ p hp _ => (hcdeg i).1 p hp⟩
  · rintro ⟨dir, _, c, horient, _, hout1, hin1, hnocyc⟩
    exact (hasTwoLF_of_orient_no_mono_dircycle G dir horient c hout1 hin1 hnocyc).2

end EulerianCharacterization

section AlternatingReachability

/-- Alternating reachability from a monochromatic cycle vertex set `V_C` in color `a`. -/
inductive AltReach {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → Fin 2) (a : Fin 2) (V_C : Finset V) : Fin 2 → V → Prop
  | base {u : V} : u ∈ V_C → AltReach G c a V_C a u
  | step {i : Fin 2} {u w : V} :
      AltReach G c a V_C i u → G.degree u = 4 →
      (colorClassV G c (1 - i)).Adj u w →
      AltReach G c a V_C (1 - i) w

private lemma exists_adj_in_support_of_nonempty_edges {V : Type} {H : SimpleGraph V} :
    ∀ {x y : V} (p : H.Walk x y), p.edges ≠ [] → ∀ {u : V}, u ∈ p.support →
      ∃ v ∈ p.support, H.Adj u v
  | _, _, .nil, hne, _, _ => False.elim (hne rfl)
  | a, _, .cons (v := b) h q, _, u, hu => by
    rw [Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | huq
    · exact ⟨b, by simp [Walk.support_cons], h⟩
    · cases q with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at huq
        subst huq
        exact ⟨a, by simp [Walk.support_cons], h.symm⟩
      | cons h2 q2 =>
        obtain ⟨v, hv_supp, hadj⟩ :=
          exists_adj_in_support_of_nonempty_edges (Walk.cons h2 q2) (by simp) huq
        exact ⟨v, by rw [Walk.support_cons]; exact List.mem_cons_of_mem a hv_supp, hadj⟩

/-- Every monochromatic cycle in a sub-2-regular coloring of a 2-degenerate `{2, 4}`-regular
graph reaches a degree-2 vertex via alternating edges. -/
theorem alt_reach_hits_deg2_of_evenDeg24 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (heven : IsEvenDeg24 G)
    (c : Sym2 V → Fin 2) (hsub : ∀ i : Fin 2, ∀ v : V, (colorClassV G c i).degree v ≤ 2)
    (a : Fin 2) {v0 : V} (p : (colorClassV G c a).Walk v0 v0) (hp : p.IsCycle) :
    ∃ z : V, (AltReach G c a p.support.toFinset 0 z ∨
      AltReach G c a p.support.toFinset 1 z) ∧ G.degree z = 2 := by
  classical
  let V_C : Finset V := p.support.toFinset
  by_contra hnone
  let U : Finset V := Finset.univ.filter (fun u => AltReach G c a V_C 0 u ∨ AltReach G c a V_C 1 u)
  have hU_ne : U.Nonempty := by
    refine ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ v0, ?_⟩⟩
    have hv0_C : v0 ∈ V_C := List.mem_toFinset.mpr (Walk.start_mem_support p)
    have hbase := AltReach.base (G := G) (c := c) (a := a) hv0_C
    fin_cases a
    · exact Or.inl hbase
    · exact Or.inr hbase
  obtain ⟨u, huU, hu_le⟩ := hdeg U hU_ne
  have hu_alt : AltReach G c a V_C 0 u ∨ AltReach G c a V_C 1 u := (Finset.mem_filter.mp huU).2
  have hu_deg2 : G.degree u ≠ 2 := fun hu2 => hnone ⟨u, hu_alt, hu2⟩
  have hu4 : G.degree u = 4 := (heven u).resolve_left hu_deg2
  have hcol_split : (colorClassV G c 0).degree u = 2 ∧ (colorClassV G c 1).degree u = 2 := by
    have hs := sum_colorClass_degrees G c u
    have h0 := hsub 0 u
    have h1 := hsub 1 u
    omega
  have hboth_deg : ∀ j : Fin 2, ((colorClassV G c j).neighborFinset u).card = 2 := by
    intro j
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    fin_cases j
    · exact hcol_split.1
    · exact hcol_split.2
  have hReach_ge3 : ∀ i : Fin 2, AltReach G c a V_C i u → 3 ≤ (U.filter (G.Adj u)).card := by
    intro i hri
    have hall_other : (colorClassV G c (1 - i)).neighborFinset u ⊆ U.filter (G.Adj u) := by
      intro w hw
      rw [mem_neighborFinset, colorClassV_adj] at hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩, hw.1⟩
      have hnext := AltReach.step hri hu4 ((colorClassV_adj G c (1 - i) u w).mpr hw)
      fin_cases i
      · exact Or.inr hnext
      · exact Or.inl hnext
    have hex_self : ∃ v : V, v ∈ (colorClassV G c i).neighborFinset u ∧ v ∈ U.filter (G.Adj u) := by
      cases hri with
      | base huC =>
        have hp_ne : p.edges ≠ [] := by
          intro hnil
          have := hp.three_le_length
          rw [← Walk.length_edges, hnil, List.length_nil] at this
          omega
        obtain ⟨v, hv_supp, hadj⟩ :=
          exists_adj_in_support_of_nonempty_edges p hp_ne (List.mem_toFinset.mp huC)
        have hvC : v ∈ V_C := List.mem_toFinset.mpr hv_supp
        have hvU : v ∈ U := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
          have hvb := AltReach.base (G := G) (c := c) (a := a) hvC
          fin_cases a
          · exact Or.inl hvb
          · exact Or.inr hvb
        have hadjG : G.Adj u v := ((colorClassV_adj G c a u v).mp hadj).1
        exact ⟨v, (mem_neighborFinset ..).mpr hadj, Finset.mem_filter.mpr ⟨hvU, hadjG⟩⟩
      | @step j x _ hxj _ hxadj =>
        have hxU : x ∈ U := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
          fin_cases j
          · exact Or.inl hxj
          · exact Or.inr hxj
        have hx_col : (colorClassV G c (1 - j)).Adj u x := (colorClassV G c (1 - j)).adj_symm hxadj
        have hadjG : G.Adj u x := ((colorClassV_adj G c (1 - j) u x).mp hx_col).1
        exact ⟨x, (mem_neighborFinset ..).mpr hx_col, Finset.mem_filter.mpr ⟨hxU, hadjG⟩⟩
    obtain ⟨v, hv_nbr, hv_filt⟩ := hex_self
    have hv_not : v ∉ (colorClassV G c (1 - i)).neighborFinset u := by
      intro hv_other
      rw [mem_neighborFinset, colorClassV_adj] at hv_nbr hv_other
      have heq : i = 1 - i := hv_nbr.2.symm.trans hv_other.2
      omega
    have hsub_ins : insert v ((colorClassV G c (1 - i)).neighborFinset u) ⊆ U.filter (G.Adj u) :=
      Finset.insert_subset_iff.mpr ⟨hv_filt, hall_other⟩
    have hc := Finset.card_le_card hsub_ins
    rw [Finset.card_insert_of_notMem hv_not, hboth_deg (1 - i)] at hc
    exact hc
  rcases hu_alt with hu0 | hu1
  · have := hReach_ge3 0 hu0
    omega
  · have := hReach_ge3 1 hu1
    omega

end AlternatingReachability

end Arxiv200706066Even24OrientCore
