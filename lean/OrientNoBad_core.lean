import MinimalCounterexample_core
import MinimalCounterexampleSparse23_core
import BipartiteTwoDegenerate_core

/-!
Phase 15 — Universal NoBadComp Orientation & Monochromatic Directed-Cycle Reduction (`OrientNoBad_core`).

1. `IsOrient`, `outdeg`, `indeg`, `outdeg_add_indeg_eq_degree`: Orientations of simple graphs and degree identities.
2. `exists_initial_outdeg_le_two`: Every 2-degenerate graph has an orientation with `outdeg <= 2` everywhere
   (via `exists_two_deg_rank` from `BipartiteTwoDegenerate_core`).
3. `flipEdge`, `exists_simple_dir_path`, `reverse_dir_path_orient`: Reversing a simple directed path from `s`
   to `t` preserves `IsOrient`, drops `outdeg(s)` by 1, raises `outdeg(t)` by 1, and leaves all interior
   out-degrees unchanged.
4. `exists_deg_lt_four_reach_of_v4_outdeg_lt_two`, `exists_outdeg_le_two_v4_eq_two`: Every `(2,3)`-sparse
   graph with `maxDegree <= 4` (and hence every 2-degenerate graph with `maxDegree <= 4`) has an orientation
   with `outdeg(v) <= 2` everywhere and `outdeg(v) = 2` on every degree-4 vertex (zero BAD components).
5. `HasNoMonoDirCycle`, `hasTwoLF_of_orient_no_mono_dircycle`: Any edge 2-coloring of an oriented graph with
   `outdeg_i(v) <= 1`, `indeg_i(v) <= 1`, and no monochromatic directed cycle is a valid 2-linear forest coloring.
-/

namespace Arxiv200706066OrientNoBadCore

open SimpleGraph Finset Arxiv200706066Core Arxiv200706066Sparse23Core Arxiv200706066BipCore

section OrientDefs

/-- An orientation `dir` assigns a unique direction to every edge of `G`. -/
structure IsOrient {V : Type} (G : SimpleGraph V) (dir : V → V → Prop) : Prop where
  adj : ∀ {u v : V}, dir u v → G.Adj u v
  cover : ∀ {u v : V}, G.Adj u v → dir u v ∨ dir v u
  antisym : ∀ {u v : V}, dir u v → ¬ dir v u

def outdeg {V : Type} [Fintype V] (dir : V → V → Prop) [DecidableRel dir] (u : V) : ℕ :=
  (Finset.univ.filter (fun v => dir u v)).card

def indeg {V : Type} [Fintype V] (dir : V → V → Prop) [DecidableRel dir] (u : V) : ℕ :=
  (Finset.univ.filter (fun v => dir v u)).card

lemma outdeg_add_indeg_eq_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {dir : V → V → Prop} [DecidableRel dir] (horient : IsOrient G dir) (u : V) :
    outdeg dir u + indeg dir u = G.degree u := by
  rw [outdeg, indeg, ← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint]
  · congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
    exact ⟨fun hv => hv.elim horient.adj (fun hvu => (horient.adj hvu).symm), horient.cover⟩
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact horient.antisym hv1 hv2

/-- Predicate stating that every edge traversed along a walk `p` follows `dir`. -/
inductive WalkForward {V : Type} {H : SimpleGraph V} (dir : V → V → Prop) :
    ∀ {u v : V}, H.Walk u v → Prop
  | nil {u : V} : WalkForward dir (Walk.nil : H.Walk u u)
  | cons {u v w : V} {h : H.Adj u v} {q : H.Walk v w} :
      dir u v → WalkForward dir q → WalkForward dir (Walk.cons h q)

lemma walkForward_cons_iff {V : Type} {H : SimpleGraph V} (dir : V → V → Prop)
    {u v w : V} {h : H.Adj u v} {q : H.Walk v w} :
    WalkForward dir (Walk.cons h q) ↔ dir u v ∧ WalkForward dir q := by
  constructor
  · intro hf
    cases hf with
    | cons h1 h2 => exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact .cons h1 h2

def HasNoMonoDirCycle {V : Type} (G : SimpleGraph V) (dir : V → V → Prop)
    (c : Sym2 V → Fin 2) : Prop :=
  ∀ (i : Fin 2) (u : V) (p : (colorClassV G c i).Walk u u), p.IsCycle → ¬ WalkForward dir p

end OrientDefs

section InitialAndPathReversal

lemma exists_initial_outdeg_le_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : IsDegenerateV G 2) :
    ∃ (dir : V → V → Prop) (_ : DecidableRel dir), IsOrient G dir ∧ ∀ v : V, outdeg dir v ≤ 2 := by
  obtain ⟨rank, hinj, hback⟩ := exists_two_deg_rank G hdeg
  let dir : V → V → Prop := fun u v => G.Adj u v ∧ rank v < rank u
  refine ⟨dir, inferInstance, ⟨fun h => h.1, fun {u v} huv => ?_, fun h1 h2 => by omega⟩, fun v => ?_⟩
  · have hne : rank u ≠ rank v := fun heq => huv.ne (hinj heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ⟨huv.symm, hlt⟩
    · exact Or.inl ⟨huv, hgt⟩
  · exact hback v

private lemma walkForward_suffix_of_mem_support {V : Type} {G : SimpleGraph V}
    {dir : V → V → Prop} :
    ∀ {a b : V} (p : G.Walk a b), p.IsPath → WalkForward dir p → ∀ {u : V}, u ∈ p.support →
      ∃ r : G.Walk u b, r.IsPath ∧ WalkForward dir r ∧ r.support.Sublist p.support
  | _, _, .nil, hp, hf, u, hu => by
    simp only [Walk.support_nil, List.mem_singleton] at hu
    subst hu
    exact ⟨.nil, hp, hf, List.Sublist.refl _⟩
  | a, _, .cons h q, hp, hf, u, hu => by
    rw [walkForward_cons_iff] at hf
    rw [Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | huq
    · exact ⟨.cons h q, hp, walkForward_cons_iff dir |>.mpr hf, List.Sublist.refl _⟩
    · obtain ⟨r, hrp, hrf, hrsub⟩ := walkForward_suffix_of_mem_support q hp.of_cons hf.2 huq
      exact ⟨r, hrp, hrf, hrsub.trans (List.sublist_cons_self _ _)⟩

lemma exists_simple_dir_path {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {dir : V → V → Prop} :
    ∀ {s t : V} (p : G.Walk s t), WalkForward dir p →
      ∃ q : G.Walk s t, q.IsPath ∧ WalkForward dir q
  | _, _, .nil, hf => ⟨.nil, Walk.IsPath.nil, hf⟩
  | a, _, .cons h q, hf => by
    rw [walkForward_cons_iff] at hf
    obtain ⟨q', hq'p, hq'f⟩ := exists_simple_dir_path q hf.2
    by_cases ha : a ∈ q'.support
    · obtain ⟨r, hrp, hrf, _⟩ := walkForward_suffix_of_mem_support q' hq'p hq'f ha
      exact ⟨r, hrp, hrf⟩
    · refine ⟨.cons h q', ?_, (walkForward_cons_iff dir).mpr ⟨hf.1, hq'f⟩⟩
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      exact ⟨ha, hq'p.support_nodup⟩

def flipEdge {V : Type} [DecidableEq V] (dir : V → V → Prop) (a c : V) (u v : V) : Prop :=
  if s(u, v) = s(a, c) then dir v u else dir u v

instance instDecidableRelFlipEdge {V : Type} [DecidableEq V]
    (dir : V → V → Prop) [DecidableRel dir] (a c : V) : DecidableRel (flipEdge dir a c) :=
  fun u v => inferInstanceAs (Decidable (if s(u, v) = s(a, c) then dir v u else dir u v))

lemma isOrient_flipEdge {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {dir : V → V → Prop} (horient : IsOrient G dir) (a c : V) :
    IsOrient G (flipEdge dir a c) := by
  refine ⟨fun {u v} h => ?_, fun {u v} h => ?_, fun {u v} h1 h2 => ?_⟩
  · dsimp only [flipEdge] at h
    split_ifs at h
    · exact (horient.adj h).symm
    · exact horient.adj h
  · dsimp only [flipEdge]
    rw [Sym2.eq_swap (a := v) (b := u)]
    split_ifs
    · exact (horient.cover h).symm
    · exact horient.cover h
  · dsimp only [flipEdge] at h1 h2
    rw [Sym2.eq_swap (a := v) (b := u)] at h2
    split_ifs at h1 h2
    · exact horient.antisym h2 h1
    · exact horient.antisym h1 h2

lemma outdeg_flipEdge {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {dir : V → V → Prop} [DecidableRel dir]
    (horient : IsOrient G dir) {a c : V} (hac : dir a c) (z : V) :
    outdeg (flipEdge dir a c) z + (if z = a then 1 else 0) =
      outdeg dir z + (if z = c then 1 else 0) := by
  have hne : a ≠ c := (horient.adj hac).ne
  by_cases hza : z = a
  · subst hza
    have hzc : z ≠ c := hne
    simp only [outdeg, ↓reduceIte, hzc]
    have hcmem : c ∈ Finset.univ.filter (fun v => dir z v) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, hac⟩
    have heq : Finset.univ.filter (fun v => flipEdge dir z c z v) =
        (Finset.univ.filter (fun v => dir z v)).erase c := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      dsimp only [flipEdge]
      by_cases hvc : v = c
      · subst hvc
        rw [if_pos rfl]
        simp only [ne_eq, not_true_eq_false, false_and, iff_false]
        exact horient.antisym hac
      · have hsne : s(z, v) ≠ s(z, c) := by
          intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hvc h2
          · exact hne h1
        rw [if_neg hsne]
        exact ⟨fun h => ⟨hvc, h⟩, fun h => h.2⟩
    rw [heq, Finset.card_erase_add_one hcmem, Nat.add_zero]
  · by_cases hzc : z = c
    · subst hzc
      simp only [outdeg, hza, ↓reduceIte, Nat.add_zero]
      have hanot : a ∉ Finset.univ.filter (fun v => dir z v) := by
        intro hm
        rw [Finset.mem_filter] at hm
        exact horient.antisym hac hm.2
      have heq : Finset.univ.filter (fun v => flipEdge dir a z z v) =
          insert a (Finset.univ.filter (fun v => dir z v)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        dsimp only [flipEdge]
        by_cases hva : v = a
        · subst hva
          rw [Sym2.eq_swap, if_pos rfl]
          exact ⟨fun _ => Or.inl rfl, fun _ => hac⟩
        · have hsne : s(z, v) ≠ s(a, z) := by
            intro h
            rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hne h1.symm
            · exact hva h2
          rw [if_neg hsne]
          exact ⟨fun h => Or.inr h, fun h => h.resolve_left hva⟩
      rw [heq, Finset.card_insert_of_notMem hanot]
    · simp only [outdeg, hza, hzc, ↓reduceIte, Nat.add_zero]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [flipEdge]
      have hsne : s(z, v) ≠ s(a, c) := by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hza h1
        · exact hzc h1
      rw [if_neg hsne]

private lemma walkForward_flipEdge_of_notMem {V : Type} [DecidableEq V]
    {G : SimpleGraph V} {dir : V → V → Prop} {a b : V} :
    ∀ {u v : V} (q : G.Walk u v), s(a, b) ∉ q.edges → WalkForward dir q →
      WalkForward (flipEdge dir a b) q
  | _, _, .nil, _, _ => .nil
  | x, _, .cons h q, hnot, hf => by
    rw [Walk.edges_cons, List.mem_cons, not_or] at hnot
    rw [walkForward_cons_iff] at hf ⊢
    refine ⟨?_, walkForward_flipEdge_of_notMem q hnot.2 hf.2⟩
    dsimp only [flipEdge]
    rw [if_neg (Ne.symm hnot.1)]
    exact hf.1

lemma reverse_dir_path_orient {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ {s t : V} (p : G.Walk s t), p.IsTrail →
      ∀ (dir : V → V → Prop) [DecidableRel dir], IsOrient G dir → WalkForward dir p →
      ∃ (dir' : V → V → Prop) (_ : DecidableRel dir'),
        IsOrient G dir' ∧
        ∀ z : V, outdeg dir' z + (if z = s then 1 else 0) = outdeg dir z + (if z = t then 1 else 0) := by
  intro s t p
  induction p with
  | nil =>
    intro _ dir _ horient _
    exact ⟨dir, inferInstance, horient, fun _ => rfl⟩
  | @cons a b t h q ih =>
    intro hp dir _ horient hf
    rw [walkForward_cons_iff] at hf
    let dir1 := flipEdge dir a b
    have hforient1 : IsOrient G dir1 := isOrient_flipEdge horient a b
    have hnot : s(a, b) ∉ q.edges := by
      have hnd := hp.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hq_fwd1 : WalkForward dir1 q := walkForward_flipEdge_of_notMem q hnot hf.2
    obtain ⟨dir', _, horient', hout'⟩ := ih hp.of_cons dir1 hforient1 hq_fwd1
    refine ⟨dir', inferInstance, horient', fun z => ?_⟩
    have hstep : outdeg dir1 z + (if z = a then 1 else 0) = outdeg dir z + (if z = b then 1 else 0) := by
      convert outdeg_flipEdge horient hf.1 z
    have hstep' := hout' z
    omega

end InitialAndPathReversal

section UniversalNoBadComp

lemma sum_indeg_le_inducedEdgeCount_of_closed {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {dir : V → V → Prop} [DecidableRel dir] (horient : IsOrient G dir)
    (R : Finset V) (hclosed : ∀ ⦃x y : V⦄, x ∈ R → dir y x → y ∈ R) :
    ∑ x ∈ R, indeg dir x ≤ inducedEdgeCount G R := by
  have hind_eq : ∀ x ∈ R, indeg dir x = (R.filter (fun y => dir y x)).card := by
    intro x hx
    dsimp only [indeg]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hy => ⟨hclosed hx hy, hy⟩, fun hy => hy.2⟩
  rw [Finset.sum_congr rfl hind_eq, ← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun q : Σ _ : V, V => s(q.2, q.1)) ?_ ?_
  · rintro ⟨x, y⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hmem
    have hyx : dir y x := hmem.2.2
    simp only [Finset.mem_coe, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
    refine ⟨horient.adj hyx, fun v hv => ?_⟩
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hmem.2.1
    · exact hmem.1
  · rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at h1 h2
    dsimp only at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exfalso
      exact horient.antisym h1.2.2 h2.2.2

lemma exists_deg_lt_four_reach_of_v4_outdeg_lt_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsp : IsSparse23V G) (hmax : G.maxDegree ≤ 4)
    {dir : V → V → Prop} [DecidableRel dir] (horient : IsOrient G dir)
    (hout : ∀ x : V, outdeg dir x ≤ 2)
    {v : V} (hv4 : G.degree v = 4) (hvlt : outdeg dir v < 2) :
    ∃ (u : V) (p : G.Walk u v), G.degree u < 4 ∧ WalkForward dir p := by
  classical
  let R : Finset V := Finset.univ.filter (fun x => ∃ p : G.Walk x v, WalkForward dir p)
  have hvR : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨Walk.nil, .nil⟩⟩
  have hclosed : ∀ ⦃x y : V⦄, x ∈ R → dir y x → y ∈ R := by
    intro x y hx hyx
    rw [Finset.mem_filter] at hx ⊢
    rcases hx.2 with ⟨p, hp⟩
    exact ⟨Finset.mem_univ y, ⟨Walk.cons (horient.adj hyx) p, .cons hyx hp⟩⟩
  have hind_v : 3 ≤ indeg dir v := by
    have hs := outdeg_add_indeg_eq_degree G horient v
    omega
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
  have hdeg4 : ∀ x ∈ R, G.degree x = 4 := by
    intro x hx
    have hx_ge : 4 ≤ G.degree x := by
      have hxR := (Finset.mem_filter.mp hx).2
      rcases hxR with ⟨p, hp⟩
      by_contra hlt
      exact hnone ⟨x, p, by omega, hp⟩
    have hx_le : G.degree x ≤ 4 := (G.degree_le_maxDegree x).trans hmax
    omega
  have hsum_ind_lb : 2 * R.card + 1 ≤ ∑ x ∈ R, indeg dir x := by
    rw [← Finset.add_sum_erase R (fun x => indeg dir x) hvR]
    have hrest : ∀ x ∈ R.erase v, 2 ≤ indeg dir x := by
      intro x hx
      have hxR : x ∈ R := Finset.mem_of_mem_erase hx
      have hs := outdeg_add_indeg_eq_degree G horient x
      have hx4 := hdeg4 x hxR
      have hox := hout x
      omega
    have hsum_rest : ∑ _x ∈ R.erase v, 2 ≤ ∑ x ∈ R.erase v, indeg dir x :=
      Finset.sum_le_sum hrest
    have hconst : ∑ _x ∈ R.erase v, 2 = 2 * (R.erase v).card := by
      rw [Finset.sum_const, smul_eq_mul]
      omega
    have her : (R.erase v).card + 1 = R.card := Finset.card_erase_add_one hvR
    omega
  have hsum_ind_ub : ∑ x ∈ R, indeg dir x ≤ inducedEdgeCount G R :=
    sum_indeg_le_inducedEdgeCount_of_closed G horient R hclosed
  have hsp_R : inducedEdgeCount G R ≤ 2 * R.card - 3 := hsp R hR_card2
  omega

private lemma exists_outdeg_le_two_v4_eq_two_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsp : IsSparse23V G) (hmax : G.maxDegree ≤ 4) :
    ∀ (k : ℕ) (dir : V → V → Prop) [DecidableRel dir],
      IsOrient G dir → (∀ x : V, outdeg dir x ≤ 2) →
      2 * Fintype.card V - (∑ x : V, if G.degree x = 4 then outdeg dir x else 0) ≤ k →
      ∃ (dir' : V → V → Prop) (_ : DecidableRel dir'),
        IsOrient G dir' ∧ (∀ x : V, outdeg dir' x ≤ 2) ∧ (∀ x : V, G.degree x = 4 → outdeg dir' x = 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro dir _ horient hout hk
    by_cases hdone : ∀ x : V, G.degree x = 4 → outdeg dir x = 2
    · exact ⟨dir, inferInstance, horient, hout, hdone⟩
    · push Not at hdone
      obtain ⟨v, hv4, hv_ne2⟩ := hdone
      have hv_lt2 : outdeg dir v < 2 := by
        have hv_le := hout v
        omega
      obtain ⟨u, p, hu_lt4, hp_fwd⟩ :=
        exists_deg_lt_four_reach_of_v4_outdeg_lt_two G hsp hmax horient hout hv4 hv_lt2
      have huv : u ≠ v := fun h => by subst h; omega
      obtain ⟨q, hqp, hqf⟩ := exists_simple_dir_path p hp_fwd
      obtain ⟨dir', _, horient', hout_eq⟩ :=
        reverse_dir_path_orient G q hqp.isTrail dir horient hqf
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
      have hv_inc : outdeg dir' v = outdeg dir v + 1 := by
        have hv_eq := hout_eq v
        simp only [huv.symm, ↓reduceIte] at hv_eq
        exact hv_eq
      let f : V → ℕ := fun x => if G.degree x = 4 then outdeg dir x else 0
      let f' : V → ℕ := fun x => if G.degree x = 4 then outdeg dir' x else 0
      have hsum_eq_rest : ∑ x ∈ Finset.univ.erase v, f' x = ∑ x ∈ Finset.univ.erase v, f x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
        dsimp only [f, f']
        by_cases hxu : x = u
        · subst hxu
          have hne4 : G.degree x ≠ 4 := by omega
          simp only [hne4, ↓reduceIte]
        · have hx_eq : outdeg dir' x = outdeg dir x := by
            have hx := hout_eq x
            simp only [hxu, hxv, ↓reduceIte] at hx
            omega
          rw [hx_eq]
      have hsum_rel : ∑ x : V, f' x = (∑ x : V, f x) + 1 := by
        rw [← Finset.add_sum_erase Finset.univ f' (Finset.mem_univ v)]
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)]
        rw [hsum_eq_rest]
        dsimp only [f, f']
        simp only [hv4, ↓reduceIte, hv_inc]
        omega
      have hsum_ub : ∑ x : V, f x ≤ 2 * Fintype.card V := by
        have hle : ∑ x : V, f x ≤ ∑ _x : V, 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          dsimp only [f]
          split_ifs
          · exact hout x
          · omega
        have hc : ∑ _x : V, 2 = 2 * Fintype.card V := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          omega
        omega
      have hsum_ub' : ∑ x : V, f' x ≤ 2 * Fintype.card V := by
        have hle : ∑ x : V, f' x ≤ ∑ _x : V, 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          dsimp only [f']
          split_ifs
          · exact hout' x
          · omega
        have hc : ∑ _x : V, 2 = 2 * Fintype.card V := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          omega
        omega
      have hlt_k : 2 * Fintype.card V - ∑ x : V, f' x < k := by
        change 2 * Fintype.card V - ∑ x : V, f x ≤ k at hk
        omega
      exact ih (2 * Fintype.card V - ∑ x : V, f' x) hlt_k dir' horient' hout' le_rfl

/-- Every 2-degenerate graph with `maxDegree <= 4` has an orientation with `outdeg <= 2` everywhere
and `outdeg = 2` on every degree-4 vertex (zero BAD components). -/
theorem exists_outdeg_le_two_v4_eq_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (hmax : G.maxDegree ≤ 4) :
    ∃ (dir : V → V → Prop) (_ : DecidableRel dir),
      IsOrient G dir ∧ (∀ v : V, outdeg dir v ≤ 2) ∧ (∀ v : V, G.degree v = 4 → outdeg dir v = 2) := by
  have hsp : IsSparse23V G := isSparse23V_of_isDegenerateV_two hdeg
  obtain ⟨dir0, _, horient0, hout0⟩ := exists_initial_outdeg_le_two G hdeg
  exact exists_outdeg_le_two_v4_eq_two_aux G hsp hmax (2 * Fintype.card V) dir0 horient0 hout0 (Nat.sub_le _ _)

end UniversalNoBadComp

section MonoDirCycleReduction

private lemma walk_forward_of_indeg_le_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {dir : V → V → Prop} [DecidableRel dir] (horient : IsOrient G dir)
    (c : Sym2 V → Fin 2) (i : Fin 2)
    (hin1 : ∀ v : V, (Finset.univ.filter (fun w => dir w v ∧ c s(w, v) = i)).card ≤ 1) :
    ∀ {a b : V} (w : (colorClassV G c i).Walk a b), w.IsTrail →
      (∀ {v : V} (h : (colorClassV G c i).Adj a v) (q : (colorClassV G c i).Walk v b),
        w = Walk.cons h q → dir a v) →
      WalkForward dir w := by
  intro a b w
  induction w with
  | nil => exact fun _ _ => .nil
  | @cons a v b h1 q ih =>
    intro htr hfirst
    have hdir1 : dir a v := hfirst h1 q rfl
    rw [walkForward_cons_iff]
    refine ⟨hdir1, ih htr.of_cons ?_⟩
    intro v' h2 q2 hqeq
    subst hqeq
    have hnd := htr.edges_nodup
    rw [Walk.edges_cons, Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
    have hne_e : s(a, v) ≠ s(v, v') := hnd.1.1
    have hav : a ≠ v' := by
      rintro rfl
      exact hne_e Sym2.eq_swap
    rcases horient.cover ((colorClassV_adj G c i v v').mp h2).1 with hfwd | hrev
    · exact hfwd
    · exfalso
      have hc1 : c s(a, v) = i := ((colorClassV_adj G c i a v).mp h1).2
      have hc2 : c s(v', v) = i := by
        rw [Sym2.eq_swap]
        exact ((colorClassV_adj G c i v v').mp h2).2
      have hsub : ({a, v'} : Finset V) ⊆ Finset.univ.filter (fun x => dir x v ∧ c s(x, v) = i) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_filter]
        rcases hz with rfl | rfl
        · exact ⟨Finset.mem_univ _, hdir1, hc1⟩
        · exact ⟨Finset.mem_univ _, hrev, hc2⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hav] at hcard
      have h1c := hin1 v
      omega

private lemma isCycle_reverse_elim {V : Type} {H : SimpleGraph V} {u : V}
    {p : H.Walk u u} (hp : p.IsCycle) : p.reverse.IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  have hp_len : 3 ≤ p.length := hp.three_le_length
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.edges_reverse, List.nodup_reverse]
    exact hp.isTrail.edges_nodup
  · intro hn
    have hl := congrArg Walk.length hn
    rw [Walk.length_reverse, Walk.length_nil] at hl
    omega
  · have hrev : p.reverse.support = p.support.reverse := Walk.support_reverse p
    cases p with
    | nil => simp at hp_len
    | @cons u v _ h q =>
      have htail_nd : q.support.Nodup := by
        have hst := hp.support_nodup
        rw [Walk.support_cons, List.tail_cons] at hst
        exact hst
      have hrev_tail : (Walk.cons h q).reverse.support = q.support.reverse ++ [u] := by
        rw [Walk.support_reverse, Walk.support_cons, List.reverse_cons]
      have hq_ne : q.support ≠ [] := Walk.support_ne_nil q
      cases hqr : q.reverse with
      | nil =>
        have : q = Walk.nil := by
          have := congrArg Walk.reverse hqr
          simpa using this
        subst this
        simp only [Walk.length_cons, Walk.length_nil] at hp_len
        omega
      | @cons _ y2 _ h2 q2 =>
        have hq_supp_rev : q.support.reverse = u :: q2.support := by
          rw [← Walk.support_reverse, hqr, Walk.support_cons]
        have hnd_qr : (u :: q2.support).Nodup := by
          rw [← hq_supp_rev, List.nodup_reverse]
          exact htail_nd
        rw [hrev_tail, hq_supp_rev, List.cons_append, List.tail_cons]
        exact (List.nodup_cons.mp hnd_qr).2.append (by simp) (fun a ha hmem => by
          simp only [List.mem_singleton] at hmem
          subst hmem
          exact (List.nodup_cons.mp hnd_qr).1 ha)

/-- Directed-cycle reduction: an edge 2-coloring of an oriented graph with per-color out-degree <= 1,
per-color in-degree <= 1, and no monochromatic directed cycle is a 2-linear forest coloring. -/
theorem hasTwoLF_of_orient_no_mono_dircycle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (dir : V → V → Prop) [DecidableRel dir] (horient : IsOrient G dir)
    (c : Sym2 V → Fin 2)
    (hout1 : ∀ (i : Fin 2) (v : V), (Finset.univ.filter (fun w => dir v w ∧ c s(v, w) = i)).card ≤ 1)
    (hin1 : ∀ (i : Fin 2) (v : V), (Finset.univ.filter (fun w => dir w v ∧ c s(w, v) = i)).card ≤ 1)
    (hnocyc : HasNoMonoDirCycle G dir c) :
    IsLinearColoringV G c ∧ HasTwoLF G := by
  have hlin : IsLinearColoringV G c := by
    rw [isLinearColoringV_iff_degree]
    intro i
    refine ⟨?_, fun v => ?_⟩
    · intro u p hp
      have hp_len := hp.three_le_length
      cases p with
      | nil => simp at hp_len
      | @cons _ y1 _ h1 q =>
        by_cases hfwd1 : dir u y1
        · have hwf := walk_forward_of_indeg_le_one G horient c i (hin1 i) (Walk.cons h1 q) hp.isTrail
            (fun h q' heq => by cases heq; exact hfwd1)
          exact hnocyc i u (Walk.cons h1 q) hp hwf
        · have hrev1 : dir y1 u := (horient.cover ((colorClassV_adj G c i u y1).mp h1).1).resolve_left hfwd1
          have hq_rev_len : 2 ≤ q.reverse.length := by
            simp only [Walk.length_cons] at hp_len
            rw [Walk.length_reverse]
            omega
          cases hrev : q.reverse with
          | nil =>
            rw [hrev, Walk.length_nil] at hq_rev_len
            omega
          | @cons _ y2 _ h2 q2 =>
            have hq_eq : q = q2.reverse.concat h2.symm := by
              have hcon := congrArg Walk.reverse hrev
              rw [Walk.reverse_reverse, Walk.reverse_cons] at hcon
              exact hcon
            have hnodup := hp.isTrail.edges_nodup
            rw [Walk.edges_cons, List.nodup_cons] at hnodup
            have hmem_last : s(y2, u) ∈ q.edges := by
              rw [hq_eq, Walk.edges_concat]
              simp
            have hne12 : y1 ≠ y2 := by
              intro hEq
              subst hEq
              rw [Sym2.eq_swap] at hnodup
              exact hnodup.1 hmem_last
            have hfwd2 : dir u y2 := by
              rcases horient.cover ((colorClassV_adj G c i u y2).mp h2).1 with hf | hr
              · exact hf
              · exfalso
                have hc1 : c s(y1, u) = i := by
                  rw [Sym2.eq_swap]
                  exact ((colorClassV_adj G c i u y1).mp h1).2
                have hc2 : c s(y2, u) = i := by
                  rw [Sym2.eq_swap]
                  exact ((colorClassV_adj G c i u y2).mp h2).2
                have hsub : ({y1, y2} : Finset V) ⊆ Finset.univ.filter (fun x => dir x u ∧ c s(x, u) = i) := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rw [Finset.mem_filter]
                  rcases hz with rfl | rfl
                  · exact ⟨Finset.mem_univ _, hrev1, hc1⟩
                  · exact ⟨Finset.mem_univ _, hr, hc2⟩
                have hc := Finset.card_le_card hsub
                rw [Finset.card_pair hne12] at hc
                have h1u := hin1 i u
                omega
            have hp_rev : (Walk.cons h1 q).reverse.IsCycle := isCycle_reverse_elim hp
            have hp_rev_eq : (Walk.cons h1 q).reverse = Walk.cons h2 (q2.concat h1.symm) := by
              rw [Walk.reverse_cons, hrev]
              rfl
            have hwf_rev : WalkForward dir (Walk.cons h1 q).reverse := by
              rw [hp_rev_eq]
              refine walk_forward_of_indeg_le_one G horient c i (hin1 i)
                (Walk.cons h2 (q2.concat h1.symm)) ?_ (fun h q' heq => by cases heq; exact hfwd2)
              rw [← hp_rev_eq]
              exact hp_rev.isTrail
            exact hnocyc i u (Walk.cons h1 q).reverse hp_rev hwf_rev
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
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
  exact ⟨hlin, ⟨c, hlin⟩⟩

end MonoDirCycleReduction

end Arxiv200706066OrientNoBadCore
