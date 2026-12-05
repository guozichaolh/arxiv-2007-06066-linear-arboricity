import MinimalCounterexample_core

/-!
# Bipartite 2-Degenerate Delta <= 4 Linear Arboricity Theorem (Core)

Proves `bipartite_two_deg_hasTwoLF_V`: every finite bipartite 2-degenerate graph
with maximum degree at most 4 admits a 2-linear coloring.

The proof has three self-contained parts:
1. `exists_balanced_orientation`: every finite list of labeled undirected edges
   admits an orientation where every vertex has net degree balance in `[-1, 1]`,
   proved by Eulerian trail extraction (`walkTrail`) and strong induction on length.
2. `exists_two_deg_rank` & `isAcyclic_of_back_deg_le_one`: a 2-degenerate graph has
   an injective vertex ranking with back-degree at most 2, and any subgraph with
   back-degree at most 1 under an injective ranking is acyclic.
3. Combining (1) and (2) via the back-neighbor multigraph `L` and the bipartite
   color shift `xor (decide (a = y)) (side y)`.
-/

namespace Arxiv200706066BipCore

open SimpleGraph Finset Arxiv200706066Core

section BalancedOrientation

abbrev LEdge (V : Type) := V × V × V

def flipLEdge {V : Type} (e : LEdge V) : LEdge V :=
  (e.1, e.2.2, e.2.1)

def degL {V : Type} [DecidableEq V] (E : List (LEdge V)) (w : V) : ℕ :=
  (E.map (fun e => (if e.2.1 = w then 1 else 0) + (if e.2.2 = w then 1 else 0))).sum

def balL {V : Type} [DecidableEq V] (O : List (LEdge V)) (w : V) : ℤ :=
  (O.map (fun e => (if e.2.1 = w then (1 : ℤ) else 0) + (if e.2.2 = w then -1 else 0))).sum

def IsReorient {V : Type} (O E : List (LEdge V)) : Prop :=
  List.Perm (O.map (fun e => (e.1, s(e.2.1, e.2.2)))) (E.map (fun e => (e.1, s(e.2.1, e.2.2))))

@[simp] lemma degL_nil {V : Type} [DecidableEq V] (w : V) : degL ([] : List (LEdge V)) w = 0 := rfl

@[simp] lemma degL_cons {V : Type} [DecidableEq V] (e : LEdge V) (E : List (LEdge V)) (w : V) :
    degL (e :: E) w = (if e.2.1 = w then 1 else 0) + (if e.2.2 = w then 1 else 0) + degL E w := by
  simp [degL]

@[simp] lemma degL_append {V : Type} [DecidableEq V] (A B : List (LEdge V)) (w : V) :
    degL (A ++ B) w = degL A w + degL B w := by
  simp [degL, List.sum_append]

@[simp] lemma balL_nil {V : Type} [DecidableEq V] (w : V) : balL ([] : List (LEdge V)) w = 0 := rfl

@[simp] lemma balL_cons {V : Type} [DecidableEq V] (e : LEdge V) (O : List (LEdge V)) (w : V) :
    balL (e :: O) w = (if e.2.1 = w then (1 : ℤ) else 0) + (if e.2.2 = w then -1 else 0) + balL O w := by
  simp [balL]

@[simp] lemma balL_append {V : Type} [DecidableEq V] (A B : List (LEdge V)) (w : V) :
    balL (A ++ B) w = balL A w + balL B w := by
  simp [balL, List.sum_append]

lemma balL_mod_two {V : Type} [DecidableEq V] (O : List (LEdge V)) (w : V) :
    balL O w % 2 = (degL O w : ℤ) % 2 := by
  induction O with
  | nil => simp
  | cons e rest ih =>
    simp only [balL_cons, degL_cons, Nat.cast_add]
    by_cases h1 : e.2.1 = w <;> by_cases h2 : e.2.2 = w <;> simp [h1, h2] <;> omega

lemma balL_abs_le_degL {V : Type} [DecidableEq V] (O : List (LEdge V)) (w : V) :
    - (degL O w : ℤ) ≤ balL O w ∧ balL O w ≤ (degL O w : ℤ) := by
  induction O with
  | nil => simp
  | cons e rest ih =>
    simp only [balL_cons, degL_cons, Nat.cast_add]
    by_cases h1 : e.2.1 = w <;> by_cases h2 : e.2.2 = w <;> simp [h1, h2] <;> omega

lemma IsReorient.refl {V : Type} (E : List (LEdge V)) : IsReorient E E :=
  List.Perm.refl _

lemma IsReorient.symm {V : Type} {O E : List (LEdge V)} (h : IsReorient O E) : IsReorient E O :=
  List.Perm.symm h

lemma IsReorient.trans {V : Type} {A B C : List (LEdge V)}
    (h1 : IsReorient A B) (h2 : IsReorient B C) : IsReorient A C :=
  List.Perm.trans h1 h2

lemma IsReorient.append {V : Type} {A1 B1 A2 B2 : List (LEdge V)}
    (h1 : IsReorient A1 B1) (h2 : IsReorient A2 B2) : IsReorient (A1 ++ A2) (B1 ++ B2) := by
  unfold IsReorient
  rw [List.map_append, List.map_append]
  exact List.Perm.append h1 h2

lemma IsReorient.cons_same {V : Type} (e : LEdge V) {A B : List (LEdge V)}
    (h : IsReorient A B) : IsReorient (e :: A) (e :: B) :=
  List.Perm.cons _ h

lemma isReorient_flip_cons {V : Type} (e : LEdge V) (E : List (LEdge V)) :
    IsReorient (flipLEdge e :: E) (e :: E) := by
  unfold IsReorient flipLEdge
  simp [Sym2.eq_swap]

lemma IsReorient.length_eq {V : Type} {O E : List (LEdge V)} (h : IsReorient O E) :
    O.length = E.length := by
  have hl := List.Perm.length_eq h
  simpa using hl

lemma IsReorient.nodup_fst {V : Type} {O E : List (LEdge V)} (h : IsReorient O E)
    (hn : (E.map Prod.fst).Nodup) : (O.map Prod.fst).Nodup := by
  have hm := List.Perm.map Prod.fst h
  rw [List.map_map, List.map_map] at hm
  change List.Perm (O.map Prod.fst) (E.map Prod.fst) at hm
  exact hm.nodup_iff.mpr hn

lemma degL_eq_map_symDeg {V : Type} [DecidableEq V] (O : List (LEdge V)) (w : V) :
    degL O w = ((O.map (fun e => (e.1, s(e.2.1, e.2.2)))).map
      (fun p : V × Sym2 V => Sym2.lift ⟨fun a b => (if a = w then 1 else 0) + (if b = w then 1 else 0),
        fun _ _ => Nat.add_comm _ _⟩ p.2)).sum := by
  induction O with
  | nil => simp
  | cons e rest ih =>
    simp [degL_cons, ih, Nat.add_assoc]

lemma IsReorient.degL_eq {V : Type} [DecidableEq V] {O E : List (LEdge V)}
    (h : IsReorient O E) (w : V) : degL O w = degL E w := by
  let f : V × Sym2 V → ℕ := fun p =>
    Sym2.lift ⟨fun a b => (if a = w then 1 else 0) + (if b = w then 1 else 0),
      fun _ _ => Nat.add_comm _ _⟩ p.2
  rw [degL_eq_map_symDeg O w, degL_eq_map_symDeg E w]
  exact (List.Perm.map f h).sum_eq

lemma IsReorient.mem_pair {V : Type} {O E : List (LEdge V)} (h : IsReorient O E)
    {e : LEdge V} (he : e ∈ O) :
    ∃ e' ∈ E, e.1 = e'.1 ∧ ((e.2.1 = e'.2.1 ∧ e.2.2 = e'.2.2) ∨ (e.2.1 = e'.2.2 ∧ e.2.2 = e'.2.1)) := by
  have hmem : (e.1, s(e.2.1, e.2.2)) ∈ O.map (fun p => (p.1, s(p.2.1, p.2.2))) :=
    List.mem_map_of_mem he
  rw [h.mem_iff] at hmem
  rcases List.mem_map.mp hmem with ⟨e', he', heq⟩
  rcases Prod.mk.inj heq with ⟨h1, h2⟩
  rw [Sym2.eq_iff] at h2
  refine ⟨e', he', h1.symm, ?_⟩
  rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨ha.symm, hb.symm⟩
  · exact Or.inr ⟨hb.symm, ha.symm⟩

lemma IsReorient.mem_pair_rev {V : Type} {O E : List (LEdge V)} (h : IsReorient O E)
    {e' : LEdge V} (he' : e' ∈ E) :
    ∃ e ∈ O, e.1 = e'.1 ∧ ((e.2.1 = e'.2.1 ∧ e.2.2 = e'.2.2) ∨ (e.2.1 = e'.2.2 ∧ e.2.2 = e'.2.1)) := by
  rcases IsReorient.mem_pair h.symm he' with ⟨e, he, h1, h2⟩
  exact ⟨e, he, h1.symm, h2.imp (fun p => ⟨p.1.symm, p.2.symm⟩) (fun p => ⟨p.2.symm, p.1.symm⟩)⟩

lemma degL_pos_of_mem_left {V : Type} [DecidableEq V] {E : List (LEdge V)} {e : LEdge V}
    (he : e ∈ E) : 0 < degL E e.2.1 := by
  induction E with
  | nil => simp at he
  | cons a rest ih =>
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · have := ih he
      simp only [degL_cons]
      omega

def extractIncident {V : Type} [DecidableEq V] :
    List (LEdge V) → V → Option (LEdge V × List (LEdge V))
  | [], _ => none
  | e :: rest, cur =>
    if e.2.1 = cur then some (e, rest)
    else if e.2.2 = cur then some (flipLEdge e, rest)
    else (extractIncident rest cur).map (fun p => (p.1, e :: p.2))

lemma extractIncident_none_iff {V : Type} [DecidableEq V] (E : List (LEdge V)) (cur : V) :
    extractIncident E cur = none ↔ degL E cur = 0 := by
  induction E with
  | nil => simp [extractIncident]
  | cons e rest ih =>
    simp only [extractIncident, degL_cons]
    by_cases h1 : e.2.1 = cur
    · simp [h1]
    · by_cases h2 : e.2.2 = cur
      · simp [h1, h2]
      · simp [h1, h2, Option.map_eq_none_iff, ih]

lemma extractIncident_some_spec {V : Type} [DecidableEq V] {E : List (LEdge V)} {cur : V}
    {e' : LEdge V} {rest : List (LEdge V)}
    (h : extractIncident E cur = some (e', rest)) :
    e'.2.1 = cur ∧ rest.length + 1 = E.length ∧ IsReorient (e' :: rest) E := by
  induction E generalizing e' rest with
  | nil => simp [extractIncident] at h
  | cons a l ih =>
    simp only [extractIncident] at h
    by_cases h1 : a.2.1 = cur
    · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨h1, rfl, IsReorient.refl _⟩
    · by_cases h2 : a.2.2 = cur
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨h2, rfl, isReorient_flip_cons a l⟩
      · simp only [h1, h2, ↓reduceIte, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨p1, p2⟩, hp, hp_eq⟩
        rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
        obtain ⟨hp1, hlen, hre⟩ := ih hp
        refine ⟨hp1, by simp [hlen], ?_⟩
        have hswap : IsReorient (p1 :: a :: p2) (a :: p1 :: p2) := by
          unfold IsReorient
          simpa [List.map_cons] using List.Perm.swap (a.1, s(a.2.1, a.2.2)) (p1.1, s(p1.2.1, p1.2.2)) _
        exact hswap.trans (hre.cons_same a)

def walkTrail {V : Type} [DecidableEq V] (E : List (LEdge V)) (cur : V) :
    V × List (LEdge V) × List (LEdge V) :=
  match h : extractIncident E cur with
  | none => (cur, [], E)
  | some (e', rest) =>
    have : rest.length < E.length := by
      have hspec := (extractIncident_some_spec h).2.1
      omega
    let res := walkTrail rest e'.2.2
    (res.1, e' :: res.2.1, res.2.2)
termination_by E.length

lemma walkTrail_nil {V : Type} [DecidableEq V] (cur : V) :
    walkTrail ([] : List (LEdge V)) cur = (cur, [], []) := by
  rw [walkTrail]
  split
  · rfl
  · next e' rest h => simp [extractIncident] at h

lemma walkTrail_spec_aux {V : Type} [DecidableEq V] :
    ∀ (k : ℕ) (E : List (LEdge V)) (cur : V), E.length ≤ k →
      let res := walkTrail E cur
      degL res.2.2 res.1 = 0 ∧
      IsReorient (res.2.1 ++ res.2.2) E ∧
      (∀ w : V, balL res.2.1 w = (if cur = w then (1 : ℤ) else 0) - (if res.1 = w then 1 else 0)) ∧
      (0 < degL E cur → res.2.2.length < E.length) := by
  intro k
  induction k with
  | zero =>
    intro E cur hlen
    have hnil : E = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    rw [walkTrail_nil]
    refine ⟨by simp, IsReorient.refl [], fun w => by simp, fun h => by simp at h⟩
  | succ k ih =>
    intro E cur hlen
    dsimp only
    rw [walkTrail]
    split
    · next h =>
      have h0 : degL E cur = 0 := (extractIncident_none_iff E cur).mp h
      refine ⟨h0, IsReorient.refl E, ?_, fun hpos => by omega⟩
      intro w
      by_cases hc : cur = w <;> simp [hc]
    · next e' rest h =>
      obtain ⟨he1, hrlen, hre⟩ := extractIncident_some_spec h
      have hle : rest.length ≤ k := by omega
      have hih := ih rest e'.2.2 hle
      dsimp only at hih ⊢
      rcases hih with ⟨hdeg0, hre_rec, hbal_rec, _⟩
      refine ⟨hdeg0, ?_, ?_, fun _ => ?_⟩
      · have hcons : IsReorient (e' :: (walkTrail rest e'.2.2).2.1 ++ (walkTrail rest e'.2.2).2.2) (e' :: rest) := by
          simpa [List.cons_append] using hre_rec.cons_same e'
        exact hcons.trans hre
      · intro w
        simp only [balL_cons, hbal_rec w, he1]
        by_cases h1 : cur = w <;> by_cases h2 : e'.2.2 = w <;>
          by_cases h3 : (walkTrail rest e'.2.2).1 = w <;> simp [h1, h2, h3] <;> omega
      · have hlen_re := hre_rec.length_eq
        simp only [List.length_append] at hlen_re
        omega

lemma walkTrail_spec {V : Type} [DecidableEq V] (E : List (LEdge V)) (cur : V) :
    let res := walkTrail E cur
    degL res.2.2 res.1 = 0 ∧
    IsReorient (res.2.1 ++ res.2.2) E ∧
    (∀ w : V, balL res.2.1 w = (if cur = w then (1 : ℤ) else 0) - (if res.1 = w then 1 else 0)) ∧
    (0 < degL E cur → res.2.2.length < E.length) :=
  walkTrail_spec_aux E.length E cur le_rfl

lemma exists_balanced_orientation_aux {V : Type} [DecidableEq V] :
    ∀ (k : ℕ) (E : List (LEdge V)), E.length ≤ k →
      ∃ O : List (LEdge V), IsReorient O E ∧ ∀ w : V, -1 ≤ balL O w ∧ balL O w ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro E hlen
    have hnil : E = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    exact ⟨[], IsReorient.refl [], fun _ => by simp⟩
  | succ k ih =>
    intro E hlen
    cases E with
    | nil => exact ⟨[], IsReorient.refl [], fun _ => by simp⟩
    | cons e0 E' =>
      by_cases hodd : ∃ s : V, degL (e0 :: E') s % 2 = 1
      · rcases hodd with ⟨s, hs⟩
        have hs_pos : 0 < degL (e0 :: E') s := by omega
        have hspec := walkTrail_spec (e0 :: E') s
        rcases hwt : walkTrail (e0 :: E') s with ⟨t, T, rem⟩
        rw [hwt] at hspec
        dsimp only at hspec
        rcases hspec with ⟨hdeg0, hre, hbal, hlt⟩
        have hlt_k : rem.length ≤ k := by
          have := hlt hs_pos
          simp only [List.length_cons] at this
          omega
        obtain ⟨O', hreO', hbalO'⟩ := ih rem hlt_k
        have hdeg_sum : ∀ w, degL T w + degL rem w = degL (e0 :: E') w := fun w => by
          rw [← degL_append, hre.degL_eq w]
        have hst : s ≠ t := by
          intro hEq
          subst hEq
          have hT0 : balL T s = 0 := by
            have := hbal s
            simp only [↓reduceIte, sub_self] at this
            exact this
          have hT_even : degL T s % 2 = 0 := by
            have hmod := balL_mod_two T s
            rw [hT0] at hmod
            omega
          have hsum := hdeg_sum s
          omega
        refine ⟨T ++ O', ((IsReorient.refl T).append hreO').trans hre, ?_⟩
        intro w
        rw [balL_append, hbal w]
        by_cases hws : s = w
        · subst hws
          have hst' : ¬ t = s := fun h => hst h.symm
          have hTs : balL T s = 1 := by
            have := hbal s
            simp only [↓reduceIte, hst'] at this
            omega
          have hT_odd : degL T s % 2 = 1 := by
            have hmod := balL_mod_two T s
            rw [hTs] at hmod
            omega
          have hrem_even : degL rem s % 2 = 0 := by
            have := hdeg_sum s
            omega
          have hO'_even : balL O' s % 2 = 0 := by
            have hmod := balL_mod_two O' s
            rw [hreO'.degL_eq s] at hmod
            omega
          have hb := hbalO' s
          have hO'0 : balL O' s = 0 := by omega
          simp only [↓reduceIte, hst', hO'0]
          omega
        · by_cases hwt_eq : t = w
          · subst hwt_eq
            have hrem0 : degL O' t = 0 := by rw [hreO'.degL_eq t]; exact hdeg0
            have hb := balL_abs_le_degL O' t
            have hO'0 : balL O' t = 0 := by omega
            simp only [hws, ↓reduceIte, hO'0]
            omega
          · have hb := hbalO' w
            simp only [hws, hwt_eq, ↓reduceIte]
            omega
      · have heven : ∀ w : V, degL (e0 :: E') w % 2 = 0 := by
          intro w
          by_contra hw
          exact hodd ⟨w, by omega⟩
        let s := e0.2.1
        have hs_pos : 0 < degL (e0 :: E') s := degL_pos_of_mem_left List.mem_cons_self
        have hspec := walkTrail_spec (e0 :: E') s
        rcases hwt : walkTrail (e0 :: E') s with ⟨t, T, rem⟩
        rw [hwt] at hspec
        dsimp only at hspec
        rcases hspec with ⟨hdeg0, hre, hbal, hlt⟩
        have hlt_k : rem.length ≤ k := by
          have := hlt hs_pos
          simp only [List.length_cons] at this
          omega
        obtain ⟨O', hreO', hbalO'⟩ := ih rem hlt_k
        have hts : s = t := by
          by_contra hne
          have hne' : ¬ t = s := fun h => hne h.symm
          have hTt : balL T t = -1 := by
            have := hbal t
            simp only [hne, ↓reduceIte] at this
            omega
          have hT_odd : degL T t % 2 = 1 := by
            have hmod := balL_mod_two T t
            rw [hTt] at hmod
            omega
          have hsum : degL T t + degL rem t = degL (e0 :: E') t := by
            rw [← degL_append, hre.degL_eq t]
          have hEt : degL (e0 :: E') t % 2 = 0 := heven t
          omega
        refine ⟨T ++ O', ((IsReorient.refl T).append hreO').trans hre, ?_⟩
        intro w
        rw [balL_append, hbal w, ← hts]
        have hb := hbalO' w
        simp only [sub_self, zero_add]
        exact hb

theorem exists_balanced_orientation {V : Type} [DecidableEq V] (E : List (LEdge V)) :
    ∃ O : List (LEdge V), IsReorient O E ∧ ∀ w : V, -1 ≤ balL O w ∧ balL O w ≤ 1 :=
  exists_balanced_orientation_aux E.length E le_rfl

end BalancedOrientation

section RankAndAcyclicity

def backNbrs {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (x : V) : Finset V :=
  Finset.univ.filter (fun y => G.Adj x y ∧ rank y < rank x)

lemma mem_backNbrs {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (x y : V) :
    y ∈ backNbrs G rank x ↔ G.Adj x y ∧ rank y < rank x := by
  simp [backNbrs]

lemma exists_two_deg_rank_sub {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : IsDegenerateV G 2) :
    ∀ (k : ℕ) (s : Finset V), s.card = k →
      ∃ rank : V → ℕ,
        (∀ x ∈ s, rank x < k) ∧
        Set.InjOn rank ↑s ∧
        (∀ x ∈ s, (s.filter (fun y => G.Adj x y ∧ rank y < rank x)).card ≤ 2) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    rw [Finset.card_eq_zero] at hs
    subst hs
    exact ⟨fun _ => 0, fun x hx => by simp at hx, fun x hx => by simp at hx, fun x hx => by simp at hx⟩
  | succ k ih =>
    intro s hs
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv, hv_deg⟩ := hdeg s hne
    have hcard_er : (s.erase v).card = k := by rw [Finset.card_erase_of_mem hv]; omega
    obtain ⟨r0, hr0_lt, hr0_inj, hr0_back⟩ := ih (s.erase v) hcard_er
    let rank : V → ℕ := fun x => if x = v then k else r0 x
    refine ⟨rank, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxv : x = v
      · simp [rank, hxv]
      · have hx' : x ∈ s.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
        have hlt := hr0_lt x hx'
        simp only [rank, hxv, ↓reduceIte]
        omega
    · intro x hx y hy hxy
      rw [Finset.mem_coe] at hx hy
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · exact hxv.trans hyv.symm
      · exfalso
        have hy' : y ∈ s.erase v := Finset.mem_erase.mpr ⟨hyv, hy⟩
        have hlt := hr0_lt y hy'
        simp only [rank, hxv, hyv, ↓reduceIte] at hxy
        omega
      · exfalso
        have hx' : x ∈ s.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
        have hlt := hr0_lt x hx'
        simp only [rank, hxv, hyv, ↓reduceIte] at hxy
        omega
      · exact hr0_inj (Finset.mem_erase.mpr ⟨hxv, hx⟩) (Finset.mem_erase.mpr ⟨hyv, hy⟩)
          (by simpa [rank, hxv, hyv] using hxy)
    · intro x hx
      by_cases hxv : x = v
      · subst hxv
        refine (Finset.card_le_card fun y hy => ?_).trans hv_deg
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, hy.2.1⟩
      · have hx' : x ∈ s.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
        refine (Finset.card_le_card fun y hy => ?_).trans (hr0_back x hx')
        rw [Finset.mem_filter] at hy ⊢
        have hyv : y ≠ v := by
          intro hEq
          subst hEq
          have hlt1 := hr0_lt x hx'
          simp only [rank, hxv, ↓reduceIte] at hy
          omega
        have hy' : y ∈ s.erase v := Finset.mem_erase.mpr ⟨hyv, hy.1⟩
        refine ⟨hy', hy.2.1, ?_⟩
        simpa [rank, hxv, hyv] using hy.2.2

lemma exists_two_deg_rank {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : IsDegenerateV G 2) :
    ∃ rank : V → ℕ, Function.Injective rank ∧ ∀ x : V, (backNbrs G rank x).card ≤ 2 := by
  obtain ⟨rank, _, hinj, hback⟩ := exists_two_deg_rank_sub G hdeg (Finset.univ : Finset V).card Finset.univ rfl
  refine ⟨rank, fun x y hxy => hinj (Finset.mem_coe.mpr (Finset.mem_univ x)) (Finset.mem_coe.mpr (Finset.mem_univ y)) hxy, ?_⟩
  intro x
  simpa [backNbrs] using hback x (Finset.mem_univ x)

lemma exists_two_nbrs_interior_trail {V : Type} {H : SimpleGraph V} :
    ∀ {a b : V} (w : H.Walk a b), w.IsTrail → ∀ {x : V}, x ∈ w.support → x ≠ a → x ≠ b →
      ∃ y1 y2 : V, y1 ≠ y2 ∧ H.Adj x y1 ∧ H.Adj x y2 ∧ y1 ∈ w.support ∧ y2 ∈ w.support := by
  intro a b w
  induction w with
  | nil =>
    intro _ x hx hxa _
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact False.elim (hxa hx)
  | @cons a c b h q ih =>
    intro htr x hx hxa hxb
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact False.elim (hxa rfl)
    · by_cases hxc : x = c
      · subst hxc
        cases q with
        | nil => exact False.elim (hxb rfl)
        | @cons x d b h2 q2 =>
          have hnodup : (Walk.cons h (Walk.cons h2 q2)).edges.Nodup := htr.edges_nodup
          simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
          have hne_edge : s(a, x) ≠ s(x, d) := hnodup.1.1
          have had : a ≠ d := by
            intro hEq
            subst hEq
            exact hne_edge Sym2.eq_swap
          refine ⟨a, d, had, h.symm, h2, ?_, ?_⟩
          · exact Walk.start_mem_support _
          · simp [Walk.support_cons]
      · obtain ⟨y1, y2, hne, ha1, ha2, hy1, hy2⟩ := ih htr.of_cons hxq hxc hxb
        refine ⟨y1, y2, hne, ha1, ha2, ?_, ?_⟩
        · exact List.mem_cons_of_mem a hy1
        · exact List.mem_cons_of_mem a hy2

lemma cycle_start_two_nbrs {V : Type} {H : SimpleGraph V} {u : V}
    {p : H.Walk u u} (hp : p.IsCycle) :
    ∃ y1 y2 : V, y1 ≠ y2 ∧ H.Adj u y1 ∧ H.Adj u y2 ∧ y1 ∈ p.support ∧ y2 ∈ p.support := by
  have hlen3 : 3 ≤ p.length := hp.three_le_length
  cases p with
  | nil => simp at hlen3
  | @cons u y1 u h1 q =>
    have hq_len : 2 ≤ q.length := by
      simp only [Walk.length_cons] at hlen3
      omega
    have hq_rev_len : 2 ≤ q.reverse.length := by
      simpa [Walk.length_reverse] using hq_len
    cases hrev : q.reverse with
    | nil =>
      rw [hrev, Walk.length_nil] at hq_rev_len
      omega
    | @cons u' y2 _ h2 q2 =>
      have hq_eq : q = q2.reverse.concat h2.symm := by
        have := congrArg Walk.reverse hrev
        rw [Walk.reverse_reverse, Walk.reverse_cons] at this
        exact this
      have htr : (Walk.cons h1 q).IsTrail := hp.isTrail
      have hnodup : (Walk.cons h1 q).edges.Nodup := htr.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnodup
      have hed : s(u, y1) ∉ q.edges := hnodup.1
      have hmem_last : s(y2, u) ∈ q.edges := by
        rw [hq_eq, Walk.edges_concat]
        simp
      have hne : y1 ≠ y2 := by
        intro hEq
        subst hEq
        rw [Sym2.eq_swap] at hed
        exact hed hmem_last
      have hy1_supp : y1 ∈ (Walk.cons h1 q).support := by
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem u q.start_mem_support
      have hy2_supp : y2 ∈ (Walk.cons h1 q).support := by
        rw [Walk.support_cons]
        apply List.mem_cons_of_mem
        have hmr : y2 ∈ q.support.reverse := by
          rw [← Walk.support_reverse, hrev, Walk.support_cons]
          exact List.mem_cons_of_mem _ q2.start_mem_support
        exact List.mem_reverse.mp hmr
      exact ⟨y1, y2, hne, h1, h2, hy1_supp, hy2_supp⟩

lemma isAcyclic_of_back_deg_le_one {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (rank : V → ℕ)
    (hinj : Function.Injective rank) (hback : ∀ x : V, (backNbrs H rank x).card ≤ 1) :
    H.IsAcyclic := by
  intro u p hp
  let S : Finset V := p.support.toFinset
  have hSne : S.Nonempty := ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨x, hxS, hxmax⟩ := Finset.exists_max_image S rank hSne
  have hx_supp : x ∈ p.support := List.mem_toFinset.mp hxS
  have htwo : ∃ y1 y2 : V, y1 ≠ y2 ∧ H.Adj x y1 ∧ H.Adj x y2 ∧ y1 ∈ p.support ∧ y2 ∈ p.support := by
    by_cases hxu : x = u
    · subst hxu
      exact cycle_start_two_nbrs hp
    · exact exists_two_nbrs_interior_trail p hp.isTrail hx_supp hxu hxu
  rcases htwo with ⟨y1, y2, hne, ha1, ha2, hs1, hs2⟩
  have hr1 : rank y1 < rank x := by
    have hle : rank y1 ≤ rank x := hxmax y1 (List.mem_toFinset.mpr hs1)
    have hneq : rank y1 ≠ rank x := fun h => ha1.ne (hinj h).symm
    omega
  have hr2 : rank y2 < rank x := by
    have hle : rank y2 ≤ rank x := hxmax y2 (List.mem_toFinset.mpr hs2)
    have hneq : rank y2 ≠ rank x := fun h => ha2.ne (hinj h).symm
    omega
  have hmem1 : y1 ∈ backNbrs H rank x := (mem_backNbrs H rank x y1).mpr ⟨ha1, hr1⟩
  have hmem2 : y2 ∈ backNbrs H rank x := (mem_backNbrs H rank x y2).mpr ⟨ha2, hr2⟩
  have hcard2 : 2 ≤ (backNbrs H rank x).card := by
    have hsub : ({y1, y2} : Finset V) ⊆ backNbrs H rank x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    exact hc
  have hle1 := hback x
  omega

end RankAndAcyclicity

section BipartiteTheorem

noncomputable def edgeItem {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (x : V) : List (LEdge V) :=
  match (backNbrs G rank x).toList with
  | [y] => [(x, x, y)]
  | [y1, y2] => [(x, y1, y2)]
  | _ => []

noncomputable def mkLList {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) : List (LEdge V) :=
  (Finset.univ : Finset V).toList.flatMap (edgeItem G rank)

lemma list_toFinset_card_of_nodup {α : Type} [DecidableEq α] :
    ∀ {L : List α}, L.Nodup → L.toFinset.card = L.length
  | [], _ => rfl
  | a :: rest, hnd => by
    simp only [List.nodup_cons] at hnd
    have ha : a ∉ rest.toFinset := by simpa using hnd.1
    rw [List.toFinset_cons, Finset.card_insert_of_notMem ha, list_toFinset_card_of_nodup hnd.2,
      List.length_cons]

lemma edgeItem_spec {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (x : V) (hcard : (backNbrs G rank x).card ≤ 2) :
    (edgeItem G rank x).map Prod.fst ⊆ [x] ∧
    (∀ e ∈ edgeItem G rank x, e.1 = x ∧ e.2.1 ≠ e.2.2) ∧
    (∀ a b : V, (x, a, b) ∈ edgeItem G rank x →
      ((a = x ∧ backNbrs G rank x = {b}) ∨
       (a ≠ b ∧ backNbrs G rank x = {a, b}))) := by
  have hlen : (backNbrs G rank x).toList.length ≤ 2 := by
    simpa [Finset.length_toList] using hcard
  have hnodup : (backNbrs G rank x).toList.Nodup := Finset.nodup_toList _
  unfold edgeItem
  cases hl : (backNbrs G rank x).toList with
  | nil => simp
  | cons y rest =>
    cases rest with
    | nil =>
      have hy_mem : y ∈ backNbrs G rank x := by
        rw [← Finset.mem_toList, hl]
        exact List.mem_cons_self
      have hxy_ne : x ≠ y := by
        intro hEq
        subst hEq
        have hr := ((mem_backNbrs G rank x x).mp hy_mem).2
        omega
      have hset : backNbrs G rank x = {y} := by
        ext z
        rw [← Finset.mem_toList, hl]
        simp
      refine ⟨by simp, ?_, ?_⟩
      · intro e he
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨rfl, hxy_ne⟩
      · intro a b hab
        simp only [List.mem_singleton, Prod.mk.injEq] at hab
        rcases hab with ⟨_, rfl, rfl⟩
        exact Or.inl ⟨rfl, hset⟩
    | cons y2 rest2 =>
      cases rest2 with
      | nil =>
        rw [hl] at hnodup
        simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true] at hnodup
        have hy_ne : y ≠ y2 := hnodup.1
        have hset : backNbrs G rank x = {y, y2} := by
          ext z
          rw [← Finset.mem_toList, hl]
          simp
        refine ⟨by simp, ?_, ?_⟩
        · intro e he
          simp only [List.mem_singleton] at he
          subst he
          exact ⟨rfl, hy_ne⟩
        · intro a b hab
          simp only [List.mem_singleton, Prod.mk.injEq] at hab
          rcases hab with ⟨_, rfl, rfl⟩
          exact Or.inr ⟨hy_ne, hset⟩
      | cons y3 rest3 =>
        rw [hl] at hlen
        simp at hlen

lemma edgeItem_nonempty_of_pos {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) (x : V)
    (h1 : 1 ≤ (backNbrs G rank x).card) (h2 : (backNbrs G rank x).card ≤ 2) :
    ∃ e, edgeItem G rank x = [e] := by
  have hlen1 : 1 ≤ (backNbrs G rank x).toList.length := by simpa [Finset.length_toList] using h1
  have hlen2 : (backNbrs G rank x).toList.length ≤ 2 := by simpa [Finset.length_toList] using h2
  unfold edgeItem
  cases hl : (backNbrs G rank x).toList with
  | nil =>
    rw [hl] at hlen1
    simp at hlen1
  | cons y rest =>
    cases rest with
    | nil => exact ⟨(x, x, y), rfl⟩
    | cons y2 rest2 =>
      cases rest2 with
      | nil => exact ⟨(x, y, y2), rfl⟩
      | cons y3 rest3 =>
        rw [hl] at hlen2
        simp at hlen2

lemma mkLList_nodup_fst {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2) :
    ((mkLList G rank).map Prod.fst).Nodup := by
  unfold mkLList
  have hnodup : (Finset.univ : Finset V).toList.Nodup := Finset.nodup_toList _
  have hsub : ∀ x : V, ((edgeItem G rank x).map Prod.fst) = [] ∨ ((edgeItem G rank x).map Prod.fst) = [x] := by
    intro x
    have hlen : (backNbrs G rank x).toList.length ≤ 2 := by simpa [Finset.length_toList] using hback x
    unfold edgeItem
    cases hl : (backNbrs G rank x).toList with
    | nil => exact Or.inl rfl
    | cons y rest =>
      cases rest with
      | nil => exact Or.inr rfl
      | cons y2 rest2 =>
        cases rest2 with
        | nil => exact Or.inr rfl
        | cons _ _ =>
          rw [hl] at hlen
          simp at hlen
  have hgen : ∀ (L : List V), L.Nodup →
      ((L.flatMap (edgeItem G rank)).map Prod.fst).Nodup := by
    intro L hL
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.nodup_cons] at hL
      have ihxs := ih hL.2
      simp only [List.flatMap_cons, List.map_append, List.nodup_append]
      refine ⟨?_, ihxs, ?_⟩
      · rcases hsub x with h0 | h0 <;> simp [h0]
      · intro z hz1 z2 hz2 hEq
        subst hEq
        rcases hsub x with h0 | h0
        · rw [h0] at hz1; simp at hz1
        · rw [h0] at hz1
          simp only [List.mem_singleton] at hz1
          subst hz1
          simp only [List.mem_map, List.mem_flatMap] at hz2
          rcases hz2 with ⟨e, ⟨x', hx', he_mem⟩, rfl⟩
          have hx'_fst := (edgeItem_spec G rank x' (hback x')).2.1 e he_mem
          rw [hx'_fst.1] at hL
          exact hL.1 hx'
  exact hgen _ hnodup

lemma mkLList_no_self {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2) :
    ∀ e ∈ mkLList G rank, e.2.1 ≠ e.2.2 := by
  intro e he
  rw [mkLList, List.mem_flatMap] at he
  rcases he with ⟨x, _, hex⟩
  exact ((edgeItem_spec G rank x (hback x)).2.1 e hex).2

lemma IsReorient.no_self {V : Type} {O E : List (LEdge V)} (h : IsReorient O E)
    (hE : ∀ e ∈ E, e.2.1 ≠ e.2.2) : ∀ e ∈ O, e.2.1 ≠ e.2.2 := by
  intro e he
  obtain ⟨e', he', _, hpair⟩ := h.mem_pair he
  have hne := hE e' he'
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hne
  · rw [h1, h2]; exact hne.symm

lemma find_fst_eq_some {V : Type} [DecidableEq V] :
    ∀ (O : List (LEdge V)) (e : LEdge V),
      (O.map Prod.fst).Nodup → e ∈ O →
      O.find? (fun p => decide (p.1 = e.1)) = some e := by
  intro O e hnd he
  induction O with
  | nil => simp at he
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    by_cases hp : p.1 = e.1
    · simp only [hp, decide_true]
      rcases List.mem_cons.mp he with rfl | hmem
      · rfl
      · exfalso
        have hf : e.1 ∈ rest.map Prod.fst := List.mem_map_of_mem hmem
        rw [← hp] at hf
        exact hnd.1 hf
    · simp only [hp, decide_false]
      rcases List.mem_cons.mp he with rfl | hmem
      · exact False.elim (hp rfl)
      · exact ih hnd.2 hmem

lemma eq_of_nodup_map_fst {V : Type} [DecidableEq V] {O : List (LEdge V)}
    (hnd : (O.map Prod.fst).Nodup) {e1 e2 : LEdge V}
    (h1 : e1 ∈ O) (h2 : e2 ∈ O) (hfst : e1.1 = e2.1) : e1 = e2 := by
  have h1f := find_fst_eq_some O e1 hnd h1
  have h2f := find_fst_eq_some O e2 hnd h2
  rw [hfst] at h1f
  rw [h1f] at h2f
  exact Option.some.inj h2f

def boolToFin2 : Bool → Fin 2
  | false => 0
  | true => 1

def dirColor {V : Type} [DecidableEq V] (O : List (LEdge V)) (side : V → Bool) (x y : V) : Fin 2 :=
  match O.find? (fun p => decide (p.1 = x)) with
  | some e => boolToFin2 (Bool.xor (decide (e.2.1 = y)) (side y))
  | none => 0

def bipColor {V : Type} [DecidableEq V] (O : List (LEdge V)) (rank : V → ℕ) (side : V → Bool) :
    Sym2 V → Fin 2 :=
  Sym2.lift ⟨fun u v =>
    if rank v < rank u then dirColor O side u v
    else if rank u < rank v then dirColor O side v u
    else 0,
    fun u v => by
      by_cases h1 : rank v < rank u <;> by_cases h2 : rank u < rank v
      · omega
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]⟩

lemma bipColor_lt {V : Type} [DecidableEq V] (O : List (LEdge V)) (rank : V → ℕ)
    (side : V → Bool) {x y : V} (hlt : rank y < rank x) :
    bipColor O rank side s(x, y) = dirColor O side x y := by
  simp [bipColor, hlt]

lemma mem_O_of_backNbr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    {O : List (LEdge V)} (hre : IsReorient O (mkLList G rank))
    {x y : V} (hy : y ∈ backNbrs G rank x) :
    ∃ a b : V, (x, a, b) ∈ O ∧ a ≠ b ∧
      ((a = x ∧ backNbrs G rank x = {b}) ∨
       (b = x ∧ backNbrs G rank x = {a}) ∨
       backNbrs G rank x = {a, b}) := by
  have hcard1 : 1 ≤ (backNbrs G rank x).card := Finset.card_pos.mpr ⟨y, hy⟩
  obtain ⟨e', he'_eq⟩ := edgeItem_nonempty_of_pos G rank x hcard1 (hback x)
  have he'_mem : e' ∈ mkLList G rank := by
    rw [mkLList, List.mem_flatMap]
    refine ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), ?_⟩
    rw [he'_eq]
    exact List.mem_singleton.mpr rfl
  have he'_item : e' ∈ edgeItem G rank x := by rw [he'_eq]; exact List.mem_singleton.mpr rfl
  have he'_spec := edgeItem_spec G rank x (hback x)
  have he1 : e'.1 = x := (he'_spec.2.1 e' he'_item).1
  have he'_ne : e'.2.1 ≠ e'.2.2 := (he'_spec.2.1 e' he'_item).2
  have he'_prod : e' = (x, e'.2.1, e'.2.2) := by
    ext <;> [exact he1; rfl; rfl]
  have horig := he'_spec.2.2 e'.2.1 e'.2.2 (he'_prod ▸ he'_item)
  obtain ⟨e, heO, he_fst, hpair⟩ := hre.mem_pair_rev he'_mem
  have he_fst_x : e.1 = x := he_fst.trans he1
  have he_prod : e = (x, e.2.1, e.2.2) := by
    ext <;> [exact he_fst_x; rfl; rfl]
  rw [he_prod] at heO
  refine ⟨e.2.1, e.2.2, heO, ?_, ?_⟩
  · rcases hpair with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · rw [p1, p2]; exact he'_ne
    · rw [p1, p2]; exact he'_ne.symm
  · rcases horig with ⟨ha1, hset⟩ | ⟨_, hset⟩
    · rcases hpair with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · exact Or.inl ⟨p1.trans ha1, by rw [hset, p2]⟩
      · exact Or.inr (Or.inl ⟨p2.trans ha1, by rw [hset, p1]⟩)
    · rcases hpair with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · exact Or.inr (Or.inr (by rw [hset, p1, p2]))
      · exact Or.inr (Or.inr (by rw [hset, p1, p2, Finset.pair_comm]))

lemma cnt_bal_degL {V : Type} [DecidableEq V] :
    ∀ (O : List (LEdge V)) (w : V), (∀ e ∈ O, e.2.1 ≠ e.2.2) →
      degL O w = (O.filter (fun e => decide (e.2.1 = w))).length +
                 (O.filter (fun e => decide (e.2.2 = w))).length ∧
      balL O w = ((O.filter (fun e => decide (e.2.1 = w))).length : ℤ) -
                 ((O.filter (fun e => decide (e.2.2 = w))).length : ℤ) := by
  intro O w hne
  induction O with
  | nil => simp
  | cons e rest ih =>
    have hne_e : e.2.1 ≠ e.2.2 := hne e List.mem_cons_self
    obtain ⟨ihd, ihb⟩ := ih (fun p hp => hne p (List.mem_cons_of_mem e hp))
    simp only [degL_cons, balL_cons, List.filter_cons]
    by_cases h1 : e.2.1 = w
    · have h2 : e.2.2 ≠ w := fun h => hne_e (h1.trans h.symm)
      simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · by_cases h2 : e.2.2 = w
      · simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega

lemma half_bound_of_bal {V : Type} [DecidableEq V] (O : List (LEdge V)) (w : V)
    (hne : ∀ e ∈ O, e.2.1 ≠ e.2.2) (hnd : O.Nodup)
    (hbal : -1 ≤ balL O w ∧ balL O w ≤ 1) (wantPos : Bool) :
    ((O.filter (fun e => decide ((if wantPos then e.2.1 else e.2.2) = w))).toFinset).card ≤
      (degL O w + 1) / 2 := by
  obtain ⟨hd, hb⟩ := cnt_bal_degL O w hne
  have hcard : ((O.filter (fun e => decide ((if wantPos then e.2.1 else e.2.2) = w))).toFinset).card =
      (O.filter (fun e => decide ((if wantPos then e.2.1 else e.2.2) = w))).length :=
    list_toFinset_card_of_nodup (hnd.filter _)
  rw [hcard]
  cases wantPos <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

lemma degL_eq_filter_length {V : Type} [DecidableEq V] :
    ∀ (E : List (LEdge V)) (w : V), (∀ e ∈ E, e.2.1 ≠ e.2.2) →
      degL E w = (E.filter (fun e => decide (e.2.1 = w ∨ e.2.2 = w))).length
  | [], _, _ => rfl
  | e :: rest, w, hne => by
    have hne_e : e.2.1 ≠ e.2.2 := hne e List.mem_cons_self
    have ih := degL_eq_filter_length rest w (fun p hp => hne p (List.mem_cons_of_mem e hp))
    simp only [degL_cons, List.filter_cons]
    by_cases h1 : e.2.1 = w
    · have h2 : e.2.2 ≠ w := fun h => hne_e (h1.trans h.symm)
      simp only [h1, h2, true_or, decide_true, ↓reduceIte, List.length_cons]
      omega
    · by_cases h2 : e.2.2 = w
      · simp only [h1, h2, or_true, decide_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [h1, h2, or_self, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega

lemma degL_mkLList_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (_hinj : Function.Injective rank) (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2) (w : V) :
    degL (mkLList G rank) w ≤
      if (backNbrs G rank w).card = 2 then G.degree w - 2 else G.degree w := by
  let E := mkLList G rank
  have hne : ∀ e ∈ E, e.2.1 ≠ e.2.2 := mkLList_no_self G rank hback
  have hnd_fst : (E.map Prod.fst).Nodup := mkLList_nodup_fst G rank hback
  have hnd : E.Nodup := List.Nodup.of_map Prod.fst hnd_fst
  let E_w := (E.filter (fun e => decide (e.2.1 = w ∨ e.2.2 = w))).toFinset
  have hdeg_eq : degL E w = E_w.card := by
    rw [degL_eq_filter_length E w hne]
    exact (list_toFinset_card_of_nodup (hnd.filter _)).symm
  change degL E w ≤ _
  rw [hdeg_eq]
  have hE_mem : ∀ {e : LEdge V}, e ∈ E →
      ((e.1 = w ∧ ((e.2.1 = w ∧ backNbrs G rank w = {e.2.2}) ∨
                   (e.2.2 = w ∧ backNbrs G rank w = {e.2.1}) ∨
                   backNbrs G rank w = {e.2.1, e.2.2})) ∨
       (e.1 ≠ w ∧ (e.2.1 = w ∨ e.2.2 = w → w ∈ backNbrs G rank e.1))) := by
    intro e he
    dsimp only [E, mkLList] at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨x, _, hex⟩
    have hsp := edgeItem_spec G rank x (hback x)
    have hx1 : e.1 = x := (hsp.2.1 e hex).1
    have he_prod : e = (x, e.2.1, e.2.2) := by ext <;> [exact hx1; rfl; rfl]
    have horig := hsp.2.2 e.2.1 e.2.2 (he_prod ▸ hex)
    by_cases hxw : x = w
    · subst hxw
      refine Or.inl ⟨hx1, ?_⟩
      rcases horig with ⟨ha1, hset⟩ | ⟨_, hset⟩
      · exact Or.inl ⟨ha1, hset⟩
      · exact Or.inr (Or.inr hset)
    · refine Or.inr ⟨fun h => hxw (hx1.symm.trans h), ?_⟩
      intro hor
      rcases horig with ⟨ha1, hset⟩ | ⟨_, hset⟩
      · rcases hor with h21 | h22
        · exfalso; exact hxw (ha1.symm.trans h21)
        · rw [hx1, hset, h22]; exact Finset.mem_singleton_self w
      · rw [hx1, hset]
        rcases hor with h21 | h22 <;> [rw [h21]; rw [h22]] <;> simp
  have mem_E_w_iff : ∀ {e : LEdge V}, e ∈ E_w ↔ e ∈ E ∧ (e.2.1 = w ∨ e.2.2 = w) := by
    intro e
    simp [E_w]
  let otherOf : LEdge V → V := fun e =>
    if e.1 = w then (if e.2.1 = w then e.2.2 else e.2.1) else e.1
  have hf_inj : ∀ e1 ∈ (E_w : Set (LEdge V)), ∀ e2 ∈ (E_w : Set (LEdge V)),
      otherOf e1 = otherOf e2 → e1 = e2 := by
    intro e1 he1 e2 he2 hEq
    rw [Finset.mem_coe, mem_E_w_iff] at he1 he2
    have hmem1 := hE_mem he1.1
    have hmem2 := hE_mem he2.1
    have he1_back : e1.1 = w → rank (otherOf e1) < rank w := by
      intro hw1
      simp only [otherOf, hw1, ↓reduceIte]
      rcases hmem1 with ⟨_, hbr⟩ | ⟨hne1, _⟩
      · rcases hbr with ⟨h21, hset⟩ | ⟨h22, hset⟩ | hset
        · simp only [h21, ↓reduceIte]
          have hm : e1.2.2 ∈ backNbrs G rank w := by rw [hset]; simp
          exact ((mem_backNbrs G rank w e1.2.2).mp hm).2
        · have hne_e := hne e1 he1.1
          have h21 : e1.2.1 ≠ w := fun h => hne_e (h.trans h22.symm)
          simp only [h21, ↓reduceIte]
          have hm : e1.2.1 ∈ backNbrs G rank w := by rw [hset]; simp
          exact ((mem_backNbrs G rank w e1.2.1).mp hm).2
        · have hm1 : e1.2.1 ∈ backNbrs G rank w := by rw [hset]; simp
          have hm2 : e1.2.2 ∈ backNbrs G rank w := by rw [hset]; simp
          by_cases h21 : e1.2.1 = w
          · simp only [h21, ↓reduceIte]; exact ((mem_backNbrs G rank w e1.2.2).mp hm2).2
          · simp only [h21, ↓reduceIte]; exact ((mem_backNbrs G rank w e1.2.1).mp hm1).2
      · exact False.elim (hne1 hw1)
    have he2_back : e2.1 = w → rank (otherOf e2) < rank w := by
      intro hw2
      simp only [otherOf, hw2, ↓reduceIte]
      rcases hmem2 with ⟨_, hbr⟩ | ⟨hne2, _⟩
      · rcases hbr with ⟨h21, hset⟩ | ⟨h22, hset⟩ | hset
        · simp only [h21, ↓reduceIte]
          have hm : e2.2.2 ∈ backNbrs G rank w := by rw [hset]; simp
          exact ((mem_backNbrs G rank w e2.2.2).mp hm).2
        · have hne_e := hne e2 he2.1
          have h21 : e2.2.1 ≠ w := fun h => hne_e (h.trans h22.symm)
          simp only [h21, ↓reduceIte]
          have hm : e2.2.1 ∈ backNbrs G rank w := by rw [hset]; simp
          exact ((mem_backNbrs G rank w e2.2.1).mp hm).2
        · have hm1 : e2.2.1 ∈ backNbrs G rank w := by rw [hset]; simp
          have hm2 : e2.2.2 ∈ backNbrs G rank w := by rw [hset]; simp
          by_cases h21 : e2.2.1 = w
          · simp only [h21, ↓reduceIte]; exact ((mem_backNbrs G rank w e2.2.2).mp hm2).2
          · simp only [h21, ↓reduceIte]; exact ((mem_backNbrs G rank w e2.2.1).mp hm1).2
      · exact False.elim (hne2 hw2)
    have he1_fwd : e1.1 ≠ w → rank w < rank (otherOf e1) := by
      intro hw1
      simp only [otherOf, hw1, ↓reduceIte]
      rcases hmem1 with ⟨heq1, _⟩ | ⟨_, hm⟩
      · exact False.elim (hw1 heq1)
      · exact ((mem_backNbrs G rank e1.1 w).mp (hm he1.2)).2
    have he2_fwd : e2.1 ≠ w → rank w < rank (otherOf e2) := by
      intro hw2
      simp only [otherOf, hw2, ↓reduceIte]
      rcases hmem2 with ⟨heq2, _⟩ | ⟨_, hm⟩
      · exact False.elim (hw2 heq2)
      · exact ((mem_backNbrs G rank e2.1 w).mp (hm he2.2)).2
    have fst_eq : e1.1 = e2.1 := by
      by_cases h1 : e1.1 = w <;> by_cases h2 : e2.1 = w
      · exact h1.trans h2.symm
      · exfalso
        have a1 := he1_back h1
        have a2 := he2_fwd h2
        rw [hEq] at a1
        omega
      · exfalso
        have a1 := he1_fwd h1
        have a2 := he2_back h2
        rw [hEq] at a1
        omega
      · simpa [otherOf, h1, h2] using hEq
    exact eq_of_nodup_map_fst hnd_fst he1.1 he2.1 fst_eq
  have hmem_nbr : ∀ e ∈ E_w, otherOf e ∈ G.neighborFinset w := by
    intro e he
    rw [mem_E_w_iff] at he
    rw [mem_neighborFinset]
    rcases hE_mem he.1 with ⟨hw, hbr⟩ | ⟨hw, hm⟩
    · simp only [otherOf, hw, ↓reduceIte]
      rcases hbr with ⟨h21, hset⟩ | ⟨h22, hset⟩ | hset
      · simp only [h21, ↓reduceIte]
        have hm : e.2.2 ∈ backNbrs G rank w := by rw [hset]; simp
        exact ((mem_backNbrs G rank w e.2.2).mp hm).1
      · have hne_e := hne e he.1
        have h21 : e.2.1 ≠ w := fun h => hne_e (h.trans h22.symm)
        simp only [h21, ↓reduceIte]
        have hm : e.2.1 ∈ backNbrs G rank w := by rw [hset]; simp
        exact ((mem_backNbrs G rank w e.2.1).mp hm).1
      · have hm1 : e.2.1 ∈ backNbrs G rank w := by rw [hset]; simp
        have hm2 : e.2.2 ∈ backNbrs G rank w := by rw [hset]; simp
        by_cases h21 : e.2.1 = w
        · simp only [h21, ↓reduceIte]; exact ((mem_backNbrs G rank w e.2.2).mp hm2).1
        · simp only [h21, ↓reduceIte]; exact ((mem_backNbrs G rank w e.2.1).mp hm1).1
    · simp only [otherOf, hw, ↓reduceIte]
      exact (((mem_backNbrs G rank e.1 w).mp (hm he.2)).1).symm
  by_cases hcard2 : (backNbrs G rank w).card = 2
  · rw [if_pos hcard2]
    have hsub_back : backNbrs G rank w ⊆ G.neighborFinset w := by
      intro z hz
      rw [mem_neighborFinset]
      exact ((mem_backNbrs G rank w z).mp hz).1
    have hcard_sdiff : (G.neighborFinset w \ backNbrs G rank w).card = G.degree w - 2 := by
      have hu := Finset.sdiff_union_of_subset hsub_back
      have hd : Disjoint (G.neighborFinset w \ backNbrs G rank w) (backNbrs G rank w) :=
        disjoint_sdiff_self_left
      have hc := Finset.card_union_of_disjoint hd
      rw [hu, SimpleGraph.card_neighborFinset_eq_degree, hcard2] at hc
      omega
    rw [← hcard_sdiff]
    refine Finset.card_le_card_of_injOn otherOf ?_ hf_inj
    intro e he
    rw [Finset.mem_coe, Finset.mem_sdiff]
    refine ⟨hmem_nbr e he, ?_⟩
    rw [Finset.mem_coe, mem_E_w_iff] at he
    rcases hE_mem he.1 with ⟨hw, hbr⟩ | ⟨hw, hm⟩
    · exfalso
      rcases hbr with ⟨_, hset⟩ | ⟨_, hset⟩ | hset
      · rw [hset] at hcard2; simp at hcard2
      · rw [hset] at hcard2; simp at hcard2
      · have hm1 : e.2.1 ∈ backNbrs G rank w := by rw [hset]; simp
        have hm2 : e.2.2 ∈ backNbrs G rank w := by rw [hset]; simp
        have hlt1 := ((mem_backNbrs G rank w e.2.1).mp hm1).2
        have hlt2 := ((mem_backNbrs G rank w e.2.2).mp hm2).2
        rcases he.2 with h21 | h22
        · rw [h21] at hlt1; omega
        · rw [h22] at hlt2; omega
    · simp only [otherOf, hw, ↓reduceIte]
      intro hm_back
      have h1 := ((mem_backNbrs G rank e.1 w).mp (hm he.2)).2
      have h2 := ((mem_backNbrs G rank w e.1).mp hm_back).2
      omega
  · rw [if_neg hcard2, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card_of_injOn otherOf (fun e he => hmem_nbr e he) hf_inj

lemma dirColor_eq_fin_iff {V : Type} [DecidableEq V] {O : List (LEdge V)}
    (hnd : (O.map Prod.fst).Nodup) {x a b y : V} (he : (x, a, b) ∈ O) (side : V → Bool)
    (i : Fin 2) :
    dirColor O side x y = i ↔ xor (decide (a = y)) (side y) = decide (i = 1) := by
  unfold dirColor
  have hfind := find_fst_eq_some O (x, a, b) hnd he
  dsimp only at hfind
  rw [hfind]
  dsimp only
  cases ha : decide (a = y) <;> cases hs : side y <;> fin_cases i <;> dsimp only <;> decide

lemma bipColor_opp_of_backNbrs_pair {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (side : V → Bool) (hbip : ∀ u v : V, G.Adj u v → side u ≠ side v)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    {O : List (LEdge V)} (hre : IsReorient O (mkLList G rank))
    (hndO : (O.map Prod.fst).Nodup)
    {x y1 y2 : V} (hne : y1 ≠ y2) (hy1 : y1 ∈ backNbrs G rank x) (hy2 : y2 ∈ backNbrs G rank x) :
    bipColor O rank side s(x, y1) ≠ bipColor O rank side s(x, y2) := by
  obtain ⟨a, b, heO, hab, hbr⟩ := mem_O_of_backNbr G rank hback hre hy1
  have hcard2 : 2 ≤ (backNbrs G rank x).card := by
    have hsub : ({y1, y2} : Finset V) ⊆ backNbrs G rank x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    exact hc
  have hset : backNbrs G rank x = {a, b} := by
    rcases hbr with ⟨_, hs⟩ | ⟨_, hs⟩ | hs
    · exfalso; rw [hs] at hcard2; simp at hcard2
    · exfalso; rw [hs] at hcard2; simp at hcard2
    · exact hs
  have hmem1 : y1 = a ∨ y1 = b := by
    have : y1 ∈ ({a, b} : Finset V) := hset ▸ hy1
    simpa using this
  have hmem2 : y2 = a ∨ y2 = b := by
    have : y2 ∈ ({a, b} : Finset V) := hset ▸ hy2
    simpa using this
  have hadj1 : G.Adj x y1 := ((mem_backNbrs G rank x y1).mp hy1).1
  have hadj2 : G.Adj x y2 := ((mem_backNbrs G rank x y2).mp hy2).1
  have hlt1 : rank y1 < rank x := ((mem_backNbrs G rank x y1).mp hy1).2
  have hlt2 : rank y2 < rank x := ((mem_backNbrs G rank x y2).mp hy2).2
  have hs1 : side x ≠ side y1 := hbip x y1 hadj1
  have hs2 : side x ≠ side y2 := hbip x y2 hadj2
  have hs_eq : side y1 = side y2 := by
    cases hsx : side x <;> cases hsy1 : side y1 <;> cases hsy2 : side y2 <;>
      simp_all
  rw [bipColor_lt O rank side hlt1, bipColor_lt O rank side hlt2]
  have hfind := find_fst_eq_some O (x, a, b) hndO heO
  dsimp only at hfind
  unfold dirColor
  rw [hfind]
  rcases hmem1 with rfl | rfl <;> rcases hmem2 with rfl | rfl
  · exact False.elim (hne rfl)
  · simp only [decide_true, hne, decide_false, ← hs_eq]
    cases side y1 <;> decide
  · have hne' : y2 ≠ y1 := hne.symm
    simp only [decide_true, hne', decide_false, ← hs_eq]
    cases side y1 <;> decide
  · exact False.elim (hne rfl)

lemma bipColor_isAcyclic {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hinj : Function.Injective rank) (side : V → Bool) (hbip : ∀ u v : V, G.Adj u v → side u ≠ side v)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    {O : List (LEdge V)} (hre : IsReorient O (mkLList G rank))
    (hndO : (O.map Prod.fst).Nodup) (i : Fin 2) :
    (colorClassV G (bipColor O rank side) i).IsAcyclic := by
  classical
  refine isAcyclic_of_back_deg_le_one _ rank hinj fun x => ?_
  by_contra hgt
  have hge2 : 2 ≤ (backNbrs (colorClassV G (bipColor O rank side) i) rank x).card := by omega
  obtain ⟨y1, hy1, y2, hy2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (backNbrs (colorClassV G (bipColor O rank side) i) rank x).card)
  rw [mem_backNbrs, colorClassV_adj] at hy1 hy2
  have hb1 : y1 ∈ backNbrs G rank x := (mem_backNbrs G rank x y1).mpr ⟨hy1.1.1, hy1.2⟩
  have hb2 : y2 ∈ backNbrs G rank x := (mem_backNbrs G rank x y2).mpr ⟨hy2.1.1, hy2.2⟩
  have hopp := bipColor_opp_of_backNbrs_pair G rank side hbip hback hre hndO hne hb1 hb2
  exact hopp (hy1.1.2.trans hy2.1.2.symm)

lemma bipColor_degree_le_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hinj : Function.Injective rank) (side : V → Bool) (hbip : ∀ u v : V, G.Adj u v → side u ≠ side v)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2) (hΔ : ∀ v : V, G.degree v ≤ 4)
    {O : List (LEdge V)} (hre : IsReorient O (mkLList G rank))
    (hbal : ∀ w : V, -1 ≤ balL O w ∧ balL O w ≤ 1)
    (i : Fin 2) (w : V) :
    (colorClassV G (bipColor O rank side) i).degree w ≤ 2 := by
  let c := bipColor O rank side
  have hndE : ((mkLList G rank).map Prod.fst).Nodup := mkLList_nodup_fst G rank hback
  have hndO_fst : (O.map Prod.fst).Nodup := hre.nodup_fst hndE
  have hndO : O.Nodup := List.Nodup.of_map Prod.fst hndO_fst
  have hneO : ∀ e ∈ O, e.2.1 ≠ e.2.2 := hre.no_self (mkLList_no_self G rank hback)
  let S : Finset V := (colorClassV G c i).neighborFinset w
  let S_fwd : Finset V := S.filter (fun z => rank w < rank z)
  let S_back : Finset V := S.filter (fun z => rank z < rank w)
  have hS_mem : ∀ {z : V}, z ∈ S ↔ G.Adj w z ∧ c s(w, z) = i := by
    intro z
    simp [S, mem_neighborFinset, colorClassV_adj]
  have hsplit : S.card = S_back.card + S_fwd.card := by
    have hsub : S = S_back ∪ S_fwd := by
      ext z
      simp only [Finset.mem_union, S_back, S_fwd, Finset.mem_filter]
      constructor
      · intro hzS
        have hadj := (hS_mem.mp hzS).1
        have hne_zw : z ≠ w := hadj.ne'
        have hr_ne : rank z ≠ rank w := fun h => hne_zw (hinj h)
        rcases Nat.lt_or_gt_of_ne hr_ne with hlt | hgt
        · exact Or.inl ⟨hzS, hlt⟩
        · exact Or.inr ⟨hzS, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint S_back S_fwd := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [S_back, S_fwd, Finset.mem_filter] at hz1 hz2
      omega
    rw [hsub, Finset.card_union_of_disjoint hdisj]
  let wantPos : Bool := xor (decide (i = 1)) (side w)
  let O_half : Finset (LEdge V) :=
    (O.filter (fun e => decide ((if wantPos then e.2.1 else e.2.2) = w))).toFinset
  have hOhalf_bound : O_half.card ≤ (degL O w + 1) / 2 :=
    half_bound_of_bal O w hneO hndO (hbal w) wantPos
  have hdegO_bound : degL O w ≤ if (backNbrs G rank w).card = 2 then 2 else 4 := by
    rw [hre.degL_eq w]
    have hle := degL_mkLList_le G rank hinj hback w
    have hdw := hΔ w
    by_cases h2 : (backNbrs G rank w).card = 2 <;> simp only [h2, ↓reduceIte] at hle ⊢ <;> omega
  have hactive_le : ∀ (active : Finset V),
      (∀ z ∈ active, z ∈ S ∧ (rank w < rank z ∨ (backNbrs G rank w).card ≤ 1)) →
      active.card ≤ O_half.card := by
    intro active hact
    have hz_mem_O : ∀ z ∈ active, ∃ e : LEdge V,
        e ∈ O_half ∧ (rank w < rank z → e.1 = z) ∧ (rank z < rank w → e.1 = w) := by
      intro z hz
      obtain ⟨hzS, hside_rank⟩ := hact z hz
      obtain ⟨hadj, hcol⟩ := hS_mem.mp hzS
      have hr_ne : rank z ≠ rank w := fun h => hadj.ne' (hinj h)
      rcases Nat.lt_or_gt_of_ne hr_ne with hzw_lt | hwz_lt
      · have hback1 : (backNbrs G rank w).card ≤ 1 := by
          rcases hside_rank with hgt | hle
          · exfalso; omega
          · exact hle
        have hbw : z ∈ backNbrs G rank w := (mem_backNbrs G rank w z).mpr ⟨hadj, hzw_lt⟩
        obtain ⟨a, b, heO, hab, hbr⟩ := mem_O_of_backNbr G rank hback hre hbw
        have hset_z : (a = w ∧ b = z) ∨ (b = w ∧ a = z) := by
          rcases hbr with ⟨rfl, hset⟩ | ⟨rfl, hset⟩ | hset
          · have hmz : z ∈ ({b} : Finset V) := hset ▸ hbw
            simp only [Finset.mem_singleton] at hmz
            exact Or.inl ⟨rfl, hmz.symm⟩
          · have hmz : z ∈ ({a} : Finset V) := hset ▸ hbw
            simp only [Finset.mem_singleton] at hmz
            exact Or.inr ⟨rfl, hmz.symm⟩
          · exfalso
            have hc2 : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
            rw [← hset] at hc2
            omega
        have hc_eq : bipColor O rank side s(w, z) = i := hcol
        rw [bipColor_lt O rank side hzw_lt] at hc_eq
        have hxor := (dirColor_eq_fin_iff hndO_fst heO side i).mp hc_eq
        have hs_opp : side z = !side w := by
          have hsne := hbip w z hadj
          cases hsw : side w <;> cases hsz : side z <;> simp_all
        have ha_opp : decide (a = z) = !decide (a = w) := by
          rcases hset_z with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hab]
          · simp [hab]
        have hx_flip : xor (!decide (a = w)) (!side w) = xor (decide (a = w)) (side w) := by
          cases decide (a = w) <;> cases side w <;> rfl
        rw [hs_opp, ha_opp, hx_flip] at hxor
        have hmatch : (if wantPos then a else b) = w := by
          cases hw_pos : wantPos <;> simp only [wantPos] at hw_pos
          · have hda : decide (a = w) = false := by
              cases hda' : decide (a = w) <;> cases hsw : side w <;> simp_all
            have hne_aw : a ≠ w := by simp at hda; exact hda
            rcases hset_z with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact False.elim (hne_aw rfl)
            · rfl
          · have hda : decide (a = w) = true := by
              cases hda' : decide (a = w) <;> cases hsw : side w <;> simp_all
            simpa using hda
        refine ⟨(w, a, b), ?_, fun hgt => False.elim (by omega), fun _ => rfl⟩
        simp only [O_half, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨heO, hmatch⟩
      · have hbz : w ∈ backNbrs G rank z := (mem_backNbrs G rank z w).mpr ⟨hadj.symm, hwz_lt⟩
        obtain ⟨a, b, heO, hab, hbr⟩ := mem_O_of_backNbr G rank hback hre hbz
        have hwb : a = w ∨ b = w := by
          rcases hbr with ⟨_, hset⟩ | ⟨_, hset⟩ | hset
          · have hmw : w ∈ ({b} : Finset V) := hset ▸ hbz
            simp only [Finset.mem_singleton] at hmw
            exact Or.inr hmw.symm
          · have hmw : w ∈ ({a} : Finset V) := hset ▸ hbz
            simp only [Finset.mem_singleton] at hmw
            exact Or.inl hmw.symm
          · have hmw : w ∈ ({a, b} : Finset V) := hset ▸ hbz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmw
            exact hmw.imp Eq.symm Eq.symm
        have hc_eq : bipColor O rank side s(z, w) = i := by
          simpa [c, Sym2.eq_swap] using hcol
        rw [bipColor_lt O rank side hwz_lt] at hc_eq
        have hxor := (dirColor_eq_fin_iff hndO_fst heO side i).mp hc_eq
        have hmatch : (if wantPos then a else b) = w := by
          cases hw_pos : wantPos <;> simp only [wantPos] at hw_pos
          · have hda : decide (a = w) = false := by
              cases hda' : decide (a = w) <;> cases hsw : side w <;> simp_all
            have hne_aw : a ≠ w := by simp at hda; exact hda
            rcases hwb with rfl | rfl
            · exact False.elim (hne_aw rfl)
            · rfl
          · have hda : decide (a = w) = true := by
              cases hda' : decide (a = w) <;> cases hsw : side w <;> simp_all
            simpa using hda
        refine ⟨(z, a, b), ?_, fun _ => rfl, fun hlt => False.elim (by omega)⟩
        simp only [O_half, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨heO, hmatch⟩
    let phi : V → LEdge V := fun z =>
      if hz : z ∈ active then Classical.choose (hz_mem_O z hz) else (w, w, w)
    refine Finset.card_le_card_of_injOn phi ?_ ?_
    · intro z hz
      rw [Finset.mem_coe] at hz ⊢
      simp only [phi, hz, ↓reduceDIte]
      exact (Classical.choose_spec (hz_mem_O z hz)).1
    · intro z1 hz1 z2 hz2 hEq
      rw [Finset.mem_coe] at hz1 hz2
      have hsp1 := Classical.choose_spec (hz_mem_O z1 hz1)
      have hsp2 := Classical.choose_spec (hz_mem_O z2 hz2)
      simp only [phi, hz1, hz2, ↓reduceDIte] at hEq
      have hfst : (Classical.choose (hz_mem_O z1 hz1)).1 =
          (Classical.choose (hz_mem_O z2 hz2)).1 := congrArg Prod.fst hEq
      have hadj1 : G.Adj w z1 := (hS_mem.mp (hact z1 hz1).1).1
      have hadj2 : G.Adj w z2 := (hS_mem.mp (hact z2 hz2).1).1
      have hr1 : rank z1 ≠ rank w := fun h => hadj1.ne' (hinj h)
      have hr2 : rank z2 ≠ rank w := fun h => hadj2.ne' (hinj h)
      rcases Nat.lt_or_gt_of_ne hr1 with h1lt | h1gt <;> rcases Nat.lt_or_gt_of_ne hr2 with h2lt | h2gt
      · have hle1 : (backNbrs G rank w).card ≤ 1 := by
          rcases (hact z1 hz1).2 with hgt | hle
          · exfalso; omega
          · exact hle
        have hm1 : z1 ∈ backNbrs G rank w := (mem_backNbrs G rank w z1).mpr ⟨hadj1, h1lt⟩
        have hm2 : z2 ∈ backNbrs G rank w := (mem_backNbrs G rank w z2).mpr ⟨hadj2, h2lt⟩
        by_contra hne_zz
        exact absurd (Finset.one_lt_card.mpr ⟨z1, hm1, z2, hm2, hne_zz⟩) (by omega)
      · exfalso
        have hf1 := hsp1.2.2 h1lt
        have hf2 := hsp2.2.1 h2gt
        rw [hf1, hf2] at hfst
        exact hadj2.ne hfst
      · exfalso
        have hf1 := hsp1.2.1 h1gt
        have hf2 := hsp2.2.2 h2lt
        rw [hf1, hf2] at hfst
        exact hadj1.ne' hfst
      · have hf1 := hsp1.2.1 h1gt
        have hf2 := hsp2.2.1 h2gt
        rw [hf1, hf2] at hfst
        exact hfst
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  change S.card ≤ 2
  by_cases hcard2 : (backNbrs G rank w).card = 2
  · have hSback_le : S_back.card ≤ 1 := by
      by_contra hgt
      have hge2 : 2 ≤ S_back.card := by omega
      obtain ⟨y1, hy1, y2, hy2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S_back.card)
      simp only [S_back, Finset.mem_filter, S, mem_neighborFinset, colorClassV_adj] at hy1 hy2
      have hb1 : y1 ∈ backNbrs G rank w := (mem_backNbrs G rank w y1).mpr ⟨hy1.1.1, hy1.2⟩
      have hb2 : y2 ∈ backNbrs G rank w := (mem_backNbrs G rank w y2).mpr ⟨hy2.1.1, hy2.2⟩
      have hopp := bipColor_opp_of_backNbrs_pair G rank side hbip hback hre hndO_fst hne hb1 hb2
      exact hopp (hy1.1.2.trans hy2.1.2.symm)
    have hSfwd_le : S_fwd.card ≤ O_half.card := by
      refine hactive_le S_fwd fun z hz => ?_
      simp only [S_fwd, Finset.mem_filter] at hz
      exact ⟨hz.1, Or.inl hz.2⟩
    simp only [hcard2, ↓reduceIte] at hdegO_bound
    rw [hsplit]
    omega
  · have hS_le : S.card ≤ O_half.card :=
      hactive_le S fun z hz => ⟨hz, Or.inr (by have := hback w; omega)⟩
    simp only [hcard2, ↓reduceIte] at hdegO_bound
    omega

theorem bipartite_two_deg_hasTwoLF_V {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (hΔ : G.maxDegree ≤ 4)
    (side : V → Bool) (hbip : ∀ u v : V, G.Adj u v → side u ≠ side v) :
    HasTwoLF G := by
  obtain ⟨rank, hinj, hback⟩ := exists_two_deg_rank G hdeg
  obtain ⟨O, hre, hbal⟩ := exists_balanced_orientation (mkLList G rank)
  have hndO : (O.map Prod.fst).Nodup := hre.nodup_fst (mkLList_nodup_fst G rank hback)
  refine ⟨bipColor O rank side, (isLinearColoringV_iff_degree G _).mpr fun i => ⟨?_, ?_⟩⟩
  · exact bipColor_isAcyclic G rank hinj side hbip hback hre hndO i
  · intro w
    exact bipColor_degree_le_two G rank hinj side hbip hback (fun v => (G.degree_le_maxDegree v).trans hΔ) hre hbal i w

end BipartiteTheorem

end Arxiv200706066BipCore
