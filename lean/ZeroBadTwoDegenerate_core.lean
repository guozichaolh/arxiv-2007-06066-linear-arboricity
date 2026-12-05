import MinimalCounterexample_core
import BipartiteTwoDegenerate_core

/-!
# Zero-Bad-Component 2-Degenerate Delta <= 4 Linear Arboricity Theorem (Core)

Proves `zero_bad_two_deg_hasTwoLF_V`: for ANY finite 2-degenerate graph (not
assumed bipartite) with `G.maxDegree <= 4`, if there exists an injective ranking
`rank : V -> N` with back-degree <= 2 such that `NoBadComp G rank` holds (every
connected component of the signed back-pair multigraph `mkSLList G rank` either
contains a vertex of degree < 4 or has an even number of symmetric edges), then
`HasTwoLF G`.

The proof has four parts:
1. Signed edge lists (`SEdge V`), signed colorings (`CSEdge V`), signed trails
   (`IsTrail`, `colorTrail`), and the telescoping balance identity `sbal_colorTrail`.
2. Hierholzer Eulerian cycle construction (`exists_euler_cycle`) via trail
   extraction (`walkSTrail`), trail splitting, and strong-induction splicing.
3. Connected signed balance via `Option V` virtual vertex (`exists_signed_balance_connected`)
   and component decomposition (`exists_signed_balance`).
4. Graph bridge (`zero_bad_two_deg_hasTwoLF_V`) reusing `isAcyclic_of_back_deg_le_one`
   and `degL_mkLList_le` from `BipartiteTwoDegenerate_core`.
-/

namespace Arxiv200706066ZeroBadCore

open SimpleGraph Finset Arxiv200706066Core Arxiv200706066BipCore

section SignedEuler

structure SEdge (V : Type) where
  owner : V
  u : V
  v : V
  isSym : Bool
  deriving DecidableEq

structure CSEdge (V : Type) where
  owner : V
  u : V
  v : V
  isSym : Bool
  cu : Bool
  deriving DecidableEq

def CSEdge.cv {V : Type} (e : CSEdge V) : Bool :=
  if e.isSym then e.cu else !e.cu

def CSEdge.toSEdge {V : Type} (c : CSEdge V) : SEdge V :=
  ⟨c.owner, c.u, c.v, c.isSym⟩

def flipSEdge {V : Type} (e : SEdge V) : SEdge V :=
  ⟨e.owner, e.v, e.u, e.isSym⟩

def boolSign : Bool → ℤ
  | false => -1
  | true => 1

lemma boolSign_not (b : Bool) : boolSign (!b) = - boolSign b := by
  cases b <;> rfl

lemma boolSign_abs_one (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp [boolSign]

def sdeg {V : Type} [DecidableEq V] (E : List (SEdge V)) (w : V) : ℕ :=
  (E.map (fun e => (if e.u = w then 1 else 0) + (if e.v = w then 1 else 0))).sum

def cdeg {V : Type} [DecidableEq V] (C : List (CSEdge V)) (w : V) : ℕ :=
  sdeg (C.map CSEdge.toSEdge) w

def symCount {V : Type} (E : List (SEdge V)) : ℕ :=
  (E.filter (fun e => e.isSym)).length

def sbal {V : Type} [DecidableEq V] (C : List (CSEdge V)) (w : V) : ℤ :=
  (C.map (fun c =>
    (if c.u = w then boolSign c.cu else 0) +
    (if c.v = w then boolSign c.cv else 0))).sum

def IsSEdgeReorient {V : Type} (O E : List (SEdge V)) : Prop :=
  List.Perm
    (O.map (fun e => (e.owner, s(e.u, e.v), e.isSym)))
    (E.map (fun e => (e.owner, s(e.u, e.v), e.isSym)))

def IsColoredOf {V : Type} (C : List (CSEdge V)) (E : List (SEdge V)) : Prop :=
  IsSEdgeReorient (C.map CSEdge.toSEdge) E

@[simp] lemma sdeg_nil {V : Type} [DecidableEq V] (w : V) :
    sdeg ([] : List (SEdge V)) w = 0 := rfl

@[simp] lemma sdeg_cons {V : Type} [DecidableEq V] (e : SEdge V) (E : List (SEdge V)) (w : V) :
    sdeg (e :: E) w = (if e.u = w then 1 else 0) + (if e.v = w then 1 else 0) + sdeg E w := by
  simp [sdeg]

@[simp] lemma sdeg_append {V : Type} [DecidableEq V] (A B : List (SEdge V)) (w : V) :
    sdeg (A ++ B) w = sdeg A w + sdeg B w := by
  simp [sdeg, List.sum_append]

@[simp] lemma symCount_nil {V : Type} : symCount ([] : List (SEdge V)) = 0 := rfl

@[simp] lemma symCount_cons {V : Type} (e : SEdge V) (E : List (SEdge V)) :
    symCount (e :: E) = (if e.isSym = true then 1 else 0) + symCount E := by
  unfold symCount
  cases hs : e.isSym <;> simp [hs, Nat.add_comm]

@[simp] lemma symCount_append {V : Type} (A B : List (SEdge V)) :
    symCount (A ++ B) = symCount A + symCount B := by
  simp [symCount, List.filter_append]

@[simp] lemma sbal_nil {V : Type} [DecidableEq V] (w : V) :
    sbal ([] : List (CSEdge V)) w = 0 := rfl

@[simp] lemma sbal_cons {V : Type} [DecidableEq V] (c : CSEdge V) (C : List (CSEdge V)) (w : V) :
    sbal (c :: C) w =
      (if c.u = w then boolSign c.cu else 0) +
      (if c.v = w then boolSign c.cv else 0) + sbal C w := by
  simp [sbal]

@[simp] lemma sbal_append {V : Type} [DecidableEq V] (A B : List (CSEdge V)) (w : V) :
    sbal (A ++ B) w = sbal A w + sbal B w := by
  simp [sbal, List.sum_append]

lemma sbal_abs_le_cdeg {V : Type} [DecidableEq V] (C : List (CSEdge V)) (w : V) :
    -(cdeg C w : ℤ) ≤ sbal C w ∧ sbal C w ≤ (cdeg C w : ℤ) := by
  induction C with
  | nil => simp [cdeg]
  | cons c rest ih =>
    simp only [sbal_cons, cdeg, List.map_cons, sdeg_cons, CSEdge.toSEdge, Nat.cast_add] at ih ⊢
    rcases boolSign_abs_one c.cu with hcu | hcu <;>
    rcases boolSign_abs_one c.cv with hcv | hcv <;>
    by_cases h1 : c.u = w <;> by_cases h2 : c.v = w <;>
      simp [h1, h2, hcu, hcv] at ih ⊢ <;> omega

lemma IsSEdgeReorient.refl {V : Type} (E : List (SEdge V)) : IsSEdgeReorient E E :=
  List.Perm.refl _

lemma IsSEdgeReorient.symm {V : Type} {O E : List (SEdge V)} (h : IsSEdgeReorient O E) :
    IsSEdgeReorient E O := List.Perm.symm h

lemma IsSEdgeReorient.trans {V : Type} {A B C : List (SEdge V)}
    (h1 : IsSEdgeReorient A B) (h2 : IsSEdgeReorient B C) : IsSEdgeReorient A C :=
  List.Perm.trans h1 h2

lemma IsSEdgeReorient.append {V : Type} {A1 B1 A2 B2 : List (SEdge V)}
    (h1 : IsSEdgeReorient A1 B1) (h2 : IsSEdgeReorient A2 B2) :
    IsSEdgeReorient (A1 ++ A2) (B1 ++ B2) := by
  unfold IsSEdgeReorient
  rw [List.map_append, List.map_append]
  exact List.Perm.append h1 h2

lemma IsSEdgeReorient.cons_same {V : Type} (e : SEdge V) {A B : List (SEdge V)}
    (h : IsSEdgeReorient A B) : IsSEdgeReorient (e :: A) (e :: B) :=
  List.Perm.cons _ h

lemma isSEdgeReorient_flip_cons {V : Type} (e : SEdge V) (E : List (SEdge V)) :
    IsSEdgeReorient (flipSEdge e :: E) (e :: E) := by
  unfold IsSEdgeReorient flipSEdge
  simp [Sym2.eq_swap]

lemma IsSEdgeReorient.length_eq {V : Type} {O E : List (SEdge V)} (h : IsSEdgeReorient O E) :
    O.length = E.length := by
  have hl := List.Perm.length_eq h
  simpa using hl

lemma IsSEdgeReorient.mem_pair {V : Type} {O E : List (SEdge V)} (h : IsSEdgeReorient O E)
    {e : SEdge V} (he : e ∈ O) :
    ∃ e' ∈ E, e.owner = e'.owner ∧ e.isSym = e'.isSym ∧
      ((e.u = e'.u ∧ e.v = e'.v) ∨ (e.u = e'.v ∧ e.v = e'.u)) := by
  have hm : (e.owner, s(e.u, e.v), e.isSym) ∈
      E.map (fun p => (p.owner, s(p.u, p.v), p.isSym)) :=
    h.subset (List.mem_map_of_mem he)
  rw [List.mem_map] at hm
  rcases hm with ⟨e', he', heq⟩
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨hown, hs, hsym⟩
  have hp : (e.u = e'.u ∧ e.v = e'.v) ∨ (e.u = e'.v ∧ e.v = e'.u) := by
    have := Sym2.eq_iff.mp hs
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
  exact ⟨e', he', hown.symm, hsym.symm, hp⟩

lemma IsSEdgeReorient.no_self {V : Type} {O E : List (SEdge V)} (h : IsSEdgeReorient O E)
    (hE : ∀ e ∈ E, e.u ≠ e.v) : ∀ e ∈ O, e.u ≠ e.v := by
  intro e he
  obtain ⟨e', he', _, _, hpair⟩ := h.mem_pair he
  have hne := hE e' he'
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact hne
  · rw [h1, h2]; exact hne.symm

lemma IsSEdgeReorient.sdeg_eq {V : Type} [DecidableEq V] {O E : List (SEdge V)}
    (h : IsSEdgeReorient O E) (w : V) : sdeg O w = sdeg E w := by
  let f : (V × Sym2 V × Bool) → ℕ := fun p =>
    Sym2.lift ⟨fun a b => (if a = w then 1 else 0) + (if b = w then 1 else 0),
      fun _ _ => Nat.add_comm _ _⟩ p.2.1
  have hsum : ((O.map (fun e => (e.owner, s(e.u, e.v), e.isSym))).map f).sum =
      ((E.map (fun e => (e.owner, s(e.u, e.v), e.isSym))).map f).sum :=
    (List.Perm.map f h).sum_eq
  have heq : ∀ L : List (SEdge V),
      sdeg L w = ((L.map (fun e => (e.owner, s(e.u, e.v), e.isSym))).map f).sum := by
    intro L
    induction L with
    | nil => simp [f]
    | cons e rest ih => simp [sdeg_cons, ih, f, Nat.add_assoc]
  rw [heq O, heq E]
  exact hsum

lemma IsSEdgeReorient.symCount_eq {V : Type} {O E : List (SEdge V)}
    (h : IsSEdgeReorient O E) : symCount O = symCount E := by
  let f : (V × Sym2 V × Bool) → ℕ := fun p => if p.2.2 then 1 else 0
  have hsum : ((O.map (fun e => (e.owner, s(e.u, e.v), e.isSym))).map f).sum =
      ((E.map (fun e => (e.owner, s(e.u, e.v), e.isSym))).map f).sum :=
    (List.Perm.map f h).sum_eq
  have heq : ∀ L : List (SEdge V),
      symCount L = ((L.map (fun e => (e.owner, s(e.u, e.v), e.isSym))).map f).sum := by
    intro L
    induction L with
    | nil => simp [f]
    | cons e rest ih =>
      simp only [symCount_cons, List.map_cons, List.sum_cons, ih, f]
  rw [heq O, heq E]
  exact hsum

lemma IsSEdgeReorient.nodup_owner {V : Type} {O E : List (SEdge V)} (h : IsSEdgeReorient O E)
    (hn : (E.map SEdge.owner).Nodup) : (O.map SEdge.owner).Nodup := by
  have hm := List.Perm.map Prod.fst h
  rw [List.map_map, List.map_map] at hm
  change List.Perm (O.map SEdge.owner) (E.map SEdge.owner) at hm
  exact hm.nodup_iff.mpr hn

lemma IsColoredOf.nodup_owner {V : Type} {C : List (CSEdge V)} {E : List (SEdge V)}
    (h : IsColoredOf C E) (hn : (E.map SEdge.owner).Nodup) : (C.map CSEdge.owner).Nodup := by
  have h1 : ((C.map CSEdge.toSEdge).map SEdge.owner).Nodup := IsSEdgeReorient.nodup_owner h hn
  rwa [List.map_map] at h1

lemma IsSEdgeReorient.mem_symm {V : Type} {A B : List (SEdge V)} (h : IsSEdgeReorient A B)
    {e : SEdge V} (he : e ∈ B) :
    ∃ e' ∈ A, e.owner = e'.owner ∧ e.isSym = e'.isSym ∧
      ((e.u = e'.u ∧ e.v = e'.v) ∨ (e.u = e'.v ∧ e.v = e'.u)) :=
  h.symm.mem_pair he

lemma sum_sdeg_eq_two_mul {V : Type} [Fintype V] [DecidableEq V] :
    ∀ (E : List (SEdge V)), (∑ w : V, sdeg E w) = 2 * E.length
  | [] => by simp
  | e :: rest => by
    have ih := sum_sdeg_eq_two_mul rest
    simp only [sdeg_cons, Finset.sum_add_distrib, List.length_cons]
    have h1 : (∑ w : V, if e.u = w then 1 else 0) = 1 := by
      simp [Finset.sum_ite_eq]
    have h2 : (∑ w : V, if e.v = w then 1 else 0) = 1 := by
      simp [Finset.sum_ite_eq]
    omega

lemma odd_sdeg_card_even {V : Type} [Fintype V] [DecidableEq V] (E : List (SEdge V)) :
    (Finset.univ.filter (fun w : V => sdeg E w % 2 = 1)).card % 2 = 0 := by
  have hsum := sum_sdeg_eq_two_mul E
  have hsplit : ∀ f : V → ℕ, ∀ s : Finset V,
      (∑ w ∈ s, f w) % 2 = (s.filter (fun w => f w % 2 = 1)).card % 2 := by
    intro f s
    induction s using Finset.induction with
    | empty => simp
    | insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      by_cases hf : f a % 2 = 1
      · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
        omega
      · simp only [hf, ↓reduceIte]
        omega
  have h0 := hsplit (sdeg E) Finset.univ
  rw [hsum] at h0
  omega

section Trails

def IsTrail {V : Type} : List (SEdge V) → V → V → Prop
  | [], s, t => s = t
  | e :: rest, s, t => e.u = s ∧ IsTrail rest e.v t

def trailOutStart {V : Type} : List (SEdge V) → Bool → Bool
  | [], startCol => startCol
  | e :: rest, startCol => trailOutStart rest (if e.isSym then !startCol else startCol)

def colorTrail {V : Type} : List (SEdge V) → Bool → List (CSEdge V)
  | [], _ => []
  | e :: rest, startCol =>
    ⟨e.owner, e.u, e.v, e.isSym, startCol⟩ ::
      colorTrail rest (if e.isSym then !startCol else startCol)

lemma colorTrail_map_toSEdge {V : Type} :
    ∀ (T : List (SEdge V)) (b : Bool),
      (colorTrail T b).map CSEdge.toSEdge = T
  | [], _ => rfl
  | e :: rest, b => by
    simp [colorTrail, CSEdge.toSEdge, colorTrail_map_toSEdge rest]

lemma isColoredOf_colorTrail {V : Type} (T : List (SEdge V)) (b : Bool) :
    IsColoredOf (colorTrail T b) T := by
  unfold IsColoredOf
  rw [colorTrail_map_toSEdge]
  exact IsSEdgeReorient.refl T

lemma trailOutStart_eq {V : Type} :
    ∀ (T : List (SEdge V)) (b : Bool),
      trailOutStart T b = if symCount T % 2 = 0 then b else !b
  | [], b => by simp [trailOutStart]
  | e :: rest, b => by
    have ih := trailOutStart_eq rest (if e.isSym then !b else b)
    simp only [trailOutStart, symCount_cons, ih]
    cases hs : e.isSym <;> cases hb : b <;>
      by_cases hmod : symCount rest % 2 = 0 <;>
      simp_all [Nat.add_mod]

lemma sbal_colorTrail {V : Type} [DecidableEq V] :
    ∀ (T : List (SEdge V)) (s t : V) (b : Bool),
      IsTrail T s t → ∀ w : V,
        sbal (colorTrail T b) w =
          (if s = w then boolSign b else 0) -
          (if t = w then boolSign (trailOutStart T b) else 0)
  | [], s, t, b, htr, w => by
    simp only [IsTrail] at htr
    subst htr
    simp [colorTrail, trailOutStart]
  | e :: rest, s, t, b, htr, w => by
    rcases htr with ⟨rfl, hrest⟩
    let nextB := if e.isSym then !b else b
    have ih := sbal_colorTrail rest e.v t nextB hrest w
    have hcv : CSEdge.cv ⟨e.owner, e.u, e.v, e.isSym, b⟩ = !nextB := by
      unfold CSEdge.cv
      dsimp only [nextB]
      cases e.isSym <;> simp
    simp only [colorTrail, trailOutStart, sbal_cons, hcv, boolSign_not]
    rw [ih]
    dsimp only [nextB]
    by_cases h1 : e.u = w <;> by_cases h2 : e.v = w <;> by_cases h3 : t = w <;>
      cases hs : e.isSym <;> cases hb : b <;>
      simp [h1, h2, h3, boolSign] <;> omega

lemma sbal_closed_colorTrail {V : Type} [DecidableEq V]
    {T : List (SEdge V)} {r : V} (htr : IsTrail T r r) (b : Bool) (w : V) :
    (symCount T % 2 = 0 → sbal (colorTrail T b) w = 0) ∧
    (symCount T % 2 = 1 →
      sbal (colorTrail T b) w = if r = w then 2 * boolSign b else 0) := by
  have h := sbal_colorTrail T r r b htr w
  rw [trailOutStart_eq] at h
  constructor
  · intro hev
    simp only [hev, ↓reduceIte] at h
    omega
  · intro hodd
    have hne : symCount T % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, boolSign_not] at h
    by_cases hrw : r = w <;> simp [hrw] at h ⊢ <;> omega

lemma sdeg_trail_mod_two {V : Type} [DecidableEq V] :
    ∀ (T : List (SEdge V)) (s t : V), IsTrail T s t →
      ∀ w : V, (sdeg T w : ℤ) % 2 =
        ((if s = w then (1 : ℤ) else 0) + (if t = w then (1 : ℤ) else 0)) % 2
  | [], s, t, htr, w => by
    simp only [IsTrail] at htr
    subst htr
    by_cases hsw : s = w <;> simp [hsw]
  | e :: rest, s, t, htr, w => by
    rcases htr with ⟨rfl, hrest⟩
    have ih := sdeg_trail_mod_two rest e.v t hrest w
    simp only [sdeg_cons, Nat.cast_add]
    by_cases h1 : e.u = w <;> by_cases h2 : e.v = w <;> by_cases h3 : t = w <;>
      simp [h1, h2, h3] at ih ⊢ <;> omega

lemma isTrail_append {V : Type} :
    ∀ {A B : List (SEdge V)} {a b c : V},
      IsTrail A a b → IsTrail B b c → IsTrail (A ++ B) a c
  | [], _, _, _, _, ha, hb => by
    simp only [IsTrail] at ha
    subst ha
    exact hb
  | e :: rest, B, _, b, c, ha, hb => by
    rcases ha with ⟨rfl, ha'⟩
    exact ⟨rfl, isTrail_append ha' hb⟩

lemma sdeg_pos_of_mem_left {V : Type} [DecidableEq V] {E : List (SEdge V)} {e : SEdge V}
    (he : e ∈ E) : 0 < sdeg E e.u := by
  induction E with
  | nil => simp at he
  | cons a rest ih =>
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · have := ih he
      simp only [sdeg_cons]
      omega

def InE {V : Type} (E : List (SEdge V)) (w : V) : Prop :=
  ∃ e ∈ E, e.u = w ∨ e.v = w

lemma inE_iff_sdeg_pos {V : Type} [DecidableEq V] (E : List (SEdge V)) (w : V) :
    InE E w ↔ 0 < sdeg E w := by
  induction E with
  | nil => simp [InE]
  | cons e rest ih =>
    simp only [InE, List.mem_cons, sdeg_cons] at ih ⊢
    constructor
    · rintro ⟨a, rfl | ha, hor⟩
      · rcases hor with rfl | rfl <;> simp
      · have := ih.mp ⟨a, ha, hor⟩
        omega
    · intro hpos
      by_cases h1 : e.u = w
      · exact ⟨e, Or.inl rfl, Or.inl h1⟩
      · by_cases h2 : e.v = w
        · exact ⟨e, Or.inl rfl, Or.inr h2⟩
        · have hrest : 0 < sdeg rest w := by simp [h1, h2] at hpos; exact hpos
          obtain ⟨a, ha, hor⟩ := ih.mpr hrest
          exact ⟨a, Or.inr ha, hor⟩

lemma IsSEdgeReorient.inE_iff {V : Type} [DecidableEq V] {O E : List (SEdge V)}
    (h : IsSEdgeReorient O E) (w : V) : InE O w ↔ InE E w := by
  rw [inE_iff_sdeg_pos, inE_iff_sdeg_pos, h.sdeg_eq w]

lemma split_trail_at {V : Type} :
    ∀ {T : List (SEdge V)} {s t u : V},
      IsTrail T s t → InE T u →
      ∃ T1 T2 : List (SEdge V), T = T1 ++ T2 ∧ IsTrail T1 s u ∧ IsTrail T2 u t
  | [], _, _, u, _, hu => by
    exfalso
    rcases hu with ⟨_, hm, _⟩
    simp at hm
  | e :: rest, s, t, u, htr, hu => by
    rcases htr with ⟨rfl, hrest⟩
    rcases hu with ⟨a, hm, hor⟩
    simp only [List.mem_cons] at hm
    rcases hm with ha_eq | hmem
    · rw [ha_eq] at hor
      rcases hor with rfl | rfl
      · exact ⟨[], e :: rest, rfl, rfl, ⟨rfl, hrest⟩⟩
      · exact ⟨[e], rest, rfl, ⟨rfl, rfl⟩, hrest⟩
    · obtain ⟨R1, R2, hR, hT1, hT2⟩ := split_trail_at hrest ⟨a, hmem, hor⟩
      exact ⟨e :: R1, R2, by simp [hR], ⟨rfl, hT1⟩, hT2⟩

end Trails

section Hierholzer

def extractSIncident {V : Type} [DecidableEq V] :
    List (SEdge V) → V → Option (SEdge V × List (SEdge V))
  | [], _ => none
  | e :: rest, cur =>
    if e.u = cur then some (e, rest)
    else if e.v = cur then some (flipSEdge e, rest)
    else (extractSIncident rest cur).map (fun p => (p.1, e :: p.2))

lemma extractSIncident_none_iff {V : Type} [DecidableEq V] (E : List (SEdge V)) (cur : V) :
    extractSIncident E cur = none ↔ sdeg E cur = 0 := by
  induction E with
  | nil => simp [extractSIncident]
  | cons e rest ih =>
    simp only [extractSIncident, sdeg_cons]
    by_cases h1 : e.u = cur
    · simp [h1]
    · by_cases h2 : e.v = cur
      · simp [h1, h2]
      · simp [h1, h2, Option.map_eq_none_iff, ih]

lemma extractSIncident_some_spec {V : Type} [DecidableEq V] {E : List (SEdge V)} {cur : V}
    {e' : SEdge V} {rest : List (SEdge V)}
    (h : extractSIncident E cur = some (e', rest)) :
    e'.u = cur ∧ rest.length + 1 = E.length ∧ IsSEdgeReorient (e' :: rest) E := by
  induction E generalizing e' rest with
  | nil => simp [extractSIncident] at h
  | cons a l ih =>
    simp only [extractSIncident] at h
    by_cases h1 : a.u = cur
    · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨h1, rfl, IsSEdgeReorient.refl _⟩
    · by_cases h2 : a.v = cur
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨h2, rfl, isSEdgeReorient_flip_cons a l⟩
      · simp only [h1, h2, ↓reduceIte, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨p1, p2⟩, hp, hp_eq⟩
        rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
        obtain ⟨hp1, hlen, hre⟩ := ih hp
        refine ⟨hp1, by simp [hlen], ?_⟩
        have hswap : IsSEdgeReorient (p1 :: a :: p2) (a :: p1 :: p2) := by
          unfold IsSEdgeReorient
          simpa [List.map_cons] using List.Perm.swap
            (a.owner, s(a.u, a.v), a.isSym)
            (p1.owner, s(p1.u, p1.v), p1.isSym) _
        exact hswap.trans (hre.cons_same a)

def walkSTrail {V : Type} [DecidableEq V] (E : List (SEdge V)) (cur : V) :
    V × List (SEdge V) × List (SEdge V) :=
  match h : extractSIncident E cur with
  | none => (cur, [], E)
  | some (e', rest) =>
    have : rest.length < E.length := by
      have hspec := (extractSIncident_some_spec h).2.1
      omega
    let res := walkSTrail rest e'.v
    (res.1, e' :: res.2.1, res.2.2)
termination_by E.length

lemma walkSTrail_nil {V : Type} [DecidableEq V] (cur : V) :
    walkSTrail ([] : List (SEdge V)) cur = (cur, [], []) := by
  rw [walkSTrail]
  split
  · rfl
  · next e' rest h => simp [extractSIncident] at h

lemma walkSTrail_spec_aux {V : Type} [DecidableEq V] :
    ∀ (k : ℕ) (E : List (SEdge V)) (cur : V), E.length ≤ k →
      let res := walkSTrail E cur
      sdeg res.2.2 res.1 = 0 ∧
      IsSEdgeReorient (res.2.1 ++ res.2.2) E ∧
      IsTrail res.2.1 cur res.1 ∧
      (0 < sdeg E cur → res.2.1 ≠ [] ∧ res.2.2.length < E.length) := by
  intro k
  induction k with
  | zero =>
    intro E cur hlen
    have hnil : E = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    rw [walkSTrail_nil]
    refine ⟨by simp, IsSEdgeReorient.refl [], rfl, fun h => by simp at h⟩
  | succ k ih =>
    intro E cur hlen
    dsimp only
    rw [walkSTrail]
    split
    · next h =>
      have h0 : sdeg E cur = 0 := (extractSIncident_none_iff E cur).mp h
      refine ⟨h0, IsSEdgeReorient.refl E, rfl, fun hpos => by omega⟩
    · next e' rest h =>
      obtain ⟨he1, hrlen, hre⟩ := extractSIncident_some_spec h
      have hle : rest.length ≤ k := by omega
      have hih := ih rest e'.v hle
      dsimp only at hih ⊢
      rcases hih with ⟨hdeg0, hre_rec, htr_rec, _⟩
      refine ⟨hdeg0, ?_, ⟨he1, htr_rec⟩, fun _ => ?_⟩
      · have hcons : IsSEdgeReorient
            (e' :: (walkSTrail rest e'.v).2.1 ++ (walkSTrail rest e'.v).2.2) (e' :: rest) := by
          simpa [List.cons_append] using hre_rec.cons_same e'
        exact hcons.trans hre
      · refine ⟨by simp, ?_⟩
        have hl := hre_rec.length_eq
        simp only [List.length_append] at hl
        omega

lemma walkSTrail_closed_of_even {V : Type} [DecidableEq V]
    (E : List (SEdge V)) (r : V) (heven : ∀ w : V, sdeg E w % 2 = 0)
    (hr : 0 < sdeg E r) :
    ∃ (T rem : List (SEdge V)),
      IsSEdgeReorient (T ++ rem) E ∧
      IsTrail T r r ∧
      T ≠ [] ∧
      rem.length < E.length ∧
      (∀ w : V, sdeg rem w % 2 = 0) := by
  have hspec := walkSTrail_spec_aux E.length E r le_rfl
  rcases hwt : walkSTrail E r with ⟨t, T, rem⟩
  rw [hwt] at hspec
  dsimp only at hspec
  rcases hspec with ⟨hdeg0, hre, htr, hpos⟩
  have ⟨hTne, hlt⟩ := hpos hr
  have hts : t = r := by
    by_contra hne
    have hTmod := sdeg_trail_mod_two T r t htr t
    have hne' : r ≠ t := fun h => hne h.symm
    simp only [hne', ↓reduceIte, zero_add] at hTmod
    have hsum : sdeg T t + sdeg rem t = sdeg E t := by
      rw [← sdeg_append, hre.sdeg_eq t]
    have hEt := heven t
    omega
  rw [hts] at htr
  have hrem_even : ∀ w : V, sdeg rem w % 2 = 0 := by
    intro w
    have hTmod := sdeg_trail_mod_two T r r htr w
    have hsum : sdeg T w + sdeg rem w = sdeg E w := by
      rw [← sdeg_append, hre.sdeg_eq w]
    have hEw := heven w
    by_cases hrw : r = w <;> simp [hrw] at hTmod <;> omega
  exact ⟨T, rem, hre, htr, hTne, hlt, hrem_even⟩

def SAdj {V : Type} (E : List (SEdge V)) (a b : V) : Prop :=
  ∃ e ∈ E, (e.u = a ∧ e.v = b) ∨ (e.v = a ∧ e.u = b)

def SReach {V : Type} (E : List (SEdge V)) : V → V → Prop :=
  Relation.ReflTransGen (SAdj E)

def SConnected {V : Type} (E : List (SEdge V)) : Prop :=
  ∀ a b : V, InE E a → InE E b → SReach E a b

lemma sAdj_symm {V : Type} {E : List (SEdge V)} {a b : V} (h : SAdj E a b) : SAdj E b a := by
  rcases h with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨e, he, Or.inr ⟨h2, h1⟩⟩
  · exact ⟨e, he, Or.inl ⟨h2, h1⟩⟩

lemma sReach_symm {V : Type} {E : List (SEdge V)} {a b : V} (h : SReach E a b) : SReach E b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (sAdj_symm hab)) ih

lemma IsSEdgeReorient.sAdj_iff {V : Type} {O E : List (SEdge V)} (h : IsSEdgeReorient O E)
    (a b : V) : SAdj O a b ↔ SAdj E a b := by
  constructor
  · rintro ⟨e, he, hor⟩
    obtain ⟨e', he', _, _, hp⟩ := h.mem_pair he
    refine ⟨e', he', ?_⟩
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
    · exact Or.inl ⟨h2.symm, h1.symm⟩
  · rintro ⟨e, he, hor⟩
    obtain ⟨e', he', _, _, hp⟩ := h.mem_symm he
    refine ⟨e', he', ?_⟩
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
    · exact Or.inl ⟨h2.symm, h1.symm⟩

lemma IsSEdgeReorient.sReach_iff {V : Type} {O E : List (SEdge V)} (h : IsSEdgeReorient O E)
    (a b : V) : SReach O a b ↔ SReach E a b := by
  constructor
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ((h.sAdj_iff _ _).mp hstep)
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih ((h.sAdj_iff _ _).mpr hstep)

lemma IsSEdgeReorient.sConnected {V : Type} [DecidableEq V] {O E : List (SEdge V)}
    (h : IsSEdgeReorient O E) (hc : SConnected E) : SConnected O := by
  intro a b ha hb
  rw [h.inE_iff] at ha hb
  exact (h.sReach_iff a b).mpr (hc a b ha hb)

lemma exists_bridge_vertex_of_sReach {V : Type} (T rem : List (SEdge V)) :
    ∀ {a b : V}, SReach (T ++ rem) a b → InE T a → ¬ InE T b →
      ∃ u : V, InE T u ∧ InE rem u := by
  intro a b hreach
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => intro ha hb; exact False.elim (hb ha)
  | @head x y hxy _ ih =>
    intro hx hb
    rcases hxy with ⟨e, he, hor⟩
    rw [List.mem_append] at he
    rcases he with heT | heRem
    · have hyT : InE T y := by
        rcases hor with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ⟨e, heT, Or.inr rfl⟩
        · exact ⟨e, heT, Or.inl rfl⟩
      exact ih hyT hb
    · refine ⟨x, hx, ?_⟩
      rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ⟨e, heRem, Or.inl h1⟩
      · exact ⟨e, heRem, Or.inr h1⟩

lemma exists_shared_vertex {V : Type} [DecidableEq V] {T rem : List (SEdge V)}
    (hc : SConnected (T ++ rem)) (hT : T ≠ []) (hrem : rem ≠ []) :
    ∃ u : V, InE T u ∧ InE rem u := by
  cases T with
  | nil => exact False.elim (hT rfl)
  | cons eT tT =>
    cases rem with
    | nil => exact False.elim (hrem rfl)
    | cons eR tR =>
      have haT : InE (eT :: tT) eT.u := ⟨eT, List.mem_cons_self, Or.inl rfl⟩
      have hbR : InE (eR :: tR) eR.u := ⟨eR, List.mem_cons_self, Or.inl rfl⟩
      by_cases hbT : InE (eT :: tT) eR.u
      · exact ⟨eR.u, hbT, hbR⟩
      · have haAll : InE ((eT :: tT) ++ (eR :: tR)) eT.u :=
          ⟨eT, List.mem_append_left _ List.mem_cons_self, Or.inl rfl⟩
        have hbAll : InE ((eT :: tT) ++ (eR :: tR)) eR.u :=
          ⟨eR, List.mem_append_right _ List.mem_cons_self, Or.inl rfl⟩
        exact exists_bridge_vertex_of_sReach (eT :: tT) (eR :: tR) (hc _ _ haAll hbAll) haT hbT

lemma splice_rem_aux {V : Type} [DecidableEq V] :
    ∀ (k : ℕ) (E T rem : List (SEdge V)) (r : V),
      rem.length ≤ k →
      IsSEdgeReorient (T ++ rem) E →
      IsTrail T r r →
      T ≠ [] →
      SConnected E →
      (∀ w : V, sdeg rem w % 2 = 0) →
      ∃ T_full : List (SEdge V), IsSEdgeReorient T_full E ∧ IsTrail T_full r r := by
  intro k
  induction k with
  | zero =>
    intro E T rem r hlen hre htr _ _ _
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    rw [List.append_nil] at hre
    exact ⟨T, hre, htr⟩
  | succ k ih =>
    intro E T rem r hlen hre htr hTne hconn hrem_even
    by_cases hrem_nil : rem = []
    · subst hrem_nil
      rw [List.append_nil] at hre
      exact ⟨T, hre, htr⟩
    · have hconn_TR : SConnected (T ++ rem) := hre.sConnected hconn
      obtain ⟨u, huT, huRem⟩ := exists_shared_vertex hconn_TR hTne hrem_nil
      obtain ⟨T1, T2, hTsplit, hT1, hT2⟩ := split_trail_at htr huT
      have hu_pos : 0 < sdeg rem u := (inE_iff_sdeg_pos rem u).mp huRem
      obtain ⟨T', rem', hre', htr', _, hlt_rem, hrem'_even⟩ :=
        walkSTrail_closed_of_even rem u hrem_even hu_pos
      have hlt_k : rem'.length ≤ k := by omega
      let T_new := T1 ++ (T' ++ T2)
      have hT_new_trail : IsTrail T_new r r :=
        isTrail_append hT1 (isTrail_append htr' hT2)
      have hT_new_re : IsSEdgeReorient (T_new ++ rem') E := by
        have hperm1 : List.Perm (T_new ++ rem') (T ++ (T' ++ rem')) := by
          dsimp only [T_new]
          rw [hTsplit, List.perm_iff_count]
          intro a
          simp only [List.count_append]
          omega
        have hre_step : IsSEdgeReorient (T_new ++ rem') (T ++ (T' ++ rem')) := by
          unfold IsSEdgeReorient
          exact List.Perm.map (fun e => (e.owner, s(e.u, e.v), e.isSym)) hperm1
        exact hre_step.trans (((IsSEdgeReorient.refl T).append hre').trans hre)
      have hT_new_ne : T_new ≠ [] := by
        intro hnil
        simp only [T_new, List.append_eq_nil_iff] at hnil
        rw [hTsplit, hnil.1, hnil.2.2] at hTne
        exact hTne rfl
      exact ih E T_new rem' r hlt_k hT_new_re hT_new_trail hT_new_ne hconn hrem'_even

lemma exists_euler_cycle {V : Type} [DecidableEq V] (E : List (SEdge V)) (r : V)
    (hconn : SConnected E) (heven : ∀ w : V, sdeg E w % 2 = 0) (hr : InE E r) :
    ∃ T : List (SEdge V), IsSEdgeReorient T E ∧ IsTrail T r r := by
  have hr_pos : 0 < sdeg E r := (inE_iff_sdeg_pos E r).mp hr
  obtain ⟨T, rem, hre, htr, hTne, _, hrem_even⟩ := walkSTrail_closed_of_even E r heven hr_pos
  exact splice_rem_aux rem.length E T rem r le_rfl hre htr hTne hconn hrem_even

end Hierholzer

section SignedBalance

lemma symCount_mod_two_of_reorient {V : Type} {O E : List (SEdge V)} (h : IsSEdgeReorient O E) :
    symCount O % 2 = symCount E % 2 := by
  rw [h.symCount_eq]

lemma exists_signed_balance_connected {V : Type} [Fintype V] [DecidableEq V]
    (P : V → Prop) (E : List (SEdge V))
    (hconn : SConnected E)
    (hcond : (∃ w : V, InE E w ∧ P w) ∨ (∃ w : V, sdeg E w % 2 = 1) ∨ symCount E % 2 = 0) :
    ∃ C : List (CSEdge V), IsColoredOf C E ∧
      ∀ w : V, (-1 ≤ sbal C w ∧ sbal C w ≤ 1) ∨ (P w ∧ -2 ≤ sbal C w ∧ sbal C w ≤ 2) := by
  by_cases hodd_exists : ∃ s : V, sdeg E s % 2 = 1
  · rcases hodd_exists with ⟨s0, hs0⟩
    let oddList : List V := (Finset.univ.filter (fun w : V => sdeg E w % 2 = 1)).toList
    have hnodup_odd : oddList.Nodup := Finset.nodup_toList _
    have hmem_odd : ∀ w : V, w ∈ oddList ↔ sdeg E w % 2 = 1 := by
      intro w
      simp [oddList]
    have hodd_len_even : oddList.length % 2 = 0 := by
      simpa [oddList, Finset.length_toList] using odd_sdeg_card_even E
    let liftE : SEdge V → SEdge (Option V) := fun e =>
      ⟨some e.owner, some e.u, some e.v, e.isSym⟩
    let mkVirt : V → SEdge (Option V) := fun s =>
      ⟨none, none, some s, false⟩
    let lifted := E.map liftE
    let virt := oddList.map mkVirt
    let E' := lifted ++ virt
    have hsdeg_lifted : ∀ (L : List (SEdge V)) (w : V), sdeg (L.map liftE) (some w) = sdeg L w := by
      intro L w
      induction L with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, sdeg_cons, liftE, Option.some.injEq] at ih ⊢
        rw [ih]
    have hsdeg_lifted_none : ∀ (L : List (SEdge V)), sdeg (L.map liftE) none = 0 := by
      intro L
      induction L with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, sdeg_cons, liftE] at ih ⊢
        simpa using ih
    have hsdeg_virt_some : ∀ (L : List V) (w : V), L.Nodup →
        sdeg (L.map mkVirt) (some w) = if w ∈ L then 1 else 0 := by
      intro L w hnd
      induction L with
      | nil => simp
      | cons a rest ih =>
        simp only [List.nodup_cons] at hnd
        have ih_rest := ih hnd.2
        simp only [List.map_cons, sdeg_cons, List.mem_cons]
        by_cases haw : a = w
        · have ha_not : w ∉ rest := haw ▸ hnd.1
          rw [ih_rest]
          simp [haw, ha_not, mkVirt]
        · have haw' : w ≠ a := fun h => haw h.symm
          rw [ih_rest]
          simp [haw, haw', mkVirt]
    have hsdeg_virt_none : ∀ L : List V, sdeg (L.map mkVirt) none = L.length := by
      intro L
      induction L with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, sdeg_cons, mkVirt, List.length_cons, ih]
        simp
        omega
    have heven' : ∀ ov : Option V, sdeg E' ov % 2 = 0 := by
      intro ov
      cases ov with
      | none =>
        dsimp only [E', lifted, virt]
        rw [sdeg_append, hsdeg_lifted_none E, zero_add, hsdeg_virt_none]
        exact hodd_len_even
      | some w =>
        dsimp only [E', lifted, virt]
        rw [sdeg_append, hsdeg_lifted E w, hsdeg_virt_some oddList w hnodup_odd]
        have hmw := hmem_odd w
        by_cases hmem : w ∈ oddList <;> simp [hmem] at hmw ⊢ <;> omega
    have hs0_in_virt : mkVirt s0 ∈ virt := List.mem_map_of_mem ((hmem_odd s0).mpr hs0)
    have hnone_in : InE E' none :=
      ⟨mkVirt s0, List.mem_append_right _ hs0_in_virt, Or.inl rfl⟩
    have liftReach : ∀ {a b : V}, SReach E a b → SReach E' (some a) (some b) := by
      intro a b hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail _ _ _ hbc ih =>
        refine Relation.ReflTransGen.tail ih ?_
        rcases hbc with ⟨e, he, hor⟩
        refine ⟨liftE e, List.mem_append_left _ (List.mem_map_of_mem he), ?_⟩
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    have hreach_to_none : ∀ ov : Option V, InE E' ov → SReach E' ov none := by
      intro ov hov
      cases ov with
      | none => exact Relation.ReflTransGen.refl
      | some w =>
        have hwE : InE E w := by
          rcases hov with ⟨e', he', hor⟩
          rw [List.mem_append] at he'
          rcases he' with hel | hev
          · rw [List.mem_map] at hel
            rcases hel with ⟨e, he, rfl⟩
            simp only [liftE, Option.some.injEq] at hor
            exact ⟨e, he, hor⟩
          · rw [List.mem_map] at hev
            rcases hev with ⟨s, hs, rfl⟩
            simp only [mkVirt] at hor
            rcases hor with hno | hsw
            · simp at hno
            · have hsw' : s = w := Option.some.inj hsw
              subst hsw'
              exact (inE_iff_sdeg_pos E s).mpr (by have := (hmem_odd s).mp hs; omega)
        have hs0E : InE E s0 := (inE_iff_sdeg_pos E s0).mpr (by omega)
        have hw_opt := liftReach (hconn w s0 hwE hs0E)
        have hs0_none : SAdj E' (some s0) none :=
          ⟨mkVirt s0, List.mem_append_right _ hs0_in_virt, Or.inr ⟨rfl, rfl⟩⟩
        exact Relation.ReflTransGen.tail hw_opt hs0_none
    have hconn' : SConnected E' := by
      intro a b ha hb
      exact Relation.ReflTransGen.trans (hreach_to_none a ha) (sReach_symm (hreach_to_none b hb))
    obtain ⟨T', hre', htr'⟩ := exists_euler_cycle E' none hconn' heven' hnone_in
    let C' := colorTrail T' false
    have hcol' : IsColoredOf C' E' :=
      (isColoredOf_colorTrail T' false).trans hre'
    have hsbal'_zero : ∀ w : V, sbal C' (some w) = 0 := by
      intro w
      have h := sbal_colorTrail T' none none false htr' (some w)
      have hne : (none : Option V) ≠ some w := by simp
      simp only [hne, ↓reduceIte, sub_self] at h
      exact h
    let unliftC : CSEdge (Option V) → Option (CSEdge V) := fun c =>
      match c.owner, c.u, c.v with
      | some own, some u', some v' => some ⟨own, u', v', c.isSym, c.cu⟩
      | _, _, _ => none
    let C : List (CSEdge V) := C'.filterMap unliftC
    let Cvirt : List (CSEdge (Option V)) := C'.filter (fun c => c.owner.isNone)
    have hC_shape : ∀ c ∈ C',
        (∃ e ∈ E, c.owner = some e.owner ∧ c.isSym = e.isSym ∧
          ((c.u = some e.u ∧ c.v = some e.v) ∨ (c.u = some e.v ∧ c.v = some e.u))) ∨
        (c.owner = none ∧ c.isSym = false ∧
          ∃ s ∈ oddList, (c.u = none ∧ c.v = some s) ∨ (c.u = some s ∧ c.v = none)) := by
      intro c hc
      have hmem : c.toSEdge ∈ C'.map CSEdge.toSEdge := List.mem_map_of_mem hc
      obtain ⟨e', he', hown, hsym, hpair⟩ := hcol'.mem_pair hmem
      rw [List.mem_append] at he'
      rcases he' with hel | hev
      · rw [List.mem_map] at hel
        rcases hel with ⟨e, he, rfl⟩
        refine Or.inl ⟨e, he, hown, hsym, ?_⟩
        exact hpair
      · rw [List.mem_map] at hev
        rcases hev with ⟨s, hs, rfl⟩
        exact Or.inr ⟨hown, hsym, s, hs, hpair⟩
    have perm_filterMap : ∀ {α β : Type} (f : α → Option β) {l1 l2 : List α},
        List.Perm l1 l2 → List.Perm (l1.filterMap f) (l2.filterMap f) := by
      intro α β f l1 l2 hp
      induction hp with
      | nil => simp
      | cons x _ ih =>
        simp only [List.filterMap_cons]
        cases hx : f x with
        | none => dsimp only; exact ih
        | some y => dsimp only; exact List.Perm.cons y ih
      | swap x y l =>
        simp only [List.filterMap_cons]
        cases hx : f x <;> cases hy : f y <;> dsimp only
        · exact List.Perm.refl _
        · exact List.Perm.refl _
        · exact List.Perm.refl _
        · exact List.Perm.swap _ _ _
      | trans _ _ ih1 ih2 => exact List.Perm.trans ih1 ih2
    have hfilterMap_map : ∀ {α β γ : Type} (f : β → Option γ) (g : α → β) (l : List α),
        (l.map g).filterMap f = l.filterMap (fun a => f (g a)) := by
      intro α β γ f g l
      induction l with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.filterMap_cons, ih]
    let toKey : SEdge V → V × Sym2 V × Bool := fun e => (e.owner, s(e.u, e.v), e.isSym)
    let toKeyOpt : SEdge (Option V) → Option V × Sym2 (Option V) × Bool :=
      fun e => (e.owner, s(e.u, e.v), e.isSym)
    let unkeyOpt : (Option V × Sym2 (Option V) × Bool) → Option (V × Sym2 V × Bool) := fun p =>
      match p.1 with
      | none => none
      | some own =>
        Sym2.lift ⟨fun x y => match x, y with
          | some a, some b => some (own, s(a, b), p.2.2)
          | _, _ => none,
          fun x y => by
            cases x <;> cases y <;> simp [Sym2.eq_swap]⟩ p.2.1
    have hcol_k : List.Perm (C'.map (fun c => toKeyOpt c.toSEdge)) (E'.map toKeyOpt) := by
      have h := hcol'
      unfold IsColoredOf IsSEdgeReorient at h
      simpa [toKeyOpt, List.map_map, Function.comp_def] using h
    have hIsCol_C : IsColoredOf C E := by
      unfold IsColoredOf IsSEdgeReorient
      have hfm := perm_filterMap unkeyOpt hcol_k
      rw [hfilterMap_map, hfilterMap_map] at hfm
      have hlhs2 : (C'.filterMap unliftC).map (fun c => toKey c.toSEdge) =
          C'.filterMap (fun c => unkeyOpt (toKeyOpt c.toSEdge)) := by
        induction C' with
        | nil => simp
        | cons c rest ih =>
          simp only [List.filterMap_cons]
          rcases c with ⟨own, u', v', isSym, cu⟩
          cases own <;> cases u' <;> cases v' <;>
            simp [unkeyOpt, toKeyOpt, toKey, unliftC, CSEdge.toSEdge] at ih ⊢ <;>
            exact ih
      have hrhs : E'.filterMap (fun e => unkeyOpt (toKeyOpt e)) =
          E.map toKey := by
        dsimp only [E']
        rw [List.filterMap_append]
        have h1 : ∀ L : List (SEdge V),
            (L.map liftE).filterMap (fun e => unkeyOpt (toKeyOpt e)) = L.map toKey := by
          intro L
          induction L with
          | nil => simp
          | cons e rest ih =>
            simp only [List.map_cons, List.filterMap_cons, liftE, toKeyOpt, unkeyOpt, toKey,
              Sym2.lift_mk] at ih ⊢
            rw [ih]
        have h2 : ∀ L : List V,
            (L.map mkVirt).filterMap (fun e => unkeyOpt (toKeyOpt e)) = [] := by
          intro L
          induction L with
          | nil => simp
          | cons s rest ih =>
            simp only [List.map_cons, List.filterMap_cons, mkVirt, toKeyOpt, unkeyOpt]
            exact ih
        rw [h1 E, h2 oddList, List.append_nil]
      dsimp only [C]
      rw [List.map_map]
      change List.Perm ((C'.filterMap unliftC).map (fun c => toKey c.toSEdge)) (E.map toKey)
      rw [hlhs2, ← hrhs]
      exact hfm
    have hc_ok : ∀ c ∈ C',
        c.owner = none ∨ (c.owner.isSome = true ∧ c.u.isSome = true ∧ c.v.isSome = true) := by
      intro c hc
      rcases hC_shape c hc with ⟨e, _, hown, _, hpair⟩ | ⟨hown, _, _⟩
      · right
        rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hown, hu, hv]
      · left; exact hown
    have hsbal_split : ∀ (L : List (CSEdge (Option V))) (w : V),
        (∀ c ∈ L, c.owner = none ∨ (c.owner.isSome = true ∧ c.u.isSome = true ∧ c.v.isSome = true)) →
        sbal L (some w) =
          sbal (L.filterMap unliftC) w + sbal (L.filter (fun c => c.owner.isNone)) (some w) := by
      intro L w hL
      induction L with
      | nil => simp
      | cons c rest ih =>
        have ih_r := ih (fun x hx => hL x (List.mem_cons_of_mem c hx))
        rcases hL c List.mem_cons_self with hnone | ⟨ho, hu, hv⟩
        · simp only [sbal_cons, List.filterMap_cons, List.filter_cons, ih_r]
          have hun : unliftC c = none := by simp [unliftC, hnone]
          have hisn : c.owner.isNone = true := by simp [hnone]
          simp only [hun, hisn, ↓reduceIte, sbal_cons]
          omega
        · obtain ⟨own, hown⟩ := Option.isSome_iff_exists.mp ho
          obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp hu
          obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp hv
          simp only [sbal_cons, List.filterMap_cons, List.filter_cons, ih_r]
          have hun : unliftC c = some ⟨own, u', v', c.isSym, c.cu⟩ := by
            simp [unliftC, hown, hu', hv']
          have hisn : c.owner.isNone = false := by simp [hown]
          simp only [hun, hisn, Bool.false_eq_true, ↓reduceIte, sbal_cons, hu', hv',
            Option.some.injEq, CSEdge.cv]
          omega
    have hperm_virt : IsSEdgeReorient (Cvirt.map CSEdge.toSEdge) virt := by
      unfold IsSEdgeReorient
      have hf := List.Perm.filter (fun p : Option V × Sym2 (Option V) × Bool => p.1.isNone) hcol_k
      have hfl : ∀ L : List (CSEdge (Option V)),
          (L.map (fun c => toKeyOpt c.toSEdge)).filter (fun p => p.1.isNone) =
            ((L.filter (fun c => c.owner.isNone)).map CSEdge.toSEdge).map toKeyOpt := by
        intro L
        induction L with
        | nil => simp
        | cons c rest ih =>
          simp only [List.map_cons, List.filter_cons]
          cases hc : c.owner.isNone
          · simpa [toKeyOpt, CSEdge.toSEdge, hc] using ih
          · simpa [toKeyOpt, CSEdge.toSEdge, hc] using ih
      have hfr : (E'.map toKeyOpt).filter (fun p => p.1.isNone) = virt.map toKeyOpt := by
        dsimp only [E']
        rw [List.map_append, List.filter_append]
        have h1 : ∀ L : List (SEdge V),
            ((L.map liftE).map toKeyOpt).filter (fun p => p.1.isNone) = [] := by
          intro L
          induction L with
          | nil => simp
          | cons e rest ih => simp [liftE, toKeyOpt, ih]
        have h2 : ∀ L : List V,
            ((L.map mkVirt).map toKeyOpt).filter (fun p => p.1.isNone) = (L.map mkVirt).map toKeyOpt := by
          intro L
          induction L with
          | nil => simp
          | cons s rest ih => simp [mkVirt, toKeyOpt, ih]
        rw [h1 E, h2 oddList, List.nil_append]
      rw [hfl C', hfr] at hf
      simpa [Cvirt, toKeyOpt] using hf
    refine ⟨C, hIsCol_C, fun w => Or.inl ?_⟩
    have hsplit := hsbal_split C' w hc_ok
    rw [hsbal'_zero w] at hsplit
    change (0 : ℤ) = sbal C w + sbal Cvirt (some w) at hsplit
    have hcv_le : cdeg Cvirt (some w) ≤ 1 := by
      unfold cdeg
      rw [hperm_virt.sdeg_eq (some w)]
      dsimp only [virt]
      rw [hsdeg_virt_some oddList w hnodup_odd]
      split <;> omega
    have habs := sbal_abs_le_cdeg Cvirt (some w)
    omega
  · have heven : ∀ w : V, sdeg E w % 2 = 0 := by
      intro w
      by_contra hw
      exact hodd_exists ⟨w, by omega⟩
    cases E with
    | nil =>
      refine ⟨[], IsSEdgeReorient.refl [], fun _ => Or.inl (by simp)⟩
    | cons e0 rest =>
      let E' := e0 :: rest
      by_cases hsym : symCount E' % 2 = 0
      · have hr : InE E' e0.u := ⟨e0, List.mem_cons_self, Or.inl rfl⟩
        obtain ⟨T, hre, htr⟩ := exists_euler_cycle E' e0.u hconn heven hr
        let C := colorTrail T false
        refine ⟨C, (isColoredOf_colorTrail T false).trans hre, fun w => Or.inl ?_⟩
        have hbal0 := (sbal_closed_colorTrail htr false w).1 ((symCount_mod_two_of_reorient hre).trans hsym)
        change sbal C w = 0 at hbal0
        omega
      · have hsym1 : symCount E' % 2 = 1 := by omega
        have hr_ex : ∃ w : V, InE E' w ∧ P w := by
          rcases hcond with h | h | h
          · exact h
          · exact False.elim (hodd_exists h)
          · exact False.elim (hsym h)
        rcases hr_ex with ⟨r, hr, hPr⟩
        obtain ⟨T, hre, htr⟩ := exists_euler_cycle E' r hconn heven hr
        let C := colorTrail T false
        refine ⟨C, (isColoredOf_colorTrail T false).trans hre, fun w => ?_⟩
        have hbal1 := (sbal_closed_colorTrail htr false w).2 ((symCount_mod_two_of_reorient hre).trans hsym1)
        change sbal C w = (if r = w then 2 * boolSign false else 0) at hbal1
        by_cases hrw : r = w
        · subst hrw
          right
          refine ⟨hPr, ?_⟩
          simp only [↓reduceIte, boolSign] at hbal1
          omega
        · left
          simp only [hrw, ↓reduceIte] at hbal1
          omega

noncomputable def compOf {V : Type} (E : List (SEdge V)) (u : V) : List (SEdge V) :=
  E.filter (fun e => @decide (SReach E u e.u) (Classical.propDecidable _))

def NoBadCompList {V : Type} (P : V → Prop) (E : List (SEdge V)) : Prop :=
  ∀ u : V, InE E u → (∃ w : V, InE (compOf E u) w ∧ P w) ∨ symCount (compOf E u) % 2 = 0

lemma perm_of_filter {α : Type} (p : α → Bool) (L : List α) :
    List.Perm (L.filter p ++ L.filter (fun a => !p a)) L := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      exact List.Perm.trans List.perm_middle (List.Perm.cons _ ih)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact List.Perm.cons _ ih

lemma filter_filter_eq_filter {α : Type} (p q r : α → Bool) (L : List α)
    (h1 : ∀ a ∈ L, p a = false → r a = false)
    (h2 : ∀ a ∈ L, p a = true → q a = r a) :
    (L.filter p).filter q = L.filter r := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    have ih_r := ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))
                    (fun x hx => h2 x (List.mem_cons_of_mem a hx))
    cases hpa : p a
    · simp [ih_r, h1 a List.mem_cons_self hpa]
    · have hqr := h2 a List.mem_cons_self hpa
      cases hqa : q a <;> cases hra : r a <;> simp_all

lemma exists_signed_balance_aux {V : Type} [Fintype V] [DecidableEq V] (P : V → Prop) :
    ∀ (k : ℕ) (E : List (SEdge V)), E.length ≤ k →
      NoBadCompList P E →
      ∃ C : List (CSEdge V), IsColoredOf C E ∧
        ∀ w : V, (-1 ≤ sbal C w ∧ sbal C w ≤ 1) ∨ (P w ∧ -2 ≤ sbal C w ∧ sbal C w ≤ 2) := by
  intro k
  induction k with
  | zero =>
    intro E hlen _
    have hnil : E = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    exact ⟨[], IsSEdgeReorient.refl [], fun _ => Or.inl (by simp)⟩
  | succ k ih =>
    intro E hlen hnb
    by_cases hE_nil : E = []
    · subst hE_nil
      exact ⟨[], IsSEdgeReorient.refl [], fun _ => Or.inl (by simp)⟩
    · obtain ⟨e0, he0_mem⟩ : ∃ e, e ∈ E := List.exists_mem_of_ne_nil E hE_nil
      let p1 : SEdge V → Bool := fun e => @decide (SReach E e0.u e.u) (Classical.propDecidable _)
      let E1 := E.filter p1
      let E2 := E.filter (fun e => !p1 e)
      have hperm : List.Perm (E1 ++ E2) E := perm_of_filter p1 E
      have he0_E1 : e0 ∈ E1 := by
        simp only [E1, List.mem_filter, p1, decide_eq_true_eq]
        exact ⟨he0_mem, Relation.ReflTransGen.refl⟩
      have hE2_lt : E2.length ≤ k := by
        have hsum : E1.length + E2.length = E.length := by
          simpa [List.length_append] using hperm.length_eq
        have h1_pos : 0 < E1.length := List.length_pos_of_mem he0_E1
        omega
      have hdisj_reach : ∀ {e : SEdge V} {w : V}, e ∈ E → (e.u = w ∨ e.v = w) →
          (SReach E e0.u e.u ↔ SReach E e0.u w) := by
        intro e w he hor
        rcases hor with hu | hv
        · rw [hu]
        · constructor
          · intro h; rw [← hv]; exact Relation.ReflTransGen.tail h ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
          · intro h; rw [← hv] at h; exact Relation.ReflTransGen.tail h ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
      have hE1_char : ∀ {e : SEdge V}, e ∈ E1 ↔ e ∈ E ∧ SReach E e0.u e.u := by
        intro e
        simp [E1, p1]
      have hE2_char : ∀ {e : SEdge V}, e ∈ E2 ↔ e ∈ E ∧ ¬ SReach E e0.u e.u := by
        intro e
        simp [E2, p1]
      have hdisj_vert : ∀ w : V, InE E1 w → InE E2 w → False := by
        rintro w ⟨e1, he1, hor1⟩ ⟨e2, he2, hor2⟩
        rw [hE1_char] at he1
        rw [hE2_char] at he2
        have hr1 := (hdisj_reach he1.1 hor1).mp he1.2
        have hr2 := (hdisj_reach he2.1 hor2).mpr hr1
        exact he2.2 hr2
      have hreach_stay_E1 : ∀ {a b : V}, SReach E a b → SReach E e0.u a → SReach E1 a b := by
        intro a b hr ha
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | @head x y hxy _ ihstep =>
          rcases hxy with ⟨e, he, hor⟩
          have hx_e : SReach E e0.u e.u := by
            rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact ha
            · exact (hdisj_reach he (Or.inr rfl)).mpr ha
          have hy : SReach E e0.u y :=
            Relation.ReflTransGen.tail ha ⟨e, he, hor⟩
          have he1 : e ∈ E1 := hE1_char.mpr ⟨he, hx_e⟩
          exact Relation.ReflTransGen.head ⟨e, he1, hor⟩ (ihstep hy)
      have hconn1 : SConnected E1 := by
        intro a b ⟨ea, hea, hora⟩ ⟨eb, heb, horb⟩
        rw [hE1_char] at hea heb
        have ha : SReach E e0.u a := (hdisj_reach hea.1 hora).mp hea.2
        have hb : SReach E e0.u b := (hdisj_reach heb.1 horb).mp heb.2
        exact Relation.ReflTransGen.trans (sReach_symm (hreach_stay_E1 ha Relation.ReflTransGen.refl))
          (hreach_stay_E1 hb Relation.ReflTransGen.refl)
      have hE1_eq_comp : E1 = compOf E e0.u := by
        unfold compOf
        ext
        simp [E1, p1]
      have hcond1 : (∃ w : V, InE E1 w ∧ P w) ∨ (∃ w : V, sdeg E1 w % 2 = 1) ∨ symCount E1 % 2 = 0 := by
        have he0_in : InE E e0.u := ⟨e0, he0_mem, Or.inl rfl⟩
        rcases hnb e0.u he0_in with ⟨w, hw, hPw⟩ | hsym
        · left; refine ⟨w, ?_, hPw⟩; rw [hE1_eq_comp]; exact hw
        · right; right; rw [hE1_eq_comp]; exact hsym
      obtain ⟨C1, hcol1, hbal1⟩ := exists_signed_balance_connected P E1 hconn1 hcond1
      have hreach_stay_E2 : ∀ {a b : V}, SReach E2 a b → SReach E a b := by
        intro a b hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | @tail _ _ _ hstep ihs =>
          rcases hstep with ⟨e, he, hor⟩
          exact Relation.ReflTransGen.tail ihs ⟨e, (hE2_char.mp he).1, hor⟩
      have hreach_back_E2 : ∀ {a b : V}, SReach E a b → ¬ SReach E e0.u a → SReach E2 a b := by
        intro a b hr ha
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | @head x y hxy _ ihstep =>
          rcases hxy with ⟨e, he, hor⟩
          have hx_not : ¬ SReach E e0.u e.u := by
            intro hr_eu
            rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact ha hr_eu
            · exact ha ((hdisj_reach he (Or.inr rfl)).mp hr_eu)
          have hy_not : ¬ SReach E e0.u y := by
            intro hy
            exact ha (Relation.ReflTransGen.tail hy (sAdj_symm ⟨e, he, hor⟩))
          exact Relation.ReflTransGen.head ⟨e, hE2_char.mpr ⟨he, hx_not⟩, hor⟩ (ihstep hy_not)
      have hnb2 : NoBadCompList P E2 := by
        intro u hu
        have hu_E : InE E u := by
          rcases hu with ⟨e, he, hor⟩
          exact ⟨e, (hE2_char.mp he).1, hor⟩
        have hu_not : ¬ SReach E e0.u u := by
          rcases hu with ⟨e, he, hor⟩
          intro hr
          exact (hE2_char.mp he).2 ((hdisj_reach (hE2_char.mp he).1 hor).mpr hr)
        have hcomp_eq : compOf E2 u = compOf E u := by
          unfold compOf
          dsimp only [E2]
          refine filter_filter_eq_filter (fun e => !p1 e)
            (fun e => @decide (SReach E2 u e.u) (Classical.propDecidable _))
            (fun e => @decide (SReach E u e.u) (Classical.propDecidable _)) E ?_ ?_
          · intro a ha hpa
            have hp1_t : SReach E e0.u a.u := by simpa [p1] using hpa
            have hnot : ¬ SReach E u a.u := fun hru =>
              hu_not (Relation.ReflTransGen.trans hp1_t (sReach_symm hru))
            simp [hnot]
          · intro a ha hpa
            by_cases hru : SReach E u a.u
            · have hru2 : SReach E2 u a.u := hreach_back_E2 hru hu_not
              simp [hru, hru2]
            · have hnru2 : ¬ SReach E2 u a.u := fun h => hru (hreach_stay_E2 h)
              simp [hru, hnru2]
        rw [hcomp_eq]
        exact hnb u hu_E
      obtain ⟨C2, hcol2, hbal2⟩ := ih E2 hE2_lt hnb2
      refine ⟨C1 ++ C2, ?_, ?_⟩
      · have hre_perm : IsSEdgeReorient (E1 ++ E2) E := List.Perm.map _ hperm
        unfold IsColoredOf
        rw [List.map_append]
        exact (hcol1.append hcol2).trans hre_perm
      · intro w
        rw [sbal_append]
        have hs1_0 : ¬ InE E1 w → sbal C1 w = 0 := by
          intro hnin
          have hc0 : cdeg C1 w = 0 := by
            unfold cdeg
            rw [hcol1.sdeg_eq w]
            by_contra hpos
            exact hnin ((inE_iff_sdeg_pos E1 w).mpr (by omega))
          have ha := sbal_abs_le_cdeg C1 w
          omega
        have hs2_0 : ¬ InE E2 w → sbal C2 w = 0 := by
          intro hnin
          have hc0 : cdeg C2 w = 0 := by
            unfold cdeg
            rw [hcol2.sdeg_eq w]
            by_contra hpos
            exact hnin ((inE_iff_sdeg_pos E2 w).mpr (by omega))
          have ha := sbal_abs_le_cdeg C2 w
          omega
        by_cases hw1 : InE E1 w
        · have hnw2 : ¬ InE E2 w := fun hw2 => hdisj_vert w hw1 hw2
          rw [hs2_0 hnw2, add_zero]
          exact hbal1 w
        · rw [hs1_0 hw1, zero_add]
          exact hbal2 w

theorem exists_signed_balance {V : Type} [Fintype V] [DecidableEq V]
    (P : V → Prop) (E : List (SEdge V)) (hnb : NoBadCompList P E) :
    ∃ C : List (CSEdge V), IsColoredOf C E ∧
      ∀ w : V, (-1 ≤ sbal C w ∧ sbal C w ≤ 1) ∨ (P w ∧ -2 ≤ sbal C w ∧ sbal C w ≤ 2) :=
  exists_signed_balance_aux P E.length E le_rfl hnb

end SignedBalance

section GraphBridge

def leToSEdge {V : Type} [DecidableEq V] (e : LEdge V) : SEdge V :=
  ⟨e.1, e.2.1, e.2.2, decide (e.2.1 = e.1 ∨ e.2.2 = e.1)⟩

noncomputable def mkSLList {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) : List (SEdge V) :=
  (mkLList G rank).map leToSEdge

def NoBadComp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) : Prop :=
  NoBadCompList (fun w => G.degree w < 4) (mkSLList G rank)

lemma sdeg_map_leToSEdge {V : Type} [DecidableEq V] (L : List (LEdge V)) (w : V) :
    sdeg (L.map leToSEdge) w = degL L w := by
  induction L with
  | nil => simp
  | cons e rest ih => simp [leToSEdge, sdeg_cons, degL_cons, ih]

lemma map_owner_mkSLList {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) :
    (mkSLList G rank).map SEdge.owner = (mkLList G rank).map Prod.fst := by
  unfold mkSLList
  rw [List.map_map]
  rfl

lemma mkSLList_no_self {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2) :
    ∀ e ∈ mkSLList G rank, e.u ≠ e.v := by
  intro e he
  unfold mkSLList at he
  rw [List.mem_map] at he
  rcases he with ⟨le, hle, rfl⟩
  exact mkLList_no_self G rank hback le hle

lemma cdeg_of_colored_mkSLList {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    {C : List (CSEdge V)} (hcol : IsColoredOf C (mkSLList G rank)) (w : V) :
    cdeg C w = degL (mkLList G rank) w := by
  unfold cdeg
  rw [hcol.sdeg_eq w]
  exact sdeg_map_leToSEdge (mkLList G rank) w

lemma find_cowner_eq_some {V : Type} [DecidableEq V] :
    ∀ (C : List (CSEdge V)) (c : CSEdge V),
      (C.map CSEdge.owner).Nodup → c ∈ C →
      C.find? (fun p => decide (p.owner = c.owner)) = some c := by
  intro C c hnd hc
  induction C with
  | nil => simp at hc
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    by_cases hp : p.owner = c.owner
    · simp only [hp, decide_true]
      rcases List.mem_cons.mp hc with rfl | hmem
      · rfl
      · exfalso
        have hf : c.owner ∈ rest.map CSEdge.owner := List.mem_map_of_mem hmem
        rw [← hp] at hf
        exact hnd.1 hf
    · simp only [hp, decide_false]
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact False.elim (hp rfl)
      · exact ih hnd.2 hmem

lemma cedge_spec_of_backNbr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    {C : List (CSEdge V)} (hcol : IsColoredOf C (mkSLList G rank))
    {x y : V} (hy : y ∈ backNbrs G rank x) :
    ∃ c ∈ C, c.owner = x ∧ c.u ≠ c.v ∧
      ((c.u = x ∧ backNbrs G rank x = {c.v} ∧ c.isSym = true) ∨
       (c.v = x ∧ backNbrs G rank x = {c.u} ∧ c.isSym = true) ∨
       (backNbrs G rank x = {c.u, c.v} ∧ c.isSym = false)) := by
  have h1 : 1 ≤ (backNbrs G rank x).card := Finset.card_pos.mpr ⟨y, hy⟩
  have h2 : (backNbrs G rank x).card ≤ 2 := hback x
  obtain ⟨le, hle⟩ := edgeItem_nonempty_of_pos G rank x h1 h2
  have hsp := edgeItem_spec G rank x h2
  have hle_in : le ∈ edgeItem G rank x := by rw [hle]; exact List.mem_cons_self
  have hle_fst : le.1 = x := (hsp.2.1 le hle_in).1
  have hle_ne : le.2.1 ≠ le.2.2 := (hsp.2.1 le hle_in).2
  have hle_prod : le = (x, le.2.1, le.2.2) := by ext <;> [exact hle_fst; rfl; rfl]
  have horig := hsp.2.2 le.2.1 le.2.2 (hle_prod ▸ hle_in)
  have hle_mk : le ∈ mkLList G rank := by
    rw [mkLList, List.mem_flatMap]
    exact ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), hle_in⟩
  have hse_mk : leToSEdge le ∈ mkSLList G rank := List.mem_map_of_mem hle_mk
  obtain ⟨se, hse_C, hown, hsym, hpair⟩ := hcol.mem_symm hse_mk
  rw [List.mem_map] at hse_C
  rcases hse_C with ⟨c, hc, rfl⟩
  simp only [CSEdge.toSEdge] at hown hsym hpair
  have hcu_eq : c.owner = x := by
    rw [← hown]; simp [leToSEdge, hle_fst]
  have hc_ne : c.u ≠ c.v := by
    rcases hpair with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · rw [← p1, ← p2]; simp [leToSEdge]; exact hle_ne
    · rw [← p1, ← p2]; simp [leToSEdge]; exact hle_ne.symm
  refine ⟨c, hc, hcu_eq, hc_ne, ?_⟩
  rcases horig with ⟨ha1, hset⟩ | ⟨_, hset⟩
  · have hsym_t : c.isSym = true := by
      rw [← hsym]; simp [leToSEdge, hle_fst, ha1]
    rcases hpair with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · exact Or.inl ⟨by rw [← p1]; simp [leToSEdge, ha1], by rw [← p2]; simp [leToSEdge, hset], hsym_t⟩
    · exact Or.inr (Or.inl ⟨by rw [← p1]; simp [leToSEdge, ha1], by rw [← p2]; simp [leToSEdge, hset], hsym_t⟩)
  · have hm1 : le.2.1 ∈ backNbrs G rank x := by rw [hset]; simp
    have hm2 : le.2.2 ∈ backNbrs G rank x := by rw [hset]; simp
    have hr1 : rank le.2.1 < rank x := ((mem_backNbrs G rank x le.2.1).mp hm1).2
    have hr2 : rank le.2.2 < rank x := ((mem_backNbrs G rank x le.2.2).mp hm2).2
    have hne1 : le.2.1 ≠ x := fun h => by rw [h] at hr1; omega
    have hne2 : le.2.2 ≠ x := fun h => by rw [h] at hr2; omega
    have hsym_f : c.isSym = false := by
      rw [← hsym]; simp [leToSEdge, hle_fst, hne1, hne2]
    rcases hpair with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · exact Or.inr (Or.inr ⟨by rw [← p1, ← p2]; simp [leToSEdge, hset], hsym_f⟩)
    · exact Or.inr (Or.inr ⟨by rw [← p1, ← p2]; simp [leToSEdge, hset, Finset.pair_comm], hsym_f⟩)

def dirSColor {V : Type} [DecidableEq V] (C : List (CSEdge V)) (x y : V) : Fin 2 :=
  match C.find? (fun p => decide (p.owner = x)) with
  | some c => boolToFin2 (if c.u = y then c.cu else c.cv)
  | none => 0

def sColor {V : Type} [DecidableEq V] (C : List (CSEdge V)) (rank : V → ℕ) : Sym2 V → Fin 2 :=
  Sym2.lift ⟨fun u v =>
    if rank v < rank u then dirSColor C u v
    else if rank u < rank v then dirSColor C v u
    else 0,
    fun u v => by
      by_cases h1 : rank v < rank u <;> by_cases h2 : rank u < rank v
      · omega
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]⟩

lemma sColor_lt {V : Type} [DecidableEq V] (C : List (CSEdge V)) (rank : V → ℕ)
    {x y : V} (hlt : rank y < rank x) :
    sColor C rank s(x, y) = dirSColor C x y := by
  simp [sColor, hlt]

lemma sColor_opp_of_backNbrs_pair {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    {C : List (CSEdge V)} (hcol : IsColoredOf C (mkSLList G rank))
    (hndC : (C.map CSEdge.owner).Nodup)
    {x y1 y2 : V} (hne : y1 ≠ y2) (hy1 : y1 ∈ backNbrs G rank x) (hy2 : y2 ∈ backNbrs G rank x) :
    sColor C rank s(x, y1) ≠ sColor C rank s(x, y2) := by
  obtain ⟨c, hcC, hown, hcne, hbr⟩ := cedge_spec_of_backNbr G rank hback hcol hy1
  have hcard2 : 2 ≤ (backNbrs G rank x).card := by
    have hsub : ({y1, y2} : Finset V) ⊆ backNbrs G rank x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcl := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcl
    exact hcl
  have hpair_set : backNbrs G rank x = {c.u, c.v} ∧ c.isSym = false := by
    rcases hbr with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ | ⟨hs, hf⟩
    · exfalso; rw [hs] at hcard2; simp at hcard2
    · exfalso; rw [hs] at hcard2; simp at hcard2
    · exact ⟨hs, hf⟩
  have hm1 : y1 = c.u ∨ y1 = c.v := by
    have : y1 ∈ ({c.u, c.v} : Finset V) := hpair_set.1 ▸ hy1
    simpa using this
  have hm2 : y2 = c.u ∨ y2 = c.v := by
    have : y2 ∈ ({c.u, c.v} : Finset V) := hpair_set.1 ▸ hy2
    simpa using this
  have hlt1 : rank y1 < rank x := ((mem_backNbrs G rank x y1).mp hy1).2
  have hlt2 : rank y2 < rank x := ((mem_backNbrs G rank x y2).mp hy2).2
  rw [sColor_lt C rank hlt1, sColor_lt C rank hlt2]
  have hc_find : C.find? (fun p => decide (p.owner = x)) = some c := by
    rw [← hown]
    exact find_cowner_eq_some C c hndC hcC
  unfold dirSColor
  rw [hc_find]
  dsimp only
  have hcv : c.cv = !c.cu := by simp [CSEdge.cv, hpair_set.2]
  rw [hcv]
  rcases hm1 with h1a | h1b <;> rcases hm2 with h2a | h2b
  · exact False.elim (hne (h1a.trans h2a.symm))
  · have hu : c.u = y1 := h1a.symm
    have hnu : c.u ≠ y2 := by rw [hu]; exact hne
    rw [if_pos hu, if_neg hnu]
    cases c.cu <;> decide
  · have hu : c.u = y2 := h2a.symm
    have hnu : c.u ≠ y1 := by rw [hu]; exact hne.symm
    rw [if_pos hu, if_neg hnu]
    cases c.cu <;> decide
  · exact False.elim (hne (h1b.trans h2b.symm))

lemma sColor_isAcyclic {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hinj : Function.Injective rank) (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    {C : List (CSEdge V)} (hcol : IsColoredOf C (mkSLList G rank))
    (hndC : (C.map CSEdge.owner).Nodup) (i : Fin 2) :
    (colorClassV G (sColor C rank) i).IsAcyclic := by
  classical
  refine isAcyclic_of_back_deg_le_one _ rank hinj fun x => ?_
  by_contra hgt
  obtain ⟨y1, hy1, y2, hy2, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (backNbrs (colorClassV G (sColor C rank) i) rank x).card)
  rw [mem_backNbrs, colorClassV_adj] at hy1 hy2
  have hb1 : y1 ∈ backNbrs G rank x := (mem_backNbrs G rank x y1).mpr ⟨hy1.1.1, hy1.2⟩
  have hb2 : y2 ∈ backNbrs G rank x := (mem_backNbrs G rank x y2).mpr ⟨hy2.1.1, hy2.2⟩
  have hopp := sColor_opp_of_backNbrs_pair G rank hback hcol hndC hne hb1 hb2
  exact hopp (hy1.1.2.trans hy2.1.2.symm)

def cntCol {V : Type} [DecidableEq V] (C : List (CSEdge V)) (w : V) (want : Bool) : ℕ :=
  (C.filter (fun c => decide ((c.u = w ∧ c.cu = want) ∨ (c.v = w ∧ c.cv = want)))).length

lemma cntCol_sbal_cdeg {V : Type} [DecidableEq V] :
    ∀ (C : List (CSEdge V)) (w : V), (∀ c ∈ C, c.u ≠ c.v) →
      cdeg C w = cntCol C w true + cntCol C w false ∧
      sbal C w = (cntCol C w true : ℤ) - (cntCol C w false : ℤ)
  | [], _, _ => by simp [cdeg, cntCol]
  | c :: rest, w, hne => by
    have hne_c : c.u ≠ c.v := hne c List.mem_cons_self
    obtain ⟨ihd, ihb⟩ := cntCol_sbal_cdeg rest w (fun p hp => hne p (List.mem_cons_of_mem c hp))
    simp only [cdeg, List.map_cons, sdeg_cons, CSEdge.toSEdge, sbal_cons, cntCol, List.filter_cons] at ihd ihb ⊢
    by_cases h1 : c.u = w
    · have h2 : c.v ≠ w := fun h => hne_c (h1.trans h.symm)
      cases hcu : c.cu
      · simp only [h1, h2, boolSign, Bool.false_eq_true, false_and, or_false, true_and,
          decide_true, decide_false, ↓reduceIte, List.length_cons]
        omega
      · simp only [h1, h2, boolSign, Bool.true_eq_false, Bool.false_eq_true, false_and, or_false, true_and,
          decide_true, decide_false, ↓reduceIte, List.length_cons]
        omega
    · by_cases h2 : c.v = w
      · cases hcv : c.cv
        · simp only [h1, h2, boolSign, Bool.false_eq_true, false_and, false_or, true_and,
            decide_true, decide_false, ↓reduceIte, List.length_cons]
          omega
        · simp only [h1, h2, boolSign, Bool.true_eq_false, Bool.false_eq_true, false_and, false_or, true_and,
            decide_true, decide_false, ↓reduceIte, List.length_cons]
          omega
      · simp only [h1, h2, false_and, or_self, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega

lemma sColor_degree_le_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hinj : Function.Injective rank) (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    (hΔ : ∀ v : V, G.degree v ≤ 4)
    {C : List (CSEdge V)} (hcol : IsColoredOf C (mkSLList G rank))
    (hbal : ∀ w : V, (-1 ≤ sbal C w ∧ sbal C w ≤ 1) ∨ (G.degree w < 4 ∧ -2 ≤ sbal C w ∧ sbal C w ≤ 2))
    (i : Fin 2) (w : V) :
    (colorClassV G (sColor C rank) i).degree w ≤ 2 := by
  let c := sColor C rank
  have hndSL : ((mkSLList G rank).map SEdge.owner).Nodup := by
    rw [map_owner_mkSLList]
    exact mkLList_nodup_fst G rank hback
  have hndC_own : (C.map CSEdge.owner).Nodup :=
    IsColoredOf.nodup_owner hcol hndSL
  have hndC : C.Nodup := List.Nodup.of_map CSEdge.owner hndC_own
  have hneC : ∀ ce ∈ C, ce.u ≠ ce.v := by
    have hno := hcol.no_self (mkSLList_no_self G rank hback)
    intro ce hce
    exact hno ce.toSEdge (List.mem_map_of_mem hce)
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
        have hr_ne : rank z ≠ rank w := fun h => hadj.ne' (hinj h)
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
  let want : Bool := decide (i = 1)
  let C_want : Finset (CSEdge V) :=
    (C.filter (fun ce => decide ((ce.u = w ∧ ce.cu = want) ∨ (ce.v = w ∧ ce.cv = want)))).toFinset
  have hCwant_card : C_want.card = cntCol C w want :=
    list_toFinset_card_of_nodup (hndC.filter _)
  have hcdeg_bound : cdeg C w ≤ if (backNbrs G rank w).card = 2 then G.degree w - 2 else G.degree w := by
    rw [cdeg_of_colored_mkSLList G rank hcol w]
    exact degL_mkLList_le G rank hinj hback w
  obtain ⟨hcnt_sum, hcnt_bal⟩ := cntCol_sbal_cdeg C w hneC
  have hCwant_bound : C_want.card ≤ if (backNbrs G rank w).card = 2 then 1 else 2 := by
    rw [hCwant_card]
    have hdw := hΔ w
    have hbw := hbal w
    dsimp only [want]
    by_cases hcard2 : (backNbrs G rank w).card = 2 <;>
      cases hi : decide (i = 1) <;>
      simp only [hcard2, ↓reduceIte] at hcdeg_bound ⊢ <;>
      rcases hbw with ⟨hb1, hb2⟩ | ⟨hdeg4, hb1, hb2⟩ <;> omega
  have boolToFin2_eq : ∀ (b : Bool) (j : Fin 2), boolToFin2 b = j ↔ b = decide (j = 1) := by
    intro b j
    cases b <;> fin_cases j <;> decide
  have hactive_le : ∀ (active : Finset V),
      (∀ z ∈ active, z ∈ S ∧ (rank w < rank z ∨ (backNbrs G rank w).card ≤ 1)) →
      active.card ≤ C_want.card := by
    intro active hact
    have hz_mem_C : ∀ z ∈ active, ∃ ce : CSEdge V,
        ce ∈ C_want ∧ (rank w < rank z → ce.owner = z) ∧ (rank z < rank w → ce.owner = w) := by
      intro z hz
      obtain ⟨hzS, hside_rank⟩ := hact z hz
      obtain ⟨hadj, hcol_i⟩ := hS_mem.mp hzS
      have hr_ne : rank z ≠ rank w := fun h => hadj.ne' (hinj h)
      rcases Nat.lt_or_gt_of_ne hr_ne with hzw_lt | hwz_lt
      · have hback1 : (backNbrs G rank w).card ≤ 1 := by
          rcases hside_rank with hgt | hle
          · exfalso; omega
          · exact hle
        have hbw : z ∈ backNbrs G rank w := (mem_backNbrs G rank w z).mpr ⟨hadj, hzw_lt⟩
        obtain ⟨ce, hceC, hown, hne_ce, hbr⟩ := cedge_spec_of_backNbr G rank hback hcol hbw
        have hsym_and_pair : ce.isSym = true ∧ ((ce.u = w ∧ ce.v = z) ∨ (ce.v = w ∧ ce.u = z)) := by
          rcases hbr with ⟨hu, hset, hsym⟩ | ⟨hv, hset, hsym⟩ | ⟨hset, _⟩
          · have hmz : z ∈ ({ce.v} : Finset V) := hset ▸ hbw
            simp only [Finset.mem_singleton] at hmz
            exact ⟨hsym, Or.inl ⟨hu, hmz.symm⟩⟩
          · have hmz : z ∈ ({ce.u} : Finset V) := hset ▸ hbw
            simp only [Finset.mem_singleton] at hmz
            exact ⟨hsym, Or.inr ⟨hv, hmz.symm⟩⟩
          · exfalso
            have hc2 : ({ce.u, ce.v} : Finset V).card = 2 := Finset.card_pair hne_ce
            rw [← hset] at hc2
            omega
        have hc_eq : dirSColor C w z = i := by
          simpa [c, sColor_lt C rank hzw_lt] using hcol_i
        have hc_find : C.find? (fun p => decide (p.owner = w)) = some ce := by
          rw [← hown]
          exact find_cowner_eq_some C ce hndC_own hceC
        unfold dirSColor at hc_eq
        rw [hc_find] at hc_eq
        dsimp only at hc_eq
        rw [boolToFin2_eq] at hc_eq
        have hcv_eq : ce.cv = ce.cu := by simp [CSEdge.cv, hsym_and_pair.1]
        have hcu_want : ce.cu = want := by
          rcases hsym_and_pair.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · have hne_uz : ce.u ≠ z := fun h => hne_ce (h.trans hv.symm)
            simp only [hne_uz, ↓reduceIte, hcv_eq] at hc_eq
            exact hc_eq
          · simp only [hu, ↓reduceIte] at hc_eq
            exact hc_eq
        have hmatch : (ce.u = w ∧ ce.cu = want) ∨ (ce.v = w ∧ ce.cv = want) := by
          rcases hsym_and_pair.2 with ⟨hu, _⟩ | ⟨hv, _⟩
          · exact Or.inl ⟨hu, hcu_want⟩
          · exact Or.inr ⟨hv, hcv_eq ▸ hcu_want⟩
        refine ⟨ce, ?_, fun hgt => False.elim (by omega), fun _ => hown⟩
        simp only [C_want, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hceC, hmatch⟩
      · have hbz : w ∈ backNbrs G rank z := (mem_backNbrs G rank z w).mpr ⟨hadj.symm, hwz_lt⟩
        obtain ⟨ce, hceC, hown, hne_ce, hbr⟩ := cedge_spec_of_backNbr G rank hback hcol hbz
        have hwb : ce.u = w ∨ ce.v = w := by
          rcases hbr with ⟨_, hset, _⟩ | ⟨_, hset, _⟩ | ⟨hset, _⟩
          · have hmw : w ∈ ({ce.v} : Finset V) := hset ▸ hbz
            simp only [Finset.mem_singleton] at hmw
            exact Or.inr hmw.symm
          · have hmw : w ∈ ({ce.u} : Finset V) := hset ▸ hbz
            simp only [Finset.mem_singleton] at hmw
            exact Or.inl hmw.symm
          · have hmw : w ∈ ({ce.u, ce.v} : Finset V) := hset ▸ hbz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmw
            exact hmw.imp Eq.symm Eq.symm
        have hc_eq : dirSColor C z w = i := by
          have hs : sColor C rank s(z, w) = i := by simpa [c, Sym2.eq_swap] using hcol_i
          simpa [sColor_lt C rank hwz_lt] using hs
        have hc_find : C.find? (fun p => decide (p.owner = z)) = some ce := by
          rw [← hown]
          exact find_cowner_eq_some C ce hndC_own hceC
        unfold dirSColor at hc_eq
        rw [hc_find] at hc_eq
        dsimp only at hc_eq
        rw [boolToFin2_eq] at hc_eq
        have hmatch : (ce.u = w ∧ ce.cu = want) ∨ (ce.v = w ∧ ce.cv = want) := by
          rcases hwb with hu | hv
          · simp only [hu, ↓reduceIte] at hc_eq
            exact Or.inl ⟨hu, hc_eq⟩
          · have hne_uw : ce.u ≠ w := fun h => hne_ce (h.trans hv.symm)
            simp only [hne_uw, ↓reduceIte] at hc_eq
            exact Or.inr ⟨hv, hc_eq⟩
        refine ⟨ce, ?_, fun _ => hown, fun hlt => False.elim (by omega)⟩
        simp only [C_want, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨hceC, hmatch⟩
    let phi : V → CSEdge V := fun z =>
      if hz : z ∈ active then Classical.choose (hz_mem_C z hz) else ⟨w, w, w, false, false⟩
    refine Finset.card_le_card_of_injOn phi ?_ ?_
    · intro z hz
      rw [Finset.mem_coe] at hz ⊢
      simp only [phi, hz, ↓reduceDIte]
      exact (Classical.choose_spec (hz_mem_C z hz)).1
    · intro z1 hz1 z2 hz2 hEq
      rw [Finset.mem_coe] at hz1 hz2
      have hsp1 := Classical.choose_spec (hz_mem_C z1 hz1)
      have hsp2 := Classical.choose_spec (hz_mem_C z2 hz2)
      simp only [phi, hz1, hz2, ↓reduceDIte] at hEq
      have hfst : (Classical.choose (hz_mem_C z1 hz1)).owner =
          (Classical.choose (hz_mem_C z2 hz2)).owner := congrArg CSEdge.owner hEq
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
      obtain ⟨y1, hy1, y2, hy2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S_back.card)
      simp only [S_back, Finset.mem_filter, S, mem_neighborFinset, colorClassV_adj] at hy1 hy2
      have hb1 : y1 ∈ backNbrs G rank w := (mem_backNbrs G rank w y1).mpr ⟨hy1.1.1, hy1.2⟩
      have hb2 : y2 ∈ backNbrs G rank w := (mem_backNbrs G rank w y2).mpr ⟨hy2.1.1, hy2.2⟩
      have hopp := sColor_opp_of_backNbrs_pair G rank hback hcol hndC_own hne hb1 hb2
      exact hopp (hy1.1.2.trans hy2.1.2.symm)
    have hSfwd_le : S_fwd.card ≤ C_want.card := by
      refine hactive_le S_fwd fun z hz => ?_
      simp only [S_fwd, Finset.mem_filter] at hz
      exact ⟨hz.1, Or.inl hz.2⟩
    simp only [hcard2, ↓reduceIte] at hCwant_bound
    rw [hsplit]
    omega
  · have hS_le : S.card ≤ C_want.card :=
      hactive_le S fun z hz => ⟨hz, Or.inr (by have := hback w; omega)⟩
    simp only [hcard2, ↓reduceIte] at hCwant_bound
    omega

theorem zero_bad_two_deg_hasTwoLF_V {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hdeg : IsDegenerateV G 2) (hΔ : G.maxDegree ≤ 4)
    (rank : V → ℕ) (hinj : Function.Injective rank)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    (hnb : NoBadComp G rank) :
    HasTwoLF G := by
  obtain ⟨C, hcol, hbal⟩ := exists_signed_balance (fun w => G.degree w < 4) (mkSLList G rank) hnb
  have hndSL : ((mkSLList G rank).map SEdge.owner).Nodup := by
    rw [map_owner_mkSLList]
    exact mkLList_nodup_fst G rank hback
  have hndC : (C.map CSEdge.owner).Nodup := IsColoredOf.nodup_owner hcol hndSL
  refine ⟨sColor C rank, (isLinearColoringV_iff_degree G _).mpr fun i => ⟨?_, ?_⟩⟩
  · exact sColor_isAcyclic G rank hinj hback hcol hndC i
  · intro w
    exact sColor_degree_le_two G rank hinj hback (fun v => (G.degree_le_maxDegree v).trans hΔ) hcol hbal i w

end GraphBridge

end SignedEuler

end Arxiv200706066ZeroBadCore

