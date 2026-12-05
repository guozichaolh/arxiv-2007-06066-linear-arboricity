import MinimalCounterexample_core
import BipartiteTwoDegenerate_core
import ZeroBadTwoDegenerate_core

/-!
# Universal Upward Pin-Forest Signed Euler-Trail Decomposition (Core)

Proves `two_degenerate_pin_forest_V`: for EVERY finite 2-degenerate graph
`G : SimpleGraph V` with `G.maxDegree <= 4` (not assumed bipartite and with NO
`NoBadComp` assumption), there exist an injective rank ordering
`rank : V -> N`, a pin set `M : Finset V`, and a 2-edge-coloring
`c : Sym2 V -> Fin 2` such that:
1. `(backNbrs G rank x).card <= 2` for every `x : V`.
2. `(colorClassV G c i).degree w <= 2` for every color `i : Fin 2` and `w : V`.
3. Every vertex `x ∉ M` has strictly opposite colors on any two distinct
   back-neighbors (`x`'s back-edges are bichromatic off `M`).
4. Every monochromatic simple cycle in `colorClassV G c i` has its unique
   maximum-rank vertex inside `M`.

In particular, if no monochromatic cycle has its max-rank vertex in `M` (e.g.
when `M = ∅`), `HasTwoLF G` follows immediately.

The proof introduces zero graph splicing: instead it generalizes `colorTrail`
to `pinColorTrail isPin T b`, where exiting through a pinned degree-4 vertex
keeps the trail bit (`nextB = cv`) rather than negating it, forcing `sbal = +-2`
at pinned degree-4 vertices while flipping component trail parity cleanly in the
virtual-vertex Hierholzer decomposition (`exists_pinned_signed_balance_connected`).
-/

namespace Arxiv200706066PinForestCore

open SimpleGraph Finset Arxiv200706066Core Arxiv200706066BipCore Arxiv200706066ZeroBadCore

section PinnedTrails

noncomputable def pinVerts {V : Type} [Fintype V] (isPin : V → Bool) (E : List (SEdge V)) : ℕ :=
  (Finset.univ.filter (fun v => @decide (InE E v) (Classical.propDecidable _) && isPin v)).card

def negCSEdge {V : Type} (c : CSEdge V) : CSEdge V :=
  ⟨c.owner, c.u, c.v, c.isSym, !c.cu⟩

@[simp] lemma negCSEdge_toSEdge {V : Type} (c : CSEdge V) :
    (negCSEdge c).toSEdge = c.toSEdge := by
  simp [negCSEdge, CSEdge.toSEdge]

@[simp] lemma negCSEdge_cv {V : Type} (c : CSEdge V) :
    (negCSEdge c).cv = !c.cv := by
  unfold negCSEdge CSEdge.cv
  cases c.isSym <;> simp

@[simp] lemma negCSEdge_owner {V : Type} (c : CSEdge V) :
    (negCSEdge c).owner = c.owner := rfl

@[simp] lemma negCSEdge_u {V : Type} (c : CSEdge V) :
    (negCSEdge c).u = c.u := rfl

@[simp] lemma negCSEdge_v {V : Type} (c : CSEdge V) :
    (negCSEdge c).v = c.v := rfl

@[simp] lemma negCSEdge_cu {V : Type} (c : CSEdge V) :
    (negCSEdge c).cu = !c.cu := rfl

lemma map_negCSEdge_toSEdge {V : Type} (C : List (CSEdge V)) :
    (C.map negCSEdge).map CSEdge.toSEdge = C.map CSEdge.toSEdge := by
  rw [List.map_map]
  simp [Function.comp_def]

lemma isColoredOf_negCSEdge {V : Type} {C : List (CSEdge V)} {E : List (SEdge V)}
    (h : IsColoredOf C E) : IsColoredOf (C.map negCSEdge) E := by
  unfold IsColoredOf at h ⊢
  rw [map_negCSEdge_toSEdge]
  exact h

lemma sbal_map_negCSEdge {V : Type} [DecidableEq V] (C : List (CSEdge V)) (w : V) :
    sbal (C.map negCSEdge) w = - sbal C w := by
  induction C with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, sbal_cons, ih, negCSEdge_u, negCSEdge_v, negCSEdge_cu, negCSEdge_cv,
      boolSign_not]
    by_cases h1 : c.u = w <;> by_cases h2 : c.v = w <;> simp [h1, h2] <;> omega

lemma cntCol_map_negCSEdge {V : Type} [DecidableEq V] (C : List (CSEdge V)) (w : V) (want : Bool) :
    cntCol (C.map negCSEdge) w want = cntCol C w (!want) := by
  induction C with
  | nil => simp [cntCol]
  | cons c rest ih =>
    simp only [List.map_cons, cntCol, List.filter_cons] at ih ⊢
    by_cases h1 : c.u = w <;> by_cases h2 : c.v = w <;>
      cases hcu : c.cu <;> cases hcv : c.cv <;> cases want <;>
      simp [negCSEdge_u, negCSEdge_v, negCSEdge_cu, negCSEdge_cv,
        h1, h2, hcu, hcv, List.length_cons] at ih ⊢ <;> omega

def inCount {V : Type} [DecidableEq V] (T : List (SEdge V)) (w : V) : ℕ :=
  (T.filter (fun e => decide (e.v = w))).length

def outCount {V : Type} [DecidableEq V] (T : List (SEdge V)) (w : V) : ℕ :=
  (T.filter (fun e => decide (e.u = w))).length

@[simp] lemma inCount_nil {V : Type} [DecidableEq V] (w : V) :
    inCount ([] : List (SEdge V)) w = 0 := rfl

@[simp] lemma inCount_cons {V : Type} [DecidableEq V] (e : SEdge V) (T : List (SEdge V)) (w : V) :
    inCount (e :: T) w = (if e.v = w then 1 else 0) + inCount T w := by
  unfold inCount
  by_cases hv : e.v = w <;> simp [hv, Nat.add_comm]

@[simp] lemma outCount_nil {V : Type} [DecidableEq V] (w : V) :
    outCount ([] : List (SEdge V)) w = 0 := rfl

@[simp] lemma outCount_cons {V : Type} [DecidableEq V] (e : SEdge V) (T : List (SEdge V)) (w : V) :
    outCount (e :: T) w = (if e.u = w then 1 else 0) + outCount T w := by
  unfold outCount
  by_cases hu : e.u = w <;> simp [hu, Nat.add_comm]

lemma sdeg_eq_out_add_in {V : Type} [DecidableEq V] (T : List (SEdge V)) (w : V) :
    sdeg T w = outCount T w + inCount T w := by
  induction T with
  | nil => simp
  | cons e rest ih =>
    simp only [sdeg_cons, outCount_cons, inCount_cons, ih]
    omega

lemma outCount_sub_inCount_trail {V : Type} [DecidableEq V] :
    ∀ (T : List (SEdge V)) (s t : V), IsTrail T s t → ∀ w : V,
      (outCount T w : ℤ) - (inCount T w : ℤ) =
        (if s = w then (1 : ℤ) else 0) - (if t = w then (1 : ℤ) else 0)
  | [], s, t, htr, w => by
    simp only [IsTrail] at htr
    subst htr
    simp
  | e :: rest, s, t, htr, w => by
    rcases htr with ⟨rfl, hrest⟩
    have ih := outCount_sub_inCount_trail rest e.v t hrest w
    simp only [outCount_cons, inCount_cons]
    by_cases h1 : e.u = w <;> by_cases h2 : e.v = w <;> by_cases h3 : t = w <;>
      simp [h1, h2, h3] at ih ⊢ <;> omega

lemma two_mul_inCount_of_closed_trail {V : Type} [DecidableEq V]
    {T : List (SEdge V)} {r : V} (htr : IsTrail T r r) (w : V) :
    2 * inCount T w = sdeg T w := by
  have hsub := outCount_sub_inCount_trail T r r htr w
  have hs := sdeg_eq_out_add_in T w
  omega

def pinExitCount {V : Type} (isPin : V → Bool) (T : List (SEdge V)) : ℕ :=
  (T.filter (fun e => isPin e.v)).length

@[simp] lemma pinExitCount_nil {V : Type} (isPin : V → Bool) :
    pinExitCount isPin ([] : List (SEdge V)) = 0 := rfl

@[simp] lemma pinExitCount_cons {V : Type} (isPin : V → Bool) (e : SEdge V) (T : List (SEdge V)) :
    pinExitCount isPin (e :: T) = (if isPin e.v = true then 1 else 0) + pinExitCount isPin T := by
  unfold pinExitCount
  cases hp : isPin e.v <;> simp [hp, Nat.add_comm]

lemma pinExitCount_eq_sum_inCount {V : Type} [Fintype V] [DecidableEq V]
    (isPin : V → Bool) (T : List (SEdge V)) :
    pinExitCount isPin T = ∑ w : V, (if isPin w = true then inCount T w else 0) := by
  induction T with
  | nil => simp
  | cons e rest ih =>
    rw [pinExitCount_cons, ih]
    have hsum : (∑ w : V, (if isPin w = true then inCount (e :: rest) w else 0)) =
        (∑ w : V, (if isPin w = true then (if e.v = w then 1 else 0) else 0)) +
        (∑ w : V, (if isPin w = true then inCount rest w else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [inCount_cons]
      by_cases hp : isPin w = true <;> simp [hp]
    rw [hsum]
    congr 1
    have hpt : (∑ w : V, (if isPin w = true then (if e.v = w then 1 else 0) else 0)) =
        (if isPin e.v = true then 1 else 0) := by
      trans (∑ w : V, if w = e.v then (if isPin w = true then 1 else 0) else 0)
      · refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : w = e.v
        · subst hw; simp
        · have hnev : e.v ≠ w := fun h => hw h.symm
          simp [hw, hnev]
      · simp
    exact hpt.symm

def pinTrailOut {V : Type} (isPin : V → Bool) : List (SEdge V) → Bool → Bool
  | [], startCol => startCol
  | e :: rest, startCol =>
    let cv := if e.isSym then startCol else !startCol
    let nextCol := if isPin e.v then cv else !cv
    pinTrailOut isPin rest nextCol

def pinColorTrail {V : Type} (isPin : V → Bool) : List (SEdge V) → Bool → List (CSEdge V)
  | [], _ => []
  | e :: rest, startCol =>
    let cv := if e.isSym then startCol else !startCol
    let nextCol := if isPin e.v then cv else !cv
    ⟨e.owner, e.u, e.v, e.isSym, startCol⟩ :: pinColorTrail isPin rest nextCol

lemma pinColorTrail_map_toSEdge {V : Type} (isPin : V → Bool) :
    ∀ (T : List (SEdge V)) (b : Bool),
      (pinColorTrail isPin T b).map CSEdge.toSEdge = T
  | [], _ => rfl
  | e :: rest, b => by
    simp [pinColorTrail, CSEdge.toSEdge, pinColorTrail_map_toSEdge isPin rest]

lemma isColoredOf_pinColorTrail {V : Type} (isPin : V → Bool) (T : List (SEdge V)) (b : Bool) :
    IsColoredOf (pinColorTrail isPin T b) T := by
  unfold IsColoredOf
  rw [pinColorTrail_map_toSEdge]
  exact IsSEdgeReorient.refl T

lemma pinTrailOut_eq {V : Type} (isPin : V → Bool) :
    ∀ (T : List (SEdge V)) (b : Bool),
      pinTrailOut isPin T b = if (symCount T + pinExitCount isPin T) % 2 = 0 then b else !b
  | [], b => by simp [pinTrailOut]
  | e :: rest, b => by
    let cv := if e.isSym then b else !b
    let nextB := if isPin e.v then cv else !cv
    have ih := pinTrailOut_eq isPin rest nextB
    dsimp only [pinTrailOut]
    rw [ih, symCount_cons, pinExitCount_cons]
    have hrearr :
        ((if e.isSym = true then 1 else 0) + symCount rest) +
          ((if isPin e.v = true then 1 else 0) + pinExitCount isPin rest) =
        (symCount rest + pinExitCount isPin rest) +
          ((if e.isSym = true then 1 else 0) + (if isPin e.v = true then 1 else 0)) := by omega
    rw [hrearr]
    rcases Nat.mod_two_eq_zero_or_one (symCount rest + pinExitCount isPin rest) with hm | hm
    · rw [Nat.add_mod (symCount rest + pinExitCount isPin rest) _ 2, hm]
      cases hs : e.isSym <;> cases hp : isPin e.v <;> cases hb : b <;>
        · simp only [nextB, cv, hs, hp, hb]; decide
    · rw [Nat.add_mod (symCount rest + pinExitCount isPin rest) _ 2, hm]
      cases hs : e.isSym <;> cases hp : isPin e.v <;> cases hb : b <;>
        · simp only [nextB, cv, hs, hp, hb]; decide

def pinKick {V : Type} [DecidableEq V] (isPin : V → Bool) (C : List (CSEdge V)) (w : V) : ℤ :=
  (C.map (fun c => if c.v = w ∧ isPin w = true then 2 * boolSign c.cv else 0)).sum

@[simp] lemma pinKick_nil {V : Type} [DecidableEq V] (isPin : V → Bool) (w : V) :
    pinKick isPin ([] : List (CSEdge V)) w = 0 := rfl

@[simp] lemma pinKick_cons {V : Type} [DecidableEq V] (isPin : V → Bool) (c : CSEdge V)
    (C : List (CSEdge V)) (w : V) :
    pinKick isPin (c :: C) w =
      (if c.v = w ∧ isPin w = true then 2 * boolSign c.cv else 0) + pinKick isPin C w := by
  simp [pinKick]

lemma pinKick_eq_zero_of_false {V : Type} [DecidableEq V] (isPin : V → Bool)
    (C : List (CSEdge V)) {w : V} (hf : isPin w = false) :
    pinKick isPin C w = 0 := by
  induction C with
  | nil => simp
  | cons c rest ih => simp [ih, hf]

lemma pinKick_of_inCount_eq {V : Type} [DecidableEq V] (isPin : V → Bool)
    (C : List (CSEdge V)) (w : V) :
    (inCount (C.map CSEdge.toSEdge) w = 0 → pinKick isPin C w = 0) ∧
    (isPin w = true → inCount (C.map CSEdge.toSEdge) w = 1 →
      pinKick isPin C w = 2 ∨ pinKick isPin C w = -2) := by
  induction C with
  | nil => simp
  | cons c rest ih =>
    simp only [List.map_cons, inCount_cons, CSEdge.toSEdge, pinKick_cons]
    constructor
    · intro h0
      by_cases hcv : c.v = w
      · rw [if_pos hcv] at h0
        omega
      · rw [if_neg hcv, zero_add] at h0
        rw [if_neg (fun h => hcv h.1), zero_add]
        exact ih.1 h0
    · intro hp h1
      by_cases hcv : c.v = w
      · simp only [hcv, ↓reduceIte] at h1
        have hr0 : inCount (rest.map CSEdge.toSEdge) w = 0 := by omega
        have hk0 : pinKick isPin rest w = 0 := ih.1 hr0
        rw [hk0, add_zero, if_pos ⟨hcv, hp⟩]
        cases c.cv <;> simp [boolSign]
      · simp only [hcv, ↓reduceIte, zero_add] at h1
        rw [if_neg (fun h => hcv h.1), zero_add]
        exact ih.2 hp h1

lemma sbal_pinColorTrail {V : Type} [DecidableEq V] (isPin : V → Bool) :
    ∀ (T : List (SEdge V)) (s t : V) (b : Bool),
      IsTrail T s t → ∀ w : V,
        sbal (pinColorTrail isPin T b) w =
          (if s = w then boolSign b else 0) -
          (if t = w then boolSign (pinTrailOut isPin T b) else 0) +
          pinKick isPin (pinColorTrail isPin T b) w
  | [], s, t, b, htr, w => by
    simp only [IsTrail] at htr
    subst htr
    simp [pinColorTrail, pinTrailOut]
  | e :: rest, s, t, b, htr, w => by
    rcases htr with ⟨rfl, hrest⟩
    let cv := if e.isSym then b else !b
    let nextB := if isPin e.v then cv else !cv
    have ih := sbal_pinColorTrail isPin rest e.v t nextB hrest w
    have hcv_eq : CSEdge.cv ⟨e.owner, e.u, e.v, e.isSym, b⟩ = cv := by
      unfold CSEdge.cv
      rfl
    have hstep :
        (if e.v = w then boolSign cv else 0) =
          -(if e.v = w then boolSign nextB else 0) +
          (if e.v = w ∧ isPin w = true then 2 * boolSign cv else 0) := by
      by_cases hevw : e.v = w
      · subst hevw
        cases hp : isPin e.v <;> cases hcv : cv <;> simp [nextB, hp, hcv, boolSign]
      · simp [hevw]
    simp only [pinColorTrail, pinTrailOut, sbal_cons, pinKick_cons, hcv_eq]
    rw [ih]
    dsimp only [nextB, cv] at hstep ⊢
    rw [hstep]
    omega

lemma sbal_closed_pinColorTrail {V : Type} [Fintype V] [DecidableEq V]
    (isPin : V → Bool) {T : List (SEdge V)} {r : V} (htr : IsTrail T r r)
    (hsdeg2 : ∀ w : V, isPin w = true → InE T w → sdeg T w = 2)
    (b : Bool) (w : V) :
    (isPin w = false →
      ((symCount T + pinVerts isPin T) % 2 = 0 →
        sbal (pinColorTrail isPin T b) w = 0) ∧
      ((symCount T + pinVerts isPin T) % 2 = 1 →
        sbal (pinColorTrail isPin T b) w = if r = w then 2 * boolSign b else 0)) ∧
    (isPin w = true → InE T w →
      ((symCount T + pinVerts isPin T) % 2 = 0 ∨ r ≠ w) →
        sbal (pinColorTrail isPin T b) w = 2 ∨ sbal (pinColorTrail isPin T b) w = -2) := by
  have hpin_eq : pinExitCount isPin T = pinVerts isPin T := by
    rw [pinExitCount_eq_sum_inCount]
    have hpt : ∀ v : V, (if isPin v = true then inCount T v else 0) =
        if (@decide (InE T v) (Classical.propDecidable _) && isPin v) = true then 1 else 0 := by
      intro v
      by_cases hp : isPin v = true
      · by_cases hv : InE T v
        · have h2 : sdeg T v = 2 := hsdeg2 v hp hv
          have hin : inCount T v = 1 := by
            have := two_mul_inCount_of_closed_trail htr v
            omega
          simp [hp, hv, hin]
        · have hs0 : sdeg T v = 0 := by
            by_contra hpos
            exact hv ((inE_iff_sdeg_pos T v).mpr (by omega))
          have hin0 : inCount T v = 0 := by
            have := two_mul_inCount_of_closed_trail htr v
            omega
          simp [hp, hv, hin0]
      · simp [hp]
    unfold pinVerts
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun v _ => hpt v
  have hs := sbal_pinColorTrail isPin T r r b htr w
  rw [pinTrailOut_eq, hpin_eq] at hs
  constructor
  · intro hpf
    have hk0 : pinKick isPin (pinColorTrail isPin T b) w = 0 :=
      pinKick_eq_zero_of_false isPin _ hpf
    rw [hk0, add_zero] at hs
    constructor
    · intro hev
      simp only [hev, ↓reduceIte] at hs
      omega
    · intro hodd
      have hne : (symCount T + pinVerts isPin T) % 2 ≠ 0 := by
        omega
      simp only [hne, ↓reduceIte, boolSign_not] at hs
      by_cases hrw : r = w <;> simp [hrw] at hs ⊢ <;> omega
  · intro hpt hw hcond2
    have hs_eq : sbal (pinColorTrail isPin T b) w = pinKick isPin (pinColorTrail isPin T b) w := by
      rcases hcond2 with hev | hrw
      · simp only [hev, ↓reduceIte] at hs
        omega
      · simp only [hrw, ↓reduceIte] at hs
        omega
    have h2 : sdeg T w = 2 := hsdeg2 w hpt hw
    have hin1 : inCount T w = 1 := by
      have := two_mul_inCount_of_closed_trail htr w
      omega
    have hinc1 : inCount ((pinColorTrail isPin T b).map CSEdge.toSEdge) w = 1 := by
      rw [pinColorTrail_map_toSEdge]
      exact hin1
    have hkick := (pinKick_of_inCount_eq isPin (pinColorTrail isPin T b) w).2 hpt hinc1
    rw [hs_eq]
    exact hkick

end PinnedTrails

section PinnedSignedBalance

lemma perm_filterMap_gen {α β : Type} (f : α → Option β) {l1 l2 : List α}
    (hp : List.Perm l1 l2) : List.Perm (l1.filterMap f) (l2.filterMap f) := by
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

lemma filterMap_map_gen {α β γ : Type} (f : β → Option γ) (g : α → β) (l : List α) :
    (l.map g).filterMap f = l.filterMap (fun a => f (g a)) := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.filterMap_cons, ih]

lemma exists_pinned_signed_balance_connected {V : Type} [Fintype V] [DecidableEq V]
    (isPin : V → Bool) (P : V → Prop) (E : List (SEdge V))
    (hconn : SConnected E)
    (hpin : ∀ w : V, isPin w = true → InE E w ∧ sdeg E w = 2 ∧ ¬ P w)
    (hcond : (∃ w : V, InE E w ∧ P w) ∨ (∃ w : V, sdeg E w % 2 = 1) ∨
      (symCount E + pinVerts isPin E) % 2 = 0) :
    ∃ C : List (CSEdge V), IsColoredOf C E ∧
      ∀ w : V,
        (isPin w = false → (-1 ≤ sbal C w ∧ sbal C w ≤ 1) ∨ (P w ∧ -2 ≤ sbal C w ∧ sbal C w ≤ 2)) ∧
        (isPin w = true → sbal C w = 2 ∨ sbal C w = -2) := by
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
          rcases hov with ⟨e', he', hor'⟩
          rw [List.mem_append] at he'
          rcases he' with hel | hev
          · rw [List.mem_map] at hel
            rcases hel with ⟨e, he, rfl⟩
            rcases hor' with heq | heq
            · exact ⟨e, he, Or.inl (Option.some.inj heq)⟩
            · exact ⟨e, he, Or.inr (Option.some.inj heq)⟩
          · rw [List.mem_map] at hev
            rcases hev with ⟨s, hs, rfl⟩
            rcases hor' with heq | heq
            · simp [mkVirt] at heq
            · have hsw : s = w := Option.some.inj heq
              subst hsw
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
    let isPinOpt : Option V → Bool
      | none => false
      | some w => isPin w
    let C' := pinColorTrail isPinOpt T' false
    have hcol' : IsColoredOf C' E' :=
      (isColoredOf_pinColorTrail isPinOpt T' false).trans hre'
    have hsbal'_val : ∀ w : V,
        (isPin w = false → sbal C' (some w) = 0) ∧
        (isPin w = true → sbal C' (some w) = 2 ∨ sbal C' (some w) = -2) := by
      intro w
      have h := sbal_pinColorTrail isPinOpt T' none none false htr' (some w)
      have hne : (none : Option V) ≠ some w := by simp
      simp only [hne, ↓reduceIte, sub_self, zero_add] at h
      constructor
      · intro hpf
        have hk0 : pinKick isPinOpt C' (some w) = 0 :=
          pinKick_eq_zero_of_false isPinOpt C' (by simp [isPinOpt, hpf])
        change sbal C' (some w) = pinKick isPinOpt C' (some w) at h
        rw [h, hk0]
      · intro hpt
        have h2 : sdeg E w = 2 := (hpin w hpt).2.1
        have hnw : w ∉ oddList := by
          rw [hmem_odd]
          omega
        have hsT : sdeg T' (some w) = 2 := by
          rw [hre'.sdeg_eq (some w)]
          dsimp only [E', lifted, virt]
          rw [sdeg_append, hsdeg_lifted E w, hsdeg_virt_some oddList w hnodup_odd]
          simp [hnw, h2]
        have hin1 : inCount T' (some w) = 1 := by
          have := two_mul_inCount_of_closed_trail htr' (some w)
          omega
        have hinc1 : inCount (C'.map CSEdge.toSEdge) (some w) = 1 := by
          rw [pinColorTrail_map_toSEdge]
          exact hin1
        have hk2 := (pinKick_of_inCount_eq isPinOpt C' (some w)).2 (by simp [isPinOpt, hpt]) hinc1
        change sbal C' (some w) = pinKick isPinOpt C' (some w) at h
        omega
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
        exact Or.inl ⟨e, he, hown, hsym, hpair⟩
      · rw [List.mem_map] at hev
        rcases hev with ⟨s, hs, rfl⟩
        exact Or.inr ⟨hown, hsym, s, hs, hpair⟩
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
          fun x y => by cases x <;> cases y <;> simp [Sym2.eq_swap]⟩ p.2.1
    have hcol_k : List.Perm (C'.map (fun c => toKeyOpt c.toSEdge)) (E'.map toKeyOpt) := by
      have h := hcol'
      unfold IsColoredOf IsSEdgeReorient at h
      simpa [toKeyOpt, List.map_map, Function.comp_def] using h
    have hIsCol_C : IsColoredOf C E := by
      unfold IsColoredOf IsSEdgeReorient
      have hfm := perm_filterMap_gen unkeyOpt hcol_k
      rw [filterMap_map_gen, filterMap_map_gen] at hfm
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
      have hrhs : E'.filterMap (fun e => unkeyOpt (toKeyOpt e)) = E.map toKey := by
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
      · right; rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [hown, hu, hv]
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
          | cons e rest _ => simp [liftE, toKeyOpt]
        have h2 : ∀ L : List V,
            ((L.map mkVirt).map toKeyOpt).filter (fun p => p.1.isNone) = (L.map mkVirt).map toKeyOpt := by
          intro L
          induction L with
          | nil => simp
          | cons s rest _ => simp [mkVirt, toKeyOpt]
        rw [h1 E, h2 oddList, List.nil_append]
      rw [hfl C', hfr] at hf
      simpa [Cvirt, toKeyOpt] using hf
    refine ⟨C, hIsCol_C, fun w => ?_⟩
    have hsplit := hsbal_split C' w hc_ok
    have hcv_val : cdeg Cvirt (some w) = if w ∈ oddList then 1 else 0 := by
      unfold cdeg
      rw [hperm_virt.sdeg_eq (some w)]
      dsimp only [virt]
      exact hsdeg_virt_some oddList w hnodup_odd
    have habs := sbal_abs_le_cdeg Cvirt (some w)
    constructor
    · intro hpf
      left
      have h0 := (hsbal'_val w).1 hpf
      change sbal C' (some w) = sbal C w + sbal Cvirt (some w) at hsplit
      have hcv_le : cdeg Cvirt (some w) ≤ 1 := by rw [hcv_val]; split <;> omega
      omega
    · intro hpt
      have h2_E : sdeg E w = 2 := (hpin w hpt).2.1
      have hnw : w ∉ oddList := by rw [hmem_odd]; omega
      have hcv0 : cdeg Cvirt (some w) = 0 := by rw [hcv_val]; simp [hnw]
      change sbal C' (some w) = sbal C w + sbal Cvirt (some w) at hsplit
      have h2 := (hsbal'_val w).2 hpt
      omega
  · have heven : ∀ w : V, sdeg E w % 2 = 0 := by
      intro w
      by_contra hw
      exact hodd_exists ⟨w, by omega⟩
    cases E with
    | nil =>
      refine ⟨[], IsSEdgeReorient.refl [], fun w => ⟨fun _ => Or.inl (by simp), fun hpt => ?_⟩⟩
      obtain ⟨e, he, _⟩ := (hpin w hpt).1
      simp at he
    | cons e0 rest =>
      let E' := e0 :: rest
      have hpin_sub : ∀ w : V, isPin w = true → InE E' w := fun w hpt => (hpin w hpt).1
      have hpin_sdeg : ∀ T : List (SEdge V), IsSEdgeReorient T E' →
          ∀ w : V, isPin w = true → InE T w → sdeg T w = 2 := by
        intro T hre w hpt _
        rw [hre.sdeg_eq w]
        exact (hpin w hpt).2.1
      have hcard_eq : ∀ T : List (SEdge V), IsSEdgeReorient T E' →
          pinVerts isPin T = pinVerts isPin E' := by
        intro T hre
        unfold pinVerts
        congr 1
        ext v
        simp [Bool.and_eq_true, hre.inE_iff]
      by_cases hsum : (symCount E' + pinVerts isPin E') % 2 = 0
      · have hr : InE E' e0.u := ⟨e0, List.mem_cons_self, Or.inl rfl⟩
        obtain ⟨T, hre, htr⟩ := exists_euler_cycle E' e0.u hconn heven hr
        let C := pinColorTrail isPin T false
        refine ⟨C, (isColoredOf_pinColorTrail isPin T false).trans hre, fun w => ?_⟩
        have hevT : (symCount T + pinVerts isPin T) % 2 = 0 := by
          rw [hre.symCount_eq, hcard_eq T hre]
          exact hsum
        have hcb := sbal_closed_pinColorTrail isPin htr (hpin_sdeg T hre) false w
        constructor
        · intro hpf
          left
          have hb0 := (hcb.1 hpf).1 hevT
          change sbal C w = 0 at hb0
          omega
        · intro hpt
          exact hcb.2 hpt ((hre.inE_iff w).mpr (hpin_sub w hpt)) (Or.inl hevT)
      · have hsum1 : (symCount E' + pinVerts isPin E') % 2 = 1 := by
          omega
        have hr_ex : ∃ w : V, InE E' w ∧ P w := by
          rcases hcond with h | h | h
          · exact h
          · exact False.elim (hodd_exists h)
          · exact False.elim (hsum h)
        rcases hr_ex with ⟨r, hr, hPr⟩
        obtain ⟨T, hre, htr⟩ := exists_euler_cycle E' r hconn heven hr
        let C := pinColorTrail isPin T false
        refine ⟨C, (isColoredOf_pinColorTrail isPin T false).trans hre, fun w => ?_⟩
        have hoddT : (symCount T + pinVerts isPin T) % 2 = 1 := by
          rw [hre.symCount_eq, hcard_eq T hre]
          exact hsum1
        have hcb := sbal_closed_pinColorTrail isPin htr (hpin_sdeg T hre) false w
        constructor
        · intro hpf
          have hb1 := (hcb.1 hpf).2 hoddT
          change sbal C w = (if r = w then 2 * boolSign false else 0) at hb1
          by_cases hrw : r = w
          · subst hrw
            right
            refine ⟨hPr, ?_⟩
            simp only [↓reduceIte, boolSign] at hb1
            omega
          · left
            simp only [hrw, ↓reduceIte] at hb1
            omega
        · intro hpt
          have hne_rw : r ≠ w := fun h => (hpin w hpt).2.2 (h ▸ hPr)
          exact hcb.2 hpt ((hre.inE_iff w).mpr (hpin_sub w hpt)) (Or.inr hne_rw)

end PinnedSignedBalance

section PinForestConstruction

def flipSym {V : Type} [DecidableEq V] (M : Finset V) (e : SEdge V) : SEdge V :=
  ⟨e.owner, e.u, e.v, if e.owner ∈ M then true else e.isSym⟩

@[simp] lemma flipSym_owner {V : Type} [DecidableEq V] (M : Finset V) (e : SEdge V) :
    (flipSym M e).owner = e.owner := rfl

@[simp] lemma flipSym_u {V : Type} [DecidableEq V] (M : Finset V) (e : SEdge V) :
    (flipSym M e).u = e.u := rfl

@[simp] lemma flipSym_v {V : Type} [DecidableEq V] (M : Finset V) (e : SEdge V) :
    (flipSym M e).v = e.v := rfl

lemma sdeg_map_flipSym {V : Type} [DecidableEq V] (M : Finset V) (L : List (SEdge V)) (w : V) :
    sdeg (L.map (flipSym M)) w = sdeg L w := by
  induction L with
  | nil => simp
  | cons e rest ih => simp [sdeg_cons, flipSym, ih]

lemma inE_map_flipSym {V : Type} [DecidableEq V] (M : Finset V) (L : List (SEdge V)) (w : V) :
    InE (L.map (flipSym M)) w ↔ InE L w := by
  rw [inE_iff_sdeg_pos, inE_iff_sdeg_pos, sdeg_map_flipSym]

lemma sAdj_map_flipSym {V : Type} [DecidableEq V] (M : Finset V) (L : List (SEdge V)) (a b : V) :
    SAdj (L.map (flipSym M)) a b ↔ SAdj L a b := by
  constructor
  · rintro ⟨e', he', hor⟩
    rw [List.mem_map] at he'
    rcases he' with ⟨e, he, rfl⟩
    exact ⟨e, he, hor⟩
  · rintro ⟨e, he, hor⟩
    exact ⟨flipSym M e, List.mem_map_of_mem he, hor⟩

lemma sReach_map_flipSym {V : Type} [DecidableEq V] (M : Finset V) (L : List (SEdge V)) (a b : V) :
    SReach (L.map (flipSym M)) a b ↔ SReach L a b := by
  constructor
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail _ _ _ hbc ih => exact Relation.ReflTransGen.tail ih ((sAdj_map_flipSym M L _ _).mp hbc)
  · intro hr
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail _ _ _ hbc ih => exact Relation.ReflTransGen.tail ih ((sAdj_map_flipSym M L _ _).mpr hbc)

lemma sConnected_map_flipSym {V : Type} [DecidableEq V] (M : Finset V) (L : List (SEdge V)) :
    SConnected (L.map (flipSym M)) ↔ SConnected L := by
  constructor
  · intro hc a b ha hb
    exact (sReach_map_flipSym M L a b).mp (hc a b ((inE_map_flipSym M L a).mpr ha) ((inE_map_flipSym M L b).mpr hb))
  · intro hc a b ha hb
    exact (sReach_map_flipSym M L a b).mpr (hc a b ((inE_map_flipSym M L a).mp ha) ((inE_map_flipSym M L b).mp hb))

lemma symCount_map_flipSym {V : Type} [DecidableEq V] (M : Finset V) (L : List (SEdge V))
    (hf : ∀ e ∈ L, e.owner ∈ M → e.isSym = false) :
    symCount (L.map (flipSym M)) =
      symCount L + (L.filter (fun e => decide (e.owner ∈ M))).length := by
  induction L with
  | nil => simp
  | cons e rest ih =>
    have ih_r := ih (fun x hx hmx => hf x (List.mem_cons_of_mem e hx) hmx)
    simp only [List.map_cons, symCount_cons, flipSym, List.filter_cons]
    by_cases hm : e.owner ∈ M
    · have hsf : e.isSym = false := hf e List.mem_cons_self hm
      simp only [hm, ↓reduceIte, hsf, decide_true, Bool.false_eq_true, List.length_cons] at ih_r ⊢
      omega
    · simp only [hm, ↓reduceIte, decide_false, Bool.false_eq_true] at ih_r ⊢
      cases hs : e.isSym <;> simp only [↓reduceIte, ih_r] <;> omega

lemma map_flipSym_congr {V : Type} [DecidableEq V] (M1 M2 : Finset V) (L : List (SEdge V))
    (hc : ∀ e ∈ L, e.owner ∈ M1 ↔ e.owner ∈ M2) :
    L.map (flipSym M1) = L.map (flipSym M2) := by
  induction L with
  | nil => simp
  | cons e rest ih =>
    have ih_r := ih (fun x hx => hc x (List.mem_cons_of_mem e hx))
    have h0 := hc e List.mem_cons_self
    simp only [List.map_cons, ih_r]
    congr 1
    simp only [flipSym]
    by_cases hm1 : e.owner ∈ M1
    · have hm2 : e.owner ∈ M2 := h0.mp hm1
      simp [hm1, hm2]
    · have hm2 : e.owner ∉ M2 := fun h => hm1 (h0.mpr h)
      simp [hm1, hm2]

lemma filter_toFinset_card_le_sdeg {V : Type} [DecidableEq V] (L : List (SEdge V)) (w : V) :
    ((L.filter (fun e => decide (e.u = w ∨ e.v = w))).toFinset).card ≤ sdeg L w := by
  have h2 : (L.filter (fun e => decide (e.u = w ∨ e.v = w))).length ≤ sdeg L w := by
    induction L with
    | nil => simp
    | cons e rest ih =>
      simp only [List.filter_cons, sdeg_cons]
      by_cases hu : e.u = w <;> by_cases hv : e.v = w <;>
        simp only [hu, hv, true_or, or_true, or_self, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  exact le_trans (List.toFinset_card_le _) h2

lemma mkSLList_edge_of_backNbr {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    {x w : V} (hw : w ∈ backNbrs G rank x) :
    ∃ e ∈ mkSLList G rank, e.owner = x ∧ e.u ≠ e.v ∧ (e.u = w ∨ e.v = w) ∧
      ((backNbrs G rank x).card = 1 → e.isSym = true ∧ ((e.u = x ∧ e.v = w) ∨ (e.v = x ∧ e.u = w))) ∧
      ((backNbrs G rank x).card = 2 → e.isSym = false) := by
  have h1 : 1 ≤ (backNbrs G rank x).card := Finset.card_pos.mpr ⟨w, hw⟩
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
  refine ⟨leToSEdge le, List.mem_map_of_mem hle_mk, ?_, hle_ne, ?_, ?_, ?_⟩
  · simp [leToSEdge, hle_fst]
  · rcases horig with ⟨ha1, hset⟩ | ⟨_, hset⟩
    · have hw' : w ∈ ({le.2.2} : Finset V) := hset ▸ hw
      have hw_eq : w = le.2.2 := by simpa using hw'
      exact Or.inr (by simp [leToSEdge, hw_eq])
    · have hw' : w ∈ ({le.2.1, le.2.2} : Finset V) := hset ▸ hw
      have hw_eq : w = le.2.1 ∨ w = le.2.2 := by simpa using hw'
      rcases hw_eq with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  · intro hc1
    rcases horig with ⟨ha1, hset⟩ | ⟨hne_ab, hset⟩
    · have hw' : w ∈ ({le.2.2} : Finset V) := hset ▸ hw
      have hw_eq : w = le.2.2 := by simpa using hw'
      have hsym_t : (leToSEdge le).isSym = true := by simp [leToSEdge, hle_fst, ha1]
      exact ⟨hsym_t, Or.inl ⟨by simp [leToSEdge, ha1], by simp [leToSEdge, hw_eq]⟩⟩
    · exfalso
      have hc2 : ({le.2.1, le.2.2} : Finset V).card = 2 := Finset.card_pair hne_ab
      rw [← hset] at hc2
      omega
  · intro hc2
    rcases horig with ⟨_, hset⟩ | ⟨_, hset⟩
    · exfalso
      have : ({le.2.2} : Finset V).card = 1 := Finset.card_singleton _
      rw [← hset] at this
      omega
    · have hm1 : le.2.1 ∈ backNbrs G rank x := by rw [hset]; simp
      have hm2 : le.2.2 ∈ backNbrs G rank x := by rw [hset]; simp
      have hr1 : rank le.2.1 < rank x := ((mem_backNbrs G rank x le.2.1).mp hm1).2
      have hr2 : rank le.2.2 < rank x := ((mem_backNbrs G rank x le.2.2).mp hm2).2
      have hne1 : le.2.1 ≠ x := fun h => by rw [h] at hr1; omega
      have hne2 : le.2.2 ≠ x := fun h => by rw [h] at hr2; omega
      simp [leToSEdge, hle_fst, hne1, hne2]

lemma eq_of_nodup_map {α β : Type} (f : α → β) :
    ∀ {L : List α}, (L.map f).Nodup → ∀ {a b : α}, a ∈ L → b ∈ L → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: rest, hnd, a, b, ha, hb, heq => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exfalso; exact hnd.1 ⟨b, hb', heq.symm⟩
    · exfalso; exact hnd.1 ⟨a, ha', heq⟩
    · exact eq_of_nodup_map f hnd.2 ha' hb' heq

lemma cntCol_append {V : Type} [DecidableEq V] (A B : List (CSEdge V)) (w : V) (want : Bool) :
    cntCol (A ++ B) w want = cntCol A w want + cntCol B w want := by
  simp [cntCol, List.filter_append]

lemma cdeg_zero_of_not_inE {V : Type} [DecidableEq V] {C : List (CSEdge V)} {E : List (SEdge V)}
    (hcol : IsColoredOf C E) {w : V} (hn : ¬ InE E w) :
    cdeg C w = 0 ∧ sbal C w = 0 ∧ ∀ want : Bool, cntCol C w want = 0 := by
  have hc0 : cdeg C w = 0 := by
    unfold cdeg
    rw [hcol.sdeg_eq w]
    by_contra hpos
    exact hn ((inE_iff_sdeg_pos E w).mpr (by omega))
  have hs0 : sbal C w = 0 := by
    have := sbal_abs_le_cdeg C w
    omega
  have hcnt0 : ∀ want : Bool, cntCol C w want = 0 := by
    intro want
    have hle : cntCol C w want ≤ cdeg C w := by
      unfold cdeg
      have h1 : cntCol C w want ≤
          (C.filter (fun c => decide (c.u = w ∨ c.v = w))).length := by
        unfold cntCol
        clear hc0 hs0 hcol
        induction C with
        | nil => simp
        | cons c rest ih =>
          simp only [List.filter_cons]
          by_cases h1 : c.u = w <;> by_cases h2 : c.v = w
          · split <;> simp only [h1, h2, or_true, decide_true, ↓reduceIte,
              List.length_cons] <;> omega
          · split <;> simp only [h1, h2, true_or, decide_true, ↓reduceIte,
              List.length_cons] <;> omega
          · split <;> simp only [h1, h2, or_true, decide_true, ↓reduceIte,
              List.length_cons] <;> omega
          · simp only [h1, h2, false_and, or_self, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact ih
      have h2 : (C.filter (fun c => decide (c.u = w ∨ c.v = w))).length ≤
          sdeg (C.map CSEdge.toSEdge) w := by
        clear hc0 hs0 hcol h1
        induction C with
        | nil => simp
        | cons c rest ih =>
          simp only [List.filter_cons, List.map_cons, sdeg_cons, CSEdge.toSEdge]
          by_cases hu : c.u = w <;> by_cases hv : c.v = w <;>
            simp only [hu, hv, true_or, or_true, or_self, decide_true, decide_false,
              Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      omega
    omega
  exact ⟨hc0, hs0, hcnt0⟩

lemma mkSLList_back2_isSym_false {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    {e : SEdge V} (he : e ∈ mkSLList G rank) (h2 : (backNbrs G rank e.owner).card = 2) :
    e.isSym = false := by
  have hne : e.u ≠ e.v := mkSLList_no_self G rank hback e he
  have h1 : 1 ≤ (backNbrs G rank e.owner).card := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h1
  obtain ⟨e', he', hown', _, _, _, hf⟩ := mkSLList_edge_of_backNbr G rank hback hy
  have hnd : ((mkSLList G rank).map SEdge.owner).Nodup := by
    rw [map_owner_mkSLList]
    exact mkLList_nodup_fst G rank hback
  have heq : e = e' := eq_of_nodup_map SEdge.owner hnd he he' hown'.symm
  rw [heq]
  exact hf h2

lemma sdeg_mkSLList_of_back2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hinj : Function.Injective rank) (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    (w : V) (h2 : (backNbrs G rank w).card = 2) :
    sdeg (mkSLList G rank) w = G.degree w - 2 := by
  have hup : sdeg (mkSLList G rank) w ≤ G.degree w - 2 := by
    rw [mkSLList, sdeg_map_leToSEdge]
    have hl := degL_mkLList_le G rank hinj hback w
    simp only [h2, ↓reduceIte] at hl
    exact hl
  let fwd : Finset V := (G.neighborFinset w).filter (fun z => rank w < rank z)
  have hfwd_card : fwd.card = G.degree w - 2 := by
    have hunion : G.neighborFinset w = backNbrs G rank w ∪ fwd := by
      ext z
      simp only [Finset.mem_union, mem_neighborFinset, mem_backNbrs, fwd, Finset.mem_filter]
      constructor
      · intro hadj
        have hne : rank z ≠ rank w := fun h => hadj.ne' (hinj h)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hadj, hlt⟩
        · exact Or.inr ⟨hadj, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint (backNbrs G rank w) fwd := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [mem_backNbrs] at hz1
      simp only [fwd, Finset.mem_filter] at hz2
      omega
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree, h2] at hcard
    omega
  let Ew : Finset (SEdge V) :=
    ((mkSLList G rank).filter (fun e => decide (e.u = w ∨ e.v = w))).toFinset
  have hz_mem : ∀ z ∈ fwd, ∃ e ∈ Ew, e.owner = z := by
    intro z hz
    simp only [fwd, Finset.mem_filter, mem_neighborFinset] at hz
    have hbw : w ∈ backNbrs G rank z := (mem_backNbrs G rank z w).mpr ⟨hz.1.symm, hz.2⟩
    obtain ⟨e, he, hown, _, hor, _, _⟩ := mkSLList_edge_of_backNbr G rank hback hbw
    refine ⟨e, ?_, hown⟩
    simp only [Ew, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨he, hor⟩
  let phi : V → SEdge V := fun z =>
    if hz : z ∈ fwd then Classical.choose (hz_mem z hz) else ⟨w, w, w, false⟩
  have hle_ew : fwd.card ≤ Ew.card := by
    refine Finset.card_le_card_of_injOn phi ?_ ?_
    · intro z hz
      rw [Finset.mem_coe] at hz ⊢
      simp only [phi, hz, ↓reduceDIte]
      exact (Classical.choose_spec (hz_mem z hz)).1
    · intro z1 hz1 z2 hz2 hEq
      rw [Finset.mem_coe] at hz1 hz2
      simp only [phi, hz1, hz2, ↓reduceDIte] at hEq
      have h1 := (Classical.choose_spec (hz_mem z1 hz1)).2
      have h2' := (Classical.choose_spec (hz_mem z2 hz2)).2
      have ho := congrArg SEdge.owner hEq
      rw [h1, h2'] at ho
      exact ho
  have hlow := le_trans hle_ew (filter_toFinset_card_le_sdeg (mkSLList G rank) w)
  omega

noncomputable def compMaxRank {V : Type} [Fintype V] [DecidableEq V]
    (rank : V → ℕ) (K : List (SEdge V)) : ℕ :=
  (Finset.univ.filter (fun w => @decide (InE K w) (Classical.propDecidable _))).sup rank

lemma rank_le_compMaxRank {V : Type} [Fintype V] [DecidableEq V]
    (rank : V → ℕ) {K : List (SEdge V)} {w : V} (hw : InE K w) :
    rank w ≤ compMaxRank rank K := by
  unfold compMaxRank
  refine Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩)
  simp [hw]

lemma exists_maxRank_vertex {V : Type} [Fintype V] [DecidableEq V]
    (rank : V → ℕ) {K : List (SEdge V)} (hne : ∃ u : V, InE K u) :
    ∃ w : V, InE K w ∧ rank w = compMaxRank rank K := by
  let S : Finset V := Finset.univ.filter (fun w => @decide (InE K w) (Classical.propDecidable _))
  have hSne : S.Nonempty := by
    rcases hne with ⟨u, hu⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [hu]⟩⟩
  obtain ⟨w, hwS, hweq⟩ := Finset.exists_mem_eq_sup S hSne rank
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hwS
  exact ⟨w, hwS, hweq.symm⟩

lemma mem_compOf_of_inE_endpoint {V : Type} (E : List (SEdge V)) (u0 : V)
    {e : SEdge V} (he : e ∈ E) (hor : InE (compOf E u0) e.u ∨ InE (compOf E u0) e.v) :
    e ∈ compOf E u0 := by
  have hreach_of_in : ∀ {z : V}, InE (compOf E u0) z → SReach E u0 z := by
    intro z ⟨e', he', hor'⟩
    simp only [compOf, List.mem_filter, decide_eq_true_eq] at he'
    rcases hor' with rfl | rfl
    · exact he'.2
    · exact Relation.ReflTransGen.tail he'.2 ⟨e', he'.1, Or.inl ⟨rfl, rfl⟩⟩
  have hreach_eu : SReach E u0 e.u := by
    rcases hor with hu | hv
    · exact hreach_of_in hu
    · exact Relation.ReflTransGen.tail (hreach_of_in hv) ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
  simp only [compOf, List.mem_filter, decide_eq_true_eq]
  exact ⟨he, hreach_eu⟩

lemma sdeg_compOf_eq {V : Type} [DecidableEq V] (E : List (SEdge V)) (u0 w : V)
    (hw : InE (compOf E u0) w) : sdeg (compOf E u0) w = sdeg E w := by
  let p : SEdge V → Bool := fun e => @decide (SReach E u0 e.u) (Classical.propDecidable _)
  have hperm : List.Perm (compOf E u0 ++ E.filter (fun e => !p e)) E := perm_of_filter p E
  have hs := hperm.length_eq
  have hsd : sdeg (compOf E u0) w + sdeg (E.filter (fun e => !p e)) w = sdeg E w := by
    rw [← sdeg_append]
    have : IsSEdgeReorient (compOf E u0 ++ E.filter (fun e => !p e)) E := List.Perm.map _ hperm
    exact this.sdeg_eq w
  have hrest0 : sdeg (E.filter (fun e => !p e)) w = 0 := by
    by_contra hpos
    obtain ⟨e, he, hor⟩ := (inE_iff_sdeg_pos (E.filter (fun e => !p e)) w).mpr (by omega)
    simp only [List.mem_filter, Bool.not_eq_true', p, decide_eq_false_iff_not] at he
    have he_in : e ∈ compOf E u0 := by
      refine mem_compOf_of_inE_endpoint E u0 he.1 ?_
      rcases hor with rfl | rfl
      · exact Or.inl hw
      · exact Or.inr hw
    simp only [compOf, List.mem_filter, decide_eq_true_eq] at he_in
    exact he.2 he_in.2
  omega

lemma exists_upward_pin_of_bad {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hinj : Function.Injective rank) (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    (u0 : V) (hu0 : InE (compOf (mkSLList G rank) u0) u0)
    (hall4 : ∀ w : V, InE (compOf (mkSLList G rank) u0) w → G.degree w = 4) :
    ∃ x : V, ∃ e ∈ compOf (mkSLList G rank) u0,
      compMaxRank rank (compOf (mkSLList G rank) u0) < rank x ∧
      (backNbrs G rank x).card = 2 ∧
      e.owner = x ∧ e.isSym = false ∧ ¬ InE (compOf (mkSLList G rank) u0) x := by
  let K := compOf (mkSLList G rank) u0
  obtain ⟨ws, hwsK, hwsMax⟩ := exists_maxRank_vertex rank ⟨u0, hu0⟩
  have hdeg4 : G.degree ws = 4 := hall4 ws hwsK
  let fwd : Finset V := (G.neighborFinset ws).filter (fun z => rank ws < rank z)
  have hfwd_pos : 0 < fwd.card := by
    have hunion : G.neighborFinset ws = backNbrs G rank ws ∪ fwd := by
      ext z
      simp only [Finset.mem_union, mem_neighborFinset, mem_backNbrs, fwd, Finset.mem_filter]
      constructor
      · intro hadj
        have hne : rank z ≠ rank ws := fun h => hadj.ne' (hinj h)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hadj, hlt⟩
        · exact Or.inr ⟨hadj, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint (backNbrs G rank ws) fwd := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [mem_backNbrs] at hz1
      simp only [fwd, Finset.mem_filter] at hz2
      omega
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have hb := hback ws
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hfwd_pos
  simp only [fwd, Finset.mem_filter, mem_neighborFinset] at hx
  have hx_notK : ¬ InE K x := by
    intro hxK
    have hle := rank_le_compMaxRank rank hxK
    rw [← hwsMax] at hle
    omega
  have hbw : ws ∈ backNbrs G rank x := (mem_backNbrs G rank x ws).mpr ⟨hx.1.symm, hx.2⟩
  have hx_back2 : (backNbrs G rank x).card = 2 := by
    have hpos : 1 ≤ (backNbrs G rank x).card := Finset.card_pos.mpr ⟨ws, hbw⟩
    have hle2 := hback x
    by_contra hne2
    have h1 : (backNbrs G rank x).card = 1 := by omega
    obtain ⟨ex, hex, _, _, hor, hsym1, _⟩ := mkSLList_edge_of_backNbr G rank hback hbw
    have hpair1 := (hsym1 h1).2
    have hexK : ex ∈ K := by
      refine mem_compOf_of_inE_endpoint (mkSLList G rank) u0 hex ?_
      rcases hpair1 with ⟨_, hv⟩ | ⟨_, hu⟩
      · rw [hv]; exact Or.inr hwsK
      · rw [hu]; exact Or.inl hwsK
    have hxK : InE K x := by
      rcases hpair1 with ⟨hu, _⟩ | ⟨hv, _⟩
      · exact ⟨ex, hexK, Or.inl hu⟩
      · exact ⟨ex, hexK, Or.inr hv⟩
    exact hx_notK hxK
  obtain ⟨ex, hex, hown, _, hor, _, hf2⟩ := mkSLList_edge_of_backNbr G rank hback hbw
  have hexK : ex ∈ K := by
    refine mem_compOf_of_inE_endpoint (mkSLList G rank) u0 hex ?_
    rcases hor with hu | hv
    · rw [hu]; exact Or.inl hwsK
    · rw [hv]; exact Or.inr hwsK
  exact ⟨x, ex, hexK, by rw [← hwsMax]; exact hx.2,
    hx_back2, hown, hf2 hx_back2, hx_notK⟩

lemma list_filter_filter_eq {α : Type} (p q : α → Bool) (L : List α) :
    (L.filter p).filter q = L.filter (fun a => p a && q a) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp [ih, hq]

lemma map_flipSym_eq_self {V : Type} [DecidableEq V] (M : Finset V) (L : List (SEdge V))
    (hno : ∀ e ∈ L, e.owner ∉ M) : L.map (flipSym M) = L := by
  induction L with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons]
    rw [ih (fun x hx => hno x (List.mem_cons_of_mem e hx))]
    congr 1
    simp [flipSym, hno e List.mem_cons_self]

lemma sReach_mono_sub {V : Type} {E1 E2 : List (SEdge V)}
    (hsub : ∀ e ∈ E1, e ∈ E2) {u w : V} (hr : SReach E1 u w) : SReach E2 u w := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail _ _ _ hst ihs =>
    rcases hst with ⟨ex, hex, horx⟩
    exact Relation.ReflTransGen.tail ihs ⟨ex, hsub ex hex, horx⟩

lemma not_sReach_of_closed_not_mem {V : Type}
    {E_sub E_all : List (SEdge V)}
    (hclosed : ∀ e ∈ E_all, InE E_sub e.u ∨ InE E_sub e.v → e ∈ E_sub)
    {v : V} (hv : InE E_sub v) {a : SEdge V} (ha : a ∈ E_all) (hna : a ∉ E_sub) :
    ¬ SReach E_all v a.u := by
  have aux : ∀ x y : V, SReach E_all x y → InE E_sub x → InE E_sub y := by
    intro x y hr
    induction hr with
    | refl => intro h; exact h
    | @tail y z _ hst ih =>
      intro hx
      have hy := ih hx
      rcases hst with ⟨ex, hex, horx⟩
      have hex_sub : ex ∈ E_sub := by
        refine hclosed ex hex ?_
        rcases horx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl hy; exact Or.inr hy]
      rcases horx with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨ex, hex_sub, Or.inr rfl⟩
      · exact ⟨ex, hex_sub, Or.inl rfl⟩
  intro hr
  exact hna (hclosed a ha (Or.inl (aux v a.u hr hv)))

lemma sReach_of_closed_sub {V : Type}
    {E_sub E_all : List (SEdge V)}
    (hclosed : ∀ e ∈ E_all, InE E_sub e.u ∨ InE E_sub e.v → e ∈ E_sub)
    {v w : V} (hv : InE E_sub v) (hr : SReach E_all v w) :
    SReach E_sub v w := by
  have aux : ∀ x y : V, SReach E_all x y → InE E_sub x → InE E_sub y ∧ SReach E_sub x y := by
    intro x y hr
    induction hr with
    | refl => intro hx; exact ⟨hx, Relation.ReflTransGen.refl⟩
    | @tail y z _ hst ih =>
      intro hx
      obtain ⟨hy, hxy⟩ := ih hx
      rcases hst with ⟨ex, hex, horx⟩
      have hex_sub : ex ∈ E_sub := by
        refine hclosed ex hex ?_
        rcases horx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Or.inl hy; exact Or.inr hy]
      have hz : InE E_sub z := by
        rcases horx with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ⟨ex, hex_sub, Or.inr rfl⟩
        · exact ⟨ex, hex_sub, Or.inl rfl⟩
      exact ⟨hz, Relation.ReflTransGen.tail hxy ⟨ex, hex_sub, horx⟩⟩
  exact (aux v w hr hv).2

lemma compOf_filter_eq {V : Type}
    {E_sub E_all : List (SEdge V)} {q : SEdge V → Bool}
    (hq : E_sub = E_all.filter q)
    (hclosed : ∀ e ∈ E_all, InE E_sub e.u ∨ InE E_sub e.v → e ∈ E_sub)
    {v : V} (hv : InE E_sub v) :
    compOf E_sub v = compOf E_all v := by
  have hsub : ∀ e ∈ E_sub, e ∈ E_all := by
    intro e he
    rw [hq, List.mem_filter] at he
    exact he.1
  have hlhs : compOf E_sub v =
      (E_all.filter q).filter (fun e : SEdge V => @decide (SReach E_sub v e.u) (Classical.propDecidable _)) := by
    show List.filter (fun e : SEdge V => @decide (SReach E_sub v e.u) (Classical.propDecidable _)) E_sub = _
    exact congrArg (fun L : List (SEdge V) =>
      L.filter (fun e : SEdge V => @decide (SReach E_sub v e.u) (Classical.propDecidable _))) hq
  rw [hlhs]
  unfold compOf
  refine filter_filter_eq_filter q
    (fun e => @decide (SReach E_sub v e.u) (Classical.propDecidable _))
    (fun e => @decide (SReach E_all v e.u) (Classical.propDecidable _)) E_all ?_ ?_
  · intro a ha hqa
    have hna : a ∉ E_sub := by
      rw [hq, List.mem_filter]
      simp [hqa]
    have hnreach : ¬ SReach E_all v a.u := not_sReach_of_closed_not_mem hclosed hv ha hna
    simp [hnreach]
  · intro a ha hqa
    by_cases hr_sub : SReach E_sub v a.u
    · have hr_all : SReach E_all v a.u := sReach_mono_sub hsub hr_sub
      simp [hr_sub, hr_all]
    · have hnr_all : ¬ SReach E_all v a.u := fun hr => hr_sub (sReach_of_closed_sub hclosed hv hr)
      simp [hr_sub, hnr_all]

lemma sdeg_filter_eq_of_closed {V : Type} [DecidableEq V]
    {E_sub E_all : List (SEdge V)} {q : SEdge V → Bool}
    (hq : E_sub = E_all.filter q)
    (hclosed : ∀ e ∈ E_all, InE E_sub e.u ∨ InE E_sub e.v → e ∈ E_sub)
    {w : V} (hw : InE E_sub w) :
    sdeg E_sub w = sdeg E_all w := by
  have hpr : List.Perm (E_sub ++ E_all.filter (fun e => !q e)) E_all := by
    rw [hq]
    exact perm_of_filter q E_all
  have hsd : sdeg E_sub w + sdeg (E_all.filter (fun e => !q e)) w = sdeg E_all w := by
    rw [← sdeg_append]
    have : IsSEdgeReorient (E_sub ++ E_all.filter (fun e => !q e)) E_all := List.Perm.map _ hpr
    exact this.sdeg_eq w
  have h0 : sdeg (E_all.filter (fun e => !q e)) w = 0 := by
    by_contra hpos
    obtain ⟨e, he, hor⟩ := (inE_iff_sdeg_pos (E_all.filter (fun e => !q e)) w).mpr (by omega)
    simp only [List.mem_filter, Bool.not_eq_true'] at he
    have her : e ∈ E_sub := by
      refine hclosed e he.1 ?_
      rcases hor with rfl | rfl <;> [exact Or.inl hw; exact Or.inr hw]
    rw [hq, List.mem_filter] at her
    simp [her.2] at he
  omega

lemma sdeg_filter_le {V : Type} [DecidableEq V]
    {E_sub E_all : List (SEdge V)} {q : SEdge V → Bool}
    (hq : E_sub = E_all.filter q) (w : V) :
    sdeg E_sub w ≤ sdeg E_all w := by
  have hpr : List.Perm (E_sub ++ E_all.filter (fun e => !q e)) E_all := by
    rw [hq]
    exact perm_of_filter q E_all
  have hsd : sdeg E_sub w + sdeg (E_all.filter (fun e => !q e)) w = sdeg E_all w := by
    rw [← sdeg_append]
    have : IsSEdgeReorient (E_sub ++ E_all.filter (fun e => !q e)) E_all := List.Perm.map _ hpr
    exact this.sdeg_eq w
  omega

lemma pinForestAux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hinj : Function.Injective rank) (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    (hΔ : ∀ v : V, G.degree v ≤ 4) :
    ∀ (k : ℕ) (E_rem : List (SEdge V)) (M_in : Finset V),
      E_rem.length ≤ k →
      (∃ q : SEdge V → Bool, E_rem = (mkSLList G rank).filter q) →
      (∀ e ∈ mkSLList G rank, InE E_rem e.u ∨ InE E_rem e.v → e ∈ E_rem) →
      (∀ x ∈ M_in, (backNbrs G rank x).card = 2) →
      (∀ x ∈ M_in, ∀ e ∈ E_rem, e.owner ≠ x) →
      ∃ M_out : Finset V, ∃ C : List (CSEdge V),
        M_in ⊆ M_out ∧
        (∀ x ∈ M_out, (backNbrs G rank x).card = 2) ∧
        (∀ x ∈ M_out, x ∉ M_in →
          (∃ e ∈ E_rem, e.owner = x) ∧
          (∃ w : V, InE E_rem w ∧ compMaxRank rank (compOf E_rem w) < rank x)) ∧
        IsColoredOf C (E_rem.map (flipSym M_out)) ∧
        (∀ w : V,
          ((w ∉ M_out ∨ G.degree w < 4) →
            (-1 ≤ sbal C w ∧ sbal C w ≤ 1) ∨ (G.degree w < 4 ∧ -2 ≤ sbal C w ∧ sbal C w ≤ 2)) ∧
          ((w ∈ M_out ∧ G.degree w = 4 ∧ InE E_rem w) → sbal C w = 2 ∨ sbal C w = -2)) ∧
        (∀ c ∈ C, c.owner ∈ M_out → cntCol C c.owner c.cu = 0) := by
  intro k
  induction k with
  | zero =>
    intro E_rem M_in hlen _ _ hMb _
    have hnil : E_rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    refine ⟨M_in, [], Finset.Subset.rfl, hMb, fun _ hx hnx => False.elim (hnx hx),
      IsSEdgeReorient.refl [], fun w => ⟨fun _ => Or.inl (by simp), fun ⟨_, _, h⟩ => ?_⟩,
      fun _ hc => by simp at hc⟩
    rcases h with ⟨e, he, _⟩
    simp at he
  | succ k ih =>
    intro E_rem M_in hlen ⟨q, hEq_filt⟩ hclosed hMb hMno
    by_cases hnil : E_rem = []
    · subst hnil
      refine ⟨M_in, [], Finset.Subset.rfl, hMb, fun _ hx hnx => False.elim (hnx hx),
        IsSEdgeReorient.refl [], fun w => ⟨fun _ => Or.inl (by simp), fun ⟨_, _, h⟩ => ?_⟩,
        fun _ hc => by simp at hc⟩
      rcases h with ⟨e, he, _⟩
      simp at he
    · let E_all := mkSLList G rank
      have hnd_all : (E_all.map SEdge.owner).Nodup := by
        dsimp only [E_all]
        rw [map_owner_mkSLList]
        exact mkLList_nodup_fst G rank hback
      have hnd_rem : (E_rem.map SEdge.owner).Nodup := by
        rw [hEq_filt]
        exact hnd_all.sublist ((List.filter_sublist).map SEdge.owner)
      have hsub_all : ∀ e ∈ E_rem, e ∈ E_all := by
        intro e he
        rw [hEq_filt, List.mem_filter] at he
        exact he.1
      have hne_all : ∀ e ∈ E_all, e.u ≠ e.v := mkSLList_no_self G rank hback
      have hne_rem : ∀ e ∈ E_rem, e.u ≠ e.v := fun e he => hne_all e (hsub_all e he)
      obtain ⟨e_some, he_some⟩ := List.exists_mem_of_ne_nil E_rem hnil
      let S_in : Finset V := Finset.univ.filter (fun v => @decide (InE E_rem v) (Classical.propDecidable _))
      have hSne : S_in.Nonempty :=
        ⟨e_some.u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          @decide_eq_true _ (Classical.propDecidable _) ⟨e_some, he_some, Or.inl rfl⟩⟩⟩
      obtain ⟨u0, hu0S, hu0_min⟩ :=
        Finset.exists_min_image S_in (fun v => compMaxRank rank (compOf E_rem v)) hSne
      have hu0_in : InE E_rem u0 := by
        simp only [S_in, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu0S
        exact hu0S
      let E1 := compOf E_rem u0
      let p1 : SEdge V → Bool := fun e => @decide (SReach E_rem u0 e.u) (Classical.propDecidable _)
      let E2 := E_rem.filter (fun e => !p1 e)
      have hperm : List.Perm (E1 ++ E2) E_rem := perm_of_filter p1 E_rem
      have hcomp_eq : ∀ {v : V}, InE E_rem v → compOf E_rem v = compOf E_all v :=
        fun hv => compOf_filter_eq hEq_filt hclosed hv
      have hE1_all : E1 = compOf E_all u0 := hcomp_eq hu0_in
      have hdisj_reach : ∀ {e : SEdge V} {w : V}, e ∈ E_rem → (e.u = w ∨ e.v = w) →
          (SReach E_rem u0 e.u ↔ SReach E_rem u0 w) := by
        intro e w he hor
        rcases hor with hu | hv
        · rw [hu]
        · constructor
          · intro h; rw [← hv]; exact Relation.ReflTransGen.tail h ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
          · intro h; rw [← hv] at h; exact Relation.ReflTransGen.tail h ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
      have hE1_char : ∀ {e : SEdge V}, e ∈ E1 ↔ e ∈ E_rem ∧ SReach E_rem u0 e.u := by
        intro e; simp [E1, compOf]
      have hE2_char : ∀ {e : SEdge V}, e ∈ E2 ↔ e ∈ E_rem ∧ ¬ SReach E_rem u0 e.u := by
        intro e; simp [E2, p1]
      have hdisj_vert : ∀ w : V, InE E1 w → InE E2 w → False := by
        rintro w ⟨e1, he1, hor1⟩ ⟨e2, he2, hor2⟩
        rw [hE1_char] at he1
        rw [hE2_char] at he2
        have hr1 := (hdisj_reach he1.1 hor1).mp he1.2
        have hr2 := (hdisj_reach he2.1 hor2).mpr hr1
        exact he2.2 hr2
      have hE1_ne : ∃ e1, e1 ∈ E1 := by
        rcases hu0_in with ⟨eu, heu, horu⟩
        have hr : SReach E_rem u0 eu.u := (hdisj_reach heu horu).mpr Relation.ReflTransGen.refl
        exact ⟨eu, hE1_char.mpr ⟨heu, hr⟩⟩
      have hu0_E1 : InE E1 u0 := by
        rcases hu0_in with ⟨eu, heu, horu⟩
        have hr : SReach E_rem u0 eu.u := (hdisj_reach heu horu).mpr Relation.ReflTransGen.refl
        exact ⟨eu, hE1_char.mpr ⟨heu, hr⟩, horu⟩
      have hE2_lt : E2.length ≤ k := by
        have hsum : E1.length + E2.length = E_rem.length := by
          simpa [List.length_append] using hperm.length_eq
        rcases hE1_ne with ⟨e1, he1⟩
        have h1_pos : 0 < E1.length := List.length_pos_of_mem he1
        omega
      have hconn1 : SConnected E1 := by
        intro a b ⟨ea, hea, hora⟩ ⟨eb, heb, horb⟩
        rw [hE1_char] at hea heb
        have ha : SReach E_rem u0 a := (hdisj_reach hea.1 hora).mp hea.2
        have hb : SReach E_rem u0 b := (hdisj_reach heb.1 horb).mp heb.2
        have hstay : ∀ {x y : V}, SReach E_rem x y → SReach E_rem u0 x → SReach E1 x y := by
          intro x y hr hx
          induction hr using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | @head a' b' hab _ ihs =>
            rcases hab with ⟨e, he, hor⟩
            have ha_e : SReach E_rem u0 e.u := by
              rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hx
              · exact (hdisj_reach he (Or.inr rfl)).mpr hx
            have hb' : SReach E_rem u0 b' := Relation.ReflTransGen.tail hx ⟨e, he, hor⟩
            exact Relation.ReflTransGen.head ⟨e, hE1_char.mpr ⟨he, ha_e⟩, hor⟩ (ihs hb')
        exact Relation.ReflTransGen.trans (sReach_symm (hstay ha Relation.ReflTransGen.refl))
          (hstay hb Relation.ReflTransGen.refl)
      have hE2_filt : ∃ q2 : SEdge V → Bool, E2 = E_all.filter q2 := by
        dsimp only [E2]
        rw [hEq_filt, list_filter_filter_eq]
        exact ⟨_, rfl⟩
      have hE2_closed : ∀ e ∈ E_all, InE E2 e.u ∨ InE E2 e.v → e ∈ E2 := by
        intro e he hor
        have he_rem : e ∈ E_rem := by
          refine hclosed e he ?_
          rcases hor with ⟨e2, he2, hor2⟩ | ⟨e2, he2, hor2⟩
          · exact Or.inl ⟨e2, (hE2_char.mp he2).1, hor2⟩
          · exact Or.inr ⟨e2, (hE2_char.mp he2).1, hor2⟩
        by_cases hp1 : p1 e
        · exfalso
          have he1 : e ∈ E1 := hE1_char.mpr ⟨he_rem, by simpa [p1] using hp1⟩
          rcases hor with hu | hv
          · exact hdisj_vert e.u ⟨e, he1, Or.inl rfl⟩ hu
          · exact hdisj_vert e.v ⟨e, he1, Or.inr rfl⟩ hv
        · exact hE2_char.mpr ⟨he_rem, by simpa [p1] using hp1⟩
      have hE2_comp : ∀ {v : V}, InE E2 v → compOf E2 v = compOf E_rem v := by
        intro v hv
        have hv_rem : InE E_rem v := by
          rcases hv with ⟨e, he, hor⟩
          exact ⟨e, (hE2_char.mp he).1, hor⟩
        rcases hE2_filt with ⟨q2, hq2⟩
        rw [compOf_filter_eq hq2 hE2_closed hv, hcomp_eq hv_rem]
      let pinCnt :=
        (Finset.univ.filter (fun w => @decide (InE E1 w) (Classical.propDecidable _) ∧
          w ∈ M_in ∧ G.degree w = 4)).card
      have hM_E1_symF : ∀ e ∈ E1, e.owner ∈ M_in → e.isSym = false := by
        intro e he hmx
        exact False.elim (hMno e.owner hmx e (hE1_char.mp he).1 rfl)
      have hex_dec :
          ((∀ w : V, InE E1 w → G.degree w = 4) ∧ (symCount E1 + pinCnt) % 2 = 1) ∨
          ((∃ w : V, InE E1 w ∧ G.degree w < 4) ∨ (symCount E1 + pinCnt) % 2 = 0) := by
        by_cases h4 : ∀ w : V, InE E1 w → G.degree w = 4
        · by_cases hodd : (symCount E1 + pinCnt) % 2 = 1
          · exact Or.inl ⟨h4, hodd⟩
          · exact Or.inr (Or.inr (by omega))
        · push Not at h4
          rcases h4 with ⟨w, hw, hnw⟩
          have hle4 := hΔ w
          exact Or.inr (Or.inl ⟨w, hw, by omega⟩)
      have hpin_choice : ∃ M_mid : Finset V, ∃ pinned : Option V,
          (∀ x : V, x ∈ M_mid ↔ x ∈ M_in ∨ pinned = some x) ∧
          M_in ⊆ M_mid ∧
          (∀ x ∈ M_mid, (backNbrs G rank x).card = 2) ∧
          (∀ xp : V, pinned = some xp →
            xp ∉ M_in ∧
            ∃ e ∈ E1, e.owner = xp ∧ e.isSym = false ∧
              compMaxRank rank E1 < rank xp ∧ ¬ InE E1 xp) ∧
          (∀ x ∈ M_mid, ∀ e ∈ E2, e.owner ≠ x) ∧
          ((∃ w : V, InE E1 w ∧ G.degree w < 4) ∨
            (symCount (E1.map (flipSym M_mid)) + pinCnt) % 2 = 0) := by
        rcases hex_dec with ⟨hall4, hodd1⟩ | hnotbad
        · have hu0_all : InE (compOf E_all u0) u0 := hE1_all ▸ hu0_E1
          have hall4_all : ∀ w : V, InE (compOf E_all u0) w → G.degree w = 4 :=
            fun w hw => hall4 w (hE1_all ▸ hw)
          obtain ⟨xp, ep, hepK, hlt_xp, hbk_xp, hown_xp, hsym_xp, hnotK_xp⟩ :=
            exists_upward_pin_of_bad G rank hinj hback u0 hu0_all hall4_all
          have hep1 : ep ∈ E1 := hE1_all.symm ▸ hepK
          have hlt_xp1 : compMaxRank rank E1 < rank xp := hE1_all.symm ▸ hlt_xp
          have hnot1 : ¬ InE E1 xp := hE1_all.symm ▸ hnotK_xp
          have hxp_not_in : xp ∉ M_in := by
            intro hmem
            exact hMno xp hmem ep (hE1_char.mp hep1).1 hown_xp
          let M_mid := insert xp M_in
          have hnodup1 : (E1.map SEdge.owner).Nodup :=
            hnd_rem.sublist (List.filter_sublist.map SEdge.owner)
          have hsym_eq : symCount (E1.map (flipSym M_mid)) = symCount E1 + 1 := by
            have hff : ∀ e ∈ E1, e.owner ∈ M_mid → e.isSym = false := by
              intro e he hmem
              rcases Finset.mem_insert.mp hmem with rfl | hm
              · have heq := eq_of_nodup_map SEdge.owner hnodup1 he hep1 hown_xp.symm
                rw [heq]
                exact hsym_xp
              · exact False.elim (hMno e.owner hm e (hE1_char.mp he).1 rfl)
            rw [symCount_map_flipSym M_mid E1 hff]
            have hfilt_len : (E1.filter (fun e => decide (e.owner ∈ M_mid))).length = 1 := by
              have hin1 : ∀ e ∈ E1, decide (e.owner ∈ M_mid) = true ↔ e = ep := by
                intro e he
                simp only [decide_eq_true_eq, M_mid, Finset.mem_insert]
                constructor
                · rintro (ho | hm)
                  · exact eq_of_nodup_map SEdge.owner hnodup1 he hep1 (ho.trans hown_xp.symm)
                  · exact False.elim (hMno e.owner hm e (hE1_char.mp he).1 rfl)
                · rintro rfl; exact Or.inl hown_xp
              have hperm_ep : List.Perm (E1.filter (fun e => decide (e.owner ∈ M_mid))) [ep] := by
                refine List.perm_of_nodup_nodup_toFinset_eq ?_ (by simp) ?_
                · exact (List.Nodup.of_map SEdge.owner hnodup1).filter _
                · ext e
                  simp only [List.mem_toFinset, List.mem_filter, List.mem_singleton]
                  constructor
                  · rintro ⟨he, hdec⟩; exact (hin1 e he).mp hdec
                  · rintro heq; rw [heq]; exact ⟨hep1, (hin1 ep hep1).mpr rfl⟩
              simpa using hperm_ep.length_eq
            rw [hfilt_len]
          refine ⟨M_mid, some xp, ?_, Finset.subset_insert xp M_in, ?_, ?_, ?_, Or.inr (by rw [hsym_eq]; omega)⟩
          · intro x; simp [M_mid, Finset.mem_insert, or_comm, eq_comm]
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hm
            · exact hbk_xp
            · exact hMb x hm
          · intro y hy
            have hy_eq : y = xp := Option.some.inj hy.symm
            subst hy_eq
            exact ⟨hxp_not_in, ep, hep1, hown_xp, hsym_xp, hlt_xp1, hnot1⟩
          · intro x hx e he2
            rcases Finset.mem_insert.mp hx with rfl | hm
            · intro hown2
              have he1_in : ep ∈ E_rem := (hE1_char.mp hep1).1
              have he2_in : e ∈ E_rem := (hE2_char.mp he2).1
              have heq_e : e = ep := eq_of_nodup_map SEdge.owner hnd_rem he2_in he1_in (hown2.trans hown_xp.symm)
              rw [heq_e] at he2
              exact (hE2_char.mp he2).2 (hE1_char.mp hep1).2
            · exact hMno x hm e (hE2_char.mp he2).1
        · have hno1 : ∀ e ∈ E1, e.owner ∉ M_in := fun e he hm => hMno e.owner hm e (hE1_char.mp he).1 rfl
          have hfl_id : E1.map (flipSym M_in) = E1 := map_flipSym_eq_self M_in E1 hno1
          refine ⟨M_in, none, ?_, Finset.Subset.rfl, hMb, fun _ h => by simp at h,
            fun x hx e he2 => hMno x hx e (hE2_char.mp he2).1, ?_⟩
          · intro x; simp
          · rcases hnotbad with hlow | hev
            · exact Or.inl hlow
            · right; rw [hfl_id]; exact hev
      obtain ⟨M_mid, pinned, hMid_spec, hIn_mid, hMid_back, hMid_pin, hMid_no2, hMid_cond⟩ := hpin_choice
      have hMid_loc : ∀ x ∈ M_mid, x ∉ M_in →
          (∃ e ∈ E_rem, e.owner = x) ∧
          (∃ w : V, InE E_rem w ∧ compMaxRank rank (compOf E_rem w) < rank x) := by
        intro x hx hnx
        have hp : pinned = some x := by
          rcases (hMid_spec x).mp hx with hm | hp
          · exact False.elim (hnx hm)
          · exact hp
        obtain ⟨_, ep, hep1, hown_xp, _, hlt_xp1, _⟩ := hMid_pin x hp
        exact ⟨⟨ep, (hE1_char.mp hep1).1, hown_xp⟩, ⟨u0, hu0_in, hlt_xp1⟩⟩
      obtain ⟨M_out, C2, hMid_out, hOut_back, hOut_loc, hC2_col, hC2_bal, hC2_cnt⟩ :=
        ih E2 M_mid hE2_lt hE2_filt hE2_closed hMid_back hMid_no2
      have hOut_not_E1 : ∀ x ∈ M_out, x ∉ M_mid → ¬ InE E1 x := by
        intro x hx hnx hxE1
        obtain ⟨_, w, hw2, hlt_w⟩ := hOut_loc x hx hnx
        have hw_rem : InE E_rem w := by
          rcases hw2 with ⟨e, he, hor⟩
          exact ⟨e, (hE2_char.mp he).1, hor⟩
        have hwS : w ∈ S_in := by
          simp only [S_in, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          exact hw_rem
        have hmin_le : compMaxRank rank E1 ≤ compMaxRank rank (compOf E_rem w) :=
          hu0_min w hwS
        rw [hE2_comp hw2] at hlt_w
        have hle_max := rank_le_compMaxRank rank hxE1
        omega
      have hOut_no_own_E1 : ∀ x ∈ M_out, x ∉ M_mid → ∀ e ∈ E1, e.owner ≠ x := by
        intro x hx hnx e he1 hown
        obtain ⟨⟨e2, he2, hown2⟩, _⟩ := hOut_loc x hx hnx
        have heq : e = e2 := eq_of_nodup_map SEdge.owner hnd_rem
          (hE1_char.mp he1).1 (hE2_char.mp he2).1 (hown.trans hown2.symm)
        rw [heq] at he1
        exact (hE2_char.mp he2).2 (hE1_char.mp he1).2
      have hE1_map_eq : E1.map (flipSym M_out) = E1.map (flipSym M_mid) := by
        refine map_flipSym_congr M_out M_mid E1 fun e he1 => ?_
        constructor
        · intro ho
          by_cases hm : e.owner ∈ M_mid
          · exact hm
          · exact False.elim (hOut_no_own_E1 e.owner ho hm e he1 rfl)
        · intro hm; exact hMid_out hm
      let E1f := E1.map (flipSym M_mid)
      let isPin1 : V → Bool := fun w =>
        @decide (InE E1 w) (Classical.propDecidable _) && decide (w ∈ M_in ∧ G.degree w = 4)
      have hisPin1_iff : ∀ w : V, isPin1 w = true ↔ InE E1 w ∧ w ∈ M_in ∧ G.degree w = 4 := by
        intro w
        simp [isPin1]
      have hpin1_spec : ∀ w : V, isPin1 w = true →
          InE E1f w ∧ sdeg E1f w = 2 ∧ ¬ (G.degree w < 4) := by
        intro w hpw
        obtain ⟨hw1, hwm, hdeg4⟩ := (hisPin1_iff w).mp hpw
        have hw_rem : InE E_rem w := by
          rcases hw1 with ⟨e1, he1, hor1⟩
          exact ⟨e1, (hE1_char.mp he1).1, hor1⟩
        have hsdeg_rem : sdeg E_rem w = sdeg E_all w :=
          sdeg_filter_eq_of_closed hEq_filt hclosed hw_rem
        have hsdeg1 : sdeg E1 w = sdeg E_all w := by
          have := sdeg_compOf_eq E_rem u0 w hw1
          change sdeg E1 w = sdeg E_rem w at this
          omega
        have hsd2 : sdeg E1f w = 2 := by
          dsimp only [E1f]
          rw [sdeg_map_flipSym, hsdeg1, sdeg_mkSLList_of_back2 G rank hinj hback w (hMb w hwm), hdeg4]
        exact ⟨(inE_map_flipSym M_mid E1 w).mpr hw1, hsd2, by omega⟩
      have hpinCnt_eq : pinVerts isPin1 E1f = pinCnt := by
        unfold pinVerts
        dsimp only [pinCnt, E1f]
        congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          decide_eq_true_eq, hisPin1_iff, inE_map_flipSym]
        constructor
        · rintro ⟨hw1, _, hwm, hd4⟩; exact ⟨hw1, hwm, hd4⟩
        · rintro ⟨hw1, hwm, hd4⟩; exact ⟨hw1, hw1, hwm, hd4⟩
      have hcond1 : (∃ w : V, InE E1f w ∧ G.degree w < 4) ∨
          (∃ w : V, sdeg E1f w % 2 = 1) ∨
          (symCount E1f + pinVerts isPin1 E1f) % 2 = 0 := by
        rcases hMid_cond with ⟨w, hw1, hlt4⟩ | hev
        · exact Or.inl ⟨w, (inE_map_flipSym M_mid E1 w).mpr hw1, hlt4⟩
        · right; right; rw [hpinCnt_eq]; exact hev
      obtain ⟨C1_0, hC1_0_col, hC1_0_bal⟩ :=
        exists_pinned_signed_balance_connected isPin1 (fun w => G.degree w < 4) E1f
          ((sConnected_map_flipSym M_mid E1).mpr hconn1) hpin1_spec hcond1
      have hC1_choice : ∃ C1 : List (CSEdge V),
          IsColoredOf C1 (E1.map (flipSym M_mid)) ∧
          (∀ w : V,
            (isPin1 w = false → (-1 ≤ sbal C1 w ∧ sbal C1 w ≤ 1) ∨ (G.degree w < 4 ∧ -2 ≤ sbal C1 w ∧ sbal C1 w ≤ 2)) ∧
            (isPin1 w = true → sbal C1 w = 2 ∨ sbal C1 w = -2)) ∧
          (∀ c ∈ C1, c.owner ∈ M_out → ¬ InE E1 c.owner ∧ cntCol C2 c.owner c.cu = 0) := by
        cases hpinned : pinned with
        | some xp =>
          obtain ⟨_, ep, hep1, hown_xp, _, _, hnot1⟩ := hMid_pin xp hpinned
          have hxp_mid : xp ∈ M_mid := (hMid_spec xp).mpr (Or.inr hpinned)
          have hep_f : flipSym M_mid ep ∈ E1f := List.mem_map_of_mem hep1
          obtain ⟨se, hse_m, hown_se, _, _⟩ := hC1_0_col.mem_symm hep_f
          rw [List.mem_map] at hse_m
          rcases hse_m with ⟨ce_p, hce_p, rfl⟩
          simp only [CSEdge.toSEdge, flipSym_owner] at hown_se
          have hown_cep : ce_p.owner = xp := hown_se.symm.trans hown_xp
          have hcnt_zero_or : cntCol C2 xp true = 0 ∨ cntCol C2 xp false = 0 := by
            have hneC2 : ∀ c ∈ C2, c.u ≠ c.v := by
              have hno2 := hC2_col.no_self (fun e he => by
                rw [List.mem_map] at he
                rcases he with ⟨e0, he0, rfl⟩
                exact hne_rem e0 (hE2_char.mp he0).1)
              intro c hc
              exact hno2 c.toSEdge (List.mem_map_of_mem hc)
            obtain ⟨hsum2, hbal2⟩ := cntCol_sbal_cdeg C2 xp hneC2
            have hcdeg2_le : cdeg C2 xp ≤ G.degree xp - 2 := by
              unfold cdeg
              rw [hC2_col.sdeg_eq xp, sdeg_map_flipSym]
              rcases hE2_filt with ⟨q2, hq2⟩
              have hs_le : sdeg E2 xp ≤ sdeg E_all xp := sdeg_filter_le hq2 xp
              have hle_all := degL_mkLList_le G rank hinj hback xp
              have hbk2 : (backNbrs G rank xp).card = 2 := hMid_back xp hxp_mid
              rw [← sdeg_map_leToSEdge] at hle_all
              change sdeg E_all xp ≤ _ at hle_all
              simp only [hbk2, ↓reduceIte] at hle_all
              omega
            by_cases hxp_in2 : InE E2 xp
            · by_cases hdeg4 : G.degree xp = 4
              · have hbal2_xp := (hC2_bal xp).2 ⟨hMid_out hxp_mid, hdeg4, hxp_in2⟩
                omega
              · have hle3 : G.degree xp ≤ 3 := by have := hΔ xp; omega
                omega
            · have hc2_0 : cdeg C2 xp = 0 := (cdeg_zero_of_not_inE hC2_col ((inE_map_flipSym M_out E2 xp).not.mpr hxp_in2)).1
              omega
          have hnodup_C10 : (C1_0.map CSEdge.owner).Nodup := by
            refine IsColoredOf.nodup_owner hC1_0_col ?_
            have hnodup1 : (E1.map SEdge.owner).Nodup :=
              hnd_rem.sublist (List.filter_sublist.map SEdge.owner)
            dsimp only [E1f]
            rw [List.map_map]
            simpa [Function.comp_def] using hnodup1
          have h_any_c : ∀ C' : List (CSEdge V), IsColoredOf C' (E1.map (flipSym M_mid)) →
              (∀ c ∈ C', c.owner ∈ M_out → c.owner = xp) := by
            intro C' hC' c hc hcm
            have hm_se : c.toSEdge ∈ C'.map CSEdge.toSEdge := List.mem_map_of_mem hc
            obtain ⟨e', he', hown', _, _⟩ := hC'.mem_pair hm_se
            rw [List.mem_map] at he'
            rcases he' with ⟨e, he1, rfl⟩
            simp only [CSEdge.toSEdge, flipSym_owner] at hown'
            have he_m : e.owner ∈ M_out := hown' ▸ hcm
            by_cases hmm : e.owner ∈ M_mid
            · rcases (hMid_spec e.owner).mp hmm with hinm | hsome
              · exact False.elim (hMno e.owner hinm e (hE1_char.mp he1).1 rfl)
              · rw [hpinned] at hsome
                exact hown' ▸ (Option.some.inj hsome).symm
            · exact False.elim (hOut_no_own_E1 e.owner he_m hmm e he1 rfl)
          by_cases hneed : cntCol C2 xp ce_p.cu = 0
          · refine ⟨C1_0, hC1_0_col, hC1_0_bal, ?_⟩
            intro c hc hcm
            have hce_xp : c.owner = xp := h_any_c C1_0 hC1_0_col c hc hcm
            have heq : c = ce_p := eq_of_nodup_map CSEdge.owner hnodup_C10 hc hce_p (hce_xp.trans hown_cep.symm)
            refine ⟨hce_xp ▸ hnot1, ?_⟩
            rw [heq, hown_cep]
            exact hneed
          · have hflip_ok : cntCol C2 xp (!ce_p.cu) = 0 := by
              cases hcu : ce_p.cu <;> simp only [hcu, Bool.not_false, Bool.not_true] at hneed ⊢ <;>
                rcases hcnt_zero_or with h | h <;> omega
            refine ⟨C1_0.map negCSEdge, isColoredOf_negCSEdge hC1_0_col, fun w => ?_, ?_⟩
            · have hb0 := hC1_0_bal w
              rw [sbal_map_negCSEdge]
              constructor
              · intro hpf
                rcases hb0.1 hpf with ⟨h1, h2⟩ | ⟨hP, h1, h2⟩
                · left; omega
                · right; refine ⟨hP, by omega, by omega⟩
              · intro hpt
                rcases hb0.2 hpt with h2 | h2 <;> omega
            · intro c hc hcm
              have hC1f_col := isColoredOf_negCSEdge hC1_0_col
              have hce_xp : c.owner = xp := h_any_c _ hC1f_col c hc hcm
              rw [List.mem_map] at hc
              rcases hc with ⟨c0, hc0, rfl⟩
              simp only [negCSEdge_owner, negCSEdge_cu] at hce_xp ⊢
              have heq : c0 = ce_p := eq_of_nodup_map CSEdge.owner hnodup_C10 hc0 hce_p (hce_xp.trans hown_cep.symm)
              refine ⟨hce_xp ▸ hnot1, ?_⟩
              rw [heq, hown_cep]
              exact hflip_ok
        | none =>
          refine ⟨C1_0, hC1_0_col, hC1_0_bal, ?_⟩
          intro c hc hcm
          exfalso
          have hm_se : c.toSEdge ∈ C1_0.map CSEdge.toSEdge := List.mem_map_of_mem hc
          obtain ⟨e', he', hown', _, _⟩ := hC1_0_col.mem_pair hm_se
          rw [List.mem_map] at he'
          rcases he' with ⟨e, he1, rfl⟩
          simp only [CSEdge.toSEdge, flipSym_owner] at hown'
          have he_m : e.owner ∈ M_out := hown' ▸ hcm
          by_cases hmm : e.owner ∈ M_mid
          · rcases (hMid_spec e.owner).mp hmm with hinm | hsome
            · exact hMno e.owner hinm e (hE1_char.mp he1).1 rfl
            · simp [hpinned] at hsome
          · exact hOut_no_own_E1 e.owner he_m hmm e he1 rfl
      obtain ⟨C1, hC1_col, hC1_bal, hC1_cnt⟩ := hC1_choice
      refine ⟨M_out, C1 ++ C2, Finset.Subset.trans hIn_mid hMid_out, hOut_back, ?_, ?_, ?_, ?_⟩
      · intro x hx hnx
        by_cases hm : x ∈ M_mid
        · exact hMid_loc x hm hnx
        · obtain ⟨⟨e2, he2, hown2⟩, ⟨w, hw2, hlt_w⟩⟩ := hOut_loc x hx hm
          exact ⟨⟨e2, (hE2_char.mp he2).1, hown2⟩,
            ⟨w, by rcases hw2 with ⟨ew, hew, horw⟩; exact ⟨ew, (hE2_char.mp hew).1, horw⟩,
              by rw [← hE2_comp hw2]; exact hlt_w⟩⟩
      · have hre_perm : List.Perm ((E1 ++ E2).map (flipSym M_out)) (E_rem.map (flipSym M_out)) :=
          List.Perm.map _ hperm
        have h1' : IsColoredOf C1 (E1.map (flipSym M_out)) := by
          rw [hE1_map_eq]
          exact hC1_col
        have hre_or : IsSEdgeReorient ((E1 ++ E2).map (flipSym M_out)) (E_rem.map (flipSym M_out)) :=
          List.Perm.map _ hre_perm
        unfold IsColoredOf
        rw [List.map_append]
        rw [List.map_append] at hre_or
        exact (h1'.append hC2_col).trans hre_or
      · intro w
        rw [sbal_append]
        have hs1_0 : ¬ InE E1 w → sbal C1 w = 0 := fun h =>
          (cdeg_zero_of_not_inE hC1_col ((inE_map_flipSym M_mid E1 w).not.mpr h)).2.1
        have hs2_0 : ¬ InE E2 w → sbal C2 w = 0 := fun h =>
          (cdeg_zero_of_not_inE hC2_col ((inE_map_flipSym M_out E2 w).not.mpr h)).2.1
        by_cases hw1 : InE E1 w
        · have hnw2 : ¬ InE E2 w := fun hw2 => hdisj_vert w hw1 hw2
          rw [hs2_0 hnw2, add_zero]
          have hw_mid_iff : w ∈ M_out ↔ w ∈ M_in := by
            constructor
            · intro hwo
              by_cases hwm : w ∈ M_mid
              · rcases (hMid_spec w).mp hwm with hin | hsome
                · exact hin
                · obtain ⟨_, _, _, _, _, _, hnot1⟩ := hMid_pin w hsome
                  exact False.elim (hnot1 hw1)
              · exact False.elim (hOut_not_E1 w hwo hwm hw1)
            · intro hwi; exact hMid_out (hIn_mid hwi)
          constructor
          · intro hor
            have hpf : isPin1 w = false := by
              by_contra hpt
              have hpt' : isPin1 w = true := by
                cases h : isPin1 w
                · exact False.elim (hpt h)
                · rfl
              obtain ⟨_, hwi, hd4⟩ := (hisPin1_iff w).mp hpt'
              rcases hor with hno | hlt4
              · exact hno (hw_mid_iff.mpr hwi)
              · omega
            exact (hC1_bal w).1 hpf
          · intro ⟨hwo, hd4, _⟩
            have hpt : isPin1 w = true := (hisPin1_iff w).mpr ⟨hw1, hw_mid_iff.mp hwo, hd4⟩
            exact (hC1_bal w).2 hpt
        · rw [hs1_0 hw1, zero_add]
          constructor
          · intro hor
            exact (hC2_bal w).1 hor
          · intro ⟨hwo, hd4, hwrem⟩
            have hw2 : InE E2 w := by
              rcases hwrem with ⟨ew, hew, horw⟩
              have hm12 : ew ∈ E1 ++ E2 := hperm.mem_iff.mpr hew
              rw [List.mem_append] at hm12
              rcases hm12 with he1 | he2
              · exact False.elim (hw1 ⟨ew, he1, horw⟩)
              · exact ⟨ew, he2, horw⟩
            exact (hC2_bal w).2 ⟨hwo, hd4, hw2⟩
      · intro c hc hcm
        rw [cntCol_append]
        rw [List.mem_append] at hc
        rcases hc with hc1 | hc2
        · obtain ⟨hnot1, hcnt2⟩ := hC1_cnt c hc1 hcm
          have hcnt1 := (cdeg_zero_of_not_inE hC1_col ((inE_map_flipSym M_mid E1 c.owner).not.mpr hnot1)).2.2 c.cu
          omega
        · have hm_se : c.toSEdge ∈ C2.map CSEdge.toSEdge := List.mem_map_of_mem hc2
          obtain ⟨e', he', hown', _, _⟩ := hC2_col.mem_pair hm_se
          rw [List.mem_map] at he'
          rcases he' with ⟨e2, he2, rfl⟩
          simp only [CSEdge.toSEdge, flipSym_owner] at hown'
          have hnmid : c.owner ∉ M_mid := fun hm =>
            hMid_no2 c.owner hm e2 he2 hown'.symm
          have hnot1 : ¬ InE E1 c.owner := hOut_not_E1 c.owner hcm hnmid
          have hcnt1 := (cdeg_zero_of_not_inE hC1_col ((inE_map_flipSym M_mid E1 c.owner).not.mpr hnot1)).2.2 c.cu
          have hcnt2 := hC2_cnt c hc2 hcm
          omega

end PinForestConstruction

section PinForestGraphBridge

lemma cdeg_of_colored_flipSym {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) (M : Finset V)
    {C : List (CSEdge V)} (hcol : IsColoredOf C ((mkSLList G rank).map (flipSym M))) (w : V) :
    cdeg C w = degL (mkLList G rank) w := by
  unfold cdeg
  rw [hcol.sdeg_eq w, sdeg_map_flipSym, mkSLList, sdeg_map_leToSEdge]

lemma cedge_spec_of_flipSym {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) (M : Finset V)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    {C : List (CSEdge V)} (hcol : IsColoredOf C ((mkSLList G rank).map (flipSym M)))
    {x y : V} (hy : y ∈ backNbrs G rank x) :
    ∃ c ∈ C, c.owner = x ∧ c.u ≠ c.v ∧
      (((c.u = x ∧ backNbrs G rank x = {c.v} ∧ c.isSym = true) ∨
        (c.v = x ∧ backNbrs G rank x = {c.u} ∧ c.isSym = true)) ∨
       (backNbrs G rank x = {c.u, c.v} ∧ c.isSym = decide (x ∈ M))) := by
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
  have hse_mk : flipSym M (leToSEdge le) ∈ (mkSLList G rank).map (flipSym M) :=
    List.mem_map_of_mem (List.mem_map_of_mem hle_mk)
  obtain ⟨se, hse_C, hown, hsym, hpair⟩ := hcol.mem_symm hse_mk
  rw [List.mem_map] at hse_C
  rcases hse_C with ⟨c, hc, rfl⟩
  simp only [CSEdge.toSEdge, flipSym_owner, flipSym_u, flipSym_v] at hown hsym hpair
  have hcu_eq : c.owner = x := by
    rw [← hown]; simp [leToSEdge, hle_fst]
  have hc_ne : c.u ≠ c.v := by
    rcases hpair with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · rw [← p1, ← p2]; simp [leToSEdge]; exact hle_ne
    · rw [← p1, ← p2]; simp [leToSEdge]; exact hle_ne.symm
  refine ⟨c, hc, hcu_eq, hc_ne, ?_⟩
  rcases horig with ⟨ha1, hset⟩ | ⟨_, hset⟩
  · have hsym_t : c.isSym = true := by
      rw [← hsym]
      simp [flipSym, leToSEdge, hle_fst, ha1]
    rcases hpair with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · exact Or.inl (Or.inl ⟨by rw [← p1]; simp [leToSEdge, ha1], by rw [← p2]; simp [leToSEdge, hset], hsym_t⟩)
    · exact Or.inl (Or.inr ⟨by rw [← p1]; simp [leToSEdge, ha1], by rw [← p2]; simp [leToSEdge, hset], hsym_t⟩)
  · have hm1 : le.2.1 ∈ backNbrs G rank x := by rw [hset]; simp
    have hm2 : le.2.2 ∈ backNbrs G rank x := by rw [hset]; simp
    have hr1 : rank le.2.1 < rank x := ((mem_backNbrs G rank x le.2.1).mp hm1).2
    have hr2 : rank le.2.2 < rank x := ((mem_backNbrs G rank x le.2.2).mp hm2).2
    have hne1 : le.2.1 ≠ x := fun h => by rw [h] at hr1; omega
    have hne2 : le.2.2 ≠ x := fun h => by rw [h] at hr2; omega
    have hsym_m : c.isSym = decide (x ∈ M) := by
      rw [← hsym]
      simp [flipSym, leToSEdge, hle_fst, hne1, hne2]
    rcases hpair with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · exact Or.inr ⟨by rw [← p1, ← p2]; simp [leToSEdge, hset], hsym_m⟩
    · exact Or.inr ⟨by rw [← p1, ← p2]; simp [leToSEdge, hset, Finset.pair_comm], hsym_m⟩

lemma sColor_opp_of_backNbrs_off_M {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) (M : Finset V)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    {C : List (CSEdge V)} (hcol : IsColoredOf C ((mkSLList G rank).map (flipSym M)))
    (hndC : (C.map CSEdge.owner).Nodup)
    {x y1 y2 : V} (hxM : x ∉ M) (hne : y1 ≠ y2)
    (hy1 : y1 ∈ backNbrs G rank x) (hy2 : y2 ∈ backNbrs G rank x) :
    sColor C rank s(x, y1) ≠ sColor C rank s(x, y2) := by
  obtain ⟨c, hcC, hown, hcne, hbr⟩ := cedge_spec_of_flipSym G rank M hback hcol hy1
  have hcard2 : 2 ≤ (backNbrs G rank x).card := by
    have hsub : ({y1, y2} : Finset V) ⊆ backNbrs G rank x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcl := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcl
    exact hcl
  have hpair_set : backNbrs G rank x = {c.u, c.v} ∧ c.isSym = false := by
    rcases hbr with (⟨_, hs, _⟩ | ⟨_, hs, _⟩) | ⟨hs, hm⟩
    · exfalso; rw [hs] at hcard2; simp at hcard2
    · exfalso; rw [hs] at hcard2; simp at hcard2
    · exact ⟨hs, by simpa [hxM] using hm⟩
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

lemma sColor_degree_le_two_pin {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) (M : Finset V)
    (hinj : Function.Injective rank) (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    (hΔ : ∀ v : V, G.degree v ≤ 4)
    {C : List (CSEdge V)} (hcol : IsColoredOf C ((mkSLList G rank).map (flipSym M)))
    (hMb : ∀ x ∈ M, (backNbrs G rank x).card = 2)
    (hbal : ∀ w : V, (w ∉ M ∨ G.degree w < 4) →
      (-1 ≤ sbal C w ∧ sbal C w ≤ 1) ∨ (G.degree w < 4 ∧ -2 ≤ sbal C w ∧ sbal C w ≤ 2))
    (hcnt : ∀ c ∈ C, c.owner ∈ M → cntCol C c.owner c.cu = 0)
    (i : Fin 2) (w : V) :
    (colorClassV G (sColor C rank) i).degree w ≤ 2 := by
  let c := sColor C rank
  have hndSL : (((mkSLList G rank).map (flipSym M)).map SEdge.owner).Nodup := by
    rw [List.map_map]
    change ((mkSLList G rank).map SEdge.owner).Nodup
    rw [map_owner_mkSLList]
    exact mkLList_nodup_fst G rank hback
  have hndC_own : (C.map CSEdge.owner).Nodup :=
    IsColoredOf.nodup_owner hcol hndSL
  have hndC : C.Nodup := List.Nodup.of_map CSEdge.owner hndC_own
  have hneC : ∀ ce ∈ C, ce.u ≠ ce.v := by
    have hno := hcol.no_self (fun e he => by
      rw [List.mem_map] at he
      rcases he with ⟨e0, he0, rfl⟩
      exact mkSLList_no_self G rank hback e0 he0)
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
    rw [cdeg_of_colored_flipSym G rank M hcol w]
    exact degL_mkLList_le G rank hinj hback w
  obtain ⟨hcnt_sum, hcnt_bal⟩ := cntCol_sbal_cdeg C w hneC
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
        obtain ⟨ce, hceC, hown, hne_ce, hbr⟩ := cedge_spec_of_flipSym G rank M hback hcol hbw
        have hsym_and_pair : ce.isSym = true ∧ ((ce.u = w ∧ ce.v = z) ∨ (ce.v = w ∧ ce.u = z)) := by
          rcases hbr with (⟨hu, hset, hsym⟩ | ⟨hv, hset, hsym⟩) | ⟨hset, _⟩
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
          rcases hsym_and_pair.2 with ⟨_, hv⟩ | ⟨_, hu⟩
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
        obtain ⟨ce, hceC, hown, hne_ce, hbr⟩ := cedge_spec_of_flipSym G rank M hback hcol hbz
        have hwb : ce.u = w ∨ ce.v = w := by
          rcases hbr with (⟨_, hset, _⟩ | ⟨_, hset, _⟩) | ⟨hset, _⟩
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
  have hSfwd_le : S_fwd.card ≤ C_want.card := by
    refine hactive_le S_fwd fun z hz => ?_
    simp only [S_fwd, Finset.mem_filter] at hz
    exact ⟨hz.1, Or.inl hz.2⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  change S.card ≤ 2
  by_cases hwM : w ∈ M
  · have hbk2 : (backNbrs G rank w).card = 2 := hMb w hwM
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < (backNbrs G rank w).card)
    obtain ⟨cw, hcw, hown_w, hcne_w, hbr_w⟩ := cedge_spec_of_flipSym G rank M hback hcol hy0
    have hsym_w : cw.isSym = true := by
      rcases hbr_w with (⟨_, _, hs⟩ | ⟨_, _, hs⟩) | ⟨_, hm⟩
      · exact hs
      · exact hs
      · simpa [hwM] using hm
    have hcnt0 : cntCol C w cw.cu = 0 := by
      have h := hcnt cw hcw (hown_w.symm ▸ hwM)
      rwa [hown_w] at h
    by_cases hwant : want = cw.cu
    · have hcw0 : C_want.card = 0 := by rw [hCwant_card, hwant, hcnt0]
      have hSb_le : S_back.card ≤ 2 := by
        have hsub : S_back ⊆ backNbrs G rank w := by
          intro z hz
          simp only [S_back, Finset.mem_filter] at hz
          exact (mem_backNbrs G rank w z).mpr ⟨(hS_mem.mp hz.1).1, hz.2⟩
        exact le_trans (Finset.card_le_card hsub) (by omega)
      rw [hsplit]
      omega
    · have hSb0 : S_back.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        simp only [S_back, Finset.mem_filter] at hz
        obtain ⟨hadj, hcol_i⟩ := hS_mem.mp hz.1
        have hcol_dir : dirSColor C w z = i := by
          simpa [c, sColor_lt C rank hz.2] using hcol_i
        have hc_find : C.find? (fun p => decide (p.owner = w)) = some cw := by
          rw [← hown_w]
          exact find_cowner_eq_some C cw hndC_own hcw
        unfold dirSColor at hcol_dir
        rw [hc_find] at hcol_dir
        dsimp only at hcol_dir
        have hcv_w : cw.cv = cw.cu := by simp [CSEdge.cv, hsym_w]
        have hif : (if cw.u = z then cw.cu else cw.cv) = cw.cu := by
          split <;> simp [hcv_w]
        rw [hif, boolToFin2_eq] at hcol_dir
        exact hwant hcol_dir.symm
      have hCw_le2 : C_want.card ≤ 2 := by
        rw [hCwant_card]
        have hdw := hΔ w
        simp only [hbk2, ↓reduceIte] at hcdeg_bound
        cases want <;> omega
      rw [hsplit]
      omega
  · have hbw := hbal w (Or.inl hwM)
    have hCwant_bound : C_want.card ≤ if (backNbrs G rank w).card = 2 then 1 else 2 := by
      rw [hCwant_card]
      have hdw := hΔ w
      dsimp only [want]
      by_cases hcard2 : (backNbrs G rank w).card = 2 <;>
        cases hi : decide (i = 1) <;>
        simp only [hcard2, ↓reduceIte] at hcdeg_bound ⊢ <;>
        rcases hbw with ⟨hb1, hb2⟩ | ⟨hdeg4, hb1, hb2⟩ <;> omega
    by_cases hcard2 : (backNbrs G rank w).card = 2
    · have hSback_le : S_back.card ≤ 1 := by
        by_contra hgt
        obtain ⟨y1, hy1, y2, hy2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S_back.card)
        simp only [S_back, Finset.mem_filter, S, mem_neighborFinset, colorClassV_adj] at hy1 hy2
        have hb1 : y1 ∈ backNbrs G rank w := (mem_backNbrs G rank w y1).mpr ⟨hy1.1.1, hy1.2⟩
        have hb2 : y2 ∈ backNbrs G rank w := (mem_backNbrs G rank w y2).mpr ⟨hy2.1.1, hy2.2⟩
        have hopp := sColor_opp_of_backNbrs_off_M G rank M hback hcol hndC_own hwM hne hb1 hb2
        exact hopp (hy1.1.2.trans hy2.1.2.symm)
      simp only [hcard2, ↓reduceIte] at hCwant_bound
      rw [hsplit]
      omega
    · have hS_le : S.card ≤ C_want.card :=
        hactive_le S fun z hz => ⟨hz, Or.inr (by have := hback w; omega)⟩
      simp only [hcard2, ↓reduceIte] at hCwant_bound
      omega

lemma cycle_max_rank_mem_M_of_opp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) (M : Finset V)
    (hinj : Function.Injective rank) (c : Sym2 V → Fin 2)
    (hopp : ∀ x : V, x ∉ M → ∀ y1 y2 : V, y1 ≠ y2 →
      y1 ∈ backNbrs G rank x → y2 ∈ backNbrs G rank x → c s(x, y1) ≠ c s(x, y2))
    {i : Fin 2} {u : V} (p : (colorClassV G c i).Walk u u) (hp : p.IsCycle) :
    ∃ x ∈ p.support, (∀ y ∈ p.support, rank y ≤ rank x) ∧ x ∈ M := by
  let S : Finset V := p.support.toFinset
  have hSne : S.Nonempty := ⟨u, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨x, hxS, hxmax⟩ := Finset.exists_max_image S rank hSne
  have hx_supp : x ∈ p.support := List.mem_toFinset.mp hxS
  have hx_max_supp : ∀ y ∈ p.support, rank y ≤ rank x :=
    fun y hy => hxmax y (List.mem_toFinset.mpr hy)
  refine ⟨x, hx_supp, hx_max_supp, ?_⟩
  by_contra hxM
  have htwo : ∃ y1 y2 : V, y1 ≠ y2 ∧ (colorClassV G c i).Adj x y1 ∧ (colorClassV G c i).Adj x y2 ∧
      y1 ∈ p.support ∧ y2 ∈ p.support := by
    by_cases hxu : x = u
    · subst hxu
      exact cycle_start_two_nbrs hp
    · exact exists_two_nbrs_interior_trail p hp.isTrail hx_supp hxu hxu
  rcases htwo with ⟨y1, y2, hne, ha1, ha2, hy1, hy2⟩
  rw [colorClassV_adj] at ha1 ha2
  have hr1_ne : rank y1 ≠ rank x := fun h => ha1.1.ne' (hinj h)
  have hr2_ne : rank y2 ≠ rank x := fun h => ha2.1.ne' (hinj h)
  have hle1 : rank y1 ≤ rank x := hx_max_supp y1 hy1
  have hle2 : rank y2 ≤ rank x := hx_max_supp y2 hy2
  have hb1 : y1 ∈ backNbrs G rank x := (mem_backNbrs G rank x y1).mpr ⟨ha1.1, by omega⟩
  have hb2 : y2 ∈ backNbrs G rank x := (mem_backNbrs G rank x y2).mpr ⟨ha2.1, by omega⟩
  exact hopp x hxM y1 y2 hne hb1 hb2 (ha1.2.trans ha2.2.symm)

theorem two_degenerate_pin_forest_V {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (hΔ : G.maxDegree ≤ 4) :
    ∃ (rank : V → ℕ) (M : Finset V) (c : Sym2 V → Fin 2),
      Function.Injective rank ∧
      (∀ x : V, (backNbrs G rank x).card ≤ 2) ∧
      (∀ i : Fin 2, ∀ w : V, (colorClassV G c i).degree w ≤ 2) ∧
      (∀ x : V, x ∉ M → ∀ y1 y2 : V, y1 ≠ y2 →
        y1 ∈ backNbrs G rank x → y2 ∈ backNbrs G rank x → c s(x, y1) ≠ c s(x, y2)) ∧
      (∀ (i : Fin 2) (v : V) (p : (colorClassV G c i).Walk v v), p.IsCycle →
        ∃ x ∈ p.support, (∀ y ∈ p.support, rank y ≤ rank x) ∧ x ∈ M) := by
  obtain ⟨rank, hinj, hback⟩ := exists_two_deg_rank G hdeg
  have hΔv : ∀ v : V, G.degree v ≤ 4 := fun v => (G.degree_le_maxDegree v).trans hΔ
  obtain ⟨M, C, _, hMb, _, hcol, hbal, hcnt⟩ :=
    pinForestAux G rank hinj hback hΔv (mkSLList G rank).length (mkSLList G rank) ∅
      le_rfl ⟨fun _ => true, by simp⟩ (fun e he _ => he)
      (fun _ hx => by simp at hx) (fun _ hx => by simp at hx)
  have hndSL : (((mkSLList G rank).map (flipSym M)).map SEdge.owner).Nodup := by
    rw [List.map_map]
    change ((mkSLList G rank).map SEdge.owner).Nodup
    rw [map_owner_mkSLList]
    exact mkLList_nodup_fst G rank hback
  have hndC : (C.map CSEdge.owner).Nodup := IsColoredOf.nodup_owner hcol hndSL
  let c := sColor C rank
  have hdeg_le2 : ∀ i : Fin 2, ∀ w : V, (colorClassV G c i).degree w ≤ 2 :=
    sColor_degree_le_two_pin G rank M hinj hback hΔv hcol hMb
      (fun w hor => (hbal w).1 hor) hcnt
  have hopp : ∀ x : V, x ∉ M → ∀ y1 y2 : V, y1 ≠ y2 →
      y1 ∈ backNbrs G rank x → y2 ∈ backNbrs G rank x → c s(x, y1) ≠ c s(x, y2) :=
    fun x hxM y1 y2 hne hy1 hy2 =>
      sColor_opp_of_backNbrs_off_M G rank M hback hcol hndC hxM hne hy1 hy2
  have hcyc : ∀ (i : Fin 2) (v : V) (p : (colorClassV G c i).Walk v v), p.IsCycle →
      ∃ x ∈ p.support, (∀ y ∈ p.support, rank y ≤ rank x) ∧ x ∈ M :=
    fun i v p hp => cycle_max_rank_mem_M_of_opp G rank M hinj c hopp p hp
  exact ⟨rank, M, c, hinj, hback, hdeg_le2, hopp, hcyc⟩

theorem hasTwoLF_of_pin_forest_acyclic {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (M : Finset V) (c : Sym2 V → Fin 2)
    (hdeg_le2 : ∀ i : Fin 2, ∀ w : V, (colorClassV G c i).degree w ≤ 2)
    (hno_cyc : ∀ (i : Fin 2) (v : V) (p : (colorClassV G c i).Walk v v),
      p.IsCycle → ¬ (∃ x ∈ p.support, (∀ y ∈ p.support, rank y ≤ rank x) ∧ x ∈ M))
    (hcyc : ∀ (i : Fin 2) (v : V) (p : (colorClassV G c i).Walk v v), p.IsCycle →
      ∃ x ∈ p.support, (∀ y ∈ p.support, rank y ≤ rank x) ∧ x ∈ M) :
    HasTwoLF G := by
  refine ⟨c, (isLinearColoringV_iff_degree G c).mpr fun i => ⟨?_, hdeg_le2 i⟩⟩
  intro v p hp
  exact hno_cyc i v p hp (hcyc i v p hp)

end PinForestGraphBridge

end Arxiv200706066PinForestCore
