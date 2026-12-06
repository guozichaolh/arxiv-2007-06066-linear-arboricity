import Sparse23Counterexample_base

/-!
Phase 12 Explicit Counterexample (`H123`) Disproving `(2,3)`-Sparse `Delta <= 4 -> la <= 2`:
1. Petersen graph `p10Graph` on `Fin 2 x Fin 5`: 3-regular, 3-vertex-connected (`p10_is3Conn`),
   and non-Hamiltonian (`p10_not_hamiltonian`).
2. Truncated Petersen `p10TriGraph` on `P10Vert x Fin 3`: 3-vertex-connected (`p10Tri_is3Conn`).
3. Root cubic graph `g82Graph` on `G82Vert := Option (Fin 3 x P9Vert x Fin 3)` (82 vertices,
   123 edges): 3-regular, 3-vertex-connected (`g82_is3Conn`), and has no dominating trail
   (`g82_no_domTrail`).
4. Deleting the 3-edge matching `g82Matching` from `lineGraph g82Graph` gives `h123Graph`
   on 123 vertices with 243 edges, satisfying `IsSparse23V`, `¬ IsDegenerateV _ 2`,
   `maxDegree = 4`, and `¬ HasTwoLF`.
-/

namespace Arxiv200706066Sparse23G82

open SimpleGraph Arxiv200706066Core Arxiv200706066Sparse23Core Arxiv200706066Sparse23Base

section PetersenGraph

abbrev P10Vert : Type := Fin 2 × Fin 5

def oppSlot : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 2

lemma oppSlot_invol (s : Fin 3) : oppSlot (oppSlot s) = s := by
  fin_cases s <;> rfl

def stepOf : Fin 2 → Fin 5
  | 0 => 1
  | 1 => 2

def p10Nbr : P10Vert → Fin 3 → P10Vert
  | (b, j), 0 => (b, j + stepOf b)
  | (b, j), 1 => (b, j - stepOf b)
  | (b, j), 2 => (1 - b, j)

lemma p10Nbr_invol (v : P10Vert) (s : Fin 3) :
    p10Nbr (p10Nbr v s) (oppSlot s) = v := by
  rcases v with ⟨b, j⟩
  fin_cases b <;> fin_cases j <;> fin_cases s <;> rfl

lemma p10Nbr_ne (v : P10Vert) (s : Fin 3) : p10Nbr v s ≠ v := by
  rcases v with ⟨b, j⟩
  fin_cases b <;> fin_cases j <;> fin_cases s <;> decide

lemma p10Nbr_inj (v : P10Vert) {s1 s2 : Fin 3} (h : p10Nbr v s1 = p10Nbr v s2) :
    s1 = s2 := by
  rcases v with ⟨b, j⟩
  fin_cases b <;> fin_cases s1 <;> fin_cases s2 <;>
    simp [p10Nbr, stepOf, Prod.ext_iff] at h ⊢ <;> omega

def p10Graph : SimpleGraph P10Vert where
  Adj u v := ∃ s : Fin 3, p10Nbr u s = v
  symm := ⟨by
    rintro u v ⟨s, rfl⟩
    exact ⟨oppSlot s, p10Nbr_invol u s⟩⟩
  loopless := ⟨fun u ⟨s, hs⟩ => p10Nbr_ne u s hs⟩

instance instDecidableRelP10Graph : DecidableRel p10Graph.Adj := fun u v =>
  if h0 : p10Nbr u 0 = v then isTrue ⟨0, h0⟩
  else if h1 : p10Nbr u 1 = v then isTrue ⟨1, h1⟩
  else if h2 : p10Nbr u 2 = v then isTrue ⟨2, h2⟩
  else isFalse (by
    rintro ⟨s, hs⟩
    fin_cases s
    · exact h0 hs
    · exact h1 hs
    · exact h2 hs)

lemma p10Graph_degree (v : P10Vert) : p10Graph.degree v = 3 := by
  have hnbr : p10Graph.neighborFinset v = Finset.univ.image (p10Nbr v) := by
    ext w
    rw [mem_neighborFinset, Finset.mem_image]
    constructor
    · rintro ⟨s, rfl⟩; exact ⟨s, Finset.mem_univ s, rfl⟩
    · rintro ⟨s, _, rfl⟩; exact ⟨s, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_image_of_injective _ (fun _ _ h => p10Nbr_inj v h), Finset.card_univ, Fintype.card_fin]

private lemma p10_step_add (b : Fin 2) (j : Fin 5) :
    p10Graph.Adj (b, j) (b, j + stepOf b) := ⟨0, rfl⟩

private lemma p10_step_sub (b : Fin 2) (j : Fin 5) :
    p10Graph.Adj (b, j) (b, j - stepOf b) := ⟨1, rfl⟩

private lemma p10_spoke (b : Fin 2) (j : Fin 5) :
    p10Graph.Adj (b, j) (1 - b, j) := ⟨2, by fin_cases b <;> rfl⟩

private lemma fin5_eq_add_sub (j1 j2 : Fin 5) : j2 = j1 + (j2 - j1) := by
  fin_cases j1 <;> fin_cases j2 <;> decide

private lemma p10_side_reach (B : Finset P10Vert) (b : Fin 2)
    (hb : (B.filter (fun x : P10Vert => x.1 = b)).card ≤ 1)
    {j1 j2 : Fin 5} (h1 : (b, j1) ∉ B) (h2 : (b, j2) ∉ B) :
    (p10Graph.induce {x : P10Vert | x ∉ B}).Reachable ⟨(b, j1), h1⟩ ⟨(b, j2), h2⟩ := by
  let G' := p10Graph.induce {x : P10Vert | x ∉ B}
  have hadj_add : ∀ x y : Fin 5, (hx : (b, x) ∉ B) → (hy : (b, y) ∉ B) →
      y = x + stepOf b → G'.Adj ⟨(b, x), hx⟩ ⟨(b, y), hy⟩ := by
    rintro x y hx hy rfl
    exact p10_step_add b x
  have hadj_sub : ∀ x y : Fin 5, (hx : (b, x) ∉ B) → (hy : (b, y) ∉ B) →
      y = x - stepOf b → G'.Adj ⟨(b, x), hx⟩ ⟨(b, y), hy⟩ := by
    rintro x y hx hy rfl
    exact p10_step_sub b x
  have hdiff_ne : ∀ (c1 c2 : Fin 5), c1 ≠ c2 →
      ((b, c1) ∉ B ∨ (b, c2) ∉ B) := by
    intro c1 c2 hne
    by_contra hboth
    rw [not_or, not_not, not_not] at hboth
    have hsub : ({(b, c1), (b, c2)} : Finset P10Vert) ⊆ B.filter (fun x => x.1 = b) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by tauto, rfl⟩
    have hc2 : ({(b, c1), (b, c2)} : Finset P10Vert).card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]
      simp [Prod.ext_iff, hne]
    have := (Finset.card_le_card hsub).trans hb
    omega
  generalize hk : j2 - j1 = k
  have hj2 : j2 = j1 + k := by rw [← hk]; exact fin5_eq_add_sub j1 j2
  clear hk
  subst hj2
  fin_cases b <;> fin_cases k
  · have h0 : (⟨(0, j1), h1⟩ : {x : P10Vert // x ∉ B}) = ⟨(0, j1 + (0 : Fin 5)), h2⟩ :=
      Subtype.ext (by simp)
    exact h0 ▸ Reachable.refl _
  · exact (hadj_add j1 (j1 + 1) h1 h2 (by simp [stepOf])).reachable
  · have hm1 : (0, j1 + 1) ∉ B ∨ ((0, j1 + 4) ∉ B ∧ (0, j1 + 3) ∉ B ∧ (0, j1 + 2) ∉ B) := by
      by_cases ha : (0, j1 + 1) ∉ B
      · exact Or.inl ha
      · refine Or.inr ⟨?_, ?_, ?_⟩ <;>
          exact (hdiff_ne (j1 + 1) _ (by fin_cases j1 <;> decide)).resolve_left ha
    rcases hm1 with ha | ⟨hb4, hb3, hb2⟩
    · exact (hadj_add j1 _ h1 ha (by simp [stepOf])).reachable.trans
        (hadj_add _ (j1 + 2) ha h2 (by fin_cases j1 <;> decide)).reachable
    · exact ((hadj_sub j1 _ h1 hb4 (by fin_cases j1 <;> decide)).reachable.trans
        (hadj_sub _ _ hb4 hb3 (by fin_cases j1 <;> decide)).reachable).trans
        (hadj_sub _ (j1 + 2) hb3 h2 (by fin_cases j1 <;> decide)).reachable
  · have hm1 : ((0, j1 + 1) ∉ B ∧ (0, j1 + 2) ∉ B) ∨ (0, j1 + 4) ∉ B := by
      by_cases ha : (0, j1 + 4) ∉ B
      · exact Or.inr ha
      · refine Or.inl ⟨?_, ?_⟩ <;>
          exact (hdiff_ne (j1 + 4) _ (by fin_cases j1 <;> decide)).resolve_left ha
    rcases hm1 with ⟨ha1, ha2⟩ | hb4
    · exact ((hadj_add j1 _ h1 ha1 (by simp [stepOf])).reachable.trans
        (hadj_add _ _ ha1 ha2 (by fin_cases j1 <;> decide)).reachable).trans
        (hadj_add _ (j1 + 3) ha2 h2 (by fin_cases j1 <;> decide)).reachable
    · exact (hadj_sub j1 _ h1 hb4 (by fin_cases j1 <;> decide)).reachable.trans
        (hadj_sub _ (j1 + 3) hb4 h2 (by fin_cases j1 <;> decide)).reachable
  · exact (hadj_sub j1 (j1 + 4) h1 h2 (by fin_cases j1 <;> decide)).reachable
  · have h0 : (⟨(1, j1), h1⟩ : {x : P10Vert // x ∉ B}) = ⟨(1, j1 + (0 : Fin 5)), h2⟩ :=
      Subtype.ext (by simp)
    exact h0 ▸ Reachable.refl _
  · have hm : ((1, j1 + 2) ∉ B ∧ (1, j1 + 4) ∉ B) ∨ (1, j1 + 3) ∉ B := by
      by_cases ha : (1, j1 + 3) ∉ B
      · exact Or.inr ha
      · refine Or.inl ⟨?_, ?_⟩ <;>
          exact (hdiff_ne (j1 + 3) _ (by fin_cases j1 <;> decide)).resolve_left ha
    rcases hm with ⟨ha2, ha4⟩ | hb3
    · exact ((hadj_add j1 _ h1 ha2 (by simp [stepOf])).reachable.trans
        (hadj_add _ _ ha2 ha4 (by fin_cases j1 <;> decide)).reachable).trans
        (hadj_add _ (j1 + 1) ha4 h2 (by fin_cases j1 <;> decide)).reachable
    · exact (hadj_sub j1 _ h1 hb3 (by fin_cases j1 <;> decide)).reachable.trans
        (hadj_sub _ (j1 + 1) hb3 h2 (by fin_cases j1 <;> decide)).reachable
  · exact (hadj_add j1 (j1 + 2) h1 h2 (by simp [stepOf])).reachable
  · exact (hadj_sub j1 (j1 + 3) h1 h2 (by fin_cases j1 <;> decide)).reachable
  · have hm : (1, j1 + 2) ∉ B ∨ ((1, j1 + 3) ∉ B ∧ (1, j1 + 1) ∉ B) := by
      by_cases ha : (1, j1 + 2) ∉ B
      · exact Or.inl ha
      · refine Or.inr ⟨?_, ?_⟩ <;>
          exact (hdiff_ne (j1 + 2) _ (by fin_cases j1 <;> decide)).resolve_left ha
    rcases hm with ha2 | ⟨hb3, hb1⟩
    · exact (hadj_add j1 _ h1 ha2 (by simp [stepOf])).reachable.trans
        (hadj_add _ (j1 + 4) ha2 h2 (by fin_cases j1 <;> decide)).reachable
    · exact ((hadj_sub j1 _ h1 hb3 (by fin_cases j1 <;> decide)).reachable.trans
        (hadj_sub _ _ hb3 hb1 (by fin_cases j1 <;> decide)).reachable).trans
        (hadj_sub _ (j1 + 4) hb1 h2 (by fin_cases j1 <;> decide)).reachable

theorem p10_is3Conn : IsThreeVertexConn p10Graph := by
  refine ⟨by decide, fun B hB u v hu hv => ?_⟩
  let G' := p10Graph.induce {x : P10Vert | x ∉ B}
  have hpart : (B.filter (fun x : P10Vert => x.1 = 0)).card +
      (B.filter (fun x : P10Vert => x.1 = 1)).card = B.card := by
    have hp := Finset.card_filter_add_card_filter_not (s := B) (fun x : P10Vert => x.1 = 0)
    have heq : B.filter (fun x : P10Vert => ¬ x.1 = 0) = B.filter (fun x : P10Vert => x.1 = 1) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hx0⟩; refine ⟨hx, by omega⟩
      · rintro ⟨hx, hx1⟩; refine ⟨hx, by omega⟩
    rw [heq] at hp
    exact hp
  have hex_col : ∃ k : Fin 5, (0, k) ∉ B ∧ (1, k) ∉ B := by
    by_contra hnone
    push Not at hnone
    let S0 := Finset.univ.filter (fun k : Fin 5 => (0, k) ∈ B)
    let S1 := Finset.univ.filter (fun k : Fin 5 => (1, k) ∈ B)
    have hcov : S0 ∪ S1 = Finset.univ := by
      ext k
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h0 : (0, k) ∈ B
      · exact Or.inl h0
      · exact Or.inr (hnone k h0)
    have hS0_le : S0.card ≤ (B.filter (fun x : P10Vert => x.1 = 0)).card := by
      refine Finset.card_le_card_of_injOn (fun k => (0, k)) ?_ ?_
      · intro k hk; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, rfl⟩
      · intro a _ b _ h; exact (Prod.mk.inj h).2
    have hS1_le : S1.card ≤ (B.filter (fun x : P10Vert => x.1 = 1)).card := by
      refine Finset.card_le_card_of_injOn (fun k => (1, k)) ?_ ?_
      · intro k hk; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, rfl⟩
      · intro a _ b _ h; exact (Prod.mk.inj h).2
    have hc5 := Finset.card_union_le S0 S1
    rw [hcov, Finset.card_univ, Fintype.card_fin] at hc5
    omega
  obtain ⟨k0, hk0_0, hk0_1⟩ := hex_col
  have hspoke : ∀ {b : Fin 2} {j : Fin 5} (h1 : (b, j) ∉ B) (h2 : (1 - b, j) ∉ B),
      G'.Adj ⟨(b, j), h1⟩ ⟨(1 - b, j), h2⟩ :=
    fun h1 h2 => p10_spoke _ _
  have hreach_k0 : ∀ (x : P10Vert) (hx : x ∉ B),
      G'.Reachable ⟨x, hx⟩ ⟨(0, k0), hk0_0⟩ := by
    intro x hx
    rcases x with ⟨b, j⟩
    by_cases hc0 : (B.filter (fun z : P10Vert => z.1 = 0)).card ≤ 1
    · by_cases hc1 : (B.filter (fun z : P10Vert => z.1 = 1)).card ≤ 1
      · fin_cases b
        · exact p10_side_reach B 0 hc0 hx hk0_0
        · exact (p10_side_reach B 1 hc1 hx hk0_1).trans (hspoke hk0_1 hk0_0).reachable
      · have h0zero : (B.filter (fun z : P10Vert => z.1 = 0)).card = 0 := by omega
        have hc0' : (B.filter (fun z : P10Vert => z.1 = 0)).card ≤ 1 := by omega
        fin_cases b
        · exact p10_side_reach B 0 hc0' hx hk0_0
        · have hj0 : (0, j) ∉ B := by
            intro hmem
            have hpos : 0 < (B.filter (fun z : P10Vert => z.1 = 0)).card :=
              Finset.card_pos.mpr ⟨(0, j), Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
            omega
          exact (hspoke hx hj0).reachable.trans (p10_side_reach B 0 hc0' hj0 hk0_0)
    · have h1zero : (B.filter (fun z : P10Vert => z.1 = 1)).card = 0 := by omega
      have hc1' : (B.filter (fun z : P10Vert => z.1 = 1)).card ≤ 1 := by omega
      fin_cases b
      · have hj1 : (1, j) ∉ B := by
          intro hmem
          have hpos : 0 < (B.filter (fun z : P10Vert => z.1 = 1)).card :=
            Finset.card_pos.mpr ⟨(1, j), Finset.mem_filter.mpr ⟨hmem, rfl⟩⟩
          omega
        exact ((hspoke hx hj1).reachable.trans (p10_side_reach B 1 hc1' hj1 hk0_1)).trans
          (hspoke hk0_1 hk0_0).reachable
      · exact (p10_side_reach B 1 hc1' hx hk0_1).trans (hspoke hk0_1 hk0_0).reachable
  exact (hreach_k0 u hu).trans (hreach_k0 v hv).symm

private def p10HamExt : ℕ → P10Vert → List P10Vert → Bool
  | _, _, [] => false
  | 0, s, v :: _ => decide (p10Graph.Adj v s)
  | n + 1, s, v :: rest =>
      [p10Nbr v 0, p10Nbr v 1, p10Nbr v 2].any
        (fun w => !(decide (w ∈ v :: rest)) && p10HamExt n s (w :: v :: rest))

private lemma p10HamExt_false (x : P10Vert) : p10HamExt 9 x [x] = false := by
  rcases x with ⟨b, j⟩
  fin_cases b <;> fin_cases j <;> decide +kernel

private def idx10 (m : ℕ) : Fin 10 := ⟨m % 10, Nat.mod_lt _ (by decide)⟩

private lemma idx10_succ (m : ℕ) : idx10 (m + 1) = idx10 m + 1 := by
  apply Fin.ext
  simp only [idx10, Fin.val_add]
  have h1 : ((1 : Fin 10) : ℕ) = 1 := rfl
  rw [h1]
  omega

private def p10PathOf (f : Fin 10 → P10Vert) : ℕ → List P10Vert
  | 0 => [f (idx10 0)]
  | m + 1 => f (idx10 (m + 1)) :: p10PathOf f m

private lemma p10PathOf_cons (f : Fin 10 → P10Vert) (m : ℕ) :
    ∃ rest, p10PathOf f m = f (idx10 m) :: rest := by
  cases m with
  | zero => exact ⟨[], rfl⟩
  | succ m => exact ⟨p10PathOf f m, rfl⟩

private lemma p10PathOf_mem (f : Fin 10 → P10Vert) (m : ℕ) (x : P10Vert) :
    x ∈ p10PathOf f m → ∃ i, i ≤ m ∧ x = f (idx10 i) := by
  induction m with
  | zero =>
    intro hx
    simp only [p10PathOf, List.mem_singleton] at hx
    exact ⟨0, le_refl _, hx⟩
  | succ m ih =>
    intro hx
    simp only [p10PathOf, List.mem_cons] at hx
    rcases hx with hx | hx
    · exact ⟨m + 1, le_refl _, hx⟩
    · obtain ⟨i, hi, hxi⟩ := ih hx
      exact ⟨i, by omega, hxi⟩

private lemma p10HamExt_sound (f : Fin 10 ≃ P10Vert)
    (hf : ∀ i : Fin 10, p10Graph.Adj (f i) (f (i + 1))) :
    ∀ k m : ℕ, m + k = 9 → p10HamExt k (f (idx10 0)) (p10PathOf f m) = true := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm9 : m = 8 + 1 := by omega
    subst hm9
    have hadj := hf (idx10 9)
    have h0 : idx10 9 + 1 = idx10 0 := by decide
    rw [h0] at hadj
    simp only [p10PathOf, p10HamExt]
    exact decide_eq_true hadj
  | succ k ih =>
    intro m hm
    obtain ⟨rest, hr⟩ := p10PathOf_cons f m
    have hnext : p10PathOf f (m + 1) = f (idx10 (m + 1)) :: f (idx10 m) :: rest := by
      rw [← hr]; rfl
    have hih := ih (m + 1) (by omega)
    rw [hnext] at hih
    rw [hr]
    simp only [p10HamExt, List.any_eq_true]
    refine ⟨f (idx10 (m + 1)), ?_, ?_⟩
    · obtain ⟨s, hs⟩ := hf (idx10 m)
      rw [idx10_succ, ← hs]
      fin_cases s <;> simp
    · rw [hih, Bool.and_true, Bool.not_eq_true', decide_eq_false_iff_not]
      intro hmem
      rw [← hr] at hmem
      obtain ⟨i, hi, hxi⟩ := p10PathOf_mem f m _ hmem
      have hfin := congrArg Fin.val (f.injective hxi)
      simp only [idx10] at hfin
      omega

theorem p10_not_hamiltonian (f : Fin 10 ≃ P10Vert)
    (hf : ∀ i : Fin 10, p10Graph.Adj (f i) (f (i + 1))) : False := by
  have h := p10HamExt_sound f hf 9 0 rfl
  have h2 := p10HamExt_false (f (idx10 0))
  have hp : p10PathOf f 0 = [f (idx10 0)] := rfl
  rw [hp, h2] at h
  exact Bool.false_ne_true h

end PetersenGraph

section P10TriGraph

def p10TriGraph : SimpleGraph (P10Vert × Fin 3) where
  Adj a b := (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (b.1 = p10Nbr a.1 a.2 ∧ b.2 = oppSlot a.2)
  symm := ⟨by
    rintro ⟨u, s1⟩ ⟨v, s2⟩ (⟨rfl, hne⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hne.symm⟩
    · exact Or.inr ⟨(p10Nbr_invol u s1).symm, (oppSlot_invol s1).symm⟩⟩
  loopless := ⟨by
    rintro ⟨u, s⟩ (⟨_, hne⟩ | ⟨heq, _⟩)
    · exact hne rfl
    · exact p10Nbr_ne u s heq.symm⟩

instance instDecidableRelP10TriGraph : DecidableRel p10TriGraph.Adj := fun a b =>
  if h : (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (b.1 = p10Nbr a.1 a.2 ∧ b.2 = oppSlot a.2) then
    isTrue h
  else
    isFalse h

theorem p10Tri_is3Conn : IsThreeVertexConn p10TriGraph := by
  refine ⟨by decide, fun B hB u v hu hv => ?_⟩
  let Bproj : Finset P10Vert := B.image Prod.fst
  have hBproj : Bproj.card ≤ 2 := Finset.card_image_le.trans hB
  let G' := p10TriGraph.induce {x : P10Vert × Fin 3 | x ∉ B}
  have htri_edge : ∀ (w : P10Vert) {s1 s2 : Fin 3} (h1 : (w, s1) ∉ B) (h2 : (w, s2) ∉ B),
      s1 ≠ s2 → G'.Adj ⟨(w, s1), h1⟩ ⟨(w, s2), h2⟩ := by
    intro w s1 s2 h1 h2 hne
    change (w = w ∧ s1 ≠ s2) ∨ _
    exact Or.inl ⟨rfl, hne⟩
  have hbridge_edge : ∀ (w : P10Vert) (s : Fin 3) (h1 : (w, s) ∉ B)
      (h2 : (p10Nbr w s, oppSlot s) ∉ B),
      G'.Adj ⟨(w, s), h1⟩ ⟨(p10Nbr w s, oppSlot s), h2⟩ := by
    intro w s h1 h2
    change _ ∨ (p10Nbr w s = p10Nbr w s ∧ oppSlot s = oppSlot s)
    exact Or.inr ⟨rfl, rfl⟩
  have hwalk_lift : ∀ {a b : {x : P10Vert // x ∉ Bproj}}
      (p : (p10Graph.induce {x : P10Vert | x ∉ Bproj}).Walk a b)
      (s1 s2 : Fin 3) (hs1 : (a.1, s1) ∉ B) (hs2 : (b.1, s2) ∉ B),
      G'.Reachable ⟨(a.1, s1), hs1⟩ ⟨(b.1, s2), hs2⟩ := by
    intro a b p
    induction p with
    | @nil a =>
      intro s1 s2 hs1 hs2
      by_cases h12 : s1 = s2
      · subst h12; exact Reachable.refl _
      · exact (htri_edge a.1 hs1 hs2 h12).reachable
    | @cons a b c hab q ih =>
      intro s1 s2 hs1 hs2
      obtain ⟨sa, hsa⟩ := hab
      have has_notB : (a.1, sa) ∉ B := fun hm => a.2 (Finset.mem_image_of_mem Prod.fst hm)
      have hbs_notB : (b.1, oppSlot sa) ∉ B := fun hm => b.2 (Finset.mem_image_of_mem Prod.fst hm)
      have hb_eq : b.1 = p10Nbr a.1 sa := hsa.symm
      have hr1 : G'.Reachable ⟨(a.1, s1), hs1⟩ ⟨(a.1, sa), has_notB⟩ := by
        by_cases h1a : s1 = sa
        · subst h1a; exact Reachable.refl _
        · exact (htri_edge a.1 hs1 has_notB h1a).reachable
      have hr2 : G'.Adj ⟨(a.1, sa), has_notB⟩ ⟨(b.1, oppSlot sa), hbs_notB⟩ := by
        change (a.1 = b.1 ∧ sa ≠ oppSlot sa) ∨ (b.1 = p10Nbr a.1 sa ∧ oppSlot sa = oppSlot sa)
        exact Or.inr ⟨hb_eq, rfl⟩
      exact (hr1.trans hr2.reachable).trans (ih (oppSlot sa) s2 hbs_notB hs2)
  have hreach_clean : ∀ (x : P10Vert × Fin 3) (hx : x ∉ B),
      ∃ (w : P10Vert) (hw : w ∉ Bproj) (t : Fin 3) (hwt : (w, t) ∉ B),
        G'.Reachable ⟨x, hx⟩ ⟨(w, t), hwt⟩ := by
    rintro ⟨u0, s0⟩ hx
    by_cases hu0 : u0 ∉ Bproj
    · exact ⟨u0, hu0, s0, hx, Reachable.refl _⟩
    · rw [not_not] at hu0
      let w0 := p10Nbr u0 s0
      by_cases hw0 : w0 ∉ Bproj
      · have hw0t : (w0, oppSlot s0) ∉ B := fun hm => hw0 (Finset.mem_image_of_mem Prod.fst hm)
        exact ⟨w0, hw0, oppSlot s0, hw0t, (hbridge_edge u0 s0 hx hw0t).reachable⟩
      · rw [not_not] at hw0
        have huw : u0 ≠ w0 := (p10Nbr_ne u0 s0).symm
        rcases Finset.mem_image.mp hu0 with ⟨⟨a1, sa1⟩, ha1B, ha1eq⟩
        dsimp at ha1eq; subst ha1eq
        rcases Finset.mem_image.mp hw0 with ⟨⟨b1, sb1⟩, hb1B, hb1eq⟩
        dsimp at hb1eq; subst hb1eq
        have hab_ne : (a1, sa1) ≠ (w0, sb1) := fun h => huw (congrArg Prod.fst h)
        have hB_eq : B = {(a1, sa1), (w0, sb1)} := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro z hz
            by_contra hnz
            have hsub : ({(a1, sa1), (w0, sb1), z} : Finset (P10Vert × Fin 3)) ⊆ B := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> assumption
            have hz1 : (a1, sa1) ∉ ({(w0, sb1), z} : Finset (P10Vert × Fin 3)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (h | h)
              · exact hab_ne h
              · exact hnz (h ▸ Finset.mem_insert_self _ _)
            have hz2 : (w0, sb1) ∉ ({z} : Finset (P10Vert × Fin 3)) := by
              rw [Finset.mem_singleton]
              intro h; exact hnz (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have h3 : ({(a1, sa1), (w0, sb1), z} : Finset (P10Vert × Fin 3)).card = 3 := by
              rw [Finset.card_insert_of_notMem hz1, Finset.card_insert_of_notMem hz2,
                Finset.card_singleton]
            have := Finset.card_le_card hsub
            omega
          · rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hab_ne), Finset.card_singleton]
            exact Finset.one_lt_card.mpr ⟨(a1, sa1), ha1B, (w0, sb1), hb1B, hab_ne⟩
        have hBproj_eq : Bproj = {a1, w0} := by
          dsimp [Bproj]; rw [hB_eq]; ext z; simp
        have hex_t : ∃ t : Fin 3, t ≠ s0 ∧ (a1, t) ∉ B := by
          by_cases h1 : s0 + 1 = sa1
          · refine ⟨s0 + 2, by fin_cases s0 <;> decide, ?_⟩
            rw [hB_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
            rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact absurd (h1.trans h.symm) (by fin_cases s0 <;> decide)
            · exact huw (Prod.ext h.1 h.2)
          · refine ⟨s0 + 1, by fin_cases s0 <;> decide, ?_⟩
            rw [hB_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
            rintro (⟨_, h⟩ | ⟨h, _⟩)
            · exact h1 h
            · exact huw (Prod.ext h.1 h.2)
        obtain ⟨t, hts0, htB⟩ := hex_t
        let w1 := p10Nbr a1 t
        have hw1_notB : w1 ∉ Bproj := by
          rw [hBproj_eq, Finset.mem_insert, Finset.mem_singleton]
          rintro (heq | heq)
          · exact p10Nbr_ne a1 t heq
          · have : p10Nbr a1 t = p10Nbr a1 s0 := heq
            exact hts0 (p10Nbr_inj a1 this)
        have hw1t_notB : (w1, oppSlot t) ∉ B := fun hm => hw1_notB (Finset.mem_image_of_mem Prod.fst hm)
        exact ⟨w1, hw1_notB, oppSlot t, hw1t_notB,
          (htri_edge a1 hx htB hts0.symm).reachable.trans
            (hbridge_edge a1 t htB hw1t_notB).reachable⟩
  obtain ⟨wu, hwu, tu, hutu, hru⟩ := hreach_clean u hu
  obtain ⟨wv, hwv, tv, hvtv, hrv⟩ := hreach_clean v hv
  obtain ⟨pw⟩ := p10_is3Conn.2 Bproj hBproj wu wv hwu hwv
  exact (hru.trans (hwalk_lift pw tu tv hutu hvtv)).trans hrv.symm

end P10TriGraph

section G82Graph

abbrev P9Vert : Type := { v : P10Vert // v ≠ (1, 0) }

abbrev G82Vert : Type := Option (Fin 3 × P9Vert × Fin 3)

instance instDecidableEqSym2G82 : DecidableEq (Sym2 G82Vert) :=
  @Sym2.instDecidableEq _ inferInstance

def port0 : P9Vert × Fin 3 := (⟨(1, 2), by decide⟩, 1)
def port1 : P9Vert × Fin 3 := (⟨(1, 3), by decide⟩, 0)
def port2 : P9Vert × Fin 3 := (⟨(0, 0), by decide⟩, 2)

lemma port_p10Nbr_eq_10 (x : P9Vert × Fin 3) :
    p10Nbr x.1.1 x.2 = (1, 0) ↔ x = port0 ∨ x = port1 ∨ x = port2 := by
  constructor
  · intro h
    rcases x with ⟨⟨⟨b, j⟩, hu⟩, s⟩
    fin_cases b <;> fin_cases j <;> fin_cases s <;>
      simp [p10Nbr, stepOf] at h <;> simp [port0, port1, port2]
  · rintro (rfl | rfl | rfl) <;> decide

def g82Nbr : G82Vert → Fin 3 → G82Vert
  | none, k => some (k, port0)
  | some (k, u, s), 0 => some (k, u, s + 1)
  | some (k, u, s), 1 => some (k, u, s + 2)
  | some (k, u, s), 2 =>
    if h0 : (u, s) = port0 then none
    else if h1 : (u, s) = port1 then some (k + 1, port2)
    else if h2 : (u, s) = port2 then some (k - 1, port1)
    else
      have hne : p10Nbr u.1 s ≠ (1, 0) := fun h =>
        ((port_p10Nbr_eq_10 (u, s)).mp h).elim h0 (fun h' => h'.elim h1 h2)
      some (k, ⟨p10Nbr u.1 s, hne⟩, oppSlot s)

lemma g82Nbr_ne (v : G82Vert) (t : Fin 3) : g82Nbr v t ≠ v := by
  cases v with
  | none => simp [g82Nbr]
  | some p =>
    rcases p with ⟨k, u, s⟩
    fin_cases t
    · simp [g82Nbr]
    · simp [g82Nbr]
    · simp only [g82Nbr]
      split_ifs with h0 h1 h2
      · simp
      · simp [Prod.ext_iff]
      · simp [Prod.ext_iff]
      · intro h
        have h1 := (Prod.ext_iff.mp (Prod.ext_iff.mp (Option.some.inj h)).2).1
        exact p10Nbr_ne u.1 s (congrArg Subtype.val h1)

private lemma fin3_ne_sub1 (k : Fin 3) : k ≠ k - 1 := by fin_cases k <;> decide
private lemma fin3_add1_sub1 (k : Fin 3) : k + 1 - 1 = k := by fin_cases k <;> decide
private lemma fin3_sub1_add1 (k : Fin 3) : k - 1 + 1 = k := by fin_cases k <;> decide

lemma g82Nbr_inj (v : G82Vert) {t1 t2 : Fin 3} (h : g82Nbr v t1 = g82Nbr v t2) : t1 = t2 := by
  cases v with
  | none =>
    simp [g82Nbr] at h
    exact h
  | some p =>
    rcases p with ⟨k, u, s⟩
    fin_cases t1 <;> fin_cases t2 <;> simp only [g82Nbr] at h
    · rfl
    · simp only [Option.some.injEq, Prod.ext_iff] at h
      exfalso; fin_cases s <;> simp at h
    · split_ifs at h with h0 h1 h2 <;> first
      | (simp at h; done)
      | (simp only [Option.some.injEq, Prod.ext_iff] at h; exact absurd h.1 (fin3_ne_sub1 k))
      | (simp only [Option.some.injEq, Prod.ext_iff] at h
         exact False.elim (p10Nbr_ne u.1 s (congrArg Subtype.val h.2.1).symm))
    · simp only [Option.some.injEq, Prod.ext_iff] at h
      exfalso; fin_cases s <;> simp at h
    · rfl
    · split_ifs at h with h0 h1 h2 <;> first
      | (simp at h; done)
      | (simp only [Option.some.injEq, Prod.ext_iff] at h; exact absurd h.1 (fin3_ne_sub1 k))
      | (simp only [Option.some.injEq, Prod.ext_iff] at h
         exact False.elim (p10Nbr_ne u.1 s (congrArg Subtype.val h.2.1).symm))
    · split_ifs at h with h0 h1 h2 <;> first
      | (simp at h; done)
      | (simp only [Option.some.injEq, Prod.ext_iff] at h
         exact False.elim (p10Nbr_ne u.1 s (congrArg Subtype.val h.2.1)))
    · split_ifs at h with h0 h1 h2 <;> first
      | (simp at h; done)
      | (simp only [Option.some.injEq, Prod.ext_iff] at h
         exact False.elim (p10Nbr_ne u.1 s (congrArg Subtype.val h.2.1)))
    · rfl

lemma g82Nbr_symm {u v : G82Vert} (h : ∃ t : Fin 3, g82Nbr u t = v) :
    ∃ t' : Fin 3, g82Nbr v t' = u := by
  obtain ⟨t, rfl⟩ := h
  cases u with
  | none =>
    refine ⟨2, ?_⟩
    simp [g82Nbr]
  | some p =>
    rcases p with ⟨k, u, s⟩
    fin_cases t
    · refine ⟨1, ?_⟩
      simp [g82Nbr]
      fin_cases s <;> decide
    · refine ⟨0, ?_⟩
      simp [g82Nbr]
      fin_cases s <;> decide
    · dsimp [g82Nbr]
      split_ifs with h0 h1 h2
      · refine ⟨k, ?_⟩
        simp [← h0]
      · refine ⟨2, ?_⟩
        dsimp [g82Nbr]
        split_ifs with ha hb
        · exact absurd ha (by decide)
        · exact absurd hb (by decide)
        · rw [← h1]
          congr 1; apply Prod.ext
          · exact fin3_add1_sub1 k
          · rfl
      · refine ⟨2, ?_⟩
        dsimp [g82Nbr]
        split_ifs with ha
        · exact absurd ha (by decide)
        · rw [← h2]
          congr 1; apply Prod.ext
          · exact fin3_sub1_add1 k
          · rfl
      · refine ⟨2, ?_⟩
        let hne' : p10Nbr u.1 s ≠ (1, 0) := fun h =>
          ((port_p10Nbr_eq_10 (u, s)).mp h).elim h0 (fun h' => h'.elim h1 h2)
        let u' : P9Vert := ⟨p10Nbr u.1 s, hne'⟩
        have hne10' : p10Nbr u'.1 (oppSlot s) ≠ (1, 0) := by
          simpa [u', p10Nbr_invol] using u.2
        have hnot : (u', oppSlot s) ≠ port0 ∧ (u', oppSlot s) ≠ port1 ∧
            (u', oppSlot s) ≠ port2 := by
          have h := (port_p10Nbr_eq_10 (u', oppSlot s)).not.mp hne10'
          push Not at h
          exact h
        dsimp [g82Nbr]
        rw [dif_neg hnot.1, dif_neg hnot.2.1, dif_neg hnot.2.2]
        simp [p10Nbr_invol, oppSlot_invol]

def g82Graph : SimpleGraph G82Vert where
  Adj u v := ∃ t : Fin 3, g82Nbr u t = v
  symm := ⟨fun _ _ h => g82Nbr_symm h⟩
  loopless := ⟨fun u ⟨t, ht⟩ => g82Nbr_ne u t ht⟩

instance instDecidableRelG82Graph : DecidableRel g82Graph.Adj := fun u v =>
  if h0 : g82Nbr u 0 = v then isTrue ⟨0, h0⟩
  else if h1 : g82Nbr u 1 = v then isTrue ⟨1, h1⟩
  else if h2 : g82Nbr u 2 = v then isTrue ⟨2, h2⟩
  else isFalse (by
    rintro ⟨t, ht⟩
    fin_cases t
    · exact h0 ht
    · exact h1 ht
    · exact h2 ht)

lemma g82_card_vert : Fintype.card G82Vert = 82 := by
  have hp9 : Fintype.card P9Vert = 9 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_unique]
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_prod, hp9, Fintype.card_fin]

lemma g82_degree_three (v : G82Vert) : g82Graph.degree v = 3 := by
  have hnbr : g82Graph.neighborFinset v = Finset.univ.image (g82Nbr v) := by
    ext w
    rw [mem_neighborFinset, Finset.mem_image]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, Finset.mem_univ t, rfl⟩
    · rintro ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_image_of_injective _ (fun _ _ h => g82Nbr_inj v h), Finset.card_univ, Fintype.card_fin]

lemma g82_edgeFinset_card : g82Graph.edgeFinset.card = 123 := by
  have h := (lineGraph_edgeFinset_card g82Graph g82_degree_three).2
  rw [g82_card_vert] at h
  omega

private lemma g82_copy_tri_edge (k : Fin 3) (u : P9Vert) {s1 s2 : Fin 3} (hne : s1 ≠ s2) :
    g82Graph.Adj (some (k, u, s1)) (some (k, u, s2)) := by
  fin_cases s1 <;> fin_cases s2
  · exact False.elim (hne rfl)
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨1, rfl⟩
  · exact False.elim (hne rfl)
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact False.elim (hne rfl)

private lemma g82_copy_int_edge (k : Fin 3) (u : P9Vert) (s : Fin 3)
    (hne10 : p10Nbr u.1 s ≠ (1, 0)) :
    g82Graph.Adj (some (k, u, s)) (some (k, ⟨p10Nbr u.1 s, hne10⟩, oppSlot s)) := by
  refine ⟨2, ?_⟩
  have hnot : (u, s) ≠ port0 ∧ (u, s) ≠ port1 ∧ (u, s) ≠ port2 := by
    have h := (port_p10Nbr_eq_10 (u, s)).not.mp hne10
    push Not at h
    exact h
  dsimp [g82Nbr]
  rw [dif_neg hnot.1, dif_neg hnot.2.1, dif_neg hnot.2.2]

private lemma g82_hub_port0 (k : Fin 3) :
    g82Graph.Adj none (some (k, port0)) := ⟨k, rfl⟩

private lemma g82_ring_port12 (k : Fin 3) :
    g82Graph.Adj (some (k, port1)) (some (k + 1, port2)) := by
  refine ⟨2, ?_⟩
  dsimp [g82Nbr]
  split_ifs with ha
  · exact absurd ha (by decide)
  · rfl

private def inCopy (k : Fin 3) : G82Vert → Bool
  | some (k', _, _) => decide (k' = k)
  | none => false

private lemma g82_copy_walk_lift (B : Finset G82Vert) (k : Fin 3)
    (B0 : Finset P10Vert) (h10_B0 : (1, 0) ∈ B0)
    (havoid : ∀ (u : P9Vert) (s : Fin 3), u.1 ∉ B0 → some (k, u, s) ∉ B)
    {a c : {z : P10Vert // z ∉ B0}}
    (w : (p10Graph.induce {z : P10Vert | z ∉ B0}).Walk a c) :
    ∀ (s1 s2 : Fin 3) (ha10 : a.1 ≠ (1, 0)) (hc10 : c.1 ≠ (1, 0)),
      (g82Graph.induce {x : G82Vert | x ∉ B}).Reachable
        ⟨some (k, ⟨a.1, ha10⟩, s1), havoid ⟨a.1, ha10⟩ s1 a.2⟩
        ⟨some (k, ⟨c.1, hc10⟩, s2), havoid ⟨c.1, hc10⟩ s2 c.2⟩ := by
  let G' := g82Graph.induce {x : G82Vert | x ∉ B}
  induction w with
  | @nil a =>
    intro s1 s2 ha10 hc10
    by_cases h12 : s1 = s2
    · subst h12; exact Reachable.refl _
    · have hadj : G'.Adj
          ⟨some (k, ⟨a.1, ha10⟩, s1), havoid ⟨a.1, ha10⟩ s1 a.2⟩
          ⟨some (k, ⟨a.1, ha10⟩, s2), havoid ⟨a.1, ha10⟩ s2 a.2⟩ :=
        g82_copy_tri_edge k ⟨a.1, ha10⟩ h12
      exact hadj.reachable
  | @cons a b c hab q ih =>
    intro s1 s2 ha10 hc10
    obtain ⟨s, hs⟩ := hab
    have hb10 : b.1 ≠ (1, 0) := fun h => b.2 (h ▸ h10_B0)
    have hr1 : G'.Reachable
        ⟨some (k, ⟨a.1, ha10⟩, s1), havoid ⟨a.1, ha10⟩ s1 a.2⟩
        ⟨some (k, ⟨a.1, ha10⟩, s), havoid ⟨a.1, ha10⟩ s a.2⟩ := by
      by_cases h1s : s1 = s
      · subst h1s; exact Reachable.refl _
      · have hadj : G'.Adj
            ⟨some (k, ⟨a.1, ha10⟩, s1), havoid ⟨a.1, ha10⟩ s1 a.2⟩
            ⟨some (k, ⟨a.1, ha10⟩, s), havoid ⟨a.1, ha10⟩ s a.2⟩ :=
          g82_copy_tri_edge k ⟨a.1, ha10⟩ h1s
        exact hadj.reachable
    have hr2 : G'.Adj
        ⟨some (k, ⟨a.1, ha10⟩, s), havoid ⟨a.1, ha10⟩ s a.2⟩
        ⟨some (k, ⟨b.1, hb10⟩, oppSlot s), havoid ⟨b.1, hb10⟩ (oppSlot s) b.2⟩ := by
      have hadj := g82_copy_int_edge k ⟨a.1, ha10⟩ s (hs.symm ▸ hb10)
      change g82Graph.Adj _ _
      have hsub : (⟨p10Nbr a.1 s, hs.symm ▸ hb10⟩ : P9Vert) = ⟨b.1, hb10⟩ := Subtype.ext hs
      rwa [hsub] at hadj
    exact (hr1.trans hr2.reachable).trans (ih (oppSlot s) s2 hb10 hc10)

private lemma g82_copy_minus_one_connected (B : Finset G82Vert) (k : Fin 3)
    (hk1 : (B.filter (fun x => inCopy k x = true)).card ≤ 1)
    {p1 p2 : P9Vert × Fin 3} (h1 : some (k, p1) ∉ B) (h2 : some (k, p2) ∉ B) :
    (g82Graph.induce {x : G82Vert | x ∉ B}).Reachable ⟨some (k, p1), h1⟩ ⟨some (k, p2), h2⟩ := by
  let G' := g82Graph.induce {x : G82Vert | x ∉ B}
  let p9proj : G82Vert → P10Vert := fun x =>
    match x with
    | some (_, u, _) => u.1
    | none => (1, 0)
  let B0 : Finset P10Vert := insert (1, 0) ((B.filter (fun x => inCopy k x = true)).image p9proj)
  have hB0_card : B0.card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans hk1) 1)
  have h10_B0 : (1, 0) ∈ B0 := Finset.mem_insert_self _ _
  have havoid : ∀ (u : P9Vert) (s : Fin 3), u.1 ∉ B0 → some (k, u, s) ∉ B := by
    intro u s hu hm
    apply hu
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨some (k, u, s), ?_, rfl⟩)
    exact Finset.mem_filter.mpr ⟨hm, by simp [inCopy]⟩
  have hto_clean : ∀ (u : P9Vert) (s : Fin 3) (hx : some (k, u, s) ∉ B),
      ∃ (w : P9Vert) (hw : w.1 ∉ B0) (t : Fin 3),
        G'.Reachable ⟨some (k, u, s), hx⟩ ⟨some (k, w, t), havoid w t hw⟩ := by
    intro u s hx
    by_cases hu : u.1 ∉ B0
    · exact ⟨u, hu, s, Reachable.refl _⟩
    · rw [not_not] at hu
      have hu_mem : u.1 ∈ (B.filter (fun x => inCopy k x = true)).image p9proj := by
        rcases Finset.mem_insert.mp hu with h10 | him
        · exact False.elim (u.2 h10)
        · exact him
      rcases Finset.mem_image.mp hu_mem with ⟨bx, hbx, hbx_eq⟩
      have hbx_copy : inCopy k bx = true := (Finset.mem_filter.mp hbx).2
      have hbx_inB : bx ∈ B := (Finset.mem_filter.mp hbx).1
      cases bx with
      | none => simp [inCopy] at hbx_copy
      | some bp =>
        rcases bp with ⟨bk, bu, bs⟩
        have hbk : bk = k := of_decide_eq_true hbx_copy
        subst bk
        have hbu : bu = u := Subtype.ext hbx_eq
        subst bu
        have hbs_ne : bs ≠ s := by intro h; subst h; exact hx hbx_inB
        have hB_eq_copy : B.filter (fun x => inCopy k x = true) = {some (k, u, bs)} := by
          refine Finset.eq_of_subset_of_card_le (fun z hz => ?_)
            (by rw [Finset.card_singleton]; exact Finset.card_pos.mpr ⟨some (k, u, bs), hbx⟩)
          by_contra hnz
          have h2le : 2 ≤ (B.filter (fun x => inCopy k x = true)).card :=
            Finset.one_lt_card.mpr ⟨some (k, u, bs), hbx, z, hz, by
              intro h; exact hnz (Finset.mem_singleton.mpr h.symm)⟩
          omega
        have hs_other_notB : ∀ s' : Fin 3, s' ≠ bs → some (k, u, s') ∉ B := by
          intro s' hs' hm
          have hmem : some (k, u, s') ∈ B.filter (fun x => inCopy k x = true) :=
            Finset.mem_filter.mpr ⟨hm, by simp [inCopy]⟩
          rw [hB_eq_copy, Finset.mem_singleton] at hmem
          exact hs' (Prod.ext_iff.mp (Prod.ext_iff.mp (Option.some.inj hmem)).2).2
        have hex_int : ∃ t : Fin 3, t ≠ bs ∧ p10Nbr u.1 t ≠ (1, 0) := by
          by_cases h10_1 : p10Nbr u.1 (bs + 1) = (1, 0)
          · refine ⟨bs + 2, by fin_cases bs <;> decide, ?_⟩
            intro h10_2
            have a1 := congrArg (fun z => p10Nbr z (oppSlot (bs + 1))) h10_1
            have a2 := congrArg (fun z => p10Nbr z (oppSlot (bs + 2))) h10_2
            rw [p10Nbr_invol] at a1 a2
            have hopp := p10Nbr_inj (1, 0) (a1.symm.trans a2)
            fin_cases bs <;> simp [oppSlot] at hopp
          · exact ⟨bs + 1, by fin_cases bs <;> decide, h10_1⟩
        obtain ⟨t, htbs, ht10⟩ := hex_int
        have hwt_notB0 : p10Nbr u.1 t ∉ B0 := by
          rw [Finset.mem_insert]
          rintro (h10 | him)
          · exact ht10 h10
          · rcases Finset.mem_image.mp him with ⟨z, hz, heqz⟩
            rw [hB_eq_copy, Finset.mem_singleton] at hz
            subst hz
            exact p10Nbr_ne u.1 t heqz.symm
        have hr_tri : G'.Reachable ⟨some (k, u, s), hx⟩
            ⟨some (k, u, t), hs_other_notB t htbs⟩ := by
          by_cases hst : s = t
          · subst hst; exact Reachable.refl _
          · have hadj : G'.Adj ⟨some (k, u, s), hx⟩
                ⟨some (k, u, t), hs_other_notB t htbs⟩ := g82_copy_tri_edge k u hst
            exact hadj.reachable
        have hadj_int : G'.Adj ⟨some (k, u, t), hs_other_notB t htbs⟩
            ⟨some (k, ⟨p10Nbr u.1 t, ht10⟩, oppSlot t),
              havoid ⟨p10Nbr u.1 t, ht10⟩ (oppSlot t) hwt_notB0⟩ :=
          g82_copy_int_edge k u t ht10
        exact ⟨⟨p10Nbr u.1 t, ht10⟩, hwt_notB0, oppSlot t, hr_tri.trans hadj_int.reachable⟩
  rcases p1 with ⟨u1, s1⟩
  rcases p2 with ⟨u2, s2⟩
  obtain ⟨w1, hw1, t1, hr1⟩ := hto_clean u1 s1 h1
  obtain ⟨w2, hw2, t2, hr2⟩ := hto_clean u2 s2 h2
  obtain ⟨pw⟩ := p10_is3Conn.2 B0 hB0_card w1.1 w2.1 hw1 hw2
  have hmid := g82_copy_walk_lift B k B0 h10_B0 havoid pw t1 t2 w1.2 w2.2
  exact (hr1.trans hmid).trans hr2.symm

theorem g82_is3Conn : IsThreeVertexConn g82Graph := by
  refine ⟨by rw [g82_card_vert]; decide, fun B hB u v hu hv => ?_⟩
  let G' := g82Graph.induce {x : G82Vert | x ∉ B}
  have hcopy_clean_or : ∀ (k0 : Fin 3), 2 ≤ (B.filter (fun x => inCopy k0 x = true)).card →
      (none ∉ B ∧ ∀ k : Fin 3, k ≠ k0 → ∀ p : P9Vert × Fin 3, some (k, p) ∉ B) := by
    intro k0 hk2
    have hnone_sub : B.filter (fun x => inCopy k0 x = true) = B := by
      refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    constructor
    · intro hm
      rw [← hnone_sub] at hm
      have hc := (Finset.mem_filter.mp hm).2
      simp [inCopy] at hc
    · intro k hkk0 p hm
      rw [← hnone_sub] at hm
      have hc := (Finset.mem_filter.mp hm).2
      simp [inCopy] at hc
      exact hkk0 hc
  by_cases hcaseB : ∃ k0 : Fin 3, 2 ≤ (B.filter (fun x => inCopy k0 x = true)).card
  · obtain ⟨k0, hk0⟩ := hcaseB
    obtain ⟨hnone, hother⟩ := hcopy_clean_or k0 hk0
    have hreach_none : ∀ (x : G82Vert) (hx : x ∉ B), G'.Reachable ⟨x, hx⟩ ⟨none, hnone⟩ := by
      intro x hx
      cases x with
      | none => exact Reachable.refl _
      | some kp =>
        rcases kp with ⟨k, u, s⟩
        by_cases hkk0 : k = k0
        · subst hkk0
          let inBT : P10Vert × Fin 3 → Bool := fun p =>
            if h : p.1 ≠ (1, 0) then decide (some (k, ⟨p.1, h⟩, p.2) ∈ B) else false
          let BT : Finset (P10Vert × Fin 3) := Finset.univ.filter (fun p => inBT p = true)
          have hmem_BT : ∀ p : P10Vert × Fin 3,
              p ∈ BT ↔ ∃ h : p.1 ≠ (1, 0), some (k, ⟨p.1, h⟩, p.2) ∈ B := by
            intro p
            simp only [BT, inBT, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with h
            · simp only [decide_eq_true_eq]
              exact ⟨fun hm => ⟨h, hm⟩, fun ⟨_, hm⟩ => hm⟩
            · exact ⟨fun hf => absurd hf (by decide), fun ⟨hp, _⟩ => h hp⟩
          have hBT_le : BT.card ≤ 2 := by
            have hle : BT.card ≤ B.card := by
              refine Finset.card_le_card_of_injOn (fun p =>
                if h : p.1 ≠ (1, 0) then some (k, ⟨p.1, h⟩, p.2) else none) ?_ ?_
              · rintro ⟨pv, ps⟩ hp
                obtain ⟨hp10, hmem⟩ := (hmem_BT _).mp hp
                dsimp only
                rw [dif_pos hp10]
                exact hmem
              · rintro ⟨p1v, p1s⟩ h1 ⟨p2v, p2s⟩ h2 heq
                obtain ⟨h10_1, _⟩ := (hmem_BT _).mp h1
                obtain ⟨h10_2, _⟩ := (hmem_BT _).mp h2
                dsimp only at heq
                rw [dif_pos h10_1, dif_pos h10_2] at heq
                have := Prod.ext_iff.mp (Prod.ext_iff.mp (Option.some.inj heq)).2
                exact Prod.ext (congrArg Subtype.val this.1) this.2
            exact hle.trans hB
          have hus_notBT : (u.1, s) ∉ BT := by
            intro hm
            obtain ⟨_, hmem⟩ := (hmem_BT _).mp hm
            exact hx hmem
          have h10_notBT : ((1, 0), 0) ∉ BT := by
            intro hm
            obtain ⟨h10, _⟩ := (hmem_BT _).mp hm
            exact h10 rfl
          obtain ⟨w⟩ := p10Tri_is3Conn.2 BT hBT_le (u.1, s) ((1, 0), 0) hus_notBT h10_notBT
          have ha_notB_fn : ∀ (a : {p : P10Vert × Fin 3 // p ∉ BT}) (ha : a.1.1 ≠ (1, 0)),
              some (k, ⟨a.1.1, ha⟩, a.1.2) ∉ B := fun a ha hm =>
            a.2 ((hmem_BT a.1).mpr ⟨ha, hm⟩)
          have hexit : ∀ {a b : {p : P10Vert × Fin 3 // p ∉ BT}},
              (p10TriGraph.induce {p : P10Vert × Fin 3 | p ∉ BT}).Walk a b →
              (ha : a.1.1 ≠ (1, 0)) → b.1.1 = (1, 0) →
              ∃ (y : G82Vert) (hyB : y ∉ B), inCopy k y = false ∧
                G'.Reachable ⟨some (k, ⟨a.1.1, ha⟩, a.1.2), ha_notB_fn a ha⟩ ⟨y, hyB⟩ := by
            intro a b pw ha hb
            induction pw with
            | @nil a => exact False.elim (ha hb)
            | @cons a m c ham q ih =>
              by_cases hm10 : m.1.1 = (1, 0)
              · rcases ham with ⟨hsame, _⟩ | ⟨hm_nbr, hm_opp⟩
                · exact False.elim (ha (hsame.trans hm10))
                · have hport : p10Nbr a.1.1 a.1.2 = (1, 0) := hm_nbr.symm.trans hm10
                  have hap : (⟨a.1.1, ha⟩, a.1.2) = port0 ∨
                      (⟨a.1.1, ha⟩, a.1.2) = port1 ∨ (⟨a.1.1, ha⟩, a.1.2) = port2 :=
                    (port_p10Nbr_eq_10 _).mp hport
                  rcases hap with hp0 | hp1 | hp2
                  · refine ⟨none, hnone, rfl, ?_⟩
                    have hadj_g : g82Graph.Adj (some (k, ⟨a.1.1, ha⟩, a.1.2)) none := by
                      rw [hp0]
                      exact (g82_hub_port0 k).symm
                    have hadj : G'.Adj ⟨some (k, ⟨a.1.1, ha⟩, a.1.2), ha_notB_fn a ha⟩ ⟨none, hnone⟩ :=
                      hadj_g
                    exact hadj.reachable
                  · have hne_k : k + 1 ≠ k := by fin_cases k <;> decide
                    have hdest_notB : some (k + 1, port2) ∉ B := hother (k + 1) hne_k port2
                    refine ⟨some (k + 1, port2), hdest_notB, by simp [inCopy, hne_k], ?_⟩
                    have hadj_g : g82Graph.Adj (some (k, ⟨a.1.1, ha⟩, a.1.2)) (some (k + 1, port2)) := by
                      rw [hp1]
                      exact g82_ring_port12 k
                    have hadj : G'.Adj ⟨some (k, ⟨a.1.1, ha⟩, a.1.2), ha_notB_fn a ha⟩
                        ⟨some (k + 1, port2), hdest_notB⟩ := hadj_g
                    exact hadj.reachable
                  · have hne_k : k - 1 ≠ k := by fin_cases k <;> decide
                    have hdest_notB : some (k - 1, port1) ∉ B := hother (k - 1) hne_k port1
                    refine ⟨some (k - 1, port1), hdest_notB, by simp [inCopy, hne_k], ?_⟩
                    have hadj_g : g82Graph.Adj (some (k, ⟨a.1.1, ha⟩, a.1.2)) (some (k - 1, port1)) := by
                      rw [hp2]
                      have hr := (g82_ring_port12 (k - 1)).symm
                      have hkeq : (k - 1) + 1 = k := by fin_cases k <;> decide
                      rwa [hkeq] at hr
                    have hadj : G'.Adj ⟨some (k, ⟨a.1.1, ha⟩, a.1.2), ha_notB_fn a ha⟩
                        ⟨some (k - 1, port1), hdest_notB⟩ := hadj_g
                    exact hadj.reachable
              · obtain ⟨y, hyB, hy_out, hry⟩ := ih hm10 hb
                have hadj : G'.Adj ⟨some (k, ⟨a.1.1, ha⟩, a.1.2), ha_notB_fn a ha⟩
                    ⟨some (k, ⟨m.1.1, hm10⟩, m.1.2), ha_notB_fn m hm10⟩ := by
                  rcases ham with ⟨hsame, hne⟩ | ⟨hm_nbr, hm_opp⟩
                  · have hsub : (⟨m.1.1, hm10⟩ : P9Vert) = ⟨a.1.1, ha⟩ := Subtype.ext hsame.symm
                    have hadj_g : g82Graph.Adj (some (k, ⟨a.1.1, ha⟩, a.1.2))
                        (some (k, ⟨m.1.1, hm10⟩, m.1.2)) := by
                      rw [hsub]
                      exact g82_copy_tri_edge k ⟨a.1.1, ha⟩ hne
                    exact hadj_g
                  · change g82Graph.Adj _ _
                    have hsub : (⟨p10Nbr a.1.1 a.1.2, hm_nbr ▸ hm10⟩ : P9Vert) = ⟨m.1.1, hm10⟩ :=
                      Subtype.ext hm_nbr.symm
                    have had := g82_copy_int_edge k ⟨a.1.1, ha⟩ a.1.2 (hm_nbr ▸ hm10)
                    have hm_opp' : m.1.2 = oppSlot a.1.2 := hm_opp
                    rw [hsub, ← hm_opp'] at had
                    exact had
                exact ⟨y, hyB, hy_out, hadj.reachable.trans hry⟩
          obtain ⟨y, hyB, hy_out, hxy⟩ := hexit w u.2 rfl
          have hy_none : G'.Reachable ⟨y, hyB⟩ ⟨none, hnone⟩ := by
            cases y with
            | none => exact Reachable.refl _
            | some ykp =>
              rcases ykp with ⟨yk, yu, ys⟩
              have hyk : yk ≠ k := fun heq => by simp [inCopy, heq] at hy_out
              have hzero : (B.filter (fun x => inCopy yk x = true)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro z hz
                rcases Finset.mem_filter.mp hz with ⟨hzB, hzc⟩
                cases z with
                | none => exact hnone hzB
                | some zp =>
                  have heqz : zp.1 = yk := of_decide_eq_true hzc
                  exact hother yk hyk (zp.2) (heqz ▸ hzB)
              have hr_p0 := g82_copy_minus_one_connected B yk (by omega) hyB (hother yk hyk port0)
              have hadj_h : G'.Adj ⟨some (yk, port0), hother yk hyk port0⟩ ⟨none, hnone⟩ :=
                (g82_hub_port0 yk).symm
              exact hr_p0.trans hadj_h.reachable
          exact hxy.trans hy_none
        · have hzero : (B.filter (fun x => inCopy k x = true)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hzB, hzc⟩
            cases z with
            | none => exact hnone hzB
            | some zp =>
              have heqz : zp.1 = k := of_decide_eq_true hzc
              exact hother k hkk0 zp.2 (heqz ▸ hzB)
          have hr_p0 := g82_copy_minus_one_connected B k (by omega) hx (hother k hkk0 port0)
          have hadj_h : G'.Adj ⟨some (k, port0), hother k hkk0 port0⟩ ⟨none, hnone⟩ :=
            (g82_hub_port0 k).symm
          exact hr_p0.trans hadj_h.reachable
    exact (hreach_none u hu).trans (hreach_none v hv).symm
  · push Not at hcaseB
    have hcopy_le1 : ∀ k : Fin 3, (B.filter (fun x => inCopy k x = true)).card ≤ 1 := fun k => by
      have := hcaseB k; omega
    by_cases hnone : none ∉ B
    · have hreach_none : ∀ (x : G82Vert) (hx : x ∉ B), G'.Reachable ⟨x, hx⟩ ⟨none, hnone⟩ := by
        intro x hx
        cases x with
        | none => exact Reachable.refl _
        | some kp =>
          rcases kp with ⟨k, u, s⟩
          by_cases hp0 : some (k, port0) ∉ B
          · have hadj_h : G'.Adj ⟨some (k, port0), hp0⟩ ⟨none, hnone⟩ := (g82_hub_port0 k).symm
            exact (g82_copy_minus_one_connected B k (hcopy_le1 k) hx hp0).trans hadj_h.reachable
          · rw [not_not] at hp0
            have hB_other : ∀ y1 y2 : G82Vert, y1 ≠ y2 → y1 ≠ some (k, port0) → y2 ≠ some (k, port0) →
                (y1 ∉ B ∨ y2 ∉ B) := by
              intro y1 y2 h12 h1p h2p
              by_contra hboth
              rw [not_or, not_not, not_not] at hboth
              have hsub : ({some (k, port0), y1, y2} : Finset G82Vert) ⊆ B := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;> tauto
              have h3 : ({some (k, port0), y1, y2} : Finset G82Vert).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                · exact Finset.notMem_singleton.mpr h12
                · simp [Finset.mem_insert, Finset.mem_singleton, h1p.symm, h2p.symm]
              have := Finset.card_le_card hsub
              omega
            have hp1_notB : some (k, port1) ∉ B := by
              intro hm
              have h2 : 2 ≤ (B.filter (fun x => inCopy k x = true)).card := Finset.one_lt_card.mpr
                ⟨some (k, port0), Finset.mem_filter.mpr ⟨hp0, by simp [inCopy]⟩,
                 some (k, port1), Finset.mem_filter.mpr ⟨hm, by simp [inCopy]⟩,
                 fun h => by
                   have hp : port0 = port1 := (Prod.ext_iff.mp (Option.some.inj h)).2
                   exact absurd hp (by decide)⟩
              have := hcopy_le1 k; omega
            have hp2_notB : some (k, port2) ∉ B := by
              intro hm
              have h2 : 2 ≤ (B.filter (fun x => inCopy k x = true)).card := Finset.one_lt_card.mpr
                ⟨some (k, port0), Finset.mem_filter.mpr ⟨hp0, by simp [inCopy]⟩,
                 some (k, port2), Finset.mem_filter.mpr ⟨hm, by simp [inCopy]⟩,
                 fun h => by
                   have hp : port0 = port2 := (Prod.ext_iff.mp (Option.some.inj h)).2
                   exact absurd hp (by decide)⟩
              have := hcopy_le1 k; omega
            have hne_k1 : k + 1 ≠ k := by fin_cases k <;> decide
            have hne_km1 : k - 1 ≠ k := by fin_cases k <;> decide
            have hne_pm : k + 1 ≠ k - 1 := by fin_cases k <;> decide
            have hk_other : (∃ _ : some (k + 1, port2) ∉ B ∧ some (k + 1, port0) ∉ B, True) ∨
                (∃ _ : some (k - 1, port1) ∉ B ∧ some (k - 1, port0) ∉ B, True) := by
              by_cases hgood1 : some (k + 1, port2) ∉ B ∧ some (k + 1, port0) ∉ B
              · exact Or.inl ⟨hgood1, trivial⟩
              · rw [not_and_or, not_not, not_not] at hgood1
                refine Or.inr ⟨⟨?_, ?_⟩, trivial⟩
                · rcases hgood1 with hm | hm
                  · exact (hB_other (some (k + 1, port2)) (some (k - 1, port1))
                      (fun h => hne_pm (Prod.ext_iff.mp (Option.some.inj h)).1)
                      (fun h => hne_k1 (Prod.ext_iff.mp (Option.some.inj h)).1)
                      (fun h => hne_km1 (Prod.ext_iff.mp (Option.some.inj h)).1)).resolve_left (not_not.mpr hm)
                  · exact (hB_other (some (k + 1, port0)) (some (k - 1, port1))
                      (fun h => hne_pm (Prod.ext_iff.mp (Option.some.inj h)).1)
                      (fun h => hne_k1 (Prod.ext_iff.mp (Option.some.inj h)).1)
                      (fun h => hne_km1 (Prod.ext_iff.mp (Option.some.inj h)).1)).resolve_left (not_not.mpr hm)
                · rcases hgood1 with hm | hm
                  · exact (hB_other (some (k + 1, port2)) (some (k - 1, port0))
                      (fun h => hne_pm (Prod.ext_iff.mp (Option.some.inj h)).1)
                      (fun h => hne_k1 (Prod.ext_iff.mp (Option.some.inj h)).1)
                      (fun h => hne_km1 (Prod.ext_iff.mp (Option.some.inj h)).1)).resolve_left (not_not.mpr hm)
                  · exact (hB_other (some (k + 1, port0)) (some (k - 1, port0))
                      (fun h => hne_pm (Prod.ext_iff.mp (Option.some.inj h)).1)
                      (fun h => hne_k1 (Prod.ext_iff.mp (Option.some.inj h)).1)
                      (fun h => hne_km1 (Prod.ext_iff.mp (Option.some.inj h)).1)).resolve_left (not_not.mpr hm)
            rcases hk_other with ⟨⟨ha1, ha2⟩, _⟩ | ⟨⟨hb1, hb2⟩, _⟩
            · have hadj1 : G'.Adj ⟨some (k, port1), hp1_notB⟩ ⟨some (k + 1, port2), ha1⟩ :=
                g82_ring_port12 k
              have hadj2 : G'.Adj ⟨some (k + 1, port0), ha2⟩ ⟨none, hnone⟩ :=
                (g82_hub_port0 (k + 1)).symm
              exact ((g82_copy_minus_one_connected B k (hcopy_le1 k) hx hp1_notB).trans
                hadj1.reachable).trans
                ((g82_copy_minus_one_connected B (k + 1) (hcopy_le1 (k + 1)) ha1 ha2).trans
                  hadj2.reachable)
            · have hr1 := g82_copy_minus_one_connected B k (hcopy_le1 k) hx hp2_notB
              have hadj_ring : G'.Adj ⟨some (k, port2), hp2_notB⟩ ⟨some (k - 1, port1), hb1⟩ := by
                change g82Graph.Adj _ _
                have hring := (g82_ring_port12 (k - 1)).symm
                have hkeq : (k - 1) + 1 = k := by fin_cases k <;> decide
                rwa [hkeq] at hring
              have hadj2 : G'.Adj ⟨some (k - 1, port0), hb2⟩ ⟨none, hnone⟩ :=
                (g82_hub_port0 (k - 1)).symm
              exact (hr1.trans hadj_ring.reachable).trans
                ((g82_copy_minus_one_connected B (k - 1) (hcopy_le1 (k - 1)) hb1 hb2).trans
                  hadj2.reachable)
      exact (hreach_none u hu).trans (hreach_none v hv).symm
    · rw [not_not] at hnone
      have hcopies_all_le1 : ∀ y1 y2 : G82Vert, y1 ≠ y2 → y1 ≠ none → y2 ≠ none → (y1 ∉ B ∨ y2 ∉ B) := by
        intro y1 y2 h12 h1n h2n
        by_contra hboth
        rw [not_or, not_not, not_not] at hboth
        have hsub : ({none, y1, y2} : Finset G82Vert) ⊆ B := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> tauto
        have h3 : ({none, y1, y2} : Finset G82Vert).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · exact Finset.notMem_singleton.mpr h12
          · simp [Finset.mem_insert, Finset.mem_singleton, h1n.symm, h2n.symm]
        have := Finset.card_le_card hsub
        omega
      have hex_clean : ∃ k_clean : Fin 3, ∀ p : P9Vert × Fin 3, some (k_clean, p) ∉ B := by
        by_contra hnone_c
        push Not at hnone_c
        choose p0 hp0 using hnone_c 0
        choose p1 hp1 using hnone_c 1
        exact (hcopies_all_le1 (some (0, p0)) (some (1, p1))
          (fun h => by
            have h01 : (0 : Fin 3) = 1 := (Prod.ext_iff.mp (Option.some.inj h)).1
            exact absurd h01 (by decide))
          (by simp) (by simp)).elim (fun h => h hp0) (fun h => h hp1)
      obtain ⟨kc, hkc⟩ := hex_clean
      have hreach_kc : ∀ (x : G82Vert) (hx : x ∉ B),
          G'.Reachable ⟨x, hx⟩ ⟨some (kc, port1), hkc port1⟩ := by
        intro x hx
        cases x with
        | none => exact False.elim (hx hnone)
        | some kp =>
          rcases kp with ⟨k, u, s⟩
          by_cases hkeq : k = kc
          · subst hkeq
            exact g82_copy_minus_one_connected B k (hcopy_le1 k) hx (hkc port1)
          · by_cases hk1 : k + 1 = kc
            · subst hk1
              by_cases hp1 : some (k, port1) ∉ B
              · have hadj : G'.Adj ⟨some (k, port1), hp1⟩ ⟨some (k + 1, port2), hkc port2⟩ :=
                  g82_ring_port12 k
                exact (g82_copy_minus_one_connected B k (hcopy_le1 k) hx hp1).trans
                  (hadj.reachable.trans
                    (g82_copy_minus_one_connected B (k + 1) (hcopy_le1 (k + 1)) (hkc port2) (hkc port1)))
              · rw [not_not] at hp1
                have hp2 : some (k, port2) ∉ B :=
                  (hcopies_all_le1 (some (k, port1)) (some (k, port2))
                    (fun h => by
                      have hp : port1 = port2 := (Prod.ext_iff.mp (Option.some.inj h)).2
                      exact absurd hp (by decide))
                    (by simp) (by simp)).resolve_left (not_not.mpr hp1)
                have hne_km1 : k - 1 ≠ k := by fin_cases k <;> decide
                have h3rd1 : some (k - 1, port1) ∉ B :=
                  (hcopies_all_le1 (some (k, port1)) (some (k - 1, port1))
                    (fun h => hne_km1 (Prod.ext_iff.mp (Option.some.inj h)).1.symm)
                    (by simp) (by simp)).resolve_left (not_not.mpr hp1)
                have h3rd2 : some (k - 1, port2) ∉ B :=
                  (hcopies_all_le1 (some (k, port1)) (some (k - 1, port2))
                    (fun h => hne_km1 (Prod.ext_iff.mp (Option.some.inj h)).1.symm)
                    (by simp) (by simp)).resolve_left (not_not.mpr hp1)
                have hadj_a : G'.Adj ⟨some (k, port2), hp2⟩ ⟨some (k - 1, port1), h3rd1⟩ := by
                  change g82Graph.Adj _ _
                  have hring := (g82_ring_port12 (k - 1)).symm
                  have hkeq2 : (k - 1) + 1 = k := by fin_cases k <;> decide
                  rwa [hkeq2] at hring
                have hadj_b : G'.Adj ⟨some (k - 1, port2), h3rd2⟩ ⟨some (k + 1, port1), hkc port1⟩ := by
                  change g82Graph.Adj _ _
                  have hring := (g82_ring_port12 (k + 1)).symm
                  have hkeq2 : (k + 1) + 1 = k - 1 := by fin_cases k <;> decide
                  rwa [hkeq2] at hring
                exact ((g82_copy_minus_one_connected B k (hcopy_le1 k) hx hp2).trans
                  hadj_a.reachable).trans
                  ((g82_copy_minus_one_connected B (k - 1) (hcopy_le1 (k - 1)) h3rd1 h3rd2).trans
                    hadj_b.reachable)
            · have hk_eq : k - 1 = kc := by
                fin_cases k <;> fin_cases kc <;>
                  first | exact absurd rfl hkeq | exact absurd (by decide) hk1 | decide
              subst hk_eq
              by_cases hp2 : some (k, port2) ∉ B
              · have hadj : G'.Adj ⟨some (k, port2), hp2⟩ ⟨some (k - 1, port1), hkc port1⟩ := by
                  change g82Graph.Adj _ _
                  have hring := (g82_ring_port12 (k - 1)).symm
                  have hkeq2 : (k - 1) + 1 = k := by fin_cases k <;> decide
                  rwa [hkeq2] at hring
                exact (g82_copy_minus_one_connected B k (hcopy_le1 k) hx hp2).trans hadj.reachable
              · rw [not_not] at hp2
                have hp1 : some (k, port1) ∉ B :=
                  (hcopies_all_le1 (some (k, port2)) (some (k, port1))
                    (fun h => by
                      have hp : port2 = port1 := (Prod.ext_iff.mp (Option.some.inj h)).2
                      exact absurd hp (by decide))
                    (by simp) (by simp)).resolve_left (not_not.mpr hp2)
                have hne_kp1 : k + 1 ≠ k := by fin_cases k <;> decide
                have h3rd1 : some (k + 1, port2) ∉ B :=
                  (hcopies_all_le1 (some (k, port2)) (some (k + 1, port2))
                    (fun h => hne_kp1 (Prod.ext_iff.mp (Option.some.inj h)).1.symm)
                    (by simp) (by simp)).resolve_left (not_not.mpr hp2)
                have h3rd2 : some (k + 1, port1) ∉ B :=
                  (hcopies_all_le1 (some (k, port2)) (some (k + 1, port1))
                    (fun h => hne_kp1 (Prod.ext_iff.mp (Option.some.inj h)).1.symm)
                    (by simp) (by simp)).resolve_left (not_not.mpr hp2)
                have hadj_a : G'.Adj ⟨some (k, port1), hp1⟩ ⟨some (k + 1, port2), h3rd1⟩ :=
                  g82_ring_port12 k
                have hadj_b : G'.Adj ⟨some (k + 1, port1), h3rd2⟩ ⟨some (k - 1, port2), hkc port2⟩ := by
                  change g82Graph.Adj _ _
                  have hkeq2 : (k + 1) + 1 = k - 1 := by fin_cases k <;> decide
                  have hring := g82_ring_port12 (k + 1)
                  rwa [hkeq2] at hring
                exact ((g82_copy_minus_one_connected B k (hcopy_le1 k) hx hp1).trans
                  hadj_a.reachable).trans
                  ((g82_copy_minus_one_connected B (k + 1) (hcopy_le1 (k + 1)) h3rd1 h3rd2).trans
                    (hadj_b.reachable.trans (g82_copy_minus_one_connected B (k - 1) (hcopy_le1 (k - 1))
                      (hkc port2) (hkc port1))))
      exact (hreach_kc u hu).trans (hreach_kc v hv).symm

end G82Graph

section G82NoDomTrail

private lemma all_same_of_crossings_zero {V : Type} (S : V → Bool) (a : V) (t : List V)
    (hz : crossings S (a :: t) = 0) : ∀ x ∈ a :: t, S x = S a := by
  induction t generalizing a with
  | nil => intro x hx; simp only [List.mem_singleton] at hx; subst hx; rfl
  | cons b r ih =>
    dsimp [crossings] at hz
    by_cases hab : S a = S b
    · rw [if_neg (not_not.mpr hab), Nat.zero_add] at hz
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hb | hr
      · rfl
      · subst hb; exact hab.symm
      · exact (ih b hz x (List.mem_cons_of_mem b hr)).trans hab.symm
    · rw [if_pos hab] at hz
      omega

private lemma crossings_ge_one_of_diff {V : Type} (S : V → Bool) (L : List V)
    {x y : V} (hx : x ∈ L) (hy : y ∈ L) (hxy : S x ≠ S y) :
    1 ≤ crossings S L := by
  by_contra hz
  have hzero : crossings S L = 0 := by omega
  cases L with
  | nil => cases hx
  | cons a t =>
    have h1 := all_same_of_crossings_zero S a t hzero x hx
    have h2 := all_same_of_crossings_zero S a t hzero y hy
    exact hxy (h1.trans h2.symm)

private lemma crossings_ge_two_of_f_t_f {V : Type} (S : V → Bool) (L : List V) (hL : L ≠ [])
    (hh : S (L.head hL) = false) (hl : S (L.getLast hL) = false)
    {x : V} (hx : x ∈ L) (hx1 : S x = true) :
    2 ≤ crossings S L := by
  have hev : Even (crossings S L) := even_crossings_of_endpoints_outside S L hL hh hl
  have h1 : 1 ≤ crossings S L :=
    crossings_ge_one_of_diff S L hx (List.head_mem hL) (by rw [hx1, hh]; decide)
  obtain ⟨k, hk⟩ := hev
  omega

private lemma crossings_ge_three_of_reentry {V : Type} (S : V → Bool) (L : List V) :
    ∀ (hL : L ≠ []), S (L.getLast hL) = false →
      ∀ (i j k : ℕ) (hk : k < L.length) (hij : i < j) (hjk : j < k),
      S (L[i]'(by omega)) = true → S (L[j]'(by omega)) = false → S (L[k]'hk) = true →
      3 ≤ crossings S L := by
  induction L with
  | nil => intro hL; exact False.elim (hL rfl)
  | @cons a t ih =>
    intro hL hl i j k hk hij hjk hi hj hkv
    cases t with
    | nil => simp at hk; omega
    | @cons b r =>
      have hbr : b :: r ≠ [] := List.cons_ne_nil b r
      have hl' : S ((b :: r).getLast hbr) = false := hl
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hi
        cases j with
        | zero => omega
        | succ j' =>
          dsimp [crossings]
          by_cases hSb : S b = true
          · rw [if_neg (by rw [hi, hSb]; simp), Nat.zero_add]
            cases k with
            | zero => omega
            | succ k' =>
              simp only [List.getElem_cons_succ] at hj hkv
              cases j' with
              | zero =>
                exact False.elim (by simp [hSb] at hj)
              | succ j'' =>
                exact ih hbr hl' 0 (j'' + 1) k' (by simpa using hk) (by omega) (by omega)
                  (by simp [hSb]) hj hkv
          · have hSb_f : S b = false := Bool.eq_false_iff.mpr hSb
            rw [if_pos (by rw [hi, hSb_f]; simp)]
            cases k with
            | zero => omega
            | succ k' =>
              simp only [List.getElem_cons_succ] at hkv
              have hk_in : (b :: r)[k']'(by simpa using hk) ∈ b :: r := List.getElem_mem _
              have h2 := crossings_ge_two_of_f_t_f S (b :: r) hbr
                (by simpa using hSb_f) hl' hk_in hkv
              omega
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          cases k with
          | zero => omega
          | succ k' =>
            simp only [List.getElem_cons_succ] at hi hj hkv
            have h3 := ih hbr hl' i' j' k' (by simpa using hk) (by omega) (by omega) hi hj hkv
            dsimp [crossings]
            omega

private lemma crossings_ge_four_of_mid_reentry {V : Type} (S : V → Bool) (L : List V) :
    ∀ (hL : L ≠ []), S (L.head hL) = false → S (L.getLast hL) = false →
      ∀ (i j k : ℕ) (hk : k < L.length) (hij : i < j) (hjk : j < k),
      S (L[i]'(by omega)) = true → S (L[j]'(by omega)) = false → S (L[k]'hk) = true →
      4 ≤ crossings S L := by
  induction L with
  | nil => intro hL; exact False.elim (hL rfl)
  | @cons a t ih =>
    intro hL hh hl i j k hk hij hjk hi hj hkv
    cases t with
    | nil => simp at hk; omega
    | @cons b r =>
      have hbr : b :: r ≠ [] := List.cons_ne_nil b r
      have hl' : S ((b :: r).getLast hbr) = false := hl
      simp only [List.head_cons] at hh
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hi
        rw [hh] at hi
        exact absurd hi (by decide)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          cases k with
          | zero => omega
          | succ k' =>
            simp only [List.getElem_cons_succ] at hi hj hkv
            dsimp [crossings]
            cases i' with
            | zero =>
              simp only [List.getElem_cons_zero] at hi
              rw [if_pos (by rw [hh, hi]; simp)]
              have h3 := crossings_ge_three_of_reentry S (b :: r) hbr hl' 0 j' k'
                (by simpa using hk) (by omega) (by omega) (by simpa using hi) hj hkv
              omega
            | succ i'' =>
              by_cases hb : S b = false
              · rw [if_neg (by rw [hh, hb]; simp), Nat.zero_add]
                exact ih hbr (by simpa using hb) hl' (i'' + 1) j' k'
                  (by simpa using hk) (by omega) (by omega) hi hj hkv
              · have hb1 : S b = true := Bool.eq_true_of_not_eq_false hb
                rw [if_pos (by rw [hh, hb1]; simp)]
                have h3 := crossings_ge_three_of_reentry S (b :: r) hbr hl' (i'' + 1) j' k'
                  (by simpa using hk) (by omega) (by omega) hi hj hkv
                omega

private lemma crossings_le_cut_card {V : Type} [DecidableEq V] (S : V → Bool) (L : List V) :
    (trailEdges L).Nodup → ∀ (C : Finset (Sym2 V)),
      (∀ a b : V, s(a, b) ∈ trailEdges L → S a ≠ S b → s(a, b) ∈ C) →
      crossings S L ≤ C.card := by
  induction L with
  | nil => intro _ _ _; simp [crossings]
  | @cons a t ih =>
    intro hnd C hcut
    cases t with
    | nil => simp [crossings]
    | @cons b r =>
      dsimp [trailEdges] at hnd
      have hnd' : s(a, b) ∉ trailEdges (b :: r) ∧ (trailEdges (b :: r)).Nodup :=
        List.nodup_cons.mp hnd
      dsimp [crossings]
      by_cases hab : S a = S b
      · rw [if_neg (not_not.mpr hab), Nat.zero_add]
        exact ih hnd'.2 C fun x y hx hxy =>
          hcut x y (List.mem_cons_of_mem _ hx) hxy
      · rw [if_pos hab]
        have hmemC : s(a, b) ∈ C := hcut a b (List.mem_cons_self) hab
        have hrec := ih hnd'.2 (C.erase s(a, b)) fun x y hx hxy => by
          refine Finset.mem_erase.mpr ⟨?_, hcut x y (List.mem_cons_of_mem _ hx) hxy⟩
          intro heq
          rw [heq] at hx
          exact hnd'.1 hx
        have hcer : (C.erase s(a, b)).card = C.card - 1 := Finset.card_erase_of_mem hmemC
        have h1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨s(a, b), hmemC⟩
        omega

private lemma extract_prefix_one_crossing {V : Type} (S : V → Bool) (L : List V) :
    ∀ (hL : L ≠ []), S (L.head hL) = true → S (L.getLast hL) = false →
      crossings S L = 1 →
      ∃ (M post : List V), L = M ++ post ∧ M ≠ [] ∧ post ≠ [] ∧
        (∀ z ∈ M, S z = true) ∧ (∀ z ∈ post, S z = false) := by
  induction L with
  | nil => intro hL; exact False.elim (hL rfl)
  | @cons a t ih =>
    intro hL hh hl hc
    simp only [List.head_cons] at hh
    cases t with
    | nil =>
      simp only [List.getLast_singleton] at hl
      rw [hh] at hl
      exact absurd hl (by decide)
    | @cons b r =>
      dsimp [crossings] at hc
      have hbr : b :: r ≠ [] := List.cons_ne_nil b r
      have hl' : S ((b :: r).getLast hbr) = false := hl
      by_cases hb : S b = true
      · rw [if_neg (by rw [hh, hb]; simp), Nat.zero_add] at hc
        obtain ⟨M', post, heq, hM', hpost, hMT, hPF⟩ := ih hbr (by simpa using hb) hl' hc
        refine ⟨a :: M', post, by rw [heq]; rfl, List.cons_ne_nil _ _, hpost, ?_, hPF⟩
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hzM
        · exact hh
        · exact hMT z hzM
      · have hbf : S b = false := Bool.eq_false_iff.mpr hb
        rw [if_pos (by rw [hh, hbf]; simp)] at hc
        have hcz : crossings S (b :: r) = 0 := by omega
        refine ⟨[a], b :: r, rfl, List.cons_ne_nil _ _, hbr, ?_, ?_⟩
        · intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact hh
        · intro z hz
          exact (all_same_of_crossings_zero S b r hcz z hz).trans hbf

private lemma extract_block_two_crossings {V : Type} (S : V → Bool) (L : List V) :
    ∀ (hL : L ≠ []), S (L.head hL) = false → S (L.getLast hL) = false →
      crossings S L = 2 →
      ∃ (pre M post : List V), L = pre ++ M ++ post ∧ pre ≠ [] ∧ M ≠ [] ∧ post ≠ [] ∧
        (∀ z ∈ pre, S z = false) ∧ (∀ z ∈ M, S z = true) ∧ (∀ z ∈ post, S z = false) := by
  induction L with
  | nil => intro hL; exact False.elim (hL rfl)
  | @cons a t ih =>
    intro hL hh hl hc
    simp only [List.head_cons] at hh
    cases t with
    | nil => simp [crossings] at hc
    | @cons b r =>
      dsimp [crossings] at hc
      have hbr : b :: r ≠ [] := List.cons_ne_nil b r
      have hl' : S ((b :: r).getLast hbr) = false := hl
      by_cases hb : S b = false
      · rw [if_neg (by rw [hh, hb]; simp), Nat.zero_add] at hc
        obtain ⟨pre', M, post, heq, hpre', hM, hpost, hPF, hMT, hPoF⟩ :=
          ih hbr (by simpa using hb) hl' hc
        refine ⟨a :: pre', M, post, by rw [heq]; rfl, List.cons_ne_nil _ _, hM, hpost, ?_, hMT, hPoF⟩
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hzp
        · exact hh
        · exact hPF z hzp
      · have hbt : S b = true := Bool.eq_true_of_not_eq_false hb
        rw [if_pos (by rw [hh, hbt]; simp)] at hc
        obtain ⟨M, post, heq, hM, hpost, hMT, hPoF⟩ :=
          extract_prefix_one_crossing S (b :: r) hbr (by simpa using hbt) hl' (by omega)
        refine ⟨[a], M, post, by rw [heq]; rfl, List.cons_ne_nil _ _, hM, hpost, ?_, hMT, hPoF⟩
        intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact hh

private lemma trailEdges_append_left {V : Type} (A B : List V) :
    ∀ e ∈ trailEdges A, e ∈ trailEdges (A ++ B) := by
  induction A with
  | nil => intro _ h; simp [trailEdges] at h
  | @cons a t ih =>
    intro e he
    cases t with
    | nil => simp [trailEdges] at he
    | @cons b r =>
      dsimp [trailEdges] at he ⊢
      rcases List.mem_cons.mp he with rfl | het
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih e het)

private lemma trailEdges_append_right {V : Type} (A B : List V) :
    ∀ e ∈ trailEdges B, e ∈ trailEdges (A ++ B) := by
  induction A with
  | nil => intro _ h; exact h
  | @cons a t ih =>
    intro e he
    cases t with
    | nil =>
      cases B with
      | nil => simp [trailEdges] at he
      | cons b r => exact List.mem_cons_of_mem _ he
    | @cons b r =>
      exact List.mem_cons_of_mem _ (ih e he)

private lemma trailEdges_mem_getElem {V : Type} (L : List V) (i : ℕ) (hi : i + 1 < L.length) :
    s(L[i]'(by omega), L[i + 1]'hi) ∈ trailEdges L := by
  induction L generalizing i with
  | nil => simp at hi
  | @cons a t ih =>
    cases t with
    | nil => simp at hi
    | @cons b r =>
      cases i with
      | zero => exact List.mem_cons_self
      | succ k =>
        simp only [List.getElem_cons_succ]
        exact List.mem_cons_of_mem _ (ih k (by simpa using hi))

private lemma getElem_trailEdges_inj {V : Type} (L : List V) (hnd : (trailEdges L).Nodup)
    {i j : ℕ} (hi : i + 1 < L.length) (hj : j + 1 < L.length) (hij : i < j) :
    s(L[i]'(by omega), L[i + 1]'hi) ≠ s(L[j]'(by omega), L[j + 1]'hj) := by
  induction L generalizing i j with
  | nil => simp at hi
  | @cons a t ih =>
    cases t with
    | nil => simp at hi
    | @cons b r =>
      dsimp [trailEdges] at hnd
      have hnd' := List.nodup_cons.mp hnd
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ k =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          intro heq
          apply hnd'.1
          rw [heq]
          exact trailEdges_mem_getElem (b :: r) k (by simpa using hj)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_succ]
          exact ih hnd'.2 (by simpa using hi) (by simpa using hj) (by omega)

private def NoReentry {α : Type} (L : List α) : Prop :=
  ∀ (i j k : ℕ) (hk : k < L.length) (hij : i < j) (hjk : j < k),
    L[i]'(by omega) = L[k]'hk → L[j]'(by omega) = L[i]'(by omega)

private lemma mem_of_mem_dedupAdj {α : Type} [DecidableEq α] (L : List α) {x : α}
    (hx : x ∈ dedupAdj L) : x ∈ L := by
  induction L with
  | nil => exact hx
  | cons a t ih =>
    cases t with
    | nil => exact hx
    | cons b r =>
      dsimp [dedupAdj] at hx
      by_cases hab : a = b
      · rw [if_pos hab] at hx
        exact List.mem_cons_of_mem a (ih hx)
      · rw [if_neg hab] at hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih hrest)

private lemma noReentry_dedupAdj_nodup {α : Type} [DecidableEq α] (L : List α)
    (hL : NoReentry L) : (dedupAdj L).Nodup := by
  induction L with
  | nil => simp [dedupAdj]
  | cons a t ih =>
    cases t with
    | nil => simp [dedupAdj]
    | cons b r =>
      have hnr_tail : NoReentry (b :: r) := fun i j k hk hij hjk hik =>
        hL (i + 1) (j + 1) (k + 1) (by simpa using hk) (by omega) (by omega) hik
      have hih := ih hnr_tail
      dsimp [dedupAdj]
      by_cases hab : a = b
      · rw [if_pos hab]; exact hih
      · rw [if_neg hab, List.nodup_cons]
        refine ⟨?_, hih⟩
        intro hm
        have hm_br := mem_of_mem_dedupAdj (b :: r) hm
        obtain ⟨idx, hidx, ha_eq⟩ := List.mem_iff_getElem.mp hm_br
        cases idx with
        | zero => exact hab ha_eq.symm
        | succ k =>
          have h01 := hL 0 1 (k + 2) (by simpa using hidx) (by omega) (by omega)
            (by simpa using ha_eq.symm)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h01
          exact hab h01.symm

private lemma dedupAdj_props_of_step {α : Type} [DecidableEq α] (P : SimpleGraph α)
    (L : List α) (hL : L ≠ [])
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length),
      L[i]'(by omega) = L[i + 1]'hi ∨ P.Adj (L[i]'(by omega)) (L[i + 1]'hi)) :
    ∃ (hd : dedupAdj L ≠ []),
      (dedupAdj L).head hd = L.head hL ∧
      (dedupAdj L).getLast hd = L.getLast hL ∧
      (∀ x ∈ L, x ∈ dedupAdj L) ∧
      (∀ (i : ℕ) (hi : i + 1 < (dedupAdj L).length),
        P.Adj ((dedupAdj L)[i]'(by omega)) ((dedupAdj L)[i + 1]'hi)) := by
  induction L with
  | nil => exact False.elim (hL rfl)
  | @cons a t ih =>
    cases t with
    | nil =>
      refine ⟨by simp [dedupAdj], rfl, rfl, fun x hx => by simpa [dedupAdj] using hx,
        fun i hi => by simp [dedupAdj] at hi⟩
    | @cons b r =>
      have hbr : b :: r ≠ [] := List.cons_ne_nil b r
      have hadj_tail : ∀ (i : ℕ) (hi : i + 1 < (b :: r).length),
          (b :: r)[i]'(by omega) = (b :: r)[i + 1]'hi ∨
            P.Adj ((b :: r)[i]'(by omega)) ((b :: r)[i + 1]'hi) := fun i hi =>
        hadj (i + 1) (by simpa using hi)
      obtain ⟨hd', hhd', hhl', hmem', hadj'⟩ := ih hbr hadj_tail
      have h0 : a = b ∨ P.Adj a b := hadj 0 (by simp)
      by_cases hab : a = b
      · refine ⟨by simpa [dedupAdj, hab] using hd', ?_, ?_, ?_, ?_⟩
        · simp only [dedupAdj, if_pos hab, List.head_cons]
          exact hhd'.trans (by simp [hab])
        · simp only [dedupAdj, if_pos hab]
          exact hhl'
        · intro x hx
          dsimp [dedupAdj]
          rw [if_pos hab]
          apply hmem'
          rcases List.mem_cons.mp hx with rfl | hxbr
          · rw [hab]; exact List.mem_cons_self
          · exact hxbr
        · simpa [dedupAdj, hab] using hadj'
      · have hda_eq : dedupAdj (a :: b :: r) = a :: dedupAdj (b :: r) := by
          dsimp [dedupAdj]; rw [if_neg hab]
        refine ⟨by rw [hda_eq]; exact List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
        · simp [hda_eq]
        · have hlast_eq : (a :: b :: r).getLast hL = (b :: r).getLast hbr := rfl
          have hcons_last : (a :: dedupAdj (b :: r)).getLast (List.cons_ne_nil _ _) =
              (dedupAdj (b :: r)).getLast hd' := List.getLast_cons hd'
          simpa [hda_eq, hlast_eq] using hcons_last.trans hhl'
        · intro x hx
          rw [hda_eq]
          rcases List.mem_cons.mp hx with rfl | hxbr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hmem' x hxbr)
        · intro i hi
          have hget : ∀ (m : ℕ) (hm : m < (dedupAdj (a :: b :: r)).length),
              (dedupAdj (a :: b :: r))[m]'hm = (a :: dedupAdj (b :: r))[m]'(by rwa [← hda_eq]) := by
            intro m hm; simp [hda_eq]
          rw [hget i (by omega), hget (i + 1) hi]
          have hd0 : (dedupAdj (b :: r))[0]'(List.length_pos_of_ne_nil hd') = b := by
            rw [← List.head_eq_getElem_zero hd', hhd']
            rfl
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            rw [hd0]
            exact h0.resolve_left hab
          | succ k =>
            simp only [List.getElem_cons_succ]
            have hk_lt : k + 1 < (dedupAdj (b :: r)).length := by
              rw [hda_eq, List.length_cons] at hi
              omega
            exact hadj' k hk_lt

private lemma adj_of_mem_trailEdges {V : Type} (G : SimpleGraph V) (L : List V)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj (L[i]'(by omega)) (L[i + 1]'hi))
    {a b : V} (hab : s(a, b) ∈ trailEdges L) : G.Adj a b := by
  induction L with
  | nil => simp [trailEdges] at hab
  | @cons x t ih =>
    cases t with
    | nil => simp [trailEdges] at hab
    | @cons y r =>
      dsimp [trailEdges] at hab
      rcases List.mem_cons.mp hab with heq | het
      · have h1 := hadj 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1
        · exact h1.symm
      · exact ih (fun i hi => by
          have h := hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
          simpa only [List.getElem_cons_succ] using h) het

theorem g82_no_domTrail (L : List G82Vert) (hL : IsDomTrail g82Graph L) : False := by
  rcases hL with ⟨hL_ne, hL_adj, hL_nodup, hL_dom⟩
  have hex_k : ∃ k : Fin 3, inCopy k (L.head hL_ne) = false ∧ inCopy k (L.getLast hL_ne) = false := by
    cases hh : L.head hL_ne with
    | none =>
      cases hl : L.getLast hL_ne with
      | none => exact ⟨0, by simp [inCopy], by simp [inCopy]⟩
      | some lp =>
        rcases lp with ⟨kl, _, _⟩
        refine ⟨kl + 1, by simp [inCopy], ?_⟩
        simp only [inCopy, decide_eq_false_iff_not]
        fin_cases kl <;> decide
    | some hp =>
      rcases hp with ⟨kh, _, _⟩
      cases hl : L.getLast hL_ne with
      | none =>
        refine ⟨kh + 1, ?_, by simp [inCopy]⟩
        simp only [inCopy, decide_eq_false_iff_not]
        fin_cases kh <;> decide
      | some lp =>
        rcases lp with ⟨kl, _, _⟩
        fin_cases kh <;> fin_cases kl
        · exact ⟨1, by simp [inCopy], by simp [inCopy]⟩
        · exact ⟨2, by simp [inCopy], by simp [inCopy]⟩
        · exact ⟨1, by simp [inCopy], by simp [inCopy]⟩
        · exact ⟨2, by simp [inCopy], by simp [inCopy]⟩
        · exact ⟨0, by simp [inCopy], by simp [inCopy]⟩
        · exact ⟨0, by simp [inCopy], by simp [inCopy]⟩
        · exact ⟨1, by simp [inCopy], by simp [inCopy]⟩
        · exact ⟨0, by simp [inCopy], by simp [inCopy]⟩
        · exact ⟨0, by simp [inCopy], by simp [inCopy]⟩
  obtain ⟨k, hk_head, hk_last⟩ := hex_k
  let C_copy : Finset (Sym2 G82Vert) :=
    { s(none, some (k, port0)),
      s(some (k, port1), some (k + 1, port2)),
      s(some (k, port2), some (k - 1, port1)) }
  have hC_card : C_copy.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])) 1)
  have hcut_copy : ∀ a b : G82Vert, s(a, b) ∈ trailEdges L →
      inCopy k a ≠ inCopy k b → s(a, b) ∈ C_copy := by
    intro a b hab hdiff
    have hadj_ab : g82Graph.Adj a b := adj_of_mem_trailEdges g82Graph L hL_adj hab
    -- Better: check g82Nbr directly by wlog a is in copy k!
    have hdirected : ∀ x y : G82Vert, inCopy k x = true → inCopy k y = false →
        g82Graph.Adj x y → s(x, y) ∈ C_copy := by
      rintro x y hx hy ⟨t, rfl⟩
      cases x with
      | none => simp [inCopy] at hx
      | some kp =>
        rcases kp with ⟨kx, u, s⟩
        have hkx : kx = k := of_decide_eq_true hx
        subst kx
        fin_cases t
        · simp [g82Nbr, inCopy] at hy
        · simp [g82Nbr, inCopy] at hy
        · dsimp [g82Nbr] at hy ⊢
          split_ifs with h0 h1 h2
          · rw [Sym2.eq_swap]; simp [C_copy, h0]
          · simp [C_copy, h1]
          · simp [C_copy, h2]
          · rw [dif_neg h0, dif_neg h1, dif_neg h2] at hy
            have htr : ∀ (p : P9Vert × Fin 3), inCopy k (some (k, p)) = true := fun _ => by simp [inCopy]
            exact absurd ((htr _).symm.trans hy) (by decide)
    by_cases ha : inCopy k a = true
    · have hb : inCopy k b = false := by
        cases hbt : inCopy k b
        · rfl
        · exact False.elim (hdiff (ha.trans hbt.symm))
      exact hdirected a b ha hb hadj_ab
    · have ha_f : inCopy k a = false := Bool.eq_false_iff.mpr ha
      have hb_t : inCopy k b = true := by
        cases hbt : inCopy k b
        · exact False.elim (hdiff (ha_f.trans hbt.symm))
        · rfl
      rw [Sym2.eq_swap]
      exact hdirected b a hb_t ha_f hadj_ab.symm
  have hc_le3 : crossings (inCopy k) L ≤ 3 :=
    (crossings_le_cut_card (inCopy k) L hL_nodup C_copy hcut_copy).trans hC_card
  have hc_even : Even (crossings (inCopy k) L) :=
    even_crossings_of_endpoints_outside (inCopy k) L hL_ne hk_head hk_last
  let u0 : P9Vert := ⟨(0, 0), by decide⟩
  have he_dom : s(some (k, u0, 0), some (k, u0, 1)) ∈ g82Graph.edgeFinset :=
    (mem_edgeFinset).mpr ((mem_edgeSet g82Graph).mpr (g82_copy_tri_edge k u0 (by decide)))
  obtain ⟨vx, hvxL, hvxe⟩ := hL_dom _ he_dom
  have hvx_copy : inCopy k vx = true := by
    simp only [Sym2.mem_iff] at hvxe
    rcases hvxe with rfl | rfl <;> simp [inCopy]
  have hc_ge2 : 2 ≤ crossings (inCopy k) L :=
    crossings_ge_two_of_f_t_f (inCopy k) L hL_ne hk_head hk_last hvxL hvx_copy
  have hc_eq2 : crossings (inCopy k) L = 2 := by obtain ⟨m, hm⟩ := hc_even; omega
  obtain ⟨pre, M, post, hL_app, hpre_ne, hM_ne, hpost_ne, hpre_f, hM_t, hpost_f⟩ :=
    extract_block_two_crossings (inCopy k) L hL_ne hk_head hk_last hc_eq2
  have hL_get : ∀ (n : ℕ) (hn : n < L.length),
      L[n]'hn = ((pre ++ M) ++ post)[n]'(by rwa [← hL_app]) := by
    intro n hn; simp [hL_app]
  have hM_adj : ∀ (i : ℕ) (hi : i + 1 < M.length),
      g82Graph.Adj (M[i]'(by omega)) (M[i + 1]'hi) := by
    intro i hi
    have hidx : pre.length + i + 1 < L.length := by
      rw [hL_app, List.length_append, List.length_append]
      omega
    have h1 := hL_adj (pre.length + i) hidx
    have heq1 : L[pre.length + i]'(by omega) = M[i]'(by omega) := by
      rw [hL_get _ _, List.getElem_append_left (by rw [List.length_append]; omega),
        List.getElem_append_right (Nat.le_add_right _ _)]
      congr 1; omega
    have heq2 : L[pre.length + i + 1]'hidx = M[i + 1]'hi := by
      rw [hL_get _ _, List.getElem_append_left (by rw [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      congr 1; omega
    rw [heq1, heq2] at h1
    exact h1
  have hM_nodup : (trailEdges M).Nodup := by
    have hnodup_left : ∀ A B : List G82Vert, (trailEdges (A ++ B)).Nodup → (trailEdges A).Nodup := by
      intro A B h
      induction A with
      | nil => exact List.nodup_nil
      | @cons x t ih =>
        cases t with
        | nil => exact List.nodup_nil
        | @cons y r =>
          dsimp [trailEdges] at h ⊢
          rcases List.nodup_cons.mp h with ⟨hnot, hrest⟩
          exact List.nodup_cons.mpr ⟨fun hm => hnot (trailEdges_append_left (y :: r) B _ hm), ih hrest⟩
    have hnodup_right : ∀ A B : List G82Vert, (trailEdges (A ++ B)).Nodup → (trailEdges B).Nodup := by
      intro A B h
      induction A with
      | nil => exact h
      | @cons x t ih =>
        cases t with
        | nil =>
          cases B with
          | nil => exact List.nodup_nil
          | cons y r => exact (List.nodup_cons.mp h).2
        | @cons y r => exact ih (List.nodup_cons.mp h).2
    rw [hL_app, List.append_assoc] at hL_nodup
    exact hnodup_left M post (hnodup_right pre (M ++ post) hL_nodup)
  have hM_dom_copy : ∀ (u : P9Vert) (s1 s2 : Fin 3), s1 ≠ s2 →
      ∃ z ∈ M, z = some (k, u, s1) ∨ z = some (k, u, s2) := by
    intro u s1 s2 hne
    have he : s(some (k, u, s1), some (k, u, s2)) ∈ g82Graph.edgeFinset :=
      (mem_edgeFinset).mpr ((mem_edgeSet g82Graph).mpr (g82_copy_tri_edge k u hne))
    obtain ⟨z, hzL, hze⟩ := hL_dom _ he
    have hzin : inCopy k z = true := by
      simp only [Sym2.mem_iff] at hze
      rcases hze with rfl | rfl <;> simp [inCopy]
    have hzM : z ∈ M := by
      rw [hL_app] at hzL
      rcases List.mem_append.mp hzL with hzpm | hzpo
      · rcases List.mem_append.mp hzpm with hzpr | hzM
        · have hf := hpre_f z hzpr
          rw [hf] at hzin
          exact False.elim (Bool.false_ne_true hzin)
        · exact hzM
      · have hf := hpost_f z hzpo
        rw [hf] at hzin
        exact False.elim (Bool.false_ne_true hzin)
    refine ⟨z, hzM, Sym2.mem_iff.mp hze⟩
  let x_prev := pre.getLast hpre_ne
  let m_head := M.head hM_ne
  let m_last := M.getLast hM_ne
  let x_next := post.head hpost_ne
  have hprev_idx : pre.length - 1 + 1 < L.length := by
    have hp1 : 1 ≤ pre.length := List.length_pos_of_ne_nil hpre_ne
    have hm1 : 1 ≤ M.length := List.length_pos_of_ne_nil hM_ne
    rw [hL_app, List.length_append, List.length_append]
    omega
  have hnext_idx : pre.length + (M.length - 1) + 1 < L.length := by
    have hm1 : 1 ≤ M.length := List.length_pos_of_ne_nil hM_ne
    have hpo1 : 1 ≤ post.length := List.length_pos_of_ne_nil hpost_ne
    rw [hL_app, List.length_append, List.length_append]
    omega
  have hL_prev : L[pre.length - 1]'(by omega) = x_prev := by
    have hp1 : 1 ≤ pre.length := List.length_pos_of_ne_nil hpre_ne
    rw [hL_get _ _, List.getElem_append_left (by rw [List.length_append]; omega),
      List.getElem_append_left (by omega), ← List.getLast_eq_getElem hpre_ne]
  have hL_mhead : L[pre.length - 1 + 1]'hprev_idx = m_head := by
    have hp1 : 1 ≤ pre.length := List.length_pos_of_ne_nil hpre_ne
    have hm1 : 1 ≤ M.length := List.length_pos_of_ne_nil hM_ne
    rw [hL_get _ _, List.getElem_append_left (by rw [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    have : pre.length - 1 + 1 - pre.length = 0 := by omega
    simp [this, m_head, List.head_eq_getElem_zero]
  have hL_mlast : L[pre.length + (M.length - 1)]'(by omega) = m_last := by
    have hm1 : 1 ≤ M.length := List.length_pos_of_ne_nil hM_ne
    rw [hL_get _ _, List.getElem_append_left (by rw [List.length_append]; omega),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp [m_last, List.getLast_eq_getElem]
  have hL_next : L[pre.length + (M.length - 1) + 1]'hnext_idx = x_next := by
    have hm1 : 1 ≤ M.length := List.length_pos_of_ne_nil hM_ne
    have hpo1 : 1 ≤ post.length := List.length_pos_of_ne_nil hpost_ne
    rw [hL_get _ _, List.getElem_append_right (by rw [List.length_append]; omega)]
    have h0 : post[pre.length + (M.length - 1) + 1 - (pre ++ M).length]'(by
        rw [List.length_append]; omega) = post[0]'(by omega) := by
      congr 1; rw [List.length_append]; omega
    rw [h0, ← List.head_eq_getElem_zero hpost_ne]
  have hadj_enter : g82Graph.Adj x_prev m_head := by
    have h := hL_adj (pre.length - 1) hprev_idx
    rwa [hL_prev, hL_mhead] at h
  have hadj_exit : g82Graph.Adj m_last x_next := by
    have h := hL_adj (pre.length + (M.length - 1)) hnext_idx
    rwa [hL_mlast, hL_next] at h
  have hedge_enter_ne_exit : s(x_prev, m_head) ≠ s(m_last, x_next) := by
    have hp1 : 1 ≤ pre.length := List.length_pos_of_ne_nil hpre_ne
    have hm1 : 1 ≤ M.length := List.length_pos_of_ne_nil hM_ne
    have hlt : pre.length - 1 < pre.length + (M.length - 1) := by omega
    have hinj := getElem_trailEdges_inj L hL_nodup hprev_idx hnext_idx hlt
    rwa [hL_prev, hL_mhead, hL_mlast, hL_next] at hinj
  have hhead_t : inCopy k m_head = true := hM_t m_head (List.head_mem hM_ne)
  have hlast_t : inCopy k m_last = true := hM_t m_last (List.getLast_mem hM_ne)
  have hprev_f : inCopy k x_prev = false := hpre_f x_prev (List.getLast_mem hpre_ne)
  have hnext_f : inCopy k x_next = false := hpost_f x_next (List.head_mem hpost_ne)
  have hport_of_adj_out : ∀ x y : G82Vert, inCopy k x = true → inCopy k y = false →
      g82Graph.Adj x y → ∃ p : P9Vert × Fin 3, x = some (k, p) ∧ (p = port0 ∨ p = port1 ∨ p = port2) := by
    rintro x y hx hy ⟨t, rfl⟩
    cases x with
    | none => simp [inCopy] at hx
    | some kp =>
      rcases kp with ⟨kx, u, s⟩
      have hkx : kx = k := of_decide_eq_true hx
      subst hkx
      fin_cases t
      · simp [g82Nbr, inCopy] at hy
      · simp [g82Nbr, inCopy] at hy
      · dsimp [g82Nbr] at hy
        split_ifs at hy with h0 h1 h2
        · exact ⟨(u, s), rfl, Or.inl h0⟩
        · exact ⟨(u, s), rfl, Or.inr (Or.inl h1)⟩
        · exact ⟨(u, s), rfl, Or.inr (Or.inr h2)⟩
        · simp [inCopy] at hy
  obtain ⟨p_h, hm_h_eq, hp_h_opts⟩ := hport_of_adj_out m_head x_prev hhead_t hprev_f hadj_enter.symm
  obtain ⟨p_l, hm_l_eq, hp_l_opts⟩ := hport_of_adj_out m_last x_next hlast_t hnext_f hadj_exit
  have hp_hl_ne : p_h ≠ p_l := by
    intro heq
    subst heq
    apply hedge_enter_ne_exit
    have huniq_out : ∀ {y : G82Vert}, inCopy k y = false → g82Graph.Adj (some (k, p_h)) y →
        y = g82Nbr (some (k, p_h)) 2 := by
      rintro y hy ⟨t, rfl⟩
      fin_cases t
      · simp [g82Nbr, inCopy] at hy
      · simp [g82Nbr, inCopy] at hy
      · rfl
    have h1 := huniq_out hprev_f (hm_h_eq ▸ hadj_enter.symm)
    have h2 := huniq_out hnext_f (hm_l_eq ▸ hadj_exit)
    rw [hm_h_eq, hm_l_eq, h1, ← h2, Sym2.eq_swap]
  have hp_hl_u_ne : p_h.1 ≠ p_l.1 := by
    rcases hp_h_opts with rfl | rfl | rfl <;> rcases hp_l_opts with h | h | h
    · exact False.elim (hp_hl_ne h.symm)
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · exact False.elim (hp_hl_ne h.symm)
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · exact False.elim (hp_hl_ne h.symm)
  -- Project M onto P10Vert via p9proj!
  let p9proj : G82Vert → P10Vert := fun x =>
    match x with
    | some (_, u, _) => u.1
    | none => (1, 0)
  let inTri : P9Vert → G82Vert → Bool := fun u x =>
    match x with
    | some (kx, vx, _) => decide (kx = k ∧ vx = u)
    | none => false
  have htri_cut_le3 : ∀ u : P9Vert, ∃ C : Finset (Sym2 G82Vert), C.card ≤ 3 ∧
      ∀ a b : G82Vert, s(a, b) ∈ trailEdges M → inTri u a ≠ inTri u b → s(a, b) ∈ C := by
    intro u
    refine ⟨(Finset.univ : Finset (Fin 3)).image (fun s =>
      s(some (k, u, s), g82Nbr (some (k, u, s)) 2)),
      Finset.card_image_le.trans (by simp), fun a b hab hdiff => ?_⟩
    have hadj_ab : g82Graph.Adj a b := adj_of_mem_trailEdges g82Graph M hM_adj hab
    have hdir : ∀ x y : G82Vert, inTri u x = true → inTri u y = false → g82Graph.Adj x y →
        s(x, y) ∈ (Finset.univ : Finset (Fin 3)).image (fun s =>
          s(some (k, u, s), g82Nbr (some (k, u, s)) 2)) := by
      rintro x y hx hy ⟨t, rfl⟩
      cases x with
      | none => simp [inTri] at hx
      | some kp =>
        rcases kp with ⟨kx, vx, sx⟩
        have hku : kx = k ∧ vx = u := of_decide_eq_true hx
        rcases hku with ⟨rfl, rfl⟩
        fin_cases t
        · simp [g82Nbr, inTri] at hy
        · simp [g82Nbr, inTri] at hy
        · exact Finset.mem_image.mpr ⟨sx, Finset.mem_univ sx, rfl⟩
    by_cases ha : inTri u a = true
    · have hb : inTri u b = false := by
        cases hbt : inTri u b
        · rfl
        · exact False.elim (hdiff (ha.trans hbt.symm))
      exact hdir a b ha hb hadj_ab
    · have ha_f : inTri u a = false := Bool.eq_false_iff.mpr ha
      have hb_t : inTri u b = true := by
        cases hbt : inTri u b
        · exact False.elim (hdiff (ha_f.trans hbt.symm))
        · rfl
      rw [Sym2.eq_swap]
      exact hdir b a hb_t ha_f hadj_ab.symm
  have htri_port_cut_le2 : ∀ p_bad : P9Vert × Fin 3,
      p_bad = port0 ∨ p_bad = port1 ∨ p_bad = port2 →
      ∃ C : Finset (Sym2 G82Vert), C.card ≤ 2 ∧
        ∀ a b : G82Vert, a ∈ M → b ∈ M → g82Graph.Adj a b →
          inTri p_bad.1 a ≠ inTri p_bad.1 b → s(a, b) ∈ C := by
    intro p_bad hp_opt
    let C := ((Finset.univ : Finset (Fin 3)).erase p_bad.2).image
      (fun s => s(some (k, p_bad.1, s), g82Nbr (some (k, p_bad.1, s)) 2))
    refine ⟨C, Finset.card_image_le.trans (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]),
      fun a b haM hbM hadj_ab hdiff => ?_⟩
    have hdir : ∀ x y : G82Vert, x ∈ M → y ∈ M → inTri p_bad.1 x = true →
        inTri p_bad.1 y = false → g82Graph.Adj x y → s(x, y) ∈ C := by
      rintro x y hxM hyM hx hy ⟨t, rfl⟩
      cases x with
      | none => simp [inTri] at hx
      | some kp =>
        rcases kp with ⟨kx, vx, sx⟩
        have hku : kx = k ∧ vx = p_bad.1 := of_decide_eq_true hx
        rcases hku with ⟨hkx, hvx⟩
        subst kx
        subst vx
        fin_cases t
        · simp [g82Nbr, inTri] at hy
        · simp [g82Nbr, inTri] at hy
        · have hsx_ne : sx ≠ p_bad.2 := by
            intro hseq
            subst sx
            have hout : inCopy k (g82Nbr (some (k, p_bad.1, p_bad.2)) 2) = false := by
              rcases hp_opt with rfl | rfl | rfl
              · simp [g82Nbr, inCopy]
              · change inCopy k (g82Nbr (some (k, port1)) 2) = false
                have hne : (port1.1, port1.2) ≠ port0 := by decide
                have hf1 : ∀ j : Fin 3, j + 1 ≠ j := by decide
                dsimp [g82Nbr]; split_ifs with ha
                · exact absurd ha hne
                · simp only [inCopy, decide_eq_false_iff_not]
                  exact hf1 k
              · change inCopy k (g82Nbr (some (k, port2)) 2) = false
                have hne0 : (port2.1, port2.2) ≠ port0 := by decide
                have hne1 : (port2.1, port2.2) ≠ port1 := by decide
                dsimp [g82Nbr]
                split_ifs <;> first
                | exact absurd (by assumption) hne0
                | exact absurd (by assumption) hne1
                | (simp only [inCopy, decide_eq_false_iff_not]; exact fun h => fin3_ne_sub1 k h.symm)
            have hyt : inCopy k (g82Nbr (some (k, p_bad.1, p_bad.2)) 2) = true := hM_t _ hyM
            rw [hyt] at hout
            exact absurd hout (by decide)
          exact Finset.mem_image.mpr ⟨sx, Finset.mem_erase.mpr ⟨hsx_ne, Finset.mem_univ _⟩, rfl⟩
    by_cases ha : inTri p_bad.1 a = true
    · have hb : inTri p_bad.1 b = false := by
        cases hbt : inTri p_bad.1 b
        · rfl
        · exact False.elim (hdiff (ha.trans hbt.symm))
      exact hdir a b haM hbM ha hb hadj_ab
    · have ha_f : inTri p_bad.1 a = false := Bool.eq_false_iff.mpr ha
      have hb_t : inTri p_bad.1 b = true := by
        cases hbt : inTri p_bad.1 b
        · exact False.elim (hdiff (ha_f.trans hbt.symm))
        · rfl
      rw [Sym2.eq_swap]
      exact hdir b a hbM haM hb_t ha_f hadj_ab.symm
  -- NoReentry for M.map p9proj!
  let Mp := M.map p9proj
  have hMp_len : Mp.length = M.length := by simp [Mp]
  have hMp_nr : NoReentry Mp := by
    intro i j k_idx hk hij hjk hik
    by_contra hji
    have hiM : i < M.length := by omega
    have hjM : j < M.length := by omega
    have hkM : k_idx < M.length := by omega
    have hmi_in : inCopy k M[i] = true := hM_t _ (List.getElem_mem _)
    have hmj_in : inCopy k M[j] = true := hM_t _ (List.getElem_mem _)
    have hmk_in : inCopy k M[k_idx] = true := hM_t _ (List.getElem_mem _)
    obtain ⟨ui, si, hMi⟩ : ∃ ui si, M[i] = some (k, ui, si) := by
      cases h : M[i] with
      | none => simp [h, inCopy] at hmi_in
      | some p => exact ⟨p.2.1, p.2.2, by have : p.1 = k := of_decide_eq_true (by simpa [h, inCopy] using hmi_in); rw [← this]⟩
    obtain ⟨uj, sj, hMj⟩ : ∃ uj sj, M[j] = some (k, uj, sj) := by
      cases h : M[j] with
      | none => simp [h, inCopy] at hmj_in
      | some p => exact ⟨p.2.1, p.2.2, by have : p.1 = k := of_decide_eq_true (by simpa [h, inCopy] using hmj_in); rw [← this]⟩
    obtain ⟨uk, sk, hMk⟩ : ∃ uk sk, M[k_idx] = some (k, uk, sk) := by
      cases h : M[k_idx] with
      | none => simp [h, inCopy] at hmk_in
      | some p => exact ⟨p.2.1, p.2.2, by have : p.1 = k := of_decide_eq_true (by simpa [h, inCopy] using hmk_in); rw [← this]⟩
    have huik : ui = uk := Subtype.ext (by simpa [Mp, List.getElem_map, hMi, hMk, p9proj] using hik)
    have huij : uj ≠ ui := fun h => by
      simp [Mp, List.getElem_map, hMi, hMj, p9proj, h] at hji
    have hi_t : inTri ui (M[i]'hiM) = true := by simp [hMi, inTri]
    have hj_f : inTri ui (M[j]'hjM) = false := by simp [hMj, inTri, huij]
    have hk_t : inTri ui (M[k_idx]'hkM) = true := by simp [hMk, inTri, huik]
    by_cases hui_h : ui = p_h.1
    · have hui_l : ui ≠ p_l.1 := hui_h ▸ hp_hl_u_ne
      have hm_head_t : inTri ui m_head = true := by simp [hm_h_eq, inTri, hui_h]
      have hm_last_f : inTri ui m_last = false := by simp [hm_l_eq, inTri, Ne.symm hui_l]
      obtain ⟨C, hC2, hCmem⟩ := htri_port_cut_le2 p_h hp_h_opts
      have hCmem' : ∀ a b, s(a, b) ∈ trailEdges M → inTri ui a ≠ inTri ui b → s(a, b) ∈ C := by
        intro a b hab hdiff
        have hfind : ∀ L0 : List G82Vert, (∀ i (hi : i + 1 < L0.length), g82Graph.Adj L0[i] L0[i+1]) →
            (∀ x ∈ L0, x ∈ M) → ∀ e ∈ trailEdges L0, ∃ x y, x ∈ M ∧ y ∈ M ∧ g82Graph.Adj x y ∧ e = s(x, y) := by
          intro L0 h0adj h0in e he
          induction L0 with
          | nil => simp [trailEdges] at he
          | @cons x0 t0 ih0 =>
            cases t0 with
            | nil => simp [trailEdges] at he
            | @cons y0 r0 =>
              dsimp [trailEdges] at he
              rcases List.mem_cons.mp he with rfl | het
              · exact ⟨x0, y0, h0in _ List.mem_cons_self, h0in _ (List.mem_cons_of_mem _ List.mem_cons_self),
                  by simpa using h0adj 0 (by simp), rfl⟩
              · exact ih0 (fun i hi => by
                    have h := h0adj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
                    simpa only [List.getElem_cons_succ] using h)
                  (fun z hz => h0in z (List.mem_cons_of_mem _ hz)) het
        obtain ⟨x, y, hxM, hyM, hxy, heq⟩ := hfind M hM_adj (fun _ hz => hz) _ hab
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hCmem a b hxM hyM hxy (hui_h ▸ hdiff)
        · rw [Sym2.eq_swap]; exact hCmem b a hxM hyM hxy (fun h => hdiff (hui_h ▸ h).symm)
      have hle2 := (crossings_le_cut_card (inTri ui) M hM_nodup C hCmem').trans hC2
      have hge3 := crossings_ge_three_of_reentry (inTri ui) M hM_ne hm_last_f i j k_idx hkM hij hjk hi_t hj_f hk_t
      omega
    · by_cases hui_l : ui = p_l.1
      · have hm_head_f : inTri ui m_head = false := by simp [hm_h_eq, inTri, Ne.symm hui_h]
        have hm_last_t : inTri ui m_last = true := by simp [hm_l_eq, inTri, hui_l]
        obtain ⟨C, hC2, hCmem⟩ := htri_port_cut_le2 p_l hp_l_opts
        have hCmem_rev : ∀ a b, s(a, b) ∈ trailEdges M.reverse → inTri ui a ≠ inTri ui b → s(a, b) ∈ C := by
          intro a b hab hdiff
          have hrev_trail : ∀ A : List G82Vert, ∀ e ∈ trailEdges A.reverse, e ∈ trailEdges A := by
            intro A
            induction A with
            | nil => intro _ h; exact h
            | @cons x0 t0 ih0 =>
              intro e he
              rw [List.reverse_cons] at he
              have hlast_e : ∀ (B : List G82Vert) (z : G82Vert) (e : Sym2 G82Vert),
                  e ∈ trailEdges (B ++ [z]) → e ∈ trailEdges B ∨ (∃ hb : B ≠ [], e = s(B.getLast hb, z)) := by
                intro B z e he
                induction B with
                | nil => simp [trailEdges] at he
                | @cons b0 r0 ihb =>
                  cases r0 with
                  | nil =>
                    simp [trailEdges] at he
                    exact Or.inr ⟨List.cons_ne_nil b0 [], he⟩
                  | @cons c0 r' =>
                    dsimp [trailEdges] at he
                    rcases List.mem_cons.mp he with rfl | het
                    · exact Or.inl List.mem_cons_self
                    · rcases ihb het with hl | ⟨hcr, hr⟩
                      · exact Or.inl (List.mem_cons_of_mem _ hl)
                      · exact Or.inr ⟨List.cons_ne_nil _ _, hr⟩
              rcases hlast_e _ x0 e he with hl | ⟨hne_r, her⟩
              · cases t0 with
                | nil => simp [trailEdges] at hl
                | cons y0 r0 => exact List.mem_cons_of_mem _ (ih0 e hl)
              · cases t0 with
                | nil => simp at hne_r
                | cons y0 r0 =>
                  have hlast_t : (y0 :: r0).reverse.getLast hne_r = y0 := by simp
                  rw [hlast_t, Sym2.eq_swap] at her
                  rw [her]
                  exact List.mem_cons_self
          have habM := hrev_trail M _ hab
          have hfind : ∀ L0 : List G82Vert, (∀ i (hi : i + 1 < L0.length), g82Graph.Adj L0[i] L0[i+1]) →
              (∀ x ∈ L0, x ∈ M) → ∀ e ∈ trailEdges L0, ∃ x y, x ∈ M ∧ y ∈ M ∧ g82Graph.Adj x y ∧ e = s(x, y) := by
            intro L0 h0adj h0in e he
            induction L0 with
            | nil => simp [trailEdges] at he
            | @cons x0 t0 ih0 =>
              cases t0 with
              | nil => simp [trailEdges] at he
              | @cons y0 r0 =>
                dsimp [trailEdges] at he
                rcases List.mem_cons.mp he with rfl | het
                · exact ⟨x0, y0, h0in _ List.mem_cons_self, h0in _ (List.mem_cons_of_mem _ List.mem_cons_self),
                    by simpa using h0adj 0 (by simp), rfl⟩
                · exact ih0 (fun i hi => by
                      have h := h0adj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
                      simpa only [List.getElem_cons_succ] using h)
                    (fun z hz => h0in z (List.mem_cons_of_mem _ hz)) het
          obtain ⟨x, y, hxM, hyM, hxy, heq⟩ := hfind M hM_adj (fun _ hz => hz) _ habM
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hCmem a b hxM hyM hxy (hui_l ▸ hdiff)
          · rw [Sym2.eq_swap]; exact hCmem b a hxM hyM hxy (fun h => hdiff (hui_l ▸ h).symm)
        have hM_rev_ne : M.reverse ≠ [] := by simpa using hM_ne
        have hM_rev_nodup : (trailEdges M.reverse).Nodup := by
          have hrev_eq : ∀ A : List G82Vert, trailEdges A.reverse = (trailEdges A).reverse := by
            intro A
            induction A with
            | nil => rfl
            | @cons x0 t0 ih0 =>
              cases t0 with
              | nil => simp [trailEdges]
              | @cons y0 r0 =>
                have happ : ∀ (B : List G82Vert) (z : G82Vert) (hB : B ≠ []),
                    trailEdges (B ++ [z]) = trailEdges B ++ [s(B.getLast hB, z)] := by
                  intro B z hB
                  induction B with
                  | nil => exact False.elim (hB rfl)
                  | @cons b0 r' ihb =>
                    cases r' with
                    | nil => simp [trailEdges]
                    | @cons c0 r'' =>
                      have hrec := ihb (List.cons_ne_nil c0 r'')
                      exact congrArg (fun l => s(b0, c0) :: l) hrec
                rw [List.reverse_cons, happ _ _ (by simp), ih0]
                simp [trailEdges, Sym2.eq_swap]
          rw [hrev_eq, List.nodup_reverse]
          exact hM_nodup
        have hle2 := (crossings_le_cut_card (inTri ui) M.reverse hM_rev_nodup C hCmem_rev).trans hC2
        have hrev_len : M.reverse.length = M.length := List.length_reverse
        have hge3 := crossings_ge_three_of_reentry (inTri ui) M.reverse hM_rev_ne
          (by simpa [List.getLast_reverse] using hm_head_f)
          (M.length - 1 - k_idx) (M.length - 1 - j) (M.length - 1 - i) (by omega)
          (by omega) (by omega)
          (by
            rw [List.getElem_reverse]
            have heq : M.length - 1 - (M.length - 1 - k_idx) = k_idx := by omega
            simp [heq, hk_t])
          (by
            rw [List.getElem_reverse]
            have heq : M.length - 1 - (M.length - 1 - j) = j := by omega
            simp [heq, hj_f])
          (by
            rw [List.getElem_reverse]
            have heq : M.length - 1 - (M.length - 1 - i) = i := by omega
            simp [heq, hi_t])
        omega
      · have hm_head_f : inTri ui m_head = false := by simp [hm_h_eq, inTri, Ne.symm hui_h]
        have hm_last_f : inTri ui m_last = false := by simp [hm_l_eq, inTri, Ne.symm hui_l]
        obtain ⟨C, hC3, hCmem⟩ := htri_cut_le3 ui
        have hle3 := (crossings_le_cut_card (inTri ui) M hM_nodup C hCmem).trans hC3
        have hev := even_crossings_of_endpoints_outside (inTri ui) M hM_ne hm_head_f hm_last_f
        have hge4 := crossings_ge_four_of_mid_reentry (inTri ui) M hM_ne hm_head_f hm_last_f
          i j k_idx hkM hij hjk hi_t hj_f hk_t
        omega
  -- Now Q = dedupAdj Mp is Nodup, length 9, adjacent in p10Graph, head p_h.1, last p_l.1!
  have hMp_ne : Mp ≠ [] := by simpa [Mp] using hM_ne
  have hMp_step : ∀ (i : ℕ) (hi : i + 1 < Mp.length),
      Mp[i]'(by omega) = Mp[i + 1]'hi ∨ p10Graph.Adj (Mp[i]'(by omega)) (Mp[i + 1]'hi) := by
    intro i hi
    have hiM : i + 1 < M.length := by simpa [hMp_len] using hi
    have hadj := hM_adj i hiM
    have hmi_in : inCopy k (M[i]'(by omega)) = true := hM_t _ (List.getElem_mem _)
    have hmi1_in : inCopy k (M[i + 1]'hiM) = true := hM_t _ (List.getElem_mem _)
    cases h0 : M[i]'(by omega) with
    | none => simp [h0, inCopy] at hmi_in
    | some p0 =>
      rcases p0 with ⟨k0, u0v, s0⟩
      have hk0 : k0 = k := of_decide_eq_true (by simpa [h0, inCopy] using hmi_in)
      subst hk0
      obtain ⟨t, ht⟩ := hadj
      rw [h0] at ht
      fin_cases t
      · left; simp only [Mp, List.getElem_map, h0, ← ht, g82Nbr, p9proj]
      · left; simp only [Mp, List.getElem_map, h0, ← ht, g82Nbr, p9proj]
      · right
        dsimp [g82Nbr] at ht
        split_ifs at ht with h0' h1' h2'
        · rw [← ht] at hmi1_in; simp [inCopy] at hmi1_in
        · rw [← ht] at hmi1_in; simp [inCopy] at hmi1_in
        · rw [← ht] at hmi1_in; simp [inCopy] at hmi1_in
        · simp only [Mp, List.getElem_map, h0, ← ht, p9proj]
          exact ⟨s0, rfl⟩
  obtain ⟨hQ_ne, hQ_head, hQ_last, hQ_mem, hQ_adj⟩ :=
    dedupAdj_props_of_step p10Graph Mp hMp_ne hMp_step
  let Q := dedupAdj Mp
  have hQ_nodup : Q.Nodup := noReentry_dedupAdj_nodup Mp hMp_nr
  have hQ_all : ∀ u : P9Vert, u.1 ∈ Q := by
    intro u
    obtain ⟨z, hzM, hz_eq⟩ := hM_dom_copy u 0 1 (by decide)
    have hzp : p9proj z = u.1 := by rcases hz_eq with rfl | rfl <;> rfl
    exact hQ_mem u.1 (hzp ▸ List.mem_map_of_mem hzM)
  have hQ_no10 : (1, 0) ∉ Q := by
    intro h10
    have hm := mem_of_mem_dedupAdj Mp h10
    rcases List.mem_map.mp hm with ⟨z, hzM, hz_eq⟩
    have hzt := hM_t z hzM
    cases z with
    | none => simp [inCopy] at hzt
    | some zp => exact zp.2.1.2 hz_eq
  let Q10 := (1, 0) :: Q
  have hQ10_nodup : Q10.Nodup := List.nodup_cons.mpr ⟨hQ_no10, hQ_nodup⟩
  have hQ10_mem : ∀ v : P10Vert, v ∈ Q10 := by
    intro v
    by_cases hv : v = (1, 0)
    · subst hv; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hQ_all ⟨v, hv⟩)
  have hQ10_len : Q10.length = 10 := by
    have hcard : Q10.toFinset = Finset.univ := by
      ext v; simp [hQ10_mem v]
    have hc := List.toFinset_card_of_nodup hQ10_nodup
    rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
    exact hc.symm
  let f10 : Fin 10 → P10Vert := fun i => Q10[i.1]'(by rw [hQ10_len]; exact i.2)
  have hf10_inj : Function.Injective f10 := fun i j hij => by
    have h1 : Q10[(⟨i.1, by rw [hQ10_len]; exact i.2⟩ : Fin Q10.length)] =
        Q10[(⟨j.1, by rw [hQ10_len]; exact j.2⟩ : Fin Q10.length)] := hij
    have h2 := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hQ10_nodup h1)
    exact Fin.ext h2
  let eq10 : Fin 10 ≃ P10Vert := Equiv.ofBijective f10
    ((Fintype.bijective_iff_injective_and_card f10).mpr ⟨hf10_inj, by simp⟩)
  have hadj_10_h : p10Graph.Adj (1, 0) (Q.head hQ_ne) := by
    rw [hQ_head]
    have hmh : Mp.head hMp_ne = p_h.1.1 := by
      simp [Mp, List.head_map, m_head, hm_h_eq, p9proj]
    rw [hmh]
    rcases hp_h_opts with rfl | rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  have hadj_l_10 : p10Graph.Adj (Q.getLast hQ_ne) (1, 0) := by
    rw [hQ_last]
    have hml : Mp.getLast hMp_ne = p_l.1.1 := by
      simp [Mp, List.getLast_map, m_last, hm_l_eq, p9proj]
    rw [hml]
    have hp_eq : p10Nbr p_l.1.1 p_l.2 = (1, 0) := (port_p10Nbr_eq_10 p_l).mpr hp_l_opts
    exact ⟨p_l.2, hp_eq⟩
  exact p10_not_hamiltonian eq10 (fun i => by
    change p10Graph.Adj (Q10[i.1]'(by rw [hQ10_len]; exact i.2))
      (Q10[(i + 1).1]'(by rw [hQ10_len]; exact (i + 1).2))
    by_cases hi9 : i.1 = 9
    · have hi1 : (i + 1).1 = 0 := by
        have : i = 9 := Fin.ext hi9
        rw [this]; decide
      have hlenQ : Q.length = 9 := by simpa [Q10] using hQ10_len
      have hq_i : Q10[i.1]'(by rw [hQ10_len]; exact i.2) = Q.getLast hQ_ne := by
        have h9 : Q10[i.1]'(by rw [hQ10_len]; exact i.2) = Q10[9]'(by rw [hQ10_len]; omega) := by
          congr 1
        have hq9 : Q10[9]'(by rw [hQ10_len]; omega) = Q[8]'(by omega) := rfl
        have hq8 : Q[8]'(by omega) = Q[Q.length - 1]'(by omega) := by congr 1; omega
        rw [h9, hq9, hq8, ← List.getLast_eq_getElem hQ_ne]
      have hq_i1 : Q10[(i + 1).1]'(by rw [hQ10_len]; exact (i + 1).2) = (1, 0) := by
        have h0 : Q10[(i + 1).1]'(by rw [hQ10_len]; exact (i + 1).2) =
            Q10[0]'(by rw [hQ10_len]; omega) := by
          congr 1
        exact h0
      rw [hq_i, hq_i1]
      exact hadj_l_10
    · have hip1 : (i + 1).1 = i.1 + 1 := by simp [Fin.val_add]; omega
      have hq_i1 : Q10[(i + 1).1]'(by rw [hQ10_len]; exact (i + 1).2) =
          Q10[i.1 + 1]'(by rw [hQ10_len]; omega) := by
        congr 1
      rw [hq_i1]
      by_cases hi0 : i.1 = 0
      · have hq0 : Q10[i.1]'(by rw [hQ10_len]; exact i.2) = (1, 0) := by
          have : Q10[i.1]'(by rw [hQ10_len]; exact i.2) = Q10[0]'(by rw [hQ10_len]; omega) := by
            congr 1
          exact this
        have hq1 : Q10[i.1 + 1]'(by rw [hQ10_len]; omega) = Q.head hQ_ne := by
          have : Q10[i.1 + 1]'(by rw [hQ10_len]; omega) = Q10[1]'(by rw [hQ10_len]; omega) := by
            congr 1; omega
          rw [this, List.getElem_cons_succ, ← List.head_eq_getElem_zero hQ_ne]
        rw [hq0, hq1]
        exact hadj_10_h
      · let m := i.1 - 1
        have hlenQ : Q.length = 9 := by simpa [Q10] using hQ10_len
        have hqm : Q10[i.1]'(by rw [hQ10_len]; exact i.2) = Q[m]'(by omega) := by
          have : Q10[i.1]'(by rw [hQ10_len]; exact i.2) = Q10[m + 1]'(by rw [hQ10_len]; omega) := by
            congr 1; omega
          rw [this, List.getElem_cons_succ]
        have hqm1 : Q10[i.1 + 1]'(by rw [hQ10_len]; omega) = Q[m + 1]'(by omega) := by
          have : Q10[i.1 + 1]'(by rw [hQ10_len]; omega) = Q10[m + 2]'(by rw [hQ10_len]; omega) := by
            congr 1; omega
          rw [this, List.getElem_cons_succ]
        rw [hqm, hqm1]
        exact hQ_adj m (by dsimp [Q] at hlenQ; omega))

end G82NoDomTrail

section H123Counterexample

instance instDecidableEqSym2G82Edge :
    DecidableEq (Sym2 {e : Sym2 G82Vert // e ∈ g82Graph.edgeFinset}) :=
  @Sym2.instDecidableEq _ inferInstance

def g82u0 : P9Vert := ⟨(0, 0), by decide⟩

def g82eA (k : Fin 3) : {e : Sym2 G82Vert // e ∈ g82Graph.edgeFinset} :=
  ⟨s(some (k, g82u0, 0), some (k, g82u0, 1)),
    (mem_edgeFinset).mpr ((mem_edgeSet g82Graph).mpr (g82_copy_tri_edge k g82u0 (by decide)))⟩

def g82eB (k : Fin 3) : {e : Sym2 G82Vert // e ∈ g82Graph.edgeFinset} :=
  ⟨s(some (k, g82u0, 0), some (k, g82u0, 2)),
    (mem_edgeFinset).mpr ((mem_edgeSet g82Graph).mpr (g82_copy_tri_edge k g82u0 (by decide)))⟩

lemma g82eA_ne_eB (k : Fin 3) : g82eA k ≠ g82eB k := by
  intro h
  have := congrArg Subtype.val h
  dsimp [g82eA, g82eB] at this
  rw [Sym2.eq_iff] at this
  rcases this with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h

lemma g82_matching_adj (k : Fin 3) : (lineGraph g82Graph).Adj (g82eA k) (g82eB k) :=
  ⟨g82eA_ne_eB k, some (k, g82u0, 0), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

def g82Matching : Finset (Sym2 {e : Sym2 G82Vert // e ∈ g82Graph.edgeFinset}) :=
  (Finset.univ : Finset (Fin 3)).image (fun k => s(g82eA k, g82eB k))

lemma g82Matching_card : g82Matching.card = 3 := by
  rw [g82Matching, Finset.card_image_of_injective]
  · simp
  · intro k1 k2 heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hA, _⟩ | ⟨hAB, _⟩
    · have hA' := Sym2.eq_iff.mp (congrArg Subtype.val hA)
      rcases hA' with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact (Prod.ext_iff.mp (Option.some.inj h1)).1
    · have hAB' := Sym2.eq_iff.mp (congrArg Subtype.val hAB)
      rcases hAB' with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact (Prod.ext_iff.mp (Option.some.inj h1)).1

lemma g82Matching_isMatching : IsEdgeMatching (lineGraph g82Graph) g82Matching := by
  constructor
  · intro e he
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    exact (mem_edgeFinset).mpr ((mem_edgeSet (lineGraph g82Graph)).mpr (g82_matching_adj k))
  · intro e1 he1 e2 he2 hne x ⟨hx1, hx2⟩
    rcases Finset.mem_image.mp he1 with ⟨k1, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨k2, _, rfl⟩
    have hk : k1 ≠ k2 := fun h => hne (by subst h; rfl)
    have copy_of : ∀ k : Fin 3, x ∈ s(g82eA k, g82eB k) →
        some (k, g82u0, 0) ∈ x.1 := by
      intro k hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_left _ _
    have hc2 := copy_of k2 hx2
    have hall1 : ∀ z ∈ x.1, inCopy k1 z = true := by
      intro z hz
      rcases Sym2.mem_iff.mp hx1 with rfl | rfl
      · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [inCopy]
      · rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp [inCopy]
    have h12 := hall1 (some (k2, g82u0, 0)) hc2
    simp [inCopy] at h12
    exact hk h12.symm

abbrev h123Graph : SimpleGraph {e : Sym2 G82Vert // e ∈ g82Graph.edgeFinset} :=
  deleteEdgeFinset (lineGraph g82Graph) g82Matching

private lemma h123_props :
    IsSparse23V h123Graph ∧
      h123Graph.edgeFinset.card = 2 * g82Graph.edgeFinset.card - 3 ∧
      (∀ e, 3 ≤ h123Graph.degree e ∧ h123Graph.degree e ≤ 4) ∧
      ¬ IsDegenerateV h123Graph 2 ∧
      h123Graph.maxDegree = 4 :=
  lineGraph_3conn_cubic_minus_3matching_isSparse23 g82Graph g82_degree_three g82_is3Conn
    (by rw [g82_edgeFinset_card]; omega) g82Matching g82Matching_isMatching g82Matching_card

theorem h123_isSparse23V : IsSparse23V h123Graph := h123_props.1

theorem h123_not_isDegenerateV_two : ¬ IsDegenerateV h123Graph 2 := h123_props.2.2.2.1

theorem h123_maxDegree_eq_four : h123Graph.maxDegree = 4 := h123_props.2.2.2.2

theorem h123_not_hasTwoLF : ¬ HasTwoLF h123Graph := by
  intro hlf
  have hcard : Fintype.card {e : Sym2 G82Vert // e ∈ g82Graph.edgeFinset} = 123 := by
    rw [Fintype.card_coe, g82_edgeFinset_card]
  have hedges : h123Graph.edgeFinset.card =
      2 * Fintype.card {e : Sym2 G82Vert // e ∈ g82Graph.edgeFinset} - 3 := by
    rw [h123_props.2.1, hcard, g82_edgeFinset_card]
  obtain ⟨f, hf⟩ := exists_hamPath_of_hasTwoLF_tight h123Graph (by rw [hcard]; omega) hedges hlf
  have hhp_LG : HasHamPath (lineGraph g82Graph) :=
    ⟨f, fun i hi => (hf i hi).1⟩
  obtain ⟨L, hL⟩ := lineGraph_hamPath_implies_domTrail g82Graph
    (by rw [g82_edgeFinset_card]; omega) hhp_LG
  exact g82_no_domTrail L hL

end H123Counterexample

end Arxiv200706066Sparse23G82
