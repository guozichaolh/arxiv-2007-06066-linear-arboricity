import MinimalCounterexample_core
import MaximalTwoDegenerate_cert

/-!
# Maximal 2-Degenerate Delta <= 4 Unconditional Proof in Lean 4

Proves that every maximal 2-degenerate graph on `n >= 2` vertices (`m = 2 * n - 3`)
with maximum degree at most 4 realizes one of the 10 minimal frontier states in
`Arxiv200706066MaxCert`, and consequently admits a 2-linear coloring (`HasTwoLF`)
as well as the `I1` bichromatic degree-2 vertex property.
-/

namespace Arxiv200706066MaxCore

open SimpleGraph Finset Arxiv200706066Core Arxiv200706066MaxCert

section CertExtraction

lemma mem_allShapes (sh : Shape) : sh ∈ allShapes := by
  cases sh <;> simp [allShapes]

lemma shapeList_pos (sh : Shape) : ∀ d ∈ shapeList sh, 0 < d := by
  cases sh <;> decide

lemma mem_of_contains_true {α : Type} [DecidableEq α] :
    ∀ {xs : List α} {x : α}, xs.contains x = true → x ∈ xs
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    change (x == y || ys.contains x) = true at h
    rcases Bool.or_eq_true (x == y) (ys.contains x) |>.mp h with hxy | hys
    · rw [beq_iff_eq.mp hxy]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (mem_of_contains_true hys)

lemma getElem_congr_val {α : Type} (xs : List α) {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (h : i = j) :
    xs[i]'hi = xs[j]'hj := by
  subst h; rfl

lemma getNthD_eq_getElem :
    ∀ (xs : List Nat) (i d : Nat) (hi : i < xs.length), getNthD xs i d = xs[i]'hi
  | [], _, _, hi => by simp at hi
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, n + 1, d, hi => getNthD_eq_getElem xs n d (Nat.lt_of_succ_lt_succ hi)

lemma remDef_eq_nat (sh : Shape) {u w z : Nat} (huw : u < w) (hz : z < (shapeList sh).length) :
    remDef sh u w z =
      (shapeList sh)[z]'hz - (if z = u then 1 else 0) - (if z = w then 1 else 0) := by
  unfold remDef
  rw [getNthD_eq_getElem (shapeList sh) z 0 hz]
  have huw' : u ≠ w := Nat.ne_of_lt huw
  by_cases hzu : z = u
  · have hzw : z ≠ w := hzu ▸ huw'
    simp [hzu, hzw, huw']
  · by_cases hzw : z = w
    · simp [hzu, hzw, huw'.symm]
    · simp [hzu, hzw]

lemma checkValidPerm_spec {sh : Shape} {perm : List Nat}
    (hv : checkValidPerm sh perm = true) :
    perm.length = (shapeList sh).length ∧
    (∀ v, v < (shapeList sh).length → v ∈ perm) ∧
    (∀ (i : Nat) (hi : i < perm.length), perm[i]'hi < (shapeList sh).length) ∧
    (∀ (i j : Nat) (hi : i < perm.length) (hj : j < perm.length), i ≠ j → perm[i]'hi ≠ perm[j]'hj) ∧
    ∀ (v : Nat) (hv1 : v < (shapeList sh).length) (hp : v < perm.length)
      (hvp : perm[v]'hp < (shapeList sh).length),
      (shapeList sh)[perm[v]'hp]'hvp = (shapeList sh)[v]'hv1 := by
  unfold checkValidPerm at hv
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hv
  rcases hv with ⟨⟨⟨⟨hlen, hmem⟩, hlt⟩, hinj⟩, hsh⟩
  refine ⟨hlen, fun v hv' => mem_of_contains_true (hmem v hv'), ?_, ?_, ?_⟩
  · intro i hi
    have hik : i < (shapeList sh).length := hlen ▸ hi
    have hl := hlt i hik
    rw [getNthD_eq_getElem perm i (shapeList sh).length hi] at hl
    exact of_decide_eq_true hl
  · intro i j hi hj hij
    have hik : i < (shapeList sh).length := hlen ▸ hi
    have hjk : j < (shapeList sh).length := hlen ▸ hj
    have hij' := hinj i hik j hjk
    simp only [bne_iff_ne, ne_eq] at hij'
    rw [if_pos hij] at hij'
    have hdiff := bne_iff_ne.mp hij'
    rwa [getNthD_eq_getElem perm i _ hi, getNthD_eq_getElem perm j _ hj] at hdiff
  · intro v hv1 hp hvp
    have h5 := hsh v hv1
    rw [getNthD_eq_getElem perm v 0 hp, getNthD_eq_getElem (shapeList sh) (perm[v]'hp) 0 hvp,
      getNthD_eq_getElem (shapeList sh) v 0 hv1] at h5
    exact h5

lemma checkTargetItemsOne_spec (sh : Shape) {u w : Nat}
    (huw : u < w) (hw : w < (shapeList sh).length) :
    checkTargetItemsOne sh u w = true := by
  have h := cert_targetItems_ok
  unfold checkAllTargetItems at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hw' := h sh (mem_allShapes sh) u (Nat.lt_trans huw hw) w hw
  simpa [huw] using hw'

lemma targetItems_fst_eq (sh : Shape) {u w : Nat} (huw : u < w) (hw : w < (shapeList sh).length) :
    (targetItems sh u w).map Prod.fst = shapeList (targetShape sh u w) := by
  have h := checkTargetItemsOne_spec sh huw hw
  unfold checkTargetItemsOne at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

lemma targetItems_length (sh : Shape) {u w : Nat} (huw : u < w) (hw : w < (shapeList sh).length) :
    (targetItems sh u w).length = (shapeList (targetShape sh u w)).length := by
  have h := targetItems_fst_eq sh huw hw
  simpa using congrArg List.length h

lemma targetItems_snd_inj (sh : Shape) {u w : Nat} (huw : u < w) (hw : w < (shapeList sh).length) :
    ∀ (p q : Nat) (hp : p < (targetItems sh u w).length) (hq : q < (targetItems sh u w).length),
      p ≠ q → ((targetItems sh u w)[p]'hp).2 ≠ ((targetItems sh u w)[q]'hq).2 := by
  have h := checkTargetItemsOne_spec sh huw hw
  unfold checkTargetItemsOne at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  intro p q hp hq hpq
  have h0 := h.1.1.2 p hp q hq
  simp only [bne_iff_ne, ne_eq] at h0
  rw [if_pos hpq] at h0
  have h1 := bne_iff_ne.mp h0
  have hp' : p < ((targetItems sh u w).map Prod.snd).length := by simpa using hp
  have hq' : q < ((targetItems sh u w).map Prod.snd).length := by simpa using hq
  rw [getNthD_eq_getElem _ p _ hp', getNthD_eq_getElem _ q _ hq'] at h1
  simpa using h1

lemma targetItems_mem_spec (sh : Shape) {u w : Nat} (huw : u < w) (hw : w < (shapeList sh).length) :
    ∀ pr ∈ targetItems sh u w,
      (pr.2 = (shapeList sh).length ∧ pr.1 = 2) ∨
      (pr.2 < (shapeList sh).length ∧ pr.1 = remDef sh u w pr.2 ∧ 0 < pr.1) := by
  have h := checkTargetItemsOne_spec sh huw hw
  unfold checkTargetItemsOne at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  intro pr hpr
  rcases h.2 pr hpr with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2, h3⟩

lemma targetItems_oldToNew_spec (sh : Shape) {u w : Nat} (huw : u < w) (hw : w < (shapeList sh).length)
    (oldIdx : Nat) (hold : oldIdx ≤ (shapeList sh).length)
    (hpos : oldIdx = (shapeList sh).length ∨ 0 < remDef sh u w oldIdx) :
    ∃ hni : oldToNew sh u w oldIdx < (targetItems sh u w).length,
      ((targetItems sh u w)[oldToNew sh u w oldIdx]'hni).2 = oldIdx ∧
      ((targetItems sh u w)[oldToNew sh u w oldIdx]'hni).1 =
        (if oldIdx = (shapeList sh).length then 2 else remDef sh u w oldIdx) := by
  have h := checkTargetItemsOne_spec sh huw hw
  unfold checkTargetItemsOne at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have h0 := h.1.2 oldIdx (Nat.lt_succ_of_le hold)
  have hcond : (oldIdx == (shapeList sh).length || decide (remDef sh u w oldIdx > 0)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact hpos
  simp only [hcond, ite_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h0
  rcases h0 with ⟨⟨hni, hsnd⟩, hfst⟩
  refine ⟨hni, ?_, ?_⟩
  · have hni' : oldToNew sh u w oldIdx < ((targetItems sh u w).map Prod.snd).length := by simpa using hni
    rw [getNthD_eq_getElem _ _ _ hni'] at hsnd
    simpa using hsnd
  · have hni' : oldToNew sh u w oldIdx < ((targetItems sh u w).map Prod.fst).length := by simpa using hni
    rw [getNthD_eq_getElem _ _ _ hni'] at hfst
    simpa [beq_iff_eq] using hfst

lemma checkPStateValid_spec {sh : Shape} {st : PState}
    (hv : checkPStateValid (shapeList sh) st = true) :
    st.a < st.b ∧ st.b < (shapeList sh).length ∧
    st.c ≤ st.d ∧ st.d < (shapeList sh).length ∧
    st.e ≤ st.f ∧ st.f < (shapeList sh).length ∧
    st.c ≠ st.e ∧ st.c ≠ st.f ∧ st.d ≠ st.e ∧ st.d ≠ st.f ∧
    ∀ (v : Nat) (hv' : v < (shapeList sh).length),
      (pstateFields st).count v = (shapeList sh)[v]'hv' := by
  unfold checkPStateValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hbk⟩, hcd⟩, hdk⟩, hef⟩, hfk⟩, hce⟩, hcf⟩, hde⟩, hdf⟩, hcnt⟩
  refine ⟨hab, hbk, hcd, hdk, hef, hfk, hce, hcf, hde, hdf, fun v hv' => ?_⟩
  have hcv := hcnt v hv'
  rwa [getNthD_eq_getElem (shapeList sh) v 0 hv'] at hcv

lemma nodeStates_valid (i : Fin 10) :
    ∀ st ∈ nodeStates i, checkPStateValid (shapeList (nodeShape i)) st = true := by
  have h := cert_nodeStates_valid
  unfold checkAllNodeStatesValid at h
  simp only [List.all_eq_true] at h
  exact h i (List.mem_finRange i)

lemma transition_exists (i : Fin 10) (u w : Nat)
    (huw : u < w) (hw : w < (shapeList (nodeShape i)).length) :
    ∃ j perm, transEntry i u w = some (j, perm) ∧
      nodeShape j = targetShape (nodeShape i) u w ∧
      checkValidPerm (targetShape (nodeShape i) u w) perm = true ∧
      ∀ st' ∈ nodeStates j,
        permPState perm st' ∈ stepStates (nodeShape i) u w (nodeStates i) := by
  have h := cert_transitions_ok
  unfold checkAllTransitions at h
  simp only [List.all_eq_true] at h
  have hti := h i (List.mem_finRange i)
  simp only [List.mem_range] at hti
  have ht := hti u (Nat.lt_trans huw hw) w hw
  simp only [huw, ite_true] at ht
  unfold checkTransition at ht
  cases htr : transEntry i u w with
  | none => simp [htr] at ht
  | some jp =>
    rcases jp with ⟨j, perm⟩
    simp only [htr, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ht
    rcases ht with ⟨⟨hsh, hperm⟩, hstep⟩
    refine ⟨j, perm, rfl, hsh, hperm, fun st' hst' => ?_⟩
    exact mem_of_contains_true (hstep st' hst')

lemma mem_stepStates_iff (sh : Shape) (u w : Nat) :
    ∀ (sts : List PState) (st' : PState),
      st' ∈ stepStates sh u w sts ↔ ∃ st ∈ sts, st' ∈ stepOnePState sh u w st
  | [], _ => by simp [stepStates]
  | st :: rest, st' => by
    simp only [stepStates, List.mem_append, List.mem_cons]
    rw [mem_stepStates_iff sh u w rest st']
    constructor
    · rintro (h | ⟨s, hs, hs'⟩)
      · exact ⟨st, Or.inl rfl, h⟩
      · exact ⟨s, Or.inr hs, hs'⟩
    · rintro ⟨s, rfl | hs, hs'⟩
      · exact Or.inl hs'
      · exact Or.inr ⟨s, hs, hs'⟩

end CertExtraction

section MaximalPeeling

lemma card_subtype_ne_eq {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V | x ≠ v} = Fintype.card V - 1 := by
  classical
  have heq : Fintype.card {x : V | x ≠ v} = Fintype.card (Finset.univ.erase v : Finset V) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_erase.mp hx).1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [heq, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

lemma edgeFinset_card_eq_induce_add_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    [Fintype {x : V | x ≠ v}] [DecidableRel (G.induce {x : V | x ≠ v}).Adj] :
    G.edgeFinset.card = (G.induce {x : V | x ≠ v}).edgeFinset.card + G.degree v := by
  have hhandG := G.sum_degrees_eq_twice_card_edges
  have hhandG' := (G.induce {x : V | x ≠ v}).sum_degrees_eq_twice_card_edges
  have hsplit : ∑ x : V, G.degree x = G.degree v + ∑ x : {x : V | x ≠ v}, G.degree x.1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun x => G.degree x) (Finset.mem_univ v)]
    congr 1
    refine (Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_).symm
    · intro x _
      exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro b hb
      rcases Finset.mem_erase.mp hb with ⟨hbv, _⟩
      exact ⟨⟨b, hbv⟩, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  have hpoint : ∀ x : {x : V | x ≠ v},
      (G.induce {x : V | x ≠ v}).degree x + (if G.Adj v x.1 then 1 else 0) = G.degree x.1 := by
    intro x
    by_cases hadj : G.Adj v x.1
    · rw [if_pos hadj]
      exact degree_induce_ne_add_one G hadj
    · rw [if_neg hadj, add_zero]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy; rw [mem_neighborFinset, induce_adj] at hy; exact (mem_neighborFinset G x.1 y.1).mpr hy
      · intro a _ b _ hab; exact Subtype.ext hab
      · intro w hw
        rw [mem_neighborFinset] at hw
        have hwv : w ≠ v := fun heqv => hadj (heqv ▸ hw.symm)
        exact ⟨⟨w, hwv⟩, (mem_neighborFinset _ x ⟨w, hwv⟩).mpr hw, rfl⟩
  have hsum_eq : ∑ x : {x : V | x ≠ v}, (G.induce {x : V | x ≠ v}).degree x +
      ∑ x : {x : V | x ≠ v}, (if G.Adj v x.1 then 1 else 0) =
      ∑ x : {x : V | x ≠ v}, G.degree x.1 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => hpoint x
  have hdegv : ∑ x : {x : V | x ≠ v}, (if G.Adj v x.1 then 1 else 0) = G.degree v := by
    rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact (mem_neighborFinset G v x.1).mpr hx.2
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro w hw
      rw [mem_neighborFinset] at hw
      refine ⟨⟨w, hw.ne'⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hw⟩
  omega

lemma edgeFinset_card_le_of_isDegenerateV_two :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 2 ≤ n → IsDegenerateV G 2 → G.edgeFinset.card ≤ 2 * n - 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hn hdeg
    haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    by_cases hn2 : n = 2
    · subst hn2
      obtain ⟨v⟩ := ‹Nonempty V›
      have hcard' : Fintype.card {x : V | x ≠ v} = 1 := by
        rw [card_subtype_ne_eq v, hcard]
      have hsub : Subsingleton {x : V | x ≠ v} :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hzero : ∀ x : {x : V | x ≠ v}, (G.induce {x : V | x ≠ v}).degree x = 0 := fun x => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro y hy
        rw [mem_neighborFinset] at hy
        exact hy.ne (Subsingleton.elim x y)
      have hhand := (G.induce {x : V | x ≠ v}).sum_degrees_eq_twice_card_edges
      have hcardE' : (G.induce {x : V | x ≠ v}).edgeFinset.card = 0 := by
        have hz : ∑ x : {x : V | x ≠ v}, (G.induce {x : V | x ≠ v}).degree x = 0 :=
          Finset.sum_eq_zero fun x _ => hzero x
        omega
      have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts (v := v)
      have heq := edgeFinset_card_eq_induce_add_degree G v
      omega
    · have hge3 : 3 ≤ n := by omega
      obtain ⟨v, _, hvdeg⟩ := hdeg Finset.univ Finset.univ_nonempty
      have hvdeg2 : G.degree v ≤ 2 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : G.neighborFinset v ⊆ Finset.univ.filter (G.Adj v) := by
          intro w hw
          rw [mem_neighborFinset] at hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
        exact (Finset.card_le_card hsub).trans hvdeg
      have hcard' : Fintype.card {x : V | x ≠ v} = n - 1 := by
        rw [card_subtype_ne_eq v, hcard]
      have hlt' : n - 1 < n := by omega
      have hih := ih (n - 1) hlt' {x : V | x ≠ v} (G.induce {x : V | x ≠ v}) hcard' (by omega)
        (isDegenerateV_induce G hdeg {x : V | x ≠ v})
      have heq := edgeFinset_card_eq_induce_add_degree G v
      omega

lemma exists_deg2_peel_of_maximal {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hge3 : 3 ≤ Fintype.card V) (hdeg : IsDegenerateV G 2)
    (hmaxE : G.edgeFinset.card = 2 * Fintype.card V - 3) :
    ∃ v : V, G.degree v = 2 ∧
      (G.induce {x : V | x ≠ v}).edgeFinset.card = 2 * (Fintype.card V - 1) - 3 := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, _, hvdeg⟩ := hdeg Finset.univ Finset.univ_nonempty
  have hvdeg2 : G.degree v ≤ 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v ⊆ Finset.univ.filter (G.Adj v) := by
      intro w hw
      rw [mem_neighborFinset] at hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
    exact (Finset.card_le_card hsub).trans hvdeg
  have hcard' : Fintype.card {x : V | x ≠ v} = Fintype.card V - 1 := card_subtype_ne_eq v
  have hle' := edgeFinset_card_le_of_isDegenerateV_two (Fintype.card V - 1) {x : V | x ≠ v}
    (G.induce {x : V | x ≠ v}) hcard' (by omega) (isDegenerateV_induce G hdeg {x : V | x ≠ v})
  have heq := edgeFinset_card_eq_induce_add_degree G v
  refine ⟨v, by omega, by omega⟩

end MaximalPeeling

section FrontierAndRealizes

def IsFrontier {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : List V) (sh : Shape) : Prop :=
  F.Nodup ∧ F.length = (shapeList sh).length ∧
    (∀ x : V, x ∉ F → G.degree x = 4) ∧
    ∀ (idx : Nat) (h1 : idx < F.length) (h2 : idx < (shapeList sh).length),
      G.degree (F[idx]'h1) + (shapeList sh)[idx]'h2 = 4

def countAt {V : Type} [DecidableEq V] (F : List V) (idxs : List Nat) (x : V) : Nat :=
  (idxs.filterMap (fun i => F[i]?)).count x

lemma countAt_pair {V : Type} [DecidableEq V] (F : List V) {a b : Nat}
    (ha : a < F.length) (hb : b < F.length) (x : V) :
    countAt F [a, b] x = (if F[a]'ha = x then 1 else 0) + (if F[b]'hb = x then 1 else 0) := by
  unfold countAt
  simp [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, List.count_cons, beq_iff_eq]
  omega

lemma countAt_quad {V : Type} [DecidableEq V] (F : List V) {c d e f : Nat}
    (hc : c < F.length) (hd : d < F.length) (he : e < F.length) (hf : f < F.length) (x : V) :
    countAt F [c, d, e, f] x =
      (if F[c]'hc = x then 1 else 0) + (if F[d]'hd = x then 1 else 0) +
      (if F[e]'he = x then 1 else 0) + (if F[f]'hf = x then 1 else 0) := by
  unfold countAt
  simp [List.getElem?_eq_getElem hc, List.getElem?_eq_getElem hd,
    List.getElem?_eq_getElem he, List.getElem?_eq_getElem hf, List.count_cons, beq_iff_eq]
  omega

def Realizes {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : List V) (st : PState) : Prop :=
  st.a < F.length ∧ st.b < F.length ∧ st.c < F.length ∧
    st.d < F.length ∧ st.e < F.length ∧ st.f < F.length ∧
    ∃ (c : Sym2 V → Fin 2) (side : V → Bool),
      IsLinearColoringV G c ∧
      (∀ x : V, (colorClassV G c 0).degree x + countAt F [st.a, st.b] x = 2) ∧
      (∀ x : V, (colorClassV G c 1).degree x + countAt F [st.c, st.d, st.e, st.f] x = 2) ∧
      (∀ x y : V, (colorClassV G c 1).Adj x y → side x = side y) ∧
      ∀ (hc : st.c < F.length) (hd : st.d < F.length)
        (he : st.e < F.length) (hf : st.f < F.length),
        side (F[st.c]'hc) = false ∧ side (F[st.d]'hd) = false ∧
        side (F[st.e]'he) = true ∧ side (F[st.f]'hf) = true

lemma side_eq_of_reachable {V : Type} {H : SimpleGraph V} {side : V → Bool}
    (hs : ∀ x y, H.Adj x y → side x = side y) {x y : V} (hr : H.Reachable x y) :
    side x = side y := by
  rcases hr with ⟨w⟩
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hs _ _ hadj).trans ih

lemma countAt_pair_normPair {V : Type} [DecidableEq V] (F : List V) {a b : Nat}
    (ha : a < F.length) (hb : b < F.length)
    (h1 : (normPair a b).1 < F.length) (h2 : (normPair a b).2 < F.length) (x : V) :
    countAt F [(normPair a b).1, (normPair a b).2] x = countAt F [a, b] x := by
  rw [countAt_pair F h1 h2 x, countAt_pair F ha hb x]
  by_cases hab : a ≤ b
  · have e1 : (normPair a b).1 = a := by simp [normPair, hab]
    have e2 : (normPair a b).2 = b := by simp [normPair, hab]
    rw [getElem_congr_val F h1 ha e1, getElem_congr_val F h2 hb e2]
  · have e1 : (normPair a b).1 = b := by simp [normPair, hab]
    have e2 : (normPair a b).2 = a := by simp [normPair, hab]
    rw [getElem_congr_val F h1 hb e1, getElem_congr_val F h2 ha e2]
    omega

lemma realizes_swap_cdef {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : List V) {a b c d e f : Nat}
    (hR : Realizes G F ⟨a, b, c, d, e, f⟩) :
    Realizes G F ⟨a, b, e, f, c, d⟩ := by
  rcases hR with ⟨ha, hb, hc, hd, he, hf, col, side, hlin, hd0, hd1, hadj, hside⟩
  obtain ⟨h1, h2, h3, h4⟩ := hside hc hd he hf
  refine ⟨ha, hb, he, hf, hc, hd, col, fun z => !side z, hlin, hd0, fun x => ?_,
    fun x y hxy => congrArg Bool.not (hadj x y hxy), fun _ _ _ _ => ?_⟩
  · have hdx := hd1 x
    rw [countAt_quad F he hf hc hd x]
    rw [countAt_quad F hc hd he hf x] at hdx
    omega
  · simp [h1, h2, h3, h4]

lemma realizes_normPState_iff {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : List V) {a b c d e f : Nat}
    (ha : a < F.length) (hb : b < F.length) (hc : c < F.length)
    (hd : d < F.length) (he : e < F.length) (hf : f < F.length) :
    Realizes G F ⟨a, b, c, d, e, f⟩ ↔ Realizes G F (normPState a b c d e f) := by
  have hab_lt : (normPair a b).1 < F.length ∧ (normPair a b).2 < F.length := by
    unfold normPair; split_ifs <;> exact ⟨‹_›, ‹_›⟩
  have hcd_lt : (normPair c d).1 < F.length ∧ (normPair c d).2 < F.length := by
    unfold normPair; split_ifs <;> exact ⟨‹_›, ‹_›⟩
  have hef_lt : (normPair e f).1 < F.length ∧ (normPair e f).2 < F.length := by
    unfold normPair; split_ifs <;> exact ⟨‹_›, ‹_›⟩
  have h_ab : ∀ x : V, countAt F [(normPair a b).1, (normPair a b).2] x = countAt F [a, b] x := by
    intro x
    exact countAt_pair_normPair F ha hb hab_lt.1 hab_lt.2 x
  have h_cdef : ∀ x : V,
      countAt F [(normPair c d).1, (normPair c d).2, (normPair e f).1, (normPair e f).2] x =
        countAt F [c, d, e, f] x := by
    intro x
    rw [countAt_quad F hcd_lt.1 hcd_lt.2 hef_lt.1 hef_lt.2 x, countAt_quad F hc hd he hf x]
    have p1 := countAt_pair_normPair F hc hd hcd_lt.1 hcd_lt.2 x
    have p2 := countAt_pair_normPair F he hf hef_lt.1 hef_lt.2 x
    rw [countAt_pair F hcd_lt.1 hcd_lt.2 x, countAt_pair F hc hd x] at p1
    rw [countAt_pair F hef_lt.1 hef_lt.2 x, countAt_pair F he hf x] at p2
    omega
  have h_efcd : ∀ x : V,
      countAt F [(normPair e f).1, (normPair e f).2, (normPair c d).1, (normPair c d).2] x =
        countAt F [c, d, e, f] x := by
    intro x
    rw [countAt_quad F hef_lt.1 hef_lt.2 hcd_lt.1 hcd_lt.2 x, countAt_quad F hc hd he hf x]
    have p1 := countAt_pair_normPair F hc hd hcd_lt.1 hcd_lt.2 x
    have p2 := countAt_pair_normPair F he hf hef_lt.1 hef_lt.2 x
    rw [countAt_pair F hcd_lt.1 hcd_lt.2 x, countAt_pair F hc hd x] at p1
    rw [countAt_pair F hef_lt.1 hef_lt.2 x, countAt_pair F he hf x] at p2
    omega
  unfold normPState
  dsimp only
  split_ifs with hle
  · constructor
    · rintro ⟨_, _, _, _, _, _, col, side, hlin, hd0, hd1, hadj, hside⟩
      obtain ⟨hsc, hsd, hse, hsf⟩ := hside hc hd he hf
      refine ⟨hab_lt.1, hab_lt.2, hcd_lt.1, hcd_lt.2, hef_lt.1, hef_lt.2,
        col, side, hlin, fun x => ?_, fun x => ?_, hadj, fun _ _ _ _ => ?_⟩
      · rw [h_ab x]; exact hd0 x
      · rw [h_cdef x]; exact hd1 x
      · unfold normPair at hcd_lt hef_lt ⊢
        split_ifs at hcd_lt hef_lt ⊢
        all_goals exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
    · rintro ⟨_, _, _, _, _, _, col, side, hlin, hd0, hd1, hadj, hside⟩
      obtain ⟨h1, h2, h3, h4⟩ := hside hcd_lt.1 hcd_lt.2 hef_lt.1 hef_lt.2
      refine ⟨ha, hb, hc, hd, he, hf, col, side, hlin, fun x => ?_, fun x => ?_, hadj, fun _ _ _ _ => ?_⟩
      · rw [← h_ab x]; exact hd0 x
      · rw [← h_cdef x]; exact hd1 x
      · unfold normPair at h1 h2 h3 h4 hcd_lt hef_lt
        split_ifs at h1 h2 h3 h4 hcd_lt hef_lt
        all_goals exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
  · constructor
    · rintro ⟨_, _, _, _, _, _, col, side, hlin, hd0, hd1, hadj, hside⟩
      obtain ⟨hsc, hsd, hse, hsf⟩ := hside hc hd he hf
      refine ⟨hab_lt.1, hab_lt.2, hef_lt.1, hef_lt.2, hcd_lt.1, hcd_lt.2,
        col, fun z => !side z, hlin, fun x => ?_, fun x => ?_,
        fun x y hxy => congrArg Bool.not (hadj x y hxy), fun _ _ _ _ => ?_⟩
      · rw [h_ab x]; exact hd0 x
      · rw [h_efcd x]; exact hd1 x
      · unfold normPair at hcd_lt hef_lt ⊢
        split_ifs at hcd_lt hef_lt ⊢
        all_goals simp [hsc, hsd, hse, hsf]
    · rintro ⟨_, _, _, _, _, _, col, side, hlin, hd0, hd1, hadj, hside⟩
      obtain ⟨h1, h2, h3, h4⟩ := hside hef_lt.1 hef_lt.2 hcd_lt.1 hcd_lt.2
      refine ⟨ha, hb, hc, hd, he, hf, col, fun z => !side z, hlin, fun x => ?_, fun x => ?_,
        fun x y hxy => congrArg Bool.not (hadj x y hxy), fun _ _ _ _ => ?_⟩
      · rw [← h_ab x]; exact hd0 x
      · rw [← h_efcd x]; exact hd1 x
      · unfold normPair at h1 h2 h3 h4 hcd_lt hef_lt
        split_ifs at h1 h2 h3 h4 hcd_lt hef_lt
        all_goals simp [h1, h2, h3, h4]

def permFrontier {V : Type} (perm : List Nat) (rawF : List V) : List V :=
  perm.filterMap fun idx => rawF[idx]?

lemma permFrontier_length {V : Type} :
    ∀ (perm : List Nat) (rawF : List V),
      (∀ idx ∈ perm, idx < rawF.length) → (permFrontier perm rawF).length = perm.length
  | [], _, _ => rfl
  | idx :: rest, rawF, hlt => by
    have hidx : idx < rawF.length := hlt idx List.mem_cons_self
    unfold permFrontier
    rw [List.filterMap_cons, List.getElem?_eq_getElem hidx]
    simp only [List.length_cons]
    exact congrArg Nat.succ (permFrontier_length rest rawF fun z hz => hlt z (List.mem_cons_of_mem _ hz))

lemma permFrontier_getElem {V : Type} :
    ∀ (perm : List Nat) (rawF : List V)
      (hlt : ∀ idx ∈ perm, idx < rawF.length)
      (i : Nat) (hi : i < (permFrontier perm rawF).length) (hp : i < perm.length)
      (hr : perm[i]'hp < rawF.length),
      (permFrontier perm rawF)[i]'hi = rawF[perm[i]'hp]'hr
  | [], _, _, _, _, hp, _ => by simp at hp
  | idx :: rest, rawF, hlt, 0, hi, hp, hr => by
    have hidx : idx < rawF.length := hlt idx List.mem_cons_self
    simp only [permFrontier, List.filterMap_cons, List.getElem?_eq_getElem hidx] at hi ⊢
    rfl
  | idx :: rest, rawF, hlt, n + 1, hi, hp, hr => by
    have hidx : idx < rawF.length := hlt idx List.mem_cons_self
    have hrest : ∀ z ∈ rest, z < rawF.length := fun z hz => hlt z (List.mem_cons_of_mem _ hz)
    have hplen : (permFrontier rest rawF).length = rest.length := permFrontier_length rest rawF hrest
    simp only [permFrontier, List.filterMap_cons, List.getElem?_eq_getElem hidx] at hi ⊢
    exact permFrontier_getElem rest rawF hrest n (by simpa [hplen] using Nat.lt_of_succ_lt_succ hp)
      (Nat.lt_of_succ_lt_succ hp) hr

lemma isFrontier_permFrontier {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {rawF : List V} {sh : Shape} {perm : List Nat}
    (hF : IsFrontier G rawF sh) (hperm : checkValidPerm sh perm = true) :
    IsFrontier G (permFrontier perm rawF) sh := by
  rcases hF with ⟨hnodup, hlen_raw, hdeg4, hdegF⟩
  rcases checkValidPerm_spec hperm with ⟨hlen_p, hmem_p, hlt_p, hinj_p, hsh_p⟩
  have hlt_mem : ∀ idx ∈ perm, idx < rawF.length := by
    intro idx hidx
    rcases List.mem_iff_getElem.mp hidx with ⟨i, hi, rfl⟩
    rw [hlen_raw]
    exact hlt_p i hi
  have hlen_pf : (permFrontier perm rawF).length = (shapeList sh).length := by
    rw [permFrontier_length perm rawF hlt_mem, hlen_p]
  refine ⟨?_, hlen_pf, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    have hip : i < perm.length := by omega
    have hjp : j < perm.length := by omega
    have hir : perm[i]'hip < rawF.length := hlen_raw.symm ▸ hlt_p i hip
    have hjr : perm[j]'hjp < rawF.length := hlen_raw.symm ▸ hlt_p j hjp
    rw [permFrontier_getElem perm rawF hlt_mem i hi hip hir,
      permFrontier_getElem perm rawF hlt_mem j hj hjp hjr] at hij
    have hidx_eq : perm[i]'hip = perm[j]'hjp :=
      Fin.val_eq_of_eq ((List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨perm[i]'hip, hir⟩) (a₂ := ⟨perm[j]'hjp, hjr⟩) hij)
    by_contra hne
    have hne_val : i ≠ j := fun h => hne (Fin.ext h)
    exact hinj_p i j hip hjp hne_val hidx_eq
  · intro x hxnot
    refine hdeg4 x fun hmem => hxnot ?_
    rcases List.mem_iff_getElem.mp hmem with ⟨v, hv, rfl⟩
    have hvsh : v < (shapeList sh).length := hlen_raw ▸ hv
    rcases List.mem_iff_getElem.mp (hmem_p v hvsh) with ⟨i, hi, hpi⟩
    have hipf : i < (permFrontier perm rawF).length := by omega
    have hir : perm[i]'hi < rawF.length := by omega
    have hget := permFrontier_getElem perm rawF hlt_mem i hipf hi hir
    have hvr : rawF[perm[i]'hi]'hir = rawF[v]'hv := by congr 1
    rw [← hvr, ← hget]
    exact List.getElem_mem hipf
  · intro idx h1 h2
    have hip : idx < perm.length := by omega
    have hvp : perm[idx]'hip < (shapeList sh).length := hlt_p idx hip
    have hir : perm[idx]'hip < rawF.length := hlen_raw.symm ▸ hvp
    rw [permFrontier_getElem perm rawF hlt_mem idx h1 hip hir, ← hsh_p idx h2 hip hvp]
    exact hdegF (perm[idx]'hip) hir hvp

lemma realizes_permPState {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {rawF : List V} {sh : Shape} {perm : List Nat} {st : PState}
    (hlen_raw : rawF.length = (shapeList sh).length)
    (hperm : checkValidPerm sh perm = true)
    (hst : checkPStateValid (shapeList sh) st = true)
    (hR : Realizes G rawF (permPState perm st)) :
    Realizes G (permFrontier perm rawF) st := by
  rcases checkValidPerm_spec hperm with ⟨hlen_p, _, hlt_p, _, _⟩
  rcases checkPStateValid_spec hst with ⟨hab, hbk, hcd, hdk, hef, hfk, _, _, _, _, _⟩
  have hlt_mem : ∀ idx ∈ perm, idx < rawF.length := by
    intro idx hidx
    rcases List.mem_iff_getElem.mp hidx with ⟨i, hi, rfl⟩
    rw [hlen_raw]
    exact hlt_p i hi
  have hpf_len : (permFrontier perm rawF).length = (shapeList sh).length := by
    rw [permFrontier_length perm rawF hlt_mem, hlen_p]
  have ha_sh : st.a < (shapeList sh).length := by omega
  have hc_sh : st.c < (shapeList sh).length := by omega
  have he_sh : st.e < (shapeList sh).length := by omega
  have ha_p : st.a < perm.length := hlen_p.symm ▸ ha_sh
  have hb_p : st.b < perm.length := hlen_p.symm ▸ hbk
  have hc_p : st.c < perm.length := hlen_p.symm ▸ hc_sh
  have hd_p : st.d < perm.length := hlen_p.symm ▸ hdk
  have he_p : st.e < perm.length := hlen_p.symm ▸ he_sh
  have hf_p : st.f < perm.length := hlen_p.symm ▸ hfk
  have hpa : getNthD perm st.a 0 < rawF.length := by
    rw [getNthD_eq_getElem perm st.a 0 ha_p, hlen_raw]; exact hlt_p st.a ha_p
  have hpb : getNthD perm st.b 0 < rawF.length := by
    rw [getNthD_eq_getElem perm st.b 0 hb_p, hlen_raw]; exact hlt_p st.b hb_p
  have hpc : getNthD perm st.c 0 < rawF.length := by
    rw [getNthD_eq_getElem perm st.c 0 hc_p, hlen_raw]; exact hlt_p st.c hc_p
  have hpd : getNthD perm st.d 0 < rawF.length := by
    rw [getNthD_eq_getElem perm st.d 0 hd_p, hlen_raw]; exact hlt_p st.d hd_p
  have hpe : getNthD perm st.e 0 < rawF.length := by
    rw [getNthD_eq_getElem perm st.e 0 he_p, hlen_raw]; exact hlt_p st.e he_p
  have hpf : getNthD perm st.f 0 < rawF.length := by
    rw [getNthD_eq_getElem perm st.f 0 hf_p, hlen_raw]; exact hlt_p st.f hf_p
  have hRu : Realizes G rawF
      ⟨getNthD perm st.a 0, getNthD perm st.b 0, getNthD perm st.c 0,
       getNthD perm st.d 0, getNthD perm st.e 0, getNthD perm st.f 0⟩ :=
    (realizes_normPState_iff G rawF hpa hpb hpc hpd hpe hpf).mpr hR
  rcases hRu with ⟨_, _, _, _, _, _, col, side, hlin, hd0, hd1, hadj, hside⟩
  have ha_pf : st.a < (permFrontier perm rawF).length := hpf_len.symm ▸ ha_sh
  have hb_pf : st.b < (permFrontier perm rawF).length := hpf_len.symm ▸ hbk
  have hc_pf : st.c < (permFrontier perm rawF).length := hpf_len.symm ▸ hc_sh
  have hd_pf : st.d < (permFrontier perm rawF).length := hpf_len.symm ▸ hdk
  have he_pf : st.e < (permFrontier perm rawF).length := hpf_len.symm ▸ he_sh
  have hf_pf : st.f < (permFrontier perm rawF).length := hpf_len.symm ▸ hfk
  have eq_get : ∀ (idx : Nat) (hpf_i : idx < (permFrontier perm rawF).length) (hp_i : idx < perm.length)
      (hr_i : getNthD perm idx 0 < rawF.length),
      (permFrontier perm rawF)[idx]'hpf_i = rawF[getNthD perm idx 0]'hr_i := by
    intro idx hpf_i hp_i hr_i
    have hir : perm[idx]'hp_i < rawF.length := by rwa [← getNthD_eq_getElem perm idx 0 hp_i]
    rw [permFrontier_getElem perm rawF hlt_mem idx hpf_i hp_i hir]
    congr 1
    exact (getNthD_eq_getElem perm idx 0 hp_i).symm
  refine ⟨ha_pf, hb_pf, hc_pf, hd_pf, he_pf, hf_pf, col, side, hlin, ?_, ?_, hadj, ?_⟩
  · intro x
    rw [countAt_pair (permFrontier perm rawF) ha_pf hb_pf x,
      eq_get st.a ha_pf ha_p hpa, eq_get st.b hb_pf hb_p hpb,
      ← countAt_pair rawF hpa hpb x]
    exact hd0 x
  · intro x
    rw [countAt_quad (permFrontier perm rawF) hc_pf hd_pf he_pf hf_pf x,
      eq_get st.c hc_pf hc_p hpc, eq_get st.d hd_pf hd_p hpd,
      eq_get st.e he_pf he_p hpe, eq_get st.f hf_pf hf_p hpf,
      ← countAt_quad rawF hpc hpd hpe hpf x]
    exact hd1 x
  · intro hc' hd' he' hf'
    obtain ⟨s1, s2, s3, s4⟩ := hside hpc hpd hpe hpf
    rw [eq_get st.c hc' hc_p hpc, eq_get st.d hd' hd_p hpd,
      eq_get st.e he' he_p hpe, eq_get st.f hf' hf_p hpf]
    exact ⟨s1, s2, s3, s4⟩

lemma degree_colorClassV_extend {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u1 u2 : V}
    (hne : u1 ≠ u2) (honly : ∀ z : V, G.Adj v z ↔ z = u1 ∨ z = u2)
    (c' : Sym2 {x : V // x ≠ v} → Fin 2) (col : V → Fin 2) (i : Fin 2)
    [DecidableRel (colorClassV G (extendColoring v c' col) i).Adj]
    [DecidableRel (colorClassV (G.induce {x : V | x ≠ v}) c' i).Adj] :
    (colorClassV G (extendColoring v c' col) i).degree v =
      (if col u1 = i then 1 else 0) + (if col u2 = i then 1 else 0) ∧
    ∀ (x : V) (hx : x ≠ v),
      (colorClassV G (extendColoring v c' col) i).degree x =
        (colorClassV (G.induce {z : V | z ≠ v}) c' i).degree ⟨x, hx⟩ +
          (if (x = u1 ∨ x = u2) ∧ col x = i then 1 else 0) := by
  classical
  let c := extendColoring v c' col
  let H := colorClassV G c i
  let H' := colorClassV (G.induce {z : V | z ≠ v}) c' i
  constructor
  · have hsub : H.neighborFinset v =
        ({u1, u2} : Finset V).filter (fun z => col z = i) := by
      ext z
      simp only [H, mem_neighborFinset, colorClassV_adj, Finset.mem_filter,
        Finset.mem_insert, Finset.mem_singleton, honly z, c, extendColoring_self_left]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hsub]
    by_cases hcol1 : col u1 = i <;> by_cases hcol2 : col u2 = i
    · have hf : ({u1, u2} : Finset V).filter (fun z => col z = i) = {u1, u2} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz; exact hz.1
        · rintro (rfl | rfl) <;> simp [hcol1, hcol2]
      rw [hf, Finset.card_pair hne]; simp [hcol1, hcol2]
    · have hf : ({u1, u2} : Finset V).filter (fun z => col z = i) = {u1} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hcz⟩; exact rfl; exact False.elim (hcol2 hcz)
        · rintro rfl; exact ⟨Or.inl rfl, hcol1⟩
      rw [hf, Finset.card_singleton]; simp [hcol1, hcol2]
    · have hf : ({u1, u2} : Finset V).filter (fun z => col z = i) = {u2} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hcz⟩; exact False.elim (hcol1 hcz); exact rfl
        · rintro rfl; exact ⟨Or.inr rfl, hcol2⟩
      rw [hf, Finset.card_singleton]; simp [hcol1, hcol2]
    · have hf : ({u1, u2} : Finset V).filter (fun z => col z = i) = ∅ := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) hcz <;> [exact hcol1 hcz; exact hcol2 hcz]
      rw [hf, Finset.card_empty]; simp [hcol1, hcol2]
  · intro x hx
    have hadj_iff : H.Adj v x ↔ (x = u1 ∨ x = u2) ∧ col x = i := by
      simp only [H, colorClassV_adj, honly x, c, extendColoring_self_left]
    have hind : (H.induce {z : V | z ≠ v}).degree ⟨x, hx⟩ = H'.degree ⟨x, hx⟩ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ => y) ?_ ?_ ?_
      · intro y hy
        rw [mem_neighborFinset, induce_adj, colorClassV_adj] at hy
        rw [mem_neighborFinset, colorClassV_adj, induce_adj]
        refine ⟨hy.1, ?_⟩
        have hce := extendColoring_ne v x y.1 c' col hx y.2
        exact hce.symm.trans hy.2
      · intro a _ b _ hab; exact hab
      · intro y hy
        rw [mem_neighborFinset, colorClassV_adj, induce_adj] at hy
        refine ⟨y, ?_, rfl⟩
        rw [mem_neighborFinset, induce_adj, colorClassV_adj]
        refine ⟨hy.1, ?_⟩
        have hce := extendColoring_ne v x y.1 c' col hx y.2
        exact hce.trans hy.2
    by_cases hcnd : (x = u1 ∨ x = u2) ∧ col x = i
    · rw [if_pos hcnd]
      have hadjH : H.Adj v x := hadj_iff.mpr hcnd
      have hadd := degree_induce_ne_add_one H hadjH
      rw [← hadd, hind]
    · rw [if_neg hcnd, add_zero]
      have hnadjH : ¬ H.Adj v x := fun h => hcnd (hadj_iff.mp h)
      have hsame := degree_induce_ne_of_not_adj H hx hnadjH
      rw [← hsame, hind]

def mapVertex {V : Type} (v : V) (F' : List {x : V // x ≠ v}) (oldIdx : Nat) : V :=
  match F'[oldIdx]? with
  | some x => x.1
  | none => v

lemma mapVertex_lt {V : Type} (v : V) (F' : List {x : V // x ≠ v})
    {idx : Nat} (hi : idx < F'.length) :
    mapVertex v F' idx = (F'[idx]'hi).1 := by
  unfold mapVertex
  rw [List.getElem?_eq_getElem hi]

lemma mapVertex_length {V : Type} (v : V) (F' : List {x : V // x ≠ v}) :
    mapVertex v F' F'.length = v := by
  unfold mapVertex
  simp

lemma mapVertex_inj {V : Type} (v : V) (F' : List {x : V // x ≠ v}) (hnodup : F'.Nodup)
    {i j : Nat} (hi : i ≤ F'.length) (hj : j ≤ F'.length)
    (heq : mapVertex v F' i = mapVertex v F' j) : i = j := by
  by_cases hil : i < F'.length <;> by_cases hjl : j < F'.length
  · rw [mapVertex_lt v F' hil, mapVertex_lt v F' hjl] at heq
    have hs : F'[i]'hil = F'[j]'hjl := Subtype.ext heq
    exact Fin.val_eq_of_eq ((List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i, hil⟩) (a₂ := ⟨j, hjl⟩) hs)
  · have hj_eq : j = F'.length := by omega
    subst hj_eq
    rw [mapVertex_lt v F' hil, mapVertex_length v F'] at heq
    exact False.elim ((F'[i]'hil).2 heq)
  · have hi_eq : i = F'.length := by omega
    subst hi_eq
    rw [mapVertex_length v F', mapVertex_lt v F' hjl] at heq
    exact False.elim ((F'[j]'hjl).2 heq.symm)
  · omega

def buildRawFrontier {V : Type} (v : V) (F' : List {x : V // x ≠ v})
    (sh : Shape) (u w : Nat) : List V :=
  (targetItems sh u w).map (fun pr => mapVertex v F' pr.2)

lemma buildRawFrontier_isFrontier {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u1 u2 : V}
    (hvdeg : G.degree v = 2) (h1 : G.Adj v u1) (h2 : G.Adj v u2)
    (honly : ∀ z : V, G.Adj v z ↔ z = u1 ∨ z = u2)
    {sh : Shape} {F' : List {x : V // x ≠ v}}
    (hF' : IsFrontier (G.induce {x : V | x ≠ v}) F' sh)
    {u w : Nat} (huw : u < w) (hw : w < F'.length)
    (hFu : (F'[u]'(Nat.lt_trans huw hw)).1 = u1) (hFw : (F'[w]'hw).1 = u2) :
    IsFrontier G (buildRawFrontier v F' sh u w) (targetShape sh u w) := by
  rcases hF' with ⟨hnodup', hlen', hdeg4', hdegF'⟩
  have hwsh : w < (shapeList sh).length := hlen' ▸ hw
  have hlen_raw : (buildRawFrontier v F' sh u w).length = (shapeList (targetShape sh u w)).length := by
    unfold buildRawFrontier
    rw [List.length_map, targetItems_length sh huw hwsh]
  refine ⟨?_, hlen_raw, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨p, hp⟩ ⟨q, hq⟩ hpq
    dsimp only at hpq
    have hpt : p < (targetItems sh u w).length := by simpa [buildRawFrontier] using hp
    have hqt : q < (targetItems sh u w).length := by simpa [buildRawFrontier] using hq
    simp only [buildRawFrontier, List.getElem_map] at hpq
    have hmemp := targetItems_mem_spec sh huw hwsh _ (List.getElem_mem hpt)
    have hmemq := targetItems_mem_spec sh huw hwsh _ (List.getElem_mem hqt)
    have hp_le : ((targetItems sh u w)[p]'hpt).2 ≤ F'.length := by
      rw [hlen']; rcases hmemp with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hq_le : ((targetItems sh u w)[q]'hqt).2 ≤ F'.length := by
      rw [hlen']; rcases hmemq with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hsnd_eq := mapVertex_inj v F' hnodup' hp_le hq_le hpq
    by_contra hne_fin
    have hne_pq : p ≠ q := fun h => hne_fin (Fin.ext h)
    exact targetItems_snd_inj sh huw hwsh p q hpt hqt hne_pq hsnd_eq
  · intro x hxnot
    have hxv : x ≠ v := by
      intro hxeq
      subst x
      obtain ⟨hni, hsnd, _⟩ := targetItems_oldToNew_spec sh huw hwsh (shapeList sh).length
        (le_refl _) (Or.inl rfl)
      have hidx_raw : oldToNew sh u w (shapeList sh).length < (buildRawFrontier v F' sh u w).length := by
        simpa [buildRawFrontier] using hni
      have heqv : (buildRawFrontier v F' sh u w)[oldToNew sh u w (shapeList sh).length]'hidx_raw = v := by
        simp only [buildRawFrontier, List.getElem_map]
        rw [hsnd, ← hlen', mapVertex_length]
      have hmem := List.getElem_mem hidx_raw
      rw [heqv] at hmem
      exact hxnot hmem
    let x' : {z : V // z ≠ v} := ⟨x, hxv⟩
    by_cases hxF' : x' ∈ F'
    · rcases List.mem_iff_getElem.mp hxF' with ⟨oldIdx, hold, hget_x⟩
      have hold_sh : oldIdx < (shapeList sh).length := hlen' ▸ hold
      have hrem_zero : remDef sh u w oldIdx = 0 := by
        by_contra hnz
        have hpos : 0 < remDef sh u w oldIdx := Nat.pos_of_ne_zero hnz
        obtain ⟨hni, hsnd, _⟩ := targetItems_oldToNew_spec sh huw hwsh oldIdx
          (le_of_lt hold_sh) (Or.inr hpos)
        have hidx_raw : oldToNew sh u w oldIdx < (buildRawFrontier v F' sh u w).length := by
          simpa [buildRawFrontier] using hni
        have heqx : (buildRawFrontier v F' sh u w)[oldToNew sh u w oldIdx]'hidx_raw = x := by
          simp only [buildRawFrontier, List.getElem_map, hsnd, mapVertex_lt v F' hold]
          exact congrArg Subtype.val hget_x
        apply hxnot
        rw [← heqx]
        exact List.getElem_mem hidx_raw
      have hsh_pos : 0 < (shapeList sh)[oldIdx]'hold_sh :=
        shapeList_pos sh _ (List.getElem_mem hold_sh)
      rw [remDef_eq_nat sh huw hold_sh] at hrem_zero
      have hdeg_x' := hdegF' oldIdx hold hold_sh
      have hx_adj : G.Adj v x := by
        by_cases hiu : oldIdx = u
        · subst oldIdx
          have hxu : x = u1 := by
            have := congrArg Subtype.val hget_x
            simpa [x', hFu] using this.symm
          subst x; exact h1
        · by_cases hiw : oldIdx = w
          · subst oldIdx
            have hxw : x = u2 := by
              have := congrArg Subtype.val hget_x
              simpa [x', hFw] using this.symm
            subst x; exact h2
          · simp [hiu, hiw] at hrem_zero
            omega
      have hadd := degree_induce_ne_add_one G hx_adj
      change (G.induce {z : V | z ≠ v}).degree x' + 1 = G.degree x at hadd
      rw [← hget_x] at hadd
      have hdeg_sh_one : (shapeList sh)[oldIdx]'hold_sh = 1 := by
        have huw' : u ≠ w := Nat.ne_of_lt huw
        by_cases h1u : oldIdx = u
        · have h1w : oldIdx ≠ w := h1u ▸ huw'
          rw [if_pos h1u, if_neg h1w] at hrem_zero
          omega
        · by_cases h1w : oldIdx = w
          · rw [if_neg h1u, if_pos h1w] at hrem_zero
            omega
          · rw [if_neg h1u, if_neg h1w] at hrem_zero
            omega
      omega
    · have hdegx' := hdeg4' x' hxF'
      have hnadj : ¬ G.Adj v x := by
        intro hadj
        rcases (honly x).mp hadj with hx_eq1 | hx_eq2
        · apply hxF'
          have : x' = F'[u]'(Nat.lt_trans huw hw) := Subtype.ext (hx_eq1.trans hFu.symm)
          rw [this]
          exact List.getElem_mem _
        · apply hxF'
          have : x' = F'[w]'hw := Subtype.ext (hx_eq2.trans hFw.symm)
          rw [this]
          exact List.getElem_mem _
      have hsame := degree_induce_ne_of_not_adj G hxv hnadj
      change (G.induce {z : V | z ≠ v}).degree x' = G.degree x at hsame
      omega
  · intro idx hidx1 hidx2
    have hidxt : idx < (targetItems sh u w).length := by
      simpa [buildRawFrontier] using hidx1
    have hraw_get : (buildRawFrontier v F' sh u w)[idx]'hidx1 =
        mapVertex v F' ((targetItems sh u w)[idx]'hidxt).2 := by
      simp [buildRawFrontier]
    have hfst_eq : ((targetItems sh u w)[idx]'hidxt).1 = (shapeList (targetShape sh u w))[idx]'hidx2 := by
      have hmap := congrArg (fun l : List Nat => l[idx]?) (targetItems_fst_eq sh huw hwsh)
      have h1' : idx < ((targetItems sh u w).map Prod.fst).length := by simpa using hidxt
      rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem hidx2] at hmap
      simp only [Option.some.injEq, List.getElem_map] at hmap
      exact hmap
    have hpr_mem := targetItems_mem_spec sh huw hwsh _ (List.getElem_mem hidxt)
    rw [hraw_get, ← hfst_eq]
    rcases hpr_mem with ⟨hsnd_k, hfst_2⟩ | ⟨hsnd_lt, hfst_rem, _⟩
    · rw [hfst_2, hsnd_k, ← hlen', mapVertex_length, hvdeg]
    · have hsnd_lt' : ((targetItems sh u w)[idx]'hidxt).2 < F'.length := hlen'.symm ▸ hsnd_lt
      rw [mapVertex_lt v F' hsnd_lt', hfst_rem, remDef_eq_nat sh huw hsnd_lt]
      have hdeg_old := hdegF' _ hsnd_lt' hsnd_lt
      have hsh_pos := shapeList_pos sh _ (List.getElem_mem hsnd_lt)
      by_cases hiu : ((targetItems sh u w)[idx]'hidxt).2 = u
      · have hnotw : ((targetItems sh u w)[idx]'hidxt).2 ≠ w := by omega
        have hx_eq : (F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt').1 = u1 := by
          have : F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt' = F'[u]'(Nat.lt_trans huw hw) := by congr 1
          rw [this, hFu]
        have hadj : G.Adj v (F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt').1 := hx_eq ▸ h1
        have hadd := degree_induce_ne_add_one G hadj
        change (G.induce {z : V | z ≠ v}).degree (F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt') + 1 =
          G.degree (F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt').1 at hadd
        rw [if_pos hiu, if_neg hnotw]
        omega
      · by_cases hiw : ((targetItems sh u w)[idx]'hidxt).2 = w
        · have hx_eq : (F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt').1 = u2 := by
            have : F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt' = F'[w]'hw := by congr 1
            rw [this, hFw]
          have hadj : G.Adj v (F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt').1 := hx_eq ▸ h2
          have hadd := degree_induce_ne_add_one G hadj
          change (G.induce {z : V | z ≠ v}).degree (F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt') + 1 =
            G.degree (F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt').1 at hadd
          rw [if_neg hiu, if_pos hiw]
          omega
        · have hnadj : ¬ G.Adj v (F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt').1 := by
            intro hadj
            rcases (honly _).mp hadj with heq1 | heq2
            · have heqf : F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt' = F'[u]'(Nat.lt_trans huw hw) :=
                Subtype.ext (heq1.trans hFu.symm)
              exact hiu (Fin.val_eq_of_eq ((List.nodup_iff_injective_getElem.mp hnodup')
                (a₁ := ⟨_, hsnd_lt'⟩) (a₂ := ⟨u, Nat.lt_trans huw hw⟩) heqf))
            · have heqf : F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt' = F'[w]'hw :=
                Subtype.ext (heq2.trans hFw.symm)
              exact hiw (Fin.val_eq_of_eq ((List.nodup_iff_injective_getElem.mp hnodup')
                (a₁ := ⟨_, hsnd_lt'⟩) (a₂ := ⟨w, hw⟩) heqf))
          have hsame := degree_induce_ne_of_not_adj G (F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt').2 hnadj
          change (G.induce {z : V | z ≠ v}).degree (F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt') =
            G.degree (F'[((targetItems sh u w)[idx]'hidxt).2]'hsnd_lt').1 at hsame
          rw [if_neg hiu, if_neg hiw]
          omega

lemma remDef_pos_of_lt_shape {sh : Shape} {u w z : Nat}
    (huw : u < w) (hz : z < (shapeList sh).length)
    (hlt : (if z = u then 1 else 0) + (if z = w then 1 else 0) < (shapeList sh)[z]'hz) :
    0 < remDef sh u w z := by
  rw [remDef_eq_nat sh huw hz]
  omega

lemma count_pstateFields (st : PState) (z : Nat) :
    (pstateFields st).count z =
      (if st.a = z then 1 else 0) + (if st.b = z then 1 else 0) +
      (if st.c = z then 1 else 0) + (if st.d = z then 1 else 0) +
      (if st.e = z then 1 else 0) + (if st.f = z then 1 else 0) := by
  unfold pstateFields
  simp [List.count_cons, beq_iff_eq]
  omega

lemma rawFrontier_map_surviving {V : Type} (v : V) (F' : List {x : V // x ≠ v})
    {sh : Shape} {u w z : Nat} (huw : u < w) (hw : w < (shapeList sh).length)
    (hlen' : F'.length = (shapeList sh).length) (hz : z < (shapeList sh).length)
    (hrem : 0 < remDef sh u w z) :
    ∃ (hnew : oldToNew sh u w z < (buildRawFrontier v F' sh u w).length),
      (buildRawFrontier v F' sh u w)[oldToNew sh u w z]'hnew = (F'[z]'(hlen'.symm ▸ hz)).1 := by
  obtain ⟨hni, hsnd, _⟩ := targetItems_oldToNew_spec sh huw hw z (le_of_lt hz) (Or.inr hrem)
  have hnew : oldToNew sh u w z < (buildRawFrontier v F' sh u w).length := by
    simpa [buildRawFrontier] using hni
  refine ⟨hnew, ?_⟩
  simp only [buildRawFrontier, List.getElem_map, hsnd, mapVertex_lt v F' (hlen'.symm ▸ hz)]

lemma rawFrontier_map_vnew {V : Type} (v : V) (F' : List {x : V // x ≠ v})
    {sh : Shape} {u w : Nat} (huw : u < w) (hw : w < (shapeList sh).length)
    (hlen' : F'.length = (shapeList sh).length) :
    ∃ (hnew : oldToNew sh u w (shapeList sh).length < (buildRawFrontier v F' sh u w).length),
      (buildRawFrontier v F' sh u w)[oldToNew sh u w (shapeList sh).length]'hnew = v := by
  obtain ⟨hni, hsnd, _⟩ := targetItems_oldToNew_spec sh huw hw (shapeList sh).length
    (le_refl _) (Or.inl rfl)
  have hnew : oldToNew sh u w (shapeList sh).length < (buildRawFrontier v F' sh u w).length := by
    simpa [buildRawFrontier] using hni
  refine ⟨hnew, ?_⟩
  simp only [buildRawFrontier, List.getElem_map]
  rw [hsnd, ← hlen', mapVertex_length]

lemma realizes_stepMove12_branch {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u1 u2 : V}
    (h1 : G.Adj v u1) (h2 : G.Adj v u2)
    (honly : ∀ z : V, G.Adj v z ↔ z = u1 ∨ z = u2)
    {sh : Shape} {F' : List {x : V // x ≠ v}}
    (hF' : IsFrontier (G.induce {x : V | x ≠ v}) F' sh)
    {u w x1 x2 : Nat} (huw : u < w) (hw : w < F'.length)
    (hx_pair : (x1 = u ∧ x2 = w) ∨ (x1 = w ∧ x2 = u))
    (hFu : (F'[u]'(Nat.lt_trans huw hw)).1 = u1) (hFw : (F'[w]'hw).1 = u2)
    {oa ob oc od oe of_ : Nat}
    (hoa : oa < (shapeList sh).length) (hob : ob < (shapeList sh).length)
    (hoc : oc < (shapeList sh).length) (hod : od < (shapeList sh).length)
    (hoe : oe < (shapeList sh).length) (hof : of_ < (shapeList sh).length)
    (hcnt_eq : ∀ (z : Nat) (hz : z < (shapeList sh).length),
      (if oa = z then 1 else 0) + (if ob = z then 1 else 0) +
      (if oc = z then 1 else 0) + (if od = z then 1 else 0) +
      (if oe = z then 1 else 0) + (if of_ = z then 1 else 0) = (shapeList sh)[z]'hz)
    (hR' : Realizes (G.induce {x : V | x ≠ v}) F' ⟨oa, ob, oc, od, oe, of_⟩)
    (hx1_in : x1 = oa ∨ x1 = ob)
    (hx2_in : x2 = oc ∨ x2 = od) :
    Realizes G (buildRawFrontier v F' sh u w)
      (normPState
        (oldToNew sh u w (if oa = x1 then ob else oa))
        (oldToNew sh u w (shapeList sh).length)
        (oldToNew sh u w (if oc = x2 then od else oc))
        (oldToNew sh u w (shapeList sh).length)
        (oldToNew sh u w oe) (oldToNew sh u w of_)) := by
  rcases hF' with ⟨hnodup', hlen', _, _⟩
  have hwsh : w < (shapeList sh).length := hlen' ▸ hw
  have hx1_lt : x1 < F'.length := by rcases hx_pair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hx2_lt : x2 < F'.length := by rcases hx_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hx12_ne : x1 ≠ x2 := by rcases hx_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  let g1 : V := (F'[x1]'hx1_lt).1
  let g2 : V := (F'[x2]'hx2_lt).1
  have hg12_ne : g1 ≠ g2 := by
    intro heq
    exact hx12_ne (Fin.val_eq_of_eq ((List.nodup_iff_injective_getElem.mp hnodup')
      (a₁ := ⟨x1, hx1_lt⟩) (a₂ := ⟨x2, hx2_lt⟩) (Subtype.ext heq)))
  have hg_set : ∀ z : V, (z = g1 ∨ z = g2) ↔ (z = u1 ∨ z = u2) := by
    intro z
    rcases hx_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [g1, g2, hFu, hFw]
    · simp [g1, g2, hFu, hFw, or_comm]
  have hg1_adj : G.Adj v g1 := (honly g1).mpr ((hg_set g1).mp (Or.inl rfl))
  have hg2_adj : G.Adj v g2 := (honly g2).mpr ((hg_set g2).mp (Or.inr rfl))
  have honly_g : ∀ z : V, G.Adj v z ↔ z = g1 ∨ z = g2 := fun z => (honly z).trans (hg_set z).symm

  rcases hR' with ⟨ha', hb', hc', hd', he', hf', c', side', hlin', hd0', hd1', hadj', hside'⟩
  obtain ⟨hsc', hsd', _, _⟩ := hside' hc' hd' he' hf'

  let otherOne := if oa = x1 then ob else oa
  let otherTwo := if oc = x2 then od else oc
  have ho1_lt : otherOne < (shapeList sh).length := by dsimp [otherOne]; split_ifs <;> assumption
  have ho2_lt : otherTwo < (shapeList sh).length := by dsimp [otherTwo]; split_ifs <;> assumption
  have hx12_uw : ∀ z : Nat, (if z = x1 then 1 else 0) + (if z = x2 then 1 else 0) =
      (if z = u then 1 else 0) + (if z = w then 1 else 0) := by
    intro z; rcases hx_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hswap1 : ∀ z : Nat, (if oa = z then 1 else 0) + (if ob = z then 1 else 0) =
      (if z = x1 then 1 else 0) + (if z = otherOne then 1 else 0) := by
    intro z; dsimp only [otherOne]; rcases hx1_in with rfl | rfl <;> split_ifs <;> omega
  have hswap2 : ∀ z : Nat, (if oc = z then 1 else 0) + (if od = z then 1 else 0) =
      (if z = x2 then 1 else 0) + (if z = otherTwo then 1 else 0) := by
    intro z; dsimp only [otherTwo]; rcases hx2_in with rfl | rfl <;> split_ifs <;> omega

  have hrem_pos : ∀ {z : Nat} (hz : z < (shapeList sh).length),
      1 ≤ (if z = otherOne then 1 else 0) + (if z = otherTwo then 1 else 0) +
        (if oe = z then 1 else 0) + (if of_ = z then 1 else 0) →
      0 < remDef sh u w z := by
    intro z hz hge1
    refine remDef_pos_of_lt_shape huw hz ?_
    have hc_z := hcnt_eq z hz
    have hs1 := hswap1 z
    have hs2 := hswap2 z
    have huw_z := hx12_uw z
    omega

  have hrem_o1 : 0 < remDef sh u w otherOne := hrem_pos ho1_lt (by split_ifs <;> omega)
  have hrem_o2 : 0 < remDef sh u w otherTwo := hrem_pos ho2_lt (by split_ifs <;> omega)
  have hrem_e : 0 < remDef sh u w oe := hrem_pos hoe (by split_ifs <;> omega)
  have hrem_f : 0 < remDef sh u w of_ := hrem_pos hof (by split_ifs <;> omega)

  obtain ⟨ho1_n, hmap_o1⟩ := rawFrontier_map_surviving v F' huw hwsh hlen' ho1_lt hrem_o1
  obtain ⟨ho2_n, hmap_o2⟩ := rawFrontier_map_surviving v F' huw hwsh hlen' ho2_lt hrem_o2
  obtain ⟨he_n, hmap_e⟩ := rawFrontier_map_surviving v F' huw hwsh hlen' hoe hrem_e
  obtain ⟨hf_n, hmap_f⟩ := rawFrontier_map_surviving v F' huw hwsh hlen' hof hrem_f
  obtain ⟨hvn_n, hmap_vn⟩ := rawFrontier_map_vnew v F' huw hwsh hlen'

  have hdeg_g1_le1 : (colorClassV (G.induce {z : V | z ≠ v}) c' 0).degree ⟨g1, hg1_adj.ne'⟩ ≤ 1 := by
    have hEq := hd0' ⟨g1, hg1_adj.ne'⟩
    rw [countAt_pair F' ha' hb'] at hEq
    dsimp only at hEq
    have hge1 : 1 ≤ (if F'[oa]'ha' = ⟨g1, hg1_adj.ne'⟩ then 1 else 0) +
        (if F'[ob]'hb' = ⟨g1, hg1_adj.ne'⟩ then 1 else 0) := by
      rcases hx1_in with hx1_eq | hx1_eq
      · have hs : F'[oa]'ha' = ⟨g1, hg1_adj.ne'⟩ :=
          Subtype.ext (congrArg Subtype.val (getElem_congr_val F' ha' hx1_lt hx1_eq.symm))
        rw [if_pos hs]; omega
      · have hs : F'[ob]'hb' = ⟨g1, hg1_adj.ne'⟩ :=
          Subtype.ext (congrArg Subtype.val (getElem_congr_val F' hb' hx1_lt hx1_eq.symm))
        rw [if_pos hs]; omega
    omega
  have hdeg_g2_le1 : (colorClassV (G.induce {z : V | z ≠ v}) c' 1).degree ⟨g2, hg2_adj.ne'⟩ ≤ 1 := by
    have hEq := hd1' ⟨g2, hg2_adj.ne'⟩
    rw [countAt_quad F' hc' hd' he' hf'] at hEq
    dsimp only at hEq
    have hge1 : 1 ≤ (if F'[oc]'hc' = ⟨g2, hg2_adj.ne'⟩ then 1 else 0) +
        (if F'[od]'hd' = ⟨g2, hg2_adj.ne'⟩ then 1 else 0) +
        (if F'[oe]'he' = ⟨g2, hg2_adj.ne'⟩ then 1 else 0) +
        (if F'[of_]'hf' = ⟨g2, hg2_adj.ne'⟩ then 1 else 0) := by
      rcases hx2_in with hx2_eq | hx2_eq
      · have hs : F'[oc]'hc' = ⟨g2, hg2_adj.ne'⟩ :=
          Subtype.ext (congrArg Subtype.val (getElem_congr_val F' hc' hx2_lt hx2_eq.symm))
        rw [if_pos hs]; omega
      · have hs : F'[od]'hd' = ⟨g2, hg2_adj.ne'⟩ :=
          Subtype.ext (congrArg Subtype.val (getElem_congr_val F' hd' hx2_lt hx2_eq.symm))
        rw [if_pos hs]; omega
    omega

  let col : V → Fin 2 := fun z => if z = g1 then 0 else 1
  have hdiff01 : (0 : Fin 2) ≠ 1 := by decide
  have hlin_ext : IsLinearColoringV G (extendColoring v c' col) :=
    isLinearColoringV_extend_deg2_diff G hg12_ne hg1_adj hg2_adj (fun z hz => (honly_g z).mp hz)
      c' hlin' 0 1 hdiff01 hdeg_g1_le1 hdeg_g2_le1
  let rawF := buildRawFrontier v F' sh u w
  let side : V → Bool := fun z => if hz : z = v then side' (F'[x2]'hx2_lt) else side' ⟨z, hz⟩
  have hside_x2 : side' (F'[x2]'hx2_lt) = false := by
    rcases hx2_in with rfl | rfl
    · exact hsc'
    · exact hsd'

  refine (realizes_normPState_iff G rawF ho1_n hvn_n ho2_n hvn_n he_n hf_n).mp ?_
  refine ⟨ho1_n, hvn_n, ho2_n, hvn_n, he_n, hf_n, extendColoring v c' col, side, hlin_ext, ?_, ?_, ?_, ?_⟩
  · intro x
    have hdeg_c0 := degree_colorClassV_extend G hg12_ne honly_g c' col 0
    rw [countAt_pair rawF ho1_n hvn_n x]
    by_cases hxv : x = v
    · subst x
      have hc0 := hdeg_c0.1
      have hne_o1 : rawF[oldToNew sh u w otherOne]'ho1_n ≠ v := by
        rw [hmap_o1]; exact (F'[otherOne]'(hlen'.symm ▸ ho1_lt)).2
      rw [hc0, hmap_vn, if_neg hne_o1, if_pos rfl]
      have hcol_g1 : col g1 = 0 := if_pos rfl
      have hcol_g2 : col g2 ≠ 0 := by simp [col, hg12_ne.symm]
      simp [hcol_g1, hcol_g2]
    · have hc0x := hdeg_c0.2 x hxv
      have hEq0 := hd0' ⟨x, hxv⟩
      rw [countAt_pair F' ha' hb'] at hEq0
      have ho1_eq : (if rawF[oldToNew sh u w otherOne]'ho1_n = x then 1 else 0) =
          (if F'[otherOne]'(hlen'.symm ▸ ho1_lt) = ⟨x, hxv⟩ then 1 else 0) := by
        rw [hmap_o1]
        by_cases h_ : (F'[otherOne]'(hlen'.symm ▸ ho1_lt)).1 = x
        · have hs : F'[otherOne]'(hlen'.symm ▸ ho1_lt) = ⟨x, hxv⟩ := Subtype.ext h_
          rw [if_pos h_, if_pos hs]
        · have hs : F'[otherOne]'(hlen'.symm ▸ ho1_lt) ≠ ⟨x, hxv⟩ := fun heq => h_ (congrArg Subtype.val heq)
          rw [if_neg h_, if_neg hs]
      have hvn_eq : (if rawF[oldToNew sh u w (shapeList sh).length]'hvn_n = x then 1 else 0) = 0 := by
        rw [hmap_vn]; exact if_neg (Ne.symm hxv)
      have hg1_eq : (if (x = g1 ∨ x = g2) ∧ col x = 0 then 1 else 0) =
          (if F'[x1]'hx1_lt = ⟨x, hxv⟩ then 1 else 0) := by
        by_cases hxg1 : x = g1
        · subst x
          have hcg : col g1 = 0 := if_pos rfl
          have hs : F'[x1]'hx1_lt = ⟨g1, hxv⟩ := Subtype.ext rfl
          rw [if_pos ⟨Or.inl rfl, hcg⟩, if_pos hs]
        · have hcg : col x ≠ 0 := by simp [col, hxg1]
          have hs : F'[x1]'hx1_lt ≠ ⟨x, hxv⟩ := fun heq => hxg1 (congrArg Subtype.val heq).symm
          rw [if_neg (fun h => hcg h.2), if_neg hs]
      have hfa_eq : (if F'[oa]'ha' = ⟨x, hxv⟩ then 1 else 0) + (if F'[ob]'hb' = ⟨x, hxv⟩ then 1 else 0) =
          (if F'[x1]'hx1_lt = ⟨x, hxv⟩ then 1 else 0) +
          (if F'[otherOne]'(hlen'.symm ▸ ho1_lt) = ⟨x, hxv⟩ then 1 else 0) := by
        rcases hx1_in with hx1_eq | hx1_eq
        · have ho_val : otherOne = ob := by simp [otherOne, hx1_eq]
          rw [getElem_congr_val F' ha' hx1_lt hx1_eq.symm,
            getElem_congr_val F' hb' (hlen'.symm ▸ ho1_lt) ho_val.symm]
        · by_cases heqab : oa = x1
          · have ho_val : otherOne = ob := by simp [otherOne, heqab]
            rw [getElem_congr_val F' ha' hx1_lt heqab,
              getElem_congr_val F' hb' (hlen'.symm ▸ ho1_lt) ho_val.symm]
          · have ho_val : otherOne = oa := by simp [otherOne, heqab]
            rw [getElem_congr_val F' ha' (hlen'.symm ▸ ho1_lt) ho_val.symm,
              getElem_congr_val F' hb' hx1_lt hx1_eq.symm]
            omega
      rw [hfa_eq] at hEq0
      rw [hc0x, ho1_eq, hvn_eq, hg1_eq]
      omega
  · intro x
    have hdeg_c1 := degree_colorClassV_extend G hg12_ne honly_g c' col 1
    rw [countAt_quad rawF ho2_n hvn_n he_n hf_n x]
    by_cases hxv : x = v
    · subst x
      have hc1 := hdeg_c1.1
      have hne_o2 : rawF[oldToNew sh u w otherTwo]'ho2_n ≠ v := by
        rw [hmap_o2]; exact (F'[otherTwo]'(hlen'.symm ▸ ho2_lt)).2
      have hne_e : rawF[oldToNew sh u w oe]'he_n ≠ v := by
        rw [hmap_e]; exact (F'[oe]'he').2
      have hne_f : rawF[oldToNew sh u w of_]'hf_n ≠ v := by
        rw [hmap_f]; exact (F'[of_]'hf').2
      rw [hc1, hmap_vn, if_neg hne_o2, if_pos rfl, if_neg hne_e, if_neg hne_f]
      have hcol_g1 : col g1 ≠ 1 := by simp [col]
      have hcol_g2 : col g2 = 1 := if_neg hg12_ne.symm
      simp [hcol_g1, hcol_g2]
    · have hc1x := hdeg_c1.2 x hxv
      have hEq1 := hd1' ⟨x, hxv⟩
      rw [countAt_quad F' hc' hd' he' hf'] at hEq1
      have map_eq : ∀ {idx : Nat} (hidx : idx < F'.length) (hr : oldToNew sh u w idx < rawF.length),
          rawF[oldToNew sh u w idx]'hr = (F'[idx]'hidx).1 →
          (if rawF[oldToNew sh u w idx]'hr = x then 1 else 0) = (if F'[idx]'hidx = ⟨x, hxv⟩ then 1 else 0) := by
        intro idx hidx hr heqv
        rw [heqv]
        by_cases h_ : (F'[idx]'hidx).1 = x
        · have hs : F'[idx]'hidx = ⟨x, hxv⟩ := Subtype.ext h_
          rw [if_pos h_, if_pos hs]
        · have hs : F'[idx]'hidx ≠ ⟨x, hxv⟩ := fun heq => h_ (congrArg Subtype.val heq)
          rw [if_neg h_, if_neg hs]
      have ho2_eq := map_eq (hlen'.symm ▸ ho2_lt) ho2_n hmap_o2
      have he_eq := map_eq he' he_n hmap_e
      have hf_eq := map_eq hf' hf_n hmap_f
      have hvn_eq : (if rawF[oldToNew sh u w (shapeList sh).length]'hvn_n = x then 1 else 0) = 0 := by
        rw [hmap_vn]; exact if_neg (Ne.symm hxv)
      have hg2_eq : (if (x = g1 ∨ x = g2) ∧ col x = 1 then 1 else 0) =
          (if F'[x2]'hx2_lt = ⟨x, hxv⟩ then 1 else 0) := by
        by_cases hxg2 : x = g2
        · subst x
          have hcg : col g2 = 1 := if_neg hg12_ne.symm
          have hs : F'[x2]'hx2_lt = ⟨g2, hxv⟩ := Subtype.ext rfl
          rw [if_pos ⟨Or.inr rfl, hcg⟩, if_pos hs]
        · have hs : F'[x2]'hx2_lt ≠ ⟨x, hxv⟩ := fun heq => hxg2 (congrArg Subtype.val heq).symm
          have hnf : ¬ ((x = g1 ∨ x = g2) ∧ col x = 1) := by
            rintro ⟨rfl | rfl, hc⟩
            · simp [col] at hc
            · exact hxg2 rfl
          rw [if_neg hnf, if_neg hs]
      have hfcd_eq : (if F'[oc]'hc' = ⟨x, hxv⟩ then 1 else 0) + (if F'[od]'hd' = ⟨x, hxv⟩ then 1 else 0) =
          (if F'[x2]'hx2_lt = ⟨x, hxv⟩ then 1 else 0) +
          (if F'[otherTwo]'(hlen'.symm ▸ ho2_lt) = ⟨x, hxv⟩ then 1 else 0) := by
        rcases hx2_in with hx2_eq | hx2_eq
        · have ho_val : otherTwo = od := by simp [otherTwo, hx2_eq]
          rw [getElem_congr_val F' hc' hx2_lt hx2_eq.symm,
            getElem_congr_val F' hd' (hlen'.symm ▸ ho2_lt) ho_val.symm]
        · by_cases heqcd : oc = x2
          · have ho_val : otherTwo = od := by simp [otherTwo, heqcd]
            rw [getElem_congr_val F' hc' hx2_lt heqcd,
              getElem_congr_val F' hd' (hlen'.symm ▸ ho2_lt) ho_val.symm]
          · have ho_val : otherTwo = oc := by simp [otherTwo, heqcd]
            rw [getElem_congr_val F' hc' (hlen'.symm ▸ ho2_lt) ho_val.symm,
              getElem_congr_val F' hd' hx2_lt hx2_eq.symm]
            omega
      rw [hfcd_eq] at hEq1
      rw [hc1x, ho2_eq, hvn_eq, he_eq, hf_eq, hg2_eq]
      omega
  · intro x y hxy
    rw [colorClassV_adj] at hxy
    rcases hxy with ⟨hadjG, hc1⟩
    by_cases hxv : x = v
    · subst x
      have hyv : y ≠ v := hadjG.ne'
      rw [extendColoring_self_left] at hc1
      have hyg : y = g2 := by
        rcases (honly_g y).mp hadjG with rfl | rfl
        · simp [col] at hc1
        · rfl
      have hy_sub : (⟨y, hyv⟩ : {z : V // z ≠ v}) = F'[x2]'hx2_lt := Subtype.ext hyg
      simp [side, hyv, hy_sub]
    · by_cases hyv : y = v
      · subst y
        rw [extendColoring_self_right] at hc1
        have hxg : x = g2 := by
          rcases (honly_g x).mp hadjG.symm with rfl | rfl
          · simp [col] at hc1
          · rfl
        have hx_sub : (⟨x, hxv⟩ : {z : V // z ≠ v}) = F'[x2]'hx2_lt := Subtype.ext hxg
        simp [side, hxv, hx_sub]
      · simp only [side, dif_neg hxv, dif_neg hyv]
        refine hadj' ⟨x, hxv⟩ ⟨y, hyv⟩ ?_
        rw [colorClassV_adj, induce_adj]
        rw [extendColoring_ne v x y c' col hxv hyv] at hc1
        exact ⟨hadjG, hc1⟩
  · intro _ _ _ _
    have hside_ne : ∀ {idx : Nat} (hi : idx < F'.length) (hr : oldToNew sh u w idx < rawF.length),
        rawF[oldToNew sh u w idx]'hr = (F'[idx]'hi).1 →
        side (rawF[oldToNew sh u w idx]'hr) = side' (F'[idx]'hi) := by
      intro idx hi hr heqv
      rw [heqv]
      simp only [side, dif_neg (F'[idx]'hi).2]
      congr 1
    have s_o2 : side (rawF[oldToNew sh u w otherTwo]'ho2_n) = false := by
      rw [hside_ne (hlen'.symm ▸ ho2_lt) ho2_n hmap_o2]
      dsimp only [otherTwo]
      split_ifs
      · exact hsd'
      · exact hsc'
    have s_vn : side (rawF[oldToNew sh u w (shapeList sh).length]'hvn_n) = false := by
      rw [hmap_vn]
      simp only [side, dif_pos rfl, hside_x2]
    have s_e : side (rawF[oldToNew sh u w oe]'he_n) = true := by
      rw [hside_ne he' he_n hmap_e]
      exact (hside' hc' hd' he' hf').2.2.1
    have s_f : side (rawF[oldToNew sh u w of_]'hf_n) = true := by
      rw [hside_ne hf' hf_n hmap_f]
      exact (hside' hc' hd' he' hf').2.2.2
    exact ⟨s_o2, s_vn, s_e, s_f⟩

lemma realizes_stepMove12_sound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u1 u2 : V}
    (h1 : G.Adj v u1) (h2 : G.Adj v u2)
    (honly : ∀ z : V, G.Adj v z ↔ z = u1 ∨ z = u2)
    {sh : Shape} {F' : List {x : V // x ≠ v}}
    (hF' : IsFrontier (G.induce {x : V | x ≠ v}) F' sh)
    {u w x1 x2 : Nat} (huw : u < w) (hw : w < F'.length)
    (hx_pair : (x1 = u ∧ x2 = w) ∨ (x1 = w ∧ x2 = u))
    (hFu : (F'[u]'(Nat.lt_trans huw hw)).1 = u1) (hFw : (F'[w]'hw).1 = u2)
    {st st' : PState} (hst : checkPStateValid (shapeList sh) st = true)
    (hR' : Realizes (G.induce {x : V | x ≠ v}) F' st)
    (hmem : st' ∈ stepMove12 sh u w x1 x2 st) :
    Realizes G (buildRawFrontier v F' sh u w) st' := by
  rcases checkPStateValid_spec hst with ⟨hab, hbk, hcd, hdk, hef, hfk, _, _, _, _, hcnt⟩
  have ha_sh : st.a < (shapeList sh).length := by omega
  have hc_sh : st.c < (shapeList sh).length := by omega
  have he_sh : st.e < (shapeList sh).length := by omega
  unfold stepMove12 at hmem
  dsimp only at hmem
  by_cases hx1_in : (x1 == st.a || x1 == st.b) = true
  · rw [if_pos hx1_in] at hmem
    have hx1_eq : x1 = st.a ∨ x1 = st.b := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hx1_in
      rcases hx1_in with h | h <;> [exact Or.inl h; exact Or.inr h]
    simp only [List.mem_append] at hmem
    rcases hmem with hb0 | hb1
    · by_cases hx2_cd : (x2 == st.c || x2 == st.d) = true
      · rw [if_pos hx2_cd] at hb0
        simp only [List.mem_singleton] at hb0
        subst hb0
        have hx2_eq : x2 = st.c ∨ x2 = st.d := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hx2_cd
          rcases hx2_cd with h | h <;> [exact Or.inl h; exact Or.inr h]
        have hcnt' : ∀ (z : Nat) (hz : z < (shapeList sh).length),
            (if st.a = z then 1 else 0) + (if st.b = z then 1 else 0) +
            (if st.c = z then 1 else 0) + (if st.d = z then 1 else 0) +
            (if st.e = z then 1 else 0) + (if st.f = z then 1 else 0) = (shapeList sh)[z]'hz := by
          intro z hz; rw [← count_pstateFields st z, hcnt z hz]
        have h_ite1 : (if st.a == x1 then st.b else st.a) = (if st.a = x1 then st.b else st.a) := by
          by_cases h : st.a = x1 <;> simp [h]
        have h_ite2 : (if st.c == x2 then st.d else st.c) = (if st.c = x2 then st.d else st.c) := by
          by_cases h : st.c = x2 <;> simp [h]
        rw [h_ite1, h_ite2]
        exact realizes_stepMove12_branch G h1 h2 honly hF' huw hw hx_pair hFu hFw
          ha_sh hbk hc_sh hdk he_sh hfk hcnt' hR' hx1_eq hx2_eq
      · rw [if_neg hx2_cd] at hb0
        simp at hb0
    · by_cases hx2_ef : (x2 == st.e || x2 == st.f) = true
      · rw [if_pos hx2_ef] at hb1
        simp only [List.mem_singleton] at hb1
        subst hb1
        have hx2_eq : x2 = st.e ∨ x2 = st.f := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hx2_ef
          rcases hx2_ef with h | h <;> [exact Or.inl h; exact Or.inr h]
        have hR'_sw := realizes_swap_cdef (G.induce {x : V | x ≠ v}) F' hR'
        have hcnt' : ∀ (z : Nat) (hz : z < (shapeList sh).length),
            (if st.a = z then 1 else 0) + (if st.b = z then 1 else 0) +
            (if st.e = z then 1 else 0) + (if st.f = z then 1 else 0) +
            (if st.c = z then 1 else 0) + (if st.d = z then 1 else 0) = (shapeList sh)[z]'hz := by
          intro z hz
          have hzcnt := hcnt z hz
          rw [count_pstateFields st z] at hzcnt
          omega
        have h_ite1 : (if st.a == x1 then st.b else st.a) = (if st.a = x1 then st.b else st.a) := by
          by_cases h : st.a = x1 <;> simp [h]
        have h_ite2 : (if st.e == x2 then st.f else st.e) = (if st.e = x2 then st.f else st.e) := by
          by_cases h : st.e = x2 <;> simp [h]
        rw [h_ite1, h_ite2]
        exact realizes_stepMove12_branch G h1 h2 honly hF' huw hw hx_pair hFu hFw
          ha_sh hbk he_sh hfk hc_sh hdk hcnt' hR'_sw hx1_eq hx2_eq
      · rw [if_neg hx2_ef] at hb1
        simp at hb1
  · rw [if_neg hx1_in] at hmem
    simp at hmem

def swapFin2 (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

lemma colorClassV_swap0 {V : Type} (G : SimpleGraph V) (c : Sym2 V → Fin 2) :
    colorClassV G (fun e => swapFin2 (c e)) 0 = colorClassV G c 1 := by
  ext x y
  simp only [colorClassV_adj, swapFin2]
  constructor <;> rintro ⟨h, hc⟩ <;> refine ⟨h, ?_⟩
  · by_cases h0 : c s(x, y) = 0 <;> simp [h0] at hc <;> omega
  · simp [hc]

lemma colorClassV_swap1 {V : Type} (G : SimpleGraph V) (c : Sym2 V → Fin 2) :
    colorClassV G (fun e => swapFin2 (c e)) 1 = colorClassV G c 0 := by
  ext x y
  simp only [colorClassV_adj, swapFin2]
  constructor <;> rintro ⟨h, hc⟩ <;> refine ⟨h, ?_⟩
  · by_cases h0 : c s(x, y) = 0 <;> simp [h0] at hc ⊢
  · simp [hc]

lemma degree_colorClassV_swap0 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 2)
    [DecidableRel (colorClassV G (fun e => swapFin2 (c e)) 0).Adj]
    [DecidableRel (colorClassV G c 1).Adj] (x : V) :
    (colorClassV G (fun e => swapFin2 (c e)) 0).degree x = (colorClassV G c 1).degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset, colorClassV_adj] at hw
    rw [mem_neighborFinset, colorClassV_adj]
    refine ⟨hw.1, ?_⟩
    by_cases h0 : c s(x, w) = 0
    · simp [swapFin2, h0] at hw
    · have := hw.2; omega
  · intro a _ b _ hab; exact hab
  · intro w hw
    rw [mem_neighborFinset, colorClassV_adj] at hw
    refine ⟨w, ?_, rfl⟩
    rw [mem_neighborFinset, colorClassV_adj]
    exact ⟨hw.1, by simp [swapFin2, hw.2]⟩

lemma degree_colorClassV_swap1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 2)
    [DecidableRel (colorClassV G (fun e => swapFin2 (c e)) 1).Adj]
    [DecidableRel (colorClassV G c 0).Adj] (x : V) :
    (colorClassV G (fun e => swapFin2 (c e)) 1).degree x = (colorClassV G c 0).degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset, colorClassV_adj] at hw
    rw [mem_neighborFinset, colorClassV_adj]
    refine ⟨hw.1, ?_⟩
    by_cases h0 : c s(x, w) = 0
    · exact h0
    · simp [swapFin2, h0] at hw
  · intro a _ b _ hab; exact hab
  · intro w hw
    rw [mem_neighborFinset, colorClassV_adj] at hw
    refine ⟨w, ?_, rfl⟩
    rw [mem_neighborFinset, colorClassV_adj]
    exact ⟨hw.1, by simp [swapFin2, hw.2]⟩

lemma realizes_stepMove3_branch {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u1 u2 : V}
    (hne : u1 ≠ u2) (h1 : G.Adj v u1) (h2 : G.Adj v u2)
    (honly : ∀ z : V, G.Adj v z ↔ z = u1 ∨ z = u2)
    {sh : Shape} {F' : List {x : V // x ≠ v}}
    (hF' : IsFrontier (G.induce {x : V | x ≠ v}) F' sh)
    {u w : Nat} (huw : u < w) (hw : w < F'.length)
    (hFu : (F'[u]'(Nat.lt_trans huw hw)).1 = u1) (hFw : (F'[w]'hw).1 = u2)
    {oa ob oc od oe of_ : Nat}
    (hoa : oa < (shapeList sh).length) (hob : ob < (shapeList sh).length)
    (hoc : oc < (shapeList sh).length) (hod : od < (shapeList sh).length)
    (hoe : oe < (shapeList sh).length) (hof : of_ < (shapeList sh).length)
    (hcnt_eq : ∀ (z : Nat) (hz : z < (shapeList sh).length),
      (if oa = z then 1 else 0) + (if ob = z then 1 else 0) +
      (if oc = z then 1 else 0) + (if od = z then 1 else 0) +
      (if oe = z then 1 else 0) + (if of_ = z then 1 else 0) = (shapeList sh)[z]'hz)
    (hR' : Realizes (G.induce {x : V | x ≠ v}) F' ⟨oa, ob, oc, od, oe, of_⟩)
    (hu_in : u = oc ∨ u = od) (hw_in : w = oe ∨ w = of_) :
    Realizes G (buildRawFrontier v F' sh u w)
      (normPState
        (oldToNew sh u w (if oc = u then od else oc))
        (oldToNew sh u w (if oe = w then of_ else oe))
        (oldToNew sh u w oa) (oldToNew sh u w ob)
        (oldToNew sh u w (shapeList sh).length)
        (oldToNew sh u w (shapeList sh).length)) := by
  rcases hF' with ⟨_, hlen', _, _⟩
  have hwsh : w < (shapeList sh).length := hlen' ▸ hw
  have hu_lt : u < F'.length := Nat.lt_trans huw hw
  rcases hR' with ⟨ha', hb', hc', hd', he', hf', c', side', hlin', hd0', hd1', hadj', hside'⟩
  obtain ⟨hsc', hsd', hse', hsf'⟩ := hside' hc' hd' he' hf'

  let pOther := if oc = u then od else oc
  let qOther := if oe = w then of_ else oe
  have hp_lt : pOther < (shapeList sh).length := by dsimp [pOther]; split_ifs <;> assumption
  have hq_lt : qOther < (shapeList sh).length := by dsimp [qOther]; split_ifs <;> assumption

  have hswap1 : ∀ z : Nat, (if oc = z then 1 else 0) + (if od = z then 1 else 0) =
      (if z = u then 1 else 0) + (if z = pOther then 1 else 0) := by
    intro z; dsimp only [pOther]; rcases hu_in with rfl | rfl <;> split_ifs <;> omega
  have hswap2 : ∀ z : Nat, (if oe = z then 1 else 0) + (if of_ = z then 1 else 0) =
      (if z = w then 1 else 0) + (if z = qOther then 1 else 0) := by
    intro z; dsimp only [qOther]; rcases hw_in with rfl | rfl <;> split_ifs <;> omega

  have hrem_pos : ∀ {z : Nat} (hz : z < (shapeList sh).length),
      1 ≤ (if z = pOther then 1 else 0) + (if z = qOther then 1 else 0) +
        (if oa = z then 1 else 0) + (if ob = z then 1 else 0) →
      0 < remDef sh u w z := by
    intro z hz hge1
    refine remDef_pos_of_lt_shape huw hz ?_
    have hc_z := hcnt_eq z hz
    have hs1 := hswap1 z
    have hs2 := hswap2 z
    omega

  have hrem_p : 0 < remDef sh u w pOther := hrem_pos hp_lt (by split_ifs <;> omega)
  have hrem_q : 0 < remDef sh u w qOther := hrem_pos hq_lt (by split_ifs <;> omega)
  have hrem_a : 0 < remDef sh u w oa := hrem_pos hoa (by split_ifs <;> omega)
  have hrem_b : 0 < remDef sh u w ob := hrem_pos hob (by split_ifs <;> omega)

  obtain ⟨hp_n, hmap_p⟩ := rawFrontier_map_surviving v F' huw hwsh hlen' hp_lt hrem_p
  obtain ⟨hq_n, hmap_q⟩ := rawFrontier_map_surviving v F' huw hwsh hlen' hq_lt hrem_q
  obtain ⟨ha_n, hmap_a⟩ := rawFrontier_map_surviving v F' huw hwsh hlen' hoa hrem_a
  obtain ⟨hb_n, hmap_b⟩ := rawFrontier_map_surviving v F' huw hwsh hlen' hob hrem_b
  obtain ⟨hvn_n, hmap_vn⟩ := rawFrontier_map_vnew v F' huw hwsh hlen'

  have hdeg_u1_le1 : (colorClassV (G.induce {z : V | z ≠ v}) c' 1).degree ⟨u1, h1.ne'⟩ ≤ 1 := by
    have hEq := hd1' ⟨u1, h1.ne'⟩
    rw [countAt_quad F' hc' hd' he' hf'] at hEq
    dsimp only at hEq
    have hge1 : 1 ≤ (if F'[oc]'hc' = ⟨u1, h1.ne'⟩ then 1 else 0) +
        (if F'[od]'hd' = ⟨u1, h1.ne'⟩ then 1 else 0) +
        (if F'[oe]'he' = ⟨u1, h1.ne'⟩ then 1 else 0) +
        (if F'[of_]'hf' = ⟨u1, h1.ne'⟩ then 1 else 0) := by
      rcases hu_in with hu_eq | hu_eq
      · have hs : F'[oc]'hc' = ⟨u1, h1.ne'⟩ :=
          Subtype.ext ((congrArg Subtype.val (getElem_congr_val F' hc' hu_lt hu_eq.symm)).trans hFu)
        rw [if_pos hs]; omega
      · have hs : F'[od]'hd' = ⟨u1, h1.ne'⟩ :=
          Subtype.ext ((congrArg Subtype.val (getElem_congr_val F' hd' hu_lt hu_eq.symm)).trans hFu)
        rw [if_pos hs]; omega
    omega
  have hdeg_u2_le1 : (colorClassV (G.induce {z : V | z ≠ v}) c' 1).degree ⟨u2, h2.ne'⟩ ≤ 1 := by
    have hEq := hd1' ⟨u2, h2.ne'⟩
    rw [countAt_quad F' hc' hd' he' hf'] at hEq
    dsimp only at hEq
    have hge1 : 1 ≤ (if F'[oc]'hc' = ⟨u2, h2.ne'⟩ then 1 else 0) +
        (if F'[od]'hd' = ⟨u2, h2.ne'⟩ then 1 else 0) +
        (if F'[oe]'he' = ⟨u2, h2.ne'⟩ then 1 else 0) +
        (if F'[of_]'hf' = ⟨u2, h2.ne'⟩ then 1 else 0) := by
      rcases hw_in with hw_eq | hw_eq
      · have hs : F'[oe]'he' = ⟨u2, h2.ne'⟩ :=
          Subtype.ext ((congrArg Subtype.val (getElem_congr_val F' he' hw hw_eq.symm)).trans hFw)
        rw [if_pos hs]; omega
      · have hs : F'[of_]'hf' = ⟨u2, h2.ne'⟩ :=
          Subtype.ext ((congrArg Subtype.val (getElem_congr_val F' hf' hw hw_eq.symm)).trans hFw)
        rw [if_pos hs]; omega
    omega
  have hnreach : ¬ (colorClassV (G.induce {z : V | z ≠ v}) c' 1).Reachable
      ⟨u1, h1.ne'⟩ ⟨u2, h2.ne'⟩ := by
    intro hreach
    have hs := side_eq_of_reachable hadj' hreach
    have hu_sub : (⟨u1, h1.ne'⟩ : {z : V // z ≠ v}) = F'[u]'hu_lt := Subtype.ext hFu.symm
    have hw_sub : (⟨u2, h2.ne'⟩ : {z : V // z ≠ v}) = F'[w]'hw := Subtype.ext hFw.symm
    rw [hu_sub, hw_sub] at hs
    have hsf_u : side' (F'[u]'hu_lt) = false := by
      rcases hu_in with rfl | rfl <;> assumption
    have hst_w : side' (F'[w]'hw) = true := by
      rcases hw_in with rfl | rfl <;> assumption
    rw [hsf_u, hst_w] at hs
    cases hs

  let col : V → Fin 2 := fun _ => 1
  let cExt := extendColoring v c' col
  have hlin_ext : IsLinearColoringV G cExt :=
    isLinearColoringV_extend_deg2_same G hne h1 h2 (fun z hz => (honly z).mp hz)
      c' hlin' 1 hdeg_u1_le1 hdeg_u2_le1 hnreach
  let cSwap : Sym2 V → Fin 2 := fun e => swapFin2 (cExt e)
  have hlin_swap : IsLinearColoringV G cSwap := by
    intro i
    rcases i with ⟨val, hlt⟩
    match val with
    | 0 =>
      have h0 : (⟨0, hlt⟩ : Fin 2) = 0 := rfl
      rw [h0]; dsimp only [cSwap]; rw [colorClassV_swap0]; exact hlin_ext 1
    | 1 =>
      have h1' : (⟨1, hlt⟩ : Fin 2) = 1 := rfl
      rw [h1']; dsimp only [cSwap]; rw [colorClassV_swap1]; exact hlin_ext 0
    | _ + 2 => omega

  let rawF := buildRawFrontier v F' sh u w
  let side : V → Bool := fun z => decide (z = v)
  refine (realizes_normPState_iff G rawF hp_n hq_n ha_n hb_n hvn_n hvn_n).mp ?_
  refine ⟨hp_n, hq_n, ha_n, hb_n, hvn_n, hvn_n, cSwap, side, hlin_swap, ?_, ?_, ?_, ?_⟩
  · intro x
    have hc0_eq : (colorClassV G cSwap 0).degree x = (colorClassV G cExt 1).degree x :=
      degree_colorClassV_swap0 G cExt x
    have hdeg_ext := degree_colorClassV_extend G hne honly c' col 1
    rw [hc0_eq, countAt_pair rawF hp_n hq_n x]
    by_cases hxv : x = v
    · subst x
      have hc1 := hdeg_ext.1
      have hne_p : rawF[oldToNew sh u w pOther]'hp_n ≠ v := by
        rw [hmap_p]; exact (F'[pOther]'(hlen'.symm ▸ hp_lt)).2
      have hne_q : rawF[oldToNew sh u w qOther]'hq_n ≠ v := by
        rw [hmap_q]; exact (F'[qOther]'(hlen'.symm ▸ hq_lt)).2
      rw [hc1, if_neg hne_p, if_neg hne_q]
      simp [col]
    · have hc1x := hdeg_ext.2 x hxv
      have hEq1 := hd1' ⟨x, hxv⟩
      rw [countAt_quad F' hc' hd' he' hf'] at hEq1
      have map_eq : ∀ {idx : Nat} (hidx : idx < F'.length) (hr : oldToNew sh u w idx < rawF.length),
          rawF[oldToNew sh u w idx]'hr = (F'[idx]'hidx).1 →
          (if rawF[oldToNew sh u w idx]'hr = x then 1 else 0) = (if F'[idx]'hidx = ⟨x, hxv⟩ then 1 else 0) := by
        intro idx hidx hr heqv
        rw [heqv]
        by_cases h_ : (F'[idx]'hidx).1 = x
        · have hs : F'[idx]'hidx = ⟨x, hxv⟩ := Subtype.ext h_
          rw [if_pos h_, if_pos hs]
        · have hs : F'[idx]'hidx ≠ ⟨x, hxv⟩ := fun heq => h_ (congrArg Subtype.val heq)
          rw [if_neg h_, if_neg hs]
      have hp_eq := map_eq (hlen'.symm ▸ hp_lt) hp_n hmap_p
      have hq_eq := map_eq (hlen'.symm ▸ hq_lt) hq_n hmap_q
      have huw_eq : (if (x = u1 ∨ x = u2) ∧ col x = 1 then 1 else 0) =
          (if F'[u]'hu_lt = ⟨x, hxv⟩ then 1 else 0) + (if F'[w]'hw = ⟨x, hxv⟩ then 1 else 0) := by
        by_cases hx1 : x = u1 <;> by_cases hx2 : x = u2
        · exact False.elim (hne (hx1.symm.trans hx2))
        · have hsub1 : F'[u]'hu_lt = ⟨x, hxv⟩ := Subtype.ext (hFu.trans hx1.symm)
          have hsub2 : F'[w]'hw ≠ ⟨x, hxv⟩ := fun heq => hx2 ((congrArg Subtype.val heq).symm.trans hFw)
          rw [if_pos ⟨Or.inl hx1, rfl⟩, if_pos hsub1, if_neg hsub2]
        · have hsub1 : F'[u]'hu_lt ≠ ⟨x, hxv⟩ := fun heq => hx1 ((congrArg Subtype.val heq).symm.trans hFu)
          have hsub2 : F'[w]'hw = ⟨x, hxv⟩ := Subtype.ext (hFw.trans hx2.symm)
          rw [if_pos ⟨Or.inr hx2, rfl⟩, if_neg hsub1, if_pos hsub2]
        · have hsub1 : F'[u]'hu_lt ≠ ⟨x, hxv⟩ := fun heq => hx1 ((congrArg Subtype.val heq).symm.trans hFu)
          have hsub2 : F'[w]'hw ≠ ⟨x, hxv⟩ := fun heq => hx2 ((congrArg Subtype.val heq).symm.trans hFw)
          rw [if_neg (by rintro ⟨rfl | rfl, _⟩ <;> [exact hx1 rfl; exact hx2 rfl]),
            if_neg hsub1, if_neg hsub2]
      have hfq_eq : (if F'[oc]'hc' = ⟨x, hxv⟩ then 1 else 0) + (if F'[od]'hd' = ⟨x, hxv⟩ then 1 else 0) +
          (if F'[oe]'he' = ⟨x, hxv⟩ then 1 else 0) + (if F'[of_]'hf' = ⟨x, hxv⟩ then 1 else 0) =
          (if F'[u]'hu_lt = ⟨x, hxv⟩ then 1 else 0) + (if F'[w]'hw = ⟨x, hxv⟩ then 1 else 0) +
          (if F'[pOther]'(hlen'.symm ▸ hp_lt) = ⟨x, hxv⟩ then 1 else 0) +
          (if F'[qOther]'(hlen'.symm ▸ hq_lt) = ⟨x, hxv⟩ then 1 else 0) := by
        have hpart1 : (if F'[oc]'hc' = ⟨x, hxv⟩ then 1 else 0) + (if F'[od]'hd' = ⟨x, hxv⟩ then 1 else 0) =
            (if F'[u]'hu_lt = ⟨x, hxv⟩ then 1 else 0) +
            (if F'[pOther]'(hlen'.symm ▸ hp_lt) = ⟨x, hxv⟩ then 1 else 0) := by
          rcases hu_in with hu_eq | hu_eq
          · have hp_val : pOther = od := by simp [pOther, hu_eq]
            rw [getElem_congr_val F' hc' hu_lt hu_eq.symm,
              getElem_congr_val F' hd' (hlen'.symm ▸ hp_lt) hp_val.symm]
          · by_cases heqcd : oc = u
            · have hp_val : pOther = od := by simp [pOther, heqcd]
              rw [getElem_congr_val F' hc' hu_lt heqcd,
                getElem_congr_val F' hd' (hlen'.symm ▸ hp_lt) hp_val.symm]
            · have hp_val : pOther = oc := by simp [pOther, heqcd]
              rw [getElem_congr_val F' hc' (hlen'.symm ▸ hp_lt) hp_val.symm,
                getElem_congr_val F' hd' hu_lt hu_eq.symm, add_comm]
        have hpart2 : (if F'[oe]'he' = ⟨x, hxv⟩ then 1 else 0) + (if F'[of_]'hf' = ⟨x, hxv⟩ then 1 else 0) =
            (if F'[w]'hw = ⟨x, hxv⟩ then 1 else 0) +
            (if F'[qOther]'(hlen'.symm ▸ hq_lt) = ⟨x, hxv⟩ then 1 else 0) := by
          rcases hw_in with hw_eq | hw_eq
          · have hq_val : qOther = of_ := by simp [qOther, hw_eq]
            rw [getElem_congr_val F' he' hw hw_eq.symm,
              getElem_congr_val F' hf' (hlen'.symm ▸ hq_lt) hq_val.symm]
          · by_cases heqef : oe = w
            · have hq_val : qOther = of_ := by simp [qOther, heqef]
              rw [getElem_congr_val F' he' hw heqef,
                getElem_congr_val F' hf' (hlen'.symm ▸ hq_lt) hq_val.symm]
            · have hq_val : qOther = oe := by simp [qOther, heqef]
              rw [getElem_congr_val F' he' (hlen'.symm ▸ hq_lt) hq_val.symm,
                getElem_congr_val F' hf' hw hw_eq.symm, add_comm]
        omega
      rw [hfq_eq] at hEq1
      rw [hc1x, hp_eq, hq_eq, huw_eq]
      omega
  · intro x
    have hc1_eq : (colorClassV G cSwap 1).degree x = (colorClassV G cExt 0).degree x :=
      degree_colorClassV_swap1 G cExt x
    have hdeg_ext := degree_colorClassV_extend G hne honly c' col 0
    rw [hc1_eq, countAt_quad rawF ha_n hb_n hvn_n hvn_n x]
    by_cases hxv : x = v
    · subst x
      have hc0 := hdeg_ext.1
      have hne_a : rawF[oldToNew sh u w oa]'ha_n ≠ v := by
        rw [hmap_a]; exact (F'[oa]'ha').2
      have hne_b : rawF[oldToNew sh u w ob]'hb_n ≠ v := by
        rw [hmap_b]; exact (F'[ob]'hb').2
      rw [hc0, hmap_vn, if_neg hne_a, if_neg hne_b, if_pos rfl]
      simp [col]
    · have hc0x := hdeg_ext.2 x hxv
      have hEq0 := hd0' ⟨x, hxv⟩
      rw [countAt_pair F' ha' hb'] at hEq0
      have map_eq : ∀ {idx : Nat} (hidx : idx < F'.length) (hr : oldToNew sh u w idx < rawF.length),
          rawF[oldToNew sh u w idx]'hr = (F'[idx]'hidx).1 →
          (if rawF[oldToNew sh u w idx]'hr = x then 1 else 0) = (if F'[idx]'hidx = ⟨x, hxv⟩ then 1 else 0) := by
        intro idx hidx hr heqv
        rw [heqv]
        by_cases h_ : (F'[idx]'hidx).1 = x
        · have hs : F'[idx]'hidx = ⟨x, hxv⟩ := Subtype.ext h_
          rw [if_pos h_, if_pos hs]
        · have hs : F'[idx]'hidx ≠ ⟨x, hxv⟩ := fun heq => h_ (congrArg Subtype.val heq)
          rw [if_neg h_, if_neg hs]
      have ha_eq := map_eq ha' ha_n hmap_a
      have hb_eq := map_eq hb' hb_n hmap_b
      have hvn_eq : (if rawF[oldToNew sh u w (shapeList sh).length]'hvn_n = x then 1 else 0) = 0 := by
        rw [hmap_vn]; exact if_neg (Ne.symm hxv)
      have hcol0_f : ∀ z, col z = 0 ↔ False := fun z => by simp [col]
      simp only [hcol0_f, and_false, ↓reduceIte, add_zero] at hc0x
      rw [hc0x, ha_eq, hb_eq, hvn_eq]
      omega
  · intro x y hxy
    rw [colorClassV_swap1, colorClassV_adj] at hxy
    rcases hxy with ⟨_, hc0⟩
    have hxv : x ≠ v := by
      intro hxeq
      subst x
      dsimp only [cExt] at hc0
      rw [extendColoring_self_left] at hc0
      simp [col] at hc0
    have hyv : y ≠ v := by
      intro hyeq
      subst y
      dsimp only [cExt] at hc0
      rw [extendColoring_self_right] at hc0
      simp [col] at hc0
    simp [side, hxv, hyv]
  · intro _ _ _ _
    have hne_a : rawF[oldToNew sh u w oa]'ha_n ≠ v := by
      rw [hmap_a]; exact (F'[oa]'ha').2
    have hne_b : rawF[oldToNew sh u w ob]'hb_n ≠ v := by
      rw [hmap_b]; exact (F'[ob]'hb').2
    rw [hmap_vn]
    simp [side, hne_a, hne_b]

lemma realizes_stepMove3_sound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u1 u2 : V}
    (hne : u1 ≠ u2) (h1 : G.Adj v u1) (h2 : G.Adj v u2)
    (honly : ∀ z : V, G.Adj v z ↔ z = u1 ∨ z = u2)
    {sh : Shape} {F' : List {x : V // x ≠ v}}
    (hF' : IsFrontier (G.induce {x : V | x ≠ v}) F' sh)
    {u w : Nat} (huw : u < w) (hw : w < F'.length)
    (hFu : (F'[u]'(Nat.lt_trans huw hw)).1 = u1) (hFw : (F'[w]'hw).1 = u2)
    {st st' : PState} (hst : checkPStateValid (shapeList sh) st = true)
    (hR' : Realizes (G.induce {x : V | x ≠ v}) F' st)
    (hmem : st' ∈ stepMove3 sh u w st) :
    Realizes G (buildRawFrontier v F' sh u w) st' := by
  rcases checkPStateValid_spec hst with ⟨hab, hbk, hcd, hdk, hef, hfk, _, _, _, _, hcnt⟩
  have ha_sh : st.a < (shapeList sh).length := by omega
  have hc_sh : st.c < (shapeList sh).length := by omega
  have he_sh : st.e < (shapeList sh).length := by omega
  unfold stepMove3 at hmem
  dsimp only at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with hb0 | hb1
  · by_cases hcnd : ((u == st.c || u == st.d) && (w == st.e || w == st.f)) = true
    · rw [if_pos hcnd] at hb0
      simp only [List.mem_singleton] at hb0
      subst hb0
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcnd
      have hu_in : u = st.c ∨ u = st.d := hcnd.1
      have hw_in : w = st.e ∨ w = st.f := hcnd.2
      have hcnt' : ∀ (z : Nat) (hz : z < (shapeList sh).length),
          (if st.a = z then 1 else 0) + (if st.b = z then 1 else 0) +
          (if st.c = z then 1 else 0) + (if st.d = z then 1 else 0) +
          (if st.e = z then 1 else 0) + (if st.f = z then 1 else 0) = (shapeList sh)[z]'hz := by
        intro z hz; rw [← count_pstateFields st z, hcnt z hz]
      have h_ite1 : (if st.c == u then st.d else st.c) = (if st.c = u then st.d else st.c) := by
        by_cases h : st.c = u <;> simp [h]
      have h_ite2 : (if st.e == w then st.f else st.e) = (if st.e = w then st.f else st.e) := by
        by_cases h : st.e = w <;> simp [h]
      rw [h_ite1, h_ite2]
      exact realizes_stepMove3_branch G hne h1 h2 honly hF' huw hw hFu hFw
        ha_sh hbk hc_sh hdk he_sh hfk hcnt' hR' hu_in hw_in
    · rw [if_neg hcnd] at hb0
      simp at hb0
  · by_cases hcnd : ((u == st.e || u == st.f) && (w == st.c || w == st.d)) = true
    · rw [if_pos hcnd] at hb1
      simp only [List.mem_singleton] at hb1
      subst hb1
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcnd
      have hu_in : u = st.e ∨ u = st.f := hcnd.1
      have hw_in : w = st.c ∨ w = st.d := hcnd.2
      have hR'_sw := realizes_swap_cdef (G.induce {x : V | x ≠ v}) F' hR'
      have hcnt' : ∀ (z : Nat) (hz : z < (shapeList sh).length),
          (if st.a = z then 1 else 0) + (if st.b = z then 1 else 0) +
          (if st.e = z then 1 else 0) + (if st.f = z then 1 else 0) +
          (if st.c = z then 1 else 0) + (if st.d = z then 1 else 0) = (shapeList sh)[z]'hz := by
        intro z hz
        have hzcnt := hcnt z hz
        rw [count_pstateFields st z] at hzcnt
        omega
      have h_ite1 : (if st.e == u then st.f else st.e) = (if st.e = u then st.f else st.e) := by
        by_cases h : st.e = u <;> simp [h]
      have h_ite2 : (if st.c == w then st.d else st.c) = (if st.c = w then st.d else st.c) := by
        by_cases h : st.c = w <;> simp [h]
      rw [h_ite1, h_ite2]
      exact realizes_stepMove3_branch G hne h1 h2 honly hF' huw hw hFu hFw
        ha_sh hbk he_sh hfk hc_sh hdk hcnt' hR'_sw hu_in hw_in
    · rw [if_neg hcnd] at hb1
      simp at hb1

lemma realizes_stepOnePState_sound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u1 u2 : V}
    (hne : u1 ≠ u2) (h1 : G.Adj v u1) (h2 : G.Adj v u2)
    (honly : ∀ z : V, G.Adj v z ↔ z = u1 ∨ z = u2)
    {sh : Shape} {F' : List {x : V // x ≠ v}}
    (hF' : IsFrontier (G.induce {x : V | x ≠ v}) F' sh)
    {u w : Nat} (huw : u < w) (hw : w < F'.length)
    (hFu : (F'[u]'(Nat.lt_trans huw hw)).1 = u1) (hFw : (F'[w]'hw).1 = u2)
    {st st' : PState} (hst : checkPStateValid (shapeList sh) st = true)
    (hR' : Realizes (G.induce {x : V | x ≠ v}) F' st)
    (hmem : st' ∈ stepOnePState sh u w st) :
    Realizes G (buildRawFrontier v F' sh u w) st' := by
  unfold stepOnePState at hmem
  simp only [List.mem_append] at hmem
  rcases hmem with (h12 | h21) | h3
  · exact realizes_stepMove12_sound G h1 h2 honly hF' huw hw (Or.inl ⟨rfl, rfl⟩) hFu hFw hst hR' h12
  · exact realizes_stepMove12_sound G h1 h2 honly hF' huw hw (Or.inr ⟨rfl, rfl⟩) hFu hFw hst hR' h21
  · exact realizes_stepMove3_sound G hne h1 h2 honly hF' huw hw hFu hFw hst hR' h3

end FrontierAndRealizes

section MainTheorems

lemma base_k2_invariant {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 2) (hE : G.edgeFinset.card = 1) :
    ∃ F : List V, IsFrontier G F .s33 ∧ ∀ st ∈ nodeStates 0, Realizes G F st := by
  classical
  have hneE : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e, he⟩ := hneE
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : G.Adj x y := G.mem_edgeFinset.mp he
    have hxy : x ≠ y := hadj.ne
    have huniv : ({x, y} : Finset V) = Finset.univ := by
      refine Finset.eq_univ_of_card {x, y} ?_
      rw [Finset.card_pair hxy, hcard]
    have hdeg_le : ∀ z : V, G.degree z ≤ 1 := fun z => by
      have := G.degree_lt_card_verts (v := z)
      omega
    have hdeg_x : G.degree x = 1 := by
      have hge1 : 1 ≤ G.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset G x y).mpr hadj⟩
      have hle1 := hdeg_le x
      omega
    have hdeg_y : G.degree y = 1 := by
      have hge1 : 1 ≤ G.degree y := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨x, (mem_neighborFinset G y x).mpr hadj.symm⟩
      have hle1 := hdeg_le y
      omega
    let F : List V := [x, y]
    have hF : IsFrontier G F .s33 := by
      refine ⟨by simp [F, hxy], rfl, ?_, ?_⟩
      · intro z hz
        have hmem : z ∈ ({x, y} : Finset V) := by rw [huniv]; exact Finset.mem_univ z
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact False.elim (hz (by rcases hmem with rfl | rfl <;> simp [F]))
      · intro idx h1 h2
        match idx with
        | 0 => simp [F, shapeList, hdeg_x]
        | 1 => simp [F, shapeList, hdeg_y]
        | _ + 2 => simp [F] at h1
    refine ⟨F, hF, fun st hst => ?_⟩
    have hst_eq : st = ⟨0, 1, 0, 0, 1, 1⟩ := by
      simpa [nodeStates] using hst
    subst hst_eq
    let c : Sym2 V → Fin 2 := fun _ => 0
    let side : V → Bool := fun z => decide (z = y)
    have hlin : IsLinearColoringV G c := by
      rw [isLinearColoringV_iff_degree]
      intro i
      rcases i with ⟨val, hlt⟩
      match val with
      | 0 =>
        have h0 : (⟨0, hlt⟩ : Fin 2) = 0 := rfl
        rw [h0]
        refine ⟨?_, fun z => (degree_le_of_le (colorClassV_le G c 0) z).trans (by have := hdeg_le z; omega)⟩
        intro z w hcyc
        have hlen3 : 3 ≤ w.length := hcyc.three_le_length
        have hnd : w.support.tail.Nodup := hcyc.support_nodup
        have hle_card := List.Nodup.length_le_card hnd
        have hsupp_len : w.support.tail.length = w.length := by simp
        rw [hsupp_len, hcard] at hle_card
        omega
      | 1 =>
        have h1' : (⟨1, hlt⟩ : Fin 2) = 1 := rfl
        rw [h1']
        refine ⟨?_, fun z => ?_⟩
        · intro z w hcyc
          cases w with
          | nil => exact hcyc.ne_nil rfl
          | cons hadj' _ =>
            rw [colorClassV_adj] at hadj'
            cases hadj'.2
        · rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have h0 : (colorClassV G c 1).neighborFinset z = ∅ := by
            ext u; simp [mem_neighborFinset, colorClassV_adj, c]
          simp [h0]
      | _ + 2 => omega
    refine ⟨by simp [F], by simp [F], by simp [F], by simp [F], by simp [F], by simp [F],
      c, side, hlin, ?_, ?_, ?_, ?_⟩
    · intro z
      have hdeg_c0 : (colorClassV G c 0).degree z = G.degree z := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w _ => w) ?_ ?_ ?_
        · intro w hw; rw [mem_neighborFinset, colorClassV_adj] at hw; exact (mem_neighborFinset G z w).mpr hw.1
        · intro a _ b _ hab; exact hab
        · intro w hw; rw [mem_neighborFinset] at hw; exact ⟨w, (mem_neighborFinset _ z w).mpr ((colorClassV_adj _ _ _ _ _).mpr ⟨hw, rfl⟩), rfl⟩
      rw [hdeg_c0, countAt_pair F (by simp [F]) (by simp [F]) z]
      have hzmem : z ∈ ({x, y} : Finset V) := by rw [huniv]; exact Finset.mem_univ z
      rcases Finset.mem_insert.mp hzmem with rfl | hzy
      · simp [F, hdeg_x, Ne.symm hxy]
      · rcases Finset.mem_singleton.mp hzy with rfl
        simp [F, hdeg_y, hxy]
    · intro z
      have hdeg_c1 : (colorClassV G c 1).degree z = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have h0 : (colorClassV G c 1).neighborFinset z = ∅ := by
          ext u; simp [mem_neighborFinset, colorClassV_adj, c]
        simp [h0]
      rw [hdeg_c1, countAt_quad F (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F]) z]
      have hzmem : z ∈ ({x, y} : Finset V) := by rw [huniv]; exact Finset.mem_univ z
      rcases Finset.mem_insert.mp hzmem with rfl | hzy
      · simp [F, Ne.symm hxy]
      · rcases Finset.mem_singleton.mp hzy with rfl
        simp [F, hxy]
    · intro a b hab
      rw [colorClassV_adj] at hab
      cases hab.2
    · intro _ _ _ _
      simp [F, side, hxy]

lemma maximal_two_deg_invariant_aux :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → IsDegenerateV G 2 → G.maxDegree ≤ 4 → 2 ≤ n →
      G.edgeFinset.card = 2 * n - 3 →
      ∃ (i : Fin 10) (F : List V), IsFrontier G F (nodeShape i) ∧ ∀ st ∈ nodeStates i, Realizes G F st := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G _ hcard hdeg hmax hn2 hmaxE
    by_cases hn_eq2 : n = 2
    · subst hn_eq2
      have hE1 : G.edgeFinset.card = 1 := by omega
      obtain ⟨F, hF, hR⟩ := base_k2_invariant G hcard hE1
      exact ⟨0, F, hF, hR⟩
    · have hge3 : 3 ≤ Fintype.card V := by omega
      have hmaxE' : G.edgeFinset.card = 2 * Fintype.card V - 3 := by omega
      obtain ⟨v, hvdeg, hmaxE_sub⟩ := exists_deg2_peel_of_maximal G hge3 hdeg hmaxE'
      obtain ⟨u1, u2, hne, hadj1, hadj2, honly⟩ := exists_pair_of_degree_eq_two G hvdeg
      have hcard' : Fintype.card {x : V | x ≠ v} = n - 1 := by rw [card_subtype_ne_eq v, hcard]
      have hmax' : (G.induce {x : V | x ≠ v}).maxDegree ≤ 4 :=
        (maxDegree_induce_le G {x : V | x ≠ v}).trans hmax
      have hmaxE_sub' : (G.induce {x : V | x ≠ v}).edgeFinset.card = 2 * (n - 1) - 3 := by
        rw [← hcard]; exact hmaxE_sub
      obtain ⟨i, F', hF', hR'⟩ :=
        ih (n - 1) (by omega) {x : V | x ≠ v} (G.induce {x : V | x ≠ v})
          hcard' (isDegenerateV_induce G hdeg {x : V | x ≠ v}) hmax' (by omega) hmaxE_sub'
      have hnodup' := hF'.1
      have hlen' := hF'.2.1
      have hdeg4' := hF'.2.2.1
      let u1' : {x : V | x ≠ v} := ⟨u1, hadj1.ne'⟩
      let u2' : {x : V | x ≠ v} := ⟨u2, hadj2.ne'⟩
      have hu1'_deg : (G.induce {x : V | x ≠ v}).degree u1' ≤ 3 := by
        have hadd := degree_induce_ne_add_one G hadj1
        have hle4 := (G.degree_le_maxDegree u1).trans hmax
        change (G.induce {x : V | x ≠ v}).degree u1' + 1 = G.degree u1 at hadd
        omega
      have hu2'_deg : (G.induce {x : V | x ≠ v}).degree u2' ≤ 3 := by
        have hadd := degree_induce_ne_add_one G hadj2
        have hle4 := (G.degree_le_maxDegree u2).trans hmax
        change (G.induce {x : V | x ≠ v}).degree u2' + 1 = G.degree u2 at hadd
        omega
      have hu1'_mem : u1' ∈ F' := by
        by_contra hnot
        have := hdeg4' u1' hnot
        omega
      have hu2'_mem : u2' ∈ F' := by
        by_contra hnot
        have := hdeg4' u2' hnot
        omega
      rcases List.mem_iff_getElem.mp hu1'_mem with ⟨idx1, hidx1, hget1⟩
      rcases List.mem_iff_getElem.mp hu2'_mem with ⟨idx2, hidx2, hget2⟩
      have hne_idx : idx1 ≠ idx2 := by
        intro heq
        subst heq
        have : u1' = u2' := hget1.symm.trans hget2
        exact hne (congrArg Subtype.val this)
      let u := min idx1 idx2
      let w := max idx1 idx2
      have huw : u < w := by dsimp [u, w]; omega
      have hw : w < F'.length := by dsimp [w]; omega
      have hwsh : w < (shapeList (nodeShape i)).length := hlen' ▸ hw
      obtain ⟨j, perm, _, hj_sh, hperm, htrans⟩ := transition_exists i u w huw hwsh
      let rawF := buildRawFrontier v F' (nodeShape i) u w
      have hrawF_or_sym :
          (∃ (a b : V), a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ (∀ z, G.Adj v z ↔ z = a ∨ z = b) ∧
            (F'[u]'(Nat.lt_trans huw hw)).1 = a ∧ (F'[w]'hw).1 = b) := by
        by_cases hlt12 : idx1 < idx2
        · have hu_eq : u = idx1 := min_eq_left (le_of_lt hlt12)
          have hw_eq : w = idx2 := max_eq_right (le_of_lt hlt12)
          refine ⟨u1, u2, hne, hadj1, hadj2, honly, ?_, ?_⟩
          · have : F'[u]'(Nat.lt_trans huw hw) = F'[idx1]'hidx1 := by congr 1
            rw [this, hget1]
          · have : F'[w]'hw = F'[idx2]'hidx2 := by congr 1
            rw [this, hget2]
        · have hlt21 : idx2 < idx1 := by omega
          have hu_eq : u = idx2 := min_eq_right (le_of_lt hlt21)
          have hw_eq : w = idx1 := max_eq_left (le_of_lt hlt21)
          refine ⟨u2, u1, hne.symm, hadj2, hadj1, fun z => (honly z).trans or_comm, ?_, ?_⟩
          · have : F'[u]'(Nat.lt_trans huw hw) = F'[idx2]'hidx2 := by congr 1
            rw [this, hget2]
          · have : F'[w]'hw = F'[idx1]'hidx1 := by congr 1
            rw [this, hget1]
      rcases hrawF_or_sym with ⟨a, b, hab, hadja, hadjb, honly_ab, hFu, hFw⟩
      have hrawF_isF : IsFrontier G rawF (targetShape (nodeShape i) u w) :=
        buildRawFrontier_isFrontier G hvdeg hadja hadjb honly_ab hF' huw hw hFu hFw
      have hrawF_isF_j : IsFrontier G rawF (nodeShape j) := hj_sh ▸ hrawF_isF
      have hperm_j : checkValidPerm (nodeShape j) perm = true := hj_sh ▸ hperm
      refine ⟨j, permFrontier perm rawF, isFrontier_permFrontier hrawF_isF_j hperm_j, fun st' hst' => ?_⟩
      have hmem_step := htrans st' hst'
      rw [mem_stepStates_iff] at hmem_step
      rcases hmem_step with ⟨st, hst_in, hstep_mem⟩
      have hst_valid := nodeStates_valid i st hst_in
      have hR_raw : Realizes G rawF (permPState perm st') :=
        realizes_stepOnePState_sound G hab hadja hadjb honly_ab hF' huw hw hFu hFw hst_valid
          (hR' st hst_in) hstep_mem
      have hst'_valid := nodeStates_valid j st' hst'
      exact realizes_permPState hrawF_isF_j.2.1 hperm_j hst'_valid hR_raw

theorem maximal_two_deg_invariant {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (hmax : G.maxDegree ≤ 4)
    (hn2 : 2 ≤ Fintype.card V) (hmaxE : G.edgeFinset.card = 2 * Fintype.card V - 3) :
    ∃ (i : Fin 10) (F : List V), IsFrontier G F (nodeShape i) ∧ ∀ st ∈ nodeStates i, Realizes G F st :=
  maximal_two_deg_invariant_aux (Fintype.card V) V G rfl hdeg hmax hn2 hmaxE

theorem maximal_two_deg_hasTwoLF_V {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (hmax : G.maxDegree ≤ 4)
    (hn2 : 2 ≤ Fintype.card V) (hmaxE : G.edgeFinset.card = 2 * Fintype.card V - 3) :
    HasTwoLF G := by
  obtain ⟨i, F, _, hR⟩ := maximal_two_deg_invariant G hdeg hmax hn2 hmaxE
  have hplain := cert_plain_ok
  unfold checkAllPlain at hplain
  simp only [List.all_eq_true, Bool.not_eq_true'] at hplain
  have hpi := hplain i (List.mem_finRange i)
  cases hs_eq : nodeStates i with
  | nil => simp [hs_eq] at hpi
  | cons st rest =>
    have hst : st ∈ nodeStates i := by rw [hs_eq]; exact List.mem_cons_self
    rcases hR st hst with ⟨_, _, _, _, _, _, c, _, hlin, _, _, _, _⟩
    exact ⟨c, hlin⟩

theorem maximal_two_deg_I1_V {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (hmax : G.maxDegree ≤ 4)
    (hn2 : 2 ≤ Fintype.card V) (hmaxE : G.edgeFinset.card = 2 * Fintype.card V - 3)
    (v : V) (hv : G.degree v = 2)
    (u1 u2 : V) (h1 : G.Adj v u1) (h2 : G.Adj v u2) (hne : u1 ≠ u2) :
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧ c s(v, u1) ≠ c s(v, u2) := by
  obtain ⟨i, F, hF, hR⟩ := maximal_two_deg_invariant G hdeg hmax hn2 hmaxE
  rcases hF with ⟨hnodup, hlen, hdeg4, hdegF⟩
  have hv_mem : v ∈ F := by
    by_contra hnot
    have := hdeg4 v hnot
    omega
  rcases List.mem_iff_getElem.mp hv_mem with ⟨idx, hidx, hget_v⟩
  have hidx_sh : idx < (shapeList (nodeShape i)).length := hlen ▸ hidx
  have hdeg_sh := hdegF idx hidx hidx_sh
  rw [hget_v, hv] at hdeg_sh
  have hsl_eq : getNthD (shapeList (nodeShape i)) idx 0 = 2 := by
    rw [getNthD_eq_getElem _ idx 0 hidx_sh]
    omega
  have hi1 := cert_I1_ok
  unfold checkAllI1 at hi1
  simp only [List.all_eq_true] at hi1
  have hidx_fn := hi1 i (List.mem_finRange i)
  simp only [List.mem_range] at hidx_fn
  have hidx_ok := hidx_fn idx hidx_sh
  simp only [hsl_eq, ↓reduceIte, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hidx_ok
  rcases hidx_ok with ⟨st, hst, hab_eq⟩
  have hst_val := nodeStates_valid i st hst
  rcases checkPStateValid_spec hst_val with ⟨hab_lt, _, _, _, _, _, _, _, _, _, _⟩
  rcases hR st hst with ⟨ha', hb', _, _, _, _, c, _, hlin, hd0, _, _, _⟩
  have hcnt1 : countAt F [st.a, st.b] v = 1 := by
    rw [countAt_pair F ha' hb' v]
    have hab_ne : st.a ≠ st.b := Nat.ne_of_lt hab_lt
    have hF_ne : F[st.a]'ha' ≠ F[st.b]'hb' := by
      intro heq
      exact hab_ne (Fin.val_eq_of_eq ((List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨st.a, ha'⟩) (a₂ := ⟨st.b, hb'⟩) heq))
    rcases hab_eq with rfl | rfl
    · have ha_eq : F[st.a]'ha' = v := by
        have : F[st.a]'ha' = F[st.a]'hidx := rfl
        rw [this, hget_v]
      have hb_ne : F[st.b]'hb' ≠ v := by rw [← ha_eq]; exact hF_ne.symm
      rw [if_pos ha_eq, if_neg hb_ne]
    · have hb_eq : F[st.b]'hb' = v := by
        have : F[st.b]'hb' = F[st.b]'hidx := rfl
        rw [this, hget_v]
      have ha_ne : F[st.a]'ha' ≠ v := by rw [← hb_eq]; exact hF_ne
      rw [if_neg ha_ne, if_pos hb_eq]
  have hd0v : (colorClassV G c 0).degree v = 1 := by
    have := hd0 v
    omega
  have hsum := sum_colorClass_degrees G c v
  have hd1v : (colorClassV G c 1).degree v = 1 := by omega
  refine ⟨c, hlin, ?_⟩
  intro heqc
  have h01 : c s(v, u1) = 0 ∨ c s(v, u1) = 1 := by omega
  rcases h01 with hc1 | hc1
  · have hc2 : c s(v, u2) = 0 := heqc.symm.trans hc1
    have hsub : ({u1, u2} : Finset V) ⊆ (colorClassV G c 0).neighborFinset v := by
      intro z hz
      rw [mem_neighborFinset, colorClassV_adj]
      rcases Finset.mem_insert.mp hz with rfl | hzu2
      · exact ⟨h1, hc1⟩
      · rcases Finset.mem_singleton.mp hzu2 with rfl
        exact ⟨h2, hc2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree, hd0v] at hle
    omega
  · have hc2 : c s(v, u2) = 1 := heqc.symm.trans hc1
    have hsub : ({u1, u2} : Finset V) ⊆ (colorClassV G c 1).neighborFinset v := by
      intro z hz
      rw [mem_neighborFinset, colorClassV_adj]
      rcases Finset.mem_insert.mp hz with rfl | hzu2
      · exact ⟨h1, hc1⟩
      · rcases Finset.mem_singleton.mp hzu2 with rfl
        exact ⟨h2, hc2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree, hd1v] at hle
    omega

end MainTheorems

end Arxiv200706066MaxCore
