import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Set.Card

/-!
# Unconditional Minimal Counterexample Reduction for arxiv-2007.06066

Formalizes in Lean 4:
1. Reduction of `linearArboricity G = 2` (for `maxDegree in {3, 4}`) to existence of a 2-linear coloring.
2. Complete proof of the `maxDegree <= 3` case for 2-degenerate graphs.
3. Core graph-editing and two-ends acyclicity lemmas for forests of max degree <= 2.
4. Unconditional structural characterization of a vertex-minimal counterexample and `main_of_I1`.
-/

namespace Arxiv200706066Core

open SimpleGraph Finset

section Defs

def IsDegenerateV {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Prop :=
  ∀ s : Finset V, s.Nonempty → ∃ v ∈ s, (s.filter (G.Adj v)).card ≤ t

def colorClassV {V : Type} {k : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin k) (i : Fin k) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | e ∈ G.edgeSet ∧ c e = i}

def IsLinearColoringV {V : Type} {k : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin k) : Prop :=
  ∀ i, (colorClassV G c i).IsAcyclic ∧ ∀ v, ((colorClassV G c i).neighborSet v).ncard ≤ 2

noncomputable def linearArboricityV {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ c : Sym2 V → Fin k, IsLinearColoringV G c}

def HasTwoLF {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c

end Defs

section BasicLemmas

lemma colorClassV_adj {V : Type} {k : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin k) (i : Fin k)
    (u v : V) : (colorClassV G c i).Adj u v ↔ G.Adj u v ∧ c s(u, v) = i := by
  simp only [colorClassV, fromEdgeSet_adj, Set.mem_ofPred_eq, mem_edgeSet]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h1.ne⟩

lemma colorClassV_le {V : Type} {k : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin k) (i : Fin k) :
    colorClassV G c i ≤ G := by
  intro u v huv
  exact ((colorClassV_adj G c i u v).mp huv).1

instance instDecidableRelColorClassV {V : Type} {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Sym2 V → Fin k) (i : Fin k) : DecidableRel (colorClassV G c i).Adj :=
  fun u v => decidable_of_iff (G.Adj u v ∧ c s(u, v) = i) (colorClassV_adj G c i u v).symm

lemma two_le_of_linearColoringV {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 3 ≤ G.maxDegree)
    {k : ℕ} (c : Sym2 V → Fin k) (hc : IsLinearColoringV G c) : 2 ≤ k := by
  have hne : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : G.maxDegree = 0 := SimpleGraph.maxDegree_of_subsingleton G
    omega
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hdeg3 : 3 ≤ G.degree v := by omega
  have hcover : G.neighborFinset v ⊆
      Finset.univ.biUnion (fun i : Fin k => (colorClassV G c i).neighborFinset v) := by
    intro w hw
    rw [mem_neighborFinset] at hw
    rw [Finset.mem_biUnion]
    refine ⟨c s(v, w), Finset.mem_univ _, ?_⟩
    rw [mem_neighborFinset, colorClassV_adj]
    exact ⟨hw, rfl⟩
  have hcard : G.degree v ≤ ∑ i : Fin k, ((colorClassV G c i).neighborFinset v).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hbound : ∑ i : Fin k, ((colorClassV G c i).neighborFinset v).card ≤ ∑ _i : Fin k, 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hnc := (hc i).2 v
    rw [Set.ncard_eq_toFinset_card'] at hnc
    simpa [SimpleGraph.neighborFinset] using hnc
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hbound
  omega

lemma la_eq_two_of_coloringV {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 3 ≤ G.maxDegree)
    (c : Sym2 V → Fin 2) (hc : IsLinearColoringV G c) : linearArboricityV G = 2 := by
  have hmem : 2 ∈ {k | ∃ c' : Sym2 V → Fin k, IsLinearColoringV G c'} := ⟨c, hc⟩
  have hle : linearArboricityV G ≤ 2 := Nat.sInf_le hmem
  have hne : {k | ∃ c' : Sym2 V → Fin k, IsLinearColoringV G c'}.Nonempty := ⟨2, hmem⟩
  obtain ⟨c0, hc0⟩ := Nat.sInf_mem hne
  have hge : 2 ≤ linearArboricityV G := two_le_of_linearColoringV G hΔ c0 hc0
  omega

lemma isDegenerateV_induce {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (hdeg : IsDegenerateV G t) (s : Set V) [Fintype s] :
    IsDegenerateV (G.induce s) t := by
  intro sub hsub
  classical
  let subV : Finset V := sub.image Subtype.val
  have hsubV : subV.Nonempty := hsub.image Subtype.val
  obtain ⟨v, hv, hvcard⟩ := hdeg subV hsubV
  rcases Finset.mem_image.mp hv with ⟨⟨v', hv's⟩, hv'mem, rfl⟩
  refine ⟨⟨v', hv's⟩, hv'mem, ?_⟩
  have hcard : (sub.filter ((G.induce s).Adj ⟨v', hv's⟩)).card ≤
      (subV.filter (G.Adj v')).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_image_of_mem Subtype.val hx.1, hx.2⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
  exact hcard.trans hvcard

lemma isDegenerateV_le {V : Type} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hsub : H ≤ G) {t : ℕ}
    (hdeg : IsDegenerateV G t) : IsDegenerateV H t := by
  intro s hs
  obtain ⟨v, hv, hcard⟩ := hdeg s hs
  refine ⟨v, hv, (Finset.card_le_card ?_).trans hcard⟩
  intro w hw
  rw [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, hsub hw.2⟩

lemma degree_induce_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Set V) [Fintype s] (v : s) :
    (G.induce s).degree v ≤ G.degree v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx ⊢
    exact hx
  · intro x _ y _ hxy
    exact Subtype.ext hxy

lemma maxDegree_induce_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Set V) [Fintype s] :
    (G.induce s).maxDegree ≤ G.maxDegree := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
  exact (degree_induce_le G s v).trans (G.degree_le_maxDegree v.1)

lemma sum_colorClass_degrees {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 2) (v : V) :
    (colorClassV G c 0).degree v + (colorClassV G c 1).degree v = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  have hdisj : Disjoint ((colorClassV G c 0).neighborFinset v)
      ((colorClassV G c 1).neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w h0 h1
    rw [mem_neighborFinset, colorClassV_adj] at h0 h1
    have : (0 : Fin 2) = 1 := h0.2.symm.trans h1.2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext w
  simp only [Finset.mem_union, mem_neighborFinset, colorClassV_adj]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases hcol : c s(v, w) = 0
    · exact Or.inl ⟨h, hcol⟩
    · have h1 : c s(v, w) = 1 := by omega
      exact Or.inr ⟨h, h1⟩

lemma ncard_neighborSet_eq_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]
  simp [SimpleGraph.neighborFinset]

lemma isLinearColoringV_iff_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 2) :
    IsLinearColoringV G c ↔
      ∀ i : Fin 2, (colorClassV G c i).IsAcyclic ∧ ∀ v, (colorClassV G c i).degree v ≤ 2 := by
  refine forall_congr' fun i => and_congr_right fun _ => forall_congr' fun v => ?_
  rw [ncard_neighborSet_eq_degree]

end BasicLemmas

section ColoringExtension

/-- Extending a coloring from `V \ {v}` to `V` by specifying colors on edges incident to `v`. -/
def extendColoring {V : Type} [DecidableEq V] (v : V)
    (c' : Sym2 {x : V // x ≠ v} → Fin 2) (col : V → Fin 2) : Sym2 V → Fin 2 :=
  Sym2.lift ⟨fun x y =>
    if hx : x = v then col y
    else if hy : y = v then col x
    else c' s(⟨x, hx⟩, ⟨y, hy⟩), by
    intro x y
    by_cases hx : x = v <;> by_cases hy : y = v
    · subst hx hy; simp
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy, Sym2.eq_swap]⟩

lemma extendColoring_self_left {V : Type} [DecidableEq V] (v w : V)
    (c' : Sym2 {x : V // x ≠ v} → Fin 2) (col : V → Fin 2) :
    extendColoring v c' col s(v, w) = col w := by
  simp [extendColoring]

lemma extendColoring_self_right {V : Type} [DecidableEq V] (v w : V)
    (c' : Sym2 {x : V // x ≠ v} → Fin 2) (col : V → Fin 2) :
    extendColoring v c' col s(w, v) = col w := by
  rw [Sym2.eq_swap]
  exact extendColoring_self_left v w c' col

lemma extendColoring_ne {V : Type} [DecidableEq V] (v x y : V)
    (c' : Sym2 {z : V // z ≠ v} → Fin 2) (col : V → Fin 2) (hx : x ≠ v) (hy : y ≠ v) :
    extendColoring v c' col s(x, y) = c' s(⟨x, hx⟩, ⟨y, hy⟩) := by
  simp [extendColoring, hx, hy]

/-- Embed a graph on `{x : V // x ≠ v}` into `V` leaving `v` isolated. -/
def liftSubgraph {V : Type} (v : V) (H' : SimpleGraph {x : V // x ≠ v}) : SimpleGraph V where
  Adj x y := ∃ (hx : x ≠ v) (hy : y ≠ v), H'.Adj ⟨x, hx⟩ ⟨y, hy⟩
  symm := ⟨fun _ _ ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ => H'.loopless.irrefl _ h⟩

lemma mem_support_adj_of_not_nil {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hp : ¬ p.Nil) {z : V} (hz : z ∈ p.support) : ∃ y, G.Adj z y := by
  induction p with
  | nil => simp at hp
  | @cons u v w hadj q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨v, hadj⟩
    · cases q with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst hz
        exact ⟨u, hadj.symm⟩
      | cons hq1 hq2 =>
        exact ih (by simp) hz

lemma isCycle_of_map_inj {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (_hf : Function.Injective f) {v : V} {p : G.Walk v v}
    (hp : (p.map f).IsCycle) : p.IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def] at hp ⊢
  refine ⟨?_, ?_, ?_⟩
  · have hn := hp.1
    rw [Walk.edges_map] at hn
    exact List.Nodup.of_map _ hn
  · intro h0
    subst h0
    exact hp.2.1 rfl
  · have hsupp := hp.2.2
    rw [Walk.support_map, ← List.map_tail] at hsupp
    exact List.Nodup.of_map _ hsupp

lemma liftSubgraph_isAcyclic {V : Type} (v : V) {H' : SimpleGraph {x : V // x ≠ v}}
    (hH : H'.IsAcyclic) : (liftSubgraph v H').IsAcyclic := by
  intro w c hc
  have hmem : ∀ z ∈ c.support, z ∈ {x : V | x ≠ v} := by
    intro z hz
    obtain ⟨y, hy⟩ := mem_support_adj_of_not_nil c hc.not_nil hz
    exact hy.1
  let c' : ((liftSubgraph v H').induce {x : V | x ≠ v}).Walk ⟨w, hmem w c.start_mem_support⟩
      ⟨w, hmem w c.start_mem_support⟩ := c.induce {x : V | x ≠ v} hmem
  have hc'_map : c'.map (Embedding.induce {x : V | x ≠ v}).toHom = c := Walk.map_induce c hmem
  have hc' : c'.IsCycle := isCycle_of_map_inj (Embedding.induce _).toHom Subtype.val_injective (hc'_map.symm ▸ hc)
  have hle : (liftSubgraph v H').induce {x : V | x ≠ v} ≤ H' := fun _ _ ⟨_, _, hadj⟩ => hadj
  exact hH (c'.mapLe hle) (hc'.mapLe hle)

lemma liftSubgraph_not_reachable_self {V : Type} (v u : V)
    (H' : SimpleGraph {x : V // x ≠ v}) (hu : u ≠ v) :
    ¬ (liftSubgraph v H').Reachable v u := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hu rfl
  | cons hadj _ => exact hadj.1 rfl

lemma liftSubgraph_reachable_iff {V : Type} (v : V) (H' : SimpleGraph {x : V // x ≠ v})
    {a b : V} (ha : a ≠ v) (hb : b ≠ v) :
    (liftSubgraph v H').Reachable a b ↔ H'.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  constructor
  · rintro ⟨p⟩
    have hmem : ∀ z ∈ p.support, z ∈ {x : V | x ≠ v} := by
      intro z hz
      cases p with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst hz; exact ha
      | cons h q =>
        obtain ⟨y, hy⟩ := mem_support_adj_of_not_nil (Walk.cons h q) (by simp) hz
        exact hy.1
    have p' : H'.Walk ⟨a, ha⟩ ⟨b, hb⟩ :=
      Walk.mapLe (fun _ _ h => by rcases h with ⟨_, _, hadj⟩; exact hadj)
        (p.induce {x : V | x ≠ v} hmem)
    exact p'.reachable
  · rintro ⟨p⟩
    let f : H' →g liftSubgraph v H' := { toFun := Subtype.val, map_rel' := fun {x y} hadj => ⟨x.2, y.2, hadj⟩ }
    exact (p.map f).reachable

/-- Adding edge `s(v, u)` to `liftSubgraph v H'` preserves acyclicity. -/
lemma liftSubgraph_sup_edge_isAcyclic {V : Type} (v u : V)
    {H' : SimpleGraph {x : V // x ≠ v}} (hH : H'.IsAcyclic) (hu : u ≠ v) :
    (liftSubgraph v H' ⊔ SimpleGraph.edge v u).IsAcyclic :=
  (liftSubgraph_isAcyclic v hH).sup_edge_of_not_reachable
    (liftSubgraph_not_reachable_self v u H' hu)

lemma sup_edge_reachable_collapse {V : Type} [DecidableEq V] (v u1 : V)
    (H' : SimpleGraph {x : V // x ≠ v}) {a b : V}
    (p : (liftSubgraph v H' ⊔ SimpleGraph.edge v u1).Walk a b) :
    (liftSubgraph v H').Reachable (if a = v then u1 else a) (if b = v then u1 else b) := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a c b hadj q ih =>
    rcases hadj with hL | hE
    · have ha : a ≠ v := hL.1
      have hc : c ≠ v := hL.2.1
      simp only [ha, hc, ↓reduceIte] at ih ⊢
      exact hL.reachable.trans ih
    · rw [SimpleGraph.edge_adj] at hE
      rcases hE with ⟨h1 | h2, _⟩
      · rcases h1 with ⟨hac1, hac2⟩
        rw [hac1]
        rw [hac2] at ih
        simpa only [↓reduceIte, ite_self] using ih
      · rcases h2 with ⟨hac1, hac2⟩
        rw [hac1]
        rw [hac2] at ih
        simpa only [↓reduceIte, ite_self] using ih

/-- Adding two edges `s(v, u1)` and `s(v, u2)` to `liftSubgraph v H'` when `u1, u2` are not reachable in `H'` preserves acyclicity. -/
lemma liftSubgraph_sup_two_edges_isAcyclic {V : Type} [DecidableEq V] (v u1 u2 : V)
    {H' : SimpleGraph {x : V // x ≠ v}} (hH : H'.IsAcyclic) (h1 : u1 ≠ v) (h2 : u2 ≠ v)
    (hnreach : ¬ H'.Reachable ⟨u1, h1⟩ ⟨u2, h2⟩) :
    ((liftSubgraph v H' ⊔ SimpleGraph.edge v u1) ⊔ SimpleGraph.edge v u2).IsAcyclic := by
  have hA1 : (liftSubgraph v H' ⊔ SimpleGraph.edge v u1).IsAcyclic :=
    liftSubgraph_sup_edge_isAcyclic v u1 hH h1
  refine hA1.sup_edge_of_not_reachable ?_
  rintro ⟨p⟩
  have hL := sup_edge_reachable_collapse v u1 H' p
  simp only [↓reduceIte, h2] at hL
  exact hnreach ((liftSubgraph_reachable_iff v H' h1 h2).mp hL)

lemma degree_induce_ne_add_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V} (hadj : G.Adj v u)
    [Fintype {x : V // x ∈ {y : V | y ≠ v}}]
    [DecidableRel (G.induce {x : V | x ≠ v}).Adj] :
    (G.induce {x : V | x ≠ v}).degree ⟨u, hadj.ne'⟩ + 1 = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let S : Finset V := ((G.induce {x : V | x ≠ v}).neighborFinset ⟨u, hadj.ne'⟩).image Subtype.val
  have hcard : S.card = ((G.induce {x : V | x ≠ v}).neighborFinset ⟨u, hadj.ne'⟩).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hvS : v ∉ S := by
    simp only [S, Finset.mem_image, mem_neighborFinset, induce_adj, not_exists, not_and]
    intro x _ hx
    exact x.2 hx
  have heq : G.neighborFinset u = insert v S := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, S, Finset.mem_image, induce_adj]
    constructor
    · intro huw
      by_cases hwv : w = v
      · exact Or.inl hwv
      · exact Or.inr ⟨⟨w, hwv⟩, huw, rfl⟩
    · rintro (rfl | ⟨⟨w, hwv⟩, huw, rfl⟩)
      · exact hadj.symm
      · exact huw
  rw [heq, Finset.card_insert_of_notMem hvS, hcard]

lemma exists_pair_of_degree_eq_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hdeg : G.degree v = 2) :
    ∃ u1 u2 : V, u1 ≠ u2 ∧ G.Adj v u1 ∧ G.Adj v u2 ∧ ∀ w, G.Adj v w ↔ w = u1 ∨ w = u2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_two] at hdeg
  rcases hdeg with ⟨u1, u2, hne, hset⟩
  refine ⟨u1, u2, hne, ?_, ?_, ?_⟩
  · have h1 : u1 ∈ G.neighborFinset v := by rw [hset]; simp
    exact (mem_neighborFinset G v u1).mp h1
  · have h2 : u2 ∈ G.neighborFinset v := by rw [hset]; simp
    exact (mem_neighborFinset G v u2).mp h2
  · intro w
    rw [← mem_neighborFinset, hset, Finset.mem_insert, Finset.mem_singleton]

lemma degree_liftSubgraph_ne {V : Type} [Fintype V] [DecidableEq V] (v : V)
    (H' : SimpleGraph {x : V // x ≠ v}) [DecidableRel H'.Adj]
    [DecidableRel (liftSubgraph v H').Adj] {w : V} (hw : w ≠ v) :
    (liftSubgraph v H').degree w = H'.degree ⟨w, hw⟩ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun z hz => ⟨z, ((mem_neighborFinset _ _ _).mp hz).2.1⟩) ?_ ?_ ?_
  · intro z hz
    rw [mem_neighborFinset] at hz ⊢
    rcases hz with ⟨_, _, hadj⟩
    exact hadj
  · intro a _ b _ hab
    exact congrArg Subtype.val hab
  · intro b hb
    rw [mem_neighborFinset] at hb
    refine ⟨b.1, ?_, by ext; rfl⟩
    rw [mem_neighborFinset]
    exact ⟨hw, b.2, hb⟩

lemma degree_liftSubgraph_self {V : Type} [Fintype V] [DecidableEq V] (v : V)
    (H' : SimpleGraph {x : V // x ≠ v}) [DecidableRel (liftSubgraph v H').Adj] :
    (liftSubgraph v H').degree v = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_neighborFinset] at hw
  exact hw.1 rfl

lemma degree_le_of_le {V : Type} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : G ≤ H) (v : V) : G.degree v ≤ H.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun w hw => ?_
  rw [mem_neighborFinset] at hw ⊢
  exact h hw

lemma degree_sup_edge_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a b w : V)
    [DecidableRel (G ⊔ SimpleGraph.edge a b).Adj] :
    (G ⊔ SimpleGraph.edge a b).degree w ≤ G.degree w + if w = a ∨ w = b then 1 else 0 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hw : w = a ∨ w = b
  · rw [if_pos hw]
    rcases hw with rfl | rfl
    · have hsub : (G ⊔ SimpleGraph.edge w b).neighborFinset w ⊆ insert b (G.neighborFinset w) := by
        intro z hz
        rw [mem_neighborFinset] at hz
        rw [Finset.mem_insert, mem_neighborFinset]
        rcases hz with hG | hE
        · exact Or.inr hG
        · rw [SimpleGraph.edge_adj] at hE
          rcases hE with ⟨⟨_, rfl⟩ | ⟨_, hwz⟩, hne⟩
          · exact Or.inl rfl
          · exact False.elim (hne hwz.symm)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · have hsub : (G ⊔ SimpleGraph.edge a w).neighborFinset w ⊆ insert a (G.neighborFinset w) := by
        intro z hz
        rw [mem_neighborFinset] at hz
        rw [Finset.mem_insert, mem_neighborFinset]
        rcases hz with hG | hE
        · exact Or.inr hG
        · rw [SimpleGraph.edge_adj] at hE
          rcases hE with ⟨⟨_, hwz⟩ | ⟨_, rfl⟩, hne⟩
          · exact False.elim (hne hwz.symm)
          · exact Or.inl rfl
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · rw [if_neg hw]
    have hsub : (G ⊔ SimpleGraph.edge a b).neighborFinset w ⊆ G.neighborFinset w := by
      intro z hz
      rw [mem_neighborFinset] at hz ⊢
      rcases hz with hG | hE
      · exact hG
      · rw [SimpleGraph.edge_adj] at hE
        push Not at hw
        rcases hE with ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩
        · exact False.elim (hw.1 rfl)
        · exact False.elim (hw.2 rfl)
    exact (Finset.card_le_card hsub).trans (by rw [SimpleGraph.card_neighborFinset_eq_degree, Nat.add_zero])

lemma colorClassV_extend_le_lift {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (v : V) (c' : Sym2 {x : V // x ≠ v} → Fin 2)
    (col : V → Fin 2) (i : Fin 2) (hnone : ∀ w, G.Adj v w → col w ≠ i) :
    colorClassV G (extendColoring v c' col) i ≤
      liftSubgraph v (colorClassV (G.induce {x : V | x ≠ v}) c' i) := by
  intro x y hxy
  rw [colorClassV_adj] at hxy
  rcases hxy with ⟨hadj, hc⟩
  by_cases hx : x = v
  · subst hx; exact False.elim (hnone y hadj (by simpa [extendColoring_self_left] using hc))
  · by_cases hy : y = v
    · subst hy; exact False.elim (hnone x hadj.symm (by simpa [extendColoring_self_right] using hc))
    · refine ⟨hx, hy, ?_⟩
      rw [colorClassV_adj, induce_adj]
      exact ⟨hadj, by simpa [extendColoring_ne v x y c' col hx hy] using hc⟩

lemma colorClassV_extend_le_sup_edge {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (v u : V) (c' : Sym2 {x : V // x ≠ v} → Fin 2)
    (col : V → Fin 2) (i : Fin 2) (honly : ∀ w, G.Adj v w → col w = i → w = u) :
    colorClassV G (extendColoring v c' col) i ≤
      liftSubgraph v (colorClassV (G.induce {x : V | x ≠ v}) c' i) ⊔ SimpleGraph.edge v u := by
  intro x y hxy
  rw [colorClassV_adj] at hxy
  rcases hxy with ⟨hadj, hc⟩
  by_cases hx : x = v
  · subst hx
    rw [extendColoring_self_left] at hc
    have hwu := honly y hadj hc
    subst hwu
    exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hadj.ne⟩)
  · by_cases hy : y = v
    · subst hy
      rw [extendColoring_self_right] at hc
      have hwu := honly x hadj.symm hc
      subst hwu
      exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl, rfl⟩, hadj.ne⟩)
    · refine Or.inl ⟨hx, hy, ?_⟩
      rw [colorClassV_adj, induce_adj]
      exact ⟨hadj, by simpa [extendColoring_ne v x y c' col hx hy] using hc⟩

lemma colorClassV_extend_le_sup_two_edges {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (v u1 u2 : V) (c' : Sym2 {x : V // x ≠ v} → Fin 2)
    (col : V → Fin 2) (i : Fin 2) (honly : ∀ w, G.Adj v w → col w = i → w = u1 ∨ w = u2) :
    colorClassV G (extendColoring v c' col) i ≤
      (liftSubgraph v (colorClassV (G.induce {x : V | x ≠ v}) c' i) ⊔ SimpleGraph.edge v u1) ⊔
        SimpleGraph.edge v u2 := by
  intro x y hxy
  rw [colorClassV_adj] at hxy
  rcases hxy with ⟨hadj, hc⟩
  by_cases hx : x = v
  · subst hx
    rw [extendColoring_self_left] at hc
    rcases honly y hadj hc with rfl | rfl
    · exact Or.inl (Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hadj.ne⟩))
    · exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hadj.ne⟩)
  · by_cases hy : y = v
    · subst hy
      rw [extendColoring_self_right] at hc
      rcases honly x hadj.symm hc with rfl | rfl
      · exact Or.inl (Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl, rfl⟩, hadj.ne⟩))
      · exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl, rfl⟩, hadj.ne⟩)
    · refine Or.inl (Or.inl ⟨hx, hy, ?_⟩)
      rw [colorClassV_adj, induce_adj]
      exact ⟨hadj, by simpa [extendColoring_ne v x y c' col hx hy] using hc⟩

lemma isLinearColoringV_extend_deg0 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hdeg : G.degree v = 0)
    (c' : Sym2 {x : V // x ≠ v} → Fin 2)
    (hc' : IsLinearColoringV (G.induce {x : V | x ≠ v}) c') :
    IsLinearColoringV G (extendColoring v c' (fun _ => 0)) := by
  rw [isLinearColoringV_iff_degree]
  rw [isLinearColoringV_iff_degree] at hc'
  have hnone : ∀ w, ¬ G.Adj v w := fun w hw => by
    have := Finset.card_pos.mpr ⟨w, (mem_neighborFinset G v w).mpr hw⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg] at this
    omega
  intro i
  have hle : colorClassV G (extendColoring v c' (fun _ => 0)) i ≤
      liftSubgraph v (colorClassV (G.induce {x : V | x ≠ v}) c' i) :=
    colorClassV_extend_le_lift G v c' (fun _ => 0) i (fun w hw => False.elim (hnone w hw))
  refine ⟨(liftSubgraph_isAcyclic v (hc' i).1).anti hle, fun w => ?_⟩
  classical
  refine (degree_le_of_le hle w).trans ?_
  by_cases hw : w = v
  · subst hw; rw [degree_liftSubgraph_self]; omega
  · rw [degree_liftSubgraph_ne v _ hw]; exact (hc' i).2 ⟨w, hw⟩

lemma isLinearColoringV_extend_deg1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V}
    (hu : G.Adj v u) (honly : ∀ w, G.Adj v w → w = u)
    (c' : Sym2 {x : V // x ≠ v} → Fin 2)
    (hc' : IsLinearColoringV (G.induce {x : V | x ≠ v}) c')
    (i₀ : Fin 2) (hroom : (colorClassV (G.induce {x : V | x ≠ v}) c' i₀).degree ⟨u, hu.ne'⟩ ≤ 1) :
    IsLinearColoringV G (extendColoring v c' (fun _ => i₀)) := by
  rw [isLinearColoringV_iff_degree]
  rw [isLinearColoringV_iff_degree] at hc'
  intro i
  by_cases hi : i = i₀
  · subst hi
    have hle := colorClassV_extend_le_sup_edge G v u c' (fun _ => i) i (fun w hw _ => honly w hw)
    refine ⟨(liftSubgraph_sup_edge_isAcyclic v u (hc' i).1 hu.ne').anti hle, fun w => ?_⟩
    classical
    refine (degree_le_of_le hle w).trans ?_
    refine (degree_sup_edge_le _ v u w).trans ?_
    by_cases hwv : w = v
    · subst hwv; rw [degree_liftSubgraph_self]; simp
    · rw [degree_liftSubgraph_ne v _ hwv]
      by_cases hwu : w = u
      · subst hwu; simp [hroom]
      · simp [hwv, hwu, (hc' i).2 ⟨w, hwv⟩]
  · have hle := colorClassV_extend_le_lift G v c' (fun _ => i₀) i (fun _ _ h => hi h.symm)
    refine ⟨(liftSubgraph_isAcyclic v (hc' i).1).anti hle, fun w => ?_⟩
    classical
    refine (degree_le_of_le hle w).trans ?_
    by_cases hwv : w = v
    · subst hwv; rw [degree_liftSubgraph_self]; omega
    · rw [degree_liftSubgraph_ne v _ hwv]; exact (hc' i).2 ⟨w, hwv⟩

lemma isLinearColoringV_extend_deg2_diff {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u1 u2 : V}
    (hne : u1 ≠ u2) (h1 : G.Adj v u1) (h2 : G.Adj v u2)
    (honly : ∀ w, G.Adj v w → w = u1 ∨ w = u2)
    (c' : Sym2 {x : V // x ≠ v} → Fin 2)
    (hc' : IsLinearColoringV (G.induce {x : V | x ≠ v}) c')
    (i1 i2 : Fin 2) (hdiff : i1 ≠ i2)
    (hr1 : (colorClassV (G.induce {x : V | x ≠ v}) c' i1).degree ⟨u1, h1.ne'⟩ ≤ 1)
    (hr2 : (colorClassV (G.induce {x : V | x ≠ v}) c' i2).degree ⟨u2, h2.ne'⟩ ≤ 1) :
    IsLinearColoringV G (extendColoring v c' (fun w => if w = u1 then i1 else i2)) := by
  rw [isLinearColoringV_iff_degree]
  rw [isLinearColoringV_iff_degree] at hc'
  let col : V → Fin 2 := fun w => if w = u1 then i1 else i2
  intro i
  by_cases hi1 : i = i1
  · subst hi1
    have hle : colorClassV G (extendColoring v c' col) i ≤
        liftSubgraph v (colorClassV (G.induce {x : V | x ≠ v}) c' i) ⊔ SimpleGraph.edge v u1 := by
      refine colorClassV_extend_le_sup_edge G v u1 c' col i fun w hw hcw => ?_
      dsimp [col] at hcw
      split_ifs at hcw with hwu1
      · exact hwu1
      · exact False.elim (hdiff hcw.symm)
    refine ⟨(liftSubgraph_sup_edge_isAcyclic v u1 (hc' i).1 h1.ne').anti hle, fun w => ?_⟩
    classical
    refine (degree_le_of_le hle w).trans ((degree_sup_edge_le _ v u1 w).trans ?_)
    by_cases hwv : w = v
    · subst hwv; rw [degree_liftSubgraph_self]; simp
    · rw [degree_liftSubgraph_ne v _ hwv]
      by_cases hwu1 : w = u1
      · subst hwu1; simp [hr1]
      · simp [hwv, hwu1, (hc' i).2 ⟨w, hwv⟩]
  · have hi2 : i = i2 := by omega
    subst hi2
    have hle : colorClassV G (extendColoring v c' col) i ≤
        liftSubgraph v (colorClassV (G.induce {x : V | x ≠ v}) c' i) ⊔ SimpleGraph.edge v u2 := by
      refine colorClassV_extend_le_sup_edge G v u2 c' col i fun w hw hcw => ?_
      dsimp [col] at hcw
      split_ifs at hcw with hwu1
      · exact False.elim (hi1 hcw.symm)
      · rcases honly w hw with rfl | rfl
        · exact False.elim (hwu1 rfl)
        · rfl
    refine ⟨(liftSubgraph_sup_edge_isAcyclic v u2 (hc' i).1 h2.ne').anti hle, fun w => ?_⟩
    classical
    refine (degree_le_of_le hle w).trans ((degree_sup_edge_le _ v u2 w).trans ?_)
    by_cases hwv : w = v
    · subst hwv; rw [degree_liftSubgraph_self]; simp
    · rw [degree_liftSubgraph_ne v _ hwv]
      by_cases hwu2 : w = u2
      · subst hwu2; simp [hr2]
      · simp [hwv, hwu2, (hc' i).2 ⟨w, hwv⟩]

lemma isLinearColoringV_extend_deg2_same {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u1 u2 : V}
    (hne : u1 ≠ u2) (h1 : G.Adj v u1) (h2 : G.Adj v u2)
    (honly : ∀ w, G.Adj v w → w = u1 ∨ w = u2)
    (c' : Sym2 {x : V // x ≠ v} → Fin 2)
    (hc' : IsLinearColoringV (G.induce {x : V | x ≠ v}) c')
    (i₀ : Fin 2)
    (hr1 : (colorClassV (G.induce {x : V | x ≠ v}) c' i₀).degree ⟨u1, h1.ne'⟩ ≤ 1)
    (hr2 : (colorClassV (G.induce {x : V | x ≠ v}) c' i₀).degree ⟨u2, h2.ne'⟩ ≤ 1)
    (hnreach : ¬ (colorClassV (G.induce {x : V | x ≠ v}) c' i₀).Reachable ⟨u1, h1.ne'⟩ ⟨u2, h2.ne'⟩) :
    IsLinearColoringV G (extendColoring v c' (fun _ => i₀)) := by
  rw [isLinearColoringV_iff_degree]
  rw [isLinearColoringV_iff_degree] at hc'
  intro i
  by_cases hi : i = i₀
  · subst hi
    have hle := colorClassV_extend_le_sup_two_edges G v u1 u2 c' (fun _ => i) i (fun w hw _ => honly w hw)
    refine ⟨(liftSubgraph_sup_two_edges_isAcyclic v u1 u2 (hc' i).1 h1.ne' h2.ne' hnreach).anti hle, fun w => ?_⟩
    classical
    refine (degree_le_of_le hle w).trans ?_
    refine (degree_sup_edge_le _ v u2 w).trans ?_
    have h1le := degree_sup_edge_le (liftSubgraph v (colorClassV (G.induce {x : V | x ≠ v}) c' i)) v u1 w
    by_cases hwv : w = v
    · subst hwv
      rw [degree_liftSubgraph_self] at h1le
      simp only [true_or, ↓reduceIte] at h1le ⊢
      omega
    · rw [degree_liftSubgraph_ne v _ hwv] at h1le
      by_cases hwu1 : w = u1
      · subst hwu1
        simp only [hwv, hne, false_or, ↓reduceIte] at h1le ⊢
        omega
      · by_cases hwu2 : w = u2
        · subst hwu2
          simp only [hwv, hne.symm, false_or, ↓reduceIte] at h1le ⊢
          omega
        · simp only [hwv, hwu1, hwu2, false_or, ↓reduceIte] at h1le ⊢
          exact le_trans (by omega) ((hc' i).2 ⟨w, hwv⟩)
  · have hle := colorClassV_extend_le_lift G v c' (fun _ => i₀) i (fun _ _ h => hi h.symm)
    refine ⟨(liftSubgraph_isAcyclic v (hc' i).1).anti hle, fun w => ?_⟩
    classical
    refine (degree_le_of_le hle w).trans ?_
    by_cases hwv : w = v
    · subst hwv; rw [degree_liftSubgraph_self]; omega
    · rw [degree_liftSubgraph_ne v _ hwv]; exact (hc' i).2 ⟨w, hwv⟩

theorem exists_two_linear_coloring_of_le_three :
    ∀ (m : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = m → IsDegenerateV G 2 → G.maxDegree ≤ 3 → HasTwoLF G := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ _ G _ hm hdeg hmax
    classical
    by_cases hempty : IsEmpty V
    · refine ⟨fun _ => 0, (isLinearColoringV_iff_degree G _).mpr fun i => ⟨?_, fun v => False.elim (hempty.false v)⟩⟩
      intro v _ hc
      exact hempty.false v
    rw [not_isEmpty_iff] at hempty
    obtain ⟨v, _, hvdeg⟩ := hdeg Finset.univ Finset.univ_nonempty
    have hdeg_le2 : G.degree v ≤ 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      convert hvdeg using 2
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    let V' := {x : V // x ∈ ({x : V | x ≠ v} : Set V)}
    let G' := G.induce {x : V | x ≠ v}
    have hcard_lt : Fintype.card V' < m := by
      have heq : Fintype.card V' = Fintype.card (Finset.univ.erase v : Finset V) := by
        refine Fintype.card_congr ?_
        exact
          { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_erase.mp hx).1⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rw [heq, Fintype.card_coe, ← hm, ← Finset.card_univ]
      exact Finset.card_erase_lt_of_mem (Finset.mem_univ v)
    obtain ⟨c', hc'⟩ := ih (Fintype.card V') hcard_lt V' G' rfl
      (isDegenerateV_induce G hdeg _) ((maxDegree_induce_le G _).trans hmax)
    have h01_sum : ∀ w (hw : w ≠ v),
        (colorClassV G' c' 0).degree ⟨w, hw⟩ + (colorClassV G' c' 1).degree ⟨w, hw⟩ = G'.degree ⟨w, hw⟩ :=
      fun w hw => sum_colorClass_degrees G' c' ⟨w, hw⟩
    have hcases : G.degree v = 0 ∨ G.degree v = 1 ∨ G.degree v = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exact ⟨_, isLinearColoringV_extend_deg0 G h0 c' hc'⟩
    · rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at h1
      rcases h1 with ⟨u, hu, honly⟩
      have hGu : G'.degree ⟨u, hu.ne'⟩ ≤ 2 := by
        have hsum := degree_induce_ne_add_one G hu
        have hle := G.degree_le_maxDegree u
        dsimp only [G']
        omega
      have hsum := h01_sum u hu.ne'
      have hex : ∃ i₀ : Fin 2, (colorClassV G' c' i₀).degree ⟨u, hu.ne'⟩ ≤ 1 := by
        by_cases hle1 : (colorClassV G' c' 0).degree ⟨u, hu.ne'⟩ ≤ 1
        · exact ⟨0, hle1⟩
        · exact ⟨1, by dsimp only [G'] at *; omega⟩
      obtain ⟨i₀, hi₀⟩ := hex
      exact ⟨_, isLinearColoringV_extend_deg1 G hu (fun w hw => honly w hw) c' hc' i₀ hi₀⟩
    · obtain ⟨u1, u2, hne, hu1, hu2, honly⟩ := exists_pair_of_degree_eq_two G h2
      have honly' : ∀ w, G.Adj v w → w = u1 ∨ w = u2 := fun w hw => (honly w).mp hw
      have hGu1 : G'.degree ⟨u1, hu1.ne'⟩ ≤ 2 := by
        have hsum := degree_induce_ne_add_one G hu1
        have hle := G.degree_le_maxDegree u1
        dsimp only [G']
        omega
      have hGu2 : G'.degree ⟨u2, hu2.ne'⟩ ≤ 2 := by
        have hsum := degree_induce_ne_add_one G hu2
        have hle := G.degree_le_maxDegree u2
        dsimp only [G']
        omega
      have hs1 := h01_sum u1 hu1.ne'
      have hs2 := h01_sum u2 hu2.ne'
      by_cases h1_0 : (colorClassV G' c' 0).degree ⟨u1, hu1.ne'⟩ ≤ 1
      · by_cases h2_1 : (colorClassV G' c' 1).degree ⟨u2, hu2.ne'⟩ ≤ 1
        · exact ⟨_, isLinearColoringV_extend_deg2_diff G hne hu1 hu2 honly' c' hc' 0 1 (by decide) h1_0 h2_1⟩
        · have h2_0 : (colorClassV G' c' 0).degree ⟨u2, hu2.ne'⟩ = 0 := by
            dsimp only [G'] at *
            omega
          have hnr : ¬ (colorClassV G' c' 0).Reachable ⟨u1, hu1.ne'⟩ ⟨u2, hu2.ne'⟩ := by
            rintro ⟨p⟩
            have hne' : (⟨u1, hu1.ne'⟩ : V') ≠ ⟨u2, hu2.ne'⟩ := fun h => hne (congrArg Subtype.val h)
            have := p.reverse.adj_snd (Walk.not_nil_of_ne hne'.symm)
            have hmem := (mem_neighborFinset (colorClassV G' c' 0) ⟨u2, hu2.ne'⟩ _).mpr this
            have hcard := Finset.card_pos.mpr ⟨_, hmem⟩
            rw [SimpleGraph.card_neighborFinset_eq_degree, h2_0] at hcard
            omega
          exact ⟨_, isLinearColoringV_extend_deg2_same G hne hu1 hu2 honly' c' hc' 0 h1_0 (by dsimp only [G'] at *; omega) hnr⟩
      · have h1_1 : (colorClassV G' c' 1).degree ⟨u1, hu1.ne'⟩ = 0 := by
          dsimp only [G'] at *
          omega
        by_cases h2_0 : (colorClassV G' c' 0).degree ⟨u2, hu2.ne'⟩ ≤ 1
        · exact ⟨_, isLinearColoringV_extend_deg2_diff G hne hu1 hu2 honly' c' hc' 1 0 (by decide) (by dsimp only [G'] at *; omega) h2_0⟩
        · have h2_1 : (colorClassV G' c' 1).degree ⟨u2, hu2.ne'⟩ = 0 := by
            dsimp only [G'] at *
            omega
          have hnr : ¬ (colorClassV G' c' 1).Reachable ⟨u1, hu1.ne'⟩ ⟨u2, hu2.ne'⟩ := by
            rintro ⟨p⟩
            have hne' : (⟨u1, hu1.ne'⟩ : V') ≠ ⟨u2, hu2.ne'⟩ := fun h => hne (congrArg Subtype.val h)
            have := p.adj_snd (Walk.not_nil_of_ne hne')
            have hmem := (mem_neighborFinset (colorClassV G' c' 1) ⟨u1, hu1.ne'⟩ _).mpr this
            have hcard := Finset.card_pos.mpr ⟨_, hmem⟩
            rw [SimpleGraph.card_neighborFinset_eq_degree, h1_1] at hcard
            omega
          exact ⟨_, isLinearColoringV_extend_deg2_same G hne hu1 hu2 honly' c' hc' 1 (by dsimp only [G'] at *; omega) (by dsimp only [G'] at *; omega) hnr⟩

end ColoringExtension

section MinimalCounterexample

/-- Invariant I1: every 2-degenerate graph of max degree at most 4 admits a 2-linear coloring making any chosen degree-2 vertex bichromatic. -/
def I1Prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsDegenerateV G 2 → G.maxDegree ≤ 4 →
    ∀ v : V, G.degree v = 2 →
    ∀ u1 u2 : V, G.Adj v u1 → G.Adj v u2 → u1 ≠ u2 →
    ∃ c : Sym2 V → Fin 2, IsLinearColoringV G c ∧ c s(v, u1) ≠ c s(v, u2)

/-- Property of a vertex-minimal counterexample to HasTwoLF for 2-degenerate graphs of max degree at most 4. -/
def IsMinCounterexample {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsDegenerateV G 2 ∧ G.maxDegree ≤ 4 ∧ ¬ HasTwoLF G ∧
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W < Fintype.card V → IsDegenerateV H 2 → H.maxDegree ≤ 4 → HasTwoLF H

lemma card_subtype_ne_lt {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V // x ≠ v} < Fintype.card V := by
  classical
  have heq : Fintype.card {x : V // x ≠ v} = Fintype.card (Finset.univ.erase v : Finset V) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_erase.mp hx).1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [heq, Fintype.card_coe, ← Finset.card_univ]
  exact Finset.card_erase_lt_of_mem (Finset.mem_univ v)

lemma card_induce_ne_lt {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V // x ∈ ({x : V | x ≠ v} : Set V)} < Fintype.card V := by
  have heq : Fintype.card {x : V // x ∈ ({x : V | x ≠ v} : Set V)} = Fintype.card {x : V // x ≠ v} :=
    Fintype.card_congr (Equiv.refl _)
  rw [heq]
  exact card_subtype_ne_lt v

lemma min_deg_ge_two {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G) :
    ∀ v : V, 2 ≤ G.degree v := by
  intro v
  by_contra hlt
  have hle1 : G.degree v ≤ 1 := by omega
  let V' := {x : V // x ∈ ({x : V | x ≠ v} : Set V)}
  let G' := G.induce {x : V | x ≠ v}
  obtain ⟨c', hc'⟩ := hmin.2.2.2 V' G' (card_induce_ne_lt v)
    (isDegenerateV_induce G hmin.1 _) ((maxDegree_induce_le G _).trans hmin.2.1)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · exact hmin.2.2.1 ⟨_, isLinearColoringV_extend_deg0 G h0 c' hc'⟩
  · rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at h1
    rcases h1 with ⟨u, hu, honly⟩
    have hGu : G'.degree ⟨u, hu.ne'⟩ ≤ 3 := by
      have hsum := degree_induce_ne_add_one G hu
      have hle := (G.degree_le_maxDegree u).trans hmin.2.1
      dsimp only [G']
      omega
    have h01 := sum_colorClass_degrees G' c' ⟨u, hu.ne'⟩
    have hex : ∃ i₀ : Fin 2, (colorClassV G' c' i₀).degree ⟨u, hu.ne'⟩ ≤ 1 := by
      by_cases h0le : (colorClassV G' c' 0).degree ⟨u, hu.ne'⟩ ≤ 1
      · exact ⟨0, h0le⟩
      · exact ⟨1, by dsimp only [G'] at *; omega⟩
    obtain ⟨i₀, hi₀⟩ := hex
    exact hmin.2.2.1 ⟨_, isLinearColoringV_extend_deg1 G hu (fun w hw => honly w hw) c' hc' i₀ hi₀⟩

private lemma deg2_nbr_deg4 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {v u1 u2 : V} (hne : u1 ≠ u2) (h1 : G.Adj v u1) (h2 : G.Adj v u2)
    (honly : ∀ w, G.Adj v w → w = u1 ∨ w = u2) : G.degree u1 = 4 := by
  by_contra hne4
  have hle3 : G.degree u1 ≤ 3 := by
    have := (G.degree_le_maxDegree u1).trans hmin.2.1
    omega
  let V' := {x : V // x ∈ ({x : V | x ≠ v} : Set V)}
  let G' := G.induce {x : V | x ≠ v}
  obtain ⟨c', hc'⟩ := hmin.2.2.2 V' G' (card_induce_ne_lt v)
    (isDegenerateV_induce G hmin.1 _) ((maxDegree_induce_le G _).trans hmin.2.1)
  have hGu1 : G'.degree ⟨u1, h1.ne'⟩ ≤ 2 := by
    have hsum := degree_induce_ne_add_one G h1
    dsimp only [G']
    omega
  have hGu2 : G'.degree ⟨u2, h2.ne'⟩ ≤ 3 := by
    have hsum := degree_induce_ne_add_one G h2
    have hle := (G.degree_le_maxDegree u2).trans hmin.2.1
    dsimp only [G']
    omega
  have hs1 := sum_colorClass_degrees G' c' ⟨u1, h1.ne'⟩
  have hs2 := sum_colorClass_degrees G' c' ⟨u2, h2.ne'⟩
  have hex2 : ∃ i2 : Fin 2, (colorClassV G' c' i2).degree ⟨u2, h2.ne'⟩ ≤ 1 := by
    by_cases h0le : (colorClassV G' c' 0).degree ⟨u2, h2.ne'⟩ ≤ 1
    · exact ⟨0, h0le⟩
    · exact ⟨1, by dsimp only [G'] at *; omega⟩
  obtain ⟨i2, hi2⟩ := hex2
  let i1 : Fin 2 := if i2 = 0 then 1 else 0
  have hdiff : i1 ≠ i2 := by rcases (by omega : i2 = 0 ∨ i2 = 1) with rfl | rfl <;> decide
  by_cases hi1 : (colorClassV G' c' i1).degree ⟨u1, h1.ne'⟩ ≤ 1
  · exact hmin.2.2.1 ⟨_, isLinearColoringV_extend_deg2_diff G hne h1 h2 honly c' hc' i1 i2 hdiff hi1 hi2⟩
  · have hi2_u1 : (colorClassV G' c' i2).degree ⟨u1, h1.ne'⟩ = 0 := by
      rcases (by omega : i2 = 0 ∨ i2 = 1) with rfl | rfl
      · have hi1_val : i1 = 1 := rfl
        rw [hi1_val] at hi1
        dsimp only [G'] at hi1 hs1 hGu1 ⊢
        omega
      · have hi1_val : i1 = 0 := rfl
        rw [hi1_val] at hi1
        dsimp only [G'] at hi1 hs1 hGu1 ⊢
        omega
    have hnr : ¬ (colorClassV G' c' i2).Reachable ⟨u1, h1.ne'⟩ ⟨u2, h2.ne'⟩ := by
      rintro ⟨p⟩
      have hne' : (⟨u1, h1.ne'⟩ : V') ≠ ⟨u2, h2.ne'⟩ := fun h => hne (congrArg Subtype.val h)
      have hadj := p.adj_snd (Walk.not_nil_of_ne hne')
      have hmem := (mem_neighborFinset (colorClassV G' c' i2) ⟨u1, h1.ne'⟩ _).mpr hadj
      have hcard := Finset.card_pos.mpr ⟨_, hmem⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree, hi2_u1] at hcard
      omega
    exact hmin.2.2.1 ⟨_, isLinearColoringV_extend_deg2_same G hne h1 h2 honly c' hc' i2 (by dsimp only [G'] at hi2_u1; rw [hi2_u1]; omega) hi2 hnr⟩

lemma deg2_nbrs_deg4 {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {v u1 u2 : V} (hv : G.degree v = 2) (h1 : G.Adj v u1) (h2 : G.Adj v u2) (hne : u1 ≠ u2) :
    G.degree u1 = 4 ∧ G.degree u2 = 4 := by
  obtain ⟨a, b, hab, ha, hb, honly⟩ := exists_pair_of_degree_eq_two G hv
  have honly' : ∀ w, G.Adj v w → w = u1 ∨ w = u2 := by
    intro w hw
    rcases (honly u1).mp h1 with rfl | rfl <;> rcases (honly u2).mp h2 with rfl | rfl
    · exact False.elim (hne rfl)
    · exact (honly w).mp hw
    · exact ((honly w).mp hw).symm
    · exact False.elim (hne rfl)
  exact ⟨deg2_nbr_deg4 hmin hne h1 h2 honly',
    deg2_nbr_deg4 hmin hne.symm h2 h1 (fun w hw => (honly' w hw).symm)⟩

lemma exists_pivot {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G) :
    ∃ v u w : V, G.degree v = 4 ∧ G.degree u = 2 ∧ G.degree w = 2 ∧
      G.Adj v u ∧ G.Adj v w ∧ u ≠ w := by
  have hmax4 : G.maxDegree = 4 := by
    by_contra hne4
    have hle3 : G.maxDegree ≤ 3 := by have := hmin.2.1; omega
    exact hmin.2.2.1 (exists_two_linear_coloring_of_le_three (Fintype.card V) V G rfl hmin.1 hle3)
  have hneV : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : G.maxDegree = 0 := SimpleGraph.maxDegree_of_subsingleton G
    omega
  obtain ⟨v0, hv0⟩ := G.exists_maximal_degree_vertex
  let S : Finset V := Finset.univ.filter (fun z => 3 ≤ G.degree z)
  have hv0S : v0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  obtain ⟨v, hvS, hvcard⟩ := hmin.1 S ⟨v0, hv0S⟩
  have hv_ge3 : 3 ≤ G.degree v := (Finset.mem_filter.mp hvS).2
  let T : Finset V := (G.neighborFinset v).filter (fun z => G.degree z = 2)
  have hcover : G.neighborFinset v ⊆ S.filter (G.Adj v) ∪ T := by
    intro z hz
    rw [mem_neighborFinset] at hz
    rw [Finset.mem_union]
    have hmin2 := min_deg_ge_two hmin z
    by_cases h3 : 3 ≤ G.degree z
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, h3⟩, hz⟩)
    · have hz2 : G.degree z = 2 := by omega
      exact Or.inr (Finset.mem_filter.mpr ⟨(mem_neighborFinset G v z).mpr hz, hz2⟩)
  have hdeg_le : G.degree v ≤ (S.filter (G.Adj v)).card + T.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hT_pos : 0 < T.card := by omega
  obtain ⟨u0, hu0T⟩ := Finset.card_pos.mp hT_pos
  have hu0adj : G.Adj v u0 := (mem_neighborFinset G v u0).mp (Finset.mem_filter.mp hu0T).1
  have hu0deg : G.degree u0 = 2 := (Finset.mem_filter.mp hu0T).2
  obtain ⟨a, b, hab, ha, hb, honly⟩ := exists_pair_of_degree_eq_two G hu0deg
  rcases deg2_nbrs_deg4 hmin hu0deg ha hb hab with ⟨hva, hvb⟩
  have hv4 : G.degree v = 4 := by
    rcases (honly v).mp hu0adj.symm with rfl | rfl
    · exact hva
    · exact hvb
  have hT_ge2 : 1 < T.card := by omega
  obtain ⟨u, huT, w, hwT, huw⟩ := Finset.one_lt_card.mp hT_ge2
  exact ⟨v, u, w, hv4, (Finset.mem_filter.mp huT).2, (Finset.mem_filter.mp hwT).2,
    (mem_neighborFinset G v u).mp (Finset.mem_filter.mp huT).1,
    (mem_neighborFinset G v w).mp (Finset.mem_filter.mp hwT).1, huw⟩

lemma not_reachable_of_unique_adj_pair {V : Type} {H : SimpleGraph V}
    {a b c : V} (hca : c ≠ a) (hcb : c ≠ b)
    (ha : ∀ z, H.Adj a z → z = b) (hb : ∀ z, H.Adj b z → z = a) :
    ¬ H.Reachable a c := by
  rintro ⟨p⟩
  have hwalk : ∀ {y z : V} (q : H.Walk y z), (y = a ∨ y = b) → (z = a ∨ z = b) := by
    intro y z q hy
    induction q with
    | nil => exact hy
    | @cons x m z hxm _ ih =>
      apply ih
      rcases hy with rfl | rfl
      · exact Or.inr (ha m hxm)
      · exact Or.inl (hb m hxm)
  rcases hwalk p (Or.inl rfl) with h | h
  · exact hca h
  · exact hcb h

lemma degree_induce_ne_of_not_adj {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj v u) :
    (G.induce {x : V | x ≠ v}).degree ⟨u, hne⟩ = G.degree u := by
  classical
  refine le_antisymm (degree_induce_le G {x : V | x ≠ v} ⟨u, hne⟩) ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let g : V → {x : V | x ≠ v} := fun z => if h : z = v then ⟨u, hne⟩ else ⟨z, h⟩
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro z hz
    rw [Finset.mem_coe, mem_neighborFinset] at hz ⊢
    have hzv : z ≠ v := by rintro rfl; exact hnadj hz.symm
    dsimp only [g]
    rw [dif_neg hzv]
    exact hz
  · intro z1 hz1 z2 hz2 hgz
    rw [Finset.mem_coe, mem_neighborFinset] at hz1 hz2
    have h1 : z1 ≠ v := by rintro rfl; exact hnadj hz1.symm
    have h2 : z2 ≠ v := by rintro rfl; exact hnadj hz2.symm
    dsimp only [g] at hgz
    rw [dif_neg h1, dif_neg h2] at hgz
    exact congrArg Subtype.val hgz

lemma isAcyclic_of_inj_hom {A B : Type} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (f : A → B) (hinj : Function.Injective f)
    (hmap : ∀ x y, GA.Adj x y → GB.Adj (f x) (f y))
    (hB : GB.IsAcyclic) : GA.IsAcyclic := by
  let φ : GA →g GB := ⟨f, @hmap⟩
  intro v c hc
  refine hB (c.map φ) ?_
  have hinj_s : Function.Injective (Sym2.map f) := by
    intro a b hab
    induction a using Sym2.ind with
    | _ x y =>
      induction b using Sym2.ind with
      | _ z w =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hab ⊢
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hinj h1, hinj h2⟩
        · exact Or.inr ⟨hinj h1, hinj h2⟩
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.edges_map]
    exact hc.edges_nodup.map hinj_s
  · cases c with
    | nil => exact False.elim (hc.ne_nil rfl)
    | cons _ _ => simp
  · have hsupp := hc.support_nodup
    cases c with
    | nil => exact False.elim (hc.ne_nil rfl)
    | cons _ q =>
      simp only [Walk.map_cons, Walk.support_cons, Walk.support_map, List.tail_cons] at hsupp ⊢
      exact hsupp.map hinj

lemma degree_comap_le_of_equiv {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (GB : SimpleGraph B) [DecidableRel GB.Adj]
    [DecidableRel (GB.comap e).Adj] (a : A) :
    (GB.comap e).degree a ≤ GB.degree (e a) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn e ?_ e.injective.injOn
  intro z hz
  rw [Finset.mem_coe, mem_neighborFinset] at hz ⊢
  exact hz

def mergeGraph {V : Type} [DecidableEq V] (G : SimpleGraph V) (v u w y : V) :
    SimpleGraph {a : V // a ≠ w} where
  Adj a b := a.1 ≠ b.1 ∧
    ((G.Adj a.1 b.1 ∧ ¬ (a.1 = v ∧ b.1 = u) ∧ ¬ (a.1 = u ∧ b.1 = v)) ∨
      (a.1 = u ∧ b.1 = y) ∨ (a.1 = y ∧ b.1 = u))
  symm := ⟨by
    intro a b ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hadj, h1, h2⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨hadj.symm, fun ⟨hx, hy⟩ => h2 ⟨hy, hx⟩, fun ⟨hx, hy⟩ => h1 ⟨hy, hx⟩⟩
    · exact Or.inr (Or.inr ⟨hb, ha⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

def swapUWEquiv {V : Type} [DecidableEq V] {u w : V} (huw : u ≠ w) :
    {a : V // a ≠ u} ≃ {a : V // a ≠ w} where
  toFun a := if h : a.1 = w then ⟨u, huw⟩ else ⟨a.1, h⟩
  invFun b := if h : b.1 = u then ⟨w, huw.symm⟩ else ⟨b.1, h⟩
  left_inv a := by
    ext
    by_cases haw : a.1 = w
    · simp [haw]
    · simp [haw, a.2]
  right_inv b := by
    ext
    by_cases hbu : b.1 = u
    · simp [hbu]
    · simp [hbu, b.2]

def unmergeColoring {V : Type} [DecidableEq V] (v u w y : V)
    (hwu : w ≠ u) (hyw : y ≠ w)
    (cH : Sym2 {a : V // a ≠ w} → Fin 2) (cvu cvw : Fin 2) : Sym2 V → Fin 2 :=
  fun e =>
    if e = s(v, u) then cvu
    else if e = s(v, w) then cvw
    else if e = s(w, y) then cH s(⟨u, hwu.symm⟩, ⟨y, hyw⟩)
    else Sym2.lift ⟨fun a b =>
      if ha : a = w then 0
      else if hb : b = w then 0
      else cH s(⟨a, ha⟩, ⟨b, hb⟩), by
      intro a b
      by_cases ha : a = w <;> by_cases hb : b = w
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb, Sym2.eq_swap]⟩ e

lemma unmergeColoring_vu {V : Type} [DecidableEq V] (v u w y : V)
    (hwu : w ≠ u) (hyw : y ≠ w) (cH : Sym2 {a : V // a ≠ w} → Fin 2) (cvu cvw : Fin 2) :
    unmergeColoring v u w y hwu hyw cH cvu cvw s(v, u) = cvu := by
  simp [unmergeColoring]

lemma unmergeColoring_vw {V : Type} [DecidableEq V] (v u w y : V)
    (huw : u ≠ w) (hwu : w ≠ u) (hyw : y ≠ w)
    (cH : Sym2 {a : V // a ≠ w} → Fin 2) (cvu cvw : Fin 2) :
    unmergeColoring v u w y hwu hyw cH cvu cvw s(v, w) = cvw := by
  have hne : s(v, w) ≠ s(v, u) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, hw⟩ | ⟨hwv, hwu'⟩
    · exact huw hw.symm
    · exact huw (hwv.symm.trans hwu'.symm)
  simp [unmergeColoring, hne]

lemma unmergeColoring_wy {V : Type} [DecidableEq V] (v u w y : V)
    (hwu : w ≠ u) (hwv : w ≠ v) (hyw : y ≠ w) (hyv : y ≠ v)
    (cH : Sym2 {a : V // a ≠ w} → Fin 2) (cvu cvw : Fin 2) :
    unmergeColoring v u w y hwu hyw cH cvu cvw s(w, y) = cH s(⟨u, hwu.symm⟩, ⟨y, hyw⟩) := by
  have h1 : s(w, y) ≠ s(v, u) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨hwv', _⟩ | ⟨hwu', _⟩
    · exact hwv hwv'
    · exact hwu hwu'
  have h2 : s(w, y) ≠ s(v, w) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨hwv', _⟩ | ⟨_, hyv'⟩
    · exact hwv hwv'
    · exact hyv hyv'
  simp [unmergeColoring, h1, h2]

lemma unmergeColoring_other {V : Type} [DecidableEq V] (v u w y : V)
    (hwu : w ≠ u) (hyw : y ≠ w) (cH : Sym2 {a : V // a ≠ w} → Fin 2) (cvu cvw : Fin 2)
    {a b : V} (ha : a ≠ w) (hb : b ≠ w) (hne : s(a, b) ≠ s(v, u)) :
    unmergeColoring v u w y hwu hyw cH cvu cvw s(a, b) = cH s(⟨a, ha⟩, ⟨b, hb⟩) := by
  have h2 : s(a, b) ≠ s(v, w) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, hbw⟩ | ⟨haw, _⟩
    · exact hb hbw
    · exact ha haw
  have h3 : s(a, b) ≠ s(w, y) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨haw, _⟩ | ⟨_, hbw⟩
    · exact ha haw
    · exact hb hbw
  simp [unmergeColoring, hne, h2, h3, ha, hb]

private lemma not_reachable_of_degree_zero {V : Type} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] {v u : V} (hne : v ≠ u) (h0 : K.degree v = 0) :
    ¬ K.Reachable v u := by
  rintro ⟨p⟩
  have hadj := p.adj_snd (Walk.not_nil_of_ne hne)
  have hmem := (mem_neighborFinset K v _).mpr hadj
  have hcard := Finset.card_pos.mpr ⟨_, hmem⟩
  rw [SimpleGraph.card_neighborFinset_eq_degree, h0] at hcard
  omega

private lemma degree_le_one_of_deg_two_adj_diff {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (cH : Sym2 V → Fin 2)
    {u y : V} (hdeg : H.degree u = 2) (huy : H.Adj u y) {i : Fin 2} (hne : cH s(u, y) ≠ i) :
    (colorClassV H cH i).degree u ≤ 1 := by
  have hsum := sum_colorClass_degrees H cH u
  let j := cH s(u, y)
  have hmem : y ∈ (colorClassV H cH j).neighborFinset u := by
    rw [mem_neighborFinset, colorClassV_adj]
    exact ⟨huy, rfl⟩
  have hpos : 1 ≤ (colorClassV H cH j).degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have hj : j = 1 := by dsimp [j] at *; omega
    rw [hj] at hpos
    omega
  · have hj : j = 0 := by dsimp [j] at *; omega
    rw [hj] at hpos
    omega

lemma pivot_deg2_share_nbr {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hI1 : I1Prop) (hmin : IsMinCounterexample G)
    {v u w x y : V} (hv4 : G.degree v = 4) (hu2 : G.degree u = 2) (hw2 : G.degree w = 2)
    (hvu : G.Adj v u) (hvw : G.Adj v w) (huw : u ≠ w)
    (hxv : x ≠ v) (hux : G.Adj u x) (hyv : y ≠ v) (hwy : G.Adj w y) : x = y := by
  by_contra hxy
  obtain ⟨a1, b1, hab1, ha1, hb1, honly1⟩ := exists_pair_of_degree_eq_two G hu2
  have honly_u : ∀ z, G.Adj u z → z = v ∨ z = x := by
    intro z hz
    rcases (honly1 v).mp hvu.symm with rfl | rfl <;> rcases (honly1 x).mp hux with rfl | rfl
    · exact False.elim (hxv rfl)
    · exact (honly1 z).mp hz
    · exact ((honly1 z).mp hz).symm
    · exact False.elim (hxv rfl)
  obtain ⟨a2, b2, hab2, ha2, hb2, honly2⟩ := exists_pair_of_degree_eq_two G hw2
  have honly_w : ∀ z, G.Adj w z → z = v ∨ z = y := by
    intro z hz
    rcases (honly2 v).mp hvw.symm with rfl | rfl <;> rcases (honly2 y).mp hwy with rfl | rfl
    · exact False.elim (hyv rfl)
    · exact (honly2 z).mp hz
    · exact ((honly2 z).mp hz).symm
    · exact False.elim (hyv rfl)
  have hnuw : ¬ G.Adj u w := by
    intro hadj
    have h4 := (deg2_nbrs_deg4 hmin hu2 hvu.symm hadj (fun h => hvw.ne h)).2
    omega
  have hxw : x ≠ w := fun h => hnuw (h ▸ hux)
  have hyu : y ≠ u := fun h => hnuw (h ▸ hwy).symm
  have hux_ne : u ≠ x := hux.ne
  have hwy_ne : w ≠ y := hwy.ne
  have hnuy : ¬ G.Adj u y := fun h => by
    rcases honly_u y h with h1 | h2
    · exact hyv h1
    · exact hxy h2.symm
  have hnwx : ¬ G.Adj w x := fun h => by
    rcases honly_w x h with h1 | h2
    · exact hxv h1
    · exact hxy h2
  classical
  let V' := {a : V // a ≠ w}
  let H : SimpleGraph V' := mergeGraph G v u w y
  let u' : V' := ⟨u, huw⟩
  let v' : V' := ⟨v, hvw.ne⟩
  let x' : V' := ⟨x, hxw⟩
  let y' : V' := ⟨y, hwy_ne.symm⟩
  have hH_ux : H.Adj u' x' := ⟨hux_ne, Or.inl ⟨hux, fun h => hux_ne h.2.symm, fun h => hxv h.2⟩⟩
  have hH_uy : H.Adj u' y' := ⟨hyu.symm, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hH_x'y' : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
  have hH_only_u : ∀ z : V', H.Adj u' z → z = x' ∨ z = y' := by
    intro z ⟨hne, hz⟩
    rcases hz with ⟨hadj, _, hnuv⟩ | ⟨_, rfl⟩ | ⟨huy', _⟩
    · rcases honly_u z.1 hadj with hzv | hzx
      · exact False.elim (hnuv ⟨rfl, hzv⟩)
      · exact Or.inl (Subtype.ext hzx)
    · exact Or.inr rfl
    · exact False.elim (hyu huy'.symm)
  have hH_deg_u : H.degree u' = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : H.neighborFinset u' = {x', y'} := by
      ext z
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact hH_only_u z
      · rintro (rfl | rfl)
        · exact hH_ux
        · exact hH_uy
    rw [hset, Finset.card_pair hH_x'y']
  have hH_deg_v : H.degree v' ≤ 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hinj : (H.neighborFinset v').card ≤ (((G.neighborFinset v).erase u).erase w).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro z hz
        rw [Finset.mem_coe, mem_neighborFinset] at hz
        rcases hz with ⟨_, ⟨hadj, h1, _⟩ | ⟨hvu', _⟩ | ⟨hvy, _⟩⟩
        · have hzu : z.1 ≠ u := fun h => h1 ⟨rfl, h⟩
          exact Finset.mem_erase.mpr ⟨z.2, Finset.mem_erase.mpr ⟨hzu, (mem_neighborFinset _ _ _).mpr hadj⟩⟩
        · exact False.elim (hvu.ne hvu')
        · exact False.elim (hyv hvy.symm)
      · intro _ _ _ _ h
        exact Subtype.ext h
    have hu_in : u ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr hvu
    have hw_in : w ∈ (G.neighborFinset v).erase u :=
      Finset.mem_erase.mpr ⟨huw.symm, (mem_neighborFinset _ _ _).mpr hvw⟩
    have hcard_er : (((G.neighborFinset v).erase u).erase w).card = G.degree v - 2 := by
      rw [Finset.card_erase_of_mem hw_in, Finset.card_erase_of_mem hu_in,
        SimpleGraph.card_neighborFinset_eq_degree]
      omega
    omega
  have hH_max : H.maxDegree ≤ 4 := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun a => ?_
    by_cases hau : a = u'
    · subst hau; omega
    · have hleG : H.degree a ≤ G.degree a.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        let f : V' → V := fun z => if z.1 = u ∧ a.1 = y then w else z.1
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro z hz
          rw [Finset.mem_coe, mem_neighborFinset] at hz ⊢
          rcases hz with ⟨hne, ⟨hadj, _, _⟩ | ⟨hau', _⟩ | ⟨hay, rfl⟩⟩
          · have hnot : ¬ (z.1 = u ∧ a.1 = y) := by
              rintro ⟨rfl, rfl⟩
              exact hnuy hadj.symm
            dsimp only [f]
            rw [if_neg hnot]
            exact hadj
          · exact False.elim (hau (Subtype.ext hau'))
          · dsimp only [f]
            rw [if_pos ⟨rfl, hay⟩]
            exact hay ▸ hwy.symm
        · intro z1 _ z2 _ hfz
          dsimp only [f] at hfz
          split_ifs at hfz with h1 h2 h2
          · exact Subtype.ext (h1.1.trans h2.1.symm)
          · exact False.elim (z2.2 hfz.symm)
          · exact False.elim (z1.2 hfz)
          · exact Subtype.ext hfz
      exact hleG.trans ((G.degree_le_maxDegree a.1).trans hmin.2.1)
  have hH_deg2 : IsDegenerateV H 2 := by
    intro S hS
    by_cases huS : u' ∈ S
    · refine ⟨u', huS, ?_⟩
      have hsub : S.filter (H.Adj u') ⊆ H.neighborFinset u' := by
        intro z hz; rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hz).2
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hH_deg_u
      exact (Finset.card_le_card hsub).trans (by omega)
    · by_cases hvS : v' ∈ S
      · refine ⟨v', hvS, ?_⟩
        have hsub : S.filter (H.Adj v') ⊆ H.neighborFinset v' := by
          intro z hz; rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hz).2
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hH_deg_v
        exact (Finset.card_le_card hsub).trans hH_deg_v
      · let SV : Finset V := S.image Subtype.val
        obtain ⟨a, haSV, hacard⟩ := hmin.1 SV (hS.image Subtype.val)
        rcases Finset.mem_image.mp haSV with ⟨a', ha'S, rfl⟩
        refine ⟨a', ha'S, ?_⟩
        have hle : (S.filter (H.Adj a')).card ≤ (SV.filter (G.Adj a'.1)).card := by
          refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
          intro z hz
          rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
          refine ⟨Finset.mem_image_of_mem Subtype.val hz.1, ?_⟩
          rcases hz.2 with ⟨_, ⟨hadj, _⟩ | ⟨ha'u, _⟩ | ⟨_, hzu⟩⟩
          · exact hadj
          · have : a' = u' := Subtype.ext ha'u
            exact False.elim (huS (this ▸ ha'S))
          · have : z = u' := Subtype.ext hzu
            exact False.elim (huS (this ▸ hz.1))
        exact hle.trans hacard
  have hcard_lt : Fintype.card V' < Fintype.card V := card_subtype_ne_lt w
  obtain ⟨cH, hcH, hcu_cy⟩ := hI1 V' H hH_deg2 hH_max u' hH_deg_u x' y' hH_ux hH_uy hH_x'y'
  let cu : Fin 2 := cH s(u', x')
  let cy : Fin 2 := cH s(u', y')
  have hsum_v := sum_colorClass_degrees H cH v'
  rw [isLinearColoringV_iff_degree] at hcH
  have hex_branch : ∃ (cvu cvw : Fin 2),
      (∀ i : Fin 2, (colorClassV H cH i).degree v' + (if cvu = i then 1 else 0) + (if cvw = i then 1 else 0) ≤ 2) ∧
      (∀ i : Fin 2, cvu = i → cvw = i → (colorClassV H cH i).degree v' = 0) ∧
      (∀ i : Fin 2, cvu = i → cvw ≠ i → i = cy) ∧
      (∀ i : Fin 2, cvw = i → cvu ≠ i → i = cu) := by
    by_cases hv0 : (colorClassV H cH 0).degree v' = 0
    · refine ⟨0, 0, ?_, ?_, fun i h1 h2 => False.elim (h2 h1), fun i h1 h2 => False.elim (h2 h1)⟩
      · intro i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp <;> omega
      · intro i h1 _; subst h1; exact hv0
    · by_cases hv1 : (colorClassV H cH 1).degree v' = 0
      · refine ⟨1, 1, ?_, ?_, fun i h1 h2 => False.elim (h2 h1), fun i h1 h2 => False.elim (h2 h1)⟩
        · intro i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp <;> omega
        · intro i h1 _; subst h1; exact hv1
      · refine ⟨cy, cu, ?_, fun i h1 h2 => False.elim (hcu_cy (h1.trans h2.symm).symm),
          fun _ h1 _ => h1.symm, fun _ h1 _ => h1.symm⟩
        · intro i
          have hdv0 : (colorClassV H cH 0).degree v' = 1 := by omega
          have hdv1 : (colorClassV H cH 1).degree v' = 1 := by omega
          have hsum_ind : (if cy = i then 1 else 0) + (if cu = i then 1 else 0) = 1 := by
            by_cases h1 : cy = i <;> by_cases h2 : cu = i
            · exact False.elim (hcu_cy (h2.trans h1.symm))
            · simp [h1, h2]
            · simp [h1, h2]
            · exfalso; exact hcu_cy (by omega)
          have hd : (colorClassV H cH i).degree v' = 1 := by
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega
          omega
  obtain ⟨cvu, cvw, h_v, h_same, h_only_vu, h_only_vw⟩ := hex_branch
  let cG := unmergeColoring v u w y huw.symm hwy_ne.symm cH cvu cvw
  apply hmin.2.2.1
  refine ⟨cG, (isLinearColoringV_iff_degree G cG).mpr fun i => ?_⟩
  have hcwv_ne : w ≠ v := hvw.ne.symm
  have hcwv_wy : cG s(w, y) = cy := unmergeColoring_wy v u w y huw.symm hcwv_ne hwy_ne.symm hyv cH cvu cvw
  have hcux : cG s(u, x) = cu := by
    refine unmergeColoring_other v u w y huw.symm hwy_ne.symm cH cvu cvw huw hxw ?_
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨huv, _⟩ | ⟨_, hxv'⟩
    · exact hvu.ne huv.symm
    · exact hxv hxv'
  have hcvu_col : cG s(v, u) = cvu := unmergeColoring_vu v u w y huw.symm hwy_ne.symm cH cvu cvw
  have hcvw_col : cG s(v, w) = cvw := unmergeColoring_vw v u w y huw huw.symm hwy_ne.symm cH cvu cvw
  by_cases hiy : i = cy
  · have hicu : i ≠ cu := hiy.symm ▸ hcu_cy.symm
    have hw_not_cvw : cvw ≠ i ∨ (cvw = i ∧ cvu = i) := by
      by_cases hvw_i : cvw = i
      · by_cases hvu_i : cvu = i
        · exact Or.inr ⟨hvw_i, hvu_i⟩
        · exact False.elim (hicu (h_only_vw i hvw_i hvu_i))
      · exact Or.inl hvw_i
    let e := swapUWEquiv huw
    have hexact_e_u : e ⟨w, huw.symm⟩ = u' := by simp [e, swapUWEquiv, u']
    have hexact_e_v : e ⟨v, hvu.ne⟩ = v' := by simp [e, swapUWEquiv, hvw.ne, v']
    have hexact_e_y : e ⟨y, hyu⟩ = y' := by simp [e, swapUWEquiv, hwy_ne.symm, y']
    rcases hw_not_cvw with hvw_ne | ⟨hvw_eq, hvu_eq⟩
    · let KH := (colorClassV H cH i).comap e
      have hKH_acyc : KH.IsAcyclic :=
        isAcyclic_of_inj_hom e e.injective (fun _ _ h => h) (hcH i).1
      have hsub_u : ∀ a b : V, (colorClassV G cG i).Adj a b → ∀ (hau' : a ≠ u) (hbu' : b ≠ u),
          KH.Adj ⟨a, hau'⟩ ⟨b, hbu'⟩ := by
        intro a b hab hau' hbu'
        rw [colorClassV_adj] at hab
        dsimp only [KH]
        rw [SimpleGraph.comap_adj]
        by_cases haw : a = w
        · rcases honly_w b (haw ▸ hab.1) with hbv | hby
          · have hcol : cG s(v, w) = i := by
              have he : s(v, w) = s(a, b) := by rw [haw, hbv, Sym2.eq_swap]
              exact he ▸ hab.2
            exact False.elim (hvw_ne (hcvw_col.symm.trans hcol))
          · have hea : e ⟨a, hau'⟩ = u' := by simp [e, swapUWEquiv, haw, u']
            have heb : e ⟨b, hbu'⟩ = y' := by simp [e, swapUWEquiv, hby, hwy_ne.symm, y']
            rw [hea, heb, colorClassV_adj]
            exact ⟨hH_uy, hiy.symm⟩
        · by_cases hbw : b = w
          · rcases honly_w a (hbw ▸ hab.1.symm) with hav | hay
            · have hcol : cG s(v, w) = i := by
                have he : s(v, w) = s(a, b) := by rw [hav, hbw]
                exact he ▸ hab.2
              exact False.elim (hvw_ne (hcvw_col.symm.trans hcol))
            · have hea : e ⟨a, hau'⟩ = y' := by simp [e, swapUWEquiv, hay, hwy_ne.symm, y']
              have heb : e ⟨b, hbu'⟩ = u' := by simp [e, swapUWEquiv, hbw, u']
              rw [hea, heb, colorClassV_adj]
              exact ⟨hH_uy.symm, by rw [Sym2.eq_swap]; exact hiy.symm⟩
          · have ha' : e ⟨a, hau'⟩ = ⟨a, haw⟩ := by simp [e, swapUWEquiv, haw]
            have hb' : e ⟨b, hbu'⟩ = ⟨b, hbw⟩ := by simp [e, swapUWEquiv, hbw]
            rw [ha', hb', colorClassV_adj]
            have hne_vu : s(a, b) ≠ s(v, u) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h⟩ | ⟨h, _⟩
              · exact hbu' h
              · exact hau' h
            have hH_ab : H.Adj ⟨a, haw⟩ ⟨b, hbw⟩ := by
              refine ⟨hab.1.ne, Or.inl ⟨hab.1, ?_, ?_⟩⟩
              · intro h; exact hbu' h.2
              · intro h; exact hau' h.1
            have hcol_ab := unmergeColoring_other v u w y huw.symm hwy_ne.symm cH cvu cvw haw hbw hne_vu
            exact ⟨hH_ab, hcol_ab ▸ hab.2⟩
      by_cases hvu_i : cvu = i
      · have hle : colorClassV G cG i ≤ liftSubgraph u KH ⊔ SimpleGraph.edge u v := by
          intro a b hab
          by_cases hau' : a = u
          · rw [colorClassV_adj] at hab
            rcases honly_u b (hau' ▸ hab.1) with hbv | hbx
            · exact Or.inr (by simp [SimpleGraph.edge_adj, hau', hbv, hvu.ne.symm])
            · have he : s(a, b) = s(u, x) := by rw [hau', hbx]
              exact False.elim (hicu ((hab.2.symm.trans (he ▸ hcux)).trans rfl))
          · by_cases hbu' : b = u
            · rw [colorClassV_adj] at hab
              rcases honly_u a (hbu' ▸ hab.1.symm) with hav | hax
              · exact Or.inr (by simp [SimpleGraph.edge_adj, hav, hbu', hvu.ne])
              · have he : s(a, b) = s(u, x) := by rw [hax, hbu', Sym2.eq_swap]
                exact False.elim (hicu ((hab.2.symm.trans (he ▸ hcux)).trans rfl))
            · exact Or.inl ⟨hau', hbu', hsub_u a b hab hau' hbu'⟩
        refine ⟨(liftSubgraph_sup_edge_isAcyclic u v hKH_acyc hvu.ne).anti hle, fun z => ?_⟩
        refine (degree_le_of_le hle z).trans ((degree_sup_edge_le _ u v z).trans ?_)
        by_cases hzu : z = u
        · rw [hzu, degree_liftSubgraph_self]; simp
        · rw [degree_liftSubgraph_ne u _ hzu]
          have hdeg_e := degree_comap_le_of_equiv e (colorClassV H cH i) ⟨z, hzu⟩
          by_cases hzv : z = v
          · have hev : e ⟨z, hzu⟩ = v' := by simp [e, swapUWEquiv, hzv, hvw.ne, v']
            rw [hev] at hdeg_e
            have := h_v i
            dsimp only [KH] at hdeg_e ⊢
            simp only [hvu_i, ↓reduceIte, hvw_ne, hzv, or_true] at this ⊢
            omega
          · simp only [hzu, hzv, or_self, ↓reduceIte]
            dsimp only [KH]
            exact hdeg_e.trans ((hcH i).2 _)
      · have hle : colorClassV G cG i ≤ liftSubgraph u KH := by
          intro a b hab
          have hau' : a ≠ u := by
            intro hau_eq
            rw [colorClassV_adj] at hab
            rcases honly_u b (hau_eq ▸ hab.1) with hbv | hbx
            · have he : s(a, b) = s(v, u) := by rw [hau_eq, hbv, Sym2.eq_swap]
              exact hvu_i ((hab.2.symm.trans (he ▸ hcvu_col)).symm)
            · have he : s(a, b) = s(u, x) := by rw [hau_eq, hbx]
              exact hicu (hab.2.symm.trans (he ▸ hcux))
          have hbu' : b ≠ u := by
            intro hbu_eq
            rw [colorClassV_adj] at hab
            rcases honly_u a (hbu_eq ▸ hab.1.symm) with hav | hax
            · have he : s(a, b) = s(v, u) := by rw [hav, hbu_eq]
              exact hvu_i ((hab.2.symm.trans (he ▸ hcvu_col)).symm)
            · have he : s(a, b) = s(u, x) := by rw [hax, hbu_eq, Sym2.eq_swap]
              exact hicu (hab.2.symm.trans (he ▸ hcux))
          exact ⟨hau', hbu', hsub_u a b hab hau' hbu'⟩
        refine ⟨(liftSubgraph_isAcyclic u hKH_acyc).anti hle, fun z => ?_⟩
        refine (degree_le_of_le hle z).trans ?_
        by_cases hzu : z = u
        · rw [hzu, degree_liftSubgraph_self]; omega
        · rw [degree_liftSubgraph_ne u _ hzu]
          exact (degree_comap_le_of_equiv e (colorClassV H cH i) ⟨z, hzu⟩).trans ((hcH i).2 _)
    · have hv0 : (colorClassV H cH i).degree v' = 0 := h_same i hvu_eq hvw_eq
      have hnr : ¬ (colorClassV H cH i).Reachable v' u' :=
        not_reachable_of_degree_zero (colorClassV H cH i) (fun h => hvu.ne (congrArg Subtype.val h)) hv0
      let K := (colorClassV H cH i) ⊔ SimpleGraph.edge v' u'
      have hK_acyc : K.IsAcyclic := (hcH i).1.sup_edge_of_not_reachable hnr
      let KU := K.comap e
      have hKU_acyc : KU.IsAcyclic :=
        isAcyclic_of_inj_hom e e.injective (fun _ _ h => h) hK_acyc
      have hsub_u : ∀ a b : V, (colorClassV G cG i).Adj a b → ∀ (hau' : a ≠ u) (hbu' : b ≠ u),
          KU.Adj ⟨a, hau'⟩ ⟨b, hbu'⟩ := by
        intro a b hab hau' hbu'
        rw [colorClassV_adj] at hab
        dsimp only [KU, K]
        rw [SimpleGraph.comap_adj]
        by_cases haw : a = w
        · rcases honly_w b (haw ▸ hab.1) with hbv | hby
          · right
            have hea : e ⟨a, hau'⟩ = u' := by simp [e, swapUWEquiv, haw, u']
            have heb : e ⟨b, hbu'⟩ = v' := by simp [e, swapUWEquiv, hbv, hvw.ne, v']
            have hv'u' : v' ≠ u' := fun h => hvu.ne (congrArg Subtype.val h)
            rw [hea, heb]
            simp [SimpleGraph.edge_adj, hv'u'.symm]
          · left
            have hea : e ⟨a, hau'⟩ = u' := by simp [e, swapUWEquiv, haw, u']
            have heb : e ⟨b, hbu'⟩ = y' := by simp [e, swapUWEquiv, hby, hwy_ne.symm, y']
            rw [hea, heb, colorClassV_adj]
            exact ⟨hH_uy, hiy.symm⟩
        · by_cases hbw : b = w
          · rcases honly_w a (hbw ▸ hab.1.symm) with hav | hay
            · right
              have hea : e ⟨a, hau'⟩ = v' := by simp [e, swapUWEquiv, hav, hvw.ne, v']
              have heb : e ⟨b, hbu'⟩ = u' := by simp [e, swapUWEquiv, hbw, u']
              have hv'u' : v' ≠ u' := fun h => hvu.ne (congrArg Subtype.val h)
              rw [hea, heb]
              simp [SimpleGraph.edge_adj, hv'u']
            · left
              have hea : e ⟨a, hau'⟩ = y' := by simp [e, swapUWEquiv, hay, hwy_ne.symm, y']
              have heb : e ⟨b, hbu'⟩ = u' := by simp [e, swapUWEquiv, hbw, u']
              rw [hea, heb, colorClassV_adj]
              exact ⟨hH_uy.symm, by rw [Sym2.eq_swap]; exact hiy.symm⟩
          · left
            have ha' : e ⟨a, hau'⟩ = ⟨a, haw⟩ := by simp [e, swapUWEquiv, haw]
            have hb' : e ⟨b, hbu'⟩ = ⟨b, hbw⟩ := by simp [e, swapUWEquiv, hbw]
            rw [ha', hb', colorClassV_adj]
            have hne_vu : s(a, b) ≠ s(v, u) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h⟩ | ⟨h, _⟩
              · exact hbu' h
              · exact hau' h
            have hH_ab : H.Adj ⟨a, haw⟩ ⟨b, hbw⟩ := by
              refine ⟨hab.1.ne, Or.inl ⟨hab.1, ?_, ?_⟩⟩
              · intro h; exact hbu' h.2
              · intro h; exact hau' h.1
            have hcol_ab := unmergeColoring_other v u w y huw.symm hwy_ne.symm cH cvu cvw haw hbw hne_vu
            exact ⟨hH_ab, hcol_ab ▸ hab.2⟩
      have hle : colorClassV G cG i ≤ liftSubgraph u KU ⊔ SimpleGraph.edge u v := by
        intro a b hab
        by_cases hau' : a = u
        · rw [colorClassV_adj] at hab
          rcases honly_u b (hau' ▸ hab.1) with hbv | hbx
          · exact Or.inr (by simp [SimpleGraph.edge_adj, hau', hbv, hvu.ne.symm])
          · have he : s(a, b) = s(u, x) := by rw [hau', hbx]
            exact False.elim (hicu (hab.2.symm.trans (he ▸ hcux)))
        · by_cases hbu' : b = u
          · rw [colorClassV_adj] at hab
            rcases honly_u a (hbu' ▸ hab.1.symm) with hav | hax
            · exact Or.inr (by simp [SimpleGraph.edge_adj, hav, hbu', hvu.ne])
            · have he : s(a, b) = s(u, x) := by rw [hax, hbu', Sym2.eq_swap]
              exact False.elim (hicu (hab.2.symm.trans (he ▸ hcux)))
          · exact Or.inl ⟨hau', hbu', hsub_u a b hab hau' hbu'⟩
      refine ⟨(liftSubgraph_sup_edge_isAcyclic u v hKU_acyc hvu.ne).anti hle, fun z => ?_⟩
      refine (degree_le_of_le hle z).trans ((degree_sup_edge_le _ u v z).trans ?_)
      by_cases hzu : z = u
      · rw [hzu, degree_liftSubgraph_self]; simp
      · rw [degree_liftSubgraph_ne u _ hzu]
        have hdeg_e := degree_comap_le_of_equiv e K ⟨z, hzu⟩
        have hdeg_K := degree_sup_edge_le (colorClassV H cH i) v' u' (e ⟨z, hzu⟩)
        by_cases hzv : z = v
        · have hev : e ⟨z, hzu⟩ = v' := by simp [e, swapUWEquiv, hzv, hvw.ne, v']
          rw [hev] at hdeg_e hdeg_K
          simp only [↓reduceIte, true_or, hzv, or_true] at hdeg_K ⊢
          dsimp only [K, KU] at hdeg_e hdeg_K ⊢
          omega
        · by_cases hzw : z = w
          · have hew : e ⟨z, hzu⟩ = u' := by simp [e, swapUWEquiv, hzw, u']
            rw [hew] at hdeg_e hdeg_K
            have hu_le1 := degree_le_one_of_deg_two_adj_diff H cH hH_deg_u hH_ux hicu.symm
            simp only [or_true, ↓reduceIte, hzu, hzv, or_self] at hdeg_K ⊢
            dsimp only [K, KU] at hdeg_e hdeg_K ⊢
            omega
          · have hez : e ⟨z, hzu⟩ = ⟨z, hzw⟩ := by simp [e, swapUWEquiv, hzw]
            have hnev' : (⟨z, hzw⟩ : V') ≠ v' := fun h => hzv (congrArg Subtype.val h)
            have hneu' : (⟨z, hzw⟩ : V') ≠ u' := fun h => hzu (congrArg Subtype.val h)
            rw [hez] at hdeg_e hdeg_K
            simp only [hnev', hneu', or_self, ↓reduceIte, hzu, hzv] at hdeg_K ⊢
            have hcz := (hcH i).2 ⟨z, hzw⟩
            dsimp only [K, KU] at hdeg_e hdeg_K ⊢
            omega
  · have hu_not_cvu : cvu ≠ i ∨ (cvu = i ∧ cvw = i) := by
      by_cases hvu_i : cvu = i
      · by_cases hvw_i : cvw = i
        · exact Or.inr ⟨hvu_i, hvw_i⟩
        · exact False.elim (hiy (h_only_vu i hvu_i hvw_i))
      · exact Or.inl hvu_i
    rcases hu_not_cvu with hvu_ne | ⟨hvu_eq, hvw_eq⟩
    · have hsub_w : ∀ a b : V, (colorClassV G cG i).Adj a b → ∀ (haw : a ≠ w) (hbw : b ≠ w),
          (colorClassV H cH i).Adj ⟨a, haw⟩ ⟨b, hbw⟩ := by
        intro a b hab haw hbw
        rw [colorClassV_adj] at hab ⊢
        have hne_vu : s(a, b) ≠ s(v, u) := by
          intro h
          rw [h] at hab
          exact hvu_ne (hab.2.symm.trans hcvu_col).symm
        have hH_ab : H.Adj ⟨a, haw⟩ ⟨b, hbw⟩ := by
          refine ⟨hab.1.ne, Or.inl ⟨hab.1, ?_, ?_⟩⟩
          · rintro ⟨hav, hbu⟩; dsimp only at hav hbu; exact hne_vu (by rw [hav, hbu])
          · rintro ⟨hau, hbv⟩; dsimp only at hau hbv; exact hne_vu (by rw [hau, hbv, Sym2.eq_swap])
        have hcol_ab := unmergeColoring_other v u w y huw.symm hwy_ne.symm cH cvu cvw haw hbw hne_vu
        exact ⟨hH_ab, hcol_ab ▸ hab.2⟩
      by_cases hvw_i : cvw = i
      · have hle : colorClassV G cG i ≤ liftSubgraph w (colorClassV H cH i) ⊔ SimpleGraph.edge w v := by
          intro a b hab
          by_cases haw : a = w
          · rw [colorClassV_adj] at hab
            rcases honly_w b (haw ▸ hab.1) with hbv | hby
            · exact Or.inr (by simp [SimpleGraph.edge_adj, haw, hbv, hvw.ne.symm])
            · have he : s(a, b) = s(w, y) := by rw [haw, hby]
              exact False.elim (hiy (hab.2.symm.trans (he ▸ hcwv_wy)))
          · by_cases hbw : b = w
            · rw [colorClassV_adj] at hab
              rcases honly_w a (hbw ▸ hab.1.symm) with hav | hay
              · exact Or.inr (by simp [SimpleGraph.edge_adj, hav, hbw, hvw.ne])
              · have he : s(a, b) = s(w, y) := by rw [hay, hbw, Sym2.eq_swap]
                exact False.elim (hiy (hab.2.symm.trans (he ▸ hcwv_wy)))
            · exact Or.inl ⟨haw, hbw, hsub_w a b hab haw hbw⟩
        refine ⟨(liftSubgraph_sup_edge_isAcyclic w v (hcH i).1 hvw.ne).anti hle, fun z => ?_⟩
        refine (degree_le_of_le hle z).trans ((degree_sup_edge_le _ w v z).trans ?_)
        by_cases hzw : z = w
        · rw [hzw, degree_liftSubgraph_self]; simp
        · rw [degree_liftSubgraph_ne w _ hzw]
          by_cases hzv : z = v
          · have hdz : (⟨z, hzw⟩ : V') = v' := Subtype.ext hzv
            have := h_v i
            simp only [hvu_ne, hvw_i, ↓reduceIte, hzv, or_true] at this ⊢
            rw [hdz]
            omega
          · simp only [hzw, hzv, or_self, ↓reduceIte]
            exact (hcH i).2 ⟨z, hzw⟩
      · have hle : colorClassV G cG i ≤ liftSubgraph w (colorClassV H cH i) := by
          intro a b hab
          have haw : a ≠ w := by
            intro haw_eq
            rw [colorClassV_adj] at hab
            rcases honly_w b (haw_eq ▸ hab.1) with hbv | hby
            · have he : s(a, b) = s(v, w) := by rw [haw_eq, hbv, Sym2.eq_swap]
              exact hvw_i (hab.2.symm.trans (he ▸ hcvw_col)).symm
            · have he : s(a, b) = s(w, y) := by rw [haw_eq, hby]
              exact hiy (hab.2.symm.trans (he ▸ hcwv_wy))
          have hbw : b ≠ w := by
            intro hbw_eq
            rw [colorClassV_adj] at hab
            rcases honly_w a (hbw_eq ▸ hab.1.symm) with hav | hay
            · have he : s(a, b) = s(v, w) := by rw [hav, hbw_eq]
              exact hvw_i (hab.2.symm.trans (he ▸ hcvw_col)).symm
            · have he : s(a, b) = s(w, y) := by rw [hay, hbw_eq, Sym2.eq_swap]
              exact hiy (hab.2.symm.trans (he ▸ hcwv_wy))
          exact ⟨haw, hbw, hsub_w a b hab haw hbw⟩
        refine ⟨(liftSubgraph_isAcyclic w (hcH i).1).anti hle, fun z => ?_⟩
        refine (degree_le_of_le hle z).trans ?_
        by_cases hzw : z = w
        · rw [hzw, degree_liftSubgraph_self]; omega
        · rw [degree_liftSubgraph_ne w _ hzw]; exact (hcH i).2 ⟨z, hzw⟩
    · have hv0 : (colorClassV H cH i).degree v' = 0 := h_same i hvu_eq hvw_eq
      have hnr : ¬ (colorClassV H cH i).Reachable v' u' :=
        not_reachable_of_degree_zero (colorClassV H cH i) (fun h => hvu.ne (congrArg Subtype.val h)) hv0
      let K := (colorClassV H cH i) ⊔ SimpleGraph.edge v' u'
      have hK_acyc : K.IsAcyclic := (hcH i).1.sup_edge_of_not_reachable hnr
      have hsub_w : ∀ a b : V, (colorClassV G cG i).Adj a b → ∀ (haw : a ≠ w) (hbw : b ≠ w),
          K.Adj ⟨a, haw⟩ ⟨b, hbw⟩ := by
        intro a b hab haw hbw
        rw [colorClassV_adj] at hab
        dsimp [K]
        by_cases hne_vu : s(a, b) = s(v, u)
        · right
          have hv'u' : v' ≠ u' := fun h => hvu.ne (congrArg Subtype.val h)
          rw [Sym2.eq_iff] at hne_vu
          rcases hne_vu with ⟨hav, hbu⟩ | ⟨hau, hbv⟩
          · have ha' : (⟨a, haw⟩ : V') = v' := Subtype.ext hav
            have hb' : (⟨b, hbw⟩ : V') = u' := Subtype.ext hbu
            rw [ha', hb']
            simp [SimpleGraph.edge_adj, hv'u']
          · have ha' : (⟨a, haw⟩ : V') = u' := Subtype.ext hau
            have hb' : (⟨b, hbw⟩ : V') = v' := Subtype.ext hbv
            rw [ha', hb']
            simp [SimpleGraph.edge_adj, hv'u'.symm]
        · left
          rw [colorClassV_adj]
          have hH_ab : H.Adj ⟨a, haw⟩ ⟨b, hbw⟩ := by
            refine ⟨hab.1.ne, Or.inl ⟨hab.1, ?_, ?_⟩⟩
            · rintro ⟨hav, hbu⟩; dsimp only at hav hbu; exact hne_vu (by rw [hav, hbu])
            · rintro ⟨hau, hbv⟩; dsimp only at hau hbv; exact hne_vu (by rw [hau, hbv, Sym2.eq_swap])
          have hcol_ab := unmergeColoring_other v u w y huw.symm hwy_ne.symm cH cvu cvw haw hbw hne_vu
          exact ⟨hH_ab, hcol_ab ▸ hab.2⟩
      have hle : colorClassV G cG i ≤ liftSubgraph w K ⊔ SimpleGraph.edge w v := by
        intro a b hab
        by_cases haw : a = w
        · rw [colorClassV_adj] at hab
          rcases honly_w b (haw ▸ hab.1) with hbv | hby
          · exact Or.inr (by simp [SimpleGraph.edge_adj, haw, hbv, hvw.ne.symm])
          · have he : s(a, b) = s(w, y) := by rw [haw, hby]
            exact False.elim (hiy (hab.2.symm.trans (he ▸ hcwv_wy)))
        · by_cases hbw : b = w
          · rw [colorClassV_adj] at hab
            rcases honly_w a (hbw ▸ hab.1.symm) with hav | hay
            · exact Or.inr (by simp [SimpleGraph.edge_adj, hav, hbw, hvw.ne])
            · have he : s(a, b) = s(w, y) := by rw [hay, hbw, Sym2.eq_swap]
              exact False.elim (hiy (hab.2.symm.trans (he ▸ hcwv_wy)))
          · exact Or.inl ⟨haw, hbw, hsub_w a b hab haw hbw⟩
      refine ⟨(liftSubgraph_sup_edge_isAcyclic w v hK_acyc hvw.ne).anti hle, fun z => ?_⟩
      refine (degree_le_of_le hle z).trans ((degree_sup_edge_le _ w v z).trans ?_)
      by_cases hzw : z = w
      · rw [hzw, degree_liftSubgraph_self]; simp
      · rw [degree_liftSubgraph_ne w _ hzw]
        have hdeg_K := degree_sup_edge_le (colorClassV H cH i) v' u' ⟨z, hzw⟩
        by_cases hzv : z = v
        · have heqv : (⟨z, hzw⟩ : V') = v' := Subtype.ext hzv
          rw [heqv] at hdeg_K ⊢
          simp only [↓reduceIte, true_or, hzv, or_true] at hdeg_K ⊢
          dsimp only [K] at hdeg_K ⊢
          omega
        · by_cases hzu : z = u
          · have hequ : (⟨z, hzw⟩ : V') = u' := Subtype.ext hzu
            rw [hequ] at hdeg_K ⊢
            have hu_le1 := degree_le_one_of_deg_two_adj_diff H cH hH_deg_u hH_uy (fun h => hiy h.symm)
            simp only [or_true, ↓reduceIte, hzw, hzv, or_self] at hdeg_K ⊢
            dsimp only [K] at hdeg_K ⊢
            omega
          · have hnev' : (⟨z, hzw⟩ : V') ≠ v' := fun h => hzv (congrArg Subtype.val h)
            have hneu' : (⟨z, hzw⟩ : V') ≠ u' := fun h => hzu (congrArg Subtype.val h)
            simp only [hnev', hneu', or_self, ↓reduceIte, hzw, hzv] at hdeg_K ⊢
            have hcz := (hcH i).2 ⟨z, hzw⟩
            dsimp only [K] at hdeg_K ⊢
            omega

theorem main_of_I1_V (hI1 : I1Prop) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsDegenerateV G 2 → G.maxDegree ≤ 4 → HasTwoLF G := by
  intro V _ _ G _ hdeg hmax
  suffices hstrong : ∀ m (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = m → IsDegenerateV H 2 → H.maxDegree ≤ 4 → HasTwoLF H from
    hstrong (Fintype.card V) V G rfl hdeg hmax
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W _ _ H _ hm hHdeg hHmax
    by_contra hnot
    have hmin : IsMinCounterexample H := by
      refine ⟨hHdeg, hHmax, hnot, fun U _ _ K _ hcard hKdeg hKmax => ?_⟩
      exact ih (Fintype.card U) (hm ▸ hcard) U K rfl hKdeg hKmax
    obtain ⟨v, u, w, hv4, hu2, hw2, hvu, hvw, huw⟩ := exists_pivot hmin
    obtain ⟨a1, b1, hab1, ha1, hb1, honly1⟩ := exists_pair_of_degree_eq_two H hu2
    obtain ⟨x, hxv, hux, honly_u⟩ : ∃ x, x ≠ v ∧ H.Adj u x ∧ ∀ z, H.Adj u z → z = v ∨ z = x := by
      rcases (honly1 v).mp hvu.symm with rfl | rfl
      · exact ⟨b1, hab1.symm, hb1, fun z hz => (honly1 z).mp hz⟩
      · exact ⟨a1, hab1, ha1, fun z hz => ((honly1 z).mp hz).symm⟩
    obtain ⟨a2, b2, hab2, ha2, hb2, honly2⟩ := exists_pair_of_degree_eq_two H hw2
    obtain ⟨y, hyv, hwy, honly_w⟩ : ∃ y, y ≠ v ∧ H.Adj w y ∧ ∀ z, H.Adj w z → z = v ∨ z = y := by
      rcases (honly2 v).mp hvw.symm with rfl | rfl
      · exact ⟨b2, hab2.symm, hb2, fun z hz => (honly2 z).mp hz⟩
      · exact ⟨a2, hab2, ha2, fun z hz => ((honly2 z).mp hz).symm⟩
    have hxy := pivot_deg2_share_nbr hI1 hmin hv4 hu2 hw2 hvu hvw huw hxv hux hyv hwy
    subst hxy
    have hnuw : ¬ H.Adj u w := by
      intro hadj
      have h4 := (deg2_nbrs_deg4 hmin hu2 hvu.symm hadj (fun h => hvw.ne h)).2
      omega
    have hxw : x ≠ w := fun h => hnuw (h ▸ hux)
    have hx4 : H.degree x = 4 := (deg2_nbrs_deg4 hmin hu2 hvu.symm hux hxv.symm).2
    classical
    let W1 := {a : W // a ∈ ({a : W | a ≠ u} : Set W)}
    let H1 := H.induce {a : W | a ≠ u}
    have hH1_deg : IsDegenerateV H1 2 := isDegenerateV_induce H hHdeg _
    have hH1_max : H1.maxDegree ≤ 4 := (maxDegree_induce_le H _).trans hHmax
    have hH1_w : H1.degree ⟨w, huw.symm⟩ = 2 := by
      dsimp only [H1]
      rw [degree_induce_ne_of_not_adj H huw.symm hnuw, hw2]
    have hH1_v : H1.degree ⟨v, hvu.ne⟩ = 3 := by
      have hsum := degree_induce_ne_add_one H hvu.symm
      dsimp only [H1] at hsum ⊢
      omega
    have hH1_x : H1.degree ⟨x, hux.ne.symm⟩ = 3 := by
      have hsum := degree_induce_ne_add_one H hux
      dsimp only [H1] at hsum ⊢
      omega
    have hH1_wv : H1.Adj ⟨w, huw.symm⟩ ⟨v, hvu.ne⟩ := hvw.symm
    have hH1_wx : H1.Adj ⟨w, huw.symm⟩ ⟨x, hux.ne.symm⟩ := hwy
    have hH1_vx : (⟨v, hvu.ne⟩ : W1) ≠ ⟨x, hux.ne.symm⟩ := fun h => hxv (congrArg Subtype.val h).symm
    obtain ⟨c1, hc1, hcw_diff⟩ :=
      hI1 W1 H1 hH1_deg hH1_max ⟨w, huw.symm⟩ hH1_w ⟨v, hvu.ne⟩ ⟨x, hux.ne.symm⟩ hH1_wv hH1_wx hH1_vx
    let cwv := c1 s(⟨w, huw.symm⟩, ⟨v, hvu.ne⟩)
    let cwx := c1 s(⟨w, huw.symm⟩, ⟨x, hux.ne.symm⟩)
    have hc1_deg := (isLinearColoringV_iff_degree H1 c1).mp hc1
    have hsum_v1 := sum_colorClass_degrees H1 c1 ⟨v, hvu.ne⟩
    have hsum_x1 := sum_colorClass_degrees H1 c1 ⟨x, hux.ne.symm⟩
    have hvw_mem_cwv : ⟨w, huw.symm⟩ ∈ (colorClassV H1 c1 cwv).neighborFinset ⟨v, hvu.ne⟩ := by
      rw [mem_neighborFinset, colorClassV_adj]
      exact ⟨hH1_wv.symm, by rw [Sym2.eq_swap]⟩
    have hvw_pos : 1 ≤ (colorClassV H1 c1 cwv).degree ⟨v, hvu.ne⟩ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, hvw_mem_cwv⟩
    have hxw_mem_cwx : ⟨w, huw.symm⟩ ∈ (colorClassV H1 c1 cwx).neighborFinset ⟨x, hux.ne.symm⟩ := by
      rw [mem_neighborFinset, colorClassV_adj]
      exact ⟨hH1_wx.symm, by rw [Sym2.eq_swap]⟩
    have hxw_pos : 1 ≤ (colorClassV H1 c1 cwx).degree ⟨x, hux.ne.symm⟩ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, hxw_mem_cwx⟩
    have honly_u' : ∀ z, H.Adj u z → z = v ∨ z = x := honly_u
    by_cases hv_cwv : (colorClassV H1 c1 cwv).degree ⟨v, hvu.ne⟩ ≤ 1
    · by_cases hx_cwx : (colorClassV H1 c1 cwx).degree ⟨x, hux.ne.symm⟩ ≤ 1
      · exact hnot ⟨_, isLinearColoringV_extend_deg2_diff H hxv.symm hvu.symm hux honly_u' c1 hc1 cwv cwx hcw_diff hv_cwv hx_cwx⟩
      · have hx_cwv : (colorClassV H1 c1 cwv).degree ⟨x, hux.ne.symm⟩ ≤ 1 := by
          dsimp only [H1] at *
          rcases (by omega : cwv = 0 ∨ cwv = 1) with hcwv | hcwv <;>
            rcases (by omega : cwx = 0 ∨ cwx = 1) with hcwx | hcwx
          · exfalso; exact hcw_diff (hcwv.trans hcwx.symm)
          · rw [hcwv]; rw [hcwx] at hx_cwx; omega
          · rw [hcwv]; rw [hcwx] at hx_cwx; omega
          · exfalso; exact hcw_diff (hcwv.trans hcwx.symm)
        have hv_eq1 : (colorClassV H1 c1 cwv).degree ⟨v, hvu.ne⟩ = 1 := by omega
        have hv_uniq : ∀ z, (colorClassV H1 c1 cwv).Adj ⟨v, hvu.ne⟩ z → z = ⟨w, huw.symm⟩ := by
          intro z hz
          have hz_mem : z ∈ (colorClassV H1 c1 cwv).neighborFinset ⟨v, hvu.ne⟩ :=
            (mem_neighborFinset _ _ _).mpr hz
          have hcard1 : ((colorClassV H1 c1 cwv).neighborFinset ⟨v, hvu.ne⟩).card = 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hv_eq1]
          rcases Finset.card_eq_one.mp hcard1 with ⟨m0, hm0⟩
          rw [hm0, Finset.mem_singleton] at hvw_mem_cwv hz_mem
          exact hz_mem.trans hvw_mem_cwv.symm
        have hw_uniq : ∀ z, (colorClassV H1 c1 cwv).Adj ⟨w, huw.symm⟩ z → z = ⟨v, hvu.ne⟩ := by
          intro z hz
          rw [colorClassV_adj] at hz
          rcases honly_w z.1 hz.1 with hzv | hzx
          · exact Subtype.ext hzv
          · have : z = ⟨x, hux.ne.symm⟩ := Subtype.ext hzx
            subst this
            exact False.elim (hcw_diff hz.2.symm)
        have hnr := not_reachable_of_unique_adj_pair hH1_vx.symm (fun h => hxw (congrArg Subtype.val h)) hv_uniq hw_uniq
        exact hnot ⟨_, isLinearColoringV_extend_deg2_same H hxv.symm hvu.symm hux honly_u' c1 hc1 cwv hv_cwv hx_cwv hnr⟩
    · have hv_cwx : (colorClassV H1 c1 cwx).degree ⟨v, hvu.ne⟩ ≤ 1 := by
        dsimp only [H1] at *
        rcases (by omega : cwv = 0 ∨ cwv = 1) with hcwv | hcwv <;>
          rcases (by omega : cwx = 0 ∨ cwx = 1) with hcwx | hcwx
        · exfalso; exact hcw_diff (hcwv.trans hcwx.symm)
        · rw [hcwx]; rw [hcwv] at hv_cwv; omega
        · rw [hcwx]; rw [hcwv] at hv_cwv; omega
        · exfalso; exact hcw_diff (hcwv.trans hcwx.symm)
      by_cases hx_cwx : (colorClassV H1 c1 cwx).degree ⟨x, hux.ne.symm⟩ ≤ 1
      · have hx_eq1 : (colorClassV H1 c1 cwx).degree ⟨x, hux.ne.symm⟩ = 1 := by omega
        have hx_uniq : ∀ z, (colorClassV H1 c1 cwx).Adj ⟨x, hux.ne.symm⟩ z → z = ⟨w, huw.symm⟩ := by
          intro z hz
          have hz_mem : z ∈ (colorClassV H1 c1 cwx).neighborFinset ⟨x, hux.ne.symm⟩ :=
            (mem_neighborFinset _ _ _).mpr hz
          have hcard1 : ((colorClassV H1 c1 cwx).neighborFinset ⟨x, hux.ne.symm⟩).card = 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hx_eq1]
          rcases Finset.card_eq_one.mp hcard1 with ⟨m0, hm0⟩
          rw [hm0, Finset.mem_singleton] at hxw_mem_cwx hz_mem
          exact hz_mem.trans hxw_mem_cwx.symm
        have hw_uniq : ∀ z, (colorClassV H1 c1 cwx).Adj ⟨w, huw.symm⟩ z → z = ⟨x, hux.ne.symm⟩ := by
          intro z hz
          rw [colorClassV_adj] at hz
          rcases honly_w z.1 hz.1 with hzv | hzx
          · have : z = ⟨v, hvu.ne⟩ := Subtype.ext hzv
            subst this
            exact False.elim (hcw_diff hz.2)
          · exact Subtype.ext hzx
        have hnr_sym := not_reachable_of_unique_adj_pair hH1_vx (fun h => hvw.ne (congrArg Subtype.val h)) hx_uniq hw_uniq
        have hnr : ¬ (colorClassV H1 c1 cwx).Reachable ⟨v, hvu.ne⟩ ⟨x, hux.ne.symm⟩ :=
          fun hr => hnr_sym hr.symm
        exact hnot ⟨_, isLinearColoringV_extend_deg2_same H hxv.symm hvu.symm hux honly_u' c1 hc1 cwx hv_cwx hx_cwx hnr⟩
      · have hx_cwv : (colorClassV H1 c1 cwv).degree ⟨x, hux.ne.symm⟩ ≤ 1 := by
          dsimp only [H1] at *
          rcases (by omega : cwv = 0 ∨ cwv = 1) with hcwv | hcwv <;>
            rcases (by omega : cwx = 0 ∨ cwx = 1) with hcwx | hcwx
          · exfalso; exact hcw_diff (hcwv.trans hcwx.symm)
          · rw [hcwv]; rw [hcwx] at hx_cwx; omega
          · rw [hcwv]; rw [hcwx] at hx_cwx; omega
          · exfalso; exact hcw_diff (hcwv.trans hcwx.symm)
        exact hnot ⟨_, isLinearColoringV_extend_deg2_diff H hxv.symm hvu.symm hux honly_u' c1 hc1 cwx cwv hcw_diff.symm hv_cwx hx_cwv⟩

end MinimalCounterexample

end Arxiv200706066Core
