import MinimalCounterexample_core
import BipartiteTwoDegenerate_core
import ZeroBadTwoDegenerate_core
import PinForestTwoDegenerate_core
import MinimalCounterexampleTwinC4_core
import PinForestCycleElim_core

/-!
# Universal Degree-2 Pin-Swap, Multi-BAD Cycle Elimination & w_max Dichotomy (Core)

Formalizes in Lean 4:
1. Section 1 (`InMonoCycle`, `deg2_pin_swap_step`, `hasTwoLF_of_deg2_pin_pairs`):
   Swapping a pinned degree-2 vertex `x` on a monochromatic cycle through its shared
   lower neighbor `w` to an unpinned partner degree-2 vertex `x'` preserves sub-2-regularity
   and off-`M'` back-pair bichromaticity while strictly shrinking the set of pins lying on
   monochromatic cycles.
2. Section 2 (`badComp_wmax_two_fwd_eplus_out`, `Deg2PairBadComp`, `Deg2WmaxBadComp`,
   `deg2_pair_bad_comp_hasTwoLF_V`, `deg2_pair_bad_comp_bichrom_avoiding_V`,
   `min_ce_G12_no_deg2_pair_bad_avoiding`):
   Proves `HasTwoLF G` unconditionally for EVERY finite 2-degenerate graph of
   `maxDegree <= 4` whose ordering satisfies `Deg2PairBadComp` (with arbitrarily many
   BAD components), proves bichromaticity at any avoided degree-2 vertex, and excludes
   such orderings avoiding `p12` or `w12` on `G12` of any minimal counterexample.
3. Section 3 (`wmax_two_pin_swap_sbal`, `wmax_two_pin_dichotomy`):
   Exact balance-preserving two-pin swap at `w_max` and universal dichotomy combining
   2-step global higher-rank escape with `cycle_reach_avoiding_edge`.
-/

namespace Arxiv200706066PinSwapCore

open SimpleGraph Finset Arxiv200706066Core Arxiv200706066BipCore
  Arxiv200706066ZeroBadCore Arxiv200706066PinForestCore Arxiv200706066TwinC4Core
  Arxiv200706066PinElimCore

section Deg2PinSwap

def InMonoCycle {V : Type} (G : SimpleGraph V) (c : Sym2 V → Fin 2) (x : V) : Prop :=
  ∃ (i : Fin 2) (u : V) (p : (colorClassV G c i).Walk u u), p.IsCycle ∧ x ∈ p.support

def swap2Color {V : Type} [DecidableEq V] (c : Sym2 V → Fin 2)
    (w x x' : V) (a : Fin 2) : Sym2 V → Fin 2 :=
  fun e => if e = s(x, w) then 1 - a else if e = s(x', w) then a else c e

lemma mem_support_of_mem_edges {V : Type} {H : SimpleGraph V} :
    ∀ {u v : V} (q : H.Walk u v) {a b : V}, s(a, b) ∈ q.edges →
      a ∈ q.support ∧ b ∈ q.support
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons _ rest, a, b, h => by
    simp only [Walk.edges_cons, List.mem_cons] at h
    rcases h with heq | hrest
    · have hp := Sym2.eq_iff.mp heq
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Walk.start_mem_support _, List.mem_cons_of_mem _ rest.start_mem_support⟩
      · exact ⟨List.mem_cons_of_mem _ rest.start_mem_support, Walk.start_mem_support _⟩
    · obtain ⟨ha, hb⟩ := mem_support_of_mem_edges rest hrest
      exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

lemma walk_split_at_mem {V : Type} {H : SimpleGraph V} :
    ∀ {u v : V} (q : H.Walk u v) {x : V}, x ∈ q.support →
      ∃ (q1 : H.Walk u x) (q2 : H.Walk x v), q1.edges ++ q2.edges = q.edges
  | _, _, .nil, x, hx => by
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨Walk.nil, Walk.nil, rfl⟩
  | u, _, .cons hadj rest, x, hx => by
    by_cases hxu : x = u
    · subst hxu
      exact ⟨Walk.nil, Walk.cons hadj rest, rfl⟩
    · simp only [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact False.elim (hxu rfl)
      · obtain ⟨r1, r2, hr⟩ := walk_split_at_mem rest hrest
        exact ⟨Walk.cons hadj r1, r2, by simp [hr]⟩

lemma walk_edges_length {V : Type} {H : SimpleGraph V} :
    ∀ {u v : V} (q : H.Walk u v), q.edges.length = q.length
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by simp [walk_edges_length rest]

lemma cycle_reach_avoiding_edge {V : Type} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {x : V} (hdeg2 : H.degree x = 2)
    {u : V} {p : H.Walk u u} (hp : p.IsCycle) (hx : x ∈ p.support)
    {w : V} (hadj : H.Adj x w) :
    ∃ q : H.Walk w x, s(x, w) ∉ q.edges := by
  obtain ⟨q1, q2, hq12⟩ := walk_split_at_mem p hx
  have hr_perm : List.Perm (q2.append q1).edges p.edges := by
    rw [Walk.edges_append, ← hq12]
    exact List.perm_append_comm
  have hr_nd : (q2.append q1).edges.Nodup := hr_perm.nodup_iff.mpr hp.isTrail.edges_nodup
  have hr_len : 3 ≤ (q2.append q1).length := by
    have hl : (q2.append q1).edges.length = p.edges.length := hr_perm.length_eq
    have h1 := walk_edges_length (q2.append q1)
    have h2 := walk_edges_length p
    have hp3 := hp.three_le_length
    omega
  cases hr : q2.append q1 with
  | nil =>
    rw [hr, Walk.length_nil] at hr_len
    omega
  | @cons x y1 _ h1 r0 =>
    rw [hr] at hr_nd hr_len
    have hr0_len : 2 ≤ r0.length := by
      simp only [Walk.length_cons] at hr_len
      omega
    have hrev_len : 2 ≤ r0.reverse.length := by
      simpa [Walk.length_reverse] using hr0_len
    cases hrev : r0.reverse with
    | nil =>
      rw [hrev, Walk.length_nil] at hrev_len
      omega
    | @cons _ y2 _ h2 r2 =>
      have hr0_eq : r0 = r2.reverse.concat h2.symm := by
        have h := congrArg Walk.reverse hrev
        rw [Walk.reverse_reverse, Walk.reverse_cons] at h
        exact h
      rw [Walk.edges_cons, List.nodup_cons] at hr_nd
      have hne_y1 : s(x, y1) ∉ r0.edges := hr_nd.1
      have hy2_in_r0 : s(y2, x) ∈ r0.edges := by
        rw [hr0_eq, Walk.edges_concat]
        simp
      have hy12_ne : y1 ≠ y2 := by
        intro hEq
        subst hEq
        rw [Sym2.eq_swap] at hne_y1
        exact hne_y1 hy2_in_r0
      have hpair_sub : ({y1, y2} : Finset V) ⊆ H.neighborFinset x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> rw [SimpleGraph.mem_neighborFinset] <;> assumption
      have hpair_eq : ({y1, y2} : Finset V) = H.neighborFinset x := by
        refine Finset.eq_of_subset_of_card_le hpair_sub ?_
        rw [Finset.card_pair hy12_ne, SimpleGraph.card_neighborFinset_eq_degree, hdeg2]
      have hw_mem : w ∈ ({y1, y2} : Finset V) := by
        rw [hpair_eq, SimpleGraph.mem_neighborFinset]
        exact hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
      rcases hw_mem with rfl | rfl
      · exact ⟨r0, hne_y1⟩
      · have hnd_r0 : r0.edges.Nodup := hr_nd.2
        rw [hr0_eq, Walk.edges_concat, List.concat_eq_append, List.nodup_append] at hnd_r0
        refine ⟨r2.concat h1.symm, ?_⟩
        rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
        rintro (hmem | heq)
        · have hmem_rev : s(x, w) ∈ r2.reverse.edges := by
            rw [Walk.edges_reverse]
            exact List.mem_reverse.mpr hmem
          exact hnd_r0.2.2 s(x, w) hmem_rev s(w, x) (by simp) Sym2.eq_swap
        · rcases Sym2.eq_iff.mp heq with ⟨hxy, _⟩ | ⟨_, hwy⟩
          · exact h1.ne hxy
          · exact hy12_ne hwy.symm

private def walk_lift_avoid {V : Type} {H1 H2 : SimpleGraph V}
    {forb1 forb2 : Sym2 V}
    (hadj : ∀ {a b : V}, H1.Adj a b → s(a, b) ≠ forb1 → s(a, b) ≠ forb2 → H2.Adj a b) :
    ∀ {u v : V} (q : H1.Walk u v), forb1 ∉ q.edges → forb2 ∉ q.edges → H2.Walk u v
  | _, _, .nil, _, _ => Walk.nil
  | _, _, .cons h rest, hf1, hf2 => by
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hf1 hf2
    exact Walk.cons (hadj h (Ne.symm hf1.1) (Ne.symm hf2.1))
      (walk_lift_avoid hadj rest hf1.2 hf2.2)

private lemma walk_lift_avoid_edges_mem {V : Type} {H1 H2 : SimpleGraph V}
    {forb1 forb2 : Sym2 V}
    (hadj : ∀ {a b : V}, H1.Adj a b → s(a, b) ≠ forb1 → s(a, b) ≠ forb2 → H2.Adj a b) :
    ∀ {u v : V} (q : H1.Walk u v) (hf1 : forb1 ∉ q.edges) (hf2 : forb2 ∉ q.edges),
      (walk_lift_avoid hadj q hf1 hf2).edges = q.edges
  | _, _, .nil, _, _ => rfl
  | _, _, .cons h rest, hf1, hf2 => by
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hf1 hf2
    show s(_, _) :: (walk_lift_avoid hadj rest hf1.2 hf2.2).edges = s(_, _) :: rest.edges
    congr 1
    exact walk_lift_avoid_edges_mem hadj rest hf1.2 hf2.2

private lemma walk_lift_avoid_support {V : Type} {H1 H2 : SimpleGraph V}
    {forb1 forb2 : Sym2 V}
    (hadj : ∀ {a b : V}, H1.Adj a b → s(a, b) ≠ forb1 → s(a, b) ≠ forb2 → H2.Adj a b) :
    ∀ {u v : V} (q : H1.Walk u v) (hf1 : forb1 ∉ q.edges) (hf2 : forb2 ∉ q.edges),
      (walk_lift_avoid hadj q hf1 hf2).support = q.support
  | _, _, .nil, _, _ => rfl
  | _, _, .cons h rest, hf1, hf2 => by
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hf1 hf2
    show _ :: (walk_lift_avoid hadj rest hf1.2 hf2.2).support = _ :: rest.support
    congr 1
    exact walk_lift_avoid_support hadj rest hf1.2 hf2.2

lemma isCycle_lift_avoid {V : Type} {H1 H2 : SimpleGraph V}
    {forb1 forb2 : Sym2 V}
    (hadj : ∀ {a b : V}, H1.Adj a b → s(a, b) ≠ forb1 → s(a, b) ≠ forb2 → H2.Adj a b) :
    ∀ {u : V} (q : H1.Walk u u), q.IsCycle → (hf1 : forb1 ∉ q.edges) → (hf2 : forb2 ∉ q.edges) →
      (walk_lift_avoid hadj q hf1 hf2).IsCycle := by
  intro u q hq hf1 hf2
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [walk_lift_avoid_edges_mem hadj q hf1 hf2]
    exact hq.isTrail.edges_nodup
  · intro hnil
    have hl : (walk_lift_avoid hadj q hf1 hf2).length = q.length := by
      have h1 := walk_edges_length (walk_lift_avoid hadj q hf1 hf2)
      have h2 := walk_edges_length q
      rw [walk_lift_avoid_edges_mem] at h1
      omega
    have hq3 := hq.three_le_length
    rw [hnil] at hl
    simp at hl
    omega
  · rw [walk_lift_avoid_support hadj q hf1 hf2]
    exact hq.support_nodup

theorem deg2_pin_swap_step {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (_hinj : Function.Injective rank)
    (M : Finset V) (c : Sym2 V → Fin 2)
    (hdeg2 : ∀ i : Fin 2, ∀ v : V, (colorClassV G c i).degree v ≤ 2)
    (hopp : ∀ z : V, z ∉ M → ∀ y1 y2 : V, y1 ≠ y2 →
      y1 ∈ backNbrs G rank z → y2 ∈ backNbrs G rank z → c s(z, y1) ≠ c s(z, y2))
    {x x' w : V} (hxM : x ∈ M) (hx'nM : x' ∉ M)
    (hadj_xw : G.Adj x w) (hadj_wx' : G.Adj w x')
    (hx_deg2 : G.degree x = 2) (hx'_deg2 : G.degree x' = 2)
    (hx_bk2 : (backNbrs G rank x).card = 2) (hx'_bk2 : (backNbrs G rank x').card = 2)
    (hx_cyc : InMonoCycle G c x) :
    ∃ a : Fin 2,
      c s(x, w) = a ∧ c s(w, x') = 1 - a ∧
      (∀ i : Fin 2, ∀ v : V, (colorClassV G (swap2Color c w x x' a) i).degree v ≤ 2) ∧
      (∀ z : V, z ∉ insert x' (M.erase x) → ∀ y1 y2 : V, y1 ≠ y2 →
        y1 ∈ backNbrs G rank z → y2 ∈ backNbrs G rank z →
        swap2Color c w x x' a s(z, y1) ≠ swap2Color c w x x' a s(z, y2)) ∧
      (∀ y : V, y ∈ insert x' (M.erase x) →
        InMonoCycle G (swap2Color c w x x' a) y →
        y ∈ M ∧ y ≠ x ∧ InMonoCycle G c y) := by
  have hx_ne_x' : x ≠ x' := fun h => hx'nM (h ▸ hxM)
  have hx_back_eq : backNbrs G rank x = G.neighborFinset x := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => by
      rw [mem_backNbrs] at hz; exact (SimpleGraph.mem_neighborFinset G x z).mpr hz.1) ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree, hx_deg2, hx_bk2]
  have hx'_back_eq : backNbrs G rank x' = G.neighborFinset x' := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => by
      rw [mem_backNbrs] at hz; exact (SimpleGraph.mem_neighborFinset G x' z).mpr hz.1) ?_
    rw [SimpleGraph.card_neighborFinset_eq_degree, hx'_deg2, hx'_bk2]
  have hwx_back : w ∈ backNbrs G rank x := by
    rw [hx_back_eq, SimpleGraph.mem_neighborFinset]; exact hadj_xw
  have hwx'_back : w ∈ backNbrs G rank x' := by
    rw [hx'_back_eq, SimpleGraph.mem_neighborFinset]; exact hadj_wx'.symm
  obtain ⟨a, u0, p0, hp0, hx_p0⟩ := hx_cyc
  have hdeg_a_x : (colorClassV G c a).degree x = 2 :=
    (cycle_adj_mem_support_of_deg_le_two (hdeg2 a) hp0 hx_p0).1
  have hcol_x_all : ∀ z : V, G.Adj x z → c s(x, z) = a := by
    have hsub : (colorClassV G c a).neighborFinset x ⊆ G.neighborFinset x := by
      intro z hz
      rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz
      exact (SimpleGraph.mem_neighborFinset G x z).mpr hz.1
    have heq : (colorClassV G c a).neighborFinset x = G.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
          hdeg_a_x, hx_deg2])
    intro z hxz
    have hm : z ∈ (colorClassV G c a).neighborFinset x :=
      heq ▸ (SimpleGraph.mem_neighborFinset G x z).mpr hxz
    rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hm
    exact hm.2
  have hcxw : c s(x, w) = a := hcol_x_all w hadj_xw
  have hopp_x' := hopp x' hx'nM
  have hx'_deg_le1 : ∀ j : Fin 2, (colorClassV G c j).degree x' ≤ 1 :=
    colorClass_deg_le_one_of_opp_back2 G rank c hx'_deg2 hx'_bk2 hopp_x'
  have hcx'w : c s(w, x') = 1 - a := by
    by_contra hne
    have hc_lt : (c s(w, x')).val < 2 := (c s(w, x')).isLt
    have ha_lt : a.val < 2 := a.isLt
    have hca : c s(w, x') = a := by fin_cases a <;> omega
    have hadj1 : (colorClassV G c a).Adj x w := (colorClassV_adj _ _ _ _ _).mpr ⟨hadj_xw, hcxw⟩
    have hadj2 : (colorClassV G c a).Adj w x' := (colorClassV_adj _ _ _ _ _).mpr ⟨hadj_wx', hca⟩
    have hreach : (colorClassV G c a).Reachable x x' :=
      ⟨Walk.cons hadj1 (Walk.cons hadj2 Walk.nil)⟩
    have hd2 := (cycle_reachable_mem_support_of_deg_le_two (hdeg2 a) hp0 hx_p0 hreach).2
    have hd1 := hx'_deg_le1 a
    omega
  let c' := swap2Color c w x x' a
  let M' := insert x' (M.erase x)
  have hs_ne : s(x, w) ≠ s(x', w) := by
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hx_ne_x' h1
    · exact hadj_wx'.ne h2
  have hswap_xw : c' s(x, w) = 1 - a := by simp [c', swap2Color]
  have hswap_wx : c' s(w, x) = 1 - a := by rw [Sym2.eq_swap]; exact hswap_xw
  have hswap_x'w : c' s(x', w) = a := by simp [c', swap2Color, hs_ne.symm]
  have hswap_wx' : c' s(w, x') = a := by rw [Sym2.eq_swap]; exact hswap_x'w
  have hswap_eq : ∀ e : Sym2 V, e ≠ s(x, w) → e ≠ s(x', w) → c' e = c e := by
    intro e h1 h2
    simp [c', swap2Color, h1, h2]
  have hdeg_le2' : ∀ i : Fin 2, ∀ v : V, (colorClassV G c' i).degree v ≤ 2 := by
    intro i v
    by_cases hvx : v = x
    · subst hvx
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine le_trans (Finset.card_le_card (fun z hz => by
        rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz
        exact (SimpleGraph.mem_neighborFinset G v z).mpr hz.1)) ?_
      rw [SimpleGraph.card_neighborFinset_eq_degree, hx_deg2]
    · by_cases hvx' : v = x'
      · subst hvx'
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine le_trans (Finset.card_le_card (fun z hz => by
          rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz
          exact (SimpleGraph.mem_neighborFinset G v z).mpr hz.1)) ?_
        rw [SimpleGraph.card_neighborFinset_eq_degree, hx'_deg2]
      · by_cases hvw : v = w
        · rw [hvw, ← SimpleGraph.card_neighborFinset_eq_degree]
          let Sold := (colorClassV G c i).neighborFinset w
          let Snew := (colorClassV G c' i).neighborFinset w
          change Snew.card ≤ 2
          have hS_old_card : Sold.card ≤ 2 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact hdeg2 i w
          have hsame_other : ∀ z : V, z ≠ x → z ≠ x' → (z ∈ Snew ↔ z ∈ Sold) := by
            intro z hzx hzx'
            simp only [Snew, Sold, SimpleGraph.mem_neighborFinset, colorClassV_adj]
            have hne1 : s(w, z) ≠ s(x, w) := by
              intro hEq
              rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hadj_xw.ne h1.symm
              · exact hzx h2
            have hne2 : s(w, z) ≠ s(x', w) := by
              intro hEq
              rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hadj_wx'.ne h1
              · exact hzx' h2
            rw [hswap_eq _ hne1 hne2]
          by_cases hia : i = a
          · subst hia
            have hx_old : x ∈ Sold := by
              rw [SimpleGraph.mem_neighborFinset, colorClassV_adj]
              exact ⟨hadj_xw.symm, by rw [Sym2.eq_swap]; exact hcxw⟩
            have hx'_nold : x' ∉ Sold := by
              intro hm
              rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hm
              have : 1 - i = i := hcx'w.symm.trans hm.2
              fin_cases i <;> omega
            have hSnew_eq : Snew = insert x' (Sold.erase x) := by
              ext z
              by_cases hzx : z = x
              · subst hzx
                simp only [Snew, SimpleGraph.mem_neighborFinset, colorClassV_adj,
                  Finset.mem_insert, Finset.mem_erase, hx_ne_x', ne_eq, not_true_eq_false,
                  false_and, or_false]
                refine ⟨fun ⟨_, hEq⟩ => ?_, fun h => False.elim h⟩
                have : 1 - i = i := hswap_wx.symm.trans hEq
                fin_cases i <;> omega
              · by_cases hzx' : z = x'
                · subst hzx'
                  simp only [Snew, SimpleGraph.mem_neighborFinset, colorClassV_adj,
                    Finset.mem_insert, true_or, iff_true]
                  exact ⟨hadj_wx', hswap_wx'⟩
                · simp only [Finset.mem_insert, hzx', Finset.mem_erase, hzx, ne_eq,
                    not_false_eq_true, true_and, false_or]
                  exact hsame_other z hzx hzx'
            rw [hSnew_eq, Finset.card_insert_of_notMem (by simp [hx'_nold]),
              Finset.card_erase_of_mem hx_old]
            omega
          · have hi1 : i = 1 - a := by
              have hl : i.val < 2 := i.isLt
              have ha' : a.val < 2 := a.isLt
              fin_cases a <;> fin_cases i <;> simp at hia ⊢
            subst hi1
            have hx'_old : x' ∈ Sold := by
              rw [SimpleGraph.mem_neighborFinset, colorClassV_adj]
              exact ⟨hadj_wx', hcx'w⟩
            have hcxw_rev : c s(w, x) = a := by rw [Sym2.eq_swap]; exact hcxw
            have hx_nold : x ∉ Sold := by
              intro hm
              rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hm
              have : a = 1 - a := hcxw_rev.symm.trans hm.2
              fin_cases a <;> omega
            have hSnew_eq : Snew = insert x (Sold.erase x') := by
              ext z
              by_cases hzx' : z = x'
              · subst hzx'
                simp only [Snew, SimpleGraph.mem_neighborFinset, colorClassV_adj,
                  Finset.mem_insert, Finset.mem_erase, hx_ne_x'.symm, ne_eq, not_true_eq_false,
                  false_and, or_false]
                refine ⟨fun ⟨_, hEq⟩ => ?_, fun h => False.elim h⟩
                have : a = 1 - a := hswap_wx'.symm.trans hEq
                fin_cases a <;> omega
              · by_cases hzx : z = x
                · subst hzx
                  simp only [Snew, SimpleGraph.mem_neighborFinset, colorClassV_adj,
                    Finset.mem_insert, true_or, iff_true]
                  exact ⟨hadj_xw.symm, hswap_wx⟩
                · simp only [Finset.mem_insert, hzx, Finset.mem_erase, hzx', ne_eq,
                    not_false_eq_true, true_and, false_or]
                  exact hsame_other z hzx hzx'
            rw [hSnew_eq, Finset.card_insert_of_notMem (by simp [hx_nold]),
              Finset.card_erase_of_mem hx'_old]
            omega
        · have hSnew_eq : (colorClassV G c' i).neighborFinset v =
              (colorClassV G c i).neighborFinset v := by
            ext z
            simp only [SimpleGraph.mem_neighborFinset, colorClassV_adj]
            have hne1 : s(v, z) ≠ s(x, w) := by
              intro hEq
              rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hvx h1
              · exact hvw h1
            have hne2 : s(v, z) ≠ s(x', w) := by
              intro hEq
              rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hvx' h1
              · exact hvw h1
            rw [hswap_eq _ hne1 hne2]
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hSnew_eq,
            SimpleGraph.card_neighborFinset_eq_degree]
          exact hdeg2 i v
  have hopp' : ∀ z : V, z ∉ M' → ∀ y1 y2 : V, y1 ≠ y2 →
      y1 ∈ backNbrs G rank z → y2 ∈ backNbrs G rank z → c' s(z, y1) ≠ c' s(z, y2) := by
    intro z hzM' y1 y2 hne hy1 hy2
    have hzx' : z ≠ x' := fun h => hzM' (Finset.mem_insert.mpr (Or.inl h))
    by_cases hzx : z = x
    · subst hzx
      have hback_pair_eq : ∀ y : V, y ∈ backNbrs G rank z → s(z, y) ≠ s(x', w) := by
        intro y hy hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx_ne_x' h1
        · exact hadj_xw.ne h1
      by_cases hy1w : y1 = w
      · subst hy1w
        have hy2_ne : y2 ≠ y1 := hne.symm
        have hne_s1 : s(z, y2) ≠ s(z, y1) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hy2_ne h2
          · exact ((mem_backNbrs G rank z y1).mp hy1).1.ne h1
        rw [hswap_xw, hswap_eq _ hne_s1 (hback_pair_eq y2 hy2),
          hcol_x_all y2 ((mem_backNbrs G rank z y2).mp hy2).1]
        fin_cases a <;> decide
      · by_cases hy2w : y2 = w
        · subst hy2w
          have hne_s1 : s(z, y1) ≠ s(z, y2) := by
            intro hEq
            rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hy1w h2
            · exact ((mem_backNbrs G rank z y2).mp hy2).1.ne h1
          rw [hswap_xw, hswap_eq _ hne_s1 (hback_pair_eq y1 hy1),
            hcol_x_all y1 ((mem_backNbrs G rank z y1).mp hy1).1]
          fin_cases a <;> decide
        · exfalso
          have hsub : ({w, y1, y2} : Finset V) ⊆ backNbrs G rank z := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl <;> assumption
          have h3 : ({w, y1, y2} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hy1w, hy2w, Ne.symm]), Finset.card_pair hne]
          have hc := Finset.card_le_card hsub
          omega
    · have hzM : z ∉ M := fun hm => hzM' (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hzx, hm⟩)))
      have hr_wx : rank w < rank x := ((mem_backNbrs G rank x w).mp hwx_back).2
      have hr_wx' : rank w < rank x' := ((mem_backNbrs G rank x' w).mp hwx'_back).2
      have hn_edge : ∀ y : V, y ∈ backNbrs G rank z → s(z, y) ≠ s(x, w) ∧ s(z, y) ≠ s(x', w) := by
        intro y hy
        have hlt : rank y < rank z := ((mem_backNbrs G rank z y).mp hy).2
        constructor
        · intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact hzx h1
          · subst h1 h2; omega
        · intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact hzx' h1
          · subst h1 h2; omega
      have h1 := hn_edge y1 hy1
      have h2 := hn_edge y2 hy2
      rw [hswap_eq _ h1.1 h1.2, hswap_eq _ h2.1 h2.2]
      exact hopp z hzM y1 y2 hne hy1 hy2
  have hcyc_shrink : ∀ y : V, y ∈ M' → InMonoCycle G c' y →
      y ∈ M ∧ y ≠ x ∧ InMonoCycle G c y := by
    intro y hyM' hycyc
    rcases hycyc with ⟨i, u, q, hq, hy_supp⟩
    have hdeg_c'_x_a : (colorClassV G c' a).degree x = 1 := by
      have hsub : (colorClassV G c' a).neighborFinset x ⊆ G.neighborFinset x := fun z hz => by
        rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz
        exact (SimpleGraph.mem_neighborFinset G x z).mpr hz.1
      have hnotw : w ∉ (colorClassV G c' a).neighborFinset x := by
        intro hm
        rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hm
        have : 1 - a = a := hswap_xw.symm.trans hm.2
        fin_cases a <;> omega
      have hw_g : w ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x w).mpr hadj_xw
      have hsub_er : (colorClassV G c' a).neighborFinset x ⊆ (G.neighborFinset x).erase w :=
        Finset.subset_erase.mpr ⟨hsub, hnotw⟩
      have hle1 : (colorClassV G c' a).degree x ≤ 1 := by
        have hc := Finset.card_le_card hsub_er
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hw_g,
          SimpleGraph.card_neighborFinset_eq_degree, hx_deg2] at hc
        exact hc
      have hge1 : 1 ≤ (colorClassV G c' a).degree x := by
        obtain ⟨z1, hz1, z2, hz2, hne_z⟩ := Finset.one_lt_card.mp (by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hx_deg2]; decide : 1 < (G.neighborFinset x).card)
        obtain ⟨z, hzg, hzw⟩ : ∃ z ∈ G.neighborFinset x, z ≠ w := by
          by_cases h1 : z1 = w
          · subst h1; exact ⟨z2, hz2, hne_z.symm⟩
          · exact ⟨z1, hz1, h1⟩
        rw [SimpleGraph.mem_neighborFinset] at hzg
        have hne_s1 : s(x, z) ≠ s(x, w) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hzw h2
          · exact hadj_xw.ne h1
        have hne_s2 : s(x, z) ≠ s(x', w) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact hx_ne_x' h1
          · subst h1 h2; exact hadj_xw.ne rfl
        have hm_z : z ∈ (colorClassV G c' a).neighborFinset x := by
          rw [SimpleGraph.mem_neighborFinset, colorClassV_adj]
          exact ⟨hzg, (hswap_eq _ hne_s1 hne_s2).trans (hcol_x_all z hzg)⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨z, hm_z⟩
      omega
    have hdeg_c'_x_opp : (colorClassV G c' (1 - a)).degree x = 1 := by
      have hm_w : w ∈ (colorClassV G c' (1 - a)).neighborFinset x := by
        rw [SimpleGraph.mem_neighborFinset, colorClassV_adj]
        exact ⟨hadj_xw, hswap_xw⟩
      have heq_w : (colorClassV G c' (1 - a)).neighborFinset x = {w} := by
        refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_
        · rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz
          by_contra hzw
          rw [Finset.mem_singleton] at hzw
          have hne1 : s(x, z) ≠ s(x, w) := by
            intro hEq
            rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hzw h2
            · exact hadj_xw.ne h1
          have hne2 : s(x, z) ≠ s(x', w) := by
            intro hEq
            rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact hx_ne_x' h1
            · subst h1 h2; exact hadj_xw.ne rfl
          have hc_eq := (hswap_eq _ hne1 hne2).trans (hcol_x_all z hz.1)
          have : a = 1 - a := hc_eq.symm.trans hz.2
          fin_cases a <;> omega
        · rw [Finset.card_singleton]; exact Finset.card_pos.mpr ⟨w, hm_w⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, heq_w, Finset.card_singleton]
    have hdeg_c'_x'_opp : (colorClassV G c' (1 - a)).degree x' = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz
      by_cases hzw : z = w
      · subst hzw
        have : a = 1 - a := hswap_x'w.symm.trans hz.2
        fin_cases a <;> omega
      · have hne1 : s(x', z) ≠ s(x, w) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hx_ne_x'.symm h1
          · exact hadj_wx'.ne h1.symm
        have hne2 : s(x', z) ≠ s(x', w) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hzw h2
          · exact hadj_wx'.ne h1.symm
        have hcz : c s(x', z) = 1 - a := (hswap_eq _ hne1 hne2).symm.trans hz.2
        have hbw : w ∈ backNbrs G rank x' := hwx'_back
        have hbz : z ∈ backNbrs G rank x' :=
          hx'_back_eq ▸ (SimpleGraph.mem_neighborFinset G x' z).mpr hz.1
        have hopp_wz := hopp_x' z w hzw hbz hbw
        have hcx'w_rev : c s(x', w) = 1 - a := by rw [Sym2.eq_swap]; exact hcx'w
        exact hopp_wz (hcz.trans hcx'w_rev.symm)
    by_cases hia : i = a
    · subst hia
      have hadj_ca : (colorClassV G c i).Adj x w := (colorClassV_adj _ _ _ _ _).mpr ⟨hadj_xw, hcxw⟩
      obtain ⟨rw_x, hrw_edges⟩ := cycle_reach_avoiding_edge hdeg_a_x hp0 hx_p0 hadj_ca
      have hrw_not_x'w : s(x', w) ∉ rw_x.edges := by
        intro hmem
        have hstep : ∀ (a0 b0 : V) (t : (colorClassV G c i).Walk a0 b0),
            ∀ e ∈ t.edges, e = s(x', w) → c s(w, x') = i := by
          intro a0 b0 t e he hEq
          induction t with
          | nil => simp at he
          | @cons p0 q0 r0 hadj rest ih =>
            simp only [Walk.edges_cons, List.mem_cons] at he
            rcases he with rfl | hrest
            · rw [colorClassV_adj] at hadj
              rw [Sym2.eq_swap, ← hEq]
              exact hadj.2
            · exact ih hrest
        have hc_eq := hstep w x rw_x s(x', w) hmem rfl
        have : 1 - i = i := hcx'w.symm.trans hc_eq
        fin_cases i <;> omega
      let rw_x' : (colorClassV G c' i).Walk w x :=
        walk_lift_avoid (fun {a0 b0} h h1 h2 => by
          rw [colorClassV_adj] at h ⊢
          exact ⟨h.1, (hswap_eq s(a0, b0) (by simpa [Sym2.eq_swap] using h1)
            (by simpa [Sym2.eq_swap] using h2)).trans h.2⟩)
          rw_x hrw_edges hrw_not_x'w
      have hnot_x'w_q : s(x', w) ∉ q.edges := by
        intro hmem
        have ⟨_, hw_supp⟩ := mem_support_of_mem_edges q hmem
        have hd2 := (cycle_reachable_mem_support_of_deg_le_two (hdeg_le2' i) hq hw_supp ⟨rw_x'⟩).2
        omega
      have hnot_xw_q : s(x, w) ∉ q.edges := by
        intro hmem
        have ⟨hx_supp, _⟩ := mem_support_of_mem_edges q hmem
        have hd2 := (cycle_adj_mem_support_of_deg_le_two (hdeg_le2' i) hq hx_supp).1
        omega
      let q_old : (colorClassV G c i).Walk u u :=
        walk_lift_avoid (fun {a0 b0} h h1 h2 => by
          rw [colorClassV_adj] at h ⊢
          exact ⟨h.1, (hswap_eq s(a0, b0) h1 h2).symm.trans h.2⟩)
          q hnot_xw_q hnot_x'w_q
      have hq_old_cyc : q_old.IsCycle := isCycle_lift_avoid _ q hq hnot_xw_q hnot_x'w_q
      have hy_old_supp : y ∈ q_old.support := by
        rw [walk_lift_avoid_support]
        exact hy_supp
      have hy_ne_x : y ≠ x := by
        intro hEq; subst hEq
        have hd2 := (cycle_adj_mem_support_of_deg_le_two (hdeg_le2' i) hq hy_supp).1
        omega
      have hy_ne_x' : y ≠ x' := by
        intro hEq; subst hEq
        have hd2 := (cycle_adj_mem_support_of_deg_le_two (hdeg2 i) hq_old_cyc hy_old_supp).1
        have hd1 := hx'_deg_le1 i
        omega
      have hyM : y ∈ M := by
        rcases Finset.mem_insert.mp hyM' with rfl | hm
        · exact False.elim (hy_ne_x' rfl)
        · exact (Finset.mem_erase.mp hm).2
      exact ⟨hyM, hy_ne_x, ⟨i, u, q_old, hq_old_cyc, hy_old_supp⟩⟩
    · have hi1 : i = 1 - a := by
        have hl : i.val < 2 := i.isLt
        have ha' : a.val < 2 := a.isLt
        fin_cases a <;> fin_cases i <;> simp at hia ⊢
      subst hi1
      have hnot_xw_q : s(x, w) ∉ q.edges := by
        intro hmem
        have ⟨hx_supp, _⟩ := mem_support_of_mem_edges q hmem
        have hd2 := (cycle_adj_mem_support_of_deg_le_two (hdeg_le2' (1 - a)) hq hx_supp).1
        omega
      have hnot_x'w_q : s(x', w) ∉ q.edges := by
        intro hmem
        have ⟨hx'_supp, _⟩ := mem_support_of_mem_edges q hmem
        have hd2 := (cycle_adj_mem_support_of_deg_le_two (hdeg_le2' (1 - a)) hq hx'_supp).1
        omega
      let q_old : (colorClassV G c (1 - a)).Walk u u :=
        walk_lift_avoid (fun {a0 b0} h h1 h2 => by
          rw [colorClassV_adj] at h ⊢
          exact ⟨h.1, (hswap_eq s(a0, b0) h1 h2).symm.trans h.2⟩)
          q hnot_xw_q hnot_x'w_q
      have hq_old_cyc : q_old.IsCycle := isCycle_lift_avoid _ q hq hnot_xw_q hnot_x'w_q
      have hy_old_supp : y ∈ q_old.support := by
        rw [walk_lift_avoid_support]
        exact hy_supp
      have hy_ne_x : y ≠ x := by
        intro hEq; subst hEq
        have hd2 := (cycle_adj_mem_support_of_deg_le_two (hdeg_le2' (1 - a)) hq hy_supp).1
        omega
      have hy_ne_x' : y ≠ x' := by
        intro hEq; subst hEq
        have hd2 := (cycle_adj_mem_support_of_deg_le_two (hdeg_le2' (1 - a)) hq hy_supp).1
        omega
      have hyM : y ∈ M := by
        rcases Finset.mem_insert.mp hyM' with rfl | hm
        · exact False.elim (hy_ne_x' rfl)
        · exact (Finset.mem_erase.mp hm).2
      exact ⟨hyM, hy_ne_x, ⟨1 - a, u, q_old, hq_old_cyc, hy_old_supp⟩⟩
  exact ⟨a, hcxw, hcx'w, hdeg_le2', hopp', hcyc_shrink⟩

lemma hasTwoLF_of_deg2_pin_pairs_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (hinj : Function.Injective rank)
    (partner via : V → V) (Avoid : Finset V) :
    ∀ (k : ℕ) (M U : Finset V) (c : Sym2 V → Fin 2),
      U.card = k →
      U ⊆ M →
      (∀ i : Fin 2, ∀ v : V, (colorClassV G c i).degree v ≤ 2) →
      (∀ z : V, z ∉ M → ∀ y1 y2 : V, y1 ≠ y2 →
        y1 ∈ backNbrs G rank z → y2 ∈ backNbrs G rank z → c s(z, y1) ≠ c s(z, y2)) →
      (∀ y ∈ M, InMonoCycle G c y → y ∈ U) →
      (∀ x ∈ U, partner x ∉ M ∧ G.Adj x (via x) ∧ G.Adj (via x) (partner x) ∧
        G.degree x = 2 ∧ G.degree (partner x) = 2 ∧
        (backNbrs G rank x).card = 2 ∧ (backNbrs G rank (partner x)).card = 2 ∧
        partner x ∉ Avoid) →
      (∀ x1 ∈ U, ∀ x2 ∈ U, x1 ≠ x2 → partner x1 ≠ partner x2) →
      (∀ z ∈ Avoid, z ∉ M) →
      ∃ c_fin : Sym2 V → Fin 2, IsLinearColoringV G c_fin ∧
        ∀ z ∈ Avoid, ∀ y1 y2 : V, y1 ≠ y2 →
          y1 ∈ backNbrs G rank z → y2 ∈ backNbrs G rank z →
          c_fin s(z, y1) ≠ c_fin s(z, y2) := by
  intro k
  induction k with
  | zero =>
    intro M U c hk _ hdeg2 hopp hcyc _ _ hAvoid
    have hU_empty : U = ∅ := Finset.card_eq_zero.mp hk
    subst hU_empty
    refine ⟨c, (isLinearColoringV_iff_degree G c).mpr fun i => ⟨?_, hdeg2 i⟩,
      fun z hz => hopp z (hAvoid z hz)⟩
    intro v p hp
    obtain ⟨x, hx_supp, _, hxM⟩ := cycle_max_rank_mem_M_of_opp G rank M hinj c hopp p hp
    exact False.elim (by simpa using hcyc x hxM ⟨i, v, p, hp, hx_supp⟩)
  | succ k ih =>
    intro M U c hk hUM hdeg2 hopp hcyc hU_spec hpartner_inj hAvoid
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxU⟩ := hUne
    have hcard_er : (U.erase x).card = k := by
      have := Finset.card_erase_of_mem hxU
      omega
    obtain ⟨hx'nM, hadj1, hadj2, hdx, hdx', hbx, hbx', hx'nAv⟩ := hU_spec x hxU
    by_cases hxc : InMonoCycle G c x
    · obtain ⟨a, _, _, hdeg2', hopp', hcyc_shrink⟩ :=
        deg2_pin_swap_step G rank hinj M c hdeg2 hopp (hUM hxU) hx'nM hadj1 hadj2 hdx hdx' hbx hbx' hxc
      let M' := insert (partner x) (M.erase x)
      let c' := swap2Color c (via x) x (partner x) a
      refine ih M' (U.erase x) c' hcard_er (fun y hy => by
        rw [Finset.mem_erase] at hy
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hy.1, hUM hy.2⟩)))
        hdeg2' hopp' ?_ ?_ ?_ ?_
      · intro y hyM' hyc'
        obtain ⟨hyM, hy_ne, hyc_old⟩ := hcyc_shrink y hyM' hyc'
        exact Finset.mem_erase.mpr ⟨hy_ne, hcyc y hyM hyc_old⟩
      · intro y hyU'
        rw [Finset.mem_erase] at hyU'
        obtain ⟨hpy_nM, hy1, hy2, hdy, hdy', hby, hby', hyAv⟩ := hU_spec y hyU'.2
        have hpy_nM' : partner y ∉ M' := by
          intro hm
          rcases Finset.mem_insert.mp hm with heq | hm2
          · exact hpartner_inj y hyU'.2 x hxU hyU'.1 heq
          · exact hpy_nM (Finset.mem_erase.mp hm2).2
        exact ⟨hpy_nM', hy1, hy2, hdy, hdy', hby, hby', hyAv⟩
      · intro x1 hx1 x2 hx2 hne
        exact hpartner_inj x1 (Finset.mem_erase.mp hx1).2 x2 (Finset.mem_erase.mp hx2).2 hne
      · intro z hz hm
        rcases Finset.mem_insert.mp hm with rfl | hm2
        · exact hx'nAv hz
        · exact hAvoid z hz (Finset.mem_erase.mp hm2).2
    · refine ih M (U.erase x) c hcard_er (Finset.Subset.trans (Finset.erase_subset x U) hUM)
        hdeg2 hopp ?_ (fun y hy => hU_spec y (Finset.mem_erase.mp hy).2)
        (fun x1 hx1 x2 hx2 hne => hpartner_inj x1 (Finset.mem_erase.mp hx1).2 x2 (Finset.mem_erase.mp hx2).2 hne)
        hAvoid
      intro y hyM hyc
      have hyU : y ∈ U := hcyc y hyM hyc
      have hne : y ≠ x := fun h => hxc (h ▸ hyc)
      exact Finset.mem_erase.mpr ⟨hne, hyU⟩

theorem hasTwoLF_of_deg2_pin_pairs {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (hinj : Function.Injective rank)
    (M : Finset V) (c : Sym2 V → Fin 2)
    (partner via : V → V) (Avoid : Finset V)
    (hdeg2 : ∀ i : Fin 2, ∀ v : V, (colorClassV G c i).degree v ≤ 2)
    (hopp : ∀ z : V, z ∉ M → ∀ y1 y2 : V, y1 ≠ y2 →
      y1 ∈ backNbrs G rank z → y2 ∈ backNbrs G rank z → c s(z, y1) ≠ c s(z, y2))
    (hM_spec : ∀ x ∈ M, partner x ∉ M ∧ G.Adj x (via x) ∧ G.Adj (via x) (partner x) ∧
      G.degree x = 2 ∧ G.degree (partner x) = 2 ∧
      (backNbrs G rank x).card = 2 ∧ (backNbrs G rank (partner x)).card = 2 ∧
      partner x ∉ Avoid)
    (hpartner_inj : ∀ x1 ∈ M, ∀ x2 ∈ M, x1 ≠ x2 → partner x1 ≠ partner x2)
    (hAvoid : ∀ z ∈ Avoid, z ∉ M) :
    ∃ c_fin : Sym2 V → Fin 2, IsLinearColoringV G c_fin ∧
      ∀ z ∈ Avoid, ∀ y1 y2 : V, y1 ≠ y2 →
        y1 ∈ backNbrs G rank z → y2 ∈ backNbrs G rank z →
        c_fin s(z, y1) ≠ c_fin s(z, y2) :=
  hasTwoLF_of_deg2_pin_pairs_aux G rank hinj partner via Avoid M.card M M c rfl Finset.Subset.rfl
    hdeg2 hopp (fun _ h _ => h) hM_spec hpartner_inj hAvoid

end Deg2PinSwap

section MultiBadDeg2Wmax

def IsBadCompList {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E1 : List (SEdge V)) : Prop :=
  E1 ≠ [] ∧ (∀ w : V, InE E1 w → G.degree w = 4 ∧ sdeg E1 w % 2 = 0) ∧ symCount E1 % 2 = 1

def Deg2PairBadCompAvoiding {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) (Avoid : Finset V) : Prop :=
  ∀ u : V, InE (mkSLList G rank) u → IsBadCompList G (compOf (mkSLList G rank) u) →
    ∃ w x1 x2 : V, x1 ≠ x2 ∧ x1 ∉ Avoid ∧ x2 ∉ Avoid ∧
      InE (compOf (mkSLList G rank) u) w ∧ G.Adj w x1 ∧ G.Adj w x2 ∧
      G.degree x1 = 2 ∧ G.degree x2 = 2 ∧
      (backNbrs G rank x1).card = 2 ∧ (backNbrs G rank x2).card = 2 ∧
      (∃ e1 ∈ compOf (mkSLList G rank) u, e1.owner = x1) ∧
      (∃ e2 ∈ compOf (mkSLList G rank) u, e2.owner = x2)

def Deg2PairBadComp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) : Prop :=
  Deg2PairBadCompAvoiding G rank ∅

def Deg2WmaxBadComp {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ) : Prop :=
  ∀ u : V, InE (mkSLList G rank) u → IsBadCompList G (compOf (mkSLList G rank) u) →
    ∃ w x1 x2 : V, x1 ≠ x2 ∧
      InE (compOf (mkSLList G rank) u) w ∧
      rank w = compMaxRank rank (compOf (mkSLList G rank) u) ∧
      G.Adj w x1 ∧ rank w < rank x1 ∧
      G.Adj w x2 ∧ rank w < rank x2 ∧
      G.degree x1 = 2 ∧ G.degree x2 = 2

lemma not_inE_mkSLList_of_deg2_back2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hinj : Function.Injective rank) (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    {x : V} (hx2 : G.degree x = 2) (hb2 : (backNbrs G rank x).card = 2) :
    ¬ InE (mkSLList G rank) x := by
  intro hin
  have hspos := (inE_iff_sdeg_pos (mkSLList G rank) x).mp hin
  have hsd0 := sdeg_mkSLList_of_back2 G rank hinj hback x hb2
  omega

lemma fwd_of_wmax_spec {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    {u0 wmax x : V} (hwK : InE (compOf (mkSLList G rank) u0) wmax)
    (hwsMax : rank wmax = compMaxRank rank (compOf (mkSLList G rank) u0))
    (hadj : G.Adj wmax x) (hrlt : rank wmax < rank x) :
    (backNbrs G rank x).card = 2 ∧
    ¬ InE (compOf (mkSLList G rank) u0) x ∧
    ∃ e ∈ compOf (mkSLList G rank) u0,
      e.owner = x ∧ e.isSym = false ∧ (e.u = wmax ∨ e.v = wmax) := by
  let K := compOf (mkSLList G rank) u0
  have hx_notK : ¬ InE K x := by
    intro hxK
    have hle := rank_le_compMaxRank rank hxK
    rw [← hwsMax] at hle
    omega
  have hbw : wmax ∈ backNbrs G rank x := (mem_backNbrs G rank x wmax).mpr ⟨hadj.symm, hrlt⟩
  have hx_bk2 : (backNbrs G rank x).card = 2 := by
    have hpos : 1 ≤ (backNbrs G rank x).card := Finset.card_pos.mpr ⟨wmax, hbw⟩
    have hle2 := hback x
    by_contra hne2
    have h1 : (backNbrs G rank x).card = 1 := by omega
    obtain ⟨ex, hex, _, _, _, hsym1, _⟩ := mkSLList_edge_of_backNbr G rank hback hbw
    have hpair1 := (hsym1 h1).2
    have hexK : ex ∈ K := by
      refine mem_compOf_of_inE_endpoint (mkSLList G rank) u0 hex ?_
      rcases hpair1 with ⟨_, hv⟩ | ⟨_, hu⟩
      · rw [hv]; exact Or.inr hwK
      · rw [hu]; exact Or.inl hwK
    have hxK : InE K x := by
      rcases hpair1 with ⟨hu, _⟩ | ⟨hv, _⟩
      · exact ⟨ex, hexK, Or.inl hu⟩
      · exact ⟨ex, hexK, Or.inr hv⟩
    exact hx_notK hxK
  obtain ⟨ex, hex, hown, _, hor, _, hf2⟩ := mkSLList_edge_of_backNbr G rank hback hbw
  have hexK : ex ∈ K := by
    refine mem_compOf_of_inE_endpoint (mkSLList G rank) u0 hex ?_
    rcases hor with hu | hv
    · rw [hu]; exact Or.inl hwK
    · rw [hv]; exact Or.inr hwK
  exact ⟨hx_bk2, hx_notK, ⟨ex, hexK, hown, hf2 hx_bk2, hor⟩⟩

theorem badComp_wmax_two_fwd_eplus_out {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hinj : Function.Injective rank) (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    {u0 : V} (hu0 : InE (mkSLList G rank) u0)
    (hbad : IsBadCompList G (compOf (mkSLList G rank) u0)) :
    ∃ wmax x1 x2 : V, x1 ≠ x2 ∧
      InE (compOf (mkSLList G rank) u0) wmax ∧
      rank wmax = compMaxRank rank (compOf (mkSLList G rank) u0) ∧
      rank x1 < rank x2 ∧
      G.Adj wmax x1 ∧ rank wmax < rank x1 ∧ (backNbrs G rank x1).card = 2 ∧
      ¬ InE (compOf (mkSLList G rank) u0) x1 ∧
      (∃ e1 ∈ compOf (mkSLList G rank) u0, e1.owner = x1 ∧ e1.isSym = false ∧ (e1.u = wmax ∨ e1.v = wmax)) ∧
      G.Adj wmax x2 ∧ rank wmax < rank x2 ∧ (backNbrs G rank x2).card = 2 ∧
      ¬ InE (compOf (mkSLList G rank) u0) x2 ∧
      (∃ e2 ∈ compOf (mkSLList G rank) u0, e2.owner = x2 ∧ e2.isSym = false ∧ (e2.u = wmax ∨ e2.v = wmax)) := by
  let K := compOf (mkSLList G rank) u0
  have hu0K : InE K u0 := by
    rcases hu0 with ⟨e, he, hor⟩
    have hr : SReach (mkSLList G rank) u0 e.u := by
      rcases hor with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
    exact ⟨e, by simp [K, compOf, he, hr], hor⟩
  obtain ⟨wmax, hwK, hwsMax⟩ := exists_maxRank_vertex rank ⟨u0, hu0K⟩
  have hw_deg4 : G.degree wmax = 4 := (hbad.2.1 wmax hwK).1
  let fwd : Finset V := (G.neighborFinset wmax).filter (fun z => rank wmax < rank z)
  have hfwd_ge2 : 2 ≤ fwd.card := by
    have hunion : G.neighborFinset wmax = backNbrs G rank wmax ∪ fwd := by
      ext z
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, mem_backNbrs, fwd, Finset.mem_filter]
      constructor
      · intro hadj
        have hne : rank z ≠ rank wmax := fun h => hadj.ne' (hinj h)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hadj, hlt⟩
        · exact Or.inr ⟨hadj, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint (backNbrs G rank wmax) fwd := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [mem_backNbrs] at hz1
      simp only [fwd, Finset.mem_filter] at hz2
      omega
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree, hw_deg4] at hcard
    have hb := hback wmax
    omega
  obtain ⟨a1, ha1, a2, ha2, hne_a⟩ := Finset.one_lt_card.mp (by omega : 1 < fwd.card)
  simp only [fwd, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at ha1 ha2
  obtain ⟨ha1_bk, ha1_nK, ha1_e⟩ := fwd_of_wmax_spec G rank hback hwK hwsMax ha1.1 ha1.2
  obtain ⟨ha2_bk, ha2_nK, ha2_e⟩ := fwd_of_wmax_spec G rank hback hwK hwsMax ha2.1 ha2.2
  have hr_ne : rank a1 ≠ rank a2 := fun h => hne_a (hinj h)
  rcases Nat.lt_or_gt_of_ne hr_ne with h12 | h21
  · exact ⟨wmax, a1, a2, hne_a, hwK, hwsMax, h12, ha1.1, ha1.2, ha1_bk, ha1_nK, ha1_e,
      ha2.1, ha2.2, ha2_bk, ha2_nK, ha2_e⟩
  · exact ⟨wmax, a2, a1, hne_a.symm, hwK, hwsMax, h21, ha2.1, ha2.2, ha2_bk, ha2_nK, ha2_e,
      ha1.1, ha1.2, ha1_bk, ha1_nK, ha1_e⟩

theorem deg2_pair_bad_comp_of_wmax {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    (hwmax : Deg2WmaxBadComp G rank) :
    Deg2PairBadComp G rank := by
  intro u hu hbad
  obtain ⟨w, x1, x2, hne, hwK, hwr, ha1, hl1, ha2, hl2, hd1, hd2⟩ := hwmax u hu hbad
  obtain ⟨hb1, _, e1, he1K, ho1, _⟩ := fwd_of_wmax_spec G rank hback hwK hwr ha1 hl1
  obtain ⟨hb2, _, e2, he2K, ho2, _⟩ := fwd_of_wmax_spec G rank hback hwK hwr ha2 hl2
  exact ⟨w, x1, x2, hne, by simp, by simp, hwK, ha1, ha2, hd1, hd2, hb1, hb2,
    ⟨e1, he1K, ho1⟩, ⟨e2, he2K, ho2⟩⟩

private lemma deg2_pair_bad_comp_initial_coloring_aux {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (hinj : Function.Injective rank)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    (hΔ : ∀ v : V, G.degree v ≤ 4)
    (Avoid : Finset V) (hbad : Deg2PairBadCompAvoiding G rank Avoid) :
    ∀ (k : ℕ) (E_rem : List (SEdge V)),
      E_rem.length ≤ k →
      (∃ q : SEdge V → Bool, E_rem = (mkSLList G rank).filter q) →
      (∀ e ∈ mkSLList G rank, InE E_rem e.u ∨ InE E_rem e.v → e ∈ E_rem) →
      ∃ (M : Finset V) (partner via : V → V) (C : List (CSEdge V)),
        (∀ x ∈ M, ∃ e ∈ E_rem, e.owner = x) ∧
        (∀ x ∈ M, ∃ e ∈ E_rem, e.owner = partner x) ∧
        IsColoredOf C (E_rem.map (flipSym M)) ∧
        (∀ w : V, (-1 ≤ sbal C w ∧ sbal C w ≤ 1) ∨ (G.degree w < 4 ∧ -2 ≤ sbal C w ∧ sbal C w ≤ 2)) ∧
        (∀ x ∈ M, partner x ∉ M ∧ G.Adj x (via x) ∧ G.Adj (via x) (partner x) ∧
          G.degree x = 2 ∧ G.degree (partner x) = 2 ∧
          (backNbrs G rank x).card = 2 ∧ (backNbrs G rank (partner x)).card = 2 ∧
          partner x ∉ Avoid) ∧
        (∀ x1 ∈ M, ∀ x2 ∈ M, x1 ≠ x2 → partner x1 ≠ partner x2) ∧
        (∀ z ∈ Avoid, z ∉ M) ∧
        (∀ x ∈ M, ∀ want : Bool, cntCol C x want = 0) := by
  intro k
  induction k with
  | zero =>
    intro E_rem hlen _ _
    have hnil : E_rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨∅, id, id, [], by simp, by simp, IsSEdgeReorient.refl [],
      fun _ => Or.inl (by simp), by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    intro E_rem hlen ⟨q, hEq_filt⟩ hclosed
    by_cases hnil : E_rem = []
    · subst hnil
      exact ⟨∅, id, id, [], by simp, by simp, IsSEdgeReorient.refl [],
        fun _ => Or.inl (by simp), by simp, by simp, by simp, by simp⟩
    · let E_all := mkSLList G rank
      have hnd_all : (E_all.map SEdge.owner).Nodup := by
        dsimp only [E_all]; rw [map_owner_mkSLList]; exact mkLList_nodup_fst G rank hback
      have hnd_rem : (E_rem.map SEdge.owner).Nodup := by
        rw [hEq_filt]; exact hnd_all.sublist ((List.filter_sublist).map SEdge.owner)
      have hsub_all : ∀ e ∈ E_rem, e ∈ E_all := by
        intro e he; rw [hEq_filt, List.mem_filter] at he; exact he.1
      obtain ⟨e0, he0_mem⟩ := List.exists_mem_of_ne_nil E_rem hnil
      let p1 : SEdge V → Bool := fun e => @decide (SReach E_rem e0.u e.u) (Classical.propDecidable _)
      let E1 := compOf E_rem e0.u
      let E2 := E_rem.filter (fun e => !p1 e)
      have hperm : List.Perm (E1 ++ E2) E_rem := perm_of_filter p1 E_rem
      have hE1_char : ∀ {e : SEdge V}, e ∈ E1 ↔ e ∈ E_rem ∧ SReach E_rem e0.u e.u := by
        intro e; simp [E1, compOf]
      have hE2_char : ∀ {e : SEdge V}, e ∈ E2 ↔ e ∈ E_rem ∧ ¬ SReach E_rem e0.u e.u := by
        intro e; simp [E2, p1]
      have hdisj_reach : ∀ {e : SEdge V} {w : V}, e ∈ E_rem → (e.u = w ∨ e.v = w) →
          (SReach E_rem e0.u e.u ↔ SReach E_rem e0.u w) := by
        intro e w he hor
        rcases hor with hu | hv
        · rw [hu]
        · constructor
          · intro h; rw [← hv]; exact Relation.ReflTransGen.tail h ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
          · intro h; rw [← hv] at h; exact Relation.ReflTransGen.tail h ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
      have hdisj_vert : ∀ w : V, InE E1 w → InE E2 w → False := by
        rintro w ⟨e1, he1, hor1⟩ ⟨e2, he2, hor2⟩
        rw [hE1_char] at he1; rw [hE2_char] at he2
        exact he2.2 ((hdisj_reach he2.1 hor2).mpr ((hdisj_reach he1.1 hor1).mp he1.2))
      have he0_E1 : e0 ∈ E1 := hE1_char.mpr ⟨he0_mem, Relation.ReflTransGen.refl⟩
      have hE2_lt : E2.length ≤ k := by
        have hsum : E1.length + E2.length = E_rem.length := by
          simpa [List.length_append] using hperm.length_eq
        have h1_pos : 0 < E1.length := List.length_pos_of_mem he0_E1
        omega
      have hconn1 : SConnected E1 := by
        intro a b ⟨ea, hea, hora⟩ ⟨eb, heb, horb⟩
        rw [hE1_char] at hea heb
        have ha : SReach E_rem e0.u a := (hdisj_reach hea.1 hora).mp hea.2
        have hb : SReach E_rem e0.u b := (hdisj_reach heb.1 horb).mp heb.2
        have hstay : ∀ {x y : V}, SReach E_rem x y → SReach E_rem e0.u x → SReach E1 x y := by
          intro x y hr hx
          induction hr using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | @head a' b' hab _ ihs =>
            rcases hab with ⟨e, he, hor⟩
            have ha_e : SReach E_rem e0.u e.u := by
              rcases hor with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact hx
              · exact (hdisj_reach he (Or.inr rfl)).mpr hx
            have hb' : SReach E_rem e0.u b' := Relation.ReflTransGen.tail hx ⟨e, he, hor⟩
            exact Relation.ReflTransGen.head ⟨e, hE1_char.mpr ⟨he, ha_e⟩, hor⟩ (ihs hb')
        exact Relation.ReflTransGen.trans (sReach_symm (hstay ha Relation.ReflTransGen.refl))
          (hstay hb Relation.ReflTransGen.refl)
      have he0_in_rem : InE E_rem e0.u := ⟨e0, he0_mem, Or.inl rfl⟩
      have he0_in_all : InE E_all e0.u := ⟨e0, hsub_all e0 he0_mem, Or.inl rfl⟩
      have hE1_all : E1 = compOf E_all e0.u := compOf_filter_eq hEq_filt hclosed he0_in_rem
      have hE2_filt : ∃ q2 : SEdge V → Bool, E2 = E_all.filter q2 := by
        dsimp only [E2]; rw [hEq_filt, list_filter_filter_eq]; exact ⟨_, rfl⟩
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
      obtain ⟨M2, p2, v2, C2, hM2_1, hM2_2, hC2_col, hC2_bal, hM2_sp, hM2_inj, hM2_av, _⟩ :=
        ih E2 hE2_lt hE2_filt hE2_closed
      have hM2_not_E1 : ∀ x ∈ M2, ∀ e ∈ E1, e.owner ≠ x := by
        intro x hx e he1 ho
        obtain ⟨e2, he2, ho2⟩ := hM2_1 x hx
        have heq := eq_of_nodup_map SEdge.owner hnd_rem (hE1_char.mp he1).1 (hE2_char.mp he2).1 (ho.trans ho2.symm)
        rw [heq] at he1
        exact (hE2_char.mp he2).2 (hE1_char.mp he1).2
      have hP2_not_E1 : ∀ x ∈ M2, ∀ e ∈ E1, e.owner ≠ p2 x := by
        intro x hx e he1 ho
        obtain ⟨e2, he2, ho2⟩ := hM2_2 x hx
        have heq := eq_of_nodup_map SEdge.owner hnd_rem (hE1_char.mp he1).1 (hE2_char.mp he2).1 (ho.trans ho2.symm)
        rw [heq] at he1
        exact (hE2_char.mp he2).2 (hE1_char.mp he1).2
      by_cases hgood : (∃ w : V, InE E1 w ∧ G.degree w < 4) ∨ (∃ w : V, sdeg E1 w % 2 = 1) ∨ symCount E1 % 2 = 0
      · obtain ⟨C1, hC1_col, hC1_bal⟩ := exists_signed_balance_connected (fun w => G.degree w < 4) E1 hconn1 hgood
        have hE1_map : E1.map (flipSym M2) = E1 :=
          map_flipSym_eq_self M2 E1 (fun e he hm => hM2_not_E1 e.owner hm e he rfl)
        refine ⟨M2, p2, v2, C1 ++ C2,
          fun x hx => let ⟨e, he, ho⟩ := hM2_1 x hx; ⟨e, (hE2_char.mp he).1, ho⟩,
          fun x hx => let ⟨e, he, ho⟩ := hM2_2 x hx; ⟨e, (hE2_char.mp he).1, ho⟩,
          ?_, ?_, hM2_sp, hM2_inj, hM2_av, ?_⟩
        · have hre_perm : List.Perm ((E1 ++ E2).map (flipSym M2)) (E_rem.map (flipSym M2)) :=
            List.Perm.map _ hperm
          have hre_perm' : IsSEdgeReorient (E1.map (flipSym M2) ++ E2.map (flipSym M2)) (E_rem.map (flipSym M2)) := by
            rw [← List.map_append]; exact List.Perm.map _ hre_perm
          have h1' : IsColoredOf C1 (E1.map (flipSym M2)) := by rw [hE1_map]; exact hC1_col
          unfold IsColoredOf
          rw [List.map_append]
          exact (h1'.append hC2_col).trans hre_perm'
        · intro w
          rw [sbal_append]
          have hs1 : ¬ InE E1 w → sbal C1 w = 0 := fun h => (cdeg_zero_of_not_inE hC1_col h).2.1
          have hs2 : ¬ InE E2 w → sbal C2 w = 0 := fun h =>
            (cdeg_zero_of_not_inE hC2_col ((inE_map_flipSym M2 E2 w).not.mpr h)).2.1
          by_cases hw1 : InE E1 w
          · rw [hs2 (fun hw2 => hdisj_vert w hw1 hw2), add_zero]; exact hC1_bal w
          · rw [hs1 hw1, zero_add]; exact hC2_bal w
        · intro x hx want
          have hsp := hM2_sp x hx
          have hnin_all : ¬ InE E_all x :=
            not_inE_mkSLList_of_deg2_back2 G rank hinj hback hsp.2.2.2.1 hsp.2.2.2.2.2.1
          have hnin1 : ¬ InE E1 x := fun ⟨e, he, ho⟩ => hnin_all ⟨e, hsub_all e (hE1_char.mp he).1, ho⟩
          have hnin2 : ¬ InE E2 x := fun ⟨e, he, ho⟩ => hnin_all ⟨e, hsub_all e (hE2_char.mp he).1, ho⟩
          rw [cntCol_append, (cdeg_zero_of_not_inE hC1_col hnin1).2.2 want,
            (cdeg_zero_of_not_inE hC2_col ((inE_map_flipSym M2 E2 x).not.mpr hnin2)).2.2 want]
      · have hbad1 : IsBadCompList G E1 := by
          refine ⟨fun hnil1 => by rw [hnil1] at he0_E1; simp at he0_E1, fun w hw => ?_, ?_⟩
          · have hle4 := hΔ w
            have hn4 : ¬ G.degree w < 4 := fun h => hgood (Or.inl ⟨w, hw, h⟩)
            have hne1 : sdeg E1 w % 2 ≠ 1 := fun h => hgood (Or.inr (Or.inl ⟨w, h⟩))
            exact ⟨by omega, by omega⟩
          · by_contra hev
            exact hgood (Or.inr (Or.inr (by omega)))
        have hbad1_all : IsBadCompList G (compOf E_all e0.u) := hE1_all ▸ hbad1
        obtain ⟨w, x1, x2, hne12, hx1nAv, hx2nAv, hwK, hadj1, hadj2, hd1, hd2, hb1, hb2, he1K, he2K⟩ :=
          hbad e0.u he0_in_all hbad1_all
        rw [← hE1_all] at hwK he1K he2K
        rcases he1K with ⟨e1, he1, ho1⟩
        rcases he2K with ⟨e2, he2, ho2⟩
        have hx1_not_M2 : x1 ∉ M2 := fun hx => hM2_not_E1 x1 hx e1 he1 ho1
        have hx2_not_M2 : x2 ∉ M2 := fun hx => hM2_not_E1 x2 hx e2 he2 ho2
        have hnodup1 : (E1.map SEdge.owner).Nodup := hnd_rem.sublist (List.filter_sublist.map SEdge.owner)
        have he1_sym : e1.isSym = false :=
          mkSLList_back2_isSym_false G rank hback (hsub_all e1 (hE1_char.mp he1).1) (by rw [ho1]; exact hb1)
        have hsym_even : symCount (E1.map (flipSym {x1})) % 2 = 0 := by
          have hff : ∀ e ∈ E1, e.owner ∈ ({x1} : Finset V) → e.isSym = false := by
            intro e he hm
            rw [Finset.mem_singleton] at hm
            rw [eq_of_nodup_map SEdge.owner hnodup1 he he1 (hm.trans ho1.symm)]
            exact he1_sym
          rw [symCount_map_flipSym {x1} E1 hff]
          have hperm_e1 : List.Perm (E1.filter (fun e => decide (e.owner ∈ ({x1} : Finset V)))) [e1] := by
            refine List.perm_of_nodup_nodup_toFinset_eq ((List.Nodup.of_map SEdge.owner hnodup1).filter _) (by simp) ?_
            ext e
            simp only [List.mem_toFinset, List.mem_filter, Finset.mem_singleton, decide_eq_true_eq, List.mem_singleton]
            constructor
            · rintro ⟨he, ho⟩; exact eq_of_nodup_map SEdge.owner hnodup1 he he1 (ho.trans ho1.symm)
            · rintro rfl; exact ⟨he1, ho1⟩
          have hlen1 : (E1.filter (fun e => decide (e.owner ∈ ({x1} : Finset V)))).length = 1 := by
            rw [hperm_e1.length_eq]; rfl
          rw [hlen1]
          have hodd := hbad1.2.2
          omega
        obtain ⟨C1, hC1_col, hC1_bal⟩ := exists_signed_balance_connected (fun w => G.degree w < 4)
          (E1.map (flipSym {x1})) ((sConnected_map_flipSym {x1} E1).mpr hconn1) (Or.inr (Or.inr hsym_even))
        let M := insert x1 M2
        let partner : V → V := fun y => if y = x1 then x2 else p2 y
        let via : V → V := fun y => if y = x1 then w else v2 y
        have hE1_map : E1.map (flipSym M) = E1.map (flipSym {x1}) := by
          refine map_flipSym_congr M {x1} E1 fun e he => ?_
          simp only [M, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | hm)
            · rfl
            · exact False.elim (hM2_not_E1 e.owner hm e he rfl)
          · exact fun h => Or.inl h
        have hE2_map : E2.map (flipSym M) = E2.map (flipSym M2) := by
          refine map_flipSym_congr M M2 E2 fun e he => ?_
          simp only [M, Finset.mem_insert]
          constructor
          · rintro (rfl | hm)
            · exfalso
              have heq := eq_of_nodup_map SEdge.owner hnd_rem (hE2_char.mp he).1 (hE1_char.mp he1).1 ho1.symm
              rw [heq] at he
              exact (hE2_char.mp he).2 (hE1_char.mp he1).2
            · exact hm
          · exact fun h => Or.inr h
        refine ⟨M, partner, via, C1 ++ C2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact ⟨e1, (hE1_char.mp he1).1, ho1⟩
          · obtain ⟨e, he, ho⟩ := hM2_1 x hx2; exact ⟨e, (hE2_char.mp he).1, ho⟩
        · intro x hx
          dsimp only [partner]
          by_cases hx1 : x = x1
          · simp only [hx1, ↓reduceIte]; exact ⟨e2, (hE1_char.mp he2).1, ho2⟩
          · simp only [hx1, ↓reduceIte]
            have hx2 : x ∈ M2 := by
              rcases Finset.mem_insert.mp hx with rfl | hm
              · exact False.elim (hx1 rfl)
              · exact hm
            obtain ⟨e, he, ho⟩ := hM2_2 x hx2; exact ⟨e, (hE2_char.mp he).1, ho⟩
        · have hre_perm : List.Perm ((E1 ++ E2).map (flipSym M)) (E_rem.map (flipSym M)) :=
            List.Perm.map _ hperm
          have hre_perm' : IsSEdgeReorient (E1.map (flipSym M) ++ E2.map (flipSym M)) (E_rem.map (flipSym M)) := by
            rw [← List.map_append]; exact List.Perm.map _ hre_perm
          have h1' : IsColoredOf C1 (E1.map (flipSym M)) := by rw [hE1_map]; exact hC1_col
          have h2' : IsColoredOf C2 (E2.map (flipSym M)) := by rw [hE2_map]; exact hC2_col
          unfold IsColoredOf
          rw [List.map_append]
          exact (h1'.append h2').trans hre_perm'
        · intro z
          rw [sbal_append]
          have hs1 : ¬ InE E1 z → sbal C1 z = 0 := fun h =>
            (cdeg_zero_of_not_inE hC1_col ((inE_map_flipSym {x1} E1 z).not.mpr h)).2.1
          have hs2 : ¬ InE E2 z → sbal C2 z = 0 := fun h =>
            (cdeg_zero_of_not_inE hC2_col ((inE_map_flipSym M2 E2 z).not.mpr h)).2.1
          by_cases hz1 : InE E1 z
          · rw [hs2 (fun hz2 => hdisj_vert z hz1 hz2), add_zero]; exact hC1_bal z
          · rw [hs1 hz1, zero_add]; exact hC2_bal z
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · have hpx : partner x = x2 := if_pos rfl
            have hvx : via x = w := if_pos rfl
            rw [hpx, hvx]
            refine ⟨fun h => ?_, hadj1.symm, hadj2, hd1, hd2, hb1, hb2, hx2nAv⟩
            simp only [M, Finset.mem_insert] at h
            rcases h with heq | hm
            · exact hne12 heq.symm
            · exact hx2_not_M2 hm
          · have hx_ne : x ≠ x1 := fun h => hx1_not_M2 (h ▸ hx2)
            have hsp := hM2_sp x hx2
            have hp_ne : p2 x ≠ x1 := fun h => by
              obtain ⟨ex, hex, hox⟩ := hM2_2 x hx2
              have heq := eq_of_nodup_map SEdge.owner hnd_rem (hE2_char.mp hex).1 (hE1_char.mp he1).1
                (hox.trans (h.trans ho1.symm))
              rw [heq] at hex
              exact (hE2_char.mp hex).2 (hE1_char.mp he1).2
            have hpx : partner x = p2 x := if_neg hx_ne
            have hvx : via x = v2 x := if_neg hx_ne
            rw [hpx, hvx]
            refine ⟨fun h => ?_, hsp.2⟩
            simp only [M, Finset.mem_insert] at h
            rcases h with h1 | h2
            · exact hp_ne h1
            · exact hsp.1 h2
        · intro a ha b hb hne
          by_cases ha1 : a = x1 <;> by_cases hb1' : b = x1
          · exfalso; exact hne (ha1.trans hb1'.symm)
          · subst ha1
            have hb2' : b ∈ M2 := by
              rcases Finset.mem_insert.mp hb with rfl | hm
              · exact False.elim (hb1' rfl)
              · exact hm
            simp only [partner, ↓reduceIte, hb1']
            intro hEq
            obtain ⟨eb, heb, hob⟩ := hM2_2 b hb2'
            have heq := eq_of_nodup_map SEdge.owner hnd_rem (hE2_char.mp heb).1 (hE1_char.mp he2).1
              (hob.trans (hEq.symm.trans ho2.symm))
            rw [heq] at heb
            exact (hE2_char.mp heb).2 (hE1_char.mp he2).2
          · subst hb1'
            have ha2' : a ∈ M2 := by
              rcases Finset.mem_insert.mp ha with rfl | hm
              · exact False.elim (ha1 rfl)
              · exact hm
            simp only [partner, ha1, ↓reduceIte]
            intro hEq
            obtain ⟨ea, hea, hoa⟩ := hM2_2 a ha2'
            have heq := eq_of_nodup_map SEdge.owner hnd_rem (hE2_char.mp hea).1 (hE1_char.mp he2).1
              (hoa.trans (hEq.trans ho2.symm))
            rw [heq] at hea
            exact (hE2_char.mp hea).2 (hE1_char.mp he2).2
          · have ha2' : a ∈ M2 := by
              rcases Finset.mem_insert.mp ha with rfl | hm
              · exact False.elim (ha1 rfl)
              · exact hm
            have hb2' : b ∈ M2 := by
              rcases Finset.mem_insert.mp hb with rfl | hm
              · exact False.elim (hb1' rfl)
              · exact hm
            simp only [partner, ha1, hb1', ↓reduceIte]
            exact hM2_inj a ha2' b hb2' hne
        · intro z hz hm
          rcases Finset.mem_insert.mp hm with rfl | hm2
          · exact hx1nAv hz
          · exact hM2_av z hz hm2
        · intro x hx want
          have hnin_all : ¬ InE E_all x := by
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · exact not_inE_mkSLList_of_deg2_back2 G rank hinj hback hd1 hb1
            · have hsp := hM2_sp x hx2
              exact not_inE_mkSLList_of_deg2_back2 G rank hinj hback hsp.2.2.2.1 hsp.2.2.2.2.2.1
          have hnin1 : ¬ InE E1 x := fun ⟨e, he, ho⟩ => hnin_all ⟨e, hsub_all e (hE1_char.mp he).1, ho⟩
          have hnin2 : ¬ InE E2 x := fun ⟨e, he, ho⟩ => hnin_all ⟨e, hsub_all e (hE2_char.mp he).1, ho⟩
          rw [cntCol_append, (cdeg_zero_of_not_inE hC1_col ((inE_map_flipSym {x1} E1 x).not.mpr hnin1)).2.2 want,
            (cdeg_zero_of_not_inE hC2_col ((inE_map_flipSym M2 E2 x).not.mpr hnin2)).2.2 want]

theorem deg2_pair_bad_comp_bichrom_avoiding_V {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (_hdeg : IsDegenerateV G 2) (hΔ : G.maxDegree ≤ 4)
    (rank : V → ℕ) (hinj : Function.Injective rank)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    (Avoid : Finset V) (hbad : Deg2PairBadCompAvoiding G rank Avoid) :
    ∃ c_fin : Sym2 V → Fin 2, IsLinearColoringV G c_fin ∧
      ∀ z ∈ Avoid, ∀ y1 y2 : V, y1 ≠ y2 →
        y1 ∈ backNbrs G rank z → y2 ∈ backNbrs G rank z →
        c_fin s(z, y1) ≠ c_fin s(z, y2) := by
  obtain ⟨M, partner, via, C, _, _, hcol, hbal, hM_sp, hpartner_inj, hAv, hcnt⟩ :=
    deg2_pair_bad_comp_initial_coloring_aux G rank hinj hback (fun v => (G.degree_le_maxDegree v).trans hΔ)
      Avoid hbad (mkSLList G rank).length (mkSLList G rank) le_rfl ⟨fun _ => true, by simp⟩
      (fun e he _ => he)
  have hndSL : (((mkSLList G rank).map (flipSym M)).map SEdge.owner).Nodup := by
    rw [List.map_map]
    change ((mkSLList G rank).map SEdge.owner).Nodup
    rw [map_owner_mkSLList]
    exact mkLList_nodup_fst G rank hback
  have hndC : (C.map CSEdge.owner).Nodup := IsColoredOf.nodup_owner hcol hndSL
  let c := sColor C rank
  have hdeg2 : ∀ i : Fin 2, ∀ v : V, (colorClassV G c i).degree v ≤ 2 :=
    sColor_degree_le_two_pin G rank M hinj hback (fun v => (G.degree_le_maxDegree v).trans hΔ) hcol
      (fun x hx => (hM_sp x hx).2.2.2.2.2.1) (fun w _ => hbal w)
      (fun ce _ hcm => hcnt ce.owner hcm ce.cu)
  have hopp : ∀ z : V, z ∉ M → ∀ y1 y2 : V, y1 ≠ y2 →
      y1 ∈ backNbrs G rank z → y2 ∈ backNbrs G rank z → c s(z, y1) ≠ c s(z, y2) :=
    fun z hzM y1 y2 hne hy1 hy2 =>
      sColor_opp_of_backNbrs_off_M G rank M hback hcol hndC hzM hne hy1 hy2
  exact hasTwoLF_of_deg2_pin_pairs G rank hinj M c partner via Avoid hdeg2 hopp hM_sp hpartner_inj hAv

theorem deg2_pair_bad_comp_hasTwoLF_V {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : IsDegenerateV G 2) (hΔ : G.maxDegree ≤ 4)
    (rank : V → ℕ) (hinj : Function.Injective rank)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    (hbad : Deg2PairBadComp G rank) :
    HasTwoLF G := by
  obtain ⟨c_fin, hlin, _⟩ := deg2_pair_bad_comp_bichrom_avoiding_V G hdeg hΔ rank hinj hback ∅ hbad
  exact ⟨c_fin, hlin⟩

theorem min_ce_G12_no_deg2_pair_bad_avoiding {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmin : IsMinCounterexample G)
    {p w v1 v2 : V}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) :
    ¬ ∃ rank : {x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} //
        x ∈ ({x : {y : V // y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)} → ℕ,
      Function.Injective rank ∧
      (∀ x, (backNbrs ((G.induce ({y : V | y ≠ v2} : Set V)).induce
          ({x : {y : V | y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank x).card ≤ 2) ∧
      (((backNbrs ((G.induce ({y : V | y ≠ v2} : Set V)).induce
            ({x : {y : V | y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank
              ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩).card = 2 ∧
        Deg2PairBadCompAvoiding ((G.induce ({y : V | y ≠ v2} : Set V)).induce
            ({x : {y : V | y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank
              {⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩}) ∨
       ((backNbrs ((G.induce ({y : V | y ≠ v2} : Set V)).induce
            ({x : {y : V | y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank
              ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩).card = 2 ∧
        Deg2PairBadCompAvoiding ((G.induce ({y : V | y ≠ v2} : Set V)).induce
            ({x : {y : V | y ∈ ({y : V | y ≠ v2} : Set V)} | x ≠ ⟨v1, h12⟩} : Set _)) rank
              {⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩})) := by
  rintro ⟨rank, hinj, hback, hcase⟩
  let S1 := ({y : V | y ≠ v2} : Set V)
  let V1 := {y : V // y ∈ S1}
  let G1 := G.induce S1
  let v1_1 : V1 := ⟨v1, h12⟩
  let S12 : Set V1 := {x : V1 | x ≠ v1_1}
  let V12 := {x : V1 // x ∈ S12}
  let G12 := G1.induce S12
  let p12 : V12 := ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
  let w12 : V12 := ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩
  have hdeg12 : IsDegenerateV G12 2 :=
    isDegenerateV_induce G1 (isDegenerateV_induce G hmin.1 S1) S12
  have hmax12 : G12.maxDegree ≤ 4 :=
    (maxDegree_induce_le G1 S12).trans ((maxDegree_induce_le G S1).trans hmin.2.1)
  have hp12 : G12.degree p12 = 2 := degree_induce2_eq_two G h12 hpv1 hpv2 hp4
  have hw12 : G12.degree w12 = 2 := degree_induce2_eq_two G h12 hwv1 hwv2 hw4
  rcases hcase with ⟨hbp, hbad_p⟩ | ⟨hbw, hbad_w⟩
  · obtain ⟨c12, hc12, hopp_p⟩ :=
      deg2_pair_bad_comp_bichrom_avoiding_V G12 hdeg12 hmax12 rank hinj hback {p12} hbad_p
    obtain ⟨a, ha_p, _⟩ := twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
    have hp_le1 := colorClass_deg_le_one_of_opp_back2 G12 rank c12 hp12 hbp (hopp_p p12 (by simp)) a
    rw [ha_p] at hp_le1
    omega
  · obtain ⟨c12, hc12, hopp_w⟩ :=
      deg2_pair_bad_comp_bichrom_avoiding_V G12 hdeg12 hmax12 rank hinj hback {w12} hbad_w
    obtain ⟨a, _, ha_w⟩ := twinC4_forced_same_mono hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw c12 hc12
    have hw_le1 := colorClass_deg_le_one_of_opp_back2 G12 rank c12 hw12 hbw (hopp_w w12 (by simp)) a
    rw [ha_w] at hw_le1
    omega

end MultiBadDeg2Wmax

section WmaxTwoPinDichotomy

def swapEdge1 {V : Type} [DecidableEq V] (wmax : V) (c : CSEdge V) : CSEdge V :=
  if c.u = wmax then ⟨c.owner, wmax, c.v, false, !c.cu⟩
  else ⟨c.owner, wmax, c.u, false, !c.cu⟩

def swapEdge2 {V : Type} [DecidableEq V] (wmax : V) (c : CSEdge V) : CSEdge V :=
  if c.u = wmax then ⟨c.owner, wmax, c.v, true, !c.cu⟩
  else ⟨c.owner, wmax, c.u, true, !c.cv⟩

def swapC12 {V : Type} [DecidableEq V] (C : List (CSEdge V)) (x1 x2 wmax : V) : List (CSEdge V) :=
  C.map (fun c =>
    if c.owner = x1 then swapEdge1 wmax c
    else if c.owner = x2 then swapEdge2 wmax c
    else c)

def ownerSubgraph {V : Type} (G : SimpleGraph V) (rank : V → ℕ) (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ((rank b < rank a ∧ a ∈ S) ∨ (rank a < rank b ∧ b ∈ S))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

instance ownerSubgraph_decidableRel {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (S : Finset V) : DecidableRel (ownerSubgraph G rank S).Adj :=
  fun a b => inferInstanceAs (Decidable (G.Adj a b ∧ ((rank b < rank a ∧ a ∈ S) ∨ (rank a < rank b ∧ b ∈ S))))

private lemma ownerSubgraph_le {V : Type} (G : SimpleGraph V) (rank : V → ℕ) (S : Finset V) :
    ownerSubgraph G rank S ≤ G := fun _ _ h => h.1

private lemma fin2_ne_sub (a : Fin 2) : 1 - a ≠ a := by fin_cases a <;> decide

private lemma fin2_eq_sub_of_ne {i a : Fin 2} (h : i ≠ a) : i = 1 - a := by
  fin_cases a <;> fin_cases i <;> simp_all

private lemma swapEdge1_prop {V : Type} [DecidableEq V] (wmax : V) (c : CSEdge V)
    (hsym : c.isSym = true) (hinc : c.u = wmax ∨ c.v = wmax) (hne : c.u ≠ c.v) :
    let c' := swapEdge1 wmax c
    let u1 := if c.u = wmax then c.v else c.u
    c'.owner = c.owner ∧ c'.isSym = false ∧ c'.u = wmax ∧ c'.v = u1 ∧
    s(c'.u, c'.v) = s(c.u, c.v) ∧
    (∀ v : V,
      ((if c'.u = v then boolSign c'.cu else 0) + (if c'.v = v then boolSign c'.cv else 0)) -
      ((if c.u = v then boolSign c.cu else 0) + (if c.v = v then boolSign c.cv else 0)) =
      if v = wmax then -2 * boolSign c.cu else 0) := by
  dsimp only
  have hcv : c.cv = c.cu := by simp [CSEdge.cv, hsym]
  by_cases hu : c.u = wmax
  · have hvw : c.v ≠ wmax := fun h => hne (hu.trans h.symm)
    have hsw : swapEdge1 wmax c = ⟨c.owner, wmax, c.v, false, !c.cu⟩ := by
      simp [swapEdge1, hu]
    rw [hsw]
    refine ⟨rfl, rfl, rfl, by simp [hu], by rw [hu], fun v => ?_⟩
    have hcv' : (⟨c.owner, wmax, c.v, false, !c.cu⟩ : CSEdge V).cv = c.cu := by
      simp [CSEdge.cv]
    simp only [hcv', hcv]
    by_cases hvw' : v = wmax
    · subst hvw'
      simp only [↓reduceIte, hu, boolSign_not]
      omega
    · have hnwv : wmax ≠ v := fun h => hvw' h.symm
      by_cases hvc : v = c.v
      · subst hvc
        simp only [hnwv, hu, hvw', ↓reduceIte]
        omega
      · have hcvne : c.v ≠ v := fun h => hvc h.symm
        simp only [hnwv, hu, hvw', hcvne, ↓reduceIte]
        omega
  · have hv : c.v = wmax := by rcases hinc with h | h; exact False.elim (hu h); exact h
    have hsw : swapEdge1 wmax c = ⟨c.owner, wmax, c.u, false, !c.cu⟩ := by
      simp [swapEdge1, hu]
    rw [hsw]
    refine ⟨rfl, rfl, rfl, by simp [hu], by rw [hv, Sym2.eq_swap], fun v => ?_⟩
    have hcv' : (⟨c.owner, wmax, c.u, false, !c.cu⟩ : CSEdge V).cv = c.cu := by
      simp [CSEdge.cv]
    simp only [hcv', hcv]
    by_cases hvw' : v = wmax
    · subst hvw'
      simp only [↓reduceIte, hu, hv, boolSign_not]
      omega
    · have hnwv : wmax ≠ v := fun h => hvw' h.symm
      by_cases hvc : v = c.u
      · subst hvc
        simp only [hnwv, hv, hvw', ↓reduceIte]
        omega
      · have hcune : c.u ≠ v := fun h => hvc h.symm
        simp only [hnwv, hv, hvw', hcune, ↓reduceIte]
        omega

private lemma swapEdge2_prop {V : Type} [DecidableEq V] (wmax : V) (c : CSEdge V)
    (hsym : c.isSym = false) (hinc : c.u = wmax ∨ c.v = wmax) (hne : c.u ≠ c.v) :
    let c' := swapEdge2 wmax c
    let u2 := if c.u = wmax then c.v else c.u
    let col2 := if c.u = wmax then c.cu else c.cv
    c'.owner = c.owner ∧ c'.isSym = true ∧ c'.u = wmax ∧ c'.v = u2 ∧
    c'.cu = !col2 ∧
    s(c'.u, c'.v) = s(c.u, c.v) ∧
    (∀ v : V,
      ((if c'.u = v then boolSign c'.cu else 0) + (if c'.v = v then boolSign c'.cv else 0)) -
      ((if c.u = v then boolSign c.cu else 0) + (if c.v = v then boolSign c.cv else 0)) =
      if v = wmax then -2 * boolSign col2 else 0) := by
  dsimp only
  have hcv : c.cv = !c.cu := by simp [CSEdge.cv, hsym]
  by_cases hu : c.u = wmax
  · have hvw : c.v ≠ wmax := fun h => hne (hu.trans h.symm)
    have hsw : swapEdge2 wmax c = ⟨c.owner, wmax, c.v, true, !c.cu⟩ := by
      simp [swapEdge2, hu]
    rw [hsw]
    refine ⟨rfl, rfl, rfl, by simp [hu], by simp [hu], by rw [hu], fun v => ?_⟩
    have hcv' : (⟨c.owner, wmax, c.v, true, !c.cu⟩ : CSEdge V).cv = !c.cu := by
      simp [CSEdge.cv]
    simp only [hcv', hcv, hu, ↓reduceIte]
    by_cases hvw' : v = wmax
    · subst hvw'
      simp only [↓reduceIte, boolSign_not]
      omega
    · have hnwv : wmax ≠ v := fun h => hvw' h.symm
      by_cases hvc : v = c.v
      · subst hvc
        simp only [hnwv, hvw', ↓reduceIte]
        omega
      · have hcvne : c.v ≠ v := fun h => hvc h.symm
        simp only [hnwv, hvw', hcvne, ↓reduceIte]
        omega
  · have hv : c.v = wmax := by rcases hinc with h | h; exact False.elim (hu h); exact h
    have hsw : swapEdge2 wmax c = ⟨c.owner, wmax, c.u, true, !c.cv⟩ := by
      simp [swapEdge2, hu]
    rw [hsw]
    refine ⟨rfl, rfl, rfl, by simp [hu], by simp [hu], by rw [hv, Sym2.eq_swap], fun v => ?_⟩
    have hcv' : (⟨c.owner, wmax, c.u, true, !c.cv⟩ : CSEdge V).cv = !c.cv := by
      simp [CSEdge.cv]
    simp only [hcv', hu, ↓reduceIte]
    have hcu_not : c.cu = !c.cv := by simp [hcv]
    by_cases hvw' : v = wmax
    · subst hvw'
      simp only [↓reduceIte, hu, hv, boolSign_not]
      omega
    · have hnwv : wmax ≠ v := fun h => hvw' h.symm
      by_cases hvc : v = c.u
      · subst hvc
        simp only [hnwv, hv, hvw', ↓reduceIte, hcu_not]
        omega
      · have hcune : c.u ≠ v := fun h => hvc h.symm
        simp only [hnwv, hv, hvw', hcune, ↓reduceIte]
        omega

lemma swapC12_map_owner {V : Type} [DecidableEq V] (C : List (CSEdge V)) (x1 x2 wmax : V) :
    (swapC12 C x1 x2 wmax).map CSEdge.owner = C.map CSEdge.owner := by
  induction C with
  | nil => simp [swapC12]
  | cons c rest ih =>
    simp only [swapC12, List.map_cons] at ih ⊢
    rw [ih]
    congr 1
    dsimp only [swapEdge1, swapEdge2]
    repeat (split <;> try rfl)

theorem wmax_two_pin_swap_sbal {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (C1 : List (CSEdge V)) (rank : V → ℕ)
    (hnd : (C1.map CSEdge.owner).Nodup)
    {x1 x2 wmax : V} (hne12 : x1 ≠ x2)
    {c1 c2 : CSEdge V} (hc1 : c1 ∈ C1) (hc2 : c2 ∈ C1)
    (ho1 : c1.owner = x1) (ho2 : c2.owner = x2)
    (hs1 : c1.isSym = true) (hs2 : c2.isSym = false)
    (hinc1 : c1.u = wmax ∨ c1.v = wmax) (hinc2 : c2.u = wmax ∨ c2.v = wmax)
    (hne_c1 : c1.u ≠ c1.v) (hne_c2 : c2.u ≠ c2.v)
    (hopp_w : c1.cu = !(if c2.u = wmax then c2.cu else c2.cv))
    (hbk2_cov : ∀ y : V, G.Adj x2 y → rank y < rank x2 →
      y = wmax ∨ y = (if c2.u = wmax then c2.v else c2.u)) :
    let C2 := swapC12 C1 x1 x2 wmax
    (∀ v : V, sbal C2 v = sbal C1 v) ∧
    (C2.map CSEdge.owner).Nodup ∧
    (∀ a b : V, G.Adj a b → s(a, b) ≠ s(x1, wmax) → s(a, b) ≠ s(x2, wmax) →
      sColor C2 rank s(a, b) = sColor C1 rank s(a, b)) := by
  have hsbal_gen : ∀ (L : List (CSEdge V)), (L.map CSEdge.owner).Nodup →
      (∀ c ∈ L, c.owner = x1 → c = c1) → (∀ c ∈ L, c.owner = x2 → c = c2) →
      ∀ v : V, sbal (swapC12 L x1 x2 wmax) v = sbal L v +
        (if x1 ∈ L.map CSEdge.owner then (if v = wmax then -2 * boolSign c1.cu else 0) else 0) +
        (if x2 ∈ L.map CSEdge.owner then
          (if v = wmax then -2 * boolSign (if c2.u = wmax then c2.cu else c2.cv) else 0) else 0) := by
    intro L hndL hL1 hL2 v
    induction L with
    | nil => simp [swapC12]
    | cons c rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hndL
      have ih_r := ih hndL.2 (fun d hd => hL1 d (List.mem_cons_of_mem c hd))
        (fun d hd => hL2 d (List.mem_cons_of_mem c hd))
      simp only [swapC12, List.map_cons, sbal_cons] at ih_r ⊢
      by_cases hco1 : c.owner = x1
      · have hce1 : c = c1 := hL1 c List.mem_cons_self hco1
        rw [hce1]
        have hx1_not : x1 ∉ rest.map CSEdge.owner := hco1 ▸ hndL.1
        have hco2 : c1.owner ≠ x2 := fun h => hne12 (ho1.symm.trans h)
        have hd1 := (swapEdge1_prop wmax c1 hs1 hinc1 hne_c1).2.2.2.2.2 v
        simp only [ho1, ↓reduceIte, List.mem_cons, true_or, hx1_not] at ih_r ⊢
        by_cases hx2_rest : x2 ∈ rest.map CSEdge.owner
        · have hx2_ne : x2 ≠ x1 := hne12.symm
          simp only [hx2_rest, hx2_ne, false_or, ↓reduceIte] at ih_r ⊢; omega
        · have hx2_ne : x2 ≠ x1 := hne12.symm
          simp only [hx2_rest, hx2_ne, false_or, ↓reduceIte] at ih_r ⊢; omega
      · by_cases hco2 : c.owner = x2
        · have hce2 : c = c2 := hL2 c List.mem_cons_self hco2
          rw [hce2]
          have hx2_not : x2 ∉ rest.map CSEdge.owner := hco2 ▸ hndL.1
          have hne21 : x2 ≠ x1 := hne12.symm
          have hd2 := (swapEdge2_prop wmax c2 hs2 hinc2 hne_c2).2.2.2.2.2.2 v
          simp only [ho2, hne21, ↓reduceIte, List.mem_cons, true_or, hx2_not] at ih_r ⊢
          by_cases hx1_rest : x1 ∈ rest.map CSEdge.owner
          · simp only [hx1_rest, hne12, false_or, ↓reduceIte] at ih_r ⊢; omega
          · simp only [hx1_rest, hne12, false_or, ↓reduceIte] at ih_r ⊢; omega
        · have hx1_ne : x1 ≠ c.owner := fun h => hco1 h.symm
          have hx2_ne : x2 ≠ c.owner := fun h => hco2 h.symm
          simp only [hco1, hco2, ↓reduceIte, List.mem_cons, hx1_ne, hx2_ne, false_or] at ih_r ⊢
          omega
  have hsbal_eq : ∀ v : V, sbal (swapC12 C1 x1 x2 wmax) v = sbal C1 v := by
    intro v
    have h1 := hsbal_gen C1 hnd
      (fun c hc ho => eq_of_nodup_map CSEdge.owner hnd hc hc1 (ho.trans ho1.symm))
      (fun c hc ho => eq_of_nodup_map CSEdge.owner hnd hc hc2 (ho.trans ho2.symm)) v
    have hx1_mem : x1 ∈ C1.map CSEdge.owner := ho1 ▸ List.mem_map_of_mem hc1
    have hx2_mem : x2 ∈ C1.map CSEdge.owner := ho2 ▸ List.mem_map_of_mem hc2
    simp only [hx1_mem, hx2_mem, ↓reduceIte] at h1
    by_cases hvw : v = wmax
    · rw [hvw]
      simp only [hvw, ↓reduceIte, hopp_w] at h1
      have hb : ∀ b : Bool, (-2 : ℤ) * boolSign (!b) + (-2 : ℤ) * boolSign b = 0 := by
        intro b; cases b <;> decide
      rw [Int.add_assoc, hb] at h1
      simpa using h1
    · simp only [hvw, ↓reduceIte] at h1
      omega
  have hnd2 : ((swapC12 C1 x1 x2 wmax).map CSEdge.owner).Nodup := by
    rw [swapC12_map_owner]; exact hnd
  have hfind : ∀ (L : List (CSEdge V)) (z : V), z ≠ x1 → z ≠ x2 →
      (swapC12 L x1 x2 wmax).find? (fun p => decide (p.owner = z)) =
        L.find? (fun p => decide (p.owner = z)) := by
    intro L z hzx1 hzx2
    induction L with
    | nil => simp [swapC12]
    | cons c rest ih =>
      simp only [swapC12, List.map_cons, List.find?_cons]
      have ho_sw : (if c.owner = x1 then swapEdge1 wmax c else if c.owner = x2 then swapEdge2 wmax c else c).owner = c.owner := by
        dsimp only [swapEdge1, swapEdge2]
        repeat (split <;> try rfl)
      rw [ho_sw]
      by_cases hcz : c.owner = z
      · simp only [hcz, decide_true, hzx1, ↓reduceIte, hzx2]
      · simp only [hcz, decide_false]
        exact ih
  have hfind_c1 : (swapC12 C1 x1 x2 wmax).find? (fun p => decide (p.owner = x1)) = some (swapEdge1 wmax c1) := by
    have hs1_in : swapEdge1 wmax c1 ∈ swapC12 C1 x1 x2 wmax := by
      rw [swapC12, List.mem_map]
      exact ⟨c1, hc1, by simp [ho1]⟩
    have ho_s1 : (swapEdge1 wmax c1).owner = x1 := (swapEdge1_prop wmax c1 hs1 hinc1 hne_c1).1.trans ho1
    simpa [ho_s1] using find_cowner_eq_some (swapC12 C1 x1 x2 wmax) (swapEdge1 wmax c1) hnd2 hs1_in
  have hfind_c2 : (swapC12 C1 x1 x2 wmax).find? (fun p => decide (p.owner = x2)) = some (swapEdge2 wmax c2) := by
    have hs2_in : swapEdge2 wmax c2 ∈ swapC12 C1 x1 x2 wmax := by
      rw [swapC12, List.mem_map]
      exact ⟨c2, hc2, by simp [ho2, hne12.symm]⟩
    have ho_s2 : (swapEdge2 wmax c2).owner = x2 := (swapEdge2_prop wmax c2 hs2 hinc2 hne_c2).1.trans ho2
    simpa [ho_s2] using find_cowner_eq_some (swapC12 C1 x1 x2 wmax) (swapEdge2 wmax c2) hnd2 hs2_in
  have hfind_old1 : C1.find? (fun p => decide (p.owner = x1)) = some c1 := by
    rw [← ho1]; exact find_cowner_eq_some C1 c1 hnd hc1
  have hfind_old2 : C1.find? (fun p => decide (p.owner = x2)) = some c2 := by
    rw [← ho2]; exact find_cowner_eq_some C1 c2 hnd hc2
  have hdir_eq : ∀ a b : V, G.Adj a b → rank b < rank a →
      s(a, b) ≠ s(x1, wmax) → s(a, b) ≠ s(x2, wmax) →
      dirSColor (swapC12 C1 x1 x2 wmax) a b = dirSColor C1 a b := by
    intro a b hadj hlt h1 h2
    unfold dirSColor
    by_cases hax1 : a = x1
    · subst hax1
      rw [hfind_c1, hfind_old1]
      dsimp only
      have hsp := swapEdge1_prop wmax c1 hs1 hinc1 hne_c1
      have hbw : b ≠ wmax := fun h => h1 (by rw [h])
      rw [hsp.2.2.1, if_neg (Ne.symm hbw)]
      have hcv1 : c1.cv = c1.cu := by simp [CSEdge.cv, hs1]
      have hcv1' : (swapEdge1 wmax c1).cv = c1.cu := by
        simp [CSEdge.cv, hsp.2.1]; dsimp only [swapEdge1]; split <;> simp
      by_cases hcu : c1.u = b
      · rw [if_pos hcu, hcv1']
      · rw [if_neg hcu, hcv1, hcv1']
    · by_cases hax2 : a = x2
      · subst hax2
        rw [hfind_c2, hfind_old2]
        dsimp only
        have hsp := swapEdge2_prop wmax c2 hs2 hinc2 hne_c2
        have hbw : b ≠ wmax := fun h => h2 (by rw [h])
        have hbu2 : b = (if c2.u = wmax then c2.v else c2.u) :=
          (hbk2_cov b hadj hlt).resolve_left hbw
        rw [hsp.2.2.1, if_neg (Ne.symm hbw)]
        have hcv2 : c2.cv = !c2.cu := by simp [CSEdge.cv, hs2]
        have hcv2' : (swapEdge2 wmax c2).cv = (swapEdge2 wmax c2).cu := by simp [CSEdge.cv, hsp.2.1]
        rw [hcv2', hsp.2.2.2.2.1]
        by_cases hcu2 : c2.u = wmax
        · simp only [hcu2, ↓reduceIte] at hbu2 ⊢
          rw [if_neg (Ne.symm hbw), hcv2]
        · simp only [hcu2, ↓reduceIte] at hbu2 ⊢
          rw [if_pos hbu2.symm, hcv2, Bool.not_not]
      · rw [hfind C1 a hax1 hax2]
  refine ⟨hsbal_eq, hnd2, fun a b hadj h1 h2 => ?_⟩
  by_cases hba : rank b < rank a
  · rw [sColor_lt _ rank hba, sColor_lt _ rank hba]
    exact hdir_eq a b hadj hba h1 h2
  · by_cases hab : rank a < rank b
    · rw [Sym2.eq_swap] at h1 h2 ⊢
      rw [sColor_lt _ rank hab, sColor_lt _ rank hab]
      exact hdir_eq b a hadj.symm hab h1 h2
    · simp [sColor, hba, hab]

private lemma fwd_colorClass_card_le_cntCol {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rank : V → ℕ)
    (_hinj : Function.Injective rank) (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    (M : Finset V) {C : List (CSEdge V)}
    (hcol : IsColoredOf C ((mkSLList G rank).map (flipSym M)))
    (hndC_own : (C.map CSEdge.owner).Nodup)
    (i : Fin 2) (w : V) :
    (((colorClassV G (sColor C rank) i).neighborFinset w).filter (fun z => rank w < rank z)).card ≤
      cntCol C w (decide (i = 1)) := by
  let c := sColor C rank
  let want : Bool := decide (i = 1)
  have hndC : C.Nodup := List.Nodup.of_map CSEdge.owner hndC_own
  have hneC : ∀ ce ∈ C, ce.u ≠ ce.v := by
    have hno := hcol.no_self (fun e he => by
      rw [List.mem_map] at he
      rcases he with ⟨e0, he0, rfl⟩
      exact mkSLList_no_self G rank hback e0 he0)
    intro ce hce
    exact hno ce.toSEdge (List.mem_map_of_mem hce)
  let C_want : Finset (CSEdge V) :=
    (C.filter (fun ce => decide ((ce.u = w ∧ ce.cu = want) ∨ (ce.v = w ∧ ce.cv = want)))).toFinset
  have hCwant_card : C_want.card = cntCol C w want :=
    list_toFinset_card_of_nodup (hndC.filter _)
  have boolToFin2_eq : ∀ (b : Bool) (j : Fin 2), boolToFin2 b = j ↔ b = decide (j = 1) := by
    intro b j
    cases b <;> fin_cases j <;> decide
  let S_fwd : Finset V := ((colorClassV G c i).neighborFinset w).filter (fun z => rank w < rank z)
  have hz_mem : ∀ z ∈ S_fwd, ∃ ce : CSEdge V, ce ∈ C_want ∧ ce.owner = z := by
    intro z hz
    simp only [S_fwd, Finset.mem_filter, SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz
    have hbz : w ∈ backNbrs G rank z := (mem_backNbrs G rank z w).mpr ⟨hz.1.1.symm, hz.2⟩
    obtain ⟨ce, hceC, hown, hne_ce, hbr⟩ := cedge_spec_of_flipSym G rank M hback hcol hbz
    have hwb : ce.u = w ∨ ce.v = w := by
      rcases hbr with (⟨_, hset, _⟩ | ⟨_, hset, _⟩) | ⟨hset, _⟩
      · have hmw : w ∈ ({ce.v} : Finset V) := hset ▸ hbz
        simp only [Finset.mem_singleton] at hmw; exact Or.inr hmw.symm
      · have hmw : w ∈ ({ce.u} : Finset V) := hset ▸ hbz
        simp only [Finset.mem_singleton] at hmw; exact Or.inl hmw.symm
      · have hmw : w ∈ ({ce.u, ce.v} : Finset V) := hset ▸ hbz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmw; exact hmw.imp Eq.symm Eq.symm
    have hc_eq : dirSColor C z w = i := by
      have hs : c s(z, w) = i := by simpa [c, Sym2.eq_swap] using hz.1.2
      simpa [c, sColor_lt C rank hz.2] using hs
    have hc_find : C.find? (fun p => decide (p.owner = z)) = some ce := by
      rw [← hown]; exact find_cowner_eq_some C ce hndC_own hceC
    unfold dirSColor at hc_eq
    rw [hc_find] at hc_eq
    dsimp only at hc_eq
    rw [boolToFin2_eq] at hc_eq
    have hmatch : (ce.u = w ∧ ce.cu = want) ∨ (ce.v = w ∧ ce.cv = want) := by
      rcases hwb with hu | hv
      · simp only [hu, ↓reduceIte] at hc_eq; exact Or.inl ⟨hu, hc_eq⟩
      · have hne_uw : ce.u ≠ w := fun h => hne_ce (h.trans hv.symm)
        simp only [hne_uw, ↓reduceIte] at hc_eq; exact Or.inr ⟨hv, hc_eq⟩
    refine ⟨ce, ?_, hown⟩
    simp only [C_want, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨hceC, hmatch⟩
  let phi : V → CSEdge V := fun z =>
    if hz : z ∈ S_fwd then Classical.choose (hz_mem z hz) else ⟨w, w, w, false, false⟩
  have hle : S_fwd.card ≤ C_want.card := by
    refine Finset.card_le_card_of_injOn phi ?_ ?_
    · intro z hz
      rw [Finset.mem_coe] at hz ⊢
      simp only [phi, hz, ↓reduceDIte]
      exact (Classical.choose_spec (hz_mem z hz)).1
    · intro z1 hz1 z2 hz2 hEq
      rw [Finset.mem_coe] at hz1 hz2
      simp only [phi, hz1, hz2, ↓reduceDIte] at hEq
      have h1 := (Classical.choose_spec (hz_mem z1 hz1)).2
      have h2 := (Classical.choose_spec (hz_mem z2 hz2)).2
      have hown := congrArg CSEdge.owner hEq
      rw [h1, h2] at hown
      exact hown
  exact hle.trans_eq hCwant_card

theorem wmax_two_pin_dichotomy {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (rank : V → ℕ) (hinj : Function.Injective rank)
    (hback : ∀ x : V, (backNbrs G rank x).card ≤ 2)
    (M1 : Finset V) (C1 : List (CSEdge V))
    (hcol1 : IsColoredOf C1 ((mkSLList G rank).map (flipSym M1)))
    (hMb1 : ∀ x ∈ M1, (backNbrs G rank x).card = 2)
    (hdeg2_1 : ∀ i : Fin 2, ∀ v : V, (colorClassV G (sColor C1 rank) i).degree v ≤ 2)
    (hcnt1 : ∀ c ∈ C1, c.owner ∈ M1 → cntCol C1 c.owner c.cu = 0)
    {x1 x2 wmax : V} (hne12 : x1 ≠ x2) (hx1M : x1 ∈ M1) (hx2nM : x2 ∉ M1)
    (hx2_bk2 : (backNbrs G rank x2).card = 2)
    (hlt12 : rank x1 < rank x2)
    (hadj1 : G.Adj x1 wmax) (hadj2 : G.Adj x2 wmax)
    (hr1 : rank wmax < rank x1) (hr2 : rank wmax < rank x2) :
    let c1_col := sColor C1 rank
    let C2 := swapC12 C1 x1 x2 wmax
    let M2 := insert x2 (M1.erase x1)
    let c2_col := sColor C2 rank
    (∀ (i : Fin 2) (u : V) (p : (colorClassV G c1_col i).Walk u u), p.IsCycle →
      ¬ (x1 ∈ p.support ∧ ∀ y ∈ p.support, rank y ≤ rank x1)) ∨
    ((∀ v : V, sbal C2 v = sbal C1 v) ∧
     (C2.map CSEdge.owner).Nodup ∧
     IsColoredOf C2 ((mkSLList G rank).map (flipSym M2)) ∧
     (∀ a b : V, G.Adj a b → s(a, b) ≠ s(x1, wmax) → s(a, b) ≠ s(x2, wmax) →
      c2_col s(a, b) = c1_col s(a, b)) ∧
     ∀ S : Finset V, x1 ∈ S → x2 ∈ S →
       (cntCol C1 x1 (decide (1 - c1_col s(x1, wmax) = 1)) ≤ 1 ∨
         ∀ f : V, G.Adj x1 f → rank x1 < rank f → f ∉ S) →
       (cntCol C1 x2 (decide (c1_col s(x1, wmax) = 1)) = 0 ∨
         ∀ f : V, G.Adj x2 f → rank x2 < rank f → f ∉ S) →
       let Gs := ownerSubgraph G rank S
       (∀ i : Fin 2, ∀ v : V, (colorClassV Gs c2_col i).degree v ≤ 2) ∧
       ¬ (InMonoCycle Gs c1_col x1 ∧ InMonoCycle Gs c2_col x2)) := by
  have hndSL1 : (((mkSLList G rank).map (flipSym M1)).map SEdge.owner).Nodup := by
    rw [List.map_map]; change ((mkSLList G rank).map SEdge.owner).Nodup
    rw [map_owner_mkSLList]; exact mkLList_nodup_fst G rank hback
  have hndC1 : (C1.map CSEdge.owner).Nodup := IsColoredOf.nodup_owner hcol1 hndSL1
  have hbw1 : wmax ∈ backNbrs G rank x1 := (mem_backNbrs G rank x1 wmax).mpr ⟨hadj1, hr1⟩
  have hbw2 : wmax ∈ backNbrs G rank x2 := (mem_backNbrs G rank x2 wmax).mpr ⟨hadj2, hr2⟩
  obtain ⟨c1, hc1, hown1, hcne1, hbr1⟩ := cedge_spec_of_flipSym G rank M1 hback hcol1 hbw1
  obtain ⟨c2, hc2, hown2, hcne2, hbr2⟩ := cedge_spec_of_flipSym G rank M1 hback hcol1 hbw2
  have hx1_bk2 : (backNbrs G rank x1).card = 2 := hMb1 x1 hx1M
  have hpair1 : backNbrs G rank x1 = {c1.u, c1.v} ∧ c1.isSym = true := by
    rcases hbr1 with (⟨_, hs, _⟩ | ⟨_, hs, _⟩) | ⟨hs, hm⟩
    · exfalso; have h2 : ({c1.v} : Finset V).card = 1 := Finset.card_singleton _; rw [← hs] at h2; omega
    · exfalso; have h2 : ({c1.u} : Finset V).card = 1 := Finset.card_singleton _; rw [← hs] at h2; omega
    · exact ⟨hs, by simpa [hown1, hx1M] using hm⟩
  have hpair2 : backNbrs G rank x2 = {c2.u, c2.v} ∧ c2.isSym = false := by
    rcases hbr2 with (⟨_, hs, _⟩ | ⟨_, hs, _⟩) | ⟨hs, hm⟩
    · exfalso; have h2 : ({c2.v} : Finset V).card = 1 := Finset.card_singleton _; rw [← hs] at h2; omega
    · exfalso; have h2 : ({c2.u} : Finset V).card = 1 := Finset.card_singleton _; rw [← hs] at h2; omega
    · exact ⟨hs, by simpa [hown2, hx2nM] using hm⟩
  have hinc1 : c1.u = wmax ∨ c1.v = wmax := by
    have hm : wmax ∈ ({c1.u, c1.v} : Finset V) := hpair1.1 ▸ hbw1
    simpa [eq_comm] using hm
  have hinc2 : c2.u = wmax ∨ c2.v = wmax := by
    have hm : wmax ∈ ({c2.u, c2.v} : Finset V) := hpair2.1 ▸ hbw2
    simpa [eq_comm] using hm
  let u1 := if c1.u = wmax then c1.v else c1.u
  let u2 := if c2.u = wmax then c2.v else c2.u
  have hu1_back : u1 ∈ backNbrs G rank x1 := by
    rw [hpair1.1]; by_cases h : c1.u = wmax <;> simp [u1, h]
  have hu2_back : u2 ∈ backNbrs G rank x2 := by
    rw [hpair2.1]; by_cases h : c2.u = wmax <;> simp [u2, h]
  have hu1_lt : rank u1 < rank x1 := ((mem_backNbrs G rank x1 u1).mp hu1_back).2
  have hu2_lt : rank u2 < rank x2 := ((mem_backNbrs G rank x2 u2).mp hu2_back).2
  have hu1_adj : G.Adj x1 u1 := ((mem_backNbrs G rank x1 u1).mp hu1_back).1
  have hu2_adj : G.Adj x2 u2 := ((mem_backNbrs G rank x2 u2).mp hu2_back).1
  have hfind1 : C1.find? (fun p => decide (p.owner = x1)) = some c1 := by
    rw [← hown1]; exact find_cowner_eq_some C1 c1 hndC1 hc1
  have hfind2 : C1.find? (fun p => decide (p.owner = x2)) = some c2 := by
    rw [← hown2]; exact find_cowner_eq_some C1 c2 hndC1 hc2
  have hc1_back_const : ∀ y ∈ backNbrs G rank x1, sColor C1 rank s(x1, y) = boolToFin2 c1.cu := by
    intro y hy
    have hlt : rank y < rank x1 := ((mem_backNbrs G rank x1 y).mp hy).2
    rw [sColor_lt C1 rank hlt]
    unfold dirSColor
    rw [hfind1]
    dsimp only
    have hcv1 : c1.cv = c1.cu := by simp [CSEdge.cv, hpair1.2]
    split <;> simp [hcv1]
  let a := boolToFin2 c1.cu
  have ha_eq : sColor C1 rank s(x1, wmax) = a := hc1_back_const wmax hbw1
  let col2 : Bool := if c2.u = wmax then c2.cu else c2.cv
  have hc2_w : sColor C1 rank s(x2, wmax) = boolToFin2 col2 := by
    rw [sColor_lt C1 rank hr2]
    unfold dirSColor
    rw [hfind2]
  have hc2_u2 : sColor C1 rank s(x2, u2) = boolToFin2 (!col2) := by
    rw [sColor_lt C1 rank hu2_lt]
    unfold dirSColor
    rw [hfind2]
    dsimp only [u2, col2]
    have hcv2 : c2.cv = !c2.cu := by simp [CSEdge.cv, hpair2.2]
    by_cases h : c2.u = wmax
    · have hne_wv : wmax ≠ c2.v := fun hw => hcne2 (h.trans hw)
      simp only [h, ↓reduceIte, hcv2]
      rw [if_neg hne_wv]
    · simp only [h, ↓reduceIte, hcv2, Bool.not_not]
  by_cases hsame_w : col2 = c1.cu
  · left
    have hc2_wa : sColor C1 rank s(x2, wmax) = a := by rw [hc2_w, hsame_w]
    have hreach : (colorClassV G (sColor C1 rank) a).Reachable x1 x2 :=
      ⟨Walk.cons ((colorClassV_adj _ _ _ _ _).mpr ⟨hadj1, ha_eq⟩)
        (Walk.cons ((colorClassV_adj _ _ _ _ _).mpr ⟨hadj2.symm, by rw [Sym2.eq_swap]; exact hc2_wa⟩) Walk.nil)⟩
    exact pin_not_maxRank_of_escape G rank hinj (sColor C1 rank) hdeg2_1 x1 a hc1_back_const
      ⟨x2, hreach, Or.inr hlt12⟩
  · have hcol2_not : col2 = !c1.cu := by cases h1 : col2 <;> cases h2 : c1.cu <;> simp_all
    by_cases hu_eq : u1 = u2
    · left
      have hc1_u1 : sColor C1 rank s(x1, u1) = a := hc1_back_const u1 hu1_back
      have hc2_u1 : sColor C1 rank s(x2, u1) = a := by
        rw [hu_eq, hc2_u2, hcol2_not, Bool.not_not]
      have hreach : (colorClassV G (sColor C1 rank) a).Reachable x1 x2 :=
        ⟨Walk.cons ((colorClassV_adj _ _ _ _ _).mpr ⟨hu1_adj, hc1_u1⟩)
          (Walk.cons ((colorClassV_adj _ _ _ _ _).mpr ⟨(hu_eq ▸ hu2_adj).symm, by rw [Sym2.eq_swap]; exact hc2_u1⟩) Walk.nil)⟩
      exact pin_not_maxRank_of_escape G rank hinj (sColor C1 rank) hdeg2_1 x1 a hc1_back_const
        ⟨x2, hreach, Or.inr hlt12⟩
    · right
      let c1_col := sColor C1 rank
      let C2 := swapC12 C1 x1 x2 wmax
      let M2 := insert x2 (M1.erase x1)
      let c2_col := sColor C2 rank
      have hopp_w : c1.cu = !(if c2.u = wmax then c2.cu else c2.cv) := by
        dsimp only [col2] at hcol2_not
        rw [hcol2_not, Bool.not_not]
      have hbk2_cov : ∀ y : V, G.Adj x2 y → rank y < rank x2 →
          y = wmax ∨ y = (if c2.u = wmax then c2.v else c2.u) := by
        intro y hy hlt
        have hby : y ∈ backNbrs G rank x2 := (mem_backNbrs G rank x2 y).mpr ⟨hy, hlt⟩
        rw [hpair2.1, Finset.mem_insert, Finset.mem_singleton] at hby
        by_cases hcu : c2.u = wmax
        · simp only [hcu, ↓reduceIte]
          rcases hby with rfl | rfl <;> [exact Or.inl hcu; exact Or.inr rfl]
        · have hv : c2.v = wmax := by rcases hinc2 with hw | hw; exact False.elim (hcu hw); exact hw
          simp only [hcu, ↓reduceIte]
          rcases hby with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl hv]
      obtain ⟨hsbal_eq, hndC2, hcol_agree⟩ :=
        wmax_two_pin_swap_sbal G C1 rank hndC1 hne12 hc1 hc2 hown1 hown2
          hpair1.2 hpair2.2 hinc1 hinc2 hcne1 hcne2 hopp_w hbk2_cov
      have hcol2_sym : IsColoredOf C2 ((mkSLList G rank).map (flipSym M2)) := by
        let tx : (V × Sym2 V × Bool) → (V × Sym2 V × Bool) := fun p =>
          if p.1 = x1 then (p.1, p.2.1, false)
          else if p.1 = x2 then (p.1, p.2.1, true)
          else p
        have hcomp : ((fun e : SEdge V => (e.owner, s(e.u, e.v), e.isSym)) ∘ CSEdge.toSEdge) =
            (fun c : CSEdge V => (c.owner, s(c.u, c.v), c.isSym)) := by
          funext c; rfl
        have hcol1_flat : List.Perm (C1.map (fun c => (c.owner, s(c.u, c.v), c.isSym)))
            (((mkSLList G rank).map (flipSym M1)).map (fun e => (e.owner, s(e.u, e.v), e.isSym))) := by
          unfold IsColoredOf IsSEdgeReorient at hcol1
          conv at hcol1 => lhs; rw [List.map_map, hcomp]
          exact hcol1
        have hp_tx := List.Perm.map tx hcol1_flat
        conv at hp_tx => lhs; rw [List.map_map]
        conv at hp_tx => rhs; rw [List.map_map]
        have hlhs : (C1.map (tx ∘ fun c => (c.owner, s(c.u, c.v), c.isSym))) =
            C2.map (fun c => (c.owner, s(c.u, c.v), c.isSym)) := by
          dsimp only [C2, swapC12]
          rw [List.map_map]
          refine List.map_congr_left fun c hc => ?_
          dsimp only [Function.comp_def, tx]
          by_cases hc_1 : c.owner = x1
          · have hce : c = c1 := eq_of_nodup_map CSEdge.owner hndC1 hc hc1 (hc_1.trans hown1.symm)
            rw [hce]
            have hsp := swapEdge1_prop wmax c1 hpair1.2 hinc1 hcne1
            simp only [hown1, ↓reduceIte, hsp.1, hsp.2.1, hsp.2.2.2.2.1]
          · by_cases hc_2 : c.owner = x2
            · have hce : c = c2 := eq_of_nodup_map CSEdge.owner hndC1 hc hc2 (hc_2.trans hown2.symm)
              rw [hce]
              have hsp := swapEdge2_prop wmax c2 hpair2.2 hinc2 hcne2
              have hne21 : x2 ≠ x1 := hne12.symm
              simp only [hown2, hne21, ↓reduceIte, hsp.1, hsp.2.1, hsp.2.2.2.2.2.1]
            · simp [hc_1, hc_2]
        have hrhs : ((mkSLList G rank).map (flipSym M1)).map
              (tx ∘ fun e => (e.owner, s(e.u, e.v), e.isSym)) =
            ((mkSLList G rank).map (flipSym M2)).map (fun e => (e.owner, s(e.u, e.v), e.isSym)) := by
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun e he => ?_
          dsimp only [Function.comp_def, tx, flipSym]
          by_cases he1 : e.owner = x1
          · have hx1_nM2 : x1 ∉ M2 := by simp [M2, hne12]
            have he_false : e.isSym = false := mkSLList_back2_isSym_false G rank hback he (by rw [he1]; exact hx1_bk2)
            simp [he1, hx1_nM2, he_false]
          · by_cases he2 : e.owner = x2
            · have hx2_M2 : x2 ∈ M2 := Finset.mem_insert_self x2 _
              have hne21 : x2 ≠ x1 := hne12.symm
              simp [he2, hne21, hx2_M2]
            · have hm_iff : e.owner ∈ M1 ↔ e.owner ∈ M2 := by
                simp [M2, Finset.mem_insert, Finset.mem_erase, he1, he2]
              by_cases hm1 : e.owner ∈ M1
              · have hm2 : e.owner ∈ M2 := hm_iff.mp hm1
                simp [he1, he2, hm1, hm2]
              · have hm2 : e.owner ∉ M2 := fun h => hm1 (hm_iff.mpr h)
                simp [he1, he2, hm1, hm2]
        unfold IsColoredOf IsSEdgeReorient
        conv_lhs => rw [List.map_map, hcomp]
        rw [← hlhs, ← hrhs]
        exact hp_tx
      refine ⟨hsbal_eq, hndC2, hcol2_sym, hcol_agree, fun S hx1S hx2S hS1 hS2 => ?_⟩
      let Gs := ownerSubgraph G rank S
      have hGs_le : Gs ≤ G := ownerSubgraph_le G rank S
      have hfind_c2_x1 : C2.find? (fun p => decide (p.owner = x1)) = some (swapEdge1 wmax c1) := by
        have hs_mem : swapEdge1 wmax c1 ∈ C2 := by
          dsimp only [C2, swapC12]; rw [List.mem_map]; exact ⟨c1, hc1, by simp [hown1]⟩
        have ho_s : (swapEdge1 wmax c1).owner = x1 := (swapEdge1_prop wmax c1 hpair1.2 hinc1 hcne1).1.trans hown1
        simpa [ho_s] using find_cowner_eq_some C2 _ hndC2 hs_mem
      have hfind_c2_x2 : C2.find? (fun p => decide (p.owner = x2)) = some (swapEdge2 wmax c2) := by
        have hs_mem : swapEdge2 wmax c2 ∈ C2 := by
          dsimp only [C2, swapC12]; rw [List.mem_map]; exact ⟨c2, hc2, by simp [hown2, hne12.symm]⟩
        have ho_s : (swapEdge2 wmax c2).owner = x2 := (swapEdge2_prop wmax c2 hpair2.2 hinc2 hcne2).1.trans hown2
        simpa [ho_s] using find_cowner_eq_some C2 _ hndC2 hs_mem
      have hc2_x1w : c2_col s(x1, wmax) = 1 - a := by
        dsimp only [c2_col]
        rw [sColor_lt C2 rank hr1]
        unfold dirSColor
        rw [hfind_c2_x1]
        dsimp only
        have hsp := swapEdge1_prop wmax c1 hpair1.2 hinc1 hcne1
        rw [hsp.2.2.1, if_pos rfl]
        have hcu_val : (swapEdge1 wmax c1).cu = !c1.cu := by
          dsimp only [swapEdge1]; split <;> rfl
        rw [hcu_val]
        dsimp only [a]
        exact (fun b : Bool => by cases b <;> rfl : ∀ b : Bool, boolToFin2 (!b) = 1 - boolToFin2 b) c1.cu
      have hc2_x2w : c2_col s(x2, wmax) = a := by
        dsimp only [c2_col]
        rw [sColor_lt C2 rank hr2]
        unfold dirSColor
        rw [hfind_c2_x2]
        dsimp only
        have hsp := swapEdge2_prop wmax c2 hpair2.2 hinc2 hcne2
        rw [hsp.2.2.1, if_pos rfl, hsp.2.2.2.2.1]
        change boolToFin2 (!col2) = a
        rw [hcol2_not, Bool.not_not]
      have hne_s1_x1u1 : s(x1, u1) ≠ s(x1, wmax) := by
        intro hEq
        have huw : u1 ≠ wmax := by
          dsimp only [u1]
          by_cases h : c1.u = wmax
          · simp only [h, ↓reduceIte]; exact fun hv => hcne1 (h.trans hv.symm)
          · simp only [h, ↓reduceIte]; exact h
        rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact huw h2
        · exact hadj1.ne h1
      have hne_s2_x1u1 : s(x1, u1) ≠ s(x2, wmax) := by
        intro hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hne12 h1
        · subst h1 h2; omega
      have hc2_x1u1 : c2_col s(x1, u1) = a :=
        (hcol_agree x1 u1 hu1_adj hne_s1_x1u1 hne_s2_x1u1).trans (hc1_back_const u1 hu1_back)
      have hne_s1_x2u2 : s(x2, u2) ≠ s(x1, wmax) := by
        intro hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hne12.symm h1
        · subst h1 h2; omega
      have hne_s2_x2u2 : s(x2, u2) ≠ s(x2, wmax) := by
        intro hEq
        have huw : u2 ≠ wmax := by
          dsimp only [u2]
          by_cases h : c2.u = wmax
          · simp only [h, ↓reduceIte]; exact fun hv => hcne2 (h.trans hv.symm)
          · simp only [h, ↓reduceIte]; exact h
        rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact huw h2
        · exact hadj2.ne h1
      have hc2_x2u2 : c2_col s(x2, u2) = a := by
        dsimp only [c2_col]
        rw [hcol_agree x2 u2 hu2_adj hne_s1_x2u2 hne_s2_x2u2, hc2_u2, hcol2_not, Bool.not_not]
      have hcu_dec : c1.cu = decide (a = 1) := by
        dsimp only [a]
        exact (fun b : Bool => by cases b <;> rfl : ∀ b : Bool, b = decide (boolToFin2 b = 1)) c1.cu
      have hfwd_x1_c1_a0 : (((colorClassV G c1_col a).neighborFinset x1).filter (fun z => rank x1 < rank z)).card = 0 := by
        have hle := fwd_colorClass_card_le_cntCol G rank hinj hback M1 hcol1 hndC1 a x1
        have h0 : cntCol C1 x1 (decide (a = 1)) = 0 := by
          rw [← hcu_dec, ← hown1]; exact hcnt1 c1 hc1 (hown1.symm ▸ hx1M)
        change (((colorClassV G c1_col a).neighborFinset x1).filter (fun z => rank x1 < rank z)).card ≤
          cntCol C1 x1 (decide (a = 1)) at hle
        omega
      have hfwd_c2_eq_c1 : ∀ x f : V, G.Adj x f → x ∈ ({x1, x2} : Finset V) → rank x < rank f →
          c2_col s(x, f) = c1_col s(x, f) := by
        intro x f hadj_xf hx hf
        apply hcol_agree x f hadj_xf
        · intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · rw [h1, h2] at hf
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · omega
            · rw [Finset.mem_singleton] at hx2; exact False.elim (hne12 (h1.symm.trans hx2))
          · rw [h1, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx1 | hx2 <;> [rw [hx1] at hr1; rw [hx2] at hr2] <;> omega
        · intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · rw [h1, h2] at hf
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · rw [h1] at *; omega
            · omega
          · rw [h1, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx1 | hx2 <;> [rw [hx1] at hr1; rw [hx2] at hr2] <;> omega
      have hGs_c1_deg2 : ∀ i : Fin 2, ∀ v : V, (colorClassV Gs c1_col i).degree v ≤ 2 := by
        intro i v
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hc : ((colorClassV Gs c1_col i).neighborFinset v).card ≤
            ((colorClassV G (sColor C1 rank) i).neighborFinset v).card := by
          refine Finset.card_le_card fun z hz => ?_
          rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz ⊢
          exact ⟨hGs_le hz.1, hz.2⟩
        have h2 := hdeg2_1 i v
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at h2
        exact hc.trans h2
      have hGs_x1_opp : (colorClassV Gs c1_col (1 - a)).degree x1 ≤ 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        let S1x := (colorClassV Gs c1_col (1 - a)).neighborFinset x1
        change S1x.card ≤ 1
        have hsub_fwd : S1x ⊆ ((colorClassV G c1_col (1 - a)).neighborFinset x1).filter (fun z => rank x1 < rank z) := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz
          have hne_z : rank z ≠ rank x1 := fun h => (hGs_le hz.1).ne' (hinj h)
          have hgt : rank x1 < rank z := by
            by_contra hlt
            have hbz : z ∈ backNbrs G rank x1 := (mem_backNbrs G rank x1 z).mpr ⟨hGs_le hz.1, by omega⟩
            have hca := hc1_back_const z hbz
            exact fin2_ne_sub a (hz.2.symm.trans hca)
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, colorClassV_adj]
          exact ⟨⟨hGs_le hz.1, hz.2⟩, hgt⟩
        rw [ha_eq] at hS1
        rcases hS1 with hcnt1_le | hno_f
        · have hle := fwd_colorClass_card_le_cntCol G rank hinj hback M1 hcol1 hndC1 (1 - a) x1
          have hsub_le : S1x.card ≤
              (((colorClassV G (sColor C1 rank) (1 - a)).neighborFinset x1).filter (fun z => rank x1 < rank z)).card := by
            refine Finset.card_le_card fun z hz => ?_
            have hm := hsub_fwd hz
            rwa [Finset.mem_filter, SimpleGraph.mem_neighborFinset, colorClassV_adj] at hm ⊢
          exact hsub_le.trans (hle.trans hcnt1_le)
        · have h0 : S1x = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz
            have hmz := hsub_fwd hz
            rw [Finset.mem_filter] at hmz
            rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz
            rcases hz.1.2 with ⟨hlt, _⟩ | ⟨_, hzS⟩
            · omega
            · exact hno_f z (hGs_le hz.1) hmz.2 hzS
          simp [h0]
      have hGs_x1_c2_a : (colorClassV Gs c2_col a).degree x1 ≤ 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : (colorClassV Gs c2_col a).neighborFinset x1 ⊆ {u1} := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz
          have hg := hGs_le hz.1
          have hne_z : rank z ≠ rank x1 := fun h => hg.ne' (hinj h)
          rcases Nat.lt_or_gt_of_ne hne_z with hlt | hgt
          · have hbz : z ∈ backNbrs G rank x1 := (mem_backNbrs G rank x1 z).mpr ⟨hg, hlt⟩
            have hpair_eq : backNbrs G rank x1 = {wmax, u1} := by
              rw [hpair1.1]; dsimp only [u1]; by_cases h : c1.u = wmax
              · simp [h]
              · have hv : c1.v = wmax := by rcases hinc1 with hw | hw; exact False.elim (h hw); exact hw
                simp [h, hv, Finset.pair_comm]
            rw [hpair_eq, Finset.mem_insert, Finset.mem_singleton] at hbz
            rcases hbz with rfl | rfl
            · exact False.elim (fin2_ne_sub a (hc2_x1w.symm.trans hz.2))
            · simp
          · exfalso
            have hc1_eq : c1_col s(x1, z) = a :=
              (hfwd_c2_eq_c1 x1 z hg (Finset.mem_insert_self _ _) hgt).symm.trans hz.2
            have hm_fwd : z ∈ ((colorClassV G c1_col a).neighborFinset x1).filter (fun z => rank x1 < rank z) := by
              rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, colorClassV_adj]
              exact ⟨⟨hg, hc1_eq⟩, hgt⟩
            have hpos := Finset.card_pos.mpr ⟨z, hm_fwd⟩
            omega
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hGs_x2_c2_opp : (colorClassV Gs c2_col (1 - a)).degree x2 ≤ 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        let S2 := (colorClassV Gs c2_col (1 - a)).neighborFinset x2
        let S1_old := (colorClassV G c1_col (1 - a)).neighborFinset x2
        change S2.card ≤ 1
        have hw_old : wmax ∈ S1_old := by
          rw [SimpleGraph.mem_neighborFinset, colorClassV_adj]
          refine ⟨hadj2, ?_⟩
          change sColor C1 rank s(x2, wmax) = 1 - a
          rw [hc2_w, hcol2_not]
          exact (fun b : Bool => by cases b <;> rfl : ∀ b : Bool, boolToFin2 (!b) = 1 - boolToFin2 b) c1.cu
        have hsub : S2 ⊆ S1_old.erase wmax := by
          intro z hz
          rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz
          have hg := hGs_le hz.1
          have hzw : z ≠ wmax := fun h => fin2_ne_sub a (hc2_x2w.symm.trans (h ▸ hz.2)).symm
          have hzu2 : z ≠ u2 := fun h => fin2_ne_sub a (hc2_x2u2.symm.trans (h ▸ hz.2)).symm
          have hgt : rank x2 < rank z := by
            have hne_z : rank z ≠ rank x2 := fun h => hg.ne' (hinj h)
            by_contra hlt
            have hbz : z ∈ backNbrs G rank x2 := (mem_backNbrs G rank x2 z).mpr ⟨hg, by omega⟩
            have hpair_eq : backNbrs G rank x2 = {wmax, u2} := by
              rw [hpair2.1]; dsimp only [u2]; by_cases h : c2.u = wmax
              · simp [h]
              · have hv : c2.v = wmax := by rcases hinc2 with hw | hw; exact False.elim (h hw); exact hw
                simp [h, hv, Finset.pair_comm]
            rw [hpair_eq, Finset.mem_insert, Finset.mem_singleton] at hbz
            rcases hbz with rfl | rfl <;> contradiction
          rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, colorClassV_adj]
          exact ⟨hzw, hg, (hfwd_c2_eq_c1 x2 z hg (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))) hgt).symm.trans hz.2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hw_old] at hle
        have hS1_le : S1_old.card ≤ 2 := by
          have h2 := hdeg2_1 (1 - a) x2
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at h2
          refine le_trans (Finset.card_le_card (fun z hz => ?_)) h2
          rwa [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz ⊢
        omega
      have hGs_c2_deg2 : ∀ i : Fin 2, ∀ v : V, (colorClassV Gs c2_col i).degree v ≤ 2 := by
        intro i v
        by_cases hvx1 : v = x1
        · by_cases hia : i = a
          · rw [hvx1, hia]; omega
          · have hi1 : i = 1 - a := fin2_eq_sub_of_ne hia
            rw [hvx1, hi1, ← SimpleGraph.card_neighborFinset_eq_degree]
            let S2x := (colorClassV Gs c2_col (1 - a)).neighborFinset x1
            change S2x.card ≤ 2
            have hsub_er : S2x.erase wmax ⊆ (colorClassV Gs c1_col (1 - a)).neighborFinset x1 := by
              intro z hz
              rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz
              rw [SimpleGraph.mem_neighborFinset, colorClassV_adj]
              have hg := hGs_le hz.2.1
              have hne_z : rank z ≠ rank x1 := fun h => hg.ne' (hinj h)
              have hgt : rank x1 < rank z := by
                by_contra hlt
                have hbz : z ∈ backNbrs G rank x1 := (mem_backNbrs G rank x1 z).mpr ⟨hg, by omega⟩
                have hpair_eq : backNbrs G rank x1 = {wmax, u1} := by
                  rw [hpair1.1]; dsimp only [u1]; by_cases h : c1.u = wmax
                  · simp [h]
                  · have hv' : c1.v = wmax := by rcases hinc1 with hw | hw; exact False.elim (h hw); exact hw
                    simp [h, hv', Finset.pair_comm]
                rw [hpair_eq, Finset.mem_insert, Finset.mem_singleton] at hbz
                rcases hbz with rfl | rfl
                · exact hz.1 rfl
                · exact False.elim (fin2_ne_sub a (hc2_x1u1.symm.trans hz.2.2).symm)
              exact ⟨hz.2.1, (hfwd_c2_eq_c1 x1 z hg (Finset.mem_insert_self _ _) hgt).symm.trans hz.2.2⟩
            have hce := Finset.card_le_card hsub_er
            have h1_le : ((colorClassV Gs c1_col (1 - a)).neighborFinset x1).card ≤ 1 := by
              have h := hGs_x1_opp
              rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
              exact h
            have hle_er : S2x.card ≤ (S2x.erase wmax).card + 1 := by
              by_cases hm : wmax ∈ S2x
              · rw [Finset.card_erase_of_mem hm]
                have := Finset.card_pos.mpr ⟨wmax, hm⟩
                omega
              · rw [Finset.erase_eq_of_notMem hm]
                omega
            omega
        · by_cases hvx2 : v = x2
          · by_cases hia : i = a
            · rw [hvx2, hia, ← SimpleGraph.card_neighborFinset_eq_degree]
              let S2x := (colorClassV Gs c2_col a).neighborFinset x2
              change S2x.card ≤ 2
              have hsub_pair : S2x ⊆ {wmax, u2} := by
                intro z hz
                rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hz
                have hg := hGs_le hz.1
                have hne_z : rank z ≠ rank x2 := fun h => hg.ne' (hinj h)
                rcases Nat.lt_or_gt_of_ne hne_z with hlt | hgt
                · have hbz : z ∈ backNbrs G rank x2 := (mem_backNbrs G rank x2 z).mpr ⟨hg, hlt⟩
                  have hpair_eq : backNbrs G rank x2 = {wmax, u2} := by
                    rw [hpair2.1]; dsimp only [u2]; by_cases h : c2.u = wmax
                    · simp [h]
                    · have hv' : c2.v = wmax := by rcases hinc2 with hw | hw; exact False.elim (h hw); exact hw
                      simp [h, hv', Finset.pair_comm]
                  rwa [← hpair_eq]
                · exfalso
                  rw [ha_eq] at hS2
                  rcases hS2 with hcnt0 | hno_f
                  · have hle := fwd_colorClass_card_le_cntCol G rank hinj hback M1 hcol1 hndC1 a x2
                    have hm_fwd : z ∈ ((colorClassV G (sColor C1 rank) a).neighborFinset x2).filter (fun z => rank x2 < rank z) := by
                      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, colorClassV_adj]
                      exact ⟨⟨hg, (hfwd_c2_eq_c1 x2 z hg (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))) hgt).symm.trans hz.2⟩, hgt⟩
                    have hpos := Finset.card_pos.mpr ⟨z, hm_fwd⟩
                    omega
                  · rcases hz.1.2 with ⟨hlt', _⟩ | ⟨_, hzS⟩
                    · omega
                    · exact hno_f z hg hgt hzS
              have hpair_card : ({wmax, u2} : Finset V).card ≤ 2 := by
                by_cases hwu : wmax = u2 <;> [simp [hwu]; simp [Finset.card_pair hwu]]
              exact le_trans (Finset.card_le_card hsub_pair) hpair_card
            · have hi1 : i = 1 - a := fin2_eq_sub_of_ne hia
              rw [hvx2, hi1]; omega
          · by_cases hvw : v = wmax
            · rw [hvw, ← SimpleGraph.card_neighborFinset_eq_degree]
              let Sold := (colorClassV Gs c1_col i).neighborFinset wmax
              let Snew := (colorClassV Gs c2_col i).neighborFinset wmax
              change Snew.card ≤ 2
              have hSold : Sold.card ≤ 2 := by
                rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hGs_c1_deg2 i wmax
              have hsame : ∀ z : V, z ≠ x1 → z ≠ x2 → (z ∈ Snew ↔ z ∈ Sold) := by
                intro z hz1 hz2
                simp only [Snew, Sold, SimpleGraph.mem_neighborFinset, colorClassV_adj]
                have hne_1 : s(wmax, z) ≠ s(x1, wmax) := by
                  intro hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hadj1.ne h1.symm
                  · exact hz1 h2
                have hne_2 : s(wmax, z) ≠ s(x2, wmax) := by
                  intro hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact hadj2.ne h1.symm
                  · exact hz2 h2
                exact and_congr_right fun hgs => by dsimp only [c2_col, c1_col]; rw [hcol_agree wmax z (hGs_le hgs) hne_1 hne_2]
              have hGs_vx1 : Gs.Adj wmax x1 := ⟨hadj1.symm, Or.inr ⟨hr1, hx1S⟩⟩
              have hGs_vx2 : Gs.Adj wmax x2 := ⟨hadj2.symm, Or.inr ⟨hr2, hx2S⟩⟩
              by_cases hia : i = a
              · subst hia
                have hx1_old : x1 ∈ Sold := by
                  rw [SimpleGraph.mem_neighborFinset, colorClassV_adj]
                  exact ⟨hGs_vx1, by rw [Sym2.eq_swap]; exact ha_eq⟩
                have hx2_nold : x2 ∉ Sold := by
                  intro hm
                  rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hm
                  have h1 : boolToFin2 (!c1.cu) = a := by
                    rw [← hcol2_not, ← hc2_w, Sym2.eq_swap]; exact hm.2
                  have h2 : boolToFin2 (!c1.cu) = 1 - a :=
                    (fun b : Bool => by cases b <;> rfl : ∀ b : Bool, boolToFin2 (!b) = 1 - boolToFin2 b) c1.cu
                  exact fin2_ne_sub a (h2.symm.trans h1)
                have hSnew_eq : Snew = insert x2 (Sold.erase x1) := by
                  ext z
                  by_cases hz1 : z = x1
                  · subst hz1
                    simp only [Snew, SimpleGraph.mem_neighborFinset, colorClassV_adj,
                      Finset.mem_insert, Finset.mem_erase, hne12, ne_eq, not_true_eq_false,
                      false_and, or_false]
                    refine ⟨fun ⟨_, hEq⟩ => ?_, fun h => False.elim h⟩
                    rw [Sym2.eq_swap, hc2_x1w] at hEq
                    exact fin2_ne_sub a hEq
                  · by_cases hz2 : z = x2
                    · subst hz2
                      simp only [Snew, SimpleGraph.mem_neighborFinset, colorClassV_adj,
                        Finset.mem_insert, true_or, iff_true]
                      exact ⟨hGs_vx2, by rw [Sym2.eq_swap]; exact hc2_x2w⟩
                    · simp only [Finset.mem_insert, hz2, Finset.mem_erase, hz1, ne_eq,
                        not_false_eq_true, true_and, false_or]
                      exact hsame z hz1 hz2
                rw [hSnew_eq, Finset.card_insert_of_notMem (by simp [hx2_nold]),
                  Finset.card_erase_of_mem hx1_old]
                omega
              · have hi1 : i = 1 - a := fin2_eq_sub_of_ne hia
                subst hi1
                have hx2_old : x2 ∈ Sold := by
                  rw [SimpleGraph.mem_neighborFinset, colorClassV_adj]
                  refine ⟨hGs_vx2, ?_⟩
                  dsimp only [c1_col]
                  rw [Sym2.eq_swap, hc2_w, hcol2_not]
                  exact (fun b : Bool => by cases b <;> rfl : ∀ b : Bool, boolToFin2 (!b) = 1 - boolToFin2 b) c1.cu
                have ha_rev : c1_col s(wmax, x1) = a := by rw [Sym2.eq_swap]; exact ha_eq
                have hx1_nold : x1 ∉ Sold := by
                  intro hm
                  rw [SimpleGraph.mem_neighborFinset, colorClassV_adj] at hm
                  exact fin2_ne_sub a (hm.2.symm.trans ha_rev)
                have hSnew_eq : Snew = insert x1 (Sold.erase x2) := by
                  ext z
                  by_cases hz2 : z = x2
                  · subst hz2
                    simp only [Snew, SimpleGraph.mem_neighborFinset, colorClassV_adj,
                      Finset.mem_insert, Finset.mem_erase, hne12.symm, ne_eq, not_true_eq_false,
                      false_and, or_false]
                    refine ⟨fun ⟨_, hEq⟩ => ?_, fun h => False.elim h⟩
                    rw [Sym2.eq_swap, hc2_x2w] at hEq
                    exact fin2_ne_sub a hEq.symm
                  · by_cases hz1 : z = x1
                    · subst hz1
                      simp only [Snew, SimpleGraph.mem_neighborFinset, colorClassV_adj,
                        Finset.mem_insert, true_or, iff_true]
                      exact ⟨hGs_vx1, by rw [Sym2.eq_swap]; exact hc2_x1w⟩
                    · simp only [Finset.mem_insert, hz1, Finset.mem_erase, hz2, ne_eq,
                        not_false_eq_true, true_and, false_or]
                      exact hsame z hz1 hz2
                rw [hSnew_eq, Finset.card_insert_of_notMem (by simp [hx1_nold]),
                  Finset.card_erase_of_mem hx2_old]
                omega
            · have hSnew_eq : (colorClassV Gs c2_col i).neighborFinset v =
                  (colorClassV Gs c1_col i).neighborFinset v := by
                ext z
                simp only [SimpleGraph.mem_neighborFinset, colorClassV_adj]
                have hne_1 : s(v, z) ≠ s(x1, wmax) := by
                  intro hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact hvx1 h1
                  · exact hvw h1
                have hne_2 : s(v, z) ≠ s(x2, wmax) := by
                  intro hEq; rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact hvx2 h1
                  · exact hvw h1
                exact and_congr_right fun hgs => by dsimp only [c2_col, c1_col]; rw [hcol_agree v z (hGs_le hgs) hne_1 hne_2]
              rw [← SimpleGraph.card_neighborFinset_eq_degree, hSnew_eq,
                SimpleGraph.card_neighborFinset_eq_degree]
              exact hGs_c1_deg2 i v
      refine ⟨hGs_c2_deg2, fun ⟨hc1_cyc, hc2_cyc⟩ => ?_⟩
      rcases hc1_cyc with ⟨i1, u_1, p1, hp1, hx1_p1⟩
      rcases hc2_cyc with ⟨i2, u_2, p2, hp2, hx2_p2⟩
      have hi1 : i1 = a := by
        by_contra hne
        have h1 : i1 = 1 - a := fin2_eq_sub_of_ne hne
        subst h1
        have hd2 := (cycle_adj_mem_support_of_deg_le_two (hGs_c1_deg2 (1 - a)) hp1 hx1_p1).1
        omega
      subst hi1
      have hi2 : i2 = a := by
        by_contra hne
        have h1 : i2 = 1 - a := fin2_eq_sub_of_ne hne
        subst h1
        have hd2 := (cycle_adj_mem_support_of_deg_le_two (hGs_c2_deg2 (1 - a)) hp2 hx2_p2).1
        omega
      subst hi2
      have hdeg_p1_x1 : (colorClassV Gs c1_col a).degree x1 = 2 :=
        (cycle_adj_mem_support_of_deg_le_two (hGs_c1_deg2 a) hp1 hx1_p1).1
      have hadj_gs_x1w : (colorClassV Gs c1_col a).Adj x1 wmax :=
        (colorClassV_adj _ _ _ _ _).mpr ⟨⟨hadj1, Or.inl ⟨hr1, hx1S⟩⟩, ha_eq⟩
      obtain ⟨rw_x1, hrw_edges⟩ := cycle_reach_avoiding_edge hdeg_p1_x1 hp1 hx1_p1 hadj_gs_x1w
      have hrw_not_x2w : s(x2, wmax) ∉ rw_x1.edges := by
        intro hmem
        have hstep : ∀ (a0 b0 : V) (t : (colorClassV Gs c1_col a).Walk a0 b0),
            ∀ e ∈ t.edges, e = s(x2, wmax) → c1_col s(x2, wmax) = a := by
          intro a0 b0 t e he hEq
          induction t with
          | nil => simp at he
          | @cons p0 q0 r0 hadj rest ih =>
            simp only [Walk.edges_cons, List.mem_cons] at he
            rcases he with rfl | hrest
            · rw [colorClassV_adj] at hadj
              rw [← hEq]; exact hadj.2
            · exact ih hrest
        have hca := hstep wmax x1 rw_x1 s(x2, wmax) hmem rfl
        have hnc : boolToFin2 (!c1.cu) = 1 - a :=
          (fun b : Bool => by cases b <;> rfl : ∀ b : Bool, boolToFin2 (!b) = 1 - boolToFin2 b) c1.cu
        have : 1 - a = a := by rw [← hnc, ← hcol2_not, ← hc2_w]; exact hca
        exact fin2_ne_sub a this
      let rw_x1' : (colorClassV Gs c2_col a).Walk wmax x1 :=
        walk_lift_avoid (forb1 := s(x1, wmax)) (forb2 := s(x2, wmax))
          (fun {a0 b0} h h1 h2 => by
            rw [colorClassV_adj] at h ⊢
            exact ⟨h.1, (hcol_agree a0 b0 (hGs_le h.1) h1 h2).trans h.2⟩)
          rw_x1 hrw_edges hrw_not_x2w
      have hadj_gs_x2w : (colorClassV Gs c2_col a).Adj x2 wmax :=
        (colorClassV_adj _ _ _ _ _).mpr ⟨⟨hadj2, Or.inl ⟨hr2, hx2S⟩⟩, hc2_x2w⟩
      have hw_in_p2 : wmax ∈ p2.support :=
        (cycle_adj_mem_support_of_deg_le_two (hGs_c2_deg2 a) hp2 hx2_p2).2 wmax hadj_gs_x2w
      have hd2_x1 := (cycle_reachable_mem_support_of_deg_le_two (hGs_c2_deg2 a) hp2 hw_in_p2 ⟨rw_x1'⟩).2
      omega

end WmaxTwoPinDichotomy

end Arxiv200706066PinSwapCore
