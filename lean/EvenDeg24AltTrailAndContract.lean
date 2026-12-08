import OMAStatements.S_arxiv_2007_06066
import EvenDeg24AltTrailAndContract_core

/-!
Bridge exports on `Fin n` for `EvenDeg24AltTrailAndContract_core`:
1. `flipAltTrail_closed_even_deg_fin`: Flipping a closed even-length alternating trail preserves all degrees in both colors.
2. `flipAltTrail_closed_odd_sub2reg_fin`: Flipping a closed odd-length alternating trail at a bichromatic-free deg-2 vertex flips both incident edge colors while keeping sub-2-regularity.
3. `flipAltTrail_open_sub2reg_fin`: Flipping an open alternating trail preserves sub-2-regularity and turns monochromatic deg-2 start `s` bichromatic.
4. `twinC4_extend_of_G12_altTrail_repair_fin`: Any acyclic alternating trail repair on `G12` extends unconditionally to a 2-LF of `G`.
5. `min_evenDeg24_G12_no_altTrail_repair_fin`: No acyclic alternating trail repair exists on `G12` for any `IsMinEvenDeg24CE`.
6. `min_evenDeg24_edge_card_le_two_n_sub_four_fin`: Every `IsMinEvenDeg24CE G` satisfies `2 <= n` and `|E(G)| <= 2n - 4`.
7. `min_evenDeg24_v2_card_ge_four_fin`: Every `IsMinEvenDeg24CE G` has at least 4 degree-2 vertices (`4 <= |V_2(G)|`).
8. `twinC4_contract_extend_fin`: Unconditional extension of every 2-LF on the 4-to-1 Twin-C4 contraction `twinC4ContractGraph` to `G`.
9. `min_evenDeg24_no_twodeg_twinC4_contract_fin`: `twinC4ContractGraph` cannot be 2-degenerate for any `IsMinEvenDeg24CE`.
10. `twinC4_common_nbr_star_extend_fin`: Common-outer-neighbor reduction `H_z = starGraph H0 aH bH` extends any non-opp-mono 2-LF to `G`.
11. `min_evenDeg24_common_nbr_star_opp_mono_fin`: For any `IsMinEvenDeg24CE` Twin-C4 with common outer neighbor `x`, `H_z` is 2-LF-colorable and every 2-LF puts `(none, some xH)` in opposite monochrome classes.
-/

namespace Arxiv200706066Even24AltContract

open SimpleGraph OMA.S_arxiv_2007_06066 Arxiv200706066Core Arxiv200706066TwinC4Core
  Arxiv200706066MinElimCore Arxiv200706066Even24MinCECore Arxiv200706066Even24AltContractCore

theorem flipAltTrail_closed_even_deg_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Sym2 (Fin n) → Fin 2)
    {s : Fin n} (p : G.Walk s s) (htr : p.IsTrail) (hlen : 1 ≤ p.length)
    (heven : Even p.length) {a : Fin 2} (halt : IsAltWalk G c a p) (i : Fin 2) (z : Fin n) :
    (colorClassV G (flipWalkColor c p) i).degree z = (colorClassV G c i).degree z :=
  flipAltTrail_closed_even_deg G c p htr hlen heven halt i z

theorem flipAltTrail_closed_odd_sub2reg_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Sym2 (Fin n) → Fin 2)
    (hsub : ∀ j : Fin 2, ∀ v : Fin n, (colorClassV G c j).degree v ≤ 2)
    {s : Fin n} (hs2 : G.degree s = 2) {a : Fin 2}
    (hsa : (colorClassV G c a).degree s = 2)
    (p : G.Walk s s) (htr : p.IsTrail) (hlen : 1 ≤ p.length)
    (hodd : Odd p.length) (halt : IsAltWalk G c a p) :
    (∀ j : Fin 2, ∀ v : Fin n, (colorClassV G (flipWalkColor c p) j).degree v ≤ 2) ∧
    (colorClassV G (flipWalkColor c p) (opp2 a)).degree s = 2 ∧
    (∀ j : Fin 2, ∀ v : Fin n, v ≠ s →
      (colorClassV G (flipWalkColor c p) j).degree v = (colorClassV G c j).degree v) :=
  flipAltTrail_closed_odd_sub2reg G c hsub hs2 hsa p htr hlen hodd halt

theorem flipAltTrail_open_sub2reg_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Sym2 (Fin n) → Fin 2)
    (hsub : ∀ j : Fin 2, ∀ v : Fin n, (colorClassV G c j).degree v ≤ 2)
    {s t : Fin n} (hst : s ≠ t) {a : Fin 2}
    (p : G.Walk s t) (htr : p.IsTrail) (hlen : 1 ≤ p.length) (halt : IsAltWalk G c a p)
    (hsa_opp : (colorClassV G c (opp2 a)).degree s ≤ 1)
    (ht_opp : (colorClassV G c (opp2 (altEndColor a p.length))).degree t ≤ 1) :
    (∀ j : Fin 2, ∀ v : Fin n, (colorClassV G (flipWalkColor c p) j).degree v ≤ 2) ∧
    ((colorClassV G c a).degree s = 2 →
      (colorClassV G c (opp2 a)).degree s = 0 →
      (colorClassV G (flipWalkColor c p) a).degree s = 1 ∧
      (colorClassV G (flipWalkColor c p) (opp2 a)).degree s = 1) :=
  flipAltTrail_open_sub2reg G c hsub hst p htr hlen halt hsa_opp ht_opp

theorem twinC4_extend_of_G12_altTrail_repair_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {p w v1 v2 : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (c12 : Sym2 {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    {a : Fin 2}
    (hp_a2 : (colorClassV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ = 2)
    (hw_a2 : (colorClassV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
      ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ = 2)
    {t : {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} // x ≠ ⟨v1, h12⟩}}
    (T : ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
      ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)).Walk
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ t)
    (htr : T.IsTrail) (hlen : 1 ≤ T.length)
    (halt : IsAltWalk
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a T)
    (hacyc : ∀ j : Fin 2, (colorClassV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _))
      (flipWalkColor c12 T) j).IsAcyclic)
    (hcond : (∃ htp : t = ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩,
        Odd (htp ▸ T : ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
          ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)).Walk
          ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
          ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩).length) ∨
      (t ≠ ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ ∧
        (colorClassV
          ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _))
          c12 (opp2 (altEndColor a T.length))).degree t ≤ 1)) :
    HasTwoLF G :=
  twinC4_extend_of_G12_altTrail_repair hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    c12 hc12 hp_a2 hw_a2 T htr hlen halt hacyc hcond

theorem min_evenDeg24_G12_no_altTrail_repair_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G)
    {p w v1 v2 : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (c12 : Sym2 {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} // x ≠ ⟨v1, h12⟩} → Fin 2)
    (hc12 : IsLinearColoringV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) c12)
    {a : Fin 2}
    (hp_a2 : (colorClassV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
      ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ = 2)
    (hw_a2 : (colorClassV
      ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
        ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a).degree
      ⟨⟨w, hwv2.ne⟩, fun h => hwv1.ne (congrArg Subtype.val h)⟩ = 2) :
    ¬ ∃ (t : {x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} // x ≠ ⟨v1, h12⟩})
        (T : ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
          ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)).Walk
          ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ t),
        T.IsTrail ∧ 1 ≤ T.length ∧
        IsAltWalk
          ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)) c12 a T ∧
        (∀ j : Fin 2, (colorClassV
          ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
            ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _))
          (flipWalkColor c12 T) j).IsAcyclic) ∧
        ((∃ htp : t = ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩,
            Odd (htp ▸ T : ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
              ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _)).Walk
              ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩
              ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩).length) ∨
          (t ≠ ⟨⟨p, hpv2.ne⟩, fun h => hpv1.ne (congrArg Subtype.val h)⟩ ∧
            (colorClassV
              ((G.induce ({y : Fin n | y ≠ v2} : Set (Fin n))).induce
                ({x : {y : Fin n // y ∈ ({y : Fin n | y ≠ v2} : Set (Fin n))} | x ≠ ⟨v1, h12⟩} : Set _))
              c12 (opp2 (altEndColor a T.length))).degree t ≤ 1)) :=
  min_evenDeg24_G12_no_altTrail_repair hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw
    c12 hc12 hp_a2 hw_a2

theorem min_evenDeg24_edge_card_le_two_n_sub_four_fin {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hmin : IsMinEvenDeg24CE G) :
    2 ≤ n ∧ G.edgeFinset.card ≤ 2 * n - 4 :=
  min_evenDeg24_edge_card_le_two_n_sub_four G hmin

theorem min_evenDeg24_v2_card_ge_four_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : IsMinEvenDeg24CE G) :
    4 ≤ (Finset.univ.filter (fun v : Fin n => G.degree v = 2)).card :=
  min_evenDeg24_v2_card_ge_four G hmin

theorem twinC4_contract_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {p w v1 v2 : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) (hnpw : ¬ G.Adj p w)
    (hdisj : ∀ z : Fin n, G.Adj p z → G.Adj w z → z = v1 ∨ z = v2)
    (cH : Sym2 (Option (Rem4 p w v1 v2)) → Fin 2)
    (hcH : IsLinearColoringV (twinC4ContractGraph G p w v1 v2) cH) :
    HasTwoLF G :=
  twinC4_contract_extend_V hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw hnpw hdisj cH hcH

theorem min_evenDeg24_no_twodeg_twinC4_contract_fin {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hmin : IsMinEvenDeg24CE G) {p w v1 v2 : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hdisj : ∀ z : Fin n, G.Adj p z → G.Adj w z → z = v1 ∨ z = v2) :
    ¬ IsDegenerateV (twinC4ContractGraph G p w v1 v2) 2 :=
  min_evenDeg24_no_twodeg_twinC4_contract G hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw hdisj

theorem twinC4_common_nbr_star_extend_fin {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {p w v1 v2 x a b : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2) (hx4 : G.degree x = 4)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (hpx : G.Adj p x) (hwx : G.Adj w x)
    (hpa : G.Adj p a) (hwb : G.Adj w b)
    (h12 : v1 ≠ v2) (hpw : p ≠ w) (hnpw : ¬ G.Adj p w)
    (hxv1 : x ≠ v1) (hxv2 : x ≠ v2)
    (ha_ne : a ≠ v1 ∧ a ≠ v2 ∧ a ≠ x) (hna_w : ¬ G.Adj w a)
    (hb_ne : b ≠ v1 ∧ b ≠ v2 ∧ b ≠ x) (hnb_p : ¬ G.Adj p b) (hab : a ≠ b)
    (cstar : Sym2 (Option (Rem4 p w v1 v2)) → Fin 2)
    (hcstar : IsLinearColoringV
      (starGraph (G.induce ({z : Fin n | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set (Fin n)))
        ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩
        ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩) cstar)
    (hnot_opp_mono : ¬ ∃ k : Fin 2,
      cstar s(none, some ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩) = k ∧
      cstar s(none, some ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩) = k ∧
      (colorClassV (starGraph (G.induce ({z : Fin n | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set (Fin n)))
        ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩
        ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩) cstar (opp2 k)).degree
        (some ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩) = 2) :
    HasTwoLF G :=
  twinC4_common_nbr_star_extend_V hp4 hw4 hv1 hv2 hx4 hpv1 hwv1 hpv2 hwv2 hpx hwx hpa hwb
    h12 hpw hnpw hxv1 hxv2 ha_ne hna_w hb_ne hnb_p hab cstar hcstar hnot_opp_mono

theorem min_evenDeg24_common_nbr_star_opp_mono_fin {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hmin : IsMinEvenDeg24CE G) {p w v1 v2 x : Fin n}
    (hp4 : G.degree p = 4) (hw4 : G.degree w = 4)
    (hv1 : G.degree v1 = 2) (hv2 : G.degree v2 = 2)
    (hpv1 : G.Adj p v1) (hwv1 : G.Adj w v1)
    (hpv2 : G.Adj p v2) (hwv2 : G.Adj w v2)
    (h12 : v1 ≠ v2) (hpw : p ≠ w)
    (hpx : G.Adj p x) (hwx : G.Adj w x) (hxv1 : x ≠ v1) (hxv2 : x ≠ v2) :
    have hnpw : ¬ G.Adj p w :=
      (even24_twinC4_nonadj_and_sub G hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2 h12 hpw).1
    ∃ (a b : Fin n) (ha_ne : a ≠ v1 ∧ a ≠ v2 ∧ a ≠ x) (hb_ne : b ≠ v1 ∧ b ≠ v2 ∧ b ≠ x)
      (hpa : G.Adj p a) (hwb : G.Adj w b),
      ¬ G.Adj w a ∧ ¬ G.Adj p b ∧ a ≠ b ∧
      let H0 := G.induce ({z : Fin n | z ≠ v1 ∧ z ≠ v2 ∧ z ≠ p ∧ z ≠ w} : Set (Fin n))
      let xH : Rem4 p w v1 v2 := ⟨x, hxv1, hxv2, hpx.ne', hwx.ne'⟩
      let aH : Rem4 p w v1 v2 := ⟨a, ha_ne.1, ha_ne.2.1, hpa.ne', fun h => hnpw (h ▸ hpa)⟩
      let bH : Rem4 p w v1 v2 := ⟨b, hb_ne.1, hb_ne.2.1, fun h => hnpw (h ▸ hwb).symm, hwb.ne'⟩
      let Hz := starGraph H0 aH bH
      (∃ cstar : Sym2 (Option (Rem4 p w v1 v2)) → Fin 2, IsLinearColoringV Hz cstar) ∧
      (∀ cstar : Sym2 (Option (Rem4 p w v1 v2)) → Fin 2, IsLinearColoringV Hz cstar →
        ∃ k : Fin 2,
          (colorClassV Hz cstar k).degree none = 2 ∧
          (colorClassV Hz cstar (opp2 k)).degree (some xH) = 2) :=
  min_evenDeg24_common_nbr_star_opp_mono G hmin hp4 hw4 hv1 hv2 hpv1 hwv1 hpv2 hwv2
    h12 hpw hpx hwx hxv1 hxv2

end Arxiv200706066Even24AltContract
