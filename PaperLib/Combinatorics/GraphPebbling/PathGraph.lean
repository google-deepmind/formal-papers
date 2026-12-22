/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphPebbling.Rooted
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Exact Pebbling Numbers of Path Graphs and Separation Witnesses

This module establishes the exact rooted and global worst-case pebbling numbers of finite path
graphs `SimpleGraph.pathGraph n` (`1 ≤ n`), together with concrete separation witnesses on
`pathGraph 3` and the two-vertex edgeless graph `⊥ : SimpleGraph (Fin 2)`:

1. **Exact rooted path pebbling number**:
   `SimpleGraph.rootPebblingNumber_pathGraph`: $\pi(P_n, r) = 2^r + 2^{n - 1 - r} - 1$.
2. **Endpoint maximality and global path pebbling number**:
   `SimpleGraph.rootPebblingNumber_pathGraph_le_endpoints` and
   `SimpleGraph.pebblingNumber_pathGraph` ($\pi(P_n) = 2^{n - 1}$).
3. **Separation witnesses**:
   `SimpleGraph.pebblingNumber_bot_fin_two` ($\pi(\overline{K}_2) = \infty$) and
   `SimpleGraph.rootPebblingNumber_pathGraph_three_witness` ($\pi(P_3, 1) = 3 < 4 = \pi(P_3, 0)$).

## Main declarations

- `SimpleGraph.rootPebblingNumber_pathGraph`
- `SimpleGraph.rootPebblingNumber_pathGraph_le_endpoints`
- `SimpleGraph.pebblingNumber_pathGraph`
- `SimpleGraph.pebblingNumber_bot_fin_two`
- `SimpleGraph.rootPebblingNumber_pathGraph_three_witness`

## References

* Lingwen Li, *Applying Hurlbert's Linear Optimization Technique to Establish Bounds on Pebbling
  Numbers*, arXiv:2509.11024 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

private lemma sum_singleStack_mul {V : Type*} [Fintype V] (u : V) (c : ℕ) (w : V → ℕ) :
    ∑ x : V, pebblingSingleStack u c x * w x = c * w u := by
  classical
  rw [Fintype.sum_eq_single u (fun x hxu ↦ by simp [pebblingSingleStack_of_ne c hxu]),
    pebblingSingleStack_self]

private lemma sum_mul_le_of_pebblingSteps {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D D' : V → ℕ} (w : V → ℕ) (hw : ∀ {u v : V}, G.Adj u v → w v ≤ 2 * w u)
    (h : G.PebblingSteps D D') :
    ∑ x : V, D' x * w x ≤ ∑ x : V, D x * w x := by
  classical
  induction h using PebblingSteps.tail_induction_on with
  | refl => exact le_rfl
  | @tail D₁ D₂ _ hstep ih =>
    refine le_trans ?_ ih
    obtain ⟨u, v, hadj, hu, rfl⟩ := pebblingStep_iff_exists_pebblingMove.mp hstep
    have hne : u ≠ v := G.ne_of_adj hadj
    have hpt : ∀ x : V, pebblingMove D₁ u v x * w x + (if x = u then 2 * w u else 0) ≤
        D₁ x * w x + (if x = v then w v else 0) := fun x ↦ by
      obtain rfl | hxu := eq_or_ne x u
      · rw [pebblingMove_apply_source D₁ hne, Nat.sub_mul]
        have h2 : 2 * w x ≤ D₁ x * w x := Nat.mul_le_mul_right _ hu
        simp [hne]; omega
      · obtain rfl | hxv := eq_or_ne x v
        · simp [pebblingMove_apply_target, hxu, add_mul]
        · rw [pebblingMove_apply_of_ne D₁ hxu hxv]
          simp [hxu, hxv]
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
    have hstep_w : w v ≤ 2 * w u := hw hadj
    omega

private lemma pathGraph_reach_left {n : ℕ} (j : ℕ) (hj : j < n) (D : Fin n → ℕ) (t : ℕ)
    (ht : t * 2 ^ j ≤ ∑ x : Fin n, if x.val ≤ j then D x else 0) :
    ∃ D' : Fin n → ℕ, (pathGraph n).PebblingSteps D D' ∧ t ≤ D' ⟨j, hj⟩ := by
  induction j generalizing D t with
  | zero =>
    have h0 : ∑ x : Fin n, (if x.val ≤ 0 then D x else 0) = D ⟨0, hj⟩ := by
      have hfun : (fun x : Fin n ↦ if x.val ≤ 0 then D x else 0) =
          fun x : Fin n ↦ if x = ⟨0, hj⟩ then D x else 0 := by
        funext x; simp [Fin.ext_iff]
      rw [hfun, Finset.sum_ite_eq' Finset.univ ⟨0, hj⟩ D]; simp
    rw [h0, pow_zero, mul_one] at ht
    exact ⟨D, PebblingSteps.refl D, ht⟩
  | succ k ih =>
    let q : ℕ := D ⟨k + 1, hj⟩
    by_cases hqt : t ≤ q
    · exact ⟨D, PebblingSteps.refl D, hqt⟩
    · let Dle : Fin n → ℕ := fun x ↦ if x.val ≤ k then D x else 0
      let Dgt : Fin n → ℕ := fun x ↦ if k < x.val then D x else 0
      have hsplit : D = Dle + Dgt := funext fun x ↦ by
        by_cases hx : x.val ≤ k
        · simp [Dle, Dgt, hx]
        · have hx' : k < x.val := by omega
          simp [Dle, Dgt, hx, hx']
      have hsum_split : (∑ x : Fin n, if x.val ≤ k + 1 then D x else 0) =
          (∑ x : Fin n, if x.val ≤ k then Dle x else 0) + q := by
        have hite : ∀ x : Fin n, (if x.val ≤ k + 1 then D x else 0) =
            (if x.val ≤ k then Dle x else 0) + (if x = ⟨k + 1, hj⟩ then D x else 0) := by
          intro x; by_cases hx : x.val ≤ k
          · have hne : x ≠ ⟨k + 1, hj⟩ := fun h ↦ by
              have hv : x.val = k + 1 := congrArg Fin.val h; omega
            simp [Dle, hx, show x.val ≤ k + 1 by omega, hne]
          · by_cases heq : x = ⟨k + 1, hj⟩
            · subst heq; simp [Dle]
            · have hnev : x.val ≠ k + 1 := fun h ↦ heq (Fin.ext h)
              simp [Dle, hx, show ¬ x.val ≤ k + 1 by omega, heq]
        simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ ⟨k + 1, hj⟩ D]
        simp [q]
      have hqle : q ≤ q * 2 ^ (k + 1) := Nat.le_mul_of_pos_right q Nat.one_le_two_pow
      have hIH : (2 * (t - q)) * 2 ^ k ≤ ∑ x : Fin n, if x.val ≤ k then Dle x else 0 := by
        calc (2 * (t - q)) * 2 ^ k = (t - q) * (2 * 2 ^ k) := by rw [mul_assoc, mul_left_comm]
          _ = (t - q) * 2 ^ (k + 1) := by rw [pow_succ']
          _ = t * 2 ^ (k + 1) - q * 2 ^ (k + 1) := Nat.sub_mul t q _
          _ ≤ t * 2 ^ (k + 1) - q := Nat.sub_le_sub_left hqle _
          _ ≤ ∑ x : Fin n, if x.val ≤ k then Dle x else 0 := by omega
      obtain ⟨E, hreachE, hEk⟩ := ih (by omega) Dle (2 * (t - q)) hIH
      have hD_reach : (pathGraph n).PebblingSteps D (E + Dgt) := by
        rw [hsplit]; exact hreachE.add_right Dgt
      have hEk' : 2 * (t - q) ≤ (E + Dgt) ⟨k, by omega⟩ := by
        simp only [Pi.add_apply]; omega
      have hadj : (pathGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, hj⟩ :=
        pathGraph_adj.mpr (Or.inl rfl)
      obtain ⟨E', hreachE', _, hE'succ, _⟩ := PebblingSteps.transfer_mul hadj (t - q) hEk'
      refine ⟨E', hD_reach.trans hreachE', ?_⟩
      have hDgt_succ : Dgt ⟨k + 1, hj⟩ = q := by simp [Dgt, q]
      rw [hE'succ, Pi.add_apply, hDgt_succ]; omega

private lemma pathGraph_unsolvable_lower {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    ((2 ^ r.val + 2 ^ (n - 1 - r.val) - 1 : ℕ) : ℕ∞) ≤ (pathGraph n).rootPebblingNumber r := by
  classical
  let a : ℕ := r.val
  let b : ℕ := n - 1 - r.val
  let e0 : Fin n := ⟨0, hn⟩
  let en : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let D : Fin n → ℕ := pebblingSingleStack e0 (2 ^ a - 1) + pebblingSingleStack en (2 ^ b - 1)
  have hcnt : pebblingSize D = 2 ^ a + 2 ^ b - 2 := by
    have hpa : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have hpb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    simp only [D, pebblingSize_add, pebblingSize_pebblingSingleStack]; omega
  let wL : Fin n → ℕ := fun x ↦ if x.val < r.val then 2 ^ x.val else 0
  let wR : Fin n → ℕ := fun x ↦ if r.val < x.val then 2 ^ (n - 1 - x.val) else 0
  let ΦL : (Fin n → ℕ) → ℕ := fun F ↦ ∑ x : Fin n, F x * wL x
  let ΦR : (Fin n → ℕ) → ℕ := fun F ↦ ∑ x : Fin n, F x * wR x
  let Inv : (Fin n → ℕ) → Prop := fun F ↦ F r = 0 ∧ ΦL F < 2 ^ a ∧ ΦR F < 2 ^ b
  have hwL_step : ∀ {u v : Fin n}, (pathGraph n).Adj u v →
      (u ≠ r ∧ v ≠ r → wL v ≤ 2 * wL u) := fun {u v} hadj ⟨_, _⟩ ↦ by
    have hadj' := pathGraph_adj.mp hadj
    dsimp only [wL]
    split_ifs <;> try exact Nat.zero_le _
    · calc 2 ^ v.val ≤ 2 ^ (u.val + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = 2 * 2 ^ u.val := by rw [pow_succ']
    · have hu_lt : u.val < r.val := by omega
      contradiction
  have hwR_step : ∀ {u v : Fin n}, (pathGraph n).Adj u v →
      (u ≠ r ∧ v ≠ r → wR v ≤ 2 * wR u) := fun {u v} hadj ⟨_, _⟩ ↦ by
    have hadj' := pathGraph_adj.mp hadj
    dsimp only [wR]
    split_ifs <;> try exact Nat.zero_le _
    · calc 2 ^ (n - 1 - v.val) ≤ 2 ^ ((n - 1 - u.val) + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        _ = 2 * 2 ^ (n - 1 - u.val) := by rw [pow_succ']
    · have hu_gt : r.val < u.val := by omega
      contradiction
  have hInv_step : ∀ {D₁ D₂ : Fin n → ℕ}, (pathGraph n).PebblingStep D₁ D₂ → Inv D₁ → Inv D₂ := by
    intro D₁ D₂ hs ⟨hr0, hL1, hR1⟩
    obtain ⟨u, v, hadj, hu, rfl⟩ := pebblingStep_iff_exists_pebblingMove.mp hs
    have hne : u ≠ v := (pathGraph n).ne_of_adj hadj
    have hur : u ≠ r := fun h ↦ by rw [h, hr0] at hu; omega
    have hadj' := pathGraph_adj.mp hadj
    have hvr : v ≠ r := by
      intro hvr
      rw [hvr] at hadj'
      rcases hadj' with hu_left | hu_right
      · have hle : D₁ u * 2 ^ u.val ≤ ΦL D₁ := by
          have hwu : wL u = 2 ^ u.val := by
            dsimp only [wL]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
          dsimp only [ΦL]; rw [← hwu]
          exact Finset.single_le_sum (f := fun x ↦ D₁ x * wL x)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
        have h2a : 2 ^ a ≤ D₁ u * 2 ^ u.val := by
          rw [show a = u.val + 1 from hu_left.symm, pow_succ']
          exact Nat.mul_le_mul_right (2 ^ u.val) hu
        omega
      · have hle : D₁ u * 2 ^ (n - 1 - u.val) ≤ ΦR D₁ := by
          have hwu : wR u = 2 ^ (n - 1 - u.val) := by
            dsimp only [wR]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
          dsimp only [ΦR]; rw [← hwu]
          exact Finset.single_le_sum (f := fun x ↦ D₁ x * wR x)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
        have h2b : 2 ^ b ≤ D₁ u * 2 ^ (n - 1 - u.val) := by
          rw [show b = (n - 1 - u.val) + 1 by omega, pow_succ']
          exact Nat.mul_le_mul_right (2 ^ (n - 1 - u.val)) hu
        omega
    have hsum_step : ∀ (w : Fin n → ℕ), w v ≤ 2 * w u →
        ∑ x : Fin n, pebblingMove D₁ u v x * w x ≤ ∑ x : Fin n, D₁ x * w x := by
      intro w hw
      have hpt : ∀ x : Fin n, pebblingMove D₁ u v x * w x + (if x = u then 2 * w u else 0) ≤
          D₁ x * w x + (if x = v then w v else 0) := fun x ↦ by
        obtain rfl | hxu := eq_or_ne x u
        · rw [pebblingMove_apply_source D₁ hne, Nat.sub_mul]
          have h2 : 2 * w x ≤ D₁ x * w x := Nat.mul_le_mul_right _ hu
          simp [hne]; omega
        · obtain rfl | hxv := eq_or_ne x v
          · simp [pebblingMove_apply_target, hxu, add_mul]
          · rw [pebblingMove_apply_of_ne D₁ hxu hxv]
            simp [hxu, hxv]
      have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
      omega
    exact ⟨by rw [pebblingMove_apply_of_ne D₁ hur.symm hvr.symm, hr0],
      lt_of_le_of_lt (hsum_step wL (hwL_step hadj ⟨hur, hvr⟩)) hL1,
      lt_of_le_of_lt (hsum_step wR (hwR_step hadj ⟨hur, hvr⟩)) hR1⟩
  have hInvD : Inv D := by
    have h0r : pebblingSingleStack e0 (2 ^ a - 1) r = 0 := by
      obtain rfl | he := eq_or_ne e0 r
      · have ha0 : a = 0 := by simp [a, e0]
        simp [ha0]
      · exact pebblingSingleStack_of_ne _ he.symm
    have hnr : pebblingSingleStack en (2 ^ b - 1) r = 0 := by
      obtain rfl | he := eq_or_ne en r
      · have hb0 : b = 0 := by simp [b, en]
        simp [hb0]
      · exact pebblingSingleStack_of_ne _ he.symm
    have hL : ΦL D < 2 ^ a := by
      have hsplit : ΦL D = ∑ x : Fin n, pebblingSingleStack e0 (2 ^ a - 1) x * wL x +
          ∑ x : Fin n, pebblingSingleStack en (2 ^ b - 1) x * wL x := by
        simp only [ΦL, D, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hsplit, sum_singleStack_mul, sum_singleStack_mul]
      have hwen : wL en = 0 := by
        dsimp only [wL, en]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      rw [hwen, mul_zero, add_zero]
      by_cases hlt : e0.val < r.val
      · have hwe0 : wL e0 = 1 := by
          dsimp only [wL, e0]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, pow_zero]
        rw [hwe0, mul_one]
        exact Nat.sub_lt Nat.one_le_two_pow zero_lt_one
      · have ha0 : a = 0 := by dsimp only [a, e0] at hlt ⊢; omega
        have hwe0 : wL e0 = 0 := by
          dsimp only [wL]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt
        simp [hwe0, ha0]
    have hR : ΦR D < 2 ^ b := by
      have hsplit : ΦR D = ∑ x : Fin n, pebblingSingleStack e0 (2 ^ a - 1) x * wR x +
          ∑ x : Fin n, pebblingSingleStack en (2 ^ b - 1) x * wR x := by
        simp only [ΦR, D, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hsplit, sum_singleStack_mul, sum_singleStack_mul]
      have hwe0 : wR e0 = 0 := by
        dsimp only [wR, e0]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      rw [hwe0, mul_zero, zero_add]
      by_cases hlt : r.val < en.val
      · have hwen : wR en = 1 := by
          dsimp only [wR, en]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Nat.sub_self, pow_zero]
        rw [hwen, mul_one]
        exact Nat.sub_lt Nat.one_le_two_pow zero_lt_one
      · have hb0 : b = 0 := by dsimp only [b, en] at hlt ⊢; omega
        have hwen : wR en = 0 := by
          dsimp only [wR]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt
        simp [hwen, hb0]
    exact ⟨by simp [D, h0r, hnr], hL, hR⟩
  have hunsol : ¬ (pathGraph n).PebblingReachable D r := by
    rintro ⟨D', hreach, hr⟩
    have hInvD' : Inv D' := by
      clear hr
      induction hreach using PebblingSteps.tail_induction_on with
      | refl => exact hInvD
      | tail _ hs ih => exact hInv_step hs ih
    omega
  have hadd := add_one_le_rootPebblingNumber_of_blocking hcnt hunsol
  have hpa : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hpb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rwa [show 2 ^ a + 2 ^ b - 2 + 1 = 2 ^ a + 2 ^ b - 1 by omega] at hadd

/-- Exact rooted pebbling number of a path graph `P_n` (`1 ≤ n`):
$\pi(P_n, r) = 2^r + 2^{n - 1 - r} - 1$. -/
theorem rootPebblingNumber_pathGraph {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    (pathGraph n).rootPebblingNumber r = ((2 ^ r.val + 2 ^ (n - 1 - r.val) - 1 : ℕ) : ℕ∞) := by
  classical
  refine le_antisymm ?_ (pathGraph_unsolvable_lower hn r)
  rw [rootPebblingNumber_le_coe_iff, isRootPebblingUniversal_iff_forall]
  intro D hD
  by_cases hdr : 1 ≤ D r
  · exact canReachTarget_of_le hdr
  · have hdr0 : D r = 0 := by omega
    let SL : ℕ := ∑ x : Fin n, if x.val ≤ r.val then D x else 0
    let SR : ℕ := ∑ x : Fin n, if r.val ≤ x.val then D x else 0
    have hSLR : SL + SR = pebblingSize D + D r := by
      have hsum_eq : ∀ x : Fin n,
          (if x.val ≤ r.val then D x else 0) + (if r.val ≤ x.val then D x else 0) =
            D x + (if x = r then D x else 0) := by
        intro x; obtain rfl | hxr := eq_or_ne x r
        · simp
        · have hlt : x.val < r.val ∨ r.val < x.val := lt_or_gt_of_ne (fun h ↦ hxr (Fin.ext h))
          rcases hlt with h | h <;> simp [hxr, h.le, not_le.mpr h]
      dsimp only [SL, SR]
      rw [← Finset.sum_add_distrib]
      simp_rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ r D]
      simp [pebblingSize_def]
    rw [hD, hdr0, add_zero] at hSLR
    have hside : 2 ^ r.val ≤ SL ∨ 2 ^ (n - 1 - r.val) ≤ SR := by
      have hpa : 1 ≤ 2 ^ r.val := Nat.one_le_two_pow
      have hpb : 1 ≤ 2 ^ (n - 1 - r.val) := Nat.one_le_two_pow
      omega
    rcases hside with hL | hR
    · have hL' : 1 * 2 ^ r.val ≤ ∑ x : Fin n, if x.val ≤ r.val then D x else 0 := by
        simpa only [one_mul] using hL
      obtain ⟨D', hreach, hr'⟩ := pathGraph_reach_left r.val r.isLt D 1 hL'
      exact ⟨D', hreach, hr'⟩
    · let rev := TauCeti.pathGraphRevIso n
      have hrev_r : (rev r).val = n - 1 - r.val := by
        simp only [rev, TauCeti.pathGraphRevIso_apply, Fin.val_rev]; omega
      have hsum_rev : SR = ∑ y : Fin n, if y.val ≤ (rev r).val then (D ∘ rev.symm) y else 0 := by
        rw [← Fintype.sum_equiv rev.toEquiv (fun x ↦ if r.val ≤ x.val then D x else 0)
          (fun y ↦ if y.val ≤ (rev r).val then (D ∘ rev.symm) y else 0)]
        intro x
        have hle_iff : r.val ≤ x.val ↔ (rev x).val ≤ (rev r).val := by
          simp only [rev, TauCeti.pathGraphRevIso_apply, Fin.val_rev]; omega
        simp [hle_iff]
      rw [hsum_rev] at hR
      have hR' : 1 * 2 ^ (rev r).val ≤
          ∑ y : Fin n, if y.val ≤ (rev r).val then (D ∘ rev.symm) y else 0 := by
        simpa only [one_mul, hrev_r] using hR
      obtain ⟨E', hreachE, hEr⟩ :=
          pathGraph_reach_left (rev r).val (rev r).isLt (D ∘ rev.symm) 1 hR'
      exact (rev.pebblingReachable_iff).mp ⟨E', hreachE, hEr⟩

private lemma add_sub_one_le_mul {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x + y - 1 ≤ x * y := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hx
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hy
  simp only [Nat.add_mul, Nat.mul_add, one_mul, mul_one]; omega

/-- Endpoint maximality for path graphs: for `1 ≤ n` and any root `r : Fin n`,
$\pi(P_n, r) \le \pi(P_n, 0)$ and $\pi(P_n, r) \le \pi(P_n, n - 1)$. -/
theorem rootPebblingNumber_pathGraph_le_endpoints {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    (pathGraph n).rootPebblingNumber r ≤ (pathGraph n).rootPebblingNumber ⟨0, hn⟩ ∧
      (pathGraph n).rootPebblingNumber r ≤
        (pathGraph n).rootPebblingNumber ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rw [rootPebblingNumber_pathGraph hn r, rootPebblingNumber_pathGraph hn ⟨0, hn⟩,
    rootPebblingNumber_pathGraph hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩]
  have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  have h0 : 2 ^ (⟨0, hn⟩ : Fin n).val + 2 ^ (n - 1 - (⟨0, hn⟩ : Fin n).val) - 1 = 2 ^ (n - 1) := by
    simp only [pow_zero, Nat.sub_zero]; omega
  have hn1 : 2 ^ (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).val +
      2 ^ (n - 1 - (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).val) - 1 = 2 ^ (n - 1) := by
    simp only [Nat.sub_self, pow_zero]; omega
  have hbound : 2 ^ r.val + 2 ^ (n - 1 - r.val) - 1 ≤ 2 ^ (n - 1) := by
    calc 2 ^ r.val + 2 ^ (n - 1 - r.val) - 1
        ≤ 2 ^ r.val * 2 ^ (n - 1 - r.val) :=
          add_sub_one_le_mul Nat.one_le_two_pow Nat.one_le_two_pow
      _ = 2 ^ (r.val + (n - 1 - r.val)) := (pow_add 2 _ _).symm
      _ = 2 ^ (n - 1) := by rw [show r.val + (n - 1 - r.val) = n - 1 by omega]
  rw [h0, hn1]
  exact ⟨Nat.cast_le.mpr hbound, Nat.cast_le.mpr hbound⟩

/-- Exact classical pebbling number of a path graph `P_n` (`1 ≤ n`): $\pi(P_n) = 2^{n - 1}$. -/
theorem pebblingNumber_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).pebblingNumber = ((2 ^ (n - 1) : ℕ) : ℕ∞) := by
  have h0 : (pathGraph n).rootPebblingNumber ⟨0, hn⟩ = ((2 ^ (n - 1) : ℕ) : ℕ∞) := by
    rw [rootPebblingNumber_pathGraph hn ⟨0, hn⟩]
    have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    simp only [pow_zero, Nat.sub_zero]
    exact congrArg Nat.cast (by omega)
  refine le_antisymm ?_ ?_
  · rw [pebblingNumber_eq_iSup_rootPebblingNumber]
    exact iSup_le fun r ↦ (rootPebblingNumber_pathGraph_le_endpoints hn r).1.trans_eq h0
  · exact h0.symm.trans_le ((pathGraph n).rootPebblingNumber_le_pebblingNumber ⟨0, hn⟩)

/-- Separation witness: the edgeless graph on `Fin 2` has `pebblingNumber = ⊤`. -/
theorem pebblingNumber_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).pebblingNumber = ⊤ :=
  pebblingNumber_bot_of_nontrivial

/-- Separation witness: on `pathGraph 3`, the middle vertex `1` has strictly smaller rooted
pebbling number (`3`) than the endpoint `0` (`4`). -/
theorem rootPebblingNumber_pathGraph_three_witness :
    (pathGraph 3).rootPebblingNumber 1 = 3 ∧
      (pathGraph 3).rootPebblingNumber 0 = 4 ∧
      (pathGraph 3).rootPebblingNumber 1 < (pathGraph 3).rootPebblingNumber 0 := by
  have h1 : (pathGraph 3).rootPebblingNumber 1 = 3 := by
    rw [rootPebblingNumber_pathGraph (by omega) 1]
    exact congrArg Nat.cast (by decide)
  have h0 : (pathGraph 3).rootPebblingNumber 0 = 4 := by
    rw [rootPebblingNumber_pathGraph (by omega) 0]
    exact congrArg Nat.cast (by decide)
  exact ⟨h1, h0, by rw [h1, h0]; exact ENat.natCast_lt_natCast.mpr (by decide)⟩

end SimpleGraph
