/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssSpecialization

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Small-height hyperplane cover for unit equations

This module implements Engine A (the small-height regime) for the quantitative unit equation
`∑ i, (y i : K) = 1` in a division-group of rank at most `r` over a number field `K` (`2 ≤ n`):

* `exists_pow_prime_sub_sum_pow_eq_mul_and_nonarch_le`: Freshman's-Dream single-prime expansion
  `(∑ aᵢ)^p = (∑ aᵢ^p) + p * r` with uniform nonarchimedean bound `v r ≤ B ^ p`.
* `sum_pow_prime_eq_zero_of_absLogH_lt`: single odd-prime power preservation for small-height
  zero sums `∑ εᵢ zᵢ = 0` (`εᵢ ∈ {±1}`).
* `sum_pow_eq_zero_of_minFac_gt`: composite power preservation when every prime factor of `k`
  exceeds `s.card`.
* `subsum_eq_zero_of_pow_Q_eq`: Vandermonde partition into `Q = (s.card)!`-th power equivalence
  classes, each summing to zero.
* `exists_proper_subspaces_of_small_ball`: every `essSmallDelta n`-ball in `symLogH` around `c`
  is covered by at most `(essSmallN n)^2 * essSmallQ n` proper subspaces of `K ^ n`.
* `exists_proper_subspaces_small_height`: global small-height cover `{y ∈ T | symLogH y ≤ R₀}`
  by at most `(essSmallN n)^2 * essSmallQ n * (1 + 2 * R₀ / essSmallDelta n) ^ r` proper
  subspaces.
-/

public noncomputable section

open Finset Function Matrix Module NumberField Polynomial Submodule
open TauCeti TauCeti.GlobalNumberFields

namespace TauCeti

/-! ### Freshman's-Dream Single-Prime Identity -/

section FreshmansDream

private lemma nonarch_finset_sum_le {K ι : Type*} [CommRing K]
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.cons_induction with
  | empty => simpa using hB
  | cons x t hxt ih =>
    rw [Finset.sum_cons]
    refine (hv (f x) (∑ i ∈ t, f i)).trans (max_le ?_ ?_)
    · exact hf x (Finset.mem_cons_self x t)
    · exact ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)

private lemma abv_one_le_one {K : Type*} [CommRing K] (v : AbsoluteValue K ℝ) : v 1 ≤ 1 := by
  have hmul : v 1 = v 1 * v 1 := by simpa using v.map_mul 1 1
  rcases mul_eq_zero.mp (by linarith : v 1 * (v 1 - 1) = 0) with h | h <;> linarith

private lemma abv_pow_le {K : Type*} [CommRing K] (v : AbsoluteValue K ℝ) (y : K) (k : ℕ) :
    v (y ^ k) ≤ v y ^ k := by
  induction k with
  | zero => simpa using abv_one_le_one v
  | succ k ih =>
    rw [pow_succ, pow_succ, v.map_mul]
    exact mul_le_mul_of_nonneg_right ih (v.nonneg y)

private lemma abv_sum_le {K ι : Type*} [CommRing K] (v : AbsoluteValue K ℝ)
    (s : Finset ι) (f : ι → K) : v (∑ i ∈ s, f i) ≤ ∑ i ∈ s, v (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t hxt ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (v.add_le _ _).trans (add_le_add le_rfl ih)

private lemma nonarch_natCast_le_one {K : Type*} [CommRing K]
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (m : ℕ) :
    v (m : K) ≤ 1 := by
  induction m with
  | zero => rw [Nat.cast_zero, v.map_zero]; exact zero_le_one
  | succ m ih => rw [Nat.cast_succ]; exact (hv (m : K) 1).trans (max_le ih (abv_one_le_one v))

/-- **Freshman's-Dream single-prime identity with uniform nonarchimedean bound.** For any prime
`p` and finite family `a : ι → K` in a commutative ring `K`, there exists `r : K` (independent of
any absolute value) with `(∑ i ∈ s, a i) ^ p = (∑ i ∈ s, a i ^ p) + p * r` such that for every
nonarchimedean absolute value `v` on `K` and `B ≥ 0` bounding `v (a i)` on `s`, `v r ≤ B ^ p`. -/
theorem exists_pow_prime_sub_sum_pow_eq_mul_and_nonarch_le {K ι : Type*} [CommRing K]
    (s : Finset ι) (a : ι → K) {p : ℕ} (hp : p.Prime) :
    ∃ r : K,
      (∑ i ∈ s, a i) ^ p = (∑ i ∈ s, a i ^ p) + (p : K) * r ∧
      ∀ (v : AbsoluteValue K ℝ), IsNonarchimedean v →
        ∀ B : ℝ, 0 ≤ B → (∀ i ∈ s, v (a i) ≤ B) → v r ≤ B ^ p := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, ?_, fun v _ B hB _ ↦ by simpa using pow_nonneg hB p⟩
    simp [zero_pow hp.ne_zero]
  | cons x t hxt ih =>
    obtain ⟨r₁, hr₁_eq, hr₁_le⟩ := ih
    let S : K := ∑ i ∈ t, a i
    let r₂ : K := ∑ k ∈ Finset.range (p - 1),
      a x ^ (k + 1) * S ^ (p - (k + 1)) * ((p.choose (k + 1) / p : ℕ) : K)
    refine ⟨r₁ + r₂, ?_, ?_⟩
    · have hp_pos : 0 < p := hp.pos
      have hmid :
          ∑ k ∈ Finset.range (p - 1),
            a x ^ (k + 1) * S ^ (p - (k + 1)) * (p.choose (k + 1) : K) =
            (p : K) * r₂ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hdvd : p ∣ p.choose (k + 1) :=
          hp.dvd_choose_self (Nat.succ_ne_zero k) (by have := Finset.mem_range.mp hk; omega)
        have hcast : (p.choose (k + 1) : K) = (p : K) * ((p.choose (k + 1) / p : ℕ) : K) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
        rw [hcast]; ring
      have hbinom : (a x + S) ^ p = a x ^ p + S ^ p + (p : K) * r₂ := by
        rw [add_pow, Finset.sum_range_succ]
        have hrange := Finset.sum_range_succ'
          (fun k ↦ a x ^ k * S ^ (p - k) * (p.choose k : K)) (p - 1)
        rw [show p - 1 + 1 = p by omega] at hrange
        rw [hrange, hmid]
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
          one_mul, Nat.sub_zero, Nat.choose_zero_right]
        ring
      rw [Finset.sum_cons, Finset.sum_cons]
      change (a x + S) ^ p = a x ^ p + (∑ i ∈ t, a i ^ p) + (p : K) * (r₁ + r₂)
      rw [hbinom, hr₁_eq]; ring
    · intro v hv B hB ha
      have hS_le : v S ≤ B :=
        nonarch_finset_sum_le v hv t a hB fun i hi ↦ ha i (Finset.mem_cons_of_mem hi)
      have hr₁_b : v r₁ ≤ B ^ p :=
        hr₁_le v hv B hB fun i hi ↦ ha i (Finset.mem_cons_of_mem hi)
      have hr₂_b : v r₂ ≤ B ^ p := by
        refine nonarch_finset_sum_le v hv (Finset.range (p - 1)) _ (pow_nonneg hB p) fun k hk ↦ ?_
        have hklt : k + 1 ≤ p := by have := Finset.mem_range.mp hk; omega
        rw [v.map_mul, v.map_mul]
        have h1 : v (a x ^ (k + 1)) ≤ B ^ (k + 1) :=
          (abv_pow_le v _ _).trans
            (pow_le_pow_left₀ (v.nonneg _) (ha x (Finset.mem_cons_self x t)) (k + 1))
        have h2 : v (S ^ (p - (k + 1))) ≤ B ^ (p - (k + 1)) :=
          (abv_pow_le v _ _).trans (pow_le_pow_left₀ (v.nonneg _) hS_le (p - (k + 1)))
        have h3 : v ((p.choose (k + 1) / p : ℕ) : K) ≤ 1 := nonarch_natCast_le_one v hv _
        calc v (a x ^ (k + 1)) * v (S ^ (p - (k + 1))) * v ((p.choose (k + 1) / p : ℕ) : K)
            ≤ B ^ (k + 1) * B ^ (p - (k + 1)) * 1 :=
              mul_le_mul (mul_le_mul h1 h2 (v.nonneg _) (pow_nonneg hB _)) h3 (v.nonneg _)
                (mul_nonneg (pow_nonneg hB _) (pow_nonneg hB _))
          _ = B ^ ((k + 1) + (p - (k + 1))) := by rw [mul_one, ← pow_add]
          _ = B ^ p := by rw [Nat.add_sub_of_le hklt]
      exact (hv r₁ r₂).trans (max_le hr₁_b hr₂_b)

end FreshmansDream

/-! ### Prime-Power Preservation and Vandermonde Partition -/

section PrimePowerPreservation

variable {K : Type*} [Field K] [NumberField K]

private lemma one_le_prod_of_one_le {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ j ∈ s, 1 ≤ f j) : 1 ≤ ∏ j ∈ s, f j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t hxt ih =>
    rw [Finset.prod_cons]
    have hx := hf x (Finset.mem_cons_self x t)
    have ht := ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)
    nlinarith

private lemma single_le_prod_of_one_le {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ j ∈ s, 1 ≤ f j) {i : ι} (hi : i ∈ s) :
    f i ≤ ∏ j ∈ s, f j := by
  classical
  rw [← Finset.mul_prod_erase s f hi]
  exact le_mul_of_one_le_right (le_trans zero_le_one (hf i hi))
    (one_le_prod_of_one_le fun j hj ↦ hf j (Finset.mem_of_mem_erase hj))

private lemma rpow_max_one {x α : ℝ} (hx : 0 ≤ x) (hα : 0 < α) :
    (max 1 x) ^ α = max 1 (x ^ α) := by
  rcases le_total 1 x with h | h
  · rw [max_eq_right h, max_eq_right (Real.one_le_rpow h hα.le)]
  · rw [max_eq_left h, Real.one_rpow, max_eq_left (Real.rpow_le_one hx h hα.le)]

private lemma prod_max_one_pow_rpow {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) (p : ℕ) {α : ℝ} (hα : 0 < α) :
    ((∏ i ∈ s, max 1 (g i)) ^ p) ^ α = (∏ i ∈ s, max 1 (g i ^ α)) ^ p := by
  have hB : 0 ≤ ∏ i ∈ s, max 1 (g i) :=
    Finset.prod_nonneg fun i _ ↦ le_trans zero_le_one (le_max_left 1 _)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hB, mul_comm, Real.rpow_mul hB, Real.rpow_natCast]
  congr 1
  rw [← Real.finsetProd_rpow s _ fun i _ ↦ le_trans zero_le_one (le_max_left 1 _)]
  exact Finset.prod_congr rfl fun i hi ↦ rpow_max_one (hg i hi) hα

private lemma log_max_one_eq_max_zero_log {x : ℝ} (hx : 0 ≤ x) :
    Real.log (max 1 x) = max 0 (Real.log x) := by
  rcases le_total 1 x with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]
  · rw [max_eq_left h, Real.log_one, max_eq_left (Real.log_nonpos hx h)]

private lemma absLogH_prod_le {ι : Type*} (s : Finset ι) (f : ι → K) :
    absLogH (∏ i ∈ s, f i) ≤ ∑ i ∈ s, absLogH (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t hxt ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (absLogH_mul_le _ _).trans (add_le_add le_rfl ih)

/-- **Single-prime power preservation.** If `∑ i ∈ s, (ε i : K) * z i = 0` with `ε i ∈ {±1}`,
`p` is an odd prime, and `p * ∑ i ∈ s, absLogH (z i) < log (p / s.card)`, then
`∑ i ∈ s, (ε i : K) * (z i) ^ p = 0`. -/
theorem sum_pow_prime_eq_zero_of_absLogH_lt {ι : Type*}
    (s : Finset ι) (ε : ι → ℤ) (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1)
    (z : ι → K) (hsum : ∑ i ∈ s, (ε i : K) * z i = 0)
    {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hlt : (p : ℝ) * (∑ i ∈ s, absLogH (z i)) < Real.log ((p : ℝ) / (s.card : ℝ))) :
    ∑ i ∈ s, (ε i : K) * (z i) ^ p = 0 := by
  classical
  let S : K := ∑ i ∈ s, (ε i : K) * (z i) ^ p
  by_contra hS
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hS (by simp [hemp])
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_odd : Odd p := hp.odd_of_ne_two hodd
  let a : ι → K := fun i ↦ (ε i : K) * z i
  have ha_pow : ∀ i ∈ s, a i ^ p = (ε i : K) * (z i) ^ p := by
    intro i hi
    simp only [a, mul_pow]
    rcases hε i hi with h1 | hm1
    · simp [h1]
    · simp [hm1, hp_odd.neg_one_pow]
  obtain ⟨r, hr_eq, hr_le⟩ := exists_pow_prime_sub_sum_pow_eq_mul_and_nonarch_le s a hp
  have hS_eq : S = -((p : K) * r) := by
    have h0 : (∑ i ∈ s, a i) ^ p = 0 := by
      have : ∑ i ∈ s, a i = 0 := hsum
      rw [this, zero_pow hp.ne_zero]
    have hsum_pow : ∑ i ∈ s, a i ^ p = S := Finset.sum_congr rfl ha_pow
    rw [h0, hsum_pow] at hr_eq
    exact eq_neg_of_add_eq_zero_left hr_eq.symm
  have hr_ne : r ≠ 0 := by
    intro hr0
    apply hS
    change S = 0
    rw [hS_eq, hr0, mul_zero, neg_zero]
  have hDpos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  let arch : Place K → ℝ := fun v ↦ match v with
    | Sum.inl _ => 0
    | Sum.inr w => ((w.mult : ℝ) / Module.finrank ℚ K) * Real.log ((s.card : ℝ) / (p : ℝ))
  have hpt : ∀ v : Place K,
      Real.log (normAbs v S) ≤
        Real.log (normAbs v (p : K)) + arch v +
          (p : ℝ) * ∑ i ∈ s, max 0 (Real.log (normAbs v (z i))) := by
    intro v
    cases v with
    | inl 𝔭 =>
      let abv := NumberField.HeightOneSpectrum.adicAbv K 𝔭
      have hna : IsNonarchimedean abv := NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K 𝔭
      let B : ℝ := ∏ i ∈ s, max 1 (abv (z i))
      have hB_pos : 0 < B :=
        Finset.prod_pos fun i _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      have ha_le : ∀ i ∈ s, abv (a i) ≤ B := by
        intro i hi
        have habv_a : abv (a i) = abv (z i) := by
          simp only [a, abv.map_mul]
          rcases hε i hi with h1 | hm1
          · simp [h1]
          · simp [hm1]
        rw [habv_a]
        exact (le_max_right 1 _).trans
          (single_le_prod_of_one_le (fun j _ ↦ le_max_left 1 (abv (z j))) hi)
      have hr_abv : abv r ≤ B ^ p := hr_le abv hna B hB_pos.le ha_le
      have hα_pos : (0 : ℝ) < 1 / Module.finrank ℚ K := by positivity
      have hr_norm : normAbs (Sum.inl 𝔭) r ≤
          (∏ i ∈ s, max 1 (normAbs (Sum.inl 𝔭) (z i))) ^ p := by
        rw [normAbs_inl]
        calc abv r ^ ((1 : ℝ) / Module.finrank ℚ K)
            ≤ (B ^ p) ^ ((1 : ℝ) / Module.finrank ℚ K) :=
              Real.rpow_le_rpow (abv.nonneg r) hr_abv hα_pos.le
          _ = (∏ i ∈ s, max 1 (normAbs (Sum.inl 𝔭) (z i))) ^ p := by
              simpa only [B, normAbs_inl] using
                prod_max_one_pow_rpow s (fun i ↦ abv (z i)) (fun i _ ↦ abv.nonneg _) p hα_pos
      have hS_norm : normAbs (Sum.inl 𝔭) S =
          normAbs (Sum.inl 𝔭) (p : K) * normAbs (Sum.inl 𝔭) r := by
        rw [hS_eq, normAbs_neg, map_mul]
      have hlog_r : Real.log (normAbs (Sum.inl 𝔭) r) ≤
          (p : ℝ) * ∑ i ∈ s, max 0 (Real.log (normAbs (Sum.inl 𝔭) (z i))) := by
        have h1 := Real.log_le_log (normAbs_pos (Sum.inl 𝔭) hr_ne) hr_norm
        rw [Real.log_pow, Real.log_prod fun i _ ↦
          (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne'] at h1
        refine h1.trans_eq ?_
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦
          log_max_one_eq_max_zero_log (normAbs_nonneg (Sum.inl 𝔭) (z i))
      rw [hS_norm, Real.log_mul (normAbs_pos _ hpK_ne).ne' (normAbs_pos _ hr_ne).ne']
      simp only [arch, add_zero]
      linarith
    | inr w =>
      have hm_pos : (0 : ℝ) < w.mult :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero InfinitePlace.mult_ne_zero)
      have hα_pos : (0 : ℝ) < (w.mult : ℝ) / Module.finrank ℚ K := div_pos hm_pos hDpos
      let B : ℝ := ∏ i ∈ s, max 1 (w (z i))
      have hB_pos : 0 < B :=
        Finset.prod_pos fun i _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      have hw_sum : w S ≤ ∑ i ∈ s, w ((ε i : K) * (z i) ^ p) := abv_sum_le w.val s _
      have hw_le : w S ≤ (s.card : ℝ) * B ^ p := by
        calc w S ≤ ∑ i ∈ s, w ((ε i : K) * (z i) ^ p) := hw_sum
          _ ≤ ∑ _i ∈ s, B ^ p := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hw_term : w ((ε i : K) * (z i) ^ p) = w (z i) ^ p := by
                rw [map_mul, map_pow]
                rcases hε i hi with h1 | hm1
                · simp [h1]
                · have hwneg : w ((-1 : ℤ) : K) = 1 := by
                    rw [← InfinitePlace.norm_embedding_eq]
                    simp
                  rw [hm1, hwneg, one_mul]
              rw [hw_term]
              refine pow_le_pow_left₀ (apply_nonneg w _) ?_ p
              exact (le_max_right 1 _).trans
                (single_le_prod_of_one_le (fun j _ ↦ le_max_left 1 (w (z j))) hi)
          _ = (s.card : ℝ) * B ^ p := by simp
      have hS_norm : normAbs (Sum.inr w) S ≤
          (s.card : ℝ) ^ ((w.mult : ℝ) / Module.finrank ℚ K) *
            (∏ i ∈ s, max 1 (normAbs (Sum.inr w) (z i))) ^ p := by
        rw [normAbs_inr]
        calc w S ^ ((w.mult : ℝ) / Module.finrank ℚ K)
            ≤ ((s.card : ℝ) * B ^ p) ^ ((w.mult : ℝ) / Module.finrank ℚ K) :=
              Real.rpow_le_rpow (apply_nonneg w S) hw_le hα_pos.le
          _ = (s.card : ℝ) ^ ((w.mult : ℝ) / Module.finrank ℚ K) *
                (B ^ p) ^ ((w.mult : ℝ) / Module.finrank ℚ K) :=
              Real.mul_rpow hcard_pos.le (pow_nonneg hB_pos.le p)
          _ = (s.card : ℝ) ^ ((w.mult : ℝ) / Module.finrank ℚ K) *
                (∏ i ∈ s, max 1 (normAbs (Sum.inr w) (z i))) ^ p := by
              congr 1
              simpa only [B, normAbs_inr] using
                prod_max_one_pow_rpow s (fun i ↦ w (z i)) (fun i _ ↦ apply_nonneg w _) p hα_pos
      have hlog_S : Real.log (normAbs (Sum.inr w) S) ≤
          ((w.mult : ℝ) / Module.finrank ℚ K) * Real.log (s.card : ℝ) +
            (p : ℝ) * ∑ i ∈ s, max 0 (Real.log (normAbs (Sum.inr w) (z i))) := by
        have hpos_card : 0 < (s.card : ℝ) ^ ((w.mult : ℝ) / Module.finrank ℚ K) :=
          Real.rpow_pos_of_pos hcard_pos _
        have hpos_prod : 0 < (∏ i ∈ s, max 1 (normAbs (Sum.inr w) (z i))) ^ p :=
          pow_pos (Finset.prod_pos fun i _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) p
        have h1 := Real.log_le_log (normAbs_pos (Sum.inr w) hS) hS_norm
        rw [Real.log_mul hpos_card.ne' hpos_prod.ne', Real.log_rpow hcard_pos,
          Real.log_pow, Real.log_prod fun i _ ↦
            (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne'] at h1
        refine h1.trans_eq ?_
        congr 2
        exact Finset.sum_congr rfl fun i _ ↦
          log_max_one_eq_max_zero_log (normAbs_nonneg (Sum.inr w) (z i))
      have hlog_p : Real.log (normAbs (Sum.inr w) (p : K)) =
          ((w.mult : ℝ) / Module.finrank ℚ K) * Real.log (p : ℝ) := by
        have hwp : w (p : K) = (p : ℝ) := by
          rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
        rw [normAbs_inr, hwp, Real.log_rpow hp_pos]
      have harch_eq : Real.log (normAbs (Sum.inr w) (p : K)) + arch (Sum.inr w) =
          ((w.mult : ℝ) / Module.finrank ℚ K) * Real.log (s.card : ℝ) := by
        simp only [arch, hlog_p, Real.log_div hcard_pos.ne' hp_pos.ne']
        ring
      rw [harch_eq]
      exact hlog_S
  have hsupp_arch : Function.HasFiniteSupport arch := by
    refine (Set.finite_range (Sum.inr : InfinitePlace K → Place K)).subset fun v hv ↦ ?_
    cases v with
    | inl _ => exact (hv rfl).elim
    | inr w => exact ⟨w, rfl⟩
  have hsum_arch : ∑ᶠ v : Place K, arch v = Real.log ((s.card : ℝ) / (p : ℝ)) := by
    let sInf : Finset (Place K) := Finset.univ.image Sum.inr
    rw [finsum_eq_sum_of_support_subset _ (s := sInf)]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ Sum.inr.inj h]
      simp only [arch, ← Finset.sum_mul, ← Finset.sum_div]
      have hmult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = Module.finrank ℚ K := by
        exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
      rw [hmult, div_self hDpos.ne', one_mul]
    · intro v hv
      cases v with
      | inl _ => exact (hv rfl).elim
      | inr w => exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ w)
  let sZ : Finset (Place K) :=
    s.biUnion fun i ↦ (hasFiniteSupport_posLog_normAbs (z i)).toFinset
  have hsZ : ∀ i ∈ s,
      Function.support (fun v : Place K ↦ max 0 (Real.log (normAbs v (z i)))) ⊆
        (sZ : Set (Place K)) := fun i hi v hv ↦ by
    simp only [Finset.mem_coe, sZ, Finset.mem_biUnion]
    exact ⟨i, hi, (Set.Finite.mem_toFinset (hasFiniteSupport_posLog_normAbs (z i))).mpr hv⟩
  have hsub_z : Function.support
      (fun v : Place K ↦ (p : ℝ) * ∑ i ∈ s, max 0 (Real.log (normAbs v (z i)))) ⊆
        (sZ : Set (Place K)) := fun v hv ↦ by
    by_contra hvsZ
    apply hv
    have hzero : ∑ i ∈ s, max 0 (Real.log (normAbs v (z i))) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by by_contra hne; exact hvsZ (hsZ i hi hne)
    simp [hzero]
  have hsupp_zsum : Function.HasFiniteSupport
      (fun v : Place K ↦ (p : ℝ) * ∑ i ∈ s, max 0 (Real.log (normAbs v (z i)))) :=
    sZ.finite_toSet.subset hsub_z
  have hsum_z : (∑ᶠ v : Place K, (p : ℝ) * ∑ i ∈ s, max 0 (Real.log (normAbs v (z i)))) =
      (p : ℝ) * ∑ i ∈ s, absLogH (z i) := by
    rw [finsum_eq_sum_of_support_subset _ (s := sZ) hsub_z, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [absLogH_eq_finsum_posLog_normAbs, finsum_eq_sum_of_support_subset _ (s := sZ) (hsZ i hi)]
  have htotal : (0 : ℝ) ≤ Real.log ((s.card : ℝ) / (p : ℝ)) +
      (p : ℝ) * ∑ i ∈ s, absLogH (z i) := by
    calc (0 : ℝ) = ∑ᶠ v : Place K, Real.log (normAbs v S) := (finsum_log_normAbs S).symm
      _ ≤ ∑ᶠ v : Place K,
            (Real.log (normAbs v (p : K)) + arch v +
              (p : ℝ) * ∑ i ∈ s, max 0 (Real.log (normAbs v (z i)))) :=
          finsum_le_finsum (hasFiniteSupport_log_normAbs S)
            (((hasFiniteSupport_log_normAbs (p : K)).add hsupp_arch).add hsupp_zsum) hpt
      _ = (∑ᶠ v : Place K, (Real.log (normAbs v (p : K)) + arch v)) +
            ∑ᶠ v : Place K, (p : ℝ) * ∑ i ∈ s, max 0 (Real.log (normAbs v (z i))) :=
          finsum_add_distrib ((hasFiniteSupport_log_normAbs (p : K)).add hsupp_arch) hsupp_zsum
      _ = ((∑ᶠ v : Place K, Real.log (normAbs v (p : K))) + ∑ᶠ v : Place K, arch v) +
            ∑ᶠ v : Place K, (p : ℝ) * ∑ i ∈ s, max 0 (Real.log (normAbs v (z i))) := by
          rw [finsum_add_distrib (hasFiniteSupport_log_normAbs (p : K)) hsupp_arch]
      _ = Real.log ((s.card : ℝ) / (p : ℝ)) + (p : ℝ) * ∑ i ∈ s, absLogH (z i) := by
          rw [finsum_log_normAbs (p : K), zero_add, hsum_arch, hsum_z]
  have hlog_neg : Real.log ((s.card : ℝ) / (p : ℝ)) = -Real.log ((p : ℝ) / (s.card : ℝ)) := by
    rw [Real.log_div hcard_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hcard_pos.ne']
    ring
  rw [hlog_neg] at htotal
  linarith

/-- **Composite power preservation.** If `2 ≤ s.card`, `ε i ∈ {±1}`, `∑ i ∈ s, (ε i : K) * z i = 0`,
`0 < k`, every prime factor `p ∣ k` satisfies `s.card < p`, and
`k * ∑ i ∈ s, absLogH (z i) < 1 / (s.card + 1)`, then `∑ i ∈ s, (ε i : K) * (z i) ^ k = 0`. -/
theorem sum_pow_eq_zero_of_minFac_gt {ι : Type*}
    (s : Finset ι) (hs : 2 ≤ s.card) (ε : ι → ℤ) (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1)
    (z : ι → K) (hsum : ∑ i ∈ s, (ε i : K) * z i = 0)
    {k : ℕ} (hk : 0 < k) (hdiv : ∀ p : ℕ, p.Prime → p ∣ k → s.card < p)
    (hlt : (k : ℝ) * (∑ i ∈ s, absLogH (z i)) < 1 / ((s.card : ℝ) + 1)) :
    ∑ i ∈ s, (ε i : K) * (z i) ^ k = 0 := by
  induction k using Nat.strong_induction_on generalizing z with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      simpa using hsum
    · let p : ℕ := k.minFac
      have hp : p.Prime := Nat.minFac_prime hk1
      have hpk : p ∣ k := Nat.minFac_dvd k
      have hpgt : s.card < p := hdiv p hp hpk
      have hodd : p ≠ 2 := by omega
      have hple : p ≤ k := Nat.le_of_dvd hk hpk
      have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_lb : 1 / ((s.card : ℝ) + 1) ≤ Real.log ((p : ℝ) / (s.card : ℝ)) := by
        have hstep1 : 1 / ((s.card : ℝ) + 1) ≤ Real.log (((s.card : ℝ) + 1) / (s.card : ℝ)) := by
          have hpos : 0 < (s.card : ℝ) / ((s.card : ℝ) + 1) := by positivity
          have hle := Real.log_le_sub_one_of_pos hpos
          have hsub : (s.card : ℝ) / ((s.card : ℝ) + 1) - 1 = -(1 / ((s.card : ℝ) + 1)) := by
            field_simp [hcard_pos.ne']
            ring
          have hlog_inv : Real.log (((s.card : ℝ) + 1) / (s.card : ℝ)) =
              -Real.log ((s.card : ℝ) / ((s.card : ℝ) + 1)) := by
            rw [Real.log_div (by positivity) hcard_pos.ne',
              Real.log_div hcard_pos.ne' (by positivity)]
            ring
          linarith
        have hstep2 : Real.log (((s.card : ℝ) + 1) / (s.card : ℝ)) ≤
            Real.log ((p : ℝ) / (s.card : ℝ)) :=
          Real.log_le_log (by positivity)
            (div_le_div_of_nonneg_right (by exact_mod_cast hpgt) hcard_pos.le)
        exact hstep1.trans hstep2
      have hsum_nn : 0 ≤ ∑ i ∈ s, absLogH (z i) :=
        Finset.sum_nonneg fun i _ ↦ absLogH_nonneg (z i)
      have hlt_p : (p : ℝ) * (∑ i ∈ s, absLogH (z i)) < Real.log ((p : ℝ) / (s.card : ℝ)) :=
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast hple) hsum_nn).trans_lt hlt).trans_le
          hlog_lb
      have hsum_p : ∑ i ∈ s, (ε i : K) * (z i) ^ p = 0 :=
        sum_pow_prime_eq_zero_of_absLogH_lt s ε hε z hsum hp hodd hlt_p
      let m : ℕ := k / p
      have hpm : p * m = k := Nat.mul_div_cancel' hpk
      have hm_lt : m < k := Nat.div_lt_self hk hp.one_lt
      have hm_pos : 0 < m := Nat.div_pos hple hp.pos
      have hm_div : ∀ q : ℕ, q.Prime → q ∣ m → s.card < q := fun q hq hqm ↦
        hdiv q hq (hqm.trans ⟨p, by rw [mul_comm, hpm]⟩)
      have hm_hlt : (m : ℝ) * (∑ i ∈ s, absLogH ((z i) ^ p)) < 1 / ((s.card : ℝ) + 1) := by
        have hEq : (m : ℝ) * (∑ i ∈ s, absLogH ((z i) ^ p)) =
            (k : ℝ) * (∑ i ∈ s, absLogH (z i)) := by
          simp_rw [absLogH_pow]
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (m : ℝ) (p : ℝ)]
          have hkcast : (p : ℝ) * (m : ℝ) = (k : ℝ) := by exact_mod_cast hpm
          rw [hkcast]
        rwa [hEq]
      have hrec := ih m hm_lt (fun i ↦ (z i) ^ p) hsum_p hm_pos hm_div hm_hlt
      refine Eq.trans ?_ hrec
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, hpm]

/-- **Vandermonde equivalence-class partition.** For `N = s.card ≥ 2` and `Q = N!`, if
`∑ i ∈ s, (ε i : K) * z i = 0` (`ε i ∈ {±1}`) and
`(1 + N * Q) * ∑ i ∈ s, absLogH (z i) < 1 / (N + 1)`, then every fiber
`t = {i ∈ s | (z i) ^ Q = α}` independently sums to zero. -/
theorem subsum_eq_zero_of_pow_Q_eq {ι : Type*}
    (s : Finset ι) (hs : 2 ≤ s.card) (ε : ι → ℤ) (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1)
    (z : ι → K) (hsum : ∑ i ∈ s, (ε i : K) * z i = 0)
    (hlt : (1 + (s.card : ℝ) * (s.card.factorial : ℝ)) * (∑ i ∈ s, absLogH (z i)) <
      1 / ((s.card : ℝ) + 1))
    (α : K) (t : Finset ι) (ht : ∀ i, i ∈ t ↔ i ∈ s ∧ (z i) ^ s.card.factorial = α) :
    ∑ i ∈ t, (ε i : K) * z i = 0 := by
  classical
  let N : ℕ := s.card
  let Q : ℕ := N.factorial
  have hpow_zero : ∀ m : ℕ, m < N →
      ∑ i ∈ s, ((ε i : K) * z i) * ((z i) ^ Q) ^ m = 0 := by
    intro m hm
    let k : ℕ := 1 + m * Q
    have hk_pos : 0 < k := by positivity
    have hk_div : ∀ p : ℕ, p.Prime → p ∣ k → s.card < p := by
      intro p hp hpk
      by_contra hle
      have hpQ : p ∣ Q := Nat.dvd_factorial hp.pos (by omega)
      exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_right hpQ m)).mp hpk)
    have hsum_nn : 0 ≤ ∑ i ∈ s, absLogH (z i) :=
      Finset.sum_nonneg fun i _ ↦ absLogH_nonneg (z i)
    have hk_le : (k : ℝ) ≤ 1 + (N : ℝ) * (Q : ℝ) := by
      have h1 : k ≤ 1 + N * Q := Nat.add_le_add_left (Nat.mul_le_mul_right Q hm.le) 1
      exact_mod_cast h1
    have hk_hlt : (k : ℝ) * (∑ i ∈ s, absLogH (z i)) < 1 / ((s.card : ℝ) + 1) :=
      (mul_le_mul_of_nonneg_right hk_le hsum_nn).trans_lt hlt
    have hres := sum_pow_eq_zero_of_minFac_gt s hs ε hε z hsum hk_pos hk_div hk_hlt
    refine Eq.trans ?_ hres
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, ← pow_mul, mul_comm Q m, ← pow_succ']
    rw [show m * Q + 1 = k by dsimp only [k]; omega]
  let vals : Finset K := s.image fun i ↦ (z i) ^ Q
  let M : ℕ := vals.card
  have hMN : M ≤ N := Finset.card_image_le
  let e : Fin M ≃ {a // a ∈ vals} := (Fintype.equivFinOfCardEq (Fintype.card_coe vals)).symm
  let f : Fin M → K := fun j ↦ (e j).val
  let v : Fin M → K := fun j ↦ ∑ i ∈ s.filter (fun i ↦ (z i) ^ Q = f j), (ε i : K) * z i
  have hf_inj : Function.Injective f := fun j₁ j₂ hj ↦ e.injective (Subtype.ext hj)
  have hfv : ∀ m : Fin M, ∑ j : Fin M, v j * f j ^ (m : ℕ) = 0 := by
    intro m
    have h0 : ∑ i ∈ s, ((ε i : K) * z i) * ((z i) ^ Q) ^ (m : ℕ) = 0 :=
      hpow_zero m.val (lt_of_lt_of_le m.isLt hMN)
    have hfib : ∑ a ∈ vals, ∑ i ∈ s.filter (fun i ↦ (z i) ^ Q = a),
        ((ε i : K) * z i) * ((z i) ^ Q) ^ (m : ℕ) = 0 := by
      rw [Finset.sum_fiberwise_of_maps_to (t := vals)
        (fun i hi ↦ Finset.mem_image_of_mem _ hi), h0]
    have hpull : ∑ a ∈ vals,
        (∑ i ∈ s.filter (fun i ↦ (z i) ^ Q = a), (ε i : K) * z i) * a ^ (m : ℕ) = 0 := by
      refine Eq.trans ?_ hfib
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    have hcoe : ∑ a : {a // a ∈ vals},
        (∑ i ∈ s.filter (fun i ↦ (z i) ^ Q = a.val), (ε i : K) * z i) * a.val ^ (m : ℕ) = 0 := by
      rw [Finset.sum_coe_sort vals (fun a ↦
        (∑ i ∈ s.filter (fun i ↦ (z i) ^ Q = a), (ε i : K) * z i) * a ^ (m : ℕ))]
      exact hpull
    exact (Fintype.sum_equiv e (fun j : Fin M ↦ v j * f j ^ (m : ℕ))
      (fun a : {a // a ∈ vals} ↦
        (∑ i ∈ s.filter (fun i ↦ (z i) ^ Q = a.val), (ε i : K) * z i) * a.val ^ (m : ℕ))
      (fun _ ↦ rfl)).trans hcoe
  have hv0 : v = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hfv
  have ht_eq : t = s.filter (fun i ↦ (z i) ^ Q = α) := by ext i; simp [ht, Q, N]
  rw [ht_eq]
  by_cases hα : α ∈ vals
  · let j : Fin M := e.symm ⟨α, hα⟩
    have hfj : f j = α := by simp [f, j]
    simpa [v, hfj] using congrFun hv0 j
  · have hemp : s.filter (fun i ↦ (z i) ^ Q = α) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hi hEq
      exact hα (Finset.mem_image.mpr ⟨i, hi, hEq⟩)
    simp [hemp]

end PrimePowerPreservation

/-! ### Small-Ball and Global Small-Height Hyperplane Covers -/

section SmallHeightCover

/-- Permutation count `N(n) = (n + 1)!` in the `(n + 1) × (n + 1)` small-height determinant. -/
def essSmallN (n : ℕ) : ℕ := (n + 1).factorial

theorem essSmallN_def (n : ℕ) : essSmallN n = (n + 1).factorial := by rfl

@[simp]
theorem essSmallN_pos (n : ℕ) : 0 < essSmallN n := by
  rw [essSmallN_def]
  exact Nat.factorial_pos _

@[simp]
theorem essSmallN_ne_zero (n : ℕ) : essSmallN n ≠ 0 := (essSmallN_pos n).ne'

/-- Exponent `Q(n) = N(n)! = ((n + 1)!)!` for Vandermonde equivalence-class splitting. -/
def essSmallQ (n : ℕ) : ℕ := (essSmallN n).factorial

theorem essSmallQ_def (n : ℕ) : essSmallQ n = (essSmallN n).factorial := by rfl

@[simp]
theorem essSmallQ_pos (n : ℕ) : 0 < essSmallQ n := by
  rw [essSmallQ_def]
  exact Nat.factorial_pos _

@[simp]
theorem essSmallQ_ne_zero (n : ℕ) : essSmallQ n ≠ 0 := (essSmallQ_pos n).ne'

/-- Ball radius `δ(n)` guaranteeing Vandermonde power-class splitting on every `δ(n)`-ball. -/
def essSmallDelta (n : ℕ) : ℝ :=
  1 / (2 * (n : ℝ) * (essSmallN n : ℝ) * ((essSmallN n : ℝ) + 1) *
    (1 + (essSmallN n : ℝ) * (essSmallQ n : ℝ)))

theorem essSmallDelta_def (n : ℕ) :
    essSmallDelta n =
      1 / (2 * (n : ℝ) * (essSmallN n : ℝ) * ((essSmallN n : ℝ) + 1) *
        (1 + (essSmallN n : ℝ) * (essSmallQ n : ℝ))) := by rfl

theorem essSmallDelta_pos {n : ℕ} (hn : 2 ≤ n) : 0 < essSmallDelta n := by
  rw [essSmallDelta_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (essSmallN n : ℝ) := Nat.cast_pos.mpr (essSmallN_pos n)
  have hQ_pos : (0 : ℝ) < (essSmallQ n : ℝ) := Nat.cast_pos.mpr (essSmallQ_pos n)
  positivity

variable {K : Type*} [Field K] [NumberField K]

/-- **Small-ball hyperplane cover (Engine A local step).** Any finite set `B` of unit-equation
solutions `∑ i, (y i : K) = 1` (`2 ≤ n`) lying in a `symLogH`-ball of radius `essSmallDelta n`
around `c` is covered by at most `(essSmallN n)^2 * essSmallQ n` proper subspaces of `K ^ n`. -/
theorem exists_proper_subspaces_of_small_ball {n : ℕ} (hn : 2 ≤ n) (c : Fin n → Kˣ)
    (B : Finset (Fin n → Kˣ))
    (hBsum : ∀ y ∈ B, ∑ i : Fin n, (y i : K) = 1)
    (hBball : ∀ y ∈ B, symLogH (y * c⁻¹) ≤ essSmallDelta n) :
    ∃ 𝒱 : Finset (Submodule K (Fin n → K)),
      (𝒱.card : ℝ) ≤ (essSmallN n : ℝ) ^ 2 * (essSmallQ n : ℝ) ∧
      (∀ V ∈ 𝒱, V < ⊤) ∧
      ∀ y ∈ B, ∃ V ∈ 𝒱, (fun i ↦ (y i : K)) ∈ V := by
  classical
  let N : ℕ := essSmallN n
  let Q : ℕ := essSmallQ n
  have hN_pos : 0 < N := essSmallN_pos n
  have hQ_pos : 0 < Q := essSmallQ_pos n
  let Svec : Set (Fin n → K) :=
    (fun y : Fin n → Kˣ ↦ fun i : Fin n ↦ (y i : K)) '' (B : Set _)
  let Vspan : Submodule K (Fin n → K) := Submodule.span K Svec
  by_cases hVlt : Vspan < ⊤
  · refine ⟨{Vspan}, ?_, ?_, ?_⟩
    · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 * (Q : ℝ) := by nlinarith
      simpa [N, Q] using h1
    · intro V hV
      simpa [Finset.mem_singleton.mp hV] using hVlt
    · intro y hy
      exact ⟨Vspan, Finset.mem_singleton_self Vspan, Submodule.subset_span ⟨y, hy, rfl⟩⟩
  · have hVtop : Vspan = ⊤ := by
      by_contra hne
      exact hVlt (lt_top_iff_ne_top.mpr hne)
    have hfin : n ≤ Module.finrank K Vspan := by
      rw [hVtop, finrank_top, Module.finrank_fin_fun]
    obtain ⟨v, hvli, hvmem⟩ :=
      (Submodule.le_finrank_span_iff_exists_linearIndependent (s := Svec) (n := n)).mp hfin
    choose y0 hy0B hy0v using fun j : Fin n ↦ hvmem j
    have hy0li : LinearIndependent K (fun j i ↦ (y0 j i : K)) := by
      convert hvli using 1
      ext j i
      exact congrFun (hy0v j) i
    let u0 : Fin n → Fin n → Kˣ := fun j ↦ y0 j * c⁻¹
    let U : Matrix (Fin n) (Fin n) K := Matrix.of fun j i ↦ (u0 j i : K)
    let Y : Matrix (Fin n) (Fin n) K := Matrix.of fun j i ↦ (y0 j i : K)
    have hYU : Y = U * Matrix.diagonal (fun i ↦ (c i : K)) := by
      ext j i
      simp [Y, U, u0, Matrix.mul_diagonal]
    have hUdet : U.det ≠ 0 := by
      have hYdet : Y.det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det Y).mp
          (Matrix.linearIndependent_row_iff_isUnit.mp (by simpa [Y] using hy0li))).ne_zero
      intro h0
      exact hYdet (by rw [hYU, Matrix.det_mul, h0, zero_mul])
    let fixedRow : Fin n → Fin (n + 1) → K :=
      fun j l ↦ Fin.cases (1 : K) (fun i ↦ (u0 j i : K)) l
    let β : Equiv.Perm (Fin (n + 1)) → K :=
      fun τ ↦ ∏ j : Fin n, fixedRow j (τ j.succ)
    have hβ_ne : ∀ τ : Equiv.Perm (Fin (n + 1)), β τ ≠ 0 := fun τ ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦
        Fin.cases (by simp [fixedRow]) (fun i ↦ by simp [fixedRow]) (τ j.succ)
    let R : Equiv.Perm (Fin (n + 1)) → Equiv.Perm (Fin (n + 1)) → Finset K :=
      fun σ τ ↦ ((X : K[X]) ^ Q - C ((β σ / β τ) ^ Q)).roots.toFinset
    have hR_card : ∀ σ τ, (R σ τ).card ≤ Q := fun σ τ ↦
      (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans_eq (Polynomial.natDegree_X_pow_sub_C _))
    let H : Fin n → K → Submodule K (Fin n → K) := fun i₀ γ ↦
      LinearMap.ker
        ({ toFun := fun x ↦ x i₀ - (γ * (c i₀ : K)) * ∑ j : Fin n, x j
           map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]; ring
           map_smul' := fun a x ↦ by
             simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
             ring } : (Fin n → K) →ₗ[K] K)
    have hH_lt : ∀ i₀ γ, H i₀ γ < ⊤ := by
      intro i₀ γ
      rw [lt_top_iff_ne_top]
      intro htop
      have hj0 : ∃ j₀ : Fin n, j₀ ≠ i₀ := by
        by_cases h0 : i₀ = ⟨0, by omega⟩
        · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
          rw [h0] at h
          have hv := congrArg Fin.val h
          simp at hv
        · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
      obtain ⟨j₀, hj0_ne⟩ := hj0
      let x : Fin n → K := Pi.single i₀ (1 : K) - Pi.single j₀ (1 : K)
      have hx_eval : x i₀ - (γ * (c i₀ : K)) * ∑ j : Fin n, x j = 0 := by
        change x ∈ H i₀ γ; rw [htop]; trivial
      have hxi₀ : x i₀ = 1 := by simp [x, hj0_ne.symm]
      have hxsum : ∑ j : Fin n, x j = 0 := by simp [x, Finset.sum_sub_distrib]
      rw [hxi₀, hxsum, mul_zero, sub_zero] at hx_eval
      exact one_ne_zero hx_eval
    let E₀ : Finset (Equiv.Perm (Fin (n + 1))) := Finset.univ.filter fun σ ↦ σ 0 = 0
    let E₀c : Finset (Equiv.Perm (Fin (n + 1))) := Finset.univ.filter fun τ ↦ τ 0 ≠ 0
    let 𝒱 : Finset (Submodule K (Fin n → K)) :=
      E₀.biUnion fun σ ↦ E₀c.biUnion fun τ ↦
        if hτ : τ 0 ≠ 0 then (R σ τ).image fun γ ↦ H ((τ 0).pred hτ) γ else ∅
    have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).card = N := by
      dsimp only [N]
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, essSmallN_def]
    refine ⟨𝒱, ?_, ?_, ?_⟩
    · have hcard_nat : 𝒱.card ≤ N ^ 2 * Q := by
        have h2 : ∀ σ ∈ E₀,
            (E₀c.biUnion fun τ ↦
              if hτ : τ 0 ≠ 0 then (R σ τ).image fun γ ↦ H ((τ 0).pred hτ) γ else ∅).card ≤
            E₀c.card * Q := fun σ _ ↦ by
          refine Finset.card_biUnion_le.trans ?_
          calc ∑ τ ∈ E₀c,
                  (if hτ : τ 0 ≠ 0 then (R σ τ).image fun γ ↦ H ((τ 0).pred hτ) γ else ∅).card
              ≤ ∑ _τ ∈ E₀c, Q := Finset.sum_le_sum fun τ _ ↦ by
                  split_ifs with hτ
                  · exact Finset.card_image_le.trans (hR_card σ τ)
                  · exact Nat.zero_le Q
            _ = E₀c.card * Q := by simp
        have hE₀_le : E₀.card ≤ N := (Finset.card_filter_le _ _).trans_eq hcard_perm
        have hE₀c_le : E₀c.card ≤ N := (Finset.card_filter_le _ _).trans_eq hcard_perm
        calc 𝒱.card ≤ ∑ _σ ∈ E₀, (E₀c.card * Q) :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum h2)
          _ = E₀.card * (E₀c.card * Q) := by simp
          _ ≤ N * (N * Q) := Nat.mul_le_mul hE₀_le (Nat.mul_le_mul_right Q hE₀c_le)
          _ = N ^ 2 * Q := by ring
      exact_mod_cast hcard_nat
    · intro V hV
      simp only [𝒱, Finset.mem_biUnion] at hV
      obtain ⟨σ, _, τ, _, hVmem⟩ := hV
      split_ifs at hVmem with hτ
      · obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hVmem
        exact hH_lt _ γ
      · exact (Finset.notMem_empty V hVmem).elim
    · intro y hyB
      let u : Fin n → Kˣ := y * c⁻¹
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
        Matrix.of fun k l ↦
          Fin.cases (Fin.cases (1 : K) (fun i ↦ (u i : K)) l) (fun j ↦ fixedRow j l) k
      let w : Fin (n + 1) → K := Fin.cases (-1 : K) (fun i ↦ (c i : K))
      have hw_ne : w ≠ 0 := fun hw0 ↦ by simpa [w] using congrFun hw0 0
      have hMw : M *ᵥ w = 0 := by
        ext k
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · have hsum_uc : ∑ i : Fin n, (u i : K) * (c i : K) = 1 :=
            (Finset.sum_congr rfl fun i _ ↦ by simp [u]).trans (hBsum y hyB)
          simp [M, w, hsum_uc]
        · have hsum_u0c : ∑ i : Fin n, (u0 j i : K) * (c i : K) = 1 :=
            (Finset.sum_congr rfl fun i _ ↦ by simp [u0]).trans (hBsum (y0 j) (hy0B j))
          simp [M, fixedRow, w, hsum_u0c]
      have hMdet : M.det = 0 := by
        by_contra hdet
        exact hw_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet hMw)
      let z : Equiv.Perm (Fin (n + 1)) → K := fun σ ↦ ∏ k : Fin (n + 1), M k (σ k)
      let ε : Equiv.Perm (Fin (n + 1)) → ℤ := fun σ ↦ (Equiv.Perm.sign σ : ℤ)
      have hε : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))),
          ε σ = 1 ∨ ε σ = -1 := fun σ _ ↦ by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
        · exact Or.inl (by simp [ε, h1])
        · exact Or.inr (by simp [ε, hm1])
      have hz_sum : ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))),
          (ε σ : K) * z σ = 0 := by
        have hT : Mᵀ.det = 0 := by rwa [Matrix.det_transpose]
        rw [Matrix.det_apply'] at hT
        simpa [z, ε, Matrix.transpose_apply] using hT
      have hEntry_h : ∀ k l : Fin (n + 1), absLogH (M k l) ≤ essSmallDelta n := by
        intro k l
        refine Fin.cases ?_ (fun j ↦ ?_) k <;> refine Fin.cases ?_ (fun i ↦ ?_) l
        · simp [M, (essSmallDelta_pos hn).le]
        · exact (Finset.single_le_sum (f := fun j : Fin n ↦ absLogH (u j : K))
            (fun j _ ↦ absLogH_nonneg _) (Finset.mem_univ i)).trans (hBball y hyB)
        · simp [M, fixedRow, (essSmallDelta_pos hn).le]
        · exact (Finset.single_le_sum (f := fun l : Fin n ↦ absLogH (u0 j l : K))
            (fun l _ ↦ absLogH_nonneg _) (Finset.mem_univ i)).trans (hBball (y0 j) (hy0B j))
      have hz_h : ∀ σ : Equiv.Perm (Fin (n + 1)), absLogH (z σ) ≤ (n : ℝ) * essSmallDelta n := by
        intro σ
        have hzero_at : M (σ.symm 0) (σ (σ.symm 0)) = 1 := by
          rw [Equiv.apply_symm_apply]
          refine Fin.cases ?_ (fun j ↦ ?_) (σ.symm 0) <;> simp [M, fixedRow]
        calc absLogH (z σ)
            ≤ ∑ k : Fin (n + 1), absLogH (M k (σ k)) := absLogH_prod_le Finset.univ _
          _ = absLogH (M (σ.symm 0) (σ (σ.symm 0))) +
                ∑ k ∈ Finset.univ.erase (σ.symm 0), absLogH (M k (σ k)) :=
              (Finset.add_sum_erase _ _ (Finset.mem_univ (σ.symm 0))).symm
          _ = ∑ k ∈ Finset.univ.erase (σ.symm 0), absLogH (M k (σ k)) := by
              rw [hzero_at, absLogH_one, zero_add]
          _ ≤ ∑ _k ∈ Finset.univ.erase (σ.symm 0), essSmallDelta n :=
              Finset.sum_le_sum fun k _ ↦ hEntry_h k (σ k)
          _ = (n : ℝ) * essSmallDelta n := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      have hs_ge2 : 2 ≤ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).card := by
        rw [hcard_perm]; dsimp only [N]; rw [essSmallN_def]
        have h6 : (3 : ℕ).factorial ≤ (n + 1).factorial := Nat.factorial_le (by omega)
        have : 2 ≤ (3 : ℕ).factorial := by decide
        omega
      have hz_hlt :
          (1 + ((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).card : ℝ) *
            (((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).card).factorial : ℝ)) *
            (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))), absLogH (z σ)) <
            1 / (((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).card : ℝ) + 1) := by
        rw [hcard_perm]
        have hsum_le :
            ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))), absLogH (z σ) ≤
              (N : ℝ) * ((n : ℝ) * essSmallDelta n) :=
          (Finset.sum_le_sum fun σ _ ↦ hz_h σ).trans_eq
            (by rw [Finset.sum_const, hcard_perm, nsmul_eq_mul])
        have hfac_nn : (0 : ℝ) ≤ 1 + (N : ℝ) * (N.factorial : ℝ) := by positivity
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
        have hQR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
        have hNQ : (N.factorial : ℝ) = (Q : ℝ) := by simp [Q, essSmallQ_def, N]
        have hcalc : (1 + (N : ℝ) * (N.factorial : ℝ)) *
            ((N : ℝ) * ((n : ℝ) * essSmallDelta n)) = 1 / (2 * ((N : ℝ) + 1)) := by
          rw [hNQ, essSmallDelta_def]
          change (1 + (N : ℝ) * (Q : ℝ)) *
            ((N : ℝ) * ((n : ℝ) *
              (1 / (2 * (n : ℝ) * (N : ℝ) * ((N : ℝ) + 1) * (1 + (N : ℝ) * (Q : ℝ)))))) =
            1 / (2 * ((N : ℝ) + 1))
          field_simp [hnR.ne', hNR.ne', (by positivity : (N : ℝ) + 1 ≠ 0),
            (by positivity : 1 + (N : ℝ) * (Q : ℝ) ≠ 0)]
        have hlt2 : 1 / (2 * ((N : ℝ) + 1)) < 1 / ((N : ℝ) + 1) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
        exact (mul_le_mul_of_nonneg_left hsum_le hfac_nn).trans_lt (hcalc.trans_lt hlt2)
      have hE₀_sum : ∑ σ ∈ E₀, (ε σ : K) * z σ = U.det := by
        have hU : U.det = ∑ ρ : Equiv.Perm (Fin n),
            (Equiv.Perm.sign ρ : K) * ∏ j : Fin n, U j (ρ j) := by
          rw [← Matrix.det_transpose, Matrix.det_apply']; rfl
        rw [hU]
        have hfst0 : ∀ σ ∈ E₀, (Equiv.Perm.decomposeFin σ).1 = 0 := fun σ hσ ↦ by
          have h0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2
          have := Equiv.Perm.decomposeFin_symm_apply_zero
            (Equiv.Perm.decomposeFin σ).1 (Equiv.Perm.decomposeFin σ).2
          simpa [h0] using this.symm
        refine Finset.sum_bij (fun σ _ ↦ (Equiv.Perm.decomposeFin σ).2)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun σ₁ hσ₁ σ₂ hσ₂ hEq ↦ Equiv.Perm.decomposeFin.injective
            (Prod.ext ((hfst0 σ₁ hσ₁).trans (hfst0 σ₂ hσ₂).symm) hEq))
          (fun ρ _ ↦ ⟨Equiv.Perm.decomposeFin.symm (0, ρ), by simp [E₀], by simp⟩)
          fun σ hσ ↦ ?_
        have hσ0 : σ 0 = 0 := (Finset.mem_filter.mp hσ).2
        let ρ := (Equiv.Perm.decomposeFin σ).2
        have hσ_eq : σ = Equiv.Perm.decomposeFin.symm (0, ρ) := by
          calc σ = Equiv.Perm.decomposeFin.symm (Equiv.Perm.decomposeFin σ) :=
                (Equiv.Perm.decomposeFin.symm_apply_apply σ).symm
            _ = Equiv.Perm.decomposeFin.symm (0, ρ) := by rw [← hfst0 σ hσ]
        have hsign : (ε σ : K) = (Equiv.Perm.sign ρ : K) := by
          rw [hσ_eq]; simp [ε, Equiv.Perm.decomposeFin.symm_sign]
        have hprod : z σ = ∏ j : Fin n, U j (ρ j) := by
          simp only [z, Fin.prod_univ_succ, hσ0, M, Matrix.of_apply, Fin.cases_zero, one_mul]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hsucc : σ j.succ = (ρ j).succ := by
            rw [hσ_eq, Equiv.Perm.decomposeFin_symm_apply_succ]; simp
          simp [hsucc, fixedRow, U]
        rw [hsign, hprod]
      have hex_α : ∃ α : K,
          ∑ σ ∈ E₀.filter (fun σ ↦ (z σ) ^ Q = α), (ε σ : K) * z σ ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ σ ∈ E₀, (ε σ : K) * z σ = 0 := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun σ ↦ (z σ) ^ Q) (t := E₀.image fun σ ↦ (z σ) ^ Q)
            (fun σ hσ ↦ Finset.mem_image_of_mem _ hσ)]
          exact Finset.sum_eq_zero fun α _ ↦ hall α
        exact hUdet (hE₀_sum.symm.trans h0)
      obtain ⟨α, hα_ne⟩ := hex_α
      have hE₀α_ne : (E₀.filter fun σ ↦ (z σ) ^ Q = α).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hα_ne (by simp [hemp])
      obtain ⟨σ, hσ_mem⟩ := hE₀α_ne
      have hσE₀ : σ ∈ E₀ := (Finset.mem_filter.mp hσ_mem).1
      have hσ0 : σ 0 = 0 := (Finset.mem_filter.mp hσE₀).2
      have hσ_pow : (z σ) ^ Q = α := (Finset.mem_filter.mp hσ_mem).2
      let tα : Finset (Equiv.Perm (Fin (n + 1))) := Finset.univ.filter fun τ ↦ (z τ) ^ Q = α
      have htα_sum : ∑ τ ∈ tα, (ε τ : K) * z τ = 0 :=
        subsum_eq_zero_of_pow_Q_eq Finset.univ hs_ge2 ε hε z hz_sum hz_hlt α tα fun τ ↦ by
          simp [tα, Q, essSmallQ_def, N, hcard_perm]
      have hsplit : (∑ τ ∈ tα.filter (fun τ ↦ τ 0 = 0), (ε τ : K) * z τ) +
          (∑ τ ∈ tα.filter (fun τ ↦ τ 0 ≠ 0), (ε τ : K) * z τ) = 0 := by
        rw [Finset.sum_filter_add_sum_filter_not, htα_sum]
      have htα_E₀ : tα.filter (fun τ ↦ τ 0 = 0) = E₀.filter (fun τ ↦ (z τ) ^ Q = α) := by
        ext τ; simp [tα, E₀, and_comm]
      have hc_ne : ∑ τ ∈ tα.filter (fun τ ↦ τ 0 ≠ 0), (ε τ : K) * z τ ≠ 0 := fun hc0 ↦ by
        rw [htα_E₀, hc0, add_zero] at hsplit; exact hα_ne hsplit
      have hc_nonempty : (tα.filter fun τ ↦ τ 0 ≠ 0).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hc_ne (by simp [hemp])
      obtain ⟨τ, hτ_mem⟩ := hc_nonempty
      have hτ_pow : (z τ) ^ Q = α := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ_mem).1).2
      have hτ0 : τ 0 ≠ 0 := (Finset.mem_filter.mp hτ_mem).2
      have hτE₀c : τ ∈ E₀c := Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ0⟩
      let i₀ : Fin n := (τ 0).pred hτ0
      have hzσ_eq : z σ = β σ := by
        simp only [z, Fin.prod_univ_succ, hσ0, M, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          one_mul, β]
      have hzτ_eq : z τ = (u i₀ : K) * β τ := by
        have hτ_succ : τ 0 = i₀.succ := (Fin.succ_pred (τ 0) hτ0).symm
        simp only [z, Fin.prod_univ_succ, hτ_succ, M, Matrix.of_apply, Fin.cases_zero,
          Fin.cases_succ, β]
      have hu_pow : (u i₀ : K) ^ Q = (β σ / β τ) ^ Q := by
        have hEq : ((u i₀ : K) * β τ) ^ Q = (β σ) ^ Q := by
          rw [← hzτ_eq, ← hzσ_eq, hτ_pow, hσ_pow]
        rw [mul_pow] at hEq
        rwa [div_pow, eq_div_iff (pow_ne_zero Q (hβ_ne τ))]
      have hu_mem_R : (u i₀ : K) ∈ R σ τ := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hQ_pos _)]
        simp [Polynomial.IsRoot, hu_pow]
      refine ⟨H i₀ (u i₀ : K), ?_, ?_⟩
      · simp only [𝒱, Finset.mem_biUnion]
        refine ⟨σ, hσE₀, τ, hτE₀c, ?_⟩
        split_ifs
        exact Finset.mem_image.mpr ⟨(u i₀ : K), hu_mem_R, rfl⟩
      · change (y i₀ : K) - ((u i₀ : K) * (c i₀ : K)) * ∑ j : Fin n, (y j : K) = 0
        rw [show (u i₀ : K) * (c i₀ : K) = (y i₀ : K) by simp [u], hBsum y hyB, mul_one, sub_self]

/-- **Global small-height cover (Engine A).** Covers `{y ∈ T | symLogH y ≤ R₀}` for a rank-`≤ r`
unit equation `∑ i, (y i : K) = 1` (`2 ≤ n`) by at most
`(essSmallN n)^2 * essSmallQ n * (1 + 2 * R₀ / essSmallDelta n) ^ r` proper subspaces of `K ^ n`. -/
theorem exists_proper_subspaces_small_height {n r : ℕ} (hn : 2 ≤ n)
    {S : Finset (Fin n → Kˣ)} (hS : S.card ≤ r)
    {T : Finset (Fin n → Kˣ)}
    (hTrank : ∀ x ∈ T, ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (S : Set (Fin n → Kˣ)))
    (hTsum : ∀ x ∈ T, ∑ i : Fin n, (x i : K) = 1)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ 𝒱 : Finset (Submodule K (Fin n → K)),
      (𝒱.card : ℝ) ≤ (essSmallN n : ℝ) ^ 2 * (essSmallQ n : ℝ) *
        (1 + 2 * R₀ / essSmallDelta n) ^ r ∧
      (∀ V ∈ 𝒱, V < ⊤) ∧
      ∀ y ∈ T, symLogH y ≤ R₀ → ∃ V ∈ 𝒱, (fun i ↦ (y i : K)) ∈ V := by
  classical
  let Ts : Finset (Fin n → Kˣ) := T.filter fun y ↦ symLogH y ≤ R₀
  obtain ⟨C, _, hCcard, hCcov⟩ :=
    exists_ball_cover_rank_symLogH hS hR₀ (essSmallDelta_pos hn) (T := Ts)
      (fun y hy ↦ hTrank y (Finset.mem_filter.mp hy).1)
      (fun y hy ↦ (Finset.mem_filter.mp hy).2)
  choose 𝒱c h𝒱c_card h𝒱c_lt h𝒱c_cov using fun c : Fin n → Kˣ ↦
    exists_proper_subspaces_of_small_ball hn c
      (Ts.filter fun y ↦ symLogH (y * c⁻¹) ≤ essSmallDelta n)
      (fun y hy ↦ hTsum y (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1)
      (fun y hy ↦ (Finset.mem_filter.mp hy).2)
  refine ⟨C.biUnion 𝒱c, ?_, ?_, ?_⟩
  · have hsum_le : ((C.biUnion 𝒱c).card : ℝ) ≤ ∑ c ∈ C, ((𝒱c c).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc ((C.biUnion 𝒱c).card : ℝ)
        ≤ ∑ c ∈ C, ((𝒱c c).card : ℝ) := hsum_le
      _ ≤ ∑ _c ∈ C, ((essSmallN n : ℝ) ^ 2 * (essSmallQ n : ℝ)) :=
          Finset.sum_le_sum fun c _ ↦ h𝒱c_card c
      _ = (C.card : ℝ) * ((essSmallN n : ℝ) ^ 2 * (essSmallQ n : ℝ)) := by simp
      _ ≤ (1 + 2 * R₀ / essSmallDelta n) ^ r * ((essSmallN n : ℝ) ^ 2 * (essSmallQ n : ℝ)) :=
          mul_le_mul_of_nonneg_right hCcard (by positivity)
      _ = (essSmallN n : ℝ) ^ 2 * (essSmallQ n : ℝ) * (1 + 2 * R₀ / essSmallDelta n) ^ r := by ring
  · intro V hV
    obtain ⟨c, _, hVc⟩ := Finset.mem_biUnion.mp hV
    exact h𝒱c_lt c V hVc
  · intro y hyT hyR₀
    have hyTs : y ∈ Ts := Finset.mem_filter.mpr ⟨hyT, hyR₀⟩
    obtain ⟨c, hcC, hdist⟩ := hCcov y hyTs
    obtain ⟨V, hVc, hyV⟩ := h𝒱c_cov c y (Finset.mem_filter.mpr ⟨hyTs, hdist⟩)
    exact ⟨V, Finset.mem_biUnion.mpr ⟨c, hcC, hVc⟩, hyV⟩

end SmallHeightCover

end TauCeti
