/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-!
# Balanced Euler–Gamma Products, Dieckmann's Formula, and Hyperbolic Factorizations

Infinite product factorizations derived from Euler's limit formula and Euler's reflection identity:
balanced Euler–Gamma products (`∑ i, u i = ∑ i, v i`), Dieckmann's `n`-th power Gamma product,
quadratic reciprocal-polynomial products, half-integer and unit-integer Gamma reflection formulas,
complex and real hyperbolic infinite products for `sinh` and `cosh`, and the vertical Gamma
modulus factorization.

## Main declarations

* `PaperLib.Complex.prod_one_add_div_eq_gammaSeq`,
  `PaperLib.Complex.multipliable_prod_one_add_div_of_sum_eq`,
  `PaperLib.Complex.hasProd_prod_one_add_div_eq_gamma`,
  `PaperLib.Complex.tprod_prod_one_add_div_eq_gamma`:
  balanced Euler–Gamma finite approximants, unconditional convergence, and `HasProd`/`tprod` limits.
* `PaperLib.Complex.prod_sub_mul_exp_pi_I_div_eq_pow_add`,
  `PaperLib.Complex.sum_exp_pi_I_div_eq_zero`,
  `PaperLib.Complex.hasProd_one_add_div_pow_eq_gamma`,
  `PaperLib.Complex.tprod_one_add_div_pow_eq_gamma`,
  `PaperLib.Complex.hasProd_one_add_div_pow_eq_gamma_Icc`,
  `PaperLib.Complex.tprod_one_add_div_pow_eq_gamma_Icc`:
  root-of-unity factorization, zero-sum, and Dieckmann's `n`-th power Gamma product identity.
* `PaperLib.Complex.hasProd_one_sub_div_sq_add_eq_gamma_of_sq`,
  `PaperLib.Complex.hasProd_one_sub_div_sq_add_eq_gamma`,
  `PaperLib.Complex.tprod_one_sub_div_sq_add_eq_gamma`:
  quadratic reciprocal-polynomial Gamma product formulas.
* `PaperLib.Complex.gamma_one_half_add_mul_gamma_one_half_sub`,
  `PaperLib.Complex.gamma_one_half_add_I_mul_gamma_one_half_sub`,
  `PaperLib.Complex.gamma_one_add_mul_gamma_one_sub`,
  `PaperLib.Complex.gamma_one_add_I_mul_gamma_one_sub`:
  half-integer and unit-integer trigonometric and hyperbolic Gamma reflection identities.
* `PaperLib.Complex.hasProd_one_add_sq_div_eq_sinh_div`,
  `PaperLib.Complex.tprod_one_add_sq_div_eq_sinh_div`,
  `PaperLib.Complex.hasProd_one_add_four_mul_sq_div_eq_cosh`,
  `PaperLib.Complex.tprod_one_add_four_mul_sq_div_eq_cosh`,
  `PaperLib.Complex.hasProd_one_add_sq_div_odd_eq_cosh`,
  `PaperLib.Complex.tprod_one_add_sq_div_odd_eq_cosh`,
  `PaperLib.Real.hasProd_one_add_sq_div_eq_sinh_div`,
  `PaperLib.Real.tprod_one_add_sq_div_eq_sinh_div`,
  `PaperLib.Real.hasProd_one_add_four_mul_sq_div_eq_cosh`,
  `PaperLib.Real.tprod_one_add_four_mul_sq_div_eq_cosh`,
  `PaperLib.Real.hasProd_one_add_sq_div_odd_eq_cosh`,
  `PaperLib.Real.tprod_one_add_sq_div_odd_eq_cosh`,
  `PaperLib.Real.hasProd_one_add_sq_div_add_eq_gamma_sq_div_normSq`,
  `PaperLib.Real.gamma_sq_div_normSq_gamma_eq_tprod`:
  complex and real hyperbolic infinite products and vertical Gamma modulus factorization.

## References

* C. Vignat, M. Milgram, *Curious multisection identities by index factorization*,
  arXiv:2305.17585 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Topology
open scoped Real

namespace PaperLib

namespace Complex

open _root_.Complex

/-! ### Balanced Euler–Gamma Infinite Products -/

section BalancedGammaProd

private lemma prod_one_add_div_natCast_eq (z : ℂ) (N : ℕ) :
    ∏ m ∈ Finset.range (N + 1), (1 + z / ((m : ℂ) + 1)) =
      (∏ j ∈ Finset.range (N + 1), (z + 1 + (j : ℂ))) / (((N + 1).factorial : ℕ) : ℂ) := by
  have hfac : (((N + 1).factorial : ℕ) : ℂ) = ∏ m ∈ Finset.range (N + 1), ((m : ℂ) + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
    exact Finset.prod_congr rfl fun m _ ↦ by push_cast; rfl
  rw [hfac, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have hm : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  field_simp [hm]; ring

private lemma prod_cpow_of_ne_zero {ι : Type*} (s : Finset ι) {w : ℂ} (hw : w ≠ 0) (f : ι → ℂ) :
    ∏ i ∈ s, w ^ f i = w ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, cpow_add _ _ hw]

/-- Finite Euler-approximant identity for balanced tuples: for any finite index type `ι`,
tuples `u v : ι → ℂ` with `∑ i, u i = ∑ i, v i`, and `N ≥ 1` with `u i + m + 1 ≠ 0` and
`v i + m + 1 ≠ 0` for all `i` and `0 ≤ m ≤ N`, the finite Euler product ratio over `0 ≤ m ≤ N`
equals `∏ i, GammaSeq (v i + 1) N / GammaSeq (u i + 1) N`. -/
theorem prod_one_add_div_eq_gammaSeq {ι : Type*} [Fintype ι] {u v : ι → ℂ}
    (hsum : ∑ i, u i = ∑ i, v i) {N : ℕ} (hN : 1 ≤ N)
    (hu : ∀ i, ∀ m ∈ Finset.range (N + 1), u i + ((m : ℂ) + 1) ≠ 0)
    (hv : ∀ i, ∀ m ∈ Finset.range (N + 1), v i + ((m : ℂ) + 1) ≠ 0) :
    ∏ m ∈ Finset.range (N + 1),
        ((∏ i : ι, (1 + u i / ((m : ℂ) + 1))) / (∏ i : ι, (1 + v i / ((m : ℂ) + 1)))) =
      ∏ i : ι, GammaSeq (v i + 1) N / GammaSeq (u i + 1) N := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfacN : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hfacN1 : (((N + 1).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N + 1))
  have hpu : ∀ i, ∏ j ∈ Finset.range (N + 1), (u i + 1 + (j : ℂ)) ≠ 0 := fun i ↦
    Finset.prod_ne_zero_iff.mpr fun j hj h0 ↦ hu i j hj (by linear_combination h0)
  have hpv : ∀ i, ∏ j ∈ Finset.range (N + 1), (v i + 1 + (j : ℂ)) ≠ 0 := fun i ↦
    Finset.prod_ne_zero_iff.mpr fun j hj h0 ↦ hv i j hj (by linear_combination h0)
  rw [Finset.prod_div_distrib, Finset.prod_comm, Finset.prod_comm (f := fun m i ↦ 1 + v i / _)]
  simp_rw [prod_one_add_div_natCast_eq]
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_div_div_cancel_right₀
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hfacN1), ← Finset.prod_div_distrib]
  have hbal : (∏ i : ι, (N : ℂ) ^ (v i - u i)) = 1 := by
    rw [prod_cpow_of_ne_zero Finset.univ hN0,
      show ∑ i : ι, (v i - u i) = 0 by rw [Finset.sum_sub_distrib, hsum, sub_self], cpow_zero]
  have hrhs : ∏ i : ι, GammaSeq (v i + 1) N / GammaSeq (u i + 1) N =
      (∏ i : ι, (N : ℂ) ^ (v i - u i)) *
        ∏ i : ι, (∏ j ∈ Finset.range (N + 1), (u i + 1 + (j : ℂ))) /
          (∏ j ∈ Finset.range (N + 1), (v i + 1 + (j : ℂ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [GammaSeq, GammaSeq]
    have hcp : (N : ℂ) ^ (v i + 1) / (N : ℂ) ^ (u i + 1) = (N : ℂ) ^ (v i - u i) := by
      rw [← cpow_sub _ _ hN0]; congr 1; ring
    have hpu_i := hpu i
    have hpv_i := hpv i
    rw [← hcp]; field_simp [hfacN, hpu_i, hpv_i]
  rw [hrhs, hbal, one_mul]

private lemma exists_norm_prod_one_add_mul_sub_linear_le {ι : Type*} (s : Finset ι)
    (a : ι → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖(∏ i ∈ s, (1 + a i * z)) - (1 + (∑ i ∈ s, a i) * z)‖ ≤ C * ‖z‖ ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, le_rfl, fun z _ ↦ by simp⟩
  | insert i s hi ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨(1 + ‖a i‖) * C + ‖a i‖ * ∑ j ∈ s, ‖a j‖, by positivity, fun z hz ↦ ?_⟩
    set P : ℂ := ∏ j ∈ s, (1 + a j * z)
    set S : ℂ := ∑ j ∈ s, a j
    have hid : ∏ j ∈ insert i s, (1 + a j * z) - (1 + (∑ j ∈ insert i s, a j) * z) =
        (1 + a i * z) * (P - (1 + S * z)) + (a i * S) * z ^ 2 := by
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      change (1 + a i * z) * P - (1 + (a i + S) * z) = _; ring
    have h1a : ‖1 + a i * z‖ ≤ 1 + ‖a i‖ :=
      (norm_add_le _ _).trans (by rw [norm_one, norm_mul]; grw [hz, mul_one])
    have hS : ‖S‖ ≤ ∑ j ∈ s, ‖a j‖ := norm_sum_le s a
    rw [hid]
    calc ‖(1 + a i * z) * (P - (1 + S * z)) + (a i * S) * z ^ 2‖
        ≤ ‖1 + a i * z‖ * ‖P - (1 + S * z)‖ + ‖a i‖ * ‖S‖ * ‖z‖ ^ 2 :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, norm_mul, norm_pow])
      _ ≤ (1 + ‖a i‖) * (C * ‖z‖ ^ 2) + ‖a i‖ * (∑ j ∈ s, ‖a j‖) * ‖z‖ ^ 2 := by
          gcongr; exact hC z hz
      _ = ((1 + ‖a i‖) * C + ‖a i‖ * ∑ j ∈ s, ‖a j‖) * ‖z‖ ^ 2 := by ring

/-- Unconditional multipliability of balanced Euler–Gamma ratio products: whenever
`∑ i, u i = ∑ i, v i`, the terms deviate from `1` by `O(m⁻²)`, so the infinite product
converges unconditionally. -/
theorem multipliable_prod_one_add_div_of_sum_eq {ι : Type*} [Fintype ι] {u v : ι → ℂ}
    (hsum : ∑ i, u i = ∑ i, v i) :
    Multipliable fun m : ℕ ↦
      (∏ i : ι, (1 + u i / ((m : ℂ) + 1))) / (∏ i : ι, (1 + v i / ((m : ℂ) + 1))) := by
  let f : ℕ → ℂ := fun m ↦
    (∏ i : ι, (1 + u i / ((m : ℂ) + 1))) / (∏ i : ι, (1 + v i / ((m : ℂ) + 1)))
  suffices hsum_sub : Summable (fun m : ℕ ↦ f m - 1) by
    simpa only [f, add_sub_cancel] using Complex.multipliable_one_add_of_summable hsum_sub
  obtain ⟨C₁, hC₁, hPu⟩ := exists_norm_prod_one_add_mul_sub_linear_le Finset.univ u
  obtain ⟨C₂, hC₂, hPv⟩ := exists_norm_prod_one_add_mul_sub_linear_le Finset.univ v
  set R : ℝ := ∑ i : ι, ‖v i‖
  set K : ℝ := 2 ^ Fintype.card ι * (C₁ + C₂)
  have hdom : Summable (fun m : ℕ ↦ K / ((m : ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have h2 : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
    simpa only [mul_one_div] using h2.mul_left K
  refine hdom.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop (⌈2 * R⌉₊)] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm_ge : 2 * R ≤ (m : ℝ) + 1 :=
    (Nat.le_ceil _).trans (le_trans (Nat.cast_le.mpr hm) (by linarith))
  set z : ℂ := ((m : ℂ) + 1)⁻¹
  have hz_norm : ‖z‖ = ((m : ℝ) + 1)⁻¹ := by
    rw [norm_inv, show (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hm_pos.le]
  have hz_le_one : ‖z‖ ≤ 1 :=
    hz_norm ▸ inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hnum_diff :
      ‖(∏ i : ι, (1 + u i * z)) - (∏ i : ι, (1 + v i * z))‖ ≤ (C₁ + C₂) * ‖z‖ ^ 2 := by
    have hlin : (∏ i : ι, (1 + u i * z)) - (∏ i : ι, (1 + v i * z)) =
        ((∏ i : ι, (1 + u i * z)) - (1 + (∑ i : ι, u i) * z)) -
          ((∏ i : ι, (1 + v i * z)) - (1 + (∑ i : ι, v i) * z)) := by rw [hsum]; ring
    rw [hlin]
    exact (norm_sub_le _ _).trans (by
      grw [hPu z hz_le_one, hPv z hz_le_one]; ring_nf; rfl)
  have hden_term : ∀ i : ι, (1 / 2 : ℝ) ≤ ‖1 + v i * z‖ := fun i ↦ by
    have hvi : ‖v i‖ ≤ R :=
      Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j)) (Finset.mem_univ i)
    have hvz : ‖v i * z‖ ≤ 1 / 2 := by
      rw [norm_mul, hz_norm, ← div_eq_mul_inv, div_le_div_iff₀ hm_pos two_pos]; linarith
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 + v i * z‖ + ‖-(v i * z)‖ := by
      simpa only [add_neg_cancel_right] using norm_add_le (1 + v i * z) (-(v i * z))
    rw [norm_one, norm_neg] at htri; linarith
  have hden_ge : (1 / 2 : ℝ) ^ Fintype.card ι ≤ ‖∏ i : ι, (1 + v i * z)‖ := by
    rw [norm_prod]
    calc (1 / 2 : ℝ) ^ Fintype.card ι = ∏ _i : ι, (1 / 2 : ℝ) := by
          rw [Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ i : ι, ‖1 + v i * z‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hden_term i
  have hden_ne : ∏ i : ι, (1 + v i * z) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hden_ge)
  have hf_eq : f m = (∏ i : ι, (1 + u i * z)) / (∏ i : ι, (1 + v i * z)) := rfl
  rw [hf_eq, div_sub_one hden_ne, norm_div]
  calc ‖(∏ i : ι, (1 + u i * z)) - (∏ i : ι, (1 + v i * z))‖ / ‖∏ i : ι, (1 + v i * z)‖
      ≤ ((C₁ + C₂) * ‖z‖ ^ 2) / ((1 / 2 : ℝ) ^ Fintype.card ι) :=
        div_le_div₀ (by positivity) hnum_diff (by positivity) hden_ge
    _ = K / ((m : ℝ) + 1) ^ 2 := by
        rw [hz_norm, inv_pow, one_div_pow, one_div, div_inv_eq_mul]; simp only [K]; ring

/-- Unconditional balanced Euler–Gamma infinite product identity: for any finite index type `ι`
and `u v : ι → ℂ` with `∑ i, u i = ∑ i, v i` and `u i + m + 1 ≠ 0`, `v i + m + 1 ≠ 0` for all
`m : ℕ`, the infinite product of `(∏ i, (1 + u i / (m + 1))) / (∏ i, (1 + v i / (m + 1)))`
converges unconditionally to `∏ i, Gamma (v i + 1) / Gamma (u i + 1)`. -/
theorem hasProd_prod_one_add_div_eq_gamma {ι : Type*} [Fintype ι] {u v : ι → ℂ}
    (hsum : ∑ i, u i = ∑ i, v i)
    (hu : ∀ i (m : ℕ), u i + ((m : ℂ) + 1) ≠ 0)
    (hv : ∀ i (m : ℕ), v i + ((m : ℂ) + 1) ≠ 0) :
    HasProd
      (fun m : ℕ ↦
        (∏ i : ι, (1 + u i / ((m : ℂ) + 1))) / (∏ i : ι, (1 + v i / ((m : ℂ) + 1))))
      (∏ i : ι, Gamma (v i + 1) / Gamma (u i + 1)) := by
  refine (multipliable_prod_one_add_div_of_sum_eq hsum).hasProd_iff_tendsto_nat.mpr ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  have hΓ : Tendsto (fun N : ℕ ↦ ∏ i : ι, GammaSeq (v i + 1) N / GammaSeq (u i + 1) N)
      atTop (𝓝 (∏ i : ι, Gamma (v i + 1) / Gamma (u i + 1))) := by
    refine tendsto_finsetProd Finset.univ fun i _ ↦ ?_
    have hGu : Gamma (u i + 1) ≠ 0 := Gamma_ne_zero fun m hm ↦ hu i m (by linear_combination hm)
    exact (GammaSeq_tendsto_Gamma (v i + 1)).div (GammaSeq_tendsto_Gamma (u i + 1)) hGu
  refine hΓ.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (prod_one_add_div_eq_gammaSeq hsum hN (fun i m _ ↦ hu i m) (fun i m _ ↦ hv i m)).symm

/-- `tprod` form of `PaperLib.Complex.hasProd_prod_one_add_div_eq_gamma`. -/
theorem tprod_prod_one_add_div_eq_gamma {ι : Type*} [Fintype ι] {u v : ι → ℂ}
    (hsum : ∑ i, u i = ∑ i, v i)
    (hu : ∀ i (m : ℕ), u i + ((m : ℂ) + 1) ≠ 0)
    (hv : ∀ i (m : ℕ), v i + ((m : ℂ) + 1) ≠ 0) :
    ∏' m : ℕ,
        ((∏ i : ι, (1 + u i / ((m : ℂ) + 1))) / (∏ i : ι, (1 + v i / ((m : ℂ) + 1)))) =
      ∏ i : ι, Gamma (v i + 1) / Gamma (u i + 1) :=
  (hasProd_prod_one_add_div_eq_gamma hsum hu hv).tprod_eq

end BalancedGammaProd

/-! ### Root-of-Unity Factorizations and Dieckmann's Formula -/

section Dieckmann

private lemma exp_pi_I_div_pow {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    exp (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ)) ^ n = -1 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← exp_natCast_mul]
  have harg : (n : ℂ) * (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ)) =
      (π : ℂ) * I + (j : ℂ) * (2 * (π : ℂ) * I) := by field_simp [hn0]; ring
  rw [harg, exp_add, exp_pi_mul_I, exp_natCast_mul, exp_two_pi_mul_I, one_pow, mul_one]

/-- Root-of-unity factorization of `T ^ n + x ^ n` for all `n ≥ 1` and `T, x : ℂ`:
`∏ j : Fin n, (T - x * exp (I * π * (2 * j + 1) / n)) = T ^ n + x ^ n`. -/
theorem prod_sub_mul_exp_pi_I_div_eq_pow_add {n : ℕ} (hn : 1 ≤ n) (T x : ℂ) :
    ∏ j : Fin n, (T - x * exp (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ))) = T ^ n + x ^ n := by
  let w : Fin n → ℂ := fun j ↦ exp (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ))
  rcases eq_or_ne x 0 with rfl | hx
  · simp [show n ≠ 0 by omega]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hwinj : Function.Injective w := by
    intro j k hjk
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hjk
    have hpiI : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
    have hm1 : (2 * (j : ℂ) + 1) = (2 * (k : ℂ) + 1) + 2 * (m : ℂ) * (n : ℂ) := by
      have hmul := congrArg (· * (n : ℂ)) hm
      rw [show (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ)) * (n : ℂ) =
            ((π : ℂ) * I) * (2 * (j : ℂ) + 1) by field_simp [hn0],
          show (I * (π : ℂ) * (2 * (k : ℂ) + 1) / (n : ℂ) +
            (m : ℂ) * (2 * (π : ℂ) * I)) * (n : ℂ) =
            ((π : ℂ) * I) * ((2 * (k : ℂ) + 1) + 2 * (m : ℂ) * (n : ℂ)) by field_simp [hn0]]
        at hmul
      exact mul_left_cancel₀ hpiI hmul
    have hint : ((j : ℤ) - (k : ℤ)) = m * (n : ℤ) := by
      have hsub : (2 : ℂ) * ((j : ℂ) - (k : ℂ) - (m : ℂ) * (n : ℂ)) = 0 := by
        linear_combination hm1
      have hzero : ((j : ℤ) - (k : ℤ) - m * (n : ℤ) : ℂ) = 0 := by
        exact_mod_cast (mul_eq_zero.mp hsub).resolve_left two_ne_zero
      have hcast : (((j : ℤ) - (k : ℤ) - m * (n : ℤ) : ℤ) : ℂ) = 0 := by exact_mod_cast hzero
      have hint0 : (j : ℤ) - (k : ℤ) - m * (n : ℤ) = 0 := Int.cast_eq_zero.mp hcast
      omega
    have hm0 : m = 0 := by nlinarith [j.isLt, k.isLt]
    subst hm0; ext; omega
  have hP : Polynomial.X ^ n + 1 = ∏ j : Fin n, (Polynomial.X - Polynomial.C (w j)) := by
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_X_sub_C w Finset.univ)
      (by simpa only [map_one] using Polynomial.monic_X_pow_add_C (1 : ℂ) (by omega)) ?_ ?_
    · refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦
        Polynomial.pairwise_coprime_X_sub_C hwinj hab) fun j _ ↦ ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      simpa [w] using add_eq_zero_iff_eq_neg.mpr (exp_pi_I_div_pow hn j.val)
    · rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C (w j)),
        show (Polynomial.X ^ n + 1 : Polynomial ℂ) = Polynomial.X ^ n + Polynomial.C 1 by simp,
        Polynomial.natDegree_X_pow_add_C]
      simp
  have heval := congrArg (Polynomial.eval (T / x)) hP.symm
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one] at heval
  have hmul := congrArg (x ^ n * ·) heval
  have hpow : x ^ n = ∏ _j : Fin n, x := by rw [Finset.prod_const, Finset.card_fin]
  calc ∏ j : Fin n, (T - x * w j)
      = ∏ j : Fin n, (x * (T / x - w j)) :=
        Finset.prod_congr rfl fun j _ ↦ by field_simp [hx]
    _ = x ^ n * ∏ j : Fin n, (T / x - w j) := by rw [Finset.prod_mul_distrib, hpow]
    _ = x ^ n * ((T / x) ^ n + 1) := hmul
    _ = T ^ n + x ^ n := by rw [div_pow]; field_simp [hx]

/-- Zero-sum of shifted `n`-th roots of `-1`: for `n ≥ 2`,
`∑ j : Fin n, exp (I * π * (2 * j + 1) / n) = 0`. -/
theorem sum_exp_pi_I_div_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ j : Fin n, exp (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ)) = 0 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w₀ : ℂ := exp (I * (π : ℂ) / (n : ℂ))
  let ζ : ℂ := exp (2 * I * (π : ℂ) / (n : ℂ))
  have hζ_pow : ζ ^ n = 1 := by
    rw [← exp_natCast_mul]
    have harg : (n : ℂ) * (2 * I * (π : ℂ) / (n : ℂ)) = 2 * (π : ℂ) * I := by
      field_simp [hn0]
    rw [harg, exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have hpiI : 2 * (π : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    have hmul : (1 : ℂ) = (m : ℂ) * (n : ℂ) := by
      have hm' := congrArg ((n : ℂ) * ·) hm
      rw [show (n : ℂ) * (2 * I * (π : ℂ) / (n : ℂ)) = (2 * (π : ℂ) * I) * 1 by
          field_simp [hn0],
        show (n : ℂ) * ((m : ℂ) * (2 * (π : ℂ) * I)) =
          (2 * (π : ℂ) * I) * ((m : ℂ) * (n : ℂ)) by ring] at hm'
      exact mul_left_cancel₀ hpiI hm'
    have hint : (1 : ℤ) = m * (n : ℤ) := Int.cast_injective (α := ℂ) (by exact_mod_cast hmul)
    have hle : (2 : ℤ) ≤ n := by exact_mod_cast hn
    rcases le_or_gt m 0 with hm0 | hm0 <;> nlinarith
  have hgeom : ∑ j ∈ Finset.range n, ζ ^ j = 0 := by
    have hmul := geom_sum_mul ζ n
    rw [hζ_pow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
  have hterm : ∀ j : ℕ, exp (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ)) = w₀ * ζ ^ j := fun j ↦ by
    rw [← exp_natCast_mul, ← exp_add]; congr 1; field_simp [hn0]; ring
  calc ∑ j : Fin n, exp (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ))
      = ∑ j ∈ Finset.range n, exp (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ)) :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ exp (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ))) n
    _ = w₀ * ∑ j ∈ Finset.range n, ζ ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = 0 := by rw [hgeom, mul_zero]

/-- Dieckmann's `n`-th power Gamma product identity (`n ≥ 2`): for `b, x : ℂ` with
`(m : ℂ) + 1 + b ≠ 0` for all `m : ℕ` and `b ^ n + x ^ n ≠ 0`,
`HasProd (fun m ↦ 1 + (x / (m + 1 + b)) ^ n)
  ((Gamma (1 + b) ^ n / (b ^ n + x ^ n)) * ∏ j : Fin n, (Gamma (b - x * ζ_j))⁻¹)`. -/
theorem hasProd_one_add_div_pow_eq_gamma {n : ℕ} (hn : 2 ≤ n) {b x : ℂ}
    (hb : ∀ m : ℕ, (m : ℂ) + 1 + b ≠ 0) (hbx : b ^ n + x ^ n ≠ 0) :
    HasProd (fun m : ℕ ↦ 1 + (x / ((m : ℂ) + 1 + b)) ^ n)
      ((Gamma (1 + b) ^ n / (b ^ n + x ^ n)) *
        ∏ j : Fin n, (Gamma (b - x * exp (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ))))⁻¹) := by
  let w : Fin n → ℂ := fun j ↦ exp (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ))
  have hn1 : 1 ≤ n := by omega
  by_cases hpole : ∃ j : Fin n, ∃ m : ℕ, b - x * w j + ((m : ℂ) + 1) = 0
  · obtain ⟨j₀, m₀, hm₀⟩ := hpole
    have hlhs : 1 + (x / ((m₀ : ℂ) + 1 + b)) ^ n = 0 := by
      have hfac := prod_sub_mul_exp_pi_I_div_eq_pow_add hn1 ((m₀ : ℂ) + 1 + b) x
      have hprod0 : ((m₀ : ℂ) + 1 + b) ^ n + x ^ n = 0 := by
        rw [← hfac]
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by
          change (m₀ : ℂ) + 1 + b - x * w j₀ = 0
          linear_combination hm₀)
      rw [div_pow, one_add_div (pow_ne_zero n (hb m₀)), hprod0, zero_div]
    have hrhs : (Gamma (1 + b) ^ n / (b ^ n + x ^ n)) * ∏ j : Fin n, (Gamma (b - x * w j))⁻¹ =
        0 := by
      have hprod0 : ∏ j : Fin n, (Gamma (b - x * w j))⁻¹ = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        have hneg : b - x * w j₀ = -((m₀ + 1 : ℕ) : ℂ) := by push_cast; linear_combination hm₀
        rw [hneg, Gamma_neg_nat_eq_zero, inv_zero]
      rw [hprod0, mul_zero]
    rw [hrhs]; exact hasProd_zero_of_exists_eq_zero ⟨m₀, hlhs⟩
  · push Not at hpole
    let u : Fin n → ℂ := fun j ↦ b - x * w j
    let v : Fin n → ℂ := fun _ ↦ b
    have hsum : ∑ j : Fin n, u j = ∑ j : Fin n, v j := by
      simp only [u, v, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [show ∑ j : Fin n, w j = 0 from sum_exp_pi_I_div_eq_zero hn, mul_zero, sub_zero]
    have hv : ∀ i (m : ℕ), v i + ((m : ℂ) + 1) ≠ 0 := fun _ m ↦ by
      simpa only [v, add_comm] using hb m
    have hprod := hasProd_prod_one_add_div_eq_gamma hsum hpole hv
    have hcongr : ∀ m : ℕ, 1 + (x / ((m : ℂ) + 1 + b)) ^ n =
        (∏ j : Fin n, (1 + u j / ((m : ℂ) + 1))) /
          (∏ j : Fin n, (1 + v j / ((m : ℂ) + 1))) := fun m ↦ by
      have hm1 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
      have hnum : ∏ j : Fin n, (1 + u j / ((m : ℂ) + 1)) =
          (((m : ℂ) + 1 + b) ^ n + x ^ n) / ((m : ℂ) + 1) ^ n := by
        calc ∏ j : Fin n, (1 + u j / ((m : ℂ) + 1))
            = ∏ j : Fin n, (((m : ℂ) + 1 + b - x * w j) / ((m : ℂ) + 1)) :=
              Finset.prod_congr rfl fun j _ ↦ by simp only [u, w]; field_simp [hm1]; ring
          _ = (∏ j : Fin n, ((m : ℂ) + 1 + b - x * w j)) / ∏ _j : Fin n, ((m : ℂ) + 1) := by
              rw [Finset.prod_div_distrib]
          _ = (((m : ℂ) + 1 + b) ^ n + x ^ n) / ((m : ℂ) + 1) ^ n := by
              rw [prod_sub_mul_exp_pi_I_div_eq_pow_add hn1 ((m : ℂ) + 1 + b) x,
                Finset.prod_const, Finset.card_fin]
      have hden : ∏ j : Fin n, (1 + v j / ((m : ℂ) + 1)) =
          ((m : ℂ) + 1 + b) ^ n / ((m : ℂ) + 1) ^ n := by
        simp only [v, Finset.prod_const, Finset.card_fin]
        rw [show (1 : ℂ) + b / ((m : ℂ) + 1) = ((m : ℂ) + 1 + b) / ((m : ℂ) + 1) by
            field_simp [hm1], div_pow]
      rw [hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero n hm1),
        div_pow, one_add_div (pow_ne_zero n (hb m))]
    have hlim : ∏ j : Fin n, Gamma (v j + 1) / Gamma (u j + 1) =
        (Gamma (1 + b) ^ n / (b ^ n + x ^ n)) * ∏ j : Fin n, (Gamma (b - x * w j))⁻¹ := by
      have hbx_prod : ∏ j : Fin n, (b - x * w j) = b ^ n + x ^ n :=
        prod_sub_mul_exp_pi_I_div_eq_pow_add hn1 b x
      have hne : ∀ j : Fin n, b - x * w j ≠ 0 := fun j h0 ↦ hbx <| by
        rw [← hbx_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) h0
      calc ∏ j : Fin n, Gamma (v j + 1) / Gamma (u j + 1)
          = ∏ j : Fin n, Gamma (1 + b) / ((b - x * w j) * Gamma (b - x * w j)) :=
            Finset.prod_congr rfl fun j _ ↦ by
              rw [Gamma_add_one _ (hne j)]; simp only [v, add_comm b 1]
        _ = (∏ _j : Fin n, Gamma (1 + b)) /
              ((∏ j : Fin n, (b - x * w j)) * ∏ j : Fin n, Gamma (b - x * w j)) := by
            rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
        _ = (Gamma (1 + b) ^ n / (b ^ n + x ^ n)) * ∏ j : Fin n, (Gamma (b - x * w j))⁻¹ := by
            rw [Finset.prod_const, Finset.card_fin, hbx_prod, Finset.prod_inv_distrib,
              div_mul_eq_div_div, div_eq_mul_inv (Gamma (1 + b) ^ n / (b ^ n + x ^ n))]
    rw [hlim] at hprod; exact hprod.congr_fun hcongr

/-- `tprod` form of Dieckmann's `n`-th power Gamma product identity (`Fin n` indexing). -/
theorem tprod_one_add_div_pow_eq_gamma {n : ℕ} (hn : 2 ≤ n) {b x : ℂ}
    (hb : ∀ m : ℕ, (m : ℂ) + 1 + b ≠ 0) (hbx : b ^ n + x ^ n ≠ 0) :
    ∏' m : ℕ, (1 + (x / ((m : ℂ) + 1 + b)) ^ n) =
      (Gamma (1 + b) ^ n / (b ^ n + x ^ n)) *
        ∏ j : Fin n, (Gamma (b - x * exp (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ))))⁻¹ :=
  (hasProd_one_add_div_pow_eq_gamma hn hb hbx).tprod_eq

/-- Dieckmann's `n`-th power Gamma product identity indexed over `j ∈ Finset.Icc 1 n`. -/
theorem hasProd_one_add_div_pow_eq_gamma_Icc {n : ℕ} (hn : 2 ≤ n) {b x : ℂ}
    (hb : ∀ m : ℕ, (m : ℂ) + 1 + b ≠ 0) (hbx : b ^ n + x ^ n ≠ 0) :
    HasProd (fun m : ℕ ↦ 1 + (x / ((m : ℂ) + 1 + b)) ^ n)
      ((Gamma (1 + b) ^ n / (b ^ n + x ^ n)) *
        ∏ j ∈ Finset.Icc 1 n,
          (Gamma (b - x * exp (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ))))⁻¹) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let g : ℕ → ℂ := fun j ↦
    (Gamma (b - x * exp (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ))))⁻¹
  have hg : g n = g 0 := by
    have harg : I * (π : ℂ) * (2 * (n : ℂ) + 1) / (n : ℂ) =
        I * (π : ℂ) * (2 * ((0 : ℕ) : ℂ) + 1) / (n : ℂ) + 2 * (π : ℂ) * I := by
      field_simp [hn0]; ring
    simp only [g, harg, exp_add, exp_two_pi_mul_I, mul_one]
  have hIcc : ∏ j ∈ Finset.Icc 1 n, g j = ∏ j : Fin n, g j := by
    have h1 : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by ext k; simp; omega
    have h2 : Finset.range n = insert 0 (Finset.Ico 1 n) := by ext k; simp; omega
    rw [Fin.prod_univ_eq_prod_range g n, h1, h2,
      Finset.prod_insert (by simp), Finset.prod_insert (by simp), hg]
  simpa only [g, hIcc] using hasProd_one_add_div_pow_eq_gamma hn hb hbx

/-- `tprod` form of Dieckmann's `n`-th power Gamma product identity (`Finset.Icc 1 n`). -/
theorem tprod_one_add_div_pow_eq_gamma_Icc {n : ℕ} (hn : 2 ≤ n) {b x : ℂ}
    (hb : ∀ m : ℕ, (m : ℂ) + 1 + b ≠ 0) (hbx : b ^ n + x ^ n ≠ 0) :
    ∏' m : ℕ, (1 + (x / ((m : ℂ) + 1 + b)) ^ n) =
      (Gamma (1 + b) ^ n / (b ^ n + x ^ n)) *
        ∏ j ∈ Finset.Icc 1 n,
          (Gamma (b - x * exp (I * (π : ℂ) * (2 * (j : ℂ) + 1) / (n : ℂ))))⁻¹ :=
  (hasProd_one_add_div_pow_eq_gamma_Icc hn hb hbx).tprod_eq

end Dieckmann

/-! ### Quadratic Reciprocal-Polynomial Infinite Products -/

section QuadraticProduct

/-- Quadratic reciprocal-polynomial Gamma product formula for arbitrary square roots
`r ^ 2 = a ^ 2 - b` and `s ^ 2 = a ^ 2 - b + z`, assuming `(m : ℂ) ^ 2 + 2 * a * m + b ≠ 0`
and `(m : ℂ) ^ 2 + 2 * a * m + b - z ≠ 0` for all `m : ℕ`. -/
theorem hasProd_one_sub_div_sq_add_eq_gamma_of_sq {a b z r s : ℂ}
    (hr : r ^ 2 = a ^ 2 - b) (hs : s ^ 2 = a ^ 2 - b + z)
    (hb : ∀ m : ℕ, (m : ℂ) ^ 2 + 2 * a * (m : ℂ) + b ≠ 0)
    (hbz : ∀ m : ℕ, (m : ℂ) ^ 2 + 2 * a * (m : ℂ) + b - z ≠ 0) :
    HasProd (fun m : ℕ ↦ 1 - z / (((m : ℂ) + 1) ^ 2 + 2 * a * ((m : ℂ) + 1) + b))
      ((b / (b - z)) * (Gamma (a - r) * Gamma (a + r)) /
        (Gamma (a - s) * Gamma (a + s))) := by
  let u : Bool → ℂ := fun t ↦ if t then a - s else a + s
  let v : Bool → ℂ := fun t ↦ if t then a - r else a + r
  have hsum : ∑ i : Bool, u i = ∑ i : Bool, v i := by simp [u, v]
  have hfac_r : ∀ k : ℂ, (k + a - r) * (k + a + r) = k ^ 2 + 2 * a * k + b := fun k ↦ by
    linear_combination -hr
  have hfac_s : ∀ k : ℂ, (k + a - s) * (k + a + s) = k ^ 2 + 2 * a * k + b - z := fun k ↦ by
    linear_combination -hs
  have hu : ∀ i (m : ℕ), u i + ((m : ℂ) + 1) ≠ 0 := fun i m ↦ by
    have hprod_ne : (((m : ℂ) + 1 + a - s) * ((m : ℂ) + 1 + a + s)) ≠ 0 := by
      rw [hfac_s]; exact_mod_cast hbz (m + 1)
    cases i
    · exact fun h0 ↦ hprod_ne (by
        have h := congrArg (((m : ℂ) + 1 + a - s) * ·) h0
        simp only [u, Bool.false_eq_true, ↓reduceIte, mul_zero] at h
        linear_combination h)
    · exact fun h0 ↦ hprod_ne (by
        have h := congrArg (· * ((m : ℂ) + 1 + a + s)) h0
        simp only [u, ↓reduceIte, zero_mul] at h
        linear_combination h)
  have hv : ∀ i (m : ℕ), v i + ((m : ℂ) + 1) ≠ 0 := fun i m ↦ by
    have hprod_ne : (((m : ℂ) + 1 + a - r) * ((m : ℂ) + 1 + a + r)) ≠ 0 := by
      rw [hfac_r]; exact_mod_cast hb (m + 1)
    cases i
    · exact fun h0 ↦ hprod_ne (by
        have h := congrArg (((m : ℂ) + 1 + a - r) * ·) h0
        simp only [v, Bool.false_eq_true, ↓reduceIte, mul_zero] at h
        linear_combination h)
    · exact fun h0 ↦ hprod_ne (by
        have h := congrArg (· * ((m : ℂ) + 1 + a + r)) h0
        simp only [v, ↓reduceIte, zero_mul] at h
        linear_combination h)
  have hprod := hasProd_prod_one_add_div_eq_gamma hsum hu hv
  have hcongr : ∀ m : ℕ, 1 - z / (((m : ℂ) + 1) ^ 2 + 2 * a * ((m : ℂ) + 1) + b) =
      (∏ i : Bool, (1 + u i / ((m : ℂ) + 1))) /
        (∏ i : Bool, (1 + v i / ((m : ℂ) + 1))) := fun m ↦ by
    have hm1 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    have hden_ne : ((m : ℂ) + 1) ^ 2 + 2 * a * ((m : ℂ) + 1) + b ≠ 0 := by
      exact_mod_cast hb (m + 1)
    simp only [Fintype.prod_bool, u, v, ↓reduceIte, Bool.false_eq_true]
    have h1 : (1 + (a - s) / ((m : ℂ) + 1)) * (1 + (a + s) / ((m : ℂ) + 1)) =
        (((m : ℂ) + 1) ^ 2 + 2 * a * ((m : ℂ) + 1) + b - z) / ((m : ℂ) + 1) ^ 2 := by
      rw [← hfac_s]; field_simp [hm1]; ring
    have h2 : (1 + (a - r) / ((m : ℂ) + 1)) * (1 + (a + r) / ((m : ℂ) + 1)) =
        (((m : ℂ) + 1) ^ 2 + 2 * a * ((m : ℂ) + 1) + b) / ((m : ℂ) + 1) ^ 2 := by
      rw [← hfac_r]; field_simp [hm1]; ring
    rw [h1, h2, div_div_div_cancel_right₀ (pow_ne_zero 2 hm1), sub_div, div_self hden_ne]
  have har0 : (a - r) * (a + r) = b := by linear_combination -hr
  have has0 : (a - s) * (a + s) = b - z := by linear_combination -hs
  have hbz0 : b - z ≠ 0 := by simpa using hbz 0
  have har_ne : a - r ≠ 0 ∧ a + r ≠ 0 := mul_ne_zero_iff.mp (har0.symm ▸ by simpa using hb 0)
  have has_ne : a - s ≠ 0 ∧ a + s ≠ 0 := mul_ne_zero_iff.mp (has0.symm ▸ hbz0)
  have hGas_ne : Gamma (a - s) ≠ 0 ∧ Gamma (a + s) ≠ 0 :=
    ⟨Gamma_ne_zero fun m hm ↦ by
      cases m with
      | zero => exact has_ne.1 (by simpa using hm)
      | succ m =>
        have h1 := hu true m
        simp only [u, ↓reduceIte] at h1
        apply h1; simp only [Nat.cast_add, Nat.cast_one] at hm; linear_combination hm,
     Gamma_ne_zero fun m hm ↦ by
      cases m with
      | zero => exact has_ne.2 (by simpa using hm)
      | succ m =>
        have h1 := hu false m
        simp only [u, Bool.false_eq_true, ↓reduceIte] at h1
        apply h1; simp only [Nat.cast_add, Nat.cast_one] at hm; linear_combination hm⟩
  have hlim : ∏ i : Bool, Gamma (v i + 1) / Gamma (u i + 1) =
      (b / (b - z)) * (Gamma (a - r) * Gamma (a + r)) / (Gamma (a - s) * Gamma (a + s)) := by
    simp only [Fintype.prod_bool, u, v, ↓reduceIte, Bool.false_eq_true,
      Gamma_add_one _ har_ne.1, Gamma_add_one _ har_ne.2,
      Gamma_add_one _ has_ne.1, Gamma_add_one _ has_ne.2, div_mul_div_comm]
    rw [show (a - r) * Gamma (a - r) * ((a + r) * Gamma (a + r)) =
        ((a - r) * (a + r)) * (Gamma (a - r) * Gamma (a + r)) by ring,
      show (a - s) * Gamma (a - s) * ((a + s) * Gamma (a + s)) =
        ((a - s) * (a + s)) * (Gamma (a - s) * Gamma (a + s)) by ring,
      har0, has0]
    field_simp [hbz0, hGas_ne.1, hGas_ne.2]
  rw [hlim] at hprod; exact hprod.congr_fun hcongr

/-- Quadratic reciprocal-polynomial Gamma product identity using the principal square root
`Complex.sqrt`: for `a, b, z : ℂ` with `(m : ℂ) ^ 2 + 2 * a * m + b ≠ 0` and
`(m : ℂ) ^ 2 + 2 * a * m + b - z ≠ 0` for all `m : ℕ`,
`∏_{m=1}^∞ (1 - z / (m² + 2am + b)) = (b/(b-z)) * Γ(a - √(a²-b)) Γ(a + √(a²-b)) /
(Γ(a - √(a²-b+z)) Γ(a + √(a²-b+z)))`. -/
theorem hasProd_one_sub_div_sq_add_eq_gamma {a b z : ℂ}
    (hb : ∀ m : ℕ, (m : ℂ) ^ 2 + 2 * a * (m : ℂ) + b ≠ 0)
    (hbz : ∀ m : ℕ, (m : ℂ) ^ 2 + 2 * a * (m : ℂ) + b - z ≠ 0) :
    HasProd (fun m : ℕ ↦ 1 - z / (((m : ℂ) + 1) ^ 2 + 2 * a * ((m : ℂ) + 1) + b))
      ((b / (b - z)) *
        (Gamma (a - Complex.sqrt (a ^ 2 - b)) * Gamma (a + Complex.sqrt (a ^ 2 - b))) /
        (Gamma (a - Complex.sqrt (a ^ 2 - b + z)) *
          Gamma (a + Complex.sqrt (a ^ 2 - b + z)))) :=
  hasProd_one_sub_div_sq_add_eq_gamma_of_sq
    (Complex.cpow_nat_inv_pow (a ^ 2 - b) two_ne_zero)
    (Complex.cpow_nat_inv_pow (a ^ 2 - b + z) two_ne_zero) hb hbz

/-- `tprod` form of `PaperLib.Complex.hasProd_one_sub_div_sq_add_eq_gamma`. -/
theorem tprod_one_sub_div_sq_add_eq_gamma {a b z : ℂ}
    (hb : ∀ m : ℕ, (m : ℂ) ^ 2 + 2 * a * (m : ℂ) + b ≠ 0)
    (hbz : ∀ m : ℕ, (m : ℂ) ^ 2 + 2 * a * (m : ℂ) + b - z ≠ 0) :
    ∏' m : ℕ, (1 - z / (((m : ℂ) + 1) ^ 2 + 2 * a * ((m : ℂ) + 1) + b)) =
      (b / (b - z)) *
        (Gamma (a - Complex.sqrt (a ^ 2 - b)) * Gamma (a + Complex.sqrt (a ^ 2 - b))) /
        (Gamma (a - Complex.sqrt (a ^ 2 - b + z)) *
          Gamma (a + Complex.sqrt (a ^ 2 - b + z))) :=
  (hasProd_one_sub_div_sq_add_eq_gamma hb hbz).tprod_eq

end QuadraticProduct

/-! ### Half-Integer and Unit-Integer Gamma Reflection Formulas -/

section Reflection

/-- Half-integer trigonometric Gamma reflection formula: for every `z : ℂ`,
`Gamma (1 / 2 + z) * Gamma (1 / 2 - z) = π / cos (π * z)`. -/
theorem gamma_one_half_add_mul_gamma_one_half_sub (z : ℂ) :
    Gamma (1 / 2 + z) * Gamma (1 / 2 - z) = (π : ℂ) / cos ((π : ℂ) * z) := by
  have href := Gamma_mul_Gamma_one_sub (1 / 2 + z)
  rwa [show (1 : ℂ) - (1 / 2 + z) = 1 / 2 - z by ring,
    show (π : ℂ) * (1 / 2 + z) = (π : ℂ) * z + (π : ℂ) / 2 by ring,
    sin_add_pi_div_two] at href

/-- Half-integer hyperbolic Gamma reflection formula: for every `z : ℂ`,
`Gamma (1 / 2 + I * z) * Gamma (1 / 2 - I * z) = π / cosh (π * z)`. -/
theorem gamma_one_half_add_I_mul_gamma_one_half_sub (z : ℂ) :
    Gamma (1 / 2 + I * z) * Gamma (1 / 2 - I * z) = (π : ℂ) / cosh ((π : ℂ) * z) := by
  have h := gamma_one_half_add_mul_gamma_one_half_sub (I * z)
  rwa [show (π : ℂ) * (I * z) = ((π : ℂ) * z) * I by ring, cos_mul_I] at h

/-- Unit-integer trigonometric Gamma reflection formula: for every `z : ℂ` with `z ≠ 0`,
`Gamma (1 + z) * Gamma (1 - z) = π * z / sin (π * z)`. -/
theorem gamma_one_add_mul_gamma_one_sub {z : ℂ} (hz : z ≠ 0) :
    Gamma (1 + z) * Gamma (1 - z) = (π : ℂ) * z / sin ((π : ℂ) * z) := by
  rw [add_comm 1 z, Gamma_add_one z hz, mul_assoc, Gamma_mul_Gamma_one_sub z]; ring

/-- Unit-integer hyperbolic Gamma reflection formula: for every `z : ℂ` with `z ≠ 0`,
`Gamma (1 + I * z) * Gamma (1 - I * z) = π * z / sinh (π * z)`. -/
theorem gamma_one_add_I_mul_gamma_one_sub {z : ℂ} (hz : z ≠ 0) :
    Gamma (1 + I * z) * Gamma (1 - I * z) = (π : ℂ) * z / sinh ((π : ℂ) * z) := by
  have h := gamma_one_add_mul_gamma_one_sub (mul_ne_zero I_ne_zero hz)
  rw [show (π : ℂ) * (I * z) = ((π : ℂ) * z) * I by ring, sin_mul_I] at h
  rwa [mul_div_mul_right _ _ I_ne_zero] at h

end Reflection

/-! ### Complex Hyperbolic Infinite Products -/

section HyperbolicComplex

/-- Complex infinite product for `sinh (π * z) / (π * z)`: for `z ≠ 0`,
`HasProd (fun m ↦ 1 + z ^ 2 / (m + 1) ^ 2) (sinh (π * z) / (π * z))`. -/
theorem hasProd_one_add_sq_div_eq_sinh_div {z : ℂ} (hz : z ≠ 0) :
    HasProd (fun m : ℕ ↦ 1 + z ^ 2 / ((m : ℂ) + 1) ^ 2)
      (sinh ((π : ℂ) * z) / ((π : ℂ) * z)) := by
  have hmult : Multipliable (fun m : ℕ ↦ 1 + z ^ 2 / ((m : ℂ) + 1) ^ 2) := by
    refine Complex.multipliable_one_add_of_summable ?_
    have h1 : Summable (fun n : ℕ ↦ ‖z‖ ^ 2 / (n : ℝ) ^ 2) := by
      simpa only [mul_one_div] using
        (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (‖z‖ ^ 2)
    have h2 : Summable (fun m : ℕ ↦ ‖z‖ ^ 2 / ((m : ℝ) + 1) ^ 2) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
    refine h2.of_norm_bounded fun m ↦ ?_
    rw [norm_div, norm_pow, norm_pow,
      show (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine hmult.hasProd_iff_tendsto_nat.mpr ?_
  have hpiIz : (π : ℂ) * (I * z) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (mul_ne_zero I_ne_zero hz)
  have heuler := (Complex.tendsto_euler_sin_prod (I * z)).div_const ((π : ℂ) * (I * z))
  have hsin_eq : sin ((π : ℂ) * (I * z)) / ((π : ℂ) * (I * z)) =
      sinh ((π : ℂ) * z) / ((π : ℂ) * z) := by
    rw [show (π : ℂ) * (I * z) = ((π : ℂ) * z) * I by ring, sin_mul_I,
      mul_div_mul_right _ _ I_ne_zero]
  rw [hsin_eq] at heuler
  refine heuler.congr fun n ↦ ?_
  rw [mul_div_cancel_left₀ _ hpiIz]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [mul_pow, I_sq, neg_one_mul, neg_div, sub_neg_eq_add]

/-- `tprod` form of `PaperLib.Complex.hasProd_one_add_sq_div_eq_sinh_div`. -/
theorem tprod_one_add_sq_div_eq_sinh_div {z : ℂ} (hz : z ≠ 0) :
    ∏' m : ℕ, (1 + z ^ 2 / ((m : ℂ) + 1) ^ 2) = sinh ((π : ℂ) * z) / ((π : ℂ) * z) :=
  (hasProd_one_add_sq_div_eq_sinh_div hz).tprod_eq

/-- Complex infinite product for `cosh (π * z)`:
`HasProd (fun k ↦ 1 + 4 * z ^ 2 / (2 * k + 1) ^ 2) (cosh (π * z))`. -/
theorem hasProd_one_add_four_mul_sq_div_eq_cosh (z : ℂ) :
    HasProd (fun k : ℕ ↦ 1 + 4 * z ^ 2 / (2 * (k : ℂ) + 1) ^ 2) (cosh ((π : ℂ) * z)) := by
  by_cases hcosh : cosh ((π : ℂ) * z) = 0
  · rw [hcosh]
    have hcos : cos (((π : ℂ) * z) * I) = 0 := by rwa [cos_mul_I]
    obtain ⟨m, hm⟩ := cos_eq_zero_iff.mp hcos
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2z : 2 * z * I = 2 * (m : ℂ) + 1 := by
      have hm' := congrArg (· * 2) hm
      rw [show ((π : ℂ) * z * I) * 2 = (π : ℂ) * (2 * z * I) by ring,
        show ((2 * (m : ℂ) + 1) * (π : ℂ) / 2) * 2 = (π : ℂ) * (2 * (m : ℂ) + 1) by ring] at hm'
      exact mul_left_cancel₀ hpi hm'
    have h4z : 4 * z ^ 2 = -((2 * (m : ℂ) + 1) ^ 2) := by
      calc 4 * z ^ 2 = -(2 * z * I) ^ 2 := by rw [mul_pow, mul_pow, I_sq]; ring
        _ = -(2 * (m : ℂ) + 1) ^ 2 := by rw [h2z]
    let k : ℕ := if 0 ≤ m then m.toNat else (-m - 1).toNat
    have hk_sq : (2 * (k : ℂ) + 1) ^ 2 = (2 * (m : ℂ) + 1) ^ 2 := by
      by_cases hm0 : 0 ≤ m
      · have hkc : (k : ℂ) = (m : ℂ) := by
          exact_mod_cast (by simp only [k, hm0, ↓reduceIte, Int.toNat_of_nonneg hm0] : (k : ℤ) = m)
        rw [hkc]
      · have hkc : (k : ℂ) = -(m : ℂ) - 1 := by
          exact_mod_cast (by
            simp only [k, hm0, ↓reduceIte]; exact Int.toNat_of_nonneg (by omega) :
            (k : ℤ) = -m - 1)
        rw [hkc]; ring
    have hk0 : (2 * (k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * k + 1).ne'
    refine hasProd_zero_of_exists_eq_zero ⟨k, ?_⟩
    rw [h4z, ← hk_sq]; field_simp [hk0]; ring
  · let u : Bool → ℂ := fun b ↦ if b then -1 / 2 + I * z else -1 / 2 - I * z
    let v : Bool → ℂ := fun _ ↦ -1 / 2
    have hsum : ∑ i : Bool, u i = ∑ i : Bool, v i := by simp [u, v]; ring
    have hz_ne_half : ∀ m : ℤ, z * I ≠ (m : ℂ) + 1 / 2 := fun m hm ↦ hcosh <| by
      rw [← cos_mul_I, show ((π : ℂ) * z) * I = (2 * (m : ℂ) + 1) * (π : ℂ) / 2 by
        linear_combination (π : ℂ) * hm]
      exact cos_eq_zero_iff.mpr ⟨m, rfl⟩
    have hu : ∀ i (m : ℕ), u i + ((m : ℂ) + 1) ≠ 0 := fun i m ↦ by
      cases i
      · simp only [u, Bool.false_eq_true, ↓reduceIte]
        intro h0; apply hz_ne_half (m : ℤ); linear_combination -h0
      · simp only [u, ↓reduceIte]
        intro h0; apply hz_ne_half (-((m : ℤ) + 1)); push_cast; linear_combination h0
    have hv : ∀ i (m : ℕ), v i + ((m : ℂ) + 1) ≠ 0 := fun _ m ↦ by
      have hne : (((m : ℝ) + 1 / 2 : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1 / 2).ne'
      simp only [v]; intro h0; apply hne; push_cast; linear_combination h0
    have hprod := hasProd_prod_one_add_div_eq_gamma hsum hu hv
    have hcongr : ∀ k : ℕ, 1 + 4 * z ^ 2 / (2 * (k : ℂ) + 1) ^ 2 =
        (∏ i : Bool, (1 + u i / ((k : ℂ) + 1))) /
          (∏ i : Bool, (1 + v i / ((k : ℂ) + 1))) := fun k ↦ by
      have hk1 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      have hodd : (2 * (k : ℂ) + 1) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < 2 * k + 1).ne'
      simp only [Fintype.prod_bool, u, v, ↓reduceIte, Bool.false_eq_true]
      have hnum : (1 + (-1 / 2 + I * z) / ((k : ℂ) + 1)) *
            (1 + (-1 / 2 - I * z) / ((k : ℂ) + 1)) =
          ((2 * (k : ℂ) + 1) ^ 2 + 4 * z ^ 2) / (4 * ((k : ℂ) + 1) ^ 2) := by
        rw [show (1 + (-1 / 2 + I * z) / ((k : ℂ) + 1)) *
              (1 + (-1 / 2 - I * z) / ((k : ℂ) + 1)) =
            ((2 * (k : ℂ) + 1) ^ 2 - 4 * I ^ 2 * z ^ 2) / (4 * ((k : ℂ) + 1) ^ 2) by
          field_simp [hk1]; ring, I_sq]
        ring
      have hden : (1 + (-1 / 2 : ℂ) / ((k : ℂ) + 1)) * (1 + (-1 / 2 : ℂ) / ((k : ℂ) + 1)) =
          (2 * (k : ℂ) + 1) ^ 2 / (4 * ((k : ℂ) + 1) ^ 2) := by
        field_simp [hk1]; ring
      rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk1)),
        add_div, div_self (pow_ne_zero 2 hodd)]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hG_half : Gamma (1 / 2) ^ 2 = (π : ℂ) := by
      simpa only [add_zero, sub_zero, mul_zero, cos_zero, div_one, sq] using
        gamma_one_half_add_mul_gamma_one_half_sub 0
    have hlim : ∏ i : Bool, Gamma (v i + 1) / Gamma (u i + 1) = cosh ((π : ℂ) * z) := by
      simp only [Fintype.prod_bool, u, v, ↓reduceIte, Bool.false_eq_true,
        show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num,
        show (-1 / 2 + I * z : ℂ) + 1 = 1 / 2 + I * z by ring,
        show (-1 / 2 - I * z : ℂ) + 1 = 1 / 2 - I * z by ring]
      calc (Gamma (1 / 2) / Gamma (1 / 2 + I * z)) * (Gamma (1 / 2) / Gamma (1 / 2 - I * z))
          = Gamma (1 / 2) ^ 2 / (Gamma (1 / 2 + I * z) * Gamma (1 / 2 - I * z)) := by ring
        _ = (π : ℂ) / ((π : ℂ) / cosh ((π : ℂ) * z)) := by
            rw [hG_half, gamma_one_half_add_I_mul_gamma_one_half_sub]
        _ = cosh ((π : ℂ) * z) := by field_simp [hpi, hcosh]
    rw [hlim] at hprod; exact hprod.congr_fun hcongr

/-- `tprod` form of `PaperLib.Complex.hasProd_one_add_four_mul_sq_div_eq_cosh`. -/
theorem tprod_one_add_four_mul_sq_div_eq_cosh (z : ℂ) :
    ∏' k : ℕ, (1 + 4 * z ^ 2 / (2 * (k : ℂ) + 1) ^ 2) = cosh ((π : ℂ) * z) :=
  (hasProd_one_add_four_mul_sq_div_eq_cosh z).tprod_eq

/-- Odd-denominator complex infinite product for `cosh (π * z / 2)`:
`HasProd (fun k ↦ 1 + z ^ 2 / (2 * k + 1) ^ 2) (cosh (π * z / 2))`. -/
theorem hasProd_one_add_sq_div_odd_eq_cosh (z : ℂ) :
    HasProd (fun k : ℕ ↦ 1 + z ^ 2 / (2 * (k : ℂ) + 1) ^ 2) (cosh ((π : ℂ) * z / 2)) := by
  have h := hasProd_one_add_four_mul_sq_div_eq_cosh (z / 2)
  rw [show (π : ℂ) * (z / 2) = (π : ℂ) * z / 2 by ring] at h
  exact h.congr_fun fun k ↦ by rw [show 4 * (z / 2) ^ 2 = z ^ 2 by ring]

/-- `tprod` form of `PaperLib.Complex.hasProd_one_add_sq_div_odd_eq_cosh`. -/
theorem tprod_one_add_sq_div_odd_eq_cosh (z : ℂ) :
    ∏' k : ℕ, (1 + z ^ 2 / (2 * (k : ℂ) + 1) ^ 2) = cosh ((π : ℂ) * z / 2) :=
  (hasProd_one_add_sq_div_odd_eq_cosh z).tprod_eq

end HyperbolicComplex

end Complex

namespace Real

open _root_.Real

/-! ### Real Hyperbolic Infinite Products and Vertical Gamma Modulus -/

section HyperbolicReal

private lemma hasProd_ofReal_iff {f : ℕ → ℝ} {a : ℝ}
    (h : HasProd (fun m : ℕ ↦ (f m : ℂ)) (a : ℂ)) : HasProd f a := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp h
  change Tendsto (fun s : Finset ℕ ↦ (∏ m ∈ s, (f m : ℂ)).re) _ (𝓝 (a : ℂ).re) at ht
  simpa only [HasProd, Function.comp_def, ← Complex.ofReal_prod, Complex.ofReal_re] using ht

/-- Real infinite product for `sinh (π * x) / (π * x)`: for `x ≠ 0`,
`HasProd (fun m ↦ 1 + x ^ 2 / (m + 1) ^ 2) (sinh (π * x) / (π * x))`. -/
theorem hasProd_one_add_sq_div_eq_sinh_div {x : ℝ} (hx : x ≠ 0) :
    HasProd (fun m : ℕ ↦ 1 + x ^ 2 / ((m : ℝ) + 1) ^ 2) (sinh (π * x) / (π * x)) := by
  refine hasProd_ofReal_iff ?_
  have h := Complex.hasProd_one_add_sq_div_eq_sinh_div (Complex.ofReal_ne_zero.mpr hx)
  push_cast [Complex.ofReal_sinh] at h ⊢; exact h

/-- `tprod` form of `PaperLib.Real.hasProd_one_add_sq_div_eq_sinh_div`. -/
theorem tprod_one_add_sq_div_eq_sinh_div {x : ℝ} (hx : x ≠ 0) :
    ∏' m : ℕ, (1 + x ^ 2 / ((m : ℝ) + 1) ^ 2) = sinh (π * x) / (π * x) :=
  (hasProd_one_add_sq_div_eq_sinh_div hx).tprod_eq

/-- Real infinite product for `cosh (π * x)`:
`HasProd (fun k ↦ 1 + 4 * x ^ 2 / (2 * k + 1) ^ 2) (cosh (π * x))`. -/
theorem hasProd_one_add_four_mul_sq_div_eq_cosh (x : ℝ) :
    HasProd (fun k : ℕ ↦ 1 + 4 * x ^ 2 / (2 * (k : ℝ) + 1) ^ 2) (cosh (π * x)) := by
  refine hasProd_ofReal_iff ?_
  have h := Complex.hasProd_one_add_four_mul_sq_div_eq_cosh (x : ℂ)
  push_cast [Complex.ofReal_cosh] at h ⊢; exact h

/-- `tprod` form of `PaperLib.Real.hasProd_one_add_four_mul_sq_div_eq_cosh`. -/
theorem tprod_one_add_four_mul_sq_div_eq_cosh (x : ℝ) :
    ∏' k : ℕ, (1 + 4 * x ^ 2 / (2 * (k : ℝ) + 1) ^ 2) = cosh (π * x) :=
  (hasProd_one_add_four_mul_sq_div_eq_cosh x).tprod_eq

/-- Odd-denominator real infinite product for `cosh (π * x / 2)`:
`HasProd (fun k ↦ 1 + x ^ 2 / (2 * k + 1) ^ 2) (cosh (π * x / 2))`. -/
theorem hasProd_one_add_sq_div_odd_eq_cosh (x : ℝ) :
    HasProd (fun k : ℕ ↦ 1 + x ^ 2 / (2 * (k : ℝ) + 1) ^ 2) (cosh (π * x / 2)) := by
  refine hasProd_ofReal_iff ?_
  have h := Complex.hasProd_one_add_sq_div_odd_eq_cosh (x : ℂ)
  push_cast [Complex.ofReal_cosh] at h ⊢; exact h

/-- `tprod` form of `PaperLib.Real.hasProd_one_add_sq_div_odd_eq_cosh`. -/
theorem tprod_one_add_sq_div_odd_eq_cosh (x : ℝ) :
    ∏' k : ℕ, (1 + x ^ 2 / (2 * (k : ℝ) + 1) ^ 2) = cosh (π * x / 2) :=
  (hasProd_one_add_sq_div_odd_eq_cosh x).tprod_eq

/-- Real vertical Gamma modulus infinite product (`HasProd` form): for `a, x : ℝ` with
`m + 1 + a ≠ 0` for all `m : ℕ`,
`HasProd (fun m ↦ 1 + x ^ 2 / (m + 1 + a) ^ 2)
  (Real.Gamma (a + 1) ^ 2 / Complex.normSq (Complex.Gamma (a + 1 + I * x)))`. -/
theorem hasProd_one_add_sq_div_add_eq_gamma_sq_div_normSq {a : ℝ} (x : ℝ)
    (ha : ∀ m : ℕ, (m : ℝ) + 1 + a ≠ 0) :
    HasProd (fun m : ℕ ↦ 1 + x ^ 2 / ((m : ℝ) + 1 + a) ^ 2)
      (Gamma (a + 1) ^ 2 / Complex.normSq (Complex.Gamma ((a : ℂ) + 1 + Complex.I * (x : ℂ)))) := by
  let u : Bool → ℂ := fun b ↦ if b then (a : ℂ) + Complex.I * (x : ℂ)
    else (a : ℂ) - Complex.I * (x : ℂ)
  let v : Bool → ℂ := fun _ ↦ (a : ℂ)
  have hsum : ∑ i : Bool, u i = ∑ i : Bool, v i := by simp [u, v]; ring
  have haC : ∀ m : ℕ, (a : ℂ) + ((m : ℂ) + 1) ≠ 0 := fun m h0 ↦ ha m <| by
    have hre := congrArg Complex.re h0; simpa [add_comm, add_assoc] using hre
  have hu : ∀ i (m : ℕ), u i + ((m : ℂ) + 1) ≠ 0 := fun i m h0 ↦ ha m <| by
    have hre := congrArg Complex.re h0
    cases i <;> simpa [u, add_comm, add_assoc] using hre
  have hv : ∀ i (m : ℕ), v i + ((m : ℂ) + 1) ≠ 0 := fun _ m ↦ haC m
  have hprod := Complex.hasProd_prod_one_add_div_eq_gamma hsum hu hv
  have hcongr : ∀ m : ℕ,
      (((1 + x ^ 2 / ((m : ℝ) + 1 + a) ^ 2 : ℝ) : ℂ)) =
        (∏ i : Bool, (1 + u i / ((m : ℂ) + 1))) /
          (∏ i : Bool, (1 + v i / ((m : ℂ) + 1))) := fun m ↦ by
    have hm1 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    have hma : (m : ℂ) + 1 + (a : ℂ) ≠ 0 := by exact_mod_cast ha m
    simp only [Fintype.prod_bool, u, v, ↓reduceIte, Bool.false_eq_true]
    have hnum : (1 + ((a : ℂ) + Complex.I * (x : ℂ)) / ((m : ℂ) + 1)) *
          (1 + ((a : ℂ) - Complex.I * (x : ℂ)) / ((m : ℂ) + 1)) =
        (((m : ℂ) + 1 + (a : ℂ)) ^ 2 + (x : ℂ) ^ 2) / ((m : ℂ) + 1) ^ 2 := by
      rw [show (1 + ((a : ℂ) + Complex.I * (x : ℂ)) / ((m : ℂ) + 1)) *
            (1 + ((a : ℂ) - Complex.I * (x : ℂ)) / ((m : ℂ) + 1)) =
          (((m : ℂ) + 1 + (a : ℂ)) ^ 2 - Complex.I ^ 2 * (x : ℂ) ^ 2) / ((m : ℂ) + 1) ^ 2 by
        field_simp [hm1]; ring, Complex.I_sq]
      ring
    have hden : (1 + (a : ℂ) / ((m : ℂ) + 1)) * (1 + (a : ℂ) / ((m : ℂ) + 1)) =
        ((m : ℂ) + 1 + (a : ℂ)) ^ 2 / ((m : ℂ) + 1) ^ 2 := by field_simp [hm1]
    rw [hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero 2 hm1)]
    push_cast; rw [add_div, div_self (pow_ne_zero 2 hma)]
  have hconj : (a : ℂ) + 1 - Complex.I * (x : ℂ) =
      starRingEnd ℂ ((a : ℂ) + 1 + Complex.I * (x : ℂ)) := by apply Complex.ext <;> simp
  have hlim : ∏ i : Bool, Complex.Gamma (v i + 1) / Complex.Gamma (u i + 1) =
      (((Gamma (a + 1) ^ 2 /
        Complex.normSq (Complex.Gamma ((a : ℂ) + 1 + Complex.I * (x : ℂ))) : ℝ) : ℂ)) := by
    simp only [Fintype.prod_bool, u, v, ↓reduceIte, Bool.false_eq_true,
      show (a : ℂ) + Complex.I * (x : ℂ) + 1 = (a : ℂ) + 1 + Complex.I * (x : ℂ) by ring,
      show (a : ℂ) - Complex.I * (x : ℂ) + 1 = (a : ℂ) + 1 - Complex.I * (x : ℂ) by ring,
      hconj, Complex.Gamma_conj, div_mul_div_comm]
    rw [Complex.mul_conj, ← sq, show (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.Gamma_ofReal, Complex.ofReal_div, Complex.ofReal_pow]
  exact hasProd_ofReal_iff ((hlim ▸ hprod).congr_fun hcongr)

/-- Real vertical Gamma modulus infinite product (`tprod` form): for `a, x : ℝ` with
`m + 1 + a ≠ 0` for all `m : ℕ`,
`Real.Gamma (a + 1) ^ 2 / Complex.normSq (Complex.Gamma (a + 1 + I * x)) =
  ∏' m : ℕ, (1 + x ^ 2 / (m + 1 + a) ^ 2)`. -/
theorem gamma_sq_div_normSq_gamma_eq_tprod {a : ℝ} (x : ℝ)
    (ha : ∀ m : ℕ, (m : ℝ) + 1 + a ≠ 0) :
    Gamma (a + 1) ^ 2 / Complex.normSq (Complex.Gamma ((a : ℂ) + 1 + Complex.I * (x : ℂ))) =
      ∏' m : ℕ, (1 + x ^ 2 / ((m : ℝ) + 1 + a) ^ 2) :=
  (hasProd_one_add_sq_div_add_eq_gamma_sq_div_normSq x ha).tprod_eq.symm

end HyperbolicReal

end Real

end PaperLib
