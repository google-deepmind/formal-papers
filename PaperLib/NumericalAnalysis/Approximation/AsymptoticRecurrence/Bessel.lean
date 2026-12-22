/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
public import PaperLib.NumericalAnalysis.Approximation.AsymptoticRecurrence.LevinSidi

import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import PaperLib.NumericalAnalysis.Approximation.AsymptoticRecurrence.Oscillatory

/-!
# Levin–Sidi Recurrences for Uniformly Sampled Bessel Sequences

All-order large-argument Hankel amplitude representations for `Real.besselJ ν` across every real
order `ν : ℝ` (extending Watson's `-1 / 2 < ν` integral representation downward via the contiguous
recurrence `2 ν J_ν(x) = x J_{ν - 1}(x) + x J_{ν + 1}(x)`), and unconditional membership of
uniformly sampled Bessel sequences `k ↦ J_ν(k d)` in the second-order Poincaré Levin–Sidi class
`AsymptoticRecurrence.IsLevinSidiSeq 2` for all `ν, d : ℝ` (covering generic oscillatory steps
`sin d ≠ 0`, resonant multiples `d = m π` including critical phases `cos (ν π / 2 + π / 4) = 0`
and spherical half-integer orders `ν = ±1 / 2`, zero step `d = 0`, and negative steps `d < 0`).

## Main results

* `AsymptoticRecurrence.exists_besselJ_hankelRepresentation`: complex Hankel amplitude
  representation and all-order inverse-power asymptotic remainder bounds for `Real.besselJ ν` at
  every real order `ν : ℝ`.
* `AsymptoticRecurrence.isLevinSidiSeq_besselJ_of_pos`: membership `J_ν(k d) ∈ B^{(2)}` for all
  `ν : ℝ` and `0 < d`.
* `AsymptoticRecurrence.isLevinSidiSeq_besselJ`,
  `AsymptoticRecurrence.isLevinSidiSeq_complex_besselJ_re`: unconditional membership
  `J_ν(k d) ∈ B^{(2)}` for all `ν, d : ℝ` (both `Real.besselJ` and `(Complex.besselJ ν (k d)).re`).

## References

* [F. W. J. Olver, *Asymptotics and Special Functions*][olver1974] (1974), Academic Press,
  doi:10.1016/c2013-0-11254-8.
* [D. Levin and A. Sidi, *Two New Classes of Nonlinear Transformations for Accelerating the
  Convergence of Infinite Integrals and Series*][levin-sidi1981] (1981), Appl. Math. Comput. 9,
  175–215, doi:10.1016/0096-3003(81)90028-x.
* [A. Sidi, *Practical Extrapolation Methods*][sidi2003] (2003), Cambridge University Press,
  doi:10.1017/cbo9780511546815.
* [W. Gautschi, *Computational Aspects of Three-Term Recurrence Relations*][gautschi1967] (1967),
  SIAM Rev. 9, 24–82, doi:10.1137/1009002.
* David Levin, *Behaviour Preserving Extensions of Univariate and Bivariate Functions*,
  arXiv:2410.09423 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace AsymptoticRecurrence

open Filter Asymptotics
open scoped Topology

/-! ### 1. All-order Hankel amplitude representation via downward contiguous induction -/

private def HasHankelRep (ν : ℝ) : Prop :=
  ∃ (A : ℝ → ℂ) (c : ℕ → ℂ),
    c 0 = 1 ∧
    c 1 = Complex.I * (((4 * ν ^ 2 - 1) / 8 : ℝ) : ℂ) ∧
    (∀ M : ℕ, ∃ C ≥ 0, ∀ x ≥ (1 : ℝ),
      ‖A x - ∑ k ∈ Finset.range M, c k * (x : ℂ) ^ (-(k : ℤ))‖ ≤ C * x ^ (-(M : ℝ))) ∧
    ∀ x > (0 : ℝ), Real.besselJ ν x =
      Real.sqrt (2 / (Real.pi * x)) *
        (Complex.exp (Complex.I * (Real.hankelPhase ν x : ℂ)) * A x).re

private lemma hasHankelRep_of_gt_neg_half {ν : ℝ} (hν : -1 / 2 < ν) : HasHankelRep ν :=
  ⟨Complex.hankelAmplitude ν, fun k ↦ Complex.I ^ k * (Real.hankelCoeff ν k : ℂ),
    by simp,
    by simp,
    fun M ↦ Complex.exists_hankelAmplitude_sub_sum_le hν M,
    fun _ hx ↦ Real.besselJ_eq_sqrt_mul_re_hankelAmplitude hν hx⟩

private lemma norm_two_mul_I_mul_div_ofReal (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖2 * Complex.I * (μ : ℂ) / (x : ℂ)‖ = 2 * |μ| * x⁻¹ := by
  rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx, div_eq_mul_inv]

private lemma hasHankelRep_sub_one {μ : ℝ} (h0 : HasHankelRep μ) (h1 : HasHankelRep (μ + 1)) :
    HasHankelRep (μ - 1) := by
  rcases h0 with ⟨A₀, c₀, hc₀0, _, hbd₀, hrep₀⟩
  rcases h1 with ⟨A₁, c₁, hc₁0, hc₁1, hbd₁, hrep₁⟩
  let A : ℝ → ℂ := fun x ↦ A₁ x - (2 * Complex.I * (μ : ℂ) / (x : ℂ)) * A₀ x
  let c : ℕ → ℂ := fun
    | 0 => c₁ 0
    | k + 1 => c₁ (k + 1) - 2 * Complex.I * (μ : ℂ) * c₀ k
  refine ⟨A, c, hc₁0, ?_, ?_, ?_⟩
  · -- Step 1: verify the subleading coefficient `c 1`
    dsimp only [c]
    rw [hc₁1, hc₀0, mul_one]
    push_cast
    ring
  · -- Step 2: propagate the `O(x^{-M})` remainder bounds on `x ≥ 1`
    intro M
    cases M with
    | zero =>
      obtain ⟨C₀, hC₀, hb₀⟩ := hbd₀ 0
      obtain ⟨C₁, hC₁, hb₁⟩ := hbd₁ 0
      refine ⟨C₁ + 2 * |μ| * C₀, by positivity, fun x hx ↦ ?_⟩
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      have hb₀x := hb₀ x hx
      have hb₁x := hb₁ x hx
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, neg_zero,
        Real.rpow_zero, mul_one] at hb₀x hb₁x ⊢
      have hcoef : ‖2 * Complex.I * (μ : ℂ) / (x : ℂ)‖ ≤ 2 * |μ| := by
        rw [norm_two_mul_I_mul_div_ofReal μ hx0, ← div_eq_mul_inv]
        exact div_le_self (by positivity) hx
      calc ‖A₁ x - (2 * Complex.I * (μ : ℂ) / (x : ℂ)) * A₀ x‖
          ≤ ‖A₁ x‖ + ‖(2 * Complex.I * (μ : ℂ) / (x : ℂ)) * A₀ x‖ := norm_sub_le _ _
        _ = ‖A₁ x‖ + ‖2 * Complex.I * (μ : ℂ) / (x : ℂ)‖ * ‖A₀ x‖ := by rw [norm_mul]
        _ ≤ C₁ + (2 * |μ|) * C₀ :=
            add_le_add hb₁x (mul_le_mul hcoef hb₀x (norm_nonneg _) (by positivity))
        _ = C₁ + 2 * |μ| * C₀ := by ring
    | succ m =>
      obtain ⟨C₀, hC₀, hb₀⟩ := hbd₀ m
      obtain ⟨C₁, hC₁, hb₁⟩ := hbd₁ (m + 1)
      refine ⟨C₁ + 2 * |μ| * C₀, by positivity, fun x hx ↦ ?_⟩
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      have hsum : ∑ k ∈ Finset.range (m + 1), c k * (x : ℂ) ^ (-(k : ℤ)) =
          (∑ k ∈ Finset.range (m + 1), c₁ k * (x : ℂ) ^ (-(k : ℤ))) -
            (2 * Complex.I * (μ : ℂ) / (x : ℂ)) *
              ∑ k ∈ Finset.range m, c₀ k * (x : ℂ) ^ (-(k : ℤ)) := by
        rw [Finset.sum_range_succ' (fun k ↦ c k * (x : ℂ) ^ (-(k : ℤ))),
          Finset.sum_range_succ' (fun k ↦ c₁ k * (x : ℂ) ^ (-(k : ℤ)))]
        dsimp only [c]
        have hshift : ∑ k ∈ Finset.range m,
            (c₁ (k + 1) - 2 * Complex.I * (μ : ℂ) * c₀ k) * (x : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) =
            (∑ k ∈ Finset.range m, c₁ (k + 1) * (x : ℂ) ^ (-((k + 1 : ℕ) : ℤ))) -
              (2 * Complex.I * (μ : ℂ) / (x : ℂ)) *
                ∑ k ∈ Finset.range m, c₀ k * (x : ℂ) ^ (-(k : ℤ)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show -((k + 1 : ℕ) : ℤ) = -1 + -(k : ℤ) by push_cast; ring, zpow_add₀ hxC,
            zpow_neg_one, div_eq_mul_inv]
          ring
        rw [hshift]
        ring
      have hdecomp : A x - ∑ k ∈ Finset.range (m + 1), c k * (x : ℂ) ^ (-(k : ℤ)) =
          (A₁ x - ∑ k ∈ Finset.range (m + 1), c₁ k * (x : ℂ) ^ (-(k : ℤ))) -
            (2 * Complex.I * (μ : ℂ) / (x : ℂ)) *
              (A₀ x - ∑ k ∈ Finset.range m, c₀ k * (x : ℂ) ^ (-(k : ℤ))) := by
        dsimp only [A]
        rw [hsum]
        ring
      have hcoef := norm_two_mul_I_mul_div_ofReal μ hx0
      have hpow : x⁻¹ * x ^ (-(m : ℝ)) = x ^ (-((m + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hx0]
        congr 1
        push_cast
        ring
      rw [hdecomp]
      calc ‖(A₁ x - ∑ k ∈ Finset.range (m + 1), c₁ k * (x : ℂ) ^ (-(k : ℤ))) -
              (2 * Complex.I * (μ : ℂ) / (x : ℂ)) *
                (A₀ x - ∑ k ∈ Finset.range m, c₀ k * (x : ℂ) ^ (-(k : ℤ)))‖
          ≤ ‖A₁ x - ∑ k ∈ Finset.range (m + 1), c₁ k * (x : ℂ) ^ (-(k : ℤ))‖ +
              ‖2 * Complex.I * (μ : ℂ) / (x : ℂ)‖ *
                ‖A₀ x - ∑ k ∈ Finset.range m, c₀ k * (x : ℂ) ^ (-(k : ℤ))‖ := by
            simpa only [norm_mul] using norm_sub_le
              (A₁ x - ∑ k ∈ Finset.range (m + 1), c₁ k * (x : ℂ) ^ (-(k : ℤ)))
              ((2 * Complex.I * (μ : ℂ) / (x : ℂ)) *
                (A₀ x - ∑ k ∈ Finset.range m, c₀ k * (x : ℂ) ^ (-(k : ℤ))))
        _ ≤ C₁ * x ^ (-((m + 1 : ℕ) : ℝ)) + (2 * |μ| * x⁻¹) * (C₀ * x ^ (-(m : ℝ))) :=
            add_le_add (hb₁ x hx)
              (hcoef ▸ mul_le_mul_of_nonneg_left (hb₀ x hx) (norm_nonneg _))
        _ = (C₁ + 2 * |μ| * C₀) * x ^ (-((m + 1 : ℕ) : ℝ)) := by
            linear_combination 2 * |μ| * C₀ * hpow
  · -- Step 3: deduce the `J_{μ - 1}` representation via the contiguous recurrence
    intro x hx
    have hrec : Real.besselJ (μ - 1) x =
        (2 * μ / x) * Real.besselJ μ x - Real.besselJ (μ + 1) x := by
      field_simp [hx.ne']
      linear_combination -(Real.two_mul_self_mul_besselJ μ x)
    let E : ℂ := Complex.exp (Complex.I * (Real.hankelPhase (μ - 1) x : ℂ))
    have hexp₀ : Complex.exp (Complex.I * (Real.hankelPhase μ x : ℂ)) = -Complex.I * E := by
      dsimp only [E]
      rw [Real.hankelPhase_def, Real.hankelPhase_def,
        show Complex.I * ((x - μ * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ) =
          -(((Real.pi : ℂ) / 2) * Complex.I) +
            Complex.I * ((x - (μ - 1) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    have hexp₁ : Complex.exp (Complex.I * (Real.hankelPhase (μ + 1) x : ℂ)) = -E := by
      dsimp only [E]
      rw [Real.hankelPhase_def, Real.hankelPhase_def,
        show Complex.I * ((x - (μ + 1) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ) =
          -((Real.pi : ℂ) * Complex.I) +
            Complex.I * ((x - (μ - 1) * Real.pi / 2 - Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, neg_one_mul]
    rw [hrec, hrep₀ x hx, hrep₁ x hx, hexp₀, hexp₁]
    have hre : (2 * μ / x) * (-Complex.I * E * A₀ x).re - (-E * A₁ x).re = (E * A x).re := by
      have hEq : (((2 * μ / x : ℝ) : ℂ) * (-Complex.I * E * A₀ x) - (-E * A₁ x)) = E * A x := by
        dsimp only [A]
        push_cast
        ring
      rw [← Complex.re_ofReal_mul, ← Complex.sub_re, hEq]
    linear_combination Real.sqrt (2 / (Real.pi * x)) * hre

private lemma hasHankelRep_of_add_nat_gt :
    ∀ (n : ℕ) {ν : ℝ}, -1 / 2 < ν + (n : ℝ) → HasHankelRep ν
  | 0, _, hν => hasHankelRep_of_gt_neg_half (by simpa using hν)
  | n + 1, ν, hν => by
    have h0 : HasHankelRep (ν + 1) :=
      hasHankelRep_of_add_nat_gt n (by push_cast at hν; linarith)
    have h1 : HasHankelRep (ν + 1 + 1) :=
      hasHankelRep_of_add_nat_gt n (by push_cast at hν; linarith)
    simpa only [add_sub_cancel_right] using hasHankelRep_sub_one h0 h1

/-- **All-order Hankel asymptotic representation of `Real.besselJ`**: for every real order `ν : ℝ`,
there exist a complex amplitude `A : ℝ → ℂ` and asymptotic coefficients `c : ℕ → ℂ` with `c 0 = 1`,
`c 1 = i (4 ν² - 1) / 8`, full `O(x^{-M})` remainder bounds on `x ≥ 1` for every `M : ℕ`, and
`J_ν(x) = √(2 / (π x)) Re(e^{i ω(ν, x)} A(x))` for all `x > 0`. -/
theorem exists_besselJ_hankelRepresentation (ν : ℝ) :
    ∃ (A : ℝ → ℂ) (c : ℕ → ℂ),
      c 0 = 1 ∧
      c 1 = Complex.I * (((4 * ν ^ 2 - 1) / 8 : ℝ) : ℂ) ∧
      (∀ M : ℕ, ∃ C ≥ 0, ∀ x ≥ (1 : ℝ),
        ‖A x - ∑ k ∈ Finset.range M, c k * (x : ℂ) ^ (-(k : ℤ))‖ ≤ C * x ^ (-(M : ℝ))) ∧
      ∀ x > (0 : ℝ), Real.besselJ ν x =
        Real.sqrt (2 / (Real.pi * x)) *
          (Complex.exp (Complex.I * (Real.hankelPhase ν x : ℂ)) * A x).re :=
  hasHankelRep_of_add_nat_gt (Nat.ceil (-ν) + 1) (by push_cast; linarith [Nat.le_ceil (-ν)])

/-! ### 2. Second-order Levin–Sidi recurrences for uniformly sampled Bessel sequences -/

private lemma hasComplexInvPowAsymptotic_comp_mul_pos {A : ℝ → ℂ} {c : ℕ → ℂ} {d : ℝ}
    (hd : 0 < d)
    (hbd : ∀ M : ℕ, ∃ C ≥ 0, ∀ x ≥ (1 : ℝ),
      ‖A x - ∑ j ∈ Finset.range M, c j * (x : ℂ) ^ (-(j : ℤ))‖ ≤ C * x ^ (-(M : ℝ))) :
    HasComplexInvPowAsymptotic (fun k : ℕ ↦ A ((k : ℝ) * d)) 0
      (fun j ↦ c j * ((d ^ (-(j : ℤ)) : ℝ) : ℂ)) := by
  rw [hasComplexInvPowAsymptotic_def]
  intro N
  obtain ⟨C, _, hCN⟩ := hbd N
  refine IsBigO.of_bound (C * d ^ (-(N : ℝ))) ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil d⁻¹ + 1)] with k hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk1
  have hkd1 : (1 : ℝ) ≤ (k : ℝ) * d := by
    have hceil : d⁻¹ ≤ (k : ℝ) :=
      (Nat.le_ceil d⁻¹).trans (by exact_mod_cast (show Nat.ceil d⁻¹ ≤ k by omega))
    calc (1 : ℝ) = d⁻¹ * d := (inv_mul_cancel₀ hd.ne').symm
      _ ≤ (k : ℝ) * d := mul_le_mul_of_nonneg_right hceil hd.le
  have hsum : ∑ j ∈ Finset.range N,
      (c j * ((d ^ (-(j : ℤ)) : ℝ) : ℂ)) * (((k : ℝ) ^ ((0 : ℤ) - (j : ℤ)) : ℝ) : ℂ) =
      ∑ j ∈ Finset.range N, c j * (((k : ℝ) * d : ℝ) : ℂ) ^ (-(j : ℤ)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [zero_sub, mul_assoc, ← Complex.ofReal_mul, mul_comm (d ^ _), ← mul_zpow,
        Complex.ofReal_zpow]
  rw [hsum]
  calc ‖A ((k : ℝ) * d) - ∑ j ∈ Finset.range N, c j * (((k : ℝ) * d : ℝ) : ℂ) ^ (-(j : ℤ))‖
      ≤ C * ((k : ℝ) * d) ^ (-(N : ℝ)) := hCN ((k : ℝ) * d) hkd1
    _ = C * d ^ (-(N : ℝ)) * ‖(k : ℝ) ^ ((0 : ℤ) - (N : ℤ))‖ := by
        rw [Real.mul_rpow hk0.le hd.le, zero_sub, Real.rpow_neg_natCast, Real.norm_eq_abs,
          abs_of_pos (zpow_pos hk0 _)]
        ring

private lemma hasInvPowAsymptotic_re_const_mul {B : ℕ → ℂ} {cd : ℕ → ℂ} (ζ : ℂ)
    (hB : HasComplexInvPowAsymptotic B 0 cd) :
    HasInvPowAsymptotic (fun k ↦ (ζ * B k).re) 0 (fun j ↦ (ζ * cd j).re) := by
  rw [hasComplexInvPowAsymptotic_def] at hB
  rw [hasInvPowAsymptotic_iff]
  intro N
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hB N)
  refine isBigO_iff.mpr ⟨‖ζ‖ * C, ?_⟩
  filter_upwards [hC] with k hk
  have hre : (ζ * B k).re - ∑ j ∈ Finset.range N, (ζ * cd j).re * (k : ℝ) ^ ((0 : ℤ) - (j : ℤ)) =
      (ζ * (B k - ∑ j ∈ Finset.range N, cd j * (((k : ℝ) ^ ((0 : ℤ) - (j : ℤ)) : ℝ) : ℂ))).re := by
    rw [mul_sub, Complex.sub_re, Finset.mul_sum, Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, mul_comm _ (((k : ℝ) ^ ((0 : ℤ) - (j : ℤ)) : ℝ) : ℂ),
        Complex.re_ofReal_mul, mul_comm]
  rw [hre, Real.norm_eq_abs]
  calc |(ζ * _).re| ≤ ‖ζ * _‖ := Complex.abs_re_le_norm _
    _ = ‖ζ‖ * ‖_‖ := norm_mul _ _
    _ ≤ ‖ζ‖ * (C * ‖(k : ℝ) ^ ((0 : ℤ) - (N : ℤ))‖) :=
        mul_le_mul_of_nonneg_left hk (norm_nonneg ζ)
    _ = ‖ζ‖ * C * ‖(k : ℝ) ^ ((0 : ℤ) - (N : ℤ))‖ := (mul_assoc _ _ _).symm

private lemma hasInvPowAsymptotic_tail_of_zero {b : ℕ → ℝ} {r : ℤ} {c' : ℕ → ℝ}
    (hb : HasInvPowAsymptotic b r c') (hc0 : c' 0 = 0) :
    HasInvPowAsymptotic b (r - 1) (fun j ↦ c' (j + 1)) := by
  rw [hasInvPowAsymptotic_iff] at hb ⊢
  intro N
  refine (hb (N + 1)).congr' (Eventually.of_forall fun k ↦ ?_)
    (Eventually.of_forall fun k ↦ by rw [show r - ((N + 1 : ℕ) : ℤ) = r - 1 - (N : ℤ) by omega])
  dsimp only
  rw [Finset.sum_range_succ', hc0, zero_mul, add_zero]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show r - ((j + 1 : ℕ) : ℤ) = r - 1 - (j : ℤ) by omega]

private lemma isLevinSidiSeq_besselJ_of_oscillatory_re {ν d : ℝ} (hd : 0 < d) {A : ℝ → ℂ}
    (hrep : ∀ x > (0 : ℝ), Real.besselJ ν x =
      Real.sqrt (2 / (Real.pi * x)) *
        (Complex.exp (Complex.I * (Real.hankelPhase ν x : ℂ)) * A x).re)
    (hw : IsLevinSidiSeq 2 (fun k : ℕ ↦
      (Complex.exp (Complex.I * (Real.hankelPhase ν ((k : ℝ) * d) : ℂ)) * A ((k : ℝ) * d)).re)) :
    IsLevinSidiSeq 2 (fun k : ℕ ↦ Real.besselJ ν ((k : ℝ) * d)) := by
  refine ((hw.rpow_mul (-1 / 2)).smul (Real.sqrt (2 / (Real.pi * d)))).congr ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  rw [hrep ((k : ℝ) * d) (mul_pos hk0 hd),
    show 2 / (Real.pi * ((k : ℝ) * d)) = (2 / (Real.pi * d)) * (k : ℝ)⁻¹ by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_eq_rpow (k : ℝ),
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hk0.le, mul_assoc]

/-- For every real order `ν : ℝ` and positive step `0 < d`, the uniformly sampled Bessel sequence
`fun k : ℕ ↦ Real.besselJ ν ((k : ℝ) * d)` belongs to `IsLevinSidiSeq 2`. -/
theorem isLevinSidiSeq_besselJ_of_pos (ν : ℝ) {d : ℝ} (hd : 0 < d) :
    IsLevinSidiSeq 2 (fun k : ℕ ↦ Real.besselJ ν ((k : ℝ) * d)) := by
  by_cases hsin : Real.sin d ≠ 0
  · -- Step 1: generic oscillatory step `sin d ≠ 0` via complex Hankel pair
    obtain ⟨A, c, hc0, _, hbd, hrep⟩ := exists_besselJ_hankelRepresentation ν
    let φ₀ : ℝ := -(ν * Real.pi / 2 + Real.pi / 4)
    have hB := hasComplexInvPowAsymptotic_comp_mul_pos hd hbd
    have hcd0 : c 0 * ((d ^ (-(0 : ℤ)) : ℝ) : ℂ) ≠ 0 := by simp [hc0]
    have hw := isLevinSidiSeq_re_exp_mul_of_hasComplexInvPowAsymptotic hB hcd0 hsin φ₀
    refine isLevinSidiSeq_besselJ_of_oscillatory_re hd hrep (hw.congr (Eventually.of_forall ?_))
    intro k
    have hph : d * (k : ℝ) + φ₀ = Real.hankelPhase ν ((k : ℝ) * d) := by
      rw [Real.hankelPhase_def]
      dsimp only [φ₀]
      ring
    dsimp only
    rw [hph]
  · -- Step 2: resonant step `d = m π` (`m ≥ 1`), splitting `ν = 1 / 2` and `ν ≠ 1 / 2`
    push Not at hsin
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
    have hn0 : 0 ≤ n := by
      have hnr : (0 : ℝ) ≤ (n : ℝ) := nonneg_of_mul_nonneg_left (hn ▸ hd.le) Real.pi_pos
      exact_mod_cast hnr
    let m : ℕ := n.toNat
    have hm : (m : ℝ) * Real.pi = d := by
      rw [← hn]
      exact congrArg (· * Real.pi) (by exact_mod_cast Int.toNat_of_nonneg hn0)
    by_cases hνhalf : ν = 1 / 2
    · subst hνhalf
      refine ((isLevinSidiSeq_const 0).mono (by norm_num)).congr ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hkd : 0 < (k : ℝ) * d := mul_pos (by positivity) hd
      rw [Real.besselJ_one_half hkd, ← hm,
        show (k : ℝ) * ((m : ℝ) * Real.pi) = ((k * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi, mul_zero]
    · obtain ⟨A, c, hc0, hc1, hbd, hrep⟩ := exists_besselJ_hankelRepresentation ν
      let ζ : ℂ := Complex.exp (-Complex.I * ((ν * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ))
      let cd : ℕ → ℂ := fun j ↦ c j * ((d ^ (-(j : ℤ)) : ℝ) : ℂ)
      let b : ℕ → ℝ := fun k ↦ (ζ * A ((k : ℝ) * d)).re
      have hb0 : HasInvPowAsymptotic b 0 (fun j ↦ (ζ * cd j).re) :=
        hasInvPowAsymptotic_re_const_mul ζ (hasComplexInvPowAsymptotic_comp_mul_pos hd hbd)
      have hw_eq : ∀ k : ℕ,
          (Complex.exp (Complex.I * (Real.hankelPhase ν ((k : ℝ) * d) : ℂ)) *
              A ((k : ℝ) * d)).re = (-1 : ℝ) ^ (m * k) * b k := fun k ↦ by
        have hexp : Complex.exp (Complex.I * (Real.hankelPhase ν ((k : ℝ) * d) : ℂ)) =
            (((-1 : ℝ) ^ (m * k) : ℝ) : ℂ) * ζ := by
          dsimp only [ζ]
          rw [Real.hankelPhase_def, ← hm,
            show Complex.I * (((k : ℝ) * ((m : ℝ) * Real.pi) - ν * Real.pi / 2 -
              Real.pi / 4 : ℝ) : ℂ) =
              ((m * k : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I) +
                (-Complex.I * ((ν * Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ)) by push_cast; ring,
            Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
          push_cast
          rfl
        rw [hexp, mul_assoc, Complex.re_ofReal_mul]
      have hw : IsLevinSidiSeq 2 (fun k : ℕ ↦ (-1 : ℝ) ^ (m * k) * b k) := by
        by_cases hζre : ζ.re = 0
        · have hνmhalf : ν ≠ -1 / 2 := fun hm' ↦ by
            have h1 : ζ.re = 1 := by
              dsimp only [ζ]
              rw [hm', show (-1 / 2 : ℝ) * Real.pi / 2 + Real.pi / 4 = 0 by ring,
                Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.one_re]
            exact one_ne_zero (h1.symm.trans hζre)
          have h4ν : 4 * ν ^ 2 - 1 ≠ 0 := fun h0 ↦ by
            rcases mul_eq_zero.mp (show (2 * ν - 1) * (2 * ν + 1) = 0 by linarith) with h | h
            · exact hνhalf (by linarith)
            · exact hνmhalf (by linarith)
          have hζim : ζ.im ≠ 0 := fun him ↦
            Complex.exp_ne_zero _ (Complex.ext hζre him)
          have hb1 := hasInvPowAsymptotic_tail_of_zero hb0 (by simpa [cd, hc0] using hζre)
          have hc1_ne : (ζ * cd 1).re ≠ 0 := by
            have hval : (ζ * cd 1).re = -ζ.im * ((4 * ν ^ 2 - 1) / 8 * d⁻¹) := by
              dsimp only [cd]
              rw [hc1, Nat.cast_one, zpow_neg_one, mul_assoc, ← Complex.ofReal_mul,
                Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
                Complex.ofReal_re, Complex.ofReal_im]
              ring
            rw [hval]
            exact mul_ne_zero (neg_ne_zero.mpr hζim)
              (mul_ne_zero (div_ne_zero h4ν (by norm_num)) (inv_ne_zero hd.ne'))
          exact (isLevinSidiSeq_alternating_of_hasInvPowAsymptotic hb1 hc1_ne m).mono
            (by norm_num)
        · exact (isLevinSidiSeq_alternating_of_hasInvPowAsymptotic hb0
            (by simpa [cd, hc0] using hζre) m).mono (by norm_num)
      exact isLevinSidiSeq_besselJ_of_oscillatory_re hd hrep
        (hw.congr (Eventually.of_forall fun k ↦ (hw_eq k).symm))

private lemma besselJ_neg_of_pos (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    Real.besselJ ν (-y) = Real.cos (Real.pi * ν) * Real.besselJ ν y := by
  rw [Real.besselJ_eq_rpow_mul, Real.besselJ_eq_rpow_mul,
    show -y / 2 = -(y / 2) by ring, neg_sq,
    Real.rpow_def_of_neg (neg_lt_zero.mpr (half_pos hy)),
    Real.log_neg_eq_log, ← Real.rpow_def_of_pos (half_pos hy), mul_comm ν Real.pi]
  ring

/-- For every real order `ν : ℝ` and arbitrary step `d : ℝ` (positive, zero, or negative), the
uniformly sampled Bessel sequence `fun k : ℕ ↦ Real.besselJ ν ((k : ℝ) * d)` belongs to
`IsLevinSidiSeq 2`. -/
theorem isLevinSidiSeq_besselJ (ν d : ℝ) :
    IsLevinSidiSeq 2 (fun k : ℕ ↦ Real.besselJ ν ((k : ℝ) * d)) := by
  rcases lt_trichotomy 0 d with hd | rfl | hd
  · exact isLevinSidiSeq_besselJ_of_pos ν hd
  · simpa only [mul_zero] using (isLevinSidiSeq_const (Real.besselJ ν 0)).mono (by norm_num)
  · refine ((isLevinSidiSeq_besselJ_of_pos ν (neg_pos.mpr hd)).smul
      (Real.cos (Real.pi * ν))).congr ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hy : 0 < (k : ℝ) * (-d) := mul_pos (by positivity) (neg_pos.mpr hd)
    simpa only [mul_neg, neg_neg] using (besselJ_neg_of_pos ν hy).symm

/-- Real-part complex Bessel formulation: for every `ν, d : ℝ`,
`fun k : ℕ ↦ (Complex.besselJ (ν : ℂ) (((k : ℝ) * d : ℝ) : ℂ)).re` belongs to
`IsLevinSidiSeq 2`. -/
theorem isLevinSidiSeq_complex_besselJ_re (ν d : ℝ) :
    IsLevinSidiSeq 2 (fun k : ℕ ↦ (Complex.besselJ (ν : ℂ) (((k : ℝ) * d : ℝ) : ℂ)).re) := by
  simpa only [← Real.besselJ_eq_re] using isLevinSidiSeq_besselJ ν d

end AsymptoticRecurrence

end
