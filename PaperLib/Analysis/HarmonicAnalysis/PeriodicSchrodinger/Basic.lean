/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Periodic Linear Schrödinger Evolution and Maximal Estimates on the Circle

Foundational theory for 1D periodic linear Schrödinger evolutions and maximal estimates on
`𝕋 = ℝ/ℤ` (`UnitAddCircle`) and `[0, 1]`:

1. **Unitary periodic linear Schrödinger group on `TauCeti.CircleSobolev s ℂ`**:
   `AddCircle.periodicSchrodingerOp s t` multiplies coefficient `n` by `exp (2 π i n² t)`.
2. **Frequency-localized evolution and explicit `sSup` maximal functions**:
   `AddCircle.periodicSchrodingerSum`, `AddCircle.periodicSchrodingerCircle`,
   `AddCircle.periodicSchrodingerMaxOn`, `AddCircle.periodicSchrodingerMax`, and
   `AddCircle.periodicSchrodingerMaxCircle`, with Parseval's identity, continuity, periodicity,
   shift covariance, subadditivity, and `AddCircle.integral_haarAddCircle_eq_intervalIntegral`.
3. **Canonical open periodic Schrödinger maximal conjecture**:
   canonical `Prop` predicates `AddCircle.SchrodingerMaximalConjectureAt` and
   `AddCircle.SchrodingerMaximalConjecture`, monotonicity, endpoint reduction to `p = 4`,
   `[1, N]` vs. `[-N, N]` equivalence, single-mode witness, and sharpness refutation for `p > 4`.

## Main declarations

* Sobolev propagator: `AddCircle.periodicSchrodingerOp`, `AddCircle.coeff_periodicSchrodingerOp`,
  `AddCircle.periodicSchrodingerOp_zero`, `AddCircle.periodicSchrodingerOp_add`,
  `AddCircle.periodicSchrodingerOp_add_int`, `AddCircle.norm_periodicSchrodingerOp`,
  `AddCircle.periodicSchrodingerOp_single`.
* Frequency-localized evolution: `AddCircle.periodicSchrodingerSum`,
  `AddCircle.periodicSchrodingerCircle`, `AddCircle.continuous_periodicSchrodingerSum`,
  `AddCircle.integral_norm_sq_periodicSchrodingerSum`,
  `AddCircle.toContinuousMap_periodicSchrodingerOp_sum`.
* Maximal functions & integral bridge: `AddCircle.periodicSchrodingerMaxOn`,
  `AddCircle.periodicSchrodingerMax`, `AddCircle.periodicSchrodingerMaxCircle`,
  `AddCircle.periodicSchrodingerMaxOn_Ioo_eq_Icc`, `AddCircle.periodicSchrodingerMax_eq_univ`,
  `AddCircle.continuous_periodicSchrodingerMax`,
  `AddCircle.continuous_periodicSchrodingerMaxCircle_Icc`,
  `AddCircle.integral_haarAddCircle_eq_intervalIntegral`.
* Open conjecture & witnesses: `AddCircle.SchrodingerMaximalConjectureAt`,
  `AddCircle.SchrodingerMaximalConjecture`, `AddCircle.schrodingerMaximalConjectureAt_of_le`,
  `AddCircle.schrodingerMaximalConjecture_iff_four`,
  `AddCircle.schrodingerMaximalConjectureAt_iff_symm`,
  `AddCircle.schrodingerMaximalConjectureAt_single_mode`,
  `AddCircle.not_schrodingerMaximalConjectureAt_of_gt_four`.

## References

* Alex Barron, *An $L^4$ maximal estimate for quadratic Weyl sums*, arXiv:2011.09885 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Real

namespace AddCircle

/-! ### Part 1: Unitary Periodic Linear Schrödinger Group on `TauCeti.CircleSobolev s ℂ` -/

private lemma norm_exp_two_pi_I_mul (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_phase (n : ℤ) (x t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t : ℂ)))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) * x + (n : ℝ) ^ 2 * t : ℝ) : ℂ) by
    push_cast; ring]
  exact norm_exp_two_pi_I_mul _

private lemma norm_schrodingerPhase (n : ℤ) (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t : ℂ))‖ = 1 := by
  simpa [mul_assoc] using norm_exp_phase n 0 t

private lemma exp_two_pi_I_int (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]

private def periodicSchrodingerFun (s t : ℝ) (f : TauCeti.CircleSobolev s ℂ) :
    TauCeti.CircleSobolev s ℂ where
  coeff n := Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t : ℂ)) * f.coeff n
  memℓp_weight_smul_coeff :=
    TauCeti.CircleSobolev.memℓp_of_forall_le (a := f) (C := 1) fun n ↦ by
      rw [one_mul, norm_mul, norm_schrodingerPhase, one_mul]

private lemma periodicSchrodingerFun_comp (s t₁ t₂ : ℝ) (f : TauCeti.CircleSobolev s ℂ) :
    periodicSchrodingerFun s t₁ (periodicSchrodingerFun s t₂ f) =
      periodicSchrodingerFun s (t₁ + t₂) f :=
  TauCeti.CircleSobolev.ext <| funext fun n ↦ by
    dsimp [periodicSchrodingerFun]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- The unitary periodic linear Schrödinger propagator at time `t` on `TauCeti.CircleSobolev s ℂ`,
multiplying the `n`-th Fourier coefficient by `exp (2 π i n² t)`. -/
def periodicSchrodingerOp (s t : ℝ) :
    TauCeti.CircleSobolev s ℂ ≃ₗᵢ[ℂ] TauCeti.CircleSobolev s ℂ where
  toFun := periodicSchrodingerFun s t
  invFun := periodicSchrodingerFun s (-t)
  map_add' _ _ := TauCeti.CircleSobolev.ext <| funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := TauCeti.CircleSobolev.ext <| funext fun _ ↦ by
    dsimp [periodicSchrodingerFun]
    simp only [TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul]; ring
  left_inv f := by
    rw [periodicSchrodingerFun_comp, neg_add_cancel]
    exact TauCeti.CircleSobolev.ext <| funext fun _ ↦ by simp [periodicSchrodingerFun]
  right_inv f := by
    rw [periodicSchrodingerFun_comp, add_neg_cancel]
    exact TauCeti.CircleSobolev.ext <| funext fun _ ↦ by simp [periodicSchrodingerFun]
  norm_map' f := by
    have h1 := TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff (periodicSchrodingerFun s t f)
    have heq : (fun n : ℤ ↦ (TauCeti.CircleSobolev.weight s n *
        ‖(periodicSchrodingerFun s t f).coeff n‖) ^ 2) =
        fun n : ℤ ↦ (TauCeti.CircleSobolev.weight s n * ‖f.coeff n‖) ^ 2 := by
      funext n; dsimp [periodicSchrodingerFun]; rw [norm_mul, norm_schrodingerPhase, one_mul]
    rw [heq] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (h1.unique (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff f))

@[simp, grind =]
theorem coeff_periodicSchrodingerOp (s t : ℝ) (f : TauCeti.CircleSobolev s ℂ) (n : ℤ) :
    (periodicSchrodingerOp s t f).coeff n =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t : ℂ)) * f.coeff n := (rfl)

@[simp] theorem periodicSchrodingerOp_symm (s t : ℝ) :
    (periodicSchrodingerOp s t).symm = periodicSchrodingerOp s (-t) := by ext f n; rfl

@[simp] theorem periodicSchrodingerOp_zero (s : ℝ) (f : TauCeti.CircleSobolev s ℂ) :
    periodicSchrodingerOp s 0 f = f := by ext n; simp

/-- Group composition law for `periodicSchrodingerOp` in time. -/
theorem periodicSchrodingerOp_add (s t₁ t₂ : ℝ) (f : TauCeti.CircleSobolev s ℂ) :
    periodicSchrodingerOp s (t₁ + t₂) f =
      periodicSchrodingerOp s t₁ (periodicSchrodingerOp s t₂ f) :=
  (periodicSchrodingerFun_comp s t₁ t₂ f).symm

/-- Time-periodicity of `periodicSchrodingerOp` under integer shifts. -/
theorem periodicSchrodingerOp_add_int (s t : ℝ) (k : ℤ) (f : TauCeti.CircleSobolev s ℂ) :
    periodicSchrodingerOp s (t + k) f = periodicSchrodingerOp s t f := by
  ext n; simp only [coeff_periodicSchrodingerOp]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * ((t + (k : ℝ) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (t : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((n ^ 2 * k : ℤ) : ℂ) by push_cast; ring,
    Complex.exp_add, exp_two_pi_I_int, mul_one]

/-- `periodicSchrodingerOp s t` preserves the `TauCeti.CircleSobolev s ℂ` norm. -/
theorem norm_periodicSchrodingerOp (s t : ℝ) (f : TauCeti.CircleSobolev s ℂ) :
    ‖periodicSchrodingerOp s t f‖ = ‖f‖ := (periodicSchrodingerOp s t).norm_map f

/-- Action of `periodicSchrodingerOp` on a single Fourier monomial. -/
@[simp] theorem periodicSchrodingerOp_single (s t : ℝ) (n : ℤ) (c : ℂ) :
    periodicSchrodingerOp s t (TauCeti.CircleSobolev.single n c) =
      TauCeti.CircleSobolev.single n
        (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t : ℂ)) * c) := by
  ext m; rcases eq_or_ne m n with rfl | hm
  · simp
  · simp [hm]

/-! ### Part 2: Frequency-Localized Periodic Linear Schrödinger Evolution -/

/-- Frequency-localized periodic linear Schrödinger evolution on `ℝ × ℝ`,
`∑ n ∈ S, a n * exp (2 π i (n x + n² t))`. -/
def periodicSchrodingerSum (a : ℤ → ℂ) (S : Finset ℤ) (x t : ℝ) : ℂ :=
  ∑ n ∈ S, a n *
    Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t : ℂ)))

theorem periodicSchrodingerSum_def (a : ℤ → ℂ) (S : Finset ℤ) (x t : ℝ) :
    periodicSchrodingerSum a S x t =
      ∑ n ∈ S, a n *
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t : ℂ))) :=
  (rfl)

@[simp, grind =] theorem periodicSchrodingerSum_empty (a : ℤ → ℂ) (x t : ℝ) :
    periodicSchrodingerSum a ∅ x t = 0 := by simp [periodicSchrodingerSum_def]

@[simp, grind =] theorem periodicSchrodingerSum_singleton (a : ℤ → ℂ) (n : ℤ) (x t : ℝ) :
    periodicSchrodingerSum a {n} x t =
      a n * Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t : ℂ))) :=
  by simp [periodicSchrodingerSum_def]

/-- Additivity of `periodicSchrodingerSum` in the Fourier coefficient sequence. -/
theorem periodicSchrodingerSum_add_left (a b : ℤ → ℂ) (S : Finset ℤ) (x t : ℝ) :
    periodicSchrodingerSum (a + b) S x t =
      periodicSchrodingerSum a S x t + periodicSchrodingerSum b S x t := by
  simp only [periodicSchrodingerSum_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `periodicSchrodingerSum` over disjoint frequency sets. -/
theorem periodicSchrodingerSum_union (a : ℤ → ℂ) {S₁ S₂ : Finset ℤ} (h : Disjoint S₁ S₂)
    (x t : ℝ) :
    periodicSchrodingerSum a (S₁ ∪ S₂) x t =
      periodicSchrodingerSum a S₁ x t + periodicSchrodingerSum a S₂ x t := Finset.sum_union h

section Evolution

variable (a : ℤ → ℂ) (S : Finset ℤ)

/-- Spatial `ℤ`-periodicity of `periodicSchrodingerSum`. -/
theorem periodicSchrodingerSum_add_int_left (x : ℝ) (k : ℤ) (t : ℝ) :
    periodicSchrodingerSum a S (x + k) t = periodicSchrodingerSum a S x t := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * ((x + (k : ℝ) : ℝ) : ℂ) +
      (n : ℂ) ^ 2 * (t : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t : ℂ)) +
        2 * (Real.pi : ℂ) * Complex.I * ((n * k : ℤ) : ℂ) by push_cast; ring,
    Complex.exp_add, exp_two_pi_I_int, mul_one]

/-- Temporal `ℤ`-periodicity of `periodicSchrodingerSum`. -/
theorem periodicSchrodingerSum_add_int_right (x t : ℝ) (k : ℤ) :
    periodicSchrodingerSum a S x (t + k) = periodicSchrodingerSum a S x t := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (x : ℂ) +
      (n : ℂ) ^ 2 * ((t + (k : ℝ) : ℝ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * (t : ℂ)) +
        2 * (Real.pi : ℂ) * Complex.I * ((n ^ 2 * k : ℤ) : ℂ) by push_cast; ring,
    Complex.exp_add, exp_two_pi_I_int, mul_one]

/-- `periodicSchrodingerSum` is `1`-periodic in space `x`. -/
theorem periodicSchrodingerSum_periodic_left (t : ℝ) :
    Function.Periodic (fun x ↦ periodicSchrodingerSum a S x t) 1 := fun x ↦ by
  simpa using periodicSchrodingerSum_add_int_left a S x 1 t

/-- `periodicSchrodingerSum` is `1`-periodic in time `t`. -/
theorem periodicSchrodingerSum_periodic_right (x : ℝ) :
    Function.Periodic (fun t ↦ periodicSchrodingerSum a S x t) 1 := fun t ↦ by
  simpa using periodicSchrodingerSum_add_int_right a S x t 1

/-- Shifting time by `t₀` multiplies each coefficient `a n` by `exp (2 π i n² t₀)`. -/
theorem periodicSchrodingerSum_time_shift (x t t₀ : ℝ) :
    periodicSchrodingerSum a S x (t + t₀) =
      periodicSchrodingerSum
        (fun n ↦ a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t₀ : ℂ))) S x t := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  conv_rhs => rw [mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Shifting space by `x₀` multiplies each coefficient `a n` by `exp (2 π i n x₀)`. -/
theorem periodicSchrodingerSum_space_shift (x x₀ t : ℝ) :
    periodicSchrodingerSum a S (x + x₀) t =
      periodicSchrodingerSum
        (fun n ↦ a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x₀ : ℂ))) S x t := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  conv_rhs => rw [mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Pointwise triangle-inequality bound `‖periodicSchrodingerSum a S x t‖ ≤ ∑ n ∈ S, ‖a n‖`. -/
theorem norm_periodicSchrodingerSum_le (x t : ℝ) :
    ‖periodicSchrodingerSum a S x t‖ ≤ ∑ n ∈ S, ‖a n‖ :=
  (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun n _ ↦ by
    rw [norm_mul, norm_exp_phase, mul_one]

/-- Joint continuity of `(x, t) ↦ periodicSchrodingerSum a S x t` on `ℝ × ℝ`. -/
theorem continuous_periodicSchrodingerSum :
    Continuous (fun p : ℝ × ℝ ↦ periodicSchrodingerSum a S p.1 p.2) := by
  simp only [periodicSchrodingerSum_def]; fun_prop

end Evolution

private lemma intervalIntegral_exp_two_pi_I_int (k : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) =
      if k = 0 then 1 else 0 := by
  have hfc := congrFun (fourierCoeff_fourier (T := (1 : ℝ)) k) 0
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, div_one, one_smul] at hfc
  rw [show (fun x : ℝ ↦ fourier (T := (1 : ℝ)) (-0) (x : UnitAddCircle) •
      fourier (T := (1 : ℝ)) k (x : UnitAddCircle)) =
      fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) from funext fun x ↦ by
        rw [neg_zero, fourier_zero, smul_eq_mul, one_mul, fourier_coe_apply, Complex.ofReal_one,
          div_one]] at hfc
  rw [hfc, Pi.single_apply]; by_cases hk : k = 0 <;> simp [hk, eq_comm]

/-- Parseval's identity: `∫ x in 0..1, ‖periodicSchrodingerSum a S x t‖² = ∑ n ∈ S, ‖a n‖²`. -/
theorem integral_norm_sq_periodicSchrodingerSum (a : ℤ → ℂ) (S : Finset ℤ) (t : ℝ) :
    ∫ x in (0 : ℝ)..1, ‖periodicSchrodingerSum a S x t‖ ^ 2 = ∑ n ∈ S, ‖a n‖ ^ 2 := by
  classical
  let c : ℤ → ℂ := fun n ↦ a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t : ℂ))
  have hc_norm (n : ℤ) : ‖c n‖ = ‖a n‖ := by
    dsimp [c]; rw [norm_mul, norm_schrodingerPhase, mul_one]
  have hsum (x : ℝ) : periodicSchrodingerSum a S x t =
      ∑ n ∈ S, c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
    simp only [periodicSchrodingerSum_def, c]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    conv_rhs => rw [mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have hexpand (x : ℝ) : ((‖periodicSchrodingerSum a S x t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ S, ∑ m ∈ S, c n * starRingEnd ℂ (c m) *
        Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (x : ℂ)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', hsum x, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj,
      show starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ)) by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]; ring,
      mul_mul_mul_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]; simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦
    (by fun_prop : Continuous _).intervalIntegrable 0 1, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦
    (by fun_prop : Continuous _).intervalIntegrable 0 1]
  have hinner (m : ℤ) :
      ∫ x in (0 : ℝ)..1, c n * starRingEnd ℂ (c m) *
          Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (x : ℂ)) =
        if m = n then c n * starRingEnd ℂ (c n) else 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_two_pi_I_int]
    by_cases hmn : m = n
    · subst hmn; simp
    · simp [hmn, sub_ne_zero.2 (Ne.symm hmn)]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' S n, ite_eq_left hn, Complex.mul_conj', ← Complex.ofReal_pow, hc_norm n]

/-- Frequency-localized periodic linear Schrödinger evolution on `UnitAddCircle × ℝ`. -/
def periodicSchrodingerCircle (a : ℤ → ℂ) (S : Finset ℤ) (x : UnitAddCircle) (t : ℝ) : ℂ :=
  ∑ n ∈ S, a n * fourier n x * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t : ℂ))

theorem periodicSchrodingerCircle_def (a : ℤ → ℂ) (S : Finset ℤ) (x : UnitAddCircle) (t : ℝ) :
    periodicSchrodingerCircle a S x t =
      ∑ n ∈ S, a n * fourier n x *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t : ℂ)) := (rfl)

@[simp, grind =] theorem periodicSchrodingerCircle_coe (a : ℤ → ℂ) (S : Finset ℤ) (x t : ℝ) :
    periodicSchrodingerCircle a S (x : UnitAddCircle) t = periodicSchrodingerSum a S x t := by
  simp only [periodicSchrodingerCircle_def, periodicSchrodingerSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [fourier_coe_apply, Complex.ofReal_one, div_one, mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- Joint continuity of `(x, t) ↦ periodicSchrodingerCircle a S x t` on `UnitAddCircle × ℝ`. -/
theorem continuous_periodicSchrodingerCircle (a : ℤ → ℂ) (S : Finset ℤ) :
    Continuous (fun p : UnitAddCircle × ℝ ↦ periodicSchrodingerCircle a S p.1 p.2) := by
  simp only [periodicSchrodingerCircle_def]; fun_prop

/-- Bridge between `periodicSchrodingerOp` (via `TauCeti.CircleSobolev.toContinuousMap` for
`s > 1 / 2`) and `periodicSchrodingerCircle` on trigonometric polynomials. -/
theorem toContinuousMap_periodicSchrodingerOp_sum {s : ℝ} (hs : 1 / 2 < s) (a : ℤ → ℂ)
    (S : Finset ℤ) (x : UnitAddCircle) (t : ℝ) :
    TauCeti.CircleSobolev.toContinuousMap (1 : ℝ) hs
        (periodicSchrodingerOp s t (∑ n ∈ S, TauCeti.CircleSobolev.single n (a n))) x =
      periodicSchrodingerCircle a S x t := by
  rw [map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
  simp only [periodicSchrodingerOp_single, TauCeti.CircleSobolev.toContinuousMap_single,
    smul_eq_mul, mul_apply, ContinuousMap.const_apply, periodicSchrodingerCircle_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Part 3: Periodic Linear Schrödinger Maximal Functions -/

/-- Explicit `sSup` maximal function of `periodicSchrodingerSum a S x t` over a time set `I ⊆ ℝ`. -/
def periodicSchrodingerMaxOn (a : ℤ → ℂ) (S : Finset ℤ) (I : Set ℝ) (x : ℝ) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖periodicSchrodingerSum a S x t‖) '' I)

/-- Unit-time maximal function `sup_{0 < t < 1} ‖periodicSchrodingerSum a S x t‖`. -/
def periodicSchrodingerMax (a : ℤ → ℂ) (S : Finset ℤ) (x : ℝ) : ℝ :=
  periodicSchrodingerMaxOn a S (Set.Ioo 0 1) x

/-- Explicit `sSup` maximal function of `periodicSchrodingerCircle` over `I ⊆ ℝ`. -/
def periodicSchrodingerMaxCircle (a : ℤ → ℂ) (S : Finset ℤ) (I : Set ℝ) (x : UnitAddCircle) : ℝ :=
  sSup ((fun t : ℝ ↦ ‖periodicSchrodingerCircle a S x t‖) '' I)

section Maximal

variable (a : ℤ → ℂ) (S : Finset ℤ)

theorem periodicSchrodingerMaxOn_def (I : Set ℝ) (x : ℝ) :
    periodicSchrodingerMaxOn a S I x =
      sSup ((fun t : ℝ ↦ ‖periodicSchrodingerSum a S x t‖) '' I) := (rfl)

theorem periodicSchrodingerMax_def (x : ℝ) :
    periodicSchrodingerMax a S x = periodicSchrodingerMaxOn a S (Set.Ioo 0 1) x := (rfl)

theorem periodicSchrodingerMaxCircle_def (I : Set ℝ) (x : UnitAddCircle) :
    periodicSchrodingerMaxCircle a S I x =
      sSup ((fun t : ℝ ↦ ‖periodicSchrodingerCircle a S x t‖) '' I) := (rfl)

@[simp, grind =] theorem periodicSchrodingerMaxCircle_coe (I : Set ℝ) (x : ℝ) :
    periodicSchrodingerMaxCircle a S I (x : UnitAddCircle) =
      periodicSchrodingerMaxOn a S I x := by
  simp [periodicSchrodingerMaxCircle_def, periodicSchrodingerMaxOn_def]

/-- For every time set `I`, `‖periodicSchrodingerSum a S x t‖` (`t ∈ I`) is bounded above. -/
theorem bddAbove_image_norm_periodicSchrodingerSum (I : Set ℝ) (x : ℝ) :
    BddAbove ((fun t : ℝ ↦ ‖periodicSchrodingerSum a S x t‖) '' I) :=
  ⟨∑ n ∈ S, ‖a n‖, by rintro _ ⟨t, _, rfl⟩; exact norm_periodicSchrodingerSum_le a S x t⟩

/-- `periodicSchrodingerMaxOn` is always nonnegative (including on `I = ∅`). -/
theorem periodicSchrodingerMaxOn_nonneg (I : Set ℝ) (x : ℝ) :
    0 ≤ periodicSchrodingerMaxOn a S I x := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · simp [periodicSchrodingerMaxOn_def]
  · exact (norm_nonneg _).trans
      (le_csSup (bddAbove_image_norm_periodicSchrodingerSum a S I x) ⟨t, ht, rfl⟩)

/-- Uniform upper bound `periodicSchrodingerMaxOn a S I x ≤ ∑ n ∈ S, ‖a n‖`. -/
theorem periodicSchrodingerMaxOn_le_sum_norm (I : Set ℝ) (x : ℝ) :
    periodicSchrodingerMaxOn a S I x ≤ ∑ n ∈ S, ‖a n‖ := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp [periodicSchrodingerMaxOn_def, Finset.sum_nonneg]
  · refine csSup_le (hI.image _) ?_
    rintro _ ⟨t, _, rfl⟩; exact norm_periodicSchrodingerSum_le a S x t

/-- Cauchy–Schwarz bound `periodicSchrodingerMaxOn a S I x ≤ √|S| * (∑ n ∈ S, ‖a n‖²) ^ (1/2)`. -/
theorem periodicSchrodingerMaxOn_le_sqrt_card_mul_l2 (I : Set ℝ) (x : ℝ) :
    periodicSchrodingerMaxOn a S I x ≤
      (S.card : ℝ) ^ ((1 : ℝ) / 2) * (∑ n ∈ S, ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  refine (periodicSchrodingerMaxOn_le_sum_norm a S I x).trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖a n‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow] at hsqrt

/-- Pointwise dominance: `‖periodicSchrodingerSum a S x t‖ ≤ periodicSchrodingerMaxOn a S I x`. -/
theorem norm_periodicSchrodingerSum_le_maxOn {I : Set ℝ} (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    ‖periodicSchrodingerSum a S x t‖ ≤ periodicSchrodingerMaxOn a S I x :=
  le_csSup (bddAbove_image_norm_periodicSchrodingerSum a S I x) ⟨t, ht, rfl⟩

/-- Monotonicity of `periodicSchrodingerMaxOn` with respect to inclusion of time sets. -/
theorem periodicSchrodingerMaxOn_le_of_subset {I J : Set ℝ} (hIJ : I ⊆ J) (x : ℝ) :
    periodicSchrodingerMaxOn a S I x ≤ periodicSchrodingerMaxOn a S J x := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simpa [periodicSchrodingerMaxOn_def] using periodicSchrodingerMaxOn_nonneg a S J x
  · exact csSup_le_csSup (bddAbove_image_norm_periodicSchrodingerSum a S J x) (hI.image _)
      (Set.image_mono hIJ)

/-- By continuity in time, the supremum over `(a', b')` (`a' < b'`) equals that over `[a', b']`. -/
theorem periodicSchrodingerMaxOn_Ioo_eq_Icc {a' b' : ℝ} (hab : a' < b') (x : ℝ) :
    periodicSchrodingerMaxOn a S (Set.Ioo a' b') x =
      periodicSchrodingerMaxOn a S (Set.Icc a' b') x := by
  refine le_antisymm (periodicSchrodingerMaxOn_le_of_subset a S Set.Ioo_subset_Icc_self x) ?_
  have hsub : Set.Icc a' b' ⊆ {t : ℝ | ‖periodicSchrodingerSum a S x t‖ ≤
      periodicSchrodingerMaxOn a S (Set.Ioo a' b') x} := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal (fun t ht ↦ norm_periodicSchrodingerSum_le_maxOn a S x ht)
      (isClosed_le ((continuous_periodicSchrodingerSum a S).comp (.prodMk_right x)).norm
        continuous_const)
  rw [periodicSchrodingerMaxOn_def]
  exact csSup_le ((Set.nonempty_Icc.2 hab.le).image _) (by rintro _ ⟨t, ht, rfl⟩; exact hsub ht)

/-- The unit-time maximal function equals the supremum over `[0, 1]`. -/
theorem periodicSchrodingerMax_eq_Icc (x : ℝ) :
    periodicSchrodingerMax a S x = periodicSchrodingerMaxOn a S (Set.Icc 0 1) x :=
  periodicSchrodingerMaxOn_Ioo_eq_Icc a S zero_lt_one x

/-- By `1`-periodicity in time, `periodicSchrodingerMax` equals the supremum over `ℝ`. -/
theorem periodicSchrodingerMax_eq_univ (x : ℝ) :
    periodicSchrodingerMax a S x = periodicSchrodingerMaxOn a S Set.univ x := by
  refine le_antisymm (periodicSchrodingerMaxOn_le_of_subset a S (Set.subset_univ _) x) ?_
  rw [periodicSchrodingerMax_eq_Icc, periodicSchrodingerMaxOn_def]
  refine csSup_le (Set.univ_nonempty.image _) ?_
  rintro _ ⟨t, _, rfl⟩; dsimp only
  rw [show t = Int.fract t + (⌊t⌋ : ℤ) by linarith [Int.fract_add_floor t],
    periodicSchrodingerSum_add_int_right]
  exact norm_periodicSchrodingerSum_le_maxOn a S x ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

/-- Pointwise dominance of `periodicSchrodingerSum` at every real time `t`. -/
theorem norm_periodicSchrodingerSum_le_max (x t : ℝ) :
    ‖periodicSchrodingerSum a S x t‖ ≤ periodicSchrodingerMax a S x := by
  rw [periodicSchrodingerMax_eq_univ]
  exact norm_periodicSchrodingerSum_le_maxOn a S x (Set.mem_univ t)

/-- Continuity of `x ↦ periodicSchrodingerMaxOn a S (Set.Icc a' b') x` for all `a', b' : ℝ`. -/
theorem continuous_periodicSchrodingerMaxOn_Icc (a' b' : ℝ) :
    Continuous (periodicSchrodingerMaxOn a S (Set.Icc a' b')) :=
  isCompact_Icc.continuous_sSup (f := fun x t ↦ ‖periodicSchrodingerSum a S x t‖)
    (continuous_periodicSchrodingerSum a S).norm

/-- Continuity of `x ↦ periodicSchrodingerMaxOn a S (Set.Ioo a' b') x` for all `a', b' : ℝ`. -/
theorem continuous_periodicSchrodingerMaxOn_Ioo (a' b' : ℝ) :
    Continuous (periodicSchrodingerMaxOn a S (Set.Ioo a' b')) := by
  rcases lt_or_ge a' b' with hab | hab
  · rw [show periodicSchrodingerMaxOn a S (Set.Ioo a' b') =
        periodicSchrodingerMaxOn a S (Set.Icc a' b') from
      funext fun x ↦ periodicSchrodingerMaxOn_Ioo_eq_Icc a S hab x]
    exact continuous_periodicSchrodingerMaxOn_Icc a S a' b'
  · rw [show periodicSchrodingerMaxOn a S (Set.Ioo a' b') = fun _ ↦ 0 from
      funext fun x ↦ by simp [periodicSchrodingerMaxOn_def, Set.Ioo_eq_empty_of_le hab]]
    exact continuous_const

/-- Continuity of the unit-time maximal function `x ↦ periodicSchrodingerMax a S x`. -/
theorem continuous_periodicSchrodingerMax : Continuous (periodicSchrodingerMax a S) :=
  continuous_periodicSchrodingerMaxOn_Ioo a S 0 1

/-- Continuity of `x ↦ periodicSchrodingerMaxCircle a S (Set.Icc a' b') x` on `UnitAddCircle`. -/
theorem continuous_periodicSchrodingerMaxCircle_Icc (a' b' : ℝ) :
    Continuous (periodicSchrodingerMaxCircle a S (Set.Icc a' b')) :=
  isCompact_Icc.continuous_sSup (f := fun x t ↦ ‖periodicSchrodingerCircle a S x t‖)
    (continuous_periodicSchrodingerCircle a S).norm

/-- Spatial `1`-periodicity of `periodicSchrodingerMaxOn`. -/
theorem periodicSchrodingerMaxOn_periodic_left (I : Set ℝ) :
    Function.Periodic (periodicSchrodingerMaxOn a S I) 1 := fun x ↦
  congrArg sSup <| Set.image_congr fun t _ ↦ by
    simpa using congrArg norm (periodicSchrodingerSum_add_int_left a S x 1 t)

/-- Time-translation covariance of `periodicSchrodingerMaxOn`. -/
theorem periodicSchrodingerMaxOn_time_shift (I : Set ℝ) (x t₀ : ℝ) :
    periodicSchrodingerMaxOn a S ((· + t₀) '' I) x =
      periodicSchrodingerMaxOn
        (fun n ↦ a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t₀ : ℂ))) S I x := by
  simp only [periodicSchrodingerMaxOn_def, Set.image_image]
  exact congrArg sSup <| Set.image_congr fun _ _ ↦ by rw [periodicSchrodingerSum_time_shift]

end Maximal

/-- Exact evaluation of `periodicSchrodingerMax` on a singleton frequency set `{n}`. -/
@[simp] theorem periodicSchrodingerMax_singleton (a : ℤ → ℂ) (n : ℤ) (x : ℝ) :
    periodicSchrodingerMax a {n} x = ‖a n‖ := by
  have h : (fun t : ℝ ↦ ‖periodicSchrodingerSum a {n} x t‖) = fun _ ↦ ‖a n‖ :=
    funext fun _ ↦ by rw [periodicSchrodingerSum_singleton, norm_mul, norm_exp_phase, mul_one]
  rw [periodicSchrodingerMax_def, periodicSchrodingerMaxOn_def, h,
    Set.Nonempty.image_const ⟨1 / 2, by norm_num⟩, csSup_singleton]

private lemma periodicSchrodingerMaxOn_subadd {a b c : ℤ → ℂ} {S S₁ S₂ : Finset ℤ} {I : Set ℝ}
    {x : ℝ} (hsum : ∀ t ∈ I, periodicSchrodingerSum a S x t =
      periodicSchrodingerSum b S₁ x t + periodicSchrodingerSum c S₂ x t) :
    periodicSchrodingerMaxOn a S I x ≤
      periodicSchrodingerMaxOn b S₁ I x + periodicSchrodingerMaxOn c S₂ I x := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp [periodicSchrodingerMaxOn_def]
  · refine csSup_le (hI.image _) ?_
    rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hsum t ht]
    exact (norm_add_le _ _).trans (add_le_add (norm_periodicSchrodingerSum_le_maxOn b S₁ x ht)
      (norm_periodicSchrodingerSum_le_maxOn c S₂ x ht))

/-- Subadditivity of `periodicSchrodingerMaxOn` in the Fourier coefficient sequence. -/
theorem periodicSchrodingerMaxOn_add_le (a b : ℤ → ℂ) (S : Finset ℤ) (I : Set ℝ) (x : ℝ) :
    periodicSchrodingerMaxOn (a + b) S I x ≤
      periodicSchrodingerMaxOn a S I x + periodicSchrodingerMaxOn b S I x :=
  periodicSchrodingerMaxOn_subadd fun t _ ↦ periodicSchrodingerSum_add_left a b S x t

/-- Subadditivity of `periodicSchrodingerMaxOn` over disjoint frequency sets. -/
theorem periodicSchrodingerMaxOn_union_le (a : ℤ → ℂ) {S₁ S₂ : Finset ℤ} (h : Disjoint S₁ S₂)
    (I : Set ℝ) (x : ℝ) :
    periodicSchrodingerMaxOn a (S₁ ∪ S₂) I x ≤
      periodicSchrodingerMaxOn a S₁ I x + periodicSchrodingerMaxOn a S₂ I x :=
  periodicSchrodingerMaxOn_subadd fun t _ ↦ periodicSchrodingerSum_union a h x t

/-- Bridge between normalized Haar integration on `UnitAddCircle` and integration on `[0, 1]`. -/
theorem integral_haarAddCircle_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : UnitAddCircle → E) :
    ∫ x : UnitAddCircle, f x ∂AddCircle.haarAddCircle =
      ∫ x in (0 : ℝ)..1, f (x : UnitAddCircle) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage 0 f, zero_add]

/-! ### Part 4: Canonical Open Periodic Schrödinger Maximal Conjecture and Witnesses -/

/-- The open periodic linear Schrödinger maximal conjecture at exponent `p`: for every `ε > 0`,
there exists `C > 0` such that for all `N ≥ 1` and all `a : ℤ → ℂ`,
`‖sup_{0 < t < 1} |∑_{n=1}^N a_n e^{2πi (n x + n² t)}|‖_{L^p([0, 1])} ≤
  C N^{1/4 + ε} (∑_{n=1}^N |a_n|²)^{1/2}`. -/
def SchrodingerMaximalConjectureAt (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (a : ℤ → ℂ), 1 ≤ N →
    (∫ x in (0 : ℝ)..1,
      (periodicSchrodingerMax a (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p) ^ (1 / p) ≤
      C * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) *
        (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2)

/-- Open periodic linear Schrödinger maximal conjecture: `SchrodingerMaximalConjectureAt p` holds
for every `1 ≤ p ≤ 4`. -/
def SchrodingerMaximalConjecture : Prop :=
  ∀ p : ℝ, 1 ≤ p → p ≤ 4 → SchrodingerMaximalConjectureAt p

theorem schrodingerMaximalConjectureAt_def (p : ℝ) :
    SchrodingerMaximalConjectureAt p =
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (a : ℤ → ℂ), 1 ≤ N →
        (∫ x in (0 : ℝ)..1,
          (periodicSchrodingerMax a (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p) ^ (1 / p) ≤
          C * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) *
            (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2)) := (rfl)

@[simp, grind =] theorem schrodingerMaximalConjectureAt_iff (p : ℝ) :
    SchrodingerMaximalConjectureAt p ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (a : ℤ → ℂ), 1 ≤ N →
        (∫ x in (0 : ℝ)..1,
          (periodicSchrodingerMax a (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p) ^ (1 / p) ≤
          C * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) *
            (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := Iff.rfl

theorem schrodingerMaximalConjecture_def :
    SchrodingerMaximalConjecture =
      (∀ p : ℝ, 1 ≤ p → p ≤ 4 → SchrodingerMaximalConjectureAt p) := (rfl)

@[simp, grind =] theorem schrodingerMaximalConjecture_iff :
    SchrodingerMaximalConjecture ↔
      ∀ p : ℝ, 1 ≤ p → p ≤ 4 → SchrodingerMaximalConjectureAt p := Iff.rfl

private lemma intervalIntegral_max_rpow_le_of_le {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (h : p₁ ≤ p₂)
    (a : ℤ → ℂ) (S : Finset ℤ) :
    (∫ x in (0 : ℝ)..1, (periodicSchrodingerMax a S x) ^ p₁) ^ (1 / p₁) ≤
      (∫ x in (0 : ℝ)..1, (periodicSchrodingerMax a S x) ^ p₂) ^ (1 / p₂) := by
  let g : UnitAddCircle → ℝ := periodicSchrodingerMaxCircle a S (Set.Icc 0 1)
  have hg_memLp (p : ℝ) : MemLp g (ENNReal.ofReal p) AddCircle.haarAddCircle :=
    ((continuous_periodicSchrodingerMaxCircle_Icc a S 0 1).memLp_top_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) AddCircle.haarAddCircle).mono_exponent le_top
  have hle : eLpNorm g (ENNReal.ofReal p₁) AddCircle.haarAddCircle ≤
      eLpNorm g (ENNReal.ofReal p₂) AddCircle.haarAddCircle :=
    MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal h)
  have hconv (p : ℝ) (hp : 0 < p) : eLpNorm g (ENNReal.ofReal p) AddCircle.haarAddCircle =
      ENNReal.ofReal ((∫ x in (0 : ℝ)..1, (periodicSchrodingerMax a S x) ^ p) ^ (1 / p)) := by
    rw [(hg_memLp p).eLpNorm_eq_integral_rpow_norm (by simp [hp]) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le, one_div]; congr 2
    rw [show (fun x : UnitAddCircle ↦ ‖g x‖ ^ p) = fun x : UnitAddCircle ↦ (g x) ^ p from
      funext fun x ↦ by
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact congrArg (· ^ p) (Real.norm_of_nonneg (by
          dsimp [g]; rw [periodicSchrodingerMaxCircle_coe]
          exact periodicSchrodingerMaxOn_nonneg a S _ y)),
      integral_haarAddCircle_eq_intervalIntegral]
    simp_rw [g, periodicSchrodingerMaxCircle_coe, periodicSchrodingerMax_eq_Icc]
  rw [hconv p₁ hp₁, hconv p₂ (hp₁.trans_le h)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (intervalIntegral.integral_nonneg
    zero_le_one fun x _ ↦
      Real.rpow_nonneg (periodicSchrodingerMaxOn_nonneg a S (Set.Ioo 0 1) x) p₂) _)).1 hle

/-- Exponent monotonicity: for `0 < p₁ ≤ p₂`, `SchrodingerMaximalConjectureAt p₂` implies
`SchrodingerMaximalConjectureAt p₁`. -/
theorem schrodingerMaximalConjectureAt_of_le {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (h : p₁ ≤ p₂)
    (h₂ : SchrodingerMaximalConjectureAt p₂) : SchrodingerMaximalConjectureAt p₁ := fun ε hε ↦ by
  obtain ⟨C, hC, hbound⟩ := h₂ ε hε
  exact ⟨C, hC, fun N a hN ↦
    (intervalIntegral_max_rpow_le_of_le hp₁ h a (Finset.Icc (1 : ℤ) (N : ℤ))).trans
      (hbound N a hN)⟩

/-- Endpoint reduction: `SchrodingerMaximalConjecture` holds iff it holds at `p = 4`. -/
theorem schrodingerMaximalConjecture_iff_four :
    SchrodingerMaximalConjecture ↔ SchrodingerMaximalConjectureAt 4 :=
  ⟨fun h ↦ h 4 (by norm_num) le_rfl,
    fun h4 p hp₁ hp₄ ↦ schrodingerMaximalConjectureAt_of_le (by linarith) hp₄ h4⟩

private lemma intervalIntegral_rpow_le_of_add_three {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    {f f₀ f₁ f₂ : ℝ → ℝ} (hf : Continuous f) (h0 : Continuous f₀) (h1 : Continuous f₁)
    (h2 : Continuous f₂) (hnn : ∀ x, 0 ≤ f x) (hnn0 : ∀ x, 0 ≤ f₀ x) (hnn1 : ∀ x, 0 ≤ f₁ x)
    (hnn2 : ∀ x, 0 ≤ f₂ x) (hpt : ∀ x, f x ≤ f₀ x + f₁ x + f₂ x)
    (hI0 : ∫ x in (0 : ℝ)..1, (f₀ x) ^ p ≤ M ^ p) (hI1 : ∫ x in (0 : ℝ)..1, (f₁ x) ^ p ≤ M ^ p)
    (hI2 : ∫ x in (0 : ℝ)..1, (f₂ x) ^ p ≤ M ^ p) :
    (∫ x in (0 : ℝ)..1, (f x) ^ p) ^ (1 / p) ≤ (3 : ℝ) ^ (1 + 1 / p) * M := by
  have hc (g : ℝ → ℝ) (hg : Continuous g) : Continuous (fun x ↦ (g x) ^ p) :=
    hg.rpow_const fun _ ↦ Or.inr hp.le
  have htri (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
      (u + v + w) ^ p ≤ 3 ^ p * (u ^ p + v ^ p + w ^ p) := by
    let m := max u (max v w)
    have hle : (u + v + w) ^ p ≤ 3 ^ p * m ^ p := by
      rw [← Real.mul_rpow (by norm_num) (hu.trans (le_max_left _ _))]
      exact Real.rpow_le_rpow (by linarith) (by
        have := le_max_left u (max v w); have := (le_max_left v w).trans (le_max_right u (max v w))
        have := (le_max_right v w).trans (le_max_right u (max v w)); linarith) hp.le
    have hmp : m ^ p ≤ u ^ p + v ^ p + w ^ p := by
      have := Real.rpow_nonneg hu p; have := Real.rpow_nonneg hv p; have := Real.rpow_nonneg hw p
      dsimp [m]; rcases max_choice u (max v w) with h | h
      · rw [h]; linarith
      · rw [h]; rcases max_choice v w with h' | h' <;> (rw [h']; linarith)
    exact hle.trans (mul_le_mul_of_nonneg_left hmp (Real.rpow_nonneg (by norm_num) p))
  have hint_le : ∫ x in (0 : ℝ)..1, (f x) ^ p ≤
      ∫ x in (0 : ℝ)..1, 3 ^ p * ((f₀ x) ^ p + (f₁ x) ^ p + (f₂ x) ^ p) :=
    intervalIntegral.integral_mono_on zero_le_one ((hc f hf).intervalIntegrable 0 1)
      ((continuous_const.mul (((hc f₀ h0).add (hc f₁ h1)).add (hc f₂ h2))).intervalIntegrable 0 1)
      fun x _ ↦ (Real.rpow_le_rpow (hnn x) (hpt x) hp.le).trans
        (htri _ _ _ (hnn0 x) (hnn1 x) (hnn2 x))
  have h12 : IntervalIntegrable (fun x ↦ (f₀ x) ^ p + (f₁ x) ^ p) volume 0 1 :=
    ((hc f₀ h0).add (hc f₁ h1)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add h12 ((hc f₂ h2).intervalIntegrable 0 1),
    intervalIntegral.integral_add ((hc f₀ h0).intervalIntegrable 0 1)
      ((hc f₁ h1).intervalIntegrable 0 1)] at hint_le
  have hsum_le : ((∫ x in (0 : ℝ)..1, (f₀ x) ^ p) + ∫ x in (0 : ℝ)..1, (f₁ x) ^ p) +
      ∫ x in (0 : ℝ)..1, (f₂ x) ^ p ≤ 3 * M ^ p := by linarith
  have hbound : ∫ x in (0 : ℝ)..1, (f x) ^ p ≤ ((3 : ℝ) ^ (1 + 1 / p) * M) ^ p := by
    refine (hint_le.trans (mul_le_mul_of_nonneg_left hsum_le
      (Real.rpow_nonneg (by norm_num) p))).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hM,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), add_mul, one_mul, one_div_mul_cancel hp.ne',
      Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]; ring
  have hfinal := Real.rpow_le_rpow
    (intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ Real.rpow_nonneg (hnn x) p) hbound
    (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hM),
    mul_one_div_cancel hp.ne', Real.rpow_one] at hfinal

private lemma integral_max_Icc_neg_eq (a : ℤ → ℂ) (N : ℕ) (p : ℝ) :
    ∫ x in (0 : ℝ)..1, (periodicSchrodingerMax a (Finset.Icc (-(N : ℤ)) (-1)) x) ^ p =
      ∫ x in (0 : ℝ)..1,
        (periodicSchrodingerMax (fun n ↦ a (-n)) (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p := by
  have hsum (x t : ℝ) : periodicSchrodingerSum a (Finset.Icc (-(N : ℤ)) (-1)) x t =
      periodicSchrodingerSum (fun n ↦ a (-n)) (Finset.Icc (1 : ℤ) (N : ℤ)) (-x) t := by
    simp only [periodicSchrodingerSum_def]
    exact Finset.sum_bij (fun n _ ↦ -n) (fun _ hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
      (fun _ _ _ _ h ↦ by omega) (fun m hm ↦ ⟨-m, by rw [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩)
      (fun _ _ ↦ by rw [neg_neg]; congr 2; push_cast; ring)
  have hmax (x : ℝ) : periodicSchrodingerMax a (Finset.Icc (-(N : ℤ)) (-1)) x =
      periodicSchrodingerMax (fun n ↦ a (-n)) (Finset.Icc (1 : ℤ) (N : ℤ)) (-x) := by
    simp only [periodicSchrodingerMax_def, periodicSchrodingerMaxOn_def]
    congr 1; exact Set.image_congr fun t _ ↦ by rw [hsum]
  simp_rw [hmax]
  rw [intervalIntegral.integral_comp_neg
    (fun x ↦ (periodicSchrodingerMax (fun n ↦ a (-n)) (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p),
    neg_zero]
  have hper : Function.Periodic
      (fun x ↦ (periodicSchrodingerMax (fun n ↦ a (-n)) (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p) 1 :=
    fun x ↦ by
      dsimp only; simp_rw [periodicSchrodingerMax_def]
      rw [periodicSchrodingerMaxOn_periodic_left _ _ (Set.Ioo 0 1) x]
  have hshift := hper.intervalIntegral_add_eq (-1) 0; rwa [neg_add_cancel, zero_add] at hshift

private lemma integral_max_Icc_pos_le {p C ε : ℝ} (hp : 0 < p) {N : ℕ} {a : ℤ → ℂ} {L2 : ℝ}
    (hbound : (∫ x in (0 : ℝ)..1,
      (periodicSchrodingerMax a (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p) ^ (1 / p) ≤
      C * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) *
        (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2))
    (hsub : (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ L2) :
    ∫ x in (0 : ℝ)..1, (periodicSchrodingerMax a (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p ≤
      (max 1 C * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) * L2) ^ p := by
  have h1 : (∫ x in (0 : ℝ)..1, (periodicSchrodingerMax a (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p) ^
      (1 / p) ≤ max 1 C * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) * L2 :=
    hbound.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
      hsub (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
      (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.rpow_nonneg (Nat.cast_nonneg N) _)))
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1,
      (periodicSchrodingerMax a (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
      Real.rpow_nonneg (periodicSchrodingerMaxOn_nonneg a _ (Set.Ioo 0 1) x) p
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h1 hp.le
  rwa [← Real.rpow_mul hnn, one_div_mul_cancel hp.ne', Real.rpow_one] at hpow

/-- Equivalence between `SchrodingerMaximalConjectureAt p` (`p > 0`) on one-sided
frequency intervals `Finset.Icc 1 N` and on symmetric frequency intervals `Finset.Icc (-N) N`. -/
theorem schrodingerMaximalConjectureAt_iff_symm {p : ℝ} (hp : 0 < p) :
    SchrodingerMaximalConjectureAt p ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (a : ℤ → ℂ), 1 ≤ N →
        (∫ x in (0 : ℝ)..1,
          (periodicSchrodingerMax a (Finset.Icc (-(N : ℤ)) (N : ℤ)) x) ^ p) ^ (1 / p) ≤
          C * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) *
            (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  classical
  constructor
  · intro h ε hε
    obtain ⟨C, _, hbound⟩ := h ε hε
    refine ⟨(3 : ℝ) ^ (1 + 1 / p) * max 1 C,
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
      fun N a hN ↦ ?_⟩
    have hdisj1 : Disjoint ({0} : Finset ℤ)
        (Finset.Icc (1 : ℤ) (N : ℤ) ∪ Finset.Icc (-(N : ℤ)) (-1)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
    have hdisj2 : Disjoint (Finset.Icc (1 : ℤ) (N : ℤ)) (Finset.Icc (-(N : ℤ)) (-1)) :=
      Finset.disjoint_left.2 fun _ h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
    have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        {0} ∪ (Finset.Icc (1 : ℤ) (N : ℤ) ∪ Finset.Icc (-(N : ℤ)) (-1)) := by
      ext m; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
    let L2 : ℝ := (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2)
    let M : ℝ := max 1 C * (N : ℝ) ^ ((1 : ℝ) / 4 + ε) * L2
    have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _))
      (Real.rpow_nonneg (Nat.cast_nonneg N) _))
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
    have hI0 : ∫ x in (0 : ℝ)..1, (periodicSchrodingerMax a {0} x) ^ p ≤ M ^ p := by
      simp_rw [periodicSchrodingerMax_singleton]
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
      have ha0 : ‖a 0‖ ≤ L2 := by
        have h' := Real.rpow_le_rpow (sq_nonneg _) (Finset.single_le_sum (f := fun n ↦ ‖a n‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (show (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) by
            rw [Finset.mem_Icc]; omega)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
          mul_one_div_cancel two_ne_zero, Real.rpow_one] at h'
      have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4 + ε) :=
        Real.one_le_rpow (by exact_mod_cast hN) (by linarith)
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
      calc ‖a 0‖ = 1 * 1 * ‖a 0‖ := by ring
        _ ≤ M := mul_le_mul (mul_le_mul (le_max_left _ _) hNpow zero_le_one
            (zero_le_one.trans (le_max_left _ _))) ha0 (norm_nonneg _)
            (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (zero_le_one.trans hNpow))
    have hIpos : ∫ x in (0 : ℝ)..1,
        (periodicSchrodingerMax a (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p ≤ M ^ p :=
      integral_max_Icc_pos_le hp (hbound N a hN)
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hm ↦ by
            rw [Finset.mem_Icc] at hm ⊢; omega) fun _ _ _ ↦ sq_nonneg _) (by norm_num))
    have hIneg : ∫ x in (0 : ℝ)..1,
        (periodicSchrodingerMax a (Finset.Icc (-(N : ℤ)) (-1)) x) ^ p ≤ M ^ p := by
      rw [integral_max_Icc_neg_eq]
      have hneg_sum : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a (-n)‖ ^ 2 =
          ∑ m ∈ Finset.Icc (-(N : ℤ)) (-1), ‖a m‖ ^ 2 :=
        Finset.sum_bij (fun n _ ↦ -n) (fun _ hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
          (fun _ _ _ _ h ↦ by omega)
          (fun m hm ↦ ⟨-m, by rw [Finset.mem_Icc] at hm ⊢; omega, neg_neg m⟩) (fun _ _ ↦ rfl)
      exact integral_max_Icc_pos_le hp (hbound N (fun n ↦ a (-n)) hN)
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (hneg_sum.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) fun _ _ _ ↦ sq_nonneg _))
          (by norm_num))
    have hpt (x : ℝ) : periodicSchrodingerMax a (Finset.Icc (-(N : ℤ)) (N : ℤ)) x ≤
        periodicSchrodingerMax a {0} x + periodicSchrodingerMax a (Finset.Icc (1 : ℤ) (N : ℤ)) x +
          periodicSchrodingerMax a (Finset.Icc (-(N : ℤ)) (-1)) x := by
      simp_rw [periodicSchrodingerMax_def]; rw [hsplit]
      exact (periodicSchrodingerMaxOn_union_le a hdisj1 _ x).trans (by
        linarith [periodicSchrodingerMaxOn_union_le a hdisj2 (Set.Ioo 0 1) x])
    refine (intervalIntegral_rpow_le_of_add_three hp hM_nn
      (continuous_periodicSchrodingerMax a _) (continuous_periodicSchrodingerMax a _)
      (continuous_periodicSchrodingerMax a _) (continuous_periodicSchrodingerMax a _)
      (fun x ↦ periodicSchrodingerMaxOn_nonneg a _ _ x)
      (fun x ↦ periodicSchrodingerMaxOn_nonneg a _ _ x)
      (fun x ↦ periodicSchrodingerMaxOn_nonneg a _ _ x)
      (fun x ↦ periodicSchrodingerMaxOn_nonneg a _ _ x) hpt hI0 hIpos hIneg).trans_eq ?_
    dsimp only [M, L2]; ring
  · intro h ε hε
    obtain ⟨C, hC, hbound⟩ := h ε hε
    refine ⟨C, hC, fun N a hN ↦ ?_⟩
    let b : ℤ → ℂ := fun n ↦ if 1 ≤ n then a n else 0
    let hsub : Finset.Icc (1 : ℤ) (N : ℤ) ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun _ hm ↦ by
      rw [Finset.mem_Icc] at hm ⊢; omega
    have hsum_c {f g : ℤ → ℂ}
        (heq : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), f n = g n) (hz : ∀ m, ¬ (1 ≤ m) → g m = 0) :
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g n = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), f n :=
      ((Finset.sum_congr rfl heq).trans (Finset.sum_subset hsub fun m hm1 hm2 ↦ by
        rw [Finset.mem_Icc] at hm1 hm2; exact hz m (by omega))).symm
    have hsum_r {f g : ℤ → ℝ}
        (heq : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), f n = g n) (hz : ∀ m, ¬ (1 ≤ m) → g m = 0) :
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g n = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), f n :=
      ((Finset.sum_congr rfl heq).trans (Finset.sum_subset hsub fun m hm1 hm2 ↦ by
        rw [Finset.mem_Icc] at hm1 hm2; exact hz m (by omega))).symm
    have hmax_eq (x : ℝ) : periodicSchrodingerMax b (Finset.Icc (-(N : ℤ)) (N : ℤ)) x =
        periodicSchrodingerMax a (Finset.Icc (1 : ℤ) (N : ℤ)) x := by
      simp only [periodicSchrodingerMax_def, periodicSchrodingerMaxOn_def]; congr 1
      refine Set.image_congr fun t _ ↦ congrArg norm ?_
      exact hsum_c (fun n hn ↦ by simp [b, (Finset.mem_Icc.1 hn).1]) (fun m hm ↦ by simp [b, hm])
    have hl2_eq : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖b n‖ ^ 2 =
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖a n‖ ^ 2 :=
      hsum_r (fun n hn ↦ by simp [b, (Finset.mem_Icc.1 hn).1]) (fun m hm ↦ by simp [b, hm])
    have hb := hbound N b hN; simp_rw [hmax_eq] at hb; rwa [hl2_eq] at hb

/-- Evaluation of `periodicSchrodingerSum` on single-mode Fourier data `Pi.single k c`. -/
theorem periodicSchrodingerSum_single (k : ℤ) (c : ℂ) (S : Finset ℤ) (x t : ℝ) :
    periodicSchrodingerSum (Pi.single k c) S x t =
      if k ∈ S then
        c * Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * (x : ℂ) + (k : ℂ) ^ 2 * (t : ℂ)))
      else 0 := by
  classical
  simp only [periodicSchrodingerSum_def]
  by_cases hk : k ∈ S
  · rw [ite_eq_left hk, Finset.sum_eq_single k (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
      (fun h ↦ absurd hk h)]; simp
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun n hn ↦ by
      simp [Pi.single_eq_of_ne (show n ≠ k from fun h ↦ hk (h ▸ hn))]

/-- Exact evaluation of `periodicSchrodingerMax` on single-mode Fourier data `Pi.single k c`. -/
theorem periodicSchrodingerMax_single (k : ℤ) (c : ℂ) (S : Finset ℤ) (x : ℝ) :
    periodicSchrodingerMax (Pi.single k c) S x = if k ∈ S then ‖c‖ else 0 := by
  by_cases hk : k ∈ S
  · rw [ite_eq_left hk, ← periodicSchrodingerMax_singleton (fun _ ↦ c) k x]
    simp only [periodicSchrodingerMax_def, periodicSchrodingerMaxOn_def]; congr 1
    exact Set.image_congr fun t _ ↦ by
      rw [periodicSchrodingerSum_single, ite_eq_left hk, periodicSchrodingerSum_singleton]
  · rw [ite_eq_right hk, periodicSchrodingerMax_def, periodicSchrodingerMaxOn_def]
    have h0 : (fun t : ℝ ↦ ‖periodicSchrodingerSum (Pi.single k c) S x t‖) = fun _ ↦ 0 :=
      funext fun t ↦ by rw [periodicSchrodingerSum_single, ite_eq_right hk, norm_zero]
    rw [h0, Set.Nonempty.image_const ⟨1 / 2, by norm_num⟩, csSup_singleton]

/-- Unconditional positive witness for `SchrodingerMaximalConjectureAt` on single-mode data
`a = Pi.single k c` (sharp constant `C = 1`, for every `p > 0` and `ε ≥ 0`). -/
theorem schrodingerMaximalConjectureAt_single_mode {p : ℝ} (hp : 0 < p) {ε : ℝ} (hε : 0 ≤ ε)
    {N : ℕ} (hN : 1 ≤ N) (k : ℤ) (c : ℂ) :
    (∫ x in (0 : ℝ)..1,
      (periodicSchrodingerMax (Pi.single k c) (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p) ^ (1 / p) ≤
      (N : ℝ) ^ ((1 : ℝ) / 4 + ε) *
        (∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ‖Pi.single (M := fun _ : ℤ ↦ ℂ) k c n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  classical
  simp_rw [periodicSchrodingerMax_single]
  by_cases hk : k ∈ Finset.Icc (1 : ℤ) (N : ℤ)
  · simp only [hk, ↓reduceIte, intervalIntegral.integral_const, sub_zero, one_smul]
    rw [← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]
    have hsum : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        ‖Pi.single (M := fun _ : ℤ ↦ ℂ) k c n‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro n _ hnk; simp [Pi.single_eq_of_ne hnk]
      · intro h; exact absurd hk h
    rw [hsum, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg c), Nat.cast_ofNat,
      mul_one_div_cancel two_ne_zero, Real.rpow_one]
    simpa using mul_le_mul_of_nonneg_right (Real.one_le_rpow (by exact_mod_cast hN) (by linarith) :
      (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4 + ε)) (norm_nonneg c)
  · simp only [hk, ↓reduceIte, Real.zero_rpow hp.ne', intervalIntegral.integral_zero,
      Real.zero_rpow (one_div_ne_zero hp.ne')]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)

private lemma lower_bound_const_one {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : 1 ≤ N) :
    (1 / 2 : ℝ) * (100 : ℝ) ^ (-(1 / p)) * (N : ℝ) ^ (1 - 1 / p) ≤
      (∫ x in (0 : ℝ)..1,
        (periodicSchrodingerMax (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p) ^ (1 / p) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by rw [Int.card_Icc]; omega
  let δ : ℝ := 1 / (100 * (N : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 := by
    dsimp [δ]; rw [div_le_one (by positivity)]; linarith [(by exact_mod_cast hN : (1 : ℝ) ≤ N)]
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) δ,
      (N : ℝ) / 2 ≤ periodicSchrodingerMax (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ)) x := by
    intro x hx
    refine le_trans ?_ ((Complex.re_le_norm _).trans
      (norm_periodicSchrodingerSum_le_max (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ)) x 0))
    rw [periodicSchrodingerSum_def, Complex.re_sum]
    have hsum_ge : ∑ _ ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 / 2 : ℝ) ≤
        ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ((1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
          ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * ((0 : ℝ) : ℂ)))).re :=
      Finset.sum_le_sum fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        have hn_nn : (0 : ℝ) ≤ n := by exact_mod_cast (le_trans zero_le_one hn.1)
        have hn_le : (n : ℝ) ≤ N := by exact_mod_cast hn.2
        have hx0 : 0 ≤ x := hx.1
        rw [one_mul, show 2 * (Real.pi : ℂ) * Complex.I *
            ((n : ℂ) * (x : ℂ) + (n : ℂ) ^ 2 * ((0 : ℝ) : ℂ)) =
            ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re]
        have hθ_nn : 0 ≤ 2 * Real.pi * (n : ℝ) * x := by positivity
        have hθ_le : 2 * Real.pi * (n : ℝ) * x ≤ 1 := by
          have h1 := mul_le_mul (mul_le_mul (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 2 * 4)
            hn_le hn_nn (by norm_num)) hx.2 hx0 (by positivity)
          have h2 : 2 * 4 * (N : ℝ) * δ = 8 / 100 := by
            dsimp [δ]; field_simp [hN_pos.ne']; norm_num
          linarith
        nlinarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (n : ℝ) * x)]
    simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_ge; linarith
  have hcont : Continuous
      (fun x ↦ (periodicSchrodingerMax (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p) :=
    (continuous_periodicSchrodingerMax _ _).rpow_const fun _ ↦ Or.inr hp.le
  have hint : δ * ((N : ℝ) / 2) ^ p ≤ ∫ x in (0 : ℝ)..1,
      (periodicSchrodingerMax (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ 1)]
    have htail : 0 ≤ ∫ x in δ..1,
        (periodicSchrodingerMax (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p :=
      intervalIntegral.integral_nonneg hδ_le fun x _ ↦
        Real.rpow_nonneg (periodicSchrodingerMaxOn_nonneg _ _ _ x) p
    have hhead : δ * ((N : ℝ) / 2) ^ p ≤ ∫ x in (0 : ℝ)..δ,
        (periodicSchrodingerMax (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ)) x) ^ p := by
      rw [show δ * ((N : ℝ) / 2) ^ p = ∫ _ in (0 : ℝ)..δ, ((N : ℝ) / 2) ^ p by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]]
      exact intervalIntegral.integral_mono_on hδ_pos.le intervalIntegrable_const
        (hcont.intervalIntegrable 0 δ) fun x hx ↦ Real.rpow_le_rpow (by positivity) (hpt x hx) hp.le
    linarith
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hint (by positivity : (0 : ℝ) ≤ 1 / p))
  rw [Real.mul_rpow hδ_pos.le (Real.rpow_nonneg (by positivity) p),
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2), mul_one_div_cancel hp.ne',
    Real.rpow_one, show δ ^ (1 / p) = (100 : ℝ) ^ (-(1 / p)) * (N : ℝ) ^ (-(1 / p)) by
      dsimp [δ]; rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by norm_num) hN_pos.le,
        mul_inv, Real.rpow_neg (by norm_num), Real.rpow_neg hN_pos.le],
    show (N : ℝ) ^ (1 - 1 / p) = (N : ℝ) ^ (-(1 / p)) * (N : ℝ) by
      rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_one, mul_comm]]
  ring_nf; exact le_rfl

/-- Sharpness refutation (negative witness): `SchrodingerMaximalConjectureAt p` is false
for every `p > 4`, witnessed by constant coefficients `a ≡ 1` on `[0, 1 / (100 N)]` at `t = 0`. -/
theorem not_schrodingerMaximalConjectureAt_of_gt_four {p : ℝ} (hp : 4 < p) :
    ¬ SchrodingerMaximalConjectureAt p := by
  intro hconj
  have hp_pos : 0 < p := by linarith
  let ε : ℝ := (1 / 4 - 1 / p) / 2
  have hε : 0 < ε := by
    have : 1 / p < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hp; dsimp [ε]; linarith
  obtain ⟨C, _, hbound⟩ := hconj ε hε
  let c₀ : ℝ := (1 / 2 : ℝ) * (100 : ℝ) ^ (-(1 / p))
  have hc₀ : 0 < c₀ := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  let N : ℕ := Nat.ceil ((C / c₀ + 1) ^ (1 / ε)) + 1
  have hN : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have hupper := hbound N (fun _ ↦ 1) hN
  rw [show ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖(1 : ℂ)‖ ^ 2 = (N : ℝ) by
      simp [show (Finset.Icc (1 : ℤ) (N : ℤ)).card = N by rw [Int.card_Icc]; omega],
    mul_assoc, ← Real.rpow_add hN_pos] at hupper
  have hcomb : c₀ * (N : ℝ) ^ (1 - 1 / p) ≤ C * (N : ℝ) ^ ((1 : ℝ) / 4 + ε + 1 / 2) :=
    (lower_bound_const_one hp_pos hN).trans hupper
  rw [show 1 - 1 / p = ((1 : ℝ) / 4 + ε + 1 / 2) + ε by dsimp [ε]; ring,
    Real.rpow_add hN_pos] at hcomb
  have hcancel : c₀ * (N : ℝ) ^ ε ≤ C :=
    le_of_mul_le_mul_right (by linarith) (Real.rpow_pos_of_pos hN_pos ((1 : ℝ) / 4 + ε + 1 / 2))
  have hN_gt : C / c₀ + 1 < (N : ℝ) ^ ε := by
    have hlt : ((C / c₀ + 1) ^ (1 / ε)) ^ ε < (N : ℝ) ^ ε :=
      Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _)
        ((Nat.le_ceil _).trans_lt (by dsimp [N]; push_cast; linarith)) hε
    rwa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ C / c₀ + 1),
      one_div_mul_cancel hε.ne', Real.rpow_one] at hlt
  have := mul_lt_mul_of_pos_left hN_gt hc₀
  have : c₀ * (C / c₀ + 1) = C + c₀ := by field_simp [hc₀.ne']
  linarith

end AddCircle
end
end
