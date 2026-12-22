/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.WeightedWienerAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Periodic Polynomial-Weighted Wiener Algebras

This module specializes the weighted discrete convolution Banach algebra
`DiscreteConvolution.WeightedAddLpOneAlgebra` to the group `ℤ` with polynomial weights
`ODE.polyWeight k n = (1 + |(n : ℝ)|) ^ k`, yielding the periodic Wiener Banach algebras
`ODE.WienerPeriodic k` of $2\pi$-periodic functions with $k$ absolutely summable Fourier
derivatives.

It establishes the bounded inclusion `ODE.embedWiener`, the Fourier series evaluation functional
`ODE.evalFourier` and its real-valued counterpart `ODE.evalFourierReal`, termwise differentiation
via the bounded multiplier `ODE.derivWiener`, the closed real-symmetry locus `ODE.IsRealSymm`,
the isometric phase-shift operator `ODE.shiftOp` with its quantitative Lipschitz estimate on
`WienerPeriodic (k + 1)`, Neumann series inversion `ODE.neumannInv` with quadratic remainder and
Lipschitz bounds on closed balls of radius `r < 1`, and explicit cosine and non-symmetric
sharpness witnesses.

## Main declarations

* `ODE.polyWeight`, `ODE.instIsSubmultiplicativeWeightPolyWeight`, `ODE.WienerPeriodic`,
  `ODE.embedWiener`: polynomial submultiplicative weights on `ℤ`, periodic Wiener Banach algebras,
  and continuous algebra inclusions `WienerPeriodic (k + 1) →L[ℂ] WienerPeriodic k`.
* `ODE.evalFourier`, `ODE.evalFourier_mul`, `ODE.continuous_evalFourier`, `ODE.derivWiener`,
  `ODE.hasDerivAt_evalFourier`: Fourier series evaluation as a continuous multiplicative
  $2\pi$-periodic functional, together with termwise differentiation via `derivWiener`.
* `ODE.IsRealSymm`, `ODE.isClosed_isRealSymm`, `ODE.evalFourier_im_eq_zero_of_isRealSymm`,
  `ODE.evalFourierReal`, `ODE.hasDerivAt_evalFourierReal`, `ODE.not_const_of_coeff_one_ne_zero`:
  conjugate-symmetric Fourier sequences, real-valued Fourier evaluation, and non-constancy from a
  nonzero first Fourier mode.
* `ODE.shiftOp`, `ODE.norm_shiftOp`, `ODE.evalFourier_shiftOp`,
  `ODE.norm_shiftOp_sub_shiftOp_embedWiener_le`: isometric phase-shift automorphisms and their
  Lipschitz dependence on the shift parameter after embedding from `WienerPeriodic (k + 1)`.
* `ODE.neumannInv`, `ODE.one_add_mul_neumannInv`, `ODE.norm_neumannInv_le`,
  `ODE.norm_neumannInv_sub_one_add_le`, `ODE.norm_neumannInv_sub_neumannInv_le`,
  `ODE.norm_neumannInv_rem_sub_le`, `ODE.evalFourier_neumannInv`: Neumann series inversion of
  `1 + h` for `‖h‖ < 1` with norm, quadratic remainder, and Lipschitz estimates.
* `ODE.cosWitness`, `ODE.witness_cosWitness_properties`,
  `ODE.witness_single_one_not_isRealSymm`: positive cosine witness in `WienerPeriodic 2` and
  sharpness witness for `IsRealSymm`.

## References

* Ruqaya Hussein, Sergey Kryzhevich, Khosro Tajbakhsh, *Residual fertility and delay in sterile
  insect population dynamics*, arXiv:2509.17519 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open DiscreteConvolution DiscreteConvolution.WeightedAddLpOneAlgebra Filter Set Topology

namespace ODE

/-! ### Polynomial submultiplicative weights and periodic Wiener algebras -/

section PolyWeight

/-- The polynomial weight `n ↦ (1 + |(n : ℝ)|) ^ k` on `ℤ`. -/
def polyWeight (k : ℕ) (n : ℤ) : ℝ := (1 + |(n : ℝ)|) ^ k

/-- Definitional equation for `polyWeight`. -/
theorem polyWeight_def (k : ℕ) (n : ℤ) : polyWeight k n = (1 + |(n : ℝ)|) ^ k := (rfl)

/-- Every value of `polyWeight k` is at least `1`. -/
theorem one_le_polyWeight (k : ℕ) (n : ℤ) : 1 ≤ polyWeight k n := by
  rw [polyWeight_def]
  exact one_le_pow₀ (by linarith [abs_nonneg (n : ℝ)])

/-- `polyWeight k` is strictly positive everywhere. -/
theorem polyWeight_pos (k : ℕ) (n : ℤ) : 0 < polyWeight k n :=
  lt_of_lt_of_le zero_lt_one (one_le_polyWeight k n)

/-- `polyWeight k` evaluates to `1` at `0`. -/
@[simp, grind =] theorem polyWeight_zero (k : ℕ) : polyWeight k 0 = 1 := by
  simp [polyWeight_def]

/-- `polyWeight 0` is identically `1`. -/
@[simp, grind =] theorem polyWeight_zero_order (n : ℤ) : polyWeight 0 n = 1 := by
  simp [polyWeight_def]

/-- `polyWeight k` is even on `ℤ`. -/
@[simp, grind =] theorem polyWeight_neg (k : ℕ) (n : ℤ) : polyWeight k (-n) = polyWeight k n := by
  simp [polyWeight_def]

/-- `polyWeight k` is monotone in the regularity order `k`. -/
theorem polyWeight_le_succ (k : ℕ) (n : ℤ) : polyWeight k n ≤ polyWeight (k + 1) n := by
  rw [polyWeight_def, polyWeight_def, pow_succ]
  exact le_mul_of_one_le_right (pow_nonneg (by linarith [abs_nonneg (n : ℝ)]) k)
    (by linarith [abs_nonneg (n : ℝ)])

/-- The ratio `polyWeight k n / polyWeight (k + 1) n` equals `(1 + |(n : ℝ)|)⁻¹`. -/
theorem polyWeight_div_succ (k : ℕ) (n : ℤ) :
    polyWeight k n / polyWeight (k + 1) n = (1 + |(n : ℝ)|)⁻¹ := by
  have h1 : 0 < 1 + |(n : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
  rw [polyWeight_def, polyWeight_def, pow_succ, div_mul_eq_div_div,
    div_self (pow_pos h1 k).ne', one_div]

/-- For every `k : ℕ`, `polyWeight k` is a positive submultiplicative weight on `ℤ`. -/
instance instIsSubmultiplicativeWeightPolyWeight (k : ℕ) :
    DiscreteConvolution.IsSubmultiplicativeWeight (polyWeight k) where
  pos := polyWeight_pos k
  map_zero := polyWeight_zero k
  submul m n := by
    rw [polyWeight_def, polyWeight_def, polyWeight_def, ← mul_pow]
    refine pow_le_pow_left₀ (by linarith [abs_nonneg ((m + n : ℤ) : ℝ)]) ?_ k
    have htri : |((m + n : ℤ) : ℝ)| ≤ |(m : ℝ)| + |(n : ℝ)| := by
      rw [Int.cast_add]; exact abs_add_le (m : ℝ) (n : ℝ)
    nlinarith [abs_nonneg (m : ℝ), abs_nonneg (n : ℝ)]

/-- The `k`-th periodic polynomial-weighted Wiener Banach algebra on `ℤ`, consisting of
complex Fourier coefficient sequences with `∑' n : ℤ, ‖a.coeff n‖ * (1 + |n|) ^ k < ∞`. -/
abbrev WienerPeriodic (k : ℕ) :=
  DiscreteConvolution.WeightedAddLpOneAlgebra ℤ (polyWeight k)

private theorem summable_norm_mul_polyWeight_of_succ {k : ℕ} (a : WienerPeriodic (k + 1)) :
    Summable fun n : ℤ ↦ ‖a.coeff n‖ * polyWeight k n :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (polyWeight_pos k n).le)
    (fun n ↦ mul_le_mul_of_nonneg_left (polyWeight_le_succ k n) (norm_nonneg _))
    a.summable_norm_mul_weight

private theorem norm_ofCoeff_embed_le {k : ℕ} (a : WienerPeriodic (k + 1)) :
    ‖ofCoeff (ω := polyWeight k) a.coeff (summable_norm_mul_polyWeight_of_succ a)‖ ≤ ‖a‖ :=
  hasSum_le
    (fun n ↦ by
      rw [coeff_ofCoeff]
      exact mul_le_mul_of_nonneg_left (polyWeight_le_succ k n) (norm_nonneg _))
    (hasSum_norm _) (hasSum_norm a)

/-- Continuous algebra inclusion `WienerPeriodic (k + 1) →L[ℂ] WienerPeriodic k` preserving all
Fourier coefficients. -/
noncomputable def embedWiener (k : ℕ) : WienerPeriodic (k + 1) →L[ℂ] WienerPeriodic k where
  toFun a := ofCoeff (ω := polyWeight k) a.coeff (by exact summable_norm_mul_polyWeight_of_succ a)
  map_add' a b := by
    apply ext_coeff; intro n; simp
  map_smul' c a := by
    apply ext_coeff; intro n; simp
  cont := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsub :
        ofCoeff (ω := polyWeight k) a.coeff (summable_norm_mul_polyWeight_of_succ a) -
          ofCoeff (ω := polyWeight k) b.coeff (summable_norm_mul_polyWeight_of_succ b) =
        ofCoeff (ω := polyWeight k) (a - b).coeff
          (summable_norm_mul_polyWeight_of_succ (a - b)) := by
      apply ext_coeff; intro n; simp
    rw [hsub]
    exact norm_ofCoeff_embed_le (a - b)

/-- `embedWiener k` preserves every Fourier coefficient. -/
@[simp, grind =] theorem coeff_embedWiener (k : ℕ) (a : WienerPeriodic (k + 1)) (n : ℤ) :
    (embedWiener k a).coeff n = a.coeff n :=
  coeff_ofCoeff a.coeff (summable_norm_mul_polyWeight_of_succ a) n

/-- `embedWiener k` is contractive: `‖embedWiener k a‖ ≤ ‖a‖`. -/
theorem norm_embedWiener_le (k : ℕ) (a : WienerPeriodic (k + 1)) :
    ‖embedWiener k a‖ ≤ ‖a‖ :=
  norm_ofCoeff_embed_le a

/-- Operator norm bound `‖embedWiener k‖ ≤ 1`. -/
theorem opNorm_embedWiener_le (k : ℕ) : ‖embedWiener k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    rw [one_mul]; exact norm_embedWiener_le k a

/-- `embedWiener k` preserves the multiplicative identity `1`. -/
@[simp, grind =] theorem embedWiener_one (k : ℕ) : embedWiener k 1 = 1 := by
  apply ext_coeff; intro n
  rw [coeff_embedWiener]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [coeff_one_of_ne hn, coeff_one_of_ne hn]

/-- `embedWiener k` preserves discrete convolution products. -/
@[simp, grind =] theorem embedWiener_mul (k : ℕ) (a b : WienerPeriodic (k + 1)) :
    embedWiener k (a * b) = embedWiener k a * embedWiener k b := by
  apply ext_coeff; intro n
  simp [coeff_mul_apply]

/-- `embedWiener k` preserves natural-number powers. -/
@[simp, grind =] theorem embedWiener_pow (k : ℕ) (a : WienerPeriodic (k + 1)) (m : ℕ) :
    embedWiener k (a ^ m) = (embedWiener k a) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, embedWiener_mul, ih]

/-- `embedWiener k` preserves point masses `single n c`. -/
@[simp, grind =] theorem embedWiener_single (k : ℕ) (n : ℤ) (c : ℂ) :
    embedWiener k (single (ω := polyWeight (k + 1)) n c) =
      single (ω := polyWeight k) n c := by
  apply ext_coeff; intro m
  rw [coeff_embedWiener]
  by_cases hmn : m = n
  · subst hmn; simp
  · rw [coeff_single_of_ne c hmn, coeff_single_of_ne c hmn]

/-- `embedWiener k` is injective. -/
theorem embedWiener_injective (k : ℕ) : Function.Injective (embedWiener k) := by
  intro a b hab
  apply ext_coeff; intro n
  have h := congrArg (fun x : WienerPeriodic k ↦ x.coeff n) hab
  simpa using h

end PolyWeight

/-! ### Fourier series evaluation and termwise differentiation -/

section FourierEval

private theorem norm_exp_I_mul_int_mul_real (n : ℤ) (s : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (s : ℂ))‖ = 1 := by
  have h : Complex.I * (n : ℂ) * (s : ℂ) = (((n : ℝ) * s : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem norm_coeff_le_norm_mul_polyWeight {k : ℕ} (a : WienerPeriodic k) (n : ℤ) :
    ‖a.coeff n‖ ≤ ‖a.coeff n‖ * polyWeight k n :=
  le_mul_of_one_le_right (norm_nonneg _) (one_le_polyWeight k n)

/-- The Fourier series evaluation `s ↦ ∑' n : ℤ, a.coeff n * exp (i n s)` of an element
`a : WienerPeriodic k`. -/
noncomputable def evalFourier {k : ℕ} (a : WienerPeriodic k) (s : ℝ) : ℂ :=
  ∑' n : ℤ, a.coeff n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ))

/-- Definitional equation for `evalFourier`. -/
theorem evalFourier_def {k : ℕ} (a : WienerPeriodic k) (s : ℝ) :
    evalFourier a s = ∑' n : ℤ, a.coeff n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)) := (rfl)

/-- Norm of the `n`-th Fourier term equals `‖a.coeff n‖`. -/
theorem norm_evalFourier_term {k : ℕ} (a : WienerPeriodic k) (s : ℝ) (n : ℤ) :
    ‖a.coeff n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ))‖ = ‖a.coeff n‖ := by
  rw [norm_mul, norm_exp_I_mul_int_mul_real, mul_one]

/-- The unweighted coefficient norms `n ↦ ‖a.coeff n‖` are summable. -/
theorem summable_norm_coeff {k : ℕ} (a : WienerPeriodic k) :
    Summable fun n : ℤ ↦ ‖a.coeff n‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_coeff_le_norm_mul_polyWeight a)
    a.summable_norm_mul_weight

/-- The Fourier terms `n ↦ a.coeff n * exp (i n s)` are absolutely summable. -/
theorem summable_norm_evalFourier_term {k : ℕ} (a : WienerPeriodic k) (s : ℝ) :
    Summable fun n : ℤ ↦ ‖a.coeff n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ))‖ := by
  simpa only [norm_evalFourier_term] using summable_norm_coeff a

/-- The Fourier terms `n ↦ a.coeff n * exp (i n s)` are summable for every `s : ℝ`. -/
theorem summable_evalFourier_term {k : ℕ} (a : WienerPeriodic k) (s : ℝ) :
    Summable fun n : ℤ ↦ a.coeff n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)) :=
  (summable_norm_evalFourier_term a s).of_norm

/-- Uniform pointwise norm bound `‖evalFourier a s‖ ≤ ‖a‖`. -/
theorem norm_evalFourier_le {k : ℕ} (a : WienerPeriodic k) (s : ℝ) :
    ‖evalFourier a s‖ ≤ ‖a‖ := by
  calc ‖evalFourier a s‖
      ≤ ∑' n : ℤ, ‖a.coeff n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ))‖ :=
        norm_tsum_le_tsum_norm (summable_norm_evalFourier_term a s)
    _ = ∑' n : ℤ, ‖a.coeff n‖ := tsum_congr (norm_evalFourier_term a s)
    _ ≤ ∑' n : ℤ, ‖a.coeff n‖ * polyWeight k n :=
        (summable_norm_coeff a).tsum_le_tsum (norm_coeff_le_norm_mul_polyWeight a)
          a.summable_norm_mul_weight
    _ = ‖a‖ := a.tsum_norm_mul_weight

/-- `evalFourier a` is `2 * π`-periodic on `ℝ`. -/
theorem evalFourier_periodic {k : ℕ} (a : WienerPeriodic k) :
    Function.Periodic (evalFourier a) (2 * Real.pi) := by
  intro s
  simp only [evalFourier_def]
  refine tsum_congr fun n ↦ ?_
  have hexp : Complex.exp (Complex.I * (n : ℂ) * ((s + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)) := by
    have hsplit : Complex.I * (n : ℂ) * ((s + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (n : ℂ) * (s : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

/-- `evalFourier 0 s = 0`. -/
@[simp, grind =] theorem evalFourier_zero {k : ℕ} (s : ℝ) :
    evalFourier (0 : WienerPeriodic k) s = 0 := by
  simp [evalFourier_def]

/-- `evalFourier 1 s = 1`. -/
@[simp, grind =] theorem evalFourier_one {k : ℕ} (s : ℝ) :
    evalFourier (1 : WienerPeriodic k) s = 1 := by
  rw [evalFourier_def, tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn; rw [coeff_one_of_ne hn, zero_mul]

/-- `evalFourier` is additive. -/
@[simp, grind =] theorem evalFourier_add {k : ℕ} (a b : WienerPeriodic k) (s : ℝ) :
    evalFourier (a + b) s = evalFourier a s + evalFourier b s := by
  simp only [evalFourier_def, coeff_add, add_mul]
  exact (summable_evalFourier_term a s).tsum_add (summable_evalFourier_term b s)

/-- `evalFourier` commutes with negation. -/
@[simp, grind =] theorem evalFourier_neg {k : ℕ} (a : WienerPeriodic k) (s : ℝ) :
    evalFourier (-a) s = -evalFourier a s := by
  simp only [evalFourier_def, coeff_neg, neg_mul, tsum_neg]

/-- `evalFourier` commutes with subtraction. -/
@[simp, grind =] theorem evalFourier_sub {k : ℕ} (a b : WienerPeriodic k) (s : ℝ) :
    evalFourier (a - b) s = evalFourier a s - evalFourier b s := by
  rw [sub_eq_add_neg, evalFourier_add, evalFourier_neg, ← sub_eq_add_neg]

/-- `evalFourier` is `ℂ`-homogeneous. -/
@[simp, grind =] theorem evalFourier_smul {k : ℕ} (c : ℂ) (a : WienerPeriodic k) (s : ℝ) :
    evalFourier (c • a) s = c * evalFourier a s := by
  rw [evalFourier_def, evalFourier_def, ← (summable_evalFourier_term a s).tsum_mul_left c]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_smul, mul_assoc]

/-- `evalFourier` of a point mass `single n c` is `c * exp (i n s)`. -/
@[simp, grind =] theorem evalFourier_single {k : ℕ} (n : ℤ) (c : ℂ) (s : ℝ) :
    evalFourier (single (ω := polyWeight k) n c) s =
      c * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)) := by
  rw [evalFourier_def, tsum_eq_single n]
  · rw [coeff_single_self]
  · intro m hm; rw [coeff_single_of_ne c hm, zero_mul]

/-- `evalFourier` is multiplicative with respect to discrete convolution. -/
@[simp, grind =] theorem evalFourier_mul {k : ℕ} (a b : WienerPeriodic k) (s : ℝ) :
    evalFourier (a * b) s = evalFourier a s * evalFourier b s := by
  let fa : ℤ → ℂ := fun n ↦ a.coeff n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ))
  let fb : ℤ → ℂ := fun n ↦ b.coeff n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ))
  have hfa : Summable fun n : ℤ ↦ ‖fa n‖ := summable_norm_evalFourier_term a s
  have hfb : Summable fun n : ℤ ↦ ‖fb n‖ := summable_norm_evalFourier_term b s
  have hconv := (DiscreteConvolution.hasSum_tsum_mul_sub hfa hfb).tsum_eq
  rw [evalFourier_def, evalFourier_def, evalFourier_def, ← hconv]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_mul_apply, ← (summable_coeff_mul_sub a b n).tsum_mul_right]
  refine tsum_congr fun m ↦ ?_
  have hexp : Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)) =
      Complex.exp (Complex.I * (m : ℂ) * (s : ℂ)) *
        Complex.exp (Complex.I * ((n - m : ℤ) : ℂ) * (s : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [fa, fb]
  rw [hexp]; ring

/-- `evalFourier` preserves natural-number powers. -/
@[simp, grind =] theorem evalFourier_pow {k : ℕ} (a : WienerPeriodic k) (m : ℕ) (s : ℝ) :
    evalFourier (a ^ m) s = (evalFourier a s) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, evalFourier_mul, ih]

/-- `evalFourier` is invariant under `embedWiener k`. -/
@[simp, grind =] theorem evalFourier_embedWiener {k : ℕ} (a : WienerPeriodic (k + 1)) (s : ℝ) :
    evalFourier (embedWiener k a) s = evalFourier a s := by
  simp only [evalFourier_def, coeff_embedWiener]

/-- Pointwise evaluation `a ↦ evalFourier a s` bundled as a continuous linear functional. -/
noncomputable def evalFourierCLM (k : ℕ) (s : ℝ) : WienerPeriodic k →L[ℂ] ℂ where
  toFun a := evalFourier a s
  map_add' a b := evalFourier_add a b s
  map_smul' c a := evalFourier_smul c a s
  cont := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← evalFourier_sub]
    exact norm_evalFourier_le (a - b) s

/-- Evaluation of `evalFourierCLM k s` at `a` is `evalFourier a s`. -/
@[simp, grind =] theorem evalFourierCLM_apply (k : ℕ) (s : ℝ) (a : WienerPeriodic k) :
    evalFourierCLM k s a = evalFourier a s := (rfl)

/-- Operator norm bound `‖evalFourierCLM k s‖ ≤ 1`. -/
theorem opNorm_evalFourierCLM_le (k : ℕ) (s : ℝ) : ‖evalFourierCLM k s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    rw [one_mul]; exact norm_evalFourier_le a s

/-- `evalFourier` commutes with convergent infinite sums in `WienerPeriodic k`. -/
theorem evalFourier_tsum {k : ℕ} {ι : Type*} {f : ι → WienerPeriodic k}
    (hf : Summable f) (s : ℝ) :
    evalFourier (∑' i, f i) s = ∑' i, evalFourier (f i) s :=
  (evalFourierCLM k s).map_tsum hf

/-- For every `a : WienerPeriodic k`, `evalFourier a : ℝ → ℂ` is continuous. -/
theorem continuous_evalFourier {k : ℕ} (a : WienerPeriodic k) : Continuous (evalFourier a) := by
  have hcont : ∀ n : ℤ, Continuous fun s : ℝ ↦
      a.coeff n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ)) := fun n ↦
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  exact continuous_tsum hcont (summable_norm_coeff a) fun n s ↦ by
    rw [norm_evalFourier_term]

private theorem norm_I_mul_int_mul_polyWeight_le (k : ℕ) (n : ℤ) :
    ‖Complex.I * (n : ℂ)‖ * polyWeight k n ≤ polyWeight (k + 1) n := by
  have hnorm : ‖Complex.I * (n : ℂ)‖ = |(n : ℝ)| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  rw [hnorm, polyWeight_def, polyWeight_def, pow_succ']
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith [abs_nonneg (n : ℝ)]) k)

private theorem summable_norm_derivWiener {k : ℕ} (a : WienerPeriodic (k + 1)) :
    Summable fun n : ℤ ↦ ‖Complex.I * (n : ℂ) * a.coeff n‖ * polyWeight k n :=
  Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (polyWeight_pos k n).le)
    (fun n ↦ by
      rw [norm_mul, mul_comm ‖Complex.I * (n : ℂ)‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_I_mul_int_mul_polyWeight_le k n)
        (norm_nonneg (a.coeff n)))
    a.summable_norm_mul_weight

private theorem norm_ofCoeff_deriv_le {k : ℕ} (a : WienerPeriodic (k + 1)) :
    ‖ofCoeff (ω := polyWeight k) (fun n ↦ Complex.I * (n : ℂ) * a.coeff n)
        (summable_norm_derivWiener a)‖ ≤ ‖a‖ :=
  hasSum_le
    (fun n ↦ by
      rw [coeff_ofCoeff, norm_mul, mul_comm ‖Complex.I * (n : ℂ)‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_I_mul_int_mul_polyWeight_le k n)
        (norm_nonneg (a.coeff n)))
    (hasSum_norm _) (hasSum_norm a)

/-- The differentiation multiplier `derivWiener k : WienerPeriodic (k + 1) →L[ℂ] WienerPeriodic k`
acting on Fourier coefficients by `n ↦ i n * a.coeff n`. -/
noncomputable def derivWiener (k : ℕ) : WienerPeriodic (k + 1) →L[ℂ] WienerPeriodic k where
  toFun a := ofCoeff (ω := polyWeight k) (fun n ↦ Complex.I * (n : ℂ) * a.coeff n)
    (by exact summable_norm_derivWiener a)
  map_add' a b := by
    apply ext_coeff; intro n; simp [mul_add]
  map_smul' c a := by
    apply ext_coeff; intro n; simp [mul_left_comm]
  cont := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsub :
        ofCoeff (ω := polyWeight k) (fun n ↦ Complex.I * (n : ℂ) * a.coeff n)
            (summable_norm_derivWiener a) -
          ofCoeff (ω := polyWeight k) (fun n ↦ Complex.I * (n : ℂ) * b.coeff n)
            (summable_norm_derivWiener b) =
        ofCoeff (ω := polyWeight k) (fun n ↦ Complex.I * (n : ℂ) * (a - b).coeff n)
            (summable_norm_derivWiener (a - b)) := by
      apply ext_coeff; intro n; simp [mul_sub]
    rw [hsub]
    exact norm_ofCoeff_deriv_le (a - b)

/-- Coefficient formula `(derivWiener k a).coeff n = i * n * a.coeff n`. -/
@[simp, grind =] theorem coeff_derivWiener (k : ℕ) (a : WienerPeriodic (k + 1)) (n : ℤ) :
    (derivWiener k a).coeff n = Complex.I * (n : ℂ) * a.coeff n :=
  coeff_ofCoeff (ω := polyWeight k) (fun m : ℤ ↦ Complex.I * (m : ℂ) * a.coeff m)
    (summable_norm_derivWiener a) n

/-- Norm bound `‖derivWiener k a‖ ≤ ‖a‖`. -/
theorem norm_derivWiener_le (k : ℕ) (a : WienerPeriodic (k + 1)) :
    ‖derivWiener k a‖ ≤ ‖a‖ :=
  norm_ofCoeff_deriv_le a

/-- Operator norm bound `‖derivWiener k‖ ≤ 1`. -/
theorem opNorm_derivWiener_le (k : ℕ) : ‖derivWiener k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    rw [one_mul]; exact norm_derivWiener_le k a

/-- `derivWiener k` commutes with `embedWiener`. -/
theorem embedWiener_derivWiener (k : ℕ) (a : WienerPeriodic (k + 2)) :
    embedWiener k (derivWiener (k + 1) a) = derivWiener k (embedWiener (k + 1) a) := by
  apply ext_coeff; intro n; simp

/-- Termwise differentiation of Fourier series: for `a : WienerPeriodic (k + 1)`,
`evalFourier a` is differentiable at every `s : ℝ` with derivative
`evalFourier (derivWiener k a) s`. -/
theorem hasDerivAt_evalFourier {k : ℕ} (a : WienerPeriodic (k + 1)) (s : ℝ) :
    HasDerivAt (evalFourier a) (evalFourier (derivWiener k a) s) s := by
  let g : ℤ → ℝ → ℂ := fun n t ↦ a.coeff n * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))
  let g' : ℤ → ℝ → ℂ :=
    fun n t ↦ (derivWiener k a).coeff n * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))
  have hg : ∀ n : ℤ, ∀ t : ℝ, HasDerivAt (g n) (g' n t) t := fun n t ↦ by
    have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (n : ℂ) * (x : ℂ)) (Complex.I * (n : ℂ)) t := by
      simpa only [mul_one] using h0.const_mul (Complex.I * (n : ℂ))
    have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)))
        (Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * (Complex.I * (n : ℂ))) t := h1.cexp
    convert h2.const_mul (a.coeff n) using 1
    simp only [g', coeff_derivWiener]; ring
  have hg' : ∀ n : ℤ, ∀ t : ℝ, ‖g' n t‖ ≤ ‖(derivWiener k a).coeff n‖ := fun n t ↦ by
    simp only [g', norm_mul, norm_exp_I_mul_int_mul_real, mul_one, le_refl]
  exact hasDerivAt_tsum (summable_norm_coeff (derivWiener k a)) hg hg'
    (summable_evalFourier_term a 0) s

end FourierEval

/-! ### Real-symmetry and real-valued Fourier evaluation -/

section RealSymm

/-- Conjugate symmetry `∀ n : ℤ, a.coeff (-n) = star (a.coeff n)`, characterizing elements of
`WienerPeriodic k` whose Fourier series is real-valued. -/
def IsRealSymm {k : ℕ} (a : WienerPeriodic k) : Prop :=
  ∀ n : ℤ, a.coeff (-n) = star (a.coeff n)

/-- Definitional equation for `IsRealSymm`. -/
theorem isRealSymm_def {k : ℕ} (a : WienerPeriodic k) :
    IsRealSymm a = ∀ n : ℤ, a.coeff (-n) = star (a.coeff n) := (rfl)

/-- Equivalence characterization of `IsRealSymm`. -/
@[simp, grind =] theorem isRealSymm_iff {k : ℕ} (a : WienerPeriodic k) :
    IsRealSymm a ↔ ∀ n : ℤ, a.coeff (-n) = star (a.coeff n) := Iff.rfl

/-- `0` is real-symmetric. -/
theorem isRealSymm_zero {k : ℕ} : IsRealSymm (0 : WienerPeriodic k) := fun n ↦ by simp

/-- `1` is real-symmetric. -/
theorem isRealSymm_one {k : ℕ} : IsRealSymm (1 : WienerPeriodic k) := fun n ↦ by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [coeff_one_of_ne (neg_ne_zero.2 hn), coeff_one_of_ne hn, star_zero]

/-- `IsRealSymm` is closed under addition. -/
theorem IsRealSymm.add {k : ℕ} {a b : WienerPeriodic k} (ha : IsRealSymm a) (hb : IsRealSymm b) :
    IsRealSymm (a + b) := fun n ↦ by
  simp [ha n, hb n]

/-- `IsRealSymm` is closed under negation. -/
theorem IsRealSymm.neg {k : ℕ} {a : WienerPeriodic k} (ha : IsRealSymm a) :
    IsRealSymm (-a) := fun n ↦ by
  simp [ha n]

/-- `IsRealSymm` is closed under subtraction. -/
theorem IsRealSymm.sub {k : ℕ} {a b : WienerPeriodic k} (ha : IsRealSymm a) (hb : IsRealSymm b) :
    IsRealSymm (a - b) := fun n ↦ by
  simp [ha n, hb n]

/-- `IsRealSymm` is closed under real scalar multiplication `(r : ℂ) • a`. -/
theorem IsRealSymm.smul_real {k : ℕ} (r : ℝ) {a : WienerPeriodic k} (ha : IsRealSymm a) :
    IsRealSymm ((r : ℂ) • a) := fun n ↦ by
  rw [coeff_smul, coeff_smul, ha n, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.star_def, mul_comm]

/-- `IsRealSymm` is closed under discrete convolution multiplication. -/
theorem IsRealSymm.mul {k : ℕ} {a b : WienerPeriodic k} (ha : IsRealSymm a) (hb : IsRealSymm b) :
    IsRealSymm (a * b) := fun n ↦ by
  rw [coeff_mul_apply, coeff_mul_apply]
  have hstar : star (∑' m : ℤ, a.coeff m * b.coeff (n - m)) =
      ∑' m : ℤ, star (a.coeff m * b.coeff (n - m)) :=
    Complex.conjCLE.map_tsum
  rw [hstar, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have hsub : -n - -m = -(n - m) := by omega
  rw [Equiv.neg_apply, hsub, ha m, hb (n - m), star_mul', mul_comm]

/-- `IsRealSymm` is closed under natural-number powers. -/
theorem IsRealSymm.pow {k : ℕ} {a : WienerPeriodic k} (ha : IsRealSymm a) (m : ℕ) :
    IsRealSymm (a ^ m) := by
  induction m with
  | zero => simpa using isRealSymm_one (k := k)
  | succ m ih => rw [pow_succ]; exact ih.mul ha

/-- `embedWiener k` preserves `IsRealSymm`. -/
theorem IsRealSymm.embedWiener {k : ℕ} {a : WienerPeriodic (k + 1)} (ha : IsRealSymm a) :
    IsRealSymm (embedWiener k a) := fun n ↦ by
  simp [ha n]

/-- `derivWiener k` preserves `IsRealSymm`. -/
theorem IsRealSymm.derivWiener {k : ℕ} {a : WienerPeriodic (k + 1)} (ha : IsRealSymm a) :
    IsRealSymm (derivWiener k a) := fun n ↦ by
  simp only [coeff_derivWiener, Int.cast_neg, ha n, star_mul', Complex.star_def,
    Complex.conj_I, map_intCast]
  ring

private theorem continuous_coeff (k : ℕ) (n : ℤ) :
    Continuous (fun a : WienerPeriodic k ↦ a.coeff n) := by
  have hpos : 0 < polyWeight k n := polyWeight_pos k n
  refine (LipschitzWith.of_dist_le_mul (K := ⟨(polyWeight k n)⁻¹, inv_nonneg.2 hpos.le⟩)
    fun a b ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← coeff_sub]
  change ‖(a - b).coeff n‖ ≤ (polyWeight k n)⁻¹ * ‖a - b‖
  rw [← div_eq_inv_mul, le_div_iff₀ hpos]
  exact norm_coeff_mul_weight_le (a - b) n

/-- The locus `{a : WienerPeriodic k | IsRealSymm a}` is closed in `WienerPeriodic k`. -/
theorem isClosed_isRealSymm (k : ℕ) :
    IsClosed {a : WienerPeriodic k | IsRealSymm a} := by
  have hset : {a : WienerPeriodic k | IsRealSymm a} =
      ⋂ n : ℤ, {a : WienerPeriodic k | a.coeff (-n) = star (a.coeff n)} := by
    ext a; simp [isRealSymm_iff]
  rw [hset]
  exact isClosed_iInter fun n ↦
    isClosed_eq (continuous_coeff k (-n)) (continuous_star.comp (continuous_coeff k n))

/-- `IsRealSymm` is closed under convergent infinite sums. -/
theorem isRealSymm_tsum {k : ℕ} {ι : Type*} {f : ι → WienerPeriodic k}
    (hf : Summable f) (hreal : ∀ i, IsRealSymm (f i)) :
    IsRealSymm (∑' i, f i) := by
  classical
  have hmem : ∀ s : Finset ι, (∑ i ∈ s, f i) ∈ {a : WienerPeriodic k | IsRealSymm a} := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact isRealSymm_zero (k := k)
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hreal i).add ih
  exact (isClosed_isRealSymm k).mem_of_tendsto hf.hasSum (Eventually.of_forall hmem)

/-- If `a` is real-symmetric, then `evalFourier a s` is real (has zero imaginary part). -/
theorem evalFourier_im_eq_zero_of_isRealSymm {k : ℕ} {a : WienerPeriodic k}
    (ha : IsRealSymm a) (s : ℝ) : (evalFourier a s).im = 0 := by
  have hconj : star (evalFourier a s) = evalFourier a s := by
    rw [evalFourier_def, Complex.star_def,
      show (starRingEnd ℂ) (∑' n : ℤ, a.coeff n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ))) =
        ∑' n : ℤ, (starRingEnd ℂ)
          (a.coeff n * Complex.exp (Complex.I * (n : ℂ) * (s : ℂ))) from Complex.conjCLE.map_tsum,
      ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    rw [Equiv.neg_apply, map_mul, ← Complex.exp_conj]
    congr 1
    · rw [← Complex.star_def, ha n, star_star]
    · congr 1
      simp only [map_mul, map_neg, Complex.conj_I, map_intCast, Complex.conj_ofReal, Int.cast_neg]
      ring
  have hneg : -(evalFourier a s).im = (evalFourier a s).im := by
    have := congrArg Complex.im hconj
    simpa [Complex.star_def] using this
  linarith

/-- The real-valued Fourier evaluation `s ↦ (evalFourier a s).re`. -/
noncomputable def evalFourierReal {k : ℕ} (a : WienerPeriodic k) (s : ℝ) : ℝ :=
  (evalFourier a s).re

/-- Definitional equation for `evalFourierReal`. -/
theorem evalFourierReal_def {k : ℕ} (a : WienerPeriodic k) (s : ℝ) :
    evalFourierReal a s = (evalFourier a s).re := (rfl)

/-- For a real-symmetric element `a`, `((evalFourierReal a s : ℝ) : ℂ) = evalFourier a s`. -/
theorem ofReal_evalFourierReal {k : ℕ} {a : WienerPeriodic k} (ha : IsRealSymm a) (s : ℝ) :
    (evalFourierReal a s : ℂ) = evalFourier a s := by
  apply Complex.ext
  · simp [evalFourierReal_def]
  · simp [evalFourier_im_eq_zero_of_isRealSymm ha s]

/-- `evalFourierReal 0 s = 0`. -/
@[simp, grind =] theorem evalFourierReal_zero {k : ℕ} (s : ℝ) :
    evalFourierReal (0 : WienerPeriodic k) s = 0 := by
  simp [evalFourierReal_def]

/-- `evalFourierReal 1 s = 1`. -/
@[simp, grind =] theorem evalFourierReal_one {k : ℕ} (s : ℝ) :
    evalFourierReal (1 : WienerPeriodic k) s = 1 := by
  simp [evalFourierReal_def]

/-- `evalFourierReal` is additive. -/
@[simp, grind =] theorem evalFourierReal_add {k : ℕ} (a b : WienerPeriodic k) (s : ℝ) :
    evalFourierReal (a + b) s = evalFourierReal a s + evalFourierReal b s := by
  simp [evalFourierReal_def]

/-- `evalFourierReal` commutes with negation. -/
@[simp, grind =] theorem evalFourierReal_neg {k : ℕ} (a : WienerPeriodic k) (s : ℝ) :
    evalFourierReal (-a) s = -evalFourierReal a s := by
  simp [evalFourierReal_def]

/-- `evalFourierReal` commutes with subtraction. -/
@[simp, grind =] theorem evalFourierReal_sub {k : ℕ} (a b : WienerPeriodic k) (s : ℝ) :
    evalFourierReal (a - b) s = evalFourierReal a s - evalFourierReal b s := by
  simp [evalFourierReal_def]

/-- `evalFourierReal` commutes with real scalar multiplication. -/
@[grind =] theorem evalFourierReal_smul_real {k : ℕ} (r : ℝ) (a : WienerPeriodic k)
    (s : ℝ) : evalFourierReal ((r : ℂ) • a) s = r * evalFourierReal a s := by
  rw [evalFourierReal_def, evalFourierReal_def, evalFourier_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- `evalFourierReal` is invariant under `embedWiener k`. -/
@[simp, grind =] theorem evalFourierReal_embedWiener {k : ℕ} (a : WienerPeriodic (k + 1)) (s : ℝ) :
    evalFourierReal (embedWiener k a) s = evalFourierReal a s := by
  simp [evalFourierReal_def]

/-- On real-symmetric elements, `evalFourierReal` is multiplicative. -/
theorem evalFourierReal_mul {k : ℕ} {a b : WienerPeriodic k} (ha : IsRealSymm a)
    (hb : IsRealSymm b) (s : ℝ) :
    evalFourierReal (a * b) s = evalFourierReal a s * evalFourierReal b s := by
  simp [evalFourierReal_def, evalFourier_im_eq_zero_of_isRealSymm ha s,
    evalFourier_im_eq_zero_of_isRealSymm hb s]

/-- `evalFourierReal a` is `2 * π`-periodic on `ℝ`. -/
theorem evalFourierReal_periodic {k : ℕ} (a : WienerPeriodic k) :
    Function.Periodic (evalFourierReal a) (2 * Real.pi) := fun s ↦ by
  simp [evalFourierReal_def, evalFourier_periodic a s]

/-- `evalFourierReal a` is continuous on `ℝ`. -/
theorem continuous_evalFourierReal {k : ℕ} (a : WienerPeriodic k) :
    Continuous (evalFourierReal a) :=
  Complex.continuous_re.comp (continuous_evalFourier a)

/-- Pointwise bound `|evalFourierReal a s| ≤ ‖a‖`. -/
theorem abs_evalFourierReal_le {k : ℕ} (a : WienerPeriodic k) (s : ℝ) :
    |evalFourierReal a s| ≤ ‖a‖ :=
  (Complex.abs_re_le_norm (evalFourier a s)).trans (norm_evalFourier_le a s)

/-- Termwise differentiation for `evalFourierReal`: for `a : WienerPeriodic (k + 1)`,
`evalFourierReal a` has derivative `evalFourierReal (derivWiener k a) s` at `s`. -/
theorem hasDerivAt_evalFourierReal {k : ℕ} (a : WienerPeriodic (k + 1)) (s : ℝ) :
    HasDerivAt (evalFourierReal a) (evalFourierReal (derivWiener k a) s) s := by
  have h := (Complex.reCLM.hasFDerivAt (x := evalFourier a s)).comp s
    (hasDerivAt_evalFourier a s).hasFDerivAt
  have h' : HasDerivAt (fun t ↦ (evalFourier a t).re) (evalFourier (derivWiener k a) s).re s := by
    simpa [Function.comp_def] using h.hasDerivAt
  exact h'

private theorem exists_exp_ne_one_of_ne_zero {k : ℕ} (a : WienerPeriodic k)
    (h1 : a.coeff 1 ≠ 0) :
    ∃ s₁ s₂ : ℝ, evalFourier a s₁ ≠ evalFourier a s₂ := by
  by_contra hconst
  push Not at hconst
  -- Use the `N`-point DFT average weighted by `exp (-i s)`:
  -- `∑_{j=0}^{N-1} evalFourier a (2π j / N) * exp(-2π i j / N) = N * ∑_{m ≡ 1 (mod N)} a.coeff m`.
  have hzero_sum : ∀ N : ℕ, 2 ≤ N →
      (∑ j ∈ Finset.range N,
        evalFourier a (2 * Real.pi * (j : ℝ) / (N : ℝ)) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))) = 0 := by
    intro N hN
    have hconst_pull :
        (∑ j ∈ Finset.range N,
          evalFourier a (2 * Real.pi * (j : ℝ) / (N : ℝ)) *
            Complex.exp (-Complex.I * ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))) =
        evalFourier a 0 *
          ∑ j ∈ Finset.range N,
            (Complex.exp (-Complex.I * (2 * Real.pi / (N : ℂ)))) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hconst _ 0, ← Complex.exp_natCast_mul]
      congr 2; push_cast; ring
    rw [hconst_pull]
    let ζ : ℂ := Complex.exp (-Complex.I * (2 * Real.pi / (N : ℂ)))
    have hζ_pow : ζ ^ N = 1 := by
      simp only [ζ, ← Complex.exp_natCast_mul]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have harg : (N : ℂ) * (-Complex.I * (2 * Real.pi / (N : ℂ))) =
          ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN0]; push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1ζ
      rw [Complex.exp_eq_one_iff] at h1ζ
      obtain ⟨m, hm⟩ := h1ζ
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
      have hre : -(2 * Real.pi / (N : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hm
        have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have hlhs : (-Complex.I * (2 * Real.pi / (N : ℂ))).im = -(2 * Real.pi / (N : ℝ)) := by
          have : -Complex.I * (2 * Real.pi / (N : ℂ)) =
              ((-(2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
        have hrhs : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
          have : (m : ℂ) * (2 * Real.pi * Complex.I) =
              (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
        linarith
      have hm_eq : (m : ℝ) * (N : ℝ) = -1 := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have : (-(1 / (N : ℝ))) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) := by
          linarith [show 2 * Real.pi / (N : ℝ) = (1 / (N : ℝ)) * (2 * Real.pi) by ring]
        have hdiv := mul_right_cancel₀ hpi this
        have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
        field_simp [hN0] at hdiv
        linarith
      have hmn_int : m * (N : ℤ) = -1 := by exact_mod_cast hm_eq
      have hdvd : (N : ℤ) ∣ (-1 : ℤ) := ⟨m, by linarith⟩
      have hle : N ≤ 1 := by
        have := Int.natAbs_dvd_natAbs.2 hdvd
        simpa using Nat.le_of_dvd one_pos this
      omega
    have hgeom : (∑ j ∈ Finset.range N, ζ ^ j) = 0 := by
      have := geom_sum_mul ζ N
      rw [hζ_pow, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hζ_ne)
    rw [hgeom, mul_zero]
  -- Pick `N` large enough that the tail `∑_{|n| ≥ N} ‖a.coeff n‖ < ‖a.coeff 1‖`.
  have hpos : 0 < ‖a.coeff 1‖ := norm_pos_iff.2 h1
  have hhasSum : Tendsto (fun s : Finset ℤ ↦ ∑ n ∈ s, ‖a.coeff n‖) atTop
      (𝓝 (∑' n : ℤ, ‖a.coeff n‖)) := (summable_norm_coeff a).hasSum
  rw [Metric.tendsto_atTop] at hhasSum
  obtain ⟨S, hS⟩ := hhasSum (‖a.coeff 1‖ / 2) (half_pos hpos)
  let M : ℕ := S.sup Int.natAbs
  let N : ℕ := max 2 (M + 2)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hNM : M + 2 ≤ N := le_max_right _ _
  -- Expand the finite sum of `evalFourier` terms by exchanging `∑ j` and `∑' n`.
  have hswap :
      (∑ j ∈ Finset.range N,
        evalFourier a (2 * Real.pi * (j : ℝ) / (N : ℝ)) *
          Complex.exp (-Complex.I * ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))) =
      ∑' n : ℤ, a.coeff n *
        ∑ j ∈ Finset.range N,
          Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) *
            ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
    have hterm : ∀ j ∈ Finset.range N,
        evalFourier a (2 * Real.pi * (j : ℝ) / (N : ℝ)) *
            Complex.exp (-Complex.I * ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
          ∑' n : ℤ, a.coeff n *
            Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) *
              ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
      intro j _
      rw [evalFourier_def, ← (summable_evalFourier_term a _).tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum]
    · refine tsum_congr fun n ↦ ?_
      rw [Finset.mul_sum]
    · intro j _
      refine Summable.of_norm ((summable_norm_coeff a).congr fun n ↦ ?_)
      rw [norm_mul, norm_exp_I_mul_int_mul_real, mul_one]
  -- Evaluate the inner exponential sum: it equals `N` if `N ∣ (n - 1)` and `0` otherwise.
  have hinner_norm : ∀ n : ℤ,
      ‖∑ j ∈ Finset.range N,
        Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) *
          ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))‖ ≤ (N : ℝ) := by
    intro n
    calc ‖∑ j ∈ Finset.range N,
            Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) *
              ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))‖
        ≤ ∑ j ∈ Finset.range N,
            ‖Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) *
              ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _j ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ norm_exp_I_mul_int_mul_real (n - 1) _
      _ = (N : ℝ) := by simp
  have hinner_eq_zero : ∀ n ∈ S, n ≠ 1 →
      (∑ j ∈ Finset.range N,
        Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) *
          ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))) = 0 := by
    intro n hnS hn1
    let w : ℂ := Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) * (2 * Real.pi / (N : ℂ)))
    have hw_eq : ∀ j : ℕ,
        Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) *
          ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) = w ^ j := fun j ↦ by
      simp only [w, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    have hw_pow : w ^ N = 1 := by
      simp only [w, ← Complex.exp_natCast_mul]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have harg : (N : ℂ) * (Complex.I * ((n - 1 : ℤ) : ℂ) * (2 * Real.pi / (N : ℂ))) =
          ((n - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hw_ne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      obtain ⟨q, hq⟩ := hw1
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
      have hre : ((n - 1 : ℤ) : ℝ) * (2 * Real.pi / (N : ℝ)) = (q : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hq
        have hlhs : (Complex.I * ((n - 1 : ℤ) : ℂ) * (2 * Real.pi / (N : ℂ))).im =
            ((n - 1 : ℤ) : ℝ) * (2 * Real.pi / (N : ℝ)) := by
          have : Complex.I * ((n - 1 : ℤ) : ℂ) * (2 * Real.pi / (N : ℂ)) =
              ((((n - 1 : ℤ) : ℝ) * (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
        have hrhs : ((q : ℂ) * (2 * Real.pi * Complex.I)).im = (q : ℝ) * (2 * Real.pi) := by
          have : (q : ℂ) * (2 * Real.pi * Complex.I) =
              (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
        linarith
      have hqN : (n - 1 : ℤ) = q * (N : ℤ) := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
        have h1' : (((n - 1 : ℤ) : ℝ) / (N : ℝ)) * (2 * Real.pi) = (q : ℝ) * (2 * Real.pi) := by
          linarith [show ((n - 1 : ℤ) : ℝ) * (2 * Real.pi / (N : ℝ)) =
            (((n - 1 : ℤ) : ℝ) / (N : ℝ)) * (2 * Real.pi) by ring]
        have h2' := mul_right_cancel₀ hpi h1'
        have h3' : ((n - 1 : ℤ) : ℝ) = (q : ℝ) * (N : ℝ) := (div_eq_iff hN0).1 h2'
        exact_mod_cast h3'
      have hdvd : N ∣ (n - 1).natAbs := by
        have : (N : ℤ) ∣ (n - 1 : ℤ) := ⟨q, by linarith⟩
        simpa using Int.natAbs_dvd_natAbs.2 this
      have hpos_abs : 0 < (n - 1).natAbs := Int.natAbs_pos.2 (sub_ne_zero.2 hn1)
      have hle_N : N ≤ (n - 1).natAbs := Nat.le_of_dvd hpos_abs hdvd
      have hn_le_M : n.natAbs ≤ M := Finset.le_sup (f := Int.natAbs) hnS
      have htri : (n - 1).natAbs ≤ n.natAbs + 1 := by
        simpa [sub_eq_add_neg] using Int.natAbs_add_le n (-1)
      omega
    simp_rw [hw_eq]
    have := geom_sum_mul w N
    rw [hw_pow, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hw_ne)
  -- Split the `tsum` over `S ∪ {1}` and its complement to contradict `‖a.coeff 1‖ > 0`.
  let T : Finset ℤ := insert 1 S
  have hS_sub : S ⊆ T := Finset.subset_insert 1 S
  have hsum_all : Summable fun n : ℤ ↦ a.coeff n *
      ∑ j ∈ Finset.range N,
        Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) *
          ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hinner_norm n) (norm_nonneg _))
      ((summable_norm_coeff a).mul_right (N : ℝ))
  have htsum_zero : (∑' n : ℤ, a.coeff n *
      ∑ j ∈ Finset.range N,
        Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) *
          ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))) = 0 := by
    rw [← hswap, hzero_sum N hN2]
  have hsplit := hsum_all.sum_add_tsum_compl (s := T)
  rw [htsum_zero] at hsplit
  have hT_sum : (∑ n ∈ T, a.coeff n *
      ∑ j ∈ Finset.range N,
        Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) *
          ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))) = a.coeff 1 * (N : ℂ) := by
    rw [Finset.sum_eq_single (1 : ℤ)]
    · simp
    · intro n hnT hn1
      have hnS : n ∈ S := (Finset.mem_insert.1 hnT).resolve_left hn1
      rw [hinner_eq_zero n hnS hn1, mul_zero]
    · intro h1T; exact absurd (Finset.mem_insert_self 1 S) h1T
  rw [hT_sum] at hsplit
  have heq_neg : a.coeff 1 * (N : ℂ) =
      -(∑' n : {x : ℤ // x ∉ T}, a.coeff n *
        ∑ j ∈ Finset.range N,
          Complex.exp (Complex.I * (((n : ℤ) - 1 : ℤ) : ℂ) *
            ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))) := eq_neg_of_add_eq_zero_left hsplit
  have htail_norm :
      ‖∑' n : {x : ℤ // x ∉ T}, a.coeff n *
        ∑ j ∈ Finset.range N,
          Complex.exp (Complex.I * (((n : ℤ) - 1 : ℤ) : ℂ) *
            ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))‖ ≤
      (N : ℝ) * (∑' n : {x : ℤ // x ∉ T}, ‖a.coeff n‖) := by
    have hs_sub : Summable fun n : {x : ℤ // x ∉ T} ↦ ‖a.coeff n‖ :=
      (summable_norm_coeff a).subtype _
    have hs_norm : Summable fun n : {x : ℤ // x ∉ T} ↦
        ‖a.coeff n *
          ∑ j ∈ Finset.range N,
            Complex.exp (Complex.I * (((n : ℤ) - 1 : ℤ) : ℂ) *
              ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hinner_norm n) (norm_nonneg _))
        (hs_sub.mul_right (N : ℝ))
    calc ‖∑' n : {x : ℤ // x ∉ T}, a.coeff n *
            ∑ j ∈ Finset.range N,
              Complex.exp (Complex.I * (((n : ℤ) - 1 : ℤ) : ℂ) *
                ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))‖
        ≤ ∑' n : {x : ℤ // x ∉ T},
            ‖a.coeff n *
              ∑ j ∈ Finset.range N,
                Complex.exp (Complex.I * (((n : ℤ) - 1 : ℤ) : ℂ) *
                  ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))‖ :=
          norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' n : {x : ℤ // x ∉ T}, ‖a.coeff n‖ * (N : ℝ) :=
          hs_norm.tsum_le_tsum (fun n ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hinner_norm n) (norm_nonneg _))
            (hs_sub.mul_right (N : ℝ))
      _ = (N : ℝ) * ∑' n : {x : ℤ // x ∉ T}, ‖a.coeff n‖ := by
          rw [tsum_mul_right, mul_comm]
  have htail_lt : (∑' n : {x : ℤ // x ∉ T}, ‖a.coeff n‖) < ‖a.coeff 1‖ / 2 := by
    have hT_split :
        ∑ x ∈ T, ‖a.coeff x‖ + ∑' (x : {x : ℤ // x ∉ T}), ‖a.coeff x‖ = ∑' (x : ℤ), ‖a.coeff x‖ :=
      (summable_norm_coeff a).sum_add_tsum_compl (s := T)
    have hdist := hS T hS_sub
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hnorm_lhs : ‖a.coeff 1 * (N : ℂ)‖ = (N : ℝ) * ‖a.coeff 1‖ := by
    rw [norm_mul, Complex.norm_natCast, mul_comm]
  have hineq : (N : ℝ) * ‖a.coeff 1‖ < (N : ℝ) * (‖a.coeff 1‖ / 2) := by
    calc (N : ℝ) * ‖a.coeff 1‖
        = ‖a.coeff 1 * (N : ℂ)‖ := hnorm_lhs.symm
      _ = ‖∑' n : {x : ℤ // x ∉ T}, a.coeff n *
            ∑ j ∈ Finset.range N,
              Complex.exp (Complex.I * (((n : ℤ) - 1 : ℤ) : ℂ) *
                ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : ℂ))‖ := by
          rw [heq_neg, norm_neg]
      _ ≤ (N : ℝ) * ∑' n : {x : ℤ // x ∉ T}, ‖a.coeff n‖ := htail_norm
      _ < (N : ℝ) * (‖a.coeff 1‖ / 2) := mul_lt_mul_of_pos_left htail_lt hNpos
  nlinarith

/-- If `a : WienerPeriodic k` is real-symmetric with nonzero first Fourier coefficient
`a.coeff 1 ≠ 0`, then `evalFourierReal a` is not constant on `ℝ`. -/
theorem not_const_of_coeff_one_ne_zero {k : ℕ} {a : WienerPeriodic k}
    (ha : IsRealSymm a) (h1 : a.coeff 1 ≠ 0) :
    ∃ s₁ s₂ : ℝ, evalFourierReal a s₁ ≠ evalFourierReal a s₂ := by
  obtain ⟨s₁, s₂, hne⟩ := exists_exp_ne_one_of_ne_zero a h1
  refine ⟨s₁, s₂, fun heq ↦ hne ?_⟩
  rw [← ofReal_evalFourierReal ha s₁, ← ofReal_evalFourierReal ha s₂, heq]

end RealSymm

/-! ### Phase-shift operators and Lipschitz continuity under embedding -/

section ShiftOp

private theorem norm_shift_symbol (θ : ℝ) (n : ℤ) :
    ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
  have h : -Complex.I * (n : ℂ) * (θ : ℂ) = (((-(n : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The phase-shift operator `shiftOp k θ : WienerPeriodic k →L[ℂ] WienerPeriodic k` multiplying
the `n`-th Fourier coefficient by `exp (-i n θ)`, corresponding to translation `s ↦ s - θ`. -/
noncomputable def shiftOp (k : ℕ) (θ : ℝ) : WienerPeriodic k →L[ℂ] WienerPeriodic k :=
  weightedMultiplier (fun n : ℤ ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) 1 zero_le_one
    (fun n ↦ by exact (norm_shift_symbol θ n).le)

/-- Coefficient formula for `shiftOp k θ`. -/
@[simp, grind =] theorem coeff_shiftOp (k : ℕ) (θ : ℝ) (a : WienerPeriodic k) (n : ℤ) :
    (shiftOp k θ a).coeff n = Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * a.coeff n :=
  coeff_weightedMultiplier_apply _ _ _ _ a n

/-- `shiftOp k θ` is a linear isometry on `WienerPeriodic k`. -/
@[simp, grind =] theorem norm_shiftOp (k : ℕ) (θ : ℝ) (a : WienerPeriodic k) :
    ‖shiftOp k θ a‖ = ‖a‖ :=
  norm_weightedMultiplier_eq_of_norm_eq_one _ _ _ _ (norm_shift_symbol θ) a

/-- Shifting by `0` is the identity operator. -/
@[simp, grind =] theorem shiftOp_zero (k : ℕ) (a : WienerPeriodic k) :
    shiftOp k 0 a = a := by
  apply ext_coeff; intro n; simp

/-- `shiftOp k θ` preserves the multiplicative identity `1`. -/
@[simp, grind =] theorem shiftOp_one (k : ℕ) (θ : ℝ) :
    shiftOp k θ 1 = 1 := by
  apply ext_coeff; intro n
  rw [coeff_shiftOp]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [coeff_one_of_ne hn, mul_zero]

/-- `shiftOp k θ` is an algebra homomorphism preserving discrete convolution products. -/
@[simp, grind =] theorem shiftOp_mul (k : ℕ) (θ : ℝ) (a b : WienerPeriodic k) :
    shiftOp k θ (a * b) = shiftOp k θ a * shiftOp k θ b :=
  weightedMultiplier_mul_of_isHom _ _ _ _
    (fun n₁ n₂ ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring) a b

/-- `shiftOp k θ` preserves real-symmetry. -/
theorem IsRealSymm.shiftOp {k : ℕ} (θ : ℝ) {a : WienerPeriodic k} (ha : IsRealSymm a) :
    IsRealSymm (shiftOp k θ a) := fun n ↦ by
  rw [coeff_shiftOp, coeff_shiftOp, ha n, star_mul']
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, map_intCast, Complex.conj_ofReal, Int.cast_neg]
  ring

/-- `shiftOp k θ` translates Fourier evaluation by `-θ`:
`evalFourier (shiftOp k θ a) s = evalFourier a (s - θ)`. -/
@[simp, grind =] theorem evalFourier_shiftOp {k : ℕ} (θ : ℝ) (a : WienerPeriodic k) (s : ℝ) :
    evalFourier (shiftOp k θ a) s = evalFourier a (s - θ) := by
  simp only [evalFourier_def, coeff_shiftOp]
  refine tsum_congr fun n ↦ ?_
  rw [mul_comm (Complex.exp _) (a.coeff n), mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- `shiftOp k θ` translates real Fourier evaluation by `-θ`. -/
@[simp, grind =] theorem evalFourierReal_shiftOp {k : ℕ} (θ : ℝ) (a : WienerPeriodic k) (s : ℝ) :
    evalFourierReal (shiftOp k θ a) s = evalFourierReal a (s - θ) := by
  simp [evalFourierReal_def]

/-- `shiftOp` commutes with `embedWiener`. -/
@[simp, grind =] theorem embedWiener_shiftOp (k : ℕ) (θ : ℝ) (a : WienerPeriodic (k + 1)) :
    embedWiener k (shiftOp (k + 1) θ a) = shiftOp k θ (embedWiener k a) := by
  apply ext_coeff; intro n; simp

/-- `shiftOp` composes additively in the phase parameter `θ`. -/
theorem shiftOp_add (k : ℕ) (θ₁ θ₂ : ℝ) (a : WienerPeriodic k) :
    shiftOp k (θ₁ + θ₂) a = shiftOp k θ₁ (shiftOp k θ₂ a) := by
  apply ext_coeff; intro n
  simp only [coeff_shiftOp, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Quantitative Lipschitz estimate for the phase shift on `WienerPeriodic (k + 1)` embedded into
`WienerPeriodic k`:
`‖shiftOp k θ₁ (embedWiener k a) - shiftOp k θ₂ (embedWiener k a)‖ ≤ |θ₁ - θ₂| * ‖a‖`. -/
theorem norm_shiftOp_sub_shiftOp_embedWiener_le (k : ℕ) (θ₁ θ₂ : ℝ)
    (a : WienerPeriodic (k + 1)) :
    ‖shiftOp k θ₁ (embedWiener k a) - shiftOp k θ₂ (embedWiener k a)‖ ≤ |θ₁ - θ₂| * ‖a‖ := by
  have hterm : ∀ n : ℤ,
      ‖(shiftOp k θ₁ (embedWiener k a) - shiftOp k θ₂ (embedWiener k a)).coeff n‖ *
          polyWeight k n ≤
        |θ₁ - θ₂| * (‖a.coeff n‖ * polyWeight (k + 1) n) := by
    intro n
    rw [coeff_sub, coeff_shiftOp, coeff_shiftOp, coeff_embedWiener, ← sub_mul, norm_mul]
    have hdiff :
        Complex.exp (-Complex.I * (n : ℂ) * (θ₁ : ℂ)) -
            Complex.exp (-Complex.I * (n : ℂ) * (θ₂ : ℂ)) =
          Complex.exp (-Complex.I * (n : ℂ) * (θ₂ : ℂ)) *
            (Complex.exp (Complex.I * ((((n : ℝ) * (θ₂ - θ₁)) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hnorm_diff :
        ‖Complex.exp (-Complex.I * (n : ℂ) * (θ₁ : ℂ)) -
            Complex.exp (-Complex.I * (n : ℂ) * (θ₂ : ℂ))‖ ≤
          |(n : ℝ)| * |θ₁ - θ₂| := by
      rw [hdiff, norm_mul, norm_shift_symbol θ₂ n, one_mul]
      calc ‖Complex.exp (Complex.I * ((((n : ℝ) * (θ₂ - θ₁)) : ℝ) : ℂ)) - 1‖
          ≤ ‖(n : ℝ) * (θ₂ - θ₁)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = |(n : ℝ)| * |θ₁ - θ₂| := by
            rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
    have hweight : |(n : ℝ)| * polyWeight k n ≤ polyWeight (k + 1) n := by
      rw [polyWeight_def, polyWeight_def, pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith)
        (pow_nonneg (by linarith [abs_nonneg (n : ℝ)]) k)
    calc ‖Complex.exp (-Complex.I * (n : ℂ) * (θ₁ : ℂ)) -
            Complex.exp (-Complex.I * (n : ℂ) * (θ₂ : ℂ))‖ * ‖a.coeff n‖ * polyWeight k n
        ≤ (|(n : ℝ)| * |θ₁ - θ₂|) * ‖a.coeff n‖ * polyWeight k n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg _)) (polyWeight_pos k n).le
      _ = |θ₁ - θ₂| * (‖a.coeff n‖ * (|(n : ℝ)| * polyWeight k n)) := by ring
      _ ≤ |θ₁ - θ₂| * (‖a.coeff n‖ * polyWeight (k + 1) n) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hweight (norm_nonneg _)) (abs_nonneg _)
  exact hasSum_le hterm (hasSum_norm _) ((hasSum_norm a).mul_left |θ₁ - θ₂|)

end ShiftOp

/-! ### Neumann series inversion in `WienerPeriodic k` -/

section NeumannInv

/-- The formal Neumann series `∑' m : ℕ, (-h) ^ m` inverting `1 + h` when `‖h‖ < 1`. -/
noncomputable def neumannInv {k : ℕ} (h : WienerPeriodic k) : WienerPeriodic k :=
  ∑' m : ℕ, (-h) ^ m

/-- Definitional equation for `neumannInv`. -/
theorem neumannInv_def {k : ℕ} (h : WienerPeriodic k) :
    neumannInv h = ∑' m : ℕ, (-h) ^ m := (rfl)

/-- For `‖h‖ < 1`, the Neumann series `m ↦ (-h) ^ m` is summable in `WienerPeriodic k`. -/
theorem summable_neg_pow_of_norm_lt_one {k : ℕ} {h : WienerPeriodic k} (hh : ‖h‖ < 1) :
    Summable fun m : ℕ ↦ (-h) ^ m :=
  summable_geometric_of_norm_lt_one (by rwa [norm_neg])

/-- For `‖h‖ < 1`, `(1 + h) * neumannInv h = 1`. -/
theorem one_add_mul_neumannInv {k : ℕ} {h : WienerPeriodic k} (hh : ‖h‖ < 1) :
    (1 + h) * neumannInv h = 1 := by
  have h1 : 1 - (-h) = 1 + h := sub_neg_eq_add 1 h
  rw [neumannInv_def, ← h1]
  exact mul_neg_geom_series (-h) (by rwa [norm_neg])

/-- For `‖h‖ < 1`, `neumannInv h * (1 + h) = 1`. -/
theorem neumannInv_mul_one_add {k : ℕ} {h : WienerPeriodic k} (hh : ‖h‖ < 1) :
    neumannInv h * (1 + h) = 1 := by
  rw [mul_comm]; exact one_add_mul_neumannInv hh

/-- Quadratic remainder identity: for `‖h‖ < 1`,
`neumannInv h - (1 - h) = h ^ 2 * neumannInv h`. -/
theorem neumannInv_sub_one_add_eq {k : ℕ} {h : WienerPeriodic k} (hh : ‖h‖ < 1) :
    neumannInv h - (1 - h) = h ^ 2 * neumannInv h := by
  have hinv := one_add_mul_neumannInv hh
  have h1 : (1 + h) * (neumannInv h - (1 - h)) = h ^ 2 := by
    calc (1 + h) * (neumannInv h - (1 - h))
        = (1 + h) * neumannInv h - (1 + h) * (1 - h) := mul_sub _ _ _
      _ = 1 - (1 - h ^ 2) := by rw [hinv]; ring
      _ = h ^ 2 := by ring
  calc neumannInv h - (1 - h)
      = 1 * (neumannInv h - (1 - h)) := (one_mul _).symm
    _ = (neumannInv h * (1 + h)) * (neumannInv h - (1 - h)) := by
        rw [neumannInv_mul_one_add hh]
    _ = neumannInv h * ((1 + h) * (neumannInv h - (1 - h))) := mul_assoc _ _ _
    _ = neumannInv h * h ^ 2 := by rw [h1]
    _ = h ^ 2 * neumannInv h := mul_comm _ _

/-- Norm bound `‖neumannInv h‖ ≤ (1 - ‖h‖)⁻¹` for `‖h‖ < 1`. -/
theorem norm_neumannInv_le {k : ℕ} {h : WienerPeriodic k} (hh : ‖h‖ < 1) :
    ‖neumannInv h‖ ≤ (1 - ‖h‖)⁻¹ := by
  have hbound : ∀ m : ℕ, ‖(-h) ^ m‖ ≤ ‖h‖ ^ m := fun m ↦ by
    simpa only [norm_neg] using norm_pow_le (-h) m
  have hsum : HasSum (fun m : ℕ ↦ ‖h‖ ^ m) (1 - ‖h‖)⁻¹ :=
    hasSum_geometric_of_lt_one (norm_nonneg h) hh
  exact tsum_of_norm_bounded hsum hbound

/-- Quadratic remainder norm bound: for `‖h‖ < 1`,
`‖neumannInv h - (1 - h)‖ ≤ ‖h‖ ^ 2 * (1 - ‖h‖)⁻¹`. -/
theorem norm_neumannInv_sub_one_add_le {k : ℕ} {h : WienerPeriodic k} (hh : ‖h‖ < 1) :
    ‖neumannInv h - (1 - h)‖ ≤ ‖h‖ ^ 2 * (1 - ‖h‖)⁻¹ := by
  rw [neumannInv_sub_one_add_eq hh]
  calc ‖h ^ 2 * neumannInv h‖
      ≤ ‖h ^ 2‖ * ‖neumannInv h‖ := _root_.norm_mul_le _ _
    _ ≤ ‖h‖ ^ 2 * (1 - ‖h‖)⁻¹ :=
        mul_le_mul (norm_pow_le h 2) (norm_neumannInv_le hh) (norm_nonneg _) (sq_nonneg _)

/-- Algebraic resolvent identity for `neumannInv`: for `‖h₁‖ < 1` and `‖h₂‖ < 1`,
`neumannInv h₁ - neumannInv h₂ = -(neumannInv h₁ * (h₁ - h₂) * neumannInv h₂)`. -/
theorem neumannInv_sub_neumannInv {k : ℕ} {h₁ h₂ : WienerPeriodic k}
    (hh₁ : ‖h₁‖ < 1) (hh₂ : ‖h₂‖ < 1) :
    neumannInv h₁ - neumannInv h₂ = -(neumannInv h₁ * (h₁ - h₂) * neumannInv h₂) := by
  have h1 := one_add_mul_neumannInv hh₁
  have h2 := one_add_mul_neumannInv hh₂
  have hstep : neumannInv h₁ * (1 + h₂) * neumannInv h₂ = neumannInv h₁ := by
    rw [mul_assoc, h2, mul_one]
  have hstep2 : neumannInv h₁ * (1 + h₁) * neumannInv h₂ = neumannInv h₂ := by
    rw [neumannInv_mul_one_add hh₁, one_mul]
  calc neumannInv h₁ - neumannInv h₂
      = neumannInv h₁ * (1 + h₂) * neumannInv h₂ -
          neumannInv h₁ * (1 + h₁) * neumannInv h₂ := by rw [hstep, hstep2]
    _ = -(neumannInv h₁ * (h₁ - h₂) * neumannInv h₂) := by ring

/-- Lipschitz bound for `neumannInv` on the closed ball of radius `r < 1`:
`‖neumannInv h₁ - neumannInv h₂‖ ≤ (1 - r)⁻¹ ^ 2 * ‖h₁ - h₂‖`. -/
theorem norm_neumannInv_sub_neumannInv_le {k : ℕ} {h₁ h₂ : WienerPeriodic k} {r : ℝ}
    (hr : r < 1) (hh₁ : ‖h₁‖ ≤ r) (hh₂ : ‖h₂‖ ≤ r) :
    ‖neumannInv h₁ - neumannInv h₂‖ ≤ (1 - r)⁻¹ ^ 2 * ‖h₁ - h₂‖ := by
  have h1lt : ‖h₁‖ < 1 := lt_of_le_of_lt hh₁ hr
  have h2lt : ‖h₂‖ < 1 := lt_of_le_of_lt hh₂ hr
  have h1r : 0 < 1 - r := sub_pos.2 hr
  have hinv1 : ‖neumannInv h₁‖ ≤ (1 - r)⁻¹ :=
    (norm_neumannInv_le h1lt).trans (inv_anti₀ h1r (by linarith))
  have hinv2 : ‖neumannInv h₂‖ ≤ (1 - r)⁻¹ :=
    (norm_neumannInv_le h2lt).trans (inv_anti₀ h1r (by linarith))
  rw [neumannInv_sub_neumannInv h1lt h2lt, norm_neg]
  calc ‖neumannInv h₁ * (h₁ - h₂) * neumannInv h₂‖
      ≤ ‖neumannInv h₁ * (h₁ - h₂)‖ * ‖neumannInv h₂‖ := _root_.norm_mul_le _ _
    _ ≤ (‖neumannInv h₁‖ * ‖h₁ - h₂‖) * ‖neumannInv h₂‖ :=
        mul_le_mul_of_nonneg_right (_root_.norm_mul_le _ _) (norm_nonneg _)
    _ = (‖neumannInv h₁‖ * ‖neumannInv h₂‖) * ‖h₁ - h₂‖ := by ring
    _ ≤ ((1 - r)⁻¹ * (1 - r)⁻¹) * ‖h₁ - h₂‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hinv1 hinv2 (norm_nonneg _) (inv_nonneg.2 h1r.le)) (norm_nonneg _)
    _ = (1 - r)⁻¹ ^ 2 * ‖h₁ - h₂‖ := by rw [sq]

/-- Lipschitz bound for the quadratic Neumann remainder `h ↦ neumannInv h - (1 - h)` on the closed
ball of radius `r < 1`:
`‖(neumannInv h₁ - (1 - h₁)) - (neumannInv h₂ - (1 - h₂))‖ ≤`
`(r * (2 - r) / (1 - r) ^ 2) * ‖h₁ - h₂‖`. -/
theorem norm_neumannInv_rem_sub_le {k : ℕ} {h₁ h₂ : WienerPeriodic k} {r : ℝ}
    (hr : r < 1) (hh₁ : ‖h₁‖ ≤ r) (hh₂ : ‖h₂‖ ≤ r) :
    ‖(neumannInv h₁ - (1 - h₁)) - (neumannInv h₂ - (1 - h₂))‖ ≤
      (r * (2 - r) / (1 - r) ^ 2) * ‖h₁ - h₂‖ := by
  have h1lt : ‖h₁‖ < 1 := lt_of_le_of_lt hh₁ hr
  have h2lt : ‖h₂‖ < 1 := lt_of_le_of_lt hh₂ hr
  have h1r : 0 < 1 - r := sub_pos.2 hr
  have hr0 : 0 ≤ r := le_trans (norm_nonneg h₁) hh₁
  have hinv1 : ‖neumannInv h₁‖ ≤ (1 - r)⁻¹ :=
    (norm_neumannInv_le h1lt).trans (inv_anti₀ h1r (by linarith))
  have hinv2 : ‖neumannInv h₂‖ ≤ (1 - r)⁻¹ :=
    (norm_neumannInv_le h2lt).trans (inv_anti₀ h1r (by linarith))
  have hident :
      (neumannInv h₁ - (1 - h₁)) - (neumannInv h₂ - (1 - h₂)) =
        (h₁ - h₂) * ((h₁ + h₂) * neumannInv h₁ - h₂ ^ 2 * (neumannInv h₁ * neumannInv h₂)) := by
    rw [neumannInv_sub_one_add_eq h1lt, neumannInv_sub_one_add_eq h2lt]
    have hdiff := neumannInv_sub_neumannInv h1lt h2lt
    calc h₁ ^ 2 * neumannInv h₁ - h₂ ^ 2 * neumannInv h₂
        = (h₁ ^ 2 - h₂ ^ 2) * neumannInv h₁ + h₂ ^ 2 * (neumannInv h₁ - neumannInv h₂) := by ring
      _ = (h₁ - h₂) * (h₁ + h₂) * neumannInv h₁ +
            h₂ ^ 2 * (-(neumannInv h₁ * (h₁ - h₂) * neumannInv h₂)) := by rw [hdiff]; ring
      _ = (h₁ - h₂) * ((h₁ + h₂) * neumannInv h₁ - h₂ ^ 2 * (neumannInv h₁ * neumannInv h₂)) := by
          ring
  rw [hident]
  have h1_bound : ‖(h₁ + h₂) * neumannInv h₁‖ ≤ (2 * r) * (1 - r)⁻¹ := by
    calc ‖(h₁ + h₂) * neumannInv h₁‖
        ≤ ‖h₁ + h₂‖ * ‖neumannInv h₁‖ := _root_.norm_mul_le _ _
      _ ≤ (‖h₁‖ + ‖h₂‖) * (1 - r)⁻¹ :=
          mul_le_mul (norm_add_le h₁ h₂) hinv1 (norm_nonneg _) (by positivity)
      _ ≤ (r + r) * (1 - r)⁻¹ :=
          mul_le_mul_of_nonneg_right (add_le_add hh₁ hh₂) (inv_nonneg.2 h1r.le)
      _ = (2 * r) * (1 - r)⁻¹ := by ring
  have h2_bound : ‖h₂ ^ 2 * (neumannInv h₁ * neumannInv h₂)‖ ≤ r ^ 2 * (1 - r)⁻¹ ^ 2 := by
    calc ‖h₂ ^ 2 * (neumannInv h₁ * neumannInv h₂)‖
        ≤ ‖h₂ ^ 2‖ * ‖neumannInv h₁ * neumannInv h₂‖ := _root_.norm_mul_le _ _
      _ ≤ (‖h₂‖ ^ 2) * (‖neumannInv h₁‖ * ‖neumannInv h₂‖) :=
          mul_le_mul (norm_pow_le h₂ 2) (_root_.norm_mul_le _ _) (norm_nonneg _) (sq_nonneg _)
      _ ≤ (r ^ 2) * ((1 - r)⁻¹ * (1 - r)⁻¹) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hh₂ 2)
            (mul_le_mul hinv1 hinv2 (norm_nonneg _) (inv_nonneg.2 h1r.le))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg r)
      _ = r ^ 2 * (1 - r)⁻¹ ^ 2 := by ring
  have hsum_eq : (2 * r) * (1 - r)⁻¹ + r ^ 2 * (1 - r)⁻¹ ^ 2 = r * (2 - r) / (1 - r) ^ 2 := by
    have hne : 1 - r ≠ 0 := h1r.ne'
    field_simp [hne]; ring
  calc ‖(h₁ - h₂) * ((h₁ + h₂) * neumannInv h₁ - h₂ ^ 2 * (neumannInv h₁ * neumannInv h₂))‖
      ≤ ‖h₁ - h₂‖ * ‖(h₁ + h₂) * neumannInv h₁ - h₂ ^ 2 * (neumannInv h₁ * neumannInv h₂)‖ :=
        _root_.norm_mul_le _ _
    _ ≤ ‖h₁ - h₂‖ * (‖(h₁ + h₂) * neumannInv h₁‖ + ‖h₂ ^ 2 * (neumannInv h₁ * neumannInv h₂)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ ‖h₁ - h₂‖ * ((2 * r) * (1 - r)⁻¹ + r ^ 2 * (1 - r)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h1_bound h2_bound) (norm_nonneg _)
    _ = (r * (2 - r) / (1 - r) ^ 2) * ‖h₁ - h₂‖ := by rw [hsum_eq, mul_comm]

/-- `neumannInv h` preserves real-symmetry whenever `‖h‖ < 1`. -/
theorem IsRealSymm.neumannInv {k : ℕ} {h : WienerPeriodic k} (hh : ‖h‖ < 1)
    (hreal : IsRealSymm h) : IsRealSymm (neumannInv h) :=
  isRealSymm_tsum (summable_neg_pow_of_norm_lt_one hh) fun m ↦ hreal.neg.pow m

/-- Fourier evaluation of `neumannInv h` equals `(1 + evalFourier h s)⁻¹` when `‖h‖ < 1`. -/
theorem evalFourier_neumannInv {k : ℕ} {h : WienerPeriodic k} (hh : ‖h‖ < 1) (s : ℝ) :
    evalFourier (neumannInv h) s = (1 + evalFourier h s)⁻¹ := by
  have h1 : (1 + evalFourier h s) * evalFourier (neumannInv h) s = 1 := by
    rw [← evalFourier_one (k := k) s, ← evalFourier_add, ← evalFourier_mul,
      one_add_mul_neumannInv hh, evalFourier_one]
  have hne : 1 + evalFourier h s ≠ 0 := left_ne_zero_of_mul_eq_one h1
  exact eq_inv_of_mul_eq_one_right h1

/-- Real Fourier evaluation of `neumannInv h` equals `(1 + evalFourierReal h s)⁻¹` for
real-symmetric `h` with `‖h‖ < 1`. -/
theorem evalFourierReal_neumannInv {k : ℕ} {h : WienerPeriodic k} (hh : ‖h‖ < 1)
    (hreal : IsRealSymm h) (s : ℝ) :
    evalFourierReal (neumannInv h) s = (1 + evalFourierReal h s)⁻¹ := by
  have hC := evalFourier_neumannInv hh s
  rw [← ofReal_evalFourierReal (hreal.neumannInv hh) s, ← ofReal_evalFourierReal hreal s] at hC
  have hcast : ((evalFourierReal (neumannInv h) s : ℝ) : ℂ) =
      (((1 + evalFourierReal h s)⁻¹ : ℝ) : ℂ) := by
    simpa [Complex.ofReal_inv] using hC
  exact Complex.ofReal_injective hcast

/-- `embedWiener k` commutes with `neumannInv` when `‖h‖ < 1`. -/
theorem embedWiener_neumannInv {k : ℕ} {h : WienerPeriodic (k + 1)} (hh : ‖h‖ < 1) :
    embedWiener k (neumannInv h) = neumannInv (embedWiener k h) := by
  rw [neumannInv_def, neumannInv_def, (embedWiener k).map_tsum (summable_neg_pow_of_norm_lt_one hh)]
  refine tsum_congr fun m ↦ ?_
  rw [embedWiener_pow, map_neg]

end NeumannInv

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- The cosine element `single 1 (1 / 2) + single (-1) (1 / 2)` in `WienerPeriodic 2`. -/
noncomputable def cosWitness : WienerPeriodic 2 :=
  single (ω := polyWeight 2) (1 : ℤ) (1 / 2 : ℂ) +
    single (ω := polyWeight 2) (-1 : ℤ) (1 / 2 : ℂ)

/-- Definitional equation for `cosWitness`. -/
theorem cosWitness_def :
    cosWitness = single (ω := polyWeight 2) (1 : ℤ) (1 / 2 : ℂ) +
      single (ω := polyWeight 2) (-1 : ℤ) (1 / 2 : ℂ) := (rfl)

/-- Positive witness in `WienerPeriodic 2`: `cosWitness` is real-symmetric, has norm `4`,
evaluates to `Real.cos`, is non-constant, and `neumannInv ((1 / 8 : ℂ) • cosWitness)`
evaluates to `(1 + (1 / 8) * Real.cos s)⁻¹` (with `‖(1 / 8 : ℂ) • cosWitness‖ = 1 / 2 < 1`). -/
theorem witness_cosWitness_properties :
    IsRealSymm cosWitness ∧
      ‖cosWitness‖ = 4 ∧
      (∀ s : ℝ, evalFourierReal cosWitness s = Real.cos s) ∧
      (∃ s₁ s₂ : ℝ, evalFourierReal cosWitness s₁ ≠ evalFourierReal cosWitness s₂) ∧
      (∀ s : ℝ,
        evalFourierReal (neumannInv ((1 / 8 : ℂ) • cosWitness)) s =
          (1 + (1 / 8 : ℝ) * Real.cos s)⁻¹) := by
  have hsymm : IsRealSymm cosWitness := fun n ↦ by
    rw [cosWitness_def, coeff_add, coeff_add]
    by_cases h1 : n = 1
    · subst h1
      have hne1 : (-1 : ℤ) ≠ 1 := by decide
      rw [coeff_single_of_ne _ hne1, coeff_single_self, coeff_single_self,
        coeff_single_of_ne _ hne1.symm]
      simp
    · by_cases hm1 : n = -1
      · subst hm1
        have hne1 : (1 : ℤ) ≠ -1 := by decide
        rw [neg_neg, coeff_single_self, coeff_single_of_ne _ hne1,
          coeff_single_of_ne _ hne1.symm, coeff_single_self]
        simp
      · have hneg1 : -n ≠ 1 := fun h ↦ hm1 (by omega)
        have hnegm1 : -n ≠ -1 := fun h ↦ h1 (by omega)
        rw [coeff_single_of_ne _ hneg1, coeff_single_of_ne _ hnegm1,
          coeff_single_of_ne _ h1, coeff_single_of_ne _ hm1]
        simp
  have hnorm : ‖cosWitness‖ = 4 := by
    rw [cosWitness_def, norm_single_add_single_of_ne (by decide : (1 : ℤ) ≠ -1)]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hw1 : polyWeight 2 (1 : ℤ) = 4 := by simp [polyWeight_def]; norm_num
    have hwm1 : polyWeight 2 (-1 : ℤ) = 4 := by simp [polyWeight_def]; norm_num
    rw [hhalf, hw1, hwm1]; norm_num
  have heval : ∀ s : ℝ, evalFourierReal cosWitness s = Real.cos s := fun s ↦ by
    rw [evalFourierReal_def, cosWitness_def, evalFourier_add, evalFourier_single,
      evalFourier_single]
    have hcos : (1 / 2 : ℂ) * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (s : ℂ)) +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (s : ℂ)) =
        (Real.cos s : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast
      have h1 : Complex.I * (1 : ℂ) * (s : ℂ) = (s : ℂ) * Complex.I := by ring
      have h2 : Complex.I * (-1 : ℂ) * (s : ℂ) = -(s : ℂ) * Complex.I := by ring
      rw [h1, h2]
      ring
    rw [hcos, Complex.ofReal_re]
  have hc1 : cosWitness.coeff 1 ≠ 0 := by
    rw [cosWitness_def, coeff_add, coeff_single_self,
      coeff_single_of_ne _ (by decide : (1 : ℤ) ≠ -1), add_zero]
    norm_num
  have hnc : ∃ s₁ s₂ : ℝ, evalFourierReal cosWitness s₁ ≠ evalFourierReal cosWitness s₂ :=
    not_const_of_coeff_one_ne_zero hsymm hc1
  have hsmall : ‖(1 / 8 : ℂ) • cosWitness‖ < 1 := by
    rw [norm_smul, hnorm]
    norm_num
  have hsymm_s : IsRealSymm ((1 / 8 : ℂ) • cosWitness) := by
    have : ((1 / 8 : ℂ) • cosWitness) = (((1 / 8 : ℝ) : ℂ) • cosWitness) := by push_cast; rfl
    rw [this]
    exact hsymm.smul_real (1 / 8 : ℝ)
  have hneum : ∀ s : ℝ,
      evalFourierReal (neumannInv ((1 / 8 : ℂ) • cosWitness)) s =
        (1 + (1 / 8 : ℝ) * Real.cos s)⁻¹ := fun s ↦ by
    rw [evalFourierReal_neumannInv hsmall hsymm_s s]
    have : ((1 / 8 : ℂ) • cosWitness) = (((1 / 8 : ℝ) : ℂ) • cosWitness) := by push_cast; rfl
    rw [this, evalFourierReal_smul_real, heval s]
  exact ⟨hsymm, hnorm, heval, hnc, hneum⟩

/-- Sharpness witness for `IsRealSymm`: the single mode `single 1 1` in `WienerPeriodic 0` fails
`IsRealSymm` and has `(evalFourier (single 1 1) (Real.pi / 2)).im = 1 ≠ 0`. -/
theorem witness_single_one_not_isRealSymm :
    let a : WienerPeriodic 0 := single (ω := polyWeight 0) (1 : ℤ) (1 : ℂ)
    ¬ IsRealSymm a ∧
      (evalFourier a (Real.pi / 2)).im = 1 ∧
      (evalFourier a (Real.pi / 2)).im ≠ 0 := by
  intro a
  have hnot : ¬ IsRealSymm a := by
    intro h
    have h1 := h 1
    simp only [a, coeff_single_self, coeff_single_of_ne _ (by decide : (-1 : ℤ) ≠ 1),
      star_one] at h1
    exact zero_ne_one h1
  have him : (evalFourier a (Real.pi / 2)).im = 1 := by
    simp only [a, evalFourier_single, Int.cast_one, mul_one, one_mul]
    have harg : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I, Complex.I_im]
  exact ⟨hnot, him, by rw [him]; exact one_ne_zero⟩

end Witnesses

end ODE
