/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.CosineSeries
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Orthonormal Fourier Cosine Basis and $H^2$ Neumann Spectral Analysis on an Interval

On a bounded open interval `(a, b)` with `a < b`, the $L^2(a, b)$-normalized Neumann cosine modes
are
* `e₀(x) = (b - a)^{-1/2}` (`n = 0`, eigenvalue `λ₀² = 0`),
* `eₙ(x) = √(2 / (b - a)) * cos (n π (x - a) / (b - a))` (`n ≥ 1`,
  eigenvalue `λₙ² = (n π / (b - a))²`).

Building on `TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero` (completeness) and
`TauCeti.Wkp.derivIntervalRepresentativeL` ($H^2(a, b)$ first-derivative traces), this module
constructs the canonical `HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b)))`, establishes
smoothness, Neumann boundary conditions, biharmonic eigenfunction equations, $H^2(a, b)$
integration by parts, and spectral Parseval identities for the second derivative.

## Main declarations

* `FourierSeries.intervalCosineWaveNumber`: wave number `λₙ = n π / (b - a)`.
* `FourierSeries.intervalCosineMode`, `FourierSeries.intervalCosineModeLp`: pointwise and `L²(a, b)`
  cosine modes with smoothness, uniform bound, derivative identities, and homogeneous Neumann
  boundary values.
* `FourierSeries.intervalCosineBasis`: canonical
  `HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b)))` with exact integral coordinate and
  Parseval formulas.
* `FourierSeries.integral_iteratedGradient_mul_intervalCosineMode_eq` and
  `FourierSeries.integral_iteratedGradient_mul_intervalCosineMode_of_neumann`: weak integration by
  parts pairing `u''` against `eₙ` on `H²(a, b)`, with exact endpoint `u'` trace boundary terms.
* `FourierSeries.hasSum_waveNumber_four_mul_repr_sq_of_neumann`: spectral Parseval identity
  `∫ x in a..b, (u'' x)^2 = ∑' n, λₙ^4 * ⟪u, eₙ⟫^2` under homogeneous Neumann boundary conditions.
* `FourierSeries.intervalCosine_neumann_witness` and
  `FourierSeries.intervalCosine_non_neumann_boundary_witness`: nontrivial `H²(0, π)` witnesses
  separating homogeneous Neumann functions (`cos x`) from functions with nonvanishing boundary
  derivative traces (`x`).

## References

* Giuseppe Maria Coclite, Giuseppe Fanizza, Francesco Maddalena, *Regularity and energy transfer
  for a nonlinear beam equation*, arXiv:2011.05246 (2020) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter intervalIntegral TauCeti
open scoped Real Interval RealInnerProductSpace ContDiff

namespace FourierSeries

section WaveNumberAndModes

variable {a b : ℝ}

/-- The `n`-th Neumann wave number `λₙ = n π / (b - a)` on the interval `(a, b)`. -/
def intervalCosineWaveNumber (a b : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * π / (b - a)

/-- Definitional formula for `FourierSeries.intervalCosineWaveNumber`. -/
theorem intervalCosineWaveNumber_def (a b : ℝ) (n : ℕ) :
    intervalCosineWaveNumber a b n = (n : ℝ) * π / (b - a) := (rfl)

@[simp, grind =]
theorem intervalCosineWaveNumber_zero (a b : ℝ) :
    intervalCosineWaveNumber a b 0 = 0 := by
  simp [intervalCosineWaveNumber_def]

/-- Nonnegativity of `intervalCosineWaveNumber a b n` when `a < b`. -/
theorem intervalCosineWaveNumber_nonneg (hab : a < b) (n : ℕ) :
    0 ≤ intervalCosineWaveNumber a b n := by
  rw [intervalCosineWaveNumber_def]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le) (sub_pos.mpr hab).le

/-- Strict positivity of `intervalCosineWaveNumber a b n` for `a < b` and `0 < n`. -/
theorem intervalCosineWaveNumber_pos (hab : a < b) {n : ℕ} (hn : 0 < n) :
    0 < intervalCosineWaveNumber a b n := by
  rw [intervalCosineWaveNumber_def]
  exact div_pos (mul_pos (Nat.cast_pos.mpr hn) Real.pi_pos) (sub_pos.mpr hab)

/-- Strict monotonicity of `intervalCosineWaveNumber a b` when `a < b`. -/
theorem intervalCosineWaveNumber_strictMono (hab : a < b) :
    StrictMono (intervalCosineWaveNumber a b) := fun m n hmn ↦ by
  rw [intervalCosineWaveNumber_def, intervalCosineWaveNumber_def]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) Real.pi_pos) (sub_pos.mpr hab)

/-- The `n`-th `L^2(a, b)`-normalized Neumann cosine mode on `(a, b)`:
`(b - a)^{-1/2}` for `n = 0` and `√(2 / (b - a)) * cos (n π (x - a) / (b - a))` for `n ≥ 1`. -/
def intervalCosineMode (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then 1 / Real.sqrt (b - a)
  else Real.sqrt (2 / (b - a)) * Real.cos (intervalCosineWaveNumber a b n * (x - a))

/-- Definitional formula for `FourierSeries.intervalCosineMode`. -/
theorem intervalCosineMode_def (a b : ℝ) (n : ℕ) (x : ℝ) :
    intervalCosineMode a b n x =
      if n = 0 then 1 / Real.sqrt (b - a)
      else Real.sqrt (2 / (b - a)) * Real.cos (intervalCosineWaveNumber a b n * (x - a)) :=
  (rfl)

@[simp, grind =]
theorem intervalCosineMode_zero (a b x : ℝ) :
    intervalCosineMode a b 0 x = 1 / Real.sqrt (b - a) := by
  simp [intervalCosineMode_def]

/-- Evaluation of `intervalCosineMode` at positive mode indices `n ≠ 0`. -/
theorem intervalCosineMode_ne_zero {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    intervalCosineMode a b n x =
      Real.sqrt (2 / (b - a)) * Real.cos (intervalCosineWaveNumber a b n * (x - a)) := by
  simp [intervalCosineMode_def, hn]

/-- Evaluation of `intervalCosineMode` at successor indices `n + 1`. -/
theorem intervalCosineMode_succ (a b : ℝ) (n : ℕ) (x : ℝ) :
    intervalCosineMode a b (n + 1) x =
      Real.sqrt (2 / (b - a)) * Real.cos (intervalCosineWaveNumber a b (n + 1) * (x - a)) :=
  intervalCosineMode_ne_zero n.succ_ne_zero x

/-- Endpoint value of `intervalCosineMode a b n` at `x = a`. -/
@[simp, grind =]
theorem intervalCosineMode_left (a b : ℝ) (n : ℕ) :
    intervalCosineMode a b n a =
      if n = 0 then 1 / Real.sqrt (b - a) else Real.sqrt (2 / (b - a)) := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp [intervalCosineMode_def, hn]

/-- Endpoint value of `intervalCosineMode a b n` at `x = b` when `a ≠ b`. -/
theorem intervalCosineMode_right (hab : a ≠ b) (n : ℕ) :
    intervalCosineMode a b n b =
      if n = 0 then 1 / Real.sqrt (b - a) else Real.sqrt (2 / (b - a)) * (-1 : ℝ) ^ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have harg : intervalCosineWaveNumber a b n * (b - a) = (n : ℝ) * π := by
      rw [intervalCosineWaveNumber_def, div_mul_cancel₀ _ hba]
    simp [intervalCosineMode_def, hn, harg, Real.cos_nat_mul_pi]

/-- Every `intervalCosineMode a b n` is `C^k` smooth on `ℝ` for every `k : ℕ∞ω`. -/
theorem contDiff_intervalCosineMode (a b : ℝ) (n : ℕ) {k : ℕ∞ω} :
    ContDiff ℝ k (intervalCosineMode a b n) := by
  by_cases hn : n = 0
  · subst hn
    have hfn : intervalCosineMode a b 0 = fun _ ↦ 1 / Real.sqrt (b - a) := by
      ext x; simp
    rw [hfn]
    exact contDiff_const
  · have hfn : intervalCosineMode a b n = fun x ↦
        Real.sqrt (2 / (b - a)) * Real.cos (intervalCosineWaveNumber a b n * (x - a)) := by
      ext x; exact intervalCosineMode_ne_zero hn x
    rw [hfn]
    fun_prop

/-- Continuity of `intervalCosineMode a b n` on `ℝ`. -/
theorem continuous_intervalCosineMode (a b : ℝ) (n : ℕ) :
    Continuous (intervalCosineMode a b n) :=
  (contDiff_intervalCosineMode a b n (k := 0)).continuous

/-- Explicit `HasDerivAt` formula for `intervalCosineMode a b n`. -/
theorem hasDerivAt_intervalCosineMode (a b : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (intervalCosineMode a b n)
      (-(if n = 0 then 0 else
        Real.sqrt (2 / (b - a)) * intervalCosineWaveNumber a b n *
          Real.sin (intervalCosineWaveNumber a b n * (x - a)))) x := by
  by_cases hn : n = 0
  · subst hn
    have hfn : intervalCosineMode a b 0 = fun _ ↦ 1 / Real.sqrt (b - a) := by
      ext y; simp
    rw [hfn]
    simpa using hasDerivAt_const x (1 / Real.sqrt (b - a))
  · have hfn : intervalCosineMode a b n = fun y ↦
        Real.sqrt (2 / (b - a)) * Real.cos (intervalCosineWaveNumber a b n * (y - a)) := by
      ext y; exact intervalCosineMode_ne_zero hn y
    rw [hfn]
    simp only [hn, ↓reduceIte]
    have harg : HasDerivAt (fun y : ℝ ↦ intervalCosineWaveNumber a b n * (y - a))
        (intervalCosineWaveNumber a b n) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (intervalCosineWaveNumber a b n)
    convert (harg.cos.const_mul (Real.sqrt (2 / (b - a)))) using 1
    ring

/-- Explicit first derivative of `intervalCosineMode a b n`. -/
theorem deriv_intervalCosineMode (a b : ℝ) (n : ℕ) (x : ℝ) :
    deriv (intervalCosineMode a b n) x =
      if n = 0 then 0
      else -(Real.sqrt (2 / (b - a)) * intervalCosineWaveNumber a b n *
        Real.sin (intervalCosineWaveNumber a b n * (x - a))) := by
  rw [(hasDerivAt_intervalCosineMode a b n x).deriv]
  by_cases hn : n = 0 <;> simp [hn]

@[simp, grind =]
theorem deriv_intervalCosineMode_zero (a b x : ℝ) :
    deriv (intervalCosineMode a b 0) x = 0 := by
  simp [deriv_intervalCosineMode]

/-- Homogeneous Neumann boundary condition at the left endpoint `x = a`. -/
@[simp, grind =]
theorem deriv_intervalCosineMode_left (a b : ℝ) (n : ℕ) :
    deriv (intervalCosineMode a b n) a = 0 := by
  by_cases hn : n = 0 <;> simp [deriv_intervalCosineMode, hn]

/-- Homogeneous Neumann boundary condition at the right endpoint `x = b` for `a ≠ b`. -/
@[simp, grind =]
theorem deriv_intervalCosineMode_right (hab : a ≠ b) (n : ℕ) :
    deriv (intervalCosineMode a b n) b = 0 := by
  by_cases hn : n = 0
  · simp [deriv_intervalCosineMode, hn]
  · have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have harg : intervalCosineWaveNumber a b n * (b - a) = (n : ℝ) * π := by
      rw [intervalCosineWaveNumber_def, div_mul_cancel₀ _ hba]
    simp [deriv_intervalCosineMode, hn, harg, Real.sin_nat_mul_pi]

/-- Every `deriv (intervalCosineMode a b n)` is `C^k` smooth on `ℝ` for every `k : ℕ∞ω`. -/
theorem contDiff_deriv_intervalCosineMode (a b : ℝ) (n : ℕ) {k : ℕ∞ω} :
    ContDiff ℝ k (deriv (intervalCosineMode a b n)) := by
  by_cases hn : n = 0
  · subst hn
    have hfn : deriv (intervalCosineMode a b 0) = fun _ ↦ (0 : ℝ) := by
      ext y; exact deriv_intervalCosineMode_zero a b y
    rw [hfn]
    exact contDiff_const
  · have hfn : deriv (intervalCosineMode a b n) = fun y ↦
        -(Real.sqrt (2 / (b - a)) * intervalCosineWaveNumber a b n *
          Real.sin (intervalCosineWaveNumber a b n * (y - a))) := by
      ext y; simp [deriv_intervalCosineMode, hn]
    rw [hfn]
    fun_prop

/-- Eigenfunction identity `-d²/dx² eₙ = λₙ² eₙ` everywhere on `ℝ`. -/
theorem iteratedDeriv_two_intervalCosineMode (a b : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv 2 (intervalCosineMode a b n) x =
      -(intervalCosineWaveNumber a b n ^ 2) * intervalCosineMode a b n x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  by_cases hn : n = 0
  · subst hn
    have hfn : deriv (intervalCosineMode a b 0) = fun _ ↦ (0 : ℝ) := by
      ext y; exact deriv_intervalCosineMode_zero a b y
    rw [hfn, deriv_const, intervalCosineWaveNumber_zero]
    ring
  · have hfn : deriv (intervalCosineMode a b n) = fun y ↦
        -(Real.sqrt (2 / (b - a)) * intervalCosineWaveNumber a b n *
          Real.sin (intervalCosineWaveNumber a b n * (y - a))) := by
      ext y; simp [deriv_intervalCosineMode, hn]
    rw [hfn]
    have harg : HasDerivAt (fun y : ℝ ↦ intervalCosineWaveNumber a b n * (y - a))
        (intervalCosineWaveNumber a b n) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (intervalCosineWaveNumber a b n)
    have hderiv : HasDerivAt
        (fun y : ℝ ↦ -(Real.sqrt (2 / (b - a)) * intervalCosineWaveNumber a b n *
          Real.sin (intervalCosineWaveNumber a b n * (y - a))))
        (-(intervalCosineWaveNumber a b n ^ 2) * intervalCosineMode a b n x) x := by
      convert (harg.sin.const_mul
        (Real.sqrt (2 / (b - a)) * intervalCosineWaveNumber a b n)).neg using 1
      rw [intervalCosineMode_ne_zero hn x]
      ring
    exact hderiv.deriv

/-- Fourth-order eigenfunction identity `d⁴/dx⁴ eₙ = λₙ⁴ eₙ` everywhere on `ℝ`. -/
theorem iteratedDeriv_four_intervalCosineMode (a b : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv 4 (intervalCosineMode a b n) x =
      intervalCosineWaveNumber a b n ^ 4 * intervalCosineMode a b n x := by
  have h2 : iteratedDeriv 2 (intervalCosineMode a b n) =
      fun y ↦ -(intervalCosineWaveNumber a b n ^ 2) * intervalCosineMode a b n y := by
    ext y; exact iteratedDeriv_two_intervalCosineMode a b n y
  have h3 : iteratedDeriv 3 (intervalCosineMode a b n) =
      fun y ↦ -(intervalCosineWaveNumber a b n ^ 2) * deriv (intervalCosineMode a b n) y := by
    ext y
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, h2]
    exact deriv_const_mul _
      ((contDiff_intervalCosineMode a b n (k := 1)).differentiable one_ne_zero y)
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, h3, deriv_const_mul _
    ((contDiff_deriv_intervalCosineMode a b n (k := 1)).differentiable one_ne_zero x)]
  have h2' := iteratedDeriv_two_intervalCosineMode a b n x
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2'
  rw [h2']
  ring

/-- Uniform pointwise supremum bound `|eₙ(x)| ≤ √(2 / (b - a))` for all `n : ℕ` and `x : ℝ`. -/
theorem abs_intervalCosineMode_le (hab : a < b) (n : ℕ) (x : ℝ) :
    |intervalCosineMode a b n x| ≤ Real.sqrt (2 / (b - a)) := by
  have hL : 0 < b - a := sub_pos.mpr hab
  by_cases hn : n = 0
  · subst hn
    rw [intervalCosineMode_zero, abs_of_nonneg (by positivity), one_div,
      ← Real.sqrt_inv (b - a)]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right one_le_two hL.le
  · rw [intervalCosineMode_ne_zero hn, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

end WaveNumberAndModes

section HilbertBasisSection

variable {a b : ℝ}

/-- Helper: interval integral congruence on `a..b` from a.e. equality on `(a, b)`. -/
private lemma intervalIntegral_congr_ae_Ioo (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

/-- Every cosine mode `intervalCosineMode a b n` belongs to `L²(a, b)`. -/
theorem memLp_intervalCosineMode (a b : ℝ) (n : ℕ) :
    MemLp (intervalCosineMode a b n) 2 (volume.restrict (Ioo a b)) :=
  (continuous_intervalCosineMode a b n).continuousOn.memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2

/-- The `n`-th Neumann cosine mode as an element of `L²(a, b)`. -/
def intervalCosineModeLp (a b : ℝ) (n : ℕ) : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
  (memLp_intervalCosineMode a b n).toLp (intervalCosineMode a b n)

/-- Definitional formula for `FourierSeries.intervalCosineModeLp`. -/
theorem intervalCosineModeLp_def (a b : ℝ) (n : ℕ) :
    intervalCosineModeLp a b n =
      (memLp_intervalCosineMode a b n).toLp (intervalCosineMode a b n) := (rfl)

/-- Almost-everywhere pointwise identity for `FourierSeries.intervalCosineModeLp`. -/
theorem coeFn_intervalCosineModeLp (a b : ℝ) (n : ℕ) :
    (intervalCosineModeLp a b n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      intervalCosineMode a b n :=
  (memLp_intervalCosineMode a b n).coeFn_toLp

/-- Inner product in `L²(a, b)` expressed as an interval integral on `a..b`. -/
theorem inner_intervalLp_eq_integral (hab : a ≤ b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ⟪f, g⟫ = ∫ x in a..b, f x * g x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Inner product of any `f ∈ L²(a, b)` with `intervalCosineModeLp a b n` as an interval
integral. -/
theorem inner_intervalCosineModeLp_eq_integral (hab : a ≤ b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) (n : ℕ) :
    ⟪intervalCosineModeLp a b n, f⟫ = ∫ x in a..b, f x * intervalCosineMode a b n x := by
  rw [real_inner_comm, inner_intervalLp_eq_integral hab]
  refine intervalIntegral_congr_ae_Ioo hab ?_
  filter_upwards [coeFn_intervalCosineModeLp a b n] with x hx
  rw [hx]

/-- Exact Kronecker-delta inner products for `intervalCosineModeLp` when `a < b`. -/
theorem inner_intervalCosineModeLp (hab : a < b) (m n : ℕ) :
    ⟪intervalCosineModeLp a b m, intervalCosineModeLp a b n⟫ = if m = n then 1 else 0 := by
  have hL : 0 < b - a := sub_pos.mpr hab
  rw [inner_intervalCosineModeLp_eq_integral hab.le]
  have hae : ∫ x in a..b, (intervalCosineModeLp a b n : ℝ → ℝ) x * intervalCosineMode a b m x =
      ∫ x in a..b, intervalCosineMode a b m x * intervalCosineMode a b n x := by
    refine intervalIntegral_congr_ae_Ioo hab.le ?_
    filter_upwards [coeFn_intervalCosineModeLp a b n] with x hx
    rw [hx, mul_comm]
  rw [hae]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    by_cases hm : m = 0
    · subst hm
      have hconst : ∫ x in a..b, intervalCosineMode a b 0 x * intervalCosineMode a b 0 x =
          (b - a) * (1 / Real.sqrt (b - a)) ^ 2 := by
        simp [intervalCosineMode_zero, sq]
        ring
      rw [hconst, div_pow, one_pow, Real.sq_sqrt hL.le]
      field_simp [hL.ne']
    · have hprod : ∫ x in a..b, intervalCosineMode a b m x * intervalCosineMode a b m x =
          (Real.sqrt (2 / (b - a))) ^ 2 *
            ∫ x in a..b, Real.cos (m * π * (x - a) / (b - a)) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [intervalCosineMode_ne_zero hm, intervalCosineWaveNumber_def, div_mul_eq_mul_div]
        ring
      rw [hprod, integral_cos_sq m]
      simp only [hm, ↓reduceIte, Real.sq_sqrt (by positivity : 0 ≤ 2 / (b - a))]
      field_simp [hL.ne']
  · simp only [hmn, ↓reduceIte]
    have hm_form : ∀ x, intervalCosineMode a b m x =
        (if m = 0 then 1 / Real.sqrt (b - a) else Real.sqrt (2 / (b - a))) *
          Real.cos (m * π * (x - a) / (b - a)) := fun x ↦ by
      by_cases hm : m = 0
      · simp [intervalCosineMode_def, hm]
      · simp [intervalCosineMode_def, intervalCosineWaveNumber_def, hm, div_mul_eq_mul_div]
    have hn_form : ∀ x, intervalCosineMode a b n x =
        (if n = 0 then 1 / Real.sqrt (b - a) else Real.sqrt (2 / (b - a))) *
          Real.cos (n * π * (x - a) / (b - a)) := fun x ↦ by
      by_cases hn : n = 0
      · simp [intervalCosineMode_def, hn]
      · simp [intervalCosineMode_def, intervalCosineWaveNumber_def, hn, div_mul_eq_mul_div]
    have hpull : ∫ x in a..b, intervalCosineMode a b m x * intervalCosineMode a b n x =
        ((if m = 0 then 1 / Real.sqrt (b - a) else Real.sqrt (2 / (b - a))) *
          (if n = 0 then 1 / Real.sqrt (b - a) else Real.sqrt (2 / (b - a)))) *
          ∫ x in a..b,
            Real.cos (m * π * (x - a) / (b - a)) * Real.cos (n * π * (x - a) / (b - a)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [hm_form x, hn_form x]
      ring
    rw [hpull, integral_cos_mul_cos_eq_zero hmn, mul_zero]

/-- Orthonormality of `intervalCosineModeLp a b` in `L²(a, b)` for `a < b`. -/
theorem orthonormal_intervalCosineModeLp (hab : a < b) :
    Orthonormal ℝ (intervalCosineModeLp a b) :=
  orthonormal_iff_ite.mpr (inner_intervalCosineModeLp hab)

/-- Completeness of `intervalCosineModeLp a b` in `L²(a, b)` via
`TauCeti.ae_eq_zero_of_forall_integral_mul_cos_eq_zero`. -/
theorem orthogonal_span_intervalCosineModeLp_eq_bot (hab : a < b) :
    (Submodule.span ℝ (Set.range (intervalCosineModeLp a b)))ᗮ = ⊥ := by
  have hL : 0 < b - a := sub_pos.mpr hab
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hmem : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioc a b)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Lp.memLp f
  have horth : ∀ k : ℕ,
      ∫ x in a..b, (f : ℝ → ℝ) x * Real.cos (k * π * (x - a) / (b - a)) = 0 := by
    intro k
    have h0 : ⟪intervalCosineModeLp a b k, f⟫ = 0 :=
      hf _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [inner_intervalCosineModeLp_eq_integral hab.le] at h0
    by_cases hk : k = 0
    · subst hk
      have hc : ∫ x in a..b, (f : ℝ → ℝ) x * (1 / Real.sqrt (b - a)) =
          (1 / Real.sqrt (b - a)) * ∫ x in a..b, (f : ℝ → ℝ) x := by
        simp [mul_comm]
      simp_rw [intervalCosineMode_zero] at h0
      rw [hc] at h0
      have hpos : (1 / Real.sqrt (b - a)) ≠ 0 := by positivity
      simpa using (mul_eq_zero.mp h0).resolve_left hpos
    · have hfn : (fun x ↦ (f : ℝ → ℝ) x * intervalCosineMode a b k x) =
          fun x ↦ Real.sqrt (2 / (b - a)) *
            ((f : ℝ → ℝ) x * Real.cos (k * π * (x - a) / (b - a))) := by
        ext x
        rw [intervalCosineMode_ne_zero hk, intervalCosineWaveNumber_def, div_mul_eq_mul_div]
        ring
      rw [hfn, intervalIntegral.integral_const_mul] at h0
      have hpos : Real.sqrt (2 / (b - a)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      exact (mul_eq_zero.mp h0).resolve_left hpos
  have hae := ae_eq_zero_of_forall_integral_mul_cos_eq_zero (hmem.integrable one_le_two) horth
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae
  exact Lp.ext (hae.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo a b))).symm)

/-- The canonical Hilbert basis of Fourier cosine modes in `L²(a, b)` for `a < b`. -/
def intervalCosineBasis (hab : a < b) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_intervalCosineModeLp hab)
    (orthogonal_span_intervalCosineModeLp_eq_bot hab)

@[simp, grind =]
theorem intervalCosineBasis_apply (hab : a < b) (n : ℕ) :
    intervalCosineBasis hab n = intervalCosineModeLp a b n :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_intervalCosineModeLp hab)
    (orthogonal_span_intervalCosineModeLp_eq_bot hab)) n

/-- Explicit integral formula for the `n`-th Fourier cosine coordinate of `f ∈ L²(a, b)`. -/
theorem intervalCosineBasis_repr_apply (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) (n : ℕ) :
    (intervalCosineBasis hab).repr f n = ∫ x in a..b, f x * intervalCosineMode a b n x := by
  rw [HilbertBasis.repr_apply_apply, intervalCosineBasis_apply,
    inner_intervalCosineModeLp_eq_integral hab.le]

/-- Norm-squared Parseval identity in `L²(a, b)` with respect to `intervalCosineBasis hab`. -/
theorem hasSum_intervalCosineBasis_repr_sq (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    HasSum (fun n ↦ (intervalCosineBasis hab).repr f n ^ 2) (∫ x in a..b, f x ^ 2) := by
  have hs := (intervalCosineBasis hab).hasSum_inner_mul_inner f f
  have hterm : (fun n ↦ ⟪f, intervalCosineBasis hab n⟫ * ⟪intervalCosineBasis hab n, f⟫) =
      fun n ↦ (intervalCosineBasis hab).repr f n ^ 2 := by
    funext n
    rw [sq]
    congr 1
    · rw [real_inner_comm]
      exact ((intervalCosineBasis hab).repr_apply_apply f n).symm
    · exact ((intervalCosineBasis hab).repr_apply_apply f n).symm
  have hint : ⟪f, f⟫ = ∫ x in a..b, f x ^ 2 := by
    rw [inner_intervalLp_eq_integral hab.le]
    simp_rw [← sq]
  rwa [hterm, hint] at hs

/-- Bilinear Parseval identity in `L²(a, b)` with respect to `intervalCosineBasis hab`. -/
theorem hasSum_intervalCosineBasis_repr_mul (hab : a < b)
    (f g : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    HasSum (fun n ↦ (intervalCosineBasis hab).repr f n * (intervalCosineBasis hab).repr g n)
      (∫ x in a..b, f x * g x) := by
  have hs := (intervalCosineBasis hab).hasSum_inner_mul_inner f g
  have hterm : (fun n ↦ ⟪f, intervalCosineBasis hab n⟫ * ⟪intervalCosineBasis hab n, g⟫) =
      fun n ↦ (intervalCosineBasis hab).repr f n * (intervalCosineBasis hab).repr g n := by
    funext n
    congr 1
    · rw [real_inner_comm]
      exact ((intervalCosineBasis hab).repr_apply_apply f n).symm
    · exact ((intervalCosineBasis hab).repr_apply_apply g n).symm
  rwa [hterm, inner_intervalLp_eq_integral hab.le] at hs

/-- Fourier cosine coordinate of a constant function `c` on `(a, b)`. -/
theorem intervalCosineBasis_repr_const (hab : a < b) (c : ℝ)
    (hc : MemLp (fun _ : ℝ ↦ c) 2 (volume.restrict (Ioo a b))) (n : ℕ) :
    (intervalCosineBasis hab).repr (hc.toLp (fun _ : ℝ ↦ c)) n =
      if n = 0 then c * Real.sqrt (b - a) else 0 := by
  have hL : 0 < b - a := sub_pos.mpr hab
  rw [intervalCosineBasis_repr_apply]
  have hae : ∫ x in a..b, (hc.toLp (fun _ : ℝ ↦ c) : ℝ → ℝ) x * intervalCosineMode a b n x =
      ∫ x in a..b, c * intervalCosineMode a b n x := by
    refine intervalIntegral_congr_ae_Ioo hab.le ?_
    filter_upwards [hc.coeFn_toLp] with x hx
    rw [hx]
  rw [hae, intervalIntegral.integral_const_mul]
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, intervalCosineMode_zero, intervalIntegral.integral_const, smul_eq_mul]
    have hsqrt : (b - a) * (1 / Real.sqrt (b - a)) = Real.sqrt (b - a) := by
      calc (b - a) * (1 / Real.sqrt (b - a))
          = (Real.sqrt (b - a) * Real.sqrt (b - a)) * (1 / Real.sqrt (b - a)) := by
            rw [Real.mul_self_sqrt hL.le]
        _ = Real.sqrt (b - a) := by field_simp [(Real.sqrt_pos.mpr hL).ne']
    rw [hsqrt]
  · simp only [hn, ↓reduceIte]
    have h0 : ∫ x in a..b, intervalCosineMode a b n x = 0 := by
      have hfn : intervalCosineMode a b n = fun x ↦
          Real.sqrt (2 / (b - a)) * Real.cos (n * π * (x - a) / (b - a)) := by
        ext x; rw [intervalCosineMode_ne_zero hn, intervalCosineWaveNumber_def, div_mul_eq_mul_div]
      rw [hfn, intervalIntegral.integral_const_mul]
      have hortho : ∫ x in a..b, Real.cos (n * π * (x - a) / (b - a)) = 0 := by
        simpa using integral_cos_mul_cos_eq_zero (a := a) (b := b) (m := n) (n := 0) hn
      rw [hortho, mul_zero]
    rw [h0, mul_zero]

end HilbertBasisSection

section H2NeumannIBP

variable {a b : ℝ}

/-- Helper: weak integration by parts for `g ∈ W^{1,2}(a, b)` against a `C^1` function `φ`. -/
private lemma integral_w1p_value_mul_deriv_eq (hab : a < b)
    (g : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in a..b, W1p.value g x * deriv φ x =
      φ b * W1p.intervalRepresentativeL hab g ⟨b, right_mem_Icc.2 hab.le⟩ -
        φ a * W1p.intervalRepresentativeL hab g ⟨a, left_mem_Icc.2 hab.le⟩ -
        ∫ x in a..b, W1p.gradient g x * φ x := by
  have : IsFiniteMeasure
      (volume.restrict (({ carrier := Ioo a b, is_open' := isOpen_Ioo } :
        TopologicalSpace.Opens ℝ) : Set ℝ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hw : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (W1p.value g) (W1p.gradient g) 1 := by
    simpa using (W1p.hasWeakFDerivOn g).hasWeakLineDerivOn (1 : ℝ)
  have hgrad_int : IntegrableOn (W1p.gradient g : ℝ → ℝ) (Ioo a b) volume :=
    (Lp.memLp (W1p.gradient g)).integrable one_le_two
  have hv_cont : ContinuousOn
      (fun t ↦ W1p.intervalRepresentativeL hab g (projIcc a b hab.le t)) (Icc a b) :=
    ((W1p.intervalRepresentativeL hab g).continuous.comp continuous_projIcc).continuousOn
  have hibp := hw.integral_deriv_smul_eq_sub hgrad_int hv_cont
    (W1p.value_ae_eq_intervalRepresentativeL hab g) hab.le hφ
  simp only [smul_eq_mul, projIcc_of_mem hab.le (left_mem_Icc.2 hab.le),
    projIcc_of_mem hab.le (right_mem_Icc.2 hab.le)] at hibp
  have hL : ∫ x in a..b, W1p.value g x * deriv φ x =
      ∫ t in a..b, deriv φ t * W1p.intervalRepresentativeL hab g (projIcc a b hab.le t) := by
    refine intervalIntegral_congr_ae_Ioo hab.le ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab g] with x hx
    rw [hx, mul_comm]
  have hR : ∫ x in a..b, W1p.gradient g x * φ x =
      ∫ t in a..b, φ t * W1p.gradient g t := by
    refine intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  rw [hL, hR, hibp]

/-- **General `H²(a, b)` integration by parts against `intervalCosineMode a b n`.**
For every `u ∈ W^{2,2}(a, b)` (without boundary assumptions), pairing the weak second derivative
`u''` against `eₙ` produces exact boundary traces `eₙ(b) u'(b) - eₙ(a) u'(a)` minus `λₙ²` times
the `eₙ`-projection of `u`. -/
theorem integral_iteratedGradient_mul_intervalCosineMode_eq (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2) (n : ℕ) :
    ∫ x in a..b, (Wkp.iteratedGradient 1 u x 1) * intervalCosineMode a b n x =
      intervalCosineMode a b n b *
          Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ -
        intervalCosineMode a b n a *
          Wkp.derivIntervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ -
        intervalCosineWaveNumber a b n ^ 2 *
          ∫ x in a..b, Wkp.value 2 u x * intervalCosineMode a b n x := by
  let u' : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.derivW1pL a b 2 u
  let u₁ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := Wkp.lowerOrder 1 u
  have hφ : ContDiff ℝ 1 (intervalCosineMode a b n) := contDiff_intervalCosineMode a b n
  have hdφ : ContDiff ℝ 1 (deriv (intervalCosineMode a b n)) :=
    contDiff_deriv_intervalCosineMode a b n
  have hibp1 := integral_w1p_value_mul_deriv_eq hab u' hφ
  have hibp2 := integral_w1p_value_mul_deriv_eq hab u₁ hdφ
  have hu'val : ∫ x in a..b, W1p.value u' x * deriv (intervalCosineMode a b n) x =
      ∫ x in a..b, W1p.gradient u₁ x * deriv (intervalCosineMode a b n) x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Wkp.value_derivW1pL]
  have hu'grad : ∫ x in a..b, W1p.gradient u' x * intervalCosineMode a b n x =
      ∫ x in a..b, Wkp.iteratedGradient 1 u x 1 * intervalCosineMode a b n x := by
    refine intervalIntegral_congr_ae_Ioo hab.le ?_
    filter_upwards [Wkp.gradient_derivW1pL_ae u] with x hx
    rw [hx]
  have hu1grad : ∫ x in a..b, W1p.gradient u₁ x * deriv (intervalCosineMode a b n) x =
      intervalCosineWaveNumber a b n ^ 2 *
        ∫ x in a..b, Wkp.value 2 u x * intervalCosineMode a b n x := by
    have hbcL : deriv (intervalCosineMode a b n) a = 0 := deriv_intervalCosineMode_left a b n
    have hbcR : deriv (intervalCosineMode a b n) b = 0 := deriv_intervalCosineMode_right hab.ne n
    rw [hbcL, hbcR, zero_mul, zero_mul, sub_self, zero_sub] at hibp2
    have hdd : (fun x ↦ W1p.value u₁ x * deriv (deriv (intervalCosineMode a b n)) x) =
        fun x ↦ -(intervalCosineWaveNumber a b n ^ 2) *
          (Wkp.value 2 u x * intervalCosineMode a b n x) := by
      ext x
      have h2 := iteratedDeriv_two_intervalCosineMode a b n x
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      rw [h2, Wkp.value_lowerOrder_one u]
      ring
    rw [hdd, intervalIntegral.integral_const_mul] at hibp2
    linarith
  have hu'trL : W1p.intervalRepresentativeL hab u' ⟨a, left_mem_Icc.2 hab.le⟩ =
      Wkp.derivIntervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ := by
    rw [Wkp.derivIntervalRepresentativeL_def]
  have hu'trR : W1p.intervalRepresentativeL hab u' ⟨b, right_mem_Icc.2 hab.le⟩ =
      Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ := by
    rw [Wkp.derivIntervalRepresentativeL_def]
  rw [hu'trL, hu'trR, hu'val, hu'grad] at hibp1
  linarith

/-- **`H²(a, b)` integration by parts under homogeneous Neumann boundary conditions.**
If `u ∈ W^{2,2}(a, b)` satisfies `u'(a) = u'(b) = 0`, then pairing `u''` against `eₙ` multiplies
the Fourier cosine coefficient by `-λₙ²`. -/
theorem integral_iteratedGradient_mul_intervalCosineMode_of_neumann (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (ha : Wkp.derivIntervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hb : Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0) (n : ℕ) :
    ∫ x in a..b, (Wkp.iteratedGradient 1 u x 1) * intervalCosineMode a b n x =
      -(intervalCosineWaveNumber a b n ^ 2) *
        ∫ x in a..b, Wkp.value 2 u x * intervalCosineMode a b n x := by
  have hibp := integral_iteratedGradient_mul_intervalCosineMode_eq hab u n
  rw [ha, hb, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  simpa [neg_mul] using hibp

/-- **Spectral Parseval identity for `u''` in `H²(a, b)` with homogeneous Neumann BCs.**
For `u ∈ W^{2,2}(a, b)` satisfying `u'(a) = u'(b) = 0`,
`∑_{n=0}^∞ λₙ⁴ ⟪u, eₙ⟫² = ∫_a^b (u''(x))² dx`. -/
theorem hasSum_waveNumber_four_mul_repr_sq_of_neumann (hab : a < b)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2)
    (ha : Wkp.derivIntervalRepresentativeL hab u ⟨a, left_mem_Icc.2 hab.le⟩ = 0)
    (hb : Wkp.derivIntervalRepresentativeL hab u ⟨b, right_mem_Icc.2 hab.le⟩ = 0) :
    HasSum (fun n ↦ intervalCosineWaveNumber a b n ^ 4 *
        (intervalCosineBasis hab).repr (Wkp.value 2 u) n ^ 2)
      (∫ x in a..b, Wkp.iteratedGradient 1 u x 1 ^ 2) := by
  let u'' : Lp ℝ 2 (volume.restrict (Ioo a b)) := W1p.gradient (Wkp.derivW1pL a b 2 u)
  have hs := hasSum_intervalCosineBasis_repr_sq hab u''
  have hterm : (fun n ↦ (intervalCosineBasis hab).repr u'' n ^ 2) =
      fun n ↦ intervalCosineWaveNumber a b n ^ 4 *
        (intervalCosineBasis hab).repr (Wkp.value 2 u) n ^ 2 := by
    ext n
    rw [intervalCosineBasis_repr_apply, intervalCosineBasis_repr_apply]
    have hae : ∫ x in a..b, (u'' : ℝ → ℝ) x * intervalCosineMode a b n x =
        ∫ x in a..b, (Wkp.iteratedGradient 1 u x 1) * intervalCosineMode a b n x := by
      refine intervalIntegral_congr_ae_Ioo hab.le ?_
      filter_upwards [Wkp.gradient_derivW1pL_ae u] with x hx
      rw [show (u'' : ℝ → ℝ) x = W1p.gradient (Wkp.derivW1pL a b 2 u) x from rfl, hx]
    rw [hae, integral_iteratedGradient_mul_intervalCosineMode_of_neumann hab u ha hb n]
    ring
  have hint : ∫ x in a..b, (u'' : ℝ → ℝ) x ^ 2 =
      ∫ x in a..b, Wkp.iteratedGradient 1 u x 1 ^ 2 := by
    refine intervalIntegral_congr_ae_Ioo hab.le ?_
    filter_upwards [Wkp.gradient_derivW1pL_ae u] with x hx
    rw [show (u'' : ℝ → ℝ) x = W1p.gradient (Wkp.derivW1pL a b 2 u) x from rfl, hx]
  rwa [hterm, hint] at hs

end H2NeumannIBP

section Witnesses

/-- Helper: construct an `H²(0, π)` element from a globally `C²` function `f : ℝ → ℝ`. -/
private lemma exists_two_Ioo_zero_pi_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ u : Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 u =ᵐ[volume.restrict (Ioo 0 π)] f ∧
      (W1p.gradient (Wkp.lowerOrder 1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)] deriv f ∧
      (fun x ↦ Wkp.iteratedGradient 1 u x 1) =ᵐ[volume.restrict (Ioo 0 π)] iteratedDeriv 2 f := by
  have hmem : ∀ g : ℝ → ℝ, Continuous g → MemLp g 2 (volume.restrict (Ioo (0 : ℝ) π)) :=
    fun g hg ↦ hg.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  exact Wkp.exists_two_of_contDiffOn hf.contDiffOn (hmem f hf.continuous)
    (hmem (deriv f) (hf.continuous_deriv one_le_two))
    (hmem (iteratedDeriv 2 f) (hf.continuous_iteratedDeriv 2 le_rfl))

/-- Helper: match `derivIntervalRepresentativeL Real.pi_pos u` with `deriv f` when
`u' =ᵐ deriv f`. -/
private lemma derivIntervalRepresentativeL_zero_pi_eq
    {u : Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2}
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hu' : (W1p.gradient (Wkp.lowerOrder 1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)] deriv f)
    (x : Icc (0 : ℝ) π) :
    Wkp.derivIntervalRepresentativeL Real.pi_pos u x = deriv f x.val := by
  let w : C(Icc (0 : ℝ) π, ℝ) :=
    ⟨fun y : Icc (0 : ℝ) π ↦ deriv f y.val,
        (hf.continuous_deriv one_le_two).continuousOn.domRestrict⟩
  have hae : (W1p.value (Wkp.derivW1pL 0 π 2 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 π)]
      fun t ↦ w (projIcc (0 : ℝ) π Real.pi_pos.le t) := by
    rw [Wkp.value_derivW1pL]
    filter_upwards [hu', ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self htI)]
    rfl
  have heq := (W1p.intervalRepresentativeL_eq_iff Real.pi_pos (Wkp.derivW1pL 0 π 2 u) w).mpr hae
  rw [Wkp.derivIntervalRepresentativeL_def]
  exact congrArg (fun g : C(Icc (0 : ℝ) π, ℝ) ↦ g x) heq

/-- **Nontrivial Neumann witness on `(0, π)`:** the cosine function `x ↦ cos x` defines an
element of `H²(0, π)` satisfying homogeneous Neumann boundary conditions `u'(0) = u'(π) = 0`,
with nonzero first cosine mode `⟪u, e₁⟫ = √(π / 2)` and `∫_0^π (u''(x))² dx = π / 2`. -/
theorem intervalCosine_neumann_witness :
    ∃ u : Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2,
      Wkp.derivIntervalRepresentativeL Real.pi_pos u ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 0 ∧
      Wkp.derivIntervalRepresentativeL Real.pi_pos u ⟨π, right_mem_Icc.2 Real.pi_pos.le⟩ = 0 ∧
      (intervalCosineBasis Real.pi_pos).repr (Wkp.value 2 u) 1 = Real.sqrt (π / 2) ∧
      ∫ x in (0 : ℝ)..π, Wkp.iteratedGradient 1 u x 1 ^ 2 = π / 2 := by
  have hf : ContDiff ℝ 2 Real.cos := Real.contDiff_cos
  obtain ⟨u, hu0, hu1, hu2⟩ := exists_two_Ioo_zero_pi_of_contDiff hf
  have hbc0 : Wkp.derivIntervalRepresentativeL Real.pi_pos u
      ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 0 := by
    rw [derivIntervalRepresentativeL_zero_pi_eq hf hu1]
    simp
  have hbcPi : Wkp.derivIntervalRepresentativeL Real.pi_pos u
      ⟨π, right_mem_Icc.2 Real.pi_pos.le⟩ = 0 := by
    rw [derivIntervalRepresentativeL_zero_pi_eq hf hu1]
    simp
  have hrepr : (intervalCosineBasis Real.pi_pos).repr (Wkp.value 2 u) 1 = Real.sqrt (π / 2) := by
    rw [intervalCosineBasis_repr_apply]
    have hae : ∫ x in (0 : ℝ)..π, (Wkp.value 2 u : ℝ → ℝ) x * intervalCosineMode 0 π 1 x =
        ∫ x in (0 : ℝ)..π, Real.cos x * intervalCosineMode 0 π 1 x := by
      refine intervalIntegral_congr_ae_Ioo Real.pi_pos.le ?_
      filter_upwards [hu0] with x hx; rw [hx]
    have hmode : ∀ x, intervalCosineMode 0 π 1 x = Real.sqrt (2 / π) * Real.cos x := fun x ↦ by
      rw [intervalCosineMode_ne_zero one_ne_zero, intervalCosineWaveNumber_def]
      simp [Real.pi_ne_zero]
    rw [hae]
    simp_rw [hmode, ← mul_assoc, mul_comm (Real.cos _) (Real.sqrt (2 / π)), mul_assoc, ← sq]
    rw [intervalIntegral.integral_const_mul]
    have hcos_eq : ∫ x in (0 : ℝ)..π, Real.cos x ^ 2 =
        ∫ x in (0 : ℝ)..π, Real.cos ((1 : ℕ) * π * (x - 0) / (π - 0)) ^ 2 := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [Real.pi_ne_zero]
    rw [hcos_eq, integral_cos_sq 1]
    simp only [one_ne_zero, ↓reduceIte, sub_zero]
    have hmul : (2 / π) * (π / 2) ^ 2 = π / 2 := by field_simp [Real.pi_ne_zero]
    conv_lhs =>
      rw [← Real.sqrt_sq (by positivity : 0 ≤ π / 2), ← Real.sqrt_mul (by positivity), hmul]
  have hsq : ∫ x in (0 : ℝ)..π, Wkp.iteratedGradient 1 u x 1 ^ 2 = π / 2 := by
    have hae : ∫ x in (0 : ℝ)..π, Wkp.iteratedGradient 1 u x 1 ^ 2 =
        ∫ x in (0 : ℝ)..π, iteratedDeriv 2 Real.cos x ^ 2 := by
      refine intervalIntegral_congr_ae_Ioo Real.pi_pos.le ?_
      filter_upwards [hu2] with x hx; rw [hx]
    have hdd : ∀ x, iteratedDeriv 2 Real.cos x = -Real.cos x := fun x ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd : deriv Real.cos = fun y ↦ -Real.sin y := by ext y; simp
      rw [hd]
      simp
    have h1 : ∀ x, Real.cos x ^ 2 = Real.cos ((1 : ℕ) * π * (x - 0) / (π - 0)) ^ 2 := fun x ↦ by
      simp [Real.pi_ne_zero]
    have hcos : (fun x ↦ iteratedDeriv 2 Real.cos x ^ 2) =
        fun x ↦ Real.cos ((1 : ℕ) * π * (x - 0) / (π - 0)) ^ 2 := by
      ext x
      rw [hdd, neg_sq, h1 x]
    rw [hae, hcos, integral_cos_sq 1]
    simp only [one_ne_zero, ↓reduceIte, sub_zero]
  exact ⟨u, hbc0, hbcPi, hrepr, hsq⟩

/-- **Nontrivial non-Neumann boundary witness on `(0, π)`:** the linear function `x ↦ x` defines
an element of `H²(0, π)` with `u'' = 0` almost everywhere and nonvanishing endpoint derivative
traces `u'(0) = u'(π) = 1`, yielding a nonzero boundary contribution `-2 * √(2 / π)` in
`FourierSeries.integral_iteratedGradient_mul_intervalCosineMode_eq` at mode `n = 1`. -/
theorem intervalCosine_non_neumann_boundary_witness :
    ∃ u : Wkp volume ⟨Ioo (0 : ℝ) π, isOpen_Ioo⟩ 2 2,
      Wkp.derivIntervalRepresentativeL Real.pi_pos u ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 1 ∧
      Wkp.derivIntervalRepresentativeL Real.pi_pos u ⟨π, right_mem_Icc.2 Real.pi_pos.le⟩ = 1 ∧
      intervalCosineMode 0 π 1 π *
          Wkp.derivIntervalRepresentativeL Real.pi_pos u ⟨π, right_mem_Icc.2 Real.pi_pos.le⟩ -
        intervalCosineMode 0 π 1 0 *
          Wkp.derivIntervalRepresentativeL Real.pi_pos u ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ =
        -(2 * Real.sqrt (2 / π)) := by
  have hf : ContDiff ℝ 2 (fun x : ℝ ↦ x) := contDiff_id
  obtain ⟨u, _, hu1, _⟩ := exists_two_Ioo_zero_pi_of_contDiff hf
  have hbc0 : Wkp.derivIntervalRepresentativeL Real.pi_pos u
      ⟨0, left_mem_Icc.2 Real.pi_pos.le⟩ = 1 := by
    rw [derivIntervalRepresentativeL_zero_pi_eq hf hu1]
    simp
  have hbcPi : Wkp.derivIntervalRepresentativeL Real.pi_pos u
      ⟨π, right_mem_Icc.2 Real.pi_pos.le⟩ = 1 := by
    rw [derivIntervalRepresentativeL_zero_pi_eq hf hu1]
    simp
  refine ⟨u, hbc0, hbcPi, ?_⟩
  rw [hbc0, hbcPi, intervalCosineMode_left, intervalCosineMode_right Real.pi_pos.ne]
  norm_num
  ring

end Witnesses

end FourierSeries

end
