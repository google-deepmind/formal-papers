module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Fourier Integral Representation of the One-Dimensional Discrete Dirac Walk Kernel

This module formalizes the dispersion relation, Chebyshev frequency propagator, combinatorial
lattice propagator kernel, and exact Fourier integral representation of the one-dimensional
discrete-time Dirac walk (two-state quantum walk) on `ℤ` in the `Fourier` namespace.

For mass parameter `M : ℝ` and momentum `p : ℝ`, the dispersion angle
`Fourier.diracWalkDispersion M p = arccos (cos p / √(1 + M²))` governs the two-band unitary time
evolution on the Brillouin zone `[-π, π]`. Its Chebyshev propagator of the second kind
`Fourier.diracWalkChebyshev n M p = sin ((n + 1) ω(M, p)) / sin ω(M, p)` satisfies the three-term
recurrence `U_{n+2} = (2 cos p / √(1 + M²)) U_{n+1} - U_n`. On the physical lattice `ℤ`, the
off-diagonal discrete Dirac kernel `Fourier.diracWalkKernel M x t` is supported in the strict
light-cone `|x| < t` on sites satisfying the parity condition `Odd (x + t)`, where it is given by
an alternating binomial sum in `-M²`. By matching initial conditions at `t = 1, 2` and proving
that both the combinatorial sum (via Pascal's identity) and the Fourier integral (via the
Chebyshev recurrence and cosine product-to-sum formula) satisfy the same three-term difference
equation, we establish `Fourier.diracWalkKernel_eq_fourier_integral`.

## Main declarations

* `Fourier.diracWalkDispersion`, `Fourier.diracWalkDispersion_def`,
  `Fourier.cos_diracWalkDispersion`, `Fourier.sin_diracWalkDispersion`,
  `Fourier.sin_diracWalkDispersion_pos`, `Fourier.sin_diracWalkDispersion_ne_zero`,
  `Fourier.diracWalkDispersion_pos`, `Fourier.diracWalkDispersion_lt_pi`,
  `Fourier.continuous_diracWalkDispersion`: dispersion relation of the discrete Dirac walk and its
  trigonometric and regularity properties.
* `Fourier.diracWalkChebyshev`, `Fourier.diracWalkChebyshev_def`,
  `Fourier.diracWalkChebyshev_zero`, `Fourier.diracWalkChebyshev_one`,
  `Fourier.diracWalkChebyshev_add_two`, `Fourier.continuous_diracWalkChebyshev`,
  `Fourier.abs_diracWalkChebyshev_le`: Chebyshev propagator of the second kind evaluated along the
  Dirac dispersion relation, its three-term recurrence, continuity, and uniform bound.
* `Fourier.diracWalkKernel`, `Fourier.diracWalkKernel_def`,
  `Fourier.diracWalkKernel_zero_right`, `Fourier.diracWalkKernel_zero_left`,
  `Fourier.diracWalkKernel_of_le_abs`, `Fourier.diracWalkKernel_of_not_odd`,
  `Fourier.diracWalkKernel_neg_left`, `Fourier.diracWalkKernel_neg_spatial`,
  `Fourier.diracWalkKernel_one`, `Fourier.diracWalkKernel_two`,
  `Fourier.diracWalkKernel_add_two`: combinatorial discrete Dirac walk kernel on `ℤ`, support and
  symmetry properties, small-time evaluations, and three-term difference equation.
* `Fourier.diracWalkKernel_eq_fourier_integral`,
  `Fourier.diracWalkKernel_eq_fourier_integral_of_ne_zero`,
  `Fourier.diracWalkKernel_eq_integral_diracWalkChebyshev`,
  `Fourier.diracWalkKernel_eq_fourier_integral_zero_pi`,
  `Fourier.diracWalkKernel_eq_fourier_integral_zero_pi_div_two`: exact Fourier integral
  representations on `[-π, π]`, `[0, π]`, and `[0, π / 2]`.
* `Fourier.diracWalkKernel_three_zero`, `Fourier.diracWalkKernel_three_zero_at_one`,
  `Fourier.diracWalkKernel_three_zero_neg_of_one_lt`: explicit `t = 3` interference formula,
  unit-mass vanishing, and sign reversal for `1 < M`.
* `Fourier.diracWalkDiagKernel`, `Fourier.diracWalkDiagKernel_def`,
  `Fourier.diracWalkDiagKernel_zero_right`, `Fourier.diracWalkDiagKernel_one_one`,
  `Fourier.diracWalkDiagKernel_diag`, `Fourier.DiracWalkNonvanishingConjecture`,
  `Fourier.diracWalkNonvanishingConjecture_iff`: companion diagonal propagator kernel and the
  unit-mass interior nonvanishing conjecture of Kuyanov and Slizkov.

## References

* Fedor Kuyanov, Alexey Slizkov, *Feynman checkers: number-theoretic properties*,
  arXiv:2210.07306 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory intervalIntegral
open scoped Real

namespace Fourier

/-! ### Dispersion Relation and Chebyshev Propagator -/

/-- Dispersion angle `ω(M, p) = arccos (cos p / √(1 + M²))` of the one-dimensional discrete Dirac
walk with mass parameter `M` at momentum `p`. -/
noncomputable def diracWalkDispersion (M p : ℝ) : ℝ :=
  Real.arccos (Real.cos p / Real.sqrt (1 + M ^ 2))

/-- Definitional unfolding of `diracWalkDispersion`. -/
theorem diracWalkDispersion_def (M p : ℝ) :
    diracWalkDispersion M p = Real.arccos (Real.cos p / Real.sqrt (1 + M ^ 2)) := by
  rfl

/-- Chebyshev propagator of the second kind `sin ((n + 1) ω(M, p)) / sin ω(M, p)` evaluated at the
discrete Dirac dispersion angle `ω(M, p) = diracWalkDispersion M p`. -/
noncomputable def diracWalkChebyshev (n : ℕ) (M p : ℝ) : ℝ :=
  Real.sin ((n + 1 : ℕ) * diracWalkDispersion M p) / Real.sin (diracWalkDispersion M p)

/-- Definitional unfolding of `diracWalkChebyshev`. -/
theorem diracWalkChebyshev_def (n : ℕ) (M p : ℝ) :
    diracWalkChebyshev n M p =
      Real.sin ((n + 1 : ℕ) * diracWalkDispersion M p) / Real.sin (diracWalkDispersion M p) := by
  rfl

private lemma one_le_sqrt_one_add_sq (M : ℝ) : 1 ≤ Real.sqrt (1 + M ^ 2) := by
  rw [Real.one_le_sqrt]
  nlinarith

private lemma sqrt_one_add_sq_pos (M : ℝ) : 0 < Real.sqrt (1 + M ^ 2) :=
  lt_of_lt_of_le zero_lt_one (one_le_sqrt_one_add_sq M)

private lemma one_lt_sqrt_one_add_sq {M : ℝ} (hM : M ≠ 0) : 1 < Real.sqrt (1 + M ^ 2) := by
  have hpos : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (1 + M ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)

private lemma abs_cos_div_sqrt_le_one (M p : ℝ) :
    |Real.cos p / Real.sqrt (1 + M ^ 2)| ≤ 1 := by
  have hs : 0 < Real.sqrt (1 + M ^ 2) := sqrt_one_add_sq_pos M
  rw [abs_div, abs_of_pos hs, div_le_one hs]
  exact (Real.abs_cos_le_one p).trans (one_le_sqrt_one_add_sq M)

private lemma cos_div_sqrt_mem_Icc (M p : ℝ) :
    -1 ≤ Real.cos p / Real.sqrt (1 + M ^ 2) ∧ Real.cos p / Real.sqrt (1 + M ^ 2) ≤ 1 :=
  abs_le.mp (abs_cos_div_sqrt_le_one M p)

private lemma abs_cos_div_sqrt_lt_one {M : ℝ} (hM : M ≠ 0) (p : ℝ) :
    |Real.cos p / Real.sqrt (1 + M ^ 2)| < 1 := by
  have hs : 0 < Real.sqrt (1 + M ^ 2) := sqrt_one_add_sq_pos M
  rw [abs_div, abs_of_pos hs, div_lt_one hs]
  exact (Real.abs_cos_le_one p).trans_lt (one_lt_sqrt_one_add_sq hM)

/-- The dispersion angle `diracWalkDispersion M p` is even in the mass parameter `M`. -/
@[simp, grind =]
theorem diracWalkDispersion_neg_left (M p : ℝ) :
    diracWalkDispersion (-M) p = diracWalkDispersion M p := by
  simp [diracWalkDispersion]

/-- The dispersion angle `diracWalkDispersion M p` is even in the momentum `p`. -/
@[simp, grind =]
theorem diracWalkDispersion_neg_right (M p : ℝ) :
    diracWalkDispersion M (-p) = diracWalkDispersion M p := by
  simp [diracWalkDispersion]

/-- The dispersion angle `diracWalkDispersion M p` is `2π`-periodic in the momentum `p`. -/
@[simp, grind =]
theorem diracWalkDispersion_add_two_pi (M p : ℝ) :
    diracWalkDispersion M (p + 2 * Real.pi) = diracWalkDispersion M p := by
  simp [diracWalkDispersion, Real.cos_add_two_pi]

/-- Cosine of the Dirac walk dispersion angle:
`cos (diracWalkDispersion M p) = cos p / √(1 + M²)`. -/
@[simp, grind =]
theorem cos_diracWalkDispersion (M p : ℝ) :
    Real.cos (diracWalkDispersion M p) = Real.cos p / Real.sqrt (1 + M ^ 2) := by
  obtain ⟨h1, h2⟩ := cos_div_sqrt_mem_Icc M p
  exact Real.cos_arccos h1 h2

/-- Sine of the Dirac walk dispersion angle:
`sin (diracWalkDispersion M p) = √((M² + sin² p) / (1 + M²))`. -/
@[simp, grind =]
theorem sin_diracWalkDispersion (M p : ℝ) :
    Real.sin (diracWalkDispersion M p) =
      Real.sqrt ((M ^ 2 + Real.sin p ^ 2) / (1 + M ^ 2)) := by
  rw [diracWalkDispersion, Real.sin_arccos]
  congr 1
  have h1 : 0 < 1 + M ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt h1.le]
  have hsc : Real.sin p ^ 2 + Real.cos p ^ 2 = 1 := Real.sin_sq_add_cos_sq p
  field_simp [h1.ne']
  linarith

/-- For `M ≠ 0`, `sin (diracWalkDispersion M p)` is strictly positive for all `p : ℝ`. -/
theorem sin_diracWalkDispersion_pos {M : ℝ} (hM : M ≠ 0) (p : ℝ) :
    0 < Real.sin (diracWalkDispersion M p) := by
  rw [sin_diracWalkDispersion]
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  have hnum : 0 < M ^ 2 + Real.sin p ^ 2 := add_pos_of_pos_of_nonneg hM2 (sq_nonneg _)
  exact Real.sqrt_pos.mpr (div_pos hnum (by positivity))

/-- For `M ≠ 0`, `sin (diracWalkDispersion M p)` is nonvanishing for all `p : ℝ`. -/
theorem sin_diracWalkDispersion_ne_zero {M : ℝ} (hM : M ≠ 0) (p : ℝ) :
    Real.sin (diracWalkDispersion M p) ≠ 0 :=
  (sin_diracWalkDispersion_pos hM p).ne'

/-- For `M ≠ 0`, the dispersion angle lies strictly above `0`. -/
theorem diracWalkDispersion_pos {M : ℝ} (hM : M ≠ 0) (p : ℝ) :
    0 < diracWalkDispersion M p := by
  rw [diracWalkDispersion, Real.arccos_pos]
  exact (abs_lt.mp (abs_cos_div_sqrt_lt_one hM p)).2

/-- For `M ≠ 0`, the dispersion angle lies strictly below `π`. -/
theorem diracWalkDispersion_lt_pi {M : ℝ} (hM : M ≠ 0) (p : ℝ) :
    diracWalkDispersion M p < Real.pi := by
  rw [diracWalkDispersion, Real.arccos_lt_pi]
  exact (abs_lt.mp (abs_cos_div_sqrt_lt_one hM p)).1

/-- Continuity of `p ↦ diracWalkDispersion M p` on `ℝ`. -/
theorem continuous_diracWalkDispersion (M : ℝ) :
    Continuous (diracWalkDispersion M) :=
  (Real.continuous_cos.div_const (Real.sqrt (1 + M ^ 2))).arccos

/-- Zeroth Chebyshev propagator: `diracWalkChebyshev 0 M p = 1` whenever `M ≠ 0`. -/
@[simp, grind =]
theorem diracWalkChebyshev_zero {M : ℝ} (hM : M ≠ 0) (p : ℝ) :
    diracWalkChebyshev 0 M p = 1 := by
  rw [diracWalkChebyshev, Nat.zero_add, Nat.cast_one, one_mul]
  exact div_self (sin_diracWalkDispersion_ne_zero hM p)

/-- First Chebyshev propagator: `diracWalkChebyshev 1 M p = 2 * cos p / √(1 + M²)` whenever
`M ≠ 0`. -/
@[simp, grind =]
theorem diracWalkChebyshev_one {M : ℝ} (hM : M ≠ 0) (p : ℝ) :
    diracWalkChebyshev 1 M p = 2 * Real.cos p / Real.sqrt (1 + M ^ 2) := by
  have hsin : Real.sin (diracWalkDispersion M p) ≠ 0 := sin_diracWalkDispersion_ne_zero hM p
  rw [diracWalkChebyshev, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, Real.sin_two_mul,
    mul_right_comm, mul_div_cancel_right₀ _ hsin, cos_diracWalkDispersion, mul_div_assoc]

/-- Three-term Chebyshev recurrence for `diracWalkChebyshev`:
`U_{n+2}(M, p) = (2 cos p / √(1 + M²)) U_{n+1}(M, p) - U_n(M, p)` for `M ≠ 0`. -/
theorem diracWalkChebyshev_add_two (n : ℕ) {M : ℝ} (hM : M ≠ 0) (p : ℝ) :
    diracWalkChebyshev (n + 2) M p =
      (2 * Real.cos p / Real.sqrt (1 + M ^ 2)) * diracWalkChebyshev (n + 1) M p -
        diracWalkChebyshev n M p := by
  let ω := diracWalkDispersion M p
  have hsin : Real.sin ω ≠ 0 := sin_diracWalkDispersion_ne_zero hM p
  have hcos : 2 * Real.cos p / Real.sqrt (1 + M ^ 2) = 2 * Real.cos ω := by
    rw [cos_diracWalkDispersion, mul_div_assoc]
  rw [diracWalkChebyshev, diracWalkChebyshev, diracWalkChebyshev, hcos]
  change Real.sin (((n + 2 + 1 : ℕ) : ℝ) * ω) / Real.sin ω =
    2 * Real.cos ω * (Real.sin (((n + 1 + 1 : ℕ) : ℝ) * ω) / Real.sin ω) -
      Real.sin (((n + 1 : ℕ) : ℝ) * ω) / Real.sin ω
  have hadd : ((n + 2 + 1 : ℕ) : ℝ) * ω = ((n + 1 + 1 : ℕ) : ℝ) * ω + ω := by push_cast; ring
  have hsub : ((n + 1 : ℕ) : ℝ) * ω = ((n + 1 + 1 : ℕ) : ℝ) * ω - ω := by push_cast; ring
  have htrig : Real.sin (((n + 2 + 1 : ℕ) : ℝ) * ω) =
      2 * Real.cos ω * Real.sin (((n + 1 + 1 : ℕ) : ℝ) * ω) -
        Real.sin (((n + 1 : ℕ) : ℝ) * ω) := by
    rw [hadd, hsub, Real.sin_add, Real.sin_sub]
    ring
  rw [htrig]
  field_simp [hsin]

/-- Evenness of `diracWalkChebyshev` in the mass parameter `M`. -/
@[simp, grind =]
theorem diracWalkChebyshev_neg_left (n : ℕ) (M p : ℝ) :
    diracWalkChebyshev n (-M) p = diracWalkChebyshev n M p := by
  simp [diracWalkChebyshev]

/-- Evenness of `diracWalkChebyshev` in the momentum `p`. -/
@[simp, grind =]
theorem diracWalkChebyshev_neg_right (n : ℕ) (M p : ℝ) :
    diracWalkChebyshev n M (-p) = diracWalkChebyshev n M p := by
  simp [diracWalkChebyshev]

/-- Continuity of `p ↦ diracWalkChebyshev n M p` on `ℝ` for `M ≠ 0`. -/
theorem continuous_diracWalkChebyshev (n : ℕ) {M : ℝ} (hM : M ≠ 0) :
    Continuous (diracWalkChebyshev n M) := by
  have hω : Continuous (diracWalkDispersion M) := continuous_diracWalkDispersion M
  refine Continuous.div ?_ (Real.continuous_sin.comp hω) fun p ↦
    sin_diracWalkDispersion_ne_zero hM p
  exact Real.continuous_sin.comp (continuous_const.mul hω)

private lemma abs_sin_nat_mul_le (k : ℕ) (ω : ℝ) :
    |Real.sin ((k : ℝ) * ω)| ≤ (k : ℝ) * |Real.sin ω| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ((k + 1 : ℕ) : ℝ) * ω = (k : ℝ) * ω + ω := by push_cast; ring
    rw [hsplit, Real.sin_add]
    calc |Real.sin ((k : ℝ) * ω) * Real.cos ω + Real.cos ((k : ℝ) * ω) * Real.sin ω|
        ≤ |Real.sin ((k : ℝ) * ω) * Real.cos ω| + |Real.cos ((k : ℝ) * ω) * Real.sin ω| :=
          abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * ω)| * |Real.cos ω| + |Real.cos ((k : ℝ) * ω)| * |Real.sin ω| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((k : ℝ) * ω)| * 1 + 1 * |Real.sin ω| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ (k : ℝ) * |Real.sin ω| + |Real.sin ω| := by linarith
      _ = ((k + 1 : ℕ) : ℝ) * |Real.sin ω| := by push_cast; ring

/-- Uniform bound `|diracWalkChebyshev n M p| ≤ n + 1` for `M ≠ 0` and all `p : ℝ`. -/
theorem abs_diracWalkChebyshev_le (n : ℕ) {M : ℝ} (hM : M ≠ 0) (p : ℝ) :
    |diracWalkChebyshev n M p| ≤ n + 1 := by
  have hpos : 0 < Real.sin (diracWalkDispersion M p) := sin_diracWalkDispersion_pos hM p
  rw [diracWalkChebyshev, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hle := abs_sin_nat_mul_le (n + 1) (diracWalkDispersion M p)
  rw [abs_of_pos hpos] at hle
  simpa using hle

/-! ### Combinatorial Discrete Dirac Walk Kernel and Pascal Recurrence -/

/-- Spatial off-diagonal propagator kernel of the one-dimensional discrete Dirac walk on `ℤ` with
mass parameter `M : ℝ` at position `x : ℤ` and discrete time step `t : ℕ`. -/
noncomputable def diracWalkKernel (M : ℝ) (x : ℤ) (t : ℕ) : ℝ :=
  if 1 ≤ t ∧ |x| < (t : ℤ) ∧ Odd (x + (t : ℤ)) then
    (1 + M ^ 2) ^ (-(t : ℝ) / 2) * M *
      ∑ r ∈ Finset.range (((t + x - 1).toNat / 2) + 1),
        (-M ^ 2) ^ r * (Nat.choose ((t + x - 1).toNat / 2) r : ℝ) *
          (Nat.choose (t - ((t + x - 1).toNat / 2) - 1) r : ℝ)
  else
    0

/-- Definitional unfolding of `diracWalkKernel`. -/
theorem diracWalkKernel_def (M : ℝ) (x : ℤ) (t : ℕ) :
    diracWalkKernel M x t =
      if 1 ≤ t ∧ |x| < (t : ℤ) ∧ Odd (x + (t : ℤ)) then
        (1 + M ^ 2) ^ (-(t : ℝ) / 2) * M *
          ∑ r ∈ Finset.range (((t + x - 1).toNat / 2) + 1),
            (-M ^ 2) ^ r * (Nat.choose ((t + x - 1).toNat / 2) r : ℝ) *
              (Nat.choose (t - ((t + x - 1).toNat / 2) - 1) r : ℝ)
      else
        0 := by
  rfl

/-- At time `t = 0`, `diracWalkKernel M x 0 = 0`. -/
@[simp, grind =]
theorem diracWalkKernel_zero_right (M : ℝ) (x : ℤ) :
    diracWalkKernel M x 0 = 0 := by
  simp [diracWalkKernel]

/-- At zero mass `M = 0`, `diracWalkKernel 0 x t = 0`. -/
@[simp, grind =]
theorem diracWalkKernel_zero_left (x : ℤ) (t : ℕ) :
    diracWalkKernel 0 x t = 0 := by
  simp [diracWalkKernel]

/-- Outside the strict light-cone (`t ≤ |x|`), `diracWalkKernel M x t = 0`. -/
theorem diracWalkKernel_of_le_abs (M : ℝ) {x : ℤ} {t : ℕ} (hx : (t : ℤ) ≤ |x|) :
    diracWalkKernel M x t = 0 := by
  rw [diracWalkKernel]
  split_ifs with h
  · exact absurd h.2.1 (not_lt.mpr hx)
  · rfl

/-- When `x + t` is not odd, `diracWalkKernel M x t = 0`. -/
theorem diracWalkKernel_of_not_odd (M : ℝ) {x : ℤ} {t : ℕ} (h : ¬ Odd (x + (t : ℤ))) :
    diracWalkKernel M x t = 0 := by
  rw [diracWalkKernel]
  split_ifs with hc
  · exact absurd hc.2.2 h
  · rfl

/-- Oddness of `diracWalkKernel M x t` in the mass parameter `M`. -/
@[simp, grind =]
theorem diracWalkKernel_neg_left (M : ℝ) (x : ℤ) (t : ℕ) :
    diracWalkKernel (-M) x t = -diracWalkKernel M x t := by
  rw [diracWalkKernel, diracWalkKernel]
  split_ifs
  · simp only [even_two, Even.neg_pow]
    ring
  · simp

private def diracBinomPoly (M : ℝ) (a b : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (a + 1),
    (-M ^ 2) ^ r * (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ)

private lemma diracBinomPoly_zero_left (M : ℝ) (b : ℕ) :
    diracBinomPoly M 0 b = 1 := by
  simp [diracBinomPoly]

private lemma diracBinomPoly_zero_right (M : ℝ) (a : ℕ) :
    diracBinomPoly M a 0 = 1 := by
  rw [diracBinomPoly, Finset.sum_range_succ']
  simp

private lemma diracBinomPoly_eq_range_of_le (M : ℝ) {a b n : ℕ} (ha : a ≤ n) :
    diracBinomPoly M a b =
      ∑ r ∈ Finset.range (n + 1),
        (-M ^ 2) ^ r * (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) := by
  rw [diracBinomPoly]
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right ha 1)) fun r _ hr ↦ ?_
  have hlt : a < r := by
    rw [Finset.mem_range, not_lt] at hr
    omega
  simp [Nat.choose_eq_zero_of_lt hlt]

private lemma diracBinomPoly_symm (M : ℝ) (a b : ℕ) :
    diracBinomPoly M a b = diracBinomPoly M b a := by
  rw [diracBinomPoly_eq_range_of_le M (le_max_left a b),
    diracBinomPoly_eq_range_of_le M (le_max_right a b)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma diracBinomPoly_succ_succ (M : ℝ) (a b : ℕ) :
    diracBinomPoly M (a + 1) (b + 1) =
      diracBinomPoly M a (b + 1) + diracBinomPoly M (a + 1) b -
        (1 + M ^ 2) * diracBinomPoly M a b := by
  have ha1 : diracBinomPoly M a (b + 1) =
      1 + ∑ r ∈ Finset.range (a + 1),
        (-M ^ 2) ^ (r + 1) * (Nat.choose a (r + 1) : ℝ) * (Nat.choose (b + 1) (r + 1) : ℝ) := by
    rw [diracBinomPoly_eq_range_of_le M (Nat.le_succ a), Finset.sum_range_succ']
    simp [add_comm]
  have hb1 : diracBinomPoly M (a + 1) b =
      1 + ∑ r ∈ Finset.range (a + 1),
        (-M ^ 2) ^ (r + 1) * (Nat.choose (a + 1) (r + 1) : ℝ) * (Nat.choose b (r + 1) : ℝ) := by
    rw [diracBinomPoly, Finset.sum_range_succ']
    simp [add_comm]
  have hab1 : diracBinomPoly M a b =
      1 + ∑ r ∈ Finset.range (a + 1),
        (-M ^ 2) ^ (r + 1) * (Nat.choose a (r + 1) : ℝ) * (Nat.choose b (r + 1) : ℝ) := by
    rw [diracBinomPoly_eq_range_of_le M (Nat.le_succ a), Finset.sum_range_succ']
    simp [add_comm]
  have hab_mul : -(M ^ 2 * diracBinomPoly M a b) =
      ∑ r ∈ Finset.range (a + 1),
        (-M ^ 2) ^ (r + 1) * (Nat.choose a r : ℝ) * (Nat.choose b r : ℝ) := by
    rw [show -(M ^ 2 * diracBinomPoly M a b) = (-M ^ 2) * diracBinomPoly M a b by ring,
      diracBinomPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pow_succ']
    ring
  have hgoal : diracBinomPoly M (a + 1) (b + 1) =
      1 + ∑ r ∈ Finset.range (a + 1),
        (-M ^ 2) ^ (r + 1) * (Nat.choose (a + 1) (r + 1) : ℝ) *
          (Nat.choose (b + 1) (r + 1) : ℝ) := by
    rw [diracBinomPoly, Finset.sum_range_succ']
    simp [add_comm]
  have hrhs : diracBinomPoly M a (b + 1) + diracBinomPoly M (a + 1) b -
      (1 + M ^ 2) * diracBinomPoly M a b =
      diracBinomPoly M a (b + 1) + diracBinomPoly M (a + 1) b - diracBinomPoly M a b +
        -(M ^ 2 * diracBinomPoly M a b) := by
    ring
  rw [hrhs, hgoal, hab_mul, ha1, hb1, hab1]
  have hcomb : ∀ s₁ s₂ s₃ s₄ : ℝ,
      (1 + s₁) + (1 + s₂) - (1 + s₃) + s₄ = 1 + (s₁ + s₂ - s₃ + s₄) := fun _ _ _ _ ↦ by ring
  rw [hcomb, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Nat.choose_succ_succ a r, Nat.choose_succ_succ b r]
  push_cast
  ring

private def diracLatticePoly (M : ℝ) (A B : ℤ) : ℝ :=
  if 0 ≤ A ∧ 0 ≤ B then diracBinomPoly M A.toNat B.toNat else 0

private lemma diracLatticePoly_recurrence (M : ℝ) {A B : ℤ} (hAB : 2 ≤ A + B) :
    diracLatticePoly M A B =
      diracLatticePoly M (A - 1) B + diracLatticePoly M A (B - 1) -
        (1 + M ^ 2) * diracLatticePoly M (A - 1) (B - 1) := by
  by_cases hA : 0 ≤ A
  · by_cases hB : 0 ≤ B
    · rcases eq_or_lt_of_le hA with rfl | hA1
      · have hB1 : 1 ≤ B := by omega
        simp [diracLatticePoly, hB, hB1, diracBinomPoly_zero_left]
      · rcases eq_or_lt_of_le hB with rfl | hB1
        · have hA1' : 1 ≤ A := by omega
          simp [diracLatticePoly, hA, hA1', diracBinomPoly_zero_right]
        · obtain ⟨a, rfl⟩ : ∃ a : ℕ, A = (a : ℤ) + 1 := ⟨(A - 1).toNat, by omega⟩
          obtain ⟨b, rfl⟩ : ∃ b : ℕ, B = (b : ℤ) + 1 := ⟨(B - 1).toNat, by omega⟩
          have ha0 : (0 : ℤ) ≤ (a : ℤ) + 1 := by omega
          have hb0 : (0 : ℤ) ≤ (b : ℤ) + 1 := by omega
          have ha' : (0 : ℤ) ≤ (a : ℤ) := by omega
          have hb' : (0 : ℤ) ≤ (b : ℤ) := by omega
          have htoA : ((a : ℤ) + 1).toNat = a + 1 := by omega
          have htoB : ((b : ℤ) + 1).toNat = b + 1 := by omega
          simp only [diracLatticePoly, ha0, hb0, ha', hb', add_sub_cancel_right, and_self,
            ↓reduceIte, htoA, htoB, Int.toNat_natCast]
          exact diracBinomPoly_succ_succ M a b
    · have hB1 : ¬ (1 ≤ B) := by omega
      simp [diracLatticePoly, hB, hB1]
  · have hA1 : ¬ (1 ≤ A) := by omega
    simp [diracLatticePoly, hA, hA1]

private lemma rpow_neg_div_two_eq_inv_pow_sqrt (M : ℝ) (t : ℕ) :
    (1 + M ^ 2) ^ (-(t : ℝ) / 2) = (Real.sqrt (1 + M ^ 2) ^ t)⁻¹ := by
  have h1 : 0 < 1 + M ^ 2 := by positivity
  rw [show -(t : ℝ) / 2 = -((t : ℝ) / 2) by ring, Real.rpow_neg h1.le,
    Real.rpow_div_two_eq_sqrt (t : ℝ) h1.le, Real.rpow_natCast]

private lemma diracWalkKernel_eq_diracLatticePoly_of_odd (M : ℝ) {x : ℤ} {t : ℕ} (ht : 1 ≤ t)
    (hodd : Odd (x + (t : ℤ))) :
    diracWalkKernel M x t =
      (Real.sqrt (1 + M ^ 2) ^ t)⁻¹ * M *
        diracLatticePoly M (((t : ℤ) + x - 1) / 2) (((t : ℤ) - x - 1) / 2) := by
  obtain ⟨k, hk⟩ := hodd
  set A : ℤ := ((t : ℤ) + x - 1) / 2
  set B : ℤ := ((t : ℤ) - x - 1) / 2
  have h2A : (t : ℤ) + x - 1 = 2 * A := by omega
  have h2B : (t : ℤ) - x - 1 = 2 * B := by omega
  rw [diracWalkKernel, rpow_neg_div_two_eq_inv_pow_sqrt]
  by_cases hcone : |x| < (t : ℤ)
  · have hcond : 1 ≤ t ∧ |x| < (t : ℤ) ∧ Odd (x + (t : ℤ)) := ⟨ht, hcone, ⟨k, hk⟩⟩
    have hxl : -(t : ℤ) < x := (abs_lt.mp hcone).1
    have hxr : x < (t : ℤ) := (abs_lt.mp hcone).2
    have hA0 : 0 ≤ A := by omega
    have hB0 : 0 ≤ B := by omega
    have hkA : ((t : ℤ) + x - 1).toNat / 2 = A.toNat := by omega
    have hkB : t - A.toNat - 1 = B.toNat := by omega
    rw [diracLatticePoly]
    simp only [hcond, hA0, hB0, and_self, ↓reduceIte, hkA, hkB, diracBinomPoly]
  · have hcond : ¬ (1 ≤ t ∧ |x| < (t : ℤ) ∧ Odd (x + (t : ℤ))) := fun hc ↦ hcone hc.2.1
    have hAB : ¬ (0 ≤ A ∧ 0 ≤ B) := by
      intro ⟨hA0, hB0⟩
      apply hcone
      rw [abs_lt]
      omega
    rw [diracLatticePoly]
    simp only [hcond, hAB, ↓reduceIte]
    ring

/-- Spatial reflection symmetry of the Dirac walk kernel:
`diracWalkKernel M (-x) t = diracWalkKernel M x t`. -/
theorem diracWalkKernel_neg_spatial (M : ℝ) (x : ℤ) (t : ℕ) :
    diracWalkKernel M (-x) t = diracWalkKernel M x t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · by_cases hodd : Odd (x + (t : ℤ))
    · have hodd_neg : Odd (-x + (t : ℤ)) := by
        obtain ⟨k, hk⟩ := hodd
        refine ⟨k - x, ?_⟩
        omega
      rw [diracWalkKernel_eq_diracLatticePoly_of_odd M ht hodd_neg,
        diracWalkKernel_eq_diracLatticePoly_of_odd M ht hodd]
      have h1 : ((t : ℤ) + -x - 1) / 2 = ((t : ℤ) - x - 1) / 2 := by ring_nf
      have h2 : ((t : ℤ) - -x - 1) / 2 = ((t : ℤ) + x - 1) / 2 := by ring_nf
      rw [h1, h2]
      congr 1
      simp only [diracLatticePoly]
      split_ifs with hBA hAB hAB
      · exact diracBinomPoly_symm M _ _
      · exact absurd ⟨hBA.2, hBA.1⟩ hAB
      · exact absurd ⟨hAB.2, hAB.1⟩ hBA
      · rfl
    · have hodd_neg : ¬ Odd (-x + (t : ℤ)) := by
        intro ⟨k, hk⟩
        apply hodd
        refine ⟨k + x, ?_⟩
        omega
      rw [diracWalkKernel_of_not_odd M hodd_neg, diracWalkKernel_of_not_odd M hodd]

/-- Explicit evaluation of `diracWalkKernel` at time `t = 1`: supported solely at `x = 0` with
value `M / √(1 + M²)`. -/
theorem diracWalkKernel_one (M : ℝ) (x : ℤ) :
    diracWalkKernel M x 1 = if x = 0 then M / Real.sqrt (1 + M ^ 2) else 0 := by
  split_ifs with hx
  · subst hx
    have hodd : Odd ((0 : ℤ) + ((1 : ℕ) : ℤ)) := ⟨0, by norm_num⟩
    rw [diracWalkKernel_eq_diracLatticePoly_of_odd M le_rfl hodd]
    simp [diracLatticePoly, diracBinomPoly, div_eq_inv_mul]
  · refine diracWalkKernel_of_le_abs M ?_
    rw [le_abs]
    omega

/-- Explicit evaluation of `diracWalkKernel` at time `t = 2`: supported solely at `x = ±1` with
value `M / (1 + M²)`. -/
theorem diracWalkKernel_two (M : ℝ) (x : ℤ) :
    diracWalkKernel M x 2 = if x = 1 ∨ x = -1 then M / (1 + M ^ 2) else 0 := by
  split_ifs with hx
  · have hs2 : Real.sqrt (1 + M ^ 2) ^ 2 = 1 + M ^ 2 := Real.sq_sqrt (by positivity)
    rcases hx with rfl | rfl
    · have hodd : Odd ((1 : ℤ) + ((2 : ℕ) : ℤ)) := ⟨1, by norm_num⟩
      rw [diracWalkKernel_eq_diracLatticePoly_of_odd M (by decide) hodd, hs2]
      norm_num [diracLatticePoly, diracBinomPoly_zero_right, div_eq_inv_mul]
    · have hodd : Odd ((-1 : ℤ) + ((2 : ℕ) : ℤ)) := ⟨0, by norm_num⟩
      rw [diracWalkKernel_eq_diracLatticePoly_of_odd M (by decide) hodd, hs2]
      norm_num [diracLatticePoly, diracBinomPoly_zero_left, div_eq_inv_mul]
  · by_cases hx0 : x = 0
    · subst hx0
      refine diracWalkKernel_of_not_odd M ?_
      decide
    · refine diracWalkKernel_of_le_abs M ?_
      rw [le_abs]
      omega

/-- Three-term difference equation for `diracWalkKernel` for `1 ≤ t`:
`K(M, x, t + 2) = (1 / √(1 + M²)) (K(M, x - 1, t + 1) + K(M, x + 1, t + 1)) - K(M, x, t)`. -/
theorem diracWalkKernel_add_two (M : ℝ) (x : ℤ) {t : ℕ} (ht : 1 ≤ t) :
    diracWalkKernel M x (t + 2) =
      (1 / Real.sqrt (1 + M ^ 2)) *
        (diracWalkKernel M (x - 1) (t + 1) + diracWalkKernel M (x + 1) (t + 1)) -
        diracWalkKernel M x t := by
  by_cases hodd : Odd (x + (t : ℤ))
  · obtain ⟨k, hk⟩ := hodd
    have hodd2 : Odd (x + ((t + 2 : ℕ) : ℤ)) := ⟨k + 1, by push_cast; omega⟩
    have hodd_m : Odd ((x - 1) + ((t + 1 : ℕ) : ℤ)) := ⟨k, by push_cast; omega⟩
    have hodd_p : Odd ((x + 1) + ((t + 1 : ℕ) : ℤ)) := ⟨k + 1, by push_cast; omega⟩
    rw [diracWalkKernel_eq_diracLatticePoly_of_odd M (by omega) hodd2,
      diracWalkKernel_eq_diracLatticePoly_of_odd M (by omega) hodd_m,
      diracWalkKernel_eq_diracLatticePoly_of_odd M (by omega) hodd_p,
      diracWalkKernel_eq_diracLatticePoly_of_odd M ht ⟨k, hk⟩]
    set A : ℤ := (((t + 2 : ℕ) : ℤ) + x - 1) / 2
    set B : ℤ := (((t + 2 : ℕ) : ℤ) - x - 1) / 2
    have hm1 : (((t + 1 : ℕ) : ℤ) + (x - 1) - 1) / 2 = A - 1 := by omega
    have hm2 : (((t + 1 : ℕ) : ℤ) - (x - 1) - 1) / 2 = B := by omega
    have hp1 : (((t + 1 : ℕ) : ℤ) + (x + 1) - 1) / 2 = A := by omega
    have hp2 : (((t + 1 : ℕ) : ℤ) - (x + 1) - 1) / 2 = B - 1 := by omega
    have ht1 : ((t : ℤ) + x - 1) / 2 = A - 1 := by omega
    have ht2 : ((t : ℤ) - x - 1) / 2 = B - 1 := by omega
    have hAB : 2 ≤ A + B := by omega
    rw [hm1, hm2, hp1, hp2, ht1, ht2, diracLatticePoly_recurrence M hAB]
    set s := Real.sqrt (1 + M ^ 2)
    have hs : s ≠ 0 := (sqrt_one_add_sq_pos M).ne'
    have hs2 : s ^ 2 = 1 + M ^ 2 := Real.sq_sqrt (by positivity)
    have hp_t2 : (s ^ (t + 2))⁻¹ = s⁻¹ * (s ^ (t + 1))⁻¹ := by
      rw [pow_succ', mul_inv]
    have hp_t : (s ^ t)⁻¹ = (1 + M ^ 2) * (s ^ (t + 2))⁻¹ := by
      rw [pow_add, ← hs2]
      field_simp [hs]
    rw [hp_t, hp_t2]
    ring
  · have hodd2 : ¬ Odd (x + ((t + 2 : ℕ) : ℤ)) := by
      intro ⟨k, hk⟩; exact hodd ⟨k - 1, by push_cast at hk; omega⟩
    have hodd_m : ¬ Odd ((x - 1) + ((t + 1 : ℕ) : ℤ)) := by
      intro ⟨k, hk⟩; exact hodd ⟨k, by push_cast at hk; omega⟩
    have hodd_p : ¬ Odd ((x + 1) + ((t + 1 : ℕ) : ℤ)) := by
      intro ⟨k, hk⟩; exact hodd ⟨k - 1, by push_cast at hk; omega⟩
    rw [diracWalkKernel_of_not_odd M hodd2, diracWalkKernel_of_not_odd M hodd_m,
      diracWalkKernel_of_not_odd M hodd_p, diracWalkKernel_of_not_odd M hodd]
    ring

/-! ### Fourier Integral Representation -/

private noncomputable def fourierWalkIntegral (M : ℝ) (x : ℤ) (t : ℕ) : ℝ :=
  (M / (2 * Real.pi * Real.sqrt (1 + M ^ 2))) *
    ∫ p in (-Real.pi)..Real.pi,
      (Real.sin ((t : ℝ) * diracWalkDispersion M p) /
        Real.sin (diracWalkDispersion M p)) * Real.cos ((x : ℝ) * p)

private lemma fourierWalkIntegral_succ_eq_chebyshev (M : ℝ) (x : ℤ) (n : ℕ) :
    fourierWalkIntegral M x (n + 1) =
      (M / (2 * Real.pi * Real.sqrt (1 + M ^ 2))) *
        ∫ p in (-Real.pi)..Real.pi,
          diracWalkChebyshev n M p * Real.cos ((x : ℝ) * p) :=
  rfl

private lemma integral_cos_int_mul_neg_pi_pi (x : ℤ) :
    (∫ p in (-Real.pi)..Real.pi, Real.cos ((x : ℝ) * p)) =
      if x = 0 then 2 * Real.pi else 0 := by
  split_ifs with hx
  · subst hx
    simp
    ring
  · have hxr : (x : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx
    rw [intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u) hxr, integral_cos,
      smul_eq_mul, show (x : ℝ) * -Real.pi = ((-x : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi x, Real.sin_int_mul_pi (-x)]
    ring

private lemma two_mul_cos_mul_cos_int (x : ℤ) (p : ℝ) :
    2 * Real.cos p * Real.cos ((x : ℝ) * p) =
      Real.cos (((x - 1 : ℤ) : ℝ) * p) + Real.cos (((x + 1 : ℤ) : ℝ) * p) := by
  have hm : ((x - 1 : ℤ) : ℝ) * p = (x : ℝ) * p - p := by push_cast; ring
  have hp : ((x + 1 : ℤ) : ℝ) * p = (x : ℝ) * p + p := by push_cast; ring
  rw [hm, hp, Real.cos_sub, Real.cos_add]
  ring

private lemma fourierWalkIntegral_one {M : ℝ} (hM : M ≠ 0) (x : ℤ) :
    fourierWalkIntegral M x 1 = diracWalkKernel M x 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, fourierWalkIntegral_succ_eq_chebyshev]
  have hcongr : (∫ p in (-Real.pi)..Real.pi,
      diracWalkChebyshev 0 M p * Real.cos ((x : ℝ) * p)) =
      ∫ p in (-Real.pi)..Real.pi, Real.cos ((x : ℝ) * p) :=
    intervalIntegral.integral_congr fun p _ ↦ by simp [diracWalkChebyshev_zero hM p]
  rw [hcongr, integral_cos_int_mul_neg_pi_pi, diracWalkKernel_one]
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hs : Real.sqrt (1 + M ^ 2) ≠ 0 := (sqrt_one_add_sq_pos M).ne'
  split_ifs
  · field_simp [hpi, hs]
  · ring

private lemma fourierWalkIntegral_two {M : ℝ} (hM : M ≠ 0) (x : ℤ) :
    fourierWalkIntegral M x 2 = diracWalkKernel M x 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, fourierWalkIntegral_succ_eq_chebyshev]
  set s := Real.sqrt (1 + M ^ 2)
  have hs : s ≠ 0 := (sqrt_one_add_sq_pos M).ne'
  have hs2 : s ^ 2 = 1 + M ^ 2 := Real.sq_sqrt (by positivity)
  have hcongr : (∫ p in (-Real.pi)..Real.pi,
      diracWalkChebyshev 1 M p * Real.cos ((x : ℝ) * p)) =
      (1 / s) * ((∫ p in (-Real.pi)..Real.pi, Real.cos (((x - 1 : ℤ) : ℝ) * p)) +
        ∫ p in (-Real.pi)..Real.pi, Real.cos (((x + 1 : ℤ) : ℝ) * p)) := by
    have hpt : ∀ p : ℝ, diracWalkChebyshev 1 M p * Real.cos ((x : ℝ) * p) =
        (1 / s) * (Real.cos (((x - 1 : ℤ) : ℝ) * p) + Real.cos (((x + 1 : ℤ) : ℝ) * p)) := by
      intro p
      rw [diracWalkChebyshev_one hM p, ← two_mul_cos_mul_cos_int]
      change 2 * Real.cos p / s * Real.cos ((x : ℝ) * p) =
        1 / s * (2 * Real.cos p * Real.cos ((x : ℝ) * p))
      ring
    have hi1 : IntervalIntegrable (fun p : ℝ ↦ Real.cos (((x - 1 : ℤ) : ℝ) * p))
        volume (-Real.pi) Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun p : ℝ ↦ Real.cos (((x + 1 : ℤ) : ℝ) * p))
        volume (-Real.pi) Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr fun p _ ↦ hpt p, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hi1 hi2]
  rw [hcongr, integral_cos_int_mul_neg_pi_pi (x - 1), integral_cos_int_mul_neg_pi_pi (x + 1),
    diracWalkKernel_two]
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  by_cases hx1 : x = 1
  · subst hx1
    norm_num [← hs2]
    field_simp [hpi, hs]
  · by_cases hxm1 : x = -1
    · subst hxm1
      norm_num [← hs2]
      field_simp [hpi, hs]
    · have hne1 : x - 1 ≠ 0 := by omega
      have hne2 : x + 1 ≠ 0 := by omega
      have hnot : ¬ (x = 1 ∨ x = -1) := fun h ↦ h.elim hx1 hxm1
      simp only [hne1, hne2, hnot, ↓reduceIte]
      ring

private lemma fourierWalkIntegral_add_two {M : ℝ} (hM : M ≠ 0) (n : ℕ) (x : ℤ) :
    fourierWalkIntegral M x (n + 3) =
      (1 / Real.sqrt (1 + M ^ 2)) *
        (fourierWalkIntegral M (x - 1) (n + 2) + fourierWalkIntegral M (x + 1) (n + 2)) -
        fourierWalkIntegral M x (n + 1) := by
  simp only [show n + 3 = (n + 2) + 1 from rfl, show n + 2 = (n + 1) + 1 from rfl,
    fourierWalkIntegral_succ_eq_chebyshev]
  set s := Real.sqrt (1 + M ^ 2)
  have hpt : ∀ p : ℝ,
      diracWalkChebyshev (n + 2) M p * Real.cos ((x : ℝ) * p) =
        (1 / s) * (diracWalkChebyshev (n + 1) M p * Real.cos (((x - 1 : ℤ) : ℝ) * p) +
          diracWalkChebyshev (n + 1) M p * Real.cos (((x + 1 : ℤ) : ℝ) * p)) -
          diracWalkChebyshev n M p * Real.cos ((x : ℝ) * p) := by
    intro p
    rw [diracWalkChebyshev_add_two n hM p, sub_mul]
    congr 1
    have hmul : 2 * Real.cos p / s * diracWalkChebyshev (n + 1) M p * Real.cos ((x : ℝ) * p) =
        (1 / s) * (diracWalkChebyshev (n + 1) M p *
          (2 * Real.cos p * Real.cos ((x : ℝ) * p))) := by
      ring
    rw [hmul, two_mul_cos_mul_cos_int]
    ring
  have hint : ∀ (m : ℕ) (y : ℤ),
      IntervalIntegrable (fun p : ℝ ↦ diracWalkChebyshev m M p * Real.cos ((y : ℝ) * p))
        volume (-Real.pi) Real.pi := fun m y ↦
    ((continuous_diracWalkChebyshev m hM).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have h1 := hint (n + 1) (x - 1)
  have h2 := hint (n + 1) (x + 1)
  have h0 := hint n x
  rw [intervalIntegral.integral_congr fun p _ ↦ hpt p,
    intervalIntegral.integral_sub ((h1.add h2).const_mul (1 / s)) h0,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 h2]
  ring

private lemma diracWalkKernel_eq_fourierWalkIntegral_succ {M : ℝ} (hM : M ≠ 0) :
    ∀ n : ℕ, (∀ x : ℤ, diracWalkKernel M x (n + 1) = fourierWalkIntegral M x (n + 1)) ∧
      (∀ x : ℤ, diracWalkKernel M x (n + 2) = fourierWalkIntegral M x (n + 2))
  | 0 => ⟨fun x ↦ (fourierWalkIntegral_one hM x).symm,
      fun x ↦ (fourierWalkIntegral_two hM x).symm⟩
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := diracWalkKernel_eq_fourierWalkIntegral_succ hM n
    refine ⟨ih2, fun x ↦ ?_⟩
    rw [show n + 1 + 2 = (n + 1) + 2 from rfl, diracWalkKernel_add_two M x (Nat.succ_pos n),
      ih2 (x - 1), ih2 (x + 1), ih1 x, ← fourierWalkIntegral_add_two hM n x]

/-- Exact Fourier integral representation of `diracWalkKernel M x t` on `[-π, π]` for any nonzero
mass parameter `M ≠ 0`, `1 ≤ t`, and `x : ℤ`. -/
theorem diracWalkKernel_eq_fourier_integral_of_ne_zero {M : ℝ} (hM : M ≠ 0) {t : ℕ} (ht : 1 ≤ t)
    (x : ℤ) :
    diracWalkKernel M x t =
      (M / (2 * Real.pi * Real.sqrt (1 + M ^ 2))) *
        ∫ p in (-Real.pi)..Real.pi,
          (Real.sin ((t : ℝ) * diracWalkDispersion M p) /
            Real.sin (diracWalkDispersion M p)) * Real.cos ((x : ℝ) * p) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  exact (diracWalkKernel_eq_fourierWalkIntegral_succ hM n).1 x

/-- Exact Fourier integral representation of `diracWalkKernel M x t` on `[-π, π]` for `0 < M`,
`1 ≤ t`, and `x : ℤ`. -/
theorem diracWalkKernel_eq_fourier_integral {M : ℝ} (hM : 0 < M) {t : ℕ} (ht : 1 ≤ t) (x : ℤ) :
    diracWalkKernel M x t =
      (M / (2 * Real.pi * Real.sqrt (1 + M ^ 2))) *
        ∫ p in (-Real.pi)..Real.pi,
          (Real.sin ((t : ℝ) * diracWalkDispersion M p) /
            Real.sin (diracWalkDispersion M p)) * Real.cos ((x : ℝ) * p) :=
  diracWalkKernel_eq_fourier_integral_of_ne_zero hM.ne' ht x

/-- Chebyshev-propagator form of the Fourier integral representation of
`diracWalkKernel M x (n + 1)` on `[-π, π]` for `M ≠ 0`. -/
theorem diracWalkKernel_eq_integral_diracWalkChebyshev {M : ℝ} (hM : M ≠ 0) (n : ℕ) (x : ℤ) :
    diracWalkKernel M x (n + 1) =
      (M / (2 * Real.pi * Real.sqrt (1 + M ^ 2))) *
        ∫ p in (-Real.pi)..Real.pi,
          diracWalkChebyshev n M p * Real.cos ((x : ℝ) * p) :=
  (diracWalkKernel_eq_fourierWalkIntegral_succ hM n).1 x

/-- Half-interval `[0, π]` Fourier integral representation of `diracWalkKernel M x t` for `0 < M`,
`1 ≤ t`, and `x : ℤ`, obtained by evenness of the integrand in `p`. -/
theorem diracWalkKernel_eq_fourier_integral_zero_pi {M : ℝ} (hM : 0 < M) {t : ℕ} (ht : 1 ≤ t)
    (x : ℤ) :
    diracWalkKernel M x t =
      (M / (Real.pi * Real.sqrt (1 + M ^ 2))) *
        ∫ p in (0 : ℝ)..Real.pi,
          (Real.sin ((t : ℝ) * diracWalkDispersion M p) /
            Real.sin (diracWalkDispersion M p)) * Real.cos ((x : ℝ) * p) := by
  rw [diracWalkKernel_eq_fourier_integral hM ht x]
  set f : ℝ → ℝ := fun p ↦
    (Real.sin ((t : ℝ) * diracWalkDispersion M p) /
      Real.sin (diracWalkDispersion M p)) * Real.cos ((x : ℝ) * p)
  have hf_cont : Continuous f := by
    have hω : Continuous (diracWalkDispersion M) := continuous_diracWalkDispersion M
    refine (Continuous.div (Real.continuous_sin.comp (continuous_const.mul hω))
      (Real.continuous_sin.comp hω) fun p ↦ sin_diracWalkDispersion_ne_zero hM.ne' p).mul ?_
    exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hf_even : ∀ p : ℝ, f (-p) = f p := by
    intro p
    simp [f, mul_neg]
  have hsplit : (∫ p in (-Real.pi)..Real.pi, f p) =
      (∫ p in (-Real.pi)..(0 : ℝ), f p) + ∫ p in (0 : ℝ)..Real.pi, f p :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hneg : (∫ p in (-Real.pi)..(0 : ℝ), f p) = ∫ p in (0 : ℝ)..Real.pi, f p := by
    have hcomp := intervalIntegral.integral_comp_neg f (a := -Real.pi) (b := (0 : ℝ))
    simp only [neg_zero, neg_neg] at hcomp
    rw [← hcomp]
    exact intervalIntegral.integral_congr fun p _ ↦ (hf_even p).symm
  rw [hsplit, hneg]
  ring

/-! ### Explicit `t = 3` Interference Formula and Sign Reversal -/

/-- Explicit evaluation of `diracWalkKernel M 0 3 = M * (1 - M²) / √(1 + M²)³`, exhibiting
two-path quantum interference at the origin at `t = 3`. -/
theorem diracWalkKernel_three_zero (M : ℝ) :
    diracWalkKernel M 0 3 = M * (1 - M ^ 2) / Real.sqrt (1 + M ^ 2) ^ 3 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, diracWalkKernel_add_two M 0 le_rfl,
    diracWalkKernel_two, diracWalkKernel_two, diracWalkKernel_one]
  norm_num
  set s := Real.sqrt (1 + M ^ 2)
  have hs : s ≠ 0 := (sqrt_one_add_sq_pos M).ne'
  have hs2 : s ^ 2 = 1 + M ^ 2 := Real.sq_sqrt (by positivity)
  have h1m2 : 1 + M ^ 2 = s ^ 2 := hs2.symm
  rw [h1m2]
  field_simp [hs]
  rw [hs2]
  ring

/-- Destructive interference at unit mass `M = 1`: the origin amplitude at `t = 3` vanishes
identically (`diracWalkKernel 1 0 3 = 0`) even though `(x, t) = (0, 3)` lies strictly inside the
light-cone with `0 + 3` odd. -/
theorem diracWalkKernel_three_zero_at_one :
    diracWalkKernel 1 0 3 = 0 := by
  rw [diracWalkKernel_three_zero]
  norm_num

/-- Sign reversal for `1 < M`: the origin amplitude `diracWalkKernel M 0 3` is strictly negative,
contrasting with nonnegative classical random-walk kernels. -/
theorem diracWalkKernel_three_zero_neg_of_one_lt {M : ℝ} (hM : 1 < M) :
    diracWalkKernel M 0 3 < 0 := by
  rw [diracWalkKernel_three_zero]
  have hnum : M * (1 - M ^ 2) < 0 := by nlinarith
  have hden : 0 < Real.sqrt (1 + M ^ 2) ^ 3 := pow_pos (sqrt_one_add_sq_pos M) 3
  exact div_neg_of_neg_of_pos hnum hden

/-- Quarter-period `[0, π / 2]` Fourier integral representation of `diracWalkKernel M x t` for
`0 < M`, `1 ≤ t`, and `Odd (x + t)`, obtained by reflection `p ↦ π - p` across `π / 2`. -/
theorem diracWalkKernel_eq_fourier_integral_zero_pi_div_two {M : ℝ} (hM : 0 < M) {t : ℕ}
    (ht : 1 ≤ t) {x : ℤ} (hodd : Odd (x + (t : ℤ))) :
    diracWalkKernel M x t =
      (2 * M / (Real.pi * Real.sqrt (1 + M ^ 2))) *
        ∫ p in (0 : ℝ)..(Real.pi / 2),
          (Real.sin ((t : ℝ) * diracWalkDispersion M p) /
            Real.sin (diracWalkDispersion M p)) * Real.cos ((x : ℝ) * p) := by
  rw [diracWalkKernel_eq_fourier_integral_zero_pi hM ht x]
  set f : ℝ → ℝ := fun p ↦
    (Real.sin ((t : ℝ) * diracWalkDispersion M p) /
      Real.sin (diracWalkDispersion M p)) * Real.cos ((x : ℝ) * p)
  have hf_cont : Continuous f := by
    have hω : Continuous (diracWalkDispersion M) := continuous_diracWalkDispersion M
    refine (Continuous.div (Real.continuous_sin.comp (continuous_const.mul hω))
      (Real.continuous_sin.comp hω) fun p ↦ sin_diracWalkDispersion_ne_zero hM.ne' p).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hf_symm : ∀ p : ℝ, f (Real.pi - p) = f p := by
    intro p
    let ω := diracWalkDispersion M p
    have hdisp : diracWalkDispersion M (Real.pi - p) = Real.pi - ω := by
      rw [diracWalkDispersion, Real.cos_pi_sub, neg_div, Real.arccos_neg]; rfl
    have hsin_t : Real.sin ((t : ℝ) * (Real.pi - ω)) =
        -((-1 : ℝ) ^ t * Real.sin ((t : ℝ) * ω)) := by rw [mul_sub, Real.sin_nat_mul_pi_sub]
    have hcos_x : Real.cos ((x : ℝ) * (Real.pi - p)) =
        (-1 : ℝ) ^ x * Real.cos ((x : ℝ) * p) := by rw [mul_sub, Real.cos_int_mul_pi_sub]
    have hsign : -((-1 : ℝ) ^ t * (-1 : ℝ) ^ x) = 1 := by
      rcases hodd with ⟨k, hk⟩
      rw [(zpow_natCast (-1 : ℝ) t).symm, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
        add_comm (t : ℤ) x, hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
        show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one, neg_neg]
    dsimp only [f]
    rw [hdisp, hsin_t, Real.sin_pi_sub, hcos_x]
    linear_combination ((Real.sin ((t : ℝ) * ω) / Real.sin ω) * Real.cos ((x : ℝ) * p)) * hsign
  have hsplit : (∫ p in (0 : ℝ)..Real.pi, f p) =
      (∫ p in (0 : ℝ)..(Real.pi / 2), f p) + ∫ p in (Real.pi / 2)..Real.pi, f p :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hhalf : (∫ p in (Real.pi / 2)..Real.pi, f p) = ∫ p in (0 : ℝ)..(Real.pi / 2), f p := by
    have hcomp := intervalIntegral.integral_comp_sub_left f Real.pi (a := (0 : ℝ))
      (b := Real.pi / 2)
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, sub_zero] at hcomp
    exact hcomp.symm.trans (intervalIntegral.integral_congr fun p _ ↦ hf_symm p)
  rw [hsplit, hhalf]; ring

/-! ### Companion Diagonal Propagator Kernel and Nonvanishing Conjecture -/

/-- Companion diagonal propagator kernel of the one-dimensional discrete Dirac walk on `ℤ` with
mass parameter `M : ℝ` at position `x : ℤ` and discrete time step `t : ℕ`. -/
noncomputable def diracWalkDiagKernel (M : ℝ) (x : ℤ) (t : ℕ) : ℝ :=
  if 1 ≤ t ∧ -(t : ℤ) + 2 ≤ x ∧ x ≤ (t : ℤ) ∧ Even (x + (t : ℤ)) then
    if x = (t : ℤ) then (1 + M ^ 2) ^ ((1 - (t : ℝ)) / 2)
    else
      let k := ((t : ℤ) + x - 2).toNat / 2
      (1 + M ^ 2) ^ ((1 - (t : ℝ)) / 2) * ∑ r ∈ Finset.Icc 1 (k + 1),
        (-1 : ℝ) ^ r * M ^ (2 * r) * (Nat.choose k r : ℝ) * (Nat.choose (t - 2 - k) (r - 1) : ℝ)
  else 0

/-- Definitional unfolding of `diracWalkDiagKernel`. -/
theorem diracWalkDiagKernel_def (M : ℝ) (x : ℤ) (t : ℕ) :
    diracWalkDiagKernel M x t =
      if 1 ≤ t ∧ -(t : ℤ) + 2 ≤ x ∧ x ≤ (t : ℤ) ∧ Even (x + (t : ℤ)) then
        if x = (t : ℤ) then (1 + M ^ 2) ^ ((1 - (t : ℝ)) / 2)
        else
          let k := ((t : ℤ) + x - 2).toNat / 2
          (1 + M ^ 2) ^ ((1 - (t : ℝ)) / 2) * ∑ r ∈ Finset.Icc 1 (k + 1),
            (-1 : ℝ) ^ r * M ^ (2 * r) * (Nat.choose k r : ℝ) *
              (Nat.choose (t - 2 - k) (r - 1) : ℝ)
      else 0 := by
  rfl

/-- At time `t = 0`, `diracWalkDiagKernel M x 0 = 0`. -/
@[simp, grind =]
theorem diracWalkDiagKernel_zero_right (M : ℝ) (x : ℤ) : diracWalkDiagKernel M x 0 = 0 := by
  simp [diracWalkDiagKernel]

/-- Initial value `diracWalkDiagKernel M 1 1 = 1` on the upper light-cone ray at `t = 1`. -/
@[simp, grind =]
theorem diracWalkDiagKernel_one_one (M : ℝ) : diracWalkDiagKernel M 1 1 = 1 := by
  simp [diracWalkDiagKernel]

/-- Upper light-cone diagonal value `diracWalkDiagKernel M t t = (1 + M ^ 2) ^ ((1 - t) / 2)` for
`1 ≤ t`. -/
theorem diracWalkDiagKernel_diag (M : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    diracWalkDiagKernel M (t : ℤ) t = (1 + M ^ 2) ^ ((1 - (t : ℝ)) / 2) := by
  have hev : Even ((t : ℤ) + (t : ℤ)) := ⟨(t : ℤ), rfl⟩
  have hlo : -(t : ℤ) + 2 ≤ (t : ℤ) := by omega
  simp [diracWalkDiagKernel, ht, hlo, hev]

/-- Open conjecture of F. Kuyanov and A. Slizkov (*Reviews in Mathematical Physics* 35 (2023),
2350022) asserting that at unit mass `M = 1`, both discrete Dirac walk propagator components are
nonvanishing at every interior parity-admissible lattice site `(x, t)` outside `(-3, 11)`,
`(5, 11)`, and the vertical lines `x = 0`, `x = 2`. -/
def DiracWalkNonvanishingConjecture : Prop :=
  ∀ (x : ℤ) (t : ℕ), 1 ≤ t → -(t : ℤ) + 2 < x → x < (t : ℤ) → Even (x + (t : ℤ)) →
    (x, (t : ℤ)) ≠ (-3, 11) → (x, (t : ℤ)) ≠ (5, 11) → x ≠ 0 → x ≠ 2 →
    diracWalkKernel 1 x (t - 1) ≠ 0 ∧ diracWalkDiagKernel 1 x t ≠ 0

/-- Equivalence unfolding `DiracWalkNonvanishingConjecture`. -/
theorem diracWalkNonvanishingConjecture_iff :
    DiracWalkNonvanishingConjecture ↔
      ∀ (x : ℤ) (t : ℕ), 1 ≤ t → -(t : ℤ) + 2 < x → x < (t : ℤ) → Even (x + (t : ℤ)) →
        (x, (t : ℤ)) ≠ (-3, 11) → (x, (t : ℤ)) ≠ (5, 11) → x ≠ 0 → x ≠ 2 →
        diracWalkKernel 1 x (t - 1) ≠ 0 ∧ diracWalkDiagKernel 1 x t ≠ 0 := by
  rfl

end Fourier
