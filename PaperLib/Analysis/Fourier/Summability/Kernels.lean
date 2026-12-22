module

public import Mathlib.Analysis.Fourier.AddCircle

import TauCeti.Analysis.Fourier.AddCircle

/-!
# Periodic Fourier Partial Sums, Summability Means, and Kernels on `AddCircle T`

This module defines symmetric Fourier partial sums, Cesàro–Fejér means, and Abel–Poisson radial
means on `AddCircle T` (`[Fact (0 < T)]`) together with the period-`T` Dirichlet, Fejér, and
Abel–Poisson kernels, and establishes their algebraic, trigonometric, rational, symmetry,
positivity, and continuity identities.

## Main declarations

* `AddCircle.circlePartialSum`, `AddCircle.circleCesaroMean`, `AddCircle.circleCesaroMean_eq_sum`,
  `AddCircle.circlePoissonMean`, `AddCircle.summable_circlePoissonMean_term`: periodic Fourier
  partial sums, Cesàro–Fejér means, and Abel–Poisson radial means.
* `AddCircle.circleDirichletKernel`, `AddCircle.circleFejerKernel`,
  `AddCircle.circlePoissonKernel`, `AddCircle.summable_circlePoissonKernel_term`: periodic
  Dirichlet, Fejér, and Abel–Poisson kernels and termwise summability of the Poisson series.
* `AddCircle.circleDirichletKernel_neg`, `AddCircle.circleDirichletKernel_im`,
  `AddCircle.circleFejerKernel_neg`, `AddCircle.circleFejerKernel_im`,
  `AddCircle.circlePoissonKernel_neg`, `AddCircle.circlePoissonKernel_im`: evenness and
  real-valuedness of the periodic kernels.
* `AddCircle.circleFejerKernel_eq_cesaro_dirichlet`,
  `AddCircle.sin_mul_circleDirichletKernel_coe`,
  `AddCircle.circleDirichletKernel_coe_of_sin_ne_zero`,
  `AddCircle.mul_sin_sq_circleFejerKernel_coe`,
  `AddCircle.circleFejerKernel_coe_of_sin_ne_zero`,
  `AddCircle.circlePoissonKernel_eq_div_norm_sq`, `AddCircle.circlePoissonKernel_coe_eq`,
  `AddCircle.circlePoissonKernel_re_pos`, `AddCircle.circlePoissonKernel_re_nonneg`,
  `AddCircle.continuous_circleDirichletKernel`, `AddCircle.continuous_circleFejerKernel`,
  `AddCircle.continuous_circlePoissonKernel`: closed-form identities, positivity, and continuity.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Finset

namespace AddCircle

/-! ### 1. Fourier Partial Sums, Summability Means, and Periodic Kernels -/

private lemma card_filter_natAbs_le {N : ℕ} {k : ℤ} (hk : k ∈ Finset.Ioo (-(N : ℤ)) N) :
    #{m ∈ Finset.range N | k.natAbs ≤ m} = N - k.natAbs ∧
      ((N : ℝ)⁻¹ : ℂ) * ((N - k.natAbs : ℕ) : ℂ) = ((1 - |(k : ℝ)| / N : ℝ) : ℂ) := by
  rw [Finset.mem_Ioo] at hk
  have hlt : k.natAbs < N := by omega
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  have hfilt : {m ∈ Finset.range N | k.natAbs ≤ m} = Finset.Ico k.natAbs N := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]
  refine ⟨by rw [hfilt, Nat.card_Ico], ?_⟩
  have hcoef : (N : ℝ)⁻¹ * ((N - k.natAbs : ℕ) : ℝ) = 1 - |(k : ℝ)| / N := by
    rw [Nat.cast_sub hlt.le, Nat.cast_natAbs, Int.cast_abs]; field_simp [hN_ne]
  exact_mod_cast hcoef

private lemma summable_abs_pow_natAbs {r : ℝ} (hr : |r| < 1) :
    Summable fun k : ℤ ↦ |r| ^ k.natAbs :=
  Summable.of_nat_of_neg (by simpa using summable_geometric_of_lt_one (abs_nonneg r) hr)
    (by simpa using summable_geometric_of_lt_one (abs_nonneg r) hr)

section Means

variable {T : ℝ} [hT : Fact (0 < T)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The `N`-th symmetric Fourier partial sum `(S_N f)(x) = ∑_{k = -N}^N e_k(x) • f̂(k)`. -/
def circlePartialSum (N : ℕ) (f : AddCircle T → E) (x : AddCircle T) : E :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, fourier k x • fourierCoeff f k

/-- Function-level definitional formula for `AddCircle.circlePartialSum`. -/
theorem circlePartialSum_def (N : ℕ) (f : AddCircle T → E) :
    circlePartialSum N f =
      fun x ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, fourier k x • fourierCoeff f k := by rfl

/-- Pointwise evaluation formula for `AddCircle.circlePartialSum`. -/
@[grind =] theorem circlePartialSum_apply (N : ℕ) (f : AddCircle T → E) (x : AddCircle T) :
    circlePartialSum N f x = ∑ k ∈ Finset.Icc (-(N : ℤ)) N, fourier k x • fourierCoeff f k := by
  rfl

/-- The `0`-th symmetric Fourier partial sum equals the `0`-th Fourier coefficient. -/
@[simp, grind =] theorem circlePartialSum_zero_left (f : AddCircle T → E) (x : AddCircle T) :
    circlePartialSum 0 f x = fourierCoeff f 0 := by simp [circlePartialSum]

/-- Every symmetric Fourier partial sum of the zero function is zero. -/
@[simp, grind =] theorem circlePartialSum_zero_fun (N : ℕ) (x : AddCircle T) :
    circlePartialSum N (0 : AddCircle T → E) x = 0 := by simp [circlePartialSum, fourierCoeff]

/-- The `N`-th Cesàro–Fejér mean `(σ_N f)(x) = N⁻¹ • ∑_{m = 0}^{N - 1} (S_m f)(x)`
(`0` at `N = 0`). -/
def circleCesaroMean (N : ℕ) (f : AddCircle T → E) (x : AddCircle T) : E :=
  ((N : ℝ)⁻¹ : ℂ) • ∑ m ∈ Finset.range N, circlePartialSum m f x

/-- Function-level definitional formula for `AddCircle.circleCesaroMean`. -/
theorem circleCesaroMean_def (N : ℕ) (f : AddCircle T → E) :
    circleCesaroMean N f =
      fun x ↦ ((N : ℝ)⁻¹ : ℂ) • ∑ m ∈ Finset.range N, circlePartialSum m f x := by rfl

/-- Pointwise evaluation formula for `AddCircle.circleCesaroMean`. -/
@[grind =] theorem circleCesaroMean_apply (N : ℕ) (f : AddCircle T → E) (x : AddCircle T) :
    circleCesaroMean N f x = ((N : ℝ)⁻¹ : ℂ) • ∑ m ∈ Finset.range N, circlePartialSum m f x := by
  rfl

/-- The `0`-th Cesàro–Fejér mean vanishes identically. -/
@[simp, grind =] theorem circleCesaroMean_zero_left (f : AddCircle T → E) (x : AddCircle T) :
    circleCesaroMean 0 f x = 0 := by simp [circleCesaroMean]

/-- Every Cesàro–Fejér mean of the zero function is zero. -/
@[simp, grind =] theorem circleCesaroMean_zero_fun (N : ℕ) (x : AddCircle T) :
    circleCesaroMean N (0 : AddCircle T → E) x = 0 := by simp [circleCesaroMean]

/-- **Bartlett triangular-weight expansion** of `AddCircle.circleCesaroMean` for all `N : ℕ`. -/
theorem circleCesaroMean_eq_sum (N : ℕ) (f : AddCircle T → E) (x : AddCircle T) :
    circleCesaroMean N f x =
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
        ((1 - |(k : ℝ)| / N : ℝ) : ℂ) • (fourier k x • fourierCoeff f k) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hexp (m : ℕ) (hm : m ∈ Finset.range N) :
      circlePartialSum m f x =
        ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
          if k.natAbs ≤ m then fourier k x • fourierCoeff f k else 0 := by
    rw [Finset.mem_range] at hm; rw [circlePartialSum_apply, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioo]; omega
  rw [circleCesaroMean_apply, Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hcard, hcoef⟩ := card_filter_natAbs_le hk
  rw [← Finset.sum_filter, Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hcoef]

/-- The Abel–Poisson radial mean `(P_r f)(x) = ∑_{k ∈ ℤ} r^{|k|} e_k(x) • f̂(k)` for `|r| < 1`,
and `0` for `1 ≤ |r|`. -/
def circlePoissonMean (r : ℝ) (f : AddCircle T → E) (x : AddCircle T) : E :=
  if |r| < 1 then ∑' k : ℤ, ((r ^ k.natAbs : ℝ) : ℂ) • (fourier k x • fourierCoeff f k) else 0

/-- Function-level definitional formula for `AddCircle.circlePoissonMean`. -/
theorem circlePoissonMean_def (r : ℝ) (f : AddCircle T → E) :
    circlePoissonMean r f = fun x ↦
      if |r| < 1 then ∑' k : ℤ, ((r ^ k.natAbs : ℝ) : ℂ) • (fourier k x • fourierCoeff f k)
      else 0 := by rfl

/-- Series evaluation of `AddCircle.circlePoissonMean` when `|r| < 1`. -/
theorem circlePoissonMean_of_abs_lt_one {r : ℝ} (hr : |r| < 1) (f : AddCircle T → E)
    (x : AddCircle T) :
    circlePoissonMean r f x =
      ∑' k : ℤ, ((r ^ k.natAbs : ℝ) : ℂ) • (fourier k x • fourierCoeff f k) := by
  simp [circlePoissonMean, hr]

/-- Outside the open unit disk (`1 ≤ |r|`), `AddCircle.circlePoissonMean r f` vanishes. -/
@[simp, grind =] theorem circlePoissonMean_of_one_le_abs {r : ℝ} (hr : 1 ≤ |r|)
    (f : AddCircle T → E) (x : AddCircle T) : circlePoissonMean r f x = 0 := by
  simp [circlePoissonMean, not_lt.mpr hr]

/-- At radius `r = 0`, `AddCircle.circlePoissonMean 0 f` evaluates to `fourierCoeff f 0`. -/
@[simp, grind =] theorem circlePoissonMean_zero_left (f : AddCircle T → E) (x : AddCircle T) :
    circlePoissonMean 0 f x = fourierCoeff f 0 := by
  rw [circlePoissonMean_of_abs_lt_one (by simp), tsum_eq_single 0 fun k hk ↦ by
    rw [zero_pow (Int.natAbs_ne_zero.mpr hk)]; simp]
  simp

/-- Every Abel–Poisson radial mean of the zero function is zero. -/
@[simp, grind =] theorem circlePoissonMean_zero_fun (r : ℝ) (x : AddCircle T) :
    circlePoissonMean r (0 : AddCircle T → E) x = 0 := by simp [circlePoissonMean, fourierCoeff]

/-- Absolute summability of the series defining `AddCircle.circlePoissonMean` for `|r| < 1`. -/
theorem summable_circlePoissonMean_term {r : ℝ} (hr : |r| < 1) (f : AddCircle T → E)
    (x : AddCircle T) :
    Summable fun k : ℤ ↦ ‖((r ^ k.natAbs : ℝ) : ℂ) • (fourier k x • fourierCoeff f k)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_abs_pow_natAbs hr).mul_right (∫ y, ‖f y‖ ∂haarAddCircle))
  rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_pow, fourier_apply,
    Circle.norm_coe, one_mul]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) (by positivity)
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]

end Means

section KernelsBasic

variable {T : ℝ}

/-- The period-`T` symmetric **Dirichlet kernel** `D_N^T(x) = ∑_{k = -N}^N e_k(x)`. -/
def circleDirichletKernel (N : ℕ) (x : AddCircle T) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) N, fourier k x

/-- Function-level definitional formula for `AddCircle.circleDirichletKernel`. -/
theorem circleDirichletKernel_def (N : ℕ) :
    circleDirichletKernel (T := T) N = fun x ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, fourier k x := by
  rfl

/-- The `0`-th Dirichlet kernel is identically `1`. -/
@[simp, grind =] theorem circleDirichletKernel_zero_left (x : AddCircle T) :
    circleDirichletKernel 0 x = 1 := by simp [circleDirichletKernel]

/-- Value of `AddCircle.circleDirichletKernel` at `0 : AddCircle T` (`D_N^T(0) = 2 N + 1`). -/
@[simp, grind =] theorem circleDirichletKernel_zero_right (N : ℕ) :
    circleDirichletKernel N (0 : AddCircle T) = 2 * (N : ℂ) + 1 := by
  simp only [circleDirichletKernel, fourier_eval_zero, Finset.sum_const, Int.card_Icc,
    sub_neg_eq_add, nsmul_eq_mul, mul_one, show ((N : ℤ) + 1 + N).toNat = 2 * N + 1 by omega]
  push_cast; ring

/-- The period-`T` **Fejér kernel** `K_N^T(x) = ∑_{|k| < N} (1 - |k| / N) e_k(x)` (`0` at
`N = 0`). -/
def circleFejerKernel (N : ℕ) (x : AddCircle T) : ℂ :=
  ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, ((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourier k x

/-- Function-level definitional formula for `AddCircle.circleFejerKernel`. -/
theorem circleFejerKernel_def (N : ℕ) :
    circleFejerKernel (T := T) N =
      fun x ↦ ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, ((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourier k x := by
  rfl

/-- The `0`-th Fejér kernel vanishes identically. -/
@[simp, grind =] theorem circleFejerKernel_zero_left (x : AddCircle T) :
    circleFejerKernel 0 x = 0 := by simp [circleFejerKernel]

/-- The `1`-st Fejér kernel is identically `1`. -/
@[simp, grind =] theorem circleFejerKernel_one_left (x : AddCircle T) :
    circleFejerKernel 1 x = 1 := by
  have hset : Finset.Ioo (-((1 : ℕ) : ℤ)) (1 : ℕ) = {0} := by ext k; simp; omega
  rw [circleFejerKernel, hset]; simp

/-- The period-`T` **Abel–Poisson kernel** `P_r^T(x) = ∑_{k ∈ ℤ} r^{|k|} e_k(x)` for `|r| < 1`
(`0` for `1 ≤ |r|`). -/
def circlePoissonKernel (r : ℝ) (x : AddCircle T) : ℂ :=
  if |r| < 1 then ∑' k : ℤ, ((r ^ k.natAbs : ℝ) : ℂ) * fourier k x else 0

/-- Function-level definitional formula for `AddCircle.circlePoissonKernel`. -/
theorem circlePoissonKernel_def (r : ℝ) :
    circlePoissonKernel (T := T) r = fun x ↦
      if |r| < 1 then ∑' k : ℤ, ((r ^ k.natAbs : ℝ) : ℂ) * fourier k x else 0 := by rfl

/-- Series evaluation of `AddCircle.circlePoissonKernel` when `|r| < 1`. -/
theorem circlePoissonKernel_of_abs_lt_one {r : ℝ} (hr : |r| < 1) (x : AddCircle T) :
    circlePoissonKernel r x = ∑' k : ℤ, ((r ^ k.natAbs : ℝ) : ℂ) * fourier k x := by
  simp [circlePoissonKernel, hr]

/-- Outside the open unit disk (`1 ≤ |r|`), `AddCircle.circlePoissonKernel r` vanishes. -/
@[simp, grind =] theorem circlePoissonKernel_of_one_le_abs {r : ℝ} (hr : 1 ≤ |r|)
    (x : AddCircle T) : circlePoissonKernel r x = 0 := by
  simp [circlePoissonKernel, not_lt.mpr hr]

/-- At radius `r = 0`, `AddCircle.circlePoissonKernel 0` is identically `1`. -/
@[simp, grind =] theorem circlePoissonKernel_zero_left (x : AddCircle T) :
    circlePoissonKernel 0 x = 1 := by
  rw [circlePoissonKernel_of_abs_lt_one (by simp), tsum_eq_single 0 fun k hk ↦ by
    rw [zero_pow (Int.natAbs_ne_zero.mpr hk)]; simp]
  simp

/-! ### 2. Closed-Form Kernel Identities, Positivity, and Continuity -/

private lemma fourier_apply_neg_eq (k : ℤ) (x : AddCircle T) :
    fourier k (-x) = fourier (-k) x := by
  rw [fourier_apply, fourier_apply, smul_neg, neg_smul]

/-- Evenness of `AddCircle.circleDirichletKernel`. -/
@[simp, grind =] theorem circleDirichletKernel_neg (N : ℕ) (x : AddCircle T) :
    circleDirichletKernel N (-x) = circleDirichletKernel N x := by
  simp_rw [circleDirichletKernel, fourier_apply_neg_eq]
  refine Finset.sum_nbij (fun k ↦ -k) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ (fun _ _ ↦ rfl)
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨-k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), neg_neg k⟩

/-- Complex conjugation fixes `AddCircle.circleDirichletKernel`. -/
@[simp] theorem conj_circleDirichletKernel (N : ℕ) (x : AddCircle T) :
    conj (circleDirichletKernel N x) = circleDirichletKernel N x := by
  have h : conj (circleDirichletKernel N x) = circleDirichletKernel N (-x) := by
    simp only [circleDirichletKernel, map_sum, ← fourier_neg, fourier_apply_neg_eq]
  exact h.trans (circleDirichletKernel_neg N x)

/-- Real-valuedness of `AddCircle.circleDirichletKernel`. -/
@[simp, grind =] theorem circleDirichletKernel_im (N : ℕ) (x : AddCircle T) :
    (circleDirichletKernel N x).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_circleDirichletKernel N x)

/-- Coercion of the real part of `AddCircle.circleDirichletKernel` recovers the kernel value. -/
theorem ofReal_re_circleDirichletKernel (N : ℕ) (x : AddCircle T) :
    ((circleDirichletKernel N x).re : ℂ) = circleDirichletKernel N x :=
  Complex.conj_eq_iff_re.mp (conj_circleDirichletKernel N x)

/-- Evenness of `AddCircle.circleFejerKernel`. -/
@[simp, grind =] theorem circleFejerKernel_neg (N : ℕ) (x : AddCircle T) :
    circleFejerKernel N (-x) = circleFejerKernel N x := by
  simp_rw [circleFejerKernel, fourier_apply_neg_eq]
  refine Finset.sum_nbij (fun k ↦ -k) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ (fun _ _ ↦ by simp)
  · intro k hk; simp only [Finset.mem_Ioo] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_coe, Finset.mem_Ioo] at hk
    exact ⟨-k, Finset.mem_coe.mpr (Finset.mem_Ioo.mpr (by omega)), neg_neg k⟩

/-- Complex conjugation fixes `AddCircle.circleFejerKernel`. -/
@[simp] theorem conj_circleFejerKernel (N : ℕ) (x : AddCircle T) :
    conj (circleFejerKernel N x) = circleFejerKernel N x := by
  have h : conj (circleFejerKernel N x) = circleFejerKernel N (-x) := by
    simp only [circleFejerKernel, map_sum, map_mul, Complex.conj_ofReal, ← fourier_neg,
      fourier_apply_neg_eq]
  exact h.trans (circleFejerKernel_neg N x)

/-- Real-valuedness of `AddCircle.circleFejerKernel`. -/
@[simp, grind =] theorem circleFejerKernel_im (N : ℕ) (x : AddCircle T) :
    (circleFejerKernel N x).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_circleFejerKernel N x)

/-- Coercion of the real part of `AddCircle.circleFejerKernel` recovers the kernel value. -/
theorem ofReal_re_circleFejerKernel (N : ℕ) (x : AddCircle T) :
    ((circleFejerKernel N x).re : ℂ) = circleFejerKernel N x :=
  Complex.conj_eq_iff_re.mp (conj_circleFejerKernel N x)

/-- Termwise summability of the series defining `AddCircle.circlePoissonKernel` for `|r| < 1`. -/
theorem summable_circlePoissonKernel_term {r : ℝ} (hr : |r| < 1) (x : AddCircle T) :
    Summable fun k : ℤ ↦ ((r ^ k.natAbs : ℝ) : ℂ) * fourier k x := by
  refine Summable.of_norm_bounded (summable_abs_pow_natAbs hr) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, fourier_apply, Circle.norm_coe,
    mul_one]

/-- Evenness of `AddCircle.circlePoissonKernel`. -/
@[simp, grind =] theorem circlePoissonKernel_neg (r : ℝ) (x : AddCircle T) :
    circlePoissonKernel r (-x) = circlePoissonKernel r x := by
  by_cases hr : |r| < 1
  · rw [circlePoissonKernel_of_abs_lt_one hr, circlePoissonKernel_of_abs_lt_one hr,
      ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [Equiv.neg_apply, Int.natAbs_neg, fourier_apply_neg_eq, neg_neg]
  · simp [circlePoissonKernel, hr]

/-- Complex conjugation fixes `AddCircle.circlePoissonKernel`. -/
@[simp] theorem conj_circlePoissonKernel (r : ℝ) (x : AddCircle T) :
    conj (circlePoissonKernel r x) = circlePoissonKernel r x := by
  by_cases hr : |r| < 1
  · have h : conj (circlePoissonKernel r x) = circlePoissonKernel r (-x) := by
      rw [circlePoissonKernel_of_abs_lt_one hr, circlePoissonKernel_of_abs_lt_one hr,
        ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
      exact tsum_congr fun k ↦ by simp
    exact h.trans (circlePoissonKernel_neg r x)
  · simp [circlePoissonKernel, hr]

/-- Real-valuedness of `AddCircle.circlePoissonKernel`. -/
@[simp, grind =] theorem circlePoissonKernel_im (r : ℝ) (x : AddCircle T) :
    (circlePoissonKernel r x).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_circlePoissonKernel r x)

/-- Coercion of the real part of `AddCircle.circlePoissonKernel` recovers the kernel value. -/
theorem ofReal_re_circlePoissonKernel (r : ℝ) (x : AddCircle T) :
    ((circlePoissonKernel r x).re : ℂ) = circlePoissonKernel r x :=
  Complex.conj_eq_iff_re.mp (conj_circlePoissonKernel r x)

/-- **Cesàro–Dirichlet representation** of `AddCircle.circleFejerKernel`. -/
theorem circleFejerKernel_eq_cesaro_dirichlet (N : ℕ) (x : AddCircle T) :
    circleFejerKernel N x =
      ((N : ℝ)⁻¹ : ℂ) * ∑ m ∈ Finset.range N, circleDirichletKernel m x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hexp (m : ℕ) (hm : m ∈ Finset.range N) :
      circleDirichletKernel m x =
        ∑ k ∈ Finset.Ioo (-(N : ℤ)) N, if k.natAbs ≤ m then fourier k x else 0 := by
    rw [Finset.mem_range] at hm; rw [circleDirichletKernel, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioo]; omega
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum, circleFejerKernel]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hcard, hcoef⟩ := card_filter_natAbs_le hk
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, ← mul_assoc, hcoef]

/-- Value of `AddCircle.circleFejerKernel` at `0 : AddCircle T` (`K_N^T(0) = N`). -/
@[simp, grind =] theorem circleFejerKernel_zero_right (N : ℕ) :
    circleFejerKernel N (0 : AddCircle T) = N := by
  have hsum (k : ℕ) : ∑ m ∈ Finset.range k, (2 * (m : ℂ) + 1) = (k : ℂ) ^ 2 := by
    induction k with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [circleFejerKernel_eq_cesaro_dirichlet]
  simp only [circleDirichletKernel_zero_right]
  rw [hsum N]; push_cast; field_simp [hN_ne]

private lemma fourier_coe_re (k : ℤ) (t : ℝ) :
    (fourier k (t : AddCircle T)).re = Real.cos (2 * Real.pi * k * t / T) := by
  rw [fourier_coe_apply, show 2 * (Real.pi : ℂ) * Complex.I * k * t / (T : ℂ) =
      ((2 * Real.pi * k * t / T : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- **Trigonometric telescoping identity** for `AddCircle.circleDirichletKernel`. -/
theorem sin_mul_circleDirichletKernel_coe (N : ℕ) (t : ℝ) :
    (Real.sin (Real.pi * t / T) : ℂ) * circleDirichletKernel N (t : AddCircle T) =
      Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t / T) := by
  rw [← ofReal_re_circleDirichletKernel, ← Complex.ofReal_mul]; congr 1
  induction N with
  | zero => simp [circleDirichletKernel]
  | succ k ih =>
    have hset : Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ) =
        insert (-((k + 1 : ℕ) : ℤ)) (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) k)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm₁ : -((k + 1 : ℕ) : ℤ) ∉ insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) k) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm₂ : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) k := by simp only [Finset.mem_Icc]; omega
    have hre : (circleDirichletKernel (k + 1) (t : AddCircle T)).re =
        (circleDirichletKernel k (t : AddCircle T)).re +
          2 * Real.cos (2 * ((k : ℝ) + 1) * Real.pi * t / T) := by
      simp only [circleDirichletKernel, hset, Finset.sum_insert hm₁, Finset.sum_insert hm₂,
        Complex.add_re, fourier_coe_re]
      rw [show 2 * Real.pi * ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) * t / T =
            -(2 * ((k : ℝ) + 1) * Real.pi * t / T) by push_cast; ring,
          show 2 * Real.pi * (((k + 1 : ℕ) : ℤ) : ℝ) * t / T =
            2 * ((k : ℝ) + 1) * Real.pi * t / T by push_cast; ring, Real.cos_neg]
      ring
    rw [hre, mul_add, ih]
    set A : ℝ := Real.pi * t / T
    set B : ℝ := 2 * ((k : ℝ) + 1) * Real.pi * t / T
    rw [show Real.sin A * (2 * Real.cos B) = Real.sin (B + A) - Real.sin (B - A) by
          rw [Real.sin_add, Real.sin_sub]; ring,
        show B - A = (2 * (k : ℝ) + 1) * Real.pi * t / T by simp only [A, B]; ring,
        show B + A = (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * t / T by
          simp only [A, B, Nat.cast_add, Nat.cast_one]; ring]
    ring

/-- **Closed-form trigonometric quotient** for `AddCircle.circleDirichletKernel` when
`sin (π t / T) ≠ 0`. -/
theorem circleDirichletKernel_coe_of_sin_ne_zero (N : ℕ) {t : ℝ}
    (ht : Real.sin (Real.pi * t / T) ≠ 0) :
    circleDirichletKernel N (t : AddCircle T) =
      ((Real.sin ((2 * (N : ℝ) + 1) * Real.pi * t / T) / Real.sin (Real.pi * t / T) : ℝ) : ℂ) := by
  have htc : (Real.sin (Real.pi * t / T) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  apply mul_left_cancel₀ htc
  rw [sin_mul_circleDirichletKernel_coe, Complex.ofReal_div, mul_div_cancel₀ _ htc]

/-- **Cleared-denominator trigonometric identity** for `AddCircle.circleFejerKernel`. -/
theorem mul_sin_sq_circleFejerKernel_coe (N : ℕ) (t : ℝ) :
    (((N : ℝ) * Real.sin (Real.pi * t / T) ^ 2 : ℝ) : ℂ) *
      circleFejerKernel N (t : AddCircle T) =
        ((Real.sin ((N : ℝ) * Real.pi * t / T) ^ 2 : ℝ) : ℂ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [circleFejerKernel_eq_cesaro_dirichlet]
  have h1 : (((N : ℝ) * Real.sin (Real.pi * t / T) ^ 2 : ℝ) : ℂ) * (((N : ℝ)⁻¹ : ℂ)) =
      (Real.sin (Real.pi * t / T) : ℂ) ^ 2 := by push_cast; field_simp [hN_ne]
  rw [← mul_assoc, h1, Finset.mul_sum, Finset.sum_congr rfl fun m _ ↦
    show (Real.sin (Real.pi * t / T) : ℂ) ^ 2 * circleDirichletKernel m (t : AddCircle T) =
      (Real.sin (Real.pi * t / T) : ℂ) *
        ((Real.sin (Real.pi * t / T) : ℂ) * circleDirichletKernel m (t : AddCircle T)) by ring]
  simp_rw [sin_mul_circleDirichletKernel_coe, ← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum]; congr 1
  set θ : ℝ := Real.pi * t / T
  have hstep (m : ℕ) :
      Real.sin θ * Real.sin ((2 * (m : ℝ) + 1) * Real.pi * t / T) =
        Real.sin (((m + 1 : ℕ) : ℝ) * θ) ^ 2 - Real.sin ((m : ℝ) * θ) ^ 2 := by
    rw [show (2 * (m : ℝ) + 1) * Real.pi * t / T = 2 * ((m : ℝ) * θ) + θ by simp only [θ]; ring,
        show ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ by push_cast; ring,
        Real.sin_add, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul']
    linear_combination -Real.sin ((m : ℝ) * θ) ^ 2 * Real.sin_sq_add_cos_sq θ
  simp_rw [hstep]
  rw [Finset.sum_range_sub fun m : ℕ ↦ Real.sin ((m : ℝ) * θ) ^ 2]
  simp only [θ, Nat.cast_zero, zero_mul, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero]
  ring_nf

/-- **Closed-form trigonometric quotient** for `AddCircle.circleFejerKernel` (`0 < N` and
`sin (π t / T) ≠ 0`). -/
theorem circleFejerKernel_coe_of_sin_ne_zero {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : Real.sin (Real.pi * t / T) ≠ 0) :
    circleFejerKernel N (t : AddCircle T) =
      (((N : ℝ)⁻¹ *
        (Real.sin ((N : ℝ) * Real.pi * t / T) / Real.sin (Real.pi * t / T)) ^ 2 : ℝ) : ℂ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hfac : (((N : ℝ) * Real.sin (Real.pi * t / T) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hN_ne (pow_ne_zero 2 ht))
  apply mul_left_cancel₀ hfac
  rw [mul_sin_sq_circleFejerKernel_coe, ← Complex.ofReal_mul]
  congr 1; field_simp [hN_ne, ht]

private lemma fourier_natCast_eq_pow (n : ℕ) (x : AddCircle T) :
    fourier (n : ℤ) x = (fourier 1 x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

private lemma inv_one_sub_add_conj_mul_inv_one_sub_conj {z : ℂ}
    (hz : 1 - z ≠ 0) (hcz : 1 - conj z ≠ 0) :
    (1 - z)⁻¹ + conj z * (1 - conj z)⁻¹ = (1 - z * conj z) / ((1 - z) * (1 - conj z)) := by
  field_simp [hz, hcz]
  ring

private lemma tsum_poisson_complex {z : ℂ} {r : ℝ}
    (hz_norm : ‖z‖ < 1) (hzz : z * conj z = ((r ^ 2 : ℝ) : ℂ)) :
    (∑' n : ℕ, z ^ n) + ∑' n : ℕ, conj z * (conj z) ^ n =
      (((1 - r ^ 2) / ‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
  have hcz_norm : ‖conj z‖ < 1 := by simpa only [Complex.norm_conj] using hz_norm
  have hz_ne : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := h ▸ hz_norm; rw [norm_one] at this; exact lt_irrefl 1 this
  have hcz_ne : 1 - conj z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := h ▸ hcz_norm; rw [norm_one] at this; exact lt_irrefl 1 this
  have hden : (1 - z) * (1 - conj z) = ((‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
    have hmul := Complex.mul_conj' (1 - z)
    rw [map_sub, map_one, ← Complex.ofReal_pow] at hmul
    exact hmul
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hz_norm,
    tsum_geometric_of_norm_lt_one hcz_norm,
    inv_one_sub_add_conj_mul_inv_one_sub_conj hz_ne hcz_ne,
    hzz, hden, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]

private lemma tsum_int_split_poisson {r : ℝ} {u : ℂ} (hr : |r| < 1) (hu : ‖u‖ = 1)
    (f : ℤ → ℂ)
    (hpos : ∀ n : ℕ, f (n : ℤ) = ((r : ℂ) * u) ^ n)
    (hneg : ∀ n : ℕ, f (-(n + 1 : ℤ)) = conj ((r : ℂ) * u) * (conj ((r : ℂ) * u)) ^ n) :
    (∑' k : ℤ, f k) = (((1 - r ^ 2) / ‖1 - (r : ℂ) * u‖ ^ 2 : ℝ) : ℂ) := by
  set z : ℂ := (r : ℂ) * u
  have hz_norm : ‖z‖ < 1 := by
    simpa only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu, mul_one] using hr
  have hcz_norm : ‖conj z‖ < 1 := by simpa only [Complex.norm_conj] using hz_norm
  have hf₁ : Summable fun n : ℕ ↦ f (n : ℤ) := by
    simp_rw [hpos]; exact summable_geometric_of_norm_lt_one hz_norm
  have hf₂ : Summable fun n : ℕ ↦ f (-(n + 1 : ℤ)) := by
    simp_rw [hneg]; exact (summable_geometric_of_norm_lt_one hcz_norm).mul_left (conj z)
  have hzz : z * conj z = ((r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_inj]
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu, mul_one, sq_abs]
  rw [tsum_of_nat_of_neg_add_one hf₁ hf₂]
  simp_rw [hpos, hneg]
  exact tsum_poisson_complex hz_norm hzz

/-- **Rational closed form** of `AddCircle.circlePoissonKernel` on `AddCircle T` for `|r| < 1`. -/
theorem circlePoissonKernel_eq_div_norm_sq {r : ℝ} (hr : |r| < 1) (x : AddCircle T) :
    circlePoissonKernel r x =
      (((1 - r ^ 2) / ‖1 - (r : ℂ) * fourier 1 x‖ ^ 2 : ℝ) : ℂ) := by
  rw [circlePoissonKernel_of_abs_lt_one hr]
  refine tsum_int_split_poisson hr (by rw [fourier_apply, Circle.norm_coe]) _ (fun n ↦ ?_)
    (fun n ↦ ?_)
  · rw [Int.natAbs_natCast, Complex.ofReal_pow, fourier_natCast_eq_pow, mul_pow]
  · have hnat : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
    have hint : (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hnat, hint, fourier_neg, fourier_natCast_eq_pow, Complex.ofReal_pow, map_pow, ← mul_pow,
      map_mul, Complex.conj_ofReal, pow_succ']

/-- **Trigonometric rational closed form** of `AddCircle.circlePoissonKernel` at `(t : AddCircle T)`
for `|r| < 1`. -/
theorem circlePoissonKernel_coe_eq {r : ℝ} (hr : |r| < 1) (t : ℝ) :
    circlePoissonKernel r (t : AddCircle T) =
      (((1 - r ^ 2) / (1 - 2 * r * Real.cos (2 * Real.pi * t / T) + r ^ 2) : ℝ) : ℂ) := by
  rw [circlePoissonKernel_eq_div_norm_sq hr]; congr 2
  set θ : ℝ := 2 * Real.pi * t / T
  have h1 : 1 - (r : ℂ) * fourier 1 (t : AddCircle T) =
      ((1 - r * Real.cos θ : ℝ) : ℂ) + ((-(r * Real.sin θ) : ℝ) : ℂ) * Complex.I := by
    rw [TauCeti.fourier_coe_apply_eq_cos_add_sin, Int.cast_one, mul_one,
      Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  rw [h1, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ

/-- Value of `AddCircle.circlePoissonKernel` at `0 : AddCircle T` for `|r| < 1`. -/
theorem circlePoissonKernel_zero_right {r : ℝ} (hr : |r| < 1) :
    circlePoissonKernel r (0 : AddCircle T) = (((1 + r) / (1 - r) : ℝ) : ℂ) := by
  have hr1 : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr).2]
  rw [show (0 : AddCircle T) = ((0 : ℝ) : AddCircle T) by simp, circlePoissonKernel_coe_eq hr]
  congr 1; simp only [mul_zero, zero_div, Real.cos_zero, mul_one]
  rw [show 1 - 2 * r + r ^ 2 = (1 - r) ^ 2 by ring]; field_simp [hr1]; ring

/-- Strict positivity `0 < (circlePoissonKernel r x).re` on `AddCircle T` whenever `|r| < 1`. -/
theorem circlePoissonKernel_re_pos {r : ℝ} (hr : |r| < 1) (x : AddCircle T) :
    0 < (circlePoissonKernel r x).re := by
  rw [circlePoissonKernel_eq_div_norm_sq hr, Complex.ofReal_re]
  have hne : 1 - (r : ℂ) * fourier 1 x ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hnorm := congrArg norm h
    simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_apply,
      Circle.norm_coe, mul_one] at hnorm
    linarith
  exact div_pos (by nlinarith [abs_lt.mp hr]) (pow_pos (norm_pos_iff.mpr hne) 2)

/-- Nonnegativity `0 ≤ (circlePoissonKernel r x).re` for all `r : ℝ` and `x : AddCircle T`. -/
theorem circlePoissonKernel_re_nonneg (r : ℝ) (x : AddCircle T) :
    0 ≤ (circlePoissonKernel r x).re := by
  by_cases hr : |r| < 1
  · exact (circlePoissonKernel_re_pos hr x).le
  · simp [circlePoissonKernel, hr]

/-- Continuity of `AddCircle.circleDirichletKernel N` on `AddCircle T`. -/
@[fun_prop] theorem continuous_circleDirichletKernel (N : ℕ) :
    Continuous (circleDirichletKernel (T := T) N) := by rw [circleDirichletKernel_def]; fun_prop

/-- Continuity of `AddCircle.circleFejerKernel N` on `AddCircle T`. -/
@[fun_prop] theorem continuous_circleFejerKernel (N : ℕ) :
    Continuous (circleFejerKernel (T := T) N) := by rw [circleFejerKernel_def]; fun_prop

/-- Continuity of `AddCircle.circlePoissonKernel r` on `AddCircle T` for all `r : ℝ`. -/
@[fun_prop] theorem continuous_circlePoissonKernel (r : ℝ) :
    Continuous (circlePoissonKernel (T := T) r) := by
  by_cases hr : |r| < 1
  · rw [funext (circlePoissonKernel_eq_div_norm_sq (T := T) hr)]
    have hne (x : AddCircle T) : ‖1 - (r : ℂ) * fourier 1 x‖ ^ 2 ≠ 0 := by
      refine pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_))
      have hnorm := congrArg norm h
      simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_apply,
        Circle.norm_coe, mul_one] at hnorm
      linarith
    exact Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) hne)
  · rw [funext (circlePoissonKernel_of_one_le_abs (T := T) (not_lt.mp hr))]; exact continuous_zero

end KernelsBasic

end AddCircle
