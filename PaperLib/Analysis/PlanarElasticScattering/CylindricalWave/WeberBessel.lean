module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Cylindrical Weber–Bessel and Hankel Wavefunctions, Recurrences, and Bessel's ODE

Neumann's integer-order Weber–Bessel function `Real.besselYInt` and cylindrical Hankel functions
`Complex.hankelH1Int` and `Complex.hankelH2Int`, together with their harmonic-factorial series
summability, `C^∞` smoothness on `(0, ∞)`, reflection symmetries, contiguous derivative and
three-term recurrences, and Bessel's differential equation.

## Main declarations

* `Real.besselYSeriesNat`, `Real.besselYSingularNat`, `Real.besselYNat`, `Real.besselYInt`,
  `Complex.hankelH1Int`, `Complex.hankelH2Int`: Weber–Bessel and cylindrical Hankel functions.
* `Real.summable_besselYSeriesNat`, `Real.hasSum_besselYSeriesNat`,
  `Real.contDiff_besselYSeriesNat`, `Real.contDiffAt_besselYNat`, `Real.contDiffAt_besselYInt`,
  `Complex.contDiffAt_hankelH1Int`, `Complex.contDiffAt_hankelH2Int`: series summability and `C^∞`
  smoothness on `ℝ` and `(0, ∞)`.
* `Real.hasDerivAt_besselYInt_zero`, `Real.hasDerivAt_besselYInt_sub_div`,
  `Real.hasDerivAt_besselYInt`, `Real.deriv_besselYInt_eq_sub_div`, `Real.besselYInt_sub_one_add`,
  `Complex.hasDerivAt_hankelH1Int_sub_div`, `Complex.hasDerivAt_hankelH1Int`,
  `Complex.deriv_hankelH1Int_eq_sub_div`, `Complex.hankelH1Int_sub_one_add`,
  `Complex.hasDerivAt_hankelH2Int_sub_div`, `Complex.hasDerivAt_hankelH2Int`,
  `Complex.deriv_hankelH2Int_eq_sub_div`, `Complex.hankelH2Int_sub_one_add`: contiguous recurrences.
* `Real.sq_mul_deriv_deriv_besselYInt_add`, `Complex.sq_mul_deriv_deriv_hankelH1Int_add`,
  `Complex.sq_mul_deriv_deriv_hankelH2Int_add`: Bessel's differential equation on `(0, ∞)`.

## References

* Houwang Tu, Yongxian Wang, Qiang Lan, Wei Liu, Wenbin Xiao, et al., *A Chebyshev-Tau spectral
  method for normal modes of underwater sound propagation with a layered marine environment*,
  arXiv:2010.06228 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology Real ContDiff

/-! ### Neumann–Weber Bessel Function of the Second Kind and Cylindrical Hankel Functions -/

private def besselYSeriesTermComplex (m k : ℕ) (z : ℂ) : ℂ :=
  ((-1 : ℂ) ^ k * ((harmonic k : ℂ) + (harmonic (k + m) : ℂ)) /
    ((k.factorial : ℂ) * ((k + m).factorial : ℂ))) * (z / 2) ^ (2 * k + m)

private def besselYSeriesComplex (m : ℕ) (z : ℂ) : ℂ := ∑' k : ℕ, besselYSeriesTermComplex m k z

namespace Real

/-- Entire harmonic-factorial power-series part of Neumann's Weber–Bessel function of order `m`. -/
def besselYSeriesNat (m : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * ((harmonic k : ℝ) + (harmonic (k + m) : ℝ)) /
    ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) * (x / 2) ^ (2 * k + m)

/-- Definitional unfolding of `Real.besselYSeriesNat`. -/
lemma besselYSeriesNat_def (m : ℕ) (x : ℝ) :
    besselYSeriesNat m x = ∑' k : ℕ, (-1 : ℝ) ^ k * ((harmonic k : ℝ) + (harmonic (k + m) : ℝ)) /
      ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) * (x / 2) ^ (2 * k + m) := by rfl

/-- Finite singular Laurent polynomial part of Neumann's Weber–Bessel function of order `m`. -/
def besselYSingularNat (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) *
    (x / 2) ^ (2 * (k : ℤ) - (m : ℤ))

/-- Definitional unfolding of `Real.besselYSingularNat`. -/
lemma besselYSingularNat_def (m : ℕ) (x : ℝ) :
    besselYSingularNat m x = ∑ k ∈ Finset.range m,
      (((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) *
        (x / 2) ^ (2 * (k : ℤ) - (m : ℤ)) := by rfl

/-- At order `m = 0`, the finite singular Laurent part `Real.besselYSingularNat 0 x` vanishes. -/
@[simp, grind =] theorem besselYSingularNat_zero (x : ℝ) : besselYSingularNat 0 x = 0 := by
  simp [besselYSingularNat]

/-- At `x = 0`, the harmonic-factorial power series `Real.besselYSeriesNat m 0` vanishes. -/
@[simp, grind =] theorem besselYSeriesNat_at_zero (m : ℕ) : besselYSeriesNat m 0 = 0 := by
  rw [besselYSeriesNat]; refine (hasSum_zero.congr_fun fun k ↦ ?_).tsum_eq
  rcases Nat.eq_zero_or_pos (2 * k + m) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := by omega
    simp
  · rw [zero_div, zero_pow hpos.ne', mul_zero]

/-- Non-negative integer Weber–Bessel function of the second kind `Y_m(x)`, extended by `0` on
`(-∞, 0]`. -/
def besselYNat (m : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then
    2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) * Real.besselJ m x -
      (1 / Real.pi) * besselYSingularNat m x - (1 / Real.pi) * besselYSeriesNat m x
  else 0

/-- Definitional unfolding of `Real.besselYNat`. -/
lemma besselYNat_def (m : ℕ) (x : ℝ) :
    besselYNat m x = if 0 < x then
      2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) * Real.besselJ m x -
        (1 / Real.pi) * besselYSingularNat m x - (1 / Real.pi) * besselYSeriesNat m x
    else 0 := by rfl

/-- Explicit expansion of `Real.besselYNat m x` for positive argument `0 < x`. -/
lemma besselYNat_of_pos (m : ℕ) {x : ℝ} (hx : 0 < x) :
    besselYNat m x =
      2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) * Real.besselJ m x -
        (1 / Real.pi) * besselYSingularNat m x - (1 / Real.pi) * besselYSeriesNat m x := by
  rw [besselYNat, ite_eq_left hx]

/-- Totalized value `Real.besselYNat m x = 0` for nonpositive arguments `x ≤ 0`. -/
@[simp, grind =] theorem besselYNat_of_nonpos (m : ℕ) {x : ℝ} (hx : x ≤ 0) :
    besselYNat m x = 0 := by
  rw [besselYNat, ite_eq_right (not_lt.mpr hx)]

/-- Neumann's integer-order Weber–Bessel function of the second kind `Y_n(x)`. -/
@[pp_nodot] def besselYInt (n : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ n then besselYNat n.toNat x else (-1 : ℝ) ^ (-n).toNat * besselYNat (-n).toNat x

/-- Definitional unfolding of `Real.besselYInt`. -/
lemma besselYInt_def (n : ℤ) (x : ℝ) : besselYInt n x =
    if 0 ≤ n then besselYNat n.toNat x else (-1 : ℝ) ^ (-n).toNat * besselYNat (-n).toNat x := by
  rfl

/-- Agreement `Real.besselYInt (m : ℤ) x = Real.besselYNat m x` at nonnegative integer orders. -/
@[simp, grind =] theorem besselYInt_natCast (m : ℕ) (x : ℝ) :
    besselYInt (m : ℤ) x = besselYNat m x := by simp [besselYInt]

/-- Agreement `Real.besselYInt 0 x = Real.besselYNat 0 x` at order zero. -/
@[simp, grind =] theorem besselYInt_zero_order (x : ℝ) :
    besselYInt 0 x = besselYNat 0 x := by simp [besselYInt]

/-- Totalized value `Real.besselYInt n x = 0` for nonpositive arguments `x ≤ 0`. -/
theorem besselYInt_of_nonpos (n : ℤ) {x : ℝ} (hx : x ≤ 0) : besselYInt n x = 0 := by
  rw [besselYInt]; split_ifs <;> simp [besselYNat_of_nonpos _ hx]

/-- Totalized value `Real.besselYInt n 0 = 0` at `x = 0`. -/
@[simp, grind =] theorem besselYInt_zero_arg (n : ℤ) :
    besselYInt n 0 = 0 := besselYInt_of_nonpos n le_rfl

/-- Integer-order reflection symmetry `Y_{-n}(x) = (-1)^n Y_n(x)` for all `n : ℤ` and `x : ℝ`. -/
@[simp, grind =] theorem besselYInt_neg_int (n : ℤ) (x : ℝ) :
    besselYInt (-n) x = (-1 : ℝ) ^ n * besselYInt n x := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [besselYInt_natCast, besselYInt, ite_eq_right (by omega), neg_neg, Int.toNat_natCast,
      zpow_natCast]
  · simp
  · rw [neg_neg, besselYInt_natCast, besselYInt, ite_eq_right (by omega), neg_neg,
      Int.toNat_natCast, zpow_neg, zpow_natCast, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero m (by norm_num)), one_mul]

/-- Explicit expansion of `Real.besselYInt m x` for `m : ℕ` and `0 < x`. -/
lemma besselYInt_natCast_of_pos (m : ℕ) {x : ℝ} (hx : 0 < x) :
    besselYInt m x =
      2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) * Real.besselJ m x -
        (1 / Real.pi) * besselYSingularNat m x - (1 / Real.pi) * besselYSeriesNat m x := by
  rw [besselYInt_natCast, besselYNat_of_pos m hx]

end Real

namespace Complex

/-- Outgoing (first-kind) integer-order cylindrical Hankel function `H_n^{(1)} = J_n + i Y_n`. -/
@[pp_nodot] def hankelH1Int (n : ℤ) (x : ℝ) : ℂ :=
  (Real.besselJ n x : ℂ) + Complex.I * (Real.besselYInt n x : ℂ)

/-- Incoming (second-kind) integer-order cylindrical Hankel function `H_n^{(2)} = J_n - i Y_n`. -/
@[pp_nodot] def hankelH2Int (n : ℤ) (x : ℝ) : ℂ :=
  (Real.besselJ n x : ℂ) - Complex.I * (Real.besselYInt n x : ℂ)

/-- Definitional unfolding of `Complex.hankelH1Int`. -/
lemma hankelH1Int_def (n : ℤ) (x : ℝ) :
    hankelH1Int n x = (Real.besselJ n x : ℂ) + Complex.I * (Real.besselYInt n x : ℂ) := by rfl

/-- Definitional unfolding of `Complex.hankelH2Int`. -/
lemma hankelH2Int_def (n : ℤ) (x : ℝ) :
    hankelH2Int n x = (Real.besselJ n x : ℂ) - Complex.I * (Real.besselYInt n x : ℂ) := by rfl

/-- Real part `Re(H_n^{(1)}(x)) = J_n(x)` of the outgoing Hankel function. -/
@[simp, grind =] theorem re_hankelH1Int (n : ℤ) (x : ℝ) :
    (hankelH1Int n x).re = Real.besselJ n x := by simp [hankelH1Int]

/-- Imaginary part `Im(H_n^{(1)}(x)) = Y_n(x)` of the outgoing Hankel function. -/
@[simp, grind =] theorem im_hankelH1Int (n : ℤ) (x : ℝ) :
    (hankelH1Int n x).im = Real.besselYInt n x := by simp [hankelH1Int]

/-- Real part `Re(H_n^{(2)}(x)) = J_n(x)` of the incoming Hankel function. -/
@[simp, grind =] theorem re_hankelH2Int (n : ℤ) (x : ℝ) :
    (hankelH2Int n x).re = Real.besselJ n x := by simp [hankelH2Int]

/-- Imaginary part `Im(H_n^{(2)}(x)) = -Y_n(x)` of the incoming Hankel function. -/
@[simp, grind =] theorem im_hankelH2Int (n : ℤ) (x : ℝ) :
    (hankelH2Int n x).im = -Real.besselYInt n x := by simp [hankelH2Int]

/-- Complex conjugation swaps `H_n^{(1)}(x)` and `H_n^{(2)}(x)`. -/
@[simp, grind =] theorem star_hankelH1Int (n : ℤ) (x : ℝ) :
    star (hankelH1Int n x) = hankelH2Int n x := by
  apply Complex.ext <;> simp [hankelH1Int, hankelH2Int]

/-- Complex conjugation maps `H_n^{(2)}(x)` to `H_n^{(1)}(x)`. -/
@[simp, grind =] theorem star_hankelH2Int (n : ℤ) (x : ℝ) :
    star (hankelH2Int n x) = hankelH1Int n x := by
  apply Complex.ext <;> simp [hankelH1Int, hankelH2Int]

/-- Sum identity `H_n^{(1)}(x) + H_n^{(2)}(x) = 2 J_n(x)`. -/
@[simp, grind =] theorem hankelH1Int_add_hankelH2Int (n : ℤ) (x : ℝ) :
    hankelH1Int n x + hankelH2Int n x = 2 * (Real.besselJ n x : ℂ) := by
  rw [hankelH1Int, hankelH2Int]; ring

/-- Difference identity `H_n^{(1)}(x) - H_n^{(2)}(x) = 2 i Y_n(x)`. -/
@[simp, grind =] theorem hankelH1Int_sub_hankelH2Int (n : ℤ) (x : ℝ) :
    hankelH1Int n x - hankelH2Int n x = 2 * Complex.I * (Real.besselYInt n x : ℂ) := by
  rw [hankelH1Int, hankelH2Int]; ring

/-- Integer-order reflection `H_{-n}^{(1)}(x) = (-1)^n H_n^{(1)}(x)`. -/
@[simp, grind =] theorem hankelH1Int_neg_int (n : ℤ) (x : ℝ) :
    hankelH1Int (-n) x = (-1 : ℂ) ^ n * hankelH1Int n x := by
  rw [hankelH1Int, hankelH1Int, Real.besselJ_neg_int n x, Real.besselYInt_neg_int n x]
  push_cast; ring

/-- Integer-order reflection `H_{-n}^{(2)}(x) = (-1)^n H_n^{(2)}(x)`. -/
@[simp, grind =] theorem hankelH2Int_neg_int (n : ℤ) (x : ℝ) :
    hankelH2Int (-n) x = (-1 : ℂ) ^ n * hankelH2Int n x := by
  rw [hankelH2Int, hankelH2Int, Real.besselJ_neg_int n x, Real.besselYInt_neg_int n x]
  push_cast; ring

end Complex

/-! ### Smoothness, Contiguous Recurrences, and Bessel's Differential Equation -/

private lemma contDiffAt_zpow_of_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedField F] [NormedAlgebra 𝕜 F]
    {m : WithTop ℕ∞} {f : E → F} {x : E} (hf : ContDiffAt 𝕜 m f x) (hx : f x ≠ 0) (n : ℤ) :
    ContDiffAt 𝕜 m (fun y ↦ (f y) ^ n) x := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact (hf.pow k).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; rw [zpow_natCast])
  · exact ((hf.pow k).fun_inv (pow_ne_zero k hx)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; rw [zpow_neg, zpow_natCast])

namespace Real

private lemma harmonic_le_nat (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]; push_cast
    linarith [inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ n + 1)]

private lemma harmonic_nonneg_real (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [harmonic_succ]; push_cast; exact add_nonneg ih (by positivity)

private lemma norm_besselYSeriesTermComplex_le (m k : ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖besselYSeriesTermComplex m k z‖ ≤
      2 * (R / 2) ^ m * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
  have hharm : ‖(harmonic k : ℂ) + (harmonic (k + m) : ℂ)‖ ≤ 2 * ((k + m).factorial : ℝ) := by
    rw [show (harmonic k : ℂ) + (harmonic (k + m) : ℂ) =
      (((harmonic k : ℝ) + (harmonic (k + m) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg
        (add_nonneg (harmonic_nonneg_real k) (harmonic_nonneg_real (k + m)))]
    have h2 := harmonic_le_nat (k + m)
    have h3 : ((k + m : ℕ) : ℝ) ≤ ((k + m).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.self_le_factorial (k + m))
    push_cast at h2 h3; linarith [harmonic_le_nat k, m.cast_nonneg (α := ℝ)]
  have hz2 : ‖z / 2‖ ≤ R / 2 := by
    rw [norm_div, Complex.norm_ofNat]; exact div_le_div_of_nonneg_right hz zero_le_two
  have hpow : ‖(z / 2) ^ (2 * k + m)‖ ≤ ((R / 2) ^ 2) ^ k * (R / 2) ^ m := by
    rw [norm_pow, pow_add, pow_mul]; gcongr
  dsimp only [besselYSeriesTermComplex]
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hfac_pos : (0 : ℝ) < (k + m).factorial := by positivity
  have hk_pos : (0 : ℝ) < k.factorial := by positivity
  calc ‖(harmonic k : ℂ) + (harmonic (k + m) : ℂ)‖ /
        ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) * ‖(z / 2) ^ (2 * k + m)‖
      ≤ (2 * ((k + m).factorial : ℝ)) / ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) *
          (((R / 2) ^ 2) ^ k * (R / 2) ^ m) := by gcongr
    _ = 2 * (R / 2) ^ m * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
      field_simp [hfac_pos.ne', hk_pos.ne']

/-- Summability of the harmonic-factorial power series `Real.besselYSeriesNat m x`. -/
theorem summable_besselYSeriesNat (m : ℕ) (x : ℝ) :
    Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * ((harmonic k : ℝ) + (harmonic (k + m) : ℝ)) /
      ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) * (x / 2) ^ (2 * k + m) := by
  refine Summable.of_norm_bounded
    ((summable_pow_div_factorial ((|x| / 2) ^ 2)).mul_left (2 * (|x| / 2) ^ m)) fun k ↦ ?_
  have h := norm_besselYSeriesTermComplex_le m k (z := (x : ℂ)) (R := |x|)
    (by simp [Complex.norm_real])
  have hc : besselYSeriesTermComplex m k (x : ℂ) =
      (((-1 : ℝ) ^ k * ((harmonic k : ℝ) + (harmonic (k + m) : ℝ)) /
        ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) * (x / 2) ^ (2 * k + m) : ℝ) : ℂ) := by
    dsimp only [besselYSeriesTermComplex]; push_cast; ring
  rwa [hc, Complex.norm_real] at h

/-- `HasSum` expansion of `Real.besselYSeriesNat m x`. -/
theorem hasSum_besselYSeriesNat (m : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * ((harmonic k : ℝ) + (harmonic (k + m) : ℝ)) /
      ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) * (x / 2) ^ (2 * k + m))
      (besselYSeriesNat m x) :=
  (summable_besselYSeriesNat m x).hasSum

private lemma differentiableOn_besselYSeriesTermComplex (m k : ℕ) (R : ℝ) :
    DifferentiableOn ℂ (besselYSeriesTermComplex m k) (Metric.ball 0 R) := by
  change DifferentiableOn ℂ (fun w : ℂ ↦
    ((-1 : ℂ) ^ k * ((harmonic k : ℂ) + (harmonic (k + m) : ℂ)) /
      ((k.factorial : ℂ) * ((k + m).factorial : ℂ))) * (w / 2) ^ (2 * k + m)) (Metric.ball 0 R)
  fun_prop

private lemma summable_besselYBound (m : ℕ) (R : ℝ) :
    Summable fun k : ℕ ↦ 2 * (R / 2) ^ m * (((R / 2) ^ 2) ^ k / (k.factorial : ℝ)) :=
  (Real.summable_pow_div_factorial ((R / 2) ^ 2)).mul_left _

private lemma differentiable_besselYSeriesComplex (m : ℕ) :
    Differentiable ℂ (besselYSeriesComplex m) := fun z ↦
  (Complex.differentiableOn_tsum_of_summable_norm (summable_besselYBound m (‖z‖ + 1))
    (fun k ↦ differentiableOn_besselYSeriesTermComplex m k (‖z‖ + 1)) Metric.isOpen_ball
    fun k _ hw ↦ norm_besselYSeriesTermComplex_le m k (by simpa using (Metric.mem_ball.mp hw).le))
    |>.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))

private lemma hasSum_deriv_besselYSeriesComplex (m : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ deriv (besselYSeriesTermComplex m k) z)
      (deriv (besselYSeriesComplex m) z) :=
  Complex.hasSum_deriv_of_summable_norm (summable_besselYBound m (‖z‖ + 1))
    (fun k ↦ differentiableOn_besselYSeriesTermComplex m k (‖z‖ + 1)) Metric.isOpen_ball
    (fun k _ hw ↦ norm_besselYSeriesTermComplex_le m k (by simpa using (Metric.mem_ball.mp hw).le))
    (by simp)

private lemma besselYSeriesNat_eq_re (m : ℕ) (x : ℝ) :
    besselYSeriesNat m x = (besselYSeriesComplex m x).re := by
  have hc : (besselYSeriesNat m x : ℂ) = besselYSeriesComplex m x := by
    dsimp only [besselYSeriesNat, besselYSeriesComplex]; rw [Complex.ofReal_tsum]
    exact tsum_congr fun k ↦ by dsimp only [besselYSeriesTermComplex]; push_cast; rfl
  rw [← hc, Complex.ofReal_re]

/-- For every `m : ℕ`, the harmonic-factorial series `Real.besselYSeriesNat m` is `C^∞` on `ℝ`. -/
@[fun_prop] theorem contDiff_besselYSeriesNat (m : ℕ) : ContDiff ℝ ∞ (besselYSeriesNat m) := by
  have han : AnalyticOnNhd ℂ (besselYSeriesComplex m) univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_besselYSeriesComplex m)
  rw [funext fun x ↦ besselYSeriesNat_eq_re m x]
  exact Complex.reCLM.contDiff.comp
    ((han.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)

/-- Continuity of `Real.besselYSeriesNat m` on `ℝ`. -/
@[fun_prop] theorem continuous_besselYSeriesNat (m : ℕ) : Continuous (besselYSeriesNat m) :=
  (contDiff_besselYSeriesNat m).continuous

private lemma contDiffAt_besselYSingularNat (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (besselYSingularNat m) x := by
  change ContDiffAt ℝ ∞ (fun y : ℝ ↦ ∑ k ∈ Finset.range m,
    (((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) * (y / 2) ^ (2 * (k : ℤ) - (m : ℤ))) x
  exact ContDiffAt.sum fun k _ ↦ contDiffAt_const.mul (contDiffAt_zpow_of_ne_zero
    (contDiffAt_id.div_const 2) (div_ne_zero hx two_ne_zero) (2 * (k : ℤ) - (m : ℤ)))

/-- For every `m : ℕ` and `0 < x`, `Real.besselYNat m` is `C^∞` at `x`. -/
theorem contDiffAt_besselYNat (m : ℕ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (besselYNat m) x := by
  have hev : besselYNat m =ᶠ[𝓝 x] fun y : ℝ ↦
      2 / Real.pi * (Real.log (y / 2) + Real.eulerMascheroniConstant) * Real.besselJ m y -
        (1 / Real.pi) * besselYSingularNat m y - (1 / Real.pi) * besselYSeriesNat m y := by
    filter_upwards [eventually_gt_nhds hx] with y hy using besselYNat_of_pos m hy
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hlog : ContDiffAt ℝ ∞ (fun y : ℝ ↦ Real.log (y / 2)) x :=
    (contDiffAt_log.mpr (half_pos hx).ne').comp x (contDiffAt_id.div_const 2)
  exact (((contDiffAt_const.mul (hlog.add contDiffAt_const)).mul
    (contDiff_besselJ_natCast m).contDiffAt).sub
    (contDiffAt_const.mul (contDiffAt_besselYSingularNat m hx.ne'))).sub
    (contDiffAt_const.mul (contDiff_besselYSeriesNat m).contDiffAt)

/-- For every `n : ℤ` and `0 < x`, `Real.besselYInt n` is `C^∞` at `x`. -/
theorem contDiffAt_besselYInt (n : ℤ) {x : ℝ} (hx : 0 < x) :
    ContDiffAt ℝ ∞ (besselYInt n) x := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [funext fun y ↦ besselYInt_natCast m y]; exact contDiffAt_besselYNat m hx
  · rw [show besselYInt (-(m : ℤ)) = fun y ↦ (-1 : ℝ) ^ (m : ℤ) * besselYNat m y from
      funext fun y ↦ by rw [besselYInt_neg_int, besselYInt_natCast]]
    exact contDiffAt_const.mul (contDiffAt_besselYNat m hx)

end Real

namespace Complex

/-- For every `n : ℤ` and `0 < x`, `Complex.hankelH1Int n` is `C^∞` at `x`. -/
theorem contDiffAt_hankelH1Int (n : ℤ) {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ (hankelH1Int n) x :=
  (ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiff_besselJ_int n).contDiffAt).add
    (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiffAt_besselYInt n hx)))

/-- For every `n : ℤ` and `0 < x`, `Complex.hankelH2Int n` is `C^∞` at `x`. -/
theorem contDiffAt_hankelH2Int (n : ℤ) {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ (hankelH2Int n) x :=
  (ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiff_besselJ_int n).contDiffAt).sub
    (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiffAt_besselYInt n hx)))

end Complex

namespace Real

private lemma hasSum_deriv_besselYSeriesNat (m : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦
      ((-1 : ℝ) ^ k * ((harmonic k : ℝ) + (harmonic (k + m) : ℝ)) /
        ((k.factorial : ℝ) * ((k + m).factorial : ℝ))) *
        (((2 * k + m : ℕ) : ℝ) / 2 * (x / 2) ^ (2 * k + m - 1)))
      (deriv (besselYSeriesNat m) x) := by
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    ((differentiable_besselYSeriesComplex m (x : ℂ)).hasDerivAt.comp_ofReal)
  have hd : HasDerivAt (besselYSeriesNat m) (deriv (besselYSeriesComplex m) (x : ℂ)).re x :=
    (hc.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [besselYSeriesNat_eq_re]))
      |>.congr_deriv (by simp)
  rw [hd.deriv]
  refine (Complex.hasSum_re (hasSum_deriv_besselYSeriesComplex m (x : ℂ))).congr_fun fun k ↦ ?_
  have hdk : deriv (besselYSeriesTermComplex m k) (x : ℂ) =
      ((-1 : ℂ) ^ k * ((harmonic k : ℂ) + (harmonic (k + m) : ℂ)) /
        ((k.factorial : ℂ) * ((k + m).factorial : ℂ))) *
        (((2 * k + m : ℕ) : ℂ) / 2 * ((x : ℂ) / 2) ^ (2 * k + m - 1)) := by
    refine HasDerivAt.deriv ?_
    change HasDerivAt (fun w : ℂ ↦
      ((-1 : ℂ) ^ k * ((harmonic k : ℂ) + (harmonic (k + m) : ℂ)) /
        ((k.factorial : ℂ) * ((k + m).factorial : ℂ))) * (w / 2) ^ (2 * k + m)) _ (x : ℂ)
    rcases Nat.eq_zero_or_pos (2 * k + m) with h0 | hpos
    · rw [h0]; simpa using hasDerivAt_const (x : ℂ) _
    · have hp : HasDerivAt (fun w : ℂ ↦ (w / 2) ^ (2 * k + m))
          (((2 * k + m : ℕ) : ℂ) * ((x : ℂ) / 2) ^ (2 * k + m - 1) * (1 / 2)) (x : ℂ) := by
        convert ((hasDerivAt_id' (x : ℂ)).div_const (2 : ℂ)).pow (2 * k + m) using 1
      exact (hp.const_mul _).congr_deriv (by ring)
  rw [hdk, show ((-1 : ℂ) ^ k * ((harmonic k : ℂ) + (harmonic (k + m) : ℂ)) /
        ((k.factorial : ℂ) * ((k + m).factorial : ℂ))) *
        (((2 * k + m : ℕ) : ℂ) / 2 * ((x : ℂ) / 2) ^ (2 * k + m - 1)) =
      ((((-1 : ℝ) ^ k * ((harmonic k : ℝ) + (harmonic (k + m) : ℝ)) /
        ((k.factorial : ℝ) * ((k + m).factorial : ℝ))) *
        (((2 * k + m : ℕ) : ℝ) / 2 * (x / 2) ^ (2 * k + m - 1)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

private lemma mul_deriv_besselYSeriesNat_succ_add (m : ℕ) (x : ℝ) :
    x * deriv (besselYSeriesNat (m + 1)) x + ((m + 1 : ℕ) : ℝ) * besselYSeriesNat (m + 1) x =
      x * besselYSeriesNat m x + 2 * besselJ ((m + 1 : ℕ) : ℝ) x := by
  refine ((hasSum_deriv_besselYSeriesNat (m + 1) x).mul_left x |>.add
    ((hasSum_besselYSeriesNat (m + 1) x).mul_left ((m + 1 : ℕ) : ℝ))).unique
    (((hasSum_besselYSeriesNat m x).mul_left x |>.add
      ((hasSum_besselJ_natCast (m + 1) x).mul_left 2)).congr_fun fun k ↦ ?_)
  rw [show 2 * k + (m + 1) - 1 = 2 * k + m by omega,
    show (x / 2) ^ (2 * k + (m + 1)) = (x / 2) * (x / 2) ^ (2 * k + m) by
      rw [show 2 * k + (m + 1) = (2 * k + m) + 1 by omega, pow_succ'],
    show (harmonic (k + (m + 1)) : ℝ) = (harmonic (k + m) : ℝ) + ((k + m + 1 : ℕ) : ℝ)⁻¹ by
      rw [show k + (m + 1) = (k + m) + 1 by omega, harmonic_succ]; push_cast; rfl,
    show ((k + (m + 1)).factorial : ℝ) = ((k + m + 1 : ℕ) : ℝ) * ((k + m).factorial : ℝ) by
      rw [show k + (m + 1) = (k + m) + 1 by omega, Nat.factorial_succ]; push_cast; rfl]
  have hkm1 : ((k + m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hkm1 ⊢
  field_simp [(by positivity : (k.factorial : ℝ) ≠ 0),
    (by positivity : ((k + m).factorial : ℝ) ≠ 0), hkm1]; ring

private lemma mul_deriv_besselYSeriesNat_sub (m : ℕ) (x : ℝ) :
    x * deriv (besselYSeriesNat m) x - (m : ℝ) * besselYSeriesNat m x =
      -x * besselYSeriesNat (m + 1) x + 2 * besselJ (m : ℝ) x -
        2 / (m.factorial : ℝ) * (x / 2) ^ m := by
  have hlhs := ((hasSum_deriv_besselYSeriesNat m x).mul_left x).sub
    ((hasSum_besselYSeriesNat m x).mul_left (m : ℝ))
  rw [← hasSum_nat_add_iff' 1] at hlhs
  have hlhs0 : ∑ i ∈ Finset.range 1,
      (x * (((-1 : ℝ) ^ i * ((harmonic i : ℝ) + (harmonic (i + m) : ℝ)) /
        ((i.factorial : ℝ) * ((i + m).factorial : ℝ))) *
        (((2 * i + m : ℕ) : ℝ) / 2 * (x / 2) ^ (2 * i + m - 1))) -
        (m : ℝ) * ((-1 : ℝ) ^ i * ((harmonic i : ℝ) + (harmonic (i + m) : ℝ)) /
          ((i.factorial : ℝ) * ((i + m).factorial : ℝ)) * (x / 2) ^ (2 * i + m))) = 0 := by
    simp only [Finset.sum_range_one, mul_zero, zero_add, pow_zero, one_mul, harmonic_zero,
      Rat.cast_zero, Nat.factorial_zero, Nat.cast_one]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · conv_lhs => rw [show (x / 2) ^ m = (x / 2) * (x / 2) ^ (m - 1) by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']]
      ring
  rw [hlhs0, sub_zero] at hlhs
  have hjm := (hasSum_besselJ_natCast m x).mul_left 2
  rw [← hasSum_nat_add_iff' 1] at hjm
  rw [show ∑ i ∈ Finset.range 1, 2 * ((-1 : ℝ) ^ i * (x / 2) ^ (2 * i + m) /
      ((i.factorial : ℝ) * ((i + m).factorial : ℝ))) = 2 / (m.factorial : ℝ) * (x / 2) ^ m by
    simp; ring] at hjm
  have hrhs := ((hasSum_besselYSeriesNat (m + 1) x).mul_left (-x)).add hjm
  rw [show -x * besselYSeriesNat (m + 1) x +
    (2 * besselJ (m : ℝ) x - 2 / (m.factorial : ℝ) * (x / 2) ^ m) =
    -x * besselYSeriesNat (m + 1) x + 2 * besselJ (m : ℝ) x -
      2 / (m.factorial : ℝ) * (x / 2) ^ m by ring] at hrhs
  refine hlhs.unique (hrhs.congr_fun fun j ↦ ?_)
  rw [show 2 * (j + 1) + m - 1 = 2 * j + (m + 1) by omega,
    show (x / 2) ^ (2 * (j + 1) + m) = (x / 2) * (x / 2) ^ (2 * j + (m + 1)) by
      rw [show 2 * (j + 1) + m = (2 * j + (m + 1)) + 1 by omega, pow_succ'],
    show (harmonic (j + 1) : ℝ) = (harmonic j : ℝ) + ((j + 1 : ℕ) : ℝ)⁻¹ by
      rw [harmonic_succ]; push_cast; rfl,
    show ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) by
      rw [Nat.factorial_succ]; push_cast; rfl,
    show j + 1 + m = j + (m + 1) by omega, pow_succ (-1 : ℝ)]
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hj1 ⊢
  field_simp [(by positivity : (j.factorial : ℝ) ≠ 0),
    (by positivity : ((j + (m + 1)).factorial : ℝ) ≠ 0), hj1]; ring

private lemma hasDerivAt_besselYSingularNat (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselYSingularNat m)
      (∑ k ∈ Finset.range m, (((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) *
        ((2 * (k : ℝ) - (m : ℝ)) / 2 * (x / 2) ^ (2 * (k : ℤ) - (m : ℤ) - 1))) x := by
  change HasDerivAt (fun y : ℝ ↦ ∑ k ∈ Finset.range m,
    (((m - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) * (y / 2) ^ (2 * (k : ℤ) - (m : ℤ))) _ x
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hp := (hasDerivAt_zpow (2 * (k : ℤ) - (m : ℤ)) (x / 2)
    (Or.inl (div_ne_zero hx two_ne_zero))).comp x ((hasDerivAt_id' x).div_const 2)
  exact (hp.const_mul _).congr_deriv (by push_cast; ring)

private lemma mul_deriv_besselYSingularNat_succ_add (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x * deriv (besselYSingularNat (m + 1)) x +
      ((m + 1 : ℕ) : ℝ) * besselYSingularNat (m + 1) x = x * besselYSingularNat m x := by
  rw [(hasDerivAt_besselYSingularNat (m + 1) hx).deriv]; dsimp only [besselYSingularNat]
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  let F : ℕ → ℝ := fun k ↦ (((m - k).factorial : ℝ) / (k.factorial : ℝ)) * (2 * (k : ℝ)) *
    (x / 2) ^ (2 * (k : ℤ) - (m : ℤ) - 1)
  have hcongr : ∑ k ∈ Finset.range (m + 1),
      (x * ((((m + 1 - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) *
        ((2 * (k : ℝ) - ((m + 1 : ℕ) : ℝ)) / 2 *
          (x / 2) ^ (2 * (k : ℤ) - ((m + 1 : ℕ) : ℤ) - 1))) +
        ((m + 1 : ℕ) : ℝ) * ((((m + 1 - 1 - k).factorial : ℝ) / (k.factorial : ℝ)) *
          (x / 2) ^ (2 * (k : ℤ) - ((m + 1 : ℕ) : ℤ)))) = ∑ k ∈ Finset.range (m + 1), F k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hxp : (x / 2) * (x / 2) ^ ((2 * (k : ℤ) - (m : ℤ) - 1) - 1) =
        (x / 2) ^ (2 * (k : ℤ) - (m : ℤ) - 1) := by
      conv_rhs => rw [show 2 * (k : ℤ) - (m : ℤ) - 1 =
        1 + ((2 * (k : ℤ) - (m : ℤ) - 1) - 1) by omega, zpow_add₀ hx2, zpow_one]
    rw [show m + 1 - 1 - k = m - k by omega,
      show 2 * (k : ℤ) - ((m + 1 : ℕ) : ℤ) - 1 = (2 * (k : ℤ) - (m : ℤ) - 1) - 1 by omega,
      show 2 * (k : ℤ) - ((m + 1 : ℕ) : ℤ) = 2 * (k : ℤ) - (m : ℤ) - 1 by omega]
    dsimp only [F]; push_cast
    linear_combination (((m - k).factorial : ℝ) / (k.factorial : ℝ)) *
      (2 * (k : ℝ) - ((m : ℝ) + 1)) * hxp
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, hcongr,
    Finset.sum_range_succ' F m, show F 0 = 0 by simp [F], add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [F]
  rw [show m - (j + 1) = m - 1 - j by omega, Nat.factorial_succ,
    show 2 * ((j + 1 : ℕ) : ℤ) - (m : ℤ) - 1 = 1 + (2 * (j : ℤ) - (m : ℤ)) by omega,
    zpow_add₀ hx2, zpow_one]
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at hj1 ⊢; field_simp [hj1, (by positivity : (j.factorial : ℝ) ≠ 0)]

private lemma mul_deriv_besselYSingularNat_sub (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x * deriv (besselYSingularNat m) x - (m : ℝ) * besselYSingularNat m x =
      -x * besselYSingularNat (m + 1) x + 2 / (m.factorial : ℝ) * (x / 2) ^ m := by
  rw [(hasDerivAt_besselYSingularNat m hx).deriv]; dsimp only [besselYSingularNat]
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ,
    mul_add, Finset.mul_sum]
  have hlast : -x * ((((m + 1 - 1 - m).factorial : ℝ) / (m.factorial : ℝ)) *
      (x / 2) ^ (2 * (m : ℤ) - ((m + 1 : ℕ) : ℤ))) + 2 / (m.factorial : ℝ) * (x / 2) ^ m = 0 := by
    have hpow : (x / 2) ^ m = (x / 2) * (x / 2) ^ ((m : ℤ) - 1) := by
      rw [← zpow_natCast]; conv_lhs => rw [show (m : ℤ) = 1 + ((m : ℤ) - 1) by omega]
      rw [zpow_add₀ hx2, zpow_one]
    rw [show m + 1 - 1 - m = 0 by omega, Nat.factorial_zero, Nat.cast_one,
      show 2 * (m : ℤ) - ((m + 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega, hpow]
    have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hmf]; ring
  rw [add_assoc, hlast, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hpow : (x / 2) ^ (2 * (k : ℤ) - (m : ℤ)) =
      (x / 2) * (x / 2) ^ (2 * (k : ℤ) - (m : ℤ) - 1) := by
    conv_lhs => rw [show 2 * (k : ℤ) - (m : ℤ) = 1 + (2 * (k : ℤ) - (m : ℤ) - 1) by omega]
    rw [zpow_add₀ hx2, zpow_one]
  rw [hpow, show 2 * (k : ℤ) - ((m + 1 : ℕ) : ℤ) = 2 * (k : ℤ) - (m : ℤ) - 1 by omega,
    show ((m + 1 - 1 - k).factorial : ℝ) = ((m : ℝ) - (k : ℝ)) * ((m - 1 - k).factorial : ℝ) by
      rw [show m + 1 - 1 - k = (m - 1 - k) + 1 by omega, Nat.factorial_succ,
        show (m - 1 - k) + 1 = m - k by omega, Nat.cast_mul, Nat.cast_sub hk.le]]
  field_simp [(by positivity : (k.factorial : ℝ) ≠ 0)]; ring

private lemma hasDerivAt_besselYNat_aux (m : ℕ) {x : ℝ} (hx : 0 < x) {dJ : ℝ}
    (hdJ : HasDerivAt (Real.besselJ (m : ℝ)) dJ x) :
    HasDerivAt (besselYNat m)
      (2 / Real.pi * ((1 / x) * Real.besselJ (m : ℝ) x +
          (Real.log (x / 2) + Real.eulerMascheroniConstant) * dJ) -
        (1 / Real.pi) * deriv (besselYSingularNat m) x -
        (1 / Real.pi) * deriv (besselYSeriesNat m) x) x := by
  have hev : besselYNat m =ᶠ[𝓝 x]
      (((fun y : ℝ ↦ 2 / Real.pi * (Real.log (y / 2) + Real.eulerMascheroniConstant)) *
          Real.besselJ (m : ℝ) -
        fun y ↦ (1 / Real.pi) * besselYSingularNat m y) -
        fun y ↦ (1 / Real.pi) * besselYSeriesNat m y) := by
    filter_upwards [eventually_gt_nhds hx] with y hy using besselYNat_of_pos m hy
  have hd_log : HasDerivAt (fun y : ℝ ↦ Real.log (y / 2) + Real.eulerMascheroniConstant)
      (1 / x) x :=
    ((((hasDerivAt_id' x).div_const 2).log (half_pos hx).ne').add_const
      Real.eulerMascheroniConstant).congr_deriv (by field_simp [hx.ne'])
  have hd1 := (hd_log.const_mul (2 / Real.pi)).mul hdJ
  have hd2 := ((hasDerivAt_besselYSingularNat m hx.ne').congr_deriv
    (hasDerivAt_besselYSingularNat m hx.ne').deriv.symm).const_mul (1 / Real.pi)
  have hd_ser : DifferentiableAt ℝ (besselYSeriesNat m) x :=
    ((contDiff_besselYSeriesNat m).contDiffAt (x := x)).differentiableAt (by norm_num)
  exact (((hd1.sub hd2).sub (hd_ser.hasDerivAt.const_mul (1 / Real.pi))).congr_of_eventuallyEq
    hev).congr_deriv (by ring)

private lemma hasDerivAt_besselYNat_succ_lower (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselYNat (m + 1))
      (besselYNat m x - ((m + 1 : ℕ) : ℝ) / x * besselYNat (m + 1) x) x := by
  have hd_J : HasDerivAt (Real.besselJ ((m + 1 : ℕ) : ℝ))
      (Real.besselJ (m : ℝ) x - ((m + 1 : ℕ) : ℝ) / x * Real.besselJ ((m + 1 : ℕ) : ℝ) x) x := by
    refine (Real.hasDerivAt_besselJ_div ((m + 1 : ℕ) : ℝ) hx).congr_deriv ?_
    have hrec := Real.two_mul_self_mul_besselJ ((m + 1 : ℕ) : ℝ) x
    rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring] at hrec ⊢
    field_simp [hx.ne']; linear_combination hrec
  refine (hasDerivAt_besselYNat_aux (m + 1) hx hd_J).congr_deriv ?_
  rw [besselYNat_of_pos m hx, besselYNat_of_pos (m + 1) hx]
  field_simp [hx.ne', Real.pi_ne_zero]
  linear_combination -(mul_deriv_besselYSingularNat_succ_add m hx.ne') -
    mul_deriv_besselYSeriesNat_succ_add m x

private lemma hasDerivAt_besselYNat_raise (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselYNat m) (-besselYNat (m + 1) x + (m : ℝ) / x * besselYNat m x) x := by
  have hd_J : HasDerivAt (Real.besselJ (m : ℝ))
      ((m : ℝ) / x * Real.besselJ (m : ℝ) x - Real.besselJ ((m + 1 : ℕ) : ℝ) x) x := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.hasDerivAt_besselJ (m : ℝ) hx
  refine (hasDerivAt_besselYNat_aux m hx hd_J).congr_deriv ?_
  rw [besselYNat_of_pos m hx, besselYNat_of_pos (m + 1) hx]
  field_simp [hx.ne', Real.pi_ne_zero]
  linear_combination -(mul_deriv_besselYSingularNat_sub m hx.ne') -
    mul_deriv_besselYSeriesNat_sub m x

/-- Derivative `Y_0'(x) = -Y_1(x)` on `(0, ∞)`. -/
theorem hasDerivAt_besselYInt_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselYInt 0) (-besselYInt 1 x) x := by
  rw [funext besselYInt_zero_order, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, besselYInt_natCast]
  simpa using hasDerivAt_besselYNat_raise 0 hx

/-- Pointwise derivative `deriv (Real.besselYInt 0) x = -Real.besselYInt 1 x` for `0 < x`. -/
theorem deriv_besselYInt_zero {x : ℝ} (hx : 0 < x) :
    deriv (besselYInt 0) x = -besselYInt 1 x := (hasDerivAt_besselYInt_zero hx).deriv

/-- Order-lowering derivative `Y_n'(x) = Y_{n - 1}(x) - (n / x) Y_n(x)` on `(0, ∞)`. -/
theorem hasDerivAt_besselYInt_sub_div (n : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselYInt n) (besselYInt (n - 1) x - (n : ℝ) / x * besselYInt n x) x := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (hasDerivAt_besselYInt_zero hx).congr_deriv (by simp)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [show k + Nat.succ 0 = k + 1 from rfl,
      show besselYInt ((k + 1 : ℕ) : ℤ) = besselYNat (k + 1) from
        funext (besselYInt_natCast (k + 1))]
    refine (hasDerivAt_besselYNat_succ_lower k hx).congr_deriv ?_
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, besselYInt_natCast]
    push_cast; rfl
  · exact (hasDerivAt_besselYInt_zero hx).congr_deriv (by simp)
  · rw [show besselYInt (-(m : ℤ)) = fun y ↦ (-1 : ℝ) ^ m * besselYNat m y from
      funext fun y ↦ by rw [besselYInt_neg_int, besselYInt_natCast, zpow_natCast]]
    refine ((hasDerivAt_besselYNat_raise m hx).const_mul ((-1 : ℝ) ^ m)).congr_deriv ?_
    dsimp only
    rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega, besselYInt_neg_int ((m + 1 : ℕ) : ℤ),
      besselYInt_natCast, zpow_natCast, pow_succ]
    push_cast; ring

/-- Order-raising derivative `Y_n'(x) = -Y_{n + 1}(x) + (n / x) Y_n(x)` on `(0, ∞)`. -/
theorem hasDerivAt_besselYInt (n : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselYInt n) (-besselYInt (n + 1) x + (n : ℝ) / x * besselYInt n x) x := by
  have h2 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num), show n + n = 2 * n by omega, zpow_mul,
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  have hd := (hasDerivAt_besselYInt_sub_div (-n) hx).const_mul ((-1 : ℝ) ^ n)
  rw [show (fun y ↦ (-1 : ℝ) ^ n * besselYInt (-n) y) = besselYInt n from
    funext fun y ↦ by rw [besselYInt_neg_int, ← mul_assoc, h2, one_mul]] at hd
  refine hd.congr_deriv ?_
  rw [show -n - 1 = -(n + 1) by omega, besselYInt_neg_int (n + 1), besselYInt_neg_int n]
  have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1) = -1 := by
    rw [zpow_add₀ (by norm_num), zpow_one, ← mul_assoc, h2, one_mul]
  push_cast; linear_combination besselYInt (n + 1) x * h1 + ((n : ℝ) / x * besselYInt n x) * h2

/-- Pointwise order-raising derivative formula for `Real.besselYInt n` on `(0, ∞)`. -/
theorem deriv_besselYInt (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (besselYInt n) x = -besselYInt (n + 1) x + (n : ℝ) / x * besselYInt n x :=
  (hasDerivAt_besselYInt n hx).deriv

/-- Symmetric derivative `Y_n'(x) = (Y_{n - 1}(x) - Y_{n + 1}(x)) / 2` on `(0, ∞)`. -/
theorem hasDerivAt_besselYInt_div (n : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselYInt n) ((besselYInt (n - 1) x - besselYInt (n + 1) x) / 2) x := by
  have h1 := hasDerivAt_besselYInt_sub_div n hx
  have heq := h1.unique (hasDerivAt_besselYInt n hx)
  exact h1.congr_deriv (by linarith)

/-- Pointwise symmetric derivative `deriv (Real.besselYInt n) x = (Y_{n - 1}(x) - Y_{n + 1}(x)) / 2`
for `0 < x`. -/
theorem deriv_besselYInt_eq_sub_div (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (besselYInt n) x = (besselYInt (n - 1) x - besselYInt (n + 1) x) / 2 :=
  (hasDerivAt_besselYInt_div n hx).deriv

/-- Three-term contiguous recurrence `Y_{n - 1}(x) + Y_{n + 1}(x) = (2 n / x) Y_n(x)` on
`(0, ∞)`. -/
theorem besselYInt_sub_one_add (n : ℤ) {x : ℝ} (hx : 0 < x) :
    besselYInt (n - 1) x + besselYInt (n + 1) x = 2 * (n : ℝ) / x * besselYInt n x := by
  linear_combination (hasDerivAt_besselYInt_sub_div n hx).unique (hasDerivAt_besselYInt n hx)

/-- Multiplicative three-term recurrence `2 n Y_n(x) = x Y_{n - 1}(x) + x Y_{n + 1}(x)` on
`(0, ∞)`. -/
theorem two_mul_self_mul_besselYInt (n : ℤ) {x : ℝ} (hx : 0 < x) :
    2 * (n : ℝ) * besselYInt n x = x * besselYInt (n - 1) x + x * besselYInt (n + 1) x := by
  have h := besselYInt_sub_one_add n hx; field_simp [hx.ne'] at h; linarith

/-- **Bessel's differential equation** for `Real.besselYInt n` on `(0, ∞)`. -/
theorem sq_mul_deriv_deriv_besselYInt_add (n : ℤ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (besselYInt n)) x + x * deriv (besselYInt n) x +
      (x ^ 2 - (n : ℝ) ^ 2) * besselYInt n x = 0 := by
  have hev : deriv (besselYInt n) =ᶠ[𝓝 x]
      fun y ↦ (besselYInt (n - 1) y - besselYInt (n + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hx] with y hy using deriv_besselYInt_eq_sub_div n hy
  have hd2 := (((hasDerivAt_besselYInt_div (n - 1) hx).sub
    (hasDerivAt_besselYInt_div (n + 1) hx)).div_const 2).congr_of_eventuallyEq hev
  have h0 := two_mul_self_mul_besselYInt n hx
  have hm := two_mul_self_mul_besselYInt (n - 1) hx
  have hp := two_mul_self_mul_besselYInt (n + 1) hx
  rw [hd2.deriv, deriv_besselYInt_eq_sub_div n hx]
  rw [show n - 1 + 1 = n by omega] at hm ⊢
  rw [show n + 1 - 1 = n by omega] at hp ⊢
  push_cast at hm hp; linear_combination -x / 4 * hm - x / 4 * hp - (n : ℝ) / 2 * h0

end Real

namespace Complex

/-- Pointwise derivative `deriv (Complex.hankelH1Int n) x = (deriv J_n x) + i (deriv Y_n x)` for
`0 < x`. -/
theorem deriv_hankelH1Int_eq_add (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (hankelH1Int n) x =
      ((deriv (Real.besselJ (n : ℝ)) x : ℝ) : ℂ) +
        Complex.I * ((deriv (Real.besselYInt n) x : ℝ) : ℂ) := by
  have hd : HasDerivAt (hankelH1Int n) _ x :=
    ((ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_besselJ_int n x)).add
      ((ofRealCLM.hasFDerivAt.comp_hasDerivAt x
        (Real.hasDerivAt_besselYInt n hx)).const_mul Complex.I)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  rw [hd.deriv, (Real.hasDerivAt_besselJ_int n x).deriv, (Real.hasDerivAt_besselYInt n hx).deriv]
  rfl

/-- Order-lowering derivative `(H_n^{(1)})'(x) = H_{n - 1}^{(1)}(x) - (n / x) H_n^{(1)}(x)` on
`(0, ∞)`. -/
theorem hasDerivAt_hankelH1Int_sub_div (n : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hankelH1Int n)
      (hankelH1Int (n - 1) x - ((n : ℂ) / (x : ℂ)) * hankelH1Int n x) x := by
  refine (((contDiffAt_hankelH1Int n hx).differentiableAt (by norm_num)).hasDerivAt).congr_deriv ?_
  rw [deriv_hankelH1Int_eq_add n hx, Real.deriv_besselJ_int_eq_sub_div,
    (Real.hasDerivAt_besselYInt_sub_div n hx).deriv, hankelH1Int, hankelH1Int]
  have hrec := Real.two_mul_self_mul_besselJ (n : ℝ) x
  rw [show (n : ℝ) - 1 = ((n - 1 : ℤ) : ℝ) by push_cast; ring,
    show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; ring] at hrec ⊢
  rw [show (Real.besselJ (n - 1 : ℤ) x - Real.besselJ (n + 1 : ℤ) x) / 2 =
    Real.besselJ (n - 1 : ℤ) x - (n : ℝ) / x * Real.besselJ n x by field_simp [hx.ne']; linarith]
  push_cast; ring

/-- Order-raising derivative `(H_n^{(1)})'(x) = -H_{n + 1}^{(1)}(x) + (n / x) H_n^{(1)}(x)` on
`(0, ∞)`. -/
theorem hasDerivAt_hankelH1Int (n : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hankelH1Int n)
      (-hankelH1Int (n + 1) x + ((n : ℂ) / (x : ℂ)) * hankelH1Int n x) x := by
  refine (((contDiffAt_hankelH1Int n hx).differentiableAt (by norm_num)).hasDerivAt).congr_deriv ?_
  rw [deriv_hankelH1Int_eq_add n hx, Real.deriv_besselJ_int n hx.ne', Real.deriv_besselYInt n hx,
    show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; ring, hankelH1Int, hankelH1Int]
  push_cast; ring

/-- Symmetric derivative `(H_n^{(1)})'(x) = (H_{n - 1}^{(1)}(x) - H_{n + 1}^{(1)}(x)) / 2` on
`(0, ∞)`. -/
theorem hasDerivAt_hankelH1Int_div (n : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hankelH1Int n) ((hankelH1Int (n - 1) x - hankelH1Int (n + 1) x) / 2) x := by
  have h1 := hasDerivAt_hankelH1Int_sub_div n hx
  have heq := h1.unique (hasDerivAt_hankelH1Int n hx)
  exact h1.congr_deriv (by linear_combination (1 / 2 : ℂ) * heq)

/-- Pointwise symmetric derivative formula for `Complex.hankelH1Int n` on `(0, ∞)`. -/
theorem deriv_hankelH1Int_eq_sub_div (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (hankelH1Int n) x = (hankelH1Int (n - 1) x - hankelH1Int (n + 1) x) / 2 :=
  (hasDerivAt_hankelH1Int_div n hx).deriv

/-- Pointwise order-raising derivative formula for `Complex.hankelH1Int n` on `(0, ∞)`. -/
theorem deriv_hankelH1Int (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (hankelH1Int n) x = -hankelH1Int (n + 1) x + ((n : ℂ) / (x : ℂ)) * hankelH1Int n x :=
  (hasDerivAt_hankelH1Int n hx).deriv

/-- Three-term recurrence `H_{n - 1}^{(1)}(x) + H_{n + 1}^{(1)}(x) = (2 n / x) H_n^{(1)}(x)` on
`(0, ∞)`. -/
theorem hankelH1Int_sub_one_add (n : ℤ) {x : ℝ} (hx : 0 < x) :
    hankelH1Int (n - 1) x + hankelH1Int (n + 1) x = 2 * (n : ℂ) / (x : ℂ) * hankelH1Int n x := by
  linear_combination (hasDerivAt_hankelH1Int_sub_div n hx).unique (hasDerivAt_hankelH1Int n hx)

/-- Order-lowering derivative `(H_n^{(2)})'(x) = H_{n - 1}^{(2)}(x) - (n / x) H_n^{(2)}(x)` on
`(0, ∞)`. -/
theorem hasDerivAt_hankelH2Int_sub_div (n : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hankelH2Int n)
      (hankelH2Int (n - 1) x - ((n : ℂ) / (x : ℂ)) * hankelH2Int n x) x := by
  refine (((starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_hankelH1Int_sub_div n hx)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (star_hankelH1Int n y).symm)).congr_deriv ?_
  change star (hankelH1Int (n - 1) x - ((n : ℂ) / (x : ℂ)) * hankelH1Int n x) = _
  simp [star_div₀]

/-- Order-raising derivative `(H_n^{(2)})'(x) = -H_{n + 1}^{(2)}(x) + (n / x) H_n^{(2)}(x)` on
`(0, ∞)`. -/
theorem hasDerivAt_hankelH2Int (n : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hankelH2Int n)
      (-hankelH2Int (n + 1) x + ((n : ℂ) / (x : ℂ)) * hankelH2Int n x) x := by
  refine (((starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_hankelH1Int n hx)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (star_hankelH1Int n y).symm)).congr_deriv ?_
  change star (-hankelH1Int (n + 1) x + ((n : ℂ) / (x : ℂ)) * hankelH1Int n x) = _
  simp [star_div₀]

/-- Symmetric derivative `(H_n^{(2)})'(x) = (H_{n - 1}^{(2)}(x) - H_{n + 1}^{(2)}(x)) / 2` on
`(0, ∞)`. -/
theorem hasDerivAt_hankelH2Int_div (n : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hankelH2Int n) ((hankelH2Int (n - 1) x - hankelH2Int (n + 1) x) / 2) x := by
  have h1 := hasDerivAt_hankelH2Int_sub_div n hx
  have heq := h1.unique (hasDerivAt_hankelH2Int n hx)
  exact h1.congr_deriv (by linear_combination (1 / 2 : ℂ) * heq)

/-- Pointwise derivative `deriv (Complex.hankelH2Int n) x = star (deriv (hankelH1Int n) x)` on
`(0, ∞)`. -/
theorem deriv_hankelH2Int_eq_star (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (hankelH2Int n) x = star (deriv (hankelH1Int n) x) := by
  rw [(hasDerivAt_hankelH2Int n hx).deriv, (hasDerivAt_hankelH1Int n hx).deriv]; simp [star_div₀]

/-- Pointwise derivative `deriv (Complex.hankelH2Int n) x = (deriv J_n x) - i (deriv Y_n x)` for
`0 < x`. -/
theorem deriv_hankelH2Int_eq_sub (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (hankelH2Int n) x =
      ((deriv (Real.besselJ (n : ℝ)) x : ℝ) : ℂ) -
        Complex.I * ((deriv (Real.besselYInt n) x : ℝ) : ℂ) := by
  rw [deriv_hankelH2Int_eq_star n hx, deriv_hankelH1Int_eq_add n hx]; simp [sub_eq_add_neg]

/-- Pointwise symmetric derivative formula for `Complex.hankelH2Int n` on `(0, ∞)`. -/
theorem deriv_hankelH2Int_eq_sub_div (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (hankelH2Int n) x = (hankelH2Int (n - 1) x - hankelH2Int (n + 1) x) / 2 :=
  (hasDerivAt_hankelH2Int_div n hx).deriv

/-- Pointwise order-raising derivative formula for `Complex.hankelH2Int n` on `(0, ∞)`. -/
theorem deriv_hankelH2Int (n : ℤ) {x : ℝ} (hx : 0 < x) :
    deriv (hankelH2Int n) x = -hankelH2Int (n + 1) x + ((n : ℂ) / (x : ℂ)) * hankelH2Int n x :=
  (hasDerivAt_hankelH2Int n hx).deriv

/-- Three-term recurrence `H_{n - 1}^{(2)}(x) + H_{n + 1}^{(2)}(x) = (2 n / x) H_n^{(2)}(x)` on
`(0, ∞)`. -/
theorem hankelH2Int_sub_one_add (n : ℤ) {x : ℝ} (hx : 0 < x) :
    hankelH2Int (n - 1) x + hankelH2Int (n + 1) x = 2 * (n : ℂ) / (x : ℂ) * hankelH2Int n x := by
  linear_combination (hasDerivAt_hankelH2Int_sub_div n hx).unique (hasDerivAt_hankelH2Int n hx)

/-- **Bessel's differential equation** for `Complex.hankelH1Int n` on `(0, ∞)`. -/
theorem sq_mul_deriv_deriv_hankelH1Int_add (n : ℤ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ 2 * deriv (deriv (hankelH1Int n)) x + (x : ℂ) * deriv (hankelH1Int n) x +
      ((x : ℂ) ^ 2 - (n : ℂ) ^ 2) * hankelH1Int n x = 0 := by
  have hev : deriv (hankelH1Int n) =ᶠ[𝓝 x] fun y ↦
      ((deriv (Real.besselJ (n : ℝ)) y : ℝ) : ℂ) +
        Complex.I * ((deriv (Real.besselYInt n) y : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_nhds hx] with y hy using deriv_hankelH1Int_eq_add n hy
  have hdJ2 : DifferentiableAt ℝ (deriv (Real.besselJ (n : ℝ))) x :=
    (((Real.contDiff_besselJ_int n).contDiffAt (x := x)).derivWithin (m := 1) (by simp))
      |>.differentiableAt one_ne_zero
  have hdY2 : DifferentiableAt ℝ (deriv (Real.besselYInt n)) x :=
    ((Real.contDiffAt_besselYInt n hx).derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero
  have hd2 := ((ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdJ2.hasDerivAt).add
    ((ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdY2.hasDerivAt).const_mul Complex.I))
    |>.congr_of_eventuallyEq hev
  rw [hd2.deriv, deriv_hankelH1Int_eq_add n hx, hankelH1Int]; dsimp only [ofRealCLM_apply]
  have hJc := congrArg ofReal (Real.sq_mul_deriv_deriv_besselJ_int_add n x)
  have hYc := congrArg ofReal (Real.sq_mul_deriv_deriv_besselYInt_add n hx)
  push_cast at hJc hYc; linear_combination hJc + Complex.I * hYc

/-- **Bessel's differential equation** for `Complex.hankelH2Int n` on `(0, ∞)`. -/
theorem sq_mul_deriv_deriv_hankelH2Int_add (n : ℤ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ 2 * deriv (deriv (hankelH2Int n)) x + (x : ℂ) * deriv (hankelH2Int n) x +
      ((x : ℂ) ^ 2 - (n : ℂ) ^ 2) * hankelH2Int n x = 0 := by
  have h := congrArg star (sq_mul_deriv_deriv_hankelH1Int_add n hx)
  have hd2 : deriv (deriv (hankelH2Int n)) x = star (deriv (deriv (hankelH1Int n)) x) := by
    have hev : deriv (hankelH2Int n) =ᶠ[𝓝 x] fun y ↦ star (deriv (hankelH1Int n) y) := by
      filter_upwards [eventually_gt_nhds hx] with y hy using deriv_hankelH2Int_eq_star n hy
    have hd1 : DifferentiableAt ℝ (deriv (hankelH1Int n)) x :=
      ((contDiffAt_hankelH1Int n hx).derivWithin (m := 1) (by simp)).differentiableAt one_ne_zero
    exact (((starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      hd1.hasDerivAt).congr_of_eventuallyEq hev).deriv
  rw [hd2, deriv_hankelH2Int_eq_star n hx, ← star_hankelH1Int]; simpa using h

end Complex

end
