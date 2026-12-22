module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Lp
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Real-Valued Periodic Bessel-Sobolev Spaces on the Circle

For period `T : ℝ` and order `s : ℝ`, the real periodic Bessel-Sobolev space
$H^s(\mathbb{R}/T\mathbb{Z}; \mathbb{R})$ consists of Hermitian Fourier sequences `c : ℤ → ℂ`
(`c (-n) = star (c n)`) with `∑' n : ℤ, (1 + (2πn / T)²) ^ s * ‖c n‖² < ∞`. This module builds the
real Hilbert scale `PeriodicBessel.CircleBesselSobolev T s`, the `TauCeti.CircleSobolev` bridge,
modes, truncations, dense inclusions, the real `L²` Parseval isometry, contractive derivatives,
Sobolev $C^m$ embeddings and smooth liftings, the Banach algebra (`s > 1 / 2`), and sharpness.

## Main declarations

* `PeriodicBessel.besselFreq`, `PeriodicBessel.besselWeight`, `PeriodicBessel.CircleBesselSobolev`
* `PeriodicBessel.toCircleSobolevCLM`, `PeriodicBessel.ofHermitianCircleSobolev`,
  `PeriodicBessel.constEl`, `PeriodicBessel.cosMode`, `PeriodicBessel.sinMode`,
  `PeriodicBessel.truncProj`, `PeriodicBessel.inclusion`, `PeriodicBessel.toRealLpₗᵢ`
* `PeriodicBessel.derivCLM`, `PeriodicBessel.iterDerivCLM`, `PeriodicBessel.toContinuousMap`,
  `PeriodicBessel.toPeriodicFun`, `PeriodicBessel.ofContDiffPeriodic`,
  `PeriodicBessel.ofSmoothPeriodic`, `PeriodicBessel.mulCLM`

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
open Filter MeasureTheory Topology
open scoped ContDiff InnerProductSpace Real
namespace PeriodicBessel

/-! ### 1. Bessel Frequencies and Multiplier Weights -/
/-- The `n`-th angular Fourier frequency `2πn / T` associated with period `T`. -/
def besselFreq (T : ℝ) (n : ℤ) : ℝ := 2 * π * (n : ℝ) / T
/-- Unfolding identity for `PeriodicBessel.besselFreq`. -/
theorem besselFreq_def (T : ℝ) (n : ℤ) : besselFreq T n = 2 * π * (n : ℝ) / T := by rfl
@[simp] theorem besselFreq_zero (T : ℝ) : besselFreq T 0 = 0 := by simp [besselFreq_def]
@[simp] theorem besselFreq_neg (T : ℝ) (n : ℤ) : besselFreq T (-n) = -besselFreq T n := by
  simp only [besselFreq_def, Int.cast_neg]; ring
/-- `besselFreq T` is additive in the integer frequency index. -/
theorem besselFreq_add (T : ℝ) (m n : ℤ) :
    besselFreq T (m + n) = besselFreq T m + besselFreq T n := by
  simp only [besselFreq_def, Int.cast_add]; ring
/-- For `0 < T`, `|besselFreq T n| = 2π |n| / T`. -/
theorem abs_besselFreq {T : ℝ} (hT : 0 < T) (n : ℤ) :
    |besselFreq T n| = 2 * π * |(n : ℝ)| / T := by
  rw [besselFreq_def, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
    abs_of_pos hT]
private lemma norm_derivMultiplier_eq_abs_besselFreq {T : ℝ} (hT : 0 < T) (n : ℤ) :
    ‖(2 * π * Complex.I * n / T : ℂ)‖ = |besselFreq T n| := by
  rw [TauCeti.norm_two_pi_I_mul_intCast_div hT, abs_besselFreq hT]; ring
/-- The inhomogeneous Bessel-Sobolev weight `(1 + (2πn / T)²) ^ (s / 2)`. -/
def besselWeight (T s : ℝ) (n : ℤ) : ℝ := (1 + besselFreq T n ^ 2) ^ (s / 2)
/-- Unfolding identity for `PeriodicBessel.besselWeight`. -/
theorem besselWeight_def (T s : ℝ) (n : ℤ) :
    besselWeight T s n = (1 + besselFreq T n ^ 2) ^ (s / 2) := by rfl
private lemma one_add_besselFreq_sq_pos (T : ℝ) (n : ℤ) : 0 < 1 + besselFreq T n ^ 2 :=
  zero_lt_one.trans_le (le_add_of_nonneg_right (sq_nonneg _))
@[simp] theorem besselWeight_zero_left (T : ℝ) (n : ℤ) : besselWeight T 0 n = 1 := by
  simp [besselWeight_def]
@[simp] theorem besselWeight_zero_right (T s : ℝ) : besselWeight T s 0 = 1 := by
  simp [besselWeight_def]
@[simp] theorem besselWeight_neg_freq (T s : ℝ) (n : ℤ) :
    besselWeight T s (-n) = besselWeight T s n := by simp [besselWeight_def]
/-- `besselWeight T s n` is strictly positive for all `T, s : ℝ` and `n : ℤ`. -/
theorem besselWeight_pos (T s : ℝ) (n : ℤ) : 0 < besselWeight T s n :=
  Real.rpow_pos_of_pos (one_add_besselFreq_sq_pos T n) (s / 2)
/-- `besselWeight T s n` is nonnegative for all `T, s : ℝ` and `n : ℤ`. -/
theorem besselWeight_nonneg (T s : ℝ) (n : ℤ) : 0 ≤ besselWeight T s n :=
  (besselWeight_pos T s n).le
@[simp] theorem abs_besselWeight (T s : ℝ) (n : ℤ) : |besselWeight T s n| = besselWeight T s n :=
  abs_of_pos (besselWeight_pos T s n)
/-- The real norm of `besselWeight T s n` equals `besselWeight T s n`. -/
theorem norm_besselWeight (T s : ℝ) (n : ℤ) : ‖besselWeight T s n‖ = besselWeight T s n :=
  Real.norm_of_nonneg (besselWeight_nonneg T s n)
/-- Multiplicativity of `besselWeight` in the regularity order `s`. -/
theorem besselWeight_add (T s₁ s₂ : ℝ) (n : ℤ) :
    besselWeight T (s₁ + s₂) n = besselWeight T s₁ n * besselWeight T s₂ n := by
  rw [besselWeight_def, besselWeight_def, besselWeight_def, add_div,
    Real.rpow_add (one_add_besselFreq_sq_pos T n)]
private lemma besselWeight_neg_order (T s : ℝ) (n : ℤ) :
    besselWeight T (-s) n = (besselWeight T s n)⁻¹ := by
  rw [besselWeight_def, besselWeight_def, neg_div,
    Real.rpow_neg (one_add_besselFreq_sq_pos T n).le]
private lemma besselWeight_mul_neg_order (T s : ℝ) (n : ℤ) :
    besselWeight T s n * besselWeight T (-s) n = 1 := by
  rw [besselWeight_neg_order, mul_inv_cancel₀ (besselWeight_pos T s n).ne']
/-- The square of `besselWeight T s n` is `(1 + besselFreq T n ^ 2) ^ s`. -/
theorem besselWeight_sq (T s : ℝ) (n : ℤ) :
    besselWeight T s n ^ 2 = (1 + besselFreq T n ^ 2) ^ s := by
  rw [besselWeight_def, ← Real.rpow_natCast, Nat.cast_ofNat,
    ← Real.rpow_mul (one_add_besselFreq_sq_pos T n).le, div_mul_cancel₀ _ two_ne_zero]
/-- For `0 ≤ s`, the Bessel weight is bounded below by `1`. -/
theorem one_le_besselWeight (T : ℝ) {s : ℝ} (hs : 0 ≤ s) (n : ℤ) : 1 ≤ besselWeight T s n :=
  Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _)) (div_nonneg hs zero_le_two)
/-- Monotonicity of `besselWeight T s n` in the regularity order `s`. -/
theorem besselWeight_le_besselWeight (T : ℝ) {r s : ℝ} (hrs : r ≤ s) (n : ℤ) :
    besselWeight T r n ≤ besselWeight T s n :=
  Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
    (div_le_div_of_nonneg_right hrs zero_le_two)
/-- First-order symbol bound `|besselFreq T n| * besselWeight T s n ≤ besselWeight T (s + 1) n`. -/
theorem abs_besselFreq_mul_besselWeight_le (T s : ℝ) (n : ℤ) :
    |besselFreq T n| * besselWeight T s n ≤ besselWeight T (s + 1) n := by
  have h1 : |besselFreq T n| ≤ besselWeight T 1 n := by
    rw [besselWeight_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_of_nonneg_right h1 (besselWeight_nonneg T s n)).trans_eq
    (by rw [add_comm s 1, besselWeight_add])
private lemma pow_abs_besselFreq_mul_besselWeight_le (T s : ℝ) (k : ℕ) (n : ℤ) :
    |besselFreq T n| ^ k * besselWeight T s n ≤ besselWeight T (s + k) n := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    calc |besselFreq T n| ^ (k + 1) * besselWeight T s n
        = |besselFreq T n| ^ k * (|besselFreq T n| * besselWeight T s n) := by ring
      _ ≤ |besselFreq T n| ^ k * besselWeight T (s + 1) n :=
          mul_le_mul_of_nonneg_left (abs_besselFreq_mul_besselWeight_le T s n) (by positivity)
      _ ≤ besselWeight T (s + 1 + k) n := ih (s + 1)
      _ = besselWeight T (s + (k + 1 : ℕ)) n := by push_cast; ring_nf

private lemma besselWeight_add_freq_le_of_nonneg (T : ℝ) {s : ℝ} (hs : 0 ≤ s) (m n : ℤ) :
    besselWeight T s (m + n) ≤ 2 ^ (s / 2) * besselWeight T s m * besselWeight T s n := by
  simp only [besselWeight_def]
  rw [← Real.mul_rpow zero_le_two (one_add_besselFreq_sq_pos T m).le,
    ← Real.mul_rpow (by positivity) (one_add_besselFreq_sq_pos T n).le]
  refine Real.rpow_le_rpow (one_add_besselFreq_sq_pos T (m + n)).le ?_ (div_nonneg hs zero_le_two)
  rw [besselFreq_add]
  nlinarith [sq_nonneg (besselFreq T m - besselFreq T n),
    sq_nonneg (besselFreq T m * besselFreq T n)]
/-- **Peetre's inequality** for the Bessel weight:
`besselWeight T s (m + n) ≤ 2 ^ (|s| / 2) * besselWeight T |s| m * besselWeight T s n`. -/
theorem besselWeight_add_freq_le (T s : ℝ) (m n : ℤ) :
    besselWeight T s (m + n) ≤ 2 ^ (|s| / 2) * besselWeight T |s| m * besselWeight T s n := by
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]; exact besselWeight_add_freq_le_of_nonneg T hs m n
  · rw [abs_of_neg hs]
    have h := besselWeight_add_freq_le_of_nonneg T (neg_nonneg.2 hs.le) (-m) (m + n)
    rw [neg_add_cancel_left, besselWeight_neg_freq, besselWeight_neg_order T s n,
      besselWeight_neg_order T s (m + n), inv_le_iff_one_le_mul₀ (besselWeight_pos T s n)] at h
    have hmn := besselWeight_pos T s (m + n)
    calc besselWeight T s (m + n)
        ≤ 2 ^ (-s / 2) * besselWeight T (-s) m * (besselWeight T s (m + n))⁻¹ *
            besselWeight T s n * besselWeight T s (m + n) := le_mul_of_one_le_left hmn.le h
      _ = 2 ^ (-s / 2) * besselWeight T (-s) m * besselWeight T s n := by field_simp [hmn.ne']

/-- Lower comparison constant relating `TauCeti.CircleSobolev.weight s` to `besselWeight T s`. -/
def circleWeightLowerConst (T s : ℝ) : ℝ :=
  min ((min 1 (2 * π / T) / √2) ^ s) ((max 1 (2 * π / T)) ^ s)
/-- Upper comparison constant relating `besselWeight T s` to `TauCeti.CircleSobolev.weight s`. -/
def circleWeightUpperConst (T s : ℝ) : ℝ :=
  max ((min 1 (2 * π / T) / √2) ^ s) ((max 1 (2 * π / T)) ^ s)
private lemma min_div_sqrt_two_pos {T : ℝ} (hT : 0 < T) : 0 < min 1 (2 * π / T) / √2 :=
  div_pos (lt_min zero_lt_one (div_pos (by positivity) hT)) (Real.sqrt_pos.2 zero_lt_two)
private lemma max_one_freq_pos (T : ℝ) : 0 < max 1 (2 * π / T) := lt_max_of_lt_left zero_lt_one
/-- `circleWeightLowerConst T s` is strictly positive when `0 < T`. -/
theorem circleWeightLowerConst_pos {T : ℝ} (hT : 0 < T) (s : ℝ) :
    0 < circleWeightLowerConst T s :=
  lt_min (Real.rpow_pos_of_pos (min_div_sqrt_two_pos hT) s)
    (Real.rpow_pos_of_pos (max_one_freq_pos T) s)
/-- `circleWeightUpperConst T s` is strictly positive when `0 < T`. -/
theorem circleWeightUpperConst_pos {T : ℝ} (hT : 0 < T) (s : ℝ) :
    0 < circleWeightUpperConst T s := (circleWeightLowerConst_pos hT s).trans_le min_le_max

private lemma besselWeight_one_bounds {T : ℝ} (hT : 0 < T) (n : ℤ) :
    (min 1 (2 * π / T) / √2) * TauCeti.CircleSobolev.weight 1 n ≤ besselWeight T 1 n ∧
      besselWeight T 1 n ≤ max 1 (2 * π / T) * TauCeti.CircleSobolev.weight 1 n := by
  set α : ℝ := 2 * π / T; have hα : 0 < α := div_pos (by positivity) hT
  set x : ℝ := |(n : ℝ)|; have hx : 0 ≤ x := abs_nonneg _
  have hfreq : besselFreq T n ^ 2 = α ^ 2 * x ^ 2 := by
    rw [← sq_abs, abs_besselFreq hT]; dsimp [α, x]; ring
  rw [TauCeti.CircleSobolev.weight_def, Real.rpow_one, besselWeight_def, hfreq, ← Real.sqrt_eq_rpow]
  set m : ℝ := min 1 α; set M : ℝ := max 1 α
  have hm0 : 0 ≤ m := (lt_min zero_lt_one hα).le
  have hMx : 0 ≤ M * (1 + x) := mul_nonneg (zero_le_one.trans (le_max_left 1 α)) (by linarith)
  refine ⟨Real.le_sqrt_of_sq_le ?_, (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hMx)⟩
  · rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two]
    have hm1 : m ^ 2 ≤ 1 := by
      rw [sq]; simpa only [mul_one] using mul_self_le_mul_self hm0 (min_le_left 1 α)
    have hmα : m ^ 2 ≤ α ^ 2 := by rw [sq, sq]; exact mul_self_le_mul_self hm0 (min_le_right 1 α)
    calc m ^ 2 / 2 * (1 + x) ^ 2 ≤ m ^ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (1 - x)]
      _ = m ^ 2 + m ^ 2 * x ^ 2 := by ring
      _ ≤ 1 + α ^ 2 * x ^ 2 := add_le_add hm1 (mul_le_mul_of_nonneg_right hmα (sq_nonneg x))
  · have hM1 : 1 ≤ M ^ 2 := by
      rw [sq]; simpa only [mul_one] using mul_self_le_mul_self zero_le_one (le_max_left 1 α)
    have hMα : α ^ 2 ≤ M ^ 2 := by rw [sq, sq]; exact mul_self_le_mul_self hα.le (le_max_right 1 α)
    calc 1 + α ^ 2 * x ^ 2
        ≤ M ^ 2 + M ^ 2 * x ^ 2 := add_le_add hM1 (mul_le_mul_of_nonneg_right hMα (sq_nonneg x))
      _ ≤ (M * (1 + x)) ^ 2 := by nlinarith [mul_nonneg (sq_nonneg M) hx]
/-- Lower bound comparing `TauCeti.CircleSobolev.weight s n` with `besselWeight T s n`. -/
theorem circleWeightLowerConst_mul_weight_le {T : ℝ} (hT : 0 < T) (s : ℝ) (n : ℤ) :
    circleWeightLowerConst T s * TauCeti.CircleSobolev.weight s n ≤ besselWeight T s n := by
  obtain ⟨hlo, hhi⟩ := besselWeight_one_bounds hT n
  have hw_pos := TauCeti.CircleSobolev.weight_pos 1 n
  have hbw : besselWeight T s n = besselWeight T 1 n ^ s := by
    rw [besselWeight_def, besselWeight_def, ← Real.rpow_mul (one_add_besselFreq_sq_pos T n).le]
    ring_nf
  have hcw : TauCeti.CircleSobolev.weight s n = TauCeti.CircleSobolev.weight 1 n ^ s := by
    rw [TauCeti.CircleSobolev.weight_def, TauCeti.CircleSobolev.weight_def, Real.rpow_one]
  rw [hbw, hcw]; rcases le_or_gt 0 s with hs | hs
  · calc circleWeightLowerConst T s * TauCeti.CircleSobolev.weight 1 n ^ s
        ≤ (min 1 (2 * π / T) / √2) ^ s * TauCeti.CircleSobolev.weight 1 n ^ s :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hw_pos.le s)
      _ = ((min 1 (2 * π / T) / √2) * TauCeti.CircleSobolev.weight 1 n) ^ s :=
          (Real.mul_rpow (min_div_sqrt_two_pos hT).le hw_pos.le).symm
      _ ≤ besselWeight T 1 n ^ s := Real.rpow_le_rpow (by positivity) hlo hs
  · calc circleWeightLowerConst T s * TauCeti.CircleSobolev.weight 1 n ^ s
        ≤ (max 1 (2 * π / T)) ^ s * TauCeti.CircleSobolev.weight 1 n ^ s :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hw_pos.le s)
      _ = (max 1 (2 * π / T) * TauCeti.CircleSobolev.weight 1 n) ^ s :=
          (Real.mul_rpow (max_one_freq_pos T).le hw_pos.le).symm
      _ ≤ besselWeight T 1 n ^ s := Real.rpow_le_rpow_of_nonpos (besselWeight_pos T 1 n) hhi hs.le
private lemma circleWeightLowerConst_neg {T : ℝ} (hT : 0 < T) (s : ℝ) :
    circleWeightLowerConst T (-s) = (circleWeightUpperConst T s)⁻¹ := by
  dsimp [circleWeightLowerConst, circleWeightUpperConst]
  rw [Real.rpow_neg (min_div_sqrt_two_pos hT).le, Real.rpow_neg (max_one_freq_pos T).le]
  have ha : 0 < (min 1 (2 * π / T) / √2) ^ s := Real.rpow_pos_of_pos (min_div_sqrt_two_pos hT) s
  have hb : 0 < (max 1 (2 * π / T)) ^ s := Real.rpow_pos_of_pos (max_one_freq_pos T) s
  rcases le_total ((min 1 (2 * π / T) / √2) ^ s) ((max 1 (2 * π / T)) ^ s) with h | h
  · rw [max_eq_right h, min_eq_right (inv_anti₀ ha h)]
  · rw [max_eq_left h, min_eq_left (inv_anti₀ hb h)]
/-- Upper bound comparing `besselWeight T s n` with `TauCeti.CircleSobolev.weight s n`. -/
theorem besselWeight_le_circleWeightUpperConst_mul_weight {T : ℝ} (hT : 0 < T) (s : ℝ) (n : ℤ) :
    besselWeight T s n ≤ circleWeightUpperConst T s * TauCeti.CircleSobolev.weight s n := by
  have h := circleWeightLowerConst_mul_weight_le hT (-s) n
  rwa [circleWeightLowerConst_neg hT, TauCeti.CircleSobolev.weight_neg, besselWeight_neg_order,
    ← mul_inv, inv_le_inv₀ (mul_pos (circleWeightUpperConst_pos hT s)
      (TauCeti.CircleSobolev.weight_pos s n)) (besselWeight_pos T s n)] at h
/-- Two-sided equivalence of `besselWeight T s` and `TauCeti.CircleSobolev.weight s` for `0 < T`. -/
theorem exists_pos_circleWeight_bounds {T : ℝ} (hT : 0 < T) (s : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℤ,
      c₁ * TauCeti.CircleSobolev.weight s n ≤ besselWeight T s n ∧
        besselWeight T s n ≤ c₂ * TauCeti.CircleSobolev.weight s n :=
  ⟨circleWeightLowerConst T s, circleWeightLowerConst_pos hT s, circleWeightUpperConst T s,
    circleWeightUpperConst_pos hT s, fun n ↦ ⟨circleWeightLowerConst_mul_weight_le hT s n,
      besselWeight_le_circleWeightUpperConst_mul_weight hT s n⟩⟩

/-! ### 2. The Real Hilbert Space `CircleBesselSobolev T s` -/
/-- The real-valued periodic Bessel-Sobolev space $H^s(\mathbb{R}/T\mathbb{Z}; \mathbb{R})$,
consisting of Hermitian-symmetric Bessel-square-summable Fourier coefficient sequences. -/
@[ext] structure CircleBesselSobolev (T s : ℝ) where
  /-- Complex Fourier coefficient sequence indexed by `ℤ`. -/
  coeff : ℤ → ℂ
  /-- Reality (Hermitian symmetry) condition `c(-n) = conj(c(n))`. -/
  coeff_neg : ∀ n : ℤ, coeff (-n) = star (coeff n)
  /-- Finite Bessel-Sobolev energy `∑' n, (1 + (2πn / T)²) ^ s * ‖c n‖² < ∞`. -/
  summable_bessel : Summable fun n : ℤ ↦ (1 + besselFreq T n ^ 2) ^ s * ‖coeff n‖ ^ 2

section HilbertStructure
variable {T s : ℝ}
@[simp] theorem coeff_zero_im (u : CircleBesselSobolev T s) : (u.coeff 0).im = 0 := by
  have him := congrArg Complex.im (u.coeff_neg 0)
  simp only [neg_zero, Complex.star_def, Complex.conj_im] at him; linarith
private lemma memℓp_besselWeight_smul_iff (T s : ℝ) (c : ℤ → ℂ) :
    Memℓp (fun n : ℤ ↦ besselWeight T s n • c n) 2 ↔
      Summable fun n : ℤ ↦ (1 + besselFreq T n ^ 2) ^ s * ‖c n‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]; refine summable_congr fun n ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_besselWeight, mul_pow, besselWeight_sq]
private lemma memℓp_besselWeight_smul_coeff (u : CircleBesselSobolev T s) :
    Memℓp (fun n : ℤ ↦ besselWeight T s n • u.coeff n) 2 :=
  (memℓp_besselWeight_smul_iff T s u.coeff).2 u.summable_bessel
private lemma coeff_injective : Function.Injective (CircleBesselSobolev.coeff (T := T) (s := s)) :=
  fun _ _ ↦ CircleBesselSobolev.ext
/-- The zero element of `CircleBesselSobolev T s`. -/
instance CircleBesselSobolev.instZero : Zero (CircleBesselSobolev T s) :=
  ⟨⟨0, fun _ ↦ by simp, by simp⟩⟩
/-- Pointwise addition on `CircleBesselSobolev T s`. -/
instance CircleBesselSobolev.instAdd : Add (CircleBesselSobolev T s) :=
  ⟨fun u v ↦ ⟨u.coeff + v.coeff, fun n ↦ by simp [u.coeff_neg n, v.coeff_neg n], by
    refine (memℓp_besselWeight_smul_iff T s _).1 ?_
    convert (memℓp_besselWeight_smul_coeff u).add (memℓp_besselWeight_smul_coeff v) using 1
    ext n; simp [smul_add]⟩⟩
/-- Negation on `CircleBesselSobolev T s`. -/
instance CircleBesselSobolev.instNeg : Neg (CircleBesselSobolev T s) :=
  ⟨fun u ↦ ⟨-u.coeff, fun n ↦ by simp [u.coeff_neg n], by
    refine (memℓp_besselWeight_smul_iff T s _).1 ?_
    convert (memℓp_besselWeight_smul_coeff u).neg using 1; ext n; simp⟩⟩
/-- Subtraction on `CircleBesselSobolev T s`. -/
instance CircleBesselSobolev.instSub : Sub (CircleBesselSobolev T s) :=
  ⟨fun u v ↦ ⟨u.coeff - v.coeff, fun n ↦ by simp [u.coeff_neg n, v.coeff_neg n], by
    refine (memℓp_besselWeight_smul_iff T s _).1 ?_
    convert (memℓp_besselWeight_smul_coeff u).sub (memℓp_besselWeight_smul_coeff v) using 1
    ext n; simp [smul_sub]⟩⟩
/-- Real scalar multiplication on `CircleBesselSobolev T s`. -/
instance CircleBesselSobolev.instSMulReal : SMul ℝ (CircleBesselSobolev T s) :=
  ⟨fun c u ↦ ⟨c • u.coeff, fun n ↦ by simp [Complex.real_smul, u.coeff_neg n], by
    refine (memℓp_besselWeight_smul_iff T s _).1 ?_
    convert (memℓp_besselWeight_smul_coeff u).const_smul (c : ℂ) using 1
    ext n; simp only [Pi.smul_apply, Complex.real_smul]; ring⟩⟩
/-- Natural-number scalar multiplication on `CircleBesselSobolev T s`. -/
instance CircleBesselSobolev.instSMulNat : SMul ℕ (CircleBesselSobolev T s) :=
  ⟨fun k u ↦ (k : ℝ) • u⟩
/-- Integer scalar multiplication on `CircleBesselSobolev T s`. -/
instance CircleBesselSobolev.instSMulInt : SMul ℤ (CircleBesselSobolev T s) :=
  ⟨fun k u ↦ (k : ℝ) • u⟩
@[simp] theorem coeff_zero (n : ℤ) : (0 : CircleBesselSobolev T s).coeff n = 0 := rfl
@[simp] theorem coeff_add (u v : CircleBesselSobolev T s) (n : ℤ) :
    (u + v).coeff n = u.coeff n + v.coeff n := rfl
@[simp] theorem coeff_neg_el (u : CircleBesselSobolev T s) (n : ℤ) :
    (-u).coeff n = -u.coeff n := rfl
@[simp] theorem coeff_sub (u v : CircleBesselSobolev T s) (n : ℤ) :
    (u - v).coeff n = u.coeff n - v.coeff n := rfl
@[simp] theorem coeff_smul (c : ℝ) (u : CircleBesselSobolev T s) (n : ℤ) :
    (c • u).coeff n = c • u.coeff n := rfl
/-- Additive commutative group structure on `CircleBesselSobolev T s`. -/
instance CircleBesselSobolev.instAddCommGroup : AddCommGroup (CircleBesselSobolev T s) :=
  Function.Injective.addCommGroup CircleBesselSobolev.coeff (by exact coeff_injective) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u k ↦ funext fun n ↦ Nat.cast_smul_eq_nsmul ℝ k (u.coeff n))
    (fun u k ↦ funext fun n ↦ Int.cast_smul_eq_zsmul ℝ k (u.coeff n))
/-- Real vector space structure on `CircleBesselSobolev T s`. -/
instance CircleBesselSobolev.instModule : Module ℝ (CircleBesselSobolev T s) :=
  Function.Injective.module ℝ
    { toFun := CircleBesselSobolev.coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (by exact coeff_injective) fun _ _ ↦ rfl
@[simp] theorem coeff_sum {ι : Type*} (S : Finset ι) (f : ι → CircleBesselSobolev T s) (n : ℤ) :
    (∑ i ∈ S, f i).coeff n = ∑ i ∈ S, (f i).coeff n := by
  let L : CircleBesselSobolev T s →ₗ[ℝ] ℂ :=
    { toFun := fun u ↦ u.coeff n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact map_sum L f S

/-- Real-linear embedding of `CircleBesselSobolev T s` into `ℓ²(ℤ, ℂ)` via `besselWeight T s`. -/
@[expose] def toWeightedℓ2 : CircleBesselSobolev T s →ₗ[ℝ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun u := ⟨fun n ↦ besselWeight T s n • u.coeff n, by exact memℓp_besselWeight_smul_coeff u⟩
  map_add' u v := by ext n; exact smul_add (besselWeight T s n) (u.coeff n) (v.coeff n)
  map_smul' c u := by ext n; exact smul_comm (besselWeight T s n) c (u.coeff n)
@[simp] theorem toWeightedℓ2_apply (u : CircleBesselSobolev T s) (n : ℤ) :
    toWeightedℓ2 u n = besselWeight T s n • u.coeff n := rfl
private lemma toWeightedℓ2_injective : Function.Injective (toWeightedℓ2 (T := T) (s := s)) := by
  intro u v huv; ext n
  exact smul_right_injective ℂ (besselWeight_pos T s n).ne'
    (congrArg (fun f : lp (fun _ : ℤ ↦ ℂ) 2 ↦ f n) huv)

/-- Normed additive commutative group structure on `CircleBesselSobolev T s`. -/
instance CircleBesselSobolev.instNormedAddCommGroup :
    NormedAddCommGroup (CircleBesselSobolev T s) :=
  NormedAddCommGroup.induced _ _ (toWeightedℓ2 (T := T) (s := s)) (by exact toWeightedℓ2_injective)
/-- Real normed space structure on `CircleBesselSobolev T s`. -/
instance CircleBesselSobolev.instNormedSpace : NormedSpace ℝ (CircleBesselSobolev T s) :=
  NormedSpace.induced ℝ _ _ (toWeightedℓ2 (T := T) (s := s))
/-- Real inner product space structure on `CircleBesselSobolev T s`. -/
instance CircleBesselSobolev.instInnerProductSpace :
    InnerProductSpace ℝ (CircleBesselSobolev T s) :=
  InnerProductSpace.induced (toWeightedℓ2 (T := T) (s := s))

private lemma isClosed_hermitian_lp :
    IsClosed {f : lp (fun _ : ℤ ↦ ℂ) 2 | ∀ n : ℤ, f (-n) = star (f n)} := by
  have heval (m : ℤ) : Continuous fun f : lp (fun _ : ℤ ↦ ℂ) 2 ↦ f m :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ by
      simpa [dist_eq_norm, one_mul] using lp.norm_apply_le_norm (by norm_num) (f - g) m).continuous
  rw [show {f : lp (fun _ : ℤ ↦ ℂ) 2 | ∀ n : ℤ, f (-n) = star (f n)} =
      ⋂ n : ℤ, {f | f (-n) = star (f n)} by ext; simp]
  exact isClosed_iInter fun n ↦ isClosed_eq (heval (-n)) (continuous_star.comp (heval n))
/-- Completeness of the real Hilbert space `CircleBesselSobolev T s`. -/
instance CircleBesselSobolev.instCompleteSpace : CompleteSpace (CircleBesselSobolev T s) := by
  let J : CircleBesselSobolev T s →ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    { toWeightedℓ2 with norm_map' := fun _ ↦ rfl }
  rw [completeSpace_iff_isComplete_range J.isometry.isUniformInducing]
  suffices Set.range J = {f : lp (fun _ : ℤ ↦ ℂ) 2 | ∀ n : ℤ, f (-n) = star (f n)} from
    this ▸ isClosed_hermitian_lp.isComplete
  ext f; simp only [Set.mem_range, Set.mem_ofPred_eq]; constructor
  · rintro ⟨u, rfl⟩ n; simp [J, besselWeight_neg_freq, u.coeff_neg n, Complex.real_smul]
  · intro hf
    have hmem : Memℓp (fun n : ℤ ↦ besselWeight T s n • (besselWeight T (-s) n • f n)) 2 := by
      convert lp.memℓp f using 1
      ext n; rw [smul_smul, besselWeight_mul_neg_order, one_smul]
    refine ⟨⟨fun n ↦ besselWeight T (-s) n • f n,
      fun n ↦ by simp [besselWeight_neg_freq, hf n, Complex.real_smul],
      (memℓp_besselWeight_smul_iff T s _).1 hmem⟩, ?_⟩
    ext n; simp only [J, LinearIsometry.coe_mk, toWeightedℓ2_apply, smul_smul,
      besselWeight_mul_neg_order, one_smul]

/-- Parseval series for the squared Bessel-Sobolev norm. -/
theorem hasSum_norm_sq (u : CircleBesselSobolev T s) :
    HasSum (fun n : ℤ ↦ (1 + besselFreq T n ^ 2) ^ s * ‖u.coeff n‖ ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toWeightedℓ2 u)
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at h; convert h using 2 with n
  rw [Real.rpow_two, toWeightedℓ2_apply, norm_smul, norm_besselWeight, mul_pow, besselWeight_sq]
/-- Formula `‖u‖ ^ 2 = ∑' n, (1 + besselFreq T n ^ 2) ^ s * ‖u.coeff n‖ ^ 2`. -/
theorem norm_sq_eq_tsum (u : CircleBesselSobolev T s) :
    ‖u‖ ^ 2 = ∑' n : ℤ, (1 + besselFreq T n ^ 2) ^ s * ‖u.coeff n‖ ^ 2 :=
  (hasSum_norm_sq u).tsum_eq.symm
/-- Parseval series for the real inner product on `CircleBesselSobolev T s`. -/
theorem hasSum_inner (u v : CircleBesselSobolev T s) :
    HasSum (fun n : ℤ ↦ (1 + besselFreq T n ^ 2) ^ s * (u.coeff n * star (v.coeff n)).re)
      ⟪u, v⟫_ℝ := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (toWeightedℓ2 u) (toWeightedℓ2 v)
  convert h using 2 with n
  simp only [toWeightedℓ2_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    Complex.inner, ← besselWeight_sq]
  have hre : (v.coeff n * (starRingEnd ℂ) (u.coeff n)).re =
      (u.coeff n * star (v.coeff n)).re := by
    rw [← Complex.conj_re (v.coeff n * (starRingEnd ℂ) (u.coeff n)), map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.star_def, mul_comm]
  rw [hre]; ring
/-- Formula `⟪u, v⟫_ℝ = ∑' n, (1 + besselFreq T n ^ 2) ^ s * (u.coeff n * star (v.coeff n)).re`. -/
theorem inner_eq_tsum (u v : CircleBesselSobolev T s) :
    ⟪u, v⟫_ℝ = ∑' n : ℤ, (1 + besselFreq T n ^ 2) ^ s * (u.coeff n * star (v.coeff n)).re :=
  (hasSum_inner u v).tsum_eq.symm

private lemma tsum_im_eq_zero_of_neg_eq_star {g : ℤ → ℂ} (hg : Summable g)
    (hsym : ∀ n : ℤ, g (-n) = star (g n)) : (∑' n : ℤ, g n).im = 0 := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  have hL : L (∑' n : ℤ, g n) = ∑' n : ℤ, L (g n) := (hg.hasSum.mapL L).tsum_eq.symm
  have hLa (z : ℂ) : L z = star z := rfl
  have hconj : star (∑' n : ℤ, g n) = ∑' n : ℤ, g n := by
    rw [← hLa, hL]; simp only [hLa, ← hsym]; exact (Equiv.neg ℤ).tsum_eq g
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him; linarith
/-- Because `u` and `v` are Hermitian-symmetric, the full complex Bessel inner series is real
and equals `(⟪u, v⟫_ℝ : ℂ)`. -/
theorem tsum_ofReal_weight_mul_conj_eq_inner (u v : CircleBesselSobolev T s) :
    (∑' n : ℤ, (((1 + besselFreq T n ^ 2) ^ s : ℝ) : ℂ) * u.coeff n * star (v.coeff n)) =
      (⟪u, v⟫_ℝ : ℂ) := by
  set g : ℤ → ℂ := fun n ↦ (((1 + besselFreq T n ^ 2) ^ s : ℝ) : ℂ) * u.coeff n * star (v.coeff n)
  have hg_sum : Summable g := by
    refine Summable.congr (lp.summable_inner (𝕜 := ℂ) (toWeightedℓ2 v) (toWeightedℓ2 u)) fun n ↦ ?_
    simp only [toWeightedℓ2_apply, Complex.real_smul, RCLike.inner_apply, Complex.star_def, g,
      ← besselWeight_sq, map_mul, Complex.conj_ofReal]; push_cast; ring
  have him : (∑' n : ℤ, g n).im = 0 :=
    tsum_im_eq_zero_of_neg_eq_star hg_sum fun n ↦ by simp [g, u.coeff_neg n, v.coeff_neg n]
  have hre : (∑' n : ℤ, g n).re = ⟪u, v⟫_ℝ := by
    rw [← Complex.reCLM_apply, ← (hg_sum.hasSum.mapL Complex.reCLM).tsum_eq, inner_eq_tsum]
    exact tsum_congr fun n ↦ by simp [g, mul_assoc]
  exact Complex.ext hre (by simp [him])

private lemma norm_le_of_forall_weight_le {T₁ s₁ T₂ s₂ : ℝ} {u : CircleBesselSobolev T₁ s₁}
    {v : CircleBesselSobolev T₂ s₂} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℤ, besselWeight T₂ s₂ n * ‖v.coeff n‖ ≤
      C * (besselWeight T₁ s₁ n * ‖u.coeff n‖)) : ‖v‖ ≤ C * ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow]; refine hasSum_le (fun n ↦ ?_) (hasSum_norm_sq v) ((hasSum_norm_sq u).mul_left _)
  have hp := pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg T₂ s₂ n) (norm_nonneg _)) (h n) 2
  simpa only [mul_pow, besselWeight_sq] using hp
/-- Individual coefficient bound `‖u.coeff n‖ ≤ besselWeight T (-s) n * ‖u‖`. -/
theorem norm_coeff_le (u : CircleBesselSobolev T s) (n : ℤ) :
    ‖u.coeff n‖ ≤ besselWeight T (-s) n * ‖u‖ := by
  have h := lp.norm_apply_le_norm (by norm_num) (toWeightedℓ2 u) n
  rw [toWeightedℓ2_apply, norm_smul, norm_besselWeight] at h
  rwa [besselWeight_neg_order, le_inv_mul_iff₀ (besselWeight_pos T s n)]

end HilbertStructure

/-! ### 3. Bridge to `TauCeti.CircleSobolev`, Fourier Modes, and Spectral Truncations -/

section CircleBridge

private lemma circleWeight_sq_le_inv_bessel {T s C : ℝ} [hT : Fact (0 < T)]
    (hC : (circleWeightLowerConst T s)⁻¹ ≤ C) (c : ℤ → ℂ) (n : ℤ) :
    (TauCeti.CircleSobolev.weight s n * ‖c n‖) ^ 2 ≤
      C ^ 2 * ((1 + besselFreq T n ^ 2) ^ s * ‖c n‖ ^ 2) := by
  have hbw : TauCeti.CircleSobolev.weight s n ≤ C * besselWeight T s n :=
    (show TauCeti.CircleSobolev.weight s n ≤ (circleWeightLowerConst T s)⁻¹ * besselWeight T s n by
      rw [inv_mul_eq_div, le_div_iff₀' (circleWeightLowerConst_pos hT.out s)]
      exact circleWeightLowerConst_mul_weight_le hT.out s n).trans
      (mul_le_mul_of_nonneg_right hC (besselWeight_nonneg T s n))
  have h1 : TauCeti.CircleSobolev.weight s n * ‖c n‖ ≤ C * (besselWeight T s n * ‖c n‖) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hbw (norm_nonneg _)
  have hp := pow_le_pow_left₀
    (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg s n) (norm_nonneg _)) h1 2
  simpa only [mul_pow, besselWeight_sq] using hp
private def toCircleSobolevAux (T s : ℝ) [Fact (0 < T)] (u : CircleBesselSobolev T s) :
    TauCeti.CircleSobolev s ℂ :=
  ⟨u.coeff, (TauCeti.CircleSobolev.memℓp_weight_smul_iff u.coeff).2 <|
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (circleWeight_sq_le_inv_bessel le_rfl u.coeff)
      (u.summable_bessel.mul_left _)⟩
private lemma norm_toCircleSobolevAux_le (T s : ℝ) [hT : Fact (0 < T)]
    (u : CircleBesselSobolev T s) :
    ‖toCircleSobolevAux T s u‖ ≤ (circleWeightLowerConst T s)⁻¹ * ‖u‖ := by
  let C := (circleWeightLowerConst T s)⁻¹
  have hC : 0 ≤ C := inv_nonneg.2 (circleWeightLowerConst_pos hT.out s).le
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow]; exact hasSum_le (circleWeight_sq_le_inv_bessel (C := C) le_rfl u.coeff)
    (TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff (toCircleSobolevAux T s u))
    ((hasSum_norm_sq u).mul_left (C ^ 2))
/-- Continuous real-linear embedding into `TauCeti.CircleSobolev s ℂ` for `0 < T`. -/
def toCircleSobolevCLM (T s : ℝ) [Fact (0 < T)] :
    CircleBesselSobolev T s →L[ℝ] TauCeti.CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun := toCircleSobolevAux T s, map_add' := fun _ _ ↦ by ext n; rfl,
      map_smul' := fun _ _ ↦ by
        ext n; simp [toCircleSobolevAux, TauCeti.CircleSobolev.coeff_real_smul] }
    (circleWeightLowerConst T s)⁻¹ (norm_toCircleSobolevAux_le T s)
@[simp] theorem coeff_toCircleSobolevCLM (T s : ℝ) [Fact (0 < T)]
    (u : CircleBesselSobolev T s) (n : ℤ) :
    (toCircleSobolevCLM T s u).coeff n = u.coeff n := by rfl
/-- `toCircleSobolevCLM T s` is injective. -/
theorem toCircleSobolevCLM_injective (T s : ℝ) [Fact (0 < T)] :
    Function.Injective (toCircleSobolevCLM T s) := fun _ _ huv ↦ by
  ext n; simpa using congrArg (fun a : TauCeti.CircleSobolev s ℂ ↦ a.coeff n) huv
/-- Norm bound `‖toCircleSobolevCLM T s u‖ ≤ (circleWeightLowerConst T s)⁻¹ * ‖u‖`. -/
theorem norm_toCircleSobolevCLM_le (T s : ℝ) [Fact (0 < T)] (u : CircleBesselSobolev T s) :
    ‖toCircleSobolevCLM T s u‖ ≤ (circleWeightLowerConst T s)⁻¹ * ‖u‖ :=
  norm_toCircleSobolevAux_le T s u
private lemma bessel_mul_norm_le_upper_circleWeight {T s C : ℝ} [hT : Fact (0 < T)]
    (hC : circleWeightUpperConst T s ≤ C) (c : ℤ → ℂ) (n : ℤ) :
    (1 + besselFreq T n ^ 2) ^ s * ‖c n‖ ^ 2 ≤
      C ^ 2 * (TauCeti.CircleSobolev.weight s n * ‖c n‖) ^ 2 := by
  have h1 : besselWeight T s n * ‖c n‖ ≤ C * (TauCeti.CircleSobolev.weight s n * ‖c n‖) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
      ((besselWeight_le_circleWeightUpperConst_mul_weight hT.out s n).trans
        (mul_le_mul_of_nonneg_right hC (TauCeti.CircleSobolev.weight_nonneg s n))) (norm_nonneg _)
  have hp := pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg T s n) (norm_nonneg _)) h1 2
  simpa only [mul_pow, besselWeight_sq] using hp
/-- Build `CircleBesselSobolev T s` from any Hermitian `a : TauCeti.CircleSobolev s ℂ`. -/
def ofHermitianCircleSobolev (T s : ℝ) [Fact (0 < T)] (a : TauCeti.CircleSobolev s ℂ)
    (ha : ∀ n : ℤ, a.coeff (-n) = star (a.coeff n)) : CircleBesselSobolev T s :=
  ⟨a.coeff, ha, Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (bessel_mul_norm_le_upper_circleWeight le_rfl a.coeff)
    ((TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).summable.mul_left _)⟩
@[simp] theorem coeff_ofHermitianCircleSobolev (T s : ℝ) [Fact (0 < T)]
    (a : TauCeti.CircleSobolev s ℂ) (ha : ∀ n : ℤ, a.coeff (-n) = star (a.coeff n)) (n : ℤ) :
    (ofHermitianCircleSobolev T s a ha).coeff n = a.coeff n := by rfl
@[simp] theorem toCircleSobolevCLM_ofHermitianCircleSobolev (T s : ℝ) [Fact (0 < T)]
    (a : TauCeti.CircleSobolev s ℂ) (ha : ∀ n : ℤ, a.coeff (-n) = star (a.coeff n)) :
    toCircleSobolevCLM T s (ofHermitianCircleSobolev T s a ha) = a := by ext n; simp
@[simp] theorem ofHermitianCircleSobolev_toCircleSobolevCLM (T s : ℝ) [Fact (0 < T)]
    (u : CircleBesselSobolev T s)
    (hu : ∀ n : ℤ, (toCircleSobolevCLM T s u).coeff (-n) =
      star ((toCircleSobolevCLM T s u).coeff n)) :
    ofHermitianCircleSobolev T s (toCircleSobolevCLM T s u) hu = u := by ext n; simp
/-- Norm bound `‖ofHermitianCircleSobolev T s a ha‖ ≤ circleWeightUpperConst T s * ‖a‖`. -/
theorem norm_ofHermitianCircleSobolev_le (T s : ℝ) [hT : Fact (0 < T)]
    (a : TauCeti.CircleSobolev s ℂ) (ha : ∀ n : ℤ, a.coeff (-n) = star (a.coeff n)) :
    ‖ofHermitianCircleSobolev T s a ha‖ ≤ circleWeightUpperConst T s * ‖a‖ := by
  let C := circleWeightUpperConst T s
  have hc : 0 ≤ C := (circleWeightUpperConst_pos hT.out s).le
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow]; exact hasSum_le (bessel_mul_norm_le_upper_circleWeight (C := C) le_rfl a.coeff)
    (hasSum_norm_sq (ofHermitianCircleSobolev T s a ha))
    ((TauCeti.CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).mul_left (C ^ 2))
/-- Constant mode `c` at frequency `n = 0` in `CircleBesselSobolev T s`. -/
def constEl (T s c : ℝ) : CircleBesselSobolev T s :=
  ⟨fun n ↦ if n = 0 then (c : ℂ) else 0,
    fun n ↦ by simp only [neg_eq_zero]; split_ifs <;> simp,
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp [Finset.mem_singleton.not.1 hn]⟩
@[simp] theorem coeff_constEl (T s c : ℝ) (n : ℤ) :
    (constEl T s c).coeff n = if n = 0 then (c : ℂ) else 0 := by rfl
@[simp] theorem norm_constEl (T s c : ℝ) : ‖constEl T s c‖ = |c| := by
  have hsq : ‖constEl T s c‖ ^ 2 = |c| ^ 2 := by
    rw [norm_sq_eq_tsum, tsum_eq_single 0 (fun n hn ↦ by simp [hn])]; simp
  exact (pow_left_inj₀ (norm_nonneg _) (abs_nonneg c) two_ne_zero).1 hsq
/-- Cosine Fourier mode corresponding to `x ↦ cos (2π k x / T)` in `CircleBesselSobolev T s`. -/
def cosMode (T s : ℝ) (k : ℕ) : CircleBesselSobolev T s where
  coeff n := (if n = (k : ℤ) then (2⁻¹ : ℂ) else 0) + (if n = -(k : ℤ) then (2⁻¹ : ℂ) else 0)
  coeff_neg n := by
    have h1 : (-n = (k : ℤ)) ↔ (n = -(k : ℤ)) := by omega
    have h2 : (-n = -(k : ℤ)) ↔ (n = (k : ℤ)) := by omega
    simp only [h1, h2, star_add, apply_ite (starRingEnd ℂ), Complex.star_def, map_inv₀,
      map_ofNat, map_zero, add_comm]
  summable_bessel := summable_of_ne_finset_zero (s := {(k : ℤ), -(k : ℤ)}) fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [hn.1, hn.2]
@[simp] theorem coeff_cosMode (T s : ℝ) (k : ℕ) (n : ℤ) :
    (cosMode T s k).coeff n =
      (if n = (k : ℤ) then (2⁻¹ : ℂ) else 0) + (if n = -(k : ℤ) then (2⁻¹ : ℂ) else 0) := by rfl
/-- Sine Fourier mode corresponding to `x ↦ sin (2π k x / T)` in `CircleBesselSobolev T s`. -/
def sinMode (T s : ℝ) (k : ℕ) : CircleBesselSobolev T s where
  coeff n := (if n = (k : ℤ) then -Complex.I / 2 else 0) +
    (if n = -(k : ℤ) then Complex.I / 2 else 0)
  coeff_neg n := by
    have h1 : (-n = (k : ℤ)) ↔ (n = -(k : ℤ)) := by omega
    have h2 : (-n = -(k : ℤ)) ↔ (n = (k : ℤ)) := by omega
    simp only [h1, h2, star_add, apply_ite (starRingEnd ℂ), Complex.star_def, map_div₀, map_neg,
      Complex.conj_I, map_ofNat, map_zero, neg_neg, add_comm]
  summable_bessel := summable_of_ne_finset_zero (s := {(k : ℤ), -(k : ℤ)}) fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [hn.1, hn.2]
@[simp] theorem coeff_sinMode (T s : ℝ) (k : ℕ) (n : ℤ) :
    (sinMode T s k).coeff n = (if n = (k : ℤ) then -Complex.I / 2 else 0) +
      (if n = -(k : ℤ) then Complex.I / 2 else 0) := by rfl
private lemma besselWeight_le_max_of_natAbs_le (T d : ℝ) {N : ℕ} {n : ℤ} (hn : n.natAbs ≤ N) :
    besselWeight T d n ≤ max 1 (besselWeight T d N) := by
  rcases le_or_gt 0 d with hd | hd
  · refine (Real.rpow_le_rpow (one_add_besselFreq_sq_pos T n).le ?_
      (div_nonneg hd zero_le_two)).trans (le_max_right _ _)
    have hn1 : -(N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show -(N : ℤ) ≤ n by omega)
    have hn2 : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show n ≤ (N : ℤ) by omega)
    have hmul : (2 * π / T) ^ 2 * (n : ℝ) ^ 2 ≤ (2 * π / T) ^ 2 * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    simpa only [besselFreq_def, mul_div_right_comm, mul_pow, div_pow, add_le_add_iff_left,
      Int.cast_natCast] using add_le_add_right hmul 1
  · exact (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (sq_nonneg _))
      (by linarith)).trans (le_max_left _ _)
/-- Spectral truncation projection cutting off Fourier frequencies at `|n| ≤ N`. -/
def truncProj (T s r : ℝ) (N : ℕ) : CircleBesselSobolev T s →L[ℝ] CircleBesselSobolev T r :=
  LinearMap.mkContinuous
    { toFun u := ⟨fun n ↦ if n.natAbs ≤ N then u.coeff n else 0,
        fun n ↦ by rw [Int.natAbs_neg]; split_ifs with h; exacts [u.coeff_neg n, by simp],
        summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N) fun n hn ↦ by
          simp [show ¬ n.natAbs ≤ N by rw [Finset.mem_Icc] at hn; omega]⟩
      map_add' := fun u v ↦ by ext n; simp only [coeff_add]; split_ifs <;> simp
      map_smul' := fun c u ↦ by
        ext n; simp only [coeff_smul, RingHom.id_apply]; split_ifs <;> simp }
    (max 1 (besselWeight T (r - s) N)) fun u ↦
      norm_le_of_forall_weight_le (le_max_of_le_left zero_le_one) fun n ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]; split_ifs with hn
        · rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc besselWeight T r n = besselWeight T (r - s + s) n := by ring_nf
            _ = besselWeight T (r - s) n * besselWeight T s n := besselWeight_add T (r - s) s n
            _ ≤ max 1 (besselWeight T (r - s) N) * besselWeight T s n :=
                mul_le_mul_of_nonneg_right (besselWeight_le_max_of_natAbs_le T (r - s) hn)
                  (besselWeight_nonneg T s n)
        · simp only [norm_zero, mul_zero]
          exact mul_nonneg (le_max_of_le_left zero_le_one)
            (mul_nonneg (besselWeight_nonneg T s n) (norm_nonneg _))
@[simp] theorem coeff_truncProj (T s r : ℝ) (N : ℕ) (u : CircleBesselSobolev T s) (n : ℤ) :
    (truncProj T s r N u).coeff n = if n.natAbs ≤ N then u.coeff n else 0 := by rfl
/-- For `r ≤ s`, the operator norm of `truncProj T s r N` is at most `1`. -/
theorem norm_truncProj_le {T s r : ℝ} (hrs : r ≤ s) (N : ℕ) : ‖truncProj T s r N‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
    norm_le_of_forall_weight_le (v := truncProj T s r N u) zero_le_one fun n ↦ by
      rw [one_mul, coeff_truncProj]; split_ifs with hn
      · exact mul_le_mul_of_nonneg_right (besselWeight_le_besselWeight T hrs n) (norm_nonneg _)
      · simp only [norm_zero, mul_zero]
        exact mul_nonneg (besselWeight_nonneg T s n) (norm_nonneg _)
@[simp] theorem truncProj_truncProj (T s r q : ℝ) (N : ℕ) (u : CircleBesselSobolev T s) :
    truncProj T r q N (truncProj T s r N u) = truncProj T s q N u := by
  ext n; simp only [coeff_truncProj]; split_ifs <;> rfl
/-- Strong convergence of spectral truncations: `truncProj T s s N u → u` as `N → ∞`. -/
theorem tendsto_truncProj (T s : ℝ) (u : CircleBesselSobolev T s) :
    Tendsto (fun N : ℕ ↦ truncProj T s s N u) atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hw (n : ℤ) : 0 ≤ (1 + besselFreq T n ^ 2) ^ s :=
    Real.rpow_nonneg (one_add_besselFreq_sq_pos T n).le s
  have hsq : Tendsto (fun N : ℕ ↦ ‖truncProj T s s N u - u‖ ^ 2) atTop (𝓝 0) := by
    have hpt (n : ℤ) : Tendsto (fun N : ℕ ↦
        (1 + besselFreq T n ^ 2) ^ s * ‖(truncProj T s s N u - u).coeff n‖ ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' <| by
        filter_upwards [Filter.eventually_ge_atTop n.natAbs] with N hN; simp [hN]
    have hdom := tendsto_tsum_of_dominated_convergence u.summable_bessel hpt
      (Filter.Eventually.of_forall fun N n ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hw n) (sq_nonneg _))]
        simp only [coeff_sub, coeff_truncProj]; split_ifs
        · simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
          exact mul_nonneg (hw n) (sq_nonneg _)
        · simp)
    simpa only [tsum_zero] using
      (hdom.congr fun N ↦ (norm_sq_eq_tsum (truncProj T s s N u - u)).symm)
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq
end CircleBridge

/-! ### 4. Scale Inclusions -/
section Inclusion
/-- Contractive continuous inclusion `CircleBesselSobolev T s →L[ℝ] CircleBesselSobolev T r`. -/
def inclusion {T r s : ℝ} (hrs : r ≤ s) : CircleBesselSobolev T s →L[ℝ] CircleBesselSobolev T r :=
  LinearMap.mkContinuous
    { toFun u := ⟨u.coeff, u.coeff_neg, Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ by
          rw [← besselWeight_sq, ← besselWeight_sq]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (besselWeight_nonneg T r n) (besselWeight_le_besselWeight T hrs n) 2)
            (sq_nonneg _)) u.summable_bessel⟩
      map_add' := fun _ _ ↦ by ext n; rfl
      map_smul' := fun _ _ ↦ by ext n; rfl }
    1 fun u ↦ norm_le_of_forall_weight_le zero_le_one fun n ↦ by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (besselWeight_le_besselWeight T hrs n) (norm_nonneg _)
@[simp] theorem coeff_inclusion {T r s : ℝ} (hrs : r ≤ s) (u : CircleBesselSobolev T s) (n : ℤ) :
    (inclusion hrs u).coeff n = u.coeff n := by rfl
/-- `inclusion hrs` is injective. -/
theorem inclusion_injective {T r s : ℝ} (hrs : r ≤ s) :
    Function.Injective (inclusion (T := T) hrs) := fun _ _ huv ↦ by
  ext n; simpa using congrArg (fun w : CircleBesselSobolev T r ↦ w.coeff n) huv
/-- Exact norm bound `‖inclusion hrs u‖ ≤ ‖u‖` with constant `1`. -/
theorem norm_inclusion_le {T r s : ℝ} (hrs : r ≤ s) (u : CircleBesselSobolev T s) :
    ‖inclusion hrs u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using norm_le_of_forall_weight_le (v := inclusion hrs u) (C := 1)
    zero_le_one fun n ↦ by
      rw [one_mul, coeff_inclusion]
      exact mul_le_mul_of_nonneg_right (besselWeight_le_besselWeight T hrs n) (norm_nonneg _)
@[simp] theorem inclusion_refl {T s : ℝ} (u : CircleBesselSobolev T s) : inclusion le_rfl u = u :=
  by ext n; simp
@[simp] theorem inclusion_inclusion {T q r s : ℝ} (hqr : q ≤ r) (hrs : r ≤ s)
    (u : CircleBesselSobolev T s) :
    inclusion hqr (inclusion hrs u) = inclusion (hqr.trans hrs) u := by ext n; simp
@[simp] theorem inclusion_comp_inclusion {T q r s : ℝ} (hqr : q ≤ r) (hrs : r ≤ s) :
    (inclusion (T := T) hqr).comp (inclusion hrs) = inclusion (hqr.trans hrs) := by ext u n; simp
/-- The image of `inclusion hrs` is dense in `CircleBesselSobolev T r` for every `r ≤ s`. -/
theorem dense_range_inclusion {T r s : ℝ} (hrs : r ≤ s) :
    Dense (Set.range (inclusion (T := T) hrs)) := fun u ↦
  mem_closure_of_tendsto (tendsto_truncProj T r u)
    (Filter.Eventually.of_forall fun N ↦ ⟨truncProj T r s N u, by ext n; simp⟩)
end Inclusion

/-! ### 5. Real `L²(AddCircle T)` Parseval Isometry -/

section RealLp
variable (T : ℝ) [Fact (0 < T)]
private abbrev ofRealLp :
    Lp ℝ 2 (AddCircle.haarAddCircle (T := T)) →L[ℝ] Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) :=
  Complex.ofRealCLM.compLpL 2 (AddCircle.haarAddCircle (T := T))
private abbrev reLp :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) →L[ℝ] Lp ℝ 2 (AddCircle.haarAddCircle (T := T)) :=
  Complex.reCLM.compLpL 2 (AddCircle.haarAddCircle (T := T))
private lemma reLp_ofRealLp (f : Lp ℝ 2 (AddCircle.haarAddCircle (T := T))) :
    reLp T (ofRealLp T f) = f := by
  apply Lp.ext
  filter_upwards [Complex.reCLM.coeFn_compLpL (ofRealLp T f),
    Complex.ofRealCLM.coeFn_compLpL f] with x hx1 hx2
  rw [hx1, hx2]; simp
private lemma norm_ofRealLp (f : Lp ℝ 2 (AddCircle.haarAddCircle (T := T))) :
    ‖ofRealLp T f‖ = ‖f‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL f] with x hx
  rw [hx, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; simp
private lemma fourierCoeff_ofRealLp_neg (f : Lp ℝ 2 (AddCircle.haarAddCircle (T := T))) (n : ℤ) :
    AddCircle.fourierCoeff (ofRealLp T f) (-n) =
      star (AddCircle.fourierCoeff (ofRealLp T f) n) := by
  have hst : star (ofRealLp T f) = ofRealLp T f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_star (ofRealLp T f), Complex.ofRealCLM.coeFn_compLpL f] with x hs hx
    rw [hs, Pi.star_apply, hx]; simp
  have h := Lp.fourierCoeff_star (ofRealLp T f) (-n)
  rwa [hst, neg_neg] at h
private lemma ofRealLp_reLp_toLp (u : CircleBesselSobolev T 0) :
    ofRealLp T (reLp T (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleSobolevCLM T 0 u))) =
      TauCeti.CircleSobolev.toLpₗᵢ T (toCircleSobolevCLM T 0 u) := by
  set F := TauCeti.CircleSobolev.toLpₗᵢ T (toCircleSobolevCLM T 0 u)
  have hstar : star F = F := AddCircle.fourierBasis.repr.injective <| lp.ext <| funext fun n ↦ by
    rw [AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr, Lp.fourierCoeff_star,
      TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ, TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ,
      coeff_toCircleSobolevCLM, coeff_toCircleSobolevCLM, u.coeff_neg n, star_star]
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (reLp T F), Complex.reCLM.coeFn_compLpL F,
    Lp.coeFn_star F] with x hx1 hx2 hxs
  have him : (F x).im = 0 := by
    have := congrArg Complex.im (hxs.symm.trans (by rw [hstar]))
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_im] at this; linarith
  rw [hx1, hx2]; exact Complex.ext rfl (by simpa using him.symm)
private lemma coe_smul_lp (c : ℝ) (F : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) :
    (c : ℂ) • F = c • F := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (c : ℂ) F, Lp.coeFn_smul c F] with x hx1 hx2
  rw [hx1, hx2]; exact Complex.coe_smul c (F x)

/-- **Real Parseval Isometry (`H⁰ ≃ L²(AddCircle T; ℝ)`).** Linear isometric equivalence between
`CircleBesselSobolev T 0` and `Lp ℝ 2 (AddCircle.haarAddCircle)`. -/
def toRealLpₗᵢ : CircleBesselSobolev T 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (AddCircle.haarAddCircle (T := T)) where
  toFun u := reLp T (TauCeti.CircleSobolev.toLpₗᵢ T (toCircleSobolevCLM T 0 u))
  map_add' _ _ := by simp only [map_add]
  map_smul' c u := by
    rw [(toCircleSobolevCLM T 0).map_smul, ← Complex.coe_smul,
      (TauCeti.CircleSobolev.toLpₗᵢ T).map_smul, coe_smul_lp T, (reLp T).map_smul]; rfl
  invFun f := ofHermitianCircleSobolev T 0 ((TauCeti.CircleSobolev.toLpₗᵢ T).symm (ofRealLp T f))
    fun n ↦ by
      simp only [TauCeti.CircleSobolev.coeff_toLpₗᵢ_symm]
      exact fourierCoeff_ofRealLp_neg T f n
  left_inv u := by
    ext n
    dsimp only
    rw [coeff_ofHermitianCircleSobolev, ofRealLp_reLp_toLp T u,
      LinearIsometryEquiv.symm_apply_apply, coeff_toCircleSobolevCLM]
  right_inv f := by
    dsimp only
    rw [toCircleSobolevCLM_ofHermitianCircleSobolev, LinearIsometryEquiv.apply_symm_apply,
      reLp_ofRealLp T f]
  norm_map' u := by
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← norm_ofRealLp T, ofRealLp_reLp_toLp T u, LinearIsometryEquiv.norm_map]
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [TauCeti.CircleSobolev.norm_sq_eq_tsum, norm_sq_eq_tsum]; exact tsum_congr fun _ ↦ by simp
/-- Complexifying `toRealLpₗᵢ T u` recovers `TauCeti.CircleSobolev.toLpₗᵢ T` almost everywhere. -/
theorem ofReal_toRealLp_ae (u : CircleBesselSobolev T 0) :
    (fun x : AddCircle T ↦ ((toRealLpₗᵢ T u x : ℝ) : ℂ)) =ᵐ[AddCircle.haarAddCircle]
      TauCeti.CircleSobolev.toLpₗᵢ T (toCircleSobolevCLM T 0 u) := by
  have heq := ofRealLp_reLp_toLp T u
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (toRealLpₗᵢ T u)] with x hx
  exact hx.symm.trans (congrArg (fun g : Lp ℂ 2 _ ↦ g x) heq)
@[simp] theorem fourierCoeff_toRealLpₗᵢ (u : CircleBesselSobolev T 0) (n : ℤ) :
    AddCircle.fourierCoeff (fun x : AddCircle T ↦ ((toRealLpₗᵢ T u x : ℝ) : ℂ)) n = u.coeff n := by
  rw [AddCircle.fourierCoeff_congr_ae (ofReal_toRealLp_ae T u),
    TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ, coeff_toCircleSobolevCLM]
@[simp] theorem coeff_toRealLpₗᵢ_symm (f : Lp ℝ 2 (AddCircle.haarAddCircle (T := T))) (n : ℤ) :
    ((toRealLpₗᵢ T).symm f).coeff n =
      AddCircle.fourierCoeff (fun x : AddCircle T ↦ (f x : ℂ)) n := by
  rw [← fourierCoeff_toRealLpₗᵢ T ((toRealLpₗᵢ T).symm f) n, LinearIsometryEquiv.apply_symm_apply]
/-- Compatibility of the real `H⁰` inner product with the normalized Haar integral. -/
theorem inner_eq_integral_toRealLp (u v : CircleBesselSobolev T 0) :
    ⟪u, v⟫_ℝ = ∫ x : AddCircle T,
      toRealLpₗᵢ T u x * toRealLpₗᵢ T v x ∂AddCircle.haarAddCircle := by
  rw [← (toRealLpₗᵢ T).inner_map_map u v, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])
/-- Period-interval integral representation of the real `H⁰` inner product on `(0, T)`. -/
theorem inner_eq_intervalIntegral_toRealLp (u v : CircleBesselSobolev T 0) :
    ⟪u, v⟫_ℝ = T⁻¹ * ∫ x in (0 : ℝ)..T,
      toRealLpₗᵢ T u (x : AddCircle T) * toRealLpₗᵢ T v (x : AddCircle T) := by
  rw [inner_eq_integral_toRealLp T u v]
  set h : AddCircle T → ℝ := fun x ↦ toRealLpₗᵢ T u x * toRealLpₗᵢ T v x
  have h1 : AddCircle.fourierCoeff (fun x : AddCircle T ↦ (h x : ℂ)) 0 =
      ((∫ x : AddCircle T, h x ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
    simp only [AddCircle.fourierCoeff, neg_zero, AddCircle.fourier_zero, one_smul]
    exact integral_ofReal (𝕜 := ℂ)
  have h2 := AddCircle.fourierCoeff_eq_intervalIntegral (fun x : AddCircle T ↦ (h x : ℂ)) 0 0
  simp only [neg_zero, AddCircle.fourier_zero, one_smul, zero_add, one_div, Complex.real_smul,
    intervalIntegral.integral_ofReal] at h2
  exact Complex.ofReal_injective (by simpa using h1.symm.trans h2)
end RealLp
/-- At period `T = 1`, the real `H⁰` inner product equals the interval integral on `[0, 1]`. -/
theorem inner_one_eq_intervalIntegral_toRealLp (u v : CircleBesselSobolev 1 0) :
    ⟪u, v⟫_ℝ = ∫ x in (0 : ℝ)..1,
      toRealLpₗᵢ 1 u (x : AddCircle (1 : ℝ)) * toRealLpₗᵢ 1 v (x : AddCircle (1 : ℝ)) := by
  rw [inner_eq_intervalIntegral_toRealLp 1 u v, inv_one, one_mul]

/-! ### 6. Contractive Differentiation Operators -/
section Derivative
private lemma iterDeriv_hermitian (T : ℝ) (k : ℕ) {c : ℤ → ℂ}
    (hc : ∀ n : ℤ, c (-n) = star (c n)) (n : ℤ) :
    (2 * π * Complex.I * (-n : ℤ) / T : ℂ) ^ k * c (-n) =
      star ((2 * π * Complex.I * n / T : ℂ) ^ k * c n) := by
  have hm : (2 * π * Complex.I * (-n : ℤ) / T : ℂ) = star (2 * π * Complex.I * n / T : ℂ) := by
    simp only [Int.cast_neg, Complex.star_def, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, map_intCast]; ring
  rw [hm, hc n, star_mul', star_pow]
variable (T : ℝ) [hT : Fact (0 < T)]
private lemma iterDeriv_weight_bound (k : ℕ) {s t : ℝ} (h : s + (k : ℝ) ≤ t)
    (c : ℤ → ℂ) (n : ℤ) :
    besselWeight T s n * ‖(2 * π * Complex.I * n / T : ℂ) ^ k * c n‖ ≤
      1 * (besselWeight T t n * ‖c n‖) := by
  rw [one_mul, norm_mul, norm_pow, norm_derivMultiplier_eq_abs_besselFreq hT.out]
  calc besselWeight T s n * (|besselFreq T n| ^ k * ‖c n‖)
      = (|besselFreq T n| ^ k * besselWeight T s n) * ‖c n‖ := by ring
    _ ≤ besselWeight T (s + k) n * ‖c n‖ :=
        mul_le_mul_of_nonneg_right (pow_abs_besselFreq_mul_besselWeight_le T s k n) (norm_nonneg _)
    _ ≤ besselWeight T t n * ‖c n‖ :=
        mul_le_mul_of_nonneg_right (besselWeight_le_besselWeight T h n) (norm_nonneg _)
/-- `k`-th order periodic differentiation operator `H^t →L[ℝ] H^s` for `s + k ≤ t`. -/
def iterDerivCLM (k : ℕ) {s t : ℝ} (h : s + (k : ℝ) ≤ t) :
    CircleBesselSobolev T t →L[ℝ] CircleBesselSobolev T s :=
  LinearMap.mkContinuous
    { toFun u := ⟨fun n ↦ (2 * π * Complex.I * n / T : ℂ) ^ k * u.coeff n,
        iterDeriv_hermitian T k u.coeff_neg,
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
          have hp := pow_le_pow_left₀ (mul_nonneg (besselWeight_nonneg T s n) (norm_nonneg _))
            (iterDeriv_weight_bound T k h u.coeff n) 2
          simpa only [one_mul, mul_pow, besselWeight_sq] using hp) u.summable_bessel⟩
      map_add' := fun u v ↦ by ext n; exact mul_add _ (u.coeff n) (v.coeff n)
      map_smul' := fun c u ↦ by
        ext n; simp only [coeff_smul, RingHom.id_apply, Complex.real_smul]; ring }
    1 fun u ↦ norm_le_of_forall_weight_le zero_le_one (iterDeriv_weight_bound T k h u.coeff)
@[simp] theorem coeff_iterDerivCLM (k : ℕ) {s t : ℝ} (h : s + (k : ℝ) ≤ t)
    (u : CircleBesselSobolev T t) (n : ℤ) :
    (iterDerivCLM T k h u).coeff n = (2 * π * Complex.I * n / T : ℂ) ^ k * u.coeff n := by rfl
/-- Contractive bound `‖iterDerivCLM T k h u‖ ≤ ‖u‖` for all `k : ℕ` and `s + k ≤ t`. -/
theorem norm_iterDerivCLM_le (k : ℕ) {s t : ℝ} (h : s + (k : ℝ) ≤ t)
    (u : CircleBesselSobolev T t) : ‖iterDerivCLM T k h u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using norm_le_of_forall_weight_le (v := iterDerivCLM T k h u) (C := 1)
    zero_le_one (iterDeriv_weight_bound T k h u.coeff)
/-- First-order periodic differentiation `CircleBesselSobolev T t →L[ℝ] CircleBesselSobolev T s`. -/
def derivCLM {s t : ℝ} (h : s + 1 ≤ t) : CircleBesselSobolev T t →L[ℝ] CircleBesselSobolev T s :=
  iterDerivCLM T 1 (by simpa using h)
@[simp] theorem coeff_derivCLM {s t : ℝ} (h : s + 1 ≤ t) (u : CircleBesselSobolev T t) (n : ℤ) :
    (derivCLM T h u).coeff n = (2 * π * Complex.I * n / T : ℂ) * u.coeff n := by simp [derivCLM]
/-- Contractive bound `‖derivCLM T h u‖ ≤ ‖u‖` with exact constant `1`. -/
theorem norm_derivCLM_le {s t : ℝ} (h : s + 1 ≤ t) (u : CircleBesselSobolev T t) :
    ‖derivCLM T h u‖ ≤ ‖u‖ := norm_iterDerivCLM_le T 1 (by simpa using h) u
/-- Exact Bessel graph-norm identity `‖u‖_{H^{s+1}}² = ‖u‖_{H^s}² + ‖u'‖_{H^s}²`. -/
theorem norm_sq_eq_add_norm_sq_derivCLM (s : ℝ) (u : CircleBesselSobolev T (s + 1)) :
    ‖u‖ ^ 2 = ‖inclusion (by linarith : s ≤ s + 1) u‖ ^ 2 +
      ‖derivCLM T (le_rfl : s + 1 ≤ s + 1) u‖ ^ 2 := by
  refine (hasSum_norm_sq u).unique ?_
  convert (hasSum_norm_sq (inclusion (by linarith : s ≤ s + 1) u)).add
    (hasSum_norm_sq (derivCLM T (le_rfl : s + 1 ≤ s + 1) u)) using 1; ext n
  rw [coeff_inclusion, coeff_derivCLM, norm_mul, norm_derivMultiplier_eq_abs_besselFreq hT.out,
    Real.rpow_add (one_add_besselFreq_sq_pos T n), Real.rpow_one, mul_pow, sq_abs]; ring
@[simp] theorem toCircleSobolevCLM_derivCLM {s t : ℝ} (h : s + 1 ≤ t)
    (u : CircleBesselSobolev T t) : toCircleSobolevCLM T s (derivCLM T h u) =
      TauCeti.CircleSobolev.derivative T h (toCircleSobolevCLM T t u) := by ext n; simp
@[simp] theorem iterDerivCLM_zero {s t : ℝ} (h : s + (0 : ℕ) ≤ t) (u : CircleBesselSobolev T t) :
    iterDerivCLM T 0 h u = inclusion (by simpa using h) u := by ext n; simp
@[simp] theorem iterDerivCLM_one {s t : ℝ} (h : s + (1 : ℕ) ≤ t) (u : CircleBesselSobolev T t) :
    iterDerivCLM T 1 h u = derivCLM T (by simpa using h) u := by ext n; simp
/-- Successor law `D^{k+1} = D ∘ D^k` for `iterDerivCLM`. -/
theorem iterDerivCLM_succ (k : ℕ) {s t : ℝ} (h : s + ((k + 1 : ℕ) : ℝ) ≤ t)
    (u : CircleBesselSobolev T t) : iterDerivCLM T (k + 1) h u =
      derivCLM T le_rfl (iterDerivCLM T k (by push_cast at h; linarith) u) := by
  ext n; simp only [coeff_iterDerivCLM, coeff_derivCLM, pow_succ']; ring
@[simp] theorem inclusion_iterDerivCLM (k : ℕ) {r s t : ℝ} (hrs : r ≤ s) (h : s + (k : ℝ) ≤ t)
    (u : CircleBesselSobolev T t) :
    inclusion hrs (iterDerivCLM T k h u) = iterDerivCLM T k (by linarith) u := by ext n; simp
/-- Kernel characterization: `derivCLM T h u = 0` iff all nonzero Fourier modes vanish. -/
theorem derivCLM_eq_zero_iff {s t : ℝ} (h : s + 1 ≤ t) (u : CircleBesselSobolev T t) :
    derivCLM T h u = 0 ↔ ∀ n : ℤ, n ≠ 0 → u.coeff n = 0 := by
  constructor
  · intro hu n hn
    have hc := congrArg (fun v : CircleBesselSobolev T s ↦ v.coeff n) hu
    simp only [coeff_derivCLM, coeff_zero] at hc
    exact (mul_eq_zero.1 hc).resolve_left
      (by simp [hn, Real.pi_ne_zero, Complex.I_ne_zero, hT.out.ne'])
  · intro hu; ext n; rcases eq_or_ne n 0 with rfl | hn; exacts [by simp, by simp [hu n hn]]
/-- Constant-mode kernel characterization: `derivCLM T h u = 0 ↔ ∃ c, u = constEl T t c`. -/
theorem derivCLM_eq_zero_iff_exists_constEl {s t : ℝ} (h : s + 1 ≤ t)
    (u : CircleBesselSobolev T t) : derivCLM T h u = 0 ↔ ∃ c : ℝ, u = constEl T t c := by
  rw [derivCLM_eq_zero_iff]
  refine ⟨fun hu ↦ ⟨(u.coeff 0).re, ?_⟩, fun ⟨c, hc⟩ n hn ↦ by simp [hc, hn]⟩
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp only [coeff_constEl, ↓reduceIte]; exact Complex.ext (by simp) (by simp [coeff_zero_im u])
  · simp [hn, hu n hn]
end Derivative

/-! ### 7. Sobolev `C^m` Embeddings and Periodic Smooth Liftings -/
section SobolevEmbedding
private lemma periodic_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hper : Function.Periodic f T) :
    ∀ k : ℕ, Function.Periodic (iteratedDeriv k f) T
  | 0 => by simpa [iteratedDeriv_zero] using hper
  | k + 1 => fun x ↦ by
      have ih := periodic_iteratedDeriv hper k
      rw [iteratedDeriv_succ, ← deriv_comp_add_const (iteratedDeriv k f) T x]
      exact congrFun (congrArg deriv (funext ih)) x
private lemma one_add_pow_le_two_pow_mul_one_add_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (1 + x) ^ k ≤ 2 ^ k * (1 + x ^ k) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · calc (1 + x) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ ≤ 2 ^ k * (1 + x ^ k) :=
          le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (pow_nonneg hx k))
  · calc (1 + x) ^ k ≤ (x + x) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = 2 ^ k * x ^ k := by rw [← two_mul, mul_pow]
      _ ≤ 2 ^ k * (1 + x ^ k) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
private def liftPeriodic {E : Type*} [TopologicalSpace E] {T : ℝ} {f : ℝ → E}
    (hper : Function.Periodic f T) (hf : Continuous f) : C(AddCircle T, E) :=
  ⟨hper.lift, continuous_coinduced_dom.2 (by convert hf; ext x; exact hper.lift_coe x)⟩
variable (T : ℝ) [hT : Fact (0 < T)]
private lemma im_toContinuousMap_eq_zero {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleBesselSobolev T s) (x : AddCircle T) :
    (TauCeti.CircleSobolev.toContinuousMap T hs (toCircleSobolevCLM T s u) x).im = 0 := by
  rw [TauCeti.CircleSobolev.toContinuousMap_apply]
  refine tsum_im_eq_zero_of_neg_eq_star
    ((TauCeti.CircleSobolev.summable_norm_coeff hs (toCircleSobolevCLM T s u)).of_norm_bounded
      fun n ↦ by simp)
    fun n ↦ by
      simp only [smul_eq_mul, AddCircle.fourier_neg, coeff_toCircleSobolevCLM, u.coeff_neg n,
        star_mul',
        Complex.star_def, mul_comm]
/-- Continuous representative `CircleBesselSobolev T s →L[ℝ] C(AddCircle T, ℝ)` for `s > 1 / 2`. -/
def toContinuousMap {s : ℝ} (hs : 1 / 2 < s) : CircleBesselSobolev T s →L[ℝ] C(AddCircle T, ℝ) :=
  (ContinuousLinearMap.compLeftContinuous ℝ (AddCircle T) Complex.reCLM).comp
    ((TauCeti.CircleSobolev.toContinuousMap T hs).restrictScalars ℝ |>.comp
      (toCircleSobolevCLM T s))
/-- Complexifying `toContinuousMap T hs u x` gives `TauCeti.CircleSobolev.toContinuousMap`. -/
@[simp] theorem ofReal_toContinuousMap_apply {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleBesselSobolev T s) (x : AddCircle T) :
    ((toContinuousMap T hs u x : ℝ) : ℂ) =
      TauCeti.CircleSobolev.toContinuousMap T hs (toCircleSobolevCLM T s u) x :=
  Complex.ext rfl (by simp [im_toContinuousMap_eq_zero T hs u x])
/-- Fourier coefficients of `toContinuousMap T hs u` recover `u.coeff`. -/
theorem fourierCoeff_toContinuousMap {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleBesselSobolev T s) (n : ℤ) :
    AddCircle.fourierCoeff (fun x : AddCircle T ↦ ((toContinuousMap T hs u x : ℝ) : ℂ)) n =
      u.coeff n := by
  simp
/-- `toContinuousMap T hs` is injective for `s > 1 / 2`. -/
theorem toContinuousMap_injective {s : ℝ} (hs : 1 / 2 < s) :
    Function.Injective (toContinuousMap T hs) := fun _ _ huv ↦
  toCircleSobolevCLM_injective T s <| TauCeti.CircleSobolev.toContinuousMap_injective T hs <| by
    ext x; rw [← ofReal_toContinuousMap_apply, ← ofReal_toContinuousMap_apply, huv]
@[simp] theorem toContinuousMap_inclusion {r s : ℝ} (hr : 1 / 2 < r) (hrs : r ≤ s)
    (u : CircleBesselSobolev T s) :
    toContinuousMap T hr (inclusion hrs u) = toContinuousMap T (hr.trans_le hrs) u := by
  ext x; apply Complex.ofReal_injective
  have hinc : toCircleSobolevCLM T r (inclusion hrs u) =
      TauCeti.CircleSobolev.inclusion hrs (toCircleSobolevCLM T s u) := by ext n; simp
  rw [ofReal_toContinuousMap_apply, ofReal_toContinuousMap_apply, hinc,
    TauCeti.CircleSobolev.toContinuousMap_inclusion]
/-- Compatibility between `toRealLpₗᵢ` and `toContinuousMap` for `s > 1 / 2`. -/
theorem toRealLpₗᵢ_inclusion_eq_toLp_toContinuousMap {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleBesselSobolev T s) :
    toRealLpₗᵢ T (inclusion (by linarith : 0 ≤ s) u) =
      ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := T)) ℝ (toContinuousMap T hs u) := by
  apply Lp.ext; let μ := AddCircle.haarAddCircle (T := T)
  have hinc : toCircleSobolevCLM T 0 (inclusion (by linarith : 0 ≤ s) u) =
      TauCeti.CircleSobolev.inclusion (by linarith : 0 ≤ s) (toCircleSobolevCLM T s u) := by
    ext n; simp
  filter_upwards [ofReal_toRealLp_ae T (inclusion (by linarith : 0 ≤ s) u),
    ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ)
      (TauCeti.CircleSobolev.toContinuousMap T hs (toCircleSobolevCLM T s u)),
    ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (toContinuousMap T hs u)] with x hx1 hx3 hx4
  rw [hx4]; apply Complex.ofReal_injective
  rw [hx1, hinc, TauCeti.CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap T hs, hx3,
    ofReal_toContinuousMap_apply]
/-- Classical differentiability of `toContinuousMap` on `ℝ` for `s > 1 / 2` and `s + 1 ≤ t`. -/
theorem hasDerivAt_toContinuousMap {s t : ℝ} (hs : 1 / 2 < s) (h : s + 1 ≤ t)
    (u : CircleBesselSobolev T t) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ toContinuousMap T (by linarith : 1 / 2 < t) u y)
      (toContinuousMap T hs (derivCLM T h u) x) x := by
  have hc := TauCeti.CircleSobolev.hasDerivAt_toContinuousMap T hs h (toCircleSobolevCLM T t u) x
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc using 1
  · ext y
    change toContinuousMap T (by linarith) u y =
      (TauCeti.CircleSobolev.toContinuousMap T (by linarith) (toCircleSobolevCLM T t u) y).re
    rw [← ofReal_toContinuousMap_apply, Complex.ofReal_re]
  · rw [← toCircleSobolevCLM_derivCLM, ← ofReal_toContinuousMap_apply, Complex.reCLM_apply,
      Complex.ofReal_re]
/-- `T`-periodic real-valued function on `ℝ` associated with `u ∈ CircleBesselSobolev T s`. -/
def toPeriodicFun {s : ℝ} (hs : 1 / 2 < s) (u : CircleBesselSobolev T s) (x : ℝ) : ℝ :=
  toContinuousMap T hs u x
theorem toPeriodicFun_def {s : ℝ} (hs : 1 / 2 < s) (u : CircleBesselSobolev T s) (x : ℝ) :
    toPeriodicFun T hs u x = toContinuousMap T hs u x := by rfl
@[simp] theorem toPeriodicFun_zero {s : ℝ} (hs : 1 / 2 < s) (x : ℝ) :
    toPeriodicFun T hs 0 x = 0 := by simp [toPeriodicFun_def]
@[simp] theorem toPeriodicFun_add {s : ℝ} (hs : 1 / 2 < s) (u v : CircleBesselSobolev T s)
    (x : ℝ) : toPeriodicFun T hs (u + v) x = toPeriodicFun T hs u x + toPeriodicFun T hs v x := by
  simp [toPeriodicFun_def]
@[simp] theorem toPeriodicFun_neg {s : ℝ} (hs : 1 / 2 < s) (u : CircleBesselSobolev T s) (x : ℝ) :
    toPeriodicFun T hs (-u) x = -toPeriodicFun T hs u x := by simp [toPeriodicFun_def]
@[simp] theorem toPeriodicFun_sub {s : ℝ} (hs : 1 / 2 < s) (u v : CircleBesselSobolev T s)
    (x : ℝ) : toPeriodicFun T hs (u - v) x = toPeriodicFun T hs u x - toPeriodicFun T hs v x := by
  simp [toPeriodicFun_def]
@[simp] theorem toPeriodicFun_smul {s : ℝ} (hs : 1 / 2 < s) (c : ℝ) (u : CircleBesselSobolev T s)
    (x : ℝ) : toPeriodicFun T hs (c • u) x = c * toPeriodicFun T hs u x := by
  simp [toPeriodicFun_def]
@[simp] theorem toPeriodicFun_inclusion {r s : ℝ} (hr : 1 / 2 < r) (hrs : r ≤ s)
    (u : CircleBesselSobolev T s) :
    toPeriodicFun T hr (inclusion hrs u) = toPeriodicFun T (hr.trans_le hrs) u := by
  ext x; simp [toPeriodicFun_def]
/-- `toPeriodicFun T hs u` is `T`-periodic on `ℝ`. -/
theorem periodic_toPeriodicFun {s : ℝ} (hs : 1 / 2 < s) (u : CircleBesselSobolev T s) :
    Function.Periodic (toPeriodicFun T hs u) T := fun _ ↦ by simp [toPeriodicFun_def]
/-- `toPeriodicFun T hs u` is continuous on `ℝ`. -/
theorem continuous_toPeriodicFun {s : ℝ} (hs : 1 / 2 < s) (u : CircleBesselSobolev T s) :
    Continuous (toPeriodicFun T hs u) :=
  (toContinuousMap T hs u).continuous.comp (AddCircle.continuous_mk' T)
/-- Uniform $L^\infty$ Sobolev embedding bound for `toPeriodicFun` when `s > 1 / 2`. -/
theorem exists_pos_abs_toPeriodicFun_le {s : ℝ} (hs : 1 / 2 < s) :
    ∃ C > 0, ∀ (u : CircleBesselSobolev T s) (x : ℝ), |toPeriodicFun T hs u x| ≤ C * ‖u‖ := by
  refine ⟨max 1 ‖toContinuousMap T hs‖, lt_max_of_lt_left zero_lt_one, fun u x ↦ ?_⟩
  calc |toPeriodicFun T hs u x| = ‖toContinuousMap T hs u (x : AddCircle T)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ‖toContinuousMap T hs‖ * ‖u‖ :=
        (ContinuousMap.norm_coe_le_norm _ _).trans ((toContinuousMap T hs).le_opNorm u)
    _ ≤ max 1 ‖toContinuousMap T hs‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)
@[simp] theorem toPeriodicFun_eq_iff {s : ℝ} (hs : 1 / 2 < s) (u v : CircleBesselSobolev T s) :
    toPeriodicFun T hs u = toPeriodicFun T hs v ↔ u = v := by
  refine ⟨fun h ↦ toContinuousMap_injective T hs ?_, fun h ↦ h ▸ rfl⟩
  ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z; exact congrFun h x
/-- Classical derivative of `toPeriodicFun` equals `toPeriodicFun` of `derivCLM`. -/
theorem hasDerivAt_toPeriodicFun {s t : ℝ} (hs : 1 / 2 < s) (h : s + 1 ≤ t)
    (u : CircleBesselSobolev T t) (x : ℝ) :
    HasDerivAt (toPeriodicFun T (by linarith : 1 / 2 < t) u)
      (toPeriodicFun T hs (derivCLM T h u) x) x := hasDerivAt_toContinuousMap T hs h u x
/-- Iterated classical derivatives of `toPeriodicFun` agree with `iterDerivCLM`. -/
theorem iteratedDeriv_toPeriodicFun (k : ℕ) {r s : ℝ} (hr : 1 / 2 < r) (hrs : r + (k : ℝ) ≤ s)
    (u : CircleBesselSobolev T s) :
    iteratedDeriv k (toPeriodicFun T (by linarith : 1 / 2 < s) u) =
      toPeriodicFun T hr (iterDerivCLM T k hrs u) := by
  induction k generalizing r with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hk1 : (r + 1) + (k : ℝ) ≤ s := by push_cast at hrs; linarith
    rw [iteratedDeriv_succ, ih (by linarith : 1 / 2 < r + 1) hk1]; ext x
    rw [(hasDerivAt_toPeriodicFun T hr le_rfl (iterDerivCLM T k hk1 u) x).deriv,
      ← iterDerivCLM_succ T k hrs u]
/-- **One-Dimensional Sobolev $C^m$ Embedding.** For `m + 1 / 2 < s`, `toPeriodicFun` is `C^m`. -/
theorem contDiff_toPeriodicFun {m : ℕ} {s : ℝ} (hm : (m : ℝ) + 1 / 2 < s)
    (u : CircleBesselSobolev T s) :
    ContDiff ℝ m (toPeriodicFun T (by linarith : 1 / 2 < s) u) := by
  rw [contDiff_nat_iff_iteratedDeriv]; refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hks : 1 / 2 < s - (k : ℝ) := by have : (k : ℝ) ≤ m := Nat.cast_le.2 hk; linarith
    rw [iteratedDeriv_toPeriodicFun T k hks (by linarith) u]; exact continuous_toPeriodicFun T hks _
  · have hks : 1 / 2 < s - (k : ℝ) - 1 := by
      have : ((k + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.2 hk; push_cast at this; linarith
    rw [iteratedDeriv_toPeriodicFun T k (by linarith : 1 / 2 < s - (k : ℝ)) (by linarith) u]
    exact fun x ↦ (hasDerivAt_toPeriodicFun T hks (by linarith) _ x).differentiableAt
/-- For `m + 1 / 2 < s` and `k ≤ m`, `iteratedDeriv k (toPeriodicFun u)` matches `iterDerivCLM`. -/
theorem iteratedDeriv_toPeriodicFun_of_le {m k : ℕ} {s : ℝ} (hm : (m : ℝ) + 1 / 2 < s)
    (hk : k ≤ m) (u : CircleBesselSobolev T s) :
    iteratedDeriv k (toPeriodicFun T (by linarith : 1 / 2 < s) u) =
      toPeriodicFun T (by have : (k : ℝ) ≤ m := Nat.cast_le.2 hk; linarith : 1 / 2 < s - k)
        (iterDerivCLM T k (by linarith) u) := iteratedDeriv_toPeriodicFun T k _ _ u

private lemma fourierCoeff_ofReal_continuousMap_neg (fc : C(AddCircle T, ℝ)) (n : ℤ) :
    AddCircle.fourierCoeff (⟨fun x ↦ (fc x : ℂ), Complex.continuous_ofReal.comp fc.continuous⟩ :
      C(AddCircle T, ℂ)) (-n) =
      star (AddCircle.fourierCoeff (⟨fun x ↦ (fc x : ℂ),
        Complex.continuous_ofReal.comp fc.continuous⟩ :
        C(AddCircle T, ℂ)) n) := by
  let μ := AddCircle.haarAddCircle (T := T)
  let fC : C(AddCircle T, ℂ) := ⟨fun x ↦ (fc x : ℂ), Complex.continuous_ofReal.comp fc.continuous⟩
  have hLp : ContinuousMap.toLp 2 μ ℂ fC = ofRealLp T (ContinuousMap.toLp 2 μ ℝ fc) := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) fC,
      Complex.ofRealCLM.coeFn_compLpL (ContinuousMap.toLp 2 μ ℝ fc),
      ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) fc] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]; rfl
  rw [← AddCircle.fourierCoeff_toLp (f := fC), ← AddCircle.fourierCoeff_toLp (f := fC), hLp]
  exact fourierCoeff_ofRealLp_neg T _ n
private def ofContDiffPeriodicSuccAux (m : ℕ) {f : ℝ → ℝ} (hper : Function.Periodic f T)
    (hf : ContDiff ℝ (m + 1 : ℕ) f) : CircleBesselSobolev T ((m + 1 : ℕ) : ℝ) := by
  let fc := liftPeriodic hper hf.continuous
  let fC : C(AddCircle T, ℂ) := ⟨fun x ↦ (fc x : ℂ), Complex.continuous_ofReal.comp fc.continuous⟩
  let F : ℝ → ℂ := fun x ↦ (f x : ℂ)
  have hperF : Function.Periodic F T := fun x ↦ congrArg Complex.ofReal (hper x)
  have hF : ContDiff ℝ (m + 1 : ℕ) F := Complex.ofRealCLM.contDiff.comp hf
  have hperG := periodic_iteratedDeriv hperF (m + 1)
  let Gc := liftPeriodic hperG (hF.continuous_iteratedDeriv (m + 1) le_rfl)
  refine ⟨fun n ↦ AddCircle.fourierCoeff fC n, fourierCoeff_ofReal_continuousMap_neg T fc, ?_⟩
  have hs0 := (AddCircle.hasSum_sq_fourierCoeff
    (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := T)) ℂ fC)).summable
  have hsG := (AddCircle.hasSum_sq_fourierCoeff
    (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := T)) ℂ Gc)).summable
  simp only [AddCircle.fourierCoeff_toLp] at hs0 hsG
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((hs0.add hsG).mul_left ((2 : ℝ) ^ (m + 1)))
  have hGc_coeff : AddCircle.fourierCoeff Gc n =
      (2 * π * Complex.I * n / T : ℂ) ^ (m + 1) * AddCircle.fourierCoeff fC n := by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn 0 Gc n,
      TauCeti.fourierCoeff_eq_fourierCoeffOn 0 fC n,
      show (fun x : ℝ ↦ Gc x) = iteratedDeriv (m + 1) F from funext hperG.lift_coe,
      show (fun x : ℝ ↦ fC x) = F from funext fun x ↦ congrArg Complex.ofReal (hper.lift_coe x)]
    exact TauCeti.fourierCoeffOn_iteratedDeriv hF hperF 0 n le_rfl
  have hGc_norm : ‖AddCircle.fourierCoeff Gc n‖ ^ 2 =
      (besselFreq T n ^ 2) ^ (m + 1) * ‖AddCircle.fourierCoeff fC n‖ ^ 2 := by
    rw [hGc_coeff, norm_mul, norm_pow, norm_derivMultiplier_eq_abs_besselFreq hT.out, mul_pow,
      ← pow_mul, mul_comm (m + 1) 2, pow_mul, sq_abs]
  rw [Real.rpow_natCast, hGc_norm]
  calc (1 + besselFreq T n ^ 2) ^ (m + 1) * ‖AddCircle.fourierCoeff fC n‖ ^ 2
      ≤ 2 ^ (m + 1) * (1 + (besselFreq T n ^ 2) ^ (m + 1)) * ‖AddCircle.fourierCoeff fC n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (one_add_pow_le_two_pow_mul_one_add_pow (sq_nonneg _) (m + 1)) (sq_nonneg _)
    _ = 2 ^ (m + 1) * (‖AddCircle.fourierCoeff fC n‖ ^ 2 +
          (besselFreq T n ^ 2) ^ (m + 1) * ‖AddCircle.fourierCoeff fC n‖ ^ 2) := by ring
private lemma toPeriodicFun_ofContDiffPeriodicSuccAux (m : ℕ) {f : ℝ → ℝ}
    (hper : Function.Periodic f T) (hf : ContDiff ℝ (m + 1 : ℕ) f) :
    toPeriodicFun T (by push_cast; linarith : 1 / 2 < ((m + 1 : ℕ) : ℝ))
      (ofContDiffPeriodicSuccAux T m hper hf) = f := by
  let fc := liftPeriodic hper hf.continuous
  let fC : C(AddCircle T, ℂ) := ⟨fun x ↦ (fc x : ℂ), Complex.continuous_ofReal.comp fc.continuous⟩
  have hrep := (TauCeti.CircleSobolev.toContinuousMap_eq_iff T
    (by push_cast; linarith : 1 / 2 < ((m + 1 : ℕ) : ℝ))
    (toCircleSobolevCLM T ((m + 1 : ℕ) : ℝ) (ofContDiffPeriodicSuccAux T m hper hf)) fC).2
    fun _ ↦ rfl
  ext x; apply Complex.ofReal_injective
  rw [toPeriodicFun_def, ofReal_toContinuousMap_apply, hrep]
  exact congrArg Complex.ofReal (hper.lift_coe x)
/-- Lift a `T`-periodic `C^{m+1}` real function `f : ℝ → ℝ` into `CircleBesselSobolev T (m : ℝ)`. -/
def ofContDiffPeriodic (m : ℕ) {f : ℝ → ℝ} (hper : Function.Periodic f T)
    (hf : ContDiff ℝ (m + 1 : ℕ) f) : CircleBesselSobolev T (m : ℝ) :=
  inclusion (by exact_mod_cast Nat.le_succ m) (ofContDiffPeriodicSuccAux T m hper hf)
@[simp] theorem toPeriodicFun_ofContDiffPeriodic (m : ℕ) (hm : 1 / 2 < (m : ℝ)) {f : ℝ → ℝ}
    (hper : Function.Periodic f T) (hf : ContDiff ℝ (m + 1 : ℕ) f) :
    toPeriodicFun T hm (ofContDiffPeriodic T m hper hf) = f := by
  rw [ofContDiffPeriodic, toPeriodicFun_inclusion, toPeriodicFun_ofContDiffPeriodicSuccAux]
/-- Lift a smooth (`C^∞`) `T`-periodic function `f : ℝ → ℝ` into `CircleBesselSobolev T s`. -/
def ofSmoothPeriodic (s : ℝ) {f : ℝ → ℝ} (hper : Function.Periodic f T) (hf : ContDiff ℝ ∞ f) :
    CircleBesselSobolev T s :=
  inclusion (show s ≤ ((⌈s⌉₊ + 1 : ℕ) : ℝ) by push_cast; linarith [Nat.le_ceil s])
    (ofContDiffPeriodicSuccAux T ⌈s⌉₊ hper (hf.of_le (by simp)))
@[simp] theorem toPeriodicFun_ofSmoothPeriodic {s : ℝ} (hs : 1 / 2 < s) {f : ℝ → ℝ}
    (hper : Function.Periodic f T) (hf : ContDiff ℝ ∞ f) :
    toPeriodicFun T hs (ofSmoothPeriodic T s hper hf) = f := by
  rw [ofSmoothPeriodic, toPeriodicFun_inclusion, toPeriodicFun_ofContDiffPeriodicSuccAux]
end SobolevEmbedding

/-! ### 8. Supercritical Banach Algebra and Leibniz Rule (`s > 1 / 2`) -/

section BanachAlgebra
variable (T : ℝ) [hT : Fact (0 < T)]
private lemma convolution_hermitian {s : ℝ} (hs : 1 / 2 < s)
    (u v : CircleBesselSobolev T s) (n : ℤ) :
    (TauCeti.CircleSobolev.convolution hs (ContinuousLinearMap.mul ℂ ℂ)
      (toCircleSobolevCLM T s u) (toCircleSobolevCLM T s v)).coeff (-n) =
    star ((TauCeti.CircleSobolev.convolution hs (ContinuousLinearMap.mul ℂ ℂ)
      (toCircleSobolevCLM T s u) (toCircleSobolevCLM T s v)).coeff n) := by
  set p := TauCeti.CircleSobolev.convolution hs (ContinuousLinearMap.mul ℂ ℂ)
    (toCircleSobolevCLM T s u) (toCircleSobolevCLM T s v)
  let prodR : C(AddCircle T, ℝ) := toContinuousMap T hs u * toContinuousMap T hs v
  have hFp : TauCeti.CircleSobolev.toContinuousMap T hs p =
      ⟨fun x ↦ (prodR x : ℂ), Complex.continuous_ofReal.comp prodR.continuous⟩ := by
    ext x
    rw [TauCeti.CircleSobolev.toContinuousMap_convolution_apply, ContinuousLinearMap.mul_apply',
      ← ofReal_toContinuousMap_apply, ← ofReal_toContinuousMap_apply]; simp [prodR]
  rw [← TauCeti.CircleSobolev.fourierCoeff_toContinuousMap T hs p (-n),
    ← TauCeti.CircleSobolev.fourierCoeff_toContinuousMap T hs p n, hFp]
  exact fourierCoeff_ofReal_continuousMap_neg T prodR n
private def mulAux {s : ℝ} (hs : 1 / 2 < s) (u v : CircleBesselSobolev T s) :
    CircleBesselSobolev T s :=
  ofHermitianCircleSobolev T s
    (TauCeti.CircleSobolev.convolution hs (ContinuousLinearMap.mul ℂ ℂ)
      (toCircleSobolevCLM T s u) (toCircleSobolevCLM T s v)) (convolution_hermitian T hs u v)
private lemma toCircleSobolevCLM_mulAux {s : ℝ} (hs : 1 / 2 < s) (u v : CircleBesselSobolev T s) :
    toCircleSobolevCLM T s (mulAux T hs u v) =
      TauCeti.CircleSobolev.convolution hs (ContinuousLinearMap.mul ℂ ℂ)
        (toCircleSobolevCLM T s u) (toCircleSobolevCLM T s v) :=
  toCircleSobolevCLM_ofHermitianCircleSobolev T s _ _
private lemma norm_mulAux_le {s : ℝ} (hs : 1 / 2 < s) (u v : CircleBesselSobolev T s) :
    ‖mulAux T hs u v‖ ≤ (circleWeightUpperConst T s *
      (2 ^ (s + 1) * √(∑' n : ℤ, TauCeti.CircleSobolev.weight (-(2 * s)) n) *
        ‖ContinuousLinearMap.mul ℂ ℂ‖) * (circleWeightLowerConst T s)⁻¹ ^ 2) * ‖u‖ * ‖v‖ := by
  have hup := (circleWeightUpperConst_pos hT.out s).le
  have hlo := inv_nonneg.2 (circleWeightLowerConst_pos hT.out s).le
  calc ‖mulAux T hs u v‖
      ≤ circleWeightUpperConst T s *
          ‖TauCeti.CircleSobolev.convolution hs (ContinuousLinearMap.mul ℂ ℂ)
            (toCircleSobolevCLM T s u) (toCircleSobolevCLM T s v)‖ :=
        norm_ofHermitianCircleSobolev_le T s _ _
    _ ≤ circleWeightUpperConst T s *
          (2 ^ (s + 1) * √(∑' n : ℤ, TauCeti.CircleSobolev.weight (-(2 * s)) n) *
            ‖ContinuousLinearMap.mul ℂ ℂ‖ *
            ‖toCircleSobolevCLM T s u‖ * ‖toCircleSobolevCLM T s v‖) := by
        gcongr; exact TauCeti.CircleSobolev.norm_convolution_le hs _ _ _
    _ ≤ circleWeightUpperConst T s *
          (2 ^ (s + 1) * √(∑' n : ℤ, TauCeti.CircleSobolev.weight (-(2 * s)) n) *
            ‖ContinuousLinearMap.mul ℂ ℂ‖ * ((circleWeightLowerConst T s)⁻¹ * ‖u‖) *
            ((circleWeightLowerConst T s)⁻¹ * ‖v‖)) := by
        gcongr; exacts [norm_toCircleSobolevCLM_le T s u, norm_toCircleSobolevCLM_le T s v]
    _ = _ := by ring
/-- Continuous bilinear pointwise multiplication on `CircleBesselSobolev T s` for `s > 1 / 2`. -/
def mulCLM {s : ℝ} (hs : 1 / 2 < s) :
    CircleBesselSobolev T s →L[ℝ] CircleBesselSobolev T s →L[ℝ] CircleBesselSobolev T s :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (mulAux T hs)
      (fun _ _ _ ↦ toCircleSobolevCLM_injective T s <| by
        simp only [map_add, toCircleSobolevCLM_mulAux, add_apply])
      (fun c _ _ ↦ toCircleSobolevCLM_injective T s <| by
        rw [(toCircleSobolevCLM T s).map_smul, toCircleSobolevCLM_mulAux,
          (toCircleSobolevCLM T s).map_smul, ← Complex.coe_smul, map_smul, smul_apply,
          Complex.coe_smul, toCircleSobolevCLM_mulAux])
      (fun _ _ _ ↦ toCircleSobolevCLM_injective T s <| by
        simp only [map_add, toCircleSobolevCLM_mulAux])
      (fun c _ _ ↦ toCircleSobolevCLM_injective T s <| by
        rw [(toCircleSobolevCLM T s).map_smul, toCircleSobolevCLM_mulAux,
          (toCircleSobolevCLM T s).map_smul, ← Complex.coe_smul, map_smul, Complex.coe_smul,
          toCircleSobolevCLM_mulAux])) _ (norm_mulAux_le T hs)
/-- Fourier coefficients of `mulCLM T hs u v` are the discrete convolution sums. -/
theorem coeff_mulCLM {s : ℝ} (hs : 1 / 2 < s) (u v : CircleBesselSobolev T s) (n : ℤ) :
    (mulCLM T hs u v).coeff n = ∑' m : ℤ, u.coeff (n - m) * v.coeff m := by
  change (TauCeti.CircleSobolev.convolution hs (ContinuousLinearMap.mul ℂ ℂ)
    (toCircleSobolevCLM T s u) (toCircleSobolevCLM T s v)).coeff n = _
  rw [TauCeti.CircleSobolev.coeff_convolution_apply]; rfl
@[simp] theorem toContinuousMap_mulCLM {s : ℝ} (hs : 1 / 2 < s) (u v : CircleBesselSobolev T s) :
    toContinuousMap T hs (mulCLM T hs u v) = toContinuousMap T hs u * toContinuousMap T hs v := by
  ext x; apply Complex.ofReal_injective
  rw [ofReal_toContinuousMap_apply, show toCircleSobolevCLM T s (mulCLM T hs u v) = _ from
    toCircleSobolevCLM_mulAux T hs u v, TauCeti.CircleSobolev.toContinuousMap_convolution_apply,
    ContinuousLinearMap.mul_apply', ← ofReal_toContinuousMap_apply,
    ← ofReal_toContinuousMap_apply, mul_apply, Complex.ofReal_mul]
@[simp] theorem toPeriodicFun_mulCLM {s : ℝ} (hs : 1 / 2 < s)
    (u v : CircleBesselSobolev T s) (x : ℝ) :
    toPeriodicFun T hs (mulCLM T hs u v) x =
      toPeriodicFun T hs u x * toPeriodicFun T hs v x := by simp [toPeriodicFun_def]
/-- Commutativity of `mulCLM`. -/
theorem mulCLM_comm {s : ℝ} (hs : 1 / 2 < s) (u v : CircleBesselSobolev T s) :
    mulCLM T hs u v = mulCLM T hs v u := toContinuousMap_injective T hs (by simp [mul_comm])
/-- Associativity of `mulCLM`. -/
theorem mulCLM_assoc {s : ℝ} (hs : 1 / 2 < s) (u v w : CircleBesselSobolev T s) :
    mulCLM T hs (mulCLM T hs u v) w = mulCLM T hs u (mulCLM T hs v w) :=
  toContinuousMap_injective T hs (by simp [mul_assoc])
/-- Banach algebra norm estimate `∃ c > 0, ∀ u v, ‖mulCLM T hs u v‖ ≤ c * ‖u‖ * ‖v‖`. -/
theorem exists_pos_norm_mulCLM_le {s : ℝ} (hs : 1 / 2 < s) :
    ∃ c > 0, ∀ u v : CircleBesselSobolev T s, ‖mulCLM T hs u v‖ ≤ c * ‖u‖ * ‖v‖ := by
  refine ⟨max 1 ‖mulCLM T hs‖, lt_max_of_lt_left zero_lt_one, fun u v ↦ ?_⟩
  calc ‖mulCLM T hs u v‖ ≤ ‖mulCLM T hs‖ * ‖u‖ * ‖v‖ := (mulCLM T hs).le_opNorm₂ u v
    _ ≤ max 1 ‖mulCLM T hs‖ * ‖u‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)) (norm_nonneg v)
/-- **Sobolev Leibniz Product Rule.** For `r > 1 / 2` and `r + 1 ≤ s`, `(u * v)' = u' * v + u * v'`
in `CircleBesselSobolev T r`. -/
theorem derivCLM_mulCLM_general {r s : ℝ} (hr : 1 / 2 < r) (hrs : r + 1 ≤ s)
    (u v : CircleBesselSobolev T s) :
    derivCLM T hrs (mulCLM T (by linarith : 1 / 2 < s) u v) =
      mulCLM T hr (derivCLM T hrs u) (inclusion (by linarith : r ≤ s) v) +
        mulCLM T hr (inclusion (by linarith : r ≤ s) u) (derivCLM T hrs v) := by
  rw [← toPeriodicFun_eq_iff T hr]; ext x
  have h1 := hasDerivAt_toPeriodicFun T hr hrs (mulCLM T (by linarith) u v) x
  have h2 := (hasDerivAt_toPeriodicFun T hr hrs u x).mul (hasDerivAt_toPeriodicFun T hr hrs v x)
  rw [show toPeriodicFun T (by linarith : 1 / 2 < s) (mulCLM T (by linarith) u v) =
      fun y ↦ toPeriodicFun T (by linarith) u y * toPeriodicFun T (by linarith) v y by
    ext y; simp] at h1
  rw [h1.unique h2]; simp
/-- Specialization of `(u * v)' = u' * v + u * v'` in `H^{s-1}` for `s > 3 / 2`. -/
theorem derivCLM_mulCLM {s : ℝ} (hs : 3 / 2 < s) (u v : CircleBesselSobolev T s) :
    derivCLM T (by linarith : (s - 1) + 1 ≤ s) (mulCLM T (by linarith : 1 / 2 < s) u v) =
      mulCLM T (by linarith : 1 / 2 < s - 1)
          (derivCLM T (by linarith) u) (inclusion (by linarith : s - 1 ≤ s) v) +
        mulCLM T (by linarith : 1 / 2 < s - 1)
          (inclusion (by linarith : s - 1 ≤ s) u) (derivCLM T (by linarith) v) :=
  derivCLM_mulCLM_general T (by linarith) (by linarith) u v
end BanachAlgebra

/-! ### 9. Concrete Mode Formulas, Smooth Witness, and Critical-Exponent Sharpness (`s = 1 / 2`) -/

section Witnesses
/-- Exact Bessel-Sobolev norm `‖cosMode T s k‖ = besselWeight T s k / √2` for `k > 0`. -/
theorem norm_cosMode (T s : ℝ) {k : ℕ} (hk : 0 < k) :
    ‖cosMode T s k‖ = besselWeight T s k / √2 := by
  have hne : (k : ℤ) ≠ -(k : ℤ) := by omega
  have hsq : ‖cosMode T s k‖ ^ 2 = (besselWeight T s k / √2) ^ 2 := by
    rw [norm_sq_eq_tsum, tsum_eq_sum (s := {(k : ℤ), -(k : ℤ)}) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [hn.1, hn.2]]
    rw [Finset.sum_pair hne, div_pow, besselWeight_sq, Real.sq_sqrt zero_le_two]
    simp only [coeff_cosMode, ↓reduceIte, hne, hne.symm, add_zero, zero_add, norm_inv,
      Complex.norm_ofNat, besselFreq_neg, neg_sq]; ring
  exact (pow_left_inj₀ (norm_nonneg _)
    (div_nonneg (besselWeight_nonneg T s k) (Real.sqrt_nonneg 2)) two_ne_zero).1 hsq
private lemma inner_cosMode_of_ne (T s : ℝ) {j k : ℕ} (hjk : j ≠ k) :
    ⟪cosMode T s j, cosMode T s k⟫_ℝ = 0 := by
  rw [inner_eq_tsum]; convert tsum_zero with n
  by_cases hj : n = (j : ℤ) ∨ n = -(j : ℤ)
  · simp [show n ≠ (k : ℤ) by omega, show n ≠ -(k : ℤ) by omega]
  · simp [(not_or.1 hj).1, (not_or.1 hj).2]
private lemma inclusion_cosMode {T r s : ℝ} (hrs : r ≤ s) (k : ℕ) :
    inclusion hrs (cosMode T s k) = cosMode T r k := by ext n; simp
/-- Exact derivative action on `sinMode`: `D (sinMode T t k) = besselFreq T k • cosMode T s k`. -/
theorem derivCLM_sinMode (T : ℝ) [Fact (0 < T)] {s t : ℝ} (h : s + 1 ≤ t) (k : ℕ) :
    derivCLM T h (sinMode T t k) = besselFreq T k • cosMode T s k := by
  ext n; simp only [coeff_derivCLM, coeff_sinMode, coeff_smul, coeff_cosMode, Complex.real_smul,
    besselFreq_def]
  by_cases hk : k = 0
  · subst hk; push_cast; split_ifs <;> ring
  · by_cases h1 : n = (k : ℤ)
    · have h2 : (k : ℤ) ≠ -(k : ℤ) := by omega
      simp only [h1, h2, ↓reduceIte, add_zero]
      push_cast; linear_combination (-(2 * π * (k : ℂ) / T / 2)) * Complex.I_sq
    · by_cases h2 : n = -(k : ℤ)
      · have h3 : -(k : ℤ) ≠ (k : ℤ) := by omega
        simp only [h2, h3, ↓reduceIte, zero_add, Int.cast_neg]
        push_cast; linear_combination (-(2 * π * (k : ℂ) / T / 2)) * Complex.I_sq
      · simp [h1, h2]
/-- Pointwise evaluation of `cosMode T s k` at `0 : ℝ` is `1` for every `k : ℕ` and `s > 1 / 2`. -/
theorem toPeriodicFun_cosMode_zero (T : ℝ) [Fact (0 < T)] {s : ℝ} (hs : 1 / 2 < s) (k : ℕ) :
    toPeriodicFun T hs (cosMode T s k) 0 = 1 := by
  apply Complex.ofReal_injective
  rw [toPeriodicFun_def, ofReal_toContinuousMap_apply, TauCeti.CircleSobolev.toContinuousMap_apply]
  simp only [QuotientAddGroup.mk_zero, AddCircle.fourier_eval_zero, one_smul,
    coeff_toCircleSobolevCLM,
    coeff_cosMode]
  by_cases hk : k = 0
  · subst hk; rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]; norm_num
  · have hne : (k : ℤ) ≠ -(k : ℤ) := by omega
    rw [tsum_eq_sum (s := {(k : ℤ), -(k : ℤ)}) fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [hn.1, hn.2]]
    rw [Finset.sum_pair hne]; simp only [↓reduceIte, hne, hne.symm]; norm_num
/-- Concrete smooth `T`-periodic profile `x ↦ 100 + sin (2πx / T)` in `CircleBesselSobolev T s`. -/
def sineOffset (T s : ℝ) [hT : Fact (0 < T)] : CircleBesselSobolev T s :=
  ofSmoothPeriodic T s (f := fun x : ℝ ↦ 100 + Real.sin (2 * π * x / T))
    (fun x ↦ by
      have harg : 2 * π * (x + T) / T = 2 * π * x / T + 2 * π := by field_simp [hT.out.ne']
      dsimp only; rw [harg, Real.sin_add_two_pi])
    (contDiff_const.add (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const T)))
@[simp] theorem toPeriodicFun_sineOffset (T : ℝ) [Fact (0 < T)] {s : ℝ} (hs : 1 / 2 < s) (x : ℝ) :
    toPeriodicFun T hs (sineOffset T s) x = 100 + Real.sin (2 * π * x / T) :=
  congrFun (toPeriodicFun_ofSmoothPeriodic T hs _ _) x
/-- **Critical-Exponent Sharpness (`s = 1 / 2`).** Point evaluation at `0` on smooth trigonometric
polynomials is unbounded with respect to the critical `CircleBesselSobolev T (1 / 2)` norm. -/
theorem not_exists_abs_eval_zero_le_half_norm (T : ℝ) [hT : Fact (0 < T)] :
    ¬ ∃ C : ℝ, ∀ u : CircleBesselSobolev T 1,
      |toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 1) u 0| ≤
        C * ‖inclusion (by norm_num : (1 / 2 : ℝ) ≤ 1) u‖ := by
  rintro ⟨C, hC⟩
  let w : ℕ → ℝ := fun k ↦ besselWeight T (-1) (k : ℤ)
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, w (k + 1)
  let u : ℕ → CircleBesselSobolev T 1 :=
    fun N ↦ ∑ k ∈ Finset.range N, w (k + 1) • cosMode T 1 (k + 1)
  have heval (N : ℕ) : toPeriodicFun T (by norm_num : (1 / 2 : ℝ) < 1) (u N) 0 = S N := by
    induction N with
    | zero => simp [u, S]
    | succ N ih => simp [u, S, Finset.sum_range_succ, ih, toPeriodicFun_cosMode_zero]
  have hnorm_sq (N : ℕ) : ‖inclusion (by norm_num : (1 / 2 : ℝ) ≤ 1) (u N)‖ ^ 2 = S N / 2 := by
    induction N with
    | zero => simp [u, S]
    | succ N ih =>
      have hu_succ : inclusion (by norm_num : (1 / 2 : ℝ) ≤ 1) (u (N + 1)) =
          inclusion (by norm_num) (u N) + w (N + 1) • cosMode T (1 / 2) (N + 1) := by
        simp [u, Finset.sum_range_succ, inclusion_cosMode]
      have horth : ⟪inclusion (by norm_num : (1 / 2 : ℝ) ≤ 1) (u N),
          w (N + 1) • cosMode T (1 / 2) (N + 1)⟫_ℝ = 0 := by
        simp only [u, map_sum, map_smul, inclusion_cosMode, sum_inner, real_inner_smul_left,
          real_inner_smul_right]
        exact Finset.sum_eq_zero fun k hk ↦ by
          rw [inner_cosMode_of_ne T (1 / 2) (by have := Finset.mem_range.1 hk; omega)]; ring
      rw [hu_succ, norm_add_sq_real, horth, ih, norm_smul, norm_besselWeight,
        norm_cosMode T (1 / 2) (Nat.succ_pos N), mul_pow, div_pow, Real.sq_sqrt zero_le_two]
      have h1 : w (N + 1) ^ 2 * besselWeight T (1 / 2) (N + 1 : ℕ) ^ 2 = w (N + 1) := by
        have hc := besselWeight_mul_neg_order T 1 (N + 1 : ℕ)
        change besselWeight T (-1) (N + 1 : ℕ) ^ 2 * besselWeight T (1 / 2) (N + 1 : ℕ) ^ 2 =
          besselWeight T (-1) (N + 1 : ℕ)
        rw [besselWeight_sq T (1 / 2), ← besselWeight_def T 1]
        linear_combination besselWeight T (-1) (N + 1 : ℕ) * hc
      simp only [S, Finset.sum_range_succ]; linarith
  have hS_tendsto : Tendsto S atTop atTop := by
    let c := circleWeightLowerConst T (-1)
    have hc : 0 < c := circleWeightLowerConst_pos hT.out (-1)
    have hsum_lo (N : ℕ) : c * ((∑ j ∈ Finset.range (N + 1), ((j + 1 : ℝ))⁻¹) - 1) ≤ S N := by
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_add, inv_one, add_sub_cancel_right,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h := circleWeightLowerConst_mul_weight_le hT.out (-1) (k + 1 : ℕ)
      rwa [TauCeti.CircleSobolev.weight_neg, TauCeti.CircleSobolev.weight_def, Real.rpow_one,
        Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), add_comm (1 : ℝ)] at h
    refine tendsto_atTop_mono hsum_lo (Tendsto.const_mul_atTop hc (tendsto_atTop_add_const_right
      atTop (-1) ((Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
        (tendsto_add_atTop_nat 1)).congr fun _ ↦ by simp [one_div])))
  obtain ⟨N, hN⟩ := (hS_tendsto.eventually_gt_atTop (max 1 (2 * max C 0 ^ 2))).exists
  have hSN_pos : 0 < S N := (lt_max_of_lt_left zero_lt_one).trans hN
  have hbound := hC (u N); rw [heval N, abs_of_pos hSN_pos] at hbound
  have hsq := pow_le_pow_left₀ hSN_pos.le
    (hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))) 2
  rw [mul_pow, hnorm_sq N] at hsq
  have hgt : 2 * max C 0 ^ 2 < S N := (le_max_right 1 _).trans_lt hN; nlinarith
end Witnesses
end PeriodicBessel
