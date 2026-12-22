module

public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw
public import PaperLib.Probability.RandomMatrixUniversality.QuadraticMoments
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.RandomMatrixUniversality.MinorResolvent
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Principal-Minor Resolvent Calculus and Product-Space Row Expectations

Foundations (under standard Lean axioms) for the local semicircle law and fluctuation averaging:

1. **Elementary upper-half-plane bounds for `m_sc(z)`**: exact lower and upper bounds on
   `‖m_sc(z)‖`, `Im m_sc(z)`, and `‖semicircleStabilityDenom 0 1 z‖` for all `0 < z.im`.
2. **Principal-minor resolvent `bMinRes A T z`**: zero-padded `Fin N × Fin N` resolvents of
   principal minors removing `T : Finset (Fin N)`, with Ward identity, rank-one minor update,
   inverse-diagonal update, diagonal and off-diagonal Schur complements, trace interlacing, and
   deterministic minor stability for bounded `|T|`.
3. **Product-space row-expectation calculus**: canonical Hermitian lifting `hermMatrixOfUpper`,
   measure-preserving row replacement `mergeRow`, exact row-expectation `condRowExp`, and
   fluctuation operator `fluctOp` with `L^p` contraction and orthogonality.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### Elementary semicircle Stieltjes transform bounds -/

section SemicircleBounds

/-- In the upper half-plane, `Im m_sc(z) ≤ ‖semicircleStabilityDenom 0 1 z‖ / 2`. -/
theorem im_resolventTransform_semicircleReal_zero_one_le_half_norm_denom {z : ℂ}
    (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤
      ‖semicircleStabilityDenom 0 1 z‖ / 2 := by
  set D := semicircleStabilityDenom 0 1 z
  have hD : D.im = 2 * (resolventTransform (semicircleReal 0 1) z).im + z.im := by
    simp [D, semicircleStabilityDenom_def]
  have hle : D.im ≤ ‖D‖ := (le_abs_self _).trans (Complex.abs_im_le_norm D)
  linarith

/-- In the upper half-plane, `√(2 * z.im) ≤ ‖semicircleStabilityDenom 0 1 z‖`. -/
theorem sqrt_two_mul_im_le_norm_semicircleStabilityDenom {z : ℂ} (hz : 0 < z.im) :
    Real.sqrt (2 * z.im) ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  rw [norm_semicircleStabilityDenom hz]
  refine Real.sqrt_le_sqrt ?_
  have hfac : (z - ((0 : ℝ) : ℂ)) ^ 2 - 4 * (((1 : ℝ≥0) : ℝ) : ℂ) =
      (z - 2) * (z + 2) := by
    push_cast; ring
  rw [hfac, norm_mul]
  have h1 : z.im ≤ ‖z - 2‖ := by
    have : (z - 2).im = z.im := by simp
    rw [← this]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  have h2 : z.im ≤ ‖z + 2‖ := by
    have : (z + 2).im = z.im := by simp
    rw [← this]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  rcases le_total 0 z.re with hre | hre
  · have hge2 : (2 : ℝ) ≤ ‖z + 2‖ := by
      have : (z + 2).re = z.re + 2 := by simp
      calc (2 : ℝ) ≤ |(z + 2).re| := by rw [this, abs_of_nonneg (by linarith)]; linarith
        _ ≤ ‖z + 2‖ := Complex.abs_re_le_norm _
    calc 2 * z.im = z.im * 2 := by ring
      _ ≤ ‖z - 2‖ * ‖z + 2‖ := mul_le_mul h1 hge2 (by positivity) (norm_nonneg _)
  · have hge2 : (2 : ℝ) ≤ ‖z - 2‖ := by
      have : (z - 2).re = z.re - 2 := by simp
      calc (2 : ℝ) ≤ |(z - 2).re| := by rw [this, abs_of_nonpos (by linarith)]; linarith
        _ ≤ ‖z - 2‖ := Complex.abs_re_le_norm _
    calc 2 * z.im ≤ ‖z - 2‖ * ‖z + 2‖ := mul_le_mul hge2 h2 hz.le (norm_nonneg _)

/-- In the upper half-plane, `(‖z‖ + 1)⁻¹ ≤ ‖m_sc(z)‖`. -/
theorem inv_norm_add_one_le_norm_resolventTransform_semicircleReal_zero_one {z : ℂ}
    (hz : 0 < z.im) :
    (‖z‖ + 1)⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hquad : m * (z + m) = -1 := by
    have h0 := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at h0
    simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at h0
    linear_combination h0
  have h1 : (1 : ℝ) = ‖m‖ * ‖z + m‖ := by
    have := congrArg norm hquad
    simpa [norm_mul] using this.symm
  have hzm : ‖z + m‖ ≤ ‖z‖ + 1 := by
    linarith [norm_add_le z m, norm_resolventTransform_semicircleReal_zero_one_le_one hz]
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [norm_nonneg m]

/-- In the upper half-plane, `‖m_sc(z)‖ ≤ 4 / (‖z‖ + 1)`. -/
theorem norm_resolventTransform_semicircleReal_zero_one_le_four_div {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 4 / (‖z‖ + 1) := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  by_cases h3 : ‖z‖ ≤ 3
  · rw [le_div_iff₀ (by positivity)]; nlinarith [norm_nonneg m, norm_nonneg z]
  · push Not at h3
    have hquad : m * (z + m) = -1 := by
      have h0 := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
      rw [semicircleResidual_def] at h0
      simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at h0
      linear_combination h0
    have h1 : (1 : ℝ) = ‖m‖ * ‖z + m‖ := by
      have := congrArg norm hquad; simpa [norm_mul] using this.symm
    have hlow : ‖z‖ - 1 ≤ ‖z + m‖ := by
      have := norm_sub_norm_le z (-m)
      simp only [sub_neg_eq_add, norm_neg] at this
      linarith
    have hfrac : (‖z‖ + 1) / 4 ≤ ‖z‖ - 1 := by linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg m]

/-- Outside the semicircle support (`2 + κ ≤ |z.re|`, `κ > 0`), `Im m_sc(z) ≤ z.im / κ²`. -/
theorem im_resolventTransform_semicircleReal_zero_one_le_div_sq {z : ℂ} (hz : 0 < z.im)
    {κ : ℝ} (hκ : 0 < κ) (hE : 2 + κ ≤ |z.re|) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ z.im / κ ^ 2 := by
  rw [MeasureTheory.im_resolventTransform]
  have hae : ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Icc (-2 : ℝ) 2 := by
    simpa [Real.sqrt_one] using ae_mem_Icc_semicircleReal 0 1
  have hle : (fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2)) ≤ᵐ[semicircleReal 0 1]
      fun _ ↦ z.im / κ ^ 2 := by
    filter_upwards [hae] with x hx
    have hdist : κ ≤ |x - z.re| := by
      have hx2 : |x| ≤ 2 := abs_le.mpr hx
      have htri := abs_sub_abs_le_abs_sub z.re x
      rw [abs_sub_comm] at htri
      linarith
    have hsq : κ ^ 2 ≤ (x - z.re) ^ 2 + z.im ^ 2 := by
      have : κ ^ 2 ≤ |x - z.re| ^ 2 := pow_le_pow_left₀ hκ.le hdist 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg z.im]
    exact div_le_div_of_nonneg_left hz.le (sq_pos_of_pos hκ) hsq
  have hint : Integrable (fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2))
      (semicircleReal 0 1) :=
    Integrable.mono' (integrable_const (z.im / z.im ^ 2))
      (Continuous.aestronglyMeasurable
        (Continuous.div continuous_const (by fun_prop) fun x ↦ by positivity))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_left hz.le (sq_pos_of_pos hz)
          (by nlinarith [sq_nonneg (x - z.re)]))
  calc ∫ x, z.im / ((x - z.re) ^ 2 + z.im ^ 2) ∂(semicircleReal 0 1)
      ≤ ∫ _x, z.im / κ ^ 2 ∂(semicircleReal 0 1) :=
        integral_mono_ae hint (integrable_const _) hle
    _ = z.im / κ ^ 2 := by simp [MeasureTheory.integral_const]

/-- Outside the semicircle support (`2 + κ ≤ |z.re|`, `κ > 0`, `z.im ^ 2 ≤ 2 * κ`),
`√κ ≤ ‖semicircleStabilityDenom 0 1 z‖`. -/
theorem sqrt_kappa_le_norm_semicircleStabilityDenom {z : ℂ} (hz : 0 < z.im)
    {κ : ℝ} (hκ : 0 < κ) (hE : 2 + κ ≤ |z.re|) (hη : z.im ^ 2 ≤ 2 * κ) :
    Real.sqrt κ ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  rw [norm_semicircleStabilityDenom hz]
  refine Real.sqrt_le_sqrt ?_
  have hre : (((z - ((0 : ℝ) : ℂ)) ^ 2 - 4 * (((1 : ℝ≥0) : ℝ) : ℂ)).re) =
      z.re ^ 2 - z.im ^ 2 - 4 := by
    simp [sq, Complex.mul_re]
  have hEsq : (2 + κ) ^ 2 ≤ z.re ^ 2 := by
    rw [← sq_abs z.re]; exact pow_le_pow_left₀ (by linarith) hE 2
  have hge : κ ≤ ((z - ((0 : ℝ) : ℂ)) ^ 2 - 4 * (((1 : ℝ≥0) : ℝ) : ℂ)).re := by
    rw [hre]; nlinarith [sq_nonneg κ]
  exact hge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

/-- On `|z.re| ≤ 4` and `0 < z.im ≤ 2`, `z.im / 40 ≤ Im m_sc(z)`. -/
theorem im_resolventTransform_semicircleReal_zero_one_ge_div_forty {z : ℂ}
    (hE : |z.re| ≤ 4) (hz : 0 < z.im) (hη : z.im ≤ 2) :
    z.im / 40 ≤ (resolventTransform (semicircleReal 0 1) z).im := by
  rw [MeasureTheory.im_resolventTransform]
  have hae : ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Icc (-2 : ℝ) 2 := by
    simpa [Real.sqrt_one] using ae_mem_Icc_semicircleReal 0 1
  have hle : (fun _ : ℝ ↦ z.im / 40) ≤ᵐ[semicircleReal 0 1]
      fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2) := by
    filter_upwards [hae] with x hx
    have hE' := abs_le.mp hE
    have hdiff : |x - z.re| ≤ 6 :=
      abs_le.mpr ⟨by linarith [hx.1, hE'.2], by linarith [hx.2, hE'.1]⟩
    have hsq : (x - z.re) ^ 2 + z.im ^ 2 ≤ 40 := by
      have h1 : (x - z.re) ^ 2 ≤ 36 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (x - z.re)]
      nlinarith [sq_nonneg z.im]
    exact div_le_div_of_nonneg_left hz.le (by positivity) hsq
  have hint : Integrable (fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2))
      (semicircleReal 0 1) :=
    Integrable.mono' (integrable_const (z.im / z.im ^ 2))
      (Continuous.aestronglyMeasurable
        (Continuous.div continuous_const (by fun_prop) fun x ↦ by positivity))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_left hz.le (sq_pos_of_pos hz)
          (by nlinarith [sq_nonneg (x - z.re)]))
  calc z.im / 40 = ∫ _x, z.im / 40 ∂(semicircleReal 0 1) := by
        simp [MeasureTheory.integral_const]
    _ ≤ ∫ x, z.im / ((x - z.re) ^ 2 + z.im ^ 2) ∂(semicircleReal 0 1) :=
        integral_mono_ae (integrable_const _) hint hle

end SemicircleBounds

/-! ### Principal-minor resolvents `bMinRes A T z` -/

section MinorResolvent

/-- Zero-padded `Fin N × Fin N` resolvent of the principal minor of `A` obtained by deleting all
rows and columns in `T : Finset (Fin N)`, defined via `ProbabilityTheory.minorResEntry`. -/
def bMinRes {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N)) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  minorResEntry A z T

/-- Definitional expansion of `ProbabilityTheory.bMinRes`. -/
theorem bMinRes_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N)) (z : ℂ)
    (i j : Fin N) :
    bMinRes A T z i j =
      if hi : i ∉ T then
        if hj : j ∉ T then
          ((A.submatrix (fun a : {x : Fin N // x ∉ T} ↦ a.val)
              (fun a : {x : Fin N // x ∉ T} ↦ a.val)) - z • 1)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩
        else 0
      else 0 := by
  by_cases hi : i ∉ T <;> by_cases hj : j ∉ T <;>
    simp [bMinRes, minorResEntry_def, minorRes_def, minorMatrix_def, hi, hj]

/-- Removing no indices recovers the full resolvent `(A - z • 1)⁻¹`. -/
@[simp] theorem bMinRes_empty {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    bMinRes A ∅ z = (A - z • 1)⁻¹ := by
  ext i j
  exact minorResEntry_empty A z i j

/-- Entries in a deleted row vanish. -/
theorem minorRes_apply_of_mem_left {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N))
    (z : ℂ) {i : Fin N} (hi : i ∈ T) (j : Fin N) : bMinRes A T z i j = 0 :=
  minorResEntry_of_mem_left A z hi j

/-- Entries in a deleted column vanish. -/
theorem minorRes_apply_of_mem_right {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N))
    (z : ℂ) (i : Fin N) {j : Fin N} (hj : j ∈ T) : bMinRes A T z i j = 0 :=
  minorResEntry_of_mem_right A z i hj

/-- `bMinRes A T z` depends only on the entries of `A` outside `T`. -/
theorem minorRes_congr_outside {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ} (T : Finset (Fin N))
    (z : ℂ) (h : ∀ i j, i ∉ T → j ∉ T → A i j = B i j) :
    bMinRes A T z = bMinRes B T z := by
  ext i j
  exact minorResEntry_congr_outside z T h i j

/-- Every entry of `bMinRes A T z` has modulus at most `z.im⁻¹` (`A` Hermitian, `0 < z.im`). -/
theorem norm_minorRes_apply_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) (i j : Fin N) :
    ‖bMinRes A T z i j‖ ≤ z.im⁻¹ :=
  norm_minorResEntry_le hA hz T i j

/-- Strict positivity of `Im (bMinRes A T z i i)` for `i ∉ T` and `0 < z.im`. -/
theorem im_minorRes_self_pos {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {i : Fin N} (hi : i ∉ T) :
    0 < (bMinRes A T z i i).im :=
  im_minorResEntry_self_pos hA hz hi

/-- Nonvanishing of `bMinRes A T z i i` for `i ∉ T` and `0 < z.im`. -/
theorem minorRes_self_ne_zero {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {i : Fin N} (hi : i ∉ T) :
    bMinRes A T z i i ≠ 0 :=
  minorResEntry_self_ne_zero hA hz.ne' hi

/-- **Ward identity for `bMinRes`**: `∑ j, ‖G^{(T)}_{ij}‖² = Im (G^{(T)}_{ii}) / Im z`. -/
theorem sum_norm_minorRes_sq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    ∑ j : Fin N, ‖bMinRes A T z i j‖ ^ 2 = (bMinRes A T z i i).im / z.im :=
  sum_norm_minorResEntry_sq_row hA hz.ne' T i

/-- Spectral-parameter Lipschitz bound for `bMinRes`. -/
theorem norm_minorRes_sub_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (i j : Fin N) :
    ‖bMinRes A T z i j - bMinRes A T w i j‖ ≤ ‖z - w‖ / (z.im * w.im) := by
  calc ‖bMinRes A T z i j - bMinRes A T w i j‖
      ≤ |z.im|⁻¹ * ‖z - w‖ * |w.im|⁻¹ :=
        norm_minorResEntry_sub_parameter_le hA hz.ne' hw.ne' T i j
    _ = ‖z - w‖ / (z.im * w.im) := by
        rw [abs_of_pos hz, abs_of_pos hw]; ring

/-- **Rank-one minor update identity**:
`G^{(T)}_{ij} = G^{(insert k T)}_{ij} + G^{(T)}_{ik} G^{(T)}_{kj} / G^{(T)}_{kk}`. -/
theorem minorRes_update {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {k i j : Fin N}
    (hk : k ∉ T) (hi : i ∉ insert k T) (hj : j ∉ insert k T) :
    bMinRes A T z i j = bMinRes A (insert k T) z i j +
      bMinRes A T z i k * bMinRes A T z k j / bMinRes A T z k k :=
  minorResEntry_insert hA hz.ne' hk hi hj

/-- **Inverse-diagonal minor update identity**:
rank-one update for inverse diagonal entries `(G^{(T)}_{ii})⁻¹`. -/
theorem inv_minorRes_self_update {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {k i : Fin N}
    (hk : k ∉ T) (hi : i ∉ insert k T) :
    (bMinRes A T z i i)⁻¹ = (bMinRes A (insert k T) z i i)⁻¹ -
      bMinRes A T z i k * bMinRes A T z k i /
        (bMinRes A T z k k * bMinRes A T z i i * bMinRes A (insert k T) z i i) := by
  have h := inv_minorResEntry_self_insert hA hz.ne' hk hi
  simp only [bMinRes] at h ⊢
  rw [show minorResEntry A z T k k * minorResEntry A z T i i *
      minorResEntry A z (insert k T) i i =
      minorResEntry A z T i i * minorResEntry A z (insert k T) i i *
      minorResEntry A z T k k by ring]
  linear_combination h

/-- **Diagonal Schur complement for `bMinRes`**:
diagonal Schur expansion for `(G^{(T)}_{ii})⁻¹` via `G^{(insert i T)}`. -/
theorem inv_minorRes_self_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {i : Fin N} (hi : i ∉ T) :
    (bMinRes A T z i i)⁻¹ = A i i - z -
      ∑ a ∈ Finset.univ.filter (fun x : Fin N ↦ x ∉ insert i T),
        ∑ b ∈ Finset.univ.filter (fun x : Fin N ↦ x ∉ insert i T),
          A i a * bMinRes A (insert i T) z a b * A b i := by
  dsimp only [bMinRes]
  rw [inv_minorResEntry_self hA hz.ne' hi]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hstar : star (A a i) = A i a := by simpa using hA.apply i a
  rw [hstar]

/-- **Off-diagonal Schur complement for `bMinRes`**:
off-diagonal Schur complement expressing `G^{(T)}_{ij}` via `G^{(T ∪ {i,j})}`. -/
theorem minorRes_offDiag_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {i j : Fin N}
    (hi : i ∉ T) (hj : j ∉ T) (hij : i ≠ j) :
    bMinRes A T z i j = -bMinRes A T z i i * bMinRes A (insert i T) z j j *
      (A i j -
        ∑ a ∈ Finset.univ.filter (fun x : Fin N ↦ x ∉ insert j (insert i T)),
          ∑ b ∈ Finset.univ.filter (fun x : Fin N ↦ x ∉ insert j (insert i T)),
            A i a * bMinRes A (insert j (insert i T)) z a b * A b j) :=
  minorResEntry_offDiag_schur hA hz.ne' hi hj hij

/-- Cauchy trace interlacing for `bMinRes`:
deleting one index shifts the trace by `≤ z.im⁻¹`. -/
theorem norm_minorRes_trace_sub_insert_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {k : Fin N}
    (hk : k ∉ T) :
    ‖(∑ a : Fin N, bMinRes A T z a a) - ∑ a : Fin N, bMinRes A (insert k T) z a a‖ ≤
      z.im⁻¹ :=
  norm_sum_minorResEntry_sub_insert_le hA hz T hk

/-- Deterministic minor stability: entrywise bounds on `(A - z • 1)⁻¹` propagate
automatically to all `bMinRes A T z` with `T.card ≤ r`. -/
theorem minorRes_bound_of_empty {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) {r : ℕ} (hr : 1 ≤ r) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB_le : 8 * (r : ℝ) * B ≤ 1)
    (hdiag : ∀ i : Fin N,
      ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        (8 * (‖z‖ + 1))⁻¹)
    (hoff : ∀ i j : Fin N, i ≠ j → ‖(A - z • 1)⁻¹ i j‖ ≤ B / (‖z‖ + 1) ^ 2) :
    ∀ T : Finset (Fin N), T.card ≤ r →
      (∀ i : Fin N, i ∉ T →
        ‖bMinRes A T z i i - resolventTransform (semicircleReal 0 1) z‖ ≤
          (1 + (T.card : ℝ) / r) / (8 * (‖z‖ + 1))) ∧
      (∀ i : Fin N, i ∉ T → ‖(bMinRes A T z i i)⁻¹‖ ≤ 2 * (‖z‖ + 1)) ∧
      (∀ i j : Fin N, i ∉ T → j ∉ T → i ≠ j →
        ‖bMinRes A T z i j‖ ≤ (1 + (T.card : ℝ) / r) * B / (‖z‖ + 1) ^ 2) := by
  set m := resolventTransform (semicircleReal 0 1) z
  set R : ℝ := ‖z‖ + 1
  have hR_ge1 : (1 : ℝ) ≤ R := by linarith [norm_nonneg z]
  have hR_pos : (0 : ℝ) < R := by linarith
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hm_ge : R⁻¹ ≤ ‖m‖ :=
    inv_norm_add_one_le_norm_resolventTransform_semicircleReal_zero_one hz
  -- Helper: diagonal error ≤ (4 R)⁻¹ implies ‖G_{ii}⁻¹‖ ≤ 2 R.
  have hinv_of_diag : ∀ T : Finset (Fin N), ∀ i : Fin N, i ∉ T →
      ‖bMinRes A T z i i - m‖ ≤ (4 * R)⁻¹ →
        ‖(bMinRes A T z i i)⁻¹‖ ≤ 2 * R := by
    intro T i hi hd
    have hlow : (2 * R)⁻¹ ≤ ‖bMinRes A T z i i‖ := by
      have htri := norm_sub_norm_le m (bMinRes A T z i i)
      rw [norm_sub_rev] at htri
      have h4 : (4 * R)⁻¹ ≤ R⁻¹ / 2 := by
        rw [inv_eq_one_div, inv_eq_one_div]; field_simp [hR_pos.ne']; linarith
      have h2 : (2 * R)⁻¹ = R⁻¹ / 2 := by field_simp [hR_pos.ne']
      linarith
    rw [norm_inv]
    exact (inv_le_comm₀ (norm_pos_iff.mpr (minorRes_self_ne_zero hA T hz hi))
      (by positivity)).mpr (by simpa [inv_inv] using hlow)
  -- Induct on `T` using `Finset.induction_on`.
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have hd : ∀ i : Fin N, i ∉ (∅ : Finset (Fin N)) →
        ‖bMinRes A ∅ z i i - m‖ ≤
          (1 + ((∅ : Finset (Fin N)).card : ℝ) / r) / (8 * R) := by
      intro i _
      simp only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero, one_div, bMinRes_empty]
      exact hdiag i
    refine ⟨hd, fun i hi ↦ hinv_of_diag ∅ i hi ((hd i hi).trans ?_), fun i j _ _ hij ↦ ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero, one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    · simp only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero, one_mul, bMinRes_empty]
      exact hoff i j hij
  | @insert k T hk ih =>
    intro hcard
    have hT_le : T.card ≤ r := by
      rw [Finset.card_insert_of_notMem hk] at hcard; omega
    have ⟨ih_d, ih_inv, ih_o⟩ := ih hT_le
    have hT_div_le1 : (T.card : ℝ) / r ≤ 1 := (div_le_one hr_pos).mpr (Nat.cast_le.mpr hT_le)
    have hstep : ∀ i j : Fin N, i ∉ insert k T → j ∉ insert k T →
        ‖bMinRes A (insert k T) z i j - bMinRes A T z i j‖ ≤ 8 * B ^ 2 / R ^ 3 := by
      intro i j hi hj
      have hiT : i ∉ T := fun h ↦ hi (Finset.mem_insert_of_mem h)
      have hjT : j ∉ T := fun h ↦ hj (Finset.mem_insert_of_mem h)
      have hik : i ≠ k := fun h ↦ hi (h ▸ Finset.mem_insert_self k T)
      have hjk : j ≠ k := fun h ↦ hj (h ▸ Finset.mem_insert_self k T)
      have hupd := minorRes_update hA T hz hk hi hj
      have hdiff : bMinRes A (insert k T) z i j - bMinRes A T z i j =
          -(bMinRes A T z i k * bMinRes A T z k j * (bMinRes A T z k k)⁻¹) := by
        rw [div_eq_mul_inv] at hupd; linear_combination -hupd
      rw [hdiff, norm_neg, norm_mul, norm_mul]
      have h1 : ‖bMinRes A T z i k‖ ≤ 2 * B / R ^ 2 :=
        (ih_o i k hiT hk hik).trans (by
          gcongr; linarith)
      have h2 : ‖bMinRes A T z k j‖ ≤ 2 * B / R ^ 2 :=
        (ih_o k j hk hjT hjk.symm).trans (by
          gcongr; linarith)
      have h3 : ‖(bMinRes A T z k k)⁻¹‖ ≤ 2 * R := ih_inv k hk
      calc ‖bMinRes A T z i k‖ * ‖bMinRes A T z k j‖ * ‖(bMinRes A T z k k)⁻¹‖
          ≤ (2 * B / R ^ 2) * (2 * B / R ^ 2) * (2 * R) :=
            mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3
              (norm_nonneg _) (by positivity)
        _ = 8 * B ^ 2 / R ^ 3 := by field_simp [hR_pos.ne']; ring
    have h8B_le1 : 8 * B ≤ 1 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    have hstep_d : 8 * B ^ 2 / R ^ 3 ≤ (1 / (r : ℝ)) / (8 * R) := by
      have hRsq : (1 : ℝ) ≤ R ^ 2 := by nlinarith
      have hBsq : 64 * (r : ℝ) * B ^ 2 ≤ 1 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 8 * B ^ 2 * (8 * R) = 64 * B ^ 2 * R := by ring
      have h2 : 1 / (r : ℝ) * R ^ 3 = (R ^ 2 / (r : ℝ)) * R := by ring
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_right ?_ hR_pos.le
      rw [le_div_iff₀ hr_pos]
      nlinarith
    have hstep_o : 8 * B ^ 2 / R ^ 3 ≤ (1 / (r : ℝ)) * B / R ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 8 * B ^ 2 * R ^ 2 = (8 * B * B) * R ^ 2 := by ring
      have h2 : 1 / (r : ℝ) * B * R ^ 3 = (B * R / (r : ℝ)) * R ^ 2 := by ring
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg R)
      rw [le_div_iff₀ hr_pos]
      nlinarith
    have hcard_eq : ((insert k T).card : ℝ) / r = (T.card : ℝ) / r + 1 / r := by
      rw [Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one, add_div]
    have hd_new : ∀ i : Fin N, i ∉ insert k T →
        ‖bMinRes A (insert k T) z i i - m‖ ≤
          (1 + ((insert k T).card : ℝ) / r) / (8 * R) := by
      intro i hi
      have hiT : i ∉ T := fun h ↦ hi (Finset.mem_insert_of_mem h)
      calc ‖bMinRes A (insert k T) z i i - m‖
          = ‖(bMinRes A (insert k T) z i i - bMinRes A T z i i) +
              (bMinRes A T z i i - m)‖ := by
            ring_nf
        _ ≤ ‖bMinRes A (insert k T) z i i - bMinRes A T z i i‖ +
              ‖bMinRes A T z i i - m‖ :=
            norm_add_le _ _
        _ ≤ 8 * B ^ 2 / R ^ 3 + (1 + (T.card : ℝ) / r) / (8 * R) :=
            add_le_add (hstep i i hi hi) (ih_d i hiT)
        _ ≤ (1 / (r : ℝ)) / (8 * R) + (1 + (T.card : ℝ) / r) / (8 * R) := by gcongr
        _ = (1 + ((insert k T).card : ℝ) / r) / (8 * R) := by rw [hcard_eq]; ring
    refine ⟨hd_new, fun i hi ↦ hinv_of_diag (insert k T) i hi ((hd_new i hi).trans ?_),
      fun i j hi hj hij ↦ ?_⟩
    · have hle2 : 1 + ((insert k T).card : ℝ) / r ≤ 2 := by
        have : ((insert k T).card : ℝ) / r ≤ 1 :=
          (div_le_one hr_pos).mpr (Nat.cast_le.mpr hcard)
        linarith
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · have hiT : i ∉ T := fun h ↦ hi (Finset.mem_insert_of_mem h)
      have hjT : j ∉ T := fun h ↦ hj (Finset.mem_insert_of_mem h)
      calc ‖bMinRes A (insert k T) z i j‖
          = ‖(bMinRes A (insert k T) z i j - bMinRes A T z i j) + bMinRes A T z i j‖ := by
            ring_nf
        _ ≤ ‖bMinRes A (insert k T) z i j - bMinRes A T z i j‖ + ‖bMinRes A T z i j‖ :=
            norm_add_le _ _
        _ ≤ 8 * B ^ 2 / R ^ 3 + (1 + (T.card : ℝ) / r) * B / R ^ 2 :=
            add_le_add (hstep i j hi hj) (ih_o i j hiT hjT hij)
        _ ≤ (1 / (r : ℝ)) * B / R ^ 2 + (1 + (T.card : ℝ) / r) * B / R ^ 2 := by gcongr
        _ = (1 + ((insert k T).card : ℝ) / r) * B / R ^ 2 := by rw [hcard_eq]; ring

end MinorResolvent

/-! ### Product-space row-expectation calculus -/

section RowExpectation

/-- Upper-triangular matrix index type `{p : Fin N × Fin N // p.1 ≤ p.2}`. -/
abbrev BUpIdx (N : ℕ) : Type := {p : Fin N × Fin N // p.1 ≤ p.2}

/-- Canonical Hermitian `N × N` matrix determined by its upper-triangular coordinates `x`. -/
def hermMatrixOfUpper {N : ℕ} (x : BUpIdx N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j ↦
    if h : i ≤ j then
      if i = j then ((x ⟨(i, j), h⟩).re : ℂ) else x ⟨(i, j), h⟩
    else star (x ⟨(j, i), le_of_not_ge h⟩)

/-- Definitional expansion of `ProbabilityTheory.hermMatrixOfUpper`. -/
theorem hermMatrixOfUpper_def {N : ℕ} (x : BUpIdx N → ℂ) (i j : Fin N) :
    hermMatrixOfUpper x i j =
      if h : i ≤ j then
        if i = j then ((x ⟨(i, j), h⟩).re : ℂ) else x ⟨(i, j), h⟩
      else star (x ⟨(j, i), le_of_not_ge h⟩) := (rfl)

/-- `hermMatrixOfUpper x` is pointwise Hermitian for every coordinate array `x`. -/
theorem isHermitian_hermMatrixOfUpper {N : ℕ} (x : BUpIdx N → ℂ) :
    (hermMatrixOfUpper x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, hermMatrixOfUpper_def]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle : i ≤ j := hij.le
    have hne : i ≠ j := hij.ne
    have hnot : ¬ j ≤ i := not_le.mpr hij
    simp [hle, hne, hnot]
  · simp
  · have hle : j ≤ i := hji.le
    have hne : j ≠ i := hji.ne
    have hnot : ¬ i ≤ j := not_le.mpr hji
    simp [hle, hne, hnot]

/-- Any Hermitian matrix equals `hermMatrixOfUpper` of its upper-triangular coordinates. -/
theorem hermMatrixOfUpper_eq_of_isHermitian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    hermMatrixOfUpper (fun p : BUpIdx N ↦ A p.val.1 p.val.2) = A := by
  ext i j
  rw [hermMatrixOfUpper_def]
  split_ifs with h1 h2
  · subst h2
    have him : (A i i).im = 0 := by simpa [Complex.conj_eq_iff_im] using hA.apply i i
    exact Complex.ext rfl (by simp [him])
  · rfl
  · simpa using hA.apply i j

/-- Each entry of `hermMatrixOfUpper x` is continuous in `x`. -/
@[fun_prop] theorem continuous_hermMatrixOfUpper_apply {N : ℕ} (i j : Fin N) :
    Continuous (fun x : BUpIdx N → ℂ ↦ hermMatrixOfUpper x i j) := by
  simp only [hermMatrixOfUpper_def]
  split_ifs <;> fun_prop

/-- Upper-triangular indices incident to row/column `i`. -/
def rowSet {N : ℕ} (i : Fin N) : Finset (BUpIdx N) :=
  Finset.univ.filter fun p : BUpIdx N ↦ p.val.1 = i ∨ p.val.2 = i

/-- Definitional expansion of `ProbabilityTheory.rowSet`. -/
theorem rowSet_def {N : ℕ} (i : Fin N) :
    rowSet i = Finset.univ.filter fun p : BUpIdx N ↦ p.val.1 = i ∨ p.val.2 = i := (rfl)

/-- Replace row/column `i` of `x` by row/column `i` of `y`. -/
def mergeRow {N : ℕ} (i : Fin N) (x y : BUpIdx N → ℂ) : BUpIdx N → ℂ :=
  fun p ↦ if p ∈ rowSet i then y p else x p

/-- Definitional expansion of `ProbabilityTheory.mergeRow`. -/
theorem mergeRow_def {N : ℕ} (i : Fin N) (x y : BUpIdx N → ℂ) (p : BUpIdx N) :
    mergeRow i x y p = if p ∈ rowSet i then y p else x p := (rfl)

/-- `mergeRow i` is continuous in `(x, y)`. -/
@[fun_prop] theorem continuous_mergeRow {N : ℕ} (i : Fin N) :
    Continuous (fun z : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦ mergeRow i z.1 z.2) := by
  refine continuous_pi fun p ↦ ?_
  simp only [mergeRow_def]
  split_ifs <;> fun_prop

/-- `mergeRow i` preserves `bMinRes` whenever `i ∈ T`. -/
theorem minorRes_hermMatrixOfUpper_mergeRow_of_mem {N : ℕ} (T : Finset (Fin N)) (z : ℂ)
    {i : Fin N} (hi : i ∈ T) (x y : BUpIdx N → ℂ) :
    bMinRes (hermMatrixOfUpper (mergeRow i x y)) T z =
      bMinRes (hermMatrixOfUpper x) T z := by
  refine minorRes_congr_outside T z fun a b ha hb ↦ ?_
  have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
  have hbi : b ≠ i := fun h ↦ hb (h ▸ hi)
  rw [hermMatrixOfUpper_def, hermMatrixOfUpper_def]
  by_cases h1 : a ≤ b
  · by_cases h2 : a = b
    · subst h2; simp [mergeRow_def, rowSet_def, hbi]
    · simp [h1, h2, mergeRow_def, rowSet_def, hai, hbi]
  · simp [h1, mergeRow_def, rowSet_def, hai, hbi]

/-- `mergeRow i` is measure-preserving from `ν × ν` to `ν = Measure.pi μ`. -/
theorem measurePreserving_mergeRow {N : ℕ} (μ : BUpIdx N → Measure ℂ)
    [∀ p, IsProbabilityMeasure (μ p)] (i : Fin N) :
    MeasurePreserving (fun z : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦ mergeRow i z.1 z.2)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  refine ⟨(continuous_mergeRow i).measurable, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (continuous_mergeRow i).measurable (MeasurableSet.univ_pi hs)]
  let s_off : BUpIdx N → Set ℂ := fun p ↦ if p ∈ rowSet i then Set.univ else s p
  let s_row : BUpIdx N → Set ℂ := fun p ↦ if p ∈ rowSet i then s p else Set.univ
  have hpre : (fun z : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦ mergeRow i z.1 z.2) ⁻¹'
      Set.univ.pi s = Set.univ.pi s_off ×ˢ Set.univ.pi s_row := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      mergeRow_def, s_off, s_row]
    constructor
    · intro h
      refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
      · by_cases hp : p ∈ rowSet i
        · simp [hp]
        · simpa [hp] using h p
      · by_cases hp : p ∈ rowSet i
        · simpa [hp] using h p
        · simp [hp]
    · rintro ⟨h1, h2⟩ p
      by_cases hp : p ∈ rowSet i
      · simpa [hp] using h2 p
      · simpa [hp] using h1 p
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  by_cases hp : p ∈ rowSet i
  · simp [s_off, s_row, hp]
  · simp [s_off, s_row, hp]

/-- Row-`i` conditional expectation `E_i f(x) = ∫ y, f (mergeRow i x y) ∂ν`. -/
def condRowExp {N : ℕ} (ν : Measure (BUpIdx N → ℂ)) (i : Fin N)
    (f : (BUpIdx N → ℂ) → ℂ) (x : BUpIdx N → ℂ) : ℂ :=
  ∫ y, f (mergeRow i x y) ∂ν

/-- Definitional expansion of `ProbabilityTheory.condRowExp`. -/
theorem condRowExp_def {N : ℕ} (ν : Measure (BUpIdx N → ℂ)) (i : Fin N)
    (f : (BUpIdx N → ℂ) → ℂ) (x : BUpIdx N → ℂ) :
    condRowExp ν i f x = ∫ y, f (mergeRow i x y) ∂ν := (rfl)

/-- Row-`i` fluctuation operator `Q_i f(x) = f x - E_i f(x)`. -/
def fluctOp {N : ℕ} (ν : Measure (BUpIdx N → ℂ)) (i : Fin N)
    (f : (BUpIdx N → ℂ) → ℂ) (x : BUpIdx N → ℂ) : ℂ :=
  f x - condRowExp ν i f x

/-- Definitional expansion of `ProbabilityTheory.fluctOp`. -/
theorem fluctOp_def {N : ℕ} (ν : Measure (BUpIdx N → ℂ)) (i : Fin N)
    (f : (BUpIdx N → ℂ) → ℂ) (x : BUpIdx N → ℂ) :
    fluctOp ν i f x = f x - condRowExp ν i f x := (rfl)

/-- Predicates asserting a function does not depend on row/column `k`. -/
def IndepOfRow {N : ℕ} (k : Fin N) (f : (BUpIdx N → ℂ) → ℂ) : Prop :=
  ∀ x y : BUpIdx N → ℂ, f (mergeRow k x y) = f x

/-- Definitional expansion of `ProbabilityTheory.IndepOfRow`. -/
theorem indepOfRow_def {N : ℕ} (k : Fin N) (f : (BUpIdx N → ℂ) → ℂ) :
    IndepOfRow k f ↔ ∀ x y : BUpIdx N → ℂ, f (mergeRow k x y) = f x := Iff.rfl

/-- `condRowExp` preserves independence from any row `k`. -/
theorem indepOfRow_condRowExp {N : ℕ} (ν : Measure (BUpIdx N → ℂ)) (i k : Fin N)
    {f : (BUpIdx N → ℂ) → ℂ} (hf : IndepOfRow k f) :
    IndepOfRow k (condRowExp ν i f) := by
  intro x w
  simp only [condRowExp_def]
  refine integral_congr_ae (ae_of_all ν fun y ↦ ?_)
  have hmerge : mergeRow i (mergeRow k x w) y = mergeRow k (mergeRow i x y) (mergeRow i w y) := by
    ext p
    simp only [mergeRow_def]
    by_cases hi : p ∈ rowSet i <;> by_cases hk : p ∈ rowSet k <;> simp [hi, hk]
  dsimp only
  rw [hmerge, hf]

/-- `fluctOp` preserves independence from any row `k`. -/
theorem indepOfRow_fluctOp {N : ℕ} (ν : Measure (BUpIdx N → ℂ)) (i k : Fin N)
    {f : (BUpIdx N → ℂ) → ℂ} (hf : IndepOfRow k f) :
    IndepOfRow k (fluctOp ν i f) := fun x w ↦ by
  simp only [fluctOp_def, hf x w, indepOfRow_condRowExp ν i k hf x w]

/-- `fluctOp ν i f` is orthogonal to every function independent of row `i`. -/
theorem integral_mul_fluctOp_eq_zero {N : ℕ} (μ : BUpIdx N → Measure ℂ)
    [∀ p, IsProbabilityMeasure (μ p)] (i : Fin N)
    {f g : (BUpIdx N → ℂ) → ℂ} (hg : IndepOfRow i g)
    (hprod : Integrable (fun z : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦
      g z.1 * f (mergeRow i z.1 z.2)) ((Measure.pi μ).prod (Measure.pi μ)))
    (hfg : Integrable (fun x ↦ g x * f x) (Measure.pi μ)) :
    ∫ x, g x * fluctOp (Measure.pi μ) i f x ∂(Measure.pi μ) = 0 := by
  set ν := Measure.pi μ
  have hmp := measurePreserving_mergeRow μ i
  have hcond_int : Integrable (fun x ↦ g x * condRowExp ν i f x) ν := by
    have h1 := hprod.integral_prod_left
    exact h1.congr (ae_of_all ν fun x ↦ by simp [condRowExp_def, integral_const_mul])
  have hswap : ∫ x, g x * condRowExp ν i f x ∂ν = ∫ x, g x * f x ∂ν := by
    calc ∫ x, g x * condRowExp ν i f x ∂ν
        = ∫ x, ∫ y, g x * f (mergeRow i x y) ∂ν ∂ν := by
          refine integral_congr_ae (ae_of_all ν fun x ↦ ?_)
          dsimp only
          rw [condRowExp_def, integral_const_mul]
      _ = ∫ z, g z.1 * f (mergeRow i z.1 z.2) ∂(ν.prod ν) := (integral_prod _ hprod).symm
      _ = ∫ z, g (mergeRow i z.1 z.2) * f (mergeRow i z.1 z.2) ∂(ν.prod ν) := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          rw [hg z.1 z.2]
      _ = ∫ x, g x * f x ∂((ν.prod ν).map (fun z ↦ mergeRow i z.1 z.2)) :=
          (integral_map hmp.measurable.aemeasurable
            (by rw [hmp.map_eq]; exact hfg.aestronglyMeasurable)).symm
      _ = ∫ x, g x * f x ∂ν := by rw [hmp.map_eq]
  calc ∫ x, g x * fluctOp ν i f x ∂ν
      = ∫ x, (g x * f x - g x * condRowExp ν i f x) ∂ν := by
        refine integral_congr_ae (ae_of_all ν fun x ↦ by simp [fluctOp_def, mul_sub])
    _ = (∫ x, g x * f x ∂ν) - ∫ x, g x * condRowExp ν i f x ∂ν :=
        integral_sub hfg hcond_int
    _ = 0 := by rw [hswap, sub_self]

/-- `L^p` contraction of `condRowExp`: `∫ ‖E_i f‖^p ≤ ∫ ‖f‖^p` for `1 ≤ p`. -/
theorem integral_norm_condRowExp_pow_le {N : ℕ} (μ : BUpIdx N → Measure ℂ)
    [∀ p, IsProbabilityMeasure (μ p)] (i : Fin N) {p : ℕ} (hp : 1 ≤ p)
    {f : (BUpIdx N → ℂ) → ℂ} (hfm : AEMeasurable f (Measure.pi μ))
    (hint : Integrable (fun x ↦ ‖f x‖ ^ p) (Measure.pi μ)) :
    ∫ x, ‖condRowExp (Measure.pi μ) i f x‖ ^ p ∂(Measure.pi μ) ≤
      ∫ x, ‖f x‖ ^ p ∂(Measure.pi μ) := by
  set ν := Measure.pi μ
  have hmp := measurePreserving_mergeRow μ i
  have hprod_pow : Integrable (fun z : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦
      ‖f (mergeRow i z.1 z.2)‖ ^ p) (ν.prod ν) :=
    hmp.integrable_comp_of_integrable hint
  have hprod_norm : Integrable (fun z : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦
      ‖f (mergeRow i z.1 z.2)‖) (ν.prod ν) := by
    refine Integrable.mono' (hprod_pow.add (integrable_const (1 : ℝ)))
      (hfm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).norm.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    dsimp only [Pi.add_apply]
    rcases le_total ‖f (mergeRow i z.1 z.2)‖ 1 with h1 | h1
    · linarith [pow_nonneg (norm_nonneg (f (mergeRow i z.1 z.2))) p]
    · have : ‖f (mergeRow i z.1 z.2)‖ ≤ ‖f (mergeRow i z.1 z.2)‖ ^ p :=
        le_self_pow₀ h1 (by omega)
      linarith
  have hae_int : ∀ᵐ x ∂ν, Integrable (fun y ↦ ‖f (mergeRow i x y)‖ ^ p) ν ∧
      Integrable (fun y ↦ ‖f (mergeRow i x y)‖) ν :=
    (hprod_pow.prod_right_ae).and (hprod_norm.prod_right_ae)
  have hpt : (fun x ↦ ‖condRowExp ν i f x‖ ^ p) ≤ᵐ[ν]
      fun x ↦ ∫ y, ‖f (mergeRow i x y)‖ ^ p ∂ν := by
    filter_upwards [hae_int] with x ⟨hxp, hx1⟩
    have hnorm : ‖condRowExp ν i f x‖ ≤ ∫ y, ‖f (mergeRow i x y)‖ ∂ν :=
      norm_integral_le_integral_norm _
    have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) := convexOn_pow p
    have hjens : (∫ y, ‖f (mergeRow i x y)‖ ∂ν) ^ p ≤
        ∫ y, ‖f (mergeRow i x y)‖ ^ p ∂ν :=
      hconv.map_integral_le (continuous_pow p).continuousOn isClosed_Ici
        (ae_of_all ν fun _ ↦ norm_nonneg _) hx1 hxp
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm p).trans hjens
  have hcond_meas : AEStronglyMeasurable (fun x ↦ ‖condRowExp ν i f x‖ ^ p) ν := by
    have h1 : AEStronglyMeasurable (condRowExp ν i f) ν :=
      (hfm.comp_quasiMeasurePreserving
        hmp.quasiMeasurePreserving).aestronglyMeasurable.integral_prod_right'
    exact h1.norm.pow p
  have hcond_int : Integrable (fun x ↦ ‖condRowExp ν i f x‖ ^ p) ν :=
    Integrable.mono' hprod_pow.integral_prod_left hcond_meas
      (hpt.mono fun x hx ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hx)
  calc ∫ x, ‖condRowExp ν i f x‖ ^ p ∂ν
      ≤ ∫ x, ∫ y, ‖f (mergeRow i x y)‖ ^ p ∂ν ∂ν :=
        integral_mono_ae hcond_int hprod_pow.integral_prod_left hpt
    _ = ∫ z, ‖f (mergeRow i z.1 z.2)‖ ^ p ∂(ν.prod ν) := (integral_prod _ hprod_pow).symm
    _ = ∫ x, ‖f x‖ ^ p ∂((ν.prod ν).map (fun z ↦ mergeRow i z.1 z.2)) :=
        (integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hint.aestronglyMeasurable)).symm
    _ = ∫ x, ‖f x‖ ^ p ∂ν := by rw [hmp.map_eq]

/-- `L^p` bound for `fluctOp`: `∫ ‖Q_i f‖^p ≤ 2^p * ∫ ‖f‖^p` for `1 ≤ p`. -/
theorem integral_norm_fluctOp_pow_le {N : ℕ} (μ : BUpIdx N → Measure ℂ)
    [∀ p, IsProbabilityMeasure (μ p)] (i : Fin N) {p : ℕ} (hp : 1 ≤ p)
    {f : (BUpIdx N → ℂ) → ℂ} (hfm : AEMeasurable f (Measure.pi μ))
    (hint : Integrable (fun x ↦ ‖f x‖ ^ p) (Measure.pi μ)) :
    ∫ x, ‖fluctOp (Measure.pi μ) i f x‖ ^ p ∂(Measure.pi μ) ≤
      (2 : ℝ) ^ p * ∫ x, ‖f x‖ ^ p ∂(Measure.pi μ) := by
  set ν := Measure.pi μ
  have hmp := measurePreserving_mergeRow μ i
  have hcond_pow := integral_norm_condRowExp_pow_le μ i hp hfm hint
  have hprod_pow : Integrable (fun z : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦
      ‖f (mergeRow i z.1 z.2)‖ ^ p) (ν.prod ν) :=
    hmp.integrable_comp_of_integrable hint
  have hcond_meas : AEStronglyMeasurable (condRowExp ν i f) ν :=
    (hfm.comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving).aestronglyMeasurable.integral_prod_right'
  have hcond_int : Integrable (fun x ↦ ‖condRowExp ν i f x‖ ^ p) ν := by
    have hpt : (fun x ↦ ‖condRowExp ν i f x‖ ^ p) ≤ᵐ[ν]
        fun x ↦ ∫ y, ‖f (mergeRow i x y)‖ ^ p ∂ν := by
      have hprod_norm : Integrable (fun z : (BUpIdx N → ℂ) × (BUpIdx N → ℂ) ↦
          ‖f (mergeRow i z.1 z.2)‖) (ν.prod ν) := by
        refine Integrable.mono' (hprod_pow.add (integrable_const (1 : ℝ)))
          (hfm.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).norm.aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        dsimp only [Pi.add_apply]
        rcases le_total ‖f (mergeRow i z.1 z.2)‖ 1 with h1 | h1
        · linarith [pow_nonneg (norm_nonneg (f (mergeRow i z.1 z.2))) p]
        · linarith [le_self_pow₀ h1 (by omega : p ≠ 0)]
      filter_upwards [hprod_pow.prod_right_ae, hprod_norm.prod_right_ae] with x hxp hx1
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) p).trans
        ((convexOn_pow p).map_integral_le (continuous_pow p).continuousOn isClosed_Ici
          (ae_of_all ν fun _ ↦ norm_nonneg _) hx1 hxp)
    exact Integrable.mono' hprod_pow.integral_prod_left (hcond_meas.norm.pow p)
      (hpt.mono fun x hx ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hx)
  have hpt_add : ∀ x, ‖fluctOp ν i f x‖ ^ p ≤
      (2 : ℝ) ^ (p - 1) * (‖f x‖ ^ p + ‖condRowExp ν i f x‖ ^ p) := fun x ↦ by
    have htri : ‖fluctOp ν i f x‖ ≤ ‖f x‖ + ‖condRowExp ν i f x‖ := by
      rw [fluctOp_def]; exact norm_sub_le _ _
    have hconv : ((‖f x‖ + ‖condRowExp ν i f x‖) / 2) ^ p ≤
        (‖f x‖ ^ p + ‖condRowExp ν i f x‖ ^ p) / 2 := by
      have hc := (convexOn_pow p).2 (Set.mem_Ici.mpr (norm_nonneg (f x)))
        (Set.mem_Ici.mpr (norm_nonneg (condRowExp ν i f x)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [smul_eq_mul, div_eq_inv_mul, one_div, mul_add, mul_one] using hc
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri p
    rw [div_pow] at hconv
    have h2p : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) * 2 := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
    have hmul := mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ p)
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ p ≠ 0)] at hmul
    have hrhs : (2 : ℝ) ^ p * ((‖f x‖ ^ p + ‖condRowExp ν i f x‖ ^ p) / 2) =
        (2 : ℝ) ^ (p - 1) * (‖f x‖ ^ p + ‖condRowExp ν i f x‖ ^ p) := by
      rw [h2p]; ring
    linarith
  have hfluct_int : Integrable (fun x ↦ ‖fluctOp ν i f x‖ ^ p) ν :=
    Integrable.mono' ((hint.add hcond_int).const_mul ((2 : ℝ) ^ (p - 1)))
      ((hfm.aestronglyMeasurable.sub hcond_meas).norm.pow p)
      (ae_of_all ν fun x ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt_add x)
  calc ∫ x, ‖fluctOp ν i f x‖ ^ p ∂ν
      ≤ ∫ x, (2 : ℝ) ^ (p - 1) * (‖f x‖ ^ p + ‖condRowExp ν i f x‖ ^ p) ∂ν :=
        integral_mono hfluct_int ((hint.add hcond_int).const_mul _) hpt_add
    _ = (2 : ℝ) ^ (p - 1) *
          ((∫ x, ‖f x‖ ^ p ∂ν) + ∫ x, ‖condRowExp ν i f x‖ ^ p ∂ν) := by
        rw [integral_const_mul, integral_add hint hcond_int]
    _ ≤ (2 : ℝ) ^ (p - 1) * ((∫ x, ‖f x‖ ^ p ∂ν) + ∫ x, ‖f x‖ ^ p ∂ν) := by
        gcongr
    _ = (2 : ℝ) ^ p * ∫ x, ‖f x‖ ^ p ∂ν := by
        have h2p : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) * 2 := by
          conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
        rw [h2p]; ring

/-- Continuity of `x ↦ bMinRes (hermMatrixOfUpper x) T z i j` for `0 < z.im`. -/
theorem continuous_minorRes_hermMatrixOfUpper_apply {N : ℕ} (T : Finset (Fin N)) {z : ℂ}
    (hz : 0 < z.im) (i j : Fin N) :
    Continuous (fun x : BUpIdx N → ℂ ↦ bMinRes (hermMatrixOfUpper x) T z i j) :=
  continuous_minorResEntry isHermitian_hermMatrixOfUpper
    (fun a b ↦ continuous_hermMatrixOfUpper_apply a b) hz.ne' T i j

/-- Deterministic upper bound on `‖(bMinRes A T z i i)⁻¹‖` for Hermitian `A`
with `0 < z.im`. -/
theorem norm_inv_minorRes_self_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {i : Fin N} (hi : i ∉ T) :
    ‖(bMinRes A T z i i)⁻¹‖ ≤
      ‖A i i‖ + ‖z‖ + z.im⁻¹ * ∑ a : Fin N, ‖A a i‖ ^ 2 :=
  norm_inv_minorResEntry_self_le hA hz hi

end RowExpectation

end ProbabilityTheory
