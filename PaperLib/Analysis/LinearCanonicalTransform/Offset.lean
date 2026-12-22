/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LinearCanonicalTransform.OneDim
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import Mathlib.Analysis.Fourier.Inversion

/-!
# One-Dimensional Offset Linear Canonical Transform

This module develops the one-dimensional complex Offset Linear Canonical Transform (OLCT) on
Schwartz space `𝓢(ℝ, ℂ)`, `L¹(ℝ, ℂ)`, and `Lp ℂ 2 (volume : Measure ℝ)`, extending
`PaperLib.Analysis.LinearCanonicalTransform.OneDim` by affine time-shift and frequency-modulation
parameters `(p, q) ∈ ℝ²`.

For a unimodular matrix `M : SL(2, ℝ)` with entries `A = M 0 0`, `B = M 0 1 ≠ 0`, `C = M 1 0`,
`D = M 1 1` and offsets `p, q : ℝ`, the OLCT kernel

`olctKernel1D M p q t w =`
`(i 2π B)^{-1/2} exp((i / (2B)) * (A t² - 2 t (w - p) - 2 w (Dp - Bq) + D (w² + p²)))`

satisfies `olctKernel1D M p q t w = exp(i q w) * lctKernel1D M t (w - p)`,
identifying the OLCT as a modulated translate of the underlying LCT:
`olct1D M p q = modulate q ∘ translate p ∘ lct1D M`.

## Main declarations

* `MeasureTheory.offsetConj`, `MeasureTheory.offsetInvP`, `MeasureTheory.offsetInvQ`,
  `MeasureTheory.offsetInvPhase`: affine-symplectic conjugation matrix `(A, -B, -C, D)` and
  semidirect-product inverse parameters `(Bq - Dp, Cp - Aq)` with constant inverse phase defect
  `(A B q² - 2 A D p q + C D p²) / 2`.
* `MeasureTheory.olctKernel1D`, `MeasureTheory.olctKernel1D_eq_exp`,
  `MeasureTheory.norm_olctKernel1D`, `MeasureTheory.star_olctKernel1D`,
  `MeasureTheory.olctKernel1D_inv`: the 1D OLCT kernel, expanded exponential form, constant
  modulus bound, conjugate-kernel identity, and inverse-parameter phase relation.
* `MeasureTheory.translateCLE`, `MeasureTheory.translateLIE`, `MeasureTheory.coeFn_translateLIE`,
  `MeasureTheory.modulateCLE`, `MeasureTheory.modulateLIE`, `MeasureTheory.coeFn_modulateLIE`:
  unitary translation and frequency modulation equivalences on `𝓢(ℝ, ℂ)` and `Lp ℂ 2 volume`.
* `MeasureTheory.olct1DSchwartzEquiv`, `MeasureTheory.olct1DSchwartz`,
  `MeasureTheory.olct1DLIE`, `MeasureTheory.olct1D`: 1D OLCT operators on `𝓢(ℝ, ℂ)`,
  `Lp ℂ 2 volume`, and `L¹(ℝ, ℂ)`.
* `MeasureTheory.olct1DSchwartz_apply_of_ne_zero`, `MeasureTheory.coeFn_olct1DLIE_toLp`,
  `MeasureTheory.memLp_olct1D_two`, `MeasureTheory.eLpNorm_olct1D_two`,
  `MeasureTheory.integral_star_mul_olct1D`, `MeasureTheory.olct1D_inv_ae`,
  `MeasureTheory.olct1D_inv_of_continuous`: integral formulas, `L¹ ∩ L²` agreement, Plancherel
  isometry, Parseval inner-product preservation, and conjugate-kernel / phase-compensated inversion.

## References

* Mohammad Younus Bhat, Aamir Hamid Dar, *Quaternion Offset Linear Canonical Transform in One
  dimensional Setting*, arXiv:2110.15280 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace MatrixGroups NNReal Real Topology

namespace MeasureTheory

/-! ### Affine-symplectic parameter symmetries and 1D OLCT kernel -/

section Kernel

private lemma sl2_det_identity (M : SL(2, ℝ)) : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
  rw [← Matrix.det_fin_two, Matrix.SpecialLinearGroup.det_coe]

/-- Conjugation involution on `SL(2, ℝ)` negating the off-diagonal entries:
`(A, B, C, D) ↦ (A, -B, -C, D)`. -/
def offsetConj (M : SL(2, ℝ)) : SL(2, ℝ) :=
  ⟨Matrix.of ![![M 0 0, -M 0 1], ![-M 1 0, M 1 1]], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, neg_mul, sub_neg_eq_add]
    linarith [sl2_det_identity M]⟩

theorem offsetConj_def (M : SL(2, ℝ)) :
    offsetConj M =
      ⟨Matrix.of ![![M 0 0, -M 0 1], ![-M 1 0, M 1 1]], by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, neg_mul,
          sub_neg_eq_add]
        linarith [sl2_det_identity M]⟩ := by
  rfl

@[simp, grind =]
theorem offsetConj_apply_zero_zero (M : SL(2, ℝ)) : (offsetConj M) 0 0 = M 0 0 := by rfl

@[simp, grind =]
theorem offsetConj_apply_zero_one (M : SL(2, ℝ)) : (offsetConj M) 0 1 = -M 0 1 := by rfl

@[simp, grind =]
theorem offsetConj_apply_one_zero (M : SL(2, ℝ)) : (offsetConj M) 1 0 = -M 1 0 := by rfl

@[simp, grind =]
theorem offsetConj_apply_one_one (M : SL(2, ℝ)) : (offsetConj M) 1 1 = M 1 1 := by rfl

@[simp]
theorem offsetConj_offsetConj (M : SL(2, ℝ)) : offsetConj (offsetConj M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Time-shift parameter `B q - D p` of the affine-symplectic inverse `(M, (p, q))⁻¹`. -/
def offsetInvP (M : SL(2, ℝ)) (p q : ℝ) : ℝ := M 0 1 * q - M 1 1 * p

theorem offsetInvP_def (M : SL(2, ℝ)) (p q : ℝ) :
    offsetInvP M p q = M 0 1 * q - M 1 1 * p := by
  rfl

/-- Frequency-modulation parameter `C p - A q` of the affine-symplectic inverse `(M, (p, q))⁻¹`.
-/
def offsetInvQ (M : SL(2, ℝ)) (p q : ℝ) : ℝ := M 1 0 * p - M 0 0 * q

theorem offsetInvQ_def (M : SL(2, ℝ)) (p q : ℝ) :
    offsetInvQ M p q = M 1 0 * p - M 0 0 * q := by
  rfl

/-- Constant phase defect `(A B q² - 2 A D p q + C D p²) / 2` between `K_{Λ⁻¹}(w, t)` and
`star (K_Λ(t, w))`. -/
def offsetInvPhase (M : SL(2, ℝ)) (p q : ℝ) : ℝ :=
  (M 0 0 * M 0 1 * q ^ 2 - 2 * M 0 0 * M 1 1 * p * q + M 1 0 * M 1 1 * p ^ 2) / 2

theorem offsetInvPhase_def (M : SL(2, ℝ)) (p q : ℝ) :
    offsetInvPhase M p q =
      (M 0 0 * M 0 1 * q ^ 2 - 2 * M 0 0 * M 1 1 * p * q + M 1 0 * M 1 1 * p ^ 2) / 2 := by
  rfl

theorem star_lctPhaseFactor {b : ℝ} (hb : b ≠ 0) :
    star (lctPhaseFactor b) = lctPhaseFactor (-b) := by
  rw [lctPhaseFactor_neg hb, Complex.star_def]
  have hsq : Complex.normSq (lctPhaseFactor b) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_lctPhaseFactor hb, one_pow]
  have h1 : (starRingEnd ℂ) (lctPhaseFactor b) * lctPhaseFactor b = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, hsq, Complex.ofReal_one]
  exact eq_inv_of_mul_eq_one_left h1

theorem star_lctNormConst {b : ℝ} (hb : b ≠ 0) :
    star (lctNormConst b) = lctNormConst (-b) := by
  rw [lctNormConst_eq hb, lctNormConst_eq (neg_ne_zero.mpr hb)]
  simp only [star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal, abs_neg]
  rw [← Complex.star_def, star_lctPhaseFactor hb]
  ring

theorem lctNormConst_ne_zero {b : ℝ} (hb : b ≠ 0) : lctNormConst b ≠ 0 := by
  rw [lctNormConst_eq hb]
  refine mul_ne_zero (mul_ne_zero (lctPhaseFactor_ne_zero hb) ?_) ?_
  · exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr hb) _).ne'
  · exact inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne')

theorem lctNormConst_mul_star {b : ℝ} (hb : b ≠ 0) :
    lctNormConst b * star (lctNormConst b) = (((2 * π * |b| : ℝ)⁻¹ : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_lctNormConst hb,
    inv_pow, Real.sq_sqrt (by positivity), Complex.ofReal_inv]

/-- Kernel of the one-dimensional complex Offset Linear Canonical Transform for `M : SL(2, ℝ)`
with `M 0 1 ≠ 0` and offsets `p, q : ℝ`:
`olctKernel1D M p q t w = exp(i q w) * lctKernel1D M t (w - p)`. -/
def olctKernel1D (M : SL(2, ℝ)) (p q t w : ℝ) : ℂ :=
  Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) * lctKernel1D M t (w - p)

theorem olctKernel1D_def (M : SL(2, ℝ)) (p q t w : ℝ) :
    olctKernel1D M p q t w =
      Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) * lctKernel1D M t (w - p) := by
  rfl

@[simp, grind =]
theorem olctKernel1D_apply (M : SL(2, ℝ)) (p q t w : ℝ) :
    olctKernel1D M p q t w =
      Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) * lctKernel1D M t (w - p) := by
  rfl

/-- Expanded quadratic-exponential formula for `olctKernel1D M p q t w` matching the classical
six-parameter OLCT kernel when `M 0 1 ≠ 0`. -/
theorem olctKernel1D_eq_exp (M : SL(2, ℝ)) (hb : M 0 1 ≠ 0) (p q t w : ℝ) :
    olctKernel1D M p q t w =
      lctNormConst (M 0 1) *
        Complex.exp ((((M 0 0 * t ^ 2 - 2 * t * (w - p) -
          2 * w * (M 1 1 * p - M 0 1 * q) + M 1 1 * (w ^ 2 + p ^ 2)) /
            (2 * M 0 1) : ℝ) : ℂ) * Complex.I) := by
  rw [olctKernel1D_def, lctKernel1D_def]
  have halg : q * w + (M 0 0 * t ^ 2 / (2 * M 0 1) - (w - p) * t / M 0 1 +
      M 1 1 * (w - p) ^ 2 / (2 * M 0 1)) =
      (M 0 0 * t ^ 2 - 2 * t * (w - p) - 2 * w * (M 1 1 * p - M 0 1 * q) +
        M 1 1 * (w ^ 2 + p ^ 2)) / (2 * M 0 1) := by
    field_simp [hb]; ring
  calc Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) *
        (lctNormConst (M 0 1) *
          Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((((w - p) * t / M 0 1 : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((M 1 1 * (w - p) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I))
      = lctNormConst (M 0 1) *
          (Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-((((w - p) * t / M 0 1 : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((M 1 1 * (w - p) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) := by ring
    _ = lctNormConst (M 0 1) *
          Complex.exp ((((q * w + (M 0 0 * t ^ 2 / (2 * M 0 1) - (w - p) * t / M 0 1 +
            M 1 1 * (w - p) ^ 2 / (2 * M 0 1)) : ℝ) : ℂ)) * Complex.I) := by
          simp only [← Complex.exp_add, Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul]
          ring_nf
    _ = _ := by rw [halg]

/-- Constant modulus of the 1D OLCT kernel: `‖olctKernel1D M p q t w‖ = (√(2π |M 0 1|))⁻¹`
for `M 0 1 ≠ 0`. -/
theorem norm_olctKernel1D {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q t w : ℝ) :
    ‖olctKernel1D M p q t w‖ = (Real.sqrt (2 * π * |M 0 1|))⁻¹ := by
  rw [olctKernel1D_eq_exp M hb, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    norm_lctNormConst hb]

@[fun_prop]
theorem continuous_olctKernel1D_fst (M : SL(2, ℝ)) (p q w : ℝ) :
    Continuous (fun t : ℝ ↦ olctKernel1D M p q t w) := by
  simp only [olctKernel1D_def, lctKernel1D_def]
  fun_prop

@[fun_prop]
theorem continuous_olctKernel1D_snd (M : SL(2, ℝ)) (p q t : ℝ) :
    Continuous (fun w : ℝ ↦ olctKernel1D M p q t w) := by
  simp only [olctKernel1D_def, lctKernel1D_def]
  fun_prop

/-- Conjugation symmetry of the 1D OLCT kernel:
`star (olctKernel1D M p q t w) = olctKernel1D (offsetConj M) p (-q) t w`. -/
theorem star_olctKernel1D {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q t w : ℝ) :
    star (olctKernel1D M p q t w) = olctKernel1D (offsetConj M) p (-q) t w := by
  have hb' : (offsetConj M) 0 1 ≠ 0 := by
    rw [offsetConj_apply_zero_one]; exact neg_ne_zero.mpr hb
  rw [olctKernel1D_eq_exp M hb, olctKernel1D_eq_exp (offsetConj M) hb',
    star_mul, mul_comm, star_lctNormConst hb, offsetConj_apply_zero_zero,
    offsetConj_apply_zero_one, offsetConj_apply_one_one]
  congr 1
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul, ← Complex.ofReal_neg]
  congr 2
  field_simp [hb]

/-- Exact relation between the affine-symplectic inverse kernel `olctKernel1D Λ⁻¹ w t` and
`star (olctKernel1D Λ t w)`: they differ precisely by the constant unimodular phase factor
`exp(-i * offsetInvPhase M p q)`. -/
theorem olctKernel1D_inv {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q t w : ℝ) :
    olctKernel1D M⁻¹ (offsetInvP M p q) (offsetInvQ M p q) w t =
      star (olctKernel1D M p q t w) *
        Complex.exp (-(((offsetInvPhase M p q : ℝ) : ℂ) * Complex.I)) := by
  have hb_inv : (M⁻¹ : SL(2, ℝ)) 0 1 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; simpa using neg_ne_zero.mpr hb
  rw [olctKernel1D_eq_exp M⁻¹ hb_inv, star_olctKernel1D hb,
    olctKernel1D_eq_exp (offsetConj M) (by simp [hb])]
  have hM00 : (M⁻¹ : SL(2, ℝ)) 0 0 = M 1 1 := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hM01 : (M⁻¹ : SL(2, ℝ)) 0 1 = -M 0 1 := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
  have hM11 : (M⁻¹ : SL(2, ℝ)) 1 1 = M 0 0 := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp only [hM00, hM01, hM11, offsetConj_apply_zero_zero, offsetConj_apply_zero_one,
    offsetConj_apply_one_one, offsetInvP_def, offsetInvQ_def, offsetInvPhase_def]
  rw [mul_assoc (lctNormConst (-M 0 1)), ← Complex.exp_add]
  congr 2
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := sl2_det_identity M
  have h1 : M 0 0 * (M 0 1 * q - M 1 1 * p) - (-M 0 1) * (M 1 0 * p - M 0 0 * q) = -p := by
    linear_combination -p * hdet
  have h2 : M 0 0 * (M 0 1 * q - M 1 1 * p) ^ 2 - M 1 1 * p ^ 2 =
      M 0 1 * (M 0 0 * M 0 1 * q ^ 2 - 2 * M 0 0 * M 1 1 * p * q + M 1 0 * M 1 1 * p ^ 2) := by
    linear_combination M 1 1 * p ^ 2 * hdet
  have halg : (M 1 1 * w ^ 2 - 2 * w * (t - (M 0 1 * q - M 1 1 * p)) -
      2 * t * (M 0 0 * (M 0 1 * q - M 1 1 * p) - (-M 0 1) * (M 1 0 * p - M 0 0 * q)) +
      M 0 0 * (t ^ 2 + (M 0 1 * q - M 1 1 * p) ^ 2)) / (2 * -M 0 1) =
      (M 0 0 * t ^ 2 - 2 * t * (w - p) - 2 * w * (M 1 1 * p - -M 0 1 * -q) +
        M 1 1 * (w ^ 2 + p ^ 2)) / (2 * -M 0 1) -
      (M 0 0 * M 0 1 * q ^ 2 - 2 * M 0 0 * M 1 1 * p * q + M 1 0 * M 1 1 * p ^ 2) / 2 := by
    rw [h1]
    have hneg_sub : (M 0 0 * t ^ 2 - 2 * t * (w - p) - 2 * w * (M 1 1 * p - -M 0 1 * -q) +
          M 1 1 * (w ^ 2 + p ^ 2)) / (2 * -M 0 1) -
        (M 0 0 * M 0 1 * q ^ 2 - 2 * M 0 0 * M 1 1 * p * q + M 1 0 * M 1 1 * p ^ 2) / 2 =
        (M 0 0 * t ^ 2 - 2 * t * (w - p) - 2 * w * (M 1 1 * p - -M 0 1 * -q) +
          M 1 1 * (w ^ 2 + p ^ 2) +
          M 0 1 * (M 0 0 * M 0 1 * q ^ 2 - 2 * M 0 0 * M 1 1 * p * q + M 1 0 * M 1 1 * p ^ 2)) /
          (2 * -M 0 1) := by
      field_simp [hb]; ring
    rw [hneg_sub, ← h2]
    congr 1; ring
  have hC : (((M 1 1 * w ^ 2 - 2 * w * (t - (M 0 1 * q - M 1 1 * p)) -
      2 * t * (M 0 0 * (M 0 1 * q - M 1 1 * p) - (-M 0 1) * (M 1 0 * p - M 0 0 * q)) +
      M 0 0 * (t ^ 2 + (M 0 1 * q - M 1 1 * p) ^ 2)) / (2 * -M 0 1) : ℝ) : ℂ) * Complex.I =
      (((M 0 0 * t ^ 2 - 2 * t * (w - p) - 2 * w * (M 1 1 * p - -M 0 1 * -q) +
        M 1 1 * (w ^ 2 + p ^ 2)) / (2 * -M 0 1) : ℝ) : ℂ) * Complex.I +
      -(((M 0 0 * M 0 1 * q ^ 2 - 2 * M 0 0 * M 1 1 * p * q + M 1 0 * M 1 1 * p ^ 2) / 2 : ℝ) :
        ℂ) * Complex.I := by
    rw [halg]; push_cast; ring
  simpa only [neg_mul] using hC

end Kernel

/-! ### Translation and frequency modulation on `𝓢(ℝ, ℂ)` and `Lp ℂ 2 volume` -/

section ShiftModulate

/-- Translation `f ↦ (w ↦ f (w - p))` as a continuous linear equivalence on `𝓢(ℝ, ℂ)`. -/
def translateCLE (p : ℝ) : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (SchwartzMap.compSubConstCLM ℂ p)
    (SchwartzMap.compSubConstCLM ℂ (-p))
    (ContinuousLinearMap.ext fun f ↦ by ext w; simp)
    (ContinuousLinearMap.ext fun f ↦ by ext w; simp)

theorem translateCLE_def (p : ℝ) :
    translateCLE p = ContinuousLinearEquiv.ofContinuousLinearMap
      (SchwartzMap.compSubConstCLM ℂ p) (SchwartzMap.compSubConstCLM ℂ (-p))
      (ContinuousLinearMap.ext fun f ↦ by ext w; simp)
      (ContinuousLinearMap.ext fun f ↦ by ext w; simp) := by
  rfl

@[simp, grind =]
theorem translateCLE_apply (p : ℝ) (f : 𝓢(ℝ, ℂ)) (w : ℝ) :
    translateCLE p f w = f (w - p) := by
  rfl

@[simp]
theorem translateCLE_symm (p : ℝ) : (translateCLE p).symm = translateCLE (-p) := by
  ext f w; rfl

theorem eLpNorm_translateCLE (p : ℝ) (f : 𝓢(ℝ, ℂ)) (r : ℝ≥0∞) :
    eLpNorm (translateCLE p f) r volume = eLpNorm f r volume := by
  have hcoe : (⇑(translateCLE p f) : ℝ → ℂ) = fun w ↦ f (w + (-p)) := by
    funext w; rw [translateCLE_apply, ← sub_eq_add_neg]
  rw [hcoe]
  exact eLpNorm_comp_measurePreserving (f.continuous.aestronglyMeasurable)
    (measurePreserving_add_right volume (-p))

/-- Translation `f ↦ (w ↦ f (w - p))` as a unitary linear isometry equivalence on
`Lp ℂ 2 (volume : Measure ℝ)`. -/
def translateLIE (p : ℝ) : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_add_right (volume : Measure ℝ) (-p))
    (measurePreserving_add_right (volume : Measure ℝ) p)
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp))

theorem translateLIE_def (p : ℝ) :
    translateLIE p = Lp.compMeasurePreservingₗᵢEquiv ℂ
      (measurePreserving_add_right (volume : Measure ℝ) (-p))
      (measurePreserving_add_right (volume : Measure ℝ) p)
      (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp)) := by
  rfl

/-- Almost-everywhere formula for `translateLIE p` on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem coeFn_translateLIE (p : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(translateLIE p f) =ᵐ[volume] fun w ↦ f (w - p) := by
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_add_right (volume : Measure ℝ) (-p))
    (measurePreserving_add_right (volume : Measure ℝ) p)
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp)) f] with w hw
  rw [translateLIE_def]
  simpa only [Function.comp_apply, ← sub_eq_add_neg] using hw

@[simp]
theorem translateLIE_toLp (p : ℝ) (f : 𝓢(ℝ, ℂ)) :
    translateLIE p (f.toLp 2) = (translateCLE p f).toLp 2 := by
  apply Lp.ext
  filter_upwards [coeFn_translateLIE p (f.toLp 2),
    (translateCLE p f).coeFn_toLp (p := 2) (by simp) volume,
    (measurePreserving_add_right (volume : Measure ℝ) (-p)).quasiMeasurePreserving.ae_eq_comp
      (f.coeFn_toLp (p := 2) (by simp) volume)] with w h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [← sub_eq_add_neg] at h3
  rw [h1, h2, h3, translateCLE_apply]

@[simp]
theorem translateLIE_symm (p : ℝ) : (translateLIE p).symm = translateLIE (-p) := by
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ
    (measurePreserving_add_right (volume : Measure ℝ) (-p))
    (measurePreserving_add_right (volume : Measure ℝ) p)
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp)) f,
    coeFn_translateLIE (-p) f] with w h1 h2
  rw [translateLIE_def]
  change ((Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_add_right (volume : Measure ℝ) (-p))
    (measurePreserving_add_right (volume : Measure ℝ) p)
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp))).symm f) w = _
  rw [h1, h2, Function.comp_apply, sub_neg_eq_add]

private theorem hasTemperateGrowth_modulate (q : ℝ) :
    (fun w : ℝ ↦ Complex.exp (((q * w : ℝ) : ℂ) * Complex.I)).HasTemperateGrowth := by
  have hlin : (fun w : ℝ ↦ q * w).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const q).mul Function.HasTemperateGrowth.id
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hlin

/-- Frequency modulation `f ↦ (w ↦ exp(i q w) * f w)` as a continuous linear equivalence on
`𝓢(ℝ, ℂ)`. -/
def modulateCLE (q : ℝ) : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (SchwartzMap.smulLeftCLM ℂ (fun w : ℝ ↦ Complex.exp (((q * w : ℝ) : ℂ) * Complex.I)))
    (SchwartzMap.smulLeftCLM ℂ (fun w : ℝ ↦ Complex.exp ((((-q) * w : ℝ) : ℂ) * Complex.I)))
    (ContinuousLinearMap.ext fun f ↦ by
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulate _), smul_eq_mul,
        ← mul_assoc, ← Complex.exp_add]
      rw [show (((q * w : ℝ) : ℂ) * Complex.I) + ((((-q) * w : ℝ) : ℂ) * Complex.I) = 0 by
        push_cast; ring, Complex.exp_zero, one_mul])
    (ContinuousLinearMap.ext fun f ↦ by
      ext w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulate _), smul_eq_mul,
        ← mul_assoc, ← Complex.exp_add]
      rw [show (((-q * w : ℝ) : ℂ) * Complex.I) + (((q * w : ℝ) : ℂ) * Complex.I) = 0 by
        push_cast; ring, Complex.exp_zero, one_mul])

theorem modulateCLE_def (q : ℝ) :
    modulateCLE q = ContinuousLinearEquiv.ofContinuousLinearMap
      (SchwartzMap.smulLeftCLM ℂ (fun w : ℝ ↦ Complex.exp (((q * w : ℝ) : ℂ) * Complex.I)))
      (SchwartzMap.smulLeftCLM ℂ (fun w : ℝ ↦ Complex.exp ((((-q) * w : ℝ) : ℂ) * Complex.I)))
      (ContinuousLinearMap.ext fun f ↦ by
        ext w
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulate _),
          smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
        rw [show (((q * w : ℝ) : ℂ) * Complex.I) + ((((-q) * w : ℝ) : ℂ) * Complex.I) = 0 by
          push_cast; ring, Complex.exp_zero, one_mul])
      (ContinuousLinearMap.ext fun f ↦ by
        ext w
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulate _),
          smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
        rw [show (((-q * w : ℝ) : ℂ) * Complex.I) + (((q * w : ℝ) : ℂ) * Complex.I) = 0 by
          push_cast; ring, Complex.exp_zero, one_mul]) := by
  rfl

@[simp, grind =]
theorem modulateCLE_apply (q : ℝ) (f : 𝓢(ℝ, ℂ)) (w : ℝ) :
    modulateCLE q f w = Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) * f w := by
  simp only [modulateCLE_def, ContinuousLinearEquiv.coe_ofContinuousLinearMap,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_modulate _), smul_eq_mul]

@[simp]
theorem modulateCLE_symm (q : ℝ) : (modulateCLE q).symm = modulateCLE (-q) := by
  ext f w; simp [modulateCLE]

theorem eLpNorm_modulateCLE (q : ℝ) (f : 𝓢(ℝ, ℂ)) (r : ℝ≥0∞) :
    eLpNorm (modulateCLE q f) r volume = eLpNorm f r volume :=
  eLpNorm_congr_norm_ae (modulateCLE q f).continuous.aestronglyMeasurable
    f.continuous.aestronglyMeasurable (.of_forall fun w ↦ by
      rw [modulateCLE_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])

private theorem norm_modulateCLE_toLp (q : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ‖(modulateCLE q f).toLp 2‖ = ‖f.toLp 2‖ := by
  rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp, eLpNorm_modulateCLE]

/-- Frequency modulation `f ↦ (w ↦ exp(i q w) * f w)` extended to `Lp ℂ 2 (volume : Measure ℝ)`
as a unitary linear isometry equivalence. -/
def modulateLIE (q : ℝ) : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (modulateCLE q).toLinearEquiv.extendOfIsometry
    (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)
    (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
    (norm_modulateCLE_toLp q)

@[simp]
theorem modulateLIE_toLp (q : ℝ) (f : 𝓢(ℝ, ℂ)) :
    modulateLIE q (f.toLp 2) = (modulateCLE q f).toLp 2 :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

theorem modulateLIE_symm_toLp (q : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (modulateLIE q).symm (f.toLp 2) = (modulateCLE (-q) f).toLp 2 := by
  rw [← modulateCLE_symm]; exact LinearEquiv.extendOfIsometry_symm_eq _ _ _ _ _ _ f

private lemma lp2_eq_of_schwartz'
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (heq : ∀ φ : 𝓢(ℝ, ℂ), T₁ (φ.toLp 2) = T₂ (φ.toLp 2))
    (f : Lp ℂ 2 (volume : Measure ℝ)) : T₁ f = T₂ f :=
  (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun g ↦ T₁ g = T₂ g) f (isClosed_eq h₁ h₂) heq

@[simp]
theorem modulateLIE_symm (q : ℝ) : (modulateLIE q).symm = modulateLIE (-q) :=
  LinearIsometryEquiv.ext <| lp2_eq_of_schwartz' (modulateLIE q).symm.continuous
    (modulateLIE (-q)).continuous fun φ ↦ by rw [modulateLIE_symm_toLp, modulateLIE_toLp]

/-- Almost-everywhere formula for frequency modulation on `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem coeFn_modulateLIE (q : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(modulateLIE q f) =ᵐ[volume] fun w ↦ Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) * f w := by
  have hcont : Continuous (fun w : ℝ ↦ Complex.exp (((q * w : ℝ) : ℂ) * Complex.I)) := by fun_prop
  have hmem : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      MemLp (fun w ↦ Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) * g w) 2 volume :=
    fun g ↦ (Lp.memLp g).mono (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
      (.of_forall fun w ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  let T : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) :=
    fun g ↦ (hmem g).toLp (fun w ↦ Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) * g w)
  have hT_cont : Continuous T := (Isometry.of_dist_eq fun g₁ g₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub (T g₁) (T g₂), (hmem g₁).coeFn_toLp, (hmem g₂).coeFn_toLp,
      Lp.coeFn_sub g₁ g₂] with w hsub h1 h2 hg
    rw [hsub, Pi.sub_apply, h1, h2, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      hg, Pi.sub_apply]).continuous
  have heq : modulateLIE q f = T f :=
    lp2_eq_of_schwartz' (modulateLIE q).continuous hT_cont (fun φ ↦ by
      rw [modulateLIE_toLp]
      apply Lp.ext
      filter_upwards [(modulateCLE q φ).coeFn_toLp (p := 2) (by simp) volume,
        (hmem (φ.toLp 2)).coeFn_toLp, φ.coeFn_toLp (p := 2) (by simp) volume] with w h1 h2 h3
      rw [h1, h2, h3, modulateCLE_apply]) f
  rw [heq]
  exact (hmem f).coeFn_toLp

end ShiftModulate

/-! ### 1D OLCT on `𝓢(ℝ, ℂ)`, `Lp ℂ 2 volume`, and `L¹(ℝ, ℂ)` -/

section OneDimOLCT

/-- The 1D Offset Linear Canonical Transform as a continuous `ℂ`-linear equivalence on `𝓢(ℝ, ℂ)`,
factored as `modulateCLE q ∘ translateCLE p ∘ lct1DSchwartzEquiv M`. -/
def olct1DSchwartzEquiv (M : SL(2, ℝ)) (p q : ℝ) : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) :=
  ((lct1DSchwartzEquiv M).trans (translateCLE p)).trans (modulateCLE q)

/-- The 1D Offset Linear Canonical Transform as a continuous `ℂ`-linear map on `𝓢(ℝ, ℂ)`. -/
def olct1DSchwartz (M : SL(2, ℝ)) (p q : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (olct1DSchwartzEquiv M p q).toContinuousLinearMap

theorem olct1DSchwartz_def (M : SL(2, ℝ)) (p q : ℝ) :
    olct1DSchwartz M p q = (olct1DSchwartzEquiv M p q).toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem olct1DSchwartzEquiv_apply (M : SL(2, ℝ)) (p q : ℝ) (f : 𝓢(ℝ, ℂ)) :
    olct1DSchwartzEquiv M p q f = olct1DSchwartz M p q f := by
  rfl

theorem olct1DSchwartz_apply (M : SL(2, ℝ)) (p q : ℝ) (f : 𝓢(ℝ, ℂ)) (w : ℝ) :
    olct1DSchwartz M p q f w =
      Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) * lct1DSchwartz M f (w - p) := by
  rw [olct1DSchwartz_def]
  change modulateCLE q (translateCLE p (lct1DSchwartzEquiv M f)) w = _
  rw [modulateCLE_apply, translateCLE_apply, lct1DSchwartzEquiv_apply]

/-- Integral representation of `olct1DSchwartz` on `𝓢(ℝ, ℂ)` when `M 0 1 ≠ 0`. -/
theorem olct1DSchwartz_apply_of_ne_zero {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    (f : 𝓢(ℝ, ℂ)) (w : ℝ) :
    olct1DSchwartz M p q f w = ∫ t : ℝ, f t * olctKernel1D M p q t w := by
  rw [olct1DSchwartz_apply, lct1DSchwartz_apply_of_ne_zero hb, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [olctKernel1D_def]
  ring

/-- The 1D Offset Linear Canonical Transform as a unitary linear isometry equivalence on
`Lp ℂ 2 (volume : Measure ℝ)`. -/
def olct1DLIE (M : SL(2, ℝ)) (p q : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((lct1DLIE M).trans (translateLIE p)).trans (modulateLIE q)

theorem olct1DLIE_def (M : SL(2, ℝ)) (p q : ℝ) :
    olct1DLIE M p q = ((lct1DLIE M).trans (translateLIE p)).trans (modulateLIE q) := by
  rfl

@[simp]
theorem olct1DLIE_toLp (M : SL(2, ℝ)) (p q : ℝ) (f : 𝓢(ℝ, ℂ)) :
    olct1DLIE M p q (f.toLp 2) = (olct1DSchwartz M p q f).toLp 2 := by
  rw [olct1DLIE_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    lct1DLIE_toLp, translateLIE_toLp, modulateLIE_toLp]
  congr 1
  ext w
  rw [olct1DSchwartz_apply, modulateCLE_apply, translateCLE_apply]

@[simp]
theorem olct1DLIE_symm_toLp (M : SL(2, ℝ)) (p q : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (olct1DLIE M p q).symm (f.toLp 2) = ((olct1DSchwartzEquiv M p q).symm f).toLp 2 := by
  apply (olct1DLIE M p q).injective
  rw [LinearIsometryEquiv.apply_symm_apply, olct1DLIE_toLp, ← olct1DSchwartzEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Unitary `L²` norm preservation for `olct1DLIE`. -/
theorem norm_olct1DLIE (M : SL(2, ℝ)) (p q : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖olct1DLIE M p q f‖ = ‖f‖ :=
  (olct1DLIE M p q).norm_map f

/-- Unitary `L²` inner-product preservation for `olct1DLIE`. -/
theorem inner_olct1DLIE (M : SL(2, ℝ)) (p q : ℝ) (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪olct1DLIE M p q f, olct1DLIE M p q g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (olct1DLIE M p q).inner_map_map f g

/-- Pointwise integral definition of the complex 1D Offset Linear Canonical Transform for functions
`f : ℝ → ℂ`. -/
def olct1D (M : SL(2, ℝ)) (p q : ℝ) (f : ℝ → ℂ) (w : ℝ) : ℂ :=
  ∫ t : ℝ, f t * olctKernel1D M p q t w

theorem olct1D_def (M : SL(2, ℝ)) (p q : ℝ) (f : ℝ → ℂ) (w : ℝ) :
    olct1D M p q f w = ∫ t : ℝ, f t * olctKernel1D M p q t w := by
  rfl

@[simp, grind =]
theorem olct1D_apply (M : SL(2, ℝ)) (p q : ℝ) (f : ℝ → ℂ) (w : ℝ) :
    olct1D M p q f w = ∫ t : ℝ, f t * olctKernel1D M p q t w := by
  rfl

theorem olct1D_congr_ae {M : SL(2, ℝ)} {p q : ℝ} {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) (w : ℝ) :
    olct1D M p q f w = olct1D M p q g w := by
  rw [olct1D_def, olct1D_def]
  exact integral_congr_ae (h.mono fun t ht ↦ by dsimp only; rw [ht])

/-- For an integrable function `f : ℝ → ℂ`, the OLCT integrand `t ↦ f t * olctKernel1D M p q t w`
is integrable at every `w : ℝ` whenever `M 0 1 ≠ 0`. -/
theorem integrable_olctKernel1D_mul {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {f : ℝ → ℂ} (hf : Integrable f volume) (w : ℝ) :
    Integrable (fun t : ℝ ↦ f t * olctKernel1D M p q t w) volume := by
  refine (hf.norm.const_mul (Real.sqrt (2 * π * |M 0 1|))⁻¹).mono'
    (hf.aestronglyMeasurable.mul (continuous_olctKernel1D_fst M p q w).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_olctKernel1D hb, mul_comm]

/-- Uniform `L¹ → L^∞` bound `‖olct1D M p q f w‖ ≤ (√(2π |M 0 1|))⁻¹ * ∫ t, ‖f t‖`. -/
theorem norm_olct1D_le {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) (f : ℝ → ℂ) (w : ℝ) :
    ‖olct1D M p q f w‖ ≤ (Real.sqrt (2 * π * |M 0 1|))⁻¹ * ∫ t : ℝ, ‖f t‖ := by
  rw [olct1D_def, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t ↦ ?_))
  dsimp only
  rw [norm_mul, norm_olctKernel1D hb, mul_comm]

/-- On `𝓢(ℝ, ℂ)`, `olct1D` agrees everywhere with `olct1DSchwartz` when `M 0 1 ≠ 0`. -/
theorem olct1D_schwartz {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) (f : 𝓢(ℝ, ℂ)) (w : ℝ) :
    olct1D M p q f w = olct1DSchwartz M p q f w :=
  (olct1DSchwartz_apply_of_ne_zero hb p q f w).symm

private lemma real_two_pi_rpow_neg_half :
    (2 * π) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * π))⁻¹ := by
  rw [Real.rpow_neg Real.two_pi_pos.le, ← Real.sqrt_eq_rpow]

/-- Decomposition of the pointwise OLCT integral `olct1D M p q f w` in terms of `bochnerFourier`
of the pre-chirped signal when `M 0 1 ≠ 0`. -/
theorem olct1D_eq_chirp_bochnerFourier {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    (f : ℝ → ℂ) (w : ℝ) :
    olct1D M p q f w =
      lctPhaseFactor (M 0 1) * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((M 1 1 * (w - p) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        bochnerFourier (fun t : ℝ ↦
          Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) * f t)
          ((w - p) / M 0 1) := by
  rw [olct1D_def, bochnerFourier_def, Module.finrank_self, Nat.cast_one, neg_div,
    real_two_pi_rpow_neg_half]
  simp only [Complex.real_smul, Complex.ofReal_inv, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [olctKernel1D_def, lctKernel1D_def, lctNormConst_eq hb, RCLike.inner_apply, conj_trivial]
  have h1 : (w - p) / M 0 1 * t = (w - p) * t / M 0 1 := by ring
  rw [h1, neg_mul]; ring

/-- Continuity of `w ↦ olct1D M p q f w` whenever `f : ℝ → ℂ` is integrable and `M 0 1 ≠ 0`. -/
theorem continuous_olct1D {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f : ℝ → ℂ}
    (hf : Integrable f volume) : Continuous (olct1D M p q f) := by
  have hf_chirp : Integrable (fun t : ℝ ↦
      Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) * f t) volume :=
    hf.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
      (.of_forall fun t ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hcont_four : Continuous (fun ξ : ℝ ↦
      bochnerFourier (fun t : ℝ ↦
        Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) * f t) ξ) := by
    have hrew : (fun ξ : ℝ ↦
        bochnerFourier (fun t : ℝ ↦
          Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) * f t) ξ) =
        fun ξ : ℝ ↦ ((Real.sqrt (2 * π) : ℝ)⁻¹ : ℂ) *
          𝓕 (fun t : ℝ ↦
            Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) * f t)
            ((2 * π)⁻¹ • ξ) := by
      funext ξ
      rw [bochnerFourier_eq_smul_fourier, Module.finrank_self, Nat.cast_one, neg_div,
        real_two_pi_rpow_neg_half, Complex.real_smul, Complex.ofReal_inv]
    rw [hrew]
    exact continuous_const.mul (hf_chirp.continuous_fourier.comp (continuous_const_smul (2 * π)⁻¹))
  have hfun : olct1D M p q f = fun w : ℝ ↦
      lctPhaseFactor (M 0 1) * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((q * w : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((M 1 1 * (w - p) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        bochnerFourier (fun t : ℝ ↦
          Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) * f t)
          ((w - p) / M 0 1) :=
    funext fun w ↦ olct1D_eq_chirp_bochnerFourier hb p q f w
  rw [hfun]
  exact (((continuous_const.mul (by fun_prop)).mul (by fun_prop)).mul
    (hcont_four.comp ((continuous_id.sub continuous_const).div_const _)))

/-- Conjugation identity for `olct1D`:
`olct1D M p q (star ∘ f) w = star (olct1D (offsetConj M) p (-q) f w)`. -/
theorem olct1D_star {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) (f : ℝ → ℂ) (w : ℝ) :
    olct1D M p q (fun t ↦ star (f t)) w = star (olct1D (offsetConj M) p (-q) f w) := by
  have hb' : (offsetConj M) 0 1 ≠ 0 := by
    rw [offsetConj_apply_zero_one]; exact neg_ne_zero.mpr hb
  rw [olct1D_def, olct1D_def, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [map_mul, ← Complex.star_def, star_olctKernel1D hb', offsetConj_offsetConj, neg_neg]

/-- On `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)`, the `L²` unitary operator `olct1DLIE M p q` agrees almost
everywhere with the pointwise integral `olct1D M p q f` whenever `M 0 1 ≠ 0`. -/
theorem coeFn_olct1DLIE_toLp {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ⇑(olct1DLIE M p q (hf₂.toLp f)) =ᵐ[volume] olct1D M p q f := by
  let f₀ : ℝ → ℂ := fun t ↦
    Complex.exp (((M 0 0 / M 0 1 * t ^ 2 / 2 : ℝ) : ℂ) * Complex.I) * f t
  have hf₀_cont : Continuous (fun t : ℝ ↦
      Complex.exp (((M 0 0 / M 0 1 * t ^ 2 / 2 : ℝ) : ℂ) * Complex.I)) := by fun_prop
  have hf₀_int : Integrable f₀ volume :=
    hf₁.norm.mono' (hf₀_cont.aestronglyMeasurable.mul hf₁.aestronglyMeasurable)
      (.of_forall fun t ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hf₀_mem : MemLp f₀ 2 volume :=
    hf₂.mono (hf₀_cont.aestronglyMeasurable.mul hf₂.aestronglyMeasurable)
      (.of_forall fun t ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have h1 : chirpMulLIE (M 0 0 / M 0 1) (hf₂.toLp f) = hf₀_mem.toLp f₀ := by
    apply Lp.ext
    filter_upwards [coeFn_chirpMulLIE (M 0 0 / M 0 1) (hf₂.toLp f), hf₂.coeFn_toLp,
      hf₀_mem.coeFn_toLp] with t ht1 ht2 ht3
    rw [ht1, ht2, ht3]
  have h2 : ⇑(angularFourierLIE (hf₀_mem.toLp f₀)) =ᵐ[volume] bochnerFourier f₀ := by
    rw [angularFourierLIE_eq_bochnerPlancherelEquiv]
    exact hf₀_int.coeFn_bochnerPlancherelEquiv_toLp hf₀_mem
  have hqmp_scale : QuasiMeasurePreserving (fun u : ℝ ↦ (M 0 1)⁻¹ • u) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hb)
  have hqmp_trans : QuasiMeasurePreserving (fun w : ℝ ↦ w - p) volume volume := by
    simpa only [← sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-p)).quasiMeasurePreserving
  have hscale_coe : ⇑(scaleLIE (M 0 1) hb (angularFourierLIE (hf₀_mem.toLp f₀))) =ᵐ[volume]
      fun u : ℝ ↦ (|(M 0 1)⁻¹| ^ ((Module.finrank ℝ ℝ : ℝ) / 2) : ℝ) •
        (angularFourierLIE (hf₀_mem.toLp f₀)) ((M 0 1)⁻¹ • u) := by
    rw [scaleLIE_eq_dilateLinearIsometryEquiv]
    exact Lp.coeFn_dilateLinearIsometryEquiv (M 0 1)⁻¹ (inv_ne_zero hb) _
  have hlct : ⇑(lct1DLIE M (hf₂.toLp f)) =ᵐ[volume] fun u ↦
      lctPhaseFactor (M 0 1) * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((M 1 1 * u ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
        bochnerFourier f₀ (u / M 0 1) := by
    have hstep := lct1DLIE_eq_comp_of_ne_zero hb (hf₂.toLp f)
    rw [h1] at hstep
    rw [hstep]
    filter_upwards [Lp.coeFn_smul (lctPhaseFactor (M 0 1))
        (chirpMulLIE (M 1 1 / M 0 1) (scaleLIE (M 0 1) hb (angularFourierLIE (hf₀_mem.toLp f₀)))),
      coeFn_chirpMulLIE (M 1 1 / M 0 1)
        (scaleLIE (M 0 1) hb (angularFourierLIE (hf₀_mem.toLp f₀))),
      hqmp_scale.ae_eq_comp h2, hscale_coe] with u hsm hch h2u hsc
    dsimp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hsm hch h2u hsc
    rw [hsm, hch, hsc, h2u, Module.finrank_self, Nat.cast_one, abs_inv,
      Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _), Complex.real_smul,
      ← div_eq_inv_mul,
      show (((M 1 1 / M 0 1 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) =
        (((M 1 1 * u ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring]
    ring
  rw [olct1DLIE_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
  filter_upwards [coeFn_modulateLIE q (translateLIE p (lct1DLIE M (hf₂.toLp f))),
    coeFn_translateLIE p (lct1DLIE M (hf₂.toLp f)),
    hqmp_trans.ae_eq_comp hlct] with w hmod htr hlctw
  dsimp only [Function.comp_apply] at hlctw
  rw [hmod, htr, hlctw, olct1D_eq_chirp_bochnerFourier hb p q f w]
  have hf0_eq : (fun t : ℝ ↦
      Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) * f t) = f₀ := by
    funext t; congr 2; push_cast; ring
  rw [hf0_eq]; ring

/-- The 1D OLCT of a function in `L¹(ℝ, ℂ) ∩ L²(ℝ, ℂ)` lies in `L²(ℝ, ℂ)`. -/
theorem memLp_olct1D_two {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) : MemLp (olct1D M p q f) 2 volume :=
  (Lp.memLp (olct1DLIE M p q (hf₂.toLp f))).ae_eq (coeFn_olct1DLIE_toLp hb p q hf₁ hf₂)

/-- **Plancherel's theorem on `L¹ ∩ L²` for the 1D OLCT**:
`eLpNorm (olct1D M p q f) 2 = eLpNorm f 2`. -/
theorem eLpNorm_olct1D_two {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    eLpNorm (olct1D M p q f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (coeFn_olct1DLIE_toLp hb p q hf₁ hf₂),
    ← eLpNorm_congr_ae hf₂.coeFn_toLp,
    ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
    ← Lp.norm_def, ← Lp.norm_def, norm_olct1DLIE]

/-- **Parseval's identity on `L¹ ∩ L²` for the 1D OLCT**:
`∫ w, star (olct1D M p q f w) * olct1D M p q g w = ∫ t, star (f t) * g t`. -/
theorem integral_star_mul_olct1D {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f g : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ∫ w : ℝ, star (olct1D M p q f w) * olct1D M p q g w = ∫ t : ℝ, star (f t) * g t := by
  have hinner : ⟪olct1DLIE M p q (hf₂.toLp f), olct1DLIE M p q (hg₂.toLp g)⟫_ℂ =
      ⟪hf₂.toLp f, hg₂.toLp g⟫_ℂ :=
    inner_olct1DLIE M p q _ _
  rw [L2.inner_def, L2.inner_def] at hinner
  have hL : ∫ w : ℝ, ⟪(olct1DLIE M p q (hf₂.toLp f)) w, (olct1DLIE M p q (hg₂.toLp g)) w⟫_ℂ =
      ∫ w : ℝ, star (olct1D M p q f w) * olct1D M p q g w := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_olct1DLIE_toLp hb p q hf₁ hf₂,
      coeFn_olct1DLIE_toLp hb p q hg₁ hg₂] with w hw1 hw2
    rw [hw1, hw2, RCLike.inner_apply, Complex.star_def, mul_comm]
  have hR : ∫ t : ℝ, ⟪(hf₂.toLp f) t, (hg₂.toLp g) t⟫_ℂ = ∫ t : ℝ, star (f t) * g t := by
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, Complex.star_def, mul_comm]
  rwa [hL, hR] at hinner

/-- Almost-everywhere conjugate-kernel inversion for `olct1D` when `f ∈ L¹(ℝ, ℂ)` and
`olct1D M p q f ∈ L¹(ℝ, ℂ)` with `M 0 1 ≠ 0`. -/
theorem olct1D_inv_ae {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f : ℝ → ℂ}
    (hf : Integrable f volume) (hF : Integrable (olct1D M p q f) volume) :
    (fun t : ℝ ↦ ∫ w : ℝ, olct1D M p q f w * star (olctKernel1D M p q t w)) =ᵐ[volume] f := by
  let f₀ : ℝ → ℂ := fun t ↦
    Complex.exp (((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) * f t
  have hf₀_int : Integrable f₀ volume :=
    hf.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable)
      (.of_forall fun t ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  let g : ℝ → ℂ := fun ξ ↦ bochnerFourier f₀ ξ
  have hPhase_ne : lctPhaseFactor (M 0 1) ≠ 0 := lctPhaseFactor_ne_zero hb
  have habs_ne : ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr hb) _).ne'
  have hc_ne : lctPhaseFactor (M 0 1) * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero hPhase_ne habs_ne
  have hg_eq : ∀ ξ : ℝ, g ξ = (lctPhaseFactor (M 0 1) * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))⁻¹ *
      (Complex.exp (-(((q * (M 0 1 * ξ + p) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-(((M 1 1 * (M 0 1 * ξ) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
        olct1D M p q f (M 0 1 * ξ + p)) := fun ξ ↦ by
    have hO : olct1D M p q f (M 0 1 * ξ + p) =
        lctPhaseFactor (M 0 1) * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (((q * (M 0 1 * ξ + p) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((M 1 1 * (M 0 1 * ξ) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) *
          g ξ := by
      have hO0 := olct1D_eq_chirp_bochnerFourier hb p q f (M 0 1 * ξ + p)
      have hsub : M 0 1 * ξ + p - p = M 0 1 * ξ := by ring
      have hdiv : (M 0 1 * ξ) / M 0 1 = ξ := by field_simp [hb]
      rwa [hsub, hdiv] at hO0
    have hexp1 : Complex.exp (-(((q * (M 0 1 * ξ + p) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((q * (M 0 1 * ξ + p) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hexp2 : Complex.exp (-(((M 1 1 * (M 0 1 * ξ) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((M 1 1 * (M 0 1 * ξ) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [hO]
    calc g ξ = 1 * 1 * 1 * g ξ := by ring
      _ = ((lctPhaseFactor (M 0 1) * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))⁻¹ *
            (lctPhaseFactor (M 0 1) * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
            (Complex.exp (-(((q * (M 0 1 * ξ + p) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((q * (M 0 1 * ξ + p) : ℝ) : ℂ) * Complex.I)) *
            (Complex.exp (-(((M 1 1 * (M 0 1 * ξ) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((M 1 1 * (M 0 1 * ξ) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
            g ξ := by rw [inv_mul_cancel₀ hc_ne, hexp1, hexp2]
      _ = _ := by ring
  have hF_comp : Integrable (fun ξ : ℝ ↦ olct1D M p q f (M 0 1 * ξ + p)) volume := by
    have h1 : Integrable (fun u : ℝ ↦ olct1D M p q f (u + p)) volume :=
      ((measurePreserving_add_right (volume : Measure ℝ) p).integrable_comp_emb
        (MeasurableEquiv.addRight p).measurableEmbedding).mpr hF
    exact (integrable_comp_mul_left_iff (fun u : ℝ ↦ olct1D M p q f (u + p)) hb).mpr h1
  have hg_int : Integrable g volume := by
    rw [show g = fun ξ : ℝ ↦
        (lctPhaseFactor (M 0 1) * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))⁻¹ *
          (Complex.exp (-(((q * (M 0 1 * ξ + p) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (-(((M 1 1 * (M 0 1 * ξ) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
            olct1D M p q f (M 0 1 * ξ + p)) from funext hg_eq]
    refine (hF_comp.norm.const_mul ‖(lctPhaseFactor (M 0 1) *
      ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))⁻¹‖).mono' ?_ (.of_forall fun ξ ↦ ?_)
    · exact Continuous.aestronglyMeasurable continuous_const |>.mul
        (((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (Continuous.aestronglyMeasurable (by fun_prop))).mul hF_comp.aestronglyMeasurable)
    · have hn1 : ‖Complex.exp (-(((q * (M 0 1 * ξ + p) : ℝ) : ℂ) * Complex.I))‖ = 1 := by
        rw [show -(((q * (M 0 1 * ξ + p) : ℝ) : ℂ) * Complex.I) =
          ((-(q * (M 0 1 * ξ + p)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have hn2 :
          ‖Complex.exp (-(((M 1 1 * (M 0 1 * ξ) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I))‖ = 1 :=
        by
          rw [show -(((M 1 1 * (M 0 1 * ξ) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I) =
            ((-(M 1 1 * (M 0 1 * ξ) ^ 2 / (2 * M 0 1)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, norm_mul, hn1, hn2, one_mul, one_mul]
  have hF_four : Integrable (𝓕 f₀) volume := by
    have heq : 𝓕 f₀ = fun η : ℝ ↦ ((Real.sqrt (2 * π) : ℝ) : ℂ) * g ((2 * π) • η) := by
      funext η
      rw [show g ((2 * π) • η) = ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
          𝓕 f₀ ((2 * π)⁻¹ • ((2 * π) • η)) by
        dsimp only [g]
        rw [bochnerFourier_eq_smul_fourier, Module.finrank_self, Nat.cast_one, neg_div,
          real_two_pi_rpow_neg_half, Complex.real_smul, Complex.ofReal_inv]]
      rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul, ← mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast (Real.sqrt_pos.mpr Real.two_pi_pos).ne'), one_mul]
    rw [heq]
    exact (hg_int.comp_mul_left' Real.two_pi_pos.ne').const_mul _
  have hinv_f0 : 𝓕⁻ (𝓕 f₀) =ᵐ[volume] f₀ := by
    have hmem : Integrable (𝓕 f₀) volume := hF_four
    have hdist : 𝓕 ((hf₀_int.toL1 f₀ : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) =
        (hmem.toL1 (𝓕 f₀) : Lp ℂ 1 (volume : Measure ℝ)) := by
      ext φ
      rw [Lp.fourier_toTemperedDistribution_apply (hf₀_int.toL1 f₀) hf₀_int hf₀_int.coeFn_toL1 φ,
        Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (hmem.coeFn_toL1.mono fun _ hx ↦ by dsimp only; rw [hx])
    filter_upwards [Lp.ae_eq_fourierInv_of_fourier_eq hdist, hf₀_int.coeFn_toL1] with t ht hto
    rw [← Real.fourierInv_congr_ae hmem.coeFn_toL1 t, ← ht, hto]
  have hboch_inv : ∀ t : ℝ,
      ∫ w : ℝ, olct1D M p q f w * star (olctKernel1D M p q t w) =
        Complex.exp (-(((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
          𝓕⁻ (𝓕 f₀) t := fun t ↦ by
    have hsub1 : ∫ w : ℝ, olct1D M p q f w * star (olctKernel1D M p q t w) =
        ∫ u : ℝ, olct1D M p q f (u + p) * star (olctKernel1D M p q t (u + p)) :=
      (integral_add_right_eq_self (fun w ↦ olct1D M p q f w * star (olctKernel1D M p q t w))
        p).symm
    have hsub2 : ∫ u : ℝ, olct1D M p q f (u + p) * star (olctKernel1D M p q t (u + p)) =
        |M 0 1| • ∫ ξ : ℝ,
          olct1D M p q f (M 0 1 * ξ + p) * star (olctKernel1D M p q t (M 0 1 * ξ + p)) := by
      have hsc := Measure.integral_comp_smul volume
        (fun u : ℝ ↦ olct1D M p q f (u + p) * star (olctKernel1D M p q t (u + p))) (M 0 1)
      rw [Module.finrank_self, pow_one, abs_inv] at hsc
      simp only [smul_eq_mul] at hsc
      calc ∫ u : ℝ, olct1D M p q f (u + p) * star (olctKernel1D M p q t (u + p))
          = |M 0 1| • (|M 0 1|⁻¹ •
              ∫ u : ℝ, olct1D M p q f (u + p) * star (olctKernel1D M p q t (u + p))) := by
            rw [smul_smul, mul_inv_cancel₀ (abs_ne_zero.mpr hb), one_smul]
        _ = |M 0 1| • ∫ ξ : ℝ,
              olct1D M p q f (M 0 1 * ξ + p) * star (olctKernel1D M p q t (M 0 1 * ξ + p)) := by
            rw [hsc]
    have hsub3 : |M 0 1| • ∫ ξ : ℝ,
          olct1D M p q f (M 0 1 * ξ + p) * star (olctKernel1D M p q t (M 0 1 * ξ + p)) =
        ((|M 0 1| : ℝ) : ℂ) * ∫ ξ : ℝ,
          olct1D M p q f (M 0 1 * ξ + p) * star (olctKernel1D M p q t (M 0 1 * ξ + p)) := by
      rw [Complex.real_smul]
    have hfourInv : 𝓕⁻ (𝓕 f₀) t =
        ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
          ∫ ξ : ℝ, g ξ * Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I) := by
      have hscale : ∫ ω : ℝ, Complex.exp (((2 * π * ⟪ω, t⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 f₀ ω =
          (2 * π)⁻¹ • ∫ ξ : ℝ,
            Complex.exp (((2 * π * ⟪(2 * π)⁻¹ • ξ, t⟫_ℝ : ℝ) : ℂ) * Complex.I) •
              𝓕 f₀ ((2 * π)⁻¹ • ξ) := by
        have hsc := Measure.integral_comp_smul volume
          (fun ω : ℝ ↦ Complex.exp (((2 * π * ⟪ω, t⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 f₀ ω)
          (2 * π)⁻¹
        rw [Module.finrank_self, pow_one, inv_inv, abs_of_pos Real.two_pi_pos] at hsc
        calc ∫ ω : ℝ, Complex.exp (((2 * π * ⟪ω, t⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 f₀ ω
            = (2 * π)⁻¹ • ((2 * π) •
                ∫ ω : ℝ, Complex.exp (((2 * π * ⟪ω, t⟫_ℝ : ℝ) : ℂ) * Complex.I) • 𝓕 f₀ ω) := by
              rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
          _ = (2 * π)⁻¹ • ∫ ξ : ℝ,
                Complex.exp (((2 * π * ⟪(2 * π)⁻¹ • ξ, t⟫_ℝ : ℝ) : ℂ) * Complex.I) •
                  𝓕 f₀ ((2 * π)⁻¹ • ξ) := by
              rw [hsc]
      rw [Real.fourierInv_eq']
      refine (hscale.trans ?_)
      rw [Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      have hg_xi : g ξ = ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ * 𝓕 f₀ ((2 * π)⁻¹ • ξ) := by
        dsimp only [g]
        rw [bochnerFourier_eq_smul_fourier, Module.finrank_self, Nat.cast_one, neg_div,
          real_two_pi_rpow_neg_half, Complex.real_smul, Complex.ofReal_inv]
      rw [hg_xi, smul_eq_mul, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      have hexp_eq : Complex.exp (((2 * π * (t * ((2 * π)⁻¹ * ξ)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I) := by
        congr 1
        have hpiC : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
        push_cast; field_simp [hpiC]
      rw [hexp_eq]
      have hsqrt_sq : ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ =
          (((2 * π : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt Real.two_pi_pos.le]
      rw [← hsqrt_sq]; ring
    rw [hsub1, hsub2, hsub3, hfourInv, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [hg_eq]
    have hunit : star (lctPhaseFactor (M 0 1)) * lctPhaseFactor (M 0 1) = 1 := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        norm_lctPhaseFactor hb, one_pow, Complex.ofReal_one]
    have hph_inv : star (lctPhaseFactor (M 0 1)) = (lctPhaseFactor (M 0 1))⁻¹ :=
      eq_inv_of_mul_eq_one_left hunit
    have hconj_pos (r : ℝ) : star (Complex.exp ((r : ℂ) * Complex.I)) =
        Complex.exp (-((r : ℂ) * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg]
    have hconj_neg (r : ℝ) : star (Complex.exp (-((r : ℂ) * Complex.I))) =
        Complex.exp ((r : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, neg_neg]
    have hk : star (olctKernel1D M p q t (M 0 1 * ξ + p)) =
        (lctPhaseFactor (M 0 1))⁻¹ * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
          Complex.exp (-(((q * (M 0 1 * ξ + p) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-(((M 1 1 * (M 0 1 * ξ) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-(((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I) := by
      have hsubp : M 0 1 * ξ + p - p = M 0 1 * ξ := by ring
      have hdivp : (M 0 1 * ξ) * t / M 0 1 = t * ξ := by field_simp [hb]
      rw [olctKernel1D_def, lctKernel1D_def, lctNormConst_eq hb, hsubp, hdivp]
      simp only [star_mul, hconj_pos, hconj_neg]
      rw [Complex.star_def, Complex.conj_inv, Complex.conj_ofReal, Complex.conj_ofReal,
        ← Complex.star_def, hph_inv]
      ring
    have h_abs_eq : ((|M 0 1| : ℝ) : ℂ) * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
        (((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))⁻¹ := by
      have hpos : 0 < |M 0 1| := abs_pos.mpr hb
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1
      rw [← Real.rpow_neg hpos.le, neg_neg,
        show |M 0 1| * |M 0 1| ^ (-(1 / 2 : ℝ)) =
          |M 0 1| ^ (1 : ℝ) * |M 0 1| ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hpos]
      norm_num
    rw [hk, mul_inv]
    calc ((|M 0 1| : ℝ) : ℂ) *
          (olct1D M p q f (M 0 1 * ξ + p) *
            ((lctPhaseFactor (M 0 1))⁻¹ * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
              Complex.exp (-(((q * (M 0 1 * ξ + p) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (-(((M 1 1 * (M 0 1 * ξ) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (-(((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I)))
        = (((|M 0 1| : ℝ) : ℂ) * ((|M 0 1| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            (Complex.exp (-(((M 0 0 * t ^ 2 / (2 * M 0 1) : ℝ) : ℂ) * Complex.I)) *
              (((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ *
                ((lctPhaseFactor (M 0 1))⁻¹ *
                  (Complex.exp (-(((q * (M 0 1 * ξ + p) : ℝ) : ℂ) * Complex.I)) *
                    Complex.exp (-(((M 1 1 * (M 0 1 * ξ) ^ 2 / (2 * M 0 1) : ℝ) : ℂ) *
                      Complex.I)) *
                    olct1D M p q f (M 0 1 * ξ + p)) *
                  Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I)))) := by ring
      _ = _ := by rw [h_abs_eq]; ring
  filter_upwards [hinv_f0] with t ht
  rw [hboch_inv t, ht]
  dsimp only [f₀]
  rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- Pointwise conjugate-kernel inversion for `olct1D`: if `f : ℝ → ℂ` is continuous and
integrable with `olct1D M p q f` integrable and `M 0 1 ≠ 0`, then
`∫ w, olct1D M p q f w * star (olctKernel1D M p q t w) = f t` for every `t : ℝ`. -/
theorem olct1D_inv_of_continuous {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ) {f : ℝ → ℂ}
    (hcont : Continuous f) (hf : Integrable f volume) (hF : Integrable (olct1D M p q f) volume)
    (t : ℝ) :
    ∫ w : ℝ, olct1D M p q f w * star (olctKernel1D M p q t w) = f t := by
  have hcont_inv : Continuous (fun s : ℝ ↦
      ∫ w : ℝ, olct1D M p q f w * star (olctKernel1D M p q s w)) := by
    refine continuous_of_dominated (bound := fun w : ℝ ↦
        (Real.sqrt (2 * π * |M 0 1|))⁻¹ * ‖olct1D M p q f w‖) ?_ ?_ ?_ ?_
    · exact fun s ↦ hF.aestronglyMeasurable.mul
        ((continuous_olctKernel1D_snd M p q s).star.aestronglyMeasurable)
    · exact fun s ↦ .of_forall fun w ↦ by
        rw [norm_mul, norm_star, norm_olctKernel1D hb, mul_comm]
    · exact hF.norm.const_mul _
    · refine .of_forall fun w ↦ ?_
      exact continuous_const.mul (continuous_olctKernel1D_fst M p q w).star
  exact congrFun ((hcont_inv.ae_eq_iff_eq volume hcont).mp (olct1D_inv_ae hb p q hf hF)) t

/-- Phase-compensated inverse-matrix OLCT inversion on continuous integrable functions:
`olct1D M⁻¹ (offsetInvP M p q) (offsetInvQ M p q) (olct1D M p q f) t *`
`exp(i * offsetInvPhase M p q) = f t`. -/
theorem olct1D_inv_compensated_of_continuous {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (p q : ℝ)
    {f : ℝ → ℂ} (hcont : Continuous f) (hf : Integrable f volume)
    (hF : Integrable (olct1D M p q f) volume) (t : ℝ) :
    olct1D M⁻¹ (offsetInvP M p q) (offsetInvQ M p q) (olct1D M p q f) t *
      Complex.exp (((offsetInvPhase M p q : ℝ) : ℂ) * Complex.I) = f t := by
  rw [olct1D_def, ← integral_mul_const]
  have hceq : ∫ w : ℝ, olct1D M p q f w *
        olctKernel1D M⁻¹ (offsetInvP M p q) (offsetInvQ M p q) w t *
        Complex.exp (((offsetInvPhase M p q : ℝ) : ℂ) * Complex.I) =
      ∫ w : ℝ, olct1D M p q f w * star (olctKernel1D M p q t w) := by
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [olctKernel1D_inv hb, mul_assoc (olct1D M p q f w)]
    congr 1
    rw [mul_assoc (star (olctKernel1D M p q t w)), ← Complex.exp_add]
    have h0 : -(((offsetInvPhase M p q : ℝ) : ℂ) * Complex.I) +
        (((offsetInvPhase M p q : ℝ) : ℂ) * Complex.I) = 0 := neg_add_cancel _
    rw [h0, Complex.exp_zero, mul_one]
  exact hceq.trans (olct1D_inv_of_continuous hb p q hcont hf hF t)

end OneDimOLCT

end MeasureTheory

end
