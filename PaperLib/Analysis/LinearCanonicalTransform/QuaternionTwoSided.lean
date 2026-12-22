module

public import PaperLib.Analysis.Fourier.QuaternionFourier
public import PaperLib.Analysis.LinearCanonicalTransform.SL2Factorization

import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# The Two-Sided Quaternionic Linear Canonical Transform

This module develops the two-sided Quaternionic Linear Canonical Transform (QLCT) on
`EuclideanSpace ℝ (Fin 2)` with values in `ℍ := Quaternion ℝ`, parameterized by unimodular
matrices `M₁, M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ` with `M₁ 0 1 ≠ 0` and `M₂ 0 1 ≠ 0`:
`twoSidedQLCT M₁ M₂ h₁ h₂ f w =`
`  ∫ x, lctKernel M₁ h₁ quatI (x 0) (w 0) * f x * lctKernel M₂ h₂ quatJ (x 1) (w 1)`.
Via inner and outer quadratic chirps (`qlctInnerChirp`, `qlctOuterChirp`) and frequency scaling
`qlctScaleEquiv`, the transform factors through `twoSidedQFT`. Combined with `splitPlusCLM` and
`splitMinusCLM`, we obtain `L¹` bounds and continuity, the unitary `L²` extension `twoSidedQLCTL2`,
`L¹ ∩ L²` Plancherel and inversion, real inner-product preservation alongside non-preservation of
the full `ℍ`-valued inner product, the Schwartz automorphism `twoSidedQLCTSchwartz`, and the
Fourier quarter-turn specialization at `Matrix.SpecialLinearGroup.fourierMatrix`.

## Main declarations

* `Quaternion.lctKernel`, `Quaternion.lctKernel_def`, `Quaternion.star_lctKernel`,
  `Quaternion.norm_lctKernel`, `Quaternion.continuous_lctKernel`,
  `Quaternion.continuous_lctKernel_left`, `Quaternion.continuous_lctKernel_right`.
* `Quaternion.qlctInnerChirp`, `Quaternion.qlctOuterChirp`, `Quaternion.qlctScaleEquiv`,
  `Quaternion.integral_comp_qlctScaleEquiv`, `Quaternion.splitPlusCLM_qlctInnerChirp`,
  `Quaternion.splitMinusCLM_qlctInnerChirp`, `Quaternion.splitPlusCLM_qlctOuterChirp`,
  `Quaternion.splitMinusCLM_qlctOuterChirp`.
* `Quaternion.twoSidedQLCT`, `Quaternion.twoSidedQLCTInv`,
  `Quaternion.twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT`, `Quaternion.twoSidedQLCT_add`,
  `Quaternion.twoSidedQLCT_smul`, `Quaternion.norm_twoSidedQLCT_le`,
  `Quaternion.twoSidedQLCT_congr_ae`, `Quaternion.twoSidedQLCTInv_congr_ae`,
  `Quaternion.continuous_twoSidedQLCT`, `Quaternion.continuous_twoSidedQLCTInv`.
* `Quaternion.twoSidedQLCTL2`, `Quaternion.norm_twoSidedQLCTL2`,
  `Quaternion.integral_norm_twoSidedQLCTL2_sq`, `Quaternion.re_quatL2Inner_twoSidedQLCTL2_eq`,
  `Quaternion.coeFn_twoSidedQLCTL2_toLp`, `Quaternion.coeFn_twoSidedQLCTL2_symm_toLp`,
  `Quaternion.eLpNorm_twoSidedQLCT_two_eq`, `Quaternion.memLp_twoSidedQLCT_two`,
  `Quaternion.integral_norm_twoSidedQLCT_sq`, `Quaternion.re_quatL2Inner_twoSidedQLCT_eq`,
  `Quaternion.twoSidedQLCTInv_twoSidedQLCT_ae`,
  `Quaternion.twoSidedQLCTInv_twoSidedQLCT_of_continuous`.
* `Quaternion.twoSidedQLCTSchwartz`, `Quaternion.twoSidedQLCTInv_twoSidedQLCT_schwartz`,
  `Quaternion.twoSidedQLCT_fourierMatrix_eq`, `Quaternion.exists_quatL2Inner_twoSidedQLCT_ne`.

## References

* Mohammad Younus Bhat, Aamir Hamid Dar, *Uncertainty Principles for Quaternion Linear Canonical
  S Transform*, arXiv:2110.02170 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped Quaternion FourierTransform RealInnerProductSpace SchwartzMap ENNReal

namespace Quaternion

/-! ### 1. Exponential phase helpers and the 1D linear canonical kernel -/

private lemma exp_smul_of_re_eq_zero_of_norm_eq_one {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1)
    (θ : ℝ) : NormedSpace.exp (θ • u) = ↑(Real.cos θ) + Real.sin θ • u := by
  rw [exp_of_re_eq_zero (θ • u) (by simp [hre]), norm_smul, Real.norm_eq_abs, hnorm, mul_one,
    Real.cos_abs, smul_smul]
  congr 2
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt, Real.sin_neg]; field_simp [hlt.ne]
  · simp
  · rw [abs_of_pos hgt]; field_simp [hgt.ne']

private lemma star_exp_smul {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1) (θ : ℝ) :
    star (NormedSpace.exp (θ • u)) = NormedSpace.exp (θ • (-u)) := by
  rw [exp_smul_of_re_eq_zero_of_norm_eq_one hre hnorm,
    exp_smul_of_re_eq_zero_of_norm_eq_one (by simp [hre]) (by simp [hnorm])]
  ext <;> simp [hre]

private lemma continuous_exp_quat : Continuous (NormedSpace.exp : ℍ → ℍ) :=
  continuous_iff_continuousAt.mpr fun q ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) q).continuousAt

private lemma inv_sqrt_mul_inv_sqrt (a b : ℝ) :
    1 / Real.sqrt (2 * Real.pi * |a|) * (1 / Real.sqrt (2 * Real.pi * |b|)) =
      1 / (2 * Real.pi * Real.sqrt (|a| * |b|)) := by
  rw [one_div_mul_one_div, ← Real.sqrt_mul (by positivity),
    show 2 * Real.pi * |a| * (2 * Real.pi * |b|) = (2 * Real.pi) ^ 2 * (|a| * |b|) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- The one-dimensional linear canonical kernel `K_M^u(x, w)` associated with `M ∈ SL(2, ℝ)`
(`M 0 1 ≠ 0`) and an imaginary unit quaternion `u`. -/
def lctKernel (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (_hB : M 0 1 ≠ 0)
    (u : ℍ) (x w : ℝ) : ℍ :=
  (1 / Real.sqrt (2 * Real.pi * |M 0 1|)) •
    NormedSpace.exp ((M 0 0 / (2 * M 0 1) * x ^ 2 - x * w / M 0 1 +
      M 1 1 / (2 * M 0 1) * w ^ 2 - Real.pi / 4) • u)

/-- Definitional expansion of `lctKernel`. -/
theorem lctKernel_def (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0)
    (u : ℍ) (x w : ℝ) :
    lctKernel M hB u x w = (1 / Real.sqrt (2 * Real.pi * |M 0 1|)) •
      NormedSpace.exp ((M 0 0 / (2 * M 0 1) * x ^ 2 - x * w / M 0 1 +
        M 1 1 / (2 * M 0 1) * w ^ 2 - Real.pi / 4) • u) := (rfl)

/-- Quaternion conjugation of `lctKernel M hB u x w` negates the pure imaginary unit `u`. -/
theorem star_lctKernel {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0) (x w : ℝ) :
    star (lctKernel M hB u x w) = lctKernel M hB (-u) x w := by
  rw [lctKernel_def, lctKernel_def, star_smul, star_exp_smul hre hnorm]

/-- Constant modulus of `lctKernel M hB u x w` for pure unit `u` and `M 0 1 ≠ 0`. -/
theorem norm_lctKernel {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1)
    {M : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hB : M 0 1 ≠ 0) (x w : ℝ) :
    ‖lctKernel M hB u x w‖ = 1 / Real.sqrt (2 * Real.pi * |M 0 1|) := by
  have hpos : 0 < 2 * Real.pi * |M 0 1| := mul_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr hB)
  rw [lctKernel_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hpos)),
    exp_smul_of_re_eq_zero_of_norm_eq_one hre hnorm,
    ← exp_smul_of_re_eq_zero_of_norm_eq_one hre hnorm, Quaternion.norm_exp]
  simp [hre]

private lemma continuous_lctKernel_of {α : Type*} [TopologicalSpace α]
    (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0) (u : ℍ) {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ lctKernel M hB u (f a) (g a)) := by
  have hθ : Continuous fun a ↦ M 0 0 / (2 * M 0 1) * f a ^ 2 -
      f a * g a / M 0 1 + M 1 1 / (2 * M 0 1) * g a ^ 2 - Real.pi / 4 := by fun_prop
  exact (continuous_exp_quat.comp
    (hθ.smul (continuous_const : Continuous fun _ : α ↦ u))).const_smul
    (1 / Real.sqrt (2 * Real.pi * |M 0 1|))

/-- Joint continuity of `lctKernel M hB u` on `ℝ × ℝ`. -/
theorem continuous_lctKernel (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0)
    (u : ℍ) : Continuous (fun p : ℝ × ℝ ↦ lctKernel M hB u p.1 p.2) :=
  continuous_lctKernel_of M hB u continuous_fst continuous_snd

/-- Continuity of `x ↦ lctKernel M hB u x w` in the spatial variable. -/
theorem continuous_lctKernel_left (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0)
    (u : ℍ) (w : ℝ) : Continuous (fun x ↦ lctKernel M hB u x w) :=
  continuous_lctKernel_of M hB u continuous_id continuous_const

/-- Continuity of `w ↦ lctKernel M hB u x w` in the frequency variable. -/
theorem continuous_lctKernel_right (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hB : M 0 1 ≠ 0)
    (u : ℍ) (x : ℝ) : Continuous (fun w ↦ lctKernel M hB u x w) :=
  continuous_lctKernel_of M hB u continuous_const continuous_id

/-! ### 2. Inner and outer chirps, complex splitting, and frequency scaling -/

/-- The inner two-sided quadratic chirp operator associated with `M₁, M₂ ∈ SL(2, ℝ)`
(`M₁ 0 1 ≠ 0`, `M₂ 0 1 ≠ 0`). -/
def qlctInnerChirp (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (_h₁ : M₁ 0 1 ≠ 0) (_h₂ : M₂ 0 1 ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  NormedSpace.exp ((M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2) • quatI) * h x *
    NormedSpace.exp ((M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2) • quatJ)

/-- Definitional expansion of `qlctInnerChirp`. -/
theorem qlctInnerChirp_def (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)) :
    qlctInnerChirp M₁ M₂ h₁ h₂ h x =
      NormedSpace.exp ((M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2) • quatI) *
        h x * NormedSpace.exp ((M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2) • quatJ) := (rfl)

/-- The outer two-sided quadratic chirp operator associated with `M₁, M₂ ∈ SL(2, ℝ)`
(`M₁ 0 1 ≠ 0`, `M₂ 0 1 ≠ 0`). -/
def qlctOuterChirp (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (_h₁ : M₁ 0 1 ≠ 0) (_h₂ : M₂ 0 1 ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℍ) (w : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) •
    (NormedSpace.exp ((M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4) • quatI) * h w *
      NormedSpace.exp ((M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) • quatJ))

/-- Definitional expansion of `qlctOuterChirp`. -/
theorem qlctOuterChirp_def (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℍ) (w : EuclideanSpace ℝ (Fin 2)) :
    qlctOuterChirp M₁ M₂ h₁ h₂ h w =
      (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) •
        (NormedSpace.exp ((M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4) • quatI) * h w *
          NormedSpace.exp ((M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) • quatJ)) := (rfl)

private def qlctInnerChirpInv (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (_h₁ : M₁ 0 1 ≠ 0) (_h₂ : M₂ 0 1 ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  NormedSpace.exp ((-(M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2)) • quatI) * h x *
    NormedSpace.exp ((-(M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2)) • quatJ)

private def qlctOuterChirpInv (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (_h₁ : M₁ 0 1 ≠ 0) (_h₂ : M₂ 0 1 ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℍ) (w : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)) •
    (NormedSpace.exp ((-(M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4)) • quatI) * h w *
      NormedSpace.exp ((-(M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4)) • quatJ))

private lemma qlctInnerChirpInv_qlctInnerChirp (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)) :
    qlctInnerChirpInv M₁ M₂ h₁ h₂ (qlctInnerChirp M₁ M₂ h₁ h₂ h) x = h x := by
  simp only [qlctInnerChirpInv, qlctInnerChirp_def, ← mul_assoc]
  rw [← exp_smul_quatI_add, neg_add_cancel, zero_smul, NormedSpace.exp_zero, one_mul, mul_assoc,
    ← exp_smul_quatJ_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero, mul_one]

private lemma qlctOuterChirpInv_qlctOuterChirp {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℍ) (w : EuclideanSpace ℝ (Fin 2)) :
    qlctOuterChirpInv M₁ M₂ h₁ h₂ (qlctOuterChirp M₁ M₂ h₁ h₂ h) w = h w := by
  have hc : 2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|) ≠ 0 := by positivity
  simp only [qlctOuterChirpInv, qlctOuterChirp_def, mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [mul_one_div_cancel hc, one_smul, ← mul_assoc, ← mul_assoc, ← exp_smul_quatI_add,
    neg_add_cancel, zero_smul, NormedSpace.exp_zero, one_mul, mul_assoc, ← exp_smul_quatJ_add,
    add_neg_cancel, zero_smul, NormedSpace.exp_zero, mul_one]

/-- Pointwise additivity of `qlctInnerChirp`. -/
theorem qlctInnerChirp_add (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f g : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)) :
    qlctInnerChirp M₁ M₂ h₁ h₂ (f + g) x =
      qlctInnerChirp M₁ M₂ h₁ h₂ f x + qlctInnerChirp M₁ M₂ h₁ h₂ g x := by
  simp only [qlctInnerChirp_def, Pi.add_apply, mul_add, add_mul]

/-- Real homogeneity of `qlctInnerChirp`. -/
theorem qlctInnerChirp_smul (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)) :
    qlctInnerChirp M₁ M₂ h₁ h₂ (c • f) x = c • qlctInnerChirp M₁ M₂ h₁ h₂ f x := by
  simp only [qlctInnerChirp_def, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]

/-- Pointwise additivity of `qlctOuterChirp`. -/
theorem qlctOuterChirp_add (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f g : EuclideanSpace ℝ (Fin 2) → ℍ) (w : EuclideanSpace ℝ (Fin 2)) :
    qlctOuterChirp M₁ M₂ h₁ h₂ (f + g) w =
      qlctOuterChirp M₁ M₂ h₁ h₂ f w + qlctOuterChirp M₁ M₂ h₁ h₂ g w := by
  simp only [qlctOuterChirp_def, Pi.add_apply, mul_add, add_mul, smul_add]

/-- Real homogeneity of `qlctOuterChirp`. -/
theorem qlctOuterChirp_smul (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ) (w : EuclideanSpace ℝ (Fin 2)) :
    qlctOuterChirp M₁ M₂ h₁ h₂ (c • f) w = c • qlctOuterChirp M₁ M₂ h₁ h₂ f w := by
  simp only [qlctOuterChirp_def, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]
  exact smul_comm _ c _

/-- `qlctInnerChirp` preserves pointwise quaternion norms. -/
theorem norm_qlctInnerChirp (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖qlctInnerChirp M₁ M₂ h₁ h₂ h x‖ = ‖h x‖ := by
  rw [qlctInnerChirp_def, norm_mul, norm_mul, norm_exp_smul_quatI, norm_exp_smul_quatJ,
    one_mul, mul_one]

/-- `qlctOuterChirp` rescales pointwise quaternion norms by
`1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))`. -/
theorem norm_qlctOuterChirp (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℍ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖qlctOuterChirp M₁ M₂ h₁ h₂ h w‖ =
      1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)) * ‖h w‖ := by
  rw [qlctOuterChirp_def, norm_smul, norm_mul, norm_mul, norm_exp_smul_quatI, norm_exp_smul_quatJ,
    one_mul, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- Complex `+1`-splitting of `qlctInnerChirp`. -/
theorem splitPlusCLM_qlctInnerChirp (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)) :
    splitPlusCLM (qlctInnerChirp M₁ M₂ h₁ h₂ h x) =
      Complex.exp (((M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2 -
          M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2 : ℝ) : ℂ) * Complex.I) * splitPlusCLM (h x) := by
  rw [qlctInnerChirp_def, splitPlusCLM_exp_mul_exp]

/-- Complex `-1`-splitting of `qlctInnerChirp`. -/
theorem splitMinusCLM_qlctInnerChirp (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)) :
    splitMinusCLM (qlctInnerChirp M₁ M₂ h₁ h₂ h x) =
      Complex.exp (((M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2 +
          M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2 : ℝ) : ℂ) * Complex.I) * splitMinusCLM (h x) := by
  rw [qlctInnerChirp_def, splitMinusCLM_exp_mul_exp]

/-- Complex `+1`-splitting of `qlctOuterChirp`. -/
theorem splitPlusCLM_qlctOuterChirp (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℍ) (w : EuclideanSpace ℝ (Fin 2)) :
    splitPlusCLM (qlctOuterChirp M₁ M₂ h₁ h₂ h w) =
      (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) •
        (Complex.exp (((M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 -
            M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 : ℝ) : ℂ) * Complex.I) * splitPlusCLM (h w)) := by
  rw [qlctOuterChirp_def, splitPlusCLM.map_smul, splitPlusCLM_exp_mul_exp,
    show (M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4) -
      (M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) =
      M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 by ring]

/-- Complex `-1`-splitting of `qlctOuterChirp`. -/
theorem splitMinusCLM_qlctOuterChirp (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (h : EuclideanSpace ℝ (Fin 2) → ℍ) (w : EuclideanSpace ℝ (Fin 2)) :
    splitMinusCLM (qlctOuterChirp M₁ M₂ h₁ h₂ h w) =
      (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) •
        (Complex.exp (((M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 +
            M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          splitMinusCLM (h w)) := by
  rw [qlctOuterChirp_def, splitMinusCLM.map_smul, splitMinusCLM_exp_mul_exp,
    show (M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4) +
      (M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) =
      M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 + M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 2 by ring]

/-- Frequency scaling equivalence `w ↦ (w₀ / (2π B₁), w₁ / (2π B₂))` on
`EuclideanSpace ℝ (Fin 2)` for `B₁ = M₁ 0 1 ≠ 0` and `B₂ = M₂ 0 1 ≠ 0`. -/
def qlctScaleEquiv (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun w ↦ WithLp.toLp 2 ![w 0 / (2 * Real.pi * M₁ 0 1), w 1 / (2 * Real.pi * M₂ 0 1)]
      invFun := fun ξ ↦ WithLp.toLp 2 ![2 * Real.pi * M₁ 0 1 * ξ 0, 2 * Real.pi * M₂ 0 1 * ξ 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [add_div]
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [mul_div_assoc]
      left_inv := fun w ↦ by
        have hc₁ : 2 * Real.pi * M₁ 0 1 ≠ 0 := by positivity
        have hc₂ : 2 * Real.pi * M₂ 0 1 ≠ 0 := by positivity
        ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hc₁, mul_div_cancel₀ _ hc₂]
      right_inv := fun ξ ↦ by
        have hc₁ : 2 * Real.pi * M₁ 0 1 ≠ 0 := by positivity
        have hc₂ : 2 * Real.pi * M₂ 0 1 ≠ 0 := by positivity
        ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ hc₁, mul_div_cancel_left₀ _ hc₂] }
  e.toContinuousLinearEquivOfContinuous (LinearMap.continuous_of_finiteDimensional _)

@[simp] theorem qlctScaleEquiv_apply_zero (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) (w : EuclideanSpace ℝ (Fin 2)) :
    qlctScaleEquiv M₁ M₂ h₁ h₂ w 0 = w 0 / (2 * Real.pi * M₁ 0 1) := (rfl)

@[simp] theorem qlctScaleEquiv_apply_one (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) (w : EuclideanSpace ℝ (Fin 2)) :
    qlctScaleEquiv M₁ M₂ h₁ h₂ w 1 = w 1 / (2 * Real.pi * M₂ 0 1) := (rfl)

@[simp] theorem qlctScaleEquiv_symm_apply_zero (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (qlctScaleEquiv M₁ M₂ h₁ h₂).symm ξ 0 = 2 * Real.pi * M₁ 0 1 * ξ 0 := (rfl)

@[simp] theorem qlctScaleEquiv_symm_apply_one (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) :
    (qlctScaleEquiv M₁ M₂ h₁ h₂).symm ξ 1 = 2 * Real.pi * M₂ 0 1 * ξ 1 := (rfl)

private lemma map_volume_diag_cle (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (a b : ℝ) (h0 : T (EuclideanSpace.single 0 1) 0 = a) (h1 : T (EuclideanSpace.single 0 1) 1 = 0)
    (h2 : T (EuclideanSpace.single 1 1) 0 = 0) (h3 : T (EuclideanSpace.single 1 1) 1 = b) :
    Measure.map T (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal |(a * b)⁻¹| • volume := by
  let bas := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet : LinearMap.det (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      a * b := by
    rw [← LinearMap.det_toMatrix bas, Matrix.det_fin_two]
    simp [bas, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_toBasis, h0, h1, h2, h3]
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (LinearEquiv.isUnit_det' T.toLinearEquiv).ne_zero
  change Measure.map T volume = _ at hmap
  rwa [hdet] at hmap

private lemma map_volume_qlctScaleEquiv (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) :
    Measure.map (qlctScaleEquiv M₁ M₂ h₁ h₂) (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|)) • volume := by
  rw [map_volume_diag_cle (qlctScaleEquiv M₁ M₂ h₁ h₂)
    (2 * Real.pi * M₁ 0 1)⁻¹ (2 * Real.pi * M₂ 0 1)⁻¹
    (by simp [div_eq_inv_mul]) (by simp) (by simp) (by simp [div_eq_inv_mul]),
    mul_inv, inv_inv, inv_inv,
    show 2 * Real.pi * M₁ 0 1 * (2 * Real.pi * M₂ 0 1) =
      (2 * Real.pi) ^ 2 * (M₁ 0 1 * M₂ 0 1) by ring, abs_mul, abs_mul,
    abs_of_nonneg (by positivity)]

private lemma map_volume_qlctScaleEquiv_symm (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) :
    Measure.map (qlctScaleEquiv M₁ M₂ h₁ h₂).symm (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal (((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|))⁻¹) • volume := by
  rw [map_volume_diag_cle (qlctScaleEquiv M₁ M₂ h₁ h₂).symm
    (2 * Real.pi * M₁ 0 1) (2 * Real.pi * M₂ 0 1) (by simp) (by simp) (by simp) (by simp),
    abs_inv, show 2 * Real.pi * M₁ 0 1 * (2 * Real.pi * M₂ 0 1) =
      (2 * Real.pi) ^ 2 * (M₁ 0 1 * M₂ 0 1) by ring, abs_mul, abs_mul,
    abs_of_nonneg (by positivity)]

/-- Jacobian change-of-variables formula for the frequency scaling `qlctScaleEquiv`. -/
theorem integral_comp_qlctScaleEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (g : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ w : EuclideanSpace ℝ (Fin 2), g (qlctScaleEquiv M₁ M₂ h₁ h₂ w) =
      ((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|)) • ∫ ξ : EuclideanSpace ℝ (Fin 2), g ξ := by
  have hcov := integral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
    (qlctScaleEquiv M₁ M₂ h₁ h₂).toHomeomorph.toMeasurableEquiv g
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at hcov
  rw [← hcov, map_volume_qlctScaleEquiv M₁ M₂ h₁ h₂, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

/-! ### 3. Two-sided QLCT, inverse, chirp–QFT factorization, and `L¹` properties -/

/-- The two-sided Quaternionic Linear Canonical Transform on `EuclideanSpace ℝ (Fin 2)`. -/
def twoSidedQLCT (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (w : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ∫ x : EuclideanSpace ℝ (Fin 2),
    lctKernel M₁ h₁ quatI (x 0) (w 0) * f x * lctKernel M₂ h₂ quatJ (x 1) (w 1)

/-- The inverse two-sided Quaternionic Linear Canonical Transform on `EuclideanSpace ℝ (Fin 2)`. -/
def twoSidedQLCTInv (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (g : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ∫ w : EuclideanSpace ℝ (Fin 2),
    lctKernel M₁ h₁ (-quatI) (x 0) (w 0) * g w * lctKernel M₂ h₂ (-quatJ) (x 1) (w 1)

/-- Definitional expansion of `twoSidedQLCT`. -/
theorem twoSidedQLCT_def (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (w : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQLCT M₁ M₂ h₁ h₂ f w = ∫ x : EuclideanSpace ℝ (Fin 2),
      lctKernel M₁ h₁ quatI (x 0) (w 0) * f x * lctKernel M₂ h₂ quatJ (x 1) (w 1) := (rfl)

/-- Definitional expansion of `twoSidedQLCTInv`. -/
theorem twoSidedQLCTInv_def (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (g : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQLCTInv M₁ M₂ h₁ h₂ g x = ∫ w : EuclideanSpace ℝ (Fin 2),
      lctKernel M₁ h₁ (-quatI) (x 0) (w 0) * g w * lctKernel M₂ h₂ (-quatJ) (x 1) (w 1) := (rfl)

private lemma continuous_exp_smul_quat {α : Type*} [TopologicalSpace α] {θ : α → ℝ}
    (hθ : Continuous θ) (u : ℍ) : Continuous fun x ↦ NormedSpace.exp (θ x • u) :=
  continuous_exp_quat.comp (hθ.smul (continuous_const : Continuous fun _ : α ↦ u))

private def twoSidedMulQuatCLE (c : ℝ) (hc : c ≠ 0) (α β : ℝ) : ℍ ≃L[ℝ] ℍ where
  toFun q := c • (NormedSpace.exp (α • quatI) * q * NormedSpace.exp (β • quatJ))
  invFun q := c⁻¹ • (NormedSpace.exp ((-α) • quatI) * q * NormedSpace.exp ((-β) • quatJ))
  map_add' p q := by simp [mul_add, add_mul, smul_add]
  map_smul' r q := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]; exact smul_comm c r _
  left_inv q := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [← mul_assoc, ← mul_assoc, ← exp_smul_quatI_add, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, one_mul, mul_assoc, ← exp_smul_quatJ_add, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, mul_one]
  right_inv q := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [← mul_assoc, ← mul_assoc, ← exp_smul_quatI_add, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, one_mul, mul_assoc, ← exp_smul_quatJ_add, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, mul_one]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma twoSidedMulQuatCLE_apply (c : ℝ) (hc : c ≠ 0) (α β : ℝ) (q : ℍ) :
    twoSidedMulQuatCLE c hc α β q =
      c • (NormedSpace.exp (α • quatI) * q * NormedSpace.exp (β • quatJ)) := rfl

private lemma integrable_qlctIntegrand (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : Integrable f volume)
    (w : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      lctKernel M₁ h₁ quatI (x 0) (w 0) * f x * lctKernel M₂ h₂ quatJ (x 1) (w 1)) volume := by
  have hL := (continuous_lctKernel_left M₁ h₁ quatI (w 0)).comp
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hR := (continuous_lctKernel_left M₂ h₂ quatJ (w 1)).comp
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  refine (hf.norm.const_mul (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)))).mono'
    ((hL.aestronglyMeasurable.mul hf.aestronglyMeasurable).mul hR.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_mul, norm_lctKernel re_quatI norm_quatI h₁,
    norm_lctKernel re_quatJ norm_quatJ h₂, mul_assoc, mul_comm ‖f x‖, ← mul_assoc,
    inv_sqrt_mul_inv_sqrt]

private lemma integrable_qlctInnerChirp_iff (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) (h : EuclideanSpace ℝ (Fin 2) → ℍ) :
    Integrable (qlctInnerChirp M₁ M₂ h₁ h₂ h) volume ↔ Integrable h volume := by
  have hL := continuous_exp_smul_quat (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
    M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2) quatI
  have hR := continuous_exp_smul_quat (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
    M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2) quatJ
  have hLi := continuous_exp_smul_quat (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
    -(M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2)) quatI
  have hRi := continuous_exp_smul_quat (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
    -(M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2)) quatJ
  constructor
  · intro hh
    refine hh.norm.mono' ?_ (Eventually.of_forall fun x ↦ by rw [norm_qlctInnerChirp])
    rw [show h = fun x ↦ qlctInnerChirpInv M₁ M₂ h₁ h₂ (qlctInnerChirp M₁ M₂ h₁ h₂ h) x from
      (funext (qlctInnerChirpInv_qlctInnerChirp M₁ M₂ h₁ h₂ h)).symm]
    exact (hLi.aestronglyMeasurable.mul hh.aestronglyMeasurable).mul hRi.aestronglyMeasurable
  · intro hh
    refine hh.norm.mono' ((hL.aestronglyMeasurable.mul hh.aestronglyMeasurable).mul
      hR.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by rw [norm_qlctInnerChirp])

private lemma integrable_qlctOuterChirpInv_comp_symm
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {g : EuclideanSpace ℝ (Fin 2) → ℍ} (hg : Integrable g volume) :
    Integrable (qlctOuterChirpInv M₁ M₂ h₁ h₂ g ∘ (qlctScaleEquiv M₁ M₂ h₁ h₂).symm) volume := by
  have hL := continuous_exp_smul_quat (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦
    -(M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4)) quatI
  have hR := continuous_exp_smul_quat (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦
    -(M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4)) quatJ
  have hinv : Integrable (qlctOuterChirpInv M₁ M₂ h₁ h₂ g) volume := by
    refine (hg.norm.const_mul (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))).mono'
      (((hL.aestronglyMeasurable.mul hg.aestronglyMeasurable).mul
        hR.aestronglyMeasurable).const_smul (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)))
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only [qlctOuterChirpInv]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, norm_mul,
      Quaternion.norm_exp, Quaternion.norm_exp]
    simp
  have hsm := hinv.smul_measure (c := ENNReal.ofReal
    (((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|))⁻¹)) ENNReal.ofReal_ne_top
  rw [← map_volume_qlctScaleEquiv_symm M₁ M₂ h₁ h₂] at hsm
  exact (integrable_map_measure hsm.aestronglyMeasurable
    (qlctScaleEquiv M₁ M₂ h₁ h₂).symm.continuous.measurable.aemeasurable).mp hsm

/-- **Chirp–QFT factorization of the two-sided QLCT**. -/
theorem twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (w : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQLCT M₁ M₂ h₁ h₂ f w =
      qlctOuterChirp M₁ M₂ h₁ h₂ (twoSidedQFT (qlctInnerChirp M₁ M₂ h₁ h₂ f) ∘
        qlctScaleEquiv M₁ M₂ h₁ h₂) w := by
  have hc : 1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)) ≠ 0 := by positivity
  let L := twoSidedMulQuatCLE (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) hc
    (M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4)
    (M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4)
  rw [twoSidedQLCT_def, qlctOuterChirp_def]; dsimp only [Function.comp_apply]; rw [twoSidedQFT_def]
  change _ = L (∫ x : EuclideanSpace ℝ (Fin 2), _)
  rw [← L.integral_comp_comm (μ := volume)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [L]
  rw [twoSidedMulQuatCLE_apply, lctKernel_def, lctKernel_def, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, smul_smul, mul_comm (1 / Real.sqrt (2 * Real.pi * |M₂ 0 1|)),
    inv_sqrt_mul_inv_sqrt]
  congr 1
  have hexp₁ : M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2 - x 0 * w 0 / M₁ 0 1 +
      M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4 =
      (M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4) +
        (-(2 * Real.pi * x 0 * qlctScaleEquiv M₁ M₂ h₁ h₂ w 0)) +
        (M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2) := by
    rw [qlctScaleEquiv_apply_zero]; field_simp [h₁]; ring
  have hexp₂ : M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2 - x 1 * w 1 / M₂ 0 1 +
      M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4 =
      (M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2) +
        (-(2 * Real.pi * x 1 * qlctScaleEquiv M₁ M₂ h₁ h₂ w 1)) +
        (M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) := by
    rw [qlctScaleEquiv_apply_one]; field_simp [h₂]; ring
  rw [hexp₁, hexp₂, exp_smul_quatI_add, exp_smul_quatI_add, exp_smul_quatJ_add,
    exp_smul_quatJ_add, qlctInnerChirp_def]
  simp only [mul_assoc]

private lemma twoSidedQLCTInv_eq_qlctInnerChirpInv_twoSidedQFTInv
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (g : EuclideanSpace ℝ (Fin 2) → ℍ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQLCTInv M₁ M₂ h₁ h₂ g x =
      qlctInnerChirpInv M₁ M₂ h₁ h₂
        (twoSidedQFTInv (qlctOuterChirpInv M₁ M₂ h₁ h₂ g ∘
          (qlctScaleEquiv M₁ M₂ h₁ h₂).symm)) x := by
  let H := qlctOuterChirpInv M₁ M₂ h₁ h₂ g
  let L := twoSidedMulQuatCLE 1 one_ne_zero
    (-(M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2)) (-(M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2))
  have hc_ne : (2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|) ≠ 0 := by positivity
  have hinv_c : 1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)) *
      (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))⁻¹ =
      ((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|))⁻¹ := by
    rw [one_div, ← mul_inv]; congr 1
    rw [show 2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|) *
        (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)) =
        (2 * Real.pi) ^ 2 * (Real.sqrt (|M₁ 0 1| * |M₂ 0 1|) ^ 2) by ring,
      Real.sq_sqrt (by positivity)]
  have hL_eq (q : ℍ) :
      NormedSpace.exp (-(M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2) • quatI) * q *
        NormedSpace.exp (-(M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2) • quatJ) = L q := by
    rw [twoSidedMulQuatCLE_apply, one_smul, neg_smul, neg_smul]
  rw [twoSidedQLCTInv_def, qlctInnerChirpInv, twoSidedQFTInv_def, hL_eq,
    ← L.integral_comp_comm (μ := volume)]
  have hcov := integral_comp_qlctScaleEquiv h₁ h₂ (fun ξ ↦ L
    (NormedSpace.exp ((2 * Real.pi * x 0 * ξ 0) • quatI) *
      (H ∘ (qlctScaleEquiv M₁ M₂ h₁ h₂).symm) ξ *
      NormedSpace.exp ((2 * Real.pi * x 1 * ξ 1) • quatJ)))
  have hcov_eq := congrArg (((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|))⁻¹ • ·) hcov
  dsimp only at hcov_eq; rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hcov_eq
  rw [← hcov_eq, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only [L, Function.comp_apply]
  rw [twoSidedMulQuatCLE_apply, one_smul, (qlctScaleEquiv M₁ M₂ h₁ h₂).symm_apply_apply w,
    lctKernel_def, lctKernel_def, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
    mul_comm (1 / Real.sqrt (2 * Real.pi * |M₂ 0 1|)), inv_sqrt_mul_inv_sqrt]
  have hgw : g w = (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))⁻¹ •
      (NormedSpace.exp ((M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4) • quatI) * H w *
        NormedSpace.exp ((M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) • quatJ)) := by
    dsimp only [H, qlctOuterChirpInv]
    rw [mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
      ← mul_assoc, ← mul_assoc, ← exp_smul_quatI_add, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, one_mul, mul_assoc, ← exp_smul_quatJ_add, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, mul_one]
  rw [hgw, mul_smul_comm, smul_mul_assoc, smul_smul, hinv_c]; congr 1
  have hexp₁ : (M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2 - x 0 * w 0 / M₁ 0 1 +
      M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4) • (-quatI) =
      ((-(M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2)) +
        (2 * Real.pi * x 0 * qlctScaleEquiv M₁ M₂ h₁ h₂ w 0) +
        (-(M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4))) • quatI := by
    rw [smul_neg, ← neg_smul, qlctScaleEquiv_apply_zero]; congr 1; field_simp [h₁]; ring
  have hexp₂ : (M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2 - x 1 * w 1 / M₂ 0 1 +
      M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) • (-quatJ) =
      ((-(M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4)) +
        (2 * Real.pi * x 1 * qlctScaleEquiv M₁ M₂ h₁ h₂ w 1) +
        (-(M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2))) • quatJ := by
    rw [smul_neg, ← neg_smul, qlctScaleEquiv_apply_one]; congr 1; field_simp [h₂]; ring
  rw [hexp₁, hexp₂, exp_smul_quatI_add, exp_smul_quatI_add, exp_smul_quatJ_add,
    exp_smul_quatJ_add]
  simp only [mul_assoc]
  rw [← mul_assoc (NormedSpace.exp ((-(M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4)) • quatI)),
    ← exp_smul_quatI_add, neg_add_cancel, zero_smul, NormedSpace.exp_zero, one_mul,
    ← mul_assoc (NormedSpace.exp ((M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) • quatJ)),
    ← exp_smul_quatJ_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_mul]

section QLCTBasic

variable {f g : EuclideanSpace ℝ (Fin 2) → ℍ}

/-- Additivity of `twoSidedQLCT` on integrable functions. -/
theorem twoSidedQLCT_add (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (hf : Integrable f volume) (hg : Integrable g volume) (w : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQLCT M₁ M₂ h₁ h₂ (f + g) w =
      twoSidedQLCT M₁ M₂ h₁ h₂ f w + twoSidedQLCT M₁ M₂ h₁ h₂ g w := by
  rw [twoSidedQLCT_def, twoSidedQLCT_def, twoSidedQLCT_def,
    ← integral_add (integrable_qlctIntegrand M₁ M₂ h₁ h₂ hf w)
      (integrable_qlctIntegrand M₁ M₂ h₁ h₂ hg w)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [mul_add, add_mul])

/-- Real homogeneity of `twoSidedQLCT`. -/
theorem twoSidedQLCT_smul (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℍ) (w : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQLCT M₁ M₂ h₁ h₂ (c • f) w = c • twoSidedQLCT M₁ M₂ h₁ h₂ f w := by
  rw [twoSidedQLCT_def, twoSidedQLCT_def, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)

/-- The `L¹ → L^∞` bound for `twoSidedQLCT`. -/
theorem norm_twoSidedQLCT_le (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℍ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ ≤
      1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)) *
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ := by
  rw [twoSidedQLCT_def, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
  dsimp only
  rw [norm_mul, norm_mul, norm_lctKernel re_quatI norm_quatI h₁,
    norm_lctKernel re_quatJ norm_quatJ h₂, mul_assoc, mul_comm ‖f x‖, ← mul_assoc,
    inv_sqrt_mul_inv_sqrt]

/-- Almost-everywhere equal functions have the same two-sided QLCT. -/
theorem twoSidedQLCT_congr_ae (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (h : f =ᵐ[volume] g) (w : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQLCT M₁ M₂ h₁ h₂ f w = twoSidedQLCT M₁ M₂ h₁ h₂ g w := by
  rw [twoSidedQLCT_def, twoSidedQLCT_def]
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Almost-everywhere equal functions have the same inverse two-sided QLCT. -/
theorem twoSidedQLCTInv_congr_ae (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (h : f =ᵐ[volume] g) (x : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQLCTInv M₁ M₂ h₁ h₂ f x = twoSidedQLCTInv M₁ M₂ h₁ h₂ g x := by
  rw [twoSidedQLCTInv_def, twoSidedQLCTInv_def]
  exact integral_congr_ae (h.mono fun w hw ↦ by dsimp only; rw [hw])

/-- Continuity of `twoSidedQLCT M₁ M₂ h₁ h₂ f` for `f ∈ L¹(ℝ², ℍ)`. -/
theorem continuous_twoSidedQLCT (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (hf : Integrable f volume) : Continuous (twoSidedQLCT M₁ M₂ h₁ h₂ f) := by
  rw [show twoSidedQLCT M₁ M₂ h₁ h₂ f = fun w ↦
      (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) •
        (NormedSpace.exp ((M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4) • quatI) *
          twoSidedQFT (qlctInnerChirp M₁ M₂ h₁ h₂ f) (qlctScaleEquiv M₁ M₂ h₁ h₂ w) *
          NormedSpace.exp ((M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) • quatJ)) from
      funext fun w ↦ by
        rw [twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT h₁ h₂ f w, qlctOuterChirp_def]; rfl]
  have hqft := (continuous_twoSidedQFT
    ((integrable_qlctInnerChirp_iff M₁ M₂ h₁ h₂ f).mpr hf)).comp
    (qlctScaleEquiv M₁ M₂ h₁ h₂).continuous
  have hL := continuous_exp_smul_quat
    (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦
      M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4) quatI
  have hR := continuous_exp_smul_quat
    (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin 2) ↦
      M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) quatJ
  exact ((hL.mul hqft).mul hR).const_smul
    (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)))

/-- Continuity of `twoSidedQLCTInv M₁ M₂ h₁ h₂ g` for `g ∈ L¹(ℝ², ℍ)`. -/
theorem continuous_twoSidedQLCTInv (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (hg : Integrable g volume) : Continuous (twoSidedQLCTInv M₁ M₂ h₁ h₂ g) := by
  rw [show twoSidedQLCTInv M₁ M₂ h₁ h₂ g = fun x ↦
      qlctInnerChirpInv M₁ M₂ h₁ h₂ (twoSidedQFTInv (qlctOuterChirpInv M₁ M₂ h₁ h₂ g ∘
        (qlctScaleEquiv M₁ M₂ h₁ h₂).symm)) x from
      funext (twoSidedQLCTInv_eq_qlctInnerChirpInv_twoSidedQFTInv h₁ h₂ g)]
  have hqft := continuous_twoSidedQFTInv (integrable_qlctOuterChirpInv_comp_symm h₁ h₂ hg)
  have hL := continuous_exp_smul_quat
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      -(M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2)) quatI
  have hR := continuous_exp_smul_quat
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      -(M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2)) quatJ
  exact (hL.mul hqft).mul hR

end QLCTBasic

/-! ### 4. Unitary `L²` extension, Plancherel, and inversion -/

private lemma integral_norm_sq_eq_lp_norm_sq
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ∫ x, ‖f x‖ ^ 2 = ‖f‖ ^ 2 := by
  have h1 : ‖f‖ = (∫ x, ‖f x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ by positivity)
      ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable]
    congr 2; refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  rw [h1, integral_congr_ae (Eventually.of_forall fun x ↦ Real.rpow_two ‖f x‖),
    ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]; norm_num

private lemma memLp_chirpPhase (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) :
    MemLp (fun x ↦ NormedSpace.exp (θ₁ x • quatI) * f x * NormedSpace.exp (θ₂ x • quatJ))
      2 volume :=
  hf.norm.mono'
    (((continuous_exp_smul_quat hθ₁ quatI).aestronglyMeasurable.mul hf.aestronglyMeasurable).mul
      (continuous_exp_smul_quat hθ₂ quatJ).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul, norm_mul, norm_exp_smul_quatI, norm_exp_smul_quatJ, one_mul, mul_one])

private def chirpPhaseL2Fun (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (memLp_chirpPhase θ₁ θ₂ hθ₁ hθ₂ (Lp.memLp f)).toLp
    (fun x ↦ NormedSpace.exp (θ₁ x • quatI) * f x * NormedSpace.exp (θ₂ x • quatJ))

private lemma coeFn_chirpPhaseL2Fun (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ f) =ᵐ[volume]
      fun x ↦ NormedSpace.exp (θ₁ x • quatI) * f x * NormedSpace.exp (θ₂ x • quatJ) :=
  (memLp_chirpPhase θ₁ θ₂ hθ₁ hθ₂ (Lp.memLp f)).coeFn_toLp

private def chirpPhaseL2 (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) where
  toFun := chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂
  invFun := chirpPhaseL2Fun (fun x ↦ -θ₁ x) (fun x ↦ -θ₂ x) hθ₁.neg hθ₂.neg
  map_add' f g := by
    ext1
    filter_upwards [coeFn_chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ (f + g),
      coeFn_chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ f, coeFn_chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ g,
      Lp.coeFn_add f g,
      Lp.coeFn_add (chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ f) (chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ g)]
      with x hfg hf hg h1 h2
    rw [hfg, h2, Pi.add_apply, hf, hg, h1, Pi.add_apply, mul_add, add_mul]
  map_smul' r f := by
    ext1
    filter_upwards [coeFn_chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ (r • f),
      coeFn_chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ f, Lp.coeFn_smul r f,
      Lp.coeFn_smul r (chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ f)] with x hrf hf h1 h2
    simp only [RingHom.id_apply]
    rw [hrf, h2, Pi.smul_apply, hf, h1, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]
  left_inv f := by
    ext1
    filter_upwards [coeFn_chirpPhaseL2Fun (fun x ↦ -θ₁ x) (fun x ↦ -θ₂ x) hθ₁.neg hθ₂.neg _,
      coeFn_chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ f] with x h1 h2
    rw [h1, h2, ← mul_assoc, ← mul_assoc, ← exp_smul_quatI_add, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, one_mul, mul_assoc, ← exp_smul_quatJ_add, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, mul_one]
  right_inv g := by
    ext1
    filter_upwards [coeFn_chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ _,
      coeFn_chirpPhaseL2Fun (fun x ↦ -θ₁ x) (fun x ↦ -θ₂ x) hθ₁.neg hθ₂.neg g] with x h1 h2
    rw [h1, h2, ← mul_assoc, ← mul_assoc, ← exp_smul_quatI_add, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, one_mul, mul_assoc, ← exp_smul_quatJ_add, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero, mul_one]
  norm_map' f := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let fp := chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ f
    change ‖fp‖ ^ 2 = ‖f‖ ^ 2
    rw [← integral_norm_sq_eq_lp_norm_sq fp, ← integral_norm_sq_eq_lp_norm_sq f]
    refine integral_congr_ae (coeFn_chirpPhaseL2Fun θ₁ θ₂ hθ₁ hθ₂ f |>.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, norm_mul, norm_mul, norm_exp_smul_quatI, norm_exp_smul_quatJ,
      one_mul, mul_one]

private def qlctInnerChirpL2 (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (_h₁ : M₁ 0 1 ≠ 0) (_h₂ : M₂ 0 1 ≠ 0) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  chirpPhaseL2 (fun x ↦ M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2)
    (fun x ↦ M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2) (by fun_prop) (by fun_prop)

private def qlctOuterChirpExpsL2 (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (_h₁ : M₁ 0 1 ≠ 0) (_h₂ : M₂ 0 1 ≠ 0) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  chirpPhaseL2 (fun w ↦ M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4)
    (fun w ↦ M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) (by fun_prop) (by fun_prop)

private lemma coeFn_qlctInnerChirpL2 (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(qlctInnerChirpL2 M₁ M₂ h₁ h₂ f) =ᵐ[volume] qlctInnerChirp M₁ M₂ h₁ h₂ f :=
  coeFn_chirpPhaseL2Fun _ _ (by fun_prop) (by fun_prop) f

private lemma coeFn_qlctInnerChirpL2_symm (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑((qlctInnerChirpL2 M₁ M₂ h₁ h₂).symm g) =ᵐ[volume] qlctInnerChirpInv M₁ M₂ h₁ h₂ g :=
  coeFn_chirpPhaseL2Fun _ _ (by fun_prop) (by fun_prop) g

private lemma coeFn_qlctOuterChirpExpsL2 (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (_h₁ : M₁ 0 1 ≠ 0) (_h₂ : M₂ 0 1 ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(qlctOuterChirpExpsL2 M₁ M₂ _h₁ _h₂ f) =ᵐ[volume] fun w ↦
      NormedSpace.exp ((M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4) • quatI) * f w *
        NormedSpace.exp ((M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) • quatJ) :=
  coeFn_chirpPhaseL2Fun _ _ (by fun_prop) (by fun_prop) f

private lemma coeFn_qlctOuterChirpExpsL2_symm (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (_h₁ : M₁ 0 1 ≠ 0) (_h₂ : M₂ 0 1 ≠ 0)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑((qlctOuterChirpExpsL2 M₁ M₂ _h₁ _h₂).symm g) =ᵐ[volume] fun w ↦
      NormedSpace.exp ((-(M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4)) • quatI) * g w *
        NormedSpace.exp ((-(M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4)) • quatJ) :=
  coeFn_chirpPhaseL2Fun _ _ (by fun_prop) (by fun_prop) g

private def qlctScaleL2 (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  let σ := qlctScaleEquiv M₁ M₂ h₁ h₂
  let c : ℝ := 1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))
  have hc_pos : 0 < c := by positivity
  let P : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃L[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    Lp.compEquivOfMapLeSmul ℝ σ.continuous.measurable.aemeasurable ENNReal.ofReal_ne_top
      (map_volume_qlctScaleEquiv M₁ M₂ h₁ h₂).le
      σ.symm.continuous.measurable.aemeasurable ENNReal.ofReal_ne_top
      (map_volume_qlctScaleEquiv_symm M₁ M₂ h₁ h₂).le
      σ.symm_apply_apply σ.apply_symm_apply
  { P.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ _ _ hc_pos.ne') with
    norm_map' f := by
      have hae : (P f : EuclideanSpace ℝ (Fin 2) → ℍ) =ᵐ[volume] fun w ↦ f (σ w) := by
        rw [Lp.compEquivOfMapLeSmul_apply]; exact Lp.coeFn_compOfMapLeSmul _ _ _ f
      have hPsq : ∫ w, ‖P f w‖ ^ 2 = ∫ w, ‖f (σ w)‖ ^ 2 :=
        integral_congr_ae (hae.mono fun w hw ↦ by dsimp only; rw [hw])
      have hcov : ∫ w : EuclideanSpace ℝ (Fin 2), ‖f (σ w)‖ ^ 2 =
          ((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|)) * ∫ ξ, ‖f ξ‖ ^ 2 := by
        simpa only [smul_eq_mul] using integral_comp_qlctScaleEquiv h₁ h₂ (fun ξ ↦ ‖f ξ‖ ^ 2)
      have hcancel : c ^ 2 * ((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|)) = 1 := by
        dsimp only [c]
        rw [one_div, inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀]
        positivity
      have hsq : ‖c • P f‖ ^ 2 = ‖f‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, mul_pow,
          ← integral_norm_sq_eq_lp_norm_sq (P f), hPsq, hcov, integral_norm_sq_eq_lp_norm_sq f,
          ← mul_assoc, hcancel, one_mul]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma coeFn_qlctScaleL2 (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑(qlctScaleL2 M₁ M₂ h₁ h₂ f) =ᵐ[volume] fun w ↦
      (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) •
        f (qlctScaleEquiv M₁ M₂ h₁ h₂ w) := by
  let c : ℝ := 1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))
  let P0 : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    Lp.compOfMapLeSmul ℝ (qlctScaleEquiv M₁ M₂ h₁ h₂).continuous.measurable.aemeasurable
      ENNReal.ofReal_ne_top (map_volume_qlctScaleEquiv M₁ M₂ h₁ h₂).le f
  have h1 : qlctScaleL2 M₁ M₂ h₁ h₂ f = c • P0 := by
    simp only [qlctScaleL2, LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.smulOfNeZero_apply,
      Lp.compEquivOfMapLeSmul_apply]; rfl
  rw [h1]
  filter_upwards [Lp.coeFn_smul c P0,
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ)
      (qlctScaleEquiv M₁ M₂ h₁ h₂).continuous.measurable.aemeasurable
      ENNReal.ofReal_ne_top (map_volume_qlctScaleEquiv M₁ M₂ h₁ h₂).le f] with w hw1 hw2
  rw [hw1, Pi.smul_apply, hw2, Function.comp_apply]

private lemma coeFn_qlctScaleL2_symm (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ⇑((qlctScaleL2 M₁ M₂ h₁ h₂).symm g) =ᵐ[volume] fun ξ ↦
      (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)) •
        g ((qlctScaleEquiv M₁ M₂ h₁ h₂).symm ξ) := by
  let σ := qlctScaleEquiv M₁ M₂ h₁ h₂
  let Pinv : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    Lp.compOfMapLeSmul (E := ℍ) (p := 2) ℝ σ.symm.continuous.measurable.aemeasurable
      ENNReal.ofReal_ne_top (map_volume_qlctScaleEquiv_symm M₁ M₂ h₁ h₂).le g
  have hsymm : (qlctScaleL2 M₁ M₂ h₁ h₂).symm g =
      (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)) • Pinv := by
    apply (qlctScaleL2 M₁ M₂ h₁ h₂).injective
    rw [LinearIsometryEquiv.apply_symm_apply]; ext1
    have hqmp : QuasiMeasurePreserving σ volume volume :=
      ⟨σ.continuous.measurable.aemeasurable, by
        rw [map_volume_qlctScaleEquiv M₁ M₂ h₁ h₂]
        exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _⟩
    filter_upwards [coeFn_qlctScaleL2 M₁ M₂ h₁ h₂ _,
      hqmp.ae_eq_comp (Lp.coeFn_smul (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)) Pinv),
      hqmp.ae_eq_comp (Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ)
        σ.symm.continuous.measurable.aemeasurable
        ENNReal.ofReal_ne_top (map_volume_qlctScaleEquiv_symm M₁ M₂ h₁ h₂).le g)]
      with w hw1 hw2 hw3
    dsimp only [Function.comp_apply] at hw2 hw3
    rw [hw1, hw2, Pi.smul_apply, hw3, σ.symm_apply_apply, smul_smul,
      one_div_mul_cancel (by positivity), one_smul]
  rw [hsymm]
  filter_upwards [Lp.coeFn_smul (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)) Pinv,
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) σ.symm.continuous.measurable.aemeasurable
      ENNReal.ofReal_ne_top (map_volume_qlctScaleEquiv_symm M₁ M₂ h₁ h₂).le g] with ξ hξ1 hξ2
  rw [hξ1, Pi.smul_apply, hξ2, Function.comp_apply]

/-- The unitary `L²` extension of the two-sided Quaternionic Linear Canonical Transform as an
`ℝ`-linear isometry equivalence `Lp ℍ 2 volume ≃ₗᵢ[ℝ] Lp ℍ 2 volume`. -/
def twoSidedQLCTL2 (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℝ]
      Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (qlctInnerChirpL2 M₁ M₂ h₁ h₂).trans
    (twoSidedQFTL2.trans ((qlctScaleL2 M₁ M₂ h₁ h₂).trans (qlctOuterChirpExpsL2 M₁ M₂ h₁ h₂)))

/-- `twoSidedQLCTL2` preserves the `L²` norm. -/
theorem norm_twoSidedQLCTL2 {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f‖ = ‖f‖ :=
  (twoSidedQLCTL2 M₁ M₂ h₁ h₂).norm_map f

/-- Plancherel's `L²` norm-squared identity for `twoSidedQLCTL2`. -/
theorem integral_norm_twoSidedQLCTL2_sq {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ∫ w, ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ f w‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [integral_norm_sq_eq_lp_norm_sq, integral_norm_sq_eq_lp_norm_sq, norm_twoSidedQLCTL2]

private lemma four_mul_re_quatL2Inner
    {f g : EuclideanSpace ℝ (Fin 2) → ℍ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    4 * (quatL2Inner volume f g).re =
      (∫ x, ‖f x + g x‖ ^ 2) - ∫ x, ‖f x - g x‖ ^ 2 := by
  let reCLM : ℍ →L[ℝ] ℝ :=
    (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)).mkContinuous 1 fun q ↦ by
      rw [one_mul, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, norm_eq_sqrt_real_inner, inner_self,
        normSq_def']
      simp only [QuaternionAlgebra.reₗ_apply]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK])
  have hprod : Integrable (fun x ↦ f x * star (g x)) volume := by
    refine ((hf.integrable_norm_pow two_ne_zero).add (hg.integrable_norm_pow two_ne_zero)).mono'
      (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable.star) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Quaternion.norm_star]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖f x‖ - ‖g x‖), sq_nonneg ‖f x‖, sq_nonneg ‖g x‖]
  have hcomm : (quatL2Inner volume f g).re = ∫ x, (f x * star (g x)).re := by
    rw [quatL2Inner_def]; change reCLM (∫ x, f x * star (g x)) = ∫ x, reCLM (f x * star (g x))
    exact (reCLM.integral_comp_comm hprod).symm
  have hint_add : Integrable (fun x ↦ ‖f x + g x‖ ^ 2) volume :=
    ((hf.add hg).integrable_norm_pow two_ne_zero).congr
      (Eventually.of_forall fun x ↦ by dsimp only; simp)
  have hint_sub : Integrable (fun x ↦ ‖f x - g x‖ ^ 2) volume :=
    ((hf.sub hg).integrable_norm_pow two_ne_zero).congr
      (Eventually.of_forall fun x ↦ by dsimp only; simp)
  rw [hcomm, ← integral_const_mul, ← integral_sub hint_add hint_sub]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
  cases f x; cases g x
  rw [sq, sq, ← normSq_eq_norm_mul_self, ← normSq_eq_norm_mul_self, normSq_def', normSq_def']
  simp; ring

/-- Preservation of the real part of the quaternionic `L²` inner product under `twoSidedQLCTL2`. -/
theorem re_quatL2Inner_twoSidedQLCTL2_eq {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f g : Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    (quatL2Inner volume (twoSidedQLCTL2 M₁ M₂ h₁ h₂ f)
        (twoSidedQLCTL2 M₁ M₂ h₁ h₂ g)).re =
      (quatL2Inner volume f g).re := by
  let T := twoSidedQLCTL2 M₁ M₂ h₁ h₂
  have h4T := four_mul_re_quatL2Inner (Lp.memLp (T f)) (Lp.memLp (T g))
  have h4 := four_mul_re_quatL2Inner (Lp.memLp f) (Lp.memLp g)
  have hadd : ∫ x, ‖T f x + T g x‖ ^ 2 = ∫ x, ‖f x + g x‖ ^ 2 := by
    have hL : (fun x ↦ ‖T f x + T g x‖ ^ 2) =ᵐ[volume] fun x ↦ ‖T (f + g) x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_add (T f) (T g)] with x hx
      rw [← Pi.add_apply, ← hx, ← map_add T f g]
    rw [integral_congr_ae hL, integral_norm_twoSidedQLCTL2_sq h₁ h₂ (f + g)]
    exact integral_congr_ae
      (Lp.coeFn_add f g |>.mono fun x hx ↦ by dsimp only; rw [hx, Pi.add_apply])
  have hsub : ∫ x, ‖T f x - T g x‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 := by
    have hL : (fun x ↦ ‖T f x - T g x‖ ^ 2) =ᵐ[volume] fun x ↦ ‖T (f - g) x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (T f) (T g)] with x hx
      rw [← Pi.sub_apply, ← hx, ← map_sub T f g]
    rw [integral_congr_ae hL, integral_norm_twoSidedQLCTL2_sq h₁ h₂ (f - g)]
    exact integral_congr_ae
      (Lp.coeFn_sub f g |>.mono fun x hx ↦ by dsimp only; rw [hx, Pi.sub_apply])
  rw [hadd, hsub, ← h4] at h4T
  linarith

/-- On `L¹ ∩ L²`, `twoSidedQLCTL2` agrees almost everywhere with `twoSidedQLCT`. -/
theorem coeFn_twoSidedQLCTL2_toLp {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ⇑(twoSidedQLCTL2 M₁ M₂ h₁ h₂ (hf₂.toLp f)) =ᵐ[volume] twoSidedQLCT M₁ M₂ h₁ h₂ f := by
  have h_in_int := (integrable_qlctInnerChirp_iff M₁ M₂ h₁ h₂ f).mpr hf₁
  have h_in_mem : MemLp (qlctInnerChirp M₁ M₂ h₁ h₂ f) 2 volume :=
    memLp_chirpPhase _ _ (by fun_prop) (by fun_prop) hf₂
  have h_in_lp : qlctInnerChirpL2 M₁ M₂ h₁ h₂ (hf₂.toLp f) =
      h_in_mem.toLp (qlctInnerChirp M₁ M₂ h₁ h₂ f) := by
    ext1
    filter_upwards [coeFn_qlctInnerChirpL2 M₁ M₂ h₁ h₂ (hf₂.toLp f),
      hf₂.coeFn_toLp, h_in_mem.coeFn_toLp] with x hx1 hx2 hx3
    rw [hx1, qlctInnerChirp_def, hx2, hx3, qlctInnerChirp_def]
  have h_qft : ⇑(twoSidedQFTL2 (qlctInnerChirpL2 M₁ M₂ h₁ h₂ (hf₂.toLp f))) =ᵐ[volume]
      twoSidedQFT (qlctInnerChirp M₁ M₂ h₁ h₂ f) := by
    rw [h_in_lp]; exact coeFn_twoSidedQFTL2_toLp h_in_int h_in_mem
  have hqmp : QuasiMeasurePreserving (qlctScaleEquiv M₁ M₂ h₁ h₂) volume volume :=
    ⟨(qlctScaleEquiv M₁ M₂ h₁ h₂).continuous.measurable.aemeasurable, by
      rw [map_volume_qlctScaleEquiv M₁ M₂ h₁ h₂]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _⟩
  filter_upwards [coeFn_qlctOuterChirpExpsL2 M₁ M₂ h₁ h₂ (qlctScaleL2 M₁ M₂ h₁ h₂
      (twoSidedQFTL2 (qlctInnerChirpL2 M₁ M₂ h₁ h₂ (hf₂.toLp f)))),
    coeFn_qlctScaleL2 M₁ M₂ h₁ h₂ (twoSidedQFTL2 (qlctInnerChirpL2 M₁ M₂ h₁ h₂ (hf₂.toLp f))),
    hqmp.ae_eq_comp h_qft] with w hw_out hw_sc hw_qft
  dsimp only [Function.comp_apply] at hw_qft
  change (qlctOuterChirpExpsL2 M₁ M₂ h₁ h₂ (qlctScaleL2 M₁ M₂ h₁ h₂
      (twoSidedQFTL2 (qlctInnerChirpL2 M₁ M₂ h₁ h₂ (hf₂.toLp f))))) w =
    twoSidedQLCT M₁ M₂ h₁ h₂ f w
  rw [hw_out, hw_sc, hw_qft, mul_smul_comm, smul_mul_assoc]
  change qlctOuterChirp M₁ M₂ h₁ h₂ (twoSidedQFT (qlctInnerChirp M₁ M₂ h₁ h₂ f) ∘
    qlctScaleEquiv M₁ M₂ h₁ h₂) w = twoSidedQLCT M₁ M₂ h₁ h₂ f w
  rw [← twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT h₁ h₂ f w]

/-- On `L¹ ∩ L²`, `(twoSidedQLCTL2 M₁ M₂ h₁ h₂).symm` agrees almost everywhere with
`twoSidedQLCTInv`. -/
theorem coeFn_twoSidedQLCTL2_symm_toLp {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {g : EuclideanSpace ℝ (Fin 2) → ℍ} (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ⇑((twoSidedQLCTL2 M₁ M₂ h₁ h₂).symm (hg₂.toLp g)) =ᵐ[volume]
      twoSidedQLCTInv M₁ M₂ h₁ h₂ g := by
  let H := qlctOuterChirpInv M₁ M₂ h₁ h₂ g ∘ (qlctScaleEquiv M₁ M₂ h₁ h₂).symm
  have hH₁ : Integrable H volume := integrable_qlctOuterChirpInv_comp_symm h₁ h₂ hg₁
  have hH₂ : MemLp H 2 volume := by
    have h_inv : MemLp (qlctOuterChirpInv M₁ M₂ h₁ h₂ g) 2 volume :=
      (memLp_chirpPhase (fun w ↦ -(M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4))
        (fun w ↦ -(M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4))
        (by fun_prop) (by fun_prop) hg₂).const_smul
        (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))
    have he := (qlctScaleEquiv M₁ M₂ h₁ h₂).symm.toHomeomorph.measurableEmbedding
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
    change eLpNorm (qlctOuterChirpInv M₁ M₂ h₁ h₂ g ∘
        ⇑(qlctScaleEquiv M₁ M₂ h₁ h₂).symm.toHomeomorph) 2 volume < ∞
    rw [← he.eLpNorm_map_measure]
    change eLpNorm (qlctOuterChirpInv M₁ M₂ h₁ h₂ g) 2
      (Measure.map (qlctScaleEquiv M₁ M₂ h₁ h₂).symm volume) < ∞
    rw [map_volume_qlctScaleEquiv_symm M₁ M₂ h₁ h₂, eLpNorm_smul_measure_of_ne_zero
      (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity), smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top)
      h_inv.eLpNorm_lt_top
  have hqmp : QuasiMeasurePreserving (qlctScaleEquiv M₁ M₂ h₁ h₂).symm volume volume :=
    ⟨(qlctScaleEquiv M₁ M₂ h₁ h₂).symm.continuous.measurable.aemeasurable, by
      rw [map_volume_qlctScaleEquiv_symm M₁ M₂ h₁ h₂]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _⟩
  have h_sc_symm : (qlctScaleL2 M₁ M₂ h₁ h₂).symm
      ((qlctOuterChirpExpsL2 M₁ M₂ h₁ h₂).symm (hg₂.toLp g)) = hH₂.toLp H := by
    ext1
    filter_upwards [coeFn_qlctScaleL2_symm M₁ M₂ h₁ h₂ _,
      hqmp.ae_eq_comp (coeFn_qlctOuterChirpExpsL2_symm M₁ M₂ h₁ h₂ (hg₂.toLp g)),
      hqmp.ae_eq_comp hg₂.coeFn_toLp, hH₂.coeFn_toLp] with ξ h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h2 h3
    rw [h1, h2, h3, h4]
    rfl
  have h_qft_inv : ⇑(twoSidedQFTL2.symm ((qlctScaleL2 M₁ M₂ h₁ h₂).symm
      ((qlctOuterChirpExpsL2 M₁ M₂ h₁ h₂).symm (hg₂.toLp g)))) =ᵐ[volume] twoSidedQFTInv H := by
    rw [h_sc_symm]; exact coeFn_twoSidedQFTL2_symm_toLp hH₁ hH₂
  filter_upwards [coeFn_qlctInnerChirpL2_symm M₁ M₂ h₁ h₂
      (twoSidedQFTL2.symm ((qlctScaleL2 M₁ M₂ h₁ h₂).symm
        ((qlctOuterChirpExpsL2 M₁ M₂ h₁ h₂).symm (hg₂.toLp g)))), h_qft_inv] with x hx1 hx2
  change ((qlctInnerChirpL2 M₁ M₂ h₁ h₂).symm (twoSidedQFTL2.symm ((qlctScaleL2 M₁ M₂ h₁ h₂).symm
    ((qlctOuterChirpExpsL2 M₁ M₂ h₁ h₂).symm (hg₂.toLp g))))) x = twoSidedQLCTInv M₁ M₂ h₁ h₂ g x
  rw [hx1]
  simp only [qlctInnerChirpInv]
  rw [hx2]
  exact (twoSidedQLCTInv_eq_qlctInnerChirpInv_twoSidedQFTInv h₁ h₂ g x).symm

section PlancherelInversion

variable {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ} {f g : EuclideanSpace ℝ (Fin 2) → ℍ}

/-- **Plancherel's theorem on `L¹ ∩ L²` (`eLpNorm` form)**. -/
theorem eLpNorm_twoSidedQLCT_two_eq (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    eLpNorm (twoSidedQLCT M₁ M₂ h₁ h₂ f) 2 volume = eLpNorm f 2 volume := by
  rw [← eLpNorm_congr_ae (coeFn_twoSidedQLCTL2_toLp h₁ h₂ hf₁ hf₂),
    ← eLpNorm_congr_ae hf₂.coeFn_toLp,
    ← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
    ← Lp.norm_def, ← Lp.norm_def, norm_twoSidedQLCTL2]

/-- The two-sided QLCT of a function in `L¹ ∩ L²` lies in `L²`. -/
theorem memLp_twoSidedQLCT_two (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    MemLp (twoSidedQLCT M₁ M₂ h₁ h₂ f) 2 volume :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    ((eLpNorm_twoSidedQLCT_two_eq h₁ h₂ hf₁ hf₂).trans_lt hf₂.eLpNorm_lt_top)

/-- **Plancherel's theorem on `L¹ ∩ L²` (integral form)**. -/
theorem integral_norm_twoSidedQLCT_sq (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ w, ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  calc ∫ w, ‖twoSidedQLCT M₁ M₂ h₁ h₂ f w‖ ^ 2
      = ∫ w, ‖twoSidedQLCTL2 M₁ M₂ h₁ h₂ (hf₂.toLp f) w‖ ^ 2 :=
        integral_congr_ae ((coeFn_twoSidedQLCTL2_toLp h₁ h₂ hf₁ hf₂).mono fun _ h ↦ by
          dsimp only; rw [h])
    _ = ∫ x, ‖hf₂.toLp f x‖ ^ 2 := integral_norm_twoSidedQLCTL2_sq h₁ h₂ (hf₂.toLp f)
    _ = ∫ x, ‖f x‖ ^ 2 := integral_congr_ae (hf₂.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h])

/-- Real-part inner product preservation for `twoSidedQLCT` on `L¹ ∩ L²`. -/
theorem re_quatL2Inner_twoSidedQLCT_eq (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hg₁ : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    (quatL2Inner volume (twoSidedQLCT M₁ M₂ h₁ h₂ f) (twoSidedQLCT M₁ M₂ h₁ h₂ g)).re =
      (quatL2Inner volume f g).re := by
  have h1 : quatL2Inner volume (twoSidedQLCT M₁ M₂ h₁ h₂ f) (twoSidedQLCT M₁ M₂ h₁ h₂ g) =
      quatL2Inner volume (twoSidedQLCTL2 M₁ M₂ h₁ h₂ (hf₂.toLp f))
        (twoSidedQLCTL2 M₁ M₂ h₁ h₂ (hg₂.toLp g)) := by
    rw [quatL2Inner_def, quatL2Inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_twoSidedQLCTL2_toLp h₁ h₂ hf₁ hf₂,
      coeFn_twoSidedQLCTL2_toLp h₁ h₂ hg₁ hg₂] with w hw1 hw2
    rw [hw1, hw2]
  have h2 : quatL2Inner volume (hf₂.toLp f) (hg₂.toLp g) = quatL2Inner volume f g := by
    rw [quatL2Inner_def, quatL2Inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x hx1 hx2; rw [hx1, hx2]
  rw [h1, re_quatL2Inner_twoSidedQLCTL2_eq h₁ h₂, h2]

/-- **Almost-everywhere inversion** for the two-sided Quaternionic Linear Canonical Transform. -/
theorem twoSidedQLCTInv_twoSidedQLCT_ae (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (hf : Integrable f volume) (hF : Integrable (twoSidedQLCT M₁ M₂ h₁ h₂ f) volume) :
    twoSidedQLCTInv M₁ M₂ h₁ h₂ (twoSidedQLCT M₁ M₂ h₁ h₂ f) =ᵐ[volume] f := by
  have hF_eq : twoSidedQLCT M₁ M₂ h₁ h₂ f = fun w ↦ qlctOuterChirp M₁ M₂ h₁ h₂
      (twoSidedQFT (qlctInnerChirp M₁ M₂ h₁ h₂ f) ∘ qlctScaleEquiv M₁ M₂ h₁ h₂) w :=
    funext (twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT h₁ h₂ f)
  have heq : qlctOuterChirpInv M₁ M₂ h₁ h₂ (twoSidedQLCT M₁ M₂ h₁ h₂ f) ∘
        (qlctScaleEquiv M₁ M₂ h₁ h₂).symm =
      twoSidedQFT (qlctInnerChirp M₁ M₂ h₁ h₂ f) := by
    funext ξ; dsimp only [Function.comp_apply]
    rw [hF_eq, qlctOuterChirpInv_qlctOuterChirp h₁ h₂, Function.comp_apply,
      (qlctScaleEquiv M₁ M₂ h₁ h₂).apply_symm_apply]
  have h_in_int := (integrable_qlctInnerChirp_iff M₁ M₂ h₁ h₂ f).mpr hf
  have h_in_qft_int : Integrable (twoSidedQFT (qlctInnerChirp M₁ M₂ h₁ h₂ f)) volume := by
    rw [← heq]; exact integrable_qlctOuterChirpInv_comp_symm h₁ h₂ hF
  filter_upwards [twoSidedQFTInv_twoSidedQFT_ae h_in_int h_in_qft_int] with x hx
  rw [twoSidedQLCTInv_eq_qlctInnerChirpInv_twoSidedQFTInv h₁ h₂ _ x, heq]
  simp only [qlctInnerChirpInv]
  rw [hx]
  exact qlctInnerChirpInv_qlctInnerChirp M₁ M₂ h₁ h₂ f x

/-- **Pointwise inversion** for the two-sided Quaternionic Linear Canonical Transform on continuous
integrable functions with integrable transform. -/
theorem twoSidedQLCTInv_twoSidedQLCT_of_continuous (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (hcont : Continuous f) (hf : Integrable f volume)
    (hF : Integrable (twoSidedQLCT M₁ M₂ h₁ h₂ f) volume) (x : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQLCTInv M₁ M₂ h₁ h₂ (twoSidedQLCT M₁ M₂ h₁ h₂ f) x = f x :=
  congrFun (((continuous_twoSidedQLCTInv M₁ M₂ h₁ h₂ hF).ae_eq_iff_eq volume hcont).mp
    (twoSidedQLCTInv_twoSidedQLCT_ae h₁ h₂ hf hF)) x

end PlancherelInversion

/-! ### 5. Schwartz-space automorphism -/

private lemma hasTemperateGrowth_exp_quad (θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hθ : θ.HasTemperateGrowth) {u : ℍ} (hre : u.re = 0) (hnorm : ‖u‖ = 1) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ NormedSpace.exp (θ x • u)).HasTemperateGrowth := by
  have hcos : (fun x ↦ Real.cos (θ x) • (1 : ℍ)).HasTemperateGrowth :=
    (Real.hasTemperateGrowth_cos.comp hθ).smul (Function.HasTemperateGrowth.const (1 : ℍ))
  have hsin : (fun x ↦ Real.sin (θ x) • u).HasTemperateGrowth :=
    (Real.hasTemperateGrowth_sin.comp hθ).smul (Function.HasTemperateGrowth.const u)
  have heq : (fun x ↦ NormedSpace.exp (θ x • u)) =
      (fun x ↦ Real.cos (θ x) • (1 : ℍ)) + fun x ↦ Real.sin (θ x) • u := by
    funext x; dsimp only [Pi.add_apply]
    rw [exp_smul_of_re_eq_zero_of_norm_eq_one hre hnorm]; ext <;> simp
  rw [heq]; exact hcos.add hsin

private lemma hasTemperateGrowth_quad_sub (a b : ℝ) (i : Fin 2) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ a * x i ^ 2 - b).HasTemperateGrowth :=
  ((Function.HasTemperateGrowth.const a).mul
    ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasTemperateGrowth.pow 2)).sub
    (Function.HasTemperateGrowth.const b)

private def chirpPhaseSchwartz (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hθ₁ : θ₁.HasTemperateGrowth) (hθ₂ : θ₂.HasTemperateGrowth) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℍ) ≃L[ℝ] 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ)
        (hasTemperateGrowth_exp_quad θ₂ hθ₂ re_quatJ norm_quatJ)).comp
      (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ).flip
        (hasTemperateGrowth_exp_quad θ₁ hθ₁ re_quatI norm_quatI)))
    ((SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ)
        (hasTemperateGrowth_exp_quad (-θ₂) hθ₂.neg re_quatJ norm_quatJ)).comp
      (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ).flip
        (hasTemperateGrowth_exp_quad (-θ₁) hθ₁.neg re_quatI norm_quatI)))
    (ContinuousLinearMap.ext fun g ↦ by
      ext1 x; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        SchwartzMap.bilinLeftCLM_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', Pi.neg_apply]
      rw [← mul_assoc, ← mul_assoc, ← exp_smul_quatI_add, add_neg_cancel, zero_smul,
        NormedSpace.exp_zero, one_mul, mul_assoc, ← exp_smul_quatJ_add, neg_add_cancel, zero_smul,
        NormedSpace.exp_zero, mul_one])
    (ContinuousLinearMap.ext fun f ↦ by
      ext1 x; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        SchwartzMap.bilinLeftCLM_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', Pi.neg_apply]
      rw [← mul_assoc, ← mul_assoc, ← exp_smul_quatI_add, neg_add_cancel, zero_smul,
        NormedSpace.exp_zero, one_mul, mul_assoc, ← exp_smul_quatJ_add, add_neg_cancel, zero_smul,
        NormedSpace.exp_zero, mul_one])

private def qlctInnerChirpSchwartz (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (_h₁ : M₁ 0 1 ≠ 0) (_h₂ : M₂ 0 1 ≠ 0) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℍ) ≃L[ℝ] 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  chirpPhaseSchwartz (fun x ↦ M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2 - 0)
    (fun x ↦ M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2 - 0)
    (hasTemperateGrowth_quad_sub _ 0 0) (hasTemperateGrowth_quad_sub _ 0 1)

private def qlctOuterChirpExpsSchwartz (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (_h₁ : M₁ 0 1 ≠ 0) (_h₂ : M₂ 0 1 ≠ 0) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℍ) ≃L[ℝ] 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  chirpPhaseSchwartz (fun w ↦ M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4)
    (fun w ↦ M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4)
    (hasTemperateGrowth_quad_sub _ (Real.pi / 4) 0)
    (hasTemperateGrowth_quad_sub _ (Real.pi / 4) 1)

private def qlctScaleOutSchwartz (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℍ) ≃L[ℝ] 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  let c : ℝ := 1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))
  have hc : c ≠ 0 := by positivity
  let σ := qlctScaleEquiv M₁ M₂ h₁ h₂
  let scaleCLE : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) ≃L[ℝ] 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
    ContinuousLinearEquiv.ofContinuousLinearMap
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ σ)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ σ.symm)
      (ContinuousLinearMap.ext fun g ↦ by ext1 w; simp [σ])
      (ContinuousLinearMap.ext fun f ↦ by ext1 ξ; simp [σ])
  let smulCLE : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) ≃L[ℝ] 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
    ContinuousLinearEquiv.ofContinuousLinearMap
      (c • ContinuousLinearMap.id ℝ _) (c⁻¹ • ContinuousLinearMap.id ℝ _)
      (ContinuousLinearMap.ext fun g ↦ by ext1 w; simp [smul_smul, hc])
      (ContinuousLinearMap.ext fun f ↦ by ext1 w; simp [smul_smul, hc])
  (scaleCLE.trans (qlctOuterChirpExpsSchwartz M₁ M₂ h₁ h₂)).trans smulCLE

/-- The two-sided Quaternionic Linear Canonical Transform as a continuous `ℝ`-linear automorphism
of the quaternionic Schwartz space `𝓢(EuclideanSpace ℝ (Fin 2), ℍ)`. -/
def twoSidedQLCTSchwartz (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℍ) ≃L[ℝ] 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  (qlctInnerChirpSchwartz M₁ M₂ h₁ h₂).trans
    (twoSidedQFTSchwartz.trans (qlctScaleOutSchwartz M₁ M₂ h₁ h₂))

@[simp] theorem twoSidedQLCTSchwartz_apply (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) (w : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQLCTSchwartz M₁ M₂ h₁ h₂ f w = twoSidedQLCT M₁ M₂ h₁ h₂ f w := by
  rw [twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT h₁ h₂ f]
  have hin : (qlctInnerChirpSchwartz M₁ M₂ h₁ h₂ f : EuclideanSpace ℝ (Fin 2) → ℍ) =
      qlctInnerChirp M₁ M₂ h₁ h₂ f := by
    funext x; change NormedSpace.exp _ * f x * NormedSpace.exp _ = qlctInnerChirp M₁ M₂ h₁ h₂ f x
    simp [qlctInnerChirp_def]
  change (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) •
      (NormedSpace.exp _ *
        twoSidedQFTSchwartz (qlctInnerChirpSchwartz M₁ M₂ h₁ h₂ f) (qlctScaleEquiv M₁ M₂ h₁ h₂ w) *
        NormedSpace.exp _) = _
  rw [twoSidedQFTSchwartz_apply, hin, qlctOuterChirp_def]; rfl

@[simp] theorem twoSidedQLCTSchwartz_symm_apply (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) (x : EuclideanSpace ℝ (Fin 2)) :
    (twoSidedQLCTSchwartz M₁ M₂ h₁ h₂).symm g x = twoSidedQLCTInv M₁ M₂ h₁ h₂ g x := by
  rw [twoSidedQLCTInv_eq_qlctInnerChirpInv_twoSidedQFTInv h₁ h₂ g]
  have hout : ⇑((qlctOuterChirpExpsSchwartz M₁ M₂ h₁ h₂).symm
      ((1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)))⁻¹ • g)) =
      qlctOuterChirpInv M₁ M₂ h₁ h₂ g := by
    funext w
    change NormedSpace.exp ((-fun w ↦ M₁ 1 1 / (2 * M₁ 0 1) * w 0 ^ 2 - Real.pi / 4) w • quatI) *
        (((1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)))⁻¹ • g) w) *
        NormedSpace.exp ((-fun w ↦ M₂ 1 1 / (2 * M₂ 0 1) * w 1 ^ 2 - Real.pi / 4) w • quatJ) =
      qlctOuterChirpInv M₁ M₂ h₁ h₂ g w
    dsimp only [Pi.neg_apply]
    simp only [smul_apply, one_div, inv_inv, qlctOuterChirpInv, mul_smul_comm, smul_mul_assoc]
  change NormedSpace.exp ((-fun x ↦ M₁ 0 0 / (2 * M₁ 0 1) * x 0 ^ 2 - 0) x • quatI) *
      (twoSidedQFTSchwartz.symm
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (qlctScaleEquiv M₁ M₂ h₁ h₂).symm
          ((qlctOuterChirpExpsSchwartz M₁ M₂ h₁ h₂).symm
            ((1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|)))⁻¹ • g)))) x *
      NormedSpace.exp ((-fun x ↦ M₂ 0 0 / (2 * M₂ 0 1) * x 1 ^ 2 - 0) x • quatJ) = _
  dsimp only [Pi.neg_apply]
  rw [twoSidedQFTSchwartz_symm_apply,
    show ⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (qlctScaleEquiv M₁ M₂ h₁ h₂).symm _) =
      qlctOuterChirpInv M₁ M₂ h₁ h₂ g ∘ (qlctScaleEquiv M₁ M₂ h₁ h₂).symm from hout ▸ rfl,
    qlctInnerChirpInv]
  simp only [sub_zero]

/-- Pointwise inversion of the two-sided QLCT on Schwartz functions. -/
theorem twoSidedQLCTInv_twoSidedQLCT_schwartz {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) (x : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQLCTInv M₁ M₂ h₁ h₂ (twoSidedQLCT M₁ M₂ h₁ h₂ f) x = f x := by
  have h1 := congrArg (fun h : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) ↦ h x)
    ((twoSidedQLCTSchwartz M₁ M₂ h₁ h₂).symm_apply_apply f)
  rw [twoSidedQLCTSchwartz_symm_apply] at h1
  rwa [show (twoSidedQLCTSchwartz M₁ M₂ h₁ h₂ f : EuclideanSpace ℝ (Fin 2) → ℍ) =
      twoSidedQLCT M₁ M₂ h₁ h₂ f from funext (twoSidedQLCTSchwartz_apply M₁ M₂ h₁ h₂ f)] at h1

/-! ### 6. Canonical `SL(2, ℝ)` specialization and inner-product witness -/

/-- **Fourier specialization** of the two-sided QLCT at
`M₁ = M₂ = Matrix.SpecialLinearGroup.fourierMatrix`. -/
theorem twoSidedQLCT_fourierMatrix_eq (f : EuclideanSpace ℝ (Fin 2) → ℍ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQLCT Matrix.SpecialLinearGroup.fourierMatrix
        Matrix.SpecialLinearGroup.fourierMatrix (by simp) (by simp) f w =
      (1 / (2 * Real.pi)) •
        (NormedSpace.exp (-(Real.pi / 4) • quatI) *
          twoSidedQFT f ((2 * Real.pi)⁻¹ • w) *
          NormedSpace.exp (-(Real.pi / 4) • quatJ)) := by
  let F := Matrix.SpecialLinearGroup.fourierMatrix
  have h1 : F 0 1 ≠ 0 := by simp [F]
  rw [twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT h1 h1 f w, qlctOuterChirp_def]
  have hin : qlctInnerChirp F F h1 h1 f = f := by
    funext x; simp [qlctInnerChirp_def, F]
  have hsc : qlctScaleEquiv F F h1 h1 w = (2 * Real.pi)⁻¹ • w := by
    ext i; fin_cases i <;> simp [F, div_eq_inv_mul]
  simp only [Function.comp_apply, hin, hsc, F,
    Matrix.SpecialLinearGroup.fourierMatrix_apply_one_one,
    Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one, abs_one, mul_one, Real.sqrt_one,
    zero_div, zero_mul, zero_sub, neg_smul]

private lemma integrable_gaussian_real {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-a * ‖x‖ ^ 2)) volume :=
  (Complex.reCLM.integrable_comp (by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (a : ℂ)) (by simpa using ha) 0 (0 : EuclideanSpace ℝ (Fin 2)))).congr
    (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [Complex.reCLM_apply, show -((a : ℂ) * ↑‖x‖ ^ 2) =
          ((-a * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re])

/-- Non-preservation witness: the full `ℍ`-valued quaternionic `L²` inner product
`quatL2Inner volume` is not preserved in general by `twoSidedQLCT`. -/
theorem exists_quatL2Inner_twoSidedQLCT_ne :
    ∃ (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (f g : EuclideanSpace ℝ (Fin 2) → ℍ)
      (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0),
      Integrable f volume ∧ MemLp f 2 volume ∧
      Integrable g volume ∧ MemLp g 2 volume ∧
      quatL2Inner volume (twoSidedQLCT M₁ M₂ h₁ h₂ f) (twoSidedQLCT M₁ M₂ h₁ h₂ g) ≠
        quatL2Inner volume f g := by
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ)
  let g : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ Real.exp (-Real.pi * ‖x‖ ^ 2) • quatJ
  have hreal := integrable_gaussian_real Real.pi_pos
  have hreal2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-Real.pi * ‖x‖ ^ 2) ^ 2) volume :=
    (integrable_gaussian_real (mul_pos two_pos Real.pi_pos)).congr
      (Eventually.of_forall fun x ↦ by
        dsimp only; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring)
  have hf_int : Integrable f volume :=
    (LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by
      simp [Algebra.linearMap_apply]).integrable_comp hreal
  have hg_int : Integrable g volume := (hf_int.smul_const quatJ).congr
    (Eventually.of_forall fun x ↦ by simp [f, g, coe_mul_eq_smul])
  have hf_mem : MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
    simpa [f, Real.norm_of_nonneg (Real.exp_pos _).le] using hreal2
  have hg_mem : MemLp g 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
    simpa [g, norm_smul, norm_quatJ, Real.norm_of_nonneg (Real.exp_pos _).le] using hreal2
  have hqft_g (ξ : EuclideanSpace ℝ (Fin 2)) :
      twoSidedQFT g ξ = Real.exp (-Real.pi * ‖ξ‖ ^ 2) • quatJ := by
    have hspP (r : ℝ) : splitPlusCLM (r • quatJ) = -Complex.I * splitPlusCLM (r : ℍ) := by
      apply Complex.ext <;> simp [div_eq_mul_inv]
    have hspM (r : ℝ) : splitMinusCLM (r • quatJ) = Complex.I * splitMinusCLM (r : ℍ) := by
      apply Complex.ext <;> simp [div_eq_mul_inv]
    have hfc (c : ℂ) (h : EuclideanSpace ℝ (Fin 2) → ℂ) (w : EuclideanSpace ℝ (Fin 2)) :
        𝓕 (fun x ↦ c * h x) w = c * 𝓕 h w := by
      rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [smul_eq_mul]; ring
    refine splitEquiv.injective (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · rw [splitEquiv_apply, splitEquiv_apply]; dsimp only
      rw [splitPlusCLM_twoSidedQFT hg_int ξ, funext fun x ↦ hspP _, hfc,
        ← splitPlusCLM_twoSidedQFT hf_int ξ, twoSidedQFT_gaussian ξ, ← hspP]
    · rw [splitEquiv_apply, splitEquiv_apply]; dsimp only
      rw [splitMinusCLM_twoSidedQFT hg_int ξ, funext fun x ↦ hspM _, hfc,
        ← splitMinusCLM_twoSidedQFT hf_int ξ, twoSidedQFT_gaussian ξ, ← hspM]
  have hconj : NormedSpace.exp (-(Real.pi / 4) • quatI) * (-quatJ) *
      star (NormedSpace.exp (-(Real.pi / 4) • quatI)) = quatK := by
    have hcos : Real.cos (-(Real.pi / 4)) = Real.sqrt 2 / 2 := by simp [Real.cos_pi_div_four]
    have hsin : Real.sin (-(Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
      simp [Real.sin_neg, Real.sin_pi_div_four]
    have hexpL : NormedSpace.exp (-(Real.pi / 4) • quatI) = (Real.sqrt 2 / 2) • (1 - quatI) := by
      have h1 : (↑(Real.sqrt 2 / 2) : ℍ) = (Real.sqrt 2 / 2) • (1 : ℍ) :=
        (mul_one _).symm.trans (coe_mul_eq_smul _ 1)
      rw [exp_smul_quatI, hcos, hsin, h1, neg_smul, smul_sub, sub_eq_add_neg]
    have hexpR : star (NormedSpace.exp (-(Real.pi / 4) • quatI)) =
        (Real.sqrt 2 / 2) • (1 + quatI) := by
      rw [hexpL]; ext <;> simp
    have hsq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
      rw [show Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 ^ 2 / 4 by ring,
        Real.sq_sqrt (by positivity)]
      norm_num
    have hprod : (1 - quatI) * (-quatJ) * (1 + quatI) = (2 : ℝ) • quatK := by
      ext <;> simp; norm_num
    rw [hexpR, hexpL, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, hsq, hprod,
      smul_smul]
    norm_num
  let F := Matrix.SpecialLinearGroup.fourierMatrix
  have hF : F 0 1 ≠ 0 := by simp [F]
  have hlhs_imJ :
      (quatL2Inner volume (twoSidedQLCT F F hF hF f) (twoSidedQLCT F F hF hF g)).imJ = 0 := by
    have heq : quatL2Inner volume (twoSidedQLCT F F hF hF f) (twoSidedQLCT F F hF hF g) =
        (∫ w : EuclideanSpace ℝ (Fin 2),
          ((1 / (2 * Real.pi)) * Real.exp (-Real.pi * ‖(2 * Real.pi)⁻¹ • w‖ ^ 2)) ^ 2) •
          quatK := by
      rw [quatL2Inner_def, ← integral_smul_const]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_); dsimp only
      rw [twoSidedQLCT_fourierMatrix_eq f w, twoSidedQLCT_fourierMatrix_eq g w,
        twoSidedQFT_gaussian, hqft_g]
      set r := Real.exp (-Real.pi * ‖(2 * Real.pi)⁻¹ • w‖ ^ 2)
      have hmul_r (q : ℍ) : q * (r : ℍ) = r • q := by ext <;> simp [mul_comm]
      rw [hmul_r]
      simp only [star_smul, star_mul, star_quatJ, smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      · ring
      · calc NormedSpace.exp (-(Real.pi / 4) • quatI) * NormedSpace.exp (-(Real.pi / 4) • quatJ) *
              (star (NormedSpace.exp (-(Real.pi / 4) • quatJ)) *
                ((-quatJ) * star (NormedSpace.exp (-(Real.pi / 4) • quatI))))
            = NormedSpace.exp (-(Real.pi / 4) • quatI) *
                (NormedSpace.exp (-(Real.pi / 4) • quatJ) *
                  star (NormedSpace.exp (-(Real.pi / 4) • quatJ))) *
                (-quatJ) * star (NormedSpace.exp (-(Real.pi / 4) • quatI)) := by
              simp only [mul_assoc]
          _ = quatK := by
              rw [self_mul_star, normSq_eq_norm_mul_self, norm_exp_smul_quatJ, mul_one, coe_one,
                mul_one, hconj]
    rw [heq, imJ_smul, imJ_quatK, smul_zero]
  have hrhs_imJ : (quatL2Inner volume f g).imJ < 0 := by
    have heq : quatL2Inner volume f g =
        (-(∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-Real.pi * ‖x‖ ^ 2) ^ 2)) • quatJ := by
      rw [quatL2Inner_def, neg_smul, ← integral_smul_const, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); dsimp only
      simp [f, g, coe_mul_eq_smul, sq, smul_smul]
    have hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-Real.pi * ‖x‖ ^ 2) ^ 2 := by
      rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-Real.pi * ‖x‖ ^ 2) ^ 2) =
          fun x ↦ Real.exp (-(2 * Real.pi * ‖x‖ ^ 2)) from funext fun x ↦ by
            rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring]
      exact integral_exp_pos ((integrable_gaussian_real (mul_pos two_pos Real.pi_pos)).congr
        (Eventually.of_forall fun x ↦ by dsimp only; congr 1; ring))
    rw [heq, imJ_smul, imJ_quatJ, smul_eq_mul, mul_one]
    exact neg_lt_zero.mpr hpos
  refine ⟨F, F, f, g, hF, hF, hf_int, hf_mem, hg_int, hg_mem, ?_⟩
  intro hcontra; have him := congrArg QuaternionAlgebra.imJ hcontra; linarith

end Quaternion
