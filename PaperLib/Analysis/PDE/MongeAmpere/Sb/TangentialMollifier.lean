/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.HyperplaneKernel
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Global `C^{2,α}` Tangential Mollifier Corrector

For any bounded `α`-Hölder boundary datum `g : ℝᵐ → ℝ` (`0 < α ≤ 1`), the even function
`w₀(t, y') = (1/2) t² ∫ ρ(z) g(y' + t • z) dz`
is globally `ContDiff ℝ 2` on all of `ℝ × ℝᵐ`, vanishes to first order on `{t = 0}`, satisfies
`∂₀₀ w₀(0, y') = g(y')` and `∂₀ₐ w₀(0, y') = ∂ₐᵦ w₀(0, y') = 0`, and has globally `α`-Hölder
second derivative with constant `C(m) · [g]_α`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal ContDiff

namespace TauCeti.PDE

open MongeAmpere (holderWith_of_dist_le)

/-! ## Global `C^{2,α}` Tangential Mollifier Corrector -/

section TangentialMollifier

/-- Standard smooth bump function centered at `0` on `ℝᵐ` with `rIn = 1/2`, `rOut = 1`. -/
private def stdBump (m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Standard smooth, even, unit-mass mollifier on `ℝᵐ` supported in `closedBall 0 1`. -/
private def stdMollifier (m : ℕ) : EuclideanSpace ℝ (Fin m) → ℝ :=
  (stdBump m).normed volume

private theorem contDiff_stdMollifier (m : ℕ) : ContDiff ℝ ∞ (stdMollifier m) :=
  (stdBump m).contDiff_normed

@[simp]
private theorem integral_stdMollifier (m : ℕ) : ∫ z, stdMollifier m z = 1 :=
  (stdBump m).integral_normed

private theorem nonneg_stdMollifier (m : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    0 ≤ stdMollifier m z :=
  (stdBump m).nonneg_normed z

@[simp]
private theorem stdMollifier_neg (m : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    stdMollifier m (-z) = stdMollifier m z :=
  (stdBump m).normed_neg z

private theorem tsupport_stdMollifier (m : ℕ) :
    tsupport (stdMollifier m) = closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 :=
  (stdBump m).tsupport_normed_eq

/-- Global tangential mollifier corrector
`w₀(t, y') = (1/2) t² ∫ ρ(z) g(y' + t • z) dz` on `WithLp 2 (ℝ × ℝᵐ)`. -/
def tangentialCorrector {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) : ℝ :=
  (1 / 2 : ℝ) * (WithLp.ofLp p).1 ^ 2 *
    ∫ z : EuclideanSpace ℝ (Fin m),
      stdMollifier m z * g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z)

@[simp]
theorem tangentialCorrector_zero {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    tangentialCorrector g (WithLp.toLp 2 (0, y)) = 0 := by
  simp [tangentialCorrector]

theorem tangentialCorrector_even {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    tangentialCorrector g (WithLp.toLp 2 (-t, y)) =
      tangentialCorrector g (WithLp.toLp 2 (t, y)) := by
  simp only [tangentialCorrector, neg_sq]
  congr 1
  have h := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin m)))
    (fun z ↦ stdMollifier m z * g (y + t • z)) (-1 : ℝ)
  simp only [neg_one_smul, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, one_smul] at h
  rw [← h]
  congr 1
  ext z
  rw [stdMollifier_neg, smul_neg, neg_smul]

theorem abs_tangentialCorrector_le {m : ℕ} {g : EuclideanSpace ℝ (Fin m) → ℝ} {Mg : ℝ}
    (hMg : 0 ≤ Mg) (hg_bdd : ∀ y, |g y| ≤ Mg)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    |tangentialCorrector g p| ≤ (1 / 2 : ℝ) * (WithLp.ofLp p).1 ^ 2 * Mg := by
  set t := (WithLp.ofLp p).1
  set y := (WithLp.ofLp p).2
  have h1 : |∫ z, stdMollifier m z * g (y + t • z)| ≤ Mg := by
    have hint_rho : Integrable (fun z ↦ stdMollifier m z * Mg) volume :=
      (stdBump m).integrable_normed.mul_const Mg
    have hpt : ∀ z, ‖stdMollifier m z * g (y + t • z)‖ ≤ stdMollifier m z * Mg := fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (nonneg_stdMollifier m z)]
      exact mul_le_mul_of_nonneg_left (hg_bdd _) (nonneg_stdMollifier m z)
    calc |∫ z, stdMollifier m z * g (y + t • z)|
        ≤ ∫ z, ‖stdMollifier m z * g (y + t • z)‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun z ↦ stdMollifier m z * g (y + t • z))
      _ ≤ ∫ z, stdMollifier m z * Mg := by
          by_cases hint : Integrable (fun z ↦ ‖stdMollifier m z * g (y + t • z)‖) volume
          · exact integral_mono hint hint_rho hpt
          · rw [integral_undef hint]
            exact integral_nonneg fun z ↦ mul_nonneg (nonneg_stdMollifier m z) hMg
      _ = Mg := by rw [integral_mul_const, integral_stdMollifier, one_mul]
  rw [tangentialCorrector, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Scalar `t`-component of the first-derivative kernel `k₁`. -/
def k1t (m : ℕ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * (((2 : ℝ) - m) * stdMollifier m z - fderiv ℝ (stdMollifier m) z z)

/-- Tangential `y'`-component of the first-derivative kernel `k₁`. -/
def k1y (m : ℕ) (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  (-(1 / 2 : ℝ)) • fderiv ℝ (stdMollifier m) z

/-- First-derivative kernel `K₁ : ℝᵐ → (WithLp 2 (ℝ × ℝᵐ) →L[ℝ] ℝ)` of `tangentialCorrector`. -/
def correctorKernel1 (m : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
  (k1t m z) • normalProjL (EuclideanSpace ℝ (Fin m)) +
    (k1y m z).comp (tangentialProjL (EuclideanSpace ℝ (Fin m)))

/-- Second-derivative kernel `K₂ : ℝᵐ → (WithLp 2 (ℝ × ℝᵐ) →L[ℝ] WithLp 2 (ℝ × ℝᵐ) →L[ℝ] ℝ)` of
`tangentialCorrector`. -/
def correctorKernel2 (m : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRight (normalProjL (EuclideanSpace ℝ (Fin m)))
    ((1 - (m : ℝ)) • correctorKernel1 m z - fderiv ℝ (correctorKernel1 m) z z) -
    (fderiv ℝ (correctorKernel1 m) z).comp (tangentialProjL (EuclideanSpace ℝ (Fin m)))

private theorem contDiff_k1t (m : ℕ) : ContDiff ℝ ∞ (k1t m) := by
  unfold k1t
  have hρ := contDiff_stdMollifier m
  have hDρ : ContDiff ℝ ∞ (fderiv ℝ (stdMollifier m)) :=
    hρ.fderiv_right (m := ∞) (by simp)
  exact contDiff_const.mul ((contDiff_const.mul hρ).sub (hDρ.clm_apply contDiff_id))

private theorem contDiff_k1y (m : ℕ) : ContDiff ℝ ∞ (k1y m) := by
  unfold k1y
  exact ((contDiff_stdMollifier m).fderiv_right (m := ∞) (by simp)).const_smul (-(1 / 2 : ℝ))

private theorem contDiff_correctorKernel1 (m : ℕ) : ContDiff ℝ ∞ (correctorKernel1 m) := by
  unfold correctorKernel1
  refine ((contDiff_k1t m).smul
    (contDiff_const (c := normalProjL (EuclideanSpace ℝ (Fin m))))).add ?_
  exact (ContinuousLinearMap.compL ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
    (EuclideanSpace ℝ (Fin m)) ℝ).flip (tangentialProjL (EuclideanSpace ℝ (Fin m)))
    |>.contDiff.comp (contDiff_k1y m)

private theorem contDiff_correctorKernel2 (m : ℕ) : ContDiff ℝ ∞ (correctorKernel2 m) := by
  unfold correctorKernel2
  have hK1 := contDiff_correctorKernel1 m
  have hDK1 : ContDiff ℝ ∞ (fderiv ℝ (correctorKernel1 m)) := hK1.fderiv_right (m := ∞) (by simp)
  have h1 : ContDiff ℝ ∞ (fun z ↦ (1 - (m : ℝ)) • correctorKernel1 m z -
      fderiv ℝ (correctorKernel1 m) z z) :=
    (hK1.const_smul (1 - (m : ℝ))).sub (hDK1.clm_apply contDiff_id)
  have hleft : ContDiff ℝ ∞ (fun z ↦
      ContinuousLinearMap.smulRight (normalProjL (EuclideanSpace ℝ (Fin m)))
        ((1 - (m : ℝ)) • correctorKernel1 m z - fderiv ℝ (correctorKernel1 m) z z)) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
      (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ)
      (normalProjL (EuclideanSpace ℝ (Fin m)))).contDiff.comp h1
  have hright : ContDiff ℝ ∞ (fun z ↦
      (fderiv ℝ (correctorKernel1 m) z).comp (tangentialProjL (EuclideanSpace ℝ (Fin m)))) :=
    ((ContinuousLinearMap.compL ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)))
      (EuclideanSpace ℝ (Fin m))
      (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ)).flip
      (tangentialProjL (EuclideanSpace ℝ (Fin m)))).contDiff.comp hDK1
  exact hleft.sub hright

private theorem tsupport_fderiv_subset {E' G : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E' → G) :
    tsupport (fderiv ℝ f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport f)
  intro z hz
  by_contra hnot
  have hev : f =ᶠ[𝓝 z] 0 := Filter.eventuallyEq_iff_exists_mem.2
    ⟨(tsupport f)ᶜ, (isClosed_tsupport f).isOpen_compl.mem_nhds hnot,
      fun w hw ↦ image_eq_zero_of_notMem_tsupport hw⟩
  exact hz (by rw [hev.fderiv_eq]; simp)

private theorem tsupport_correctorKernel1_subset (m : ℕ) :
    tsupport (correctorKernel1 m) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
  refine closure_minimal ?_ isClosed_closedBall
  intro z hz
  by_contra hnot
  have hnot' : z ∉ tsupport (stdMollifier m) := by rwa [tsupport_stdMollifier]
  have h0 : stdMollifier m z = 0 := image_eq_zero_of_notMem_tsupport hnot'
  have hD0 : fderiv ℝ (stdMollifier m) z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hnot' (tsupport_fderiv_subset _ h))
  exact hz (by simp [correctorKernel1, k1t, k1y, h0, hD0])

private theorem tsupport_correctorKernel2_subset (m : ℕ) :
    tsupport (correctorKernel2 m) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
  refine closure_minimal ?_ isClosed_closedBall
  intro z hz
  by_contra hnot
  have hnot1 : z ∉ tsupport (correctorKernel1 m) :=
    fun h ↦ hnot (tsupport_correctorKernel1_subset m h)
  have h0 : correctorKernel1 m z = 0 := image_eq_zero_of_notMem_tsupport hnot1
  have hD0 : fderiv ℝ (correctorKernel1 m) z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hnot1 (tsupport_fderiv_subset _ h))
  exact hz (by simp [correctorKernel2, h0, hD0])

/-- Pointwise first Fréchet derivative of the rescaled zeroth kernel `K₀(t, y, ξ)` for `t ≠ 0`. -/
private theorem hasFDerivAt_rescaled_kernel0 (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m))
    {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))} (ht : (WithLp.ofLp p).1 ≠ 0) :
    HasFDerivAt
      (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        (1 / 2 : ℝ) * (WithLp.ofLp q).1 ^ 2 * |(WithLp.ofLp q).1|⁻¹ ^ m *
          stdMollifier m ((WithLp.ofLp q).1⁻¹ • (ξ - (WithLp.ofLp q).2)))
      (((WithLp.ofLp p).1 * |(WithLp.ofLp p).1|⁻¹ ^ m) •
        correctorKernel1 m ((WithLp.ofLp p).1⁻¹ • (ξ - (WithLp.ofLp p).2)))
      p := by
  set t := (WithLp.ofLp p).1 with ht_def
  set y := (WithLp.ofLp p).2 with hy_def
  set z := t⁻¹ • (ξ - y) with hz_def
  have hα_deriv : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 * |s|⁻¹ ^ m)
      ((1 / 2 : ℝ) * ((2 : ℝ) - m) * t * |t|⁻¹ ^ m) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) ((1 / 2 : ℝ) * (2 * t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))
    have h2 := hasDerivAt_inv_abs_pow ht m
    refine (h1.mul h2).congr_deriv ?_
    field_simp [ht]
    ring
  have hα_fderiv : HasFDerivAt
      (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        (1 / 2 : ℝ) * (WithLp.ofLp q).1 ^ 2 * |(WithLp.ofLp q).1|⁻¹ ^ m)
      (((1 / 2 : ℝ) * ((2 : ℝ) - m) * t * |t|⁻¹ ^ m) •
        normalProjL (EuclideanSpace ℝ (Fin m))) p := by
    simpa only [Function.comp_def, normalProjL_apply] using
      hα_deriv.comp_hasFDerivAt p (normalProjL (EuclideanSpace ℝ (Fin m))).hasFDerivAt
  have hz_fderiv : HasFDerivAt
      (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        (WithLp.ofLp q).1⁻¹ • (ξ - (WithLp.ofLp q).2))
      ((-t⁻¹) • ((ContinuousLinearMap.smulRight (normalProjL (EuclideanSpace ℝ (Fin m))) z) +
        tangentialProjL (EuclideanSpace ℝ (Fin m)))) p := by
    have hinv : HasFDerivAt (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        (WithLp.ofLp q).1⁻¹) ((-(t ^ 2)⁻¹) • normalProjL (EuclideanSpace ℝ (Fin m))) p := by
      simpa only [Function.comp_def, normalProjL_apply] using
        (hasDerivAt_inv ht).comp_hasFDerivAt p (normalProjL (EuclideanSpace ℝ (Fin m))).hasFDerivAt
    have hsub : HasFDerivAt (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        ξ - (WithLp.ofLp q).2) (-tangentialProjL (EuclideanSpace ℝ (Fin m))) p := by
      simpa using (tangentialProjL (EuclideanSpace ℝ (Fin m))).hasFDerivAt.const_sub ξ
    refine (hinv.smul hsub).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
      normalProjL_apply, tangentialProjL_apply, smul_add, smul_neg, smul_smul,
      ← ht_def, ← hy_def, hz_def]
    have hc : -(t ^ 2)⁻¹ * (WithLp.ofLp q).1 = -t⁻¹ * ((WithLp.ofLp q).1 * t⁻¹) := by
      field_simp [ht]
    rw [smul_eq_mul, hc, neg_smul, add_comm]
  have hρ_fderiv : HasFDerivAt
      (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        stdMollifier m ((WithLp.ofLp q).1⁻¹ • (ξ - (WithLp.ofLp q).2)))
      ((fderiv ℝ (stdMollifier m) z).comp
        ((-t⁻¹) • ((ContinuousLinearMap.smulRight (normalProjL (EuclideanSpace ℝ (Fin m))) z) +
          tangentialProjL (EuclideanSpace ℝ (Fin m))))) p := by
    simpa only [Function.comp_def] using
      ((contDiff_stdMollifier m).differentiable (by simp) z).hasFDerivAt.comp p hz_fderiv
  refine (hα_fderiv.mul hρ_fderiv).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro q
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, normalProjL_apply, tangentialProjL_apply,
    correctorKernel1, k1t, k1y, map_smul, map_add, smul_eq_mul, ← ht_def, ← hy_def, ← hz_def]
  field_simp [ht]
  ring

/-- Pointwise first Fréchet derivative of the rescaled first kernel
`q ↦ q.1 * |q.1|⁻¹ ^ m • K₁(q.1⁻¹ • (ξ - q.2))` for `t ≠ 0`. -/
private theorem hasFDerivAt_rescaled_kernel1 (m : ℕ) (ξ : EuclideanSpace ℝ (Fin m))
    {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))} (ht : (WithLp.ofLp p).1 ≠ 0) :
    HasFDerivAt
      (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        ((WithLp.ofLp q).1 * |(WithLp.ofLp q).1|⁻¹ ^ m) •
          correctorKernel1 m ((WithLp.ofLp q).1⁻¹ • (ξ - (WithLp.ofLp q).2)))
      (|(WithLp.ofLp p).1|⁻¹ ^ m •
        correctorKernel2 m ((WithLp.ofLp p).1⁻¹ • (ξ - (WithLp.ofLp p).2)))
      p := by
  set t := (WithLp.ofLp p).1 with ht_def
  set y := (WithLp.ofLp p).2 with hy_def
  set z := t⁻¹ • (ξ - y) with hz_def
  have hβ_deriv : HasDerivAt (fun s : ℝ ↦ s * |s|⁻¹ ^ m) ((1 - (m : ℝ)) * |t|⁻¹ ^ m) t := by
    have h := (hasDerivAt_id t).mul (hasDerivAt_inv_abs_pow ht m)
    refine h.congr_deriv ?_
    simp only [id_eq]
    field_simp [ht]
    ring
  have hβ_fderiv : HasFDerivAt
      (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        (WithLp.ofLp q).1 * |(WithLp.ofLp q).1|⁻¹ ^ m)
      (((1 - (m : ℝ)) * |t|⁻¹ ^ m) • normalProjL (EuclideanSpace ℝ (Fin m))) p := by
    simpa only [Function.comp_def, normalProjL_apply] using
      hβ_deriv.comp_hasFDerivAt p (normalProjL (EuclideanSpace ℝ (Fin m))).hasFDerivAt
  have hz_fderiv : HasFDerivAt
      (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        (WithLp.ofLp q).1⁻¹ • (ξ - (WithLp.ofLp q).2))
      ((-t⁻¹) • ((ContinuousLinearMap.smulRight (normalProjL (EuclideanSpace ℝ (Fin m))) z) +
        tangentialProjL (EuclideanSpace ℝ (Fin m)))) p := by
    have hinv : HasFDerivAt (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        (WithLp.ofLp q).1⁻¹) ((-(t ^ 2)⁻¹) • normalProjL (EuclideanSpace ℝ (Fin m))) p := by
      simpa only [Function.comp_def, normalProjL_apply] using
        (hasDerivAt_inv ht).comp_hasFDerivAt p (normalProjL (EuclideanSpace ℝ (Fin m))).hasFDerivAt
    have hsub : HasFDerivAt (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        ξ - (WithLp.ofLp q).2) (-tangentialProjL (EuclideanSpace ℝ (Fin m))) p := by
      simpa using (tangentialProjL (EuclideanSpace ℝ (Fin m))).hasFDerivAt.const_sub ξ
    refine (hinv.smul hsub).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
      normalProjL_apply, tangentialProjL_apply, smul_add, smul_neg, smul_smul,
      ← ht_def, ← hy_def, hz_def]
    have hc : -(t ^ 2)⁻¹ * (WithLp.ofLp q).1 = -t⁻¹ * ((WithLp.ofLp q).1 * t⁻¹) := by
      field_simp [ht]
    rw [smul_eq_mul, hc, neg_smul, add_comm]
  have hK1_fderiv : HasFDerivAt
      (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        correctorKernel1 m ((WithLp.ofLp q).1⁻¹ • (ξ - (WithLp.ofLp q).2)))
      ((fderiv ℝ (correctorKernel1 m) z).comp
        ((-t⁻¹) • ((ContinuousLinearMap.smulRight (normalProjL (EuclideanSpace ℝ (Fin m))) z) +
          tangentialProjL (EuclideanSpace ℝ (Fin m))))) p := by
    simpa only [Function.comp_def] using
      ((contDiff_correctorKernel1 m).differentiable (by simp) z).hasFDerivAt.comp p hz_fderiv
  refine (hβ_fderiv.smul hK1_fderiv).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro q
  apply ContinuousLinearMap.ext
  intro r
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, normalProjL_apply, tangentialProjL_apply,
    correctorKernel2, map_smul, map_add, smul_eq_mul, ← ht_def, ← hy_def, ← hz_def]
  field_simp [ht]
  ring

/-- Helper: first and second Fréchet derivatives of `tangentialCorrector g` away from `{t = 0}`
for any bounded continuous `g`. -/
private theorem hasFDerivAt_tangentialCorrector_of_ne_zero {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {Mg : ℝ} (hMg : 0 ≤ Mg)
    (hg_cont : Continuous g) (hg_bdd : ∀ y, |g y| ≤ Mg)
    {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))} (ht : (WithLp.ofLp p).1 ≠ 0) :
    HasFDerivAt (tangentialCorrector g)
      ((WithLp.ofLp p).1 • ∫ z : EuclideanSpace ℝ (Fin m),
        g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) • correctorKernel1 m z) p ∧
    HasFDerivAt
      (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        (WithLp.ofLp q).1 • ∫ z : EuclideanSpace ℝ (Fin m),
          g ((WithLp.ofLp q).2 + (WithLp.ofLp q).1 • z) • correctorKernel1 m z)
      (∫ z : EuclideanSpace ℝ (Fin m),
        g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) • correctorKernel2 m z) p := by
  set t₀ := (WithLp.ofLp p).1 with ht₀_def
  set y₀ := (WithLp.ofLp p).2 with hy₀_def
  have ht₀_pos : 0 < |t₀| := abs_pos.2 ht
  set s : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) := ball p (|t₀| / 2)
  have hs_nhds : s ∈ 𝓝 p := ball_mem_nhds p (half_pos ht₀_pos)
  have hs_t : ∀ q ∈ s, |t₀| / 2 < |(WithLp.ofLp q).1| ∧ |(WithLp.ofLp q).1| < 3 * |t₀| / 2 := by
    intro q hq
    have hdiff : |(WithLp.ofLp q).1 - t₀| < |t₀| / 2 := by
      calc |(WithLp.ofLp q).1 - t₀| ≤ ‖q - p‖ := by
            simpa [t₀, Real.norm_eq_abs] using WithLp.norm_fst_le (x := q - p)
        _ < |t₀| / 2 := mem_ball_iff_norm.1 hq
    have h1 := abs_sub_abs_le_abs_sub t₀ (WithLp.ofLp q).1
    have h2 := abs_sub_abs_le_abs_sub (WithLp.ofLp q).1 t₀
    rw [abs_sub_comm] at h1
    constructor <;> linarith
  have hs_y : ∀ q ∈ s, ‖(WithLp.ofLp q).2 - y₀‖ < |t₀| / 2 := fun q hq ↦ by
    calc ‖(WithLp.ofLp q).2 - y₀‖ ≤ ‖q - p‖ := by
          simpa [y₀] using WithLp.norm_snd_le (x := q - p)
      _ < |t₀| / 2 := mem_ball_iff_norm.1 hq
  -- Uniform bounds on `correctorKernel1 m` and `correctorKernel2 m` on `closedBall 0 1`
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
    |>.exists_bound_of_continuousOn
    (contDiff_correctorKernel1 m).continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
    |>.exists_bound_of_continuousOn
    (contDiff_correctorKernel2 m).continuous.continuousOn
  have hM1_all : ∀ z, ‖correctorKernel1 m z‖ ≤ max M1 0 := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
    · exact (hM1 z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (tsupport_correctorKernel1_subset m h)),
        norm_zero]
      exact le_max_right _ _
  have hM2_all : ∀ z, ‖correctorKernel2 m z‖ ≤ max M2 0 := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
    · exact (hM2 z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (tsupport_correctorKernel2_subset m h)),
        norm_zero]
      exact le_max_right _ _
  -- Support inclusion for rescaled kernels when `q ∈ s`
  have hsupp_ball : ∀ q ∈ s, ∀ ξ : EuclideanSpace ℝ (Fin m),
      (WithLp.ofLp q).1⁻¹ • (ξ - (WithLp.ofLp q).2) ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 →
      ξ ∈ closedBall y₀ (2 * |t₀|) := fun q hq ξ hmem ↦ by
    have hqt := hs_t q hq
    have hqt_pos : 0 < |(WithLp.ofLp q).1| := by linarith
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      inv_mul_le_iff₀ hqt_pos, mul_one] at hmem
    rw [mem_closedBall, dist_eq_norm]
    have htri : ‖ξ - y₀‖ ≤ ‖ξ - (WithLp.ofLp q).2‖ + ‖(WithLp.ofLp q).2 - y₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (ξ - (WithLp.ofLp q).2) ((WithLp.ofLp q).2 - y₀)
    have hyq := hs_y q hq
    linarith
  -- Step 1: First derivative via `hasFDerivAt_integral_of_dominated_of_fderiv_le`
  let F0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) → ℝ := fun q ξ ↦
    g ξ * ((1 / 2 : ℝ) * (WithLp.ofLp q).1 ^ 2 * |(WithLp.ofLp q).1|⁻¹ ^ m *
      stdMollifier m ((WithLp.ofLp q).1⁻¹ • (ξ - (WithLp.ofLp q).2)))
  let F1 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ := fun q ξ ↦
    g ξ • (((WithLp.ofLp q).1 * |(WithLp.ofLp q).1|⁻¹ ^ m) •
      correctorKernel1 m ((WithLp.ofLp q).1⁻¹ • (ξ - (WithLp.ofLp q).2)))
  let F2 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → EuclideanSpace ℝ (Fin m) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ := fun q ξ ↦
    g ξ • (|(WithLp.ofLp q).1|⁻¹ ^ m •
      correctorKernel2 m ((WithLp.ofLp q).1⁻¹ • (ξ - (WithLp.ofLp q).2)))
  have hF0_eq : ∀ q ∈ s, tangentialCorrector g q = ∫ ξ, F0 q ξ := fun q hq ↦ by
    have hqt : (WithLp.ofLp q).1 ≠ 0 := abs_pos.1 (by linarith [(hs_t q hq).1])
    have h := integral_rescale_pair_eq
      (fun ξ z ↦ (1 / 2 : ℝ) * (WithLp.ofLp q).1 ^ 2 * (stdMollifier m z * g ξ))
      (WithLp.ofLp q).2 hqt
    rw [tangentialCorrector, ← integral_const_mul, ← h]
    congr 1
    funext ξ
    simp only [F0, smul_eq_mul]
    ring
  have hF1_eq : ∀ q ∈ s,
      (WithLp.ofLp q).1 • ∫ z : EuclideanSpace ℝ (Fin m),
        g ((WithLp.ofLp q).2 + (WithLp.ofLp q).1 • z) • correctorKernel1 m z =
      ∫ ξ, F1 q ξ := fun q hq ↦ by
    have hqt : (WithLp.ofLp q).1 ≠ 0 := abs_pos.1 (by linarith [(hs_t q hq).1])
    have h := integral_rescale_pair_eq
      (fun ξ z ↦ ((WithLp.ofLp q).1 * g ξ) • correctorKernel1 m z)
      (WithLp.ofLp q).2 hqt
    rw [← integral_smul]
    have hrew : (fun z ↦ (WithLp.ofLp q).1 • (g ((WithLp.ofLp q).2 + (WithLp.ofLp q).1 • z) •
        correctorKernel1 m z)) =
        fun z ↦ ((WithLp.ofLp q).1 * g ((WithLp.ofLp q).2 + (WithLp.ofLp q).1 • z)) •
          correctorKernel1 m z := funext fun z ↦ by rw [smul_smul]
    rw [hrew, ← h]
    congr 1
    funext ξ
    simp only [F1, smul_smul]
    rw [show |(WithLp.ofLp q).1|⁻¹ ^ m * ((WithLp.ofLp q).1 * g ξ) =
      g ξ * ((WithLp.ofLp q).1 * |(WithLp.ofLp q).1|⁻¹ ^ m) by ring]
  have hF2_eq : ∫ z : EuclideanSpace ℝ (Fin m),
      g (y₀ + t₀ • z) • correctorKernel2 m z = ∫ ξ, F2 p ξ := by
    have h := integral_rescale_pair_eq
      (fun ξ z ↦ g ξ • correctorKernel2 m z) y₀ ht
    rw [← h]
    congr 1
    funext ξ
    simp only [F2, smul_smul, mul_comm, t₀, y₀]
  -- Continuity/integrability helpers on `s`
  have hF0_cont : ∀ q ∈ s, Continuous (F0 q) := fun q _ ↦ by
    have hρc : Continuous (stdMollifier m) := (contDiff_stdMollifier m).continuous
    fun_prop
  have hF1_cont : ∀ q ∈ s, Continuous (F1 q) := fun q _ ↦ by
    have hK1c : Continuous (correctorKernel1 m) := (contDiff_correctorKernel1 m).continuous
    fun_prop
  have hF2_cont : Continuous (F2 p) := by
    have hK2c : Continuous (correctorKernel2 m) := (contDiff_correctorKernel2 m).continuous
    fun_prop
  have hF0_int : Integrable (F0 p) volume := by
    refine (hF0_cont p (mem_ball_self (half_pos ht₀_pos))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ (2 * |t₀|)) ?_
    intro ξ hξ
    rw [Function.mem_support] at hξ
    have hρ_ne : stdMollifier m (t₀⁻¹ • (ξ - y₀)) ≠ 0 := fun h ↦ hξ (by
      dsimp only [F0]
      rw [← ht₀_def, ← hy₀_def, h, mul_zero, mul_zero])
    exact hsupp_ball p (mem_ball_self (half_pos ht₀_pos)) ξ
      (by rw [← tsupport_stdMollifier]; exact subset_tsupport _ hρ_ne)
  have hF1_int : Integrable (F1 p) volume := by
    refine (hF1_cont p (mem_ball_self (half_pos ht₀_pos))).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y₀ (2 * |t₀|)) ?_
    intro ξ hξ
    rw [Function.mem_support] at hξ
    have hK1_ne : correctorKernel1 m (t₀⁻¹ • (ξ - y₀)) ≠ 0 := fun h ↦ hξ (by
      dsimp only [F1]
      rw [← ht₀_def, ← hy₀_def, h, smul_zero, smul_zero])
    exact hsupp_ball p (mem_ball_self (half_pos ht₀_pos)) ξ
      (tsupport_correctorKernel1_subset m (subset_tsupport _ hK1_ne))
  -- Apply dominated differentiation for Step 1 and Step 2
  set B1 : ℝ := Mg * ((3 * |t₀| / 2) * (|t₀| / 2)⁻¹ ^ m * max M1 0)
  set B2 : ℝ := Mg * ((|t₀| / 2)⁻¹ ^ m * max M2 0)
  have hB1_nn : 0 ≤ B1 := by positivity
  have hB2_nn : 0 ≤ B2 := by positivity
  have hstep1 : HasFDerivAt (fun q ↦ ∫ ξ, F0 q ξ) (∫ ξ, F1 p ξ) p := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := (closedBall y₀ (2 * |t₀|)).indicator (fun _ ↦ B1)) hs_nhds ?_ hF0_int
      (hF1_cont p (mem_ball_self (half_pos ht₀_pos))).aestronglyMeasurable ?_
      ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))) ?_
    · exact Filter.eventually_of_mem hs_nhds fun q hq ↦ (hF0_cont q hq).aestronglyMeasurable
    · refine ae_of_all _ fun ξ q hq ↦ ?_
      by_cases hmem : (WithLp.ofLp q).1⁻¹ • (ξ - (WithLp.ofLp q).2) ∈
          closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
      · rw [indicator_of_mem (hsupp_ball q hq ξ hmem)]
        have hqt := hs_t q hq
        have hinv : |(WithLp.ofLp q).1|⁻¹ ≤ (|t₀| / 2)⁻¹ :=
          inv_anti₀ (half_pos ht₀_pos) hqt.1.le
        have hpow_nn : 0 ≤ |(WithLp.ofLp q).1|⁻¹ ^ m := pow_nonneg (inv_nonneg.2 (abs_nonneg _)) m
        simp only [F1, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nn]
        calc |g ξ| * (|(WithLp.ofLp q).1| * |(WithLp.ofLp q).1|⁻¹ ^ m *
              ‖correctorKernel1 m ((WithLp.ofLp q).1⁻¹ • (ξ - (WithLp.ofLp q).2))‖)
            ≤ Mg * ((3 * |t₀| / 2) * (|t₀| / 2)⁻¹ ^ m * max M1 0) := by
              gcongr
              · exact hg_bdd ξ
              · exact hqt.2.le
              · exact hM1_all _
          _ = B1 := rfl
      · dsimp only [F1]
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hmem (tsupport_correctorKernel1_subset m h))]
        simp only [smul_zero, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ hB1_nn) ξ
    · refine ae_of_all _ fun ξ q hq ↦ ?_
      have hqt : (WithLp.ofLp q).1 ≠ 0 := abs_pos.1 (by linarith [(hs_t q hq).1])
      simpa only [F0, F1] using (hasFDerivAt_rescaled_kernel0 m ξ hqt).const_mul (g ξ)
  have hstep2 : HasFDerivAt (fun q ↦ ∫ ξ, F1 q ξ) (∫ ξ, F2 p ξ) p := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (bound := (closedBall y₀ (2 * |t₀|)).indicator (fun _ ↦ B2)) hs_nhds ?_ hF1_int
      hF2_cont.aestronglyMeasurable ?_
      ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))) ?_
    · exact Filter.eventually_of_mem hs_nhds fun q hq ↦ (hF1_cont q hq).aestronglyMeasurable
    · refine ae_of_all _ fun ξ q hq ↦ ?_
      by_cases hmem : (WithLp.ofLp q).1⁻¹ • (ξ - (WithLp.ofLp q).2) ∈
          closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
      · rw [indicator_of_mem (hsupp_ball q hq ξ hmem)]
        have hqt := hs_t q hq
        have hinv : |(WithLp.ofLp q).1|⁻¹ ≤ (|t₀| / 2)⁻¹ :=
          inv_anti₀ (half_pos ht₀_pos) hqt.1.le
        have hpow_nn : 0 ≤ |(WithLp.ofLp q).1|⁻¹ ^ m := pow_nonneg (inv_nonneg.2 (abs_nonneg _)) m
        simp only [F2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpow_nn]
        calc |g ξ| * (|(WithLp.ofLp q).1|⁻¹ ^ m *
              ‖correctorKernel2 m ((WithLp.ofLp q).1⁻¹ • (ξ - (WithLp.ofLp q).2))‖)
            ≤ Mg * ((|t₀| / 2)⁻¹ ^ m * max M2 0) := by
              gcongr
              · exact hg_bdd ξ
              · exact hM2_all _
          _ = B2 := rfl
      · dsimp only [F2]
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hmem (tsupport_correctorKernel2_subset m h))]
        simp only [smul_zero, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ hB2_nn) ξ
    · refine ae_of_all _ fun ξ q hq ↦ ?_
      have hqt : (WithLp.ofLp q).1 ≠ 0 := abs_pos.1 (by linarith [(hs_t q hq).1])
      simpa only [F1, F2, Pi.smul_def] using
        (hasFDerivAt_rescaled_kernel1 m ξ hqt).const_smul (g ξ)
  constructor
  · rw [hF1_eq p (mem_ball_self (half_pos ht₀_pos))]
    exact hstep1.congr_of_eventuallyEq (Filter.eventually_of_mem hs_nhds hF0_eq)
  · rw [hF2_eq]
    exact hstep2.congr_of_eventuallyEq (Filter.eventually_of_mem hs_nhds hF1_eq)

/-- Exact integral of `correctorKernel1 m` is `normalProjL`, obtained without integration by parts
by differentiating `tangentialCorrector (fun _ ↦ 1) (t, y') = (1/2) t²` at `(1, 0)`. -/
private theorem integral_correctorKernel1 (m : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin m), correctorKernel1 m z =
      normalProjL (EuclideanSpace ℝ (Fin m)) := by
  set p1 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) := WithLp.toLp 2 (1, 0)
  have h1 := (hasFDerivAt_tangentialCorrector_of_ne_zero (m := m) (g := fun _ ↦ (1 : ℝ))
    (Mg := 1) zero_le_one continuous_const (fun _ ↦ by simp) (p := p1) (by simp [p1])).1
  have hval : tangentialCorrector (fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : ℝ)) =
      fun q ↦ (1 / 2 : ℝ) * (WithLp.ofLp q).1 ^ 2 := funext fun q ↦ by
    simp [tangentialCorrector, integral_stdMollifier]
  have h2 : HasFDerivAt (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
      (1 / 2 : ℝ) * (WithLp.ofLp q).1 ^ 2) (normalProjL (EuclideanSpace ℝ (Fin m))) p1 := by
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) 1 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).const_mul (1 / 2 : ℝ)
    simpa only [Function.comp_def, normalProjL_apply, one_smul] using
      hd.comp_hasFDerivAt p1 (normalProjL (EuclideanSpace ℝ (Fin m))).hasFDerivAt
  rw [hval] at h1
  simpa [p1] using h1.unique h2

/-- Exact integral of `correctorKernel2 m` is `normalHessianForm`, obtained by differentiating
`tangentialCorrector (fun _ ↦ 1) (t, y') = (1/2) t²` twice at `(1, 0)`. -/
private theorem integral_correctorKernel2 (m : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin m), correctorKernel2 m z =
      normalHessianForm (EuclideanSpace ℝ (Fin m)) := by
  set p1 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) := WithLp.toLp 2 (1, 0)
  have h1 := (hasFDerivAt_tangentialCorrector_of_ne_zero (m := m) (g := fun _ ↦ (1 : ℝ))
    (Mg := 1) zero_le_one continuous_const (fun _ ↦ by simp) (p := p1) (by simp [p1])).2
  have hval : (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
      (WithLp.ofLp q).1 • ∫ z : EuclideanSpace ℝ (Fin m),
        (1 : ℝ) • correctorKernel1 m z) =
      fun q ↦ (WithLp.ofLp q).1 • normalProjL (EuclideanSpace ℝ (Fin m)) := funext fun q ↦ by
    simp [integral_correctorKernel1]
  have h2 : HasFDerivAt (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
      (WithLp.ofLp q).1 • normalProjL (EuclideanSpace ℝ (Fin m)))
      (normalHessianForm (EuclideanSpace ℝ (Fin m))) p1 := by
    simpa [normalHessianForm_def] using
      (normalProjL (EuclideanSpace ℝ (Fin m))).hasFDerivAt.smul_const
        (normalProjL (EuclideanSpace ℝ (Fin m)))
  rw [hval] at h1
  simpa [p1] using h1.unique h2

/-- Continuity of parameter integrals `p ↦ ∫ z, g(p.2 + p.1 • z) • K(z)` when `g` is bounded
continuous and `K` is continuous with compact support. -/
private theorem continuous_param_kernel_integral {m : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {Mg : ℝ} (hMg : 0 ≤ Mg)
    (hg_cont : Continuous g) (hg_bdd : ∀ y, |g y| ≤ Mg)
    {K : EuclideanSpace ℝ (Fin m) → G} (hK_cont : Continuous K)
    (hK_supp : tsupport K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :
    Continuous (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
      ∫ z : EuclideanSpace ℝ (Fin m),
        g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) • K z) := by
  obtain ⟨MK, hMK⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
    |>.exists_bound_of_continuousOn
    hK_cont.continuousOn
  have hMK_all : ∀ z, ‖K z‖ ≤ max MK 0 := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
    · exact (hMK z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hK_supp h)), norm_zero]
      exact le_max_right _ _
  refine continuous_of_dominated
    (bound := (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).indicator (fun _ ↦ Mg * max MK 0))
    (fun p ↦ by
      have hc : Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦
          g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) • K z) := by fun_prop
      exact hc.aestronglyMeasurable)
    (fun p ↦ ae_of_all _ fun z ↦ by
      by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
      · rw [indicator_of_mem hz, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hg_bdd _) (hMK_all z) (norm_nonneg _) hMg
      · rw [indicator_of_notMem hz,
          image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hK_supp h)), smul_zero, norm_zero])
    ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)))
    (ae_of_all _ fun z ↦ by
      have h1 : Continuous (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
          (WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) :=
        (tangentialProjL _).continuous.add ((normalProjL _).continuous.smul continuous_const)
      exact (hg_cont.comp h1).smul continuous_const)

/-- Norm bound for parameter integrals `∫ z, g(p.2 + p.1 • z) • K(z)` when `g` is bounded
continuous and `K` is continuous, bounded by `CK`, and supported in `closedBall 0 1`. -/
private theorem norm_param_kernel_integral_le {m : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : EuclideanSpace ℝ (Fin m) → ℝ} {Mg CK : ℝ} (hMg : 0 ≤ Mg)
    (hg_cont : Continuous g) (hg_bdd : ∀ y, |g y| ≤ Mg)
    {K : EuclideanSpace ℝ (Fin m) → G} (hK_cont : Continuous K)
    (hK_supp : tsupport K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
    (hK_bdd : ∀ z, ‖K z‖ ≤ CK) (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    ‖∫ z : EuclideanSpace ℝ (Fin m), g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) • K z‖ ≤
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) * CK * Mg := by
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦
      ‖g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) • K z‖) volume := by
    refine (Continuous.integrable_of_hasCompactSupport ?_ ?_).norm
    · exact (hg_cont.comp (continuous_const.add
        (continuous_id.const_smul (WithLp.ofLp p).1))).smul hK_cont
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) ?_
      intro z hz
      rw [Function.mem_support] at hz
      exact hK_supp (subset_tsupport _ (fun h ↦ hz (by simp [h])))
  have hintI : Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).indicator
      (fun _ ↦ Mg * CK)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  have hpt : ∀ z, ‖g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) • K z‖ ≤
      (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).indicator (fun _ ↦ Mg * CK) z := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
    · rw [indicator_of_mem hz, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hg_bdd _) (hK_bdd z) (norm_nonneg _) hMg
    · rw [indicator_of_notMem hz,
        image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hK_supp h)), smul_zero, norm_zero]
  calc _ ≤ ∫ z, ‖g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) • K z‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z, (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).indicator (fun _ ↦ Mg * CK) z :=
        integral_mono hint hintI hpt
    _ = volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) * CK * Mg := by
        rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
        ring

/-- Decomposition of the second-derivative integral into the `normalHessianForm` main term plus
the `tangentialKernelIntegral` remainder. -/
private theorem correctorKernel2_integral_decomp {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg_cont : Continuous g)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    (∫ z : EuclideanSpace ℝ (Fin m),
        g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) • correctorKernel2 m z) =
      g (WithLp.ofLp p).2 • normalHessianForm (EuclideanSpace ℝ (Fin m)) +
        tangentialKernelIntegral (correctorKernel2 m) g p := by
  have hK2_int : Integrable (correctorKernel2 m) volume :=
    (contDiff_correctorKernel2 m).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
        ((subset_tsupport _).trans (tsupport_correctorKernel2_subset m)))
  have h1_int : Integrable (fun z ↦ g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) •
      correctorKernel2 m z) volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hg_cont.comp (continuous_const.add
        (continuous_id.const_smul (WithLp.ofLp p).1))).smul (contDiff_correctorKernel2 m).continuous
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) ?_
      intro z hz
      rw [Function.mem_support] at hz
      exact tsupport_correctorKernel2_subset m (subset_tsupport _ (fun h ↦ hz (by simp [h])))
  have h2_int : Integrable (fun z ↦ g (WithLp.ofLp p).2 • correctorKernel2 m z) volume :=
    hK2_int.smul (g (WithLp.ofLp p).2)
  rw [tangentialKernelIntegral_def, ← integral_correctorKernel2 m, ← integral_smul]
  rw [← integral_add h2_int ((h1_int.sub h2_int).congr
    (ae_of_all _ fun z ↦ by dsimp only [Pi.sub_apply]; rw [← sub_smul]))]
  congr 1
  funext z
  rw [sub_smul, add_sub_cancel]

/-- Global `α`-Hölder bound on the second-derivative integral map `p ↦ ∫ g(y + t z) • K₂(z) dz`. -/
private theorem holderWith_correctorKernel2_integral {m : ℕ} {α Kg : ℝ≥0}
    {C0_2 C1_2 : ℝ} (hC0_2 : 0 ≤ C0_2) (hC1_2 : 0 ≤ C1_2)
    (hK2_bdd : ∀ z, ‖correctorKernel2 m z‖ ≤ C0_2)
    (hDK2_bdd : ∀ z, ‖fderiv ℝ (correctorKernel2 m) z‖ ≤ C1_2)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hg_hol : HolderWith Kg α g) :
    HolderWith ((1 + (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) *
      (4 * C0_2 + 2 ^ (2 * m + 2) * (m * C0_2 + 2 * C1_2))).toNNReal) * Kg) α
      (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ↦
        ∫ z : EuclideanSpace ℝ (Fin m),
          g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) • correctorKernel2 m z) := by
  have hg_cont : Continuous g := hg_hol.continuous hα
  have hΨ := holderWith_tangentialKernelIntegral hC0_2 hC1_2 hα hα1
    ((contDiff_correctorKernel2 m).of_le (by simp))
    (tsupport_correctorKernel2_subset m) hK2_bdd hDK2_bdd hg_hol
  refine holderWith_of_dist_le fun p₁ p₂ ↦ ?_
  rw [dist_eq_norm, correctorKernel2_integral_decomp hg_cont p₁,
    correctorKernel2_integral_decomp hg_cont p₂]
  have hdiff : (g (WithLp.ofLp p₁).2 • normalHessianForm (EuclideanSpace ℝ (Fin m)) +
        tangentialKernelIntegral (correctorKernel2 m) g p₁) -
      (g (WithLp.ofLp p₂).2 • normalHessianForm (EuclideanSpace ℝ (Fin m)) +
        tangentialKernelIntegral (correctorKernel2 m) g p₂) =
      (g (WithLp.ofLp p₁).2 - g (WithLp.ofLp p₂).2) •
        normalHessianForm (EuclideanSpace ℝ (Fin m)) +
      (tangentialKernelIntegral (correctorKernel2 m) g p₁ -
        tangentialKernelIntegral (correctorKernel2 m) g p₂) := by
    rw [sub_smul]
    abel
  rw [hdiff]
  have hpart1 : ‖(g (WithLp.ofLp p₁).2 - g (WithLp.ofLp p₂).2) •
      normalHessianForm (EuclideanSpace ℝ (Fin m))‖ ≤ (Kg : ℝ) * dist p₁ p₂ ^ (α : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hg12 : |g (WithLp.ofLp p₁).2 - g (WithLp.ofLp p₂).2| ≤
        (Kg : ℝ) * dist p₁ p₂ ^ (α : ℝ) := by
      calc |g (WithLp.ofLp p₁).2 - g (WithLp.ofLp p₂).2|
          = dist (g (WithLp.ofLp p₁).2) (g (WithLp.ofLp p₂).2) := (Real.dist_eq _ _).symm
        _ ≤ (Kg : ℝ) * dist (WithLp.ofLp p₁).2 (WithLp.ofLp p₂).2 ^ (α : ℝ) :=
          hg_hol.dist_le _ _
        _ ≤ (Kg : ℝ) * dist p₁ p₂ ^ (α : ℝ) := by
          gcongr
          simpa [dist_eq_norm] using WithLp.norm_snd_le (x := p₁ - p₂)
    calc |g (WithLp.ofLp p₁).2 - g (WithLp.ofLp p₂).2| *
          ‖normalHessianForm (EuclideanSpace ℝ (Fin m))‖
        ≤ ((Kg : ℝ) * dist p₁ p₂ ^ (α : ℝ)) * 1 :=
          mul_le_mul hg12 (norm_normalHessianForm_le _) (norm_nonneg _) (by positivity)
      _ = (Kg : ℝ) * dist p₁ p₂ ^ (α : ℝ) := mul_one _
  have hpart2 : ‖tangentialKernelIntegral (correctorKernel2 m) g p₁ -
      tangentialKernelIntegral (correctorKernel2 m) g p₂‖ ≤
      ((volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) *
        (4 * C0_2 + 2 ^ (2 * m + 2) * (m * C0_2 + 2 * C1_2))).toNNReal : ℝ) * Kg *
        dist p₁ p₂ ^ (α : ℝ) := by
    simpa [dist_eq_norm, NNReal.coe_mul] using hΨ.dist_le p₁ p₂
  calc _ ≤ ‖(g (WithLp.ofLp p₁).2 - g (WithLp.ofLp p₂).2) •
            normalHessianForm (EuclideanSpace ℝ (Fin m))‖ +
          ‖tangentialKernelIntegral (correctorKernel2 m) g p₁ -
            tangentialKernelIntegral (correctorKernel2 m) g p₂‖ := norm_add_le _ _
    _ ≤ (Kg : ℝ) * dist p₁ p₂ ^ (α : ℝ) +
          ((volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) *
            (4 * C0_2 + 2 ^ (2 * m + 2) * (m * C0_2 + 2 * C1_2))).toNNReal : ℝ) * Kg *
            dist p₁ p₂ ^ (α : ℝ) := add_le_add hpart1 hpart2
    _ = (((1 + (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) *
          (4 * C0_2 + 2 ^ (2 * m + 2) * (m * C0_2 + 2 * C1_2))).toNNReal) * Kg : ℝ≥0) : ℝ) *
          dist p₁ p₂ ^ (α : ℝ) := by
        simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
        ring

/-- Operator norm bound for a continuous `2`-multilinear form agreeing with a bilinear CLM. -/
private theorem opNorm_multilinear2_le_bilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hMA : ∀ v, M v = A (v 0) (v 1)) : ‖M‖ ≤ ‖A‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg A) fun v ↦ ?_
  rw [hMA, Fin.prod_univ_two]
  calc ‖A (v 0) (v 1)‖ ≤ ‖A (v 0)‖ * ‖v 1‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖A‖ * ‖v 0‖) * ‖v 1‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖A‖ * (‖v 0‖ * ‖v 1‖) := mul_assoc _ _ _

/-- Complete global `C^{2,α}` regularity and quantitative bounds for `tangentialCorrector g` on
`WithLp 2 (ℝ × ℝᵐ)`. The constants `C₁, C₂, C₃` depend ONLY on `m`. -/
theorem exists_tangentialCorrector_bounds (m : ℕ) :
    ∃ C₁ C₂ C₃ : ℝ≥0,
      ∀ {α Kg : ℝ≥0} {Mg : ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ},
        0 < α → α ≤ 1 → 0 ≤ Mg → (∀ y, |g y| ≤ Mg) → HolderWith Kg α g →
        ContDiff ℝ 2 (tangentialCorrector g) ∧
        (∀ y, tangentialCorrector g (WithLp.toLp 2 (0, y)) = 0) ∧
        (∀ y, fderiv ℝ (tangentialCorrector g) (WithLp.toLp 2 (0, y)) = 0) ∧
        (∀ y, fderiv ℝ (fderiv ℝ (tangentialCorrector g)) (WithLp.toLp 2 (0, y)) =
          g y • normalHessianForm (EuclideanSpace ℝ (Fin m))) ∧
        (∀ p, |tangentialCorrector g p| ≤ (1 / 2 : ℝ) * (WithLp.ofLp p).1 ^ 2 * Mg) ∧
        (∀ p, ‖fderiv ℝ (tangentialCorrector g) p‖ ≤ C₁ * |(WithLp.ofLp p).1| * Mg) ∧
        (∀ p, ‖iteratedFDeriv ℝ 2 (tangentialCorrector g) p‖ ≤ C₂ * Mg) ∧
        HolderWith (C₃ * Kg) α (iteratedFDeriv ℝ 2 (tangentialCorrector g)) := by
  set V1 : ℝ := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
  have hV1 : 0 ≤ V1 := measureReal_nonneg
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
    |>.exists_bound_of_continuousOn (contDiff_correctorKernel1 m).continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
    |>.exists_bound_of_continuousOn (contDiff_correctorKernel2 m).continuous.continuousOn
  obtain ⟨M2', hM2'⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
    |>.exists_bound_of_continuousOn
    ((contDiff_correctorKernel2 m).fderiv_right (m := 1) (by simp)).continuous.continuousOn
  set C0_1 : ℝ := max M1 0
  set C0_2 : ℝ := max M2 0
  set C1_2 : ℝ := max M2' 0
  have hC0_1 : 0 ≤ C0_1 := le_max_right _ _
  have hC0_2 : 0 ≤ C0_2 := le_max_right _ _
  have hC1_2 : 0 ≤ C1_2 := le_max_right _ _
  have hK1_bdd : ∀ z, ‖correctorKernel1 m z‖ ≤ C0_1 := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
    · exact (hM1 z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (tsupport_correctorKernel1_subset m h)),
        norm_zero]
      exact hC0_1
  have hK2_bdd : ∀ z, ‖correctorKernel2 m z‖ ≤ C0_2 := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
    · exact (hM2 z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (tsupport_correctorKernel2_subset m h)),
        norm_zero]
      exact hC0_2
  have hDK2_bdd : ∀ z, ‖fderiv ℝ (correctorKernel2 m) z‖ ≤ C1_2 := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
    · exact (hM2' z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport
        (fun h ↦ hz (tsupport_correctorKernel2_subset m (tsupport_fderiv_subset _ h))), norm_zero]
      exact hC1_2
  set C₁ : ℝ≥0 := (V1 * C0_1).toNNReal
  set C₂ : ℝ≥0 := (V1 * C0_2).toNNReal
  set C₃ : ℝ≥0 := 1 + (V1 * (4 * C0_2 + 2 ^ (2 * m + 2) * (m * C0_2 + 2 * C1_2))).toNNReal
  refine ⟨C₁, C₂, C₃, fun {α Kg Mg g} hα hα1 hMg hg_bdd hg_hol ↦ ?_⟩
  have hg_cont : Continuous g := hg_hol.continuous hα
  let F1 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ := fun p ↦
    (WithLp.ofLp p).1 • ∫ z : EuclideanSpace ℝ (Fin m),
      g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) • correctorKernel1 m z
  let F2 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ := fun p ↦
    ∫ z : EuclideanSpace ℝ (Fin m),
      g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) • correctorKernel2 m z
  have hw_cont : Continuous (tangentialCorrector g) := by
    have hI := continuous_param_kernel_integral hMg hg_cont hg_bdd
      (contDiff_stdMollifier m).continuous (by rw [tsupport_stdMollifier])
    have heq : tangentialCorrector g = fun p ↦
        (1 / 2 : ℝ) * (WithLp.ofLp p).1 ^ 2 *
          ∫ z, g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) • stdMollifier m z :=
      funext fun p ↦ by simp only [tangentialCorrector, smul_eq_mul, mul_comm]
    rw [heq]
    exact (continuous_const.mul ((normalProjL _).continuous.pow 2)).mul hI
  have hF1_cont : Continuous F1 :=
    (normalProjL _).continuous.smul (continuous_param_kernel_integral hMg hg_cont hg_bdd
      (contDiff_correctorKernel1 m).continuous (tsupport_correctorKernel1_subset m))
  have hF2_cont : Continuous F2 :=
    continuous_param_kernel_integral hMg hg_cont hg_bdd
      (contDiff_correctorKernel2 m).continuous (tsupport_correctorKernel2_subset m)
  have he1 : normalProjL (EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 (1, 0)) = 1 := rfl
  have ⟨hcd_on, hfd1, hfd2⟩ := contDiffOn_two_of_ker_compl isOpen_univ he1
    hw_cont.continuousOn hF1_cont.continuousOn hF2_cont.continuousOn
    (fun p _ ht ↦ (hasFDerivAt_tangentialCorrector_of_ne_zero hMg hg_cont hg_bdd ht).1)
    (fun p _ ht ↦ (hasFDerivAt_tangentialCorrector_of_ne_zero hMg hg_cont hg_bdd ht).2)
  have hcd : ContDiff ℝ 2 (tangentialCorrector g) := contDiffOn_univ.1 hcd_on
  have hfd1_all : ∀ p, fderiv ℝ (tangentialCorrector g) p = F1 p := fun p ↦ hfd1 p trivial
  have hfd2_all : ∀ p, fderiv ℝ (fderiv ℝ (tangentialCorrector g)) p = F2 p :=
    fun p ↦ hfd2 p trivial
  have hHol_F2 : HolderWith (C₃ * Kg) α F2 :=
    holderWith_correctorKernel2_integral hC0_2 hC1_2 hK2_bdd hDK2_bdd hα hα1 hg_hol
  refine ⟨hcd, tangentialCorrector_zero g, fun y ↦ ?_, fun y ↦ ?_,
    abs_tangentialCorrector_le hMg hg_bdd, fun p ↦ ?_, fun p ↦ ?_, ?_⟩
  · rw [hfd1_all]
    simp [F1]
  · rw [hfd2_all, show F2 (WithLp.toLp 2 (0, y)) =
      g y • normalHessianForm (EuclideanSpace ℝ (Fin m)) +
        tangentialKernelIntegral (correctorKernel2 m) g (WithLp.toLp 2 (0, y)) from
      correctorKernel2_integral_decomp hg_cont _, tangentialKernelIntegral_zero, add_zero]
  · rw [hfd1_all]
    have hI := norm_param_kernel_integral_le hMg hg_cont hg_bdd
      (contDiff_correctorKernel1 m).continuous (tsupport_correctorKernel1_subset m) hK1_bdd p
    simp only [F1, C₁, norm_smul, Real.norm_eq_abs, Real.coe_toNNReal _ (mul_nonneg hV1 hC0_1)]
    calc |(WithLp.ofLp p).1| * ‖∫ z, g ((WithLp.ofLp p).2 + (WithLp.ofLp p).1 • z) •
            correctorKernel1 m z‖
        ≤ |(WithLp.ofLp p).1| * (V1 * C0_1 * Mg) := mul_le_mul_of_nonneg_left hI (abs_nonneg _)
      _ = V1 * C0_1 * |(WithLp.ofLp p).1| * Mg := by ring
  · refine (opNorm_multilinear2_le_bilinear _ (F2 p) fun v ↦ ?_).trans ?_
    · rw [iteratedFDeriv_two_apply, hfd2_all]
    · simp only [F2, C₂, Real.coe_toNNReal _ (mul_nonneg hV1 hC0_2)]
      exact norm_param_kernel_integral_le hMg hg_cont hg_bdd
        (contDiff_correctorKernel2 m).continuous (tsupport_correctorKernel2_subset m) hK2_bdd p
  · refine holderWith_of_dist_le fun p₁ p₂ ↦ ?_
    rw [dist_eq_norm]
    refine (opNorm_multilinear2_le_bilinear _ (F2 p₁ - F2 p₂) fun v ↦ ?_).trans ?_
    · simp only [sub_apply, iteratedFDeriv_two_apply, hfd2_all]
    · simpa [dist_eq_norm] using hHol_F2.dist_le p₁ p₂

/-- Euclidean-space wrapper for `tangentialCorrector`, defined on
`EuclideanSpace ℝ (Fin (m + 1))` via `splitFirstEquiv m`. -/
def euclideanTangentialCorrector {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  tangentialCorrector g ((splitFirstEquiv m).symm x)

/-- Complete global `C^{2,α}` regularity and quantitative bounds for
`euclideanTangentialCorrector g` on `EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem exists_euclideanTangentialCorrector_bounds (m : ℕ) :
    ∃ C₁ C₂ C₃ : ℝ≥0,
      ∀ {α Kg : ℝ≥0} {Mg : ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ},
        0 < α → α ≤ 1 → 0 ≤ Mg → (∀ y, |g y| ≤ Mg) → HolderWith Kg α g →
        ContDiff ℝ 2 (euclideanTangentialCorrector g) ∧
        (∀ x, x 0 = 0 → euclideanTangentialCorrector g x = 0) ∧
        (∀ x, x 0 = 0 → fderiv ℝ (euclideanTangentialCorrector g) x = 0) ∧
        (∀ x, x 0 = 0 → ∀ i j : Fin (m + 1),
          fderiv ℝ (fderiv ℝ (euclideanTangentialCorrector g)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            if i = 0 ∧ j = 0 then g (WithLp.toLp 2 fun k ↦ x k.succ) else 0) ∧
        (∀ x, |euclideanTangentialCorrector g x| ≤ (1 / 2 : ℝ) * (x 0) ^ 2 * Mg) ∧
        (∀ x, ‖fderiv ℝ (euclideanTangentialCorrector g) x‖ ≤ C₁ * |x 0| * Mg) ∧
        (∀ x, ‖iteratedFDeriv ℝ 2 (euclideanTangentialCorrector g) x‖ ≤ C₂ * Mg) ∧
        HolderWith (C₃ * Kg) α (iteratedFDeriv ℝ 2 (euclideanTangentialCorrector g)) := by
  obtain ⟨C₁, C₂, C₃, h⟩ := exists_tangentialCorrector_bounds m
  refine ⟨C₁, C₂, C₃, fun {α Kg Mg g} hα hα1 hMg hg_bdd hg_hol ↦ ?_⟩
  obtain ⟨hcd, h0, hf0, hff0, hb0, hb1, hb2, hhol2⟩ := h hα hα1 hMg hg_bdd hg_hol
  let e := (splitFirstEquiv m).symm
  let eL : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
    e.toContinuousLinearMap
  have hcomp_eq : euclideanTangentialCorrector g = tangentialCorrector g ∘ e := rfl
  have hcd_e : ContDiff ℝ 2 (euclideanTangentialCorrector g) :=
    hcd.comp e.toContinuousLinearEquiv.contDiff
  have hfd1_e : ∀ x, fderiv ℝ (euclideanTangentialCorrector g) x =
      (fderiv ℝ (tangentialCorrector g) (e x)).comp eL := fun x ↦
    ((hcd.differentiable (by norm_num) (e x)).hasFDerivAt.comp x eL.hasFDerivAt).fderiv
  have hfd2_e : ∀ x v w, fderiv ℝ (fderiv ℝ (euclideanTangentialCorrector g)) x v w =
      fderiv ℝ (fderiv ℝ (tangentialCorrector g)) (e x) (e v) (e w) := fun x v w ↦ by
    have hfun : fderiv ℝ (euclideanTangentialCorrector g) =
        fun z ↦ (fderiv ℝ (tangentialCorrector g) (e z)).comp eL :=
      funext hfd1_e
    have hdiff_d1 : DifferentiableAt ℝ (fderiv ℝ (tangentialCorrector g)) (e x) :=
      (hcd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (e x)
    let hcomp_clm :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
        (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) ℝ).flip eL
    have hderiv := (hcomp_clm.hasFDerivAt.comp x
      (hdiff_d1.hasFDerivAt.comp x eL.hasFDerivAt)).fderiv
    have hfun2 : (fun z ↦ (fderiv ℝ (tangentialCorrector g) (e z)).comp eL) =
        ⇑hcomp_clm ∘ fderiv ℝ (tangentialCorrector g) ∘ ⇑e := rfl
    rw [hfun, hfun2, hderiv]
    simp [hcomp_clm, eL]
  have hit2_norm : ∀ x, ‖iteratedFDeriv ℝ 2 (euclideanTangentialCorrector g) x‖ =
      ‖iteratedFDeriv ℝ 2 (tangentialCorrector g) (e x)‖ := fun x ↦ by
    rw [hcomp_eq]
    exact e.norm_iteratedFDeriv_comp_right (tangentialCorrector g) x 2
  have hit2_dist_le : ∀ x y, dist (iteratedFDeriv ℝ 2 (euclideanTangentialCorrector g) x)
      (iteratedFDeriv ℝ 2 (euclideanTangentialCorrector g) y) ≤
      dist (iteratedFDeriv ℝ 2 (tangentialCorrector g) (e x))
        (iteratedFDeriv ℝ 2 (tangentialCorrector g) (e y)) := fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
    have hval : (iteratedFDeriv ℝ 2 (euclideanTangentialCorrector g) x -
          iteratedFDeriv ℝ 2 (euclideanTangentialCorrector g) y) v =
        (iteratedFDeriv ℝ 2 (tangentialCorrector g) (e x) -
          iteratedFDeriv ℝ 2 (tangentialCorrector g) (e y)) (fun i ↦ e (v i)) := by
      simp only [sub_apply, iteratedFDeriv_two_apply, hfd2_e]
    rw [hval]
    calc ‖(iteratedFDeriv ℝ 2 (tangentialCorrector g) (e x) -
            iteratedFDeriv ℝ 2 (tangentialCorrector g) (e y)) (fun i ↦ e (v i))‖
        ≤ ‖iteratedFDeriv ℝ 2 (tangentialCorrector g) (e x) -
            iteratedFDeriv ℝ 2 (tangentialCorrector g) (e y)‖ * ∏ i : Fin 2, ‖e (v i)‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 (tangentialCorrector g) (e x) -
            iteratedFDeriv ℝ 2 (tangentialCorrector g) (e y)‖ * ∏ i : Fin 2, ‖v i‖ := by
          simp [e.norm_map]
  have hex_of_zero : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 = 0 →
      e x = WithLp.toLp 2 (0, WithLp.toLp 2 fun k ↦ x k.succ) := fun x hx0 ↦ by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change (WithLp.ofLp ((splitFirstEquiv m).symm x)).1 = 0
      rw [splitFirstEquiv_symm_fst, hx0]
    · ext k
      exact splitFirstEquiv_symm_snd m x k
  refine ⟨hcd_e, fun x hx0 ↦ ?_, fun x hx0 ↦ ?_, fun x hx0 i j ↦ ?_,
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · rw [euclideanTangentialCorrector, hex_of_zero x hx0, h0]
  · rw [hfd1_e, hex_of_zero x hx0, hf0, ContinuousLinearMap.zero_comp]
  · rw [hfd2_e, hex_of_zero x hx0, hff0, smul_apply, smul_apply,
      normalHessianForm_apply, smul_eq_mul]
    simp only [e, splitFirstEquiv_symm_fst]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [hi, hj, EuclideanSpace.single]
  · simpa only [euclideanTangentialCorrector, e, splitFirstEquiv_symm_fst] using hb0 (e x)
  · rw [hfd1_e]
    have heL_le : ‖eL‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simp [eL]
    calc ‖(fderiv ℝ (tangentialCorrector g) (e x)).comp eL‖
        ≤ ‖fderiv ℝ (tangentialCorrector g) (e x)‖ * ‖eL‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (tangentialCorrector g) (e x)‖ * 1 := by gcongr
      _ = ‖fderiv ℝ (tangentialCorrector g) (e x)‖ := mul_one _
      _ ≤ C₁ * |x 0| * Mg := by
          simpa only [e, splitFirstEquiv_symm_fst] using hb1 (e x)
  · rw [hit2_norm]
    exact hb2 (e x)
  · refine holderWith_of_dist_le fun x y ↦ ?_
    refine (hit2_dist_le x y).trans ?_
    rw [← e.dist_map x y]
    exact hhol2.dist_le (e x) (e y)

end TangentialMollifier

end TauCeti.PDE
