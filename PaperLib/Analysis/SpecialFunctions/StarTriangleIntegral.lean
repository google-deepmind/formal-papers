module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Euclidean Inversion, Riesz Convolutions, and Symanzik's Conformal Star-Triangle Integral

This module develops Euclidean inversion $I(x) = \|x\|^{-2} x$ on `EuclideanSpace ℝ ι`, its
conformal chordal-distance identities and Lebesgue Jacobian determinant $\|z\|^{-2D}$ on
$\mathbb{R}^D$ ($D > 0$), the two-point Riesz--Schwinger convolution identity, and Symanzik's
three-point conformal star-triangle uniqueness identity under the uniqueness relation
$a_0 + a_1 + a_2 = D$, together with ultraviolet and infrared non-integrability sharpness
theorems and the three-dimensional unit-exponent specialization.

## Main declarations

* `EuclideanSpace.inversion`, `EuclideanSpace.inversion_def`, `EuclideanSpace.inversion_zero`,
  `EuclideanSpace.norm_inversion`, `EuclideanSpace.inversion_ne_zero`,
  `EuclideanSpace.inversion_eq_zero`, `EuclideanSpace.inversion_inversion`: unit-sphere inversion
  $I(x) = \|x\|^{-2} x$ on `EuclideanSpace ℝ ι` and its involutive norm properties.
* `EuclideanSpace.norm_inversion_sub_inversion_sq`, `EuclideanSpace.norm_inversion_sub_sq`:
  conformal squared-distance identities under Euclidean inversion.
* `EuclideanSpace.lintegral_inversion_eq`, `EuclideanSpace.integrable_inversion_iff`,
  `EuclideanSpace.integral_inversion_eq`: Lebesgue and Bochner change-of-variables formulas under
  inversion on `EuclideanSpace ℝ (Fin D)` for `0 < D` with Jacobian factor $(\|z\|^2)^{-D}$.
* `SpecialFunctions.rieszConvolution`, `SpecialFunctions.rieszConvolution_def`,
  `SpecialFunctions.rieszConvolution_symm`, `SpecialFunctions.integrable_rieszConvolution`,
  `SpecialFunctions.rieszConvolution_eq`: two-point Riesz--Schwinger convolution in dimension
  `0 < D` for `x₁ ≠ x₂`, `0 < a₁ < D / 2`, `0 < a₂ < D / 2`, and `D / 2 < a₁ + a₂`.
* `SpecialFunctions.starTriangleIntegral`, `SpecialFunctions.starTriangleIntegral_def`,
  `SpecialFunctions.integrable_starTriangle`, `SpecialFunctions.starTriangleIntegral_eq`:
  Symanzik's three-point conformal star-triangle integral in dimension `0 < D` under
  `a 0 + a 1 + a 2 = D` and `0 < a i < D / 2`.
* `SpecialFunctions.not_integrable_rieszConvolution_of_le_left`,
  `SpecialFunctions.not_integrable_rieszConvolution_of_sum_le`,
  `SpecialFunctions.not_integrable_starTriangle_of_le`,
  `SpecialFunctions.starTriangleIntegral_three_ones`: ultraviolet and infrared divergence
  sharpness results and exact three-dimensional evaluation at $a_0 = a_1 = a_2 = 1$.

## References

* K. B. Alkalaev, Semyon Mandrygin, *Multipoint conformal integrals in $D$ dimensions. Part II:
  Polygons and basis functions*, arXiv:2507.01904 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace EuclideanSpace

section InversionAlgebra

variable {ι : Type*} [Fintype ι]

/-- Unit-sphere Euclidean inversion $I(x) = (\|x\|^2)^{-1} x$ on `EuclideanSpace ℝ ι`, taking the
value `0` at the origin by division-by-zero totalization. -/
noncomputable def inversion (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (‖x‖ ^ 2)⁻¹ • x

/-- Definitional unfolding of `EuclideanSpace.inversion`. -/
theorem inversion_def (x : EuclideanSpace ℝ ι) :
    inversion x = (‖x‖ ^ 2)⁻¹ • x := by
  with_unfolding_all rfl

@[simp]
theorem inversion_zero : inversion (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [inversion_def]

/-- The norm of `EuclideanSpace.inversion x` is the reciprocal norm `‖x‖⁻¹`. -/
theorem norm_inversion (x : EuclideanSpace ℝ ι) : ‖inversion x‖ = ‖x‖⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [inversion_def, norm_smul, Real.norm_of_nonneg (by positivity), sq, mul_inv,
      mul_assoc, inv_mul_cancel₀ hnx, mul_one]

/-- Euclidean inversion preserves nonvanishing vectors. -/
theorem inversion_ne_zero {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) : inversion x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_inversion]
  exact inv_ne_zero (norm_ne_zero_iff.mpr hx)

@[simp]
theorem inversion_eq_zero {x : EuclideanSpace ℝ ι} : inversion x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hx
  exact inversion_ne_zero hx h

/-- Euclidean inversion is an involution on `EuclideanSpace ℝ ι \ {0}`. -/
@[simp]
theorem inversion_inversion {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    inversion (inversion x) = x := by
  have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [inversion_def (inversion x), norm_inversion, inv_pow, inv_inv, inversion_def x, smul_smul,
    mul_inv_cancel₀ hnx, one_smul]

/-- Conformal squared-distance identity under Euclidean inversion: for nonzero `x, y`,
`‖inversion x - inversion y‖ ^ 2 = ‖x - y‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2)`. -/
theorem norm_inversion_sub_inversion_sq {x y : EuclideanSpace ℝ ι} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖inversion x - inversion y‖ ^ 2 = ‖x - y‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hny : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_inversion, norm_inversion]
  rw [inversion_def x, inversion_def y, real_inner_smul_left, real_inner_smul_right]
  field_simp
  ring

/-- Mixed squared-distance identity under Euclidean inversion: for nonzero `z, u`,
`‖inversion z - u‖ ^ 2 = ‖u‖ ^ 2 * ‖z - inversion u‖ ^ 2 / ‖z‖ ^ 2`. -/
theorem norm_inversion_sub_sq {z u : EuclideanSpace ℝ ι} (hz : z ≠ 0) (hu : u ≠ 0) :
    ‖inversion z - u‖ ^ 2 = ‖u‖ ^ 2 * ‖z - inversion u‖ ^ 2 / ‖z‖ ^ 2 := by
  have hu' : inversion u ≠ 0 := inversion_ne_zero hu
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have h := norm_inversion_sub_inversion_sq hz hu'
  rw [inversion_inversion hu, norm_inversion] at h
  rw [h]
  field_simp

end InversionAlgebra

section InversionMeasure

private lemma inversion_eq_geomInversion {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    inversion x = EuclideanGeometry.inversion (0 : EuclideanSpace ℝ ι) 1 x := by
  simp [inversion_def, EuclideanGeometry.inversion_def, div_eq_mul_inv, inv_pow]

private lemma inversion_eq_geomInversion_fun (ι : Type*) [Fintype ι] :
    (inversion : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
      EuclideanGeometry.inversion (0 : EuclideanSpace ℝ ι) 1 :=
  funext inversion_eq_geomInversion

private noncomputable def inversionFDeriv {D : ℕ} (z : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  (1 / dist z 0) ^ 2 •
    ((ℝ ∙ (z - (0 : EuclideanSpace ℝ (Fin D))))ᗮ.reflection :
      EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D))

private lemma hasFDerivWithinAt_inversion_compl_zero {D : ℕ} {z : EuclideanSpace ℝ (Fin D)}
    (hz : z ∈ ({(0 : EuclideanSpace ℝ (Fin D))} : Set (EuclideanSpace ℝ (Fin D)))ᶜ) :
    HasFDerivWithinAt inversion (inversionFDeriv z)
      ({(0 : EuclideanSpace ℝ (Fin D))}ᶜ) z := by
  rw [inversion_eq_geomInversion_fun]
  exact (EuclideanGeometry.hasFDerivAt_inversion (c := 0) (R := 1) hz).hasFDerivWithinAt

private lemma injOn_inversion_compl_zero (D : ℕ) :
    InjOn (inversion : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
      ({(0 : EuclideanSpace ℝ (Fin D))}ᶜ) := by
  intro x hx y hy hxy
  have hx0 : x ≠ 0 := hx
  have hy0 : y ≠ 0 := hy
  calc
    x = inversion (inversion x) := (inversion_inversion hx0).symm
    _ = inversion (inversion y) := by rw [hxy]
    _ = y := inversion_inversion hy0

private lemma image_inversion_compl_zero (D : ℕ) :
    (inversion : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) ''
      ({(0 : EuclideanSpace ℝ (Fin D))}ᶜ) = {(0 : EuclideanSpace ℝ (Fin D))}ᶜ := by
  ext y
  simp only [mem_image, mem_compl_iff, mem_singleton_iff]
  refine ⟨?_, fun hy ↦ ⟨inversion y, inversion_ne_zero hy, inversion_inversion hy⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact inversion_ne_zero hx

private lemma abs_det_inversionFDeriv {D : ℕ} (z : EuclideanSpace ℝ (Fin D)) :
    |(inversionFDeriv z).det| = (‖z‖ ^ 2)⁻¹ ^ D := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin D)) := (ℝ ∙ (z - 0))ᗮ
  have hdet : (inversionFDeriv z).det =
      ((1 / dist z 0) ^ 2) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) *
        LinearMap.det K.reflection.toLinearMap := by
    change LinearMap.det (((1 / dist z 0) ^ 2) • K.reflection.toLinearMap) = _
    exact LinearMap.det_smul ((1 / dist z 0) ^ 2) K.reflection.toLinearMap
  rw [hdet, finrank_euclideanSpace_fin, Submodule.det_reflection, abs_mul]
  simp only [abs_pow, abs_neg, abs_one, one_pow, mul_one, dist_zero_right, one_div, inv_pow]
  rw [abs_of_nonneg (by positivity)]

private lemma volume_restrict_compl_zero {D : ℕ} (hD : 0 < D) :
    (volume : Measure (EuclideanSpace ℝ (Fin D))).restrict
      ({(0 : EuclideanSpace ℝ (Fin D))}ᶜ) = volume := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  exact restrict_compl_singleton 0

/-- Lebesgue change-of-variables formula under Euclidean inversion on `EuclideanSpace ℝ (Fin D)`
for `0 < D`: `∫⁻ y, f y = ∫⁻ z, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹ ^ D) * f (inversion z)`. -/
theorem lintegral_inversion_eq {D : ℕ} (hD : 0 < D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ≥0∞) :
    ∫⁻ y, f y = ∫⁻ z, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹ ^ D) * f (inversion z) := by
  let s : Set (EuclideanSpace ℝ (Fin D)) := {(0 : EuclideanSpace ℝ (Fin D))}ᶜ
  calc
    ∫⁻ y, f y = ∫⁻ y in inversion '' s, f y := by
      rw [image_inversion_compl_zero, volume_restrict_compl_zero hD]
    _ = ∫⁻ z in s, ENNReal.ofReal |(inversionFDeriv z).det| * f (inversion z) :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_singleton 0).compl
        (fun z hz ↦ hasFDerivWithinAt_inversion_compl_zero hz)
        (injOn_inversion_compl_zero D) f
    _ = ∫⁻ z, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹ ^ D) * f (inversion z) := by
      rw [volume_restrict_compl_zero hD]
      refine lintegral_congr fun z ↦ ?_
      rw [abs_det_inversionFDeriv]

/-- Integrability equivalence under Euclidean inversion on `EuclideanSpace ℝ (Fin D)` for `0 < D`:
`f` is integrable if and only if `z ↦ (‖z‖ ^ 2)⁻¹ ^ D * f (inversion z)` is integrable. -/
theorem integrable_inversion_iff {D : ℕ} (hD : 0 < D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    Integrable f ↔ Integrable (fun z ↦ (‖z‖ ^ 2)⁻¹ ^ D * f (inversion z)) := by
  let s : Set (EuclideanSpace ℝ (Fin D)) := {(0 : EuclideanSpace ℝ (Fin D))}ᶜ
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_singleton 0).compl (fun z hz ↦ hasFDerivWithinAt_inversion_compl_zero hz)
    (injOn_inversion_compl_zero D) f
  rw [image_inversion_compl_zero, IntegrableOn, IntegrableOn,
    volume_restrict_compl_zero hD] at hiff
  refine hiff.trans (integrable_congr (Filter.Eventually.of_forall fun z ↦ ?_))
  dsimp only
  rw [abs_det_inversionFDeriv, smul_eq_mul]

/-- Bochner change-of-variables formula under Euclidean inversion on `EuclideanSpace ℝ (Fin D)`
for `0 < D`: `∫ y, f y = ∫ z, (‖z‖ ^ 2)⁻¹ ^ D * f (inversion z)`. -/
theorem integral_inversion_eq {D : ℕ} (hD : 0 < D)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    ∫ y, f y = ∫ z, (‖z‖ ^ 2)⁻¹ ^ D * f (inversion z) := by
  let s : Set (EuclideanSpace ℝ (Fin D)) := {(0 : EuclideanSpace ℝ (Fin D))}ᶜ
  calc
    ∫ y, f y = ∫ y in inversion '' s, f y := by
      rw [image_inversion_compl_zero, volume_restrict_compl_zero hD]
    _ = ∫ z in s, |(inversionFDeriv z).det| • f (inversion z) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_singleton 0).compl
        (fun z hz ↦ hasFDerivWithinAt_inversion_compl_zero hz)
        (injOn_inversion_compl_zero D) f
    _ = ∫ z, (‖z‖ ^ 2)⁻¹ ^ D * f (inversion z) := by
      rw [volume_restrict_compl_zero hD]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [abs_det_inversionFDeriv, smul_eq_mul]

end InversionMeasure

end EuclideanSpace

namespace SpecialFunctions

open EuclideanSpace

/-! ### Definitions of Riesz Convolution and Symanzik's Star-Triangle Integral -/

/-- The normalized two-point Riesz--Schwinger convolution integral on `EuclideanSpace ℝ (Fin D)`,
$$\pi^{-D/2} \int_{\mathbb{R}^D} (\|z - x_1\|^2)^{-a_1} (\|z - x_2\|^2)^{-a_2}\,\mathrm{d}z.$$ -/
noncomputable def rieszConvolution (D : ℕ) (a₁ a₂ : ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin D),
    (Real.pi ^ ((D : ℝ) / 2))⁻¹ * (‖z - x₁‖ ^ 2) ^ (-a₁) * (‖z - x₂‖ ^ 2) ^ (-a₂)

/-- Definitional unfolding of `SpecialFunctions.rieszConvolution`. -/
theorem rieszConvolution_def (D : ℕ) (a₁ a₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin D)) :
    rieszConvolution D a₁ a₂ x₁ x₂ =
      ∫ z : EuclideanSpace ℝ (Fin D),
        (Real.pi ^ ((D : ℝ) / 2))⁻¹ * (‖z - x₁‖ ^ 2) ^ (-a₁) * (‖z - x₂‖ ^ 2) ^ (-a₂) := by
  with_unfolding_all rfl

/-- Symmetry of `SpecialFunctions.rieszConvolution` under simultaneous exchange of `(a₁, x₁)` and
`(a₂, x₂)`. -/
theorem rieszConvolution_symm (D : ℕ) (a₁ a₂ : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin D)) :
    rieszConvolution D a₁ a₂ x₁ x₂ = rieszConvolution D a₂ a₁ x₂ x₁ := by
  rw [rieszConvolution_def, rieszConvolution_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  ring

/-- Symanzik's normalized three-point conformal star-triangle integral on
`EuclideanSpace ℝ (Fin D)`,
$$\pi^{-D/2} \int_{\mathbb{R}^D} \prod_{i=0}^{2} (\|z - x_i\|^2)^{-a_i}\,\mathrm{d}z.$$ -/
noncomputable def starTriangleIntegral (D : ℕ) (a : Fin 3 → ℝ)
    (x : Fin 3 → EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∫ x₀ : EuclideanSpace ℝ (Fin D),
    (Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ i : Fin 3, (‖x₀ - x i‖ ^ 2) ^ (-a i)

/-- Definitional unfolding of `SpecialFunctions.starTriangleIntegral`. -/
theorem starTriangleIntegral_def (D : ℕ) (a : Fin 3 → ℝ)
    (x : Fin 3 → EuclideanSpace ℝ (Fin D)) :
    starTriangleIntegral D a x =
      ∫ x₀ : EuclideanSpace ℝ (Fin D),
        (Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ i : Fin 3, (‖x₀ - x i‖ ^ 2) ^ (-a i) := by
  with_unfolding_all rfl

/-! ### Internal Schwinger, Gaussian, and Scaling Helpers -/

section Helpers

private lemma integrable_comp_add_right_iff {D : ℕ}
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (t : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun x ↦ f (x + t)) volume ↔ Integrable f volume :=
  (measurePreserving_add_right volume t).integrable_comp_emb
    (Homeomorph.addRight t).measurableEmbedding

private lemma continuousAt_finset_prod {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} {f : ι → α → ℝ} {x₀ : α}
    (hf : ∀ j ∈ s, ContinuousAt (f j) x₀) :
    ContinuousAt (fun x ↦ ∏ j ∈ s, f j x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma setLIntegral_rpow_mul_exp_Ioi {s A : ℝ} (hs : 0 < s) (hA : 0 < A) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * Real.exp (-t * A)) =
      ENNReal.ofReal (Real.Gamma s * A ^ (-s)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(A * t))) (Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs hA
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(A * t)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
      mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)
  have heq : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * Real.exp (-t * A))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * Real.exp (-(A * t))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring_nf
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hs hA, one_div, Real.inv_rpow hA.le,
    Real.rpow_neg hA.le, mul_comm]

private lemma schwinger_ofReal_rpow_neg {s A : ℝ} (hs : 0 < s) (hA : 0 < A) :
    ENNReal.ofReal (A ^ (-s)) =
      ENNReal.ofReal (Real.Gamma s)⁻¹ *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * Real.exp (-t * A)) := by
  have hG : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  rw [setLIntegral_rpow_mul_exp_Ioi hs hA,
    ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, inv_mul_cancel₀ hG.ne', one_mul]

private lemma quad_complete_sq {D : ℕ} {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (z w : EuclideanSpace ℝ (Fin D)) :
    t₁ * ‖z - w‖ ^ 2 + t₂ * ‖z‖ ^ 2 =
      (t₁ + t₂) * ‖z - (t₁ / (t₁ + t₂)) • w‖ ^ 2 + (t₁ * t₂ / (t₁ + t₂)) * ‖w‖ ^ 2 := by
  have hT : t₁ + t₂ ≠ 0 := (add_pos ht₁ ht₂).ne'
  rw [norm_sub_sq_real z w, norm_sub_sq_real z ((t₁ / (t₁ + t₂)) • w),
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

private lemma lintegral_gaussian_euclideanSpace {D : ℕ} {c : ℝ} (hc : 0 < c)
    (u : EuclideanSpace ℝ (Fin D)) :
    (∫⁻ z : EuclideanSpace ℝ (Fin D), ENNReal.ofReal (Real.exp (-c * ‖z - u‖ ^ 2))) =
      ENNReal.ofReal ((Real.pi / c) ^ ((D : ℝ) / 2)) := by
  have hshift :
      (∫⁻ z : EuclideanSpace ℝ (Fin D), ENNReal.ofReal (Real.exp (-c * ‖z - u‖ ^ 2))) =
        ∫⁻ z : EuclideanSpace ℝ (Fin D), ENNReal.ofReal (Real.exp (-c * ‖z‖ ^ 2)) := by
    rw [← lintegral_add_right_eq_self (μ := volume)
      (fun z : EuclideanSpace ℝ (Fin D) ↦ ENNReal.ofReal (Real.exp (-c * ‖z - u‖ ^ 2))) u]
    refine lintegral_congr fun z ↦ ?_
    rw [add_sub_cancel_right]
  rw [hshift]
  let g : (Fin D → ℝ) → ℝ := fun y ↦ ∏ i : Fin D, Real.exp (-c * y i ^ 2)
  have hg_eq : ∀ y : Fin D → ℝ,
      Real.exp (-c * ‖WithLp.toLp 2 y‖ ^ 2) = g y := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hg_int : Integrable g volume :=
    Integrable.fintype_prod (f := fun (_ : Fin D) (t : ℝ) ↦ Real.exp (-c * t ^ 2))
      (fun _ ↦ integrable_exp_neg_mul_sq hc)
  have hg_nn : 0 ≤ᵐ[volume] g :=
    Filter.Eventually.of_forall fun y ↦ Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _
  have hg_val : ∫ y : Fin D → ℝ, g y = (Real.pi / c) ^ ((D : ℝ) / 2) := by
    rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-c * t ^ 2)),
      Fintype.card_fin, integral_gaussian c, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast _ D, ← Real.rpow_mul (by positivity)]
    ring_nf
  let e : (Fin D → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin D) := MeasurableEquiv.toLp 2 (Fin D → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin D)
  rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
  have hcongr : (fun y : Fin D → ℝ ↦ ENNReal.ofReal (Real.exp (-c * ‖e y‖ ^ 2))) =
      fun y ↦ ENNReal.ofReal (g y) := by
    funext y
    exact congrArg ENNReal.ofReal (hg_eq y)
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, hg_val]

private lemma image_mul_right_Ioi {t : ℝ} (ht : 0 < t) :
    (fun s : ℝ ↦ s * t) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext u
  simp only [mem_image, mem_Ioi]
  refine ⟨?_, fun hu ↦ ⟨u / t, div_pos hu ht, div_mul_cancel₀ u ht.ne'⟩⟩
  rintro ⟨s, hs, rfl⟩
  exact mul_pos hs ht

private lemma setLIntegral_scale_Ioi {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioi (0 : ℝ), g u) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal t * g (s * t) := by
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s : ℝ ↦ s * t) t (Ioi 0) s := by
    intro s _
    simpa [one_mul] using ((hasDerivAt_id s).mul_const t).hasDerivWithinAt
  have hinj : InjOn (fun s : ℝ ↦ s * t) (Ioi 0) :=
    (mul_left_injective₀ ht.ne').injOn
  calc
    (∫⁻ u in Ioi (0 : ℝ), g u) = ∫⁻ u in (fun s : ℝ ↦ s * t) '' Ioi (0 : ℝ), g u := by
      rw [image_mul_right_Ioi ht]
    _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal |t| * g (s * t) :=
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj g
    _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal t * g (s * t) := by
      rw [abs_of_pos ht]

private lemma setLIntegral_beta_Ioi {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (u - 1) * (1 + s) ^ (-(u + v)))) =
      ENNReal.ofReal (Real.Gamma u * Real.Gamma v / Real.Gamma (u + v)) := by
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (u - 1) * (1 + s) ^ (-(u + v))) (Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_one_add_rpow hu hv
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s : ℝ ↦ s ^ (u - 1) * (1 + s) ^ (-(u + v)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦
      mul_nonneg (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg (by linarith) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    TauCeti.integral_rpow_mul_one_add_rpow hu hv, ProbabilityTheory.beta]

private lemma lintegral_double_schwinger_param {D : ℕ} {a₁ a₂ W : ℝ} (hW : 0 < W)
    (ha₁_lt : a₁ < (D : ℝ) / 2) (ha₂_lt : a₂ < (D : ℝ) / 2) (hsum : (D : ℝ) / 2 < a₁ + a₂) :
    (∫⁻ t₁ in Ioi (0 : ℝ), ∫⁻ t₂ in Ioi (0 : ℝ),
        ENNReal.ofReal (t₁ ^ (a₁ - 1) * t₂ ^ (a₂ - 1) *
          (t₁ + t₂) ^ (-(D : ℝ) / 2) * Real.exp (-(t₁ * t₂ / (t₁ + t₂)) * W))) =
      ENNReal.ofReal (Real.Gamma (a₁ + a₂ - (D : ℝ) / 2) *
        (Real.Gamma ((D : ℝ) / 2 - a₁) * Real.Gamma ((D : ℝ) / 2 - a₂) /
          Real.Gamma ((D : ℝ) - a₁ - a₂)) * W ^ ((D : ℝ) / 2 - a₁ - a₂)) := by
  let μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let K : ℝ → ℝ → ℝ≥0∞ := fun t₁ s ↦
    ENNReal.ofReal (t₁ ^ ((a₁ + a₂ - (D : ℝ) / 2) - 1) *
      Real.exp (-t₁ * (s / (1 + s) * W))) *
      ENNReal.ofReal (s ^ (a₂ - 1) * (1 + s) ^ (-(D : ℝ) / 2))
  have hscale :
      (∫⁻ t₁ in Ioi (0 : ℝ), ∫⁻ t₂ in Ioi (0 : ℝ),
          ENNReal.ofReal (t₁ ^ (a₁ - 1) * t₂ ^ (a₂ - 1) *
            (t₁ + t₂) ^ (-(D : ℝ) / 2) * Real.exp (-(t₁ * t₂ / (t₁ + t₂)) * W))) =
        ∫⁻ t₁, ∫⁻ s, K t₁ s ∂μI ∂μI := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t₁ (ht₁ : 0 < t₁) ↦ ?_
    rw [setLIntegral_scale_Ioi ht₁]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have h1s : 0 < 1 + s := by linarith
    have ht₂_rpow : (s * t₁) ^ (a₂ - 1) = s ^ (a₂ - 1) * t₁ ^ (a₂ - 1) :=
      Real.mul_rpow hs.le ht₁.le
    have hsum_rpow : (t₁ + s * t₁) ^ (-(D : ℝ) / 2) =
        t₁ ^ (-(D : ℝ) / 2) * (1 + s) ^ (-(D : ℝ) / 2) := by
      rw [show t₁ + s * t₁ = t₁ * (1 + s) by ring, Real.mul_rpow ht₁.le h1s.le]
    have ht₁_pow : t₁ * t₁ ^ (a₁ - 1) * t₁ ^ (a₂ - 1) * t₁ ^ (-(D : ℝ) / 2) =
        t₁ ^ ((a₁ + a₂ - (D : ℝ) / 2) - 1) := by
      calc
        t₁ * t₁ ^ (a₁ - 1) * t₁ ^ (a₂ - 1) * t₁ ^ (-(D : ℝ) / 2)
          = t₁ ^ (1 : ℝ) * t₁ ^ (a₁ - 1) * t₁ ^ (a₂ - 1) * t₁ ^ (-(D : ℝ) / 2) := by
            rw [Real.rpow_one]
        _ = t₁ ^ ((a₁ + a₂ - (D : ℝ) / 2) - 1) := by
            rw [← Real.rpow_add ht₁, ← Real.rpow_add ht₁, ← Real.rpow_add ht₁]
            congr 1
            ring
    have hexp_eq : -(t₁ * (s * t₁) / (t₁ + s * t₁)) * W = -t₁ * (s / (1 + s) * W) := by
      have ht₁_ne : t₁ ≠ 0 := ht₁.ne'
      have h1s_ne : 1 + s ≠ 0 := h1s.ne'
      field_simp
    dsimp only [K]
    rw [← ENNReal.ofReal_mul ht₁.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ht₂_rpow, hsum_rpow, hexp_eq]
    calc
      t₁ * (t₁ ^ (a₁ - 1) * (s ^ (a₂ - 1) * t₁ ^ (a₂ - 1)) *
          (t₁ ^ (-(D : ℝ) / 2) * (1 + s) ^ (-(D : ℝ) / 2)) *
          Real.exp (-t₁ * (s / (1 + s) * W)))
        = (t₁ * t₁ ^ (a₁ - 1) * t₁ ^ (a₂ - 1) * t₁ ^ (-(D : ℝ) / 2)) *
            Real.exp (-t₁ * (s / (1 + s) * W)) *
            (s ^ (a₂ - 1) * (1 + s) ^ (-(D : ℝ) / 2)) := by ring
      _ = t₁ ^ ((a₁ + a₂ - (D : ℝ) / 2) - 1) * Real.exp (-t₁ * (s / (1 + s) * W)) *
            (s ^ (a₂ - 1) * (1 + s) ^ (-(D : ℝ) / 2)) := by rw [ht₁_pow]
  have hK_meas : Measurable (Function.uncurry K) := by
    unfold Function.uncurry K
    fun_prop
  rw [hscale, lintegral_lintegral_swap hK_meas.aemeasurable]
  let γ : ℝ := a₁ + a₂ - (D : ℝ) / 2
  let u : ℝ := (D : ℝ) / 2 - a₁
  let v : ℝ := (D : ℝ) / 2 - a₂
  have hγ : 0 < γ := sub_pos.mpr hsum
  have hu : 0 < u := sub_pos.mpr ha₁_lt
  have hv : 0 < v := sub_pos.mpr ha₂_lt
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ
  have hinner :
      (∫⁻ s, ∫⁻ t₁, K t₁ s ∂μI ∂μI) =
        ENNReal.ofReal (Real.Gamma γ * W ^ (-γ)) *
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (u - 1) * (1 + s) ^ (-(u + v))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have h1s : 0 < 1 + s := by linarith
    have hsW : 0 < s / (1 + s) * W := by positivity
    simp only [K]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, setLIntegral_rpow_mul_exp_Ioi hγ hsW]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hdiv_rpow : (s / (1 + s) * W) ^ (-γ) = s ^ (-γ) * (1 + s) ^ γ * W ^ (-γ) := by
      rw [Real.mul_rpow (by positivity) hW.le, Real.div_rpow hs.le h1s.le,
        Real.rpow_neg h1s.le, div_eq_mul_inv, inv_inv]
    have hs_pow : s ^ (-γ) * s ^ (a₂ - 1) = s ^ (u - 1) := by
      rw [← Real.rpow_add hs]
      congr 1
      dsimp [γ, u]
      ring
    have h1s_pow : (1 + s) ^ γ * (1 + s) ^ (-(D : ℝ) / 2) = (1 + s) ^ (-(u + v)) := by
      rw [← Real.rpow_add h1s]
      congr 1
      dsimp [γ, u, v]
      ring
    calc
      Real.Gamma γ * (s / (1 + s) * W) ^ (-γ) * (s ^ (a₂ - 1) * (1 + s) ^ (-(D : ℝ) / 2))
        = Real.Gamma γ * W ^ (-γ) *
            ((s ^ (-γ) * s ^ (a₂ - 1)) * ((1 + s) ^ γ * (1 + s) ^ (-(D : ℝ) / 2))) := by
          rw [hdiv_rpow]
          ring
      _ = Real.Gamma γ * W ^ (-γ) * (s ^ (u - 1) * (1 + s) ^ (-(u + v))) := by
          rw [hs_pow, h1s_pow]
  rw [hinner, setLIntegral_beta_Ioi hu hv, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have huv : u + v = (D : ℝ) - a₁ - a₂ := by dsimp [u, v]; ring
  have hnegγ : -γ = (D : ℝ) / 2 - a₁ - a₂ := by dsimp [γ]; ring
  rw [huv, hnegγ]
  dsimp [γ, u, v]
  ring

private lemma lintegral_rieszConvolution_eq {D : ℕ} (hD : 0 < D) {a₁ a₂ : ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin D)} (hx : x₁ ≠ x₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₁_lt : a₁ < (D : ℝ) / 2) (ha₂_lt : a₂ < (D : ℝ) / 2) (hsum : (D : ℝ) / 2 < a₁ + a₂) :
    (∫⁻ z : EuclideanSpace ℝ (Fin D),
        ENNReal.ofReal ((Real.pi ^ ((D : ℝ) / 2))⁻¹ *
          (‖z - x₁‖ ^ 2) ^ (-a₁) * (‖z - x₂‖ ^ 2) ^ (-a₂))) =
      ENNReal.ofReal
        ((Real.Gamma ((D : ℝ) / 2 - a₁) * Real.Gamma ((D : ℝ) / 2 - a₂) *
            Real.Gamma (a₁ + a₂ - (D : ℝ) / 2)) /
          (Real.Gamma a₁ * Real.Gamma a₂ * Real.Gamma ((D : ℝ) - a₁ - a₂)) *
          (‖x₁ - x₂‖ ^ 2) ^ ((D : ℝ) / 2 - a₁ - a₂)) := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  let w : EuclideanSpace ℝ (Fin D) := x₁ - x₂
  have hw : w ≠ 0 := sub_ne_zero.mpr hx
  have hW : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hshift :
      (∫⁻ z : EuclideanSpace ℝ (Fin D),
          ENNReal.ofReal ((Real.pi ^ ((D : ℝ) / 2))⁻¹ *
            (‖z - x₁‖ ^ 2) ^ (-a₁) * (‖z - x₂‖ ^ 2) ^ (-a₂))) =
        ∫⁻ z : EuclideanSpace ℝ (Fin D),
          ENNReal.ofReal ((Real.pi ^ ((D : ℝ) / 2))⁻¹ *
            (‖z - w‖ ^ 2) ^ (-a₁) * (‖z‖ ^ 2) ^ (-a₂)) := by
    rw [← lintegral_add_right_eq_self
      (fun z : EuclideanSpace ℝ (Fin D) ↦
        ENNReal.ofReal ((Real.pi ^ ((D : ℝ) / 2))⁻¹ *
          (‖z - x₁‖ ^ 2) ^ (-a₁) * (‖z - x₂‖ ^ 2) ^ (-a₂))) x₂]
    refine lintegral_congr fun z ↦ ?_
    have hz1 : z + x₂ - x₁ = z - w := by dsimp [w]; abel
    rw [hz1, add_sub_cancel_right]
  rw [hshift]
  let μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : EuclideanSpace ℝ (Fin D) → ℝ → ℝ → ℝ≥0∞ := fun z t₁ t₂ ↦
    ENNReal.ofReal (t₁ ^ (a₁ - 1) * t₂ ^ (a₂ - 1) *
      Real.exp (-(t₁ * ‖z - w‖ ^ 2 + t₂ * ‖z‖ ^ 2)))
  let C₀ : ℝ := (Real.pi ^ ((D : ℝ) / 2))⁻¹ * (Real.Gamma a₁)⁻¹ * (Real.Gamma a₂)⁻¹
  have hGa₁ : 0 < Real.Gamma a₁ := Real.Gamma_pos_of_pos ha₁
  have hGa₂ : 0 < Real.Gamma a₂ := Real.Gamma_pos_of_pos ha₂
  have hpi : 0 < Real.pi ^ ((D : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin D), z ≠ 0 ∧ z ≠ w := by
    rw [eventually_and]
    exact ⟨compl_mem_ae_iff.mpr (measure_singleton 0),
      compl_mem_ae_iff.mpr (measure_singleton w)⟩
  have hschwinger :
      (∫⁻ z : EuclideanSpace ℝ (Fin D),
          ENNReal.ofReal ((Real.pi ^ ((D : ℝ) / 2))⁻¹ *
            (‖z - w‖ ^ 2) ^ (-a₁) * (‖z‖ ^ 2) ^ (-a₂))) =
        ENNReal.ofReal C₀ *
          ∫⁻ z : EuclideanSpace ℝ (Fin D), ∫⁻ t₁, ∫⁻ t₂, F z t₁ t₂ ∂μI ∂μI := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae (hae.mono fun z ⟨hz0, hzw⟩ ↦ ?_)
    have hzw_pos : 0 < ‖z - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzw))
    have hz0_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
    dsimp only
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      schwinger_ofReal_rpow_neg ha₁ hzw_pos, schwinger_ofReal_rpow_neg ha₂ hz0_pos]
    have hRearr :
        ENNReal.ofReal (Real.pi ^ ((D : ℝ) / 2))⁻¹ *
            (ENNReal.ofReal (Real.Gamma a₁)⁻¹ *
              ∫⁻ t₁, ENNReal.ofReal (t₁ ^ (a₁ - 1) * Real.exp (-t₁ * ‖z - w‖ ^ 2)) ∂μI) *
            (ENNReal.ofReal (Real.Gamma a₂)⁻¹ *
              ∫⁻ t₂, ENNReal.ofReal (t₂ ^ (a₂ - 1) * Real.exp (-t₂ * ‖z‖ ^ 2)) ∂μI) =
          ENNReal.ofReal C₀ *
            ((∫⁻ t₁, ENNReal.ofReal (t₁ ^ (a₁ - 1) * Real.exp (-t₁ * ‖z - w‖ ^ 2)) ∂μI) *
              ∫⁻ t₂, ENNReal.ofReal (t₂ ^ (a₂ - 1) * Real.exp (-t₂ * ‖z‖ ^ 2)) ∂μI) := by
      dsimp [C₀]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      ring
    rw [hRearr]
    congr 1
    have hfin2 :
        (∫⁻ t₂, ENNReal.ofReal (t₂ ^ (a₂ - 1) * Real.exp (-t₂ * ‖z‖ ^ 2)) ∂μI) ≠ ∞ := by
      rw [setLIntegral_rpow_mul_exp_Ioi ha₂ hz0_pos]
      exact ENNReal.ofReal_ne_top
    rw [← lintegral_mul_const' _ _ hfin2]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t₁ (ht₁ : 0 < t₁) ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t₂ (ht₂ : 0 < t₂) ↦ ?_
    dsimp only [F]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show -(t₁ * ‖z - w‖ ^ 2 + t₂ * ‖z‖ ^ 2) = -t₁ * ‖z - w‖ ^ 2 + -t₂ * ‖z‖ ^ 2 by ring,
      Real.exp_add]
    ring
  rw [hschwinger]
  have hF_meas3 : Measurable fun p : (EuclideanSpace ℝ (Fin D) × ℝ) × ℝ ↦
      F p.1.1 p.1.2 p.2 := by
    dsimp [F]
    fun_prop
  have hF_meas2 : Measurable (Function.uncurry fun z t₁ ↦ ∫⁻ t₂, F z t₁ t₂ ∂μI) := by
    change Measurable fun p : EuclideanSpace ℝ (Fin D) × ℝ ↦ ∫⁻ t₂, F p.1 p.2 t₂ ∂μI
    exact hF_meas3.lintegral_prod_right' (ν := μI)
  rw [lintegral_lintegral_swap hF_meas2.aemeasurable]
  have hswap2 :
      (∫⁻ t₁, ∫⁻ z : EuclideanSpace ℝ (Fin D), ∫⁻ t₂, F z t₁ t₂ ∂μI ∂volume ∂μI) =
        ∫⁻ t₁ in Ioi (0 : ℝ), ∫⁻ t₂ in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.pi ^ ((D : ℝ) / 2)) *
            ENNReal.ofReal (t₁ ^ (a₁ - 1) * t₂ ^ (a₂ - 1) *
              (t₁ + t₂) ^ (-(D : ℝ) / 2) * Real.exp (-(t₁ * t₂ / (t₁ + t₂)) * ‖w‖ ^ 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t₁ (ht₁ : 0 < t₁) ↦ ?_
    have hFt₁_meas : Measurable (Function.uncurry fun z t₂ ↦ F z t₁ t₂) := by
      unfold Function.uncurry
      dsimp [F]
      fun_prop
    rw [lintegral_lintegral_swap hFt₁_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t₂ (ht₂ : 0 < t₂) ↦ ?_
    have hT : 0 < t₁ + t₂ := add_pos ht₁ ht₂
    have hgauss_eq :
        (∫⁻ z : EuclideanSpace ℝ (Fin D), F z t₁ t₂) =
          ENNReal.ofReal (t₁ ^ (a₁ - 1) * t₂ ^ (a₂ - 1) *
              Real.exp (-(t₁ * t₂ / (t₁ + t₂)) * ‖w‖ ^ 2)) *
            ∫⁻ z : EuclideanSpace ℝ (Fin D),
              ENNReal.ofReal (Real.exp (-(t₁ + t₂) * ‖z - (t₁ / (t₁ + t₂)) • w‖ ^ 2)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun z ↦ ?_
      dsimp only [F]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [quad_complete_sq ht₁ ht₂ z w,
        show -((t₁ + t₂) * ‖z - (t₁ / (t₁ + t₂)) • w‖ ^ 2 + (t₁ * t₂ / (t₁ + t₂)) * ‖w‖ ^ 2) =
          -(t₁ * t₂ / (t₁ + t₂)) * ‖w‖ ^ 2 + -(t₁ + t₂) * ‖z - (t₁ / (t₁ + t₂)) • w‖ ^ 2 by ring,
        Real.exp_add]
      ring
    rw [hgauss_eq, lintegral_gaussian_euclideanSpace hT,
      Real.div_rpow Real.pi_pos.le hT.le,
      div_eq_mul_inv (Real.pi ^ ((D : ℝ) / 2)) ((t₁ + t₂) ^ ((D : ℝ) / 2)),
      ← Real.rpow_neg hT.le, neg_div]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hswap2]
  have hpull_pi :
      (∫⁻ t₁ in Ioi (0 : ℝ), ∫⁻ t₂ in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.pi ^ ((D : ℝ) / 2)) *
            ENNReal.ofReal (t₁ ^ (a₁ - 1) * t₂ ^ (a₂ - 1) *
              (t₁ + t₂) ^ (-(D : ℝ) / 2) * Real.exp (-(t₁ * t₂ / (t₁ + t₂)) * ‖w‖ ^ 2))) =
        ENNReal.ofReal (Real.pi ^ ((D : ℝ) / 2)) *
          ∫⁻ t₁ in Ioi (0 : ℝ), ∫⁻ t₂ in Ioi (0 : ℝ),
            ENNReal.ofReal (t₁ ^ (a₁ - 1) * t₂ ^ (a₂ - 1) *
              (t₁ + t₂) ^ (-(D : ℝ) / 2) * Real.exp (-(t₁ * t₂ / (t₁ + t₂)) * ‖w‖ ^ 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t₁ _ ↦ ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hpull_pi, lintegral_double_schwinger_param hW ha₁_lt ha₂_lt hsum]
  have hG12 : 0 < Real.Gamma ((D : ℝ) - a₁ - a₂) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hGu : 0 < Real.Gamma ((D : ℝ) / 2 - a₁) := Real.Gamma_pos_of_pos (by linarith)
  have hGv : 0 < Real.Gamma ((D : ℝ) / 2 - a₂) := Real.Gamma_pos_of_pos (by linarith)
  have hGγ : 0 < Real.Gamma (a₁ + a₂ - (D : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp [C₀, w]
  have hpi_ne : Real.pi ^ ((D : ℝ) / 2) ≠ 0 := hpi.ne'
  have hGa₁_ne : Real.Gamma a₁ ≠ 0 := hGa₁.ne'
  have hGa₂_ne : Real.Gamma a₂ ≠ 0 := hGa₂.ne'
  have hG12_ne : Real.Gamma ((D : ℝ) - a₁ - a₂) ≠ 0 := hG12.ne'
  field_simp

end Helpers

/-! ### Two-Point Riesz--Schwinger Convolution Theorem -/

/-- Lebesgue integrability of the two-point Riesz--Schwinger convolution integrand on
`EuclideanSpace ℝ (Fin D)` for `0 < D`, `x₁ ≠ x₂`, `0 < a₁ < D / 2`, `0 < a₂ < D / 2`, and
`D / 2 < a₁ + a₂`. -/
theorem integrable_rieszConvolution {D : ℕ} (hD : 0 < D) {a₁ a₂ : ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin D)} (hx : x₁ ≠ x₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₁_lt : a₁ < (D : ℝ) / 2) (ha₂_lt : a₂ < (D : ℝ) / 2) (hsum : (D : ℝ) / 2 < a₁ + a₂) :
    Integrable (fun z : EuclideanSpace ℝ (Fin D) ↦
      (Real.pi ^ ((D : ℝ) / 2))⁻¹ * (‖z - x₁‖ ^ 2) ^ (-a₁) * (‖z - x₂‖ ^ 2) ^ (-a₂)) := by
  let f : EuclideanSpace ℝ (Fin D) → ℝ := fun z ↦
    (Real.pi ^ ((D : ℝ) / 2))⁻¹ * (‖z - x₁‖ ^ 2) ^ (-a₁) * (‖z - x₂‖ ^ 2) ^ (-a₂)
  have hf_meas : Measurable f := by
    dsimp [f]
    fun_prop
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z ↦ by dsimp [f]; positivity)]
  rw [lintegral_rieszConvolution_eq hD hx ha₁ ha₂ ha₁_lt ha₂_lt hsum]
  exact ENNReal.ofReal_lt_top

/-- Exact Gamma evaluation of the two-point Riesz--Schwinger convolution integral on
`EuclideanSpace ℝ (Fin D)` for `0 < D`, `x₁ ≠ x₂`, `0 < a₁ < D / 2`, `0 < a₂ < D / 2`, and
`D / 2 < a₁ + a₂`. -/
theorem rieszConvolution_eq {D : ℕ} (hD : 0 < D) {a₁ a₂ : ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin D)} (hx : x₁ ≠ x₂) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₁_lt : a₁ < (D : ℝ) / 2) (ha₂_lt : a₂ < (D : ℝ) / 2) (hsum : (D : ℝ) / 2 < a₁ + a₂) :
    rieszConvolution D a₁ a₂ x₁ x₂ =
      (Real.Gamma ((D : ℝ) / 2 - a₁) * Real.Gamma ((D : ℝ) / 2 - a₂) *
          Real.Gamma (a₁ + a₂ - (D : ℝ) / 2)) /
        (Real.Gamma a₁ * Real.Gamma a₂ * Real.Gamma ((D : ℝ) - a₁ - a₂)) *
        (‖x₁ - x₂‖ ^ 2) ^ ((D : ℝ) / 2 - a₁ - a₂) := by
  rw [rieszConvolution_def]
  let f : EuclideanSpace ℝ (Fin D) → ℝ := fun z ↦
    (Real.pi ^ ((D : ℝ) / 2))⁻¹ * (‖z - x₁‖ ^ 2) ^ (-a₁) * (‖z - x₂‖ ^ 2) ^ (-a₂)
  have hf_meas : Measurable f := by
    dsimp [f]
    fun_prop
  have hf_nn : 0 ≤ᵐ[volume] f :=
    Filter.Eventually.of_forall fun z ↦ by dsimp [f]; positivity
  have hRHS_nn :
      0 ≤ (Real.Gamma ((D : ℝ) / 2 - a₁) * Real.Gamma ((D : ℝ) / 2 - a₂) *
            Real.Gamma (a₁ + a₂ - (D : ℝ) / 2)) /
          (Real.Gamma a₁ * Real.Gamma a₂ * Real.Gamma ((D : ℝ) - a₁ - a₂)) *
          (‖x₁ - x₂‖ ^ 2) ^ ((D : ℝ) / 2 - a₁ - a₂) := by
    have h1 : 0 < Real.Gamma ((D : ℝ) / 2 - a₁) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma ((D : ℝ) / 2 - a₂) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 0 < Real.Gamma (a₁ + a₂ - (D : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h4 : 0 < Real.Gamma a₁ := Real.Gamma_pos_of_pos ha₁
    have h5 : 0 < Real.Gamma a₂ := Real.Gamma_pos_of_pos ha₂
    have h6 : 0 < Real.Gamma ((D : ℝ) - a₁ - a₂) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae hf_nn hf_meas.aestronglyMeasurable,
    lintegral_rieszConvolution_eq hD hx ha₁ ha₂ ha₁_lt ha₂_lt hsum,
    ENNReal.toReal_ofReal hRHS_nn]

/-! ### Symanzik's Three-Point Conformal Star-Triangle Identity -/

private lemma starTriangle_inversion_ae_eq {D : ℕ} (hD : 0 < D) {a : Fin 3 → ℝ}
    {x : Fin 3 → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (hsum : ∑ i : Fin 3, a i = (D : ℝ)) :
    (fun z : EuclideanSpace ℝ (Fin D) ↦
        (‖z‖ ^ 2)⁻¹ ^ D * ((Real.pi ^ ((D : ℝ) / 2))⁻¹ *
          ∏ i : Fin 3, (‖inversion z + x 2 - x i‖ ^ 2) ^ (-a i))) =ᵐ[volume]
      fun z : EuclideanSpace ℝ (Fin D) ↦
        ((‖x 0 - x 2‖ ^ 2) ^ (-a 0) * (‖x 1 - x 2‖ ^ 2) ^ (-a 1)) *
          ((Real.pi ^ ((D : ℝ) / 2))⁻¹ *
            (‖z - inversion (x 0 - x 2)‖ ^ 2) ^ (-a 0) *
            (‖z - inversion (x 1 - x 2)‖ ^ 2) ^ (-a 1)) := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  let v₀ : EuclideanSpace ℝ (Fin D) := x 0 - x 2
  let v₁ : EuclideanSpace ℝ (Fin D) := x 1 - x 2
  have hv₀ : v₀ ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hv₁ : v₁ ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hsum3 : a 0 + a 1 + a 2 = (D : ℝ) := by
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin D),
      z ≠ 0 ∧ z ≠ inversion v₀ ∧ z ≠ inversion v₁ := by
    rw [eventually_and, eventually_and]
    exact ⟨compl_mem_ae_iff.mpr (measure_singleton 0),
      compl_mem_ae_iff.mpr (measure_singleton (inversion v₀)),
      compl_mem_ae_iff.mpr (measure_singleton (inversion v₁))⟩
  refine hae.mono fun z ⟨hz0, hzu₀, hzu₁⟩ ↦ ?_
  dsimp only
  have hnz : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
  have hnv₀ : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
  have hnv₁ : 0 < ‖v₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₁)
  have hnzu₀ : 0 < ‖z - inversion v₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzu₀))
  have hnzu₁ : 0 < ‖z - inversion v₁‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzu₁))
  rw [Fin.prod_univ_three]
  have hsub0 : inversion z + x 2 - x 0 = inversion z - v₀ := by dsimp [v₀]; abel
  have hsub1 : inversion z + x 2 - x 1 = inversion z - v₁ := by dsimp [v₁]; abel
  rw [hsub0, hsub1, add_sub_cancel_right]
  have hterm0 : (‖inversion z - v₀‖ ^ 2) ^ (-a 0) =
      (‖v₀‖ ^ 2) ^ (-a 0) * (‖z - inversion v₀‖ ^ 2) ^ (-a 0) * (‖z‖ ^ 2) ^ (a 0) := by
    rw [norm_inversion_sub_sq hz0 hv₀,
      Real.div_rpow (mul_nonneg hnv₀.le hnzu₀.le) hnz.le,
      Real.mul_rpow hnv₀.le hnzu₀.le, div_eq_mul_inv, ← Real.rpow_neg hnz.le, neg_neg]
  have hterm1 : (‖inversion z - v₁‖ ^ 2) ^ (-a 1) =
      (‖v₁‖ ^ 2) ^ (-a 1) * (‖z - inversion v₁‖ ^ 2) ^ (-a 1) * (‖z‖ ^ 2) ^ (a 1) := by
    rw [norm_inversion_sub_sq hz0 hv₁,
      Real.div_rpow (mul_nonneg hnv₁.le hnzu₁.le) hnz.le,
      Real.mul_rpow hnv₁.le hnzu₁.le, div_eq_mul_inv, ← Real.rpow_neg hnz.le, neg_neg]
  have hterm2 : (‖inversion z‖ ^ 2) ^ (-a 2) = (‖z‖ ^ 2) ^ (a 2) := by
    rw [norm_inversion, inv_pow, Real.inv_rpow hnz.le, ← Real.rpow_neg hnz.le, neg_neg]
  have hjac : (‖z‖ ^ 2)⁻¹ ^ D = (‖z‖ ^ 2) ^ (-(D : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast (‖z‖ ^ 2) D, ← Real.rpow_neg hnz.le]
  have hcancel : (‖z‖ ^ 2) ^ (-(D : ℝ)) * (‖z‖ ^ 2) ^ (a 0) *
      (‖z‖ ^ 2) ^ (a 1) * (‖z‖ ^ 2) ^ (a 2) = 1 := by
    rw [← Real.rpow_add hnz, ← Real.rpow_add hnz, ← Real.rpow_add hnz,
      show -(D : ℝ) + a 0 + a 1 + a 2 = 0 by linarith, Real.rpow_zero]
  rw [hterm0, hterm1, hterm2, hjac]
  dsimp [v₀, v₁]
  calc
    (‖z‖ ^ 2) ^ (-(D : ℝ)) * ((Real.pi ^ ((D : ℝ) / 2))⁻¹ *
        (((‖x 0 - x 2‖ ^ 2) ^ (-a 0) * (‖z - inversion (x 0 - x 2)‖ ^ 2) ^ (-a 0) *
            (‖z‖ ^ 2) ^ a 0) *
          ((‖x 1 - x 2‖ ^ 2) ^ (-a 1) * (‖z - inversion (x 1 - x 2)‖ ^ 2) ^ (-a 1) *
            (‖z‖ ^ 2) ^ a 1) *
          (‖z‖ ^ 2) ^ a 2))
      = ((‖z‖ ^ 2) ^ (-(D : ℝ)) * (‖z‖ ^ 2) ^ a 0 * (‖z‖ ^ 2) ^ a 1 * (‖z‖ ^ 2) ^ a 2) *
          (((‖x 0 - x 2‖ ^ 2) ^ (-a 0) * (‖x 1 - x 2‖ ^ 2) ^ (-a 1)) *
            ((Real.pi ^ ((D : ℝ) / 2))⁻¹ *
              (‖z - inversion (x 0 - x 2)‖ ^ 2) ^ (-a 0) *
              (‖z - inversion (x 1 - x 2)‖ ^ 2) ^ (-a 1))) := by ring
    _ = ((‖x 0 - x 2‖ ^ 2) ^ (-a 0) * (‖x 1 - x 2‖ ^ 2) ^ (-a 1)) *
          ((Real.pi ^ ((D : ℝ) / 2))⁻¹ *
            (‖z - inversion (x 0 - x 2)‖ ^ 2) ^ (-a 0) *
            (‖z - inversion (x 1 - x 2)‖ ^ 2) ^ (-a 1)) := by rw [hcancel, one_mul]

/-- Lebesgue integrability of Symanzik's three-point conformal star-triangle integrand on
`EuclideanSpace ℝ (Fin D)` for `0 < D`, pairwise distinct `x 0, x 1, x 2`, `0 < a i < D / 2`, and
uniqueness exponent sum `∑ i, a i = D`. -/
theorem integrable_starTriangle {D : ℕ} {a : Fin 3 → ℝ}
    {x : Fin 3 → EuclideanSpace ℝ (Fin D)} (hD : 0 < D) (hx : Function.Injective x)
    (ha_pos : ∀ i, 0 < a i) (ha_lt : ∀ i, a i < (D : ℝ) / 2)
    (hsum : ∑ i : Fin 3, a i = (D : ℝ)) :
    Integrable (fun x₀ : EuclideanSpace ℝ (Fin D) ↦
      (Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ i : Fin 3, (‖x₀ - x i‖ ^ 2) ^ (-a i)) := by
  rw [← integrable_comp_add_right_iff (x 2), integrable_inversion_iff hD]
  refine (integrable_congr (starTriangle_inversion_ae_eq hD hx hsum)).mpr ?_
  have hv₀ : x 0 - x 2 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hv₁ : x 1 - x 2 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hu_ne : inversion (x 0 - x 2) ≠ inversion (x 1 - x 2) := by
    intro h
    have h' := congrArg inversion h
    rw [inversion_inversion hv₀, inversion_inversion hv₁] at h'
    exact hx.ne (by decide : (0 : Fin 3) ≠ 1) (sub_left_injective h')
  have hsum3 : a 0 + a 1 + a 2 = (D : ℝ) := by
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  have ha01 : (D : ℝ) / 2 < a 0 + a 1 := by
    have := ha_lt 2
    linarith
  exact (integrable_rieszConvolution hD hu_ne (ha_pos 0) (ha_pos 1)
    (ha_lt 0) (ha_lt 1) ha01).const_mul _

/-- Symanzik's three-point conformal star-triangle uniqueness identity on
`EuclideanSpace ℝ (Fin D)`: for `0 < D`, injective `x : Fin 3 → EuclideanSpace ℝ (Fin D)`,
`0 < a i < D / 2`, and `∑ i, a i = D`, the star integral evaluates to the product of pairwise
propagators with dual exponents `D / 2 - a k`. -/
theorem starTriangleIntegral_eq {D : ℕ} {a : Fin 3 → ℝ}
    {x : Fin 3 → EuclideanSpace ℝ (Fin D)} (hD : 0 < D) (hx : Function.Injective x)
    (ha_pos : ∀ i, 0 < a i) (ha_lt : ∀ i, a i < (D : ℝ) / 2)
    (hsum : ∑ i : Fin 3, a i = (D : ℝ)) :
    starTriangleIntegral D a x =
      (Real.Gamma ((D : ℝ) / 2 - a 0) * Real.Gamma ((D : ℝ) / 2 - a 1) *
          Real.Gamma ((D : ℝ) / 2 - a 2)) /
        (Real.Gamma (a 0) * Real.Gamma (a 1) * Real.Gamma (a 2)) *
        (‖x 0 - x 1‖ ^ 2) ^ (-((D : ℝ) / 2 - a 2)) *
        (‖x 0 - x 2‖ ^ 2) ^ (-((D : ℝ) / 2 - a 1)) *
        (‖x 1 - x 2‖ ^ 2) ^ (-((D : ℝ) / 2 - a 0)) := by
  rw [starTriangleIntegral_def,
    ← integral_add_right_eq_self
      (fun x₀ : EuclideanSpace ℝ (Fin D) ↦
        (Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ i : Fin 3, (‖x₀ - x i‖ ^ 2) ^ (-a i)) (x 2),
    integral_inversion_eq hD,
    integral_congr_ae (starTriangle_inversion_ae_eq hD hx hsum),
    integral_const_mul, ← rieszConvolution_def]
  have hv₀ : x 0 - x 2 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hv₁ : x 1 - x 2 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hv01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  have hu_ne : inversion (x 0 - x 2) ≠ inversion (x 1 - x 2) := by
    intro h
    have h' := congrArg inversion h
    rw [inversion_inversion hv₀, inversion_inversion hv₁] at h'
    exact hx.ne (by decide : (0 : Fin 3) ≠ 1) (sub_left_injective h')
  have hsum3 : a 0 + a 1 + a 2 = (D : ℝ) := by
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  have ha01 : (D : ℝ) / 2 < a 0 + a 1 := by
    have := ha_lt 2
    linarith
  rw [rieszConvolution_eq hD hu_ne (ha_pos 0) (ha_pos 1) (ha_lt 0) (ha_lt 1) ha01]
  have he1 : a 0 + a 1 - (D : ℝ) / 2 = (D : ℝ) / 2 - a 2 := by linarith
  have he2 : (D : ℝ) - a 0 - a 1 = a 2 := by linarith
  have he3 : (D : ℝ) / 2 - a 0 - a 1 = -((D : ℝ) / 2 - a 2) := by linarith
  rw [he1, he2, he3]
  have hnv₀ : 0 < ‖x 0 - x 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
  have hnv₁ : 0 < ‖x 1 - x 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₁)
  have hnv01 : 0 < ‖x 0 - x 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv01)
  have hinv_dist :
      (‖inversion (x 0 - x 2) - inversion (x 1 - x 2)‖ ^ 2) ^ (-((D : ℝ) / 2 - a 2)) =
        (‖x 0 - x 1‖ ^ 2) ^ (-((D : ℝ) / 2 - a 2)) *
          (‖x 0 - x 2‖ ^ 2) ^ ((D : ℝ) / 2 - a 2) *
          (‖x 1 - x 2‖ ^ 2) ^ ((D : ℝ) / 2 - a 2) := by
    rw [norm_inversion_sub_inversion_sq hv₀ hv₁, sub_sub_sub_cancel_right,
      Real.div_rpow hnv01.le (mul_nonneg hnv₀.le hnv₁.le),
      Real.mul_rpow hnv₀.le hnv₁.le, div_eq_mul_inv, mul_inv_rev,
      ← Real.rpow_neg hnv₀.le, ← Real.rpow_neg hnv₁.le, neg_neg]
    ring
  have hp02 : (‖x 0 - x 2‖ ^ 2) ^ (-a 0) * (‖x 0 - x 2‖ ^ 2) ^ ((D : ℝ) / 2 - a 2) =
      (‖x 0 - x 2‖ ^ 2) ^ (-((D : ℝ) / 2 - a 1)) := by
    rw [← Real.rpow_add hnv₀]
    congr 1
    linarith
  have hp12 : (‖x 1 - x 2‖ ^ 2) ^ (-a 1) * (‖x 1 - x 2‖ ^ 2) ^ ((D : ℝ) / 2 - a 2) =
      (‖x 1 - x 2‖ ^ 2) ^ (-((D : ℝ) / 2 - a 0)) := by
    rw [← Real.rpow_add hnv₁]
    congr 1
    linarith
  rw [hinv_dist]
  calc
    ((‖x 0 - x 2‖ ^ 2) ^ (-a 0) * (‖x 1 - x 2‖ ^ 2) ^ (-a 1)) *
        ((Real.Gamma ((D : ℝ) / 2 - a 0) * Real.Gamma ((D : ℝ) / 2 - a 1) *
            Real.Gamma ((D : ℝ) / 2 - a 2)) /
          (Real.Gamma (a 0) * Real.Gamma (a 1) * Real.Gamma (a 2)) *
          ((‖x 0 - x 1‖ ^ 2) ^ (-((D : ℝ) / 2 - a 2)) *
            (‖x 0 - x 2‖ ^ 2) ^ ((D : ℝ) / 2 - a 2) *
            (‖x 1 - x 2‖ ^ 2) ^ ((D : ℝ) / 2 - a 2)))
      = (Real.Gamma ((D : ℝ) / 2 - a 0) * Real.Gamma ((D : ℝ) / 2 - a 1) *
            Real.Gamma ((D : ℝ) / 2 - a 2)) /
          (Real.Gamma (a 0) * Real.Gamma (a 1) * Real.Gamma (a 2)) *
          (‖x 0 - x 1‖ ^ 2) ^ (-((D : ℝ) / 2 - a 2)) *
          ((‖x 0 - x 2‖ ^ 2) ^ (-a 0) * (‖x 0 - x 2‖ ^ 2) ^ ((D : ℝ) / 2 - a 2)) *
          ((‖x 1 - x 2‖ ^ 2) ^ (-a 1) * (‖x 1 - x 2‖ ^ 2) ^ ((D : ℝ) / 2 - a 2)) := by ring
    _ = (Real.Gamma ((D : ℝ) / 2 - a 0) * Real.Gamma ((D : ℝ) / 2 - a 1) *
            Real.Gamma ((D : ℝ) / 2 - a 2)) /
          (Real.Gamma (a 0) * Real.Gamma (a 1) * Real.Gamma (a 2)) *
          (‖x 0 - x 1‖ ^ 2) ^ (-((D : ℝ) / 2 - a 2)) *
          (‖x 0 - x 2‖ ^ 2) ^ (-((D : ℝ) / 2 - a 1)) *
          (‖x 1 - x 2‖ ^ 2) ^ (-((D : ℝ) / 2 - a 0)) := by rw [hp02, hp12]

/-! ### Sharpness (Ultraviolet and Infrared Divergence) and Three-Dimensional Specialization -/

/-- Ultraviolet sharpness of the two-point Riesz convolution: for `0 < D`, `x₁ ≠ x₂`, and
`D / 2 ≤ a₁`, the Riesz convolution integrand fails to be Lebesgue integrable on
`EuclideanSpace ℝ (Fin D)`. -/
theorem not_integrable_rieszConvolution_of_le_left {D : ℕ} (hD : 0 < D) {a₁ a₂ : ℝ}
    {x₁ x₂ : EuclideanSpace ℝ (Fin D)} (hx : x₁ ≠ x₂) (ha₁ : (D : ℝ) / 2 ≤ a₁) :
    ¬ Integrable (fun z : EuclideanSpace ℝ (Fin D) ↦
      (Real.pi ^ ((D : ℝ) / 2))⁻¹ * (‖z - x₁‖ ^ 2) ^ (-a₁) * (‖z - x₂‖ ^ 2) ^ (-a₂)) := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  intro hint
  let g : EuclideanSpace ℝ (Fin D) → ℝ := fun z ↦
    (Real.pi ^ ((D : ℝ) / 2))⁻¹ * (‖z - x₂‖ ^ 2) ^ (-a₂)
  have hx_pos : 0 < ‖x₁ - x₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hg_pos : 0 < g x₁ := by
    dsimp [g]
    have : 0 < Real.pi ^ ((D : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    exact mul_pos (inv_pos.mpr this) (Real.rpow_pos_of_pos hx_pos _)
  have hg_cont : ContinuousAt g x₁ := by
    dsimp [g]
    exact continuousAt_const.mul
      (((continuous_id.sub continuous_const).norm.pow 2).continuousAt.rpow_const
        (Or.inl hx_pos.ne'))
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hg_cont (g x₁ / 2) (half_pos hg_pos)
  have hball_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin D) ↦ ‖y‖ ^ (-2 * a₁))
      (ball 0 r) volume := by
    have hshift : IntegrableOn (fun y : EuclideanSpace ℝ (Fin D) ↦
        (Real.pi ^ ((D : ℝ) / 2))⁻¹ * (‖y‖ ^ 2) ^ (-a₁) * (‖y + x₁ - x₂‖ ^ 2) ^ (-a₂))
        (ball 0 r) volume := by
      have h1 := (integrable_comp_add_right_iff x₁).mpr hint
      refine (h1.congr (Filter.Eventually.of_forall fun y ↦ ?_)).integrableOn
      simp only [add_sub_cancel_right]
    have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin D) ↦ ‖y‖ ^ (-2 * a₁))
        (volume.restrict (ball 0 r)) :=
      ((continuous_norm.measurable.pow_const _).aemeasurable).aestronglyMeasurable
    refine (hshift.const_mul (2 / g x₁)).mono' hmeas ?_
    have hae0 : ∀ᵐ y : EuclideanSpace ℝ (Fin D) ∂volume.restrict (ball 0 r), y ≠ 0 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))
    refine (ae_restrict_mem measurableSet_ball).mp (hae0.mono fun y hy0 hyball ↦ ?_)
    have hdist : dist (y + x₁) x₁ < r := by simpa [dist_eq_norm] using hyball
    have hgy : g x₁ / 2 ≤ g (y + x₁) := by
      have := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hr hdist)
      linarith
    have hpow : ‖y‖ ^ (-2 * a₁) = (‖y‖ ^ 2) ^ (-a₁) := by
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
      ring_nf
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), hpow]
    calc
      (‖y‖ ^ 2) ^ (-a₁) = (2 / g x₁) * (g x₁ / 2 * (‖y‖ ^ 2) ^ (-a₁)) := by
        field_simp [hg_pos.ne']
      _ ≤ (2 / g x₁) * (g (y + x₁) * (‖y‖ ^ 2) ^ (-a₁)) := by
        gcongr
      _ = (2 / g x₁) * ((Real.pi ^ ((D : ℝ) / 2))⁻¹ * (‖y‖ ^ 2) ^ (-a₁) *
            (‖y + x₁ - x₂‖ ^ 2) ^ (-a₂)) := by
        dsimp [g]
        ring
  have hlt := (TauCeti.integrableOn_norm_rpow_ball_iff (E := EuclideanSpace ℝ (Fin D))
    (mu := volume) hr_pos).mp hball_int
  rw [finrank_euclideanSpace_fin] at hlt
  linarith

/-- Infrared sharpness of the two-point Riesz convolution: for `0 < D` and `a₁ + a₂ ≤ D / 2`, the
Riesz convolution integrand fails to be Lebesgue integrable on `EuclideanSpace ℝ (Fin D)`. -/
theorem not_integrable_rieszConvolution_of_sum_le {D : ℕ} (hD : 0 < D) {a₁ a₂ : ℝ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin D)) (hsum : a₁ + a₂ ≤ (D : ℝ) / 2) :
    ¬ Integrable (fun z : EuclideanSpace ℝ (Fin D) ↦
      (Real.pi ^ ((D : ℝ) / 2))⁻¹ * (‖z - x₁‖ ^ 2) ^ (-a₁) * (‖z - x₂‖ ^ 2) ^ (-a₂)) := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  intro hint
  let R : ℝ := max 1 (2 * (‖x₁‖ + ‖x₂‖))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c₁ : ℝ := min ((1 / 4 : ℝ) ^ (-a₁)) ((4 : ℝ) ^ (-a₁))
  let c₂ : ℝ := min ((1 / 4 : ℝ) ^ (-a₂)) ((4 : ℝ) ^ (-a₂))
  let C : ℝ := (Real.pi ^ ((D : ℝ) / 2))⁻¹ * c₁ * c₂
  have hc₁_pos : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hc₂_pos : 0 < c₂ := lt_min (by positivity) (by positivity)
  have hpi_pos : 0 < Real.pi ^ ((D : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hrpow_bound : ∀ (a : ℝ) (u zn : ℝ), 0 < zn →
      (1 / 2) * zn ≤ u → u ≤ 2 * zn →
      min ((1 / 4 : ℝ) ^ (-a)) ((4 : ℝ) ^ (-a)) * zn ^ (-2 * a) ≤ (u ^ 2) ^ (-a) := by
    intro a u zn hzn hlo hhi
    have hu_pos : 0 < u := by linarith
    have hsq_lo : (1 / 4 : ℝ) * zn ^ 2 ≤ u ^ 2 := by nlinarith
    have hsq_hi : u ^ 2 ≤ 4 * zn ^ 2 := by nlinarith
    have hzn_pow : (zn ^ 2) ^ (-a) = zn ^ (-2 * a) := by
      rw [← Real.rpow_natCast zn 2, ← Real.rpow_mul hzn.le]
      ring_nf
    rcases le_total 0 (-a) with ha | ha
    · calc
        min ((1 / 4 : ℝ) ^ (-a)) ((4 : ℝ) ^ (-a)) * zn ^ (-2 * a)
          ≤ (1 / 4 : ℝ) ^ (-a) * (zn ^ 2) ^ (-a) := by
            rw [hzn_pow]
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = ((1 / 4 : ℝ) * zn ^ 2) ^ (-a) :=
            (Real.mul_rpow (by positivity) (sq_nonneg zn)).symm
        _ ≤ (u ^ 2) ^ (-a) := Real.rpow_le_rpow (by positivity) hsq_lo ha
    · have ha' : 0 ≤ a := neg_nonpos.mp ha
      calc
        min ((1 / 4 : ℝ) ^ (-a)) ((4 : ℝ) ^ (-a)) * zn ^ (-2 * a)
          ≤ (4 : ℝ) ^ (-a) * (zn ^ 2) ^ (-a) := by
            rw [hzn_pow]
            exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = (4 * zn ^ 2) ^ (-a) := (Real.mul_rpow (by positivity) (sq_nonneg zn)).symm
        _ ≤ (u ^ 2) ^ (-a) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) hsq_hi ha')
  have hext_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z‖ ^ (-2 * (a₁ + a₂)))
      (closedBall 0 R)ᶜ volume := by
    have hmeas : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin D) ↦ ‖z‖ ^ (-2 * (a₁ + a₂)))
        (volume.restrict (closedBall 0 R)ᶜ) :=
      ((continuous_norm.measurable.pow_const _).aemeasurable).aestronglyMeasurable
    refine (hint.integrableOn.const_mul C⁻¹).mono' hmeas ?_
    refine ae_restrict_of_forall_mem measurableSet_closedBall.compl fun z hz ↦ ?_
    have hzR : R < ‖z‖ := by simpa [mem_closedBall, dist_zero_right] using hz
    have hzn_pos : 0 < ‖z‖ := hR_pos.trans hzR
    have hx12 : 2 * (‖x₁‖ + ‖x₂‖) < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hzR
    have hb1_lo : (1 / 2) * ‖z‖ ≤ ‖z - x₁‖ := by
      have := norm_sub_norm_le z x₁
      have := norm_nonneg x₂
      linarith
    have hb1_hi : ‖z - x₁‖ ≤ 2 * ‖z‖ := by
      have := norm_sub_le z x₁
      have := norm_nonneg x₂
      linarith
    have hb2_lo : (1 / 2) * ‖z‖ ≤ ‖z - x₂‖ := by
      have := norm_sub_norm_le z x₂
      have := norm_nonneg x₁
      linarith
    have hb2_hi : ‖z - x₂‖ ≤ 2 * ‖z‖ := by
      have := norm_sub_le z x₂
      have := norm_nonneg x₁
      linarith
    have h1 := hrpow_bound a₁ ‖z - x₁‖ ‖z‖ hzn_pos hb1_lo hb1_hi
    have h2 := hrpow_bound a₂ ‖z - x₂‖ ‖z‖ hzn_pos hb2_lo hb2_hi
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hzn_pos.le _)]
    have hsplit : ‖z‖ ^ (-2 * (a₁ + a₂)) = ‖z‖ ^ (-2 * a₁) * ‖z‖ ^ (-2 * a₂) := by
      rw [← Real.rpow_add hzn_pos]
      congr 1
      ring
    calc
      ‖z‖ ^ (-2 * (a₁ + a₂))
        = C⁻¹ * ((Real.pi ^ ((D : ℝ) / 2))⁻¹ *
            (c₁ * ‖z‖ ^ (-2 * a₁)) * (c₂ * ‖z‖ ^ (-2 * a₂))) := by
          rw [hsplit]
          dsimp [C]
          field_simp [hC_pos.ne', hpi_pos.ne', hc₁_pos.ne', hc₂_pos.ne']
      _ ≤ C⁻¹ * ((Real.pi ^ ((D : ℝ) / 2))⁻¹ *
            (‖z - x₁‖ ^ 2) ^ (-a₁) * (‖z - x₂‖ ^ 2) ^ (-a₂)) := by
          gcongr
  have hlt := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
    (E := EuclideanSpace ℝ (Fin D)) (mu := volume) hR_pos).mp hext_int
  rw [finrank_euclideanSpace_fin] at hlt
  linarith

/-- Ultraviolet sharpness of Symanzik's three-point star-triangle integral: for `0 < D`, injective
`x : Fin 3 → EuclideanSpace ℝ (Fin D)`, and any index `i` with `D / 2 ≤ a i`, the star-triangle
integrand fails to be Lebesgue integrable on `EuclideanSpace ℝ (Fin D)`. -/
theorem not_integrable_starTriangle_of_le {D : ℕ} {a : Fin 3 → ℝ}
    {x : Fin 3 → EuclideanSpace ℝ (Fin D)} (hD : 0 < D) (hx : Function.Injective x)
    {i : Fin 3} (hai : (D : ℝ) / 2 ≤ a i) :
    ¬ Integrable (fun x₀ : EuclideanSpace ℝ (Fin D) ↦
      (Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ j : Fin 3, (‖x₀ - x j‖ ^ 2) ^ (-a j)) := by
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  intro hint
  let g : EuclideanSpace ℝ (Fin D) → ℝ := fun x₀ ↦
    (Real.pi ^ ((D : ℝ) / 2))⁻¹ * ∏ j ∈ Finset.univ.erase i, (‖x₀ - x j‖ ^ 2) ^ (-a j)
  have hg_pos : 0 < g (x i) := by
    dsimp [g]
    have hpi : 0 < Real.pi ^ ((D : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    refine mul_pos (inv_pos.mpr hpi) (Finset.prod_pos fun j hj ↦ ?_)
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    exact Real.rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hij)))) _
  have hg_cont : ContinuousAt g (x i) := by
    dsimp [g]
    refine continuousAt_const.mul (continuousAt_finset_prod fun j hj ↦ ?_)
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hpos : 0 < ‖x i - x j‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hij)))
    exact (((continuous_id.sub continuous_const).norm.pow 2).continuousAt.rpow_const
      (Or.inl hpos.ne'))
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hg_cont (g (x i) / 2) (half_pos hg_pos)
  have hball_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin D) ↦ ‖y‖ ^ (-2 * a i))
      (ball 0 r) volume := by
    have hshift : IntegrableOn (fun y : EuclideanSpace ℝ (Fin D) ↦
        g (y + x i) * (‖y‖ ^ 2) ^ (-a i)) (ball 0 r) volume := by
      have h1 := (integrable_comp_add_right_iff (x i)).mpr hint
      refine (h1.congr (Filter.Eventually.of_forall fun y ↦ ?_)).integrableOn
      dsimp [g]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (‖y + x i - x j‖ ^ 2) ^ (-a j))
        (Finset.mem_univ i), add_sub_cancel_right]
      ring
    have hmeas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin D) ↦ ‖y‖ ^ (-2 * a i))
        (volume.restrict (ball 0 r)) :=
      ((continuous_norm.measurable.pow_const _).aemeasurable).aestronglyMeasurable
    refine (hshift.const_mul (2 / g (x i))).mono' hmeas ?_
    refine (ae_restrict_mem measurableSet_ball).mono fun y hyball ↦ ?_
    have hdist : dist (y + x i) (x i) < r := by simpa [dist_eq_norm] using hyball
    have hgy : g (x i) / 2 ≤ g (y + x i) := by
      have := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hr hdist)
      linarith
    have hpow : ‖y‖ ^ (-2 * a i) = (‖y‖ ^ 2) ^ (-a i) := by
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
      ring_nf
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), hpow]
    calc
      (‖y‖ ^ 2) ^ (-a i) = (2 / g (x i)) * (g (x i) / 2 * (‖y‖ ^ 2) ^ (-a i)) := by
        field_simp [hg_pos.ne']
      _ ≤ (2 / g (x i)) * (g (y + x i) * (‖y‖ ^ 2) ^ (-a i)) := by
        gcongr
  have hlt := (TauCeti.integrableOn_norm_rpow_ball_iff (E := EuclideanSpace ℝ (Fin D))
    (mu := volume) hr_pos).mp hball_int
  rw [finrank_euclideanSpace_fin] at hlt
  linarith

/-- Three-dimensional unit-exponent specialization of Symanzik's conformal star-triangle integral:
for injective `x : Fin 3 → EuclideanSpace ℝ (Fin 3)` and `a = (1, 1, 1)`,
`starTriangleIntegral 3 (fun _ ↦ 1) x = π * √π / (‖x 0 - x 1‖ * ‖x 0 - x 2‖ * ‖x 1 - x 2‖)`. -/
theorem starTriangleIntegral_three_ones {x : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hx : Function.Injective x) :
    starTriangleIntegral 3 (fun _ ↦ 1) x =
      Real.pi * √Real.pi / (‖x 0 - x 1‖ * ‖x 0 - x 2‖ * ‖x 1 - x 2‖) := by
  have hD : 0 < 3 := by decide
  have ha_pos : ∀ i : Fin 3, 0 < (1 : ℝ) := fun _ ↦ one_pos
  have ha_lt : ∀ i : Fin 3, (1 : ℝ) < (3 : ℝ) / 2 := fun _ ↦ by norm_num
  have hsum : ∑ _i : Fin 3, (1 : ℝ) = (3 : ℝ) := by norm_num
  rw [starTriangleIntegral_eq hD hx ha_pos ha_lt hsum]
  have hhalf : ((3 : ℕ) : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  have hnorm_half : ∀ u : EuclideanSpace ℝ (Fin 3),
      (‖u‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖u‖⁻¹ := by
    intro u
    rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u)]
    norm_num
    exact Real.rpow_neg_one ‖u‖
  rw [hhalf, Real.Gamma_one_half_eq, Real.Gamma_one, hnorm_half, hnorm_half, hnorm_half]
  have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  calc
    (√Real.pi * √Real.pi * √Real.pi) / (1 * 1 * 1) *
        ‖x 0 - x 1‖⁻¹ * ‖x 0 - x 2‖⁻¹ * ‖x 1 - x 2‖⁻¹
      = Real.pi * √Real.pi * (‖x 0 - x 1‖⁻¹ * ‖x 0 - x 2‖⁻¹ * ‖x 1 - x 2‖⁻¹) := by
        rw [hsq]
        ring
    _ = Real.pi * √Real.pi / (‖x 0 - x 1‖ * ‖x 0 - x 2‖ * ‖x 1 - x 2‖) := by
        rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev]
        ring

end SpecialFunctions
