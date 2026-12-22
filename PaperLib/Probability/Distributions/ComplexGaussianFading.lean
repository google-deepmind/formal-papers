/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.Probability.Distributions.Rayleigh
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Complex Gaussian Fading Laws: Real/Imaginary Splitting, Exponential Power, and Rayleigh Modulus

This module connects the scalar proper complex Gaussian measure
`InformationTheory.complexGaussian1D m v` on `ℂ` with planar independent real Gaussians
(`ProbabilityTheory.gaussianReal`), exponential channel power laws (`ProbabilityTheory.expMeasure`),
and Rayleigh amplitude laws (`ProbabilityTheory.rayleighMeasure`), together with
universe-polymorphic `ProbabilityTheory.HasLaw` transport bridges, almost-sure nonvanishing,
and phase-compensated division.

## Main declarations

* `InformationTheory.map_complexToR2_complexGaussian1D_eq_pi`: for `0 ≤ v`, pushing forward
  `complexGaussian1D m v` along `complexToR2` agrees with the `WithLp.toLp 2` pushforward of the
  product of `gaussianReal m.re (v / 2).toNNReal` and `gaussianReal m.im (v / 2).toNNReal`.
* `InformationTheory.map_re_complexGaussian1D`, `InformationTheory.map_im_complexGaussian1D`,
  `InformationTheory.map_re_im_complexGaussian1D`,
  `InformationTheory.indepFun_re_im_complexGaussian1D`: real and imaginary coordinate marginals and
  coordinate independence under `complexGaussian1D m v` (`0 ≤ v`).
* `InformationTheory.map_norm_sq_sub_complexGaussian1D`,
  `InformationTheory.map_norm_sq_complexGaussian1D`,
  `InformationTheory.map_norm_sub_complexGaussian1D`,
  `InformationTheory.map_norm_complexGaussian1D`: exponential law `expMeasure v⁻¹` for the squared
  modulus and Rayleigh law `rayleighMeasure (Real.sqrt (v / 2))` for the modulus when `0 < v`.
* `InformationTheory.complexGaussian1D_singleton`,
  `InformationTheory.nullSingletonClass_complexGaussian1D`,
  `InformationTheory.ae_ne_zero_complexGaussian1D`: atomlessness and almost-sure nonvanishing when
  `0 < v`.
* `InformationTheory.map_inv_mul_complexGaussian1D`, `InformationTheory.map_div_complexGaussian1D`:
  phase-compensated reciprocal multiplication and division by a nonzero complex scalar `h ≠ 0`.
* `ProbabilityTheory.HasLaw.re_complexGaussian1D`, `ProbabilityTheory.HasLaw.im_complexGaussian1D`,
  `ProbabilityTheory.HasLaw.indepFun_re_im_complexGaussian1D`,
  `ProbabilityTheory.HasLaw.norm_sq_complexGaussian1D`,
  `ProbabilityTheory.HasLaw.norm_complexGaussian1D`,
  `ProbabilityTheory.HasLaw.ae_ne_zero_complexGaussian1D`,
  `ProbabilityTheory.HasLaw.const_mul_complexGaussian1D`,
  `ProbabilityTheory.HasLaw.inv_mul_complexGaussian1D`,
  `ProbabilityTheory.HasLaw.div_complexGaussian1D`: universe-polymorphic `HasLaw` bridges.
* `InformationTheory.exists_complexGaussian1D_norm_sq_eq_expMeasure`,
  `InformationTheory.not_map_norm_sq_complexGaussian1D_zero_eq_expMeasure`,
  `InformationTheory.not_map_norm_complexGaussian1D_zero_eq_rayleighMeasure`: non-vacuity and
  variance-positivity sharpness witnesses.

## References

* Ferdi Kara, Hakan Kaya, *Improved User Fairness in Decode-Forward Relaying Non-orthogonal
  Multiple Access Schemes with Imperfect SIC*, arXiv:2004.12353 (2020) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder ENNReal NNReal

namespace InformationTheory

private lemma posSemidef_unitMatrix_ofReal {v : ℝ} (hv : 0 ≤ v) :
    (Matrix.of fun _ _ : Unit ↦ (v : ℂ)).PosSemidef := by
  have hdiag : (Matrix.of fun _ _ : Unit ↦ (v : ℂ)) =
      Matrix.diagonal (fun _ ↦ (v : ℂ)) := by
    ext i j
    simp
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun _ ↦ Complex.nonneg_iff.mpr ⟨hv, rfl⟩

/-! ### 1. Planar coordinates, real/imaginary marginals, and independence -/

section PlanarCoordinates

/-- For `0 ≤ v`, pushing forward `complexGaussian1D m v` along `complexToR2` yields the
`WithLp.toLp 2` pushforward of independent real Gaussians with means `m.re`, `m.im` and common
variance `(v / 2).toNNReal`. -/
theorem map_complexToR2_complexGaussian1D_eq_pi (m : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    (complexGaussian1D m v).map complexToR2 =
      (Measure.pi fun i : Fin 2 ↦
          gaussianReal (complexToR2 m i) (v / 2).toNNReal).map
        (WithLp.toLp 2) := by
  have hmap := map_complexToR2_complexGaussian1D m hv
  rw [← Real.coe_toNNReal (v / 2) (by positivity)] at hmap
  rw [hmap, TauCeti.Probability.multivariateGaussian_smul_one_eq_map_pi]

/-- For `0 ≤ v`, the real part under `complexGaussian1D m v` has law
`gaussianReal m.re (v / 2).toNNReal`. -/
theorem map_re_complexGaussian1D (m : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    (complexGaussian1D m v).map Complex.re = gaussianReal m.re (v / 2).toNNReal := by
  have hre : Complex.re = (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ∘ complexToR2 := by
    funext z
    exact (complexToR2_eval_zero z).symm
  have hmeas_eval : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by fun_prop
  have hcomp :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ∘ (WithLp.toLp 2 : (Fin 2 → ℝ) → _) =
        Function.eval 0 := by
    funext y
    rfl
  conv_lhs => rw [hre]
  rw [← Measure.map_map hmeas_eval complexToR2.measurable,
    map_complexToR2_complexGaussian1D_eq_pi m hv,
    Measure.map_map hmeas_eval (by fun_prop), hcomp,
    (measurePreserving_eval _ (0 : Fin 2)).map_eq, complexToR2_eval_zero]

/-- For `0 ≤ v`, the imaginary part under `complexGaussian1D m v` has law
`gaussianReal m.im (v / 2).toNNReal`. -/
theorem map_im_complexGaussian1D (m : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    (complexGaussian1D m v).map Complex.im = gaussianReal m.im (v / 2).toNNReal := by
  have him : Complex.im = (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ∘ complexToR2 := by
    funext z
    exact (complexToR2_eval_one z).symm
  have hmeas_eval : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := by fun_prop
  have hcomp :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ∘ (WithLp.toLp 2 : (Fin 2 → ℝ) → _) =
        Function.eval 1 := by
    funext y
    rfl
  conv_lhs => rw [him]
  rw [← Measure.map_map hmeas_eval complexToR2.measurable,
    map_complexToR2_complexGaussian1D_eq_pi m hv,
    Measure.map_map hmeas_eval (by fun_prop), hcomp,
    (measurePreserving_eval _ (1 : Fin 2)).map_eq, complexToR2_eval_one]

/-- For `0 ≤ v`, pushing forward `complexGaussian1D m v` along `z ↦ (z.re, z.im)` produces the
product measure of `gaussianReal m.re (v / 2).toNNReal` and
`gaussianReal m.im (v / 2).toNNReal`. -/
theorem map_re_im_complexGaussian1D (m : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    (complexGaussian1D m v).map (fun z : ℂ ↦ (z.re, z.im)) =
      (gaussianReal m.re (v / 2).toNNReal).prod (gaussianReal m.im (v / 2).toNNReal) := by
  have hpair :
      (fun z : ℂ ↦ (z.re, z.im)) =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ∘ complexToR2 := by
    funext z
    simp [complexToR2_eval_zero, complexToR2_eval_one]
  have hmeas_pair : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) := by fun_prop
  have hcomp :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ∘
          (WithLp.toLp 2 : (Fin 2 → ℝ) → _) =
        fun y : Fin 2 → ℝ ↦ (y 0, y 1) := by
    funext y
    rfl
  rw [hpair, ← Measure.map_map hmeas_pair complexToR2.measurable,
    map_complexToR2_complexGaussian1D_eq_pi m hv,
    Measure.map_map hmeas_pair (by fun_prop), hcomp]
  have hmp := TauCeti.measurePreserving_eval_pair
    (fun i : Fin 2 ↦ gaussianReal (complexToR2 m i) (v / 2).toNNReal)
    (by decide : (0 : Fin 2) ≠ 1)
  simpa [complexToR2_eval_zero, complexToR2_eval_one] using hmp.map_eq

/-- For `0 ≤ v`, the real and imaginary parts `Complex.re` and `Complex.im` are independent under
`complexGaussian1D m v`. -/
theorem indepFun_re_im_complexGaussian1D (m : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    IndepFun Complex.re Complex.im (complexGaussian1D m v) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map Complex.continuous_re.measurable.aemeasurable
    Complex.continuous_im.measurable.aemeasurable, map_re_complexGaussian1D m hv,
    map_im_complexGaussian1D m hv]
  exact map_re_im_complexGaussian1D m hv

end PlanarCoordinates

/-! ### 2. Exponential power law and Rayleigh amplitude law -/

section PowerAndAmplitude

/-- For `0 < v`, the squared centered modulus `z ↦ ‖z - m‖ ^ 2` under `complexGaussian1D m v`
follows `expMeasure v⁻¹`. -/
theorem map_norm_sq_sub_complexGaussian1D (m : ℂ) {v : ℝ} (hv : 0 < v) :
    (complexGaussian1D m v).map (fun z : ℂ ↦ ‖z - m‖ ^ 2) = expMeasure v⁻¹ := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (v : ℂ)
  have hC : C.PosSemidef := posSemidef_unitMatrix_ofReal hv.le
  have hmod := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
    (fun _ : Unit ↦ m) hC ()
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  rw [complexGaussian1D_def, Measure.map_map (by fun_prop) hm]
  change (TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ m) C).map
      (fun z ↦ ‖z () - m‖ ^ 2) = expMeasure v⁻¹
  rw [hmod]
  simpa [C, one_div] using TauCeti.Probability.expMeasure_map_const_mul (r := 1) hv

/-- For `0 < v`, the squared modulus `z ↦ ‖z‖ ^ 2` under the centered scalar complex Gaussian
`complexGaussian1D 0 v` follows `expMeasure v⁻¹` (mean `v`). -/
theorem map_norm_sq_complexGaussian1D {v : ℝ} (hv : 0 < v) :
    (complexGaussian1D 0 v).map (fun z : ℂ ↦ ‖z‖ ^ 2) = expMeasure v⁻¹ := by
  simpa only [sub_zero] using map_norm_sq_sub_complexGaussian1D 0 hv

/-- For `0 < v`, the centered modulus `z ↦ ‖z - m‖` under `complexGaussian1D m v` follows
`rayleighMeasure (Real.sqrt (v / 2))`. -/
theorem map_norm_sub_complexGaussian1D (m : ℂ) {v : ℝ} (hv : 0 < v) :
    (complexGaussian1D m v).map (fun z : ℂ ↦ ‖z - m‖) =
      rayleighMeasure (Real.sqrt (v / 2)) := by
  let C : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (v : ℂ)
  have hC : C.PosSemidef := posSemidef_unitMatrix_ofReal hv.le
  have hre : 0 < (C () ()).re := by simpa [C] using hv
  have hmod := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
    (fun _ : Unit ↦ m) hC () hre
  have hm : Measurable (fun z : Unit → ℂ ↦ z ()) := measurable_pi_apply ()
  rw [complexGaussian1D_def, Measure.map_map (by fun_prop) hm]
  change (TauCeti.Probability.properComplexGaussianMeasure (fun _ : Unit ↦ m) C).map
      (fun z ↦ ‖z () - m‖) = rayleighMeasure (Real.sqrt (v / 2))
  rw [hmod]
  have hσ : 0 < Real.sqrt (v / 2) := Real.sqrt_pos.2 (half_pos hv)
  simpa [C] using (rayleighMeasure_eq_chiMeasure hσ).symm

/-- For `0 < v`, the modulus `z ↦ ‖z‖` under the centered scalar complex Gaussian
`complexGaussian1D 0 v` follows `rayleighMeasure (Real.sqrt (v / 2))`. -/
theorem map_norm_complexGaussian1D {v : ℝ} (hv : 0 < v) :
    (complexGaussian1D 0 v).map (fun z : ℂ ↦ ‖z‖) =
      rayleighMeasure (Real.sqrt (v / 2)) := by
  simpa only [sub_zero] using map_norm_sub_complexGaussian1D 0 hv

end PowerAndAmplitude

/-! ### 3. Non-degeneracy and phase-compensated division -/

section NondegeneracyAndDivision

/-- For `0 < v`, every singleton `{c} ⊆ ℂ` has zero `complexGaussian1D m v`-measure. -/
theorem complexGaussian1D_singleton (m c : ℂ) {v : ℝ} (hv : 0 < v) :
    complexGaussian1D m v {c} = 0 := by
  have hv2 : (v / 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact half_pos hv
  have _ : NullSingletonClass (gaussianReal m.re (v / 2).toNNReal) :=
    nullSingletonClass_gaussianReal hv2
  have hsub : ({c} : Set ℂ) ⊆ Complex.re ⁻¹' {c.re} := by
    intro z hz
    simp only [mem_singleton_iff] at hz
    simp [hz]
  refine le_antisymm ?_ zero_le
  calc
    complexGaussian1D m v {c}
      ≤ complexGaussian1D m v (Complex.re ⁻¹' {c.re}) := measure_mono hsub
    _ = ((complexGaussian1D m v).map Complex.re) {c.re} := by
        rw [Measure.map_apply Complex.continuous_re.measurable (measurableSet_singleton c.re)]
    _ = gaussianReal m.re (v / 2).toNNReal {c.re} := by
        rw [map_re_complexGaussian1D m hv.le]
    _ = 0 := measure_singleton c.re

/-- For `0 < v`, `complexGaussian1D m v` has null singletons (`NullSingletonClass`). -/
theorem nullSingletonClass_complexGaussian1D (m : ℂ) {v : ℝ} (hv : 0 < v) :
    NullSingletonClass (complexGaussian1D m v) :=
  ⟨fun c ↦ complexGaussian1D_singleton m c hv⟩

/-- For `0 < v`, `complexGaussian1D m v` is almost everywhere nonzero. -/
theorem ae_ne_zero_complexGaussian1D (m : ℂ) {v : ℝ} (hv : 0 < v) :
    ∀ᵐ z ∂complexGaussian1D m v, z ≠ 0 := by
  rw [ae_iff]
  simpa using complexGaussian1D_singleton m 0 hv

/-- Left multiplication by `h⁻¹` (`h ≠ 0`) transforms `complexGaussian1D m v` (`0 ≤ v`) to
`complexGaussian1D (h⁻¹ * m) (v / ‖h‖ ^ 2)`. -/
theorem map_inv_mul_complexGaussian1D (h m : ℂ) (hh : h ≠ 0) {v : ℝ} (hv : 0 ≤ v) :
    (complexGaussian1D m v).map (h⁻¹ * ·) =
      complexGaussian1D (h⁻¹ * m) (v / ‖h‖ ^ 2) := by
  have hnorm : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  rw [map_const_mul_complexGaussian1D h⁻¹ m hv, norm_inv]
  congr 1
  field_simp [hnorm]

/-- Phase-compensated division by `h ≠ 0` transforms `complexGaussian1D m v` (`0 ≤ v`) to
`complexGaussian1D (m / h) (v / ‖h‖ ^ 2)`. -/
theorem map_div_complexGaussian1D (h m : ℂ) (hh : h ≠ 0) {v : ℝ} (hv : 0 ≤ v) :
    (complexGaussian1D m v).map (· / h) =
      complexGaussian1D (m / h) (v / ‖h‖ ^ 2) := by
  have hfun : (fun z : ℂ ↦ z / h) = (h⁻¹ * ·) := by
    funext z
    rw [div_eq_inv_mul]
  rw [hfun, map_inv_mul_complexGaussian1D h m hh hv, ← div_eq_inv_mul m h]

end NondegeneracyAndDivision

end InformationTheory

/-! ### 4. Universe-polymorphic `HasLaw` bridges -/

namespace ProbabilityTheory

section HasLawBridges

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℂ} {m : ℂ} {v : ℝ}

/-- Real-part `HasLaw` marginal for a proper complex Gaussian random variable. -/
theorem HasLaw.re_complexGaussian1D
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D m v) P) (hv : 0 ≤ v) :
    HasLaw (fun ω ↦ (Z ω).re) (gaussianReal m.re (v / 2).toNNReal) P :=
  (HasLaw.mk Complex.continuous_re.measurable.aemeasurable
    (InformationTheory.map_re_complexGaussian1D m hv)).fun_comp hZ

/-- Imaginary-part `HasLaw` marginal for a proper complex Gaussian random variable. -/
theorem HasLaw.im_complexGaussian1D
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D m v) P) (hv : 0 ≤ v) :
    HasLaw (fun ω ↦ (Z ω).im) (gaussianReal m.im (v / 2).toNNReal) P :=
  (HasLaw.mk Complex.continuous_im.measurable.aemeasurable
    (InformationTheory.map_im_complexGaussian1D m hv)).fun_comp hZ

/-- Independence of the real and imaginary parts of a proper complex Gaussian random variable. -/
theorem HasLaw.indepFun_re_im_complexGaussian1D
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D m v) P) (hv : 0 ≤ v) :
    IndepFun (fun ω ↦ (Z ω).re) (fun ω ↦ (Z ω).im) P := by
  have _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  rw [indepFun_iff_hasLaw_prodMk_prod (hZ.re_complexGaussian1D hv) (hZ.im_complexGaussian1D hv)]
  exact (HasLaw.mk (by fun_prop)
    (InformationTheory.map_re_im_complexGaussian1D m hv)).fun_comp hZ

/-- Exponential `HasLaw` for the squared modulus of a centered proper complex Gaussian random
variable with `0 < v`. -/
theorem HasLaw.norm_sq_complexGaussian1D
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D 0 v) P) (hv : 0 < v) :
    HasLaw (fun ω ↦ ‖Z ω‖ ^ 2) (expMeasure v⁻¹) P :=
  (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable
    (InformationTheory.map_norm_sq_complexGaussian1D hv)).fun_comp hZ

/-- Rayleigh `HasLaw` for the modulus of a centered proper complex Gaussian random variable with
`0 < v`. -/
theorem HasLaw.norm_complexGaussian1D
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D 0 v) P) (hv : 0 < v) :
    HasLaw (fun ω ↦ ‖Z ω‖) (rayleighMeasure (Real.sqrt (v / 2))) P :=
  (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖).aemeasurable
    (InformationTheory.map_norm_complexGaussian1D hv)).fun_comp hZ

/-- Almost-sure nonvanishing for a proper complex Gaussian random variable with `0 < v`. -/
theorem HasLaw.ae_ne_zero_complexGaussian1D
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D m v) P) (hv : 0 < v) :
    ∀ᵐ ω ∂P, Z ω ≠ 0 := by
  have hmeas : Measurable (fun z : ℂ ↦ z ≠ 0) :=
    measurableSet_setOfPred.1 (measurableSet_singleton (0 : ℂ)).compl
  exact (hZ.ae_iff hmeas).2 (InformationTheory.ae_ne_zero_complexGaussian1D m hv)

/-- Scalar multiplication `HasLaw` transport for a proper complex Gaussian random variable. -/
theorem HasLaw.const_mul_complexGaussian1D
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D m v) P) (g : ℂ) (hv : 0 ≤ v) :
    HasLaw (fun ω ↦ g * Z ω)
      (InformationTheory.complexGaussian1D (g * m) (v * ‖g‖ ^ 2)) P :=
  (HasLaw.mk (by fun_prop)
    (InformationTheory.map_const_mul_complexGaussian1D g m hv)).fun_comp hZ

/-- Left reciprocal multiplication `HasLaw` transport for a proper complex Gaussian random
variable. -/
theorem HasLaw.inv_mul_complexGaussian1D
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D m v) P) {h : ℂ} (hh : h ≠ 0)
    (hv : 0 ≤ v) :
    HasLaw (fun ω ↦ h⁻¹ * Z ω)
      (InformationTheory.complexGaussian1D (h⁻¹ * m) (v / ‖h‖ ^ 2)) P :=
  (HasLaw.mk (by fun_prop)
    (InformationTheory.map_inv_mul_complexGaussian1D h m hh hv)).fun_comp hZ

/-- Phase-compensated division `HasLaw` transport for a proper complex Gaussian random variable. -/
theorem HasLaw.div_complexGaussian1D
    (hZ : HasLaw Z (InformationTheory.complexGaussian1D m v) P) {h : ℂ} (hh : h ≠ 0)
    (hv : 0 ≤ v) :
    HasLaw (fun ω ↦ Z ω / h)
      (InformationTheory.complexGaussian1D (m / h) (v / ‖h‖ ^ 2)) P :=
  (HasLaw.mk (by fun_prop)
    (InformationTheory.map_div_complexGaussian1D h m hh hv)).fun_comp hZ

end HasLawBridges

end ProbabilityTheory

/-! ### 5. Non-vacuity and sharpness witnesses -/

namespace InformationTheory

section Witnesses

/-- Non-vacuity witness at `v = 2`: `complexGaussian1D 0 2` is a probability measure whose
squared modulus obeys `expMeasure (1 / 2)` and whose modulus obeys `rayleighMeasure 1`. -/
theorem exists_complexGaussian1D_norm_sq_eq_expMeasure :
    ∃ v : ℝ, 0 < v ∧ IsProbabilityMeasure (complexGaussian1D 0 v) ∧
      (complexGaussian1D 0 v).map (fun z : ℂ ↦ ‖z‖ ^ 2) = expMeasure (1 / 2) ∧
      (complexGaussian1D 0 v).map (fun z : ℂ ↦ ‖z‖) = rayleighMeasure 1 := by
  refine ⟨2, by norm_num, inferInstance, ?_, ?_⟩
  · simpa [one_div] using map_norm_sq_complexGaussian1D (v := 2) (by norm_num)
  · simpa using map_norm_complexGaussian1D (v := 2) (by norm_num)

/-- Sharpness witness for `0 < v` in the exponential power law: at `v = 0`,
`complexGaussian1D 0 0` is `Measure.dirac 0`, so its squared-modulus pushforward assigns mass `1`
to `{0}` whereas `expMeasure r {0} = 0` for every `r : ℝ`. -/
theorem not_map_norm_sq_complexGaussian1D_zero_eq_expMeasure (r : ℝ) :
    (complexGaussian1D 0 0).map (fun z : ℂ ↦ ‖z‖ ^ 2) ≠ expMeasure r := by
  intro h
  have h0 : ((complexGaussian1D 0 0).map (fun z : ℂ ↦ ‖z‖ ^ 2)) {0} = 1 := by
    rw [complexGaussian1D_zero_var, Measure.map_dirac' (by fun_prop)]
    simp
  have hr : expMeasure r {0} = 0 := measure_singleton 0
  rw [h, hr] at h0
  exact zero_ne_one h0

/-- Sharpness witness for `0 < v` in the Rayleigh modulus law: at `v = 0`, the modulus pushforward
of `complexGaussian1D 0 0` assigns mass `1` to `{0}` whereas `rayleighMeasure σ {0} = 0` for every
`σ : ℝ`. -/
theorem not_map_norm_complexGaussian1D_zero_eq_rayleighMeasure (σ : ℝ) :
    (complexGaussian1D 0 0).map (fun z : ℂ ↦ ‖z‖) ≠ rayleighMeasure σ := by
  intro h
  have h0 : ((complexGaussian1D 0 0).map (fun z : ℂ ↦ ‖z‖)) {0} = 1 := by
    rw [complexGaussian1D_zero_var, Measure.map_dirac' (by fun_prop)]
    simp
  have hσ : rayleighMeasure σ {0} = 0 := measure_singleton 0
  rw [h, hσ] at h0
  exact zero_ne_one h0

end Witnesses

end InformationTheory
