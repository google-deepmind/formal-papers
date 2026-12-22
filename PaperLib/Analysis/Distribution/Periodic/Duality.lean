/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.Periodic.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.Torus.FourierCoeff

/-!
# Periodic Distributions, Fourier Duality, and Regularity

This module develops normalized Haar integration and Fourier duality on the Fréchet space
`SmoothTorusFun d T` (`C^∞((ℝ / Tℤ)^d, ℂ)`), together with the dual space of periodic
distributions `TorusDistribution d T := SmoothTorusFun d T →L[ℂ] ℂ`.

## Main declarations

* `SmoothTorusFun.torusHaarMeasure`: normalized product Haar probability measure on
  `d → AddCircle T`.
* `SmoothTorusFun.fourierCoeff`, `SmoothTorusFun.fourierCoeffCLM`, `SmoothTorusFun.constCLM`:
  Fourier coefficients of smooth periodic functions, their continuity in the `C^0` seminorm, and
  the continuous embedding of constants.
* `SmoothTorusFun.fourierCoeff_eq_integral`,
  `SmoothTorusFun.fourierCoeff_eq_intervalIntegral`,
  `SmoothTorusFun.fourierCoeff_zero_eq_intervalIntegral`: Haar integral and 1D period-integral
  formulas for Fourier coefficients over any singleton index type `[Unique d]`.
* `AddMonoidHom.isOpenMap_of_continuous_rightInverse`,
  `ContinuousLinearMap.isOpenMap_of_continuous_rightInverse`,
  `ContinuousLinearMap.isClosed_preimage_submodule`,
  `IsFrechetSpace.submodule_of_isClosed_preimage`,
  `IsFrechetSpace.ker_of_continuousLinearMap`,
  `SmoothTorusFun.fourierCoeffCLM_zero_surjective`,
  `SmoothTorusFun.fourierCoeffCLM_zero_isOpenMap`: general open-mapping criterion for maps with
  continuous right inverses, closed preimage / Fréchet subspace permanence under continuous linear
  maps, and surjectivity and openness of the mean functional.
* `SmoothTorusFun.exists_bound_one_add_norm_pow_mul_norm_fourierCoeff`,
  `SmoothTorusFun.exists_pow_mul_norm_fourierCoeff_le`,
  `SmoothTorusFun.hasSum_fourierCoeff_smul_fourierMode`, `SmoothTorusFun.eq_of_fourierCoeff_eq`,
  `SmoothTorusFun.exists_smoothTorusFun_fourierCoeff_eq_of_rapidDecay`,
  `SmoothTorusFun.seminorm_fourierMode_le`: uniform rapid-decay estimates, Fréchet convergence of
  Fourier series, smooth Fourier synthesis, and polynomial mode-seminorm bounds.
* `TorusDistribution`: periodic distributions `SmoothTorusFun d T →L[ℂ] ℂ`.
* `TorusDistribution.fourierCoeff`, `TorusDistribution.exists_norm_fourierCoeff_le_poly`,
  `TorusDistribution.apply_eq_tsum_fourierCoeff`, `TorusDistribution.ext_fourierCoeff`:
  distributional Fourier coefficients, polynomial growth bounds, Fourier pairing expansion, and
  uniqueness.
* `TorusDistribution.ofSmooth`, `TorusDistribution.ofSmooth_injective`,
  `TorusDistribution.ofFourierCoeffs`: canonical embedding of smooth periodic functions and
  distributional Fourier synthesis from polynomially bounded sequences.
* `TorusDistribution.mem_range_ofSmooth_iff_rapidDecay`,
  `TorusDistribution.mem_range_ofSmooth_iff_rapidDecay_one_add`: characterization of regular
  (smooth) periodic distributions via rapid decay of Fourier coefficients.
* `TorusDistribution.dirac`, `TorusDistribution.dirac_ne_zero`,
  `TorusDistribution.ofSmooth_const_one_ne_zero`,
  `TorusDistribution.dirac_zero_not_mem_range_ofSmooth`: Dirac delta distribution and
  regular-versus-singular separation witnesses.

## References

* Maria V. Bartmeyer, Paulo L. Dattori da Silva, Rafael B. Gonzalez, *Global hypoellipticity for
  perturbations of complex vector fields on the torus*, arXiv:2602.21159 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction NNReal Real Topology

noncomputable section

namespace PaperLib

section OpenMappingAndClosedPreimage

/-- Any additive group homomorphism `L : E →+ F` admitting a continuous right inverse `R : F → E`
with `R 0 = 0` is an open mapping. -/
theorem AddMonoidHom.isOpenMap_of_continuous_rightInverse
    {E F : Type*} [AddCommGroup E] [TopologicalSpace E] [ContinuousAdd E]
    [AddCommGroup F] [TopologicalSpace F] [ContinuousSub F]
    (L : E →+ F) (R : F → E) (hRc : Continuous R) (hR0 : R 0 = 0)
    (hLR : ∀ y : F, L (R y) = y) : IsOpenMap L :=
  IsOpenMap.of_sections fun x ↦
    ⟨fun y' ↦ x + R (y' - L x),
      (continuous_const.add (hRc.comp (continuous_id.sub continuous_const))).continuousAt,
      by simp [hR0],
      fun y' ↦ by simp [hLR]⟩

/-- Any continuous `𝕜`-linear map `L : E →L[𝕜] F` admitting a continuous right inverse `R : F → E`
with `R 0 = 0` is an open mapping. -/
theorem ContinuousLinearMap.isOpenMap_of_continuous_rightInverse
    {𝕜 E F : Type*} [Semiring 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousAdd E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSub F]
    (L : E →L[𝕜] F) (R : F → E) (hRc : Continuous R) (hR0 : R 0 = 0)
    (hLR : ∀ y : F, L (R y) = y) : IsOpenMap L :=
  AddMonoidHom.isOpenMap_of_continuous_rightInverse L.toAddMonoidHom R hRc hR0 hLR

/-- The preimage `S.comap L.toLinearMap` of a closed `𝕜₂`-submodule `S` under a continuous
semilinear map `L : E →SL[σ] F` is closed in `E`. -/
theorem ContinuousLinearMap.isClosed_preimage_submodule
    {𝕜₁ 𝕜₂ E F : Type*} [Semiring 𝕜₁] [Semiring 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂}
    [AddCommMonoid E] [Module 𝕜₁ E] [TopologicalSpace E]
    [AddCommMonoid F] [Module 𝕜₂ F] [TopologicalSpace F]
    (L : E →SL[σ] F) {S : Submodule 𝕜₂ F} (hS : IsClosed (S : Set F)) :
    IsClosed ((S.comap L.toLinearMap : Submodule 𝕜₁ E) : Set E) :=
  hS.preimage L.continuous

/-- The preimage `S.comap L.toLinearMap` of a closed `𝕜`-submodule `S` under a continuous linear
map `L : E →L[𝕜] F` from a Fréchet space `E` is a Fréchet space over `𝕜`. -/
theorem IsFrechetSpace.submodule_of_isClosed_preimage
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
    (L : E →L[𝕜] F) {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F)) :
    IsFrechetSpace 𝕜 (S.comap L.toLinearMap) :=
  _root_.IsFrechetSpace.submodule_of_isClosed
    (ContinuousLinearMap.isClosed_preimage_submodule L hS)

/-- The kernel of a continuous linear map `L : E →L[𝕜] F` from a Fréchet space `E` into a `T1`
space `F` is a Fréchet space over `𝕜`. -/
theorem IsFrechetSpace.ker_of_continuousLinearMap
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
    [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F] [T1Space F]
    (L : E →L[𝕜] F) :
    IsFrechetSpace 𝕜 (LinearMap.ker L.toLinearMap) :=
  _root_.IsFrechetSpace.submodule_of_isClosed L.isClosed_ker

end OpenMappingAndClosedPreimage

namespace SmoothTorusFun

section MeasureDef

/-- The normalized Haar probability measure on `d → AddCircle T`, given by the product of the
normalized Haar probability measures `AddCircle.haarAddCircle` on each factor. -/
def torusHaarMeasure (d : Type*) [Fintype d] (T : ℝ) [Fact (0 < T)] :
    Measure (d → AddCircle T) :=
  Measure.pi fun _ ↦ AddCircle.haarAddCircle

/-- Definitional unfolding of `SmoothTorusFun.torusHaarMeasure`. -/
theorem torusHaarMeasure_def (d : Type*) [Fintype d] (T : ℝ) [Fact (0 < T)] :
    torusHaarMeasure d T = Measure.pi fun _ ↦ AddCircle.haarAddCircle := by
  rfl

/-- `SmoothTorusFun.torusHaarMeasure d T` is a probability measure. -/
instance instIsProbabilityMeasureTorusHaarMeasure {d : Type*} [Fintype d] {T : ℝ} [Fact (0 < T)] :
    IsProbabilityMeasure (torusHaarMeasure d T) := by
  rw [torusHaarMeasure_def]
  infer_instance

end MeasureDef

section HaarAndFourier

variable {d : Type*} [Fintype d] {T : ℝ} [hT : Fact (0 < T)]

/-- Continuity criterion for a `ℂ`-linear functional `SmoothTorusFun d T →ₗ[ℂ] ℂ` bounded by a
single `C^m` seminorm. -/
theorem continuous_linearMap_to_complex_of_seminorm_le (L : SmoothTorusFun d T →ₗ[ℂ] ℂ)
    (m : ℕ) (C : ℝ) (hC : 0 ≤ C) (hL : ∀ f : SmoothTorusFun d T, ‖L f‖ ≤ C * seminorm m f) :
    Continuous L := by
  refine WithSeminorms.continuous_normedSpace_rng (𝕝 := ℂ) (𝕝₂ := ℂ) ℂ
    (SmoothTorusFun.withSeminorms_seminorm (d := d) (T := T)) L
    ⟨{m}, ⟨C, hC⟩, fun f ↦ ?_⟩
  rw [Finset.sup_singleton]
  change ‖L f‖ ≤ C * seminorm m f
  exact hL f

/-- The `n`-th Fourier coefficient of a smooth periodic function `f : SmoothTorusFun d T`, defined
as the normalized Haar integral `∫ z, fourierMode (-n) z * f z ∂torusHaarMeasure d T`. -/
def fourierCoeff (f : SmoothTorusFun d T) (n : d → ℤ) : ℂ :=
  _root_.UnitAddTorus.mFourierCoeff (toTauCetiEquiv (toUnitTorusCLE f) : UnitAddTorus d → ℂ) n

private lemma fourierCoeff_def (f : SmoothTorusFun d T) (n : d → ℤ) :
    f.fourierCoeff n =
      _root_.UnitAddTorus.mFourierCoeff (toTauCetiEquiv (toUnitTorusCLE f) : UnitAddTorus d → ℂ)
        n := by
  rfl

private lemma fourier_equivAddCircle (k : ℤ) (z : AddCircle T) :
    AddCircle.fourier k (AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero z) =
        AddCircle.fourier k z := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    rw [AddCircle.equivAddCircle_apply_mk, AddCircle.fourier_coe_apply,
      AddCircle.fourier_coe_apply]
    congr 1
    have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.out.ne'
    push_cast
    field_simp [hT0]

/-- Rescaling `fourierMode m` to the unit torus yields the unit-torus mode `fourierMode m`. -/
theorem toUnitTorusEquiv_fourierMode (m : d → ℤ) :
    toUnitTorusEquiv (fourierMode m : SmoothTorusFun d T) =
      (fourierMode m : SmoothTorusFun d 1) := by
  ext z
  rw [toUnitTorusEquiv_apply, fourierMode_apply, fourierMode_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hinv := (AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero).apply_symm_apply (z i)
  calc AddCircle.fourier (m i) ((AddCircle.equivAddCircle T 1 hT.out.ne' one_ne_zero).symm (z i))
      = AddCircle.fourier (m i)
          (AddCircle.equivAddCircle T 1 hT.out.ne' one_ne_zero
            ((AddCircle.equivAddCircle T 1 hT.out.ne' one_ne_zero).symm (z i))) :=
        (fourier_equivAddCircle (m i) _).symm
    _ = AddCircle.fourier (m i) (z i) := by rw [hinv]

private lemma toTauCetiEquiv_toUnitTorusCLE_fourierMode (m : d → ℤ) :
    toTauCetiEquiv (toUnitTorusCLE (fourierMode m : SmoothTorusFun d T)) =
      TauCeti.UnitAddTorus.mFourierSmooth m := by
  rw [toUnitTorusCLE_apply, toUnitTorusEquiv_fourierMode, toTauCetiEquiv_fourierMode]

@[simp, grind =]
theorem fourierCoeff_add (f g : SmoothTorusFun d T) (n : d → ℤ) :
    (f + g).fourierCoeff n = f.fourierCoeff n + g.fourierCoeff n := by
  rw [fourierCoeff_def, fourierCoeff_def, fourierCoeff_def, map_add, map_add]
  exact _root_.UnitAddTorus.mFourierCoeff_add
    (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
      (toTauCetiEquiv (toUnitTorusCLE f)).property)
    (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
      (toTauCetiEquiv (toUnitTorusCLE g)).property)
    n

@[simp, grind =]
theorem fourierCoeff_smul (c : ℂ) (f : SmoothTorusFun d T) (n : d → ℤ) :
    (c • f).fourierCoeff n = c * f.fourierCoeff n := by
  rw [fourierCoeff_def, fourierCoeff_def, map_smul, map_smul]
  exact _root_.UnitAddTorus.mFourierCoeff_smul c _ n

@[simp, grind =]
theorem fourierCoeff_neg (f : SmoothTorusFun d T) (n : d → ℤ) :
    (-f).fourierCoeff n = -f.fourierCoeff n := by
  simpa only [neg_one_smul, neg_one_mul] using fourierCoeff_smul (-1 : ℂ) f n

@[simp, grind =]
theorem fourierCoeff_sub (f g : SmoothTorusFun d T) (n : d → ℤ) :
    (f - g).fourierCoeff n = f.fourierCoeff n - g.fourierCoeff n := by
  rw [sub_eq_add_neg, fourierCoeff_add, fourierCoeff_neg, sub_eq_add_neg]

@[simp, grind =]
theorem fourierCoeff_zero (n : d → ℤ) :
    (0 : SmoothTorusFun d T).fourierCoeff n = 0 := by
  simpa only [zero_smul, zero_mul] using fourierCoeff_smul (0 : ℂ) 0 n

@[simp, grind =]
theorem fourierCoeff_fourierMode (m n : d → ℤ) [Decidable (m = n)] :
    (fourierMode m : SmoothTorusFun d T).fourierCoeff n = if m = n then 1 else 0 := by
  classical
  rw [fourierCoeff_def, toTauCetiEquiv_toUnitTorusCLE_fourierMode,
    TauCeti.UnitAddTorus.coe_mFourierSmooth, TauCeti.UnitAddTorus.mFourierCoeff_mFourier,
    Pi.single_apply]
  simp [eq_comm]

@[simp, grind =]
theorem fourierCoeff_const (c : ℂ) (n : d → ℤ) [Decidable (n = 0)] :
    (const c : SmoothTorusFun d T).fourierCoeff n = if n = 0 then c else 0 := by
  classical
  have hconst : (const c : SmoothTorusFun d T) =
      c • (fourierMode (0 : d → ℤ) : SmoothTorusFun d T) := by
    ext z
    simp [fourierMode_apply]
  rw [hconst, fourierCoeff_smul, fourierCoeff_fourierMode]
  simp [eq_comm]

/-- Each Fourier coefficient of `f` is bounded in modulus by `SmoothTorusFun.seminorm 0 f`. -/
theorem norm_fourierCoeff_le_seminorm_zero (f : SmoothTorusFun d T) (n : d → ℤ) :
    ‖f.fourierCoeff n‖ ≤ SmoothTorusFun.seminorm 0 f := by
  rw [fourierCoeff_def]
  refine TauCeti.UnitAddTorus.norm_mFourierCoeff_le (fun z ↦ ?_) n
  rw [toTauCetiEquiv_apply, toUnitTorusCLE_apply, toUnitTorusEquiv_apply]
  exact f.norm_apply_le_seminorm 0 _

/-- The `n`-th Fourier coefficient functional on `SmoothTorusFun d T`, as a continuous
`ℂ`-linear functional. -/
def fourierCoeffCLM (n : d → ℤ) : SmoothTorusFun d T →L[ℂ] ℂ :=
  let L : SmoothTorusFun d T →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f.fourierCoeff n
      map_add' := fun f g ↦ fourierCoeff_add f g n
      map_smul' := fun c f ↦ fourierCoeff_smul c f n }
  { toLinearMap := L
    cont := continuous_linearMap_to_complex_of_seminorm_le L 0 1 zero_le_one fun f ↦ by
      change ‖f.fourierCoeff n‖ ≤ 1 * seminorm 0 f
      rw [one_mul]
      exact norm_fourierCoeff_le_seminorm_zero f n }

@[simp, grind =]
theorem fourierCoeffCLM_apply (n : d → ℤ) (f : SmoothTorusFun d T) :
    fourierCoeffCLM n f = f.fourierCoeff n := by
  rfl

private lemma measurePreserving_toUnitTorus :
    MeasurePreserving
      (Homeomorph.piCongrRight (fun _ : d ↦
        AddCircle.homeomorphAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero)).toMeasurableEquiv
      (torusHaarMeasure d T) (volume : Measure (UnitAddTorus d)) := by
  let h1 : MeasurePreserving
      (AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero)
      (AddCircle.haarAddCircle (T := T)) (AddCircle.haarAddCircle (T := 1)) :=
    (AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero).toAddMonoidHom.measurePreserving
      (AddCircle.continuous_equivAddCircle T 1 hT.out.ne' one_ne_zero)
      (AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero).surjective
      (by simp)
  have hpi := MeasureTheory.measurePreserving_pi
    (fun _ : d ↦ AddCircle.haarAddCircle (T := T))
    (fun _ : d ↦ AddCircle.haarAddCircle (T := 1))
    (fun _ : d ↦ h1)
  rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, ← torusHaarMeasure_def] at hpi
  convert hpi; rfl

/-- Integral representation of the `n`-th Fourier coefficient over `d → AddCircle T` with respect
to the normalized Haar probability measure `torusHaarMeasure d T`. -/
theorem fourierCoeff_eq_integral (f : SmoothTorusFun d T) (n : d → ℤ) :
    f.fourierCoeff n =
      ∫ z : d → AddCircle T, fourierMode (-n) z * f z ∂torusHaarMeasure d T := by
  let e := Homeomorph.piCongrRight
    (fun _ : d ↦ AddCircle.homeomorphAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero)
  have hint :
      ∫ z : d → AddCircle T,
          _root_.UnitAddTorus.mFourier (-n) (e z) * (toUnitTorusCLE f) (e z)
            ∂torusHaarMeasure d T =
        ∫ w : UnitAddTorus d, _root_.UnitAddTorus.mFourier (-n) w * (toUnitTorusCLE f) w :=
    (measurePreserving_toUnitTorus (d := d) (T := T)).integral_comp' fun w : UnitAddTorus d ↦
      _root_.UnitAddTorus.mFourier (-n) w * (toUnitTorusCLE f) w
  rw [fourierCoeff_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp_rw [smul_eq_mul, toTauCetiEquiv_apply, ← hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  have hm : _root_.UnitAddTorus.mFourier (-n) (e z) = fourierMode (-n) z := by
    rw [_root_.UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourierMode_apply]
    exact Finset.prod_congr rfl fun i _ ↦ fourier_equivAddCircle ((-n) i) (z i)
  have hf : (toUnitTorusCLE f) (e z) = f z := by
    rw [toUnitTorusCLE_apply, toUnitTorusEquiv_apply]
    exact congrArg (f : (d → AddCircle T) → ℂ) (funext fun i ↦
      (AddCircle.equivAddCircle T (1 : ℝ) hT.out.ne' one_ne_zero).left_inv (z i))
  dsimp only
  rw [hm, hf]

/-- For any singleton index type `[Unique d]`, the `n`-th Fourier coefficient equals the
normalized period integral over `[0, T]`. -/
theorem fourierCoeff_eq_intervalIntegral [Unique d] (f : SmoothTorusFun d T) (n : d → ℤ) :
    f.fourierCoeff n =
      (T⁻¹ : ℂ) * ∫ x in (0 : ℝ)..T,
        AddCircle.fourier (-n default) (x : AddCircle T) * f.lift (fun _ ↦ x) := by
  rw [fourierCoeff_eq_integral]
  have hpi : @Measure.pi d (fun _ ↦ AddCircle T) _ _ (fun _ ↦ AddCircle.haarAddCircle) =
      @Measure.pi d (fun _ ↦ AddCircle T) Unique.fintype _ (fun _ ↦ AddCircle.haarAddCircle) := by
    congr!
  have huniq := MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle (T := T)) d
  have hint := huniq.integral_comp' (fun t : AddCircle T ↦ AddCircle.fourier (-n default) t * f
      (fun _ ↦ t))
  rw [← hpi, ← torusHaarMeasure_def] at hint
  refine (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)).trans (hint.trans ?_)
  · have hz : (fun _ : d ↦ z default) = z := funext fun i ↦ congrArg z (Unique.eq_default i).symm
    have hmode : fourierMode (-n) z = AddCircle.fourier (-n default) (z default) := by
      rw [fourierMode_apply, Fintype.prod_unique]
      rfl
    change fourierMode (-n) z * f z =
        AddCircle.fourier (-n default) (z default) * f (fun _ ↦ z default)
    rw [hmode, hz]
  · rw [AddCircle.integral_haarAddCircle, Complex.real_smul, Complex.ofReal_inv]
    congr 1
    rw [← AddCircle.intervalIntegral_preimage T 0
      (fun t : AddCircle T ↦ AddCircle.fourier (-n default) t * f (fun _ ↦ t))]
    simp [lift_apply]

/-- For any singleton index type `[Unique d]`, the zero-frequency Fourier coefficient equals the
normalized period integral over `[0, T]`. -/
theorem fourierCoeff_zero_eq_intervalIntegral [Unique d] (f : SmoothTorusFun d T) :
    f.fourierCoeff 0 = (T⁻¹ : ℂ) * ∫ x in (0 : ℝ)..T, f.lift (fun _ ↦ x) := by
  simpa using fourierCoeff_eq_intervalIntegral f 0

end HaarAndFourier

section OpenMappingAndConstants

variable {d : Type*} [Fintype d] {T : ℝ} [Fact (0 < T)]

/-- The continuous `ℂ`-linear embedding of constants `ℂ →L[ℂ] SmoothTorusFun d T`. -/
def constCLM : ℂ →L[ℂ] SmoothTorusFun d T where
  toFun := const
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl
  cont := by
    refine continuous_of_seminorm_bound (norm_withSeminorms ℂ ℂ)
      { toFun := const
        map_add' := fun _ _ ↦ ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ ext fun _ ↦ rfl } fun k ↦ ?_
    refine ⟨{()}, 1, zero_le_one, fun c x ↦ ?_⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Finset.sup_singleton, one_mul, coe_normSeminorm]
    rcases k with _ | k
    · simp [lift_const, norm_iteratedFDeriv_zero]
    · simp [lift_const, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

@[simp, grind =]
theorem constCLM_apply (c : ℂ) : (constCLM (d := d) (T := T)) c = const c := by
  rfl

/-- The mean functional `fourierCoeffCLM 0 : SmoothTorusFun d T →L[ℂ] ℂ` is surjective. -/
theorem fourierCoeffCLM_zero_surjective :
    Function.Surjective (fourierCoeffCLM (d := d) (T := T) 0) := fun c ↦
  ⟨const c, by simp⟩

/-- The mean functional `fourierCoeffCLM 0 : SmoothTorusFun d T →L[ℂ] ℂ` is an open mapping. -/
theorem fourierCoeffCLM_zero_isOpenMap :
    IsOpenMap (fourierCoeffCLM (d := d) (T := T) 0) :=
  PaperLib.ContinuousLinearMap.isOpenMap_of_continuous_rightInverse
    (fourierCoeffCLM (d := d) (T := T) 0)
    (constCLM (d := d) (T := T))
    constCLM.continuous (map_zero constCLM) fun c ↦ by simp

end OpenMappingAndConstants

section RapidDecayAndConvergence

variable {d : Type*} [Fintype d] {T : ℝ} [hT : Fact (0 < T)]

/-- Uniform rapid-decay bound on Fourier coefficients of smooth periodic functions in terms of the
`C^k` seminorm. -/
theorem exists_bound_one_add_norm_pow_mul_norm_fourierCoeff (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : SmoothTorusFun d T) (n : d → ℤ),
      (1 + ‖n‖) ^ k * ‖f.fourierCoeff n‖ ≤ C * SmoothTorusFun.seminorm k f := by
  refine ⟨2 ^ (k + 1) * (max 1 T) ^ k, by positivity, fun f n ↦ ?_⟩
  let g : UnitAddTorus d → ℂ := (toTauCetiEquiv (toUnitTorusCLE f) : UnitAddTorus d → ℂ)
  have hg_cd : ContDiff ℝ k fun x : d → ℝ ↦ g fun i ↦ (x i : UnitAddCircle) := by
    have hmem : g ∈ TauCeti.UnitAddTorus.smoothFunctions d :=
      (toTauCetiEquiv (toUnitTorusCLE f)).property
    exact (TauCeti.UnitAddTorus.mem_smoothFunctions.1 hmem).of_le (mod_cast le_top)
  have hT_le : ∀ {j : ℕ}, j ≤ k → T ^ j ≤ (max 1 T) ^ k := fun {j} hj ↦
    (pow_le_pow_left₀ hT.out.le (le_max_right 1 T) j).trans
      (pow_le_pow_right₀ (le_max_left 1 T) hj)
  have hbound :
      TauCeti.UnitAddTorus.DerivBound k ((max 1 T) ^ k * SmoothTorusFun.seminorm k f) g :=
    TauCeti.UnitAddTorus.derivBound_iff.2 fun j hj x ↦ by
      have hlift : (fun y : d → ℝ ↦ g fun i ↦ (y i : UnitAddCircle)) =
          (toUnitTorusEquiv f).lift := by
        funext y
        simp only [g, toTauCetiEquiv_apply, toUnitTorusCLE_apply, lift_apply]
      rw [hlift]
      calc ‖iteratedFDeriv ℝ j (toUnitTorusEquiv f).lift x‖
          ≤ derivSeminorm j (toUnitTorusEquiv f) :=
            norm_iteratedFDeriv_lift_le_derivSeminorm j (toUnitTorusEquiv f) x
        _ = T ^ j * derivSeminorm j f := derivSeminorm_toUnitTorusEquiv j f
        _ ≤ (max 1 T) ^ k * SmoothTorusFun.seminorm k f :=
            mul_le_mul (hT_le hj) (derivSeminorm_le_seminorm hj f)
              (apply_nonneg _ _) (by positivity)
  calc (1 + ‖n‖) ^ k * ‖f.fourierCoeff n‖
      = (1 + ‖n‖) ^ k * ‖_root_.UnitAddTorus.mFourierCoeff g n‖ := rfl
    _ ≤ 2 ^ (k + 1) * ((max 1 T) ^ k * SmoothTorusFun.seminorm k f) :=
        TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le hg_cd hbound n
    _ = 2 ^ (k + 1) * (max 1 T) ^ k * SmoothTorusFun.seminorm k f := by ring

/-- The Fourier coefficients of any smooth torus function decay faster than every polynomial power
of `‖n‖`. -/
theorem exists_pow_mul_norm_fourierCoeff_le (f : SmoothTorusFun d T) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : d → ℤ, ‖n‖ ^ k * ‖f.fourierCoeff n‖ ≤ C := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    exists_bound_one_add_norm_pow_mul_norm_fourierCoeff (d := d) (T := T) k
  refine ⟨C₀ * SmoothTorusFun.seminorm k f, mul_nonneg hC₀ (apply_nonneg _ _), fun n ↦ ?_⟩
  calc ‖n‖ ^ k * ‖f.fourierCoeff n‖
      ≤ (1 + ‖n‖) ^ k * ‖f.fourierCoeff n‖ := by
        gcongr
        linarith [norm_nonneg n]
    _ ≤ C₀ * SmoothTorusFun.seminorm k f := hbound f n

private lemma derivSeminorm_eq_inv_pow_mul (j : ℕ) (f : SmoothTorusFun d T) :
    derivSeminorm j f = (T⁻¹) ^ j * derivSeminorm j (toUnitTorusEquiv f) := by
  calc derivSeminorm j f = (T⁻¹ * T) ^ j * derivSeminorm j f := by
        rw [inv_mul_cancel₀ hT.out.ne', one_pow, one_mul]
    _ = (T⁻¹) ^ j * (T ^ j * derivSeminorm j f) := by ring
    _ = (T⁻¹) ^ j * derivSeminorm j (toUnitTorusEquiv f) := by
        rw [derivSeminorm_toUnitTorusEquiv]

/-- The Fourier series `∑ n, f.fourierCoeff n • fourierMode n` converges unconditionally to `f` in
the Fréchet topology of `SmoothTorusFun d T`. -/
theorem hasSum_fourierCoeff_smul_fourierMode (f : SmoothTorusFun d T) :
    HasSum (fun n : d → ℤ ↦ f.fourierCoeff n • (fourierMode n : SmoothTorusFun d T)) f := by
  rw [HasSum, (withSeminorms_derivSeminorm (d := d) (T := T)).tendsto_nhds _ f]
  intro k ε hε
  let g : UnitAddTorus d → ℂ := (toTauCetiEquiv (toUnitTorusCLE f) : UnitAddTorus d → ℂ)
  have hg_mem : g ∈ TauCeti.UnitAddTorus.smoothFunctions d :=
    (toTauCetiEquiv (toUnitTorusCLE f)).property
  have hTpos : 0 < (T⁻¹) ^ k := pow_pos (inv_pos.2 hT.out) k
  have hδ : 0 < ε / (2 * (T⁻¹) ^ k) := by positivity
  filter_upwards [TauCeti.UnitAddTorus.eventually_derivBound_sub_sum hg_mem k hδ] with s hs
  let rem : SmoothTorusFun d T :=
    (∑ n ∈ s, f.fourierCoeff n • (fourierMode n : SmoothTorusFun d T)) - f
  have hsum_apply : ∀ (s' : Finset (d → ℤ)) (z : d → AddCircle 1),
      (∑ n ∈ s', f.fourierCoeff n • (fourierMode n : SmoothTorusFun d 1)) z =
        ∑ n ∈ s', f.fourierCoeff n * (fourierMode n : SmoothTorusFun d 1) z := fun s' z ↦ by
    induction s' using Finset.induction with
    | empty => simp
    | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul, ih]
  have hunit : (toUnitTorusEquiv (-rem)).lift =
      fun x : d → ℝ ↦
        (g - ∑ n ∈ s, _root_.UnitAddTorus.mFourierCoeff g n •
          ⇑(_root_.UnitAddTorus.mFourier n)) (fun i ↦ (x i : UnitAddCircle)) := by
    funext x
    have hrem : -rem = f - ∑ n ∈ s, f.fourierCoeff n • (fourierMode n : SmoothTorusFun d T) :=
      neg_sub _ _
    rw [lift_apply, hrem, map_sub, map_sum]
    simp only [sub_apply, map_smul, toUnitTorusEquiv_fourierMode, hsum_apply, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [g, toTauCetiEquiv_apply, toUnitTorusCLE_apply, fourierCoeff_def, fourierMode_apply]
    rfl
  have hderiv_unit : derivSeminorm k (toUnitTorusEquiv (-rem)) ≤ ε / (2 * (T⁻¹) ^ k) := by
    refine derivSeminorm_le_bound k (toUnitTorusEquiv (-rem)) fun x ↦ ?_
    rw [hunit]
    exact (TauCeti.UnitAddTorus.derivBound_iff.1 hs) k le_rfl x
  calc derivSeminorm k rem = derivSeminorm k (-rem) := (map_neg_eq_map _ _).symm
    _ = (T⁻¹) ^ k * derivSeminorm k (toUnitTorusEquiv (-rem)) :=
        derivSeminorm_eq_inv_pow_mul k (-rem)
    _ ≤ (T⁻¹) ^ k * (ε / (2 * (T⁻¹) ^ k)) := mul_le_mul_of_nonneg_left hderiv_unit hTpos.le
    _ = ((T⁻¹) ^ k / (T⁻¹) ^ k) * (ε / 2) := by ring
    _ = ε / 2 := by rw [div_self hTpos.ne', one_mul]
    _ < ε := half_lt_self hε

/-- Two smooth torus functions with identical Fourier coefficients are equal. -/
theorem eq_of_fourierCoeff_eq {f g : SmoothTorusFun d T}
    (h : ∀ n : d → ℤ, f.fourierCoeff n = g.fourierCoeff n) : f = g :=
  (hasSum_fourierCoeff_smul_fourierMode f).unique <| by
    simpa only [h] using hasSum_fourierCoeff_smul_fourierMode g

/-- Any rapidly decaying coefficient sequence `c : (d → ℤ) → ℂ` defines a unique smooth torus
function `f : SmoothTorusFun d T` whose Fourier coefficients equal `c` and whose Fourier series
converges unconditionally to `f` in the Fréchet topology. -/
theorem exists_smoothTorusFun_fourierCoeff_eq_of_rapidDecay {c : (d → ℤ) → ℂ}
    (hc : ∀ k : ℕ, ∃ C : ℝ, ∀ n : d → ℤ, ‖n‖ ^ k * ‖c n‖ ≤ C) :
    ∃! f : SmoothTorusFun d T,
      (∀ n : d → ℤ, f.fourierCoeff n = c n) ∧
        HasSum (fun n : d → ℤ ↦ c n • (fourierMode n : SmoothTorusFun d T)) f := by
  let gFun : UnitAddTorus d → ℂ := fun z ↦ ∑' n : d → ℤ, c n • _root_.UnitAddTorus.mFourier n z
  have hgMem : gFun ∈ TauCeti.UnitAddTorus.smoothFunctions d :=
    TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions_of_bounded hc
  let f : SmoothTorusFun d T :=
    (toUnitTorusCLE (d := d) (T := T)).symm (toTauCetiEquiv.symm ⟨gFun, hgMem⟩)
  have hcsum : Summable fun n : d → ℤ ↦ ‖c n‖ := by
    obtain ⟨C₀, hC₀⟩ := hc 0
    obtain ⟨C₁, hC₁⟩ := hc (Fintype.card d + 1)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((TauCeti.summable_pi_int_one_add_norm_pow_inv (Nat.lt_succ_self _)).mul_left
        (2 ^ (Fintype.card d + 1) * (C₀ + C₁)))
    have h0 : ‖c n‖ ≤ C₀ := by simpa only [pow_zero, one_mul] using hC₀ n
    have hpow : (1 + ‖n‖) ^ (Fintype.card d + 1) ≤
        2 ^ (Fintype.card d + 1) * (1 + ‖n‖ ^ (Fintype.card d + 1)) :=
      (add_pow_le zero_le_one (norm_nonneg n) (Fintype.card d + 1)).trans <| by
        rw [one_pow]; gcongr; exacts [one_le_two, Nat.le_succ _]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖c n‖ * (1 + ‖n‖) ^ (Fintype.card d + 1)
        ≤ ‖c n‖ * (2 ^ (Fintype.card d + 1) * (1 + ‖n‖ ^ (Fintype.card d + 1))) := by gcongr
      _ = 2 ^ (Fintype.card d + 1) * (‖c n‖ + ‖n‖ ^ (Fintype.card d + 1) * ‖c n‖) := by ring
      _ ≤ 2 ^ (Fintype.card d + 1) * (C₀ + C₁) := by gcongr; exact hC₁ n
  have hcoeff : ∀ n : d → ℤ, f.fourierCoeff n = c n := fun n ↦ by
    rw [fourierCoeff_def]
    have htc : toTauCetiEquiv (toUnitTorusCLE f) = ⟨gFun, hgMem⟩ := by simp [f]
    rw [htc]
    exact TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hcsum n
  refine ⟨f, ⟨hcoeff, ?_⟩, fun f' ⟨hf', _⟩ ↦ eq_of_fourierCoeff_eq fun n ↦ ?_⟩
  · simpa only [hcoeff] using hasSum_fourierCoeff_smul_fourierMode f
  · exact (hf' n).trans (hcoeff n).symm

/-- Polynomial growth bound on the `C^k` seminorm of a Fourier exponential mode `fourierMode n`. -/
theorem seminorm_fourierMode_le (k : ℕ) (n : d → ℤ) :
    seminorm k (fourierMode n : SmoothTorusFun d T) ≤
      (max 1 T⁻¹ * (1 + 2 * π * Fintype.card d)) ^ k * (1 + ‖n‖) ^ k := by
  have hT0 : 0 < T := hT.out
  rw [seminorm_def]
  refine Seminorm.finset_sup_apply_le (by positivity) fun j hj ↦ ?_
  have hjk : j ≤ k := Finset.mem_Iic.1 hj
  have hfm : (fourierMode n : SmoothTorusFun d 1).lift =
      fun x : d → ℝ ↦ (_root_.UnitAddTorus.mFourier n) (fun i ↦ (x i : UnitAddCircle)) := by
    funext x
    simp only [lift_apply, fourierMode_apply]
    rfl
  have hunit : derivSeminorm j (fourierMode n : SmoothTorusFun d 1) ≤
      (1 + 2 * π * Fintype.card d * ‖n‖) ^ k :=
    derivSeminorm_le_bound j _ fun x ↦ by
      rw [hfm]
      exact (TauCeti.UnitAddTorus.derivBound_iff.1
        (TauCeti.UnitAddTorus.derivBound_mFourier n k)) j hjk x
  have hTpow : (T⁻¹) ^ j ≤ (max 1 T⁻¹) ^ k :=
    (pow_le_pow_left₀ (by positivity) (le_max_right 1 T⁻¹) j).trans
      (pow_le_pow_right₀ (le_max_left 1 T⁻¹) hjk)
  have hlin : 1 + 2 * π * Fintype.card d * ‖n‖ ≤ (1 + 2 * π * Fintype.card d) * (1 + ‖n‖) := by
    have hnonneg : 0 ≤ 2 * π * Fintype.card d := by positivity
    nlinarith [norm_nonneg n]
  calc derivSeminorm j (fourierMode n : SmoothTorusFun d T)
      = (T⁻¹) ^ j * derivSeminorm j (toUnitTorusEquiv (fourierMode n : SmoothTorusFun d T)) :=
        derivSeminorm_eq_inv_pow_mul j (fourierMode n)
    _ = (T⁻¹) ^ j * derivSeminorm j (fourierMode n : SmoothTorusFun d 1) := by
        rw [toUnitTorusEquiv_fourierMode]
    _ ≤ (max 1 T⁻¹) ^ k * (1 + 2 * π * Fintype.card d * ‖n‖) ^ k :=
        mul_le_mul hTpow hunit (apply_nonneg _ _) (by positivity)
    _ ≤ (max 1 T⁻¹) ^ k * ((1 + 2 * π * Fintype.card d) * (1 + ‖n‖)) ^ k := by gcongr
    _ = (max 1 T⁻¹ * (1 + 2 * π * Fintype.card d) * (1 + ‖n‖)) ^ k := by
        rw [← mul_pow]; congr 1; ring
    _ = (max 1 T⁻¹ * (1 + 2 * π * Fintype.card d)) ^ k * (1 + ‖n‖) ^ k := mul_pow _ _ k

end RapidDecayAndConvergence

end SmoothTorusFun

/-- The space of periodic distributions on the `d`-dimensional torus of period `T > 0`, defined as
the continuous `ℂ`-linear dual of `SmoothTorusFun d T`. -/
abbrev TorusDistribution (d : Type*) [Fintype d] (T : ℝ) [Fact (0 < T)] : Type _ :=
  SmoothTorusFun d T →L[ℂ] ℂ

namespace TorusDistribution

section Basic

variable {d : Type*} [Fintype d] {T : ℝ} [hT : Fact (0 < T)]

/-- The `n`-th Fourier coefficient of a periodic distribution `u`, defined as the pairing
`u (fourierMode (-n))`. -/
def fourierCoeff (u : TorusDistribution d T) (n : d → ℤ) : ℂ :=
  u (SmoothTorusFun.fourierMode (-n))

/-- Definitional unfolding of `TorusDistribution.fourierCoeff`. -/
theorem fourierCoeff_def (u : TorusDistribution d T) (n : d → ℤ) :
    u.fourierCoeff n = u (SmoothTorusFun.fourierMode (-n)) := by
  rfl

@[simp, grind =]
theorem fourierCoeff_zero (n : d → ℤ) :
    (0 : TorusDistribution d T).fourierCoeff n = 0 := by
  rfl

@[simp, grind =]
theorem fourierCoeff_add (u v : TorusDistribution d T) (n : d → ℤ) :
    (u + v).fourierCoeff n = u.fourierCoeff n + v.fourierCoeff n := by
  rfl

@[simp, grind =]
theorem fourierCoeff_neg (u : TorusDistribution d T) (n : d → ℤ) :
    (-u).fourierCoeff n = -u.fourierCoeff n := by
  rfl

@[simp, grind =]
theorem fourierCoeff_smul (c : ℂ) (u : TorusDistribution d T) (n : d → ℤ) :
    (c • u).fourierCoeff n = c * u.fourierCoeff n := by
  rfl

@[simp, grind =]
theorem fourierCoeff_sub (u v : TorusDistribution d T) (n : d → ℤ) :
    (u - v).fourierCoeff n = u.fourierCoeff n - v.fourierCoeff n := by
  rfl

/-- Every periodic distribution has polynomially bounded Fourier coefficients. -/
theorem exists_norm_fourierCoeff_le_poly (u : TorusDistribution d T) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n : d → ℤ, ‖u.fourierCoeff n‖ ≤ C * (1 + ‖n‖) ^ k := by
  let q : Seminorm ℂ (SmoothTorusFun d T) := (normSeminorm ℂ ℂ).comp u.toLinearMap
  obtain ⟨s, C₀, _, hC₀⟩ := Seminorm.bound_of_continuous SmoothTorusFun.withSeminorms_seminorm
    q (continuous_norm.comp u.continuous)
  let k : ℕ := s.sup id
  have hu_le : ∀ f : SmoothTorusFun d T, ‖u f‖ ≤ (C₀ : ℝ) * SmoothTorusFun.seminorm k f :=
    fun f ↦ (hC₀ f).trans <| mul_le_mul_of_nonneg_left
      (Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun m hm ↦
        SmoothTorusFun.seminorm_mono (Finset.le_sup (f := id) hm) f) C₀.coe_nonneg
  let A : ℝ := max 1 T⁻¹ * (1 + 2 * π * Fintype.card d)
  refine ⟨k, (C₀ : ℝ) * A ^ k, by positivity, fun n ↦ ?_⟩
  have hmode : SmoothTorusFun.seminorm k
      (SmoothTorusFun.fourierMode (-n) : SmoothTorusFun d T) ≤ A ^ k * (1 + ‖n‖) ^ k := by
    simpa only [norm_neg] using SmoothTorusFun.seminorm_fourierMode_le (T := T) k (-n)
  calc ‖u.fourierCoeff n‖
      = ‖u (SmoothTorusFun.fourierMode (-n))‖  := by rfl
    _ ≤ (C₀ : ℝ) * SmoothTorusFun.seminorm k (SmoothTorusFun.fourierMode (-n)) := hu_le _
    _ ≤ (C₀ : ℝ) * (A ^ k * (1 + ‖n‖) ^ k) := mul_le_mul_of_nonneg_left hmode C₀.coe_nonneg
    _ = (C₀ : ℝ) * A ^ k * (1 + ‖n‖) ^ k := by ring

/-- Pairing a periodic distribution `u` with a smooth test function `f` expands as the
unconditionally summable Fourier series `∑ n, u.fourierCoeff (-n) * f.fourierCoeff n`. -/
theorem hasSum_fourierCoeff_mul (u : TorusDistribution d T) (f : SmoothTorusFun d T) :
    HasSum (fun n : d → ℤ ↦ u.fourierCoeff (-n) * f.fourierCoeff n) (u f) := by
  have hsum := u.hasSum (SmoothTorusFun.hasSum_fourierCoeff_smul_fourierMode f)
  refine hsum.congr_fun fun n ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, fourierCoeff_def, neg_neg]

/-- Evaluation formula `u f = ∑' n, u.fourierCoeff (-n) * f.fourierCoeff n`. -/
theorem apply_eq_tsum_fourierCoeff (u : TorusDistribution d T) (f : SmoothTorusFun d T) :
    u f = ∑' n : d → ℤ, u.fourierCoeff (-n) * f.fourierCoeff n :=
  (hasSum_fourierCoeff_mul u f).tsum_eq.symm

/-- Two periodic distributions with identical Fourier coefficients are equal. -/
theorem ext_fourierCoeff {u v : TorusDistribution d T}
    (h : ∀ n : d → ℤ, u.fourierCoeff n = v.fourierCoeff n) : u = v := by
  ext f
  rw [u.apply_eq_tsum_fourierCoeff f, v.apply_eq_tsum_fourierCoeff f]
  congr 1 with n
  rw [h (-n)]

end Basic

section RegularAndSynthesis

variable {d : Type*} [Fintype d] {T : ℝ} [Fact (0 < T)]

private lemma integrable_mul (f g : SmoothTorusFun d T) :
    Integrable (fun z : d → AddCircle T ↦ f z * g z) (SmoothTorusFun.torusHaarMeasure d T) :=
  (f.continuous.mul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The canonical `ℂ`-linear embedding of smooth periodic functions `SmoothTorusFun d T` into
periodic distributions `TorusDistribution d T`, given by Haar integration. -/
def ofSmooth : SmoothTorusFun d T →ₗ[ℂ] TorusDistribution d T where
  toFun f :=
    let L : SmoothTorusFun d T →ₗ[ℂ] ℂ :=
      { toFun := fun φ ↦ ∫ z : d → AddCircle T, f z * φ z ∂SmoothTorusFun.torusHaarMeasure d T
        map_add' := fun φ ψ ↦ by
          simp only [add_apply, mul_add]
          exact integral_add (integrable_mul f φ) (integrable_mul f ψ)
        map_smul' := fun c φ ↦ by
          simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
          have hmul : (fun z : d → AddCircle T ↦ f z * (c * φ z)) =
              fun z ↦ c * (f z * φ z) := funext fun z ↦ by ring
          rw [hmul, integral_const_mul] }
    { toLinearMap := L
      cont := SmoothTorusFun.continuous_linearMap_to_complex_of_seminorm_le L 0
        (SmoothTorusFun.seminorm 0 f) (apply_nonneg _ _) fun φ ↦ by
          change ‖∫ z : d → AddCircle T, f z * φ z ∂SmoothTorusFun.torusHaarMeasure d T‖ ≤
            SmoothTorusFun.seminorm 0 f * SmoothTorusFun.seminorm 0 φ
          refine (norm_integral_le_of_norm_le_const
            (C := SmoothTorusFun.seminorm 0 f * SmoothTorusFun.seminorm 0 φ)
            (Filter.Eventually.of_forall fun z ↦ ?_)).trans_eq
            (by simp [MeasureTheory.probReal_univ])
          rw [norm_mul]
          exact mul_le_mul (f.norm_apply_le_seminorm 0 z) (φ.norm_apply_le_seminorm 0 z)
            (norm_nonneg _) (apply_nonneg _ _) }
  map_add' f g := by
    ext φ
    change (∫ z, (f + g) z * φ z ∂SmoothTorusFun.torusHaarMeasure d T) =
      (∫ z, f z * φ z ∂SmoothTorusFun.torusHaarMeasure d T) +
        ∫ z, g z * φ z ∂SmoothTorusFun.torusHaarMeasure d T
    simp only [add_apply, add_mul]
    exact integral_add (integrable_mul f φ) (integrable_mul g φ)
  map_smul' c f := by
    ext φ
    change (∫ z, (c • f) z * φ z ∂SmoothTorusFun.torusHaarMeasure d T) =
      c • ∫ z, f z * φ z ∂SmoothTorusFun.torusHaarMeasure d T
    simp only [smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul c _

@[simp, grind =]
theorem ofSmooth_apply (f φ : SmoothTorusFun d T) :
    ofSmooth f φ = ∫ z : d → AddCircle T, f z * φ z ∂SmoothTorusFun.torusHaarMeasure d T := by
  rfl

@[simp, grind =]
theorem fourierCoeff_ofSmooth (f : SmoothTorusFun d T) (n : d → ℤ) :
    (ofSmooth f).fourierCoeff n = f.fourierCoeff n := by
  rw [fourierCoeff_def, ofSmooth_apply, SmoothTorusFun.fourierCoeff_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  exact mul_comm _ _

/-- The regular embedding `TorusDistribution.ofSmooth` is injective. -/
theorem ofSmooth_injective : Function.Injective (ofSmooth (d := d) (T := T)) := fun f g h ↦
  SmoothTorusFun.eq_of_fourierCoeff_eq fun n ↦ by
    rw [← fourierCoeff_ofSmooth f n, ← fourierCoeff_ofSmooth g n, h]

private lemma summable_and_bound_ofFourierCoeffs (c : (d → ℤ) → ℂ)
    (hc : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n : d → ℤ, ‖c n‖ ≤ C * (1 + ‖n‖) ^ k) :
    ∃ (m : ℕ) (M : ℝ), 0 ≤ M ∧
      (∀ φ : SmoothTorusFun d T, Summable fun n : d → ℤ ↦ c n * φ.fourierCoeff (-n)) ∧
      (∀ φ : SmoothTorusFun d T,
        ‖∑' n : d → ℤ, c n * φ.fourierCoeff (-n)‖ ≤ M * SmoothTorusFun.seminorm m φ) := by
  obtain ⟨k, C, hC, hbound⟩ := hc
  let m : ℕ := k + Fintype.card d + 1
  obtain ⟨C₁, hC₁, hdecay⟩ :=
    SmoothTorusFun.exists_bound_one_add_norm_pow_mul_norm_fourierCoeff (d := d) (T := T) m
  have hs : Summable fun n : d → ℤ ↦ ((1 + ‖n‖) ^ (Fintype.card d + 1))⁻¹ :=
    TauCeti.summable_pi_int_one_add_norm_pow_inv (Nat.lt_succ_self _)
  have hterm : ∀ (φ : SmoothTorusFun d T) (n : d → ℤ), ‖c n * φ.fourierCoeff (-n)‖ ≤
      (C * C₁ * SmoothTorusFun.seminorm m φ) * ((1 + ‖n‖) ^ (Fintype.card d + 1))⁻¹ :=
    fun φ n ↦ by
      have hdn : (1 + ‖n‖) ^ m * ‖φ.fourierCoeff (-n)‖ ≤ C₁ * SmoothTorusFun.seminorm m φ := by
        simpa only [norm_neg] using hdecay φ (-n)
      have hpos : 0 < (1 + ‖n‖) ^ (Fintype.card d + 1) := by positivity
      have hpow : (1 + ‖n‖) ^ m = (1 + ‖n‖) ^ k * (1 + ‖n‖) ^ (Fintype.card d + 1) := by
        simp only [m]; ring
      calc ‖c n * φ.fourierCoeff (-n)‖
          = ‖c n‖ * ‖φ.fourierCoeff (-n)‖ := norm_mul _ _
        _ ≤ C * (1 + ‖n‖) ^ k * ‖φ.fourierCoeff (-n)‖ :=
            mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _)
        _ = C * ((1 + ‖n‖) ^ m * ‖φ.fourierCoeff (-n)‖) *
              ((1 + ‖n‖) ^ (Fintype.card d + 1))⁻¹ := by rw [hpow]; field_simp [hpos.ne']
        _ ≤ (C * C₁ * SmoothTorusFun.seminorm m φ) *
              ((1 + ‖n‖) ^ (Fintype.card d + 1))⁻¹ := by
            rw [mul_assoc C C₁]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdn hC) (by positivity)
  have hsumm : ∀ φ : SmoothTorusFun d T, Summable fun n : d → ℤ ↦ c n * φ.fourierCoeff (-n) :=
    fun φ ↦ Summable.of_norm_bounded (hs.mul_left _) (hterm φ)
  refine ⟨m, C * C₁ * ∑' n : d → ℤ, ((1 + ‖n‖) ^ (Fintype.card d + 1))⁻¹,
    mul_nonneg (mul_nonneg hC hC₁) (tsum_nonneg fun _ ↦ by positivity), hsumm, fun φ ↦ ?_⟩
  calc ‖∑' n : d → ℤ, c n * φ.fourierCoeff (-n)‖
      ≤ ∑' n : d → ℤ, ‖c n * φ.fourierCoeff (-n)‖ := norm_tsum_le_tsum_norm (hsumm φ).norm
    _ ≤ ∑' n : d → ℤ, (C * C₁ * SmoothTorusFun.seminorm m φ) *
          ((1 + ‖n‖) ^ (Fintype.card d + 1))⁻¹ :=
        (hsumm φ).norm.tsum_le_tsum (hterm φ) (hs.mul_left _)
    _ = (C * C₁ * ∑' n : d → ℤ, ((1 + ‖n‖) ^ (Fintype.card d + 1))⁻¹) *
          SmoothTorusFun.seminorm m φ := by rw [tsum_mul_left]; ring

/-- Synthesize a periodic distribution `TorusDistribution d T` from any polynomially bounded
sequence of Fourier coefficients `c : (d → ℤ) → ℂ`. -/
def ofFourierCoeffs (c : (d → ℤ) → ℂ)
    (hc : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n : d → ℤ, ‖c n‖ ≤ C * (1 + ‖n‖) ^ k) :
    TorusDistribution d T :=
  let L : SmoothTorusFun d T →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ ∑' n : d → ℤ, c n * φ.fourierCoeff (-n)
      map_add' := fun φ ψ ↦ by
        obtain ⟨_, _, _, hsumm, _⟩ := summable_and_bound_ofFourierCoeffs (d := d) (T := T) c hc
        simp only [SmoothTorusFun.fourierCoeff_add, mul_add]
        exact (hsumm φ).tsum_add (hsumm ψ)
      map_smul' := fun a φ ↦ by
        simp only [SmoothTorusFun.fourierCoeff_smul, smul_eq_mul, mul_left_comm (c _)]
        exact tsum_mul_left }
  { toLinearMap := L
    cont := by
      obtain ⟨m, M, hM, _, hbound⟩ := summable_and_bound_ofFourierCoeffs (d := d) (T := T) c hc
      exact SmoothTorusFun.continuous_linearMap_to_complex_of_seminorm_le L m M hM hbound }

@[simp, grind =]
theorem ofFourierCoeffs_apply (c : (d → ℤ) → ℂ)
    (hc : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n : d → ℤ, ‖c n‖ ≤ C * (1 + ‖n‖) ^ k)
    (φ : SmoothTorusFun d T) :
    ofFourierCoeffs (d := d) (T := T) c hc φ = ∑' n : d → ℤ, c n * φ.fourierCoeff (-n) := by
  rfl

@[simp, grind =]
theorem fourierCoeff_ofFourierCoeffs (c : (d → ℤ) → ℂ)
    (hc : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n : d → ℤ, ‖c n‖ ≤ C * (1 + ‖n‖) ^ k)
    (n : d → ℤ) :
    (ofFourierCoeffs (d := d) (T := T) c hc).fourierCoeff n = c n := by
  classical
  rw [fourierCoeff_def, ofFourierCoeffs_apply]
  have hterm : ∀ m : d → ℤ,
      c m * (SmoothTorusFun.fourierMode (-n) : SmoothTorusFun d T).fourierCoeff (-m) =
        if m = n then c n else 0 := fun m ↦ by
    rw [SmoothTorusFun.fourierCoeff_fourierMode]
    by_cases hm : m = n
    · subst hm; simp
    · have hne : -n ≠ -m := fun h ↦ hm (neg_inj.1 h).symm
      simp [hm, hne]
  simp_rw [hterm, tsum_ite_eq]

/-- A periodic distribution `u : TorusDistribution d T` lies in the range of `ofSmooth` if and
only if its Fourier coefficients decay faster than every power of `‖n‖`. -/
theorem mem_range_ofSmooth_iff_rapidDecay (u : TorusDistribution d T) :
    u ∈ Set.range (ofSmooth (d := d) (T := T)) ↔
      ∀ k : ℕ, ∃ C : ℝ, ∀ n : d → ℤ, ‖n‖ ^ k * ‖u.fourierCoeff n‖ ≤ C := by
  constructor
  · rintro ⟨f, rfl⟩ k
    obtain ⟨C, _, hC⟩ := f.exists_pow_mul_norm_fourierCoeff_le k
    refine ⟨C, fun n ↦ ?_⟩
    simpa only [fourierCoeff_ofSmooth] using hC n
  · intro hrapid
    obtain ⟨f, ⟨hf, _⟩, _⟩ :=
      SmoothTorusFun.exists_smoothTorusFun_fourierCoeff_eq_of_rapidDecay (d := d) (T := T) hrapid
    refine ⟨f, ext_fourierCoeff fun n ↦ ?_⟩
    rw [fourierCoeff_ofSmooth, hf n]

/-- Variant of `TorusDistribution.mem_range_ofSmooth_iff_rapidDecay` in terms of `(1 + ‖n‖) ^ k`. -/
theorem mem_range_ofSmooth_iff_rapidDecay_one_add (u : TorusDistribution d T) :
    u ∈ Set.range (ofSmooth (d := d) (T := T)) ↔
      ∀ k : ℕ, ∃ C : ℝ, ∀ n : d → ℤ, (1 + ‖n‖) ^ k * ‖u.fourierCoeff n‖ ≤ C := by
  constructor
  · rintro ⟨f, rfl⟩ k
    obtain ⟨C₀, _, hC₀⟩ :=
      SmoothTorusFun.exists_bound_one_add_norm_pow_mul_norm_fourierCoeff (d := d) (T := T) k
    refine ⟨C₀ * SmoothTorusFun.seminorm k f, fun n ↦ ?_⟩
    simpa only [fourierCoeff_ofSmooth] using hC₀ f n
  · intro hrapid
    refine (mem_range_ofSmooth_iff_rapidDecay u).2 fun k ↦ ?_
    obtain ⟨C, hC⟩ := hrapid k
    refine ⟨C, fun n ↦ le_trans ?_ (hC n)⟩
    gcongr
    linarith [norm_nonneg n]

end RegularAndSynthesis

section DiracAndWitnesses

variable {d : Type*} [Fintype d] {T : ℝ} [Fact (0 < T)]

/-- The Dirac delta distribution `δ_{z₀} : φ ↦ φ z₀` at a point `z₀ : d → AddCircle T`. -/
def dirac (z₀ : d → AddCircle T) : TorusDistribution d T :=
  let L : SmoothTorusFun d T →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ φ z₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := L
    cont := SmoothTorusFun.continuous_linearMap_to_complex_of_seminorm_le L 0 1 zero_le_one
      fun φ ↦ by
        change ‖φ z₀‖ ≤ 1 * SmoothTorusFun.seminorm 0 φ
        rw [one_mul]
        exact φ.norm_apply_le_seminorm 0 z₀ }

@[simp, grind =]
theorem dirac_apply (z₀ : d → AddCircle T) (φ : SmoothTorusFun d T) :
    dirac z₀ φ = φ z₀ := by
  rfl

/-- All Fourier coefficients of the Dirac delta distribution at `0` equal `1`. -/
@[simp, grind =]
theorem fourierCoeff_dirac_zero (n : d → ℤ) :
    (dirac (0 : d → AddCircle T) : TorusDistribution d T).fourierCoeff n = 1 := by
  simp [fourierCoeff_def, SmoothTorusFun.fourierMode_apply]

/-- Every Dirac distribution `dirac z₀` is nonzero. -/
theorem dirac_ne_zero (z₀ : d → AddCircle T) :
    (dirac z₀ : TorusDistribution d T) ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h (SmoothTorusFun.const 1)
  simp only [dirac_apply, SmoothTorusFun.const_apply, zero_apply, one_ne_zero] at h1

/-- The regular distribution associated to the constant function `1` is nonzero. -/
theorem ofSmooth_const_one_ne_zero :
    (ofSmooth (SmoothTorusFun.const (1 : ℂ) : SmoothTorusFun d T)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun u : TorusDistribution d T ↦ u.fourierCoeff 0) h
  simp only [fourierCoeff_ofSmooth, SmoothTorusFun.fourierCoeff_const, ↓reduceIte,
    fourierCoeff_zero, one_ne_zero] at h1

/-- Whenever the dimension `d` is nonempty, the Dirac delta distribution at `0` is singular: it
does not lie in the range of `TorusDistribution.ofSmooth`. -/
theorem dirac_zero_not_mem_range_ofSmooth [Nonempty d] :
    (dirac (0 : d → AddCircle T) : TorusDistribution d T) ∉
      Set.range (ofSmooth (d := d) (T := T)) := by
  classical
  intro hmem
  obtain ⟨C, hC⟩ := (mem_range_ofSmooth_iff_rapidDecay (dirac (0 : d → AddCircle T))).1 hmem 1
  obtain ⟨i₀⟩ := ‹Nonempty d›
  let m : ℕ := Nat.ceil (max C 0) + 1
  let n : d → ℤ := Pi.single i₀ (m : ℤ)
  have hnorm_n : ‖n‖ = (m : ℝ) := by
    simp [n, Pi.norm_single]
  have hle := hC n
  simp only [pow_one, fourierCoeff_dirac_zero, norm_one, mul_one, hnorm_n] at hle
  have hceil : max C 0 ≤ Nat.ceil (max C 0) := Nat.le_ceil (max C 0)
  have hm : C < (m : ℝ) := by
    push_cast [m]
    linarith [le_max_left C 0]
  linarith

end DiracAndWitnesses

end TorusDistribution

end PaperLib
