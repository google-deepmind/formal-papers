/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SemiConcave
public import PaperLib.Dynamics.AubryMather.Torus
public import PaperLib.MeasureTheory.Integral.PeriodicCube
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import PaperLib.Analysis.Convex.SemiconvexSmooth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz

/-!
# Periodic Torus Measure Bridge, Semiconcavity, Smooth Mollification, and Finite Differences

Reusable periodic analysis on `UnitAddTorus (Fin d)` and `EuclideanSpace ℝ (Fin d)`, bridging
`Dynamics.toUnitAddTorus`, `Dynamics.fundamentalCube`, and
`TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle` with periodic semiconcavity, smooth
mollification, BV Hessian estimates, and $L^1$ finite-difference gradient bounds.

## Main declarations

- **Coordinate partial derivatives**: `EuclideanSpace.partialDeriv`,
  `EuclideanSpace.partialDeriv_def`, `EuclideanSpace.partialDeriv_apply`,
  `EuclideanSpace.partialDeriv_eq_coordinateDeriv`.
- **Torus-to-fundamental-cube measure bridge**: `Dynamics.fundamentalCubeMeasurableEquiv`,
  `Dynamics.measurePreserving_toUnitAddTorus`, `Dynamics.volume_fundamentalCube`,
  `Dynamics.integral_unitAddTorus_eq_integral_fundamentalCube`,
  `Dynamics.eLpNorm_unitAddTorus_eq_eLpNorm_fundamentalCube`,
  `Dynamics.integral_intShift_fundamentalCube`, `Dynamics.integral_comp_add_fundamentalCube`,
  `Dynamics.integral_partialDeriv_fundamentalCube_eq_zero`,
  `Dynamics.integral_mul_partialDeriv_fundamentalCube_eq_neg`.
- **Periodic semiconcavity**: `Dynamics.IsPeriodicSemiConcaveInterp`,
  `Dynamics.IsPeriodicSemiConcaveDiff`, `Dynamics.isPeriodicSemiConcaveInterp_iff_diff`,
  `Dynamics.continuous_of_isPeriodicSemiConcaveInterp`,
  `Dynamics.lipschitzWith_of_isPeriodicSemiConcaveDiff`,
  `Dynamics.lipschitzWith_of_isPeriodicSemiConcaveInterp`.
- **Smooth periodic mollification & BV Hessian bound**: `Dynamics.periodicMollify`,
  `Dynamics.ae_tendsto_gradient_periodicMollify`, `Dynamics.tendsto_l1_gradient_periodicMollify`,
  `Dynamics.integral_abs_hessian_periodicMollify_le`,
  `Dynamics.totalVariationOn_partialDeriv_le_of_isPeriodicSemiConcaveDiff`,
  `Dynamics.memBV_partialDeriv_of_isPeriodicSemiConcaveDiff`.
- **Periodic finite-difference gradient bounds**: `Dynamics.coordFwdDiff`, `Dynamics.coordBwdDiff`,
  `Dynamics.integral_abs_fwdDiff_sub_partialDeriv_le`,
  `Dynamics.integral_abs_bwdDiff_sub_partialDeriv_le`,
  `Dynamics.integral_abs_partialDeriv_fwdDiff_le`, `Dynamics.integral_abs_partialDeriv_bwdDiff_le`.
- **Non-vacuity & sharpness witnesses**: `Dynamics.periodicCosWitness`,
  `Dynamics.isPeriodicSemiConcaveDiff_periodicCosWitness`,
  `Dynamics.isPeriodicSemiConcaveInterp_periodicCosWitness`, `Dynamics.periodicSawtoothWitness`,
  `Dynamics.not_isPeriodicSemiConcaveDiff_periodicSawtoothWitness`.

## References

* Alessio Basti, Fabio Camilli, *$L^p$ Estimates for Numerical Approximation of Convex
  Hamilton-Jacobi Equations*, arXiv:2512.24051 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Coordinate partial derivatives on `EuclideanSpace ℝ (Fin d)` -/

namespace EuclideanSpace

section PartialDeriv

variable {d : ℕ}

/-- The `i`-th coordinate partial derivative `∂_{e_i} u(x) = D u(x)(e_i)`. -/
def partialDeriv (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := fderiv ℝ u x (EuclideanSpace.single i 1)

lemma partialDeriv_def (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    partialDeriv i u = fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1) := rfl

@[simp, grind =] lemma partialDeriv_apply (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i u x = fderiv ℝ u x (EuclideanSpace.single i 1) := rfl

lemma partialDeriv_eq_coordinateDeriv (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    partialDeriv i u = TauCeti.coordinateDeriv [i] u := by
  ext x; rw [partialDeriv_apply, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

lemma partialDeriv_const (i : Fin d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun _ ↦ c) x = 0 := by simp [partialDeriv_apply]

lemma partialDeriv_add (i : Fin d) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialDeriv i (fun y ↦ u y + v y) x = partialDeriv i u x + partialDeriv i v x := by
  simp only [partialDeriv_apply, fderiv_fun_add hu hv, _root_.add_apply]

lemma partialDeriv_sub (i : Fin d) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialDeriv i (fun y ↦ u y - v y) x = partialDeriv i u x - partialDeriv i v x := by
  simp only [partialDeriv_apply, fderiv_fun_sub hu hv, _root_.sub_apply]

lemma partialDeriv_neg (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : partialDeriv i (fun y ↦ -u y) x = -partialDeriv i u x := by
  simp only [partialDeriv_apply, fderiv_fun_neg, _root_.neg_apply]

lemma partialDeriv_const_mul (i : Fin d) (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y ↦ c * u y) x = c * partialDeriv i u x := by
  change fderiv ℝ (c • u) x (EuclideanSpace.single i 1) = _
  rw [fderiv_const_smul_field]; simp [partialDeriv_apply]

lemma partialDeriv_mul (i : Fin d) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialDeriv i (fun y ↦ u y * v y) x = partialDeriv i u x * v x + u x * partialDeriv i v x := by
  simp only [partialDeriv_apply, fderiv_fun_mul hu hv, _root_.add_apply, smul_apply, smul_eq_mul]
  ring

lemma partialDeriv_comp_add_right (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (v x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y ↦ u (y + v)) x = partialDeriv i u (x + v) := by
  rw [partialDeriv_apply, fderiv_comp_add_right v, partialDeriv_apply]

lemma partialDeriv_comp_neg (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun y ↦ u (-y)) x = -partialDeriv i u (-x) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := ContinuousLinearEquiv.neg ℝ
  change partialDeriv i (u ∘ e) x = _
  rw [partialDeriv_apply, e.comp_right_fderiv, partialDeriv_apply]; simp [e]

/-- `EuclideanSpace.partialDeriv` is bounded pointwise by the Lipschitz constant of `u`. -/
theorem abs_partialDeriv_le_of_lipschitz (i : Fin d) {K : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hLip : LipschitzWith K u)
    (x : EuclideanSpace ℝ (Fin d)) : |partialDeriv i u x| ≤ K := by
  rw [partialDeriv_apply, ← Real.norm_eq_abs]
  calc
    ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖
      ≤ ‖fderiv ℝ u x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := le_opNorm _ _
    _ ≤ K * 1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hLip)
        (by simp [PiLp.norm_single]) (norm_nonneg _) K.coe_nonneg
    _ = K := mul_one _

lemma partialDeriv_eq_inner_gradient (i : Fin d) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i u x = ⟪gradient u x, EuclideanSpace.single i 1⟫ := by
  rw [partialDeriv_apply, ← toDual_gradient (𝕜 := ℝ) (f := u) (x := x),
    InnerProductSpace.toDual_apply_apply]

end PartialDeriv

end EuclideanSpace

namespace Dynamics

open EuclideanSpace (partialDeriv)

/-! ### Torus-to-fundamental-cube measure bridge and periodic integration by parts -/

section MeasureBridge

variable {d : ℕ}

/-- Bridge between `Dynamics.IsLatticePeriodic` and `MeasureTheory.IsZPeriodic`. -/
theorem isLatticePeriodic_iff_measureTheory_isZPeriodic {α : Type*}
    (f : EuclideanSpace ℝ (Fin d) → α) :
    IsLatticePeriodic f ↔ MeasureTheory.IsZPeriodic f := by
  simp only [isLatticePeriodic_iff, MeasureTheory.isZPeriodic_iff, intShift_def, intLatticeVec_def]

lemma fundamentalCube_eq_unitCubeIco (d : ℕ) :
    fundamentalCube d = MeasureTheory.unitCubeIco d := rfl

lemma volume_restrict_fundamentalCube_eq_unitCube (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (fundamentalCube d) =
      volume.restrict (MeasureTheory.unitCube d) := by
  rw [fundamentalCube_eq_unitCubeIco, MeasureTheory.volume_restrict_unitCubeIco_eq]

private lemma isLatticePeriodic_abs {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsLatticePeriodic u) : IsLatticePeriodic (fun x ↦ |u x|) := fun x k ↦ by
  dsimp only; rw [hu x k]

/-- Lattice-periodicity passes unconditionally to `EuclideanSpace.partialDeriv`. -/
theorem IsLatticePeriodic.partialDeriv (i : Fin d) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsLatticePeriodic u) : IsLatticePeriodic (partialDeriv i u) := fun x k ↦ by
  rw [intShift_def, ← EuclideanSpace.partialDeriv_comp_add_right]
  congr 1; funext y; exact hu y k

/-- Measurable equivalence between `fundamentalCube d` and `UnitAddTorus (Fin d)`. -/
def fundamentalCubeMeasurableEquiv (d : ℕ) : fundamentalCube d ≃ᵐ UnitAddTorus (Fin d) where
  toFun x := toUnitAddTorus x.val
  invFun z := ⟨torusToFundamental z, torusToFundamental_mem z⟩
  left_inv x := Subtype.ext (torusToFundamental_toUnitAddTorus_of_mem x.property)
  right_inv z := toUnitAddTorus_torusToFundamental z
  measurable_toFun := measurable_toUnitAddTorus.comp measurable_subtypeVal
  measurable_invFun := measurable_torusToFundamental.subtype_mk

@[simp, grind =] lemma fundamentalCubeMeasurableEquiv_apply (x : fundamentalCube d) :
    fundamentalCubeMeasurableEquiv d x = toUnitAddTorus x.val := rfl

@[simp, grind =] lemma fundamentalCubeMeasurableEquiv_symm_apply (z : UnitAddTorus (Fin d)) :
    ((fundamentalCubeMeasurableEquiv d).symm z : EuclideanSpace ℝ (Fin d)) =
      torusToFundamental z := rfl

/-- `Dynamics.toUnitAddTorus` is measure-preserving from `volume.restrict (fundamentalCube d)` to
`volume` on `UnitAddTorus (Fin d)`. -/
theorem measurePreserving_toUnitAddTorus :
    MeasurePreserving (toUnitAddTorus (d := d)) (volume.restrict (fundamentalCube d))
      (volume : Measure (UnitAddTorus (Fin d))) := by
  let cubePi : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Ico (0 : ℝ) 1
  have hpre : fundamentalCube d = WithLp.ofLp ⁻¹' cubePi := by
    ext x; simp [mem_fundamentalCube_iff, cubePi]
  have hLp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
      (volume.restrict (fundamentalCube d)) ((volume : Measure (Fin d → ℝ)).restrict cubePi) :=
    hpre ▸ (PiLp.volume_preserving_ofLp (Fin d)).restrict_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding cubePi
  have hpi_res : (volume : Measure (Fin d → ℝ)).restrict cubePi =
      Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hmk : ∀ _ : Fin d, MeasurePreserving (fun t : ℝ ↦ (t : UnitAddCircle))
      ((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)) AddCircle.haarAddCircle := fun _ ↦ by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    have h1 := UnitAddCircle.measurePreserving_mk 0; rw [zero_add] at h1
    simpa [AddCircle.volume_eq_smul_haarAddCircle] using h1
  have hpi : MeasurePreserving (fun (y : Fin d → ℝ) (i : Fin d) ↦ (y i : UnitAddCircle))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1))
      (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; exact measurePreserving_pi _ _ hmk
  rw [show toUnitAddTorus (d := d) =
    (fun (y : Fin d → ℝ) (i : Fin d) ↦ (y i : UnitAddCircle)) ∘ WithLp.ofLp from
    funext fun x ↦ funext fun i ↦ toUnitAddTorus_apply x i]
  exact (hpi_res ▸ hpi).comp hLp

@[simp] theorem volume_fundamentalCube : volume (fundamentalCube d) = 1 := by
  rw [fundamentalCube_eq_unitCubeIco, MeasureTheory.volume_unitCubeIco]

lemma isProbabilityMeasure_restrict_fundamentalCube :
    IsProbabilityMeasure (volume.restrict (fundamentalCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_fundamentalCube]⟩

private lemma measurePreserving_fundamentalCubeMeasurableEquiv :
    MeasurePreserving (fundamentalCubeMeasurableEquiv d)
      (volume.comap Subtype.val) (volume : Measure (UnitAddTorus (Fin d))) := by
  refine ⟨(fundamentalCubeMeasurableEquiv d).measurable, ?_⟩
  rw [← measurePreserving_toUnitAddTorus.map_eq,
    ← map_comap_subtypeVal measurableSet_fundamentalCube (volume : Measure _),
    Measure.map_map measurable_toUnitAddTorus measurable_subtypeVal]; rfl

/-- **Torus-to-cube integral bridge.** -/
theorem integral_unitAddTorus_eq_integral_fundamentalCube {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : UnitAddTorus (Fin d) → F) :
    ∫ z : UnitAddTorus (Fin d), g z = ∫ x in fundamentalCube d, g (toUnitAddTorus x) := by
  have heq := integral_map_equiv (μ := volume.comap (Subtype.val : fundamentalCube d → _))
    (fundamentalCubeMeasurableEquiv d) g
  rw [measurePreserving_fundamentalCubeMeasurableEquiv.map_eq] at heq
  rw [heq, ← integral_subtype measurableSet_fundamentalCube]; rfl

/-- Integrating `descendLatticePeriodic f` over `UnitAddTorus (Fin d)` equals integrating `f` over
`fundamentalCube d`. -/
theorem integral_descendLatticePeriodic_eq_integral_fundamentalCube {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : IsLatticePeriodic f) :
    ∫ z : UnitAddTorus (Fin d), descendLatticePeriodic f z = ∫ x in fundamentalCube d, f x := by
  rw [integral_unitAddTorus_eq_integral_fundamentalCube]
  exact setIntegral_congr_fun measurableSet_fundamentalCube
    fun x _ ↦ hf.descendLatticePeriodic_toUnitAddTorus x

/-- **Torus-to-cube `L^p` seminorm bridge.** -/
theorem eLpNorm_unitAddTorus_eq_eLpNorm_fundamentalCube {F : Type*}
    [NormedAddCommGroup F] (g : UnitAddTorus (Fin d) → F) (p : ℝ≥0∞) :
    eLpNorm g p (volume : Measure (UnitAddTorus (Fin d))) =
      eLpNorm (fun x ↦ g (toUnitAddTorus x)) p (volume.restrict (fundamentalCube d)) := by
  have h1 := (fundamentalCubeMeasurableEquiv d).measurableEmbedding.eLpNorm_map_measure
    (μ := volume.comap (Subtype.val : fundamentalCube d → _)) (g := g) (p := p)
  rw [measurePreserving_fundamentalCubeMeasurableEquiv.map_eq] at h1
  have h2 := (MeasurableEmbedding.subtypeVal measurableSet_fundamentalCube).eLpNorm_map_measure
    (μ := volume.comap (Subtype.val : fundamentalCube d → _))
    (g := fun x ↦ g (toUnitAddTorus x)) (p := p)
  rw [map_comap_subtypeVal measurableSet_fundamentalCube] at h2; rw [h1, h2]; rfl

/-- **Arbitrary-shift invariance on `fundamentalCube d` for lattice-periodic functions.** -/
theorem integral_comp_add_fundamentalCube {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : IsLatticePeriodic f) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x in fundamentalCube d, f (x + v) = ∫ x in fundamentalCube d, f x := by
  rw [volume_restrict_fundamentalCube_eq_unitCube]
  exact ((isLatticePeriodic_iff_measureTheory_isZPeriodic f).mp hf).setIntegral_unitCube_add_right v

/-- **Negation invariance on `fundamentalCube d` for lattice-periodic functions.** -/
theorem integral_comp_neg_fundamentalCube {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : IsLatticePeriodic f) :
    ∫ x in fundamentalCube d, f (-x) = ∫ x in fundamentalCube d, f x := by
  have h1 : (fun x ↦ f (-x)) = fun x ↦ descendLatticePeriodic f (-toUnitAddTorus x) := by
    ext x
    rw [show -toUnitAddTorus x = toUnitAddTorus (-x) from by ext i; simp [toUnitAddTorus_apply],
      hf.descendLatticePeriodic_toUnitAddTorus (-x)]
  rw [h1, ← integral_unitAddTorus_eq_integral_fundamentalCube
    (fun z ↦ descendLatticePeriodic f (-z)), integral_neg_eq_self (descendLatticePeriodic f),
    integral_descendLatticePeriodic_eq_integral_fundamentalCube hf]

/-- **Lattice shift invariance on `fundamentalCube d`.** -/
theorem integral_intShift_fundamentalCube {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : IsLatticePeriodic f) (k : Fin d → ℤ) :
    ∫ x in intShift k ⁻¹' fundamentalCube d, f x = ∫ x in fundamentalCube d, f x := by
  have hfun : intShift (d := d) k = fun x ↦ x + intLatticeVec k := funext (intShift_def k)
  have heq := (hfun ▸ measurePreserving_add_right volume
    (intLatticeVec k)).setIntegral_preimage_emb
      (hfun ▸ measurableEmbedding_addRight (intLatticeVec k)) f (fundamentalCube d)
  simpa only [show (fun x ↦ f (intShift k x)) = f from funext fun x ↦ hf x k] using heq

private lemma integrableOn_fundamentalCube_of_continuous {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Continuous f) : IntegrableOn f (fundamentalCube d) volume := by
  rw [IntegrableOn, volume_restrict_fundamentalCube_eq_unitCube]
  exact hc.continuousOn.integrableOn_compact (MeasureTheory.isCompact_unitCube d)

private lemma integrableOn_const_fundamentalCube (c : ℝ) :
    IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) (fundamentalCube d) volume :=
  integrableOn_const (C := c) (hs := by rw [volume_fundamentalCube]; exact ENNReal.one_ne_top)

private lemma integrableOn_partialDeriv_fundamentalCube {K : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hLip : LipschitzWith K u) (i : Fin d) :
    IntegrableOn (partialDeriv i u) (fundamentalCube d) volume :=
  (integrableOn_const_fundamentalCube (K : ℝ)).mono'
    (measurable_fderiv_apply_const ℝ u (EuclideanSpace.single i 1)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact EuclideanSpace.abs_partialDeriv_le_of_lipschitz i hLip x)

private lemma hasDerivAt_line {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x v : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hf : DifferentiableAt ℝ f (x + t • v)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  simpa only [Function.comp_def, one_smul] using hf.hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id' t).smul_const v).const_add x)

/-- `C¹` zero-mean derivative on `fundamentalCube d`. -/
theorem integral_partialDeriv_fundamentalCube_eq_zero_of_contDiff
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cd : ContDiff ℝ 1 u)
    (hu_per : IsLatticePeriodic u) (i : Fin d) :
    ∫ x in fundamentalCube d, partialDeriv i u x = 0 := by
  rw [volume_restrict_fundamentalCube_eq_unitCube]
  exact MeasureTheory.integral_unitCube_fderiv_single_eq_zero hu_cd
    ((isLatticePeriodic_iff_measureTheory_isZPeriodic u).mp hu_per) i

end MeasureBridge

/-! ### Periodic semiconcavity and automatic Lipschitz regularity -/

section PeriodicSemiConcavity

variable {d : ℕ}

/-- **Interpolation periodic semiconcavity.** `u` is `ℤ^d`-lattice periodic and satisfies
`t * u x₁ + (1 - t) * u x₂ - t * (1 - t) * C * ‖x₁ - x₂‖ ^ 2 ≤ u (t • x₁ + (1 - t) • x₂)`. -/
def IsPeriodicSemiConcaveInterp (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsLatticePeriodic u ∧ ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    t * u x₁ + (1 - t) * u x₂ - t * (1 - t) * C * ‖x₁ - x₂‖ ^ 2 ≤ u (t • x₁ + (1 - t) • x₂)

lemma isPeriodicSemiConcaveInterp_def (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPeriodicSemiConcaveInterp C u = (IsLatticePeriodic u ∧
      ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        t * u x₁ + (1 - t) * u x₂ - t * (1 - t) * C * ‖x₁ - x₂‖ ^ 2 ≤
          u (t • x₁ + (1 - t) • x₂)) := rfl

@[simp, grind =] lemma isPeriodicSemiConcaveInterp_iff
    {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPeriodicSemiConcaveInterp C u ↔ IsLatticePeriodic u ∧
      ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d), ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        t * u x₁ + (1 - t) * u x₂ - t * (1 - t) * C * ‖x₁ - x₂‖ ^ 2 ≤
          u (t • x₁ + (1 - t) • x₂) := Iff.rfl

/-- **Second-difference periodic semiconcavity.** `u` is `ℤ^d`-lattice periodic and satisfies
`u (x + y) + u (x - y) - 2 * u x ≤ C * ‖y‖ ^ 2`. -/
def IsPeriodicSemiConcaveDiff (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsLatticePeriodic u ∧
    ∀ x y : EuclideanSpace ℝ (Fin d), u (x + y) + u (x - y) - 2 * u x ≤ C * ‖y‖ ^ 2

lemma isPeriodicSemiConcaveDiff_def (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPeriodicSemiConcaveDiff C u = (IsLatticePeriodic u ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      u (x + y) + u (x - y) - 2 * u x ≤ C * ‖y‖ ^ 2) := rfl

@[simp, grind =] lemma isPeriodicSemiConcaveDiff_iff {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPeriodicSemiConcaveDiff C u ↔ IsLatticePeriodic u ∧
      ∀ x y : EuclideanSpace ℝ (Fin d), u (x + y) + u (x - y) - 2 * u x ≤ C * ‖y‖ ^ 2 := Iff.rfl

lemma IsPeriodicSemiConcaveInterp.mono {C C' : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPeriodicSemiConcaveInterp C u) (hC : C ≤ C') : IsPeriodicSemiConcaveInterp C' u :=
  ⟨hu.1, fun x₁ x₂ t ht ↦ by
    have h1 := hu.2 x₁ x₂ t ht
    have hc : 0 ≤ t * (1 - t) * ‖x₁ - x₂‖ ^ 2 :=
      mul_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)) (sq_nonneg _)
    nlinarith⟩

lemma IsPeriodicSemiConcaveDiff.mono {C C' : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPeriodicSemiConcaveDiff C u) (hC : C ≤ C') : IsPeriodicSemiConcaveDiff C' u :=
  ⟨hu.1, fun x y ↦ (hu.2 x y).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))⟩

/-- In positive dimension (`d ≠ 0`), any `IsPeriodicSemiConcaveDiff C u` function has `0 ≤ C`. -/
theorem IsPeriodicSemiConcaveDiff.nonneg [NeZero d] {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPeriodicSemiConcaveDiff C u) : 0 ≤ C := by
  let k : Fin d → ℤ := Pi.single 0 1
  have h1 : u (0 + intLatticeVec k) = u 0 := by
    rw [zero_add, ← zero_add (intLatticeVec k), ← intShift_def]; exact hu.1 0 k
  have h2 : u (0 - intLatticeVec k) = u 0 := by
    rw [zero_sub, ← intLatticeVec_neg, ← zero_add (intLatticeVec (-k)), ← intShift_def]
    exact hu.1 0 (-k)
  have hnorm : ‖intLatticeVec k‖ = 1 := by
    rw [show intLatticeVec k = EuclideanSpace.single 0 (1 : ℝ) from by
        ext i; by_cases hi : i = 0 <;> simp [k, EuclideanSpace.single, hi],
      PiLp.norm_single, norm_one]
  have h2d := hu.2 0 (intLatticeVec k)
  rw [h1, h2, hnorm, one_pow, mul_one] at h2d; linarith

private lemma norm_convexCombo_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₁ x₂ : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • x₁ + b • x₂‖ ^ 2 = a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 - a * b * ‖x₁ - x₂‖ ^ 2 := by
  have h1 := norm_add_sq_real (a • x₁) (b • x₂); have h2 := norm_sub_sq_real x₁ x₂
  simp only [norm_smul, Real.norm_eq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    mul_pow] at h1
  have hsub : b = 1 - a := eq_sub_of_add_eq' hab
  subst hsub; linear_combination h1 + a * (1 - a) * h2

/-- Characterization of `IsPeriodicSemiConcaveInterp` via convexity of `C * ‖x‖ ^ 2 - u x`. -/
theorem isPeriodicSemiConcaveInterp_iff_convexOn {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPeriodicSemiConcaveInterp C u ↔
      IsLatticePeriodic u ∧ ConvexOn ℝ Set.univ (fun x ↦ C * ‖x‖ ^ 2 - u x) := by
  constructor
  · rintro ⟨hper, hinterp⟩
    refine ⟨hper, convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp [show b = 1 by linarith]
    rcases hb.eq_or_lt with rfl | hb_pos
    · simp [show a = 1 by linarith]
    have hnorm := norm_convexCombo_sq x₁ x₂ hab
    have hi := hinterp x₁ x₂ a ⟨ha_pos, by linarith⟩
    rw [← eq_sub_of_add_eq' hab] at hi; dsimp only; simp only [smul_eq_mul]; rw [hnorm]; linarith
  · rintro ⟨hper, hconv⟩
    refine ⟨hper, fun x₁ x₂ t ht ↦ ?_⟩
    have h1 := hconv.2 (mem_univ x₁) (mem_univ x₂) ht.1.le (sub_nonneg.mpr ht.2.le)
      (add_sub_cancel t 1)
    have hnorm := norm_convexCombo_sq x₁ x₂ (add_sub_cancel t 1)
    dsimp only at h1; simp only [smul_eq_mul] at h1; rw [hnorm] at h1; linarith

theorem isPeriodicSemiConcaveInterp_iff_isSemiConcaveOn {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPeriodicSemiConcaveInterp C u ↔
      IsLatticePeriodic u ∧ TauCeti.IsSemiConcaveOn (2 * C) Set.univ u := by
  rw [isPeriodicSemiConcaveInterp_iff_convexOn,
    TauCeti.isSemiConcaveOn_iff_convexOn isOpen_univ convex_univ, show (2 * C) / 2 = C by ring]

/-- Characterization of continuous `IsPeriodicSemiConcaveDiff` via convexity of
`(C / 2) * ‖x‖ ^ 2 - u x`. -/
theorem isPeriodicSemiConcaveDiff_iff_convexOn {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : Continuous u) :
    IsPeriodicSemiConcaveDiff C u ↔
      IsLatticePeriodic u ∧ ConvexOn ℝ Set.univ (fun x ↦ (C / 2) * ‖x‖ ^ 2 - u x) := by
  refine ⟨fun ⟨hper, hdiff⟩ ↦ ⟨hper, Convex.convexOn_half_norm_sq_sub_of_symm_second_diff
    convex_univ hu_cont.continuousOn fun x y _ _ _ ↦ hdiff x y⟩, fun ⟨hper, hconv⟩ ↦
      ⟨hper, fun x y ↦ ?_⟩⟩
  have hmid := hconv.2 (mem_univ (x + y)) (mem_univ (x - y)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcombo : (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x - y) = x := by
    rw [← smul_add, show (x + y) + (x - y) = (2 : ℝ) • x by module, smul_smul]; norm_num
  have hpar : (1 / 2 : ℝ) * (C / 2 * ‖x + y‖ ^ 2) + (1 / 2) * (C / 2 * ‖x - y‖ ^ 2) =
      C / 2 * ‖x‖ ^ 2 + C / 2 * ‖y‖ ^ 2 := by rw [norm_add_sq_real, norm_sub_sq_real]; ring
  dsimp only at hmid; simp only [smul_eq_mul] at hmid; rw [hcombo] at hmid; linarith

theorem isPeriodicSemiConcaveDiff_iff_isSemiConcaveOn {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : Continuous u) :
    IsPeriodicSemiConcaveDiff C u ↔
      IsLatticePeriodic u ∧ TauCeti.IsSemiConcaveOn C Set.univ u := by
  rw [isPeriodicSemiConcaveDiff_iff_convexOn hu_cont,
    TauCeti.isSemiConcaveOn_iff_convexOn isOpen_univ convex_univ]

/-- **Exact factor-of-2 equivalence** for continuous periodic semiconcave functions. -/
theorem isPeriodicSemiConcaveInterp_iff_diff {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : Continuous u) :
    IsPeriodicSemiConcaveInterp C u ↔ IsPeriodicSemiConcaveDiff (2 * C) u := by
  rw [isPeriodicSemiConcaveInterp_iff_convexOn, isPeriodicSemiConcaveDiff_iff_convexOn hu_cont,
    show (2 * C) / 2 = C by ring]

/-- Any function satisfying `IsPeriodicSemiConcaveInterp C u` is automatically continuous. -/
theorem continuous_of_isPeriodicSemiConcaveInterp {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPeriodicSemiConcaveInterp C u) : Continuous u := by
  have hsub := (isPeriodicSemiConcaveInterp_iff_convexOn.mp hu).2.locallyLipschitz.continuous
  have heq : ((fun x : EuclideanSpace ℝ (Fin d) ↦ C * ‖x‖ ^ 2) -
      fun x ↦ C * ‖x‖ ^ 2 - u x) = u := funext fun x ↦ by simp
  exact heq ▸ (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ C * ‖x‖ ^ 2).sub hsub

/-- **Automatic global Lipschitz regularity** for continuous `IsPeriodicSemiConcaveDiff` functions,
with sharp Euclidean Lipschitz constant `√d * (max C 0 / 2)`. -/
theorem lipschitzWith_of_isPeriodicSemiConcaveDiff {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : Continuous u) (hu : IsPeriodicSemiConcaveDiff C u) :
    LipschitzWith (Real.toNNReal (Real.sqrt d * (max C 0 / 2))) u := by
  set M : ℝ := max C 0
  have hsc := ((isPeriodicSemiConcaveDiff_iff_isSemiConcaveOn hu_cont).mp
    (hu.mono (le_max_left C 0))).2
  have hp_bd : ∀ x : EuclideanSpace ℝ (Fin d), ∃ p : EuclideanSpace ℝ (Fin d),
      ‖p‖ ≤ Real.sqrt d * (M / 2) ∧
        ∀ y : EuclideanSpace ℝ (Fin d), u y ≤ u x + ⟪p, y - x⟫ + (M / 2) * ‖y - x‖ ^ 2 := by
    intro x; obtain ⟨p, hp⟩ := (TauCeti.isSemiConcaveOn_iff.mp hsc) x (mem_univ x)
    refine ⟨p, ?_, fun y ↦ hp y (mem_univ y)⟩
    have hcoord : ∀ i : Fin d, |p i| ≤ M / 2 := fun i ↦ by
      let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
      let k : Fin d → ℤ := Pi.single i 1
      have hek : e = intLatticeVec k := by
        ext j; by_cases hj : j = i <;> simp [e, k, EuclideanSpace.single, hj]
      have hp1 := hp (x + e) (mem_univ _); have hp2 := hp (x - e) (mem_univ _)
      have hu1 : u (x + e) = u x := by rw [hek, ← intShift_def]; exact hu.1 x k
      have hu2 : u (x - e) = u x := by
        rw [sub_eq_add_neg, hek, ← intLatticeVec_neg, ← intShift_def]; exact hu.1 x (-k)
      have hne : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
      have hin : ⟪p, e⟫ = p i := by rw [real_inner_comm]; simp [e, PiLp.inner_apply]
      rw [hu1, add_sub_cancel_left, hin, hne, one_pow, mul_one] at hp1
      rw [hu2, sub_sub_cancel_left, inner_neg_right, norm_neg, hin, hne, one_pow, mul_one] at hp2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hM : 0 ≤ M / 2 := by positivity
    rw [EuclideanSpace.norm_eq]
    calc
      Real.sqrt (∑ i : Fin d, ‖p i‖ ^ 2) ≤ Real.sqrt (∑ _i : Fin d, (M / 2) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2)
      _ = Real.sqrt d * (M / 2) := by
          simp [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hM]
  have hlocal : ∀ ε : ℝ, 0 < ε →
      LipschitzWith (Real.toNNReal (Real.sqrt d * (M / 2) + ε)) u := fun ε hε ↦ by
    rw [← lipschitzOnWith_univ]
    refine Convex.lipschitzOnWith_of_locally_dist_le convex_univ fun x _ ↦ ?_
    set δ : ℝ := ε / (M / 2 + 1)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x (by positivity : 0 < δ))] with y hy
    obtain ⟨px, hpx, hux⟩ := hp_bd x; obtain ⟨py, hpy, huy⟩ := hp_bd y
    have h1 := hux y; have h2 := huy x
    have hc1 : ⟪px, y - x⟫ ≤ Real.sqrt d * (M / 2) * dist y x := (real_inner_le_norm px _).trans
      (mul_le_mul hpx (by rw [dist_eq_norm]) (norm_nonneg _) (by positivity))
    have hc2 : ⟪py, x - y⟫ ≤ Real.sqrt d * (M / 2) * dist y x := (real_inner_le_norm py _).trans
      (mul_le_mul hpy (by rw [dist_eq_norm, norm_sub_rev]) (norm_nonneg _) (by positivity))
    have hq : (M / 2) * ‖y - x‖ ^ 2 ≤ ε * dist y x := by
      rw [← dist_eq_norm, sq, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (by linarith :
        M / 2 ≤ M / 2 + 1) dist_nonneg).trans (mul_le_mul_of_nonneg_left
          (Metric.mem_ball.mp hy).le (by positivity) |>.trans_eq
          (mul_div_cancel₀ ε (by positivity)))) dist_nonneg
    rw [Real.dist_eq, abs_sub_le_iff, Real.coe_toNNReal _ (by positivity)]
    have hq' : (M / 2) * ‖x - y‖ ^ 2 ≤ ε * dist y x := by rwa [norm_sub_rev]
    exact ⟨by linarith, by linarith⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp [hε.le]
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  have hstep := (hlocal (ε / dist x y) (div_pos hε hdist)).dist_le_mul x y
  rwa [Real.coe_toNNReal _ (by positivity), add_mul, div_mul_cancel₀ _ hdist.ne'] at hstep

/-- **Automatic global Lipschitz regularity** for any `IsPeriodicSemiConcaveInterp C u` function. -/
theorem lipschitzWith_of_isPeriodicSemiConcaveInterp {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPeriodicSemiConcaveInterp C u) :
    LipschitzWith (Real.toNNReal (Real.sqrt d * max C 0)) u := by
  have hu_cont := continuous_of_isPeriodicSemiConcaveInterp hu
  have hlip := lipschitzWith_of_isPeriodicSemiConcaveDiff hu_cont
    ((isPeriodicSemiConcaveInterp_iff_diff hu_cont).mp hu)
  simpa only [show max (2 * C) 0 / 2 = max C 0 by
    rcases le_total C 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; norm_num
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring] using hlip

end PeriodicSemiConcavity

/-! ### Smooth periodic mollification and BV Hessian bound -/

section MollificationAndBV

variable {d : ℕ}

/-- Smooth periodic mollification of `u` via `ContDiffBump.shrinking one_pos n`. -/
def periodicMollify (u : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n).normed volume ⋆[
    lsmul ℝ ℝ, volume] u

lemma periodicMollify_def (u : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ) :
    periodicMollify u n = (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d)))
      one_pos n).normed volume ⋆[lsmul ℝ ℝ, volume] u := rfl

@[simp, grind =]
lemma periodicMollify_apply (u : EuclideanSpace ℝ (Fin d) → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    periodicMollify u n x = ∫ t, (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d)))
      one_pos n).normed volume t * u (x - t) := rfl

/-- `periodicMollify` preserves `ℤ^d`-lattice periodicity. -/
theorem IsLatticePeriodic.periodicMollify {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsLatticePeriodic u) (n : ℕ) : IsLatticePeriodic (periodicMollify u n) :=
  (isLatticePeriodic_iff_measureTheory_isZPeriodic _).mpr <|
    MeasureTheory.IsZPeriodic.convolution_right _ volume _
      ((isLatticePeriodic_iff_measureTheory_isZPeriodic u).mp hu)

/-- `periodicMollify` preserves global Lipschitz constants. -/
theorem lipschitzWith_periodicMollify {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLip : LipschitzWith K u) (n : ℕ) : LipschitzWith K (periodicMollify u n) :=
  hLip.normed_convolution _

/-- `periodicMollify` produces `C^∞` functions whenever `u` is continuous. -/
theorem contDiff_periodicMollify {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Continuous u) (n : ℕ) :
    ContDiff ℝ ∞ (periodicMollify u n) :=
  (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos
    n).hasCompactSupport_normed.contDiff_convolution_left _
    (ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n).contDiff_normed
    hu.locallyIntegrable

/-- `periodicMollify` preserves `IsPeriodicSemiConcaveDiff`. -/
theorem IsPeriodicSemiConcaveDiff.periodicMollify {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : Continuous u) (hu : IsPeriodicSemiConcaveDiff C u) (n : ℕ) :
    IsPeriodicSemiConcaveDiff C (periodicMollify u n) := by
  refine ⟨hu.1.periodicMollify n, fun x y ↦ ?_⟩
  let ρ := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n
  have hex := ρ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
    (lsmul ℝ ℝ) (μ := volume) ρ.integrable_normed.locallyIntegrable hu_cont
  have hi (z : EuclideanSpace ℝ (Fin d)) : Integrable (fun t ↦ ρ.normed volume t * u (z - t)) := by
    simpa [lsmul_apply, smul_eq_mul] using (hex z).integrable
  have hrew (t : EuclideanSpace ℝ (Fin d)) :
      ρ.normed volume t * u (x + y - t) + ρ.normed volume t * u (x - y - t) -
          2 * (ρ.normed volume t * u (x - t)) =
        ρ.normed volume t * (u (x - t + y) + u (x - t - y) - 2 * u (x - t)) := by
    rw [show x + y - t = x - t + y by abel, show x - y - t = x - t - y by abel]; ring
  have hsub : Integrable (fun t ↦
      ρ.normed volume t * (u (x - t + y) + u (x - t - y) - 2 * u (x - t))) :=
    (((hi (x + y)).add (hi (x - y))).sub ((hi x).const_mul 2)).congr
      (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply, Pi.sub_apply]; exact hrew t)
  have hsum : ∫ t, ρ.normed volume t * (u (x - t + y) + u (x - t - y) - 2 * u (x - t)) =
      (∫ t, ρ.normed volume t * u (x + y - t)) + (∫ t, ρ.normed volume t * u (x - y - t)) -
        2 * ∫ t, ρ.normed volume t * u (x - t) := by
    have h12 : Integrable
        (fun t ↦ ρ.normed volume t * u (x + y - t) + ρ.normed volume t * u (x - y - t)) :=
      (hi (x + y)).add (hi (x - y))
    have h2 : Integrable (fun t ↦ 2 * (ρ.normed volume t * u (x - t))) := (hi x).const_mul 2
    simp_rw [← hrew]
    rw [integral_sub h12 h2, integral_add (hi (x + y)) (hi (x - y)), integral_const_mul]
  simp only [periodicMollify_apply]; rw [← hsum]
  exact (integral_mono hsub (ρ.integrable_normed.mul_const _) fun t ↦
    mul_le_mul_of_nonneg_left (hu.2 (x - t) y) (ρ.nonneg_normed t)).trans_eq
    (by rw [integral_mul_const, ρ.integral_normed, one_mul])

/-- `periodicMollify` preserves `IsPeriodicSemiConcaveInterp`. -/
theorem IsPeriodicSemiConcaveInterp.periodicMollify {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPeriodicSemiConcaveInterp C u) (n : ℕ) :
    IsPeriodicSemiConcaveInterp C (periodicMollify u n) := by
  have hu_cont := continuous_of_isPeriodicSemiConcaveInterp hu
  rw [isPeriodicSemiConcaveInterp_iff_diff (contDiff_periodicMollify hu_cont n).continuous]
  exact ((isPeriodicSemiConcaveInterp_iff_diff hu_cont).mp hu).periodicMollify hu_cont n

/-- Quantitative uniform approximation bound for `periodicMollify` of Lipschitz functions. -/
theorem abs_periodicMollify_sub_le {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLip : LipschitzWith K u) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    |periodicMollify u n x - u x| ≤ (K : ℝ) / ((n : ℝ) + 1) := by
  let ρ := ContDiffBump.shrinking (c := (0 : EuclideanSpace ℝ (Fin d))) one_pos n
  rw [periodicMollify_def]
  simpa only [Real.dist_eq] using ρ.dist_normed_convolution_le (μ := volume)
    hLip.continuous.aestronglyMeasurable fun y hy ↦ by
      rw [Metric.mem_ball, ContDiffBump.rOut_shrinking] at hy
      calc
        dist (u y) (u x) ≤ (K : ℝ) * dist y x := hLip.dist_le_mul y x
        _ ≤ (K : ℝ) * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hy.le K.coe_nonneg
        _ = (K : ℝ) / ((n : ℝ) + 1) := by ring

/-- `periodicMollify u` converges uniformly to any continuous lattice-periodic function `u`. -/
theorem tendstoUniformly_periodicMollify {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_per : IsLatticePeriodic u) (hu_cont : Continuous u) :
    TendstoUniformly (periodicMollify u) u atTop :=
  ContDiffBump.tendstoUniformly_normed_convolution (ContDiffBump.tendsto_rOut_shrinking one_pos)
    (hu_per.uniformContinuous_of_continuous hu_cont)

private lemma tendsto_finset_sum_seq {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {ι : Type*} (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Pointwise almost-everywhere convergence of gradients under `periodicMollify`. -/
theorem ae_tendsto_gradient_periodicMollify {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLip : LipschitzWith K u) :
    ∀ᵐ x ∂volume, Tendsto (fun n ↦ gradient (periodicMollify u n) x) atTop (𝓝 (gradient u x)) := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d))
  have hcoord : ∀ᵐ x ∂volume, ∀ i,
      Tendsto (fun n ↦ fderiv ℝ (periodicMollify u n) x (b i)) atTop (𝓝 (lineDeriv ℝ u x (b i))) :=
    ae_all_iff.mpr fun i ↦ hLip.ae_tendsto_fderiv_normed_convolution_apply (C := 2)
      (ContDiffBump.tendsto_rOut_shrinking one_pos)
      (Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos n).le)
      (b i)
  filter_upwards [hcoord, hLip.ae_differentiableAt (μ := volume)] with x hcx hdx
  have hsum : Tendsto (fun n ↦ ∑ i, ⟪b i, gradient (periodicMollify u n) x⟫ • b i) atTop
      (𝓝 (∑ i, ⟪b i, gradient u x⟫ • b i)) :=
    tendsto_finset_sum_seq Finset.univ fun i _ ↦ by
      have hi : Tendsto (fun n ↦ ⟪b i, gradient (periodicMollify u n) x⟫) atTop
          (𝓝 ⟪b i, gradient u x⟫) := by
        have h1 := hcx i
        rw [hdx.lineDeriv_eq_fderiv, ← toDual_gradient (𝕜 := ℝ) (f := u) (x := x),
          InnerProductSpace.toDual_apply_apply, real_inner_comm] at h1
        refine h1.congr fun n ↦ ?_
        rw [← toDual_gradient (𝕜 := ℝ) (f := periodicMollify u n) (x := x),
          InnerProductSpace.toDual_apply_apply, real_inner_comm]
      exact hi.smul_const (b i)
  rw [b.sum_repr' (gradient u x)] at hsum
  exact hsum.congr' (Eventually.of_forall fun n ↦ b.sum_repr' (gradient (periodicMollify u n) x))

/-- Pointwise almost-everywhere convergence of coordinate partial derivatives. -/
theorem ae_tendsto_partialDeriv_periodicMollify {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLip : LipschitzWith K u) (i : Fin d) :
    ∀ᵐ x ∂volume,
      Tendsto (fun n ↦ partialDeriv i (periodicMollify u n) x) atTop (𝓝 (partialDeriv i u x)) := by
  filter_upwards [ae_tendsto_gradient_periodicMollify hLip] with x hx
  simp only [EuclideanSpace.partialDeriv_eq_inner_gradient]; exact hx.inner tendsto_const_nhds

private lemma norm_gradient_le_of_lipschitz {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLip : LipschitzWith K u) (x : EuclideanSpace ℝ (Fin d)) : ‖gradient u x‖ ≤ K := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]; exact norm_fderiv_le_of_lipschitz ℝ hLip

/-- `$L^1(Q)$` gradient convergence of `periodicMollify` for Lipschitz periodic functions. -/
theorem tendsto_l1_gradient_periodicMollify {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (_hu_per : IsLatticePeriodic u) (hLip : LipschitzWith K u) :
    Tendsto (fun n ↦ ∫ x in fundamentalCube d, ‖gradient (periodicMollify u n) x - gradient u x‖)
      atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun x ↦ ‖gradient (periodicMollify u n) x - gradient u x‖)
      (volume.restrict (fundamentalCube d)) :=
    (((contDiff_periodicMollify hLip.continuous n).continuous_gradient (by simp)).measurable.sub
      (TauCeti.measurable_gradient u)).norm.aestronglyMeasurable
  have hbd (n : ℕ) : ∀ᵐ x ∂volume.restrict (fundamentalCube d),
      ‖‖gradient (periodicMollify u n) x - gradient u x‖‖ ≤ 2 * (K : ℝ) :=
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by
        linarith [norm_gradient_le_of_lipschitz (lipschitzWith_periodicMollify hLip n) x,
          norm_gradient_le_of_lipschitz hLip x])
  have hae : ∀ᵐ x ∂volume.restrict (fundamentalCube d),
      Tendsto (fun n ↦ ‖gradient (periodicMollify u n) x - gradient u x‖) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae (ae_tendsto_gradient_periodicMollify hLip)] with x hx
    simpa only [sub_self, norm_zero] using
      (hx.sub (tendsto_const_nhds : Tendsto (fun _ ↦ gradient u x) atTop (𝓝 _))).norm
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun _ ↦ 2 * (K : ℝ)) hmeas (integrableOn_const_fundamentalCube (2 * (K : ℝ))) hbd hae

/-- `$L^1(Q)$` partial-derivative convergence of `periodicMollify`. -/
theorem tendsto_l1_partialDeriv_periodicMollify {K : ℝ≥0} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_per : IsLatticePeriodic u) (hLip : LipschitzWith K u) (i : Fin d) :
    Tendsto (fun n ↦
        ∫ x in fundamentalCube d, |partialDeriv i (periodicMollify u n) x - partialDeriv i u x|)
      atTop (𝓝 0) := by
  have hle (n : ℕ) :
      ∫ x in fundamentalCube d, |partialDeriv i (periodicMollify u n) x - partialDeriv i u x| ≤
        ∫ x in fundamentalCube d, ‖gradient (periodicMollify u n) x - gradient u x‖ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
      ((integrableOn_const_fundamentalCube (2 * (K : ℝ))).mono'
        (((contDiff_periodicMollify hLip.continuous n).continuous_gradient (by simp)).measurable.sub
          (TauCeti.measurable_gradient u)).norm.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by
            linarith [norm_gradient_le_of_lipschitz (lipschitzWith_periodicMollify hLip n) x,
              norm_gradient_le_of_lipschitz hLip x])))
      (Eventually.of_forall fun x ↦ by
        dsimp only; rw [EuclideanSpace.partialDeriv_eq_inner_gradient,
          EuclideanSpace.partialDeriv_eq_inner_gradient, ← inner_sub_left]
        exact (abs_real_inner_le_norm _ _).trans_eq (by simp [PiLp.norm_single]))
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hle
    (tendsto_l1_gradient_periodicMollify hu_per hLip)

/-- **Periodic integration by parts (zero mean derivative)** on `fundamentalCube d`. -/
theorem integral_partialDeriv_fundamentalCube_eq_zero {K : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_per : IsLatticePeriodic u)
    (hLip : LipschitzWith K u) (i : Fin d) :
    ∫ x in fundamentalCube d, partialDeriv i u x = 0 := by
  have hbd (n : ℕ) : |∫ x in fundamentalCube d, partialDeriv i u x| ≤
      ∫ x in fundamentalCube d, |partialDeriv i (periodicMollify u n) x - partialDeriv i u x| := by
    have hzero : ∫ x in fundamentalCube d, partialDeriv i (periodicMollify u n) x = 0 :=
      integral_partialDeriv_fundamentalCube_eq_zero_of_contDiff
        ((contDiff_periodicMollify hLip.continuous n).of_le (by simp)) (hu_per.periodicMollify n) i
    calc
      |∫ x in fundamentalCube d, partialDeriv i u x|
        = |∫ x in fundamentalCube d,
            (partialDeriv i (periodicMollify u n) x - partialDeriv i u x)| := by
          rw [integral_sub (integrableOn_partialDeriv_fundamentalCube
            (lipschitzWith_periodicMollify hLip n) i)
            (integrableOn_partialDeriv_fundamentalCube hLip i), hzero, zero_sub, abs_neg]
      _ ≤ ∫ x in fundamentalCube d, |partialDeriv i (periodicMollify u n) x - partialDeriv i u x| :=
          abs_integral_le_integral_abs
  exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_l1_partialDeriv_periodicMollify hu_per hLip i) hbd) (abs_nonneg _))

private lemma integrableOn_mul_partialDeriv {Ku : ℝ≥0} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_lip : LipschitzWith Ku u) (hv_cont : Continuous v) {Mv : ℝ} (hMv : ∀ x, |v x| ≤ Mv)
    (i : Fin d) : IntegrableOn (fun x ↦ partialDeriv i u x * v x) (fundamentalCube d) volume :=
  (integrableOn_const_fundamentalCube ((Ku : ℝ) * Mv)).mono'
    ((measurable_fderiv_apply_const ℝ u (EuclideanSpace.single i 1)).aestronglyMeasurable.mul
      hv_cont.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul
        (EuclideanSpace.abs_partialDeriv_le_of_lipschitz i hu_lip x) (hMv x) (abs_nonneg _)
        (by positivity))

/-- **Periodic integration by parts** on `fundamentalCube d` for Lipschitz periodic functions. -/
theorem integral_mul_partialDeriv_fundamentalCube_eq_neg {Ku Kv : ℝ≥0}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu_per : IsLatticePeriodic u)
    (hv_per : IsLatticePeriodic v) (hu_lip : LipschitzWith Ku u)
    (hv_lip : LipschitzWith Kv v) (i : Fin d) :
    ∫ x in fundamentalCube d, u x * partialDeriv i v x =
      -∫ x in fundamentalCube d, partialDeriv i u x * v x := by
  obtain ⟨Mu, _, hMu⟩ := hu_per.exists_abs_le hu_lip.continuous
  obtain ⟨Mv, _, hMv⟩ := hv_per.exists_abs_le hv_lip.continuous
  have huv_lip : LipschitzWith (Real.toNNReal (Mu * Kv + Mv * Ku)) (fun x ↦ u x * v x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      have h1 : |u x - u y| ≤ (Ku : ℝ) * dist x y := by
        simpa [Real.dist_eq] using hu_lip.dist_le_mul x y
      have h2 : |v x - v y| ≤ (Kv : ℝ) * dist x y := by
        simpa [Real.dist_eq] using hv_lip.dist_le_mul x y
      calc
        |u x * v x - u y * v y| = |u x * (v x - v y) + (u x - u y) * v y| := by congr 1; ring
        _ ≤ |u x| * |v x - v y| + |u x - u y| * |v y| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ Mu * ((Kv : ℝ) * dist x y) + ((Ku : ℝ) * dist x y) * Mv := by
            gcongr; exacts [hMu x, hMv y]
        _ = (Mu * Kv + Mv * Ku) * dist x y := by ring
  have hzero := integral_partialDeriv_fundamentalCube_eq_zero (hu_per.mul hv_per) huv_lip i
  have hae : (fun x ↦ partialDeriv i (fun y ↦ u y * v y) x) =ᵐ[volume.restrict (fundamentalCube d)]
      fun x ↦ partialDeriv i u x * v x + u x * partialDeriv i v x := by
    filter_upwards [ae_restrict_of_ae (hu_lip.ae_differentiableAt (μ := volume)),
      ae_restrict_of_ae (hv_lip.ae_differentiableAt (μ := volume))] with x hux hvx
    exact EuclideanSpace.partialDeriv_mul i hux hvx
  have h1 := integrableOn_mul_partialDeriv hu_lip hv_lip.continuous hMv i
  have h2 : IntegrableOn (fun x ↦ u x * partialDeriv i v x) (fundamentalCube d) volume := by
    simpa only [mul_comm] using integrableOn_mul_partialDeriv hv_lip hu_lip.continuous hMu i
  rw [integral_congr_ae hae, integral_add h1 h2] at hzero; linarith

/-- **Hessian $L^1(Q)$ bound for $C^2$ periodic semiconcave functions.** -/
theorem integral_abs_hessian_periodicMollify_le {C : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_cd : ContDiff ℝ 2 v) (hv : IsPeriodicSemiConcaveDiff C v) (i j : Fin d) :
    ∫ x in fundamentalCube d,
      |fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1)| ≤ 2 * max C 0 := by
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (M / 2) * ‖x‖ ^ 2 - v x
  have heqF : F = (fun y ↦ M / 2 * ‖y‖ ^ 2 + 0) - v := funext fun y ↦ by simp [F]
  have hF_conv : ConvexOn ℝ Set.univ F :=
    ((isPeriodicSemiConcaveDiff_iff_convexOn hv_cd.continuous).mp (hv.mono (le_max_left C 0))).2
  have hv_cd1 : ContDiff ℝ 1 (∇ v) := hv_cd.gradient_right (m := 1) (by norm_num)
  let A : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun x ↦ M • ContinuousLinearMap.id ℝ _ - fderiv ℝ (∇ v) x
  have hpos : ∀ x, (A x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsPositive :=
    fun x ↦ hF_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem
      (Eventually.of_forall fun y ↦ by
        change DifferentiableAt ℝ F y
        rw [heqF]; exact (TauCeti.hasGradientAt_mul_norm_sq_add M 0 y).differentiableAt.sub
          (hv_cd.differentiable (by simp) y))
      (by have heq : ∇ F = fun y ↦ M • y - ∇ v y := funext fun y ↦ by
            rw [heqF, TauCeti.gradient_sub (TauCeti.hasGradientAt_mul_norm_sq_add M 0
              y).differentiableAt (hv_cd.differentiable (by simp) y),
              TauCeti.gradient_mul_norm_sq_add]
          rw [heq]; exact ((hasFDerivAt_id x).const_smul M).sub
            (hv_cd1.differentiable one_ne_zero x).hasFDerivAt)
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ EuclideanSpace.single k 1
  let D2 : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun k l x ↦
    fderiv ℝ (fun y ↦ fderiv ℝ v y (e k)) x (e l)
  have hcomp (k : Fin d) : (fun y ↦ fderiv ℝ v y (e k)) = (innerSL ℝ (e k)) ∘ (∇ v) :=
    funext fun y ↦ by
      simp only [Function.comp_apply, innerSL_apply_apply]
      rw [← toDual_gradient (𝕜 := ℝ) (f := v) (x := y), InnerProductSpace.toDual_apply_apply,
        real_inner_comm]
  have hD2_eq (k l : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
      D2 k l x = ⟪e k, fderiv ℝ (∇ v) x (e l)⟫ := by
    change fderiv ℝ (fun y ↦ fderiv ℝ v y (e k)) x (e l) = _
    rw [hcomp k, ((innerSL ℝ (e k)).hasFDerivAt.comp x
      (hv_cd1.differentiable one_ne_zero x).hasFDerivAt).fderiv]; rfl
  have hD2_cont (k l : Fin d) : Continuous (D2 k l) := by
    rw [show D2 k l = fun x ↦ ⟪e k, fderiv ℝ (∇ v) x (e l)⟫ from funext (hD2_eq k l)]
    exact continuous_const.inner ((hv_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hA_entry (k l : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
      ⟪e k, A x (e l)⟫ = M * ⟪e k, e l⟫ - D2 k l x := by
    simp only [A, _root_.sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right,
      real_inner_smul_right, hD2_eq k l x]
  have hdiag_int (k : Fin d) : ∫ x in fundamentalCube d, D2 k k x = 0 :=
    integral_partialDeriv_fundamentalCube_eq_zero_of_contDiff
      (by rw [show partialDeriv k v = (innerSL ℝ (e k)) ∘ (∇ v) from hcomp k]
          exact (innerSL ℝ (e k)).contDiff.comp hv_cd1) (hv.1.partialDeriv k) k
  have hA_eq (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ⟪e k, A x (e k)⟫ = M - D2 k k x := by
    rw [hA_entry, show ⟪e k, e k⟫ = 1 by simp [e]]; ring
  have hA_diag_int (k : Fin d) : ∫ x in fundamentalCube d, ⟪e k, A x (e k)⟫ = M := by
    simp_rw [hA_eq]
    rw [integral_sub (integrableOn_const_fundamentalCube M)
      (integrableOn_fundamentalCube_of_continuous (hD2_cont k k)), hdiag_int, sub_zero,
      setIntegral_const, Measure.real_def, volume_fundamentalCube, ENNReal.toReal_one, one_smul]
  have hA_int (k : Fin d) : IntegrableOn (fun x ↦ ⟪e k, A x (e k)⟫) (fundamentalCube d) volume := by
    simp_rw [hA_eq]; exact (integrableOn_const_fundamentalCube M).sub
      (integrableOn_fundamentalCube_of_continuous (hD2_cont k k))
  by_cases hij : i = j
  · subst hij
    calc
      ∫ x in fundamentalCube d, |D2 i i x|
        ≤ ∫ x in fundamentalCube d, (M + ⟪e i, A x (e i)⟫) :=
          integral_mono (integrableOn_fundamentalCube_of_continuous (hD2_cont i i)).abs
            ((integrableOn_const_fundamentalCube M).add (hA_int i)) fun x ↦ by
            have hAi : 0 ≤ ⟪e i, A x (e i)⟫ := (hpos x).inner_nonneg_right (e i)
            rw [show D2 i i x = M - ⟪e i, A x (e i)⟫ by linarith [hA_eq i x]]
            exact (abs_sub M _).trans_eq (by rw [abs_of_nonneg hM, abs_of_nonneg hAi])
      _ = 2 * M := by
          rw [integral_add (integrableOn_const_fundamentalCube M) (hA_int i), setIntegral_const,
            Measure.real_def, volume_fundamentalCube, ENNReal.toReal_one, one_smul, hA_diag_int]
          ring
  · have h_ort : ⟪e i, e j⟫ = 0 := by simp [e, EuclideanSpace.inner_single_left, hij]
    calc
      ∫ x in fundamentalCube d, |D2 i j x|
        ≤ ∫ x in fundamentalCube d, (⟪e i, A x (e i)⟫ + ⟪e j, A x (e j)⟫) / 2 :=
          integral_mono (integrableOn_fundamentalCube_of_continuous (hD2_cont i j)).abs
            (((hA_int i).add (hA_int j)).div_const 2) fun x ↦ by
            have h1 := (hpos x).two_mul_re_inner_le (e i) (e j)
            have h2 := (hpos x).two_mul_re_inner_le (e i) (-e j)
            simp only [RCLike.re_to_real, ContinuousLinearMap.coe_coe, map_neg,
              inner_neg_right, inner_neg_left, neg_neg] at h1 h2
            have heq : D2 i j x = -⟪e i, A x (e j)⟫ := by
              have := hA_entry i j x; rw [h_ort, mul_zero, zero_sub] at this; linarith
            rw [heq, abs_neg, abs_le]; exact ⟨by linarith, by linarith⟩
      _ = M := by
          rw [integral_div, integral_add (hA_int i) (hA_int j), hA_diag_int, hA_diag_int]; ring
      _ ≤ 2 * M := by linarith

private lemma opNorm_fderiv_le_sum_single (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ j : Fin d, |L (EuclideanSpace.single j 1)| := by
  refine opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun w ↦ ?_
  conv_lhs => rw [show w = ∑ j : Fin d, (w j) • EuclideanSpace.single j (1 : ℝ) from by
    ext k; simp [EuclideanSpace.single, Pi.single_apply]]
  rw [_root_.map_sum, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, abs_mul, mul_comm (|L _|)]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w j) (abs_nonneg _)

/-- **BV Hessian bound.** Each `partialDeriv i u` of a continuous `IsPeriodicSemiConcaveDiff C u`
function has total variation at most `2 * d * max C 0` on `interior (fundamentalCube d)`. -/
theorem totalVariationOn_partialDeriv_le_of_isPeriodicSemiConcaveDiff {C : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : Continuous u)
    (hu : IsPeriodicSemiConcaveDiff C u) (i : Fin d) :
    TauCeti.totalVariationOn volume ⟨interior (fundamentalCube d), isOpen_interior⟩
        (partialDeriv i u) ≤ ENNReal.ofReal (2 * (d : ℝ) * max C 0) := by
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨interior (fundamentalCube d), isOpen_interior⟩
  have hLip := lipschitzWith_of_isPeriodicSemiConcaveDiff hu_cont hu
  have hm_bd (n : ℕ) : TauCeti.totalVariationOn volume Ω
      (partialDeriv i (periodicMollify u n)) ≤ ENNReal.ofReal (2 * (d : ℝ) * max C 0) := by
    have hv_cd2 : ContDiff ℝ 2 (periodicMollify u n) :=
      (contDiff_periodicMollify hu_cont n).of_le (WithTop.coe_le_coe.mpr le_top)
    have hv_cd1 : ContDiff ℝ 1 (partialDeriv i (periodicMollify u n)) :=
      (hv_cd2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    rw [hv_cd1.locallyLipschitz.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv]
    have hint_le (j : Fin d) : ∫⁻ x in fundamentalCube d, ENNReal.ofReal
        |fderiv ℝ (partialDeriv i (periodicMollify u n)) x (EuclideanSpace.single j 1)| ≤
          ENNReal.ofReal (2 * max C 0) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_fundamentalCube_of_continuous
        ((hv_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (integral_abs_hessian_periodicMollify_le hv_cd2 (hu.periodicMollify hu_cont n) i j)
    calc
      ∫⁻ x in Ω, ‖fderiv ℝ (partialDeriv i (periodicMollify u n)) x‖ₑ
        ≤ ∫⁻ x in fundamentalCube d, ‖fderiv ℝ (partialDeriv i (periodicMollify u n)) x‖ₑ :=
          lintegral_mono_set interior_subset
      _ ≤ ∫⁻ x in fundamentalCube d, ∑ j : Fin d, ENNReal.ofReal
            |fderiv ℝ (partialDeriv i (periodicMollify u n)) x (EuclideanSpace.single j 1)| :=
          setLIntegral_mono' measurableSet_fundamentalCube fun x _ ↦ by
            rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
              ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
            exact ENNReal.ofReal_le_ofReal (opNorm_fderiv_le_sum_single _)
      _ = ∑ j : Fin d, ∫⁻ x in fundamentalCube d, ENNReal.ofReal
            |fderiv ℝ (partialDeriv i (periodicMollify u n)) x (EuclideanSpace.single j 1)| :=
          lintegral_finsetSum _ fun j _ ↦ (((hv_cd1.continuous_fderiv one_ne_zero).clm_apply
            continuous_const).abs.measurable.ennreal_ofReal)
      _ ≤ ∑ _j : Fin d, ENNReal.ofReal (2 * max C 0) := Finset.sum_le_sum fun j _ ↦ hint_le j
      _ = ENNReal.ofReal (2 * (d : ℝ) * max C 0) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]; congr 1; ring
  have hloc_n (n : ℕ) : LocallyIntegrableOn (partialDeriv i (periodicMollify u n)) Ω volume :=
    ((((contDiff_periodicMollify hu_cont n).continuous_fderiv (by simp)).clm_apply
      continuous_const).locallyIntegrable).locallyIntegrableOn _
  refine (TauCeti.totalVariationOn_le_liminf (Eventually.of_forall hloc_n)
    ((integrableOn_partialDeriv_fundamentalCube hLip i).mono_set
      interior_subset).locallyIntegrableOn fun K _ hKΩ ↦ ?_).trans
      (liminf_le_of_frequently_le' (f := atTop) (Eventually.of_forall hm_bd).frequently)
  have hK_le (n : ℕ) :
      ∫⁻ x in K, ‖partialDeriv i (periodicMollify u n) x - partialDeriv i u x‖ₑ ≤
        ENNReal.ofReal (∫ x in fundamentalCube d,
          |partialDeriv i (periodicMollify u n) x - partialDeriv i u x|) := by
    have hint_n : IntegrableOn
        (fun x ↦ |partialDeriv i (periodicMollify u n) x - partialDeriv i u x|)
        (fundamentalCube d) volume :=
      ((integrableOn_partialDeriv_fundamentalCube (lipschitzWith_periodicMollify hLip n) i).sub
        (integrableOn_partialDeriv_fundamentalCube hLip i)).abs
    rw [ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine (lintegral_mono_set (hKΩ.trans interior_subset)).trans_eq ?_
    congr 1 with x; exact Real.eNorm_eq_ofReal_abs _
  have h0 : (fun _ : ℕ ↦ (0 : ℝ≥0∞)) ≤ fun n ↦
      ∫⁻ x in K, ‖partialDeriv i (periodicMollify u n) x - partialDeriv i u x‖ₑ :=
    fun _ ↦ bot_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_l1_partialDeriv_periodicMollify hu.1 hLip i)) h0 hK_le

/-- Each partial derivative of a continuous `IsPeriodicSemiConcaveDiff C u` function belongs to
`TauCeti.MemBV volume ⟨interior (fundamentalCube d), isOpen_interior⟩`. -/
theorem memBV_partialDeriv_of_isPeriodicSemiConcaveDiff {C : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : Continuous u)
    (hu : IsPeriodicSemiConcaveDiff C u) (i : Fin d) :
    TauCeti.MemBV volume ⟨interior (fundamentalCube d), isOpen_interior⟩ (partialDeriv i u) :=
  TauCeti.memBV_iff.mpr
    ⟨(integrableOn_partialDeriv_fundamentalCube
      (lipschitzWith_of_isPeriodicSemiConcaveDiff hu_cont hu) i).mono_set interior_subset,
    (totalVariationOn_partialDeriv_le_of_isPeriodicSemiConcaveDiff hu_cont hu i).trans_lt
      ENNReal.ofReal_lt_top⟩

/-- Each partial derivative of an `IsPeriodicSemiConcaveInterp C u` function belongs to
`TauCeti.MemBV volume ⟨interior (fundamentalCube d), isOpen_interior⟩`. -/
theorem memBV_partialDeriv_of_isPeriodicSemiConcaveInterp {C : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsPeriodicSemiConcaveInterp C u) (i : Fin d) :
    TauCeti.MemBV volume ⟨interior (fundamentalCube d), isOpen_interior⟩ (partialDeriv i u) :=
  have hu_cont := continuous_of_isPeriodicSemiConcaveInterp hu
  memBV_partialDeriv_of_isPeriodicSemiConcaveDiff hu_cont
    ((isPeriodicSemiConcaveInterp_iff_diff hu_cont).mp hu) i

end MollificationAndBV

/-! ### Periodic finite-difference gradient bounds -/

section FiniteDifferences

variable {d : ℕ}

/-- Forward coordinate finite difference `(v (x + h • e_i) - v x) / h`. -/
def coordFwdDiff (i : Fin d) (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (v (x + h • EuclideanSpace.single i 1) - v x) / h

lemma coordFwdDiff_def (i : Fin d) (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordFwdDiff i h v = fun x ↦ (v (x + h • EuclideanSpace.single i 1) - v x) / h := rfl

@[simp, grind =] lemma coordFwdDiff_apply (i : Fin d) (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordFwdDiff i h v x = (v (x + h • EuclideanSpace.single i 1) - v x) / h := rfl

/-- Backward coordinate finite difference `(v x - v (x - h • e_i)) / h`. -/
def coordBwdDiff (i : Fin d) (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (v x - v (x - h • EuclideanSpace.single i 1)) / h

lemma coordBwdDiff_def (i : Fin d) (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordBwdDiff i h v = fun x ↦ (v x - v (x - h • EuclideanSpace.single i 1)) / h := rfl

@[simp, grind =] lemma coordBwdDiff_apply (i : Fin d) (h : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordBwdDiff i h v x = (v x - v (x - h • EuclideanSpace.single i 1)) / h := rfl

lemma IsLatticePeriodic.fwdDiff (i : Fin d) (h : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IsLatticePeriodic v) : IsLatticePeriodic (coordFwdDiff i h v) := fun x k ↦ by
  simp only [coordFwdDiff_apply, intShift_def]
  rw [add_right_comm, ← intShift_def, hv _ k, ← intShift_def, hv x k]

lemma IsLatticePeriodic.bwdDiff (i : Fin d) (h : ℝ) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IsLatticePeriodic v) : IsLatticePeriodic (coordBwdDiff i h v) := fun x k ↦ by
  simp only [coordBwdDiff_apply, intShift_def]
  rw [add_sub_right_comm, ← intShift_def, hv x k, ← intShift_def, hv _ k]

private lemma abs_fwdDiff_le_of_lipschitz {K : ℝ≥0} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLip : LipschitzWith K v) {h : ℝ} (hh : 0 < h) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : |coordFwdDiff i h v x| ≤ K := by
  rw [coordFwdDiff_apply, abs_div, abs_of_pos hh]
  have hd := hLip.dist_le_mul (x + h • EuclideanSpace.single i 1) x
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh.le,
    PiLp.norm_single, norm_one, mul_one] at hd
  exact (div_le_iff₀ hh).mpr hd

private lemma lipschitzWith_fwdDiff {K : ℝ≥0} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hLip : LipschitzWith K v) {h : ℝ} (hh : 0 < h) (i : Fin d) :
    LipschitzWith (Real.toNNReal (2 * (K : ℝ) / h)) (coordFwdDiff i h v) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), coordFwdDiff_apply, coordFwdDiff_apply,
    show (v (x + h • EuclideanSpace.single i 1) - v x) / h -
      (v (y + h • EuclideanSpace.single i 1) - v y) / h =
      ((v (x + h • EuclideanSpace.single i 1) - v (y + h • EuclideanSpace.single i 1)) -
        (v x - v y)) / h by ring, abs_div, abs_of_pos hh]
  have h1 : |v (x + h • EuclideanSpace.single i 1) - v (y + h • EuclideanSpace.single i 1)| ≤
      (K : ℝ) * dist x y := by
    simpa [Real.dist_eq] using (hLip.dist_le_mul (x + h • EuclideanSpace.single i 1)
      (y + h • EuclideanSpace.single i 1)).trans_eq (by rw [dist_add_right])
  have h2 : |v x - v y| ≤ (K : ℝ) * dist x y := by simpa [Real.dist_eq] using hLip.dist_le_mul x y
  have htri : |v (x + h • EuclideanSpace.single i 1) - v (y + h • EuclideanSpace.single i 1) +
      -(v x - v y)| ≤ 2 * (K : ℝ) * dist x y :=
    (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  rw [sub_eq_add_neg _ (v x - v y)]
  exact (div_le_div_of_nonneg_right htri hh.le).trans_eq (div_mul_eq_mul_div _ _ _).symm

private lemma partialDeriv_fwdDiff_eq {j i : Fin d} {h : ℝ} {v : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : DifferentiableAt ℝ v x)
    (hx_sh : DifferentiableAt ℝ v (x + h • EuclideanSpace.single i 1)) :
    partialDeriv j (coordFwdDiff i h v) x =
      (partialDeriv j v (x + h • EuclideanSpace.single i 1) - partialDeriv j v x) / h := by
  let ei := EuclideanSpace.single i (1 : ℝ)
  have h1 : DifferentiableAt ℝ (fun y ↦ v (y + h • ei)) x :=
    hx_sh.comp x (differentiableAt_id.fun_add (differentiableAt_const (h • ei)))
  have hsub := EuclideanSpace.partialDeriv_sub j h1 hx
  rw [EuclideanSpace.partialDeriv_comp_add_right] at hsub
  change partialDeriv j (fun y ↦ (v (y + h • ei) - v y) / h) x = _
  simp_rw [div_eq_inv_mul]; rw [EuclideanSpace.partialDeriv_const_mul, hsub, mul_comm]

private lemma isPeriodicSemiConcaveDiff_comp_neg {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsPeriodicSemiConcaveDiff C u) : IsPeriodicSemiConcaveDiff C (fun x ↦ u (-x)) := by
  refine ⟨fun x k ↦ ?_, fun x y ↦ ?_⟩
  · have hns : -intShift k x = intShift (-k) (-x) := by ext j; simp [intShift_apply]; ring
    dsimp only; rw [hns]; exact hu.1 (-x) (-k)
  · simpa only [neg_add, sub_eq_add_neg, neg_neg, norm_neg, add_comm] using hu.2 (-x) (-y)

private lemma integral_cube_interval_shift_le {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) (hg_per : IsLatticePeriodic g) {B : ℝ}
    (hg_int : ∫ x in fundamentalCube d, |g x| ≤ B) {h : ℝ} (hh : 0 < h) (i : Fin d) :
    IntegrableOn (fun x ↦ ∫ s in (0 : ℝ)..h, |g (x + s • EuclideanSpace.single i 1)|)
        (fundamentalCube d) volume ∧
      ∫ x in fundamentalCube d, ∫ s in (0 : ℝ)..h, |g (x + s • EuclideanSpace.single i 1)| ≤
        B * h := by
  let Φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    |g (p.2 + p.1 • EuclideanSpace.single i 1)|
  have hΦ_int : IntegrableOn Φ (MeasureTheory.periodicCylinder d 0 h) volume :=
    ((hg_cont.comp (continuous_snd.add (continuous_fst.smul
      continuous_const))).abs.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (MeasureTheory.isCompact_unitCube d))).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hΦ_prod : Integrable Φ
      ((volume.restrict (Ioo (0 : ℝ) h)).prod (volume.restrict (MeasureTheory.unitCube d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hΦ_int
  refine ⟨by
    rw [IntegrableOn, volume_restrict_fundamentalCube_eq_unitCube]
    exact hΦ_prod.integral_prod_right.congr (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [intervalIntegral.integral_of_le hh.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]), ?_⟩
  rw [volume_restrict_fundamentalCube_eq_unitCube,
    ← MeasureTheory.integral_periodicCylinder_eq_integral_intervalIntegral hh.le hΦ_int,
    MeasureTheory.integral_periodicCylinder_eq_intervalIntegral hh.le hΦ_int]
  have hcongr : (fun s ↦ ∫ x in MeasureTheory.unitCube d, Φ (s, x)) =
      fun _ ↦ ∫ x in fundamentalCube d, |g x| := funext fun s ↦ by
    rw [← volume_restrict_fundamentalCube_eq_unitCube]
    exact integral_comp_add_fundamentalCube (isLatticePeriodic_abs hg_per)
      (s • EuclideanSpace.single i 1)
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hg_int hh.le

private lemma partialDeriv_sub_eq_intervalIntegral {k i : Fin d}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cd : ContDiff ℝ 2 v)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    partialDeriv k v (x + t • EuclideanSpace.single i 1) - partialDeriv k v x =
      ∫ s in (0 : ℝ)..t,
        fderiv ℝ (partialDeriv k v) (x + s • EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) := by
  have hcd1 : ContDiff ℝ 1 (partialDeriv k v) :=
    (hv_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcont : Continuous (fun s : ℝ ↦ fderiv ℝ (partialDeriv k v)
      (x + s • EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) :=
    ((hcd1.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  simpa only [zero_smul, add_zero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_line (x := x) (v := EuclideanSpace.single i 1) (t := s)
      (hcd1.differentiable one_ne_zero _)) (hcont.intervalIntegrable 0 t)).symm

private lemma integral_abs_fwdDiff_sub_partialDeriv_le_of_contDiff {C : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cd : ContDiff ℝ 2 v)
    (hv : IsPeriodicSemiConcaveDiff C v) {h : ℝ} (hh : 0 < h) (i : Fin d) :
    ∫ x in fundamentalCube d, |coordFwdDiff i h v x - partialDeriv i v x| ≤ 2 * max C 0 * h := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let D2 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ fderiv ℝ (partialDeriv i v) y e
  have hv_cd1 : ContDiff ℝ 1 (partialDeriv i v) :=
    ((hv_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  have hD2_cont : Continuous D2 :=
    (hv_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpt : ∀ x, |coordFwdDiff i h v x - partialDeriv i v x| ≤
      ∫ s in (0 : ℝ)..h, |D2 (x + s • e)| := fun x ↦ by
    have hint_t : IntervalIntegrable (fun t : ℝ ↦ partialDeriv i v (x + t • e)) volume 0 h :=
      (hv_cd1.continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const))).intervalIntegrable 0 h
    have hftc1 : v (x + h • e) - v x = ∫ t in (0 : ℝ)..h, partialDeriv i v (x + t • e) := by
      simpa only [zero_smul, add_zero, EuclideanSpace.partialDeriv_apply] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ hasDerivAt_line (x := x) (v := e) (t := t) (hv_cd.differentiable (by simp) _))
          hint_t).symm
    have hconst_int : partialDeriv i v x = (∫ _t in (0 : ℝ)..h, partialDeriv i v x) / h := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ hh.ne']
    have hdiff_eq : coordFwdDiff i h v x - partialDeriv i v x =
        (∫ t in (0 : ℝ)..h, (partialDeriv i v (x + t • e) - partialDeriv i v x)) / h := by
      rw [coordFwdDiff_apply, hftc1]; conv_lhs => rhs; rw [hconst_int]
      rw [← sub_div, intervalIntegral.integral_sub hint_t intervalIntegrable_const]
    have hmono : ∫ t in (0 : ℝ)..h, |partialDeriv i v (x + t • e) - partialDeriv i v x| ≤
        ∫ _t in (0 : ℝ)..h, (∫ s in (0 : ℝ)..h, |D2 (x + s • e)|) :=
      intervalIntegral.integral_mono_on hh.le
        (((hv_cd1.continuous.comp (continuous_const.add
          (continuous_id.smul continuous_const))).sub continuous_const).abs.intervalIntegrable 0 h)
        intervalIntegrable_const fun t ht ↦ by
          rw [partialDeriv_sub_eq_intervalIntegral hv_cd x t]
          exact (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
            (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
              (Eventually.of_forall fun _ ↦ abs_nonneg _)
              ((hD2_cont.abs.comp (continuous_const.add
                (continuous_id.smul continuous_const))).intervalIntegrable 0 h))
    rw [hdiff_eq, abs_div, abs_of_pos hh]
    refine ((div_le_div_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs hh.le)
      hh.le).trans (div_le_div_of_nonneg_right hmono hh.le)).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ hh.ne']
  have hshift := integral_cube_interval_shift_le hD2_cont ((hv.1.partialDeriv i).partialDeriv i)
    (integral_abs_hessian_periodicMollify_le hv_cd hv i i) hh i
  exact (integral_mono (integrableOn_fundamentalCube_of_continuous
    ((((hv_cd.continuous.comp (continuous_id.add continuous_const)).sub
      hv_cd.continuous).div_const h).sub hv_cd1.continuous).abs) hshift.1 hpt).trans hshift.2

/-- **Forward finite-difference $L^1$ gradient approximation error.** -/
theorem integral_abs_fwdDiff_sub_partialDeriv_le {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : Continuous u) (hu : IsPeriodicSemiConcaveDiff C u) {h : ℝ} (hh : 0 < h)
    (i : Fin d) :
    ∫ x in fundamentalCube d, |coordFwdDiff i h u x - partialDeriv i u x| ≤ 2 * max C 0 * h := by
  let K : ℝ≥0 := Real.toNNReal (Real.sqrt d * (max C 0 / 2))
  have hLip : LipschitzWith K u := lipschitzWith_of_isPeriodicSemiConcaveDiff hu_cont hu
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun x ↦ |coordFwdDiff i h (periodicMollify u n) x - partialDeriv i (periodicMollify u n) x|)
      (volume.restrict (fundamentalCube d)) := by
    have hv_cd := contDiff_periodicMollify hu_cont n
    have hv_cd2 : ContDiff ℝ 2 (periodicMollify u n) :=
      hv_cd.of_le (WithTop.coe_le_coe.mpr le_top)
    have hv_cd1 : ContDiff ℝ 1 (partialDeriv i (periodicMollify u n)) :=
      (hv_cd2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact ((((hv_cd.continuous.comp (continuous_id.add continuous_const)).sub
      hv_cd.continuous).div_const h).sub hv_cd1.continuous).abs.aestronglyMeasurable
  have hbd (n : ℕ) : ∀ᵐ x ∂volume.restrict (fundamentalCube d),
      ‖|coordFwdDiff i h (periodicMollify u n) x - partialDeriv i (periodicMollify u n) x|‖ ≤
        2 * (K : ℝ) :=
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (by
        linarith [abs_fwdDiff_le_of_lipschitz (lipschitzWith_periodicMollify hLip n) hh i x,
          EuclideanSpace.abs_partialDeriv_le_of_lipschitz i
            (lipschitzWith_periodicMollify hLip n) x])
  have hae : ∀ᵐ x ∂volume.restrict (fundamentalCube d),
      Tendsto (fun n ↦ |coordFwdDiff i h (periodicMollify u n) x -
          partialDeriv i (periodicMollify u n) x|) atTop
        (𝓝 |coordFwdDiff i h u x - partialDeriv i u x|) := by
    filter_upwards [ae_restrict_of_ae (ae_tendsto_partialDeriv_periodicMollify hLip i)] with x hx
    exact ((((tendstoUniformly_periodicMollify hu.1 hu_cont).tendsto_at
      (x + h • EuclideanSpace.single i 1)).sub
      ((tendstoUniformly_periodicMollify hu.1 hu_cont).tendsto_at x)).div_const h |>.sub hx).abs
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * (K : ℝ)) hmeas
    (integrableOn_const_fundamentalCube (2 * (K : ℝ))) hbd hae) (Eventually.of_forall fun n ↦
    integral_abs_fwdDiff_sub_partialDeriv_le_of_contDiff
      ((contDiff_periodicMollify hu_cont n).of_le (by simp)) (hu.periodicMollify hu_cont n) hh i)

/-- **Backward finite-difference $L^1$ gradient approximation error.** -/
theorem integral_abs_bwdDiff_sub_partialDeriv_le {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : Continuous u) (hu : IsPeriodicSemiConcaveDiff C u) {h : ℝ} (hh : 0 < h)
    (i : Fin d) :
    ∫ x in fundamentalCube d, |coordBwdDiff i h u x - partialDeriv i u x| ≤ 2 * max C 0 * h := by
  have heq : ∫ x in fundamentalCube d, |coordBwdDiff i h u x - partialDeriv i u x| =
      ∫ x in fundamentalCube d,
        |coordFwdDiff i h (fun y ↦ u (-y)) x - partialDeriv i (fun y ↦ u (-y)) x| := by
    rw [← integral_comp_neg_fundamentalCube
      (isLatticePeriodic_abs ((hu.1.bwdDiff i h).sub (hu.1.partialDeriv i)))]
    congr 1 with x
    have hf : coordFwdDiff i h (fun y ↦ u (-y)) x = -coordBwdDiff i h u (-x) := by
      simp only [coordFwdDiff_apply, coordBwdDiff_apply, neg_add, sub_eq_add_neg]; ring
    rw [hf, EuclideanSpace.partialDeriv_comp_neg,
      show -coordBwdDiff i h u (-x) - -partialDeriv i u (-x) =
        -(coordBwdDiff i h u (-x) - partialDeriv i u (-x)) by ring, abs_neg]
  rw [heq]; exact integral_abs_fwdDiff_sub_partialDeriv_le (hu_cont.comp continuous_neg)
    (isPeriodicSemiConcaveDiff_comp_neg hu) hh i

private lemma integral_abs_partialDeriv_fwdDiff_le_of_contDiff {C : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cd : ContDiff ℝ 2 v)
    (hv : IsPeriodicSemiConcaveDiff C v) {h : ℝ} (hh : 0 < h) (i j : Fin d) :
    ∫ x in fundamentalCube d, |partialDeriv j (coordFwdDiff i h v) x| ≤ 2 * max C 0 := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let D2 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ fderiv ℝ (partialDeriv j v) y ei
  have hv_cd1 : ContDiff ℝ 1 (partialDeriv j v) :=
    ((hv_cd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  have hD2_cont : Continuous D2 :=
    (hv_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpt : ∀ x, |partialDeriv j (coordFwdDiff i h v) x| ≤
      (∫ t in (0 : ℝ)..h, |D2 (x + t • ei)|) / h := fun x ↦ by
    rw [partialDeriv_fwdDiff_eq (hv_cd.differentiable (by simp) x)
      (hv_cd.differentiable (by simp) _), partialDeriv_sub_eq_intervalIntegral hv_cd x h,
      abs_div, abs_of_pos hh]
    exact div_le_div_of_nonneg_right (intervalIntegral.abs_integral_le_integral_abs hh.le) hh.le
  have hshift := integral_cube_interval_shift_le hD2_cont ((hv.1.partialDeriv j).partialDeriv i)
    (integral_abs_hessian_periodicMollify_le hv_cd hv j i) hh i
  have hfd_cd : ContDiff ℝ 1 (coordFwdDiff i h v) :=
    (((hv_cd.of_le (by simp)).comp (contDiff_id.add contDiff_const)).sub
      (hv_cd.of_le (by simp))).div_const h
  calc
    ∫ x in fundamentalCube d, |partialDeriv j (coordFwdDiff i h v) x|
      ≤ ∫ x in fundamentalCube d, (∫ t in (0 : ℝ)..h, |D2 (x + t • ei)|) / h :=
        integral_mono (integrableOn_fundamentalCube_of_continuous
          ((hfd_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs)
          (hshift.1.div_const h) hpt
    _ = (∫ x in fundamentalCube d, ∫ t in (0 : ℝ)..h, |D2 (x + t • ei)|) / h := integral_div _ _
    _ ≤ (2 * max C 0 * h) / h := div_le_div_of_nonneg_right hshift.2 hh.le
    _ = 2 * max C 0 := mul_div_cancel_right₀ _ hh.ne'

/-- **Bounded BV-$L^1$ gradient estimate for forward differences.** -/
theorem integral_abs_partialDeriv_fwdDiff_le {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : Continuous u) (hu : IsPeriodicSemiConcaveDiff C u) {h : ℝ} (hh : 0 < h)
    (i j : Fin d) :
    ∫ x in fundamentalCube d, |partialDeriv j (coordFwdDiff i h u) x| ≤ 2 * max C 0 := by
  let K : ℝ≥0 := Real.toNNReal (Real.sqrt d * (max C 0 / 2))
  have hLip : LipschitzWith K u := lipschitzWith_of_isPeriodicSemiConcaveDiff hu_cont hu
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun x ↦ |partialDeriv j (coordFwdDiff i h (periodicMollify u n)) x|)
      (volume.restrict (fundamentalCube d)) :=
    (continuous_abs.measurable.comp (measurable_fderiv_apply_const ℝ
      (coordFwdDiff i h (periodicMollify u n)) (EuclideanSpace.single j 1))).aestronglyMeasurable
  have hbd (n : ℕ) : ∀ᵐ x ∂volume.restrict (fundamentalCube d),
      ‖|partialDeriv j (coordFwdDiff i h (periodicMollify u n)) x|‖ ≤ 2 * (K : ℝ) / h :=
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (EuclideanSpace.abs_partialDeriv_le_of_lipschitz j
        (lipschitzWith_fwdDiff (lipschitzWith_periodicMollify hLip n) hh i) x).trans_eq
        (Real.coe_toNNReal _ (by positivity))
  have hae : ∀ᵐ x ∂volume.restrict (fundamentalCube d),
      Tendsto (fun n ↦ |partialDeriv j (coordFwdDiff i h (periodicMollify u n)) x|) atTop
        (𝓝 |partialDeriv j (coordFwdDiff i h u) x|) := by
    have hsh1 := (measurePreserving_add_right volume (h • ei)).quasiMeasurePreserving.ae
      (hLip.ae_differentiableAt (μ := volume))
    have hsh2 := (measurePreserving_add_right volume (h • ei)).quasiMeasurePreserving.ae
      (ae_tendsto_partialDeriv_periodicMollify hLip j)
    filter_upwards [ae_restrict_of_ae (hLip.ae_differentiableAt (μ := volume)),
      ae_restrict_of_ae hsh1, ae_restrict_of_ae (ae_tendsto_partialDeriv_periodicMollify hLip j),
      ae_restrict_of_ae hsh2] with x hx hx_sh ht ht_sh
    simp_rw [partialDeriv_fwdDiff_eq ((contDiff_periodicMollify hu_cont _).differentiable (by simp)
      x) ((contDiff_periodicMollify hu_cont _).differentiable (by simp) _),
      partialDeriv_fwdDiff_eq hx hx_sh]
    exact ((ht_sh.sub ht).div_const h).abs
  exact le_of_tendsto (tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * (K : ℝ) / h) hmeas
    (integrableOn_const_fundamentalCube (2 * (K : ℝ) / h)) hbd hae) (Eventually.of_forall fun n ↦
    integral_abs_partialDeriv_fwdDiff_le_of_contDiff
      ((contDiff_periodicMollify hu_cont n).of_le (by simp)) (hu.periodicMollify hu_cont n) hh i j)

/-- **Bounded BV-$L^1$ gradient estimate for backward differences.** -/
theorem integral_abs_partialDeriv_bwdDiff_le {C : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : Continuous u) (hu : IsPeriodicSemiConcaveDiff C u) {h : ℝ} (hh : 0 < h)
    (i j : Fin d) :
    ∫ x in fundamentalCube d, |partialDeriv j (coordBwdDiff i h u) x| ≤ 2 * max C 0 := by
  have heq : ∫ x in fundamentalCube d, |partialDeriv j (coordBwdDiff i h u) x| =
      ∫ x in fundamentalCube d, |partialDeriv j (coordFwdDiff i h (fun y ↦ u (-y))) x| := by
    rw [← integral_comp_neg_fundamentalCube
      (isLatticePeriodic_abs ((hu.1.bwdDiff i h).partialDeriv j))]
    congr 1 with x
    have hfun : coordFwdDiff i h (fun y ↦ u (-y)) = fun y ↦ -coordBwdDiff i h u (-y) :=
      funext fun y ↦ by
        simp only [coordFwdDiff_apply, coordBwdDiff_apply, neg_add, sub_eq_add_neg]; ring
    rw [hfun, EuclideanSpace.partialDeriv_neg, EuclideanSpace.partialDeriv_comp_neg, neg_neg]
  rw [heq]; exact integral_abs_partialDeriv_fwdDiff_le (hu_cont.comp continuous_neg)
    (isPeriodicSemiConcaveDiff_comp_neg hu) hh i j

end FiniteDifferences

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Smooth periodic semiconcave witness on `Fin 1`: `x ↦ cos (2 * π * x 0) / (4 * π ^ 2)`. -/
def periodicCosWitness (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.cos (2 * Real.pi * x 0) / (4 * Real.pi ^ 2)

lemma periodicCosWitness_def (x : EuclideanSpace ℝ (Fin 1)) :
    periodicCosWitness x = Real.cos (2 * Real.pi * x 0) / (4 * Real.pi ^ 2) := rfl

@[simp, grind =] lemma periodicCosWitness_apply (x : EuclideanSpace ℝ (Fin 1)) :
    periodicCosWitness x = Real.cos (2 * Real.pi * x 0) / (4 * Real.pi ^ 2) := rfl

/-- `Dynamics.periodicCosWitness` is `ℤ^1`-lattice periodic. -/
theorem isLatticePeriodic_periodicCosWitness : IsLatticePeriodic periodicCosWitness := fun x k ↦ by
  simp only [periodicCosWitness_apply, intShift_apply, mul_add]
  rw [show 2 * Real.pi * (k 0 : ℝ) = (k 0 : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

/-- `Dynamics.periodicCosWitness` is `C^∞`. -/
theorem contDiff_periodicCosWitness : ContDiff ℝ ∞ periodicCosWitness :=
  (Real.contDiff_cos.comp
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff)).div_const _

/-- `Dynamics.periodicCosWitness` satisfies `IsPeriodicSemiConcaveDiff 1`. -/
theorem isPeriodicSemiConcaveDiff_periodicCosWitness :
    IsPeriodicSemiConcaveDiff 1 periodicCosWitness := by
  refine ⟨isLatticePeriodic_periodicCosWitness, fun x y ↦ ?_⟩
  set t : ℝ := x 0; set s : ℝ := y 0
  have h2s : Real.cos (2 * Real.pi * s) = 1 - 2 * Real.sin (Real.pi * s) ^ 2 := by
    rw [show 2 * Real.pi * s = 2 * (Real.pi * s) by ring, Real.cos_two_mul,
      ← Real.sin_sq_add_cos_sq (Real.pi * s)]; ring
  have hcos : Real.cos (2 * Real.pi * (t + s)) + Real.cos (2 * Real.pi * (t - s)) -
      2 * Real.cos (2 * Real.pi * t) =
      -Real.cos (2 * Real.pi * t) * (4 * Real.sin (Real.pi * s) ^ 2) := by
    rw [show 2 * Real.pi * (t + s) = 2 * Real.pi * t + 2 * Real.pi * s by ring,
      show 2 * Real.pi * (t - s) = 2 * Real.pi * t - 2 * Real.pi * s by ring,
      Real.cos_add, Real.cos_sub, h2s]; ring
  have hsq : (Real.sin (Real.pi * s) / Real.pi) ^ 2 ≤ s ^ 2 := by
    simpa only [sq_abs] using sq_le_sq.mpr (by
      simpa only [sq_abs, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos, abs_mul,
        mul_comm] using (Real.abs_sin_le_abs (x := Real.pi * s)))
  have hnorm : ‖y‖ ^ 2 = s ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (sq_nonneg _)]
  simp only [periodicCosWitness_apply, PiLp.add_apply, PiLp.sub_apply]
  rw [← add_div, mul_div_assoc', ← sub_div, hcos, hnorm]
  calc
    -Real.cos (2 * Real.pi * t) * (4 * Real.sin (Real.pi * s) ^ 2) / (4 * Real.pi ^ 2)
      = -Real.cos (2 * Real.pi * t) * (Real.sin (Real.pi * s) / Real.pi) ^ 2 := by
        field_simp [Real.pi_ne_zero]
    _ ≤ 1 * (Real.sin (Real.pi * s) / Real.pi) ^ 2 := mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (by rw [abs_neg]; exact Real.abs_cos_le_one _)) (sq_nonneg _)
    _ ≤ 1 * s ^ 2 := mul_le_mul_of_nonneg_left hsq zero_le_one

/-- `Dynamics.periodicCosWitness` satisfies `IsPeriodicSemiConcaveInterp (1 / 2)`. -/
theorem isPeriodicSemiConcaveInterp_periodicCosWitness :
    IsPeriodicSemiConcaveInterp (1 / 2) periodicCosWitness := by
  rw [isPeriodicSemiConcaveInterp_iff_diff contDiff_periodicCosWitness.continuous]
  simpa only [show 2 * (1 / 2 : ℝ) = 1 by norm_num] using
    isPeriodicSemiConcaveDiff_periodicCosWitness

/-- Sharpness negative witness on `Fin 1`: `x ↦ |Int.fract (x 0) - 1 / 2|` fails
`IsPeriodicSemiConcaveDiff C` for every `C : ℝ`. -/
def periodicSawtoothWitness (x : EuclideanSpace ℝ (Fin 1)) : ℝ := |Int.fract (x 0) - 1 / 2|

lemma periodicSawtoothWitness_def (x : EuclideanSpace ℝ (Fin 1)) :
    periodicSawtoothWitness x = |Int.fract (x 0) - 1 / 2| := rfl

@[simp, grind =] lemma periodicSawtoothWitness_apply (x : EuclideanSpace ℝ (Fin 1)) :
    periodicSawtoothWitness x = |Int.fract (x 0) - 1 / 2| := rfl

/-- `Dynamics.periodicSawtoothWitness` is `ℤ^1`-lattice periodic. -/
theorem isLatticePeriodic_periodicSawtoothWitness :
    IsLatticePeriodic periodicSawtoothWitness := fun x k ↦ by
  simp only [periodicSawtoothWitness_apply, intShift_apply, Int.fract_add_intCast]

/-- `Dynamics.periodicSawtoothWitness` fails `IsPeriodicSemiConcaveDiff C` for every `C : ℝ`. -/
theorem not_isPeriodicSemiConcaveDiff_periodicSawtoothWitness (C : ℝ) :
    ¬ IsPeriodicSemiConcaveDiff C periodicSawtoothWitness := by
  intro ⟨_, hdiff⟩
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let t : ℝ := min (1 / 4 : ℝ) (1 / (max C 0 + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  let x : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e; let y : EuclideanSpace ℝ (Fin 1) := t • e
  have h1 := hdiff x y
  have hx0 : x 0 = 1 / 2 := by simp [x, e, EuclideanSpace.single]
  have hy0 : y 0 = t := by simp [y, e, EuclideanSpace.single]
  have hfr0 : Int.fract (x 0) = 1 / 2 := by rw [hx0, Int.fract_eq_self]; constructor <;> norm_num
  have hfr_add : Int.fract ((x + y) 0) = 1 / 2 + t := by
    rw [PiLp.add_apply, hx0, hy0, Int.fract_eq_self]
    constructor <;> linarith [min_le_left (1 / 4 : ℝ) (1 / (max C 0 + 1))]
  have hfr_sub : Int.fract ((x - y) 0) = 1 / 2 - t := by
    rw [PiLp.sub_apply, hx0, hy0, Int.fract_eq_self]
    constructor <;> linarith [min_le_left (1 / 4 : ℝ) (1 / (max C 0 + 1))]
  have hnorm : ‖y‖ ^ 2 = t ^ 2 := by
    simp only [y, e, norm_smul, Real.norm_of_nonneg ht_pos.le, PiLp.norm_single, norm_one, mul_one]
  simp only [periodicSawtoothWitness_apply, hfr0, hfr_add, hfr_sub, hnorm, sub_self, abs_zero,
    add_sub_cancel_left, sub_sub_cancel_left, abs_neg, abs_of_pos ht_pos, mul_zero, sub_zero] at h1
  have hCt : C * t < 2 := calc
    C * t ≤ max C 0 * t := mul_le_mul_of_nonneg_right (le_max_left C 0) ht_pos.le
    _ ≤ max C 0 * (1 / (max C 0 + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _)
        (le_max_right C 0)
    _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    _ < 2 := by norm_num
  nlinarith

end Witnesses

end Dynamics
