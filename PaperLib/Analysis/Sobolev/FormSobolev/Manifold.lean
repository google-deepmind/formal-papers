module

public import PaperLib.Analysis.Sobolev.FormSobolev.ManifoldMeasure
public import PaperLib.Analysis.Sobolev.FormSobolev.Pointwise
public import PaperLib.Geometry.Manifold.L2Forms
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.Orientation
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Support
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
import TauCeti.Geometry.Manifold.Measure
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Manifold Distributional Exterior Derivative and `ManifoldFormLp` Sobolev Spaces

This module defines the distributional exterior derivative
`FormSobolev.HasManifoldDistributionalExtDeriv` on an oriented Riemannian manifold `(M, o)`,
establishes `d(dθ) = 0`, compatibility with smooth forms, and a.e. uniqueness, and constructs the
`ManifoldFormLp` distributional exterior derivative, the Sobolev graph norm
`FormSobolev.ManifoldFormWppNorm`, and the closed/exact submodules
`FormSobolev.ManifoldClosedFormLp` and `FormSobolev.ManifoldExactFormLp`.

## References

* Vladimir Gol'dshtein, Yaroslav Kopylov, Roman Panenko, *Some Poincaré--Sobolev inequalities
  for differential forms*, arXiv:2507.05851 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bundle ContinuousLinearMap Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Manifold NNReal Topology

namespace FormSobolev

section ManifoldDistExtDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma roughForm_wedge_apply_eq {j l : ℕ}
    (α : RoughForm I M ℝ j) (β : RoughForm I M ℝ l) (x : M) :
    RoughForm.wedge α β x =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (α x) (β x) := by
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply']

omit [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma roughForm_cast_wedge_zero_left {a b c : ℕ} (h : a + b = c)
    (ψ : RoughForm I M ℝ b) :
    roughFormCast I h (RoughForm.wedge (0 : RoughForm I M ℝ a) ψ) = 0 := by
  ext x v
  rw [roughFormCast_apply, roughForm_wedge_apply_eq]
  have h0 : (0 : RoughForm I M ℝ a) x = (0 : ℝ) • ((0 : RoughForm I M ℝ a) x) := by simp
  rw [h0, ContinuousAlternatingMap.pairedWedge_smul_left, zero_smul, Pi.zero_apply]
  rfl

omit [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma roughForm_cast_wedge_zero_right {a b c : ℕ} (h : a + b = c)
    (α : RoughForm I M ℝ a) :
    roughFormCast I h (RoughForm.wedge α (0 : RoughForm I M ℝ b)) = 0 := by
  ext x v
  rw [roughFormCast_apply, roughForm_wedge_apply_eq]
  have h0 : (0 : RoughForm I M ℝ b) x = (0 : ℝ) • ((0 : RoughForm I M ℝ b) x) := by simp
  rw [h0, ContinuousAlternatingMap.pairedWedge_smul_right, zero_smul, Pi.zero_apply]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma smoothForm_isSmoothForm {k : ℕ} (φ : SmoothForm I M ℝ k) :
    IsSmoothForm I (⊤ : ℕ∞) φ.val :=
  φ.isSmoothForm

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma isSmoothForm_mem_smoothBundleForms {k : ℕ} {φ : RoughForm I M ℝ k}
    (h : IsSmoothForm I (⊤ : ℕ∞) φ) :
    φ ∈ smoothBundleForms I ℝ (Bundle.Trivial M ℝ) k :=
  h.mem_smoothBundleForms

omit [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma roughForm_inChartAt_extChartAt' {k : ℕ} (φ : RoughForm I M ℝ k) (x₀ : M)
    {x : M} (hx : x ∈ (extChartAt I x₀).source) (v : Fin k → E) :
    φ.inChartAt x₀ (extChartAt I x₀ x) v =
      φ x (fun i ↦ (trivializationAt E (TangentSpace I) x₀).symmL ℝ x (v i)) := by
  have hz : extChartAt I x₀ x ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source hx
  rw [φ.inChartAt_eq_trivializationAt x₀ hz, (extChartAt I x₀).left_inv hx,
    FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  simp [ContinuousAlternatingMap.inCoordinates]
  rfl

/-- Distributional exterior derivative `dω = η` on an oriented Riemannian manifold `(M, o)`:
`ω` and `η` are locally integrable with respect to `riemannianVolume I M` and satisfy
`∫_M ω ∧ dφ = (-1) ^ (k + 1) ∫_M η ∧ φ` for all compactly supported smooth `m`-forms `φ` whose
support is disjoint from `I.boundary M`, with `η = 0` a.e. when `n < k + 1`. -/
def HasManifoldDistributionalExtDeriv {n : ℕ} (o : Manifold.Orientation I M (Fin n))
    {k : ℕ} (ω : RoughForm I M ℝ k) (η : RoughForm I M ℝ (k + 1)) : Prop :=
  IsLocallyIntegrableForm I ω ∧
  IsLocallyIntegrableForm I η ∧
  (∀ (m : ℕ) (hm : k + 1 + m = n) (φ : compactlySupportedForms I M m),
    Disjoint (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) φ.val.val) (I.boundary M) →
    integralTopForm o (roughFormCast I (by omega : k + (m + 1) = n)
      (RoughForm.wedge ω (mextDeriv φ.val.val))) =
    (-1 : ℝ) ^ (k + 1) * integralTopForm o (roughFormCast I hm
      (RoughForm.wedge η φ.val.val))) ∧
  (n < k + 1 → ∀ᵐ x ∂riemannianVolume I M, η x = 0)

theorem hasManifoldDistributionalExtDeriv_def {n : ℕ} (o : Manifold.Orientation I M (Fin n))
    {k : ℕ} (ω : RoughForm I M ℝ k) (η : RoughForm I M ℝ (k + 1)) :
    HasManifoldDistributionalExtDeriv o ω η ↔
      IsLocallyIntegrableForm I ω ∧
      IsLocallyIntegrableForm I η ∧
      (∀ (m : ℕ) (hm : k + 1 + m = n) (φ : compactlySupportedForms I M m),
        Disjoint (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) φ.val.val) (I.boundary M) →
        integralTopForm o (roughFormCast I (by omega : k + (m + 1) = n)
          (RoughForm.wedge ω (mextDeriv φ.val.val))) =
        (-1 : ℝ) ^ (k + 1) * integralTopForm o (roughFormCast I hm
          (RoughForm.wedge η φ.val.val))) ∧
      (n < k + 1 → ∀ᵐ x ∂riemannianVolume I M, η x = 0) :=
  Iff.rfl

theorem HasManifoldDistributionalExtDeriv.congr_ae
    {n : ℕ} {o : Manifold.Orientation I M (Fin n)} {k : ℕ}
    {ω ω' : RoughForm I M ℝ k} {η η' : RoughForm I M ℝ (k + 1)}
    (h : HasManifoldDistributionalExtDeriv o ω η)
    (hω : ∀ᵐ x ∂riemannianVolume I M, ω x = ω' x)
    (hη : ∀ᵐ x ∂riemannianVolume I M, η x = η' x) :
    HasManifoldDistributionalExtDeriv o ω' η' := by
  refine ⟨h.1.congr_ae hω, h.2.1.congr_ae hη, fun m hm φ hdisj ↦ ?_, fun hn ↦ ?_⟩
  · have hφc : IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) φ.val.val) :=
      (mem_compactlySupportedForms I).mp φ.property
    have hc_dφ : IsCompact (_root_.tsupport (α := E [⋀^Fin (m + 1)]→L[ℝ] ℝ)
        (mextDeriv φ.val.val)) :=
      RoughForm.isCompact_tsupport_mextDeriv hφc
    have hL : integralTopForm o (roughFormCast I (by omega : k + (m + 1) = n)
          (RoughForm.wedge ω (mextDeriv φ.val.val))) =
        integralTopForm o (roughFormCast I (by omega : k + (m + 1) = n)
          (RoughForm.wedge ω' (mextDeriv φ.val.val))) := by
      refine integralTopForm_congr_ae o ?_ ?_ ?_
      · rw [tsupport_roughForm_cast]
        exact hc_dφ.of_isClosed_subset (_root_.isClosed_tsupport _)
          (tsupport_wedge_subset_right_roughForm I _ _)
      · rw [tsupport_roughForm_cast]
        exact hc_dφ.of_isClosed_subset (_root_.isClosed_tsupport _)
          (tsupport_wedge_subset_right_roughForm I _ _)
      · filter_upwards [hω] with x hx
        ext v
        rw [roughFormCast_apply, roughFormCast_apply, roughForm_wedge_apply_eq,
          roughForm_wedge_apply_eq, hx]
    have hR : integralTopForm o (roughFormCast I hm (RoughForm.wedge η φ.val.val)) =
        integralTopForm o (roughFormCast I hm (RoughForm.wedge η' φ.val.val)) := by
      refine integralTopForm_congr_ae o ?_ ?_ ?_
      · rw [tsupport_roughForm_cast]
        exact hφc.of_isClosed_subset (_root_.isClosed_tsupport _)
          (tsupport_wedge_subset_right_roughForm I _ _)
      · rw [tsupport_roughForm_cast]
        exact hφc.of_isClosed_subset (_root_.isClosed_tsupport _)
          (tsupport_wedge_subset_right_roughForm I _ _)
      · filter_upwards [hη] with x hx
        ext v
        rw [roughFormCast_apply, roughFormCast_apply, roughForm_wedge_apply_eq,
          roughForm_wedge_apply_eq, hx]
    rw [← hL, ← hR]
    exact h.2.2.1 m hm φ hdisj
  · filter_upwards [hη, h.2.2.2 hn] with x hx1 hx2
    exact hx1.symm.trans hx2

theorem HasManifoldDistributionalExtDeriv.zero {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) (k : ℕ) :
    HasManifoldDistributionalExtDeriv o
      (0 : RoughForm I M ℝ k) (0 : RoughForm I M ℝ (k + 1)) := by
  refine ⟨isLocallyIntegrableForm_zero k, isLocallyIntegrableForm_zero (k + 1),
    fun m hm φ _ ↦ ?_, fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩
  rw [roughForm_cast_wedge_zero_left, roughForm_cast_wedge_zero_left,
    integralTopForm_zero, mul_zero]

theorem HasManifoldDistributionalExtDeriv.add [IsManifold I 2 M] [T2Space M]
    [LocallyCompactSpace M] {n : ℕ} {o : Manifold.Orientation I M (Fin n)} {k : ℕ}
    {ω₁ ω₂ : RoughForm I M ℝ k} {η₁ η₂ : RoughForm I M ℝ (k + 1)}
    (h₁ : HasManifoldDistributionalExtDeriv o ω₁ η₁)
    (h₂ : HasManifoldDistributionalExtDeriv o ω₂ η₂) :
    HasManifoldDistributionalExtDeriv o (ω₁ + ω₂) (η₁ + η₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun m hm φ hdisj ↦ ?_, fun hn ↦ ?_⟩
  · have haddL : roughFormCast I (by omega : k + (m + 1) = n)
        (RoughForm.wedge (ω₁ + ω₂) (mextDeriv φ.val.val)) =
        roughFormCast I (by omega : k + (m + 1) = n) (RoughForm.wedge ω₁ (mextDeriv φ.val.val)) +
        roughFormCast I (by omega : k + (m + 1) =
            n) (RoughForm.wedge ω₂ (mextDeriv φ.val.val)) := by
      ext x v
      simp only [roughFormCast_apply, roughForm_wedge_apply_eq, Pi.add_apply,
        _root_.add_apply, ContinuousAlternatingMap.pairedWedge_add_left]
    have haddR : roughFormCast I hm (RoughForm.wedge (η₁ + η₂) φ.val.val) =
        roughFormCast I hm (RoughForm.wedge η₁ φ.val.val) +
        roughFormCast I hm (RoughForm.wedge η₂ φ.val.val) := by
      ext x v
      simp only [roughFormCast_apply, roughForm_wedge_apply_eq, Pi.add_apply,
        _root_.add_apply, ContinuousAlternatingMap.pairedWedge_add_left]
    obtain ⟨l, rfl⟩ := o.exists_lift
    let b := Module.finBasisOfFinrankEq ℝ E (by simpa using l.card_eq.symm)
    have hφc : IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) φ.val.val) :=
      (mem_compactlySupportedForms I).mp φ.property
    have hφs : IsSmoothForm I (⊤ : ℕ∞) φ.val.val := smoothForm_isSmoothForm φ.val
    have hdφ_s : IsSmoothForm I 0 (mextDeriv φ.val.val) := by
      have h1 : IsSmoothForm I 0 (mextDerivₗ I m φ.val).val :=
        (smoothForm_isSmoothForm (mextDerivₗ I m φ.val)).of_le (by simp)
      rwa [mextDerivₗ_apply] at h1
    have hdφ_c : IsCompact (_root_.tsupport (α := E [⋀^Fin (m + 1)]→L[ℝ] ℝ)
        (mextDeriv φ.val.val)) :=
      RoughForm.isCompact_tsupport_mextDeriv hφc
    have hiL1 := integrableTopForm_cast I (by omega : k + (m + 1) = n)
      (integrableTopForm_wedge_of_locallyIntegrableForm
        (b.reindex (finCongr (by omega))) h₁.1 hdφ_s hdφ_c)
    have hiL2 := integrableTopForm_cast I (by omega : k + (m + 1) = n)
      (integrableTopForm_wedge_of_locallyIntegrableForm
        (b.reindex (finCongr (by omega))) h₂.1 hdφ_s hdφ_c)
    have hφ_s : IsSmoothForm I 0 φ.val.val := hφs.of_le (by simp)
    have hiR1 := integrableTopForm_cast I hm
      (integrableTopForm_wedge_of_locallyIntegrableForm
        (b.reindex (finCongr hm.symm)) h₁.2.1 hφ_s hφc)
    have hiR2 := integrableTopForm_cast I hm
      (integrableTopForm_wedge_of_locallyIntegrableForm
        (b.reindex (finCongr hm.symm)) h₂.2.1 hφ_s hφc)
    rw [haddL, haddR, integralTopForm_add_of_integrable (Manifold.Orientation.mk l) hiL1 hiL2,
      integralTopForm_add_of_integrable (Manifold.Orientation.mk l) hiR1 hiR2,
      mul_add, h₁.2.2.1 m hm φ hdisj, h₂.2.2.1 m hm φ hdisj]
  · filter_upwards [h₁.2.2.2 hn, h₂.2.2.2 hn] with x hx1 hx2
    rw [Pi.add_apply, hx1, hx2, add_zero]

theorem HasManifoldDistributionalExtDeriv.smul {n : ℕ}
    {o : Manifold.Orientation I M (Fin n)} {k : ℕ} (c : ℝ)
    {ω : RoughForm I M ℝ k} {η : RoughForm I M ℝ (k + 1)}
    (h : HasManifoldDistributionalExtDeriv o ω η) :
    HasManifoldDistributionalExtDeriv o (c • ω) (c • η) := by
  refine ⟨h.1.smul c, h.2.1.smul c, fun m hm φ hdisj ↦ ?_, fun hn ↦ ?_⟩
  · have hsmL : roughFormCast I (by omega : k + (m + 1) = n)
        (RoughForm.wedge (c • ω) (mextDeriv φ.val.val)) =
        c • roughFormCast I (by omega : k + (m + 1) = n)
          (RoughForm.wedge ω (mextDeriv φ.val.val)) := by
      ext x v
      simp only [roughFormCast_apply, roughForm_wedge_apply_eq, Pi.smul_apply,
        _root_.smul_apply, ContinuousAlternatingMap.pairedWedge_smul_left]
    have hsmR : roughFormCast I hm (RoughForm.wedge (c • η) φ.val.val) =
        c • roughFormCast I hm (RoughForm.wedge η φ.val.val) := by
      ext x v
      simp only [roughFormCast_apply, roughForm_wedge_apply_eq, Pi.smul_apply,
        _root_.smul_apply, ContinuousAlternatingMap.pairedWedge_smul_left]
    rw [hsmL, hsmR, integralTopForm_smul, integralTopForm_smul, h.2.2.1 m hm φ hdisj]
    ring
  · filter_upwards [h.2.2.2 hn] with x hx
    simp [hx]

theorem HasManifoldDistributionalExtDeriv.neg {n : ℕ}
    {o : Manifold.Orientation I M (Fin n)} {k : ℕ}
    {ω : RoughForm I M ℝ k} {η : RoughForm I M ℝ (k + 1)}
    (h : HasManifoldDistributionalExtDeriv o ω η) :
    HasManifoldDistributionalExtDeriv o (-ω) (-η) := by
  simpa using h.smul (-1)

theorem HasManifoldDistributionalExtDeriv.sub [IsManifold I 2 M] [T2Space M]
    [LocallyCompactSpace M] {n : ℕ} {o : Manifold.Orientation I M (Fin n)} {k : ℕ}
    {ω₁ ω₂ : RoughForm I M ℝ k} {η₁ η₂ : RoughForm I M ℝ (k + 1)}
    (h₁ : HasManifoldDistributionalExtDeriv o ω₁ η₁)
    (h₂ : HasManifoldDistributionalExtDeriv o ω₂ η₂) :
    HasManifoldDistributionalExtDeriv o (ω₁ - ω₂) (η₁ - η₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

end ManifoldDistExtDeriv

/-- Compatibility of `HasManifoldDistributionalExtDeriv` with smooth differential forms. -/
theorem hasManifoldDistributionalExtDeriv_of_isSmoothForm
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M] [LocallyCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (o : Manifold.Orientation I M (Fin n)) {k : ℕ} (ω : SmoothForm I M ℝ k) :
    HasManifoldDistributionalExtDeriv o ω.val (TauCeti.mextDeriv ω.val) := by
  let _ : SigmaCompactSpace M := TauCeti.Manifold.sigmaCompactSpace_of_lindelof (M := M)
  have hω_d : IsSmoothForm I 0 (TauCeti.mextDeriv ω.val) := by
    have h1 : IsSmoothForm I 0 (mextDerivₗ I k ω).val :=
      (smoothForm_isSmoothForm (mextDerivₗ I k ω)).of_le (by simp)
    rwa [mextDerivₗ_apply] at h1
  refine ⟨IsLocallyIntegrableForm.of_isSmoothForm ((smoothForm_isSmoothForm ω).of_le (by simp)),
    IsLocallyIntegrableForm.of_isSmoothForm hω_d, fun m hm φ hdisj ↦ ?_, fun hn ↦ ?_⟩
  · have hφc : IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) φ.val.val) :=
      (mem_compactlySupportedForms I).mp φ.property
    have hφs : IsSmoothForm I (⊤ : ℕ∞) φ.val.val := smoothForm_isSmoothForm φ.val
    let Θ : SmoothForm I M ℝ (k + m) := ω.wedge φ.val
    have hΘ_eq : Θ.val = RoughForm.wedge ω.val φ.val.val := SmoothForm.coe_wedge ω φ.val
    have hcΘ : IsCompact (_root_.tsupport (α := E [⋀^Fin (k + m)]→L[ℝ] ℝ) Θ.val) := by
      rw [hΘ_eq]
      exact hφc.of_isClosed_subset (_root_.isClosed_tsupport _)
        (tsupport_wedge_subset_right_roughForm I _ _)
    have hdΘ : Disjoint (_root_.tsupport (α := E [⋀^Fin (k + m)]→L[ℝ] ℝ) Θ.val)
        (I.boundary M) := by
      rw [hΘ_eq]
      exact hdisj.mono_left (tsupport_wedge_subset_right_roughForm I _ _)
    let o' : Manifold.Orientation I M (Fin (k + m + 1)) := o.reindex (finCongr (by omega))
    have hstokes := integralTopForm_mextDeriv_eq_zero_of_disjoint_boundary o'
      ((smoothForm_isSmoothForm Θ).of_le (by simp)) hcΘ hdΘ
    have hleib : TauCeti.mextDeriv Θ.val =
        roughFormCast I (by omega : k + 1 + m = k + m + 1)
          (RoughForm.wedge (TauCeti.mextDeriv ω.val) φ.val.val) +
        (-1 : ℝ) ^ k • roughFormCast I (by omega : k + (m + 1) = k + m + 1)
          (RoughForm.wedge ω.val (TauCeti.mextDeriv φ.val.val)) := by
      ext x v
      rw [hΘ_eq, Pi.add_apply, _root_.add_apply, Pi.smul_apply,
        _root_.smul_apply, roughFormCast_apply, roughFormCast_apply]
      exact mextDeriv_wedge (ω.mdifferentiableAt x) (φ.val.mdifferentiableAt x) v
    have hi1 : IntegrableTopForm (roughFormCast I (by omega : k + 1 + m = k + m + 1)
        (RoughForm.wedge (TauCeti.mextDeriv ω.val) φ.val.val)) := by
      have hs1 : IsSmoothForm I 0 (RoughForm.wedge (TauCeti.mextDeriv ω.val) φ.val.val) := by
        have h1 : IsSmoothForm I 0 (RoughForm.wedge (mextDerivₗ I k ω).val φ.val.val) :=
          ((smoothForm_isSmoothForm (mextDerivₗ I k ω)).wedge hφs).of_le (by simp)
        rwa [mextDerivₗ_apply] at h1
      refine integrableTopForm_cast I (by omega : k + 1 + m = k + m + 1) (hs1.integrableTopForm
        (hφc.of_isClosed_subset (_root_.isClosed_tsupport _)
          (tsupport_wedge_subset_right_roughForm I _ _))
        (Module.finBasisOfFinrankEq ℝ E ?_))
      obtain ⟨l, _⟩ := o.exists_lift
      simpa [hm] using l.card_eq.symm
    have hi2 : IntegrableTopForm ((-1 : ℝ) ^ k •
        roughFormCast I (by omega : k + (m + 1) = k + m + 1)
          (RoughForm.wedge ω.val (TauCeti.mextDeriv φ.val.val))) := by
      have hs2 : IsSmoothForm I 0 (RoughForm.wedge ω.val (TauCeti.mextDeriv φ.val.val)) := by
        have h1 : IsSmoothForm I 0 (RoughForm.wedge ω.val (mextDerivₗ I m φ.val).val) :=
          ((smoothForm_isSmoothForm ω).wedge
            (smoothForm_isSmoothForm (mextDerivₗ I m φ.val))).of_le (by simp)
        rwa [mextDerivₗ_apply] at h1
      refine (integrableTopForm_cast I
        (by omega : k + (m + 1) = k + m + 1) (hs2.integrableTopForm
        ((RoughForm.isCompact_tsupport_mextDeriv hφc).of_isClosed_subset
          (_root_.isClosed_tsupport _) (tsupport_wedge_subset_right_roughForm I _ _))
        (Module.finBasisOfFinrankEq ℝ E ?_))).smul ((-1 : ℝ) ^ k)
      obtain ⟨l, _⟩ := o.exists_lift
      have hc : Module.finrank ℝ E = n := by simpa using l.card_eq.symm
      omega
    rw [hleib, integralTopForm_add_of_integrable o' hi1 hi2, integralTopForm_smul] at hstokes
    have hreindex_refl : ∀ {a : ℕ} (o₀ : Manifold.Orientation I M (Fin a)),
        o₀.reindex (Equiv.refl (Fin a)) = o₀ := by
      intro a o₀
      induction o₀ using Manifold.Orientation.inductionOn with | _ l =>
        rw [Manifold.Orientation.reindex_mk]
        congr 1
        ext α x
        · simp [_root_.Orientation.reindex_refl]
        · simp
    have heq1 : integralTopForm o' (roughFormCast I (by omega : k + 1 + m = k + m + 1)
          (RoughForm.wedge (TauCeti.mextDeriv ω.val) φ.val.val)) =
        integralTopForm o (roughFormCast I hm
          (RoughForm.wedge (TauCeti.mextDeriv ω.val) φ.val.val)) := by
      have ho' : o' = (o.reindex (finCongr hm.symm)).reindex
          (finCongr (by omega : k + 1 + m = k + m + 1)) :=
        (orientation_reindex_trans I hm.symm (by omega) o).symm
      rw [ho', integralTopForm_reindex_cast]
      have ho2 : o = (o.reindex (finCongr hm.symm)).reindex (finCongr hm) := by
        rw [orientation_reindex_trans]
        have hrefl : finCongr (hm.symm.trans hm) = Equiv.refl (Fin n) := by ext; rfl
        rw [hrefl, hreindex_refl]
      conv_rhs => rw [ho2]
      exact (integralTopForm_reindex_cast I hm (o.reindex (finCongr hm.symm)) _).symm
    have heq2 : integralTopForm o' (roughFormCast I (by omega : k + (m + 1) = k + m + 1)
          (RoughForm.wedge ω.val (TauCeti.mextDeriv φ.val.val))) =
        integralTopForm o (roughFormCast I (by omega : k + (m + 1) = n)
          (RoughForm.wedge ω.val (TauCeti.mextDeriv φ.val.val))) := by
      have hn1 : n = k + (m + 1) := by omega
      have ho' : o' = (o.reindex (finCongr hn1)).reindex
          (finCongr (by omega : k + (m + 1) = k + m + 1)) :=
        (orientation_reindex_trans I hn1 (by omega) o).symm
      rw [ho', integralTopForm_reindex_cast]
      have ho2 : o = (o.reindex (finCongr hn1)).reindex (finCongr hn1.symm) := by
        rw [orientation_reindex_trans]
        have hrefl : finCongr (hn1.trans hn1.symm) = Equiv.refl (Fin n) := by ext; rfl
        rw [hrefl, hreindex_refl]
      conv_rhs => rw [ho2]
      exact (integralTopForm_reindex_cast I hn1.symm (o.reindex (finCongr hn1)) _).symm
    rw [heq1, heq2] at hstokes
    have hmul := congrArg (fun t : ℝ ↦ (-1 : ℝ) ^ (k + 1) * t) hstokes
    simp only [mul_zero] at hmul
    have hpow : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
      rw [pow_succ']
      have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linarith
    have hlin : (-1 : ℝ) ^ (k + 1) * integralTopForm o (roughFormCast I hm
          (RoughForm.wedge (TauCeti.mextDeriv ω.val) φ.val.val)) +
        ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) * integralTopForm o
          (roughFormCast I (by omega : k + (m + 1) = n)
            (RoughForm.wedge ω.val (TauCeti.mextDeriv φ.val.val))) = 0 := by
      linear_combination hmul
    rw [hpow] at hlin
    linarith
  · by_cases hM : IsEmpty M
    · exact ae_of_all _ fun x ↦ isEmptyElim x
    · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hM
      obtain ⟨l, rfl⟩ := o.exists_lift
      have hrank : Module.finrank ℝ E ≤ k := by
        have hc : Module.finrank ℝ E = n := by simpa using l.card_eq.symm
        omega
      rw [mextDeriv_eq_zero_of_finrank_le hrank ω.val]
      exact ae_of_all _ fun _ ↦ rfl

/-- `d(dθ) = 0` in the sense of distributions on `(M, o)`. -/
theorem HasManifoldDistributionalExtDeriv.extDeriv_eq_zero
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {o : Manifold.Orientation I M (Fin n)} {k : ℕ}
    {θ : RoughForm I M ℝ k} {ω : RoughForm I M ℝ (k + 1)}
    (h : HasManifoldDistributionalExtDeriv o θ ω) :
    HasManifoldDistributionalExtDeriv o ω (0 : RoughForm I M ℝ (k + 2)) := by
  refine ⟨h.2.1, isLocallyIntegrableForm_zero (k + 2), fun m hm φ hdisj ↦ ?_,
    fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩
  rw [roughForm_cast_wedge_zero_left, integralTopForm_zero]
  have hφc : IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) φ.val.val) :=
    (mem_compactlySupportedForms I).mp φ.property
  have hφs : IsSmoothForm I (⊤ : ℕ∞) φ.val.val := smoothForm_isSmoothForm φ.val
  let dφ : compactlySupportedForms I M (m + 1) :=
    compactlySupportedForms.mextDerivₗ I M m φ
  have hdφ_disj : Disjoint (_root_.tsupport (α := E [⋀^Fin (m + 1)]→L[ℝ] ℝ) dφ.val.val)
      (I.boundary M) := by
    rw [compactlySupportedForms.coe_mextDerivₗ, mextDerivₗ_apply]
    exact hdisj.mono_left (RoughForm.tsupport_mextDeriv_subset φ.val.val)
  have hstep := h.2.2.1 (m + 1) (by omega) dφ hdφ_disj
  have hdd : mextDeriv dφ.val.val = 0 := by
    simp [dφ, compactlySupportedForms.coe_mextDerivₗ, mextDerivₗ_apply]
  have hL0 : roughFormCast I (by omega : k + (m + 1 + 1) = n)
      (RoughForm.wedge θ (mextDeriv dφ.val.val)) = 0 := by
    rw [hdd, roughForm_cast_wedge_zero_right]
  rw [hL0, integralTopForm_zero] at hstep
  have hdφ_eq : mextDeriv φ.val.val = dφ.val.val := by
    rw [compactlySupportedForms.coe_mextDerivₗ, mextDerivₗ_apply]
  rw [hdφ_eq, mul_zero]
  exact (mul_eq_zero.mp hstep.symm).resolve_left (pow_ne_zero (k + 1) (by norm_num))

/-- Almost-everywhere uniqueness of the distributional exterior derivative on `(M, o)`. -/
theorem HasManifoldDistributionalExtDeriv.ae_eq
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ⊤ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M] [LocallyCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {o : Manifold.Orientation I M (Fin n)} {k : ℕ}
    {ω : RoughForm I M ℝ k} {η₁ η₂ : RoughForm I M ℝ (k + 1)}
    (h₁ : HasManifoldDistributionalExtDeriv o ω η₁)
    (h₂ : HasManifoldDistributionalExtDeriv o ω η₂) :
    ∀ᵐ x ∂riemannianVolume I M, η₁ x = η₂ x := by
  rcases lt_or_ge n (k + 1) with hn | hn
  · filter_upwards [h₁.2.2.2 hn, h₂.2.2.2 hn] with x hx1 hx2
    exact hx1.trans hx2.symm
  · let : MeasurableSpace E := borel E
    let : BorelSpace E := ⟨rfl⟩
    let _ : SigmaCompactSpace M := TauCeti.Manifold.sigmaCompactSpace_of_lindelof (M := M)
    let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
    let _ : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    set m := n - (k + 1)
    have hm : k + 1 + m = n := by omega
    set η := η₁ - η₂
    have hη_loc : IsLocallyIntegrableForm I η := h₁.2.1.sub h₂.2.1
    have hint_zero : ∀ φ : compactlySupportedForms I M m,
        Disjoint (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) φ.val.val) (I.boundary M) →
        integralTopForm o (roughFormCast I hm (RoughForm.wedge η φ.val.val)) = 0 := by
      intro φ hdisj
      have hadd : roughFormCast I hm (RoughForm.wedge η φ.val.val) =
          roughFormCast I hm (RoughForm.wedge η₁ φ.val.val) +
          (-roughFormCast I hm (RoughForm.wedge η₂ φ.val.val)) := by
        ext x v
        have hηx : η x = η₁ x + (-1 : ℝ) • η₂ x := by
          simp [η, sub_eq_add_neg]
        rw [roughFormCast_apply, roughForm_wedge_apply_eq, hηx,
          ContinuousAlternatingMap.pairedWedge_add_left,
          ContinuousAlternatingMap.pairedWedge_smul_left]
        simp [roughFormCast_apply, roughForm_wedge_apply_eq]
      obtain ⟨l, rfl⟩ := o.exists_lift
      let b := Module.finBasisOfFinrankEq ℝ E (by simpa using l.card_eq.symm)
      have hφc : IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) φ.val.val) :=
        (mem_compactlySupportedForms I).mp φ.property
      have hφs : IsSmoothForm I (⊤ : ℕ∞) φ.val.val := smoothForm_isSmoothForm φ.val
      have hφ_s : IsSmoothForm I 0 φ.val.val := hφs.of_le (by simp)
      have hi1 := integrableTopForm_cast I hm
        (integrableTopForm_wedge_of_locallyIntegrableForm
          (b.reindex (finCongr hm.symm)) h₁.2.1 hφ_s hφc)
      have hi2 := integrableTopForm_cast I hm
        (integrableTopForm_wedge_of_locallyIntegrableForm
          (b.reindex (finCongr hm.symm)) h₂.2.1 hφ_s hφc)
      rw [hadd, integralTopForm_add_of_integrable (Manifold.Orientation.mk l) hi1 hi2.neg,
        show (-roughFormCast I hm (RoughForm.wedge η₂ φ.val.val)) =
          (-1 : ℝ) • roughFormCast I hm (RoughForm.wedge η₂ φ.val.val) from (neg_one_smul _ _).symm,
        integralTopForm_smul]
      have hunit : IsUnit ((-1 : ℝ) ^ (k + 1)) :=
        (pow_ne_zero (k + 1) (by norm_num : (-1 : ℝ) ≠ 0)).isUnit
      have heq := hunit.mul_left_cancel ((h₁.2.2.1 m hm φ hdisj).symm.trans
        (h₂.2.2.1 m hm φ hdisj))
      rw [heq]
      ring
    let S : Set M := {x : M | η x ≠ 0}
    suffices hS : riemannianVolume I M S = 0 by
      have h0 : ∀ᵐ x ∂riemannianVolume I M, η x = 0 := ae_iff.mpr hS
      filter_upwards [h0] with x hx
      exact sub_eq_zero.mp hx
    have hloc_null : ∀ x₀ ∈ (I.boundary M)ᶜ, ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧
        riemannianVolume I M (S ∩ W) = 0 := by
      intro x₀ hx₀
      obtain ⟨l, rfl⟩ := o.exists_lift
      have hx₀_int : I.IsInteriorPoint x₀ :=
        not_not.mp ((I.isBoundaryPoint_iff_not_isInteriorPoint x₀).mpr.mt hx₀)
      have hint_x₀ : extChartAt I x₀ x₀ ∈ interior (range I) := by
        simpa [extChartAt] using
          (TauCeti.ModelWithCorners.isInteriorPoint_iff_mem_interior_range
            (by decide : (1 : WithTop ℕ∞) ≠ 0)
            (IsManifold.chart_mem_maximalAtlas (I := I) (n := 1) x₀)
            (mem_chart_source H x₀)).mp hx₀_int
      have hsign : ∀ᶠ y in 𝓝 x₀, l.signAt x₀ y = l.signAt x₀ x₀ :=
        ((l.continuousOn_signAt x₀ x₀ (mem_chart_source H x₀)).continuousAt
          ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))).eventually
          ((isOpen_discrete {l.signAt x₀ x₀}).mem_nhds rfl)
      obtain ⟨W₀, hW₀_nhds, hW₀_open, hx₀_W₀⟩ := eventually_nhds_iff.mp hsign
      let ψ : OpenPartialHomeomorph M E := (chartAt H x₀).trans I.interiorChart
      have hx₀_ψ : x₀ ∈ ψ.source :=
        ⟨mem_chart_source H x₀, by simpa [extChartAt] using hint_x₀⟩
      let W : Set M := W₀ ∩ ψ.source
      have hW_open : IsOpen W := hW₀_open.inter ψ.open_source
      have hx₀_W : x₀ ∈ W := ⟨hx₀_W₀, hx₀_ψ⟩
      have hW_ψ : W ⊆ ψ.source := inter_subset_right
      have hW_chart : W ⊆ (extChartAt I x₀).source := by
        rw [extChartAt_source]
        exact hW_ψ.trans inter_subset_left
      have hW_bdy : Disjoint W (I.boundary M) := by
        rw [Set.disjoint_left]
        intro y hy hyb
        exact ((I.isBoundaryPoint_iff_not_isInteriorPoint y).mp hyb)
          ((TauCeti.ModelWithCorners.isInteriorPoint_iff_mem_interior_range
            (by decide : (1 : WithTop ℕ∞) ≠ 0)
            (IsManifold.chart_mem_maximalAtlas (I := I) (n := 1) x₀)
            (by simpa [extChartAt_source] using hW_chart hy)).mpr
            (by simpa [ψ] using (hW_ψ hy).2))
      have hΩ_open : IsOpen (ψ '' W) := ψ.isOpen_image_of_subset_source hW_open hW_ψ
      let Ω_opens : Opens E := ⟨ψ '' W, hΩ_open⟩
      have hdim : Module.finrank ℝ E = k + 1 + m := by simpa [hm] using l.card_eq.symm
      let b_std := stdOrthonormalBasis ℝ E
      let b_or : OrthonormalBasis (Fin (k + 1 + m)) ℝ E := b_std.reindex (finCongr hdim)
      let b_n : OrthonormalBasis (Fin n) ℝ E := b_or.reindex (finCongr hm)
      let o_E : Orientation ℝ E (Fin (k + 1 + m)) := b_or.toBasis.orientation
      have hint_chart_zero : ∀ α_E : E [⋀^Fin m]→L[ℝ] ℝ,
          ∀ g : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
          tsupport g ⊆ Ω_opens →
          ∫ z, g z • ContinuousAlternatingMap.wedge (η.inChartAt x₀ z) α_E b_or.toBasis ∂volume =
            0 := by
        intro α_E g hg hgc hgs
        let K_M : Set M := ψ.symm '' tsupport g
        have hKM_comp : IsCompact K_M :=
          hgc.isCompact.image_of_continuousOn
            (ψ.continuousOn_symm.mono
              (hgs.trans ((image_mono hW_ψ).trans ψ.image_source_eq_target.subset)))
        have hKM_sub : K_M ⊆ W := by
          rintro y ⟨z, hz, rfl⟩
          obtain ⟨w, hw, rfl⟩ := hgs hz
          rwa [ψ.left_inv (hW_ψ hw)]
        obtain ⟨χ, hχ_smooth, hχ_one, hχ_comp, hχ_sub, _⟩ :=
          hKM_comp.exists_contMDiff_one_nhds_tsupport_subset I hW_open hKM_sub
        let φ_M : RoughForm I M ℝ m :=
          fun y ↦ χ y • (mpullback I 𝓘(ℝ, E) (extChartAt I x₀) (fun z ↦ g z • α_E)) y
        have hφ_smooth : IsSmoothForm I (⊤ : ℕ∞) φ_M :=
          isSmoothForm_smul_mpullback_extChartAt isOpen_univ
            ((hg.smul contDiff_const).contDiffOn) hχ_smooth
            (hχ_sub.trans (by simpa [extChartAt_source] using hW_chart))
        have hφ_supp : _root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) φ_M ⊆ _root_.tsupport χ :=
          _root_.tsupport_smul_subset_left χ (show M → E [⋀^Fin m]→L[ℝ] ℝ from _)
        have hφ_comp : IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) φ_M) :=
          hχ_comp.of_isClosed_subset (_root_.isClosed_tsupport _) hφ_supp
        have hφ_disj : Disjoint (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ) φ_M) (I.boundary M) :=
          hW_bdy.mono_left (hφ_supp.trans hχ_sub)
        let φ : compactlySupportedForms I M m :=
          ⟨⟨φ_M, isSmoothForm_mem_smoothBundleForms hφ_smooth⟩,
            (mem_compactlySupportedForms I).mpr hφ_comp⟩
        have h0 := hint_zero φ hφ_disj
        let Θ : RoughForm I M ℝ n := roughFormCast I hm (RoughForm.wedge η φ_M)
        have hΘ_supp : _root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) Θ ⊆ W := by
          rw [tsupport_roughForm_cast]
          exact (tsupport_wedge_subset_right_roughForm I η φ_M).trans (hφ_supp.trans hχ_sub)
        have hΘ_int : IntegrableTopForm Θ :=
          integrableTopForm_cast I hm
            (integrableTopForm_wedge_of_locallyIntegrableForm b_or.toBasis hη_loc
              (hφ_smooth.of_le (by simp)) hφ_comp)
        rw [integralTopForm_eq_chartIntegral l Θ hΘ_int x₀ (hΘ_supp.trans hW_chart),
          l.chartIntegral_eq_const_mul_unsigned Θ b_n.toBasis x₀ (l.signAt x₀ x₀)
            (fun y hy ↦ hW₀_nhds y (hΘ_supp hy).1), b_n.addHaar_eq_volume] at h0
        have hsign1 : (Orientation.signBasis l.modelOrientation b_n.toBasis : ℝ) ≠ 0 :=
          Int.cast_ne_zero.mpr (Orientation.signBasis l.modelOrientation b_n.toBasis).ne_zero
        have hsign2 : (l.signAt x₀ x₀ : ℝ) ≠ 0 :=
          Int.cast_ne_zero.mpr (l.signAt x₀ x₀).ne_zero
        have hint1 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hsign1 hsign2)
        refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).symm.trans hint1
        by_cases hzt : z ∈ (extChartAt I x₀).target
        · rw [RoughForm.signedInChartAt_apply, dite_eq_left hzt, RoughForm.inChartAt_apply]
          simp only [Θ, Units.val_one, Int.cast_one, one_mul, roughFormCast_apply,
            roughForm_wedge_apply_eq]
          have hbn_eq : ∀ i : Fin (k + 1 + m), b_n.toBasis (Fin.cast hm i) = b_or.toBasis i := by
            intro i; simp [b_n]
          have hwedge_eq : ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂
              (η ((extChartAt I x₀).symm z)) (φ_M ((extChartAt I x₀).symm z))
              ((fun i : Fin n ↦ mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z
                (b_n.toBasis i)) ∘ Fin.cast hm) =
              ContinuousAlternatingMap.wedge (η.inChartAt x₀ z) (g z • α_E) b_or.toBasis := by
            rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply,
              ContinuousAlternatingMap.pairedWedge_apply]
            congr 1
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            congr 2
            · rw [RoughForm.inChartAt_apply]
              exact congrArg (ContinuousLinearMap.mul ℝ ℝ)
                (congrArg (η ((extChartAt I x₀).symm z))
                  (funext fun i ↦ congrArg
                    (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z)
                    (hbn_eq (σ (Fin.castAdd m i)))))
            · have hp_in := RoughForm.inChartAt_mpullback_extChartAt
                (fun z' ↦ g z' • α_E) x₀ hzt
              have h1 := congrArg (fun f : E [⋀^Fin m]→L[ℝ] ℝ ↦
                f (fun i ↦ b_or.toBasis (σ (Fin.natAdd (k + 1) i)))) hp_in
              rw [RoughForm.inChartAt_apply] at h1
              have harg : (fun i : Fin m ↦
                    mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z
                      (b_n.toBasis (Fin.cast hm (σ (Fin.natAdd (k + 1) i))))) =
                  (fun i : Fin m ↦
                    mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z
                      (b_or.toBasis (σ (Fin.natAdd (k + 1) i)))) := by
                ext i
                exact congrArg (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z)
                  (hbn_eq _)
              change φ_M ((extChartAt I x₀).symm z) (fun i ↦
                  mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z
                    (b_n.toBasis (Fin.cast hm (σ (Fin.natAdd (k + 1) i))))) = _
              rw [harg]
              by_cases hzg : z ∈ tsupport g
              · have hy_KM : (extChartAt I x₀).symm z ∈ K_M :=
                  ⟨z, hzg, by simp [ψ, extChartAt]⟩
                simp only [φ_M, _root_.smul_apply, smul_eq_mul]
                rw [hχ_one.self_of_nhdsSet _ hy_KM, one_mul]
                exact h1
              · have hgz0 : g z = 0 := image_eq_zero_of_notMem_tsupport hzg
                simp only [φ_M, _root_.smul_apply, smul_eq_mul, hgz0, zero_smul]
                  at h1 ⊢
                rw [h1]
                simp
          rw [hwedge_eq, ContinuousAlternatingMap.wedge_smul_right,
            _root_.smul_apply]
        · rw [RoughForm.signedInChartAt_apply, dite_eq_right hzt]
          have hzg0 : g z = 0 := image_eq_zero_of_notMem_tsupport fun hzg ↦ by
            obtain ⟨y, hy, rfl⟩ := hgs hzg
            have hψy : ψ y = extChartAt I x₀ y := by simp [ψ, extChartAt]
            rw [hψy] at hzt
            exact hzt ((extChartAt I x₀).map_source (hW_chart hy))
          simp [hzg0]
      have hη_in_loc : LocallyIntegrableOn (η.inChartAt x₀) Ω_opens volume := by
        rw [locallyIntegrableOn_iff Ω_opens.isOpen.isLocallyClosed]
        intro K_E hKE_sub hKE_comp
        let K_M : Set M := ψ.symm '' K_E
        have hKM_comp : IsCompact K_M :=
          hKE_comp.image_of_continuousOn
            (ψ.continuousOn_symm.mono
              (hKE_sub.trans ((image_mono hW_ψ).trans ψ.image_source_eq_target.subset)))
        have hKM_sub : K_M ⊆ W := by
          rintro y ⟨z, hz, rfl⟩
          obtain ⟨w, hw, rfl⟩ := hKE_sub hz
          rwa [ψ.left_inv (hW_ψ hw)]
        have hKE_eq : K_E = (extChartAt I x₀) '' K_M := by
          ext z
          constructor
          · intro hz
            obtain ⟨y, hy, rfl⟩ := hKE_sub hz
            exact ⟨y, ⟨ψ y, hz, ψ.left_inv (hW_ψ hy)⟩, by simp [ψ, extChartAt]⟩
          · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
            obtain ⟨u, hu, rfl⟩ := hKE_sub hw
            have hlu : ψ.symm (ψ u) = u := ψ.left_inv (hW_ψ hu)
            have hpu : extChartAt I x₀ (ψ.symm (ψ u)) = ψ u := by
              rw [hlu]
              simp [ψ, extChartAt]
            rwa [hpu]
        have him_KE : MeasurableSet ((extChartAt I x₀) '' K_M) :=
          hKE_eq ▸ hKE_comp.measurableSet
        have haesm : AEStronglyMeasurable (η.inChartAt x₀) (volume.restrict K_E) := by
          rw [hKE_eq]
          have h1 := aestronglyMeasurable_inChartAt_on x₀ hη_loc (hKM_sub.trans hW_chart) him_KE
          exact h1.mono_ac (Measure.AbsolutelyContinuous.restrict
            (Measure.absolutelyContinuous_isAddHaarMeasure volume (Module.finBasis ℝ E).addHaar) _)
        let e₀ := trivializationAt E (TangentSpace I) x₀
        have hcont_f : ∀ i : Fin (Module.finrank ℝ E),
            ContinuousOn (fun y : M ↦ ‖e₀.symmL ℝ y (b_std i)‖) K_M := by
          intro i
          have hloc_c : ContinuousOn (fun y : M ↦ TotalSpace.mk' E y
              (e₀.localFrame b_std.toBasis i y)) e₀.baseSet :=
            (e₀.contMDiffOn_localFrame_baseSet (I := I) (n := 1) b_std.toBasis _).continuousOn
          have hnorm_c : ContinuousOn (fun y : M ↦
              ‖e₀.localFrame b_std.toBasis i y‖) e₀.baseSet :=
            (TauCeti.continuous_norm_bundle E (fun y : M ↦ TangentSpace I y)).comp_continuousOn
              hloc_c
          refine (hnorm_c.mono (by
            have h1 := hKM_sub.trans hW_chart
            rwa [extChartAt_source] at h1)).congr fun y hy ↦ ?_
          have hye : y ∈ e₀.baseSet := by
            have h1 := hW_chart (hKM_sub hy)
            rwa [extChartAt_source] at h1
          change ‖e₀.symmL ℝ y (b_std i)‖ = ‖e₀.localFrame b_std.toBasis i y‖
          rw [e₀.localFrame_apply_of_mem_baseSet b_std.toBasis hye,
            TauCeti.Manifold.basisAt_apply b_std.toBasis hye]
          rfl
        obtain ⟨Cf, hCf0, hCf⟩ : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ i : Fin (Module.finrank ℝ E), ∀ y ∈ K_M,
            ‖e₀.symmL ℝ y (b_std i)‖ ≤ Cf := by
          rcases K_M.eq_empty_or_nonempty with hce | hcne
          · exact ⟨0, le_rfl, fun _ y hy ↦ (hce ▸ hy).elim⟩
          · have hfin_ne : Nonempty (Fin (Module.finrank ℝ E)) :=
              ⟨⟨0, by omega⟩⟩
            choose Ci hCi using fun i : Fin (Module.finrank ℝ E) ↦
              hKM_comp.exists_bound_of_continuousOn (hcont_f i)
            refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun i ↦ max (Ci i) 0),
              le_trans (le_max_right _ _) (Finset.le_sup' (fun i ↦ max (Ci i) 0)
                (Finset.mem_univ (Classical.arbitrary _))), fun i y hy ↦ ?_⟩
            have h1 := hCi i y hy
            rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
            exact h1.trans ((le_max_left _ _).trans (Finset.le_sup' (fun i ↦ max (Ci i) 0)
              (Finset.mem_univ i)))
        obtain ⟨md, hmd, hdens⟩ : ∃ md : ℝ, 0 < md ∧ ∀ y ∈ K_M,
            md ≤ chartVolumeDensity (I := I) x₀ y := by
          rcases K_M.eq_empty_or_nonempty with hce | hcne
          · exact ⟨1, one_pos, fun y hy ↦ (hce ▸ hy).elim⟩
          · have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
            have : IsContMDiffRiemannianBundle I 0 E (fun y : M ↦ TangentSpace I y) :=
              IsContinuousRiemannianBundle.toIsContMDiffZero
            have hcont_d : ContinuousOn (chartVolumeDensity (I := I) x₀) K_M :=
              (contMDiffOn_chartVolumeDensity (I := I) (n := 0) x₀).continuousOn.mono
                (by
                  have h1 := hKM_sub.trans hW_chart
                  rwa [extChartAt_source] at h1)
            obtain ⟨y_min, hy_min, hmin⟩ := hKM_comp.exists_isMinOn hcne hcont_d
            exact ⟨chartVolumeDensity (I := I) x₀ y_min,
              chartVolumeDensity_pos x₀ (by
                have h1 := hW_chart (hKM_sub hy_min)
                rwa [extChartAt_source] at h1),
              fun y hy ↦ hmin hy⟩
        let C_op : ℝ := ‖(alternatingFormEquiv E (k + 1)).toContinuousLinearMap‖ *
          (Finset.univ.sum fun _ : Fin (Module.finrank ℝ E) ↦ Cf) ^ (k + 1)
        have hCop_nn : 0 ≤ C_op := by positivity
        have hpt : ∀ y ∈ K_M, ‖η.inChartAt x₀ (extChartAt I x₀ y)‖ ≤
            C_op * ‖RoughForm.toModelExterior η y‖ := by
          intro y hy
          have hy' : y ∈ (extChartAt I x₀).source := hW_chart (hKM_sub hy)
          have hlin : ∀ v : E,
              ‖e₀.symmL ℝ y v‖ ≤
                (Finset.univ.sum fun _ : Fin (Module.finrank ℝ E) ↦ Cf) * ‖v‖ := by
            intro v
            have hexp : v = ∑ r : Fin (Module.finrank ℝ E), b_std.repr v r • b_std r :=
              (b_std.sum_repr v).symm
            conv_lhs => rw [hexp, map_sum]
            refine (norm_sum_le _ _).trans ?_
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [map_smul, norm_smul, Real.norm_eq_abs]
            have hcoeff : |b_std.repr v r| ≤ ‖v‖ := by
              rw [b_std.repr_apply_apply]
              simpa [b_std.orthonormal.1 r] using abs_real_inner_le_norm (b_std r) v
            have hfr : ‖e₀.symmL ℝ y (b_std r)‖ ≤ Cf := hCf r y hy
            rw [mul_comm Cf ‖v‖]
            exact mul_le_mul hcoeff hfr (norm_nonneg _) (norm_nonneg _)
          refine ContinuousAlternatingMap.opNorm_le_bound
            (η.inChartAt x₀ (extChartAt I x₀ y)) (by positivity) fun v ↦ ?_
          rw [roughForm_inChartAt_extChartAt' η x₀ hy' v]
          refine (ContinuousAlternatingMap.le_opNorm (η y) _).trans ?_
          have hη_n := norm_roughForm_le_opNorm_toModelExterior η y
          have hprod : (∏ i : Fin (k + 1), ‖e₀.symmL ℝ y (v i)‖) ≤
              (Finset.univ.sum fun _ : Fin (Module.finrank ℝ E) ↦ Cf) ^ (k + 1) *
                ∏ i : Fin (k + 1), ‖v i‖ := by
            calc (∏ i : Fin (k + 1), ‖e₀.symmL ℝ y (v i)‖)
                ≤ ∏ i : Fin (k + 1),
                    ((Finset.univ.sum fun _ : Fin (Module.finrank ℝ E) ↦ Cf) * ‖v i‖) :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hlin (v i))
              _ = (Finset.univ.sum fun _ : Fin (Module.finrank ℝ E) ↦ Cf) ^ (k + 1) *
                    ∏ i : Fin (k + 1), ‖v i‖ := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
          calc ‖η y‖ * ∏ i : Fin (k + 1), ‖e₀.symmL ℝ y (v i)‖
              ≤ (‖(alternatingFormEquiv E (k + 1)).toContinuousLinearMap‖ *
                  ‖RoughForm.toModelExterior η y‖) *
                  ((Finset.univ.sum fun _ : Fin (Module.finrank ℝ E) ↦ Cf) ^ (k + 1) *
                    ∏ i : Fin (k + 1), ‖v i‖) :=
                  mul_le_mul hη_n hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                    (by positivity)
            _ = C_op * ‖RoughForm.toModelExterior η y‖ * ∏ i : Fin (k + 1), ‖v i‖ := by
                  simp only [C_op]; ring
        have hint_η_KM : IntegrableOn (fun y ↦ RoughForm.toModelExterior η y) K_M
            (riemannianVolume I M) :=
          hη_loc.integrableOn_isCompact hKM_comp
        refine ⟨haesm, ?_⟩
        rw [hKE_eq]
        have hvol_eq : (volume : Measure E) =
            Measure.addHaarScalarFactor (volume : Measure E) (Module.finBasis ℝ E).addHaar •
              (Module.finBasis ℝ E).addHaar :=
          Measure.isAddLeftInvariant_eq_smul (volume : Measure E) (Module.finBasis ℝ E).addHaar
        rw [HasFiniteIntegral, hvol_eq, Measure.restrict_smul, lintegral_smul_measure]
        have hle_lint :
            ∫⁻ z in (extChartAt I x₀) '' K_M, ‖η.inChartAt x₀ z‖ₑ ∂(Module.finBasis ℝ E).addHaar ≤
            ENNReal.ofReal (C_op * md⁻¹) *
              ∫⁻ y in K_M, ‖RoughForm.toModelExterior η y‖ₑ ∂riemannianVolume I M := by
          have h1 :
              ∫⁻ z in (extChartAt I x₀) '' K_M, ‖η.inChartAt x₀ z‖ₑ ∂(Module.finBasis ℝ E).addHaar ≤
              ∫⁻ z in (extChartAt I x₀) '' K_M,
                ENNReal.ofReal (chartVolumeDensity (I := I) x₀ ((extChartAt I x₀).symm z)) *
                  (ENNReal.ofReal (C_op * md⁻¹) *
                    ‖RoughForm.toModelExterior η ((extChartAt I x₀).symm z)‖ₑ)
                ∂(Module.finBasis ℝ E).addHaar := by
            refine setLIntegral_mono' him_KE ?_
            rintro z ⟨y, hy, rfl⟩
            have hy' : y ∈ (extChartAt I x₀).source := hW_chart (hKM_sub hy)
            rw [(extChartAt I x₀).left_inv hy']
            have hhd : 1 ≤ ENNReal.ofReal (chartVolumeDensity (I := I) x₀ y) *
                ENNReal.ofReal md⁻¹ := by
              rw [← ENNReal.ofReal_mul (chartVolumeDensity_nonneg x₀ y), ENNReal.one_le_ofReal,
                ← div_eq_mul_inv, one_le_div hmd]
              exact hdens y hy
            have hb1 : ‖η.inChartAt x₀ (extChartAt I x₀ y)‖ₑ ≤
                ENNReal.ofReal C_op * ‖RoughForm.toModelExterior η y‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hCop_nn]
              exact ENNReal.ofReal_le_ofReal (hpt y hy)
            calc ‖η.inChartAt x₀ (extChartAt I x₀ y)‖ₑ
                ≤ ENNReal.ofReal C_op * ‖RoughForm.toModelExterior η y‖ₑ := hb1
              _ = 1 * (ENNReal.ofReal C_op * ‖RoughForm.toModelExterior η y‖ₑ) := (one_mul _).symm
              _ ≤ (ENNReal.ofReal (chartVolumeDensity (I := I) x₀ y) * ENNReal.ofReal md⁻¹) *
                  (ENNReal.ofReal C_op * ‖RoughForm.toModelExterior η y‖ₑ) :=
                  mul_le_mul_of_nonneg_right hhd bot_le
              _ = ENNReal.ofReal (chartVolumeDensity (I := I) x₀ y) *
                  (ENNReal.ofReal (C_op * md⁻¹) * ‖RoughForm.toModelExterior η y‖ₑ) := by
                  rw [ENNReal.ofReal_mul hCop_nn]; ring
          refine h1.trans ?_
          rw [← setLIntegral_riemannianVolume_of_subset
            (by simpa only [extChartAt_source] using hKM_sub.trans hW_chart)
            hKM_comp.measurableSet
            (fun y ↦ ENNReal.ofReal (C_op * md⁻¹) * ‖RoughForm.toModelExterior η y‖ₑ),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top
          (hle_lint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_η_KM.2))
      have hinner_zero : ∀ y_ext : ⋀[ℝ]^(k + 1) E,
          ∀ᵐ z ∂volume.restrict Ω_opens, ⟪(alternatingFormEquiv E (k + 1)).symm
            (η.inChartAt x₀ z), y_ext⟫_ℝ = 0 := by
        intro y_ext
        let _ : Fact (Module.finrank ℝ E = k + 1 + m) := ⟨hdim⟩
        let β : E [⋀^Fin (k + 1)]→L[ℝ] ℝ := alternatingFormEquiv E (k + 1) y_ext
        let α_E : E [⋀^Fin m]→L[ℝ] ℝ := o_E.formHodgeStar hdim.symm β
        have hvol_ne : o_E.volumeForm (b_or.toBasis ∘ finCongr (hdim.symm.trans hdim)) ≠ 0 := by
          have habs := o_E.abs_volumeForm_apply_eq_sqrt_det_gram
            (b_or.toBasis ∘ finCongr (hdim.symm.trans hdim))
          have horth : Orthonormal ℝ (b_or.toBasis ∘ finCongr (hdim.symm.trans hdim)) := by
            simp
          rw [Matrix.gram_eq_one_iff_orthonormal.mpr horth, Matrix.det_one, Real.sqrt_one] at habs
          exact abs_ne_zero.mp (by rw [habs]; exact one_ne_zero)
        have hloc_w : LocallyIntegrableOn
            (fun z ↦ ContinuousAlternatingMap.wedge (η.inChartAt x₀ z) α_E b_or.toBasis)
            Ω_opens volume := by
          have hL : (fun z ↦ ContinuousAlternatingMap.wedge (η.inChartAt x₀ z) α_E b_or.toBasis) =
              (ContinuousAlternatingMap.wedgeApplyCLM (k := k + 1) (l := m)
                ⇑b_or.toBasis α_E) ∘ η.inChartAt x₀ := by
            ext1 z; simp [ContinuousAlternatingMap.wedgeApplyCLM_apply]
          rw [hL]
          exact (ContinuousAlternatingMap.wedgeApplyCLM (k := k + 1) (l := m)
            ⇑b_or.toBasis α_E).locallyIntegrableOn_comp hη_in_loc
        have hae_w := (ae_restrict_iff' Ω_opens.isOpen.measurableSet).2
          (Ω_opens.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc_w
            (hint_chart_zero α_E))
        filter_upwards [hae_w] with z hz
        rw [Orientation.wedge_formHodgeStar_apply, alternatingFormInner_apply,
          LinearEquiv.symm_apply_apply] at hz
        exact (mul_eq_zero.mp hz).resolve_right hvol_ne
      let B := b_std.exteriorPower (k + 1)
      have hall_z : ∀ᵐ z ∂volume.restrict Ω_opens, η.inChartAt x₀ z = 0 := by
        filter_upwards [ae_all_iff.mpr fun s ↦ hinner_zero (B s)] with z hz
        apply (alternatingFormEquiv E (k + 1)).symm.injective
        rw [map_zero]
        exact B.repr.injective (by
          ext s
          rw [B.repr_apply_apply, map_zero, real_inner_comm]
          exact hz s)
      have himg_sub : (extChartAt I x₀) '' (S ∩ W) ⊆
          Ω_opens ∩ {z : E | η.inChartAt x₀ z ≠ 0} := by
        rintro z ⟨y, ⟨hyS, hyW⟩, rfl⟩
        have hz_Ω : extChartAt I x₀ y ∈ Ω_opens :=
          ⟨y, hyW, by simp [ψ, extChartAt]⟩
        refine ⟨hz_Ω, fun hin0 ↦ hyS ?_⟩
        ext u
        let e₀ := trivializationAt E (TangentSpace I) x₀
        let v : Fin (k + 1) → E := fun i ↦ (e₀ ⟨y, u i⟩).2
        have hye : y ∈ e₀.baseSet := by
          have h1 := hW_chart hyW
          rwa [extChartAt_source] at h1
        have h1 := congrArg (fun f : E [⋀^Fin (k + 1)]→L[ℝ] ℝ ↦ f v) hin0
        rw [roughForm_inChartAt_extChartAt' η x₀ (hW_chart hyW) v] at h1
        have hu_eq : (fun i ↦ e₀.symmL ℝ y (v i)) = u := by
          ext1 i
          rw [e₀.symmL_apply hye]
          exact e₀.symm_apply_apply_mk hye (u i)
        rwa [hu_eq] at h1
      have hall_z' : volume ((Ω_opens : Set E) ∩ {z : E | η.inChartAt x₀ z ≠ 0}) = 0 := by
        have h1 := ae_iff.mp ((ae_restrict_iff' Ω_opens.isOpen.measurableSet).mp hall_z)
        have hset : (Ω_opens : Set E) ∩ {z : E | η.inChartAt x₀ z ≠ 0} =
            {a | ¬(a ∈ (Ω_opens : Set E) → η.inChartAt x₀ a = 0)} := by
          ext z
          simp [not_imp]
        rw [hset]
        exact h1
      have hvol0 : volume ((extChartAt I x₀) '' (S ∩ W)) = 0 :=
        measure_mono_null himg_sub hall_z'
      rw [← b_std.addHaar_eq_volume] at hvol0
      refine ⟨W, hW_open, hx₀_W, ?_⟩
      exact (riemannianVolume_eq_zero_iff_image_of_subset
        (inter_subset_right.trans hW_chart) b_std.toBasis.addHaar).mpr hvol0
    have hloc_null' : ∀ x₀ : ↑(I.boundary M)ᶜ,
        ∃ W : Set M, IsOpen W ∧ x₀.val ∈ W ∧ riemannianVolume I M (S ∩ W) = 0 :=
      fun x₀ ↦ hloc_null x₀.val x₀.property
    choose W hWopen hx₀W hWnull using hloc_null'
    obtain ⟨t, htc, htcov⟩ := TopologicalSpace.isOpen_iUnion_countable W hWopen
    have hS_sub : S ⊆ I.boundary M ∪ ⋃ x ∈ t, S ∩ W x := by
      intro y hy
      by_cases hyb : y ∈ I.boundary M
      · exact Or.inl hyb
      · have hyU : y ∈ ⋃ x : ↑(I.boundary M)ᶜ, W x :=
          mem_iUnion.mpr ⟨⟨y, hyb⟩, hx₀W ⟨y, hyb⟩⟩
        rw [← htcov] at hyU
        obtain ⟨x, hxt, hyW⟩ := mem_iUnion₂.mp hyU
        exact Or.inr (mem_iUnion₂.mpr ⟨x, hxt, hy, hyW⟩)
    refine measure_mono_null hS_sub (measure_union_null
      (isNullSet_boundary (I := I)).riemannianVolume_eq_zero
      ((measure_biUnion_null_iff htc).mpr fun x _ ↦ hWnull x))

/-! ### Manifold Distributional Exterior Derivative and Closed/Exact Submodules -/

section ManifoldFormLpExtDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [T2Space M] [LocallyCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [IsManifold I 2 M] [T2Space M] [LocallyCompactSpace M] in
/-- An element `ω : ManifoldFormLp I M k p` has a distributional exterior derivative in
`ManifoldFormLp` if there exists `η : ManifoldFormLp I M (k + 1) p` with
`HasManifoldDistributionalExtDeriv o (ManifoldFormLp.toRoughForm ω)
(ManifoldFormLp.toRoughForm η)`. -/
def ManifoldFormLp.HasDistExtDeriv {n : ℕ} (o : Manifold.Orientation I M (Fin n))
    {k : ℕ} {p : ℝ≥0∞} (ω : ManifoldFormLp I M k p) : Prop :=
  ∃ η : ManifoldFormLp I M (k + 1) p,
    HasManifoldDistributionalExtDeriv o
      (ManifoldFormLp.toRoughForm ω) (ManifoldFormLp.toRoughForm η)

omit [IsManifold I 2 M] [T2Space M] [LocallyCompactSpace M] in
/-- The distributional exterior derivative of `ω : ManifoldFormLp I M k p` as an element of
`ManifoldFormLp I M (k + 1) p` (taking default `0` when
`¬ ManifoldFormLp.HasDistExtDeriv o ω`). -/
def ManifoldFormLp.distExtDeriv {n : ℕ} (o : Manifold.Orientation I M (Fin n))
    {k : ℕ} {p : ℝ≥0∞} (ω : ManifoldFormLp I M k p) : ManifoldFormLp I M (k + 1) p := by
  classical
  exact if h : ManifoldFormLp.HasDistExtDeriv o ω then h.choose else 0

omit [T2Space M] [LocallyCompactSpace M] in
lemma manifoldFormLp_toRoughForm_zero (k : ℕ) (p : ℝ≥0∞) :
    ∀ᵐ x ∂riemannianVolume I M,
      (0 : RoughForm I M ℝ k) x = ManifoldFormLp.toRoughForm (0 : ManifoldFormLp I M k p) x := by
  filter_upwards [Lp.coeFn_zero ↥(⋀[ℝ]^k E) p (riemannianVolume I M)] with x hx
  rw [ManifoldFormLp.toRoughForm_apply, hx]
  simp

omit [T2Space M] [LocallyCompactSpace M] in
lemma manifoldFormLp_toRoughForm_add {k : ℕ} {p : ℝ≥0∞}
    (ω₁ ω₂ : ManifoldFormLp I M k p) :
    ∀ᵐ x ∂riemannianVolume I M,
      (ManifoldFormLp.toRoughForm ω₁ + ManifoldFormLp.toRoughForm ω₂) x =
        ManifoldFormLp.toRoughForm (ω₁ + ω₂) x := by
  filter_upwards [Lp.coeFn_add ω₁ ω₂] with x hx
  rw [ManifoldFormLp.toRoughForm_apply, hx]
  simp [ManifoldFormLp.toRoughForm_apply]

omit [T2Space M] [LocallyCompactSpace M] in
lemma manifoldFormLp_toRoughForm_smul {k : ℕ} {p : ℝ≥0∞}
    (c : ℝ) (ω : ManifoldFormLp I M k p) :
    ∀ᵐ x ∂riemannianVolume I M,
      (c • ManifoldFormLp.toRoughForm ω) x = ManifoldFormLp.toRoughForm (c • ω) x := by
  filter_upwards [Lp.coeFn_smul c ω] with x hx
  rw [ManifoldFormLp.toRoughForm_apply, hx]
  simp [ManifoldFormLp.toRoughForm_apply]

omit [T2Space M] [LocallyCompactSpace M] in
theorem ManifoldFormLp.hasDistExtDeriv_distExtDeriv {n : ℕ}
    (o : Manifold.Orientation I M (Fin n)) {k : ℕ} {p : ℝ≥0∞}
    {ω : ManifoldFormLp I M k p} (h : ManifoldFormLp.HasDistExtDeriv o ω) :
    HasManifoldDistributionalExtDeriv o
      (ManifoldFormLp.toRoughForm ω)
      (ManifoldFormLp.toRoughForm (ManifoldFormLp.distExtDeriv o ω)) := by
  classical
  rw [ManifoldFormLp.distExtDeriv, dite_eq_left h]
  exact h.choose_spec

theorem ManifoldFormLp.distExtDeriv_eq_of_hasDistExtDeriv [IsManifold I ⊤ M]
    {n : ℕ} (o : Manifold.Orientation I M (Fin n)) {k : ℕ} {p : ℝ≥0∞}
    {ω : ManifoldFormLp I M k p} {η : ManifoldFormLp I M (k + 1) p}
    (h : HasManifoldDistributionalExtDeriv o
      (ManifoldFormLp.toRoughForm ω) (ManifoldFormLp.toRoughForm η)) :
    ManifoldFormLp.distExtDeriv o ω = η := by
  have h' : ManifoldFormLp.HasDistExtDeriv o ω := ⟨η, h⟩
  have hae := (ManifoldFormLp.hasDistExtDeriv_distExtDeriv o h').ae_eq h
  refine Lp.ext (hae.mono fun x hx ↦ ?_)
  rw [← ManifoldFormLp.toModelExterior_toRoughForm (I := I) (M := M)
      (ManifoldFormLp.distExtDeriv o ω) x,
    ← ManifoldFormLp.toModelExterior_toRoughForm (I := I) (M := M) η x]
  exact RoughForm.toModelExterior_congr hx

omit [T2Space M] [LocallyCompactSpace M] in
/-- The `W^{d, p}` graph norm `‖ω‖_{L^p} + ‖dω‖_{L^p}` on `ManifoldFormLp I M k p`. -/
def ManifoldFormWppNorm {n : ℕ} (o : Manifold.Orientation I M (Fin n)) {k : ℕ} {p : ℝ≥0∞}
    (ω : ManifoldFormLp I M k p) : ℝ :=
  ‖ω‖ + ‖ManifoldFormLp.distExtDeriv o ω‖

omit [T2Space M] [LocallyCompactSpace M] in
theorem ManifoldFormWppNorm_def {n : ℕ} (o : Manifold.Orientation I M (Fin n)) {k : ℕ} {p : ℝ≥0∞}
    (ω : ManifoldFormLp I M k p) :
    ManifoldFormWppNorm o ω = ‖ω‖ + ‖ManifoldFormLp.distExtDeriv o ω‖ :=
  rfl

omit [T2Space M] [LocallyCompactSpace M] in
@[simp]
theorem ManifoldFormWppNorm_nonneg {n : ℕ} (o : Manifold.Orientation I M (Fin n)) {k : ℕ}
    {p : ℝ≥0∞} (ω : ManifoldFormLp I M k p) :
    0 ≤ ManifoldFormWppNorm o ω := by
  rw [ManifoldFormWppNorm_def, Lp.norm_def, Lp.norm_def]
  exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

variable (I M) in
/-- The submodule `Z^k_p(M)` of closed `L^p` differential `k`-forms on `(M, o)`. -/
def ManifoldClosedFormLp {n : ℕ} (o : Manifold.Orientation I M (Fin n)) (k : ℕ) (p : ℝ≥0∞) :
    Submodule ℝ (ManifoldFormLp I M k p) where
  carrier := {ω : ManifoldFormLp I M k p |
    HasManifoldDistributionalExtDeriv o (ManifoldFormLp.toRoughForm ω) 0}
  zero_mem' := by
    change HasManifoldDistributionalExtDeriv o
      (ManifoldFormLp.toRoughForm (0 : ManifoldFormLp I M k p)) 0
    have h0 : ∀ᵐ x ∂riemannianVolume I M,
        (0 : RoughForm I M ℝ (k + 1)) x = (0 : RoughForm I M ℝ (k + 1)) x :=
      ae_of_all _ fun _ ↦ rfl
    exact (HasManifoldDistributionalExtDeriv.zero o k).congr_ae
      (manifoldFormLp_toRoughForm_zero k p) h0
  add_mem' {ω₁ ω₂} h₁ h₂ := by
    change HasManifoldDistributionalExtDeriv o
      (ManifoldFormLp.toRoughForm (ω₁ + ω₂)) 0
    exact (h₁.add h₂).congr_ae (manifoldFormLp_toRoughForm_add ω₁ ω₂) (by simp)
  smul_mem' c {ω} h := by
    change HasManifoldDistributionalExtDeriv o
      (ManifoldFormLp.toRoughForm (c • ω)) 0
    exact (h.smul c).congr_ae (manifoldFormLp_toRoughForm_smul c ω) (by simp)

@[simp]
theorem mem_manifoldClosedFormLp_iff
    {n : ℕ} (o : Manifold.Orientation I M (Fin n)) (k : ℕ) (p : ℝ≥0∞)
    (ω : ManifoldFormLp I M k p) :
    ω ∈ ManifoldClosedFormLp I M o k p ↔
      HasManifoldDistributionalExtDeriv o (ManifoldFormLp.toRoughForm ω) 0 :=
  Iff.rfl

variable (I M) in
/-- The submodule `B^k_p(M)` of exact `L^p` differential `k`-forms on `(M, o)`, with
`B^0_p(M) = ⊥` and `B^(k+1)_p(M) = {dθ | θ ∈ W^{d,p}_k(M)}`. -/
def ManifoldExactFormLp {n : ℕ} (o : Manifold.Orientation I M (Fin n)) :
    (k : ℕ) → (p : ℝ≥0∞) → Submodule ℝ (ManifoldFormLp I M k p)
  | 0, _ => ⊥
  | k + 1, p =>
    { carrier := {ω : ManifoldFormLp I M (k + 1) p |
        ∃ θ : ManifoldFormLp I M k p,
          HasManifoldDistributionalExtDeriv o
            (ManifoldFormLp.toRoughForm θ) (ManifoldFormLp.toRoughForm ω)}
      zero_mem' := ⟨0, (HasManifoldDistributionalExtDeriv.zero o k).congr_ae
        (manifoldFormLp_toRoughForm_zero k p)
        (manifoldFormLp_toRoughForm_zero (k + 1) p)⟩
      add_mem' := by
        rintro ω₁ ω₂ ⟨θ₁, h₁⟩ ⟨θ₂, h₂⟩
        exact ⟨θ₁ + θ₂, (h₁.add h₂).congr_ae
          (manifoldFormLp_toRoughForm_add θ₁ θ₂)
          (manifoldFormLp_toRoughForm_add ω₁ ω₂)⟩
      smul_mem' := by
        rintro c ω ⟨θ, h⟩
        exact ⟨c • θ, (h.smul c).congr_ae
          (manifoldFormLp_toRoughForm_smul c θ)
          (manifoldFormLp_toRoughForm_smul c ω)⟩ }

@[simp]
theorem manifoldExactFormLp_zero
    {n : ℕ} (o : Manifold.Orientation I M (Fin n)) (p : ℝ≥0∞) :
    ManifoldExactFormLp I M o 0 p = ⊥ :=
  rfl

@[simp]
theorem mem_manifoldExactFormLp_succ_iff
    {n : ℕ} (o : Manifold.Orientation I M (Fin n)) (k : ℕ) (p : ℝ≥0∞)
    (ω : ManifoldFormLp I M (k + 1) p) :
    ω ∈ ManifoldExactFormLp I M o (k + 1) p ↔
      ∃ θ : ManifoldFormLp I M k p,
        HasManifoldDistributionalExtDeriv o
          (ManifoldFormLp.toRoughForm θ) (ManifoldFormLp.toRoughForm ω) :=
  Iff.rfl

/-- Every exact `L^p` form on `(M, o)` is closed (`B^k_p(M) ≤ Z^k_p(M)`). -/
theorem manifoldExactFormLp_le_manifoldClosedFormLp
    {n : ℕ} (o : Manifold.Orientation I M (Fin n)) (k : ℕ) (p : ℝ≥0∞) :
    ManifoldExactFormLp I M o k p ≤ ManifoldClosedFormLp I M o k p := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    rintro ω ⟨θ, hθ⟩
    exact hθ.extDeriv_eq_zero

end ManifoldFormLpExtDeriv

end FormSobolev
