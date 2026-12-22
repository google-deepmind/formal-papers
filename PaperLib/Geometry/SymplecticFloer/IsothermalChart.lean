module

public import PaperLib.Geometry.SymplecticFloer.CurveRegularity
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.Complex.Orientation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.Beltrami.Holder
public import TauCeti.Analysis.Complex.Beltrami.Linear
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.OpenSubset
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm

import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Complex.Beltrami.Isothermal
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Isothermal coordinates and localized symplectic area on almost complex surfaces

This module provides two geometric foundations for Gromov's compactness theorem:

1. **Smooth orientation-preserving isothermal charts** (`TauCeti.exists_isothermalChart`) on any
   boundaryless smooth oriented almost complex surface `(C, j, o)`, obtained by pulling back `j` to
   a chart on `ℂ` and applying `TauCeti.Beltrami.exists_centered_smooth_isothermal_chart`.
2. **Localized symplectic area identities and monotonicity**
   (`TauCeti.integralTopForm_funSMul_eq_setIntegral_complexAreaDensity`,
   `TauCeti.integralTopForm_funSMul_add_sum_setIntegral_le`) relating manifold top-form integrals
   on `(C, j, o)` to planar area-density integrals in isothermal charts.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Module Set Topology
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold NNReal Topology

namespace TauCeti

/-! ### Standard complex structure, orientation, and area density on `ℂ` -/

/-- The standard smooth almost complex structure `v ↦ I * v` on `ℂ`. -/
def complexAlmostComplexStructure : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ) ℂ :=
  (AlmostComplexStructure.ofComplexModule ℂ).constSmooth

@[simp]
theorem complexAlmostComplexStructure_apply (z v : ℂ) :
    complexAlmostComplexStructure z v = Complex.I * v := by
  simp [complexAlmostComplexStructure, AlmostComplexStructure.constSmooth_apply,
    AlmostComplexStructure.ofComplexModule_apply]
  rfl

/-- The standard constant manifold orientation on `ℂ` induced by `Complex.orientation`. -/
def complexManifoldOrientationIsothermalChart : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ (Fin 2) :=
  Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
    (by simp [Complex.finrank_real_complex])

@[simp]
theorem orientationAt_complexManifoldOrientation_isothermal_chart (z : ℂ) :
    complexManifoldOrientationIsothermalChart.orientationAt z = Complex.orientation :=
  Manifold.Orientation.orientationAt_model Complex.orientation _ z

/-- The canonical top-form integral on `ℂ` of a compactly supported `C⁰` 2-form is the Lebesgue
integral of its value on `![1, I]`. -/
theorem integralTopForm_complexManifoldOrientation {φ : RoughForm 𝓘(ℝ, ℂ) ℂ ℝ 2}
    (hφ : IsSmoothForm 𝓘(ℝ, ℂ) 0 φ)
    (hc : IsCompact (_root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) φ)) :
    integralTopForm complexManifoldOrientationIsothermalChart φ =
      ∫ z : ℂ, φ z ![(1 : ℂ), Complex.I] := by
  rw [complexManifoldOrientationIsothermalChart,
    integralTopForm_model_eq_integral Complex.orientation _ hφ hc Complex.basisOneI rfl,
    Complex.addHaar_basisOneI]
  congr 1
  ext z
  congr 1
  ext i
  fin_cases i <;> simp [Complex.basisOneI]

section AreaDensity

variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

/-- The planar symplectic area density `σ_{f(z)}(df_z(1), df_z(I))` of a map `f : ℂ → M`. -/
def complexAreaDensity (σ : SmoothTwoForm I' M) (f : ℂ → M) (z : ℂ) : ℝ :=
  SmoothBundleForm.eval₂ σ (f z)
    (mfderiv 𝓘(ℝ, ℂ) I' f z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I' f z Complex.I)

/-- Definitional unfolding lemma for `complexAreaDensity`. -/
theorem complexAreaDensity_def (σ : SmoothTwoForm I' M) (f : ℂ → M) (z : ℂ) :
    complexAreaDensity σ f z =
      SmoothBundleForm.eval₂ σ (f z)
        (mfderiv 𝓘(ℝ, ℂ) I' f z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I' f z Complex.I) := by
  rw [complexAreaDensity]

/-- Under tameness, the planar symplectic area density of a pseudoholomorphic map is
nonnegative. -/
theorem complexAreaDensity_nonneg_of_isPseudoholomorphicAt {σ : SmoothTwoForm I' M}
    {J : SmoothAlmostComplexStructure I' M} (htame : σ.Tames J) {f : ℂ → M} {z : ℂ}
    (hf : IsPseudoholomorphicAt complexAlmostComplexStructure J f z) :
    0 ≤ complexAreaDensity σ f z := by
  rw [complexAreaDensity]
  have hI : mfderiv 𝓘(ℝ, ℂ) I' f z Complex.I =
      J (f z) (mfderiv 𝓘(ℝ, ℂ) I' f z (1 : ℂ)) := by
    simpa [complexAlmostComplexStructure_apply] using hf.mfderiv_apply_commute (1 : ℂ)
  rw [hI]
  by_cases h0 : mfderiv 𝓘(ℝ, ℂ) I' f z (1 : ℂ) = 0
  · rw [h0, SmoothBundleForm.eval₂_apply,
      ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) rfl]
  · exact (SmoothTwoForm.tames_iff.mp htame (f z) _ h0).le

/-- Under tameness, the planar symplectic area density of a pseudoholomorphic map vanishes
iff its derivative vanishes. -/
theorem complexAreaDensity_eq_zero_iff_mfderiv_eq_zero {σ : SmoothTwoForm I' M}
    {J : SmoothAlmostComplexStructure I' M} (htame : σ.Tames J) {f : ℂ → M} {z : ℂ}
    (hf : IsPseudoholomorphicAt complexAlmostComplexStructure J f z) :
    complexAreaDensity σ f z = 0 ↔ mfderiv 𝓘(ℝ, ℂ) I' f z = 0 := by
  have hI : mfderiv 𝓘(ℝ, ℂ) I' f z Complex.I =
      J (f z) (mfderiv 𝓘(ℝ, ℂ) I' f z (1 : ℂ)) := by
    simpa [complexAlmostComplexStructure_apply] using hf.mfderiv_apply_commute (1 : ℂ)
  constructor
  · intro h0
    have h1 : mfderiv 𝓘(ℝ, ℂ) I' f z (1 : ℂ) = 0 := by
      by_contra hne
      have hpos := SmoothTwoForm.tames_iff.mp htame (f z) _ hne
      rw [complexAreaDensity, hI] at h0
      linarith
    ext v
    let vc : ℂ := v
    let e1 : TangentSpace 𝓘(ℝ, ℂ) z := (1 : ℂ)
    let eI : TangentSpace 𝓘(ℝ, ℂ) z := Complex.I
    have hv : v = vc.re • e1 + vc.im • eI := by
      change vc = vc.re • (1 : ℂ) + vc.im • Complex.I
      apply Complex.ext <;> simp
    rw [hv, map_add, map_smul, map_smul]
    change vc.re • mfderiv 𝓘(ℝ, ℂ) I' f z (1 : ℂ) +
      vc.im • mfderiv 𝓘(ℝ, ℂ) I' f z Complex.I = 0
    rw [hI, h1]
    dsimp only
    rw [map_zero, smul_zero, smul_zero, add_zero]
  · intro h0
    rw [complexAreaDensity]
    have h1 : mfderiv 𝓘(ℝ, ℂ) I' f z (1 : ℂ) = 0 := by
      rw [h0]; rfl
    rw [h1, SmoothBundleForm.eval₂_apply]
    exact ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) rfl

/-- On `ℂ`, the planar area density of `f` equals `mpullback f σ` evaluated on `![1, I]`. -/
theorem mpullback_apply_basisOneI (σ : SmoothTwoForm I' M) (f : ℂ → M) (z : ℂ) :
    mpullback 𝓘(ℝ, ℂ) I' f σ.val z ![(1 : ℂ), Complex.I] = complexAreaDensity σ f z := by
  rw [mpullback_apply, complexAreaDensity, SmoothBundleForm.eval₂_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- In a Darboux chart `ψ : PartialDiffeomorph I' 𝓘(ℝ, F) M F ∞` pulling back a constant
symplectic form `ω₀` to `σ`, the area density of `f` equals
`ω₀ (∂_1 (ψ ∘ f)) (∂_I (ψ ∘ f))`. -/
theorem complexAreaDensity_eq_symplecticForm_fderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {σ : SmoothTwoForm I' M} {ω₀ : SymplecticForm F}
    {ψ : PartialDiffeomorph I' 𝓘(ℝ, F) M F ∞}
    (hψ : ∀ x ∈ ψ.source, ∀ v w : TangentSpace I' x,
      σ.eval₂ x v w = ω₀ (mvfderiv I' ψ x v) (mvfderiv I' ψ x w))
    {f : ℂ → M} {z : ℂ} (hfz : f z ∈ ψ.source)
    (hfd : MDifferentiableAt 𝓘(ℝ, ℂ) I' f z) :
    complexAreaDensity σ f z =
      ω₀ (fderiv ℝ (ψ ∘ f) z 1) (fderiv ℝ (ψ ∘ f) z Complex.I) := by
  have hψd : MDifferentiableAt I' 𝓘(ℝ, F) ψ (f z) :=
    (ψ.contMDiffOn_toFun.contMDiffAt (ψ.open_source.mem_nhds hfz)).mdifferentiableAt (by simp)
  rw [complexAreaDensity, hψ (f z) hfz]
  have h1 := mvfderiv_comp_apply z hψd hfd ((1 : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z)
  have hI := mvfderiv_comp_apply z hψd hfd (Complex.I : TangentSpace 𝓘(ℝ, ℂ) z)
  rw [← h1, ← hI]
  simp only [mvfderiv_eq_fderiv]
  rfl

/-- Evaluating a smooth 2-form on an open subset of `ℂ` on a fixed pair of vectors is continuous. -/
private theorem continuous_smoothForm_opens_complex_eval (U : TopologicalSpace.Opens ℂ)
    (ψ : SmoothForm 𝓘(ℝ, ℂ) U ℝ 2) (v : Fin 2 → ℂ) :
    Continuous (fun w : U ↦ ψ.val w v) := by
  rw [continuous_iff_continuousAt]
  intro w
  have hcont := (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
    ψ.isSmoothForm w v).continuousAt
  refine hcont.congr ?_
  filter_upwards [Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
    (I := 𝓘(ℝ, ℂ)) w] with y hy
  congr 1
  ext k
  have hk := hy (v k)
  rw [Manifold.tangentSpaceOpenEquiv_apply, TangentBundle.symmL_model_space] at hk
  exact hk

/-- The differential of the open-subset inclusion `U ↪ ℂ` is the identity on `ℂ`. -/
private theorem mfderiv_subtype_val_complex (U : TopologicalSpace.Opens ℂ) (z : U) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : U → ℂ) z = ContinuousLinearMap.id ℝ ℂ := by
  rw [Manifold.mfderiv_subtype_val]
  ext v
  exact Manifold.tangentSpaceOpenEquiv_apply z v

/-- The planar symplectic area density of a smooth map on an open subset `s ⊆ ℂ` is continuous
on `s`. -/
theorem continuousOn_complexAreaDensity {σ : SmoothTwoForm I' M} {f : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ f s) :
    ContinuousOn (complexAreaDensity σ f) s := by
  let U : TopologicalSpace.Opens ℂ := ⟨s, hs⟩
  let g : U → M := fun w ↦ f w.val
  have hg : ContMDiff 𝓘(ℝ, ℂ) I' ∞ g := fun w ↦
    (hf.contMDiffAt (hs.mem_nhds w.property)).comp w (contMDiff_subtypeVal w)
  let pb := SmoothForm.mpullback g hg σ
  have hpb_cont := continuous_smoothForm_opens_complex_eval U pb ![(1 : ℂ), Complex.I]
  rw [continuousOn_iff_continuous_domRestrict]
  refine hpb_cont.congr fun w ↦ ?_
  let v : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) w := ![((1 : ℂ) : TangentSpace 𝓘(ℝ, ℂ) w),
    (Complex.I : TangentSpace 𝓘(ℝ, ℂ) w)]
  change (SmoothForm.mpullback g hg σ).val w v = complexAreaDensity σ f w.val
  rw [SmoothForm.mpullback_apply, complexAreaDensity, SmoothBundleForm.eval₂_apply]
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) I' f w.val :=
    (hf.contMDiffAt (hs.mem_nhds w.property)).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℂ) I' g w = mfderiv 𝓘(ℝ, ℂ) I' f w.val := by
    ext u
    have h1 := mfderiv_comp w hfd
      ((contMDiff_subtypeVal (n := ∞) (U := U) w).mdifferentiableAt (by simp))
    have h2 := DFunLike.congr_fun h1 u
    rw [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_complex U w] at h2
    exact h2
  rw [hcomp]
  congr 1
  ext k
  fin_cases k <;> rfl

end AreaDensity

/-! ### Smooth orientation-preserving isothermal charts on almost complex surfaces -/

section IsothermalCharts

/-- **Existence of smooth orientation-preserving isothermal charts.** Near any point `c₀` of a
boundaryless smooth oriented almost complex surface `(C, j, o)`, there exist `r > 0` and a smooth
map `φ : ℂ → C` with `φ 0 = c₀` whose restriction to `ball 0 r` is an orientation-preserving
`(complexAlmostComplexStructure, j)`-pseudoholomorphic open embedding. -/
theorem exists_isothermalChart {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C] [BoundarylessManifold I C]
    (j : SmoothAlmostComplexStructure I C) (o : Manifold.Orientation I C (Fin 2))
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    (c₀ : C) :
    ∃ (r : ℝ) (φ : ℂ → C), 0 < r ∧ φ 0 = c₀ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ φ (ball (0 : ℂ) r) ∧
      IsOpenEmbedding (fun z : ball (0 : ℂ) r ↦ φ z.val) ∧
      (∀ z ∈ ball (0 : ℂ) r, IsPseudoholomorphicAt complexAlmostComplexStructure j φ z) ∧
      ∀ z : ball (0 : ℂ) r,
        Manifold.Orientation.IsOrientationPreservingAt
          (complexManifoldOrientationIsothermalChart.restrict ⟨ball (0 : ℂ) r, isOpen_ball⟩) o
          (fun w : ball (0 : ℂ) r ↦ φ w.val) z := by
  classical
  have hfinE : finrank ℝ E = 2 := by simpa using o.card_eq.symm
  -- Build a real-linear equivalence `T₀ : ℂ ≃L[ℝ] E`.
  let b₀ : Basis (Fin 2) ℝ E := Module.finBasisOfFinrankEq ℝ E hfinE
  let T₀ : ℂ ≃L[ℝ] E :=
    (Complex.basisOneI.equiv b₀ (Equiv.refl (Fin 2))).toContinuousLinearEquiv
  -- Read `j` in the interior extended chart `e₀` centered at `c₀`.
  let e₀ := extChartPartialDiffeomorph I ∞ c₀
  have hc₀_mem : c₀ ∈ e₀.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ c₀).2 BoundarylessManifold.isInteriorPoint
  have h0_mem : extChartAt I c₀ c₀ ∈ e₀.target := by
    simpa [e₀, coe_extChartPartialDiffeomorph] using e₀.map_source hc₀_mem
  let q : ℂ → E := fun z ↦ extChartAt I c₀ c₀ + T₀ z
  have hq0 : q 0 = extChartAt I c₀ c₀ := by simp [q]
  have hq_cont : Continuous q := continuous_const.add T₀.continuous
  have hq_open : IsOpen (q ⁻¹' e₀.target) := e₀.open_target.preimage hq_cont
  obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
    Metric.isOpen_iff.mp hq_open 0 (by simpa [hq0] using h0_mem)
  -- Pull back `j.inChart c₀` to `ℂ`.
  let A : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
    T₀.symm.toContinuousLinearMap.comp
      ((j.inChart c₀ (q z)).comp T₀.toContinuousLinearMap)
  have hA_smooth : ContDiffOn ℝ ∞ A (ball (0 : ℂ) r₁) := by
    have hq_smooth : ContDiffOn ℝ ∞ q (ball (0 : ℂ) r₁) :=
      contDiffOn_const.add T₀.toContinuousLinearMap.contDiff.contDiffOn
    have hmaps : MapsTo q (ball (0 : ℂ) r₁) (extChartAt I c₀).target := fun z hz ↦
      (extChartPartialDiffeomorph_target I ∞ c₀ ▸ interior_subset) (hr₁_sub hz)
    have hjc := j.contDiffOn_inChart c₀
    have hcomp : ContDiffOn ℝ ∞ (fun z ↦ j.inChart c₀ (q z))
        (ball (0 : ℂ) r₁) := hjc.comp hq_smooth hmaps
    have hL : ContDiff ℝ ∞ (fun M : E →L[ℝ] E ↦
        T₀.symm.toContinuousLinearMap.comp (M.comp T₀.toContinuousLinearMap)) :=
      ((ContinuousLinearMap.compL ℝ ℂ E ℂ T₀.symm.toContinuousLinearMap).comp
        ((ContinuousLinearMap.compL ℝ ℂ E E).flip T₀.toContinuousLinearMap)).contDiff
    exact hL.comp_contDiffOn hcomp
  have hA_sq : ∀ z ∈ ball (0 : ℂ) r₁, ∀ w : ℂ, A z (A z w) = -w := fun z hz w ↦ by
    have hqt : q z ∈ (extChartAt I c₀).target :=
      (extChartPartialDiffeomorph_target I ∞ c₀ ▸ interior_subset) (hr₁_sub hz)
    simp only [A, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [j.inChart_inChart c₀ hqt, map_neg, ContinuousLinearEquiv.symm_apply_apply]
  -- Obtain a centered smooth isothermal chart straightening `A` near `0`.
  obtain ⟨e, h0_src, he0, he_sub, he_smooth, he_symm_smooth, he_hol⟩ :=
    Beltrami.exists_centered_smooth_isothermal_chart hA_smooth isOpen_ball (mem_ball_self hr₁)
      hA_sq
  have h0_tgt : (0 : ℂ) ∈ e.target := he0 ▸ e.map_source h0_src
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target 0 h0_tgt
  let h : ℂ → ℂ := e.symm
  have hh0 : h 0 = 0 := by
    calc e.symm 0 = e.symm (e 0) := by rw [he0]
      _ = 0 := e.left_inv h0_src
  have hh_maps : MapsTo h (ball (0 : ℂ) r) (ball (0 : ℂ) r₁) := fun w hw ↦
    he_sub (e.map_target (hr_sub hw))
  have hh_smooth : ContDiffOn ℝ ∞ h (ball (0 : ℂ) r) := he_symm_smooth.mono hr_sub
  have hh_hol_and_inv : ∀ w ∈ ball (0 : ℂ) r,
      fderiv ℝ h w Complex.I = A (h w) (fderiv ℝ h w 1) ∧ (fderiv ℝ h w).IsInvertible := by
    intro w hw
    have hw_tgt : w ∈ e.target := hr_sub hw
    have hz_src : h w ∈ e.source := e.map_target hw_tgt
    have hed : DifferentiableAt ℝ e (h w) :=
      (he_smooth.contDiffAt (e.open_source.mem_nhds hz_src)).differentiableAt (by simp)
    have hhd : DifferentiableAt ℝ h w :=
      (he_symm_smooth.contDiffAt (e.open_target.mem_nhds hw_tgt)).differentiableAt (by simp)
    have hcomp_id : fderiv ℝ e (h w) ∘L fderiv ℝ h w = ContinuousLinearMap.id ℝ ℂ := by
      have hid : id =ᶠ[𝓝 w] e ∘ h :=
        eventually_of_mem (e.open_target.mem_nhds hw_tgt) fun y hy ↦ (e.right_inv hy).symm
      exact ((hed.hasFDerivAt.comp w hhd.hasFDerivAt).congr_of_eventuallyEq hid).unique
        (hasFDerivAt_id w)
    have hcomp_id' : fderiv ℝ h w ∘L fderiv ℝ e (h w) = ContinuousLinearMap.id ℝ ℂ := by
      have hid : id =ᶠ[𝓝 (h w)] h ∘ e :=
        eventually_of_mem (e.open_source.mem_nhds hz_src) fun y hy ↦ (e.left_inv hy).symm
      have he_hw : e (h w) = w := e.right_inv hw_tgt
      have hhd' : DifferentiableAt ℝ h (e (h w)) := he_hw.symm ▸ hhd
      have hc := ((hhd'.hasFDerivAt.comp (h w) hed.hasFDerivAt).congr_of_eventuallyEq hid).unique
        (hasFDerivAt_id (h w))
      rwa [he_hw] at hc
    let Le : ℂ ≃L[ℝ] ℂ :=
      ContinuousLinearEquiv.ofContinuousLinearMap (fderiv ℝ e (h w)) (fderiv ℝ h w)
        hcomp_id hcomp_id'
    refine ⟨?_, ⟨Le.symm, rfl⟩⟩
    apply Le.injective
    change fderiv ℝ e (h w) (fderiv ℝ h w Complex.I) =
      fderiv ℝ e (h w) (A (h w) (fderiv ℝ h w 1))
    rw [he_hol (h w) hz_src]
    have h1 := DFunLike.congr_fun hcomp_id (1 : ℂ)
    have hI := DFunLike.congr_fun hcomp_id Complex.I
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 hI
    rw [h1, hI, mul_one]
  -- Compose with `q` and `e₀.symm` to obtain the isothermal chart `φ : ℂ → C`.
  let φ : ℂ → C := fun w ↦ e₀.symm (q (h w))
  have hqh_maps : MapsTo (fun w ↦ q (h w)) (ball (0 : ℂ) r) e₀.target := fun w hw ↦
    hr₁_sub (hh_maps hw)
  have hφ0 : φ 0 = c₀ := by
    simp only [φ, hh0, hq0, ← coe_extChartPartialDiffeomorph I ∞ c₀]
    exact e₀.left_inv hc₀_mem
  have hφ_smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ φ (ball (0 : ℂ) r) := by
    have hqh : ContDiffOn ℝ ∞ (fun w ↦ q (h w)) (ball (0 : ℂ) r) :=
      (contDiffOn_const.add (T₀.toContinuousLinearMap.contDiff.comp_contDiffOn hh_smooth))
    exact e₀.contMDiffOn_invFun.comp hqh.contMDiffOn hqh_maps
  have hφ_openEmb : IsOpenEmbedding (fun w : ball (0 : ℂ) r ↦ φ w.val) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      hφ_smooth.continuousOn.domRestrict ?_ ?_
    · intro w₁ w₂ hEq
      have h1 : q (h w₁.val) = q (h w₂.val) :=
        e₀.toOpenPartialHomeomorph.symm.injOn (hqh_maps w₁.property) (hqh_maps w₂.property) hEq
      have h2 : e.symm w₁.val = e.symm w₂.val := T₀.injective (add_left_cancel h1)
      exact Subtype.ext (e.symm.injOn (hr_sub w₁.property) (hr_sub w₂.property) h2)
    · intro V hV
      have hV1 : IsOpen (((↑) : ball (0 : ℂ) r → ℂ) '' V) :=
        isOpen_ball.isOpenMap_subtypeVal V hV
      have hV1_sub : ((↑) : ball (0 : ℂ) r → ℂ) '' V ⊆ ball (0 : ℂ) r := by
        rintro _ ⟨w, _, rfl⟩; exact w.property
      have hV2 : IsOpen (e.symm '' (((↑) : ball (0 : ℂ) r → ℂ) '' V)) :=
        e.symm.isOpen_image_of_subset_source hV1 (hV1_sub.trans hr_sub)
      have hV3 : IsOpen (q '' (e.symm '' (((↑) : ball (0 : ℂ) r → ℂ) '' V))) :=
        ((Homeomorph.addLeft (extChartAt I c₀ c₀)).isOpenMap.comp
          T₀.toHomeomorph.isOpenMap) _ hV2
      have hV3_eq : q '' (e.symm '' (((↑) : ball (0 : ℂ) r → ℂ) '' V)) =
          (fun w : ℂ ↦ q (h w)) '' (((↑) : ball (0 : ℂ) r → ℂ) '' V) := by
        rw [← Set.image_comp]; rfl
      rw [hV3_eq] at hV3
      have hV3_sub : (fun w : ℂ ↦ q (h w)) '' (((↑) : ball (0 : ℂ) r → ℂ) '' V) ⊆ e₀.target :=
        (image_mono hV1_sub).trans hqh_maps.image_subset
      have hV4 := e₀.toOpenPartialHomeomorph.symm.isOpen_image_of_subset_source hV3 hV3_sub
      have hV4_eq : e₀.toOpenPartialHomeomorph.symm ''
          ((fun w : ℂ ↦ q (h w)) '' (((↑) : ball (0 : ℂ) r → ℂ) '' V)) =
          (fun w : ball (0 : ℂ) r ↦ φ w.val) '' V := by
        rw [← Set.image_comp, ← Set.image_comp]; rfl
      rwa [hV4_eq] at hV4
  -- Verify pseudoholomorphicity and invertibility of `mfderiv φ` on `ball 0 r`.
  have hφ_hol_and_inv : ∀ w ∈ ball (0 : ℂ) r,
      IsPseudoholomorphicAt complexAlmostComplexStructure j φ w ∧
      (mfderiv 𝓘(ℝ, ℂ) I φ w).IsInvertible := by
    intro w hw
    obtain ⟨hh_hol_w, ⟨Lh, hLh⟩⟩ := hh_hol_and_inv w hw
    have hqh_w : q (h w) ∈ e₀.target := hqh_maps hw
    have hqh_ext : q (h w) ∈ (extChartAt I c₀).target :=
      (extChartPartialDiffeomorph_target I ∞ c₀ ▸ interior_subset) hqh_w
    have hhd : DifferentiableAt ℝ h w :=
      (hh_smooth.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
    have hqhd : HasFDerivAt (fun u ↦ q (h u))
        (T₀.toContinuousLinearMap.comp (fderiv ℝ h w)) w :=
      ((T₀.hasFDerivAt.const_add (extChartAt I c₀ c₀)).comp w hhd.hasFDerivAt)
    have hes_d : MDifferentiableAt 𝓘(ℝ, E) I e₀.symm (q (h w)) :=
      (e₀.contMDiffOn_invFun.contMDiffAt
        (e₀.open_target.mem_nhds hqh_w)).mdifferentiableAt (by simp)
    have hφd : HasMFDerivAt 𝓘(ℝ, ℂ) I φ w
        ((mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w))).comp
          (T₀.toContinuousLinearMap.comp (fderiv ℝ h w))) :=
      hes_d.hasMFDerivAt.comp w hqhd.hasMFDerivAt
    -- Relate `mfderiv e₀.symm` and `j (φ w)` via `j.inChart_apply_eq_mfderiv`.
    have he_fun : (e₀ : C → E) = extChartAt I c₀ := coe_extChartPartialDiffeomorph I ∞ c₀
    have he_left (v : TangentSpace I (φ w)) :
        mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w))
          (mfderiv I 𝓘(ℝ, E) (extChartAt I c₀) (φ w) v) = v := by
      rw [← he_fun]
      have h1 := e₀.mfderiv_symm_apply_mfderiv_apply (by simp) (e₀.map_target hqh_w) v
      rw [e₀.right_inv hqh_w] at h1
      exact h1
    have hj_inChart : ∀ v : E,
        mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w)) (j.inChart c₀ (q (h w)) v) =
          j (φ w) (mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w)) v) := by
      intro v
      have h1 := j.inChart_apply_eq_mfderiv c₀ hqh_ext v
      have hsymm_eq : e₀.symm =ᶠ[𝓝 (q (h w))] (extChartAt I c₀).symm :=
        eventually_of_mem (e₀.open_target.mem_nhds hqh_w) fun y _ ↦
          extChartPartialDiffeomorph_symm_apply I ∞ c₀ y
      have hφ_eq : φ w = (extChartAt I c₀).symm (q (h w)) :=
        extChartPartialDiffeomorph_symm_apply I ∞ c₀ (q (h w))
      have hmf_s : mfderivWithin 𝓘(ℝ, E) I (extChartAt I c₀).symm (Set.range I) (q (h w)) =
          mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w)) := by
        have hu : UniqueMDiffWithinAt 𝓘(ℝ, E) (Set.range I) (q (h w)) :=
          (isOpen_interior.uniqueMDiffOn _ (mem_interior.mpr ⟨e₀.target, fun y hy ↦
            (extChartAt_target I c₀ ▸ (extChartPartialDiffeomorph_target I ∞ c₀ ▸
              interior_subset) hy).2, e₀.open_target, hqh_w⟩)).mono interior_subset
        rw [mfderivWithin_eq_mfderiv hu (hes_d.congr_of_eventuallyEq hsymm_eq.symm)]
        exact hsymm_eq.symm.mfderiv_eq
      rw [h1, hmf_s, ← hφ_eq]
      exact he_left _
    have hcomm_1 : mfderiv 𝓘(ℝ, ℂ) I φ w Complex.I =
        j (φ w) (mfderiv 𝓘(ℝ, ℂ) I φ w (1 : ℂ)) := by
      rw [hφd.mfderiv]
      change mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w)) (T₀ (fderiv ℝ h w Complex.I)) =
        j (φ w) (mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w)) (T₀ (fderiv ℝ h w 1)))
      rw [hh_hol_w]
      have hTA : T₀ (A (h w) (fderiv ℝ h w 1)) =
          j.inChart c₀ (q (h w)) (T₀ (fderiv ℝ h w 1)) := by
        simp [A]
      rw [hTA]
      exact hj_inChart _
    have hcomm : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) I φ w (Complex.I * v) =
        j (φ w) (mfderiv 𝓘(ℝ, ℂ) I φ w v) := by
      intro v
      let e1 : TangentSpace 𝓘(ℝ, ℂ) w := (1 : ℂ)
      let eI : TangentSpace 𝓘(ℝ, ℂ) w := Complex.I
      have hv : (v : TangentSpace 𝓘(ℝ, ℂ) w) = v.re • e1 + v.im • eI := by
        change v = v.re • (1 : ℂ) + v.im • Complex.I
        apply Complex.ext <;> simp
      have hIv : ((Complex.I * v : ℂ) : TangentSpace 𝓘(ℝ, ℂ) w) =
          (-v.im : ℝ) • e1 + (v.re : ℝ) • eI := by
        change Complex.I * v = (-v.im : ℝ) • (1 : ℂ) + (v.re : ℝ) • Complex.I
        apply Complex.ext <;> simp
      rw [hIv]
      conv_rhs => rw [hv]
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
      change (-v.im) • mfderiv 𝓘(ℝ, ℂ) I φ w (1 : ℂ) +
        v.re • mfderiv 𝓘(ℝ, ℂ) I φ w Complex.I =
        j.toEndomorphism (φ w) (v.re • mfderiv 𝓘(ℝ, ℂ) I φ w (1 : ℂ) +
          v.im • mfderiv 𝓘(ℝ, ℂ) I φ w Complex.I)
      rw [hcomm_1, map_add, map_smul, map_smul]
      change _ = _ + v.im • j (φ w) (j (φ w) (mfderiv 𝓘(ℝ, ℂ) I φ w (1 : ℂ)))
      rw [j.apply_apply, smul_neg, neg_smul, add_comm]
    let Les : E ≃L[ℝ] TangentSpace I (φ w) :=
      ContinuousLinearEquiv.ofContinuousLinearMap
        (mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w))) (mfderiv I 𝓘(ℝ, E) e₀ (φ w))
        (ContinuousLinearMap.ext fun v ↦ by
          have h1 := e₀.mfderiv_symm_apply_mfderiv_apply (by simp) (e₀.map_target hqh_w) v
          rw [e₀.right_inv hqh_w] at h1
          exact h1)
        (ContinuousLinearMap.ext fun v ↦ e₀.mfderiv_apply_mfderiv_symm_apply (by simp) hqh_w v)
    refine ⟨isPseudoholomorphicAt_of_hasMFDerivAt hφd fun v ↦ ?_, ?_⟩
    · let vc : ℂ := v
      rw [← hφd.mfderiv]
      change mfderiv 𝓘(ℝ, ℂ) I φ w (complexAlmostComplexStructure w vc) =
        j (φ w) (mfderiv 𝓘(ℝ, ℂ) I φ w vc)
      rw [complexAlmostComplexStructure_apply]
      exact hcomm vc
    · refine ⟨(Lh.trans T₀).trans Les, ?_⟩
      ext u
      let uc : ℂ := u
      rw [hφd.mfderiv]
      change Les (T₀ (Lh uc)) =
        mfderiv 𝓘(ℝ, E) I e₀.symm (q (h w)) (T₀ (fderiv ℝ h w uc))
      rw [← DFunLike.congr_fun hLh uc]
      rfl
  refine ⟨r, φ, hr, hφ0, hφ_smooth, hφ_openEmb,
    fun w hw ↦ (hφ_hol_and_inv w hw).1, fun w ↦ ?_⟩
  -- Orientation preservation: `dφ_w` maps `![1, I]` to a complex frame `(e, j e)`.
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) r, isOpen_ball⟩
  let wU : U := w
  obtain ⟨hhol_w, ⟨Lw, hLw⟩⟩ := hφ_hol_and_inv wU.val wU.property
  have hmf_sub : mfderiv 𝓘(ℝ, ℂ) I (fun u : U ↦ φ u.val) wU =
      mfderiv 𝓘(ℝ, ℂ) I φ wU.val := by
    ext v
    have h1 := mfderiv_comp wU hhol_w.mdifferentiableAt
      ((contMDiff_subtypeVal (n := ∞) (U := U) wU).mdifferentiableAt (by simp))
    have h2 := DFunLike.congr_fun h1 v
    rw [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_complex U wU] at h2
    exact h2
  let LwU : TangentSpace 𝓘(ℝ, ℂ) wU ≃L[ℝ] TangentSpace I (φ wU.val) := Lw
  change Manifold.Orientation.IsOrientationPreservingAt
    (complexManifoldOrientationIsothermalChart.restrict U) o (fun u : U ↦ φ u.val) wU
  rw [Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq _ _
    (fun u : U ↦ φ u.val) wU LwU (hLw.trans hmf_sub.symm)]
  let b1 : Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) wU) := Complex.basisOneI
  have hor_src :
      (complexManifoldOrientationIsothermalChart.restrict U).orientationAt wU = b1.orientation := by
    have hrest := complexManifoldOrientationIsothermalChart.isOrientationPreservingAt_restrict U wU
    let idT : TangentSpace 𝓘(ℝ, ℂ) wU ≃L[ℝ] TangentSpace 𝓘(ℝ, ℂ) wU.val :=
      ContinuousLinearEquiv.refl ℝ ℂ
    have hid : (idT : TangentSpace 𝓘(ℝ, ℂ) wU →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) wU.val) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Subtype.val wU := by
      rw [mfderiv_subtype_val_complex]; rfl
    rw [Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq _ _ _ _ idT hid,
      orientationAt_complexManifoldOrientation_isothermal_chart] at hrest
    change Orientation.map (Fin 2) (LinearEquiv.refl ℝ ℂ)
      ((complexManifoldOrientationIsothermalChart.restrict U).orientationAt wU) =
      b1.orientation at hrest
    rw [Orientation.map_refl] at hrest
    exact hrest
  let b := b1.map LwU.toLinearEquiv
  have hb_or : Orientation.map (Fin 2) LwU.toLinearEquiv b1.orientation = b.orientation :=
    (b1.orientation_map LwU.toLinearEquiv).symm
  rw [hor_src, hb_or]
  apply ho (φ wU.val) b
  have hb0 : b 0 = LwU (1 : ℂ) := by
    change LwU (Complex.basisOneI 0) = LwU (1 : ℂ)
    simp
  have hb1 : b 1 = LwU Complex.I := by
    change LwU (Complex.basisOneI 1) = LwU Complex.I
    simp
  rw [hb0, hb1]
  have hL_eq : ∀ u : ℂ, LwU u = mfderiv 𝓘(ℝ, ℂ) I φ wU.val u := fun u ↦
    DFunLike.congr_fun hLw u
  rw [hL_eq, hL_eq]
  simpa [complexAlmostComplexStructure_apply] using hhol_w.mfderiv_apply_commute (1 : ℂ)

end IsothermalCharts

/-! ### Localized symplectic area identities and monotonicity on oriented surfaces -/

section LocalizedArea

variable {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C] [T2Space C]
variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

omit [FiniteDimensional ℝ E] [T2Space C] in
/-- Scaling a smooth top form by a smooth real function gives a smooth top form. -/
theorem isSmoothForm_funSMul {k : ℕ} (η : C → ℝ) (hη : ContMDiff I 𝓘(ℝ) ∞ η)
    (α : SmoothForm I C ℝ k) : IsSmoothForm I ∞ (fun c ↦ η c • α.val c) :=
  α.isSmoothForm.fun_smul hη

omit [T2Space C] in
/-- **Localized area identity in an orientation-preserving isothermal chart.**
If `φ : ℂ → C` is a smooth orientation-preserving open embedding on `ball 0 r` and `η : C → ℝ`
is a smooth compactly supported cutoff with `tsupport η ⊆ φ '' ball 0 r`, then
`∫_C η · u^* σ = ∫_{ball 0 r} η(φ z) · complexAreaDensity σ (u ∘ φ) z`. -/
theorem integralTopForm_funSMul_eq_setIntegral_complexAreaDensity
    (o : Manifold.Orientation I C (Fin 2)) (σ : SmoothTwoForm I' M)
    {u : C → M} (hu : ContMDiff I I' ∞ u)
    {r : ℝ} {φ : ℂ → C} (hφ_smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ φ (ball (0 : ℂ) r))
    (hφ_emb : IsOpenEmbedding (fun z : ball (0 : ℂ) r ↦ φ z.val))
    (hφ_or : ∀ z : ball (0 : ℂ) r,
      Manifold.Orientation.IsOrientationPreservingAt
        (complexManifoldOrientationIsothermalChart.restrict ⟨ball (0 : ℂ) r, isOpen_ball⟩) o
        (fun w : ball (0 : ℂ) r ↦ φ w.val) z)
    {η : C → ℝ} (hη : ContMDiff I 𝓘(ℝ) ∞ η) (hη_cpt : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ φ '' ball (0 : ℂ) r) :
    integralTopForm o (fun c ↦ η c • (SmoothForm.mpullback u hu σ).val c) =
      ∫ z in ball (0 : ℂ) r, η (φ z) * complexAreaDensity σ (u ∘ φ) z := by
  classical
  let U : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) r, isOpen_ball⟩
  let Φ : U → C := fun z ↦ φ z.val
  have hΦ_smooth : ContMDiff 𝓘(ℝ, ℂ) I ∞ Φ := fun z ↦
    (hφ_smooth.contMDiffAt (isOpen_ball.mem_nhds z.property)).comp z (contMDiff_subtypeVal z)
  have hΦ_emb : IsOpenEmbedding Φ := hφ_emb
  have hΦ_or : ∀ z : U, Manifold.Orientation.IsOrientationPreservingAt
      (complexManifoldOrientationIsothermalChart.restrict U) o Φ z := hφ_or
  let αS : SmoothForm I C ℝ 2 := SmoothForm.funSMulₗ ⟨η, hη⟩ (SmoothForm.mpullback u hu σ)
  let α : RoughForm I C ℝ 2 := αS.val
  have hα_def : α = fun c ↦ η c • (SmoothForm.mpullback u hu σ).val c :=
    SmoothForm.coe_funSMulₗ ⟨η, hη⟩ (SmoothForm.mpullback u hu σ)
  let γS : SmoothForm 𝓘(ℝ, ℂ) U ℝ 2 := SmoothForm.mpullback Φ hΦ_smooth αS
  have hγ_eq : γS.val = mpullback 𝓘(ℝ, ℂ) I Φ α := by
    funext z; ext v; rw [SmoothForm.mpullback_apply, mpullback_apply]
  have hα_tsupp_η : _root_.tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) α ⊆ tsupport η :=
    closure_minimal (fun c hc ↦ subset_tsupport η fun h0 ↦
      Function.mem_support.mp hc (by
        ext v; rw [hα_def]; simp [h0]; rfl))
      (isClosed_tsupport η)
  have hα_supp : _root_.tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) α ⊆ range Φ := by
    refine hα_tsupp_η.trans (hη_supp.trans ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hcov : integralTopForm o α =
      integralTopForm (complexManifoldOrientationIsothermalChart.restrict U)
        (mpullback 𝓘(ℝ, ℂ) I Φ α) :=
    (hΦ_emb.integralTopForm_mpullback_of_isOrientationPreservingAt hΦ_or hα_supp).symm
  -- Extend `mpullback Φ α` by zero from `U` to `ℂ`.
  have hpb_cpt : IsCompact
      (_root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) (mpullback 𝓘(ℝ, ℂ) I Φ α)) := by
    have hts : _root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) (mpullback 𝓘(ℝ, ℂ) I Φ α) ⊆
        Φ ⁻¹' tsupport η :=
      (RoughForm.tsupport_mpullback_subset_preimage hΦ_emb.continuous α).trans
        (preimage_mono hα_tsupp_η)
    have hpre_cpt : IsCompact (Φ ⁻¹' tsupport η) :=
      hΦ_emb.isInducing.isCompact_preimage' hη_cpt (by
        refine hη_supp.trans ?_
        rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩)
    exact hpre_cpt.of_isClosed_subset (isClosed_tsupport _) hts
  let β : RoughForm 𝓘(ℝ, ℂ) ℂ ℝ 2 :=
    fun z ↦ if hz : z ∈ ball (0 : ℂ) r then mpullback 𝓘(ℝ, ℂ) I Φ α ⟨z, hz⟩ else 0
  have hK_img : IsCompact (((↑) : U → ℂ) ''
      _root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) (mpullback 𝓘(ℝ, ℂ) I Φ α)) :=
    hpb_cpt.image continuous_subtypeVal
  have hβ_sub_K : _root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) β ⊆
      ((↑) : U → ℂ) '' _root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) (mpullback 𝓘(ℝ, ℂ) I Φ α) := by
    refine closure_minimal (fun z hz ↦ ?_) hK_img.isClosed
    have hne : β z ≠ 0 := Function.mem_support.mp hz
    by_cases hzu : z ∈ ball (0 : ℂ) r
    · refine ⟨⟨z, hzu⟩, subset_tsupport _ (Function.mem_support.mpr fun h0 ↦ hne ?_), rfl⟩
      rw [show β z = mpullback 𝓘(ℝ, ℂ) I Φ α ⟨z, hzu⟩ from dite_eq_left hzu]
      exact h0
    · exact absurd (show β z = 0 from dite_eq_right hzu) hne
  have hβ_tsupp : _root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) β ⊆ U :=
    hβ_sub_K.trans (by rintro _ ⟨z, _, rfl⟩; exact z.property)
  have hβ_cpt : IsCompact (_root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) β) :=
    hK_img.of_isClosed_subset (isClosed_tsupport _) hβ_sub_K
  have hβ_eq_pb : ∀ z : U, mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : U → ℂ) β z =
      mpullback 𝓘(ℝ, ℂ) I Φ α z := by
    intro z
    ext v
    rw [mpullback_apply, mfderiv_subtype_val_complex U z]
    change β z.val (fun i ↦ v i) = mpullback 𝓘(ℝ, ℂ) I Φ α z v
    rw [show β z.val = mpullback 𝓘(ℝ, ℂ) I Φ α z from dite_eq_left z.property]
    rfl
  have hβ_smooth : IsSmoothForm 𝓘(ℝ, ℂ) 0 β := by
    rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
    intro z v
    have hsimp : (fun y ↦ β y ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z).symmL ℝ y ∘ v)) =
        fun y ↦ β y v := by
      ext y
      congr 1
      ext k
      rw [Function.comp_apply, TangentBundle.symmL_model_space]
      rfl
    rw [hsimp, contMDiffAt_iff_contDiffAt, contDiffAt_zero]
    by_cases hz : z ∈ ball (0 : ℂ) r
    · have hcont : ContinuousOn (fun y : ℂ ↦ β y v) (ball (0 : ℂ) r) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine (continuous_smoothForm_opens_complex_eval U γS v).congr fun w ↦ ?_
        change γS.val w v = β w.val v
        rw [hγ_eq, show β w.val = mpullback 𝓘(ℝ, ℂ) I Φ α w from dite_eq_left w.property]
        rfl
      exact ⟨ball (0 : ℂ) r, isOpen_ball.mem_nhds hz, hcont⟩
    · refine ⟨(_root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) β)ᶜ,
        (isClosed_tsupport _).isOpen_compl.mem_nhds (fun h ↦ hz (hβ_tsupp h)),
        (continuousOn_const (c := (0 : ℝ))).congr fun w hw ↦ ?_⟩
      have h0 : β w = 0 := image_eq_zero_of_notMem_tsupport hw
      rw [h0]
      rfl
  have hint_eq :
      integralTopForm (complexManifoldOrientationIsothermalChart.restrict U)
        (mpullback 𝓘(ℝ, ℂ) I Φ α) =
      integralTopForm complexManifoldOrientationIsothermalChart β := by
    rw [← funext hβ_eq_pb]
    exact integralTopForm_mpullback_subtypeVal complexManifoldOrientationIsothermalChart U hβ_tsupp
  rw [← hα_def, hcov, hint_eq, integralTopForm_complexManifoldOrientation hβ_smooth hβ_cpt]
  rw [← integral_indicator isOpen_ball.measurableSet]
  congr 1
  ext z
  by_cases hz : z ∈ ball (0 : ℂ) r
  · rw [indicator_of_mem hz]
    have hφd : MDifferentiableAt 𝓘(ℝ, ℂ) I φ z :=
      (hφ_smooth.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
    have hud : MDifferentiableAt I I' u (φ z) := (hu (φ z)).mdifferentiableAt (by simp)
    have hΦd : mfderiv 𝓘(ℝ, ℂ) I Φ ⟨z, hz⟩ = mfderiv 𝓘(ℝ, ℂ) I φ z := by
      ext v
      have h1 := mfderiv_comp (⟨z, hz⟩ : U) hφd
        ((contMDiff_subtypeVal (n := ∞) (U := U) ⟨z, hz⟩).mdifferentiableAt (by simp))
      have h2 := DFunLike.congr_fun h1 v
      rw [ContinuousLinearMap.comp_apply, mfderiv_subtype_val_complex U ⟨z, hz⟩] at h2
      exact h2
    have hβz : β z ![(1 : ℂ), Complex.I] =
        (mpullback 𝓘(ℝ, ℂ) I Φ α ⟨z, hz⟩)
          ![((1 : ℂ) : TangentSpace 𝓘(ℝ, ℂ) (⟨z, hz⟩ : U)),
            (Complex.I : TangentSpace 𝓘(ℝ, ℂ) (⟨z, hz⟩ : U))] :=
      DFunLike.congr_fun (show β z = mpullback 𝓘(ℝ, ℂ) I Φ α ⟨z, hz⟩ from dite_eq_left hz)
        ![(1 : ℂ), Complex.I]
    change β z ![(1 : ℂ), Complex.I] = η (φ z) * complexAreaDensity σ (u ∘ φ) z
    rw [hβz, mpullback_apply, hα_def]
    simp only [Φ, smul_apply, SmoothForm.mpullback_apply, hΦd, smul_eq_mul]
    congr 1
    rw [complexAreaDensity, SmoothBundleForm.eval₂_apply, mfderiv_comp z hud hφd]
    congr 1
    ext i
    fin_cases i <;> rfl
  · rw [indicator_of_notMem hz]
    change β z ![(1 : ℂ), Complex.I] = 0
    rw [show β z = 0 from dite_eq_right hz]
    rfl

omit [T2Space C] in
/-- On a compact oriented almost complex surface `(C, j, o)`, scaling `u^* σ` by a nonnegative
smooth function gives a nonnegative integral when `u` is `J`-holomorphic and `σ` tames `J`. -/
theorem integralTopForm_funSMul_nonneg
    {j : SmoothAlmostComplexStructure I C} {o : Manifold.Orientation I C (Fin 2)}
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M} (htame : σ.Tames J)
    {u : C → M} (hu : ContMDiff I I' ∞ u) (hhol : IsPseudoholomorphic j J u)
    {η : C → ℝ} (hη : ∀ c, 0 ≤ η c) :
    0 ≤ integralTopForm o (fun c ↦ η c • (SmoothForm.mpullback u hu σ).val c) := by
  refine integralTopForm_smul_nonneg o (fun c b hb ↦
    j.apply_basis_nonneg_of_forall_nonneg (ho c) (fun e ↦ ?_) b hb) hη
  rw [SmoothForm.mpullback_apply]
  have heq : (fun i : Fin 2 ↦ mfderiv I I' u c (![e, j c e] i)) =
      ![mfderiv I I' u c e, J (u c) (mfderiv I I' u c e)] := by
    ext i; fin_cases i
    · rfl
    · simpa using (hhol.isPseudoholomorphicAt c).mfderiv_apply_commute e
  rw [heq, ← SmoothBundleForm.eval₂_apply]
  by_cases h0 : mfderiv I I' u c e = 0
  · rw [h0, SmoothBundleForm.eval₂_apply,
      ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) rfl]
  · exact (SmoothTwoForm.tames_iff.mp htame (u c) _ h0).le

/-- **Monotonicity of localized area under smooth cutoff + disjoint isothermal discs.**
If `χ : C → ℝ` is smooth with `0 ≤ χ ≤ 1`, `(r i, φ i)` (`i ∈ s`) are orientation-preserving
isothermal charts with pairwise disjoint open images `φ i '' ball 0 (r i)` disjoint from
`tsupport χ`, and `0 < ρ i < r i`, then for every smooth `J`-holomorphic `u : C → M`,
`∫_C χ · u^* σ + ∑ i ∈ s, ∫_{ball 0 (ρ i)} complexAreaDensity σ (u ∘ φ i) ≤ ∫_C u^* σ`. -/
theorem integralTopForm_funSMul_add_sum_setIntegral_le [CompactSpace C]
    {j : SmoothAlmostComplexStructure I C} {o : Manifold.Orientation I C (Fin 2)}
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)),
      b 1 = j c (b 0) → b.orientation = o.orientationAt c)
    {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M} (htame : σ.Tames J)
    {u : C → M} (hu : ContMDiff I I' ∞ u) (hhol : IsPseudoholomorphic j J u)
    {χ : C → ℝ} (hχ_smooth : ContMDiff I 𝓘(ℝ) ∞ χ) (hχ_01 : ∀ c, χ c ∈ Icc 0 1)
    {ι : Type*} (s : Finset ι) (r ρ : ι → ℝ) (φ : ι → ℂ → C)
    (_hρ_pos : ∀ i ∈ s, 0 < ρ i) (hρ_lt : ∀ i ∈ s, ρ i < r i)
    (hφ_smooth : ∀ i ∈ s, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (φ i) (ball (0 : ℂ) (r i)))
    (hφ_emb : ∀ i ∈ s, IsOpenEmbedding (fun z : ball (0 : ℂ) (r i) ↦ φ i z.val))
    (hφ_hol : ∀ i ∈ s, ∀ z ∈ ball (0 : ℂ) (r i),
      IsPseudoholomorphicAt complexAlmostComplexStructure j (φ i) z)
    (hφ_or : ∀ i ∈ s, ∀ z : ball (0 : ℂ) (r i),
      Manifold.Orientation.IsOrientationPreservingAt
        (complexManifoldOrientationIsothermalChart.restrict ⟨ball (0 : ℂ) (r i), isOpen_ball⟩) o
        (fun w : ball (0 : ℂ) (r i) ↦ φ i w.val) z)
    (hdisj : Pairwise fun a b : s ↦
      Disjoint (φ a.val '' ball (0 : ℂ) (r a.val)) (φ b.val '' ball (0 : ℂ) (r b.val)))
    (hχ_disj : ∀ i ∈ s, Disjoint (tsupport χ) (φ i '' ball (0 : ℂ) (r i))) :
    integralTopForm o (fun c ↦ χ c • (SmoothForm.mpullback u hu σ).val c) +
        ∑ i ∈ s, ∫ z in ball (0 : ℂ) (ρ i), complexAreaDensity σ (u ∘ φ i) z ≤
      integralTopForm o (SmoothForm.mpullback u hu σ).val := by
  classical
  -- Construct a smooth bump `η i` in `φ i '' ball 0 (r i)` equal to `1` on `closedBall 0 (ρ i)`.
  have hex_η : ∀ i ∈ s, ∃ η : C → ℝ, ContMDiff I 𝓘(ℝ) ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ φ i '' ball (0 : ℂ) (r i) ∧ (∀ c, η c ∈ Icc 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) (ρ i), η (φ i z) = 1 := by
    intro i hi
    have hK : IsCompact (φ i '' closedBall (0 : ℂ) (ρ i)) :=
      (isCompact_closedBall (0 : ℂ) (ρ i)).image_of_continuousOn
        (((hφ_smooth i hi).continuousOn).mono (closedBall_subset_ball (hρ_lt i hi)))
    have hW : IsOpen (φ i '' ball (0 : ℂ) (r i)) := by
      have : φ i '' ball (0 : ℂ) (r i) =
          range (fun z : ball (0 : ℂ) (r i) ↦ φ i z.val) := by ext c; simp
      rw [this]; exact (hφ_emb i hi).isOpen_range
    obtain ⟨η, hηs, hη1, hηc, hηt, hη01⟩ :=
      hK.exists_contMDiff_one_nhds_tsupport_subset I hW
        (image_mono (closedBall_subset_ball (hρ_lt i hi)))
    refine ⟨η, hηs, hηc, hηt, hη01, fun z hz ↦ ?_⟩
    exact hη1.self_of_nhdsSet _ (mem_image_of_mem (φ i) hz)
  choose η hη_data using fun i : s ↦ hex_η i.val i.property
  let α : SmoothForm I C ℝ 2 := SmoothForm.mpullback u hu σ
  let rem : C → ℝ := fun c ↦ 1 - (χ c + ∑ i ∈ s.attach, η i c)
  have hrem_nn : ∀ c, 0 ≤ rem c := fun c ↦ by
    dsimp only [rem]
    by_cases hmem : ∃ i ∈ s.attach, c ∈ φ i.val '' ball (0 : ℂ) (r i.val)
    · obtain ⟨i₀, hi₀, hc₀⟩ := hmem
      have hχ0 : χ c = 0 := image_eq_zero_of_notMem_tsupport fun hc ↦
        disjoint_left.mp (hχ_disj i₀.val i₀.property) hc hc₀
      have hsum : ∑ i ∈ s.attach, η i c = η i₀ c := by
        refine Finset.sum_eq_single i₀ (fun i _ hne ↦ ?_) (fun h ↦ absurd hi₀ h)
        exact image_eq_zero_of_notMem_tsupport fun hc ↦
          disjoint_left.mp (hdisj hne) ((hη_data i).2.2.1 hc) hc₀
      rw [hχ0, hsum, zero_add]
      linarith [(hη_data i₀).2.2.2.1 c |>.2]
    · push Not at hmem
      have hsum : ∑ i ∈ s.attach, η i c = 0 :=
        Finset.sum_eq_zero fun i hi ↦ image_eq_zero_of_notMem_tsupport fun hc ↦
          hmem i hi ((hη_data i).2.2.1 hc)
      rw [hsum, add_zero]
      linarith [(hχ_01 c).2]
  have hrem_smooth : ContMDiff I 𝓘(ℝ) ∞ rem :=
    contMDiff_const.sub (hχ_smooth.add (ContMDiff.sum fun i _ ↦ (hη_data i).1))
  let b := Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  have hint_of_smooth : ∀ (f : C → ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
      IntegrableTopForm (fun c ↦ f c • α.val c) := fun f hf ↦
    ((isSmoothForm_funSMul f hf α).of_le (m := 0) (by simp)).integrableTopForm
      (isClosed_tsupport _).isCompact b
  have hdecomp : α.val = (fun c ↦ rem c • α.val c) +
      ((fun c ↦ χ c • α.val c) + ∑ i ∈ s.attach, (fun c ↦ η i c • α.val c)) := by
    funext c
    simp only [Pi.add_apply, Finset.sum_apply, ← Finset.sum_smul, ← add_smul, rem]
    rw [sub_add_cancel, one_smul]
  have hint_sum : IntegrableTopForm (∑ i ∈ s.attach, (fun c ↦ η i c • α.val c)) :=
    IntegrableTopForm.sum b _ s.attach fun i _ ↦ hint_of_smooth (η i) (hη_data i).1
  have htot : integralTopForm o α.val =
      integralTopForm o (fun c ↦ rem c • α.val c) +
        (integralTopForm o (fun c ↦ χ c • α.val c) +
          ∑ i ∈ s.attach, integralTopForm o (fun c ↦ η i c • α.val c)) := by
    conv_lhs => rw [hdecomp]
    rw [integralTopForm_add_of_integrable o (hint_of_smooth rem hrem_smooth)
        ((hint_of_smooth χ hχ_smooth).add hint_sum),
      integralTopForm_add_of_integrable o (hint_of_smooth χ hχ_smooth) hint_sum,
      integralTopForm_sum o _ s.attach fun i _ ↦ hint_of_smooth (η i) (hη_data i).1]
  have hrem_pos : 0 ≤ integralTopForm o (fun c ↦ rem c • α.val c) :=
    integralTopForm_funSMul_nonneg ho htame hu hhol hrem_nn
  have hpiece : ∀ i : s,
      ∫ z in ball (0 : ℂ) (ρ i.val), complexAreaDensity σ (u ∘ φ i.val) z ≤
        integralTopForm o (fun c ↦ η i c • α.val c) := by
    intro i
    rw [integralTopForm_funSMul_eq_setIntegral_complexAreaDensity o σ hu
      (hφ_smooth i.val i.property) (hφ_emb i.val i.property) (hφ_or i.val i.property)
      (hη_data i).1 (hη_data i).2.1 (hη_data i).2.2.1]
    have hdens_nn : ∀ z ∈ ball (0 : ℂ) (r i.val), 0 ≤ complexAreaDensity σ (u ∘ φ i.val) z :=
      fun z hz ↦ complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame
        ((hhol.isPseudoholomorphicAt (φ i.val z)).comp (hφ_hol i.val i.property z hz))
    have hdens_cont : ContinuousOn (complexAreaDensity σ (u ∘ φ i.val))
        (ball (0 : ℂ) (r i.val)) :=
      continuousOn_complexAreaDensity isOpen_ball (hu.comp_contMDiffOn (hφ_smooth i.val i.property))
    have hprod_int : IntegrableOn
        (fun z ↦ η i (φ i.val z) * complexAreaDensity σ (u ∘ φ i.val) z) (ball (0 : ℂ)
            (r i.val)) := by
      have hK_pre : IsCompact
          ((fun z : ball (0 : ℂ) (r i.val) ↦ φ i.val z.val) ⁻¹' tsupport (η i)) :=
        (hφ_emb i.val i.property).isInducing.isCompact_preimage' (hη_data i).2.1 (by
          refine (hη_data i).2.2.1.trans ?_
          rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩)
      let K : Set ℂ := ((↑) : ball (0 : ℂ) (r i.val) → ℂ) ''
        ((fun z : ball (0 : ℂ) (r i.val) ↦ φ i.val z.val) ⁻¹' tsupport (η i))
      have hK_cpt : IsCompact K := hK_pre.image continuous_subtypeVal
      have hK_sub : K ⊆ ball (0 : ℂ) (r i.val) := by rintro _ ⟨z, _, rfl⟩; exact z.property
      have hcont_prod : ContinuousOn
          (fun z ↦ η i (φ i.val z) * complexAreaDensity σ (u ∘ φ i.val) z)
          (ball (0 : ℂ) (r i.val)) :=
        ((hη_data i).1.continuous.comp_continuousOn
          (hφ_smooth i.val i.property).continuousOn).mul hdens_cont
      have hsupp_sub : Function.support
          (fun z ↦ η i (φ i.val z) * complexAreaDensity σ (u ∘ φ i.val) z) ∩
            ball (0 : ℂ) (r i.val) ⊆ K := by
        rintro z ⟨hsupp, hzb⟩
        refine ⟨⟨z, hzb⟩, ?_, rfl⟩
        exact subset_tsupport _ fun h0 ↦ Function.mem_support.mp hsupp (by simp [h0])
      have hK_int : IntegrableOn
          (fun z ↦ η i (φ i.val z) * complexAreaDensity σ (u ∘ φ i.val) z) K :=
        (hcont_prod.mono hK_sub).integrableOn_compact hK_cpt
      rw [← integrable_indicator_iff isOpen_ball.measurableSet]
      have hind_eq : (ball (0 : ℂ) (r i.val)).indicator
          (fun z ↦ η i (φ i.val z) * complexAreaDensity σ (u ∘ φ i.val) z) =
          K.indicator (fun z ↦ η i (φ i.val z) * complexAreaDensity σ (u ∘ φ i.val) z) := by
        ext z
        by_cases hzk : z ∈ K
        · rw [indicator_of_mem (hK_sub hzk), indicator_of_mem hzk]
        · rw [indicator_of_notMem hzk]
          by_cases hzb : z ∈ ball (0 : ℂ) (r i.val)
          · rw [indicator_of_mem hzb]
            by_contra hne
            exact hzk (hsupp_sub ⟨hne, hzb⟩)
          · rw [indicator_of_notMem hzb]
      rw [hind_eq, integrable_indicator_iff hK_cpt.isClosed.measurableSet]
      exact hK_int
    calc ∫ z in ball (0 : ℂ) (ρ i.val), complexAreaDensity σ (u ∘ φ i.val) z
        = ∫ z in ball (0 : ℂ) (ρ i.val),
            η i (φ i.val z) * complexAreaDensity σ (u ∘ φ i.val) z := by
          refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
          rw [(hη_data i).2.2.2.2 z (ball_subset_closedBall hz), one_mul]
      _ ≤ ∫ z in ball (0 : ℂ) (r i.val),
            η i (φ i.val z) * complexAreaDensity σ (u ∘ φ i.val) z := by
          refine setIntegral_mono_set hprod_int ?_
            (ae_of_all _ fun z hz ↦ ball_subset_ball (hρ_lt i.val i.property).le hz)
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
          exact mul_nonneg ((hη_data i).2.2.2.1 (φ i.val z)).1 (hdens_nn z hz)
  have hsum_le : ∑ i ∈ s, ∫ z in ball (0 : ℂ) (ρ i), complexAreaDensity σ (u ∘ φ i) z ≤
      ∑ i ∈ s.attach, integralTopForm o (fun c ↦ η i c • α.val c) := by
    rw [← Finset.sum_attach s (fun i ↦ ∫ z in ball (0 : ℂ) (ρ i),
      complexAreaDensity σ (u ∘ φ i) z)]
    exact Finset.sum_le_sum fun i _ ↦ hpiece i
  linarith

end LocalizedArea

end TauCeti
