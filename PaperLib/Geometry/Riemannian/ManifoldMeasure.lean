/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.MassNorm
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerAlgebra
public import PaperLib.Geometry.ExteriorCalculus.HodgeStar
public import PaperLib.Geometry.Riemannian.ContinuousForm
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Complex
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Pairing

import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic

/-!
# Borel Riemannian Measure, Fiber Continuity, and Continuous Hodge Star

This module packages the canonical Borel Riemannian measure `DifferentialForm.manifoldMeasure` on
a Lindelöf `C¹` manifold with a continuous Riemannian metric, establishes top-form and Bochner
integral bridges, proves fiberwise continuity of mass norms, Euclidean fiber norms, and top-form
wedge coefficients on the alternating cotangent bundle, and constructs the norm-preserving
continuous Hodge star `DifferentialForm.ContinuousForm.hodgeStar`.

## Main declarations

* `DifferentialForm.manifoldMeasure`, `DifferentialForm.manifoldMeasure_def`,
  `DifferentialForm.integral_manifoldMeasure_eq_riemannianVolume`,
  `DifferentialForm.manifoldMeasure_eq_riemannianVolume`,
  `DifferentialForm.isFiniteMeasure_manifoldMeasure`,
  `DifferentialForm.topFormRatio_eq_topFormCoeff`,
  `DifferentialForm.integralTopForm_smul_riemannianVolumeForm_eq_manifoldMeasure`,
  `DifferentialForm.integralTopForm_eq_integral_topFormRatio_manifoldMeasure`,
  `DifferentialForm.manifoldMeasure_univ_pos`.
* `DifferentialForm.continuous_totalSpace_massNorm`,
  `DifferentialForm.continuous_totalSpace_fiberEuclidNorm`,
  `DifferentialForm.continuous_massNorm`,
  `DifferentialForm.continuous_totalSpace_topFormCoeff_wedge`,
  `DifferentialForm.massNorm_le_sqrt_choose_mul_fiberEuclidNorm`.
* `DifferentialForm.ContinuousForm.hodgeStar`,
  `DifferentialForm.ContinuousForm.toRoughForm_hodgeStar`,
  `DifferentialForm.ContinuousForm.hodgeStar_apply`,
  `DifferentialForm.ContinuousForm.hodgeStar_hodgeStar`,
  `DifferentialForm.ContinuousForm.norm_hodgeStar`,
  `DifferentialForm.ContinuousForm.hodgeStar_ofSmoothForm`.

## References

* Ryohei Chihara, *Proximal algorithm and calibrated cycles*, arXiv:2312.11304 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace DifferentialForm

/-! ### Section 1: Borel Riemannian volume measure -/

section BorelMeasure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H]

/-- Canonical Borel Riemannian volume measure on a Lindelöf `C¹` manifold equipped with a
continuous Riemannian metric, using `borel M` so downstream theorems require no
`[MeasurableSpace M]` or `[BorelSpace M]` arguments. -/
def manifoldMeasure (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    @MeasureTheory.Measure M (borel M) :=
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  TauCeti.riemannianVolume I M

/-- Definitional unfolding of `manifoldMeasure`. -/
theorem manifoldMeasure_def (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    manifoldMeasure I M =
      (let _ : MeasurableSpace M := borel M
       have _ : BorelSpace M := ⟨rfl⟩
       TauCeti.riemannianVolume I M) := by
  rw [manifoldMeasure]

section Bridge

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Under any `[MeasurableSpace M] [BorelSpace M]`, `manifoldMeasure I M` agrees with
`TauCeti.riemannianVolume I M` on all Bochner integrals. -/
theorem integral_manifoldMeasure_eq_riemannianVolume [mM : MeasurableSpace M] [BorelSpace M]
    (f : M → ℝ) :
    @MeasureTheory.integral M ℝ _ _ (borel M) (manifoldMeasure I M) f =
      ∫ x, f x ∂TauCeti.riemannianVolume I M := by
  have hm : borel M = mM := BorelSpace.measurable_eq.symm
  subst hm
  rw [manifoldMeasure_def]

/-- Under any `[MeasurableSpace M] [BorelSpace M]`, `manifoldMeasure I M` has the same measure
values as `TauCeti.riemannianVolume I M`. -/
theorem manifoldMeasure_eq_riemannianVolume [mM : MeasurableSpace M] [BorelSpace M] (s : Set M) :
    manifoldMeasure I M s = TauCeti.riemannianVolume I M s := by
  have hm : borel M = mM := BorelSpace.measurable_eq.symm
  subst hm
  rw [manifoldMeasure_def]

end Bridge

/-- On a compact manifold, `manifoldMeasure I M` is a finite measure. -/
theorem isFiniteMeasure_manifoldMeasure {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    @MeasureTheory.IsFiniteMeasure M (borel M) (manifoldMeasure I M) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  rw [manifoldMeasure_def]
  exact CompactSpace.isFiniteMeasure

/-- `TauCeti.topFormRatio` coincides with `ExteriorCalculus.topFormCoeff` on the oriented tangent
space. -/
theorem topFormRatio_eq_topFormCoeff {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m)) (Ω : TauCeti.RoughForm I M ℝ m)
    (x : M) :
    let _ := o.fact_finrank_tangentSpace x
    TauCeti.topFormRatio o Ω x =
      ExteriorCalculus.topFormCoeff (o.orientationAt x)
        (o.fact_finrank_tangentSpace x).out.symm (Ω x) := by
  dsimp only
  let _ := o.fact_finrank_tangentSpace x
  symm
  refine ExteriorCalculus.topFormCoeff_eq_of_eq_mul_volumeForm (o.orientationAt x)
    (o.fact_finrank_tangentSpace x).out.symm (Ω x) (TauCeti.topFormRatio o Ω x) fun v ↦ ?_
  have h := congrArg (fun (η : TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) ↦ η v)
    (TauCeti.eq_topFormRatio_smul_riemannianVolumeForm o Ω x)
  rw [smul_apply, smul_eq_mul, TauCeti.riemannianVolumeForm_apply] at h
  simpa using h

section BridgeCont

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Top-form integration of `f • riemannianVolumeForm o` on a compact manifold equals the Bochner
integral of `f` against `manifoldMeasure I M`. -/
theorem integralTopForm_smul_riemannianVolumeForm_eq_manifoldMeasure {m : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) {f : M → ℝ} (hf : Continuous f) :
    TauCeti.integralTopForm o (fun x ↦ f x • TauCeti.riemannianVolumeForm o x) =
      @MeasureTheory.integral M ℝ _ _ (borel M) (manifoldMeasure I M) f := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  rw [manifoldMeasure_def]
  exact TauCeti.integralTopForm_smul_riemannianVolumeForm o hf (HasCompactSupport.of_compactSpace f)

/-- Top-form integration of any continuous top form equals the Bochner integral of `topFormRatio`
against `manifoldMeasure I M`. -/
theorem integralTopForm_eq_integral_topFormRatio_manifoldMeasure {m : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) {Ω : TauCeti.RoughForm I M ℝ m}
    (hΩ : TauCeti.IsSmoothForm I 0 Ω) :
    TauCeti.integralTopForm o Ω =
      @MeasureTheory.integral M ℝ _ _ (borel M) (manifoldMeasure I M)
        (TauCeti.topFormRatio o Ω) := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  rw [manifoldMeasure_def]
  exact TauCeti.integralTopForm_eq_integral_topFormRatio o hΩ

/-- On a compact nonempty oriented manifold of positive dimension, `manifoldMeasure I M Set.univ`
has strictly positive real measure. -/
theorem manifoldMeasure_univ_pos [Nonempty M] {m : ℕ} [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) :
    0 < (manifoldMeasure I M Set.univ).toReal := by
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : IsFiniteMeasure (manifoldMeasure I M) := isFiniteMeasure_manifoldMeasure
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  have h1 : TauCeti.integralTopForm o (fun x ↦ (1 : ℝ) • TauCeti.riemannianVolumeForm o x) =
      (manifoldMeasure I M Set.univ).toReal := by
    rw [integralTopForm_smul_riemannianVolumeForm_eq_manifoldMeasure o continuous_const,
      MeasureTheory.integral_const, smul_eq_mul, mul_one, Measure.real_def]
  rw [← h1]
  have hsm : TauCeti.IsSmoothForm I 0 (fun x ↦ (1 : ℝ) • TauCeti.riemannianVolumeForm o x) :=
    (TauCeti.isSmoothForm_riemannianVolumeForm (n := 0) o).fun_smul contMDiff_const
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let _ := o.fact_finrank_tangentSpace x₀
  let b := (o.orientationAt x₀).finOrthonormalBasis (NeZero.pos m) Fact.out
  have hb : b.toBasis.orientation = o.orientationAt x₀ :=
    Orientation.finOrthonormalBasis_orientation (NeZero.pos m) Fact.out (o.orientationAt x₀)
  refine TauCeti.integralTopForm_pos o hsm
    (isCompact_univ.of_isClosed_subset (_root_.isClosed_tsupport _) (Set.subset_univ _))
    (fun x c hc ↦ ?_) ⟨x₀, b.toBasis, hb, ?_⟩
  · let _ := o.fact_finrank_tangentSpace x
    rw [smul_apply, smul_eq_mul, one_mul,
      TauCeti.riemannianVolumeForm_apply]
    exact (Orientation.volumeForm_apply_pos_iff.mpr hc).le
  · rw [smul_apply, smul_eq_mul, one_mul, OrthonormalBasis.coe_toBasis,
      TauCeti.riemannianVolumeForm_apply_orthonormal o x₀ b hb]
    exact one_pos

end BridgeCont

end BorelMeasure

/-! ### Section 2: Fiber continuity on the alternating cotangent bundle -/

section FiberContinuity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma continuous_bundle_eval_orthonormalFrameAt {m l : ℕ}
    (hm : Module.finrank ℝ E = m) (x₀ : M) (v : Fin l → EuclideanSpace ℝ (Fin m)) :
    let c : Module.Basis (Fin m) ℝ E := (Module.finBasis ℝ E).reindex (finCongr hm)
    let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
      EuclideanSpace.basisFun (Fin m) ℝ
    let e := trivializationAt E (TangentSpace I) x₀
    ContinuousOn
      (fun p : Bundle.TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
          (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) ↦
        p.snd (fun i ↦ e.orthonormalFrameAt c b p.proj (v i)))
      (Bundle.TotalSpace.proj ⁻¹' e.baseSet) := by
  intro c b e
  let F := E [⋀^Fin l]→L[ℝ] ℝ
  let V := fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ
  let eA := trivializationAt F V x₀
  have he_sub : e.baseSet ⊆ eA.baseSet := fun y hy ↦ by
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_baseSet]
    exact ⟨hy, by simp [Bundle.Trivial.eq_trivialization]⟩
  have hcoordA : ContinuousOn (fun p : Bundle.TotalSpace F V ↦ (eA p).2)
      (Bundle.TotalSpace.proj ⁻¹' e.baseSet) :=
    continuous_snd.comp_continuousOn
      (eA.continuousOn.mono fun p hp ↦ eA.mem_source.2 (he_sub hp))
  have hvec (i : Fin l) : ContinuousOn
      (fun p : Bundle.TotalSpace F V ↦
        (e ⟨p.proj, e.orthonormalFrameAt c b p.proj (v i)⟩).2)
      (Bundle.TotalSpace.proj ⁻¹' e.baseSet) := by
    have hs : ContinuousOn (fun x : M ↦ TotalSpace.mk' E x (e.orthonormalFrameAt c b x (v i)))
        e.baseSet := e.continuousOn_totalSpaceMk_orthonormalFrameAt c b (v i)
    exact continuous_snd.comp_continuousOn
      (e.continuousOn.comp (hs.comp (FiberBundle.continuous_proj F V).continuousOn fun _ h ↦ h)
        fun p hp ↦ e.mem_source.2 hp)
  let dF := Module.finrank ℝ F
  let bF : Module.Basis (Fin dF) ℝ F := Module.finBasis ℝ F
  have heval : Continuous (fun q : F × (Fin l → E) ↦ q.1 q.2) := by
    have hsum : Continuous (fun q : F × (Fin l → E) ↦
        ∑ r : Fin dF, (bF.coord r).toContinuousLinearMap q.1 * (bF r) q.2) := by
      fun_prop
    refine hsum.congr fun q ↦ ?_
    have hrepr : q.1 = ∑ r : Fin dF, (bF.coord r).toContinuousLinearMap q.1 • bF r :=
      (bF.sum_repr q.1).symm
    conv_rhs => rw [hrepr]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
  refine (heval.comp_continuousOn (hcoordA.prodMk (continuousOn_pi.2 hvec))).congr fun p hp ↦ ?_
  dsimp only [Function.comp_apply]
  have hA_eq : (eA p).2 = p.snd.compContinuousLinearMap (e.symmL ℝ p.proj) := by
    simpa only [F, V, eA, e] using
      FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd x₀ p.snd
  rw [hA_eq, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext i
  dsimp only [Function.comp_apply]
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hp, e.symmL_continuousLinearMapAt hp]

private lemma continuousOn_comp_orthonormalFrameAt {m l : ℕ} (hm : Module.finrank ℝ E = m)
    (x₀ : M) :
    let c : Module.Basis (Fin m) ℝ E := (Module.finBasis ℝ E).reindex (finCongr hm)
    let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
      EuclideanSpace.basisFun (Fin m) ℝ
    let e := trivializationAt E (TangentSpace I) x₀
    ContinuousOn
      (fun p : Bundle.TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
          (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) ↦
        p.snd.compContinuousLinearMap
          (e.orthonormalFrameAt c b p.proj : EuclideanSpace ℝ (Fin m) →L[ℝ] TangentSpace I p.proj))
      (Bundle.TotalSpace.proj ⁻¹' e.baseSet) := by
  intro c b e
  let W := EuclideanSpace ℝ (Fin m) [⋀^Fin l]→L[ℝ] ℝ
  let T := (Fin l → Fin m) → ℝ
  let ev : W →ₗ[ℝ] T :=
    { toFun := fun α u ↦ α (b ∘ u)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    ext w
    have hrepr : w = fun i : Fin l ↦ ∑ j : Fin m, (b.repr (w i) j) • b j :=
      funext fun i ↦ (b.sum_repr (w i)).symm
    change α.toMultilinearMap w = 0
    conv_lhs => rw [hrepr]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]
    have hu0 : α.toMultilinearMap (fun i ↦ b (u i)) = 0 := congrFun hα u
    change (∏ i : Fin l, b.repr (w i) (u i)) • α.toMultilinearMap (fun i ↦ b (u i)) = 0
    rw [hu0, smul_zero]
  let eqv : W ≃ₗ[ℝ] LinearMap.range ev := LinearEquiv.ofInjective ev hev_inj
  have hcomp_cont : ContinuousOn
      (fun p : Bundle.TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
          (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) ↦
        (⟨ev (p.snd.compContinuousLinearMap
            (e.orthonormalFrameAt c b p.proj :
              EuclideanSpace ℝ (Fin m) →L[ℝ] TangentSpace I p.proj)),
          LinearMap.mem_range_self ev _⟩ : LinearMap.range ev))
      (Bundle.TotalSpace.proj ⁻¹' e.baseSet) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine continuousOn_pi.2 fun u ↦ ?_
    exact (continuous_bundle_eval_orthonormalFrameAt hm x₀ (b ∘ u)).congr fun p _ ↦ rfl
  refine (eqv.symm.toLinearMap.continuous_of_finiteDimensional.comp_continuousOn hcomp_cont).congr
    fun p _ ↦ ?_
  exact (eqv.symm_apply_apply _).symm

/-- Pointwise mass norm `p ↦ p.2.massNorm` is continuous on the total space of the alternating
cotangent bundle `⋀^l T*M`. -/
theorem continuous_totalSpace_massNorm {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m)) :
    Continuous (fun p : Bundle.TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) ↦ p.snd.massNorm) := by
  have hm : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
  let c : Module.Basis (Fin m) ℝ E := (Module.finBasis ℝ E).reindex (finCongr hm)
  let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) ℝ
  rw [continuous_iff_continuousAt]
  intro p₀
  let e := trivializationAt E (TangentSpace I) p₀.proj
  have hp₀ : p₀ ∈ Bundle.TotalSpace.proj ⁻¹' e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' p₀.proj
  have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' e.baseSet :
      Set (Bundle.TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ))) :=
    e.open_baseSet.preimage (FiberBundle.continuous_proj _ _)
  have hcont : ContinuousOn (fun p : Bundle.TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) ↦ p.snd.massNorm)
      (Bundle.TotalSpace.proj ⁻¹' e.baseSet) :=
    (ContinuousAlternatingMap.continuous_massNorm.comp_continuousOn
      (continuousOn_comp_orthonormalFrameAt (l := l) hm p₀.proj)).congr fun p _ ↦
      (ContinuousAlternatingMap.massNorm_comp_linearIsometryEquiv p.snd
        (e.orthonormalFrameAt c b p.proj)).symm
  exact hcont.continuousAt (hopen.mem_nhds hp₀)

/-- Pointwise Euclidean norm `p ↦ fiberEuclidNorm (TangentSpace I p.proj) p.2` is continuous on
the total space of the alternating cotangent bundle `⋀^l T*M`. -/
theorem continuous_totalSpace_fiberEuclidNorm {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) :
    Continuous (fun p : Bundle.TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) ↦
      fiberEuclidNorm (TangentSpace I p.proj) p.snd) := by
  have hm : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
  let c : Module.Basis (Fin m) ℝ E := (Module.finBasis ℝ E).reindex (finCongr hm)
  let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) ℝ
  rw [continuous_iff_continuousAt]
  intro p₀
  let e := trivializationAt E (TangentSpace I) p₀.proj
  have hp₀ : p₀ ∈ Bundle.TotalSpace.proj ⁻¹' e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' p₀.proj
  have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' e.baseSet :
      Set (Bundle.TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ))) :=
    e.open_baseSet.preimage (FiberBundle.continuous_proj _ _)
  have hcont : ContinuousOn (fun p : Bundle.TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) ↦
        fiberEuclidNorm (TangentSpace I p.proj) p.snd)
      (Bundle.TotalSpace.proj ⁻¹' e.baseSet) :=
    (continuous_fiberEuclidNorm_map.comp_continuousOn
      (continuousOn_comp_orthonormalFrameAt (l := l) hm p₀.proj)).congr fun p _ ↦ by
      dsimp only [Function.comp_apply]
      simp_rw [fiberEuclidNorm_eq_norm_symm, ← ContinuousAlternatingMap.euclidNorm_def]
      exact (ContinuousAlternatingMap.euclidNorm_comp_linearIsometryEquiv p.snd
        (e.orthonormalFrameAt c b p.proj)).symm
  exact hcont.continuousAt (hopen.mem_nhds hp₀)

/-- Continuity of the pointwise mass norm `x ↦ (ρ x).massNorm` for any continuous form `ρ`. -/
theorem continuous_massNorm {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m))
    (ρ : ContinuousForm I M l) :
    Continuous (fun x : M ↦ (ρ x).massNorm) :=
  (continuous_totalSpace_massNorm (l := l) o).comp ρ.isSmoothForm_zero.contMDiff.continuous

/-- For a continuous `k`-form `α` with `k + l = m`, the wedge top-form pairing
`p ↦ ExteriorCalculus.topFormCoeff (o.orientationAt p.proj) _ ((α p.proj).wedge p.2)` is
continuous on the total space of `⋀^l T*M`. -/
theorem continuous_totalSpace_topFormCoeff_wedge {m k l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : ContinuousForm I M k) :
    Continuous (fun p : Bundle.TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) ↦
      let _ := o.fact_finrank_tangentSpace p.proj
      ExteriorCalculus.topFormCoeff (o.orientationAt p.proj)
        (hkl.trans (o.fact_finrank_tangentSpace p.proj).out.symm) ((α p.proj).wedge p.snd)) := by
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  rw [continuous_iff_continuousAt]
  intro p₀
  let x₀ := p₀.proj
  have hm : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
  let σ : Fin (Module.finrank ℝ E) ≃ Fin m := finCongr hm
  obtain ⟨c, hc, hev⟩ := TauCeti.exists_eventually_riemannianVolumeForm_chartLocalFrame_eq o σ x₀
  have hcne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  let e := trivializationAt E (TangentSpace I) x₀
  let Fk := E [⋀^Fin k]→L[ℝ] ℝ
  let Fl := E [⋀^Fin l]→L[ℝ] ℝ
  let Vk := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ
  let Vl := fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ
  let eAk := trivializationAt Fk Vk x₀
  let eAl := trivializationAt Fl Vl x₀
  have he_sub_k : e.baseSet ⊆ eAk.baseSet := fun y hy ↦ by
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_baseSet]
    exact ⟨hy, by simp [Bundle.Trivial.eq_trivialization]⟩
  have he_sub_l : e.baseSet ⊆ eAl.baseSet := fun y hy ↦ by
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_baseSet]
    exact ⟨hy, by simp [Bundle.Trivial.eq_trivialization]⟩
  have hp₀_base : p₀ ∈ Bundle.TotalSpace.proj ⁻¹' e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x₀
  have hopen_base : IsOpen (Bundle.TotalSpace.proj ⁻¹' e.baseSet :
      Set (Bundle.TotalSpace Fl Vl)) :=
    e.open_baseSet.preimage (FiberBundle.continuous_proj Fl Vl)
  have hα_loc : ContinuousOn (fun y : M ↦ (eAk ⟨y, α y⟩).2) e.baseSet :=
    continuous_snd.comp_continuousOn (eAk.continuousOn.comp
      α.isSmoothForm_zero.contMDiff.continuous.continuousOn
      fun y hy ↦ eAk.mem_source.2 (he_sub_k hy))
  have hp_loc : ContinuousOn (fun p : Bundle.TotalSpace Fl Vl ↦ (eAl p).2)
      (Bundle.TotalSpace.proj ⁻¹' e.baseSet) :=
    continuous_snd.comp_continuousOn
      (eAl.continuousOn.mono fun p hp ↦ eAl.mem_source.2 (he_sub_l hp))
  let wBil : Fk →L[ℝ] Fl →L[ℝ] (E [⋀^Fin (k + l)]→L[ℝ] ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun η ↦ LinearMap.toContinuousLinearMap
          { toFun := fun β ↦ η.wedge β
            map_add' := fun _ _ ↦ ContinuousAlternatingMap.wedge_add_right _ _ _
            map_smul' := fun r β ↦ ContinuousAlternatingMap.wedge_smul_right r _ β }
        map_add' := fun η₁ η₂ ↦
          ContinuousLinearMap.ext fun β ↦ ContinuousAlternatingMap.wedge_add_left η₁ η₂ β
        map_smul' := fun r η ↦
          ContinuousLinearMap.ext fun β ↦ ContinuousAlternatingMap.wedge_smul_left r η β }
  let u : Fin (k + l) → E := fun i ↦ Module.finBasis ℝ E (σ.symm (Fin.cast hkl i))
  have hw_cont : ContinuousAt (fun p : Bundle.TotalSpace Fl Vl ↦
      wBil (eAk ⟨p.proj, α p.proj⟩).2 (eAl p).2 u) p₀ := by
    have hα_p : ContinuousAt (fun p : Bundle.TotalSpace Fl Vl ↦ (eAk ⟨p.proj, α p.proj⟩).2) p₀ :=
      (hα_loc.comp (FiberBundle.continuous_proj Fl Vl).continuousOn fun _ h ↦ h).continuousAt
        (hopen_base.mem_nhds hp₀_base)
    have hp_p : ContinuousAt (fun p : Bundle.TotalSpace Fl Vl ↦ (eAl p).2) p₀ :=
      hp_loc.continuousAt (hopen_base.mem_nhds hp₀_base)
    exact ((ContinuousAlternatingMap.apply ℝ E ℝ u).continuous.continuousAt).comp
      ((continuousAt_const (y := wBil).clm_apply hα_p).clm_apply hp_p)
  have hdens_cont : ContinuousAt
      (fun p : Bundle.TotalSpace Fl Vl ↦ c * TauCeti.chartVolumeDensity (I := I) x₀ p.proj) p₀ := by
    refine continuousAt_const.mul ?_
    have hcd := (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 0) x₀).contMDiffAt
      ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
    exact hcd.continuousAt.comp (FiberBundle.continuous_proj Fl Vl).continuousAt
  have hdens_ne : c * TauCeti.chartVolumeDensity (I := I) x₀ p₀.proj ≠ 0 :=
    mul_ne_zero hcne (TauCeti.chartVolumeDensity_pos (I := I) x₀ (mem_chart_source H x₀)).ne'
  refine (hw_cont.div hdens_cont hdens_ne).congr ?_
  have hev_p : ∀ᶠ p : Bundle.TotalSpace Fl Vl in 𝓝 p₀,
      TauCeti.riemannianVolumeForm o p.proj
          (fun i ↦ Riemannian.Tensor.chartLocalFrame (I := I) x₀ (σ.symm i) p.proj) =
        c * TauCeti.chartVolumeDensity (I := I) x₀ p.proj :=
    (FiberBundle.continuous_proj Fl Vl).continuousAt.eventually hev
  have hchart_p : ∀ᶠ p : Bundle.TotalSpace Fl Vl in 𝓝 p₀, p.proj ∈ (chartAt H x₀).source :=
    (FiberBundle.continuous_proj Fl Vl).continuousAt.eventually
      ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀))
  have hbase_p : ∀ᶠ p : Bundle.TotalSpace Fl Vl in 𝓝 p₀, p.proj ∈ e.baseSet :=
    hopen_base.mem_nhds hp₀_base
  filter_upwards [hev_p, hchart_p, hbase_p] with p hp_vol hp_chart _
  have hAk : (eAk ⟨p.proj, α p.proj⟩).2 =
      (α p.proj).compContinuousLinearMap (e.symmL ℝ p.proj) := by
    simpa only [Fk, Vk, eAk, e] using
      FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd x₀ (α p.proj)
  have hAl : (eAl p).2 = p.snd.compContinuousLinearMap (e.symmL ℝ p.proj) := by
    simpa only [Fl, Vl, eAl, e] using
      FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd x₀ p.snd
  have hnum : wBil (eAk ⟨p.proj, α p.proj⟩).2 (eAl p).2 u =
      ((α p.proj).wedge p.snd) (fun i ↦
        Riemannian.Tensor.chartLocalFrame (I := I) x₀
          (σ.symm (Fin.cast hkl i)) p.proj) := by
    change ((eAk ⟨p.proj, α p.proj⟩).2.wedge (eAl p).2) u = _
    rw [hAk, hAl, ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext i
    exact (Riemannian.Tensor.chartLocalFrame_eq_symmL (I := I) x₀ p.proj
      (σ.symm (Fin.cast hkl i))).symm
  let _ := o.fact_finrank_tangentSpace p.proj
  have hcoeff := ExteriorCalculus.apply_eq_topFormCoeff_mul_volumeForm (o.orientationAt p.proj)
    (hkl.trans (o.fact_finrank_tangentSpace p.proj).out.symm) ((α p.proj).wedge p.snd)
    (fun i ↦ Riemannian.Tensor.chartLocalFrame (I := I) x₀
      (σ.symm (Fin.cast hkl i)) p.proj)
  have hvol_eq : (o.orientationAt p.proj).volumeForm
      ((fun i ↦ Riemannian.Tensor.chartLocalFrame (I := I) x₀
          (σ.symm (Fin.cast hkl i)) p.proj) ∘
        finCongr ((hkl.trans (o.fact_finrank_tangentSpace p.proj).out.symm).trans Fact.out).symm) =
      TauCeti.riemannianVolumeForm o p.proj
        (fun i ↦ Riemannian.Tensor.chartLocalFrame (I := I) x₀ (σ.symm i) p.proj) := by
    rw [TauCeti.riemannianVolumeForm_apply]
    congr 1
  rw [hvol_eq, hp_vol] at hcoeff
  have hdne : c * TauCeti.chartVolumeDensity (I := I) x₀ p.proj ≠ 0 :=
    mul_ne_zero hcne (TauCeti.chartVolumeDensity_pos (I := I) x₀ hp_chart).ne'
  dsimp only [Pi.div_apply]
  rw [hnum, hcoeff, mul_div_cancel_right₀ _ hdne]

/-- Upper comparison between fiberwise mass norm and Euclidean norm on an oriented or general
finite-dimensional inner product space:
`α.massNorm ≤ √((finrank ℝ V).choose k) * fiberEuclidNorm V α`. -/
theorem massNorm_le_sqrt_choose_mul_fiberEuclidNorm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    α.massNorm ≤ Real.sqrt ((Module.finrank ℝ V).choose k) * fiberEuclidNorm V α := by
  obtain ⟨ξ, rfl⟩ := (TauCeti.alternatingFormEquiv V k).surjective α
  rw [ContinuousAlternatingMap.massNorm_alternatingFormEquiv, exteriorPower.massNorm_def,
    fiberEuclidNorm_eq_norm_symm, LinearEquiv.symm_apply_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β ↦ ?_
  obtain ⟨η, rfl⟩ := (TauCeti.alternatingFormEquiv V k).surjective β
  rw [exteriorPower.formDualEquiv_alternatingFormEquiv, Real.norm_eq_abs]
  calc |⟪η, ξ⟫| ≤ ‖η‖ * ‖ξ‖ := abs_real_inner_le_norm η ξ
    _ = ‖ξ‖ * fiberEuclidNorm V (TauCeti.alternatingFormEquiv V k η) := by
        rw [fiberEuclidNorm_eq_norm_symm, LinearEquiv.symm_apply_apply, mul_comm]
    _ ≤ ‖ξ‖ * (Real.sqrt ((Module.finrank ℝ V).choose k) *
          ‖TauCeti.alternatingFormEquiv V k η‖) := by
        gcongr
        exact fiberEuclidNorm_le_sqrt_choose_mul_opNorm _
    _ = Real.sqrt ((Module.finrank ℝ V).choose k) * ‖ξ‖ *
          ‖TauCeti.alternatingFormEquiv V k η‖ := by ring

end FiberContinuity

/-! ### Section 3: Hodge star on continuous differential forms -/

section ContinuousHodgeStar

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

namespace ContinuousForm

/-- The Hodge star `⋆_o : ContinuousForm I M k →ₗ[ℝ] ContinuousForm I M l` for `k + l = m`. -/
def hodgeStar (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    ContinuousForm I M k →ₗ[ℝ] ContinuousForm I M l where
  toFun ρ :=
    ⟨TauCeti.RoughForm.hodgeStar o hkl ρ.toRoughForm,
      let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by
        simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
      let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
        Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
      ρ.isSmoothForm_zero.hodgeStar o hkl⟩
  map_add' ρ₁ ρ₂ := ContinuousForm.ext (map_add (TauCeti.RoughForm.hodgeStar o hkl) _ _)
  map_smul' c ρ := ContinuousForm.ext (map_smul (TauCeti.RoughForm.hodgeStar o hkl) c _)

@[simp]
theorem toRoughForm_hodgeStar (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (ρ : ContinuousForm I M k) :
    (ρ.hodgeStar o hkl).toRoughForm = TauCeti.RoughForm.hodgeStar o hkl ρ.toRoughForm := by
  rw [hodgeStar]; rfl

@[simp]
theorem hodgeStar_apply (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (ρ : ContinuousForm I M k) (x : M) :
    ρ.hodgeStar o hkl x =
      (let _ := o.fact_finrank_tangentSpace x
       (o.orientationAt x).formHodgeStar
         (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (ρ x)) := by
  rw [show (ρ.hodgeStar o hkl x) = (ρ.hodgeStar o hkl).toRoughForm x from rfl,
    toRoughForm_hodgeStar, TauCeti.RoughForm.hodgeStar_apply]

/-- Involution formula `⋆(⋆ρ) = (-1) ^ (k * l) • ρ` on continuous forms. -/
theorem hodgeStar_hodgeStar (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (ρ : ContinuousForm I M k) :
    (ρ.hodgeStar o hkl).hodgeStar o hlk = (-1 : ℝ) ^ (k * l) • ρ := by
  ext x v
  have h := congrFun (TauCeti.RoughForm.hodgeStar_hodgeStar o hkl hlk ρ.toRoughForm) x
  change ((ρ.hodgeStar o hkl).hodgeStar o hlk).toRoughForm x v = ((-1 : ℝ) ^ (k * l) • ρ) x v
  rw [toRoughForm_hodgeStar, toRoughForm_hodgeStar]
  exact congrArg (fun (η : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) ↦ η v) h

/-- `ContinuousForm.hodgeStar` preserves the `C⁰` supremum norm. -/
@[simp]
theorem norm_hodgeStar (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (ρ : ContinuousForm I M k) :
    ‖ρ.hodgeStar o hkl‖ = ‖ρ‖ := by
  have hpt (x : M) :
      fiberEuclidNorm (TangentSpace I x) ((ρ.hodgeStar o hkl).toRoughForm x) =
        fiberEuclidNorm (TangentSpace I x) (ρ.toRoughForm x) := by
    let _ := o.fact_finrank_tangentSpace x
    rw [toRoughForm_hodgeStar, TauCeti.RoughForm.hodgeStar_apply]
    exact fiberEuclidNorm_formHodgeStar (o.orientationAt x) _ (ρ x)
  rw [ContinuousForm.norm_def, ContinuousForm.norm_def]
  simp_rw [hpt]

/-- Continuous linear map packaging `ContinuousForm.hodgeStar` on a compact manifold. -/
def hodgeStarCLM [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    ContinuousForm I M k →L[ℝ] ContinuousForm I M l :=
  (hodgeStar o hkl).mkContinuous 1 fun ρ ↦ by rw [one_mul, norm_hodgeStar]

@[simp]
theorem coe_hodgeStarCLM [CompactSpace M] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (ρ : ContinuousForm I M k) :
    hodgeStarCLM o hkl ρ = ρ.hodgeStar o hkl := by
  rw [hodgeStarCLM]; rfl

end ContinuousForm

end ContinuousHodgeStar

section SmoothHodgeStarCompat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k l : ℕ}

/-- Compatibility of `ContinuousForm.hodgeStar` with `TauCeti.SmoothForm.hodgeStar`. -/
@[simp]
theorem ContinuousForm.hodgeStar_ofSmoothForm
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : TauCeti.SmoothForm I M ℝ k) :
    (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
     (ContinuousForm.ofSmoothForm α).hodgeStar o hkl) =
      ContinuousForm.ofSmoothForm (TauCeti.SmoothForm.hodgeStar o hkl α) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  ext x v
  rw [ContinuousForm.hodgeStar_apply, ContinuousForm.ofSmoothForm_apply,
    ContinuousForm.ofSmoothForm_apply, ← TauCeti.RoughForm.hodgeStar_apply,
    ← TauCeti.SmoothForm.coe_hodgeStar]

end SmoothHodgeStarCompat

end DifferentialForm

end
