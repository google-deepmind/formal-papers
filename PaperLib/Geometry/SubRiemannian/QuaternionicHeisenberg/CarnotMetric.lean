module

public import PaperLib.Geometry.SubRiemannian.HorizontalDistribution
public import PaperLib.Geometry.SubRiemannian.QuaternionicHeisenberg.Homogeneous
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Topology.MetricSpace.Holder

import PaperLib.Geometry.Metric.HopfRinow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Coercive
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# Left-Invariant Riemannian Metric and Carnot–Carathéodory Distance on `QuaternionicHeisenberg`

This module equips the $(4n + 3)$-dimensional quaternionic Heisenberg group
`QuaternionicHeisenberg n` with its global smooth manifold structure, left-invariant smooth
Riemannian metric, rank-$4n$ horizontal distribution
`v.vert = 2 • quatIm (quatDot v.horiz p.horiz)`, and intrinsic Carnot–Carathéodory sub-Riemannian
distance `subRiemannianEDist` / `subRiemannianDist`. For every $n \ge 1$ (`[NeZero n]`), global
Chow–Rashevskii horizontal connectivity yields two-sided Ball–Box / Korányi equivalence
`‖p⁻¹ * q‖_K / 2 ≤ d_CC(p, q) ≤ 7 * ‖p⁻¹ * q‖_K`, showing that `subRiemannianDist 1` is a
continuous homogeneous quasi-norm on `QuaternionicHeisenberg n` and inducing the complete, proper,
geodesic metric space `WithSubRiemannianMetric n`.

## Main declarations

- `QuaternionicHeisenberg.ModelSpace`, `QuaternionicHeisenberg.toModel`,
  `QuaternionicHeisenberg.instChartedSpace`, `QuaternionicHeisenberg.instIsManifold`:
  global smooth manifold structure on `QuaternionicHeisenberg n`.
- `QuaternionicHeisenberg.riemannianMetric`, `QuaternionicHeisenberg.instRiemannianBundle`,
  `QuaternionicHeisenberg.inner_def`: left-invariant analytic Riemannian metric on
  `QuaternionicHeisenberg n`.
- `QuaternionicHeisenberg.horizontalDistribution`,
  `QuaternionicHeisenberg.mem_horizontalDistribution_iff`,
  `QuaternionicHeisenberg.subRiemannianEDist`, `QuaternionicHeisenberg.subRiemannianDist`,
  `QuaternionicHeisenberg.subRiemannianEDist_mul_left`,
  `QuaternionicHeisenberg.subRiemannianEDist_dilation`: horizontal distribution and invariant
  Carnot–Carathéodory sub-Riemannian distance.
- `QuaternionicHeisenberg.subRiemannianEDist_le_seven_mul_koranyiNorm`,
  `QuaternionicHeisenberg.koranyiNorm_div_two_le_subRiemannianEDist`,
  `QuaternionicHeisenberg.subRiemannianEDist_ne_top`,
  `QuaternionicHeisenberg.instIsQuasiNormSubRiemannianDist`: Chow–Rashevskii connectivity,
  Ball–Box comparison, and `IsQuasiNorm` instance for $n \ge 1$.
- `QuaternionicHeisenberg.WithSubRiemannianMetric`: complete, proper, geodesic Carnot–Carathéodory
  metric carrier bi-Lipschitz equivalent to `QuaternionicHeisenberg n`.

## References

* A. O. Ariyo, M. E. Egwe, *Equivalence of Quaternionic Heisenberg Homogeneous Quasi-norms*,
  arXiv:2509.06961 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Quaternion Topology

namespace QuaternionicHeisenberg

/-! ### 1. Global Smooth Manifold Model -/

section ManifoldModel

/-- Model inner-product space `WithLp 2 (ℍⁿ × ℝ³)` for `QuaternionicHeisenberg n`. -/
abbrev ModelSpace (n : ℕ) : Type :=
  WithLp 2 (PiLp 2 (fun _ : Fin n ↦ ℍ) × EuclideanSpace ℝ (Fin 3))

private noncomputable local instance instFiniteDimensionalModelSpace (n : ℕ) :
    FiniteDimensional ℝ (ModelSpace n) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (PiLp 2 (fun _ : Fin n ↦ ℍ)) (EuclideanSpace ℝ (Fin 3))).toLinearEquiv.symm.finiteDimensional

/-- Global coordinate homeomorphism `QuaternionicHeisenberg n ≃ₜ ModelSpace n`. -/
noncomputable def toModel {n : ℕ} : QuaternionicHeisenberg n ≃ₜ ModelSpace n :=
  homeomorphProd.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (PiLp 2 (fun _ : Fin n ↦ ℍ)) (EuclideanSpace ℝ (Fin 3))).symm.toHomeomorph

@[simp, grind =]
theorem toModel_fst {n : ℕ} (p : QuaternionicHeisenberg n) : (toModel p).fst = p.horiz := by
  rw [toModel, Homeomorph.trans_apply, homeomorphProd_apply]
  rfl

@[simp, grind =]
theorem toModel_snd {n : ℕ} (p : QuaternionicHeisenberg n) : (toModel p).snd = p.vert := by
  rw [toModel, Homeomorph.trans_apply, homeomorphProd_apply]
  rfl

theorem toModel_symm_apply {n : ℕ} (x : ModelSpace n) :
    toModel.symm x = ⟨x.fst, x.snd⟩ := by
  rw [toModel, Homeomorph.symm_trans_apply]
  change homeomorphProd.symm (x.fst, x.snd) = _
  rw [homeomorphProd_symm_apply]

/-- Charted space structure on `QuaternionicHeisenberg n` pulled back along `toModel`. -/
noncomputable instance instChartedSpace {n : ℕ} :
    ChartedSpace (ModelSpace n) (QuaternionicHeisenberg n) :=
  toModel.pullbackChartedSpace

/-- `QuaternionicHeisenberg n` is an analytic (`C^ω`) manifold modelled on `ModelSpace n`. -/
instance instIsManifold {n : ℕ} :
    IsManifold 𝓘(ℝ, ModelSpace n) ω (QuaternionicHeisenberg n) :=
  toModel.pullback_isManifold 𝓘(ℝ, ModelSpace n) ω

/-- Analytic global coordinate diffeomorphism `toModelDiffeo`. -/
noncomputable def toModelDiffeo {n : ℕ} :
    QuaternionicHeisenberg n ≃ₘ^ω⟮𝓘(ℝ, ModelSpace n), 𝓘(ℝ, ModelSpace n)⟯ ModelSpace n :=
  toModel.pullbackDiffeomorph 𝓘(ℝ, ModelSpace n) ω

private theorem toModel_eq_diffeo {n : ℕ} :
    (toModel : QuaternionicHeisenberg n → ModelSpace n) = toModelDiffeo :=
  (Homeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, ModelSpace n) ω (toModel (n := n))).symm

private theorem toModel_symm_eq_diffeo {n : ℕ} :
    (toModel.symm : ModelSpace n → QuaternionicHeisenberg n) = toModelDiffeo.symm :=
  (Homeomorph.coe_pullbackDiffeomorph_symm 𝓘(ℝ, ModelSpace n) ω (toModel (n := n))).symm

@[simp, grind =]
theorem toModelDiffeo_apply {n : ℕ} (p : QuaternionicHeisenberg n) :
    toModelDiffeo p = toModel p :=
  congrFun toModel_eq_diffeo.symm p

@[simp, grind =]
theorem toModelDiffeo_symm_apply {n : ℕ} (x : ModelSpace n) :
    (toModelDiffeo (n := n)).symm x = toModel.symm x :=
  congrFun toModel_symm_eq_diffeo.symm x

private theorem extChartAt_self_apply {n : ℕ} (p q : QuaternionicHeisenberg n) :
    extChartAt 𝓘(ℝ, ModelSpace n) p q = toModel q := by
  rw [Homeomorph.pullbackChartedSpace_extChartAt]
  simp

private theorem extChartAt_self_symm_apply {n : ℕ} (p : QuaternionicHeisenberg n)
    (x : ModelSpace n) :
    (extChartAt 𝓘(ℝ, ModelSpace n) p).symm x = toModel.symm x := by
  rw [Homeomorph.pullbackChartedSpace_extChartAt]
  simp

private theorem contMDiff_of_model {n : ℕ} {m : ℕ∞ω}
    {f : QuaternionicHeisenberg n → QuaternionicHeisenberg n}
    {F : ModelSpace n → ModelSpace n} (hF : ContDiff ℝ m F) (hconj : toModel ∘ f = F ∘ toModel) :
    ContMDiff 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) m f := by
  have hf_eq : f = (toModelDiffeo (n := n)).symm ∘ F ∘ (toModelDiffeo (n := n)) := by
    funext p
    have hp := congrFun hconj p
    rw [Function.comp_apply, Function.comp_apply, toModelDiffeo_apply, toModelDiffeo_symm_apply]
    exact toModel.injective (by simpa [Function.comp_apply] using hp)
  rw [hf_eq]
  exact ((toModelDiffeo (n := n)).symm.contMDiff.of_le le_top).comp
    (hF.contMDiff.comp ((toModelDiffeo (n := n)).contMDiff.of_le le_top))

private theorem tangentSpaceCastModel_mfderiv_of_hasFDerivAt {n : ℕ}
    {f : QuaternionicHeisenberg n → QuaternionicHeisenberg n}
    {F : ModelSpace n → ModelSpace n} {L : ModelSpace n →L[ℝ] ModelSpace n}
    {p : QuaternionicHeisenberg n}
    (hf : MDifferentiableAt 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) f p)
    (hF : HasFDerivAt F L (toModel p)) (hconj : toModel ∘ f = F ∘ toModel)
    (v : TangentSpace 𝓘(ℝ, ModelSpace n) p) :
    tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (f p)
        (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) f p v) =
      L (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v) := by
  rw [hf.tangentSpaceCastModel_mfderiv_apply]
  have hw : writtenInExtChartAt 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) p f = F := by
    funext x
    change extChartAt 𝓘(ℝ, ModelSpace n) (f p)
        (f ((extChartAt 𝓘(ℝ, ModelSpace n) p).symm x)) = F x
    rw [extChartAt_self_apply, extChartAt_self_symm_apply]
    have hx := congrFun hconj (toModel.symm x)
    simpa [Function.comp_apply] using hx
  rw [hw, extChartAt_self_apply, hF.fderiv]

private theorem tangentSpaceCastModel_mfderiv_toModel {n : ℕ} (p : QuaternionicHeisenberg n)
    (v : TangentSpace 𝓘(ℝ, ModelSpace n) p) :
    tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (toModel p)
        (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) toModel p v) =
      tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v := by
  have hd : MDifferentiableAt 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) toModel p := by
    rw [toModel_eq_diffeo]
    exact ((toModelDiffeo (n := n)).contMDiff.mdifferentiable (by simp)) p
  rw [hd.tangentSpaceCastModel_mfderiv_apply]
  have hw : writtenInExtChartAt 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) p toModel = id := by
    funext x
    change extChartAt 𝓘(ℝ, ModelSpace n) (toModel p)
        (toModel ((extChartAt 𝓘(ℝ, ModelSpace n) p).symm x)) = x
    rw [extChartAt_self_symm_apply]
    simp
  rw [hw, fderiv_id, ContinuousLinearMap.id_apply]

private theorem tangentSpaceCastModel_curveVelocity_toModel_symm {n : ℕ} {g : ℝ → ModelSpace n}
    {w : ModelSpace n} {t : ℝ} (hg : HasDerivAt g w t) :
    tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (toModel.symm (g t))
        (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ModelSpace n) (toModel.symm ∘ g) t) = w := by
  have hsymm : MDifferentiableAt 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) toModel.symm (g t) := by
    rw [toModel_symm_eq_diffeo]
    exact ((toModelDiffeo (n := n)).symm.contMDiff.mdifferentiable (by simp)) (g t)
  have hvel := hsymm.curveVelocity_comp_mfderiv hg
  have hmfd : MDifferentiableAt 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) toModel
      (toModel.symm (g t)) := by
    rw [toModel_eq_diffeo]
    exact ((toModelDiffeo (n := n)).contMDiff.mdifferentiable (by simp)) _
  have hid : (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) toModel (toModel.symm (g t))).comp
      (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) toModel.symm (g t)) =
      ContinuousLinearMap.id ℝ _ := by
    rw [← mfderiv_comp (g t) (by simpa using hmfd) hsymm,
      show (toModel ∘ toModel.symm : ModelSpace n → ModelSpace n) = id by funext x; simp,
      mfderiv_id]
  have hlhs :
      tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (toModel (toModel.symm (g t)))
          (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) toModel (toModel.symm (g t))
            (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) toModel.symm (g t) w)) =
        tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (toModel.symm (g t))
          (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) toModel.symm (g t) w) :=
    tangentSpaceCastModel_mfderiv_toModel _ _
  have hcast' := congrArg (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (toModel.symm (g t))) hvel
  refine hcast'.trans ?_
  rw [← hlhs]
  have hcomp_id :
      (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) toModel (toModel.symm (g t)))
          (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) toModel.symm (g t) w) = w := by
    exact DFunLike.congr_fun hid w
  rw [hcomp_id, toModel.apply_symm_apply]
  rfl

private theorem deriv_toModel_comp {n : ℕ} {γ : ℝ → QuaternionicHeisenberg n} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelSpace n) γ t) :
    deriv (toModel ∘ γ) t =
      tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (γ t)
        (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ModelSpace n) γ t) := by
  have hm : MDifferentiableAt 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) toModel (γ t) := by
    rw [toModel_eq_diffeo]
    exact ((toModelDiffeo (n := n)).contMDiff.mdifferentiable (by simp)) (γ t)
  have hmap := TauCeti.Manifold.curveVelocityWithin_map hm uniqueDiffWithinAt_univ
    hγ.mdifferentiableWithinAt
  rw [TauCeti.Manifold.curveVelocityWithin_univ, TauCeti.Manifold.curveVelocityWithin_univ] at hmap
  have hcast := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (toModel (γ t))) hmap
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (toModel (γ t))
      (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ModelSpace n) (toModel ∘ γ) t) =
    tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (toModel (γ t))
      (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) toModel (γ t)
        (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ModelSpace n) γ t)) at hcast
  rw [TauCeti.Manifold.curveVelocity_eq_deriv, tangentSpaceCastModel_mfderiv_toModel] at hcast
  exact hcast

end ManifoldModel

/-! ### 2. Left-Invariant Smooth Riemannian Metric -/

section RiemannianMetric

private noncomputable def modelFstL (n : ℕ) :
    ModelSpace n →L[ℝ] PiLp 2 (fun _ : Fin n ↦ ℍ) :=
  WithLp.fstL 2 ℝ (PiLp 2 (fun _ : Fin n ↦ ℍ)) (EuclideanSpace ℝ (Fin 3))

private noncomputable def modelSndL (n : ℕ) :
    ModelSpace n →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  WithLp.sndL 2 ℝ (PiLp 2 (fun _ : Fin n ↦ ℍ)) (EuclideanSpace ℝ (Fin 3))

private noncomputable def modelInHorL (n : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ ℍ) →L[ℝ] ModelSpace n :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (PiLp 2 (fun _ : Fin n ↦ ℍ)) (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (PiLp 2 (fun _ : Fin n ↦ ℍ)) (EuclideanSpace ℝ (Fin 3)))

private noncomputable def modelInVertL (n : ℕ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ModelSpace n :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
    (PiLp 2 (fun _ : Fin n ↦ ℍ)) (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (PiLp 2 (fun _ : Fin n ↦ ℍ)) (EuclideanSpace ℝ (Fin 3)))

private theorem modelFstL_apply {n : ℕ} (v : ModelSpace n) : modelFstL n v = v.fst := rfl

private theorem modelSndL_apply {n : ℕ} (v : ModelSpace n) : modelSndL n v = v.snd := rfl

private theorem modelInHorL_apply {n : ℕ} (q : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    modelInHorL n q = WithLp.toLp 2 (q, (0 : EuclideanSpace ℝ (Fin 3))) := rfl

private theorem modelInVertL_apply {n : ℕ} (t : EuclideanSpace ℝ (Fin 3)) :
    modelInVertL n t = WithLp.toLp 2 ((0 : PiLp 2 (fun _ : Fin n ↦ ℍ)), t) := rfl

private noncomputable def quatDotCLB (n : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ ℍ) →L[ℝ] PiLp 2 (fun _ : Fin n ↦ ℍ) →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v ↦ quatDot u v
            map_add' := fun v₁ v₂ ↦ quatDot_add_right u v₁ v₂
            map_smul' := fun r v ↦ quatDot_smul_right r u v }
      map_add' := fun u₁ u₂ ↦ ContinuousLinearMap.ext fun v ↦ quatDot_add_left u₁ u₂ v
      map_smul' := fun r u ↦ ContinuousLinearMap.ext fun v ↦ quatDot_smul_left r u v }

private noncomputable def twistShiftCLM (n : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ ℍ) →L[ℝ] ModelSpace n →L[ℝ] ModelSpace n :=
  let qIm : ℍ →L[ℝ] ModelSpace n := ((2 : ℝ) • modelInVertL n).comp quatIm
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ qIm.comp (((quatDotCLB n).flip q).comp (modelFstL n))
      map_add' := fun q₁ q₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        simp [quatDotCLB]
      map_smul' := fun r q ↦ ContinuousLinearMap.ext fun v ↦ by
        simp [quatDotCLB] }

private theorem twistShiftCLM_apply (n : ℕ) (q : PiLp 2 (fun _ : Fin n ↦ ℍ))
    (v : ModelSpace n) :
    twistShiftCLM n q v = WithLp.toLp 2 (0, (2 : ℝ) • quatIm (quatDot v.fst q)) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  dsimp [twistShiftCLM]
  simp [modelInVertL_apply, modelFstL_apply, quatDotCLB]

private noncomputable def twistCLM {n : ℕ} (q : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    ModelSpace n →L[ℝ] ModelSpace n :=
  ContinuousLinearMap.id ℝ (ModelSpace n) - twistShiftCLM n q

private theorem twistCLM_fst {n : ℕ} (q : PiLp 2 (fun _ : Fin n ↦ ℍ)) (v : ModelSpace n) :
    (twistCLM q v).fst = v.fst := by
  rw [twistCLM, sub_apply, ContinuousLinearMap.id_apply, WithLp.sub_fst,
    twistShiftCLM_apply]
  simp

private theorem twistCLM_snd {n : ℕ} (q : PiLp 2 (fun _ : Fin n ↦ ℍ)) (v : ModelSpace n) :
    (twistCLM q v).snd = v.snd - (2 : ℝ) • quatIm (quatDot v.fst q) := by
  rw [twistCLM, sub_apply, ContinuousLinearMap.id_apply, WithLp.sub_snd,
    twistShiftCLM_apply]
  rfl

private noncomputable def metricForm {n : ℕ} (x : ModelSpace n) :
    ModelSpace n →L[ℝ] ModelSpace n →L[ℝ] ℝ :=
  (innerSL ℝ : ModelSpace n →L[ℝ] ModelSpace n →L[ℝ] ℝ).bilinearComp
    (twistCLM x.fst) (twistCLM x.fst)

private theorem metricForm_apply {n : ℕ} (x v w : ModelSpace n) :
    metricForm x v w =
      inner ℝ v.fst w.fst +
        inner ℝ (v.snd - (2 : ℝ) • quatIm (quatDot v.fst x.fst))
          (w.snd - (2 : ℝ) • quatIm (quatDot w.fst x.fst)) := by
  change inner ℝ (twistCLM x.fst v) (twistCLM x.fst w) = _
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, twistCLM_fst, twistCLM_snd]

private theorem contDiff_metricForm {n : ℕ} :
    ContDiff ℝ ω (metricForm : ModelSpace n → ModelSpace n →L[ℝ] ModelSpace n →L[ℝ] ℝ) := by
  let _ : NormedAddCommGroup (ModelSpace n →L[ℝ] ModelSpace n →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (ModelSpace n →L[ℝ] ModelSpace n →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (ModelSpace n →L[ℝ] ModelSpace n) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (ModelSpace n →L[ℝ] ModelSpace n) :=
    ContinuousLinearMap.toNormedSpace
  have hL : ContDiff ℝ ω (fun x : ModelSpace n ↦ twistCLM x.fst) :=
    contDiff_const.sub ((twistShiftCLM n).contDiff.comp (modelFstL n).contDiff)
  have hb : ContDiff ℝ ω (fun _ : ModelSpace n ↦
      (innerSL ℝ : ModelSpace n →L[ℝ] ModelSpace n →L[ℝ] ℝ)) :=
    contDiff_const
  exact (contDiffOn_univ.mp (hb.contDiffOn.clm_bilinearComp hL.contDiffOn hL.contDiffOn))

private theorem isCoercive_metricForm {n : ℕ} (x : ModelSpace n) :
    IsCoercive (metricForm x) := by
  refine ⟨(2 + 8 * ‖x.fst‖ ^ 2)⁻¹, by positivity, fun v ↦ ?_⟩
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity), metricForm_apply,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← sq, WithLp.prod_norm_sq_eq_of_L2]
  have hshift : ‖(2 : ℝ) • quatIm (quatDot v.fst x.fst)‖ ≤ 2 * ‖v.fst‖ * ‖x.fst‖ := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_quatIm_le _).trans (norm_quatDot_le _ _)) zero_le_two
  have hsnd : ‖v.snd‖ ^ 2 ≤
      2 * ‖v.snd - (2 : ℝ) • quatIm (quatDot v.fst x.fst)‖ ^ 2 +
        8 * ‖x.fst‖ ^ 2 * ‖v.fst‖ ^ 2 := by
    have htri : ‖v.snd‖ ≤ ‖v.snd - (2 : ℝ) • quatIm (quatDot v.fst x.fst)‖ +
        ‖(2 : ℝ) • quatIm (quatDot v.fst x.fst)‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (v.snd - (2 : ℝ) • quatIm (quatDot v.fst x.fst))
          ((2 : ℝ) • quatIm (quatDot v.fst x.fst))
    have hsq1 : ‖v.snd‖ ^ 2 ≤
        (‖v.snd - (2 : ℝ) • quatIm (quatDot v.fst x.fst)‖ + 2 * ‖v.fst‖ * ‖x.fst‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add le_rfl hshift)) 2
    nlinarith [sq_nonneg (‖v.snd - (2 : ℝ) • quatIm (quatDot v.fst x.fst)‖ -
      2 * ‖v.fst‖ * ‖x.fst‖)]
  nlinarith [sq_nonneg ‖v.fst‖, sq_nonneg ‖x.fst‖,
    sq_nonneg ‖v.snd - (2 : ℝ) • quatIm (quatDot v.fst x.fst)‖,
    mul_nonneg (sq_nonneg ‖x.fst‖) (sq_nonneg ‖v.snd - (2 : ℝ) • quatIm (quatDot v.fst x.fst)‖)]

private noncomputable def modelMetric (n : ℕ) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ModelSpace n) ω (ModelSpace n)
      (fun x : ModelSpace n ↦ TangentSpace 𝓘(ℝ, ModelSpace n) x) :=
  TauCeti.coerciveRiemannianMetric metricForm contDiff_metricForm
    (fun x v w ↦ by
      rw [metricForm_apply, metricForm_apply, real_inner_comm v.fst w.fst,
        real_inner_comm (v.snd - _) (w.snd - _)])
    isCoercive_metricForm

private theorem mfderiv_toModel_injective {n : ℕ} (p : QuaternionicHeisenberg n) :
    Function.Injective (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) toModel p) := by
  intro v₁ v₂ hv
  have hcast := congrArg (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (toModel p)) hv
  rw [tangentSpaceCastModel_mfderiv_toModel, tangentSpaceCastModel_mfderiv_toModel] at hcast
  exact (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p).injective hcast

/-- The left-invariant analytic (`C^ω`) Riemannian metric on `QuaternionicHeisenberg n`. -/
noncomputable def riemannianMetric {n : ℕ} :
    ContMDiffRiemannianMetric 𝓘(ℝ, ModelSpace n) ω (ModelSpace n)
      (fun p : QuaternionicHeisenberg n ↦ TangentSpace 𝓘(ℝ, ModelSpace n) p) :=
  (modelMetric n).pullback toModel
    (by rw [toModel_eq_diffeo]; exact (toModelDiffeo (n := n)).contMDiff)
    mfderiv_toModel_injective

/-- Canonical `RiemannianBundle` instance on `QuaternionicHeisenberg n`. -/
noncomputable instance instRiemannianBundle {n : ℕ} :
    Bundle.RiemannianBundle
      (fun p : QuaternionicHeisenberg n ↦ TangentSpace 𝓘(ℝ, ModelSpace n) p) :=
  ⟨riemannianMetric.toRiemannianMetric⟩

/-- Smooth Riemannian bundle instance on `QuaternionicHeisenberg n`. -/
instance instIsContMDiffRiemannianBundle {n : ℕ} :
    IsContMDiffRiemannianBundle 𝓘(ℝ, ModelSpace n) ω (ModelSpace n)
      (fun p : QuaternionicHeisenberg n ↦ TangentSpace 𝓘(ℝ, ModelSpace n) p) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric

/-- Explicit left-invariant inner product formula on `TangentSpace 𝓘(ℝ, ModelSpace n) p`. -/
theorem inner_def {n : ℕ} (p : QuaternionicHeisenberg n)
    (v w : TangentSpace 𝓘(ℝ, ModelSpace n) p) :
    inner ℝ v w =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).fst
          (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p w).fst +
        inner ℝ ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).snd -
            (2 : ℝ) • quatIm (quatDot
              (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).fst p.horiz))
          ((tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p w).snd -
            (2 : ℝ) • quatIm (quatDot
              (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p w).fst p.horiz)) := by
  change riemannianMetric.inner p v w = _
  rw [riemannianMetric, Bundle.ContMDiffRiemannianMetric.pullback_inner]
  change (modelMetric n).inner (toModel p) _ _ = _
  rw [modelMetric, TauCeti.coerciveRiemannianMetric_inner,
    tangentSpaceCastModel_mfderiv_toModel, tangentSpaceCastModel_mfderiv_toModel,
    metricForm_apply, toModel_fst]

end RiemannianMetric

/-! ### 3. Horizontal Distribution and Invariant Carnot–Carathéodory Distance -/

section HorizontalAndCC

private noncomputable def twistVertCLM {n : ℕ} (p : QuaternionicHeisenberg n) :
    ModelSpace n →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (modelSndL n).comp (twistCLM p.horiz)

private theorem twistVertCLM_apply {n : ℕ} (p : QuaternionicHeisenberg n) (v : ModelSpace n) :
    twistVertCLM p v = v.snd - (2 : ℝ) • quatIm (quatDot v.fst p.horiz) := by
  rw [twistVertCLM, ContinuousLinearMap.comp_apply, modelSndL_apply, twistCLM_snd]

/-- The rank-`4n` left-invariant **horizontal distribution** `ker(dt - 2 Im(dq · q̄))` on
`QuaternionicHeisenberg n`. -/
noncomputable def horizontalDistribution {n : ℕ} (p : QuaternionicHeisenberg n) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, ModelSpace n) p) :=
  LinearMap.ker ((twistVertCLM p).toLinearMap.comp
    (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p).toLinearMap)

private theorem horizontalDistribution_def {n : ℕ} (p : QuaternionicHeisenberg n) :
    horizontalDistribution p =
      LinearMap.ker ((twistVertCLM p).toLinearMap.comp
        (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p).toLinearMap) := by
  rfl

/-- Characterization of horizontal tangent vectors:
`v ∈ horizontalDistribution p ↔ v_t = 2 Im(v_q · p.horiz̄)`. -/
@[simp, grind =]
theorem mem_horizontalDistribution_iff {n : ℕ} {p : QuaternionicHeisenberg n}
    {v : TangentSpace 𝓘(ℝ, ModelSpace n) p} :
    v ∈ horizontalDistribution p ↔
      (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).snd =
        (2 : ℝ) • quatIm (quatDot
          (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).fst p.horiz) := by
  rw [horizontalDistribution_def, LinearMap.mem_ker, LinearMap.comp_apply]
  change twistVertCLM p (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v) = 0 ↔ _
  rw [twistVertCLM_apply, sub_eq_zero]

/-- On `horizontalDistribution p`, the Riemannian norm squared equals `‖v.horiz‖ ^ 2`. -/
theorem norm_sq_of_mem_horizontalDistribution {n : ℕ} {p : QuaternionicHeisenberg n}
    {v : TangentSpace 𝓘(ℝ, ModelSpace n) p} (hv : v ∈ horizontalDistribution p) :
    ‖v‖ ^ 2 = ‖(tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).fst‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_def, mem_horizontalDistribution_iff.mp hv,
    sub_self, inner_zero_left, add_zero, real_inner_self_eq_norm_sq]

/-- On `horizontalDistribution p`, the Riemannian norm equals `‖v.horiz‖`. -/
theorem norm_of_mem_horizontalDistribution {n : ℕ} {p : QuaternionicHeisenberg n}
    {v : TangentSpace 𝓘(ℝ, ModelSpace n) p} (hv : v ∈ horizontalDistribution p) :
    ‖v‖ = ‖(tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) p v).fst‖ := by
  rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_of_mem_horizontalDistribution hv,
    Real.sqrt_sq (norm_nonneg _)]

private noncomputable def mulLeftModelCLM {n : ℕ} (g : QuaternionicHeisenberg n) :
    ModelSpace n →L[ℝ] ModelSpace n :=
  (modelInHorL n).comp (modelFstL n) +
    (modelInVertL n).comp (modelSndL n + ((2 : ℝ) • quatIm).comp
      (((quatDotCLB n).flip g.horiz).comp (modelFstL n)))

private theorem mulLeftModelCLM_fst {n : ℕ} (g : QuaternionicHeisenberg n) (v : ModelSpace n) :
    (mulLeftModelCLM g v).fst = v.fst := by
  simp [mulLeftModelCLM, modelInHorL_apply, modelFstL_apply, modelInVertL_apply]

private theorem mulLeftModelCLM_snd {n : ℕ} (g : QuaternionicHeisenberg n) (v : ModelSpace n) :
    (mulLeftModelCLM g v).snd = v.snd + (2 : ℝ) • quatIm (quatDot v.fst g.horiz) := by
  rw [mulLeftModelCLM, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    WithLp.add_snd, modelInHorL_apply, WithLp.toLp_snd, zero_add,
    modelInVertL_apply, WithLp.toLp_snd]
  simp [modelSndL_apply, modelFstL_apply, quatDotCLB]

private theorem toModel_comp_mul_left {n : ℕ} (g : QuaternionicHeisenberg n) :
    toModel ∘ (fun q : QuaternionicHeisenberg n ↦ g * q) =
      (fun x : ModelSpace n ↦ mulLeftModelCLM g x + toModel g) ∘ toModel := by
  funext q
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  ext <;> simp [mulLeftModelCLM_fst, mulLeftModelCLM_snd, mul_horiz, mul_vert, add_comm,
    add_assoc]

private theorem contMDiff_mul_left {n : ℕ} {m : ℕ∞ω} (g : QuaternionicHeisenberg n) :
    ContMDiff 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) m (fun q : QuaternionicHeisenberg n ↦ g * q) :=
  contMDiff_of_model ((mulLeftModelCLM g).contDiff.add contDiff_const) (toModel_comp_mul_left g)

private theorem tangentSpaceCastModel_mfderiv_mul_left {n : ℕ} (g q : QuaternionicHeisenberg n)
    (v : TangentSpace 𝓘(ℝ, ModelSpace n) q) :
    tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (g * q)
        (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (g * ·) q v) =
      mulLeftModelCLM g (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) q v) :=
  tangentSpaceCastModel_mfderiv_of_hasFDerivAt
    ((contMDiff_mul_left (m := ω) g).mdifferentiable (by simp) q)
    ((mulLeftModelCLM g).hasFDerivAt.add_const (toModel g))
    (toModel_comp_mul_left g) v

/-- Left translations preserve `horizontalDistribution`. -/
theorem mfderiv_mul_left_mem_horizontalDistribution {n : ℕ} (g q : QuaternionicHeisenberg n)
    {v : TangentSpace 𝓘(ℝ, ModelSpace n) q} (hv : v ∈ horizontalDistribution q) :
    mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (g * ·) q v ∈
      horizontalDistribution (g * q) := by
  rw [mem_horizontalDistribution_iff, tangentSpaceCastModel_mfderiv_mul_left,
    mulLeftModelCLM_snd, mulLeftModelCLM_fst, mul_horiz, quatDot_add_right, map_add, smul_add,
    mem_horizontalDistribution_iff.mp hv]
  abel

private theorem norm_mfderiv_mul_left {n : ℕ} (g q : QuaternionicHeisenberg n)
    (v : TangentSpace 𝓘(ℝ, ModelSpace n) q) :
    ‖mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (g * ·) q v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_def, inner_def,
    tangentSpaceCastModel_mfderiv_mul_left, mulLeftModelCLM_fst, mulLeftModelCLM_snd, mul_horiz,
    quatDot_add_right, map_add, smul_add]
  let c := tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) q v
  have hv_eq :
      c.snd + (2 : ℝ) • quatIm (quatDot c.fst g.horiz) -
        ((2 : ℝ) • quatIm (quatDot c.fst g.horiz) +
          (2 : ℝ) • quatIm (quatDot c.fst q.horiz)) =
        c.snd - (2 : ℝ) • quatIm (quatDot c.fst q.horiz) := by
    abel
  change inner ℝ c.fst c.fst +
      inner ℝ (c.snd + (2 : ℝ) • quatIm (quatDot c.fst g.horiz) -
        ((2 : ℝ) • quatIm (quatDot c.fst g.horiz) + (2 : ℝ) • quatIm (quatDot c.fst q.horiz)))
        (c.snd + (2 : ℝ) • quatIm (quatDot c.fst g.horiz) -
        ((2 : ℝ) • quatIm (quatDot c.fst g.horiz) + (2 : ℝ) • quatIm (quatDot c.fst q.horiz))) =
      inner ℝ c.fst c.fst +
      inner ℝ (c.snd - (2 : ℝ) • quatIm (quatDot c.fst q.horiz))
        (c.snd - (2 : ℝ) • quatIm (quatDot c.fst q.horiz))
  rw [hv_eq]

private noncomputable def dilationModelCLM {n : ℕ} (r : ℝ) :
    ModelSpace n →L[ℝ] ModelSpace n :=
  (r • modelInHorL n).comp (modelFstL n) + ((r ^ 2) • modelInVertL n).comp (modelSndL n)

private theorem dilationModelCLM_fst {n : ℕ} (r : ℝ) (v : ModelSpace n) :
    (dilationModelCLM r v).fst = r • v.fst := by
  simp [dilationModelCLM, modelInHorL_apply, modelFstL_apply, modelInVertL_apply]

private theorem dilationModelCLM_snd {n : ℕ} (r : ℝ) (v : ModelSpace n) :
    (dilationModelCLM r v).snd = (r ^ 2) • v.snd := by
  simp [dilationModelCLM, modelInHorL_apply, modelInVertL_apply, modelSndL_apply]

private theorem toModel_comp_dilation {n : ℕ} (r : ℝ) :
    toModel ∘ (dilation (n := n) r) = dilationModelCLM r ∘ toModel := by
  funext p
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  ext <;> simp [dilationModelCLM_fst, dilationModelCLM_snd, dilation_horiz, dilation_vert]

/-- Every parabolic dilation `dilation r` is `C^m` smooth (`m : ℕ∞ω`). -/
theorem contMDiff_dilation {n : ℕ} {m : ℕ∞ω} (r : ℝ) :
    ContMDiff 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) m (dilation (n := n) r) :=
  contMDiff_of_model (dilationModelCLM r).contDiff (toModel_comp_dilation r)

private theorem tangentSpaceCastModel_mfderiv_dilation {n : ℕ} (r : ℝ)
    (q : QuaternionicHeisenberg n) (v : TangentSpace 𝓘(ℝ, ModelSpace n) q) :
    tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (dilation r q)
        (mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (dilation r) q v) =
      dilationModelCLM r (tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) q v) :=
  tangentSpaceCastModel_mfderiv_of_hasFDerivAt
    ((contMDiff_dilation (m := ω) r).mdifferentiable (by simp) q)
    (dilationModelCLM r).hasFDerivAt
    (toModel_comp_dilation r) v

/-- Parabolic dilations preserve `horizontalDistribution`. -/
theorem mfderiv_dilation_mem_horizontalDistribution {n : ℕ} (r : ℝ)
    (q : QuaternionicHeisenberg n) {v : TangentSpace 𝓘(ℝ, ModelSpace n) q}
    (hv : v ∈ horizontalDistribution q) :
    mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (dilation r) q v ∈
      horizontalDistribution (dilation r q) := by
  rw [mem_horizontalDistribution_iff, tangentSpaceCastModel_mfderiv_dilation,
    dilationModelCLM_snd, dilationModelCLM_fst, dilation_horiz,
    mem_horizontalDistribution_iff.mp hv, quatDot_smul_left, quatDot_smul_right,
    map_smul, map_smul, smul_smul, smul_smul, smul_smul]
  ring_nf

private theorem norm_mfderiv_dilation_of_mem_horizontalDistribution {n : ℕ} (r : ℝ)
    (q : QuaternionicHeisenberg n) {v : TangentSpace 𝓘(ℝ, ModelSpace n) q}
    (hv : v ∈ horizontalDistribution q) :
    ‖mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) (dilation r) q v‖ = |r| * ‖v‖ := by
  rw [norm_of_mem_horizontalDistribution (mfderiv_dilation_mem_horizontalDistribution r q hv),
    norm_of_mem_horizontalDistribution hv, tangentSpaceCastModel_mfderiv_dilation,
    dilationModelCLM_fst, norm_smul, Real.norm_eq_abs]

/-- The **Carnot–Carathéodory extended sub-Riemannian distance** on `QuaternionicHeisenberg n`. -/
noncomputable def subRiemannianEDist {n : ℕ} (p q : QuaternionicHeisenberg n) : ℝ≥0∞ :=
  Manifold.carnotCaratheodoryEDist 𝓘(ℝ, ModelSpace n) horizontalDistribution p q

/-- Definitional unfolding of `QuaternionicHeisenberg.subRiemannianEDist`. -/
theorem subRiemannianEDist_def {n : ℕ} (p q : QuaternionicHeisenberg n) :
    subRiemannianEDist p q =
      Manifold.carnotCaratheodoryEDist 𝓘(ℝ, ModelSpace n) horizontalDistribution p q := by
  rfl

@[simp]
theorem subRiemannianEDist_self {n : ℕ} (p : QuaternionicHeisenberg n) :
    subRiemannianEDist p p = 0 :=
  Manifold.carnotCaratheodoryEDist_self p

theorem subRiemannianEDist_comm {n : ℕ} (p q : QuaternionicHeisenberg n) :
    subRiemannianEDist p q = subRiemannianEDist q p :=
  Manifold.carnotCaratheodoryEDist_comm p q

theorem subRiemannianEDist_triangle {n : ℕ} (p q r : QuaternionicHeisenberg n) :
    subRiemannianEDist p r ≤ subRiemannianEDist p q + subRiemannianEDist q r :=
  Manifold.carnotCaratheodoryEDist_triangle p q r

private theorem subRiemannianEDist_map_le {n : ℕ}
    {F : QuaternionicHeisenberg n → QuaternionicHeisenberg n} {c : ℝ≥0} (hc : 0 < c)
    (hF : ContMDiff 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) 1 F)
    (hhor : ∀ q, ∀ v ∈ horizontalDistribution q,
      mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) F q v ∈ horizontalDistribution (F q))
    (hnorm : ∀ q, ∀ v ∈ horizontalDistribution q,
      ‖mfderiv 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) F q v‖ ≤ (c : ℝ) * ‖v‖)
    (p q : QuaternionicHeisenberg n) :
    subRiemannianEDist (F p) (F q) ≤ (c : ℝ≥0∞) * subRiemannianEDist p q := by
  refine le_of_forall_gt fun b hb ↦ ?_
  have hc_pos : (0 : ℝ≥0∞) < c := ENNReal.coe_pos.mpr hc
  have hdiv : subRiemannianEDist p q < b / c :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hc_pos.ne') (Or.inl ENNReal.coe_ne_top)).mpr
      (by simpa [mul_comm] using hb)
  obtain ⟨η, h0, h1, hη, hηhor, hlen, -⟩ :=
    Manifold.exists_isHorizontalCurve_lt_of_carnotCaratheodoryEDist_lt hdiv
  have hηd : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelSpace n) η := hη.mdifferentiable one_ne_zero
  have hFd : MDifferentiable 𝓘(ℝ, ModelSpace n) 𝓘(ℝ, ModelSpace n) F :=
    hF.mdifferentiable one_ne_zero
  have hcomp_hor :
      Manifold.IsHorizontalCurve 𝓘(ℝ, ModelSpace n) horizontalDistribution (F ∘ η) :=
    Manifold.isHorizontalCurve_iff.mpr fun t ↦ by
      rw [mfderiv_comp t (hFd (η t)) (hηd t), ContinuousLinearMap.comp_apply]
      exact hhor (η t) _ (Manifold.isHorizontalCurve_iff.mp hηhor t)
  have hpath : Manifold.pathELength 𝓘(ℝ, ModelSpace n) (F ∘ η) 0 1 ≤
      (c : ℝ≥0∞) * Manifold.pathELength 𝓘(ℝ, ModelSpace n) η 0 1 := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
      Manifold.pathELength_eq_lintegral_mfderiv_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun t ↦ ?_
    rw [mfderiv_comp t (hFd (η t)) (hηd t), ContinuousLinearMap.comp_apply]
    have hn := hnorm (η t) _ (Manifold.isHorizontalCurve_iff.mp hηhor t)
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe]
    simpa using hn
  have hle : subRiemannianEDist (F p) (F q) ≤
      Manifold.pathELength 𝓘(ℝ, ModelSpace n) (F ∘ η) 0 1 :=
    Manifold.carnotCaratheodoryEDist_le_pathELength (hF.comp hη).contMDiffOn
      (hcomp_hor.isHorizontalCurveOn ((hF.comp hη).mdifferentiable one_ne_zero) (Icc 0 1))
      (by simp [h0]) (by simp [h1]) zero_le_one
  have hmul_lt :
      (c : ℝ≥0∞) * Manifold.pathELength 𝓘(ℝ, ModelSpace n) η 0 1 < (c : ℝ≥0∞) * (b / c) :=
    mul_comm (c : ℝ≥0∞) _ ▸ mul_comm (c : ℝ≥0∞) (b / c) ▸
      ENNReal.mul_lt_mul_left hc_pos.ne' ENNReal.coe_ne_top hlen
  exact (hle.trans hpath).trans_lt (hmul_lt.trans_eq
    (ENNReal.mul_div_cancel hc_pos.ne' ENNReal.coe_ne_top))

/-- Left-translation invariance of `subRiemannianEDist`. -/
@[simp]
theorem subRiemannianEDist_mul_left {n : ℕ} (g p q : QuaternionicHeisenberg n) :
    subRiemannianEDist (g * p) (g * q) = subRiemannianEDist p q := by
  have hle (a b b' : QuaternionicHeisenberg n) :
      subRiemannianEDist (a * b) (a * b') ≤ subRiemannianEDist b b' := by
    simpa using subRiemannianEDist_map_le (c := 1) zero_lt_one (contMDiff_mul_left a)
      (fun x _ hv ↦ mfderiv_mul_left_mem_horizontalDistribution a x hv)
      (fun x v _ ↦ by simp [norm_mfderiv_mul_left]) b b'
  exact le_antisymm (hle g p q) (by simpa [inv_mul_cancel_left] using hle g⁻¹ (g * p) (g * q))

theorem subRiemannianEDist_eq_one_inv_mul {n : ℕ} (p q : QuaternionicHeisenberg n) :
    subRiemannianEDist p q = subRiemannianEDist 1 (p⁻¹ * q) := by
  simpa [mul_inv_cancel_left] using (subRiemannianEDist_mul_left p⁻¹ p q).symm

private theorem subRiemannianEDist_self_mul_right {n : ℕ} (p q : QuaternionicHeisenberg n) :
    subRiemannianEDist p (p * q) = subRiemannianEDist 1 q := by
  simpa using subRiemannianEDist_mul_left p 1 q

/-- Parabolic dilation scaling
`subRiemannianEDist (dilation r p) (dilation r q) = |r| * d_CC(p, q)`. -/
theorem subRiemannianEDist_dilation {n : ℕ} (r : ℝ) (p q : QuaternionicHeisenberg n) :
    subRiemannianEDist (dilation r p) (dilation r q) =
      ENNReal.ofReal |r| * subRiemannianEDist p q := by
  have hle {s : ℝ} (hs : s ≠ 0) (a b : QuaternionicHeisenberg n) :
      subRiemannianEDist (dilation s a) (dilation s b) ≤
        ENNReal.ofReal |s| * subRiemannianEDist a b := by
    have hpos : (0 : ℝ≥0) < ⟨|s|, abs_nonneg s⟩ := by exact_mod_cast abs_pos.mpr hs
    rw [ENNReal.ofReal_eq_coe_nnreal (abs_nonneg s)]
    exact subRiemannianEDist_map_le (c := ⟨|s|, abs_nonneg s⟩) hpos (contMDiff_dilation (m := 1) s)
      (fun x _ hv ↦ mfderiv_dilation_mem_horizontalDistribution s x hv)
      (fun x _ hv ↦ (norm_mfderiv_dilation_of_mem_horizontalDistribution s x hv).le) a b
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · refine le_antisymm (hle hr p q) ?_
    have hinv := hle (inv_ne_zero hr) (dilation r p) (dilation r q)
    rw [dilation_dilation, dilation_dilation, inv_mul_cancel₀ hr, dilation_one,
      MonoidHom.id_apply, MonoidHom.id_apply, abs_inv] at hinv
    have habs_pos : 0 < |r| := abs_pos.mpr hr
    calc ENNReal.ofReal |r| * subRiemannianEDist p q
        ≤ ENNReal.ofReal |r| * (ENNReal.ofReal |r|⁻¹ *
            subRiemannianEDist (dilation r p) (dilation r q)) :=
          mul_le_mul_of_nonneg_left hinv bot_le
      _ = (ENNReal.ofReal |r| * ENNReal.ofReal |r|⁻¹) *
            subRiemannianEDist (dilation r p) (dilation r q) := (mul_assoc _ _ _).symm
      _ = subRiemannianEDist (dilation r p) (dilation r q) := by
          rw [← ENNReal.ofReal_mul habs_pos.le, mul_inv_cancel₀ habs_pos.ne', ENNReal.ofReal_one,
            one_mul]

end HorizontalAndCC

/-! ### 4. Chow–Rashevskii Finiteness and Two-Sided Ball–Box Comparison -/

section ChowRashevskii

private theorem subRiemannianEDist_one_horiz_le {n : ℕ} (q : PiLp 2 (fun _ : Fin n ↦ ℍ)) :
    subRiemannianEDist 1 (⟨q, 0⟩ : QuaternionicHeisenberg n) ≤ ENNReal.ofReal ‖q‖ := by
  let g : ℝ → ModelSpace n := fun s ↦ WithLp.toLp 2 (s • q, (0 : EuclideanSpace ℝ (Fin 3)))
  let γ : ℝ → QuaternionicHeisenberg n := toModel.symm ∘ g
  let w : ModelSpace n := WithLp.toLp 2 (q, (0 : EuclideanSpace ℝ (Fin 3)))
  have hg_diff : ContDiff ℝ 1 g := by
    have hfun : g = fun s : ℝ ↦ s • w := by
      funext s
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
      ext <;> simp [g, w]
    rw [hfun]
    exact contDiff_id.smul contDiff_const
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelSpace n) 1 γ := by
    rw [show γ = (toModelDiffeo (n := n)).symm ∘ g by
      funext t; exact (toModelDiffeo_symm_apply (g t)).symm]
    exact ((toModelDiffeo (n := n)).symm.contMDiff.of_le le_top).comp hg_diff.contMDiff
  have hvel (s : ℝ) :
      tangentSpaceCastModel 𝓘(ℝ, ModelSpace n) (γ s)
          (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ModelSpace n) γ s) = w := by
    refine tangentSpaceCastModel_curveVelocity_toModel_symm ?_
    have hfun : g = fun t : ℝ ↦ t • w := by
      funext t
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
      ext <;> simp [g, w]
    rw [hfun]
    simpa using (hasDerivAt_id s).smul_const w
  have hhor : Manifold.IsHorizontalCurve 𝓘(ℝ, ModelSpace n) horizontalDistribution γ :=
    Manifold.isHorizontalCurve_iff_curveVelocity.mpr fun s ↦ by
      rw [mem_horizontalDistribution_iff, hvel s]
      have hγh : (γ s).horiz = s • q := by simp [γ, g, toModel_symm_apply]
      simp [w, hγh, quatDot_smul_right]
  have hnorm (s : ℝ) :
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelSpace n) γ s 1‖ₑ = ENNReal.ofReal ‖q‖ := by
    rw [← ofReal_norm]
    change ENNReal.ofReal ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelSpace n) γ s (1 : ℝ)‖ = _
    rw [← TauCeti.Manifold.curveVelocity_apply,
      norm_of_mem_horizontalDistribution
        (Manifold.isHorizontalCurve_iff_curveVelocity.mp hhor s),
      hvel s]
    rfl
  have hlen : Manifold.pathELength 𝓘(ℝ, ModelSpace n) γ 0 1 = ENNReal.ofReal ‖q‖ := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    simp_rw [hnorm]
    simp
  rw [← hlen]
  exact Manifold.carnotCaratheodoryEDist_le_pathELength hγ.contMDiffOn
    (hhor.isHorizontalCurveOn (hγ.mdifferentiable one_ne_zero) (Icc 0 1))
    (QuaternionicHeisenberg.ext (by simp [γ, g, toModel_symm_apply])
      (by simp [γ, g, toModel_symm_apply]))
    (QuaternionicHeisenberg.ext (by simp [γ, g, toModel_symm_apply])
      (by simp [γ, g, toModel_symm_apply])) zero_le_one

private theorem subRiemannianEDist_one_vert_axis_le {n : ℕ} [NeZero n] (m : Fin 3) (c : ℝ) :
    subRiemannianEDist 1
        (⟨0, c • EuclideanSpace.single m (1 : ℝ)⟩ : QuaternionicHeisenberg n) ≤
      ENNReal.ofReal (2 * Real.sqrt |c|) := by
  let s : ℝ := Real.sqrt |c| / 2
  have hs : 0 ≤ s := by positivity
  let j0 : Fin n := 0
  let a : PiLp 2 (fun _ : Fin n ↦ ℍ) := WithLp.toLp 2 (Pi.single j0 (s : ℍ))
  let ε : ℝ := if 0 ≤ c then 1 else -1
  let q_unit : ℍ :=
    match m with
    | ⟨0, _⟩ => ⟨0, ε * s, 0, 0⟩
    | ⟨1, _⟩ => ⟨0, 0, ε * s, 0⟩
    | ⟨2, _⟩ => ⟨0, 0, 0, ε * s⟩
  let b : PiLp 2 (fun _ : Fin n ↦ ℍ) := WithLp.toLp 2 (Pi.single j0 q_unit)
  have hnorm_a : ‖a‖ = s := by
    rw [PiLp.norm_eq_of_L2]
    have ha : ∀ j : Fin n, ‖a.ofLp j‖ ^ 2 = if j = j0 then s ^ 2 else 0 := fun j ↦ by
      by_cases hj : j = j0
      · subst hj; simp [a, Real.norm_of_nonneg hs]
      · simp [a, hj]
    simp only [ha, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Real.sqrt_sq hs]
  have hnorm_b : ‖b‖ = s := by
    rw [PiLp.norm_eq_of_L2]
    have hb : ∀ j : Fin n, ‖b.ofLp j‖ ^ 2 = if j = j0 then s ^ 2 else 0 := fun j ↦ by
      by_cases hj : j = j0
      · subst hj
        have hqu : ‖q_unit‖ ^ 2 = s ^ 2 := by
          rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
          fin_cases m <;> simp [q_unit, ε]
        simp [b, hqu]
      · simp [b, hj]
    simp only [hb, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Real.sqrt_sq hs]
  have hquatDot_ba : quatDot b a = q_unit * (s : ℍ) := by
    rw [quatDot_def, Finset.sum_eq_single j0]
    · simp [a, b]
    · intro j _ hj; simp [b, hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j0))
  have hs2 : 4 * (ε * (s * s)) = c := by
    have h4s : 4 * (s * s) = |c| := by
      dsimp [s]
      have := Real.sq_sqrt (abs_nonneg c)
      nlinarith
    rcases le_or_gt 0 c with hc | hc
    · simp only [ε, hc, ↓reduceIte, one_mul]
      linarith [abs_of_nonneg hc]
    · simp only [ε, not_le.mpr hc, ↓reduceIte, neg_mul, one_mul]
      linarith [abs_of_neg hc]
  have hloop :
      (⟨a, 0⟩ : QuaternionicHeisenberg n) * ⟨b, 0⟩ * ⟨-a, 0⟩ * ⟨-b, 0⟩ =
        ⟨0, c • EuclideanSpace.single m (1 : ℝ)⟩ := by
    refine QuaternionicHeisenberg.ext (by simp) ?_
    simp only [mul_horiz, mul_vert, zero_add, add_zero, quatDot_add_right, quatDot_neg_left,
      quatDot_neg_right, map_add, map_neg, quatIm_quatDot_self, neg_zero, smul_add, smul_neg]
    have hswap : quatIm (quatDot a b) = -quatIm (quatDot b a) := quatIm_quatDot_swap a b
    rw [hswap, smul_neg, neg_neg, hquatDot_ba]
    refine PiLp.ext fun k ↦ ?_
    fin_cases m <;> fin_cases k <;> simp [q_unit] <;> linarith [hs2]
  have hprod4 (u₁ u₂ u₃ u₄ : QuaternionicHeisenberg n) :
      subRiemannianEDist 1 (u₁ * u₂ * u₃ * u₄) ≤
        subRiemannianEDist 1 u₁ + subRiemannianEDist 1 u₂ +
          subRiemannianEDist 1 u₃ + subRiemannianEDist 1 u₄ := by
    have h1 := subRiemannianEDist_triangle 1 (u₁ * u₂ * u₃) (u₁ * u₂ * u₃ * u₄)
    have h2 := subRiemannianEDist_triangle 1 (u₁ * u₂) (u₁ * u₂ * u₃)
    have h3 := subRiemannianEDist_triangle 1 u₁ (u₁ * u₂)
    rw [subRiemannianEDist_self_mul_right] at h1 h2 h3
    exact h1.trans (add_le_add_left (h2.trans (add_le_add_left h3 _)) _)
  rw [← hloop]
  refine (hprod4 ⟨a, 0⟩ ⟨b, 0⟩ ⟨-a, 0⟩ ⟨-b, 0⟩).trans ?_
  have hstep :
      subRiemannianEDist 1 (⟨a, 0⟩ : QuaternionicHeisenberg n) +
        subRiemannianEDist 1 ⟨b, 0⟩ +
        subRiemannianEDist 1 ⟨-a, 0⟩ +
        subRiemannianEDist 1 ⟨-b, 0⟩ ≤
      ENNReal.ofReal s + ENNReal.ofReal s + ENNReal.ofReal s + ENNReal.ofReal s := by
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
    · simpa [hnorm_a] using subRiemannianEDist_one_horiz_le a
    · simpa [hnorm_b] using subRiemannianEDist_one_horiz_le b
    · simpa [norm_neg, hnorm_a] using subRiemannianEDist_one_horiz_le (-a)
    · simpa [norm_neg, hnorm_b] using subRiemannianEDist_one_horiz_le (-b)
  refine hstep.trans_eq ?_
  rw [← ENNReal.ofReal_add hs hs, ← ENNReal.ofReal_add (by positivity) hs,
    ← ENNReal.ofReal_add (by positivity) hs]
  congr 1
  dsimp [s]
  ring

/-- Global Chow–Rashevskii / Ball–Box upper bound (`[NeZero n]`):
`subRiemannianEDist p q ≤ ENNReal.ofReal (7 * koranyiNorm (p⁻¹ * q))`. -/
theorem subRiemannianEDist_le_seven_mul_koranyiNorm {n : ℕ} [NeZero n]
    (p q : QuaternionicHeisenberg n) :
    subRiemannianEDist p q ≤ ENNReal.ofReal (7 * koranyiNorm (p⁻¹ * q)) := by
  rw [subRiemannianEDist_eq_one_inv_mul p q]
  set u : QuaternionicHeisenberg n := p⁻¹ * q
  let v₀ : QuaternionicHeisenberg n := ⟨0, u.vert 0 • EuclideanSpace.single 0 (1 : ℝ)⟩
  let v₁ : QuaternionicHeisenberg n := ⟨0, u.vert 1 • EuclideanSpace.single 1 (1 : ℝ)⟩
  let v₂ : QuaternionicHeisenberg n := ⟨0, u.vert 2 • EuclideanSpace.single 2 (1 : ℝ)⟩
  have hu_fac : u = ⟨u.horiz, 0⟩ * v₀ * v₁ * v₂ := by
    refine QuaternionicHeisenberg.ext (by simp [v₀, v₁, v₂]) ?_
    simp only [mul_horiz, mul_vert, zero_add, add_zero, quatDot_zero_left, map_zero,
      smul_zero, v₀, v₁, v₂]
    refine PiLp.ext fun k ↦ ?_
    fin_cases k <;> simp
  have hprod4 (w₀ w₁ w₂ w₃ : QuaternionicHeisenberg n) :
      subRiemannianEDist 1 (w₀ * w₁ * w₂ * w₃) ≤
        subRiemannianEDist 1 w₀ + subRiemannianEDist 1 w₁ +
          subRiemannianEDist 1 w₂ + subRiemannianEDist 1 w₃ := by
    have h1 := subRiemannianEDist_triangle 1 (w₀ * w₁ * w₂) (w₀ * w₁ * w₂ * w₃)
    have h2 := subRiemannianEDist_triangle 1 (w₀ * w₁) (w₀ * w₁ * w₂)
    have h3 := subRiemannianEDist_triangle 1 w₀ (w₀ * w₁)
    rw [subRiemannianEDist_self_mul_right] at h1 h2 h3
    exact h1.trans (add_le_add_left (h2.trans (add_le_add_left h3 _)) _)
  rw [hu_fac]
  refine (hprod4 ⟨u.horiz, 0⟩ v₀ v₁ v₂).trans ?_
  have hle_sum :
      subRiemannianEDist 1 (⟨u.horiz, 0⟩ : QuaternionicHeisenberg n) +
        subRiemannianEDist 1 v₀ + subRiemannianEDist 1 v₁ + subRiemannianEDist 1 v₂ ≤
      ENNReal.ofReal (‖u.horiz‖ + 2 * Real.sqrt |u.vert 0| +
        2 * Real.sqrt |u.vert 1| + 2 * Real.sqrt |u.vert 2|) := by
    have hs1 := subRiemannianEDist_one_horiz_le u.horiz
    have hs2 := subRiemannianEDist_one_vert_axis_le (n := n) 0 (u.vert 0)
    have hs3 := subRiemannianEDist_one_vert_axis_le (n := n) 1 (u.vert 1)
    have hs4 := subRiemannianEDist_one_vert_axis_le (n := n) 2 (u.vert 2)
    have hcomb := add_le_add (add_le_add (add_le_add hs1 hs2) hs3) hs4
    refine hcomb.trans_eq ?_
    rw [← ENNReal.ofReal_add (norm_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine hle_sum.trans (ENNReal.ofReal_le_ofReal ?_)
  have hk_h : ‖u.horiz‖ ≤ koranyiNorm u := norm_horiz_le_koranyiNorm u
  have hk_v : Real.sqrt ‖u.vert‖ ≤ koranyiNorm u :=
    (Real.sqrt_le_sqrt (norm_vert_le_koranyiNorm_sq u)).trans_eq
      (Real.sqrt_sq (koranyiNorm_nonneg u))
  have hm (k : Fin 3) : Real.sqrt |u.vert k| ≤ Real.sqrt ‖u.vert‖ :=
    Real.sqrt_le_sqrt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u.vert k)
  rw [← hu_fac]
  linarith [hm 0, hm 1, hm 2]

/-- Global Chow–Rashevskii connectivity (`[NeZero n]`): `subRiemannianEDist p q < ⊤`. -/
theorem subRiemannianEDist_lt_top {n : ℕ} [NeZero n] (p q : QuaternionicHeisenberg n) :
    subRiemannianEDist p q < ⊤ :=
  (subRiemannianEDist_le_seven_mul_koranyiNorm p q).trans_lt ENNReal.ofReal_lt_top

/-- Finiteness of `subRiemannianEDist p q` for `n ≥ 1`. -/
@[simp]
theorem subRiemannianEDist_ne_top {n : ℕ} [NeZero n] (p q : QuaternionicHeisenberg n) :
    subRiemannianEDist p q ≠ ⊤ :=
  (subRiemannianEDist_lt_top p q).ne

private theorem coord_bounds_of_isHorizontalCurve {n : ℕ}
    {η : ℝ → QuaternionicHeisenberg n} {u : QuaternionicHeisenberg n} {L : ℝ}
    (h0 : η 0 = 1) (h1 : η 1 = u)
    (hη : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelSpace n) 1 η)
    (hhor : Manifold.IsHorizontalCurve 𝓘(ℝ, ModelSpace n) horizontalDistribution η)
    (hlen : Manifold.pathELength 𝓘(ℝ, ModelSpace n) η 0 1 ≤ ENNReal.ofReal L) (hL : 0 ≤ L) :
    ‖u.horiz‖ ≤ L ∧ ‖u.vert‖ ≤ 2 * L ^ 2 := by
  let g : ℝ → ModelSpace n := toModel ∘ η
  have hηd : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelSpace n) η := hη.mdifferentiable one_ne_zero
  have hg_c1 : ContDiff ℝ 1 g := by
    rw [show g = (toModelDiffeo (n := n)) ∘ η by
      funext t; exact (toModelDiffeo_apply (η t)).symm]
    exact (((toModelDiffeo (n := n)).contMDiff.of_le le_top).comp hη).contDiff
  let gq : ℝ → PiLp 2 (fun _ : Fin n ↦ ℍ) := fun t ↦ (g t).fst
  let gt : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (g t).snd
  have hgq_c1 : ContDiff ℝ 1 gq := (modelFstL n).contDiff.comp hg_c1
  have hgt_c1 : ContDiff ℝ 1 gt := (modelSndL n).contDiff.comp hg_c1
  let vq : ℝ → PiLp 2 (fun _ : Fin n ↦ ℍ) := deriv gq
  let vt : ℝ → EuclideanSpace ℝ (Fin 3) := deriv gt
  let spd : ℝ → ℝ := fun t ↦ ‖vq t‖
  have hvq_cont : Continuous vq := hgq_c1.continuous_deriv le_rfl
  have hvt_cont : Continuous vt := hgt_c1.continuous_deriv le_rfl
  have hspd_cont : Continuous spd := hvq_cont.norm
  have hderiv_g (t : ℝ) : deriv g t = WithLp.toLp 2 (vq t, vt t) := by
    have hq_at : HasDerivAt gq (vq t) t := (hgq_c1.differentiable one_ne_zero t).hasDerivAt
    have ht_at : HasDerivAt gt (vt t) t := (hgt_c1.differentiable one_ne_zero t).hasDerivAt
    have hprod_at : HasDerivAt (fun s ↦ (gq s, gt s)) (vq t, vt t) t := hq_at.prodMk ht_at
    let invCLM :
        (PiLp 2 (fun _ : Fin n ↦ ℍ) × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ModelSpace n :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (PiLp 2 (fun _ : Fin n ↦ ℍ)) (EuclideanSpace ℝ (Fin 3))).symm.toContinuousLinearMap
    have htot := invCLM.hasFDerivAt.comp_hasDerivAt t hprod_at
    have hfun : (invCLM ∘ fun s ↦ (gq s, gt s)) = g := by
      funext s
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
      ext <;> rfl
    rw [hfun] at htot
    exact htot.deriv
  have hhor_eq (t : ℝ) : vt t = (2 : ℝ) • quatIm (quatDot (vq t) (gq t)) := by
    have hm := mem_horizontalDistribution_iff.mp
      (Manifold.isHorizontalCurve_iff_curveVelocity.mp hhor t)
    rw [← deriv_toModel_comp (hηd t), hderiv_g t] at hm
    change vt t = (2 : ℝ) • quatIm (quatDot (vq t) (η t).horiz) at hm
    simpa [gq, g] using hm
  have hspd_eq (t : ℝ) : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelSpace n) η t 1‖ = spd t := by
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ModelSpace n) η t (1 : ℝ)‖ = spd t
    rw [← TauCeti.Manifold.curveVelocity_apply,
      norm_of_mem_horizontalDistribution
        (Manifold.isHorizontalCurve_iff_curveVelocity.mp hhor t),
      ← deriv_toModel_comp (hηd t), hderiv_g t]
    rfl
  have hint_spd : ∫ t in (0 : ℝ)..1, spd t ≤ L := by
    have h_ofReal : ENNReal.ofReal (∫ t in (0 : ℝ)..1, spd t) =
        Manifold.pathELength 𝓘(ℝ, ModelSpace n) η 0 1 := by
      rw [intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_restrict_Icc,
        ofReal_integral_eq_lintegral_ofReal hspd_cont.integrableOn_Icc
          (Eventually.of_forall fun _ ↦ norm_nonneg _),
        Manifold.pathELength_eq_lintegral_mfderiv_Icc]
      exact lintegral_congr fun t ↦ by rw [← hspd_eq t, ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal_iff hL).mp (h_ofReal.trans_le hlen)
  have hgq0 : gq 0 = 0 := by simp [gq, g, h0]
  have hgt0 : gt 0 = 0 := by simp [gt, g, h0]
  have hgq_bound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖gq s‖ ≤ L := by
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun t _ ↦ hgq_c1.differentiable one_ne_zero t) (hvq_cont.intervalIntegrable 0 s)
    rw [hgq0, sub_zero] at hftc
    rw [← hftc]
    calc ‖∫ t in (0 : ℝ)..s, vq t‖
        ≤ ∫ t in (0 : ℝ)..s, ‖vq t‖ := intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ ∫ t in (0 : ℝ)..1, spd t := by
          rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le zero_le_one]
          exact setIntegral_mono_set hspd_cont.integrableOn_Ioc
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))
      _ ≤ L := hint_spd
  have huq : ‖u.horiz‖ ≤ L := by
    have h1q : gq 1 = u.horiz := by simp [gq, g, h1]
    simpa [h1q] using hgq_bound 1 ⟨zero_le_one, le_rfl⟩
  have hut : ‖u.vert‖ ≤ 2 * L ^ 2 := by
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (fun t _ ↦ hgt_c1.differentiable one_ne_zero t) (hvt_cont.intervalIntegrable 0 1)
    have h1t : gt 1 = u.vert := by simp [gt, g, h1]
    rw [hgt0, h1t, sub_zero] at hftc
    rw [← hftc]
    have hdom_cont : Continuous (fun t ↦ 2 * L * spd t) := continuous_const.mul hspd_cont
    calc ‖∫ t in (0 : ℝ)..1, vt t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖vt t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, 2 * L * spd t := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hvt_cont.norm.intervalIntegrable 0 1)
            (hdom_cont.intervalIntegrable 0 1) fun t ht ↦ ?_
          rw [hhor_eq t, norm_smul, Real.norm_of_nonneg zero_le_two]
          calc 2 * ‖quatIm (quatDot (vq t) (gq t))‖
              ≤ 2 * ‖quatDot (vq t) (gq t)‖ :=
                mul_le_mul_of_nonneg_left (norm_quatIm_le _) zero_le_two
            _ ≤ 2 * (‖vq t‖ * ‖gq t‖) :=
                mul_le_mul_of_nonneg_left (norm_quatDot_le _ _) zero_le_two
            _ ≤ 2 * (spd t * L) := by
                gcongr
                exact hgq_bound t ht
            _ = 2 * L * spd t := by ring
      _ = 2 * L * ∫ t in (0 : ℝ)..1, spd t := intervalIntegral.integral_const_mul (2 * L) _
      _ ≤ 2 * L * L := mul_le_mul_of_nonneg_left hint_spd (by positivity)
      _ = 2 * L ^ 2 := by ring
  exact ⟨huq, hut⟩

/-- Global Korányi lower bound `‖p⁻¹ * q‖_K / 2 ≤ d_CC(p, q)` on `QuaternionicHeisenberg n`. -/
theorem koranyiNorm_div_two_le_subRiemannianEDist {n : ℕ} (p q : QuaternionicHeisenberg n) :
    ENNReal.ofReal (koranyiNorm (p⁻¹ * q) / 2) ≤ subRiemannianEDist p q := by
  rw [subRiemannianEDist_eq_one_inv_mul p q]
  set u : QuaternionicHeisenberg n := p⁻¹ * q
  refine le_of_forall_gt fun b hb ↦ ?_
  obtain ⟨r, hr_lt, hr_b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  obtain ⟨η, h0, h1, hη, hhor, hlen, -⟩ :=
    Manifold.exists_isHorizontalCurve_lt_of_carnotCaratheodoryEDist_lt hr_lt
  obtain ⟨huq, hut⟩ := coord_bounds_of_isHorizontalCurve h0 h1 hη hhor
    (hlen.le.trans_eq ENNReal.ofReal_coe_nnreal.symm) r.coe_nonneg
  have hL : 0 ≤ (r : ℝ) := r.coe_nonneg
  have hq4 : ‖u.horiz‖ ^ 4 ≤ (r : ℝ) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) huq 4
  have ht2 : ‖u.vert‖ ^ 2 ≤ 4 * (r : ℝ) ^ 4 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hut 2
    linarith
  have hkor4 : koranyiNorm u ^ 4 ≤ (2 * (r : ℝ)) ^ 4 := by
    rw [koranyiNorm_pow_four]
    linarith [pow_nonneg hL 4, show (2 * (r : ℝ)) ^ 4 = 16 * (r : ℝ) ^ 4 by ring]
  have hkor : koranyiNorm u ≤ 2 * (r : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hkor4
  have hdiv : koranyiNorm u / 2 ≤ (r : ℝ) := by linarith
  exact ((ENNReal.ofReal_le_ofReal hdiv).trans_eq ENNReal.ofReal_coe_nnreal).trans_lt hr_b

/-- Definiteness of `subRiemannianEDist`: `subRiemannianEDist p q = 0 ↔ p = q`. -/
@[simp]
theorem subRiemannianEDist_eq_zero_iff {n : ℕ} {p q : QuaternionicHeisenberg n} :
    subRiemannianEDist p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ subRiemannianEDist_self p⟩
  have h0 : koranyiNorm (p⁻¹ * q) / 2 ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp
      ((koranyiNorm_div_two_le_subRiemannianEDist p q).trans_eq h))
  have hk0 : koranyiNorm (p⁻¹ * q) = 0 :=
    le_antisymm (by linarith) (koranyiNorm_nonneg _)
  exact inv_mul_eq_one.mp (koranyiNorm_eq_zero_iff.mp hk0)

/-- Real-valued **Carnot–Carathéodory sub-Riemannian distance** on `QuaternionicHeisenberg n`. -/
noncomputable def subRiemannianDist {n : ℕ} (p q : QuaternionicHeisenberg n) : ℝ :=
  (subRiemannianEDist p q).toReal

/-- Definitional unfolding of `QuaternionicHeisenberg.subRiemannianDist`. -/
theorem subRiemannianDist_def {n : ℕ} (p q : QuaternionicHeisenberg n) :
    subRiemannianDist p q = (subRiemannianEDist p q).toReal := by
  rfl

theorem subRiemannianDist_nonneg {n : ℕ} (p q : QuaternionicHeisenberg n) :
    0 ≤ subRiemannianDist p q :=
  ENNReal.toReal_nonneg

@[simp]
theorem subRiemannianDist_self {n : ℕ} (p : QuaternionicHeisenberg n) :
    subRiemannianDist p p = 0 := by
  simp [subRiemannianDist_def]

theorem subRiemannianDist_comm {n : ℕ} (p q : QuaternionicHeisenberg n) :
    subRiemannianDist p q = subRiemannianDist q p := by
  rw [subRiemannianDist_def, subRiemannianDist_def, subRiemannianEDist_comm]

@[simp]
theorem subRiemannianDist_mul_left {n : ℕ} (g p q : QuaternionicHeisenberg n) :
    subRiemannianDist (g * p) (g * q) = subRiemannianDist p q := by
  rw [subRiemannianDist_def, subRiemannianDist_def, subRiemannianEDist_mul_left]

theorem subRiemannianDist_dilation {n : ℕ} (r : ℝ) (p q : QuaternionicHeisenberg n) :
    subRiemannianDist (dilation r p) (dilation r q) = |r| * subRiemannianDist p q := by
  rw [subRiemannianDist_def, subRiemannianDist_def, subRiemannianEDist_dilation,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg r)]

theorem subRiemannianDist_triangle {n : ℕ} [NeZero n] (p q r : QuaternionicHeisenberg n) :
    subRiemannianDist p r ≤ subRiemannianDist p q + subRiemannianDist q r := by
  rw [subRiemannianDist_def, subRiemannianDist_def, subRiemannianDist_def]
  exact (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨subRiemannianEDist_ne_top p q, subRiemannianEDist_ne_top q r⟩)
    (subRiemannianEDist_triangle p q r)).trans_eq
    (ENNReal.toReal_add (subRiemannianEDist_ne_top p q) (subRiemannianEDist_ne_top q r))

@[simp]
theorem subRiemannianDist_eq_zero_iff {n : ℕ} [NeZero n] {p q : QuaternionicHeisenberg n} :
    subRiemannianDist p q = 0 ↔ p = q := by
  rw [subRiemannianDist_def, ENNReal.toReal_eq_zero_iff]
  exact
    ⟨fun h ↦ subRiemannianEDist_eq_zero_iff.mp (h.resolve_right (subRiemannianEDist_ne_top p q)),
     fun h ↦ Or.inl (subRiemannianEDist_eq_zero_iff.mpr h)⟩

/-- Lower Ball–Box comparison `koranyiNorm (p⁻¹ * q) / 2 ≤ subRiemannianDist p q` (`n ≥ 1`). -/
theorem koranyiNorm_div_two_le_subRiemannianDist {n : ℕ} [NeZero n]
    (p q : QuaternionicHeisenberg n) :
    koranyiNorm (p⁻¹ * q) / 2 ≤ subRiemannianDist p q := by
  have htr := ENNReal.toReal_mono (subRiemannianEDist_ne_top p q)
    (koranyiNorm_div_two_le_subRiemannianEDist p q)
  rwa [ENNReal.toReal_ofReal (div_nonneg (koranyiNorm_nonneg _) zero_le_two)] at htr

/-- Upper Ball–Box comparison `subRiemannianDist p q ≤ 7 * koranyiNorm (p⁻¹ * q)` (`n ≥ 1`). -/
theorem subRiemannianDist_le_seven_mul_koranyiNorm {n : ℕ} [NeZero n]
    (p q : QuaternionicHeisenberg n) :
    subRiemannianDist p q ≤ 7 * koranyiNorm (p⁻¹ * q) := by
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (subRiemannianEDist_le_seven_mul_koranyiNorm p q)
  rwa [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (koranyiNorm_nonneg _))] at htr

/-- For `n ≥ 1`, `p ↦ subRiemannianDist 1 p` is `7`-Lipschitz with respect to the Korányi metric. -/
theorem lipschitzWith_subRiemannianDist_one {n : ℕ} [NeZero n] :
    LipschitzWith 7 (fun p : QuaternionicHeisenberg n ↦ subRiemannianDist 1 p) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_ofNat, Real.dist_eq, abs_sub_le_iff]
    have htri1 : subRiemannianDist 1 p ≤ subRiemannianDist 1 q + subRiemannianDist q p :=
      subRiemannianDist_triangle 1 q p
    have htri2 : subRiemannianDist 1 q ≤ subRiemannianDist 1 p + subRiemannianDist p q :=
      subRiemannianDist_triangle 1 p q
    rw [subRiemannianDist_comm q p] at htri1
    have hcc : subRiemannianDist p q ≤ 7 * dist p q := by
      have hle := subRiemannianDist_le_seven_mul_koranyiNorm p q
      rwa [← dist_eq, dist_comm] at hle
    exact ⟨by linarith, by linarith⟩

/-- For every `n ≥ 1`, the Carnot–Carathéodory norm `p ↦ subRiemannianDist 1 p` is a continuous
homogeneous quasi-norm (`HomogeneousGroup.IsQuasiNorm`) on `QuaternionicHeisenberg n`. -/
instance instIsQuasiNormSubRiemannianDist {n : ℕ} [NeZero n] :
    HomogeneousGroup.IsQuasiNorm
      (fun p : QuaternionicHeisenberg n ↦ subRiemannianDist 1 p) where
  continuous_norm := lipschitzWith_subRiemannianDist_one.continuous
  nonneg p := subRiemannianDist_nonneg 1 p
  norm_inv p := by
    rw [subRiemannianDist_comm 1 p⁻¹, ← subRiemannianDist_mul_left p p⁻¹ 1, mul_inv_cancel,
      mul_one]
  norm_dilation {r} hr p := by
    rw [homogeneousGroup_dilation_eq]
    simpa [abs_of_pos hr] using subRiemannianDist_dilation r 1 p
  eq_zero_iff {p} := by
    rw [subRiemannianDist_eq_zero_iff, eq_comm]

end ChowRashevskii

/-! ### 5. Sub-Riemannian Metric Carrier and Geodesicity (`n ≥ 1`) -/

section WithSubRiemannianMetricSection

/-- Type tag equipping `QuaternionicHeisenberg n` with the Carnot–Carathéodory metric
`subRiemannianDist`. -/
@[expose] def WithSubRiemannianMetric (n : ℕ) : Type :=
  Manifold.WithCarnotCaratheodory 𝓘(ℝ, ModelSpace n) (QuaternionicHeisenberg n)
    horizontalDistribution

namespace WithSubRiemannianMetric

/-- Wraps a point of `QuaternionicHeisenberg n` into `WithSubRiemannianMetric n`. -/
@[expose] def toSubRiemannian {n : ℕ} (p : QuaternionicHeisenberg n) :
    WithSubRiemannianMetric n :=
  Manifold.WithCarnotCaratheodory.toCC p

/-- Extracts the underlying point of `QuaternionicHeisenberg n`. -/
@[expose] def ofSubRiemannian {n : ℕ} (x : WithSubRiemannianMetric n) :
    QuaternionicHeisenberg n :=
  Manifold.WithCarnotCaratheodory.ofCC x

/-- Extensionality for `WithSubRiemannianMetric n`. -/
@[ext]
theorem ext {n : ℕ} {x y : WithSubRiemannianMetric n}
    (h : x.ofSubRiemannian = y.ofSubRiemannian) : x = y :=
  Manifold.WithCarnotCaratheodory.ext h

/-- Canonical equivalence between `WithSubRiemannianMetric n` and `QuaternionicHeisenberg n`. -/
@[expose] def equiv (n : ℕ) : WithSubRiemannianMetric n ≃ QuaternionicHeisenberg n where
  toFun := ofSubRiemannian
  invFun := toSubRiemannian
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply {n : ℕ} (x : WithSubRiemannianMetric n) : equiv n x = x.ofSubRiemannian := by
  rfl

@[simp, grind =]
theorem equiv_symm_apply {n : ℕ} (p : QuaternionicHeisenberg n) :
    (equiv n).symm p = toSubRiemannian p := by
  rfl

instance instInhabited {n : ℕ} : Inhabited (WithSubRiemannianMetric n) := ⟨toSubRiemannian 1⟩

instance instNontrivial {n : ℕ} : Nontrivial (WithSubRiemannianMetric n) :=
  (equiv n).nontrivial

end WithSubRiemannianMetric

/-- Left-invariant Carnot–Carathéodory `MetricSpace` on `WithSubRiemannianMetric n` (`n ≥ 1`). -/
noncomputable instance instMetricSpaceWithSubRiemannianMetric {n : ℕ} [NeZero n] :
    MetricSpace (WithSubRiemannianMetric n) :=
  @EMetricSpace.toMetricSpace _
    { Manifold.WithCarnotCaratheodory.instPseudoEMetricSpace (I := 𝓘(ℝ, ModelSpace n))
        (M := QuaternionicHeisenberg n) (D := horizontalDistribution) with
      eq_of_edist_eq_zero := fun h ↦
        WithSubRiemannianMetric.ext
          (subRiemannianEDist_eq_zero_iff.mp (by rw [subRiemannianEDist_def]; exact h)) }
    (fun x y ↦ by
      have hne := subRiemannianEDist_ne_top x.ofSubRiemannian y.ofSubRiemannian
      rwa [subRiemannianEDist_def] at hne)

theorem dist_withSubRiemannianMetric_def {n : ℕ} [NeZero n]
    (x y : WithSubRiemannianMetric n) :
    dist x y = subRiemannianDist x.ofSubRiemannian y.ofSubRiemannian := by
  rw [dist_edist, subRiemannianDist_def]
  exact congrArg ENNReal.toReal (subRiemannianEDist_def _ _).symm

@[simp, grind =]
theorem edist_withSubRiemannianMetric_eq {n : ℕ} [NeZero n]
    (x y : WithSubRiemannianMetric n) :
    edist x y = subRiemannianEDist x.ofSubRiemannian y.ofSubRiemannian := by
  rw [edist_dist, dist_withSubRiemannianMetric_def, subRiemannianDist_def,
    ENNReal.ofReal_toReal (subRiemannianEDist_ne_top _ _)]

/-- Global `(7, 2)`-bi-Lipschitz equivalence between `WithSubRiemannianMetric n` and
`QuaternionicHeisenberg n` (Korányi metric) for `n ≥ 1`. -/
theorem biLipschitzWith_withSubRiemannianMetric {n : ℕ} [NeZero n] :
    BiLipschitzWith 7 2
      (WithSubRiemannianMetric.ofSubRiemannian :
        WithSubRiemannianMetric n → QuaternionicHeisenberg n) := by
  refine biLipschitzWith_iff_dist.mpr fun x y ↦ ?_
  have hlo := koranyiNorm_div_two_le_subRiemannianDist x.ofSubRiemannian y.ofSubRiemannian
  have hhi := subRiemannianDist_le_seven_mul_koranyiNorm x.ofSubRiemannian y.ofSubRiemannian
  rw [← dist_eq, dist_comm] at hlo hhi
  rw [dist_withSubRiemannianMetric_def]
  exact ⟨by push_cast; exact hhi, by push_cast; linarith⟩

/-- Coordinate homeomorphism identifying `WithSubRiemannianMetric n` with `QuaternionicHeisenberg n`
(`n ≥ 1`). -/
@[expose] noncomputable def withSubRiemannianMetricHomeomorph {n : ℕ} [NeZero n] :
    WithSubRiemannianMetric n ≃ₜ QuaternionicHeisenberg n where
  toEquiv := WithSubRiemannianMetric.equiv n
  continuous_toFun := biLipschitzWith_withSubRiemannianMetric.continuous
  continuous_invFun :=
    (WithSubRiemannianMetric.equiv n).biLipschitzWith_symm
      biLipschitzWith_withSubRiemannianMetric |>.continuous

/-- `WithSubRiemannianMetric n` is a complete metric space (`n ≥ 1`). -/
instance instCompleteSpaceWithSubRiemannianMetric {n : ℕ} [NeZero n] :
    CompleteSpace (WithSubRiemannianMetric n) :=
  (biLipschitzWith_withSubRiemannianMetric.isUniformInducing.completeSpace_congr
    (WithSubRiemannianMetric.equiv n).surjective).mpr inferInstance

/-- `WithSubRiemannianMetric n` is a proper metric space (`n ≥ 1`). -/
instance instProperSpaceWithSubRiemannianMetric {n : ℕ} [NeZero n] :
    ProperSpace (WithSubRiemannianMetric n) where
  isCompact_closedBall x r := by
    let K : Set (WithSubRiemannianMetric n) :=
      withSubRiemannianMetricHomeomorph.symm ''
        Metric.closedBall x.ofSubRiemannian (2 * r)
    have hK : IsCompact K :=
      (isCompact_closedBall x.ofSubRiemannian (2 * r)).image
        withSubRiemannianMetricHomeomorph.symm.continuous
    refine hK.of_isClosed_subset isClosed_closedBall fun y hy ↦ ?_
    refine ⟨y.ofSubRiemannian, Metric.mem_closedBall.mpr ?_, rfl⟩
    have hlo := (biLipschitzWith_iff_dist.mp biLipschitzWith_withSubRiemannianMetric y x).2
    have hy' : dist y x ≤ r := Metric.mem_closedBall.mp hy
    push_cast at hlo
    linarith

/-- `WithSubRiemannianMetric n` is a `TauCeti.IsLengthSpace` (`n ≥ 1`). -/
instance instIsLengthSpaceWithSubRiemannianMetric {n : ℕ} [NeZero n] :
    TauCeti.IsLengthSpace (WithSubRiemannianMetric n) :=
  ⟨fun x y ↦ Manifold.WithCarnotCaratheodory.instIsLengthSpace.edist_eq_iInf x y⟩

/-- **Sub-Riemannian Hopf–Rinow geodesicity** of `WithSubRiemannianMetric n` (`n ≥ 1`): every
pair of points is joined by a shortest horizontal-length geodesic segment. -/
instance instIsGeodesicSpaceWithSubRiemannianMetric {n : ℕ} [NeZero n] :
    TauCeti.IsGeodesicSpace (WithSubRiemannianMetric n) :=
  TauCeti.IsLengthSpace.isGeodesicSpace_of_properSpace

end WithSubRiemannianMetricSection

end QuaternionicHeisenberg
