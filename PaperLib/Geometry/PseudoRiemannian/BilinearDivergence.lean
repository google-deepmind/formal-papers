/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.ContractedBianchi
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Metric-Trace Smoothness and Bilinear Divergence Calculus for Nondegenerate Metrics

This module develops basis-free smoothness and covariant-differentiation calculus for the metric
trace `tr_g(B)` and scalar curvature on arbitrary smooth nondegenerate pseudo-Riemannian metrics
`TauCeti.Manifold.ContMDiffNondegenerateMetric`, together with algebraic and Leibniz rules for
the metric divergence `divBilin` and divergence-freeness of the Einstein tensor.

## Main declarations

- `PseudoRiemannian.contMDiffAt_metricTrace`, `PseudoRiemannian.contMDiff_metricTrace`,
  `PseudoRiemannian.mdifferentiableAt_metricTrace`,
  `PseudoRiemannian.mvfderiv_metricTrace_eq_metricTrace_derivBilinearTensor`
- `PseudoRiemannian.contMDiff_scalarCurvature`, `PseudoRiemannian.mdifferentiableAt_scalarCurvature`
- `PseudoRiemannian.divBilin_add`, `PseudoRiemannian.divBilin_sub`,
  `PseudoRiemannian.divBilin_smul_fun`, `PseudoRiemannian.divBilin_smul_metric`,
  `PseudoRiemannian.divBilin_rankOne`, `PseudoRiemannian.divBilin_einstein_eq_zero`

## Source correspondence

Standard references: B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*,
Academic Press, 1983, Ch. 3; J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed.,
Springer GTM 176 (2018), Ch. 4 and Ch. 7.

## References

* Soumendu Roy, Santu Dey, Arindam Bhattacharyya, *Geometrical structure in a perfect fluid
  spacetime with conformal Ricci-Yamabe soliton*, arXiv:2105.11142 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Riemannian.Tensor TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### 1. Smooth Local Metric-Dual Frame and Metric-Trace Calculus -/

section DualFrame

private def chartCoframe (a : M) (i : Fin (Module.finrank ℝ E)) (y : M) :
    TangentSpace I y →L[ℝ] ℝ :=
  ((trivializationAt E (TangentSpace I : M → Type _) a).localFrameCoeff I
    (Module.finBasis ℝ E) i y).toContinuousLinearMap

private theorem contMDiffOn_chartCoframe (a : M) (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y
        (chartCoframe (I := I) a i y))
      (trivializationAt E (TangentSpace I : M → Type _) a).baseSet := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let e := trivializationAt E (TangentSpace I : M → Type _) a
  let e' := trivializationAt ℝ (Bundle.Trivial M ℝ) a
  have hmaps : Set.MapsTo id e.baseSet (e.baseSet ∩ e'.baseSet) := fun y hy ↦ ⟨hy, by simp [e']⟩
  refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (Module.finBasis ℝ E) (e := e) (e' := e')
    contMDiffOn_id hmaps fun j ↦ ?_
  have hconst : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y : M ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (if i = j then (1 : ℝ) else 0))
      e.baseSet :=
    (e'.contMDiffOn_iff fun y _ ↦ by simp [e']).2 ⟨contMDiffOn_id, by
      simpa [e'] using (contMDiffOn_const :
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun _ : M ↦ if i = j then (1 : ℝ) else 0) e.baseSet)⟩
  refine hconst.congr fun y hy ↦ ?_
  congr 1; dsimp only [id]
  rw [show chartCoframe (I := I) a i y (e.localFrame (Module.finBasis ℝ E) j y) =
      e.localFrameCoeff I (Module.finBasis ℝ E) i y (e.localFrame (Module.finBasis ℝ E) j y) from
    congrFun (LinearMap.coe_toContinuousLinearMap' _) _]
  exact TauCeti.Manifold.localFrameCoeff_localFrame (Module.finBasis ℝ E) hy i j

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private def chartMetricDualFrame (a : M) (i : Fin (Module.finrank ℝ E)) (y : M) :
    TangentSpace I y :=
  g.sharp y (chartCoframe (I := I) a i y)

private theorem contMDiffOn_chartMetricDualFrame (a : M) (i : Fin (Module.finrank ℝ E)) :
    CMDiff[(trivializationAt E (TangentSpace I : M → Type _) a).baseSet] ∞
      (T% (chartMetricDualFrame g a i)) :=
  g.contMDiffOn_sharp le_rfl (contMDiffOn_chartCoframe a i)

private theorem apply_chartMetricDualFrame_chartLocalFrame (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I : M → Type _) a).baseSet)
    (i j : Fin (Module.finrank ℝ E)) :
    g y (chartMetricDualFrame g a i y) (chartLocalFrame (I := I) a j y) =
      if i = j then 1 else 0 := by
  rw [chartMetricDualFrame, g.apply_sharp_apply]
  change chartCoframe (I := I) a i y (chartLocalFrame (I := I) a j y) = _
  rw [show chartCoframe (I := I) a i y (chartLocalFrame (I := I) a j y) = _ from
    congrFun (LinearMap.coe_toContinuousLinearMap' _) _, chartLocalFrame_def]
  exact TauCeti.Manifold.localFrameCoeff_localFrame (Module.finBasis ℝ E) hy i j

private theorem metricTrace_eq_sum_chartMetricDualFrame (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I : M → Type _) a).baseSet)
    (β : LinearMap.BilinForm ℝ (TangentSpace I y)) :
    (g y).toBilinForm.metricTrace (g.nondegenerate y) β =
      ∑ i, β (chartLocalFrame (I := I) a i y) (chartMetricDualFrame g a i y) := by
  have hyc : y ∈ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  let b := (trivializationAt E (TangentSpace I : M → Type _) a).basisAt (Module.finBasis ℝ E) hy
  rw [LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm y) (g.nondegenerate y) β b
    (fun i ↦ chartMetricDualFrame g a i y) fun i j ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply,
        ← chartLocalFrame_apply_of_mem_chart_source (I := I) a hyc i, g.apply_comm,
        apply_chartMetricDualFrame_chartLocalFrame g a hy j i]; simp only [eq_comm]]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [chartLocalFrame_apply_of_mem_chart_source (I := I) a hyc i]

private theorem eq_sum_apply_chartMetricDualFrame_smul (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I : M → Type _) a).baseSet)
    (w : TangentSpace I y) :
    w = ∑ i, g y (chartMetricDualFrame g a i y) w • chartLocalFrame (I := I) a i y := by
  let e := trivializationAt E (TangentSpace I : M → Type _) a
  have hrep := e.eq_sum_localFrameCoeff_smul (I := I) (b := Module.finBasis ℝ E)
    (s := FiberBundle.extend E w) hy
  rw [FiberBundle.extend_apply_self] at hrep
  conv_lhs => rw [hrep]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [chartMetricDualFrame, g.apply_sharp_apply]
  change e.localFrameCoeff I (Module.finBasis ℝ E) i y w • e.localFrame (Module.finBasis ℝ E) i y =
    chartCoframe (I := I) a i y w • chartLocalFrame (I := I) a i y
  rw [show chartCoframe (I := I) a i y w = _ from
    congrFun (LinearMap.coe_toContinuousLinearMap' _) _, chartLocalFrame_def]

private theorem eq_sum_apply_chartLocalFrame_smul (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I : M → Type _) a).baseSet)
    (w : TangentSpace I y) :
    w = ∑ i, g y (chartLocalFrame (I := I) a i y) w • chartMetricDualFrame g a i y := by
  have hyc : y ∈ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  let b := (trivializationAt E (TangentSpace I : M → Type _) a).basisAt (Module.finBasis ℝ E) hy
  let d := (g y).toBilinForm.dualBasis (g.nondegenerate y) b
  have hd : (d : Fin (Module.finrank ℝ E) → TangentSpace I y) =
      fun i ↦ chartMetricDualFrame g a i y :=
    (LinearMap.BilinForm.dualBasis_eq_iff (g.nondegenerate y) b _).2 fun i j ↦ by
      rw [ContinuousLinearMap.toBilinForm_apply,
        ← chartLocalFrame_apply_of_mem_chart_source (I := I) a hyc j,
        apply_chartMetricDualFrame_chartLocalFrame g a hy i j]; simp only [eq_comm]
  conv_lhs => rw [← d.sum_repr w]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [LinearMap.BilinForm.dualBasis_repr_apply, ContinuousLinearMap.toBilinForm_apply,
      g.apply_comm, ← chartLocalFrame_apply_of_mem_chart_source (I := I) a hyc i, congrFun hd i]

/-- The metric trace of a field of continuous bilinear forms that pairs smooth vector fields at `x`
to smooth functions at `x` is smooth at `x`. -/
theorem contMDiffAt_metricTrace
    {B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, CMDiffAt ∞ (T% σ) x → CMDiffAt ∞ (T% τ) x →
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ B y (σ y) (τ y)) x) :
    ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (B y).toBilinForm) x := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hU := (trivializationAt E (TangentSpace I : M → Type _) x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt' x)
  exact (contMDiffAt_finsetSum fun i _ ↦ hB
      ((contMDiffOn_chartLocalFrame (n := ∞) x i).contMDiffAt hU)
      ((contMDiffOn_chartMetricDualFrame g x i).contMDiffAt hU)).congr_of_eventuallyEq <|
    Filter.eventually_of_mem hU fun y hy ↦
      metricTrace_eq_sum_chartMetricDualFrame g x hy (B y).toBilinForm

/-- The metric trace of a field of continuous bilinear forms pairing smooth vector fields to smooth
functions at every point is smooth on `M`. -/
theorem contMDiff_metricTrace
    {B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB : ∀ x ⦃σ τ : Π y : M, TangentSpace I y⦄, CMDiffAt ∞ (T% σ) x → CMDiffAt ∞ (T% τ) x →
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ B y (σ y) (τ y)) x) :
    ContMDiff I 𝓘(ℝ) ∞
      (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (B y).toBilinForm) :=
  fun x ↦ contMDiffAt_metricTrace g (hB x)

/-- The metric trace of a field of continuous bilinear forms that pairs vector fields differentiable
at `x` to functions differentiable at `x` is differentiable at `x`. -/
theorem mdifferentiableAt_metricTrace
    {B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x) :
    MDiffAt (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (B y).toBilinForm) x := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hU := (trivializationAt E (TangentSpace I : M → Type _) x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt' x)
  exact (MDifferentiableAt.sum (t := Finset.univ) fun i _ ↦ hB
      (((contMDiffOn_chartLocalFrame (n := ∞) x i).contMDiffAt hU).mdifferentiableAt (by simp))
      (((contMDiffOn_chartMetricDualFrame g x i).contMDiffAt hU).mdifferentiableAt
        (by simp))).congr_of_eventuallyEq <|
    Filter.eventually_of_mem hU fun y hy ↦ by
      simpa only [Finset.sum_apply, ContinuousLinearMap.toBilinForm_apply] using
        metricTrace_eq_sum_chartMetricDualFrame g x hy (B y).toBilinForm

variable {g}

private theorem sum_apply_chartMetricDualFrame_cancel
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov)
    (x : M) (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (v : TangentSpace I x)
    (hx : x ∈ (trivializationAt E (TangentSpace I : M → Type _) x).baseSet)
    (hU : (trivializationAt E (TangentSpace I : M → Type _) x).baseSet ∈ 𝓝 x)
    (hF : ∀ i, MDiffAt (T% (chartLocalFrame (I := I) x i)) x)
    (hD : ∀ i, MDiffAt (T% (chartMetricDualFrame g x i)) x) :
    ∑ i, b (chartLocalFrame (I := I) x i x) (cov (chartMetricDualFrame g x i) x v) =
      -∑ i, b (cov (chartLocalFrame (I := I) x i) x v) (chartMetricDualFrame g x i x) := by
  set F := chartLocalFrame (I := I) x with hFdef
  set D := chartMetricDualFrame g x with hDdef
  have hdual (i j : Fin (Module.finrank ℝ E)) :
      g x (F j x) (cov (D i) x v) = -g x (D i x) (cov (F j) x v) := by
    have hconst : (fun y ↦ g y (D i y) (F j y)) =ᶠ[𝓝 x]
        fun _ ↦ if i = j then (1 : ℝ) else 0 :=
      Filter.eventually_of_mem hU fun y hy ↦ apply_chartMetricDualFrame_chartLocalFrame g x hy i j
    have h := hcov.mvfderiv_eq (hD i) (hF j) v
    rw [hconst.mvfderiv_eq, mvfderiv_const, zero_apply, g.apply_comm] at h
    linarith
  have hexp (i : Fin (Module.finrank ℝ E)) : b (F i x) (cov (D i) x v) =
      -∑ j, g x (D i x) (cov (F j) x v) * b (F i x) (D j x) := by
    conv_lhs => rw [eq_sum_apply_chartLocalFrame_smul g x hx (cov (D i) x v)]
    simp only [← hFdef, ← hDdef, map_sum, map_smul, smul_eq_mul, hdual, neg_mul,
      Finset.sum_neg_distrib]
  simp only [hexp, Finset.sum_neg_distrib, neg_inj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [eq_sum_apply_chartMetricDualFrame_smul g x hx (cov (F j) x v)]
  simp only [← hFdef, ← hDdef, map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **Metric trace commutes with covariant differentiation** for any smooth nondegenerate metric
`g`, any `g`-compatible connection `cov`, and any differentiable field of continuous bilinear forms
`B` (without requiring symmetry of `B`). -/
theorem mvfderiv_metricTrace_eq_metricTrace_derivBilinearTensor
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov)
    {B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (B y).toBilinForm) x v =
      (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (LinearMap.mk₂ ℝ (fun u w ↦ cov.derivBilinearTensor B x u w v)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set F := chartLocalFrame (I := I) x with hFdef
  set D := chartMetricDualFrame g x with hDdef
  have hx : x ∈ (trivializationAt E (TangentSpace I : M → Type _) x).baseSet :=
    mem_baseSet_trivializationAt' x
  have hU := (trivializationAt E (TangentSpace I : M → Type _) x).open_baseSet.mem_nhds hx
  have hF (i : Fin (Module.finrank ℝ E)) : MDiffAt (T% (F i)) x :=
    ((contMDiffOn_chartLocalFrame (n := ∞) x i).contMDiffAt hU).mdifferentiableAt (by simp)
  have hD (i : Fin (Module.finrank ℝ E)) : MDiffAt (T% (D i)) x :=
    ((contMDiffOn_chartMetricDualFrame g x i).contMDiffAt hU).mdifferentiableAt (by simp)
  have htr : (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (B y).toBilinForm) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, B y (F i y) (D i y) :=
    Filter.eventually_of_mem hU fun y hy ↦
      metricTrace_eq_sum_chartMetricDualFrame g x hy (B y).toBilinForm
  have hsum : mvfderiv I (fun y ↦ ∑ i, B y (F i y) (D i y)) x v =
      ∑ i, mvfderiv I (fun y ↦ B y (F i y) (D i y)) x v := by
    rw [TauCeti.mvfderiv_fun_sum fun i _ ↦ hB (hF i) (hD i)]
    exact _root_.sum_apply ..
  have hcancel := sum_apply_chartMetricDualFrame_cancel hcov x (B x) v hx hU hF hD
  simp only [← hFdef, ← hDdef] at hcancel
  have hterm (i : Fin (Module.finrank ℝ E)) := cov.derivBilinearTensor_apply hB (hF i) (hD i) v
  rw [htr.mvfderiv_eq, hsum, metricTrace_eq_sum_chartMetricDualFrame g x hx]
  simp only [LinearMap.mk₂_apply, ← hFdef, ← hDdef, hterm, Finset.sum_sub_distrib, hcancel]
  ring

end DualFrame

section ScalarSmoothness

variable [T2Space M]

private theorem mdifferentiableAt_ricciTensor_clm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] {x : M}
    ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap (σ y) (τ y)) x := by
  simpa only [LinearMap.toContinuousBilinearMap_apply] using
    cov.mdifferentiableAt_ricciTensor_apply hσ hτ

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

private theorem scalarCurvature_eq_metricTrace_ricci :
    g.scalarCurvature cov = fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y)
      ((cov.ricciTensor y).toContinuousBilinearMap).toBilinForm := by
  funext y; rw [g.scalarCurvature_def]; congr 1

/-- The scalar curvature of any smooth connection with respect to a smooth nondegenerate metric is
a smooth function on `M`. Neither metric compatibility nor vanishing torsion is required. -/
theorem contMDiff_scalarCurvature : ContMDiff I 𝓘(ℝ) ∞ (g.scalarCurvature cov) := by
  rw [scalarCurvature_eq_metricTrace_ricci]
  exact contMDiff_metricTrace g fun _ _ _ hσ hτ ↦ by
    simpa only [LinearMap.toContinuousBilinearMap_apply] using
      cov.contMDiffAt_ricciTensor_apply hσ hτ

/-- The scalar curvature of any smooth connection with respect to a smooth nondegenerate metric is
differentiable at every point of `M`. -/
theorem mdifferentiableAt_scalarCurvature (x : M) : MDiffAt (g.scalarCurvature cov) x :=
  (contMDiff_scalarCurvature g cov).mdifferentiable (by simp) x

end ScalarSmoothness

/-! ### 2. Metric Divergence Algebraic and Leibniz Rules -/

section DivergenceRules

omit [FiniteDimensional ℝ E] in
private theorem mdifferentiableAt_smul_bilin {f : M → ℝ}
    {B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hf : MDiffAt f x)
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x) :
    ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (f y • B y) (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
  rw [show (fun y ↦ (f y • B y) (σ y) (τ y)) = f * fun y ↦ B y (σ y) (τ y) from
    funext fun y ↦ by simp [smul_apply]]
  exact hf.mul (hB hσ hτ)

omit [FiniteDimensional ℝ E] in
private theorem sum_apply_dualBasis_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    ∑ i, g x (b i) w • (g x).toBilinForm.dualBasis (g.nondegenerate x) b i = w := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  conv_rhs => rw [← d.sum_repr w]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [LinearMap.BilinForm.dualBasis_repr_apply, ContinuousLinearMap.toBilinForm_apply,
      g.apply_comm]

private theorem derivBilinearTensor_add
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {B₁ B₂ : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₁ y (σ y) (τ y)) x)
    (hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₂ y (σ y) (τ y)) x) (u w a : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ B₁ y + B₂ y) x u w a =
      cov.derivBilinearTensor B₁ x u w a + cov.derivBilinearTensor B₂ x u w a := by
  have hB₁₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (B₁ y + B₂ y) (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    rw [show (fun y ↦ (B₁ y + B₂ y) (σ y) (τ y)) =
        (fun y ↦ B₁ y (σ y) (τ y)) + fun y ↦ B₂ y (σ y) (τ y) from
      funext fun y ↦ by simp [add_apply]]
    exact (hB₁ hσ hτ).add (hB₂ hσ hτ)
  rw [cov.derivBilinearTensor_apply_eq_extend hB₁₂, cov.derivBilinearTensor_apply_eq_extend hB₁,
    cov.derivBilinearTensor_apply_eq_extend hB₂,
    show (fun y ↦ (B₁ y + B₂ y) (extend E u y) (extend E w y)) =
      fun y ↦ B₁ y (extend E u y) (extend E w y) + B₂ y (extend E u y) (extend E w y) from
        funext fun y ↦ by simp,
    mvfderiv_fun_add (hB₁ (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E w))
      (hB₂ (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E w))]
  simp only [add_apply]; ring

private theorem derivBilinearTensor_smul_fun
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} {B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hf : MDiffAt f x)
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x) (u w a : TangentSpace I x) :
    cov.derivBilinearTensor (fun y ↦ f y • B y) x u w a =
      mvfderiv I f x a * B x u w + f x * cov.derivBilinearTensor B x u w a := by
  rw [cov.derivBilinearTensor_apply_eq_extend (mdifferentiableAt_smul_bilin hf hB),
    cov.derivBilinearTensor_apply_eq_extend hB,
    show (fun y ↦ (f y • B y) (extend E u y) (extend E w y)) =
      fun y ↦ f y * B y (extend E u y) (extend E w y) from funext fun y ↦ by simp,
    mvfderiv_fun_mul hf (hB (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E w))]
  simp only [add_apply, smul_apply, smul_eq_mul, extend_apply_self]; ring

section Linear

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))

/-- Additivity of the metric divergence `divBilin` on fields of continuous bilinear forms
differentiable at `x`. -/
theorem divBilin_add
    {B₁ B₂ : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₁ y (σ y) (τ y)) x)
    (hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₂ y (σ y) (τ y)) x) (z : TangentSpace I x) :
    g.divBilin cov (fun y ↦ B₁ y + B₂ y) x z = g.divBilin cov B₁ x z + g.divBilin cov B₂ x z := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [g.divBilin_eq_sum_dualBasis cov _ x b z, g.divBilin_eq_sum_dualBasis cov B₁ x b z,
    g.divBilin_eq_sum_dualBasis cov B₂ x b z, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ derivBilinearTensor_add cov hB₁ hB₂ _ _ _

/-- Leibniz rule for the metric divergence of a scalar-function multiple `f • B` of a differentiable
field of continuous bilinear forms `B`. -/
theorem divBilin_smul_fun
    {f : M → ℝ} {B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hf : MDiffAt f x)
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x) (z : TangentSpace I x) :
    g.divBilin cov (fun y ↦ f y • B y) x z =
      B x (g.sharp x (mvfderiv I f x).toLinearMap) z + f x * g.divBilin cov B x z := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hsharp : ∑ i, mvfderiv I f x (d i) • b i = g.sharp x (mvfderiv I f x).toLinearMap := by
    rw [g.eq_sharp_iff]; intro w
    calc g x (∑ i, mvfderiv I f x (d i) • b i) w
        = ∑ i, mvfderiv I f x (d i) * g x (b i) w := by
          simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      _ = mvfderiv I f x (∑ i, g x (b i) w • d i) := by
          simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = (mvfderiv I f x).toLinearMap w := by rw [sum_apply_dualBasis_smul g x b w]; rfl
  rw [g.divBilin_eq_sum_dualBasis cov _ x b z, g.divBilin_eq_sum_dualBasis cov B x b z]
  have hsum : ∑ i, cov.derivBilinearTensor (fun y ↦ f y • B y) x (b i) z (d i) =
      ∑ i, (mvfderiv I f x (d i) * B x (b i) z + f x * cov.derivBilinearTensor B x (b i) z (d i)) :=
    Finset.sum_congr rfl fun i _ ↦ derivBilinearTensor_smul_fun cov hf hB (b i) z (d i)
  rw [show ∑ i, cov.derivBilinearTensor (fun y ↦ f y • B y) x (b i) z
      ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) = _ from hsum,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1; rw [← hsharp]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]

/-- Subtraction rule for the metric divergence `divBilin` on fields of continuous bilinear forms
differentiable at `x`. -/
theorem divBilin_sub
    {B₁ B₂ : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ} {x : M}
    (hB₁ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₁ y (σ y) (τ y)) x)
    (hB₂ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B₂ y (σ y) (τ y)) x) (z : TangentSpace I x) :
    g.divBilin cov (fun y ↦ B₁ y - B₂ y) x z = g.divBilin cov B₁ x z - g.divBilin cov B₂ x z := by
  rw [show (fun y ↦ B₁ y - B₂ y) = fun y ↦ B₁ y + (-1 : ℝ) • B₂ y from
      funext fun y ↦ by rw [neg_one_smul, sub_eq_add_neg],
    divBilin_add g cov hB₁ (mdifferentiableAt_smul_bilin mdifferentiableAt_const hB₂) z,
    divBilin_smul_fun g cov (f := fun _ ↦ (-1 : ℝ)) mdifferentiableAt_const hB₂ z, mvfderiv_const]
  simp [sub_eq_add_neg]

end Linear

section Compat

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- For a connection compatible with a smooth nondegenerate metric `g`, the metric divergence of a
scalar multiple `f • g` of the metric equals the differential `df`. -/
theorem divBilin_smul_metric (hcov : g.IsMetricCompatible cov) {f : M → ℝ} {x : M}
    (hf : MDiffAt f x) (z : TangentSpace I x) :
    g.divBilin cov (fun y ↦ f y • g y) x z = mvfderiv I f x z := by
  have hg0 : g.divBilin cov g x z = 0 := by
    rw [g.divBilin_eq_sum_dualBasis cov g x (Module.finBasis ℝ (TangentSpace I x)) z,
      g.isMetricCompatible_iff_derivBilinearTensor_eq_zero.mp hcov x]
    simp
  rw [divBilin_smul_fun g cov hf
      (fun _ _ hσ hτ ↦ g.mdifferentiableAt_apply (by simp) hσ hτ) z,
    g.apply_sharp_apply, hg0, mul_zero, add_zero]
  rfl

/-- For a connection compatible with a smooth nondegenerate metric `g`, a vector field `ξ`
differentiable at `x`, and a scalar function `f` differentiable at `x`, the metric divergence of
the weighted rank-one tensor `f • (g(ξ, ·) ⊗ g(ξ, ·))` is
`df(ξ) g(ξ, z) + f (div(ξ) g(ξ, z) + g(∇_ξ ξ, z))`. -/
theorem divBilin_rankOne (hcov : g.IsMetricCompatible cov)
    {ξ : Π y : M, TangentSpace I y} {f : M → ℝ} {x : M}
    (hξ : MDiffAt (T% ξ) x) (hf : MDiffAt f x) (z : TangentSpace I x) :
    g.divBilin cov (fun y ↦ f y • (g y (ξ y)).smulRight (g y (ξ y))) x z =
      mvfderiv I f x (ξ x) * g x (ξ x) z +
        f x * (TauCeti.Manifold.divVec cov ξ x * g x (ξ x) z + g x (cov ξ x (ξ x)) z) := by
  let P (y : M) : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (g y (ξ y)).smulRight (g y (ξ y))
  have hP : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ P y (σ y) (τ y)) x := fun σ τ hσ hτ ↦ by
    rw [show (fun y ↦ P y (σ y) (τ y)) =
        (fun y ↦ g y (ξ y) (σ y)) * fun y ↦ g y (ξ y) (τ y) from funext fun y ↦ by simp [P]]
    exact (g.mdifferentiableAt_apply (by simp) hξ hσ).mul
      (g.mdifferentiableAt_apply (by simp) hξ hτ)
  have hderivP (u w a : TangentSpace I x) :
      cov.derivBilinearTensor P x u w a =
        g x (cov ξ x a) u * g x (ξ x) w + g x (ξ x) u * g x (cov ξ x a) w := by
    rw [cov.derivBilinearTensor_apply_eq_extend hP,
      show (fun y ↦ P y (extend E u y) (extend E w y)) =
        fun y ↦ g y (ξ y) (extend E u y) * g y (ξ y) (extend E w y) from
          funext fun y ↦ by simp [P],
      mvfderiv_fun_mul (g.mdifferentiableAt_apply (by simp) hξ (mdifferentiableAt_extend I E u))
        (g.mdifferentiableAt_apply (by simp) hξ (mdifferentiableAt_extend I E w)),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hcov.mvfderiv_eq hξ (mdifferentiableAt_extend I E u) a,
      hcov.mvfderiv_eq hξ (mdifferentiableAt_extend I E w) a]
    simp only [P, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, extend_apply_self]
    ring
  have hdivP : g.divBilin cov P x z =
      TauCeti.Manifold.divVec cov ξ x * g x (ξ x) z + g x (cov ξ x (ξ x)) z := by
    let b := Module.finBasis ℝ (TangentSpace I x)
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    have htr : ∑ i, g x (cov ξ x (d i)) (b i) = TauCeti.Manifold.divVec cov ξ x := by
      rw [TauCeti.Manifold.divVec_def,
        ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
        LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]; rfl
    have hacc : ∑ i, g x (ξ x) (b i) * g x (cov ξ x (d i)) z = g x (cov ξ x (ξ x)) z := by
      conv_rhs => rw [← sum_apply_dualBasis_smul g x b (ξ x)]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        g.apply_comm x (ξ x), d]
    rw [g.divBilin_eq_sum_dualBasis cov P x b z]
    simp_rw [hderivP]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, htr, hacc]
  rw [divBilin_smul_fun g cov hf hP z, hdivP]
  simp only [P, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, g.apply_apply_sharp]
  rfl

/-- **Divergence-free Einstein tensor**: for a smooth torsion-free connection compatible with a
smooth nondegenerate metric `g`, the Einstein tensor `Ric - (1 / 2) R g` is divergence-free. -/
theorem divBilin_einstein_eq_zero [T2Space M] [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (v : TangentSpace I x) :
    g.divBilin cov
      (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap -
        ((1 / 2 : ℝ) * g.scalarCurvature cov y) • g y) x v = 0 := by
  have hScal : MDiffAt (fun y ↦ (1 / 2 : ℝ) * g.scalarCurvature cov y) x :=
    mdifferentiableAt_const.mul (mdifferentiableAt_scalarCurvature g cov x)
  have hmul : mvfderiv I (fun y ↦ (1 / 2 : ℝ) * g.scalarCurvature cov y) x v =
      (1 / 2 : ℝ) * mvfderiv I (g.scalarCurvature cov) x v := by
    rw [mvfderiv_fun_mul mdifferentiableAt_const (mdifferentiableAt_scalarCurvature g cov x)]
    simp only [mvfderiv_const, smul_apply, smul_zero, add_zero]
    exact smul_eq_mul _ _
  have hbianchi := hcov.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature ht x v
  rw [divBilin_sub g cov (mdifferentiableAt_ricciTensor_clm cov)
      (mdifferentiableAt_smul_bilin hScal fun _ _ hσ hτ ↦
        g.mdifferentiableAt_apply (by simp) hσ hτ) v,
    divBilin_smul_metric hcov hScal v, hmul]
  linarith

end Compat

end DivergenceRules

end PseudoRiemannian
