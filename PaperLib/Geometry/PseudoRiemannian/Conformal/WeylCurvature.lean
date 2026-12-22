module

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Indefinite Weyl, Schouten, and Cotton Tensors, Contracted Bianchi, and Einstein Spaces

Smooth pseudo-Riemannian conformal curvature theory for a nondegenerate metric `g` of arbitrary
signature and a smooth connection `cov` on `TM`, without `[RiemannianBundle]`.

## Main declarations

- `TauCeti.Manifold.ContMDiffNondegenerateMetric.instContMDiffCovariantDerivativeLeviCivita`,
  `contMDiff_scalarCurvature`, `continuous_scalarCurvature`: smoothness of `g.leviCivitaConnection`
  and `g.scalarCurvature cov`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.riemannTensor`, `schoutenTensor`, `weylTensor`,
  `weylEndo`, `derivSchoutenTensor`, `cottonTensor`: lowered `(0, 4)` Riemann tensor, `(0, 2)`
  Schouten tensor, `(0, 4)` Weyl tensor, `(1, 3)` Weyl endomorphism, `∇P`, and `(0, 3)` Cotton
  tensor, with algebraic symmetries, trace-freeness, and smoothness.
- `PseudoRiemannian.Conformal.mvfderiv_metricTrace`,
  `PseudoRiemannian.Conformal.apply_derivCurvatureTensor_eq_neg`,
  `PseudoRiemannian.Conformal.apply_derivCurvatureTensor_swap_pairs`,
  `PseudoRiemannian.Conformal.mvfderiv_scalarCurvature_eq_metricTrace`,
  `PseudoRiemannian.Conformal.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature`,
  `IsMetricCompatible.divBilin_schoutenTensor_eq_mvfderiv_metricTrace`:
  differentiated curvature symmetries, commutation of `mvfderiv` with `metricTrace`,
  `2 div_g Ric = d Scal`, and `div_g P = d(tr_g P)`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsEinsteinWith`, `IsEinstein`,
  `IsMetricCompatible.mfderiv_eq_zero_of_ricciTensor_eq_smul`,
  `IsMetricCompatible.eq_of_ricciTensor_eq_smul`, `isEinstein_iff_exists_fun`,
  `IsEinstein.cottonTensor_eq_zero`, `isEinstein_minkowskiMetric3`: Einstein spaces, Einstein's
  constancy theorem in dimension `n ≠ 2`, vanishing Cotton tensor, and 3D Minkowski witnesses.

## References

* Alfonso García-Parrado, *The $\mathcal{C}$-connection and the 4-dimensional Einstein spaces*,
  arXiv:2409.17949 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Manifold
open Riemannian.Tensor Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 1. Smoothness of the Levi-Civita Connection and Scalar Curvature -/

section AlgebraicDualBasisHelpers

private lemma eq_sum_dualBasis_repr {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ V) (hnd : B.Nondegenerate) (b : Module.Basis ι ℝ V) (v : V) :
    (∑ j, B v (b j) • B.dualBasis hnd b j = v) ∧
      (∑ j, B (B.dualBasis hnd b j) v • b j = v) := by
  refine ⟨?_, ?_⟩
  · have hd (j : ι) : B v (b j) = (B.dualBasis hnd b).repr v j := by
      conv_lhs => rw [← (B.dualBasis hnd b).sum_repr v]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.BilinForm.apply_dualBasis_left, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hd]; exact (B.dualBasis hnd b).sum_repr v
  · have hb (j : ι) : B (B.dualBasis hnd b j) v = b.repr v j := by
      conv_lhs => rw [← b.sum_repr v]
      simp only [map_sum, map_smul, smul_eq_mul, LinearMap.BilinForm.apply_dualBasis_left,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hb]; exact b.sum_repr v

private lemma sum_apply_dualBasis_mul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (b : Module.Basis ι ℝ V) (φ : V →ₗ[ℝ] ℝ) (v : V) :
    ∑ i, φ (B.dualBasis hnd b i) * B (b i) v = φ v := by
  have hv : ∑ i, B (b i) v • B.dualBasis hnd b i = v := by
    simpa only [hB.eq v] using (eq_sum_dualBasis_repr B hnd b v).1
  conv_rhs => rw [← hv]; simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private lemma sum_kulkarniNomizu_dualBasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h B : LinearMap.BilinForm ℝ V) (hnd : B.Nondegenerate)
    (b : Module.Basis ι ℝ V) (y z : V) :
    ∑ j, kulkarniNomizu h B (B.dualBasis hnd b j) y z (b j) =
      ((Module.finrank ℝ V : ℝ) - 2) * h y z + B.metricTrace hnd h * B y z := by
  have htrh := (B.metricTrace_eq_sum_dualBasis hnd h b).symm
  have htrg : ∑ j, B (B.dualBasis hnd b j) (b j) = (Module.finrank ℝ V : ℝ) := by
    rw [← B.metricTrace_eq_sum_dualBasis hnd B b, B.metricTrace_self]
  have hleft : ∑ j, h (B.dualBasis hnd b j) z * B y (b j) = h y z := by
    conv_rhs => rw [← (eq_sum_dualBasis_repr B hnd b y).1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hright : ∑ j, h y (b j) * B (B.dualBasis hnd b j) z = h y z := by
    conv_rhs => rw [← (eq_sum_dualBasis_repr B hnd b z).2]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp only [kulkarniNomizu_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  rw [htrh, htrg, hleft, hright]; ring

end AlgebraicDualBasisHelpers

section ManifoldSetup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Levi-Civita connection of any smooth nondegenerate metric `g` is smooth (`C^∞`). -/
instance instContMDiffCovariantDerivativeLeviCivita
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

private lemma IsLeviCivitaConnection.ricciTensor_eq [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] [ContMDiffCovariantDerivative cov' ∞]
    (h : g.IsLeviCivitaConnection cov) (h' : g.IsLeviCivitaConnection cov') (x : M) :
    cov.ricciTensor x = cov'.ricciTensor x := by
  have hcurv : cov.curvatureTensor x = cov'.curvatureTensor x := by
    ext u v w
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    rw [cov.curvatureTensor_apply x hX hY hZ, cov'.curvatureTensor_apply x hX hY hZ,
      curvatureOperator_apply, curvatureOperator_apply]
    have hYZ := funext fun y ↦ h.uniqueness h' (hZ.mdifferentiableAt (by simp)) (Y y)
    have hXZ := funext fun y ↦ h.uniqueness h' (hZ.mdifferentiableAt (by simp)) (X y)
    rw [hYZ, hXZ,
      h.uniqueness h' ((cov'.contMDiff_apply hY hZ).mdifferentiableAt (by simp)) (X x),
      h.uniqueness h' ((cov'.contMDiff_apply hX hZ).mdifferentiableAt (by simp)) (Y x),
      h.uniqueness h' (hZ.mdifferentiableAt (by simp)) (VectorField.mlieBracket I X Y x)]
  ext u v; rw [cov.ricciTensor_apply, cov'.ricciTensor_apply, hcurv]

private def chartCoordCLM (a : M) (i : Fin (Module.finrank ℝ E)) (y : M) :
    TangentSpace I y →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)).comp
    ((trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ y)

private lemma chartCoordCLM_localFrame (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) (i j : Fin (Module.finrank ℝ E)) :
    chartCoordCLM (I := I) a i y (chartLocalFrame (I := I) a j y) = if i = j then 1 else 0 := by
  rw [chartCoordCLM, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    chartLocalFrame_def, TauCeti.Manifold.continuousLinearMapAt_localFrame (Module.finBasis ℝ E)
      hy j, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

private def chartMetricDualFrame (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M)
    (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
  g.sharp y (chartCoordCLM (I := I) a i y)

private lemma apply_chartMetricDualFrame (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (a : M) {y : M} (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet)
    (i j : Fin (Module.finrank ℝ E)) :
    g y (g.chartMetricDualFrame a i y) (chartLocalFrame (I := I) a j y) =
      if i = j then 1 else 0 := by
  rw [chartMetricDualFrame, g.apply_sharp_apply]; exact chartCoordCLM_localFrame a hy i j

private lemma dualBasis_eq_chartMetricDualFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet) :
    ((g y).toBilinForm.dualBasis (g.nondegenerate y)
      ((trivializationAt E (TangentSpace I) a).basisAt (Module.finBasis ℝ E) hy) :
      Fin (Module.finrank ℝ E) → TangentSpace I y) = fun i ↦ g.chartMetricDualFrame a i y := by
  have hy' : y ∈ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  refine (LinearMap.BilinForm.dualBasis_eq_iff (g.nondegenerate y) _ _).2 fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ← chartLocalFrame_apply_of_mem_chart_source a hy' j,
    g.apply_chartMetricDualFrame a hy i j]; split_ifs <;> simp_all

private lemma contMDiffOn_chartMetricDualFrame (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (a : M) (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E y (g.chartMetricDualFrame a i y))
      (trivializationAt E (TangentSpace I) a).baseSet := by
  let e := trivializationAt E (TangentSpace I) a
  let e' := trivializationAt ℝ (Bundle.Trivial M ℝ) a
  have hbase : MapsTo (id : M → M) e.baseSet (e.baseSet ∩ e'.baseSet) := fun y hy ↦
    ⟨hy, by simp [e', Bundle.Trivial.eq_trivialization]⟩
  have hΦ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (chartCoordCLM (I := I) a i y)) e.baseSet := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e')
      (Module.finBasis ℝ E) contMDiffOn_id hbase fun j y hy ↦
      contMDiffWithinAt_totalSpace_iff.2 ⟨contMDiffWithinAt_id, ?_⟩
    exact (contMDiffWithinAt_const (c := if i = j then (1 : ℝ) else 0)).congr
      (fun z hz ↦ by simp [Bundle.Trivial.eq_trivialization, e, ← chartLocalFrame_def,
        chartCoordCLM_localFrame a hz i j])
      (by simp [Bundle.Trivial.eq_trivialization, e, ← chartLocalFrame_def,
        chartCoordCLM_localFrame a hy i j])
  exact g.contMDiffOn_sharp le_rfl hΦ

private lemma metricTrace_eq_sum_chartMetricDualFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (a : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) a).baseSet)
    (B : LinearMap.BilinForm ℝ (TangentSpace I y)) :
    (g y).toBilinForm.metricTrace (g.nondegenerate y) B =
      ∑ i, B (chartLocalFrame (I := I) a i y) (g.chartMetricDualFrame a i y) := by
  let b := (trivializationAt E (TangentSpace I) a).basisAt (Module.finBasis ℝ E) hy
  have hy' : y ∈ (chartAt H a).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm y) (g.nondegenerate y) B b]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [chartLocalFrame_apply_of_mem_chart_source a hy' i,
      congrFun (g.dualBasis_eq_chartMetricDualFrame a hy) i]

private def trilinearEndoCLM (x : M)
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let _ := VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (T.compr₂ LinearMap.toContinuousLinearMap.toLinearMap))

private lemma contMDiff_trilinearEndoCLM [T2Space M]
    (T : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hT : ∀ {X Y Z : Π x : M, TangentSpace I x},
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) →
        CMDiff ∞ (T% (fun y ↦ T y (X y) (Y y) (Z y)))) :
    let _ : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) x (trilinearEndoCLM x (T x))) := by
  intro _ _
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2; intro X hX
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2; intro Y hY
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2; intro Z hZ
  simpa [trilinearEndoCLM] using hT hX hY hZ

end ManifoldSetup

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace PseudoRiemannian.Conformal

section MetricCompatibleTrace

open TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- For a `g`-compatible connection, any constant scalar multiple `c g` is parallel. -/
theorem derivBilinearTensor_eq_zero_of_eq_mul
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} (hcov : g.IsMetricCompatible cov)
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (c : ℝ)
    (hB : ∀ y u v, B y u v = c * g y u v) (x : M) :
    cov.derivBilinearTensor B x = 0 := by
  have hpair (σ τ : Π y : M, TangentSpace I y) :
      (fun y ↦ B y (σ y) (τ y)) = (fun _ ↦ c) * fun y ↦ g y (σ y) (τ y) := funext fun y ↦ hB y _ _
  ext u v w
  rw [cov.derivBilinearTensor_apply_eq_extend (fun σ τ hσ hτ ↦ hpair σ τ ▸
      mdifferentiableAt_const.mul (g.mdifferentiableAt_apply (by simp) hσ hτ)),
    hpair, mvfderiv_mul mdifferentiableAt_const
      (g.mdifferentiableAt_apply (by simp) (mdifferentiableAt_extend I E u)
        (mdifferentiableAt_extend I E v))]
  simp only [mvfderiv_const, _root_.add_apply, _root_.smul_apply, _root_.zero_apply, smul_eq_mul]
  rw [hcov.mvfderiv_eq (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E v) w, hB, hB]
  simp only [extend_apply_self]; ring

/-- **Covariant differentiation commutes with `metricTrace`** for any `g`-compatible connection:
`d(tr_g B)(v) = tr_g((u, w) ↦ (∇_v B)(u, w))`. -/
theorem mvfderiv_metricTrace
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} (hcov : g.IsMetricCompatible cov)
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (B y).toBilinForm) x v =
      (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (LinearMap.mk₂ ℝ (fun u w ↦ cov.derivBilinearTensor B x u w v)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let e := trivializationAt E (TangentSpace I) x
  let F := chartLocalFrame (I := I) x; let D := g.chartMetricDualFrame x
  have hx := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hxc : x ∈ (chartAt H x).source := mem_chart_source H x
  let b := e.basisAt (Module.finBasis ℝ E) hx
  have hU := e.open_baseSet.mem_nhds hx
  have hF (i) : MDiffAt (T% (F i)) x :=
    ((contMDiffOn_chartLocalFrame (I := I) (n := 1) x i).contMDiffAt hU).mdifferentiableAt
      one_ne_zero
  have hD (i) : MDiffAt (T% (D i)) x :=
    (((g.contMDiffOn_chartMetricDualFrame x i).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffAt
      hU).mdifferentiableAt one_ne_zero
  have htr : (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (B y).toBilinForm) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, B y (F i y) (D i y) :=
    eventually_of_mem hU fun y hy ↦ g.metricTrace_eq_sum_chartMetricDualFrame x hy (B y).toBilinForm
  have hsum : mvfderiv I (fun y ↦ ∑ i, B y (F i y) (D i y)) x v =
      ∑ i, mvfderiv I (fun y ↦ B y (F i y) (D i y)) x v := by
    rw [TauCeti.mvfderiv_fun_sum fun i _ ↦ hB (hF i) (hD i)]; exact _root_.sum_apply ..
  have hdual (i j) : g x (F j x) (cov (D i) x v) = -g x (D i x) (cov (F j) x v) := by
    have hconst : (fun y ↦ g y (D i y) (F j y)) =ᶠ[𝓝 x] fun _ ↦ if i = j then (1 : ℝ) else 0 :=
      eventually_of_mem hU fun y hy ↦ g.apply_chartMetricDualFrame x hy i j
    have hm := hcov.mvfderiv_eq (hD i) (hF j) v
    rw [hconst.mvfderiv_eq, mvfderiv_const, _root_.zero_apply] at hm
    rw [g.apply_comm x (F j x)]; linarith
  have hexpF (w : TangentSpace I x) : ∑ j, g x (F j x) w • D j x = w := by
    simpa only [ContinuousLinearMap.toBilinForm_apply, g.apply_comm x w, F, D, b, e,
      chartLocalFrame_apply_of_mem_chart_source x hxc,
      congrFun (g.dualBasis_eq_chartMetricDualFrame x hx)] using
      (eq_sum_dualBasis_repr (g x).toBilinForm (g.nondegenerate x) b w).1
  have hexpD (w : TangentSpace I x) : ∑ i, g x (D i x) w • F i x = w := by
    simpa only [ContinuousLinearMap.toBilinForm_apply, F, D, b, e,
      chartLocalFrame_apply_of_mem_chart_source x hxc,
      congrFun (g.dualBasis_eq_chartMetricDualFrame x hx)] using
      (eq_sum_dualBasis_repr (g x).toBilinForm (g.nondegenerate x) b w).2
  have hcancel : ∑ i, B x (F i x) (cov (D i) x v) = -∑ i, B x (cov (F i) x v) (D i x) := by
    have hexp (i) : B x (F i x) (cov (D i) x v) =
        -∑ j, g x (D i x) (cov (F j) x v) * B x (F i x) (D j x) := by
      conv_lhs => rw [← hexpF (cov (D i) x v)]
      simp only [map_sum, map_smul, smul_eq_mul, hdual, neg_mul, Finset.sum_neg_distrib]
    simp only [hexp, Finset.sum_neg_distrib, neg_inj]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_rhs => rw [← hexpD (cov (F j) x v)]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [htr.mvfderiv_eq, hsum, g.metricTrace_eq_sum_chartMetricDualFrame x hx]
  simp only [LinearMap.mk₂_apply, cov.derivBilinearTensor_apply hB (hF _) (hD _) v, F, D,
    Finset.sum_sub_distrib, hcancel]; ring

end MetricCompatibleTrace

end PseudoRiemannian.Conformal

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section ManifoldSetup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The scalar curvature `g.scalarCurvature cov` of any smooth connection `cov` with respect to a
smooth nondegenerate metric `g` is smooth (`C^∞`). -/
theorem contMDiff_scalarCurvature (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] : ContMDiff I 𝓘(ℝ) ∞ (g.scalarCurvature cov) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x
  have hnhds := (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E (TangentSpace I) x)
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ ∑ i, cov.ricciTensor y
      (chartLocalFrame (I := I) x i y) (g.chartMetricDualFrame x i y)) x :=
    contMDiffAt_finsetSum fun i _ ↦ cov.contMDiffAt_ricciTensor_apply
      ((contMDiffOn_chartLocalFrame (I := I) (n := ∞) x i).contMDiffAt hnhds)
      ((g.contMDiffOn_chartMetricDualFrame x i).contMDiffAt hnhds)
  exact hsum.congr_of_eventuallyEq (eventually_of_mem hnhds fun y hy ↦ by
    rw [g.scalarCurvature_def, g.metricTrace_eq_sum_chartMetricDualFrame x hy (cov.ricciTensor y)])

/-- The scalar curvature `g.scalarCurvature cov` of a smooth connection is continuous. -/
theorem continuous_scalarCurvature (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] : Continuous (g.scalarCurvature cov) :=
  (g.contMDiff_scalarCurvature cov).continuous

/-! ### 2. Indefinite Riemann, Schouten, Weyl, and Cotton Tensors -/

section ConformalTensors

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **lowered `(0, 4)` Riemann curvature tensor** `Rm(u, v, w, z) = g(R(u, v)w, z)`. -/
def riemannTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ (g x).toBilinForm.compLeft (cov.curvatureTensor x u v))
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)

theorem riemannTensor_def (x : M) :
    g.riemannTensor cov x =
      LinearMap.mk₂ ℝ (fun u v ↦ (g x).toBilinForm.compLeft (cov.curvatureTensor x u v))
        (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
        (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp) := by rfl

@[simp, grind =] theorem riemannTensor_apply (x : M) (u v w z : TangentSpace I x) :
    g.riemannTensor cov x u v w z = g x (cov.curvatureTensor x u v w) z := by rfl

/-- Contracting the first and fourth slots of `riemannTensor` recovers `cov.ricciTensor`. -/
theorem ricciTensor_eq_sum_riemannTensor_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    cov.ricciTensor x u v =
      ∑ i, g.riemannTensor cov x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i)
        u v (b i) := by
  rw [g.ricciTensor_eq_metricTrace cov x u v,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]; rfl

/-- First-pair antisymmetry of `riemannTensor`: `Rm(u, v, w, z) = -Rm(v, u, w, z)`. -/
theorem riemannTensor_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    g.riemannTensor cov x u v w z = -g.riemannTensor cov x v u w z := by
  rw [riemannTensor_apply, riemannTensor_apply, cov.curvatureTensor_antisymm x u v,
    LinearMap.neg_apply, map_neg, _root_.neg_apply]

/-- Algebraic first Bianchi identity for `riemannTensor` when `cov` is torsion-free. -/
theorem riemannTensor_cyclic_eq_zero (ht : cov.torsion = 0) (x : M)
    (u v w z : TangentSpace I x) :
    g.riemannTensor cov x u v w z + g.riemannTensor cov x v w u z +
      g.riemannTensor cov x w u v z = 0 := by
  simpa only [riemannTensor_apply, map_add, _root_.add_apply, map_zero, _root_.zero_apply] using
    congrArg (fun q ↦ g x q z) (cov.curvatureTensor_cyclic_eq_zero ht x u v w)

private lemma contMDiff_curvatureEndoCLM :
    let _ : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
    let _ : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] E)) ∞
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) z
        (trilinearEndoCLM z (cov.curvatureTensor z))) :=
  contMDiff_trilinearEndoCLM cov.curvatureTensor fun {X Y Z} hX hY hZ ↦
    (cov.contMDiff_curvatureOperator hX hY hZ).congr fun y ↦ by
      simp [cov.curvatureTensor_apply y hX hY hZ]

/-- `riemannTensor` pairs four vector fields `C^∞` at `x` to a function `C^∞` at `x`. -/
theorem contMDiffAt_riemannTensor_apply {σ τ ρ ζ : Π x : M, TangentSpace I x} {x : M}
    (hσ : CMDiffAt ∞ (T% σ) x) (hτ : CMDiffAt ∞ (T% τ) x)
    (hρ : CMDiffAt ∞ (T% ρ) x) (hζ : CMDiffAt ∞ (T% ζ) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g.riemannTensor cov y (σ y) (τ y) (ρ y) (ζ y)) x := by
  let _ : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  have hR : CMDiffAt ∞ (T% (fun y ↦ cov.curvatureTensor y (σ y) (τ y) (ρ y))) x := by
    simpa [trilinearEndoCLM] using
      (((contMDiff_curvatureEndoCLM cov x).clm_bundle_apply hσ).clm_bundle_apply
        hτ).clm_bundle_apply hρ
  simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ hR hζ)).2

/-- `riemannTensor` pairs four vector fields differentiable at `x` to a function differentiable at
`x`. -/
theorem mdifferentiableAt_riemannTensor_apply {σ τ ρ ζ : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x)
    (hρ : MDiffAt (T% ρ) x) (hζ : MDiffAt (T% ζ) x) :
    MDiffAt (fun y ↦ g.riemannTensor cov y (σ y) (τ y) (ρ y) (ζ y)) x := by
  let _ : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  have hR : MDiffAt (T% (fun y ↦ cov.curvatureTensor y (σ y) (τ y) (ρ y))) x := by
    simpa [trilinearEndoCLM] using
      ((((contMDiff_curvatureEndoCLM cov x).mdifferentiableAt (by simp)).clm_bundle_apply
        hσ).clm_bundle_apply hτ).clm_bundle_apply hρ
  simpa using g.mdifferentiableAt_apply (by simp) hR hζ

/-- The **Schouten tensor** `P = (n - 2)⁻¹ (Ric - (Scal / (2 (n - 1))) g)` of `(g, cov)`. -/
def schoutenTensor (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ •
    (cov.ricciTensor x -
      (g.scalarCurvature cov x / (2 * ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) •
        (g x).toBilinForm)

theorem schoutenTensor_def (x : M) :
    g.schoutenTensor cov x =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ •
        (cov.ricciTensor x -
          (g.scalarCurvature cov x / (2 * ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) •
            (g x).toBilinForm) := by rfl

@[simp, grind =] theorem schoutenTensor_apply (x : M) (u v : TangentSpace I x) :
    g.schoutenTensor cov x u v =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2)⁻¹ *
        (cov.ricciTensor x u v -
          (g.scalarCurvature cov x / (2 * ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1))) *
            g x u v) := by rfl

@[simp] theorem schoutenTensor_eq_zero_of_curvatureTensor_eq_zero (x : M)
    (h : cov.curvatureTensor x = 0) : g.schoutenTensor cov x = 0 := by
  ext u v; simp [cov.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x h,
    g.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero cov x h]

/-- Away from dimension `2`, `tr_g(schoutenTensor) = Scal / (2 (n - 1))`. -/
theorem metricTrace_schoutenTensor (x : M) (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (g.schoutenTensor cov x) =
      g.scalarCurvature cov x / (2 * ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) := by
  rw [schoutenTensor_def, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, ← g.scalarCurvature_def cov x]
  have hn2 : (Module.finrank ℝ (TangentSpace I x) : ℝ) - 2 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hn)
  by_cases hn1 : Module.finrank ℝ (TangentSpace I x) = 1
  · simp [g.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero cov x
      (cov.curvatureTensor_eq_zero_of_finrank_le_one x hn1.le)]
  · have hn1' : (Module.finrank ℝ (TangentSpace I x) : ℝ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hn1)
    field_simp; ring

/-- Away from dimension `2`, `Ric = (n - 2) P + (tr_g P) g`. -/
theorem ricciTensor_eq_smul_schoutenTensor_add (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2) :
    cov.ricciTensor x =
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 2) • g.schoutenTensor cov x +
        (g x).toBilinForm.metricTrace (g.nondegenerate x) (g.schoutenTensor cov x) •
          (g x).toBilinForm := by
  have hn2 : (Module.finrank ℝ (TangentSpace I x) : ℝ) - 2 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hn)
  ext u v
  rw [g.metricTrace_schoutenTensor cov x hn, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    schoutenTensor_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, smul_eq_mul]
  field_simp; ring

/-- `schoutenTensor` pairs two vector fields differentiable at `x` to a function differentiable
at `x`. -/
theorem mdifferentiableAt_schoutenTensor_apply {σ τ : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ g.schoutenTensor cov y (σ y) (τ y)) x := by
  simp only [schoutenTensor_apply, TauCeti.finrank_tangentSpace, div_eq_mul_inv]
  have hS := (g.contMDiff_scalarCurvature cov).mdifferentiableAt (by simp) (x := x)
  exact mdifferentiableAt_const.mul ((cov.mdifferentiableAt_ricciTensor_apply hσ hτ).sub
    ((hS.mul mdifferentiableAt_const).mul (g.mdifferentiableAt_apply (by simp) hσ hτ)))

/-- `schoutenTensor` pairs two vector fields `C^∞` at `x` to a function `C^∞` at `x`. -/
theorem contMDiffAt_schoutenTensor_apply {σ τ : Π x : M, TangentSpace I x} {x : M}
    (hσ : CMDiffAt ∞ (T% σ) x) (hτ : CMDiffAt ∞ (T% τ) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g.schoutenTensor cov y (σ y) (τ y)) x := by
  simp only [schoutenTensor_apply, TauCeti.finrank_tangentSpace, div_eq_mul_inv]
  have hg : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g y (σ y) (τ y)) x := by
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ hσ hτ)).2
  exact contMDiffAt_const.mul ((cov.contMDiffAt_ricciTensor_apply hσ hτ).sub
    (((g.contMDiff_scalarCurvature cov).contMDiffAt.mul contMDiffAt_const).mul hg))

/-- The **lowered `(0, 4)` Weyl curvature tensor** `W = Rm - P ⊙ g` of `(g, cov)`. -/
def weylTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  g.riemannTensor cov x - kulkarniNomizu (g.schoutenTensor cov x) (g x).toBilinForm

theorem weylTensor_def (x : M) :
    g.weylTensor cov x =
      g.riemannTensor cov x - kulkarniNomizu (g.schoutenTensor cov x) (g x).toBilinForm := by rfl

@[simp, grind =] theorem weylTensor_apply (x : M) (u v w z : TangentSpace I x) :
    g.weylTensor cov x u v w z =
      g.riemannTensor cov x u v w z -
        kulkarniNomizu (g.schoutenTensor cov x) (g x).toBilinForm u v w z := by rfl

@[simp] theorem weylTensor_eq_zero_of_curvatureTensor_eq_zero (x : M)
    (h : cov.curvatureTensor x = 0) : g.weylTensor cov x = 0 := by ext u v w z; simp [h]

/-- Curvature vanishes at `x` iff both `weylTensor` and `schoutenTensor` vanish at `x`. -/
theorem curvatureTensor_eq_zero_iff_weylTensor_eq_zero_and_schoutenTensor_eq_zero (x : M) :
    cov.curvatureTensor x = 0 ↔ g.weylTensor cov x = 0 ∧ g.schoutenTensor cov x = 0 := by
  refine ⟨fun h ↦ ⟨g.weylTensor_eq_zero_of_curvatureTensor_eq_zero cov x h,
    g.schoutenTensor_eq_zero_of_curvatureTensor_eq_zero cov x h⟩, fun ⟨hW, hP⟩ ↦ ?_⟩
  ext u v w; refine (g.nondegenerate x).1 _ fun z ↦ ?_
  have hz := congr($hW u v w z); simpa [weylTensor_apply, hP] using hz

/-- First-pair antisymmetry of `weylTensor`: `W(u, v, w, z) = -W(v, u, w, z)`. -/
theorem weylTensor_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    g.weylTensor cov x u v w z = -g.weylTensor cov x v u w z := by
  rw [weylTensor_apply, weylTensor_apply, g.riemannTensor_antisymm_first cov x u v,
    kulkarniNomizu_antisymm_first]; ring

/-- **Dual-basis trace-freeness of `weylTensor`**: away from dimension `2`, contracting the first
and fourth arguments of `weylTensor` against any basis `b` and its `g`-dual basis vanishes. -/
theorem sum_weylTensor_dualBasis_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    ∑ i, g.weylTensor cov x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) u v (b i) =
      0 := by
  simp only [weylTensor_apply, Finset.sum_sub_distrib,
    ← g.ricciTensor_eq_sum_riemannTensor_dualBasis cov x b u v,
    sum_kulkarniNomizu_dualBasis (g.schoutenTensor cov x) (g x).toBilinForm
      (g.nondegenerate x) b u v]
  rw [g.ricciTensor_eq_smul_schoutenTensor_add cov x hn]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
    smul_eq_mul]; ring

/-- **Basis-free `metricTrace` trace-freeness of `weylTensor`**: away from dimension `2`,
`tr_g((a, d) ↦ W(a, u, v, d)) = 0`. -/
theorem metricTrace_weylTensor_eq_zero (x : M)
    (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2) (u v : TangentSpace I x) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
      (((g.weylTensor cov x).flip u).flip v) = 0 := by
  rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _
    (Module.finBasis ℝ (TangentSpace I x))]
  exact g.sum_weylTensor_dualBasis_eq_zero cov x hn (Module.finBasis ℝ (TangentSpace I x)) u v

/-- `weylTensor` pairs four vector fields `C^∞` at `x` to a function `C^∞` at `x`. -/
theorem contMDiffAt_weylTensor_apply {σ τ ρ ζ : Π x : M, TangentSpace I x} {x : M}
    (hσ : CMDiffAt ∞ (T% σ) x) (hτ : CMDiffAt ∞ (T% τ) x)
    (hρ : CMDiffAt ∞ (T% ρ) x) (hζ : CMDiffAt ∞ (T% ζ) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g.weylTensor cov y (σ y) (τ y) (ρ y) (ζ y)) x := by
  have hg {A B : Π y : M, TangentSpace I y} (hA : CMDiffAt ∞ (T% A) x) (hB : CMDiffAt ∞ (T% B) x) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g y (A y) (B y)) x := by
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ hA hB)).2
  have hP {A B : Π y : M, TangentSpace I y} (hA : CMDiffAt ∞ (T% A) x) (hB : CMDiffAt ∞ (T% B) x) :=
    g.contMDiffAt_schoutenTensor_apply cov hA hB
  simp only [weylTensor_apply, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply]
  exact (g.contMDiffAt_riemannTensor_apply cov hσ hτ hρ hζ).sub
    (((((hP hσ hζ).mul (hg hτ hρ)).add ((hP hτ hρ).mul (hg hσ hζ))).sub
      ((hP hσ hρ).mul (hg hτ hζ))).sub ((hP hτ hζ).mul (hg hσ hρ)))

/-- `weylTensor` pairs four vector fields differentiable at `x` to a function differentiable at
`x`. -/
theorem mdifferentiableAt_weylTensor_apply {σ τ ρ ζ : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x)
    (hρ : MDiffAt (T% ρ) x) (hζ : MDiffAt (T% ζ) x) :
    MDiffAt (fun y ↦ g.weylTensor cov y (σ y) (τ y) (ρ y) (ζ y)) x := by
  have hP {A B : Π y : M, TangentSpace I y} (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :=
    g.mdifferentiableAt_schoutenTensor_apply cov hA hB
  simp only [weylTensor_apply, kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply]
  exact (g.mdifferentiableAt_riemannTensor_apply cov hσ hτ hρ hζ).sub
    (((((hP hσ hζ).mul (g.mdifferentiableAt_apply (by simp) hτ hρ)).add
      ((hP hτ hρ).mul (g.mdifferentiableAt_apply (by simp) hσ hζ))).sub
      ((hP hσ hρ).mul (g.mdifferentiableAt_apply (by simp) hτ hζ))).sub
      ((hP hτ hζ).mul (g.mdifferentiableAt_apply (by simp) hσ hρ)))

/-- The **`(1, 3)` Weyl endomorphism tensor** `W(u, v)w`, raising the fourth slot of `weylTensor`
via `metricSharp`, so that `g(weylEndo u v w, z) = weylTensor u v w z`. -/
def weylEndo (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (g.weylTensor cov x).compr₂
    (LinearMap.llcomp ℝ (TangentSpace I x) (Module.Dual ℝ (TangentSpace I x)) (TangentSpace I x)
      ((g x).toBilinForm.metricSharp (g.nondegenerate x)).toLinearMap)

theorem weylEndo_def (x : M) (u v w : TangentSpace I x) :
    g.weylEndo cov x u v w =
      (g x).toBilinForm.metricSharp (g.nondegenerate x) (g.weylTensor cov x u v w) := by rfl

@[simp, grind =] theorem apply_weylEndo_eq_weylTensor (x : M) (u v w z : TangentSpace I x) :
    g x (g.weylEndo cov x u v w) z = g.weylTensor cov x u v w z := by
  rw [weylEndo_def]; exact LinearMap.BilinForm.apply_metricSharp_apply
    (g x).toBilinForm (g.nondegenerate x) (g.weylTensor cov x u v w) z

/-- Explicit expansion of `weylEndo` via `cov.curvatureTensor`, `g.schoutenTensor`, and `metricOp`.
-/
theorem weylEndo_apply (x : M) (u v w : TangentSpace I x) :
    g.weylEndo cov x u v w =
      cov.curvatureTensor x u v w -
        (g x v w • (g x).toBilinForm.metricOp (g.nondegenerate x) (g.schoutenTensor cov x) u +
          g.schoutenTensor cov x v w • u - g.schoutenTensor cov x u w • v -
          g x u w • (g x).toBilinForm.metricOp (g.nondegenerate x) (g.schoutenTensor cov x) v) := by
  rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun z ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply]
  simp only [map_sub, map_add, map_smul, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, apply_weylEndo_eq_weylTensor, weylTensor_apply, riemannTensor_apply,
    kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply]
  have hPu := LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm (g.nondegenerate x)
    (g.schoutenTensor cov x) u z
  have hPv := LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm (g.nondegenerate x)
    (g.schoutenTensor cov x) v z
  simp only [ContinuousLinearMap.toBilinForm_apply] at hPu hPv; rw [hPu, hPv]; ring

/-- First-pair antisymmetry of `weylEndo`: `weylEndo u v w = -weylEndo v u w`. -/
theorem weylEndo_antisymm_first (x : M) (u v w : TangentSpace I x) :
    g.weylEndo cov x u v w = -g.weylEndo cov x v u w := by
  rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun z ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply]
  simp only [map_sub, map_neg, _root_.sub_apply, _root_.neg_apply, apply_weylEndo_eq_weylTensor,
    g.weylTensor_antisymm_first cov x u v w z]; ring

/-- **Trace-freeness of `weylEndo`**: away from dimension `2`, `tr(v ↦ weylEndo v u w) = 0`. -/
theorem trace_weylEndo_eq_zero (x : M) (hn : Module.finrank ℝ (TangentSpace I x) ≠ 2)
    (u w : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (((g.weylEndo cov x).flip u).flip w) = 0 := by
  rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x)]
  have hcomp : (g x).toBilinForm.compLeft (((g.weylEndo cov x).flip u).flip w) =
      ((g.weylTensor cov x).flip u).flip w := by
    ext a d; exact g.apply_weylEndo_eq_weylTensor cov x a u w d
  rw [hcomp]; exact g.metricTrace_weylTensor_eq_zero cov x hn u w

/-- `weylEndo` vanishes at `x` iff `weylTensor` vanishes at `x`. -/
theorem weylEndo_eq_zero_iff_weylTensor_eq_zero (x : M) :
    g.weylEndo cov x = 0 ↔ g.weylTensor cov x = 0 :=
  ⟨fun h ↦ by ext u v w z; rw [← g.apply_weylEndo_eq_weylTensor cov x u v w z, h]; simp,
   fun h ↦ by ext u v w; rw [weylEndo_def, h]; simp⟩

/-- `weylEndo` carries three vector fields `C^∞` at `x` to a vector field `C^∞` at `x`. -/
theorem contMDiffAt_weylEndo_apply {σ τ ρ : Π x : M, TangentSpace I x} {x : M}
    (hσ : CMDiffAt ∞ (T% σ) x) (hτ : CMDiffAt ∞ (T% τ) x) (hρ : CMDiffAt ∞ (T% ρ) x) :
    CMDiffAt ∞ (T% (fun y ↦ g.weylEndo cov y (σ y) (τ y) (ρ y))) x := by
  let _ : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
  have hCLM := contMDiff_trilinearEndoCLM (g.weylEndo cov) fun {X Y Z} hX hY hZ ↦ by
    have hcovec : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y
          (g.weylTensor cov y (X y) (Y y) (Z y)).toContinuousLinearMap) := by
      apply (TauCeti.Manifold.contMDiff_hom_iff _).2; intro W hW y
      exact contMDiffAt_totalSpace_iff.2
        ⟨contMDiffAt_id, g.contMDiffAt_weylTensor_apply cov (hX y) (hY y) (hZ y) (hW y)⟩
    exact (g.contMDiff_sharp le_rfl hcovec).congr fun y ↦ by
      simp [g.sharp_eq_metricSharp y, weylEndo_def]
  simpa [trilinearEndoCLM] using
    (((hCLM x).clm_bundle_apply hσ).clm_bundle_apply hτ).clm_bundle_apply hρ

/-- The **covariant derivative `∇P` of the Schouten tensor**, evaluated as
`g.derivSchoutenTensor cov x u v w = (∇_w P)(u, v)`. -/
def derivSchoutenTensor (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  cov.derivBilinearTensor (fun y ↦ (g.schoutenTensor cov y).toContinuousBilinearMap) x

theorem derivSchoutenTensor_def (x : M) :
    g.derivSchoutenTensor cov x =
      cov.derivBilinearTensor (fun y ↦ (g.schoutenTensor cov y).toContinuousBilinearMap) x := by rfl

/-- Evaluation of `derivSchoutenTensor` on vector fields differentiable at `x`. -/
theorem derivSchoutenTensor_apply {σ τ : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) (v : TangentSpace I x) :
    g.derivSchoutenTensor cov x (σ x) (τ x) v =
      mvfderiv I (fun y ↦ g.schoutenTensor cov y (σ y) (τ y)) x v -
        g.schoutenTensor cov x (cov σ x v) (τ x) -
        g.schoutenTensor cov x (σ x) (cov τ x v) := by
  have hb : ∀ ⦃σ τ : Π x : M, TangentSpace I x⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (g.schoutenTensor cov y).toContinuousBilinearMap (σ y) (τ y)) x :=
    fun _ _ h₁ h₂ ↦ by simpa only [LinearMap.toContinuousBilinearMap_apply] using
      g.mdifferentiableAt_schoutenTensor_apply cov h₁ h₂
  rw [derivSchoutenTensor_def, cov.derivBilinearTensor_apply hb hσ hτ]
  simp only [LinearMap.toContinuousBilinearMap_apply]

/-- `derivSchoutenTensor` is a smooth section of the iterated hom bundle. -/
theorem contMDiff_derivSchoutenTensor :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) x (g.derivSchoutenTensor cov x)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2; intro X hX
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2; intro Y hY
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2; intro Z hZ y
  rw [contMDiffAt_totalSpace_iff]; refine ⟨contMDiffAt_id, ?_⟩
  have hfXY : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) (∞ + 1)
      (fun q : ℝ × M ↦ g.schoutenTensor cov q.2 (X q.2) (Y q.2)) (univ ×ˢ univ) :=
    ((show ContMDiff I 𝓘(ℝ) (∞ + 1) fun z ↦ g.schoutenTensor cov z (X z) (Y z) from
      fun z ↦ g.contMDiffAt_schoutenTensor_apply cov (hX z) (hY z)).comp
      contMDiff_snd).contMDiffOn
  have hp := hfXY.contMDiffOn_mvfderiv_snd_apply (isOpen_univ.prod isOpen_univ)
    (hZ.comp contMDiff_snd).contMDiffOn le_rfl
  have hdf := (hp.comp (contMDiffOn_const.prodMk contMDiffOn_id)
    fun z hz ↦ ⟨mem_univ (0 : ℝ), hz⟩).contMDiffAt Filter.univ_mem (x := y)
  have hc1 := g.contMDiffAt_schoutenTensor_apply cov (cov.contMDiff_apply hZ hX y) (hY y)
  have hc2 := g.contMDiffAt_schoutenTensor_apply cov (hX y) (cov.contMDiff_apply hZ hY y)
  exact ((hdf.sub hc1).sub hc2).congr_of_eventuallyEq (Eventually.of_forall fun z ↦
    g.derivSchoutenTensor_apply cov ((hX z).mdifferentiableAt (by simp))
      ((hY z).mdifferentiableAt (by simp)) (Z z))

/-- The **Cotton tensor** `C(u, v, w) = (∇_w P)(u, v) - (∇_v P)(u, w)` of `(g, cov)`. -/
def cottonTensor (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (g.derivSchoutenTensor cov x u v).toLinearMap -
      (ContinuousLinearMap.toLinearMap₁₂ (g.derivSchoutenTensor cov x u)).flip v)
    (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp; ring)
    (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp; ring)

theorem cottonTensor_def (x : M) :
    g.cottonTensor cov x =
      LinearMap.mk₂ ℝ
        (fun u v ↦ (g.derivSchoutenTensor cov x u v).toLinearMap -
          (ContinuousLinearMap.toLinearMap₁₂ (g.derivSchoutenTensor cov x u)).flip v)
        (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp; ring)
        (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp; ring) := by rfl

@[simp, grind =] theorem cottonTensor_apply (x : M) (u v w : TangentSpace I x) :
    g.cottonTensor cov x u v w =
      g.derivSchoutenTensor cov x u v w - g.derivSchoutenTensor cov x u w v := by rfl

/-- Antisymmetry of `cottonTensor` in its last two arguments: `C(u, v, w) = -C(u, w, v)`. -/
theorem cottonTensor_antisymm_last (x : M) (u v w : TangentSpace I x) :
    g.cottonTensor cov x u v w = -g.cottonTensor cov x u w v := by
  simp only [cottonTensor_apply, neg_sub]

/-- `cottonTensor` pairs three vector fields `C^∞` at `x` to a function `C^∞` at `x`. -/
theorem contMDiffAt_cottonTensor_apply {σ τ ρ : Π x : M, TangentSpace I x} {x : M}
    (hσ : CMDiffAt ∞ (T% σ) x) (hτ : CMDiffAt ∞ (T% τ) x) (hρ : CMDiffAt ∞ (T% ρ) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g.cottonTensor cov y (σ y) (τ y) (ρ y)) x := by
  have hd {A B : Π y : M, TangentSpace I y} (hA : CMDiffAt ∞ (T% A) x) (hB : CMDiffAt ∞ (T% B) x) :=
    (contMDiffAt_totalSpace_iff.mp
      ((((g.contMDiff_derivSchoutenTensor cov x).clm_bundle_apply hσ).clm_bundle_apply
        hA).clm_bundle_apply hB)).2
  exact (hd hτ hρ).sub (hd hρ hτ)

/-- `cottonTensor` pairs three vector fields differentiable at `x` to a function differentiable
at `x`. -/
theorem mdifferentiableAt_cottonTensor_apply {σ τ ρ : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) (hρ : MDiffAt (T% ρ) x) :
    MDiffAt (fun y ↦ g.cottonTensor cov y (σ y) (τ y) (ρ y)) x := by
  have hd {A B : Π y : M, TangentSpace I y} (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
      MDiffAt (fun y ↦ g.derivSchoutenTensor cov y (σ y) (A y) (B y)) x := by
    simpa [mdifferentiableAt_section_iff] using
      ((((g.contMDiff_derivSchoutenTensor cov x).mdifferentiableAt (by simp)).clm_bundle_apply
        hσ).clm_bundle_apply hA).clm_bundle_apply hB
  exact (hd hτ hρ).sub (hd hρ hτ)

/-- Chart-local frame coefficients of `cottonTensor` are smooth on the chart source. -/
theorem contMDiffOn_cottonTensor_chartLocalFrame (a : M)
    (i j k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x ↦ g.cottonTensor cov x (chartLocalFrame (I := I) a i x)
        (chartLocalFrame (I := I) a j x) (chartLocalFrame (I := I) a k x))
      (chartAt H a).source := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x hx
  have hnhds := (trivializationAt E (TangentSpace I) a).open_baseSet.mem_nhds
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)
  have hF (m) := (contMDiffOn_chartLocalFrame (I := I) (n := ∞) a m).contMDiffAt hnhds
  exact (g.contMDiffAt_cottonTensor_apply cov (hF i) (hF j) (hF k)).contMDiffWithinAt

end ConformalTensors

section ConformalSymmetriesAndBianchi

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- Last-pair antisymmetry of `riemannTensor` for a `g`-compatible connection. -/
theorem IsMetricCompatible.riemannTensor_antisymm_last (hcov : g.IsMetricCompatible cov)
    (x : M) (u v w z : TangentSpace I x) :
    g.riemannTensor cov x u v w z = -g.riemannTensor cov x u v z w := by
  simpa only [riemannTensor_apply, g.apply_comm x w] using
    hcov.apply_curvatureTensor_eq_neg x u v w z

/-- Pair-interchange symmetry of `riemannTensor` for a torsion-free `g`-compatible connection. -/
theorem IsMetricCompatible.riemannTensor_swap_pairs (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w z : TangentSpace I x) :
    g.riemannTensor cov x u v w z = g.riemannTensor cov x w z u v :=
  hcov.apply_curvatureTensor_swap_pairs ht x u v w z

/-- Symmetry of `schoutenTensor` for a torsion-free `g`-compatible connection. -/
theorem IsMetricCompatible.schoutenTensor_comm (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    g.schoutenTensor cov x u v = g.schoutenTensor cov x v u := by
  rw [schoutenTensor_apply, schoutenTensor_apply, hcov.ricciTensor_comm ht x u v,
    g.apply_comm x u v]

/-- `schoutenTensor` is a symmetric bilinear form for a torsion-free `g`-compatible connection. -/
theorem IsMetricCompatible.schoutenTensor_isSymm (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) : (g.schoutenTensor cov x).IsSymm :=
  ⟨hcov.schoutenTensor_comm ht x⟩

/-- Last-pair antisymmetry of `weylTensor` for a `g`-compatible connection. -/
theorem IsMetricCompatible.weylTensor_antisymm_last (hcov : g.IsMetricCompatible cov)
    (x : M) (u v w z : TangentSpace I x) :
    g.weylTensor cov x u v w z = -g.weylTensor cov x u v z w := by
  rw [weylTensor_apply, weylTensor_apply, hcov.riemannTensor_antisymm_last x u v w z,
    kulkarniNomizu_antisymm_last]; ring

/-- First Bianchi identity for `weylTensor` when `cov` is torsion-free and `g`-compatible. -/
theorem IsMetricCompatible.weylTensor_cyclic_eq_zero (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w z : TangentSpace I x) :
    g.weylTensor cov x u v w z + g.weylTensor cov x v w u z +
      g.weylTensor cov x w u v z = 0 := by
  have hR := g.riemannTensor_cyclic_eq_zero cov ht x u v w z
  have hK := (hcov.schoutenTensor_isSymm ht x).kulkarniNomizu_cyclic_eq_zero (g.symm x) u v w z
  simp only [weylTensor_apply]; linear_combination hR - hK

/-- Pair-interchange symmetry of `weylTensor` when `cov` is torsion-free and `g`-compatible. -/
theorem IsMetricCompatible.weylTensor_swap_pairs (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w z : TangentSpace I x) :
    g.weylTensor cov x u v w z = g.weylTensor cov x w z u v := by
  rw [weylTensor_apply, weylTensor_apply, hcov.riemannTensor_swap_pairs ht x u v w z,
    (hcov.schoutenTensor_isSymm ht x).kulkarniNomizu_swap_pairs (g.symm x)]

/-- First Bianchi identity for `weylEndo` when `cov` is torsion-free and `g`-compatible. -/
theorem IsMetricCompatible.weylEndo_cyclic_eq_zero (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w : TangentSpace I x) :
    g.weylEndo cov x u v w + g.weylEndo cov x v w u + g.weylEndo cov x w u v = 0 := by
  refine (g.nondegenerate x).1 _ fun z ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply]
  simpa only [map_add, _root_.add_apply, apply_weylEndo_eq_weylTensor] using
    hcov.weylTensor_cyclic_eq_zero ht x u v w z

/-- Explicit formula for `derivSchoutenTensor` when `cov` is `g`-compatible. -/
theorem IsMetricCompatible.derivSchoutenTensor_eq (hcov : g.IsMetricCompatible cov)
    (x : M) (u v w : TangentSpace I x) :
    g.derivSchoutenTensor cov x u v w =
      ((Module.finrank ℝ E : ℝ) - 2)⁻¹ *
        (cov.derivRicciTensor x u v w -
          mvfderiv I (g.scalarCurvature cov) x w /
            (2 * ((Module.finrank ℝ E : ℝ) - 1)) * g x u v) := by
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hσx := hσ.mdifferentiableAt (by simp) (x := x)
  have hτx := hτ.mdifferentiableAt (by simp) (x := x)
  have hg := hcov.mvfderiv_eq hσx hτx w
  have hS := (g.contMDiff_scalarCurvature cov).mdifferentiableAt (by simp) (x := x)
  have hRic := cov.mdifferentiableAt_ricciTensor_apply hσx hτx
  have hgm := g.mdifferentiableAt_apply (by simp) hσx hτx
  have hfun : (fun y ↦ g.schoutenTensor cov y (σ y) (τ y)) =
      (fun _ ↦ ((Module.finrank ℝ E : ℝ) - 2)⁻¹) *
        ((fun y ↦ cov.ricciTensor y (σ y) (τ y)) -
          (g.scalarCurvature cov * fun _ ↦ (2 * ((Module.finrank ℝ E : ℝ) - 1))⁻¹) *
            fun y ↦ g y (σ y) (τ y)) := by
    funext y; simp only [schoutenTensor_apply, TauCeti.finrank_tangentSpace, div_eq_mul_inv,
      Pi.mul_apply, Pi.sub_apply]
  rw [g.derivSchoutenTensor_apply cov hσx hτx, cov.derivRicciTensor_apply hσx hτx, hfun,
    mvfderiv_mul mdifferentiableAt_const (hRic.sub ((hS.mul mdifferentiableAt_const).mul hgm)),
    mvfderiv_sub hRic ((hS.mul mdifferentiableAt_const).mul hgm),
    mvfderiv_mul (hS.mul mdifferentiableAt_const) hgm, mvfderiv_mul hS mdifferentiableAt_const]
  simp only [mvfderiv_const, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    _root_.zero_apply, hg, schoutenTensor_apply, TauCeti.finrank_tangentSpace, div_eq_mul_inv,
    Pi.mul_apply]; ring

/-- Symmetry of `derivSchoutenTensor` in its first two arguments for a torsion-free `g`-compatible
connection. -/
theorem IsMetricCompatible.derivSchoutenTensor_comm (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    g.derivSchoutenTensor cov x u v = g.derivSchoutenTensor cov x v u :=
  cov.derivBilinearTensor_apply_comm (fun y a b ↦ hcov.schoutenTensor_comm ht y a b) u v

/-- Cyclic identity `C(u, v, w) + C(v, w, u) + C(w, u, v) = 0` for the Cotton tensor of a
torsion-free `g`-compatible connection. -/
theorem IsMetricCompatible.cottonTensor_cyclic_eq_zero (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v w : TangentSpace I x) :
    g.cottonTensor cov x u v w + g.cottonTensor cov x v w u +
      g.cottonTensor cov x w u v = 0 := by
  have h (a b c : TangentSpace I x) :
      g.derivSchoutenTensor cov x a b c = g.derivSchoutenTensor cov x b a c := by
    rw [hcov.derivSchoutenTensor_comm ht x a b]
  simp only [cottonTensor_apply, h v u, h w v, h u w]; ring

end ConformalSymmetriesAndBianchi

end ManifoldSetup

end TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace PseudoRiemannian.Conformal

/-! ### 3. Indefinite Differentiated Bianchi and Twice-Contracted Second Bianchi -/

section DifferentiatedBianchi

open TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- **Last-pair antisymmetry of `∇R`** for a smooth connection `cov` compatible with `g`:
`g((∇_v R)(a, b)c, d) = -g(c, (∇_v R)(a, b)d)`. -/
theorem apply_derivCurvatureTensor_eq_neg (hcov : g.IsMetricCompatible cov)
    (covT : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) (v a b c d : TangentSpace I x) :
    g x (cov.derivCurvatureTensor covT x v a b c) d =
      -g x c (cov.derivCurvatureTensor covT x v a b d) := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I E ∞ d
  have hd := congrArg (fun f ↦ mvfderiv I f x v)
    (funext fun y ↦ hcov.apply_curvatureOperator_eq_neg hU hW hσ hτ y)
  rw [hcov.mvfderiv_eq ((cov.contMDiff_curvatureOperator hU hW hσ).mdifferentiableAt (by simp))
      (hτ.mdifferentiableAt (by simp)) v, mvfderiv_fun_neg, _root_.neg_apply,
    hcov.mvfderiv_eq (hσ.mdifferentiableAt (by simp))
      ((cov.contMDiff_curvatureOperator hU hW hτ).mdifferentiableAt (by simp)) v,
    ← cov.curvatureTensor_apply x hU hW hσ, ← cov.curvatureTensor_apply x hU hW hτ] at hd
  rw [cov.derivCurvatureTensor_apply covT x v hU hW hσ,
    cov.derivCurvatureTensor_apply covT x v hU hW hτ]
  simp only [map_sub, _root_.sub_apply, hcov.apply_curvatureTensor_eq_neg] at hd ⊢; linarith

/-- Leibniz expansion of `g((∇_v R)(Y, Z)σ, U)` along `v` for a `g`-compatible connection. -/
theorem apply_derivCurvatureTensor (hcov : g.IsMetricCompatible cov)
    (covT : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) (v : TangentSpace I x) {Y Z σ U : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hσ : CMDiff ∞ (T% σ)) (hU : CMDiff ∞ (T% U)) :
    g x (cov.derivCurvatureTensor covT x v (Y x) (Z x) (σ x)) (U x) =
      mvfderiv I (fun y ↦ g y (cov.curvatureTensor y (Y y) (Z y) (σ y)) (U y)) x v -
        g x (cov.curvatureTensor x (covT Y x v) (Z x) (σ x)) (U x) -
        g x (cov.curvatureTensor x (Y x) (covT Z x v) (σ x)) (U x) -
        g x (cov.curvatureTensor x (Y x) (Z x) (cov σ x v)) (U x) -
        g x (cov.curvatureTensor x (Y x) (Z x) (σ x)) (cov U x v) := by
  have hfun : (fun y ↦ g y (cov.curvatureTensor y (Y y) (Z y) (σ y)) (U y)) =
      fun y ↦ g y (cov.curvatureOperator Y Z σ y) (U y) :=
    funext fun y ↦ by rw [cov.curvatureTensor_apply y hY hZ hσ]
  have hd := hcov.mvfderiv_eq
    ((cov.contMDiff_curvatureOperator hY hZ hσ).mdifferentiableAt (by simp))
    (hU.mdifferentiableAt (by simp)) v
  rw [cov.derivCurvatureTensor_apply covT x v hY hZ hσ, hfun, hd,
    ← cov.curvatureTensor_apply x hY hZ hσ]
  simp only [map_sub, _root_.sub_apply]; ring

/-- **Pair-interchange symmetry of `∇R`** for a smooth torsion-free connection compatible with `g`:
`g((∇_v R)(a, b)c, d) = g((∇_v R)(c, d)a, b)`. -/
theorem apply_derivCurvatureTensor_swap_pairs
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (v a b c d : TangentSpace I x) :
    g x (cov.derivCurvatureTensor cov x v a b c) d =
      g x (cov.derivCurvatureTensor cov x v c d a) b := by
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  obtain ⟨D, hD, rfl⟩ := exists_contMDiff_section_eq I E ∞ d
  have hs (y : M) (p q r s : TangentSpace I y) := hcov.apply_curvatureTensor_swap_pairs ht y p q r s
  have hfun : (fun y ↦ g y (cov.curvatureTensor y (A y) (B y) (C y)) (D y)) =
      fun y ↦ g y (cov.curvatureTensor y (C y) (D y) (A y)) (B y) := funext fun y ↦ hs y _ _ _ _
  rw [apply_derivCurvatureTensor hcov cov x v hA hB hC hD,
    apply_derivCurvatureTensor hcov cov x v hC hD hA hB, hfun, hs x (cov A x v),
    hs x (A x) (cov B x v), hs x (A x) (B x) (cov C x v), hs x (A x) (B x) (C x) (cov D x v)]; ring

/-- Symmetry of `cov.derivRicciTensor` in its two Ricci arguments for a torsion-free `g`-compatible
connection. -/
theorem derivRicciTensor_comm (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (u v : TangentSpace I x) :
    cov.derivRicciTensor x u v = cov.derivRicciTensor x v u := by
  rw [cov.derivRicciTensor_def]
  exact cov.derivBilinearTensor_apply_comm (fun y a b ↦ hcov.ricciTensor_comm ht y a b) u v

/-- **Contracted second Bianchi identity** in any finite basis `b` and its `g`-dual basis:
`∑ i, g((∇_{b i} R)(d i, u)v, w) = (∇_w Ric)(u, v) - (∇_v Ric)(u, w)`. -/
theorem sum_apply_derivCurvatureTensor_dualBasis_eq_sub
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    (u v w : TangentSpace I x) :
    ∑ i, g x (cov.derivCurvatureTensor cov x (b i)
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) u v) w =
      cov.derivRicciTensor x u v w - cov.derivRicciTensor x u w v := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hterm (i : ι) : g x (cov.derivCurvatureTensor cov x (b i) (d i) u v) w =
      -g x (cov.derivCurvatureTensor cov x (b i) v w u) (d i) := by
    rw [apply_derivCurvatureTensor_swap_pairs hcov ht x (b i) (d i) u v w,
      apply_derivCurvatureTensor_eq_neg hcov cov x (b i) v w (d i) u, g.apply_comm x (d i)]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_neg_distrib]
  have htr : ∑ i, g x (cov.derivCurvatureTensor cov x (b i) v w u) (d i) =
      LinearMap.trace ℝ (TangentSpace I x)
        ((((cov.derivCurvatureTensor cov x).flip v).flip w).flip u) := by
    rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b]; rfl
  rw [htr, cov.trace_derivCurvatureTensor_eq_sub ht x v w u,
    derivRicciTensor_comm hcov ht x w u, derivRicciTensor_comm hcov ht x v u]; ring

/-- For a `g`-compatible connection, `d(Scal)(v) = tr_g((u, w) ↦ (∇_v Ric)(u, w))`. -/
theorem mvfderiv_scalarCurvature_eq_metricTrace
    (hcov : g.IsMetricCompatible cov) (x : M) (v : TangentSpace I x) :
    mvfderiv I (g.scalarCurvature cov) x v =
      (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (LinearMap.mk₂ ℝ (fun u w ↦ cov.derivRicciTensor x u w v)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) := by
  have hS : g.scalarCurvature cov = fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y)
      ((cov.ricciTensor y).toContinuousBilinearMap).toBilinForm := by
    funext y; rw [g.scalarCurvature_def]; congr 1
  rw [hS, mvfderiv_metricTrace hcov (fun _ _ h₁ h₂ ↦ by
    simpa only [LinearMap.toContinuousBilinearMap_apply] using
      cov.mdifferentiableAt_ricciTensor_apply h₁ h₂) v]
  congr 1; ext u w; simp [cov.derivRicciTensor_def]

/-- **Twice-contracted second Bianchi identity** `2 div_g Ric = d Scal` for any smooth
torsion-free connection compatible with a nondegenerate metric `g`. -/
theorem two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (v : TangentSpace I x) :
    2 * g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v =
      mvfderiv I (g.scalarCurvature cov) x v := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hdiv : g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v =
      ∑ j, cov.derivRicciTensor x (d j) v (b j) := by
    rw [g.divBilin_eq_sum_dualBasis cov _ x d v,
      LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b]
    simp_rw [← cov.derivRicciTensor_def]
  have hscal : mvfderiv I (g.scalarCurvature cov) x v =
      ∑ j, cov.derivRicciTensor x (d j) (b j) v := by
    rw [mvfderiv_scalarCurvature_eq_metricTrace hcov x v,
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]; rfl
  have h₁ : ∑ j, ∑ i, g x (cov.derivCurvatureTensor cov x (b i) (d i) (d j) (b j)) v =
      mvfderiv I (g.scalarCurvature cov) x v -
        g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v := by
    simp only [d, sum_apply_derivCurvatureTensor_dualBasis_eq_sub hcov ht x b,
      Finset.sum_sub_distrib, ← hscal, ← hdiv]
  have h₂ : ∑ j, ∑ i, g x (cov.derivCurvatureTensor cov x (b i) (d i) (d j) (b j)) v =
      g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v := by
    simp only [apply_derivCurvatureTensor_swap_pairs hcov ht x (b _) (d _) (d _) (b _) v]
    rw [Finset.sum_comm]
    have hinner (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        ∑ j, g x (cov.derivCurvatureTensor cov x (b i) (b j) v (d i)) (d j) =
          cov.derivRicciTensor x (d i) v (b i) := by
      have htr : ∑ j, g x (cov.derivCurvatureTensor cov x (b i) (b j) v (d i)) (d j) =
          LinearMap.trace ℝ (TangentSpace I x)
            (((cov.derivCurvatureTensor cov x (b i)).flip v).flip (d i)) := by
        rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
          LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x)
            (g.nondegenerate x) _ b]; rfl
      rw [htr, ← cov.derivRicciTensor_eq_trace x v (d i) (b i),
        derivRicciTensor_comm hcov ht x v (d i)]
    simp_rw [hinner, ← hdiv]
  linarith

end DifferentiatedBianchi

end PseudoRiemannian.Conformal

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section ManifoldSetup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

section SchoutenDivergence

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- **Schouten divergence identity** `div_g P = d(tr_g P)` away from dimension `2`. -/
theorem IsMetricCompatible.divBilin_schoutenTensor_eq_mvfderiv_metricTrace
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hn : Module.finrank ℝ E ≠ 2) (x : M) (v : TangentSpace I x) :
    g.divBilin cov (fun y ↦ (g.schoutenTensor cov y).toContinuousBilinearMap) x v =
      mvfderiv I (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y)
        (g.schoutenTensor cov y)) x v := by
  by_cases hn1 : Module.finrank ℝ E ≤ 1
  · have hP0 : ∀ y : M, g.schoutenTensor cov y = 0 := fun y ↦
      g.schoutenTensor_eq_zero_of_curvatureTensor_eq_zero cov y
        (cov.curvatureTensor_eq_zero_of_finrank_le_one y
          (by simpa only [TauCeti.finrank_tangentSpace] using hn1))
    have hd0 := PseudoRiemannian.Conformal.derivBilinearTensor_eq_zero_of_eq_mul hcov
      (B := fun y ↦ (g.schoutenTensor cov y).toContinuousBilinearMap) 0
      (fun y u w ↦ by simp [hP0 y]) x
    have htr0 : (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y)
        (g.schoutenTensor cov y)) = fun _ ↦ 0 := funext fun y ↦ by simp [hP0 y]
    rw [htr0, mvfderiv_const, _root_.zero_apply,
      g.divBilin_eq_sum_dualBasis cov _ x (Module.finBasis ℝ (TangentSpace I x)) v]; simp [hd0]
  · have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
    have hn1' : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
      have h2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast (show 2 ≤ _ by omega)
      linarith
    let b := Module.finBasis ℝ (TangentSpace I x)
    have hlin := sum_apply_dualBasis_mul (g.symm x) (g.nondegenerate x) b
      (mvfderiv I (g.scalarCurvature cov) x).toLinearMap v
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.toBilinForm_apply] at hlin
    have hdivP : g.divBilin cov (fun y ↦ (g.schoutenTensor cov y).toContinuousBilinearMap) x v =
        ((Module.finrank ℝ E : ℝ) - 2)⁻¹ *
          (g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v -
            mvfderiv I (g.scalarCurvature cov) x v /
              (2 * ((Module.finrank ℝ E : ℝ) - 1))) := by
      rw [g.divBilin_eq_sum_dualBasis cov _ x b v, g.divBilin_eq_sum_dualBasis cov _ x b v]
      simp_rw [← g.derivSchoutenTensor_def cov x, ← cov.derivRicciTensor_def x]
      simp only [hcov.derivSchoutenTensor_eq, ← Finset.mul_sum, Finset.sum_sub_distrib,
        div_mul_eq_mul_div, ← Finset.sum_div, hlin]
    have htr_fun : (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y)
        (g.schoutenTensor cov y)) =
        (g.scalarCurvature cov * fun _ ↦ (2 * ((Module.finrank ℝ E : ℝ) - 1))⁻¹) := by
      funext y
      rw [g.metricTrace_schoutenTensor cov y (by simpa [TauCeti.finrank_tangentSpace] using hn),
        TauCeti.finrank_tangentSpace, div_eq_mul_inv, Pi.mul_apply]
    have hS := (g.contMDiff_scalarCurvature cov).mdifferentiableAt (by simp) (x := x)
    rw [htr_fun, mvfderiv_mul hS mdifferentiableAt_const]
    simp only [mvfderiv_const, _root_.add_apply, _root_.smul_apply, _root_.zero_apply,
      smul_eq_mul, mul_zero]
    have hbianchi :=
      PseudoRiemannian.Conformal.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature
        hcov ht x v
    rw [hdivP]; field_simp
    linear_combination ((Module.finrank ℝ E : ℝ) - 1) * hbianchi

end SchoutenDivergence

/-! ### 4. Einstein Pseudo-Riemannian Manifolds and Einstein's Constancy Theorem -/

/-- A pseudo-Riemannian metric `g` with smooth connection `cov` is **Einstein with constant `c`**
if `cov.ricciTensor x = c • (g x).toBilinForm` everywhere on `M`. -/
def IsEinsteinWith (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) : Prop :=
  ∀ x : M, cov.ricciTensor x = c • (g x).toBilinForm

theorem isEinsteinWith_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) :
    g.IsEinsteinWith cov c ↔ ∀ x : M, cov.ricciTensor x = c • (g x).toBilinForm := Iff.rfl

@[simp, grind =] theorem isEinsteinWith_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (c : ℝ) :
    g.IsEinsteinWith cov c ↔ ∀ x : M, cov.ricciTensor x = c • (g x).toBilinForm := Iff.rfl

/-- A pseudo-Riemannian metric `g` is **Einstein** if its Levi-Civita connection satisfies
`Ric = c g` for some constant `c : ℝ`. -/
def IsEinstein (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∃ c : ℝ, g.IsEinsteinWith g.leviCivitaConnection c

theorem isEinstein_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g.IsEinstein ↔ ∃ c : ℝ, g.IsEinsteinWith g.leviCivitaConnection c := Iff.rfl

@[simp, grind =] theorem isEinstein_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g.IsEinstein ↔ ∃ c : ℝ, g.IsEinsteinWith g.leviCivitaConnection c := Iff.rfl

/-- `IsEinsteinWith g.leviCivitaConnection c` witnesses `g.IsEinstein`. -/
theorem IsEinsteinWith.isEinstein {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {c : ℝ}
    (h : g.IsEinsteinWith g.leviCivitaConnection c) : g.IsEinstein := ⟨c, h⟩

section EinsteinTheorems

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- **Einstein's constancy theorem (local form)**: if `cov` is torsion-free and `g`-compatible in
dimension `n ≠ 2` and `Ric = a g` on a neighborhood of `x`, then `mfderiv I 𝓘(ℝ) a x = 0`. -/
theorem IsMetricCompatible.mfderiv_eq_zero_of_ricciTensor_eq_smul
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : Module.finrank ℝ E ≠ 2) {a : M → ℝ} {x : M}
    (ha : ∀ᶠ y in 𝓝 x, cov.ricciTensor y = a y • (g y).toBilinForm) :
    mfderiv I 𝓘(ℝ) a x = 0 := by
  by_cases hax : MDifferentiableAt I 𝓘(ℝ) a x
  swap; · exact mfderiv_zero_of_not_mdifferentiableAt hax
  have h2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hdim)
  have hS_eq : g.scalarCurvature cov =ᶠ[𝓝 x] fun y ↦ (Module.finrank ℝ E : ℝ) * a y :=
    ha.mono fun y hy ↦ by
      rw [g.scalarCurvature_def, hy, LinearMap.BilinForm.metricTrace_smul,
        LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace, mul_comm]
  have hdRic (u w v : TangentSpace I x) :
      cov.derivRicciTensor x u w v = mvfderiv I a x v * g x u w := by
    obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
    obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
    have hBx := hB.mdifferentiableAt (by simp) (x := x)
    have hCx := hC.mdifferentiableAt (by simp) (x := x)
    have hpair : (fun y ↦ cov.ricciTensor y (B y) (C y)) =ᶠ[𝓝 x] a * fun y ↦ g y (B y) (C y) :=
      ha.mono fun y hy ↦ by simp [hy]
    rw [cov.derivRicciTensor_apply hBx hCx v, hpair.mvfderiv_eq,
      mvfderiv_mul hax (g.mdifferentiableAt_apply (by simp) hBx hCx), ha.self_of_nhds]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hcov.mvfderiv_eq hBx hCx v,
      LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply]; ring
  ext v; change mvfderiv I a x v = 0
  let b := Module.finBasis ℝ (TangentSpace I x)
  have hdiv : g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v =
      mvfderiv I a x v := by
    rw [g.divBilin_eq_sum_dualBasis cov _ x b v]
    simp_rw [← cov.derivRicciTensor_def x, hdRic]
    simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.toBilinForm_apply] using
      sum_apply_dualBasis_mul (g.symm x) (g.nondegenerate x) b (mvfderiv I a x).toLinearMap v
  have hdS : mvfderiv I (g.scalarCurvature cov) x v =
      (Module.finrank ℝ E : ℝ) * mvfderiv I a x v := by
    rw [hS_eq.mvfderiv_eq, (show (fun y ↦ (Module.finrank ℝ E : ℝ) * a y) =
        (fun _ ↦ (Module.finrank ℝ E : ℝ)) * a from rfl), mvfderiv_mul mdifferentiableAt_const hax]
    simp only [mvfderiv_const, _root_.add_apply, _root_.smul_apply, _root_.zero_apply,
      smul_eq_mul, mul_zero]; ring
  have hb :=
    PseudoRiemannian.Conformal.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature
      hcov ht x v
  rw [hdiv, hdS] at hb
  exact (mul_eq_zero.mp (show ((Module.finrank ℝ E : ℝ) - 2) * mvfderiv I a x v = 0 by linarith))
    |>.resolve_left h2

/-- **Einstein's constancy theorem (global form)**: on a preconnected pseudo-Riemannian manifold of
dimension `n ≠ 2`, if `cov` is torsion-free and `g`-compatible and `Ric = a g` everywhere, then `a`
is constant. -/
theorem IsMetricCompatible.eq_of_ricciTensor_eq_smul [PreconnectedSpace M]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (hdim : Module.finrank ℝ E ≠ 2) {a : M → ℝ}
    (ha : ∀ y, cov.ricciTensor y = a y • (g y).toBilinForm) (x y : M) :
    a x = a y := by
  have had : MDifferentiable I 𝓘(ℝ) a := by
    nontriviality E
    have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
    have haeq : a = fun z ↦ g.scalarCurvature cov z / (Module.finrank ℝ E : ℝ) := funext fun z ↦ by
      have hz : g.scalarCurvature cov z = a z * (Module.finrank ℝ E : ℝ) := by
        rw [g.scalarCurvature_def, ha z, LinearMap.BilinForm.metricTrace_smul,
          LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace]
      rw [hz, mul_div_cancel_right₀ _ hn]
    rw [haeq]; exact ((g.contMDiff_scalarCurvature cov).div_const _).mdifferentiable (by simp)
  exact had.apply_eq_of_mfderiv_eq_zero (fun z ↦
    hcov.mfderiv_eq_zero_of_ricciTensor_eq_smul ht hdim (.of_forall ha)) x y

/-- If `g.IsEinsteinWith cov c`, then `g.scalarCurvature cov x = n * c` everywhere. -/
theorem scalarCurvature_eq_of_isEinsteinWith {c : ℝ} (hc : g.IsEinsteinWith cov c) (x : M) :
    g.scalarCurvature cov x = (Module.finrank ℝ E : ℝ) * c := by
  rw [g.scalarCurvature_def, hc x, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace, mul_comm]

/-- In dimension `3 ≤ n`, if `g.IsEinsteinWith cov c`, then
`g.schoutenTensor cov x = (c / (2 (n - 1))) • (g x).toBilinForm`. -/
theorem schoutenTensor_eq_of_isEinsteinWith {c : ℝ} (hc : g.IsEinsteinWith cov c)
    (hdim : 3 ≤ Module.finrank ℝ E) (x : M) :
    g.schoutenTensor cov x =
      (c / (2 * ((Module.finrank ℝ E : ℝ) - 1))) • (g x).toBilinForm := by
  have hn : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  ext u v
  rw [schoutenTensor_apply, TauCeti.finrank_tangentSpace, hc x,
    scalarCurvature_eq_of_isEinsteinWith hc x]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
  field_simp; ring

/-- On an Einstein space `(g, cov)` with `g`-compatible `cov`, `cov.derivRicciTensor = 0`. -/
theorem IsMetricCompatible.derivRicciTensor_eq_zero_of_isEinsteinWith {c : ℝ}
    (hcov : g.IsMetricCompatible cov) (hc : g.IsEinsteinWith cov c) (x : M) :
    cov.derivRicciTensor x = 0 := by
  rw [cov.derivRicciTensor_def]
  exact PseudoRiemannian.Conformal.derivBilinearTensor_eq_zero_of_eq_mul
    hcov c (fun y u v ↦ by simp [hc y]) x

/-- On an Einstein space `(g, cov)` with `g`-compatible `cov`, `derivSchoutenTensor = 0`. -/
theorem IsMetricCompatible.derivSchoutenTensor_eq_zero_of_isEinsteinWith {c : ℝ}
    (hcov : g.IsMetricCompatible cov) (hc : g.IsEinsteinWith cov c) (x : M) :
    g.derivSchoutenTensor cov x = 0 := by
  rw [derivSchoutenTensor_def]
  by_cases hdim : 3 ≤ Module.finrank ℝ E
  · exact PseudoRiemannian.Conformal.derivBilinearTensor_eq_zero_of_eq_mul hcov
      (c / (2 * ((Module.finrank ℝ E : ℝ) - 1)))
      (fun y u v ↦ by simp [schoutenTensor_eq_of_isEinsteinWith hc hdim y]) x
  · refine PseudoRiemannian.Conformal.derivBilinearTensor_eq_zero_of_eq_mul hcov 0
      (fun y u v ↦ ?_) x
    rw [zero_mul]
    rcases (show Module.finrank ℝ E ≤ 2 by omega).lt_or_eq with h1 | h2
    · simp [g.schoutenTensor_eq_zero_of_curvatureTensor_eq_zero cov y
        (cov.curvatureTensor_eq_zero_of_finrank_le_one y
          (by rw [TauCeti.finrank_tangentSpace]; omega))]
    · simp [schoutenTensor_apply, TauCeti.finrank_tangentSpace, h2]

/-- On an Einstein space `(g, cov)` with `g`-compatible `cov`, `cottonTensor = 0`. -/
theorem IsMetricCompatible.cottonTensor_eq_zero_of_isEinsteinWith {c : ℝ}
    (hcov : g.IsMetricCompatible cov) (hc : g.IsEinsteinWith cov c) (x : M) :
    g.cottonTensor cov x = 0 := by
  ext u v w; simp [hcov.derivSchoutenTensor_eq_zero_of_isEinsteinWith hc x]

end EinsteinTheorems

/-- On a nonempty preconnected manifold of dimension `n ≠ 2`, `g.IsEinstein` holds iff the Ricci
tensor of `g.leviCivitaConnection` is pointwise proportional to `g` for some function `a : M → ℝ`.
-/
theorem isEinstein_iff_exists_fun (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    [PreconnectedSpace M] [Nonempty M] (hdim : Module.finrank ℝ E ≠ 2) :
    g.IsEinstein ↔
      ∃ a : M → ℝ, ∀ y, g.leviCivitaConnection.ricciTensor y = a y • (g y).toBilinForm := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun _ ↦ c, hc⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  let x₀ : M := Classical.arbitrary M
  refine ⟨a x₀, fun y ↦ ?_⟩
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  rw [ha y, hlc.isMetricCompatible.eq_of_ricciTensor_eq_smul hlc.torsion hdim ha y x₀]

/-- Every Einstein pseudo-Riemannian manifold has identically vanishing Cotton tensor. -/
theorem IsEinstein.cottonTensor_eq_zero {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : g.IsEinstein) (x : M) :
    g.cottonTensor g.leviCivitaConnection x = 0 := by
  obtain ⟨c, hc⟩ := hg
  exact g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.cottonTensor_eq_zero_of_isEinsteinWith hc x

end ManifoldSetup

/-! ### 5. Non-Vacuity Benchmarks on 3D Minkowski Space -/

section MinkowskiEinsteinWitnesses

open TauCeti.Manifold

private lemma isLeviCivitaConnection_minkowskiMetric3_flat :
    minkowskiMetric3.IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))) :=
  ⟨isMetricCompatible_iff_derivBilinearTensor_eq_zero.2
    ((isParallelBilin_iff_derivBilinearTensor_eq_zero _ _).1
      minkowskiMetric3_parallelBilin_witnesses.1),
    torsion_leviCivitaConnection_eq_zero _⟩

/-- Flat 3D Minkowski space (signature `(2, 1)`) is Einstein with Einstein constant `0` under its
intrinsic `ContMDiffNondegenerateMetric.leviCivitaConnection`. -/
theorem isEinsteinWith_minkowskiMetric3 :
    minkowskiMetric3.IsEinsteinWith minkowskiMetric3.leviCivitaConnection 0 := fun x ↦ by
  rw [zero_smul, minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_eq
    isLeviCivitaConnection_minkowskiMetric3_flat x]
  exact CovariantDerivative.ricciTensor_eq_zero_of_curvatureTensor_eq_zero _ x
    (curvatureTensor_leviCivitaConnection_model_space x)

/-- Flat 3D Minkowski space (signature `(2, 1)`) is an Einstein pseudo-Riemannian manifold. -/
theorem isEinstein_minkowskiMetric3 : minkowskiMetric3.IsEinstein :=
  isEinsteinWith_minkowskiMetric3.isEinstein

/-- Negative witness on 3D Minkowski space: `minkowskiMetric3` is not Einstein with constant `1`.
-/
theorem not_isEinsteinWith_minkowskiMetric3_one :
    ¬ minkowskiMetric3.IsEinsteinWith minkowskiMetric3.leviCivitaConnection 1 := fun h1 ↦ by
  have h0 := scalarCurvature_eq_of_isEinsteinWith isEinsteinWith_minkowskiMetric3 0
  have h3 := scalarCurvature_eq_of_isEinsteinWith h1 0
  rw [h0] at h3; norm_num [finrank_euclideanSpace] at h3

end MinkowskiEinsteinWitnesses

end TauCeti.Manifold.ContMDiffNondegenerateMetric
