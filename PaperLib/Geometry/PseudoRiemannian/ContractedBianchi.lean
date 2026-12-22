/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Endomorphism
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Pseudo-Riemannian Contracted Second Bianchi Identity and Raychaudhuri Divergence Formula

Differentiated curvature symmetries, the twice-contracted second Bianchi identity
`2 div_g Ric = dR`, constant-scalar-curvature Ricci contractions for gradient Einstein and
`η`-Ricci solitons, the metric-free torsion-free Raychaudhuri / Bochner vector-divergence formula,
and a `4`-dimensional Minkowski radial Euler witness on smooth pseudo-Riemannian manifolds without
`[RiemannianBundle]`.

## Main declarations

- `CovariantDerivative.trace_hom_eq_mvfderiv_trace`: covariant differentiation on `Hom(TM, TM)`
  commutes with the fibrewise linear trace for any smooth endomorphism section.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.apply_derivCurvatureTensor`,
  `IsMetricCompatible.apply_derivCurvatureTensor_eq_neg`,
  `IsMetricCompatible.apply_derivCurvatureTensor_swap_pairs`,
  `IsMetricCompatible.derivRicciTensor_comm`,
  `IsMetricCompatible.sum_apply_derivCurvatureTensor_dualBasis_eq_sub`,
  `IsMetricCompatible.sum_derivRicciTensor_dualBasis_eq_mvfderiv_scalarCurvature`,
  `ContMDiffNondegenerateMetric.derivRicciTensor_comm`,
  `ContMDiffNondegenerateMetric.apply_derivCurvatureTensor_swap_pairs`:
  indefinite differentiated curvature skew-adjointness, pair interchange, Ricci-derivative symmetry,
  dual-basis divergence of the lowered curvature tensor, and metric-trace derivative of `Ric`.
- `IsMetricCompatible.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature`,
  `ContMDiffNondegenerateMetric.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature`,
  `ContMDiffNondegenerateMetric.trace_hom_sub_swap_ricciOpCLM`,
  `ContMDiffNondegenerateMetric.trace_hom_sub_swap_ricciOpCLM_eq_zero_of_const_scalarCurvature`,
  `ContMDiffNondegenerateMetric.ricciTensor_lorentzGrad_eq_zero_of_isGradientEinsteinSoliton`,
  `ricciTensor_lorentzGrad_of_isGradientEtaRicciSoliton_const_scalarCurvature`:
  pseudo-Riemannian twice-contracted second Bianchi identity, Ricci-operator trace commutator, and
  constant-scalar-curvature soliton consequences.
- `TauCeti.Manifold.covariantDerivative_self_sub_hom_apply`,
  `TauCeti.Manifold.divVec_covariantDerivative_self_sub_mvfderiv_divVec`:
  torsion-free tidal endomorphism identity and Raychaudhuri / Bochner vector-divergence formula.
- `TauCeti.Manifold.minkowskiEulerVec`, `contMDiff_minkowskiEulerVec`,
  `leviCivitaConnection_minkowskiEulerVec`, `leviCivitaConnection_minkowskiEulerVec_self`,
  `divVec_minkowskiEulerVec`, `divVec_covariantDerivative_self_minkowskiEulerVec`,
  `mvfderiv_divVec_minkowskiEulerVec`, `ricciTensor_minkowskiEulerVec`,
  `trace_sq_leviCivitaConnection_minkowskiEulerVec`,
  `divVec_covariantDerivative_self_sub_mvfderiv_divVec_minkowskiEulerVec`:
  `4`-dimensional Minkowski radial Euler vector-field witness realizing `4 - 0 = 0 + 4`.

## References

* Krishnendu De, Young Jin Suh, Uday Chand De, *Characterizations of Perfect fluid spacetimes
  obeying $f(\mathcal{R})$-gravity equipped with different gradient solitons*, arXiv:2202.03254
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Endomorphism Trace Commutation -/

namespace CovariantDerivative

section EndomorphismTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Trace commutation for smooth tangent endomorphisms**: for any connection `cov` on `TM` and any
`C^∞` section `A` of `Hom(TM, TM)`, `tr((∇_v A)_x) = d(y ↦ tr(A_y))_x(v)`. -/
theorem trace_hom_eq_mvfderiv_trace
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (A y)))
    (x : M) (v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (cov.hom cov A x v).toLinearMap =
      mvfderiv I (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y).toLinearMap) x v := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact (cov.mvfderiv_trace_eq_trace_hom ((hA x).mdifferentiableAt (by simp)) v).symm

end EndomorphismTrace

end CovariantDerivative

/-! ### 2. Indefinite Differentiated Curvature Symmetries and Twice-Contracted Second Bianchi -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section DifferentiatedSymmetries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem trace_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (L : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) L =
      ∑ i, g x (L ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i)) (b i) := by
  rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x) L,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
  rfl

private theorem trace_eq_sum_dualBasis_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (L : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) L =
      ∑ i, g x (L (b i)) ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) := by
  rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x) L,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b]
  rfl

variable [T2Space M]

private theorem contMDiff_ricciOp_toCLM
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (g.ricciOp cov x).toContinuousLinearMap) := by
  let Q : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x :=
    fun x ↦ (g.ricciOp cov x).toContinuousLinearMap
  refine (TauCeti.Manifold.contMDiff_hom_iff Q).2 fun σ hσ ↦ ?_
  have hcovec : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x
        ((cov.ricciTensor x).toContinuousBilinearMap (σ x))) := by
    refine (TauCeti.Manifold.contMDiff_hom_iff (W := Bundle.Trivial M ℝ)
      (fun x ↦ (cov.ricciTensor x).toContinuousBilinearMap (σ x))).2 fun τ hτ ↦
      fun x ↦ contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_id, ?_⟩
    simpa [Trivial.eq_trivialization] using cov.contMDiffAt_ricciTensor_apply (hσ x) (hτ x)
  refine (g.contMDiff_sharp le_rfl hcovec).congr fun x ↦ ?_
  apply congrArg (TotalSpace.mk' E x)
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun v ↦ ?_
  change g x (Q x (σ x) - g.sharp x ((cov.ricciTensor x).toContinuousBilinearMap (σ x))) v = 0
  rw [map_sub, sub_apply, g.apply_sharp_apply]
  change g x (g.ricciOp cov x (σ x)) v -
      (cov.ricciTensor x).toContinuousBilinearMap (σ x) v = 0
  rw [LinearMap.toContinuousBilinearMap_apply, g.apply_ricciOp_apply, sub_self]

section MetricCompatible

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- **Metric-lowered covariant curvature derivative** on smooth vector fields: pairing
`(∇_z R)(U_x, V_x) W_x` with `S_x` under `g` equals the directional derivative of
`g(R(U, V)W, S)` minus the four connection correction terms. -/
theorem IsMetricCompatible.apply_derivCurvatureTensor
    (hcov : g.IsMetricCompatible cov)
    (covT : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) (z : TangentSpace I x) {U V W S : Π y : M, TangentSpace I y}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hW : CMDiff ∞ (T% W)) (hS : CMDiff ∞ (T% S)) :
    g x (cov.derivCurvatureTensor covT x z (U x) (V x) (W x)) (S x) =
      mvfderiv I (fun y ↦ g y (cov.curvatureTensor y (U y) (V y) (W y)) (S y)) x z -
        g x (cov.curvatureTensor x (covT U x z) (V x) (W x)) (S x) -
        g x (cov.curvatureTensor x (U x) (covT V x z) (W x)) (S x) -
        g x (cov.curvatureTensor x (U x) (V x) (cov W x z)) (S x) -
        g x (cov.curvatureTensor x (U x) (V x) (W x)) (cov S x z) := by
  have hfun : (fun y ↦ g y (cov.curvatureTensor y (U y) (V y) (W y)) (S y)) =
      fun y ↦ g y (cov.curvatureOperator U V W y) (S y) :=
    funext fun y ↦ by rw [cov.curvatureTensor_apply y hU hV hW]
  have hd : mvfderiv I (fun y ↦ g y (cov.curvatureOperator U V W y) (S y)) x z =
      g x (cov (cov.curvatureOperator U V W) x z) (S x) +
        g x (cov.curvatureOperator U V W x) (cov S x z) :=
    hcov.mvfderiv_eq
      ((cov.contMDiff_curvatureOperator hU hV hW).mdifferentiableAt (by simp))
      (hS.mdifferentiableAt (by simp)) z
  rw [cov.derivCurvatureTensor_apply covT x z hU hV hW, hfun, hd,
    ← cov.curvatureTensor_apply x hU hV hW]
  simp only [map_sub, sub_apply]
  ring

/-- **Last-pair skew-adjointness of `derivCurvatureTensor`** with respect to a nondegenerate
metric `g` for any smooth connection `cov` compatible with `g` and arbitrary auxiliary tangent
connection `covT`. -/
theorem IsMetricCompatible.apply_derivCurvatureTensor_eq_neg
    (hcov : g.IsMetricCompatible cov)
    (covT : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) (z u v w s : TangentSpace I x) :
    g x (cov.derivCurvatureTensor covT x z u v w) s =
      -g x w (cov.derivCurvatureTensor covT x z u v s) := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨S, hS, rfl⟩ := exists_contMDiff_section_eq I E ∞ s
  have hfun : (fun y ↦ g y (cov.curvatureTensor y (U y) (V y) (W y)) (S y)) =
      -fun y ↦ g y (cov.curvatureTensor y (U y) (V y) (S y)) (W y) :=
    funext fun y ↦ by
      simp only [Pi.neg_apply, hcov.apply_curvatureTensor_eq_neg y, g.apply_comm y (W y)]
  rw [hcov.apply_derivCurvatureTensor covT x z hU hV hW hS,
    g.apply_comm x (W x), hcov.apply_derivCurvatureTensor covT x z hU hV hS hW,
    hfun, mvfderiv_neg, neg_apply]
  have h₁ := hcov.apply_curvatureTensor_eq_neg x (covT U x z) (V x) (W x) (S x)
  have h₂ := hcov.apply_curvatureTensor_eq_neg x (U x) (covT V x z) (W x) (S x)
  have h₃ := hcov.apply_curvatureTensor_eq_neg x (U x) (V x) (cov W x z) (S x)
  have h₄ := hcov.apply_curvatureTensor_eq_neg x (U x) (V x) (W x) (cov S x z)
  rw [g.apply_comm x (W x)] at h₁ h₂ h₄
  rw [g.apply_comm x (cov W x z)] at h₃
  linarith

/-- **Indefinite pair-interchange symmetry for `derivCurvatureTensor`**: for a smooth torsion-free
connection `cov` compatible with `g`,
`g_x((∇_z R)(u, v) w, s) = g_x((∇_z R)(w, s) u, v)`. -/
theorem IsMetricCompatible.apply_derivCurvatureTensor_swap_pairs
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (z u v w s : TangentSpace I x) :
    g x (cov.derivCurvatureTensor cov x z u v w) s =
      g x (cov.derivCurvatureTensor cov x z w s u) v := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨S, hS, rfl⟩ := exists_contMDiff_section_eq I E ∞ s
  have hfun : (fun y ↦ g y (cov.curvatureTensor y (U y) (V y) (W y)) (S y)) =
      fun y ↦ g y (cov.curvatureTensor y (W y) (S y) (U y)) (V y) :=
    funext fun y ↦ hcov.apply_curvatureTensor_swap_pairs ht y _ _ _ _
  rw [hcov.apply_derivCurvatureTensor cov x z hU hV hW hS,
    hcov.apply_derivCurvatureTensor cov x z hW hS hU hV, hfun,
    hcov.apply_curvatureTensor_swap_pairs ht x (cov U x z),
    hcov.apply_curvatureTensor_swap_pairs ht x (U x) (cov V x z),
    hcov.apply_curvatureTensor_swap_pairs ht x (U x) (V x) (cov W x z),
    hcov.apply_curvatureTensor_swap_pairs ht x (U x) (V x) (W x) (cov S x z)]
  ring

/-- **Symmetry of `derivRicciTensor`** in its two Ricci arguments for a smooth torsion-free
connection `cov` compatible with `g`. -/
theorem IsMetricCompatible.derivRicciTensor_comm
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (u v : TangentSpace I x) :
    cov.derivRicciTensor x u v = cov.derivRicciTensor x v u := by
  rw [cov.derivRicciTensor_def]
  exact cov.derivBilinearTensor_apply_comm
    (fun y a b ↦ hcov.ricciTensor_comm ht y a b) u v

/-- **Dual-basis divergence of the lowered curvature tensor**: for a smooth torsion-free connection
`cov` compatible with `g` and any basis `b` of `T_x M` with `g_x`-dual basis `d`,
`∑ i, g_x((∇_{d_i} R)(b_i, u) v, w) = (∇_w Ric)(u, v) - (∇_v Ric)(u, w)`. -/
theorem IsMetricCompatible.sum_apply_derivCurvatureTensor_dualBasis_eq_sub
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    (u v w : TangentSpace I x) :
    ∑ i, g x (cov.derivCurvatureTensor cov x
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b i) u v) w =
      cov.derivRicciTensor x u v w - cov.derivRicciTensor x u w v := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hterm (i : ι) :
      g x (cov.derivCurvatureTensor cov x (d i) (b i) u v) w =
        -g x (cov.derivCurvatureTensor cov x (d i) v w u) (b i) := by
    rw [hcov.apply_derivCurvatureTensor_swap_pairs ht x (d i) (b i) u v w,
      hcov.apply_derivCurvatureTensor_eq_neg cov x (d i) v w (b i) u,
      g.apply_comm x (b i)]
  have hbianchi :
      ∑ i, g x (cov.derivCurvatureTensor cov x (d i) v w u) (b i) =
        cov.derivRicciTensor x w u v - cov.derivRicciTensor x v u w := by
    simpa only [trace_eq_sum_dualBasis g x b, LinearMap.flip_apply] using
      cov.trace_derivCurvatureTensor_eq_sub ht x v w u
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_neg_distrib, hbianchi,
    hcov.derivRicciTensor_comm ht x w u, hcov.derivRicciTensor_comm ht x v u]
  ring

/-- **Dual-basis trace of `derivRicciTensor` equals `dR`**: for any smooth connection `cov`
compatible with `g` and any basis `b` of `T_x M` with `g_x`-dual basis `d`,
`∑ i, (∇_v Ric)(b_i, d_i) = d(g.scalarCurvature cov)_x(v)`. -/
theorem IsMetricCompatible.sum_derivRicciTensor_dualBasis_eq_mvfderiv_scalarCurvature
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcov : g.IsMetricCompatible cov)
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    ∑ i, cov.derivRicciTensor x (b i)
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) v =
      mvfderiv I (g.scalarCurvature cov) x v := by
  let Q : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y :=
    fun y ↦ (g.ricciOp cov y).toContinuousLinearMap
  have hQsmooth := contMDiff_ricciOp_toCLM g cov
  have hQd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (Q y)) x :=
    (hQsmooth x).mdifferentiableAt (by simp)
  have hBQ : ∀ y u w,
      (cov.ricciTensor y).toContinuousBilinearMap u w = g y (Q y u) w := fun y u w ↦ by
    change (cov.ricciTensor y).toContinuousBilinearMap u w = g y (g.ricciOp cov y u) w
    rw [LinearMap.toContinuousBilinearMap_apply, g.apply_ricciOp_apply]
  have hsc : g.scalarCurvature cov =
      fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (Q y).toLinearMap :=
    funext fun y ↦ by rw [g.scalarCurvature_eq_trace_ricciOp]; rfl
  rw [hsc, ← cov.trace_hom_eq_mvfderiv_trace hQsmooth x v,
    trace_eq_sum_dualBasis_symm g x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cov.derivRicciTensor_def, hcov.derivBilinearTensor_eq_apply_hom hQd hBQ]
  rfl

/-- **Pseudo-Riemannian twice-contracted second Bianchi identity (`2 div_g Ric = dR`)** for any
smooth torsion-free connection `cov` compatible with `g`. -/
theorem IsMetricCompatible.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature
    (hcov : g.IsMetricCompatible cov) (ht : cov.torsion = 0)
    (x : M) (v : TangentSpace I x) :
    2 * g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v =
      mvfderiv I (g.scalarCurvature cov) x v := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hdiv : g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v =
      ∑ i, cov.derivRicciTensor x (b i) v (d i) := by
    rw [g.divBilin_eq_sum_dualBasis cov _ x b v, ← cov.derivRicciTensor_def]
  have h₁ :
      ∑ j, ∑ i, g x (cov.derivCurvatureTensor cov x (d i) (b i) (b j) (d j)) v =
        mvfderiv I (g.scalarCurvature cov) x v -
          g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v := by
    rw [Finset.sum_congr rfl fun j _ ↦
        hcov.sum_apply_derivCurvatureTensor_dualBasis_eq_sub ht x b (b j) (d j) v,
      Finset.sum_sub_distrib,
      hcov.sum_derivRicciTensor_dualBasis_eq_mvfderiv_scalarCurvature x b v, hdiv]
  have h₂ :
      ∑ j, ∑ i, g x (cov.derivCurvatureTensor cov x (d i) (b i) (b j) (d j)) v =
        g.divBilin cov (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x v := by
    have hswap (j i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        g x (cov.derivCurvatureTensor cov x (d i) (b i) (b j) (d j)) v =
          g x (cov.derivCurvatureTensor cov x (d i) (d j) v (b i)) (b j) :=
      hcov.apply_derivCurvatureTensor_swap_pairs ht x (d i) (b i) (b j) (d j) v
    have hric (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        ∑ j, g x (cov.derivCurvatureTensor cov x (d i) (d j) v (b i)) (b j) =
          cov.derivRicciTensor x (b i) v (d i) := by
      rw [hcov.derivRicciTensor_comm ht x (b i) v, cov.derivRicciTensor_eq_trace x v (b i) (d i),
        trace_eq_sum_dualBasis g x b]
      rfl
    simp_rw [hswap]
    rw [Finset.sum_comm]
    simp_rw [hric]
    exact hdiv.symm
  linarith

end MetricCompatible

section LeviCivitaBianchi

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- **Symmetry of `derivRicciTensor`** for the Levi-Civita connection of `g`. -/
theorem derivRicciTensor_comm (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.derivRicciTensor x u v =
      g.leviCivitaConnection.derivRicciTensor x v u :=
  g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.derivRicciTensor_comm
    g.isLeviCivitaConnection_leviCivitaConnection.torsion x u v

/-- **Indefinite pair-interchange symmetry for `derivCurvatureTensor`** of `g.leviCivitaConnection`:
`g_x((∇_z R)(u, v) w, s) = g_x((∇_z R)(w, s) u, v)`. -/
theorem apply_derivCurvatureTensor_swap_pairs (x : M) (z u v w s : TangentSpace I x) :
    g x (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection x z u v w) s =
      g x (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection x z w s u) v :=
  g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.apply_derivCurvatureTensor_swap_pairs
      g.isLeviCivitaConnection_leviCivitaConnection.torsion x z u v w s

/-- **Pseudo-Riemannian twice-contracted second Bianchi identity (`2 div_g Ric = dR`)** for the
Levi-Civita connection of `g`. -/
theorem two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature
    (x : M) (v : TangentSpace I x) :
    2 * g.divBilin g.leviCivitaConnection
        (fun y ↦ (g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap) x v =
      mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v :=
  g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature
      g.isLeviCivitaConnection_leviCivitaConnection.torsion x v

/-- **Ricci-operator trace-commutator formula**: for `Q = g.ricciOpCLM` and
`∇ = g.leviCivitaConnection`, `tr(w ↦ (∇_w Q)(v) - (∇_v Q)(w)) = -(1 / 2) * dR_x(v)`. -/
theorem trace_hom_sub_swap_ricciOpCLM (x : M) (v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x)
        ((g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x).toLinearMap₁₂.flip v -
          (g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v).toLinearMap) =
      -(1 / 2) * mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v := by
  let cov := g.leviCivitaConnection
  have hQd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (g.ricciOpCLM y)) x :=
    (g.contMDiff_ricciOpCLM x).mdifferentiableAt (by simp)
  have hBQ : ∀ y u w,
      (cov.ricciTensor y).toContinuousBilinearMap u w = g y (g.ricciOpCLM y u) w := fun y u w ↦ by
    rw [LinearMap.toContinuousBilinearMap_apply, g.apply_ricciOpCLM_apply]
  have hdiv := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    |>.divBilin_eq_trace_hom hQd hBQ g.apply_ricciOpCLM_comm v
  have htrQ : LinearMap.trace ℝ (TangentSpace I x)
      (cov.hom cov g.ricciOpCLM x v).toLinearMap =
      mvfderiv I (g.scalarCurvature cov) x v := by
    have hsc : (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (g.ricciOpCLM y).toLinearMap) =
        g.scalarCurvature cov := funext g.trace_ricciOpCLM
    rw [cov.trace_hom_eq_mvfderiv_trace g.contMDiff_ricciOpCLM x v, hsc]
  have hbianchi := g.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature x v
  rw [map_sub, ← hdiv, htrQ]
  linarith

/-- Under constant scalar curvature `R(y) = R₀`, the Ricci-operator trace difference
`tr(w ↦ (∇_w Q)(v) - (∇_v Q)(w))` vanishes identically. -/
theorem trace_hom_sub_swap_ricciOpCLM_eq_zero_of_const_scalarCurvature {R₀ : ℝ}
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (x : M) (v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x)
        ((g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x).toLinearMap₁₂.flip v -
          (g.leviCivitaConnection.hom g.leviCivitaConnection g.ricciOpCLM x v).toLinearMap) =
      0 := by
  have hconst : g.scalarCurvature g.leviCivitaConnection = fun _ : M ↦ R₀ := funext hR
  rw [g.trace_hom_sub_swap_ricciOpCLM x v, hconst, mvfderiv_const, zero_apply, mul_zero]

end LeviCivitaBianchi

section SolitonCorollaries

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- **Vanishing of `Ric(v, grad_g ψ)` for constant-scalar-curvature gradient Einstein solitons**:
if `(g, ψ, β₂)` is a gradient Einstein soliton with `R(y) = R₀` everywhere, then
`Ric_x(v, grad_g ψ(x)) = 0` for all `x` and `v`. -/
theorem ricciTensor_lorentzGrad_eq_zero_of_isGradientEinsteinSoliton {ψ : M → ℝ} {β₂ R₀ : ℝ}
    (hsol : g.IsGradientEinsteinSoliton ψ β₂)
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (x : M) (v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x v (lorentzGrad g ψ x) = 0 := by
  rw [ricciTensor_lorentzGrad_of_isGradientEinsteinSoliton hsol hR x v,
    g.trace_hom_sub_swap_ricciOpCLM_eq_zero_of_const_scalarCurvature hR x v, neg_zero]

/-- **Contracted Ricci identity for constant-scalar-curvature gradient `η`-Ricci solitons**:
when `R(y) = R₀` everywhere and `η_y(u) = g_y(u, ρ_y)` for a `C^∞` vector field `ρ`, the `∇Q`
trace term vanishes, leaving `Ric(v, grad_g ψ)` purely in terms of `ρ` and `∇ρ`. -/
theorem ricciTensor_lorentzGrad_of_isGradientEtaRicciSoliton_const_scalarCurvature
    {ψ : M → ℝ} {ρ : Π x : M, TangentSpace I x}
    {η : (x : M) → TangentSpace I x → ℝ} {β₁ β₂ R₀ : ℝ}
    (hsol : g.IsGradientEtaRicciSoliton ψ η β₁ β₂)
    (hη : ∀ (x : M) (u : TangentSpace I x), η x u = g x u (ρ x))
    (hρ : CMDiff ∞ (T% ρ))
    (hR : ∀ y : M, g.scalarCurvature g.leviCivitaConnection y = R₀)
    (x : M) (v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x v (lorentzGrad g ψ x) =
      β₁ * (2 * g x (ρ x) (g.leviCivitaConnection ρ x v) -
        g x v (g.leviCivitaConnection ρ x (ρ x)) -
        g x v (ρ x) * divVec g.leviCivitaConnection ρ x) := by
  rw [ricciTensor_lorentzGrad_of_isGradientEtaRicciSoliton hsol hη hρ x v,
    g.trace_hom_sub_swap_ricciOpCLM_eq_zero_of_const_scalarCurvature hR x v, neg_zero, zero_add]

end SolitonCorollaries

end DifferentiatedSymmetries

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 3. Torsion-Free Raychaudhuri / Bochner Vector-Divergence Formula and Minkowski Witness -/

namespace TauCeti.Manifold

section Raychaudhuri

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Torsion-free tidal / geodesic-deviation endomorphism identity**: for any smooth torsion-free
connection `cov` on `TM` and `C^∞` vector field `X`,
`∇_u(∇_X X)(x) - (∇_{X_x}(∇ X))(u) = R(u, X_x) X_x + (∇ X)_x((∇ X)_x u)`. -/
theorem covariantDerivative_self_sub_hom_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (ht : cov.torsion = 0)
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
    (x : M) (u : TangentSpace I x) :
    cov (fun y ↦ cov X y (X y)) x u - cov.hom cov (cov X) x (X x) u =
      cov.curvatureTensor x u (X x) (X x) + cov X x (cov X x u) := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  have hcovX : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (cov X y)) :=
    contMDiffOn_univ.mp (ContMDiffCovariantDerivative.contMDiff.contMDiff hX.contMDiffOn)
  have hUd : MDiffAt (T% U) x := (hU x).mdifferentiableAt (by simp)
  have hXd : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hhom := cov.hom_apply cov ((hcovX x).mdifferentiableAt (by simp)) hUd (X x)
  have htor := (torsion_eq_zero_iff cov).1 ht hUd hXd
  rw [cov.curvatureTensor_apply x hU hX hX, cov.curvatureOperator_apply, hhom, ← htor, map_sub]
  abel

/-- **Torsion-free Raychaudhuri / Bochner vector-divergence identity**: for any smooth torsion-free
connection `cov` on `TM` (requiring no metric) and any `C^∞` vector field `X`,
`div_∇(∇_X X)(x) - d(div_∇ X)_x(X_x) = Ric_x(X_x, X_x) + tr((∇ X)_x²)`. -/
theorem divVec_covariantDerivative_self_sub_mvfderiv_divVec
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] (ht : cov.torsion = 0)
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    divVec cov (fun y ↦ cov X y (X y)) x - mvfderiv I (divVec cov X) x (X x) =
      cov.ricciTensor x (X x) (X x) +
        LinearMap.trace ℝ (TangentSpace I x) ((cov X x).toLinearMap ^ 2) := by
  have hcovX : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (cov X y)) :=
    contMDiffOn_univ.mp (ContMDiffCovariantDerivative.contMDiff.contMDiff hX.contMDiffOn)
  have hdiv : divVec cov X =
      fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (cov X y).toLinearMap :=
    funext fun y ↦ divVec_def cov X y
  have hmap :
      (cov (fun y ↦ cov X y (X y)) x).toLinearMap -
          (cov.hom cov (cov X) x (X x)).toLinearMap =
        ((cov.curvatureTensor x).flip (X x)).flip (X x) + (cov X x).toLinearMap ^ 2 := by
    ext u
    simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.flip_apply, sq,
      mul_apply_eq_comp, ContinuousLinearMap.coe_coe] using
      covariantDerivative_self_sub_hom_apply cov ht hX x u
  rw [divVec_def, hdiv, ← cov.trace_hom_eq_mvfderiv_trace hcovX x (X x),
    ← map_sub, hmap, map_add, ← cov.ricciTensor_apply]

end Raychaudhuri

section MinkowskiEulerWitness

/-- The smooth radial **Euler vector field** `X(y) = y` on `4`-dimensional Minkowski space
`(EuclideanSpace ℝ (Fin 4), minkowskiMetric4)`. -/
def minkowskiEulerVec (y : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
  y

/-- Unfolding lemma for `minkowskiEulerVec`. -/
theorem minkowskiEulerVec_def (y : EuclideanSpace ℝ (Fin 4)) :
    minkowskiEulerVec y = y := by rfl

/-- Coordinate evaluation of `minkowskiEulerVec` in the model space `EuclideanSpace ℝ (Fin 4)`. -/
@[simp, grind =] theorem minkowskiEulerVec_apply (y : EuclideanSpace ℝ (Fin 4)) :
    NormedSpace.fromTangentSpace y (minkowskiEulerVec y) = y := by rfl

/-- `minkowskiEulerVec` is `C^∞` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem contMDiff_minkowskiEulerVec : CMDiff ∞ (T% minkowskiEulerVec) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_id

/-- The Levi-Civita covariant derivative of `minkowskiEulerVec` on `(ℝ⁴, minkowskiMetric4)` is the
identity endomorphism at every point `x`. -/
@[simp] theorem leviCivitaConnection_minkowskiEulerVec (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiMetric4.leviCivitaConnection minkowskiEulerVec x =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) := by
  have hdiff : DifferentiableAt ℝ
      (minkowskiEulerVec : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) x :=
    differentiableAt_id
  have hmdiff : MDiffAt (T% minkowskiEulerVec) x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hdiff
  ext u
  rw [minkowskiMetric4_def, leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hmdiff u]
  let φ := tangentSpaceCastModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) x
  refine φ.injective ?_
  have hf := leviCivitaConnection_eq_fderiv_model_space (x := x) hdiff (φ u)
  have hd : HasFDerivAt
      (minkowskiEulerVec : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) x := hasFDerivAt_id x
  rw [ContinuousLinearEquiv.symm_apply_apply] at hf
  rw [hf, ContinuousLinearMap.id_apply]
  exact congrArg (fun L ↦ L (φ u)) hd.fderiv

/-- Self-acceleration `(∇_X X)(x) = X(x)` for the radial Euler vector field on `minkowskiMetric4`.
-/
theorem leviCivitaConnection_minkowskiEulerVec_self (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiMetric4.leviCivitaConnection minkowskiEulerVec x (minkowskiEulerVec x) =
      minkowskiEulerVec x := by
  rw [leviCivitaConnection_minkowskiEulerVec, ContinuousLinearMap.id_apply]

/-- The divergence of `minkowskiEulerVec` on `4`-dimensional Minkowski space equals `4` everywhere.
-/
@[simp] theorem divVec_minkowskiEulerVec (x : EuclideanSpace ℝ (Fin 4)) :
    divVec minkowskiMetric4.leviCivitaConnection minkowskiEulerVec x = 4 := by
  rw [divVec_def, leviCivitaConnection_minkowskiEulerVec, ContinuousLinearMap.coe_id,
    LinearMap.trace_id,
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).toLinearEquiv.finrank_eq,
    finrank_euclideanSpace, Fintype.card_fin]
  norm_num

/-- The divergence of `∇_X X` for `X = minkowskiEulerVec` on `minkowskiMetric4` equals `4`. -/
theorem divVec_covariantDerivative_self_minkowskiEulerVec (x : EuclideanSpace ℝ (Fin 4)) :
    divVec minkowskiMetric4.leviCivitaConnection
      (fun y ↦ minkowskiMetric4.leviCivitaConnection minkowskiEulerVec y (minkowskiEulerVec y)) x =
      4 := by
  simp only [leviCivitaConnection_minkowskiEulerVec_self, divVec_minkowskiEulerVec]

/-- Because `divVec ... minkowskiEulerVec = 4` is constant, its directional derivative along
`minkowskiEulerVec` vanishes. -/
theorem mvfderiv_divVec_minkowskiEulerVec (x : EuclideanSpace ℝ (Fin 4)) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (divVec minkowskiMetric4.leviCivitaConnection minkowskiEulerVec) x (minkowskiEulerVec x) =
      0 := by
  have hconst : divVec minkowskiMetric4.leviCivitaConnection minkowskiEulerVec = fun _ ↦ (4 : ℝ) :=
    funext divVec_minkowskiEulerVec
  rw [hconst, mvfderiv_const, zero_apply]

/-- Flatness of `minkowskiMetric4` gives `Ric(X_x, X_x) = 0` for `X = minkowskiEulerVec`. -/
theorem ricciTensor_minkowskiEulerVec (x : EuclideanSpace ℝ (Fin 4)) :
    minkowskiMetric4.leviCivitaConnection.ricciTensor x
      (minkowskiEulerVec x) (minkowskiEulerVec x) = 0 := by
  rw [minkowskiMetric4_def, ricciTensor_constNondegenerateMetric]
  rfl

/-- The squared covariant-derivative endomorphism `(∇ X)_x²` of `minkowskiEulerVec` has trace `4`.
-/
theorem trace_sq_leviCivitaConnection_minkowskiEulerVec (x : EuclideanSpace ℝ (Fin 4)) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)
      ((minkowskiMetric4.leviCivitaConnection minkowskiEulerVec x).toLinearMap ^ 2) = 4 := by
  have hid : (LinearMap.id :
      Module.End ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)) ^ 2 = LinearMap.id := by
    ext u
    simp [sq]
  rw [leviCivitaConnection_minkowskiEulerVec, ContinuousLinearMap.coe_id, hid, LinearMap.trace_id,
    (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x).toLinearEquiv.finrank_eq,
    finrank_euclideanSpace, Fintype.card_fin]
  norm_num

/-- **Domain-authentic `minkowskiMetric4` witness for the Raychaudhuri vector-divergence formula**:
for `X = minkowskiEulerVec`, every term evaluates nontrivial geometric data (`div(∇_X X) = 4`,
`d(div X)(X) = 0`, `Ric(X, X) = 0`, `tr((∇X)²) = 4`) and realizes
`divVec_covariantDerivative_self_sub_mvfderiv_divVec` as `4 - 0 = 0 + 4`. -/
theorem divVec_covariantDerivative_self_sub_mvfderiv_divVec_minkowskiEulerVec
    (x : EuclideanSpace ℝ (Fin 4)) :
    divVec minkowskiMetric4.leviCivitaConnection
        (fun y ↦ minkowskiMetric4.leviCivitaConnection minkowskiEulerVec y (minkowskiEulerVec y))
        x -
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (divVec minkowskiMetric4.leviCivitaConnection minkowskiEulerVec) x (minkowskiEulerVec x) =
      minkowskiMetric4.leviCivitaConnection.ricciTensor x
        (minkowskiEulerVec x) (minkowskiEulerVec x) +
      LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)
        ((minkowskiMetric4.leviCivitaConnection minkowskiEulerVec x).toLinearMap ^ 2) ∧
    divVec minkowskiMetric4.leviCivitaConnection
        (fun y ↦ minkowskiMetric4.leviCivitaConnection minkowskiEulerVec y (minkowskiEulerVec y))
        x = 4 ∧
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (divVec minkowskiMetric4.leviCivitaConnection minkowskiEulerVec) x (minkowskiEulerVec x) =
      0 ∧
    minkowskiMetric4.leviCivitaConnection.ricciTensor x
        (minkowskiEulerVec x) (minkowskiEulerVec x) = 0 ∧
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x)
        ((minkowskiMetric4.leviCivitaConnection minkowskiEulerVec x).toLinearMap ^ 2) = 4 :=
  ⟨divVec_covariantDerivative_self_sub_mvfderiv_divVec minkowskiMetric4.leviCivitaConnection
      minkowskiMetric4.isLeviCivitaConnection_leviCivitaConnection.torsion
      contMDiff_minkowskiEulerVec x,
    divVec_covariantDerivative_self_minkowskiEulerVec x,
    mvfderiv_divVec_minkowskiEulerVec x,
    ricciTensor_minkowskiEulerVec x,
    trace_sq_leviCivitaConnection_minkowskiEulerVec x⟩

end MinkowskiEulerWitness

end TauCeti.Manifold

end
