module

public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureVariation
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Bounds
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.OperatorTrace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.RicciBounds
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Trace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature Evolution Equations Along Hamilton's Ricci Flow

Building on `CurvatureVariation.lean` (re-exported via `public import`) and `TensorLaplacian.lean`,
this module establishes the first variation formulas for Ricci and scalar curvature, Hamilton's
Ricci flow evolution PDEs in arbitrary dimension and dimension `3`, and scalar curvature
preservation / Riccati blow-up bounds on compact boundaryless manifolds:

1. **First variations for general smooth metric families (`∂_t g = h`)**:
   * **Lichnerowicz first variation of Ricci curvature** (`hasDerivAt_ricciTensor_family`).
   * **First variation of scalar curvature** (`hasDerivAt_scalarCurvature_family`):
     `∂_t Scal = -Δ (tr_g h) + ∑_{i, j} (∇² h)(b_i, b_j)(b_i, b_j) - ⟪Ric, h⟫`.
2. **Covariant derivative of twice-contracted Bianchi & dimension-3 Weyl reduction**:
   * `sum_secondCovariantDerivative_ricciTensorCLM`:
     `∑_i (∇² Ric)(v, b_i)(w, b_i) = (1 / 2) Hess(Scal)(v, w)`.
   * `ricciReaction_dim_three`: Weyl-vanishing algebraic reduction of the Ricci reaction term in
     dimension `3`.
3. **Ricci flow evolution PDEs (`∂_t g = -2 Ric`)**:
   * General-dimension Ricci evolution (`IsSmoothRicciFlowOn.hasDerivAt_ricciTensor`).
   * Hamilton's 3D Ricci evolution (`IsSmoothRicciFlowOn.hasDerivAt_ricciTensor_dim_three`).
   * Scalar curvature evolution (`IsSmoothRicciFlowOn.hasDerivAt_scalarCurvature`):
     `∂_t Scal = Δ Scal + 2 |Ric|²`.
4. **Scalar curvature preservation & Riccati blow-up lower bounds**:
   * `IsSmoothRicciFlowOn.scalarCurvature_ge_riccati`, `scalarCurvature_ge_of_nonneg`, and
     `scalarCurvature_pos_preserved`.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Lichnerowicz First Variation of Ricci & First Variation of Scalar Curvature -/

section RicciScalarVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Lichnerowicz first variation of the Ricci tensor** for a smooth 1-parameter family of
Riemannian metrics `g` with `g t` matching the installed `RiemannianBundle` and `∂_t g = h`:
`2 (∂_t Ric)(v, w) = -(Δ h)(v, w) - Hess(tr_g h)(v, w)`
`  + ∑_i ((∇² h)(v, e_i)(w, e_i) + (∇² h)(w, e_i)(v, e_i))`
`  + ∑_j (Ric(v, e_j) h(w, e_j) + Ric(w, e_j) h(v, e_j))`
`  - 2 ∑_{i, j} Rm(e_i, v, w, e_j) h(e_i, e_j)`. -/
theorem hasDerivAt_ricciTensor_family {ι : Type*} [Fintype ι]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hderiv : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    HasDerivAt
      (fun r ↦
        let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
        (g r).toNondegenerateMetric.leviCivitaConnection.ricciTensor x v w)
      (-(1 / 2 : ℝ) * bilinTensorLaplacian I M h x v w -
        (1 / 2 : ℝ) * hessian I
          (fun y ↦
            LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x v w +
        (1 / 2 : ℝ) * ∑ i, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) h x v (b i) w (b i) +
        (1 / 2 : ℝ) * ∑ i, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) h x w (b i) v (b i) +
        (1 / 2 : ℝ) * ∑ j,
          ((leviCivitaConnection I M).ricciTensor x v (b j) * h x w (b j) +
            (leviCivitaConnection I M).ricciTensor x w (b j) * h x v (b j)) -
        ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
          h x (b i) (b j)) t := by
  have hsymm (y : M) (a c : TangentSpace I y) : h y a c = h y c a :=
    (hderiv y a c).unique ((hderiv y c a).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by
        dsimp only
        rw [← (g r).toNondegenerateMetric_apply, (g r).toNondegenerateMetric.apply_comm,
          (g r).toNondegenerateMetric_apply]))
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hterm (i : ι) :
      HasDerivAt
        (fun r ↦
          let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
          inner ℝ (b i) ((g r).toNondegenerateMetric.leviCivitaConnection.curvatureTensor
            x (b i) (Y x) (Z x)))
        ((1 / 2 : ℝ) *
          ((bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
              (b i) (Y x) (Z x) (b i) +
            (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
              (b i) (Z x) (Y x) (b i) -
            (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
              (b i) (b i) (Y x) (Z x) -
            (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
              (Y x) (Z x) (b i) (b i))) t := by
    obtain ⟨Xi, hXi, hXix⟩ := exists_contMDiff_section_eq I E ∞ (b i)
    have hpal := hasDerivAt_curvatureTensor_family hU hg ht hgt hh hderiv hXi hY hZ x
    rw [hXix] at hpal
    have hinner := (innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt t hpal
    have hval :
        innerSL ℝ (b i)
          ((leviCivitaConnection I M (fun y ↦ connVariation h y (Y y) (Z y)) x (b i) -
              connVariation h x (leviCivitaConnection I M Y x (b i)) (Z x) -
              connVariation h x (Y x) (leviCivitaConnection I M Z x (b i))) -
            (leviCivitaConnection I M (fun y ↦ connVariation h y (Xi y) (Z y)) x (Y x) -
              connVariation h x (leviCivitaConnection I M Xi x (Y x)) (Z x) -
              connVariation h x (b i) (leviCivitaConnection I M Z x (Y x)))) =
        (1 / 2 : ℝ) *
          ((bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
              (b i) (Y x) (Z x) (b i) +
            (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
              (b i) (Z x) (Y x) (b i) -
            (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
              (b i) (b i) (Y x) (Z x) -
            (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
              (Y x) (Z x) (b i) (b i)) := by
      simp only [innerSL_apply_apply, inner_sub_right]
      simp_rw [real_inner_comm _ (b i)]
      have h1 := two_mul_inner_deriv_connVariation hh hY hZ x (b i) (b i)
      have h2 := two_mul_inner_deriv_connVariation hh hXi hZ x (Y x) (b i)
      rw [hXix] at h2
      simp only [inner_sub_left] at h1 h2
      have hsym_cancel := secondCovariantDerivative_bilinTensor_comm_args hsymm hh x
        (Y x) (b i) (Z x) (b i)
      linarith
    rw [← hval]
    exact hinner
  have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hcongr : (fun r ↦
      let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
      (g r).toNondegenerateMetric.leviCivitaConnection.ricciTensor x (Y x) (Z x)) =
      fun r ↦ ∑ i,
        let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
        inner ℝ (b i) ((g r).toNondegenerateMetric.leviCivitaConnection.curvatureTensor
          x (b i) (Y x) (Z x)) := by
    funext r
    let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
    exact CovariantDerivative.ricciTensor_eq_sum_inner _ x b (Y x) (Z x)
  rw [hcongr]
  have hricci_term (a c : TangentSpace I x) :
      ∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
          (b i) a c (b i) =
        ∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            a (b i) c (b i) +
          ∑ j, (leviCivitaConnection I M).ricciTensor x a (b j) * h x c (b j) -
          ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) a c (b j) *
            h x (b i) (b j) := by
    have hstep (i : ι) :
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (b i) a c (b i) =
          (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
              a (b i) c (b i) -
            h x ((leviCivitaConnection I M).curvatureTensor x (b i) a c) (b i) -
            h x c ((leviCivitaConnection I M).curvatureTensor x (b i) a (b i)) := by
      have hsw := secondCovariantDerivative_bilinTensor_sub_swap I M hh x (b i) a c (b i)
      linarith
    simp_rw [hstep, Finset.sum_sub_distrib]
    have hR1 : ∑ i, h x ((leviCivitaConnection I M).curvatureTensor x (b i) a c) (b i) =
        ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) a c (b j) *
          h x (b i) (b j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs =>
        rw [← b.sum_repr' ((leviCivitaConnection I M).curvatureTensor x (b i) a c)]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm _ (b j), hsymm x (b j) (b i),
        ← (leviCivitaConnection I M).riemannCurvatureTensor_apply]
    have hR2 : ∑ i, h x c ((leviCivitaConnection I M).curvatureTensor x (b i) a (b i)) =
        -∑ j, (leviCivitaConnection I M).ricciTensor x a (b j) * h x c (b j) := by
      have hterm2 (i : ι) :
          h x c ((leviCivitaConnection I M).curvatureTensor x (b i) a (b i)) =
            ∑ j, -((leviCivitaConnection I M).riemannCurvatureTensor x (b i) a (b j) (b i)) *
              h x c (b j) := by
        conv_lhs =>
          rw [← b.sum_repr' ((leviCivitaConnection I M).curvatureTensor x (b i) a (b i))]
        simp only [map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hanti := IsMetricCompatible.riemannCurvatureTensor_antisymm_last
          (leviCivitaConnection I M) (isMetricCompatible_leviCivitaConnection I)
          x (b i) a (b i) (b j)
        rw [real_inner_comm _ (b j),
          ← (leviCivitaConnection I M).riemannCurvatureTensor_apply, hanti]
      simp_rw [hterm2]
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(leviCivitaConnection I M).ricciTensor_eq_sum_riemannCurvatureTensor x b a (b j),
        Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hR1, hR2]
    ring
  have hRm_symm :
      ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) (Z x) (Y x) (b j) *
          h x (b i) (b j) =
        ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) (Y x) (Z x) (b j) *
          h x (b i) (b j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    have ht0 := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
    have hswap := IsMetricCompatible.riemannCurvatureTensor_swap_pairs
      (leviCivitaConnection I M) hmc ht0 x (b j) (Z x) (Y x) (b i)
    have ha1 := (leviCivitaConnection I M).riemannCurvatureTensor_antisymm_first x
      (Y x) (b i) (b j) (Z x)
    have ha2 := IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      (leviCivitaConnection I M) hmc x (b i) (Y x) (b j) (Z x)
    rw [hsymm x (b j) (b i)]
    have heq : (leviCivitaConnection I M).riemannCurvatureTensor x (b j) (Z x) (Y x) (b i) =
        (leviCivitaConnection I M).riemannCurvatureTensor x (b i) (Y x) (Z x) (b j) := by
      linarith
    rw [heq]
  have hlap : ∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
        (b i) (b i) (Y x) (Z x) = bilinTensorLaplacian I M h x (Y x) (Z x) := by
    rw [bilinTensorLaplacian_eq_sum I M h x b]
    simp only [FunLike.coe_sum, Finset.sum_apply]
  have hhess := hessian_bilinFormTrace_eq_sum_secondCovariantDerivative I M hh x b (Y x) (Z x)
  have hval :
      (∑ i, (1 / 2 : ℝ) *
        ((bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (b i) (Y x) (Z x) (b i) +
          (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (b i) (Z x) (Y x) (b i) -
          (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (b i) (b i) (Y x) (Z x) -
          (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (Y x) (Z x) (b i) (b i))) =
      (-(1 / 2 : ℝ) * bilinTensorLaplacian I M h x (Y x) (Z x) -
        (1 / 2 : ℝ) * hessian I
          (fun y ↦
            LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y)))
          x (Y x) (Z x) +
        (1 / 2 : ℝ) * ∑ i, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) h x (Y x) (b i) (Z x) (b i) +
        (1 / 2 : ℝ) * ∑ i, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) h x (Z x) (b i) (Y x) (b i) +
        (1 / 2 : ℝ) * ∑ j,
          ((leviCivitaConnection I M).ricciTensor x (Y x) (b j) * h x (Z x) (b j) +
            (leviCivitaConnection I M).ricciTensor x (Z x) (b j) * h x (Y x) (b j)) -
        ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) (Y x) (Z x) (b j) *
          h x (b i) (b j)) := by
    rw [← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hricci_term (Y x) (Z x), hricci_term (Z x) (Y x), hRm_symm, hlap, ← hhess]
    ring
  rw [← hval]
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp)

/-- **First variation of scalar curvature** for a smooth 1-parameter family of Riemannian metrics
`g` with `g t` matching the installed `RiemannianBundle` and `∂_t g = h`:
`∂_t Scal = -Δ (tr_g h) + ∑_{i, j} (∇² h)(b_i, b_j)(b_i, b_j) - ⟪Ric, h⟫`. -/
theorem hasDerivAt_scalarCurvature_family {ι : Type*} [Fintype ι]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2))
      (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    {h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hh : CMDiff ∞ (bilinTensorSection I M h))
    (hderiv : ∀ y (v w : TangentSpace I y), HasDerivAt (fun r ↦ (g r).inner y v w) (h y v w) t)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    HasDerivAt (fun r ↦ metricScalarCurvature (g r) x)
      (-laplaceBeltrami I
          (fun y ↦
            LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x +
        ∑ i, ∑ j, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) h x (b i) (b j) (b i) (b j) -
        bilinTensorInner I M (ricciTensorCLM I M x) (h x)) t := by
  have hsymm (y : M) (a c : TangentSpace I y) : h y a c = h y c a :=
    (hderiv y a c).unique ((hderiv y c a).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by
        dsimp only
        rw [← (g r).toNondegenerateMetric_apply, (g r).toNondegenerateMetric.apply_comm,
          (g r).toNondegenerateMetric_apply]))
  set G : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun r ↦ (g r).toNondegenerateMetric x
  set R : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun r ↦
    let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
    ((g r).toNondegenerateMetric.leviCivitaConnection.ricciTensor x).toContinuousBilinearMap
  have hG_deriv : HasDerivAt G (h x) t :=
    hasDerivAt_clm_apply₂.mpr fun a c ↦ (hderiv x a c).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ (g r).toNondegenerateMetric_apply x a c)
  have hR_deriv_pt (v w : TangentSpace I x) :
      HasDerivAt (fun r ↦ R r v w)
        (-(1 / 2 : ℝ) * bilinTensorLaplacian I M h x v w -
          (1 / 2 : ℝ) * hessian I
            (fun y ↦
              LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x v w +
          (1 / 2 : ℝ) * ∑ i, (bilinTensorConn I M).secondCovariantDerivative
            (leviCivitaConnection I M) h x v (b i) w (b i) +
          (1 / 2 : ℝ) * ∑ i, (bilinTensorConn I M).secondCovariantDerivative
            (leviCivitaConnection I M) h x w (b i) v (b i) +
          (1 / 2 : ℝ) * ∑ j,
            ((leviCivitaConnection I M).ricciTensor x v (b j) * h x w (b j) +
              (leviCivitaConnection I M).ricciTensor x w (b j) * h x v (b j)) -
          ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
            h x (b i) (b j)) t :=
    hasDerivAt_ricciTensor_family hU hg ht hgt hh hderiv x b v w
  have hR_diff : DifferentiableAt ℝ R t :=
    differentiableAt_clm_apply₂.mpr fun v w ↦ (hR_deriv_pt v w).differentiableAt
  have hterm (i : ι) :
      HasDerivAt
        (fun r ↦ inner ℝ (b i) (((g r).toNondegenerateMetric x).inverse (R r (b i))))
        (-(1 / 2 : ℝ) * bilinTensorLaplacian I M h x (b i) (b i) -
          (1 / 2 : ℝ) * hessian I
            (fun y ↦
              LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y)))
            x (b i) (b i) +
          ∑ j, (bilinTensorConn I M).secondCovariantDerivative
            (leviCivitaConnection I M) h x (b i) (b j) (b i) (b j) +
          ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) (b j) * h x (b i) (b j) -
          ∑ j, ∑ k, (leviCivitaConnection I M).riemannCurvatureTensor
              x (b j) (b i) (b i) (b k) * h x (b j) (b k) -
          ∑ j, ricciTensorCLM I M x (b i) (b j) * h x (b i) (b j)) t := by
    set u : ℝ → TangentSpace I x := fun r ↦ (G r).inverse (R r (b i))
    have hu_diff : DifferentiableAt ℝ u t :=
      (DifferentiableAt.clm_inverse_of_completeSpace hG_deriv.differentiableAt
        ((g t).toNondegenerateMetric.isStrong.isInvertible x)).clm_apply
        (hR_diff.clm_apply (differentiableAt_const (b i)))
    have hGu_eq (r : ℝ) : G r (u r) (b i) = R r (b i) (b i) := by
      have hinv :=
        ((g r).toNondegenerateMetric.isStrong.isInvertible x).self_apply_inverse (R r (b i))
      exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (b i)) hinv
    have h1 := (ContinuousLinearMap.apply ℝ ℝ (b i)).hasFDerivAt.comp_hasDerivAt t
      (hG_deriv.clm_apply hu_diff.hasDerivAt)
    have heq1 : deriv (fun r ↦ G r (u r) (b i)) t = h x (u t) (b i) + G t (deriv u t) (b i) := by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, add_apply] using h1.deriv
    have heq2 := ((hR_deriv_pt (b i) (b i)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ hGu_eq r)).deriv
    have heq_deriv := heq1.symm.trans heq2
    have hut : u t = ∑ j, ricciTensorCLM I M x (b i) (b j) • b j := by
      conv_lhs => rw [← b.sum_repr' (u t)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinv :=
        ((g t).toNondegenerateMetric.isStrong.isInvertible x).self_apply_inverse (R t (b i))
      have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (b j)) hinv
      have hgt_u : inner ℝ (b j) (u t) = G t (u t) (b j) := by
        rw [real_inner_comm _ (b j), ← hgt x (u t) (b j), ← (g t).toNondegenerateMetric_apply]
      rw [hgt_u, happ]
      change (let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g t)
        (g t).toNondegenerateMetric.leviCivitaConnection.ricciTensor x (b i) (b j)) • b j = _
      rw [ricciTensor_toNondegenerateMetric_eq_leviCivita (g t) hgt x (b i) (b j),
        ricciTensorCLM_apply]
    have hhu : h x (u t) (b i) = ∑ j, ricciTensorCLM I M x (b i) (b j) * h x (b i) (b j) := by
      rw [hut, map_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hsymm x (b j) (b i)]
    have hGt_du : G t (deriv u t) (b i) = inner ℝ (b i) (deriv u t) := by
      rw [real_inner_comm _ (b i), ← hgt x (deriv u t) (b i),
        ← (g t).toNondegenerateMetric_apply]
    have hinner_deriv :
        HasDerivAt (fun r ↦ inner ℝ (b i) (u r)) (inner ℝ (b i) (deriv u t)) t :=
      (innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt t hu_diff.hasDerivAt
    have h2sum :
        (1 / 2 : ℝ) * ∑ j,
            ((leviCivitaConnection I M).ricciTensor x (b i) (b j) * h x (b i) (b j) +
              (leviCivitaConnection I M).ricciTensor x (b i) (b j) * h x (b i) (b j)) =
          ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) (b j) * h x (b i) (b j) := by
      rw [Finset.sum_add_distrib]; ring
    have hval : inner ℝ (b i) (deriv u t) =
        -(1 / 2 : ℝ) * bilinTensorLaplacian I M h x (b i) (b i) -
          (1 / 2 : ℝ) * hessian I
            (fun y ↦
              LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y)))
            x (b i) (b i) +
          ∑ j, (bilinTensorConn I M).secondCovariantDerivative
            (leviCivitaConnection I M) h x (b i) (b j) (b i) (b j) +
          ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) (b j) * h x (b i) (b j) -
          ∑ j, ∑ k, (leviCivitaConnection I M).riemannCurvatureTensor
              x (b j) (b i) (b i) (b k) * h x (b j) (b k) -
          ∑ j, ricciTensorCLM I M x (b i) (b j) * h x (b i) (b j) := by
      rw [hhu, hGt_du, h2sum] at heq_deriv
      linarith
    rw [← hval]
    exact hinner_deriv
  have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hcongr : (fun r ↦ metricScalarCurvature (g r) x) =
      fun r ↦ ∑ i, inner ℝ (b i) (((g r).toNondegenerateMetric x).inverse (R r (b i))) := by
    funext r
    rw [metricScalarCurvature_eq_trace (g r) x, LinearMap.trace_eq_sum_inner _ b]
    rfl
  rw [hcongr]
  have hRm_cancel :
      ∑ i, ∑ j, ∑ k, (leviCivitaConnection I M).riemannCurvatureTensor
            x (b j) (b i) (b i) (b k) * h x (b j) (b k) =
        ∑ j, ∑ k, (leviCivitaConnection I M).ricciTensor x (b j) (b k) * h x (b j) (b k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul,
      (leviCivitaConnection I M).ricciTensor_eq_sum_riemannCurvatureTensor x b (b j) (b k)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    have h2 := (leviCivitaConnection I M).riemannCurvatureTensor_antisymm_first x
      (b j) (b i) (b i) (b k)
    have h3 := IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      (leviCivitaConnection I M) hmc x (b i) (b j) (b i) (b k)
    linarith
  have hlap_tr := sum_bilinTensorLaplacian_eq_laplaceBeltrami_trace I M hh x b
  have hhess_tr := laplaceBeltrami_eq_sum_hessian I
    (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x b
  have hinner_eq : bilinTensorInner I M (ricciTensorCLM I M x) (h x) =
      ∑ i, ∑ j, ricciTensorCLM I M x (b i) (b j) * h x (b i) (b j) :=
    bilinTensorInner_eq_sum I M b _ _
  have hval :
      (∑ i, (-(1 / 2 : ℝ) * bilinTensorLaplacian I M h x (b i) (b i) -
        (1 / 2 : ℝ) * hessian I
          (fun y ↦
            LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y)))
          x (b i) (b i) +
        ∑ j, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) h x (b i) (b j) (b i) (b j) +
        ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) (b j) * h x (b i) (b j) -
        ∑ j, ∑ k, (leviCivitaConnection I M).riemannCurvatureTensor x (b j) (b i) (b i) (b k) *
          h x (b j) (b k) -
        ∑ j, ricciTensorCLM I M x (b i) (b j) * h x (b i) (b j))) =
      (-laplaceBeltrami I
          (fun y ↦
            LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x +
        ∑ i, ∑ j, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) h x (b i) (b j) (b i) (b j) -
        bilinTensorInner I M (ricciTensorCLM I M x) (h x)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlap_tr, ← hhess_tr, hRm_cancel, hinner_eq]
    ring
  rw [← hval]
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp)

end RicciScalarVariation

/-! ### 2. Twice-Contracted Bianchi Derivative & Dimension-3 Weyl Reduction -/

section FixedMetricIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Covariant derivative of the twice-contracted second Bianchi identity**:
`∑_i (∇² Ric)(v, b_i)(w, b_i) = (1/2) Hess(Scal)(v, w)`. -/
theorem sum_secondCovariantDerivative_ricciTensorCLM {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    ∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
        (ricciTensorCLM I M) x v (b i) w (b i) =
      (1 / 2 : ℝ) * hessian I (leviCivitaConnection I M).scalarCurvature x v w := by
  let h := ricciTensorCLM I M
  have hh : CMDiff ∞ (bilinTensorSection I M h) := contMDiff_ricciTensorCLM I M
  have hdh := contMDiff_bilinTensorConn_section hh
  have hsymm (y : M) (a c : TangentSpace I y) : h y a c = h y c a := by
    simpa only [h, ricciTensorCLM_apply] using
      IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M)
        (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) y a c
  have hderiv_ric_eq (y : M) (a c d : TangentSpace I y) :
      bilinTensorConn I M h y d a c = (leviCivitaConnection I M).derivRicciTensor y a c d := by
    have h1 := bilinTensorConn_apply I M ((hh y).mdifferentiableAt (by simp))
      (mdifferentiableAt_extend I E a) (mdifferentiableAt_extend I E c) d
    have h2 := (leviCivitaConnection I M).derivRicciTensor_apply
      (mdifferentiableAt_extend I E a) (mdifferentiableAt_extend I E c) d
    simp only [extend_apply_self, h, ricciTensorCLM_apply] at h1 h2
    rw [h1, h2]
  obtain ⟨U, hU, hxU, u, hu_frame, hu_ortho⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hbianchi_ev : (fun y ↦ ∑ i, bilinTensorConn I M h y (u i y) (u i y) (Z y)) =ᶠ[𝓝 x]
      (1 / 2 : ℝ) •
        fun y ↦ mvfderiv I (leviCivitaConnection I M).scalarCurvature y (Z y) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    let by_ : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) :=
      OrthonormalBasis.mk (hu_ortho y hy)
        ((hu_ortho y hy).linearIndependent.span_eq_top_of_card_eq_finrank'
          (by simp only [Fintype.card_fin]; rfl)).ge
    have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    have h2 := hmc.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature
      (torsion_leviCivitaConnection_eq_zero I) y by_ (Z y)
    have hsum_eq : ∑ i, bilinTensorConn I M h y (u i y) (u i y) (Z y) =
        ∑ i, (leviCivitaConnection I M).derivRicciTensor y (by_ i) (Z y) (by_ i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbi : by_ i = u i y := by simp [by_, OrthonormalBasis.coe_mk]
      rw [hbi, hderiv_ric_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  let bx : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk (hu_ortho x hxU)
      ((hu_ortho x hxU).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by simp only [Fintype.card_fin]; rfl)).ge
  have hbx (i : Fin (finrank ℝ E)) : bx i = u i x := by simp [bx, OrthonormalBasis.coe_mk]
  have hterm_diff (i : Fin (finrank ℝ E)) :
      MDiffAt (fun y ↦ bilinTensorConn I M h y (u i y) (u i y) (Z y)) x := by
    have hu_i := hu_frame.contMDiffAt hU hxU i
    have hc := (((hdh x).clm_bundle_apply hu_i).clm_bundle_apply hu_i).clm_bundle_apply
      (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) (hZ x)
    exact (contMDiffAt_totalSpace_iff.mp hc).2.mdifferentiableAt (by simp)
  have hsum_deriv :
      mvfderiv I (fun y ↦ ∑ i, bilinTensorConn I M h y (u i y) (u i y) (Z y)) x (X x) =
        ∑ i, mvfderiv I (fun y ↦ bilinTensorConn I M h y (u i y) (u i y) (Z y)) x (X x) := by
    classical
    have hind : ∀ s : Finset (Fin (finrank ℝ E)),
        mvfderiv I (fun y ↦ ∑ i ∈ s, bilinTensorConn I M h y (u i y) (u i y) (Z y)) x (X x) =
          ∑ i ∈ s, mvfderiv I
            (fun y ↦ bilinTensorConn I M h y (u i y) (u i y) (Z y)) x (X x) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (X x))
          (mvfderiv_const (I := I) (c := (0 : ℝ)))
      | insert i s hi ih =>
        have hsd : MDiffAt
            (fun y ↦ ∑ j ∈ s, bilinTensorConn I M h y (u j y) (u j y) (Z y)) x := by
          clear hi ih
          induction s using Finset.induction_on with
          | empty => simpa using mdifferentiableAt_const (I := I) (I' := 𝓘(ℝ)) (c := (0 : ℝ))
          | insert j t hjt iht =>
            exact ((hterm_diff j).add iht).congr_of_eventuallyEq
              (Eventually.of_forall fun y ↦ by simp [Finset.sum_insert hjt])
        have hadd := mvfderiv_fun_add (hterm_diff i) hsd
        have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (X x)) hadd
        simp only [Finset.sum_insert hi, add_apply] at happ ⊢
        rw [happ, ih]
    exact hind Finset.univ
  have hterm_val (i : Fin (finrank ℝ E)) :
      mvfderiv I (fun y ↦ bilinTensorConn I M h y (u i y) (u i y) (Z y)) x (X x) =
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (X x) (u i x) (u i x) (Z x) +
          bilinTensorConn I M h x (leviCivitaConnection I M (u i) x (X x)) (u i x) (Z x) +
          bilinTensorConn I M h x (u i x) (leviCivitaConnection I M (u i) x (X x)) (Z x) +
          bilinTensorConn I M h x (u i x) (u i x) (leviCivitaConnection I M Z x (X x)) := by
    have hu_i : CMDiffAt ∞ (T% (u i)) x := hu_frame.contMDiffAt hU hxU i
    let β : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
      fun y ↦ bilinTensorConn I M h y (u i y)
    have hβ_at : MDiffAt (bilinTensorSection I M β) x :=
      ((hdh x).clm_bundle_apply hu_i).mdifferentiableAt (by simp)
    have h1 := bilinTensorConn_apply I M hβ_at (hu_i.mdifferentiableAt (by simp))
      ((hZ x).mdifferentiableAt (by simp)) (X x)
    obtain ⟨ρ, -, hρ_supp⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (hU.mem_nhds hxU)
    let Ui : Π y : M, TangentSpace I y := (ρ : M → ℝ) • u i
    have hUi_smooth : CMDiff ∞ (T% Ui) :=
      ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hρ_supp (hu_frame.contMDiffOn i)
    have hUi_eq : ∀ᶠ y in 𝓝 x, u i y = Ui y := by
      filter_upwards [ρ.eventuallyEq_one] with y hy
      change u i y = ρ y • u i y
      rw [show ρ y = 1 from hy, one_smul]
    have hβ_eq : ∀ᶠ y in 𝓝 x,
        bilinTensorConn I M h y (u i y) = bilinTensorConn I M h y (Ui y) := by
      filter_upwards [hUi_eq] with y hy; rw [hy]
    have hUi_x : Ui x = u i x := hUi_eq.self_of_nhds.symm
    have hlc_eq : leviCivitaConnection I M (u i) x (X x) = leviCivitaConnection I M Ui x (X x) :=
      congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L (X x))
        ((leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (hu_i.mdifferentiableAt (by simp)) ((hUi_smooth x).mdifferentiableAt (by simp))
          Filter.univ_mem hUi_eq)
    have hconn_eq : bilinTensorConn I M β x (X x) =
        bilinTensorConn I M (fun y ↦ bilinTensorConn I M h y (Ui y)) x (X x) :=
      congrArg (fun L ↦ L (X x))
        ((bilinTensorConn I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          hβ_at
          ((CovariantDerivative.contMDiff_apply (bilinTensorConn I M)
            hUi_smooth hh x).mdifferentiableAt (by simp))
          Filter.univ_mem hβ_eq)
    have h2 := congrArg
      (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T (u i x) (Z x))
      (CovariantDerivative.secondCovariantDerivative_apply (bilinTensorConn I M)
        (leviCivitaConnection I M) hh x hUi_smooth (X x))
    simp only [FunLike.coe_sub, Pi.sub_apply, hUi_x, ← hlc_eq, ← hconn_eq] at h2
    change mvfderiv I (fun y ↦ β y (u i y) (Z y)) x (X x) = _
    dsimp only [β] at h1
    linarith
  have hskew (i j : Fin (finrank ℝ E)) :
      inner ℝ (leviCivitaConnection I M (u i) x (X x)) (u j x) +
        inner ℝ (u i x) (leviCivitaConnection I M (u j) x (X x)) = 0 := by
    have hconst : (fun y ↦ inner ℝ (u i y) (u j y)) =ᶠ[𝓝 x]
        fun _ ↦ if i = j then (1 : ℝ) else 0 := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact orthonormal_iff_ite.mp (hu_ortho y hy) i j
    have hm := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (extend E (X x)) ((hu_frame.contMDiffAt hU hxU i).mdifferentiableAt (by simp))
      ((hu_frame.contMDiffAt hU hxU j).mdifferentiableAt (by simp))
    rw [hconst.mvfderiv_eq, mvfderiv_const] at hm
    simpa [extend_apply_self] using hm.symm
  have hcancel :
      ∑ i, (bilinTensorConn I M h x (leviCivitaConnection I M (u i) x (X x)) (u i x) (Z x) +
        bilinTensorConn I M h x (u i x) (leviCivitaConnection I M (u i) x (X x)) (Z x)) = 0 := by
    have h1 (i : Fin (finrank ℝ E)) :
        bilinTensorConn I M h x (leviCivitaConnection I M (u i) x (X x)) (u i x) (Z x) =
          ∑ j, inner ℝ (u j x) (leviCivitaConnection I M (u i) x (X x)) *
            bilinTensorConn I M h x (u j x) (u i x) (Z x) := by
      conv_lhs => rw [← bx.sum_repr' (leviCivitaConnection I M (u i) x (X x))]
      simp only [hbx, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
    have h2 (i : Fin (finrank ℝ E)) :
        bilinTensorConn I M h x (u i x) (leviCivitaConnection I M (u i) x (X x)) (Z x) =
          ∑ j, inner ℝ (u j x) (leviCivitaConnection I M (u i) x (X x)) *
            bilinTensorConn I M h x (u i x) (u j x) (Z x) := by
      conv_lhs => rw [← bx.sum_repr' (leviCivitaConnection I M (u i) x (X x))]
      simp only [hbx, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib]
    simp_rw [h1, h2]
    rw [Finset.sum_comm (f := fun i j ↦
      inner ℝ (u j x) (leviCivitaConnection I M (u i) x (X x)) *
        bilinTensorConn I M h x (u j x) (u i x) (Z x)), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hs := hskew j i
    rw [real_inner_comm _ (u i x)]
    calc
      inner ℝ (leviCivitaConnection I M (u j) x (X x)) (u i x) *
          bilinTensorConn I M h x (u i x) (u j x) (Z x) +
        inner ℝ (u j x) (leviCivitaConnection I M (u i) x (X x)) *
          bilinTensorConn I M h x (u i x) (u j x) (Z x)
        = (inner ℝ (leviCivitaConnection I M (u j) x (X x)) (u i x) +
            inner ℝ (u j x) (leviCivitaConnection I M (u i) x (X x))) *
          bilinTensorConn I M h x (u i x) (u j x) (Z x) := by ring
      _ = 0 := by rw [hs, zero_mul]
  have hZ_term :
      ∑ i, bilinTensorConn I M h x (u i x) (u i x) (leviCivitaConnection I M Z x (X x)) =
        (1 / 2 : ℝ) * mvfderiv I (leviCivitaConnection I M).scalarCurvature x
          (leviCivitaConnection I M Z x (X x)) := by
    have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
    have h2 := hmc.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature
      (torsion_leviCivitaConnection_eq_zero I) x bx (leviCivitaConnection I M Z x (X x))
    have hsum_eq :
        ∑ i, bilinTensorConn I M h x (u i x) (u i x) (leviCivitaConnection I M Z x (X x)) =
          ∑ i, (leviCivitaConnection I M).derivRicciTensor x (bx i)
            (leviCivitaConnection I M Z x (X x)) (bx i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hbx i, hderiv_ric_eq]
    linarith
  have hbasis_eq :
      ∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
          (X x) (b i) (Z x) (b i) =
        ∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
          (X x) (u i x) (u i x) (Z x) := by
    let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ
        (fun a c ↦ (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
          (X x) a c (Z x))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have htr : ∑ i, B (b i) (b i) = ∑ i, B (bx i) (bx i) := by
      rw [← LinearMap.BilinMap.metricTrace_eq_sum B b,
        LinearMap.BilinMap.metricTrace_eq_sum B bx]
    have hcomm (a : TangentSpace I x) :
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (X x) a (Z x) a = B a a :=
      secondCovariantDerivative_bilinTensor_comm_args hsymm hh x (X x) a (Z x) a
    simp_rw [hcomm, htr, hbx]; rfl
  have hscal_smooth : ContMDiff I 𝓘(ℝ) 2 (leviCivitaConnection I M).scalarCurvature :=
    ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp)
  have hhess_eq := hessian_apply_eq_mvfderiv_sub x (hscal_smooth x) X Z
    ((hZ x).mdifferentiableAt (by simp))
  have hderiv_rhs :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (X x)) hbianchi_ev.mvfderiv_eq
  rw [mvfderiv_const_smul_field, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hderiv_rhs
  rw [hsum_deriv] at hderiv_rhs
  simp_rw [hterm_val] at hderiv_rhs
  have hsplit :
      (∑ i, ((bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (X x) (u i x) (u i x) (Z x) +
          bilinTensorConn I M h x (leviCivitaConnection I M (u i) x (X x)) (u i x) (Z x) +
          bilinTensorConn I M h x (u i x) (leviCivitaConnection I M (u i) x (X x)) (Z x) +
          bilinTensorConn I M h x (u i x) (u i x) (leviCivitaConnection I M Z x (X x)))) =
      (∑ i, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
            (X x) (u i x) (u i x) (Z x)) +
        (∑ i, (bilinTensorConn I M h x (leviCivitaConnection I M (u i) x (X x)) (u i x) (Z x) +
          bilinTensorConn I M h x (u i x) (leviCivitaConnection I M (u i) x (X x)) (Z x))) +
        (∑ i, bilinTensorConn I M h x (u i x) (u i x) (leviCivitaConnection I M Z x (X x))) := by
    simp only [Finset.sum_add_distrib]; ring
  rw [hsplit, hcancel, add_zero, hZ_term] at hderiv_rhs
  rw [hbasis_eq, hhess_eq]
  linarith

/-- **Dimension-3 algebraic reduction of the Ricci reaction term**: when `dim(M) = 3`, the Weyl
tensor vanishes (`Rm = P ⊙ g`), so for any orthonormal basis `b` of `T_x M` and `v, w ∈ T_x M`,
`2 ∑_{i, j} Rm(b_i, v, w, b_j) Ric(b_i, b_j) - 2 ∑_j Ric(v, b_j) Ric(w, b_j)`
`= 3 Scal Ric(v, w) - 6 ∑_j Ric(v, b_j) Ric(w, b_j) + (2 |Ric|² - Scal²) ⟪v, w⟫`. -/
theorem ricciReaction_dim_three {ι : Type*} [Fintype ι] (x : M)
    (hdim : finrank ℝ E = 3) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v w : TangentSpace I x) :
    2 * ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) -
        2 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x w (b j) =
      3 * (leviCivitaConnection I M).scalarCurvature x *
          (leviCivitaConnection I M).ricciTensor x v w -
        6 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x w (b j) +
        (2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
          (leviCivitaConnection I M).scalarCurvature x ^ 2) * inner ℝ v w := by
  classical
  have hdim_x : finrank ℝ (TangentSpace I x) = 3 := hdim
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht0 := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have hric_symm (a c : TangentSpace I x) :
      (leviCivitaConnection I M).ricciTensor x a c =
        (leviCivitaConnection I M).ricciTensor x c a :=
    IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M) hmc ht0 x a c
  have hP (a c : TangentSpace I x) :
      (leviCivitaConnection I M).schoutenTensor x a c =
        (leviCivitaConnection I M).ricciTensor x a c -
          ((leviCivitaConnection I M).scalarCurvature x / 4) * inner ℝ a c := by
    rw [(leviCivitaConnection I M).schoutenTensor_apply, hdim_x]
    norm_num
  have hRm (i j : ι) :
      (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) =
        ((leviCivitaConnection I M).ricciTensor x (b i) (b j) -
            ((leviCivitaConnection I M).scalarCurvature x / 4) * inner ℝ (b i) (b j)) *
            inner ℝ v w +
          ((leviCivitaConnection I M).ricciTensor x v w -
            ((leviCivitaConnection I M).scalarCurvature x / 4) * inner ℝ v w) *
            inner ℝ (b i) (b j) -
          ((leviCivitaConnection I M).ricciTensor x (b i) w -
            ((leviCivitaConnection I M).scalarCurvature x / 4) * inner ℝ (b i) w) *
            inner ℝ v (b j) -
          ((leviCivitaConnection I M).ricciTensor x v (b j) -
            ((leviCivitaConnection I M).scalarCurvature x / 4) * inner ℝ v (b j)) *
            inner ℝ (b i) w := by
    rw [IsMetricCompatible.riemannCurvatureTensor_eq_kulkarniNomizu_of_finrank_eq_three
        (leviCivitaConnection I M) hmc x hdim_x,
      LinearMap.BilinForm.kulkarniNomizu_apply, innerₗ_apply_apply, innerₗ_apply_apply,
      innerₗ_apply_apply, innerₗ_apply_apply, hP, hP, hP, hP]
  have hnorm :
      ∑ i, ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
        bilinTensorNormSq I M (ricciTensorCLM I M x) := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
    simp only [ricciTensorCLM_apply]
  have htr :
      ∑ i, ∑ j, inner ℝ (b i) (b j) * (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
        (leviCivitaConnection I M).scalarCurvature x := by
    rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [orthonormal_iff_ite.mp b.orthonormal i i]; simp
    · intro j _ hji; rw [orthonormal_iff_ite.mp b.orthonormal i j]; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsum_v (a : TangentSpace I x) :
      ∑ j, inner ℝ v (b j) * (leviCivitaConnection I M).ricciTensor x a (b j) =
        (leviCivitaConnection I M).ricciTensor x a v := by
    conv_rhs => rw [← b.sum_repr' v]
    simp only [map_sum, map_smul, smul_eq_mul, real_inner_comm v]
  have hsum_w (a : TangentSpace I x) :
      ∑ i, inner ℝ (b i) w * (leviCivitaConnection I M).ricciTensor x (b i) a =
        (leviCivitaConnection I M).ricciTensor x w a := by
    conv_rhs => rw [← b.sum_repr' w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hsum_vw :
      ∑ i, ∑ j, inner ℝ (b i) w * inner ℝ v (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
        (leviCivitaConnection I M).ricciTensor x v w := by
    have h1 (i : ι) :
        ∑ j, inner ℝ (b i) w * inner ℝ v (b j) *
            (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
          inner ℝ (b i) w * (leviCivitaConnection I M).ricciTensor x (b i) v := by
      rw [← hsum_v (b i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [h1]
    rw [hsum_w v, hric_symm]
  have hsum_ric_sq1 :
      ∑ i, ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) w * inner ℝ v (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
        ∑ i, (leviCivitaConnection I M).ricciTensor x v (b i) *
          (leviCivitaConnection I M).ricciTensor x w (b i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) w * inner ℝ v (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
        (leviCivitaConnection I M).ricciTensor x (b i) w *
          ∑ j, inner ℝ v (b j) * (leviCivitaConnection I M).ricciTensor x (b i) (b j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, hsum_v (b i), hric_symm (b i) w, hric_symm (b i) v, mul_comm]
  have hsum_ric_sq2 :
      ∑ i, ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) * inner ℝ (b i) w *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
        ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x w (b j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ∑ i, (leviCivitaConnection I M).ricciTensor x v (b j) * inner ℝ (b i) w *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
        (leviCivitaConnection I M).ricciTensor x v (b j) *
          ∑ i, inner ℝ (b i) w * (leviCivitaConnection I M).ricciTensor x (b i) (b j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, hsum_w (b j)]
  have hexpand :
      ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
        (∑ i, ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) (b j) *
            (leviCivitaConnection I M).ricciTensor x (b i) (b j)) * inner ℝ v w -
          ((leviCivitaConnection I M).scalarCurvature x / 4) *
            (∑ i, ∑ j, inner ℝ (b i) (b j) *
              (leviCivitaConnection I M).ricciTensor x (b i) (b j)) * inner ℝ v w +
          ((leviCivitaConnection I M).ricciTensor x v w -
            ((leviCivitaConnection I M).scalarCurvature x / 4) * inner ℝ v w) *
            (∑ i, ∑ j, inner ℝ (b i) (b j) *
              (leviCivitaConnection I M).ricciTensor x (b i) (b j)) -
          (∑ i, ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) w * inner ℝ v (b j) *
            (leviCivitaConnection I M).ricciTensor x (b i) (b j)) +
          ((leviCivitaConnection I M).scalarCurvature x / 4) *
            (∑ i, ∑ j, inner ℝ (b i) w * inner ℝ v (b j) *
              (leviCivitaConnection I M).ricciTensor x (b i) (b j)) -
          (∑ i, ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) * inner ℝ (b i) w *
            (leviCivitaConnection I M).ricciTensor x (b i) (b j)) +
          ((leviCivitaConnection I M).scalarCurvature x / 4) *
            (∑ i, ∑ j, inner ℝ (b i) w * inner ℝ v (b j) *
              (leviCivitaConnection I M).ricciTensor x (b i) (b j)) := by
    simp_rw [hRm]
    have hrearr : ∀ i j,
        (((leviCivitaConnection I M).ricciTensor x (b i) (b j) -
            (leviCivitaConnection I M).scalarCurvature x / 4 *
              inner ℝ (b i) (b j)) * inner ℝ v w +
          ((leviCivitaConnection I M).ricciTensor x v w -
            (leviCivitaConnection I M).scalarCurvature x / 4 *
              inner ℝ v w) * inner ℝ (b i) (b j) -
          ((leviCivitaConnection I M).ricciTensor x (b i) w -
            (leviCivitaConnection I M).scalarCurvature x / 4 *
              inner ℝ (b i) w) * inner ℝ v (b j) -
          ((leviCivitaConnection I M).ricciTensor x v (b j) -
            (leviCivitaConnection I M).scalarCurvature x / 4 *
              inner ℝ v (b j)) * inner ℝ (b i) w) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
        ((leviCivitaConnection I M).ricciTensor x (b i) (b j) *
            (leviCivitaConnection I M).ricciTensor x (b i) (b j)) * inner ℝ v w -
          (leviCivitaConnection I M).scalarCurvature x / 4 *
            (inner ℝ (b i) (b j) * (leviCivitaConnection I M).ricciTensor x (b i) (b j)) *
            inner ℝ v w +
          ((leviCivitaConnection I M).ricciTensor x v w -
            (leviCivitaConnection I M).scalarCurvature x / 4 * inner ℝ v w) *
            (inner ℝ (b i) (b j) * (leviCivitaConnection I M).ricciTensor x (b i) (b j)) -
          (leviCivitaConnection I M).ricciTensor x (b i) w * inner ℝ v (b j) *
            (leviCivitaConnection I M).ricciTensor x (b i) (b j) +
          (leviCivitaConnection I M).scalarCurvature x / 4 *
            (inner ℝ (b i) w * inner ℝ v (b j) *
              (leviCivitaConnection I M).ricciTensor x (b i) (b j)) -
          (leviCivitaConnection I M).ricciTensor x v (b j) * inner ℝ (b i) w *
            (leviCivitaConnection I M).ricciTensor x (b i) (b j) +
          (leviCivitaConnection I M).scalarCurvature x / 4 *
            (inner ℝ (b i) w * inner ℝ v (b j) *
              (leviCivitaConnection I M).ricciTensor x (b i) (b j)) := fun i j ↦ by ring
    simp_rw [hrearr]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hexpand, hnorm, htr, hsum_ric_sq1, hsum_ric_sq2, hsum_vw]
  ring

end FixedMetricIdentities

/-! ### 3. Ricci Flow Evolution Equations (`∂_t g = -2 Ric`) -/

section RicciFlowPDEs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **General-dimension Ricci tensor evolution equation under Ricci flow** (`∂_t g = -2 Ric`):
`∂_t Ric(v, w) = (Δ Ric)(v, w) + 2 ∑_{i, j} Rm(b_i, v, w, b_j) Ric(b_i, b_j)`
`  - 2 ∑_j Ric(v, b_j) Ric(w, b_j)`. -/
theorem IsSmoothRicciFlowOn.hasDerivAt_ricciTensor {ι : Type*} [Fintype ι]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (v w : TangentSpace I x) :
    HasDerivAt
      (fun r ↦
        let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
        (g r).toNondegenerateMetric.leviCivitaConnection.ricciTensor x v w)
      (bilinTensorLaplacian I M (ricciTensorCLM I M) x v w +
        2 * ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) -
        2 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x w (b j)) t := by
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (-2 : ℝ) • ricciTensorCLM I M
  have hh : CMDiff ∞ (bilinTensorSection I M h) :=
    contMDiff_const.smul_section (contMDiff_ricciTensorCLM I M)
  have hderiv : ∀ y (a c : TangentSpace I y),
      HasDerivAt (fun r ↦ (g r).inner y a c) (h y a c) t := fun y a c ↦ by
    simpa only [h, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, ricciTensorCLM_apply] using
      hg.hasDerivAt_inner ht hgt y a c
  have hlich := hasDerivAt_ricciTensor_family hU hg.smooth ht hgt hh hderiv x b v w
  have htr_eq :
      (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) =
      (-2 : ℝ) • (leviCivitaConnection I M).scalarCurvature := by
    funext y
    let by_ := stdOrthonormalBasis ℝ (TangentSpace I y)
    rw [LinearMap.BilinMap.metricTrace_eq_sum _ by_, Pi.smul_apply, smul_eq_mul,
      (leviCivitaConnection I M).scalarCurvature_eq_sum y by_, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [h, ricciTensorCLM_apply]
  have h2_smul (a c d f : TangentSpace I x) :
      (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x a c d f =
        -2 * (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
          (ricciTensorCLM I M) x a c d f := by
    have hsm := (bilinTensorConn I M).secondCovariantDerivative_const_smul
      (leviCivitaConnection I M) (σ := ricciTensorCLM I M) (-2 : ℝ) x
    have happ := congrArg (fun T ↦ T a c d f) hsm
    simpa only [h, LinearMap.smul_apply, smul_apply, smul_eq_mul] using happ
  have hlap_smul : bilinTensorLaplacian I M h x v w =
      -2 * bilinTensorLaplacian I M (ricciTensorCLM I M) x v w := by
    rw [bilinTensorLaplacian_eq_sum I M h x b,
      bilinTensorLaplacian_eq_sum I M (ricciTensorCLM I M) x b]
    simp only [FunLike.coe_sum, Finset.sum_apply, h2_smul, ← Finset.mul_sum]
  have hhess_smul : hessian I
      (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x v w =
      -2 * hessian I (leviCivitaConnection I M).scalarCurvature x v w := by
    rw [htr_eq]
    exact hessian_smul I (-2 : ℝ)
      (((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (m := 2) (by simp))
      x v w
  have hdiv1 := sum_secondCovariantDerivative_ricciTensorCLM x b v w
  have hdiv2 := sum_secondCovariantDerivative_ricciTensorCLM x b w v
  have hhess_symm : hessian I (leviCivitaConnection I M).scalarCurvature x w v =
      hessian I (leviCivitaConnection I M).scalarCurvature x v w :=
    hessian_symm x
      ((((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)) x).of_le
        (m := 2) (by simp)) w v
  have hval :
      (-(1 / 2 : ℝ) * bilinTensorLaplacian I M h x v w -
        (1 / 2 : ℝ) * hessian I
          (fun y ↦
            LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x v w +
        (1 / 2 : ℝ) * ∑ i, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) h x v (b i) w (b i) +
        (1 / 2 : ℝ) * ∑ i, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) h x w (b i) v (b i) +
        (1 / 2 : ℝ) * ∑ j,
          ((leviCivitaConnection I M).ricciTensor x v (b j) * h x w (b j) +
            (leviCivitaConnection I M).ricciTensor x w (b j) * h x v (b j)) -
        ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
          h x (b i) (b j)) =
      (bilinTensorLaplacian I M (ricciTensorCLM I M) x v w +
        2 * ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) -
        2 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x w (b j)) := by
    simp_rw [h2_smul, ← Finset.mul_sum]
    rw [hlap_smul, hhess_smul, hdiv1, hdiv2, hhess_symm]
    simp only [h, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, ricciTensorCLM_apply]
    have hmul_j :
        ∑ j, ((leviCivitaConnection I M).ricciTensor x v (b j) *
            (-2 * (leviCivitaConnection I M).ricciTensor x w (b j)) +
          (leviCivitaConnection I M).ricciTensor x w (b j) *
            (-2 * (leviCivitaConnection I M).ricciTensor x v (b j))) =
        -4 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x w (b j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hmul_ij :
        ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
            (-2 * (leviCivitaConnection I M).ricciTensor x (b i) (b j)) =
        -2 * ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul_j, hmul_ij]
    ring
  rw [← hval]
  exact hlich

/-- **Hamilton's 3-dimensional Ricci tensor evolution PDE** under Ricci flow:
`∂_t Ric(v, w) = (Δ Ric)(v, w) + 3 Scal Ric(v, w) - 6 ∑_j Ric(v, b_j) Ric(w, b_j)`
`  + (2 |Ric|² - Scal²) ⟪v, w⟫`. -/
theorem IsSmoothRicciFlowOn.hasDerivAt_ricciTensor_dim_three {ι : Type*} [Fintype ι]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    (hdim : finrank ℝ E = 3) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v w : TangentSpace I x) :
    HasDerivAt
      (fun r ↦
        let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g r)
        (g r).toNondegenerateMetric.leviCivitaConnection.ricciTensor x v w)
      (bilinTensorLaplacian I M (ricciTensorCLM I M) x v w +
        3 * (leviCivitaConnection I M).scalarCurvature x *
          (leviCivitaConnection I M).ricciTensor x v w -
        6 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x w (b j) +
        (2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
          (leviCivitaConnection I M).scalarCurvature x ^ 2) * inner ℝ v w) t := by
  have hgen := hg.hasDerivAt_ricciTensor hU ht hgt x b v w
  have h3 := ricciReaction_dim_three x hdim b v w
  have heq :
      bilinTensorLaplacian I M (ricciTensorCLM I M) x v w +
        2 * ∑ i, ∑ j, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v w (b j) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j) -
        2 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x w (b j) =
      bilinTensorLaplacian I M (ricciTensorCLM I M) x v w +
        3 * (leviCivitaConnection I M).scalarCurvature x *
          (leviCivitaConnection I M).ricciTensor x v w -
        6 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x w (b j) +
        (2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
          (leviCivitaConnection I M).scalarCurvature x ^ 2) * inner ℝ v w := by
    linarith
  rwa [heq] at hgen

/-- **Scalar curvature evolution equation under Ricci flow** (`∂_t g = -2 Ric`):
`∂_t Scal = Δ Scal + 2 |Ric|²`. -/
theorem IsSmoothRicciFlowOn.hasDerivAt_scalarCurvature
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w) (x : M) :
    HasDerivAt (fun r ↦ metricScalarCurvature (g r) x)
      (laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x)) t := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (-2 : ℝ) • ricciTensorCLM I M
  have hh : CMDiff ∞ (bilinTensorSection I M h) :=
    contMDiff_const.smul_section (contMDiff_ricciTensorCLM I M)
  have hderiv : ∀ y (a c : TangentSpace I y),
      HasDerivAt (fun r ↦ (g r).inner y a c) (h y a c) t := fun y a c ↦ by
    simpa only [h, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, ricciTensorCLM_apply] using
      hg.hasDerivAt_inner ht hgt y a c
  have hscal := hasDerivAt_scalarCurvature_family hU hg.smooth ht hgt hh hderiv x b
  have htr_eq :
      (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) =
      (-2 : ℝ) • (leviCivitaConnection I M).scalarCurvature := by
    funext y
    let by_ := stdOrthonormalBasis ℝ (TangentSpace I y)
    rw [LinearMap.BilinMap.metricTrace_eq_sum _ by_, Pi.smul_apply, smul_eq_mul,
      (leviCivitaConnection I M).scalarCurvature_eq_sum y by_, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [h, ricciTensorCLM_apply]
  have hlap_smul :
      laplaceBeltrami I
        (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x =
        -2 * laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x := by
    rw [htr_eq]
    exact laplaceBeltrami_smul I (-2 : ℝ)
      (((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (m := 2) (by simp)) x
  have h2_smul (a c d f : TangentSpace I x) :
      (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x a c d f =
        -2 * (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
          (ricciTensorCLM I M) x a c d f := by
    have hsm := (bilinTensorConn I M).secondCovariantDerivative_const_smul
      (leviCivitaConnection I M) (σ := ricciTensorCLM I M) (-2 : ℝ) x
    have happ := congrArg (fun T ↦ T a c d f) hsm
    simpa only [h, LinearMap.smul_apply, smul_apply, smul_eq_mul] using happ
  have hdiv_div :
      ∑ i, ∑ j, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
          (b i) (b j) (b i) (b j) =
        -laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x := by
    simp_rw [h2_smul, ← Finset.mul_sum, sum_secondCovariantDerivative_ricciTensorCLM x b]
    rw [← Finset.mul_sum,
      ← laplaceBeltrami_eq_sum_hessian I (leviCivitaConnection I M).scalarCurvature x b]
    ring
  have hinner_smul : bilinTensorInner I M (ricciTensorCLM I M x) (h x) =
      -2 * bilinTensorNormSq I M (ricciTensorCLM I M x) := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b, bilinTensorInner_eq_sum I M b,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [h, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]; ring
  have hval :
      (-laplaceBeltrami I
          (fun y ↦
            LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x +
        ∑ i, ∑ j, (bilinTensorConn I M).secondCovariantDerivative
          (leviCivitaConnection I M) h x (b i) (b j) (b i) (b j) -
        bilinTensorInner I M (ricciTensorCLM I M x) (h x)) =
      (laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x)) := by
    rw [hlap_smul, hdiv_div, hinner_smul]; ring
  rw [← hval]
  exact hscal

end RicciFlowPDEs

/-! ### 4. Scalar Curvature Preservation and Riccati Blow-up Lower Bounds -/

section ScalarPreservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M]

/-- **Riccati blow-up lower bound for scalar curvature along Ricci flow**:
on a compact boundaryless manifold of dimension `n = finrank ℝ E > 0`, if `Scal(a, ·) ≥ c` and
`1 - (2 / n) * c * (b - a) > 0`, then for all `(t, x) ∈ [a, b] × M`,
`Scal(t, x) ≥ c / (1 - (2 / n) * c * (t - a))`. -/
theorem IsSmoothRicciFlowOn.scalarCurvature_ge_riccati
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {a b c : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ U)
    (hn : 0 < finrank ℝ E)
    (hdenom : 0 < 1 - (2 / (finrank ℝ E : ℝ)) * c * (b - a))
    (hinit : ∀ x : M, c ≤ metricScalarCurvature (g a) x) :
    ∀ t ∈ Icc a b, ∀ x : M,
      c / (1 - (2 / (finrank ℝ E : ℝ)) * c * (t - a)) ≤ metricScalarCurvature (g t) x := by
  have hn_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr hn
  have hcont : ContinuousOn (fun p : ℝ × M ↦ metricScalarCurvature (g p.1) p.2)
      (Icc a b ×ˢ univ) :=
    ((contMDiffOn_metricScalarCurvature_family hU hg.smooth).continuousOn).mono
      (prod_mono hsub Subset.rfl)
  refine parabolic_lower_bound_riccati (g := g) hab (by positivity) hdenom
    (u := fun t x ↦ metricScalarCurvature (g t) x)
    (u_t := fun t x ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x))
    (X := fun _ _ ↦ 0) hcont ?_ ?_ hinit ?_
  · intro t _
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    have hfun : (fun x ↦ metricScalarCurvature (g t) x) =
        (leviCivitaConnection I M).scalarCurvature :=
      funext fun x ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x
    rw [hfun]
    exact ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp)
  · intro t ht x
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    exact (hg.hasDerivAt_scalarCurvature hU (hsub ⟨ht.1.le, ht.2⟩) (fun _ _ _ ↦ rfl) x
      |>.hasDerivWithinAt)
  · intro t _ x
    dsimp only
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    have hfun : (fun y ↦ metricScalarCurvature (g t) y) =
        (leviCivitaConnection I M).scalarCurvature :=
      funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y
    have hscal_x : metricScalarCurvature (g t) x =
        (leviCivitaConnection I M).scalarCurvature x :=
      metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x
    rw [hfun, hscal_x, inner_zero_left, add_zero]
    have hcs := scalarCurvature_sq_le_finrank_mul_ricciNormSq I M x
    have hdiv : (2 / (finrank ℝ E : ℝ)) * (leviCivitaConnection I M).scalarCurvature x ^ 2 ≤
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos]
      linarith
    linarith

/-- **Lower bound on scalar curvature is preserved along Ricci flow**:
if `Scal(a, ·) ≥ c` on a compact boundaryless manifold, then `Scal(t, x) ≥ c` for all
`(t, x) ∈ [a, b] × M` (since `∂_t Scal = Δ Scal + 2 |Ric|² ≥ Δ Scal`). -/
theorem IsSmoothRicciFlowOn.scalarCurvature_ge_of_lower_bound
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {a b c : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ U)
    (hinit : ∀ x : M, c ≤ metricScalarCurvature (g a) x) :
    ∀ t ∈ Icc a b, ∀ x : M, c ≤ metricScalarCurvature (g t) x := by
  have hcont : ContinuousOn (fun p : ℝ × M ↦ metricScalarCurvature (g p.1) p.2)
      (Icc a b ×ˢ univ) :=
    ((contMDiffOn_metricScalarCurvature_family hU hg.smooth).continuousOn).mono
      (prod_mono hsub Subset.rfl)
  have h := parabolic_lower_bound_exp (g := g) (c := 0) (m := c) hab
    (u := fun t x ↦ metricScalarCurvature (g t) x)
    (u_t := fun t x ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x))
    (X := fun _ _ ↦ 0) hcont
    (fun t _ ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      have hfun : (fun x ↦ metricScalarCurvature (g t) x) =
          (leviCivitaConnection I M).scalarCurvature :=
        funext fun x ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x
      rw [hfun]
      exact ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp))
    (fun t ht x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      exact (hg.hasDerivAt_scalarCurvature hU (hsub ⟨ht.1.le, ht.2⟩) (fun _ _ _ ↦ rfl) x
        |>.hasDerivWithinAt))
    hinit
    (fun t _ x ↦ by
      dsimp only
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      have hfun : (fun y ↦ metricScalarCurvature (g t) y) =
          (leviCivitaConnection I M).scalarCurvature :=
        funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y
      rw [hfun, inner_zero_left, add_zero, zero_mul, add_zero]
      linarith [bilinTensorNormSq_nonneg I M (ricciTensorCLM I M x)])
  intro t ht x
  simpa only [zero_mul, Real.exp_zero, mul_one] using h t ht x

/-- **Positive scalar curvature is preserved along Ricci flow** on a compact boundaryless
manifold: if `Scal(a, x) > 0` for all `x`, then `Scal(t, x) > 0` on `[a, b] × M`. -/
theorem IsSmoothRicciFlowOn.scalarCurvature_pos_preserved
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ U)
    (hinit : ∀ x : M, 0 < metricScalarCurvature (g a) x) :
    ∀ t ∈ Icc a b, ∀ x : M, 0 < metricScalarCurvature (g t) x := by
  intro t ht x
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g a).toRiemannianMetric⟩
  have ha_cont : Continuous (fun y : M ↦ metricScalarCurvature (g a) y) := by
    have hfun : (fun y ↦ metricScalarCurvature (g a) y) =
        (leviCivitaConnection I M).scalarCurvature :=
      funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g a) (fun _ _ _ ↦ rfl) y
    rw [hfun]
    exact ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).continuous
  obtain ⟨x_min, _, hx_min⟩ :=
    isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩ ha_cont.continuousOn
  exact lt_of_lt_of_le (hinit x_min)
    (hg.scalarCurvature_ge_of_lower_bound hU hab hsub (fun y ↦ hx_min (mem_univ y)) t ht x)

end ScalarPreservation

end TauCeti.Manifold
