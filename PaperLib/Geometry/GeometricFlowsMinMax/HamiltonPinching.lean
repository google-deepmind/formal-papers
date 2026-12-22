module

public import PaperLib.Geometry.GeometricFlowsMinMax.BonnetMyers
public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureObservables
public import PaperLib.Geometry.GeometricFlowsMinMax.PinchingImprovement
public import PaperLib.Geometry.GeometricFlowsMinMax.TensorMaximum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

/-!
# Hamilton's Gradient Estimate, Scalar Curvature Pinching, and Type-I Blowup Asymptotics

This module completes the core analytic chain of Hamilton (1982), §§11–12 for 3D Ricci flow with
positive Ricci curvature on a compact connected boundaryless 3-manifold `M`:
1. **Contracted Bianchi gradient lower bound**
   (`norm_sq_mgradient_scalarCurvature_le_sum_deriv_tracelessRicci`):
   `(1 / 108) |∇R|² ≤ |∇ Ric°|²`.
2. **Evolution of `|∇R|²`** (`IsSmoothRicciFlowOn.hasDerivAt_metricGradScalarNormSq`):
   `∂_t |∇R|² = Δ |∇R|² - 2 |Hess R|² + 4 d(|Ric|²)(∇R)`.
3. **Hamilton 1982, Theorem 11.1** (`IsSmoothRicciFlowOn.ricci_grad_scalar_bound_on_Ico`):
   for every `η > 0`, there is `B > 0` with `|∇R|² ≤ η R³ + B R²` on `[0, T_max) × M`.
4. **Hamilton 1982, Theorem 12.1** (`IsSmoothRicciFlowOn.ricci_pinching_oscillation_bound_on_Ico`):
   for every `β > 0`, there exists `R_thresh > 0` such that whenever `R(t, x) ≥ R_thresh`,
   `(1 - β) R(t, x) ≤ R(t, y)` for all `y : M`.
5. **Type-I blowup asymptotics** (`hamilton_typeI_asymptotics`):
   for any smooth 3D Ricci flow on `[0, T_max)` starting from strictly positive Ricci curvature and
   blowing up as `t → T_max⁻`, there are `C₁, C₂, C₃ > 0` and `δ ∈ (0, 1/8)` with
   `C₁ / (T_max - t) ≤ R(t, x) ≤ C₂ / (T_max - t)` and
   `|Ric(t, x)|² - R(t, x)² / 3 ≤ C₃ R(t, x)^{2 - δ}` on `[0, T_max) × M`.
-/

public noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative Filter Function Manifold Module Set TauCeti
  Topology
open scoped ContDiff InnerProductSpace Manifold Real RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Contracted Second Bianchi Lower Bound & Hessian-Gradient Cauchy-Schwarz -/

section GradientAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Contracted second Bianchi lower bound in dimension 3**:
`(1 / 108) |∇R|² ≤ ∑_k |∇_{b_k} Ric°|²` for any orthonormal basis `b` of `T_x M`. -/
theorem norm_sq_mgradient_scalarCurvature_le_sum_deriv_tracelessRicci {ι : Type*} [Fintype ι]
    (hdim : finrank ℝ E = 3) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (1 / 108 : ℝ) * ‖mgradient I (leviCivitaConnection I M).scalarCurvature x‖ ^ 2 ≤
      ∑ k, bilinTensorNormSq I M (bilinTensorConn I M (tracelessRicciCLM I M) x (b k)) := by
  classical
  have hcard : (Fintype.card ι : ℝ) = 3 := by
    rw [← Module.finrank_eq_card_basis b.toBasis, finrank_tangentSpace, hdim]; norm_num
  have hdiv (v : TangentSpace I x) :
      ∑ i, bilinTensorConn I M (tracelessRicciCLM I M) x (b i) (b i) v =
        (1 / 6 : ℝ) * inner ℝ (mgradient I (leviCivitaConnection I M).scalarCurvature x) v := by
    have hbianchi := (isMetricCompatible_leviCivitaConnection I
      ).two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature
        (torsion_leviCivitaConnection_eq_zero I) x b v
    have hsum_ric : ∑ i, bilinTensorConn I M (ricciTensorCLM I M) x (b i) (b i) v =
        (1 / 2 : ℝ) * mvfderiv I (leviCivitaConnection I M).scalarCurvature x v := by
      have heq : ∑ i, bilinTensorConn I M (ricciTensorCLM I M) x (b i) (b i) v =
          ∑ i, (leviCivitaConnection I M).derivRicciTensor x (b i) v (b i) :=
        Finset.sum_congr rfl fun i _ ↦
          bilinTensorConn_ricciTensorCLM_eq_derivRicciTensor x (b i) (b i) v
      rw [heq]; linarith
    have hsum_tr : ∑ i, mvfderiv I (leviCivitaConnection I M).scalarCurvature x (b i) *
        inner ℝ (b i) v =
        inner ℝ (mgradient I (leviCivitaConnection I M).scalarCurvature x) v := by
      rw [← b.sum_inner_mul_inner (mgradient I (leviCivitaConnection I M).scalarCurvature x) v]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← inner_mgradient, real_inner_comm (b i)]
    have hexpand : ∑ i, bilinTensorConn I M (tracelessRicciCLM I M) x (b i) (b i) v =
        (∑ i, bilinTensorConn I M (ricciTensorCLM I M) x (b i) (b i) v) -
          (1 / 3 : ℝ) * ∑ i, mvfderiv I (leviCivitaConnection I M).scalarCurvature x (b i) *
            inner ℝ (b i) v := by
      simp_rw [bilinTensorConn_tracelessRicci, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexpand, hsum_ric, hsum_tr, ← inner_mgradient]; ring
  let gR := mgradient I (leviCivitaConnection I M).scalarCurvature x
  let dT := bilinTensorConn I M (tracelessRicciCLM I M) x
  have hcomp_sq (j : ι) :
      (1 / 36 : ℝ) * inner ℝ gR (b j) ^ 2 ≤ 3 * ∑ i, (dT (b i) (b i) (b j)) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i : ι ↦ dT (b i) (b i) (b j))
    rw [show ∑ i, dT (b i) (b i) (b j) = (1 / 6 : ℝ) * inner ℝ gR (b j) from hdiv (b j),
      Finset.card_univ, hcard] at hcs
    linarith [show ((1 / 6 : ℝ) * inner ℝ gR (b j)) ^ 2 =
      (1 / 36 : ℝ) * inner ℝ gR (b j) ^ 2 by ring]
  have hnorm_eq : ‖gR‖ ^ 2 = ∑ j, inner ℝ gR (b j) ^ 2 := by
    rw [← b.sum_sq_inner_right]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
  have hsum1 : (1 / 36 : ℝ) * ‖gR‖ ^ 2 ≤ 3 * ∑ i, ∑ j, (dT (b i) (b i) (b j)) ^ 2 := by
    rw [hnorm_eq, Finset.mul_sum]
    calc ∑ j, (1 / 36 : ℝ) * inner ℝ gR (b j) ^ 2
        ≤ ∑ j, 3 * ∑ i, (dT (b i) (b i) (b j)) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcomp_sq j
      _ = 3 * ∑ j, ∑ i, (dT (b i) (b i) (b j)) ^ 2 := by rw [Finset.mul_sum]
      _ = 3 * ∑ i, ∑ j, (dT (b i) (b i) (b j)) ^ 2 := by rw [Finset.sum_comm]
  have hsum2 :
      ∑ i, ∑ j, (dT (b i) (b i) (b j)) ^ 2 ≤ ∑ i, bilinTensorNormSq I M (dT (b i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b,
      show ∑ j, (dT (b i) (b i) (b j)) ^ 2 =
        ∑ j, dT (b i) (b i) (b j) * dT (b i) (b i) (b j) from
        Finset.sum_congr rfl fun j _ ↦ sq _]
    exact Finset.single_le_sum
      (f := fun k : ι ↦ ∑ j, dT (b i) (b k) (b j) * dT (b i) (b k) (b j))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  linarith

omit [T2Space M] in
/-- `|∇f|²` is `C²` whenever `f` is smooth. -/
private theorem contMDiff_norm_sq_mgradient_two {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I f y‖ ^ 2) := by
  let _ : IsManifold I ((2 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  simpa only [real_inner_self_eq_norm_sq] using
    contMDiff_inner_mgradient (I := I) (n := 2) (hf.of_le (by simp)) (hf.of_le (by simp))

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Quotient `f / g` of `C²` scalar functions with `g` strictly positive is `C²`. -/
private theorem contMDiff_div_pos_two {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hg : ContMDiff I 𝓘(ℝ) 2 g) (hpos : ∀ z : M, 0 < g z) :
    ContMDiff I 𝓘(ℝ) 2 (fun z ↦ f z / g z) := by
  have hinv : ContMDiff I 𝓘(ℝ) 2 (fun z ↦ (g z)⁻¹) := fun z ↦
    (contDiffAt_inv ℝ (hpos z).ne').contMDiffAt.comp z (hg z)
  rw [show (fun z ↦ f z / g z) = f * fun z ↦ (g z)⁻¹ from
    funext fun z ↦ div_eq_mul_inv _ _]
  exact hf.mul hinv

omit [T2Space M] in
/-- Directional derivative of `|∇f|²`: `d(|∇f|²)(v) = 2 Hess f (v, ∇f)`. -/
private theorem mvfderiv_norm_sq_mgradient {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ ‖mgradient I f y‖ ^ 2) x v =
      2 * hessian I f x v (mgradient I f x) := by
  have hG : MDifferentiable I I.tangent (T% (mgradient I f)) :=
    mdifferentiable_mgradient (hf.of_le (by simp))
  have hfn : (fun y ↦ ‖mgradient I f y‖ ^ 2) =
      fun y ↦ inner ℝ (mgradient I f y) (mgradient I f y) :=
    funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
  rw [hfn]
  have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E v) (hG x) (hG x)
  dsimp only at hmc
  rw [FiberBundle.extend_apply_self] at hmc
  rw [hmc, real_inner_comm (mgradient I f x), ← two_mul,
    I.hessian_eq_inner_leviCivitaConnection_mgradient, real_inner_comm]

omit [T2Space M] in
/-- Cauchy-Schwarz inequality for the Hessian evaluated on `(w, w)`:
`Hess f (w, w)² ≤ (∑_{i, j} Hess f (b i, b j)²) * ‖w‖⁴`. -/
private theorem hessian_self_sq_le {ι : Type*} [Fintype ι] {f : M → ℝ}
    (_hf : ContMDiff I 𝓘(ℝ) 2 f) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (w : TangentSpace I x) :
    hessian I f x w w ^ 2 ≤ (∑ i, ∑ j, hessian I f x (b i) (b j) ^ 2) * ‖w‖ ^ 4 := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (ι × ι)))
    (f := fun p : ι × ι ↦ hessian I f x (b p.1) (b p.2))
    (g := fun p : ι × ι ↦ inner ℝ (b p.1) w * inner ℝ (b p.2) w)
  have hlhs : ∑ p : ι × ι, hessian I f x (b p.1) (b p.2) *
      (inner ℝ (b p.1) w * inner ℝ (b p.2) w) = hessian I f x w w := by
    conv_rhs => rw [← b.sum_repr' w]
    rw [Fintype.sum_prod_type]
    have hbil1 : ∀ u : TangentSpace I x,
        hessian I f x (∑ i, inner ℝ (b i) w • b i) u =
          ∑ i, inner ℝ (b i) w * hessian I f x (b i) u := fun u ↦ by
      simp only [I.hessian_eq_inner_leviCivitaConnection_mgradient, map_sum, map_smul, sum_inner,
        real_inner_smul_left]
    have hbil2 : ∀ u : TangentSpace I x,
        hessian I f x u (∑ j, inner ℝ (b j) w • b j) =
          ∑ j, inner ℝ (b j) w * hessian I f x u (b j) := fun u ↦ by
      simp only [I.hessian_eq_inner_leviCivitaConnection_mgradient, inner_sum,
        real_inner_smul_right]
    rw [hbil1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hbil2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hrhs1 : ∑ p : ι × ι, hessian I f x (b p.1) (b p.2) ^ 2 =
      ∑ i, ∑ j, hessian I f x (b i) (b j) ^ 2 := Fintype.sum_prod_type _
  have hrhs2 : ∑ p : ι × ι, (inner ℝ (b p.1) w * inner ℝ (b p.2) w) ^ 2 = ‖w‖ ^ 4 := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, b.sum_sq_inner_right]
    ring
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

end GradientAlgebra

/-! ### 2. Evolution of `|∇R|²` Under Ricci Flow -/

section GradScalarEvolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Evolution equation for `|∇R|²` under Ricci flow**:
`∂_t |∇R|² = Δ(|∇R|²) - 2 ∑_{i, j} (Hess R(b i, b j))² + 4 d(|Ric|²)(∇R)`. -/
theorem IsSmoothRicciFlowOn.hasDerivAt_metricGradScalarNormSq {ι : Type*} [Fintype ι]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U) {t : ℝ} (ht : t ∈ U)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    HasDerivAt (fun r ↦ metricGradScalarNormSq (g r) x)
      (laplaceBeltrami I
          (fun y ↦ ‖mgradient I (leviCivitaConnection I M).scalarCurvature y‖ ^ 2) x -
        2 * ∑ i, ∑ j, hessian I (leviCivitaConnection I M).scalarCurvature x (b i) (b j) ^ 2 +
        4 * mvfderiv I (fun y ↦ bilinTensorNormSq I M (ricciTensorCLM I M y)) x
          (mgradient I (leviCivitaConnection I M).scalarCurvature x)) t := by
  let Rfn : M → ℝ := (leviCivitaConnection I M).scalarCurvature
  let G : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun r ↦ (g r).toNondegenerateMetric x
  let α : ℝ → TangentSpace I x →L[ℝ] ℝ :=
    fun r ↦ mvfderiv I (metricScalarCurvature (g r)) x
  let u : ℝ → TangentSpace I x := fun r ↦ (G r).inverse (α r)
  have hG_deriv : HasDerivAt G ((-2 : ℝ) • ricciTensorCLM I M x) t :=
    hasDerivAt_clm_apply₂.mpr fun a c ↦ by
      simpa only [smul_apply, smul_eq_mul, ricciTensorCLM_apply] using
        (hg.hasDerivAt_inner ht hgt x a c).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ (g r).toNondegenerateMetric_apply x a c)
  have hR_fam : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ metricScalarCurvature (g q.1) q.2) (U ×ˢ Set.univ) :=
    contMDiffOn_metricScalarCurvature_family hU hg.smooth
  have hR_deriv_all : (fun y ↦ deriv (fun r ↦ metricScalarCurvature (g r) y) t) =
      fun y ↦ laplaceBeltrami I Rfn y + 2 * bilinTensorNormSq I M (ricciTensorCLM I M y) :=
    funext fun y ↦ (hg.hasDerivAt_scalarCurvature hU ht hgt y).deriv
  let α' : TangentSpace I x →L[ℝ] ℝ :=
    mvfderiv I (fun y ↦ laplaceBeltrami I Rfn y +
      2 * bilinTensorNormSq I M (ricciTensorCLM I M y)) x
  have hα_deriv : HasDerivAt α α' t := by
    refine hasDerivAt_clm_apply.mpr fun v ↦ ?_
    have hcm : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) (minSmoothness ℝ 2)
        (uncurry fun r y ↦ metricScalarCurvature (g r) y) (t, x) :=
      (hR_fam.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le (by simp)
    have hd := hasDerivAt_mvfderiv_apply hcm v
    rwa [hR_deriv_all] at hd
  have hu_diff : DifferentiableAt ℝ u t :=
    (DifferentiableAt.clm_inverse_of_completeSpace hG_deriv.differentiableAt
      ((g t).toNondegenerateMetric.isStrong.isInvertible x)).clm_apply hα_deriv.differentiableAt
  have hsc_t : metricScalarCurvature (g t) = Rfn :=
    funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) hgt y
  have hut_eq : u t = mgradient I Rfn x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hinv := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v)
      (((g t).toNondegenerateMetric.isStrong.isInvertible x).self_apply_inverse (α t))
    have h1 : inner ℝ (u t) v = α t v := by
      change (g t).toNondegenerateMetric x (u t) v = _ at hinv
      rwa [(g t).toNondegenerateMetric_apply, hgt] at hinv
    rw [h1]; dsimp only [α]; rw [hsc_t, inner_mgradient]
  have hGu_eq : ∀ r : ℝ, G r (u r) (u t) = α r (u t) := fun r ↦
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (u t))
      (((g r).toNondegenerateMetric.isStrong.isInvertible x).self_apply_inverse (α r))
  have hd_Gu : HasDerivAt (fun r ↦ G r (u r) (u t))
      ((-2 : ℝ) * (leviCivitaConnection I M).ricciTensor x (u t) (u t) +
        inner ℝ (deriv u t) (u t)) t := by
    have h1 := (ContinuousLinearMap.apply ℝ ℝ (u t)).hasFDerivAt.comp_hasDerivAt t
      (hG_deriv.clm_apply hu_diff.hasDerivAt)
    refine h1.congr_deriv ?_
    simp only [ContinuousLinearMap.apply_apply, add_apply, smul_apply,
      smul_eq_mul, ricciTensorCLM_apply]
    dsimp only [G]
    rw [(g t).toNondegenerateMetric_apply, hgt]
  have hd_αut : HasDerivAt (fun r ↦ α r (u t)) (α' (u t)) t :=
    (ContinuousLinearMap.apply ℝ ℝ (u t)).hasFDerivAt.comp_hasDerivAt t hα_deriv
  have hdu_inner : inner ℝ (deriv u t) (u t) =
      α' (u t) + 2 * (leviCivitaConnection I M).ricciTensor x (u t) (u t) := by
    have heq := hd_Gu.unique (hd_αut.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ hGu_eq r))
    linarith
  have hd_pair : HasDerivAt (fun r ↦ α r (u r)) (α' (u t) + α t (deriv u t)) t :=
    hα_deriv.clm_apply hu_diff.hasDerivAt
  have hαt_du : α t (deriv u t) = inner ℝ (deriv u t) (u t) := by
    dsimp only [α]; rw [hsc_t, ← inner_mgradient, ← hut_eq, real_inner_comm]
  have hα'_split : α' (u t) =
      mvfderiv I (laplaceBeltrami I Rfn) x (mgradient I Rfn x) +
        2 * mvfderiv I (fun y ↦ bilinTensorNormSq I M (ricciTensorCLM I M y)) x
          (mgradient I Rfn x) := by
    have h1 : MDiffAt (laplaceBeltrami I Rfn) x :=
      (contMDiff_laplaceBeltrami (n := 1) (m := ∞) (k := ∞) (by simp) (by simp)
        (((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp))
        ).mdifferentiable (by simp) x
    have h2 : MDiffAt (fun y ↦ 2 * bilinTensorNormSq I M (ricciTensorCLM I M y)) x :=
      ((contMDiff_const.mul (contMDiff_bilinTensorNormSq (contMDiff_ricciTensorCLM I M))
        ).mdifferentiable (by simp) x)
    have hadd := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (mgradient I Rfn x))
      (mvfderiv_fun_add h1 h2)
    have hmul := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (mgradient I Rfn x))
      (mvfderiv_const_smul_field
        (fun y ↦ bilinTensorNormSq I M (ricciTensorCLM I M y)) x (2 : ℝ))
    simp only [add_apply, smul_apply, smul_eq_mul] at hadd hmul
    dsimp only [α']; rw [hut_eq, hadd]
    have : (fun y ↦ (2 : ℝ) * bilinTensorNormSq I M (ricciTensorCLM I M y)) =
        (2 : ℝ) • fun y ↦ bilinTensorNormSq I M (ricciTensorCLM I M y) := by ext y; simp
    rw [this, hmul]
  have hboch := laplaceBeltrami_norm_sq_mgradient
    (leviCivitaConnection I M).contMDiff_scalarCurvature x b
  refine (hd_pair.congr_of_eventuallyEq (Eventually.of_forall fun r ↦
    metricGradScalarNormSq_eq_inverse (g r) x)).congr_deriv ?_
  rw [hαt_du, hdu_inner, hα'_split, hut_eq]
  linarith

end GradScalarEvolution

/-! ### 3. Hamilton 1982, Theorem 11.1 (Gradient Estimate for Scalar Curvature) -/

section GradientEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]

/-- Pure real-algebra dominance bound for Hamilton's Theorem 11.1 reaction term. -/
private theorem rpow_dominance_bound {δ C₀ η' B r z : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hC₀ : 0 < C₀) (hη : 0 < η') (hr : 0 < r)
    (hB : 1800 * C₀ * max 1 ((900 * C₀ / η') ^ (1 / δ)) ≤ B)
    (hz : z ≤ C₀ * r ^ (2 - δ)) :
    1200 * r * z ≤ (4 / 3 : ℝ) * η' * r ^ 3 + (2 / 3 : ℝ) * B * r ^ 2 := by
  have h1200 : 1200 * r * z ≤ 1200 * C₀ * r ^ (3 - δ) := calc
    1200 * r * z ≤ 1200 * r * (C₀ * r ^ (2 - δ)) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    _ = 1200 * C₀ * (r ^ (1 : ℝ) * r ^ (2 - δ)) := by rw [Real.rpow_one]; ring
    _ = 1200 * C₀ * r ^ (3 - δ) := by rw [← Real.rpow_add hr]; congr 2; ring
  set Rstar : ℝ := max 1 ((900 * C₀ / η') ^ (1 / δ))
  have hB_pos : 0 < B :=
    lt_of_lt_of_le (mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) hB
  by_cases hbig : Rstar ≤ r
  · have hRδ : 900 * C₀ / η' ≤ r ^ δ := by
      have h1 := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hbig) hδ0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ0.ne', Real.rpow_one] at h1
    have hmul := mul_le_mul_of_nonneg_right hRδ
      (by positivity : (0 : ℝ) ≤ (4 / 3 : ℝ) * η' * r ^ (3 - δ))
    have hlhs : 900 * C₀ / η' * ((4 / 3 : ℝ) * η' * r ^ (3 - δ)) =
        1200 * C₀ * r ^ (3 - δ) := by field_simp [hη.ne']; ring
    have hrhs : r ^ δ * ((4 / 3 : ℝ) * η' * r ^ (3 - δ)) = (4 / 3 : ℝ) * η' * r ^ 3 := calc
      r ^ δ * ((4 / 3 : ℝ) * η' * r ^ (3 - δ))
          = (4 / 3 : ℝ) * η' * (r ^ δ * r ^ (3 - δ)) := by ring
      _ = (4 / 3 : ℝ) * η' * r ^ ((3 : ℕ) : ℝ) := by
          rw [← Real.rpow_add hr]; congr 2; norm_num
      _ = (4 / 3 : ℝ) * η' * r ^ 3 := by rw [Real.rpow_natCast]
    linarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) * B * r ^ 2 by positivity]
  · push Not at hbig
    have hR1mδ_1 : r ^ (1 - δ) ≤ Rstar ^ (1 - δ) :=
      Real.rpow_le_rpow hr.le hbig.le (by linarith)
    have hR1mδ_2 : Rstar ^ (1 - δ) ≤ Rstar := by
      have h := Real.rpow_le_rpow_of_exponent_le (le_max_left 1 ((900 * C₀ / η') ^ (1 / δ)))
        (by linarith : (1 : ℝ) - δ ≤ 1)
      rwa [Real.rpow_one] at h
    have h3mδ : r ^ (3 - δ) = r ^ 2 * r ^ (1 - δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr]; congr 1; push_cast; ring
    have h1 : 1200 * C₀ * (r ^ 2 * r ^ (1 - δ)) ≤ 1200 * C₀ * (r ^ 2 * Rstar) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_trans hR1mδ_1 hR1mδ_2) (sq_nonneg _)) (by positivity)
    rw [h3mδ] at h1200
    have hη0 : (0 : ℝ) ≤ (4 / 3 : ℝ) * η' * r ^ 3 := by positivity
    nlinarith [sq_nonneg r]

/-- Pure real-algebra perfect-square inequality for Hessian-gradient cancellation. -/
private theorem hess_cancel_ineq {r H2 hw g0 : ℝ} (hr : 0 < r) (hH2 : 0 ≤ H2) (hg0 : 0 ≤ g0)
    (hcs : hw ^ 2 ≤ H2 * g0 ^ 2) :
    -2 * r⁻¹ * H2 + 2 * r⁻¹ ^ 2 * (2 * hw) - 2 * r⁻¹ ^ 3 * g0 ^ 2 ≤ 0 := by
  have hnum : -r ^ 2 * H2 + 2 * r * hw - g0 ^ 2 ≤ 0 := by
    rcases eq_or_lt_of_le hg0 with h0 | hpos
    · rw [← h0] at hcs ⊢
      have hhw0 : hw = 0 := by nlinarith [sq_nonneg hw]
      rw [hhw0]; nlinarith [sq_nonneg r]
    · have hsq : 0 ≤ g0 ^ 2 * (r ^ 2 * H2 - 2 * r * hw + g0 ^ 2) := by
        nlinarith [sq_nonneg (r * hw - g0 ^ 2), mul_le_mul_of_nonneg_left hcs (sq_nonneg r)]
      nlinarith [nonneg_of_mul_nonneg_right hsq (sq_pos_of_pos hpos)]
  have hfac : -2 * r⁻¹ * H2 + 2 * r⁻¹ ^ 2 * (2 * hw) - 2 * r⁻¹ ^ 3 * g0 ^ 2 =
      (2 / r ^ 3) * (-r ^ 2 * H2 + 2 * r * hw - g0 ^ 2) := by field_simp [hr.ne']
  rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum

/-- Pure real-algebra Young/Cauchy-Schwarz inequality for the cross term `4 R⁻¹ dZ(∇R)`. -/
private theorem cross_cs_ineq {r Nk z0 a c : ℝ} (hr : 0 < r) (hNk : 0 ≤ Nk) (hz0 : 0 ≤ z0)
    (hcs : a ^ 2 ≤ Nk * z0) :
    4 * r⁻¹ * (2 * a * c) ≤ 300 * Nk + (16 / (300 * r ^ 2)) * z0 * c ^ 2 := by
  have hpoly : 2400 * r * (a * c) ≤ 90000 * r ^ 2 * Nk + 16 * z0 * c ^ 2 := by
    rcases eq_or_lt_of_le hz0 with hZ0 | hZpos
    · rw [← hZ0] at hcs ⊢
      have ha0 : a = 0 := by nlinarith [sq_nonneg a]
      rw [ha0]; nlinarith [sq_nonneg r]
    · have hsq : 0 ≤ z0 * (90000 * r ^ 2 * Nk - 2400 * r * (a * c) + 16 * z0 * c ^ 2) := by
        nlinarith [sq_nonneg (300 * r * a - 4 * z0 * c),
          mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 90000 * r ^ 2)]
      linarith [nonneg_of_mul_nonneg_right hsq hZpos]
  have hfac : 300 * Nk + (16 / (300 * r ^ 2)) * z0 * c ^ 2 - 4 * r⁻¹ * (2 * a * c) =
      (90000 * r ^ 2 * Nk + 16 * z0 * c ^ 2 - 2400 * r * (a * c)) / (300 * r ^ 2) := by
    field_simp [hr.ne']; ring
  linarith [div_nonneg (sub_nonneg.mpr hpoly) (by positivity : (0 : ℝ) ≤ 300 * r ^ 2)]

/-- Pure real-algebra final combination for Hamilton's Theorem 11.1 PDE inequality. -/
private theorem grad_pde_algebraic_combine
    {r g0 z0 S2 H2 N LG LR LZ dZv iGR C3 η' B : ℝ}
    (hr : 0 < r) (hg0 : 0 ≤ g0) (hz0 : 0 ≤ z0) (hη_pos : 0 < η') (hη_le : η' ≤ 1 / 4)
    (hB_nn : 0 ≤ B) (hZ_eq : z0 = S2 - r ^ 2 / 3) (hZ_le : z0 ≤ r ^ 2)
    (hhess : -2 * r⁻¹ * H2 + 2 * r⁻¹ ^ 2 * iGR - 2 * r⁻¹ ^ 3 * g0 ^ 2 ≤ 0)
    (hcross : 4 * r⁻¹ * dZv ≤ 300 * N + (16 / (300 * r ^ 2)) * z0 * g0)
    (hbianchi : (1 / 108 : ℝ) * g0 ≤ N)
    (h3d : (26 / 3 : ℝ) * r * S2 - 8 * C3 - 2 * r ^ 3 ≤ 4 * r * z0)
    (hdom : 1200 * r * z0 ≤ (4 / 3 : ℝ) * η' * r ^ 3 + (2 / 3 : ℝ) * B * r ^ 2) :
    ((LG - 2 * H2 + 4 * (dZv + (2 / 3 : ℝ) * r * g0)) * r - g0 * (LR + 2 * S2)) / r ^ 2 +
      300 * (LZ - 2 * N + (26 / 3 : ℝ) * r * S2 - 8 * C3 - 2 * r ^ 3) -
      η' * (2 * r * (LR + 2 * S2)) - B * (LR + 2 * S2) ≤
    g0 * (-r⁻¹ ^ 2 * LR + 2 * r⁻¹ ^ 3 * g0) + 2 * (-r⁻¹ ^ 2) * iGR + r⁻¹ * LG +
      300 * LZ - η' * (2 * r * LR + 2 * g0) - B * LR := by
  have hS2_eq : S2 = z0 + r ^ 2 / 3 := by linarith
  have hS2_ge : r ^ 2 / 3 ≤ S2 := by linarith
  have hZG_nn : 0 ≤ 2 * r⁻¹ ^ 2 * g0 * z0 := by positivity
  have hZdiv_le : (16 / (300 * r ^ 2)) * z0 * g0 ≤ (16 / 300 : ℝ) * g0 := by
    have hmul := mul_le_mul_of_nonneg_right hZ_le
      (by positivity : (0 : ℝ) ≤ (16 / (300 * r ^ 2)) * g0)
    have hrhs : r ^ 2 * ((16 / (300 * r ^ 2)) * g0) = (16 / 300 : ℝ) * g0 := by
      field_simp [hr.ne']
    linarith
  have hG_coeff : (2 + 16 / 300 + 2 * η' - 300 / 108) * g0 ≤ 0 := by nlinarith
  have halg :
      ((LG - 2 * H2 + 4 * (dZv + (2 / 3 : ℝ) * r * g0)) * r - g0 * (LR + 2 * S2)) / r ^ 2 +
      300 * (LZ - 2 * N + (26 / 3 : ℝ) * r * S2 - 8 * C3 - 2 * r ^ 3) -
      η' * (2 * r * (LR + 2 * S2)) - B * (LR + 2 * S2) -
      (g0 * (-r⁻¹ ^ 2 * LR + 2 * r⁻¹ ^ 3 * g0) + 2 * (-r⁻¹ ^ 2) * iGR + r⁻¹ * LG +
        300 * LZ - η' * (2 * r * LR + 2 * g0) - B * LR) =
      (-2 * r⁻¹ * H2 + 2 * r⁻¹ ^ 2 * iGR - 2 * r⁻¹ ^ 3 * g0 ^ 2) +
      (4 * r⁻¹ * dZv - 300 * N) + (-300 * N + (2 + 2 * η') * g0) - 2 * r⁻¹ ^ 2 * g0 * z0 +
      300 * ((26 / 3 : ℝ) * r * S2 - 8 * C3 - 2 * r ^ 3) - 4 * η' * r * S2 - 2 * B * S2 := by
    rw [hS2_eq]; field_simp [hr.ne']; ring
  have h1 : 300 * ((26 / 3 : ℝ) * r * S2 - 8 * C3 - 2 * r ^ 3) ≤ 1200 * r * z0 := by linarith
  have h2 : (4 / 3 : ℝ) * η' * r ^ 3 ≤ 4 * η' * r * S2 := by nlinarith [mul_pos hη_pos hr]
  have h3 : (2 / 3 : ℝ) * B * r ^ 2 ≤ 2 * B * S2 := by nlinarith
  linarith

omit [I.Boundaryless] [CompactSpace M] in
/-- Expansion of `Δ F` for `F = |∇R|² / R + 300 |Ric°|² - η' R² - B R` where `R > 0`. -/
private theorem laplaceBeltrami_grad_test_fn
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {η' B : ℝ} (hR_pos : ∀ z : M, 0 < (leviCivitaConnection I M).scalarCurvature z) (y : M) :
    let Rfn := (leviCivitaConnection I M).scalarCurvature
    let Gfn := fun z ↦ ‖mgradient I Rfn z‖ ^ 2
    let Zfn := fun z ↦ bilinTensorNormSq I M (tracelessRicciCLM I M z)
    laplaceBeltrami I
        (fun z ↦ Gfn z / Rfn z + 300 * Zfn z - η' * Rfn z ^ 2 - B * Rfn z) y =
      Gfn y * (-(Rfn y)⁻¹ ^ 2 * laplaceBeltrami I Rfn y + 2 * (Rfn y)⁻¹ ^ 3 * Gfn y) +
        2 * (-(Rfn y)⁻¹ ^ 2) * inner ℝ (mgradient I Gfn y) (mgradient I Rfn y) +
        (Rfn y)⁻¹ * laplaceBeltrami I Gfn y + 300 * laplaceBeltrami I Zfn y -
        η' * (2 * Rfn y * laplaceBeltrami I Rfn y + 2 * Gfn y) - B * laplaceBeltrami I Rfn y := by
  dsimp only
  let Rfn : M → ℝ := (leviCivitaConnection I M).scalarCurvature
  let Gfn : M → ℝ := fun z ↦ ‖mgradient I Rfn z‖ ^ 2
  let Zfn : M → ℝ := fun z ↦ bilinTensorNormSq I M (tracelessRicciCLM I M z)
  have hRy : 0 < Rfn y := hR_pos y
  have hR_inf := (leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)
  have hR_c2 : ContMDiff I 𝓘(ℝ) 2 Rfn := hR_inf.of_le (by simp)
  have hG_c2 : ContMDiff I 𝓘(ℝ) 2 Gfn := contMDiff_norm_sq_mgradient_two hR_inf
  have hZ_c2 : ContMDiff I 𝓘(ℝ) 2 Zfn :=
    (contMDiff_bilinTensorNormSq contMDiff_tracelessRicciCLM).of_le (by simp)
  have hinv_c2 : ContDiffOn ℝ 2 (fun r : ℝ ↦ r⁻¹) (Ioi 0) :=
    fun r hr ↦ (contDiffAt_inv ℝ (ne_of_gt hr)).contDiffWithinAt
  have hRinv_c2 : ContMDiff I 𝓘(ℝ) 2 (fun z ↦ (Rfn z)⁻¹) := fun z ↦
    (contDiffAt_inv ℝ (hR_pos z).ne').contMDiffAt.comp z (hR_c2 z)
  have hRsq_c2 : ContMDiff I 𝓘(ℝ) 2 (fun z ↦ Rfn z ^ 2) := hR_c2.pow 2
  have hlap_Rinv : laplaceBeltrami I (fun z ↦ (Rfn z)⁻¹) y =
      -(Rfn y)⁻¹ ^ 2 * laplaceBeltrami I Rfn y + 2 * (Rfn y)⁻¹ ^ 3 * Gfn y := by
    have hd1 : deriv (fun r : ℝ ↦ r⁻¹) (Rfn y) = -(Rfn y)⁻¹ ^ 2 := by
      rw [(hasDerivAt_inv hRy.ne').deriv]; field_simp [hRy.ne']
    have hd2 : deriv (deriv (fun r : ℝ ↦ r⁻¹)) (Rfn y) = 2 * (Rfn y)⁻¹ ^ 3 := by
      have heq : deriv (fun r : ℝ ↦ r⁻¹) =ᶠ[𝓝 (Rfn y)] fun r : ℝ ↦ -(r ^ 2)⁻¹ :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hRy) fun r (hr : 0 < r) ↦
          (hasDerivAt_inv hr.ne').deriv
      rw [heq.deriv_eq]
      have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * Rfn y) (Rfn y) := by
        simpa using (hasDerivAt_pow 2 (Rfn y))
      have h2 : HasDerivAt (fun r : ℝ ↦ -(r ^ 2)⁻¹)
          (-(-(2 * Rfn y) / (Rfn y ^ 2) ^ 2)) (Rfn y) := (hsq.inv (pow_ne_zero 2 hRy.ne')).neg
      rw [h2.deriv]; field_simp [hRy.ne']
    rw [show (fun z ↦ (Rfn z)⁻¹) = (fun r : ℝ ↦ r⁻¹) ∘ Rfn from rfl,
      laplaceBeltrami_comp I isOpen_Ioi hinv_c2 hR_c2 hR_pos y, hd1, hd2]
  have hgrad_Rinv :
      mgradient I (fun z ↦ (Rfn z)⁻¹) y = (-(Rfn y)⁻¹ ^ 2) • mgradient I Rfn y := by
    have hd1 : HasDerivAt (fun r : ℝ ↦ r⁻¹) (-(Rfn y)⁻¹ ^ 2) (Rfn y) :=
      (hasDerivAt_inv hRy.ne').congr_deriv (by field_simp [hRy.ne'])
    rw [show (fun z ↦ (Rfn z)⁻¹) = (fun r : ℝ ↦ r⁻¹) ∘ Rfn from rfl,
      mgradient_comp_deriv hd1.differentiableAt (hR_c2.mdifferentiableAt (by simp)), hd1.deriv]
  have hlap_GR : laplaceBeltrami I (fun z ↦ Gfn z / Rfn z) y =
      Gfn y * (-(Rfn y)⁻¹ ^ 2 * laplaceBeltrami I Rfn y + 2 * (Rfn y)⁻¹ ^ 3 * Gfn y) +
      2 * (-(Rfn y)⁻¹ ^ 2) * inner ℝ (mgradient I Gfn y) (mgradient I Rfn y) +
      (Rfn y)⁻¹ * laplaceBeltrami I Gfn y := by
    rw [show (fun z ↦ Gfn z / Rfn z) = Gfn * fun z ↦ (Rfn z)⁻¹ from
        funext fun z ↦ div_eq_mul_inv _ _,
      laplaceBeltrami_mul I hG_c2 hRinv_c2 y, hlap_Rinv, hgrad_Rinv, real_inner_smul_right]; ring
  have hlap_Rsq : laplaceBeltrami I (fun z ↦ Rfn z ^ 2) y =
      2 * Rfn y * laplaceBeltrami I Rfn y + 2 * Gfn y := by
    rw [show (fun z ↦ Rfn z ^ 2) = Rfn * Rfn from funext fun z ↦ sq _,
      laplaceBeltrami_mul I hR_c2 hR_c2 y, real_inner_self_eq_norm_sq]
    dsimp only [Gfn]; ring
  have hGR_c2 : ContMDiff I 𝓘(ℝ) 2 (fun z ↦ Gfn z / Rfn z) :=
    contMDiff_div_pos_two hG_c2 hR_c2 hR_pos
  have h300Z : ContMDiff I 𝓘(ℝ) 2 ((300 : ℝ) • Zfn) :=
    (contMDiff_const (c := (300 : ℝ))).mul hZ_c2
  have hηR2 : ContMDiff I 𝓘(ℝ) 2 (η' • fun z ↦ Rfn z ^ 2) :=
    (contMDiff_const (c := η')).mul hRsq_c2
  have hBR : ContMDiff I 𝓘(ℝ) 2 (B • Rfn) := (contMDiff_const (c := B)).mul hR_c2
  have h1 := laplaceBeltrami_sub I ((hGR_c2.add h300Z).sub hηR2) hBR y
  have h2 := laplaceBeltrami_sub I (hGR_c2.add h300Z) hηR2 y
  have h3 := laplaceBeltrami_add I hGR_c2 h300Z y
  have h4 := laplaceBeltrami_smul I (300 : ℝ) hZ_c2 y
  have h5 := laplaceBeltrami_smul I η' hRsq_c2 y
  have h6 := laplaceBeltrami_smul I B hR_c2 y
  change laplaceBeltrami I
    ((fun x ↦ ((fun z ↦ Gfn z / Rfn z) + (300 : ℝ) • Zfn) x -
      (η' • fun z ↦ Rfn z ^ 2) x) - B • Rfn) y = _
  rw [h1, show (fun x ↦ ((fun z ↦ Gfn z / Rfn z) + (300 : ℝ) • Zfn) x -
      (η' • fun z ↦ Rfn z ^ 2) x) =
      ((fun z ↦ Gfn z / Rfn z) + (300 : ℝ) • Zfn) - η' • fun z ↦ Rfn z ^ 2 from rfl,
    h2, h3, h4, h5, h6, hlap_GR, hlap_Rsq]

omit [I.Boundaryless] [CompactSpace M] in
/-- Pointwise differential inequality for Hamilton's Theorem 11.1 test function
`F = |∇R|² / R + 300 |Ric°|² - η' R² - B R`. -/
private theorem grad_estimate_test_pde_le
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : finrank ℝ E = 3) {ε_p δ C₀ η' B : ℝ}
    (hε0 : 0 ≤ ε_p) (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hC₀ : 0 < C₀)
    (hη_pos : 0 < η') (hη_le : η' ≤ 1 / 4)
    (hB_ge : 1800 * C₀ * max 1 ((900 * C₀ / η') ^ (1 / δ)) ≤ B)
    (hR_pos : ∀ z : M, 0 < (leviCivitaConnection I M).scalarCurvature z)
    (y : M)
    (hpinch_y : ∀ v : TangentSpace I y,
      ε_p * (leviCivitaConnection I M).scalarCurvature y * inner ℝ v v ≤
        (leviCivitaConnection I M).ricciTensor y v v)
    (hZ_bound : bilinTensorNormSq I M (tracelessRicciCLM I M y) ≤
      C₀ * (leviCivitaConnection I M).scalarCurvature y ^ (2 - δ)) :
    let Rfn : M → ℝ := (leviCivitaConnection I M).scalarCurvature
    let Gfn : M → ℝ := fun z ↦ ‖mgradient I Rfn z‖ ^ 2
    let Zfn : M → ℝ := fun z ↦ bilinTensorNormSq I M (tracelessRicciCLM I M z)
    let bv := stdOrthonormalBasis ℝ (TangentSpace I y)
    let S2 := bilinTensorNormSq I M (ricciTensorCLM I M y)
    let dG := laplaceBeltrami I Gfn y -
      2 * ∑ i, ∑ j, hessian I Rfn y (bv i) (bv j) ^ 2 +
      4 * mvfderiv I (fun z ↦ bilinTensorNormSq I M (ricciTensorCLM I M z)) y (mgradient I Rfn y)
    let dR := laplaceBeltrami I Rfn y + 2 * S2
    let dZ := laplaceBeltrami I Zfn y -
      2 * ∑ k, bilinTensorNormSq I M (bilinTensorConn I M (tracelessRicciCLM I M) y (bv k)) +
      (26 / 3 : ℝ) * Rfn y * S2 - 8 * ricciCubeTrace (I := I) y bv - 2 * Rfn y ^ 3
    (dG * Rfn y - Gfn y * dR) / Rfn y ^ 2 + 300 * dZ -
      η' * (2 * Rfn y * dR) - B * dR ≤
    laplaceBeltrami I (fun z ↦ Gfn z / Rfn z + 300 * Zfn z - η' * Rfn z ^ 2 - B * Rfn z) y := by
  dsimp only
  let Rfn : M → ℝ := (leviCivitaConnection I M).scalarCurvature
  let Gfn : M → ℝ := fun z ↦ ‖mgradient I Rfn z‖ ^ 2
  let Zfn : M → ℝ := fun z ↦ bilinTensorNormSq I M (tracelessRicciCLM I M z)
  let bv := stdOrthonormalBasis ℝ (TangentSpace I y)
  let S2 := bilinTensorNormSq I M (ricciTensorCLM I M y)
  let H2 := ∑ i, ∑ j, hessian I Rfn y (bv i) (bv j) ^ 2
  let N := ∑ k, bilinTensorNormSq I M (bilinTensorConn I M (tracelessRicciCLM I M) y (bv k))
  have hRy : 0 < Rfn y := hR_pos y
  have hR_inf := (leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)
  have hR_c2 : ContMDiff I 𝓘(ℝ) 2 Rfn := hR_inf.of_le (by simp)
  have hZ_c2 : ContMDiff I 𝓘(ℝ) 2 Zfn :=
    (contMDiff_bilinTensorNormSq contMDiff_tracelessRicciCLM).of_le (by simp)
  have hlap_F := laplaceBeltrami_grad_test_fn (η' := η') (B := B) hR_pos y
  have hZ_eq_S2 : Zfn y = S2 - Rfn y ^ 2 / 3 := bilinTensorNormSq_tracelessRicci (I := I) hdim y
  have hdS2 : mvfderiv I (fun z ↦ bilinTensorNormSq I M (ricciTensorCLM I M z)) y
        (mgradient I Rfn y) =
      mvfderiv I Zfn y (mgradient I Rfn y) + (2 / 3 : ℝ) * Rfn y * Gfn y := by
    have hfn : (fun z : M ↦ bilinTensorNormSq I M (ricciTensorCLM I M z)) =
        fun z : M ↦ Zfn z + Rfn z ^ 2 / 3 := funext fun z ↦ by
      have hz := bilinTensorNormSq_tracelessRicci (I := I) (M := M) hdim z
      dsimp only [Zfn, Rfn]; linarith
    rw [hfn]
    have hZ_md : MDifferentiableAt I 𝓘(ℝ) Zfn y := hZ_c2.mdifferentiable (by simp) y
    have hR23_md : MDifferentiableAt I 𝓘(ℝ) (fun z : M ↦ Rfn z ^ 2 / 3) y := by
      rw [show (fun z : M ↦ Rfn z ^ 2 / 3) =
          (fun z : M ↦ Rfn z ^ 2) * fun _ ↦ (1 / 3 : ℝ) from
        funext fun z ↦ div_eq_mul_one_div _ _]
      exact ((hR_c2.pow 2).mul contMDiff_const).mdifferentiable (by simp) y
    have hadd := congrArg (fun L : TangentSpace I y →L[ℝ] ℝ ↦ L (mgradient I Rfn y))
      (mvfderiv_fun_add hZ_md hR23_md)
    have hR23_d : mvfderiv I (fun z : M ↦ Rfn z ^ 2 / 3) y (mgradient I Rfn y) =
        (2 / 3 : ℝ) * Rfn y * Gfn y := by
      rw [← inner_mgradient]
      have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 3) ((2 / 3 : ℝ) * Rfn y) (Rfn y) := by
        refine ((hasDerivAt_pow 2 (Rfn y)).div_const 3).congr_deriv ?_; ring
      rw [show (fun z : M ↦ Rfn z ^ 2 / 3) = (fun r : ℝ ↦ r ^ 2 / 3) ∘ Rfn from rfl,
        mgradient_comp_deriv hd.differentiableAt (hR_c2.mdifferentiable (by simp) y),
        hd.deriv, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [add_apply] at hadd; rw [hadd, hR23_d]
  have hhess_cancel :
      -2 * (Rfn y)⁻¹ * H2 +
        2 * (Rfn y)⁻¹ ^ 2 * inner ℝ (mgradient I Gfn y) (mgradient I Rfn y) -
        2 * (Rfn y)⁻¹ ^ 3 * Gfn y ^ 2 ≤ 0 := by
    have hdG : inner ℝ (mgradient I Gfn y) (mgradient I Rfn y) =
        2 * hessian I Rfn y (mgradient I Rfn y) (mgradient I Rfn y) := by
      rw [inner_mgradient]; exact mvfderiv_norm_sq_mgradient hR_inf y (mgradient I Rfn y)
    have hcs : hessian I Rfn y (mgradient I Rfn y) (mgradient I Rfn y) ^ 2 ≤ H2 * Gfn y ^ 2 := by
      have h := hessian_self_sq_le hR_c2 y bv (mgradient I Rfn y)
      have h4 : ‖mgradient I Rfn y‖ ^ 4 = Gfn y ^ 2 := by dsimp only [Gfn]; ring
      linarith
    rw [hdG]
    exact hess_cancel_ineq hRy
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _) hcs
  have hcross_cs :
      4 * (Rfn y)⁻¹ * mvfderiv I Zfn y (mgradient I Rfn y) ≤
        300 * N + (16 / (300 * Rfn y ^ 2)) * Zfn y * Gfn y := by
    rw [← inner_mgradient, ← bv.sum_inner_mul_inner (mgradient I Zfn y) (mgradient I Rfn y)]
    have hG_sum : Gfn y = ∑ k, inner ℝ (mgradient I Rfn y) (bv k) ^ 2 := by
      dsimp only [Gfn]; rw [← bv.sum_sq_inner_right]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]
    rw [hG_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdZk : inner ℝ (mgradient I Zfn y) (bv k) =
        2 * bilinTensorInner I M (bilinTensorConn I M (tracelessRicciCLM I M) y (bv k))
          (tracelessRicciCLM I M y) := by
      rw [inner_mgradient]; exact mvfderiv_tracelessRicciNormSq y (bv k)
    rw [hdZk, real_inner_comm (bv k)]
    exact cross_cs_ineq hRy (bilinTensorNormSq_nonneg I M _) (bilinTensorNormSq_nonneg I M _)
      (bilinTensorInner_sq_le _ _)
  obtain ⟨hS2_le, _, _, h3d_react⟩ := ricci_reaction_3d_bounds hdim hε0 y bv hRy hpinch_y
  have hB_nn : 0 ≤ B := le_trans
    (mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _))) hB_ge
  have hZ_le_R2 : Zfn y ≤ Rfn y ^ 2 := by
    have h := hS2_le; have hr2 : 0 ≤ Rfn y ^ 2 := sq_nonneg _
    dsimp only [Zfn, S2, Rfn] at hZ_eq_S2 ⊢; linarith
  rw [hlap_F, hdS2]
  exact grad_pde_algebraic_combine hRy (sq_nonneg _) (bilinTensorNormSq_nonneg I M _)
    hη_pos hη_le hB_nn hZ_eq_S2 hZ_le_R2 hhess_cancel hcross_cs
    (norm_sq_mgradient_scalarCurvature_le_sum_deriv_tracelessRicci hdim y bv)
    (by rw [← hZ_eq_S2] at h3d_react; exact h3d_react)
    (rpow_dominance_bound hδ_pos hδ_lt hC₀ hη_pos hRy hB_ge hZ_bound)

/-- **Hamilton (1982), Theorem 11.1 (Gradient estimate for scalar curvature)**:
for a smooth 3D Ricci flow on `[0, T_max)` with strictly positive scalar curvature and pinched
Ricci curvature at `t = 0`, for every `η > 0` there exists `B > 0` such that
`|∇R|² ≤ η R³ + B R²` everywhere on `[0, T_max) × M`. -/
theorem IsSmoothRicciFlowOn.ricci_grad_scalar_bound_on_Ico (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T_max R₀ ε_p : ℝ} (hT : 0 < T_max) (hg : IsSmoothRicciFlowOn g (Ico 0 T_max))
    (hR₀ : 0 < R₀) (hε0 : 0 < ε_p) (hε3 : ε_p ≤ 1 / 3)
    (hR_init : ∀ x : M, R₀ ≤ metricScalarCurvature (g 0) x)
    (hpinch_init : ∀ x (v : TangentSpace I x),
      ε_p * metricScalarCurvature (g 0) x * (g 0).inner x v v ≤ metricRicciCLM (g 0) x v v)
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Ico 0 T_max, ∀ x : M,
      metricGradScalarNormSq (g t) x ≤
        η * metricScalarCurvature (g t) x ^ 3 + B * metricScalarCurvature (g t) x ^ 2 := by
  let η' : ℝ := min η (1 / 4)
  have hη'_pos : 0 < η' := lt_min hη (by norm_num)
  obtain ⟨C₀, hC₀, hδ_mem, hZ_all⟩ :=
    hg.ricci_pinching_improvement_on_Ico hdim hT hR₀ hε0 hε3 hR_init hpinch_init
  let δ : ℝ := min (1 / 16 : ℝ) (3 * ε_p ^ 2)
  have hR_pos_all : ∀ t ∈ Ico 0 T_max, ∀ x : M, R₀ ≤ metricScalarCurvature (g t) x :=
    fun t ht x ↦
      hg.scalarCurvature_ge_of_lower_bound_on_Ico ht.1 ht.2 hR_init t ⟨ht.1, le_rfl⟩ x
  have hpinch_all : ∀ t ∈ Ico 0 T_max, ∀ x (v : TangentSpace I x),
      ε_p * metricScalarCurvature (g t) x * (g t).inner x v v ≤ metricRicciCLM (g t) x v v :=
    fun t ht x v ↦ hg.ricci_pinching_preserved_on_Ico hdim ht.1 ht.2 hε0 hε3
      (fun y ↦ lt_of_lt_of_le hR₀ (hR_init y)) hpinch_init t ⟨ht.1, le_rfl⟩ x v
  let initFn : M → ℝ := fun x ↦
    metricGradScalarNormSq (g 0) x / metricScalarCurvature (g 0) x +
      300 * (metricRicciNormSq (g 0) x - metricScalarCurvature (g 0) x ^ 2 / 3)
  have hinit_cont : Continuous initFn := by
    have h0 : Continuous (fun x : M ↦ ((0 : ℝ), x)) := continuous_const.prodMk continuous_id
    have hm : ∀ x : M, (0, x) ∈ Ico 0 T_max ×ˢ (Set.univ : Set M) :=
      fun x ↦ ⟨left_mem_Ico.mpr hT, mem_univ x⟩
    have hG0 := (continuousOn_metricGradScalarNormSq_Ico hT hg.smooth).comp_continuous h0 hm
    have hR0 := (continuousOn_metricScalarCurvature_Ico hT hg.smooth).comp_continuous h0 hm
    have hRic0 := (continuousOn_metricRicciNormSq_Ico hT hg.smooth).comp_continuous h0 hm
    exact (hG0.div hR0 fun x ↦ (lt_of_lt_of_le hR₀ (hR_init x)).ne').add
      (continuous_const.mul (hRic0.sub ((hR0.pow 2).div_const 3)))
  obtain ⟨M₀, hM₀_nn, hM₀_ge⟩ :
      ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ x : M, initFn x ≤ M₀ := by
    by_cases hne : Nonempty M
    · obtain ⟨x0⟩ := hne
      obtain ⟨xm, _, hxm⟩ :=
        isCompact_univ.exists_isMaxOn ⟨x0, mem_univ x0⟩ hinit_cont.continuousOn
      exact ⟨max (initFn xm) 0, le_max_right _ _, fun x ↦
        le_trans (hxm (mem_univ x)) (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun x ↦ (hne ⟨x⟩).elim⟩
  let B_pde : ℝ := 1800 * C₀ * max 1 ((900 * C₀ / η') ^ (1 / δ))
  let B : ℝ := max B_pde (M₀ / R₀) + 1
  have hB_ge : B_pde ≤ B := le_trans (le_max_left _ _) (by linarith)
  have hB_pos : 0 < B :=
    lt_of_lt_of_le (mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) hB_ge
  refine ⟨B, hB_pos, fun b hb x ↦ ?_⟩
  let F : ℝ → M → ℝ := fun t y ↦
    metricGradScalarNormSq (g t) y / metricScalarCurvature (g t) y +
      300 * (metricRicciNormSq (g t) y - metricScalarCurvature (g t) y ^ 2 / 3) -
      η' * metricScalarCurvature (g t) y ^ 2 - B * metricScalarCurvature (g t) y
  have hF_le : F b x ≤ 0 := by
    let hgU : IsSmoothRicciFlowOn g (Ioo 0 T_max) := hg.mono Ioo_subset_Ico_self
    have hsub : Icc (0 : ℝ) b ×ˢ (Set.univ : Set M) ⊆ Ico 0 T_max ×ˢ Set.univ :=
      prod_mono (Icc_subset_Ico_right hb.2) subset_rfl
    have hR_cont := (continuousOn_metricScalarCurvature_Ico hT hg.smooth).mono hsub
    have hG_cont := (continuousOn_metricGradScalarNormSq_Ico hT hg.smooth).mono hsub
    have hRic_cont := (continuousOn_metricRicciNormSq_Ico hT hg.smooth).mono hsub
    have hF_cont : ContinuousOn (fun q : ℝ × M ↦ F q.1 q.2) (Icc 0 b ×ˢ Set.univ) :=
      (((hG_cont.div hR_cont fun q hq ↦ (lt_of_lt_of_le hR₀
          (hR_pos_all q.1 ⟨hq.1.1, lt_of_le_of_lt hq.1.2 hb.2⟩ q.2)).ne').add
        (continuousOn_const.mul (hRic_cont.sub ((hR_cont.pow 2).div_const 3)))).sub
        (continuousOn_const.mul (hR_cont.pow 2))).sub (continuousOn_const.mul hR_cont)
    let u_t : ℝ → M → ℝ := fun t y ↦
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
      let Rfn := (leviCivitaConnection I M).scalarCurvature
      let Gfn := fun z ↦ ‖mgradient I Rfn z‖ ^ 2
      let Zfn := fun z ↦ bilinTensorNormSq I M (tracelessRicciCLM I M z)
      let bv := stdOrthonormalBasis ℝ (TangentSpace I y)
      let S2 := bilinTensorNormSq I M (ricciTensorCLM I M y)
      let dG := laplaceBeltrami I Gfn y - 2 * ∑ i, ∑ j, hessian I Rfn y (bv i) (bv j) ^ 2 +
        4 * mvfderiv I (fun z ↦ bilinTensorNormSq I M (ricciTensorCLM I M z)) y
          (mgradient I Rfn y)
      let dR := laplaceBeltrami I Rfn y + 2 * S2
      let dZ := laplaceBeltrami I Zfn y -
        2 * ∑ k, bilinTensorNormSq I M (bilinTensorConn I M (tracelessRicciCLM I M) y (bv k)) +
        (26 / 3 : ℝ) * Rfn y * S2 - 8 * ricciCubeTrace (I := I) y bv - 2 * Rfn y ^ 3
      (dG * Rfn y - Gfn y * dR) / Rfn y ^ 2 + 300 * dZ - η' * (2 * Rfn y * dR) - B * dR
    have hbound := parabolic_upper_bound_of_le_laplaceBeltrami (g := g) hb.1
      (u := F) (u_t := u_t) (X := fun _ _ ↦ 0) (φ := fun _ ↦ 0) (φ' := fun _ ↦ 0)
      (F := fun _ _ ↦ 0) hF_cont (fun t ht ↦ ?_) (fun t ht y ↦ ?_) continuousOn_const
      (fun t _ ↦ hasDerivWithinAt_const t _ (0 : ℝ)) (fun y ↦ ?_) (fun _ _ ↦ le_rfl)
      (fun t ht y ↦ ?_) ⟨0, fun _ _ _ _ ↦ by simp⟩
    · exact hbound b ⟨hb.1, le_rfl⟩ x
    · let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
      have hR_inf := (leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)
      have hR_sm : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ metricScalarCurvature (g t) y) := by
        rw [show (fun y ↦ metricScalarCurvature (g t) y) =
            (leviCivitaConnection I M).scalarCurvature from
          funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y]
        exact hR_inf.of_le (by simp)
      have hG_sm : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ metricGradScalarNormSq (g t) y) := by
        rw [show (fun y ↦ metricGradScalarNormSq (g t) y) =
            fun y ↦ ‖mgradient I (leviCivitaConnection I M).scalarCurvature y‖ ^ 2 from
          funext fun y ↦ metricGradScalarNormSq_eq (g t) (fun _ _ _ ↦ rfl) y]
        exact contMDiff_norm_sq_mgradient_two hR_inf
      have hZ_sm : ContMDiff I 𝓘(ℝ) 2
          (fun y ↦ metricRicciNormSq (g t) y - metricScalarCurvature (g t) y ^ 2 / 3) := by
        rw [show (fun y ↦ metricRicciNormSq (g t) y - metricScalarCurvature (g t) y ^ 2 / 3) =
            fun y ↦ bilinTensorNormSq I M (tracelessRicciCLM I M y) from funext fun y ↦
            metricRicciNormSq_sub_scalarSq_div_three_eq (g t) (fun _ _ _ ↦ rfl) hdim y]
        exact (contMDiff_bilinTensorNormSq contMDiff_tracelessRicciCLM).of_le (by simp)
      have hGR_sm := contMDiff_div_pos_two hG_sm hR_sm fun y ↦
        lt_of_lt_of_le hR₀ (hR_pos_all t ⟨ht.1.le, lt_of_le_of_lt ht.2 hb.2⟩ y)
      exact ((hGR_sm.add (contMDiff_const.mul hZ_sm)).sub
        (contMDiff_const.mul (hR_sm.pow 2))).sub (contMDiff_const.mul hR_sm)
    · let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
      have ht_oo : t ∈ Ioo 0 T_max := ⟨ht.1, lt_of_le_of_lt ht.2 hb.2⟩
      have hGt := hgU.hasDerivAt_metricGradScalarNormSq isOpen_Ioo ht_oo (fun _ _ _ ↦ rfl) y
        (stdOrthonormalBasis ℝ (TangentSpace I y))
      have hRt := hgU.hasDerivAt_scalarCurvature isOpen_Ioo ht_oo (fun _ _ _ ↦ rfl) y
      have hZt := hgU.hasDerivAt_tracelessRicciNormSq_dim_three isOpen_Ioo ht_oo
        (fun _ _ _ ↦ rfl) hdim y (stdOrthonormalBasis ℝ (TangentSpace I y))
      have hRy_ne : metricScalarCurvature (g t) y ≠ 0 :=
        (lt_of_lt_of_le hR₀ (hR_pos_all t ⟨ht.1.le, lt_of_le_of_lt ht.2 hb.2⟩ y)).ne'
      have hF_d := (((hGt.div hRt hRy_ne).add (hZt.const_mul 300)).sub
        (((hasDerivAt_pow 2 (metricScalarCurvature (g t) y)).comp t hRt).const_mul η')).sub
        (hRt.const_mul B)
      refine hF_d.hasDerivWithinAt.congr_deriv ?_
      dsimp only [u_t]
      rw [metricGradScalarNormSq_eq (g t) (fun _ _ _ ↦ rfl) y,
        metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y]; ring
    · have h3 : M₀ ≤ B * metricScalarCurvature (g 0) y := calc
        M₀ = (M₀ / R₀) * R₀ := by field_simp [hR₀.ne']
        _ ≤ B * R₀ :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (by linarith)) hR₀.le
        _ ≤ B * metricScalarCurvature (g 0) y := mul_le_mul_of_nonneg_left (hR_init y) hB_pos.le
      dsimp only [F]; dsimp only [initFn] at hM₀_ge
      have hη_nn : (0 : ℝ) ≤ η' * metricScalarCurvature (g 0) y ^ 2 := by positivity
      linarith [hM₀_ge y]
    · let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
      have ht_ico : t ∈ Ico 0 T_max := ⟨ht.1.le, lt_of_le_of_lt ht.2 hb.2⟩
      have hR_pos_t : ∀ z : M, 0 < (leviCivitaConnection I M).scalarCurvature z := fun z ↦ by
        rw [← metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) z]
        exact lt_of_lt_of_le hR₀ (hR_pos_all t ht_ico z)
      have hpinch_y : ∀ v : TangentSpace I y,
          ε_p * (leviCivitaConnection I M).scalarCurvature y * inner ℝ v v ≤
            (leviCivitaConnection I M).ricciTensor y v v := fun v ↦ by
        have h := hpinch_all t ht_ico y v
        rwa [metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y,
          metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl) y, ricciTensorCLM_apply] at h
      have hZy : bilinTensorNormSq I M (tracelessRicciCLM I M y) ≤
          C₀ * (leviCivitaConnection I M).scalarCurvature y ^ (2 - δ) := by
        rw [← metricRicciNormSq_sub_scalarSq_div_three_eq (g t) (fun _ _ _ ↦ rfl) hdim y,
          ← metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y]
        exact hZ_all t ht_ico y
      have hFt_eq : F t = fun z ↦
          ‖mgradient I (leviCivitaConnection I M).scalarCurvature z‖ ^ 2 /
            (leviCivitaConnection I M).scalarCurvature z +
          300 * bilinTensorNormSq I M (tracelessRicciCLM I M z) -
          η' * (leviCivitaConnection I M).scalarCurvature z ^ 2 -
          B * (leviCivitaConnection I M).scalarCurvature z := funext fun z ↦ by
        dsimp only [F]
        rw [metricGradScalarNormSq_eq (g t) (fun _ _ _ ↦ rfl) z,
          metricRicciNormSq_sub_scalarSq_div_three_eq (g t) (fun _ _ _ ↦ rfl) hdim z,
          metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) z]
      dsimp only [u_t]; rw [hFt_eq, inner_zero_left, add_zero, add_zero]
      exact grad_estimate_test_pde_le hdim hε0.le hδ_mem.1
        (lt_trans hδ_mem.2 (by norm_num)) hC₀ hη'_pos (min_le_right _ _) hB_ge
        hR_pos_t y hpinch_y hZy
  have hRx_pos : 0 < metricScalarCurvature (g b) x := lt_of_lt_of_le hR₀ (hR_pos_all b hb x)
  have hZ_nn : 0 ≤ metricRicciNormSq (g b) x - metricScalarCurvature (g b) x ^ 2 / 3 := by
    let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g b).toRiemannianMetric⟩
    rw [metricRicciNormSq_sub_scalarSq_div_three_eq (g b) (fun _ _ _ ↦ rfl) hdim x]
    exact bilinTensorNormSq_nonneg I M _
  dsimp only [F] at hF_le
  have hmul := (div_le_iff₀ hRx_pos).mp (show
    metricGradScalarNormSq (g b) x / metricScalarCurvature (g b) x ≤
      η' * metricScalarCurvature (g b) x ^ 2 + B * metricScalarCurvature (g b) x by linarith)
  have hη_mono := mul_le_mul_of_nonneg_right (min_le_left η (1 / 4 : ℝ))
    (pow_nonneg hRx_pos.le 3)
  nlinarith

/-! ### 4. Hamilton 1982, Theorem 12.1 (Scalar Curvature Pinching / Oscillation Bound) -/

/-- **Hamilton (1982), Theorem 12.1 (Scalar curvature oscillation / pinching bound)**:
for a smooth 3D Ricci flow on `[0, T_max)` on a compact preconnected boundaryless 3-manifold `M`
with strictly positive scalar curvature and pinched Ricci curvature at `t = 0`, for every `β > 0`
there exists `R_thresh > 0` such that whenever `R(t, x) ≥ R_thresh`, every `y : M` satisfies
`(1 - β) * R(t, x) ≤ R(t, y)`. -/
theorem IsSmoothRicciFlowOn.ricci_pinching_oscillation_bound_on_Ico [PreconnectedSpace M]
    (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T_max R₀ ε_p : ℝ} (hT : 0 < T_max) (hg : IsSmoothRicciFlowOn g (Ico 0 T_max))
    (hR₀ : 0 < R₀) (hε0 : 0 < ε_p) (hε3 : ε_p ≤ 1 / 3)
    (hR_init : ∀ x : M, R₀ ≤ metricScalarCurvature (g 0) x)
    (hpinch_init : ∀ x (v : TangentSpace I x),
      ε_p * metricScalarCurvature (g 0) x * (g 0).inner x v v ≤ metricRicciCLM (g 0) x v v)
    {β : ℝ} (hβ : 0 < β) :
    ∃ R_thresh : ℝ, 0 < R_thresh ∧ ∀ t ∈ Ico 0 T_max, ∀ x y : M,
      R_thresh ≤ metricScalarCurvature (g t) x →
      (1 - β) * metricScalarCurvature (g t) x ≤ metricScalarCurvature (g t) y := by
  let β' : ℝ := min β (1 / 2)
  have hβ'_pos : 0 < β' := lt_min hβ (by norm_num)
  have hβ'_le : β' ≤ β := min_le_left _ _
  have h1mβ'_pos : 0 < 1 - β' := by linarith [min_le_right β (1 / 2 : ℝ)]
  let k_coef : ℝ := ε_p * (1 - β') / 2
  have hk_coef_pos : 0 < k_coef := by positivity
  let η : ℝ := β' ^ 2 * k_coef / (4 * Real.pi ^ 2)
  have hη_pos : 0 < η := by positivity
  obtain ⟨B, hB_pos, hgrad_all⟩ :=
    hg.ricci_grad_scalar_bound_on_Ico hdim hT hR₀ hε0 hε3 hR_init hpinch_init hη_pos
  let R_thresh : ℝ := B / η
  have hRth_pos : 0 < R_thresh := div_pos hB_pos hη_pos
  have hR_pos_all : ∀ t ∈ Ico 0 T_max, ∀ z : M, R₀ ≤ metricScalarCurvature (g t) z :=
    fun t ht z ↦
      hg.scalarCurvature_ge_of_lower_bound_on_Ico ht.1 ht.2 hR_init t ⟨ht.1, le_rfl⟩ z
  have hpinch_all : ∀ t ∈ Ico 0 T_max, ∀ z (v : TangentSpace I z),
      ε_p * metricScalarCurvature (g t) z * (g t).inner z v v ≤ metricRicciCLM (g t) z v v :=
    fun t ht z v ↦ hg.ricci_pinching_preserved_on_Ico hdim ht.1 ht.2 hε0 hε3
      (fun w ↦ lt_of_lt_of_le hR₀ (hR_init w)) hpinch_init t ⟨ht.1, le_rfl⟩ z v
  refine ⟨R_thresh, hRth_pos, fun t ht x y hRx ↦ ?_⟩
  let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
  let Rfn : M → ℝ := (leviCivitaConnection I M).scalarCurvature
  have hRfn_eq : ∀ z : M, metricScalarCurvature (g t) z = Rfn z := fun z ↦
    metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) z
  have hRfn_sm : ContMDiff I 𝓘(ℝ) ∞ Rfn :=
    (leviCivitaConnection I M).contMDiff_scalarCurvature
  obtain ⟨xm, _, hxm⟩ :=
    isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ hRfn_sm.continuous.continuousOn
  let R_max : ℝ := Rfn xm
  have hRmax_ge_x : Rfn x ≤ R_max := hxm (mem_univ x)
  have hRmax_ge_th : R_thresh ≤ R_max := le_trans hRx (by rw [hRfn_eq x]; exact hRmax_ge_x)
  have hRmax_pos : 0 < R_max := lt_of_lt_of_le hRth_pos hRmax_ge_th
  have hRmax_ge : ∀ z : M, Rfn z ≤ R_max := fun z ↦ hxm (mem_univ z)
  have hRfn_pos : ∀ z : M, 0 < Rfn z := fun z ↦ by
    rw [← hRfn_eq z]; exact lt_of_lt_of_le hR₀ (hR_pos_all t ht z)
  suffices hgoal : (1 - β') * R_max ≤ Rfn y by
    rw [hRfn_eq x, hRfn_eq y]
    have h1 : (1 - β) * Rfn x ≤ (1 - β') * Rfn x :=
      mul_le_mul_of_nonneg_right (by linarith) (hRfn_pos x).le
    have h2 : (1 - β') * Rfn x ≤ (1 - β') * R_max :=
      mul_le_mul_of_nonneg_left hRmax_ge_x h1mβ'_pos.le
    linarith
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hvy, hvn⟩ :=
    exists_riemannianExp_eq_and_enorm_eq_riemannianEDist_of_compactSpace (I := I) xm y
  let γ := maximalGeodesic I M xm v
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic_univ_of_compactSpace xm v
  have hf_cont : Continuous (fun s : ℝ ↦ Rfn (γ s)) := hRfn_sm.continuous.comp
    (continuousOn_univ.mp hgeo.isGeodesicCurveOn.contMDiffOn.continuousOn)
  have hf0 : Rfn (γ 0) = R_max := by
    dsimp only [γ]; rw [maximalGeodesic_zero (I := I) (M := M) xm v]
  have hf1 : Rfn (γ 1) = Rfn y := by dsimp only [γ]; rw [← riemannianExp_def xm v, hvy]
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | Rfn (γ s) ≤ (1 - β') * R_max}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hf_cont continuous_const)
  have hS_ne : S.Nonempty := ⟨1, right_mem_Icc.mpr zero_le_one, by rw [hf1]; exact hlt.le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let s₀ : ℝ := sInf S
  have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1.1 fun h0 ↦ by
    have hle := hs₀_mem.2; rw [← h0, hf0] at hle; nlinarith [mul_pos hβ'_pos hRmax_pos]
  have hs₀_le1 : s₀ ≤ 1 := hs₀_mem.1.2
  have hge_before : ∀ s ∈ Ico (0 : ℝ) s₀, (1 - β') * R_max < Rfn (γ s) := fun s hs ↦ by
    by_contra hnot; push Not at hnot
    linarith [csInf_le hS_bdd ⟨⟨hs.1, le_trans hs.2.le hs₀_le1⟩, hnot⟩, hs.2]
  have hge_Icc : ∀ s ∈ Icc (0 : ℝ) s₀, (1 - β') * R_max ≤ Rfn (γ s) := fun s hs ↦ by
    rcases lt_or_eq_of_le hs.2 with hlt_s | rfl
    · exact (hge_before s ⟨hs.1, hlt_s⟩).le
    · have h0 : Tendsto (fun n : ℕ ↦ s₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have htend : Tendsto (fun n : ℕ ↦ s₀ - s₀ / ((n : ℝ) + 2)) atTop (𝓝 s₀) := by
        simpa using tendsto_const_nhds.sub h0
      refine ge_of_tendsto (hf_cont.continuousAt.tendsto.comp htend)
        (Eventually.of_forall fun n ↦ (hge_before _ ?_).le)
      have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv_pos : 0 < s₀ / ((n : ℝ) + 2) := div_pos hs₀_pos hpos2
      have hdiv_lt : s₀ / ((n : ℝ) + 2) < s₀ := (div_lt_iff₀ hpos2).mpr (by nlinarith)
      exact ⟨by linarith, by linarith⟩
  have hfs₀ : Rfn (γ s₀) = (1 - β') * R_max :=
    le_antisymm hs₀_mem.2 (hge_Icc s₀ ⟨hs₀_pos.le, le_rfl⟩)
  let w : TangentSpace I xm := s₀ • v
  have hw_min : ‖w‖ₑ = riemannianEDist I xm (riemannianExp I M xm w) :=
    enorm_smul_eq_riemannianEDist_of_minimizing (hvy ▸ hvn) hs₀_pos.le hs₀_le1
  have hgeo_w (τ : ℝ) : maximalGeodesic I M xm w τ = γ (s₀ * τ) := by
    dsimp only [γ, w]
    rw [← riemannianExp_smul xm (s₀ • v) τ, ← riemannianExp_smul xm v (s₀ * τ),
      smul_smul, mul_comm]
  have hRic_w : ∀ τ ∈ Icc (0 : ℝ) 1,
      ((finrank ℝ E : ℝ) - 1) * (k_coef * R_max) *
        ‖curveVelocity I (maximalGeodesic I M xm w) τ‖ ^ 2 ≤
      (leviCivitaConnection I M).ricciTensor (maximalGeodesic I M xm w τ)
        (curveVelocity I (maximalGeodesic I M xm w) τ)
        (curveVelocity I (maximalGeodesic I M xm w) τ) := fun τ hτ ↦ by
    have hRτ : (1 - β') * R_max ≤ Rfn (maximalGeodesic I M xm w τ) := by
      rw [hgeo_w τ]
      exact hge_Icc (s₀ * τ) ⟨mul_nonneg hs₀_pos.le hτ.1, by nlinarith [hτ.2]⟩
    have hp := hpinch_all t ht (maximalGeodesic I M xm w τ)
      (curveVelocity I (maximalGeodesic I M xm w) τ)
    rw [hRfn_eq, metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl), ricciTensorCLM_apply,
      show (g t).inner _ _ _ = inner ℝ (curveVelocity I (maximalGeodesic I M xm w) τ)
        (curveVelocity I (maximalGeodesic I M xm w) τ) from rfl, real_inner_self_eq_norm_sq] at hp
    rw [show ((finrank ℝ E : ℝ) - 1) * (k_coef * R_max) = ε_p * ((1 - β') * R_max) by
      rw [hdim]; dsimp only [k_coef]; norm_num; ring]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRτ hε0.le)
      (sq_nonneg ‖curveVelocity I (maximalGeodesic I M xm w) τ‖)]
  have hw_len : ‖w‖ ≤ Real.pi / Real.sqrt (k_coef * R_max) :=
    minimizing_geodesic_length_le_of_ricci_ge (by omega) hw_min (by positivity) hRic_w
  have hgrad_K : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖mgradient I Rfn (maximalGeodesic I M xm w τ)‖ ≤
        Real.sqrt (2 * η * R_max ^ 3) := fun τ _ ↦ by
    let z := maximalGeodesic I M xm w τ
    have hg_z := hgrad_all t ht z
    rw [metricGradScalarNormSq_eq (g t) (fun _ _ _ ↦ rfl) z, hRfn_eq z] at hg_z
    have hB_le : B ≤ η * R_max := by
      have := mul_le_mul_of_nonneg_left hRmax_ge_th hη_pos.le
      dsimp only [R_thresh] at this; rwa [mul_div_cancel₀ _ hη_pos.ne'] at this
    have hsq : ‖mgradient I Rfn z‖ ^ 2 ≤ 2 * η * R_max ^ 3 := by
      have h1 := pow_le_pow_left₀ (hRfn_pos z).le (hRmax_ge z) 3
      have h2 := pow_le_pow_left₀ (hRfn_pos z).le (hRmax_ge z) 2
      nlinarith [mul_le_mul_of_nonneg_left h1 hη_pos.le, mul_le_mul_of_nonneg_left h2 hB_pos.le,
        mul_le_mul_of_nonneg_right hB_le (sq_nonneg R_max)]
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq
  have hdiff_R := abs_sub_le_mul_norm_of_mgradient_le hRfn_sm hgrad_K
  rw [show riemannianExp I M xm w = γ s₀ by rw [riemannianExp_def xm w, hgeo_w 1, mul_one],
    hfs₀, show |(1 - β') * R_max - R_max| = β' * R_max by
      rw [show (1 - β') * R_max - R_max = -(β' * R_max) by ring, abs_neg,
        abs_of_pos (mul_pos hβ'_pos hRmax_pos)]] at hdiff_R
  have hprod_le := le_trans hdiff_R (mul_le_mul_of_nonneg_left hw_len (Real.sqrt_nonneg _))
  have hrhs_sq : (Real.sqrt (2 * η * R_max ^ 3) * (Real.pi / Real.sqrt (k_coef * R_max))) ^ 2 =
      (β' * R_max) ^ 2 / 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    dsimp only [η]; field_simp [hk_coef_pos.ne', hRmax_pos.ne', Real.pi_ne_zero]; ring
  have hsq_contra : (β' * R_max) ^ 2 ≤ (β' * R_max) ^ 2 / 2 := by
    rw [← hrhs_sq]; exact pow_le_pow_left₀ (by positivity) hprod_le 2
  linarith [show (0 : ℝ) < (β' * R_max) ^ 2 by positivity]

/-! ### 5. Type-I Blowup Asymptotics (Hamilton 1982, §§10–12) -/

/-- Upper Riccati comparison for scalar curvature under 3D Ricci flow with nonnegative Ricci:
since `∂_t R = Δ R + 2 |Ric|² ≤ Δ R + 2 R²`, if `R(a, ·) ≤ M₀` (`M₀ > 0`) and
`1 - 2 M₀ (b - a) > 0`, then `R(t, x) ≤ M₀ / (1 - 2 M₀ (t - a))` on `[a, b] × M`. -/
private theorem IsSmoothRicciFlowOn.scalarCurvature_le_riccati_on_Ico
    (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c M₀ : ℝ} (hab : a ≤ b) (hbc : b < c) (hg : IsSmoothRicciFlowOn g (Ico a c))
    (hM₀ : 0 < M₀) (hden : 0 < 1 - 2 * M₀ * (b - a))
    (hR_pos : ∀ t ∈ Ico a c, ∀ x : M, 0 < metricScalarCurvature (g t) x)
    (hRic_nn : ∀ t ∈ Ico a c, ∀ x (v : TangentSpace I x), 0 ≤ metricRicciCLM (g t) x v v)
    (hinit : ∀ x : M, metricScalarCurvature (g a) x ≤ M₀) :
    ∀ t ∈ Icc a b, ∀ x : M,
      metricScalarCurvature (g t) x ≤ M₀ / (1 - 2 * M₀ * (t - a)) := by
  have hden_pos : ∀ t ∈ Icc a b, 0 < 1 - 2 * M₀ * (t - a) := fun t ht ↦ by
    have : 2 * M₀ * (t - a) ≤ 2 * M₀ * (b - a) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (by positivity)
    linarith
  let φ : ℝ → ℝ := fun t ↦ M₀ / (1 - 2 * M₀ * (t - a))
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      (fun t ht ↦ (hden_pos t ht).ne')
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hφ_cont
  have hu_cont : ContinuousOn (fun q : ℝ × M ↦ metricScalarCurvature (g q.1) q.2)
      (Icc a b ×ˢ Set.univ) :=
    (continuousOn_metricScalarCurvature_Ico (lt_of_le_of_lt hab hbc) hg.smooth).mono
      (prod_mono (Icc_subset_Ico_right hbc) subset_rfl)
  obtain ⟨M_u, hMu_nn, hMu_ge⟩ : ∃ M_u : ℝ, 0 ≤ M_u ∧
      ∀ t ∈ Icc a b, ∀ x : M, metricScalarCurvature (g t) x ≤ M_u := by
    by_cases hne : Nonempty M
    · obtain ⟨x0⟩ := hne
      obtain ⟨qm, _, hqm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
        ⟨(a, x0), left_mem_Icc.mpr hab, mem_univ x0⟩ hu_cont
      exact ⟨max (metricScalarCurvature (g qm.1) qm.2) 0, le_max_right _ _, fun t ht x ↦
        le_trans (show metricScalarCurvature (g t) x ≤ metricScalarCurvature (g qm.1) qm.2 from
          hqm (show (t, x) ∈ Icc a b ×ˢ Set.univ from ⟨ht, mem_univ x⟩))
          (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun _ _ x ↦ (hne ⟨x⟩).elim⟩
  let K : ℝ := 2 * (M_u + max (φ t_max) 0)
  refine parabolic_upper_bound_of_le_laplaceBeltrami (g := g) hab
    (u := fun t x ↦ metricScalarCurvature (g t) x)
    (u_t := fun t x ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x))
    (X := fun _ _ ↦ 0) (φ := φ) (φ' := fun t ↦ 2 * (φ t) ^ 2)
    (F := fun _ r ↦ 2 * r ^ 2) hu_cont
    (fun t _ ↦ ?_) (fun t ht x ↦ ?_) hφ_cont (fun t ht ↦ ?_)
    (fun x ↦ by simpa [φ, sub_self, mul_zero, sub_zero, div_one] using hinit x)
    (fun _ _ ↦ le_rfl) (fun t ht x ↦ ?_) ⟨K, fun t ht x hx ↦ ?_⟩
  · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    rw [show (fun y ↦ metricScalarCurvature (g t) y) =
        (leviCivitaConnection I M).scalarCurvature from
      funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y]
    exact ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp)
  · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    exact ((hg.mono Ioo_subset_Ico_self).hasDerivAt_scalarCurvature isOpen_Ioo
      ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩ (fun _ _ _ ↦ rfl) x).hasDerivWithinAt
  · have hd_pos : 0 < 1 - 2 * M₀ * (t - a) := hden_pos t ⟨ht.1.le, ht.2⟩
    have hd : HasDerivAt (fun τ : ℝ ↦ 1 - 2 * M₀ * (τ - a)) (-(2 * M₀)) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub
        (((hasDerivAt_id' t).sub_const a).const_mul (2 * M₀))).congr_deriv (by ring)
    refine (((hasDerivAt_const t M₀).div hd hd_pos.ne').congr_deriv ?_).hasDerivWithinAt
    dsimp only [φ]; field_simp [hd_pos.ne']; ring
  · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    have ht_ico : t ∈ Ico a c := ⟨ht.1.le, lt_of_le_of_lt ht.2 hbc⟩
    have hRx : 0 < (leviCivitaConnection I M).scalarCurvature x := by
      rw [← metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x]
      exact hR_pos t ht_ico x
    have hpinch0 : ∀ v : TangentSpace I x,
        (0 : ℝ) * (leviCivitaConnection I M).scalarCurvature x * inner ℝ v v ≤
          (leviCivitaConnection I M).ricciTensor x v v := fun v ↦ by
      simp only [zero_mul]
      have h := hRic_nn t ht_ico x v
      rwa [metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl) x, ricciTensorCLM_apply] at h
    obtain ⟨hS2_le, _, _, _⟩ := ricci_reaction_3d_bounds hdim le_rfl x
      (stdOrthonormalBasis ℝ (TangentSpace I x)) hRx hpinch0
    dsimp only
    rw [show (fun y ↦ metricScalarCurvature (g t) y) = (leviCivitaConnection I M).scalarCurvature
        from funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y,
      metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x,
      inner_zero_left, add_zero]
    linarith
  · have hφ_le := le_trans (ht_max ⟨ht.1.le, ht.2⟩) (le_max_left (φ t_max) 0)
    have hu_le := hMu_ge t ⟨ht.1.le, ht.2⟩ x
    have hfac : 2 * metricScalarCurvature (g t) x ^ 2 - 2 * φ t ^ 2 =
        2 * (metricScalarCurvature (g t) x + φ t) *
          (metricScalarCurvature (g t) x - φ t) := by ring
    dsimp only [K]; nlinarith

/-- **Type-I blowup asymptotics for 3D positive-Ricci Ricci flow (Hamilton 1982, §§10–12)**:
for any smooth 3D Ricci flow on `[0, T_max)` (`T_max > 0`) on a compact connected nonempty
boundaryless 3-manifold `M` starting from strictly positive Ricci curvature and experiencing
scalar curvature blowup as `t → T_max⁻`, there exist constants `C₁, C₂, C₃ > 0` and
`δ ∈ (0, 1/8)` such that for all `t ∈ [0, T_max)` and all `x : M`:
1. `C₁ / (T_max - t) ≤ R(t, x) ≤ C₂ / (T_max - t)` (Type-I blowup rate, upper and lower);
2. `|Ric(t, x)|² - R(t, x)² / 3 ≤ C₃ R(t, x)^{2 - δ}` (asymptotic roundness / pinching). -/
theorem hamilton_typeI_asymptotics [PreconnectedSpace M] [Nonempty M]
    (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T_max : ℝ} (hT : 0 < T_max) (hg : IsSmoothRicciFlowOn g (Ico 0 T_max))
    (hRic0 : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < metricRicciCLM (g 0) x v v)
    (hblowup : ∀ K : ℝ, ∃ t ∈ Ico 0 T_max, ∃ x : M, K < metricScalarCurvature (g t) x) :
    ∃ (C₁ C₂ C₃ : ℝ) (δ : ℝ),
      0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ δ ∈ Ioo (0 : ℝ) (1 / 8) ∧
      (∀ t ∈ Ico 0 T_max, ∀ x : M, C₁ / (T_max - t) ≤ metricScalarCurvature (g t) x) ∧
      (∀ t ∈ Ico 0 T_max, ∀ x : M, metricScalarCurvature (g t) x ≤ C₂ / (T_max - t)) ∧
      (∀ t ∈ Ico 0 T_max, ∀ x : M,
        metricRicciNormSq (g t) x - metricScalarCurvature (g t) x ^ 2 / 3 ≤
          C₃ * (metricScalarCurvature (g t) x) ^ (2 - δ)) := by
  obtain ⟨x0⟩ := ‹Nonempty M›
  -- Step 1: Extract positive initial bounds `R₀ > 0` and `ε_p ∈ (0, 1/3]` from `hRic0`.
  have hminR_cont : Continuous (fun x : M ↦ minRayleigh (g 0) (metricRicciCLM (g 0)) x) := by
    have hcont_on := continuousOn_minRayleigh (I := I) (by omega)
      (g := g) (S := fun t ↦ metricRicciCLM (g t)) (s := Ico 0 T_max)
      hg.smooth.continuousOn (continuousOn_metricRicciCLM_Ico hT hg.smooth)
    exact hcont_on.comp_continuous (continuous_const.prodMk continuous_id)
      fun x ↦ ⟨left_mem_Ico.mpr hT, mem_univ x⟩
  obtain ⟨x_m, _, hx_m⟩ :=
    isCompact_univ.exists_isMinOn ⟨x0, mem_univ x0⟩ hminR_cont.continuousOn
  let m_Ric : ℝ := minRayleigh (g 0) (metricRicciCLM (g 0)) x_m
  have hm_Ric_pos : 0 < m_Ric := by
    obtain ⟨v, hv1, hv_eq⟩ :=
      exists_unit_apply_eq_minRayleigh (by omega) (g 0) (metricRicciCLM (g 0)) x_m
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    dsimp only [m_Ric]; rw [← hv_eq]; exact hRic0 x_m v hv_ne
  have hm_Ric_le : ∀ x (v : TangentSpace I x),
      m_Ric * (g 0).inner x v v ≤ metricRicciCLM (g 0) x v v := fun x v ↦ by
    have h1 : m_Ric ≤ minRayleigh (g 0) (metricRicciCLM (g 0)) x := hx_m (mem_univ x)
    have h2 := minRayleigh_mul_inner_le (by omega) (g 0) (metricRicciCLM (g 0)) x v
    have hnn : 0 ≤ (g 0).inner x v v := by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
      change 0 ≤ inner ℝ v v; rw [real_inner_self_eq_norm_sq]; positivity
    exact le_trans (mul_le_mul_of_nonneg_right h1 hnn) h2
  let R₀ : ℝ := 3 * m_Ric
  have hR₀_pos : 0 < R₀ := by positivity
  have hR_init : ∀ x : M, R₀ ≤ metricScalarCurvature (g 0) x := fun x ↦ by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    rw [metricScalarCurvature_eq_scalarCurvature (g 0) (fun _ _ _ ↦ rfl) x,
      (leviCivitaConnection I M).scalarCurvature_eq_sum x b]
    have hterm (i : Fin (finrank ℝ (TangentSpace I x))) :
        m_Ric ≤ (leviCivitaConnection I M).ricciTensor x (b i) (b i) := by
      have h := hm_Ric_le x (b i)
      rw [metricRicciCLM_eq_ricciTensorCLM (g 0) (fun _ _ _ ↦ rfl) x, ricciTensorCLM_apply] at h
      have hbi : (g 0).inner x (b i) (b i) = 1 := by
        change inner ℝ (b i) (b i) = 1
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
      rwa [hbi, mul_one] at h
    calc R₀ = ∑ _ : Fin (finrank ℝ (TangentSpace I x)), m_Ric := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            finrank_tangentSpace, hdim]; dsimp only [R₀]; norm_num
      _ ≤ ∑ i, (leviCivitaConnection I M).ricciTensor x (b i) (b i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
  have hR_cont_t (t : ℝ) (ht : t ∈ Ico 0 T_max) :
      Continuous (fun x : M ↦ metricScalarCurvature (g t) x) :=
    (continuousOn_metricScalarCurvature_Ico hT hg.smooth).comp_continuous
      (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
  obtain ⟨x_M, _, hx_M⟩ := isCompact_univ.exists_isMaxOn ⟨x0, mem_univ x0⟩
    (hR_cont_t 0 (left_mem_Ico.mpr hT)).continuousOn
  let R_max0 : ℝ := metricScalarCurvature (g 0) x_M
  have hRmax0_pos : 0 < R_max0 := lt_of_lt_of_le hR₀_pos (hR_init x_M)
  let ε_p : ℝ := min (1 / 3) (m_Ric / R_max0)
  have hε0 : 0 < ε_p := lt_min (by norm_num) (div_pos hm_Ric_pos hRmax0_pos)
  have hε3 : ε_p ≤ 1 / 3 := min_le_left _ _
  have hpinch_init : ∀ x (v : TangentSpace I x),
      ε_p * metricScalarCurvature (g 0) x * (g 0).inner x v v ≤ metricRicciCLM (g 0) x v v := by
    intro x v
    have hnn : 0 ≤ (g 0).inner x v v := by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
      change 0 ≤ inner ℝ v v; rw [real_inner_self_eq_norm_sq]; positivity
    have h1 : ε_p * metricScalarCurvature (g 0) x ≤ m_Ric := calc
      ε_p * metricScalarCurvature (g 0) x ≤ (m_Ric / R_max0) * R_max0 :=
        mul_le_mul (min_le_right _ _) (hx_M (mem_univ x))
          (lt_of_lt_of_le hR₀_pos (hR_init x)).le (div_nonneg hm_Ric_pos.le hRmax0_pos.le)
      _ = m_Ric := div_mul_cancel₀ _ hRmax0_pos.ne'
    exact le_trans (mul_le_mul_of_nonneg_right h1 hnn) (hm_Ric_le x v)
  obtain ⟨C₃, hC₃_pos, hδ_mem, hpinch_imp⟩ :=
    hg.ricci_pinching_improvement_on_Ico hdim hT hR₀_pos hε0 hε3 hR_init hpinch_init
  obtain ⟨R_thresh, hRth_pos, hosc⟩ :=
    hg.ricci_pinching_oscillation_bound_on_Ico hdim hT hR₀_pos hε0 hε3 hR_init hpinch_init
      (β := 1 / 2) (by norm_num)
  have hR_ge_all : ∀ t ∈ Ico 0 T_max, ∀ x : M, R₀ ≤ metricScalarCurvature (g t) x :=
    fun t ht x ↦
      hg.scalarCurvature_ge_of_lower_bound_on_Ico ht.1 ht.2 hR_init t ⟨ht.1, le_rfl⟩ x
  have hRic_nn_all : ∀ t ∈ Ico 0 T_max, ∀ x (v : TangentSpace I x),
      0 ≤ metricRicciCLM (g t) x v v := fun t ht x v ↦ by
    have hp := hg.ricci_pinching_preserved_on_Ico hdim ht.1 ht.2 hε0 hε3
      (fun y ↦ lt_of_lt_of_le hR₀_pos (hR_init y)) hpinch_init t ⟨ht.1, le_rfl⟩ x v
    have hRx : 0 < metricScalarCurvature (g t) x := lt_of_lt_of_le hR₀_pos (hR_ge_all t ht x)
    have hnn : 0 ≤ (g t).inner x v v := by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      change 0 ≤ inner ℝ v v; rw [real_inner_self_eq_norm_sq]; positivity
    exact le_trans (by positivity) hp
  have hmax_lb : ∀ t ∈ Ico 0 T_max, ∃ x_hi : M,
      1 / (2 * (T_max - t)) ≤ metricScalarCurvature (g t) x_hi := fun t₀ ht₀ ↦ by
    obtain ⟨x_hi, _, hx_hi⟩ :=
      isCompact_univ.exists_isMaxOn ⟨x0, mem_univ x0⟩ (hR_cont_t t₀ ht₀).continuousOn
    refine ⟨x_hi, ?_⟩
    set M₀ : ℝ := metricScalarCurvature (g t₀) x_hi
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hR₀_pos (hR_ge_all t₀ ht₀ x_hi)
    by_contra hlt; push Not at hlt
    have hTsub : 0 < T_max - t₀ := sub_pos.mpr ht₀.2
    have hden_T : 0 < 1 - 2 * M₀ * (T_max - t₀) := by
      linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (T_max - t₀))).mp hlt]
    obtain ⟨q₀, _, hq₀⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
      ⟨(0, x0), left_mem_Icc.mpr ht₀.1, mem_univ x0⟩
      ((continuousOn_metricScalarCurvature_Ico hT hg.smooth).mono
        (prod_mono (Icc_subset_Ico_right ht₀.2) subset_rfl))
    obtain ⟨t₁, ht₁, x₁, hx₁⟩ := hblowup
      (max (metricScalarCurvature (g q₀.1) q₀.2) (M₀ / (1 - 2 * M₀ * (T_max - t₀))))
    by_cases hle : t₁ ≤ t₀
    · have h1 : metricScalarCurvature (g t₁) x₁ ≤ metricScalarCurvature (g q₀.1) q₀.2 :=
        hq₀ (show (t₁, x₁) ∈ Icc 0 t₀ ×ˢ Set.univ from
          ⟨⟨ht₁.1, hle⟩, mem_univ x₁⟩)
      linarith [le_max_left (metricScalarCurvature (g q₀.1) q₀.2)
        (M₀ / (1 - 2 * M₀ * (T_max - t₀)))]
    · push Not at hle
      have hric := (hg.mono (Ico_subset_Ico_left ht₀.1)).scalarCurvature_le_riccati_on_Ico
        hdim hle.le ht₁.2 hM₀_pos (by nlinarith [ht₁.2])
        (fun s hs y ↦ lt_of_lt_of_le hR₀_pos (hR_ge_all s ⟨le_trans ht₀.1 hs.1, hs.2⟩ y))
        (fun s hs y v ↦ hRic_nn_all s ⟨le_trans ht₀.1 hs.1, hs.2⟩ y v)
        (fun y ↦ hx_hi (mem_univ y)) t₁ ⟨hle.le, le_rfl⟩ x₁
      have hdiv_mono := div_le_div_of_nonneg_left hM₀_pos.le hden_T
        (show 1 - 2 * M₀ * (T_max - t₀) ≤ 1 - 2 * M₀ * (t₁ - t₀) by nlinarith [ht₁.2])
      linarith [le_max_right (metricScalarCurvature (g q₀.1) q₀.2)
        (M₀ / (1 - 2 * M₀ * (T_max - t₀)))]
  have hmin_ub : ∀ t ∈ Ico 0 T_max, ∃ x_lo : M,
      metricScalarCurvature (g t) x_lo ≤ 3 / (2 * (T_max - t)) := fun t₀ ht₀ ↦ by
    obtain ⟨x_lo, _, hx_lo⟩ :=
      isCompact_univ.exists_isMinOn ⟨x0, mem_univ x0⟩ (hR_cont_t t₀ ht₀).continuousOn
    refine ⟨x_lo, ?_⟩
    set m₀ : ℝ := metricScalarCurvature (g t₀) x_lo
    have hm₀_pos : 0 < m₀ := lt_of_lt_of_le hR₀_pos (hR_ge_all t₀ ht₀ x_lo)
    by_contra hgt; push Not at hgt
    have hTsub : 0 < T_max - t₀ := sub_pos.mpr ht₀.2
    have h3m_pos : 0 < 3 / (2 * m₀) := by positivity
    let t_star : ℝ := t₀ + 3 / (2 * m₀)
    have ht_star_lt : t_star < T_max := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (T_max - t₀))).mp hgt
      have h2 : 3 / (2 * m₀) < T_max - t₀ := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      dsimp only [t_star]; linarith
    have ht0_lt_star : t₀ < t_star := by dsimp only [t_star]; linarith
    obtain ⟨q_max, _, hq_max⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
      ⟨(t₀, x0), left_mem_Icc.mpr ht0_lt_star.le, mem_univ x0⟩
      ((continuousOn_metricScalarCurvature_Ico hT hg.smooth).mono
        (prod_mono (fun s hs ↦ ⟨le_trans ht₀.1 hs.1, lt_of_le_of_lt hs.2 ht_star_lt⟩)
          subset_rfl))
    let K_max : ℝ := max (metricScalarCurvature (g q_max.1) q_max.2) 1
    have hK_pos : 0 < K_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let θ : ℝ := min (1 / 2) (m₀ / (2 * K_max))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let t_test : ℝ := t₀ + (1 - θ) * (3 / (2 * m₀))
    have ht_ge : t₀ ≤ t_test := by dsimp only [t_test]; nlinarith
    have ht_le_star : t_test ≤ t_star := by dsimp only [t_test, t_star]; nlinarith
    have hden_eq : 1 - (2 / (finrank ℝ E : ℝ)) * m₀ * (t_test - t₀) = θ := by
      rw [hdim]; dsimp only [t_test]; field_simp [hm₀_pos.ne']; ring
    have hric_lb := (hg.mono (Ico_subset_Ico_left ht₀.1)).scalarCurvature_ge_riccati_on_Ico
      (by omega) ht_ge (lt_of_le_of_lt ht_le_star ht_star_lt) (fun y ↦ hx_lo (mem_univ y))
      (by rw [hden_eq]; exact hθ_pos) t_test ⟨ht_ge, le_rfl⟩ x0
    rw [hden_eq] at hric_lb
    have hub_test : metricScalarCurvature (g t_test) x0 ≤ K_max := le_trans
      (hq_max (show (t_test, x0) ∈ Icc t₀ t_star ×ˢ Set.univ from
        ⟨⟨ht_ge, ht_le_star⟩, mem_univ x0⟩))
      (le_max_left _ _)
    have hbig : 2 * K_max ≤ m₀ / θ := by
      rw [le_div_iff₀ hθ_pos]
      have := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (m₀ / (2 * K_max)))
        (by positivity : (0 : ℝ) ≤ 2 * K_max)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    linarith
  let C₁ : ℝ := min (1 / 4) (R₀ / (2 * R_thresh))
  let C₂ : ℝ := max 3 (R_thresh * T_max)
  refine ⟨C₁, C₂, C₃, min (1 / 16 : ℝ) (3 * ε_p ^ 2),
    lt_min (by norm_num) (by positivity), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    hC₃_pos, hδ_mem, fun t ht x ↦ ?_, fun t ht x ↦ ?_, hpinch_imp⟩
  · have hTsub : 0 < T_max - t := sub_pos.mpr ht.2
    obtain ⟨x_hi, hx_hi⟩ := hmax_lb t ht
    by_cases hbig : R_thresh ≤ metricScalarCurvature (g t) x_hi
    · have hosc_x := hosc t ht x_hi x hbig
      have h1 : (1 / 2 : ℝ) * (1 / (2 * (T_max - t))) = (1 / 4 : ℝ) / (T_max - t) := by
        field_simp [hTsub.ne']; ring
      linarith [div_le_div_of_nonneg_right
        (min_le_left (1 / 4 : ℝ) (R₀ / (2 * R_thresh))) hTsub.le]
    · push Not at hbig
      have hT_lb : 1 / (2 * R_thresh) ≤ T_max - t := by
        have h1 : 1 / (2 * (T_max - t)) ≤ R_thresh := le_trans hx_hi hbig.le
        rw [div_le_iff₀ (by positivity)] at h1; rw [div_le_iff₀ (by positivity)]; linarith
      have hR₀_lb : R₀ / (2 * R_thresh) / (T_max - t) ≤ R₀ := by
        rw [div_le_iff₀ hTsub]
        have := mul_le_mul_of_nonneg_left hT_lb hR₀_pos.le; rwa [mul_one_div] at this
      exact le_trans (le_trans (div_le_div_of_nonneg_right (min_le_right _ _) hTsub.le) hR₀_lb)
        (hR_ge_all t ht x)
  · have hTsub : 0 < T_max - t := sub_pos.mpr ht.2
    obtain ⟨x_lo, hx_lo⟩ := hmin_ub t ht
    by_cases hbig : R_thresh ≤ metricScalarCurvature (g t) x
    · have hosc_x := hosc t ht x x_lo hbig
      have h3 : metricScalarCurvature (g t) x ≤ 3 / (T_max - t) := by
        have : 2 * (3 / (2 * (T_max - t))) = 3 / (T_max - t) := by field_simp [hTsub.ne']
        linarith
      exact le_trans h3 (div_le_div_of_nonneg_right (le_max_left _ _) hTsub.le)
    · push Not at hbig
      have h1 : metricScalarCurvature (g t) x ≤ R_thresh * T_max / (T_max - t) := by
        rw [le_div_iff₀ hTsub]
        have htle : T_max - t ≤ T_max := by linarith [ht.1]
        nlinarith [mul_le_mul_of_nonneg_left htle hRth_pos.le]
      exact le_trans h1 (div_le_div_of_nonneg_right (le_max_right _ _) hTsub.le)

end GradientEstimate

end TauCeti.Manifold
