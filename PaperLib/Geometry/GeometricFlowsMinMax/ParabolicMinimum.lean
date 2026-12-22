module

public import PaperLib.Geometry.GeometricFlowsMinMax.GeneralMetricFlows

import PaperLib.Geometry.Riemannian.EikonalDescent
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Scalar Curvature Flow PDEs, Scaled Parabolic Comparison, and 3D Ricci Pinching

Building on `PaperLib.Geometry.GeometricFlowsMinMax.GeneralMetricFlows`, this module establishes
reusable geometric-flow PDEs and comparison theorems under standard Lean axioms:

1. **Scalar curvature evolution PDEs**:
   `IsSmoothNormalizedRicciFlowOn.hasDerivAt_scalarCurvature` (`∂_t R = ΔR + 2|Ric|² - (2/n) r R`),
   `IsSmoothNormalizedRicciFlowOn.hasDerivAt_scalarCurvature_surface` (`∂_t R = Δ R + R (R - r)`),
   `IsSmoothYamabeFlowOn.hasDerivAt_scalarCurvature` (`∂_t R = (n - 1) Δ R + R²`), and
   `IsSmoothNormalizedYamabeFlowOn.hasDerivAt_scalarCurvature` (`∂_t R = (n - 1) Δ R + R (R - r)`).
2. **Scaled parabolic weak maximum principle & Yamabe / surface Ricci comparison corollaries**:
   `parabolic_lower_bound_of_ge_mul_laplaceBeltrami`,
   `parabolic_upper_bound_of_le_mul_laplaceBeltrami`,
   `IsSmoothYamabeFlowOn.scalarCurvature_ge_riccati_on_Ico`,
   `IsSmoothYamabeFlowOn.scalarCurvature_ge_of_lower_bound_on_Ico`,
   `IsSmoothYamabeFlowOn.scalarCurvature_pos_on_Ico`, and
   `IsSmoothNormalizedRicciFlowOn.scalarCurvature_surface_exp_lower_bound_on_Ico`.
3. **Algebraic Ricci bounds & 3D nonnegativity and upper pinching preservation**:
   `ricciNormSq_le_scalarCurvature_sq_of_nonneg` (`|Ric|² ≤ R²`),
   `ricciNormSq_eq_half_scalarCurvature_sq_of_finrank_two` (`|Ric|² = R² / 2`),
   `ricciFlow_ricci_nonneg_preserved_dim_three_on_Ico` (`Ric ≥ 0`), and
   `ricciFlow_ricci_le_div_scalar_preserved_dim_three_on_Ico` (`Ric ≤ γRg`, `γ ≥ 1/3`).

## Main declarations

* `Manifold.IsSmoothNormalizedRicciFlowOn.hasDerivAt_scalarCurvature`,
  `Manifold.IsSmoothNormalizedRicciFlowOn.hasDerivAt_scalarCurvature_surface`,
  `Manifold.IsSmoothYamabeFlowOn.hasDerivAt_scalarCurvature`,
  `Manifold.IsSmoothNormalizedYamabeFlowOn.hasDerivAt_scalarCurvature`
* `Manifold.parabolic_lower_bound_of_ge_mul_laplaceBeltrami`,
  `Manifold.parabolic_upper_bound_of_le_mul_laplaceBeltrami`,
  `Manifold.IsSmoothYamabeFlowOn.scalarCurvature_ge_riccati_on_Ico`,
  `Manifold.IsSmoothNormalizedRicciFlowOn.scalarCurvature_surface_exp_lower_bound_on_Ico`
* `Manifold.ricciNormSq_le_scalarCurvature_sq_of_nonneg`,
  `Manifold.ricciFlow_ricci_nonneg_preserved_dim_three_on_Ico`,
  `Manifold.ricciFlow_ricci_le_div_scalar_preserved_dim_three_on_Ico`

## References

* Jia-Yong Wu, Er-Min Wang, Yu Zheng, *First eigenvalue of the $p$-Laplace operator along the
  Ricci flow*, arXiv:0912.4775 (2010) (source licensed under CC BY 3.0).
-/

public noncomputable section

namespace Manifold

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Matrix
  Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

/-! ### 1. Scalar Curvature Evolution PDEs Under Normalized Ricci Flow and Yamabe Flow -/

section ScalarEvolutionPDEs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

private theorem secondCovariantDerivative_innerSL_eq_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (x : M) (u v : TangentSpace I x) :
    (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
      (fun _ : M ↦ (innerSL ℝ : TangentSpace I _ →L[ℝ] TangentSpace I _ →L[ℝ] ℝ)) x u v = 0 := by
  let gsec : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun _ ↦ innerSL ℝ
  obtain ⟨Y, hY, hYx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have h0 : (fun y : M ↦ bilinTensorConn I M gsec y (Y y)) = 0 := by
    funext y; ext a c; exact bilinTensorConn_innerSL y (Y y) a c
  have h2 := CovariantDerivative.secondCovariantDerivative_apply (bilinTensorConn I M)
    (leviCivitaConnection I M) (contMDiff_innerSL (I := I) (M := M)) x hY u
  rw [hYx, h0] at h2
  have hcz : bilinTensorConn I M
      (0 : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x u = 0 :=
    congrArg (fun L : TangentSpace I x →L[ℝ] _ ↦ L u)
      ((bilinTensorConn I M).isCovariantDerivativeOn.zero (mem_univ x))
  rw [hcz] at h2; ext a c; simpa [bilinTensorConn_innerSL] using congrArg (fun T ↦ T a c) h2

private theorem conformal_scalar_variation_terms
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    let gsec : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun _ ↦ innerSL ℝ
    let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦ f y • gsec y
    ( -laplaceBeltrami I
        (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x +
      (∑ i, ∑ j, (bilinTensorConn I M).secondCovariantDerivative
        (leviCivitaConnection I M) h x (b i) (b j) (b i) (b j)) -
      bilinTensorInner I M (ricciTensorCLM I M x) (h x)) =
      -((finrank ℝ E : ℝ) - 1) * laplaceBeltrami I f x -
        f x * (leviCivitaConnection I M).scalarCurvature x := by
  classical
  intro gsec h
  have htr : (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) =
      (finrank ℝ E : ℝ) • f := by
    funext y; let by_ := stdOrthonormalBasis ℝ (TangentSpace I y)
    rw [LinearMap.BilinMap.metricTrace_eq_sum _ by_, Pi.smul_apply, smul_eq_mul]
    have hdiag (i : _) : (h y).toLinearMap₁₂ (by_ i) (by_ i) = f y := by
      change f y * inner ℝ (by_ i) (by_ i) = f y
      rw [real_inner_self_eq_norm_sq, by_.orthonormal.1 i, one_pow, mul_one]
    simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, finrank_tangentSpace,
      nsmul_eq_mul]
  have hlap : laplaceBeltrami I
      (fun y ↦ LinearMap.BilinMap.metricTrace (ContinuousLinearMap.toLinearMap₁₂ (h y))) x =
      (finrank ℝ E : ℝ) * laplaceBeltrami I f x := by
    rw [htr]; exact laplaceBeltrami_smul I _ (hf.of_le (m := 2) (by simp)) x
  have hdiv : ∑ i, ∑ j, (bilinTensorConn I M).secondCovariantDerivative
      (leviCivitaConnection I M) h x (b i) (b j) (b i) (b j) = laplaceBeltrami I f x := by
    rw [laplaceBeltrami_eq_sum_hessian I f x b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hzero_g (u : TangentSpace I x) :
        bilinTensorConn I M (fun _ : M ↦
          (innerSL ℝ : TangentSpace I _ →L[ℝ] TangentSpace I _ →L[ℝ] ℝ)) x u = 0 := by
      ext a c; exact bilinTensorConn_innerSL x u a c
    have hterm (j : ι) :
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
          (b i) (b j) (b i) (b j) = hessian I f x (b j) (b i) * inner ℝ (b i) (b j) := by
      obtain ⟨Yj, hYj, hYjx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (b j)
      have hsm := (bilinTensorConn I M).secondCovariantDerivative_smul_apply
        (leviCivitaConnection I M) hf (contMDiff_innerSL (I := I) (M := M)) x hYj (b i)
      have h2g := secondCovariantDerivative_innerSL_eq_zero x (b i) (b j)
      rw [hYjx, hzero_g (b i), hzero_g (b j), h2g] at hsm
      have hhess := hessian_apply_eq_mvfderiv_sub x ((hf.of_le (m := 2) (by simp)) x)
        (FiberBundle.extend E (b i)) Yj (hYj.mdifferentiableAt (by simp))
      rw [hYjx, FiberBundle.extend_apply_self] at hhess
      have hhess_sym := hessian_symm x ((hf.of_le (m := 2) (by simp)) x) (b j) (b i)
      have happ := congrArg
        (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T (b i) (b j)) hsm
      change (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) h x
        (b i) (b j) (b i) (b j) = _ at happ
      rw [happ, hhess_sym, ← hhess]
      simp only [smul_zero, add_zero, zero_add, smul_apply, smul_eq_mul]; rfl
    simp_rw [hterm]
    have hite (j : ι) : hessian I f x (b j) (b i) * inner ℝ (b i) (b j) =
        if i = j then hessian I f x (b i) (b i) else 0 := by
      rw [orthonormal_iff_ite.mp b.orthonormal i j]
      split_ifs with hij; · subst hij; rw [mul_one]
      · rw [mul_zero]
    simp_rw [hite]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hinner : bilinTensorInner I M (ricciTensorCLM I M x) (h x) =
      f x * (leviCivitaConnection I M).scalarCurvature x := by
    rw [bilinTensorInner_eq_sum I M b, (leviCivitaConnection I M).scalarCurvature_eq_sum x b,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hite (j : ι) : ricciTensorCLM I M x (b i) (b j) * h x (b i) (b j) =
        if i = j then f x * (leviCivitaConnection I M).ricciTensor x (b i) (b i) else 0 := by
      rw [ricciTensorCLM_apply]; change _ * (f x * inner ℝ (b i) (b j)) = _
      rw [orthonormal_iff_ite.mp b.orthonormal i j]
      split_ifs with hij; · subst hij; ring
      · ring
    simp_rw [hite]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hlap, hdiv, hinner]; ring

/-- **Two-dimensional squared Ricci norm identity**: on any smooth Riemannian 2-manifold,
`|Ric|² = Scal² / 2`. -/
theorem ricciNormSq_eq_half_scalarCurvature_sq_of_finrank_two
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : finrank ℝ E = 2) (x : M) :
    bilinTensorNormSq I M (ricciTensorCLM I M x) =
      (leviCivitaConnection I M).scalarCurvature x ^ 2 / 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hcard : (Fintype.card (Fin (finrank ℝ (TangentSpace I x))) : ℝ) = 2 := by
    rw [Fintype.card_fin, finrank_tangentSpace, hdim]; norm_num
  rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
  have hrow (i : Fin (finrank ℝ (TangentSpace I x))) :
      ∑ j, ricciTensorCLM I M x (b i) (b j) * ricciTensorCLM I M x (b i) (b j) =
        ((leviCivitaConnection I M).scalarCurvature x / 2) ^ 2 := by
    have hite (j : Fin (finrank ℝ (TangentSpace I x))) :
        ricciTensorCLM I M x (b i) (b j) * ricciTensorCLM I M x (b i) (b j) =
        if i = j then ((leviCivitaConnection I M).scalarCurvature x / 2) ^ 2 else 0 := by
      rw [ricciTensorCLM_apply,
        CovariantDerivative.ricciTensor_eq_half_scalarCurvature_mul_inner_of_finrank_two
          hdim x (b i) (b j), orthonormal_iff_ite.mp b.orthonormal i j]
      split_ifs <;> ring
    simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring

/-- Metric-bundled form of `ricciNormSq_eq_half_scalarCurvature_sq_of_finrank_two`. -/
theorem metricRicciNormSq_eq_half_scalarCurvature_sq_of_finrank_two (hdim : finrank ℝ E = 2)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricRicciNormSq g x = metricScalarCurvature g x ^ 2 / 2 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [metricRicciNormSq_eq_bilinTensorNormSq g (fun _ _ _ ↦ rfl),
    metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl),
    ricciNormSq_eq_half_scalarCurvature_sq_of_finrank_two hdim x]

/-- **Scalar curvature evolution equation under normalized Ricci flow**:
`∂_t R = Δ R + 2 |Ric|² - (2 / n) r R` (`n = finrank ℝ E ≥ 1`). -/
theorem IsSmoothNormalizedRicciFlowOn.hasDerivAt_scalarCurvature
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothNormalizedRicciFlowOn g U) {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w) (x : M) :
    HasDerivAt (fun τ ↦ metricScalarCurvature (g τ) x)
      (laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
        (2 / (finrank ℝ E : ℝ)) * metricAverageScalarCurvature I M (g t) *
          (leviCivitaConnection I M).scalarCurvature x) t := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let c_r : ℝ := (2 / (finrank ℝ E : ℝ)) * metricAverageScalarCurvature I M (g t)
  let gsec : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun _ ↦ innerSL ℝ
  let h₁ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := (-2 : ℝ) • ricciTensorCLM I M
  let h₂ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun y ↦ c_r • gsec y
  have hh₁ : CMDiff ∞ (bilinTensorSection I M h₁) :=
    contMDiff_const.smul_section (contMDiff_ricciTensorCLM I M)
  have hh₂ : CMDiff ∞ (bilinTensorSection I M h₂) :=
    (contMDiff_const (c := c_r)).smul_section (contMDiff_innerSL (I := I) (M := M))
  have hderiv : ∀ y (u w : TangentSpace I y),
      HasDerivAt (fun τ ↦ (g τ).inner y u w) ((h₁ + h₂) y u w) t := fun y u w ↦
    (hg.flow t ht y u w).congr_deriv (by
      simp only [h₁, h₂, c_r, gsec, Pi.add_apply, Pi.smul_apply, add_apply, smul_apply,
        smul_eq_mul, metricRicciCLM_eq_ricciTensorCLM (g t) hgt, ricciTensorCLM_apply, hgt]; rfl)
  refine (hasDerivAt_scalarCurvature_family hU hg.smooth ht hgt (hh₁.add_section hh₂)
    hderiv x b).congr_deriv ?_
  have htr_add : (fun y ↦ LinearMap.BilinMap.metricTrace ((h₁ + h₂) y).toLinearMap₁₂) =
      (-2 : ℝ) • (leviCivitaConnection I M).scalarCurvature + fun _ ↦
        (finrank ℝ E : ℝ) * c_r := by
    funext y; let by_ := stdOrthonormalBasis ℝ (TangentSpace I y)
    rw [LinearMap.BilinMap.metricTrace_eq_sum _ by_]
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change ∑ j, ((h₁ + h₂) y).toLinearMap₁₂ (by_ j) (by_ j) =
      -2 * (leviCivitaConnection I M).scalarCurvature y + (finrank ℝ E : ℝ) * c_r
    rw [(leviCivitaConnection I M).scalarCurvature_eq_sum y by_, Finset.mul_sum]
    have hsum : ∑ i, ((h₁ + h₂) y).toLinearMap₁₂ (by_ i) (by_ i) =
        ∑ i, ((-2 : ℝ) * (leviCivitaConnection I M).ricciTensor y (by_ i) (by_ i) + c_r) :=
      Finset.sum_congr rfl fun i _ ↦ by
        change -2 * ricciTensorCLM I M y (by_ i) (by_ i) + c_r * inner ℝ (by_ i) (by_ i) = _
        rw [ricciTensorCLM_apply, real_inner_self_eq_norm_sq, by_.orthonormal.1 i, one_pow, mul_one]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [finrank_tangentSpace]
  have hR_c2 : ContMDiff I 𝓘(ℝ) 2 (leviCivitaConnection I M).scalarCurvature :=
    ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp)
  have hlap : laplaceBeltrami I
      (fun y ↦ LinearMap.BilinMap.metricTrace ((h₁ + h₂) y).toLinearMap₁₂) x =
      -2 * laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x := by
    have hsm2 : ContMDiff I 𝓘(ℝ) 2 ((-2 : ℝ) • (leviCivitaConnection I M).scalarCurvature) :=
      contMDiff_const.mul hR_c2
    rw [htr_add, laplaceBeltrami_add I hsm2 contMDiff_const x, laplaceBeltrami_const, add_zero]
    exact laplaceBeltrami_smul I (-2) hR_c2 x
  have h2_add (i j : _) :
      (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) (h₁ + h₂) x
        (b i) (b j) (b i) (b j) =
      -2 * (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
        (ricciTensorCLM I M) x (b i) (b j) (b i) (b j) := by
    have hadd := congrArg (fun L ↦ L (b i) (b j) (b i) (b j))
      ((bilinTensorConn I M).secondCovariantDerivative_add (leviCivitaConnection I M) hh₁ hh₂ x)
    have hsm1 := congrArg (fun L ↦ L (b i) (b j) (b i) (b j))
      ((bilinTensorConn I M).secondCovariantDerivative_const_smul
        (leviCivitaConnection I M) (σ := ricciTensorCLM I M) (-2 : ℝ) x)
    have hsm2 := congrArg (fun L ↦ L (b i) (b j) (b i) (b j))
      ((bilinTensorConn I M).secondCovariantDerivative_const_smul
        (leviCivitaConnection I M) (σ := gsec) c_r x)
    have h2g : (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) gsec x
        (b i) (b j) (b i) (b j) = 0 := by
      rw [secondCovariantDerivative_innerSL_eq_zero x (b i) (b j)]; rfl
    simp only [LinearMap.add_apply, LinearMap.smul_apply, add_apply, smul_apply,
      smul_eq_mul] at hadd hsm1 hsm2
    rw [show (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
        (h₁ + h₂) x (b i) (b j) (b i) (b j) =
      (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
        h₁ x (b i) (b j) (b i) (b j) +
      (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
        h₂ x (b i) (b j) (b i) (b j) from hadd,
      show h₁ = (-2 : ℝ) • ricciTensorCLM I M from rfl, hsm1,
      show h₂ = c_r • gsec from rfl, hsm2, h2g, mul_zero, add_zero]
  have hdiv : ∑ i, ∑ j, (bilinTensorConn I M).secondCovariantDerivative
      (leviCivitaConnection I M) (h₁ + h₂) x (b i) (b j) (b i) (b j) =
      -laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x := by
    simp_rw [h2_add, ← Finset.mul_sum, sum_secondCovariantDerivative_ricciTensorCLM x b]
    rw [← Finset.mul_sum,
      ← laplaceBeltrami_eq_sum_hessian I (leviCivitaConnection I M).scalarCurvature x b]; ring
  have hinner : bilinTensorInner I M (ricciTensorCLM I M x) ((h₁ + h₂) x) =
      -2 * bilinTensorNormSq I M (ricciTensorCLM I M x) +
        c_r * (leviCivitaConnection I M).scalarCurvature x := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b, bilinTensorInner_eq_sum I M b,
      (leviCivitaConnection I M).scalarCurvature_eq_sum x b]
    have hsplit : ∑ i, ∑ j, ricciTensorCLM I M x (b i) (b j) * (h₁ + h₂) x (b i) (b j) =
        (∑ i, ∑ j, (-2 : ℝ) * (ricciTensorCLM I M x (b i) (b j) *
          ricciTensorCLM I M x (b i) (b j))) +
        ∑ i, ∑ j, ricciTensorCLM I M x (b i) (b j) * (c_r * inner ℝ (b i) (b j)) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        change _ * (-2 * ricciTensorCLM I M x (b i) (b j) + c_r * inner ℝ (b i) (b j)) = _; ring
    rw [hsplit, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hd (j : _) : ricciTensorCLM I M x (b i) (b j) * (c_r * inner ℝ (b i) (b j)) =
          if i = j then c_r * (leviCivitaConnection I M).ricciTensor x (b i) (b i) else 0 := by
        rw [ricciTensorCLM_apply, orthonormal_iff_ite.mp b.orthonormal i j]
        split_ifs with hij; · subst hij; ring
        · ring
      simp only [hd, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have _ := hn; rw [hlap, hdiv, hinner]; dsimp only [c_r]; ring

/-- **Two-dimensional normalized Ricci flow scalar curvature PDE**:
in dimension `2`, since `2 |Ric|² = R²`, normalized Ricci flow satisfies
`∂_t R = Δ R + R (R - r)`. -/
theorem IsSmoothNormalizedRicciFlowOn.hasDerivAt_scalarCurvature_surface
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (hdim : finrank ℝ E = 2)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothNormalizedRicciFlowOn g U) {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w) (x : M) :
    HasDerivAt (fun τ ↦ metricScalarCurvature (g τ) x)
      (laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        (leviCivitaConnection I M).scalarCurvature x *
          ((leviCivitaConnection I M).scalarCurvature x -
            metricAverageScalarCurvature I M (g t))) t := by
  refine (hg.hasDerivAt_scalarCurvature (by omega) hU ht hgt x).congr_deriv ?_
  rw [ricciNormSq_eq_half_scalarCurvature_sq_of_finrank_two hdim x, hdim]; push_cast; ring

/-- **Scalar curvature evolution equation under Yamabe flow** (`∂_t g = -R g`):
`∂_t R = (n - 1) Δ R + R²`. -/
theorem IsSmoothYamabeFlowOn.hasDerivAt_scalarCurvature
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothYamabeFlowOn g U) {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w) (x : M) :
    HasDerivAt (fun τ ↦ metricScalarCurvature (g τ) x)
      (((finrank ℝ E : ℝ) - 1) * laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        (leviCivitaConnection I M).scalarCurvature x ^ 2) t := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let f : M → ℝ := -(leviCivitaConnection I M).scalarCurvature
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := (leviCivitaConnection I M).contMDiff_scalarCurvature.neg
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ f y • (innerSL ℝ : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
  have hh : CMDiff ∞ (bilinTensorSection I M h) :=
    hf.smul_section (contMDiff_innerSL (I := I) (M := M))
  have hderiv : ∀ y (u w : TangentSpace I y),
      HasDerivAt (fun τ ↦ (g τ).inner y u w) (h y u w) t := fun y u w ↦
    (hg.flow t ht y u w).congr_deriv (by
      simp only [h, f, Pi.neg_apply, smul_apply, smul_eq_mul,
        metricScalarCurvature_eq_scalarCurvature (g t) hgt, hgt]; rfl)
  refine (hasDerivAt_scalarCurvature_family hU hg.smooth ht hgt hh hderiv x b).congr_deriv ?_
  rw [conformal_scalar_variation_terms hf x b]
  dsimp only [f, Pi.neg_apply]
  rw [laplaceBeltrami_neg I
    (((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp)) x]
  ring

/-- **Scalar curvature evolution equation under normalized Yamabe flow** (`∂_t g = (r - R) g`):
`∂_t R = (n - 1) Δ R + R (R - r)`. -/
theorem IsSmoothNormalizedYamabeFlowOn.hasDerivAt_scalarCurvature
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothNormalizedYamabeFlowOn g U) {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w) (x : M) :
    HasDerivAt (fun τ ↦ metricScalarCurvature (g τ) x)
      (((finrank ℝ E : ℝ) - 1) * laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        (leviCivitaConnection I M).scalarCurvature x *
          ((leviCivitaConnection I M).scalarCurvature x -
            metricAverageScalarCurvature I M (g t))) t := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let r : ℝ := metricAverageScalarCurvature I M (g t)
  let f : M → ℝ := fun y ↦ r - (leviCivitaConnection I M).scalarCurvature y
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    contMDiff_const.sub (leviCivitaConnection I M).contMDiff_scalarCurvature
  let h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ f y • (innerSL ℝ : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
  have hh : CMDiff ∞ (bilinTensorSection I M h) :=
    hf.smul_section (contMDiff_innerSL (I := I) (M := M))
  have hderiv : ∀ y (u w : TangentSpace I y),
      HasDerivAt (fun τ ↦ (g τ).inner y u w) (h y u w) t := fun y u w ↦
    (hg.flow t ht y u w).congr_deriv (by
      simp only [h, f, r, smul_apply, smul_eq_mul,
        metricScalarCurvature_eq_scalarCurvature (g t) hgt, hgt]; rfl)
  refine (hasDerivAt_scalarCurvature_family hU hg.smooth ht hgt hh hderiv x b).congr_deriv ?_
  rw [conformal_scalar_variation_terms hf x b]
  have hsub : laplaceBeltrami I f x =
      -laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x := by
    rw [show f = (fun _ ↦ r) - (leviCivitaConnection I M).scalarCurvature from rfl,
      laplaceBeltrami_sub I contMDiff_const
        (((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp)) x,
      laplaceBeltrami_const, zero_sub]
  rw [hsub]; dsimp only [f, r]; ring

end ScalarEvolutionPDEs

/-! ### 2. Scaled Parabolic Weak Maximum Principle & Yamabe / Surface Ricci Bounds -/

section ScaledParabolicComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
private theorem mgradient_eq_zero_of_isLocalMin_pm
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {x : M} (hmin : IsLocalMin f x) :
    mgradient I f x = 0 := by
  have hcrit : mvfderiv I f x = 0 :=
    mem_criticalPoints.1 (hmin.mem_criticalPoints (I := I) BoundarylessManifold.isInteriorPoint)
  exact inner_self_eq_zero.mp (by rw [inner_mgradient, hcrit]; rfl)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [CompactSpace M] in
private theorem derivWithin_nonpos_of_gt_on_Ico_pm {f : ℝ → ℝ} {a b t₀ d : ℝ}
    (ht₀ : t₀ ∈ Ioc a b) (hd : HasDerivWithinAt f d (Icc a b) t₀)
    (hgt : ∀ t ∈ Ico a t₀, f t₀ < f t) : d ≤ 0 := by
  have hIco_sub : Ico a t₀ ⊆ Icc a b := fun t ht ↦ ⟨ht.1, le_trans ht.2.le ht₀.2⟩
  have hdiff : Ico a t₀ \ {t₀} = Ico a t₀ :=
    Set.sdiff_singleton_eq_self (fun h ↦ lt_irrefl t₀ h.2)
  have hslope : Tendsto (slope f t₀) (𝓝[<] t₀) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp (hd.mono hIco_sub)).mono_left
      (nhdsWithin_le_iff.mpr (by rw [hdiff]; exact Ico_mem_nhdsLT ht₀.1))
  refine le_of_tendsto hslope ?_
  filter_upwards [Ico_mem_nhdsLT ht₀.1] with t ht
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hgt t ht).le) (sub_nonpos.mpr ht.2.le)

/-- **Scaled weak parabolic scalar maximum principle (lower bound)** on a compact boundaryless
manifold with nonnegative diffusion weight `α : ℝ → M → ℝ`:
if `∂_t u ≥ α(t, x) Δ_{g(t)} u + ⟪X_t, ∇u⟫ + F(t, u)` on `(a, b] × M` with `α ≥ 0`,
`u(a, ·) ≥ φ(a)`, `φ'(t) ≤ F(t, φ(t))`, and one-sided Lipschitz `F`, then `u ≥ φ` on
`[a, b] × M`. -/
theorem parabolic_lower_bound_of_ge_mul_laplaceBeltrami
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {a b : ℝ}
    (_hab : a ≤ b) {u u_t α : ℝ → M → ℝ} {X : (t : ℝ) → (x : M) → TangentSpace I x}
    {φ φ' : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (hα_nn : ∀ t ∈ Ioc a b, ∀ x : M, 0 ≤ α t x)
    (hu_cont : ContinuousOn (fun p : ℝ × M ↦ u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioc a b, ∀ x : M, HasDerivWithinAt (fun τ ↦ u τ x) (u_t t x) (Icc a b) t)
    (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_time : ∀ t ∈ Ioc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hinit : ∀ x : M, φ a ≤ u a x) (hode : ∀ t ∈ Ioc a b, φ' t ≤ F t (φ t))
    (hpde : ∀ t ∈ Ioc a b, ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      α t x * laplaceBeltrami I (u t) x + inner ℝ (X t x) (mgradient I (u t) x) +
        F t (u t x) ≤ u_t t x)
    (hLip : ∃ C : ℝ, ∀ t ∈ Ioc a b, ∀ x : M, u t x < φ t →
      F t (φ t) - F t (u t x) ≤ C * (φ t - u t x)) :
    ∀ t ∈ Icc a b, ∀ x : M, φ t ≤ u t x := by
  have _ : T2Space M := inferInstance
  obtain ⟨C, hC⟩ := hLip
  let K : ℝ := max C 0 + 1
  have hK_gt : C < K := lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
  have hstep : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc a b, ∀ x : M,
      φ t - ε * Real.exp (K * (t - a)) < u t x := fun ε hε ↦ by
    let ψ : ℝ → ℝ := fun t ↦ φ t - ε * Real.exp (K * (t - a))
    let w : ℝ × M → ℝ := fun p ↦ u p.1 p.2 - ψ p.1
    have hψ_cont : ContinuousOn ψ (Icc a b) :=
      hφ_cont.sub (continuousOn_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn))
    have hw_cont : ContinuousOn w (Icc a b ×ˢ univ) :=
      hu_cont.sub (hψ_cont.comp continuousOn_fst fun _ hp ↦ hp.1)
    by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, x₁, hx₁⟩ := hnot
    let S : Set (ℝ × M) := Icc a b ×ˢ (univ : Set M)
    let Z : Set (ℝ × M) := S ∩ {p | w p ≤ 0}
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
    have hZ_comp : IsCompact Z := by
      rw [show Z = Subtype.val '' {p : S | w p.val ≤ 0} by ext p; simp [Z, and_comm]]
      exact (isClosed_le (continuousOn_iff_continuous_domRestrict.mp hw_cont)
        continuous_const).isCompact.image continuous_subtypeVal
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := (hZ_comp.image continuous_fst).exists_isMinOn
      ⟨t₁, ⟨(t₁, x₁), ⟨⟨ht₁, mem_univ x₁⟩, sub_nonpos.mpr hx₁⟩, rfl⟩⟩ continuousOn_id
    obtain ⟨⟨t₀', x₀⟩, ⟨⟨ht₀_Icc, _⟩, hw₀_le⟩, ht₀_eq⟩ := ht₀_mem
    dsimp only at ht₀_eq ht₀_Icc; subst ht₀_eq
    have ht₀_gt : a < t₀' := by
      rcases eq_or_lt_of_le ht₀_Icc.1 with h_eq | hlt
      · have hwa : 0 < w (t₀', x₀) := by
          rw [← h_eq]; simp only [w, ψ, sub_self, mul_zero, Real.exp_zero, mul_one]
          linarith [hinit x₀]
        linarith [show w (t₀', x₀) ≤ 0 from hw₀_le]
      · exact hlt
    have ht₀_Ioc : t₀' ∈ Ioc a b := ⟨ht₀_gt, ht₀_Icc.2⟩
    have hw_pos_before : ∀ t ∈ Ico a t₀', ∀ x : M, 0 < w (t, x) := fun t ht x ↦ by
      by_contra hle; push Not at hle
      linarith [ht.2, show t₀' ≤ t from
        ht₀_min ⟨(t, x), ⟨⟨⟨ht.1, le_trans ht.2.le ht₀_Icc.2⟩, mem_univ x⟩, hle⟩, rfl⟩]
    have hw_nonneg_at : ∀ x : M, 0 ≤ w (t₀', x) := fun x ↦ by
      have hcont_t := (hw_cont (t₀', x) ⟨ht₀_Icc, mem_univ x⟩).comp (f := fun t : ℝ ↦ (t, x))
        (continuous_id.prodMk continuous_const).continuousWithinAt
        fun (t : ℝ) (ht : t ∈ Ico a t₀') ↦ ⟨⟨ht.1, le_trans ht.2.le ht₀_Icc.2⟩, mem_univ x⟩
      have _ : (𝓝[Ico a t₀'] t₀').NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT ht₀_gt]; infer_instance
      exact ge_of_tendsto hcont_t
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hw_pos_before t ht x).le)
    have hw₀_eq : w (t₀', x₀) = 0 := le_antisymm hw₀_le (hw_nonneg_at x₀)
    have hmin_x₀ : IsLocalMin (u t₀') x₀ := Filter.Eventually.of_forall fun x ↦ by
      have h1 := hw_nonneg_at x; simp only [w] at h1 hw₀_eq; linarith
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t₀').toRiemannianMetric⟩
    have hlap : 0 ≤ α t₀' x₀ * laplaceBeltrami I (u t₀') x₀ :=
      mul_nonneg (hα_nn t₀' ht₀_Ioc x₀)
        (laplaceBeltrami_nonneg_of_isLocalMin (hu_space t₀' ht₀_Ioc x₀)
          BoundarylessManifold.isInteriorPoint hmin_x₀)
    have hgrad : mgradient I (u t₀') x₀ = 0 := mgradient_eq_zero_of_isLocalMin_pm hmin_x₀
    have hψ_deriv : HasDerivWithinAt ψ
        (φ' t₀' - ε * (Real.exp (K * (t₀' - a)) * K)) (Icc a b) t₀' := by
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (K * (t - a)))
          (Real.exp (K * (t₀' - a)) * K) t₀' :=
        ((((hasDerivAt_id' t₀').sub_const a).const_mul K).exp).congr_deriv (by ring)
      exact (hφ_time t₀' ht₀_Ioc).sub (hexp.const_mul ε).hasDerivWithinAt
    have hdt_le : u_t t₀' x₀ - (φ' t₀' - ε * (Real.exp (K * (t₀' - a)) * K)) ≤ 0 :=
      derivWithin_nonpos_of_gt_on_Ico_pm ht₀_Ioc ((hu_time t₀' ht₀_Ioc x₀).sub hψ_deriv)
        fun t ht ↦ by
          change ((fun τ ↦ u τ x₀) - ψ) t₀' < ((fun τ ↦ u τ x₀) - ψ) t
          dsimp only [Pi.sub_apply]
          linarith [show u t₀' x₀ - ψ t₀' = 0 from hw₀_eq,
            show 0 < u t x₀ - ψ t from hw_pos_before t ht x₀]
    have hpde₀ := hpde t₀' ht₀_Ioc x₀; dsimp only at hpde₀
    rw [hgrad, inner_zero_right, add_zero] at hpde₀
    have hdiff : φ t₀' - u t₀' x₀ = ε * Real.exp (K * (t₀' - a)) := by
      simp only [w, ψ] at hw₀_eq; linarith
    have hdiff_pos : 0 < φ t₀' - u t₀' x₀ := by rw [hdiff]; positivity
    have hF_bound := hC t₀' ht₀_Ioc x₀ (sub_pos.mp hdiff_pos)
    have hK_mul : C * (φ t₀' - u t₀' x₀) < K * (φ t₀' - u t₀' x₀) :=
      mul_lt_mul_of_pos_right hK_gt hdiff_pos
    have hK_eq : K * (φ t₀' - u t₀' x₀) = ε * (Real.exp (K * (t₀' - a)) * K) := by rw [hdiff]; ring
    linarith [hode t₀' ht₀_Ioc]
  intro t ht x; by_contra hlt; push Not at hlt
  have hexp_pos : 0 < Real.exp (K * (t - a)) := Real.exp_pos _
  let ε : ℝ := (φ t - u t x) / (2 * Real.exp (K * (t - a)))
  have hlt' := hstep ε (div_pos (sub_pos.mpr hlt) (by positivity)) t ht x
  have hmul : ε * Real.exp (K * (t - a)) = (φ t - u t x) / 2 := by
    dsimp only [ε]; field_simp [hexp_pos.ne']
  linarith

/-- **Scaled weak parabolic scalar maximum principle (upper bound)**, dual to
`parabolic_lower_bound_of_ge_mul_laplaceBeltrami`. -/
theorem parabolic_upper_bound_of_le_mul_laplaceBeltrami
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {a b : ℝ} (hab : a ≤ b)
    {u u_t α : ℝ → M → ℝ} {X : (t : ℝ) → (x : M) → TangentSpace I x} {φ φ' : ℝ → ℝ}
    {F : ℝ → ℝ → ℝ} (hα_nn : ∀ t ∈ Ioc a b, ∀ x : M, 0 ≤ α t x)
    (hu_cont : ContinuousOn (fun p : ℝ × M ↦ u p.1 p.2) (Icc a b ×ˢ univ))
    (hu_space : ∀ t ∈ Ioc a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hu_time : ∀ t ∈ Ioc a b, ∀ x : M, HasDerivWithinAt (fun τ ↦ u τ x) (u_t t x) (Icc a b) t)
    (hφ_cont : ContinuousOn φ (Icc a b))
    (hφ_time : ∀ t ∈ Ioc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hinit : ∀ x : M, u a x ≤ φ a) (hode : ∀ t ∈ Ioc a b, F t (φ t) ≤ φ' t)
    (hpde : ∀ t ∈ Ioc a b, ∀ x : M,
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      u_t t x ≤ α t x * laplaceBeltrami I (u t) x + inner ℝ (X t x) (mgradient I (u t) x) +
        F t (u t x))
    (hLip : ∃ C : ℝ, ∀ t ∈ Ioc a b, ∀ x : M, φ t < u t x →
      F t (u t x) - F t (φ t) ≤ C * (u t x - φ t)) :
    ∀ t ∈ Icc a b, ∀ x : M, u t x ≤ φ t := by
  have h := parabolic_lower_bound_of_ge_mul_laplaceBeltrami (g := g) hab hα_nn
    (u := fun t x ↦ -u t x) (u_t := fun t x ↦ -u_t t x) (X := X)
    (φ := fun t ↦ -φ t) (φ' := fun t ↦ -φ' t) (F := fun t r ↦ -F t (-r))
    hu_cont.neg (fun t ht ↦ (hu_space t ht).neg) (fun t ht x ↦ (hu_time t ht x).neg)
    hφ_cont.neg (fun t ht ↦ (hφ_time t ht).neg) (fun x ↦ neg_le_neg (hinit x))
    (fun t ht ↦ by simpa only [neg_neg] using neg_le_neg (hode t ht))
    (fun t ht x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      have hneg_lap : laplaceBeltrami I (fun y ↦ -u t y) x = -laplaceBeltrami I (u t) x :=
        laplaceBeltrami_neg I (hu_space t ht) x
      have hneg_grad : mgradient I (fun y ↦ -u t y) x = -mgradient I (u t) x := by
        have hsmul := congrFun (mgradient_smul (I := I) (-1 : ℝ) (f := u t)) x
        rwa [neg_one_smul, Pi.smul_apply, neg_one_smul] at hsmul
      dsimp only; rw [hneg_lap, hneg_grad, inner_neg_right, neg_neg, mul_neg]
      linarith [hpde t ht x])
    (let ⟨C, hC⟩ := hLip; ⟨C, fun t ht x hlt ↦ by
      simp only [neg_neg, sub_neg_eq_add]; linarith [hC t ht x (by linarith)]⟩)
  intro t ht x; linarith [h t ht x]

omit [I.Boundaryless] [CompactSpace M] in
/-- Smoothness (`C^2`) of `y ↦ metricScalarCurvature g y`. -/
theorem contMDiff_metricScalarCurvature_slice
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    ContMDiff I 𝓘(ℝ) 2 (fun y ↦ metricScalarCurvature g y) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [show (fun y ↦ metricScalarCurvature g y) = (leviCivitaConnection I M).scalarCurvature from
    funext fun y ↦ metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl) y]
  exact ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp)

omit [I.Boundaryless] [CompactSpace M] in
/-- Joint continuity of `metricScalarCurvature` on `Icc a b ×ˢ univ` for a smooth family on
`Ico a c` (`a ≤ b < c`). -/
theorem continuousOn_metricScalarCurvature_Icc
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b < c)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Ico a c ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × M ↦ metricScalarCurvature (g p.1) p.2) (Icc a b ×ˢ Set.univ) :=
  (continuousOn_metricScalarCurvature_Ico (lt_of_le_of_lt hab hbc) hg).mono
    (prod_mono (Icc_subset_Ico_right hbc) Subset.rfl)

/-- **Riccati scalar curvature lower bound along Yamabe flow on `Ico a c`** (`finrank ℝ E ≥ 1`):
if `R(a) ≥ m` and `1 - m * (b - a) > 0`, then `R(t, x) ≥ m / (1 - m * (t - a))` on `[a, b] × M`. -/
theorem IsSmoothYamabeFlowOn.scalarCurvature_ge_riccati_on_Ico (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c m : ℝ} (hab : a ≤ b) (hbc : b < c) (hg : IsSmoothYamabeFlowOn g (Ico a c))
    (hinit : ∀ x : M, m ≤ metricScalarCurvature (g a) x) (hden : 0 < 1 - m * (b - a)) :
    ∀ t ∈ Icc a b, ∀ x : M, m / (1 - m * (t - a)) ≤ metricScalarCurvature (g t) x := by
  have hn1 : 0 ≤ (finrank ℝ E : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (finrank ℝ E : ℝ) := Nat.one_le_cast.mpr hn; linarith
  have hden_pos (t : ℝ) (ht : t ∈ Icc a b) : 0 < 1 - m * (t - a) := by
    rcases le_or_gt m 0 with hm | hm
    · linarith [mul_nonpos_of_nonpos_of_nonneg hm (sub_nonneg.mpr ht.1)]
    · linarith [mul_le_mul_of_nonneg_left (show t - a ≤ b - a by linarith [ht.2]) hm.le]
  let φ : ℝ → ℝ := fun t ↦ m / (1 - m * (t - a))
  have hφ_deriv (t : ℝ) (ht : t ∈ Ioc a b) : HasDerivAt φ (φ t ^ 2) t := by
    have hd : HasDerivAt (fun τ ↦ 1 - m * (τ - a)) (-m) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub
        (((hasDerivAt_id' t).sub_const a).const_mul m)).congr_deriv (by ring)
    refine ((hasDerivAt_const t m).div hd (hden_pos t ⟨ht.1.le, ht.2⟩).ne').congr_deriv ?_
    dsimp only [φ]; field_simp [(hden_pos t ⟨ht.1.le, ht.2⟩).ne']; ring
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    continuousOn_const.div (continuousOn_const.sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      fun t ht ↦ (hden_pos t ht).ne'
  obtain ⟨M_φ, hM_φ⟩ : ∃ M_φ : ℝ, ∀ t ∈ Icc a b, |φ t| ≤ M_φ := by
    obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hφ_cont.norm
    exact ⟨‖φ t₀‖, fun t ht ↦ by simpa [Real.norm_eq_abs] using ht₀ ht⟩
  refine parabolic_lower_bound_of_ge_mul_laplaceBeltrami (g := g) hab
    (α := fun _ _ ↦ (finrank ℝ E : ℝ) - 1) (u := fun t x ↦ metricScalarCurvature (g t) x)
    (u_t := fun t x ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      ((finrank ℝ E : ℝ) - 1) * laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        (leviCivitaConnection I M).scalarCurvature x ^ 2)
    (X := fun _ _ ↦ 0) (φ := φ) (φ' := fun t ↦ φ t ^ 2) (F := fun _ s ↦ s ^ 2)
    (fun _ _ _ ↦ hn1) (continuousOn_metricScalarCurvature_Icc hab hbc hg.smooth)
    (fun t _ ↦ contMDiff_metricScalarCurvature_slice (g t))
    (fun t ht x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      exact ((hg.mono Ioo_subset_Ico_self).hasDerivAt_scalarCurvature isOpen_Ioo
        ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩ (fun _ _ _ ↦ rfl) x).hasDerivWithinAt)
    hφ_cont (fun t ht ↦ (hφ_deriv t ht).hasDerivWithinAt)
    (fun x ↦ by simpa [φ] using hinit x) (fun _ _ ↦ le_rfl)
    (fun t _ x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      dsimp only
      rw [show (fun y ↦ metricScalarCurvature (g t) y) =
            (leviCivitaConnection I M).scalarCurvature from
          funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y,
        metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x,
        inner_zero_left, add_zero])
    ⟨2 * max M_φ 0, fun t ht x hlt ↦ ?_⟩
  have h1 : φ t ≤ max M_φ 0 := le_trans (le_abs_self _)
    (le_trans (hM_φ t ⟨ht.1.le, ht.2⟩) (le_max_left _ _))
  have h2 : -(max M_φ 0) ≤ φ t := by
    linarith [neg_abs_le (φ t), hM_φ t ⟨ht.1.le, ht.2⟩, le_max_left M_φ 0]
  rcases le_or_gt ( -(max M_φ 0) ) (metricScalarCurvature (g t) x) with hge | hneg
  · nlinarith [sub_pos.mpr hlt]
  · have : φ t ^ 2 ≤ metricScalarCurvature (g t) x ^ 2 := by nlinarith
    linarith [mul_nonneg (show 0 ≤ 2 * max M_φ 0 by positivity) (sub_nonneg.mpr hlt.le)]

/-- **Lower bound on scalar curvature is preserved along Yamabe flow on `Ico a c`** (`n ≥ 1`):
if `R(a, ·) ≥ m`, then `R(t, x) ≥ m` on `[a, b] × M` (`∂_t R = (n - 1) Δ R + R² ≥ (n - 1) Δ R`). -/
theorem IsSmoothYamabeFlowOn.scalarCurvature_ge_of_lower_bound_on_Ico (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c m : ℝ} (hab : a ≤ b) (hbc : b < c) (hg : IsSmoothYamabeFlowOn g (Ico a c))
    (hinit : ∀ x : M, m ≤ metricScalarCurvature (g a) x) :
    ∀ t ∈ Icc a b, ∀ x : M, m ≤ metricScalarCurvature (g t) x := by
  have hn1 : 0 ≤ (finrank ℝ E : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (finrank ℝ E : ℝ) := Nat.one_le_cast.mpr hn; linarith
  refine parabolic_lower_bound_of_ge_mul_laplaceBeltrami (g := g) hab
    (α := fun _ _ ↦ (finrank ℝ E : ℝ) - 1) (u := fun t x ↦ metricScalarCurvature (g t) x)
    (u_t := fun t x ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      ((finrank ℝ E : ℝ) - 1) * laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        (leviCivitaConnection I M).scalarCurvature x ^ 2)
    (X := fun _ _ ↦ 0) (φ := fun _ ↦ m) (φ' := fun _ ↦ 0) (F := fun _ _ ↦ 0)
    (fun _ _ _ ↦ hn1) (continuousOn_metricScalarCurvature_Icc hab hbc hg.smooth)
    (fun t _ ↦ contMDiff_metricScalarCurvature_slice (g t))
    (fun t ht x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      exact ((hg.mono Ioo_subset_Ico_self).hasDerivAt_scalarCurvature isOpen_Ioo
        ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩ (fun _ _ _ ↦ rfl) x).hasDerivWithinAt)
    continuousOn_const (fun t _ ↦ (hasDerivAt_const t m).hasDerivWithinAt) hinit (fun _ _ ↦ le_rfl)
    (fun t _ x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      dsimp only
      rw [show (fun y ↦ metricScalarCurvature (g t) y) =
            (leviCivitaConnection I M).scalarCurvature from
          funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y,
        inner_zero_left, add_zero, add_zero]
      linarith [sq_nonneg ((leviCivitaConnection I M).scalarCurvature x)])
    ⟨0, fun _ _ _ _ ↦ by simp⟩

/-- **Positive scalar curvature is preserved along Yamabe flow on `Ico a c`** (`n ≥ 1`). -/
theorem IsSmoothYamabeFlowOn.scalarCurvature_pos_on_Ico (hn : 1 ≤ finrank ℝ E)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) (hg : IsSmoothYamabeFlowOn g (Ico a c))
    (hinit : ∀ x : M, 0 < metricScalarCurvature (g a) x) :
    ∀ t ∈ Icc a b, ∀ x : M, 0 < metricScalarCurvature (g t) x := fun t ht x ↦ by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g a).toRiemannianMetric⟩
  have ha_cont : Continuous (fun y ↦ metricScalarCurvature (g a) y) :=
    (contMDiff_metricScalarCurvature_slice (g a)).continuous
  obtain ⟨x_min, _, hx_min⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩ ha_cont.continuousOn
  exact lt_of_lt_of_le (hinit x_min)
    (hg.scalarCurvature_ge_of_lower_bound_on_Ico hn hab hbc (fun y ↦ hx_min (mem_univ y)) t ht x)

/-- **Exponential lower bound for scalar curvature along 2D normalized Ricci flow**:
on a closed oriented 2-surface, `r = metricAverageScalarCurvature I M (g a)` is constant along
normalized Ricci flow, and `∂_t R = Δ R + R² - r R ≥ Δ R - r R`, so `R(a) ≥ m` implies
`R(t, x) ≥ m * exp(-r * (t - a))` on `[a, b] × M`. -/
theorem IsSmoothNormalizedRicciFlowOn.scalarCurvature_surface_exp_lower_bound_on_Ico
    [MeasurableSpace M] [BorelSpace M] (hdim : finrank ℝ E = 2)
    (o : Manifold.Orientation I M (Fin 2))
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c m : ℝ} (hab : a ≤ b) (hbc : b < c) (hg : IsSmoothNormalizedRicciFlowOn g (Ico a c))
    (hinit : ∀ x : M, m ≤ metricScalarCurvature (g a) x) :
    ∀ t ∈ Icc a b, ∀ x : M,
      m * Real.exp (-metricAverageScalarCurvature I M (g a) * (t - a)) ≤
        metricScalarCurvature (g t) x := by
  let r : ℝ := metricAverageScalarCurvature I M (g a)
  exact parabolic_lower_bound_exp (g := g) (c := -r) (m := m)
    (u := fun t x ↦ metricScalarCurvature (g t) x)
    (u_t := fun t x ↦
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
        (leviCivitaConnection I M).scalarCurvature x *
          ((leviCivitaConnection I M).scalarCurvature x -
            metricAverageScalarCurvature I M (g t)))
    (X := fun _ _ ↦ 0) hab (continuousOn_metricScalarCurvature_Icc hab hbc hg.smooth)
    (fun t _ ↦ contMDiff_metricScalarCurvature_slice (g t))
    (fun t ht x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      exact ((hg.mono Ioo_subset_Ico_self).hasDerivAt_scalarCurvature_surface hdim isOpen_Ioo
        ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩ (fun _ _ _ ↦ rfl) x).hasDerivWithinAt) hinit
    (fun t ht x ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      have hr_eq : metricAverageScalarCurvature I M (g t) = r :=
        hg.metricAverageScalarCurvature_eq_const_on_Ico hdim o ⟨ht.1.le, lt_of_le_of_lt ht.2 hbc⟩
      dsimp only
      rw [show (fun y ↦ metricScalarCurvature (g t) y) =
            (leviCivitaConnection I M).scalarCurvature from
          funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y,
        metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x,
        hr_eq, inner_zero_left, add_zero]
      nlinarith [sq_nonneg ((leviCivitaConnection I M).scalarCurvature x)])

end ScaledParabolicComparison

/-! ### 3. Algebraic Ricci Norm Bounds and 3D Nonnegativity & Upper Pinching Preservation -/

section UpperPinching3D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Upper bound `|Ric|² ≤ Scal²` when `Ric ≥ 0`**: for any Riemannian manifold with nonnegative
Ricci curvature at `x`, the squared norm of the Ricci tensor is at most `Scal(x)²`. -/
theorem ricciNormSq_le_scalarCurvature_sq_of_nonneg
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {x : M} (hRic : ∀ v : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x v v) :
    bilinTensorNormSq I M (ricciTensorCLM I M x) ≤
      (leviCivitaConnection I M).scalarCurvature x ^ 2 := by
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun u ↦ (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (ricciTensorCLM I M x u)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hA_in (u v : TangentSpace I x) :
      inner ℝ (A u) v = (leviCivitaConnection I M).ricciTensor x u v := by
    change inner ℝ ((InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (ricciTensorCLM I M x u)) v = _
    rw [InnerProductSpace.toDual_symm_apply, ricciTensorCLM_apply]
  have hA_sym : A.IsSymmetric := fun u v ↦ by
    rw [hA_in, real_inner_comm, hA_in]
    exact IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x u v
  let e := hA_sym.eigenvectorBasis rfl
  let lam := hA_sym.eigenvalues rfl
  have heig (i j : _) :
      (leviCivitaConnection I M).ricciTensor x (e i) (e j) = if i = j then lam i else 0 := by
    rw [← hA_in, hA_sym.apply_eigenvectorBasis rfl i, real_inner_smul_left,
      orthonormal_iff_ite.mp e.orthonormal i j]
    split_ifs <;> simp [lam]
  have hlam_nn (i : _) : 0 ≤ lam i := by simpa [heig i i] using hRic (e i)
  have hR_eq : (leviCivitaConnection I M).scalarCurvature x = ∑ i, lam i := by
    rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x e]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [heig i i]
  have hS2_eq : bilinTensorNormSq I M (ricciTensorCLM I M x) = ∑ i, lam i ^ 2 := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd (j : _) : ricciTensorCLM I M x (e i) (e j) * ricciTensorCLM I M x (e i) (e j) =
        if i = j then lam i ^ 2 else 0 := by rw [ricciTensorCLM_apply, heig i j]; split_ifs <;> ring
    simp only [hd, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hR_eq, hS2_eq]; exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hlam_nn i

/-- Metric-bundled form of `ricciNormSq_le_scalarCurvature_sq_of_nonneg`. -/
theorem metricRicciNormSq_le_scalarCurvature_sq_of_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) {x : M}
    (hRic : ∀ v : TangentSpace I x, 0 ≤ metricRicciCLM g x v v) :
    metricRicciNormSq g x ≤ metricScalarCurvature g x ^ 2 := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  rw [metricRicciNormSq_eq_bilinTensorNormSq g (fun _ _ _ ↦ rfl),
    metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl)]
  exact ricciNormSq_le_scalarCurvature_sq_of_nonneg fun v ↦ by
    simpa [metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl), ricciTensorCLM_apply] using hRic v

private def ricciSqCLM_pm [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  (LinearMap.toContinuousLinearMap.comp (LinearMap.mk₂ ℝ (fun v w ↦ ∑ j,
    (leviCivitaConnection I M).ricciTensor x v (b j) *
      (leviCivitaConnection I M).ricciTensor x w (b j))
    (fun v₁ v₂ w ↦ by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [map_add, add_mul])
    (fun c v w ↦ by
      simp only [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [map_smul, mul_assoc])
    (fun v w₁ w₂ ↦ by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [map_add, mul_add])
    (fun c v w ↦ by
      simp only [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [map_smul]; ring))).toContinuousLinearMap

private theorem ricciSqCLM_pm_apply [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] (x : M)
    (v w : TangentSpace I x) :
    ricciSqCLM_pm (I := I) x v w =
      ∑ j, (leviCivitaConnection I M).ricciTensor x v
          (stdOrthonormalBasis ℝ (TangentSpace I x) j) *
        (leviCivitaConnection I M).ricciTensor x w
          (stdOrthonormalBasis ℝ (TangentSpace I x) j) := rfl

private theorem nonneg_ricci_reaction_3d_pos {R c μ ν τ K : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hK : 3 * |R| + 10 ≤ K) (hsum : -c + μ + ν = R) :
    0 < 3 * R * (-c) - 6 * (-c) ^ 2 +
      (2 * ((-c) ^ 2 + μ ^ 2 + ν ^ 2 + 2 * τ ^ 2) - R ^ 2) + (K - 2 * (-c)) * c := by
  have hμν : (R + c) ^ 2 ≤ 2 * (μ ^ 2 + ν ^ 2) := by
    have h1 : μ + ν = R + c := by linear_combination hsum
    have hsq : (μ + ν) ^ 2 ≤ 2 * (μ ^ 2 + ν ^ 2) := by nlinarith [sq_nonneg (μ - ν)]
    rwa [h1] at hsq
  have htau : 0 ≤ 4 * τ ^ 2 := by positivity
  have halg : 3 * R * (-c) - 6 * (-c) ^ 2 + (2 * ((-c) ^ 2 + (R + c) ^ 2 / 2) - R ^ 2) +
      (K - 2 * (-c)) * c = (K - R - c) * c := by ring
  have hKR : R ≤ |R| := le_abs_self R
  have hlin : 0 < K - R - c := by linarith [abs_nonneg R]
  nlinarith [mul_pos hlin hc0]

private theorem upper_pinching_reaction_3d_pos_diag {γ R c l2 l3 K : ℝ}
    (hγ : 1 / 3 ≤ γ) (hR : 0 ≤ R) (hc0 : 0 < c)
    (hl2_up : l2 ≤ γ * R + c) (hl3_up : l3 ≤ γ * R + c) (hl2_nn : 0 ≤ l2) (hl3_nn : 0 ≤ l3)
    (hK : (12 * γ ^ 2 + 12 * γ + 9) * R + 10 ≤ K) (hsum : (γ * R + c) + l2 + l3 = R) :
    0 < -(3 + 2 * γ) * R * (γ * R + c) + 6 * (γ * R + c) ^ 2 +
      (2 * (γ - 1) * ((γ * R + c) ^ 2 + l2 ^ 2 + l3 ^ 2) + R ^ 2) +
      (K - 2 * (γ * R + c)) * c := by
  have hγ_le1 : γ ≤ 1 := by
    by_contra hgt; push Not at hgt
    linarith [mul_nonpos_of_nonpos_of_nonneg (show 1 - γ ≤ 0 by linarith) hR]
  have h1 : l2 + l3 = (1 - γ) * R - c := by linear_combination hsum
  have hprod : 0 ≤ (γ * R + c - l2) * (γ * R + c - l3) := mul_nonneg (by linarith) (by linarith)
  have hS2_up : l2 ^ 2 + l3 ^ 2 ≤ (γ * R + c) ^ 2 + ((1 - 2 * γ) * R - 2 * c) ^ 2 := by
    have hexp : ((γ * R + c) ^ 2 + ((1 - 2 * γ) * R - 2 * c) ^ 2) - (l2 ^ 2 + l3 ^ 2) =
        2 * ((γ * R + c - l2) * (γ * R + c - l3)) := by
      rw [show l3 = (1 - γ) * R - c - l2 by linear_combination h1]; ring
    linarith
  have hmul_le : 2 * (γ - 1) * ((γ * R + c) ^ 2 + ((1 - 2 * γ) * R - 2 * c) ^ 2) ≤
      2 * (γ - 1) * (l2 ^ 2 + l3 ^ 2) := mul_le_mul_of_nonpos_left hS2_up (by linarith)
  have halg : -(3 + 2 * γ) * R * (γ * R + c) + 6 * (γ * R + c) ^ 2 +
      (2 * (γ - 1) * (2 * (γ * R + c) ^ 2 + ((1 - 2 * γ) * R - 2 * c) ^ 2) + R ^ 2) +
      (K - 2 * (γ * R + c)) * c = (12 * γ ^ 3 - 16 * γ ^ 2 + 7 * γ - 1) * R ^ 2 +
        (K + (24 * γ ^ 2 - 24 * γ + 5) * R + (12 * γ - 8) * c) * c := by ring
  have hR2_nn : 0 ≤ (12 * γ ^ 3 - 16 * γ ^ 2 + 7 * γ - 1) * R ^ 2 := by
    rw [show 12 * γ ^ 3 - 16 * γ ^ 2 + 7 * γ - 1 = (3 * γ - 1) * (2 * γ - 1) ^ 2 by ring]
    have : 0 ≤ 3 * γ - 1 := by linarith
    positivity
  have hcR : c ≤ R := le_trans (by linarith : c ≤ (1 - γ) * R)
    (mul_le_of_le_one_left hR (by linarith))
  have hlin_pos : 0 < K + (24 * γ ^ 2 - 24 * γ + 5) * R + (12 * γ - 8) * c := by
    have hq : -(12 * γ ^ 2 + 12 * γ + 5) * R ≤ (24 * γ ^ 2 - 24 * γ + 5) * R :=
      mul_le_mul_of_nonneg_right (by nlinarith) hR
    have h12c : -4 * c ≤ (12 * γ - 8) * c := mul_le_mul_of_nonneg_right (by linarith) hc0.le
    linarith
  nlinarith [mul_pos hlin_pos hc0]

private theorem nonneg_ricci_perturbation_3d_at
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    (hdim : finrank ℝ E = 3) {c₀ K : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1) {x : M}
    (hK : 3 * |(leviCivitaConnection I M).scalarCurvature x| + 10 ≤ K)
    {v : TangentSpace I x} (hv : inner ℝ v v = 1)
    (hRic_eig : ∀ w : TangentSpace I x,
      (leviCivitaConnection I M).ricciTensor x w v = -c₀ * inner ℝ w v) :
    let R := (leviCivitaConnection I M).scalarCurvature x
    0 < 3 * R * (leviCivitaConnection I M).ricciTensor x v v -
      6 * ricciSqCLM_pm (I := I) x v v +
      (2 * bilinTensorNormSq I M (ricciTensorCLM I M x) - R ^ 2) +
      K * c₀ + c₀ * (-2 * (leviCivitaConnection I M).ricciTensor x v v) := by
  dsimp only; set R := (leviCivitaConnection I M).scalarCurvature x
  have hv_norm : ‖v‖ = 1 := by
    have h1 : ⟪v, v⟫_ℝ = 1 := hv
    rw [real_inner_self_eq_norm_sq, sq_eq_one_iff] at h1
    exact h1.elim id fun h ↦ by linarith [norm_nonneg v]
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
  let W := (ℝ ∙ v)ᗮ
  have hfin_W : finrank ℝ W = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_span_singleton hv_ne, finrank_tangentSpace, hdim] at h1
    change 1 + finrank ℝ W = 3 at h1; omega
  let bW := stdOrthonormalBasis ℝ W
  let i0 : Fin (finrank ℝ W) := ⟨0, by rw [hfin_W]; decide⟩
  let i1 : Fin (finrank ℝ W) := ⟨1, by rw [hfin_W]; decide⟩
  let e₁ : TangentSpace I x := (bW i0 : TangentSpace I x)
  let e₂ : TangentSpace I x := (bW i1 : TangentSpace I x)
  have hve₁ : inner ℝ v e₁ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bW i0).property
  have hve₂ : inner ℝ v e₂ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bW i1).property
  have he₁e₂ : inner ℝ e₁ e₂ = 0 := bW.orthonormal.2 (by simp [Fin.ext_iff, i0, i1])
  let vec : Fin 3 → TangentSpace I x := ![v, e₁, e₂]
  have hvec_orth : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
      simp [vec, hv_norm, show ‖e₁‖ = 1 from bW.orthonormal.1 i0,
        show ‖e₂‖ = 1 from bW.orthonormal.1 i1, hve₁, hve₂, he₁e₂,
        show inner ℝ e₁ v = 0 from (real_inner_comm v e₁).trans hve₁,
        show inner ℝ e₂ v = 0 from (real_inner_comm v e₂).trans hve₂,
        show inner ℝ e₂ e₁ = 0 from (real_inner_comm e₁ e₂).trans he₁e₂]
  let b3 : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk hvec_orth (hvec_orth.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_tangentSpace, hdim])).ge
  have hb3_0 : b3 0 = v := by simp [b3, vec, OrthonormalBasis.coe_mk]
  have hb3_1 : b3 1 = e₁ := by simp [b3, vec, OrthonormalBasis.coe_mk]
  have hb3_2 : b3 2 = e₂ := by simp [b3, vec, OrthonormalBasis.coe_mk]
  let μ := (leviCivitaConnection I M).ricciTensor x e₁ e₁
  let ν := (leviCivitaConnection I M).ricciTensor x e₂ e₂
  let τ := (leviCivitaConnection I M).ricciTensor x e₁ e₂
  have hR_sum : -c₀ + μ + ν = R := by
    have hsc := (leviCivitaConnection I M).scalarCurvature_eq_sum x b3
    rw [Fin.sum_univ_three, hb3_0, hb3_1, hb3_2, hRic_eig v, hv, mul_one] at hsc; exact hsc.symm
  have hsym := IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x
  have hnorm_eq : bilinTensorNormSq I M (ricciTensorCLM I M x) =
      (-c₀) ^ 2 + μ ^ 2 + ν ^ 2 + 2 * τ ^ 2 := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b3]
    simp only [Fin.sum_univ_three, hb3_0, hb3_1, hb3_2, ricciTensorCLM_apply]
    rw [hRic_eig v, hRic_eig e₁, hRic_eig e₂, hsym v e₁, hsym v e₂, hRic_eig e₁,
      hRic_eig e₂, hsym e₂ e₁, real_inner_comm v e₁, real_inner_comm v e₂, hve₁, hve₂, hv]; ring
  have hsq_eq : ricciSqCLM_pm (I := I) x v v = (-c₀) ^ 2 := by
    rw [ricciSqCLM_pm_apply]; let b0 := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hterm (j : _) : (leviCivitaConnection I M).ricciTensor x v (b0 j) =
        -c₀ * inner ℝ (b0 j) v := by rw [hsym, hRic_eig (b0 j)]
    change ∑ j, (leviCivitaConnection I M).ricciTensor x v (b0 j) *
      (leviCivitaConnection I M).ricciTensor x v (b0 j) = _
    simp_rw [hterm]
    rw [show ∑ j, -c₀ * inner ℝ (b0 j) v * (-c₀ * inner ℝ (b0 j) v) =
        (-c₀) ^ 2 * ∑ j, inner ℝ (b0 j) v ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      b0.sum_sq_inner_right v, hv_norm, one_pow, mul_one]
  rw [hsq_eq, hnorm_eq, hRic_eig v, hv, mul_one]
  linarith [nonneg_ricci_reaction_3d_pos (τ := τ) hc₀_pos hc₀_le hK hR_sum]

/-- **Three-dimensional Ricci nonnegativity preservation from continuous initial data**:
on a compact boundaryless 3-manifold carrying a smooth Ricci flow on `Ioo a c` (`a ≤ b < c`) whose
metric, Ricci tensor, and scalar curvature extend continuously to `Icc a b ×ˢ univ`, if
`Ric(a) ≥ 0`, then `Ric(t) ≥ 0` holds for all `t ∈ Icc a b`. -/
theorem ricciFlow_ricci_nonneg_preserved_dim_three_of_continuousOn
    [I.Boundaryless] [CompactSpace M] (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) (hgU : IsSmoothRicciFlowOn g (Ioo a c))
    (hg_cont : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 ((g q.1).inner q.2)) (Icc a b ×ˢ Set.univ))
    (hT_cont : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (metricRicciCLM (g q.1) q.2)) (Icc a b ×ˢ Set.univ))
    (hR_cont_raw : ContinuousOn (fun q : ℝ × M ↦ metricScalarCurvature (g q.1) q.2)
      (Icc a b ×ˢ Set.univ))
    (hRic0 : ∀ x (v : TangentSpace I x), 0 ≤ metricRicciCLM (g a) x v v) :
    ∀ t ∈ Icc a b, ∀ x (v : TangentSpace I x), 0 ≤ metricRicciCLM (g t) x v v := by
  have hR_cont : ContinuousOn (fun q : ℝ × M ↦ |metricScalarCurvature (g q.1) q.2|)
      (Icc a b ×ˢ Set.univ) := hR_cont_raw.abs
  obtain ⟨R_abs, hRabs_nn, hRabs⟩ : ∃ R_abs : ℝ, 0 ≤ R_abs ∧
      ∀ t ∈ Icc a b, ∀ x : M, |metricScalarCurvature (g t) x| ≤ R_abs := by
    by_cases hM : Nonempty M
    · obtain ⟨x₀⟩ := hM
      obtain ⟨p_max, _, hp_max⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
        ⟨(a, x₀), ⟨⟨le_rfl, hab⟩, mem_univ x₀⟩⟩ hR_cont
      exact ⟨|metricScalarCurvature (g p_max.1) p_max.2|, abs_nonneg _,
        fun t ht x ↦ hp_max (show (t, x) ∈ Icc a b ×ˢ Set.univ from ⟨ht, mem_univ x⟩)⟩
    · exact ⟨0, le_rfl, fun _ _ x ↦ (hM ⟨x⟩).elim⟩
  let T : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun t ↦ metricRicciCLM (g t)
  let g_t : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun t x ↦ (-2 : ℝ) • metricRicciCLM (g t) x
  let T_t : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun t x ↦
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    bilinTensorLaplacian I M (ricciTensorCLM I M) x +
      (3 * (leviCivitaConnection I M).scalarCurvature x) • ricciTensorCLM I M x -
      (6 : ℝ) • ricciSqCLM_pm (I := I) x +
      (2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
        (leviCivitaConnection I M).scalarCurvature x ^ 2) • (g t).inner x
  have hg_time : ∀ t ∈ Ioc a b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun τ ↦ (g τ).inner x v w) (g_t t x v w) (Icc a b) t := fun t ht x v w ↦ by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    have hd := hgU.hasDerivAt_inner ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩ (fun _ _ _ ↦ rfl) x v w
    rw [show -2 * (leviCivitaConnection I M).ricciTensor x v w = g_t t x v w by
      simp [g_t, metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl), ricciTensorCLM_apply]]
      at hd
    exact hd.hasDerivWithinAt
  have hT_time : ∀ t ∈ Ioc a b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun τ ↦ T τ x v w) (T_t t x v w) (Icc a b) t := fun t ht x v w ↦ by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let b0 := stdOrthonormalBasis ℝ (TangentSpace I x)
    refine ((hgU.hasDerivAt_ricciTensor_dim_three isOpen_Ioo ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩
      (fun _ _ _ ↦ rfl) hdim x b0 v w).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ metricRicciCLM_eq_toNondegenerateMetric (g τ) x v w)
      |>.congr_deriv ?_).hasDerivWithinAt
    dsimp only [T_t]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ricciTensorCLM_apply]; rfl
  let K : ℝ := 3 * R_abs + 10
  refine tensor_nonneg_of_perturbation_ineq (by omega) hab hg_cont hg_time hT_cont
    (fun t _ x v w ↦ metricRicciCLM_symm (g t) x v w)
    (fun t _ ↦ by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      exact (contMDiff_ricciTensorCLM I M).congr fun y ↦ congrArg (TotalSpace.mk' _ y)
        (metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl) y))
    hT_time hRic0 ⟨K, Real.exp (-(K * (b - a))), Real.exp_pos _,
      fun δ hδ t ht x v hv hnn hzero ↦ ?_⟩
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  let c₀ : ℝ := δ * Real.exp (K * (t - a))
  have hc₀_pos : 0 < c₀ := mul_pos hδ.1 (Real.exp_pos _)
  have hc₀_le : c₀ ≤ 1 := by
    calc c₀ ≤ Real.exp (-(K * (b - a))) * Real.exp (K * (b - a)) :=
          mul_le_mul hδ.2.le (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by dsimp [K]; linarith)))
            (Real.exp_pos _).le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hK_ge : 3 * |(leviCivitaConnection I M).scalarCurvature x| + 10 ≤ K := by
    have := metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x ▸
      hRabs t ⟨ht.1.le, ht.2⟩ x
    dsimp [K]; linarith
  let S : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := T t x + c₀ • (g t).inner x
  have hS_null : ∀ w, S w v = 0 :=
    symm_apply_eq_zero_of_nonneg_of_apply_self_eq_zero S
      (fun a₁ a₂ ↦ by simp only [S, T, add_apply, smul_apply, metricRicciCLM_symm, (g t).symm])
      (fun w ↦ by simpa only [S, c₀, K, add_apply, smul_apply, smul_eq_mul] using hnn x w)
      (by simpa only [S, c₀, K, add_apply, smul_apply, smul_eq_mul, hv, mul_one] using hzero)
  have hRic_eig (w : TangentSpace I x) :
      (leviCivitaConnection I M).ricciTensor x w v = -c₀ * inner ℝ w v := by
    have h0 := hS_null w
    simp only [S, T, add_apply, smul_apply, smul_eq_mul,
      metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl), ricciTensorCLM_apply] at h0
    change (leviCivitaConnection I M).ricciTensor x w v + c₀ * inner ℝ w v = 0 at h0; linarith
  have hpos := nonneg_ricci_perturbation_3d_at hdim hc₀_pos hc₀_le hK_ge hv hRic_eig
  have hTeq : metricRicciCLM (g t) = ricciTensorCLM I M :=
    funext fun y ↦ metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl) y
  have hT_eval : T_t t x v v = bilinTensorLaplacian I M (ricciTensorCLM I M) x v v +
      3 * (leviCivitaConnection I M).scalarCurvature x *
        (leviCivitaConnection I M).ricciTensor x v v -
      6 * ricciSqCLM_pm (I := I) x v v +
      (2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
        (leviCivitaConnection I M).scalarCurvature x ^ 2) := by
    dsimp only [T_t]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ricciTensorCLM_apply, hv, mul_one]
  have hgt_eval : g_t t x v v = -2 * (leviCivitaConnection I M).ricciTensor x v v := by
    simp [g_t, metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl), ricciTensorCLM_apply]
  dsimp only; rw [hTeq, hT_eval, hgt_eval, show δ * K * Real.exp (K * (t - a)) = K * c₀ by
    dsimp [c₀]; ring]
  change bilinTensorLaplacian I M (ricciTensorCLM I M) x v v < _ + K * c₀ +
    c₀ * (-2 * (leviCivitaConnection I M).ricciTensor x v v)
  linarith

/-- **Three-dimensional Ricci nonnegativity preservation on `Ico a c`**:
on a compact boundaryless 3-manifold carrying a smooth Ricci flow on `Ico a c`, if `Ric(a) ≥ 0`,
then `Ric(t) ≥ 0` holds for all `t ∈ Icc a b` (`b < c`). -/
theorem ricciFlow_ricci_nonneg_preserved_dim_three_on_Ico
    [I.Boundaryless] [CompactSpace M] (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) (hg : IsSmoothRicciFlowOn g (Ico a c))
    (hRic0 : ∀ x (v : TangentSpace I x), 0 ≤ metricRicciCLM (g a) x v v) :
    ∀ t ∈ Icc a b, ∀ x (v : TangentSpace I x), 0 ≤ metricRicciCLM (g t) x v v :=
  have hac : a < c := lt_of_le_of_lt hab hbc
  ricciFlow_ricci_nonneg_preserved_dim_three_of_continuousOn hdim hab hbc
    (hg.mono Ioo_subset_Ico_self)
    (hg.smooth.continuousOn.mono (prod_mono (Icc_subset_Ico_right hbc) Subset.rfl))
    ((continuousOn_metricRicciCLM_Ico hac hg.smooth).mono
      (prod_mono (Icc_subset_Ico_right hbc) Subset.rfl))
    ((continuousOn_metricScalarCurvature_Ico hac hg.smooth).mono
      (prod_mono (Icc_subset_Ico_right hbc) Subset.rfl)) hRic0

private theorem upper_pinching_perturbation_3d_at
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    (hdim : finrank ℝ E = 3) {γ c₀ K : ℝ} (hγ : 1 / 3 ≤ γ) (hc₀_pos : 0 < c₀) {x : M}
    (hR_nn : 0 ≤ (leviCivitaConnection I M).scalarCurvature x)
    (hRic_nn : ∀ w : TangentSpace I x, 0 ≤ (leviCivitaConnection I M).ricciTensor x w w)
    (hRic_up : ∀ w : TangentSpace I x,
      (leviCivitaConnection I M).ricciTensor x w w ≤
        (γ * (leviCivitaConnection I M).scalarCurvature x + c₀) * inner ℝ w w)
    (hK : (12 * γ ^ 2 + 12 * γ + 9) * (leviCivitaConnection I M).scalarCurvature x + 10 ≤ K)
    {v : TangentSpace I x} (hv : inner ℝ v v = 1)
    (hRic_eig : ∀ w : TangentSpace I x,
      (leviCivitaConnection I M).ricciTensor x w v =
        (γ * (leviCivitaConnection I M).scalarCurvature x + c₀) * inner ℝ w v) :
    let R := (leviCivitaConnection I M).scalarCurvature x
    0 < -(3 + 2 * γ) * R * (leviCivitaConnection I M).ricciTensor x v v +
      6 * ricciSqCLM_pm (I := I) x v v +
      (2 * (γ - 1) * bilinTensorNormSq I M (ricciTensorCLM I M x) + R ^ 2) +
      K * c₀ + c₀ * (-2 * (leviCivitaConnection I M).ricciTensor x v v) := by
  dsimp only; set R := (leviCivitaConnection I M).scalarCurvature x
  have hv_norm : ‖v‖ = 1 := by
    have h1 : ⟪v, v⟫_ℝ = 1 := hv
    rw [real_inner_self_eq_norm_sq, sq_eq_one_iff] at h1
    exact h1.elim id fun h ↦ by linarith [norm_nonneg v]
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
  let W := (ℝ ∙ v)ᗮ
  have hfin_W : finrank ℝ W = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_span_singleton hv_ne, finrank_tangentSpace, hdim] at h1
    change 1 + finrank ℝ W = 3 at h1; omega
  have hsym := IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x
  let A_W : W →ₗ[ℝ] W :=
    { toFun := fun u ↦ (InnerProductSpace.toDual ℝ W).symm
        ((ricciTensorCLM I M x u.val).comp W.subtypeL)
      map_add' := fun u₁ u₂ ↦ (InnerProductSpace.toDual ℝ W).injective
        (by ext w; simp [ContinuousLinearMap.comp_apply])
      map_smul' := fun c u ↦ (InnerProductSpace.toDual ℝ W).injective
        (by ext w; simp [ContinuousLinearMap.comp_apply]) }
  have hAW_in (u w : W) : inner ℝ (A_W u) w =
      (leviCivitaConnection I M).ricciTensor x u.val w.val := by
    change inner ℝ ((InnerProductSpace.toDual ℝ W).symm
      ((ricciTensorCLM I M x u.val).comp W.subtypeL)) w = _
    rw [InnerProductSpace.toDual_symm_apply]; simp [ricciTensorCLM_apply]
  have hAW_sym : A_W.IsSymmetric := fun u w ↦ by
    rw [hAW_in, real_inner_comm, hAW_in]; exact hsym u.val w.val
  let bW := hAW_sym.eigenvectorBasis hfin_W
  let lamW := hAW_sym.eigenvalues hfin_W
  let e₁ : TangentSpace I x := (bW 0 : TangentSpace I x)
  let e₂ : TangentSpace I x := (bW 1 : TangentSpace I x)
  have hve₁ : inner ℝ v e₁ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bW 0).property
  have hve₂ : inner ℝ v e₂ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bW 1).property
  have he₁e₂ : inner ℝ e₁ e₂ = 0 := bW.orthonormal.2 (by decide)
  have he₁_eig : (leviCivitaConnection I M).ricciTensor x e₁ e₁ = lamW 0 := by
    rw [← hAW_in (bW 0) (bW 0), hAW_sym.apply_eigenvectorBasis hfin_W 0, real_inner_smul_left,
      real_inner_self_eq_norm_sq, bW.orthonormal.1 0, one_pow, mul_one]; rfl
  have he₂_eig : (leviCivitaConnection I M).ricciTensor x e₂ e₂ = lamW 1 := by
    rw [← hAW_in (bW 1) (bW 1), hAW_sym.apply_eigenvectorBasis hfin_W 1, real_inner_smul_left,
      real_inner_self_eq_norm_sq, bW.orthonormal.1 1, one_pow, mul_one]; rfl
  have he₁₂_zero : (leviCivitaConnection I M).ricciTensor x e₁ e₂ = 0 := by
    rw [← hAW_in (bW 0) (bW 1), hAW_sym.apply_eigenvectorBasis hfin_W 0, real_inner_smul_left,
      bW.orthonormal.2 (by decide), mul_zero]
  let vec : Fin 3 → TangentSpace I x := ![v, e₁, e₂]
  have hvec_orth : Orthonormal ℝ vec := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
      simp [vec, hv_norm, show ‖e₁‖ = 1 from bW.orthonormal.1 0,
        show ‖e₂‖ = 1 from bW.orthonormal.1 1, hve₁, hve₂, he₁e₂,
        show inner ℝ e₁ v = 0 from (real_inner_comm v e₁).trans hve₁,
        show inner ℝ e₂ v = 0 from (real_inner_comm v e₂).trans hve₂,
        show inner ℝ e₂ e₁ = 0 from (real_inner_comm e₁ e₂).trans he₁e₂]
  let b3 : OrthonormalBasis (Fin 3) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk hvec_orth (hvec_orth.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_tangentSpace, hdim])).ge
  have hb3_0 : b3 0 = v := by simp [b3, vec, OrthonormalBasis.coe_mk]
  have hb3_1 : b3 1 = e₁ := by simp [b3, vec, OrthonormalBasis.coe_mk]
  have hb3_2 : b3 2 = e₂ := by simp [b3, vec, OrthonormalBasis.coe_mk]
  have hR_sum : (γ * R + c₀) + lamW 0 + lamW 1 = R := by
    have hsc := (leviCivitaConnection I M).scalarCurvature_eq_sum x b3
    rw [Fin.sum_univ_three, hb3_0, hb3_1, hb3_2, hRic_eig v, hv, mul_one, he₁_eig, he₂_eig] at hsc
    exact hsc.symm
  have hnorm_eq : bilinTensorNormSq I M (ricciTensorCLM I M x) =
      (γ * R + c₀) ^ 2 + lamW 0 ^ 2 + lamW 1 ^ 2 := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b3]
    simp only [Fin.sum_univ_three, hb3_0, hb3_1, hb3_2, ricciTensorCLM_apply]
    rw [hRic_eig v, hRic_eig e₁, hRic_eig e₂, hsym v e₁, hsym v e₂, hRic_eig e₁, hRic_eig e₂,
      hsym e₂ e₁, he₁_eig, he₂_eig, he₁₂_zero, real_inner_comm v e₁, real_inner_comm v e₂,
      hve₁, hve₂, hv]; ring
  have hsq_eq : ricciSqCLM_pm (I := I) x v v = (γ * R + c₀) ^ 2 := by
    rw [ricciSqCLM_pm_apply]; let b0 := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hterm (j : _) : (leviCivitaConnection I M).ricciTensor x v (b0 j) =
        (γ * R + c₀) * inner ℝ (b0 j) v := by rw [hsym, hRic_eig (b0 j)]
    change ∑ j, (leviCivitaConnection I M).ricciTensor x v (b0 j) *
      (leviCivitaConnection I M).ricciTensor x v (b0 j) = _
    simp_rw [hterm]
    rw [show ∑ j, (γ * R + c₀) * inner ℝ (b0 j) v * ((γ * R + c₀) * inner ℝ (b0 j) v) =
        (γ * R + c₀) ^ 2 * ∑ j, inner ℝ (b0 j) v ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      b0.sum_sq_inner_right v, hv_norm, one_pow, mul_one]
  have he₁_in : inner ℝ e₁ e₁ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖e₁‖ = 1 from bW.orthonormal.1 0, one_pow]
  have he₂_in : inner ℝ e₂ e₂ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖e₂‖ = 1 from bW.orthonormal.1 1, one_pow]
  have hl0_up : lamW 0 ≤ γ * R + c₀ := by have h := hRic_up e₁; rwa [he₁_eig, he₁_in, mul_one] at h
  have hl1_up : lamW 1 ≤ γ * R + c₀ := by have h := hRic_up e₂; rwa [he₂_eig, he₂_in, mul_one] at h
  rw [hsq_eq, hnorm_eq, hRic_eig v, hv, mul_one]
  linarith [upper_pinching_reaction_3d_pos_diag hγ hR_nn hc₀_pos hl0_up hl1_up
    (he₁_eig ▸ hRic_nn e₁) (he₂_eig ▸ hRic_nn e₂) hK hR_sum]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem continuousOn_bilin_add_smul_pm {s : Set ℝ} {f : ℝ × M → ℝ}
    (S₁ S₂ : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hS₁ : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (S₁ q.1 q.2)) (s ×ˢ Set.univ))
    (hS₂ : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (S₂ q.1 q.2)) (s ×ˢ Set.univ))
    (hf : ContinuousOn f (s ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (S₁ q.1 q.2 + f q • S₂ q.1 q.2)) (s ×ˢ Set.univ) := by
  rintro ⟨t₁, x₁⟩ hq₁
  let eB := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₁
  have hx₁ : x₁ ∈ eB.baseSet := mem_baseSet_trivializationAt _ _ x₁
  rw [continuousWithinAt_totalSpace]
  have h1 := ((continuousWithinAt_totalSpace (E →L[ℝ] E →L[ℝ] ℝ)
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (S₁ q.1 q.2))).mp (hS₁ (t₁, x₁) hq₁)).2
  have h2 := ((continuousWithinAt_totalSpace (E →L[ℝ] E →L[ℝ] ℝ)
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (S₂ q.1 q.2))).mp (hS₂ (t₁, x₁) hq₁)).2
  refine ⟨continuousWithinAt_snd,
    (h1.add ((hf (t₁, x₁) hq₁).smul h2)).congr_of_eventuallyEq ?_ ?_⟩
  · filter_upwards [nhdsWithin_le_nhds ((isOpen_univ.prod eB.open_baseSet).mem_nhds
      ⟨mem_univ t₁, hx₁⟩)] with q hq
    change (eB.linearEquivAt ℝ q.2 hq.2) (S₁ q.1 q.2 + f q • S₂ q.1 q.2) = _
    rw [map_add, map_smul]; rfl
  · change (eB.linearEquivAt ℝ x₁ hx₁) (S₁ t₁ x₁ + f (t₁, x₁) • S₂ t₁ x₁) = _
    rw [map_add, map_smul]; rfl

/-- **Three-dimensional upper Ricci pinching preservation from continuous initial data**:
on a compact boundaryless 3-manifold carrying a smooth Ricci flow on `Ioo a c` (`a ≤ b < c`) whose
metric, Ricci tensor, and scalar curvature extend continuously to `Icc a b ×ˢ univ`, if
`Ric(a) ≥ 0` and `Ric(a) ≤ γ R(a) g(a)` (`γ ≥ 1 / 3`), then `Ric(t) ≤ γ R(t) g(t)` holds for all
`t ∈ Icc a b`. -/
theorem ricciFlow_ricci_le_div_scalar_preserved_dim_three_of_continuousOn
    [I.Boundaryless] [CompactSpace M] (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c γ : ℝ} (hab : a ≤ b) (hbc : b < c) (hgU : IsSmoothRicciFlowOn g (Ioo a c))
    (hg_cont : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 ((g q.1).inner q.2)) (Icc a b ×ˢ Set.univ))
    (hRic_cont : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (metricRicciCLM (g q.1) q.2)) (Icc a b ×ˢ Set.univ))
    (hR_cont : ContinuousOn (fun q : ℝ × M ↦ metricScalarCurvature (g q.1) q.2)
      (Icc a b ×ˢ Set.univ))
    (hγ : 1 / 3 ≤ γ)
    (hRic0 : ∀ x (v : TangentSpace I x), 0 ≤ metricRicciCLM (g a) x v v)
    (hpinch0 : ∀ x (v : TangentSpace I x),
      metricRicciCLM (g a) x v v ≤ γ * metricScalarCurvature (g a) x * (g a).inner x v v) :
    ∀ t ∈ Icc a b, ∀ x (v : TangentSpace I x),
      metricRicciCLM (g t) x v v ≤ γ * metricScalarCurvature (g t) x * (g t).inner x v v := by
  have hRic_nn := ricciFlow_ricci_nonneg_preserved_dim_three_of_continuousOn hdim hab hbc hgU
    hg_cont hRic_cont hR_cont hRic0
  have hR_nn : ∀ t ∈ Icc a b, ∀ x : M, 0 ≤ metricScalarCurvature (g t) x := fun t ht x ↦ by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    rw [metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x,
      (leviCivitaConnection I M).scalarCurvature_eq_sum x (stdOrthonormalBasis ℝ _)]
    exact Finset.sum_nonneg fun i _ ↦ by
      simpa [metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl), ricciTensorCLM_apply] using
        hRic_nn t ht x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
  obtain ⟨R_max, hRmax_nn, hRmax⟩ : ∃ R_max : ℝ, 0 ≤ R_max ∧
      ∀ t ∈ Icc a b, ∀ x : M, metricScalarCurvature (g t) x ≤ R_max := by
    by_cases hM : Nonempty M
    · obtain ⟨x₀⟩ := hM
      obtain ⟨p_max, _, hp_max⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
        ⟨(a, x₀), ⟨⟨le_rfl, hab⟩, mem_univ x₀⟩⟩ hR_cont
      exact ⟨max (metricScalarCurvature (g p_max.1) p_max.2) 0, le_max_right _ _, fun t ht x ↦
        le_trans (hp_max (show (t, x) ∈ Icc a b ×ˢ Set.univ from ⟨ht, mem_univ x⟩))
          (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun _ _ x ↦ (hM ⟨x⟩).elim⟩
  let T : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun t x ↦ (γ * metricScalarCurvature (g t) x) • (g t).inner x - metricRicciCLM (g t) x
  let g_t : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun t x ↦ (-2 : ℝ) • metricRicciCLM (g t) x
  let T_t : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun t x ↦
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    bilinTensorLaplacian I M (T t) x -
      ((3 + 2 * γ) * (leviCivitaConnection I M).scalarCurvature x) • ricciTensorCLM I M x +
      (6 : ℝ) • ricciSqCLM_pm (I := I) x +
      (2 * (γ - 1) * bilinTensorNormSq I M (ricciTensorCLM I M x) +
        (leviCivitaConnection I M).scalarCurvature x ^ 2) • (g t).inner x
  have hT_cont : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (T q.1 q.2)) (Icc a b ×ˢ Set.univ) := by
    have h0_cont : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (0 : TangentSpace I q.2 →L[ℝ] TangentSpace I q.2 →L[ℝ] ℝ)) (Icc a b ×ˢ Set.univ) :=
      fun q _ ↦ ((contMDiff_zeroSection (IB := I) (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        (n := ∞) q.2).continuousAt.comp continuousAt_snd).continuousWithinAt
    have hneg_ric := continuousOn_bilin_add_smul_pm (fun _ _ ↦ 0) (fun t ↦ metricRicciCLM (g t))
      h0_cont hRic_cont (continuousOn_const (c := (-1 : ℝ)))
    refine (continuousOn_bilin_add_smul_pm (fun t x ↦ 0 + (-1 : ℝ) • metricRicciCLM (g t) x)
      (fun t ↦ (g t).inner) hneg_ric hg_cont ((continuousOn_const (c := γ)).mul hR_cont)).congr
      fun q _ ↦ ?_
    simp only [T, TotalSpace.mk']; congr 1; ext v w; simp [sub_eq_add_neg]; ring
  have hg_time : ∀ t ∈ Ioc a b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun τ ↦ (g τ).inner x v w) (g_t t x v w) (Icc a b) t := fun t ht x v w ↦ by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    have hd := hgU.hasDerivAt_inner ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩ (fun _ _ _ ↦ rfl) x v w
    rw [show -2 * (leviCivitaConnection I M).ricciTensor x v w = g_t t x v w by
      simp [g_t, metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl), ricciTensorCLM_apply]]
      at hd
    exact hd.hasDerivWithinAt
  have hT_space_lap (t : ℝ) :
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      CMDiff ∞ (bilinTensorSection I M (T t)) ∧
        ∀ x (v w : TangentSpace I x),
          bilinTensorLaplacian I M (T t) x v w =
            γ * laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x * inner ℝ v w -
              bilinTensorLaplacian I M (ricciTensorCLM I M) x v w := by
    dsimp only
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let gsec : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := fun _ ↦ innerSL ℝ
    let fR : M → ℝ := fun y ↦ γ * (leviCivitaConnection I M).scalarCurvature y
    have hfR : ContMDiff I 𝓘(ℝ) ∞ fR :=
      (contMDiff_const (c := γ)).mul (leviCivitaConnection I M).contMDiff_scalarCurvature
    have hTeq : T t = (fun y ↦ fR y • gsec y) - ricciTensorCLM I M := by
      funext y; ext u₁ u₂
      simp only [T, fR, gsec, Pi.sub_apply, sub_apply, smul_apply, smul_eq_mul,
        metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl),
        metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl)]; rfl
    have hsm : CMDiff ∞ (bilinTensorSection I M (fun y ↦ fR y • gsec y)) :=
      hfR.smul_section (contMDiff_innerSL (I := I) (M := M))
    refine ⟨?_, fun x v w ↦ ?_⟩
    · rw [show T t = (fun y ↦ fR y • gsec y) + (-1 : ℝ) • ricciTensorCLM I M by
        rw [hTeq]; funext y; ext u₁ u₂; simp [sub_eq_add_neg]]
      exact hsm.add_section
        ((contMDiff_const (c := (-1 : ℝ))).smul_section (contMDiff_ricciTensorCLM I M))
    · rw [hTeq, bilinTensorLaplacian_sub hsm (contMDiff_ricciTensorCLM I M),
        bilinTensorLaplacian_smul_innerSL hfR,
        show fR = γ • (leviCivitaConnection I M).scalarCurvature from rfl,
        laplaceBeltrami_smul I γ
          (((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp))]
  have hT_time : ∀ t ∈ Ioc a b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun τ ↦ T τ x v w) (T_t t x v w) (Icc a b) t := fun t ht x v w ↦ by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    have htU : t ∈ Ioo a c := ⟨ht.1, lt_of_le_of_lt ht.2 hbc⟩
    let b0 := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hdRic := (hgU.hasDerivAt_ricciTensor_dim_three isOpen_Ioo htU (fun _ _ _ ↦ rfl)
      hdim x b0 v w).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
      metricRicciCLM_eq_toNondegenerateMetric (g τ) x v w)
    have hdR := hgU.hasDerivAt_scalarCurvature isOpen_Ioo htU (fun _ _ _ ↦ rfl) x
    have hdg := hgU.hasDerivAt_inner htU (fun _ _ _ ↦ rfl) x v w
    refine ((((hdR.const_mul γ).mul hdg).sub hdRic).congr_deriv ?_).hasDerivWithinAt
    have hRt := metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x
    have hT_eval : T_t t x v w = bilinTensorLaplacian I M (T t) x v w -
        (3 + 2 * γ) * (leviCivitaConnection I M).scalarCurvature x *
          (leviCivitaConnection I M).ricciTensor x v w +
        6 * ricciSqCLM_pm (I := I) x v w +
        (2 * (γ - 1) * bilinTensorNormSq I M (ricciTensorCLM I M x) +
          (leviCivitaConnection I M).scalarCurvature x ^ 2) * inner ℝ v w := by
      dsimp only [T_t]
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ricciTensorCLM_apply]; rfl
    rw [hT_eval, show (g t).inner x v w = inner ℝ v w from rfl, hRt, (hT_space_lap t).2 x v w]
    simp only [ricciSqCLM_pm_apply]; ring
  let K : ℝ := (12 * γ ^ 2 + 12 * γ + 9) * R_max + 10
  have hres := tensor_nonneg_of_perturbation_ineq (by omega) hab hg_cont hg_time hT_cont
    (fun t _ x v w ↦ by
      simp only [T, sub_apply, smul_apply, smul_eq_mul, metricRicciCLM_symm, (g t).symm])
    (fun t _ ↦ (hT_space_lap t).1) hT_time
    (fun x v ↦ by simp only [T, sub_apply, smul_apply, smul_eq_mul]; linarith [hpinch0 x v])
    ⟨K, Real.exp (-(K * (b - a))), Real.exp_pos _, fun δ hδ t ht x v hv hnn hzero ↦ ?_⟩
  · intro t ht x v
    have h := hres t ht x v; simp only [T, sub_apply, smul_apply, smul_eq_mul] at h; linarith
  · let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let c₀ : ℝ := δ * Real.exp (K * (t - a))
    have hc₀_pos : 0 < c₀ := mul_pos hδ.1 (Real.exp_pos _)
    have hRt := metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x
    have hR_nn_x : 0 ≤ (leviCivitaConnection I M).scalarCurvature x :=
      hRt ▸ hR_nn t ⟨ht.1.le, ht.2⟩ x
    have hK_ge :
        (12 * γ ^ 2 + 12 * γ + 9) * (leviCivitaConnection I M).scalarCurvature x + 10 ≤ K := by
      have hle := hRt ▸ hRmax t ⟨ht.1.le, ht.2⟩ x
      dsimp [K]; nlinarith
    let S : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := T t x + c₀ • (g t).inner x
    have hS_null : ∀ w, S w v = 0 :=
      symm_apply_eq_zero_of_nonneg_of_apply_self_eq_zero S
        (fun a₁ a₂ ↦ by
          simp only [S, T, add_apply, sub_apply, smul_apply, metricRicciCLM_symm, (g t).symm])
        (fun w ↦ by simpa only [S, c₀, K, add_apply, smul_apply, smul_eq_mul] using hnn x w)
        (by simpa only [S, c₀, K, add_apply, smul_apply, smul_eq_mul, hv, mul_one] using hzero)
    have hRic_eig (w : TangentSpace I x) :
        (leviCivitaConnection I M).ricciTensor x w v =
          (γ * (leviCivitaConnection I M).scalarCurvature x + c₀) * inner ℝ w v := by
      have h0 := hS_null w
      simp only [S, T, add_apply, sub_apply, smul_apply, smul_eq_mul,
        metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl), ricciTensorCLM_apply, hRt] at h0
      change γ * (leviCivitaConnection I M).scalarCurvature x * inner ℝ w v -
        (leviCivitaConnection I M).ricciTensor x w v + c₀ * inner ℝ w v = 0 at h0; linarith
    have hRic_up_x (w : TangentSpace I x) :
        (leviCivitaConnection I M).ricciTensor x w w ≤
          (γ * (leviCivitaConnection I M).scalarCurvature x + c₀) * inner ℝ w w := by
      have hw := hnn x w
      simp only [T, sub_apply, smul_apply, smul_eq_mul,
        metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl), ricciTensorCLM_apply, hRt] at hw
      change 0 ≤ γ * (leviCivitaConnection I M).scalarCurvature x * inner ℝ w w -
        (leviCivitaConnection I M).ricciTensor x w w + c₀ * inner ℝ w w at hw; linarith
    have hRic_nn_x (w : TangentSpace I x) : 0 ≤ (leviCivitaConnection I M).ricciTensor x w w := by
      simpa [metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl), ricciTensorCLM_apply] using
        hRic_nn t ⟨ht.1.le, ht.2⟩ x w
    have hpos := upper_pinching_perturbation_3d_at hdim hγ hc₀_pos hR_nn_x hRic_nn_x hRic_up_x
      hK_ge hv hRic_eig
    have hT_eval : T_t t x v v = bilinTensorLaplacian I M (T t) x v v -
        (3 + 2 * γ) * (leviCivitaConnection I M).scalarCurvature x *
          (leviCivitaConnection I M).ricciTensor x v v +
        6 * ricciSqCLM_pm (I := I) x v v +
        (2 * (γ - 1) * bilinTensorNormSq I M (ricciTensorCLM I M x) +
          (leviCivitaConnection I M).scalarCurvature x ^ 2) := by
      dsimp only [T_t]
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, ricciTensorCLM_apply, hv, mul_one]
    have hgt_eval : g_t t x v v = -2 * (leviCivitaConnection I M).ricciTensor x v v := by
      simp [g_t, metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl), ricciTensorCLM_apply]
    dsimp only; rw [hT_eval, hgt_eval, show δ * K * Real.exp (K * (t - a)) = K * c₀ by
      dsimp [c₀]; ring]
    change bilinTensorLaplacian I M (T t) x v v < _ + K * c₀ +
      c₀ * (-2 * (leviCivitaConnection I M).ricciTensor x v v)
    linarith

/-- **Three-dimensional upper Ricci pinching preservation on `Ico a c`**:
on a compact boundaryless 3-manifold carrying a smooth Ricci flow on `Ico a c` with `Ric(a) ≥ 0`,
if `Ric(a) ≤ γ R(a) g(a)` (`γ ≥ 1 / 3`), then `Ric(t) ≤ γ R(t) g(t)` holds for all `t ∈ Icc a b`
(`b < c`). -/
theorem ricciFlow_ricci_le_div_scalar_preserved_dim_three_on_Ico
    [I.Boundaryless] [CompactSpace M] (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a b c γ : ℝ} (hab : a ≤ b) (hbc : b < c) (hg : IsSmoothRicciFlowOn g (Ico a c))
    (hγ : 1 / 3 ≤ γ)
    (hRic0 : ∀ x (v : TangentSpace I x), 0 ≤ metricRicciCLM (g a) x v v)
    (hpinch0 : ∀ x (v : TangentSpace I x),
      metricRicciCLM (g a) x v v ≤ γ * metricScalarCurvature (g a) x * (g a).inner x v v) :
    ∀ t ∈ Icc a b, ∀ x (v : TangentSpace I x),
      metricRicciCLM (g t) x v v ≤ γ * metricScalarCurvature (g t) x * (g t).inner x v v :=
  have hac : a < c := lt_of_le_of_lt hab hbc
  ricciFlow_ricci_le_div_scalar_preserved_dim_three_of_continuousOn hdim hab hbc
    (hg.mono Ioo_subset_Ico_self)
    (hg.smooth.continuousOn.mono (prod_mono (Icc_subset_Ico_right hbc) Subset.rfl))
    ((continuousOn_metricRicciCLM_Ico hac hg.smooth).mono
      (prod_mono (Icc_subset_Ico_right hbc) Subset.rfl))
    ((continuousOn_metricScalarCurvature_Ico hac hg.smooth).mono
      (prod_mono (Icc_subset_Ico_right hbc) Subset.rfl)) hγ hRic0 hpinch0

end UpperPinching3D
end Manifold
