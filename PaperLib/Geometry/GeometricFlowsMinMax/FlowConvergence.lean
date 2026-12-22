/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.MetricLimit
public import PaperLib.Geometry.GeometricFlowsMinMax.HamiltonPinching
public import PaperLib.Geometry.GeometricFlowsMinMax.ShiEstimates
public import PaperLib.Geometry.GeometricFlowsMinMax.SphericalSpaceForm

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Smooth Convergence of 3D Positive-Ricci Flow to a Constant-Curvature Metric

This file completes the analytic convergence phase of Hamilton's 1982 Positive-Ricci 3-Manifold
Theorem (Hamilton 1982, *J. Differential Geom.* 17, §§14–17): given a smooth 3D Ricci flow
`g : ℝ → ContMDiffRiemannianMetric` on `[0, T_max)` (`T_max > 0`) on a compact connected
boundaryless 3-manifold `M` with strictly positive initial Ricci curvature and scalar curvature
blowup as `t → T_max⁻`, the Type-I rescaled flow

  `g̃(τ) := e^τ · g(T_max - e^{-τ})`   (`τ > -log T_max`)

satisfies `∂_τ g̃(τ) = g̃(τ) - 2 Ric_{g̃(τ)}` and converges smoothly in `C^∞` as `τ → ∞` to a
smooth Einstein metric `g_∞` with `Ric_{g_∞} = (1 / 2) g_∞`. By the 3D positive-Einstein
Killing–Hopf theorem (`exists_spherical_covering_of_einstein_pos_three`), `M` carries a smooth
metric of constant sectional curvature `1` and a smooth spherical space form covering `S³ → M`.
-/

open Bundle CovariantDerivative FiberBundle Filter Manifold Metric Module Set
open scoped ContDiff RealInnerProductSpace Topology

public noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Tensor Derivative Helpers for Traceless Ricci and `h = g - 2 Ric` -/

section TensorDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- On smooth `(0, 2)`-tensors, `covFormDeriv I M 1` agrees pointwise with `bilinTensorConn`. -/
theorem covFormDeriv_one_eq_bilinTensorConn
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {T : Π x : M, CovForm I M 1 x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 1)) ∞ (covFormSection I M 1 T))
    (x : M) (v u w : TangentSpace I x) :
    covFormDeriv I M 1 T x v u w = bilinTensorConn I M T x v u w := by
  obtain ⟨V₁, hV₁, hV₁x⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V₂, hV₂, hV₂x⟩ := exists_contMDiff_section_eq I E ∞ w
  have h1 := evalCov_covFormConnOfCov I M (leviCivitaConnection I M) 1
    ((hT x).mdifferentiableAt (by simp)) (W := ![V₁, V₂])
    (fun k ↦ by fin_cases k <;> [exact (hV₁ x).mdifferentiableAt (by simp);
      exact (hV₂ x).mdifferentiableAt (by simp)]) v
  have h2 := bilinTensorConn_apply I M ((hT x).mdifferentiableAt (by simp))
    ((hV₁ x).mdifferentiableAt (by simp)) ((hV₂ x).mdifferentiableAt (by simp)) v
  rw [Fin.sum_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [hV₁x, hV₂x] at h2
  have harg1 : (fun k : Fin 2 ↦ ![V₁, V₂] k x) = ![u, w] := by
    ext k; fin_cases k <;> simp [hV₁x, hV₂x]
  have harg2 : (fun y : M ↦ evalCov I M 1 (T y) (fun k : Fin 2 ↦ ![V₁, V₂] k y)) =
      fun y ↦ T y (V₁ y) (V₂ y) := funext fun y ↦ by rw [evalCov_succ, evalCov_zero]; rfl
  have hu0 : evalCov I M 1 (T x)
      (Function.update ![u, w] 0 (leviCivitaConnection I M V₁ x v)) =
      T x (leviCivitaConnection I M V₁ x v) w := by
    rw [evalCov_succ, evalCov_zero]; simp [Fin.tail]
  have hu1 : evalCov I M 1 (T x)
      (Function.update ![u, w] 1 (leviCivitaConnection I M V₂ x v)) =
      T x u (leviCivitaConnection I M V₂ x v) := by
    rw [evalCov_succ, evalCov_zero]; simp [Fin.tail]
  rw [harg1, harg2, hu0, hu1] at h1
  have hlhs : covFormDeriv I M 1 T x v u w =
      evalCov I M 1 (covFormConn I M 1 T x v) ![u, w] := by
    rw [evalCov_succ, evalCov_zero, covFormDeriv_apply]; rfl
  rw [hlhs, covFormConn_def, h1, h2]; ring

/-- In an installed `RiemannianBundle`, `covFormDeriv I M 1` of the metric tensor `innerSL`
vanishes identically. -/
theorem covFormDeriv_innerSL_eq_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (x : M) :
    covFormDeriv I M 1 (fun y : M ↦ (innerSL ℝ :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x = 0 := by
  refine covForm_ext I M 2 fun w ↦ ?_
  have hz : evalCov I M 2 (0 : CovForm I M 2 x) w = 0 := by
    rw [evalCov_succ, evalCov_succ, evalCov_zero]; simp
  rw [hz, evalCov_succ, evalCov_succ, evalCov_zero]
  change covFormDeriv I M 1 (fun y : M ↦ (innerSL ℝ :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x (w 0) (w 1) (w 2) = 0
  rw [covFormDeriv_one_eq_bilinTensorConn contMDiff_innerSL, bilinTensorConn_innerSL]

/-- For every smooth metric `g`, `metricIteratedCovDeriv g 1 (m + 1) (g - 2 Ric_g)` equals
`(-2) • metricIteratedRicci g (m + 1)` for all `m : ℕ` (since `∇ g = 0`). -/
theorem metricIteratedCovDeriv_sub_two_ricci_eq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (m : ℕ) (x : M) :
    let h : Π y : M, CovForm I M 1 y := fun y ↦ g.inner y - (2 : ℝ) • metricRicciCLM g y
    metricIteratedCovDeriv g 1 (m + 1) h x =
      (-2 : ℝ) • metricIteratedRicci g (m + 1) x := by
  intro h
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hh_eq : h = fun y ↦ (innerSL ℝ : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) +
      (-2 : ℝ) • ricciTensorCLM I M y := by
    funext y; ext u v
    simp only [h, sub_apply, smul_apply, smul_eq_mul, add_apply,
      metricRicciCLM_eq_ricciTensorCLM g (fun _ _ _ ↦ rfl) y]
    change g.inner y u v - 2 * _ = inner ℝ u v + (-2) * _
    have hg_eq : g.inner y u v = inner ℝ u v := rfl
    linarith
  have h1 : ∀ y : M, metricIteratedCovDeriv g 1 1 h y = (-2 : ℝ) • metricIteratedRicci g 1 y := by
    intro y
    rw [metricIteratedCovDeriv_succ, metricIteratedCovDeriv_zero]
    have hh_sm : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 1)) ∞ (covFormSection I M 1 h) := by
      rw [hh_eq]
      exact contMDiff_covForm_add I M 1 contMDiff_innerSL
        (contMDiff_covForm_const_smul I M 1 (-2) (contMDiff_ricciTensorCLM I M))
    rw [metricCovFormDeriv_eq_covFormDeriv g (fun _ _ _ ↦ rfl) 1 hh_sm y, hh_eq,
      covFormDeriv_add I M 1 contMDiff_innerSL
        (contMDiff_covForm_const_smul I M 1 (-2) (contMDiff_ricciTensorCLM I M)) y,
      covFormDeriv_innerSL_eq_zero y, zero_add,
      covFormDeriv_const_smul I M 1 (-2) (contMDiff_ricciTensorCLM I M) y,
      metricIteratedRicci_eq_iteratedRicci g (fun _ _ _ ↦ rfl) 1 y,
      iteratedRicci_succ, iteratedRicci_zero]
  induction m generalizing x with
  | zero => exact h1 x
  | succ m ih =>
      rw [metricIteratedCovDeriv_succ]
      have hprev : metricIteratedCovDeriv g 1 (m + 1) h =
          fun y ↦ (-2 : ℝ) • metricIteratedRicci g (m + 1) y := funext ih
      have hsm_prev : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E (1 + (m + 1)))) ∞
          (covFormSection I M (1 + (m + 1)) (metricIteratedCovDeriv g 1 (m + 1) h)) := by
        rw [hprev]
        exact contMDiff_covForm_const_smul I M (1 + (m + 1)) (-2)
          (contMDiff_metricIteratedRicci g (m + 1))
      rw [metricCovFormDeriv_eq_covFormDeriv g (fun _ _ _ ↦ rfl) (1 + (m + 1)) hsm_prev x, hprev,
        covFormDeriv_const_smul I M (1 + (m + 1)) (-2)
          (contMDiff_metricIteratedRicci g (m + 1)) x,
        metricIteratedRicci_succ,
        metricCovFormDeriv_eq_covFormDeriv g (fun _ _ _ ↦ rfl) (1 + (m + 1))
          (contMDiff_metricIteratedRicci g (m + 1)) x]

/-- `covFormNormSq` of `∇(tracelessRicciCLM)` equals the sum of squared norms of
`bilinTensorConn tracelessRicciCLM x (b k)` over any orthonormal basis `b`. -/
theorem covFormNormSq_covFormDeriv_tracelessRicci_eq_sum
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    covFormNormSq I M 2 (covFormDeriv I M 1 (tracelessRicciCLM I M) x) =
      ∑ k : ι, bilinTensorNormSq I M (bilinTensorConn I M (tracelessRicciCLM I M) x (b k)) := by
  rw [covFormNormSq_def, covFormInner_succ_eq_sum I M 1 b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [covFormInner_one_eq_bilinTensorInner, ← bilinTensorNormSq_def]
  have heq : covFormDeriv I M 1 (tracelessRicciCLM I M) x (b k) =
      bilinTensorConn I M (tracelessRicciCLM I M) x (b k) := by
    ext u w
    exact covFormDeriv_one_eq_bilinTensorConn contMDiff_tracelessRicciCLM x (b k) u w
  rw [heq]

/-- Pointwise bound `|∇² Ric°|² ≤ 4 |∇² Ric|²` in dimension 3, proved purely via the
`CovFormAlgebra` trace and metric-product commutation laws. -/
theorem covFormNormSq_second_deriv_tracelessRicci_le
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : finrank ℝ E = 3) (x : M) :
    covFormNormSq I M 3
      (covFormDeriv I M 2 (covFormDeriv I M 1 (tracelessRicciCLM I M)) x) ≤
      4 * covFormNormSq I M 3 (iteratedRicci I M 2 x) := by
  let σ₁ : Equiv.Perm (Fin 3) :=
    Equiv.mk ![2, 0, 1] ![1, 2, 0]
      (fun i ↦ by fin_cases i <;> rfl) (fun i ↦ by fin_cases i <;> rfl)
  let dR_cov (y : M) : CovForm I M 0 y :=
    traceCov I M 0 (permCov I M 2 σ₁ (iteratedRicci I M 1 y))
  have hdR_eq (y : M) (u : TangentSpace I y) :
      dR_cov y u = mvfderiv I (leviCivitaConnection I M).scalarCurvature y u := by
    let b := stdOrthonormalBasis ℝ (TangentSpace I y)
    have h1 : dR_cov y u = evalCov I M 0 (dR_cov y) (fun _ ↦ u) :=
      (evalCov_zero I M (dR_cov y) (fun _ ↦ u)).symm
    rw [h1]
    dsimp only [dR_cov]
    rw [evalCov_traceCov I M 0 b]
    have hterm (i : Fin (finrank ℝ (TangentSpace I y))) :
        evalCov I M 0 (permCov I M 2 σ₁ (iteratedRicci I M 1 y) (b i) (b i)) (fun _ ↦ u) =
        (leviCivitaConnection I M).derivRicciTensor y (b i) (b i) u := by
      have ha : evalCov I M 0 (permCov I M 2 σ₁ (iteratedRicci I M 1 y) (b i) (b i))
          (fun _ ↦ u) =
          evalCov I M 2 (permCov I M 2 σ₁ (iteratedRicci I M 1 y)) ![b i, b i, u] := by
        rw [evalCov_succ, evalCov_succ, evalCov_zero, evalCov_zero]; rfl
      rw [ha, evalCov_permCov]
      have harg : (![b i, b i, u] ∘ ⇑σ₁) = ![u, b i, b i] := by
        ext j; fin_cases j <;> rfl
      rw [harg, evalCov_succ, evalCov_succ, evalCov_zero, iteratedRicci_succ, iteratedRicci_zero]
      change covFormDeriv I M 1 (ricciTensorCLM I M) y u (b i) (b i) = _
      rw [covFormDeriv_one_eq_bilinTensorConn (contMDiff_ricciTensorCLM I M),
        bilinTensorConn_ricciTensorCLM_eq_derivRicciTensor]
    simp_rw [hterm]
    exact (isMetricCompatible_leviCivitaConnection I
      ).sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature y b u
  let M_term (y : M) : CovForm I M 2 y :=
    permCov I M 2 σ₁.symm (metricProdCov I M 0 (dR_cov y))
  have h1_eq : covFormDeriv I M 1 (tracelessRicciCLM I M) =
      fun y ↦ iteratedRicci I M 1 y + (-(1 / 3 : ℝ)) • M_term y := by
    funext y
    refine covForm_ext I M 2 fun w ↦ ?_
    rw [evalCov_add, evalCov_smul]
    have htr_lhs : evalCov I M 2 (covFormDeriv I M 1 (tracelessRicciCLM I M) y) w =
        bilinTensorConn I M (tracelessRicciCLM I M) y (w 0) (w 1) (w 2) := by
      rw [evalCov_succ, evalCov_succ, evalCov_zero]
      exact covFormDeriv_one_eq_bilinTensorConn contMDiff_tracelessRicciCLM y (w 0) (w 1) (w 2)
    have hric_rhs : evalCov I M 2 (iteratedRicci I M 1 y) w =
        bilinTensorConn I M (ricciTensorCLM I M) y (w 0) (w 1) (w 2) := by
      rw [iteratedRicci_succ, iteratedRicci_zero, evalCov_succ, evalCov_succ, evalCov_zero]
      exact covFormDeriv_one_eq_bilinTensorConn (contMDiff_ricciTensorCLM I M) y (w 0) (w 1) (w 2)
    have hM_rhs : evalCov I M 2 (M_term y) w =
        mvfderiv I (leviCivitaConnection I M).scalarCurvature y (w 0) * inner ℝ (w 1) (w 2) := by
      dsimp only [M_term]
      rw [evalCov_permCov, evalCov_metricProdCov, evalCov_zero]
      change inner ℝ (w (σ₁.symm 0)) (w (σ₁.symm 1)) * dR_cov y (w (σ₁.symm 2)) = _
      have h0 : σ₁.symm 0 = 1 := rfl
      have h1 : σ₁.symm 1 = 2 := rfl
      have h2 : σ₁.symm 2 = 0 := rfl
      rw [h0, h1, h2, hdR_eq y (w 0)]; ring
    rw [htr_lhs, hric_rhs, hM_rhs, bilinTensorConn_tracelessRicci]; ring
  have hric1_sm : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 2)) ∞
      (covFormSection I M 2 (iteratedRicci I M 1)) :=
    contMDiff_iteratedRicci I M 1
  have hdR_sm : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 0)) ∞
      (covFormSection I M 0 dR_cov) :=
    contMDiff_traceCov I M 0 (contMDiff_permCov I M 2 σ₁ hric1_sm)
  have hM_sm : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 2)) ∞
      (covFormSection I M 2 M_term) :=
    contMDiff_permCov I M 2 σ₁.symm (contMDiff_metricProdCov I M 0 hdR_sm)
  rw [h1_eq, covFormDeriv_add I M 2 hric1_sm (contMDiff_covForm_const_smul I M 2 _ hM_sm) x,
    covFormDeriv_const_smul I M 2 _ hM_sm x, ← iteratedRicci_succ I M 1]
  have hM_norm : covFormNormSq I M 3 (covFormDeriv I M 2 M_term x) ≤
      9 * covFormNormSq I M 3 (iteratedRicci I M 2 x) := by
    rw [covFormDeriv_permCov I M 2 σ₁.symm (contMDiff_metricProdCov I M 0 hdR_sm) x,
      covFormNormSq_permCov, covFormDeriv_metricProdCov I M 0 hdR_sm x,
      covFormNormSq_permCov, covFormNormSq_metricProdCov, hdim]
    rw [show dR_cov = fun y ↦ traceCov I M 0 (permCov I M 2 σ₁ (iteratedRicci I M 1 y)) from rfl,
      covFormDeriv_traceCov I M 0 (contMDiff_permCov I M 2 σ₁ hric1_sm) x,
      covFormDeriv_permCov I M 2 σ₁ hric1_sm x]
    have htr := covFormNormSq_traceCov_le I M 1
      (permCov I M 3 (cycleThreePerm 0)
        (permCov I M (2 + 1) (liftPermZero σ₁) (covFormDeriv I M 2 (iteratedRicci I M 1) x)))
    rw [hdim, covFormNormSq_permCov, covFormNormSq_permCov] at htr
    rw [← iteratedRicci_succ I M 1] at htr ⊢
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at htr
    change (3 : ℝ) * covFormNormSq I M 1 (traceCov I M 1 (permCov I M 3 (cycleThreePerm 0)
        (permCov I M (2 + 1) (liftPermZero σ₁) (iteratedRicci I M 2 x)))) ≤
      9 * covFormNormSq I M 3 (iteratedRicci I M 2 x)
    linarith
  have htri := covFormNorm_add_le I M 3 (iteratedRicci I M 2 x)
    ((-(1 / 3 : ℝ)) • covFormDeriv I M 2 M_term x)
  rw [covFormNorm_smul] at htri
  have hnorm_B : covFormNorm I M 3 (covFormDeriv I M 2 M_term x) ≤
      3 * covFormNorm I M 3 (iteratedRicci I M 2 x) := by
    have hsq := Real.sqrt_le_sqrt hM_norm
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.sqrt_mul (by norm_num), h9] at hsq
    simpa only [covFormNorm_def] using hsq
  have hle_norm : covFormNorm I M 3
      (iteratedRicci I M 2 x + (-(1 / 3 : ℝ)) • covFormDeriv I M 2 M_term x) ≤
      2 * covFormNorm I M 3 (iteratedRicci I M 2 x) := by
    have habs : |-(1 / 3 : ℝ)| = 1 / 3 := by norm_num
    rw [habs] at htri
    linarith
  have hsq_le := pow_le_pow_left₀ (covFormNorm_nonneg I M 3 _) hle_norm 2
  rw [mul_pow, covFormNorm_sq, covFormNorm_sq] at hsq_le
  linarith

end TensorDerivatives

/-! ### 2. Sharp Type-I Scalar Curvature Bounds and Uniform Shi Bounds -/

section TypeIScalarBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless]

/-- **Sharp upper bound on minimum scalar curvature before blowup**:
if `g` is a smooth 3D Ricci flow on `[0, T_max)` with `R(t, x) ≤ C₂ / (T_max - t)`, then at every
`t₀ ∈ (0, T_max)` there exists `x_min : M` with `(T_max - t₀) * R(t₀, x_min) ≤ 3 / 2`. -/
theorem exists_scalarCurvature_le_three_halves [Nonempty M]
    (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T_max C₂ : ℝ} (hT : 0 < T_max) (hC₂ : 0 < C₂)
    (hg : IsSmoothRicciFlowOn g (Ico 0 T_max))
    (hupper : ∀ t ∈ Ico 0 T_max, ∀ x : M, metricScalarCurvature (g t) x ≤ C₂ / (T_max - t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T_max) :
    ∃ x_min : M, (T_max - t₀) * metricScalarCurvature (g t₀) x_min ≤ 3 / 2 := by
  by_contra hall
  push Not at hall
  have hR_cont : Continuous (fun x : M ↦ metricScalarCurvature (g t₀) x) :=
    (continuousOn_metricScalarCurvature_Ico hT hg.smooth).comp_continuous
      (continuous_const.prodMk continuous_id) fun x ↦ ⟨⟨ht₀.1.le, ht₀.2⟩, mem_univ x⟩
  obtain ⟨x0⟩ := ‹Nonempty M›
  obtain ⟨xm, _, hxm⟩ := isCompact_univ.exists_isMinOn ⟨x0, mem_univ x0⟩ hR_cont.continuousOn
  let c : ℝ := metricScalarCurvature (g t₀) xm
  have hdt0 : 0 < T_max - t₀ := sub_pos.mpr ht₀.2
  have hc_gt : 3 / (2 * (T_max - t₀)) < c := by
    rw [div_lt_iff₀ (by positivity)]; linarith [hall xm]
  have hc_pos : 0 < c := lt_trans (by positivity) hc_gt
  have hstep_pos : 0 < 3 / (2 * c) := by positivity
  let t_star : ℝ := t₀ + 3 / (2 * c)
  have ht_star_lt : t_star < T_max := by
    have h1 : 3 / (2 * c) < T_max - t₀ := by
      rw [div_lt_iff₀ (by positivity)]; linarith [hall xm]
    dsimp only [t_star]; linarith
  let gap : ℝ := T_max - t_star
  have hgap_pos : 0 < gap := sub_pos.mpr ht_star_lt
  let θ : ℝ := min (1 / 2) (c * gap / (2 * C₂))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let b : ℝ := t_star - θ * (3 / (2 * c))
  have hb_gt : t₀ < b := by
    dsimp only [b, t_star]
    have : θ * (3 / (2 * c)) < 1 * (3 / (2 * c)) := mul_lt_mul_of_pos_right hθ_lt1 hstep_pos
    linarith
  have hb_lt : b < t_star := by dsimp only [b]; linarith [mul_pos hθ_pos hstep_pos]
  have hdenom_eq : 1 - (2 / (finrank ℝ E : ℝ)) * c * (b - t₀) = θ := by
    rw [hdim]; dsimp only [b, t_star]; field_simp [hc_pos.ne']; ring
  have hricc := (hg.mono Ioo_subset_Ico_self).scalarCurvature_ge_riccati isOpen_Ioo hb_gt.le
    (fun t ht ↦ ⟨lt_of_lt_of_le ht₀.1 ht.1, lt_of_le_of_lt ht.2 (lt_trans hb_lt ht_star_lt)⟩)
    (by omega) (by rw [hdenom_eq]; exact hθ_pos) (fun x ↦ hxm (mem_univ x))
    b (right_mem_Icc.mpr hb_gt.le) x0
  rw [hdenom_eq] at hricc
  have hup := hupper b ⟨le_trans ht₀.1.le hb_gt.le, lt_trans hb_lt ht_star_lt⟩ x0
  have hgb : gap < T_max - b := by dsimp only [gap]; linarith
  have hup2 : C₂ / (T_max - b) < C₂ / gap := div_lt_div_of_pos_left hC₂ hgap_pos hgb
  have hlow2 : 2 * (C₂ / gap) ≤ c / θ := by
    rw [← mul_div_assoc, div_le_div_iff₀ hgap_pos hθ_pos]
    have := (le_div_iff₀ (by positivity)).mp (min_le_right (1 / 2) (c * gap / (2 * C₂)))
    linarith
  have hcontra : 2 * (C₂ / gap) < C₂ / gap :=
    lt_of_le_of_lt (le_trans hlow2 (le_trans hricc hup)) hup2
  linarith [div_pos hC₂ hgap_pos]

/-- **Sharp lower bound on maximum scalar curvature before blowup**:
given `C₁ / (T_max - t) ≤ R(t, x)` and `|Ric|² - R² / 3 ≤ C₃ R^{2 - δ}` (`δ > 0`) on `[0, T_max)`,
at every `t₀ ∈ (0, T_max)` there exists `x_max : M` with
`(T_max - t₀) * R(t₀, x_max) ≥ 3 / 2 - K (T_max - t₀)^δ`. -/
theorem exists_scalarCurvature_ge_three_halves_sub [Nonempty M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T_max C₁ C₃ δ : ℝ} (hT : 0 < T_max) (hC₁ : 0 < C₁) (hC₃ : 0 < C₃) (hδ : 0 < δ)
    (hg : IsSmoothRicciFlowOn g (Ico 0 T_max))
    (hlower : ∀ t ∈ Ico 0 T_max, ∀ x : M, C₁ / (T_max - t) ≤ metricScalarCurvature (g t) x)
    (hpinch : ∀ t ∈ Ico 0 T_max, ∀ x : M,
      metricRicciNormSq (g t) x - metricScalarCurvature (g t) x ^ 2 / 3 ≤
        C₃ * (metricScalarCurvature (g t) x) ^ (2 - δ)) :
    let K_err : ℝ := 9 * C₃ * C₁ ^ (-δ) / (2 * (1 + δ))
    ∀ t₀ ∈ Ioo 0 T_max, ∃ x_max : M,
      3 / 2 - K_err * (T_max - t₀) ^ δ ≤ (T_max - t₀) * metricScalarCurvature (g t₀) x_max := by
  intro K_err t₀ ht₀
  let K₀ : ℝ := 2 * C₃ * C₁ ^ (-δ)
  have hK₀_pos : 0 < K₀ := mul_pos (mul_pos two_pos hC₃) (Real.rpow_pos_of_pos hC₁ (-δ))
  have hR_cont : Continuous (fun x : M ↦ metricScalarCurvature (g t₀) x) :=
    (continuousOn_metricScalarCurvature_Ico hT hg.smooth).comp_continuous
      (continuous_const.prodMk continuous_id) fun x ↦ ⟨⟨ht₀.1.le, ht₀.2⟩, mem_univ x⟩
  obtain ⟨x0⟩ := ‹Nonempty M›
  obtain ⟨xM, _, hxM⟩ := isCompact_univ.exists_isMaxOn ⟨x0, mem_univ x0⟩ hR_cont.continuousOn
  let R_M : ℝ := metricScalarCurvature (g t₀) xM
  have hdt0 : 0 < T_max - t₀ := sub_pos.mpr ht₀.2
  have hRM_pos : 0 < R_M := lt_of_lt_of_le (div_pos hC₁ hdt0) (hlower t₀ ⟨ht₀.1.le, ht₀.2⟩ xM)
  have hinv_le : R_M⁻¹ ≤ (2 / 3 : ℝ) * (T_max - t₀) +
      (K₀ / (1 + δ)) * (T_max - t₀) ^ (1 + δ) := by
    by_contra hgt
    push Not at hgt
    let ε₀ : ℝ := R_M⁻¹ - ((2 / 3 : ℝ) * (T_max - t₀) +
      (K₀ / (1 + δ)) * (T_max - t₀) ^ (1 + δ))
    have hε₀_pos : 0 < ε₀ := sub_pos.mpr hgt
    let ψ (t : ℝ) : ℝ := R_M⁻¹ - (2 / 3 : ℝ) * (t - t₀) -
      (K₀ / (1 + δ)) * ((T_max - t₀) ^ (1 + δ) - (T_max - t) ^ (1 + δ))
    have hψ_ge (t : ℝ) (ht : t ∈ Ico t₀ T_max) : ε₀ ≤ ψ t := by
      have hdt : 0 < T_max - t := sub_pos.mpr ht.2
      have hpow_pos : 0 < (T_max - t) ^ (1 + δ) := Real.rpow_pos_of_pos hdt (1 + δ)
      have h1 : (K₀ / (1 + δ)) * (T_max - t) ^ (1 + δ) ≥ 0 := by positivity
      have h2 : (2 / 3 : ℝ) * (T_max - t) ≥ 0 := by positivity
      dsimp only [ψ, ε₀]; linarith
    have hψ_pos (t : ℝ) (ht : t ∈ Ico t₀ T_max) : 0 < ψ t := lt_of_lt_of_le hε₀_pos (hψ_ge t ht)
    have hψ_t₀ : ψ t₀ = R_M⁻¹ := by simp [ψ]
    let φ (t : ℝ) : ℝ := (ψ t)⁻¹
    let a_coef (t : ℝ) : ℝ := 2 / 3 + K₀ * (T_max - t) ^ δ
    let F_ode (t r : ℝ) : ℝ := a_coef t * r ^ 2
    have hle_inv_eps (b : ℝ) (hb : b ∈ Ico t₀ T_max) :
        metricScalarCurvature (g b) x0 ≤ ε₀⁻¹ := by
      have hsub : Icc t₀ b ⊆ Ioo 0 T_max :=
        fun t ht ↦ ⟨lt_of_lt_of_le ht₀.1 ht.1, lt_of_le_of_lt ht.2 hb.2⟩
      have hψ_deriv (t : ℝ) (ht : t ∈ Icc t₀ b) : HasDerivAt ψ (-a_coef t) t := by
        have hdt : 0 < T_max - t := sub_pos.mpr (lt_of_le_of_lt ht.2 hb.2)
        have hd_sub : HasDerivAt (fun s : ℝ ↦ T_max - s) (-1) t :=
          ((hasDerivAt_const t T_max).sub (hasDerivAt_id t)).congr_deriv (by ring)
        have hd_rpow : HasDerivAt (fun s : ℝ ↦ (T_max - s) ^ (1 + δ))
            ((1 + δ) * (T_max - t) ^ ((1 + δ) - 1) * (-1)) t :=
          (Real.hasDerivAt_rpow_const (Or.inl hdt.ne')).comp t hd_sub
        have hd_lin : HasDerivAt (fun s : ℝ ↦ R_M⁻¹ - (2 / 3 : ℝ) * (s - t₀))
            (-(2 / 3 : ℝ)) t :=
          ((hasDerivAt_const t R_M⁻¹).sub
            (((hasDerivAt_id t).sub (hasDerivAt_const t t₀)).const_mul (2 / 3 : ℝ))).congr_deriv
            (by ring)
        have hd_all := hd_lin.sub
          (((hasDerivAt_const t ((T_max - t₀) ^ (1 + δ))).sub hd_rpow).const_mul (K₀ / (1 + δ)))
        refine hd_all.congr_deriv ?_
        have h1δ : 1 + δ ≠ 0 := by linarith
        have hexp : (1 + δ) - 1 = δ := by ring
        rw [hexp]; dsimp only [a_coef]; field_simp [h1δ]; ring
      have hφ_deriv (t : ℝ) (ht : t ∈ Icc t₀ b) : HasDerivAt φ (a_coef t * (φ t) ^ 2) t := by
        have hne : ψ t ≠ 0 := (hψ_pos t ⟨ht.1, lt_of_le_of_lt ht.2 hb.2⟩).ne'
        refine ((hψ_deriv t ht).inv hne).congr_deriv ?_
        dsimp only [φ]; field_simp [hne]
      have hφ_cont : ContinuousOn φ (Icc t₀ b) :=
        fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
      have hR_cont_ab : ContinuousOn (fun p : ℝ × M ↦ metricScalarCurvature (g p.1) p.2)
          (Icc t₀ b ×ˢ Set.univ) :=
        (continuousOn_metricScalarCurvature_Ico hT hg.smooth).mono
          (prod_mono (fun t ht ↦ ⟨le_trans ht₀.1.le ht.1, lt_of_le_of_lt ht.2 hb.2⟩) subset_rfl)
      have hbound := parabolic_upper_bound_of_le_laplaceBeltrami (g := g) hb.1
        (u := fun t y ↦ metricScalarCurvature (g t) y)
        (u_t := fun t y ↦
          let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
          laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature y +
            2 * bilinTensorNormSq I M (ricciTensorCLM I M y))
        (X := fun _ _ ↦ 0) (φ := φ) (φ' := fun t ↦ a_coef t * (φ t) ^ 2) (F := F_ode)
        hR_cont_ab
        (fun t _ ↦ by
          let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
          have hfun : (fun y ↦ metricScalarCurvature (g t) y) =
              (leviCivitaConnection I M).scalarCurvature :=
            funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y
          rw [hfun]
          exact ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp))
        (fun t ht y ↦ by
          let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
          exact ((hg.mono Ioo_subset_Ico_self).hasDerivAt_scalarCurvature isOpen_Ioo
            (hsub ⟨ht.1.le, ht.2⟩) (fun _ _ _ ↦ rfl) y).hasDerivWithinAt)
        hφ_cont (fun t ht ↦ (hφ_deriv t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
        (fun y ↦ by
          have : φ t₀ = R_M := by dsimp only [φ]; rw [hψ_t₀, inv_inv]
          rw [this]; exact hxM (mem_univ y))
        (fun _ _ ↦ le_rfl)
        (fun t ht y ↦ by
          dsimp only [F_ode]
          let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
          have hfun : (fun z ↦ metricScalarCurvature (g t) z) =
              (leviCivitaConnection I M).scalarCurvature :=
            funext fun z ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) z
          rw [hfun, inner_zero_left, add_zero]
          have ht_ico : t ∈ Ico 0 T_max := ⟨le_trans ht₀.1.le ht.1.le, lt_of_le_of_lt ht.2 hb.2⟩
          have hR_pos : 0 < metricScalarCurvature (g t) y :=
            lt_of_lt_of_le (div_pos hC₁ (sub_pos.mpr ht_ico.2)) (hlower t ht_ico y)
          have hZ := hpinch t ht_ico y
          have hric_eq : bilinTensorNormSq I M (ricciTensorCLM I M y) =
              metricRicciNormSq (g t) y :=
            (metricRicciNormSq_eq_bilinTensorNormSq (g t) (fun _ _ _ ↦ rfl) y).symm
          have hrpow_split : (metricScalarCurvature (g t) y) ^ (2 - δ) =
              metricScalarCurvature (g t) y ^ 2 * (metricScalarCurvature (g t) y) ^ (-δ) := by
            rw [show (2 - δ : ℝ) = (2 : ℝ) + (-δ) by ring, Real.rpow_add hR_pos, Real.rpow_two]
          have hrpow_le : (metricScalarCurvature (g t) y) ^ (-δ) ≤
              C₁ ^ (-δ) * (T_max - t) ^ δ := by
            have h1 := Real.rpow_le_rpow_of_nonpos (div_pos hC₁ (sub_pos.mpr ht_ico.2))
              (hlower t ht_ico y) (neg_nonpos.mpr hδ.le)
            rw [Real.div_rpow hC₁.le (sub_pos.mpr ht_ico.2).le, div_eq_mul_inv,
              ← Real.rpow_neg (sub_pos.mpr ht_ico.2).le, neg_neg] at h1
            exact h1
          have h2Z : 2 * (metricRicciNormSq (g t) y - metricScalarCurvature (g t) y ^ 2 / 3) ≤
              K₀ * (T_max - t) ^ δ * metricScalarCurvature (g t) y ^ 2 := by
            calc 2 * (metricRicciNormSq (g t) y - metricScalarCurvature (g t) y ^ 2 / 3)
                ≤ 2 * (C₃ * (metricScalarCurvature (g t) y) ^ (2 - δ)) := by linarith
              _ = 2 * C₃ * (metricScalarCurvature (g t) y) ^ (-δ) *
                    metricScalarCurvature (g t) y ^ 2 := by rw [hrpow_split]; ring
              _ ≤ 2 * C₃ * (C₁ ^ (-δ) * (T_max - t) ^ δ) *
                    metricScalarCurvature (g t) y ^ 2 := by gcongr
              _ = K₀ * (T_max - t) ^ δ * metricScalarCurvature (g t) y ^ 2 := by
                  dsimp only [K₀]; ring
          rw [hric_eq]; dsimp only [a_coef]; linarith)
        (by
          obtain ⟨⟨t1, x1⟩, _, hmax_u⟩ :=
            ((isCompact_Icc.prod isCompact_univ).exists_isMaxOn
              ⟨(t₀, x0), ⟨left_mem_Icc.mpr hb.1, mem_univ x0⟩⟩ hR_cont_ab)
          let M_u : ℝ := max (metricScalarCurvature (g t1) x1) 0
          let A_max : ℝ := 2 / 3 + K₀ * (T_max - t₀) ^ δ
          refine ⟨A_max * (M_u + ε₀⁻¹), fun t ht y hlt ↦ ?_⟩
          have hu_le : metricScalarCurvature (g t) y ≤ M_u :=
            le_trans (hmax_u (a := (t, y)) ⟨⟨ht.1.le, ht.2⟩, mem_univ y⟩) (le_max_left _ _)
          have hφ_le : φ t ≤ ε₀⁻¹ := by
            dsimp only [φ]
            exact inv_anti₀ hε₀_pos (hψ_ge t ⟨ht.1.le, lt_of_le_of_lt ht.2 hb.2⟩)
          have ha_le : a_coef t ≤ A_max := by
            dsimp only [a_coef, A_max]
            have h1 : (T_max - t) ^ δ ≤ (T_max - t₀) ^ δ :=
              Real.rpow_le_rpow (sub_pos.mpr (lt_of_le_of_lt ht.2 hb.2)).le
                (by linarith [ht.1]) hδ.le
            linarith [mul_le_mul_of_nonneg_left h1 hK₀_pos.le]
          have ha_nn : 0 ≤ a_coef t := by
            have := Real.rpow_pos_of_pos (sub_pos.mpr (lt_of_le_of_lt ht.2 hb.2)) δ
            dsimp only [a_coef]; positivity
          have hdiff_pos : 0 < metricScalarCurvature (g t) y - φ t := sub_pos.mpr hlt
          have hsum_nn : 0 ≤ metricScalarCurvature (g t) y + φ t := by
            have hφ_pos : 0 < φ t := inv_pos.mpr (hψ_pos t ⟨ht.1.le, lt_of_le_of_lt ht.2 hb.2⟩)
            linarith
          dsimp only [F_ode]
          have hfac : a_coef t * metricScalarCurvature (g t) y ^ 2 - a_coef t * φ t ^ 2 =
              a_coef t * (metricScalarCurvature (g t) y + φ t) *
                (metricScalarCurvature (g t) y - φ t) := by ring
          rw [hfac]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul ha_le (by linarith) hsum_nn (by positivity)) hdiff_pos.le)
      exact le_trans (hbound b (right_mem_Icc.mpr hb.1) x0)
        (inv_anti₀ hε₀_pos (hψ_ge b hb))
    let η : ℝ := min (T_max - t₀) (C₁ * ε₀ / 2)
    have hη_pos : 0 < η := lt_min hdt0 (by positivity)
    let b : ℝ := T_max - η
    have hb_mem : b ∈ Ico t₀ T_max :=
      ⟨by dsimp only [b]; linarith [min_le_left (T_max - t₀) (C₁ * ε₀ / 2)],
       by dsimp only [b]; linarith⟩
    have hlow := hlower b ⟨le_trans ht₀.1.le hb_mem.1, hb_mem.2⟩ x0
    have hup := hle_inv_eps b hb_mem
    have hTmb : T_max - b = η := by dsimp only [b]; ring
    rw [hTmb] at hlow
    have hbig : ε₀⁻¹ < C₁ / η := by
      rw [inv_eq_one_div, div_lt_div_iff₀ hε₀_pos hη_pos, one_mul]
      have : η ≤ C₁ * ε₀ / 2 := min_le_right _ _
      linarith [mul_pos hC₁ hε₀_pos]
    linarith
  refine ⟨xM, ?_⟩
  let u : ℝ := (3 * K₀ / (2 * (1 + δ))) * (T_max - t₀) ^ δ
  have hu_nn : 0 ≤ u := by
    have := Real.rpow_pos_of_pos hdt0 δ
    dsimp only [u]; positivity
  have h1 : R_M⁻¹ ≤ (2 / 3 : ℝ) * (T_max - t₀) * (1 + u) := by
    have hrp : (T_max - t₀) ^ (1 + δ) = (T_max - t₀) * (T_max - t₀) ^ δ := by
      rw [Real.rpow_add hdt0, Real.rpow_one]
    rw [hrp] at hinv_le
    have h1δ : 1 + δ ≠ 0 := by linarith
    have halg : (2 / 3 : ℝ) * (T_max - t₀) * (1 + u) =
        (2 / 3 : ℝ) * (T_max - t₀) + (K₀ / (1 + δ)) * ((T_max - t₀) * (T_max - t₀) ^ δ) := by
      dsimp only [u]; field_simp [h1δ]
    linarith
  have hmul := mul_le_mul_of_nonneg_left h1 hRM_pos.le
  rw [mul_inv_cancel₀ hRM_pos.ne'] at hmul
  have hdiv : (3 / 2 : ℝ) / (1 + u) ≤ (T_max - t₀) * R_M :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hlin : 3 / 2 - (3 / 2 : ℝ) * u ≤ (3 / 2 : ℝ) / (1 + u) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg u]
  have hKu : (3 / 2 : ℝ) * u = K_err * (T_max - t₀) ^ δ := by dsimp only [u, K_err, K₀]; ring
  linarith

/-- **Uniform Shi higher-derivative bounds for the Type-I rescaled flow**:
for `g̃(τ) = e^τ g(T_max - e^{-τ})`, every iterated covariant derivative of Ricci is uniformly
bounded on `[τ₀, ∞) × M`, where `τ₀ = -log (T_max / 2)`. -/
theorem hamilton_rescaled_shi_bounds
    (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T_max C₂ : ℝ} (hT : 0 < T_max) (hC₂ : 0 < C₂)
    (hg : IsSmoothRicciFlowOn g (Ico 0 T_max))
    (hRic_pos : ∀ t ∈ Ico 0 T_max, ∀ (x : M) (v : TangentSpace I x),
      0 ≤ metricRicciCLM (g t) x v v)
    (hupper : ∀ t ∈ Ico 0 T_max, ∀ x : M, metricScalarCurvature (g t) x ≤ C₂ / (T_max - t)) :
    let τ₀ : ℝ := -Real.log (T_max / 2)
    let g_tilde (τ : ℝ) : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
      metricRescaleConst (g (T_max - Real.exp (-τ))) (Real.exp_pos τ)
    ∀ m : ℕ, ∃ M_m > 0, ∀ τ ≥ τ₀, ∀ x : M,
      metricIteratedRicciNormSq (g_tilde τ) m x ≤ M_m := by
  intro τ₀ g_tilde m
  have hRic_le_Rsq (t : ℝ) (ht : t ∈ Ico 0 T_max) (x : M) :
      metricRicciNormSq (g t) x ≤ metricScalarCurvature (g t) x ^ 2 := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
    let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
      (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm.toLinearMap.comp
        (ricciTensorCLM I M x).toLinearMap
    have hA_inner (u w : TangentSpace I x) : inner ℝ (A u) w = ricciTensorCLM I M x u w := by
      simp [A]
    have hA_symm : A.IsSymmetric := fun u w ↦ by
      rw [hA_inner, real_inner_comm, hA_inner,
        ← metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl) x, metricRicciCLM_symm]
    have hfin3 : finrank ℝ (TangentSpace I x) = 3 := by rw [finrank_tangentSpace, hdim]
    let e := hA_symm.eigenvectorBasis hfin3
    let lam : Fin 3 → ℝ := hA_symm.eigenvalues hfin3
    have heig (i j : Fin 3) :
        ricciTensorCLM I M x (e i) (e j) = if i = j then lam i else 0 := by
      rw [← hA_inner, hA_symm.apply_eigenvectorBasis hfin3 i, real_inner_smul_left,
        orthonormal_iff_ite.mp e.orthonormal i j]
      change (lam i) * (if i = j then (1 : ℝ) else 0) = _
      split_ifs <;> ring
    have hlam_nn (i : Fin 3) : 0 ≤ lam i := by
      have h := hRic_pos t ht x (e i)
      rw [metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl) x, heig i i] at h
      simpa using h
    have hR : metricScalarCurvature (g t) x = lam 0 + lam 1 + lam 2 := by
      rw [metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) x,
        (leviCivitaConnection I M).scalarCurvature_eq_sum x e, Fin.sum_univ_three]
      have h0 : (leviCivitaConnection I M).ricciTensor x (e 0) (e 0) = lam 0 := by
        rw [← ricciTensorCLM_apply, heig 0 0]; simp
      have h1 : (leviCivitaConnection I M).ricciTensor x (e 1) (e 1) = lam 1 := by
        rw [← ricciTensorCLM_apply, heig 1 1]; simp
      have h2 : (leviCivitaConnection I M).ricciTensor x (e 2) (e 2) = lam 2 := by
        rw [← ricciTensorCLM_apply, heig 2 2]; simp
      rw [h0, h1, h2]
    have hN : metricRicciNormSq (g t) x = lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 := by
      rw [metricRicciNormSq_eq_bilinTensorNormSq (g t) (fun _ _ _ ↦ rfl) x,
        bilinTensorNormSq_def, bilinTensorInner_eq_sum I M e, Fin.sum_univ_three]
      simp [heig, sq]
    rw [hN, hR]
    nlinarith [hlam_nn 0, hlam_nn 1, hlam_nn 2]
  refine ⟨shiInteriorBound C₂ (1 / 2) m / (1 / 2 : ℝ) ^ m,
    div_pos (shiInteriorBound_pos C₂ (1 / 2) m) (by positivity), fun τ hτ x ↦ ?_⟩
  let c : ℝ := Real.exp τ
  have hc : 0 < c := Real.exp_pos τ
  have hcinv : c⁻¹ = Real.exp (-τ) := by dsimp only [c]; rw [Real.exp_neg]
  have hexp_le : Real.exp (-τ) ≤ T_max / 2 := by
    have h1 : -τ ≤ Real.log (T_max / 2) := by dsimp only [τ₀] at hτ; linarith
    calc Real.exp (-τ) ≤ Real.exp (Real.log (T_max / 2)) := Real.exp_le_exp.mpr h1
      _ = T_max / 2 := Real.exp_log (half_pos hT)
  let t₀ : ℝ := T_max - (3 / 2 : ℝ) * Real.exp (-τ)
  have ht₀_nn : 0 ≤ t₀ := by dsimp only [t₀]; linarith
  have hT_end : t₀ + c⁻¹ * (3 / 4 : ℝ) ≤ T_max := by
    dsimp only [t₀]; rw [hcinv]; linarith [Real.exp_pos (-τ)]
  let g_hat (s : ℝ) : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y) :=
    metricRescaleConst (g (t₀ + c⁻¹ * s)) hc
  have hg_hat : IsSmoothRicciFlowOn g_hat (Ico 0 (3 / 4)) :=
    hg.parabolic_rescale hc ht₀_nn hT_end
  have hRic_hat (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (y : M) :
      metricRicciNormSq (g_hat s) y ≤ C₂ ^ 2 := by
    have ht_eq : t₀ + c⁻¹ * s = T_max - (3 / 2 - s) * Real.exp (-τ) := by
      dsimp only [t₀]; rw [hcinv]; ring
    have ht_mem : t₀ + c⁻¹ * s ∈ Ico 0 T_max := by
      rw [ht_eq]
      exact ⟨by nlinarith [hs.1, Real.exp_pos (-τ)], by nlinarith [hs.2, Real.exp_pos (-τ)]⟩
    have hTm : Real.exp (-τ) ≤ T_max - (t₀ + c⁻¹ * s) := by
      rw [ht_eq]; nlinarith [hs.2, Real.exp_pos (-τ)]
    have hR_le : metricScalarCurvature (g (t₀ + c⁻¹ * s)) y ≤ C₂ * c := by
      have h1 := hupper (t₀ + c⁻¹ * s) ht_mem y
      have h2 : C₂ / (T_max - (t₀ + c⁻¹ * s)) ≤ C₂ / Real.exp (-τ) :=
        div_le_div_of_nonneg_left hC₂.le (Real.exp_pos (-τ)) hTm
      have h3 : C₂ / Real.exp (-τ) = C₂ * c := by rw [div_eq_mul_inv, ← hcinv, inv_inv]
      linarith
    have hR_nn : 0 ≤ metricScalarCurvature (g (t₀ + c⁻¹ * s)) y := by
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
        ⟨(g (t₀ + c⁻¹ * s)).toRiemannianMetric⟩
      let b := stdOrthonormalBasis ℝ (TangentSpace I y)
      rw [metricScalarCurvature_eq_scalarCurvature (g (t₀ + c⁻¹ * s)) (fun _ _ _ ↦ rfl) y,
        (leviCivitaConnection I M).scalarCurvature_eq_sum y b]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have := hRic_pos (t₀ + c⁻¹ * s) ht_mem y (b i)
      rwa [metricRicciCLM_eq_ricciTensorCLM (g (t₀ + c⁻¹ * s)) (fun _ _ _ ↦ rfl) y,
        ricciTensorCLM_apply] at this
    have hric_sq : metricRicciNormSq (g (t₀ + c⁻¹ * s)) y ≤ (C₂ * c) ^ 2 :=
      le_trans (hRic_le_Rsq (t₀ + c⁻¹ * s) ht_mem y) (pow_le_pow_left₀ hR_nn hR_le 2)
    have hnorm0 : metricRicciNormSq (g_hat s) y = (c⁻¹) ^ 2 *
        metricRicciNormSq (g (t₀ + c⁻¹ * s)) y := by
      have h := metricIteratedRicciNormSq_metricRescaleConst (g (t₀ + c⁻¹ * s)) hc 0 y
      simpa only [metricIteratedRicciNormSq_zero, zero_add] using h
    rw [hnorm0]
    calc (c⁻¹) ^ 2 * metricRicciNormSq (g (t₀ + c⁻¹ * s)) y
        ≤ (c⁻¹) ^ 2 * (C₂ * c) ^ 2 := mul_le_mul_of_nonneg_left hric_sq (by positivity)
      _ = C₂ ^ 2 := by field_simp [hc.ne']
  have hshi := hg_hat.shi_interior_estimate_of_pos_dim_three (a := 0) (b := 1 / 2)
    (c := 3 / 4) (K := C₂) (by norm_num) (by norm_num) hdim hRic_hat m
    (t := 1 / 2) ⟨by norm_num, le_rfl⟩ x
  have hghat_eq : g_hat (1 / 2) = g_tilde τ := by
    dsimp only [g_hat, g_tilde, t₀]
    have harg : T_max - (3 / 2 : ℝ) * Real.exp (-τ) + c⁻¹ * (1 / 2) = T_max - Real.exp (-τ) := by
      rw [hcinv]; ring
    rw [harg]
  simpa only [hghat_eq, sub_zero] using hshi

/-- **Exponential convergence of Type-I rescaled scalar curvature and traceless Ricci**:
under Type-I asymptotics and uniform second-order Shi bounds for `g̃(τ) = e^τ g(T_max - e^{-τ})`,
both `|Ric°_{g̃}|²_{g̃}` and `|R_{g̃} - 3/2|` decay exponentially as `τ → ∞`. -/
theorem hamilton_rescaled_scalar_exp_conv [PreconnectedSpace M] [Nonempty M]
    (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T_max C₁ C₂ C₃ δ M₂ : ℝ} (hT : 0 < T_max) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hC₃ : 0 < C₃) (hδ : δ ∈ Ioo 0 (1 / 8)) (hM₂ : 0 < M₂)
    (hg : IsSmoothRicciFlowOn g (Ico 0 T_max))
    (hR_lo : ∀ t ∈ Ico 0 T_max, ∀ x : M, C₁ / (T_max - t) ≤ metricScalarCurvature (g t) x)
    (hR_hi : ∀ t ∈ Ico 0 T_max, ∀ x : M, metricScalarCurvature (g t) x ≤ C₂ / (T_max - t))
    (hpinch : ∀ t ∈ Ico 0 T_max, ∀ x : M,
      metricRicciNormSq (g t) x - metricScalarCurvature (g t) x ^ 2 / 3 ≤
        C₃ * (metricScalarCurvature (g t) x) ^ (2 - δ))
    (hM₂_bd : ∀ τ ≥ -Real.log (T_max / 2), ∀ x : M,
      metricIteratedRicciNormSq (metricRescaleConst (g (T_max - Real.exp (-τ))) (Real.exp_pos τ))
        2 x ≤ M₂) :
    let g_tilde (τ : ℝ) : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
      metricRescaleConst (g (T_max - Real.exp (-τ))) (Real.exp_pos τ)
    ∃ τ₁ > -Real.log T_max, ∃ C_tr > 0, ∃ C_R > 0,
      -Real.log (T_max / 2) ≤ τ₁ ∧
      (∀ τ ≥ τ₁, ∀ x : M,
        metricRicciNormSq (g_tilde τ) x - metricScalarCurvature (g_tilde τ) x ^ 2 / 3 ≤
          C_tr * Real.exp (-δ * τ)) ∧
      (∀ τ ≥ τ₁, ∀ x : M,
        |metricScalarCurvature (g_tilde τ) x - 3 / 2| ≤ C_R * Real.exp (-(δ / 4) * τ)) := by
  intro g_tilde
  let τ_open : ℝ := -Real.log T_max
  let τ₀ : ℝ := -Real.log (T_max / 2)
  have hτ_open_lt : τ_open < τ₀ := by
    dsimp only [τ_open, τ₀]
    linarith [Real.log_lt_log (half_pos hT) (show T_max / 2 < T_max by linarith)]
  have ht_mem (τ : ℝ) (hτ : τ_open < τ) : T_max - Real.exp (-τ) ∈ Ioo 0 T_max := by
    refine ⟨?_, by linarith [Real.exp_pos (-τ)]⟩
    have h1 : -τ < Real.log T_max := by dsimp only [τ_open] at hτ; linarith
    have h2 : Real.exp (-τ) < T_max := by
      calc Real.exp (-τ) < Real.exp (Real.log T_max) := Real.exp_lt_exp.mpr h1
        _ = T_max := Real.exp_log hT
    linarith
  let C_tr : ℝ := C₃ * C₂ ^ (2 - δ)
  have hC_tr_pos : 0 < C_tr := mul_pos hC₃ (Real.rpow_pos_of_pos hC₂ _)
  have htr_decay (τ : ℝ) (hτ : τ_open < τ) (x : M) :
      metricRicciNormSq (g_tilde τ) x - metricScalarCurvature (g_tilde τ) x ^ 2 / 3 ≤
        C_tr * Real.exp (-δ * τ) := by
    have htm := ht_mem τ hτ
    have hTm : T_max - (T_max - Real.exp (-τ)) = Real.exp (-τ) := by ring
    have hR_tilde : metricScalarCurvature (g_tilde τ) x =
        Real.exp (-τ) * metricScalarCurvature (g (T_max - Real.exp (-τ))) x := by
      dsimp only [g_tilde]
      rw [metricScalarCurvature_metricRescaleConst, ← Real.exp_neg]
    have hRic_tilde : metricRicciNormSq (g_tilde τ) x =
        Real.exp (-τ) ^ 2 * metricRicciNormSq (g (T_max - Real.exp (-τ))) x := by
      have h := metricIteratedRicciNormSq_metricRescaleConst (g (T_max - Real.exp (-τ)))
        (Real.exp_pos τ) 0 x
      rw [metricIteratedRicciNormSq_zero, metricIteratedRicciNormSq_zero, zero_add,
        ← Real.exp_neg] at h
      exact h
    have hZ := hpinch (T_max - Real.exp (-τ)) ⟨htm.1.le, htm.2⟩ x
    have hR_pos : 0 < metricScalarCurvature (g (T_max - Real.exp (-τ))) x :=
      lt_of_lt_of_le (div_pos hC₁ (by rw [hTm]; exact Real.exp_pos _))
        (hR_lo _ ⟨htm.1.le, htm.2⟩ x)
    have hR_le : metricScalarCurvature (g (T_max - Real.exp (-τ))) x ≤ C₂ * Real.exp τ := by
      have h1 := hR_hi _ ⟨htm.1.le, htm.2⟩ x
      rw [hTm, div_eq_mul_inv, ← Real.exp_neg, neg_neg] at h1
      exact h1
    have hpow_le : (metricScalarCurvature (g (T_max - Real.exp (-τ))) x) ^ (2 - δ) ≤
        C₂ ^ (2 - δ) * Real.exp ((2 - δ) * τ) := by
      have h2δ : 0 ≤ 2 - δ := by linarith [hδ.2]
      have h1 := Real.rpow_le_rpow hR_pos.le hR_le h2δ
      rw [Real.mul_rpow hC₂.le (Real.exp_pos τ).le, ← Real.exp_mul, mul_comm τ (2 - δ)] at h1
      exact h1
    rw [hRic_tilde, hR_tilde]
    have hfac : Real.exp (-τ) ^ 2 * metricRicciNormSq (g (T_max - Real.exp (-τ))) x -
        (Real.exp (-τ) * metricScalarCurvature (g (T_max - Real.exp (-τ))) x) ^ 2 / 3 =
        Real.exp (-τ) ^ 2 * (metricRicciNormSq (g (T_max - Real.exp (-τ))) x -
          metricScalarCurvature (g (T_max - Real.exp (-τ))) x ^ 2 / 3) := by ring
    rw [hfac]
    have hexp_alg : Real.exp (-τ) ^ 2 * Real.exp ((2 - δ) * τ) = Real.exp (-δ * τ) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-τ) ^ 2 * (metricRicciNormSq (g (T_max - Real.exp (-τ))) x -
            metricScalarCurvature (g (T_max - Real.exp (-τ))) x ^ 2 / 3)
        ≤ Real.exp (-τ) ^ 2 * (C₃ * (C₂ ^ (2 - δ) * Real.exp ((2 - δ) * τ))) := by
          gcongr; exact le_trans hZ (mul_le_mul_of_nonneg_left hpow_le hC₃.le)
      _ = C_tr * (Real.exp (-τ) ^ 2 * Real.exp ((2 - δ) * τ)) := by dsimp only [C_tr]; ring
      _ = C_tr * Real.exp (-δ * τ) := by rw [hexp_alg]
  let C_grad : ℝ := 108 * (4 * (3 : ℝ) ^ 3 * Real.sqrt (C_tr * (4 * M₂)))
  have hC_grad_pos : 0 < C_grad := by dsimp only [C_grad]; positivity
  have hgrad_decay (τ : ℝ) (hτ : τ₀ ≤ τ) (x : M) :
      metricGradScalarNormSq (g_tilde τ) x ≤ C_grad * Real.exp (-(δ / 2) * τ) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g_tilde τ).toRiemannianMetric⟩
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hbianchi := norm_sq_mgradient_scalarCurvature_le_sum_deriv_tracelessRicci hdim x b
    rw [← covFormNormSq_covFormDeriv_tracelessRicci_eq_sum x b] at hbianchi
    let A : ℝ := Real.sqrt (C_tr * Real.exp (-δ * τ))
    let B : ℝ := Real.sqrt (4 * M₂)
    have hA_bd (y : M) : covFormNormSq I M 1 (tracelessRicciCLM I M y) ≤ A ^ 2 := by
      rw [Real.sq_sqrt (by positivity), covFormNormSq_one_eq_bilinTensorNormSq,
        ← metricRicciNormSq_sub_scalarSq_div_three_eq (g_tilde τ) (fun _ _ _ ↦ rfl) hdim y]
      exact htr_decay τ (lt_of_lt_of_le hτ_open_lt hτ) y
    have hB_bd (y : M) : covFormNormSq I M 3
        (covFormDeriv I M 2 (covFormDeriv I M 1 (tracelessRicciCLM I M)) y) ≤ B ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have h2 := covFormNormSq_second_deriv_tracelessRicci_le (I := I) hdim y
      have h3 := hM₂_bd τ hτ y
      rw [metricIteratedRicciNormSq_eq_covFormNormSq (g_tilde τ) (fun _ _ _ ↦ rfl) 2 y] at h3
      linarith
    have htr_sm : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 1)) ∞
        (covFormSection I M 1 (tracelessRicciCLM I M)) :=
      contMDiff_tracelessRicciCLM (I := I) (M := M)
    have hinterp := covFormNormSq_covFormDeriv_le_of_second htr_sm
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hA_bd hB_bd x
    rw [hdim] at hinterp
    have hAB : A * B = Real.sqrt (C_tr * (4 * M₂)) * Real.exp (-(δ / 2) * τ) := by
      dsimp only [A, B]
      rw [← Real.sqrt_mul (by positivity)]
      have hexp : Real.exp (-δ * τ) = Real.exp (-(δ / 2) * τ) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp, mul_comm (C_tr * _) (4 * M₂), ← mul_assoc, mul_comm (4 * M₂) C_tr,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
    rw [hAB] at hinterp
    rw [metricGradScalarNormSq_eq (g_tilde τ) (fun _ _ _ ↦ rfl) x]
    dsimp only [C_grad]
    linarith
  let τ₁ : ℝ := max τ₀ (Real.log (36 * C_tr / C₁ ^ 2) / δ + 1)
  have hτ₀_le_τ₁ : τ₀ ≤ τ₁ := le_max_left _ _
  have hRic_unif_low (τ : ℝ) (hτ : τ₁ ≤ τ) (x : M) (v : TangentSpace I x) :
      (C₁ / 6) * (g_tilde τ).inner x v v ≤ metricRicciCLM (g_tilde τ) x v v := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g_tilde τ).toRiemannianMetric⟩
    have htm := ht_mem τ (lt_of_lt_of_le hτ_open_lt (le_trans hτ₀_le_τ₁ hτ))
    have hTm : T_max - (T_max - Real.exp (-τ)) = Real.exp (-τ) := by ring
    have hR_ge : C₁ ≤ metricScalarCurvature (g_tilde τ) x := by
      dsimp only [g_tilde]
      rw [metricScalarCurvature_metricRescaleConst, ← Real.exp_neg]
      have h1 := hR_lo _ ⟨htm.1.le, htm.2⟩ x
      rw [hTm, div_le_iff₀ (Real.exp_pos (-τ)), mul_comm] at h1
      exact h1
    have hZ_small : metricRicciNormSq (g_tilde τ) x - metricScalarCurvature (g_tilde τ) x ^ 2 / 3 ≤
        (C₁ / 6) ^ 2 := by
      have h1 := htr_decay τ (lt_of_lt_of_le hτ_open_lt (le_trans hτ₀_le_τ₁ hτ)) x
      have hτ_big : Real.log (36 * C_tr / C₁ ^ 2) / δ < τ :=
        lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hτ)
      have hlog : Real.log (36 * C_tr / C₁ ^ 2) < δ * τ := by
        linarith [(div_lt_iff₀ hδ.1).mp hτ_big]
      have hexp : 36 * C_tr / C₁ ^ 2 < Real.exp (δ * τ) := by
        calc 36 * C_tr / C₁ ^ 2 = Real.exp (Real.log (36 * C_tr / C₁ ^ 2)) :=
              (Real.exp_log (by positivity)).symm
          _ < Real.exp (δ * τ) := Real.exp_lt_exp.mpr hlog
      have h2 : C_tr * Real.exp (-δ * τ) ≤ C₁ ^ 2 / 36 := by
        rw [show -δ * τ = -(δ * τ) by ring, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos _)]
        have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < C₁ ^ 2)).mp hexp
        linarith
      linarith
    have habs_tr : |tracelessRicciCLM I M x v v| ≤ (C₁ / 6) * ‖v‖ ^ 2 := by
      have hcs := abs_evalCov_le 1 (tracelessRicciCLM I M x) ![v, v]
      have hlhs : evalCov I M 1 (tracelessRicciCLM I M x) ![v, v] =
          tracelessRicciCLM I M x v v := by rw [evalCov_succ, evalCov_zero]; rfl
      have hprod : ∏ k : Fin 2, ‖![v, v] k‖ = ‖v‖ ^ 2 := by simp [Fin.prod_univ_two, sq]
      have hnsq : covFormNormSq I M 1 (tracelessRicciCLM I M x) =
          metricRicciNormSq (g_tilde τ) x - metricScalarCurvature (g_tilde τ) x ^ 2 / 3 := by
        rw [covFormNormSq_one_eq_bilinTensorNormSq,
          ← metricRicciNormSq_sub_scalarSq_div_three_eq (g_tilde τ) (fun _ _ _ ↦ rfl) hdim x]
      rw [hlhs, hprod, hnsq] at hcs
      have hsqrt : Real.sqrt (metricRicciNormSq (g_tilde τ) x -
          metricScalarCurvature (g_tilde τ) x ^ 2 / 3) ≤ C₁ / 6 := by
        have h := Real.sqrt_le_sqrt hZ_small
        rwa [Real.sqrt_sq (by positivity)] at h
      exact le_trans hcs (mul_le_mul_of_nonneg_right hsqrt (sq_nonneg _))
    have htr_def : tracelessRicciCLM I M x v v =
        metricRicciCLM (g_tilde τ) x v v -
          (metricScalarCurvature (g_tilde τ) x / 3) * ‖v‖ ^ 2 := by
      rw [tracelessRicciCLM_apply, metricRicciCLM_eq_ricciTensorCLM (g_tilde τ) (fun _ _ _ ↦ rfl) x,
        metricScalarCurvature_eq_scalarCurvature (g_tilde τ) (fun _ _ _ ↦ rfl) x,
        real_inner_self_eq_norm_sq, ricciTensorCLM_apply]
    have hgv : (g_tilde τ).inner x v v = ‖v‖ ^ 2 := by
      change inner ℝ v v = _; exact real_inner_self_eq_norm_sq v
    have hlow_tr : -(C₁ / 6 * ‖v‖ ^ 2) ≤ tracelessRicciCLM I M x v v := (abs_le.mp habs_tr).1
    rw [hgv]
    nlinarith [sq_nonneg ‖v‖]
  let D₀ : ℝ := Real.pi / Real.sqrt (C₁ / 12)
  have hD₀_pos : 0 < D₀ := div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity))
  let C_osc : ℝ := D₀ * Real.sqrt C_grad
  let K_err : ℝ := 9 * C₃ * C₁ ^ (-δ) / (2 * (1 + δ))
  let C_R : ℝ := C_osc + K_err * Real.exp (-(3 * δ / 4) * τ₁)
  have hC_R_pos : 0 < C_R := by
    have h1 : 0 < C_osc := mul_pos hD₀_pos (Real.sqrt_pos.mpr hC_grad_pos)
    have h2 : 0 ≤ K_err * Real.exp (-(3 * δ / 4) * τ₁) := by
      have := Real.rpow_pos_of_pos hC₁ (-δ); have := hδ.1; dsimp only [K_err]; positivity
    linarith
  refine ⟨τ₁, lt_of_lt_of_le hτ_open_lt hτ₀_le_τ₁, C_tr, hC_tr_pos, C_R, hC_R_pos, hτ₀_le_τ₁,
    fun τ hτ x ↦ htr_decay τ (lt_of_lt_of_le hτ_open_lt (le_trans hτ₀_le_τ₁ hτ)) x,
    fun τ hτ x ↦ ?_⟩
  have hτ_ge₀ : τ₀ ≤ τ := le_trans hτ₀_le_τ₁ hτ
  have htm := ht_mem τ (lt_of_lt_of_le hτ_open_lt hτ_ge₀)
  have hTm : T_max - (T_max - Real.exp (-τ)) = Real.exp (-τ) := by ring
  have hR_tilde (y : M) : metricScalarCurvature (g_tilde τ) y =
      (T_max - (T_max - Real.exp (-τ))) *
        metricScalarCurvature (g (T_max - Real.exp (-τ))) y := by
    dsimp only [g_tilde]
    rw [metricScalarCurvature_metricRescaleConst, ← Real.exp_neg, hTm]
  obtain ⟨x_min, hmin_le⟩ :=
    exists_scalarCurvature_le_three_halves hdim hT hC₂ hg hR_hi htm
  obtain ⟨x_max, hmax_ge⟩ :=
    exists_scalarCurvature_ge_three_halves_sub hT hC₁ hC₃ hδ.1 hg hR_lo hpinch _ htm
  rw [← hR_tilde x_min] at hmin_le
  rw [← hR_tilde x_max, hTm, ← Real.exp_mul, show -τ * δ = -δ * τ by ring] at hmax_ge
  have hosc (y z : M) :
      |metricScalarCurvature (g_tilde τ) y - metricScalarCurvature (g_tilde τ) z| ≤
        C_osc * Real.exp (-(δ / 4) * τ) := by
    let _ : RiemannianBundle (fun w : M ↦ TangentSpace I w) := ⟨(g_tilde τ).toRiemannianMetric⟩
    obtain ⟨v, hvy, hvn⟩ :=
      exists_riemannianExp_eq_and_enorm_eq_riemannianEDist_of_compactSpace (I := I) z y
    have hdiam := riemannianEDist_le_pi_div_sqrt_of_ricci_ge (E := E) (by omega)
      (k := C₁ / 12) (by positivity)
      (fun w u ↦ by
        have h1 := hRic_unif_low τ hτ w u
        rw [metricRicciCLM_eq_ricciTensorCLM (g_tilde τ) (fun _ _ _ ↦ rfl) w,
          ricciTensorCLM_apply] at h1
        have hu : (g_tilde τ).inner w u u = ‖u‖ ^ 2 := by
          change inner ℝ u u = _; exact real_inner_self_eq_norm_sq u
        rw [hu] at h1
        rw [hdim]
        have heq : (((3 : ℕ) : ℝ) - 1) * (C₁ / 12) * ‖u‖ ^ 2 = C₁ / 6 * ‖u‖ ^ 2 := by
          push_cast; ring
        rwa [heq]) z y
    have hv_norm : ‖v‖ ≤ D₀ := by
      rw [← hvn, ← ofReal_norm] at hdiam
      exact (ENNReal.ofReal_le_ofReal_iff hD₀_pos.le).mp hdiam
    have hgr (w : M) : ‖mgradient I (leviCivitaConnection I M).scalarCurvature w‖ ≤
        Real.sqrt C_grad * Real.exp (-(δ / 4) * τ) := by
      have h1 := hgrad_decay τ hτ_ge₀ w
      rw [metricGradScalarNormSq_eq (g_tilde τ) (fun _ _ _ ↦ rfl) w] at h1
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC_grad_pos.le, ← Real.exp_half] at h2
      have harg : -(δ / 2) * τ / 2 = -(δ / 4) * τ := by ring
      rwa [harg] at h2
    have hint := abs_sub_le_mul_norm_of_mgradient_le
      (leviCivitaConnection I M).contMDiff_scalarCurvature
      (p := z) (v := v) (K := Real.sqrt C_grad * Real.exp (-(δ / 4) * τ))
      (fun s _ ↦ hgr _)
    rw [hvy] at hint
    have heq_y : (leviCivitaConnection I M).scalarCurvature y =
        metricScalarCurvature (g_tilde τ) y :=
      (metricScalarCurvature_eq_scalarCurvature (g_tilde τ) (fun _ _ _ ↦ rfl) y).symm
    have heq_z : (leviCivitaConnection I M).scalarCurvature z =
        metricScalarCurvature (g_tilde τ) z :=
      (metricScalarCurvature_eq_scalarCurvature (g_tilde τ) (fun _ _ _ ↦ rfl) z).symm
    rw [heq_y, heq_z] at hint
    calc |metricScalarCurvature (g_tilde τ) y - metricScalarCurvature (g_tilde τ) z|
        ≤ Real.sqrt C_grad * Real.exp (-(δ / 4) * τ) * ‖v‖ := hint
      _ ≤ Real.sqrt C_grad * Real.exp (-(δ / 4) * τ) * D₀ :=
          mul_le_mul_of_nonneg_left hv_norm (by positivity)
      _ = C_osc * Real.exp (-(δ / 4) * τ) := by dsimp only [C_osc]; ring
  have hKerr_nn : 0 ≤ K_err := by
    have := Real.rpow_pos_of_pos hC₁ (-δ); have := hδ.1; dsimp only [K_err]; positivity
  have hexp_δ : Real.exp (-δ * τ) ≤
      Real.exp (-(3 * δ / 4) * τ₁) * Real.exp (-(δ / 4) * τ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hδ.1])
  have h1 := (abs_le.mp (hosc x x_min)).2
  have h2 := (abs_le.mp (hosc x_max x)).2
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hexp_δ hKerr_nn
    dsimp only [C_R]; linarith
  · have hnn : 0 ≤ K_err * Real.exp (-(3 * δ / 4) * τ₁) * Real.exp (-(δ / 4) * τ) :=
      mul_nonneg (mul_nonneg hKerr_nn (Real.exp_pos _).le) (Real.exp_pos _).le
    dsimp only [C_R]; linarith

end TypeIScalarBounds

/-! ### 3. Hamilton's Convergence to an Einstein Metric and Spherical Space Form -/

section MainConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless]

/-- **Hamilton's 1982 Smooth Convergence to a Positive-Einstein Metric in Dimension 3**:
along a smooth 3D Ricci flow `g` on `[0, T_max)` (`T_max > 0`) on a compact connected nonempty
boundaryless Hausdorff 3-manifold `M` starting from strictly positive Ricci curvature and
experiencing scalar curvature blowup as `t → T_max⁻`, the Type-I rescaled flow
`g̃(τ) = e^τ g(T_max - e^{-τ})` converges smoothly as `τ → ∞` to a smooth Riemannian metric
`g_∞` satisfying the positive-Einstein equation `Ric_{g_∞} = (1 / 2) g_∞`. -/
theorem hamilton_ricci_flow_converges_to_einstein_three [PreconnectedSpace M] [Nonempty M]
    (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T_max : ℝ} (hT : 0 < T_max) (hg : IsSmoothRicciFlowOn g (Ico 0 T_max))
    (hRic0 : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < metricRicciCLM (g 0) x v v)
    (hblowup : ∀ K : ℝ, ∃ t ∈ Ico 0 T_max, ∃ x : M, K < metricScalarCurvature (g t) x) :
    let g_tilde (τ : ℝ) : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
      metricRescaleConst (g (T_max - Real.exp (-τ))) (Real.exp_pos τ)
    ∃ g_inf : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      (∀ (x : M) (u v : TangentSpace I x),
        Tendsto (fun τ ↦ (g_tilde τ).inner x u v) atTop (𝓝 (g_inf.inner x u v))) ∧
      (∀ (x : M) (u v : TangentSpace I x),
        Tendsto (fun τ ↦ metricRicciCLM (g_tilde τ) x u v) atTop
          (𝓝 (metricRicciCLM g_inf x u v))) ∧
      (∀ x : M,
        Tendsto (fun τ ↦ metricScalarCurvature (g_tilde τ) x) atTop
          (𝓝 (metricScalarCurvature g_inf x))) ∧
      (∀ (x : M) (u v : TangentSpace I x),
        metricRicciCLM g_inf x u v = (1 / 2 : ℝ) * g_inf.inner x u v) := by
  intro g_tilde
  -- Step 1: Type-I asymptotics, preserved `Ric ≥ 0`, uniform Shi bounds, and scalar convergence.
  obtain ⟨C₁, C₂, C₃, δ, hC₁, hC₂, hC₃, hδ, hR_lo, hR_hi, hpinch⟩ :=
    hamilton_typeI_asymptotics hdim hT hg hRic0 hblowup
  have hRic_nonneg : ∀ t ∈ Ico 0 T_max, ∀ (x : M) (v : TangentSpace I x),
      0 ≤ metricRicciCLM (g t) x v v := by
    obtain ⟨x0⟩ := ‹Nonempty M›
    have hminR_cont : Continuous (fun x : M ↦ minRayleigh (g 0) (metricRicciCLM (g 0)) x) :=
      (continuousOn_minRayleigh (I := I) (by omega) (g := g) (S := fun t ↦ metricRicciCLM (g t))
        (s := Ico 0 T_max) hg.smooth.continuousOn
        (continuousOn_metricRicciCLM_Ico hT hg.smooth)).comp_continuous
        (continuous_const.prodMk continuous_id) fun x ↦ ⟨left_mem_Ico.mpr hT, mem_univ x⟩
    obtain ⟨xm, _, hxm⟩ :=
      isCompact_univ.exists_isMinOn ⟨x0, mem_univ x0⟩ hminR_cont.continuousOn
    let m_Ric : ℝ := minRayleigh (g 0) (metricRicciCLM (g 0)) xm
    have hm_pos : 0 < m_Ric := by
      obtain ⟨v, hv1, hveq⟩ :=
        exists_unit_apply_eq_minRayleigh (by omega) (g 0) (metricRicciCLM (g 0)) xm
      have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
      dsimp only [m_Ric]; rw [← hveq]; exact hRic0 xm v hv0
    have hR0_cont : Continuous (fun x : M ↦ metricScalarCurvature (g 0) x) :=
      (continuousOn_metricScalarCurvature_Ico hT hg.smooth).comp_continuous
        (continuous_const.prodMk continuous_id) fun x ↦ ⟨left_mem_Ico.mpr hT, mem_univ x⟩
    obtain ⟨xM, _, hxM⟩ := isCompact_univ.exists_isMaxOn ⟨x0, mem_univ x0⟩ hR0_cont.continuousOn
    have hR0_pos : ∀ x : M, 0 < metricScalarCurvature (g 0) x := fun x ↦
      lt_of_lt_of_le (div_pos hC₁ hT)
        (by simpa only [sub_zero] using hR_lo 0 (left_mem_Ico.mpr hT) x)
    let ε_p : ℝ := min (1 / 3) (m_Ric / metricScalarCurvature (g 0) xM)
    have hε0 : 0 < ε_p := lt_min (by norm_num) (div_pos hm_pos (hR0_pos xM))
    have hε3 : ε_p ≤ 1 / 3 := min_le_left _ _
    have hpinch0 : ∀ x (v : TangentSpace I x),
        ε_p * metricScalarCurvature (g 0) x * (g 0).inner x v v ≤ metricRicciCLM (g 0) x v v := by
      intro x v
      have hv_nn : 0 ≤ (g 0).inner x v v := by
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
        change 0 ≤ inner ℝ v v; rw [real_inner_self_eq_norm_sq]; positivity
      have hRxM : 0 < metricScalarCurvature (g 0) xM := hR0_pos xM
      have h1 : ε_p * metricScalarCurvature (g 0) x ≤ m_Ric := calc
        ε_p * metricScalarCurvature (g 0) x
            ≤ (m_Ric / metricScalarCurvature (g 0) xM) * metricScalarCurvature (g 0) xM :=
          mul_le_mul (min_le_right _ _) (hxM (mem_univ x)) (hR0_pos x).le (by positivity)
        _ = m_Ric := div_mul_cancel₀ m_Ric hRxM.ne'
      exact le_trans (mul_le_mul_of_nonneg_right h1 hv_nn)
        (le_trans (mul_le_mul_of_nonneg_right (hxm (mem_univ x)) hv_nn)
          (minRayleigh_mul_inner_le (by omega) (g 0) (metricRicciCLM (g 0)) x v))
    intro t ht x v
    have hp := hg.ricci_pinching_preserved_on_Ico hdim ht.1 ht.2 hε0 hε3 hR0_pos hpinch0
      t ⟨ht.1, le_rfl⟩ x v
    have hRt_pos : 0 < metricScalarCurvature (g t) x :=
      lt_of_lt_of_le (div_pos hC₁ (sub_pos.mpr ht.2)) (hR_lo t ht x)
    have hv_nn : 0 ≤ (g t).inner x v v := by
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
      change 0 ≤ inner ℝ v v; rw [real_inner_self_eq_norm_sq]; positivity
    exact le_trans (mul_nonneg (mul_nonneg hε0.le hRt_pos.le) hv_nn) hp
  have hshi_all := hamilton_rescaled_shi_bounds hdim hT hC₂ hg hRic_nonneg hR_hi
  obtain ⟨M₂, hM₂_pos, hM₂_bd⟩ := hshi_all 2
  obtain ⟨τ₁, hτ_open_lt₁, C_tr, hC_tr_pos, C_R, hC_R_pos, hτ₀_le_τ₁, htr_decay, hR_conv⟩ :=
    hamilton_rescaled_scalar_exp_conv hdim hT hC₁ hC₂ hC₃ hδ hM₂_pos hg hR_lo hR_hi hpinch hM₂_bd
  -- Step 2: Set `h(τ) = g̃(τ) - 2 Ric_{g̃(τ)}`, verify `∂_τ g̃ = h` and `|∇^k h|²` decay.
  let τ_open : ℝ := -Real.log T_max
  have ht_mem (τ : ℝ) (hτ : τ_open < τ) : T_max - Real.exp (-τ) ∈ Ioo 0 T_max := by
    refine ⟨?_, by linarith [Real.exp_pos (-τ)]⟩
    have h1 : -τ < Real.log T_max := by dsimp only [τ_open] at hτ; linarith
    have h2 : Real.exp (-τ) < T_max := by
      calc Real.exp (-τ) < Real.exp (Real.log T_max) := Real.exp_lt_exp.mpr h1
        _ = T_max := Real.exp_log hT
    linarith
  let h (τ : ℝ) (x : M) : CovForm I M 1 x :=
    (g_tilde τ).inner x - (2 : ℝ) • metricRicciCLM (g_tilde τ) x
  have hg_tilde_sm : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        q.2 ((g_tilde q.1).inner q.2))
      (Ioi τ_open ×ˢ Set.univ) :=
    contMDiffOn_metricRescaleConst_family hg.smooth
      (contDiffOn_const.sub (Real.contDiff_exp.comp contDiff_neg).contDiffOn)
      (fun τ hτ ↦ ⟨(ht_mem τ hτ).1.le, (ht_mem τ hτ).2⟩)
      Real.contDiff_exp.contDiffOn Real.exp_pos
  have hderiv_tilde (τ : ℝ) (hτ : τ > τ_open) (x : M) (u v : TangentSpace I x) :
      HasDerivAt (fun s ↦ (g_tilde s).inner x u v) (h τ x u v) τ := by
    have htm := ht_mem τ hτ
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
      ⟨(g (T_max - Real.exp (-τ))).toRiemannianMetric⟩
    have hd_g := hg.hasDerivAt_inner ⟨htm.1.le, htm.2⟩ (fun _ _ _ ↦ rfl) x u v
    have hd_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
      have := (Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)
      simpa only [Function.comp_def, mul_neg, mul_one] using this
    have hd_t : HasDerivAt (fun s : ℝ ↦ T_max - Real.exp (-s)) (Real.exp (-τ)) τ :=
      ((hasDerivAt_const τ T_max).sub hd_neg).congr_deriv (by ring)
    have hd_comp : HasDerivAt (fun s : ℝ ↦ (g (T_max - Real.exp (-s))).inner x u v)
        (-2 * (leviCivitaConnection I M).ricciTensor x u v * Real.exp (-τ)) τ := by
      simpa only [Function.comp_def] using hd_g.comp τ hd_t
    have hd_prod := (Real.hasDerivAt_exp τ).mul hd_comp
    have hfn : (fun s ↦ (g_tilde s).inner x u v) =
        fun s ↦ Real.exp s * (g (T_max - Real.exp (-s))).inner x u v := funext fun s ↦
      metricRescaleConst_inner _ (Real.exp_pos s) x u v
    rw [hfn]
    refine hd_prod.congr_deriv ?_
    have hric : metricRicciCLM (g_tilde τ) x u v =
        (leviCivitaConnection I M).ricciTensor x u v := by
      rw [metricRicciCLM_metricRescaleConst,
        metricRicciCLM_eq_ricciTensorCLM (g (T_max - Real.exp (-τ))) (fun _ _ _ ↦ rfl) x,
        ricciTensorCLM_apply]
    have hgt : (g_tilde τ).inner x u v =
        Real.exp τ * (g (T_max - Real.exp (-τ))).inner x u v :=
      metricRescaleConst_inner _ (Real.exp_pos τ) x u v
    simp only [h, sub_apply, smul_apply, smul_eq_mul, hric, hgt]
    have hexp1 : Real.exp τ * Real.exp (-τ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination -2 * (leviCivitaConnection I M).ricciTensor x u v * hexp1
  have hh_sm (τ : ℝ) (_ : τ ≥ τ₁) :
      ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E 1)) ∞ (covFormSection I M 1 (h τ)) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g_tilde τ).toRiemannianMetric⟩
    have heq : h τ = fun y ↦ (innerSL ℝ : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) +
        (-2 : ℝ) • ricciTensorCLM I M y := by
      funext y; ext u v
      simp only [h, sub_apply, smul_apply, smul_eq_mul, add_apply,
        metricRicciCLM_eq_ricciTensorCLM (g_tilde τ) (fun _ _ _ ↦ rfl) y]
      change (g_tilde τ).inner y u v - 2 * _ = inner ℝ u v + (-2) * _
      have : (g_tilde τ).inner y u v = inner ℝ u v := rfl
      linarith
    rw [heq]
    exact contMDiff_covForm_add I M 1 contMDiff_innerSL
      (contMDiff_covForm_const_smul I M 1 (-2) (contMDiff_ricciTensorCLM I M))
  have hh_decay0 : ∃ C₀ > 0, ∃ δ₀ > 0, ∀ τ ≥ τ₁, ∀ x : M,
      metricCovFormNormSq (g_tilde τ) 1 (h τ) x ≤ C₀ * Real.exp (-δ₀ * τ) := by
    let C_h0 : ℝ := 8 * C_tr * Real.exp (-(δ / 2) * τ₁) + 3 * C_R ^ 2
    have hCh0_pos : 0 < C_h0 := by dsimp only [C_h0]; positivity
    refine ⟨C_h0, hCh0_pos, δ / 2, half_pos hδ.1, fun τ hτ x ↦ ?_⟩
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g_tilde τ).toRiemannianMetric⟩
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hdecomp (i j : Fin (finrank ℝ (TangentSpace I x))) :
        h τ x (b i) (b j) = -2 * tracelessRicciCLM I M x (b i) (b j) +
          (-(2 / 3 : ℝ) * (metricScalarCurvature (g_tilde τ) x - 3 / 2)) *
            inner ℝ (b i) (b j) := by
      simp only [h, sub_apply, smul_apply, smul_eq_mul, tracelessRicciCLM_apply,
        metricRicciCLM_eq_ricciTensorCLM (g_tilde τ) (fun _ _ _ ↦ rfl) x,
        metricScalarCurvature_eq_scalarCurvature (g_tilde τ) (fun _ _ _ ↦ rfl) x]
      rw [ricciTensorCLM_apply]
      have hg_eq : (g_tilde τ).inner x (b i) (b j) = inner ℝ (b i) (b j) := rfl
      rw [hg_eq]; ring
    have hnorm_h : metricCovFormNormSq (g_tilde τ) 1 (h τ) x =
        ∑ i, ∑ j, (h τ x (b i) (b j)) ^ 2 := by
      rw [metricCovFormNormSq_eq (g_tilde τ) 1 (h τ) x,
        covFormNormSq_one_eq_bilinTensorNormSq, bilinTensorNormSq_def,
        bilinTensorInner_eq_sum I M b]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [sq]
    have hnorm_Z : metricRicciNormSq (g_tilde τ) x - metricScalarCurvature (g_tilde τ) x ^ 2 / 3 =
        ∑ i, ∑ j, (tracelessRicciCLM I M x (b i) (b j)) ^ 2 := by
      rw [metricRicciNormSq_sub_scalarSq_div_three_eq (g_tilde τ) (fun _ _ _ ↦ rfl) hdim x,
        bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [sq]
    have hnorm_g : ∑ i : Fin (finrank ℝ (TangentSpace I x)),
        ∑ j : Fin (finrank ℝ (TangentSpace I x)), (inner ℝ (b i) (b j)) ^ 2 = 3 := by
      have hterm (i j : Fin (finrank ℝ (TangentSpace I x))) :
          (inner ℝ (b i) (b j)) ^ 2 = if i = j then 1 else 0 := by
        rw [orthonormal_iff_ite.mp b.orthonormal i j]; split_ifs <;> norm_num
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, finrank_tangentSpace, hdim]
      norm_num
    have hle_sum : metricCovFormNormSq (g_tilde τ) 1 (h τ) x ≤
        8 * (metricRicciNormSq (g_tilde τ) x - metricScalarCurvature (g_tilde τ) x ^ 2 / 3) +
          (8 / 3 : ℝ) * (metricScalarCurvature (g_tilde τ) x - 3 / 2) ^ 2 := by
      rw [hnorm_h, hnorm_Z]
      have hpt (i j : Fin (finrank ℝ (TangentSpace I x))) :
          (h τ x (b i) (b j)) ^ 2 ≤ 8 * (tracelessRicciCLM I M x (b i) (b j)) ^ 2 +
            (8 / 9 : ℝ) * (metricScalarCurvature (g_tilde τ) x - 3 / 2) ^ 2 *
              (inner ℝ (b i) (b j)) ^ 2 := by
        rw [hdecomp i j]
        nlinarith [sq_nonneg (-2 * tracelessRicciCLM I M x (b i) (b j) -
          (-(2 / 3 : ℝ) * (metricScalarCurvature (g_tilde τ) x - 3 / 2)) * inner ℝ (b i) (b j))]
      calc ∑ i, ∑ j, (h τ x (b i) (b j)) ^ 2
          ≤ ∑ i, ∑ j, (8 * (tracelessRicciCLM I M x (b i) (b j)) ^ 2 +
              (8 / 9 : ℝ) * (metricScalarCurvature (g_tilde τ) x - 3 / 2) ^ 2 *
                (inner ℝ (b i) (b j)) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
        _ = 8 * (∑ i, ∑ j, (tracelessRicciCLM I M x (b i) (b j)) ^ 2) +
            (8 / 9 : ℝ) * (metricScalarCurvature (g_tilde τ) x - 3 / 2) ^ 2 *
              (∑ i, ∑ j, (inner ℝ (b i) (b j)) ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = _ := by rw [hnorm_g]; ring
    have hZ_bd := htr_decay τ hτ x
    have hR_bd := hR_conv τ hτ x
    have hR_sq : (metricScalarCurvature (g_tilde τ) x - 3 / 2) ^ 2 ≤
        C_R ^ 2 * Real.exp (-(δ / 2) * τ) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hR_bd 2
      rw [sq_abs, mul_pow, ← Real.exp_natCast_mul] at h1
      have harg : (2 : ℕ) * (-(δ / 4) * τ) = -(δ / 2) * τ := by push_cast; ring
      rwa [harg] at h1
    have hexp_δ : Real.exp (-δ * τ) ≤
        Real.exp (-(δ / 2) * τ₁) * Real.exp (-(δ / 2) * τ) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hδ.1])
    have hZ_e : 8 * (metricRicciNormSq (g_tilde τ) x -
        metricScalarCurvature (g_tilde τ) x ^ 2 / 3) ≤
        8 * C_tr * Real.exp (-(δ / 2) * τ₁) * Real.exp (-(δ / 2) * τ) := by
      calc _ ≤ 8 * (C_tr * Real.exp (-δ * τ)) := by linarith
        _ ≤ 8 * (C_tr * (Real.exp (-(δ / 2) * τ₁) * Real.exp (-(δ / 2) * τ))) := by gcongr
        _ = _ := by ring
    dsimp only [C_h0]
    nlinarith [Real.exp_pos (-(δ / 2) * τ), sq_nonneg C_R]
  have hh_bdd : ∀ m : ℕ, ∃ M_m > 0, ∀ τ ≥ τ₁, ∀ x : M,
      metricCovFormNormSq (g_tilde τ) (1 + m) (metricIteratedCovDeriv (g_tilde τ) 1 m (h τ)) x ≤
        M_m := by
    intro m
    cases m with
    | zero =>
        obtain ⟨C₀, hC₀, δ₀, hδ₀, hbd0⟩ := hh_decay0
        refine ⟨C₀ * Real.exp (-δ₀ * τ₁), by positivity, fun τ hτ x ↦ ?_⟩
        have h0 : metricIteratedCovDeriv (g_tilde τ) 1 0 (h τ) = h τ :=
          metricIteratedCovDeriv_zero (g_tilde τ) 1 (h τ)
        change metricCovFormNormSq (g_tilde τ) 1 (metricIteratedCovDeriv (g_tilde τ) 1 0 (h τ)) x ≤
          C₀ * Real.exp (-δ₀ * τ₁)
        rw [h0]
        exact le_trans (hbd0 τ hτ x)
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC₀.le)
    | succ m =>
        obtain ⟨M_s, hM_s, hM_bd⟩ := hshi_all (m + 1)
        refine ⟨4 * M_s, by positivity, fun τ hτ x ↦ ?_⟩
        have heq : metricIteratedCovDeriv (g_tilde τ) 1 (m + 1) (h τ) =
            fun y ↦ (-2 : ℝ) • metricIteratedRicci (g_tilde τ) (m + 1) y :=
          funext fun y ↦ metricIteratedCovDeriv_sub_two_ricci_eq (g_tilde τ) m y
        rw [heq]
        have hnsq : metricCovFormNormSq (g_tilde τ) (1 + (m + 1))
            (fun y ↦ (-2 : ℝ) • metricIteratedRicci (g_tilde τ) (m + 1) y) x =
            4 * metricIteratedRicciNormSq (g_tilde τ) (m + 1) x := by
          let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
            ⟨(g_tilde τ).toRiemannianMetric⟩
          rw [metricCovFormNormSq_eq (g_tilde τ) (1 + (m + 1)),
            metricIteratedRicciNormSq_eq_covFormNormSq (g_tilde τ) (fun _ _ _ ↦ rfl),
            metricIteratedRicci_eq_iteratedRicci (g_tilde τ) (fun _ _ _ ↦ rfl),
            covFormNormSq_smul]
          norm_num
        rw [hnsq]
        linarith [hM_bd τ (le_trans hτ₀_le_τ₁ hτ) x]
  have hh_exp := metricCovFormNormSq_iteratedCovDeriv_exp_decay (by omega) hh_sm hh_decay0 hh_bdd
  -- Step 3: Invoke `exists_smooth_limit_metric_of_exp_decay` and pass `h → 0` to the limit!
  obtain ⟨g_inf, hlim_g, hlim_ric, hlim_scal⟩ :=
    exists_smooth_limit_metric_of_exp_decay hτ_open_lt₁ hg_tilde_sm hderiv_tilde hh_sm hh_exp
  obtain ⟨C₀, hC₀, δ₀, hδ₀, hbd0⟩ := hh_decay0
  have heinstein (x : M) (u v : TangentSpace I x) :
      metricRicciCLM g_inf x u v = (1 / 2 : ℝ) * g_inf.inner x u v := by
    have hlim_h : Tendsto (fun τ ↦ h τ x u v) atTop
        (𝓝 (g_inf.inner x u v - 2 * metricRicciCLM g_inf x u v)) := by
      have heq : (fun τ ↦ h τ x u v) =
          fun τ ↦ (g_tilde τ).inner x u v - 2 * metricRicciCLM (g_tilde τ) x u v :=
        funext fun τ ↦ by simp [h]
      rw [heq]
      exact (hlim_g x u v).sub ((hlim_ric x u v).const_mul 2)
    have hlim_zero : Tendsto (fun τ ↦ h τ x u v) atTop (𝓝 0) := by
      have hbound : ∀ᶠ τ in atTop, ‖h τ x u v‖ ≤
          Real.sqrt (C₀ * Real.exp (-δ₀ * τ)) *
            (Real.sqrt ((g_tilde τ).inner x u u) * Real.sqrt ((g_tilde τ).inner x v v)) := by
        filter_upwards [eventually_ge_atTop τ₁] with τ hτ
        rw [Real.norm_eq_abs]
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g_tilde τ).toRiemannianMetric⟩
        have hcs := abs_evalCov_le 1 (h τ x) ![u, v]
        have hlhs : evalCov I M 1 (h τ x) ![u, v] = h τ x u v := by
          rw [evalCov_succ, evalCov_zero]; rfl
        have hprod : ∏ k : Fin 2, ‖![u, v] k‖ =
            Real.sqrt ((g_tilde τ).inner x u u) * Real.sqrt ((g_tilde τ).inner x v v) := by
          simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hnorm (w : TangentSpace I x) : ‖w‖ = Real.sqrt ((g_tilde τ).inner x w w) := by
            change ‖w‖ = Real.sqrt (inner ℝ w w)
            rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
          rw [hnorm u, hnorm v]
        have hnsq : covFormNormSq I M 1 (h τ x) ≤ C₀ * Real.exp (-δ₀ * τ) := by
          have := hbd0 τ hτ x
          rwa [metricCovFormNormSq_eq (g_tilde τ) 1 (h τ) x] at this
        rw [hlhs, hprod] at hcs
        exact le_trans hcs (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnsq) (by positivity))
      have hrhs_zero : Tendsto (fun τ ↦ Real.sqrt (C₀ * Real.exp (-δ₀ * τ)) *
          (Real.sqrt ((g_tilde τ).inner x u u) * Real.sqrt ((g_tilde τ).inner x v v))) atTop
          (𝓝 0) := by
        have hsq0 : Tendsto (fun τ ↦ Real.sqrt (C₀ * Real.exp (-δ₀ * τ))) atTop (𝓝 0) := by
          have hexp0 : Tendsto (fun τ ↦ C₀ * Real.exp (-δ₀ * τ)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
              (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ₀))).const_mul C₀
          simpa only [Function.comp_def, Real.sqrt_zero] using
            (Real.continuous_sqrt.tendsto 0).comp hexp0
        simpa only [Function.comp_def, zero_mul] using hsq0.mul
          (((Real.continuous_sqrt.tendsto _).comp (hlim_g x u u)).mul
            ((Real.continuous_sqrt.tendsto _).comp (hlim_g x v v)))
      exact squeeze_zero_norm' hbound hrhs_zero
    linarith [tendsto_nhds_unique hlim_h hlim_zero]
  exact ⟨g_inf, hlim_g, hlim_ric, hlim_scal, heinstein⟩

/-- **Hamilton's 1982 Positive-Ricci 3-Manifold Convergence to a Spherical Space Form**:
given a smooth 3D Ricci flow on `[0, T_max)` (`T_max > 0`) on a compact connected boundaryless
Hausdorff smooth 3-manifold `M` starting from strictly positive Ricci curvature and experiencing
scalar curvature blowup as `t → T_max⁻`, `M` admits a smooth metric `g₁` of constant sectional
curvature `1` and a smooth spherical space form covering `p : S³ → M` by a finite subgroup
`Γ ≤ Isom(S³)` acting freely. -/
theorem hamilton_ricci_flow_spherical_space_form_three [ConnectedSpace M]
    (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T_max : ℝ} (hT : 0 < T_max) (hg : IsSmoothRicciFlowOn g (Ico 0 T_max))
    (hRic0 : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < metricRicciCLM (g 0) x v v)
    (hblowup : ∀ K : ℝ, ∃ t ∈ Ico 0 T_max, ∃ x : M, K < metricScalarCurvature (g t) x) :
    ∃ (g₁ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      (Γ : Subgroup (Isom (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
      (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      g₁.IsConstantCurvatureTensor 1 ∧ Finite Γ ∧
      IsCancelSMul Γ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      IsCoveringMap p ∧ Function.Surjective p ∧
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₁.toRiemannianMetric⟩;
        IsLocalRiemannianIsometry (𝓡 3) I p) ∧
      (∀ x y, p x = p y ↔
        MulAction.orbitRel Γ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x y) := by
  obtain ⟨g_inf, _, _, _, heinstein⟩ :=
    hamilton_ricci_flow_converges_to_einstein_three hdim hT hg hRic0 hblowup
  refine exists_spherical_covering_of_einstein_pos_three hdim g_inf (c := 1 / 2) (by norm_num) ?_
  intro _ x u v
  have h := heinstein x u v
  rw [metricRicciCLM_eq_ricciTensorCLM g_inf (fun _ _ _ ↦ rfl) x, ricciTensorCLM_apply] at h
  exact h

end MainConvergence

end TauCeti.Manifold
