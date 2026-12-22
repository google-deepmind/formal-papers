module

public import PaperLib.Probability.SteinMethod.MultivariateNormal
public import PaperLib.Statistics.Asymptotic.StochasticEquicontinuityExt
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Euclidean Hessian Calculus, Bahadur Representation, and Extremum-Estimator Normality

This module develops coordinatewise Euclidean Hessian mean-value calculus, root-rate Bahadur
linearizations (including two-sequence difference expansions for bootstrap extremum estimators),
and sandwich Gaussian asymptotic normality following Whitney K. Newey and Daniel McFadden (1994,
*Handbook of Econometrics*, Vol. IV, Ch. 36, Theorem 3.1):

1. **Euclidean gradient and Hessian calculus**: interior extremum stationarity for Mathlib's Riesz
   gradient `gradient`, coordinatewise Lagrange mean-value expansion along segments for
   `ProbabilityTheory.euclidHessianMatrix` without `C²` regularity, and symmetry for twice
   Fréchet-differentiable criteria.
2. **Bahadur representation and sandwich normality**: linear Bahadur representation and two-sequence
   bootstrap difference expansion, and multivariate Gaussian sandwich asymptotic normality
   `(H_lim θ₀)⁻¹ * Σ_mat * ((H_lim θ₀)⁻¹)ᵀ`.
3. **Non-vacuity and boundary sharpness**: an active two-dimensional quadratic extremum-estimator
   normality witness and a one-dimensional half-line boundary counterexample refuting Gaussian
   asymptotic normality when `θ₀ ∉ interior Θ`.

## Main declarations

* `ProbabilityTheory.gradient_eq_zero_of_isLocalMin`,
  `ProbabilityTheory.gradient_eq_zero_of_isLocalMax`,
  `ProbabilityTheory.gradient_eq_zero_of_isMinOn_of_mem_interior`,
  `ProbabilityTheory.gradient_eq_zero_of_isMaxOn_of_mem_interior`,
  `ProbabilityTheory.exists_euclidHessianMatrix_mvt_segment`,
  `ProbabilityTheory.exists_euclidHessianMatrix_mvt_ball`,
  `ProbabilityTheory.isSymm_euclidHessianMatrix_of_eventually`.
* `ProbabilityTheory.tendsto_prob_bahadur_mEstimator_of_rate`,
  `ProbabilityTheory.tendsto_prob_bahadur_mEstimator`,
  `ProbabilityTheory.tendsto_prob_bahadur_mEstimator_opNorm`,
  `ProbabilityTheory.tendsto_prob_bahadur_sub_of_bahadur`,
  `ProbabilityTheory.tendsto_prob_bahadur_sub_mEstimator`,
  `ProbabilityTheory.tendstoInDistribution_mEstimator_of_rate`,
  `ProbabilityTheory.tendstoInDistribution_mEstimator_multivariateGaussian`,
  `ProbabilityTheory.tendstoInDistribution_mEstimator_opNorm_multivariateGaussian`,
  `ProbabilityTheory.tendstoInDistribution_mEstimator_symm_multivariateGaussian`,
  `ProbabilityTheory.tendstoInDistribution_mEstimator_isMinOn_multivariateGaussian`,
  `ProbabilityTheory.tendstoInDistribution_mEstimator_isMaxOn_multivariateGaussian`.
* `ProbabilityTheory.exists_quadratic_mEstimator_normality_witness`,
  `ProbabilityTheory.exists_boundary_mEstimator_nonGaussian_counterexample`.

## References

* Polina Arsenteva, Mohamed Amine Benadjaoud, Hervé Cardot, *Bootstrap inference for linear
  regression between variables that are never jointly observed: application in in vivo
  experiments*, arXiv:2403.00140 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Euclidean Gradient Stationarity, Coordinatewise Hessian MVT, and Symmetry -/

section EuclidCalculus

variable {κ : Type*} [Fintype κ]

/-- At any local minimum `θ` of `f : EuclideanSpace ℝ κ → ℝ`, `gradient f θ = 0`. -/
theorem gradient_eq_zero_of_isLocalMin {f : EuclideanSpace ℝ κ → ℝ}
    {θ : EuclideanSpace ℝ κ} (h : IsLocalMin f θ) :
    gradient f θ = 0 :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)).injective (by simp [h.fderiv_eq_zero])

/-- At any local maximum `θ` of `f : EuclideanSpace ℝ κ → ℝ`, `gradient f θ = 0`. -/
theorem gradient_eq_zero_of_isLocalMax {f : EuclideanSpace ℝ κ → ℝ}
    {θ : EuclideanSpace ℝ κ} (h : IsLocalMax f θ) :
    gradient f θ = 0 :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)).injective (by simp [h.fderiv_eq_zero])

/-- If `θ ∈ interior Θ` minimizes `f` on `Θ`, then `gradient f θ = 0`. -/
theorem gradient_eq_zero_of_isMinOn_of_mem_interior {f : EuclideanSpace ℝ κ → ℝ}
    {Θ : Set (EuclideanSpace ℝ κ)} {θ : EuclideanSpace ℝ κ}
    (hmem : θ ∈ interior Θ) (hmin : ∀ x ∈ Θ, f θ ≤ f x) :
    gradient f θ = 0 :=
  gradient_eq_zero_of_isLocalMin
    (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hmem) hmin)

/-- If `θ ∈ interior Θ` maximizes `f` on `Θ`, then `gradient f θ = 0`. -/
theorem gradient_eq_zero_of_isMaxOn_of_mem_interior {f : EuclideanSpace ℝ κ → ℝ}
    {Θ : Set (EuclideanSpace ℝ κ)} {θ : EuclideanSpace ℝ κ}
    (hmem : θ ∈ interior Θ) (hmax : ∀ x ∈ Θ, f x ≤ f θ) :
    gradient f θ = 0 :=
  gradient_eq_zero_of_isLocalMax
    (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hmem) hmax)

section DecidableCoords

variable [DecidableEq κ]

omit [DecidableEq κ] in
private lemma differentiableAt_gradient_of_forall_coord {f : EuclideanSpace ℝ κ → ℝ}
    {x : EuclideanSpace ℝ κ}
    (hgrad : ∀ j : κ, DifferentiableAt ℝ (fun y ↦ gradient f y j) x) :
    DifferentiableAt ℝ (gradient f) x := by
  let toEuclid : (κ → ℝ) →L[ℝ] EuclideanSpace ℝ κ :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := PiLp.continuous_toLp 2 _ }
  have heq : gradient f = toEuclid ∘ fun y j ↦ gradient f y j := rfl
  rw [heq]
  exact toEuclid.differentiableAt.comp x (differentiableAt_pi.mpr hgrad)

private lemma fderiv_coord_gradient_eq_euclidHessianMatrix {f : EuclideanSpace ℝ κ → ℝ}
    {x : EuclideanSpace ℝ κ}
    (hgrad : ∀ j : κ, DifferentiableAt ℝ (fun y ↦ gradient f y j) x) (j m : κ) :
    fderiv ℝ (fun y ↦ gradient f y j) x (EuclideanSpace.single m 1) =
      euclidHessianMatrix f x j m := by
  have hd : DifferentiableAt ℝ (gradient f) x :=
    differentiableAt_gradient_of_forall_coord hgrad
  have hcomp : (fun y ↦ gradient f y j) = EuclideanSpace.proj (𝕜 := ℝ) j ∘ gradient f := rfl
  rw [hcomp, ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hd.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, euclidHessianMatrix_apply]

private lemma euclidean_eq_sum_single (v : EuclideanSpace ℝ κ) :
    v = ∑ m : κ, v m • EuclideanSpace.single m (1 : ℝ) := by
  ext k
  simp [EuclideanSpace.single, Pi.single_apply]

/-- **Coordinatewise Euclidean Hessian mean-value expansion along a segment**: if each coordinate
`x ↦ gradient f x j` is Fréchet differentiable at every point of `segment ℝ θ₀ θ`, then there
exist intermediate points `θBar : κ → EuclideanSpace ℝ κ` on `segment ℝ θ₀ θ` satisfying
`dist (θBar j) θ₀ ≤ dist θ θ₀` and
`gradient f θ - gradient f θ₀ =
(Matrix.of fun j m ↦ euclidHessianMatrix f (θBar j) j m).toEuclideanLin (θ - θ₀)`. -/
theorem exists_euclidHessianMatrix_mvt_segment {f : EuclideanSpace ℝ κ → ℝ}
    {θ₀ θ : EuclideanSpace ℝ κ}
    (hgrad : ∀ j : κ, ∀ x ∈ segment ℝ θ₀ θ, DifferentiableAt ℝ (fun y ↦ gradient f y j) x) :
    ∃ θBar : κ → EuclideanSpace ℝ κ,
      (∀ j, θBar j ∈ segment ℝ θ₀ θ ∧ dist (θBar j) θ₀ ≤ dist θ θ₀) ∧
      gradient f θ - gradient f θ₀ =
        (Matrix.of fun j m ↦ euclidHessianMatrix f (θBar j) j m).toEuclideanLin (θ - θ₀) := by
  let γ : ℝ → EuclideanSpace ℝ κ := fun t ↦ θ₀ + t • (θ - θ₀)
  have hγ_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t ∈ segment ℝ θ₀ θ := by
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have hγ_dist {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : dist (γ t) θ₀ ≤ dist θ θ₀ := by
    dsimp [γ]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
    exact mul_le_of_le_one_left dist_nonneg ht.2
  have hγ_deriv (t : ℝ) : HasDerivAt γ (θ - θ₀) t := by
    convert ((hasDerivAt_id' t).smul_const (θ - θ₀)).const_add θ₀
    exact (one_smul ℝ (θ - θ₀)).symm
  have hex (j : κ) : ∃ x ∈ segment ℝ θ₀ θ, dist x θ₀ ≤ dist θ θ₀ ∧
      gradient f θ j - gradient f θ₀ j =
        ∑ m : κ, euclidHessianMatrix f x j m * (θ - θ₀) m := by
    let g : ℝ → ℝ := fun t ↦ gradient f (γ t) j
    let g' : ℝ → ℝ := fun t ↦ fderiv ℝ (fun y ↦ gradient f y j) (γ t) (θ - θ₀)
    have hderiv_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt g (g' t) t :=
      (hgrad j (γ t) (hγ_mem ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hcont : ContinuousOn g (Set.Icc 0 1) := fun t ht ↦
      (hderiv_Icc ht).continuousAt.continuousWithinAt
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hcont
      fun t ht ↦ hderiv_Icc (Set.Ioo_subset_Icc_self ht)
    have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    refine ⟨γ t, hγ_mem ht_Icc, hγ_dist ht_Icc, ?_⟩
    have hg0 : g 0 = gradient f θ₀ j := by simp [g, γ]
    have hg1 : g 1 = gradient f θ j := by simp [g, γ]
    rw [hg0, hg1, sub_zero, div_one] at hslope
    rw [← hslope]
    dsimp [g']
    conv_lhs => rw [euclidean_eq_sum_single (θ - θ₀)]
    rw [map_sum]
    have hgrad_γ : ∀ j' : κ, DifferentiableAt ℝ (fun y ↦ gradient f y j') (γ t) :=
      fun j' ↦ hgrad j' (γ t) (hγ_mem ht_Icc)
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm,
      fderiv_coord_gradient_eq_euclidHessianMatrix hgrad_γ j m, PiLp.sub_apply]
  choose θBar hmem hdist hcoord using hex
  refine ⟨θBar, fun j ↦ ⟨hmem j, hdist j⟩, ?_⟩
  ext j
  rw [PiLp.sub_apply, hcoord j, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
    Matrix.toEuclideanCLM_apply_apply]
  simp

/-- **Coordinatewise Euclidean Hessian mean-value expansion on an open ball**: if each coordinate
`x ↦ gradient f x j` is differentiable on `Metric.ball θ₀ r` (`0 < r`), then for every
`θ ∈ Metric.ball θ₀ r` there exist intermediate points `θBar j ∈ segment ℝ θ₀ θ ∩ Metric.ball θ₀ r`
satisfying the exact matrix mean-value identity. -/
theorem exists_euclidHessianMatrix_mvt_ball {f : EuclideanSpace ℝ κ → ℝ}
    {θ₀ θ : EuclideanSpace ℝ κ} {r : ℝ} (hr : 0 < r) (hθ : θ ∈ Metric.ball θ₀ r)
    (hgrad : ∀ j : κ, DifferentiableOn ℝ (fun y ↦ gradient f y j) (Metric.ball θ₀ r)) :
    ∃ θBar : κ → EuclideanSpace ℝ κ,
      (∀ j, θBar j ∈ segment ℝ θ₀ θ ∧ dist (θBar j) θ₀ ≤ dist θ θ₀ ∧
        θBar j ∈ Metric.ball θ₀ r) ∧
      gradient f θ - gradient f θ₀ =
        (Matrix.of fun j m ↦ euclidHessianMatrix f (θBar j) j m).toEuclideanLin (θ - θ₀) := by
  have hseg_sub : segment ℝ θ₀ θ ⊆ Metric.ball θ₀ r :=
    (convex_ball θ₀ r).segment_subset (Metric.mem_ball_self hr) hθ
  obtain ⟨θBar, hbar, hmvt⟩ := exists_euclidHessianMatrix_mvt_segment fun j x hx ↦
    (hgrad j x (hseg_sub hx)).differentiableAt (Metric.isOpen_ball.mem_nhds (hseg_sub hx))
  exact ⟨θBar, fun j ↦ ⟨(hbar j).1, (hbar j).2, hseg_sub (hbar j).1⟩, hmvt⟩

/-- **Symmetry of `euclidHessianMatrix` for twice Fréchet-differentiable functions**: if `f` is
Fréchet differentiable on a neighborhood of `x` and `fderiv ℝ f` is Fréchet differentiable at `x`,
then `euclidHessianMatrix f x` is symmetric. -/
theorem isSymm_euclidHessianMatrix_of_eventually {f : EuclideanSpace ℝ κ → ℝ}
    {x : EuclideanSpace ℝ κ} (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hf2 : DifferentiableAt ℝ (fderiv ℝ f) x) :
    (euclidHessianMatrix f x).IsSymm := by
  ext j m
  rw [Matrix.transpose_apply]
  have hcoord (k : κ) : (fun y ↦ gradient f y k) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)) ∘ fderiv ℝ f := by
    ext y
    rw [Function.comp_apply, ContinuousLinearMap.apply_apply,
      TauCeti.gradient_apply_eq_fderiv_apply_single]
  have hgrad_diff (k : κ) : DifferentiableAt ℝ (fun y ↦ gradient f y k) x := by
    rw [hcoord k]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).differentiableAt.comp
      x hf2
  have heval (k n : κ) :
      euclidHessianMatrix f x k n =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single n 1) (EuclideanSpace.single k 1) := by
    let Lk : (EuclideanSpace ℝ κ →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)
    rw [← fderiv_coord_gradient_eq_euclidHessianMatrix hgrad_diff k n, hcoord k]
    exact DFunLike.congr_fun (Lk.hasFDerivAt.comp x hf2.hasFDerivAt).fderiv
      (EuclideanSpace.single n 1)
  rw [heval m j, heval j m]
  exact second_derivative_symmetric_of_eventually_of_real
    (hf.mono fun _ hy ↦ hy.hasFDerivAt) hf2.hasFDerivAt _ _

end DecidableCoords

end EuclidCalculus

/-! ### 2. Bahadur Representation, Bootstrap Difference, and Newey–McFadden Asymptotic Normality -/

section BahadurAndNormality

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Operator-norm bound on `Matrix.toEuclideanCLM` from an entrywise uniform bound. -/
private lemma opNorm_toEuclideanCLM_le_of_entry_le {D : Matrix κ κ ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hD : ∀ j m : κ, |D j m| ≤ c) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ ≤ (Fintype.card κ : ℝ) * c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hcoord_sq (j : κ) : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) D v) j‖ ^ 2 ≤
      (Fintype.card κ : ℝ) * c ^ 2 * ‖v‖ ^ 2 := by
    rw [Matrix.toEuclideanCLM_apply_apply, Real.norm_eq_abs, sq_abs]
    have hcs : (∑ m : κ, D j m * v m) ^ 2 ≤
        (∑ m : κ, D j m ^ 2) * (∑ m : κ, v m ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ D j m) (fun m ↦ v m)
    have hDsq : ∑ m : κ, D j m ^ 2 ≤ (Fintype.card κ : ℝ) * c ^ 2 := by
      calc ∑ m : κ, D j m ^ 2
          ≤ ∑ _m : κ, c ^ 2 := Finset.sum_le_sum fun m _ ↦ by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hD j m) 2
        _ = (Fintype.card κ : ℝ) * c ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hvsq : ∑ m : κ, v m ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    rw [hvsq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hDsq (sq_nonneg ‖v‖))
  rw [PiLp.norm_eq_of_L2]
  have hsum : ∑ j : κ, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) D v) j‖ ^ 2 ≤
      ((Fintype.card κ : ℝ) * c * ‖v‖) ^ 2 := by
    calc ∑ j : κ, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) D v) j‖ ^ 2
        ≤ ∑ _j : κ, (Fintype.card κ : ℝ) * c ^ 2 * ‖v‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcoord_sq j
      _ = (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ) * c ^ 2 * ‖v‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((Fintype.card κ : ℝ) * c * ‖v‖) ^ 2 := by ring
  calc √(∑ j : κ, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) D v) j‖ ^ 2)
      ≤ √(((Fintype.card κ : ℝ) * c * ‖v‖) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = (Fintype.card κ : ℝ) * c * ‖v‖ := Real.sqrt_sq (by positivity)

/-- Entrywise absolute value is bounded by the matrix norm (in the `Matrix` normed space instance
or the Euclidean operator norm). -/
private lemma abs_entry_le_opNorm_toEuclideanCLM (A : Matrix κ κ ℝ) (j m : κ) :
    |A j m| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by
  have heval : Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single m 1) j = A j m := by
    rw [Matrix.toEuclideanCLM_apply_apply]
    simp [EuclideanSpace.single, PiLp.single_apply]
  rw [← heval, ← Real.norm_eq_abs]
  calc ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single m 1)) j‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single m 1)‖ := PiLp.norm_apply_le _ j
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖EuclideanSpace.single m (1 : ℝ)‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ := by simp

/-- Four-way union probability bound under finite measures. -/
private lemma measureReal_quad_union_lt_of_subset {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsFiniteMeasure μ] {A B₁ B₂ B₃ B₄ : Set Ω₀} {η : ℝ}
    (hsub : A ⊆ (B₁ ∪ B₂) ∪ (B₃ ∪ B₄))
    (h₁ : μ.real B₁ < η / 4) (h₂ : μ.real B₂ < η / 4)
    (h₃ : μ.real B₃ < η / 4) (h₄ : μ.real B₄ < η / 4) :
    μ.real A < η := by
  calc μ.real A
      ≤ μ.real ((B₁ ∪ B₂) ∪ (B₃ ∪ B₄)) := measureReal_mono hsub
    _ ≤ μ.real (B₁ ∪ B₂) + μ.real (B₃ ∪ B₄) := measureReal_union_le _ _
    _ ≤ (μ.real B₁ + μ.real B₂) + (μ.real B₃ + μ.real B₄) :=
        add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)
    _ < (η / 4 + η / 4) + (η / 4 + η / 4) := add_lt_add (add_lt_add h₁ h₂) (add_lt_add h₃ h₄)
    _ = η := by ring

/-- **Linear Bahadur representation for twice-differentiable Euclidean $M$-estimators (general
rate `r`)**: if `θ₀ ∈ interior Θ`, `N_nhd ∈ 𝓝 θ₀`, `θHat → θ₀` in probability, eventually on
`interior Θ ∩ interior N_nhd` the sample gradient vanishes at `θHat` and is differentiable on
`interior N_nhd`, the scaled score `r i • gradient (Q i ω) θ₀` is `O_P(1)`, `H_lim` is continuous
at `θ₀` with nonsingular `H_lim θ₀`, and `euclidHessianMatrix (Q i ω) θ` converges entrywise
uniformly in probability to `H_lim θ` on `N_nhd`, then
`r i • (θHat i ω - θ₀) + (H_lim θ₀)⁻¹.toEuclideanLin (r i • gradient (Q i ω) θ₀) → 0`
in `(P i).real`-probability. -/
theorem tendsto_prob_bahadur_mEstimator_of_rate
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {Θ N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q : (i : ι) → Ω i → EuclideanSpace ℝ κ → ℝ}
    {θHat : (i : ι) → Ω i → EuclideanSpace ℝ κ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ} {r : ι → ℝ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θHat i ω - θ₀‖}) l (𝓝 0))
    (hfoc : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ interior Θ ∩ interior N_nhd →
      gradient (Q i ω) (θHat i ω) = 0)
    (hdiff : ∀ᶠ i in l, ∀ ω, ∀ j : κ,
      DifferentiableOn ℝ (fun x ↦ gradient (Q i ω) x j) (interior N_nhd))
    (hscore_tight : IsTightInProb l P (fun i ω ↦ ‖r i • gradient (Q i ω) θ₀‖))
    (hH_cont : ContinuousAt H_lim θ₀) (hH_unit : IsUnit (H_lim θ₀).det)
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ∃ θ ∈ N_nhd, ∃ j m : κ, ε ≤ |euclidHessianMatrix (Q i ω) θ j m - H_lim θ j m|}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • (θHat i ω - θ₀) +
      (H_lim θ₀)⁻¹.toEuclideanLin (r i • gradient (Q i ω) θ₀)‖}) l (𝓝 0) := by
  by_cases hκ : IsEmpty κ
  · have hsub : Subsingleton (EuclideanSpace ℝ κ) := inferInstance
    have h0 (i : ι) (ω : Ω i) :
        r i • (θHat i ω - θ₀) + (H_lim θ₀)⁻¹.toEuclideanLin (r i • gradient (Q i ω) θ₀) = 0 :=
      Subsingleton.elim _ _
    have hemp (i : ι) : {ω : Ω i | ε ≤ (0 : ℝ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hle ↦ not_lt_of_ge hle hε
    simp_rw [h0, norm_zero, hemp, measureReal_empty]
    exact tendsto_const_nhds
  · have : Nonempty κ := not_isEmpty_iff.mp hκ
    have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let H₀ : Matrix κ κ ℝ := H_lim θ₀
    let L_inv : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ := Matrix.toEuclideanCLM (𝕜 := ℝ) H₀⁻¹
    have hL_inv_mul (x : EuclideanSpace ℝ κ) :
        L_inv (Matrix.toEuclideanCLM (𝕜 := ℝ) H₀ x) = x := by
      have hmul : H₀⁻¹ * H₀ = 1 := Matrix.nonsing_inv_mul H₀ hH_unit
      change Matrix.toEuclideanCLM (𝕜 := ℝ) H₀⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) H₀ x) = x
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hmul,
        map_one, one_apply_eq_self]
    let C : ℝ := ‖L_inv‖ + 1
    have hC_pos : 0 < C := by positivity
    have hL_inv_le : ‖L_inv‖ ≤ C := by dsimp [C]; linarith
    have hNhds_inter : interior Θ ∩ interior N_nhd ∈ 𝓝 θ₀ :=
      Filter.inter_mem (isOpen_interior.mem_nhds hθ₀_int)
        (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hN_nhd))
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hNhds_inter
    rw [Metric.tendsto_nhds]
    intro η hη
    have hη4 : 0 < η / 4 := by positivity
    obtain ⟨M, hM_pos, hev_score⟩ := isTightInProb_iff.mp hscore_tight (η / 4) hη4
    let τ : ℝ := min (1 / (4 * C * (Fintype.card κ : ℝ)))
      (ε / (8 * C ^ 2 * (Fintype.card κ : ℝ) * M))
    have hτ_pos : 0 < τ := lt_min (by positivity) (by positivity)
    have hH_entry_cont (j m : κ) : ContinuousAt (fun θ ↦ H_lim θ j m) θ₀ :=
      (continuous_apply m).continuousAt.comp
        ((continuous_apply (A := fun _ : κ ↦ κ → ℝ) j).continuousAt.comp hH_cont)
    have hev_H_close : ∀ᶠ θ in 𝓝 θ₀, ∀ j m : κ, |H_lim θ j m - H₀ j m| < τ := by
      refine Filter.eventually_all.mpr fun j ↦ Filter.eventually_all.mpr fun m ↦ ?_
      exact (Metric.tendsto_nhds.mp (hH_entry_cont j m) τ hτ_pos).mono fun θ hθ ↦ by
        simpa [Real.dist_eq, H₀] using hθ
    obtain ⟨r₁, hr₁_pos, hr₁_close⟩ := Metric.eventually_nhds_iff.mp hev_H_close
    let r_use : ℝ := min r₀ r₁
    have hr_use_pos : 0 < r_use := lt_min hr₀_pos hr₁_pos
    filter_upwards [hfoc, hdiff, hev_score,
      (hθ_cons r_use hr_use_pos).eventually (gt_mem_nhds hη4),
      (hH_unif τ hτ_pos).eventually (gt_mem_nhds hη4)]
      with i hfoc_i hdiff_i hi_score hi_θ hi_H
    have hsub : {ω : Ω i | ε ≤ ‖r i • (θHat i ω - θ₀) +
          H₀⁻¹.toEuclideanLin (r i • gradient (Q i ω) θ₀)‖} ⊆
        ({ω | M < |‖r i • gradient (Q i ω) θ₀‖|} ∪ {ω | r_use ≤ ‖θHat i ω - θ₀‖}) ∪
        ({ω | ∃ θ ∈ N_nhd, ∃ j m : κ,
          τ ≤ |euclidHessianMatrix (Q i ω) θ j m - H_lim θ j m|} ∪ ∅) := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_empty_iff_false, or_false] at hω ⊢
      by_contra! hgood
      obtain ⟨⟨hscore_le, hθ_lt⟩, hH_lt⟩ := hgood
      rw [abs_norm] at hscore_le
      have hθ_ball : θHat i ω ∈ Metric.ball θ₀ r_use := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hθ_lt
      have hball_sub_r0 : Metric.ball θ₀ r_use ⊆ Metric.ball θ₀ r₀ :=
        Metric.ball_subset_ball (min_le_left _ _)
      have hball_sub_int : Metric.ball θ₀ r_use ⊆ interior Θ ∩ interior N_nhd :=
        hball_sub_r0.trans hr₀_sub
      have hgrad_hat : gradient (Q i ω) (θHat i ω) = 0 := hfoc_i ω (hball_sub_int hθ_ball)
      have hgrad_diff_ball (j : κ) :
          DifferentiableOn ℝ (fun x ↦ gradient (Q i ω) x j) (Metric.ball θ₀ r_use) :=
        (hdiff_i ω j).mono (hball_sub_int.trans inter_subset_right)
      obtain ⟨θBar, hbar, hmvt⟩ :=
        exists_euclidHessianMatrix_mvt_ball hr_use_pos hθ_ball hgrad_diff_ball
      let HBar : Matrix κ κ ℝ := Matrix.of fun j m ↦ euclidHessianMatrix (Q i ω) (θBar j) j m
      have hdiff_entry (j m : κ) : |(HBar - H₀) j m| ≤ 2 * τ := by
        have hbar_ball : θBar j ∈ Metric.ball θ₀ r_use := (hbar j).2.2
        have hbar_N : θBar j ∈ N_nhd := interior_subset (hball_sub_int hbar_ball).2
        have hbar_r1 : dist (θBar j) θ₀ < r₁ :=
          (Metric.mem_ball.mp hbar_ball).trans_le (min_le_right _ _)
        have h1 : |euclidHessianMatrix (Q i ω) (θBar j) j m - H_lim (θBar j) j m| < τ :=
          hH_lt (θBar j) hbar_N j m
        have h2 : |H_lim (θBar j) j m - H₀ j m| < τ := hr₁_close hbar_r1 j m
        have htri : |HBar j m - H₀ j m| ≤
            |euclidHessianMatrix (Q i ω) (θBar j) j m - H_lim (θBar j) j m| +
              |H_lim (θBar j) j m - H₀ j m| := by
          dsimp [HBar]
          calc |euclidHessianMatrix (Q i ω) (θBar j) j m - H₀ j m|
              = |(euclidHessianMatrix (Q i ω) (θBar j) j m - H_lim (θBar j) j m) +
                  (H_lim (θBar j) j m - H₀ j m)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        simp only [Matrix.sub_apply]
        linarith
      have hD_op : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (HBar - H₀)‖ ≤
          (Fintype.card κ : ℝ) * (2 * τ) :=
        opNorm_toEuclideanCLM_le_of_entry_le (by positivity) hdiff_entry
      let u : EuclideanSpace ℝ κ := r i • (θHat i ω - θ₀)
      let s : EuclideanSpace ℝ κ := r i • gradient (Q i ω) θ₀
      have hHBar_u : Matrix.toEuclideanCLM (𝕜 := ℝ) HBar u = -s := by
        have hneg : Matrix.toEuclideanCLM (𝕜 := ℝ) HBar (θHat i ω - θ₀) =
            -gradient (Q i ω) θ₀ := by
          rw [Matrix.toEuclideanCLM_apply, ← hmvt, hgrad_hat, zero_sub]
        dsimp [u, s]
        rw [map_smul, hneg, smul_neg]
      have hid : u + L_inv s = -L_inv (Matrix.toEuclideanCLM (𝕜 := ℝ) (HBar - H₀) u) := by
        have hsplit : Matrix.toEuclideanCLM (𝕜 := ℝ) H₀ u + s =
            -Matrix.toEuclideanCLM (𝕜 := ℝ) (HBar - H₀) u := by
          rw [map_sub, sub_apply, hHBar_u]
          abel
        have h1 := congrArg L_inv hsplit
        rw [map_add, hL_inv_mul, map_neg] at h1
        exact h1
      have hC_D_le_half : C * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (HBar - H₀)‖ ≤ 1 / 2 := by
        have hτ1 : τ ≤ 1 / (4 * C * (Fintype.card κ : ℝ)) := min_le_left _ _
        calc C * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (HBar - H₀)‖
            ≤ C * ((Fintype.card κ : ℝ) * (2 * τ)) := mul_le_mul_of_nonneg_left hD_op hC_pos.le
          _ ≤ C * ((Fintype.card κ : ℝ) * (2 * (1 / (4 * C * (Fintype.card κ : ℝ))))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ1 (by norm_num))
                  hcard_pos.le) hC_pos.le
          _ = 1 / 2 := by field_simp [hC_pos.ne', hcard_pos.ne']; ring
      have hrem_u : ‖u + L_inv s‖ ≤ C * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (HBar - H₀)‖ * ‖u‖ := by
        rw [hid, norm_neg]
        calc ‖L_inv (Matrix.toEuclideanCLM (𝕜 := ℝ) (HBar - H₀) u)‖
            ≤ ‖L_inv‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (HBar - H₀) u‖ := L_inv.le_opNorm _
          _ ≤ C * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (HBar - H₀)‖ * ‖u‖) :=
              mul_le_mul hL_inv_le ((Matrix.toEuclideanCLM (𝕜 := ℝ) (HBar - H₀)).le_opNorm u)
                (norm_nonneg _) hC_pos.le
          _ = C * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (HBar - H₀)‖ * ‖u‖ := by ring
      have hu_le : ‖u‖ ≤ 2 * C * M := by
        have htri : ‖u‖ ≤ ‖u + L_inv s‖ + ‖L_inv s‖ := by
          have := norm_sub_le (u + L_inv s) (L_inv s)
          simpa using this
        have hLs : ‖L_inv s‖ ≤ C * M :=
          (L_inv.le_opNorm s).trans (mul_le_mul hL_inv_le hscore_le (norm_nonneg _) hC_pos.le)
        have hhalf : ‖u + L_inv s‖ ≤ (1 / 2) * ‖u‖ :=
          hrem_u.trans (mul_le_mul_of_nonneg_right hC_D_le_half (norm_nonneg u))
        linarith
      have hrem_lt : ‖u + L_inv s‖ < ε := by
        have hτ2 : τ ≤ ε / (8 * C ^ 2 * (Fintype.card κ : ℝ) * M) := min_le_right _ _
        have hbound : C * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (HBar - H₀)‖ * ‖u‖ ≤ ε / 2 := by
          calc C * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (HBar - H₀)‖ * ‖u‖
              ≤ C * ((Fintype.card κ : ℝ) * (2 * τ)) * (2 * C * M) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hD_op hC_pos.le) hu_le
                  (norm_nonneg u) (by positivity)
            _ ≤ C * ((Fintype.card κ : ℝ) * (2 * (ε / (8 * C ^ 2 * (Fintype.card κ : ℝ) * M)))) *
                  (2 * C * M) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ2 (by norm_num))
                      hcard_pos.le) hC_pos.le) (by positivity)
            _ = ε / 2 := by field_simp [hC_pos.ne', hcard_pos.ne', hM_pos.ne']; ring
        linarith
      have heq_rem : r i • (θHat i ω - θ₀) +
          H₀⁻¹.toEuclideanLin (r i • gradient (Q i ω) θ₀) = u + L_inv s := by
        dsimp [u, s, L_inv]
        rw [Matrix.toEuclideanCLM_apply]
      rw [heq_rem] at hω
      exact not_lt_of_ge hω hrem_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    refine measureReal_quad_union_lt_of_subset hsub hi_score ?_ ?_ (by simpa using hη4)
    · simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hi_θ
    · simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hi_H

/-- **Root-`n` linear Bahadur representation for twice-differentiable Euclidean $M$-estimators**
(entrywise uniform Hessian convergence form). -/
theorem tendsto_prob_bahadur_mEstimator
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {Θ N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ κ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0))
    (hfoc : ∀ᶠ n in atTop, ∀ ω, θHat n ω ∈ interior Θ ∩ interior N_nhd →
      gradient (Q n ω) (θHat n ω) = 0)
    (hdiff : ∀ᶠ n in atTop, ∀ ω, ∀ j : κ,
      DifferentiableOn ℝ (fun x ↦ gradient (Q n ω) x j) (interior N_nhd))
    (hscore_tight : IsTightInProb atTop P (fun n ω ↦ ‖√(n : ℝ) • gradient (Q n ω) θ₀‖))
    (hH_cont : ContinuousAt H_lim θ₀) (hH_unit : IsUnit (H_lim θ₀).det)
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd, ∃ j m : κ, ε ≤ |euclidHessianMatrix (Q n ω) θ j m - H_lim θ j m|})
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖√(n : ℝ) • (θHat n ω - θ₀) +
      (H_lim θ₀)⁻¹.toEuclideanLin (√(n : ℝ) • gradient (Q n ω) θ₀)‖}) atTop (𝓝 0) :=
  tendsto_prob_bahadur_mEstimator_of_rate (r := fun n : ℕ ↦ √(n : ℝ))
    hθ₀_int hN_nhd hθ_cons hfoc hdiff hscore_tight hH_cont hH_unit hH_unif hε

/-- **Root-`n` linear Bahadur representation under Euclidean operator-norm Hessian convergence**
(`‖Matrix.toEuclideanCLM (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖ → 0` uniformly in probability on
`N_nhd`). -/
theorem tendsto_prob_bahadur_mEstimator_opNorm
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {Θ N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ κ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0))
    (hfoc : ∀ᶠ n in atTop, ∀ ω, θHat n ω ∈ interior Θ ∩ interior N_nhd →
      gradient (Q n ω) (θHat n ω) = 0)
    (hdiff : ∀ᶠ n in atTop, ∀ ω, ∀ j : κ,
      DifferentiableOn ℝ (fun x ↦ gradient (Q n ω) x j) (interior N_nhd))
    (hscore_tight : IsTightInProb atTop P (fun n ω ↦ ‖√(n : ℝ) • gradient (Q n ω) θ₀‖))
    (hH_cont : ContinuousAt H_lim θ₀) (hH_unit : IsUnit (H_lim θ₀).det)
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd,
        ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖})
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖√(n : ℝ) • (θHat n ω - θ₀) +
      (H_lim θ₀)⁻¹.toEuclideanLin (√(n : ℝ) • gradient (Q n ω) θ₀)‖}) atTop (𝓝 0) := by
  refine tendsto_prob_bahadur_mEstimator hθ₀_int hN_nhd hθ_cons hfoc hdiff hscore_tight hH_cont
    hH_unit (fun c hc ↦ ?_) hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono ?_) (hH_unif c hc)
  rintro ω ⟨θ, hθ, j, m, hge⟩
  refine ⟨θ, hθ, hge.trans ?_⟩
  simpa only [Matrix.sub_apply] using
    abs_entry_le_opNorm_toEuclideanCLM (euclidHessianMatrix (Q n ω) θ - H_lim θ) j m

/-- **Two-sequence Bahadur difference lemma**: subtracting two linear Bahadur representations with
common nonsingular limit Hessian `H₀` eliminates `θ₀` and yields the bootstrap/difference expansion
`r i • (θStar i ω - θHat i ω) + H₀⁻¹.toEuclideanLin (r i • (gStar i ω - gHat i ω)) → 0`
in `(P i).real`-probability. -/
theorem tendsto_prob_bahadur_sub_of_bahadur
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {θ₀ : EuclideanSpace ℝ κ} {H₀ : Matrix κ κ ℝ} {r : ι → ℝ}
    {θStar θHat gStar gHat : (i : ι) → Ω i → EuclideanSpace ℝ κ}
    (hStar : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θStar i ω - θ₀) + H₀⁻¹.toEuclideanLin (r i • gStar i ω)‖}) l (𝓝 0))
    (hHat : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θHat i ω - θ₀) + H₀⁻¹.toEuclideanLin (r i • gHat i ω)‖}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • (θStar i ω - θHat i ω) +
      H₀⁻¹.toEuclideanLin (r i • (gStar i ω - gHat i ω))‖}) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [(hStar (ε / 2) (half_pos hε)).eventually (gt_mem_nhds (half_pos hη)),
    (hHat (ε / 2) (half_pos hε)).eventually (gt_mem_nhds (half_pos hη))] with i hiStar hiHat
  have hsub : {ω : Ω i | ε ≤ ‖r i • (θStar i ω - θHat i ω) +
        H₀⁻¹.toEuclideanLin (r i • (gStar i ω - gHat i ω))‖} ⊆
      {ω | ε / 2 ≤ ‖r i • (θStar i ω - θ₀) + H₀⁻¹.toEuclideanLin (r i • gStar i ω)‖} ∪
      {ω | ε / 2 ≤ ‖r i • (θHat i ω - θ₀) + H₀⁻¹.toEuclideanLin (r i • gHat i ω)‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hgood
    have hid : r i • (θStar i ω - θHat i ω) + H₀⁻¹.toEuclideanLin (r i • (gStar i ω - gHat i ω)) =
        (r i • (θStar i ω - θ₀) + H₀⁻¹.toEuclideanLin (r i • gStar i ω)) -
        (r i • (θHat i ω - θ₀) + H₀⁻¹.toEuclideanLin (r i • gHat i ω)) := by
      simp only [smul_sub, map_sub]
      abel
    have htri := norm_sub_le (r i • (θStar i ω - θ₀) + H₀⁻¹.toEuclideanLin (r i • gStar i ω))
      (r i • (θHat i ω - θ₀) + H₀⁻¹.toEuclideanLin (r i • gHat i ω))
    rw [hid] at hω
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  calc (P i).real {ω | ε ≤ ‖r i • (θStar i ω - θHat i ω) +
          H₀⁻¹.toEuclideanLin (r i • (gStar i ω - gHat i ω))‖}
      ≤ (P i).real ({ω | ε / 2 ≤ ‖r i • (θStar i ω - θ₀) +
            H₀⁻¹.toEuclideanLin (r i • gStar i ω)‖} ∪
          {ω | ε / 2 ≤ ‖r i • (θHat i ω - θ₀) +
            H₀⁻¹.toEuclideanLin (r i • gHat i ω)‖}) := measureReal_mono hsub
    _ ≤ (P i).real {ω | ε / 2 ≤ ‖r i • (θStar i ω - θ₀) +
            H₀⁻¹.toEuclideanLin (r i • gStar i ω)‖} +
          (P i).real {ω | ε / 2 ≤ ‖r i • (θHat i ω - θ₀) +
            H₀⁻¹.toEuclideanLin (r i • gHat i ω)‖} := measureReal_union_le _ _
    _ < η / 2 + η / 2 := add_lt_add hiStar hiHat
    _ = η := add_halves η

/-- **Bootstrap M-estimator Bahadur difference expansion**: combining two applications of
`ProbabilityTheory.tendsto_prob_bahadur_mEstimator` for sample and resampled criteria `Q` and
`QStar` sharing the same local limit Hessian `H_lim` yields
`√n • (θStar n ω - θHat n ω) +
  (H_lim θ₀)⁻¹.toEuclideanLin (√n • (gradient (QStar n ω) θ₀ - gradient (Q n ω) θ₀)) → 0`
in probability. -/
theorem tendsto_prob_bahadur_sub_mEstimator
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)]
    {Θ N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q QStar : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {θHat θStar : (n : ℕ) → Ω n → EuclideanSpace ℝ κ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0))
    (hθStar_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θStar n ω - θ₀‖}) atTop (𝓝 0))
    (hfoc : ∀ᶠ n in atTop, ∀ ω, θHat n ω ∈ interior Θ ∩ interior N_nhd →
      gradient (Q n ω) (θHat n ω) = 0)
    (hfocStar : ∀ᶠ n in atTop, ∀ ω, θStar n ω ∈ interior Θ ∩ interior N_nhd →
      gradient (QStar n ω) (θStar n ω) = 0)
    (hdiff : ∀ᶠ n in atTop, ∀ ω, ∀ j : κ,
      DifferentiableOn ℝ (fun x ↦ gradient (Q n ω) x j) (interior N_nhd))
    (hdiffStar : ∀ᶠ n in atTop, ∀ ω, ∀ j : κ,
      DifferentiableOn ℝ (fun x ↦ gradient (QStar n ω) x j) (interior N_nhd))
    (hscore_tight : IsTightInProb atTop P (fun n ω ↦ ‖√(n : ℝ) • gradient (Q n ω) θ₀‖))
    (hscoreStar_tight : IsTightInProb atTop P (fun n ω ↦ ‖√(n : ℝ) • gradient (QStar n ω) θ₀‖))
    (hH_cont : ContinuousAt H_lim θ₀) (hH_unit : IsUnit (H_lim θ₀).det)
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd, ∃ j m : κ, ε ≤ |euclidHessianMatrix (Q n ω) θ j m - H_lim θ j m|})
      atTop (𝓝 0))
    (hHStar_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd, ∃ j m : κ, ε ≤ |euclidHessianMatrix (QStar n ω) θ j m - H_lim θ j m|})
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖√(n : ℝ) • (θStar n ω - θHat n ω) +
      (H_lim θ₀)⁻¹.toEuclideanLin
        (√(n : ℝ) • (gradient (QStar n ω) θ₀ - gradient (Q n ω) θ₀))‖}) atTop (𝓝 0) :=
  tendsto_prob_bahadur_sub_of_bahadur
    (fun _ hc ↦ tendsto_prob_bahadur_mEstimator hθ₀_int hN_nhd hθStar_cons hfocStar hdiffStar
      hscoreStar_tight hH_cont hH_unit hHStar_unif hc)
    (fun _ hc ↦ tendsto_prob_bahadur_mEstimator hθ₀_int hN_nhd hθ_cons hfoc hdiff
      hscore_tight hH_cont hH_unit hH_unif hc)
    hε

/-- Shared distributional bridge from the Bahadur representation and score CLT to sandwich Gaussian
asymptotic normality. -/
private lemma tendstoInDistribution_sandwich_of_bahadur
    {ι Ω' Ω'' : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {H₀ Sigma_mat : Matrix κ κ ℝ} {θ₀ : EuclideanSpace ℝ κ} {r : ι → ℝ}
    {θHat g₀ : (i : ι) → Ω i → EuclideanSpace ℝ κ}
    {Z : Ω' → EuclideanSpace ℝ κ} {W : Ω'' → EuclideanSpace ℝ κ}
    (hSigma : Sigma_mat.PosSemidef)
    (hθ_meas : ∀ i, AEMeasurable (θHat i) (P i))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • g₀ i ω) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 Sigma_mat) P')
    (hW : HasLaw W (multivariateGaussian 0 (H₀⁻¹ * Sigma_mat * H₀⁻¹.transpose)) P'')
    (hbah : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θHat i ω - θ₀) + H₀⁻¹.toEuclideanLin (r i • g₀ i ω)‖}) l (𝓝 0)) :
    TendstoInDistribution (fun i ω ↦ r i • (θHat i ω - θ₀)) l W P P'' := by
  let L : Matrix κ κ ℝ := -H₀⁻¹
  let T : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ := Matrix.toEuclideanCLM (𝕜 := ℝ) L
  have hT_CLT : TendstoInDistribution (fun i ω ↦ T (r i • g₀ i ω)) l (fun ω' ↦ T (Z ω')) P P' :=
    hCLT.continuous_comp T.continuous
  have hdist : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ dist (r i • (θHat i ω - θ₀)) (T (r i • g₀ i ω))}) l (𝓝 0) := by
    intro ε hε
    refine (hbah ε hε).congr fun i ↦ ?_
    congr 1
    ext ω
    have hT_eq : T (r i • g₀ i ω) = -H₀⁻¹.toEuclideanLin (r i • g₀ i ω) := by
      dsimp [T, L]
      rw [Matrix.toEuclideanCLM_apply, map_neg, LinearMap.neg_apply]
    simp only [Set.mem_ofPred_eq, dist_eq_norm, hT_eq, sub_neg_eq_add]
  have hlim := tendstoInDistribution_of_tendsto_measure_dist_ge hT_CLT
    (fun i ↦ (measurable_const_smul (r i)).comp_aemeasurable ((hθ_meas i).sub_const θ₀)) hdist
  have hfun : (fun ω' ↦ T (Z ω')) = (fun x ↦ L.toEuclideanLin x + 0) ∘ Z := by
    ext ω' k
    simp [T, Matrix.toEuclideanCLM_apply]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ κ ↦ L.toEuclideanLin x + 0) := by fun_prop
  have hmap : P'.map (fun ω' ↦ T (Z ω')) =
      multivariateGaussian 0 (H₀⁻¹ * Sigma_mat * H₀⁻¹.transpose) := by
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hZ.aemeasurable,
      hZ.map_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hSigma L 0,
      map_zero, add_zero]
    have hcov : L * Sigma_mat * L.transpose = H₀⁻¹ * Sigma_mat * H₀⁻¹.transpose := by
      ext i j
      simp [L, Matrix.mul_apply]
    rw [hcov]
  have hpm : (P'.map (fun ω' ↦ T (Z ω'))).toProbabilityMeasure =
      (P''.map W).toProbabilityMeasure :=
    (Measure.toProbabilityMeasure_inj _ _).mpr (hmap.trans hW.map_eq.symm)
  exact ⟨hlim.forall_aemeasurable, hW.aemeasurable, hpm ▸ hlim.tendsto⟩

/-- **Newey–McFadden asymptotic normality of twice-differentiable Euclidean extremum estimators
(general rate `r`)**. -/
theorem tendstoInDistribution_mEstimator_of_rate
    {ι Ω' Ω'' : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Θ N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q : (i : ι) → Ω i → EuclideanSpace ℝ κ → ℝ}
    {θHat : (i : ι) → Ω i → EuclideanSpace ℝ κ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ} {Sigma_mat : Matrix κ κ ℝ} {r : ι → ℝ}
    {Z : Ω' → EuclideanSpace ℝ κ} {W : Ω'' → EuclideanSpace ℝ κ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hθ_meas : ∀ i, AEMeasurable (θHat i) (P i))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θHat i ω - θ₀‖}) l (𝓝 0))
    (hfoc : ∀ᶠ i in l, ∀ ω, θHat i ω ∈ interior Θ ∩ interior N_nhd →
      gradient (Q i ω) (θHat i ω) = 0)
    (hdiff : ∀ᶠ i in l, ∀ ω, ∀ j : κ,
      DifferentiableOn ℝ (fun x ↦ gradient (Q i ω) x j) (interior N_nhd))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • gradient (Q i ω) θ₀) l Z P P')
    (hSigma : Sigma_mat.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 Sigma_mat) P')
    (hH_cont : ContinuousAt H_lim θ₀) (hH_unit : IsUnit (H_lim θ₀).det)
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ∃ θ ∈ N_nhd, ∃ j m : κ, ε ≤ |euclidHessianMatrix (Q i ω) θ j m - H_lim θ j m|}) l (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0
      ((H_lim θ₀)⁻¹ * Sigma_mat * (H_lim θ₀)⁻¹.transpose)) P'') :
    TendstoInDistribution (fun i ω ↦ r i • (θHat i ω - θ₀)) l W P P'' :=
  tendstoInDistribution_sandwich_of_bahadur hSigma hθ_meas hCLT hZ hW fun _ hε ↦
    tendsto_prob_bahadur_mEstimator_of_rate hθ₀_int hN_nhd hθ_cons hfoc hdiff
      (IsTightInProb.norm_of_tendstoInDistribution hCLT) hH_cont hH_unit hH_unif hε

/-- **Newey–McFadden Theorem 3.1 (root-`n` asymptotic normality of Euclidean extremum estimators)**:
under interiority `θ₀ ∈ interior Θ`, consistency `θHat n → θ₀` in probability, interior first-order
conditions, local differentiability of the gradient, a Gaussian score CLT
`√n • gradient (Q n) θ₀ ⇝ N(0, Sigma_mat)`, uniform convergence of `euclidHessianMatrix (Q n)`
to `H_lim` on `N_nhd ∈ 𝓝 θ₀`, continuity of `H_lim` at `θ₀`, and nonsingularity
`IsUnit (H_lim θ₀).det`, `√n • (θHat n - θ₀)` converges in distribution to
`multivariateGaussian 0 ((H_lim θ₀)⁻¹ * Sigma_mat * (H_lim θ₀)⁻¹.transpose)`. -/
theorem tendstoInDistribution_mEstimator_multivariateGaussian
    {Ω' Ω'' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Θ N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ κ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ} {Sigma_mat : Matrix κ κ ℝ}
    {Z : Ω' → EuclideanSpace ℝ κ} {W : Ω'' → EuclideanSpace ℝ κ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hθ_meas : ∀ n, AEMeasurable (θHat n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0))
    (hfoc : ∀ᶠ n in atTop, ∀ ω, θHat n ω ∈ interior Θ ∩ interior N_nhd →
      gradient (Q n ω) (θHat n ω) = 0)
    (hdiff : ∀ᶠ n in atTop, ∀ ω, ∀ j : κ,
      DifferentiableOn ℝ (fun x ↦ gradient (Q n ω) x j) (interior N_nhd))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • gradient (Q n ω) θ₀) atTop Z P P')
    (hSigma : Sigma_mat.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 Sigma_mat) P')
    (hH_cont : ContinuousAt H_lim θ₀) (hH_unit : IsUnit (H_lim θ₀).det)
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd, ∃ j m : κ, ε ≤ |euclidHessianMatrix (Q n ω) θ j m - H_lim θ j m|})
      atTop (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0
      ((H_lim θ₀)⁻¹ * Sigma_mat * (H_lim θ₀)⁻¹.transpose)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θ₀)) atTop W P P'' :=
  tendstoInDistribution_mEstimator_of_rate (r := fun n : ℕ ↦ √(n : ℝ))
    hθ₀_int hN_nhd hθ_meas hθ_cons hfoc hdiff hCLT hSigma hZ hH_cont hH_unit hH_unif hW

/-- **Newey–McFadden Theorem 3.1 (operator-norm uniform Hessian convergence form)**. -/
theorem tendstoInDistribution_mEstimator_opNorm_multivariateGaussian
    {Ω' Ω'' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Θ N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ κ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ} {Sigma_mat : Matrix κ κ ℝ}
    {Z : Ω' → EuclideanSpace ℝ κ} {W : Ω'' → EuclideanSpace ℝ κ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hθ_meas : ∀ n, AEMeasurable (θHat n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0))
    (hfoc : ∀ᶠ n in atTop, ∀ ω, θHat n ω ∈ interior Θ ∩ interior N_nhd →
      gradient (Q n ω) (θHat n ω) = 0)
    (hdiff : ∀ᶠ n in atTop, ∀ ω, ∀ j : κ,
      DifferentiableOn ℝ (fun x ↦ gradient (Q n ω) x j) (interior N_nhd))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • gradient (Q n ω) θ₀) atTop Z P P')
    (hSigma : Sigma_mat.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 Sigma_mat) P')
    (hH_cont : ContinuousAt H_lim θ₀) (hH_unit : IsUnit (H_lim θ₀).det)
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd,
        ε ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (euclidHessianMatrix (Q n ω) θ - H_lim θ)‖})
      atTop (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0
      ((H_lim θ₀)⁻¹ * Sigma_mat * (H_lim θ₀)⁻¹.transpose)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θ₀)) atTop W P P'' :=
  tendstoInDistribution_sandwich_of_bahadur hSigma hθ_meas hCLT hZ hW fun _ hε ↦
    tendsto_prob_bahadur_mEstimator_opNorm hθ₀_int hN_nhd hθ_cons hfoc hdiff
      (IsTightInProb.norm_of_tendstoInDistribution hCLT) hH_cont hH_unit hH_unif hε

/-- **Symmetric-Hessian specialization of Newey–McFadden Theorem 3.1**: when `(H_lim θ₀).IsSymm`,
the limiting sandwich covariance simplifies to `(H_lim θ₀)⁻¹ * Sigma_mat * (H_lim θ₀)⁻¹`. -/
theorem tendstoInDistribution_mEstimator_symm_multivariateGaussian
    {Ω' Ω'' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Θ N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ κ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ} {Sigma_mat : Matrix κ κ ℝ}
    {Z : Ω' → EuclideanSpace ℝ κ} {W : Ω'' → EuclideanSpace ℝ κ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hθ_meas : ∀ n, AEMeasurable (θHat n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0))
    (hfoc : ∀ᶠ n in atTop, ∀ ω, θHat n ω ∈ interior Θ ∩ interior N_nhd →
      gradient (Q n ω) (θHat n ω) = 0)
    (hdiff : ∀ᶠ n in atTop, ∀ ω, ∀ j : κ,
      DifferentiableOn ℝ (fun x ↦ gradient (Q n ω) x j) (interior N_nhd))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • gradient (Q n ω) θ₀) atTop Z P P')
    (hSigma : Sigma_mat.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 Sigma_mat) P')
    (hH_cont : ContinuousAt H_lim θ₀) (hH_unit : IsUnit (H_lim θ₀).det)
    (hH_symm : (H_lim θ₀).IsSymm)
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd, ∃ j m : κ, ε ≤ |euclidHessianMatrix (Q n ω) θ j m - H_lim θ j m|})
      atTop (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0
      ((H_lim θ₀)⁻¹ * Sigma_mat * (H_lim θ₀)⁻¹)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θ₀)) atTop W P P'' := by
  have hinv_symm : (H_lim θ₀)⁻¹.transpose = (H_lim θ₀)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hH_symm.eq]
  exact tendstoInDistribution_mEstimator_multivariateGaussian
    hθ₀_int hN_nhd hθ_meas hθ_cons hfoc hdiff hCLT hSigma hZ hH_cont hH_unit hH_unif
    (hinv_symm.symm ▸ hW)

/-- **Minimizer corollary of Newey–McFadden Theorem 3.1**: if `θHat n ω` eventually minimizes
`Q n ω` over `Θ`, the interior first-order condition `gradient (Q n ω) (θHat n ω) = 0` holds
automatically whenever `θHat n ω ∈ interior Θ ∩ interior N_nhd`. -/
theorem tendstoInDistribution_mEstimator_isMinOn_multivariateGaussian
    {Ω' Ω'' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Θ N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ κ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ} {Sigma_mat : Matrix κ κ ℝ}
    {Z : Ω' → EuclideanSpace ℝ κ} {W : Ω'' → EuclideanSpace ℝ κ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hθ_meas : ∀ n, AEMeasurable (θHat n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0))
    (hmin : ∀ᶠ n in atTop, ∀ ω, ∀ θ ∈ Θ, Q n ω (θHat n ω) ≤ Q n ω θ)
    (hdiff : ∀ᶠ n in atTop, ∀ ω, ∀ j : κ,
      DifferentiableOn ℝ (fun x ↦ gradient (Q n ω) x j) (interior N_nhd))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • gradient (Q n ω) θ₀) atTop Z P P')
    (hSigma : Sigma_mat.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 Sigma_mat) P')
    (hH_cont : ContinuousAt H_lim θ₀) (hH_unit : IsUnit (H_lim θ₀).det)
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd, ∃ j m : κ, ε ≤ |euclidHessianMatrix (Q n ω) θ j m - H_lim θ j m|})
      atTop (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0
      ((H_lim θ₀)⁻¹ * Sigma_mat * (H_lim θ₀)⁻¹.transpose)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θ₀)) atTop W P P'' :=
  tendstoInDistribution_mEstimator_multivariateGaussian hθ₀_int hN_nhd hθ_meas hθ_cons
    (hmin.mono fun _ hi ω hmem ↦ gradient_eq_zero_of_isMinOn_of_mem_interior hmem.1 (hi ω))
    hdiff hCLT hSigma hZ hH_cont hH_unit hH_unif hW

/-- **Maximizer corollary of Newey–McFadden Theorem 3.1**: if `θHat n ω` eventually maximizes
`Q n ω` over `Θ`, the interior first-order condition `gradient (Q n ω) (θHat n ω) = 0` holds
automatically whenever `θHat n ω ∈ interior Θ ∩ interior N_nhd`. -/
theorem tendstoInDistribution_mEstimator_isMaxOn_multivariateGaussian
    {Ω' Ω'' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {Θ N_nhd : Set (EuclideanSpace ℝ κ)} {θ₀ : EuclideanSpace ℝ κ}
    {Q : (n : ℕ) → Ω n → EuclideanSpace ℝ κ → ℝ}
    {θHat : (n : ℕ) → Ω n → EuclideanSpace ℝ κ}
    {H_lim : EuclideanSpace ℝ κ → Matrix κ κ ℝ} {Sigma_mat : Matrix κ κ ℝ}
    {Z : Ω' → EuclideanSpace ℝ κ} {W : Ω'' → EuclideanSpace ℝ κ}
    (hθ₀_int : θ₀ ∈ interior Θ) (hN_nhd : N_nhd ∈ 𝓝 θ₀)
    (hθ_meas : ∀ n, AEMeasurable (θHat n) (P n))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0))
    (hmax : ∀ᶠ n in atTop, ∀ ω, ∀ θ ∈ Θ, Q n ω θ ≤ Q n ω (θHat n ω))
    (hdiff : ∀ᶠ n in atTop, ∀ ω, ∀ j : κ,
      DifferentiableOn ℝ (fun x ↦ gradient (Q n ω) x j) (interior N_nhd))
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • gradient (Q n ω) θ₀) atTop Z P P')
    (hSigma : Sigma_mat.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian 0 Sigma_mat) P')
    (hH_cont : ContinuousAt H_lim θ₀) (hH_unit : IsUnit (H_lim θ₀).det)
    (hH_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real
      {ω | ∃ θ ∈ N_nhd, ∃ j m : κ, ε ≤ |euclidHessianMatrix (Q n ω) θ j m - H_lim θ j m|})
      atTop (𝓝 0))
    (hW : HasLaw W (multivariateGaussian 0
      ((H_lim θ₀)⁻¹ * Sigma_mat * (H_lim θ₀)⁻¹.transpose)) P'') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θ₀)) atTop W P P'' :=
  tendstoInDistribution_mEstimator_multivariateGaussian hθ₀_int hN_nhd hθ_meas hθ_cons
    (hmax.mono fun _ hi ω hmem ↦ gradient_eq_zero_of_isMaxOn_of_mem_interior hmem.1 (hi ω))
    hdiff hCLT hSigma hZ hH_cont hH_unit hH_unif hW

end BahadurAndNormality

/-! ### 3. Non-Vacuity Witness and Boundary Sharpness Counterexample -/

section WitnessesAndSharpness

private lemma gradient_quad_witness {κ : Type*} [Fintype κ]
    (θ₀ g : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ κ) :
    gradient (fun θ ↦ (1 / 2 : ℝ) * ‖θ - θ₀‖ ^ 2 + ⟪g, θ - θ₀⟫) x = (x - θ₀) + g := by
  have hsum : HasFDerivAt (fun θ : EuclideanSpace ℝ κ ↦ (1 / 2 : ℝ) * ‖θ - θ₀‖ ^ 2 + ⟪g, θ - θ₀⟫)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)) ((x - θ₀) + g)) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have heq (h : EuclideanSpace ℝ κ) :
        ((1 / 2 : ℝ) * ‖x + h - θ₀‖ ^ 2 + ⟪g, x + h - θ₀⟫) -
          ((1 / 2 : ℝ) * ‖x - θ₀‖ ^ 2 + ⟪g, x - θ₀⟫) -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ κ)) ((x - θ₀) + g) h =
          (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
      have hsub : x + h - θ₀ = (x - θ₀) + h := by abel
      rw [hsub, norm_add_sq_real, inner_add_right, InnerProductSpace.toDual_apply_apply,
        inner_add_left]
      ring
    simp_rw [heq]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ κ) (by positivity : 0 < 2 * c)]
      with h hh
    simp only [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (by positivity), sq, ← mul_assoc, mul_comm (1 / 2 : ℝ) ‖h‖,
      mul_assoc ‖h‖]
    calc ‖h‖ * ((1 / 2 : ℝ) * ‖h‖) ≤ ‖h‖ * c := by gcongr; linarith
      _ = c * ‖h‖ := mul_comm _ _
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hsum.hasGradientAt.gradient

private lemma euclidHessianMatrix_quad_witness {κ : Type*} [Fintype κ] [DecidableEq κ]
    (θ₀ g : EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ κ) :
    euclidHessianMatrix (fun θ ↦ (1 / 2 : ℝ) * ‖θ - θ₀‖ ^ 2 + ⟪g, θ - θ₀⟫) x = 1 := by
  ext j m
  rw [euclidHessianMatrix_apply]
  have hfun : gradient (fun θ ↦ (1 / 2 : ℝ) * ‖θ - θ₀‖ ^ 2 + ⟪g, θ - θ₀⟫) =
      fun y ↦ id y + (g - θ₀) := by
    funext y
    rw [gradient_quad_witness, id_eq]
    abel
  rw [hfun, ((hasFDerivAt_id x).add_const (g - θ₀)).fderiv]
  simp [EuclideanSpace.single, PiLp.single_apply, Matrix.one_apply]

/-- **Non-vacuity witness for Newey–McFadden Theorem 3.1**: on `EuclideanSpace ℝ (Fin 2)` with
nonzero `θ₀` and compact parameter ball `Θ = closedBall θ₀ 2`, the random quadratic criterion
`Q n ω θ = (1 / 2) * ‖θ - θ₀‖ ^ 2 + (√(n + 1))⁻¹ * ⟪ω, θ - θ₀⟫` under `stdGaussian` satisfies
every hypothesis of `ProbabilityTheory.tendstoInDistribution_mEstimator_symm_multivariateGaussian`
with `H_lim ≡ 1` and yields `√n • (θHat n - θ₀) ⇝ multivariateGaussian 0 1`. -/
theorem exists_quadratic_mEstimator_normality_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ (Θ : Set (EuclideanSpace ℝ (Fin 2))) (θ₀ : EuclideanSpace ℝ (Fin 2))
        (Q : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (θHat : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        IsCompact Θ ∧ θ₀ ∈ interior Θ ∧ θ₀ ≠ 0 ∧
        (∀ n ω, ∀ θ ∈ Θ, Q n ω (θHat n ω) ≤ Q n ω θ) ∧
        (∀ n ω x, euclidHessianMatrix (Q n ω) x = (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θ₀)) atTop id
          (fun _ ↦ multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, toLp 2 ![1, 0], fun h ↦ zero_ne_one (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)⟩
  let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have : IsProbabilityMeasure P₀ := inferInstance
  let θ₀ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
  have hθ₀_ne : θ₀ ≠ 0 := fun h ↦
    one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h)
  let Θ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall θ₀ 2
  have hΘ_comp : IsCompact Θ := isCompact_closedBall θ₀ 2
  have hθ₀_int : θ₀ ∈ interior Θ := by
    rw [mem_interior_iff_mem_nhds]
    exact Metric.closedBall_mem_nhds θ₀ two_pos
  let a : ℕ → ℝ := fun n ↦ (√((n : ℝ) + 1))⁻¹
  have ha_pos (n : ℕ) : 0 < a n := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  let Q : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n ω θ ↦ (1 / 2 : ℝ) * ‖θ - θ₀‖ ^ 2 + ⟪a n • ω, θ - θ₀⟫
  let θHat : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ if ‖a n • ω‖ ≤ 2 then θ₀ - a n • ω else θ₀ - (2 / ‖a n • ω‖) • (a n • ω)
  have hmin (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) : ∀ θ ∈ Θ, Q n ω (θHat n ω) ≤ Q n ω θ := by
    intro θ hθ
    have hsq (x : EuclideanSpace ℝ (Fin 2)) :
        Q n ω x = (1 / 2 : ℝ) * ‖(x - θ₀) + a n • ω‖ ^ 2 - (1 / 2 : ℝ) * ‖a n • ω‖ ^ 2 := by
      dsimp [Q]
      rw [norm_add_sq_real, real_inner_comm (x - θ₀)]
      ring
    rw [hsq (θHat n ω), hsq θ]
    refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    dsimp [θHat]
    split_ifs with hle
    · simp
    · push Not at hle
      have hnorm_pos : 0 < ‖a n • ω‖ := lt_trans two_pos hle
      have hhat : (θ₀ - (2 / ‖a n • ω‖) • (a n • ω) - θ₀) + a n • ω =
          (1 - 2 / ‖a n • ω‖) • (a n • ω) := by
        rw [sub_sub_cancel_left, sub_smul, one_smul]
        abel
      rw [hhat, norm_smul, Real.norm_of_nonneg]
      · have hsimp : (1 - 2 / ‖a n • ω‖) * ‖a n • ω‖ = ‖a n • ω‖ - 2 := by
          field_simp [hnorm_pos.ne']
        rw [hsimp]
        have hθ_le : ‖θ - θ₀‖ ≤ 2 := by simpa [Θ, Metric.mem_closedBall, dist_eq_norm] using hθ
        have hrev : ‖a n • ω‖ - 2 ≤ ‖(θ - θ₀) + a n • ω‖ := by
          have := norm_sub_norm_le (a n • ω) (-(θ - θ₀))
          rw [sub_neg_eq_add, norm_neg, add_comm] at this
          linarith
        exact pow_le_pow_left₀ (by linarith) hrev 2
      · rw [sub_nonneg, div_le_one hnorm_pos]
        exact hle.le
  have hH_eq (n : ℕ) (ω x : EuclideanSpace ℝ (Fin 2)) : euclidHessianMatrix (Q n ω) x = 1 :=
    euclidHessianMatrix_quad_witness θ₀ (a n • ω) x
  have hgrad_eq (n : ℕ) (ω x : EuclideanSpace ℝ (Fin 2)) :
      gradient (Q n ω) x = (x - θ₀) + a n • ω :=
    gradient_quad_witness θ₀ (a n • ω) x
  have hθ_meas (n : ℕ) : AEMeasurable (θHat n) P₀ := by
    have h1 : Measurable (fun ω : EuclideanSpace ℝ (Fin 2) ↦ θ₀ - a n • ω) :=
      measurable_const.sub (measurable_const_smul (a n))
    have h2 : Measurable (fun ω : EuclideanSpace ℝ (Fin 2) ↦
        θ₀ - (2 / ‖a n • ω‖) • (a n • ω)) :=
      measurable_const.sub
        ((measurable_const.div (continuous_const_smul (a n)).norm.measurable).smul
          (measurable_const_smul (a n)))
    have hs : MeasurableSet {ω : EuclideanSpace ℝ (Fin 2) | ‖a n • ω‖ ≤ 2} :=
      isClosed_le (continuous_const_smul (a n)).norm continuous_const |>.measurableSet
    exact (Measurable.ite hs h1 h2).aemeasurable
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    dsimp [a]
    refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htight_id : IsTightInProb atTop (fun _ : ℕ ↦ P₀) (fun _ ω ↦ ‖ω‖) :=
    IsTightInProb.norm_of_tendstoInDistribution (tendstoInDistribution_const aemeasurable_id)
  have hθ_cons (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0) := by
    have hbound (n : ℕ) (ω : EuclideanSpace ℝ (Fin 2)) : ‖θHat n ω - θ₀‖ ≤ a n * ‖ω‖ := by
      dsimp [θHat]
      split_ifs with hle
      · rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (ha_pos n).le]
      · push Not at hle
        have hpos : 0 < ‖a n • ω‖ := lt_trans two_pos hle
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hpos.ne']
        rw [norm_smul, Real.norm_of_nonneg (ha_pos n).le] at hle
        exact hle.le
    have hprod : Tendsto (fun n ↦ P₀.real {ω | ε ≤ |‖ω‖ * a n|}) atTop (𝓝 0) :=
      htight_id.tendsto_mul_zero_of_tendsto_prob (fun c hc ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ha_tendsto.eventually (Metric.ball_mem_nhds 0 hc)] with n hn
        have hlt : |a n| < c := by simpa [Real.dist_eq] using hn
        have hemp : {ω : EuclideanSpace ℝ (Fin 2) | c ≤ |a n|} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ hge ↦ not_lt_of_ge hge hlt
        simp [hemp]) hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hge ↦ ?_) hprod
    change ε ≤ |‖ω‖ * a n|
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (ha_pos n).le), mul_comm]
    exact hge.trans (hbound n ω)
  have hratio : Tendsto (fun n : ℕ ↦ √(n : ℝ) * a n) atTop (𝓝 1) := by
    have hsq : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have hrewrite : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
          fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
        ext n
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        field_simp [hpos.ne']
        ring
      rw [hrewrite]
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq
    rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    dsimp [a, Function.comp_def]
    rw [Real.sqrt_div (Nat.cast_nonneg n), div_eq_mul_inv]
  have hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • gradient (Q n ω) θ₀) atTop id
      (fun _ ↦ P₀) P₀ := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge
      (tendstoInDistribution_const (aemeasurable_id (μ := P₀)))
      (fun n ↦ by
        have heq : (fun ω ↦ √(n : ℝ) • gradient (Q n ω) θ₀) =
            fun ω ↦ (√(n : ℝ) * a n) • ω := by
          ext ω j
          simp [hgrad_eq, smul_smul]
        rw [heq]
        exact (measurable_const_smul (√(n : ℝ) * a n)).aemeasurable)
      fun ε hε ↦ ?_
    have hprod : Tendsto (fun (n : ℕ) ↦ P₀.real {ω | ε ≤ |‖ω‖ * (√(n : ℝ) * a n - 1)|}) atTop
        (𝓝 0) :=
      htight_id.tendsto_mul_zero_of_tendsto_prob (fun c hc ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hratio.eventually (Metric.ball_mem_nhds 1 hc)] with n hn
        have hlt : |√(n : ℝ) * a n - 1| < c := by simpa [Real.dist_eq] using hn
        have hemp : {ω : EuclideanSpace ℝ (Fin 2) | c ≤ |√(n : ℝ) * a n - 1|} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ hge ↦ not_lt_of_ge hge hlt
        simp [hemp]) hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hge ↦ ?_) hprod
    change ε ≤ |‖ω‖ * (√(n : ℝ) * a n - 1)|
    have hdist : dist (√(n : ℝ) • gradient (Q n ω) θ₀) (id ω) =
        |‖ω‖ * (√(n : ℝ) * a n - 1)| := by
      rw [hgrad_eq, sub_self, zero_add, smul_smul, id_eq, dist_eq_norm,
        show (√(n : ℝ) * a n) • ω - ω = (√(n : ℝ) * a n - 1) • ω by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, abs_mul, abs_norm, mul_comm]
    rwa [← hdist]
  have hnorm := tendstoInDistribution_mEstimator_symm_multivariateGaussian
    (Θ := Θ) (N_nhd := Set.univ) (H_lim := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (Sigma_mat := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (P'' := P₀) (Z := id) (W := id)
    hθ₀_int Filter.univ_mem hθ_meas hθ_cons
    (Eventually.of_forall fun n ω hmem ↦
      gradient_eq_zero_of_isMinOn_of_mem_interior hmem.1 (hmin n ω))
    (Eventually.of_forall fun n ω j ↦ by
      have hcoord : (fun x ↦ gradient (Q n ω) x j) =
          fun x ↦ EuclideanSpace.proj (𝕜 := ℝ) j x + (-θ₀ j + (a n • ω) j) := by
        ext x
        rw [hgrad_eq]
        simp [sub_eq_add_neg, add_assoc]
      rw [hcoord]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiable.add_const _).differentiableOn)
    hCLT Matrix.PosSemidef.one HasLaw.id continuousAt_const (by simp)
    Matrix.isSymm_one
    (fun c hc ↦ by
      have hemp (n : ℕ) :
          {ω : EuclideanSpace ℝ (Fin 2) | ∃ θ ∈ (Set.univ : Set _), ∃ j m : Fin 2,
            c ≤ |euclidHessianMatrix (Q n ω) θ j m - (1 : Matrix (Fin 2) (Fin 2) ℝ) j m|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω ⟨θ, _, j, m, hge⟩ ↦ by
          rw [hH_eq, sub_self, abs_zero] at hge
          exact not_lt_of_ge hge hc
      simp_rw [hemp, measureReal_empty]
      exact tendsto_const_nhds)
    (by
      rw [inv_one, mul_one, mul_one]
      exact HasLaw.id (μ := P₀))
  exact ⟨hnt, Θ, θ₀, Q, θHat, hΘ_comp, hθ₀_int, hθ₀_ne, hmin, hH_eq, hnorm⟩

/-- **Boundary sharpness counterexample for Newey–McFadden Theorem 3.1**: when `θ₀ = 0` lies on the
boundary of the half-line parameter space `Θ = {θ | 0 ≤ θ 0}` (`θ₀ ∉ interior Θ`), the constrained
quadratic minimizer `θHat n ω = max(0, -(√(n + 1))⁻¹ ω)` is consistent and satisfies the exact
quadratic Hessian and Gaussian score CLT assumptions, yet `√n • (θHat n - θ₀)` stays nonnegative
everywhere and therefore CANNOT converge in distribution to `multivariateGaussian 0 1` (which
assigns strictly positive mass to `{x | x 0 < 0}`). -/
theorem exists_boundary_mEstimator_nonGaussian_counterexample :
    ∃ (Θ : Set (EuclideanSpace ℝ (Fin 1))) (θ₀ : EuclideanSpace ℝ (Fin 1))
      (Q : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (θHat : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      θ₀ ∈ Θ ∧ θ₀ ∉ interior Θ ∧
      (∀ n ω, θHat n ω ∈ Θ ∧ ∀ θ ∈ Θ, Q n ω (θHat n ω) ≤ Q n ω θ) ∧
      (∀ n ω x, euclidHessianMatrix (Q n ω) x = (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (∀ ε > 0, Tendsto (fun n ↦ (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).real
        {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0)) ∧
      ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θ₀)) atTop id
          (fun _ ↦ multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  let P₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have : IsProbabilityMeasure P₀ := inferInstance
  let Θ : Set (EuclideanSpace ℝ (Fin 1)) := {θ | 0 ≤ θ 0}
  let θ₀ : EuclideanSpace ℝ (Fin 1) := 0
  have hθ₀_mem : θ₀ ∈ Θ := by simp [Θ, θ₀]
  have hθ₀_not_int : θ₀ ∉ interior Θ := by
    intro hint
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-(r / 2))
    have hx_ball : x ∈ Metric.ball θ₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, PiLp.norm_eq_of_L2]
      simp only [Fin.sum_univ_one, x, EuclideanSpace.single, PiLp.single_apply, ite_true,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_neg]
      rw [abs_of_pos (half_pos hr_pos)]
      linarith
    have hx_ge : 0 ≤ x 0 := hr_sub hx_ball
    simp [x] at hx_ge
    linarith
  let a : ℕ → ℝ := fun n ↦ (√((n : ℝ) + 1))⁻¹
  have ha_pos (n : ℕ) : 0 < a n := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  let Q : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun n ω θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2 + ⟪a n • ω, θ⟫
  let θHat : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun n ω ↦ EuclideanSpace.single 0 (max 0 (-(a n * ω 0)))
  have hmin (n : ℕ) (ω : EuclideanSpace ℝ (Fin 1)) :
      θHat n ω ∈ Θ ∧ ∀ θ ∈ Θ, Q n ω (θHat n ω) ≤ Q n ω θ := by
    refine ⟨by simp [Θ, θHat], fun θ hθ ↦ ?_⟩
    have h1d (x : EuclideanSpace ℝ (Fin 1)) :
        Q n ω x = (1 / 2 : ℝ) * (x 0) ^ 2 + (a n * ω 0) * (x 0) := by
      dsimp [Q]
      rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply]
      simp [Real.norm_eq_abs, mul_comm]
    rw [h1d (θHat n ω), h1d θ]
    have hhat0 : θHat n ω 0 = max 0 (-(a n * ω 0)) := by simp [θHat]
    rw [hhat0]
    have hθ0 : 0 ≤ θ 0 := hθ
    rcases le_or_gt (-(a n * ω 0)) 0 with hle | hgt
    · rw [max_eq_left hle]
      nlinarith
    · rw [max_eq_right hgt.le]
      nlinarith [sq_nonneg (θ 0 + a n * ω 0)]
  have hH_eq (n : ℕ) (ω x : EuclideanSpace ℝ (Fin 1)) : euclidHessianMatrix (Q n ω) x = 1 := by
    have hrew : Q n ω = fun θ ↦ (1 / 2 : ℝ) * ‖θ - 0‖ ^ 2 + ⟪a n • ω, θ - 0⟫ := by
      ext θ
      simp [Q]
    rw [hrew]
    exact euclidHessianMatrix_quad_witness 0 (a n • ω) x
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    dsimp [a]
    refine tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ?_)
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htight_id : IsTightInProb atTop (fun _ : ℕ ↦ P₀) (fun _ ω ↦ ‖ω‖) :=
    IsTightInProb.norm_of_tendstoInDistribution (tendstoInDistribution_const aemeasurable_id)
  have hθ_cons (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ ‖θHat n ω - θ₀‖}) atTop (𝓝 0) := by
    have hprod : Tendsto (fun n ↦ P₀.real {ω | ε ≤ |‖ω‖ * a n|}) atTop (𝓝 0) :=
      htight_id.tendsto_mul_zero_of_tendsto_prob (fun c hc ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ha_tendsto.eventually (Metric.ball_mem_nhds 0 hc)] with n hn
        have hlt : |a n| < c := by simpa [Real.dist_eq] using hn
        have hemp : {ω : EuclideanSpace ℝ (Fin 1) | c ≤ |a n|} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ hge ↦ not_lt_of_ge hge hlt
        simp [hemp]) hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hge ↦ ?_) hprod
    change ε ≤ |‖ω‖ * a n|
    have hle : ‖θHat n ω - θ₀‖ ≤ a n * ‖ω‖ := by
      dsimp [θHat, θ₀]
      rw [sub_zero, PiLp.norm_eq_of_L2]
      simp only [Fin.sum_univ_one, EuclideanSpace.single, PiLp.single_apply, ite_true,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rw [abs_of_nonneg (le_max_left _ _)]
      have hmax_le : max 0 (-(a n * ω 0)) ≤ a n * |ω 0| := by
        refine max_le (by positivity) ?_
        calc -(a n * ω 0) ≤ |-(a n * ω 0)| := le_abs_self _
          _ = a n * |ω 0| := by rw [abs_neg, abs_mul, abs_of_nonneg (ha_pos n).le]
      exact hmax_le.trans (mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ω 0) (ha_pos n).le)
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (ha_pos n).le), mul_comm]
    exact hge.trans hle
  have hnot_gauss : ¬ TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θHat n ω - θ₀)) atTop id
      (fun _ ↦ P₀) P₀ := by
    intro hdist
    let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 < 0}
    have hU_open : IsOpen U :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const
    have hliminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hdist.tendsto hU_open
    have hzero (n : ℕ) : (P₀.map (fun ω ↦ √(n : ℝ) • (θHat n ω - θ₀))) U = 0 := by
      have hmeas : AEMeasurable (fun ω : EuclideanSpace ℝ (Fin 1) ↦ √(n : ℝ) • (θHat n ω - θ₀))
          P₀ := hdist.forall_aemeasurable n
      rw [Measure.map_apply_of_aemeasurable hmeas hU_open.measurableSet]
      have hemp : (fun ω : EuclideanSpace ℝ (Fin 1) ↦ √(n : ℝ) • (θHat n ω - θ₀)) ⁻¹' U = ∅ := by
        ext ω
        simp only [Set.mem_preimage, U, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_lt, θ₀, sub_zero, PiLp.smul_apply, smul_eq_mul]
        have hhat_nonneg : 0 ≤ θHat n ω 0 := by simp [θHat]
        exact mul_nonneg (Real.sqrt_nonneg _) hhat_nonneg
      rw [hemp, measure_empty]
    have hliminf_zero : atTop.liminf
        (fun (n : ℕ) ↦ (P₀.map (fun ω ↦ √(n : ℝ) • (θHat n ω - θ₀))) U) = 0 := by
      simp_rw [hzero]
      exact liminf_const 0
    have hP₀_U_zero : P₀ U = 0 := by
      have hle : P₀ U ≤ 0 := by
        simpa [Measure.coe_toProbabilityMeasure, hliminf_zero] using hliminf
      exact le_antisymm hle bot_le
    have hP₀_U_pos : 0 < P₀ U := by
      have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
        (S := (1 : Matrix (Fin 1) (Fin 1) ℝ)) Matrix.PosSemidef.one (i := (0 : Fin 1))
      have hU_eq : U = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Iio 0 := rfl
      rw [hU_eq, hmp.measure_preimage (measurableSet_Iio.nullMeasurableSet)]
      have hmean : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
      have hvar : ((1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0).toNNReal = 1 := by simp
      rw [hmean, hvar, gaussianReal_apply 0 one_ne_zero,
        setLIntegral_pos_iff (measurable_gaussianPDF 0 1)]
      have hsupp : Function.support (gaussianPDF (0 : ℝ) 1) = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ (gaussianPDF_pos 0 one_ne_zero x).ne'
      rw [hsupp, Set.univ_inter, Real.volume_Iio]
      exact ENNReal.zero_lt_top
    exact hP₀_U_pos.ne' hP₀_U_zero
  exact ⟨Θ, θ₀, Q, θHat, hθ₀_mem, hθ₀_not_int, hmin, hH_eq, hθ_cons, hnot_gauss⟩

end WitnessesAndSharpness

end ProbabilityTheory
