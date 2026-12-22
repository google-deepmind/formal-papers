module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Multivariate Gaussian Slepian–Stein Comparison and Max Anti-Concentration

This module develops two self-contained pillars of high-dimensional Gaussian probability:

1. **Slepian–Stein `C²` comparison**: using multivariate Gaussian integration by parts
   (`TauCeti.Probability.integral_sub_smul_eq_sum_smul_integral_fderiv_multivariateGaussian`),
   Gaussian interpolation along `√t • x + √(1 - t) • y` yields
   `|𝔼_{S₁}[f] - 𝔼_{S₂}[f]| ≤ (1 / 2) Δ M₂`.
2. **Gaussian anti-concentration for maxima**: combining the global Mills-ratio upper bound
   `φ(z) ≤ (max z 0 + 1) Q(z)` with 1D conditioning and orthogonal-residual independence gives
   the Chernozhukov–Chetverikov–Kato anti-concentration bounds for shifted unit-variance maxima,
   unequal-variance signed/absolute maxima, and uniform `sSup`/`HasLaw` forms.

## Main declarations

- `ProbabilityTheory.abs_integral_sub_integral_multivariateGaussian_le`: Slepian–Stein `C²`
  comparison inequality.
- `ProbabilityTheory.gaussianPDFReal_le_max_add_one_mul_gaussianQ`,
  `ProbabilityTheory.measureReal_sup'_add_Ioc_le_of_diag_eq_one`,
  `ProbabilityTheory.measureReal_abs_sup'_sub_le_multivariateGaussian`,
  `ProbabilityTheory.measureReal_sup'_Ioc_le_multivariateGaussian`,
  `ProbabilityTheory.measureReal_sup'_abs_Ioc_le_multivariateGaussian`,
  `ProbabilityTheory.abs_measureReal_sup'_abs_le_sub_le_multivariateGaussian`: global Mills-ratio
  upper bound and Chernozhukov–Chetverikov–Kato max anti-concentration inequalities.
- `ProbabilityTheory.gaussianMaxAntiConcConst`, `ProbabilityTheory.gaussianMaxAntiConcConst_def`,
  `ProbabilityTheory.gaussianMaxAntiConcConst_pos`,
  `ProbabilityTheory.exists_gaussian_max_abs_antiConcentration`,
  `ProbabilityTheory.exists_sSup_gaussian_max_abs_antiConcentration`,
  `ProbabilityTheory.exists_hasLaw_gaussian_max_abs_antiConcentration`,
  `ProbabilityTheory.exists_hasLaw_sSup_gaussian_max_abs_antiConcentration`: uniform
  dimension-free anti-concentration bounds in pointwise, `sSup`, and `HasLaw` forms.

## References

* Yunyi Zhang, Efstathios Paparoditis, Dimitris N. Politis, *Simultaneous statistical inference
  for second order parameters of time series under weak conditions*, arXiv:2110.14067 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped BigOperators Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Shared private helpers -/

private lemma continuous_eval_euclideanSpace {ι : Type*} [Finite ι] (i : ι) :
    Continuous fun x : EuclideanSpace ℝ ι ↦ x i := by
  let _ := Fintype.ofFinite ι
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private lemma continuous_sup'_abs_euclideanSpace {ι : Type*} [Fintype ι] [Nonempty ι] :
    Continuous fun y : EuclideanSpace ℝ ι ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
    (continuous_eval_euclideanSpace i).abs

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) : v = ∑ k : ι, v k • EuclideanSpace.single k (1 : ℝ) := by
  ext r; simp [Pi.single_apply]

private lemma norm_euclideanSpace_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]; simp

/-! ### Part 1: Multivariate Gaussian Slepian–Stein Comparison -/

section SteinAndSlepian

private lemma stein_affine_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {g : EuclideanSpace ℝ ι → ℝ} {M₁ M₂ : ℝ}
    (hg : ContDiff ℝ 1 g) (hg₀ : ∀ x, |g x| ≤ M₁) (hg₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M₂)
    {s : ℝ} (hs : 0 ≤ s) (shift : EuclideanSpace ℝ ι) (i : ι) :
    ∫ x, x i * g (s • x + shift) ∂multivariateGaussian 0 S =
      s * ∑ k : ι, S i k *
        ∫ x, fderiv ℝ g (s • x + shift) (EuclideanSpace.single k 1) ∂multivariateGaussian 0 S := by
  let h : EuclideanSpace ℝ ι → ℝ := fun x ↦ g (s • x + shift)
  have hh_fderiv (x : EuclideanSpace ℝ ι) : fderiv ℝ h x =
      (fderiv ℝ g (s • x + shift)).comp (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) :=
    ((hg.differentiable one_ne_zero _).hasFDerivAt.comp x
      (by simpa using ((hasFDerivAt_id x).const_smul s).add_const shift)).fderiv
  have hh_bdd1 (x : EuclideanSpace ℝ ι) : ‖fderiv ℝ h x‖ ≤ M₂ * s := by
    rw [hh_fderiv x]
    have hid : ‖s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)‖ ≤ s :=
      ContinuousLinearMap.opNorm_le_bound _ hs fun v ↦ by simp [norm_smul, Real.norm_of_nonneg hs]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      mul_le_mul (hg₁ _) hid (norm_nonneg _) ((norm_nonneg _).trans (hg₁ 0))
  have hh_c1 : ContDiff ℝ 1 h := hg.comp ((contDiff_id.const_smul s).add contDiff_const)
  have hxh : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (x i - (0 : EuclideanSpace ℝ ι) i) • h x) (multivariateGaussian 0 S) := by
    have hxi : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x i‖) (multivariateGaussian 0 S) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
        (IsGaussian.integrable_id (μ := multivariateGaussian 0 S))).norm
    refine (hxi.const_mul M₁).mono'
      (((continuous_eval_euclideanSpace i).sub continuous_const).smul
        hh_c1.continuous).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    simp only [PiLp.zero_apply, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, mul_comm M₁]
    exact mul_le_mul_of_nonneg_left (hg₀ _) (abs_nonneg _)
  have hdh (k : ι) : Integrable (fun x : EuclideanSpace ℝ ι ↦
      fderiv ℝ h x (EuclideanSpace.single k 1)) (multivariateGaussian 0 S) :=
    Integrable.of_bound
      (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).continuous.comp
        (hh_c1.continuous_fderiv one_ne_zero)).aestronglyMeasurable) (M₂ * s)
      (ae_of_all _ fun x ↦ ((fderiv ℝ h x).le_opNorm _).trans <| by
        rw [norm_euclideanSpace_single_one, mul_one]; exact hh_bdd1 x)
  have hibp :=
    TauCeti.Probability.integral_sub_smul_eq_sum_smul_integral_fderiv_multivariateGaussian
      0 hS h (hh_c1.differentiable one_ne_zero) i hxh hdh
  simp only [PiLp.zero_apply, sub_zero, smul_eq_mul] at hibp
  refine hibp.trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heval (x : EuclideanSpace ℝ ι) : fderiv ℝ h x (EuclideanSpace.single k 1) =
      s * fderiv ℝ g (s • x + shift) (EuclideanSpace.single k 1) := by
    rw [hh_fderiv x, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul]
  simp_rw [heval, integral_const_mul]; ring

private lemma hasDerivAt_gaussian_interp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S₁ S₂ : Matrix ι ι ℝ) {f : EuclideanSpace ℝ ι → ℝ} {M₀ M₁ : ℝ} (hf : ContDiff ℝ 2 f)
    (hf₀ : ∀ x, |f x| ≤ M₀) (hf₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) :
    let ν := (multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)
    HasDerivAt (fun t : ℝ ↦ ∫ w, f (Real.sqrt t • w.1 + Real.sqrt (1 - t) • w.2) ∂ν)
      (∫ w, fderiv ℝ f (Real.sqrt t₀ • w.1 + Real.sqrt (1 - t₀) • w.2)
        ((2 * Real.sqrt t₀)⁻¹ • w.1 - (2 * Real.sqrt (1 - t₀))⁻¹ • w.2) ∂ν) t₀ := by
  intro ν
  let Z : ℝ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun t w ↦ Real.sqrt t • w.1 + Real.sqrt (1 - t) • w.2
  have hZ_cont (t : ℝ) : Continuous (Z t) := by dsimp only [Z]; fun_prop
  set c₁ : ℝ := (2 * Real.sqrt (t₀ / 2))⁻¹
  set c₂ : ℝ := (2 * Real.sqrt ((1 - t₀) / 2))⁻¹
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hf₁ 0)
  have hbound_int : Integrable (fun w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      M₁ * (c₁ * ‖w.1‖ + c₂ * ‖w.2‖)) ν :=
    (((IsGaussian.integrable_id (μ := multivariateGaussian 0 S₁)).norm.comp_fst
      (ν := multivariateGaussian 0 S₂)).const_mul c₁ |>.add
      (((IsGaussian.integrable_id (μ := multivariateGaussian 0 S₂)).norm.comp_snd
        (μ := multivariateGaussian 0 S₁)).const_mul c₂)).const_mul M₁
  have hG_cont : Continuous fun w : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      fderiv ℝ f (Z t₀ w) ((2 * Real.sqrt t₀)⁻¹ • w.1 - (2 * Real.sqrt (1 - t₀))⁻¹ • w.2) :=
    ((hf.continuous_fderiv (by norm_num)).comp (hZ_cont t₀)).clm_apply (by fun_prop)
  have hF_int : Integrable (fun w ↦ f (Z t₀ w)) ν :=
    (integrable_const M₀).mono' (hf.continuous.comp (hZ_cont t₀)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hf₀ _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun t w ↦
      fderiv ℝ f (Z t w) ((2 * Real.sqrt t)⁻¹ • w.1 - (2 * Real.sqrt (1 - t))⁻¹ • w.2))
    (s := Set.Ioo (t₀ / 2) ((t₀ + 1) / 2))
    (Ioo_mem_nhds (by linarith [ht₀.1]) (by linarith [ht₀.2]))
    (Eventually.of_forall fun t ↦ (hf.continuous.comp (hZ_cont t)).aestronglyMeasurable)
    hF_int hG_cont.aestronglyMeasurable (ae_of_all _ fun w t ht ↦ ?_) hbound_int
    (ae_of_all _ fun w t ht ↦ ?_)).2
  · have hsq1 : 0 < Real.sqrt (t₀ / 2) := Real.sqrt_pos.mpr (by linarith [ht₀.1])
    have hsq2 : 0 < Real.sqrt ((1 - t₀) / 2) := Real.sqrt_pos.mpr (by linarith [ht₀.2])
    have hinv1 : (2 * Real.sqrt t)⁻¹ ≤ c₁ :=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.1.le) zero_le_two)
    have hinv2 : (2 * Real.sqrt (1 - t))⁻¹ ≤ c₂ :=
      inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [ht.2])) zero_le_two)
    have hnorm : ‖(2 * Real.sqrt t)⁻¹ • w.1 - (2 * Real.sqrt (1 - t))⁻¹ • w.2‖ ≤
        c₁ * ‖w.1‖ + c₂ * ‖w.2‖ :=
      (norm_sub_le _ _).trans (add_le_add
        (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; gcongr)
        (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; gcongr))
    exact ((fderiv ℝ f (Z t w)).le_opNorm _).trans
      (mul_le_mul (hf₁ _) hnorm (norm_nonneg _) hM₁_nn)
  · have hd1 : HasDerivAt (fun r : ℝ ↦ Real.sqrt r • w.1) ((2 * Real.sqrt t)⁻¹ • w.1) t :=
      ((Real.hasDerivAt_sqrt (lt_trans (by linarith [ht₀.1]) ht.1).ne').smul_const w.1).congr_deriv
        (by rw [one_div])
    have hd2 : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 - r) • w.2)
        ((-(2 * Real.sqrt (1 - t))⁻¹) • w.2) t := by
      have hsub : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 : ℝ)
      have hcomp : HasDerivAt (fun r : ℝ ↦ Real.sqrt (1 - r)) (-(2 * Real.sqrt (1 - t))⁻¹) t :=
        ((Real.hasDerivAt_sqrt (by linarith [ht.2, ht₀.2] : (0 : ℝ) < 1 - t).ne').comp t
          hsub).congr_deriv (by rw [one_div, mul_neg, mul_one])
      exact hcomp.smul_const w.2
    have hZder : HasDerivAt (fun r : ℝ ↦ Z r w)
        ((2 * Real.sqrt t)⁻¹ • w.1 - (2 * Real.sqrt (1 - t))⁻¹ • w.2) t :=
      (hd1.fun_add hd2).congr_deriv (by rw [neg_smul, ← sub_eq_add_neg])
    exact (hf.differentiable (by norm_num) (Z t w)).hasFDerivAt.comp_hasDerivAt t hZder

/-- **Slepian–Stein `C²` Gaussian interpolation comparison.** For centered multivariate Gaussians
with positive semidefinite covariances `S₁, S₂` satisfying `|S₁ i j - S₂ i j| ≤ Δ` for all `i, j`,
and a `C²` function `f : EuclideanSpace ℝ ι → ℝ` with bounded value, first and second Fréchet
derivatives, and coordinate Hessian `ℓ¹`-norm bounded by `M₂`,
`|𝔼_{S₁}[f] - 𝔼_{S₂}[f]| ≤ (1 / 2) * Δ * M₂`. -/
theorem abs_integral_sub_integral_multivariateGaussian_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {Δ : ℝ} (hΔ : ∀ i j, |S₁ i j - S₂ i j| ≤ Δ)
    {f : EuclideanSpace ℝ ι → ℝ} {M₀ M₁ M₂' M₂ : ℝ} (hf : ContDiff ℝ 2 f)
    (hf₀ : ∀ x, |f x| ≤ M₀) (hf₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ M₁)
    (hf₂' : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂')
    (hf₂ : ∀ x, ∑ i : ι, ∑ k : ι,
      |fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single k 1)| ≤ M₂) :
    |∫ x, f x ∂multivariateGaussian 0 S₁ - ∫ x, f x ∂multivariateGaussian 0 S₂| ≤
      (1 / 2) * Δ * M₂ := by
  let E := EuclideanSpace ℝ ι
  set μ₁ : Measure E := multivariateGaussian 0 S₁
  set μ₂ : Measure E := multivariateGaussian 0 S₂
  set ν : Measure (E × E) := μ₁.prod μ₂
  let e : ι → E := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let Z : ℝ → E × E → E := fun t w ↦ Real.sqrt t • w.1 + Real.sqrt (1 - t) • w.2
  let Ψ : ℝ → ℝ := fun t ↦ ∫ w, f (Z t w) ∂ν
  let df : ι → E → ℝ := fun i z ↦ fderiv ℝ f z (e i)
  let d2f : ι → ι → E → ℝ := fun i k z ↦ fderiv ℝ (df i) z (e k)
  have hf_d1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hdf_c1 (i : ι) : ContDiff ℝ 1 (df i) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hf_d1
  have hΔ_nn : 0 ≤ Δ := let i₀ := Classical.arbitrary ι; (abs_nonneg _).trans (hΔ i₀ i₀)
  have hdf_bdd (i : ι) (z : E) : |df i z| ≤ M₁ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f z).le_opNorm (e i)).trans
      (by rw [norm_euclideanSpace_single_one, mul_one]; exact hf₁ z)
  have hdf_fderiv_bdd (i : ι) (z : E) : ‖fderiv ℝ (df i) z‖ ≤ M₂' := by
    have hcomp : HasFDerivAt (df i)
        ((ContinuousLinearMap.apply ℝ ℝ (e i)).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp z
        (hf_d1.differentiable one_ne_zero z).hasFDerivAt
    rw [hcomp.fderiv]
    have happ : ‖ContinuousLinearMap.apply ℝ ℝ (e i)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
        rw [ContinuousLinearMap.apply_apply, one_mul]
        exact (L.le_opNorm (e i)).trans_eq (by rw [norm_euclideanSpace_single_one, mul_one])
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul_of_nonneg_right happ (norm_nonneg _)).trans (by rw [one_mul]; exact hf₂' z)
  have hZ_cont (t : ℝ) : Continuous (Z t) := by
    dsimp only [Z]
    fun_prop
  have hΨ_cont : Continuous Ψ :=
    continuous_of_dominated (bound := fun _ : E × E ↦ M₀)
      (fun t ↦ (hf.continuous.comp (hZ_cont t)).aestronglyMeasurable)
      (fun t ↦ ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hf₀ _)
      (integrable_const M₀) (ae_of_all _ fun w ↦ hf.continuous.comp
        ((Real.continuous_sqrt.smul continuous_const).add
          ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).smul continuous_const)))
  have hΨ_one : Ψ 1 = ∫ x, f x ∂μ₁ := by
    have hint : Integrable (fun w : E × E ↦ f w.1) ν :=
      (integrable_const M₀).mono' (hf.continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hf₀ _)
    simp_rw [Ψ, show ∀ w : E × E, Z 1 w = w.1 from fun w ↦ by simp [Z]]
    rw [integral_prod _ hint]; simp [μ₂, integral_const]
  have hΨ_zero : Ψ 0 = ∫ x, f x ∂μ₂ := by
    have hint : Integrable (fun w : E × E ↦ f w.2) ν :=
      (integrable_const M₀).mono' (hf.continuous.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hf₀ _)
    simp_rw [Ψ, show ∀ w : E × E, Z 0 w = w.2 from fun w ↦ by simp [Z]]
    rw [integral_prod_symm _ hint]; simp [μ₁, integral_const]
  let G : ℝ → E × E → ℝ := fun t w ↦
    fderiv ℝ f (Z t w) ((2 * Real.sqrt t)⁻¹ • w.1 - (2 * Real.sqrt (1 - t))⁻¹ • w.2)
  obtain ⟨t₀, ht₀, hslope⟩ := exists_hasDerivAt_eq_slope Ψ (fun t ↦ ∫ w, G t w ∂ν) zero_lt_one
    hΨ_cont.continuousOn fun t ht ↦ hasDerivAt_gaussian_interp S₁ S₂ hf hf₀ hf₁ ht
  rw [sub_zero, div_one, hΨ_one, hΨ_zero] at hslope
  rw [← hslope]
  set s₁ : ℝ := Real.sqrt t₀
  set s₂ : ℝ := Real.sqrt (1 - t₀)
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr ht₀.1
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (sub_pos.mpr ht₀.2)
  have hG_decomp (w : E × E) : G t₀ w =
      (2 * s₁)⁻¹ * (∑ i : ι, w.1 i * df i (Z t₀ w)) -
      (2 * s₂)⁻¹ * (∑ i : ι, w.2 i * df i (Z t₀ w)) := by
    dsimp only [G, df, s₁, s₂]
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    congr 1 <;> congr 1
    · conv_lhs => rw [euclideanSpace_eq_sum_single w.1]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    · conv_lhs => rw [euclideanSpace_eq_sum_single w.2]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have hx_int (i : ι) : Integrable (fun w : E × E ↦ w.1 i * df i (Z t₀ w)) ν := by
    have hi : Integrable (fun w : E × E ↦ ‖w.1 i‖) ν :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
        (IsGaussian.integrable_id (μ := μ₁))).norm.comp_fst (ν := μ₂)
    have hcont : Continuous fun w : E × E ↦ w.1 i * df i (Z t₀ w) :=
      ((continuous_eval_euclideanSpace i).comp continuous_fst).mul
        ((hdf_c1 i).continuous.comp (hZ_cont t₀))
    refine (hi.const_mul M₁).mono' hcont.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M₁]
    exact mul_le_mul_of_nonneg_left (hdf_bdd i _) (abs_nonneg _)
  have hy_int (i : ι) : Integrable (fun w : E × E ↦ w.2 i * df i (Z t₀ w)) ν := by
    have hi : Integrable (fun w : E × E ↦ ‖w.2 i‖) ν :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
        (IsGaussian.integrable_id (μ := μ₂))).norm.comp_snd (μ := μ₁)
    have hcont : Continuous fun w : E × E ↦ w.2 i * df i (Z t₀ w) :=
      ((continuous_eval_euclideanSpace i).comp continuous_snd).mul
        ((hdf_c1 i).continuous.comp (hZ_cont t₀))
    refine (hi.const_mul M₁).mono' hcont.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M₁]
    exact mul_le_mul_of_nonneg_left (hdf_bdd i _) (abs_nonneg _)
  have hd2f_int (i k : ι) : Integrable (fun w : E × E ↦ d2f i k (Z t₀ w)) ν := by
    have hcont : Continuous fun w : E × E ↦ d2f i k (Z t₀ w) :=
      ((ContinuousLinearMap.apply ℝ ℝ (e k)).continuous.comp
        ((hdf_c1 i).continuous_fderiv one_ne_zero)).comp (hZ_cont t₀)
    refine (integrable_const M₂').mono' hcont.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    exact ((fderiv ℝ (df i) (Z t₀ w)).le_opNorm (e k)).trans
      (by rw [norm_euclideanSpace_single_one, mul_one]; exact hdf_fderiv_bdd i _)
  have hX_ibp (i : ι) : (2 * s₁)⁻¹ * ∫ w, w.1 i * df i (Z t₀ w) ∂ν =
      (1 / 2) * ∑ k : ι, S₁ i k * ∫ w, d2f i k (Z t₀ w) ∂ν := by
    rw [integral_prod_symm _ (hx_int i)]
    simp_rw [show ∀ y : E, ∫ x, x i * df i (Z t₀ (x, y)) ∂μ₁ =
        s₁ * ∑ k : ι, S₁ i k * ∫ x, d2f i k (Z t₀ (x, y)) ∂μ₁ from fun y ↦
      stein_affine_shift hS₁ (hdf_c1 i) (hdf_bdd i) (hdf_fderiv_bdd i) hs₁_pos.le (s₂ • y) i,
      integral_const_mul]
    rw [← mul_assoc, show (2 * s₁)⁻¹ * s₁ = (1 / 2 : ℝ) by field_simp [hs₁_pos.ne']]
    congr 1
    rw [integral_finsetSum Finset.univ fun k _ ↦
      ((hd2f_int i k).integral_prod_right).const_mul (S₁ i k)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_const_mul, ← integral_prod_symm _ (hd2f_int i k)]
  have hY_ibp (i : ι) : (2 * s₂)⁻¹ * ∫ w, w.2 i * df i (Z t₀ w) ∂ν =
      (1 / 2) * ∑ k : ι, S₂ i k * ∫ w, d2f i k (Z t₀ w) ∂ν := by
    rw [integral_prod _ (hy_int i)]
    have hcomm (x y : E) : Z t₀ (x, y) = s₂ • y + s₁ • x := add_comm _ _
    simp_rw [hcomm, show ∀ x : E, ∫ y, y i * df i (s₂ • y + s₁ • x) ∂μ₂ =
        s₂ * ∑ k : ι, S₂ i k * ∫ y, d2f i k (s₂ • y + s₁ • x) ∂μ₂ from fun x ↦
      stein_affine_shift hS₂ (hdf_c1 i) (hdf_bdd i) (hdf_fderiv_bdd i) hs₂_pos.le (s₁ • x) i,
      ← hcomm, integral_const_mul]
    rw [← mul_assoc, show (2 * s₂)⁻¹ * s₂ = (1 / 2 : ℝ) by field_simp [hs₂_pos.ne']]
    congr 1
    rw [integral_finsetSum Finset.univ fun k _ ↦
      ((hd2f_int i k).integral_prod_left).const_mul (S₂ i k)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_const_mul, ← integral_prod _ (hd2f_int i k)]
  have hG_int_eq : ∫ w, G t₀ w ∂ν =
      (1 / 2) * ∫ w, (∑ i : ι, ∑ k : ι, (S₁ i k - S₂ i k) * d2f i k (Z t₀ w)) ∂ν := by
    simp_rw [hG_decomp]
    rw [integral_sub ((integrable_finsetSum Finset.univ fun i _ ↦ hx_int i).const_mul _)
      ((integrable_finsetSum Finset.univ fun i _ ↦ hy_int i).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ hx_int i,
      integral_finsetSum Finset.univ fun i _ ↦ hy_int i, Finset.mul_sum, Finset.mul_sum]
    simp_rw [hX_ibp, hY_ibp, ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hd2f_int i k).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hd2f_int i k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, sub_mul]
  rw [hG_int_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hpt (w : E × E) : ‖∑ i : ι, ∑ k : ι, (S₁ i k - S₂ i k) * d2f i k (Z t₀ w)‖ ≤ Δ * M₂ := by
    rw [Real.norm_eq_abs]
    calc |∑ i : ι, ∑ k : ι, (S₁ i k - S₂ i k) * d2f i k (Z t₀ w)|
        ≤ ∑ i : ι, ∑ k : ι, |(S₁ i k - S₂ i k) * d2f i k (Z t₀ w)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : ι, ∑ k : ι, Δ * |d2f i k (Z t₀ w)| := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hΔ i k) (abs_nonneg _)
      _ = Δ * ∑ i : ι, ∑ k : ι, |d2f i k (Z t₀ w)| := by simp only [← Finset.mul_sum]
      _ ≤ Δ * M₂ := mul_le_mul_of_nonneg_left (hf₂ (Z t₀ w)) hΔ_nn
  calc |∫ w, (∑ i : ι, ∑ k : ι, (S₁ i k - S₂ i k) * d2f i k (Z t₀ w)) ∂ν|
      ≤ ∫ w, ‖∑ i : ι, ∑ k : ι, (S₁ i k - S₂ i k) * d2f i k (Z t₀ w)‖ ∂ν := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ _w, Δ * M₂ ∂ν := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const _) (ae_of_all _ hpt)
    _ = Δ * M₂ := by simp [ν, integral_const]

end SteinAndSlepian

/-! ### Part 2.1: Global Mills Ratio Upper Bound -/

section MillsUpperBound

/-- **Global Mills ratio upper bound.** For every real `z`, the standard normal density satisfies
`φ(z) ≤ (max z 0 + 1) * Q(z)`. -/
theorem gaussianPDFReal_le_max_add_one_mul_gaussianQ (z : ℝ) :
    gaussianPDFReal 0 1 z ≤ (max z 0 + 1) * gaussianQ z := by
  have hden_pos : 0 < Real.sqrt (z ^ 2 + 4) + z :=
    neg_lt_iff_pos_add.mp (Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; linarith))
  have h1 : 2 * gaussianPDFReal 0 1 z < gaussianQ z * (Real.sqrt (z ^ 2 + 4) + z) :=
    (div_lt_iff₀ hden_pos).mp (two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ z)
  have hsqrt : Real.sqrt (z ^ 2 + 4) ≤ |z| + 2 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_abs z, abs_nonneg z]
  have hmax : |z| + z = 2 * max z 0 := by
    rcases le_total z 0 with hz | hz
    · rw [abs_of_nonpos hz, max_eq_right hz]; ring
    · rw [abs_of_nonneg hz, max_eq_left hz]; ring
  have h2 := mul_le_mul_of_nonneg_left (show Real.sqrt (z ^ 2 + 4) + z ≤ 2 * (max z 0 + 1) by
    linarith) (gaussianQ_nonneg z)
  linarith

end MillsUpperBound

/-! ### Part 2.2: Shifted Unit-Variance Gaussian Max Anti-Concentration -/

section UnitVarianceMaxAntiConc

private lemma map_sub_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ ι ↦ x i - x j) =
      gaussianReal 0 (S i i - 2 * S i j + S j j).toNNReal := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  let L : StrongDual ℝ (EuclideanSpace ℝ ι) :=
    EuclideanSpace.proj (𝕜 := ℝ) i - EuclideanSpace.proj (𝕜 := ℝ) j
  let v : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)
  have hL_inner : (L : EuclideanSpace ℝ ι → ℝ) = fun x ↦ ⟪v, x⟫ := by
    funext x; simp [L, v, inner_sub_left, PiLp.inner_apply]
  have hvar : Var[L; μ] = S i i - 2 * S i j + S j j := by
    rw [hL_inner, ← covariance_self (Measurable.aemeasurable (by fun_prop)),
      ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]
    have hsym : S j i = S i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian.eq i) j
    have hv_dot : v.ofLp ⬝ᵥ S *ᵥ v.ofLp = S i i - S i j - S j i + S j j := by
      simp [v, dotProduct, Matrix.mulVec, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    linarith
  change μ.map L = _
  rw [IsGaussian.map_eq_gaussianReal, L.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, map_zero, hvar]

private lemma entry_le_one_of_posSemidef_diag_one {ι : Type*} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1) (i j : ι) : S i j ≤ 1 := by
  classical
  have hsym : S j i = S i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian.eq i) j
  have hnn := hS.2 (Finsupp.single i (1 : ℝ) - Finsupp.single j (1 : ℝ))
  simp only [star_trivial, Finsupp.sum_sub_index, Finsupp.sum_single_index, mul_zero,
    mul_sub, mul_one, implies_true] at hnn
  rw [Finsupp.sum_sub_index (by intro _ _ _; ring), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)] at hnn
  linarith [hdiag i, hdiag j, hsym]

private lemma ae_eval_eq_of_cov_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1) {i j : ι} (hij : S i j = 1) :
    ∀ᵐ x ∂multivariateGaussian 0 S, x i = x j := by
  have hmap := map_sub_eval_multivariateGaussian hS i j
  rw [hdiag i, hdiag j, hij, show (1 - 2 * (1 : ℝ) + 1).toNNReal = 0 by norm_num,
    gaussianReal_zero_var] at hmap
  rw [ae_iff, show {x : EuclideanSpace ℝ ι | ¬ x i = x j} =
      (fun x : EuclideanSpace ℝ ι ↦ x i - x j) ⁻¹' ({(0 : ℝ)}ᶜ) by ext x; simp [sub_eq_zero],
    ← Measure.map_apply (by fun_prop) (measurableSet_singleton (0 : ℝ)).compl, hmap,
    Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl]
  simp

private lemma measure_eval_sub_eq_zero_of_cov_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1) {i j : ι}
    (hij : S i j < 1) (r : ℝ) :
    multivariateGaussian 0 S {x : EuclideanSpace ℝ ι | x i - x j = r} = 0 := by
  have hmap := map_sub_eval_multivariateGaussian hS i j
  rw [hdiag i, hdiag j] at hmap
  have hv : (1 - 2 * S i j + 1).toNNReal ≠ 0 := by
    intro h; have := congrArg (fun a : ℝ≥0 ↦ (a : ℝ)) h
    rw [Real.coe_toNNReal _ (by linarith), NNReal.coe_zero] at this; linarith
  change multivariateGaussian 0 S ((fun x : EuclideanSpace ℝ ι ↦ x i - x j) ⁻¹' {r}) = 0
  rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton r), hmap,
    gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ (measurableSet_singleton r)]
  simp

private lemma integrable_gaussianPDFReal_mul_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Integrable (fun t : ℝ ↦ gaussianPDFReal 0 1 t * ν.real (Set.Iic t)) volume := by
  have hmeas : Measurable fun t : ℝ ↦ ν.real (Set.Iic t) :=
    Monotone.measurable fun _ _ h ↦ measureReal_mono (Set.Iic_subset_Iic.mpr h)
  refine (integrable_gaussianPDFReal 0 1).mono'
    ((measurable_gaussianPDFReal 0 1).mul hmeas).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t),
    abs_of_nonneg measureReal_nonneg]
  exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 t) (measureReal_le_one_of_prob ν _)

private lemma measureReal_le_and_mem_of_indepFun_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U X : Ω → ℝ} (hU : Measurable U) (hX : Measurable X)
    (hind : IndepFun U X μ) (hXlaw : μ.map X = gaussianReal 0 1)
    {s : Set ℝ} (hs : MeasurableSet s) :
    μ.real {ω | U ω ≤ X ω ∧ X ω ∈ s} =
      ∫ t in s, gaussianPDFReal 0 1 t * (μ.map U).real (Set.Iic t) := by
  set ν : Measure ℝ := μ.map U
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  let A : Set (ℝ × ℝ) := {p | p.1 ≤ p.2 ∧ p.2 ∈ s}
  have hA : MeasurableSet A :=
    (measurableSet_le measurable_fst measurable_snd).inter (hs.preimage measurable_snd)
  have hμA : μ {ω | U ω ≤ X ω ∧ X ω ∈ s} =
      ∫⁻ t in s, ENNReal.ofReal (gaussianPDFReal 0 1 t * ν.real (Set.Iic t)) := by
    change μ ((fun ω ↦ (U ω, X ω)) ⁻¹' A) = _
    rw [← Measure.map_apply (hU.prodMk hX) hA,
      hind.map_prod_eq_prod_map_map hU.aemeasurable hX.aemeasurable, hXlaw,
      Measure.prod_apply_symm hA, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
    have hsec (t : ℝ) : ν ((fun u ↦ (u, t)) ⁻¹' A) = s.indicator (fun r ↦ ν (Set.Iic r)) t := by
      by_cases ht : t ∈ s
      · rw [Set.indicator_of_mem ht]; congr 1; ext u; simp [A, ht]
      · rw [Set.indicator_of_notMem ht, show (fun u ↦ (u, t)) ⁻¹' A = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr fun _ hu ↦ ht hu.2, measure_empty]
    rw [lintegral_congr fun t ↦ hsec t, lintegral_withDensity_eq_lintegral_mul₀
      (measurable_gaussianPDFReal 0 1).ennreal_ofReal.aemeasurable
      ((Monotone.measurable fun _ _ h ↦ measure_mono (Set.Iic_subset_Iic.mpr h)).indicator
        hs).aemeasurable, ← lintegral_indicator hs]
    refine lintegral_congr fun t ↦ ?_
    change ENNReal.ofReal (gaussianPDFReal 0 1 t) * s.indicator (fun r ↦ ν (Set.Iic r)) t = _
    by_cases ht : t ∈ s
    · simp only [Set.indicator_of_mem ht, ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 t),
        Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    · simp [ht]
  rw [Measure.real_def, hμA,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal_mul_cdf ν).integrableOn
      (ae_of_all _ fun t ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 t) measureReal_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun t _ ↦
      mul_nonneg (gaussianPDFReal_nonneg 0 1 t) measureReal_nonneg)]

private lemma indepFun_residual_sup'_eval_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i, S i i = 1) {T : Finset ι} (c : ι → ℝ) {j : ι} (hT' : (T.erase j).Nonempty) :
    IndepFun (fun x : EuclideanSpace ℝ ι ↦
        (T.erase j).sup' hT' fun k ↦ ((x k - S k j * x j) + (c k - c j)) / (1 - S k j))
      (fun x : EuclideanSpace ℝ ι ↦ x j) (multivariateGaussian 0 S) := by
  let κ := {k : ι // k ∈ T.erase j}
  let A : Matrix κ ι ℝ := Matrix.of fun k r ↦
    (if r = k.val then (1 : ℝ) else 0) - S k.val j * (if r = j then 1 else 0)
  let B : Matrix (Fin 1) ι ℝ := Matrix.of fun _ r ↦ if r = j then (1 : ℝ) else 0
  have hcross : A * S * Bᵀ = 0 := by
    ext k _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, A, B, Matrix.of_apply,
      mul_ite, mul_one, mul_zero, Finset.mem_univ, ↓reduceIte, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq']
    rw [hdiag j, mul_one, sub_self]
  let gU : EuclideanSpace ℝ κ → ℝ := fun v ↦
    Finset.univ.sup' (by obtain ⟨k₀, hk₀⟩ := hT'; exact ⟨⟨k₀, hk₀⟩, Finset.mem_univ _⟩)
      fun k : κ ↦ (v k + (c k.val - c j)) / (1 - S k.val j)
  let gX : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ w 0
  have hgU_meas : Measurable gU :=
    (Continuous.finset_sup'_apply _ fun k _ ↦
      (((continuous_eval_euclideanSpace k).add continuous_const).div_const _)).measurable
  have hcomp := ((TauCeti.Probability.indepFun_matrix_multivariateGaussian_iff 0 hS A B).2
    hcross).comp hgU_meas (continuous_eval_euclideanSpace (0 : Fin 1)).measurable
  have hU_eq : gU ∘ (fun x : EuclideanSpace ℝ ι ↦ A.toEuclideanLin x) =
      fun x : EuclideanSpace ℝ ι ↦
        (T.erase j).sup' hT' fun k ↦ ((x k - S k j * x j) + (c k - c j)) / (1 - S k j) := by
    funext x
    simp only [Function.comp_apply, gU]
    have hAv (k : κ) : (A.toEuclideanLin x) k = x k.val - S k.val j * x j := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, A, sub_mul, ite_mul,
        Finset.sum_sub_distrib]
    simp_rw [hAv]
    exact le_antisymm
      (Finset.sup'_le _ _ fun k _ ↦ Finset.le_sup' (f := fun r ↦
        ((x r - S r j * x j) + (c r - c j)) / (1 - S r j)) k.property)
      (Finset.sup'_le _ _ fun r hr ↦ Finset.le_sup' (f := fun k : κ ↦
        ((x k.val - S k.val j * x j) +
            (c k.val - c j)) / (1 - S k.val j)) (Finset.mem_univ ⟨r, hr⟩))
  have hX_eq : gX ∘ (fun x : EuclideanSpace ℝ ι ↦ B.toEuclideanLin x) =
      fun x : EuclideanSpace ℝ ι ↦ x j := by
    funext x; simp [gX, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, B]
  rwa [hU_eq, hX_eq] at hcomp

private lemma measureReal_sup'_add_Ioc_le_of_strict_cov
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1)
    {T : Finset ι} (hT : T.Nonempty) (hstrict : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → S i j < 1)
    (c : ι → ℝ) {a b M₀ : ℝ} (hab : a ≤ b) (hM₀ : 0 ≤ M₀) (hc : ∀ i ∈ T, b - c i ≤ M₀) :
    (multivariateGaussian 0 S).real
      {x | a < T.sup' hT (fun i ↦ x i + c i) ∧ T.sup' hT (fun i ↦ x i + c i) ≤ b} ≤
      (b - a) * (M₀ + 1) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  by_cases hcard : T.card = 1
  · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hcard
    have hset : {x : EuclideanSpace ℝ ι | a < ({j₀} : Finset ι).sup' hT (fun i ↦ x i + c i) ∧
        ({j₀} : Finset ι).sup' hT (fun i ↦ x i + c i) ≤ b} =
        (fun x : EuclideanSpace ℝ ι ↦ x j₀) ⁻¹' Set.Ioc (a - c j₀) (b - c j₀) := by
      ext x; simp only [Finset.sup'_singleton, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := j₀)
    rw [hdiag j₀] at hmp; simp only [PiLp.zero_apply, Real.toNNReal_one] at hmp
    rw [hset, Measure.real_def, hmp.measure_preimage measurableSet_Ioc.nullMeasurableSet,
      gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
      withDensity_apply _ measurableSet_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
        (ae_of_all _ fun t ↦ gaussianPDFReal_nonneg 0 1 t),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t _ ↦
        gaussianPDFReal_nonneg 0 1 t)]
    calc ∫ t in Set.Ioc (a - c j₀) (b - c j₀), gaussianPDFReal 0 1 t
        ≤ ∫ _t in Set.Ioc (a - c j₀) (b - c j₀), (M₀ + 1) :=
          setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t ht ↦
              (gaussianPDFReal_le_max_add_one_mul_gaussianQ t).trans <|
                (mul_le_of_le_one_right (by positivity) (gaussianQ_lt_one t).le).trans <| by
                  have hmax : max t 0 ≤ M₀ :=
                    max_le (by linarith [ht.2, hc j₀ (Finset.mem_singleton_self j₀)]) hM₀
                  linarith
      _ = (b - a) * (M₀ + 1) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (by linarith)]; ring
  · have hcard2 : 2 ≤ T.card := by have := hT.card_pos; omega
    let M : EuclideanSpace ℝ ι → ℝ := fun x ↦ T.sup' hT (fun i ↦ x i + c i)
    have hT'_ne (j : ι) (hj : j ∈ T) : (T.erase j).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]; intro hemp
      have h1 := Finset.card_erase_of_mem hj; rw [hemp, Finset.card_empty] at h1; omega
    let U (j : ι) (hj : j ∈ T) : EuclideanSpace ℝ ι → ℝ := fun x ↦
      (T.erase j).sup' (hT'_ne j hj) fun k ↦
        ((x k - S k j * x j) + (c k - c j)) / (1 - S k j)
    have hU_meas (j : ι) (hj : j ∈ T) : Measurable (U j hj) :=
      (Continuous.finset_sup'_apply (hT'_ne j hj) fun k _ ↦
        ((((continuous_eval_euclideanSpace k).sub
          (continuous_const.mul (continuous_eval_euclideanSpace j))).add
            continuous_const).div_const _)).measurable
    have hU_iff (j : ι) (hj : j ∈ T) (x : EuclideanSpace ℝ ι) :
        U j hj x ≤ x j ↔ M x = x j + c j := by
      constructor
      · intro hUle
        refine le_antisymm (Finset.sup'_le hT _ fun k hk ↦ ?_)
          (Finset.le_sup' (fun i ↦ x i + c i) hj)
        by_cases hkj : k = j
        · subst hkj; exact le_rfl
        · have hle := (Finset.le_sup' (f := fun k ↦
            ((x k - S k j * x j) + (c k - c j)) / (1 - S k j))
            (Finset.mem_erase.mpr ⟨hkj, hk⟩)).trans hUle
          rw [div_le_iff₀ (sub_pos.mpr (hstrict k hk j hj hkj))] at hle; linarith
      · intro hMeq
        refine Finset.sup'_le (hT'_ne j hj) _ fun k hk ↦ ?_
        have hle : x k + c k ≤ x j + c j :=
          (Finset.le_sup' (fun i ↦ x i + c i) (Finset.mem_of_mem_erase hk)).trans_eq hMeq
        rw [div_le_iff₀ (sub_pos.mpr (hstrict k (Finset.mem_of_mem_erase hk) j hj
          (Finset.ne_of_mem_erase hk)))]; linarith
    have hXlaw (j : ι) : μ.map (fun x : EuclideanSpace ℝ ι ↦ x j) = gaussianReal 0 1 := by
      have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := j)
      rw [hdiag j] at hmp; simpa using hmp.map_eq
    have hE_eq (j : ι) (hj : j ∈ T) :
        μ.real {x | U j hj x ≤ x j ∧ a < x j + c j ∧ x j + c j ≤ b} =
          ∫ y in Set.Ioc a b,
            gaussianPDFReal 0 1 (y - c j) * (μ.map (U j hj)).real (Set.Iic (y - c j)) := by
      have hset : {x : EuclideanSpace ℝ ι | U j hj x ≤ x j ∧ a < x j + c j ∧ x j + c j ≤ b} =
          {x | U j hj x ≤ x j ∧ x j ∈ Set.Ioc (a - c j) (b - c j)} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
      rw [hset, measureReal_le_and_mem_of_indepFun_gaussianReal (hU_meas j hj) (by fun_prop)
        (indepFun_residual_sup'_eval_multivariateGaussian hS hdiag c (hT'_ne j hj)) (hXlaw j)
        measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      rw [← integral_add_right_eq_self ((Set.Ioc a b).indicator fun y ↦
        gaussianPDFReal 0 1 (y - c j) * (μ.map (U j hj)).real (Set.Iic (y - c j))) (c j)]
      congr 1; funext t
      by_cases ht : t ∈ Set.Ioc (a - c j) (b - c j)
      · have ht' : t + c j ∈ Set.Ioc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht', add_sub_cancel_right]
      · have ht' : t + c j ∉ Set.Ioc a b := fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
    have hF_ge (j : ι) (hj : j ∈ T) (y : ℝ) :
        gaussianQ (y - c j) * (μ.map (U j hj)).real (Set.Iic (y - c j)) ≤
          μ.real {x | M x = x j + c j ∧ y < x j + c j} := by
      have hset : {x : EuclideanSpace ℝ ι | M x = x j + c j ∧ y < x j + c j} =
          {x | U j hj x ≤ x j ∧ x j ∈ Set.Ioi (y - c j)} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, hU_iff j hj]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
      rw [hset, measureReal_le_and_mem_of_indepFun_gaussianReal (hU_meas j hj) (by fun_prop)
        (indepFun_residual_sup'_eval_multivariateGaussian hS hdiag c (hT'_ne j hj)) (hXlaw j)
        measurableSet_Ioi]
      have : IsProbabilityMeasure (μ.map (U j hj)) :=
        (Measure.isProbabilityMeasure_map_iff (hU_meas j hj).aemeasurable).mpr inferInstance
      rw [gaussianQ_eq_integral_gaussianPDFReal, ← integral_mul_const]
      refine setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).integrableOn.mul_const _)
        (integrable_gaussianPDFReal_mul_cdf (μ.map (U j hj))).integrableOn measurableSet_Ioi
        fun t ht ↦ mul_le_mul_of_nonneg_left
          (measureReal_mono (Set.Iic_subset_Iic.mpr (Set.mem_Ioi.mp ht).le))
          (gaussianPDFReal_nonneg 0 1 t)
    have hsum_F_le_one (y : ℝ) :
        ∑ j ∈ T, μ.real {x | M x = x j + c j ∧ y < x j + c j} ≤ 1 := by
      have hM_meas : Measurable M :=
        (Continuous.finset_sup'_apply hT fun i _ ↦
          (continuous_eval_euclideanSpace i).add continuous_const).measurable
      have hmeas (j : ι) :
          MeasurableSet {x : EuclideanSpace ℝ ι | M x = x j + c j ∧ y < x j + c j} := by
        have hj : Measurable fun x : EuclideanSpace ℝ ι ↦ x j + c j :=
          ((continuous_eval_euclideanSpace j).add continuous_const).measurable
        exact (measurableSet_eq_fun hM_meas hj).inter (measurableSet_lt measurable_const hj)
      have haedisj : Set.Pairwise (T : Set ι) (Function.onFun (AEDisjoint μ)
          fun j ↦ {x : EuclideanSpace ℝ ι | M x = x j + c j ∧ y < x j + c j}) :=
        fun j₁ hj₁ j₂ hj₂ hne ↦
          measure_mono_null (t := {x : EuclideanSpace ℝ ι | x j₁ - x j₂ = c j₂ - c j₁})
            (fun x ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ by simp only [Set.mem_ofPred_eq]; linarith)
            (measure_eval_sub_eq_zero_of_cov_lt_one hS hdiag (hstrict j₁ hj₁ j₂ hj₂ hne) _)
      rw [← measureReal_biUnion_finset₀ haedisj (fun j _ ↦ (hmeas j).nullMeasurableSet)]
      exact measureReal_le_one_of_prob μ _
    have hcover : {x : EuclideanSpace ℝ ι | a < M x ∧ M x ≤ b} ⊆
        ⋃ j : T, {x | U j.val j.property x ≤ x j.val ∧ a < x j.val + c j.val ∧
            x j.val + c j.val ≤ b} := by
      intro x ⟨ha, hb⟩
      obtain ⟨j, hj, hMeq⟩ := Finset.exists_mem_eq_sup' hT (fun i ↦ x i + c i)
      refine Set.mem_iUnion.mpr ⟨⟨j, hj⟩, (hU_iff j hj x).mpr hMeq, ?_, ?_⟩ <;> linarith
    have hint_j (j : T) : IntegrableOn (fun y : ℝ ↦
        gaussianPDFReal 0 1 (y - c j.val) * (μ.map (U j.val j.property)).real (Set.Iic (y -
            c j.val)))
        (Set.Ioc a b) volume := by
      have : IsProbabilityMeasure (μ.map (U j.val j.property)) :=
        (Measure.isProbabilityMeasure_map_iff
            (hU_meas j.val j.property).aemeasurable).mpr inferInstance
      exact ((integrable_gaussianPDFReal_mul_cdf (μ.map (U j.val j.property))).comp_sub_right
        (c j.val)).integrableOn
    have hpt_sum (y : ℝ) (hy : y ∈ Set.Ioc a b) :
        ∑ j : T, gaussianPDFReal 0 1 (y - c j.val) *
            (μ.map (U j.val j.property)).real (Set.Iic (y - c j.val)) ≤ M₀ + 1 := by
      calc ∑ j : T, gaussianPDFReal 0 1 (y - c j.val) *
              (μ.map (U j.val j.property)).real (Set.Iic (y - c j.val))
          ≤ ∑ j : T, (M₀ + 1) * μ.real {x | M x = x j.val + c j.val ∧ y < x j.val + c j.val} :=
            Finset.sum_le_sum fun j _ ↦ by
              have hmax : max (y - c j.val) 0 ≤ M₀ :=
                  max_le (by linarith [hy.2, hc j.val j.property]) hM₀
              have hmills : gaussianPDFReal 0 1 (y - c j.val) ≤
                  (M₀ + 1) * gaussianQ (y - c j.val) :=
                (gaussianPDFReal_le_max_add_one_mul_gaussianQ (y - c j.val)).trans
                  (mul_le_mul_of_nonneg_right (by linarith) (gaussianQ_nonneg _))
              calc gaussianPDFReal 0 1 (y -
                  c j.val) * (μ.map (U j.val j.property)).real (Set.Iic (y - c j.val))
                  ≤ (M₀ + 1) * (gaussianQ (y - c j.val) *
                      (μ.map (U j.val j.property)).real (Set.Iic (y - c j.val))) := by
                    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmills measureReal_nonneg
                _ ≤ (M₀ + 1) * μ.real {x | M x = x j.val + c j.val ∧ y < x j.val + c j.val} :=
                    mul_le_mul_of_nonneg_left (hF_ge j.val j.property y) (by linarith)
        _ = (M₀ + 1) * ∑ j ∈ T, μ.real {x | M x = x j + c j ∧ y < x j + c j} := by
            rw [← Finset.mul_sum]; congr 1
            exact Finset.sum_coe_sort T fun j ↦ μ.real {x | M x = x j + c j ∧ y < x j + c j}
        _ ≤ M₀ + 1 := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (hsum_F_le_one y) (by linarith)
    calc μ.real {x | a < M x ∧ M x ≤ b}
        ≤ ∫ y in Set.Ioc a b, ∑ j : T,
            gaussianPDFReal 0 1 (y - c j.val) * (μ.map (U j.val j.property)).real (Set.Iic (y -
                c j.val)) :=
          (((measureReal_mono hcover).trans (measureReal_iUnion_fintype_le _)).trans_eq
            (Finset.sum_congr rfl fun j _ ↦ hE_eq j.val j.property)).trans_eq
            (integral_finsetSum Finset.univ fun j _ ↦ hint_j j).symm
      _ ≤ ∫ _y in Set.Ioc a b, (M₀ + 1) :=
          setIntegral_mono_on (integrable_finsetSum Finset.univ fun j _ ↦ hint_j j)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt_sum
      _ = (b - a) * (M₀ + 1) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- **Shifted unit-variance Gaussian max anti-concentration.** Let `S` be positive semidefinite
with unit diagonal `S i i = 1`, let `c : ι → ℝ` be deterministic shifts, and let `a ≤ b` and
`M₀ ≥ 0` satisfy `b - c i ≤ M₀` for all `i`. Then
`P(a < max_i (x_i + c_i) ≤ b) ≤ (b - a) * (M₀ + 1)`. -/
theorem measureReal_sup'_add_Ioc_le_of_diag_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hdiag : ∀ i, S i i = 1)
    (c : ι → ℝ) {a b M₀ : ℝ} (hab : a ≤ b) (hM₀ : 0 ≤ M₀) (hc : ∀ i, b - c i ≤ M₀) :
    (multivariateGaussian 0 S).real
      {x | a < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i + c i) ∧
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i + c i) ≤ b} ≤
      (b - a) * (M₀ + 1) := by
  classical
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  let cls (i : ι) : Finset ι := Finset.univ.filter fun j ↦ S i j = 1
  have hcls_self (i : ι) : i ∈ cls i := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdiag i⟩
  have hcls_ne (i : ι) : (cls i).Nonempty := ⟨i, hcls_self i⟩
  have hcls_eq {i j : ι} (hij : S i j = 1) : cls i = cls j := by
    ext k; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsym1 : S i k = S k i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian.eq k) i
    have hsym2 : S j k = S k j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian.eq k) j
    have hcov : S k i = S k j := by
      rw [← covariance_eval_multivariateGaussian (μ := 0) hS k i,
        ← covariance_eval_multivariateGaussian (μ := 0) hS k j]
      exact TauCeti.covariance_congr_ae EventuallyEq.rfl (ae_eval_eq_of_cov_eq_one hS hdiag hij)
    rw [hsym1, hsym2, hcov]
  let repSet (A : Finset ι) (hA : A.Nonempty) : ι :=
    Classical.choose (Finset.exists_max_image A c hA)
  have hrepSet_eq {A B : Finset ι} (hA : A.Nonempty) (hB : B.Nonempty) (h : A = B) :
      repSet A hA = repSet B hB := by subst h; rfl
  let rep (i : ι) : ι := repSet (cls i) (hcls_ne i)
  have hrep_cov (i : ι) : S i (rep i) = 1 :=
    (Finset.mem_filter.mp
      (Classical.choose_spec (Finset.exists_max_image (cls i) c (hcls_ne i))).1).2
  have hrep_c (i : ι) : c i ≤ c (rep i) :=
    (Classical.choose_spec (Finset.exists_max_image (cls i) c (hcls_ne i))).2 i (hcls_self i)
  let T : Finset ι := Finset.univ.image rep
  have hT : T.Nonempty := Finset.univ_nonempty.image rep
  have hstrict : ∀ j₁ ∈ T, ∀ j₂ ∈ T, j₁ ≠ j₂ → S j₁ j₂ < 1 := by
    intro j₁ hj₁ j₂ hj₂ hne
    refine lt_of_le_of_ne (entry_le_one_of_posSemidef_diag_one hS hdiag j₁ j₂) fun heq ↦ hne ?_
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hj₁; obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hj₂
    exact hrepSet_eq (hcls_ne i₁) (hcls_ne i₂)
      ((hcls_eq (hrep_cov i₁)).trans ((hcls_eq heq).trans (hcls_eq (hrep_cov i₂)).symm))
  have hae_eq : ∀ᵐ x ∂μ, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i + c i) =
      T.sup' hT (fun j ↦ x j + c j) := by
    refine (ae_all_iff.mpr fun i ↦ ae_eval_eq_of_cov_eq_one hS hdiag (hrep_cov i)).mono fun x hx ↦
      le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
        (Finset.sup'_le hT _ fun j _ ↦ Finset.le_sup' (fun i ↦ x i + c i) (Finset.mem_univ j))
    calc x i + c i = x (rep i) + c i := by rw [hx i]
      _ ≤ x (rep i) + c (rep i) := by linarith [hrep_c i]
      _ ≤ T.sup' hT (fun j ↦ x j + c j) :=
          Finset.le_sup' (fun j ↦ x j + c j) (Finset.mem_image_of_mem rep (Finset.mem_univ i))
  rw [measureReal_congr
    (t := {x | a < T.sup' hT (fun j ↦ x j + c j) ∧ T.sup' hT (fun j ↦ x j + c j) ≤ b})
    (hae_eq.mono fun x hx ↦ by simp only [Set.mem_ofPred_eq, hx])]
  exact measureReal_sup'_add_Ioc_le_of_strict_cov hS hdiag hT hstrict c hab hM₀ fun i _ ↦ hc i

end UnitVarianceMaxAntiConc

/-! ### Part 2.3: Unequal-Variance Signed and Absolute Max Anti-Concentration -/

section UnequalVarianceMaxAntiConc

private lemma measureReal_eval_Ioi_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i : ι} (hσ : 0 < Real.sqrt (S i i)) (t : ℝ) :
    (multivariateGaussian 0 S).real {y : EuclideanSpace ℝ ι | t < y i} =
      gaussianQ (t / Real.sqrt (S i i)) := by
  set σ : ℝ := Real.sqrt (S i i)
  have hSii : 0 ≤ S i i := hS.diag_nonneg
  have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
  have hscale : (gaussianReal 0 1).map (fun u : ℝ ↦ σ * u) = gaussianReal 0 (S i i).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; apply NNReal.coe_injective; simp [σ, Real.sq_sqrt hSii, Real.coe_toNNReal _ hSii]
  change (multivariateGaussian 0 S).real ((fun y : EuclideanSpace ℝ ι ↦ y i) ⁻¹' Set.Ioi t) = _
  rw [Measure.real_def, hmp.measure_preimage measurableSet_Ioi.nullMeasurableSet, PiLp.zero_apply,
    ← hscale, Measure.map_apply (by fun_prop) measurableSet_Ioi, ← Measure.real_def,
    gaussianQ_eq_measureReal_Ioi]
  congr 1; ext u; simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀ hσ, mul_comm u σ]

private lemma measure_eval_eq_zero_of_diag_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i : ι} (hpos : 0 < S i i) (r : ℝ) :
    multivariateGaussian 0 S {y : EuclideanSpace ℝ ι | y i = r} = 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
  have hv : (S i i).toNNReal ≠ 0 := by
    intro h; have := congrArg (fun a : ℝ≥0 ↦ (a : ℝ)) h
    rw [Real.coe_toNNReal _ hpos.le, NNReal.coe_zero] at this; linarith
  change multivariateGaussian 0 S ((fun y : EuclideanSpace ℝ ι ↦ y i) ⁻¹' {r}) = 0
  rw [hmp.measure_preimage (measurableSet_singleton r).nullMeasurableSet, PiLp.zero_apply,
    gaussianReal_of_var_ne_zero 0 hv, withDensity_apply _ (measurableSet_singleton r)]
  simp

private lemma measureReal_abs_sup'_sub_le_rescaled {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {σMin : ℝ} (hσMin : 0 < σMin)
    (hdiag : ∀ i, σMin ≤ Real.sqrt (S i i)) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (multivariateGaussian 0 S).real
      {y | |Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) - x| ≤ δ} ≤
      (2 * δ / σMin) * ((max x 0 + δ) / σMin + 1) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  let σ : ι → ℝ := fun i ↦ Real.sqrt (S i i)
  have hσ_pos (i : ι) : 0 < σ i := hσMin.trans_le (hdiag i)
  have hSii_pos (i : ι) : 0 < S i i := by
    nlinarith [hσ_pos i, Real.sq_sqrt (hS.diag_nonneg (i := i))]
  let D : Matrix ι ι ℝ := Matrix.diagonal fun i ↦ (σ i)⁻¹
  set S' : Matrix ι ι ℝ := D * S * Dᵀ
  have hS'_psd : S'.PosSemidef := by
    simpa only [S', Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same D
  have hS'_diag (i : ι) : S' i i = 1 := by
    have hsq : σ i ^ 2 = S i i := Real.sq_sqrt hS.diag_nonneg
    have hne : σ i ≠ 0 := (hσ_pos i).ne'
    simp only [S', D, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [← hsq]; field_simp [hne]
  have hmap : μ.map D.toEuclideanLin = multivariateGaussian 0 S' := by
    simpa [S'] using TauCeti.Probability.map_affine_multivariateGaussian 0 hS D 0
  have hD_apply (y : EuclideanSpace ℝ ι) (i : ι) : (D.toEuclideanLin y) i = y i / σ i := by
    simp [D, Matrix.toEuclideanLin, Matrix.mulVec_diagonal, div_eq_inv_mul]
  have hbdry_zero : μ {y : EuclideanSpace ℝ ι |
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) = x - δ} = 0 := by
    refine measure_mono_null (t := ⋃ i : ι, {y : EuclideanSpace ℝ ι | y i = x - δ})
      (fun y hy ↦ ?_) (measure_iUnion_null fun i ↦
        measure_eval_eq_zero_of_diag_pos hS (hSii_pos i) (x - δ))
    rw [Set.mem_ofPred_eq] at hy
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ y i)
    exact Set.mem_iUnion.mpr ⟨i, by rw [Set.mem_ofPred_eq, ← hi, hy]⟩
  let E_ioc : Set (EuclideanSpace ℝ ι) :=
    {y | x - δ < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) ≤ x + δ}
  have hle_ioc : μ.real {y | |Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) - x| ≤ δ} ≤
      μ.real E_ioc := by
    have hsub : {y : EuclideanSpace ℝ ι |
          |Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) - x| ≤ δ} ⊆
        E_ioc ∪ {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) = x - δ} := by
      intro y hy; rw [Set.mem_ofPred_eq, abs_le] at hy
      rcases eq_or_lt_of_le (show x - δ ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) by
        linarith [hy.1]) with heq | hlt
      · exact Or.inr heq.symm
      · exact Or.inl ⟨hlt, by linarith [hy.2]⟩
    calc μ.real {y | |Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) - x| ≤ δ}
        ≤ μ.real E_ioc +
            μ.real {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) = x - δ} :=
          (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ = μ.real E_ioc := by simp only [Measure.real_def, hbdry_zero, ENNReal.toReal_zero, add_zero]
  let B : Set (EuclideanSpace ℝ ι) :=
    {z | -(δ / σMin) < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ z i + (-x / σ i)) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ z i + (-x / σ i)) ≤ δ / σMin}
  have hB_meas : MeasurableSet B := by
    have hsup_cont : Continuous fun z : EuclideanSpace ℝ ι ↦
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ z i + (-x / σ i)) :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
        (continuous_eval_euclideanSpace i).add continuous_const
    exact (measurableSet_lt measurable_const hsup_cont.measurable).inter
      (measurableSet_le hsup_cont.measurable measurable_const)
  have hE_sub : E_ioc ⊆ D.toEuclideanLin ⁻¹' B := by
    intro y ⟨hlo, hhi⟩; simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, hD_apply]
    constructor
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ y i)
      have h1 : -(δ / σMin) ≤ -(δ / σ i₀) :=
        neg_le_neg (div_le_div_of_nonneg_left hδ.le hσMin (hdiag i₀))
      have h2 : -(δ / σ i₀) < y i₀ / σ i₀ + -x / σ i₀ := by
        rw [← add_div, ← neg_div]; exact div_lt_div_of_pos_right (by linarith) (hσ_pos i₀)
      exact (h1.trans_lt h2).trans_le
        (Finset.le_sup' (fun i ↦ y i / σ i + -x / σ i) (Finset.mem_univ i₀))
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      have hyi : y i ≤ x + δ := (Finset.le_sup' (fun j ↦ y j) (Finset.mem_univ i)).trans hhi
      exact (by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (hσ_pos i).le :
        y i / σ i + -x / σ i ≤ δ / σ i).trans (div_le_div_of_nonneg_left hδ.le hσMin (hdiag i))
  have hB_bound := measureReal_sup'_add_Ioc_le_of_diag_eq_one hS'_psd hS'_diag
    (fun i ↦ -x / σ i) (a := -(δ / σMin)) (b := δ / σMin) (M₀ := (max x 0 + δ) / σMin)
    (by linarith [div_pos hδ hσMin]) (by positivity) fun i ↦ by
      have hx_le : x / σ i ≤ max x 0 / σMin :=
        (div_le_div_of_nonneg_right (le_max_left x 0) (hσ_pos i).le).trans
          (div_le_div_of_nonneg_left (le_max_right x 0) hσMin (hdiag i))
      rw [show δ / σMin - -x / σ i = δ / σMin + x / σ i by ring,
        show (max x 0 + δ) / σMin = max x 0 / σMin + δ / σMin by ring]; linarith
  calc μ.real {y | |Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) - x| ≤ δ}
      ≤ μ.real (D.toEuclideanLin ⁻¹' B) := hle_ioc.trans (measureReal_mono hE_sub)
    _ = (multivariateGaussian 0 S').real B := by
        rw [Measure.real_def,
          ← Measure.map_apply (LinearMap.continuous_of_finiteDimensional _).measurable hB_meas,
          hmap, ← Measure.real_def]
    _ ≤ (δ / σMin - -(δ / σMin)) * ((max x 0 + δ) / σMin + 1) := hB_bound
    _ = (2 * δ / σMin) * ((max x 0 + δ) / σMin + 1) := by ring

/-- **Unequal-variance signed Gaussian max anti-concentration.** Let `S` be positive semidefinite
with coordinate standard deviations `√(S i i) ∈ [σMin, σMax]` for `0 < σMin ≤ σMax`. Then for
every `δ > 0` and `x : ℝ`, `P(|max_i y_i - x| ≤ δ)` is bounded by
`(2 δ / σMin) * (3 + (σMax / σMin) * (√(2 log |ι|) + √(2 |log (σMin / δ)|)))`. -/
theorem measureReal_abs_sup'_sub_le_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {σMin σMax : ℝ}
    (hσMin : 0 < σMin) (hσ : σMin ≤ σMax)
    (hdiag : ∀ i, σMin ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ σMax)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (multivariateGaussian 0 S).real
      {y | |Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) - x| ≤ δ} ≤
      (2 * δ / σMin) * (3 + (σMax / σMin) *
        (Real.sqrt (2 * Real.log (Fintype.card ι)) +
          Real.sqrt (2 * |Real.log (σMin / δ)|))) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  set N : ℕ := Fintype.card ι
  set R : ℝ := (2 * δ / σMin) * (3 + (σMax / σMin) *
    (Real.sqrt (2 * Real.log N) + Real.sqrt (2 * |Real.log (σMin / δ)|)))
  have hσMax : 0 < σMax := hσMin.trans_le hσ
  have hR_ge : 6 * δ / σMin ≤ R := by
    have hnn : 0 ≤ (σMax / σMin) *
        (Real.sqrt (2 * Real.log N) + Real.sqrt (2 * |Real.log (σMin / δ)|)) := by positivity
    calc 6 * δ / σMin = (2 * δ / σMin) * 3 := by ring
      _ ≤ R := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  by_cases hbig : σMin ≤ 6 * δ
  · exact (measureReal_le_one_of_prob μ _).trans (((one_le_div hσMin).mpr hbig).trans hR_ge)
  · push Not at hbig
    have hlog_pos : 0 < Real.log (σMin / δ) :=
      Real.log_pos (by linarith [(lt_div_iff₀ hδ).mpr (by linarith : 6 * δ < σMin)])
    have hlog_abs : |Real.log (σMin / δ)| = Real.log (σMin / δ) := abs_of_pos hlog_pos
    set u : ℝ := Real.sqrt (2 * Real.log N)
    set v : ℝ := Real.sqrt (2 * Real.log (σMin / δ))
    set T₀ : ℝ := σMax * (u + v)
    by_cases hx : x ≤ T₀ + δ
    · have hmax_le : max x 0 ≤ T₀ + δ := max_le hx (by positivity)
      have hfrac : 2 * δ / σMin ≤ 2 := (div_le_iff₀ hσMin).mpr (by linarith)
      have hfac : (max x 0 + δ) / σMin + 1 ≤ 3 + (σMax / σMin) * (u + v) := by
        calc (max x 0 + δ) / σMin + 1
            ≤ (T₀ + δ + δ) / σMin + 1 := by gcongr
          _ = (σMax / σMin) * (u + v) + 2 * δ / σMin + 1 := by dsimp only [T₀]; ring
          _ ≤ 3 + (σMax / σMin) * (u + v) := by linarith
      calc μ.real {y | |Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) - x| ≤ δ}
          ≤ (2 * δ / σMin) * ((max x 0 + δ) / σMin + 1) :=
            measureReal_abs_sup'_sub_le_rescaled hS hσMin (fun i ↦ (hdiag i).1) hδ x
        _ ≤ (2 * δ / σMin) * (3 + (σMax / σMin) * (u + v)) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = R := by dsimp only [R, u, v]; rw [hlog_abs]
    · push Not at hx
      have hsub : {y : EuclideanSpace ℝ ι |
            |Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) - x| ≤ δ} ⊆
          ⋃ i : ι, {y : EuclideanSpace ℝ ι | T₀ < y i} := fun y hy ↦ by
        rw [Set.mem_ofPred_eq, abs_le] at hy
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ y i)
        exact Set.mem_iUnion.mpr ⟨i, by rw [Set.mem_ofPred_eq]; linarith⟩
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
      have hlogN_nn : 0 ≤ Real.log N :=
        Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
      have htail (i : ι) :
          μ.real {y : EuclideanSpace ℝ ι | T₀ < y i} ≤ (1 / 2) * ((N : ℝ)⁻¹ * (δ / σMin)) := by
        have hσi_pos : 0 < Real.sqrt (S i i) := hσMin.trans_le (hdiag i).1
        rw [measureReal_eval_Ioi_multivariateGaussian hS hσi_pos T₀]
        have huv_le : u + v ≤ T₀ / Real.sqrt (S i i) := (le_div_iff₀ hσi_pos).mpr
          ((mul_le_mul_of_nonneg_left (hdiag i).2 (by positivity)).trans_eq (mul_comm _ _))
        have hsq : 2 * Real.log N + 2 * Real.log (σMin / δ) ≤ (u + v) ^ 2 := by
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log N),
            Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (σMin / δ)),
            mul_nonneg (Real.sqrt_nonneg (2 * Real.log N))
              (Real.sqrt_nonneg (2 * Real.log (σMin / δ)))]
        have hexp : Real.exp (-(u + v) ^ 2 / 2) ≤ (N : ℝ)⁻¹ * (δ / σMin) :=
          (Real.exp_le_exp.mpr (by linarith : -(u + v) ^ 2 / 2 ≤ -(Real.log N +
            Real.log (σMin / δ)))).trans_eq <| by
            rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hN_pos,
              Real.exp_log (div_pos hσMin hδ), inv_div]
        exact (antitone_gaussianQ huv_le).trans
          ((gaussianQ_le_half_mul_exp_neg_sq_div_two (x := u + v) (by positivity)).trans
            (mul_le_mul_of_nonneg_left hexp (by norm_num)))
      calc μ.real {y | |Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) - x| ≤ δ}
          ≤ ∑ _i : ι, (1 / 2) * ((N : ℝ)⁻¹ * (δ / σMin)) :=
            ((measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)).trans
              (Finset.sum_le_sum fun i _ ↦ htail i)
        _ = (1 / 2) * (δ / σMin) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            change (N : ℝ) * _ = _; field_simp [hN_pos.ne']
        _ ≤ R := by
            have hpos : 0 ≤ δ / σMin := by positivity
            linarith [show 6 * δ / σMin = 6 * (δ / σMin) by ring, hR_ge]

/-- Half-open interval anti-concentration for the signed maximum of a centered multivariate
Gaussian. -/
theorem measureReal_sup'_Ioc_le_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {σMin σMax : ℝ}
    (hσMin : 0 < σMin) (hσ : σMin ≤ σMax)
    (hdiag : ∀ i, σMin ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ σMax)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (multivariateGaussian 0 S).real
      {y | x < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) ∧
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) ≤ x + δ} ≤
      (2 * δ / σMin) * (3 + (σMax / σMin) *
        (Real.sqrt (2 * Real.log (Fintype.card ι)) +
          Real.sqrt (2 * |Real.log (σMin / δ)|))) := by
  refine (measureReal_mono ?_).trans
    (measureReal_abs_sup'_sub_le_multivariateGaussian hS hσMin hσ hdiag hδ x)
  intro y ⟨hlo, hhi⟩; rw [Set.mem_ofPred_eq, abs_le]; exact ⟨by linarith, by linarith⟩

/-- Half-open interval anti-concentration for the absolute maximum `max_i |y_i|` of a centered
multivariate Gaussian, obtained by symmetry `-y ~ y`. -/
theorem measureReal_sup'_abs_Ioc_le_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {σMin σMax : ℝ}
    (hσMin : 0 < σMin) (hσ : σMin ≤ σMax)
    (hdiag : ∀ i, σMin ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ σMax)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (multivariateGaussian 0 S).real
      {y | x < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ∧
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x + δ} ≤
      (4 * δ / σMin) * (3 + (σMax / σMin) *
        (Real.sqrt (2 * Real.log (Fintype.card ι)) +
          Real.sqrt (2 * |Real.log (σMin / δ)|))) := by
  set μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  let Apos : Set (EuclideanSpace ℝ ι) :=
    {y | x < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) ≤ x + δ}
  let Aneg : Set (EuclideanSpace ℝ ι) :=
    {y | x < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (-y) i) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (-y) i) ≤ x + δ}
  have hsub : {y : EuclideanSpace ℝ ι |
        x < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ∧
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x + δ} ⊆ Apos ∪ Aneg := by
    intro y ⟨hlo, hhi⟩
    have hpos_le : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) ≤ x + δ :=
      (Finset.sup'_le _ _ fun i _ ↦ (le_abs_self (y i)).trans
        (Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ i))).trans hhi
    have hneg_le : Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (-y) i) ≤ x + δ :=
      (Finset.sup'_le _ _ fun i _ ↦ (neg_le_abs (y i)).trans
        (Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ i))).trans hhi
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |y i|)
    rcases le_total 0 (y i) with hyi | hyi
    · rw [abs_of_nonneg hyi] at hi
      exact Or.inl ⟨(hi ▸ hlo).trans_le (Finset.le_sup' (fun j ↦ y j) (Finset.mem_univ i)), hpos_le⟩
    · rw [abs_of_nonpos hyi] at hi
      exact Or.inr ⟨(hi ▸ hlo).trans_le (Finset.le_sup' (fun j ↦ (-y) j) (Finset.mem_univ i)),
        hneg_le⟩
  have hApos_meas : MeasurableSet Apos :=
    let hcont : Continuous fun y : EuclideanSpace ℝ ι ↦
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ continuous_eval_euclideanSpace i
    (measurableSet_lt measurable_const hcont.measurable).inter
      (measurableSet_le hcont.measurable measurable_const)
  have hsym : μ.real Aneg = μ.real Apos := by
    change μ.real ((fun y : EuclideanSpace ℝ ι ↦ -y) ⁻¹' Apos) = _
    rw [Measure.real_def, ← Measure.map_apply measurable_neg hApos_meas,
      IsGaussian.map_neg_eq_self μ integral_id_multivariateGaussian, Measure.real_def]
  calc μ.real {y | x < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ∧
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x + δ}
      ≤ μ.real Apos + μ.real Aneg := (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ = 2 * μ.real Apos := by rw [hsym]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left
          (measureReal_sup'_Ioc_le_multivariateGaussian hS hσMin hσ hdiag hδ x) zero_le_two
        ).trans_eq (by ring)

/-- CDF-increment anti-concentration for the absolute maximum `max_i |y_i|` of a centered
multivariate Gaussian. -/
theorem abs_measureReal_sup'_abs_le_sub_le_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {σMin σMax : ℝ}
    (hσMin : 0 < σMin) (hσ : σMin ≤ σMax)
    (hdiag : ∀ i, σMin ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ σMax)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |(multivariateGaussian 0 S).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x + δ} -
     (multivariateGaussian 0 S).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x}| ≤
      (4 * δ / σMin) * (3 + (σMax / σMin) *
        (Real.sqrt (2 * Real.log (Fintype.card ι)) +
          Real.sqrt (2 * |Real.log (σMin / δ)|))) := by
  let B₁ : Set (EuclideanSpace ℝ ι) :=
    {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x}
  let B₂ : Set (EuclideanSpace ℝ ι) :=
    {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x + δ}
  have hB₁_meas : MeasurableSet B₁ :=
    measurableSet_le continuous_sup'_abs_euclideanSpace.measurable measurable_const
  have hsub : B₁ ⊆ B₂ := fun y hy ↦ by rw [Set.mem_ofPred_eq] at hy ⊢; linarith
  have hdiff : B₂ \ B₁ =
      {y | x < Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ∧
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x + δ} := by
    ext y; simp only [B₁, B₂, Set.mem_sdiff, Set.mem_ofPred_eq, not_le, and_comm]
  rw [← measureReal_sdiff hsub hB₁_meas, hdiff, abs_of_nonneg measureReal_nonneg]
  exact measureReal_sup'_abs_Ioc_le_multivariateGaussian hS hσMin hσ hdiag hδ x

end UnequalVarianceMaxAntiConc

/-! ### Part 2.4: Uniform Variance-Floor Anti-Concentration (`sSup` and `HasLaw` Forms) -/

section UniformMaxAntiConc

/-- Explicit universal variance-floor constant `12 / c + 4 √2 (1 + √|log c|) / c²` for uniform
Gaussian max anti-concentration. -/
def gaussianMaxAntiConcConst (c : ℝ) : ℝ :=
  12 / c + 4 * Real.sqrt 2 * (1 + Real.sqrt |Real.log c|) / c ^ 2

/-- Defining formula for `ProbabilityTheory.gaussianMaxAntiConcConst`. -/
theorem gaussianMaxAntiConcConst_def (c : ℝ) :
    gaussianMaxAntiConcConst c =
      12 / c + 4 * Real.sqrt 2 * (1 + Real.sqrt |Real.log c|) / c ^ 2 := by
  rfl

/-- For every positive variance floor `c > 0`, `gaussianMaxAntiConcConst c` is strictly positive. -/
theorem gaussianMaxAntiConcConst_pos {c : ℝ} (hc : 0 < c) : 0 < gaussianMaxAntiConcConst c := by
  rw [gaussianMaxAntiConcConst_def]; positivity

private lemma gaussian_max_abs_antiConcentration_explicit
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {c : ℝ} (hc : 0 < c) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {L : ℝ} (hL : 1 < L) (hdiag : ∀ i, c ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ L)
    {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |(multivariateGaussian 0 S).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x + δ} -
     (multivariateGaussian 0 S).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x}| ≤
      gaussianMaxAntiConcConst c * L * δ *
        (1 + Real.sqrt (Real.log (Fintype.card ι)) +
          Real.sqrt |Real.log δ| + Real.sqrt (Real.log L)) := by
  have hcL : c ≤ L := let i₀ := Classical.arbitrary ι; (hdiag i₀).1.trans (hdiag i₀).2
  have hbase := abs_measureReal_sup'_abs_le_sub_le_multivariateGaussian hS hc hcL hdiag hδ x
  have hsqrt_div : Real.sqrt (2 * |Real.log (c / δ)|) ≤
      Real.sqrt 2 * (Real.sqrt |Real.log c| + Real.sqrt |Real.log δ|) := by
    have hlog : |Real.log (c / δ)| ≤ |Real.log c| + |Real.log δ| := by
      rw [Real.log_div hc.ne' hδ.ne']; exact abs_sub _ _
    have hadd : Real.sqrt (|Real.log c| + |Real.log δ|) ≤
        Real.sqrt |Real.log c| + Real.sqrt |Real.log δ| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt (abs_nonneg (Real.log c)), Real.sq_sqrt (abs_nonneg (Real.log δ)),
        mul_nonneg (Real.sqrt_nonneg |Real.log c|) (Real.sqrt_nonneg |Real.log δ|)]
    calc Real.sqrt (2 * |Real.log (c / δ)|)
        ≤ Real.sqrt (2 * (|Real.log c| + |Real.log δ|)) := by gcongr
      _ = Real.sqrt 2 * Real.sqrt (|Real.log c| + |Real.log δ|) := Real.sqrt_mul zero_le_two _
      _ ≤ Real.sqrt 2 * (Real.sqrt |Real.log c| + Real.sqrt |Real.log δ|) := by gcongr
  set C := gaussianMaxAntiConcConst c
  have hC_def : C = 12 / c + 4 * Real.sqrt 2 * (1 + Real.sqrt |Real.log c|) / c ^ 2 :=
    gaussianMaxAntiConcConst_def c
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hcoef : 4 * Real.sqrt 2 / c ^ 2 ≤ C := by
    rw [hC_def]; have : 0 ≤ 12 / c := by positivity
    have : 0 ≤ 4 * Real.sqrt 2 * Real.sqrt |Real.log c| / c ^ 2 := by positivity
    linarith [show 4 * Real.sqrt 2 * (1 + Real.sqrt |Real.log c|) / c ^ 2 =
      4 * Real.sqrt 2 / c ^ 2 + 4 * Real.sqrt 2 * Real.sqrt |Real.log c| / c ^ 2 by ring]
  have h12 : (4 * δ / c) * 3 ≤ (12 / c) * L * δ :=
    (show (4 * δ / c) * 3 = (12 / c) * 1 * δ by ring).le.trans (by gcongr)
  have h1 : (4 * δ / c) * 3 + (4 * δ / c) * (L / c) * (Real.sqrt 2 * Real.sqrt |Real.log c|) ≤
      C * L * δ := by
    have : 0 ≤ (4 * Real.sqrt 2 / c ^ 2) * L * δ := by positivity
    rw [hC_def]; linarith [show (4 * δ / c) * (L / c) * (Real.sqrt 2 * Real.sqrt |Real.log c|) =
      (4 * Real.sqrt 2 * Real.sqrt |Real.log c| / c ^ 2) * L * δ by ring,
      show (12 / c + 4 * Real.sqrt 2 * (1 + Real.sqrt |Real.log c|) / c ^ 2) * L * δ =
        (12 / c) * L * δ + (4 * Real.sqrt 2 / c ^ 2) * L * δ +
          (4 * Real.sqrt 2 * Real.sqrt |Real.log c| / c ^ 2) * L * δ by ring]
  have h23 (t : ℝ) (ht : 0 ≤ t) :
      (4 * δ / c) * (L / c) * (Real.sqrt 2 * t) ≤ C * L * δ * t := by
    rw [show (4 * δ / c) * (L / c) * (Real.sqrt 2 * t) =
      (4 * Real.sqrt 2 / c ^ 2) * L * δ * t by ring]; gcongr
  have h2 := h23 _ (Real.sqrt_nonneg (Real.log (Fintype.card ι)))
  have h3 := h23 _ (Real.sqrt_nonneg |Real.log δ|)
  have h4 : 0 ≤ C * L * δ * Real.sqrt (Real.log L) := by
    have := gaussianMaxAntiConcConst_pos hc; positivity
  refine hbase.trans ?_; rw [Real.sqrt_mul zero_le_two]
  have hstep : (4 * δ / c) * (3 + (L / c) * (Real.sqrt 2 * Real.sqrt (Real.log (Fintype.card ι)) +
      Real.sqrt (2 * |Real.log (c / δ)|))) ≤ (4 * δ / c) * (3 + (L / c) *
      (Real.sqrt 2 * Real.sqrt (Real.log (Fintype.card ι)) +
        Real.sqrt 2 * (Real.sqrt |Real.log c| + Real.sqrt |Real.log δ|))) := by gcongr
  linarith

private lemma hasLaw_measureReal_sup'_abs_le_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {ξ : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hξ : HasLaw ξ (multivariateGaussian 0 S) P) (t : ℝ) :
    P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ ω i|) ≤ t} =
      (multivariateGaussian 0 S).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ t} :=
  hξ.measureReal_eq (p := fun y ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ t)
    (measurableSet_le continuous_sup'_abs_euclideanSpace.measurable measurable_const)

/-- **Uniform Gaussian max anti-concentration (pointwise form).** For every variance lower bound
`c > 0`, there exists `C > 0` independent of `ι, S, L, δ, x` such that for every finite nonempty
index type `ι`, positive semidefinite `S : Matrix ι ι ℝ`, upper bound `L > 1` with
`c ≤ √(S i i) ≤ L` for all `i`, step `δ > 0`, and threshold `x : ℝ`,
`|P(max_i |y_i| ≤ x + δ) - P(max_i |y_i| ≤ x)| ≤ C L δ (1 + √(log |ι|) + √|log δ| + √(log L))`. -/
theorem exists_gaussian_max_abs_antiConcentration {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {S : Matrix ι ι ℝ}, S.PosSemidef → ∀ {L : ℝ}, 1 < L →
      (∀ i, c ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ L) →
      ∀ {δ : ℝ}, 0 < δ → ∀ x : ℝ,
      |(multivariateGaussian 0 S).real
          {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x + δ} -
       (multivariateGaussian 0 S).real
          {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x}| ≤
        C * L * δ * (1 + Real.sqrt (Real.log (Fintype.card ι)) +
          Real.sqrt |Real.log δ| + Real.sqrt (Real.log L)) := by
  refine ⟨gaussianMaxAntiConcConst c, gaussianMaxAntiConcConst_pos hc, ?_⟩
  intro ι _ _ _ S hS L hL hdiag δ hδ x
  exact gaussian_max_abs_antiConcentration_explicit hc hS hL hdiag hδ x

/-- **Uniform Gaussian max anti-concentration (`sSup` form).** For every variance lower bound
`c > 0`, there exists `C > 0` independent of `ι, S, L, δ` such that the supremum over `x : ℝ` of
`|P(max_i |y_i| ≤ x + δ) - P(max_i |y_i| ≤ x)|` is at most
`C L δ (1 + √(log |ι|) + √|log δ| + √(log L))`. -/
theorem exists_sSup_gaussian_max_abs_antiConcentration {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {S : Matrix ι ι ℝ}, S.PosSemidef → ∀ {L : ℝ}, 1 < L →
      (∀ i, c ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ L) →
      ∀ {δ : ℝ}, 0 < δ →
      sSup (Set.range fun x : ℝ ↦
        |(multivariateGaussian 0 S).real
            {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x + δ} -
         (multivariateGaussian 0 S).real
            {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ x}|) ≤
        C * L * δ * (1 + Real.sqrt (Real.log (Fintype.card ι)) +
          Real.sqrt |Real.log δ| + Real.sqrt (Real.log L)) := by
  refine ⟨gaussianMaxAntiConcConst c, gaussianMaxAntiConcConst_pos hc, ?_⟩
  intro ι _ _ _ S hS L hL hdiag δ hδ
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  exact gaussian_max_abs_antiConcentration_explicit hc hS hL hdiag hδ x

/-- **Uniform Gaussian max anti-concentration (`HasLaw` pointwise form).** Transfers
`exists_gaussian_max_abs_antiConcentration` to arbitrary random vectors
`ξ : Ω → EuclideanSpace ℝ ι` with `HasLaw ξ (multivariateGaussian 0 S) P`. -/
theorem exists_hasLaw_gaussian_max_abs_antiConcentration {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {ξ : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ},
      S.PosSemidef → HasLaw ξ (multivariateGaussian 0 S) P →
      ∀ {L : ℝ}, 1 < L →
      (∀ i, c ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ L) →
      ∀ {δ : ℝ}, 0 < δ → ∀ x : ℝ,
      |P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ ω i|) ≤ x + δ} -
       P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ ω i|) ≤ x}| ≤
        C * L * δ * (1 + Real.sqrt (Real.log (Fintype.card ι)) +
          Real.sqrt |Real.log δ| + Real.sqrt (Real.log L)) := by
  refine ⟨gaussianMaxAntiConcConst c, gaussianMaxAntiConcConst_pos hc, ?_⟩
  intro Ω ι _ P _ _ _ ξ S hS hξ L hL hdiag δ hδ x
  rw [hasLaw_measureReal_sup'_abs_le_eq hξ (x + δ), hasLaw_measureReal_sup'_abs_le_eq hξ x]
  exact gaussian_max_abs_antiConcentration_explicit hc hS hL hdiag hδ x

/-- **Uniform Gaussian max anti-concentration (`HasLaw` `sSup` form).** Transfers
`exists_sSup_gaussian_max_abs_antiConcentration` to arbitrary random vectors
`ξ : Ω → EuclideanSpace ℝ ι` with `HasLaw ξ (multivariateGaussian 0 S) P`. -/
theorem exists_hasLaw_sSup_gaussian_max_abs_antiConcentration {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [Fintype ι] [DecidableEq ι] [Nonempty ι]
      {ξ : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ},
      S.PosSemidef → HasLaw ξ (multivariateGaussian 0 S) P →
      ∀ {L : ℝ}, 1 < L →
      (∀ i, c ≤ Real.sqrt (S i i) ∧ Real.sqrt (S i i) ≤ L) →
      ∀ {δ : ℝ}, 0 < δ →
      sSup (Set.range fun x : ℝ ↦
        |P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ ω i|) ≤ x + δ} -
         P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |ξ ω i|) ≤ x}|) ≤
        C * L * δ * (1 + Real.sqrt (Real.log (Fintype.card ι)) +
          Real.sqrt |Real.log δ| + Real.sqrt (Real.log L)) := by
  refine ⟨gaussianMaxAntiConcConst c, gaussianMaxAntiConcConst_pos hc, ?_⟩
  intro Ω ι _ P _ _ _ ξ S hS hξ L hL hdiag δ hδ
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩; dsimp only
  rw [hasLaw_measureReal_sup'_abs_le_eq hξ (x + δ), hasLaw_measureReal_sup'_abs_le_eq hξ x]
  exact gaussian_max_abs_antiConcentration_explicit hc hS hL hdiag hδ x

end UniformMaxAntiConc

/-! ### Nontrivial Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Nontrivial positive witness on `EuclideanSpace ℝ (Fin 2)`.** Standard two-dimensional
Gaussian coordinates (`S = 1`) satisfy the hypotheses of unequal-variance max anti-concentration,
giving explicit bounds for every `δ > 0` and `x : ℝ`. -/
theorem fin_two_gaussian_max_antiConcentration_witness {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).real
      {y | |Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i) - x| ≤ δ} ≤
      (2 * δ) * (3 + (Real.sqrt (2 * Real.log 2) + Real.sqrt (2 * |Real.log δ⁻¹|))) := by
  simpa [one_div] using measureReal_abs_sup'_sub_le_multivariateGaussian
    (S := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.PosSemidef.one zero_lt_one le_rfl
    (fun _ ↦ by simp) hδ x

/-- **Nontrivial Slepian–Stein comparison witness on `EuclideanSpace ℝ (Fin 2)`.** Comparing
`N(0, I₂)` and `N(0, 2 I₂)` on the bounded `C²` test function `y ↦ sin (y 0)` yields a concrete
realization of `abs_integral_sub_integral_multivariateGaussian_le` with `Δ = 1` and `M₂ = 1`. -/
theorem fin_two_slepian_stein_witness :
    |∫ x, Real.sin (x 0) ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) -
     ∫ x, Real.sin (x 0) ∂multivariateGaussian 0 ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))| ≤
      1 / 2 := by
  let p₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.sin (p₀ y)
  have hS₂ : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2)
  have hΔ : ∀ i j : Fin 2, |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j -
      ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| ≤ 1 := fun i j ↦ by
    by_cases h : i = j <;> simp [h, Matrix.one_apply]; norm_num
  have hp₀_norm : ‖p₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [one_mul, Real.norm_eq_abs]; simpa [p₀] using PiLp.norm_apply_le y (0 : Fin 2)
  have hf_fderiv (y : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ f y = Real.cos (p₀ y) • p₀ :=
    ((Real.hasDerivAt_sin (p₀ y)).comp_hasFDerivAt y p₀.hasFDerivAt).fderiv
  have hcos_fderiv (y : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (fun z ↦ Real.cos (p₀ z)) ((-Real.sin (p₀ y)) • p₀) y :=
    (Real.hasDerivAt_cos (p₀ y)).comp_hasFDerivAt y p₀.hasFDerivAt
  have hf_eval (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ f y (EuclideanSpace.single i 1) = if i = 0 then Real.cos (p₀ y) else 0 := by
    rw [hf_fderiv y, smul_apply, smul_eq_mul]
    by_cases hi : i = 0 <;> [subst hi; skip] <;> simp [p₀, *]
  have hcomp := abs_integral_sub_integral_multivariateGaussian_le Matrix.PosSemidef.one hS₂ hΔ
    (f := f) (M₀ := 1) (M₁ := 1) (M₂' := 1) (M₂ := 1) (Real.contDiff_sin.comp p₀.contDiff)
    (fun _ ↦ Real.abs_sin_le_one _)
    (fun y ↦ by
      rw [hf_fderiv y, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (Real.abs_cos_le_one _) hp₀_norm (norm_nonneg _) zero_le_one).trans_eq
        (mul_one _))
    (fun y ↦ by
      have h2 : fderiv ℝ (fderiv ℝ f) y =
          (-Real.sin (p₀ y)) • ContinuousLinearMap.smulRight (p₀ : _ →L[ℝ] ℝ) p₀ := by
        rw [funext hf_fderiv, ((hcos_fderiv y).smul_const p₀).fderiv]
        ext z w; simp [mul_assoc]
      rw [h2, norm_smul, Real.norm_eq_abs, abs_neg, ContinuousLinearMap.norm_smulRight_apply]
      have hsr : ‖p₀‖ * ‖p₀‖ ≤ 1 :=
        (mul_le_mul hp₀_norm hp₀_norm (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
      exact (mul_le_mul (Real.abs_sin_le_one _) hsr (by positivity) zero_le_one).trans_eq
        (mul_one _))
    (fun y ↦ by
      have hsum (i k : Fin 2) :
          |fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) y
            (EuclideanSpace.single k 1)| = if i = 0 ∧ k = 0 then |Real.sin (p₀ y)| else 0 := by
        simp_rw [hf_eval i]
        by_cases hi : i = 0
        · subst hi; simp only [↓reduceIte, true_and]
          rw [(hcos_fderiv y).fderiv, smul_apply, smul_eq_mul]
          by_cases hk : k = 0 <;> [subst hk; skip] <;> simp [p₀, *]
        · simp [hi]
      simp_rw [hsum, Fin.sum_univ_two]; norm_num; exact Real.abs_sin_le_one _)
  simpa [f, p₀] using hcomp

/-- **Variance-floor sharpness witness on `EuclideanSpace ℝ (Fin 2)`.** Dropping the positive
variance floor `c > 0` allows `S = 0`, where `multivariateGaussian 0 0 = Measure.dirac 0` assigns
unit jump probability `1` across `[-(δ / 2), δ / 2]` for every `δ > 0`, refuting any `o(1)`
anti-concentration bound as `δ → 0⁺`. -/
theorem fin_two_zero_cov_antiConcentration_fails {δ : ℝ} (hδ : 0 < δ) :
    |(multivariateGaussian 0 (0 : Matrix (Fin 2) (Fin 2) ℝ)).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ -(δ / 2) + δ} -
     (multivariateGaussian 0 (0 : Matrix (Fin 2) (Fin 2) ℝ)).real
        {y | Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ -(δ / 2)}| = 1 := by
  rw [TauCeti.Probability.multivariateGaussian_zero_right]
  have hm (t : ℝ) : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) |
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |y i|) ≤ t} :=
    measurableSet_le continuous_sup'_abs_euclideanSpace.measurable measurable_const
  have h0 : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
      |(0 : EuclideanSpace ℝ (Fin 2)) i|) = 0 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by simp) ((abs_nonneg _).trans
      (Finset.le_sup' (fun i : Fin 2 ↦ |(0 : EuclideanSpace ℝ (Fin 2)) i|) (Finset.mem_univ 0)))
  rw [Measure.real_def, Measure.real_def, Measure.dirac_apply' _ (hm _),
    Measure.dirac_apply' _ (hm _),
    Set.indicator_of_mem (show (0 : EuclideanSpace ℝ (Fin 2)) ∈ _ by
      rw [Set.mem_ofPred_eq, h0]; linarith),
    Set.indicator_of_notMem (show (0 : EuclideanSpace ℝ (Fin 2)) ∉ _ by
      rw [Set.mem_ofPred_eq, h0, not_le]; linarith)]
  norm_num

end Witnesses

end ProbabilityTheory

end
