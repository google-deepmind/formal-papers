module

public import PaperLib.Probability.LogSobolev.Gaussian
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Vitale's Exponential Inequality and Finite-Dimensional Borell–TIS Concentration

Exponential and sub-Gaussian concentration for suprema of finite-dimensional centered Gaussian
vectors and finite-index centered Gaussian processes:

1. **Vitale's (1996) exponential inequality on finite index sets**:
   `integral_exp_iSup_mulVec_sub_half_sum_sq_le_pi_gaussianReal`,
   `integral_exp_iSup_sub_half_variance_le_of_hasGaussianLaw`, and
   `integral_exp_iSup_sub_half_variance_le_of_isGaussianProcess_fintype`.
2. **Borell–TIS concentration and supremum integrability on finite index sets**:
   `hasSubgaussianMGF_iSup_mulVec_sub_integral_pi_gaussianReal`,
   `measureReal_iSup_mulVec_sub_integral_ge_le_pi_gaussianReal`,
   `hasSubgaussianMGF_iSup_sub_integral_of_hasGaussianLaw`,
   `measureReal_iSup_sub_integral_ge_le_of_hasGaussianLaw`,
   `measureReal_iSup_sub_integral_ge_le_of_isGaussianProcess_fintype`, and
   `integrable_iSup_of_hasGaussianLaw_fintype`.

## References

* B. L. S. Prakasa Rao, *Maximal inequalities for bifractional Brownian motion*,
  arXiv:2406.06944 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section Helpers

private lemma ciSup_eq_sup'_univ {ι : Type*} [Fintype ι] [Nonempty ι] (u : ι → ℝ) :
    (⨆ i : ι, u i) = Finset.univ.sup' Finset.univ_nonempty u :=
  le_antisymm (ciSup_le fun i ↦ Finset.le_sup' u (Finset.mem_univ i))
    (let ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
     hi₀ ▸ le_ciSup (Finite.bddAbove_range u) i₀)

private lemma continuous_finsetSup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hf a (Finset.mem_singleton_self a)
      · rw [show (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
            fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) from
          funext fun x ↦ Finset.sup'_insert ht _]
        exact (hf a (Finset.mem_insert_self a t)).max
          (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_iSup_sub {ι : Type*} [Finite ι] [Nonempty ι] (c : ι → ℝ) :
    Continuous (fun v : ι → ℝ ↦ ⨆ i : ι, (v i - c i)) := by
  have := Fintype.ofFinite ι; simp_rw [ciSup_eq_sup'_univ]
  exact continuous_finsetSup' Finset.univ_nonempty
    fun i _ ↦ (continuous_apply i).sub continuous_const

private lemma continuous_iSup_apply {ι : Type*} [Finite ι] [Nonempty ι] :
    Continuous (fun v : ι → ℝ ↦ ⨆ i : ι, v i) := by
  simpa only [sub_zero] using continuous_iSup_sub (fun _ : ι ↦ (0 : ℝ))

private lemma hasDerivAt_logSumExp {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {u : ℝ → ι → ℝ} {u' : ι → ℝ} {t₀ : ℝ}
    (hu : ∀ i ∈ s, HasDerivAt (fun t ↦ u t i) (u' i) t₀) :
    HasDerivAt (fun t ↦ s.logSumExp (u t)) (∑ i ∈ s, s.softmax (u t₀) i * u' i) t₀ := by
  have hexp := HasDerivAt.sum fun i hi ↦ (hu i hi).exp
  rw [show (∑ i ∈ s, fun t ↦ Real.exp (u t i)) = fun t ↦ ∑ i ∈ s, Real.exp (u t i) from
    funext fun t ↦ Finset.sum_apply t s _] at hexp
  refine (hexp.log (Finset.sum_exp_pos s hs _).ne').congr_deriv ?_
  simp_rw [Finset.softmax_apply, div_eq_inv_mul, mul_assoc, Finset.mul_sum]

private lemma hasFDerivAt_logSumExp {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} (hs : s.Nonempty) {u : ι → E → ℝ} {u' : ι → E →L[ℝ] ℝ} {x₀ : E}
    (hu : ∀ i ∈ s, HasFDerivAt (u i) (u' i) x₀) :
    HasFDerivAt (fun x ↦ s.logSumExp (fun i ↦ u i x))
      (∑ i ∈ s, s.softmax (fun j ↦ u j x₀) i • u' i) x₀ := by
  have hexp := HasFDerivAt.sum fun i hi ↦ (hu i hi).exp
  rw [show (∑ i ∈ s, fun x ↦ Real.exp (u i x)) = fun x ↦ ∑ i ∈ s, Real.exp (u i x) from
    funext fun x ↦ Finset.sum_apply x s _] at hexp
  refine (hexp.log (Finset.sum_exp_pos s hs _).ne').congr_fderiv ?_
  ext v; simp only [smul_apply, sum_apply, Finset.softmax_apply,
    smul_eq_mul, div_eq_inv_mul, mul_assoc, Finset.mul_sum]

end Helpers

/-! ### Vitale's exponential inequality on finite index sets -/

section VitaleFinite

private noncomputable def vitaleRowVec {ι κ : Type*} (A : Matrix ι κ ℝ) (i : ι) :
    EuclideanSpace ℝ κ := WithLp.toLp 2 (fun j : κ ↦ A i j)

private lemma inner_vitaleRowVec {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (i : ι)
    (x : EuclideanSpace ℝ κ) : ⟪vitaleRowVec A i, x⟫ = (A *ᵥ x.ofLp) i := by
  simp [vitaleRowVec, PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma norm_sq_vitaleRowVec {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (i : ι) :
    ‖vitaleRowVec A i‖ ^ 2 = ∑ j : κ, A i j ^ 2 := by
  simp [vitaleRowVec, EuclideanSpace.real_norm_sq_eq]

private noncomputable def vitaleArg {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (γ l : ℝ)
    (i : ι) (x : EuclideanSpace ℝ κ) : ℝ :=
  γ * ((A *ᵥ x.ofLp) i - (l / 2) * ∑ j : κ, A i j ^ 2)

private lemma contDiff_vitaleArg {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) (γ l : ℝ) (i : ι) :
    ContDiff ℝ (⊤ : ℕ∞) (vitaleArg A γ l i) := by
  rw [show vitaleArg A γ l i = fun x : EuclideanSpace ℝ κ ↦
      γ * (innerSL ℝ (vitaleRowVec A i) x - (l / 2) * ∑ j : κ, A i j ^ 2) from
    funext fun x ↦ by simp [vitaleArg, inner_vitaleRowVec]]
  exact contDiff_const.mul ((innerSL ℝ (vitaleRowVec A i)).contDiff.sub contDiff_const)

private noncomputable def vitalePsi {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (γ l : ℝ) (x : EuclideanSpace ℝ κ) : ℝ :=
  γ⁻¹ * (Finset.univ : Finset ι).logSumExp (fun i ↦ vitaleArg A γ l i x)

private noncomputable def vitaleFunc {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    (γ l : ℝ) (x : EuclideanSpace ℝ κ) : ℝ := l * vitalePsi A γ l x

private lemma contDiff_vitalePsi {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (γ l : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (vitalePsi A γ l) :=
  contDiff_const.mul ((ContDiff.sum fun i _ ↦ (contDiff_vitaleArg A γ l i).exp).log
    fun _ ↦ (Finset.sum_exp_pos Finset.univ Finset.univ_nonempty _).ne')

private lemma contDiff_vitaleFunc {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (γ l : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (vitaleFunc A γ l) :=
  contDiff_const.mul (contDiff_vitalePsi A γ l)

private lemma hasFDerivAt_vitalePsi {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : Matrix ι κ ℝ) {γ : ℝ} (hγ : γ ≠ 0) (l : ℝ) (x : EuclideanSpace ℝ κ) :
    HasFDerivAt (vitalePsi A γ l)
      (∑ i : ι, (Finset.univ : Finset ι).softmax (fun j ↦ vitaleArg A γ l j x) i •
        innerSL ℝ (vitaleRowVec A i)) x := by
  have hu (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) :
      HasFDerivAt (vitaleArg A γ l i) (γ • innerSL ℝ (vitaleRowVec A i)) x := by
    rw [show vitaleArg A γ l i = fun y : EuclideanSpace ℝ κ ↦
        γ * (⟪vitaleRowVec A i, y⟫ - (l / 2) * ∑ j : κ, A i j ^ 2) from
      funext fun y ↦ by simp [vitaleArg, inner_vitaleRowVec]]
    exact ((((innerSL ℝ (vitaleRowVec A i)).hasFDerivAt.sub_const _).const_mul γ)).congr_fderiv
      (by ext y; simp)
  refine ((hasFDerivAt_logSumExp Finset.univ_nonempty hu).const_mul γ⁻¹).congr_fderiv ?_
  ext y; simp only [smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hγ]

private lemma norm_fderiv_vitaleFunc_sq_le {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : Matrix ι κ ℝ) {γ : ℝ} (hγ : γ ≠ 0) (l : ℝ) (x : EuclideanSpace ℝ κ) :
    ‖fderiv ℝ (vitaleFunc A γ l) x‖ ^ 2 ≤
      l ^ 2 * ∑ i : ι,
        (Finset.univ : Finset ι).softmax (fun j ↦ vitaleArg A γ l j x) i *
          ∑ j : κ, A i j ^ 2 := by
  let w : ι → ℝ := (Finset.univ : Finset ι).softmax (fun j ↦ vitaleArg A γ l j x)
  have hw_nn (i : ι) : 0 ≤ w i := Finset.softmax_nonneg _ _ i
  have hf_eq : vitaleFunc A γ l = fun y ↦ l * vitalePsi A γ l y := rfl
  rw [hf_eq, ((hasFDerivAt_vitalePsi A hγ l x).const_mul l).fderiv, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg l)
  have htri : ‖∑ i : ι, w i • innerSL ℝ (vitaleRowVec A i)‖ ≤ ∑ i : ι, w i * ‖vitaleRowVec A i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw_nn i), innerSL_apply_norm])
  refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
  rw [show (∑ i : ι, w i * ‖vitaleRowVec A i‖) = ∑ i : ι, √(w i) * (√(w i) * ‖vitaleRowVec A i‖)
    from Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn i)]]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_
  have hs1 : ∑ i : ι, √(w i) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt (hw_nn _)]; exact Finset.sum_softmax Finset.univ_nonempty _
  rw [hs1, one_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [mul_pow, Real.sq_sqrt (hw_nn i), norm_sq_vitaleRowVec]

private lemma lipschitzWith_vitaleFunc {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : Matrix ι κ ℝ) {γ : ℝ} (hγ : γ ≠ 0) (l : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (vitaleFunc A γ l) := by
  let V : ℝ := ∑ i : ι, ∑ j : κ, A i j ^ 2
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  refine ⟨(|l| * √V).toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm,
    Real.coe_toNNReal _ (mul_nonneg (abs_nonneg l) (Real.sqrt_nonneg V))]
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ ((contDiff_vitaleFunc A γ l).differentiable (by simp)).differentiableAt)
    (fun z _ ↦ ?_) (mem_univ x) (mem_univ y)
  have hsq : ‖fderiv ℝ (vitaleFunc A γ l) z‖ ^ 2 ≤ (|l| * √V) ^ 2 := by
    refine (norm_fderiv_vitaleFunc_sq_le A hγ l z).trans ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt hV]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.softmax_le_one _ (Finset.mem_univ i)))
      (sq_nonneg l)
  simpa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (abs_nonneg l) (Real.sqrt_nonneg V))] using Real.sqrt_le_sqrt hsq

private lemma lipschitzWith_iSup_mulVec_sub {ι κ : Type*} [Finite ι] [Nonempty ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (c : ι → ℝ) :
    LipschitzWith (√(⨆ i : ι, ∑ j : κ, A i j ^ 2)).toNNReal
      (fun x : EuclideanSpace ℝ κ ↦ ⨆ i : ι, ((A *ᵥ x.ofLp) i - c i)) := by
  let σ2 : ℝ := ⨆ i : ι, ∑ j : κ, A i j ^ 2
  have hσ2 : 0 ≤ σ2 :=
    let ⟨i₀⟩ := ‹Nonempty ι›
    (Finset.sum_nonneg fun j _ ↦ sq_nonneg _).trans
      (le_ciSup (Finite.bddAbove_range fun i : ι ↦ ∑ j : κ, A i j ^ 2) i₀)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (Real.sqrt_nonneg σ2)]
  have hpt (z w : EuclideanSpace ℝ κ) :
      (⨆ i : ι, ((A *ᵥ z.ofLp) i - c i)) - (⨆ i : ι, ((A *ᵥ w.ofLp) i - c i)) ≤
        √σ2 * ‖z - w‖ := by
    rw [sub_le_iff_le_add]; refine ciSup_le fun i ↦ ?_
    have hi_le := le_ciSup (Finite.bddAbove_range fun j : ι ↦ (A *ᵥ w.ofLp) j - c j) i
    have hdiff :
        ((A *ᵥ z.ofLp) i - c i) - ((A *ᵥ w.ofLp) i - c i) = ⟪vitaleRowVec A i, z - w⟫ := by
      rw [inner_sub_right, inner_vitaleRowVec, inner_vitaleRowVec]; ring
    have hvi : ‖vitaleRowVec A i‖ ≤ √σ2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vitaleRowVec]
      exact Real.sqrt_le_sqrt (le_ciSup (Finite.bddAbove_range fun k : ι ↦ ∑ j : κ, A k j ^ 2) i)
    linarith [(real_inner_le_norm (vitaleRowVec A i) (z - w)).trans
      (mul_le_mul_of_nonneg_right hvi (norm_nonneg _))]
  have hrev := hpt y x; rw [norm_sub_rev] at hrev
  exact abs_le.mpr ⟨by linarith, hpt x y⟩

private lemma vitalePsi_bounds {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ) (l : ℝ) (x : EuclideanSpace ℝ κ) :
    (⨆ i : ι, ((A *ᵥ x.ofLp) i - (l / 2) * ∑ j : κ, A i j ^ 2)) ≤ vitalePsi A γ l x ∧
    vitalePsi A γ l x ≤
      (⨆ i : ι, ((A *ᵥ x.ofLp) i - (l / 2) * ∑ j : κ, A i j ^ 2)) +
        γ⁻¹ * Real.log (Fintype.card ι) := by
  let M : ℝ := ⨆ i : ι, ((A *ᵥ x.ofLp) i - (l / 2) * ∑ j : κ, A i j ^ 2)
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ vitaleArg A γ l i x) = γ * M := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range
        fun j : ι ↦ (A *ᵥ x.ofLp) j - (l / 2) * ∑ k : κ, A j k ^ 2) i) hγ.le) ?_
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun i : ι ↦ (A *ᵥ x.ofLp) i - (l / 2) * ∑ j : κ, A i j ^ 2
    dsimp only [M]; rw [(ciSup_eq_sup'_univ _).trans hi₀]
    exact Finset.le_sup' (f := fun i : ι ↦ vitaleArg A γ l i x) (Finset.mem_univ i₀)
  have hlow := hsup ▸
    Finset.sup'_le_logSumExp Finset.univ_nonempty (fun i : ι ↦ vitaleArg A γ l i x)
  have hhigh := hsup ▸
    Finset.logSumExp_le_sup'_add_log_card Finset.univ_nonempty (fun i : ι ↦ vitaleArg A γ l i x)
  simp only [Finset.card_univ] at hhigh
  refine ⟨?_, ?_⟩
  · calc M = γ⁻¹ * (γ * M) := by field_simp
      _ ≤ vitalePsi A γ l x := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hγ.le)
  · calc vitalePsi A γ l x ≤ γ⁻¹ * (γ * M + Real.log (Fintype.card ι)) :=
          mul_le_mul_of_nonneg_left hhigh (inv_nonneg.mpr hγ.le)
      _ = M + γ⁻¹ * Real.log (Fintype.card ι) := by field_simp

private lemma vitale_log_integral_div_bound {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Real.log (∫ x : EuclideanSpace ℝ κ, Real.exp (vitalePsi A γ 1 x)
      ∂stdGaussian (EuclideanSpace ℝ κ)) ≤
    ∫ x : EuclideanSpace ℝ κ, vitalePsi A γ 0 x ∂stdGaussian (EuclideanSpace ℝ κ) := by
  let μ := stdGaussian (EuclideanSpace ℝ κ)
  have hLSI : μ.LogSobolevInequality (1 : ℝ≥0) :=
    logSobolevInequality_stdGaussian (EuclideanSpace ℝ κ)
  let v : ι → ℝ := fun i ↦ ∑ j : κ, A i j ^ 2
  let V : ℝ := ∑ i : ι, v i
  have hv_nn (i : ι) : 0 ≤ v i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun i _ ↦ hv_nn i
  let M₀ : EuclideanSpace ℝ κ → ℝ := fun x ↦ ∑ i : ι, |(A *ᵥ x.ofLp) i|
  obtain ⟨KM₀, hKM₀⟩ : ∃ K : ℝ≥0, LipschitzWith K M₀ := by
    refine ⟨(∑ i : ι, √(v i)).toNNReal, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.dist_eq, dist_eq_norm,
      Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _), Finset.sum_mul,
      show M₀ x - M₀ y = ∑ i : ι, (|(A *ᵥ x.ofLp) i| - |(A *ᵥ y.ofLp) i|) by
        simp [M₀, Finset.sum_sub_distrib]]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      (abs_abs_sub_abs_le _ _).trans ?_)
    rw [show (A *ᵥ x.ofLp) i - (A *ᵥ y.ofLp) i = ⟪vitaleRowVec A i, x - y⟫ by
      rw [inner_sub_right, inner_vitaleRowVec, inner_vitaleRowVec]]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (by rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_vitaleRowVec]) (norm_nonneg _))
  let w (l : ℝ) (x : EuclideanSpace ℝ κ) : ι → ℝ :=
    (Finset.univ : Finset ι).softmax (fun j ↦ vitaleArg A γ l j x)
  let G : ℝ → ℝ := fun l ↦ ∫ x, Real.exp (vitaleFunc A γ l x) ∂μ
  let dG : ℝ → ℝ := fun l ↦
    ∫ x, Real.exp (vitaleFunc A γ l x) * (vitalePsi A γ l x - (l / 2) * ∑ i : ι, w l x i * v i) ∂μ
  have hG_int (l : ℝ) : Integrable (fun x ↦ Real.exp (vitaleFunc A γ l x)) μ := by
    obtain ⟨_, hKl⟩ := lipschitzWith_vitaleFunc A hγ.ne' l
    simpa using hLSI.integrable_exp_mul_of_lipschitzWith hKl (1 : ℝ)
  have hG_pos (l : ℝ) : 0 < G l := integral_exp_pos (hG_int l)
  have hw_cont (l : ℝ) (i : ι) : Continuous (fun x ↦ w l x i) :=
    (Real.continuous_exp.comp (contDiff_vitaleArg A γ l i).continuous).div
      (continuous_finsetSum Finset.univ fun j _ ↦
        Real.continuous_exp.comp (contDiff_vitaleArg A γ l j).continuous)
      fun _ ↦ (Finset.sum_exp_pos Finset.univ Finset.univ_nonempty _).ne'
  have hG_deriv (l : ℝ) : HasDerivAt G (dG l) l := by
    let R : ℝ := |l| + 1
    let C₀ : ℝ := (R / 2) * V + γ⁻¹ * |Real.log (Fintype.card ι)|
    let B (x : EuclideanSpace ℝ κ) : ℝ := (M₀ x + C₀ + (R / 2) * V) * Real.exp (R * (M₀ x + C₀))
    have hB_int : Integrable B μ := by
      have hcontB : Continuous B :=
        ((hKM₀.continuous.add continuous_const).add continuous_const).mul
          (Real.continuous_exp.comp (continuous_const.mul (hKM₀.continuous.add continuous_const)))
      refine ((hLSI.integrable_exp_mul_of_lipschitzWith hKM₀ (R + 1)).const_mul
        (Real.exp (C₀ + (R / 2) * V + R * C₀))).mono' hcontB.aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      have : 0 ≤ M₀ x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have : 0 ≤ C₀ := by positivity
      have hexp : M₀ x + C₀ + (R / 2) * V ≤ Real.exp (M₀ x + C₀ + (R / 2) * V) := by
        linarith [Real.add_one_le_exp (M₀ x + C₀ + (R / 2) * V)]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring)
    have hpsi_abs (s : ℝ) (hs : s ∈ Ioo (-R) R) (x : EuclideanSpace ℝ κ) :
        |vitalePsi A γ s x| ≤ M₀ x + C₀ := by
      have hsup_abs : |⨆ i : ι, ((A *ᵥ x.ofLp) i - (s / 2) * v i)| ≤ M₀ x + (R / 2) * V := by
        rw [ciSup_eq_sup'_univ]
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          fun i : ι ↦ (A *ᵥ x.ofLp) i - (s / 2) * v i
        rw [hi₀]
        refine ((abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (hv_nn i₀)])).trans
          (add_le_add (Finset.single_le_sum (f := fun j : ι ↦ |(A *ᵥ x.ofLp) j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)) ?_)
        rw [abs_div, abs_two]
        exact mul_le_mul (div_le_div_of_nonneg_right (abs_lt.mpr hs).le zero_le_two)
          (Finset.single_le_sum (fun j _ ↦ hv_nn j) (Finset.mem_univ i₀)) (hv_nn i₀)
          (by positivity)
      obtain ⟨hlo, hhi⟩ := vitalePsi_bounds A hγ s x
      have := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (Fintype.card ι)))
        (inv_nonneg.mpr hγ.le)
      have : 0 ≤ γ⁻¹ * |Real.log (Fintype.card ι)| := by positivity
      obtain ⟨hs1, hs2⟩ := abs_le.mp hsup_abs
      exact abs_le.mpr ⟨by dsimp [C₀]; linarith, by dsimp [C₀]; linarith⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun s x ↦ Real.exp (vitaleFunc A γ s x))
      (F' := fun s x ↦ Real.exp (vitaleFunc A γ s x) *
        (vitalePsi A γ s x - (s / 2) * ∑ i : ι, w s x i * v i))
      (x₀ := l) (bound := B) (s := Ioo (-R) R)
      (Ioo_mem_nhds (by dsimp [R]; linarith [neg_abs_le l])
        (by dsimp [R]; linarith [le_abs_self l]))
      (.of_forall fun s ↦ (hG_int s).aestronglyMeasurable) (hG_int l)
      ((hG_int l).aestronglyMeasurable.mul (((contDiff_vitalePsi A γ l).continuous.sub
        (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
          (hw_cont l i).mul continuous_const))).aestronglyMeasurable))
      (.of_forall fun x s hs ↦ ?_) hB_int (.of_forall fun x s _ ↦ ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hwv_nn : 0 ≤ ∑ i : ι, w s x i * v i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (Finset.softmax_nonneg _ _ i) (hv_nn i)
      have hR : 0 < R := by positivity
      have hterm : |(s / 2) * ∑ i : ι, w s x i * v i| ≤ (R / 2) * V := by
        rw [abs_mul, abs_div, abs_two, abs_of_nonneg hwv_nn]
        exact mul_le_mul (div_le_div_of_nonneg_right (abs_lt.mpr hs).le zero_le_two)
          (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left (hv_nn i)
            (Finset.softmax_le_one _ (Finset.mem_univ i))) hwv_nn (by positivity)
      exact (mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_mul s _).le.trans
        (mul_le_mul (abs_lt.mpr hs).le (hpsi_abs s hs x) (abs_nonneg _) hR.le))))
        ((abs_sub _ _).trans (add_le_add (hpsi_abs s hs x) hterm)) (abs_nonneg _)
        (Real.exp_pos _).le).trans_eq (by dsimp [B]; ring)
    · have hu (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) :
          HasDerivAt (fun r ↦ vitaleArg A γ r i x) (-(γ / 2) * v i) s :=
        (((((hasDerivAt_id s).div_const 2).mul_const (v i)).const_sub _).const_mul γ).congr_deriv
          (by ring)
      have hpsi_d : HasDerivAt (fun r ↦ vitalePsi A γ r x)
          (-(1 / 2) * ∑ i : ι, w s x i * v i) s := by
        refine ((hasDerivAt_logSumExp Finset.univ_nonempty hu).const_mul γ⁻¹).congr_deriv ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp [w]; field_simp [hγ.ne']
      exact (((hasDerivAt_id s).mul hpsi_d).congr_deriv (by simp only [id_eq, one_mul]; ring)).exp
  have hdiff_ineq {l : ℝ} (hl : 0 < l) : l * dG l ≤ G l * Real.log (G l) := by
    let f := vitaleFunc A γ l
    let h : EuclideanSpace ℝ κ → ℝ := fun x ↦ Real.exp (f x / 2)
    have hh_smooth : ContDiff ℝ (⊤ : ℕ∞) h := ((contDiff_vitaleFunc A γ l).div_const 2).exp
    have hh_sq (x : EuclideanSpace ℝ κ) : h x ^ 2 = Real.exp (f x) := by
      dsimp [h]; rw [pow_two, ← Real.exp_add, add_halves]
    obtain ⟨_, hKl⟩ := lipschitzWith_vitaleFunc A hγ.ne' l
    have hfl_int : Integrable f μ := hLSI.integrable_of_lipschitzWith hKl
    have hf2_int : Integrable (fun x ↦ Real.exp (2 * f x)) μ := by
      simpa using hLSI.integrable_exp_mul_of_lipschitzWith hKl 2
    have hh_fderiv (x : EuclideanSpace ℝ κ) :
        ‖fderiv ℝ h x‖ ^ 2 ≤ (l ^ 2 / 4) * Real.exp (f x) * ∑ i : ι, w l x i * v i := by
      have hfd : DifferentiableAt ℝ f x :=
        ((contDiff_vitaleFunc A γ l).differentiable (by simp)).differentiableAt
      have heq : h = fun y ↦ Real.exp (((1 / 2 : ℝ) • f) y) :=
        funext fun y ↦ by simp only [h, Pi.smul_apply, smul_eq_mul]; congr 1; ring
      calc ‖fderiv ℝ h x‖ ^ 2
          = Real.exp (f x) * (1 / 4 : ℝ) * ‖fderiv ℝ f x‖ ^ 2 := by
            rw [heq, fderiv_exp (hfd.const_smul _), fderiv_const_smul hfd, norm_smul, norm_smul,
              Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
              show ((1 / 2 : ℝ) • f) x = f x / 2 by simp only [Pi.smul_apply, smul_eq_mul]; ring,
              mul_pow, mul_pow, pow_two, ← Real.exp_add, add_halves, sq_abs]; ring
        _ ≤ (l ^ 2 / 4) * Real.exp (f x) * ∑ i : ι, w l x i * v i :=
            (mul_le_mul_of_nonneg_left (norm_fderiv_vitaleFunc_sq_le A hγ.ne' l x)
              (by positivity)).trans_eq (by ring)
    have hRHS_int :
        Integrable (fun x ↦ (l ^ 2 / 4) * Real.exp (f x) * ∑ i : ι, w l x i * v i) μ := by
      refine ((hG_int l).const_mul ((l ^ 2 / 4) * V)).mono'
        (((hG_int l).aestronglyMeasurable.const_mul _).mul (continuous_finsetSum Finset.univ
          fun i _ ↦ (hw_cont l i).mul continuous_const).aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      have hnn : 0 ≤ ∑ i : ι, w l x i * v i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (Finset.softmax_nonneg _ _ i) (hv_nn i)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left
        (hv_nn i) (Finset.softmax_le_one _ (Finset.mem_univ i)))
        (by positivity)).trans_eq (by ring)
    have hh_memLp : MemLp (fun x ↦ ‖fderiv ℝ h x‖) 2 μ := by
      rw [memLp_two_iff_integrable_sq
        ((hh_smooth.continuous_fderiv (by simp)).norm.aestronglyMeasurable)]
      refine hRHS_int.mono'
        (((hh_smooth.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hh_fderiv x
    have hf_exp_int : Integrable (fun x ↦ Real.exp (f x) * f x) μ := by
      refine (hf2_int.add (integrable_const 1)).mono'
        ((hG_int l).aestronglyMeasurable.mul hfl_int.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Pi.add_apply]
      rcases le_total (f x) 0 with hfx | hfx
      · rw [abs_of_nonpos hfx]
        nlinarith [Real.exp_pos (f x), Real.exp_pos (2 * f x), Real.add_one_le_exp (-f x),
          show Real.exp (f x) * Real.exp (-f x) = 1 by
            rw [← Real.exp_add, add_neg_cancel, exp_zero]]
      · rw [abs_of_nonneg hfx]
        nlinarith [Real.exp_pos (f x), Real.add_one_le_exp (f x),
          show Real.exp (f x) * Real.exp (f x) = Real.exp (2 * f x) by
            rw [← Real.exp_add, two_mul]]
    have hlsi_app := hLSI.apply h hh_smooth hh_memLp (by simpa only [hh_sq] using hG_int l)
      (by rwa [show (fun x ↦ h x ^ 2 * Real.log (h x ^ 2)) = fun x ↦ Real.exp (f x) * f x from
        funext fun x ↦ by rw [hh_sq x, Real.log_exp]])
    rw [Measure.entropy_def] at hlsi_app
    simp only [hh_sq, Real.log_exp, NNReal.coe_one, mul_one] at hlsi_app
    have hLSI_bound : ∫ x, Real.exp (f x) * f x ∂μ - G l * Real.log (G l) ≤
        (l ^ 2 / 2) * ∫ x, Real.exp (f x) * ∑ i : ι, w l x i * v i ∂μ := by
      refine hlsi_app.trans ((mul_le_mul_of_nonneg_left
        (integral_mono hh_memLp.integrable_sq hRHS_int hh_fderiv) zero_le_two).trans_eq ?_)
      simp_rw [mul_assoc, integral_const_mul]; ring
    have hdG_eq : l * dG l = ∫ x, Real.exp (f x) * f x ∂μ -
        (l ^ 2 / 2) * ∫ x, Real.exp (f x) * ∑ i : ι, w l x i * v i ∂μ := by
      have hterm_int : Integrable (fun x ↦ Real.exp (f x) * ∑ i : ι, w l x i * v i) μ :=
        (hRHS_int.const_mul (4 / l ^ 2)).congr (.of_forall fun x ↦ by
          field_simp [pow_ne_zero 2 hl.ne'])
      have hpsi_int : Integrable (fun x ↦ Real.exp (f x) * vitalePsi A γ l x) μ :=
        (hf_exp_int.const_mul l⁻¹).congr (.of_forall fun x ↦ by
          dsimp [f, vitaleFunc]; field_simp [hl.ne'])
      dsimp [dG]
      rw [show (fun x ↦ Real.exp (f x) * (vitalePsi A γ l x - (l / 2) * ∑ i : ι, w l x i * v i)) =
          fun x ↦ Real.exp (f x) * vitalePsi A γ l x -
            (l / 2) * (Real.exp (f x) * ∑ i : ι, w l x i * v i) from funext fun x ↦ by ring,
        integral_sub hpsi_int (hterm_int.const_mul (l / 2)), integral_const_mul, mul_sub,
        ← integral_const_mul, show (fun x ↦ l * (Real.exp (f x) * vitalePsi A γ l x)) =
          fun x ↦ Real.exp (f x) * f x from funext fun x ↦ by dsimp [f, vitaleFunc]; ring]
      ring
    linarith
  let Q : ℝ → ℝ := fun l ↦ Real.log (G l) / l
  have hQd {l : ℝ} (hl : 0 < l) : HasDerivAt Q ((dG l / G l * l - Real.log (G l)) / l ^ 2) l :=
    (((hG_deriv l).log (hG_pos l).ne').div (hasDerivAt_id l) hl.ne').congr_deriv (by simp)
  have hQ_anti : AntitoneOn Q (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun l (hl : 0 < l) ↦ (hQd hl).continuousAt.continuousWithinAt)
      (fun l (hl : l ∈ interior (Ioi (0 : ℝ))) ↦
        (hQd (by rwa [interior_Ioi] at hl)).differentiableAt.differentiableWithinAt)
      fun l hl ↦ ?_
    rw [interior_Ioi] at hl; rw [(hQd hl).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg l)
    have : dG l / G l * l ≤ Real.log (G l) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (hG_pos l), mul_comm]
      exact (hdiff_ineq hl).trans_eq (mul_comm _ _)
    linarith
  have hQ_lim : Tendsto Q (𝓝[>] 0) (𝓝 (∫ x, vitalePsi A γ 0 x ∂μ)) := by
    have hlogG : HasDerivAt (fun l ↦ Real.log (G l)) (dG 0 / G 0) 0 :=
      (hG_deriv 0).log (hG_pos 0).ne'
    rw [show G 0 = 1 by simp [G, vitaleFunc], div_one,
      show dG 0 = ∫ x, vitalePsi A γ 0 x ∂μ by simp [dG, vitaleFunc]] at hlogG
    refine ((hasDerivAt_iff_tendsto_slope.mp hlogG).mono_left
      (nhdsWithin_mono 0 (fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ hx.ne'))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l _
    simp [Q, slope, G, vitaleFunc, div_eq_inv_mul]
  rw [show Real.log (∫ x, Real.exp (vitalePsi A γ 1 x) ∂μ) = Q 1 by simp [Q, G, vitaleFunc]]
  refine ge_of_tendsto hQ_lim ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
  exact hQ_anti hl.1 zero_lt_one hl.2.le

/-- **Vitale's (1996) exponential inequality for Gaussian linear forms**: for any matrix
`A : Matrix ι κ ℝ` on `[Finite ι] [Nonempty ι] [Fintype κ]`, under the standard product
Gaussian measure `μ₀ = Measure.pi fun _ : κ ↦ gaussianReal 0 1`,
`∫ g, exp (⨆ i, ((A *ᵥ g) i - (1 / 2) * ∑ j, A i j ^ 2)) dμ₀ ≤ exp (∫ g, (⨆ i, (A *ᵥ g) i) dμ₀)`.
-/
theorem integral_exp_iSup_mulVec_sub_half_sum_sq_le_pi_gaussianReal
    {ι κ : Type*} [Finite ι] [Nonempty ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    ∫ g : κ → ℝ,
        Real.exp (⨆ i : ι, ((A *ᵥ g) i - (1 / 2) * ∑ j : κ, A i j ^ 2))
        ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1) ≤
      Real.exp (∫ g : κ → ℝ, (⨆ i : ι, (A *ᵥ g) i)
        ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1)) := by
  have := Fintype.ofFinite ι
  let μ := stdGaussian (EuclideanSpace ℝ κ)
  let μ₀ : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ gaussianReal 0 1
  have hLSI : μ.LogSobolevInequality (1 : ℝ≥0) :=
    logSobolevInequality_stdGaussian (EuclideanSpace ℝ κ)
  let fL (x : EuclideanSpace ℝ κ) : ℝ := ⨆ i : ι, ((A *ᵥ x.ofLp) i - (1 / 2) * ∑ j : κ, A i j ^ 2)
  let fR (x : EuclideanSpace ℝ κ) : ℝ := ⨆ i : ι, ((A *ᵥ x.ofLp) i - 0)
  have hKL := lipschitzWith_iSup_mulVec_sub A (fun i ↦ (1 / 2) * ∑ j : κ, A i j ^ 2)
  have hKR := lipschitzWith_iSup_mulVec_sub A (fun _ : ι ↦ (0 : ℝ))
  have hfL_int : Integrable (fun x ↦ Real.exp (fL x)) μ := by
    simpa only [one_mul] using hLSI.integrable_exp_mul_of_lipschitzWith hKL (1 : ℝ)
  have hfR_int : Integrable fR μ := hLSI.integrable_of_lipschitzWith hKR
  have hstep (n : ℕ) : Real.log (∫ x, Real.exp (fL x) ∂μ) ≤
      ∫ x, fR x ∂μ + (((n : ℝ) + 1)⁻¹ * Real.log (Fintype.card ι)) := by
    let γ : ℝ := (n : ℝ) + 1
    have hγ : 0 < γ := by positivity
    have hpsi1_int : Integrable (fun x ↦ Real.exp (vitalePsi A γ 1 x)) μ :=
      (hfL_int.const_mul (Real.exp (γ⁻¹ * Real.log (Fintype.card ι)))).mono'
        (Real.continuous_exp.comp (contDiff_vitalePsi A γ 1).continuous).aestronglyMeasurable
        (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, add_comm]
          exact Real.exp_le_exp.mpr (vitalePsi_bounds A hγ 1 x).2)
    have hpsi0_int : Integrable (vitalePsi A γ 0) μ := by
      refine (hfR_int.norm.add (integrable_const (γ⁻¹ * Real.log (Fintype.card ι)))).mono'
        ((contDiff_vitalePsi A γ 0).continuous.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      obtain ⟨hlo, hhi⟩ := vitalePsi_bounds A hγ 0 x
      have : 0 ≤ γ⁻¹ * Real.log (Fintype.card ι) :=
        mul_nonneg (inv_nonneg.mpr hγ.le) (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
      rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (fR x),
          show fR x ≤ vitalePsi A γ 0 x by simpa [fR] using hlo],
        by linarith [le_abs_self (fR x), show vitalePsi A γ 0 x ≤ fR x +
          γ⁻¹ * Real.log (Fintype.card ι) by simpa [fR] using hhi]⟩
    have hle1 := Real.log_le_log (integral_exp_pos hfL_int)
      (integral_mono hfL_int hpsi1_int fun x ↦ Real.exp_le_exp.mpr (vitalePsi_bounds A hγ 1 x).1)
    have hadd := integral_add hfR_int (integrable_const (γ⁻¹ * Real.log (Fintype.card ι)))
    rw [integral_const, probReal_univ, one_smul] at hadd
    have hle2 := (integral_mono hpsi0_int (hfR_int.add (integrable_const _)) fun x ↦ by
      simpa only [fR, Pi.add_apply, sub_zero, zero_div, zero_mul] using
        (vitalePsi_bounds A hγ 0 x).2).trans_eq hadd
    exact hle1.trans ((vitale_log_integral_div_bound A hγ).trans hle2)
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x, fR x ∂μ + (((n : ℝ) + 1)⁻¹ * Real.log (Fintype.card ι)))
      atTop (𝓝 (∫ x, fR x ∂μ)) := by
    simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const
        (Real.log (Fintype.card ι)))
  have hexp_le : ∫ x, Real.exp (fL x) ∂μ ≤ Real.exp (∫ x, fR x ∂μ) := by
    have h1 := Real.exp_le_exp.mpr (ge_of_tendsto' hlim hstep)
    rwa [Real.exp_log (integral_exp_pos hfL_int)] at h1
  have hmap_int {φ : EuclideanSpace ℝ κ → ℝ} (hφ : Continuous φ) :
      ∫ g : κ → ℝ, φ (WithLp.toLp 2 g) ∂μ₀ = ∫ x, φ x ∂μ := by
    rw [← integral_map (WithLp.measurable_toLp 2 _).aemeasurable hφ.aestronglyMeasurable,
      map_pi_eq_stdGaussian]
  rw [show ∫ g : κ → ℝ, Real.exp (⨆ i : ι, ((A *ᵥ g) i - (1 / 2) * ∑ j : κ, A i j ^ 2)) ∂μ₀ =
        ∫ x, Real.exp (fL x) ∂μ by
      simpa only [Function.comp_def, fL, WithLp.ofLp_toLp] using
        hmap_int (Real.continuous_exp.comp hKL.continuous),
    show ∫ g : κ → ℝ, (⨆ i : ι, (A *ᵥ g) i) ∂μ₀ = ∫ x, fR x ∂μ by
      simpa only [fR, sub_zero, WithLp.ofLp_toLp] using hmap_int hKR.continuous]
  exact hexp_le

private lemma hasGaussianLaw_mulVec_pi {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    HasGaussianLaw (fun g : ι → ℝ ↦ A *ᵥ g) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hcoord (k : ι) : HasGaussianLaw (fun g : ι → ℝ ↦ g k) μ₀ :=
    ⟨(measurable_pi_apply k).aemeasurable, by
      change IsGaussian (μ₀.map (Function.eval k))
      rw [(measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k).map_eq]; infer_instance⟩
  exact (iIndepFun.hasGaussianLaw hcoord
    (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id))).map_fun
    ({ toFun g := A *ᵥ g, map_add' := Matrix.mulVec_add A, map_smul' := Matrix.mulVec_smul A
       cont := continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun k _ ↦
         continuous_const.mul (continuous_apply k) } : (ι → ℝ) →L[ℝ] (ι → ℝ))

private lemma integral_mulVec_pi {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (i : ι) :
    ∫ g : ι → ℝ, (A *ᵥ g) i ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = 0 := by
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  simp only [Matrix.mulVec, dotProduct]
  have hint_k (k : ι) : Integrable (fun g : ι → ℝ ↦ A i k * g k) μ₀ :=
    ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k).integrable_comp_of_integrable
      (memLp_id_gaussianReal' (2 : ℝ≥0∞) (by simp) |>.integrable one_le_two)).const_mul (A i k)
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have him := integral_map (μ := μ₀) (φ := Function.eval k) (f := fun x : ℝ ↦ x)
    (measurable_pi_apply k).aemeasurable continuous_id.aestronglyMeasurable
  rw [integral_const_mul, ← him, (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k).map_eq,
    integral_id_gaussianReal, mul_zero]

private lemma cov_mulVec_pi {ι : Type*} [Fintype ι]
    {A C : Matrix ι ι ℝ} (hAsa : IsSelfAdjoint A) (hAA : A * A = C) (i j : ι) :
    cov[fun g : ι → ℝ ↦ (A *ᵥ g) i, fun g : ι → ℝ ↦ (A *ᵥ g) j;
      Measure.pi fun _ : ι ↦ gaussianReal 0 1] = C i j := by
  classical
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hmem0 (k : ι) : MemLp (fun g : ι → ℝ ↦ g k) 2 μ₀ :=
    (memLp_id_gaussianReal' (2 : ℝ≥0∞) (by simp)).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k)
  have hind : iIndepFun (fun (k : ι) (g : ι → ℝ) ↦ g k) μ₀ :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hcov0 (k l : ι) : cov[fun g : ι → ℝ ↦ g k, fun g : ι → ℝ ↦ g l; μ₀] =
      if k = l then 1 else 0 := by
    by_cases hkl : k = l
    · subst hkl
      have hmp := measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) k
      have hv := variance_map aemeasurable_id hmp.measurable.aemeasurable (μ := μ₀)
      rw [hmp.map_eq, variance_id_gaussianReal, NNReal.coe_one] at hv
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, covariance_self (hmem0 k).aemeasurable]
      exact hv.symm
    · simp only [hkl, ↓reduceIte]
      exact (hind.indepFun hkl).covariance_eq_zero (hmem0 k) (hmem0 l)
  simp only [Matrix.mulVec, dotProduct]
  rw [covariance_fun_sum_left (fun k ↦ (hmem0 k).const_mul (A i k))
    (memLp_finsetSum _ fun l _ ↦ (hmem0 l).const_mul (A j l))]
  have hsum :
      (∑ k : ι, cov[fun g ↦ A i k * g k, fun g ↦ ∑ l : ι, A j l * g l; μ₀]) =
      ∑ k : ι, A i k * A k j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariance_fun_sum_right (fun l ↦ (hmem0 l).const_mul (A j l))
      ((hmem0 k).const_mul (A i k))]
    simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov0 k]
    rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Ne.symm hlk])
      (fun hm ↦ absurd (Finset.mem_univ k) hm)]
    simp only [↓reduceIte, mul_one]; rw [(congr_fun (congr_fun hAsa.star_eq j) k).symm]; rfl
  rw [hsum, ← Matrix.mul_apply, hAA]

private lemma measure_map_eq_of_hasGaussianLaw_of_cov_eq {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Finite ι]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {X : Ω₁ → ι → ℝ} {Y : Ω₂ → ι → ℝ} (hX : HasGaussianLaw X P₁) (hY : HasGaussianLaw Y P₂)
    (hEX : ∀ i, ∫ w, X w i ∂P₁ = 0) (hEY : ∀ i, ∫ w, Y w i ∂P₂ = 0)
    (hcov : ∀ i j, cov[fun w ↦ X w i, fun w ↦ X w j; P₁] =
      cov[fun w ↦ Y w i, fun w ↦ Y w j; P₂]) :
    P₁.map X = P₂.map Y := by
  classical
  have := Fintype.ofFinite ι
  let eLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  have hX_lp : HasGaussianLaw (fun w ↦ eLp (X w)) P₁ := hX.map_equiv_fun eLp
  have hY_lp : HasGaussianLaw (fun w ↦ eLp (Y w)) P₂ := hY.map_equiv_fun eLp
  have : IsGaussian (P₁.map (fun w ↦ eLp (X w))) := hX_lp.isGaussian_map
  have : IsGaussian (P₂.map (fun w ↦ eLp (Y w))) := hY_lp.isGaussian_map
  have hmap_lp : P₁.map (fun w ↦ eLp (X w)) = P₂.map (fun w ↦ eLp (Y w)) := by
    apply IsGaussian.ext
    · simp only [id_eq]
      rw [integral_map hX_lp.aemeasurable (by fun_prop),
        integral_map hY_lp.aemeasurable (by fun_prop),
        eLp.integral_comp_comm X, eLp.integral_comp_comm Y]
      congr 1; ext i
      rw [eval_integral (fun j ↦ (hX.eval j).integrable),
        eval_integral (fun j ↦ (hY.eval j).integrable), hEX i, hEY i]
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j ↦ ?_
      have hprojX (k : ι) :
          (fun u : EuclideanSpace ℝ ι ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis k, u⟫) ∘
            (fun w ↦ eLp (X w)) = fun w ↦ X w k := by ext w; simp [eLp, PiLp.inner_apply]
      have hprojY (k : ι) :
          (fun u : EuclideanSpace ℝ ι ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis k, u⟫) ∘
            (fun w ↦ eLp (Y w)) = fun w ↦ Y w k := by ext w; simp [eLp, PiLp.inner_apply]
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov ((memLp_map_measure_iff
          (by fun_prop) hX_lp.aemeasurable).mpr hX_lp.memLp_two),
        covarianceBilin_apply_eq_cov ((memLp_map_measure_iff
          (by fun_prop) hY_lp.aemeasurable).mpr hY_lp.memLp_two),
        covariance_map (by fun_prop) (by fun_prop) hX_lp.aemeasurable,
        covariance_map (by fun_prop) (by fun_prop) hY_lp.aemeasurable,
        hprojX i, hprojX j, hprojY i, hprojY j, hcov i j]
  have h1 : (P₁.map (fun w ↦ eLp (X w))).map eLp.symm = P₁.map X := by
    rw [AEMeasurable.map_map_of_aemeasurable eLp.symm.continuous.aemeasurable hX_lp.aemeasurable]
    rfl
  have h2 : (P₂.map (fun w ↦ eLp (Y w))).map eLp.symm = P₂.map Y := by
    rw [AEMeasurable.map_map_of_aemeasurable eLp.symm.continuous.aemeasurable hY_lp.aemeasurable]
    rfl
  rw [← h1, ← h2, hmap_lp]

private lemma exists_cov_sqrt_pi_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) (hEX : ∀ i, ∫ w : Ω, X w i ∂P = 0) :
    ∃ A : Matrix ι ι ℝ,
      P.map X = (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun g : ι → ℝ ↦ A *ᵥ g) ∧
      ∀ i : ι, Var[fun w ↦ X w i; P] = ∑ j : ι, A i j ^ 2 := by
  classical
  let C : Matrix ι ι ℝ := Matrix.of fun u v ↦ cov[fun w ↦ X w u, fun w ↦ X w v; P]
  have hC : C.PosSemidef := by
    have hmem (i : ι) : MemLp (fun w ↦ X w i) 2 P := (hX.eval i).memLp_two
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext u v; simp [C, Matrix.conjTranspose_apply, covariance_comm]) fun c ↦ ?_
    have hsum_mem : MemLp (fun w ↦ ∑ i : ι, c i * X w i) 2 P := by
      simpa only [Finset.sum_apply] using
        memLp_finsetSum Finset.univ fun i _ ↦ (hmem i).const_mul (c i)
    have hdot : star c ⬝ᵥ (C *ᵥ c) = Var[fun w ↦ ∑ i : ι, c i * X w i; P] := by
      rw [(covariance_self hsum_mem.aemeasurable).symm,
        covariance_fun_sum_left (fun i ↦ (hmem i).const_mul (c i)) hsum_mem]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [covariance_fun_sum_right (fun j ↦ (hmem j).const_mul (c j))
        ((hmem i).const_mul (c i))]
      simp_rw [covariance_const_mul_left, covariance_const_mul_right]
      change c i * (∑ j : ι, C i j * c j) =
        ∑ j : ι, c i * (c j * cov[fun w ↦ X w i, fun w ↦ X w j; P])
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change c i * (C i j * c j) = c i * (c j * C i j); ring
    rw [hdot]; exact variance_nonneg _ P
  let A := CFC.sqrt C
  have hAsa : IsSelfAdjoint A := (CFC.sqrt_nonneg C).isSelfAdjoint
  have hAA : A * A = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  refine ⟨A, measure_map_eq_of_hasGaussianLaw_of_cov_eq hX (hasGaussianLaw_mulVec_pi A) hEX
    (integral_mulVec_pi A) fun i j ↦ ?_, fun i ↦ ?_⟩
  · exact (cov_mulVec_pi hAsa hAA i j).symm ▸ rfl
  · rw [← covariance_self ((hX.eval i).aemeasurable)]
    change C i i = _; rw [← hAA, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← congr_fun (congr_fun hAsa.star_eq j) i]; exact (sq _).symm

private lemma hasGaussianLaw_of_isGaussianProcess_fintype
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX : IsGaussianProcess X P) : HasGaussianLaw (fun w i ↦ X i w) P := by
  have := Fintype.ofFinite ι
  exact (hX.hasGaussianLaw Finset.univ).map_fun
    ({ toFun v i := v ⟨i, Finset.mem_univ i⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl
       cont := continuous_pi fun i ↦
         continuous_apply (⟨i, Finset.mem_univ i⟩ : ↥(Finset.univ : Finset ι)) } :
      (↥(Finset.univ : Finset ι) → ℝ) →L[ℝ] (ι → ℝ))

private lemma integral_map_eq_of_map_eq {Ω₁ Ω₂ E : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace E] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : Ω₁ → E} {Y : Ω₂ → E} (hX : AEMeasurable X P₁) (hY : AEMeasurable Y P₂)
    (hmap : P₁.map X = P₂.map Y) {f : E → ℝ} (hf : AEStronglyMeasurable f (P₁.map X)) :
    ∫ w, f (X w) ∂P₁ = ∫ w, f (Y w) ∂P₂ := by
  rw [← integral_map hX hf, hmap, integral_map hY (hmap ▸ hf)]

/-- **Vitale's (1996) exponential inequality for centered Gaussian vectors**: for any centered
Gaussian vector `X : Ω → ι → ℝ` on a nonempty finite index set `ι`,
`∫ w, exp (⨆ i, (X w i - (1 / 2) * Var[fun w' ↦ X w' i; P])) dP ≤ exp (∫ w, (⨆ i, X w i) dP)`.
-/
theorem integral_exp_iSup_sub_half_variance_le_of_hasGaussianLaw
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) (hEX : ∀ i, ∫ w : Ω, X w i ∂P = 0) :
    ∫ w, Real.exp (⨆ i : ι, (X w i - (1 / 2) * Var[fun w' ↦ X w' i; P])) ∂P ≤
      Real.exp (∫ w, (⨆ i : ι, X w i) ∂P) := by
  have := Fintype.ofFinite ι
  obtain ⟨A, hmap, hvar⟩ := exists_cov_sqrt_pi_gaussianReal hX hEX
  have hGX := hasGaussianLaw_mulVec_pi A
  have hcontL : Continuous (fun v : ι → ℝ ↦
      Real.exp (⨆ i : ι, (v i - (1 / 2) * ∑ j : ι, A i j ^ 2))) :=
    Real.continuous_exp.comp (continuous_iSup_sub _)
  simp_rw [hvar]
  rw [integral_map_eq_of_map_eq hX.aemeasurable hGX.aemeasurable hmap hcontL.aestronglyMeasurable,
    integral_map_eq_of_map_eq hX.aemeasurable hGX.aemeasurable hmap
      continuous_iSup_apply.aestronglyMeasurable]
  exact integral_exp_iSup_mulVec_sub_half_sum_sq_le_pi_gaussianReal A

/-- **Vitale's (1996) exponential inequality for finite-index centered Gaussian processes**. -/
theorem integral_exp_iSup_sub_half_variance_le_of_isGaussianProcess_fintype
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] [Nonempty ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} (hX : IsGaussianProcess X P) (hEX : ∀ i, ∫ w : Ω, X i w ∂P = 0) :
    ∫ w, Real.exp (⨆ i : ι, (X i w - (1 / 2) * Var[X i; P])) ∂P ≤
      Real.exp (∫ w, (⨆ i : ι, X i w) ∂P) :=
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  integral_exp_iSup_sub_half_variance_le_of_hasGaussianLaw
    (hasGaussianLaw_of_isGaussianProcess_fintype hX) hEX

/-! ### Borell–TIS sub-Gaussian concentration and integrability on finite index sets -/

private lemma exp_neg_half_div_toNNReal {σ2 a : ℝ} (hσ2 : 0 ≤ σ2) :
    Real.exp (-a ^ 2 / (2 * (σ2.toNNReal : ℝ))) = Real.exp (-(1 / 2) * (a ^ 2 / σ2)) := by
  rw [Real.coe_toNNReal _ hσ2]
  rcases hσ2.eq_or_lt with h0 | hpos
  · simp [← h0]
  · congr 1; field_simp [hpos.ne']

/-- **Borell–TIS sub-Gaussian MGF bound for suprema of Gaussian linear forms**. -/
theorem hasSubgaussianMGF_iSup_mulVec_sub_integral_pi_gaussianReal
    {ι κ : Type*} [Finite ι] [Nonempty ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    HasSubgaussianMGF
      (fun g : κ → ℝ ↦
        (⨆ i : ι, (A *ᵥ g) i) -
          ∫ g' : κ → ℝ, (⨆ i : ι, (A *ᵥ g') i) ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1))
      ((⨆ i : ι, ∑ j : κ, A i j ^ 2).toNNReal)
      (Measure.pi fun _ : κ ↦ gaussianReal 0 1) := by
  have := Fintype.ofFinite ι
  let σ2 : ℝ := ⨆ i : ι, ∑ j : κ, A i j ^ 2
  have hσ2 : 0 ≤ σ2 := let ⟨i₀⟩ := ‹Nonempty ι›; (Finset.sum_nonneg fun j _ ↦ sq_nonneg _).trans
    (le_ciSup (Finite.bddAbove_range fun i : ι ↦ ∑ j : κ, A i j ^ 2) i₀)
  have hK_sq : (√σ2).toNNReal ^ 2 = σ2.toNNReal := by
    ext
    simp [Real.coe_toNNReal _ (Real.sqrt_nonneg σ2), Real.sq_sqrt hσ2, Real.coe_toNNReal _ hσ2]
  rw [← hK_sq]
  have hLip := lipschitzWith_iSup_mulVec_sub A (fun _ : ι ↦ (0 : ℝ))
  simp_rw [sub_zero] at hLip
  exact hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith hLip

/-- **Borell–TIS upper-tail concentration for suprema of Gaussian linear forms**. -/
theorem measureReal_iSup_mulVec_sub_integral_ge_le_pi_gaussianReal
    {ι κ : Type*} [Finite ι] [Nonempty ι] [Fintype κ] (A : Matrix ι κ ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    (Measure.pi fun _ : κ ↦ gaussianReal 0 1).real
        {g : κ → ℝ |
          a ≤ (⨆ i : ι, (A *ᵥ g) i) -
            ∫ g' : κ → ℝ, (⨆ i : ι, (A *ᵥ g') i)
              ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1)} ≤
      Real.exp (-(1 / 2) * (a ^ 2 / ⨆ i : ι, ∑ j : κ, A i j ^ 2)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ((hasSubgaussianMGF_iSup_mulVec_sub_integral_pi_gaussianReal A).measure_ge_le ha).trans_eq
    (exp_neg_half_div_toNNReal ((Finset.sum_nonneg fun j _ ↦ sq_nonneg _).trans
      (le_ciSup (Finite.bddAbove_range fun i : ι ↦ ∑ j : κ, A i j ^ 2) i₀)))

/-- **Borell–TIS sub-Gaussian MGF bound for suprema of centered Gaussian vectors**. -/
theorem hasSubgaussianMGF_iSup_sub_integral_of_hasGaussianLaw
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) (hEX : ∀ i, ∫ w : Ω, X w i ∂P = 0) :
    HasSubgaussianMGF (fun w ↦ (⨆ i : ι, X w i) - ∫ w', (⨆ i : ι, X w' i) ∂P)
      ((⨆ i : ι, Var[fun w' ↦ X w' i; P]).toNNReal) P := by
  have := Fintype.ofFinite ι
  obtain ⟨A, hmap, hvar⟩ := exists_cov_sqrt_pi_gaussianReal hX hEX
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hGX := hasGaussianLaw_mulVec_pi A
  have hmean : ∫ w', (⨆ i : ι, X w' i) ∂P = ∫ g : ι → ℝ, (⨆ i : ι, (A *ᵥ g) i) ∂μ₀ :=
    integral_map_eq_of_map_eq hX.aemeasurable hGX.aemeasurable hmap
      continuous_iSup_apply.aestronglyMeasurable
  have hsub0 := hasSubgaussianMGF_iSup_mulVec_sub_integral_pi_gaussianReal A
  let c₀ : ℝ := ∫ g', (⨆ i : ι, (A *ᵥ g') i) ∂μ₀
  have hmeas (t : ℝ) : AEStronglyMeasurable
      (fun v : ι → ℝ ↦ Real.exp (t * ((⨆ i : ι, v i) - c₀))) (P.map X) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_iSup_apply.sub continuous_const))).aestronglyMeasurable
  simp_rw [hvar]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hGX_int : Integrable (fun v : ι → ℝ ↦ Real.exp (t * ((⨆ i : ι, v i) - c₀)))
        (P.map X) := by
      rw [hmap]; exact (integrable_map_measure (hmap ▸ hmeas t) hGX.aemeasurable).mpr
        (hsub0.integrable_exp_mul t)
    simpa only [Function.comp_def, hmean] using
      (integrable_map_measure (hmeas t) hX.aemeasurable).mp hGX_int
  · rw [mgf, hmean, integral_map_eq_of_map_eq hX.aemeasurable hGX.aemeasurable hmap (hmeas t)]
    exact hsub0.mgf_le t

/-- **Borell–TIS upper-tail concentration for suprema of centered Gaussian vectors**. -/
private theorem measureReal_iSup_sub_integral_ge_le_of_hasGaussianLaw
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) (hEX : ∀ i, ∫ w : Ω, X w i ∂P = 0)
    {a : ℝ} (ha : 0 ≤ a) :
    P.real {w | a ≤ (⨆ i : ι, X w i) - ∫ w', (⨆ i : ι, X w' i) ∂P} ≤
      Real.exp (-(1 / 2) * (a ^ 2 / ⨆ i : ι, Var[fun w' ↦ X w' i; P])) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ((hasSubgaussianMGF_iSup_sub_integral_of_hasGaussianLaw hX hEX).measure_ge_le ha).trans_eq
    (exp_neg_half_div_toNNReal ((variance_nonneg _ P).trans
      (le_ciSup (Finite.bddAbove_range fun i : ι ↦ Var[fun w' ↦ X w' i; P]) i₀)))

/-- **Borell–TIS upper-tail concentration for finite-index centered Gaussian processes**. -/
theorem measureReal_iSup_sub_integral_ge_le_of_isGaussianProcess_fintype
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] [Nonempty ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} (hX : IsGaussianProcess X P) (hEX : ∀ i, ∫ w : Ω, X i w ∂P = 0)
    {a : ℝ} (ha : 0 ≤ a) :
    P.real {w | a ≤ (⨆ i : ι, X i w) - ∫ w', (⨆ i : ι, X i w') ∂P} ≤
      Real.exp (-(1 / 2) * (a ^ 2 / ⨆ i : ι, Var[X i; P])) :=
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  measureReal_iSup_sub_integral_ge_le_of_hasGaussianLaw
    (hasGaussianLaw_of_isGaussianProcess_fintype hX) hEX ha

/-- **Integrability of the supremum of a finite-index centered Gaussian vector**. -/
theorem integrable_iSup_of_hasGaussianLaw_fintype
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P) (hEX : ∀ i, ∫ w : Ω, X w i ∂P = 0) :
    Integrable (fun w ↦ ⨆ i : ι, X w i) P := by
  have := Fintype.ofFinite ι
  obtain ⟨A, hmap, _⟩ := exists_cov_sqrt_pi_gaussianReal hX hEX
  let μ₀ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hmp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) μ₀
      (stdGaussian (EuclideanSpace ℝ ι)) := ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩
  have hint_pi : Integrable (fun g : ι → ℝ ↦ ⨆ i : ι, (A *ᵥ g) i) μ₀ := by
    have hLSI : (stdGaussian (EuclideanSpace ℝ ι)).LogSobolevInequality (1 : ℝ≥0) :=
      logSobolevInequality_stdGaussian (EuclideanSpace ℝ ι)
    simpa only [Function.comp_def, WithLp.ofLp_toLp, sub_zero] using
      hmp.integrable_comp_of_integrable (hLSI.integrable_of_lipschitzWith
        (lipschitzWith_iSup_mulVec_sub A (fun _ : ι ↦ (0 : ℝ))))
  have hint_GX :
      Integrable (fun v : ι → ℝ ↦ ⨆ i : ι, v i) (μ₀.map fun g : ι → ℝ ↦ A *ᵥ g) :=
    (integrable_map_measure (continuous_iSup_apply.aestronglyMeasurable.mono_measure le_rfl)
      (hasGaussianLaw_mulVec_pi A).aemeasurable).mpr hint_pi
  exact (integrable_map_measure continuous_iSup_apply.aestronglyMeasurable hX.aemeasurable).mp
    (hmap ▸ hint_GX)

end VitaleFinite

end ProbabilityTheory
