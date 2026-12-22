module

public import PaperLib.Probability.RandomMatrix.GaussianComparison

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Finite-Index Slepian Gaussian Comparison

Finite-index Slepian Gaussian comparison inequalities for tail probabilities and squared
positive-part maxima of centered finite-dimensional Gaussian processes, together with integrability
of squared positive-part suprema and strictness / equality witnesses on `Fin 1` and `Fin 2`.

## Main declarations

* `ProbabilityTheory.measureReal_sup'_gt_le_measureReal_sup'_ge_of_cov_ge_pi_gaussianReal`:
  finite-index Slepian tail comparison under equal variances and ordered covariances.
* `ProbabilityTheory.integrable_max_sup'_zero_sq_pi_gaussianReal`:
  integrability of `(max (sup_i X_i) 0) ^ 2` for finite centered Gaussian linear combinations.
* `ProbabilityTheory.integral_max_sup'_zero_sq_le_of_cov_ge_pi_gaussianReal`:
  finite-index Slepian comparison for `𝔼[(max (sup_i X_i) 0)²]`.
* `ProbabilityTheory.exists_slepian_fin_two_witness`:
  strict covariance-comparison witness on `Fin 2` separating both tail and squared positive-part
  expectations.
* `ProbabilityTheory.slepian_fin_one_eq_witness`:
  singleton equality witness on `Fin 1` at threshold `t = 0` and squared positive-part expectation
  `1 / 2`.

## References

* Zachary Frangella, Joel A. Tropp, Madeleine Udell, *Randomized Nyström Preconditioning*,
  arXiv:2110.02820 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Finite-index Slepian comparison -/

section Slepian

private def sigmoidFactor (β t u : ℝ) : ℝ := (1 + Real.exp (β * (u - t)))⁻¹

private lemma sigmoidFactor_pos (β t u : ℝ) : 0 < sigmoidFactor β t u := by
  unfold sigmoidFactor; positivity

private lemma sigmoidFactor_le_one (β t u : ℝ) : sigmoidFactor β t u ≤ 1 := by
  unfold sigmoidFactor; exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (β * (u - t))])

private lemma abs_sigmoid_deriv_factor_le {β : ℝ} (hβ : 0 ≤ β) (t u : ℝ) :
    |-β * sigmoidFactor β t u * (1 - sigmoidFactor β t u)| ≤ β := by
  have hs := sigmoidFactor_pos β t u; have hsl := sigmoidFactor_le_one β t u
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hβ, abs_of_pos hs,
    abs_of_nonneg (sub_nonneg.mpr hsl)]
  exact (mul_le_of_le_one_right (mul_nonneg hβ hs.le) (by linarith)).trans
    (mul_le_of_le_one_right hβ hsl)

private lemma hasDerivAt_sigmoidFactor (β t u₀ : ℝ) :
    HasDerivAt (sigmoidFactor β t)
      (-β * sigmoidFactor β t u₀ * (1 - sigmoidFactor β t u₀)) u₀ := by
  have hexp : HasDerivAt (fun u ↦ 1 + Real.exp (β * (u - t)))
      (Real.exp (β * (u₀ - t)) * (β * 1)) u₀ :=
    (((hasDerivAt_id u₀).sub_const t).const_mul β).exp.const_add 1
  refine (hexp.inv (by positivity : 1 + Real.exp (β * (u₀ - t)) ≠ 0)).congr_deriv ?_
  simp only [sigmoidFactor]; have hpos : 1 + Real.exp (β * (u₀ - t)) ≠ 0 := by positivity
  field_simp; ring

private lemma hasDerivAt_sigmoidFactor_derivTerm (β t u₀ : ℝ) :
    HasDerivAt (fun u ↦ -β * sigmoidFactor β t u * (1 - sigmoidFactor β t u))
      (β ^ 2 * sigmoidFactor β t u₀ * (1 - sigmoidFactor β t u₀) *
        (1 - 2 * sigmoidFactor β t u₀)) u₀ := by
  have h1 := hasDerivAt_sigmoidFactor β t u₀
  convert (h1.const_mul (-β)).mul ((hasDerivAt_const u₀ (1 : ℝ)).fun_sub h1) using 1; ring

private def sigmoidProd {I : Type*} [Fintype I] (β t : ℝ) (z : I → ℝ) : ℝ :=
  ∏ i : I, sigmoidFactor β t (z i)

private lemma sigmoidProd_pos {I : Type*} [Fintype I] (β t : ℝ) (z : I → ℝ) :
    0 < sigmoidProd β t z := Finset.prod_pos fun i _ ↦ sigmoidFactor_pos β t (z i)

private lemma sigmoidProd_le_one {I : Type*} [Fintype I] (β t : ℝ) (z : I → ℝ) :
    sigmoidProd β t z ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ (sigmoidFactor_pos β t (z i)).le)
    fun i _ ↦ sigmoidFactor_le_one β t (z i)

private def sigmoidProdD1 {I : Type*} [Fintype I] [DecidableEq I]
    (β t : ℝ) (i : I) (z : I → ℝ) : ℝ :=
  (-β * sigmoidFactor β t (z i) * (1 - sigmoidFactor β t (z i))) *
    ∏ k ∈ Finset.univ.erase i, sigmoidFactor β t (z k)

private def sigmoidProdD2 {I : Type*} [Fintype I] [DecidableEq I]
    (β t : ℝ) (i j : I) (z : I → ℝ) : ℝ :=
  if i = j then
    (β ^ 2 * sigmoidFactor β t (z i) * (1 - sigmoidFactor β t (z i)) *
        (1 - 2 * sigmoidFactor β t (z i))) *
      ∏ k ∈ Finset.univ.erase i, sigmoidFactor β t (z k)
  else
    (-β * sigmoidFactor β t (z i) * (1 - sigmoidFactor β t (z i))) *
      (-β * sigmoidFactor β t (z j) * (1 - sigmoidFactor β t (z j))) *
      ∏ k ∈ (Finset.univ.erase i).erase j, sigmoidFactor β t (z k)

private lemma continuous_sigmoidFactor_comp {α : Type*} [TopologicalSpace α]
    (β t : ℝ) {f : α → ℝ} (hf : Continuous f) : Continuous fun x ↦ sigmoidFactor β t (f x) :=
  (continuous_const.add (Real.continuous_exp.comp
    (continuous_const.mul (hf.sub continuous_const)))).inv₀ fun _ ↦ by dsimp; positivity

private lemma continuous_sigmoidProd {I : Type*} [Fintype I] (β t : ℝ) :
    Continuous (sigmoidProd (I := I) β t) :=
  continuous_finsetProd _ fun i _ ↦ continuous_sigmoidFactor_comp β t (continuous_apply i)

private lemma continuous_sigmoidProdD1 {I : Type*} [Fintype I] [DecidableEq I]
    (β t : ℝ) (i : I) : Continuous (sigmoidProdD1 β t i) :=
  have hf (k : I) : Continuous fun z : I → ℝ ↦ sigmoidFactor β t (z k) :=
    continuous_sigmoidFactor_comp β t (continuous_apply k)
  ((continuous_const.mul (hf i)).mul (continuous_const.sub (hf i))).mul
    (continuous_finsetProd _ fun k _ ↦ hf k)

private lemma continuous_sigmoidProdD2 {I : Type*} [Fintype I] [DecidableEq I]
    (β t : ℝ) (i j : I) : Continuous (sigmoidProdD2 β t i j) := by
  have hf (k : I) : Continuous fun z : I → ℝ ↦ sigmoidFactor β t (z k) :=
    continuous_sigmoidFactor_comp β t (continuous_apply k)
  by_cases hij : i = j
  · subst hij
    rw [show sigmoidProdD2 β t i i = fun z ↦ (β ^ 2 * sigmoidFactor β t (z i) *
        (1 - sigmoidFactor β t (z i)) * (1 - 2 * sigmoidFactor β t (z i))) *
        ∏ k ∈ Finset.univ.erase i, sigmoidFactor β t (z k) by funext z; simp [sigmoidProdD2]]
    exact (((continuous_const.mul (hf i)).mul (continuous_const.sub (hf i))).mul
      (continuous_const.sub (continuous_const.mul (hf i)))).mul
      (continuous_finsetProd _ fun k _ ↦ hf k)
  · rw [show sigmoidProdD2 β t i j = fun z ↦
        (-β * sigmoidFactor β t (z i) * (1 - sigmoidFactor β t (z i))) *
          (-β * sigmoidFactor β t (z j) * (1 - sigmoidFactor β t (z j))) *
          ∏ k ∈ (Finset.univ.erase i).erase j, sigmoidFactor β t (z k) by
      funext z; simp [sigmoidProdD2, hij]]
    exact (((continuous_const.mul (hf i)).mul (continuous_const.sub (hf i))).mul
      ((continuous_const.mul (hf j)).mul (continuous_const.sub (hf j)))).mul
      (continuous_finsetProd _ fun k _ ↦ hf k)

private lemma abs_sigmoidProdD1_le {I : Type*} [Fintype I] [DecidableEq I]
    {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) (i : I) (z : I → ℝ) : |sigmoidProdD1 β t i z| ≤ β := by
  have hpos : 0 < ∏ k ∈ Finset.univ.erase i, sigmoidFactor β t (z k) :=
    Finset.prod_pos fun k _ ↦ sigmoidFactor_pos β t (z k)
  have hle : ∏ k ∈ Finset.univ.erase i, sigmoidFactor β t (z k) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ ↦ (sigmoidFactor_pos β t (z k)).le)
      fun k _ ↦ sigmoidFactor_le_one β t (z k)
  rw [sigmoidProdD1, abs_mul, abs_of_pos hpos]
  exact (mul_le_of_le_one_right (abs_nonneg _) hle).trans (abs_sigmoid_deriv_factor_le hβ t (z i))

private lemma abs_sigmoidProdD2_le {I : Type*} [Fintype I] [DecidableEq I]
    {β : ℝ} (hβ : 0 ≤ β) (t : ℝ) (i j : I) (z : I → ℝ) : |sigmoidProdD2 β t i j z| ≤ β ^ 2 := by
  by_cases hij : i = j
  · subst hij; simp only [sigmoidProdD2, ↓reduceIte]
    have hs := sigmoidFactor_pos β t (z i); have hsl := sigmoidFactor_le_one β t (z i)
    have hpos : 0 < ∏ k ∈ Finset.univ.erase i, sigmoidFactor β t (z k) :=
      Finset.prod_pos fun k _ ↦ sigmoidFactor_pos β t (z k)
    have hle : ∏ k ∈ Finset.univ.erase i, sigmoidFactor β t (z k) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ ↦ (sigmoidFactor_pos β t (z k)).le)
        fun k _ ↦ sigmoidFactor_le_one β t (z k)
    have h12 : |1 - 2 * sigmoidFactor β t (z i)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hpos, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg β),
      abs_of_pos hs, abs_of_nonneg (sub_nonneg.mpr hsl)]
    have h1 : β ^ 2 * sigmoidFactor β t (z i) * (1 - sigmoidFactor β t (z i)) ≤ β ^ 2 :=
      (mul_le_of_le_one_right (by positivity) (by linarith)).trans
        (mul_le_of_le_one_right (sq_nonneg β) hsl)
    exact (mul_le_of_le_one_right (by positivity) hle).trans
      ((mul_le_of_le_one_right (by positivity) h12).trans h1)
  · simp only [sigmoidProdD2, hij, ↓reduceIte]
    have hpos : 0 < ∏ k ∈ (Finset.univ.erase i).erase j, sigmoidFactor β t (z k) :=
      Finset.prod_pos fun k _ ↦ sigmoidFactor_pos β t (z k)
    have hle : ∏ k ∈ (Finset.univ.erase i).erase j, sigmoidFactor β t (z k) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ ↦ (sigmoidFactor_pos β t (z k)).le)
        fun k _ ↦ sigmoidFactor_le_one β t (z k)
    rw [abs_mul, abs_mul, abs_of_pos hpos]
    exact (mul_le_of_le_one_right (by positivity) hle).trans <| by
      rw [sq]; exact mul_le_mul (abs_sigmoid_deriv_factor_le hβ t (z i))
        (abs_sigmoid_deriv_factor_le hβ t (z j)) (abs_nonneg _) hβ

private lemma sigmoidProdD2_nonneg_of_ne {I : Type*} [Fintype I] [DecidableEq I]
    (β t : ℝ) {i j : I} (hij : i ≠ j) (z : I → ℝ) : 0 ≤ sigmoidProdD2 β t i j z := by
  simp only [sigmoidProdD2, hij, ↓reduceIte]
  have hpos : 0 < ∏ k ∈ (Finset.univ.erase i).erase j, sigmoidFactor β t (z k) :=
    Finset.prod_pos fun k _ ↦ sigmoidFactor_pos β t (z k)
  have hsi := sigmoidFactor_pos β t (z i); have hsli := sigmoidFactor_le_one β t (z i)
  have hsj := sigmoidFactor_pos β t (z j); have hslj := sigmoidFactor_le_one β t (z j)
  rw [show (-β * sigmoidFactor β t (z i) * (1 - sigmoidFactor β t (z i))) *
      (-β * sigmoidFactor β t (z j) * (1 - sigmoidFactor β t (z j))) =
      β ^ 2 * (sigmoidFactor β t (z i) * (1 - sigmoidFactor β t (z i))) *
        (sigmoidFactor β t (z j) * (1 - sigmoidFactor β t (z j))) by ring]
  exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg β) (mul_nonneg hsi.le (sub_nonneg.mpr hsli)))
    (mul_nonneg hsj.le (sub_nonneg.mpr hslj))) hpos.le

private lemma hasDerivAt_sigmoidProd {I : Type*} [Fintype I] [DecidableEq I]
    (β t : ℝ) {z : ℝ → I → ℝ} {z' : I → ℝ} {u₀ : ℝ}
    (hz : ∀ i : I, HasDerivAt (fun u ↦ z u i) (z' i) u₀) :
    HasDerivAt (fun u ↦ sigmoidProd β t (z u))
      (∑ i : I, sigmoidProdD1 β t i (z u₀) * z' i) u₀ := by
  have hfac : ∀ i ∈ (Finset.univ : Finset I),
      HasDerivAt (fun u ↦ sigmoidFactor β t (z u i))
        ((-β * sigmoidFactor β t (z u₀ i) * (1 - sigmoidFactor β t (z u₀ i))) * z' i) u₀ :=
    fun i _ ↦ by simpa only [Function.comp_def] using
      (hasDerivAt_sigmoidFactor β t (z u₀ i)).comp u₀ (hz i)
  refine (HasDerivAt.fun_finsetProd hfac).congr_deriv ?_
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [sigmoidProdD1, smul_eq_mul]; ring

private lemma hasDerivAt_sigmoidProdD1 {I : Type*} [Fintype I] [DecidableEq I]
    (β t : ℝ) (i : I) {z : ℝ → I → ℝ} {z' : I → ℝ} {u₀ : ℝ}
    (hz : ∀ j : I, HasDerivAt (fun u ↦ z u j) (z' j) u₀) :
    HasDerivAt (fun u ↦ sigmoidProdD1 β t i (z u))
      (∑ j : I, sigmoidProdD2 β t i j (z u₀) * z' j) u₀ := by
  have hg : HasDerivAt
      (fun u ↦ -β * sigmoidFactor β t (z u i) * (1 - sigmoidFactor β t (z u i)))
      ((β ^ 2 * sigmoidFactor β t (z u₀ i) * (1 - sigmoidFactor β t (z u₀ i)) *
        (1 - 2 * sigmoidFactor β t (z u₀ i))) * z' i) u₀ := by
    simpa only [Function.comp_def] using
      (hasDerivAt_sigmoidFactor_derivTerm β t (z u₀ i)).comp u₀ (hz i)
  have hfac : ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun u ↦ sigmoidFactor β t (z u j))
        ((-β * sigmoidFactor β t (z u₀ j) * (1 - sigmoidFactor β t (z u₀ j))) * z' j) u₀ :=
    fun j _ ↦ by simpa only [Function.comp_def] using
      (hasDerivAt_sigmoidFactor β t (z u₀ j)).comp u₀ (hz j)
  refine (hg.mul (HasDerivAt.fun_finsetProd hfac)).congr_deriv ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.mul_sum]; congr 1
  · simp only [sigmoidProdD2, ↓reduceIte]; ring
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [sigmoidProdD2, (Finset.ne_of_mem_erase hj).symm, ↓reduceIte, smul_eq_mul]; ring

private lemma continuous_sum_univ {α I : Type*} [TopologicalSpace α] [Fintype I]
    {f : I → α → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i : I, f i x := by
  classical
  exact Finset.induction (by simp only [Finset.sum_empty]; exact continuous_const)
    (fun a s ha ih ↦ by simp only [Finset.sum_insert ha]; exact (hf a).add ih) Finset.univ

private lemma integrable_abs_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr (integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _))

private lemma abs_unit_comb_le {a b x y : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * x + b * y| ≤ |x| + |y| := by
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |x| + 1 * |y| := add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    _ = |x| + |y| := by ring

private lemma integral_sigmoidProd_ibp_factor {I ι : Type*} [Fintype I] [DecidableEq I]
    [Fintype ι] (C : I → ι → ℝ) (y : I → ℝ) (s β t : ℝ) (hβ : 0 ≤ β) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → I → ℝ := fun g j ↦ s * (∑ a : ι, C j a * g a) + y j
    ∫ g, (∑ i : I, ∑ a : ι, C i a * (g a * sigmoidProdD1 β t i (Z g))) ∂μ =
      ∫ g, s * ∑ i : I, ∑ j : I,
        (∑ a : ι, C i a * C j a) * sigmoidProdD2 β t i j (Z g) ∂μ := by
  classical
  intro μ Z
  have hZ_cont : Continuous Z := continuous_pi fun j ↦ by dsimp [Z]; fun_prop
  have hd1_cont (i : I) : Continuous (fun g : ι → ℝ ↦ sigmoidProdD1 β t i (Z g)) :=
    (continuous_sigmoidProdD1 β t i).comp hZ_cont
  have hd2_cont (i j : I) : Continuous (fun g : ι → ℝ ↦ sigmoidProdD2 β t i j (Z g)) :=
    (continuous_sigmoidProdD2 β t i j).comp hZ_cont
  have hfib (i : I) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ C i a * (g a * sigmoidProdD1 β t i (Z g))) μ :=
    (((integrable_abs_eval_pi_gaussianReal a).const_mul β).mono'
      (((continuous_apply a).mul (hd1_cont i)).aestronglyMeasurable) (ae_of_all _ fun g ↦ by
        dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul, mul_comm β]
        exact mul_le_mul_of_nonneg_left (abs_sigmoidProdD1_le hβ t i (Z g))
          (abs_nonneg _))).const_mul _
  have haux_cont (a : ι) (i : I) :
      Continuous (fun g : ι → ℝ ↦ ∑ j : I, s * C j a * sigmoidProdD2 β t i j (Z g)) :=
    continuous_sum_univ fun j ↦ continuous_const.mul (hd2_cont i j)
  have haux_int (a : ι) (i : I) (c : ℝ) :
      Integrable (fun g : ι → ℝ ↦ c * ∑ j : I, s * C j a * sigmoidProdD2 β t i j (Z g)) μ :=
    (integrable_const (|c| * ∑ j : I, |s * C j a| * β ^ 2)).mono'
      (continuous_const.mul (haux_cont a i)).aestronglyMeasurable (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left
              (abs_sigmoidProdD2_le hβ t i j (Z g)) (abs_nonneg _))) (abs_nonneg _))
  have hIBP (i : I) (a : ι) : ∫ g, g a * sigmoidProdD1 β t i (Z g) ∂μ =
      ∫ g, ∑ j : I, s * C j a * sigmoidProdD2 β t i j (Z g) ∂μ := by
    refine integral_eval_mul_eq_integral_deriv_pi_gaussianReal a
      (M := β) (B := ∑ j : I, |s * C j a| * β ^ 2) (hd1_cont i) (haux_cont a i)
      (fun g ↦ abs_sigmoidProdD1_le hβ t i (Z g))
      (fun g ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (abs_sigmoidProdD2_le hβ t i j (Z g)) (abs_nonneg _))) (fun g u₀ ↦ ?_)
    have hZ_der (j : I) : HasDerivAt (fun u ↦ Z (Function.update g a u) j) (s * C j a) u₀ := by
      have hdecomp (u : ℝ) : ∑ a' : ι, C j a' * Function.update g a u a' =
          C j a * u + ∑ a' ∈ Finset.univ.erase a, C j a' * g a' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
      have hsum : HasDerivAt (fun u ↦ ∑ a' : ι, C j a' * Function.update g a u a') (C j a) u₀ := by
        simp_rw [hdecomp]
        simpa using ((hasDerivAt_id u₀).const_mul (C j a)).add_const
          (∑ a' ∈ Finset.univ.erase a, C j a' * g a')
      exact (hsum.const_mul s).add_const (y j)
    convert hasDerivAt_sigmoidProdD1 β t i hZ_der using 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun a _ ↦ hfib i a]
  calc ∑ i : I, ∫ g, ∑ a : ι, C i a * (g a * sigmoidProdD1 β t i (Z g)) ∂μ
      = ∑ i : I, ∑ a : ι, ∫ g, C i a * ∑ j : I, s * C j a * sigmoidProdD2 β t i j (Z g) ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_finsetSum Finset.univ fun a _ ↦ hfib i a]
          exact Finset.sum_congr rfl fun a _ ↦ by
            rw [integral_const_mul, hIBP i a, integral_const_mul]
    _ = ∫ g, ∑ i : I, ∑ a : ι, C i a * ∑ j : I, s * C j a * sigmoidProdD2 β t i j (Z g) ∂μ := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ haux_int a i (C i a)]
        exact Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum Finset.univ fun a _ ↦ haux_int a i (C i a)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun g ↦ by
        dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        calc ∑ a : ι, C i a * ∑ j : I, s * C j a * sigmoidProdD2 β t i j (Z g)
            = ∑ a : ι, ∑ j : I, s * (C i a * C j a) * sigmoidProdD2 β t i j (Z g) :=
              Finset.sum_congr rfl fun a _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : I, ∑ a : ι, s * (C i a * C j a) * sigmoidProdD2 β t i j (Z g) :=
              Finset.sum_comm
          _ = s * ∑ j : I, (∑ a : ι, C i a * C j a) * sigmoidProdD2 β t i j (Z g) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
                rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc])

private lemma integral_sigmoidProd_ge_of_cov_ge
    {I ι₁ ι₂ : Type*} [Fintype I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hvar : ∀ i : I, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i j : I, ∑ b : ι₂, B i b * B j b ≤ ∑ a : ι₁, A i a * A j a)
    {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    ∫ h, sigmoidProd β t (fun i ↦ ∑ b : ι₂, B i b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, sigmoidProd β t (fun i ↦ ∑ a : ι₁, A i a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : I → (ι₁ → ℝ) → ℝ := fun i g ↦ ∑ a : ι₁, A i a * g a
  let Y : I → (ι₂ → ℝ) → ℝ := fun i h ↦ ∑ b : ι₂, B i b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → ℝ :=
    fun θ p i ↦ Real.cos θ * X i p.1 + Real.sin θ * Y i p.2
  let φ : ℝ → ℝ := fun θ ↦ ∫ p, sigmoidProd β t (Z θ p) ∂(μ₁.prod μ₂)
  have hZ_cont (θ : ℝ) : Continuous (Z θ) := continuous_pi fun i ↦ by dsimp [Z, X, Y]; fun_prop
  have hprod_cont (θ : ℝ) : Continuous (fun p ↦ sigmoidProd β t (Z θ p)) :=
    (continuous_sigmoidProd β t).comp (hZ_cont θ)
  have hd1_cont (θ : ℝ) (i : I) : Continuous (fun p ↦ sigmoidProdD1 β t i (Z θ p)) :=
    (continuous_sigmoidProdD1 β t i).comp (hZ_cont θ)
  have hd2_cont (θ : ℝ) (i j : I) : Continuous (fun p ↦ sigmoidProdD2 β t i j (Z θ p)) :=
    (continuous_sigmoidProdD2 β t i j).comp (hZ_cont θ)
  have hF_int (θ : ℝ) : Integrable (fun p ↦ sigmoidProd β t (Z θ p)) (μ₁.prod μ₂) :=
    (integrable_const (1 : ℝ)).mono' (hprod_cont θ).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (sigmoidProd_pos β t (Z θ p))]
      exact sigmoidProd_le_one β t (Z θ p))
  have hbound_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      ∑ i : I, β * (|X i p.1| + |Y i p.2|)) (μ₁.prod μ₂) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (((integrable_abs_linear_pi_gaussianReal (A i)).comp_fst (ν := μ₂)).add
        ((integrable_abs_linear_pi_gaussianReal (B i)).comp_snd (μ := μ₁))).const_mul β
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    ∑ i : I, sigmoidProdD1 β t i (Z θ p) * (-Real.sin θ * X i p.1 + Real.cos θ * Y i p.2)
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ p, F' θ p ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous (F' θ) :=
      continuous_sum_univ fun i ↦ (hd1_cont θ i).mul (by dsimp [X, Y]; fun_prop)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun s ↦ (hprod_cont s).aestronglyMeasurable)
      (hF_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun p s _ ↦ ?_) hbound_int
      (ae_of_all _ fun p s _ ↦ hasDerivAt_sigmoidProd β t fun i ↦
        ((Real.hasDerivAt_cos s).mul_const (X i p.1)).add
          ((Real.hasDerivAt_sin s).mul_const (Y i p.2)))).2
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul (abs_sigmoidProdD1_le hβ.le t i (Z s p))
      (abs_unit_comb_le (by rw [abs_neg]; exact Real.abs_sin_le_one s) (Real.abs_cos_le_one s))
      (abs_nonneg _) hβ.le
  have hderiv_nonpos (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : deriv φ θ ≤ 0 := by
    rw [(hderiv_φ θ).deriv]
    have hquad_int (d : I → I → ℝ) : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        Real.sin θ * Real.cos θ * ∑ i : I, ∑ j : I,
          d i j * sigmoidProdD2 β t i j (Z θ p)) (μ₁.prod μ₂) := by
      refine (integrable_const (|Real.sin θ * Real.cos θ| *
          ∑ i : I, ∑ j : I, |d i j| * β ^ 2)).mono'
        (continuous_const.mul (continuous_sum_univ fun i ↦ continuous_sum_univ fun j ↦
          continuous_const.mul (hd2_cont θ i j))).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left
              (abs_sigmoidProdD2_le hβ.le t i j (Z θ p)) (abs_nonneg _)) (abs_nonneg _)
    have hY_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * sigmoidProdD1 β t i (Z θ p))) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        (((integrable_abs_eval_pi_gaussianReal b).comp_snd (μ := μ₁)).const_mul β).mono'
          (((continuous_apply b).comp continuous_snd).mul (hd1_cont θ i)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, mul_comm β]
            exact mul_le_mul_of_nonneg_left (abs_sigmoidProdD1_le hβ.le t i (Z θ p))
              (abs_nonneg _)) |>.const_mul _
    have hX_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * sigmoidProdD1 β t i (Z θ p))) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
        (((integrable_abs_eval_pi_gaussianReal a).comp_fst (ν := μ₂)).const_mul β).mono'
          (((continuous_apply a).comp continuous_fst).mul (hd1_cont θ i)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, mul_comm β]
            exact mul_le_mul_of_nonneg_left (abs_sigmoidProdD1_le hβ.le t i (Z θ p))
              (abs_nonneg _)) |>.const_mul _
    have hF'_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : F' θ p =
        (Real.cos θ * ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * sigmoidProdD1 β t i (Z θ p))) -
        Real.sin θ * ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * sigmoidProdD1 β t i (Z θ p)) := by
      dsimp only [F', X, Y]; simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_add, Finset.mul_sum]; rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring)
        (Finset.sum_congr rfl fun a _ ↦ by ring)
    have hY_part : Real.cos θ * ∫ p, ∑ i : I, ∑ b : ι₂,
          B i b * (p.2 b * sigmoidProdD1 β t i (Z θ p)) ∂(μ₁.prod μ₂) =
        ∫ p, Real.sin θ * Real.cos θ * ∑ i : I, ∑ j : I,
          (∑ b : ι₂, B i b * B j b) * sigmoidProdD2 β t i j (Z θ p) ∂(μ₁.prod μ₂) := by
      rw [integral_prod _ hY_sum_int, ← integral_const_mul,
        integral_prod _ (hquad_int fun i j ↦ ∑ b : ι₂, B i b * B j b)]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
      have hibp := integral_sigmoidProd_ibp_factor B (fun j ↦ Real.cos θ * X j g)
        (Real.sin θ) β t hβ.le
      have hZeq (h : ι₂ → ℝ) :
          (fun j ↦ Real.sin θ * (∑ b : ι₂, B j b * h b) + Real.cos θ * X j g) = Z θ (g, h) := by
        funext j; simp [Z, Y, add_comm]
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun h ↦ by ring)
    have hX_part : Real.sin θ * ∫ p, ∑ i : I, ∑ a : ι₁,
          A i a * (p.1 a * sigmoidProdD1 β t i (Z θ p)) ∂(μ₁.prod μ₂) =
        ∫ p, Real.sin θ * Real.cos θ * ∑ i : I, ∑ j : I,
          (∑ a : ι₁, A i a * A j a) * sigmoidProdD2 β t i j (Z θ p) ∂(μ₁.prod μ₂) := by
      rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul,
        integral_prod_symm _ (hquad_int fun i j ↦ ∑ a : ι₁, A i a * A j a)]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
      have hibp := integral_sigmoidProd_ibp_factor A (fun j ↦ Real.sin θ * Y j h)
        (Real.cos θ) β t hβ.le
      have hZeq (g : ι₁ → ℝ) :
          (fun j ↦ Real.cos θ * (∑ a : ι₁, A j a * g a) + Real.sin θ * Y j h) = Z θ (g, h) := rfl
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    simp_rw [hF'_eq]
    rw [integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _),
      integral_const_mul, integral_const_mul, hY_part, hX_part,
      ← integral_sub (hquad_int fun i j ↦ ∑ b : ι₂, B i b * B j b)
        (hquad_int fun i j ↦ ∑ a : ι₁, A i a * A j a)]
    refine integral_nonpos fun p ↦ ?_
    change Real.sin θ * Real.cos θ * ∑ i : I, ∑ j : I,
        (∑ b : ι₂, B i b * B j b) * sigmoidProdD2 β t i j (Z θ p) -
      Real.sin θ * Real.cos θ * ∑ i : I, ∑ j : I,
        (∑ a : ι₁, A i a * A j a) * sigmoidProdD2 β t i j (Z θ p) ≤ 0
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    rw [sub_nonpos]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      (mul_nonneg hsin hcos)
    by_cases hij : i = j
    · subst hij
      rw [show ∑ b : ι₂, B i b * B i b = ∑ a : ι₁, A i a * A i a by
        simpa only [sq] using (hvar i).symm]
    · exact mul_le_mul_of_nonneg_right (hcov i j) (sigmoidProdD2_nonneg_of_ne β t hij (Z θ p))
  have hmono : MonotoneOn (fun s ↦ -φ s) (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).neg.continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).neg.differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ by
        have hdn := hderiv_nonpos θ (interior_subset hθ)
        have hneg : HasDerivAt (fun s ↦ -φ s) (-(∫ p, F' θ p ∂(μ₁.prod μ₂))) θ :=
          (hderiv_φ θ).neg
        rw [(hderiv_φ θ).deriv] at hdn; rw [hneg.deriv]; exact neg_nonneg.mpr hdn)
  have h0le := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hle : φ (Real.pi / 2) ≤ φ 0 := by linarith
  have hφ0 : φ 0 = ∫ g, sigmoidProd β t (fun i ↦ X i g) ∂μ₁ := by
    dsimp only [φ, Z]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z] using hF_int 0)]; simp [integral_const]
  have hφpi : φ (Real.pi / 2) = ∫ h, sigmoidProd β t (fun i ↦ Y i h) ∂μ₂ := by
    dsimp only [φ, Z]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z] using hF_int (Real.pi / 2))]; simp [integral_const]
  rwa [hφ0, hφpi] at hle

/-- **Slepian's Lemma (tail probabilities, finite index set).** Let `I`, `ι₁`, `ι₂` be finite with
`I` nonempty, and let `X_i = ∑ a, A i a * g a` and `Y_i = ∑ b, B i b * h b` be centered Gaussian
vectors with equal variances `Var(X_i) = Var(Y_i)` and ordered covariances
`Cov(Y_i, Y_j) ≤ Cov(X_i, X_j)`. Then for every `t : ℝ`,
`P(sup_i X_i > t) ≤ P(sup_i Y_i ≥ t)`. -/
theorem measureReal_sup'_gt_le_measureReal_sup'_ge_of_cov_ge_pi_gaussianReal
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hvar : ∀ i : I, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i j : I, ∑ b : ι₂, B i b * B j b ≤ ∑ a : ι₁, A i a * A j a)
    (t : ℝ) :
    (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | t < Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι₁, A i a * g a} ≤
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | t ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * h b} := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : (ι₁ → ℝ) → I → ℝ := fun g i ↦ ∑ a : ι₁, A i a * g a
  let Y : (ι₂ → ℝ) → I → ℝ := fun h i ↦ ∑ b : ι₂, B i b * h b
  let S₁ : Set (ι₁ → ℝ) := {g | t < Finset.univ.sup' Finset.univ_nonempty (X g)}
  let S₂ : Set (ι₂ → ℝ) := {h | t ≤ Finset.univ.sup' Finset.univ_nonempty (Y h)}
  have hX_cont (i : I) : Continuous (fun g : ι₁ → ℝ ↦ X g i) := by dsimp [X]; fun_prop
  have hY_cont (i : I) : Continuous (fun h : ι₂ → ℝ ↦ Y h i) := by dsimp [Y]; fun_prop
  have hS₁_meas : MeasurableSet S₁ :=
    (isOpen_lt continuous_const
      (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ hX_cont i)).measurableSet
  have hS₂_meas : MeasurableSet S₂ :=
    (isClosed_le continuous_const
      (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ hY_cont i)).measurableSet
  have hprod_cont₁ (n : ℕ) : Continuous (fun g ↦ sigmoidProd ((n : ℝ) + 1) t (X g)) :=
    (continuous_sigmoidProd ((n : ℝ) + 1) t).comp (continuous_pi hX_cont)
  have hprod_cont₂ (n : ℕ) : Continuous (fun h ↦ sigmoidProd ((n : ℝ) + 1) t (Y h)) :=
    (continuous_sigmoidProd ((n : ℝ) + 1) t).comp (continuous_pi hY_cont)
  have hprod_int₁ (n : ℕ) : Integrable (fun g ↦ sigmoidProd ((n : ℝ) + 1) t (X g)) μ₁ :=
    (integrable_const (1 : ℝ)).mono' (hprod_cont₁ n).aestronglyMeasurable (ae_of_all _ fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (sigmoidProd_pos _ _ _)]; exact sigmoidProd_le_one _ _ _)
  have hprod_int₂ (n : ℕ) : Integrable (fun h ↦ sigmoidProd ((n : ℝ) + 1) t (Y h)) μ₂ :=
    (integrable_const (1 : ℝ)).mono' (hprod_cont₂ n).aestronglyMeasurable (ae_of_all _ fun h ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (sigmoidProd_pos _ _ _)]; exact sigmoidProd_le_one _ _ _)
  have hchain (n : ℕ) :
      ∫ g, S₁.indicator (fun g ↦ 1 - sigmoidProd ((n : ℝ) + 1) t (X g)) g ∂μ₁ ≤
        μ₂.real S₂ +
          ∫ h, S₂ᶜ.indicator (fun h ↦ 1 - sigmoidProd ((n : ℝ) + 1) t (Y h)) h ∂μ₂ := by
    have hcomp :=
      integral_sigmoidProd_ge_of_cov_ge A B hvar hcov (by positivity : 0 < (n : ℝ) + 1) t
    have hLHS : ∫ g, S₁.indicator (fun g ↦ 1 - sigmoidProd ((n : ℝ) + 1) t (X g)) g ∂μ₁ ≤
        ∫ g, (1 - sigmoidProd ((n : ℝ) + 1) t (X g)) ∂μ₁ :=
      integral_mono (((integrable_const (1 : ℝ)).sub (hprod_int₁ n)).indicator hS₁_meas)
        ((integrable_const (1 : ℝ)).sub (hprod_int₁ n))
        (Set.indicator_le_self' fun g _ ↦ sub_nonneg.mpr (sigmoidProd_le_one _ _ _))
    have hmid : ∫ g, (1 - sigmoidProd ((n : ℝ) + 1) t (X g)) ∂μ₁ ≤
        ∫ h, (1 - sigmoidProd ((n : ℝ) + 1) t (Y h)) ∂μ₂ := by
      rw [integral_sub (integrable_const (1 : ℝ)) (hprod_int₁ n),
        integral_sub (integrable_const (1 : ℝ)) (hprod_int₂ n),
        integral_const, integral_const, probReal_univ, probReal_univ, one_smul]; linarith
    have hint_sub : Integrable (fun h ↦ 1 - sigmoidProd ((n : ℝ) + 1) t (Y h)) μ₂ :=
      (integrable_const (1 : ℝ)).sub (hprod_int₂ n)
    have hind_one : Integrable (fun h ↦ S₂.indicator (fun _ ↦ (1 : ℝ)) h) μ₂ :=
      (integrable_const (1 : ℝ)).indicator hS₂_meas
    have hRHS : ∫ h, (1 - sigmoidProd ((n : ℝ) + 1) t (Y h)) ∂μ₂ ≤ μ₂.real S₂ +
        ∫ h, S₂ᶜ.indicator (fun h ↦ 1 - sigmoidProd ((n : ℝ) + 1) t (Y h)) h ∂μ₂ := by
      calc ∫ h, (1 - sigmoidProd ((n : ℝ) + 1) t (Y h)) ∂μ₂
          ≤ ∫ h, (S₂.indicator (fun _ ↦ (1 : ℝ)) h +
              S₂ᶜ.indicator (fun h ↦ 1 - sigmoidProd ((n : ℝ) + 1) t (Y h)) h) ∂μ₂ := by
            refine integral_mono hint_sub (hind_one.add (hint_sub.indicator hS₂_meas.compl))
              fun h ↦ ?_
            by_cases hh : h ∈ S₂
            · simp only [Set.indicator_of_mem hh,
                Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hh), add_zero]
              linarith [sigmoidProd_pos ((n : ℝ) + 1) t (Y h)]
            · simp only [Set.indicator_of_notMem hh, Set.indicator_of_mem (Set.mem_compl hh),
                zero_add, le_rfl]
        _ = μ₂.real S₂ +
              ∫ h, S₂ᶜ.indicator (fun h ↦ 1 - sigmoidProd ((n : ℝ) + 1) t (Y h)) h ∂μ₂ := by
            rw [integral_add hind_one (hint_sub.indicator hS₂_meas.compl),
              integral_indicator_const (1 : ℝ) hS₂_meas, smul_eq_mul, mul_one]
    exact hLHS.trans (hmid.trans hRHS)
  have hlim₁ : Filter.Tendsto
      (fun n : ℕ ↦ ∫ g, S₁.indicator (fun g ↦ 1 - sigmoidProd ((n : ℝ) + 1) t (X g)) g ∂μ₁)
      Filter.atTop (nhds (μ₁.real S₁)) := by
    rw [← integral_indicator_one hS₁_meas]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (((continuous_const.sub (hprod_cont₁ n)).aestronglyMeasurable).indicator hS₁_meas))
      (integrable_const (1 : ℝ)) (fun n ↦ ae_of_all _ fun g ↦ ?_) (ae_of_all _ fun g ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg
        (fun g _ ↦ sub_nonneg.mpr (sigmoidProd_le_one _ _ _)) g)]
      by_cases hg : g ∈ S₁
      · rw [Set.indicator_of_mem hg]; linarith [sigmoidProd_pos ((n : ℝ) + 1) t (X g)]
      · rw [Set.indicator_of_notMem hg]; exact zero_le_one
    · by_cases hg : g ∈ S₁
      · simp only [Set.indicator_of_mem hg, Pi.one_apply]
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (X g)
        have hpos : 0 < X g i₀ - t := sub_pos.mpr (hi₀ ▸ (hg : t < _))
        have hden : Filter.Tendsto (fun n : ℕ ↦ 1 + Real.exp (((n : ℝ) + 1) * (X g i₀ - t)))
            Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_left zero_le_one)
            (Real.tendsto_exp_atTop.comp
              ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hpos))
        have hprod0 : Filter.Tendsto (fun n : ℕ ↦ sigmoidProd ((n : ℝ) + 1) t (X g))
            Filter.atTop (nhds 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (tendsto_inv_atTop_zero.comp hden) (fun n ↦ (sigmoidProd_pos _ _ _).le) fun n ↦ by
              rw [sigmoidProd, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
              exact mul_le_of_le_one_right (sigmoidFactor_pos _ _ _).le
                (Finset.prod_le_one₀ (fun k _ ↦ (sigmoidFactor_pos _ _ _).le)
                  fun k _ ↦ sigmoidFactor_le_one _ _ _)
        simpa using tendsto_const_nhds.sub hprod0
      · simp only [Set.indicator_of_notMem hg, tendsto_const_nhds_iff]
  have hlim₂ : Filter.Tendsto
      (fun n : ℕ ↦ μ₂.real S₂ +
        ∫ h, S₂ᶜ.indicator (fun h ↦ 1 - sigmoidProd ((n : ℝ) + 1) t (Y h)) h ∂μ₂)
      Filter.atTop (nhds (μ₂.real S₂)) := by
    have hzero : Filter.Tendsto
        (fun n : ℕ ↦ ∫ h, S₂ᶜ.indicator (fun h ↦ 1 - sigmoidProd ((n : ℝ) + 1) t (Y h)) h ∂μ₂)
        Filter.atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∫ _ : ι₂ → ℝ, (0 : ℝ) ∂μ₂ := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ ((continuous_const.sub (hprod_cont₂ n)).aestronglyMeasurable).indicator
          hS₂_meas.compl)
        (integrable_const (1 : ℝ)) (fun n ↦ ae_of_all _ fun h ↦ ?_) (ae_of_all _ fun h ↦ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg
          (fun h _ ↦ sub_nonneg.mpr (sigmoidProd_le_one _ _ _)) h)]
        by_cases hh : h ∈ S₂ᶜ
        · rw [Set.indicator_of_mem hh]; linarith [sigmoidProd_pos ((n : ℝ) + 1) t (Y h)]
        · rw [Set.indicator_of_notMem hh]; exact zero_le_one
      · by_cases hh : h ∈ S₂ᶜ
        · simp only [Set.indicator_of_mem hh]
          have hlt : Finset.univ.sup' Finset.univ_nonempty (Y h) < t := not_le.mp hh
          have hfac1 (i : I) : Filter.Tendsto (fun n : ℕ ↦ sigmoidFactor ((n : ℝ) + 1) t (Y h i))
              Filter.atTop (nhds 1) := by
            have hpos : 0 < t - Y h i :=
              sub_pos.mpr ((Finset.le_sup' (Y h) (Finset.mem_univ i)).trans_lt hlt)
            have htop : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (t - Y h i))
                Filter.atTop Filter.atTop :=
              (tendsto_natCast_atTop_atTop.atTop_add
                (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const hpos
            have hlin : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (Y h i - t))
                Filter.atTop Filter.atBot :=
              (Filter.tendsto_neg_atTop_atBot.comp htop).congr fun n ↦ by
                dsimp [Function.comp_def]; ring
            simpa [sigmoidFactor] using
              ((tendsto_const_nhds (x := (1 : ℝ))).add
                (Real.tendsto_exp_atBot.comp hlin)).inv₀ (by norm_num)
          have hprod1 : Filter.Tendsto (fun n : ℕ ↦ sigmoidProd ((n : ℝ) + 1) t (Y h))
              Filter.atTop (nhds 1) := by
            simpa [sigmoidProd] using tendsto_finsetProd Finset.univ fun i _ ↦ hfac1 i
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hprod1
        · simp only [Set.indicator_of_notMem hh, tendsto_const_nhds_iff]
    simpa using tendsto_const_nhds.add hzero
  exact le_of_tendsto_of_tendsto hlim₁ hlim₂ (Filter.Eventually.of_forall hchain)

/-- Integrability of `(max (sup_i X_i) 0) ^ 2` for a finite centered Gaussian process
`X_i = ∑ a, C i a * x a` under standard i.i.d. Gaussians. -/
theorem integrable_max_sup'_zero_sq_pi_gaussianReal
    {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι] (C : I → ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦
        (max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, C i a * x a) 0) ^ 2)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  have hmem (i : I) : MemLp (fun x : ι → ℝ ↦ ∑ a : ι, C i a * x a) 2 μ :=
    memLp_finsetSum Finset.univ fun a _ ↦
      ((memLp_id_gaussianReal 2).const_mul (C i a)).comp_measurePreserving
        (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a)
  have hdom : MemLp (fun x : ι → ℝ ↦ ∑ i : I, ‖∑ a : ι, C i a * x a‖) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hmem i).norm
  have hcont : Continuous (fun x : ι → ℝ ↦
      (max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, C i a * x a) 0) ^ 2) :=
    ((Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop).max
      continuous_const).pow 2
  refine hdom.integrable_sq.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (le_max_right _ _)
    (max_le ?_ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) 2
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : I ↦ ∑ a : ι, C i a * x a)
  rw [hi₀]
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |∑ a : ι, C i a * x a|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀))

/-- **Slepian's Lemma (squared positive-part maximum, finite index set).** Under the same equal
variance and covariance comparison hypotheses as
`measureReal_sup'_gt_le_measureReal_sup'_ge_of_cov_ge_pi_gaussianReal`,
`𝔼[(max (sup_i X_i) 0)²] ≤ 𝔼[(max (sup_i Y_i) 0)²]`. -/
theorem integral_max_sup'_zero_sq_le_of_cov_ge_pi_gaussianReal
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hvar : ∀ i : I, ∑ a : ι₁, A i a ^ 2 = ∑ b : ι₂, B i b ^ 2)
    (hcov : ∀ i j : I, ∑ b : ι₂, B i b * B j b ≤ ∑ a : ι₁, A i a * A j a) :
    ∫ g, (max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι₁, A i a * g a) 0) ^ 2
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, (max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * h b) 0) ^ 2
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let f₁ : (ι₁ → ℝ) → ℝ := fun g ↦
    max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι₁, A i a * g a) 0
  let f₂ : (ι₂ → ℝ) → ℝ := fun h ↦
    max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * h b) 0
  have hf₁_cont : Continuous f₁ :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop).max continuous_const
  have hf₂_cont : Continuous f₂ :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop).max continuous_const
  have hsq_int (x : ℝ) : ∫ t in (0 : ℝ)..x, 2 * t = x ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 2)
      (f' := fun t ↦ 2 * t) (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
      ((continuous_const.mul continuous_id').intervalIntegrable 0 x)]
    ring
  have hg_int : ∀ t > 0, IntervalIntegrable (fun s : ℝ ↦ 2 * s) volume 0 t :=
    fun _ _ ↦ (continuous_const.mul continuous_id').intervalIntegrable _ _
  have hg_nn : ∀ᵐ s ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 ≤ 2 * s :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ mul_nonneg zero_le_two hs.le
  have hL₁ : ∫⁻ g, ENNReal.ofReal (f₁ g ^ 2) ∂μ₁ =
      ∫⁻ t in Set.Ioi (0 : ℝ), μ₁ {g | t < f₁ g} * ENNReal.ofReal (2 * t) := by
    rw [show (fun g ↦ ENNReal.ofReal (f₁ g ^ 2)) =
        fun g ↦ ENNReal.ofReal (∫ t in (0 : ℝ)..f₁ g, 2 * t) from
      funext fun g ↦ congrArg ENNReal.ofReal (hsq_int (f₁ g)).symm]
    exact lintegral_comp_eq_lintegral_meas_lt_mul μ₁ (ae_of_all _ fun _ ↦ le_max_right _ _)
      hf₁_cont.measurable.aemeasurable hg_int hg_nn
  have hL₂ : ∫⁻ h, ENNReal.ofReal (f₂ h ^ 2) ∂μ₂ =
      ∫⁻ t in Set.Ioi (0 : ℝ), μ₂ {h | t ≤ f₂ h} * ENNReal.ofReal (2 * t) := by
    rw [show (fun h ↦ ENNReal.ofReal (f₂ h ^ 2)) =
        fun h ↦ ENNReal.ofReal (∫ t in (0 : ℝ)..f₂ h, 2 * t) from
      funext fun h ↦ congrArg ENNReal.ofReal (hsq_int (f₂ h)).symm]
    exact lintegral_comp_eq_lintegral_meas_le_mul μ₂ (ae_of_all _ fun _ ↦ le_max_right _ _)
      hf₂_cont.measurable.aemeasurable hg_int hg_nn
  have hmono_t : ∫⁻ t in Set.Ioi (0 : ℝ), μ₁ {g | t < f₁ g} * ENNReal.ofReal (2 * t) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), μ₂ {h | t ≤ f₂ h} * ENNReal.ofReal (2 * t) := by
    refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)
    have hlt_eq : {g | t < f₁ g} =
        {g | t < Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι₁, A i a * g a} := by
      ext g; simp only [Set.mem_ofPred_eq, f₁, lt_max_iff]; exact or_iff_left (not_lt.mpr ht.le)
    have hle_eq : {h | t ≤ f₂ h} =
        {h | t ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * h b} := by
      ext h; simp only [Set.mem_ofPred_eq, f₂, le_max_iff]; exact or_iff_left (not_le.mpr ht)
    rw [hlt_eq, hle_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← ofReal_measureReal (μ := μ₁), ← ofReal_measureReal (μ := μ₂)]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_sup'_gt_le_measureReal_sup'_ge_of_cov_ge_pi_gaussianReal A B hvar hcov t)
  have hle_lint := (hL₁.symm ▸ hL₂.symm ▸ hmono_t)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_max_sup'_zero_sq_pi_gaussianReal A)
      (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_max_sup'_zero_sq_pi_gaussianReal B)
      (ae_of_all _ fun _ ↦ sq_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)] at hle_lint
  exact hle_lint

end Slepian

/-! ### 2. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma gaussianReal_zero_one_Iio_eq_Ioi :
    (gaussianReal 0 1) (Set.Iio 0) = (gaussianReal 0 1) (Set.Ioi 0) := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  nth_rw 2 [← hmap]; rw [Measure.map_apply measurable_neg measurableSet_Ioi]
  exact congrArg _ (by ext x; simp)

private lemma gaussianReal_zero_one_Ioi_zero : (gaussianReal 0 1).real (Set.Ioi 0) = 1 / 2 := by
  have hsymm : (gaussianReal 0 1).real (Set.Ioi 0) = (gaussianReal 0 1).real (Set.Iio 0) := by
    simp only [Measure.real, gaussianReal_zero_one_Iio_eq_Ioi]
  have hzero : (gaussianReal 0 1).real ({0} : Set ℝ) = 0 := by
    rw [Measure.real, gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0),
      ENNReal.toReal_zero]
  have hunion : Set.Iio (0 : ℝ) ∪ ({0} ∪ Set.Ioi 0) = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
      Set.mem_univ, iff_true]
    exact lt_trichotomy x 0
  have hdisj1 : Disjoint (Set.Iio (0 : ℝ)) ({0} ∪ Set.Ioi 0) :=
    Set.disjoint_left.mpr fun x hx h ↦
      by rcases h with rfl | hx'; exacts [(Set.mem_Iio.mp hx).false, lt_asymm hx hx']
  have hdisj2 : Disjoint ({0} : Set ℝ) (Set.Ioi 0) := Set.disjoint_left.mpr fun x hx hx' ↦ by
    rw [Set.mem_singleton_iff.mp hx] at hx'; exact (Set.mem_Ioi.mp hx').false
  have htot : (gaussianReal 0 1).real (Set.Iio 0) +
      ((gaussianReal 0 1).real ({0} : Set ℝ) + (gaussianReal 0 1).real (Set.Ioi 0)) = 1 := by
    rw [← measureReal_union hdisj2 measurableSet_Ioi,
      ← measureReal_union hdisj1 ((measurableSet_singleton (0 : ℝ)).union measurableSet_Ioi),
      hunion, probReal_univ]
  linarith

private lemma integral_max_zero_sq_gaussianReal :
    ∫ x : ℝ, (max x 0) ^ 2 ∂gaussianReal 0 1 = 1 / 2 := by
  have hcont : Continuous (fun x : ℝ ↦ (max x 0) ^ 2) := (continuous_id.max continuous_const).pow 2
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hneg_eq : ∫ x : ℝ, (max (-x) 0) ^ 2 ∂gaussianReal 0 1 =
      ∫ x : ℝ, (max x 0) ^ 2 ∂gaussianReal 0 1 := by
    have h := integral_map (μ := gaussianReal 0 1) measurable_neg.aemeasurable
      hcont.aestronglyMeasurable
    rw [hmap] at h; exact h.symm
  have hint : Integrable (fun x : ℝ ↦ (max x 0) ^ 2) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 2).integrable_sq).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        rcases le_total 0 x with hx | hx <;> simp [hx, sq_nonneg])
  have hneg_int : Integrable (fun x : ℝ ↦ (max (-x) 0) ^ 2) (gaussianReal 0 1) :=
    (MeasurePreserving.integrable_comp ⟨measurable_neg, hmap⟩ hcont.aestronglyMeasurable).mpr hint
  have h2 : 2 * ∫ x : ℝ, (max x 0) ^ 2 ∂gaussianReal 0 1 = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 := by
    calc 2 * ∫ x, (max x 0) ^ 2 ∂gaussianReal 0 1
        = ∫ x, ((max x 0) ^ 2 + (max (-x) 0) ^ 2) ∂gaussianReal 0 1 := by
          rw [integral_add hint hneg_int, hneg_eq]; ring
      _ = ∫ x, x ^ 2 ∂gaussianReal 0 1 := integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only
          rcases le_total 0 x with hx | hx
          · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
          · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring)
  have hsq := integral_sq_gaussianReal 0 1; norm_num at hsq; linarith

/-- **Non-vacuity and strict covariance-comparison witness on `Fin 2`.** On `I = Fin 2`, taking
`A 0 = A 1 = ![1, 0]` (`Cov = 1`) and `B 0 = ![1, 0], B 1 = ![0, 1]` (`Cov = 0`) gives equal
variances, strict covariance inequality, and strict inequality in both the Slepian tail bound at
`t = 0` (`1 / 2 < 3 / 4`) and the squared positive-part expectation (`1 / 2 < 𝔼[max(h₀, h₁, 0)²]`).
-/
theorem exists_slepian_fin_two_witness :
    ∃ (A B : Fin 2 → Fin 2 → ℝ),
      (∀ i : Fin 2, ∑ a : Fin 2, A i a ^ 2 = ∑ b : Fin 2, B i b ^ 2) ∧
      (∀ i j : Fin 2, ∑ b : Fin 2, B i b * B j b ≤ ∑ a : Fin 2, A i a * A j a) ∧
      (∑ b : Fin 2, B 0 b * B 1 b < ∑ a : Fin 2, A 0 a * A 1 a) ∧
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).real
          {g | 0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : Fin 2, A i a * g a} =
        1 / 2 ∧
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).real
          {h | 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : Fin 2, B i b * h b} =
        3 / 4 ∧
      ∫ g, (max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : Fin 2, A i a * g a) 0) ^ 2
          ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) = 1 / 2 ∧
      1 / 2 <
        ∫ h, (max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : Fin 2, B i b * h b) 0) ^ 2
          ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
  let A : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let B : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
  set μ := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have hsupA (g : Fin 2 → ℝ) :
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦ ∑ a : Fin 2, A i a * g a) = g 0 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp [A, Fin.sum_univ_two])
      (by convert Finset.le_sup' (fun i ↦ ∑ a, A i a * g a) (Finset.mem_univ 0) using 1
          simp [A, Fin.sum_univ_two])
  have hsupB (h : Fin 2 → ℝ) :
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦ ∑ b : Fin 2, B i b * h b) =
        max (h 0) (h 1) :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp [B, Fin.sum_univ_two])
      (max_le (by convert Finset.le_sup' (fun i ↦ ∑ b, B i b * h b) (Finset.mem_univ 0) using 1
                  simp [B, Fin.sum_univ_two])
              (by convert Finset.le_sup' (fun i ↦ ∑ b, B i b * h b) (Finset.mem_univ 1) using 1
                  simp [B, Fin.sum_univ_two]))
  have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0
  have hf_eq : ∫ g, (max (g 0) 0) ^ 2 ∂μ = 1 / 2 := by
    have hm := integral_map (μ := μ) (f := fun t : ℝ ↦ (max t 0) ^ 2)
      hmp.measurable.aemeasurable ((continuous_id.max continuous_const).pow 2).aestronglyMeasurable
    rw [hmp.map_eq] at hm
    simpa [Function.comp_apply] using hm.symm.trans integral_max_zero_sq_gaussianReal
  refine ⟨A, B, fun i ↦ by fin_cases i <;> simp [A, B, Fin.sum_univ_two],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A, B, Fin.sum_univ_two],
    by simp [A, B, Fin.sum_univ_two], ?_, ?_, by simp_rw [hsupA]; exact hf_eq, ?_⟩
  · simp_rw [hsupA]
    rw [show {g : Fin 2 → ℝ | 0 < g 0} = (fun g : Fin 2 → ℝ ↦ g 0) ⁻¹' Set.Ioi 0 from rfl,
      Measure.real, ← Measure.map_apply hmp.measurable measurableSet_Ioi, hmp.map_eq]
    exact gaussianReal_zero_one_Ioi_zero
  · simp_rw [hsupB]
    have hms : MeasurableSet {h : Fin 2 → ℝ | 0 ≤ max (h 0) (h 1)} :=
      measurableSet_le measurable_const ((measurable_pi_apply 0).max (measurable_pi_apply 1))
    have hIio : (gaussianReal 0 1).real (Set.Iio 0) = 1 / 2 := by
      rw [Measure.real, gaussianReal_zero_one_Iio_eq_Ioi]; exact gaussianReal_zero_one_Ioi_zero
    have hcomp_meas : μ.real {h : Fin 2 → ℝ | 0 ≤ max (h 0) (h 1)}ᶜ = 1 / 4 := by
      rw [show {h : Fin 2 → ℝ | 0 ≤ max (h 0) (h 1)}ᶜ =
          Set.univ.pi ![Set.Iio (0 : ℝ), Set.Iio (0 : ℝ)] by ext h; simp [Fin.forall_fin_two],
        Measure.real, Measure.pi_pi, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ENNReal.toReal_mul]
      change (gaussianReal 0 1).real (Set.Iio 0) * (gaussianReal 0 1).real (Set.Iio 0) = 1 / 4
      rw [hIio]; norm_num
    linarith [measureReal_add_measureReal_compl (μ := μ) hms, probReal_univ (μ := μ)]
  · simp_rw [hsupB]
    let f : (Fin 2 → ℝ) → ℝ := fun h ↦ (max (h 0) 0) ^ 2
    let g : (Fin 2 → ℝ) → ℝ := fun h ↦ (max (max (h 0) (h 1)) 0) ^ 2
    have hf_int : Integrable f μ := (integrable_max_sup'_zero_sq_pi_gaussianReal A).congr
      (ae_of_all _ fun h ↦ by dsimp [f]; rw [hsupA h])
    have hg_int : Integrable g μ := (integrable_max_sup'_zero_sq_pi_gaussianReal B).congr
      (ae_of_all _ fun h ↦ by dsimp [g]; rw [hsupB h])
    have hdiff_nn : ∀ h, 0 ≤ g h - f h := fun h ↦ sub_nonneg.mpr
      (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (le_max_left _ _)) 2)
    let S : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Iio (0 : ℝ), Set.Ioi (0 : ℝ)]
    have hS_sub : S ⊆ Function.support (fun h ↦ g h - f h) := fun h hh ↦ by
      simp only [S, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Iio, Set.mem_Ioi] at hh
      have hf0 : f h = 0 := by simp [f, max_eq_right hh.1.le]
      have hgpos : 0 < g h := by simp [g, max_eq_right (hh.1.trans hh.2).le,
        max_eq_left hh.2.le, sq_pos_of_pos hh.2]
      exact ne_of_gt (by linarith)
    have hIoi_pos : 0 < (gaussianReal 0 1) (Set.Ioi 0) := by
      rw [← ofReal_measureReal (μ := gaussianReal 0 1), gaussianReal_zero_one_Ioi_zero]; norm_num
    have hS_pos : 0 < μ S := by
      rw [Measure.pi_pi, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        gaussianReal_zero_one_Iio_eq_Ioi]; exact ENNReal.mul_pos hIoi_pos.ne' hIoi_pos.ne'
    have hdiff_pos : 0 < ∫ h, (g h - f h) ∂μ :=
      (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ hdiff_nn) (hg_int.sub hf_int)).mpr
        (hS_pos.trans_le (measure_mono hS_sub))
    rw [integral_sub hg_int hf_int] at hdiff_pos; change ∫ h, f h ∂μ = 1 / 2 at hf_eq; linarith

/-- **Singleton equality witness on `Fin 1`.** Taking `A = B = fun _ _ ↦ 1` on `I = Fin 1` and
`ι₁ = ι₂ = Fin 1` gives exact equality in both the Slepian tail bound at `t = 0` (`1 / 2 = 1 / 2`)
and the squared positive-part expectation (`1 / 2 = 1 / 2`). -/
theorem slepian_fin_one_eq_witness :
    let A : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let μ := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
    μ.real {g | 0 < Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : Fin 1, A i a * g a} =
        1 / 2 ∧
      μ.real {g | 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : Fin 1, A i a * g a} =
        1 / 2 ∧
      ∫ g, (max (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : Fin 1, A i a * g a) 0) ^ 2
          ∂μ = 1 / 2 := by
  intro A μ
  have hsup (g : Fin 1 → ℝ) :
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 1 ↦ ∑ a : Fin 1, A i a * g a) = g 0 := by
    simp [A]
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
  have hIoi : μ.real {g : Fin 1 → ℝ | 0 < g 0} = 1 / 2 := by
    rw [show {g : Fin 1 → ℝ | 0 < g 0} = (fun g : Fin 1 → ℝ ↦ g 0) ⁻¹' Set.Ioi 0 from rfl,
      Measure.real, ← Measure.map_apply hmp.measurable measurableSet_Ioi, hmp.map_eq]
    exact gaussianReal_zero_one_Ioi_zero
  have hIci : μ.real {g : Fin 1 → ℝ | 0 ≤ g 0} = 1 / 2 := by
    have hzero : (gaussianReal 0 1).real ({0} : Set ℝ) = 0 := by
      rw [Measure.real, gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0),
        ENNReal.toReal_zero]
    have hunion : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    have hdisj : Disjoint ({0} : Set ℝ) (Set.Ioi 0) := Set.disjoint_left.mpr fun x hx hx' ↦ by
      rw [Set.mem_singleton_iff.mp hx] at hx'; exact (Set.mem_Ioi.mp hx').false
    rw [show {g : Fin 1 → ℝ | 0 ≤ g 0} = (fun g : Fin 1 → ℝ ↦ g 0) ⁻¹' Set.Ici 0 from rfl,
      Measure.real, ← Measure.map_apply hmp.measurable measurableSet_Ici, hmp.map_eq]
    change (gaussianReal 0 1).real (Set.Ici 0) = 1 / 2
    rw [hunion, measureReal_union hdisj measurableSet_Ioi, hzero, zero_add,
      gaussianReal_zero_one_Ioi_zero]
  have hsq : ∫ g, (max (g 0) 0) ^ 2 ∂μ = 1 / 2 := by
    have hm := integral_map (μ := μ) (f := fun t : ℝ ↦ (max t 0) ^ 2)
      hmp.measurable.aemeasurable ((continuous_id.max continuous_const).pow 2).aestronglyMeasurable
    rw [hmp.map_eq] at hm
    simpa [Function.comp_apply] using hm.symm.trans integral_max_zero_sq_gaussianReal
  simp_rw [hsup]
  exact ⟨hIoi, hIci, hsq⟩

end Witnesses

end ProbabilityTheory
