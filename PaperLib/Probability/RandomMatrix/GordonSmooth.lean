module

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Smooth Approximation and Gaussian Interpolation for Gordon's Comparison Inequality

This module isolates the smooth min-max indicator `gordonSmoothMinMax`, its first- and
second-order coordinate derivatives, the multivariate Gaussian integration-by-parts identity,
and the smooth interpolation inequality `integral_gordonSmoothMinMax_le` used to prove
`ProbabilityTheory.measure_inf_sup_ge_le_of_gordon` in
`PaperLib.Probability.RandomMatrix.GordonComparison`.

## Main declarations

* `ProbabilityTheory.gordonSmoothStep`, `ProbabilityTheory.gordonSmoothMinMax`:
  smooth monotone approximation to the indicator `1_{inf_i sup_j Z_{ij} ≥ t}`.
* `ProbabilityTheory.gordonSmoothMinMax_nonneg`,
  `ProbabilityTheory.gordonSmoothMinMax_le_one`,
  `ProbabilityTheory.gordonSmoothMinMax_eq_one_of_le`,
  `ProbabilityTheory.gordonSmoothMinMax_eq_zero_of_le`,
  `ProbabilityTheory.continuous_gordonSmoothMinMax`:
  pointwise bounds, threshold behavior, and continuity.
* `ProbabilityTheory.integral_gordonSmoothMinMax_le`,
  `ProbabilityTheory.integral_gordonSmoothMinMax_step_le`:
  smooth Gaussian interpolation inequality under Gordon's covariance conditions for general `C²`
  nonincreasing `φ : ℝ → [0, 1]` and its specialization to `gordonSmoothStep`.

## References

* Mihailo Stojnic, *An RDT based approach to large deviations of Wishart and Wigner matrices
  spectral edges*, arXiv:2606.25501 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators NNReal Topology

namespace ProbabilityTheory

section GordonSmooth

private lemma abs_unit_comb_le {a b x y : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * x + b * y| ≤ |x| + |y| := by
  calc |a * x + b * y| ≤ |a| * |x| + |b| * |y| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ 1 * |x| + 1 * |y| := by gcongr
    _ = |x| + |y| := by ring

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hrest : Continuous fun x ↦ ∑ i ∈ s, f i x :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact ha'.add hrest

private lemma continuous_prod_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hrest : Continuous fun x ↦ ∏ i ∈ s, f i x :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hprod : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      funext x; rw [Finset.prod_insert ha]
    rw [hprod]
    exact ha'.mul hrest

private lemma integrable_abs_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr (integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

/-- Smooth decreasing step function transitioning from `1` on `(-∞, t - ε]` to `0` on
`[t, ∞)`. -/
def gordonSmoothStep (t ε u : ℝ) : ℝ :=
  1 - Real.smoothTransition ((u - (t - ε)) / ε)

/-- Definitional unfolding of `gordonSmoothStep`. -/
theorem gordonSmoothStep_def (t ε u : ℝ) :
    gordonSmoothStep t ε u = 1 - Real.smoothTransition ((u - (t - ε)) / ε) := by rfl

private lemma gordonSmoothStep_nonneg (t ε u : ℝ) : 0 ≤ gordonSmoothStep t ε u :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

private lemma gordonSmoothStep_le_one (t ε u : ℝ) : gordonSmoothStep t ε u ≤ 1 :=
  sub_le_self 1 (Real.smoothTransition.nonneg _)

private lemma gordonSmoothStep_eq_zero_of_le {t ε u : ℝ} (hε : 0 < ε) (hu : t ≤ u) :
    gordonSmoothStep t ε u = 0 := by
  rw [gordonSmoothStep, Real.smoothTransition.one_of_one_le ((one_le_div hε).mpr (by linarith)),
    sub_self]

private lemma gordonSmoothStep_eq_one_of_le {t ε u : ℝ} (hε : 0 < ε) (hu : u ≤ t - ε) :
    gordonSmoothStep t ε u = 1 := by
  rw [gordonSmoothStep, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), sub_zero]

private lemma hasDerivAt_gordonSmoothStep (t ε u : ℝ) :
    HasDerivAt (gordonSmoothStep t ε)
      (-(deriv Real.smoothTransition ((u - (t - ε)) / ε) * ε⁻¹)) u := by
  have haff : HasDerivAt (fun x ↦ (x - (t - ε)) / ε) (1 / ε) u :=
    ((hasDerivAt_id u).sub_const (t - ε)).div_const ε
  change HasDerivAt (fun x ↦ 1 - Real.smoothTransition ((x - (t - ε)) / ε)) _ u
  exact ((hasDerivAt_const u (1 : ℝ)).fun_sub haff.smoothTransition).congr_deriv
    (by simp only [zero_sub, one_div])

/-- Continuity of `gordonSmoothStep t ε`. -/
theorem continuous_gordonSmoothStep (t ε : ℝ) : Continuous (gordonSmoothStep t ε) :=
  continuous_const.sub (Real.smoothTransition.continuous.comp (by fun_prop))

private lemma continuous_deriv_gordonSmoothStep (t ε : ℝ) :
    Continuous (deriv (gordonSmoothStep t ε)) := by
  have hcont : Continuous (fun u : ℝ ↦
      -(deriv Real.smoothTransition ((u - (t - ε)) / ε) * ε⁻¹)) :=
    (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
      (by fun_prop)).mul_const ε⁻¹ |>.neg
  exact hcont.congr fun u ↦ (hasDerivAt_gordonSmoothStep t ε u).deriv.symm

private lemma deriv_gordonSmoothStep_nonpos {t ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    deriv (gordonSmoothStep t ε) u ≤ 0 := by
  rw [(hasDerivAt_gordonSmoothStep t ε u).deriv, neg_nonpos]
  exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (inv_nonneg.mpr hε.le)

private lemma hasDerivAt_deriv_gordonSmoothStep (t ε u : ℝ) :
    HasDerivAt (deriv (gordonSmoothStep t ε)) (deriv (deriv (gordonSmoothStep t ε)) u) u := by
  have hder : deriv (gordonSmoothStep t ε) = fun x ↦
      -(deriv Real.smoothTransition ((x - (t - ε)) / ε) * ε⁻¹) :=
    funext fun x ↦ (hasDerivAt_gordonSmoothStep t ε x).deriv
  have hdiff : Differentiable ℝ (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).differentiable_deriv_two
  have haff : HasDerivAt (fun x ↦ (x - (t - ε)) / ε) ε⁻¹ u := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id u).sub_const (t - ε)).div_const ε
  have hd : HasDerivAt (deriv (gordonSmoothStep t ε))
      (-(deriv (deriv Real.smoothTransition) ((u - (t - ε)) / ε) * ε⁻¹ * ε⁻¹)) u := by
    rw [hder]
    exact (((hdiff ((u - (t - ε)) / ε)).hasDerivAt.comp u haff).mul_const ε⁻¹).neg
  simpa only [hd.deriv] using hd

private lemma continuous_deriv_deriv_gordonSmoothStep (t ε : ℝ) :
    Continuous (deriv (deriv (gordonSmoothStep t ε))) := by
  have hc2 : Continuous (deriv (deriv Real.smoothTransition)) := by
    have hc : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hc.continuous_iteratedDeriv (m := 2) le_rfl
  refine ((((hc2.comp (by fun_prop : Continuous fun u : ℝ ↦ (u - (t - ε)) / ε)).mul_const
    ε⁻¹).mul_const ε⁻¹).neg).congr fun u ↦ ?_
  have hder : deriv (gordonSmoothStep t ε) = fun x ↦
      -(deriv Real.smoothTransition ((x - (t - ε)) / ε) * ε⁻¹) :=
    funext fun x ↦ (hasDerivAt_gordonSmoothStep t ε x).deriv
  have hdiff : Differentiable ℝ (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).differentiable_deriv_two
  have haff : HasDerivAt (fun x ↦ (x - (t - ε)) / ε) ε⁻¹ u := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id u).sub_const (t - ε)).div_const ε
  have hd : HasDerivAt (deriv (gordonSmoothStep t ε))
      (-(deriv (deriv Real.smoothTransition) ((u - (t - ε)) / ε) * ε⁻¹ * ε⁻¹)) u := by
    rw [hder]
    exact (((hdiff ((u - (t - ε)) / ε)).hasDerivAt.comp u haff).mul_const ε⁻¹).neg
  exact hd.deriv.symm

private lemma exists_bound_deriv_gordonSmoothStep (t ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |deriv (gordonSmoothStep t ε) u| ≤ C := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  refine ⟨L * |ε⁻¹|, mul_nonneg ((norm_nonneg _).trans (hL 0)) (abs_nonneg _), fun u ↦ ?_⟩
  rw [(hasDerivAt_gordonSmoothStep t ε u).deriv, abs_neg, abs_mul]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hL _) (abs_nonneg _)

private lemma exists_bound_deriv_deriv_gordonSmoothStep (t ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |deriv (deriv (gordonSmoothStep t ε)) u| ≤ C := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hder : deriv (gordonSmoothStep t ε) = fun u ↦
      -(deriv Real.smoothTransition ((u - (t - ε)) / ε) * ε⁻¹) :=
    funext fun u ↦ (hasDerivAt_gordonSmoothStep t ε u).deriv
  have hder2 (u : ℝ) : HasDerivAt (deriv (gordonSmoothStep t ε))
      (-(deriv (deriv Real.smoothTransition) ((u - (t - ε)) / ε) * ε⁻¹ * ε⁻¹)) u := by
    rw [hder]
    have hdiff : Differentiable ℝ (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 2)).differentiable_deriv_two
    have haff : HasDerivAt (fun x ↦ (x - (t - ε)) / ε) ε⁻¹ u := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id u).sub_const (t - ε)).div_const ε
    exact (((hdiff ((u - (t - ε)) / ε)).hasDerivAt.comp u haff).mul_const ε⁻¹).neg
  refine ⟨L * |ε⁻¹| * |ε⁻¹|, by positivity, fun u ↦ ?_⟩
  rw [(hder2 u).deriv, abs_neg, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (abs_nonneg _)
  simpa [Real.norm_eq_abs] using hL _

private def gordonRowProd {J : Type*} [Fintype J] (φ : ℝ → ℝ) (z : J → ℝ) : ℝ :=
  ∏ j : J, φ (z j)

private def gordonRowFail {J : Type*} [Fintype J] (φ : ℝ → ℝ) (z : J → ℝ) : ℝ :=
  1 - gordonRowProd φ z

/-- Smooth min-max indicator `∏ i, (1 - ∏ j, φ (z i j))` associated with a step function `φ`. -/
def gordonSmoothMinMax {I J : Type*} [Fintype I] [Fintype J] (φ : ℝ → ℝ) (z : I → J → ℝ) : ℝ :=
  ∏ i : I, gordonRowFail φ (z i)

/-- Definitional unfolding of `gordonSmoothMinMax`. -/
theorem gordonSmoothMinMax_def {I J : Type*} [Fintype I] [Fintype J]
    (φ : ℝ → ℝ) (z : I → J → ℝ) :
    gordonSmoothMinMax φ z = ∏ i : I, (1 - ∏ j : J, φ (z i j)) := by rfl

private def gordonD1 {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (φ φ' : ℝ → ℝ) (z : I → J → ℝ) (i : I) (j : J) : ℝ :=
  -(∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z i')) *
    (∏ j' ∈ Finset.univ.erase j, φ (z i j')) * φ' (z i j)

private def gordonD2 {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (φ φ' φ'' : ℝ → ℝ) (z : I → J → ℝ) (i l : I) (j k : J) : ℝ :=
  if _ : i = l then
    if _ : j = k then
      -(∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z i')) *
        (∏ j' ∈ Finset.univ.erase j, φ (z i j')) * φ'' (z i j)
    else
      -(∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z i')) *
        (∏ j' ∈ (Finset.univ.erase j).erase k, φ (z i j')) * φ' (z i j) * φ' (z i k)
  else
    (∏ i' ∈ (Finset.univ.erase i).erase l, gordonRowFail φ (z i')) *
      (∏ j' ∈ Finset.univ.erase j, φ (z i j')) * φ' (z i j) *
      (∏ k' ∈ Finset.univ.erase k, φ (z l k')) * φ' (z l k)

private lemma gordonRowFail_nonneg {J : Type*} [Fintype J] {φ : ℝ → ℝ}
    (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1) (z : J → ℝ) : 0 ≤ gordonRowFail φ z :=
  sub_nonneg.mpr (Finset.prod_le_one₀ (fun j _ ↦ hφ0 (z j)) (fun j _ ↦ hφ1 (z j)))

private lemma gordonRowFail_le_one {J : Type*} [Fintype J] {φ : ℝ → ℝ}
    (hφ0 : ∀ u, 0 ≤ φ u) (z : J → ℝ) : gordonRowFail φ z ≤ 1 :=
  sub_le_self 1 (Finset.prod_nonneg fun j _ ↦ hφ0 (z j))

/-- Nonnegativity of `gordonSmoothMinMax` when `0 ≤ φ ≤ 1`. -/
theorem gordonSmoothMinMax_nonneg {I J : Type*} [Fintype I] [Fintype J] {φ : ℝ → ℝ}
    (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1) (z : I → J → ℝ) :
    0 ≤ gordonSmoothMinMax φ z :=
  Finset.prod_nonneg fun i _ ↦ gordonRowFail_nonneg hφ0 hφ1 (z i)

/-- Upper bound `gordonSmoothMinMax φ z ≤ 1` when `0 ≤ φ ≤ 1`. -/
theorem gordonSmoothMinMax_le_one {I J : Type*} [Fintype I] [Fintype J] {φ : ℝ → ℝ}
    (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1) (z : I → J → ℝ) :
    gordonSmoothMinMax φ z ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ ↦ gordonRowFail_nonneg hφ0 hφ1 (z i))
    (fun i _ ↦ gordonRowFail_le_one hφ0 (z i))

/-- Nonnegativity of `gordonSmoothMinMax (gordonSmoothStep t ε) z`. -/
theorem gordonSmoothMinMax_step_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (t ε : ℝ) (z : I → J → ℝ) :
    0 ≤ gordonSmoothMinMax (gordonSmoothStep t ε) z :=
  gordonSmoothMinMax_nonneg (gordonSmoothStep_nonneg t ε) (gordonSmoothStep_le_one t ε) z

/-- Upper bound `gordonSmoothMinMax (gordonSmoothStep t ε) z ≤ 1`. -/
theorem gordonSmoothMinMax_step_le_one {I J : Type*} [Fintype I] [Fintype J]
    (t ε : ℝ) (z : I → J → ℝ) :
    gordonSmoothMinMax (gordonSmoothStep t ε) z ≤ 1 :=
  gordonSmoothMinMax_le_one (gordonSmoothStep_nonneg t ε) (gordonSmoothStep_le_one t ε) z

/-- When `t ≤ inf_i sup_j z i j`, the smooth indicator equals `1`. -/
theorem gordonSmoothMinMax_eq_one_of_le {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {t ε : ℝ} (hε : 0 < ε) {z : I → J → ℝ}
    (hz : t ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty (z i)) :
    gordonSmoothMinMax (gordonSmoothStep t ε) z = 1 := by
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hi : t ≤ Finset.univ.sup' Finset.univ_nonempty (z i) :=
    hz.trans (Finset.inf'_le _ (Finset.mem_univ i))
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (z i)
  rw [hj₀] at hi
  have hprod : gordonRowProd (gordonSmoothStep t ε) (z i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j₀) (gordonSmoothStep_eq_zero_of_le hε hi)
  simp [gordonRowFail, hprod]

/-- When `inf_i sup_j z i j ≤ t - ε`, the smooth indicator equals `0`. -/
theorem gordonSmoothMinMax_eq_zero_of_le {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {t ε : ℝ} (hε : 0 < ε) {z : I → J → ℝ}
    (hz : (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty (z i)) ≤ t - ε) :
    gordonSmoothMinMax (gordonSmoothStep t ε) z = 0 := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty (z i))
  rw [hi₀] at hz
  have hprod : gordonRowProd (gordonSmoothStep t ε) (z i₀) = 1 :=
    Finset.prod_eq_one fun j _ ↦ gordonSmoothStep_eq_one_of_le hε
      ((Finset.le_sup' (z i₀) (Finset.mem_univ j)).trans hz)
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [gordonRowFail, hprod])

/-- Continuity of `x ↦ gordonSmoothMinMax φ (z x)`. -/
theorem continuous_gordonSmoothMinMax {I J α : Type*} [Fintype I] [Fintype J]
    [TopologicalSpace α] {φ : ℝ → ℝ} (hφ : Continuous φ) {z : α → I → J → ℝ}
    (hz : ∀ i j, Continuous fun x ↦ z x i j) :
    Continuous fun x ↦ gordonSmoothMinMax φ (z x) :=
  continuous_prod_finset Finset.univ fun i _ ↦ continuous_const.sub
    (continuous_prod_finset Finset.univ fun j _ ↦ hφ.comp (hz i j))

private lemma continuous_gordonD1 {I J α : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    [TopologicalSpace α] {φ φ' : ℝ → ℝ} (hφ : Continuous φ) (hφ' : Continuous φ')
    {z : α → I → J → ℝ} (hz : ∀ i j, Continuous fun x ↦ z x i j) (i : I) (j : J) :
    Continuous fun x ↦ gordonD1 φ φ' (z x) i j :=
  ((Continuous.neg (continuous_prod_finset (Finset.univ.erase i) fun i' _ ↦
    continuous_const.sub (continuous_prod_finset Finset.univ fun j' _ ↦ hφ.comp (hz i' j')))).mul
      (continuous_prod_finset (Finset.univ.erase j) fun j' _ ↦ hφ.comp (hz i j'))).mul
        (hφ'.comp (hz i j))

private lemma continuous_gordonD2 {I J α : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    [TopologicalSpace α] {φ φ' φ'' : ℝ → ℝ} (hφ : Continuous φ) (hφ' : Continuous φ')
    (hφ'' : Continuous φ'') {z : α → I → J → ℝ} (hz : ∀ i j, Continuous fun x ↦ z x i j)
    (i l : I) (j k : J) :
    Continuous fun x ↦ gordonD2 φ φ' φ'' (z x) i l j k := by
  dsimp only [gordonD2]
  split_ifs
  · exact ((Continuous.neg (continuous_prod_finset (Finset.univ.erase i) fun i' _ ↦
      continuous_const.sub (continuous_prod_finset Finset.univ fun j' _ ↦
        hφ.comp (hz i' j')))).mul
        (continuous_prod_finset (Finset.univ.erase j) fun j' _ ↦ hφ.comp (hz i j'))).mul
          (hφ''.comp (hz i j))
  · exact (((Continuous.neg (continuous_prod_finset (Finset.univ.erase i) fun i' _ ↦
      continuous_const.sub (continuous_prod_finset Finset.univ fun j' _ ↦
        hφ.comp (hz i' j')))).mul
        (continuous_prod_finset ((Finset.univ.erase j).erase k) fun j' _ ↦
          hφ.comp (hz i j'))).mul (hφ'.comp (hz i j))).mul (hφ'.comp (hz i k))
  · exact ((((continuous_prod_finset ((Finset.univ.erase i).erase l) fun i' _ ↦
      continuous_const.sub (continuous_prod_finset Finset.univ fun j' _ ↦
        hφ.comp (hz i' j'))).mul
        (continuous_prod_finset (Finset.univ.erase j) fun j' _ ↦ hφ.comp (hz i j'))).mul
          (hφ'.comp (hz i j))).mul
            (continuous_prod_finset (Finset.univ.erase k) fun k' _ ↦ hφ.comp (hz l k'))).mul
              (hφ'.comp (hz l k))

private lemma abs_gordonD1_le {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {φ φ' : ℝ → ℝ} (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1)
    {C₁ : ℝ} (hC₁ : ∀ u, |φ' u| ≤ C₁) (z : I → J → ℝ) (i : I) (j : J) :
    |gordonD1 φ φ' z i j| ≤ C₁ := by
  have h1 : |-(∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z i'))| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (Finset.prod_nonneg fun i' _ ↦ gordonRowFail_nonneg hφ0 hφ1 _)]
    exact Finset.prod_le_one₀ (fun i' _ ↦ gordonRowFail_nonneg hφ0 hφ1 _)
      (fun i' _ ↦ gordonRowFail_le_one hφ0 _)
  have h2 : |∏ j' ∈ Finset.univ.erase j, φ (z i j')| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun j' _ ↦ hφ0 _)]
    exact Finset.prod_le_one₀ (fun j' _ ↦ hφ0 _) (fun j' _ ↦ hφ1 _)
  rw [gordonD1, abs_mul, abs_mul]
  have h12 : |-(∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z i'))| *
      |∏ j' ∈ Finset.univ.erase j, φ (z i j')| ≤ 1 :=
    (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  exact (mul_le_mul h12 (hC₁ (z i j)) (abs_nonneg _) zero_le_one).trans_eq (one_mul C₁)

private lemma abs_gordonD2_le {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {φ φ' φ'' : ℝ → ℝ} (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1)
    {C₁ C₂ : ℝ} (hC₁0 : 0 ≤ C₁) (hC₁ : ∀ u, |φ' u| ≤ C₁)
    (hC₂ : ∀ u, |φ'' u| ≤ C₂) (z : I → J → ℝ) (i l : I) (j k : J) :
    |gordonD2 φ φ' φ'' z i l j k| ≤ max C₂ (C₁ ^ 2) := by
  have hrow {s : Finset I} : |∏ i' ∈ s, gordonRowFail φ (z i')| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun i' _ ↦ gordonRowFail_nonneg hφ0 hφ1 _)]
    exact Finset.prod_le_one₀ (fun i' _ ↦ gordonRowFail_nonneg hφ0 hφ1 _)
      (fun i' _ ↦ gordonRowFail_le_one hφ0 _)
  have hcol {r : I} {s : Finset J} : |∏ j' ∈ s, φ (z r j')| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun j' _ ↦ hφ0 _)]
    exact Finset.prod_le_one₀ (fun j' _ ↦ hφ0 _) (fun j' _ ↦ hφ1 _)
  dsimp only [gordonD2]
  split_ifs
  · rw [abs_mul, abs_mul, abs_neg]
    have h12 : |∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z i')| *
        |∏ j' ∈ Finset.univ.erase j, φ (z i j')| ≤ 1 :=
      (mul_le_mul hrow hcol (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    exact ((mul_le_mul h12 (hC₂ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul C₂)).trans
      (le_max_left _ _)
  · rw [abs_mul, abs_mul, abs_mul, abs_neg]
    have h12 : |∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z i')| *
        |∏ j' ∈ (Finset.univ.erase j).erase k, φ (z i j')| ≤ 1 :=
      (mul_le_mul hrow hcol (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have h3 : |φ' (z i j)| * |φ' (z i k)| ≤ C₁ ^ 2 :=
      (mul_le_mul (hC₁ _) (hC₁ _) (abs_nonneg _) hC₁0).trans_eq (sq C₁).symm
    calc |∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z i')| *
          |∏ j' ∈ (Finset.univ.erase j).erase k, φ (z i j')| * |φ' (z i j)| * |φ' (z i k)|
        = (|∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z i')| *
            |∏ j' ∈ (Finset.univ.erase j).erase k, φ (z i j')|) *
            (|φ' (z i j)| * |φ' (z i k)|) := by ring
      _ ≤ 1 * C₁ ^ 2 := mul_le_mul h12 h3 (by positivity) zero_le_one
      _ = C₁ ^ 2 := one_mul _
      _ ≤ max C₂ (C₁ ^ 2) := le_max_right _ _
  · rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have h12 : |∏ i' ∈ (Finset.univ.erase i).erase l, gordonRowFail φ (z i')| *
        |∏ j' ∈ Finset.univ.erase j, φ (z i j')| *
        |∏ k' ∈ Finset.univ.erase k, φ (z l k')| ≤ 1 := by
      have h12a : |∏ i' ∈ (Finset.univ.erase i).erase l, gordonRowFail φ (z i')| *
          |∏ j' ∈ Finset.univ.erase j, φ (z i j')| ≤ 1 :=
        (mul_le_mul hrow hcol (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      exact (mul_le_mul h12a hcol (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have h3 : |φ' (z i j)| * |φ' (z l k)| ≤ C₁ ^ 2 :=
      (mul_le_mul (hC₁ _) (hC₁ _) (abs_nonneg _) hC₁0).trans_eq (sq C₁).symm
    calc |∏ i' ∈ (Finset.univ.erase i).erase l, gordonRowFail φ (z i')| *
          |∏ j' ∈ Finset.univ.erase j, φ (z i j')| * |φ' (z i j)| *
          |∏ k' ∈ Finset.univ.erase k, φ (z l k')| * |φ' (z l k)|
        = (|∏ i' ∈ (Finset.univ.erase i).erase l, gordonRowFail φ (z i')| *
            |∏ j' ∈ Finset.univ.erase j, φ (z i j')| *
            |∏ k' ∈ Finset.univ.erase k, φ (z l k')|) * (|φ' (z i j)| * |φ' (z l k)|) := by ring
      _ ≤ 1 * C₁ ^ 2 := mul_le_mul h12 h3 (by positivity) zero_le_one
      _ = C₁ ^ 2 := one_mul _
      _ ≤ max C₂ (C₁ ^ 2) := le_max_right _ _

private lemma gordonD2_diag {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (φ φ' φ'' : ℝ → ℝ) (z : I → J → ℝ) (i : I) (j : J) :
    gordonD2 φ φ' φ'' z i i j j =
      -(∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z i')) *
        (∏ j' ∈ Finset.univ.erase j, φ (z i j')) * φ'' (z i j) := by
  dsimp only [gordonD2]
  split_ifs <;> first | rfl | exact absurd rfl ‹_›

private lemma gordonD2_same_row {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (φ φ' φ'' : ℝ → ℝ) (z : I → J → ℝ) (i : I) {j k : J} (hjk : j ≠ k) :
    gordonD2 φ φ' φ'' z i i j k =
      -(∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z i')) *
        (∏ j' ∈ (Finset.univ.erase j).erase k, φ (z i j')) * φ' (z i j) * φ' (z i k) := by
  dsimp only [gordonD2]
  split_ifs <;> first | rfl | exact absurd rfl ‹_›

private lemma gordonD2_ne_row {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (φ φ' φ'' : ℝ → ℝ) (z : I → J → ℝ) {i l : I} (hil : i ≠ l) (j k : J) :
    gordonD2 φ φ' φ'' z i l j k =
      (∏ i' ∈ (Finset.univ.erase i).erase l, gordonRowFail φ (z i')) *
        (∏ j' ∈ Finset.univ.erase j, φ (z i j')) * φ' (z i j) *
        (∏ k' ∈ Finset.univ.erase k, φ (z l k')) * φ' (z l k) := by
  dsimp only [gordonD2]
  split_ifs <;> first | rfl | exact absurd ‹_› hil

private lemma hasDerivAt_gordonSmoothMinMax {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {φ φ' : ℝ → ℝ} (hφ : ∀ u, HasDerivAt φ (φ' u) u)
    {z : ℝ → I → J → ℝ} {z' : I → J → ℝ} {s : ℝ}
    (hz : ∀ i j, HasDerivAt (fun u ↦ z u i j) (z' i j) s) :
    HasDerivAt (fun u ↦ gordonSmoothMinMax φ (z u))
      (∑ i : I, ∑ j : J, gordonD1 φ φ' (z s) i j * z' i j) s := by
  have hrow (i : I) : HasDerivAt (fun u ↦ gordonRowFail φ (z u i))
      (-(∑ j : J, (∏ j' ∈ Finset.univ.erase j, φ (z s i j')) *
        (φ' (z s i j) * z' i j))) s := by
    have hprod : HasDerivAt (fun u ↦ gordonRowProd φ (z u i))
        (∑ j : J, (∏ j' ∈ Finset.univ.erase j, φ (z s i j')) *
          (φ' (z s i j) * z' i j)) s := by
      simpa only [gordonRowProd, Function.comp_def, smul_eq_mul] using
        HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset J)) fun j _ ↦
          (hφ (z s i j)).comp s (hz i j)
    exact ((hasDerivAt_const s 1).fun_sub hprod).congr_deriv (by ring)
  have hF : HasDerivAt (fun u ↦ gordonSmoothMinMax φ (z u))
      (∑ i : I, (∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z s i')) *
        (-(∑ j : J, (∏ j' ∈ Finset.univ.erase j, φ (z s i j')) *
          (φ' (z s i j) * z' i j)))) s := by
    simpa only [gordonSmoothMinMax, smul_eq_mul] using
      HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset I)) fun i _ ↦ hrow i
  refine hF.congr_deriv ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [gordonD1]; ring

private lemma hasDerivAt_gordonD1 {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {φ φ' φ'' : ℝ → ℝ} (hφ : ∀ u, HasDerivAt φ (φ' u) u)
    (hφ' : ∀ u, HasDerivAt φ' (φ'' u) u)
    {z : ℝ → I → J → ℝ} {z' : I → J → ℝ} {s : ℝ}
    (hz : ∀ i j, HasDerivAt (fun u ↦ z u i j) (z' i j) s) (i : I) (j : J) :
    HasDerivAt (fun u ↦ gordonD1 φ φ' (z u) i j)
      (∑ l : I, ∑ k : J, gordonD2 φ φ' φ'' (z s) i l j k * z' l k) s := by
  have hrow (i' : I) : HasDerivAt (fun u ↦ gordonRowFail φ (z u i'))
      (-(∑ k : J, (∏ k' ∈ Finset.univ.erase k, φ (z s i' k')) *
        (φ' (z s i' k) * z' i' k))) s := by
    have hprod : HasDerivAt (fun u ↦ gordonRowProd φ (z u i'))
        (∑ k : J, (∏ k' ∈ Finset.univ.erase k, φ (z s i' k')) *
          (φ' (z s i' k) * z' i' k)) s := by
      simpa only [gordonRowProd, Function.comp_def, smul_eq_mul] using
        HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset J)) fun k _ ↦
          (hφ (z s i' k)).comp s (hz i' k)
    exact ((hasDerivAt_const s 1).fun_sub hprod).congr_deriv (by ring)
  have hA : HasDerivAt (fun u ↦ -(∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z u i')))
      (∑ l ∈ Finset.univ.erase i,
        (∏ i' ∈ (Finset.univ.erase i).erase l, gordonRowFail φ (z s i')) *
          ∑ k : J, (∏ k' ∈ Finset.univ.erase k, φ (z s l k')) *
            (φ' (z s l k) * z' l k)) s := by
    have hpos : HasDerivAt (fun u ↦ ∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z u i'))
        (∑ l ∈ Finset.univ.erase i,
          (∏ i' ∈ (Finset.univ.erase i).erase l, gordonRowFail φ (z s i')) *
            (-(∑ k : J, (∏ k' ∈ Finset.univ.erase k, φ (z s l k')) *
              (φ' (z s l k) * z' l k)))) s := by
      simpa only [smul_eq_mul] using
        HasDerivAt.fun_finsetProd (u := Finset.univ.erase i) fun l _ ↦ hrow l
    refine hpos.fun_neg.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hB : HasDerivAt (fun u ↦ ∏ j' ∈ Finset.univ.erase j, φ (z u i j'))
      (∑ k ∈ Finset.univ.erase j,
        (∏ j' ∈ (Finset.univ.erase j).erase k, φ (z s i j')) *
          (φ' (z s i k) * z' i k)) s := by
    simpa only [Function.comp_def, smul_eq_mul] using
      HasDerivAt.fun_finsetProd (u := Finset.univ.erase j) fun k _ ↦
        (hφ (z s i k)).comp s (hz i k)
  have hC : HasDerivAt (fun u ↦ φ' (z u i j)) (φ'' (z s i j) * z' i j) s :=
    (hφ' (z s i j)).comp s (hz i j)
  have hprod : HasDerivAt (fun u ↦ gordonD1 φ φ' (z u) i j)
      (((∑ l ∈ Finset.univ.erase i,
          (∏ i' ∈ (Finset.univ.erase i).erase l, gordonRowFail φ (z s i')) *
            ∑ k : J, (∏ k' ∈ Finset.univ.erase k, φ (z s l k')) *
              (φ' (z s l k) * z' l k)) *
          (∏ j' ∈ Finset.univ.erase j, φ (z s i j')) +
        -(∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z s i')) *
          (∑ k ∈ Finset.univ.erase j,
            (∏ j' ∈ (Finset.univ.erase j).erase k, φ (z s i j')) *
              (φ' (z s i k) * z' i k))) * φ' (z s i j) +
        (-(∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z s i')) *
          (∏ j' ∈ Finset.univ.erase j, φ (z s i j'))) * (φ'' (z s i j) * z' i j)) s :=
    (hA.fun_mul hB).fun_mul hC
  refine hprod.congr_deriv ?_
  have hRHS : (∑ l : I, ∑ k : J, gordonD2 φ φ' φ'' (z s) i l j k * z' l k) =
      (∑ k : J, gordonD2 φ φ' φ'' (z s) i i j k * z' i k) +
        ∑ l ∈ Finset.univ.erase i, ∑ k : J, gordonD2 φ φ' φ'' (z s) i l j k * z' l k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrow_i : (∑ k : J, gordonD2 φ φ' φ'' (z s) i i j k * z' i k) =
      gordonD2 φ φ' φ'' (z s) i i j j * z' i j +
        ∑ k ∈ Finset.univ.erase j, gordonD2 φ φ' φ'' (z s) i i j k * z' i k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [hRHS, hrow_i]
  have hdiag : gordonD2 φ φ' φ'' (z s) i i j j * z' i j =
      (-(∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z s i')) *
        (∏ j' ∈ Finset.univ.erase j, φ (z s i j'))) * (φ'' (z s i j) * z' i j) := by
    rw [gordonD2_diag]; ring
  have hsame_row : (∑ k ∈ Finset.univ.erase j, gordonD2 φ φ' φ'' (z s) i i j k * z' i k) =
      (-(∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z s i')) *
        (∑ k ∈ Finset.univ.erase j,
          (∏ j' ∈ (Finset.univ.erase j).erase k, φ (z s i j')) *
            (φ' (z s i k) * z' i k))) * φ' (z s i j) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [gordonD2_same_row φ φ' φ'' (z s) i (Finset.ne_of_mem_erase hk).symm]
    ring
  have hdiff_row :
      (∑ l ∈ Finset.univ.erase i, ∑ k : J, gordonD2 φ φ' φ'' (z s) i l j k * z' l k) =
        (∑ l ∈ Finset.univ.erase i,
          (∏ i' ∈ (Finset.univ.erase i).erase l, gordonRowFail φ (z s i')) *
            ∑ k : J, (∏ k' ∈ Finset.univ.erase k, φ (z s l k')) *
              (φ' (z s l k) * z' l k)) *
          (∏ j' ∈ Finset.univ.erase j, φ (z s i j')) * φ' (z s i j) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hne : i ≠ l := (Finset.ne_of_mem_erase hl).symm
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [gordonD2_ne_row φ φ' φ'' (z s) hne j k]
    ring
  rw [hdiag, hsame_row, hdiff_row]
  ring

private lemma gordonD2_nonpos_of_same_row {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {φ φ' φ'' : ℝ → ℝ} (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1)
    (hφ' : ∀ u, φ' u ≤ 0) (z : I → J → ℝ) (i : I) {j k : J} (hjk : j ≠ k) :
    gordonD2 φ φ' φ'' z i i j k ≤ 0 := by
  rw [gordonD2_same_row φ φ' φ'' z i hjk]
  have h1' : 0 ≤ ∏ i' ∈ Finset.univ.erase i, gordonRowFail φ (z i') :=
    Finset.prod_nonneg fun i' _ ↦ gordonRowFail_nonneg hφ0 hφ1 _
  have h2' : 0 ≤ ∏ j' ∈ (Finset.univ.erase j).erase k, φ (z i j') :=
    Finset.prod_nonneg fun j' _ ↦ hφ0 _
  have h3' : 0 ≤ φ' (z i j) * φ' (z i k) := mul_nonneg_of_nonpos_of_nonpos (hφ' _) (hφ' _)
  rw [mul_assoc, neg_mul, neg_mul, neg_nonpos]
  exact mul_nonneg (mul_nonneg h1' h2') h3'

private lemma gordonD2_nonneg_of_ne_row {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {φ φ' φ'' : ℝ → ℝ} (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1)
    (hφ' : ∀ u, φ' u ≤ 0) (z : I → J → ℝ) {i l : I} (hil : i ≠ l) (j k : J) :
    0 ≤ gordonD2 φ φ' φ'' z i l j k := by
  rw [gordonD2_ne_row φ φ' φ'' z hil j k]
  have h1' : 0 ≤ ∏ i' ∈ (Finset.univ.erase i).erase l, gordonRowFail φ (z i') :=
    Finset.prod_nonneg fun i' _ ↦ gordonRowFail_nonneg hφ0 hφ1 _
  have h2' : 0 ≤ ∏ j' ∈ Finset.univ.erase j, φ (z i j') :=
    Finset.prod_nonneg fun j' _ ↦ hφ0 _
  have h3' : 0 ≤ ∏ k' ∈ Finset.univ.erase k, φ (z l k') :=
    Finset.prod_nonneg fun k' _ ↦ hφ0 _
  have h4' : 0 ≤ φ' (z i j) * φ' (z l k) := mul_nonneg_of_nonpos_of_nonpos (hφ' _) (hφ' _)
  have hnonneg : 0 ≤ (∏ i' ∈ (Finset.univ.erase i).erase l, gordonRowFail φ (z i')) *
      (∏ j' ∈ Finset.univ.erase j, φ (z i j')) *
      (∏ k' ∈ Finset.univ.erase k, φ (z l k')) * (φ' (z i j) * φ' (z l k)) := by positivity
  exact hnonneg.trans_eq (by ring)

private lemma integral_gordon_ibp_factor {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
    [DecidableEq I] [DecidableEq J]
    {φ φ' φ'' : ℝ → ℝ} (hφ : ∀ u, HasDerivAt φ (φ' u) u) (hφ' : ∀ u, HasDerivAt φ' (φ'' u) u)
    (hφ_cont : Continuous φ) (hφ'_cont : Continuous φ') (hφ''_cont : Continuous φ'')
    (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1)
    {C₁ C₂ : ℝ} (hC₁0 : 0 ≤ C₁) (hC₁ : ∀ u, |φ' u| ≤ C₁) (hC₂ : ∀ u, |φ'' u| ≤ C₂)
    (C : I → J → ι → ℝ) (y : I → J → ℝ) (s : ℝ) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → I → J → ℝ := fun g i j ↦ s * (∑ a : ι, C i j a * g a) + y i j
    ∫ g, (∑ i : I, ∑ j : J, ∑ a : ι, C i j a * (g a * gordonD1 φ φ' (Z g) i j)) ∂μ =
      ∫ g, s * ∑ i : I, ∑ l : I, ∑ j : J, ∑ k : J,
        gordonD2 φ φ' φ'' (Z g) i l j k * ∑ a : ι, C i j a * C l k a ∂μ := by
  classical
  intro μ Z
  have hZ_cont (i : I) (j : J) : Continuous (fun g : ι → ℝ ↦ Z g i j) := by dsimp [Z]; fun_prop
  have hD1_cont (i : I) (j : J) : Continuous (fun g : ι → ℝ ↦ gordonD1 φ φ' (Z g) i j) :=
    continuous_gordonD1 hφ_cont hφ'_cont hZ_cont i j
  have hD2_cont (i l : I) (j k : J) :
      Continuous (fun g : ι → ℝ ↦ gordonD2 φ φ' φ'' (Z g) i l j k) :=
    continuous_gordonD2 hφ_cont hφ'_cont hφ''_cont hZ_cont i l j k
  have hfib (i : I) (j : J) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ C i j a * (g a * gordonD1 φ φ' (Z g) i j)) μ :=
    (((integrable_abs_eval_pi_gaussianReal a).const_mul C₁).mono'
      ((continuous_apply a).mul (hD1_cont i j)).aestronglyMeasurable (ae_of_all _ fun g ↦ by
        dsimp only [Pi.mul_apply]
        rw [Real.norm_eq_abs, abs_mul, mul_comm C₁]
        exact mul_le_mul_of_nonneg_left (abs_gordonD1_le hφ0 hφ1 hC₁ _ _ _)
          (abs_nonneg _))).const_mul _
  have haux_cont (a : ι) (i : I) (j : J) :
      Continuous (fun g : ι → ℝ ↦
        s * ∑ l : I, ∑ k : J, gordonD2 φ φ' φ'' (Z g) i l j k * C l k a) :=
    continuous_const.mul (continuous_sum_finset Finset.univ fun l _ ↦
      continuous_sum_finset Finset.univ fun k _ ↦ (hD2_cont i l j k).mul continuous_const)
  have haux_int (a : ι) (i : I) (j : J) (c : ℝ) :
      Integrable (fun g : ι → ℝ ↦
        c * (s * ∑ l : I, ∑ k : J, gordonD2 φ φ' φ'' (Z g) i l j k * C l k a)) μ := by
    refine (integrable_const (|c| * (|s| * (max C₂ (C₁ ^ 2) *
        ∑ l : I, ∑ k : J, |C l k a|)))).mono'
      (continuous_const.mul (haux_cont a i j)).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left (by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_gordonD2_le hφ0 hφ1 hC₁0 hC₁ hC₂ _ _ _ _ _)
        (abs_nonneg _)) (abs_nonneg _)
  have hIBP (i : I) (j : J) (a : ι) :
      ∫ g, g a * gordonD1 φ φ' (Z g) i j ∂μ =
        ∫ g, s * ∑ l : I, ∑ k : J, gordonD2 φ φ' φ'' (Z g) i l j k * C l k a ∂μ := by
    refine integral_eval_mul_eq_integral_deriv_pi_gaussianReal a
      (M := C₁) (B := |s| * (max C₂ (C₁ ^ 2) * ∑ l : I, ∑ k : J, |C l k a|))
      (hD1_cont i j) (haux_cont a i j)
      (fun g ↦ abs_gordonD1_le hφ0 hφ1 hC₁ _ _ _) (fun g ↦ ?_) (fun g t ↦ ?_)
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_gordonD2_le hφ0 hφ1 hC₁0 hC₁ hC₂ _ _ _ _ _)
        (abs_nonneg _)
    · have hZ_der (l : I) (k : J) :
          HasDerivAt (fun u ↦ Z (Function.update g a u) l k) (s * C l k a) t := by
        have hdecomp (u : ℝ) : ∑ a' : ι, C l k a' * Function.update g a u a' =
            C l k a * u + ∑ a' ∈ Finset.univ.erase a, C l k a' * g a' := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
          exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
        have hsum : HasDerivAt (fun u ↦ ∑ a' : ι, C l k a' * Function.update g a u a')
            (C l k a) t := by
          simp_rw [hdecomp]
          simpa using ((hasDerivAt_id t).const_mul (C l k a)).add_const
            (∑ a' ∈ Finset.univ.erase a, C l k a' * g a')
        exact (hsum.const_mul s).add_const (y l k)
      have hd := hasDerivAt_gordonD1 hφ hφ' hZ_der i j
      refine hd.congr_deriv ?_
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ hfib i j a]
  calc ∑ i : I, ∫ g, ∑ j : J, ∑ a : ι, C i j a * (g a * gordonD1 φ φ' (Z g) i j) ∂μ
      = ∑ i : I, ∑ j : J, ∑ a : ι,
          ∫ g, C i j a * (s * ∑ l : I, ∑ k : J,
            gordonD2 φ φ' φ'' (Z g) i l j k * C l k a) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ hfib i j a]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun a _ ↦ hfib i j a]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_const_mul, hIBP i j a, ← integral_const_mul]
    _ = ∫ g, ∑ i : I, ∑ j : J, ∑ a : ι,
          C i j a * (s * ∑ l : I, ∑ k : J,
            gordonD2 φ φ' φ'' (Z g) i l j k * C l k a) ∂μ := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun a _ ↦ haux_int a i j (C i j a)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ haux_int a i j (C i j a)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact (integral_finsetSum Finset.univ fun a _ ↦ haux_int a i j (C i j a)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only
  have h1 : (∑ i : I, ∑ j : J, ∑ a : ι,
      C i j a * (s * ∑ l : I, ∑ k : J, gordonD2 φ φ' φ'' (Z g) i l j k * C l k a)) =
      ∑ i : I, ∑ l : I, ∑ j : J, ∑ k : J, ∑ a : ι,
        s * (gordonD2 φ φ' φ'' (Z g) i l j k * (C i j a * C l k a)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    trans ∑ j : J, ∑ l : I, ∑ k : J, ∑ a : ι,
        C i j a * (s * (gordonD2 φ φ' φ'' (Z g) i l j k * C l k a))
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- **Smooth Gaussian interpolation inequality for Gordon's theorem.** Under the Gordon
covariance conditions, `𝔼[gordonSmoothMinMax φ X] ≤ 𝔼[gordonSmoothMinMax φ Y]` for every `C²`
function `φ : ℝ → [0, 1]` with `φ' ≤ 0` and uniformly bounded first and second derivatives. -/
theorem integral_gordonSmoothMinMax_le
    {I J ι₁ ι₂ : Type*} [Fintype I] [Fintype J] [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j l, ∑ b : ι₂, B i j b * B i l b ≤ ∑ a : ι₁, A i j a * A i l a)
    (hdiff : ∀ i l j k, i ≠ l → ∑ a : ι₁, A i j a * A l k a ≤ ∑ b : ι₂, B i j b * B l k b)
    (φ : ℝ → ℝ) {φ' φ'' : ℝ → ℝ}
    (hφ : ∀ u, HasDerivAt φ (φ' u) u) (hφ' : ∀ u, HasDerivAt φ' (φ'' u) u)
    (hφ''_cont : Continuous φ'')
    (hφ0 : ∀ u, 0 ≤ φ u) (hφ1 : ∀ u, φ u ≤ 1) (hφ'0 : ∀ u, φ' u ≤ 0)
    {C₁ C₂ : ℝ} (hC₁ : ∀ u, |φ' u| ≤ C₁) (hC₂ : ∀ u, |φ'' u| ≤ C₂) :
    ∫ g, gordonSmoothMinMax φ (fun i j ↦ ∑ a : ι₁, A i j a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, gordonSmoothMinMax φ (fun i j ↦ ∑ b : ι₂, B i j b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : I → J → (ι₁ → ℝ) → ℝ := fun i j g ↦ ∑ a : ι₁, A i j a * g a
  let Y : I → J → (ι₂ → ℝ) → ℝ := fun i j h ↦ ∑ b : ι₂, B i j b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → J → ℝ :=
    fun θ p i j ↦ Real.cos θ * X i j p.1 + Real.sin θ * Y i j p.2
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun u ↦ (hφ u).continuousAt
  have hφ'_cont : Continuous φ' := continuous_iff_continuousAt.mpr fun u ↦ (hφ' u).continuousAt
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg (φ' 0)).trans (hC₁ 0)
  have hZ_cont (θ : ℝ) (i : I) (j : J) : Continuous (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ Z θ p i j) := by
    dsimp [Z, X, Y]; fun_prop
  have hF_cont (θ : ℝ) : Continuous (fun p ↦ gordonSmoothMinMax φ (Z θ p)) :=
    continuous_gordonSmoothMinMax hφ_cont (hZ_cont θ)
  have hF_int (θ : ℝ) : Integrable (fun p ↦ gordonSmoothMinMax φ (Z θ p)) (μ₁.prod μ₂) :=
    (integrable_const 1).mono' (hF_cont θ).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gordonSmoothMinMax_nonneg hφ0 hφ1 _)]
      exact gordonSmoothMinMax_le_one hφ0 hφ1 _)
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    ∑ i : I, ∑ j : J, gordonD1 φ φ' (Z θ p) i j * (-Real.sin θ * X i j p.1 + Real.cos θ * Y i j p.2)
  have hbound_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      ∑ i : I, ∑ j : J, C₁ * (|X i j p.1| + |Y i j p.2|)) (μ₁.prod μ₂) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      Integrable.const_mul
        (((integrable_abs_linear_pi_gaussianReal (A i j)).comp_fst (ν := μ₂)).add
          ((integrable_abs_linear_pi_gaussianReal (B i j)).comp_snd (μ := μ₁))) C₁
  have hF'_cont (θ : ℝ) : Continuous (F' θ) :=
    continuous_sum_finset Finset.univ fun i _ ↦ continuous_sum_finset Finset.univ fun j _ ↦
      (continuous_gordonD1 hφ_cont hφ'_cont (hZ_cont θ) i j).mul (by dsimp [X, Y]; fun_prop)
  let Φ : ℝ → ℝ := fun θ ↦ ∫ p, gordonSmoothMinMax φ (Z θ p) ∂(μ₁.prod μ₂)
  have hderiv_Φ (θ : ℝ) : HasDerivAt Φ (∫ p, F' θ p ∂(μ₁.prod μ₂)) θ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable)
      (hF_int θ) (hF'_cont θ).aestronglyMeasurable (ae_of_all _ fun p s _ ↦ ?_)
      hbound_int (ae_of_all _ fun p s _ ↦ hasDerivAt_gordonSmoothMinMax hφ fun i j ↦
        ((Real.hasDerivAt_cos s).mul_const (X i j p.1)).add
          ((Real.hasDerivAt_sin s).mul_const (Y i j p.2)))).2
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    rw [abs_mul]
    exact mul_le_mul (abs_gordonD1_le hφ0 hφ1 hC₁ _ _ _)
      (abs_unit_comb_le (by rw [abs_neg]; exact Real.abs_sin_le_one s) (Real.abs_cos_le_one s))
      (abs_nonneg _) hC₁0
  have hderiv_nonneg (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ deriv Φ θ := by
    rw [(hderiv_Φ θ).deriv]
    have hD2_cont (i l : I) (j k : J) :
        Continuous (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ gordonD2 φ φ' φ'' (Z θ p) i l j k) :=
      continuous_gordonD2 hφ_cont hφ'_cont hφ''_cont (hZ_cont θ) i l j k
    have hquad_int (d : I → I → J → J → ℝ) : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        Real.sin θ * Real.cos θ * ∑ i : I, ∑ l : I, ∑ j : J, ∑ k : J,
          gordonD2 φ φ' φ'' (Z θ p) i l j k * d i l j k) (μ₁.prod μ₂) := by
      refine (integrable_const (|Real.sin θ * Real.cos θ| * (max C₂ (C₁ ^ 2) *
          ∑ i : I, ∑ l : I, ∑ j : J, ∑ k : J, |d i l j k|))).mono'
        (continuous_const.mul (continuous_sum_finset Finset.univ fun i _ ↦
          continuous_sum_finset Finset.univ fun l _ ↦
            continuous_sum_finset Finset.univ fun j _ ↦
              continuous_sum_finset Finset.univ fun k _ ↦
                (hD2_cont i l j k).mul continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_gordonD2_le hφ0 hφ1 hC₁0 hC₁ hC₂ _ _ _ _ _)
        (abs_nonneg _)
    have hY_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ j : J, ∑ b : ι₂, B i j b * (p.2 b * gordonD1 φ φ' (Z θ p) i j)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ by
          have h1 : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ C₁ * |p.2 b|) (μ₁.prod μ₂) :=
            Integrable.const_mul
              ((integrable_abs_eval_pi_gaussianReal b).comp_snd (μ := μ₁)) C₁
          have h2 : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
              p.2 b * gordonD1 φ φ' (Z θ p) i j) (μ₁.prod μ₂) :=
            h1.mono' (((continuous_apply b).comp continuous_snd).mul
              (continuous_gordonD1 hφ_cont hφ'_cont (hZ_cont θ) i j)).aestronglyMeasurable
              (ae_of_all _ fun p ↦ by
                rw [Real.norm_eq_abs, abs_mul, mul_comm C₁]
                exact mul_le_mul_of_nonneg_left (abs_gordonD1_le hφ0 hφ1 hC₁ _ _ _)
                  (abs_nonneg _))
          exact h2.const_mul (B i j b)
    have hX_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ j : J, ∑ a : ι₁, A i j a * (p.1 a * gordonD1 φ φ' (Z θ p) i j)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun a _ ↦ by
          have h1 : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ C₁ * |p.1 a|) (μ₁.prod μ₂) :=
            Integrable.const_mul
              ((integrable_abs_eval_pi_gaussianReal a).comp_fst (ν := μ₂)) C₁
          have h2 : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
              p.1 a * gordonD1 φ φ' (Z θ p) i j) (μ₁.prod μ₂) :=
            h1.mono' (((continuous_apply a).comp continuous_fst).mul
              (continuous_gordonD1 hφ_cont hφ'_cont (hZ_cont θ) i j)).aestronglyMeasurable
              (ae_of_all _ fun p ↦ by
                rw [Real.norm_eq_abs, abs_mul, mul_comm C₁]
                exact mul_le_mul_of_nonneg_left (abs_gordonD1_le hφ0 hφ1 hC₁ _ _ _)
                  (abs_nonneg _))
          exact h2.const_mul (A i j a)
    have hF'_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : F' θ p =
        Real.cos θ * (∑ i : I, ∑ j : J, ∑ b : ι₂,
          B i j b * (p.2 b * gordonD1 φ φ' (Z θ p) i j)) -
        Real.sin θ * (∑ i : I, ∑ j : J, ∑ a : ι₁,
          A i j a * (p.1 a * gordonD1 φ φ' (Z θ p) i j)) := by
      dsimp only [F', X, Y]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mul_add, Finset.mul_sum]
      rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring)
        (Finset.sum_congr rfl fun a _ ↦ by ring)
    have hY_part : Real.cos θ * ∫ p, (∑ i : I, ∑ j : J, ∑ b : ι₂,
          B i j b * (p.2 b * gordonD1 φ φ' (Z θ p) i j)) ∂(μ₁.prod μ₂) =
        ∫ p, Real.sin θ * Real.cos θ * ∑ i : I, ∑ l : I, ∑ j : J, ∑ k : J,
          gordonD2 φ φ' φ'' (Z θ p) i l j k * ∑ b : ι₂, B i j b * B l k b ∂(μ₁.prod μ₂) := by
      rw [integral_prod _ hY_sum_int, ← integral_const_mul,
        integral_prod _ (hquad_int fun i l j k ↦ ∑ b : ι₂, B i j b * B l k b)]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
      dsimp only
      have hibp := integral_gordon_ibp_factor hφ hφ' hφ_cont hφ'_cont hφ''_cont hφ0 hφ1 hC₁0 hC₁
        hC₂ B (fun i j ↦ Real.cos θ * X i j g) (Real.sin θ)
      have hZeq (h : ι₂ → ℝ) :
          (fun i j ↦ Real.sin θ * (∑ b : ι₂, B i j b * h b) + Real.cos θ * X i j g) =
            Z θ (g, h) := by
        funext i j; simp [Z, Y, add_comm]
      simp_rw [hZeq] at hibp
      rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun h ↦ by ring)
    have hX_part : Real.sin θ * ∫ p, (∑ i : I, ∑ j : J, ∑ a : ι₁,
          A i j a * (p.1 a * gordonD1 φ φ' (Z θ p) i j)) ∂(μ₁.prod μ₂) =
        ∫ p, Real.sin θ * Real.cos θ * ∑ i : I, ∑ l : I, ∑ j : J, ∑ k : J,
          gordonD2 φ φ' φ'' (Z θ p) i l j k * ∑ a : ι₁, A i j a * A l k a ∂(μ₁.prod μ₂) := by
      rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul,
        integral_prod_symm _ (hquad_int fun i l j k ↦ ∑ a : ι₁, A i j a * A l k a)]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
      dsimp only
      have hibp := integral_gordon_ibp_factor hφ hφ' hφ_cont hφ'_cont hφ''_cont hφ0 hφ1 hC₁0 hC₁
        hC₂ A (fun i j ↦ Real.sin θ * Y i j h) (Real.cos θ)
      have hZeq (g : ι₁ → ℝ) :
          (fun i j ↦ Real.cos θ * (∑ a : ι₁, A i j a * g a) + Real.sin θ * Y i j h) =
            Z θ (g, h) := rfl
      simp_rw [hZeq] at hibp
      rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    simp_rw [hF'_eq]
    rw [integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _),
      integral_const_mul, integral_const_mul, hY_part, hX_part,
      ← integral_sub (hquad_int fun i l j k ↦ ∑ b : ι₂, B i j b * B l k b)
        (hquad_int fun i l j k ↦ ∑ a : ι₁, A i j a * A l k a)]
    refine integral_nonneg fun p ↦ ?_
    change 0 ≤ _ - _
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    refine mul_nonneg (mul_nonneg hsin hcos) (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [← mul_sub]
    by_cases hil : i = l
    · subst hil
      by_cases hjk : j = k
      · subst hjk
        have hdiag' : ∑ b : ι₂, B i j b * B i j b = ∑ a : ι₁, A i j a * A i j a := by
          simpa only [sq] using (hdiag i j).symm
        rw [hdiag', sub_self, mul_zero]
      · exact mul_nonneg_of_nonpos_of_nonpos
          (gordonD2_nonpos_of_same_row hφ0 hφ1 hφ'0 (Z θ p) i hjk)
          (sub_nonpos.mpr (hsame i j k))
    · exact mul_nonneg (gordonD2_nonneg_of_ne_row hφ0 hφ1 hφ'0 (Z θ p) hil j k)
        (sub_nonneg.mpr (hdiff i l j k hil))
  have hmono : MonotoneOn Φ (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_Φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_Φ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ hderiv_nonneg θ (interior_subset hθ))
  have h0le := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hΦ0 : Φ 0 = ∫ g, gordonSmoothMinMax φ (fun i j ↦ X i j g) ∂μ₁ := by
    dsimp only [Φ, Z]
    simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z] using hF_int 0)]
    simp [integral_const]
  have hΦpi : Φ (Real.pi / 2) = ∫ h, gordonSmoothMinMax φ (fun i j ↦ Y i j h) ∂μ₂ := by
    dsimp only [Φ, Z]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z] using hF_int (Real.pi / 2))]
    simp [integral_const]
  rwa [hΦ0, hΦpi] at h0le

/-- Specialization of `integral_gordonSmoothMinMax_le` to `gordonSmoothStep t ε`. -/
theorem integral_gordonSmoothMinMax_step_le
    {I J ι₁ ι₂ : Type*} [Fintype I] [Fintype J] [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j l, ∑ b : ι₂, B i j b * B i l b ≤ ∑ a : ι₁, A i j a * A i l a)
    (hdiff : ∀ i l j k, i ≠ l → ∑ a : ι₁, A i j a * A l k a ≤ ∑ b : ι₂, B i j b * B l k b)
    {t ε : ℝ} (hε : 0 < ε) :
    ∫ g, gordonSmoothMinMax (gordonSmoothStep t ε) (fun i j ↦ ∑ a : ι₁, A i j a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, gordonSmoothMinMax (gordonSmoothStep t ε) (fun i j ↦ ∑ b : ι₂, B i j b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  have hφ : ∀ u, HasDerivAt (gordonSmoothStep t ε) (deriv (gordonSmoothStep t ε) u) u := fun u ↦ by
    have hd := hasDerivAt_gordonSmoothStep t ε u
    simpa only [hd.deriv] using hd
  obtain ⟨_, _, hC₁⟩ := exists_bound_deriv_gordonSmoothStep t ε
  obtain ⟨_, _, hC₂⟩ := exists_bound_deriv_deriv_gordonSmoothStep t ε
  exact integral_gordonSmoothMinMax_le A B hdiag hsame hdiff (gordonSmoothStep t ε) hφ
    (hasDerivAt_deriv_gordonSmoothStep t ε) (continuous_deriv_deriv_gordonSmoothStep t ε)
    (gordonSmoothStep_nonneg t ε) (gordonSmoothStep_le_one t ε) (deriv_gordonSmoothStep_nonpos hε)
    hC₁ hC₂

end GordonSmooth

end ProbabilityTheory
