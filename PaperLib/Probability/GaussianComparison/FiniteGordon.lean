module

public import PaperLib.Probability.GaussianComparison.SmoothIndicator
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Finite-Index Gordon Min-Max Comparison and Slepian's Inequality

This module establishes Gordon's finite-index Gaussian min-max comparison theorem for
probability tails and expectations via trigonometric covariance interpolation and multivariate
Gaussian integration by parts on `PaperLib.Probability.GaussianComparison.SmoothIndicator`, and
specializes it to Slepian's comparison inequality (`|I| = 1`).

## Main declarations

* `ProbabilityTheory.gordon_minmax_measureReal_ge_le`,
  `ProbabilityTheory.gordon_minmax_measureReal_lt_le`,
  `ProbabilityTheory.gordon_minmax_measureReal_le_le`,
  `ProbabilityTheory.gordon_minmax_integral_le`: finite-index Gordon min-max comparison for
  upper tails, strict/closed lower tails, and expectations of linearly parametrized Gaussian arrays.
* `ProbabilityTheory.slepian_sup'_measureReal_ge_le`,
  `ProbabilityTheory.slepian_sup'_measureReal_lt_le`,
  `ProbabilityTheory.slepian_sup'_measureReal_le_le`,
  `ProbabilityTheory.slepian_sup'_integral_le`: specialization to Slepian's inequality.

## References

* Mihailo Stojnic, *Exact objectives of random linear programs and mean widths of random
  polyhedrons*, arXiv:2403.03637 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ContDiff NNReal Topology

namespace ProbabilityTheory

/-! ### Finite-index Gordon min-max comparison -/

section FiniteGordon

private lemma integrable_abs_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private lemma abs_unit_comb_le {a b x y : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * x + b * y| ≤ |x| + |y| := by
  calc |a * x + b * y| ≤ |a| * |x| + |b| * |y| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ 1 * |x| + 1 * |y| := by gcongr
    _ = |x| + |y| := by ring

private lemma integrable_sum_eval_mul_partial
    {I J ι : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω] {μ : Measure Ω}
    (Z : Ω → I → J → ℝ) (hZ : Continuous Z) (proj : ι → Ω → ℝ)
    (hproj_cont : ∀ a, Continuous (proj a)) (hproj_int : ∀ a, Integrable (fun p ↦ |proj a p|) μ)
    (C : I → J → ι → ℝ) {η : ℝ} (hη : 0 < η) (c : ℝ) :
    Integrable (fun p : Ω ↦ ∑ i : I, ∑ j : J, ∑ a : ι,
      C i j a * (proj a p * gordonSmoothIndicatorPartial η c i j (Z p))) μ := by
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ ?_
  have hp : Continuous (fun p ↦ gordonSmoothIndicatorPartial η c i j (Z p)) :=
    (continuous_gordonSmoothIndicatorPartial η c i j).comp hZ
  refine (((hproj_int a).const_mul (2 * η⁻¹)).mono'
    ((hproj_cont a).mul hp).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)).const_mul _
  dsimp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_mul, mul_comm (2 * η⁻¹)]
  exact mul_le_mul_of_nonneg_left (abs_gordonSmoothIndicatorPartial_le hη c i j (Z p))
    (abs_nonneg _)

private lemma integral_gordonSmoothIndicator_ibp_factor
    {I J ι : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype ι]
    (C : I → J → ι → ℝ) (y : I → J → ℝ) (s : ℝ) {η : ℝ} (hη : 0 < η) (c : ℝ) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → I → J → ℝ := fun g i j ↦ s * (∑ a : ι, C i j a * g a) + y i j
    ∫ g, (∑ i : I, ∑ j : J, ∑ a : ι,
        C i j a * (g a * gordonSmoothIndicatorPartial η c i j (Z g))) ∂μ =
      ∫ g, s * ∑ i : I, ∑ j : J, ∑ l : I, ∑ k : J,
        (∑ a : ι, C i j a * C l k a) *
          gordonSmoothIndicatorPartial2 η c i j l k (Z g) ∂μ := by
  classical
  intro μ Z
  have hZ_cont : Continuous Z := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (continuous_apply a))).add continuous_const
  have hp_cont (i : I) (j : J) :
      Continuous (fun g ↦ gordonSmoothIndicatorPartial η c i j (Z g)) :=
    (continuous_gordonSmoothIndicatorPartial η c i j).comp hZ_cont
  have hp2_cont (i : I) (j : J) (l : I) (k : J) :
      Continuous (fun g ↦ gordonSmoothIndicatorPartial2 η c i j l k (Z g)) :=
    (continuous_gordonSmoothIndicatorPartial2 η c i j l k).comp hZ_cont
  have hp2_int (i : I) (j : J) (l : I) (k : J) :
      Integrable (fun g ↦ gordonSmoothIndicatorPartial2 η c i j l k (Z g)) μ :=
    (integrable_const (6 * η⁻¹ ^ 2)).mono' (hp2_cont i j l k).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs]; exact abs_gordonSmoothIndicatorPartial2_le hη c i j l k (Z g))
  have hfib (i : I) (j : J) (a : ι) :
      Integrable (fun g ↦ C i j a * (g a * gordonSmoothIndicatorPartial η c i j (Z g))) μ := by
    refine (((integrable_abs_eval_pi_gaussianReal a).const_mul (2 * η⁻¹)).mono'
      ((continuous_apply a).mul (hp_cont i j)).aestronglyMeasurable
      (ae_of_all _ fun g ↦ ?_)).const_mul _
    dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul, mul_comm (2 * η⁻¹)]
    exact mul_le_mul_of_nonneg_left (abs_gordonSmoothIndicatorPartial_le hη c i j (Z g))
      (abs_nonneg _)
  have hIBP (i : I) (j : J) (a : ι) :
      ∫ g, g a * gordonSmoothIndicatorPartial η c i j (Z g) ∂μ =
        ∫ g, ∑ l : I, ∑ k : J, s * C l k a *
          gordonSmoothIndicatorPartial2 η c i j l k (Z g) ∂μ := by
    refine TauCeti.Probability.integral_eval_mul_eq_integral_deriv_pi_gaussianReal a
      (M := 2 * η⁻¹) (B := ∑ l : I, ∑ k : J, |s * C l k a| * (6 * η⁻¹ ^ 2))
      (hp_cont i j) (continuous_finsetSum _ fun l _ ↦
        continuous_finsetSum _ fun k _ ↦ continuous_const.mul (hp2_cont i j l k))
      (fun g ↦ abs_gordonSmoothIndicatorPartial_le hη c i j (Z g))
      (fun g ↦ (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun l _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            (abs_gordonSmoothIndicatorPartial2_le hη c i j l k (Z g)) (abs_nonneg _))
      fun g t ↦ ?_
    have hZ_der (l : I) (k : J) :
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
    refine (hasDerivAt_gordonSmoothIndicatorPartial_comp η c i j hZ_der).congr_deriv ?_
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs_int (i : I) (j : J) (l : I) (k : J) :
      Integrable (fun g ↦ (∑ a : ι, C i j a * C l k a) *
        gordonSmoothIndicatorPartial2 η c i j l k (Z g)) μ :=
    (hp2_int i j l k).const_mul _
  rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun a _ ↦ hfib i j a,
    integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ hrhs_int i j l k,
    Finset.mul_sum]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun a _ ↦ hfib _ j a]
  have h1 (i : I) (j : J) :
      ∫ g, ∑ a : ι, C i j a * (g a * gordonSmoothIndicatorPartial η c i j (Z g)) ∂μ =
      ∑ l : I, ∑ k : J, s * (∑ a : ι, C i j a * C l k a) *
        ∫ g, gordonSmoothIndicatorPartial2 η c i j l k (Z g) ∂μ := by
    rw [integral_finsetSum Finset.univ fun a _ ↦ hfib i j a]
    calc _ = ∑ a : ι, ∑ l : I, ∑ k : J, (s * (C i j a * C l k a)) *
            ∫ g, gordonSmoothIndicatorPartial2 η c i j l k (Z g) ∂μ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [integral_const_mul, hIBP i j a, integral_finsetSum Finset.univ fun l _ ↦
            integrable_finsetSum Finset.univ fun k _ ↦ (hp2_int i j l k).const_mul _,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun k _ ↦ (hp2_int i j l k).const_mul _,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [integral_const_mul]; ring
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_mul, Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hrhs_int i j l k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ hrhs_int i j l k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦ hrhs_int i j l k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [integral_const_mul]; ring

/-- Smooth finite-index Gordon comparison for `gordonSmoothIndicator`. -/
theorem integral_gordonSmoothIndicator_le
    {I J ι₁ ι₂ : Type*} [Fintype I] [Fintype J] [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (ψ : I → J → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j k, ∑ a : ι₁, A i j a * A i k a ≤ ∑ b : ι₂, B i j b * B i k b)
    (hdiff : ∀ i l, i ≠ l → ∀ j k,
      ∑ a : ι₁, A i j a * A l k a ≥ ∑ b : ι₂, B i j b * B l k b)
    {η : ℝ} (hη : 0 < η) (c : ℝ) :
    ∫ h, gordonSmoothIndicator η c (fun i j ↦ (∑ b : ι₂, B i j b * h b) + ψ i j)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, gordonSmoothIndicator η c (fun i j ↦ (∑ a : ι₁, A i j a * g a) + ψ i j)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : I → J → (ι₁ → ℝ) → ℝ := fun i j g ↦ ∑ a : ι₁, A i j a * g a
  let Y : I → J → (ι₂ → ℝ) → ℝ := fun i j h ↦ ∑ b : ι₂, B i j b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → J → ℝ :=
    fun θ p i j ↦ Real.cos θ * X i j p.1 + Real.sin θ * Y i j p.2 + ψ i j
  let φ : ℝ → ℝ := fun θ ↦ ∫ p, gordonSmoothIndicator η c (Z θ p) ∂(μ₁.prod μ₂)
  have hZ_cont (θ : ℝ) : Continuous (Z θ) := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    dsimp [Z, X, Y]; fun_prop
  have hF_cont (θ : ℝ) : Continuous (fun p ↦ gordonSmoothIndicator η c (Z θ p)) :=
    (continuous_gordonSmoothIndicator η c).comp (hZ_cont θ)
  have hF_int (θ : ℝ) : Integrable (fun p ↦ gordonSmoothIndicator η c (Z θ p)) (μ₁.prod μ₂) :=
    (integrable_const (1 : ℝ)).mono' (hF_cont θ).aestronglyMeasurable (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gordonSmoothIndicator_nonneg _ _ _)]
      exact gordonSmoothIndicator_le_one _ _ _)
  have hbound_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      (2 * η⁻¹) * ∑ i : I, ∑ j : J, (|X i j p.1| + |Y i j p.2|)) (μ₁.prod μ₂) :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        ((integrable_abs_linear_pi_gaussianReal (A i j)).comp_fst (ν := μ₂)).add
          ((integrable_abs_linear_pi_gaussianReal (B i j)).comp_snd (μ := μ₁))).const_mul _
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    ∑ i : I, ∑ j : J, gordonSmoothIndicatorPartial η c i j (Z θ p) *
      (-Real.sin θ * X i j p.1 + Real.cos θ * Y i j p.2)
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ p, F' θ p ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous (F' θ) :=
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        ((continuous_gordonSmoothIndicatorPartial η c i j).comp (hZ_cont θ)).mul
          (by dsimp [X, Y]; fun_prop)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
      (hF_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ ↦ ?_) hbound_int
      (ae_of_all _ fun p t _ ↦ hasDerivAt_gordonSmoothIndicator_comp η c fun i j ↦
        (((Real.hasDerivAt_cos t).mul_const (X i j p.1)).add
          ((Real.hasDerivAt_sin t).mul_const (Y i j p.2))).add_const (ψ i j))).2
    rw [Real.norm_eq_abs, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul (abs_gordonSmoothIndicatorPartial_le hη c i j (Z t p))
      (abs_unit_comb_le (by rw [abs_neg]; exact Real.abs_sin_le_one t) (Real.abs_cos_le_one t))
      (abs_nonneg _) (by positivity)
  have hderiv_nonpos (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : deriv φ θ ≤ 0 := by
    rw [(hderiv_φ θ).deriv]
    have hp2_int (d : I → J → I → J → ℝ) :
        Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
          Real.sin θ * Real.cos θ * ∑ i : I, ∑ j : J, ∑ l : I, ∑ k : J,
            d i j l k * gordonSmoothIndicatorPartial2 η c i j l k (Z θ p)) (μ₁.prod μ₂) := by
      refine (integrable_const (|Real.sin θ * Real.cos θ| *
          ∑ i : I, ∑ j : J, ∑ l : I, ∑ k : J, |d i j l k| * (6 * η⁻¹ ^ 2))).mono'
        (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
          continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun l _ ↦
            continuous_finsetSum _ fun k _ ↦ continuous_const.mul
              ((continuous_gordonSmoothIndicatorPartial2 η c i j l k).comp
                (hZ_cont θ)))).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum
        fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun l _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun k _ ↦ ?_)
        (abs_nonneg _)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (abs_gordonSmoothIndicatorPartial2_le hη c i j l k (Z θ p)) (abs_nonneg _)
    have hY_sum_int := integrable_sum_eval_mul_partial (Z θ) (hZ_cont θ) (fun b p ↦ p.2 b)
      (fun b ↦ (continuous_apply b).comp continuous_snd)
      (fun b ↦ (integrable_abs_eval_pi_gaussianReal b).comp_snd (μ := μ₁)) B hη c
    have hX_sum_int := integrable_sum_eval_mul_partial (Z θ) (hZ_cont θ) (fun a p ↦ p.1 a)
      (fun a ↦ (continuous_apply a).comp continuous_fst)
      (fun a ↦ (integrable_abs_eval_pi_gaussianReal a).comp_fst (ν := μ₂)) A hη c
    have hF'_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : F' θ p =
        (Real.cos θ * ∑ i : I, ∑ j : J, ∑ b : ι₂,
          B i j b * (p.2 b * gordonSmoothIndicatorPartial η c i j (Z θ p))) -
        Real.sin θ * ∑ i : I, ∑ j : J, ∑ a : ι₁,
          A i j a * (p.1 a * gordonSmoothIndicatorPartial η c i j (Z θ p)) := by
      dsimp only [F', X, Y]; simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [mul_add, Finset.mul_sum]
      rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring)
        (Finset.sum_congr rfl fun a _ ↦ by ring)
    have hY_part : Real.cos θ * ∫ p, ∑ i : I, ∑ j : J, ∑ b : ι₂,
          B i j b * (p.2 b * gordonSmoothIndicatorPartial η c i j (Z θ p)) ∂(μ₁.prod μ₂) =
        ∫ p, Real.sin θ * Real.cos θ * ∑ i : I, ∑ j : J, ∑ l : I, ∑ k : J,
          (∑ b : ι₂, B i j b * B l k b) *
            gordonSmoothIndicatorPartial2 η c i j l k (Z θ p) ∂(μ₁.prod μ₂) := by
      rw [integral_prod _ hY_sum_int, ← integral_const_mul,
        integral_prod _ (hp2_int fun i j l k ↦ ∑ b : ι₂, B i j b * B l k b)]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
      have hibp := integral_gordonSmoothIndicator_ibp_factor B
        (fun i j ↦ Real.cos θ * X i j g + ψ i j) (Real.sin θ) hη c
      have hZeq (h : ι₂ → ℝ) : (fun i j ↦ Real.sin θ * (∑ b : ι₂, B i j b * h b) +
          (Real.cos θ * X i j g + ψ i j)) = Z θ (g, h) := by funext i j; simp [Z, Y]; ring
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun h ↦ by ring)
    have hX_part : Real.sin θ * ∫ p, ∑ i : I, ∑ j : J, ∑ a : ι₁,
          A i j a * (p.1 a * gordonSmoothIndicatorPartial η c i j (Z θ p)) ∂(μ₁.prod μ₂) =
        ∫ p, Real.sin θ * Real.cos θ * ∑ i : I, ∑ j : J, ∑ l : I, ∑ k : J,
          (∑ a : ι₁, A i j a * A l k a) *
            gordonSmoothIndicatorPartial2 η c i j l k (Z θ p) ∂(μ₁.prod μ₂) := by
      rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul,
        integral_prod_symm _ (hp2_int fun i j l k ↦ ∑ a : ι₁, A i j a * A l k a)]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
      have hibp := integral_gordonSmoothIndicator_ibp_factor A
        (fun i j ↦ Real.sin θ * Y i j h + ψ i j) (Real.cos θ) hη c
      have hZeq (g : ι₁ → ℝ) : (fun i j ↦ Real.cos θ * (∑ a : ι₁, A i j a * g a) +
          (Real.sin θ * Y i j h + ψ i j)) = Z θ (g, h) := by funext i j; simp [Z, X]; ring
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    simp_rw [hF'_eq]
    rw [integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _), integral_const_mul,
      integral_const_mul, hY_part, hX_part, ← integral_sub
        (hp2_int fun i j l k ↦ ∑ b : ι₂, B i j b * B l k b)
        (hp2_int fun i j l k ↦ ∑ a : ι₁, A i j a * A l k a)]
    refine integral_nonpos fun p ↦ ?_
    change _ - _ ≤ 0
    rw [← mul_sub]
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsin hcos) ?_
    simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦
      Finset.sum_nonpos fun l _ ↦ Finset.sum_nonpos fun k _ ↦ ?_
    by_cases hil : i = l
    · subst hil; by_cases hjk : j = k
      · subst hjk
        have hdiag_ij : ∑ b : ι₂, B i j b * B i j b - ∑ a : ι₁, A i j a * A i j a = 0 := by
          have hd := hdiag i j; simp_rw [← sq]; linarith
        rw [hdiag_ij, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hsame i j k))
          (gordonSmoothIndicatorPartial2_nonpos_of_eq_ne hη c i hjk (Z θ p))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hdiff i l hil j k))
        (gordonSmoothIndicatorPartial2_nonneg_of_ne hη c hil j k (Z θ p))
  have hanti : AntitoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ hderiv_nonpos θ (interior_subset hθ))
  have hpi_le := hanti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hφ0 : φ 0 = ∫ g, gordonSmoothIndicator η c (fun i j ↦ X i j g + ψ i j) ∂μ₁ := by
    dsimp only [φ, Z]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z] using hF_int 0)]; simp [integral_const]
  have hφpi : φ (Real.pi / 2) =
      ∫ h, gordonSmoothIndicator η c (fun i j ↦ Y i j h + ψ i j) ∂μ₂ := by
    dsimp only [φ, Z]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z] using hF_int (Real.pi / 2))]; simp [integral_const]
  rwa [hφ0, hφpi] at hpi_le

private lemma continuous_inf_sup_linear {I J ι : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] [Fintype ι] (C : I → J → ι → ℝ) (ψ : I → J → ℝ) :
    Continuous (fun g : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι, C i j a * g a) + ψ i j) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun _ _ ↦
    Continuous.finset_sup'_apply Finset.univ_nonempty fun _ _ ↦
      (continuous_finsetSum _ fun a _ ↦ continuous_const.mul (continuous_apply a)).add
        continuous_const

private lemma integrable_inf_sup_linear_pi_gaussianReal {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι] (C : I → J → ι → ℝ) (ψ : I → J → ℝ) :
    Integrable (fun g : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι, C i j a * g a) + ψ i j)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_abs_linear_pi_gaussianReal (C i j)).add (integrable_const |ψ i j|)).mono'
    (continuous_inf_sup_linear C ψ).aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι, C i j a * g a) + ψ i j)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : J ↦ (∑ a : ι, C i₀ j a * g a) + ψ i₀ j)
  rw [hi₀, hj₀]
  exact (abs_add_le _ _).trans <|
    (Finset.single_le_sum (f := fun j ↦ |∑ a : ι, C i₀ j a * g a| + |ψ i₀ j|)
      (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j₀)).trans <|
    Finset.single_le_sum (f := fun i ↦ ∑ j : J, (|∑ a : ι, C i j a * g a| + |ψ i j|))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ i₀)

private lemma tendsto_measureReal_antitone {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (S : ℕ → Set Ω) (hS_meas : ∀ k, MeasurableSet (S k))
    (hS_anti : Antitone S) (T : Set Ω) (hT : (⋂ k : ℕ, S k) = T) :
    Tendsto (fun k : ℕ ↦ μ.real (S k)) atTop (𝓝 (μ.real T)) := by
  rw [← hT]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ (⋂ k : ℕ, S k))).comp
    (MeasureTheory.tendsto_measure_iInter_atTop (fun k ↦ (hS_meas k).nullMeasurableSet)
      hS_anti ⟨0, measure_ne_top μ (S 0)⟩)

private lemma tendsto_measureReal_Ici_of_gt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    Tendsto (fun k : ℕ ↦ μ.real {u | c - 1 / ((k : ℝ) + 1) < f u}) atTop
      (𝓝 (μ.real {u | c ≤ f u})) := by
  refine tendsto_measureReal_antitone μ (fun k ↦ {u | c - 1 / ((k : ℝ) + 1) < f u})
    (fun k ↦ hf measurableSet_Ioi) (fun k l hkl u hu ↦ ?_) _ ?_
  · simp only [Set.mem_ofPred_eq] at hu ⊢
    have hkl' : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkl 1
    have hdiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1) hkl'
    linarith
  · have hlim : Tendsto (fun k : ℕ ↦ c - 1 / ((k : ℝ) + 1)) atTop (𝓝 c) := by
      simpa [one_div] using
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    ext u; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ le_of_tendsto_of_tendsto' hlim tendsto_const_nhds fun k ↦ (h k).le, ?_⟩
    intro h k
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith

private lemma tendsto_measureReal_Iic_of_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    Tendsto (fun k : ℕ ↦ μ.real {u | f u < c + 1 / ((k : ℝ) + 1)}) atTop
      (𝓝 (μ.real {u | f u ≤ c})) := by
  refine tendsto_measureReal_antitone μ (fun k ↦ {u | f u < c + 1 / ((k : ℝ) + 1)})
    (fun k ↦ hf measurableSet_Iio) (fun k l hkl u hu ↦ ?_) _ ?_
  · simp only [Set.mem_ofPred_eq] at hu ⊢
    have hkl' : (k : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hkl 1
    have hdiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (k : ℝ) + 1) hkl'
    linarith
  · have hlim : Tendsto (fun k : ℕ ↦ c + 1 / ((k : ℝ) + 1)) atTop (𝓝 c) := by
      simpa [one_div] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    ext u; simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k ↦ (h k).le, ?_⟩
    intro h k
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith

private lemma integrable_gordonSmoothIndicator_linear {I J ι : Type*} [Fintype I] [Fintype J]
    [Fintype ι] (C : I → J → ι → ℝ) (ψ : I → J → ℝ) (η c : ℝ) :
    Integrable (fun g : ι → ℝ ↦ gordonSmoothIndicator η c
        (fun i j ↦ (∑ a : ι, C i j a * g a) + ψ i j))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).mono'
    ((continuous_gordonSmoothIndicator η c).comp (continuous_pi fun _ ↦ continuous_pi fun _ ↦
      (continuous_finsetSum _ fun a _ ↦ continuous_const.mul (continuous_apply a)).add
        continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun g ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gordonSmoothIndicator_nonneg _ _ _)]
      exact gordonSmoothIndicator_le_one _ _ _)

/-- **Gordon's min-max Gaussian comparison inequality (upper tail probability form).** -/
theorem gordon_minmax_measureReal_ge_le
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (ψ : I → J → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j k, ∑ a : ι₁, A i j a * A i k a ≤ ∑ b : ι₂, B i j b * B i k b)
    (hdiff : ∀ i l, i ≠ l → ∀ j k,
      ∑ a : ι₁, A i j a * A l k a ≥ ∑ b : ι₂, B i j b * B l k b)
    (c : ℝ) :
    (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | c ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i j b * h b) + ψ i j} ≤
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | c ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + ψ i j} := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let M_X : (ι₁ → ℝ) → ℝ := fun g ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + ψ i j
  let M_Y : (ι₂ → ℝ) → ℝ := fun h ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i j b * h b) + ψ i j
  have happrox (k : ℕ) : μ₂.real {h | c ≤ M_Y h} ≤ μ₁.real {g | c - 1 / ((k : ℝ) + 1) < M_X g} := by
    let η : ℝ := 1 / ((k : ℝ) + 1); have hη : 0 < η := by positivity
    have hSY : MeasurableSet {h | c ≤ M_Y h} :=
      (continuous_inf_sup_linear B ψ).measurable measurableSet_Ici
    have hSX : MeasurableSet {g | c - η < M_X g} :=
      (continuous_inf_sup_linear A ψ).measurable measurableSet_Ioi
    have hlb : μ₂.real {h | c ≤ M_Y h} ≤
        ∫ h, gordonSmoothIndicator η c (fun i j ↦ (∑ b : ι₂, B i j b * h b) + ψ i j) ∂μ₂ := by
      rw [← integral_indicator_one hSY]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hSY)
        (integrable_gordonSmoothIndicator_linear B ψ η c) fun h ↦ ?_
      by_cases hh : c ≤ M_Y h
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hh, ↓reduceIte, Pi.one_apply]
        refine (gordonSmoothIndicator_eq_one_of hη fun i ↦ ?_).symm.le
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun j : J ↦ (∑ b : ι₂, B i j b * h b) + ψ i j)
        exact ⟨j, hj ▸ hh.trans (Finset.inf'_le _ (Finset.mem_univ i))⟩
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hh, ↓reduceIte]
        exact gordonSmoothIndicator_nonneg _ _ _
    have hub : ∫ g, gordonSmoothIndicator η c (fun i j ↦ (∑ a : ι₁, A i j a * g a) + ψ i j) ∂μ₁ ≤
        μ₁.real {g | c - η < M_X g} := by
      rw [← integral_indicator_one hSX]
      refine integral_mono (integrable_gordonSmoothIndicator_linear A ψ η c)
        ((integrable_const (1 : ℝ)).indicator hSX) fun g ↦ ?_
      by_cases hg : c - η < M_X g
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hg, ↓reduceIte, Pi.one_apply]
        exact gordonSmoothIndicator_le_one _ _ _
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hg, ↓reduceIte]
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty
            fun j ↦ (∑ a : ι₁, A i j a * g a) + ψ i j)
        rw [gordonSmoothIndicator_eq_zero_of hη ⟨i, fun j ↦ (Finset.le_sup' (fun j : J ↦
          (∑ a : ι₁, A i j a * g a) + ψ i j) (Finset.mem_univ j)).trans (hi ▸ not_lt.mp hg)⟩]
    exact hlb.trans ((integral_gordonSmoothIndicator_le A B ψ hdiag hsame hdiff hη c).trans hub)
  exact ge_of_tendsto
    (tendsto_measureReal_Ici_of_gt μ₁ (continuous_inf_sup_linear A ψ).measurable c)
    (Eventually.of_forall happrox)

/-- **Gordon's min-max Gaussian comparison inequality (strict lower tail form).** -/
theorem gordon_minmax_measureReal_lt_le
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (ψ : I → J → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j k, ∑ a : ι₁, A i j a * A i k a ≤ ∑ b : ι₂, B i j b * B i k b)
    (hdiff : ∀ i l, i ≠ l → ∀ j k,
      ∑ a : ι₁, A i j a * A l k a ≥ ∑ b : ι₂, B i j b * B l k b)
    (c : ℝ) :
    (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + ψ i j) < c} ≤
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦
            (∑ b : ι₂, B i j b * h b) + ψ i j) < c} := by
  have h1 : MeasurableSet {g : ι₁ → ℝ | c ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + ψ i j} :=
    (continuous_inf_sup_linear A ψ).measurable measurableSet_Ici
  have h2 : MeasurableSet {h : ι₂ → ℝ | c ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i j b * h b) + ψ i j} :=
    (continuous_inf_sup_linear B ψ).measurable measurableSet_Ici
  have hc1 : {g : ι₁ → ℝ | (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + ψ i j) < c} =
      {g : ι₁ → ℝ | c ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + ψ i j}ᶜ := by
    ext g; simp [not_le]
  have hc2 : {h : ι₂ → ℝ | (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i j b * h b) + ψ i j) < c} =
      {h : ι₂ → ℝ | c ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i j b * h b) + ψ i j}ᶜ := by
    ext h; simp [not_le]
  rw [hc1, hc2, measureReal_compl h1, measureReal_compl h2, probReal_univ, probReal_univ]
  linarith [gordon_minmax_measureReal_ge_le A B ψ hdiag hsame hdiff c]

/-- **Gordon's min-max Gaussian comparison inequality (closed lower tail form).** -/
theorem gordon_minmax_measureReal_le_le
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (ψ : I → J → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j k, ∑ a : ι₁, A i j a * A i k a ≤ ∑ b : ι₂, B i j b * B i k b)
    (hdiff : ∀ i l, i ≠ l → ∀ j k,
      ∑ a : ι₁, A i j a * A l k a ≥ ∑ b : ι₂, B i j b * B l k b)
    (c : ℝ) :
    (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + ψ i j) ≤ c} ≤
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦
            (∑ b : ι₂, B i j b * h b) + ψ i j) ≤ c} :=
  le_of_tendsto_of_tendsto
    (tendsto_measureReal_Iic_of_lt _ (continuous_inf_sup_linear A ψ).measurable c)
    (tendsto_measureReal_Iic_of_lt _ (continuous_inf_sup_linear B ψ).measurable c)
    (Eventually.of_forall fun k ↦
      gordon_minmax_measureReal_lt_le A B ψ hdiag hsame hdiff (c + 1 / ((k : ℝ) + 1)))

private lemma integrable_posPart {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Integrable X μ) : Integrable (fun u ↦ max (X u) 0) μ := by
  have hcont : Continuous (fun t : ℝ ↦ max t 0) :=
    (continuous_id : Continuous (fun t : ℝ ↦ t)).max continuous_const
  refine hX.abs.mono'
    (hcont.comp_aestronglyMeasurable hX.aestronglyMeasurable :
      AEStronglyMeasurable (fun u ↦ max (X u) 0) μ)
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

private lemma integral_le_of_tail_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : Integrable X μ₁) (hY : Integrable Y μ₂)
    (hlt : ∀ c : ℝ, μ₁.real {g | X g < c} ≤ μ₂.real {h | Y h < c})
    (hge : ∀ c : ℝ, μ₂.real {h | c ≤ Y h} ≤ μ₁.real {g | c ≤ X g}) :
    ∫ h, Y h ∂μ₂ ≤ ∫ g, X g ∂μ₁ := by
  let Xp : Ω₁ → ℝ := fun g ↦ max (X g) 0; let Xm : Ω₁ → ℝ := fun g ↦ max (-X g) 0
  let Yp : Ω₂ → ℝ := fun h ↦ max (Y h) 0; let Ym : Ω₂ → ℝ := fun h ↦ max (-Y h) 0
  have hXp_int : Integrable Xp μ₁ := integrable_posPart hX
  have hXm_int : Integrable Xm μ₁ := by simpa [Xm] using integrable_posPart hX.neg
  have hYp_int : Integrable Yp μ₂ := integrable_posPart hY
  have hYm_int : Integrable Ym μ₂ := by simpa [Ym] using integrable_posPart hY.neg
  have hpos_le : ∫ h, Yp h ∂μ₂ ≤ ∫ g, Xp g ∂μ₁ := by
    have hlY := MeasureTheory.lintegral_eq_lintegral_meas_le μ₂
      (ae_of_all _ fun h ↦ le_max_right (Y h) 0) hYp_int.aemeasurable
    have hlX := MeasureTheory.lintegral_eq_lintegral_meas_le μ₁
      (ae_of_all _ fun g ↦ le_max_right (X g) 0) hXp_int.aemeasurable
    have hl_fin : ∫⁻ h, ENNReal.ofReal (Yp h) ∂μ₂ ≤ ∫⁻ g, ENNReal.ofReal (Xp g) ∂μ₁ := by
      rw [hlY, hlX]
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      have ht' : (0 : ℝ) < t := ht
      have hsetY : {h | t ≤ Yp h} = {h | t ≤ Y h} := by ext h; simp [Yp, ht'.not_ge]
      have hsetX : {g | t ≤ Xp g} = {g | t ≤ X g} := by ext g; simp [Xp, ht'.not_ge]
      rw [hsetY, hsetX, ← ENNReal.ofReal_toReal (measure_ne_top μ₂ _),
        ← ENNReal.ofReal_toReal (measure_ne_top μ₁ _)]
      exact ENNReal.ofReal_le_ofReal (hge t)
    rw [← ofReal_integral_eq_lintegral_ofReal hYp_int (ae_of_all _ fun h ↦ le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hXp_int (ae_of_all _ fun g ↦ le_max_right _ _)]
      at hl_fin
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun g ↦ le_max_right _ _)).mp hl_fin
  have hneg_le : ∫ g, Xm g ∂μ₁ ≤ ∫ h, Ym h ∂μ₂ := by
    have hlX := MeasureTheory.lintegral_eq_lintegral_meas_lt μ₁
      (ae_of_all _ fun g ↦ le_max_right (-X g) 0) hXm_int.aemeasurable
    have hlY := MeasureTheory.lintegral_eq_lintegral_meas_lt μ₂
      (ae_of_all _ fun h ↦ le_max_right (-Y h) 0) hYm_int.aemeasurable
    have hl_fin : ∫⁻ g, ENNReal.ofReal (Xm g) ∂μ₁ ≤ ∫⁻ h, ENNReal.ofReal (Ym h) ∂μ₂ := by
      rw [hlX, hlY]
      refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      have ht' : (0 : ℝ) < t := ht
      have hsetX : {g | t < Xm g} = {g | X g < -t} := by
        ext g; simp [Xm, lt_max_iff, not_lt.mpr ht'.le, lt_neg]
      have hsetY : {h | t < Ym h} = {h | Y h < -t} := by
        ext h; simp [Ym, lt_max_iff, not_lt.mpr ht'.le, lt_neg]
      rw [hsetX, hsetY, ← ENNReal.ofReal_toReal (measure_ne_top μ₁ _),
        ← ENNReal.ofReal_toReal (measure_ne_top μ₂ _)]
      exact ENNReal.ofReal_le_ofReal (hlt (-t))
    rw [← ofReal_integral_eq_lintegral_ofReal hXm_int (ae_of_all _ fun g ↦ le_max_right _ _),
      ← ofReal_integral_eq_lintegral_ofReal hYm_int (ae_of_all _ fun h ↦ le_max_right _ _)]
      at hl_fin
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun h ↦ le_max_right _ _)).mp hl_fin
  have hX_split : X = fun g ↦ Xp g - Xm g := funext fun g ↦ by
    dsimp [Xp, Xm]; rcases le_total (X g) 0 with hg | hg <;> simp [hg]
  have hY_split : Y = fun h ↦ Yp h - Ym h := funext fun h ↦ by
    dsimp [Yp, Ym]; rcases le_total (Y h) 0 with hh | hh <;> simp [hh]
  calc ∫ h, Y h ∂μ₂ = ∫ h, Yp h - Ym h ∂μ₂ := by rw [← hY_split]
    _ = ∫ h, Yp h ∂μ₂ - ∫ h, Ym h ∂μ₂ := integral_sub hYp_int hYm_int
    _ ≤ ∫ g, Xp g ∂μ₁ - ∫ g, Xm g ∂μ₁ := sub_le_sub hpos_le hneg_le
    _ = ∫ g, Xp g - Xm g ∂μ₁ := (integral_sub hXp_int hXm_int).symm
    _ = ∫ g, X g ∂μ₁ := by rw [← hX_split]

/-- **Gordon's min-max Gaussian comparison inequality (expectation form).** -/
theorem gordon_minmax_integral_le
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (ψ : I → J → ℝ)
    (hdiag : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hsame : ∀ i j k, ∑ a : ι₁, A i j a * A i k a ≤ ∑ b : ι₂, B i j b * B i k b)
    (hdiff : ∀ i l, i ≠ l → ∀ j k,
      ∑ a : ι₁, A i j a * A l k a ≥ ∑ b : ι₂, B i j b * B l k b) :
    ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B i j b * h b) + ψ i j)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A i j a * g a) + ψ i j)
          ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) :=
  integral_le_of_tail_le
    (integrable_inf_sup_linear_pi_gaussianReal A ψ)
    (integrable_inf_sup_linear_pi_gaussianReal B ψ)
    (gordon_minmax_measureReal_lt_le A B ψ hdiag hsame hdiff)
    (gordon_minmax_measureReal_ge_le A B ψ hdiag hsame hdiff)

end FiniteGordon

/-! ### Slepian's comparison specialization -/

section Slepian

/-- **Slepian's inequality (upper tail form)** obtained by specializing Gordon's inequality to
`I := Fin 1`. -/
theorem slepian_sup'_measureReal_ge_le
    {J ι₁ ι₂ : Type*} [Fintype J] [Nonempty J] [Fintype ι₁] [Fintype ι₂]
    (A : J → ι₁ → ℝ) (B : J → ι₂ → ℝ) (ψ : J → ℝ)
    (hdiag : ∀ j, ∑ a : ι₁, A j a ^ 2 = ∑ b : ι₂, B j b ^ 2)
    (hcov : ∀ j k, ∑ a : ι₁, A j a * A k a ≤ ∑ b : ι₂, B j b * B k b) (c : ℝ) :
    (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | c ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B j b * h b) + ψ j} ≤
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | c ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦
          (∑ a : ι₁, A j a * g a) + ψ j} := by
  simpa using gordon_minmax_measureReal_ge_le (I := Fin 1) (J := J)
    (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ ψ) (fun _ ↦ hdiag) (fun _ ↦ hcov)
    (fun i l hil ↦ absurd (Subsingleton.elim i l) hil) c

/-- **Slepian's inequality (strict lower tail form).** -/
theorem slepian_sup'_measureReal_lt_le
    {J ι₁ ι₂ : Type*} [Fintype J] [Nonempty J] [Fintype ι₁] [Fintype ι₂]
    (A : J → ι₁ → ℝ) (B : J → ι₂ → ℝ) (ψ : J → ℝ)
    (hdiag : ∀ j, ∑ a : ι₁, A j a ^ 2 = ∑ b : ι₂, B j b ^ 2)
    (hcov : ∀ j k, ∑ a : ι₁, A j a * A k a ≤ ∑ b : ι₂, B j b * B k b) (c : ℝ) :
    (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A j a * g a) + ψ j) < c} ≤
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | (Finset.univ.sup' Finset.univ_nonempty fun j ↦
          (∑ b : ι₂, B j b * h b) + ψ j) < c} := by
  simpa using gordon_minmax_measureReal_lt_le (I := Fin 1) (J := J)
    (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ ψ) (fun _ ↦ hdiag) (fun _ ↦ hcov)
    (fun i l hil ↦ absurd (Subsingleton.elim i l) hil) c

/-- **Slepian's inequality (closed lower tail form).** -/
theorem slepian_sup'_measureReal_le_le
    {J ι₁ ι₂ : Type*} [Fintype J] [Nonempty J] [Fintype ι₁] [Fintype ι₂]
    (A : J → ι₁ → ℝ) (B : J → ι₂ → ℝ) (ψ : J → ℝ)
    (hdiag : ∀ j, ∑ a : ι₁, A j a ^ 2 = ∑ b : ι₂, B j b ^ 2)
    (hcov : ∀ j k, ∑ a : ι₁, A j a * A k a ≤ ∑ b : ι₂, B j b * B k b) (c : ℝ) :
    (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A j a * g a) + ψ j) ≤ c} ≤
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | (Finset.univ.sup' Finset.univ_nonempty fun j ↦
          (∑ b : ι₂, B j b * h b) + ψ j) ≤ c} := by
  simpa using gordon_minmax_measureReal_le_le (I := Fin 1) (J := J)
    (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ ψ) (fun _ ↦ hdiag) (fun _ ↦ hcov)
    (fun i l hil ↦ absurd (Subsingleton.elim i l) hil) c

/-- **Slepian's inequality (expectation form).** -/
theorem slepian_sup'_integral_le
    {J ι₁ ι₂ : Type*} [Fintype J] [Nonempty J] [Fintype ι₁] [Fintype ι₂]
    (A : J → ι₁ → ℝ) (B : J → ι₂ → ℝ) (ψ : J → ℝ)
    (hdiag : ∀ j, ∑ a : ι₁, A j a ^ 2 = ∑ b : ι₂, B j b ^ 2)
    (hcov : ∀ j k, ∑ a : ι₁, A j a * A k a ≤ ∑ b : ι₂, B j b * B k b) :
    ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ b : ι₂, B j b * h b) + ψ j)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (∑ a : ι₁, A j a * g a) + ψ j)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  simpa using gordon_minmax_integral_le (I := Fin 1) (J := J)
    (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ ψ) (fun _ ↦ hdiag) (fun _ ↦ hcov)
    (fun i l hil ↦ absurd (Subsingleton.elim i l) hil)

end Slepian

end ProbabilityTheory

end
