module

public import PaperLib.Analysis.Approximation.Korovkin
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Probability.Distributions.IrwinHall.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bernstein–Kantorovich Operators, Iterated Derivatives, and Exponential Localization

B-spline / Irwin–Hall integral representation of iterated forward differences on `[0, 1]`,
real-extended Bernstein polynomials and exact `k`-th derivative formulas via forward differences,
shifted-binomial and higher-order Bernstein–Kantorovich positive linear operators on
`C(unitInterval, ℝ)`, the derivative-to-Kantorovich intertwining identity, and Bernoulli
Kullback–Leibler Chernoff tail bounds with exponential localization on locally constant functions.

## Main declarations
* `unitInterval.fwdDiff_iter_eq_sum_shift_real`, `unitInterval.abs_fwdDiff_iter_le`,
  `unitInterval.fwdDiff_iter_eq_integral_irwinHall`, `unitInterval.abs_fwdDiff_iter_le_pow_mul`.
* `unitInterval.bernsteinPoly`, `unitInterval.bernsteinPoly_eq_bernsteinPosLinearMap`,
  `unitInterval.contDiff_bernsteinPoly`, `unitInterval.iteratedDeriv_bernsteinPoly`,
  `unitInterval.deriv_bernsteinPoly`, `unitInterval.bernsteinDerivMap`,
  `unitInterval.iteratedDerivWithin_bernsteinPoly`, `unitInterval.norm_bernsteinDerivMap_le`.
* `unitInterval.shiftedBinomialMap`, `unitInterval.monotone_shiftedBinomialMap`,
  `unitInterval.bernsteinKantorovichMap`, `unitInterval.bernsteinKantorovichMap_zero_order`,
  `unitInterval.monotone_bernsteinKantorovichMap`,
  `unitInterval.bernsteinDerivMap_eq_bernsteinKantorovichMap`,
  `unitInterval.norm_bernsteinDerivMap_le_iteratedDerivWithin`.
* `unitInterval.bernoulliKL`, `unitInterval.bernoulliKL_nonneg`,
  `unitInterval.bernoulliKL_eq_zero_iff`,
  `unitInterval.sum_binomial_upper_tail_le_exp_bernoulliKL`,
  `unitInterval.sum_binomial_lower_tail_le_exp_bernoulliKL`,
  `unitInterval.abs_shiftedBinomialMap_sub_le_exp_bernoulliKL`,
  `unitInterval.abs_bernsteinKantorovichMap_sub_le_exp_bernoulliKL`.

## References

* José A. Adell, J. T. Alcalá, C. Sangüesa, *Random positive linear operators and their
  applications to nonparametric statistics*, arXiv:2508.13931 (2025) (source licensed under CC
  BY 4.0).
-/

public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval Polynomial MeasureTheory ContDiff

namespace unitInterval
/-! ### Section 1: Iterated Forward Differences and Irwin–Hall B-Spline Integrals -/
/-- Explicit binomial expansion of the `k`-th forward difference `(fwdDiff h)^[k] f x` on `ℝ`. -/
theorem fwdDiff_iter_eq_sum_shift_real (k : ℕ) (f : ℝ → ℝ) (h x : ℝ) :
    (fwdDiff h)^[k] f x = ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * f (x + (j : ℝ) * h) := by
  rw [fwdDiff_iter_eq_sum_shift]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [zsmul_eq_mul, nsmul_eq_mul, mul_assoc]

/-- Uniform `2 ^ k * B` bound on `(fwdDiff h)^[k] f x` when `[x, x + k h] ⊆ [0, 1]`. -/
theorem abs_fwdDiff_iter_le {k : ℕ} {f : ℝ → ℝ} {h x B : ℝ}
    (hh : 0 ≤ h) (hx0 : 0 ≤ x) (hxk : x + (k : ℝ) * h ≤ 1)
    (hB : ∀ t ∈ unitInterval, |f t| ≤ B) : |(fwdDiff h)^[k] f x| ≤ (2 : ℝ) ^ k * B := by
  rw [fwdDiff_iter_eq_sum_shift_real]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum (g := fun j ↦ (k.choose j : ℝ) * B) fun j hj ↦ ?_).trans_eq ?_
  · have hjk : (j : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmem : x + (j : ℝ) * h ∈ unitInterval :=
      ⟨add_nonneg hx0 (mul_nonneg (Nat.cast_nonneg j) hh),
        (add_le_add_right (mul_le_mul_of_nonneg_right hjk hh) x).trans (by linarith [hxk])⟩
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg (k.choose j))]
    exact mul_le_mul_of_nonneg_left (hB _ hmem) (Nat.cast_nonneg _)
  · rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose k

private lemma continuous_comp_projIcc_zero_one {g : ℝ → ℝ} (hg : ContinuousOn g unitInterval) :
    Continuous (fun y : ℝ ↦ g (Set.projIcc 0 1 zero_le_one y)) :=
  hg.domRestrict.comp continuous_projIcc

private lemma integrable_continuousMap_projIcc {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : C(unitInterval, ℝ))
    (φ : α → ℝ) (hφ : Measurable φ) :
    Integrable (fun a ↦ f (Set.projIcc 0 1 zero_le_one (φ a))) μ :=
  Integrable.of_bound
    ((f.continuous.comp continuous_projIcc).measurable.comp hφ).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)

private lemma integrable_comp_projIcc_zero_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {g : ℝ → ℝ} (hg : ContinuousOn g unitInterval)
    (φ : α → ℝ) (hφ : Measurable φ) :
    Integrable (fun a ↦ g (Set.projIcc 0 1 zero_le_one (φ a))) μ :=
  integrable_continuousMap_projIcc μ ⟨_, hg.domRestrict⟩ φ hφ

private lemma fwdDiff_zero_iter_succ (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    (fwdDiff (0 : ℝ))^[k + 1] f x = 0 := by
  have h0 : fwdDiff (0 : ℝ) f = 0 := by ext y; simp [fwdDiff]
  rw [Function.iterate_succ_apply, h0]
  induction k generalizing x with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', fwdDiff, ih]

/-- B-spline / Irwin–Hall integral representation of `(fwdDiff h)^[k] f x` on `[0, 1]`. -/
theorem fwdDiff_iter_eq_integral_irwinHall {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f unitInterval) {h x : ℝ} (hh : 0 ≤ h) (hx0 : 0 ≤ x)
    (hxk : x + (k : ℝ) * h ≤ 1) :
    (fwdDiff h)^[k] f x = h ^ k * ∫ t, iteratedDerivWithin k f unitInterval (x + h * t)
      ∂(TauCeti.Probability.irwinHallMeasure k) := by
  induction k generalizing x with
  | zero => simp [TauCeti.Probability.irwinHallMeasure_zero]
  | succ k ih =>
    rcases hh.eq_or_lt with rfl | hh_pos
    · rw [fwdDiff_zero_iter_succ, zero_pow (Nat.succ_ne_zero k), zero_mul]
    · obtain ⟨hfk, hg1⟩ := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
        uniqueDiffOn_Icc_zero_one).mp hf
      set g : ℝ → ℝ := iteratedDerivWithin k f unitInterval
      set dg : ℝ → ℝ := derivWithin g unitInterval
      have hdg_cont : ContinuousOn dg unitInterval :=
        ((contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hg1).2
      let gExt : ℝ → ℝ := fun y ↦ g (Set.projIcc 0 1 zero_le_one y)
      let dgExt : ℝ → ℝ := fun y ↦ dg (Set.projIcc 0 1 zero_le_one y)
      have hxk_cast : x + ((k : ℝ) + 1) * h ≤ 1 := by exact_mod_cast hxk
      rw [Function.iterate_succ_apply']; dsimp only [fwdDiff]
      rw [ih hfk (add_nonneg hx0 hh) (by nlinarith), ih hfk hx0 (by nlinarith), ← mul_sub]
      have hint1 := integrable_comp_projIcc_zero_one (TauCeti.Probability.irwinHallMeasure k)
        hg1.continuousOn (fun t ↦ x + h + h * t) (by fun_prop)
      have hint0 := integrable_comp_projIcc_zero_one (TauCeti.Probability.irwinHallMeasure k)
        hg1.continuousOn (fun t ↦ x + h * t) (by fun_prop)
      have hae1 : (fun t ↦ g (x + h + h * t)) =ᵐ[TauCeti.Probability.irwinHallMeasure k]
          (fun t ↦ gExt (x + h + h * t)) := by
        filter_upwards [TauCeti.Probability.ae_mem_Icc_irwinHallMeasure k] with t ht
        have hm : x + h + h * t ∈ unitInterval := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        simp [gExt, Set.projIcc_of_mem zero_le_one hm]
      have hae0 : (fun t ↦ g (x + h * t)) =ᵐ[TauCeti.Probability.irwinHallMeasure k]
          (fun t ↦ gExt (x + h * t)) := by
        filter_upwards [TauCeti.Probability.ae_mem_Icc_irwinHallMeasure k] with t ht
        have hm : x + h * t ∈ unitInterval := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        simp [gExt, Set.projIcc_of_mem zero_le_one hm]
      rw [integral_congr_ae hae1, integral_congr_ae hae0, ← integral_sub hint1 hint0]
      have hftc : (fun t ↦ gExt (x + h + h * t) - gExt (x + h * t))
          =ᵐ[TauCeti.Probability.irwinHallMeasure k] fun t ↦
            h * ∫ u, dgExt (x + h * (t + u)) ∂(TauCeti.Probability.uniformMeasure 0 1) := by
        filter_upwards [TauCeti.Probability.ae_mem_Icc_irwinHallMeasure k] with t ht
        have hm0 : x + h * t ∈ unitInterval := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        have hm1 : x + h + h * t ∈ unitInterval := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        have hφ_cd : ContDiffOn ℝ 1 (fun u ↦ g (x + h * t + h * u)) (Icc 0 1) :=
          hg1.comp (by fun_prop) fun u hu ↦ ⟨by nlinarith [ht.1, hu.1], by nlinarith [ht.2, hu.2]⟩
        have hφ_int := intervalIntegral.integral_deriv_of_contDiffOn_Icc hφ_cd zero_le_one
        have h_ae_u : ∫ u in (0 : ℝ)..1, deriv (fun v ↦ g (x + h * t + h * v)) u =
            ∫ u in (0 : ℝ)..1, h * dgExt (x + h * (t + u)) := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
          refine integral_congr_ae ?_
          filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
          have hy_open : x + h * t + h * u ∈ Ioo (0 : ℝ) 1 :=
            ⟨by nlinarith [ht.1, hu.1], by nlinarith [ht.2, hu.2]⟩
          have hy_mem : x + h * t + h * u ∈ unitInterval := ⟨hy_open.1.le, hy_open.2.le⟩
          have hg_diff : DifferentiableAt ℝ g (x + h * t + h * u) :=
            ((hg1 _ hy_mem).contDiffAt (Icc_mem_nhds hy_open.1 hy_open.2)).differentiableAt
              one_ne_zero
          have hlin : HasDerivAt (fun v ↦ x + h * t + h * v) h u := by
            simpa using (hasDerivAt_id u).const_mul h |>.const_add (x + h * t)
          have hcomp : HasDerivAt (fun v ↦ g (x + h * t + h * v))
              (deriv g (x + h * t + h * u) * h) u := by
            simpa [Function.comp_def] using hg_diff.hasDerivAt.comp u hlin
          have hy_proj : Set.projIcc 0 1 zero_le_one (x + h * (t + u)) =
              ⟨x + h * t + h * u, hy_mem⟩ := by
            rw [show x + h * (t + u) = x + h * t + h * u by ring]
            exact Set.projIcc_of_mem zero_le_one hy_mem
          rw [hcomp.deriv,
            ← derivWithin_of_mem_nhds (s := unitInterval) (Icc_mem_nhds hy_open.1 hy_open.2)]
          dsimp only [dgExt, dg]; rw [hy_proj, mul_comm]
        rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
        simp only [sub_zero, inv_one, one_smul]
        rw [← intervalIntegral.integral_const_mul, ← h_ae_u, hφ_int]
        simp only [gExt, Set.projIcc_of_mem zero_le_one hm0, Set.projIcc_of_mem zero_le_one hm1,
          mul_one, mul_zero, add_zero]
        rw [show x + h * t + h = x + h + h * t by ring]
      rw [integral_congr_ae hftc, integral_const_mul, ← mul_assoc, ← pow_succ]; congr 1
      have hconv_ae : (fun z ↦ iteratedDerivWithin (k + 1) f unitInterval (x + h * z))
          =ᵐ[TauCeti.Probability.irwinHallMeasure (k + 1)] (fun z ↦ dgExt (x + h * z)) := by
        filter_upwards [TauCeti.Probability.ae_mem_Icc_irwinHallMeasure (k + 1)] with z hz
        have hz_mem : x + h * z ∈ unitInterval := by
          have hzk : z ≤ (k : ℝ) + 1 := by exact_mod_cast hz.2
          exact ⟨by nlinarith [hz.1], by nlinarith⟩
        rw [iteratedDerivWithin_succ]; dsimp only [dgExt, dg, g]
        rw [Set.projIcc_of_mem zero_le_one hz_mem]
      have hcont_aff : Continuous (fun a : ℝ ↦ dgExt (x + h * a)) :=
        (continuous_comp_projIcc_zero_one hdg_cont).comp (by fun_prop)
      rw [integral_congr_ae hconv_ae, TauCeti.Probability.irwinHallMeasure_succ, Measure.conv,
        integral_map (f := fun a ↦ dgExt (x + h * a)) measurable_add.aemeasurable
          hcont_aff.aestronglyMeasurable]
      exact (integral_prod (fun p : ℝ × ℝ ↦ dgExt (x + h * (p.1 + p.2)))
        (integrable_comp_projIcc_zero_one
          ((TauCeti.Probability.irwinHallMeasure k).prod (TauCeti.Probability.uniformMeasure 0 1))
          hdg_cont (fun p : ℝ × ℝ ↦ x + h * (p.1 + p.2)) (by fun_prop))).symm

/-- Mean-value / B-spline bound `|(fwdDiff h)^[k] f x| ≤ h ^ k * M` from a `C^k` bound `M`. -/
theorem abs_fwdDiff_iter_le_pow_mul {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f unitInterval) {h x M : ℝ} (hh : 0 ≤ h) (hx0 : 0 ≤ x)
    (hxk : x + (k : ℝ) * h ≤ 1)
    (hM : ∀ t ∈ unitInterval, |iteratedDerivWithin k f unitInterval t| ≤ M) :
    |(fwdDiff h)^[k] f x| ≤ h ^ k * M := by
  rw [fwdDiff_iter_eq_integral_irwinHall hf hh hx0 hxk, abs_mul, abs_of_nonneg (pow_nonneg hh k)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh k)
  let fk : C(unitInterval, ℝ) :=
    ⟨_, (hf.continuousOn_iteratedDerivWithin le_rfl uniqueDiffOn_Icc_zero_one).domRestrict⟩
  have hae : (fun t ↦ iteratedDerivWithin k f unitInterval (x + h * t))
      =ᵐ[TauCeti.Probability.irwinHallMeasure k]
      (fun t ↦ fk (Set.projIcc 0 1 zero_le_one (x + h * t))) := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_irwinHallMeasure k] with t ht
    have hm : x + h * t ∈ unitInterval := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    simp [fk, Set.projIcc_of_mem zero_le_one hm]
  rw [integral_congr_ae hae]
  have hint := (integrable_continuousMap_projIcc (TauCeti.Probability.irwinHallMeasure k) fk
    (fun t : ℝ ↦ x + h * t) (by fun_prop)).abs
  exact abs_integral_le_integral_abs.trans <| (integral_mono_ae hint (integrable_const M)
    (Eventually.of_forall fun t ↦ hM _ (Set.projIcc 0 1 zero_le_one (x + h * t)).property)).trans_eq
    (by simp)

/-! ### Section 2: Real-Extended Bernstein Polynomials and Exact Iterated Derivatives -/

private noncomputable def bernsteinSumPoly (r : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (r + 1), Polynomial.C (c j) * bernsteinPolynomial ℝ r j

private noncomputable def bernsteinSum (r : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), c j * (r.choose j : ℝ) * x ^ j * (1 - x) ^ (r - j)

private lemma bernsteinSum_eq_eval (r : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    bernsteinSum r c x = (bernsteinSumPoly r c).eval x := by
  simp only [bernsteinSum, bernsteinSumPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, bernsteinPolynomial, Polynomial.eval_natCast, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma derivative_bernsteinSumPoly_zero (c : ℕ → ℝ) :
    (bernsteinSumPoly 0 c).derivative = 0 := by simp [bernsteinSumPoly, bernsteinPolynomial]

private lemma derivative_bernsteinSumPoly_succ (r : ℕ) (c : ℕ → ℝ) :
    (bernsteinSumPoly (r + 1) c).derivative =
      ((r + 1 : ℕ) : ℝ[X]) * bernsteinSumPoly r (fun j ↦ c (j + 1) - c j) := by
  rw [bernsteinSumPoly, Polynomial.derivative_sum, Finset.sum_range_succ']
  simp only [Polynomial.derivative_C_mul, bernsteinPolynomial.derivative_zero,
    bernsteinPolynomial.derivative_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have h1 : ∑ k ∈ Finset.range (r + 1), Polynomial.C (c (k + 1)) *
        (((r : ℝ[X]) + 1) * (bernsteinPolynomial ℝ r k - bernsteinPolynomial ℝ r (k + 1))) =
      ((r : ℝ[X]) + 1) *
        (∑ k ∈ Finset.range (r + 1), Polynomial.C (c (k + 1)) * bernsteinPolynomial ℝ r k -
          ∑ k ∈ Finset.range (r + 1),
            Polynomial.C (c (k + 1)) * bernsteinPolynomial ℝ r (k + 1)) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : Polynomial.C (c 0) * (-((r : ℝ[X]) + 1) * bernsteinPolynomial ℝ r 0) -
        ((r : ℝ[X]) + 1) * ∑ k ∈ Finset.range (r + 1),
          Polynomial.C (c (k + 1)) * bernsteinPolynomial ℝ r (k + 1) =
      -((r : ℝ[X]) + 1) *
        ∑ k ∈ Finset.range (r + 1), Polynomial.C (c k) * bernsteinPolynomial ℝ r k := by
    rw [Finset.sum_range_succ
        (fun k ↦ Polynomial.C (c (k + 1)) * bernsteinPolynomial ℝ r (k + 1)) r,
      bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self r), mul_zero, add_zero,
      Finset.sum_range_succ' (fun k ↦ Polynomial.C (c k) * bernsteinPolynomial ℝ r k) r]
    ring
  have h3 : ∑ j ∈ Finset.range (r + 1),
        Polynomial.C (c (j + 1) - c j) * bernsteinPolynomial ℝ r j =
      ∑ k ∈ Finset.range (r + 1), Polynomial.C (c (k + 1)) * bernsteinPolynomial ℝ r k -
        ∑ k ∈ Finset.range (r + 1), Polynomial.C (c k) * bernsteinPolynomial ℝ r k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← sub_mul, Polynomial.C_sub]
  rw [h1, bernsteinSumPoly, h3]; linear_combination h2

private lemma deriv_bernsteinSum_zero (c : ℕ → ℝ) : deriv (bernsteinSum 0 c) = 0 := by
  ext x; have h := (bernsteinSumPoly 0 c).hasDerivAt x
  rw [← funext (bernsteinSum_eq_eval 0 c), derivative_bernsteinSumPoly_zero,
    Polynomial.eval_zero] at h
  exact h.deriv

private lemma deriv_bernsteinSum_succ (r : ℕ) (c : ℕ → ℝ) :
    deriv (bernsteinSum (r + 1) c) =
      fun x ↦ ((r + 1 : ℕ) : ℝ) * bernsteinSum r (fun j ↦ c (j + 1) - c j) x := by
  ext x; have h := (bernsteinSumPoly (r + 1) c).hasDerivAt x
  rw [← funext (bernsteinSum_eq_eval (r + 1) c), derivative_bernsteinSumPoly_succ,
    Polynomial.eval_mul, Polynomial.eval_natCast, ← bernsteinSum_eq_eval] at h
  exact h.deriv

private def seqDiff (c : ℕ → ℝ) : ℕ → ℝ := fun j ↦ c (j + 1) - c j

private lemma iteratedDeriv_bernsteinSum (m k : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    iteratedDeriv k (bernsteinSum m c) x =
      (m.descFactorial k : ℝ) * bernsteinSum (m - k) (seqDiff^[k] c) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (bernsteinSum m c) =
      fun y ↦ (m.descFactorial k : ℝ) * bernsteinSum (m - k) (seqDiff^[k] c) y from funext ih]
    by_cases hkm : k < m
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hkm)
      have hsub : m - (k + 1) = r := by omega
      have hdiff : DifferentiableAt ℝ (bernsteinSum (r + 1) (seqDiff^[k] c)) x := by
        rw [funext (bernsteinSum_eq_eval (r + 1) (seqDiff^[k] c))]
        exact (bernsteinSumPoly (r + 1) (seqDiff^[k] c)).differentiableAt
      rw [hr, deriv_const_mul _ hdiff, deriv_bernsteinSum_succ, hsub,
        Function.iterate_succ_apply']
      change _ = (m.descFactorial (k + 1) : ℝ) *
        bernsteinSum r (fun j ↦ seqDiff^[k] c (j + 1) - seqDiff^[k] c j) x
      rw [Nat.descFactorial_succ, hr]; push_cast; ring
    · have hmk : m ≤ k := Nat.le_of_not_lt hkm
      have hsub0 : m - k = 0 := Nat.sub_eq_zero_of_le hmk
      have hdesc0 : m.descFactorial (k + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_le hmk)
      have hdiff0 : DifferentiableAt ℝ (bernsteinSum 0 (seqDiff^[k] c)) x := by
        rw [funext (bernsteinSum_eq_eval 0 (seqDiff^[k] c))]
        exact (bernsteinSumPoly 0 (seqDiff^[k] c)).differentiableAt
      rw [hsub0, deriv_const_mul _ hdiff0, deriv_bernsteinSum_zero, hdesc0]; simp

private lemma seqDiff_iter_sample (k : ℕ) (h : ℝ) (g : ℝ → ℝ) (j : ℕ) :
    (seqDiff^[k] (fun i : ℕ ↦ g ((i : ℝ) * h))) j = (fwdDiff h)^[k] g ((j : ℝ) * h) := by
  induction k generalizing g j with
  | zero => rfl
  | succ k ih =>
    have hstep : seqDiff (fun i : ℕ ↦ g ((i : ℝ) * h)) =
        fun i : ℕ ↦ fwdDiff h g ((i : ℝ) * h) := by
      ext i; simp only [seqDiff, fwdDiff, Nat.cast_add, Nat.cast_one, add_one_mul]
    rw [Function.iterate_succ_apply, hstep, ih, Function.iterate_succ_apply]

/-- Real-extended degree-`m` Bernstein polynomial `B_m g(x)` evaluated on all of `ℝ`. -/
noncomputable def bernsteinPoly (m : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), g ((j : ℝ) / m) * (m.choose j : ℝ) * x ^ j * (1 - x) ^ (m - j)

/-- Explicit unfolding of `unitInterval.bernsteinPoly`. -/
lemma bernsteinPoly_def (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    bernsteinPoly m g x = ∑ j ∈ Finset.range (m + 1),
      g ((j : ℝ) / m) * (m.choose j : ℝ) * x ^ j * (1 - x) ^ (m - j) := by rfl

private lemma bernsteinPoly_eq_bernsteinSum (m : ℕ) (g : ℝ → ℝ) :
    bernsteinPoly m g = bernsteinSum m (fun j ↦ g ((j : ℝ) * (1 / (m : ℝ)))) := by
  ext x; rw [bernsteinPoly_def, bernsteinSum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [show (j : ℝ) * (1 / (m : ℝ)) = (j : ℝ) / m by ring]

/-- Degree-zero Bernstein polynomial evaluates `g` at `0`. -/
@[simp, grind =] theorem bernsteinPoly_zero_deg (g : ℝ → ℝ) (x : ℝ) :
    bernsteinPoly 0 g x = g 0 := by simp [bernsteinPoly_def]

/-- The Bernstein polynomial of the zero function vanishes identically. -/
@[simp, grind =] theorem bernsteinPoly_zero_fun (m : ℕ) (x : ℝ) :
    bernsteinPoly m 0 x = 0 := by simp [bernsteinPoly_def]

/-- Partition-of-unity reproduction of constant functions on all of `ℝ`. -/
@[simp] theorem bernsteinPoly_const (m : ℕ) (c : ℝ) (x : ℝ) :
    bernsteinPoly m (fun _ ↦ c) x = c := by
  have hsum := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum ℝ m)
  simp only [Polynomial.eval_finsetSum, bernsteinPolynomial, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one] at hsum
  rw [bernsteinPoly_def,
    show (∑ j ∈ Finset.range (m + 1), c * (m.choose j : ℝ) * x ^ j * (1 - x) ^ (m - j)) =
      c * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * x ^ j * (1 - x) ^ (m - j) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum, mul_one]

/-- Additivity of `bernsteinPoly m` in the target function `g`. -/
@[simp, grind =] theorem bernsteinPoly_add (m : ℕ) (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    bernsteinPoly m (g₁ + g₂) x = bernsteinPoly m g₁ x + bernsteinPoly m g₂ x := by
  rw [bernsteinPoly_def, bernsteinPoly_def, bernsteinPoly_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

/-- Scalar homogeneity of `bernsteinPoly m` in the target function `g`. -/
@[simp, grind =] theorem bernsteinPoly_smul (m : ℕ) (c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    bernsteinPoly m (c • g) x = c * bernsteinPoly m g x := by
  rw [bernsteinPoly_def, bernsteinPoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Negation covariance of `bernsteinPoly m`. -/
@[simp, grind =] theorem bernsteinPoly_neg (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    bernsteinPoly m (-g) x = -bernsteinPoly m g x := by
  simpa [neg_one_smul] using bernsteinPoly_smul m (-1) g x

/-- Subtraction linearity of `bernsteinPoly m`. -/
@[simp, grind =] theorem bernsteinPoly_sub (m : ℕ) (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    bernsteinPoly m (g₁ - g₂) x = bernsteinPoly m g₁ x - bernsteinPoly m g₂ x := by
  rw [sub_eq_add_neg, bernsteinPoly_add, bernsteinPoly_neg, sub_eq_add_neg]

/-- `bernsteinPoly m g` depends only on the restriction of `g` to `unitInterval`. -/
theorem bernsteinPoly_congr_unitInterval (m : ℕ) {g₁ g₂ : ℝ → ℝ}
    (h : ∀ t ∈ unitInterval, g₁ t = g₂ t) : bernsteinPoly m g₁ = bernsteinPoly m g₂ := by
  ext x; rw [bernsteinPoly_def, bernsteinPoly_def]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hmem : (j : ℝ) / m ∈ unitInterval := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      exact ⟨div_nonneg (Nat.cast_nonneg j) hm'.le,
        (div_le_one hm').mpr (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩
  rw [h _ hmem]

/-- Agreement on `unitInterval` between `bernsteinPoly m g` and `bernsteinPosLinearMap m f`. -/
theorem bernsteinPoly_eq_bernsteinPosLinearMap (m : ℕ) (f : C(unitInterval, ℝ))
    {g : ℝ → ℝ} (hg : ∀ t : unitInterval, g t = f t) (x : unitInterval) :
    bernsteinPoly m g x = bernsteinPosLinearMap m f x := by
  let term : ℕ → ℝ := fun j ↦
    g ((j : ℝ) / m) * (m.choose j : ℝ) * (x : ℝ) ^ j * (1 - (x : ℝ)) ^ (m - j)
  rw [bernsteinPoly_def, bernsteinPosLinearMap_apply, ← Fin.sum_univ_eq_sum_range term]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [term]; rw [bernstein_apply, ← hg (bernstein.z j)]; simp only [bernstein.z]; ring

/-- `Set.projIcc` extension compatibility between `bernsteinPoly` and `bernsteinPosLinearMap`. -/
@[simp] theorem bernsteinPoly_projIcc (m : ℕ) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    bernsteinPoly m (fun t ↦ f (Set.projIcc 0 1 zero_le_one t)) x =
      bernsteinPosLinearMap m f x :=
  bernsteinPoly_eq_bernsteinPosLinearMap m f (fun t ↦ by simp) x

/-- Every real-extended Bernstein polynomial `bernsteinPoly m g` is smooth (analytic) on `ℝ`. -/
@[fun_prop] theorem contDiff_bernsteinPoly {n : ℕ∞ω} (m : ℕ) (g : ℝ → ℝ) :
    ContDiff ℝ n (bernsteinPoly m g) := by rw [funext (bernsteinPoly_def m g)]; fun_prop

/-- Exact `k`-th iterated derivative of `bernsteinPoly m g` on `ℝ` via forward differences. -/
theorem iteratedDeriv_bernsteinPoly (m k : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv k (bernsteinPoly m g) x = (m.descFactorial k : ℝ) *
      ∑ j ∈ Finset.range (m - k + 1), (fwdDiff (1 / (m : ℝ)))^[k] g ((j : ℝ) / m) *
        ((m - k).choose j : ℝ) * x ^ j * (1 - x) ^ (m - k - j) := by
  rw [bernsteinPoly_eq_bernsteinSum, iteratedDeriv_bernsteinSum, bernsteinSum]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [seqDiff_iter_sample, show (j : ℝ) * (1 / (m : ℝ)) = (j : ℝ) / m by ring]

/-- First derivative of `bernsteinPoly m g` on `ℝ` via first forward differences. -/
theorem deriv_bernsteinPoly (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    deriv (bernsteinPoly m g) x = (m : ℝ) * ∑ j ∈ Finset.range (m - 1 + 1),
      fwdDiff (1 / (m : ℝ)) g ((j : ℝ) / m) *
        ((m - 1).choose j : ℝ) * x ^ j * (1 - x) ^ (m - 1 - j) := by
  simpa [iteratedDeriv_one] using iteratedDeriv_bernsteinPoly m 1 g x

/-- The `k`-th derivative of `bernsteinPoly m g` restricted to `unitInterval`. -/
noncomputable def bernsteinDerivMap (m k : ℕ) (g : ℝ → ℝ) : C(unitInterval, ℝ) :=
  ⟨fun x : unitInterval ↦ iteratedDeriv k (bernsteinPoly m g) x,
    ((contDiff_bernsteinPoly m g).continuous_iteratedDeriv k le_top).comp continuous_subtypeVal⟩

/-- Explicit unfolding of `unitInterval.bernsteinDerivMap`. -/
lemma bernsteinDerivMap_def (m k : ℕ) (g : ℝ → ℝ) :
    bernsteinDerivMap m k g = ⟨fun x : unitInterval ↦ iteratedDeriv k (bernsteinPoly m g) x,
      ((contDiff_bernsteinPoly m g).continuous_iteratedDeriv k le_top).comp
        continuous_subtypeVal⟩ := by rfl

/-- Pointwise evaluation of `bernsteinDerivMap m k g` on `unitInterval`. -/
@[simp, grind =] theorem bernsteinDerivMap_apply (m k : ℕ) (g : ℝ → ℝ) (x : unitInterval) :
    bernsteinDerivMap m k g x = iteratedDeriv k (bernsteinPoly m g) x := by rfl

/-- Agreement between `iteratedDerivWithin` on `unitInterval` and `bernsteinDerivMap`. -/
theorem iteratedDerivWithin_bernsteinPoly (m k : ℕ) (g : ℝ → ℝ) (x : unitInterval) :
    iteratedDerivWithin k (bernsteinPoly m g) unitInterval x = bernsteinDerivMap m k g x :=
  iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
    (contDiff_bernsteinPoly m g).contDiffAt x.property

/-- For differentiation order `k > m`, `bernsteinDerivMap m k g` vanishes identically. -/
@[simp, grind =] theorem bernsteinDerivMap_of_lt {m k : ℕ} (hmk : m < k) (g : ℝ → ℝ) :
    bernsteinDerivMap m k g = 0 := by
  ext x; simp [iteratedDeriv_bernsteinPoly, Nat.descFactorial_eq_zero_iff_lt.mpr hmk]

/-- `bernsteinDerivMap m k` maps the zero function to `0`. -/
@[simp, grind =] theorem bernsteinDerivMap_zero (m k : ℕ) : bernsteinDerivMap m k 0 = 0 := by
  ext x
  simp [bernsteinDerivMap_apply, iteratedDeriv_bernsteinPoly, fwdDiff_iter_eq_sum_shift_real]

/-- Additivity of `bernsteinDerivMap m k` in `g`. -/
@[simp, grind =] theorem bernsteinDerivMap_add (m k : ℕ) (g₁ g₂ : ℝ → ℝ) :
    bernsteinDerivMap m k (g₁ + g₂) = bernsteinDerivMap m k g₁ + bernsteinDerivMap m k g₂ := by
  ext x
  simp only [add_apply, bernsteinDerivMap_apply, iteratedDeriv_bernsteinPoly,
    fwdDiff_iter_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `bernsteinDerivMap m k` in `g`. -/
@[simp, grind =] theorem bernsteinDerivMap_smul (m k : ℕ) (c : ℝ) (g : ℝ → ℝ) :
    bernsteinDerivMap m k (c • g) = c • bernsteinDerivMap m k g := by
  ext x
  simp only [smul_apply, smul_eq_mul, bernsteinDerivMap_apply,
    iteratedDeriv_bernsteinPoly, fwdDiff_iter_const_smul, Pi.smul_apply]
  rw [← mul_assoc, mul_comm c (m.descFactorial k : ℝ), mul_assoc]; congr 1
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negation covariance of `bernsteinDerivMap m k`. -/
@[simp, grind =] theorem bernsteinDerivMap_neg (m k : ℕ) (g : ℝ → ℝ) :
    bernsteinDerivMap m k (-g) = -bernsteinDerivMap m k g := by
  simpa [neg_one_smul] using bernsteinDerivMap_smul m k (-1) g

/-- Subtraction linearity of `bernsteinDerivMap m k`. -/
@[simp, grind =] theorem bernsteinDerivMap_sub (m k : ℕ) (g₁ g₂ : ℝ → ℝ) :
    bernsteinDerivMap m k (g₁ - g₂) = bernsteinDerivMap m k g₁ - bernsteinDerivMap m k g₂ := by
  rw [sub_eq_add_neg, bernsteinDerivMap_add, bernsteinDerivMap_neg, sub_eq_add_neg]

/-- `bernsteinDerivMap m k g` depends only on the values of `g` on `unitInterval`. -/
theorem bernsteinDerivMap_congr_unitInterval (m k : ℕ) {g₁ g₂ : ℝ → ℝ}
    (h : ∀ t ∈ unitInterval, g₁ t = g₂ t) :
    bernsteinDerivMap m k g₁ = bernsteinDerivMap m k g₂ := by
  ext x; simp [bernsteinPoly_congr_unitInterval m h]

/-- Uniform `2 ^ k * m.descFactorial k * B` bound on `‖bernsteinDerivMap m k g‖`. -/
theorem norm_bernsteinDerivMap_le (m k : ℕ) {g : ℝ → ℝ} {B : ℝ}
    (hg : ∀ t ∈ unitInterval, |g t| ≤ B) :
    ‖bernsteinDerivMap m k g‖ ≤ (2 : ℝ) ^ k * (m.descFactorial k : ℝ) * B := by
  have hB0 : 0 ≤ B := (abs_nonneg (g 0)).trans (hg 0 unitInterval.zero_mem)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  by_cases hkm : k ≤ m
  · rcases m.eq_zero_or_pos with rfl | hm_pos
    · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkm
      simpa [bernsteinDerivMap_apply] using hg 0 unitInterval.zero_mem
    · have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have hx0 : 0 ≤ (x : ℝ) := x.property.1; have hx1 : 0 ≤ 1 - (x : ℝ) :=
          sub_nonneg.mpr x.property.2
      rw [bernsteinDerivMap_apply, iteratedDeriv_bernsteinPoly, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (m.descFactorial k))]
      have hsum_one : ∑ j ∈ Finset.range (m - k + 1),
          ((m - k).choose j : ℝ) * (x : ℝ) ^ j * (1 - (x : ℝ)) ^ (m - k - j) = 1 := by
        simpa [bernsteinPoly_def] using bernsteinPoly_const (m - k) 1 (x : ℝ)
      have hbound : |∑ j ∈ Finset.range (m - k + 1),
            (fwdDiff (1 / (m : ℝ)))^[k] g ((j : ℝ) / m) *
              ((m - k).choose j : ℝ) * (x : ℝ) ^ j * (1 - (x : ℝ)) ^ (m - k - j)| ≤
          (2 : ℝ) ^ k * B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum (g := fun j ↦ ((2 : ℝ) ^ k * B) *
            (((m - k).choose j : ℝ) * (x : ℝ) ^ j * (1 - (x : ℝ)) ^ (m - k - j)))
            fun j hj ↦ ?_).trans_eq (by rw [← Finset.mul_sum, hsum_one, mul_one])
        have hj_le : j ≤ m - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hb_nn : 0 ≤ ((m - k).choose j : ℝ) * (x : ℝ) ^ j *
            (1 - (x : ℝ)) ^ (m - k - j) := by positivity
        have hjk : (j : ℝ) / m + (k : ℝ) * (1 / (m : ℝ)) ≤ 1 := by
          rw [one_div, ← div_eq_mul_inv, ← add_div, div_le_one hm_pos']
          exact_mod_cast (by omega : j + k ≤ m)
        rw [mul_assoc, mul_assoc, abs_mul, ← mul_assoc, abs_of_nonneg hb_nn]
        exact mul_le_mul_of_nonneg_right
          (abs_fwdDiff_iter_le (by positivity) (by positivity) hjk hg) hb_nn
      exact (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)).trans_eq (by ring)
  · have hmk : m < k := Nat.lt_of_not_ge hkm
    simp [bernsteinDerivMap_of_lt hmk, Nat.descFactorial_eq_zero_iff_lt.mpr hmk]

/-! ### Section 3: Shifted-Binomial and Bernstein–Kantorovich Positive Linear Operators -/

private lemma ae_mem_of_measure_eq_one {ν : Measure ℝ} [IsProbabilityMeasure ν] {s : Set ℝ}
    (hs : MeasurableSet s) (hν : ν s = 1) : ∀ᵐ t ∂ν, t ∈ s :=
  ae_iff.mpr ((prob_compl_eq_zero_iff hs).mpr hν)

/-- For `k < m`, `j ≤ m - k`, and `t ∈ [0, k]`, the shifted node `(j + t) / m` lies in `[0, 1]`. -/
theorem shiftedNode_mem_unitInterval {m k : ℕ} (hm : k < m) {j : ℕ} (hj : j ≤ m - k)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) k) : ((j : ℝ) + t) / m ∈ unitInterval := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
  have hjk : (j : ℝ) + (k : ℝ) ≤ m := by exact_mod_cast (by omega : j + k ≤ m)
  exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg j) ht.1) hm_pos.le,
    (div_le_one hm_pos).mpr (by linarith [ht.2])⟩

private lemma monotoneOn_bernsteinSum (r : ℕ) {c : ℕ → ℝ} (hc : Monotone c) :
    MonotoneOn (bernsteinSum r c) unitInterval := by
  rcases r with _ | r
  · intro _ _ _ _ _; simp [bernsteinSum]
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      ((by rw [funext (bernsteinSum_eq_eval (r + 1) c)]; fun_prop :
        Continuous (bernsteinSum (r + 1) c)).continuousOn)
      (by rw [funext (bernsteinSum_eq_eval (r + 1) c)]
          exact (bernsteinSumPoly (r + 1) c).differentiable.differentiableOn)
      fun x hx ↦ ?_
    rw [deriv_bernsteinSum_succ]
    refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ ↦ ?_)
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
    have hx0 : 0 ≤ x := hx_mem.1
    have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx_mem.2
    have hdiff_nn : 0 ≤ c (j + 1) - c j := sub_nonneg.mpr (hc (Nat.le_succ j))
    positivity

private lemma isProbabilityMeasure_comap_Icc {k : ℕ} (ν : Measure ℝ)
    (hν : ν (Set.Icc 0 (k : ℝ)) = 1) :
    IsProbabilityMeasure (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) k → ℝ) ν) :=
  ⟨by rw [(MeasurableEmbedding.subtypeVal measurableSet_Icc).comap_apply, Set.image_univ,
    Subtype.range_coe, hν]⟩

private lemma integrable_comap_shiftedNode {m k : ℕ} (hm : k < m) {ν : Measure ℝ}
    (hν : ν (Set.Icc 0 (k : ℝ)) = 1) (f : C(unitInterval, ℝ)) (j : Fin (m - k + 1)) :
    Integrable (fun t : Set.Icc (0 : ℝ) k ↦
        f ⟨((j : ℝ) + t.val) / m, shiftedNode_mem_unitInterval hm
            (Nat.lt_succ_iff.mp j.isLt) t.property⟩)
      (Measure.comap (Subtype.val : Set.Icc (0 : ℝ) k → ℝ) ν) := by
  let _ := isProbabilityMeasure_comap_Icc ν hν
  have hcont : Continuous (fun t : Set.Icc (0 : ℝ) k ↦
      (⟨((j : ℝ) + t.val) / m,
        shiftedNode_mem_unitInterval hm
            (Nat.lt_succ_iff.mp j.isLt) t.property⟩ : unitInterval)) := by
    fun_prop
  exact Integrable.of_bound (f.continuous.comp hcont).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)

/-- Shifted-binomial positive linear operator on `C(unitInterval, ℝ)` of parameters `k < m` and
shift measure `ν` satisfying `ν (Set.Icc 0 k) = 1`. -/
noncomputable def shiftedBinomialMap (m k : ℕ) (hm : k < m) (ν : Measure ℝ)
    (hν : ν (Set.Icc 0 (k : ℝ)) = 1) :
    C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦ ∑ j : Fin (m - k + 1),
        (∫ t : Set.Icc (0 : ℝ) k,
          f ⟨((j : ℝ) + t.val) / m, shiftedNode_mem_unitInterval hm
              (Nat.lt_succ_iff.mp j.isLt) t.property⟩
          ∂Measure.comap Subtype.val ν) • bernstein (m - k) j
      map_add' := fun f g ↦ by
        ext x
        simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_add (integrable_comap_shiftedNode hm hν f j)
          (integrable_comap_shiftedNode hm hν g j), add_mul]
      map_smul' := fun c f ↦ by
        ext x
        simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [integral_const_mul, mul_assoc] }
    fun f hf ↦ ContinuousMap.le_def.mpr fun x ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, zero_apply,
        FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (integral_nonneg fun _ ↦ hf _) bernstein_nonneg

/-- Explicit unfolding of `unitInterval.shiftedBinomialMap`. -/
lemma shiftedBinomialMap_def (m k : ℕ) (hm : k < m) (ν : Measure ℝ)
    (hν : ν (Set.Icc 0 (k : ℝ)) = 1) (f : C(unitInterval, ℝ)) :
    shiftedBinomialMap m k hm ν hν f = ∑ j : Fin (m - k + 1),
      (∫ t : Set.Icc (0 : ℝ) k,
        f ⟨((j : ℝ) + t.val) / m, shiftedNode_mem_unitInterval hm
            (Nat.lt_succ_iff.mp j.isLt) t.property⟩
        ∂Measure.comap Subtype.val ν) • bernstein (m - k) j := by rfl

/-- Pointwise evaluation of `shiftedBinomialMap` as a full-space `ν`-integral. -/
@[simp, grind =] theorem shiftedBinomialMap_apply (m k : ℕ) (hm : k < m) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 (k : ℝ)) = 1)
    (f : C(unitInterval, ℝ)) (x : unitInterval) :
    shiftedBinomialMap m k hm ν hν f x = ∑ j : Fin (m - k + 1),
      bernstein (m - k) j x * ∫ t, f (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m)) ∂ν := by
  rw [shiftedBinomialMap_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun t : Set.Icc (0 : ℝ) k ↦
        f ⟨((j : ℝ) + t.val) / m, shiftedNode_mem_unitInterval hm
            (Nat.lt_succ_iff.mp j.isLt) t.property⟩) =
      fun t : Set.Icc (0 : ℝ) k ↦ f (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t.val) / m)) := by
    ext t
    rw [Set.projIcc_of_mem zero_le_one
      (shiftedNode_mem_unitInterval hm (Nat.lt_succ_iff.mp j.isLt) t.property)]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, heq,
    integral_subtype_comap measurableSet_Icc
      (fun y : ℝ ↦ f (Set.projIcc 0 1 zero_le_one (((j : ℝ) + y) / m))),
    Measure.restrict_eq_self_of_ae_mem (ae_mem_of_measure_eq_one measurableSet_Icc hν), mul_comm]

/-- Set-integral evaluation of `shiftedBinomialMap` over `Set.Icc 0 (k : ℝ)`. -/
theorem shiftedBinomialMap_apply_setIntegral (m k : ℕ) (hm : k < m) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 (k : ℝ)) = 1)
    (f : C(unitInterval, ℝ)) (x : unitInterval) :
    shiftedBinomialMap m k hm ν hν f x = ∑ j : Fin (m - k + 1), bernstein (m - k) j x *
      ∫ t in Set.Icc 0 (k : ℝ), f (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m)) ∂ν := by
  simp [shiftedBinomialMap_apply,
    Measure.restrict_eq_self_of_ae_mem (ae_mem_of_measure_eq_one measurableSet_Icc hν)]

/-- Markov normalization `shiftedBinomialMap m k hm ν hν 1 = 1`. -/
@[simp, grind =] theorem shiftedBinomialMap_one (m k : ℕ) (hm : k < m) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 (k : ℝ)) = 1) :
    shiftedBinomialMap m k hm ν hν 1 = 1 := by ext x; simp [bernstein.probability]

/-- Reproduction of constant functions by `shiftedBinomialMap`. -/
@[simp, grind =] theorem shiftedBinomialMap_const (m k : ℕ) (hm : k < m) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 (k : ℝ)) = 1) (c : ℝ) :
    shiftedBinomialMap m k hm ν hν (ContinuousMap.const unitInterval c) =
      ContinuousMap.const unitInterval c := by
  ext x; simp [shiftedBinomialMap_apply, ← Finset.sum_mul, bernstein.probability]

/-- Supremum-norm contractivity `‖shiftedBinomialMap m k hm ν hν f‖ ≤ ‖f‖`. -/
theorem norm_shiftedBinomialMap_le (m k : ℕ) (hm : k < m) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 (k : ℝ)) = 1) (f : C(unitInterval, ℝ)) :
    ‖shiftedBinomialMap m k hm ν hν f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_
  rw [shiftedBinomialMap_apply, Real.norm_eq_abs]
  have hterm : ∀ j : Fin (m - k + 1), |bernstein (m - k) j x *
      ∫ t, f (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m)) ∂ν| ≤
      bernstein (m - k) j x * ‖f‖ := fun j ↦ by
    rw [abs_mul, abs_of_nonneg bernstein_nonneg]
    refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) bernstein_nonneg
    exact (integral_mono ((integrable_continuousMap_projIcc ν f
      (fun t : ℝ ↦ ((j : ℝ) + t) / m) (by fun_prop)).abs) (integrable_const ‖f‖)
      fun _ ↦ f.norm_coe_le_norm _).trans_eq (by simp)
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
    (by rw [← Finset.sum_mul, bernstein.probability, one_mul])

/-- Shape preservation: `shiftedBinomialMap` maps monotone functions to monotone functions. -/
theorem monotone_shiftedBinomialMap (m k : ℕ) (hm : k < m) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 (k : ℝ)) = 1)
    {f : C(unitInterval, ℝ)} (hf : Monotone f) : Monotone (shiftedBinomialMap m k hm ν hν f) := by
  let c : ℕ → ℝ := fun j ↦ ∫ t, f (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m)) ∂ν
  have hc : Monotone c := fun i j hij ↦ integral_mono
    (integrable_continuousMap_projIcc ν f (fun t : ℝ ↦ ((i : ℝ) + t) / m) (by fun_prop))
    (integrable_continuousMap_projIcc ν f (fun t : ℝ ↦ ((j : ℝ) + t) / m) (by fun_prop))
    fun t ↦ hf <| Set.monotone_projIcc zero_le_one <|
      div_le_div_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ).mpr hij]) (Nat.cast_nonneg m)
  have heq : ∀ x : unitInterval,
      shiftedBinomialMap m k hm ν hν f x = bernsteinSum (m - k) c (x : ℝ) := fun x ↦ by
    rw [shiftedBinomialMap_apply, bernsteinSum,
      Fin.sum_univ_eq_sum_range (fun j ↦ bernstein (m - k) j x * c j)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [bernstein_apply]; ring
  intro x y hxy; rw [heq x, heq y]; exact monotoneOn_bernsteinSum (m -
      k) hc x.property y.property hxy

/-- The order-`k` Irwin–Hall probability measure assigns full mass `1` to `[0, k]`. -/
theorem irwinHallMeasure_Icc (k : ℕ) :
    TauCeti.Probability.irwinHallMeasure k (Set.Icc 0 (k : ℝ)) = 1 :=
  (prob_compl_eq_zero_iff measurableSet_Icc).mp
    (ae_iff.mp (TauCeti.Probability.ae_mem_Icc_irwinHallMeasure k))

/-- Higher-order Bernstein–Kantorovich operator `K_{m, k}` (`k < m`) on `C(unitInterval, ℝ)`. -/
noncomputable def bernsteinKantorovichMap (m k : ℕ) (hm : k < m) :
    C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) :=
  shiftedBinomialMap m k hm (TauCeti.Probability.irwinHallMeasure k) (irwinHallMeasure_Icc k)

/-- Explicit unfolding of `unitInterval.bernsteinKantorovichMap`. -/
lemma bernsteinKantorovichMap_def (m k : ℕ) (hm : k < m) :
    bernsteinKantorovichMap m k hm = shiftedBinomialMap m k hm
      (TauCeti.Probability.irwinHallMeasure k) (irwinHallMeasure_Icc k) := by rfl

/-- Pointwise evaluation of `bernsteinKantorovichMap m k hm f x`. -/
@[simp, grind =] theorem bernsteinKantorovichMap_apply (m k : ℕ) (hm : k < m)
    (f : C(unitInterval, ℝ)) (x : unitInterval) :
    bernsteinKantorovichMap m k hm f x = ∑ j : Fin (m - k + 1), bernstein (m - k) j x *
      ∫ t, f (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m))
        ∂(TauCeti.Probability.irwinHallMeasure k) := by simp [bernsteinKantorovichMap_def]

/-- Markov normalization `bernsteinKantorovichMap m k hm 1 = 1`. -/
@[simp, grind =] theorem bernsteinKantorovichMap_one (m k : ℕ) (hm : k < m) :
    bernsteinKantorovichMap m k hm 1 = 1 := by simp [bernsteinKantorovichMap_def]

/-- Reproduction of constant functions by `bernsteinKantorovichMap`. -/
@[simp, grind =] theorem bernsteinKantorovichMap_const (m k : ℕ) (hm : k < m) (c : ℝ) :
    bernsteinKantorovichMap m k hm (ContinuousMap.const unitInterval c) =
      ContinuousMap.const unitInterval c := by simp [bernsteinKantorovichMap_def]

/-- Order zero of `bernsteinKantorovichMap` recovers `bernsteinPosLinearMap m` (`0 < m`). -/
@[simp, grind =] theorem bernsteinKantorovichMap_zero_order (m : ℕ) (hm : 0 < m) :
    bernsteinKantorovichMap m 0 hm = bernsteinPosLinearMap m := by
  ext f x; simp only [bernsteinKantorovichMap_apply, Nat.sub_zero,
    TauCeti.Probability.irwinHallMeasure_zero, integral_dirac, add_zero,
    bernsteinPosLinearMap_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hz : Set.projIcc 0 1 zero_le_one ((j : ℝ) / m) = bernstein.z j := by
    ext; exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (bernstein.z j).property)
  rw [hz]

/-- Supremum-norm contractivity `‖bernsteinKantorovichMap m k hm f‖ ≤ ‖f‖`. -/
theorem norm_bernsteinKantorovichMap_le (m k : ℕ) (hm : k < m) (f : C(unitInterval, ℝ)) :
    ‖bernsteinKantorovichMap m k hm f‖ ≤ ‖f‖ :=
  norm_shiftedBinomialMap_le m k hm _ (irwinHallMeasure_Icc k) f

/-- Monotonicity preservation for `bernsteinKantorovichMap`. -/
theorem monotone_bernsteinKantorovichMap (m k : ℕ) (hm : k < m)
    {f : C(unitInterval, ℝ)} (hf : Monotone f) : Monotone (bernsteinKantorovichMap m k hm f) :=
  monotone_shiftedBinomialMap m k hm _ (irwinHallMeasure_Icc k) hf

/-- Operator-level derivative-to-Kantorovich intertwining identity. -/
theorem bernsteinDerivMap_eq_smul_bernsteinKantorovichMap_of_eq {m k : ℕ} (hm : k < m)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f unitInterval) {fk : C(unitInterval, ℝ)}
    (hfk : ∀ t : unitInterval, fk t = iteratedDerivWithin k f unitInterval t) :
    bernsteinDerivMap m k f =
      ((m.descFactorial k : ℝ) / (m : ℝ) ^ k) • bernsteinKantorovichMap m k hm fk := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm); ext x
  rw [bernsteinDerivMap_apply, iteratedDeriv_bernsteinPoly, smul_apply, smul_eq_mul,
    bernsteinKantorovichMap_apply,
    Fin.sum_univ_eq_sum_range (fun j ↦ bernstein (m - k) j x *
      ∫ t, fk (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m))
        ∂(TauCeti.Probability.irwinHallMeasure k)),
    div_eq_mul_inv (m.descFactorial k : ℝ), mul_assoc (m.descFactorial k : ℝ)]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjk : (j : ℝ) / m + (k : ℝ) * (1 / (m : ℝ)) ≤ 1 := by
    rw [one_div, ← div_eq_mul_inv, ← add_div, div_le_one hm_pos]
    exact_mod_cast (by omega : j + k ≤ m)
  rw [fwdDiff_iter_eq_integral_irwinHall hf (by positivity) (by positivity) hjk, bernstein_apply]
  have hint_eq : ∫ t, iteratedDerivWithin k f unitInterval ((j : ℝ) / m + 1 / (m : ℝ) * t)
        ∂(TauCeti.Probability.irwinHallMeasure k) =
      ∫ t, fk (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m))
        ∂(TauCeti.Probability.irwinHallMeasure k) := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_mem_Icc_irwinHallMeasure k] with t ht
    have hmem : ((j : ℝ) + t) / m ∈ unitInterval := shiftedNode_mem_unitInterval hm hj_le ht
    rw [Set.projIcc_of_mem zero_le_one hmem, hfk ⟨((j : ℝ) + t) / m, hmem⟩,
      show (j : ℝ) / m + 1 / (m : ℝ) * t = ((j : ℝ) + t) / m by ring]
  rw [hint_eq, one_div, inv_pow]; ring

/-- Derivative-to-Kantorovich identity (`D^k B_m f = ((m)_k / m^k) K_{m, k} (D^k f)`). -/
theorem bernsteinDerivMap_eq_bernsteinKantorovichMap {m k : ℕ} (hm : k < m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f unitInterval) (x : unitInterval) :
    bernsteinDerivMap m k f x = ((m.descFactorial k : ℝ) / (m : ℝ) ^ k) *
      bernsteinKantorovichMap m k hm
        ⟨fun t : unitInterval ↦ iteratedDerivWithin k f unitInterval t,
          (hf.continuousOn_iteratedDerivWithin le_rfl uniqueDiffOn_Icc_zero_one).domRestrict⟩
        x :=
  congrArg (fun g : C(unitInterval, ℝ) ↦ g x)
    (bernsteinDerivMap_eq_smul_bernsteinKantorovichMap_of_eq hm hf
      (fk := ⟨_,
        (hf.continuousOn_iteratedDerivWithin le_rfl uniqueDiffOn_Icc_zero_one).domRestrict⟩)
      (fun _ ↦ rfl))

/-- Contractive `C^k` derivative bound from `|iteratedDerivWithin k f unitInterval t| ≤ M`. -/
theorem norm_bernsteinDerivMap_le_iteratedDerivWithin {m k : ℕ} (hm : k < m) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f unitInterval) {M : ℝ}
    (hM : ∀ t ∈ unitInterval, |iteratedDerivWithin k f unitInterval t| ≤ M) :
    ‖bernsteinDerivMap m k f‖ ≤ ((m.descFactorial k : ℝ) / (m : ℝ) ^ k) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 unitInterval.zero_mem)
  let fk : C(unitInterval, ℝ) := ⟨fun t : unitInterval ↦ iteratedDerivWithin k f unitInterval t,
    (hf.continuousOn_iteratedDerivWithin le_rfl uniqueDiffOn_Icc_zero_one).domRestrict⟩
  have hfk_norm : ‖fk‖ ≤ M := (ContinuousMap.norm_le _ hM0).mpr fun t ↦ hM t.val t.property
  rw [bernsteinDerivMap_eq_smul_bernsteinKantorovichMap_of_eq hm hf (fk := fk) (fun _ ↦ rfl),
    norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    ((norm_bernsteinKantorovichMap_le m k hm fk).trans hfk_norm) (by positivity)

/-! ### Section 4: Bernoulli Kullback–Leibler Divergence and Exponential Localization -/

/-- Binary / Bernoulli Kullback–Leibler divergence
`D(θ ‖ x) = θ log(θ / x) + (1 - θ) log((1 - θ) / (1 - x))`. -/
noncomputable def bernoulliKL (x θ : ℝ) : ℝ :=
  θ * Real.log (θ / x) + (1 - θ) * Real.log ((1 - θ) / (1 - x))

/-- Explicit unfolding of `unitInterval.bernoulliKL`. -/
lemma bernoulliKL_def (x θ : ℝ) :
    bernoulliKL x θ = θ * Real.log (θ / x) + (1 - θ) * Real.log ((1 - θ) / (1 - x)) := by rfl

/-- Vanishing on the diagonal `bernoulliKL x x = 0` for all `x : ℝ`. -/
@[simp, grind =] theorem bernoulliKL_self (x : ℝ) : bernoulliKL x x = 0 := by
  rw [bernoulliKL_def]; by_cases hx0 : x = 0
  · subst hx0; simp
  · by_cases hx1 : x = 1
    · subst hx1; simp
    · simp [div_self hx0, div_self (sub_ne_zero.mpr (Ne.symm hx1))]

/-- Boundary evaluation `bernoulliKL x 0 = -Real.log (1 - x)`. -/
@[simp, grind =] theorem bernoulliKL_zero_right (x : ℝ) :
    bernoulliKL x 0 = -Real.log (1 - x) := by simp [bernoulliKL_def, Real.log_inv]

/-- Boundary evaluation `bernoulliKL x 1 = -Real.log x`. -/
@[simp, grind =] theorem bernoulliKL_one_right (x : ℝ) : bernoulliKL x 1 = -Real.log x := by
  simp [bernoulliKL_def, Real.log_inv]

/-- Reflection symmetry `bernoulliKL (1 - x) (1 - θ) = bernoulliKL x θ`. -/
theorem bernoulliKL_one_sub (x θ : ℝ) : bernoulliKL (1 - x) (1 - θ) = bernoulliKL x θ := by
  rw [bernoulliKL_def, bernoulliKL_def]; ring_nf

/-- Strict positivity of `bernoulliKL x θ` for `x ∈ (0, 1)`, `θ ∈ [0, 1]`, and `θ ≠ x`. -/
theorem bernoulliKL_pos_of_ne {x θ : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hne : θ ≠ x) : 0 < bernoulliKL x θ := by
  rcases hθ0.eq_or_lt with rfl | hθ0_pos
  · rw [bernoulliKL_zero_right, Right.neg_pos_iff]
    exact Real.log_neg (sub_pos.mpr hx1) (by linarith)
  · rcases hθ1.eq_or_lt with rfl | hθ1_lt
    · rw [bernoulliKL_one_right, Right.neg_pos_iff]; exact Real.log_neg hx0 hx1
    · have h1x : 0 < 1 - x := sub_pos.mpr hx1; have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1_lt
      have hdiv1 : x / θ ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hθ0_pos.ne').mp h).symm
      have hlt1 := Real.log_lt_sub_one_of_pos (div_pos hx0 hθ0_pos) hdiv1
      have hle2 := Real.log_le_sub_one_of_pos (div_pos h1x h1θ)
      have hmul1 : θ * Real.log (x / θ) < x - θ := by
        have := mul_lt_mul_of_pos_left hlt1 hθ0_pos
        rwa [mul_sub, mul_one, mul_div_cancel₀ _ hθ0_pos.ne'] at this
      have hmul2 : (1 - θ) * Real.log ((1 - x) / (1 - θ)) ≤ (1 - x) - (1 - θ) := by
        have := mul_le_mul_of_nonneg_left hle2 h1θ.le
        rwa [mul_sub, mul_one, mul_div_cancel₀ _ h1θ.ne'] at this
      rw [bernoulliKL_def,
        show Real.log (θ / x) = -Real.log (x / θ) by rw [← Real.log_inv, inv_div],
        show Real.log ((1 - θ) / (1 - x)) = -Real.log ((1 - x) / (1 - θ)) by
          rw [← Real.log_inv, inv_div]]
      linarith

/-- Gibbs' inequality `0 ≤ bernoulliKL x θ` for `x ∈ (0, 1)` and `θ ∈ [0, 1]`. -/
theorem bernoulliKL_nonneg {x θ : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    0 ≤ bernoulliKL x θ := by
  by_cases hne : θ = x
  · subst hne; simp
  · exact (bernoulliKL_pos_of_ne hx0 hx1 hθ0 hθ1 hne).le

/-- For `x ∈ (0, 1)` and `θ ∈ [0, 1]`, `bernoulliKL x θ = 0` if and only if `θ = x`. -/
theorem bernoulliKL_eq_zero_iff {x θ : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : bernoulliKL x θ = 0 ↔ θ = x :=
  ⟨fun h0 ↦ by_contra fun hne ↦ (bernoulliKL_pos_of_ne hx0 hx1 hθ0 hθ1 hne).ne' h0,
    fun h ↦ h ▸ bernoulliKL_self x⟩

/-- Upper-tail binomial Chernoff–Hoeffding bound in terms of `bernoulliKL` (`x ≤ θ ≤ 1`). -/
theorem sum_binomial_upper_tail_le_exp_bernoulliKL (n : ℕ) {x θ : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hxθ : x ≤ θ) (hθ1 : θ ≤ 1) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ ↦ (n : ℝ) * θ ≤ (j : ℝ)),
      (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) ≤ Real.exp (-(n : ℝ) * bernoulliKL x θ) := by
  rcases hθ1.eq_or_lt with rfl | hθ1_lt
  · have hfilt : (Finset.range (n + 1)).filter (fun j : ℕ ↦ (n : ℝ) * 1 ≤ (j : ℝ)) = {n} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, mul_one, Nat.cast_le,
        Finset.mem_singleton]; omega
    rw [hfilt, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      pow_zero, mul_one, bernoulliKL_one_right,
      show -(n : ℝ) * -Real.log x = Real.log x * (n : ℝ) by ring,
      ← Real.rpow_def_of_pos hx0, Real.rpow_natCast]
  · have hθ0 : 0 < θ := hx0.trans_le hxθ; have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1_lt
    let u : ℝ := (θ * (1 - x)) / (x * (1 - θ))
    have hu1 : 1 ≤ u := by dsimp [u]; rw [one_le_div (mul_pos hx0 h1θ)]; nlinarith
    let t : ℝ := Real.log u; have ht0 : 0 ≤ t := Real.log_nonneg hu1
    have hexp_t : Real.exp t = u := Real.exp_log (zero_lt_one.trans_le hu1)
    refine ((Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun (i : ℕ) _ _ ↦ by
          change 0 ≤ Real.exp (-(n : ℝ) * θ * t) *
            ((n.choose i : ℝ) * (x * Real.exp t) ^ i * (1 - x) ^ (n - i))
          positivity)).trans_eq ?_
    · have hjθ : (n : ℝ) * θ ≤ (j : ℝ) := (Finset.mem_filter.mp hj).2
      have hexp_ge := Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hjθ) ht0)
      have hexp_split : Real.exp (((j : ℝ) - (n : ℝ) * θ) * t) =
          Real.exp (-(n : ℝ) * θ * t) * (Real.exp t) ^ j := by
        rw [show ((j : ℝ) - (n : ℝ) * θ) * t = -(n : ℝ) * θ * t + (j : ℝ) * t by ring,
          Real.exp_add, Real.exp_natCast_mul]
      exact (le_mul_of_one_le_left (by positivity) hexp_ge).trans_eq
        (by rw [hexp_split, mul_pow]; ring)
    · rw [← Finset.mul_sum, show ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * (x * Real.exp t) ^ j * (1 - x) ^ (n - j) =
        (x * Real.exp t + (1 - x)) ^ n by
        rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      have hmgf : x * Real.exp t + (1 - x) = (1 - x) / (1 - θ) := by
        rw [hexp_t]; dsimp [u]; field_simp; ring
      have hpow : ((1 - x) / (1 - θ)) ^ n =
          Real.exp (-(n : ℝ) * Real.log ((1 - θ) / (1 - x))) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos h1x h1θ),
          show Real.log ((1 - x) / (1 - θ)) = -Real.log ((1 - θ) / (1 - x)) by
            rw [← Real.log_inv, inv_div]]; ring_nf
      have hlog_u : t = Real.log (θ / x) - Real.log ((1 - θ) / (1 - x)) := by
        dsimp [t, u]
        rw [show (θ * (1 - x)) / (x * (1 - θ)) = (θ / x) / ((1 - θ) / (1 - x)) by field_simp,
          Real.log_div (div_pos hθ0 hx0).ne' (div_pos h1θ h1x).ne']
      rw [hmgf, hpow, ← Real.exp_add]; congr 1; rw [hlog_u, bernoulliKL_def]; ring

/-- Lower-tail binomial Chernoff–Hoeffding bound in terms of `bernoulliKL` (`0 ≤ θ ≤ x`). -/
theorem sum_binomial_lower_tail_le_exp_bernoulliKL (n : ℕ) {x θ : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1) (hθ0 : 0 ≤ θ) (hθx : θ ≤ x) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (n : ℝ) * θ),
      (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) ≤ Real.exp (-(n : ℝ) * bernoulliKL x θ) := by
  have hbij : ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (n : ℝ) * θ),
        (n.choose j : ℝ) * x ^ j * (1 - x) ^ (n - j) =
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i : ℕ ↦ (n : ℝ) * (1 - θ) ≤ (i : ℝ)),
        (n.choose i : ℝ) * (1 - x) ^ i * (1 - (1 - x)) ^ (n - i) := by
    refine Finset.sum_bij (fun j _ ↦ n - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ _ ↦ ?_)
      (fun i hi ↦ ?_) (fun j hj ↦ ?_)
    · obtain ⟨hjr, hjθ⟩ := Finset.mem_filter.mp hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by rw [Nat.cast_sub hjn]; linarith⟩
    · have h1 : j₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1)
      have h2 : j₂ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1)
      omega
    · obtain ⟨hir, hiθ⟩ := Finset.mem_filter.mp hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir)
      exact ⟨n - i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by rw [Nat.cast_sub hin]; linarith⟩, by omega⟩
    · have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      rw [Nat.choose_symm hjn, Nat.sub_sub_self hjn, sub_sub_cancel]; ring
  rw [hbij, ← bernoulliKL_one_sub x θ]
  exact sum_binomial_upper_tail_le_exp_bernoulliKL n (sub_pos.mpr hx1) (by linarith)
    (by linarith) (by linarith)

/-- Exponential localization for `shiftedBinomialMap` on locally constant functions (`a < b`
follows automatically from `a ≤ θ₁ < x < θ₂ ≤ b`). -/
theorem abs_shiftedBinomialMap_sub_le_exp_bernoulliKL {m k : ℕ} (hm : k < m)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 (k : ℝ)) = 1)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (c : ℝ)
    (f : C(unitInterval, ℝ)) (hf : ∀ t : unitInterval, (t : ℝ) ∈ Set.Ioo a b → f t = c)
    {x : unitInterval} (hxa : (m : ℝ) * a / (m - k : ℕ) < (x : ℝ))
    (hxb : (x : ℝ) < ((m : ℝ) * b - k) / (m - k : ℕ)) :
    |shiftedBinomialMap m k hm ν hν f x - f x| ≤
      ‖f - ContinuousMap.const unitInterval c‖ *
        (Real.exp (-((m - k : ℕ) : ℝ) * bernoulliKL x ((m : ℝ) * a / (m - k : ℕ))) +
          Real.exp (-((m - k : ℕ) : ℝ) * bernoulliKL x (((m : ℝ) * b - k) / (m - k : ℕ)))) := by
  let n : ℕ := m - k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hm)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
  have hnm : (n : ℝ) = (m : ℝ) - k := Nat.cast_sub hm.le
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  let θ₁ : ℝ := (m : ℝ) * a / n; let θ₂ : ℝ := ((m : ℝ) * b - k) / n
  have hθ₁_pos : 0 < θ₁ := div_pos (mul_pos hm_pos ha) hn_pos
  have ha_le_θ₁ : a ≤ θ₁ := by dsimp [θ₁]; rw [le_div_iff₀ hn_pos, hnm]; nlinarith
  have hθ₂_le_b : θ₂ ≤ b := by dsimp [θ₂]; rw [div_le_iff₀ hn_pos, hnm]; nlinarith
  have hx_Ioo : (x : ℝ) ∈ Set.Ioo a b := ⟨ha_le_θ₁.trans_lt hxa, hxb.trans_le hθ₂_le_b⟩
  have hx0 : 0 < (x : ℝ) := ha.trans hx_Ioo.1
  have hx1 : (x : ℝ) < 1 := hx_Ioo.2.trans hb
  have hθ₂_lt_one : θ₂ < 1 := hθ₂_le_b.trans_lt hb
  let g : C(unitInterval, ℝ) := f - ContinuousMap.const unitInterval c
  have hdiff : shiftedBinomialMap m k hm ν hν f x - f x = shiftedBinomialMap m k hm ν hν g x := by
    rw [show g = f - ContinuousMap.const unitInterval c from rfl, map_sub,
      shiftedBinomialMap_const, sub_apply, ContinuousMap.const_apply, hf x hx_Ioo]
  rw [hdiff, shiftedBinomialMap_apply]
  let w : ℕ → ℝ := fun j ↦ (n.choose j : ℝ) * (x : ℝ) ^ j * (1 - (x : ℝ)) ^ (n - j)
  let I_j : ℕ → ℝ := fun j ↦ ∫ t, g (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m)) ∂ν
  have hsum_range : (∑ j : Fin (m - k + 1), bernstein (m - k) j x *
        ∫ t, g (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m)) ∂ν) =
      ∑ j ∈ Finset.range (n + 1), w j * I_j j := by
    change (∑ j : Fin (n + 1), bernstein n j x * I_j j) = _
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ bernstein n j x * I_j j)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [bernstein_apply]
  rw [hsum_range]
  let S₁ : Finset ℕ := (Finset.range (n + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (n : ℝ) * θ₁)
  let S₂ : Finset ℕ := (Finset.range (n + 1)).filter (fun j : ℕ ↦ (n : ℝ) * θ₂ ≤ (j : ℝ))
  have hvanish : ∀ j ∈ Finset.range (n + 1), j ∉ S₁ ∪ S₂ → w j * I_j j = 0 := by
    intro j hj hnot
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, hj, true_and, not_or, not_le] at hnot
    have hma : (m : ℝ) * a < (j : ℝ) := by
      have : (n : ℝ) * θ₁ = (m : ℝ) * a := mul_div_cancel₀ _ hn_pos.ne'; linarith [hnot.1]
    have hmb : (j : ℝ) < (m : ℝ) * b - k := by
      have : (n : ℝ) * θ₂ = (m : ℝ) * b - k := mul_div_cancel₀ _ hn_pos.ne'; linarith [hnot.2]
    have hj_le : j ≤ m - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hae0 : (fun t ↦ g (Set.projIcc 0 1 zero_le_one (((j : ℝ) + t) / m))) =ᵐ[ν] 0 := by
      filter_upwards [ae_mem_of_measure_eq_one measurableSet_Icc hν] with t ht
      have hmem : ((j : ℝ) + t) / m ∈ unitInterval := shiftedNode_mem_unitInterval hm hj_le ht
      have hopen : ((j : ℝ) + t) / m ∈ Set.Ioo a b :=
        ⟨(lt_div_iff₀ hm_pos).mpr (by linarith [ht.1]),
          (div_lt_iff₀ hm_pos).mpr (by linarith [ht.2])⟩
      rw [Set.projIcc_of_mem zero_le_one hmem]; simp [g, hf ⟨((j : ℝ) + t) / m, hmem⟩ hopen]
    have hI0 : I_j j = 0 := by simpa [I_j] using integral_congr_ae hae0
    rw [hI0, mul_zero]
  rw [← Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)) hvanish]
  have hI_le : ∀ j, |I_j j| ≤ ‖g‖ := fun j ↦ abs_integral_le_integral_abs.trans <|
    (integral_mono ((integrable_continuousMap_projIcc ν g
      (fun t : ℝ ↦ ((j : ℝ) + t) / m) (by fun_prop)).abs)
      (integrable_const ‖g‖) fun _ ↦ g.norm_coe_le_norm _).trans_eq (by simp)
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ by
    dsimp [w]; have : 0 ≤ 1 - (x : ℝ) := sub_nonneg.mpr x.property.2; positivity
  have hunion : ∑ j ∈ S₁ ∪ S₂, w j ≤ ∑ j ∈ S₁, w j + ∑ j ∈ S₂, w j := by
    have h1 := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := w)
    have h2 : 0 ≤ ∑ j ∈ S₁ ∩ S₂, w j := Finset.sum_nonneg fun j _ ↦ hw_nn j
    linarith
  calc
    |∑ j ∈ S₁ ∪ S₂, w j * I_j j|
      ≤ ∑ j ∈ S₁ ∪ S₂, w j * ‖g‖ := (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (hw_nn j)]
            exact mul_le_mul_of_nonneg_left (hI_le j) (hw_nn j)
    _ = ‖g‖ * ∑ j ∈ S₁ ∪ S₂, w j := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ ‖g‖ * (∑ j ∈ S₁, w j + ∑ j ∈ S₂, w j) := mul_le_mul_of_nonneg_left hunion (norm_nonneg g)
    _ ≤ ‖g‖ * (Real.exp (-(n : ℝ) * bernoulliKL x θ₁) +
          Real.exp (-(n : ℝ) * bernoulliKL x θ₂)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (sum_binomial_lower_tail_le_exp_bernoulliKL n hx0 hx1 hθ₁_pos.le hxa.le)
            (sum_binomial_upper_tail_le_exp_bernoulliKL n hx0 hx1 hxb.le hθ₂_lt_one.le))
          (norm_nonneg g)

/-- Exponential localization specialized to `bernsteinKantorovichMap m k hm`. -/
theorem abs_bernsteinKantorovichMap_sub_le_exp_bernoulliKL {m k : ℕ} (hm : k < m)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (c : ℝ)
    (f : C(unitInterval, ℝ)) (hf : ∀ t : unitInterval, (t : ℝ) ∈ Set.Ioo a b → f t = c)
    {x : unitInterval} (hxa : (m : ℝ) * a / (m - k : ℕ) < (x : ℝ))
    (hxb : (x : ℝ) < ((m : ℝ) * b - k) / (m - k : ℕ)) :
    |bernsteinKantorovichMap m k hm f x - f x| ≤
      ‖f - ContinuousMap.const unitInterval c‖ *
        (Real.exp (-((m - k : ℕ) : ℝ) * bernoulliKL x ((m : ℝ) * a / (m - k : ℕ))) +
          Real.exp (-((m - k : ℕ) : ℝ) * bernoulliKL x (((m : ℝ) * b - k) / (m - k : ℕ)))) :=
  abs_shiftedBinomialMap_sub_le_exp_bernoulliKL hm
    (TauCeti.Probability.irwinHallMeasure k) (irwinHallMeasure_Icc k) ha hb c f hf hxa hxb

end unitInterval
end
