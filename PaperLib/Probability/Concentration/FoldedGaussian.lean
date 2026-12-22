module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Concentration.GaussianLinearForm
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sub-Gaussian Concentration for Folded Gaussians and Empirical L1 Norms

This module proves (under standard Lean axioms) that a centered folded real Gaussian
$|X| - \sqrt{2 v / \pi}$ (where $X \sim \mathcal{N}(0, v)$) has a sub-Gaussian moment-generating
function with variance proxy $2 v$, and deduces non-asymptotic lower-tail concentration bounds for
the empirical $\ell_1$ norm $n^{-1} \sum_{i \in \iota} |X_i|$ of i.i.d.\ centered Gaussians.

## Main declarations

- **Centered folded Gaussian sub-Gaussian MGF**:
  `ProbabilityTheory.hasSubgaussianMGF_abs_sub_gaussianReal`,
  `ProbabilityTheory.HasLaw.hasSubgaussianMGF_abs_sub_gaussianReal`.
- **Empirical $\ell_1$-norm concentration for i.i.d. centered Gaussians**:
  `ProbabilityTheory.measureReal_inv_card_sum_abs_le_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.inv_card_sum_abs_ge_probReal_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.inv_card_sum_abs_ge_sqrt_log_probReal_of_hasLaw_gaussianReal`.
- **Non-vacuity and degenerate witnesses**:
  `ProbabilityTheory.foldedGaussian_stdNormal_witness`,
  `ProbabilityTheory.foldedGaussian_zeroVar_witness`.

## References

* Antônio H. Ribeiro, Dave Zachariah, Francis Bach, Thomas B. Schön, *Regularization properties
  of adversarially-trained linear regression*, arXiv:2310.10807 (2023) (source licensed under CC
  BY 4.0).
-/

public section

open Filter MeasureTheory Real
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Sub-Gaussian MGF of a Centered Folded Gaussian -/

section CenteredFoldedGaussian

private lemma integrable_exp_mul_abs_gaussianReal (v : ℝ≥0) (s : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (s * |x|)) (gaussianReal 0 v) := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (s * x) + Real.exp (-s * x))
      (gaussianReal 0 v) :=
    (integrable_exp_mul_gaussianReal (μ := 0) (v := v) s).add
      (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-s))
  refine Integrable.mono' hint (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

private lemma integrable_exp_mul_abs_sub_const_gaussianReal (v : ℝ≥0) (m t : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (t * (|x| - m))) (gaussianReal 0 v) := by
  have heq : (fun x : ℝ ↦ Real.exp (t * (|x| - m))) =
      fun x : ℝ ↦ Real.exp (-t * m) * Real.exp (t * |x|) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact (integrable_exp_mul_abs_gaussianReal v t).const_mul _

private lemma hasSubgaussianMGF_abs_sub_id_gaussianReal (v : ℝ≥0) :
    HasSubgaussianMGF (fun x : ℝ ↦ |x| - √(2 * v / π)) (2 * v) (gaussianReal 0 v) := by
  let ν : Measure ℝ := gaussianReal 0 v
  let m : ℝ := √(2 * v / π)
  refine ⟨fun t ↦ integrable_exp_mul_abs_sub_const_gaussianReal v m t, fun t ↦ ?_⟩
  have hm : ∫ y, |y| ∂ν = m := TauCeti.Probability.integral_abs_gaussianReal v
  have habs_int : Integrable (fun y : ℝ ↦ |y|) ν :=
    TauCeti.Probability.integrable_abs_gaussianReal 0 v
  have hjensen : ∀ x : ℝ,
      Real.exp (t * (|x| - m)) ≤ ∫ y, Real.exp (t * (|x| - |y|)) ∂ν := by
    intro x
    have hf_int : Integrable (fun y : ℝ ↦ t * (|x| - |y|)) ν :=
      ((integrable_const |x|).sub habs_int).const_mul t
    have hgf_int : Integrable (fun y : ℝ ↦ Real.exp (t * (|x| - |y|))) ν :=
      integrable_exp_mul_abs_sub_const_gaussianReal v |x| (-t) |>.congr
        (ae_of_all _ fun y ↦ by dsimp only; rw [show -t * (|y| - |x|) = t * (|x| - |y|) by ring])
    have hmean : ∫ y, t * (|x| - |y|) ∂ν = t * (|x| - m) := by
      rw [integral_const_mul, integral_sub (integrable_const |x|) habs_int,
        integral_const, probReal_univ, one_smul, hm]
    have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all ν fun _ ↦ Set.mem_univ _) hf_int hgf_int
    simpa only [Function.comp_def, hmean] using hj
  have hprod_int1 : Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (|p.1| - |p.2|)))
      (ν.prod ν) := by
    have heq : (fun p : ℝ × ℝ ↦ Real.exp (t * (|p.1| - |p.2|))) =
        fun p : ℝ × ℝ ↦ Real.exp (t * |p.1|) * Real.exp (-t * |p.2|) := by
      ext p
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact (integrable_exp_mul_abs_gaussianReal v t).mul_prod
      (integrable_exp_mul_abs_gaussianReal v (-t))
  have hprod_int2 : Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * (|p.2| - |p.1|)))
      (ν.prod ν) := by
    simpa [Function.comp_def] using hprod_int1.swap
  have hcosh_abs_int : Integrable (fun p : ℝ × ℝ ↦ Real.cosh (t * (|p.1| - |p.2|)))
      (ν.prod ν) := by
    have heq : (fun p : ℝ × ℝ ↦ Real.cosh (t * (|p.1| - |p.2|))) =
        fun p : ℝ × ℝ ↦
          (Real.exp (t * (|p.1| - |p.2|)) + Real.exp (t * (|p.2| - |p.1|))) / 2 := by
      ext p
      rw [Real.cosh_eq]
      congr 2
      ring_nf
    rw [heq]
    exact (hprod_int1.add hprod_int2).div_const 2
  have hprod_exp_pos : Integrable (fun p : ℝ × ℝ ↦ Real.exp (t * p.1) * Real.exp (-t * p.2))
      (ν.prod ν) :=
    (integrable_exp_mul_gaussianReal (μ := 0) (v := v) t).mul_prod
      (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-t))
  have hprod_exp_neg : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-t * p.1) * Real.exp (t * p.2))
      (ν.prod ν) :=
    (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-t)).mul_prod
      (integrable_exp_mul_gaussianReal (μ := 0) (v := v) t)
  have hcosh_diff_int : Integrable (fun p : ℝ × ℝ ↦ Real.cosh (t * (p.1 - p.2)))
      (ν.prod ν) := by
    have heq : (fun p : ℝ × ℝ ↦ Real.cosh (t * (p.1 - p.2))) =
        fun p : ℝ × ℝ ↦
          (Real.exp (t * p.1) * Real.exp (-t * p.2) +
            Real.exp (-t * p.1) * Real.exp (t * p.2)) / 2 := by
      ext p
      rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring_nf
    rw [heq]
    exact (hprod_exp_pos.add hprod_exp_neg).div_const 2
  have hsym : ∫ p : ℝ × ℝ, Real.exp (t * (|p.1| - |p.2|)) ∂(ν.prod ν) =
      ∫ p : ℝ × ℝ, Real.cosh (t * (|p.1| - |p.2|)) ∂(ν.prod ν) := by
    have hswap : ∫ p : ℝ × ℝ, Real.exp (t * (|p.2| - |p.1|)) ∂(ν.prod ν) =
        ∫ p : ℝ × ℝ, Real.exp (t * (|p.1| - |p.2|)) ∂(ν.prod ν) := by
      simpa using integral_prod_swap (μ := ν) (ν := ν)
        (fun p : ℝ × ℝ ↦ Real.exp (t * (|p.1| - |p.2|)))
    have havg : ∫ p : ℝ × ℝ, Real.cosh (t * (|p.1| - |p.2|)) ∂(ν.prod ν) =
        (∫ p : ℝ × ℝ, Real.exp (t * (|p.1| - |p.2|)) ∂(ν.prod ν) +
          ∫ p : ℝ × ℝ, Real.exp (t * (|p.2| - |p.1|)) ∂(ν.prod ν)) / 2 := by
      have heq : (fun p : ℝ × ℝ ↦ Real.cosh (t * (|p.1| - |p.2|))) =
          fun p : ℝ × ℝ ↦
            (Real.exp (t * (|p.1| - |p.2|)) + Real.exp (t * (|p.2| - |p.1|))) / 2 := by
        ext p
        rw [Real.cosh_eq]
        congr 2
        ring_nf
      rw [heq, integral_div, integral_add hprod_int1 hprod_int2]
    rw [havg, hswap]
    ring
  have hmgf_eval : ∫ p : ℝ × ℝ, Real.cosh (t * (p.1 - p.2)) ∂(ν.prod ν) =
      Real.exp (((2 * v : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
    have heq : (fun p : ℝ × ℝ ↦ Real.cosh (t * (p.1 - p.2))) =
        fun p : ℝ × ℝ ↦
          (Real.exp (t * p.1) * Real.exp (-t * p.2) +
            Real.exp (-t * p.1) * Real.exp (t * p.2)) / 2 := by
      ext p
      rw [Real.cosh_eq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring_nf
    rw [heq, integral_div, integral_add hprod_exp_pos hprod_exp_neg,
      integral_prod_mul (fun x ↦ Real.exp (t * x)) (fun y ↦ Real.exp (-t * y)),
      integral_prod_mul (fun x ↦ Real.exp (-t * x)) (fun y ↦ Real.exp (t * y))]
    have hpos : ∫ x : ℝ, Real.exp (t * x) ∂ν = Real.exp ((v : ℝ) * t ^ 2 / 2) := by
      have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
      simpa [mgf] using hmgf
    have hneg : ∫ x : ℝ, Real.exp (-t * x) ∂ν = Real.exp ((v : ℝ) * t ^ 2 / 2) := by
      have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) (-t)
      simpa [mgf] using hmgf
    rw [hpos, hneg, ← Real.exp_add]
    have hexp : (v : ℝ) * t ^ 2 / 2 + (v : ℝ) * t ^ 2 / 2 =
        ((2 * v : ℝ≥0) : ℝ) * t ^ 2 / 2 := by
      push_cast
      ring
    rw [hexp]
    ring
  calc
    mgf (fun x : ℝ ↦ |x| - m) ν t
        = ∫ x : ℝ, Real.exp (t * (|x| - m)) ∂ν := rfl
    _ ≤ ∫ x : ℝ, ∫ y : ℝ, Real.exp (t * (|x| - |y|)) ∂ν ∂ν :=
        integral_mono (integrable_exp_mul_abs_sub_const_gaussianReal v m t)
          hprod_int1.integral_prod_left hjensen
    _ = ∫ p : ℝ × ℝ, Real.exp (t * (|p.1| - |p.2|)) ∂(ν.prod ν) :=
        (integral_prod _ hprod_int1).symm
    _ = ∫ p : ℝ × ℝ, Real.cosh (t * (|p.1| - |p.2|)) ∂(ν.prod ν) := hsym
    _ ≤ ∫ p : ℝ × ℝ, Real.cosh (t * (p.1 - p.2)) ∂(ν.prod ν) := by
        refine integral_mono hcosh_abs_int hcosh_diff_int fun p ↦ ?_
        rw [Real.cosh_le_cosh, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub p.1 p.2) (abs_nonneg t)
    _ = Real.exp (((2 * v : ℝ≥0) : ℝ) * t ^ 2 / 2) := hmgf_eval

/-- **Centered folded Gaussian sub-Gaussian MGF**: if $X$ has centered real Gaussian law
`gaussianReal 0 v` under `μ`, then `|X| - √(2 * v / π)` has a sub-Gaussian moment-generating
function with variance proxy `2 * v`. -/
theorem hasSubgaussianMGF_abs_sub_gaussianReal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) :
    HasSubgaussianMGF (fun ω ↦ |X ω| - √(2 * v / π)) (2 * v) μ := by
  refine HasSubgaussianMGF.of_map (X := fun x : ℝ ↦ |x| - √(2 * v / π)) hX.aemeasurable ?_
  rw [hX.map_eq]
  exact hasSubgaussianMGF_abs_sub_id_gaussianReal v

/-- Dot-notation alias for `hasSubgaussianMGF_abs_sub_gaussianReal`. -/
theorem HasLaw.hasSubgaussianMGF_abs_sub_gaussianReal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) :
    HasSubgaussianMGF (fun ω ↦ |X ω| - √(2 * v / π)) (2 * v) μ :=
  ProbabilityTheory.hasSubgaussianMGF_abs_sub_gaussianReal hX

end CenteredFoldedGaussian

/-! ### 2. Empirical L1-Norm Concentration for I.I.D. Centered Gaussians -/

section EmpiricalL1Concentration

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype ι] [Nonempty ι]

/-- **Lower-tail concentration for the empirical $\ell_1$ norm of i.i.d. centered Gaussians**:
if `(X i)_{i ∈ ι}` are mutually independent with common law `gaussianReal 0 v` (`v > 0`), then for
every `t ≥ 0`,
`μ.real {ω | (Fintype.card ι : ℝ)⁻¹ * ∑ i, |X i ω| ≤ √(2 * v / π) - t} ≤`
`exp (-Fintype.card ι * t ^ 2 / (4 * v))`. -/
theorem measureReal_inv_card_sum_abs_le_of_hasLaw_gaussianReal
    {X : ι → Ω → ℝ} (hindep : iIndepFun X μ) {v : ℝ≥0} (hv : 0 < v)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 v) μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | (Fintype.card ι : ℝ)⁻¹ * ∑ i, |X i ω| ≤ √(2 * v / π) - t} ≤
      Real.exp (-Fintype.card ι * t ^ 2 / (4 * v)) := by
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  let m : ℝ := √(2 * v / π)
  let Z : ι → Ω → ℝ := fun i ω ↦ -(|X i ω| - m)
  have hZ_indep : iIndepFun Z μ :=
    hindep.comp (fun _ x ↦ -(|x| - m))
      fun _ ↦ (continuous_abs.sub continuous_const).neg.measurable
  have hZ_sub : ∀ i ∈ (Finset.univ : Finset ι), HasSubgaussianMGF (Z i) (2 * v) μ := fun i _ ↦
    (hX i).hasSubgaussianMGF_abs_sub_gaussianReal.neg
  have hsum_sub := HasSubgaussianMGF.sum_of_iIndepFun hZ_indep hZ_sub
  have hset : {ω | n⁻¹ * ∑ i, |X i ω| ≤ m - t} = {ω | n * t ≤ ∑ i, Z i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Z, neg_sub, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    constructor <;> intro h
    · have hmul : n * (n⁻¹ * ∑ i, |X i ω|) ≤ n * (m - t) :=
        mul_le_mul_of_nonneg_left h hn_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
      linarith
    · have hmul : ∑ i, |X i ω| ≤ n * (m - t) := by linarith
      have hinv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hn_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at hinv
  rw [hset]
  have htail := hsum_sub.measure_ge_le (mul_nonneg hn_pos.le ht)
  have hproxy_eq :
      -((n * t) ^ 2) / (2 * ((∑ _ : ι, (2 * v) : ℝ≥0) : ℝ)) = -n * t ^ 2 / (4 * (v : ℝ)) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_ofNat]
    change -((n * t) ^ 2) / (2 * (n * (2 * (v : ℝ)))) = -n * t ^ 2 / (4 * (v : ℝ))
    field_simp [hn_pos.ne', hv_pos.ne']
    ring
  simpa only [neg_div, neg_mul] using
    htail.trans_eq (by congr 1; simpa [neg_div, neg_mul] using hproxy_eq)

/-- **High-probability lower bound for the empirical $\ell_1$ norm of i.i.d. centered Gaussians**:
under the hypotheses of `measureReal_inv_card_sum_abs_le_of_hasLaw_gaussianReal`, for every
`t ≥ 0`,
`1 - exp (-Fintype.card ι * t ^ 2 / (4 * v)) ≤`
`μ.real {ω | √(2 * v / π) - t ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, |X i ω|}`. -/
theorem inv_card_sum_abs_ge_probReal_of_hasLaw_gaussianReal
    {X : ι → Ω → ℝ} (hindep : iIndepFun X μ) {v : ℝ≥0} (hv : 0 < v)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 v) μ) {t : ℝ} (ht : 0 ≤ t) :
    1 - Real.exp (-Fintype.card ι * t ^ 2 / (4 * v)) ≤
      μ.real {ω | √(2 * v / π) - t ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, |X i ω|} := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  let A : Ω → ℝ := fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i, |X i ω|
  let b : ℝ := √(2 * v / π) - t
  have hA_meas : AEMeasurable A μ :=
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      continuous_abs.measurable.comp_aemeasurable (hX i).aemeasurable).const_mul _
  have hnull : NullMeasurableSet {ω | A ω < b} μ := hA_meas.nullMeasurable measurableSet_Iio
  have hcompl : {ω | b ≤ A ω} = {ω | A ω < b}ᶜ := by
    ext ω
    simp [not_lt]
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull]
  have hsub : {ω | A ω < b} ⊆ {ω | A ω ≤ b} := fun _ (hω : _ < _) ↦ hω.le
  have hle := (measureReal_mono hsub (measure_ne_top μ _)).trans
    (measureReal_inv_card_sum_abs_le_of_hasLaw_gaussianReal hindep hv hX ht)
  linarith

/-- **Confidence-level lower bound for the empirical $\ell_1$ norm of i.i.d. centered Gaussians**:
for `v > 0` and `0 < γ ≤ 1`,
`1 - γ ≤ μ.real {ω | √(2 * v / π) - 2 * √v * √(log (1 / γ) / |ι|) ≤ |ι|⁻¹ * ∑ i, |X i ω|}`. -/
theorem inv_card_sum_abs_ge_sqrt_log_probReal_of_hasLaw_gaussianReal
    {X : ι → Ω → ℝ} (hindep : iIndepFun X μ) {v : ℝ≥0} (hv : 0 < v)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 v) μ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    1 - γ ≤
      μ.real {ω | √(2 * v / π) - 2 * √v * √(Real.log (1 / γ) / Fintype.card ι) ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, |X i ω|} := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr hv
  have hlog_nn : 0 ≤ Real.log (1 / γ) := Real.log_nonneg ((one_le_div hγ0).mpr hγ1)
  have hrad_nn : 0 ≤ Real.log (1 / γ) / Fintype.card ι := div_nonneg hlog_nn hn_pos.le
  let t : ℝ := 2 * √v * √(Real.log (1 / γ) / Fintype.card ι)
  have ht : 0 ≤ t := by positivity
  have hexp_eq : Real.exp (-Fintype.card ι * t ^ 2 / (4 * v)) = γ := by
    have ht_sq : t ^ 2 = 4 * (v : ℝ) * (Real.log (1 / γ) / Fintype.card ι) := by
      dsimp only [t]
      rw [mul_pow, mul_pow, Real.sq_sqrt hv_pos.le, Real.sq_sqrt hrad_nn]
      ring
    rw [ht_sq]
    have hpow_eq : -Fintype.card ι * (4 * (v : ℝ) * (Real.log (1 / γ) / Fintype.card ι)) /
        (4 * (v : ℝ)) = Real.log γ := by
      rw [one_div, Real.log_inv]
      field_simp [hn_pos.ne', hv_pos.ne']
    rw [hpow_eq, Real.exp_log hγ0]
  simpa only [hexp_eq] using
    inv_card_sum_abs_ge_probReal_of_hasLaw_gaussianReal hindep hv hX ht

end EmpiricalL1Concentration

/-! ### 3. Non-Vacuity and Degenerate Witnesses -/

section Witnesses

/-- **Standard normal folded Gaussian witness**: on `(ℝ, gaussianReal 0 1)` and on the two-sample
product `(Fin 2 → ℝ, Measure.pi fun _ ↦ gaussianReal 0 1)`, the hypotheses and concentration
bounds are non-vacuous. -/
theorem foldedGaussian_stdNormal_witness :
    HasSubgaussianMGF (fun x : ℝ ↦ |x| - √(2 / π)) 2 (gaussianReal 0 1) ∧
      (∫ x : ℝ, |x| ∂gaussianReal 0 1 = √(2 / π)) ∧
      (∀ t : ℝ, 0 ≤ t →
        (gaussianReal 0 1).real {x : ℝ | |x| ≤ √(2 / π) - t} ≤ Real.exp (-t ^ 2 / 4)) ∧
      (∀ t : ℝ, 0 ≤ t →
        1 - Real.exp (-t ^ 2 / 2) ≤
          (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).real
            {ω : Fin 2 → ℝ | √(2 / π) - t ≤ (2 : ℝ)⁻¹ * ∑ i : Fin 2, |ω i|}) := by
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hsub : HasSubgaussianMGF (fun x : ℝ ↦ |x| - √(2 / π)) 2 (gaussianReal 0 1) := by
    simpa using hlaw.hasSubgaussianMGF_abs_sub_gaussianReal
  have hmean : ∫ x : ℝ, |x| ∂gaussianReal 0 1 = √(2 / π) := by
    simpa using TauCeti.Probability.integral_abs_gaussianReal 1
  refine ⟨hsub, hmean, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := measureReal_inv_card_sum_abs_le_of_hasLaw_gaussianReal
      (ι := Unit) (μ := gaussianReal 0 1) (X := fun _ x ↦ x)
      (iIndepFun.of_subsingleton) zero_lt_one (fun _ ↦ hlaw) ht
    simpa using h1
  · let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    have hindep : iIndepFun (fun i (ω : Fin 2 → ℝ) ↦ ω i) P :=
      iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    have hX : ∀ i : Fin 2, HasLaw (fun ω : Fin 2 → ℝ ↦ ω i) (gaussianReal 0 1) P := fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    have h2 := inv_card_sum_abs_ge_probReal_of_hasLaw_gaussianReal hindep zero_lt_one hX ht
    have hexp : -(Fintype.card (Fin 2) : ℝ) * t ^ 2 / (4 * ((1 : ℝ≥0) : ℝ)) = -t ^ 2 / 2 := by
      simp only [Fintype.card_fin, Nat.cast_ofNat, NNReal.coe_one, mul_one]
      ring
    rw [hexp] at h2
    simpa [P] using h2

/-- **Degenerate zero-variance folded Gaussian witness**: on `(ℝ, gaussianReal 0 0)`, `|x|` is
`0`-sub-Gaussian, vanishes almost everywhere, and gives zero mass to `{x | t ≤ |x|}` for every
`t > 0`. -/
theorem foldedGaussian_zeroVar_witness :
    HasSubgaussianMGF (fun x : ℝ ↦ |x|) 0 (gaussianReal 0 0) ∧
      ((fun x : ℝ ↦ |x|) =ᵐ[gaussianReal 0 0] 0) ∧
      ∀ {t : ℝ}, 0 < t → (gaussianReal 0 0).real {x : ℝ | t ≤ |x|} = 0 := by
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 0) (gaussianReal 0 0) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hsub : HasSubgaussianMGF (fun x : ℝ ↦ |x|) 0 (gaussianReal 0 0) := by
    simpa using hlaw.hasSubgaussianMGF_abs_sub_gaussianReal
  refine ⟨hsub, hsub.ae_eq_zero_of_hasSubgaussianMGF_zero, fun {t} ht ↦ ?_⟩
  have hnull : gaussianReal 0 0 {x : ℝ | t ≤ |x|} = 0 := by
    rw [gaussianReal_zero_var,
      Measure.dirac_apply' _ (measurableSet_le measurable_const continuous_abs.measurable)]
    simp [ht.not_ge]
  rw [Measure.real, hnull]
  simp

end Witnesses

end ProbabilityTheory
