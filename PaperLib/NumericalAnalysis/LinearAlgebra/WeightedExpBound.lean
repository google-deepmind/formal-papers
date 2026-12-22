module

public import PaperLib.NumericalAnalysis.LinearAlgebra.ExpGammaBounds
public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedExpVariational
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Moments.Pi

/-!
# Small-Ball Upper Bound for Weighted Sums of Independent Exponential Variables

Under standard Lean axioms, this module proves the Székely–Bakirov small-ball probability bound
for convex combinations of independent unit-rate exponential random variables `E_i ~ Exp(1)`:
for every finite family `(E_i)_{i ∈ ι}` of mutually independent unit-rate exponential variables,
nonnegative weights `w_i ≥ 0` summing to `1`, and threshold `0 < α ≤ 1 / 2`,

`P(∑ i, w i * E i ≤ α) ≤ 1 - Real.exp (-α) ≤ α`.

The proof proceeds by strong induction on the dimension `n`, building on
`PaperLib.NumericalAnalysis.LinearAlgebra.ExpGammaBounds` and
`PaperLib.NumericalAnalysis.LinearAlgebra.WeightedExpVariational`:
1. **Case analysis via the variational two-value theorem (`SmallBallCases`)**:
   - Dropping zero-weight coordinates by induction.
   - Handling `∀ i, w_i ≤ 1 / 5` by the Chernoff/MGF bound and concavity of `log(1 + t x)`.
   - Handling a positive simplex maximizer with `max_i w_i > 1 / 5` via
     `ProbabilityTheory.exists_two_val_maximizer_weighted_exp`: reducing `b ≤ 1 - α` to `n = 2`
     via `ProbabilityTheory.regularizedGamma_natCast_mul_le`, and bounding `b > 1 - α` via a
     pointwise tangent inequality and `L²` Cauchy–Schwarz expectation of `(1 - Y)_+`.
2. **Public theorems (`MainTheorems`)**: `Measure.pi` and `iIndepFun` forms (for `≤` and `<`,
   bounded by `1 - exp(-α)` and `α`), plus `n = 1` equality and `n = 2` uniform `(1 / 2, 1 / 2)`
   sharpness and threshold-failure witnesses.

## Main declarations

- `ProbabilityTheory.measureReal_sum_weighted_exp_le`,
  `ProbabilityTheory.measureReal_sum_weighted_exp_lt_le`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_weighted_exp_le`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_weighted_exp_lt_le`,
  `ProbabilityTheory.measureReal_sum_weighted_exp_le_self`,
  `ProbabilityTheory.measureReal_sum_weighted_exp_lt_le_self`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_weighted_exp_le_self`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_weighted_exp_lt_le_self`,
  `ProbabilityTheory.measureReal_weighted_exp_fin_one_eq`,
  `ProbabilityTheory.measureReal_weighted_exp_fin_two_uniform_lt`,
  `ProbabilityTheory.exists_weighted_exp_fin_two_uniform_gt_one_sub_exp`.

## References

* Noah Amsel, Pratyush Avi, Tyler Chen, Feyza Duman Keles, Chinmay Hegde, et al., *Query
  Efficient Structured Matrix Learning*, arXiv:2507.19290 (2026) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Filter Set Real
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Small-ball cases and inductive proof on `Fin n` -/

section SmallBallCases

private lemma one_sub_exp_neg_le_self (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

private lemma measureReal_sum_weighted_exp_le_of_le_one_fifth {n : ℕ}
    {w : Fin n → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    (hw_le : ∀ i, w i ≤ 1 / 5) {α : ℝ} (hα_pos : 0 < α) (hα_half : α ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | ∑ i, w i * x i ≤ α} ≤
      1 - Real.exp (-α) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ expMeasure 1
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let t : ℝ := 5 * (1 / α - 1)
  have ht_pos : 0 < t := by
    have : 1 < 1 / α := (one_lt_div hα_pos).mpr (by linarith)
    dsimp [t]; linarith
  have hint : Integrable (fun x : Fin n → ℝ ↦ Real.exp (-t * ∑ i, w i * x i)) μ := by
    have hmem : -t ∈ integrableExpSet (fun x : Fin n → ℝ ↦ ∑ i, w i * x i) μ := by
      rw [TauCeti.integrableExpSet_sum_pi (μ := fun _ : Fin n ↦ expMeasure 1)
        (fun i u ↦ w i * u), Set.mem_iInter]
      intro i
      change Integrable (fun u : ℝ ↦ Real.exp (-t * (w i * u))) (expMeasure 1)
      have hr : -t * w i < 1 := by
        have hmul : 0 ≤ t * w i := mul_nonneg ht_pos.le (hw_nn i)
        linarith
      have heq : (fun u : ℝ ↦ Real.exp (-t * (w i * u))) =
          fun u ↦ Real.exp ((-t * w i) * u) :=
        funext fun u ↦ congrArg Real.exp (by ring)
      rw [heq]
      exact (TauCeti.Probability.integrable_exp_mul_expMeasure_iff (r := 1) one_pos
        (t := -t * w i)).mpr hr
    exact hmem
  have hchern := measure_le_le_exp_mul_mgf (μ := μ) (X := fun x : Fin n → ℝ ↦ ∑ i, w i * x i)
    (t := -t) α (neg_nonpos.mpr ht_pos.le) hint
  have hmgf_sum : mgf (fun x : Fin n → ℝ ↦ ∑ i, w i * x i) μ (-t) =
      ∏ i : Fin n, (1 + t * w i)⁻¹ := by
    rw [TauCeti.mgf_sum_pi (μ := fun _ : Fin n ↦ expMeasure 1) (fun i u ↦ w i * u) (-t)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : mgf (fun u : ℝ ↦ w i * u) (expMeasure 1) (-t) =
        mgf id (expMeasure 1) (-t * w i) := by
      simp only [mgf, id_eq]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      exact congrArg Real.exp (by ring)
    have hr : -t * w i < 1 := by
      have hmul : 0 ≤ t * w i := mul_nonneg ht_pos.le (hw_nn i)
      linarith
    rw [h1, TauCeti.Probability.mgf_id_expMeasure one_pos hr, one_div]
    congr 1; ring
  have hlog_sum : 5 * Real.log (1 + t / 5) ≤ ∑ i : Fin n, Real.log (1 + t * w i) := by
    have hconc := strictConcaveOn_log_Ioi.concaveOn
    have hpt : ∀ i : Fin n, 5 * w i * Real.log (1 + t / 5) ≤ Real.log (1 + t * w i) := fun i ↦ by
      have h0 : 0 ≤ 1 - 5 * w i := by linarith [hw_le i]
      have h1 : 0 ≤ 5 * w i := by linarith [hw_nn i]
      have hs : (1 - 5 * w i) + 5 * w i = 1 := by ring
      have hmem1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := by simp
      have hmem2 : 1 + t / 5 ∈ Ioi (0 : ℝ) := by dsimp [Ioi]; positivity
      have hle := hconc.2 hmem1 hmem2 h0 h1 hs
      simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hle
      have hcomb : (1 - 5 * w i) * 1 + (5 * w i) * (1 + t / 5) = 1 + t * w i := by ring
      rwa [hcomb] at hle
    calc 5 * Real.log (1 + t / 5)
        = ∑ i : Fin n, 5 * w i * Real.log (1 + t / 5) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hw_sum, mul_one]
      _ ≤ ∑ i : Fin n, Real.log (1 + t * w i) := Finset.sum_le_sum fun i _ ↦ hpt i
  have hprod_ge : (1 + t / 5) ^ 5 ≤ ∏ i : Fin n, (1 + t * w i) := by
    have h1 : Real.log ((1 + t / 5) ^ 5) ≤ Real.log (∏ i : Fin n, (1 + t * w i)) := by
      rw [Real.log_pow, Real.log_prod fun i _ ↦ by
        have : 0 ≤ t * w i := mul_nonneg ht_pos.le (hw_nn i); linarith]
      simpa using hlog_sum
    have hpos_l : 0 < (1 + t / 5) ^ 5 := by positivity
    have hpos_r : 0 < ∏ i : Fin n, (1 + t * w i) :=
      Finset.prod_pos fun i _ ↦ by have : 0 ≤ t * w i := mul_nonneg ht_pos.le (hw_nn i); linarith
    exact (Real.log_le_log_iff hpos_l hpos_r).mp h1
  have hprod_inv : ∏ i : Fin n, (1 + t * w i)⁻¹ ≤ ((1 + t / 5) ^ 5)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    exact inv_anti₀ (by positivity) hprod_ge
  have h1t5 : 1 + t / 5 = α⁻¹ := by
    dsimp [t]; field_simp [hα_pos.ne']; ring
  have hta : -(-t) * α = 5 * (1 - α) := by
    dsimp [t]; field_simp [hα_pos.ne']
  have hexp_eq : Real.exp (-(-t) * α) * ((1 + t / 5) ^ 5)⁻¹ = (α * Real.exp (1 - α)) ^ 5 := by
    have hpow_inv : ((1 + t / 5) ^ 5)⁻¹ = α ^ 5 := by
      rw [h1t5, inv_pow, inv_inv]
    have hexp5 : Real.exp (5 * (1 - α)) = Real.exp (1 - α) ^ 5 := by
      rw [show (5 : ℝ) * (1 - α) = ((5 : ℕ) : ℝ) * (1 - α) by norm_num, exp_natCast_mul]
    rw [hta, hpow_inv, hexp5, mul_pow, mul_comm (α ^ 5)]
  calc μ.real {x | ∑ i, w i * x i ≤ α}
      ≤ Real.exp (-(-t) * α) * mgf (fun x : Fin n → ℝ ↦ ∑ i, w i * x i) μ (-t) := hchern
    _ = Real.exp (-(-t) * α) * ∏ i : Fin n, (1 + t * w i)⁻¹ := by rw [hmgf_sum]
    _ ≤ Real.exp (-(-t) * α) * ((1 + t / 5) ^ 5)⁻¹ :=
        mul_le_mul_of_nonneg_left hprod_inv (Real.exp_pos _).le
    _ = (α * Real.exp (1 - α)) ^ 5 := hexp_eq
    _ ≤ 1 - Real.exp (-α) := Real.pow_five_alpha_exp_le_one_sub_exp hα_pos hα_half

private lemma measureReal_sum_weighted_exp_two_le {a b α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hα_pos : 0 < α) (hα_half : α ≤ 1 / 2) :
    (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real {x | ∑ i, ![b, a] i * x i ≤ α} ≤
      1 - Real.exp (-α) := by
  have hbound_ordered : ∀ {u v : ℝ}, 0 < u → u ≤ v → u + v = 1 →
      (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real {x | ∑ i, ![u, v] i * x i ≤ α} ≤
        1 - Real.exp (-α) := by
    intro u v hu huv huv_sum
    have hv : 0 < v := hu.trans_le huv
    rcases huv.eq_or_lt with rfl | huv_lt
    · have hu_eq : u = 1 / 2 := by linarith
      rw [hu_eq, measureReal_two_exp_eq_self (by norm_num) hα_pos.le]
      let k : ℝ → ℝ := fun x ↦ (1 + 2 * x) * Real.exp (-x) - 1
      have hk_deriv : ∀ x : ℝ, HasDerivAt k ((1 - 2 * x) * Real.exp (-x)) x := fun x ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id' x).const_mul 2)
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_id' x).neg.exp
        exact ((h1.fun_mul h2).fun_sub (hasDerivAt_const x (1 : ℝ))).congr_deriv (by ring)
      have hk_mono : MonotoneOn k (Icc (0 : ℝ) (1 / 2)) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
          (fun x _ ↦ (hk_deriv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hk_deriv x).hasDerivWithinAt) fun x hx ↦ by
          have hx' : x ∈ Ioo (0 : ℝ) (1 / 2) := by simpa only [interior_Icc] using hx
          exact mul_nonneg (by linarith [hx'.2]) (Real.exp_pos _).le
      have hk0 : k 0 ≤ k α := hk_mono ⟨le_rfl, by norm_num⟩ ⟨hα_pos.le, hα_half⟩ hα_pos.le
      have hk_zero : k 0 = 0 := by simp [k]
      rw [hk_zero] at hk0
      dsimp [k] at hk0
      have hexp_eq : Real.exp (-α / (1 / 2 : ℝ)) = Real.exp (-α) * Real.exp (-α) := by
        rw [← Real.exp_add]; congr 1; ring
      have hdiv_eq : α / (1 / 2 : ℝ) = 2 * α := by ring
      rw [hdiv_eq, hexp_eq]
      nlinarith [Real.exp_pos (-α)]
    · rw [measureReal_two_exp_eq_of_lt hu huv_lt hα_pos.le]
      let r : ℝ := u / v
      have hr0 : 0 < r := div_pos hu hv
      have hr1 : r < 1 := (div_lt_one hv).mpr huv_lt
      have hineq := Real.div_sub_exp_div_le_one_sub_exp_div hr0 hr1 hα_pos hα_half
      rw [div_le_iff₀ hr0] at hineq
      have h1v : 1 / v = 1 + r := by
        dsimp [r]; field_simp [hv.ne']; linarith
      have h1u : 1 / u = 1 + 1 / r := by
        dsimp [r]; field_simp [hu.ne', hv.ne']; linarith
      have hexp_v : Real.exp (-α / v) = Real.exp (-α) * Real.exp (-α * r) := by
        rw [← Real.exp_add]; congr 1
        have : -α / v = -α * (1 / v) := by ring
        rw [this, h1v]; ring
      have hexp_u : Real.exp (-α / u) = Real.exp (-α) * Real.exp (-α / r) := by
        rw [← Real.exp_add]; congr 1
        have : -α / u = -α * (1 / u) := by ring
        rw [this, h1u]; ring
      have hsub_pos : 0 < v - u := sub_pos.mpr huv_lt
      have hnum : (v - u) * Real.exp (-α) ≤ v * Real.exp (-α / v) - u * Real.exp (-α / u) := by
        rw [hexp_v, hexp_u]
        have hstep : 1 - r ≤ Real.exp (-α * r) - r * Real.exp (-α / r) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hstep (mul_nonneg (Real.exp_pos (-α)).le hv.le)
        have hL : Real.exp (-α) * v * (1 - r) = (v - u) * Real.exp (-α) := by
          dsimp [r]; field_simp [hv.ne']
        have hR : Real.exp (-α) * v * (Real.exp (-α * r) - r * Real.exp (-α / r)) =
            v * (Real.exp (-α) * Real.exp (-α * r)) -
              u * (Real.exp (-α) * Real.exp (-α / r)) := by
          dsimp [r]; field_simp [hv.ne']
        linarith
      have hdiv : Real.exp (-α) ≤ (v * Real.exp (-α / v) - u * Real.exp (-α / u)) / (v - u) :=
        (le_div_iff₀ hsub_pos).mpr (by linarith)
      linarith
  rcases le_or_gt a b with hab_le | hba_lt
  · have hswap : {x : Fin 2 → ℝ | ∑ i, ![b, a] i * x i ≤ α} =
        {x : Fin 2 → ℝ | ∑ i, ![a, b] (Equiv.swap 0 1 i) * x i ≤ α} := by
      ext x; simp [Fin.sum_univ_two]
    rw [hswap, measureReal_sum_weighted_exp_comp_equiv (Equiv.swap 0 1) ![a, b] α]
    exact hbound_ordered ha hab_le hab
  · exact hbound_ordered hb hba_lt.le (by linarith)

private lemma integral_posPart_one_sub_avg_exp_le {m : ℕ} (hm : 2 ≤ m) :
    ∫ y : Fin m → ℝ, max (1 - (∑ k : Fin m, y k) / m) 0
        ∂(Measure.pi fun _ : Fin m ↦ expMeasure 1) ≤
      Real.exp (-1) := by
  let μ : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ expMeasure 1
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let Y : (Fin m → ℝ) → ℝ := fun y ↦ (∑ k : Fin m, y k) / m
  let Z : (Fin m → ℝ) → ℝ := fun y ↦ 1 - Y y
  have hY_memLp : MemLp Y 2 μ := by
    have hcoord : ∀ k : Fin m, MemLp (fun y : Fin m → ℝ ↦ y k) 2 μ := fun k ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin m ↦ expMeasure 1) k
      exact (TauCeti.Probability.memLp_id_expMeasure one_pos).comp_measurePreserving hmp
    have hsum : MemLp (fun y : Fin m → ℝ ↦ ∑ k : Fin m, y k) 2 μ :=
      memLp_finsetSum Finset.univ fun k _ ↦ hcoord k
    convert hsum.const_mul (m : ℝ)⁻¹ using 1
    ext y; simp [Y, div_eq_mul_inv, mul_comm]
  have hZ_memLp : MemLp Z 2 μ := (memLp_const 1).sub hY_memLp
  have hY_int : Integrable Y μ := hY_memLp.integrable one_le_two
  have hZ_int : Integrable Z μ := hZ_memLp.integrable one_le_two
  have hZ_abs_int : Integrable (fun y ↦ |Z y|) μ := hZ_int.abs
  have hY_mean : ∫ y, Y y ∂μ = 1 := by
    have hcoord : ∀ k : Fin m, Integrable (fun y : Fin m → ℝ ↦ y k) μ := fun k ↦
      ((measurePreserving_eval (fun _ : Fin m ↦ expMeasure 1) k).integrable_comp
        (TauCeti.Probability.memLp_id_expMeasure one_pos |>.integrable one_le_two
          |>.aestronglyMeasurable)).mpr
        ((TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two)
    dsimp [Y]
    rw [integral_div, integral_finsetSum Finset.univ fun k _ ↦ hcoord k]
    have hmean_k : ∀ k : Fin m, ∫ y, y k ∂μ = 1 := fun k ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin m ↦ expMeasure 1) k
      have h1 : ∫ y, y k ∂μ = ∫ x : ℝ, id x ∂(expMeasure 1) := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
          continuous_id.aestronglyMeasurable]
        rfl
      rw [h1]
      exact (TauCeti.Probability.integral_id_expMeasure one_pos).trans inv_one
    simp_rw [hmean_k, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact div_self hm_pos.ne'
  have hZ_mean : ∫ y, Z y ∂μ = 0 := by
    dsimp [Z]
    rw [integral_sub (integrable_const 1) hY_int, integral_const, smul_eq_mul,
      probReal_univ, one_mul, hY_mean, sub_self]
  have hY_var : Var[Y; μ] = (m : ℝ)⁻¹ := by
    have hsum_fn : Y = ∑ k : Fin m, fun y : Fin m → ℝ ↦ (m : ℝ)⁻¹ * y k := by
      ext y; simp [Y, Finset.sum_mul, div_eq_mul_inv, mul_comm]
    rw [hsum_fn, variance_sum_pi (X := fun (_ : Fin m) (t : ℝ) ↦ (m : ℝ)⁻¹ * t)
      (fun _ ↦ (TauCeti.Probability.memLp_id_expMeasure one_pos).const_mul _)]
    have hvk : Var[fun t : ℝ ↦ (m : ℝ)⁻¹ * t; expMeasure 1] = ((m : ℝ)⁻¹) ^ 2 := by
      rw [variance_const_mul]
      have hv1 : Var[fun t : ℝ ↦ t; expMeasure 1] = 1 :=
        (TauCeti.Probability.variance_id_expMeasure (r := 1) one_pos).trans (by norm_num)
      rw [hv1, mul_one]
    have hsum_v : ∑ _ : Fin m, Var[fun t : ℝ ↦ (m : ℝ)⁻¹ * t; expMeasure 1] =
        (m : ℝ) * ((m : ℝ)⁻¹) ^ 2 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hvk]
    rw [hsum_v]
    field_simp [hm_pos.ne']
  have hY_sq : ∫ y, Y y ^ 2 ∂μ = (m : ℝ)⁻¹ + 1 := by
    have h := variance_eq_sub hY_memLp
    rw [hY_var, hY_mean, one_pow] at h
    change (m : ℝ)⁻¹ = (∫ y, Y y ^ 2 ∂μ) - 1 at h
    linarith
  have hZ_sq : ∫ y, Z y ^ 2 ∂μ = (m : ℝ)⁻¹ := by
    have heq : (fun y ↦ Z y ^ 2) = fun y ↦ 1 - 2 * Y y + Y y ^ 2 := by
      ext y; dsimp [Z]; ring
    have h_add : ∫ y, 1 - 2 * Y y + Y y ^ 2 ∂μ =
        (∫ y, 1 - 2 * Y y ∂μ) + ∫ y, Y y ^ 2 ∂μ :=
      integral_add (f := fun y ↦ 1 - 2 * Y y) (g := fun y ↦ Y y ^ 2)
        ((integrable_const (1 : ℝ)).sub (hY_int.const_mul 2)) hY_memLp.integrable_sq
    have h_sub : ∫ y, 1 - 2 * Y y ∂μ =
        (∫ _ : Fin m → ℝ, (1 : ℝ) ∂μ) - ∫ y, 2 * Y y ∂μ :=
      integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun y ↦ 2 * Y y)
        (integrable_const (1 : ℝ)) (hY_int.const_mul 2)
    rw [heq, h_add, h_sub, integral_const, smul_eq_mul, probReal_univ, one_mul,
      integral_const_mul, hY_mean, hY_sq]
    ring
  have hZ_sq_int : Integrable (fun y ↦ |Z y| ^ 2) μ := by
    have heq : (fun y ↦ |Z y| ^ 2) = fun y ↦ Z y ^ 2 := by ext y; exact sq_abs _
    rw [heq]
    exact hZ_memLp.integrable_sq
  have hcs : (∫ y, |Z y| ∂μ) ^ 2 ≤ (m : ℝ)⁻¹ := by
    let c : ℝ := ∫ y, |Z y| ∂μ
    have hpoly : Integrable (fun y ↦ (|Z y| - c) ^ 2) μ := by
      have h1 : (fun y ↦ (|Z y| - c) ^ 2) =
          fun y ↦ |Z y| ^ 2 - 2 * c * |Z y| + c ^ 2 := by ext y; ring
      rw [h1]
      exact (hZ_sq_int.sub (hZ_abs_int.const_mul (2 * c))).add (integrable_const _)
    have hnn : 0 ≤ ∫ y, (|Z y| - c) ^ 2 ∂μ := integral_nonneg fun y ↦ sq_nonneg _
    have hsplit : ∫ y, (|Z y| - c) ^ 2 ∂μ = (∫ y, Z y ^ 2 ∂μ) - c ^ 2 := by
      have h1 : (fun y ↦ (|Z y| - c) ^ 2) =
          fun y ↦ |Z y| ^ 2 - (2 * c) * |Z y| + c ^ 2 := by ext y; ring
      have h2 : ∫ y, |Z y| ^ 2 ∂μ = ∫ y, Z y ^ 2 ∂μ :=
        integral_congr_ae (ae_of_all _ fun y ↦ sq_abs _)
      have h_sub : ∫ y, |Z y| ^ 2 - (2 * c) * |Z y| ∂μ =
          (∫ y, |Z y| ^ 2 ∂μ) - ∫ y, (2 * c) * |Z y| ∂μ :=
        integral_sub (f := fun y ↦ |Z y| ^ 2) (g := fun y ↦ (2 * c) * |Z y|)
          hZ_sq_int (hZ_abs_int.const_mul (2 * c))
      have h_add : ∫ y, |Z y| ^ 2 - (2 * c) * |Z y| + c ^ 2 ∂μ =
          (∫ y, |Z y| ^ 2 - (2 * c) * |Z y| ∂μ) + ∫ _ : Fin m → ℝ, c ^ 2 ∂μ :=
        integral_add (f := fun y ↦ |Z y| ^ 2 - (2 * c) * |Z y|) (g := fun _ ↦ c ^ 2)
          (hZ_sq_int.sub (hZ_abs_int.const_mul (2 * c))) (integrable_const (c ^ 2))
      rw [h1, h_add, h_sub, integral_const_mul, integral_const, smul_eq_mul, probReal_univ,
        one_mul, h2]
      change (∫ y, Z y ^ 2 ∂μ) - 2 * c * c + c ^ 2 = (∫ y, Z y ^ 2 ∂μ) - c ^ 2
      ring
    linarith [hZ_sq]
  have hmax_eq : (fun y ↦ max (Z y) 0) = fun y ↦ (1 / 2 : ℝ) * (Z y + |Z y|) := by
    ext y
    rcases le_total (Z y) 0 with hy | hy
    · rw [max_eq_right hy, abs_of_nonpos hy]; ring
    · rw [max_eq_left hy, abs_of_nonneg hy]; ring
  have hmax_int : ∫ y, max (Z y) 0 ∂μ = (1 / 2 : ℝ) * ∫ y, |Z y| ∂μ := by
    rw [hmax_eq, integral_const_mul, integral_add hZ_int hZ_abs_int, hZ_mean, zero_add]
  have hcs_sqrt : ∫ y, |Z y| ∂μ ≤ (Real.sqrt m)⁻¹ := by
    have hsq_le : (∫ y, |Z y| ∂μ) ^ 2 ≤ ((Real.sqrt m)⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt hm_pos.le]
      exact hcs
    have hpos_rhs : 0 ≤ (Real.sqrt m)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    exact (abs_le_of_sq_le_sq' hsq_le hpos_rhs).2
  have hexp_bd : (1 / 2 : ℝ) * (Real.sqrt m)⁻¹ ≤ Real.exp (-1) := by
    have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hsqrt2 : (2.7182818286 : ℝ) < 2 * Real.sqrt m := by
      have hsq : (2.7182818286 : ℝ) ^ 2 < (2 * Real.sqrt m) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm_pos.le]
        linarith [show (2.7182818286 : ℝ) ^ 2 < 8 by norm_num]
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    have hinv : (2 * Real.sqrt m)⁻¹ ≤ (Real.exp 1)⁻¹ :=
      (inv_strictAnti₀ (Real.exp_pos 1) (he_lt.trans hsqrt2)).le
    rw [Real.exp_neg]
    calc (1 / 2 : ℝ) * (Real.sqrt m)⁻¹ = (2 * Real.sqrt m)⁻¹ := by ring
      _ ≤ (Real.exp 1)⁻¹ := hinv
  have hZ_eq : (fun y : Fin m → ℝ ↦ max (1 - (∑ k : Fin m, y k) / m) 0) = fun y ↦ max (Z y) 0 :=
    rfl
  rw [hZ_eq, hmax_int]
  exact (mul_le_mul_of_nonneg_left hcs_sqrt (by norm_num)).trans hexp_bd

private lemma measureReal_sum_weighted_exp_two_val_le {n : ℕ} (hn : 2 ≤ n)
    {α a b : ℝ} (hα_pos : 0 < α) (hα_half : α ≤ 1 / 2)
    (ha_pos : 0 < a) (ha_lt_b : a < b) (hb_lt1 : b < 1) (hsum : b + ((n - 1 : ℕ) : ℝ) * a = 1)
    {iMax : Fin n} {w : Fin n → ℝ} (hw_eq : ∀ j : Fin n, w j = if j = iMax then b else a) :
    (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | ∑ j, w j * x j ≤ α} ≤
      1 - Real.exp (-α) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hm_eq : (m + 1 - 1 : ℕ) = m := by omega
  rw [hm_eq] at hsum
  have hb_pos : 0 < b := ha_pos.trans ha_lt_b
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let μm : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ expMeasure 1
  have : IsProbabilityMeasure μm := by dsimp only [μm]; infer_instance
  let s : ℝ := (m : ℝ) * a
  have hs_pos : 0 < s := by positivity
  have hbs : b + s = 1 := by simpa [s] using hsum
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 iMax
    have hcomp : w ∘ σ = ![b, a] := by
      ext j
      fin_cases j
      · simp [σ, hw_eq]
      · have hne : σ 1 ≠ iMax := by
          intro h
          have h10 : (1 : Fin 2) = 0 := σ.injective (by simpa [σ] using h)
          exact one_ne_zero h10
        simp [hw_eq, hne]
    rw [← measureReal_sum_weighted_exp_comp_equiv σ w α]
    change (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real {x | ∑ j, (w ∘ σ) j * x j ≤ α} ≤ _
    rw [hcomp]
    exact measureReal_sum_weighted_exp_two_le ha_pos hb_pos
      (by push_cast at hsum; linarith) hα_pos hα_half
  · have hm_ge2 : 2 ≤ m := hm2
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) iMax
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1)
        ((expMeasure 1).prod μm) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ expMeasure 1) iMax
    let S : Set (ℝ × (Fin m → ℝ)) := {p | b * p.1 + ∑ k : Fin m, a * p.2 k ≤ α}
    have hS_meas : MeasurableSet S := measurableSet_le
      ((measurable_const.mul measurable_fst).add
        (Finset.measurable_sum Finset.univ fun k _ ↦
          measurable_const.mul ((measurable_pi_apply k).comp measurable_snd)))
      measurable_const
    have hpre : {x : Fin (m + 1) → ℝ | ∑ j, w j * x j ≤ α} = e ⁻¹' S := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, S]
      rw [Fin.sum_univ_succAbove _ iMax]
      have h0 : w iMax * x iMax = b * (e x).1 := by
        simp [e, hw_eq, MeasurableEquiv.piFinSuccAbove_apply]
      have hrest : ∑ k : Fin m, w (iMax.succAbove k) * x (iMax.succAbove k) =
          ∑ k : Fin m, a * (e x).2 k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hne : iMax.succAbove k ≠ iMax := Fin.succAbove_ne iMax k
        simp [e, hw_eq, hne, MeasurableEquiv.piFinSuccAbove_apply, Fin.removeNth_apply]
      rw [h0, hrest]
    rw [hpre, hmp.measureReal_preimage hS_meas.nullMeasurableSet]
    rcases le_or_gt b (1 - α) with hb_le | hb_gt
    · have hα_le_s : α ≤ s := by linarith
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 iMax
      have hws_list : (b :: List.replicate m a) = List.ofFn (w ∘ σ) := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        rcases i with _ | k
        · simp [σ, hw_eq]
        · simp only [List.length_cons, List.length_replicate, Nat.add_lt_add_iff_right] at hi₁
          have hne : σ ⟨k + 1, by omega⟩ ≠ iMax := by
            intro h
            have heq : (⟨k + 1, by omega⟩ : Fin (m + 1)) = 0 :=
              σ.injective (by simpa [σ] using h)
            have hval : k + 1 = 0 := congrArg Fin.val heq
            omega
          simp [hw_eq, hne]
      have hrep_pos : ∀ v ∈ List.replicate m a, 0 < v := fun v hv ↦ by
        rw [List.mem_replicate] at hv; exact hv.2 ▸ ha_pos
      have h_perm :
          (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1).real {x | ∑ j, w j * x j ≤ α} =
          (Measure.pi fun _ : Fin (b :: List.replicate m a).length ↦ expMeasure 1).real
            {x | ∑ i, (b :: List.replicate m a)[i] * x i ≤ α} := by
        rw [← measureReal_sum_weighted_exp_comp_equiv σ w α]
        have hlen : (b :: List.replicate m a).length = m + 1 := by simp
        let f := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) (finCongr hlen)
        have hmp_f := measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ expMeasure 1)
          (finCongr hlen)
        have hpre_f : {x : Fin (b :: List.replicate m a).length → ℝ |
            ∑ i, (b :: List.replicate m a)[i] * x i ≤ α} =
            f ⁻¹' {y : Fin (m + 1) → ℝ | ∑ j, (w ∘ σ) j * y j ≤ α} := by
          ext x
          simp only [mem_ofPred_eq, mem_preimage]
          have hsum_f : ∑ j : Fin (m + 1), (w ∘ σ) j * (f x) j =
              ∑ i : Fin (b :: List.replicate m a).length,
                (b :: List.replicate m a)[i] * x i := by
            refine (Fintype.sum_equiv (finCongr hlen)
              (fun i ↦ (b :: List.replicate m a)[i] * x i)
              (fun j ↦ (w ∘ σ) j * (f x) j) fun i ↦ ?_).symm
            have hf_apply : (f x) (finCongr hlen i) = x i := by
              rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
            rw [hf_apply]
            congr 1
            have hi_lt : i.val < (List.ofFn (w ∘ σ)).length := by simpa [← hws_list] using i.isLt
            have hget : (b :: List.replicate m a)[i] = (List.ofFn (w ∘ σ))[i.val]'hi_lt := by
              simp [hws_list]
            rw [hget, List.getElem_ofFn]
            rfl
          rw [hsum_f]
        have hms_f : MeasurableSet {y : Fin (m + 1) → ℝ | ∑ j, (w ∘ σ) j * y j ≤ α} :=
          measurableSet_le (Finset.measurable_sum Finset.univ fun j _ ↦
            measurable_const.mul (measurable_pi_apply j)) measurable_const
        change (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1).real
            {y : Fin (m + 1) → ℝ | ∑ j, (w ∘ σ) j * y j ≤ α} = _
        rw [← hmp_f.measureReal_preimage hms_f.nullMeasurableSet, ← hpre_f]
      have hhead : (Measure.pi fun _ : Fin (b :: List.replicate m a).length ↦ expMeasure 1).real
          {x | ∑ i, (b :: List.replicate m a)[i] * x i ≤ α} =
          ∫ z in (0 : ℝ)..α, (b⁻¹ * Real.exp (-z / b)) *
            μm.real {y | ∑ k : Fin m, a * y k ≤ α - z} := by
        have hrw := measureReal_sum_list_eq_split_head hb_pos (by simp [show m ≠ 0 by omega])
          hrep_pos hα_pos.le
        rw [hrw]
        refine intervalIntegral.integral_congr fun z _ ↦ ?_
        congr 1
        have hlen_m : (List.replicate m a).length = m := List.length_replicate
        let f := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) (finCongr hlen_m)
        have hmp_f := measurePreserving_piCongrLeft
          (fun _ : Fin m ↦ expMeasure 1) (finCongr hlen_m)
        have hpre_f : {y : Fin (List.replicate m a).length → ℝ |
            ∑ i, (List.replicate m a)[i] * y i ≤ α - z} =
            f ⁻¹' {y : Fin m → ℝ | ∑ k : Fin m, a * y k ≤ α - z} := by
          ext y
          simp only [mem_ofPred_eq, mem_preimage]
          have hsum_f : ∑ k : Fin m, a * (f y) k =
              ∑ i : Fin (List.replicate m a).length, (List.replicate m a)[i] * y i := by
            refine (Fintype.sum_equiv (finCongr hlen_m)
              (fun i ↦ (List.replicate m a)[i] * y i) (fun k ↦ a * (f y) k) fun i ↦ ?_).symm
            have hf_apply : (f y) (finCongr hlen_m i) = y i := by
              rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
            rw [hf_apply]
            change (List.replicate m a)[i.val] * y i = a * y i
            rw [List.getElem_replicate]
          rw [hsum_f]
        have hms_f : MeasurableSet {y : Fin m → ℝ | ∑ k : Fin m, a * y k ≤ α - z} :=
          measurableSet_le (Finset.measurable_sum Finset.univ fun k _ ↦
            measurable_const.mul (measurable_pi_apply k)) measurable_const
        rw [hpre_f, hmp_f.measureReal_preimage hms_f.nullMeasurableSet]
      have hhead_two : (Measure.pi fun _ : Fin ([b, s] : List ℝ).length ↦ expMeasure 1).real
          {x | ∑ i, ([b, s] : List ℝ)[i] * x i ≤ α} =
          ∫ z in (0 : ℝ)..α, (b⁻¹ * Real.exp (-z / b)) *
            (1 - Real.exp (-(α - z) / s)) := by
        have hrw := measureReal_sum_list_eq_split_head (u := b) (ws := [s]) hb_pos
          (by simp) (fun v hv ↦ by simp only [List.mem_singleton] at hv; exact hv ▸ hs_pos)
          hα_pos.le
        rw [hrw]
        refine intervalIntegral.integral_congr fun z hz ↦ ?_
        have hz_mem : z ∈ Icc 0 α := by rwa [uIcc_of_le hα_pos.le] at hz
        have hcz : 0 ≤ α - z := sub_nonneg.mpr hz_mem.2
        congr 1
        let i0 : Fin ([s] : List ℝ).length := ⟨0, by simp⟩
        have hmp1 := measurePreserving_eval (fun _ : Fin ([s] : List ℝ).length ↦ expMeasure 1) i0
        have hsum1 : ∀ y : Fin ([s] : List ℝ).length → ℝ,
            (∑ i, ([s] : List ℝ)[i] * y i) = s * y i0 := fun y ↦ by
          have hfin : (Finset.univ : Finset (Fin ([s] : List ℝ).length)) = {i0} := by
            ext j
            have hj : j.val < 1 := j.isLt
            simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Fin.ext (by change j.val = 0; omega)
          rw [hfin, Finset.sum_singleton]
          rfl
        have hpre1 : {y : Fin ([s] : List ℝ).length → ℝ | ∑ i, ([s] : List ℝ)[i] * y i ≤ α - z} =
            (fun y : Fin ([s] : List ℝ).length → ℝ ↦ y i0) ⁻¹' Iic ((α - z) / s) := by
          ext y
          simp only [mem_ofPred_eq, mem_preimage, mem_Iic, hsum1]
          exact ⟨fun h ↦ (le_div_iff₀ hs_pos).mpr (by linarith),
            fun h ↦ by have := (le_div_iff₀ hs_pos).mp h; linarith⟩
        rw [hpre1, hmp1.measureReal_preimage measurableSet_Iic.nullMeasurableSet,
          ← cdf_eq_real, cdf_expMeasure_eq one_pos]
        have hdiv_nn : 0 ≤ (α - z) / s := div_nonneg hcz hs_pos.le
        simp only [hdiv_nn, ↓reduceIte, one_mul, neg_div]
      have h_indep : iIndepFun (fun (k : Fin m) (y : Fin m → ℝ) ↦ id (y k)) μm :=
        iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
      have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      have h_gam : HasLaw (fun y : Fin m → ℝ ↦ ∑ k : Fin m, y k)
          (gammaMeasure (m : ℝ) 1) μm := by
        have h1 := h_indep.hasLaw_sum_gammaMeasure (s := Finset.univ) (a := fun _ ↦ (1 : ℝ))
          one_pos Finset.univ_nonempty (fun _ _ ↦ one_pos) fun k _ ↦ by
            have hmp_k := measurePreserving_eval (fun _ : Fin m ↦ expMeasure 1) k
            exact ⟨(measurable_pi_apply k).aemeasurable, hmp_k.map_eq⟩
        simpa using h1
      have h_pt_le : ∀ z ∈ Icc (0 : ℝ) α,
          μm.real {y | ∑ k : Fin m, a * y k ≤ α - z} ≤ 1 - Real.exp (-(α - z) / s) :=
        fun z hz ↦ by
          have hset : {y : Fin m → ℝ | ∑ k : Fin m, a * y k ≤ α - z} =
              {y : Fin m → ℝ | ∑ k : Fin m, y k ≤ (α - z) / a} := by
            ext y
            simp only [mem_ofPred_eq, ← Finset.mul_sum]
            exact ⟨fun h ↦ (le_div_iff₀ ha_pos).mpr (by linarith),
              fun h ↦ by have := (le_div_iff₀ ha_pos).mp h; linarith⟩
          rw [hset, TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure
            hm_pos one_pos h_gam, one_mul]
          let y₀ : ℝ := (α - z) / s
          have hy₀_nn : 0 ≤ y₀ := div_nonneg (sub_nonneg.mpr hz.2) hs_pos.le
          have hy₀_le : y₀ ≤ 1 := (div_le_one hs_pos).mpr (by linarith [hz.1, hα_le_s])
          have hprod_eq : (α - z) / a = (m : ℝ) * y₀ := by
            dsimp [y₀, s]; field_simp [ha_pos.ne', hm_pos.ne']
          rw [hprod_eq]
          have hreg := regularizedGamma_natCast_mul_le hm_ge2 hy₀_nn hy₀_le
          dsimp [y₀] at hreg ⊢
          rw [neg_div]
          exact hreg
      have hint1 : IntervalIntegrable (fun z ↦ (b⁻¹ * Real.exp (-z / b)) *
          μm.real {y | ∑ k : Fin m, a * y k ≤ α - z}) volume 0 α := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hα_pos.le]
        have hanti : Antitone (fun z : ℝ ↦
            μm.real {y : Fin m → ℝ | ∑ k : Fin m, a * y k ≤ α - z}) :=
          fun z₁ z₂ hz ↦ measureReal_mono fun y hy ↦ by dsimp at hy ⊢; linarith
        have hmeas : Measurable (fun z : ℝ ↦ (b⁻¹ * Real.exp (-z / b)) *
            μm.real {y | ∑ k : Fin m, a * y k ≤ α - z}) :=
          (by fun_prop : Measurable fun z : ℝ ↦ b⁻¹ * Real.exp (-z / b)).mul hanti.measurable
        refine (integrableOn_const (C := b⁻¹) (hs := measure_Ioc_lt_top.ne)).mono'
          hmeas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
        have hle_exp : b⁻¹ * Real.exp (-z / b) ≤ b⁻¹ := by
          have : Real.exp (-z / b) ≤ 1 := Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (by linarith [hz.1]) hb_pos.le)
          nlinarith [inv_nonneg.mpr hb_pos.le]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg measureReal_nonneg]
        exact (mul_le_mul hle_exp measureReal_le_one measureReal_nonneg (by positivity)).trans_eq
          (mul_one _)
      have hint2 : IntervalIntegrable (fun z ↦ (b⁻¹ * Real.exp (-z / b)) *
          (1 - Real.exp (-(α - z) / s))) volume 0 α :=
        (by fun_prop : Continuous fun z ↦ (b⁻¹ * Real.exp (-z / b)) *
          (1 - Real.exp (-(α - z) / s))).intervalIntegrable 0 α
      have h_int_le : (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1).real
          {x | ∑ j, w j * x j ≤ α} ≤
          (Measure.pi fun _ : Fin ([b, s] : List ℝ).length ↦ expMeasure 1).real
            {x | ∑ i, ([b, s] : List ℝ)[i] * x i ≤ α} := by
        calc (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1).real {x | ∑ j, w j * x j ≤ α}
            = (Measure.pi fun _ : Fin (b :: List.replicate m a).length ↦ expMeasure 1).real
                {x | ∑ i, (b :: List.replicate m a)[i] * x i ≤ α} := h_perm
          _ = ∫ z in (0 : ℝ)..α, (b⁻¹ * Real.exp (-z / b)) *
                μm.real {y | ∑ k : Fin m, a * y k ≤ α - z} := hhead
          _ ≤ ∫ z in (0 : ℝ)..α, (b⁻¹ * Real.exp (-z / b)) *
                (1 - Real.exp (-(α - z) / s)) := by
              refine intervalIntegral.integral_mono_on hα_pos.le hint1 hint2 fun z hz ↦ ?_
              exact mul_le_mul_of_nonneg_left (h_pt_le z hz) (by positivity)
          _ = (Measure.pi fun _ : Fin ([b, s] : List ℝ).length ↦ expMeasure 1).real
                {x | ∑ i, ([b, s] : List ℝ)[i] * x i ≤ α} := hhead_two.symm
      have h_two_eq : (Measure.pi fun _ : Fin ([b, s] : List ℝ).length ↦ expMeasure 1).real
          {x | ∑ i, ([b, s] : List ℝ)[i] * x i ≤ α} =
          (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real {x | ∑ i, ![b, s] i * x i ≤ α} := by
        have hset : {x : Fin 2 → ℝ | ∑ i, ([b, s] : List ℝ)[i] * x i ≤ α} =
            {x : Fin 2 → ℝ | ∑ i, ![b, s] i * x i ≤ α} := by
          ext x
          have hi : ∀ i : Fin 2, ([b, s] : List ℝ)[i] = ![b, s] i := fun i ↦ by
            fin_cases i <;> rfl
          simp only [mem_ofPred_eq, hi]
        exact congrArg (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real hset
      rw [← hmp.measureReal_preimage hS_meas.nullMeasurableSet, ← hpre]
      have htwo := measureReal_sum_weighted_exp_two_le hs_pos hb_pos (by linarith) hα_pos hα_half
      rw [← h_two_eq] at htwo
      exact h_int_le.trans htwo
    · have hs_lt_α : s < α := by linarith
      have hs_lt_b : s < b := by linarith
      let Y : (Fin m → ℝ) → ℝ := fun y ↦ (∑ k : Fin m, y k) / m
      let u : ℝ := (α - s) / b
      have hu_pos : 0 < u := div_pos (by linarith) hb_pos
      let K : (Fin m → ℝ) → ℝ := fun y ↦
        (expMeasure 1).real {x₀ : ℝ | b * x₀ ≤ α - s * Y y}
      let G : (Fin m → ℝ) → ℝ := fun y ↦
        (1 - Real.exp (-u)) + (s / b) * Real.exp (-u) * max (1 - Y y) 0
      have hK_eq : ∀ y : Fin m → ℝ,
          K y = if 0 ≤ α - s * Y y then 1 - Real.exp (-(α - s * Y y) / b) else 0 := fun y ↦ by
        have hset : {x₀ : ℝ | b * x₀ ≤ α - s * Y y} = Iic ((α - s * Y y) / b) := by
          ext x₀
          simp only [mem_ofPred_eq, mem_Iic]
          exact ⟨fun h ↦ (le_div_iff₀ hb_pos).mpr (by linarith),
            fun h ↦ by have := (le_div_iff₀ hb_pos).mp h; linarith⟩
        dsimp [K]
        rw [hset, ← cdf_eq_real, cdf_expMeasure_eq one_pos]
        by_cases hy : 0 ≤ α - s * Y y
        · have hyb : 0 ≤ (α - s * Y y) / b := div_nonneg hy hb_pos.le
          simp [hy, hyb]; ring
        · have hyb : ¬ 0 ≤ (α - s * Y y) / b :=
            fun h ↦ (div_neg_of_neg_of_pos (lt_of_not_ge hy) hb_pos).not_ge h
          simp [hy, hyb]
      have hK_le_G : ∀ y : Fin m → ℝ, K y ≤ G y := fun y ↦ by
        rw [hK_eq]
        have hu_nn : 0 ≤ 1 - Real.exp (-u) := by
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu_pos.le)]
        have h_coeff_nn : 0 ≤ (s / b) * Real.exp (-u) * max (1 - Y y) 0 := by positivity
        by_cases hy : 0 ≤ α - s * Y y
        · rw [ite_eq_left hy]
          rcases le_or_gt (Y y) 1 with hy1 | hy1
          · have hmax : max (1 - Y y) 0 = 1 - Y y := max_eq_left (sub_nonneg.mpr hy1)
            have hexp_split : Real.exp (-(α - s * Y y) / b) =
                Real.exp (-u) * Real.exp (-((s / b) * (1 - Y y))) := by
              rw [← Real.exp_add]; congr 1; dsimp [u]; ring
            have hexp_ge : 1 - (s / b) * (1 - Y y) ≤ Real.exp (-((s / b) * (1 - Y y))) := by
              linarith [Real.add_one_le_exp (-((s / b) * (1 - Y y)))]
            have hmul := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos (-u)).le
            rw [← hexp_split] at hmul
            dsimp [G]
            rw [hmax]
            linarith
          · have hmax : max (1 - Y y) 0 = 0 := max_eq_right (by linarith)
            have hle_u : (α - s * Y y) / b ≤ u := by
              dsimp [u]
              exact div_le_div_of_nonneg_right (by nlinarith) hb_pos.le
            have hexp_ge : Real.exp (-u) ≤ Real.exp (-(α - s * Y y) / b) := by
              refine Real.exp_le_exp.mpr ?_
              rw [show -u = -(α - s) / b by dsimp [u]; ring]
              exact div_le_div_of_nonneg_right (by nlinarith) hb_pos.le
            dsimp [G]
            rw [hmax, mul_zero, add_zero]
            linarith
        · rw [ite_eq_right hy]
          dsimp [G]
          linarith
      have hK_meas : Measurable K := by
        have heq : K = fun y ↦
            if 0 ≤ α - s * Y y then 1 - Real.exp (-(α - s * Y y) / b) else 0 := funext hK_eq
        rw [heq]
        have hY_meas : Measurable Y :=
          (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k).div_const (m : ℝ)
        exact Measurable.ite (measurableSet_le measurable_const (measurable_const.sub
          (hY_meas.const_mul s))) (by fun_prop) measurable_const
      have hK_int : Integrable K μm := by
        refine (integrable_const (1 : ℝ)).mono' hK_meas.aestronglyMeasurable ?_
        filter_upwards with y
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
      have hY_int : Integrable Y μm := by
        have hcoord : ∀ k : Fin m, Integrable (fun y : Fin m → ℝ ↦ y k) μm := fun k ↦
          ((measurePreserving_eval (fun _ : Fin m ↦ expMeasure 1) k).integrable_comp
            (TauCeti.Probability.memLp_id_expMeasure one_pos |>.integrable one_le_two
              |>.aestronglyMeasurable)).mpr
            ((TauCeti.Probability.memLp_id_expMeasure one_pos).integrable one_le_two)
        exact (integrable_finsetSum Finset.univ fun k _ ↦ hcoord k).div_const m
      have hPos_int : Integrable (fun y ↦ max (1 - Y y) 0) μm := by
        have h1 : (fun y ↦ max (1 - Y y) 0) =
            fun y ↦ (1 / 2 : ℝ) * ((1 - Y y) + |1 - Y y|) := by
          ext y
          rcases le_total (1 - Y y) 0 with h | h
          · rw [max_eq_right h, abs_of_nonpos h]; ring
          · rw [max_eq_left h, abs_of_nonneg h]; ring
        rw [h1]
        exact (((integrable_const (1 : ℝ)).sub hY_int).add
          ((integrable_const (1 : ℝ)).sub hY_int).abs).const_mul _
      have hG_int : Integrable G μm :=
        (integrable_const _).add (hPos_int.const_mul _)
      have h_prod_int : ((expMeasure 1).prod μm).real S = ∫ y, K y ∂μm := by
        rw [measureReal_def, Measure.prod_apply_symm hS_meas]
        have hslice : ∀ y : Fin m → ℝ, (expMeasure 1) ((fun x₀ ↦ (x₀, y)) ⁻¹' S) =
            ENNReal.ofReal (K y) := fun y ↦ by
          have hpre_y : (fun x₀ : ℝ ↦ (x₀, y)) ⁻¹' S =
              {x₀ : ℝ | b * x₀ ≤ α - s * Y y} := by
            ext x₀
            simp only [mem_preimage, mem_ofPred_eq, S, Y]
            have hsum_y : ∑ k : Fin m, a * y k = s * ((∑ k : Fin m, y k) / m) := by
              rw [← Finset.mul_sum]; dsimp [s]; field_simp [hm_pos.ne']
            rw [hsum_y]
            exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
          rw [hpre_y, ← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) _),
            ← measureReal_def]
        simp_rw [hslice]
        rw [← ofReal_integral_eq_lintegral_ofReal hK_int (ae_of_all _ fun y ↦ measureReal_nonneg),
          ENNReal.toReal_ofReal (integral_nonneg fun y ↦ measureReal_nonneg)]
      have h_int_mono : ∫ y, K y ∂μm ≤ ∫ y, G y ∂μm :=
        integral_mono hK_int hG_int hK_le_G
      have h_int_G : ∫ y, G y ∂μm = (1 - Real.exp (-u)) +
          (s / b) * Real.exp (-u) * ∫ y, max (1 - Y y) 0 ∂μm := by
        dsimp [G]
        rw [integral_add (integrable_const _) (hPos_int.const_mul _),
          integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
      have h_pos_bd := integral_posPart_one_sub_avg_exp_le hm_ge2
      have h_step : ((expMeasure 1).prod μm).real S ≤
          1 - Real.exp (-u) * (1 - (s / b) / Real.exp 1) := by
        have hmul : (s / b) * Real.exp (-u) * ∫ y, max (1 - Y y) 0 ∂μm ≤
            (s / b) * Real.exp (-u) * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left h_pos_bd (by positivity)
        have heq_alg : (1 - Real.exp (-u)) + (s / b) * Real.exp (-u) * Real.exp (-1) =
            1 - Real.exp (-u) * (1 - (s / b) / Real.exp 1) := by
          rw [Real.exp_neg 1, div_eq_mul_inv (s / b)]; ring
        linarith [h_prod_int, h_int_mono, h_int_G, hmul, heq_alg]
      have hz0 : 0 ≤ s / b := by positivity
      have hz1 : s / b ≤ 1 := (div_le_one hb_pos).mpr hs_lt_b.le
      have h_exp_z := Real.exp_neg_half_mul_add_div_exp_le_one hz0 hz1
      have hu_diff : u - α ≤ -(s / b) / 2 := by
        have hu_eq : u - α = -(1 - α) * (s / b) := by
          dsimp [u]
          have hb_eq : b = 1 - s := by linarith
          field_simp [hb_pos.ne']
          rw [hb_eq]; ring
        rw [hu_eq]
        nlinarith [hα_half, hz0]
      have h_exp_u : Real.exp (u - α) + (s / b) / Real.exp 1 ≤ 1 :=
        (add_le_add_left (Real.exp_le_exp.mpr hu_diff) ((s / b) / Real.exp 1)).trans h_exp_z
      have h_final : Real.exp (-α) ≤ Real.exp (-u) * (1 - (s / b) / Real.exp 1) := by
        have hmul := mul_le_mul_of_nonneg_left
          (show Real.exp (u - α) ≤ 1 - (s / b) / Real.exp 1 by linarith) (Real.exp_pos (-u)).le
        rwa [← Real.exp_add, show -u + (u - α) = -α by ring] at hmul
      linarith

end SmallBallCases

/-! ### 2. Main theorems and sharpness witnesses -/

section MainTheorems

private lemma measureReal_sum_weighted_exp_le_fin :
    ∀ n : ℕ, ∀ {w : Fin n → ℝ}, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      ∀ {α : ℝ}, 0 < α → α ≤ 1 / 2 →
      (Measure.pi fun _ : Fin n ↦ expMeasure 1).real {x | ∑ i, w i * x i ≤ α} ≤
        1 - Real.exp (-α) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw_nn hw_sum α hα_pos hα_half
    rcases n with _ | _ | k
    · simp at hw_sum
    · have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
      have hw0 : w 0 = 1 := by simpa using hw_sum
      have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ expMeasure 1) 0
      have hpre : {x : Fin 1 → ℝ | ∑ i, w i * x i ≤ α} =
          (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Iic α := by
        ext x; simp [hw0]
      rw [hpre, hmp.measureReal_preimage measurableSet_Iic.nullMeasurableSet,
        ← cdf_eq_real, cdf_expMeasure_eq one_pos]
      simp [hα_pos.le]
    · by_cases hzero : ∃ i₀ : Fin (k + 2), w i₀ = 0
      · obtain ⟨i₀, hi₀⟩ := hzero
        have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
        let v : Fin (k + 1) → ℝ := fun j ↦ w (i₀.succAbove j)
        have hv_nn : ∀ j, 0 ≤ v j := fun j ↦ hw_nn _
        have hv_sum : ∑ j : Fin (k + 1), v j = 1 := by
          have hsplit := Fin.sum_univ_succAbove w i₀
          rw [hi₀, zero_add] at hsplit
          exact hsplit.symm.trans hw_sum
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) i₀
        have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ expMeasure 1) i₀
        have hmp_snd : MeasurePreserving (Prod.snd ∘ e)
            (Measure.pi fun _ : Fin (k + 2) ↦ expMeasure 1)
            (Measure.pi fun _ : Fin (k + 1) ↦ expMeasure 1) :=
          measurePreserving_snd.comp hmp
        have hpre : {x : Fin (k + 2) → ℝ | ∑ i, w i * x i ≤ α} =
            (Prod.snd ∘ e) ⁻¹' {y : Fin (k + 1) → ℝ | ∑ j, v j * y j ≤ α} := by
          ext x
          simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply,
            Fin.sum_univ_succAbove _ i₀, hi₀, zero_mul, zero_add, v]
          rfl
        have hms : MeasurableSet {y : Fin (k + 1) → ℝ | ∑ j, v j * y j ≤ α} :=
          measurableSet_le (Finset.measurable_sum Finset.univ fun j _ ↦
            measurable_const.mul (measurable_pi_apply j)) measurable_const
        rw [hpre, hmp_snd.measureReal_preimage hms.nullMeasurableSet]
        exact ih (k + 1) (Nat.lt_succ_self _) hv_nn hv_sum hα_pos hα_half
      · by_cases hle : ∀ i : Fin (k + 2), w i ≤ 1 / 5
        · exact measureReal_sum_weighted_exp_le_of_le_one_fifth hw_nn hw_sum hle hα_pos hα_half
        · obtain ⟨wStar, hwStar_mem, hwStar_max⟩ :=
            exists_isMaxOn_sum_weighted_exp_le (by omega : 1 ≤ k + 2) α
          have h_le_max :
              (Measure.pi fun _ : Fin (k + 2) ↦ expMeasure 1).real {x | ∑ i, w i * x i ≤ α} ≤
              (Measure.pi fun _ : Fin (k + 2) ↦ expMeasure 1).real
                {x | ∑ i, wStar i * x i ≤ α} :=
            hwStar_max ⟨hw_nn, hw_sum⟩
          refine h_le_max.trans ?_
          by_cases hzero' : ∃ i₀ : Fin (k + 2), wStar i₀ = 0
          · obtain ⟨i₀, hi₀⟩ := hzero'
            have : IsProbabilityMeasure (expMeasure 1) :=
              isProbabilityMeasure_expMeasure zero_lt_one
            let v : Fin (k + 1) → ℝ := fun j ↦ wStar (i₀.succAbove j)
            have hv_nn : ∀ j, 0 ≤ v j := fun j ↦ hwStar_mem.1 _
            have hv_sum : ∑ j : Fin (k + 1), v j = 1 := by
              have hsplit := Fin.sum_univ_succAbove wStar i₀
              rw [hi₀, zero_add] at hsplit
              exact hsplit.symm.trans hwStar_mem.2
            let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) i₀
            have hmp := measurePreserving_piFinSuccAbove
              (fun _ : Fin (k + 2) ↦ expMeasure 1) i₀
            have hmp_snd : MeasurePreserving (Prod.snd ∘ e)
                (Measure.pi fun _ : Fin (k + 2) ↦ expMeasure 1)
                (Measure.pi fun _ : Fin (k + 1) ↦ expMeasure 1) :=
              measurePreserving_snd.comp hmp
            have hpre : {x : Fin (k + 2) → ℝ | ∑ i, wStar i * x i ≤ α} =
                (Prod.snd ∘ e) ⁻¹' {y : Fin (k + 1) → ℝ | ∑ j, v j * y j ≤ α} := by
              ext x
              simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply,
                Fin.sum_univ_succAbove _ i₀, hi₀, zero_mul, zero_add, v]
              rfl
            have hms : MeasurableSet {y : Fin (k + 1) → ℝ | ∑ j, v j * y j ≤ α} :=
              measurableSet_le (Finset.measurable_sum Finset.univ fun j _ ↦
                measurable_const.mul (measurable_pi_apply j)) measurable_const
            rw [hpre, hmp_snd.measureReal_preimage hms.nullMeasurableSet]
            exact ih (k + 1) (Nat.lt_succ_self _) hv_nn hv_sum hα_pos hα_half
          · have hwStar_pos : ∀ i : Fin (k + 2), 0 < wStar i := fun i ↦
              lt_of_le_of_ne (hwStar_mem.1 i) fun h ↦ hzero' ⟨i, h.symm⟩
            by_cases hle' : ∀ i : Fin (k + 2), wStar i ≤ 1 / 5
            · exact measureReal_sum_weighted_exp_le_of_le_one_fifth hwStar_mem.1 hwStar_mem.2 hle'
                hα_pos hα_half
            · push Not at hle'
              obtain ⟨iMax, a, b, ha_pos, ha_lt_b, hb_lt1, hsum_eq, _, hw_eq⟩ :=
                exists_two_val_maximizer_weighted_exp (by omega : 2 ≤ k + 2) hα_pos hα_half
                  hwStar_mem hwStar_max hwStar_pos hle'
              exact measureReal_sum_weighted_exp_two_val_le (by omega : 2 ≤ k + 2) hα_pos hα_half
                ha_pos ha_lt_b hb_lt1 hsum_eq hw_eq

/-- **Székely–Bakirov small-ball bound (product-measure form, closed threshold).** For any finite
type `ι`, nonnegative weights `w : ι → ℝ` summing to `1`, and `0 < α ≤ 1 / 2`, the product law of
independent unit-rate exponential variables satisfies
`P(∑ i, w i * x i ≤ α) ≤ 1 - Real.exp (-α)`. -/
theorem measureReal_sum_weighted_exp_le {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) {α : ℝ} (hα_pos : 0 < α)
    (hα_half : α ≤ 1 / 2) :
    (Measure.pi fun _ : ι ↦ expMeasure 1).real {x | ∑ i, w i * x i ≤ α} ≤
      1 - Real.exp (-α) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let f := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm
  have hmp := measurePreserving_piCongrLeft (fun _ : ι ↦ expMeasure 1) e.symm
  have hpre : {x : Fin (Fintype.card ι) → ℝ | ∑ j, w (e.symm j) * x j ≤ α} =
      f ⁻¹' {y : ι → ℝ | ∑ i, w i * y i ≤ α} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage]
    have hsum : ∑ i : ι, w i * (f x) i = ∑ j : Fin (Fintype.card ι), w (e.symm j) * x j := by
      refine (Fintype.sum_equiv e.symm (fun j ↦ w (e.symm j) * x j) (fun i ↦ w i * (f x) i)
        fun j ↦ ?_).symm
      have hf : (f x) (e.symm j) = x j := by
        simp [f, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      rw [hf]
    rw [hsum]
  have hms : MeasurableSet {y : ι → ℝ | ∑ i, w i * y i ≤ α} :=
    measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_pi_apply i)) measurable_const
  rw [← hmp.measureReal_preimage hms.nullMeasurableSet, ← hpre]
  refine measureReal_sum_weighted_exp_le_fin (Fintype.card ι) (fun j ↦ hw_nn _) ?_ hα_pos hα_half
  rw [Fintype.sum_equiv e.symm (fun j ↦ w (e.symm j)) w fun _ ↦ rfl, hw_sum]

/-- **Székely–Bakirov small-ball bound (product-measure form, strict threshold).** -/
theorem measureReal_sum_weighted_exp_lt_le {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) {α : ℝ} (hα_pos : 0 < α)
    (hα_half : α ≤ 1 / 2) :
    (Measure.pi fun _ : ι ↦ expMeasure 1).real {x | ∑ i, w i * x i < α} ≤
      1 - Real.exp (-α) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hmono : (Measure.pi fun _ : ι ↦ expMeasure 1).real {x | ∑ i, w i * x i < α} ≤
      (Measure.pi fun _ : ι ↦ expMeasure 1).real {x | ∑ i, w i * x i ≤ α} :=
    measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)
  exact hmono.trans (measureReal_sum_weighted_exp_le hw_nn hw_sum hα_pos hα_half)

/-- **Székely–Bakirov small-ball bound (random-variable form, closed threshold).** For any
mutually independent family `E : ι → Ω → ℝ` of `expMeasure 1` random variables, nonnegative
weights `w` summing to `1`, and `0 < α ≤ 1 / 2`,
`P(∑ i, w i * E i ω ≤ α) ≤ 1 - Real.exp (-α)`. -/
theorem iIndepFun.measureReal_sum_weighted_exp_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {E : ι → Ω → ℝ}
    (hindep : iIndepFun E P) (hE : ∀ i, HasLaw (E i) (expMeasure 1) P)
    {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    {α : ℝ} (hα_pos : 0 < α) (hα_half : α ≤ 1 / 2) :
    P.real {ω | ∑ i, w i * E i ω ≤ α} ≤ 1 - Real.exp (-α) := by
  let X : Ω → ι → ℝ := fun ω i ↦ E i ω
  have hX_meas : AEMeasurable X P := aemeasurable_pi_iff.mpr fun i ↦ (hE i).aemeasurable
  have hX_map : P.map X = Measure.pi fun _ : ι ↦ expMeasure 1 := by
    rw [hindep.map_fun_eq_pi_map fun i ↦ (hE i).aemeasurable]
    congr 1; funext i; exact (hE i).map_eq
  have hX_law : HasLaw X (Measure.pi fun _ : ι ↦ expMeasure 1) P := ⟨hX_meas, hX_map⟩
  have hms : MeasurableSet {x : ι → ℝ | ∑ i, w i * x i ≤ α} :=
    measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_pi_apply i)) measurable_const
  rw [hX_law.measureReal_eq hms]
  exact ProbabilityTheory.measureReal_sum_weighted_exp_le hw_nn hw_sum hα_pos hα_half

/-- **Székely–Bakirov small-ball bound (random-variable form, strict threshold).** -/
theorem iIndepFun.measureReal_sum_weighted_exp_lt_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {E : ι → Ω → ℝ}
    (hindep : iIndepFun E P) (hE : ∀ i, HasLaw (E i) (expMeasure 1) P)
    {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    {α : ℝ} (hα_pos : 0 < α) (hα_half : α ≤ 1 / 2) :
    P.real {ω | ∑ i, w i * E i ω < α} ≤ 1 - Real.exp (-α) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans
    (hindep.measureReal_sum_weighted_exp_le hE hw_nn hw_sum hα_pos hα_half)

/-- Linear upper bound `P(∑ i, w i * x i ≤ α) ≤ α` for product exponential variables. -/
theorem measureReal_sum_weighted_exp_le_self {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) {α : ℝ} (hα_pos : 0 < α)
    (hα_half : α ≤ 1 / 2) :
    (Measure.pi fun _ : ι ↦ expMeasure 1).real {x | ∑ i, w i * x i ≤ α} ≤ α :=
  (measureReal_sum_weighted_exp_le hw_nn hw_sum hα_pos hα_half).trans
    (one_sub_exp_neg_le_self α)

/-- Linear upper bound `P(∑ i, w i * x i < α) ≤ α` for product exponential variables. -/
theorem measureReal_sum_weighted_exp_lt_le_self {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) {α : ℝ} (hα_pos : 0 < α)
    (hα_half : α ≤ 1 / 2) :
    (Measure.pi fun _ : ι ↦ expMeasure 1).real {x | ∑ i, w i * x i < α} ≤ α :=
  (measureReal_sum_weighted_exp_lt_le hw_nn hw_sum hα_pos hα_half).trans
    (one_sub_exp_neg_le_self α)

/-- Linear upper bound `P(∑ i, w i * E i ω ≤ α) ≤ α` for independent exponential variables. -/
theorem iIndepFun.measureReal_sum_weighted_exp_le_self {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {E : ι → Ω → ℝ}
    (hindep : iIndepFun E P) (hE : ∀ i, HasLaw (E i) (expMeasure 1) P)
    {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    {α : ℝ} (hα_pos : 0 < α) (hα_half : α ≤ 1 / 2) :
    P.real {ω | ∑ i, w i * E i ω ≤ α} ≤ α :=
  (hindep.measureReal_sum_weighted_exp_le hE hw_nn hw_sum hα_pos hα_half).trans
    (one_sub_exp_neg_le_self α)

/-- Linear upper bound `P(∑ i, w i * E i ω < α) ≤ α` for independent exponential variables. -/
theorem iIndepFun.measureReal_sum_weighted_exp_lt_le_self {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {E : ι → Ω → ℝ}
    (hindep : iIndepFun E P) (hE : ∀ i, HasLaw (E i) (expMeasure 1) P)
    {w : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1)
    {α : ℝ} (hα_pos : 0 < α) (hα_half : α ≤ 1 / 2) :
    P.real {ω | ∑ i, w i * E i ω < α} ≤ α :=
  (hindep.measureReal_sum_weighted_exp_lt_le hE hw_nn hw_sum hα_pos hα_half).trans
    (one_sub_exp_neg_le_self α)

/-- **One-dimensional sharpness witness**: for `n = 1` and `w = ![1]`, the bound holds with exact
equality `P(E₀ ≤ α) = 1 - Real.exp (-α)` for all `0 ≤ α`. -/
theorem measureReal_weighted_exp_fin_one_eq {α : ℝ} (hα : 0 ≤ α) :
    (Measure.pi fun _ : Fin 1 ↦ expMeasure 1).real {x | ∑ i, ![1] i * x i ≤ α} =
      1 - Real.exp (-α) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ expMeasure 1) 0
  have hpre : {x : Fin 1 → ℝ | ∑ i, ![1] i * x i ≤ α} =
      (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Iic α := by
    ext x; simp
  rw [hpre, hmp.measureReal_preimage measurableSet_Iic.nullMeasurableSet,
    ← cdf_eq_real, cdf_expMeasure_eq one_pos]
  simp [hα]

/-- **Two-dimensional strict-gap witness**: for `n = 2` and uniform weights `![1 / 2, 1 / 2]`,
the bound is strict on `(0, 1 / 2]`: `P((E₀ + E₁) / 2 ≤ α) < 1 - Real.exp (-α)`. -/
theorem measureReal_weighted_exp_fin_two_uniform_lt {α : ℝ} (hα_pos : 0 < α)
    (hα_half : α ≤ 1 / 2) :
    (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real {x | ∑ i, ![1 / 2, 1 / 2] i * x i ≤ α} <
      1 - Real.exp (-α) := by
  rw [measureReal_two_exp_eq_self (by norm_num) hα_pos.le]
  let k : ℝ → ℝ := fun x ↦ (1 + 2 * x) * Real.exp (-x) - 1
  have hk_deriv : ∀ x : ℝ, HasDerivAt k ((1 - 2 * x) * Real.exp (-x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id' x).const_mul 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id' x).neg.exp
    exact ((h1.fun_mul h2).fun_sub (hasDerivAt_const x (1 : ℝ))).congr_deriv (by ring)
  have hk_mono : StrictMonoOn k (Icc (0 : ℝ) (1 / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x _ ↦ (hk_deriv x).continuousAt.continuousWithinAt) fun x hx ↦ by
      have hx' : x ∈ Ioo (0 : ℝ) (1 / 2) := by simpa only [interior_Icc] using hx
      rw [(hk_deriv x).deriv]
      exact mul_pos (by linarith [hx'.2]) (Real.exp_pos _)
  have hk_gt : k 0 < k α := hk_mono ⟨le_rfl, by norm_num⟩ ⟨hα_pos.le, hα_half⟩ hα_pos
  have hk0 : k 0 = 0 := by simp [k]
  rw [hk0] at hk_gt
  dsimp [k] at hk_gt
  have hexp_eq : Real.exp (-α / (1 / 2 : ℝ)) = Real.exp (-α) * Real.exp (-α) := by
    rw [← Real.exp_add]; congr 1; ring
  have hdiv_eq : α / (1 / 2 : ℝ) = 2 * α := by ring
  rw [hdiv_eq, hexp_eq]
  nlinarith [Real.exp_pos (-α)]

/-- **Large-threshold failure witness**: the upper bound `1 - Real.exp (-α)` cannot hold for all
`α > 0`; at `n = 2` and uniform weights `![1 / 2, 1 / 2]`, there exists `α > 0` where
`1 - Real.exp (-α) < P((E₀ + E₁) / 2 ≤ α)`. -/
theorem exists_weighted_exp_fin_two_uniform_gt_one_sub_exp :
    ∃ α : ℝ, 0 < α ∧
      1 - Real.exp (-α) <
        (Measure.pi fun _ : Fin 2 ↦ expMeasure 1).real
          {x | ∑ i, ![1 / 2, 1 / 2] i * x i ≤ α} := by
  refine ⟨2, by norm_num, ?_⟩
  rw [measureReal_two_exp_eq_self (by norm_num) (by norm_num)]
  have he_gt : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : (5 : ℝ) < Real.exp 2 := by
    have hsq : (5 : ℝ) < (2.7182818283 : ℝ) ^ 2 := by norm_num
    have hpow : (2.7182818283 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
      pow_lt_pow_left₀ he_gt (by norm_num) (by decide)
    rw [← exp_natCast_mul] at hpow
    norm_num at hpow
    linarith
  have hexp_eq : Real.exp (-(2 : ℝ) / (1 / 2 : ℝ)) = Real.exp (-2) * Real.exp (-2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : (1 + (2 : ℝ) / (1 / 2)) * Real.exp (-2) < 1 := by
    rw [show (1 + (2 : ℝ) / (1 / 2)) = 5 by norm_num, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos 2)).mpr he2
  rw [hexp_eq]
  nlinarith [Real.exp_pos (-2)]

end MainTheorems

end ProbabilityTheory
