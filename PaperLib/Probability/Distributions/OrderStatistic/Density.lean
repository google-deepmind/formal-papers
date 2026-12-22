module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Basic
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Order-Statistic Densities and Rényi Exponential Spacings

This module develops continuous densities and exponential spacing representations for
finite-sample order statistics `TauCeti.orderStatistic`:

1. **Order-statistic densities**: the multinomial normalization constant
   `ProbabilityTheory.orderStatisticCoeff`, binomial-product identities, the real and extended
   nonnegative densities `ProbabilityTheory.orderStatisticPDFReal` and
   `ProbabilityTheory.orderStatisticPDF`, differentiation of the binomial tail polynomial, and
   the pushforward law `ProbabilityTheory.map_orderStatistic_pi_withDensity` for arbitrary
   absolutely continuous probability laws on `ℝ`, together with random-variable and expectation
   transfers.
2. **Rényi's exponential spacing representation**: the triangular spacing map
   `ProbabilityTheory.renyiSpacingMap`, coordinate-sum preservation, the full joint pushforward
   identity `ProbabilityTheory.map_orderStatistics_pi_expMeasure_eq_renyiSpacingMap` equating sorted
   independent exponential tuples with normalized exponential spacings, and harmonic-sum expectation
   formulas.

## Main declarations

* `ProbabilityTheory.orderStatisticCoeff`: multinomial coefficient `n! / (k! * (n - 1 - k)!)`.
* `ProbabilityTheory.orderStatisticCoeff_mul_choose_div`: binomial-product identity for scaled
  binomial expansions of order-statistic densities.
* `ProbabilityTheory.orderStatisticPDFReal`, `ProbabilityTheory.orderStatisticPDF`: real and
  `ℝ≥0∞`-valued order-statistic densities `orderStatisticCoeff n k * F(x)^k * (1 - F(x))^(n-1-k) *
  f(x)`.
* `ProbabilityTheory.map_orderStatistic_pi_withDensity`,
  `ProbabilityTheory.hasLaw_orderStatistic_iid_withDensity`,
  `ProbabilityTheory.integral_orderStatistic_pi_withDensity_eq`,
  `ProbabilityTheory.integral_orderStatistic_iid_eq`: density pushforward, `HasLaw`, and Bochner
  integral formulas for order statistics of independent absolutely continuous samples.
* `ProbabilityTheory.renyiSpacingMap`: Rényi's normalized exponential spacing map
  `z ↦ (∑_{m ≤ i} z_m / (n - m))_{i < n}`.
* `ProbabilityTheory.map_orderStatistics_pi_expMeasure_eq_renyiSpacingMap`,
  `ProbabilityTheory.hasLaw_orderStatistic_iid_expMeasure`,
  `ProbabilityTheory.integral_orderStatistic_expMeasure`: joint and marginal Rényi spacing
  representations and harmonic-sum mean formula for exponential order statistics.

## References

* Qingchao Li, Mohammed El-Hajjar, Ibrahim Hemadeh, Arman Shojaeifard, Alain A. M. Mourad, et
  al., *Reconfigurable Intelligent Surfaces Relying on Non-Diagonal Phase Shift Matrices*,
  arXiv:2203.08184 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Order-Statistic Combinatorial Coefficients and Density Pushforward -/

section Density

/-- The multinomial normalization coefficient `n! / (k! * (n - 1 - k)!)` governing the density of
the `k`-th order statistic (`0 ≤ k < n`) of an `n`-element sample. -/
def orderStatisticCoeff (n : ℕ) (k : Fin n) : ℝ :=
  (n.factorial : ℝ) / (((k : ℕ).factorial : ℝ) * ((n - 1 - (k : ℕ)).factorial : ℝ))

/-- Definitional unfolding of `orderStatisticCoeff`. -/
theorem orderStatisticCoeff_def (n : ℕ) (k : Fin n) :
    orderStatisticCoeff n k =
      (n.factorial : ℝ) / (((k : ℕ).factorial : ℝ) * ((n - 1 - (k : ℕ)).factorial : ℝ)) := by
  rfl

/-- Representation of `orderStatisticCoeff n k` as `n * (n - 1).choose k`. -/
theorem orderStatisticCoeff_eq_mul_choose (n : ℕ) (k : Fin n) :
    orderStatisticCoeff n k = (n : ℝ) * ((n - 1).choose (k : ℕ) : ℝ) := by
  have hk_lt : (k : ℕ) < n := k.isLt
  have hn : 1 ≤ n := by omega
  have hk_le : (k : ℕ) ≤ n - 1 := by omega
  have hfact : n.factorial = n * ((n - 1).choose (k : ℕ) * (k : ℕ).factorial *
      (n - 1 - (k : ℕ)).factorial) := by
    rw [Nat.choose_mul_factorial_mul_factorial hk_le]
    cases n with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have hpos : (0 : ℝ) < ((k : ℕ).factorial : ℝ) * ((n - 1 - (k : ℕ)).factorial : ℝ) := by
    positivity
  rw [orderStatisticCoeff_def, div_eq_iff hpos.ne']
  exact_mod_cast (by rw [hfact]; ring : n.factorial =
    n * (n - 1).choose (k : ℕ) * ((k : ℕ).factorial * (n - 1 - (k : ℕ)).factorial))

@[simp, grind =]
theorem orderStatisticCoeff_zero (n : ℕ) :
    orderStatisticCoeff (n + 1) 0 = (n : ℝ) + 1 := by
  rw [orderStatisticCoeff_eq_mul_choose]
  simp

@[simp, grind =]
theorem orderStatisticCoeff_last (n : ℕ) :
    orderStatisticCoeff (n + 1) (Fin.last n) = (n : ℝ) + 1 := by
  rw [orderStatisticCoeff_eq_mul_choose]
  simp

/-- Strict positivity of `orderStatisticCoeff n k` for every `k : Fin n`. -/
theorem orderStatisticCoeff_pos (n : ℕ) (k : Fin n) : 0 < orderStatisticCoeff n k := by
  rw [orderStatisticCoeff_def]
  positivity

theorem orderStatisticCoeff_nonneg (n : ℕ) (k : Fin n) : 0 ≤ orderStatisticCoeff n k :=
  (orderStatisticCoeff_pos n k).le

/-- Binomial-product identity rewriting `orderStatisticCoeff n i * i.choose j / (n - i + j)` as
`n.choose (i - j) * (n - 1 - i + j).choose j` for `j ≤ i`. -/
theorem orderStatisticCoeff_mul_choose_div (n : ℕ) (i : Fin n) {j : ℕ} (hj : j ≤ (i : ℕ)) :
    orderStatisticCoeff n i * ((i : ℕ).choose j : ℝ) / ((n - (i : ℕ) + j : ℕ) : ℝ) =
      (n.choose ((i : ℕ) - j) : ℝ) * ((n - 1 - (i : ℕ) + j).choose j : ℝ) := by
  have hi_lt : (i : ℕ) < n := i.isLt
  have hden_pos : 0 < n - (i : ℕ) + j := by omega
  have hnat : n * (n - 1).choose (i : ℕ) * (i : ℕ).choose j =
      n.choose ((i : ℕ) - j) * (n - 1 - (i : ℕ) + j).choose j * (n - (i : ℕ) + j) := by
    let D := ((i : ℕ) - j).factorial * j.factorial * (n - 1 - (i : ℕ)).factorial
    have hD : 0 < D := by positivity
    apply Nat.eq_of_mul_eq_mul_right hD
    have hi_le : (i : ℕ) ≤ n - 1 := by omega
    have hij_le : (i : ℕ) - j ≤ n := by omega
    have hj_le' : j ≤ n - 1 - (i : ℕ) + j := by omega
    have hsub1 : n - 1 - (i : ℕ) + j - j = n - 1 - (i : ℕ) := by omega
    have hsub2 : n - ((i : ℕ) - j) = n - (i : ℕ) + j := by omega
    have hsucc : (n - (i : ℕ) + j) * (n - 1 - (i : ℕ) + j).factorial =
        (n - (i : ℕ) + j).factorial := by
      have h_eq : n - (i : ℕ) + j = (n - 1 - (i : ℕ) + j) + 1 := by omega
      rw [h_eq, Nat.factorial_succ]
    have hL : n * (n - 1).choose (i : ℕ) * (i : ℕ).choose j * D = n.factorial := by
      calc
        n * (n - 1).choose (i : ℕ) * (i : ℕ).choose j * D
            = n * ((n - 1).choose (i : ℕ) *
                ((i : ℕ).choose j * j.factorial * ((i : ℕ) - j).factorial) *
                (n - 1 - (i : ℕ)).factorial) := by dsimp [D]; ring
        _ = n * ((n - 1).choose (i : ℕ) * (i : ℕ).factorial * (n - 1 - (i : ℕ)).factorial) := by
            rw [Nat.choose_mul_factorial_mul_factorial hj]
        _ = n * (n - 1).factorial := by rw [Nat.choose_mul_factorial_mul_factorial hi_le]
        _ = n.factorial := by
            cases n with
            | zero => omega
            | succ m => simp [Nat.factorial_succ]
    have hR : n.choose ((i : ℕ) - j) * (n - 1 - (i : ℕ) + j).choose j * (n - (i : ℕ) + j) * D =
        n.factorial := by
      calc
        n.choose ((i : ℕ) - j) * (n - 1 - (i : ℕ) + j).choose j * (n - (i : ℕ) + j) * D
            = n.choose ((i : ℕ) - j) * ((i : ℕ) - j).factorial *
                ((n - (i : ℕ) + j) *
                  ((n - 1 - (i : ℕ) + j).choose j * j.factorial *
                    (n - 1 - (i : ℕ) + j - j).factorial)) := by
              rw [hsub1]; dsimp [D]; ring
        _ = n.choose ((i : ℕ) - j) * ((i : ℕ) - j).factorial *
              ((n - (i : ℕ) + j) * (n - 1 - (i : ℕ) + j).factorial) := by
              rw [Nat.choose_mul_factorial_mul_factorial hj_le']
        _ = n.choose ((i : ℕ) - j) * ((i : ℕ) - j).factorial * (n - ((i : ℕ) - j)).factorial := by
              rw [hsucc, hsub2]
        _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hij_le
    exact hL.trans hR.symm
  rw [orderStatisticCoeff_eq_mul_choose, div_eq_iff (by exact_mod_cast hden_pos.ne')]
  exact_mod_cast hnat

/-- The real-valued order-statistic density function
`orderStatisticCoeff n k * F(x)^k * (1 - F(x))^(n - 1 - k) * f(x)` associated with cumulative
distribution function `F` and parent density `f`. -/
def orderStatisticPDFReal (n : ℕ) (k : Fin n) (F f : ℝ → ℝ) (x : ℝ) : ℝ :=
  orderStatisticCoeff n k * F x ^ (k : ℕ) * (1 - F x) ^ (n - 1 - (k : ℕ)) * f x

theorem orderStatisticPDFReal_def (n : ℕ) (k : Fin n) (F f : ℝ → ℝ) (x : ℝ) :
    orderStatisticPDFReal n k F f x =
      orderStatisticCoeff n k * F x ^ (k : ℕ) * (1 - F x) ^ (n - 1 - (k : ℕ)) * f x := by
  rfl

@[simp, grind =]
theorem orderStatisticPDFReal_zero (n : ℕ) (F f : ℝ → ℝ) (x : ℝ) :
    orderStatisticPDFReal (n + 1) 0 F f x = ((n : ℝ) + 1) * (1 - F x) ^ n * f x := by
  simp [orderStatisticPDFReal_def]

@[simp, grind =]
theorem orderStatisticPDFReal_last (n : ℕ) (F f : ℝ → ℝ) (x : ℝ) :
    orderStatisticPDFReal (n + 1) (Fin.last n) F f x = ((n : ℝ) + 1) * F x ^ n * f x := by
  simp [orderStatisticPDFReal_def]

theorem orderStatisticPDFReal_nonneg {n : ℕ} (k : Fin n) {F f : ℝ → ℝ} {x : ℝ}
    (hF0 : 0 ≤ F x) (hF1 : F x ≤ 1) (hf : 0 ≤ f x) :
    0 ≤ orderStatisticPDFReal n k F f x := by
  rw [orderStatisticPDFReal_def]
  have h1 : 0 ≤ 1 - F x := sub_nonneg.mpr hF1
  have hc : 0 ≤ orderStatisticCoeff n k := orderStatisticCoeff_nonneg n k
  positivity

@[fun_prop]
theorem measurable_orderStatisticPDFReal {n : ℕ} (k : Fin n) {F f : ℝ → ℝ}
    (hF : Measurable F) (hf : Measurable f) :
    Measurable (orderStatisticPDFReal n k F f) := by
  simp only [show orderStatisticPDFReal n k F f = fun x ↦
    orderStatisticCoeff n k * F x ^ (k : ℕ) * (1 - F x) ^ (n - 1 - (k : ℕ)) * f x from
      funext (orderStatisticPDFReal_def n k F f)]
  fun_prop

/-- The `ℝ≥0∞`-valued order-statistic density relative to Lebesgue measure on `ℝ`. -/
def orderStatisticPDF (n : ℕ) (k : Fin n) (F f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (orderStatisticPDFReal n k F f x)

theorem orderStatisticPDF_def (n : ℕ) (k : Fin n) (F f : ℝ → ℝ) (x : ℝ) :
    orderStatisticPDF n k F f x = ENNReal.ofReal (orderStatisticPDFReal n k F f x) := by
  rfl

@[fun_prop]
theorem measurable_orderStatisticPDF {n : ℕ} (k : Fin n) {F f : ℝ → ℝ}
    (hF : Measurable F) (hf : Measurable f) :
    Measurable (orderStatisticPDF n k F f) :=
  (measurable_orderStatisticPDFReal k hF hf).ennreal_ofReal

private lemma nat_choose_mul_left (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    n.choose j * j = n * (n - 1).choose (j - 1) := by
  rcases n with _ | m
  · omega
  rcases j with _ | i
  · omega
  simpa [mul_comm] using (Nat.add_one_mul_choose_eq m i).symm

private lemma nat_choose_mul_sub (n j : ℕ) (hjn : j < n) :
    n.choose j * (n - j) = n * (n - 1).choose j := by
  have hsub : 1 ≤ n - j := by omega
  have hle : n - j ≤ n := by omega
  have h := nat_choose_mul_left n (n - j) hsub hle
  rw [Nat.choose_symm hjn.le] at h
  have hsub' : n - j - 1 = n - 1 - j := by omega
  have hj_le : j ≤ n - 1 := by omega
  rw [hsub', Nat.choose_symm hj_le] at h
  exact h

/-- Derivative of the binomial tail polynomial `∑_{j = k + 1}^n n.choose j * u^j * (1 - u)^(n - j)`
by telescoping cancellation. -/
theorem hasDerivAt_sum_Icc_choose_mul_pow (n : ℕ) (k : Fin n) (u : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ Finset.Icc ((k : ℕ) + 1) n, (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j))
      (orderStatisticCoeff n k * u ^ (k : ℕ) * (1 - u) ^ (n - 1 - (k : ℕ))) u := by
  have hk_lt : (k : ℕ) < n := k.isLt
  let b : ℕ → ℝ := fun m ↦ (n : ℝ) * ((n - 1).choose m : ℝ) * u ^ m * (1 - u) ^ (n - 1 - m)
  have hterm : ∀ m ∈ Finset.Ico (k : ℕ) n,
      HasDerivAt (fun t : ℝ ↦ (n.choose (m + 1) : ℝ) * t ^ (m + 1) * (1 - t) ^ (n - (m + 1)))
        (b m - b (m + 1)) u := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    by_cases hmn : m + 1 = n
    · subst hmn
      have hfn : (fun t : ℝ ↦ ((m + 1).choose (m + 1) : ℝ) * t ^ (m + 1) *
          (1 - t) ^ (m + 1 - (m + 1))) = fun t : ℝ ↦ t ^ (m + 1) := by
        ext t; simp
      rw [hfn]
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * u ^ m) u := by
        simpa using hasDerivAt_pow (m + 1) u
      refine hd.congr_deriv ?_
      dsimp [b]
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
      simp
    · have hm_lt : m + 1 < n := by omega
      have hpow1 : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * u ^ m) u := by
        simpa using hasDerivAt_pow (m + 1) u
      have hpow2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n - (m + 1)))
          (-(((n - (m + 1) : ℕ) : ℝ) * (1 - u) ^ (n - 1 - (m + 1)))) u := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u :=
          (hasDerivAt_id u).const_sub (1 : ℝ)
        refine (h1.fun_pow (n - (m + 1))).congr_deriv ?_
        have h_eq : n - (m + 1) - 1 = n - 1 - (m + 1) := by omega
        rw [h_eq]
        ring
      have hmul := (hpow1.const_mul ((n.choose (m + 1) : ℝ))).mul hpow2
      refine hmul.congr_deriv ?_
      have hc1 : (n.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
          (n : ℝ) * ((n - 1).choose m : ℝ) := by
        exact_mod_cast nat_choose_mul_left n (m + 1) (by omega) hm_lt.le
      have hc2 : (n.choose (m + 1) : ℝ) * ((n - (m + 1) : ℕ) : ℝ) =
          (n : ℝ) * ((n - 1).choose (m + 1) : ℝ) := by
        exact_mod_cast nat_choose_mul_sub n (m + 1) hm_lt
      have hsub2 : n - 1 - m = n - (m + 1) := by omega
      dsimp [b]
      rw [hsub2]
      linear_combination u ^ m * (1 - u) ^ (n - (m + 1)) * hc1 -
        u ^ (m + 1) * (1 - u) ^ (n - 1 - (m + 1)) * hc2
  have hsum := HasDerivAt.fun_sum hterm
  have hfun : (fun t : ℝ ↦ ∑ j ∈ Finset.Icc ((k : ℕ) + 1) n,
        (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j)) =
      fun t : ℝ ↦ ∑ m ∈ Finset.Ico (k : ℕ) n,
        (n.choose (m + 1) : ℝ) * t ^ (m + 1) * (1 - t) ^ (n - (m + 1)) := by
    ext t
    symm
    refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_Icc]; omega
    · intro m₁ _ m₂ _ h; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intros; rfl
  rw [hfun]
  refine hsum.congr_deriv ?_
  have htel : ∑ m ∈ Finset.Ico (k : ℕ) n, (b m - b (m + 1)) = b (k : ℕ) - b n := by
    have hsub := Finset.sum_Ico_sub b hk_lt.le
    calc
      ∑ m ∈ Finset.Ico (k : ℕ) n, (b m - b (m + 1))
          = -∑ m ∈ Finset.Ico (k : ℕ) n, (b (m + 1) - b m) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = -(b n - b (k : ℕ)) := by rw [hsub]
      _ = b (k : ℕ) - b n := by ring
  have hbn : b n = 0 := by
    dsimp [b]
    rw [Nat.choose_eq_zero_of_lt (by omega : n - 1 < n)]
    simp
  rw [htel, hbn, sub_zero, orderStatisticCoeff_eq_mul_choose]

private lemma lintegral_Iic_orderStatisticPDF {n : ℕ} (k : Fin n) {μ : Measure ℝ}
    {f : ℝ → ℝ} (hf_meas : AEMeasurable f volume)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (s : Set ℝ) (hs : MeasurableSet s) :
    (volume.withDensity (orderStatisticPDF n k (cdf μ) f)) s =
      ∫⁻ x in s, ENNReal.ofReal
        (orderStatisticCoeff n k * cdf μ x ^ (k : ℕ) * (1 - cdf μ x) ^ (n - 1 - (k : ℕ))) ∂μ := by
  let g : ℝ → ℝ := fun u ↦ orderStatisticCoeff n k * u ^ (k : ℕ) * (1 - u) ^ (n - 1 - (k : ℕ))
  have hg_meas : Measurable fun x ↦ ENNReal.ofReal (g (cdf μ x)) := by
    have hcdf : Measurable (cdf μ) := (monotone_cdf μ).measurable
    dsimp [g]
    fun_prop
  have h1 : (∫⁻ x in s, ENNReal.ofReal (g (cdf μ x)) ∂μ) =
      ∫⁻ x in s, ENNReal.ofReal (g (cdf μ x)) ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :=
    congrArg (fun ν : Measure ℝ ↦ ∫⁻ x in s, ENNReal.ofReal (g (cdf μ x)) ∂ν) hμ
  change _ = ∫⁻ x in s, ENNReal.ofReal (g (cdf μ x)) ∂μ
  rw [withDensity_apply _ hs, h1,
    setLIntegral_withDensity_eq_lintegral_mul₀ hf_meas.ennreal_ofReal hg_meas.aemeasurable hs]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  have hg_nn : 0 ≤ g (cdf μ x) := by
    dsimp [g]
    have h0 := cdf_nonneg μ x
    have h1 : 0 ≤ 1 - cdf μ x := sub_nonneg.mpr (cdf_le_one μ x)
    have hc := orderStatisticCoeff_nonneg n k
    positivity
  rw [orderStatisticPDF_def, orderStatisticPDFReal_def, Pi.mul_apply,
    mul_comm (ENNReal.ofReal (f x)), ← ENNReal.ofReal_mul hg_nn, mul_comm]

private lemma integral_poly_orderStatistic {n : ℕ} (k : Fin n) (c : ℝ) :
    ∫ u in (0 : ℝ)..c,
        orderStatisticCoeff n k * u ^ (k : ℕ) * (1 - u) ^ (n - 1 - (k : ℕ)) =
      ∑ j ∈ Finset.Icc ((k : ℕ) + 1) n, (n.choose j : ℝ) * c ^ j * (1 - c) ^ (n - j) := by
  let P : ℝ → ℝ := fun t ↦
    ∑ j ∈ Finset.Icc ((k : ℕ) + 1) n, (n.choose j : ℝ) * t ^ j * (1 - t) ^ (n - j)
  have hcont : Continuous (fun u : ℝ ↦
      orderStatisticCoeff n k * u ^ (k : ℕ) * (1 - u) ^ (n - 1 - (k : ℕ))) := by fun_prop
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) c, HasDerivAt P
      (orderStatisticCoeff n k * x ^ (k : ℕ) * (1 - x) ^ (n - 1 - (k : ℕ))) x :=
    fun x _ ↦ hasDerivAt_sum_Icc_choose_mul_pow n k x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 c)]
  have hP0 : P 0 = 0 := by
    dsimp [P]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [zero_pow (by omega : j ≠ 0)]
    ring
  rw [hP0, sub_zero]

/-- **Order-statistic density theorem.** If `μ = volume.withDensity (ENNReal.ofReal ∘ f)` is a
probability measure on `ℝ` for an almost-everywhere measurable function `f : ℝ → ℝ`, then the
`k`-th order statistic of `n` independent `μ`-distributed coordinates has Lebesgue density
`orderStatisticPDF n k (cdf μ) f`. -/
theorem map_orderStatistic_pi_withDensity {n : ℕ} (k : Fin n) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf_meas : AEMeasurable f volume)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    (Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k) =
      volume.withDensity (orderStatisticPDF n k (cdf μ) f) := by
  have hnoAtoms : NullSingletonClass μ := by rw [hμ]; infer_instance
  let g : ℝ → ℝ := fun u ↦ orderStatisticCoeff n k * u ^ (k : ℕ) * (1 - u) ^ (n - 1 - (k : ℕ))
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_nn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ g u := by
    intro u hu
    dsimp [g]
    have h0 : 0 ≤ u := hu.1
    have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have hc := orderStatisticCoeff_nonneg n k
    positivity
  have hmap_cdf : μ.map (cdf μ) = volume.restrict (Icc (0 : ℝ) 1) :=
    Measure.cdf_map_eq_volume_restrict μ
  have hcdf_meas : Measurable (cdf μ) := (monotone_cdf μ).measurable
  let ν := volume.withDensity (orderStatisticPDF n k (cdf μ) f)
  have hν_univ : ν univ = 1 := by
    rw [lintegral_Iic_orderStatisticPDF k hf_meas hμ univ MeasurableSet.univ,
      Measure.restrict_univ]
    have hl : ∫⁻ x, ENNReal.ofReal (g (cdf μ x)) ∂μ =
        ∫⁻ u, ENNReal.ofReal (g u) ∂(μ.map (cdf μ)) :=
      (lintegral_map hg_cont.measurable.ennreal_ofReal hcdf_meas).symm
    rw [hl, hmap_cdf, ← ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hg_nn)),
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_poly_orderStatistic k 1]
    have hsum1 : (∑ j ∈ Finset.Icc ((k : ℕ) + 1) n,
        (n.choose j : ℝ) * (1 : ℝ) ^ j * (1 - 1) ^ (n - j)) = 1 := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro j hj hjn
        rw [Finset.mem_Icc] at hj
        rw [sub_self, zero_pow (by omega : n - j ≠ 0)]
        ring
      · intro hn
        exfalso
        exact hn (Finset.mem_Icc.mpr ⟨k.isLt, le_rfl⟩)
    rw [hsum1, ENNReal.ofReal_one]
  have hprob_ν : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hprob_map : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)) :=
    (Measure.isProbabilityMeasure_map_iff (TauCeti.measurable_orderStatistic k).aemeasurable).2
      inferInstance
  refine (Measure.cdf_eq_iff _ _).mp ?_
  ext t
  rw [cdf_map_orderStatistic_pi k t]
  have hplat : μ.restrict (Iic t) = μ.restrict (cdf μ ⁻¹' Iic (cdf μ t)) := by
    refine Measure.restrict_congr_set ?_
    have hsub : Iic t ⊆ cdf μ ⁻¹' Iic (cdf μ t) := fun x hx ↦ monotone_cdf μ hx
    rw [ae_eq_set]
    have hnull : (Iic t \ cdf μ ⁻¹' Iic (cdf μ t)) = ∅ := Set.sdiff_eq_empty.mpr hsub
    refine ⟨by rw [hnull, measure_empty], ?_⟩
    have hdiff : (cdf μ ⁻¹' Iic (cdf μ t)) \ Iic t = {z | t < z ∧ cdf μ t = cdf μ z} := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_Iic, not_le, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hle, hlt⟩
        exact ⟨hlt, le_antisymm (monotone_cdf μ hlt.le) hle⟩
      · rintro ⟨hlt, heq⟩
        exact ⟨heq.symm.le, hlt⟩
    rw [hdiff]
    exact Measure.measure_plateau_eq_zero
  have hν_Iic : ν (Iic t) = ENNReal.ofReal
      (∑ j ∈ Finset.Icc ((k : ℕ) + 1) n,
        (n.choose j : ℝ) * cdf μ t ^ j * (1 - cdf μ t) ^ (n - j)) := by
    rw [lintegral_Iic_orderStatisticPDF k hf_meas hμ (Iic t) measurableSet_Iic, hplat,
      ← setLIntegral_map measurableSet_Iic hg_cont.measurable.ennreal_ofReal hcdf_meas,
      hmap_cdf, Measure.restrict_restrict measurableSet_Iic]
    have hinter : Iic (cdf μ t) ∩ Icc (0 : ℝ) 1 = Icc 0 (cdf μ t) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      have h1 := cdf_le_one μ t
      exact ⟨fun ⟨h, h0, _⟩ ↦ ⟨h0, h⟩, fun ⟨h0, h⟩ ↦ ⟨h, h0, h.trans h1⟩⟩
    rw [hinter, ← ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc
      ((ae_restrict_iff' measurableSet_Icc).mpr
        (.of_forall fun u hu ↦ hg_nn u ⟨hu.1, hu.2.trans (cdf_le_one μ t)⟩)),
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (cdf_nonneg μ t), integral_poly_orderStatistic k (cdf μ t)]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc ((k : ℕ) + 1) n,
      (n.choose j : ℝ) * cdf μ t ^ j * (1 - cdf μ t) ^ (n - j) := by
    rw [← cdf_map_orderStatistic_pi k t]
    exact cdf_nonneg _ t
  rw [cdf_eq_real ν t, measureReal_def, hν_Iic, ENNReal.toReal_ofReal hsum_nn]

/-- Random-variable form of `map_orderStatistic_pi_withDensity` for an independent identically
distributed family `X : Fin n → Ω → ℝ`. -/
theorem hasLaw_orderStatistic_iid_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (k : Fin n) {X : Fin n → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_meas : AEMeasurable f volume)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    HasLaw (fun ω ↦ TauCeti.orderStatistic k (fun i ↦ X i ω))
      (volume.withDensity (orderStatisticPDF n k (cdf μ) f)) P := by
  rw [← map_orderStatistic_pi_withDensity k hf_meas hμ]
  exact (hasLaw_map (TauCeti.measurable_orderStatistic k).aemeasurable).comp
    (hindep.hasLaw_pi hlaw)

/-- Bochner integral of a measurable test function of `TauCeti.orderStatistic k` against the
product law `Measure.pi (fun _ ↦ μ)` with density `f`. -/
theorem integral_orderStatistic_pi_withDensity_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (k : Fin n) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hf_meas : AEMeasurable f volume) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) {g : ℝ → E}
    (hg : AEStronglyMeasurable g (volume.withDensity (orderStatisticPDF n k (cdf μ) f))) :
    ∫ x, g (TauCeti.orderStatistic k x) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ∫ u, orderStatisticPDFReal n k (cdf μ) f u • g u := by
  have hmap := map_orderStatistic_pi_withDensity k hf_meas hμ
  have hg' : AEStronglyMeasurable g
      ((Measure.pi fun _ : Fin n ↦ μ).map (TauCeti.orderStatistic k)) := hmap ▸ hg
  rw [← integral_map (TauCeti.measurable_orderStatistic k).aemeasurable hg', hmap]
  have hpdf_meas : AEMeasurable (orderStatisticPDFReal n k (cdf μ) f) volume := by
    have hcdf : Measurable (cdf μ) := (monotone_cdf μ).measurable
    simp only [show orderStatisticPDFReal n k (cdf μ) f = fun x ↦
      orderStatisticCoeff n k * cdf μ x ^ (k : ℕ) * (1 - cdf μ x) ^ (n - 1 - (k : ℕ)) * f x from
        funext (orderStatisticPDFReal_def n k (cdf μ) f)]
    exact (((measurable_const.mul (hcdf.pow_const _)).mul
      ((measurable_const.sub hcdf).pow_const _)).aemeasurable).mul hf_meas
  have hpdf_nn : 0 ≤ᵐ[volume] orderStatisticPDFReal n k (cdf μ) f :=
    .of_forall fun u ↦ orderStatisticPDFReal_nonneg k (cdf_nonneg μ u) (cdf_le_one μ u)
      (hf_nonneg u)
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal hpdf_meas hpdf_nn g

/-- Bochner integral of `g (TauCeti.orderStatistic k (fun i ↦ X i ω))` for an independent
identically distributed sample with density `f`. -/
private
theorem integral_orderStatistic_iid_eq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {n : ℕ} (k : Fin n) {X : Fin n → Ω → ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf_meas : AEMeasurable f volume) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) {g : ℝ → E}
    (hg : AEStronglyMeasurable g (volume.withDensity (orderStatisticPDF n k (cdf μ) f))) :
    ∫ ω, g (TauCeti.orderStatistic k (fun i ↦ X i ω)) ∂P =
      ∫ u, orderStatisticPDFReal n k (cdf μ) f u • g u := by
  have hord := hasLaw_orderStatistic_iid_withDensity k hf_meas hμ hindep hlaw
  change ∫ ω, (g ∘ fun ω ↦ TauCeti.orderStatistic k (fun i ↦ X i ω)) ω ∂P = _
  rw [hord.integral_comp hg]
  have hpdf_meas : AEMeasurable (orderStatisticPDFReal n k (cdf μ) f) volume := by
    have hcdf : Measurable (cdf μ) := (monotone_cdf μ).measurable
    simp only [show orderStatisticPDFReal n k (cdf μ) f = fun x ↦
      orderStatisticCoeff n k * cdf μ x ^ (k : ℕ) * (1 - cdf μ x) ^ (n - 1 - (k : ℕ)) * f x from
        funext (orderStatisticPDFReal_def n k (cdf μ) f)]
    exact (((measurable_const.mul (hcdf.pow_const _)).mul
      ((measurable_const.sub hcdf).pow_const _)).aemeasurable).mul hf_meas
  have hpdf_nn : 0 ≤ᵐ[volume] orderStatisticPDFReal n k (cdf μ) f :=
    .of_forall fun u ↦ orderStatisticPDFReal_nonneg k (cdf_nonneg μ u) (cdf_le_one μ u)
      (hf_nonneg u)
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal hpdf_meas hpdf_nn g

end Density

/-! ### 2. Rényi's Exponential Order-Statistic Spacing Representation -/

section Renyi

/-- Rényi's linear spacing transformation mapping normalized exponential spacings `z : Fin n → ℝ`
to sorted coordinates `i ↦ ∑_{m ≤ i} z_m / (n - m)`. -/
def renyiSpacingMap (n : ℕ) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ m : Fin n, if (m : ℕ) ≤ (i : ℕ) then z m / ((n : ℝ) - (m : ℕ)) else 0

theorem renyiSpacingMap_def (n : ℕ) (z : Fin n → ℝ) (i : Fin n) :
    renyiSpacingMap n z i =
      ∑ m : Fin n, if (m : ℕ) ≤ (i : ℕ) then z m / ((n : ℝ) - (m : ℕ)) else 0 := by
  rfl

@[simp, grind =]
theorem renyiSpacingMap_zero (n : ℕ) (z : Fin (n + 1) → ℝ) :
    renyiSpacingMap (n + 1) z 0 = z 0 / ((n : ℝ) + 1) := by
  rw [renyiSpacingMap_def, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm0
    have : ¬ (m : ℕ) ≤ 0 := by
      intro hle
      exact hm0 (Fin.ext (Nat.eq_zero_of_le_zero hle))
    simp [this]
  · simp

@[fun_prop]
theorem measurable_renyiSpacingMap (n : ℕ) : Measurable (renyiSpacingMap n) := by
  rw [show renyiSpacingMap n = fun (z : Fin n → ℝ) (i : Fin n) ↦
      ∑ m : Fin n, if (m : ℕ) ≤ (i : ℕ) then z m / ((n : ℝ) - (m : ℕ)) else 0 by
    ext z i
    exact renyiSpacingMap_def n z i]
  fun_prop

/-- Coordinate-sum preservation of Rényi's spacing map: `∑_i (renyiSpacingMap n z i) = ∑_m z_m`. -/
theorem sum_renyiSpacingMap (n : ℕ) (z : Fin n → ℝ) :
    ∑ i : Fin n, renyiSpacingMap n z i = ∑ m : Fin n, z m := by
  simp only [renyiSpacingMap_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ (m : ℕ) ≤ (i : ℕ)) = Finset.Ici m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, Fin.le_def]
  rw [← Finset.sum_filter, hfilt, Finset.sum_const, Fin.card_Ici, nsmul_eq_mul]
  have hlt : (m : ℕ) < n := m.isLt
  have hne : (n : ℝ) - (m : ℕ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  rw [Nat.cast_sub hlt.le]
  exact mul_div_cancel₀ (z m) hne

private def renyiSpacingInv (n : ℕ) (y : Fin n → ℝ) (m : Fin n) : ℝ :=
  ((n : ℝ) - (m : ℕ)) * (y m - if hm : (m : ℕ) = 0 then 0 else y ⟨(m : ℕ) - 1, by omega⟩)

private lemma renyiSpacing_left_inv (n : ℕ) (z : Fin n → ℝ) :
    renyiSpacingInv n (renyiSpacingMap n z) = z := by
  ext m
  have hlt : (m : ℕ) < n := m.isLt
  have hne : (n : ℝ) - (m : ℕ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  dsimp [renyiSpacingInv]
  split_ifs with hm0
  · rw [sub_zero, renyiSpacingMap_def, Finset.sum_eq_single m]
    · simp [mul_div_cancel₀ _ hne]
    · intro k _ hk
      have : ¬ (k : ℕ) ≤ (m : ℕ) := fun hle ↦ hk (Fin.ext (by omega))
      simp [this]
    · simp
  · let m' : Fin n := ⟨(m : ℕ) - 1, by omega⟩
    have hdiff : renyiSpacingMap n z m - renyiSpacingMap n z m' =
        z m / ((n : ℝ) - (m : ℕ)) := by
      simp only [renyiSpacingMap_def, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single m]
      · have hnot : ¬ (m : ℕ) ≤ (m' : ℕ) := by dsimp [m']; omega
        simp [hnot]
      · intro k _ hkm
        by_cases hkm_le : (k : ℕ) ≤ (m : ℕ)
        · have hk' : (k : ℕ) ≤ (m' : ℕ) := by
            have hne_val : (k : ℕ) ≠ (m : ℕ) := fun h ↦ hkm (Fin.ext h)
            dsimp [m']; omega
          simp [hkm_le, hk']
        · have hk' : ¬ (k : ℕ) ≤ (m' : ℕ) := by dsimp [m']; omega
          simp [hkm_le, hk']
      · simp
    rw [hdiff, mul_div_cancel₀ _ hne]

private lemma renyiSpacing_right_inv (n : ℕ) (y : Fin n → ℝ) :
    renyiSpacingMap n (renyiSpacingInv n y) = y := by
  ext i
  rw [renyiSpacingMap_def]
  have hterm : ∀ m : Fin n,
      (if (m : ℕ) ≤ (i : ℕ) then renyiSpacingInv n y m / ((n : ℝ) - (m : ℕ)) else 0) =
        if (m : ℕ) ≤ (i : ℕ) then
          (y m - if hm : (m : ℕ) = 0 then 0 else y ⟨(m : ℕ) - 1, by omega⟩)
        else 0 := by
    intro m
    by_cases hmi : (m : ℕ) ≤ (i : ℕ)
    · simp only [hmi, ↓reduceIte, renyiSpacingInv]
      have hne : (n : ℝ) - (m : ℕ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast m.isLt.ne')
      exact mul_div_cancel_left₀ _ hne
    · simp [hmi]
  simp_rw [hterm]
  have hi_lt : (i : ℕ) < n := i.isLt
  let f : ℕ → ℝ := fun k ↦ if hk : k = 0 then 0 else
    if hk' : k - 1 < n then y ⟨k - 1, hk'⟩ else 0
  have hbij : (∑ m : Fin n, if (m : ℕ) ≤ (i : ℕ) then
        (y m - if hm : (m : ℕ) = 0 then 0 else y ⟨(m : ℕ) - 1, by omega⟩) else 0) =
      ∑ k ∈ Finset.range ((i : ℕ) + 1), (f (k + 1) - f k) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ ↦ (m : ℕ)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter] at hm
      rw [Finset.mem_range]
      omega
    · intro m₁ _ m₂ _ h; exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, rfl⟩
    · intro m hm
      have hm_lt : (m : ℕ) < n := m.isLt
      have hf1 : f ((m : ℕ) + 1) = y m := by
        simp [f, hm_lt]
      have hf0 : f (m : ℕ) = if hm0 : (m : ℕ) = 0 then 0 else y ⟨(m : ℕ) - 1, by omega⟩ := by
        dsimp [f]
        split_ifs with hm0 hlt'
        · rfl
        · rfl
        · omega
      rw [hf1, hf0]
  rw [hbij, Finset.sum_range_sub f ((i : ℕ) + 1)]
  simp [f, hi_lt]

private def renyiSpacingLinearEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun := renyiSpacingMap n
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, renyiSpacingMap_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, renyiSpacingMap_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  invFun := renyiSpacingInv n
  left_inv := renyiSpacing_left_inv n
  right_inv := renyiSpacing_right_inv n

private lemma det_renyiSpacingLinearEquiv (n : ℕ) :
    LinearMap.det (renyiSpacingLinearEquiv n).toLinearMap = ((n.factorial : ℝ))⁻¹ := by
  let b := Pi.basisFun ℝ (Fin n)
  let M := LinearMap.toMatrix b b (renyiSpacingLinearEquiv n).toLinearMap
  rw [← LinearMap.det_toMatrix b, ← Matrix.det_transpose]
  have hM : ∀ i m : Fin n, M i m =
      if (m : ℕ) ≤ (i : ℕ) then ((n : ℝ) - (m : ℕ))⁻¹ else 0 := by
    intro i m
    simp only [M, b, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change renyiSpacingMap n (Pi.single m 1) i = _
    rw [renyiSpacingMap_def, Finset.sum_eq_single m]
    · simp [one_div]
    · intro k _ hkm
      simp [Pi.single_eq_of_ne hkm]
    · simp
  have htri : M.transpose.BlockTriangular id := by
    intro m i hlt
    change M i m = 0
    rw [hM]
    have : ¬ (m : ℕ) ≤ (i : ℕ) := not_le.mpr hlt
    simp [this]
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : (∏ m : Fin n, M.transpose m m) = (∏ m : Fin n, ((n : ℝ) - (m : ℕ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    change M m m = _
    rw [hM]
    simp
  rw [hdiag]
  congr 1
  have hprod_nat : ∀ k : ℕ, (∏ m : Fin k, ((k : ℝ) - (m : ℕ))) = (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_succ, Nat.factorial_succ]
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      have hcongr : (∏ x : Fin k, ((k : ℝ) + 1 - ((x : ℕ) + 1))) =
          ∏ x : Fin k, ((k : ℝ) - (x : ℕ)) :=
        Finset.prod_congr rfl fun x _ ↦ by ring
      rw [hcongr, ih]
      push_cast
      ring
  exact hprod_nat n

private lemma forall_pos_renyiSpacingInv_iff (n : ℕ) (y : Fin n → ℝ) :
    (∀ m : Fin n, 0 < renyiSpacingInv n y m) ↔ (StrictMono y ∧ ∀ i : Fin n, 0 < y i) := by
  constructor
  · intro h
    have hstep : ∀ m : Fin n,
        (if hm : (m : ℕ) = 0 then 0 else y ⟨(m : ℕ) - 1, by omega⟩) < y m := by
      intro m
      have hm := h m
      dsimp [renyiSpacingInv] at hm
      have hfac : 0 < (n : ℝ) - (m : ℕ) := sub_pos.mpr (by exact_mod_cast m.isLt)
      exact sub_pos.mp (pos_of_mul_pos_right hm hfac.le)
    have hmono : StrictMono y := by
      rcases n with _ | k
      · exact Subsingleton.strictMono y
      · refine Fin.strictMono_iff_lt_succ.mpr fun m ↦ ?_
        have hs := hstep m.succ
        simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at hs
        exact hs
    refine ⟨hmono, fun i ↦ ?_⟩
    have h0 := hstep ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    simp only [↓reduceDIte] at h0
    exact h0.trans_le (hmono.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  · rintro ⟨hmono, hpos⟩ m
    dsimp [renyiSpacingInv]
    have hfac : 0 < (n : ℝ) - (m : ℕ) := sub_pos.mpr (by exact_mod_cast m.isLt)
    refine mul_pos hfac (sub_pos.mpr ?_)
    split_ifs with hm0
    · exact hpos m
    · exact hmono (show (⟨(m : ℕ) - 1, by omega⟩ : Fin n) < m by
        rw [Fin.lt_def]; dsimp; omega)

/-- **Rényi's joint representation theorem (Rényi, 1953).** For rate `0 < r`, the sorted vector of
`n` independent `expMeasure r` variables has the exact same joint distribution on `Fin n → ℝ` as
`renyiSpacingMap n` applied to `n` independent `expMeasure r` variables. -/
theorem map_orderStatistics_pi_expMeasure_eq_renyiSpacingMap {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map (fun x i ↦ TauCeti.orderStatistic i x) =
      (Measure.pi fun _ : Fin n ↦ expMeasure r).map (renyiSpacingMap n) := by
  classical
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hnoAtoms : NullSingletonClass (expMeasure r) := by
    rw [expMeasure_eq_withDensity]
    infer_instance
  let g₁ : ℝ → ℝ≥0∞ := fun x ↦ if 0 < x then ENNReal.ofReal (r * rexp (-(r * x))) else 0
  have hg₁_meas : Measurable g₁ :=
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have hexp_g₁ : expMeasure r = volume.withDensity g₁ := by
    rw [expMeasure_eq_withDensity]
    refine withDensity_congr_ae ?_
    have h0 : (volume : Measure ℝ) ({0}ᶜ)ᶜ = 0 := by simp
    rw [eventuallyEq_iff_exists_mem]
    refine ⟨{0}ᶜ, mem_ae_iff.mpr h0, fun x hx ↦ ?_⟩
    have hne : x ≠ 0 := hx
    rw [exponentialPDF_eq]
    dsimp [g₁]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have h1 : ¬ 0 ≤ x := not_le.mpr hlt
      have h2 : ¬ 0 < x := not_lt.mpr hlt.le
      simp [h1, h2]
    · exact absurd rfl hne
    · simp [hgt.le, hgt]
  have hsigma : SigmaFinite ((volume : Measure ℝ).withDensity g₁) := by
    rw [← hexp_g₁]; infer_instance
  have hpi : (Measure.pi fun _ : Fin n ↦ expMeasure r) =
      volume.withDensity (fun z : Fin n → ℝ ↦ ∏ m : Fin n, g₁ (z m)) := by
    simp_rw [hexp_g₁]
    exact TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ)) (fun _ ↦ hg₁_meas)
  have hprod_formula : ∀ z : Fin n → ℝ,
      (∏ m : Fin n, g₁ (z m)) =
        if (∀ m : Fin n, 0 < z m) then
          ENNReal.ofReal (r ^ n * rexp (-(r * ∑ m : Fin n, z m)))
        else 0 := by
    intro z
    by_cases hz : ∀ m : Fin n, 0 < z m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h]
      have h1 : (∏ m : Fin n, g₁ (z m)) =
          ∏ m : Fin n, ENNReal.ofReal (r * rexp (-(r * z m))) :=
        Finset.prod_congr rfl fun m _ ↦ by
          dsimp [g₁]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (hz m) h]
      rw [h1, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
      congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum]
      congr 2
      simp [Finset.mul_sum]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
      push Not at hz
      obtain ⟨m, hm⟩ := hz
      refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
      dsimp [g₁]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hm)]
  let A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := (renyiSpacingLinearEquiv n).toContinuousLinearEquiv
  have hmapA : (fun z : Fin n → ℝ ↦ (0 : Fin n → ℝ) + A z) = renyiSpacingMap n := by
    ext z i; simp [A, renyiSpacingLinearEquiv]
  have hAsymm : ∀ y : Fin n → ℝ, A.symm (y - 0) = renyiSpacingInv n y := fun y ↦ by
    simp [A, renyiSpacingLinearEquiv]
  have hdet : ENNReal.ofReal |(LinearMap.det (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))⁻¹| =
      (n.factorial : ℝ≥0∞) := by
    change ENNReal.ofReal |(LinearMap.det (renyiSpacingLinearEquiv n).toLinearMap)⁻¹| = _
    rw [det_renyiSpacingLinearEquiv n, inv_inv, abs_of_nonneg (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  rw [map_orderStatistics_pi, hpi, ← hmapA,
    Measure.map_affine_withDensity volume A 0 (fun z ↦ ∏ m : Fin n, g₁ (z m))]
  have hdens : (fun y : Fin n → ℝ ↦
      ENNReal.ofReal |(LinearMap.det (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))⁻¹| *
        ∏ m : Fin n, g₁ (A.symm (y - 0) m)) =
      fun y : Fin n → ℝ ↦ (n.factorial : ℝ≥0∞) *
        {y : Fin n → ℝ | StrictMono y}.indicator (fun y ↦ ∏ m : Fin n, g₁ (y m)) y := by
    ext y
    rw [hdet, hAsymm, hprod_formula (renyiSpacingInv n y)]
    have hsum_inv : ∑ m : Fin n, renyiSpacingInv n y m = ∑ i : Fin n, y i := by
      calc
        ∑ m : Fin n, renyiSpacingInv n y m
            = ∑ i : Fin n, renyiSpacingMap n (renyiSpacingInv n y) i :=
              (sum_renyiSpacingMap n _).symm
        _ = ∑ i : Fin n, y i := by rw [renyiSpacing_right_inv]
    rw [hsum_inv]
    by_cases hmono : StrictMono y
    · rw [Set.indicator_of_mem hmono, hprod_formula y]
      by_cases hy : ∀ i : Fin n, 0 < y i
      · have hinv : ∀ m : Fin n, 0 < renyiSpacingInv n y m :=
          (forall_pos_renyiSpacingInv_iff n y).mpr ⟨hmono, hy⟩
        simp [hinv, hy]
      · have hinv : ¬ ∀ m : Fin n, 0 < renyiSpacingInv n y m :=
          fun h ↦ hy ((forall_pos_renyiSpacingInv_iff n y).mp h).2
        simp [hinv, hy]
    · rw [Set.indicator_of_notMem hmono]
      have hinv : ¬ ∀ m : Fin n, 0 < renyiSpacingInv n y m :=
        fun h ↦ hmono ((forall_pos_renyiSpacingInv_iff n y).mp h).1
      simp [hinv]
  rw [hdens]
  change _ = volume.withDensity ((n.factorial : ℝ≥0∞) •
      {y : Fin n → ℝ | StrictMono y}.indicator (fun y ↦ ∏ m : Fin n, g₁ (y m)))
  rw [withDensity_smul' _ _ (ENNReal.natCast_ne_top _),
    withDensity_indicator measurableSet_setOf_strictMono, Nat.cast_smul_eq_nsmul,
    restrict_withDensity measurableSet_setOf_strictMono]

/-- Marginal Rényi spacing representation for the `i`-th exponential order statistic. -/
theorem map_orderStatistic_pi_expMeasure {n : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin n) :
    (Measure.pi fun _ : Fin n ↦ expMeasure r).map (TauCeti.orderStatistic i) =
      (Measure.pi fun _ : Fin n ↦ expMeasure r).map (fun z ↦ renyiSpacingMap n z i) := by
  have hjoint := congrArg (Measure.map fun y : Fin n → ℝ ↦ y i)
    (map_orderStatistics_pi_expMeasure_eq_renyiSpacingMap (n := n) hr)
  rw [Measure.map_map (measurable_pi_apply i) (by fun_prop),
    Measure.map_map (measurable_pi_apply i) (measurable_renyiSpacingMap n)] at hjoint
  exact hjoint

/-- Joint `HasLaw` Rényi representation for an independent exponential family `E`. -/
theorem hasLaw_orderStatistics_iid_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {r : ℝ} (hr : 0 < r) {E : Fin n → Ω → ℝ}
    (hindep : iIndepFun E P) (hlaw : ∀ j, HasLaw (E j) (expMeasure r) P) :
    HasLaw (fun ω i ↦ TauCeti.orderStatistic i (fun j ↦ E j ω))
      ((Measure.pi fun _ : Fin n ↦ expMeasure r).map (renyiSpacingMap n)) P := by
  rw [← map_orderStatistics_pi_expMeasure_eq_renyiSpacingMap hr]
  have hs : Measurable (fun x : Fin n → ℝ ↦ fun i ↦ TauCeti.orderStatistic i x) := by fun_prop
  exact (hasLaw_map hs.aemeasurable).comp (hindep.hasLaw_pi hlaw)

/-- Marginal `HasLaw` Rényi representation for the `i`-th order statistic of an independent
exponential sample `E`. -/
theorem hasLaw_orderStatistic_iid_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {r : ℝ} (hr : 0 < r) {E : Fin n → Ω → ℝ}
    (hindep : iIndepFun E P) (hlaw : ∀ j, HasLaw (E j) (expMeasure r) P) (i : Fin n) :
    HasLaw (fun ω ↦ TauCeti.orderStatistic i (fun j ↦ E j ω))
      ((Measure.pi fun _ : Fin n ↦ expMeasure r).map (fun z ↦ renyiSpacingMap n z i)) P := by
  rw [← map_orderStatistic_pi_expMeasure hr i]
  exact (hasLaw_map (TauCeti.measurable_orderStatistic i).aemeasurable).comp
    (hindep.hasLaw_pi hlaw)

/-- Exact harmonic-sum mean of the `i`-th exponential order statistic:
`∫ x, orderStatistic i x ∂(expMeasure r)^n = r⁻¹ * ∑_{m ≤ i} 1 / (n - m)`. -/
theorem integral_orderStatistic_expMeasure {n : ℕ} {r : ℝ} (hr : 0 < r) (i : Fin n) :
    ∫ x, TauCeti.orderStatistic i x ∂(Measure.pi fun _ : Fin n ↦ expMeasure r) =
      r⁻¹ * ∑ m : Fin n, if (m : ℕ) ≤ (i : ℕ) then 1 / ((n : ℝ) - (m : ℕ)) else 0 := by
  let μpi := Measure.pi fun _ : Fin n ↦ expMeasure r
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hmap := map_orderStatistic_pi_expMeasure (n := n) hr i
  have hid : AEStronglyMeasurable (id : ℝ → ℝ) (μpi.map (TauCeti.orderStatistic i)) :=
    measurable_id.aestronglyMeasurable
  have hid' : AEStronglyMeasurable (id : ℝ → ℝ) (μpi.map (fun z ↦ renyiSpacingMap n z i)) :=
    measurable_id.aestronglyMeasurable
  calc
    ∫ x, TauCeti.orderStatistic i x ∂μpi
        = ∫ u, u ∂(μpi.map (TauCeti.orderStatistic i)) :=
          (integral_map (TauCeti.measurable_orderStatistic i).aemeasurable hid).symm
    _ = ∫ u, u ∂(μpi.map (fun z ↦ renyiSpacingMap n z i)) := by rw [hmap]
    _ = ∫ z, renyiSpacingMap n z i ∂μpi :=
          integral_map ((measurable_pi_apply i).comp (measurable_renyiSpacingMap n)).aemeasurable
            hid'
    _ = ∑ m : Fin n, ∫ z, (if (m : ℕ) ≤ (i : ℕ) then z m / ((n : ℝ) - (m : ℕ)) else 0) ∂μpi := by
          simp only [renyiSpacingMap_def]
          refine integral_finsetSum _ fun m _ ↦ ?_
          split_ifs
          · have hm_int : Integrable (fun z : Fin n → ℝ ↦ z m) μpi :=
              (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ expMeasure r)
                m).integrable_comp_of_integrable (g := (id : ℝ → ℝ))
                ((memLp_id_expMeasure hr).integrable one_le_two)
            exact hm_int.div_const _
          · exact integrable_zero _ _ _
    _ = r⁻¹ * ∑ m : Fin n, if (m : ℕ) ≤ (i : ℕ) then 1 / ((n : ℝ) - (m : ℕ)) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs
          · rw [integral_div]
            have heval : ∫ z : Fin n → ℝ, z m ∂μpi = ∫ u, u ∂expMeasure r := by
              calc
                ∫ z : Fin n → ℝ, z m ∂μpi
                    = ∫ u, (id : ℝ → ℝ) u ∂(μpi.map fun z : Fin n → ℝ ↦ z m) :=
                      (integral_map
                        (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) m).aemeasurable
                        (measurable_id : Measurable (id : ℝ → ℝ)).aestronglyMeasurable).symm
                _ = ∫ u, u ∂expMeasure r := by
                      rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ expMeasure r)
                        m).map_eq]
                      rfl
            rw [heval, integral_id_expMeasure hr]
            ring
          · simp

end Renyi

end ProbabilityTheory
