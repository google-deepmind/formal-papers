module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.ComplexMGF

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Symmetric Central-Difference Moment Bounds, Lukacs's Theorem, and Local-to-Global Rigidity

This module develops two foundational results in characteristic-function probability theory on `ℝ`:

1. **Symmetric central-difference moment bounds and Lukacs's theorem**: if the characteristic
   function `charFun μ` of a finite Borel measure `μ` on `ℝ` agrees near `0` with a function
   analytic at `0`, then `μ` admits moments of all orders controlled by the Taylor coefficients at
   `0`. In particular, if `charFun μ` extends to an entire function `F : ℂ → ℂ`, then
   `∫ x, Real.exp (r * |x|) ∂μ < ∞` for every `r : ℝ` and `F z = complexMGF id μ (z * I)` for all
   `z : ℂ`.
2. **Marcinkiewicz–Lukacs local-to-global Gaussian rigidity**: if a probability measure `μ` on `ℝ`
   has characteristic function agreeing on a neighborhood of `0` with
   `t ↦ Complex.exp (m * t * I - v * t ^ 2 / 2)` (`v : ℝ≥0`), then `μ = gaussianReal m v`
   globally.

## Main declarations

* `MeasureTheory.exists_integrable_exp_mul_abs_of_entire_charFun`: Lukacs's exponential-moment
  theorem for finite Borel measures on `ℝ` whose characteristic function extends to an entire
  function.
* `ProbabilityTheory.eq_gaussianReal_of_charFun_eventuallyEq`: local-to-global identification of
  `gaussianReal m v` from agreement of characteristic functions on `𝓝 0`.

## References

* G. M. Feldman, *On a characterization theorem in the space $\mathbb{R}^n$*, arXiv:2307.01132
  (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

section CentralDifferences

private def centralDiffSum (m : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (Nat.choose m j : ℂ) * f j

private lemma centralDiffSum_sub (m : ℕ) (f g : ℕ → ℂ) :
    centralDiffSum m (fun j ↦ f j - g j) = centralDiffSum m f - centralDiffSum m g := by
  simp only [centralDiffSum, mul_sub, Finset.sum_sub_distrib]

private lemma centralDiffSum_neg (m : ℕ) (f : ℕ → ℂ) :
    centralDiffSum m (fun j ↦ -f j) = -centralDiffSum m f := by
  simp only [centralDiffSum, mul_neg, Finset.sum_neg_distrib]

private lemma centralDiffSum_const_mul (m : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    centralDiffSum m (fun j ↦ c * f j) = c * centralDiffSum m f := by
  simp only [centralDiffSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma centralDiffSum_sum {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → ℕ → ℂ) :
    centralDiffSum m (fun j ↦ ∑ i ∈ s, f i j) = ∑ i ∈ s, centralDiffSum m (f i) := by
  simp only [centralDiffSum, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma centralDiffSum_succ (m : ℕ) (f : ℕ → ℂ) :
    centralDiffSum (m + 1) f = centralDiffSum m f - centralDiffSum m (fun j ↦ f (j + 1)) := by
  simp only [centralDiffSum]
  have hsplit :
      ∑ x ∈ Finset.range m,
        (-1 : ℂ) ^ (x + 1) * ((Nat.choose m x : ℂ) + (Nat.choose m (x + 1) : ℂ)) * f (x + 1) =
      -(∑ x ∈ Finset.range m, (-1 : ℂ) ^ x * (Nat.choose m x : ℂ) * f (x + 1)) +
        ∑ x ∈ Finset.range m,
          (-1 : ℂ) ^ (x + 1) * (Nat.choose m (x + 1) : ℂ) * f (x + 1) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pow_succ]
    ring
  have hshift :
      f 0 + ∑ x ∈ Finset.range m,
        (-1 : ℂ) ^ (x + 1) * (Nat.choose m (x + 1) : ℂ) * f (x + 1) =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (Nat.choose m j : ℂ) * f j := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hhead :
      ∑ j ∈ Finset.range (m + 1 + 1), (-1 : ℂ) ^ j * (Nat.choose (m + 1) j : ℂ) * f j =
        f 0 + ∑ x ∈ Finset.range m,
          (-1 : ℂ) ^ (x + 1) * ((Nat.choose m x : ℂ) + (Nat.choose m (x + 1) : ℂ)) * f (x + 1) +
        (-1 : ℂ) ^ (m + 1) * f (m + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul, mul_one,
      Nat.choose_succ_succ, Nat.cast_add]
    ring
  rw [hhead, hsplit, ← hshift, Finset.sum_range_succ, Nat.choose_self]
  simp only [Nat.cast_one, mul_one]
  ring

private lemma pow_sub_next_eq_sum (d : ℕ) (x : ℂ) :
    x ^ (d + 1) - (x - 1) ^ (d + 1) =
      -∑ i ∈ Finset.range (d + 1),
        ((-1 : ℂ) ^ (d + 1 - i) * (Nat.choose (d + 1) i : ℂ)) * x ^ i := by
  have h1 : x - 1 = x + (-1 : ℂ) := sub_eq_add_neg x 1
  rw [h1, add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
  have hsum :
      ∑ i ∈ Finset.range (d + 1), x ^ i * (-1 : ℂ) ^ (d + 1 - i) * (Nat.choose (d + 1) i : ℂ) =
      ∑ i ∈ Finset.range (d + 1),
        ((-1 : ℂ) ^ (d + 1 - i) * (Nat.choose (d + 1) i : ℂ)) * x ^ i :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

private lemma centralDiffSum_pow_lt (m d : ℕ) (hdm : d < m) (a : ℂ) :
    centralDiffSum m (fun j ↦ (a - (j : ℂ)) ^ d) = 0 := by
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
      rw [centralDiffSum_succ, ← centralDiffSum_sub]
      cases d with
      | zero =>
          simp only [pow_zero, sub_self, centralDiffSum, mul_zero, Finset.sum_const_zero]
      | succ d =>
          have hfn : (fun j : ℕ ↦ (a - (j : ℂ)) ^ (d + 1) - (a - ((j + 1 : ℕ) : ℂ)) ^ (d + 1)) =
              fun j : ℕ ↦ -∑ i ∈ Finset.range (d + 1),
                ((-1 : ℂ) ^ (d + 1 - i) * (Nat.choose (d + 1) i : ℂ)) * (a - (j : ℂ)) ^ i := by
            funext j
            have hstep : a - ((j + 1 : ℕ) : ℂ) = (a - (j : ℂ)) - 1 := by
              push_cast
              ring
            rw [hstep, pow_sub_next_eq_sum]
          rw [hfn, centralDiffSum_neg, centralDiffSum_sum]
          simp only [centralDiffSum_const_mul]
          rw [Finset.sum_eq_zero, neg_zero]
          intro i hi
          rw [ih i (by have := Finset.mem_range.mp hi; omega), mul_zero]

private lemma centralDiffSum_pow_eq (m : ℕ) (a : ℂ) :
    centralDiffSum m (fun j ↦ (a - (j : ℂ)) ^ m) = (Nat.factorial m : ℂ) := by
  induction m with
  | zero =>
      simp [centralDiffSum]
  | succ m ih =>
      rw [centralDiffSum_succ, ← centralDiffSum_sub]
      have hfn : (fun j : ℕ ↦ (a - (j : ℂ)) ^ (m + 1) - (a - ((j + 1 : ℕ) : ℂ)) ^ (m + 1)) =
          fun j : ℕ ↦ -∑ i ∈ Finset.range (m + 1),
            ((-1 : ℂ) ^ (m + 1 - i) * (Nat.choose (m + 1) i : ℂ)) * (a - (j : ℂ)) ^ i := by
        funext j
        have hstep : a - ((j + 1 : ℕ) : ℂ) = (a - (j : ℂ)) - 1 := by
          push_cast
          ring
        rw [hstep, pow_sub_next_eq_sum]
      rw [hfn, centralDiffSum_neg, centralDiffSum_sum, Finset.sum_range_succ]
      simp only [centralDiffSum_const_mul]
      have hlt :
          ∑ i ∈ Finset.range m,
            ((-1 : ℂ) ^ (m + 1 - i) * (Nat.choose (m + 1) i : ℂ)) *
              centralDiffSum m (fun j ↦ (a - (j : ℂ)) ^ i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [centralDiffSum_pow_lt m i (Finset.mem_range.mp hi), mul_zero]
      rw [hlt, zero_add, ih, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right,
        Nat.factorial_succ, Nat.cast_mul]
      ring

private lemma sin_half_pow_eq_centralDiff (k : ℕ) (t x : ℝ) :
    (-1 : ℂ) ^ k * ((2 * Real.sin (t * x / 2)) ^ (2 * k) : ℝ) =
      centralDiffSum (2 * k) (fun j ↦ Complex.exp (I * (((k - (j : ℤ)) : ℝ) * t) * x)) := by
  have hsin : (2 : ℂ) * I * Real.sin (t * x / 2) =
      Complex.exp (I * ((t : ℂ) * (x : ℂ) / 2)) - Complex.exp (-(I * ((t : ℂ) * (x : ℂ) / 2))) := by
    have h1 : I * ((t : ℂ) * (x : ℂ) / 2) = ((t * x / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  have hpow :
      (Complex.exp (I * ((t : ℂ) * (x : ℂ) / 2)) -
        Complex.exp (-(I * ((t : ℂ) * (x : ℂ) / 2)))) ^ (2 * k) =
        (-1 : ℂ) ^ k * ((2 * Real.sin (t * x / 2)) ^ (2 * k) : ℝ) := by
    rw [← hsin, mul_pow, mul_pow, pow_mul I 2 k, I_sq]
    push_cast
    ring
  rw [← hpow, sub_eq_add_neg, add_pow, centralDiffSum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ 2 * k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hidx : 2 * k + 1 - 1 - j = 2 * k - j := by omega
  rw [hidx, Nat.choose_symm hjle, Nat.sub_sub_self hjle]
  have hexp :
      Complex.exp (I * ((t : ℂ) * (x : ℂ) / 2)) ^ (2 * k - j) *
        (-Complex.exp (-(I * ((t : ℂ) * (x : ℂ) / 2)))) ^ j =
      (-1 : ℂ) ^ j * Complex.exp (I * (((k - (j : ℤ)) : ℝ) * t) * x) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
      ← mul_assoc, mul_comm _ ((-1 : ℂ) ^ j), mul_assoc, ← Complex.exp_add]
    congr 2
    have hsub : ((2 * k - j : ℕ) : ℂ) = (2 * (k : ℂ) - (j : ℂ)) := by
      rw [Nat.cast_sub hjle]
      push_cast
      ring
    have hsubZ : (((k - (j : ℤ)) : ℝ) : ℂ) = (k : ℂ) - (j : ℂ) := by push_cast; ring
    rw [hsubZ, hsub]
    ring
  rw [hexp]
  ring

private lemma tendsto_centralDiff_div_pow_of_hasFPowerSeriesAt {g : ℝ → ℂ}
    {p : FormalMultilinearSeries ℝ ℝ ℂ} (hp : HasFPowerSeriesAt g p 0) (k : ℕ) :
    Tendsto
      (fun t : ℝ ↦ (t : ℂ)⁻¹ ^ (2 * k) *
        centralDiffSum (2 * k) (fun j ↦ g (((k - (j : ℤ)) : ℝ) * t)))
      (𝓝[≠] 0) (𝓝 ((Nat.factorial (2 * k) : ℂ) * p.coeff (2 * k))) := by
  obtain ⟨r, hrball⟩ := hp
  obtain ⟨r₀, _, hr₀_pos_enn, hr₀_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hrball.r_pos
  have hr₀_pos : 0 < r₀ := ENNReal.ofReal_pos.mp hr₀_pos_enn
  have hsum_g : ∀ y : ℝ, |y| < r₀ → HasSum (fun n ↦ p.coeff n * (y : ℂ) ^ n) (g y) := by
    intro y hy
    have hy_mem : y ∈ Metric.eball (0 : ℝ) r := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
      exact ((ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr hy).trans hr₀_lt
    have hs := hrball.hasSum hy_mem
    simpa only [zero_add, FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const,
      Finset.card_fin, Complex.real_smul, Complex.ofReal_pow, mul_comm (p.coeff _)] using hs
  let δ : ℝ := r₀ / ((2 * k + 1 : ℕ) : ℝ)
  have hδ0 : 0 < δ := div_pos hr₀_pos (by positivity)
  have hδ_lt : ∀ t : ℝ, |t| < δ → ∀ j ∈ Finset.range (2 * k + 1),
      |((k - (j : ℤ)) : ℝ) * t| < r₀ := by
    intro t ht j hj
    have hjle : j ≤ 2 * k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have habs : |(k : ℝ) - (j : ℝ)| ≤ (2 * k : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity,
        show (j : ℝ) ≤ (2 * k : ℝ) by exact_mod_cast hjle]
    rw [abs_mul]
    push_cast
    calc |(k : ℝ) - (j : ℝ)| * |t| ≤ (2 * k : ℝ) * |t| :=
          mul_le_mul_of_nonneg_right habs (abs_nonneg t)
      _ ≤ ((2 * k + 1 : ℕ) : ℝ) * |t| := by
          gcongr
          push_cast
          linarith
      _ < ((2 * k + 1 : ℕ) : ℝ) * δ :=
          mul_lt_mul_of_pos_left ht (by positivity)
      _ = r₀ := by
          dsimp [δ]
          field_simp [show ((2 * k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  let w : ℕ → ℂ := fun n ↦
    p.coeff n * centralDiffSum (2 * k) (fun j ↦ (((k - (j : ℤ)) : ℂ)) ^ n)
  have hsum_phi : ∀ t : ℝ, |t| < δ →
      HasSum (fun n ↦ w n * (t : ℂ) ^ n)
        (centralDiffSum (2 * k) (fun j ↦ g (((k - (j : ℤ)) : ℝ) * t))) := by
    intro t ht
    have hterm : ∀ j ∈ Finset.range (2 * k + 1),
        HasSum (fun n ↦ (-1 : ℂ) ^ j * (Nat.choose (2 * k) j : ℂ) *
            (p.coeff n * ((((k - (j : ℤ)) : ℝ) * t : ℝ) : ℂ) ^ n))
          ((-1 : ℂ) ^ j * (Nat.choose (2 * k) j : ℂ) * g (((k - (j : ℤ)) : ℝ) * t)) :=
      fun j hj ↦ (hsum_g _ (hδ_lt t ht j hj)).mul_left _
    have htot := hasSum_sum hterm
    refine htot.congr_fun fun n ↦ ?_
    simp only [w, centralDiffSum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    rw [mul_pow]
    ring
  have hw_lt : ∀ n < 2 * k, w n = 0 := by
    intro n hn
    dsimp [w]
    have hpow_eq : (fun j : ℕ ↦ (((k - (j : ℤ)) : ℂ)) ^ n) =
        fun j : ℕ ↦ ((k : ℂ) - (j : ℂ)) ^ n := by
      funext j
      push_cast
      rfl
    rw [hpow_eq, centralDiffSum_pow_lt (2 * k) n hn (k : ℂ), mul_zero]
  have hw_eq : w (2 * k) = (Nat.factorial (2 * k) : ℂ) * p.coeff (2 * k) := by
    dsimp [w]
    have hpow_eq : (fun j : ℕ ↦ (((k - (j : ℤ)) : ℂ)) ^ (2 * k)) =
        fun j : ℕ ↦ ((k : ℂ) - (j : ℂ)) ^ (2 * k) := by
      funext j
      push_cast
      rfl
    rw [hpow_eq, centralDiffSum_pow_eq (2 * k) (k : ℂ), mul_comm]
  have hshift_sum : ∀ t : ℝ, |t| < δ → t ≠ 0 →
      HasSum (fun m : ℕ ↦ w (2 * k + m) * (t : ℂ) ^ m)
        ((t : ℂ)⁻¹ ^ (2 * k) *
          centralDiffSum (2 * k) (fun j ↦ g (((k - (j : ℤ)) : ℝ) * t))) := by
    intro t ht ht0
    have hzero_sum : ∑ i ∈ Finset.range (2 * k), w i * (t : ℂ) ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hw_lt i (Finset.mem_range.mp hi), zero_mul]
    have h0 : HasSum (fun m : ℕ ↦ w (m + 2 * k) * (t : ℂ) ^ (m + 2 * k))
        (centralDiffSum (2 * k) (fun j ↦ g (((k - (j : ℤ)) : ℝ) * t))) := by
      rw [hasSum_nat_add_iff (f := fun n ↦ w n * (t : ℂ) ^ n) (2 * k), hzero_sum, add_zero]
      exact hsum_phi t ht
    have h1 := h0.mul_left ((t : ℂ)⁻¹ ^ (2 * k))
    refine h1.congr_fun fun m ↦ ?_
    rw [Nat.add_comm m (2 * k), pow_add]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    field_simp [htC]
    simp [htC]
  have hs_half : Summable (fun m : ℕ ↦ ‖w (2 * k + m)‖ * (δ / 2) ^ m) := by
    have hzero_half : ∑ i ∈ Finset.range (2 * k), w i * ((δ / 2 : ℝ) : ℂ) ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hw_lt i (Finset.mem_range.mp hi), zero_mul]
    have h0 : HasSum (fun m : ℕ ↦ w (m + 2 * k) * ((δ / 2 : ℝ) : ℂ) ^ (m + 2 * k))
        (centralDiffSum (2 * k) (fun j ↦ g (((k - (j : ℤ)) : ℝ) * (δ / 2)))) := by
      rw [hasSum_nat_add_iff (f := fun n ↦ w n * ((δ / 2 : ℝ) : ℂ) ^ n) (2 * k),
        hzero_half, add_zero]
      exact hsum_phi (δ / 2) (by rw [abs_of_pos (half_pos hδ0)]; linarith)
    have hsumm := h0.summable.norm
    have hmul := hsumm.mul_left ((δ / 2)⁻¹ ^ (2 * k))
    refine hmul.congr fun m ↦ ?_
    rw [Nat.add_comm m (2 * k), norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ0), pow_add]
    field_simp [ne_of_gt (half_pos hδ0)]
    rw [mul_right_comm, ← mul_pow, div_mul_div_cancel₀ (ne_of_gt hδ0),
      div_self two_ne_zero, one_pow, one_mul]
  have hcont_sub : Continuous (fun t : ↑(Metric.closedBall (0 : ℝ) (δ / 2)) ↦
      ∑' m : ℕ, w (2 * k + m) * ((t : ℝ) : ℂ) ^ m) := by
    refine continuous_tsum (u := fun m ↦ ‖w (2 * k + m)‖ * (δ / 2) ^ m)
      (fun m ↦ by fun_prop) hs_half fun m t ↦ ?_
    have ht := t.property
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    rw [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have hcont : ContinuousAt (fun t : ℝ ↦ ∑' m : ℕ, w (2 * k + m) * (t : ℂ) ^ m) 0 :=
    (continuousOn_iff_continuous_domRestrict.mpr hcont_sub).continuousAt
      (Metric.closedBall_mem_nhds 0 (half_pos hδ0))
  have hval0 :
      (∑' m : ℕ, w (2 * k + m) * ((0 : ℝ) : ℂ) ^ m) =
        (Nat.factorial (2 * k) : ℂ) * p.coeff (2 * k) := by
    rw [tsum_eq_single 0]
    · simp [hw_eq]
    · intro m hm
      simp [hm]
  have hcont' : Tendsto (fun t : ℝ ↦ ∑' m : ℕ, w (2 * k + m) * (t : ℂ) ^ m)
      (𝓝[≠] 0) (𝓝 ((Nat.factorial (2 * k) : ℂ) * p.coeff (2 * k))) := by
    rw [← hval0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hcont'.congr' ?_
  have hnhds : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < δ ∧ t ≠ 0 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ0] with t ht ht0
    refine ⟨?_, ht0⟩
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
  filter_upwards [hnhds] with t ⟨ht, ht0⟩
  exact (hshift_sum t ht ht0).tsum_eq

private lemma integrable_pow_even_and_le_of_eventuallyEq_hasFPowerSeriesAt {μ : Measure ℝ}
    [IsFiniteMeasure μ] {g : ℝ → ℂ} {p : FormalMultilinearSeries ℝ ℝ ℂ}
    (hp : HasFPowerSeriesAt g p 0) (heq : charFun μ =ᶠ[𝓝 0] g) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ (2 * k)) μ ∧
      ∫ x, x ^ (2 * k) ∂μ ≤
        ((-1 : ℂ) ^ k * ((Nat.factorial (2 * k) : ℂ) * p.coeff (2 * k))).re := by
  let tSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have htSeq_pos : ∀ n : ℕ, 0 < tSeq n := fun n ↦ by dsimp [tSeq]; positivity
  have htSeq_ne : ∀ n : ℕ, tSeq n ≠ 0 := fun n ↦ (htSeq_pos n).ne'
  have htSeq_tendsto : Tendsto tSeq atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall htSeq_ne⟩
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_rhs :
      Tendsto
        (fun n : ℕ ↦ ((-1 : ℂ) ^ k * ((tSeq n : ℂ)⁻¹ ^ (2 * k) *
          centralDiffSum (2 * k) (fun j ↦ charFun μ (((k - (j : ℤ)) : ℝ) * tSeq n)))).re)
        atTop (𝓝 (((-1 : ℂ) ^ k * ((Nat.factorial (2 * k) : ℂ) * p.coeff (2 * k))).re)) := by
    have hdiff_lim :
        Tendsto
          (fun t : ℝ ↦ (t : ℂ)⁻¹ ^ (2 * k) *
            centralDiffSum (2 * k) (fun j ↦ charFun μ (((k - (j : ℤ)) : ℝ) * t)))
          (𝓝[≠] 0) (𝓝 ((Nat.factorial (2 * k) : ℂ) * p.coeff (2 * k))) := by
      refine (tendsto_centralDiff_div_pow_of_hasFPowerSeriesAt hp k).congr' ?_
      have hev : ∀ j ∈ Finset.range (2 * k + 1),
          ∀ᶠ t : ℝ in 𝓝[≠] 0,
            g (((k - (j : ℤ)) : ℝ) * t) = charFun μ (((k - (j : ℤ)) : ℝ) * t) := by
        intro j _
        have hcont_lin : Continuous (fun t : ℝ ↦ ((k - (j : ℤ)) : ℝ) * t) := by fun_prop
        have h0 : ((k - (j : ℤ)) : ℝ) * (0 : ℝ) = 0 := mul_zero _
        have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
            charFun μ (((k - (j : ℤ)) : ℝ) * t) = g (((k - (j : ℤ)) : ℝ) * t) :=
          (hcont_lin.tendsto 0).eventually (h0 ▸ heq)
        filter_upwards [hnhds.filter_mono nhdsWithin_le_nhds] with t ht
        exact ht.symm
      rw [← eventually_all_finset (Finset.range (2 * k + 1))] at hev
      filter_upwards [hev] with t ht
      congr 1
      dsimp [centralDiffSum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ht j hj]
    exact Complex.continuous_re.continuousAt.tendsto.comp
      ((hdiff_lim.const_mul ((-1 : ℂ) ^ k)).comp htSeq_tendsto)
  have hint_id : ∀ n : ℕ,
      ∫ x, ((2 * Real.sin (tSeq n * x / 2)) / tSeq n) ^ (2 * k) ∂μ =
        ((-1 : ℂ) ^ k * ((tSeq n : ℂ)⁻¹ ^ (2 * k) *
          centralDiffSum (2 * k) (fun j ↦ charFun μ (((k - (j : ℤ)) : ℝ) * tSeq n)))).re := by
    intro n
    have hmeas_exp : ∀ j : ℕ,
        Integrable (fun x : ℝ ↦ Complex.exp (I * (((k - (j : ℤ)) : ℝ) * tSeq n) * x)) μ := by
      intro j
      refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x ↦ ?_)
      rw [Complex.norm_exp]
      have hre : (I * (((k - (j : ℤ)) : ℝ) * tSeq n) * x).re = 0 := by simp
      rw [hre, Real.exp_zero]
    have hsum_int :
        ∫ x, centralDiffSum (2 * k)
            (fun j ↦ Complex.exp (I * (((k - (j : ℤ)) : ℝ) * tSeq n) * x)) ∂μ =
          centralDiffSum (2 * k) (fun j ↦ charFun μ (((k - (j : ℤ)) : ℝ) * tSeq n)) := by
      dsimp [centralDiffSum]
      have hfin_int : ∀ s : Finset ℕ,
          Integrable (fun x : ℝ ↦ ∑ j ∈ s, (-1 : ℂ) ^ j * (Nat.choose (2 * k) j : ℂ) *
              Complex.exp (I * (((k - (j : ℤ)) : ℝ) * tSeq n) * x)) μ ∧
          (∫ x : ℝ, ∑ j ∈ s, (-1 : ℂ) ^ j * (Nat.choose (2 * k) j : ℂ) *
              Complex.exp (I * (((k - (j : ℤ)) : ℝ) * tSeq n) * x) ∂μ) =
            ∑ j ∈ s, ∫ x : ℝ, (-1 : ℂ) ^ j * (Nat.choose (2 * k) j : ℂ) *
              Complex.exp (I * (((k - (j : ℤ)) : ℝ) * tSeq n) * x) ∂μ := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            refine ⟨((hmeas_exp a).const_mul _).add ih.1, ?_⟩
            rw [integral_add ((hmeas_exp a).const_mul _) ih.1, ih.2]
      rw [(hfin_int _).2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      simp only [charFun, RCLike.inner_apply, conj_trivial]
      congr 2 with x
      push_cast
      ring_nf
    have hsin_int :
        ((-1 : ℂ) ^ k) * ((∫ x, (2 * Real.sin (tSeq n * x / 2)) ^ (2 * k) ∂μ : ℝ) : ℂ) =
          centralDiffSum (2 * k) (fun j ↦ charFun μ (((k - (j : ℤ)) : ℝ) * tSeq n)) := by
      rw [← hsum_int, ← integral_complex_ofReal, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      exact sin_half_pow_eq_centralDiff k (tSeq n) x
    have hdiv :
        (fun x : ℝ ↦ ((2 * Real.sin (tSeq n * x / 2)) / tSeq n) ^ (2 * k)) =
          fun x : ℝ ↦ (tSeq n)⁻¹ ^ (2 * k) * (2 * Real.sin (tSeq n * x / 2)) ^ (2 * k) := by
      funext x
      rw [div_eq_inv_mul, mul_pow]
    rw [hdiv, integral_const_mul]
    have hcast :
        ((∫ x, (2 * Real.sin (tSeq n * x / 2)) ^ (2 * k) ∂μ : ℝ) : ℂ) =
          (-1 : ℂ) ^ k *
            centralDiffSum (2 * k) (fun j ↦ charFun μ (((k - (j : ℤ)) : ℝ) * tSeq n)) := by
      have hm := congrArg (fun z : ℂ ↦ (-1 : ℂ) ^ k * z) hsin_int
      rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow ⟨k, two_mul k⟩, one_mul] at hm
      exact hm
    have hre_cast :
        ∫ x, (2 * Real.sin (tSeq n * x / 2)) ^ (2 * k) ∂μ =
          ((-1 : ℂ) ^ k *
            centralDiffSum (2 * k) (fun j ↦ charFun μ (((k - (j : ℤ)) : ℝ) * tSeq n))).re := by
      simpa using congrArg Complex.re hcast
    rw [hre_cast]
    have hscale :
        ((-1 : ℂ) ^ k * ((tSeq n : ℂ)⁻¹ ^ (2 * k) *
          centralDiffSum (2 * k) (fun j ↦ charFun μ (((k - (j : ℤ)) : ℝ) * tSeq n)))).re =
        (tSeq n)⁻¹ ^ (2 * k) * ((-1 : ℂ) ^ k *
          centralDiffSum (2 * k) (fun j ↦ charFun μ (((k - (j : ℤ)) : ℝ) * tSeq n))).re := by
      have hcomm :
          (-1 : ℂ) ^ k * ((tSeq n : ℂ)⁻¹ ^ (2 * k) *
            centralDiffSum (2 * k) (fun j ↦ charFun μ (((k - (j : ℤ)) : ℝ) * tSeq n))) =
          (((tSeq n)⁻¹ ^ (2 * k) : ℝ) : ℂ) * ((-1 : ℂ) ^ k *
            centralDiffSum (2 * k) (fun j ↦ charFun μ (((k - (j : ℤ)) : ℝ) * tSeq n))) := by
        push_cast
        ring
      rw [hcomm, Complex.re_ofReal_mul]
    rw [hscale]
  have hpt_lim : ∀ x : ℝ,
      Tendsto (fun n : ℕ ↦ ((2 * Real.sin (tSeq n * x / 2)) / tSeq n) ^ (2 * k))
        atTop (𝓝 (x ^ (2 * k))) := by
    intro x
    refine Tendsto.pow ?_ (2 * k)
    by_cases hx : x = 0
    · subst hx
      simp
    · have hsin_deriv : HasDerivAt (fun s : ℝ ↦ Real.sin (s * x / 2)) (x / 2) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ s * x / 2) (x / 2) 0 := by
          have h0 : HasDerivAt (fun s : ℝ ↦ s * (x / 2)) (1 * (x / 2)) 0 :=
            (hasDerivAt_id (0 : ℝ)).mul_const (x / 2)
          have hfn : (fun s : ℝ ↦ s * (x / 2)) = fun s : ℝ ↦ s * x / 2 := by funext s; ring
          rw [hfn, one_mul] at h0
          exact h0
        have hcomp := (Real.hasDerivAt_sin (0 * x / 2)).comp 0 hlin
        simpa [Function.comp_def] using hcomp
      have hslope : Tendsto (fun s : ℝ ↦ Real.sin (s * x / 2) / s) (𝓝[≠] 0) (𝓝 (x / 2)) := by
        have h0 := hsin_deriv.tendsto_slope_zero
        refine h0.congr fun s ↦ ?_
        simp [div_eq_inv_mul]
      have h2 : Tendsto (fun s : ℝ ↦ (2 * Real.sin (s * x / 2)) / s) (𝓝[≠] 0) (𝓝 x) := by
        have hm := hslope.const_mul 2
        have hfn : (fun s : ℝ ↦ 2 * (Real.sin (s * x / 2) / s)) =
            fun s : ℝ ↦ (2 * Real.sin (s * x / 2)) / s := by
          funext s
          ring
        rw [hfn] at hm
        convert hm using 1
        congr 1
        exact (mul_div_cancel₀ x two_ne_zero).symm
      exact h2.comp htSeq_tendsto
  have hnonneg_fn : ∀ n : ℕ, ∀ x : ℝ,
      0 ≤ ((2 * Real.sin (tSeq n * x / 2)) / tSeq n) ^ (2 * k) := fun n x ↦ by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) k
  have hnonneg_lim : ∀ x : ℝ, 0 ≤ x ^ (2 * k) := fun x ↦ by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg x) k
  have hfatou :
      ∫⁻ x, ENNReal.ofReal (x ^ (2 * k)) ∂μ ≤
        ENNReal.ofReal (((-1 : ℂ) ^ k * ((Nat.factorial (2 * k) : ℂ) * p.coeff (2 * k))).re) := by
    have hliminf_eq : ∀ x : ℝ,
        ENNReal.ofReal (x ^ (2 * k)) =
          liminf (fun n ↦ ENNReal.ofReal (((2 * Real.sin (tSeq n * x / 2)) / tSeq n) ^ (2 * k)))
            atTop := fun x ↦
      ((ENNReal.continuous_ofReal.tendsto _).comp (hpt_lim x)).liminf_eq.symm
    have hle_seq : ∀ n : ℕ,
        ∫⁻ x, ENNReal.ofReal (((2 * Real.sin (tSeq n * x / 2)) / tSeq n) ^ (2 * k)) ∂μ =
          ENNReal.ofReal (((-1 : ℂ) ^ k * ((tSeq n : ℂ)⁻¹ ^ (2 * k) *
            centralDiffSum (2 * k) (fun j ↦ charFun μ (((k - (j : ℤ)) : ℝ) * tSeq n)))).re) := by
      intro n
      have hint_n :
          Integrable (fun x : ℝ ↦ ((2 * Real.sin (tSeq n * x / 2)) / tSeq n) ^ (2 * k)) μ :=
        Integrable.of_bound (by fun_prop) ((2 / tSeq n) ^ (2 * k))
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_pow, abs_div, abs_mul, Nat.abs_ofNat,
              abs_of_pos (htSeq_pos n)]
            gcongr
            calc 2 * |Real.sin (tSeq n * x / 2)| ≤ 2 * 1 :=
                  mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num)
              _ = 2 := mul_one 2)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall (hnonneg_fn n)),
        hint_id n]
    have hlim_enn :
        liminf (fun n ↦ ∫⁻ x,
            ENNReal.ofReal (((2 * Real.sin (tSeq n * x / 2)) / tSeq n) ^ (2 * k)) ∂μ) atTop =
          ENNReal.ofReal
            (((-1 : ℂ) ^ k * ((Nat.factorial (2 * k) : ℂ) * p.coeff (2 * k))).re) := by
      simp_rw [hle_seq]
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hlim_rhs).liminf_eq
    calc ∫⁻ x, ENNReal.ofReal (x ^ (2 * k)) ∂μ
      _ = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal
            (((2 * Real.sin (tSeq n * x / 2)) / tSeq n) ^ (2 * k))) atTop ∂μ :=
          lintegral_congr hliminf_eq
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal
            (((2 * Real.sin (tSeq n * x / 2)) / tSeq n) ^ (2 * k)) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦ by fun_prop
      _ ≤ ENNReal.ofReal
            (((-1 : ℂ) ^ k * ((Nat.factorial (2 * k) : ℂ) * p.coeff (2 * k))).re) :=
          le_of_eq hlim_enn
  have hint_pow : Integrable (fun x : ℝ ↦ x ^ (2 * k)) μ := by
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∀ x : ℝ, ‖x ^ (2 * k)‖ₑ = ENNReal.ofReal (x ^ (2 * k)) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal (hnonneg_lim x)]
    simp_rw [hnorm]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_pow, ?_⟩
  have hrhs_nonneg : 0 ≤ ((-1 : ℂ) ^ k * ((Nat.factorial (2 * k) : ℂ) * p.coeff (2 * k))).re := by
    refine ge_of_tendsto' hlim_rhs fun n ↦ ?_
    rw [← hint_id n]
    exact integral_nonneg (hnonneg_fn n)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nonneg,
    ofReal_integral_eq_lintegral_ofReal hint_pow (Eventually.of_forall hnonneg_lim)]
  exact hfatou

private lemma integrable_exp_mul_abs_of_entire_powerSeries {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F : ℂ → ℂ} {pC : FormalMultilinearSeries ℂ ℂ ℂ} (hpC : HasFPowerSeriesOnBall F pC 0 ∞)
    (heq : charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ F t) (r : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) μ := by
  let pR : FormalMultilinearSeries ℝ ℝ ℂ :=
    (pC.restrictScalars ℝ).compContinuousLinearMap (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)
  have hpR : HasFPowerSeriesAt (fun t : ℝ ↦ F t) pR 0 := by
    have hp_rs : HasFPowerSeriesAt F (pC.restrictScalars ℝ) (Complex.ofRealCLM 0) := by
      simpa using hpC.hasFPowerSeriesAt.restrictScalars
    have hp_comp : HasFPowerSeriesAt (F ∘ Complex.ofRealCLM) pR 0 :=
      HasFPowerSeriesAt.compContinuousLinearMap hp_rs
    simpa [Function.comp_def] using hp_comp
  have hpR_coeff : ∀ n : ℕ, pR.coeff n = pC.coeff n := fun _ ↦ rfl
  have hmom := integrable_pow_even_and_le_of_eventuallyEq_hasFPowerSeriesAt hpR heq
  let a : ℝ := |r| + 1
  have ha0 : 0 < a := by positivity
  have hs_entire : Summable (fun n : ℕ ↦ ‖pC.coeff n * (a : ℂ) ^ n‖) := by
    have hmem : (a : ℂ) ∈ Metric.eball (0 : ℂ) ∞ := by simp
    have hsum := (hpC.hasSum hmem).summable.norm
    refine hsum.congr fun n ↦ ?_
    simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm]
  have hs_even :
      Summable (fun k : ℕ ↦ (a ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) * ∫ x, x ^ (2 * k) ∂μ) := by
    have hsub := hs_entire.comp_injective
      (fun x y (h : 2 * x = 2 * y) ↦ by omega : Function.Injective (fun k ↦ 2 * k))
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity)
        (integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k))
      (fun k ↦ ?_) hsub
    dsimp only [Function.comp_apply]
    have hle_re :
        ∫ x, x ^ (2 * k) ∂μ ≤
          (Nat.factorial (2 * k) : ℝ) * ‖pC.coeff (2 * k)‖ := by
      calc ∫ x, x ^ (2 * k) ∂μ
        _ ≤ ((-1 : ℂ) ^ k * ((Nat.factorial (2 * k) : ℂ) * pR.coeff (2 * k))).re := (hmom k).2
        _ ≤ ‖(-1 : ℂ) ^ k * ((Nat.factorial (2 * k) : ℂ) * pR.coeff (2 * k))‖ :=
            Complex.re_le_norm _
        _ = (Nat.factorial (2 * k) : ℝ) * ‖pC.coeff (2 * k)‖ := by
            rw [hpR_coeff]
            simp
    rw [norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0,
      div_eq_inv_mul]
    calc (Nat.factorial (2 * k) : ℝ)⁻¹ * a ^ (2 * k) * ∫ x, x ^ (2 * k) ∂μ
      _ ≤ (Nat.factorial (2 * k) : ℝ)⁻¹ * a ^ (2 * k) *
            ((Nat.factorial (2 * k) : ℝ) * ‖pC.coeff (2 * k)‖) := by gcongr
      _ = ‖pC.coeff (2 * k)‖ * a ^ (2 * k) := by
            field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))]
  let term (n : ℕ) (x : ℝ) : ℝ := ((a * x) ^ n + (-(a * x)) ^ n) / (Nat.factorial n : ℝ)
  have hterm_nonneg (n : ℕ) (x : ℝ) : 0 ≤ term n x := by
    dsimp only [term]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, Even.neg_pow ⟨k, by omega⟩, pow_mul]
      exact div_nonneg (by have := sq_nonneg (a * x); positivity) (by positivity)
    · rw [Odd.neg_pow ⟨k, rfl⟩, add_neg_cancel, zero_div]
  have hhasSum (x : ℝ) : HasSum (fun n ↦ term n x) (Real.exp (a * x) + Real.exp (-(a * x))) := by
    have h1 := NormedSpace.expSeries_div_hasSum_exp (a * x)
    have h2 := NormedSpace.expSeries_div_hasSum_exp (-(a * x))
    rw [← Real.exp_eq_exp_ℝ] at h1 h2
    simpa only [term, add_div] using h1.add h2
  have hsum_even :
      (∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (term n x) ∂μ) =
        ∑' k : ℕ, ENNReal.ofReal
          ((2 * a ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) * ∫ x, x ^ (2 * k) ∂μ) := by
    have hsplit_nat :
        (∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (term n x) ∂μ) =
          (∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (term (2 * k) x) ∂μ) +
            ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (term (2 * k + 1) x) ∂μ :=
      (tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable).symm
    rw [hsplit_nat]
    have hodd : (∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (term (2 * k + 1) x) ∂μ) = 0 := by
      refine tsum_eq_zero_iff.mpr fun k ↦ ?_
      have hfn : ∀ x : ℝ, term (2 * k + 1) x = 0 := fun x ↦ by
        dsimp only [term]; rw [Odd.neg_pow ⟨k, rfl⟩, add_neg_cancel, zero_div]
      simp [hfn]
    rw [hodd, add_zero]
    refine tsum_congr fun k ↦ ?_
    have hfn : ∀ x : ℝ, term (2 * k) x =
        (2 * a ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) * x ^ (2 * k) := by
      intro x
      dsimp only [term]
      rw [Even.neg_pow ⟨k, two_mul k⟩, mul_pow]
      ring
    simp_rw [hfn]
    have hint_k : Integrable
        (fun x : ℝ ↦ (2 * a ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) * x ^ (2 * k)) μ :=
      (hmom k).1.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
          (Eventually.of_forall fun x ↦ mul_nonneg (by positivity)
            (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k)),
      integral_const_mul]
  have hlt : ∫⁻ x, ENNReal.ofReal (Real.exp (r * |x|)) ∂μ < ⊤ := by
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (r * |x|)) ∂μ
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (a * |x|)) ∂μ := by
          refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          exact mul_le_mul_of_nonneg_right ((le_abs_self r).trans (by linarith)) (abs_nonneg x)
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (a * x) + Real.exp (-(a * x))) ∂μ := by
          refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal ?_
          rcases le_total 0 x with hx | hx
          · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(a * x))]
          · rw [abs_of_nonpos hx, mul_neg]; linarith [Real.exp_pos (a * x)]
      _ = ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (term n x) ∂μ := by
          rw [← lintegral_tsum fun n ↦ by fun_prop]
          refine lintegral_congr fun x ↦ ?_
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hterm_nonneg n x) (hhasSum x).summable,
            (hhasSum x).tsum_eq]
      _ = ∑' k : ℕ, ENNReal.ofReal
            ((2 * a ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) * ∫ x, x ^ (2 * k) ∂μ) :=
          hsum_even
      _ < ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun k ↦ mul_nonneg (by positivity)
              (integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k))
            (hs_even.mul_left 2 |>.congr fun k ↦ by ring)]
          exact ENNReal.ofReal_lt_top
  refine ⟨by fun_prop, ?_⟩
  rw [HasFiniteIntegral]
  simpa only [Real.eNorm_eq_ofReal (Real.exp_nonneg _)] using hlt

private lemma integrable_exp_mul_abs_of_entire_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (heq : charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ F t) (r : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) μ :=
  integrable_exp_mul_abs_of_entire_powerSeries (hF.hasFPowerSeriesOnBall 0 zero_lt_one) heq r

private lemma differentiable_complexMGF_of_forall_integrable_exp {μ : Measure ℝ}
    (hexp : ∀ r : ℝ, Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) μ) :
    Differentiable ℂ (ProbabilityTheory.complexMGF id μ) := by
  have huniv : interior (integrableExpSet id μ) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro t
    have hset : integrableExpSet id μ = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro s
      simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
      refine (hexp |s|).mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      calc s * x ≤ |s * x| := le_abs_self _
        _ = |s| * |x| := abs_mul s x
    rw [hset, interior_univ]
    trivial
  have hd : DifferentiableOn ℂ (ProbabilityTheory.complexMGF id μ)
      (Complex.re ⁻¹' interior (integrableExpSet id μ)) :=
    differentiableOn_complexMGF
  rw [huniv, Set.preimage_univ, differentiableOn_univ] at hd
  exact hd

/-- **Lukacs's exponential-moment theorem for entire characteristic functions.** If `μ` is a
finite Borel measure on `ℝ` whose characteristic function `charFun μ` extends to an entire
function `F : ℂ → ℂ` (`∀ t : ℝ, F t = charFun μ t`), then `∫ x, Real.exp (r * |x|) ∂μ < ∞` for
every `r : ℝ` and `F z = complexMGF id μ (z * I)` for all `z : ℂ`. -/
theorem MeasureTheory.exists_integrable_exp_mul_abs_of_entire_charFun {μ : Measure ℝ}
    [IsFiniteMeasure μ] {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hFeq : ∀ t : ℝ, F t = charFun μ t) :
    (∀ r : ℝ, Integrable (fun x : ℝ ↦ Real.exp (r * |x|)) μ) ∧
      (∀ z : ℂ, F z = ProbabilityTheory.complexMGF id μ (z * I)) := by
  have hexp := integrable_exp_mul_abs_of_entire_bound hF
    (Eventually.of_forall fun t ↦ (hFeq t).symm)
  refine ⟨hexp, fun z ↦ ?_⟩
  let G : ℂ → ℂ := fun w ↦ ProbabilityTheory.complexMGF id μ (w * I)
  have hG_diff : Differentiable ℂ G :=
    (differentiable_complexMGF_of_forall_integrable_exp hexp).comp
      (differentiable_id.mul_const I)
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (0 : ℂ), F w = G w := by
    have hofReal : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
    refine hofReal.frequently (Eventually.of_forall fun t ↦ ?_).frequently
    dsimp [G]
    rw [hFeq t, complexMGF_id_mul_I]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF)
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG_diff)
    isPreconnected_univ (Set.mem_univ (0 : ℂ)) hfreq (Set.mem_univ z)

/-- **Marcinkiewicz–Lukacs local-to-global Gaussian rigidity.** If a probability measure `μ` on `ℝ`
has characteristic function agreeing on a neighborhood of `0` with that of `gaussianReal m v`,
then `μ = gaussianReal m v`. -/
theorem ProbabilityTheory.eq_gaussianReal_of_charFun_eventuallyEq {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (m : ℝ) (v : ℝ≥0)
    (heq : charFun μ =ᶠ[𝓝 0] fun t : ℝ ↦ Complex.exp (m * t * I - (v : ℂ) * t ^ 2 / 2)) :
    μ = gaussianReal m v := by
  let F : ℂ → ℂ := fun z ↦ Complex.exp ((m : ℂ) * z * I - (v : ℂ) * z ^ 2 / 2)
  have hF : Differentiable ℂ F := by
    dsimp [F]
    fun_prop
  have hexp := integrable_exp_mul_abs_of_entire_bound hF
    (by
      filter_upwards [heq] with t ht
      simpa [F] using ht)
  let G : ℂ → ℂ := fun z ↦ ProbabilityTheory.complexMGF id μ (z * I)
  have hG : Differentiable ℂ G :=
    (differentiable_complexMGF_of_forall_integrable_exp hexp).comp
      (differentiable_id.mul_const I)
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), G z = F z := by
    have hofReal : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
    refine hofReal.frequently ?_
    refine (heq.filter_mono nhdsWithin_le_nhds).frequently.mono fun t ht ↦ ?_
    dsimp [G, F]
    rw [complexMGF_id_mul_I, ht]
  have hGF : ∀ z : ℂ, G z = F z := fun z ↦
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG)
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF)
      isPreconnected_univ (Set.mem_univ (0 : ℂ)) hfreq (Set.mem_univ z)
  apply Measure.ext_of_charFun
  ext t
  have ht := hGF (t : ℂ)
  dsimp [G, F] at ht
  rw [complexMGF_id_mul_I] at ht
  rw [ht, charFun_gaussianReal]
  ring_nf

end CentralDifferences
