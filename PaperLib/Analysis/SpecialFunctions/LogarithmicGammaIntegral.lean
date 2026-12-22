module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Logarithmic Laplace–Gamma Integrals

This module evaluates the improper Laplace integrals of shifted logarithms weighted by monomials
$\int_0^\infty \log(1 + x)\, x^n\, \mathrm{e}^{-c x}\,\mathrm{d}x$ and
$\int_0^\infty \log_2(1 + x)\, x^n\, \mathrm{e}^{-c x}\,\mathrm{d}x$ for $n \in \mathbb{N}$ and
$c > 0$ (Gradshteyn–Ryzhik 4.222.8) in terms of the exponential integral $E_1(c)$
(`Real.expIntegralE1`).

## Main declarations

* `Real.integrableOn_log_one_add_mul_pow_exp_neg`: Lebesgue integrability of
  $x \mapsto \log(1 + x)\, x^n\, \mathrm{e}^{-c x}$ on $(0, \infty)$ for all $n \in \mathbb{N}$ and
  $c > 0$.
* `Real.hasDerivAt_integral_Ioi_log_one_add_mul_pow_exp_neg`: differentiation with respect to the
  rate parameter $c > 0$, showing $\frac{\mathrm{d}}{\mathrm{d}c} I_n(c) = -I_{n + 1}(c)$.
* `Real.integral_Ioi_log_one_add_mul_exp_neg`,
  `Real.integral_Ioi_log_one_add_mul_self_mul_exp_neg`: closed-form evaluations for $n = 0$ and
  $n = 1$.
* `Real.integral_Ioi_log_one_add_mul_pow_exp_neg`: general closed-form evaluation for all
  $n \in \mathbb{N}$ and $c > 0$ in terms of `Real.expIntegralE1`.
* `Real.integrableOn_logb_two_one_add_mul_pow_exp_neg`,
  `Real.integral_Ioi_logb_two_one_add_mul_exp_neg`,
  `Real.integral_Ioi_logb_two_one_add_mul_pow_exp_neg`: base-$2$ logarithmic counterparts.
* `Real.integral_Ioi_log_one_add_mul_pow_exp_neg_pos`,
  `Real.integral_Ioi_logb_two_one_add_mul_pow_exp_neg_pos`: strict positivity witnesses on
  $(0, \infty)$.

## References

* S. M. S. Shahriyer, A. S. M. Badrudduza, S. Shabab, M. K. Kundu, H. Yu, *Opportunistic Relay
  in Multicast Channels with Generalized Shadowed Fading Effects: A Physical Layer Security
  Perspective*, arXiv:2106.08810 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Integrability and parametric differentiation -/

private lemma integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(c * x))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
    (s := (n + 1 : ℝ)) (by positivity) hc le_rfl
  refine h.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [add_sub_cancel_right, rpow_natCast]

private lemma log_one_add_mul_pow_exp_neg_nonneg (n : ℕ) {c x : ℝ} (hx : 0 < x) :
    0 ≤ Real.log (1 + x) * x ^ n * Real.exp (-(c * x)) :=
  mul_nonneg (mul_nonneg (log_nonneg (by linarith)) (pow_nonneg hx.le n)) (exp_nonneg _)

private lemma log_one_add_mul_pow_exp_neg_le (n : ℕ) {c x : ℝ} (hx : 0 < x) :
    Real.log (1 + x) * x ^ n * Real.exp (-(c * x)) ≤ x ^ (n + 1) * Real.exp (-(c * x)) := by
  have hlog : Real.log (1 + x) ≤ x :=
    (log_le_sub_one_of_pos (by linarith : 0 < 1 + x)).trans_eq (by ring)
  calc Real.log (1 + x) * x ^ n * Real.exp (-(c * x))
    _ ≤ x * x ^ n * Real.exp (-(c * x)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlog (pow_nonneg hx.le n)) (exp_nonneg _)
    _ = x ^ (n + 1) * Real.exp (-(c * x)) := by rw [pow_succ']

/-- For every `n : ℕ` and `0 < c`, `x ↦ Real.log (1 + x) * x ^ n * Real.exp (-(c * x))` is
Lebesgue integrable on `Set.Ioi 0`. -/
theorem integrableOn_log_one_add_mul_pow_exp_neg (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ Real.log (1 + x) * x ^ n * Real.exp (-(c * x))) (Ioi 0) := by
  refine (integrableOn_pow_mul_exp_neg_mul_Ioi (n + 1) hc).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (log_one_add_mul_pow_exp_neg_nonneg n hx)]
  exact log_one_add_mul_pow_exp_neg_le n hx

/-- Parametric derivative with respect to the decay rate `c > 0`:
`d/dc ∫ x in Set.Ioi 0, Real.log (1 + x) * x ^ n * Real.exp (-(c * x))` equals
`-∫ x in Set.Ioi 0, Real.log (1 + x) * x ^ (n + 1) * Real.exp (-(c * x))`. -/
theorem hasDerivAt_integral_Ioi_log_one_add_mul_pow_exp_neg (n : ℕ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x in Ioi (0 : ℝ), Real.log (1 + x) * x ^ n * Real.exp (-(t * x)))
      (-∫ x in Ioi (0 : ℝ), Real.log (1 + x) * x ^ (n + 1) * Real.exp (-(c * x))) c := by
  let F : ℝ → ℝ → ℝ := fun t x ↦ Real.log (1 + x) * x ^ n * Real.exp (-(t * x))
  let F' : ℝ → ℝ → ℝ := fun t x ↦ -(Real.log (1 + x) * x ^ (n + 1) * Real.exp (-(t * x)))
  let bound : ℝ → ℝ := fun x ↦ x ^ (n + 2) * Real.exp (-((c / 2) * x))
  have hs : Ioo (c / 2) (2 * c) ∈ 𝓝 c := Ioo_mem_nhds (half_lt_self hc) (by linarith)
  have hF_meas : ∀ᶠ t in 𝓝 c, AEStronglyMeasurable (F t) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)
  have hF'_meas : AEStronglyMeasurable (F' c) (volume.restrict (Ioi 0)) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have h_bound : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ t ∈ Ioo (c / 2) (2 * c),
      ‖F' t x‖ ≤ bound x := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) t ht ↦ ?_
    dsimp only [F', bound]
    rw [norm_neg, Real.norm_of_nonneg (log_one_add_mul_pow_exp_neg_nonneg (n + 1) hx)]
    calc Real.log (1 + x) * x ^ (n + 1) * Real.exp (-(t * x))
      _ ≤ x ^ (n + 2) * Real.exp (-(t * x)) := log_one_add_mul_pow_exp_neg_le (n + 1) hx
      _ ≤ x ^ (n + 2) * Real.exp (-((c / 2) * x)) :=
        mul_le_mul_of_nonneg_left
          (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ht.1.le hx.le)))
          (pow_nonneg hx.le (n + 2))
  have h_diff : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ t ∈ Ioo (c / 2) (2 * c),
      HasDerivAt (F · x) (F' t x) t := by
    refine Eventually.of_forall fun x t _ ↦ ?_
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u * x))) (Real.exp (-(t * x)) * (-x)) t := by
      simpa using (((hasDerivAt_id t).mul_const x).neg).exp
    refine (hexp.const_mul (Real.log (1 + x) * x ^ n)).congr_deriv ?_
    dsimp only [F']
    rw [pow_succ]
    ring
  have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (integrableOn_log_one_add_mul_pow_exp_neg n hc) hF'_meas h_bound
    (integrableOn_pow_mul_exp_neg_mul_Ioi (n + 2) (half_pos hc)) h_diff).2
  simpa only [F', integral_neg] using hdom

/-! ### Base case `n = 0` and algebraic differential recurrence -/

private lemma hasDerivAt_basePrimitive {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    HasDerivAt
      (fun u : ℝ ↦
        -(Real.log (1 + u) * Real.exp (-(c * u)) / c) -
          Real.exp c / c * expIntegralE1 (c * (1 + u)))
      (Real.log (1 + x) * Real.exp (-(c * x))) x := by
  have hx1 : 0 < 1 + x := by linarith
  have hcx : 0 < c * (1 + x) := mul_pos hc hx1
  have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + x)) x := by
    simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).log hx1.ne'
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(c * u))) (Real.exp (-(c * x)) * (-c)) x := by
    simpa using (((hasDerivAt_id x).const_mul c).neg).exp
  have hterm1 : HasDerivAt
      (fun u : ℝ ↦ -(Real.log (1 + u) * Real.exp (-(c * u)) / c))
      (-(1 / (1 + x) * Real.exp (-(c * x)) +
        Real.log (1 + x) * (Real.exp (-(c * x)) * (-c))) / c) x :=
    (((hlog.mul hexp).div_const c).neg).congr_deriv (neg_div _ _).symm
  have hlin : HasDerivAt (fun u : ℝ ↦ c * (1 + u)) c x := by
    simpa using ((hasDerivAt_id x).const_add (1 : ℝ)).const_mul c
  have hE1 : HasDerivAt (fun u : ℝ ↦ expIntegralE1 (c * (1 + u)))
      (-Real.exp (-(c * (1 + x))) / (c * (1 + x)) * c) x := by
    have hcomp := (hasDerivAt_expIntegralE1 hcx).comp x hlin
    rwa [Function.comp_def] at hcomp
  have hterm2 := hE1.const_mul (Real.exp c / c)
  refine (hterm1.sub hterm2).congr_deriv ?_
  have hexp_split : Real.exp c * Real.exp (-(c * (1 + x))) = Real.exp (-(c * x)) := by
    rw [← exp_add]
    congr 1
    ring
  calc
    -(1 / (1 + x) * Real.exp (-(c * x)) +
        Real.log (1 + x) * (Real.exp (-(c * x)) * (-c))) / c -
      Real.exp c / c * (-Real.exp (-(c * (1 + x))) / (c * (1 + x)) * c)
      = -(Real.exp (-(c * x)) / (c * (1 + x))) + Real.log (1 + x) * Real.exp (-(c * x)) +
          (Real.exp c * Real.exp (-(c * (1 + x)))) / (c * (1 + x)) := by
        field_simp [hc.ne', hx1.ne']
        ring
    _ = Real.log (1 + x) * Real.exp (-(c * x)) := by
        rw [hexp_split]
        ring

private lemma tendsto_basePrimitive_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto
      (fun u : ℝ ↦
        -(Real.log (1 + u) * Real.exp (-(c * u)) / c) -
          Real.exp c / c * expIntegralE1 (c * (1 + u)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ Real.log (1 + u) * Real.exp (-(c * u))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun u : ℝ ↦ u ^ (1 : ℝ) * Real.exp (-(c * u))) atTop (𝓝 0) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).congr fun u ↦ by ring_nf
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u (hu : 0 < u)
    rw [Real.norm_of_nonneg (by simpa using log_one_add_mul_pow_exp_neg_nonneg 0 (c := c) hu),
      rpow_one]
    simpa using log_one_add_mul_pow_exp_neg_le 0 (c := c) hu
  have h2 : Tendsto (fun u : ℝ ↦ expIntegralE1 (c * (1 + u))) atTop (𝓝 0) := by
    have hden : Tendsto (fun u : ℝ ↦ (c * (1 + u))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id).const_mul_atTop hc)
    refine squeeze_zero_norm' ?_ hden
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u (hu : 0 < u)
    have hcu : 0 < c * (1 + u) := mul_pos hc (by linarith)
    rw [Real.norm_of_nonneg (expIntegralE1_pos hcu).le]
    calc expIntegralE1 (c * (1 + u))
      _ ≤ Real.exp (-(c * (1 + u))) / (c * (1 + u)) := expIntegralE1_le_exp_neg_div hcu
      _ ≤ 1 / (c * (1 + u)) :=
        div_le_div_of_nonneg_right (exp_le_one_iff.2 (by linarith)) hcu.le
      _ = (c * (1 + u))⁻¹ := one_div _
  simpa using ((h1.div_const c).neg).sub (h2.const_mul (Real.exp c / c))

/-- Base case `n = 0` of Gradshteyn–Ryzhik 4.222.8: for every `0 < c`,
`∫ x in Set.Ioi 0, Real.log (1 + x) * Real.exp (-(c * x)) = Real.exp c * expIntegralE1 c / c`. -/
theorem integral_Ioi_log_one_add_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), Real.log (1 + x) * Real.exp (-(c * x)) =
      Real.exp c * expIntegralE1 c / c := by
  have hint : IntegrableOn (fun x : ℝ ↦ Real.log (1 + x) * Real.exp (-(c * x))) (Ioi 0) := by
    simpa using integrableOn_log_one_add_mul_pow_exp_neg 0 hc
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ hx ↦ hasDerivAt_basePrimitive hc hx) hint (tendsto_basePrimitive_atTop hc)
  rw [hftc]
  simp only [add_zero, log_one, mul_one]
  ring

private def grInnerPoly (m : ℕ) (c : ℝ) : ℝ :=
  (-1 : ℝ) ^ m * c ^ m * Real.exp c * expIntegralE1 c +
    ∑ j ∈ Finset.Icc 1 m, ((j - 1).factorial : ℝ) * (-c) ^ (m - j)

private def grLogGammaRhs (n : ℕ) (c : ℝ) : ℝ :=
  (n.factorial : ℝ) / c ^ (n + 1) *
    ∑ k ∈ Finset.range (n + 1), (1 / ((n - k).factorial : ℝ)) * grInnerPoly (n - k) c

private lemma hasDerivAt_grInnerPoly (m : ℕ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (grInnerPoly m)
      ((-1 : ℝ) ^ m * ((m : ℝ) * c ^ (m - 1)) * Real.exp c * expIntegralE1 c +
        (-1 : ℝ) ^ m * c ^ m * Real.exp c * expIntegralE1 c -
        (-1 : ℝ) ^ m * c ^ m / c +
        ∑ j ∈ Finset.Icc 1 m,
          ((j - 1).factorial : ℝ) * ((-1 : ℝ) ^ (m - j) * (((m - j : ℕ) : ℝ) * c ^ (m - j - 1))))
      c := by
  have hpow_m : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ m * t ^ m)
      ((-1 : ℝ) ^ m * ((m : ℝ) * c ^ (m - 1))) c :=
    (hasDerivAt_pow m c).const_mul ((-1 : ℝ) ^ m)
  have hprod1 : HasDerivAt
      (fun t : ℝ ↦ (-1 : ℝ) ^ m * t ^ m * Real.exp t * expIntegralE1 t)
      (((-1 : ℝ) ^ m * ((m : ℝ) * c ^ (m - 1)) * Real.exp c +
          (-1 : ℝ) ^ m * c ^ m * Real.exp c) * expIntegralE1 c +
        (-1 : ℝ) ^ m * c ^ m * Real.exp c * (-Real.exp (-c) / c)) c :=
    ((hpow_m.mul (Real.hasDerivAt_exp c)).mul (hasDerivAt_expIntegralE1 hc))
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ Finset.Icc 1 m, ((j - 1).factorial : ℝ) * (-t) ^ (m - j))
      (∑ j ∈ Finset.Icc 1 m,
        ((j - 1).factorial : ℝ) * ((-1 : ℝ) ^ (m - j) * (((m - j : ℕ) : ℝ) * c ^ (m - j - 1))))
      c := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hj :
        HasDerivAt (fun t : ℝ ↦ ((j - 1).factorial : ℝ) * ((-1 : ℝ) ^ (m - j) * t ^ (m - j)))
          (((j - 1).factorial : ℝ) *
            ((-1 : ℝ) ^ (m - j) * (((m - j : ℕ) : ℝ) * c ^ (m - j - 1)))) c :=
      ((hasDerivAt_pow (m - j) c).const_mul ((-1 : ℝ) ^ (m - j))).const_mul _
    refine hj.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [neg_pow]
  refine (hprod1.add hsum).congr_deriv ?_
  have hexp_cancel : Real.exp c * Real.exp (-c) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have h_e1_term : (-1 : ℝ) ^ m * c ^ m * Real.exp c * (-Real.exp (-c) / c) =
      -((-1 : ℝ) ^ m * c ^ m / c) := by
    calc (-1 : ℝ) ^ m * c ^ m * Real.exp c * (-Real.exp (-c) / c)
      _ = -((-1 : ℝ) ^ m * c ^ m * (Real.exp c * Real.exp (-c)) / c) := by ring
      _ = -((-1 : ℝ) ^ m * c ^ m / c) := by rw [hexp_cancel, mul_one]
  rw [h_e1_term]
  ring

private lemma grInnerPoly_recurrence_alg (n m : ℕ) (hmn : m ≤ n + 1) {c : ℝ} (hc : 0 < c) :
    -((n + 1 : ℝ) / c ^ (n + 2)) * grInnerPoly m c +
      (1 / c ^ (n + 1)) *
        ((-1 : ℝ) ^ m * ((m : ℝ) * c ^ (m - 1)) * Real.exp c * expIntegralE1 c +
          (-1 : ℝ) ^ m * c ^ m * Real.exp c * expIntegralE1 c -
          (-1 : ℝ) ^ m * c ^ m / c +
          ∑ j ∈ Finset.Icc 1 m,
            ((j - 1).factorial : ℝ) *
              ((-1 : ℝ) ^ (m - j) * (((m - j : ℕ) : ℝ) * c ^ (m - j - 1)))) =
    -((((n + 1 - m : ℕ) : ℝ)) / c ^ (n + 2)) * grInnerPoly m c -
      (1 / c ^ (n + 2)) * grInnerPoly (m + 1) c := by
  have hm_pow : (m : ℝ) * c ^ (m - 1) / c ^ (n + 1) = (m : ℝ) * c ^ m / c ^ (n + 2) := by
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hc.ne']
  have hsum_step :
      (1 / c ^ (n + 1)) * ∑ j ∈ Finset.Icc 1 m,
        ((j - 1).factorial : ℝ) * ((-1 : ℝ) ^ (m - j) * (((m - j : ℕ) : ℝ) * c ^ (m - j - 1))) =
      (m : ℝ) / c ^ (n + 2) * ∑ j ∈ Finset.Icc 1 m, ((j - 1).factorial : ℝ) * (-c) ^ (m - j) -
        (1 / c ^ (n + 2)) * ∑ j ∈ Finset.Icc 2 (m + 1),
          ((j - 1).factorial : ℝ) * (-c) ^ (m + 1 - j) := by
    have hshift : ∑ j ∈ Finset.Icc 2 (m + 1), ((j - 1).factorial : ℝ) * (-c) ^ (m + 1 - j) =
        ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * ((j - 1).factorial : ℝ) * (-c) ^ (m - j) := by
      have hmap : Finset.Icc 2 (m + 1) = (Finset.Icc 1 m).image (· + 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨h2, hm1⟩
          exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨y, ⟨h1, hym⟩, rfl⟩
          exact ⟨by omega, by omega⟩
      rw [hmap, Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
      rcases j with _ | j'
      · omega
      · simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
        congr 3
        exact Nat.succ_sub_succ m (j' + 1)
    rw [hshift, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := (Finset.mem_Icc.1 hj).2
    rcases eq_or_lt_of_le hjm with rfl | hlt
    · rw [one_div, Nat.sub_self]
      simp only [Nat.cast_zero, pow_zero, mul_zero, zero_mul, div_eq_mul_inv]
      ring
    · rcases hd_eq : m - j with _ | d
      · omega
      · have hm_eq : (m : ℝ) = (j : ℝ) + (d : ℝ) + 1 := by
          exact_mod_cast (show m = j + (d + 1) by omega)
        rw [hm_eq]
        simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
        field_simp [hc.ne']
        ring
  have hIcc_split : ∑ j ∈ Finset.Icc 1 (m + 1), ((j - 1).factorial : ℝ) * (-c) ^ (m + 1 - j) =
      (-c) ^ m + ∑ j ∈ Finset.Icc 2 (m + 1), ((j - 1).factorial : ℝ) * (-c) ^ (m + 1 - j) := by
    have hcons : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hcons, Finset.sum_insert (by simp)]
    simp
  have hsub_cast : ((n + 1 - m : ℕ) : ℝ) = (n : ℝ) + 1 - (m : ℝ) := by
    rw [Nat.cast_sub hmn, Nat.cast_add, Nat.cast_one]
  rw [hsub_cast]
  dsimp only [grInnerPoly]
  rw [hIcc_split]
  calc
    -((n + 1 : ℝ) / c ^ (n + 2)) *
        ((-1 : ℝ) ^ m * c ^ m * Real.exp c * expIntegralE1 c +
          ∑ j ∈ Finset.Icc 1 m, ((j - 1).factorial : ℝ) * (-c) ^ (m - j)) +
      (1 / c ^ (n + 1)) *
        ((-1 : ℝ) ^ m * ((m : ℝ) * c ^ (m - 1)) * Real.exp c * expIntegralE1 c +
          (-1 : ℝ) ^ m * c ^ m * Real.exp c * expIntegralE1 c -
          (-1 : ℝ) ^ m * c ^ m / c +
          ∑ j ∈ Finset.Icc 1 m,
            ((j - 1).factorial : ℝ) *
              ((-1 : ℝ) ^ (m - j) * (((m - j : ℕ) : ℝ) * c ^ (m - j - 1))))
      = -((n + 1 : ℝ) / c ^ (n + 2)) *
          ((-1 : ℝ) ^ m * c ^ m * Real.exp c * expIntegralE1 c +
            ∑ j ∈ Finset.Icc 1 m, ((j - 1).factorial : ℝ) * (-c) ^ (m - j)) +
        (-1 : ℝ) ^ m * ((m : ℝ) * c ^ (m - 1) / c ^ (n + 1)) * Real.exp c * expIntegralE1 c +
        (1 / c ^ (n + 1)) * ((-1 : ℝ) ^ m * c ^ m * Real.exp c * expIntegralE1 c) -
        (1 / c ^ (n + 1)) * ((-1 : ℝ) ^ m * c ^ m / c) +
        (1 / c ^ (n + 1)) * ∑ j ∈ Finset.Icc 1 m,
          ((j - 1).factorial : ℝ) *
            ((-1 : ℝ) ^ (m - j) * (((m - j : ℕ) : ℝ) * c ^ (m - j - 1))) := by ring
    _ = -((n + 1 : ℝ) / c ^ (n + 2)) *
          ((-1 : ℝ) ^ m * c ^ m * Real.exp c * expIntegralE1 c +
            ∑ j ∈ Finset.Icc 1 m, ((j - 1).factorial : ℝ) * (-c) ^ (m - j)) +
        (-1 : ℝ) ^ m * ((m : ℝ) * c ^ m / c ^ (n + 2)) * Real.exp c * expIntegralE1 c +
        (1 / c ^ (n + 1)) * ((-1 : ℝ) ^ m * c ^ m * Real.exp c * expIntegralE1 c) -
        (1 / c ^ (n + 1)) * ((-1 : ℝ) ^ m * c ^ m / c) +
        ((m : ℝ) / c ^ (n + 2) * ∑ j ∈ Finset.Icc 1 m, ((j - 1).factorial : ℝ) * (-c) ^ (m - j) -
          (1 / c ^ (n + 2)) * ∑ j ∈ Finset.Icc 2 (m + 1),
            ((j - 1).factorial : ℝ) * (-c) ^ (m + 1 - j)) := by rw [hm_pow, hsum_step]
    _ = -(((n : ℝ) + 1 - (m : ℝ)) / c ^ (n + 2)) *
          ((-1 : ℝ) ^ m * c ^ m * Real.exp c * expIntegralE1 c +
            ∑ j ∈ Finset.Icc 1 m, ((j - 1).factorial : ℝ) * (-c) ^ (m - j)) -
        (1 / c ^ (n + 2)) *
          ((-1 : ℝ) ^ (m + 1) * c ^ (m + 1) * Real.exp c * expIntegralE1 c +
            ((-c) ^ m + ∑ j ∈ Finset.Icc 2 (m + 1),
              ((j - 1).factorial : ℝ) * (-c) ^ (m + 1 - j))) := by
        rw [neg_pow, pow_succ (-1 : ℝ), pow_succ c]
        field_simp [hc.ne']
        ring

private lemma hasDerivAt_grLogGammaRhs (n : ℕ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (grLogGammaRhs n) (-grLogGammaRhs (n + 1) c) c := by
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 / t ^ (n + 1)) (-((n + 1 : ℝ) / c ^ (n + 2))) c := by
    have hp := (hasDerivAt_pow (n + 1) c).inv (pow_ne_zero (n + 1) hc.ne')
    refine (hp.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ one_div (t ^ (n + 1)))).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hc.ne']
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (1 / ((n - k).factorial : ℝ)) * grInnerPoly (n - k) t)
      (∑ k ∈ Finset.range (n + 1),
        (1 / ((n - k).factorial : ℝ)) *
          ((-1 : ℝ) ^ (n - k) * (((n - k : ℕ) : ℝ) * c ^ (n - k - 1)) * Real.exp c *
              expIntegralE1 c +
            (-1 : ℝ) ^ (n - k) * c ^ (n - k) * Real.exp c * expIntegralE1 c -
            (-1 : ℝ) ^ (n - k) * c ^ (n - k) / c +
            ∑ j ∈ Finset.Icc 1 (n - k),
              ((j - 1).factorial : ℝ) *
                ((-1 : ℝ) ^ (n - k - j) * (((n - k - j : ℕ) : ℝ) * c ^ (n - k - j - 1)))))
      c :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_grInnerPoly (n - k) hc).const_mul _
  have hprod : HasDerivAt (grLogGammaRhs n)
      ((n.factorial : ℝ) *
        (-((n + 1 : ℝ) / c ^ (n + 2)) *
            ∑ k ∈ Finset.range (n + 1), (1 / ((n - k).factorial : ℝ)) * grInnerPoly (n - k) c +
          (1 / c ^ (n + 1)) *
            ∑ k ∈ Finset.range (n + 1),
              (1 / ((n - k).factorial : ℝ)) *
                ((-1 : ℝ) ^ (n - k) * (((n - k : ℕ) : ℝ) * c ^ (n - k - 1)) * Real.exp c *
                    expIntegralE1 c +
                  (-1 : ℝ) ^ (n - k) * c ^ (n - k) * Real.exp c * expIntegralE1 c -
                  (-1 : ℝ) ^ (n - k) * c ^ (n - k) / c +
                  ∑ j ∈ Finset.Icc 1 (n - k),
                    ((j - 1).factorial : ℝ) *
                      ((-1 : ℝ) ^ (n - k - j) *
                        (((n - k - j : ℕ) : ℝ) * c ^ (n - k - j - 1)))))) c := by
    have h0 := (hinv.mul hsum).const_mul (n.factorial : ℝ)
    refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
    dsimp only [grLogGammaRhs, Pi.mul_apply]
    ring
  refine hprod.congr_deriv ?_
  have hterm_rewrite :
      -((n + 1 : ℝ) / c ^ (n + 2)) *
          ∑ k ∈ Finset.range (n + 1), (1 / ((n - k).factorial : ℝ)) * grInnerPoly (n - k) c +
        (1 / c ^ (n + 1)) *
          ∑ k ∈ Finset.range (n + 1),
            (1 / ((n - k).factorial : ℝ)) *
              ((-1 : ℝ) ^ (n - k) * (((n - k : ℕ) : ℝ) * c ^ (n - k - 1)) * Real.exp c *
                  expIntegralE1 c +
                (-1 : ℝ) ^ (n - k) * c ^ (n - k) * Real.exp c * expIntegralE1 c -
                (-1 : ℝ) ^ (n - k) * c ^ (n - k) / c +
                ∑ j ∈ Finset.Icc 1 (n - k),
                  ((j - 1).factorial : ℝ) *
                    ((-1 : ℝ) ^ (n - k - j) *
                      (((n - k - j : ℕ) : ℝ) * c ^ (n - k - j - 1)))) =
      -(∑ k ∈ Finset.range (n + 1),
          (((n + 1 - (n - k) : ℕ) : ℝ) / ((n - k).factorial : ℝ)) *
            (1 / c ^ (n + 2)) * grInnerPoly (n - k) c) -
        ∑ k ∈ Finset.range (n + 1),
          (1 / ((n - k).factorial : ℝ)) * (1 / c ^ (n + 2)) * grInnerPoly (n - k + 1) c := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrec := grInnerPoly_recurrence_alg n (n - k) (by omega) hc
    calc
      -((n + 1 : ℝ) / c ^ (n + 2)) *
          ((1 / ((n - k).factorial : ℝ)) * grInnerPoly (n - k) c) +
        (1 / c ^ (n + 1)) *
          ((1 / ((n - k).factorial : ℝ)) *
            ((-1 : ℝ) ^ (n - k) * (((n - k : ℕ) : ℝ) * c ^ (n - k - 1)) * Real.exp c *
                expIntegralE1 c +
              (-1 : ℝ) ^ (n - k) * c ^ (n - k) * Real.exp c * expIntegralE1 c -
              (-1 : ℝ) ^ (n - k) * c ^ (n - k) / c +
              ∑ j ∈ Finset.Icc 1 (n - k),
                ((j - 1).factorial : ℝ) *
                  ((-1 : ℝ) ^ (n - k - j) *
                    (((n - k - j : ℕ) : ℝ) * c ^ (n - k - j - 1)))))
        = (1 / ((n - k).factorial : ℝ)) *
            (-((n + 1 : ℝ) / c ^ (n + 2)) * grInnerPoly (n - k) c +
              (1 / c ^ (n + 1)) *
                ((-1 : ℝ) ^ (n - k) * (((n - k : ℕ) : ℝ) * c ^ (n - k - 1)) * Real.exp c *
                    expIntegralE1 c +
                  (-1 : ℝ) ^ (n - k) * c ^ (n - k) * Real.exp c * expIntegralE1 c -
                  (-1 : ℝ) ^ (n - k) * c ^ (n - k) / c +
                  ∑ j ∈ Finset.Icc 1 (n - k),
                    ((j - 1).factorial : ℝ) *
                      ((-1 : ℝ) ^ (n - k - j) *
                        (((n - k - j : ℕ) : ℝ) * c ^ (n - k - j - 1))))) := by ring
      _ = (1 / ((n - k).factorial : ℝ)) *
            (-((((n + 1 - (n - k) : ℕ) : ℝ)) / c ^ (n + 2)) * grInnerPoly (n - k) c -
              (1 / c ^ (n + 2)) * grInnerPoly (n - k + 1) c) := by rw [hrec]
      _ = -((((n + 1 - (n - k) : ℕ) : ℝ) / ((n - k).factorial : ℝ)) *
            (1 / c ^ (n + 2)) * grInnerPoly (n - k) c) -
          (1 / ((n - k).factorial : ℝ)) * (1 / c ^ (n + 2)) * grInnerPoly (n - k + 1) c := by ring
  rw [hterm_rewrite]
  let a : ℕ → ℝ := fun k ↦ (1 / c ^ (n + 2)) * grInnerPoly (n + 1 - k) c
  have hsum1 :
      ∑ k ∈ Finset.range (n + 1),
        (((n + 1 - (n - k) : ℕ) : ℝ) / ((n - k).factorial : ℝ)) *
          (1 / c ^ (n + 2)) * grInnerPoly (n - k) c =
      ∑ k ∈ Finset.range (n + 2), ((k : ℝ) / ((n + 1 - k).factorial : ℝ)) * a k := by
    rw [Finset.sum_range_succ' (f := fun k ↦ ((k : ℝ) / ((n + 1 - k).factorial : ℝ)) * a k)]
    simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hsub1 : n + 1 - (n - k) = k + 1 := by omega
    have hsub2 : n + 1 - (k + 1) = n - k := by omega
    dsimp only [a]
    rw [hsub1, hsub2]
    ring
  have hsum2 :
      ∑ k ∈ Finset.range (n + 1),
        (1 / ((n - k).factorial : ℝ)) * (1 / c ^ (n + 2)) * grInnerPoly (n - k + 1) c =
      ∑ k ∈ Finset.range (n + 2), (((n + 1 - k : ℕ) : ℝ) / ((n + 1 - k).factorial : ℝ)) * a k := by
    rw [Finset.sum_range_succ (f := fun k ↦
      (((n + 1 - k : ℕ) : ℝ) / ((n + 1 - k).factorial : ℝ)) * a k)]
    have hlast : (((n + 1 - (n + 1) : ℕ) : ℝ) / ((n + 1 - (n + 1)).factorial : ℝ)) * a (n + 1) =
        0 := by norm_num
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    have hfac_ne : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hpos : (((n - k) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    dsimp only [a]
    rw [hsub, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hfac_ne, hpos]
  rw [hsum1, hsum2, sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib]
  dsimp only [grLogGammaRhs, a]
  have hcomb :
      ∑ k ∈ Finset.range (n + 2),
        (((k : ℝ) / ((n + 1 - k).factorial : ℝ)) *
            ((1 / c ^ (n + 2)) * grInnerPoly (n + 1 - k) c) +
          (((n + 1 - k : ℕ) : ℝ) / ((n + 1 - k).factorial : ℝ)) *
            ((1 / c ^ (n + 2)) * grInnerPoly (n + 1 - k) c)) =
      (n + 1 : ℝ) * ∑ k ∈ Finset.range (n + 2),
        (1 / ((n + 1 - k).factorial : ℝ)) * grInnerPoly (n + 1 - k) c * (1 / c ^ (n + 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn1 : k ≤ n + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hcast : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
      rw [Nat.cast_sub hkn1, Nat.cast_add, Nat.cast_one]
    rw [hcast]
    ring
  rw [hcomb, ← Finset.sum_mul, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  ring

/-! ### Main closed-form theorems (Gradshteyn–Ryzhik 4.222.8) -/

/-- Closed-form evaluation of the logarithmic Laplace–Gamma integral (Gradshteyn–Ryzhik 4.222.8):
for every `n : ℕ` and `0 < c`,
`∫ x in Set.Ioi 0, Real.log (1 + x) * x ^ n * Real.exp (-(c * x))` equals
`(n! / c ^ (n + 1)) * ∑ k ∈ Finset.range (n + 1), (1 / (n - k)!) *`
`((-1) ^ (n - k) * c ^ (n - k) * Real.exp c * Real.expIntegralE1 c +`
`∑ j ∈ Finset.Icc 1 (n - k), (j - 1)! * (-c) ^ (n - k - j))`. -/
theorem integral_Ioi_log_one_add_mul_pow_exp_neg (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), Real.log (1 + x) * x ^ n * Real.exp (-(c * x)) =
      (n.factorial : ℝ) / c ^ (n + 1) *
        ∑ k ∈ Finset.range (n + 1), (1 / ((n - k).factorial : ℝ)) *
          ((-1 : ℝ) ^ (n - k) * c ^ (n - k) * Real.exp c * expIntegralE1 c +
            ∑ j ∈ Finset.Icc 1 (n - k), ((j - 1).factorial : ℝ) * (-c) ^ (n - k - j)) := by
  change ∫ x in Ioi (0 : ℝ), Real.log (1 + x) * x ^ n * Real.exp (-(c * x)) = grLogGammaRhs n c
  induction n generalizing c with
  | zero =>
    have h0 := integral_Ioi_log_one_add_mul_exp_neg hc
    dsimp only [grLogGammaRhs, grInnerPoly]
    simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, Finset.range_one,
      Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul, Finset.Icc_eq_empty_of_lt
      Nat.zero_lt_one, Finset.sum_empty, add_zero, one_div]
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h0
  | succ n ih =>
    have h_int_deriv := hasDerivAt_integral_Ioi_log_one_add_mul_pow_exp_neg n hc
    have h_rhs_deriv := hasDerivAt_grLogGammaRhs n hc
    have h_ev :
        (fun t : ℝ ↦ ∫ x in Ioi (0 : ℝ), Real.log (1 + x) * x ^ n * Real.exp (-(t * x))) =ᶠ[𝓝 c]
          grLogGammaRhs n := by
      filter_upwards [Ioi_mem_nhds hc] with t (ht : 0 < t)
      exact ih ht
    have h_rhs_deriv' := h_int_deriv.congr_of_eventuallyEq h_ev.symm
    have h_eq := h_rhs_deriv'.unique h_rhs_deriv
    linarith

/-- Linear-moment special case `n = 1` of Gradshteyn–Ryzhik 4.222.8: for every `0 < c`,
`∫ x in Set.Ioi 0, Real.log (1 + x) * x * Real.exp (-(c * x))` equals
`((1 - c) * Real.exp c * Real.expIntegralE1 c + 1) / c ^ 2`. -/
theorem integral_Ioi_log_one_add_mul_self_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), Real.log (1 + x) * x * Real.exp (-(c * x)) =
      ((1 - c) * Real.exp c * expIntegralE1 c + 1) / c ^ 2 := by
  have h1 := integral_Ioi_log_one_add_mul_pow_exp_neg 1 hc
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, Nat.sub_zero, Nat.sub_self, Nat.factorial_zero, pow_zero,
    Finset.Icc_self, one_mul, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty] at h1
  rw [h1]
  ring

/-- For every `n : ℕ` and `0 < c`, `x ↦ Real.logb 2 (1 + x) * x ^ n * Real.exp (-(c * x))` is
Lebesgue integrable on `Set.Ioi 0`. -/
theorem integrableOn_logb_two_one_add_mul_pow_exp_neg (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ Real.logb 2 (1 + x) * x ^ n * Real.exp (-(c * x))) (Ioi 0) := by
  have h := (integrableOn_log_one_add_mul_pow_exp_neg n hc).const_mul (Real.log 2)⁻¹
  refine IntegrableOn.congr_fun h (fun x _ ↦ ?_) measurableSet_Ioi
  rw [← Real.log_div_log]
  ring

/-- Base-`2` logarithmic Laplace–Gamma integral (Gradshteyn–Ryzhik 4.222.8): for every `n : ℕ`
and `0 < c`, `∫ x in Set.Ioi 0, Real.logb 2 (1 + x) * x ^ n * Real.exp (-(c * x))` equals
`((n! / (c ^ (n + 1) * Real.log 2)) * ∑ k ∈ Finset.range (n + 1), (1 / (n - k)!) *`
`((-1) ^ (n - k) * c ^ (n - k) * Real.exp c * Real.expIntegralE1 c +`
`∑ j ∈ Finset.Icc 1 (n - k), (j - 1)! * (-c) ^ (n - k - j)))`. -/
theorem integral_Ioi_logb_two_one_add_mul_pow_exp_neg (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), Real.logb 2 (1 + x) * x ^ n * Real.exp (-(c * x)) =
      ((n.factorial : ℝ) / (c ^ (n + 1) * Real.log 2)) *
        ∑ k ∈ Finset.range (n + 1), (1 / ((n - k).factorial : ℝ)) *
          ((-1 : ℝ) ^ (n - k) * c ^ (n - k) * Real.exp c * expIntegralE1 c +
            ∑ j ∈ Finset.Icc 1 (n - k), ((j - 1).factorial : ℝ) * (-c) ^ (n - k - j)) := by
  have hcongr : ∫ x in Ioi (0 : ℝ), Real.logb 2 (1 + x) * x ^ n * Real.exp (-(c * x)) =
      ∫ x in Ioi (0 : ℝ),
        (Real.log 2)⁻¹ * (Real.log (1 + x) * x ^ n * Real.exp (-(c * x))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [← Real.log_div_log]
    ring
  rw [hcongr, integral_const_mul, integral_Ioi_log_one_add_mul_pow_exp_neg n hc]
  ring

/-- Base-`2` logarithmic Laplace–Gamma integral for `n = 0`: for every `0 < c`,
`∫ x in Set.Ioi 0, Real.logb 2 (1 + x) * Real.exp (-(c * x))` equals
`Real.exp c * Real.expIntegralE1 c / (c * Real.log 2)`. -/
theorem integral_Ioi_logb_two_one_add_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), Real.logb 2 (1 + x) * Real.exp (-(c * x)) =
      Real.exp c * expIntegralE1 c / (c * Real.log 2) := by
  have h0 := integral_Ioi_logb_two_one_add_mul_pow_exp_neg 0 hc
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
    Finset.range_one, Finset.sum_singleton, Nat.sub_self, div_one, Finset.Icc_eq_empty_of_lt
    Nat.zero_lt_one, Finset.sum_empty, add_zero] at h0
  rw [h0]
  ring

/-! ### Positivity witnesses -/

/-- Strict positivity of the natural logarithmic Laplace–Gamma integral on `(0, ∞)` for every
`n : ℕ` and `0 < c`. -/
theorem integral_Ioi_log_one_add_mul_pow_exp_neg_pos (n : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < ∫ x in Ioi (0 : ℝ), Real.log (1 + x) * x ^ n * Real.exp (-(c * x)) := by
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < Real.log (1 + x) * x ^ n * Real.exp (-(c * x)) :=
    fun x (hx : 0 < x) ↦
      mul_pos (mul_pos (log_pos (by linarith)) (pow_pos hx n)) (exp_pos _)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_log_one_add_mul_pow_exp_neg n hc)).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using (hpos x hx).le
  · have hsup :
        Function.support (fun x : ℝ ↦ Real.log (1 + x) * x ^ n * Real.exp (-(c * x))) ∩ Ioi 0 =
          Ioi 0 :=
      Set.ext fun x ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hpos x h).ne', h⟩⟩
    rw [hsup, Real.volume_Ioi]
    exact ENNReal.zero_lt_top

/-- Strict positivity of the base-`2` logarithmic Laplace–Gamma integral on `(0, ∞)` for every
`n : ℕ` and `0 < c`. -/
theorem integral_Ioi_logb_two_one_add_mul_pow_exp_neg_pos (n : ℕ) {c : ℝ} (hc : 0 < c) :
    0 < ∫ x in Ioi (0 : ℝ), Real.logb 2 (1 + x) * x ^ n * Real.exp (-(c * x)) := by
  have hcongr : ∫ x in Ioi (0 : ℝ), Real.logb 2 (1 + x) * x ^ n * Real.exp (-(c * x)) =
      (Real.log 2)⁻¹ * ∫ x in Ioi (0 : ℝ), Real.log (1 + x) * x ^ n * Real.exp (-(c * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [← Real.log_div_log]
    ring
  rw [hcongr]
  exact mul_pos (inv_pos.2 (log_pos one_lt_two)) (integral_Ioi_log_one_add_mul_pow_exp_neg_pos n hc)

end Real

end
