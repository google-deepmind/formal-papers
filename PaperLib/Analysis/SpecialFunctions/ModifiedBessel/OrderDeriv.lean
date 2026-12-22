module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Order Derivatives of Macdonald's Modified Bessel Function and Half-Integer Formulas

Analytic theory of the order derivative `∂_ν K_ν(x)` of Macdonald's modified Bessel function of
the second kind via parametric differentiation of Schläfli's hyperbolic integral, exact
half-integer closed forms at `ν ∈ {±1/2, 3/2}` in terms of the exponential integral `E_1` (and
`Ei`), the half-integer `I_{3/2}` closed form, and the half-integer Wronskian order-derivative
identity and its large-argument limit.

## Main declarations

* `Real.besselI_three_halves`: half-integer closed form
  `I_{3/2}(x) = √(2 / (π * x)) * (cosh x - sinh x / x)` for `0 < x`.
* `Real.hasDerivAt_besselK_order`, `Real.differentiable_besselK_order`,
  `Real.deriv_besselK_order_def`, `Real.deriv_besselK_order_neg`,
  `Real.deriv_besselK_order_zero`: parametric differentiation of `ν ↦ K_ν(x)` for `0 < x`,
  oddness in `ν`, and vanishing at `ν = 0`.
* `Real.deriv_besselK_order_one_half`,
  `Real.deriv_besselK_order_one_half_eq_cauchyExpIntegral`,
  `Real.deriv_besselK_order_neg_one_half`, `Real.deriv_besselK_order_three_halves`: exact
  half-integer order derivatives `∂_ν K_ν(x)` at `ν = 1 / 2`, `-1 / 2`, and `3 / 2` in terms of
  `Real.expIntegralE1` and `Real.cauchyExpIntegral`.
* `Real.besselK_one_half_mul_besselI_add`, `Real.hasDerivAt_besselK_wronskian_at_one`,
  `Real.deriv_besselK_wronskian_at_one`, `Real.tendsto_besselK_wronskian_deriv_atTop`:
  half-integer Wronskian sum identity `2 / x`, its order derivative at `s = 1` in terms of `E_1`,
  and vanishing of `(x / 2) * ∂_s|_{s=1} W(s, x)` as `x → +∞`.

## References

* James Cogdell, Jay Jorgenson, Lejla Smajlovic, *Kronecker limit functions and an extension of
  the Rohrlich-Jensen formula*, arXiv:2101.09599 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### Half-integer `I_{3/2}` and parametric order differentiation of `K_ν` -/

/-- Half-integer closed form `I_{3/2}(x) = √(2 / (π * x)) * (cosh x - sinh x / x)` for `0 < x`. -/
theorem besselI_three_halves {x : ℝ} (hx : 0 < x) :
    besselI (3 / 2) x = sqrt (2 / (π * x)) * (cosh x - sinh x / x) := by
  have hrec := besselI_sub_besselI (1 / 2) hx.ne'
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by ring, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring,
    show 2 * (1 / 2 : ℝ) = 1 by ring, besselI_neg_one_half hx, besselI_one_half hx] at hrec
  linear_combination -hrec

private lemma exp_le_two_mul_cosh (u : ℝ) : exp u ≤ 2 * cosh u := by
  rw [cosh_eq]
  linarith [exp_pos (-u)]

private lemma abs_sinh_le_exp_abs_local (u : ℝ) : |sinh u| ≤ exp |u| := by
  have h1 : |sinh u| ≤ |cosh u| := sq_le_sq.mp (by linarith [cosh_sq_sub_sinh_sq u])
  rw [abs_of_pos (cosh_pos u), cosh_eq] at h1
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    linarith [exp_le_exp.mpr (by linarith : -u ≤ u)]
  · rw [abs_of_neg hu]
    linarith [exp_le_exp.mpr (by linarith : u ≤ -u)]

/-- Parametric differentiation of Schläfli's integral with respect to the order `ν` for `0 < x`:
`∂_ν K_ν(x) = ∫ t in Ioi 0, exp (-x * cosh t) * (t * sinh (ν * t))`. -/
theorem hasDerivAt_besselK_order (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun μ : ℝ ↦ besselK μ x)
      (∫ t in Ioi (0 : ℝ), exp (-x * cosh t) * (t * sinh (ν * t))) ν := by
  let F : ℝ → ℝ → ℝ := fun μ t ↦ exp (-x * cosh t) * cosh (μ * t)
  let F' : ℝ → ℝ → ℝ := fun μ t ↦ exp (-x * cosh t) * (t * sinh (μ * t))
  let bound : ℝ → ℝ := fun t ↦ 2 * (exp (-x * cosh t) * cosh ((|ν| + 2) * t))
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_exp_neg_mul_cosh_mul_cosh (|ν| + 2) hx).const_mul 2
  have hK : (fun μ : ℝ ↦ besselK μ x) = fun μ : ℝ ↦ ∫ t in Ioi (0 : ℝ), F μ t :=
    funext fun μ ↦ besselK_def μ x
  rw [hK]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Metric.ball ν 1) (F := F) (F' := F')
    (bound := bound)
    (Metric.ball_mem_nhds ν one_pos)
    (Eventually.of_forall fun μ ↦ (by fun_prop : Continuous (F μ)).aestronglyMeasurable)
    (integrableOn_exp_neg_mul_cosh_mul_cosh ν hx)
    (by fun_prop : Continuous (F' ν)).aestronglyMeasurable
    ?_ hb_int ?_).2
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) μ hμ ↦ ?_
    have hμ_le : |μ| ≤ |ν| + 1 := by
      have hdist : |μ - ν| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hμ
      calc |μ| = |(μ - ν) + ν| := by ring_nf
        _ ≤ |μ - ν| + |ν| := abs_add_le _ _
        _ ≤ |ν| + 1 := by linarith
    dsimp only [F', bound]
    rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos ht]
    have hsinh : |sinh (μ * t)| ≤ exp ((|ν| + 1) * t) := by
      calc |sinh (μ * t)| ≤ exp |μ * t| := abs_sinh_le_exp_abs_local (μ * t)
        _ = exp (|μ| * t) := by rw [abs_mul, abs_of_pos ht]
        _ ≤ exp ((|ν| + 1) * t) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hμ_le ht.le)
    have ht_exp : t ≤ exp t := by linarith [add_one_le_exp t]
    have hprod : t * |sinh (μ * t)| ≤ 2 * cosh ((|ν| + 2) * t) := by
      calc t * |sinh (μ * t)| ≤ exp t * exp ((|ν| + 1) * t) :=
            mul_le_mul ht_exp hsinh (abs_nonneg _) (exp_pos t).le
        _ = exp ((|ν| + 2) * t) := by rw [← exp_add]; congr 1; ring
        _ ≤ 2 * cosh ((|ν| + 2) * t) := exp_le_two_mul_cosh _
    calc exp (-x * cosh t) * (t * |sinh (μ * t)|)
        ≤ exp (-x * cosh t) * (2 * cosh ((|ν| + 2) * t)) :=
          mul_le_mul_of_nonneg_left hprod (exp_pos _).le
      _ = 2 * (exp (-x * cosh t) * cosh ((|ν| + 2) * t)) := by ring
  · refine Eventually.of_forall fun t μ _ ↦ ?_
    dsimp only [F, F']
    have hlin : HasDerivAt (fun y : ℝ ↦ y * t) t μ := by
      simpa using (hasDerivAt_id' μ).mul_const t
    have hc0 := (hasDerivAt_cosh (μ * t)).comp μ hlin
    exact (hc0.const_mul (exp (-x * cosh t))).congr_deriv (by ring)

/-- For `0 < x`, `ν ↦ K_ν(x)` is differentiable on `ℝ`. -/
theorem differentiable_besselK_order {x : ℝ} (hx : 0 < x) :
    Differentiable ℝ (fun ν : ℝ ↦ besselK ν x) :=
  fun ν ↦ (hasDerivAt_besselK_order ν hx).differentiableAt

/-- Integral representation of the order derivative `deriv (fun μ ↦ K_μ(x)) ν` for `0 < x`. -/
theorem deriv_besselK_order_def (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun μ : ℝ ↦ besselK μ x) ν =
      ∫ t in Ioi (0 : ℝ), exp (-x * cosh t) * (t * sinh (ν * t)) :=
  (hasDerivAt_besselK_order ν hx).deriv

/-- Oddness of the order derivative: `∂_ν K_{-ν}(x) = -∂_ν K_ν(x)` for all `ν, x : ℝ`. -/
theorem deriv_besselK_order_neg (ν x : ℝ) :
    deriv (fun μ : ℝ ↦ besselK μ x) (-ν) = -deriv (fun μ : ℝ ↦ besselK μ x) ν := by
  have heven : (fun μ : ℝ ↦ besselK (-μ) x) = fun μ : ℝ ↦ besselK μ x :=
    funext fun μ ↦ besselK_neg_left μ x
  have hcomp := deriv_comp_neg (fun μ : ℝ ↦ besselK μ x) ν
  rw [heven] at hcomp
  linarith

/-- Vanishing of the order derivative at `ν = 0`: `∂_ν K_0(x) = 0` for all `x : ℝ`. -/
theorem deriv_besselK_order_zero (x : ℝ) :
    deriv (fun μ : ℝ ↦ besselK μ x) 0 = 0 := by
  have h := deriv_besselK_order_neg 0 x
  rw [neg_zero] at h
  linarith

/-! ### Exact half-integer order derivatives via the inhomogeneous Bessel ODE -/

private def besselKOrderHalfPow (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), exp (-x * cosh t) * cosh t ^ k * (t * sinh (t / 2))

private lemma sinh_le_mul_exp (u : ℝ) : sinh u ≤ u * exp u := by
  have hexp : 1 - 2 * u ≤ exp (-2 * u) := by linarith [add_one_le_exp (-2 * u)]
  have hmul : (1 - 2 * u) * exp u ≤ exp (-u) := by
    calc (1 - 2 * u) * exp u ≤ exp (-2 * u) * exp u :=
          mul_le_mul_of_nonneg_right hexp (exp_pos u).le
      _ = exp (-u) := by rw [← exp_add]; congr 1; ring
  rw [sinh_eq]
  linarith

private lemma one_add_sq_div_two_le_cosh (t : ℝ) : 1 + t ^ 2 / 2 ≤ cosh t := by
  have h := sum_le_hasSum (Finset.range 2)
    (fun n _ ↦ by rw [mul_comm 2 n, pow_mul]; positivity) (hasSum_cosh t)
  simpa [Finset.sum_range_succ, Nat.factorial] using h

private lemma integrableOn_besselKOrderHalfPow (k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) * cosh t ^ k * (t * sinh (t / 2))) (Ioi 0) := by
  refine ((integrableOn_exp_neg_mul_cosh_mul_cosh ((k + 2 : ℕ) : ℝ) hx).const_mul 2).mono'
    (by fun_prop) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hcosh : cosh t ≤ exp t := by
    rw [cosh_eq]
    linarith [exp_le_exp.mpr (by linarith : -t ≤ t)]
  have hpow : cosh t ^ k ≤ exp (k * t) := by
    calc cosh t ^ k ≤ (exp t) ^ k := pow_le_pow_left₀ (cosh_pos t).le hcosh k
      _ = exp (k * t) := by rw [← exp_natCast_mul]
  have hsinh_nn : 0 ≤ sinh (t / 2) := sinh_nonneg_iff.mpr (by linarith)
  have hsinh : sinh (t / 2) ≤ exp (t / 2) := by
    calc sinh (t / 2) ≤ exp |t / 2| :=
          (abs_sinh_le_exp_abs_local (t / 2)).trans' (le_abs_self _)
      _ = exp (t / 2) := by rw [abs_of_pos (half_pos ht)]
  have hprod : cosh t ^ k * (t * sinh (t / 2)) ≤ 2 * cosh (((k + 2 : ℕ) : ℝ) * t) := by
    have ht_exp : t ≤ exp t := by linarith [add_one_le_exp t]
    calc cosh t ^ k * (t * sinh (t / 2))
        ≤ exp (k * t) * (exp t * exp (t / 2)) :=
          mul_le_mul hpow (mul_le_mul ht_exp hsinh hsinh_nn (exp_pos t).le)
            (mul_nonneg ht.le hsinh_nn) (exp_pos _).le
      _ = exp ((k + 1 + 1 / 2) * t) := by rw [← exp_add, ← exp_add]; congr 1; ring
      _ ≤ exp (((k + 2 : ℕ) : ℝ) * t) := by
          refine exp_le_exp.mpr ?_
          push_cast
          nlinarith [ht]
      _ ≤ 2 * cosh (((k + 2 : ℕ) : ℝ) * t) := exp_le_two_mul_cosh _
  rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (pow_pos (cosh_pos t) k),
    abs_of_pos (mul_pos ht (sinh_pos_iff.mpr (half_pos ht)))]
  calc exp (-x * cosh t) * cosh t ^ k * (t * sinh (t / 2))
      = exp (-x * cosh t) * (cosh t ^ k * (t * sinh (t / 2))) := by ring
    _ ≤ exp (-x * cosh t) * (2 * cosh (((k + 2 : ℕ) : ℝ) * t)) :=
        mul_le_mul_of_nonneg_left hprod (exp_pos _).le
    _ = 2 * (exp (-x * cosh t) * cosh (((k + 2 : ℕ) : ℝ) * t)) := by ring

private lemma hasDerivAt_besselKOrderHalfPow (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselKOrderHalfPow k) (-besselKOrderHalfPow (k + 1) x) x := by
  have hx2 : 0 < x / 2 := half_pos hx
  let F : ℝ → ℝ → ℝ := fun u t ↦ exp (-u * cosh t) * cosh t ^ k * (t * sinh (t / 2))
  let F' : ℝ → ℝ → ℝ := fun u t ↦ -(exp (-u * cosh t) * cosh t ^ (k + 1) * (t * sinh (t / 2)))
  let bound : ℝ → ℝ := fun t ↦
    2 * (exp (-(x / 2) * cosh t) * cosh (((k + 3 : ℕ) : ℝ) * t))
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_exp_neg_mul_cosh_mul_cosh ((k + 3 : ℕ) : ℝ) hx2).const_mul 2
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (x / 2)) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds (half_lt_self hx))
    (Eventually.of_forall fun u ↦ (by fun_prop : Continuous (F u)).aestronglyMeasurable)
    (integrableOn_besselKOrderHalfPow k hx)
    (by fun_prop : Continuous (F' x)).aestronglyMeasurable
    ?_ hb_int ?_).2
  · refine hd.congr_deriv ?_
    simp only [F', besselKOrderHalfPow, integral_neg]
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) u (hu : x / 2 < u) ↦ ?_
    dsimp only [F', bound]
    have hcosh : cosh t ≤ exp t := by
      rw [cosh_eq]
      linarith [exp_le_exp.mpr (by linarith : -t ≤ t)]
    have hpow : cosh t ^ (k + 1) ≤ exp (((k + 1 : ℕ) : ℝ) * t) := by
      calc cosh t ^ (k + 1) ≤ (exp t) ^ (k + 1) := pow_le_pow_left₀ (cosh_pos t).le hcosh (k + 1)
        _ = exp (((k + 1 : ℕ) : ℝ) * t) := by rw [← exp_natCast_mul]
    have hsinh_nn : 0 ≤ sinh (t / 2) := sinh_nonneg_iff.mpr (by linarith)
    have hsinh : sinh (t / 2) ≤ exp (t / 2) := by
      calc sinh (t / 2) ≤ exp |t / 2| :=
            (abs_sinh_le_exp_abs_local (t / 2)).trans' (le_abs_self _)
        _ = exp (t / 2) := by rw [abs_of_pos (half_pos ht)]
    have ht_exp : t ≤ exp t := by linarith [add_one_le_exp t]
    have hprod : cosh t ^ (k + 1) * (t * sinh (t / 2)) ≤ 2 * cosh (((k + 3 : ℕ) : ℝ) * t) := by
      calc cosh t ^ (k + 1) * (t * sinh (t / 2))
          ≤ exp (((k + 1 : ℕ) : ℝ) * t) * (exp t * exp (t / 2)) :=
            mul_le_mul hpow (mul_le_mul ht_exp hsinh hsinh_nn (exp_pos t).le)
              (mul_nonneg ht.le hsinh_nn) (exp_pos _).le
        _ = exp (((k + 2 : ℕ) : ℝ) * t + t / 2) := by
            rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
        _ ≤ exp (((k + 3 : ℕ) : ℝ) * t) := by
            refine exp_le_exp.mpr ?_
            push_cast
            nlinarith [ht]
        _ ≤ 2 * cosh (((k + 3 : ℕ) : ℝ) * t) := exp_le_two_mul_cosh _
    have hexp : exp (-u * cosh t) ≤ exp (-(x / 2) * cosh t) :=
      exp_le_exp.mpr (by nlinarith [cosh_pos t])
    rw [norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_pos (exp_pos _),
      abs_of_pos (pow_pos (cosh_pos t) (k + 1)),
      abs_of_pos (mul_pos ht (sinh_pos_iff.mpr (half_pos ht)))]
    calc exp (-u * cosh t) * cosh t ^ (k + 1) * (t * sinh (t / 2))
        = exp (-u * cosh t) * (cosh t ^ (k + 1) * (t * sinh (t / 2))) := by ring
      _ ≤ exp (-(x / 2) * cosh t) * (cosh t ^ (k + 1) * (t * sinh (t / 2))) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ ≤ exp (-(x / 2) * cosh t) * (2 * cosh (((k + 3 : ℕ) : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left hprod (exp_pos _).le
      _ = 2 * (exp (-(x / 2) * cosh t) * cosh (((k + 3 : ℕ) : ℝ) * t)) := by ring
  · refine Eventually.of_forall fun t u _ ↦ ?_
    dsimp only [F, F']
    have h1 : HasDerivAt (fun u : ℝ ↦ -u * cosh t) (-cosh t) u :=
      ((hasDerivAt_id' u).neg.mul_const (cosh t)).congr_deriv (by ring)
    exact (((h1.exp).mul_const (cosh t ^ k)).mul_const (t * sinh (t / 2))).congr_deriv (by
      rw [pow_succ]; ring)

private lemma besselKOrderHalf_eq_pow_zero {x : ℝ} (hx : 0 < x) :
    deriv (fun ν : ℝ ↦ besselK ν x) (1 / 2) = besselKOrderHalfPow 0 x := by
  rw [deriv_besselK_order_def (1 / 2) hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [pow_zero, mul_one]
  ring_nf

private lemma sq_mul_deriv_deriv_besselKOrderHalf_sub {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (fun y : ℝ ↦ deriv (fun ν : ℝ ↦ besselK ν y) (1 / 2))) x +
        x * deriv (fun y : ℝ ↦ deriv (fun ν : ℝ ↦ besselK ν y) (1 / 2)) x -
        (x ^ 2 + 1 / 4) * deriv (fun ν : ℝ ↦ besselK ν x) (1 / 2) =
      besselK (1 / 2) x := by
  let g : ℝ → ℝ := fun t ↦
    exp (-x * cosh t) *
      (-x * sinh t * (t * sinh (t / 2)) - (sinh (t / 2) + (t / 2) * cosh (t / 2)))
  let g' : ℝ → ℝ := fun t ↦
    x ^ 2 * (exp (-x * cosh t) * cosh t ^ 2 * (t * sinh (t / 2))) -
      x * (exp (-x * cosh t) * cosh t * (t * sinh (t / 2))) -
      (x ^ 2 + 1 / 4) * (exp (-x * cosh t) * (t * sinh (t / 2))) -
      exp (-x * cosh t) * cosh (1 / 2 * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u ↦ exp (-x * cosh u)) ((-x * sinh t) * exp (-x * cosh t)) t := by
      have hc : HasDerivAt (fun u ↦ -x * cosh u) (-x * sinh t) t :=
        ((hasDerivAt_cosh t).const_mul (-x)).congr_deriv (by ring)
      exact hc.exp.congr_deriv (by ring)
    have hlin : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) t :=
      (hasDerivAt_id' t).div_const 2
    have hsh : HasDerivAt (fun u ↦ sinh (u / 2)) (cosh (t / 2) / 2) t := by
      have h0 := (hasDerivAt_sinh (t / 2)).comp t hlin
      simpa [Function.comp_def, div_eq_mul_inv] using h0
    have hch : HasDerivAt (fun u ↦ cosh (u / 2)) (sinh (t / 2) / 2) t := by
      have h0 := (hasDerivAt_cosh (t / 2)).comp t hlin
      simpa [Function.comp_def, div_eq_mul_inv] using h0
    have hψ : HasDerivAt (fun u ↦ u * sinh (u / 2))
        (sinh (t / 2) + (t / 2) * cosh (t / 2)) t :=
      ((hasDerivAt_id' t).mul hsh).congr_deriv (by ring)
    have hψ' : HasDerivAt (fun u ↦ sinh (u / 2) + (u / 2) * cosh (u / 2))
        (cosh (t / 2) + (t / 4) * sinh (t / 2)) t :=
      (hsh.add (hlin.mul hch)).congr_deriv (by ring)
    have hbr : HasDerivAt
        (fun u ↦ -x * sinh u * (u * sinh (u / 2)) - (sinh (u / 2) + (u / 2) * cosh (u / 2)))
        (-x * cosh t * (t * sinh (t / 2)) - x * sinh t * (sinh (t / 2) + (t / 2) * cosh (t / 2)) -
          (cosh (t / 2) + (t / 4) * sinh (t / 2))) t :=
      (((hasDerivAt_sinh t).const_mul (-x)).mul hψ).sub hψ' |>.congr_deriv (by ring)
    refine (h1.mul hbr).congr_deriv ?_
    dsimp only [g']
    rw [show 1 / 2 * t = t / 2 by ring]
    linear_combination -x ^ 2 * exp (-x * cosh t) * (t * sinh (t / 2)) * cosh_sq_sub_sinh_sq t
  have hi2 : IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) * cosh t ^ 2 * (t * sinh (t / 2)))
      (Ioi 0) :=
    integrableOn_besselKOrderHalfPow 2 hx
  have hi1 : IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) * cosh t * (t * sinh (t / 2)))
      (Ioi 0) := by
    simpa [pow_one] using integrableOn_besselKOrderHalfPow 1 hx
  have hi0 : IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) * (t * sinh (t / 2))) (Ioi 0) := by
    simpa [pow_zero, mul_one] using integrableOn_besselKOrderHalfPow 0 hx
  have hiK : IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) * cosh (1 / 2 * t)) (Ioi 0) :=
    integrableOn_exp_neg_mul_cosh_mul_cosh (1 / 2) hx
  have hg'_int : IntegrableOn g' (Ioi 0) :=
    (((hi2.const_mul (x ^ 2)).sub (hi1.const_mul x)).sub (hi0.const_mul (x ^ 2 + 1 / 4))).sub hiK
  have htop : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set M : ℝ := log (10 / x)
    set C : ℝ := (x + 2) * exp (5 * (M - 1))
    have hexpM : (x / 2) * exp M = 5 := by
      rw [exp_log (by positivity)]; field_simp [hx.ne']; norm_num
    have hlim : Tendsto (fun t : ℝ ↦ C * exp (-t)) atTop (𝓝 0) := by
      simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
    have hsinh : |sinh t| ≤ cosh t := by
      have hsq : sinh t ^ 2 ≤ cosh t ^ 2 := by linarith [cosh_sq_sub_sinh_sq t]
      simpa [abs_of_pos (cosh_pos t)] using sq_le_sq.mp hsq
    have hcosh : cosh t ≤ exp t := by
      rw [cosh_eq]; linarith [exp_le_exp.mpr (by linarith : -t ≤ t)]
    have hsh2 : |sinh (t / 2)| ≤ exp t :=
      (abs_sinh_le_exp_abs_local (t / 2)).trans
        (by rw [abs_of_nonneg (by linarith)]; exact exp_le_exp.mpr (by linarith))
    have hch2 : cosh (t / 2) ≤ exp t := by
      rw [cosh_eq]
      have h1 : exp (-(t / 2)) ≤ exp (t / 2) := exp_le_exp.mpr (by linarith)
      linarith [exp_le_exp.mpr (by linarith : t / 2 ≤ t)]
    have ht_exp : t ≤ exp t := by linarith [add_one_le_exp t]
    have hbr : |-x * sinh t * (t * sinh (t / 2)) - (sinh (t / 2) + (t / 2) * cosh (t / 2))| ≤
        (x + 2) * exp (4 * t) := by
      have h1 : |-x * sinh t * (t * sinh (t / 2))| ≤ x * exp (3 * t) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hx, abs_mul, abs_of_nonneg ht]
        calc x * |sinh t| * (t * |sinh (t / 2)|)
            ≤ x * exp t * (exp t * exp t) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hsinh.trans hcosh) hx.le)
                (mul_le_mul ht_exp hsh2 (abs_nonneg _) (exp_pos t).le)
                (by positivity) (by positivity)
          _ = x * exp (3 * t) := by rw [mul_assoc, ← exp_add, ← exp_add]; congr 2; ring
      have h2 : |sinh (t / 2) + (t / 2) * cosh (t / 2)| ≤ 2 * exp (2 * t) := by
        calc |sinh (t / 2) + (t / 2) * cosh (t / 2)|
            ≤ |sinh (t / 2)| + (t / 2) * cosh (t / 2) := by
              simpa [abs_of_nonneg (by positivity : 0 ≤ (t / 2) * cosh (t / 2))] using
                abs_add_le (sinh (t / 2)) ((t / 2) * cosh (t / 2))
          _ ≤ exp t + exp t * exp t := by
              gcongr
              linarith [ht_exp]
          _ ≤ exp (2 * t) + exp (2 * t) := by
              rw [← exp_add, show t + t = 2 * t by ring]
              gcongr
              linarith
          _ = 2 * exp (2 * t) := by ring
      have h3 : exp (3 * t) ≤ exp (4 * t) := exp_le_exp.mpr (by linarith)
      have h4 : exp (2 * t) ≤ exp (4 * t) := exp_le_exp.mpr (by linarith)
      calc |-x * sinh t * (t * sinh (t / 2)) - (sinh (t / 2) + (t / 2) * cosh (t / 2))|
          ≤ |-x * sinh t * (t * sinh (t / 2))| + |sinh (t / 2) + (t / 2) * cosh (t / 2)| :=
            abs_sub _ _
        _ ≤ x * exp (3 * t) + 2 * exp (2 * t) := add_le_add h1 h2
        _ ≤ x * exp (4 * t) + 2 * exp (4 * t) := by gcongr
        _ = (x + 2) * exp (4 * t) := by ring
    have hexp_dom : exp (-x * cosh t) * exp (4 * t) ≤ exp (5 * (M - 1)) * exp (-t) := by
      have hlin : 5 * (1 + t - M) ≤ x * cosh t := by
        have h1 : 1 + (t - M) ≤ exp (t - M) := by linarith [add_one_le_exp (t - M)]
        have h2 : 5 * (1 + t - M) ≤ 5 * (exp t / exp M) := by
          rw [exp_sub] at h1; linarith
        have h3 : 5 * (exp t / exp M) = (x / 2) * exp t := by
          rw [← hexpM]; field_simp [(exp_pos M).ne']
        have h4 : (x / 2) * exp t ≤ x * cosh t := by
          nlinarith [exp_le_two_mul_cosh t]
        linarith
      rw [← exp_add, ← exp_add]
      exact exp_le_exp.mpr (by linarith)
    rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    calc exp (-x * cosh t) *
          |-x * sinh t * (t * sinh (t / 2)) - (sinh (t / 2) + (t / 2) * cosh (t / 2))|
        ≤ exp (-x * cosh t) * ((x + 2) * exp (4 * t)) :=
          mul_le_mul_of_nonneg_left hbr (exp_pos _).le
      _ = (x + 2) * (exp (-x * cosh t) * exp (4 * t)) := by ring
      _ ≤ (x + 2) * (exp (5 * (M - 1)) * exp (-t)) :=
          mul_le_mul_of_nonneg_left hexp_dom (by positivity)
      _ = C * exp (-t) := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int htop
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have heval : ∫ t in Ioi (0 : ℝ), g' t =
      x ^ 2 * besselKOrderHalfPow 2 x - x * besselKOrderHalfPow 1 x -
        (x ^ 2 + 1 / 4) * besselKOrderHalfPow 0 x - besselK (1 / 2) x := by
    have h12 : IntegrableOn (fun t : ℝ ↦
        x ^ 2 * (exp (-x * cosh t) * cosh t ^ 2 * (t * sinh (t / 2))) -
          x * (exp (-x * cosh t) * cosh t * (t * sinh (t / 2)))) (Ioi 0) :=
      (hi2.const_mul (x ^ 2)).sub (hi1.const_mul x)
    have h120 : IntegrableOn (fun t : ℝ ↦
        x ^ 2 * (exp (-x * cosh t) * cosh t ^ 2 * (t * sinh (t / 2))) -
          x * (exp (-x * cosh t) * cosh t * (t * sinh (t / 2))) -
          (x ^ 2 + 1 / 4) * (exp (-x * cosh t) * (t * sinh (t / 2)))) (Ioi 0) :=
      h12.sub (hi0.const_mul (x ^ 2 + 1 / 4))
    dsimp only [g']
    rw [integral_sub h120 hiK, integral_sub h12 (hi0.const_mul (x ^ 2 + 1 / 4)),
      integral_sub (hi2.const_mul (x ^ 2)) (hi1.const_mul x),
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← besselK_def]
    simp only [besselKOrderHalfPow, pow_one, pow_zero, mul_one]
  rw [heval] at hftc
  have hev1 : (fun y : ℝ ↦ deriv (fun ν : ℝ ↦ besselK ν y) (1 / 2)) =ᶠ[𝓝 x]
      besselKOrderHalfPow 0 := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact besselKOrderHalf_eq_pow_zero hy
  have hd1 : HasDerivAt (fun y : ℝ ↦ deriv (fun ν : ℝ ↦ besselK ν y) (1 / 2))
      (-besselKOrderHalfPow 1 x) x :=
    (hasDerivAt_besselKOrderHalfPow 0 hx).congr_of_eventuallyEq hev1
  have hev2 : deriv (fun y : ℝ ↦ deriv (fun ν : ℝ ↦ besselK ν y) (1 / 2)) =ᶠ[𝓝 x]
      fun y ↦ -besselKOrderHalfPow 1 y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    have hevy : (fun z : ℝ ↦ deriv (fun ν : ℝ ↦ besselK ν z) (1 / 2)) =ᶠ[𝓝 y]
        besselKOrderHalfPow 0 := by
      filter_upwards [eventually_gt_nhds hy] with z hz
      exact besselKOrderHalf_eq_pow_zero hz
    exact ((hasDerivAt_besselKOrderHalfPow 0 hy).congr_of_eventuallyEq hevy).deriv
  have hd2 : HasDerivAt (deriv (fun y : ℝ ↦ deriv (fun ν : ℝ ↦ besselK ν y) (1 / 2)))
      (besselKOrderHalfPow 2 x) x := by
    have hd := (hasDerivAt_besselKOrderHalfPow 1 hx).neg.congr_of_eventuallyEq hev2
    rwa [neg_neg, show (1 : ℕ) + 1 = 2 by norm_num] at hd
  rw [hd2.deriv, hd1.deriv, besselKOrderHalf_eq_pow_zero hx]
  linarith

private lemma tendsto_exp_mul_sqrt_mul_besselK_order_one_half_atTop :
    Tendsto (fun x : ℝ ↦ exp x * (√x * deriv (fun ν : ℝ ↦ besselK ν x) (1 / 2))) atTop (𝓝 0) := by
  set C : ℝ := 4 * exp (1 / 4) * √(2 * π)
  have hlim : Tendsto (fun x : ℝ ↦ C / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [deriv_besselK_order_def (1 / 2) hx]
    refine mul_nonneg (exp_pos x).le (mul_nonneg (sqrt_nonneg x) ?_)
    refine integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t (ht : 0 < t) ↦ ?_)
    have hsh : 0 ≤ sinh (1 / 2 * t) := sinh_nonneg_iff.mpr (by linarith)
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x (hx1 : 1 ≤ x)
    have hx : 0 < x := zero_lt_one.trans_le hx1
    rw [deriv_besselK_order_def (1 / 2) hx]
    have hgauss_int : IntegrableOn (fun t : ℝ ↦ exp (-(x / 8) * t ^ 2)) (Ioi 0) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < x / 8)).integrableOn
    have hmono : (∫ t in Ioi (0 : ℝ), exp (-x * cosh t) * (t * sinh (1 / 2 * t))) ≤
        ∫ t in Ioi (0 : ℝ), (4 * exp (-x + 1 / 4) / x) * exp (-(x / 8) * t ^ 2) := by
      refine setIntegral_mono_on ?_ (hgauss_int.const_mul _) measurableSet_Ioi
        fun t (ht : 0 < t) ↦ ?_
      · have hcongr : (fun t : ℝ ↦ exp (-x * cosh t) * (t * sinh (1 / 2 * t))) =
            fun t : ℝ ↦ exp (-x * cosh t) * cosh t ^ 0 * (t * sinh (t / 2)) := by
          ext t; rw [pow_zero, mul_one]; ring_nf
        rw [hcongr]
        exact integrableOn_besselKOrderHalfPow 0 hx
      · have hsh : sinh (1 / 2 * t) ≤ (t / 2) * exp (t / 2) := by
          rw [show 1 / 2 * t = t / 2 by ring]
          exact sinh_le_mul_exp (t / 2)
        have h1 : t * sinh (1 / 2 * t) ≤ (t ^ 2 / 2) * exp (t / 2) := by
          calc t * sinh (1 / 2 * t) ≤ t * ((t / 2) * exp (t / 2)) :=
                mul_le_mul_of_nonneg_left hsh ht.le
            _ = (t ^ 2 / 2) * exp (t / 2) := by ring
        have hcosh : -x * cosh t + t / 2 ≤ -x + 1 / 4 - (x / 4) * t ^ 2 := by
          have hc : 1 + t ^ 2 / 2 ≤ cosh t := one_add_sq_div_two_le_cosh t
          have ht2 : t / 2 ≤ t ^ 2 / 4 + 1 / 4 := by nlinarith [sq_nonneg (t - 1)]
          nlinarith [sq_nonneg t]
        have hsq_exp : (x / 8) * t ^ 2 ≤ exp ((x / 8) * t ^ 2) := by
          linarith [add_one_le_exp ((x / 8) * t ^ 2)]
        have ht2_exp : t ^ 2 * exp (-(x / 4) * t ^ 2) ≤ (8 / x) * exp (-(x / 8) * t ^ 2) := by
          have hmul : t ^ 2 * exp (-(x / 8) * t ^ 2) ≤ 8 / x := by
            have h1' : (x / 8) * (t ^ 2 * exp (-(x / 8) * t ^ 2)) ≤ 1 := by
              calc (x / 8) * (t ^ 2 * exp (-(x / 8) * t ^ 2))
                  = ((x / 8) * t ^ 2) * exp (-((x / 8) * t ^ 2)) := by rw [neg_mul]; ring
                _ ≤ exp ((x / 8) * t ^ 2) * exp (-((x / 8) * t ^ 2)) :=
                    mul_le_mul_of_nonneg_right hsq_exp (exp_pos _).le
                _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
            nlinarith [div_mul_cancel₀ (8 : ℝ) hx.ne']
          calc t ^ 2 * exp (-(x / 4) * t ^ 2)
              = (t ^ 2 * exp (-(x / 8) * t ^ 2)) * exp (-(x / 8) * t ^ 2) := by
                rw [mul_assoc, ← exp_add]; congr 2; ring
            _ ≤ (8 / x) * exp (-(x / 8) * t ^ 2) :=
                mul_le_mul_of_nonneg_right hmul (exp_pos _).le
        have hexp_split : exp (-x + 1 / 4 - (x / 4) * t ^ 2) =
            exp (-x + 1 / 4) * exp (-(x / 4) * t ^ 2) := by
          rw [show -x + 1 / 4 - (x / 4) * t ^ 2 = (-x + 1 / 4) + -(x / 4) * t ^ 2 by ring,
            exp_add]
        calc exp (-x * cosh t) * (t * sinh (1 / 2 * t))
            ≤ exp (-x * cosh t) * ((t ^ 2 / 2) * exp (t / 2)) :=
              mul_le_mul_of_nonneg_left h1 (exp_pos _).le
          _ = (1 / 2) * (t ^ 2 * exp (-x * cosh t + t / 2)) := by
              rw [exp_add]; ring
          _ ≤ (1 / 2) * (t ^ 2 * exp (-x + 1 / 4 - (x / 4) * t ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hcosh) (sq_nonneg t)) (by positivity)
          _ = (1 / 2) * exp (-x + 1 / 4) * (t ^ 2 * exp (-(x / 4) * t ^ 2)) := by
              rw [hexp_split]; ring
          _ ≤ (1 / 2) * exp (-x + 1 / 4) * ((8 / x) * exp (-(x / 8) * t ^ 2)) :=
              mul_le_mul_of_nonneg_left ht2_exp (by positivity)
          _ = (4 * exp (-x + 1 / 4) / x) * exp (-(x / 8) * t ^ 2) := by ring
    rw [integral_const_mul, integral_gaussian_Ioi] at hmono
    have hcalc : exp x * (√x * ((4 * exp (-x + 1 / 4) / x) * (√(π / (x / 8)) / 2))) = C / x := by
      have hexp_cancel : exp x * exp (-x + 1 / 4) = exp (1 / 4) := by
        rw [← exp_add, show x + (-x + 1 / 4) = 1 / 4 by ring]
      have hsqrt_cancel : √x * √(π / (x / 8)) = √(2 * π) * 2 := by
        rw [← sqrt_mul hx.le, show x * (π / (x / 8)) = (2 * π) * 4 by field_simp [hx.ne']; ring,
          sqrt_mul (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
      dsimp only [C]
      calc exp x * (√x * ((4 * exp (-x + 1 / 4) / x) * (√(π / (x / 8)) / 2)))
          = (exp x * exp (-x + 1 / 4)) * (√x * √(π / (x / 8))) * 2 / x := by ring
        _ = exp (1 / 4) * (√(2 * π) * 2) * 2 / x := by rw [hexp_cancel, hsqrt_cancel]
        _ = C / x := by dsimp [C]; ring
    nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmono (sqrt_nonneg x)) (exp_pos x).le]

/-- **Exact order derivative at `ν = 1 / 2`**: for `0 < x`,
`deriv (fun ν : ℝ ↦ besselK ν x) (1 / 2) = √(π / (2 * x)) * exp x * expIntegralE1 (2 * x)`. -/
theorem deriv_besselK_order_one_half {x : ℝ} (hx : 0 < x) :
    deriv (fun ν : ℝ ↦ besselK ν x) (1 / 2) =
      sqrt (π / (2 * x)) * exp x * expIntegralE1 (2 * x) := by
  let g : ℝ → ℝ := fun y ↦ deriv (fun ν : ℝ ↦ besselK ν y) (1 / 2)
  let u : ℝ → ℝ := fun y ↦ √y * g y
  let u₀ : ℝ → ℝ := fun y ↦ √(π / 2) * exp y * expIntegralE1 (2 * y)
  let w : ℝ → ℝ := fun y ↦ u y - u₀ y
  have hg_hasDeriv : ∀ {y : ℝ}, 0 < y → HasDerivAt g (-besselKOrderHalfPow 1 y) y := by
    intro y hy
    have hev : g =ᶠ[𝓝 y] besselKOrderHalfPow 0 := by
      filter_upwards [eventually_gt_nhds hy] with z hz
      exact besselKOrderHalf_eq_pow_zero hz
    exact (hasDerivAt_besselKOrderHalfPow 0 hy).congr_of_eventuallyEq hev
  have hg'_hasDeriv : ∀ {y : ℝ}, 0 < y → HasDerivAt (deriv g) (besselKOrderHalfPow 2 y) y := by
    intro y hy
    have hev : deriv g =ᶠ[𝓝 y] fun z ↦ -besselKOrderHalfPow 1 z := by
      filter_upwards [eventually_gt_nhds hy] with z hz
      exact (hg_hasDeriv hz).deriv
    have hd := (hasDerivAt_besselKOrderHalfPow 1 hy).neg.congr_of_eventuallyEq hev
    rwa [neg_neg, show (1 : ℕ) + 1 = 2 by norm_num] at hd
  have hu_hasDeriv : ∀ {y : ℝ}, 0 < y →
      HasDerivAt u (1 / (2 * √y) * g y + √y * deriv g y) y := by
    intro y hy
    have hsqrt : HasDerivAt sqrt (1 / (2 * √y)) y := hasDerivAt_sqrt hy.ne'
    have hd := hsqrt.mul (hg_hasDeriv hy)
    rw [(hg_hasDeriv hy).deriv]
    exact hd
  have hu'_hasDeriv : ∀ {y : ℝ}, 0 < y →
      HasDerivAt (deriv u) (u y + √(π / 2) * exp (-y) / y ^ 2) y := by
    intro y hy
    have hev : deriv u =ᶠ[𝓝 y] fun z ↦ 1 / (2 * √z) * g z + √z * deriv g z := by
      filter_upwards [eventually_gt_nhds hy] with z hz
      exact (hu_hasDeriv hz).deriv
    have hsqrt : HasDerivAt sqrt (1 / (2 * √y)) y := hasDerivAt_sqrt hy.ne'
    have hinv_sqrt : HasDerivAt (fun z : ℝ ↦ 1 / (2 * √z)) (-(1 / (4 * y * √y))) y := by
      have h2s : HasDerivAt (fun z : ℝ ↦ 2 * √z) (2 * (1 / (2 * √y))) y :=
        hsqrt.const_mul 2
      refine (h2s.inv (by positivity)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        simp [one_div]) |>.congr_deriv ?_
      have hsq : √y ^ 2 = y := sq_sqrt hy.le
      field_simp [hy.ne', (sqrt_pos.mpr hy).ne']
      rw [hsq]
      ring
    have h1 := hinv_sqrt.mul (hg_hasDeriv hy)
    have h2 := hsqrt.mul (hg'_hasDeriv hy)
    refine (h1.add h2).congr_of_eventuallyEq hev |>.congr_deriv ?_
    have hode := sq_mul_deriv_deriv_besselKOrderHalf_sub hy
    rw [besselK_one_half hy] at hode
    have hK_sqrt : √y * (√(π / (2 * y)) * exp (-y)) = √(π / 2) * exp (-y) := by
      rw [← mul_assoc, ← sqrt_mul hy.le]
      congr 2; field_simp [hy.ne']
    have hdg1 : deriv g y = -besselKOrderHalfPow 1 y := (hg_hasDeriv hy).deriv
    have hdg2 : deriv (deriv g) y = besselKOrderHalfPow 2 y := (hg'_hasDeriv hy).deriv
    rw [← hdg1, ← hdg2]
    have hfactor : -(1 / (4 * y * √y)) * g y + 1 / (2 * √y) * deriv g y +
          (1 / (2 * √y) * deriv g y + √y * deriv (deriv g) y) =
        (√y / y ^ 2) * (y ^ 2 * deriv (deriv g) y + y * deriv g y - (1 / 4) * g y) := by
      field_simp [hy.ne', (sqrt_pos.mpr hy).ne']
      rw [sq_sqrt hy.le]
      ring
    dsimp only [u]
    calc -(1 / (4 * y * √y)) * g y + 1 / (2 * √y) * deriv g y +
          (1 / (2 * √y) * deriv g y + √y * deriv (deriv g) y)
        = (√y / y ^ 2) * (y ^ 2 * deriv (deriv g) y + y * deriv g y - (1 / 4) * g y) := hfactor
      _ = (√y / y ^ 2) * (y ^ 2 * g y + √(π / (2 * y)) * exp (-y)) := by
          congr 1; linear_combination hode
      _ = √y * g y + √(π / 2) * exp (-y) / y ^ 2 := by
          rw [mul_add, ← hK_sqrt]
          field_simp [hy.ne']
  have hu₀_hasDeriv : ∀ {y : ℝ}, 0 < y →
      HasDerivAt u₀ (u₀ y - √(π / 2) * exp (-y) / y) y := by
    intro y hy
    have h2 : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 y := by
      simpa using (hasDerivAt_id' y).const_mul 2
    have hE10 : HasDerivAt (fun z : ℝ ↦ expIntegralE1 (2 * z)) (-exp (-(2 * y)) / (2 * y) * 2) y :=
      (hasDerivAt_expIntegralE1 (by positivity : 0 < 2 * y)).comp y h2
    have hE1 : HasDerivAt (fun z : ℝ ↦ expIntegralE1 (2 * z)) (-exp (-2 * y) / y) y :=
      hE10.congr_deriv (by field_simp [hy.ne'])
    have hexp : HasDerivAt (fun z : ℝ ↦ √(π / 2) * exp z) (√(π / 2) * exp y) y :=
      (hasDerivAt_exp y).const_mul _
    refine (hexp.mul hE1).congr_deriv ?_
    have hexp_id : exp y * exp (-2 * y) = exp (-y) := by
      rw [← exp_add]; congr 1; ring
    dsimp only [u₀]
    linear_combination -√(π / 2) / y * hexp_id
  have hu₀'_hasDeriv : ∀ {y : ℝ}, 0 < y →
      HasDerivAt (deriv u₀) (u₀ y + √(π / 2) * exp (-y) / y ^ 2) y := by
    intro y hy
    have hev : deriv u₀ =ᶠ[𝓝 y] fun z ↦ u₀ z - √(π / 2) * exp (-z) / z := by
      filter_upwards [eventually_gt_nhds hy] with z hz
      exact (hu₀_hasDeriv hz).deriv
    have hrem : HasDerivAt (fun z : ℝ ↦ √(π / 2) * exp (-z) / z)
        (-(√(π / 2) * exp (-y) / y) - √(π / 2) * exp (-y) / y ^ 2) y := by
      have hnum : HasDerivAt (fun z : ℝ ↦ √(π / 2) * exp (-z)) (-(√(π / 2) * exp (-y))) y :=
        ((hasDerivAt_neg y).exp.const_mul (√(π / 2))).congr_deriv (by ring)
      exact (hnum.div (hasDerivAt_id' y) hy.ne').congr_deriv (by field_simp [hy.ne'])
    refine ((hu₀_hasDeriv hy).sub hrem).congr_of_eventuallyEq hev |>.congr_deriv ?_
    ring
  have hw_ode : ∀ {y : ℝ}, 0 < y → HasDerivAt (deriv w) (w y) y := by
    intro y hy
    have hev : deriv w =ᶠ[𝓝 y] fun z ↦ deriv u z - deriv u₀ z := by
      filter_upwards [eventually_gt_nhds hy] with z hz
      exact deriv_sub (hu_hasDeriv hz).differentiableAt (hu₀_hasDeriv hz).differentiableAt
    exact ((hu'_hasDeriv hy).sub (hu₀'_hasDeriv hy)).congr_of_eventuallyEq hev |>.congr_deriv
      (by dsimp [w]; ring)
  have hw_hasDeriv : ∀ {y : ℝ}, 0 < y → DifferentiableAt ℝ w y :=
    fun hy ↦ ((hu_hasDeriv hy).sub (hu₀_hasDeriv hy)).differentiableAt
  have hB_const : ∃ C : ℝ, ∀ y : ℝ, 0 < y → exp (-y) * (deriv w y + w y) = C := by
    refine ⟨exp (-1) * (deriv w 1 + w 1), fun y hy ↦ ?_⟩
    exact (isOpen_Ioi (a := (0 : ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
      (f := fun z : ℝ ↦ exp (-z) * (deriv w z + w z))
      (fun z (hz : 0 < z) ↦
        ((hasDerivAt_neg z).exp.mul
          ((hw_ode hz).add (hw_hasDeriv hz).hasDerivAt)).differentiableAt.differentiableWithinAt)
      (fun z (hz : 0 < z) ↦
        (((hasDerivAt_neg z).exp.mul ((hw_ode hz).add (hw_hasDeriv hz).hasDerivAt)).congr_deriv
          (by simp; ring)).deriv)
      (mem_Ioi.mpr hy) (mem_Ioi.mpr one_pos)
  obtain ⟨C, hC⟩ := hB_const
  have hD_const : ∃ D : ℝ, ∀ y : ℝ, 0 < y → exp y * w y - (C / 2) * exp (2 * y) = D := by
    refine ⟨exp 1 * w 1 - (C / 2) * exp (2 * 1), fun y hy ↦ ?_⟩
    refine (isOpen_Ioi (a := (0 : ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
      (f := fun z : ℝ ↦ exp z * w z - (C / 2) * exp (2 * z))
      (fun z (hz : 0 < z) ↦ ?_) (fun z (hz : 0 < z) ↦ ?_) (mem_Ioi.mpr hy) (mem_Ioi.mpr one_pos)
    · have h1 : HasDerivAt (fun z : ℝ ↦ exp z * w z) (exp z * (deriv w z + w z)) z :=
        ((hasDerivAt_exp z).mul (hw_hasDeriv hz).hasDerivAt).congr_deriv (by ring)
      have h20 : HasDerivAt (fun z : ℝ ↦ exp (2 * z)) (exp (2 * z) * 2) z :=
        (hasDerivAt_exp (2 * z)).comp z (by simpa using (hasDerivAt_id' z).const_mul 2)
      have h2 : HasDerivAt (fun z : ℝ ↦ (C / 2) * exp (2 * z)) (C * exp (2 * z)) z :=
        (h20.const_mul (C / 2)).congr_deriv (by ring)
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · have h1 : HasDerivAt (fun z : ℝ ↦ exp z * w z) (exp z * (deriv w z + w z)) z :=
        ((hasDerivAt_exp z).mul (hw_hasDeriv hz).hasDerivAt).congr_deriv (by ring)
      have h20 : HasDerivAt (fun z : ℝ ↦ exp (2 * z)) (exp (2 * z) * 2) z :=
        (hasDerivAt_exp (2 * z)).comp z (by simpa using (hasDerivAt_id' z).const_mul 2)
      have h2 : HasDerivAt (fun z : ℝ ↦ (C / 2) * exp (2 * z)) (C * exp (2 * z)) z :=
        (h20.const_mul (C / 2)).congr_deriv (by ring)
      have hCz : deriv w z + w z = C * exp z := by
        have h := hC z hz
        calc deriv w z + w z = exp z * (exp (-z) * (deriv w z + w z)) := by
              rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
          _ = C * exp z := by rw [h]; ring
      have hd : HasDerivAt (fun z : ℝ ↦ exp z * w z - (C / 2) * exp (2 * z)) 0 z := by
        refine (h1.sub h2).congr_deriv ?_
        rw [hCz, ← mul_assoc, mul_comm (exp z) C, mul_assoc, ← exp_add,
          show z + z = 2 * z by ring, sub_self]
      exact hd.deriv
  obtain ⟨D, hD⟩ := hD_const
  have hw_lim : Tendsto (fun y : ℝ ↦ exp y * w y) atTop (𝓝 0) := by
    have hu0_lim : Tendsto (fun y : ℝ ↦ exp y * u₀ y) atTop (𝓝 0) := by
      have hle : Tendsto (fun y : ℝ ↦ √(π / 2) / (2 * y)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
      refine squeeze_zero' ?_ ?_ hle
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        exact mul_nonneg (exp_pos y).le
          (mul_nonneg (mul_nonneg (sqrt_nonneg _) (exp_pos y).le)
            (expIntegralE1_pos (by positivity)).le)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        have hE1 := expIntegralE1_le_exp_neg_div (by positivity : 0 < 2 * y)
        have hexp : exp y * (exp y * exp (-(2 * y))) = 1 := by
          rw [← exp_add, ← exp_add, show y + (y + -(2 * y)) = 0 by ring, exp_zero]
        calc exp y * u₀ y = √(π / 2) * (exp y * (exp y * expIntegralE1 (2 * y))) := by
              dsimp [u₀]; ring
          _ ≤ √(π / 2) * (exp y * (exp y * (exp (-(2 * y)) / (2 * y)))) := by gcongr
          _ = √(π / 2) / (2 * y) := by
              rw [show exp y * (exp y * (exp (-(2 * y)) / (2 * y))) =
                (exp y * (exp y * exp (-(2 * y)))) / (2 * y) by ring, hexp]; ring
    have hu_lim : Tendsto (fun y : ℝ ↦ exp y * u y) atTop (𝓝 0) := by
      simpa [u, g] using tendsto_exp_mul_sqrt_mul_besselK_order_one_half_atTop
    simpa [w, mul_sub] using hu_lim.sub hu0_lim
  have hC0 : C = 0 := by
    have he2 : Tendsto (fun y : ℝ ↦ exp (-2 * y)) atTop (𝓝 0) := by
      simpa [Function.comp_def, neg_mul] using
        tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    have h1 : Tendsto (fun y : ℝ ↦ exp (-2 * y) * (exp y * w y)) atTop (𝓝 0) := by
      simpa using he2.mul hw_lim
    have h2 : Tendsto (fun y : ℝ ↦ D * exp (-2 * y)) atTop (𝓝 0) := by
      simpa using he2.const_mul D
    have hconst : Tendsto (fun _ : ℝ ↦ C / 2) atTop (𝓝 0) := by
      have hsub : Tendsto (fun y : ℝ ↦ exp (-2 * y) * (exp y * w y) - D * exp (-2 * y)) atTop
          (𝓝 0) := by
        simpa using h1.sub h2
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hDy := hD y hy
      have he_eq : exp (-2 * y) * exp (2 * y) = 1 := by
        rw [← exp_add, show -2 * y + 2 * y = 0 by ring, exp_zero]
      calc exp (-2 * y) * (exp y * w y) - D * exp (-2 * y)
          = exp (-2 * y) * (exp y * w y - D) := by ring
        _ = exp (-2 * y) * (C / 2 * exp (2 * y)) := by rw [← hDy]; ring
        _ = C / 2 * (exp (-2 * y) * exp (2 * y)) := by ring
        _ = C / 2 := by rw [he_eq, mul_one]
    have := tendsto_nhds_unique hconst tendsto_const_nhds
    linarith
  have hD0 : D = 0 := by
    have hev : (fun y : ℝ ↦ exp y * w y) =ᶠ[atTop] fun _ ↦ D := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have h := hD y hy
      rw [hC0, zero_div, zero_mul, sub_zero] at h
      exact h
    exact tendsto_nhds_unique tendsto_const_nhds (hw_lim.congr' hev)
  have hwx : w x = 0 := by
    have h := hD x hx
    rw [hC0, hD0, zero_div, zero_mul, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (exp_pos x).ne'
  have hu_eq : √x * g x = √(π / 2) * exp x * expIntegralE1 (2 * x) := sub_eq_zero.mp hwx
  have hsqrt : √(π / 2) = √x * √(π / (2 * x)) := by
    rw [← sqrt_mul hx.le]; congr 1; field_simp [hx.ne']
  rw [hsqrt] at hu_eq
  exact mul_left_cancel₀ (sqrt_pos.mpr hx).ne' (by linarith)

/-- Exact order derivative at `ν = 1 / 2` in terms of `Real.cauchyExpIntegral` (`Ei`): for
`0 < x`, `deriv (fun ν : ℝ ↦ besselK ν x) (1 / 2) = -√(π / (2 * x)) * exp x * Ei(-2 * x)`. -/
theorem deriv_besselK_order_one_half_eq_cauchyExpIntegral {x : ℝ} (hx : 0 < x) :
    deriv (fun ν : ℝ ↦ besselK ν x) (1 / 2) =
      -sqrt (π / (2 * x)) * exp x * cauchyExpIntegral (-2 * x) := by
  rw [deriv_besselK_order_one_half hx, show -2 * x = -(2 * x) by ring,
    cauchyExpIntegral_neg_eq_neg_expIntegralE1 (by positivity : 0 < 2 * x)]
  ring

/-- Exact order derivative at `ν = -1 / 2`: for `0 < x`,
`deriv (fun ν : ℝ ↦ besselK ν x) (-1 / 2) = -√(π / (2 * x)) * exp x * expIntegralE1 (2 * x)`. -/
theorem deriv_besselK_order_neg_one_half {x : ℝ} (hx : 0 < x) :
    deriv (fun ν : ℝ ↦ besselK ν x) (-1 / 2) =
      -sqrt (π / (2 * x)) * exp x * expIntegralE1 (2 * x) := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, deriv_besselK_order_neg (1 / 2) x,
    deriv_besselK_order_one_half hx]
  ring

/-- Exact order derivative at `ν = 3 / 2`, obtained by differentiating the contiguous recurrence
`K_{ν + 1}(x) = K_{ν - 1}(x) + (2 * ν / x) * K_ν(x)` at `ν = 1 / 2`: for `0 < x`,
`∂_ν K_{3/2}(x) =`
`√(π / (2 * x)) * (exp x * (1 / x - 1) * expIntegralE1 (2 * x) + 2 / x * exp (-x))`. -/
theorem deriv_besselK_order_three_halves {x : ℝ} (hx : 0 < x) :
    deriv (fun ν : ℝ ↦ besselK ν x) (3 / 2) =
      sqrt (π / (2 * x)) * (exp x * (1 / x - 1) * expIntegralE1 (2 * x) + 2 / x * exp (-x)) := by
  have heq : (fun ν : ℝ ↦ besselK (ν + 1) x) =
      fun ν : ℝ ↦ besselK (ν - 1) x + 2 * ν / x * besselK ν x := by
    ext ν
    linear_combination besselK_add_one_sub_besselK_sub_one ν hx
  have hd_lhs : HasDerivAt (fun ν : ℝ ↦ besselK (ν + 1) x)
      (deriv (fun μ : ℝ ↦ besselK μ x) (3 / 2)) (1 / 2) := by
    have hK := (hasDerivAt_besselK_order ((1 / 2 : ℝ) + 1) hx).comp (1 / 2 : ℝ)
      ((hasDerivAt_id' (1 / 2 : ℝ)).add_const 1)
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by ring, ← deriv_besselK_order_def (3 / 2) hx] at hK
    exact hK.congr_deriv (by ring)
  have hd_sub1 : HasDerivAt (fun ν : ℝ ↦ besselK (ν - 1) x)
      (deriv (fun μ : ℝ ↦ besselK μ x) (-1 / 2)) (1 / 2) := by
    have hK := (hasDerivAt_besselK_order ((1 / 2 : ℝ) - 1) hx).comp (1 / 2 : ℝ)
      ((hasDerivAt_id' (1 / 2 : ℝ)).sub_const 1)
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by ring, ← deriv_besselK_order_def (-1 / 2) hx] at hK
    exact hK.congr_deriv (by ring)
  have hd_mul : HasDerivAt (fun ν : ℝ ↦ 2 * ν / x * besselK ν x)
      ((2 / x) * besselK (1 / 2) x + (1 / x) * deriv (fun μ : ℝ ↦ besselK μ x) (1 / 2))
      (1 / 2) := by
    have hlin : HasDerivAt (fun ν : ℝ ↦ 2 * ν / x) (2 / x) (1 / 2) :=
      (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).div_const x).congr_deriv (by ring)
    have hK := hasDerivAt_besselK_order (1 / 2) hx
    rw [← deriv_besselK_order_def (1 / 2) hx] at hK
    refine (hlin.mul hK).congr_deriv ?_
    ring
  have hd_rhs : HasDerivAt (fun ν : ℝ ↦ besselK (ν + 1) x)
      (deriv (fun μ : ℝ ↦ besselK μ x) (-1 / 2) +
        (2 / x * besselK (1 / 2) x + 1 / x * deriv (fun μ : ℝ ↦ besselK μ x) (1 / 2)))
      (1 / 2) := by
    rw [heq]
    exact hd_sub1.add hd_mul
  have hval := hd_lhs.unique hd_rhs
  rw [hval, deriv_besselK_order_neg_one_half hx, deriv_besselK_order_one_half hx,
    besselK_one_half hx]
  ring

/-! ### Half-integer Wronskian sum and order derivative at `s = 1` -/

/-- Half-integer Wronskian sum identity: for `0 < x`,
`K_{1/2}(x) (I_{-1/2}(x) + I_{3/2}(x)) + I_{1/2}(x) (K_{-1/2}(x) + K_{3/2}(x)) = 2 / x`. -/
theorem besselK_one_half_mul_besselI_add {x : ℝ} (hx : 0 < x) :
    besselK (1 / 2) x * (besselI (-1 / 2) x + besselI (3 / 2) x) +
      besselI (1 / 2) x * (besselK (-1 / 2) x + besselK (3 / 2) x) = 2 / x := by
  have h1 := besselI_mul_besselK_add_one_add (-1 / 2) hx
  have h2 := besselI_mul_besselK_add_one_add (1 / 2) hx
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at h1
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by ring] at h2
  linear_combination h1 + h2

/-- Order derivative of the half-integer Wronskian at `s = 1` (`HasDerivAt` form): for `0 < x`,
the derivative at `s = 1` of
`s ↦ K_{s - 1/2}(x) (I_{-1/2}(x) + I_{3/2}(x)) + I_{1/2}(x) (K_{s - 3/2}(x) + K_{s + 1/2}(x))`
equals `(2 / x) * (E_1(2 * x) + (1 - exp (-2 * x)) / (2 * x))`. -/
theorem hasDerivAt_besselK_wronskian_at_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun s : ℝ ↦
        besselK (s - 1 / 2) x * (besselI (-1 / 2) x + besselI (3 / 2) x) +
          besselI (1 / 2) x * (besselK (s - 3 / 2) x + besselK (s + 1 / 2) x))
      (2 / x * (expIntegralE1 (2 * x) + (1 - exp (-2 * x)) / (2 * x))) 1 := by
  have hKd1 : HasDerivAt (fun s : ℝ ↦ besselK (s - 1 / 2) x)
      (deriv (fun ν : ℝ ↦ besselK ν x) (1 / 2)) 1 := by
    have h := (hasDerivAt_besselK_order ((1 : ℝ) - 1 / 2) hx).comp 1
      ((hasDerivAt_id' (1 : ℝ)).sub_const (1 / 2))
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← deriv_besselK_order_def (1 / 2) hx] at h
    exact h.congr_deriv (by ring)
  have hKd2 : HasDerivAt (fun s : ℝ ↦ besselK (s - 3 / 2) x)
      (deriv (fun ν : ℝ ↦ besselK ν x) (-1 / 2)) 1 := by
    have h := (hasDerivAt_besselK_order ((1 : ℝ) - 3 / 2) hx).comp 1
      ((hasDerivAt_id' (1 : ℝ)).sub_const (3 / 2))
    rw [show (1 : ℝ) - 3 / 2 = -1 / 2 by ring, ← deriv_besselK_order_def (-1 / 2) hx] at h
    exact h.congr_deriv (by ring)
  have hKd3 : HasDerivAt (fun s : ℝ ↦ besselK (s + 1 / 2) x)
      (deriv (fun ν : ℝ ↦ besselK ν x) (3 / 2)) 1 := by
    have h := (hasDerivAt_besselK_order ((1 : ℝ) + 1 / 2) hx).comp 1
      ((hasDerivAt_id' (1 : ℝ)).add_const (1 / 2))
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by ring, ← deriv_besselK_order_def (3 / 2) hx] at h
    exact h.congr_deriv (by ring)
  refine ((hKd1.mul_const _).add ((hKd2.add hKd3).const_mul _)).congr_deriv ?_
  rw [deriv_besselK_order_one_half hx, deriv_besselK_order_neg_one_half hx,
    deriv_besselK_order_three_halves hx, besselI_neg_one_half hx, besselI_one_half hx,
    besselI_three_halves hx]
  have hsqrt : √(π / (2 * x)) * √(2 / (π * x)) = 1 / x := by
    rw [← sqrt_mul (by positivity), show π / (2 * x) * (2 / (π * x)) = (1 / x) ^ 2 by
      field_simp [pi_ne_zero, hx.ne'], sqrt_sq (by positivity)]
  have hcosh_sinh : (cosh x - sinh x) * exp x = 1 := by
    rw [cosh_sub_sinh, ← exp_add, neg_add_cancel, exp_zero]
  have hsinh_exp : sinh x * exp (-x) = (1 - exp (-2 * x)) / 2 := by
    rw [sinh_eq, div_mul_eq_mul_div, sub_mul, ← exp_add, ← exp_add, add_neg_cancel, exp_zero,
      show -x + -x = -2 * x by ring]
  calc √(π / (2 * x)) * exp x * expIntegralE1 (2 * x) *
        (√(2 / (π * x)) * cosh x + √(2 / (π * x)) * (cosh x - sinh x / x)) +
        √(2 / (π * x)) * sinh x *
          (-√(π / (2 * x)) * exp x * expIntegralE1 (2 * x) +
            √(π / (2 * x)) * (exp x * (1 / x - 1) * expIntegralE1 (2 * x) + 2 / x * exp (-x)))
      = (√(π / (2 * x)) * √(2 / (π * x))) *
          (2 * ((cosh x - sinh x) * exp x) * expIntegralE1 (2 * x) +
            2 / x * (sinh x * exp (-x))) := by ring
    _ = (1 / x) * (2 * 1 * expIntegralE1 (2 * x) + 2 / x * ((1 - exp (-2 * x)) / 2)) := by
          rw [hsqrt, hcosh_sinh, hsinh_exp]
    _ = 2 / x * (expIntegralE1 (2 * x) + (1 - exp (-2 * x)) / (2 * x)) := by ring

/-- Scaled order derivative of the half-integer Wronskian at `s = 1`: for `0 < x`,
`x / 2 * deriv (fun s : ℝ ↦ K_{s - 1/2}(x) (I_{-1/2}(x) + I_{3/2}(x)) +`
`I_{1/2}(x) (K_{s - 3/2}(x) + K_{s + 1/2}(x))) 1 = E_1(2 * x) + (1 - exp (-2 * x)) / (2 * x)`. -/
theorem deriv_besselK_wronskian_at_one {x : ℝ} (hx : 0 < x) :
    x / 2 * deriv (fun s : ℝ ↦
        besselK (s - 1 / 2) x * (besselI (-1 / 2) x + besselI (3 / 2) x) +
          besselI (1 / 2) x * (besselK (s - 3 / 2) x + besselK (s + 1 / 2) x)) 1 =
      expIntegralE1 (2 * x) + (1 - exp (-2 * x)) / (2 * x) := by
  rw [(hasDerivAt_besselK_wronskian_at_one hx).deriv]
  field_simp [hx.ne']

/-- Large-argument vanishing of the scaled half-integer Wronskian order derivative at `s = 1` as
`x → +∞`. -/
theorem tendsto_besselK_wronskian_deriv_atTop :
    Tendsto (fun x : ℝ ↦
      x / 2 * deriv (fun s : ℝ ↦
        besselK (s - 1 / 2) x * (besselI (-1 / 2) x + besselI (3 / 2) x) +
          besselI (1 / 2) x * (besselK (s - 3 / 2) x + besselK (s + 1 / 2) x)) 1)
      atTop (𝓝 0) := by
  have hE1 : Tendsto (fun x : ℝ ↦ expIntegralE1 (2 * x)) atTop (𝓝 0) := by
    have hbd : Tendsto (fun x : ℝ ↦ 1 / (2 * x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
    refine squeeze_zero' ?_ ?_ hbd
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact (expIntegralE1_pos (by positivity)).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      calc expIntegralE1 (2 * x) ≤ exp (-(2 * x)) / (2 * x) :=
            expIntegralE1_le_exp_neg_div (by positivity)
        _ ≤ 1 / (2 * x) :=
            div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by linarith)) (by positivity)
  have hrat : Tendsto (fun x : ℝ ↦ (1 - exp (-2 * x)) / (2 * x)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun x : ℝ ↦ 1 - exp (-2 * x)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun x : ℝ ↦ exp (-2 * x)) atTop (𝓝 0) := by
        simpa [Function.comp_def, neg_mul] using
          tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
      simpa using tendsto_const_nhds.sub h0
    simpa using hexp.div_atTop (tendsto_id.const_mul_atTop two_pos)
  refine (by simpa using hE1.add hrat :
    Tendsto (fun x : ℝ ↦ expIntegralE1 (2 * x) + (1 - exp (-2 * x)) / (2 * x))
      atTop (𝓝 0)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (deriv_besselK_wronskian_at_one hx).symm

end Real

end
