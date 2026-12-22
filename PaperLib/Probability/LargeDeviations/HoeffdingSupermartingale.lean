module

public import PaperLib.Probability.LargeDeviations.SequentialDeviation
public import PaperLib.Statistics.Sequential.Ville

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Fan–Grama–Liu Hoeffding-Type Inequality for Supermartingales

This module formalizes the Hoeffding-type maximal tail inequality of Fan, Grama, and Liu (2012,
*Stoch. Process. Appl.* **122**(10), 3545–3559) for discrete-time supermartingale difference
sequences with a one-sided increment ceiling and bounded predictable quadratic variation:

1. **Fan–Grama–Liu Hoeffding factor**: `ProbabilityTheory.fanGramaLiuHoeffdingBound t x v` defining
   `((v ^ 2 / (x + v ^ 2)) ^ (x + v ^ 2) * (t / (t - x)) ^ (t - x)) ^ (t / (t + v ^ 2))` (agreeing
   with `(+\infty) ^ 0 = 1` at `x = t` and `0 ^ 0 = 1` at `x = v = 0`).
2. **Analytic convexity and comparison**:
   - Pointwise quadratic majorant for `exp (lam * y)` on `y ≤ 1`,
   - Concavity of `u ↦ log ((exp (-lam * u) + u * exp lam) / (1 + u))` on `[0, ∞)`,
   - Optimal tilt evaluation and comparison
     `fanGramaLiuHoeffdingBound t x v ≤ exp (-x ^ 2 / (2 * (v ^ 2 + x / 3)))` for `0 ≤ x ≤ t`
     (`1 ≤ t`, `0 ≤ v`).
3. **Maximal supermartingale inequality**: for a supermartingale difference sequence `(ξ_k)_{k < t}`
   satisfying `ξ_k ≤ 1` a.s. and `∑_{k < t} P[ξ_k ^ 2 | ℱ_k] ≤ v ^ 2` a.s.,
   `P.real {ω | ∃ k ≤ t, x ≤ ∑ j < k, ξ_j ω} ≤ fanGramaLiuHoeffdingBound t x v`.
4. **Nontrivial witness**: on `Bool` showing strict improvement of `fanGramaLiuHoeffdingBound` over
   the Bennett/Bernstein exponential bound.

## Main declarations

* `ProbabilityTheory.fanGramaLiuHoeffdingBound`, `ProbabilityTheory.fanGramaLiuHoeffdingBound_def`,
  `ProbabilityTheory.fanGramaLiuHoeffdingBound_zero_x`,
  `ProbabilityTheory.fanGramaLiuHoeffdingBound_self_t`,
  `ProbabilityTheory.fanGramaLiuHoeffdingBound_nonneg`,
  `ProbabilityTheory.fanGramaLiuHoeffdingBound_le_exp_bernstein`.
* `ProbabilityTheory.measureReal_exists_sum_ge_le_fanGramaLiuHoeffdingBound`,
  `ProbabilityTheory.measureReal_exists_sum_ge_le_exp_bernstein`.
* `ProbabilityTheory.exists_nontrivial_fanGramaLiuHoeffding_witness`.

## References

* Patrick Forré, *Type-II Error Bounds for Test Supermartingales from Lower-Tail Hypotheses*,
  arXiv:2609.27766 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Fan–Grama–Liu Hoeffding factor and analytic comparisons -/

section AnalyticFGL

/-- The Fan–Grama–Liu Hoeffding factor
`H_t(x, v) = ((v ^ 2 / (x + v ^ 2)) ^ (x + v ^ 2) * (t / (t - x)) ^ (t - x)) ^ (t / (t + v ^ 2))`
for horizon `t : ℝ`, threshold `x : ℝ`, and root-variance parameter `v : ℝ` (using `Real.rpow`,
which evaluates `((t / 0) ^ 0) = 1` at `x = t` and `(0 / 0) ^ 0 = 1` at `x = v = 0`). -/
noncomputable def fanGramaLiuHoeffdingBound (t x v : ℝ) : ℝ :=
  ((v ^ 2 / (x + v ^ 2)) ^ (x + v ^ 2) * (t / (t - x)) ^ (t - x)) ^ (t / (t + v ^ 2))

/-- Definitional unfolding of `ProbabilityTheory.fanGramaLiuHoeffdingBound`. -/
theorem fanGramaLiuHoeffdingBound_def (t x v : ℝ) :
    fanGramaLiuHoeffdingBound t x v =
      ((v ^ 2 / (x + v ^ 2)) ^ (x + v ^ 2) * (t / (t - x)) ^ (t - x)) ^ (t / (t + v ^ 2)) :=
  rfl

/-- At `x = 0`, `fanGramaLiuHoeffdingBound t 0 v = 1` for every `0 < t`. -/
@[simp, grind =]
theorem fanGramaLiuHoeffdingBound_zero_x {t : ℝ} (ht : 0 < t) (v : ℝ) :
    fanGramaLiuHoeffdingBound t 0 v = 1 := by
  rw [fanGramaLiuHoeffdingBound_def, zero_add, sub_zero, div_self ht.ne', Real.one_rpow, mul_one]
  by_cases hv : v = 0
  · subst hv; simp
  · rw [div_self (pow_ne_zero 2 hv), Real.one_rpow, Real.one_rpow]

/-- At `x = t`, `fanGramaLiuHoeffdingBound t t v = (v ^ 2 / (t + v ^ 2)) ^ t` for `0 < t`. -/
theorem fanGramaLiuHoeffdingBound_self_t {t v : ℝ} (ht : 0 < t) :
    fanGramaLiuHoeffdingBound t t v = (v ^ 2 / (t + v ^ 2)) ^ t := by
  have htv : 0 < t + v ^ 2 := by positivity
  rw [fanGramaLiuHoeffdingBound_def, sub_self, Real.rpow_zero, mul_one,
    ← Real.rpow_mul (div_nonneg (sq_nonneg v) htv.le),
    mul_comm (t + v ^ 2) _, div_mul_cancel₀ t htv.ne']

/-- Nonnegativity of `fanGramaLiuHoeffdingBound t x v` for `0 ≤ x ≤ t` and `0 < t`. -/
theorem fanGramaLiuHoeffdingBound_nonneg {t x v : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x) (hxt : x ≤ t) :
    0 ≤ fanGramaLiuHoeffdingBound t x v := by
  rw [fanGramaLiuHoeffdingBound_def]
  refine Real.rpow_nonneg (mul_nonneg ?_ ?_) _
  · exact Real.rpow_nonneg (div_nonneg (sq_nonneg v) (by positivity)) _
  · exact Real.rpow_nonneg (div_nonneg ht.le (sub_nonneg.mpr hxt)) _

/-- Two-point moment-generating factor `h_λ(u) = (exp (-λ * u) + u * exp λ) / (1 + u)` of the
centered two-point random variable on `{-u, 1}` with variance `u ≥ 0`. -/
private noncomputable def fglMomentFactor (lam u : ℝ) : ℝ :=
  (Real.exp (-lam * u) + u * Real.exp lam) / (1 + u)

private lemma fglMomentFactor_pos {lam u : ℝ} (hu : 0 ≤ u) : 0 < fglMomentFactor lam u := by
  rw [fglMomentFactor]
  have hnum : 0 < Real.exp (-lam * u) + u * Real.exp lam :=
    add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg hu (Real.exp_pos _).le)
  exact div_pos hnum (by linarith)

private lemma one_le_fglMomentFactor {lam u : ℝ} (hu : 0 ≤ u) : 1 ≤ fglMomentFactor lam u := by
  rw [fglMomentFactor, one_le_div (by linarith)]
  have h1 := Real.add_one_le_exp (-lam * u)
  have h2 := Real.add_one_le_exp lam
  nlinarith

/-- Pointwise quadratic majorant behind Fan–Grama–Liu's supermartingale: for `0 ≤ lam`, `0 ≤ u`, and
`y ≤ 1`,
`exp (lam * y) ≤ exp (-lam * u) + lam * exp (-lam * u) * (y + u) + a * (y + u) ^ 2`, where
`a = (exp lam - exp (-lam * u) - lam * (1 + u) * exp (-lam * u)) / (1 + u) ^ 2 ≥ 0`. -/
private lemma exp_le_fgl_quadratic {lam u y : ℝ} (hlam : 0 ≤ lam) (hu : 0 ≤ u) (hy : y ≤ 1) :
    let a := (Real.exp lam - Real.exp (-lam * u) - lam * (1 + u) * Real.exp (-lam * u)) /
      (1 + u) ^ 2
    0 ≤ a ∧ Real.exp (lam * y) ≤
      Real.exp (-lam * u) + lam * Real.exp (-lam * u) * (y + u) + a * (y + u) ^ 2 := by
  intro a
  have h1u : 0 < 1 + u := by linarith
  have ha_eq : a = Real.exp (-lam * u) * lam ^ 2 * bennettQuot (lam * (1 + u)) := by
    by_cases hl0 : lam = 0
    · subst hl0; dsimp [a]; simp
    · have hlu0 : lam * (1 + u) ≠ 0 := mul_ne_zero hl0 h1u.ne'
      rw [bennettQuot_of_ne_zero hlu0, bennettPhi_def]
      dsimp [a]
      have hexp_split : Real.exp lam = Real.exp (-lam * u) * Real.exp (lam * (1 + u)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      field_simp [h1u.ne', hl0]
  have ha_nn : 0 ≤ a := by
    rw [ha_eq]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg lam)) (bennettQuot_pos _).le
  refine ⟨ha_nn, ?_⟩
  have hrhs_eq :
      Real.exp (-lam * u) + lam * Real.exp (-lam * u) * (y + u) + a * (y + u) ^ 2 =
        Real.exp (-lam * u) * (1 + lam * (y + u) +
          (lam * (y + u)) ^ 2 * bennettQuot (lam * (1 + u))) := by
    rw [ha_eq]; ring
  rw [hrhs_eq]
  have hlhs_eq : Real.exp (lam * y) = Real.exp (-lam * u) * Real.exp (lam * (y + u)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hlhs_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hrem : Real.exp (lam * (y + u)) =
      1 + lam * (y + u) + (lam * (y + u)) ^ 2 * bennettQuot (lam * (y + u)) := by
    by_cases hz : lam * (y + u) = 0
    · rw [hz, Real.exp_zero]; ring
    · rw [bennettQuot_of_ne_zero hz, bennettPhi_def]
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 hz)]
      ring
  rw [hrem]
  have hmono : bennettQuot (lam * (y + u)) ≤ bennettQuot (lam * (1 + u)) :=
    bennettQuot_mul_le hlam (by linarith)
  linarith [mul_le_mul_of_nonneg_left hmono (sq_nonneg (lam * (y + u)))]

/-- Auxiliary exponential inequality `(1 + 2u) e^z - e^{-z} - 2u ≥ (2 + 2u) z + u z^2` for
`u ≥ 0` and `z ≥ 0`, powering concavity of `u ↦ log (fglMomentFactor lam u)`. -/
private lemma fgl_concave_aux {u z : ℝ} (hu : 0 ≤ u) (hz : 0 ≤ z) :
    (2 + 2 * u) * z + u * z ^ 2 ≤ (1 + 2 * u) * Real.exp z - Real.exp (-z) - 2 * u := by
  have hexp_pos : 1 + z + z ^ 2 / 2 ≤ Real.exp z := Real.quadratic_le_exp_of_nonneg hz
  have hexp_neg : Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
    have h0 := Real.exp_le_one_add_add_sq_div_two_of_nonpos (neg_nonpos.mpr hz)
    linarith [show 1 + -z + (-z) ^ 2 / 2 = 1 - z + z ^ 2 / 2 by ring]
  nlinarith

/-- For every `lam ≥ 0`, `u ↦ log (fglMomentFactor lam u)` is concave on `[0, ∞)`. -/
private lemma concaveOn_log_fglMomentFactor {lam : ℝ} (hlam : 0 ≤ lam) :
    ConcaveOn ℝ (Set.Ici 0) (fun u ↦ Real.log (fglMomentFactor lam u)) := by
  let F : ℝ → ℝ := fun u ↦ Real.log (fglMomentFactor lam u)
  let N : ℝ → ℝ := fun u ↦ Real.exp (-lam * u) + u * Real.exp lam
  let N' : ℝ → ℝ := fun u ↦ -lam * Real.exp (-lam * u) + Real.exp lam
  let F' : ℝ → ℝ := fun u ↦ N' u / N u - 1 / (1 + u)
  have hN_pos : ∀ u : ℝ, 0 ≤ u → 0 < N u := fun u hu ↦
    add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg hu (Real.exp_pos _).le)
  have hN_deriv : ∀ u : ℝ, HasDerivAt N (N' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam * Real.exp (-lam * u)) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-lam)).exp
    have h2 : HasDerivAt (fun t : ℝ ↦ t * Real.exp lam) (Real.exp lam) u := by
      simpa using (hasDerivAt_id u).mul_const (Real.exp lam)
    exact h1.add h2
  have hF_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivAt F (F' u) u := fun u hu ↦ by
    have h1u : 0 < 1 + u := by linarith
    have hF_eq : ∀ᶠ t in 𝓝 u, F t = Real.log (N t) - Real.log (1 + t) := by
      have hN_cont : Continuous N :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
          (continuous_id.mul continuous_const)
      have hopen : IsOpen {t : ℝ | -1 < t ∧ 0 < N t} :=
        (isOpen_lt continuous_const continuous_id).inter (isOpen_lt continuous_const hN_cont)
      filter_upwards [hopen.mem_nhds ⟨by linarith, hN_pos u hu⟩] with t ht
      dsimp [F, fglMomentFactor, N]
      exact Real.log_div ht.2.ne' (by linarith [ht.1])
    have hlogN : HasDerivAt (fun t : ℝ ↦ Real.log (N t)) (N' u / N u) u := by
      simpa [div_eq_mul_inv, mul_comm] using (hN_deriv u).log (hN_pos u hu).ne'
    have hlog1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log h1u.ne'
    exact (hlogN.sub hlog1).congr_of_eventuallyEq hF_eq
  have hN'_deriv : ∀ u : ℝ, HasDerivAt N' (lam ^ 2 * Real.exp (-lam * u)) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -lam * Real.exp (-lam * t))
        ((-lam) * (-lam * Real.exp (-lam * u))) u := by
      have he : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam * Real.exp (-lam * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-lam)).exp
      exact he.const_mul (-lam)
    convert h1.add (hasDerivAt_const u (Real.exp lam)) using 1
    ring
  have hF'_deriv : ∀ u : ℝ, 0 ≤ u →
      HasDerivAt F' ((lam ^ 2 * Real.exp (-lam * u) * N u - (N' u) ^ 2) / (N u) ^ 2 +
        1 / (1 + u) ^ 2) u := fun u hu ↦ by
    have h1u : (1 + u : ℝ) ≠ 0 := by linarith
    have hquot : HasDerivAt (fun t : ℝ ↦ N' t / N t)
        ((lam ^ 2 * Real.exp (-lam * u) * N u - N' u * N' u) / (N u) ^ 2) u :=
      (hN'_deriv u).div (hN_deriv u) (hN_pos u hu).ne'
    have hinv : HasDerivAt (fun t : ℝ ↦ 1 / (1 + t)) (-1 / (1 + u) ^ 2) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := by
        simpa using (hasDerivAt_id u).const_add 1
      convert (hasDerivAt_const u (1 : ℝ)).div h1 h1u using 1
      ring
    convert hquot.sub hinv using 1
    ring
  have hF'_anti : AntitoneOn F' (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u hu ↦ (hF'_deriv u hu).continuousAt.continuousWithinAt)
      (by rw [interior_Ici]; exact fun u hu ↦
        (hF'_deriv u hu.le).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro u (hu : 0 < u)
    rw [(hF'_deriv u hu.le).deriv]
    have hNu : 0 < N u := hN_pos u hu.le
    have h1u : 0 < 1 + u := by linarith
    rw [div_add_div _ _ (pow_ne_zero 2 hNu.ne') (pow_ne_zero 2 h1u.ne')]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    let z : ℝ := lam * (1 + u)
    have hz : 0 ≤ z := mul_nonneg hlam h1u.le
    have haux := fgl_concave_aux hu.le hz
    have hident :
        (lam ^ 2 * Real.exp (-lam * u) * N u - (N' u) ^ 2) * (1 + u) ^ 2 + N u ^ 2 * 1 =
          Real.exp (lam - lam * u) *
            ((2 + 2 * u) * z + u * z ^ 2 -
              ((1 + 2 * u) * Real.exp z - Real.exp (-z) - 2 * u)) := by
      dsimp [N, N', z]
      have he1 : Real.exp (lam - lam * u) * Real.exp (lam * (1 + u)) = Real.exp (2 * lam) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (lam - lam * u) * Real.exp (-(lam * (1 + u))) =
          Real.exp (-2 * lam * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have he3 : (Real.exp (-lam * u)) ^ 2 = Real.exp (-2 * lam * u) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he4 : (Real.exp lam) ^ 2 = Real.exp (2 * lam) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have he5 : Real.exp (-lam * u) * Real.exp lam = Real.exp (lam - lam * u) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        (lam ^ 2 * Real.exp (-lam * u) * (Real.exp (-lam * u) + u * Real.exp lam) -
            (-lam * Real.exp (-lam * u) + Real.exp lam) ^ 2) * (1 + u) ^ 2 +
            (Real.exp (-lam * u) + u * Real.exp lam) ^ 2 * 1
          = (1 + u) ^ 2 * (lam ^ 2 * u * (Real.exp (-lam * u) * Real.exp lam) +
              2 * lam * (Real.exp (-lam * u) * Real.exp lam) - (Real.exp lam) ^ 2) +
              ((Real.exp (-lam * u)) ^ 2 + 2 * u * (Real.exp (-lam * u) * Real.exp lam) +
                u ^ 2 * (Real.exp lam) ^ 2) := by ring
        _ = (1 + u) ^ 2 * (lam ^ 2 * u * Real.exp (lam - lam * u) +
              2 * lam * Real.exp (lam - lam * u) - Real.exp (2 * lam)) +
              (Real.exp (-2 * lam * u) + 2 * u * Real.exp (lam - lam * u) +
                u ^ 2 * Real.exp (2 * lam)) := by
            rw [he3, he4, he5]
        _ = Real.exp (lam - lam * u) * ((2 + 2 * u) * (lam * (1 + u)) +
              u * (lam * (1 + u)) ^ 2) -
              (1 + 2 * u) * Real.exp (2 * lam) + Real.exp (-2 * lam * u) +
              2 * u * Real.exp (lam - lam * u) := by ring
        _ = Real.exp (lam - lam * u) * ((2 + 2 * u) * (lam * (1 + u)) +
              u * (lam * (1 + u)) ^ 2) -
              (1 + 2 * u) * (Real.exp (lam - lam * u) * Real.exp (lam * (1 + u))) +
              (Real.exp (lam - lam * u) * Real.exp (-(lam * (1 + u)))) +
              2 * u * Real.exp (lam - lam * u) := by
            rw [he1, he2]
        _ = Real.exp (lam - lam * u) *
              ((2 + 2 * u) * (lam * (1 + u)) + u * (lam * (1 + u)) ^ 2 -
                ((1 + 2 * u) * Real.exp (lam * (1 + u)) -
                  Real.exp (-(lam * (1 + u))) - 2 * u)) := by ring
    rw [hident]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  exact AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    (fun u hu ↦ (hF_deriv u hu).continuousAt.continuousWithinAt)
    (by rw [interior_Ici]; exact fun u hu ↦
      (hF_deriv u hu.le).differentiableAt.differentiableWithinAt)
    (by
      rw [interior_Ici]
      intro x (hx : 0 < x) y (hy : 0 < y) hxy
      rw [(hF_deriv x hx.le).deriv, (hF_deriv y hy.le).deriv]
      exact hF'_anti hx.le hy.le hxy)

/-- Pointwise bound `fglMomentFactor lam u ≤ exp (u * bennettPhi lam)` for all `lam ≥ 0` and
`u ≥ 0`. -/
private lemma fglMomentFactor_le_exp_bennettPhi {lam u : ℝ} (hlam : 0 ≤ lam) (hu : 0 ≤ u) :
    fglMomentFactor lam u ≤ Real.exp (u * bennettPhi lam) := by
  have h1u : 0 < 1 + u := by linarith
  have hm := exp_mul_le_one_add_mul_add_bennettPhi zero_lt_one hlam (by linarith : -u ≤ 1)
  have hp := exp_mul_le_one_add_mul_add_bennettPhi zero_lt_one hlam (le_rfl : (1 : ℝ) ≤ 1)
  simp only [mul_one, one_pow, div_one] at hm hp
  have hlin : fglMomentFactor lam u ≤ 1 + u * bennettPhi lam := by
    rw [fglMomentFactor, div_le_iff₀ h1u]
    have hmul := mul_le_mul_of_nonneg_left hp hu
    have hnum : Real.exp (-lam * u) + u * Real.exp lam ≤
        (1 - lam * u + bennettPhi lam * u ^ 2) +
          u * (1 + lam + bennettPhi lam) := by
      have hm' : Real.exp (-lam * u) ≤ 1 - lam * u + bennettPhi lam * u ^ 2 := by
        convert hm using 2 <;> ring
      linarith
    have halg : (1 - lam * u + bennettPhi lam * u ^ 2) + u * (1 + lam + bennettPhi lam) =
        (1 + u * bennettPhi lam) * (1 + u) := by ring
    exact hnum.trans_eq halg
  exact hlin.trans (by linarith [Real.add_one_le_exp (u * bennettPhi lam)])

/-- Exact evaluation of the Fan–Grama–Liu Hoeffding factor at optimal tilt `lam`: for `0 < t`,
`0 ≤ x < t`, and `0 < v`, letting `u = v ^ 2 / t` and
`lam = (t / (t + v ^ 2)) * log (t * (x + v ^ 2) / (v ^ 2 * (t - x)))`,
`0 ≤ lam` and `exp (-lam * x) * (fglMomentFactor lam u) ^ t = fanGramaLiuHoeffdingBound t x v`. -/
private lemma fgl_optimal_tilt_eq {t x v : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x) (hxt : x < t)
    (hv : 0 < v) :
    let u : ℝ := v ^ 2 / t
    let lam : ℝ := (t / (t + v ^ 2)) * Real.log (t * (x + v ^ 2) / (v ^ 2 * (t - x)))
    0 ≤ lam ∧
      Real.exp (-lam * x) * fglMomentFactor lam u ^ t = fanGramaLiuHoeffdingBound t x v := by
  intro u lam
  have htx : 0 < t - x := sub_pos.mpr hxt
  have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv
  have hxv : 0 < x + v ^ 2 := add_pos_of_nonneg_of_pos hx0 hv2
  have htv : 0 < t + v ^ 2 := add_pos ht hv2
  have harg_ge : 1 ≤ t * (x + v ^ 2) / (v ^ 2 * (t - x)) := by
    rw [one_le_div (mul_pos hv2 htx)]
    nlinarith
  have hlam : 0 ≤ lam := mul_nonneg (div_nonneg ht.le htv.le) (Real.log_nonneg harg_ge)
  refine ⟨hlam, ?_⟩
  have h1u : 1 + u = (t + v ^ 2) / t := by dsimp [u]; field_simp [ht.ne']
  have hlam_mul : lam * (1 + u) = Real.log (t * (x + v ^ 2) / (v ^ 2 * (t - x))) := by
    dsimp [lam]; rw [h1u]; field_simp [ht.ne', htv.ne']
  have hexp_mul : Real.exp (lam * (1 + u)) = t * (x + v ^ 2) / (v ^ 2 * (t - x)) := by
    rw [hlam_mul, Real.exp_log (div_pos (mul_pos ht hxv) (mul_pos hv2 htx))]
  have hfac_eq : fglMomentFactor lam u = Real.exp (-lam * u) * (t / (t - x)) := by
    dsimp [fglMomentFactor]
    have hexp_lam : Real.exp lam = Real.exp (-lam * u) * Real.exp (lam * (1 + u)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_lam, hexp_mul, h1u]
    dsimp [u]
    field_simp [ht.ne', htx.ne', hv2.ne', htv.ne']
    ring
  have hfgl_pos : 0 < fglMomentFactor lam u := fglMomentFactor_pos (div_nonneg hv2.le ht.le)
  have hrhs_pos : 0 < fanGramaLiuHoeffdingBound t x v := by
    rw [fanGramaLiuHoeffdingBound_def]
    exact Real.rpow_pos_of_pos (mul_pos
      (Real.rpow_pos_of_pos (div_pos hv2 hxv) _)
      (Real.rpow_pos_of_pos (div_pos ht htx) _)) _
  refine Real.log_injOn_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hfgl_pos _))
    hrhs_pos ?_
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hfgl_pos _).ne', Real.log_exp,
    Real.log_rpow hfgl_pos, hfac_eq,
    Real.log_mul (Real.exp_pos _).ne' (div_pos ht htx).ne', Real.log_exp]
  rw [fanGramaLiuHoeffdingBound_def, Real.log_rpow (mul_pos
      (Real.rpow_pos_of_pos (div_pos hv2 hxv) _)
      (Real.rpow_pos_of_pos (div_pos ht htx) _)),
    Real.log_mul (Real.rpow_pos_of_pos (div_pos hv2 hxv) _).ne'
      (Real.rpow_pos_of_pos (div_pos ht htx) _).ne',
    Real.log_rpow (div_pos hv2 hxv), Real.log_rpow (div_pos ht htx)]
  have hlog_inv : Real.log (t * (x + v ^ 2) / (v ^ 2 * (t - x))) =
      Real.log (t / (t - x)) - Real.log (v ^ 2 / (x + v ^ 2)) := by
    rw [Real.log_div (mul_pos ht hxv).ne' (mul_pos hv2 htx).ne',
      Real.log_mul ht.ne' hxv.ne', Real.log_mul hv2.ne' htx.ne',
      Real.log_div ht.ne' htx.ne', Real.log_div hv2.ne' hxv.ne']
    ring
  have hux : lam * x + t * (lam * u) = lam * (x + v ^ 2) := by
    dsimp [u]; field_simp [ht.ne']
  calc
    -lam * x + t * (-lam * u + Real.log (t / (t - x)))
      = -(lam * x + t * (lam * u)) + t * Real.log (t / (t - x)) := by ring
    _ = -((t / (t + v ^ 2)) * Real.log (t * (x + v ^ 2) / (v ^ 2 * (t - x))) * (x + v ^ 2)) +
          t * Real.log (t / (t - x)) := by rw [hux]
    _ = (t / (t + v ^ 2)) * ((x + v ^ 2) * Real.log (v ^ 2 / (x + v ^ 2)) +
          (t - x) * Real.log (t / (t - x))) := by
        rw [hlog_inv]
        field_simp [htv.ne']
        ring

/-- Boundary limit `fanGramaLiuHoeffdingBound t (t - t / (n + 2)) v → (v^2 / (t + v^2))^t` for
`0 < t` and `0 < v`. -/
private lemma tendsto_fanGramaLiuHoeffdingBound_sub {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    Tendsto (fun n : ℕ ↦ fanGramaLiuHoeffdingBound t (t - t / ((n : ℝ) + 2)) v)
      atTop (𝓝 ((v ^ 2 / (t + v ^ 2)) ^ t)) := by
  have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv
  have htv : 0 < t + v ^ 2 := by positivity
  have hseq : Tendsto (fun n : ℕ ↦ t - t / ((n : ℝ) + 2)) atTop (𝓝 t) := by
    have h0 : Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  have h_pow1 : Tendsto (fun n : ℕ ↦
      (v ^ 2 / ((t - t / ((n : ℝ) + 2)) + v ^ 2)) ^ ((t - t / ((n : ℝ) + 2)) + v ^ 2))
      atTop (𝓝 ((v ^ 2 / (t + v ^ 2)) ^ (t + v ^ 2))) :=
    Tendsto.rpow
      (tendsto_const_nhds.div (hseq.add tendsto_const_nhds) htv.ne')
      (hseq.add tendsto_const_nhds) (Or.inl (div_pos hv2 htv).ne')
  have h_pow2 : Tendsto (fun n : ℕ ↦
      (t / (t - (t - t / ((n : ℝ) + 2)))) ^ (t - (t - t / ((n : ℝ) + 2))))
      atTop (𝓝 1) := by
    have h_eq : (fun n : ℕ ↦
        (t / (t - (t - t / ((n : ℝ) + 2)))) ^ (t - (t - t / ((n : ℝ) + 2)))) =
        fun n : ℕ ↦ Real.exp (Real.log ((n : ℝ) + 2) * (t / ((n : ℝ) + 2))) := by
      ext n
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hsub : t - (t - t / ((n : ℝ) + 2)) = t / ((n : ℝ) + 2) := by ring
      have hdiv : t / (t / ((n : ℝ) + 2)) = (n : ℝ) + 2 := by field_simp [ht.ne', hn2.ne']
      rw [hsub, hdiv, Real.rpow_def_of_pos hn2]
    rw [h_eq, ← Real.exp_zero]
    refine Real.continuous_exp.continuousAt.tendsto.comp ?_
    have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h_nat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h_lo := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      exact (h_lo.comp h_nat).congr fun n ↦ by simp [Function.comp_apply]
    simpa [div_eq_mul_inv, mul_comm, mul_assoc] using (hlog.const_mul t)
  have hprod := (h_pow1.mul h_pow2).rpow (tendsto_const_nhds (x := t / (t + v ^ 2))) (Or.inl (by
    rw [mul_one]; exact (Real.rpow_pos_of_pos (div_pos hv2 htv) _).ne'))
  have hrhs : ((v ^ 2 / (t + v ^ 2)) ^ (t + v ^ 2) * 1) ^ (t / (t + v ^ 2)) =
      (v ^ 2 / (t + v ^ 2)) ^ t := by
    rw [mul_one, ← Real.rpow_mul (div_nonneg hv2.le htv.le),
      mul_comm (t + v ^ 2) _, div_mul_cancel₀ t htv.ne']
  rw [hrhs] at hprod
  refine hprod.congr fun n ↦ ?_
  rw [fanGramaLiuHoeffdingBound_def]

/-- For `0 < t`, `0 ≤ x < t`, `0 < v`, and any `lam : ℝ`, the Fan–Grama–Liu bound is at most
`exp (-lam * x) * fglMomentFactor lam (v ^ 2 / t) ^ t`. -/
private lemma fanGramaLiuHoeffdingBound_le_tilt {t x v : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x)
    (hxt : x < t) (hv : 0 < v) (lam : ℝ) :
    fanGramaLiuHoeffdingBound t x v ≤
      Real.exp (-lam * x) * fglMomentFactor lam (v ^ 2 / t) ^ t := by
  have htx : 0 < t - x := sub_pos.mpr hxt
  have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv
  have hxv : 0 < x + v ^ 2 := add_pos_of_nonneg_of_pos hx0 hv2
  have htv : 0 < t + v ^ 2 := add_pos ht hv2
  let u : ℝ := v ^ 2 / t
  have hu_nn : 0 ≤ u := div_nonneg hv2.le ht.le
  let M : ℝ := fglMomentFactor lam u
  have hM_pos : 0 < M := fglMomentFactor_pos hu_nn
  let p1 : ℝ := t / (t + v ^ 2)
  let p2 : ℝ := v ^ 2 / (t + v ^ 2)
  let q1 : ℝ := (t - x) / (t + v ^ 2)
  let q2 : ℝ := (x + v ^ 2) / (t + v ^ 2)
  have hp1_pos : 0 < p1 := div_pos ht htv
  have hp2_pos : 0 < p2 := div_pos hv2 htv
  have hq1_pos : 0 < q1 := div_pos htx htv
  have hq2_pos : 0 < q2 := div_pos hxv htv
  have hq_sum : q1 + q2 = 1 := by
    dsimp [q1, q2]
    field_simp [htv.ne']
    ring
  have hM_split : p1 * Real.exp (-lam * u) + p2 * Real.exp lam = M := by
    dsimp [M, fglMomentFactor, p1, p2, u]
    field_simp [ht.ne', htv.ne']
  let z1 : ℝ := p1 * Real.exp (-lam * u) / (M * q1)
  let z2 : ℝ := p2 * Real.exp lam / (M * q2)
  have hz1_pos : 0 < z1 := div_pos (mul_pos hp1_pos (Real.exp_pos _)) (mul_pos hM_pos hq1_pos)
  have hz2_pos : 0 < z2 := div_pos (mul_pos hp2_pos (Real.exp_pos _)) (mul_pos hM_pos hq2_pos)
  have hqz_sum : q1 * z1 + q2 * z2 = 1 := by
    have hz_eq1 : q1 * z1 = p1 * Real.exp (-lam * u) / M := by
      dsimp [z1]; field_simp [hq1_pos.ne', hM_pos.ne']
    have hz_eq2 : q2 * z2 = p2 * Real.exp lam / M := by
      dsimp [z2]; field_simp [hq2_pos.ne', hM_pos.ne']
    rw [hz_eq1, hz_eq2, ← add_div, hM_split, div_self hM_pos.ne']
  have hgibbs : q1 * Real.log z1 + q2 * Real.log z2 ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz1_pos) hq1_pos.le
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hz2_pos) hq2_pos.le
    linarith
  have hlog_z1 : Real.log z1 = Real.log (t / (t - x)) - lam * u - Real.log M := by
    have hpq1 : p1 / q1 = t / (t - x) := by dsimp [p1, q1]; field_simp [htv.ne', htx.ne']
    have hz1_eq : z1 = (p1 / q1) * Real.exp (-lam * u) / M := by
      dsimp [z1]; field_simp [hq1_pos.ne', hM_pos.ne']
    rw [hz1_eq, hpq1, Real.log_div (mul_pos (div_pos ht htx) (Real.exp_pos _)).ne' hM_pos.ne',
      Real.log_mul (div_pos ht htx).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hlog_z2 : Real.log z2 = Real.log (v ^ 2 / (x + v ^ 2)) + lam - Real.log M := by
    have hpq2 : p2 / q2 = v ^ 2 / (x + v ^ 2) := by
      dsimp [p2, q2]; field_simp [htv.ne', hxv.ne']
    have hz2_eq : z2 = (p2 / q2) * Real.exp lam / M := by
      dsimp [z2]; field_simp [hq2_pos.ne', hM_pos.ne']
    rw [hz2_eq, hpq2, Real.log_div (mul_pos (div_pos hv2 hxv) (Real.exp_pos _)).ne' hM_pos.ne',
      Real.log_mul (div_pos hv2 hxv).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hfgl_pos : 0 < fanGramaLiuHoeffdingBound t x v := by
    rw [fanGramaLiuHoeffdingBound_def]
    exact Real.rpow_pos_of_pos (mul_pos
      (Real.rpow_pos_of_pos (div_pos hv2 hxv) _)
      (Real.rpow_pos_of_pos (div_pos ht htx) _)) _
  have hfgl_log : Real.log (fanGramaLiuHoeffdingBound t x v) =
      t * (q1 * Real.log (t / (t - x)) + q2 * Real.log (v ^ 2 / (x + v ^ 2))) := by
    rw [fanGramaLiuHoeffdingBound_def,
      Real.log_rpow (mul_pos (Real.rpow_pos_of_pos (div_pos hv2 hxv) _)
        (Real.rpow_pos_of_pos (div_pos ht htx) _)),
      Real.log_mul (Real.rpow_pos_of_pos (div_pos hv2 hxv) _).ne'
        (Real.rpow_pos_of_pos (div_pos ht htx) _).ne',
      Real.log_rpow (div_pos hv2 hxv), Real.log_rpow (div_pos ht htx)]
    dsimp [q1, q2]
    ring
  have hcoeff : t * (-q1 * u + q2) = x := by
    dsimp [q1, q2, u]
    field_simp [ht.ne', htv.ne']
    ring
  have hcomb : t * (q1 * Real.log z1 + q2 * Real.log z2) =
      Real.log (fanGramaLiuHoeffdingBound t x v) + lam * x - t * Real.log M := by
    rw [hlog_z1, hlog_z2, hfgl_log]
    calc
      t * (q1 * (Real.log (t / (t - x)) - lam * u - Real.log M) +
          q2 * (Real.log (v ^ 2 / (x + v ^ 2)) + lam - Real.log M))
        = t * (q1 * Real.log (t / (t - x)) + q2 * Real.log (v ^ 2 / (x + v ^ 2))) +
            lam * (t * (-q1 * u + q2)) - t * (q1 + q2) * Real.log M := by ring
      _ = t * (q1 * Real.log (t / (t - x)) + q2 * Real.log (v ^ 2 / (x + v ^ 2))) +
            lam * x - t * Real.log M := by rw [hcoeff, hq_sum, mul_one]
  have hlog_le : Real.log (fanGramaLiuHoeffdingBound t x v) ≤
      Real.log (Real.exp (-lam * x) * M ^ t) := by
    have hnonpos : t * (q1 * Real.log z1 + q2 * Real.log z2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht.le hgibbs
    have hle1 : Real.log (fanGramaLiuHoeffdingBound t x v) ≤ -lam * x + t * Real.log M := by
      linarith
    have hrhs_log : Real.log (Real.exp (-lam * x) * M ^ t) = -lam * x + t * Real.log M := by
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hM_pos _).ne',
        Real.log_exp, Real.log_rpow hM_pos]
    exact hle1.trans_eq hrhs_log.symm
  exact (Real.log_le_log_iff hfgl_pos
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hM_pos _))).mp hlog_le

/-- **Bennett/Bernstein comparison for the Fan–Grama–Liu bound**: for `0 < t`, `0 ≤ x ≤ t`, and
`0 ≤ v`, `fanGramaLiuHoeffdingBound t x v ≤ exp (-x ^ 2 / (2 * (v ^ 2 + x / 3)))`. -/
theorem fanGramaLiuHoeffdingBound_le_exp_bernstein {t x v : ℝ} (ht : 0 < t) (hx0 : 0 ≤ x)
    (hxt : x ≤ t) (hv : 0 ≤ v) :
    fanGramaLiuHoeffdingBound t x v ≤ Real.exp (-x ^ 2 / (2 * (v ^ 2 + x / 3))) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp [fanGramaLiuHoeffdingBound_zero_x ht]
  rcases hv.eq_or_lt with rfl | hv_pos
  · by_cases hxt_eq : x = t
    · subst hxt_eq
      rw [fanGramaLiuHoeffdingBound_self_t ht]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, zero_div,
        Real.zero_rpow ht.ne']
      exact (Real.exp_pos _).le
    · have h0 : fanGramaLiuHoeffdingBound t x 0 = 0 := by
        rw [fanGramaLiuHoeffdingBound_def]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
        rw [Real.zero_rpow hx_pos.ne', zero_mul, Real.zero_rpow (div_pos ht ht).ne']
      rw [h0]
      exact (Real.exp_pos _).le
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv_pos
  have hmain_lt : ∀ {x' : ℝ}, 0 < x' → x' < t →
      fanGramaLiuHoeffdingBound t x' v ≤ Real.exp (-x' ^ 2 / (2 * (v ^ 2 + x' / 3))) := by
    intro x' hx'_pos hx'_lt
    set u : ℝ := v ^ 2 / t
    set lam : ℝ := Real.log (1 + x' / v ^ 2)
    have hlam : 0 ≤ lam := Real.log_nonneg (by linarith [div_nonneg hx'_pos.le hv2_pos.le])
    have hu_nn : 0 ≤ u := div_nonneg hv2_pos.le ht.le
    have hben_step : fanGramaLiuHoeffdingBound t x' v ≤
        Real.exp (-lam * x' + v ^ 2 * bennettPhi lam) := by
      have htilt := fanGramaLiuHoeffdingBound_le_tilt ht hx'_pos.le hx'_lt hv_pos lam
      have hfgl_rpow : fglMomentFactor lam u ^ t ≤ Real.exp (v ^ 2 * bennettPhi lam) := by
        calc
          fglMomentFactor lam u ^ t ≤ (Real.exp (u * bennettPhi lam)) ^ t :=
            Real.rpow_le_rpow (fglMomentFactor_pos hu_nn).le
              (fglMomentFactor_le_exp_bennettPhi hlam hu_nn) ht.le
          _ = Real.exp (u * bennettPhi lam * t) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
          _ = Real.exp (v ^ 2 * bennettPhi lam) := by
            congr 1; dsimp [u]; field_simp [ht.ne']
      exact htilt.trans (by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_left hfgl_rpow (Real.exp_pos _).le)
    have hben_rate : -lam * x' + v ^ 2 * bennettPhi lam = -v ^ 2 * bennettRate (x' / v ^ 2) := by
      have hopt := mul_sub_bennettPhi_log_one_add
        (by linarith [div_nonneg hx'_pos.le hv2_pos.le] : -1 < x' / v ^ 2)
      have hmul : v ^ 2 * (lam * (x' / v ^ 2) - bennettPhi lam) =
          v ^ 2 * bennettRate (x' / v ^ 2) := congrArg (v ^ 2 * ·) hopt
      have halg : v ^ 2 * (lam * (x' / v ^ 2) - bennettPhi lam) =
          lam * x' - v ^ 2 * bennettPhi lam := by
        field_simp [hv2_pos.ne']
      linarith
    have hbern := exp_neg_bennettRate_le_exp_neg_bernstein zero_lt_one hv2_pos hx'_pos.le
    simp only [one_pow, div_one, one_mul] at hbern
    have hstep1 : fanGramaLiuHoeffdingBound t x' v ≤
        Real.exp (-v ^ 2 * bennettRate (x' / v ^ 2)) :=
      hben_step.trans_eq (congrArg Real.exp hben_rate)
    refine hstep1.trans ?_
    simpa only [neg_div] using hbern
  rcases hxt.eq_or_lt with hxt_eq | hxt_lt
  · rw [hxt_eq]
    have h_tend_lhs : Tendsto (fun n : ℕ ↦ fanGramaLiuHoeffdingBound t (t - t / ((n : ℝ) + 2)) v)
        atTop (𝓝 (fanGramaLiuHoeffdingBound t t v)) := by
      rw [fanGramaLiuHoeffdingBound_self_t ht]
      exact tendsto_fanGramaLiuHoeffdingBound_sub ht hv_pos
    have h_tend_rhs : Tendsto (fun n : ℕ ↦
        Real.exp (-(t - t / ((n : ℝ) + 2)) ^ 2 / (2 * (v ^ 2 + (t - t / ((n : ℝ) + 2)) / 3))))
        atTop (𝓝 (Real.exp (-t ^ 2 / (2 * (v ^ 2 + t / 3))))) := by
      have hseq : Tendsto (fun n : ℕ ↦ t - t / ((n : ℝ) + 2)) atTop (𝓝 t) := by
        have h0 : Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub h0
      refine Real.continuous_exp.continuousAt.tendsto.comp ?_
      have hnum_t : Tendsto (fun n : ℕ ↦ -(t - t / ((n : ℝ) + 2)) ^ 2) atTop (𝓝 (-t ^ 2)) :=
        (hseq.pow 2).neg
      have hden_t : Tendsto (fun n : ℕ ↦ 2 * (v ^ 2 + (t - t / ((n : ℝ) + 2)) / 3))
          atTop (𝓝 (2 * (v ^ 2 + t / 3))) :=
        (tendsto_const_nhds.add (hseq.div_const 3)).const_mul 2
      exact hnum_t.div hden_t (by positivity)
    refine le_of_tendsto_of_tendsto' h_tend_lhs h_tend_rhs fun n ↦ hmain_lt ?_ ?_
    · have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [div_lt_self ht hn2]
    · exact sub_lt_self t (div_pos ht (by positivity))
  · exact hmain_lt hx_pos hxt_lt

end AnalyticFGL

/-! ### Supermartingale maximal inequality and Bool witness -/

section FGLSupermartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Internal fixed-tilt maximal bound for a supermartingale difference sequence `ξ_k ≤ 1` with
predictable quadratic variation `∑_{k < t} P[ξ_k^2 | ℱ_k] ≤ v^2`. -/
private lemma fgl_fixed_tilt_maximal_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hξ_meas : ∀ k < t, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_memLp : ∀ k < t, MemLp (ξ k) 2 P)
    (hξ_super : ∀ k < t, P[ξ k | ℱ k] ≤ᵐ[P] 0)
    (hξ_top : ∀ k < t, ∀ᵐ ω ∂P, ξ k ω ≤ 1)
    {v : ℝ}
    (hvar : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range t, P[fun ω' ↦ ξ k ω' ^ 2 | ℱ k] ω ≤ v ^ 2)
    {x lam : ℝ} (hlam : 0 ≤ lam) :
    P.real {ω | ∃ k ≤ t, x ≤ ∑ j ∈ Finset.range k, ξ j ω} ≤
      Real.exp (-lam * x) * fglMomentFactor lam (v ^ 2 / (t : ℝ)) ^ t := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hv_sq_cond : ∀ k < t, P[fun ω ↦ Real.exp (lam * ξ k ω) | ℱ k] ≤ᵐ[P]
      fun ω ↦ fglMomentFactor lam (P[fun ω' ↦ ξ k ω' ^ 2 | ℱ k] ω) := by
    intro k hk
    let σ2 : Ω → ℝ := fun ω ↦ P[fun ω' ↦ ξ k ω' ^ 2 | ℱ k] ω
    have hσ2_nn : ∀ᵐ ω ∂P, 0 ≤ σ2 ω := condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hσ2_m : StronglyMeasurable[ℱ k] σ2 := stronglyMeasurable_condExp
    have hξk_int : Integrable (ξ k) P := (hξ_memLp k hk).integrable one_le_two
    have hξk2_int : Integrable (fun ω ↦ ξ k ω ^ 2) P := (hξ_memLp k hk).integrable_sq
    have hexp_int : Integrable (fun ω ↦ Real.exp (lam * ξ k ω)) P :=
      integrable_exp_mul_of_le lam 1 hlam
        ((hξ_meas k hk).mono (ℱ.le (k + 1))).measurable.aemeasurable (hξ_top k hk)
    let c0 : Ω → ℝ := fun ω ↦ Real.exp (-lam * σ2 ω)
    let c1 : Ω → ℝ := fun ω ↦ lam * Real.exp (-lam * σ2 ω)
    let c2 : Ω → ℝ := fun ω ↦
      (Real.exp lam - Real.exp (-lam * σ2 ω) - lam * (1 + σ2 ω) * Real.exp (-lam * σ2 ω)) /
        (1 + σ2 ω) ^ 2
    have hc0_m : StronglyMeasurable[ℱ k] c0 :=
      Real.continuous_exp.comp_stronglyMeasurable (hσ2_m.const_mul (-lam))
    have hc1_m : StronglyMeasurable[ℱ k] c1 := hc0_m.const_mul lam
    have hc2_m : StronglyMeasurable[ℱ k] c2 := by
      have hnum : StronglyMeasurable[ℱ k] (fun ω ↦
          Real.exp lam - c0 ω - (c0 ω * ((1 + σ2 ω) * lam))) :=
        (stronglyMeasurable_const.sub hc0_m).sub
          (hc0_m.mul ((stronglyMeasurable_const.add hσ2_m).mul_const lam))
      have hnum' : StronglyMeasurable[ℱ k] (fun ω ↦
          Real.exp lam - Real.exp (-lam * σ2 ω) - lam * (1 + σ2 ω) * Real.exp (-lam * σ2 ω)) := by
        convert hnum using 1; ext ω; dsimp [c0]; ring
      exact hnum'.div ((stronglyMeasurable_const.add hσ2_m).pow 2)
    have hc0_bdd : ∀ᵐ ω ∂P, ‖c0 ω‖ ≤ 1 := by
      filter_upwards [hσ2_nn] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hω
    have hc1_bdd : ∀ᵐ ω ∂P, ‖c1 ω‖ ≤ lam := by
      filter_upwards [hσ2_nn] with ω hω
      rw [Real.norm_of_nonneg (mul_nonneg hlam (Real.exp_pos _).le)]
      have hexp1 : Real.exp (-lam * σ2 ω) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hω)
      exact mul_le_of_le_one_right hlam hexp1
    have hc2_bdd : ∀ᵐ ω ∂P, ‖c2 ω‖ ≤ Real.exp lam + 1 + lam := by
      filter_upwards [hσ2_nn] with ω hω
      have hc2_nn : 0 ≤ c2 ω := (exp_le_fgl_quadratic hlam hω (le_rfl : (1 : ℝ) ≤ 1)).1
      rw [Real.norm_of_nonneg hc2_nn]
      have hexp_pos : 0 < Real.exp (-lam * σ2 ω) := Real.exp_pos _
      have hexp_le : Real.exp (-lam * σ2 ω) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hω)
      have hnum_le : Real.exp lam - Real.exp (-lam * σ2 ω) -
          lam * (1 + σ2 ω) * Real.exp (-lam * σ2 ω) ≤
          (Real.exp lam + 1 + lam) * (1 + σ2 ω) ^ 2 := by
        have h1 : Real.exp lam - Real.exp (-lam * σ2 ω) -
            lam * (1 + σ2 ω) * Real.exp (-lam * σ2 ω) ≤ Real.exp lam := by
          have h3 : 0 ≤ lam * (1 + σ2 ω) * Real.exp (-lam * σ2 ω) :=
            mul_nonneg (mul_nonneg hlam (by linarith)) hexp_pos.le
          linarith
        have h1s : 1 ≤ (1 + σ2 ω) ^ 2 := by nlinarith
        nlinarith [Real.exp_pos lam]
      exact (div_le_iff₀ (by positivity)).mpr hnum_le
    have hc0_int : Integrable c0 P :=
      Integrable.of_bound (hc0_m.mono (ℱ.le k)).aestronglyMeasurable 1 hc0_bdd
    have hc2_int : Integrable (fun ω ↦ c2 ω * ξ k ω ^ 2) P :=
      hξk2_int.bdd_mul (hc2_m.mono (ℱ.le k)).aestronglyMeasurable hc2_bdd
    have h_u_exp : ∀ u : ℝ, 0 ≤ u → lam * (Real.exp (-lam * u) * u) ≤ 1 := fun u hu ↦ by
      have hexp := Real.add_one_le_exp (lam * u)
      have hpos : 0 < Real.exp (lam * u) := Real.exp_pos _
      rw [mul_comm (Real.exp (-lam * u)) u, ← mul_assoc, neg_mul, Real.exp_neg,
        ← div_eq_mul_inv, div_le_one hpos]
      linarith
    have hc1σ_bdd : ∀ᵐ ω ∂P, ‖c1 ω * σ2 ω‖ ≤ 1 := by
      filter_upwards [hσ2_nn] with ω hω
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hlam (Real.exp_pos _).le) hω)]
      simpa [c1, mul_assoc] using h_u_exp (σ2 ω) hω
    have hc2σ_bdd : ∀ᵐ ω ∂P, ‖c2 ω * σ2 ω‖ ≤ Real.exp lam := by
      filter_upwards [hσ2_nn] with ω hω
      have hω' : 0 ≤ σ2 ω := hω
      have hc2_nn : 0 ≤ c2 ω := (exp_le_fgl_quadratic hlam hω' (le_rfl : (1 : ℝ) ≤ 1)).1
      rw [Real.norm_of_nonneg (mul_nonneg hc2_nn hω')]
      have hnum_le : Real.exp lam - Real.exp (-lam * σ2 ω) -
          lam * (1 + σ2 ω) * Real.exp (-lam * σ2 ω) ≤ Real.exp lam := by
        have h1 : 0 ≤ Real.exp (-lam * σ2 ω) := (Real.exp_pos _).le
        have h2 : 0 ≤ lam * (1 + σ2 ω) * Real.exp (-lam * σ2 ω) :=
          mul_nonneg (mul_nonneg hlam (by linarith)) h1
        linarith
      have hden_pos : 0 < (1 + σ2 ω) ^ 2 := by positivity
      have hdiv : σ2 ω / (1 + σ2 ω) ^ 2 ≤ 1 := by
        rw [div_le_one hden_pos]; nlinarith
      have hprod_le : (Real.exp lam - Real.exp (-lam * σ2 ω) -
          lam * (1 + σ2 ω) * Real.exp (-lam * σ2 ω)) * (σ2 ω / (1 + σ2 ω) ^ 2) ≤
          Real.exp lam * 1 :=
        mul_le_mul hnum_le hdiv (div_nonneg hω' hden_pos.le) (Real.exp_pos _).le
      calc
        c2 ω * σ2 ω = (Real.exp lam - Real.exp (-lam * σ2 ω) -
            lam * (1 + σ2 ω) * Real.exp (-lam * σ2 ω)) * (σ2 ω / (1 + σ2 ω) ^ 2) := by
          dsimp [c2]; ring
        _ ≤ Real.exp lam := by linarith
    have hc2σ2_bdd : ∀ᵐ ω ∂P, ‖c2 ω * σ2 ω ^ 2‖ ≤ Real.exp lam := by
      filter_upwards [hσ2_nn] with ω hω
      have hω' : 0 ≤ σ2 ω := hω
      have hc2_nn : 0 ≤ c2 ω := (exp_le_fgl_quadratic hlam hω' (le_rfl : (1 : ℝ) ≤ 1)).1
      rw [Real.norm_of_nonneg (mul_nonneg hc2_nn (sq_nonneg _))]
      have hnum_le : Real.exp lam - Real.exp (-lam * σ2 ω) -
          lam * (1 + σ2 ω) * Real.exp (-lam * σ2 ω) ≤ Real.exp lam := by
        have h1 : 0 ≤ Real.exp (-lam * σ2 ω) := (Real.exp_pos _).le
        have h2 : 0 ≤ lam * (1 + σ2 ω) * Real.exp (-lam * σ2 ω) :=
          mul_nonneg (mul_nonneg hlam (by linarith)) h1
        linarith
      have hden_pos : 0 < (1 + σ2 ω) ^ 2 := by positivity
      have hdiv : σ2 ω ^ 2 / (1 + σ2 ω) ^ 2 ≤ 1 := by
        rw [div_le_one hden_pos]; nlinarith
      have hprod_le : (Real.exp lam - Real.exp (-lam * σ2 ω) -
          lam * (1 + σ2 ω) * Real.exp (-lam * σ2 ω)) * (σ2 ω ^ 2 / (1 + σ2 ω) ^ 2) ≤
          Real.exp lam * 1 :=
        mul_le_mul hnum_le hdiv (div_nonneg (sq_nonneg _) hden_pos.le) (Real.exp_pos _).le
      calc
        c2 ω * σ2 ω ^ 2 = (Real.exp lam - Real.exp (-lam * σ2 ω) -
            lam * (1 + σ2 ω) * Real.exp (-lam * σ2 ω)) * (σ2 ω ^ 2 / (1 + σ2 ω) ^ 2) := by
          dsimp [c2]; ring
        _ ≤ Real.exp lam := by linarith
    have hc1σ_int : Integrable (fun ω ↦ c1 ω * σ2 ω) P :=
      Integrable.of_bound ((hc1_m.mul hσ2_m).mono (ℱ.le k)).aestronglyMeasurable 1 hc1σ_bdd
    have hc2σ2_int : Integrable (fun ω ↦ c2 ω * σ2 ω ^ 2) P :=
      Integrable.of_bound ((hc2_m.mul (hσ2_m.pow 2)).mono (ℱ.le k)).aestronglyMeasurable
        (Real.exp lam) hc2σ2_bdd
    have hlin_coef_bdd : ∀ᵐ ω ∂P, ‖c1 ω + 2 * c2 ω * σ2 ω‖ ≤ lam + 2 * Real.exp lam := by
      filter_upwards [hc1_bdd, hc2σ_bdd] with ω h1 h2
      have h1' : |c1 ω| ≤ lam := by simpa only [Real.norm_eq_abs] using h1
      have h2' : |c2 ω * σ2 ω| ≤ Real.exp lam := by simpa only [Real.norm_eq_abs] using h2
      rw [Real.norm_eq_abs]
      calc
        |c1 ω + 2 * c2 ω * σ2 ω| ≤ |c1 ω| + |2 * (c2 ω * σ2 ω)| := by
          rw [show 2 * c2 ω * σ2 ω = 2 * (c2 ω * σ2 ω) by ring]
          exact abs_add_le _ _
        _ = |c1 ω| + 2 * |c2 ω * σ2 ω| := by
          rw [abs_mul (2 : ℝ), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ lam + 2 * Real.exp lam := by linarith
    have hc1σ_coef_m : StronglyMeasurable[ℱ k] (fun ω ↦ c1 ω + 2 * c2 ω * σ2 ω) :=
      hc1_m.add ((hc2_m.const_mul 2).mul hσ2_m)
    have hlin_int : Integrable (fun ω ↦ (c1 ω + 2 * c2 ω * σ2 ω) * ξ k ω) P :=
      hξk_int.bdd_mul (hc1σ_coef_m.mono (ℱ.le k)).aestronglyMeasurable hlin_coef_bdd
    have hbase_m : StronglyMeasurable[ℱ k] (fun ω ↦ c0 ω + c1 ω * σ2 ω + c2 ω * σ2 ω ^ 2) :=
      (hc0_m.add (hc1_m.mul hσ2_m)).add (hc2_m.mul (hσ2_m.pow 2))
    have hbase_int : Integrable (fun ω ↦ c0 ω + c1 ω * σ2 ω + c2 ω * σ2 ω ^ 2) P :=
      (hc0_int.add hc1σ_int).add hc2σ2_int
    have hRHS_int : Integrable
        (fun ω ↦ c0 ω + c1 ω * (ξ k ω + σ2 ω) + c2 ω * (ξ k ω + σ2 ω) ^ 2) P := by
      refine (hbase_int.add hlin_int |>.add hc2_int).congr ?_
      filter_upwards with ω; simp only [Pi.add_apply]; ring
    have hpt : ∀ᵐ ω ∂P, Real.exp (lam * ξ k ω) ≤
        c0 ω + c1 ω * (ξ k ω + σ2 ω) + c2 ω * (ξ k ω + σ2 ω) ^ 2 := by
      filter_upwards [hσ2_nn, hξ_top k hk] with ω hω htop
      exact (exp_le_fgl_quadratic hlam hω htop).2
    have hce_mono := condExp_mono (m := ℱ k) hexp_int hRHS_int hpt
    have hce_eq : P[fun ω ↦ c0 ω + c1 ω * (ξ k ω + σ2 ω) + c2 ω * (ξ k ω + σ2 ω) ^ 2 | ℱ k] =ᵐ[P]
        (fun ω ↦ c0 ω + c1 ω * σ2 ω + c2 ω * σ2 ω ^ 2) +
          (fun ω ↦ (c1 ω + 2 * c2 ω * σ2 ω) * P[ξ k | ℱ k] ω + c2 ω * σ2 ω) := by
      have h_rew : (fun ω ↦ c0 ω + c1 ω * (ξ k ω + σ2 ω) + c2 ω * (ξ k ω + σ2 ω) ^ 2) =
          (fun ω ↦ c0 ω + c1 ω * σ2 ω + c2 ω * σ2 ω ^ 2) +
            ((fun ω ↦ (c1 ω + 2 * c2 ω * σ2 ω) * ξ k ω) + fun ω ↦ c2 ω * ξ k ω ^ 2) := by
        ext ω; simp only [Pi.add_apply]; ring
      rw [h_rew]
      have h1 := condExp_add hbase_int (hlin_int.add hc2_int) (ℱ k)
      have h2 := condExp_add hlin_int hc2_int (ℱ k)
      have h0 : P[fun ω ↦ c0 ω + c1 ω * σ2 ω + c2 ω * σ2 ω ^ 2 | ℱ k] =
          fun ω ↦ c0 ω + c1 ω * σ2 ω + c2 ω * σ2 ω ^ 2 :=
        condExp_of_stronglyMeasurable (ℱ.le k) hbase_m hbase_int
      have hp1 := condExp_mul_of_stronglyMeasurable_left hc1σ_coef_m hlin_int hξk_int
      have hp2 := condExp_mul_of_stronglyMeasurable_left hc2_m hc2_int hξk2_int
      filter_upwards [h1, h2, hp1, hp2] with ω ha hb hc hd
      dsimp only [Pi.add_apply] at ha hb hc hd ⊢
      have heq_f : P[(fun ω' ↦ c0 ω' + c1 ω' * σ2 ω' + c2 ω' * σ2 ω' ^ 2) +
          ((fun ω' ↦ (c1 ω' + 2 * c2 ω' * σ2 ω') * ξ k ω') +
            fun ω' ↦ c2 ω' * ξ k ω' ^ 2) | ℱ k] ω =
          P[fun ω' ↦ c0 ω' + c1 ω' * σ2 ω' + c2 ω' * σ2 ω' ^ 2 | ℱ k] ω +
            P[(fun ω' ↦ (c1 ω' + 2 * c2 ω' * σ2 ω') * ξ k ω') +
              fun ω' ↦ c2 ω' * ξ k ω' ^ 2 | ℱ k] ω := ha
      have hlin_p : P[fun ω' ↦ (c1 ω' + 2 * c2 ω' * σ2 ω') * ξ k ω' | ℱ k] ω =
          (c1 ω + 2 * c2 ω * σ2 ω) * P[ξ k | ℱ k] ω := hc
      have hc2_p : P[fun ω' ↦ c2 ω' * ξ k ω' ^ 2 | ℱ k] ω = c2 ω * σ2 ω := hd
      rw [heq_f, hb, h0, hlin_p, hc2_p]
    filter_upwards [hce_mono, hce_eq, hξ_super k hk, hσ2_nn] with ω hm he hs hω
    have hnonneg_c : 0 ≤ c1 ω + 2 * c2 ω * σ2 ω := by
      have hc1_nn : 0 ≤ c1 ω := mul_nonneg hlam (Real.exp_pos _).le
      have hc2_nn : 0 ≤ c2 ω := (exp_le_fgl_quadratic hlam hω (le_rfl : (1 : ℝ) ≤ 1)).1
      exact add_nonneg hc1_nn (mul_nonneg (mul_nonneg (by norm_num) hc2_nn) hω)
    have h_fgl_eq : c0 ω + c1 ω * σ2 ω + c2 ω * σ2 ω ^ 2 + c2 ω * σ2 ω =
        fglMomentFactor lam (σ2 ω) := by
      have hω' : 0 ≤ σ2 ω := hω
      have h1u : (1 + σ2 ω : ℝ) ≠ 0 := by linarith
      dsimp [c0, c1, c2, fglMomentFactor]
      field_simp [h1u]
      ring
    have hs' : P[ξ k | ℱ k] ω ≤ 0 := hs
    have hterm_le : (c1 ω + 2 * c2 ω * σ2 ω) * P[ξ k | ℱ k] ω ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnonneg_c hs'
    have h_sum_le : P[fun ω' ↦ Real.exp (lam * ξ k ω') | ℱ k] ω ≤
        (c0 ω + c1 ω * σ2 ω + c2 ω * σ2 ω ^ 2) +
          ((c1 ω + 2 * c2 ω * σ2 ω) * P[ξ k | ℱ k] ω + c2 ω * σ2 ω) := hm.trans_eq he
    change P[fun ω' ↦ Real.exp (lam * ξ k ω') | ℱ k] ω ≤ fglMomentFactor lam (σ2 ω)
    linarith [h_fgl_eq]
  let σ2 : ℕ → Ω → ℝ := fun k ω ↦ P[fun ω' ↦ ξ k ω' ^ 2 | ℱ k] ω
  have hσ2_nn (k : ℕ) : ∀ᵐ ω ∂P, 0 ≤ σ2 k ω :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hσ2_m (k : ℕ) : StronglyMeasurable[ℱ k] (σ2 k) := stronglyMeasurable_condExp
  let fac : ℕ → Ω → ℝ := fun k ω ↦
    if k < t then Real.exp (lam * ξ k ω) / max 1 (fglMomentFactor lam (σ2 k ω)) else 1
  let N : ℕ → Ω → ℝ := fun n ω ↦ ∏ k ∈ Finset.range n, fac k ω
  have h_fgl_ge1 (k : ℕ) : ∀ᵐ ω ∂P, 1 ≤ fglMomentFactor lam (σ2 k ω) := by
    filter_upwards [hσ2_nn k] with ω hω
    exact one_le_fglMomentFactor hω
  have hfac_nn (k : ℕ) (ω : Ω) : 0 ≤ fac k ω := by
    dsimp [fac]
    split_ifs
    · exact div_nonneg (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _))
    · exact zero_le_one
  have hfac_bdd (k : ℕ) : ∀ᵐ ω ∂P, ‖fac k ω‖ ≤ Real.exp lam := by
    have hexp_ge1 : 1 ≤ Real.exp lam := Real.one_le_exp hlam
    by_cases hk : k < t
    · filter_upwards [hξ_top k hk] with ω htop
      dsimp [fac]
      simp only [hk, ↓reduceIte]
      rw [abs_of_nonneg
        (div_nonneg (Real.exp_pos _).le (le_trans zero_le_one (le_max_left _ _)))]
      calc
        Real.exp (lam * ξ k ω) / max 1 (fglMomentFactor lam (σ2 k ω))
          ≤ Real.exp (lam * ξ k ω) / 1 := by
            gcongr; exact le_max_left _ _
        _ = Real.exp (lam * ξ k ω) := div_one _
        _ ≤ Real.exp lam := Real.exp_le_exp.mpr (by nlinarith)
    · filter_upwards with ω
      dsimp [fac]
      simp only [hk, ↓reduceIte, abs_one]
      exact hexp_ge1
  have hfac_meas (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (fac k) := by
    dsimp [fac]
    by_cases hk : k < t
    · simp only [hk, ↓reduceIte]
      have hnum : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ Real.exp (lam * ξ k ω)) :=
        Real.continuous_exp.comp_stronglyMeasurable ((hξ_meas k hk).const_mul lam)
      have hσk1 : StronglyMeasurable[ℱ (k + 1)] (σ2 k) :=
        (hσ2_m k).mono (ℱ.mono (Nat.le_succ k))
      have hden : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ max 1 (fglMomentFactor lam (σ2 k ω))) := by
        have h1_m : StronglyMeasurable[ℱ (k + 1)] (fun _ : Ω ↦ (1 : ℝ)) :=
          stronglyMeasurable_const
        have hfgl : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ fglMomentFactor lam (σ2 k ω)) := by
          dsimp [fglMomentFactor]
          exact ((Real.continuous_exp.comp_stronglyMeasurable (hσk1.const_mul (-lam))).add
            (hσk1.mul_const (Real.exp lam))).div (h1_m.add hσk1)
        exact (continuous_const.max continuous_id).comp_stronglyMeasurable hfgl
      exact hnum.div hden
    · simp only [hk, ↓reduceIte]
      exact stronglyMeasurable_const
  have hN_adapt : StronglyAdapted ℱ N := by
    intro n
    dsimp [N]
    exact Finset.stronglyMeasurable_fun_prod (Finset.range n) fun k hk ↦
      (hfac_meas k).mono (ℱ.mono (Finset.mem_range.mp hk))
  have hN_nonneg (n : ℕ) (ω : Ω) : 0 ≤ N n ω :=
    Finset.prod_nonneg fun k _ ↦ hfac_nn k ω
  have hN_bdd (n : ℕ) : ∀ᵐ ω ∂P, ‖N n ω‖ ≤ Real.exp lam ^ n := by
    have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, ‖fac k ω‖ ≤ Real.exp lam :=
      (Filter.eventually_all_finset (Finset.range n)).mpr fun k _ ↦ hfac_bdd k
    filter_upwards [hall] with ω hω
    dsimp [N]
    simp only [abs_of_nonneg (Finset.prod_nonneg fun k _ ↦ hfac_nn k ω)]
    have hpow : Real.exp lam ^ n = ∏ _k ∈ Finset.range n, Real.exp lam := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow]
    refine Finset.prod_le_prod₀ (fun k _ ↦ hfac_nn k ω) fun k hk ↦ ?_
    have hkn := hω k hk
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hfac_nn k ω)] using hkn
  have hN_int (n : ℕ) : Integrable (N n) P :=
    Integrable.of_bound ((hN_adapt n).mono (ℱ.le n)).aestronglyMeasurable _ (hN_bdd n)
  have hfac_cond (k : ℕ) : P[fac k | ℱ k] ≤ᵐ[P] 1 := by
    by_cases hk : k < t
    · have hden_m : StronglyMeasurable[ℱ k]
          (fun ω ↦ (max 1 (fglMomentFactor lam (σ2 k ω)))⁻¹) := by
        have h1_m : StronglyMeasurable[ℱ k] (fun _ : Ω ↦ (1 : ℝ)) := stronglyMeasurable_const
        have hfgl : StronglyMeasurable[ℱ k] (fun ω ↦ fglMomentFactor lam (σ2 k ω)) := by
          dsimp [fglMomentFactor]
          exact ((Real.continuous_exp.comp_stronglyMeasurable ((hσ2_m k).const_mul (-lam))).add
            ((hσ2_m k).mul_const (Real.exp lam))).div (h1_m.add (hσ2_m k))
        exact ((continuous_const.max continuous_id).comp_stronglyMeasurable
          hfgl).measurable.inv.stronglyMeasurable
      have hexp_int : Integrable (fun ω ↦ Real.exp (lam * ξ k ω)) P :=
        integrable_exp_mul_of_le lam 1 hlam
          ((hξ_meas k hk).mono (ℱ.le (k + 1))).measurable.aemeasurable (hξ_top k hk)
      have hfac_eq : fac k = (fun ω ↦ (max 1 (fglMomentFactor lam (σ2 k ω)))⁻¹) *
          (fun ω ↦ Real.exp (lam * ξ k ω)) := by
        ext ω; dsimp [fac]
        simp only [hk, ↓reduceIte, div_eq_inv_mul]
      have hfac_int : Integrable (fac k) P :=
        Integrable.of_bound ((hfac_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable _ (hfac_bdd k)
      have hfac_int' : Integrable ((fun ω ↦ (max 1 (fglMomentFactor lam (σ2 k ω)))⁻¹) *
          (fun ω ↦ Real.exp (lam * ξ k ω))) P := hfac_eq ▸ hfac_int
      have hpull := condExp_mul_of_stronglyMeasurable_left hden_m hfac_int' hexp_int
      filter_upwards [hpull, hv_sq_cond k hk, h_fgl_ge1 k] with ω hp hle hge1
      change P[fac k | ℱ k] ω ≤ 1
      rw [hfac_eq, hp]
      dsimp only [Pi.mul_apply]
      have hmax_eq : max 1 (fglMomentFactor lam (σ2 k ω)) = fglMomentFactor lam (σ2 k ω) :=
        max_eq_right hge1
      rw [hmax_eq, inv_mul_eq_div, div_le_one (by linarith)]
      exact hle
    · have hconst : fac k = fun _ ↦ 1 := by
        ext ω; dsimp [fac]; simp only [hk, ↓reduceIte]
      rw [hconst, condExp_const (ℱ.le k)]
      exact Eventually.of_forall fun _ ↦ le_rfl
  have hN_super : Supermartingale N ℱ P := by
    refine ⟨hN_adapt, fun {n m} hnm ↦ ?_, hN_int⟩
    have hstep : ∀ k : ℕ, P[N (k + 1) | ℱ k] ≤ᵐ[P] N k := fun k ↦ by
      have hprod_eq : N (k + 1) = N k * fac k := by
        ext ω; dsimp [N]; rw [Finset.prod_range_succ]
      have hNk_m : StronglyMeasurable[ℱ k] (N k) := hN_adapt k
      have hfac_int : Integrable (fac k) P :=
        Integrable.of_bound ((hfac_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable _ (hfac_bdd k)
      have hN_succ_int : Integrable (N k * fac k) P := hprod_eq ▸ hN_int (k + 1)
      have hpull := condExp_mul_of_stronglyMeasurable_left hNk_m hN_succ_int hfac_int
      filter_upwards [hpull, hfac_cond k] with ω hp hfc
      rw [hprod_eq, hp]
      exact mul_le_of_le_one_right (hN_nonneg k ω) (hfc : P[fac k | ℱ k] ω ≤ 1)
    induction hnm with
    | refl =>
      rw [condExp_of_stronglyMeasurable (ℱ.le n) (hN_adapt n) (hN_int n)]
    | @step m hnm ih =>
      have hcond := condExp_condExp_of_le (μ := P) (ℱ.mono hnm) (ℱ.le m) (f := N (m + 1))
      have hmono := condExp_mono (m := ℱ n)
        (integrable_condExp (μ := P) (m := ℱ m) (f := N (m + 1))) (hN_int m) (hstep m)
      filter_upwards [hcond, hmono, ih] with ω hc hm hi
      exact (hc.symm.trans_le hm).trans hi
  have hN0 : ∫ ω, N 0 ω ∂P = 1 := by simp [N]
  have hconc := concaveOn_log_fglMomentFactor hlam
  let B : ℝ := fglMomentFactor lam (v ^ 2 / (t : ℝ)) ^ t
  have hB_pos : 0 < B :=
    pow_pos (fglMomentFactor_pos (div_nonneg (sq_nonneg v) ht_pos.le)) _
  have h_prod_le_B : ∀ᵐ ω ∂P, ∀ k ≤ t,
      ∏ j ∈ Finset.range k, max 1 (fglMomentFactor lam (σ2 j ω)) ≤ B := by
    have hσ_all : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range t, 0 ≤ σ2 j ω :=
      (Filter.eventually_all_finset (Finset.range t)).mpr fun j _ ↦ hσ2_nn j
    filter_upwards [hvar, hσ_all] with ω hvω hnnω k hk
    have hsub : Finset.range k ⊆ Finset.range t := Finset.range_mono hk
    have hmono_k : ∏ j ∈ Finset.range k, max 1 (fglMomentFactor lam (σ2 j ω)) ≤
        ∏ j ∈ Finset.range t, max 1 (fglMomentFactor lam (σ2 j ω)) := by
      rw [← Finset.prod_sdiff hsub]
      refine le_mul_of_one_le_left
        (Finset.prod_nonneg fun j _ ↦ le_trans zero_le_one (le_max_left _ _))
        (Finset.one_le_prod₀ fun j _ ↦ le_max_left _ _)
    refine hmono_k.trans ?_
    have hmax_eq (j : ℕ) (hj : j ∈ Finset.range t) :
        max 1 (fglMomentFactor lam (σ2 j ω)) = fglMomentFactor lam (σ2 j ω) :=
      max_eq_right (one_le_fglMomentFactor (hnnω j hj))
    rw [Finset.prod_congr rfl hmax_eq]
    let S : ℝ := ∑ j ∈ Finset.range t, σ2 j ω
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j hj ↦ hnnω j hj
    have hS_le : S ≤ v ^ 2 := hvω
    have hjensen := hconc.le_map_sum
      (fun _ _ ↦ inv_nonneg.mpr ht_pos.le)
      (by simp [Finset.card_range, ht_pos.ne'])
      (fun j hj ↦ hnnω j hj)
    have hlog_prod : ∑ j ∈ Finset.range t, Real.log (fglMomentFactor lam (σ2 j ω)) ≤
        (t : ℝ) * Real.log (fglMomentFactor lam (S / (t : ℝ))) := by
      have hj' : ∑ j ∈ Finset.range t, (t : ℝ)⁻¹ * Real.log (fglMomentFactor lam (σ2 j ω)) ≤
          Real.log (fglMomentFactor lam (∑ j ∈ Finset.range t, (t : ℝ)⁻¹ * σ2 j ω)) := by
        simpa only [smul_eq_mul] using hjensen
      rw [← Finset.mul_sum] at hj'
      have hsum_smul : ∑ j ∈ Finset.range t, (t : ℝ)⁻¹ * σ2 j ω = S / (t : ℝ) := by
        rw [← Finset.mul_sum, inv_mul_eq_div]
      rw [hsum_smul] at hj'
      have hmul := mul_le_mul_of_nonneg_left hj' ht_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
      exact hmul
    have hmono_u : fglMomentFactor lam (S / (t : ℝ)) ≤ fglMomentFactor lam (v ^ 2 / (t : ℝ)) := by
      have h_mon : MonotoneOn (fglMomentFactor lam) (Set.Ici 0) := by
        let N0 : ℝ → ℝ := fun u ↦ Real.exp (-lam * u) + u * Real.exp lam
        let N0' : ℝ → ℝ := fun u ↦ -lam * Real.exp (-lam * u) + Real.exp lam
        have hderiv : ∀ u : ℝ, 0 ≤ u →
            HasDerivAt (fglMomentFactor lam)
              ((N0' u * (1 + u) - N0 u) / (1 + u) ^ 2) u := fun u hu ↦ by
          have h1u : (1 + u : ℝ) ≠ 0 := by linarith
          have hN_d : HasDerivAt N0 (N0' u) u := by
            have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s))
                (-lam * Real.exp (-lam * u)) u := by
              simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-lam)).exp
            have h2 : HasDerivAt (fun s : ℝ ↦ s * Real.exp lam) (Real.exp lam) u := by
              simpa using (hasDerivAt_id u).mul_const (Real.exp lam)
            exact h1.add h2
          have hd_d : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 u := by
            simpa using (hasDerivAt_id u).const_add 1
          change HasDerivAt (fun s : ℝ ↦ N0 s / (1 + s)) _ u
          exact (hN_d.div hd_d h1u).congr_deriv (by ring)
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
          (by rw [interior_Ici]; exact fun u hu ↦
            (hderiv u hu.le).differentiableAt.differentiableWithinAt) ?_
        rw [interior_Ici]
        intro u (hu : 0 < u)
        rw [(hderiv u hu.le).deriv]
        refine div_nonneg ?_ (by positivity)
        have hnum_eq : N0' u * (1 + u) - N0 u =
            Real.exp (-lam * u) * (Real.exp (lam * (1 + u)) - (1 + lam * (1 + u))) := by
          dsimp [N0, N0']
          have he : Real.exp (-lam * u) * Real.exp (lam * (1 + u)) = Real.exp lam := by
            rw [← Real.exp_add]; congr 1; ring
          linarith [show (-lam * Real.exp (-lam * u) + Real.exp lam) * (1 + u) -
              (Real.exp (-lam * u) + u * Real.exp lam) =
              Real.exp lam - Real.exp (-lam * u) * (1 + lam * (1 + u)) by ring]
        rw [hnum_eq]
        exact mul_nonneg (Real.exp_pos _).le (by linarith [Real.add_one_le_exp (lam * (1 + u))])
      exact h_mon (div_nonneg hS_nn ht_pos.le) (div_nonneg (sq_nonneg v) ht_pos.le)
        (div_le_div_of_nonneg_right hS_le ht_pos.le)
    have hprod_eq_exp : ∏ j ∈ Finset.range t, fglMomentFactor lam (σ2 j ω) =
        Real.exp (∑ j ∈ Finset.range t, Real.log (fglMomentFactor lam (σ2 j ω))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      exact (Real.exp_log (fglMomentFactor_pos (hnnω j hj))).symm
    have hB_eq_exp : B = Real.exp ((t : ℝ) * Real.log (fglMomentFactor lam (v ^ 2 / (t : ℝ)))) := by
      dsimp [B]
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos
          (fglMomentFactor_pos (div_nonneg (sq_nonneg v) ht_pos.le)), mul_comm]
    rw [hprod_eq_exp, hB_eq_exp, Real.exp_le_exp]
    refine hlog_prod.trans (mul_le_mul_of_nonneg_left ?_ ht_pos.le)
    exact Real.log_le_log (fglMomentFactor_pos (div_nonneg hS_nn ht_pos.le)) hmono_u
  let c : ℝ := Real.exp (lam * x) / B
  have hc_pos : 0 < c := div_pos (Real.exp_pos _) hB_pos
  have hville := hN_super.measureReal_exists_ge_le_div
    (fun n ↦ Eventually.of_forall (hN_nonneg n)) hc_pos
  rw [hN0] at hville
  have hsub_ae : ∀ᵐ ω ∂P,
      (∃ k ≤ t, x ≤ ∑ j ∈ Finset.range k, ξ j ω) →
        ∃ n : ℕ, c ≤ N n ω := by
    filter_upwards [h_prod_le_B] with ω hB ⟨k, hkt, hsum⟩
    refine ⟨k, ?_⟩
    have hnum : Real.exp (lam * x) ≤ ∏ j ∈ Finset.range k, Real.exp (lam * ξ j ω) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum hlam)
    have hden_pos : 0 < ∏ j ∈ Finset.range k, max 1 (fglMomentFactor lam (σ2 j ω)) :=
      Finset.prod_pos fun j _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hNk_eq : N k ω = (∏ j ∈ Finset.range k, Real.exp (lam * ξ j ω)) /
        (∏ j ∈ Finset.range k, max 1 (fglMomentFactor lam (σ2 j ω))) := by
      dsimp [N, fac]
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp only [lt_of_lt_of_le (Finset.mem_range.mp hj) hkt, ↓reduceIte]
    rw [hNk_eq]
    calc
      c = Real.exp (lam * x) / B := rfl
      _ ≤ (∏ j ∈ Finset.range k, Real.exp (lam * ξ j ω)) / B :=
        div_le_div_of_nonneg_right hnum hB_pos.le
      _ ≤ (∏ j ∈ Finset.range k, Real.exp (lam * ξ j ω)) /
          (∏ j ∈ Finset.range k, max 1 (fglMomentFactor lam (σ2 j ω))) :=
        div_le_div_of_nonneg_left
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) hden_pos (hB k hkt)
  have hmeas_le : P.real {ω | ∃ k ≤ t, x ≤ ∑ j ∈ Finset.range k, ξ j ω} ≤
      P.real {ω | ∃ n : ℕ, c ≤ N n ω} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hsub_ae.mono fun ω h ↦ h))
  refine hmeas_le.trans (hville.trans_eq ?_)
  dsimp [c, B]
  rw [one_div, inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]

/-- **Fan–Grama–Liu Hoeffding-type maximal inequality for supermartingales (Fan–Grama–Liu 2012,
Thm. 2.1)**: if `ξ : ℕ → Ω → ℝ` is a discrete-time `ℱ`-adapted supermartingale difference sequence
up to horizon `t ≥ 1` with `ξ_k ≤ 1` a.s. for `k < t`, conditional second-moment bound
`∑_{k < t} P[ξ_k ^ 2 | ℱ_k] ≤ v ^ 2` a.s. (`0 ≤ v`), and threshold `0 ≤ x ≤ t`, then
`P.real {ω | ∃ k ≤ t, x ≤ ∑ j ∈ range k, ξ_j ω} ≤ fanGramaLiuHoeffdingBound t x v`. -/
theorem measureReal_exists_sum_ge_le_fanGramaLiuHoeffdingBound [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hξ_meas : ∀ k < t, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_memLp : ∀ k < t, MemLp (ξ k) 2 P)
    (hξ_super : ∀ k < t, P[ξ k | ℱ k] ≤ᵐ[P] 0)
    (hξ_top : ∀ k < t, ∀ᵐ ω ∂P, ξ k ω ≤ 1)
    {v x : ℝ} (hv : 0 ≤ v) (hx0 : 0 ≤ x) (hxt : x ≤ (t : ℝ))
    (hvar : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range t, P[fun ω' ↦ ξ k ω' ^ 2 | ℱ k] ω ≤ v ^ 2) :
    P.real {ω | ∃ k ≤ t, x ≤ ∑ j ∈ Finset.range k, ξ j ω} ≤
      fanGramaLiuHoeffdingBound (t : ℝ) x v := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  rcases hx0.eq_or_lt with rfl | hx_pos
  · rw [fanGramaLiuHoeffdingBound_zero_x ht_pos]
    exact measureReal_le_one
  rcases hv.eq_or_lt with rfl | hv_pos
  · have h_tend0 : Tendsto (fun lam : ℝ ↦ Real.exp (-lam * x)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun lam : ℝ ↦ -lam * x) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hx_pos)).congr
          fun lam ↦ by dsimp; ring
      exact Real.tendsto_exp_atBot.comp hlin
    have hprob0 : P.real {ω | ∃ k ≤ t, x ≤ ∑ j ∈ Finset.range k, ξ j ω} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      refine ge_of_tendsto h_tend0 (eventually_atTop.2 ⟨0, fun lam hlam ↦ ?_⟩)
      have hb := fgl_fixed_tilt_maximal_bound ht hξ_meas hξ_memLp hξ_super hξ_top hvar hlam
        (x := x)
      have h0 : fglMomentFactor lam ((0 : ℝ) ^ 2 / (t : ℝ)) ^ t = 1 := by simp [fglMomentFactor]
      rw [h0, mul_one] at hb
      exact hb
    rw [hprob0]
    exact fanGramaLiuHoeffdingBound_nonneg ht_pos hx_pos.le hxt
  · rcases hxt.eq_or_lt with rfl | hxt_lt
    · have h_sub (y : ℝ) (hy_le : y ≤ (t : ℝ)) :
          P.real {ω | ∃ k ≤ t, (t : ℝ) ≤ ∑ j ∈ Finset.range k, ξ j ω} ≤
            P.real {ω | ∃ k ≤ t, y ≤ ∑ j ∈ Finset.range k, ξ j ω} :=
        measureReal_mono fun ω ⟨k, hk, hsum⟩ ↦ ⟨k, hk, hy_le.trans hsum⟩
      have h_all : ∀ n : ℕ,
          P.real {ω | ∃ k ≤ t, (t : ℝ) ≤ ∑ j ∈ Finset.range k, ξ j ω} ≤
            fanGramaLiuHoeffdingBound (t : ℝ) ((t : ℝ) - (t : ℝ) / ((n : ℝ) + 2)) v := by
        intro n
        let x' : ℝ := (t : ℝ) - (t : ℝ) / ((n : ℝ) + 2)
        have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hx'0 : 0 < x' := sub_pos.mpr (div_lt_self ht_pos hn2)
        have hx't : x' < (t : ℝ) := sub_lt_self _ (div_pos ht_pos (by positivity))
        obtain ⟨hlam, heq⟩ := fgl_optimal_tilt_eq ht_pos hx'0.le hx't hv_pos
        have hb := fgl_fixed_tilt_maximal_bound ht hξ_meas hξ_memLp hξ_super hξ_top hvar
          hlam (x := x')
        have heq' : Real.exp (-((t : ℝ) / ((t : ℝ) + v ^ 2) *
            Real.log ((t : ℝ) * (x' + v ^ 2) / (v ^ 2 * ((t : ℝ) - x')))) * x') *
            fglMomentFactor ((t : ℝ) / ((t : ℝ) + v ^ 2) *
              Real.log ((t : ℝ) * (x' + v ^ 2) / (v ^ 2 * ((t : ℝ) - x'))))
              (v ^ 2 / (t : ℝ)) ^ t =
            fanGramaLiuHoeffdingBound (t : ℝ) x' v := by
          simpa only [Real.rpow_natCast] using heq
        exact (h_sub x' hx't.le).trans (hb.trans_eq heq')
      have h_tend := tendsto_fanGramaLiuHoeffdingBound_sub ht_pos hv_pos
      rw [fanGramaLiuHoeffdingBound_self_t ht_pos]
      exact ge_of_tendsto h_tend (Eventually.of_forall h_all)
    · obtain ⟨hlam, heq⟩ := fgl_optimal_tilt_eq ht_pos hx_pos.le hxt_lt hv_pos
      have hb := fgl_fixed_tilt_maximal_bound ht hξ_meas hξ_memLp hξ_super hξ_top hvar
        hlam (x := x)
      have heq' : Real.exp (-((t : ℝ) / ((t : ℝ) + v ^ 2) *
          Real.log ((t : ℝ) * (x + v ^ 2) / (v ^ 2 * ((t : ℝ) - x)))) * x) *
          fglMomentFactor ((t : ℝ) / ((t : ℝ) + v ^ 2) *
            Real.log ((t : ℝ) * (x + v ^ 2) / (v ^ 2 * ((t : ℝ) - x))))
            (v ^ 2 / (t : ℝ)) ^ t =
          fanGramaLiuHoeffdingBound (t : ℝ) x v := by
        simpa only [Real.rpow_natCast] using heq
      exact hb.trans_eq heq'

/-- **Combined Fan–Grama–Liu and Bernstein maximal inequality**: under the hypotheses of
`measureReal_exists_sum_ge_le_fanGramaLiuHoeffdingBound`,
`P.real {ω | ∃ k ≤ t, x ≤ ∑ j ∈ range k, ξ_j ω} ≤ exp (-x ^ 2 / (2 * (v ^ 2 + x / 3)))`. -/
theorem measureReal_exists_sum_ge_le_exp_bernstein [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hξ_meas : ∀ k < t, StronglyMeasurable[ℱ (k + 1)] (ξ k))
    (hξ_memLp : ∀ k < t, MemLp (ξ k) 2 P)
    (hξ_super : ∀ k < t, P[ξ k | ℱ k] ≤ᵐ[P] 0)
    (hξ_top : ∀ k < t, ∀ᵐ ω ∂P, ξ k ω ≤ 1)
    {v x : ℝ} (hv : 0 ≤ v) (hx0 : 0 ≤ x) (hxt : x ≤ (t : ℝ))
    (hvar : ∀ᵐ ω ∂P, ∑ k ∈ Finset.range t, P[fun ω' ↦ ξ k ω' ^ 2 | ℱ k] ω ≤ v ^ 2) :
    P.real {ω | ∃ k ≤ t, x ≤ ∑ j ∈ Finset.range k, ξ j ω} ≤
      Real.exp (-x ^ 2 / (2 * (v ^ 2 + x / 3))) :=
  (measureReal_exists_sum_ge_le_fanGramaLiuHoeffdingBound ht hξ_meas hξ_memLp hξ_super hξ_top hv
    hx0 hxt hvar).trans (fanGramaLiuHoeffdingBound_le_exp_bernstein (by positivity) hx0 hxt hv)

/-- **Nontrivial witness for Fan–Grama–Liu Hoeffding bound**: on the one-step Rademacher space
`Bool` (`ξ 0 true = 1`, `ξ 0 false = -1`), at `t = 1, x = 1, v = 1`, the Fan–Grama–Liu bound equals
`1 / 2` (matching the exact tail probability `1 / 2`) and strictly improves upon the Bernstein bound
`exp (-3 / 8)`. -/
theorem exists_nontrivial_fanGramaLiuHoeffding_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (ξ : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧
      StronglyMeasurable[ℱ 1] (ξ 0) ∧
      MemLp (ξ 0) 2 P ∧
      P[ξ 0 | ℱ 0] ≤ᵐ[P] 0 ∧
      (∀ ω, ξ 0 ω ≤ 1) ∧
      (∀ᵐ ω ∂P, P[fun ω' ↦ ξ 0 ω' ^ 2 | ℱ 0] ω ≤ 1 ^ 2) ∧
      P.real {ω | ∃ k ≤ 1, (1 : ℝ) ≤ ∑ j ∈ Finset.range k, ξ j ω} = 1 / 2 ∧
      fanGramaLiuHoeffdingBound 1 1 1 = 1 / 2 ∧
      fanGramaLiuHoeffdingBound 1 1 1 < Real.exp (-(1 : ℝ) ^ 2 / (2 * ((1 : ℝ) ^ 2 + 1 / 3))) := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        by_cases hi : i = 0
        · subst hi; simp
        · by_cases hj : j = 0
          · omega
          · simp [hi, hj]
      le' := fun n ↦ by
        split_ifs
        · exact bot_le
        · exact le_top }
  let ξ : ℕ → Bool → ℝ := fun n b ↦ if n = 0 then (if b then 1 else -1) else 0
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hξ_meas : StronglyMeasurable[ℱ 1] (ξ 0) := by
    have hm : ℱ 1 = ⊤ := rfl
    rw [hm]
    exact Measurable.stronglyMeasurable Measurable.of_discrete
  have hξ_memLp : MemLp (ξ 0) 2 P :=
    MemLp.of_bound ((hξ_meas.mono (ℱ.le 1)).aestronglyMeasurable) 1
      (Eventually.of_forall fun b ↦ by cases b <;> simp [ξ])
  have h_top : ∀ b, ξ 0 b ≤ 1 := fun b ↦ by cases b <;> norm_num [ξ]
  have h_mean : ∫ b, ξ 0 b ∂P = 0 := by
    dsimp [ξ, P]
    rw [integral_bernoulliMeasure]
    norm_num
  have hξ_super : P[ξ 0 | ℱ 0] ≤ᵐ[P] 0 := by
    have hbot : ℱ 0 = ⊥ := rfl
    change P[ξ 0 | ℱ 0] ≤ᵐ[P] 0
    rw [hbot, condExp_bot (ξ 0), h_mean]
    exact Eventually.of_forall fun _ ↦ le_rfl
  have h_sq_eq : (fun b ↦ ξ 0 b ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext b; cases b <;> norm_num [ξ]
  have hvar : ∀ᵐ ω ∂P, P[fun ω' ↦ ξ 0 ω' ^ 2 | ℱ 0] ω ≤ 1 ^ 2 := by
    have hbot : ℱ 0 = ⊥ := rfl
    change ∀ᵐ ω ∂P, P[fun ω' ↦ ξ 0 ω' ^ 2 | ℱ 0] ω ≤ 1 ^ 2
    rw [hbot, h_sq_eq, condExp_const bot_le]
    exact Eventually.of_forall fun _ ↦ by norm_num
  have h_set_eq : {ω | ∃ k ≤ 1, (1 : ℝ) ≤ ∑ j ∈ Finset.range k, ξ j ω} = ({true} : Set Bool) := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hk, hsum⟩
      interval_cases k
      · simp at hsum; norm_num at hsum
      · cases b
        · simp [ξ] at hsum; norm_num at hsum
        · rfl
    · rintro rfl
      exact ⟨1, le_rfl, by simp [ξ]⟩
  have h_prob : P.real {ω | ∃ k ≤ 1, (1 : ℝ) ≤ ∑ j ∈ Finset.range k, ξ j ω} = 1 / 2 := by
    rw [h_set_eq]
    dsimp [P]
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
  have h_fgl_eq : fanGramaLiuHoeffdingBound 1 1 1 = 1 / 2 := by
    rw [fanGramaLiuHoeffdingBound_self_t zero_lt_one]
    norm_num
  have h_lt : fanGramaLiuHoeffdingBound 1 1 1 <
      Real.exp (-(1 : ℝ) ^ 2 / (2 * ((1 : ℝ) ^ 2 + 1 / 3))) := by
    rw [h_fgl_eq]
    have h_val : -(1 : ℝ) ^ 2 / (2 * ((1 : ℝ) ^ 2 + 1 / 3)) = -3 / 8 := by norm_num
    rw [h_val]
    have h1 : (-3 / 8 : ℝ) + 1 < Real.exp (-3 / 8) :=
      Real.add_one_lt_exp (by norm_num : (-3 / 8 : ℝ) ≠ 0)
    linarith
  exact ⟨P, ℱ, ξ, hP_prob, hξ_meas, hξ_memLp, hξ_super, h_top, hvar, h_prob, h_fgl_eq, h_lt⟩

end FGLSupermartingale

end ProbabilityTheory
