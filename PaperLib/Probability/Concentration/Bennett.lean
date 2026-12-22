module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Basic

import PaperLib.Probability.Concentration.SubGamma
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Bennett's Concentration Inequality and Poissonian Tail Domination

This module develops Bennett's exponential remainder `bennettPhi` and Poissonian rate function
`bennettRate`, the integral Taylor representation and monotonicity of `bennettPhi u / u ^ 2`,
Legendre–Fenchel duality on `ℝ` and `[0, ∞)`, the strict hierarchy of Bennett, sub-gamma, and
Bernstein rate functions across `(0, ∞)`, Bennett's moment-generating-function and tail bounds for
centered upper-bounded random variables and mutually independent finite sums, and sharp upper and
lower Poisson tail bounds for `ProbabilityTheory.poissonMeasure`:

- **Definitions & API**: `bennettPhi u = exp u - 1 - u` and
  `bennettRate u = (1 + u) * log (1 + u) - u` with definitional unfoldings, `@[simp, grind =]`
  evaluations at `0` and `-1`, and nonnegativity / strict positivity lemmas.
- **Analytic structure & strict rate hierarchy**:
  - integral Taylor representation
    `bennettPhi u = u ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * exp (s * u)` and monotonicity of the
    kernel integral `u ↦ ∫ s in (0 : ℝ)..1, (1 - s) * exp (s * u)`;
  - pointwise Bennett bound `bennettPhi (t * x) ≤ (x ^ 2 / b ^ 2) * bennettPhi (t * b)` and
    `exp (t * x) ≤ 1 + t * x + (bennettPhi (t * b) / b ^ 2) * x ^ 2` for `0 < b`, `0 ≤ t`,
    `x ≤ b`;
  - Legendre duality `s * u - bennettPhi s ≤ bennettRate u` for `0 ≤ u` and all `s : ℝ`, with
    unique attainment at `s = log (1 + u) ≥ 0`;
  - rate comparisons `u ^ 2 / (2 * (1 + u / 3)) ≤ bennettRate u`, strict domination
    `u ^ 2 / (2 * (1 + u / 3)) < bennettRate u` for all `0 < u`, sub-gamma domination
    `1 + u - √(1 + 2 * u) ≤ bennettRate u` and `u ^ 2 / (2 * (1 + u)) ≤ 1 + u - √(1 + 2 * u)`, and
    lower-tail quadratic comparison `u ^ 2 / 2 ≤ bennettRate (-u)` for `u ∈ [0, 1)`.
- **Bennett concentration & Poisson tails**:
  - single-variable integrability and MGF bounds `mgf X μ t ≤ 1 + (bennettPhi (t * b) / b ^ 2) *
    ∫ ω, X ω ^ 2 ∂μ ≤ exp ((bennettPhi (t * b) / b ^ 2) * ∫ ω, X ω ^ 2 ∂μ)` across all `t ≥ 0`;
  - independent-sum MGF bound, one-sided upper-tail bound
    `μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤ exp (-(v / b ^ 2) * bennettRate (b * ε / v))`, Bernstein
    comparison (including strict exponential improvement for `0 < ε`), zero-variance vanishing for
    `v = 0` and `0 < ε`, and two-sided Bennett bound under `|X i| ≤ b` a.e.;
  - Poisson upper-tail bound `(poissonMeasure r).real {k : ℕ | t ≤ (k : ℝ) - (r : ℝ)} ≤
    exp (-(r : ℝ) * bennettRate (t / (r : ℝ)))` (`0 < r`, `0 ≤ t`), lower-tail bounds on `[0, r)`,
    exact singleton-zero evaluation `(poissonMeasure r).real {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -(r : ℝ)}
    = exp (-(r : ℝ))`, and non-vacuity witnesses on `rademacherMeasure` (`ℝ`) and
    `poissonMeasure 1` (`ℕ`).

## Main declarations

- `ProbabilityTheory.bennettPhi`,
  `ProbabilityTheory.bennettRate`: Bennett exponential remainder and Poissonian rate function.
- `ProbabilityTheory.bennettPhi_eq_sq_mul_intervalIntegral`,
  `ProbabilityTheory.monotone_intervalIntegral_bennettKernel`,
  `ProbabilityTheory.bennettPhi_mul_le_div_sq_mul_bennettPhi`,
  `ProbabilityTheory.exp_mul_le_one_add_mul_add_bennettPhi`: integral representation and pointwise
  Bennett quadratic bound.
- `ProbabilityTheory.mul_sub_bennettPhi_le_bennettRate`,
  `ProbabilityTheory.mul_sub_bennettPhi_log_one_add`,
  `ProbabilityTheory.bernstein_rate_le_bennettRate`,
  `ProbabilityTheory.bernstein_rate_lt_bennettRate`,
  `ProbabilityTheory.sub_sqrt_le_bennettRate`,
  `ProbabilityTheory.sq_div_two_mul_one_add_le_sub_sqrt`,
  `ProbabilityTheory.sq_div_two_le_bennettRate_neg`: Legendre duality and rate-function hierarchy.
- `ProbabilityTheory.mgf_le_one_add_bennettPhi_of_ae_le`,
  `ProbabilityTheory.mgf_le_exp_bennettPhi_of_ae_le`: single-variable Bennett MGF bounds.
- `ProbabilityTheory.iIndepFun.mgf_sum_le_exp_bennettPhi`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_bennettRate`,
  `ProbabilityTheory.exp_neg_bennettRate_le_exp_neg_bernstein`,
  `ProbabilityTheory.exp_neg_bennettRate_lt_exp_neg_bernstein`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero`,
  `ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate`: independent-sum
  Bennett concentration inequalities.
- `ProbabilityTheory.poissonMeasure_real_sub_ge_le`,
  `ProbabilityTheory.poissonMeasure_real_sub_le_neg_le_exp_bennettRate`,
  `ProbabilityTheory.poissonMeasure_real_sub_le_neg_le_exp_sq`,
  `ProbabilityTheory.poissonMeasure_real_sub_le_neg_self`,
  `ProbabilityTheory.exists_nontrivial_bennett_and_poisson_witness`: Poisson tail bounds and
  non-vacuity witnesses.
-/

public section

open MeasureTheory Real Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Bennett exponential remainder and Poissonian rate function -/

section Definitions

/-- Second-order exponential Taylor remainder `bennettPhi u = exp u - 1 - u` on `ℝ`. -/
noncomputable def bennettPhi (u : ℝ) : ℝ :=
  Real.exp u - 1 - u

/-- Definitional unfolding of `bennettPhi`. -/
theorem bennettPhi_def (u : ℝ) : bennettPhi u = Real.exp u - 1 - u := by
  rfl

/-- `bennettPhi` vanishes at `0`. -/
@[simp, grind =]
theorem bennettPhi_zero : bennettPhi 0 = 0 := by
  simp [bennettPhi_def]

/-- `bennettPhi u` is nonnegative for every `u : ℝ`. -/
theorem bennettPhi_nonneg (u : ℝ) : 0 ≤ bennettPhi u := by
  rw [bennettPhi_def]
  linarith [Real.add_one_le_exp u]

/-- `bennettPhi u` is strictly positive whenever `u ≠ 0`. -/
theorem bennettPhi_pos {u : ℝ} (hu : u ≠ 0) : 0 < bennettPhi u := by
  rw [bennettPhi_def]
  linarith [Real.add_one_lt_exp hu]

/-- `bennettPhi u = 0` holds if and only if `u = 0`. -/
@[simp, grind =]
theorem bennettPhi_eq_zero_iff {u : ℝ} : bennettPhi u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bennettPhi_zero⟩
  by_contra hne
  exact (bennettPhi_pos hne).ne' h

/-- Bennett–Poisson rate function `bennettRate u = (1 + u) * log (1 + u) - u`, giving the
Legendre–Fenchel dual of `bennettPhi` on `(-1, ∞)` and taking the continuous boundary value `1` at
`u = -1`. -/
noncomputable def bennettRate (u : ℝ) : ℝ :=
  (1 + u) * Real.log (1 + u) - u

/-- Definitional unfolding of `bennettRate`. -/
theorem bennettRate_def (u : ℝ) : bennettRate u = (1 + u) * Real.log (1 + u) - u := by
  rfl

/-- `bennettRate` vanishes at `0`. -/
@[simp, grind =]
theorem bennettRate_zero : bennettRate 0 = 0 := by
  simp [bennettRate_def]

/-- `bennettRate` takes the boundary value `1` at `-1`. -/
@[simp, grind =]
theorem bennettRate_neg_one : bennettRate (-1) = 1 := by
  simp [bennettRate_def]

/-- For every `u > -1`, `bennettRate u` is nonnegative. -/
theorem bennettRate_nonneg_of_gt_neg_one {u : ℝ} (hu : -1 < u) : 0 ≤ bennettRate u := by
  have h1u : 0 < 1 + u := by linarith
  have hlog : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hlog
  have hmul : -(1 + u) * Real.log (1 + u) ≤ 1 - (1 + u) := by
    have hstep := mul_le_mul_of_nonneg_left hlog h1u.le
    have hcancel : (1 + u) * ((1 + u)⁻¹ - 1) = 1 - (1 + u) := by
      field_simp [h1u.ne']
    linarith
  rw [bennettRate_def]
  linarith

/-- For every `u ≥ 0`, `bennettRate u` is nonnegative. -/
theorem bennettRate_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ bennettRate u :=
  bennettRate_nonneg_of_gt_neg_one (by linarith)

/-- For every `u > 0`, `bennettRate u` is strictly positive. -/
theorem bennettRate_pos {u : ℝ} (hu : 0 < u) : 0 < bennettRate u := by
  have h1u : 0 < 1 + u := by linarith
  have hs_pos : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
  have hphi_pos : 0 < bennettPhi (-Real.log (1 + u)) :=
    bennettPhi_pos (neg_ne_zero.mpr hs_pos.ne')
  have hid : bennettRate u = (1 + u) * bennettPhi (-Real.log (1 + u)) := by
    rw [bennettRate_def, bennettPhi_def, Real.exp_neg, Real.exp_log h1u]
    field_simp [h1u.ne']
    ring
  rw [hid]
  exact mul_pos h1u hphi_pos

end Definitions

/-! ### Integral representation, Legendre duality, and strict rate hierarchy -/

section AnalyticLemmas

/-- Integral Taylor representation of `bennettPhi`:
`bennettPhi u = u ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * exp (s * u)` for all `u : ℝ`. -/
theorem bennettPhi_eq_sq_mul_intervalIntegral (u : ℝ) :
    bennettPhi u = u ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * u) := by
  let F : ℝ → ℝ := fun s ↦ ((1 - s) * u + 1) * Real.exp (s * u)
  let f' : ℝ → ℝ := fun s ↦ u ^ 2 * ((1 - s) * Real.exp (s * u))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (f' s) s := by
    intro s _hs
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * u + 1) (-u) s := by
      simpa using (((hasDerivAt_id s).const_sub 1).mul_const u).add_const 1
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * u)) (u * Real.exp (s * u)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).mul_const u).exp
    convert h1.mul h2 using 1
    dsimp only [f']
    ring
  have hint : IntervalIntegrable f' volume (0 : ℝ) 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    dsimp only [f']
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  dsimp only [f', F] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [bennettPhi_def, hftc]
  simp only [sub_self, zero_mul, zero_add, Real.exp_zero, mul_one, sub_zero, one_mul]
  ring

/-- The kernel integral `u ↦ ∫ s in (0 : ℝ)..1, (1 - s) * exp (s * u)` is nondecreasing on `ℝ`. -/
theorem monotone_intervalIntegral_bennettKernel :
    Monotone (fun u : ℝ ↦ ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * u)) := by
  intro u₁ u₂ hu
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1) fun s hs ↦ ?_
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hs0)) hs1

/-- Pointwise Bennett remainder inequality: for `0 < b`, `0 ≤ t`, and `x ≤ b`,
`bennettPhi (t * x) ≤ (x ^ 2 / b ^ 2) * bennettPhi (t * b)`. -/
theorem bennettPhi_mul_le_div_sq_mul_bennettPhi {b t x : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (hx : x ≤ b) :
    bennettPhi (t * x) ≤ (x ^ 2 / b ^ 2) * bennettPhi (t * b) := by
  have hmono := monotone_intervalIntegral_bennettKernel (mul_le_mul_of_nonneg_left hx ht)
  rw [bennettPhi_eq_sq_mul_intervalIntegral (t * x), bennettPhi_eq_sq_mul_intervalIntegral (t * b)]
  calc
    (t * x) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (t * x))
      ≤ (t * x) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (t * b)) :=
        mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
    _ = (x ^ 2 / b ^ 2) *
          ((t * b) ^ 2 * ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (t * b))) := by
        set I : ℝ := ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (t * b))
        field_simp [hb.ne']

/-- Pointwise Bennett exponential majorant: for `0 < b`, `0 ≤ t`, and `x ≤ b`,
`exp (t * x) ≤ 1 + t * x + (bennettPhi (t * b) / b ^ 2) * x ^ 2`. -/
theorem exp_mul_le_one_add_mul_add_bennettPhi {b t x : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (hx : x ≤ b) :
    Real.exp (t * x) ≤ 1 + t * x + (bennettPhi (t * b) / b ^ 2) * x ^ 2 := by
  have hphi := bennettPhi_mul_le_div_sq_mul_bennettPhi hb ht hx
  rw [bennettPhi_def] at hphi
  have hrew : (x ^ 2 / b ^ 2) * bennettPhi (t * b) = (bennettPhi (t * b) / b ^ 2) * x ^ 2 := by
    ring
  linarith

/-- Exact Legendre–Fenchel identity for `bennettPhi`: for every `u > -1` and `s : ℝ`,
`bennettRate u - (s * u - bennettPhi s) = (1 + u) * bennettPhi (s - log (1 + u))`. -/
theorem mul_sub_bennettPhi_eq_bennettRate_sub {u : ℝ} (hu : -1 < u) (s : ℝ) :
    bennettRate u - (s * u - bennettPhi s) =
      (1 + u) * bennettPhi (s - Real.log (1 + u)) := by
  have h1u : 0 < 1 + u := by linarith
  rw [bennettRate_def, bennettPhi_def, bennettPhi_def, Real.exp_sub, Real.exp_log h1u]
  field_simp [h1u.ne']
  ring

/-- **Legendre–Fenchel duality for `bennettPhi` and `bennettRate`**: for `0 ≤ u` and all `s : ℝ`,
`s * u - bennettPhi s ≤ bennettRate u`. -/
theorem mul_sub_bennettPhi_le_bennettRate {u : ℝ} (hu : 0 ≤ u) (s : ℝ) :
    s * u - bennettPhi s ≤ bennettRate u := by
  have hdiff := mul_sub_bennettPhi_eq_bennettRate_sub (by linarith : -1 < u) s
  have hnonneg : 0 ≤ (1 + u) * bennettPhi (s - Real.log (1 + u)) :=
    mul_nonneg (by linarith) (bennettPhi_nonneg _)
  linarith

/-- At the optimal tilt `s = log (1 + u)` (`u > -1`), `s * u - bennettPhi s` equals
`bennettRate u`. -/
@[simp, grind =]
theorem mul_sub_bennettPhi_log_one_add {u : ℝ} (hu : -1 < u) :
    Real.log (1 + u) * u - bennettPhi (Real.log (1 + u)) = bennettRate u := by
  have hdiff := mul_sub_bennettPhi_eq_bennettRate_sub hu (Real.log (1 + u))
  simp only [sub_self, bennettPhi_zero, mul_zero] at hdiff
  linarith

/-- Unique attainment in Legendre–Fenchel duality: for `u > -1` and `s : ℝ`,
`s * u - bennettPhi s = bennettRate u` holds if and only if `s = log (1 + u)`. -/
theorem mul_sub_bennettPhi_eq_bennettRate_iff {u : ℝ} (hu : -1 < u) {s : ℝ} :
    s * u - bennettPhi s = bennettRate u ↔ s = Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hdiff := mul_sub_bennettPhi_eq_bennettRate_sub hu s
  refine ⟨fun heq ↦ ?_, fun hs ↦ hs ▸ mul_sub_bennettPhi_log_one_add hu⟩
  have hprod : (1 + u) * bennettPhi (s - Real.log (1 + u)) = 0 := by linarith
  have hphi : bennettPhi (s - Real.log (1 + u)) = 0 :=
    (mul_eq_zero.mp hprod).resolve_left h1u.ne'
  exact sub_eq_zero.mp (bennettPhi_eq_zero_iff.mp hphi)

private lemma hasDerivAt_bennettRate {u : ℝ} (hu : -1 < u) :
    HasDerivAt bennettRate (Real.log (1 + u)) u := by
  have h1u : 0 < 1 + u := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by
    simpa using (hasDerivAt_id u).const_add 1
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u :=
    h1.log h1u.ne'
  have hprod : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x))
      (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u))) u :=
    h1.mul hlog
  have hsub : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x) - x)
      (1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u)) - 1) u :=
    HasDerivAt.sub hprod (hasDerivAt_id u)
  have hfn : bennettRate = fun x : ℝ ↦ (1 + x) * Real.log (1 + x) - x := by
    ext x
    exact bennettRate_def x
  have hval : 1 * Real.log (1 + u) + (1 + u) * (1 / (1 + u)) - 1 = Real.log (1 + u) := by
    field_simp [h1u.ne']
    ring
  rw [hfn, ← hval]
  exact hsub

/-- **Strict domination of `bennettRate` over Bernstein's rate function**: for every `u > 0`,
`u ^ 2 / (2 * (1 + u / 3)) < bennettRate u`. -/
theorem bernstein_rate_lt_bennettRate {u : ℝ} (hu : 0 < u) :
    u ^ 2 / (2 * (1 + u / 3)) < bennettRate u := by
  let B : ℝ → ℝ := fun x ↦ (3 / 2 : ℝ) * (x - 3 + 9 / (3 + x))
  let D : ℝ → ℝ := fun x ↦ bennettRate x - B x
  let D1 : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (3 / 2 : ℝ) * (1 - 9 / (3 + x) ^ 2)
  have hB_eq : B u = u ^ 2 / (2 * (1 + u / 3)) := by
    have h3u : 3 + u ≠ 0 := by linarith
    have hden : 2 * (1 + u / 3) ≠ 0 := by linarith
    dsimp only [B]
    field_simp [h3u, hden]
    ring
  have hD_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt D (D1 x) x := by
    intro x hx
    have h3x : (3 + x : ℝ) ≠ 0 := by linarith
    have h1 : HasDerivAt (fun y : ℝ ↦ 3 + y) 1 x := by
      simpa using (hasDerivAt_id x).const_add 3
    have hinv : HasDerivAt (fun y : ℝ ↦ (3 + y)⁻¹) (-1 / (3 + x) ^ 2) x :=
      h1.inv h3x
    have h9 : HasDerivAt (fun y : ℝ ↦ 9 / (3 + y)) (-9 / (3 + x) ^ 2) x := by
      have hmul : HasDerivAt (fun y : ℝ ↦ 9 * (3 + y)⁻¹) (9 * (-1 / (3 + x) ^ 2)) x :=
        hinv.const_mul 9
      have hfn : (fun y : ℝ ↦ 9 * (3 + y)⁻¹) = fun y : ℝ ↦ 9 / (3 + y) := by
        ext y
        rw [div_eq_mul_inv]
      have hval : 9 * (-1 / (3 + x) ^ 2) = -9 / (3 + x) ^ 2 := by ring
      rwa [hfn, hval] at hmul
    have hB_d : HasDerivAt B ((3 / 2 : ℝ) * (1 - 9 / (3 + x) ^ 2)) x := by
      have hinner : HasDerivAt (fun y : ℝ ↦ y - 3 + 9 / (3 + y)) (1 - 9 / (3 + x) ^ 2) x := by
        have hadd := HasDerivAt.add ((hasDerivAt_id x).sub_const 3) h9
        have hval : 1 + -9 / (3 + x) ^ 2 = 1 - 9 / (3 + x) ^ 2 := by ring
        rwa [hval] at hadd
      exact hinner.const_mul (3 / 2)
    exact HasDerivAt.sub (hasDerivAt_bennettRate (by linarith)) hB_d
  have hD1_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt D1 (x ^ 2 * (x + 9) / ((1 + x) * (3 + x) ^ 3)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith
    have h3x : 0 < 3 + x := by linarith
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add 1).log h1x.ne'
    have hsq : HasDerivAt (fun y : ℝ ↦ (3 + y) ^ 2) (2 * (3 + x)) x := by
      have h3 : HasDerivAt (fun y : ℝ ↦ 3 + y) 1 x := (hasDerivAt_id x).const_add 3
      have hval : 1 * (3 + x) + (3 + x) * 1 = 2 * (3 + x) := by ring
      have hmul := HasDerivAt.mul h3 h3
      rw [hval] at hmul
      exact hmul.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply]; ring)
    have hinv2 : HasDerivAt (fun y : ℝ ↦ ((3 + y) ^ 2)⁻¹)
        (-(2 * (3 + x)) / ((3 + x) ^ 2) ^ 2) x :=
      hsq.inv (pow_ne_zero 2 h3x.ne')
    have hrat : HasDerivAt (fun y : ℝ ↦ (3 / 2 : ℝ) * (1 - 9 / (3 + y) ^ 2))
        (27 / (3 + x) ^ 3) x := by
      have h9 : HasDerivAt (fun y : ℝ ↦ 9 * ((3 + y) ^ 2)⁻¹)
          (9 * (-(2 * (3 + x)) / ((3 + x) ^ 2) ^ 2)) x := hinv2.const_mul 9
      have hsub := HasDerivAt.sub (hasDerivAt_const x (1 : ℝ)) h9
      have hval : (3 / 2 : ℝ) * (0 - 9 * (-(2 * (3 + x)) / ((3 + x) ^ 2) ^ 2)) =
          27 / (3 + x) ^ 3 := by
        field_simp [h3x.ne']
        ring
      have hmul := hsub.const_mul (3 / 2 : ℝ)
      rw [hval] at hmul
      exact hmul.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.sub_apply]; ring)
    have hsub := HasDerivAt.sub hlog hrat
    have hval : 1 / (1 + x) - 27 / (3 + x) ^ 3 =
        x ^ 2 * (x + 9) / ((1 + x) * (3 + x) ^ 3) := by
      field_simp [h1x.ne', h3x.ne']
      ring
    rwa [hval] at hsub
  have hD1_cont : ContinuousOn D1 (Ici 0) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.log (by fun_prop) fun x (hx : 0 ≤ x) ↦ by linarith
    · refine continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.div
        (by fun_prop) fun x (hx : 0 ≤ x) ↦ pow_ne_zero 2 (by linarith)))
  have hD1_mono : StrictMonoOn D1 (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hD1_cont ?_
    rw [interior_Ici]
    intro x (hx : 0 < x)
    rw [(hD1_deriv x hx).deriv]
    positivity
  have hD1_zero : D1 0 = 0 := by
    dsimp only [D1]
    norm_num
  have hD_cont : ContinuousOn D (Ici 0) :=
    fun x (hx : 0 ≤ x) ↦ (hD_deriv x hx).continuousAt.continuousWithinAt
  have hD_mono : StrictMonoOn D (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hD_cont ?_
    rw [interior_Ici]
    intro x (hx : 0 < x)
    rw [(hD_deriv x hx.le).deriv]
    have hgt := hD1_mono (le_rfl : (0 : ℝ) ∈ Ici 0) (le_of_lt hx) hx
    rwa [hD1_zero] at hgt
  have hD_zero : D 0 = 0 := by
    dsimp only [D, B]
    rw [bennettRate_zero]
    norm_num
  have hpos : 0 < D u := by
    have hgt := hD_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hu.le hu
    rwa [hD_zero] at hgt
  dsimp only [D] at hpos
  linarith [hB_eq]

/-- **Bernstein rate comparison**: for every `u ≥ 0`,
`u ^ 2 / (2 * (1 + u / 3)) ≤ bennettRate u`. -/
theorem bernstein_rate_le_bennettRate {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u / 3)) ≤ bennettRate u := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · exact (bernstein_rate_lt_bennettRate hu_pos).le

/-- Elementary comparison `u ^ 2 / (2 * (1 + u)) ≤ u ^ 2 / (2 * (1 + u / 3))` for `0 ≤ u`. -/
theorem sq_div_two_mul_one_add_le_bernstein_rate {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u)) ≤ u ^ 2 / (2 * (1 + u / 3)) := by
  have hden : 0 < 2 * (1 + u / 3) := by positivity
  exact div_le_div_of_nonneg_left (sq_nonneg u) hden (by linarith)

/-- Rational lower bound for the sub-gamma dual rate `1 + u - √(1 + 2 * u)` on `[0, ∞)`:
`u ^ 2 / (2 * (1 + u)) ≤ 1 + u - √(1 + 2 * u)`. -/
theorem sq_div_two_mul_one_add_le_sub_sqrt {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u)) ≤ 1 + u - √(1 + 2 * u) := by
  simpa [subGammaRate_def] using div_le_subGammaRate hu

/-- **Sub-gamma rate comparison**: for every `u ≥ 0`,
`1 + u - √(1 + 2 * u) ≤ bennettRate u`. -/
theorem sub_sqrt_le_bennettRate {u : ℝ} (hu : 0 ≤ u) :
    1 + u - √(1 + 2 * u) ≤ bennettRate u := by
  let G : ℝ → ℝ := fun x ↦ bennettRate x - (1 + x - √(1 + 2 * x))
  have hG_deriv : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt G (Real.log (1 + x) - (1 - 1 / √(1 + 2 * x))) x := by
    intro x hx
    have h2x : 0 < 1 + 2 * x := by linarith
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 + 2 * y) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).const_add 1
    have hsqrt : HasDerivAt (fun y : ℝ ↦ √(1 + 2 * y)) (1 / √(1 + 2 * x)) x := by
      have hcomp := (Real.hasDerivAt_sqrt h2x.ne').comp x hlin
      have hfn : ((fun z : ℝ ↦ √z) ∘ fun y : ℝ ↦ 1 + 2 * y) = fun y : ℝ ↦ √(1 + 2 * y) := rfl
      have hsq_pos : 0 < √(1 + 2 * x) := Real.sqrt_pos.mpr h2x
      have hval : 1 / (2 * √(1 + 2 * x)) * 2 = 1 / √(1 + 2 * x) := by
        field_simp [hsq_pos.ne']
      rwa [hfn, hval] at hcomp
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y - √(1 + 2 * y)) (1 - 1 / √(1 + 2 * x)) x := by
      have h1y : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      exact HasDerivAt.sub h1y hsqrt
    exact HasDerivAt.sub (hasDerivAt_bennettRate (by linarith)) h1
  have hG_cont : ContinuousOn G (Ici 0) :=
    fun x (hx : 0 ≤ x) ↦ (hG_deriv x hx).continuousAt.continuousWithinAt
  have hG_diff : DifferentiableOn ℝ G (interior (Ici 0)) := by
    rw [interior_Ici]
    exact fun x (hx : 0 < x) ↦ (hG_deriv x hx.le).differentiableAt.differentiableWithinAt
  have hG_mono : MonotoneOn G (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hG_cont hG_diff ?_
    rw [interior_Ici]
    intro x (hx : 0 < x)
    rw [(hG_deriv x hx.le).deriv]
    set w : ℝ := √(1 + 2 * x)
    have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
    have hw_sq : w ^ 2 = 1 + 2 * x := Real.sq_sqrt (by linarith)
    have hw_le : w ≤ 1 + x := by nlinarith [sq_nonneg (w - 1)]
    have hlog_mono : Real.log w ≤ Real.log (1 + x) := Real.log_le_log hw_pos hw_le
    have hlog_inv : 1 - 1 / w ≤ Real.log w := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hw_pos)
      rw [Real.log_inv] at h
      rw [one_div]
      linarith
    linarith
  have hG_zero : G 0 = 0 := by
    dsimp only [G]
    rw [bennettRate_zero]
    simp
  have hnn : 0 ≤ G u := by
    have hle := hG_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
    rwa [hG_zero] at hle
  dsimp only [G] at hnn
  linarith

/-- Lower-tail quadratic comparison for `bennettRate`: for every `u ∈ [0, 1)`,
`u ^ 2 / 2 ≤ bennettRate (-u)`. -/
theorem sq_div_two_le_bennettRate_neg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    u ^ 2 / 2 ≤ bennettRate (-u) := by
  let F : ℝ → ℝ := fun x ↦ bennettRate (-x) - x ^ 2 / 2
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (-Real.log (1 - x) - x) x := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id x).neg
    have hrate : HasDerivAt (fun y : ℝ ↦ bennettRate (-y)) (-Real.log (1 - x)) x := by
      have hcomp := (hasDerivAt_bennettRate (u := -x) (by linarith [hx.2])).comp x hneg
      have hfn : (bennettRate ∘ fun y : ℝ ↦ -y) = fun y : ℝ ↦ bennettRate (-y) := rfl
      have hval : Real.log (1 + -x) * -1 = -Real.log (1 - x) := by
        rw [← sub_eq_add_neg]
        ring
      rwa [hfn, hval] at hcomp
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      have hval : (1 * id x + id x * 1) / 2 = x := by simp only [id_eq]; ring
      have hdiv := (HasDerivAt.mul (hasDerivAt_id x) (hasDerivAt_id x)).div_const 2
      rw [hval] at hdiv
      exact hdiv.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply, id_eq]; ring)
    exact HasDerivAt.sub hrate hsq
  have hF_cont : ContinuousOn F (Icc 0 u) := by
    intro x hx
    have hx1 : x < 1 := hx.2.trans_lt hu1
    have h1x : (1 + -x : ℝ) ≠ 0 := by linarith
    dsimp only [F, bennettRate]
    refine ContinuousAt.continuousWithinAt ?_
    exact (((continuousAt_const.add continuousAt_neg).mul
      ((continuousAt_const.add continuousAt_neg).log h1x)).sub continuousAt_neg).sub
      ((continuousAt_id.pow 2).div_const 2)
  have hF_diff : DifferentiableOn ℝ F (interior (Icc 0 u)) := by
    rw [interior_Icc]
    intro x hx
    exact (hF_deriv x ⟨hx.1, hx.2.trans_le hu1.le⟩).differentiableAt.differentiableWithinAt
  have hF_mono : MonotoneOn F (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hF_cont hF_diff ?_
    rw [interior_Icc]
    intro x hx
    have hx1 : x < 1 := hx.2.trans_le hu1.le
    rw [(hF_deriv x ⟨hx.1, hx1⟩).deriv]
    have hlog := Real.log_le_sub_one_of_pos (sub_pos.mpr hx1)
    linarith
  have hF_zero : F 0 = 0 := by
    dsimp only [F]
    simp
  have hle := hF_mono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  rw [hF_zero] at hle
  dsimp only [F] at hle
  linarith

end AnalyticLemmas

/-! ### Single-variable and independent-sum Bennett inequalities -/

section SingleVariableBennett

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- **Single-variable linear Bennett MGF bound**: if `X ∈ L²(μ)` on a probability space has
expectation `0` and satisfies `X ≤ b` almost everywhere (`0 < b`), then for all `t ≥ 0`,
`mgf X μ t ≤ 1 + (bennettPhi (t * b) / b ^ 2) * ∫ ω, X ω ^ 2 ∂μ`. -/
theorem mgf_le_one_add_bennettPhi_of_ae_le (hX : MemLp X 2 μ) (hmean : μ[X] = 0) {b t : ℝ}
    (hb : ∀ᵐ ω ∂μ, X ω ≤ b) (hb_pos : 0 < b) (ht : 0 ≤ t) :
    mgf X μ t ≤ 1 + (bennettPhi (t * b) / b ^ 2) * ∫ ω, X ω ^ 2 ∂μ := by
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  set k : ℝ := bennettPhi (t * b) / b ^ 2
  have hpt : ∀ᵐ ω ∂μ, Real.exp (t * X ω) ≤ 1 + t * X ω + k * X ω ^ 2 := by
    filter_upwards [hb] with ω hω
    exact exp_mul_le_one_add_mul_add_bennettPhi hb_pos ht hω
  have hint1 : Integrable (fun ω ↦ 1 + t * X ω) μ := (integrable_const 1).add (hXi.const_mul t)
  have hint : Integrable (fun ω ↦ 1 + t * X ω + k * X ω ^ 2) μ := hint1.add (hX2.const_mul k)
  calc
    mgf X μ t ≤ ∫ ω, (1 + t * X ω + k * X ω ^ 2) ∂μ :=
      integral_mono_ae (integrable_exp_mul_of_le t b ht hX.aemeasurable hb) hint hpt
    _ = 1 + k * ∫ ω, X ω ^ 2 ∂μ := by
      rw [integral_add hint1 (hX2.const_mul k),
        integral_add (integrable_const 1) (hXi.const_mul t), integral_const_mul,
        integral_const_mul, hmean]
      simp

/-- **Single-variable exponential Bennett MGF bound**: if `X ∈ L²(μ)` on a probability space has
expectation `0` and satisfies `X ≤ b` almost everywhere (`0 < b`), then for all `t ≥ 0`,
`mgf X μ t ≤ exp ((bennettPhi (t * b) / b ^ 2) * ∫ ω, X ω ^ 2 ∂μ)`. -/
theorem mgf_le_exp_bennettPhi_of_ae_le (hX : MemLp X 2 μ) (hmean : μ[X] = 0) {b t : ℝ}
    (hb : ∀ᵐ ω ∂μ, X ω ≤ b) (hb_pos : 0 < b) (ht : 0 ≤ t) :
    mgf X μ t ≤ Real.exp ((bennettPhi (t * b) / b ^ 2) * ∫ ω, X ω ^ 2 ∂μ) :=
  (mgf_le_one_add_bennettPhi_of_ae_le hX hmean hb hb_pos ht).trans
    (by linarith [Real.add_one_le_exp ((bennettPhi (t * b) / b ^ 2) * ∫ ω, X ω ^ 2 ∂μ)])

end SingleVariableBennett

section ExponentialRateComparison

/-- For `0 < b`, `0 < v`, and `0 < ε`, Bennett's exponential tail bound is strictly smaller than
Bernstein's exponential tail bound. -/
theorem exp_neg_bennettRate_lt_exp_neg_bernstein {b v ε : ℝ} (hb : 0 < b) (hv : 0 < v)
    (hε : 0 < ε) :
    Real.exp (-(v / b ^ 2) * bennettRate (b * ε / v)) <
      Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  have hu : 0 < b * ε / v := by positivity
  have hrate := mul_lt_mul_of_pos_left (bernstein_rate_lt_bennettRate hu)
    (by positivity : 0 < v / b ^ 2)
  have halg : (v / b ^ 2) * ((b * ε / v) ^ 2 / (2 * (1 + (b * ε / v) / 3))) =
      ε ^ 2 / (2 * (v + b * ε / 3)) := by
    have hden1 : 2 * (1 + b * ε / v / 3) ≠ 0 := by positivity
    have hden2 : 2 * (v + b * ε / 3) ≠ 0 := by positivity
    field_simp [hb.ne', hv.ne', hden1, hden2]
  rw [halg] at hrate
  exact Real.exp_lt_exp.mpr (by rw [neg_div, neg_mul]; linarith)

/-- For `0 < b`, `0 < v`, and `0 ≤ ε`, Bennett's tail exponent dominates Bernstein's tail
exponent: `exp (-(v / b ^ 2) * bennettRate (b * ε / v)) ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
theorem exp_neg_bennettRate_le_exp_neg_bernstein {b v ε : ℝ} (hb : 0 < b) (hv : 0 < v)
    (hε : 0 ≤ ε) :
    Real.exp (-(v / b ^ 2) * bennettRate (b * ε / v)) ≤
      Real.exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp
  · exact (exp_neg_bennettRate_lt_exp_neg_bernstein hb hv hε_pos).le

end ExponentialRateComparison

namespace iIndepFun

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → ℝ}

/-- **Bennett's moment-generating-function bound for independent sums**: if `(X i)` is a mutually
independent family on `(Ω, μ)` and for each `i ∈ s`, `X i ∈ L²(μ)` has mean `0` and `X i ≤ b`
almost everywhere (`0 < b`), then for all `t ≥ 0`,
`mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤
  exp (((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) / b ^ 2) * bennettPhi (t * b))`. -/
theorem mgf_sum_le_exp_bennettPhi (h_indep : iIndepFun X μ) {s : Finset ι} {b t : ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (hb_pos : 0 < b) (ht : 0 ≤ t) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤
      Real.exp (((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) / b ^ 2) * bennettPhi (t * b)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hprod : mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t = ∏ i ∈ s, mgf (X i) μ t :=
    h_indep.mgf_sum_of_aemeasurable fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable
  have hexp_eq : ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) / b ^ 2) * bennettPhi (t * b) =
      ∑ i ∈ s, (bennettPhi (t * b) / b ^ 2) * ∫ ω, X i ω ^ 2 ∂μ := by
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _hi ↦ ?_
    ring
  rw [hprod, hexp_eq, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _i _hi ↦ mgf_nonneg)
    (fun i hi ↦ mgf_le_exp_bennettPhi_of_ae_le (hX i hi) (hmean i hi) (hb i hi) hb_pos ht)

/-- **Bennett's one-sided upper-tail concentration inequality**: for mutually independent centered
`L²(μ)` variables `(X i)_{i ∈ s}` satisfying `X i ≤ b` a.e. (`0 < b`) with positive variance sum
`0 < v` (`v = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ`), and every `ε ≥ 0`,
`μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤ exp (-(v / b ^ 2) * bennettRate (b * ε / v))`. -/
theorem measureReal_sum_ge_le_exp_bennettRate (h_indep : iIndepFun X μ) {s : Finset ι} {b ε : ℝ}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (hb_pos : 0 < b)
    (hv : 0 < ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (-((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) / b ^ 2) *
        bennettRate (b * ε / ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set v : ℝ := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
  set u : ℝ := b * ε / v
  have hu : 0 ≤ u := by positivity
  set t : ℝ := Real.log (1 + u) / b
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by linarith)) hb_pos.le
  have hS_le : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω ≤ s.card * b := by
    filter_upwards [(Filter.eventually_all_finset s).2 hb] with ω hω
    simpa using Finset.sum_le_card_nsmul s (fun i ↦ X i ω) b hω
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) μ :=
    Finset.aemeasurable_fun_sum s fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable
  calc
    μ.real {ω | ε ≤ ∑ i ∈ s, X i ω}
      ≤ Real.exp (-t * ε) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t :=
        measure_ge_le_exp_mul_mgf ε ht (integrable_exp_mul_of_le t _ ht hS_meas hS_le)
    _ ≤ Real.exp (-t * ε) * Real.exp ((v / b ^ 2) * bennettPhi (t * b)) := by
        gcongr
        exact h_indep.mgf_sum_le_exp_bennettPhi hX hmean hb hb_pos ht
    _ = Real.exp (-(v / b ^ 2) * bennettRate u) := by
        rw [← Real.exp_add]
        congr 1
        have htb : t * b = Real.log (1 + u) := div_mul_cancel₀ _ hb_pos.ne'
        have hte : t * ε = (v / b ^ 2) * (Real.log (1 + u) * u) := by
          dsimp only [t, u]
          field_simp [hb_pos.ne', hv.ne']
        have hdual := mul_sub_bennettPhi_log_one_add (u := u) (by linarith)
        rw [htb, neg_mul, hte, ← hdual]
        ring

/-- Degenerate zero-variance companion to Bennett's inequality: if `∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ = 0`
and `0 < ε`, then `μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} = 0`. -/
theorem measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero (h_indep : iIndepFun X μ)
    {s : Finset ι} {ε : ℝ} (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ = 0) (hε : 0 < ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} = 0 := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hzero : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω = 0 :=
    ((TauCeti.sum_integral_sq_eq_zero_iff fun i hi ↦ (hX i hi).integrable_sq).1 hv).mono
      fun _ h ↦ Finset.sum_eq_zero h
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hzero)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

/-- **Two-sided Bennett concentration inequality**: if `(X i)` is mutually independent on `(Ω, μ)`,
and for each `i ∈ s`, `X i` is a.e. measurable with mean `0` and `|X i| ≤ b` a.e. (`0 < b`) and
positive variance sum `0 < v` (`v = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ`), then for every `ε ≥ 0`,
`μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤ 2 * exp (-(v / b ^ 2) * bennettRate (b * ε / v))`. -/
theorem measureReal_abs_sum_ge_le_two_mul_exp_bennettRate (h_indep : iIndepFun X μ)
    {s : Finset ι} {b ε : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b) (hb_pos : 0 < b)
    (hv : 0 < ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) / b ^ 2) *
        bennettRate (b * ε / ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hL2 : ∀ i ∈ s, MemLp (X i) 2 μ := fun i hi ↦
    MemLp.of_bound (hX i hi).aestronglyMeasurable b (by simpa using hb i hi)
  have hup : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b := fun i hi ↦ by
    filter_upwards [hb i hi] with ω hω using (le_abs_self _).trans hω
  have hlow_ae : ∀ i ∈ s, ∀ᵐ ω ∂μ, -X i ω ≤ b := fun i hi ↦ by
    filter_upwards [hb i hi] with ω hω using (neg_le_abs _).trans hω
  have hneg_indep : iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hv_neg : 0 < ∑ i ∈ s, ∫ ω, (-X i ω) ^ 2 ∂μ := by
    simpa only [neg_sq] using hv
  have hupper := h_indep.measureReal_sum_ge_le_exp_bennettRate hL2 hmean hup hb_pos hv hε
  have hlower := hneg_indep.measureReal_sum_ge_le_exp_bennettRate
    (fun i hi ↦ (hL2 i hi).neg) (fun i hi ↦ by simpa [integral_neg] using hmean i hi)
    hlow_ae hb_pos hv_neg hε
  simp only [neg_sq, Finset.sum_neg_distrib] at hlower
  calc
    μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|}
      ≤ μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} + μ.real {ω | ε ≤ -∑ i ∈ s, X i ω} :=
        TauCeti.measureReal_le_abs_le_add
    _ ≤ _ := (add_le_add hupper hlower).trans_eq (by ring)

end iIndepFun

/-! ### Poisson upper and lower tail bounds and non-vacuity witnesses -/

section PoissonTails

/-- Every centered exponential moment `k ↦ exp (s * ((k : ℝ) - r))` is integrable with respect to
`poissonMeasure r`. -/
theorem integrable_exp_mul_sub_poissonMeasure (r : ℝ≥0) (s : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (s * ((k : ℝ) - (r : ℝ)))) (poissonMeasure r) := by
  have hid := TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r s
  have hnat : Integrable (fun k : ℕ ↦ Real.exp (s * (k : ℝ))) (poissonMeasure r) :=
    (integrable_map_measure (f := (Nat.cast : ℕ → ℝ))
      (by fun_prop) Measurable.of_discrete.aemeasurable).mp hid
  have heq : (fun k : ℕ ↦ Real.exp (s * ((k : ℝ) - (r : ℝ)))) =
      fun k : ℕ ↦ Real.exp (-s * (r : ℝ)) * Real.exp (s * (k : ℝ)) := by
    ext k
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact hnat.const_mul _

/-- Exact moment-generating function of the centered Poisson variable `k ↦ (k : ℝ) - r`:
`mgf (fun k : ℕ ↦ (k : ℝ) - (r : ℝ)) (poissonMeasure r) s = exp ((r : ℝ) * bennettPhi s)`. -/
@[simp, grind =]
theorem mgf_sub_poissonMeasure (r : ℝ≥0) (s : ℝ) :
    mgf (fun k : ℕ ↦ (k : ℝ) - (r : ℝ)) (poissonMeasure r) s =
      Real.exp ((r : ℝ) * bennettPhi s) := by
  have hmap : mgf (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) s =
      Real.exp ((r : ℝ) * (Real.exp s - 1)) := by
    have h1 := congrFun (mgf_id_map (μ := poissonMeasure r) (X := (Nat.cast : ℕ → ℝ))
      Measurable.of_discrete.aemeasurable) s
    have h2 := congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure r) s
    exact h1.symm.trans h2
  simp_rw [sub_eq_add_neg]
  rw [mgf_add_const, hmap, ← Real.exp_add, bennettPhi_def]
  congr 1
  ring

/-- **Poisson upper-tail Bennett bound**: for rate `r : ℝ≥0` with `0 < r` and every `t ≥ 0`,
`(poissonMeasure r).real {k : ℕ | t ≤ (k : ℝ) - (r : ℝ)} ≤
  exp (-(r : ℝ) * bennettRate (t / (r : ℝ)))`. -/
theorem poissonMeasure_real_sub_ge_le {r : ℝ≥0} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (poissonMeasure r).real {k : ℕ | t ≤ (k : ℝ) - (r : ℝ)} ≤
      Real.exp (-(r : ℝ) * bennettRate (t / (r : ℝ))) := by
  have hr_real : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  set u : ℝ := t / (r : ℝ)
  have hu : 0 ≤ u := div_nonneg ht hr_real.le
  set s : ℝ := Real.log (1 + u)
  have hs : 0 ≤ s := Real.log_nonneg (by linarith)
  calc
    (poissonMeasure r).real {k : ℕ | t ≤ (k : ℝ) - (r : ℝ)}
      ≤ Real.exp (-s * t) * mgf (fun k : ℕ ↦ (k : ℝ) - (r : ℝ)) (poissonMeasure r) s :=
        measure_ge_le_exp_mul_mgf t hs (integrable_exp_mul_sub_poissonMeasure r s)
    _ = Real.exp (-s * t + (r : ℝ) * bennettPhi s) := by
        rw [mgf_sub_poissonMeasure, ← Real.exp_add]
    _ = Real.exp (-(r : ℝ) * bennettRate u) := by
        congr 1
        have hst : s * t = (r : ℝ) * (Real.log (1 + u) * u) := by
          dsimp only [s, u]
          field_simp [hr_real.ne']
        have hdual := mul_sub_bennettPhi_log_one_add (u := u) (by linarith)
        rw [neg_mul, hst, ← hdual]
        dsimp only [s]
        ring

/-- **Poisson lower-tail Bennett bound**: for rate `r : ℝ≥0` with `0 < r` and every `t ∈ [0, r)`,
`(poissonMeasure r).real {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -t} ≤
  exp (-(r : ℝ) * bennettRate (-t / (r : ℝ)))`. -/
theorem poissonMeasure_real_sub_le_neg_le_exp_bennettRate {r : ℝ≥0} (hr : 0 < r) {t : ℝ}
    (ht0 : 0 ≤ t) (htr : t < (r : ℝ)) :
    (poissonMeasure r).real {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -t} ≤
      Real.exp (-(r : ℝ) * bennettRate (-t / (r : ℝ))) := by
  have hr_real : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  set u : ℝ := -t / (r : ℝ)
  have hu_gt : -1 < u := by
    dsimp only [u]
    rw [lt_div_iff₀ hr_real]
    linarith
  have hu_le : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0) hr_real.le
  set s : ℝ := Real.log (1 + u)
  have hs : s ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  calc
    (poissonMeasure r).real {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -t}
      ≤ Real.exp (-s * (-t)) * mgf (fun k : ℕ ↦ (k : ℝ) - (r : ℝ)) (poissonMeasure r) s :=
        measure_le_le_exp_mul_mgf (-t) hs (integrable_exp_mul_sub_poissonMeasure r s)
    _ = Real.exp (s * t + (r : ℝ) * bennettPhi s) := by
        rw [mgf_sub_poissonMeasure, ← Real.exp_add]
        ring_nf
    _ = Real.exp (-(r : ℝ) * bennettRate u) := by
        congr 1
        have hst : s * t = -(r : ℝ) * (Real.log (1 + u) * u) := by
          dsimp only [s, u]
          field_simp [hr_real.ne']
        have hdual := mul_sub_bennettPhi_log_one_add hu_gt
        rw [hst, ← hdual]
        dsimp only [s]
        ring

/-- **Poisson sub-Gaussian lower-tail bound**: for rate `r : ℝ≥0` with `0 < r` and every
`t ∈ [0, r)`, `(poissonMeasure r).real {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -t} ≤
  exp (-t ^ 2 / (2 * (r : ℝ)))`. -/
theorem poissonMeasure_real_sub_le_neg_le_exp_sq {r : ℝ≥0} (hr : 0 < r) {t : ℝ}
    (ht0 : 0 ≤ t) (htr : t < (r : ℝ)) :
    (poissonMeasure r).real {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -t} ≤
      Real.exp (-t ^ 2 / (2 * (r : ℝ))) := by
  have hr_real : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  refine (poissonMeasure_real_sub_le_neg_le_exp_bennettRate hr ht0 htr).trans ?_
  have hw0 : 0 ≤ t / (r : ℝ) := div_nonneg ht0 hr_real.le
  have hw1 : t / (r : ℝ) < 1 := (div_lt_one hr_real).mpr htr
  have hrate := sq_div_two_le_bennettRate_neg hw0 hw1
  rw [← neg_div] at hrate
  have hmul := mul_le_mul_of_nonneg_left hrate hr_real.le
  have halg : (r : ℝ) * ((t / (r : ℝ)) ^ 2 / 2) = t ^ 2 / (2 * (r : ℝ)) := by
    field_simp [hr_real.ne']
  rw [halg] at hmul
  refine Real.exp_le_exp.mpr ?_
  have hgoal : -(t ^ 2 / (2 * (r : ℝ))) = -t ^ 2 / (2 * (r : ℝ)) := (neg_div _ _).symm
  have hgoal2 : -((r : ℝ) * bennettRate (-t / (r : ℝ))) =
      -(r : ℝ) * bennettRate (-t / (r : ℝ)) := (neg_mul _ _).symm
  linarith

/-- Exact boundary evaluation at `t = r`: for any `r : ℝ≥0`,
`(poissonMeasure r).real {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -(r : ℝ)} = exp (-(r : ℝ))`. -/
theorem poissonMeasure_real_sub_le_neg_self (r : ℝ≥0) :
    (poissonMeasure r).real {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -(r : ℝ)} = Real.exp (-(r : ℝ)) := by
  have hset : ({k : ℕ | (k : ℝ) - (r : ℝ) ≤ -(r : ℝ)} : Set ℕ) = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hk
      have hk0 : (k : ℝ) ≤ 0 := by linarith
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast hk0)
    · rintro rfl
      simp
  rw [hset, TauCeti.Probability.poissonMeasure_real_singleton_zero]

/-- **Non-vacuity witness for Bennett's inequality and Poisson tail bounds**: under the centered
unit-variance Rademacher law on `[Nontrivial ℝ]` and the rate-`1` Poisson law on `[Nontrivial ℕ]`,
all hypotheses of Bennett's single-variable MGF bound and the Poisson upper/lower tail bounds are
simultaneously satisfied with strictly positive Bennett rate. -/
theorem exists_nontrivial_bennett_and_poisson_witness :
    ∃ (μ : Measure ℝ) (r : ℝ≥0),
      Nontrivial ℝ ∧ Nontrivial ℕ ∧ IsProbabilityMeasure μ ∧
        MemLp id 2 μ ∧ μ[id] = 0 ∧ (∀ᵐ x ∂μ, id x ≤ (1 : ℝ)) ∧
        mgf id μ 1 ≤ Real.exp (bennettPhi 1 * ∫ x : ℝ, (id x) ^ 2 ∂μ) ∧
        0 < r ∧ 0 < bennettRate 1 ∧
        (poissonMeasure r).real {k : ℕ | (1 : ℝ) ≤ (k : ℝ) - (r : ℝ)} ≤
          Real.exp (-(r : ℝ) * bennettRate (1 / (r : ℝ))) ∧
        (poissonMeasure r).real {k : ℕ | (k : ℝ) - (r : ℝ) ≤ -(r : ℝ)} =
          Real.exp (-(r : ℝ)) := by
  refine ⟨TauCeti.Probability.rademacherMeasure, 1, inferInstance, inferInstance, inferInstance,
    ?_, TauCeti.Probability.integral_id_rademacherMeasure, ?_, ?_, zero_lt_one,
    bennettRate_pos zero_lt_one, ?_, poissonMeasure_real_sub_le_neg_self 1⟩
  · exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
  · filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id] with x hx
    rcases hx with hx1 | hxneg1
    · exact hx1.le
    · exact hxneg1.le.trans (by norm_num)
  · have hmem : MemLp id 2 TauCeti.Probability.rademacherMeasure :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
        (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
    have hae : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, id x ≤ (1 : ℝ) := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id] with x hx
      rcases hx with hx1 | hxneg1
      · exact hx1.le
      · exact hxneg1.le.trans (by norm_num)
    simpa using mgf_le_exp_bennettPhi_of_ae_le hmem
      TauCeti.Probability.integral_id_rademacherMeasure hae zero_lt_one zero_le_one
  · exact poissonMeasure_real_sub_ge_le zero_lt_one zero_le_one

end PoissonTails

end ProbabilityTheory
