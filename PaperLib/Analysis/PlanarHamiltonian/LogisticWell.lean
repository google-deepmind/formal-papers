/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.ChiconePeriod

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logistic Potential Wells and Schaaf's Fourth-Order Discriminant

Reusable theory of the logistic potential well `ODE.logisticWell a r K b` with derivative
`W'(x) = a * K / (1 + exp (-r * x)) - b` (`0 < b < a * K`), equilibrium `ODE.logisticCenter`,
higher derivatives, exact algebraic factorization of Schaaf's fourth-order discriminant
`ODE.schaaf_logistic_discriminant_eq`, strict positivity `ODE.schaaf_logistic_discriminant_pos`,
and `IsHamiltonianWell` well verification up to arbitrary energy `E_max > 0`.

## Main declarations

* `ODE.logisticSigmoid`, `ODE.logisticPotential`, `ODE.logisticCenter`, `ODE.logisticWell`,
  `ODE.logisticWellDeriv`, `ODE.logisticWellSecondDeriv`, `ODE.logisticWellThirdDeriv`,
  `ODE.logisticWellFourthDeriv`.
* `ODE.hasDerivAt_logisticWell`, `ODE.hasDerivAt_logisticWellDeriv`,
  `ODE.hasDerivAt_logisticWellSecondDeriv`, `ODE.hasDerivAt_logisticWellThirdDeriv`.
* `ODE.schaaf_logistic_discriminant_eq`, `ODE.schaaf_logistic_discriminant_pos`,
  `ODE.isHamiltonianWell_logisticWell_of_bounds`, `ODE.isHamiltonianWell_logisticWell`.

## References

* Marina Pireddu, *Chaotic dynamics in the presence of medical malpractice litigation: A
  topological proof via linked twist maps for two evolutionary game theoretic contexts*,
  arXiv:2012.02835 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ODE

/-- Standard logistic sigmoid `(1 + exp (-r * x))⁻¹`. -/
noncomputable def logisticSigmoid (r x : ℝ) : ℝ := (1 + Real.exp (-r * x))⁻¹

theorem logisticSigmoid_def (r : ℝ) :
    logisticSigmoid r = fun x ↦ (1 + Real.exp (-r * x))⁻¹ := rfl

@[simp, grind =] theorem logisticSigmoid_apply (r x : ℝ) :
    logisticSigmoid r x = (1 + Real.exp (-r * x))⁻¹ := rfl

/-- Unshifted logistic potential `(a * K / r) * log (1 + exp (r * x)) - b * x`. -/
noncomputable def logisticPotential (a r K b x : ℝ) : ℝ :=
  a * K / r * Real.log (1 + Real.exp (r * x)) - b * x

theorem logisticPotential_def (a r K b : ℝ) :
    logisticPotential a r K b = fun x ↦ a * K / r * Real.log (1 + Real.exp (r * x)) - b * x := rfl

@[simp, grind =] theorem logisticPotential_apply (a r K b x : ℝ) :
    logisticPotential a r K b x = a * K / r * Real.log (1 + Real.exp (r * x)) - b * x := rfl

/-- Unique equilibrium `x₀ = log (b / (a * K - b)) / r` of `logisticPotential a r K b`. -/
noncomputable def logisticCenter (a r K b : ℝ) : ℝ := Real.log (b / (a * K - b)) / r

theorem logisticCenter_def (a r K b : ℝ) :
    logisticCenter a r K b = Real.log (b / (a * K - b)) / r := rfl

@[simp, grind =] theorem logisticCenter_apply (a r K b : ℝ) :
    logisticCenter a r K b = Real.log (b / (a * K - b)) / r := rfl

/-- Normalized logistic potential well `V(x) - V(x₀)` vanishing at `logisticCenter a r K b`. -/
noncomputable def logisticWell (a r K b x : ℝ) : ℝ :=
  logisticPotential a r K b x - logisticPotential a r K b (logisticCenter a r K b)

theorem logisticWell_def (a r K b : ℝ) :
    logisticWell a r K b =
      fun x ↦ logisticPotential a r K b x -
        logisticPotential a r K b (logisticCenter a r K b) := rfl

@[simp, grind =] theorem logisticWell_apply (a r K b x : ℝ) :
    logisticWell a r K b x =
      logisticPotential a r K b x - logisticPotential a r K b (logisticCenter a r K b) := rfl

/-- First derivative `a * K * logisticSigmoid r x - b` of `logisticWell a r K b`. -/
noncomputable def logisticWellDeriv (a r K b x : ℝ) : ℝ := a * K * logisticSigmoid r x - b

theorem logisticWellDeriv_def (a r K b : ℝ) :
    logisticWellDeriv a r K b = fun x ↦ a * K * logisticSigmoid r x - b := rfl

@[simp, grind =] theorem logisticWellDeriv_apply (a r K b x : ℝ) :
    logisticWellDeriv a r K b x = a * K * logisticSigmoid r x - b := rfl

/-- Second derivative `a * r * K * p * (1 - p)` of `logisticWell a r K b`. -/
noncomputable def logisticWellSecondDeriv (a r K x : ℝ) : ℝ :=
  a * r * K * logisticSigmoid r x * (1 - logisticSigmoid r x)

theorem logisticWellSecondDeriv_def (a r K : ℝ) :
    logisticWellSecondDeriv a r K =
      fun x ↦ a * r * K * logisticSigmoid r x * (1 - logisticSigmoid r x) := rfl

@[simp, grind =] theorem logisticWellSecondDeriv_apply (a r K x : ℝ) :
    logisticWellSecondDeriv a r K x =
      a * r * K * logisticSigmoid r x * (1 - logisticSigmoid r x) := rfl

/-- Third derivative `a * r^2 * K * p * (1 - p) * (1 - 2 * p)` of `logisticWell a r K b`. -/
noncomputable def logisticWellThirdDeriv (a r K x : ℝ) : ℝ :=
  a * r ^ 2 * K * logisticSigmoid r x * (1 - logisticSigmoid r x) * (1 - 2 * logisticSigmoid r x)

theorem logisticWellThirdDeriv_def (a r K : ℝ) :
    logisticWellThirdDeriv a r K = fun x ↦ a * r ^ 2 * K * logisticSigmoid r x *
      (1 - logisticSigmoid r x) * (1 - 2 * logisticSigmoid r x) := rfl

@[simp, grind =] theorem logisticWellThirdDeriv_apply (a r K x : ℝ) :
    logisticWellThirdDeriv a r K x = a * r ^ 2 * K * logisticSigmoid r x *
      (1 - logisticSigmoid r x) * (1 - 2 * logisticSigmoid r x) := rfl

/-- Fourth derivative `a * r^3 * K * p * (1 - p) * (1 - 6 * p + 6 * p^2)` of
`logisticWell a r K b`. -/
noncomputable def logisticWellFourthDeriv (a r K x : ℝ) : ℝ :=
  a * r ^ 3 * K * logisticSigmoid r x * (1 - logisticSigmoid r x) *
    (1 - 6 * logisticSigmoid r x + 6 * logisticSigmoid r x ^ 2)

theorem logisticWellFourthDeriv_def (a r K : ℝ) :
    logisticWellFourthDeriv a r K = fun x ↦ a * r ^ 3 * K * logisticSigmoid r x *
      (1 - logisticSigmoid r x) * (1 - 6 * logisticSigmoid r x + 6 * logisticSigmoid r x ^ 2) :=
  rfl

@[simp, grind =] theorem logisticWellFourthDeriv_apply (a r K x : ℝ) :
    logisticWellFourthDeriv a r K x = a * r ^ 3 * K * logisticSigmoid r x *
      (1 - logisticSigmoid r x) * (1 - 6 * logisticSigmoid r x + 6 * logisticSigmoid r x ^ 2) :=
  rfl

theorem logisticSigmoid_mem_Ioo (r x : ℝ) : logisticSigmoid r x ∈ Ioo 0 1 := by
  have h1 : 0 < 1 + Real.exp (-r * x) := by positivity
  have h2 : 1 < 1 + Real.exp (-r * x) := by linarith [Real.exp_pos (-r * x)]
  rw [logisticSigmoid_apply]
  exact ⟨inv_pos.mpr h1, inv_lt_one_of_one_lt₀ h2⟩

theorem hasDerivAt_logisticSigmoid (r x : ℝ) :
    HasDerivAt (logisticSigmoid r) (r * logisticSigmoid r x * (1 - logisticSigmoid r x)) x := by
  have h1 : 1 + Real.exp (-r * x) ≠ 0 := by positivity
  have he : HasDerivAt (fun t ↦ -r * t) (-r) x := by
    simpa using (hasDerivAt_id x).const_mul (-r)
  have hd : HasDerivAt (fun t ↦ 1 + Real.exp (-r * t)) (-r * Real.exp (-r * x)) x :=
    (((Real.hasDerivAt_exp (-r * x)).comp x he).const_add 1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  refine ((hd.inv h1).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (logisticSigmoid_apply _ _).symm)).congr_deriv ?_
  rw [logisticSigmoid_apply]; field_simp [h1]; ring

theorem hasDerivAt_logisticWell {a r K b : ℝ} (hr : r ≠ 0) (x : ℝ) :
    HasDerivAt (logisticWell a r K b) (logisticWellDeriv a r K b x) x := by
  have h1 : 1 + Real.exp (r * x) ≠ 0 := by positivity
  have he : HasDerivAt (fun t ↦ r * t) r x := by simpa using (hasDerivAt_id x).const_mul r
  have hlog : HasDerivAt (fun t ↦ Real.log (1 + Real.exp (r * t)))
      (r * Real.exp (r * x) / (1 + Real.exp (r * x))) x := by
    have h0 : HasDerivAt (fun t ↦ 1 + Real.exp (r * t)) (r * Real.exp (r * x)) x :=
      (((Real.hasDerivAt_exp (r * x)).comp x he).const_add 1).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
    exact (h0.log h1).congr_deriv (by ring)
  have hV : HasDerivAt (logisticPotential a r K b) (logisticWellDeriv a r K b x) x := by
    have hb : HasDerivAt (fun t : ℝ ↦ b * t) b x := by simpa using (hasDerivAt_id x).const_mul b
    refine (((hlog.const_mul (a * K / r)).sub hb).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (logisticPotential_apply _ _ _ _ _).symm)).congr_deriv ?_
    rw [logisticWellDeriv_apply, logisticSigmoid_apply]
    have hmul : Real.exp (r * x) * (1 + Real.exp (-(r * x))) = 1 + Real.exp (r * x) := by
      rw [mul_add, mul_one, ← Real.exp_add]; simp [add_comm]
    have hinv : 1 + Real.exp (-(r * x)) ≠ 0 := by positivity
    rw [show -r * x = -(r * x) by ring]
    field_simp [hr, h1, hinv]
    calc (a * K * Real.exp (r * x) - (1 + Real.exp (r * x)) * b) * (1 + Real.exp (-(r * x)))
        = a * K * (Real.exp (r * x) * (1 + Real.exp (-(r * x)))) -
          (1 + Real.exp (r * x)) * (b * (1 + Real.exp (-(r * x)))) := by ring
      _ = (1 + Real.exp (r * x)) * (a * K - b * (1 + Real.exp (-(r * x)))) := by rw [hmul]; ring
  exact (hV.sub_const _).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (logisticWell_apply _ _ _ _ _).symm)

theorem hasDerivAt_logisticWellDeriv (a r K b x : ℝ) :
    HasDerivAt (logisticWellDeriv a r K b) (logisticWellSecondDeriv a r K x) x := by
  refine (((hasDerivAt_logisticSigmoid r x).const_mul (a * K)).sub_const b).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (logisticWellDeriv_apply _ _ _ _ _).symm) |>.congr_deriv ?_
  rw [logisticWellSecondDeriv_apply]; ring

theorem hasDerivAt_logisticWellSecondDeriv (a r K x : ℝ) :
    HasDerivAt (logisticWellSecondDeriv a r K) (logisticWellThirdDeriv a r K x) x := by
  have hs := hasDerivAt_logisticSigmoid r x
  have h1 := (hs.const_mul (a * r * K)).mul (hs.const_sub 1)
  refine (h1.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (logisticWellSecondDeriv_apply _ _ _ _).symm)).congr_deriv ?_
  simp only [logisticWellThirdDeriv_apply]; ring

theorem hasDerivAt_logisticWellThirdDeriv (a r K x : ℝ) :
    HasDerivAt (logisticWellThirdDeriv a r K) (logisticWellFourthDeriv a r K x) x := by
  have hs := hasDerivAt_logisticSigmoid r x
  have h12 := (hs.const_mul (a * r ^ 2 * K)).mul (hs.const_sub 1)
  have h3 := (hs.const_mul 2).const_sub 1
  refine ((h12.mul h3).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (logisticWellThirdDeriv_apply _ _ _ _).symm)).congr_deriv ?_
  simp only [Pi.mul_apply, logisticWellFourthDeriv_apply]; ring

/-- Exact algebraic factorization of Schaaf's fourth-order discriminant for the logistic well:
`5 * (W''')^2 - 3 * W'' * W'''' = 2 * a^2 * r^4 * K^2 * p^2 * (1 - p)^2 * (1 - p * (1 - p))`. -/
theorem schaaf_logistic_discriminant_eq (a r K x : ℝ) :
    5 * (logisticWellThirdDeriv a r K x) ^ 2 -
        3 * logisticWellSecondDeriv a r K x * logisticWellFourthDeriv a r K x =
      2 * a ^ 2 * r ^ 4 * K ^ 2 * logisticSigmoid r x ^ 2 * (1 - logisticSigmoid r x) ^ 2 *
        (1 - logisticSigmoid r x * (1 - logisticSigmoid r x)) := by
  simp only [logisticWellThirdDeriv_apply, logisticWellSecondDeriv_apply,
    logisticWellFourthDeriv_apply]
  ring

/-- Strict positivity of Schaaf's fourth-order discriminant everywhere for the logistic well
when `a ≠ 0`, `r ≠ 0`, `K ≠ 0`. -/
theorem schaaf_logistic_discriminant_pos {a r K : ℝ} (ha : a ≠ 0) (hr : r ≠ 0) (hK : K ≠ 0)
    (x : ℝ) :
    0 < 5 * (logisticWellThirdDeriv a r K x) ^ 2 -
      3 * logisticWellSecondDeriv a r K x * logisticWellFourthDeriv a r K x := by
  rw [schaaf_logistic_discriminant_eq]
  obtain ⟨hp0, hp1⟩ := logisticSigmoid_mem_Ioo r x
  have hquad : 0 < 1 - logisticSigmoid r x * (1 - logisticSigmoid r x) := by
    nlinarith [sq_nonneg (logisticSigmoid r x - 1 / 2)]
  positivity

/-- Bounds-explicit `IsHamiltonianWell` instance for `logisticWell a r K b`. -/
theorem isHamiltonianWell_logisticWell_of_bounds {a r K b x_lo x_hi E_max : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hK : 0 < K) (hb : 0 < b) (hbaK : b < a * K) (hE : 0 < E_max)
    (hx_lo : x_lo < logisticCenter a r K b) (hx_hi : logisticCenter a r K b < x_hi)
    (hW_lo : E_max ≤ logisticWell a r K b x_lo) (hW_hi : E_max ≤ logisticWell a r K b x_hi) :
    IsHamiltonianWell (logisticWell a r K b) (logisticWellDeriv a r K b)
      (logisticWellSecondDeriv a r K) (logisticWellThirdDeriv a r K)
      x_lo x_hi (logisticCenter a r K b) E_max := by
  set x₀ := logisticCenter a r K b
  have hW0 : logisticWell a r K b x₀ = 0 := by simp [logisticWell_apply, x₀]
  have hW'0 : logisticWellDeriv a r K b x₀ = 0 := by
    rw [logisticWellDeriv_apply, logisticSigmoid_apply]
    have hpos : 0 < b / (a * K - b) := div_pos hb (sub_pos.mpr hbaK)
    dsimp only [x₀]
    rw [logisticCenter_apply, show -r * (Real.log (b / (a * K - b)) / r) =
      -Real.log (b / (a * K - b)) by field_simp [hr.ne'], Real.exp_neg, Real.exp_log hpos]
    field_simp [hb.ne', (sub_pos.mpr hbaK).ne']; ring
  have hW''_pos : ∀ v : ℝ, 0 < logisticWellSecondDeriv a r K v := fun v ↦ by
    rw [logisticWellSecondDeriv_apply]
    obtain ⟨hp0, hp1⟩ := logisticSigmoid_mem_Ioo r v
    exact mul_pos (mul_pos (mul_pos (mul_pos ha hr) hK) hp0) (sub_pos.mpr hp1)
  have hmono : StrictMono (logisticWellDeriv a r K b) := strictMono_of_deriv_pos fun v ↦ by
    rw [(hasDerivAt_logisticWellDeriv a r K b v).deriv]; exact hW''_pos v
  have hW_cont : Continuous (logisticWell a r K b) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_logisticWell hr.ne' x).continuousAt
  refine ⟨hx_lo, hx_hi, hE, hW0, hW'0, hW''_pos x₀,
    fun v _ ↦ hasDerivAt_logisticWell hr.ne' v, fun v _ ↦ hasDerivAt_logisticWellDeriv a r K b v,
    fun v _ ↦ hasDerivAt_logisticWellSecondDeriv a r K v,
    (continuous_iff_continuousAt.mpr fun v ↦
      (hasDerivAt_logisticWellThirdDeriv a r K v).continuousAt).continuousOn,
    fun v hv ↦ hW'0 ▸ hmono hv.2, fun v hv ↦ hW'0 ▸ hmono hv.1,
    fun E hE' ↦ intermediate_value_Ioo' hx_lo.le hW_cont.continuousOn
      ⟨by linarith [hW0, hE'.1], by linarith [hW_lo, hE'.2]⟩,
    fun E hE' ↦ intermediate_value_Ioo hx_hi.le hW_cont.continuousOn
      ⟨by linarith [hW0, hE'.1], by linarith [hW_hi, hE'.2]⟩⟩

/-- Existence of finite trapping bounds `(x_lo, x_hi)` with `E_max < logisticWell a r K b x_lo` and
`E_max < logisticWell a r K b x_hi` making `logisticWell a r K b` an `IsHamiltonianWell` up to any
prescribed energy `E_max > 0`. -/
theorem isHamiltonianWell_logisticWell {a r K b E_max : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hK : 0 < K) (hb : 0 < b) (hbaK : b < a * K) (hE : 0 < E_max) :
    ∃ x_lo x_hi : ℝ, x_lo < logisticCenter a r K b ∧ logisticCenter a r K b < x_hi ∧
      E_max < logisticWell a r K b x_lo ∧ E_max < logisticWell a r K b x_hi ∧
      IsHamiltonianWell (logisticWell a r K b) (logisticWellDeriv a r K b)
        (logisticWellSecondDeriv a r K) (logisticWellThirdDeriv a r K)
        x_lo x_hi (logisticCenter a r K b) E_max := by
  set x₀ := logisticCenter a r K b
  set C := logisticPotential a r K b x₀
  let x_lo := min (x₀ - 1) (-(E_max + C + 1) / b)
  let x_hi := max (x₀ + 1) ((E_max + C + 1) / (a * K - b))
  have hx_lo : x_lo < x₀ := (min_le_left _ _).trans_lt (by linarith)
  have hx_hi : x₀ < x_hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hW_lo : E_max < logisticWell a r K b x_lo := by
    rw [logisticWell_apply, logisticPotential_apply]
    have h1 : 0 ≤ a * K / r * Real.log (1 + Real.exp (r * x_lo)) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith [Real.exp_pos (r * x_lo)]))
    have hbx : E_max + C + 1 ≤ -b * x_lo := by
      have hm : x_lo ≤ -(E_max + C + 1) / b := min_le_right _ _
      calc E_max + C + 1 = -b * (-(E_max + C + 1) / b) := by field_simp [hb.ne']
        _ ≤ -b * x_lo := by nlinarith
    linarith
  have hW_hi : E_max < logisticWell a r K b x_hi := by
    rw [logisticWell_apply, logisticPotential_apply]
    have hlog : r * x_hi ≤ Real.log (1 + Real.exp (r * x_hi)) := by
      conv_lhs => rw [← Real.log_exp (r * x_hi)]
      exact Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_left zero_le_one)
    have hterm : a * K * x_hi ≤ a * K / r * Real.log (1 + Real.exp (r * x_hi)) := by
      rw [show a * K * x_hi = a * K / r * (r * x_hi) by field_simp [hr.ne']]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    have h2 : E_max + C + 1 ≤ (a * K - b) * x_hi := by
      have hm : (E_max + C + 1) / (a * K - b) ≤ x_hi := le_max_right _ _
      have hd : 0 < a * K - b := sub_pos.mpr hbaK
      calc E_max + C + 1 = (a * K - b) * ((E_max + C + 1) / (a * K - b)) := by
            field_simp [hd.ne']
        _ ≤ (a * K - b) * x_hi := mul_le_mul_of_nonneg_left hm hd.le
    linarith
  exact ⟨x_lo, x_hi, hx_lo, hx_hi, hW_lo, hW_hi,
    isHamiltonianWell_logisticWell_of_bounds ha hr hK hb hbaK hE hx_lo hx_hi hW_lo.le hW_hi.le⟩

end ODE
