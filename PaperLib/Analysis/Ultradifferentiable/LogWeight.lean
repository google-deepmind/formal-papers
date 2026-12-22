/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Ultradifferentiable.Weight

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Logarithmic Denjoy–Carleman Weights and Canonical Witnesses

This module constructs the canonical logarithmic family of quasianalytic Denjoy–Carleman weight
sequences `logWeight a k = (log (k + e)) ^ (a * k)` and verifies all standing weight hypotheses,
properness, moderate growth, and the full subcritical scale-growth hierarchy `(G_β)` for
`0 < a ≤ 1`. It also supplies nontrivial positive and negative witnesses separating the weight
predicates: the constant weight `fun _ ↦ 1` (analytic, non-proper), the factorial Gevrey weight
`fun k ↦ (k ! : ℝ)` (proper, moderate growth, non-quasianalytic), and the super-exponential weight
`fun k ↦ 2 ^ (k ^ 2)` (proper and differentiation-stable, yet lacking moderate growth and `(G_0)`).

## Main declarations

* `Ultradifferentiable.logWeight`: logarithmic weight sequence `(log (k + e)) ^ (a * k)`.
* `Ultradifferentiable.isWeightSeq_logWeight`: `IsWeightSeq (logWeight a)` for `0 ≤ a`.
* `Ultradifferentiable.isProperWeight_logWeight`: `IsProperWeight (logWeight a)` for `0 < a`.
* `Ultradifferentiable.isQuasianalyticWeight_logWeight`: `IsQuasianalyticWeight (logWeight a)` for
  `0 ≤ a ≤ 1`.
* `Ultradifferentiable.hasScaleGrowth_logWeight_inv`,
  `Ultradifferentiable.hasScaleGrowth_logWeight`:
  scale-growth condition `(G_{1/a})` for `0 < a` and `(G_β)` for `0 < a ≤ 1`, `β < 1`.
* `Ultradifferentiable.hasModerateGrowth_logWeight`, `Ultradifferentiable.isDiffStable_logWeight`:
  moderate growth and differentiation stability of `logWeight a` for `0 < a`.
* Constant-weight, factorial Gevrey-weight, and super-exponential-weight witnesses separating
  `IsWeightSeq`, `IsProperWeight`, `IsQuasianalyticWeight`, `IsDiffStable`, and `HasModerateGrowth`.

## Source correspondence

* `prop:log-weights`: `logWeight`, `isWeightSeq_logWeight`, `isProperWeight_logWeight`,
  `isQuasianalyticWeight_logWeight`, `hasScaleGrowth_logWeight`, `hasModerateGrowth_logWeight`,
  `isDiffStable_logWeight`.
-/

open Filter Topology

namespace Ultradifferentiable

@[expose] public section

/-! ### Logarithmic weight sequences -/

/-- The logarithmic weight sequence `M_k = (log (k + e)) ^ (a * k)`. -/
noncomputable def logWeight (a : ℝ) (k : ℕ) : ℝ :=
  (Real.log ((k : ℝ) + Real.exp 1)) ^ (a * (k : ℝ))

theorem logWeight_def (a : ℝ) (k : ℕ) :
    logWeight a k = (Real.log ((k : ℝ) + Real.exp 1)) ^ (a * (k : ℝ)) :=
  rfl

@[simp, grind =]
theorem logWeight_zero (a : ℝ) : logWeight a 0 = 1 := by
  simp [logWeight_def]

private lemma one_le_log_add_exp {x : ℝ} (hx : 0 ≤ x) : 1 ≤ Real.log (x + Real.exp 1) :=
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (x + Real.exp 1) := Real.log_le_log (Real.exp_pos 1) (by linarith)

private lemma log_add_exp_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Real.log (x + Real.exp 1) :=
  lt_of_lt_of_le zero_lt_one (one_le_log_add_exp hx)

theorem logWeight_pos (a : ℝ) (k : ℕ) : 0 < logWeight a k :=
  Real.rpow_pos_of_pos (log_add_exp_pos (Nat.cast_nonneg k)) _

theorem one_le_logWeight {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 1 ≤ logWeight a k :=
  Real.one_le_rpow (one_le_log_add_exp (Nat.cast_nonneg k)) (mul_nonneg ha (Nat.cast_nonneg k))

private noncomputable def logPhi (x : ℝ) : ℝ :=
  x * Real.log (Real.log (x + Real.exp 1))

private noncomputable def logPhiDeriv (x : ℝ) : ℝ :=
  Real.log (Real.log (x + Real.exp 1)) + x / ((x + Real.exp 1) * Real.log (x + Real.exp 1))

private lemma hasDerivAt_logPhi {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt logPhi (logPhiDeriv x) x := by
  have hxe : 0 < x + Real.exp 1 := add_pos_of_nonneg_of_pos hx (Real.exp_pos 1)
  have hu : 0 < Real.log (x + Real.exp 1) := log_add_exp_pos hx
  have h1 : HasDerivAt (fun y : ℝ ↦ y + Real.exp 1) 1 x :=
    (hasDerivAt_id' x).add_const (Real.exp 1)
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (y + Real.exp 1)) (1 / (x + Real.exp 1)) x := by
    simpa [div_eq_mul_inv] using h1.log hxe.ne'
  have h3 : HasDerivAt (fun y : ℝ ↦ Real.log (Real.log (y + Real.exp 1)))
      ((1 / (x + Real.exp 1)) / Real.log (x + Real.exp 1)) x :=
    h2.log hu.ne'
  have h4 := (hasDerivAt_id' x).mul h3
  have hval : 1 * Real.log (Real.log (x + Real.exp 1)) +
      x * (1 / (x + Real.exp 1) / Real.log (x + Real.exp 1)) = logPhiDeriv x := by
    dsimp only [logPhiDeriv]
    field_simp [hxe.ne', hu.ne']
  rw [← hval]
  exact h4

private lemma hasDerivAt_logPhiDeriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt logPhiDeriv
      ((x * (Real.log (x + Real.exp 1) - 1) + 2 * Real.exp 1 * Real.log (x + Real.exp 1)) /
        ((x + Real.exp 1) * Real.log (x + Real.exp 1)) ^ 2) x := by
  have hxe : 0 < x + Real.exp 1 := add_pos_of_nonneg_of_pos hx (Real.exp_pos 1)
  have hu : 0 < Real.log (x + Real.exp 1) := log_add_exp_pos hx
  have hden : (x + Real.exp 1) * Real.log (x + Real.exp 1) ≠ 0 := (mul_pos hxe hu).ne'
  have h1 : HasDerivAt (fun y : ℝ ↦ y + Real.exp 1) 1 x :=
    (hasDerivAt_id' x).add_const (Real.exp 1)
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (y + Real.exp 1)) (1 / (x + Real.exp 1)) x := by
    simpa [div_eq_mul_inv] using h1.log hxe.ne'
  have h3 : HasDerivAt (fun y : ℝ ↦ Real.log (Real.log (y + Real.exp 1)))
      ((1 / (x + Real.exp 1)) / Real.log (x + Real.exp 1)) x :=
    h2.log hu.ne'
  have h4 : HasDerivAt (fun y : ℝ ↦ (y + Real.exp 1) * Real.log (y + Real.exp 1))
      (1 * Real.log (x + Real.exp 1) + (x + Real.exp 1) * (1 / (x + Real.exp 1))) x :=
    h1.mul h2
  have h5 := (hasDerivAt_id' x).div h4 hden
  have h6 := h3.add h5
  have hval : 1 / (x + Real.exp 1) / Real.log (x + Real.exp 1) +
      (1 * ((x + Real.exp 1) * Real.log (x + Real.exp 1)) -
        x * (1 * Real.log (x + Real.exp 1) + (x + Real.exp 1) * (1 / (x + Real.exp 1)))) /
        ((x + Real.exp 1) * Real.log (x + Real.exp 1)) ^ 2 =
      (x * (Real.log (x + Real.exp 1) - 1) + 2 * Real.exp 1 * Real.log (x + Real.exp 1)) /
        ((x + Real.exp 1) * Real.log (x + Real.exp 1)) ^ 2 := by
    field_simp [hxe.ne', hu.ne']
    ring
  rw [← hval]
  exact h6

private lemma convexOn_logPhi : ConvexOn ℝ (Set.Ici 0) logPhi := by
  have hcont : ContinuousOn logPhi (Set.Ici 0) := fun x hx ↦
    (hasDerivAt_logPhi hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ logPhi (interior (Set.Ici (0 : ℝ))) := fun x hx ↦ by
    rw [interior_Ici] at hx
    exact (hasDerivAt_logPhi hx.le).differentiableAt.differentiableWithinAt
  have heq : ∀ x ∈ interior (Set.Ici (0 : ℝ)), deriv logPhi =ᶠ[𝓝 x] logPhiDeriv := fun x hx ↦ by
    rw [interior_Ici] at hx
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_logPhi hy.le).deriv
  have hderiv2 : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt (deriv logPhi)
        ((x * (Real.log (x + Real.exp 1) - 1) + 2 * Real.exp 1 * Real.log (x + Real.exp 1)) /
          ((x + Real.exp 1) * Real.log (x + Real.exp 1)) ^ 2) x := fun x hx ↦ by
    have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact hx.le
    exact (hasDerivAt_logPhiDeriv hx0).congr_of_eventuallyEq (heq x hx)
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) hcont hdiff
    (fun x hx ↦ (hderiv2 x hx).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [Function.iterate_succ_apply', Function.iterate_one, (hderiv2 x hx).deriv]
  rw [interior_Ici] at hx
  have hu1 : 1 ≤ Real.log (x + Real.exp 1) := one_le_log_add_exp hx.le
  have hnum : 0 ≤ x * (Real.log (x + Real.exp 1) - 1) +
      2 * Real.exp 1 * Real.log (x + Real.exp 1) := by
    have h1 : 0 ≤ x * (Real.log (x + Real.exp 1) - 1) := mul_nonneg hx.le (sub_nonneg.mpr hu1)
    have h2 : 0 ≤ 2 * Real.exp 1 * Real.log (x + Real.exp 1) := by
      have := Real.exp_pos 1; positivity
    linarith
  exact div_nonneg hnum (sq_nonneg _)

/-- For `a ≥ 0`, `logWeight a` is a normalized, monotone, logarithmically convex weight sequence. -/
theorem isWeightSeq_logWeight {a : ℝ} (ha : 0 ≤ a) : IsWeightSeq (logWeight a) := by
  rw [isWeightSeq_iff]
  refine ⟨logWeight_zero a, ?_, ?_⟩
  · intro m n hmn
    have hmnR : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have hbase : Real.log ((m : ℝ) + Real.exp 1) ≤ Real.log ((n : ℝ) + Real.exp 1) :=
      Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg m) (Real.exp_pos 1)) (by linarith)
    calc
      logWeight a m = (Real.log ((m : ℝ) + Real.exp 1)) ^ (a * (m : ℝ)) := rfl
      _ ≤ (Real.log ((n : ℝ) + Real.exp 1)) ^ (a * (m : ℝ)) :=
        Real.rpow_le_rpow (log_add_exp_pos (Nat.cast_nonneg m)).le hbase
          (mul_nonneg ha (Nat.cast_nonneg m))
      _ ≤ (Real.log ((n : ℝ) + Real.exp 1)) ^ (a * (n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_log_add_exp (Nat.cast_nonneg n))
          (mul_le_mul_of_nonneg_left hmnR ha)
  · intro k hk
    have hmid : (1 / 2 : ℝ) * ((k - 1 : ℕ) : ℝ) + (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) = (k : ℝ) := by
      rw [Nat.cast_sub hk, Nat.cast_one, Nat.cast_add, Nat.cast_one]
      ring
    have hconv := convexOn_logPhi.2
      (show ((k - 1 : ℕ) : ℝ) ∈ Set.Ici (0 : ℝ) from Nat.cast_nonneg _)
      (show ((k + 1 : ℕ) : ℝ) ∈ Set.Ici (0 : ℝ) from Nat.cast_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconv
    rw [hmid] at hconv
    have hphi_le : 2 * logPhi (k : ℝ) ≤ logPhi ((k - 1 : ℕ) : ℝ) + logPhi ((k + 1 : ℕ) : ℝ) := by
      linarith
    have hlog_eq : ∀ n : ℕ, Real.log (logWeight a n) = a * logPhi (n : ℝ) := fun n ↦ by
      rw [logWeight_def, Real.log_rpow (log_add_exp_pos (Nat.cast_nonneg n))]
      dsimp only [logPhi]
      ring
    have hexp_arg : 2 * Real.log (logWeight a k) ≤
        Real.log (logWeight a (k - 1)) + Real.log (logWeight a (k + 1)) := by
      rw [hlog_eq k, hlog_eq (k - 1), hlog_eq (k + 1)]
      nlinarith
    have hexp := Real.exp_le_exp.mpr hexp_arg
    rw [show 2 * Real.log (logWeight a k) = Real.log ((logWeight a k) ^ 2) by
        rw [Real.log_pow]; norm_num,
      ← Real.log_mul (logWeight_pos a (k - 1)).ne' (logWeight_pos a (k + 1)).ne',
      Real.exp_log (pow_pos (logWeight_pos a k) 2),
      Real.exp_log (mul_pos (logWeight_pos a (k - 1)) (logWeight_pos a (k + 1)))] at hexp
    exact hexp

/-- For `a > 0`, `logWeight a` is a proper (non-analytic) weight sequence. -/
theorem isProperWeight_logWeight {a : ℝ} (ha : 0 < a) : IsProperWeight (logWeight a) := by
  rw [isProperWeight_iff]
  have hlog : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + Real.exp 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpow : Tendsto (fun k : ℕ ↦ (Real.log ((k : ℝ) + Real.exp 1)) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp hlog
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [logWeight_def, ← Real.rpow_mul (log_add_exp_pos (Nat.cast_nonneg k)).le,
    mul_assoc, mul_inv_cancel₀ hk0, mul_one]

/-- Elementary upper bound on the successive quotients of `logWeight a`:
`weightQuot (logWeight a) (k + 1) ≤ exp a * (log (k + 1 + e)) ^ a`. -/
theorem weightQuot_logWeight_le {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    weightQuot (logWeight a) (k + 1) ≤
      Real.exp a * (Real.log (((k + 1 : ℕ) : ℝ) + Real.exp 1)) ^ a := by
  let u0 : ℝ := Real.log ((k : ℝ) + Real.exp 1)
  let u1 : ℝ := Real.log (((k + 1 : ℕ) : ℝ) + Real.exp 1)
  have hu0_1 : 1 ≤ u0 := one_le_log_add_exp (Nat.cast_nonneg k)
  have hu0 : 0 < u0 := lt_of_lt_of_le zero_lt_one hu0_1
  have hu1_1 : 1 ≤ u1 := one_le_log_add_exp (Nat.cast_nonneg (k + 1))
  have hu1 : 0 < u1 := lt_of_lt_of_le zero_lt_one hu1_1
  have hxe0 : 0 < (k : ℝ) + Real.exp 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (Real.exp_pos 1)
  have hxe1 : 0 < ((k + 1 : ℕ) : ℝ) + Real.exp 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg (k + 1)) (Real.exp_pos 1)
  have hu_diff : u1 - u0 ≤ 1 / ((k : ℝ) + Real.exp 1) := by
    have hdiv : u1 - u0 = Real.log ((((k + 1 : ℕ) : ℝ) + Real.exp 1) / ((k : ℝ) + Real.exp 1)) :=
      (Real.log_div hxe1.ne' hxe0.ne').symm
    rw [hdiv]
    calc
      Real.log ((((k + 1 : ℕ) : ℝ) + Real.exp 1) / ((k : ℝ) + Real.exp 1))
          ≤ (((k + 1 : ℕ) : ℝ) + Real.exp 1) / ((k : ℝ) + Real.exp 1) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hxe1 hxe0)
      _ = 1 / ((k : ℝ) + Real.exp 1) := by
            rw [Nat.cast_add, Nat.cast_one]
            field_simp [hxe0.ne']
            ring
  have hlog_diff : Real.log u1 - Real.log u0 ≤ 1 / ((k : ℝ) + Real.exp 1) := by
    rw [← Real.log_div hu1.ne' hu0.ne']
    calc
      Real.log (u1 / u0) ≤ u1 / u0 - 1 := Real.log_le_sub_one_of_pos (div_pos hu1 hu0)
      _ = (u1 - u0) / u0 := by field_simp [hu0.ne']
      _ ≤ u1 - u0 := div_le_self (by
            have : (k : ℝ) + Real.exp 1 ≤ ((k + 1 : ℕ) : ℝ) + Real.exp 1 := by
              rw [Nat.cast_add, Nat.cast_one]; linarith
            exact sub_nonneg.mpr (Real.log_le_log hxe0 this)) hu0_1
      _ ≤ 1 / ((k : ℝ) + Real.exp 1) := hu_diff
  have hk_mul : (k : ℝ) * (Real.log u1 - Real.log u0) ≤ 1 := by
    calc
      (k : ℝ) * (Real.log u1 - Real.log u0)
          ≤ (k : ℝ) * (1 / ((k : ℝ) + Real.exp 1)) :=
            mul_le_mul_of_nonneg_left hlog_diff (Nat.cast_nonneg k)
      _ = (k : ℝ) / ((k : ℝ) + Real.exp 1) := by ring
      _ ≤ 1 := (div_le_one hxe0).mpr (by linarith [Real.exp_pos 1])
  have hlog_q : Real.log (weightQuot (logWeight a) (k + 1)) ≤
      Real.log (Real.exp a * u1 ^ a) := by
    rw [weightQuot_succ, Real.log_div (logWeight_pos a (k + 1)).ne' (logWeight_pos a k).ne',
      logWeight_def, logWeight_def, Real.log_rpow hu1, Real.log_rpow hu0,
      Real.log_mul (Real.exp_pos a).ne' (Real.rpow_pos_of_pos hu1 a).ne',
      Real.log_exp, Real.log_rpow hu1, Nat.cast_add, Nat.cast_one]
    have hident : a * ((k : ℝ) + 1) * Real.log u1 - a * (k : ℝ) * Real.log u0 =
        a * Real.log u1 + a * ((k : ℝ) * (Real.log u1 - Real.log u0)) := by ring
    rw [hident]
    nlinarith
  have hexp := Real.exp_le_exp.mpr hlog_q
  rw [Real.exp_log ((isWeightSeq_logWeight ha).weightQuot_pos (k + 1)),
    Real.exp_log (mul_pos (Real.exp_pos a) (Real.rpow_pos_of_pos hu1 a))] at hexp
  exact hexp

/-- For `0 ≤ a ≤ 1`, `logWeight a` satisfies the Denjoy–Carleman quasianalyticity condition. -/
theorem isQuasianalyticWeight_logWeight {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    IsQuasianalyticWeight (logWeight a) := by
  have hM := isWeightSeq_logWeight ha
  rw [hM.isQuasianalyticWeight_iff_weightQuot]
  intro hsum
  have hstep : ∀ k : ℕ,
      Real.log (Real.log (((k + 2 : ℕ) : ℝ) + Real.exp 1)) -
        Real.log (Real.log (((k + 1 : ℕ) : ℝ) + Real.exp 1)) ≤
      Real.exp a * ((k + 1 : ℝ) * weightQuot (logWeight a) (k + 1))⁻¹ := by
    intro k
    let u1 : ℝ := Real.log (((k + 1 : ℕ) : ℝ) + Real.exp 1)
    let u2 : ℝ := Real.log (((k + 2 : ℕ) : ℝ) + Real.exp 1)
    have hu1_1 : 1 ≤ u1 := one_le_log_add_exp (Nat.cast_nonneg (k + 1))
    have hu1 : 0 < u1 := lt_of_lt_of_le zero_lt_one hu1_1
    have hu2 : 0 < u2 := log_add_exp_pos (Nat.cast_nonneg (k + 2))
    have hxe1 : 0 < ((k + 1 : ℕ) : ℝ) + Real.exp 1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg (k + 1)) (Real.exp_pos 1)
    have hxe2 : 0 < ((k + 2 : ℕ) : ℝ) + Real.exp 1 :=
      add_pos_of_nonneg_of_pos (Nat.cast_nonneg (k + 2)) (Real.exp_pos 1)
    have hu_diff : u2 - u1 ≤ 1 / (k + 1 : ℝ) := by
      rw [← Real.log_div hxe2.ne' hxe1.ne']
      calc
        Real.log ((((k + 2 : ℕ) : ℝ) + Real.exp 1) / (((k + 1 : ℕ) : ℝ) + Real.exp 1))
            ≤ (((k + 2 : ℕ) : ℝ) + Real.exp 1) / (((k + 1 : ℕ) : ℝ) + Real.exp 1) - 1 :=
              Real.log_le_sub_one_of_pos (div_pos hxe2 hxe1)
        _ = 1 / (((k + 1 : ℕ) : ℝ) + Real.exp 1) := by
              push_cast; field_simp [hxe1.ne']; ring
        _ ≤ 1 / (k + 1 : ℝ) := by
              refine one_div_le_one_div_of_le (by positivity) ?_
              push_cast; linarith [Real.exp_pos 1]
    have hlog_u : Real.log u2 - Real.log u1 ≤ ((k + 1 : ℝ) * u1)⁻¹ := by
      rw [← Real.log_div hu2.ne' hu1.ne']
      calc
        Real.log (u2 / u1) ≤ u2 / u1 - 1 := Real.log_le_sub_one_of_pos (div_pos hu2 hu1)
        _ = (u2 - u1) / u1 := by field_simp [hu1.ne']
        _ ≤ (1 / (k + 1 : ℝ)) / u1 := div_le_div_of_nonneg_right hu_diff hu1.le
        _ = ((k + 1 : ℝ) * u1)⁻¹ := by rw [one_div, div_eq_mul_inv, mul_inv]
    have hu1_pow : u1 ^ a ≤ u1 := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1_1 ha1
    have hq_le : weightQuot (logWeight a) (k + 1) ≤ Real.exp a * u1 :=
      (weightQuot_logWeight_le ha k).trans (mul_le_mul_of_nonneg_left hu1_pow (Real.exp_pos a).le)
    have hinv_le : ((k + 1 : ℝ) * u1)⁻¹ ≤
        Real.exp a * ((k + 1 : ℝ) * weightQuot (logWeight a) (k + 1))⁻¹ := by
      have hpos : 0 < (k + 1 : ℝ) * weightQuot (logWeight a) (k + 1) :=
        mul_pos (by positivity) (hM.weightQuot_pos (k + 1))
      have hmul : (k + 1 : ℝ) * weightQuot (logWeight a) (k + 1) ≤
          Real.exp a * ((k + 1 : ℝ) * u1) := by
        have := mul_le_mul_of_nonneg_left hq_le (by positivity : 0 ≤ (k + 1 : ℝ))
        linarith
      have h1 := inv_anti₀ hpos hmul
      rw [mul_inv] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
      rwa [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos a).ne', one_mul] at h2
    exact hlog_u.trans hinv_le
  have hsum_scaled :
      Summable (fun k : ℕ ↦ Real.exp a * ((k + 1 : ℝ) * weightQuot (logWeight a) (k + 1))⁻¹) :=
    hsum.mul_left (Real.exp a)
  have hnn : ∀ k : ℕ, 0 ≤ Real.exp a * ((k + 1 : ℝ) * weightQuot (logWeight a) (k + 1))⁻¹ :=
    fun k ↦ mul_nonneg (Real.exp_pos a).le (inv_nonneg.mpr
      (mul_nonneg (by positivity) (hM.weightQuot_pos (k + 1)).le))
  have hnot_top : ¬ Tendsto (fun n : ℕ ↦
      ∑ k ∈ Finset.range n,
        Real.exp a * ((k + 1 : ℝ) * weightQuot (logWeight a) (k + 1))⁻¹) atTop atTop :=
    (summable_iff_not_tendsto_nat_atTop_of_nonneg hnn).mp hsum_scaled
  apply hnot_top
  have htele : ∀ n : ℕ,
      Real.log (Real.log (((n + 1 : ℕ) : ℝ) + Real.exp 1)) -
        Real.log (Real.log (((1 : ℕ) : ℝ) + Real.exp 1)) ≤
      ∑ k ∈ Finset.range n,
        Real.exp a * ((k + 1 : ℝ) * weightQuot (logWeight a) (k + 1))⁻¹ := fun n ↦ by
    have hsum_sub :
        ∑ k ∈ Finset.range n,
          (Real.log (Real.log (((k + 2 : ℕ) : ℝ) + Real.exp 1)) -
            Real.log (Real.log (((k + 1 : ℕ) : ℝ) + Real.exp 1))) =
        Real.log (Real.log (((n + 1 : ℕ) : ℝ) + Real.exp 1)) -
          Real.log (Real.log (((1 : ℕ) : ℝ) + Real.exp 1)) := by
      have h := Finset.sum_range_sub
        (fun k : ℕ ↦ Real.log (Real.log (((k + 1 : ℕ) : ℝ) + Real.exp 1))) n
      simpa only [Nat.add_assoc, zero_add] using h
    rw [← hsum_sub]
    exact Finset.sum_le_sum fun k _ ↦ hstep k
  have hloglog : Tendsto (fun n : ℕ ↦
      Real.log (Real.log (((n + 1 : ℕ) : ℝ) + Real.exp 1)) -
        Real.log (Real.log (((1 : ℕ) : ℝ) + Real.exp 1))) atTop atTop :=
    ((Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_add
        tendsto_const_nhds))).atTop_add tendsto_const_nhds)
  exact tendsto_atTop_mono htele hloglog

/-- Upper bound on `ω_{logWeight a}(T)`: for `T > 0` with `v = T ^ (1/a) ≥ 2`,
`assocWeight (logWeight a) T ≤ a * exp v * log v`. -/
private lemma assocWeight_logWeight_le {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hv : 2 ≤ T ^ a⁻¹) :
    assocWeight (logWeight a) T ≤ a * Real.exp (T ^ a⁻¹) * Real.log (T ^ a⁻¹) := by
  let v : ℝ := T ^ a⁻¹
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hTv : T = v ^ a := by
    dsimp only [v]
    rw [← Real.rpow_mul hT.le, inv_mul_cancel₀ ha.ne', Real.rpow_one]
  have hlogT : Real.log T = a * Real.log v := by rw [hTv, Real.log_rpow hv0]
  have hlogv_nn : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  rw [assocWeight_def]
  refine ciSup_le fun k ↦ ?_
  let u : ℝ := Real.log ((k : ℝ) + Real.exp 1)
  have hu1 : 1 ≤ u := one_le_log_add_exp (Nat.cast_nonneg k)
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hterm : Real.log (T ^ k / logWeight a k) = a * (k : ℝ) * Real.log (v / u) := by
    rw [Real.log_div (pow_pos hT k).ne' (logWeight_pos a k).ne', Real.log_pow, hlogT,
      logWeight_def, Real.log_rpow hu0, Real.log_div hv0.ne' hu0.ne']
    ring
  rw [hterm]
  by_cases huv : u ≤ v
  · have hke : (k : ℝ) ≤ Real.exp v := by
      have hexp := Real.exp_le_exp.mpr huv
      rw [Real.exp_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (Real.exp_pos 1))] at hexp
      linarith [Real.exp_pos 1]
    have hlog_vu : Real.log (v / u) ≤ Real.log v :=
      Real.log_le_log (div_pos hv0 hu0) (div_le_self hv0.le hu1)
    have hlog_vu_nn : 0 ≤ Real.log (v / u) := Real.log_nonneg ((one_le_div hu0).mpr huv)
    calc
      a * (k : ℝ) * Real.log (v / u)
          ≤ a * Real.exp v * Real.log (v / u) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hke ha.le) hlog_vu_nn
      _ ≤ a * Real.exp v * Real.log v :=
            mul_le_mul_of_nonneg_left hlog_vu (mul_nonneg ha.le (Real.exp_pos v).le)
  · push Not at huv
    have hneg : Real.log (v / u) ≤ 0 :=
      Real.log_nonpos (div_nonneg hv0.le hu0.le) ((div_le_one hu0).mpr huv.le)
    have hlhs : a * (k : ℝ) * Real.log (v / u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le (Nat.cast_nonneg k)) hneg
    have hrhs : 0 ≤ a * Real.exp v * Real.log v :=
      mul_nonneg (mul_nonneg ha.le (Real.exp_pos v).le) hlogv_nn
    linarith

/-- Lower bound on `ω_{logWeight a}(T)`: for `T > 0` with `v = T ^ (1/a) ≥ 4`,
`(a / (2 * exp 2)) * exp v / v ≤ assocWeight (logWeight a) T`. -/
private lemma assocWeight_logWeight_ge {a T : ℝ} (ha : 0 < a) (hT : 0 < T)
    (hv : 4 ≤ T ^ a⁻¹) :
    (a / (2 * Real.exp 2)) * Real.exp (T ^ a⁻¹) / (T ^ a⁻¹) ≤ assocWeight (logWeight a) T := by
  let v : ℝ := T ^ a⁻¹
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hTv : T = v ^ a := by
    dsimp only [v]
    rw [← Real.rpow_mul hT.le, inv_mul_cancel₀ ha.ne', Real.rpow_one]
  have hlogT : Real.log T = a * Real.log v := by rw [hTv, Real.log_rpow hv0]
  let k : ℕ := Nat.floor (Real.exp (v - 2))
  have hk_le : (k : ℝ) ≤ Real.exp (v - 2) := Nat.floor_le (Real.exp_pos _).le
  have hk_ge_sub : Real.exp (v - 2) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
  have hexp_ge2 : 2 ≤ Real.exp (v - 2) := by
    have h1 : (2 : ℝ) ≤ v - 2 := by linarith
    have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr h1)
  have hk_ge : Real.exp (v - 2) / 2 ≤ (k : ℝ) := by linarith
  have hke_le : (k : ℝ) + Real.exp 1 ≤ Real.exp (v - 1) := by
    have he_le : Real.exp 1 ≤ Real.exp (v - 2) := Real.exp_le_exp.mpr (by linarith)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      (k : ℝ) + Real.exp 1 ≤ Real.exp (v - 2) + Real.exp (v - 2) := by linarith
      _ = 2 * Real.exp (v - 2) := by ring
      _ ≤ Real.exp 1 * Real.exp (v - 2) :=
        mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
      _ = Real.exp (v - 1) := by rw [← Real.exp_add]; congr 1; ring
  let u : ℝ := Real.log ((k : ℝ) + Real.exp 1)
  have hu0 : 0 < u := log_add_exp_pos (Nat.cast_nonneg k)
  have hu_le : u ≤ v - 1 := by
    calc
      u ≤ Real.log (Real.exp (v - 1)) :=
        Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (Real.exp_pos 1)) hke_le
      _ = v - 1 := Real.log_exp (v - 1)
  have hlog_vu_ge : 1 / v ≤ Real.log (v / u) := by
    have hv1 : 0 < v - 1 := by linarith
    have hratio : v / (v - 1) ≤ v / u := div_le_div_of_nonneg_left hv0.le hu0 hu_le
    calc
      1 / v = 1 - (v / (v - 1))⁻¹ := by field_simp [hv0.ne', hv1.ne']; ring
      _ ≤ Real.log (v / (v - 1)) := Real.one_sub_inv_le_log_of_pos (div_pos hv0 hv1)
      _ ≤ Real.log (v / u) := Real.log_le_log (div_pos hv0 hv1) hratio
  have hterm : Real.log (T ^ k / logWeight a k) = a * (k : ℝ) * Real.log (v / u) := by
    rw [Real.log_div (pow_pos hT k).ne' (logWeight_pos a k).ne', Real.log_pow, hlogT,
      logWeight_def, Real.log_rpow hu0, Real.log_div hv0.ne' hu0.ne']
    ring
  have hle_w : Real.log (T ^ k / logWeight a k) ≤ assocWeight (logWeight a) T :=
    (isWeightSeq_logWeight ha.le).le_assocWeight (isProperWeight_logWeight ha) hT k
  rw [hterm] at hle_w
  refine le_trans ?_ hle_w
  have hsplit : (a / (2 * Real.exp 2)) * Real.exp v / v =
      a * (Real.exp (v - 2) / 2) * (1 / v) := by
    rw [Real.exp_sub]
    field_simp [(Real.exp_pos 2).ne', hv0.ne']
  rw [hsplit]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hk_ge ha.le) hlog_vu_ge (by positivity)
    (mul_nonneg ha.le (Nat.cast_nonneg k))

/-- For every `a > 0`, `logWeight a` satisfies the scale-growth condition `(G_{1/a})`. -/
theorem hasScaleGrowth_logWeight_inv {a : ℝ} (ha : 0 < a) :
    HasScaleGrowth (logWeight a) a⁻¹ := by
  let δ : ℝ := 1 - (2 : ℝ) ^ (-a⁻¹)
  have h2pow_lt : (2 : ℝ) ^ (-a⁻¹) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (inv_pos.mpr ha))
  have hδ : 0 < δ := sub_pos.mpr h2pow_lt
  refine ⟨2, by norm_num, δ / 2, by positivity, ?_⟩
  have hv_top : Tendsto (fun T : ℝ ↦ T ^ a⁻¹) atTop atTop := tendsto_rpow_atTop (inv_pos.mpr ha)
  have hv2_top : Tendsto (fun T : ℝ ↦ (T / 2) ^ a⁻¹) atTop atTop :=
    hv_top.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hlog_div : Tendsto (fun v : ℝ ↦ Real.log v / v) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog_small : ∀ᶠ v : ℝ in atTop,
      2 * Real.log v + |Real.log a| + |Real.log (a / (2 * Real.exp 2))| ≤ (δ / 2) * v := by
    have h1 : ∀ᶠ v : ℝ in atTop, Real.log v / v < δ / 8 :=
      hlog_div.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 8))
    let C : ℝ := |Real.log a| + |Real.log (a / (2 * Real.exp 2))|
    filter_upwards [h1, eventually_gt_atTop (0 : ℝ),
      eventually_ge_atTop (4 * C / δ)] with v hv1 hv0 hvC
    have hlogv : Real.log v ≤ (δ / 8) * v := ((div_lt_iff₀ hv0).mp hv1).le
    have hC_le : C ≤ (δ / 4) * v := by
      have := (div_le_iff₀ hδ).mp hvC
      linarith
    linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ), hv_top.eventually (eventually_ge_atTop (4 : ℝ)),
    hv2_top.eventually (eventually_ge_atTop (4 : ℝ)), hv_top.eventually hlog_small] with
    T hT hv4 hv2 hsmall
  let v : ℝ := T ^ a⁻¹
  let v' : ℝ := (T / 2) ^ a⁻¹
  have hv0 : 0 < v := lt_of_lt_of_le (by norm_num) hv4
  have hv'0 : 0 < v' := lt_of_lt_of_le (by norm_num) hv2
  have hv'_eq : v' = (2 : ℝ) ^ (-a⁻¹) * v := by
    dsimp only [v, v']
    rw [div_eq_mul_inv, Real.mul_rpow hT.le (by norm_num),
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num), mul_comm]
  have hlo : v - Real.log v + Real.log (a / (2 * Real.exp 2)) ≤
      logAssocWeight (logWeight a) T := by
    have hge := assocWeight_logWeight_ge ha hT hv4
    have hpos : 0 < (a / (2 * Real.exp 2)) * Real.exp v / v := by positivity
    have hlog := Real.log_le_log hpos hge
    rw [Real.log_div (by positivity) hv0.ne', Real.log_mul (by positivity) (Real.exp_pos v).ne',
      Real.log_exp] at hlog
    rw [logAssocWeight_apply]
    linarith
  have hhi : logAssocWeight (logWeight a) (T / 2) ≤ v' + Real.log a + Real.log (Real.log v') := by
    have hT2 : 0 < T / 2 := by linarith
    have hle := assocWeight_logWeight_le ha hT2 (by linarith)
    have hw_pos : 0 < assocWeight (logWeight a) (T / 2) :=
      lt_of_lt_of_le (by positivity) (assocWeight_logWeight_ge ha hT2 hv2)
    have hlogv'_pos : 0 < Real.log v' := Real.log_pos (by linarith)
    have hlog := Real.log_le_log hw_pos hle
    rw [Real.log_mul (by positivity) hlogv'_pos.ne',
      Real.log_mul ha.ne' (Real.exp_pos v').ne', Real.log_exp] at hlog
    rw [logAssocWeight_apply]
    linarith
  have hloglog_le : Real.log (Real.log v') ≤ Real.log v := by
    have h1 : Real.log v' ≤ v' := (Real.log_le_sub_one_of_pos hv'0).trans (by linarith)
    have h2 : v' ≤ v := by
      rw [hv'_eq]
      nlinarith
    exact Real.log_le_log (Real.log_pos (by linarith)) (h1.trans h2)
  have hdiff_v : v - v' = δ * v := by rw [hv'_eq]; dsimp only [δ]; ring
  have hsub1 : -|Real.log a| ≤ -Real.log a := neg_le_neg (le_abs_self _)
  have hsub2 : -|Real.log (a / (2 * Real.exp 2))| ≤ Real.log (a / (2 * Real.exp 2)) :=
    neg_abs_le _
  linarith

/-- Proposition `prop:log-weights`: for `0 < a ≤ 1`, `logWeight a` satisfies `(G_β)` for every
`β < 1` (and in particular every `0 ≤ β < 1`). -/
theorem hasScaleGrowth_logWeight {a β : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hβ : β < 1) :
    HasScaleGrowth (logWeight a) β := by
  have hinv : 1 ≤ a⁻¹ := one_le_inv₀ ha |>.mpr ha1
  exact (hasScaleGrowth_logWeight_inv ha).mono (hβ.le.trans hinv)

/-- For every `a > 0`, `logWeight a` has moderate growth. -/
theorem hasModerateGrowth_logWeight {a : ℝ} (ha : 0 < a) : HasModerateGrowth (logWeight a) :=
  ((isWeightSeq_logWeight ha.le).hasScaleGrowth_zero_iff_hasModerateGrowth
    (isProperWeight_logWeight ha)).mp
    ((hasScaleGrowth_logWeight_inv ha).mono (inv_pos.mpr ha).le)

/-- For every `a > 0`, `logWeight a` is differentiation-stable. -/
theorem isDiffStable_logWeight {a : ℝ} (ha : 0 < a) : IsDiffStable (logWeight a) :=
  (isWeightSeq_logWeight ha.le).isDiffStable_of_hasModerateGrowth (hasModerateGrowth_logWeight ha)

/-! ### Positive and negative witnesses separating weight classes -/

/-- The constant weight `M_k = 1` is a weight sequence. -/
theorem isWeightSeq_const_one : IsWeightSeq (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [isWeightSeq_iff]
  exact ⟨rfl, monotone_const, fun _ _ ↦ by norm_num⟩

/-- The constant weight `M_k = 1` is differentiation-stable. -/
theorem isDiffStable_const_one : IsDiffStable (fun _ : ℕ ↦ (1 : ℝ)) :=
  ⟨1, le_rfl, fun _ ↦ by simp⟩

/-- The constant weight `M_k = 1` is quasianalytic (its series is the harmonic series). -/
theorem isQuasianalyticWeight_const_one : IsQuasianalyticWeight (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [isQuasianalyticWeight_iff]
  intro hsum
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1]
  simpa [Nat.cast_add, Nat.cast_one] using hsum

/-- The constant weight `M_k = 1` has moderate growth. -/
theorem hasModerateGrowth_const_one : HasModerateGrowth (fun _ : ℕ ↦ (1 : ℝ)) :=
  ⟨1, le_rfl, fun _ _ ↦ by simp⟩

/-- The constant weight `M_k = 1` is not proper (it corresponds to the real-analytic class). -/
theorem not_isProperWeight_const_one : ¬ IsProperWeight (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [isProperWeight_iff, tendsto_atTop_atTop]
  intro h
  rcases h 2 with ⟨N, hN⟩
  have hle := hN N le_rfl
  simp only [Real.one_rpow] at hle
  linarith

/-- The Gevrey factorial weight `M_k = k!` is a weight sequence. -/
theorem isWeightSeq_factorial : IsWeightSeq (fun k : ℕ ↦ (k.factorial : ℝ)) := by
  rw [isWeightSeq_iff]
  refine ⟨by simp, fun m n hmn ↦ Nat.cast_le.mpr (Nat.factorial_le hmn), fun k hk ↦ ?_⟩
  have h1 : k.factorial = k * (k - 1).factorial := by
    cases k with
    | zero => omega
    | succ n => simp [Nat.factorial_succ]
  have h2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hnat : k.factorial ^ 2 ≤ (k - 1).factorial * (k + 1).factorial := by
    calc
      k.factorial ^ 2 = (k * (k - 1).factorial) * k.factorial := by rw [sq, ← h1]
      _ ≤ ((k + 1) * (k - 1).factorial) * k.factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ k))
      _ = (k - 1).factorial * ((k + 1) * k.factorial) := by ring
      _ = (k - 1).factorial * (k + 1).factorial := by rw [h2]
  exact_mod_cast hnat

/-- The Gevrey factorial weight `M_k = k!` is proper. -/
theorem isProperWeight_factorial : IsProperWeight (fun k : ℕ ↦ (k.factorial : ℝ)) := by
  rw [isWeightSeq_factorial.isProperWeight_iff_tendsto_weightQuot]
  have heq : (fun k : ℕ ↦ ((k + 1).factorial : ℝ) / (k.factorial : ℝ)) =
      fun k : ℕ ↦ (k : ℝ) + 1 := by
    ext k
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hpos : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hpos]
  rw [heq]
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- The Gevrey factorial weight `M_k = k!` is not quasianalytic
(its series is `∑ 1 / (k + 1) ^ 2`). -/
theorem not_isQuasianalyticWeight_factorial :
    ¬ IsQuasianalyticWeight (fun k : ℕ ↦ (k.factorial : ℝ)) := by
  rw [isQuasianalyticWeight_iff, not_not]
  have heq : (fun k : ℕ ↦ (k.factorial : ℝ) / ((k + 1 : ℝ) * ((k + 1).factorial : ℝ))) =
      fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    ext k
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hpos : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos, h1]
  rw [heq]
  have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).mpr hsum

/-- The Gevrey factorial weight `M_k = k!` has moderate growth (with `H = 2`). -/
theorem hasModerateGrowth_factorial : HasModerateGrowth (fun k : ℕ ↦ (k.factorial : ℝ)) := by
  refine ⟨2, by norm_num, fun j k ↦ ?_⟩
  have hnat : (j + k).factorial ≤ 2 ^ (j + k) * j.factorial * k.factorial := by
    have hchoose : (j + k).choose j ≤ 2 ^ (j + k) := Nat.choose_le_two_pow (j + k) j
    have hmul := Nat.mul_le_mul_right (j.factorial * k.factorial) hchoose
    have hident : (j + k).choose j * (j.factorial * k.factorial) = (j + k).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j k)
      simpa [Nat.add_sub_cancel_left, mul_assoc] using h
    simpa [hident, mul_assoc] using hmul
  dsimp only
  exact_mod_cast hnat

/-- The Gevrey factorial weight `M_k = k!` is differentiation-stable. -/
theorem isDiffStable_factorial : IsDiffStable (fun k : ℕ ↦ (k.factorial : ℝ)) :=
  isWeightSeq_factorial.isDiffStable_of_hasModerateGrowth hasModerateGrowth_factorial

/-- The super-exponential weight `M_k = 2 ^ (k ^ 2)` is a weight sequence. -/
theorem isWeightSeq_two_pow_sq : IsWeightSeq (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) := by
  rw [isWeightSeq_iff]
  refine ⟨by norm_num, fun m n hmn ↦
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left hmn 2), fun k hk ↦ ?_⟩
  rw [← pow_mul, ← pow_add]
  refine pow_le_pow_right₀ (by norm_num) ?_
  have h : (k - 1) ^ 2 + (k + 1) ^ 2 = 2 * k ^ 2 + 2 := by
    zify [hk]; ring
  omega

/-- The super-exponential weight `M_k = 2 ^ (k ^ 2)` is proper. -/
theorem isProperWeight_two_pow_sq : IsProperWeight (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) := by
  rw [isWeightSeq_two_pow_sq.isProperWeight_iff_tendsto_weightQuot]
  have heq : (fun k : ℕ ↦ (2 : ℝ) ^ ((k + 1) ^ 2) / (2 : ℝ) ^ (k ^ 2)) =
      fun k : ℕ ↦ (2 : ℝ) ^ (2 * k + 1) := by
    ext k
    have hexp : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
    rw [hexp, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]
  rw [heq]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
    (Filter.tendsto_atTop_mono (fun k ↦ by omega : ∀ k : ℕ, k ≤ 2 * k + 1) tendsto_id)

/-- The super-exponential weight `M_k = 2 ^ (k ^ 2)` is differentiation-stable (with `D = 4`). -/
theorem isDiffStable_two_pow_sq : IsDiffStable (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) := by
  refine ⟨4, by norm_num, fun k ↦ ?_⟩
  dsimp only
  have h4 : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (2 * k + 2) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    congr 1
  rw [h4, ← pow_add]
  refine pow_le_pow_right₀ (by norm_num) ?_
  have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
  omega

/-- The super-exponential weight `M_k = 2 ^ (k ^ 2)` does not have moderate growth,
separating `IsDiffStable` from `HasModerateGrowth`. -/
theorem not_hasModerateGrowth_two_pow_sq :
    ¬ HasModerateGrowth (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) := by
  rintro ⟨H, hH1, hH⟩
  rcases exists_nat_gt (Real.log H / Real.log 2) with ⟨m, hm⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH_lt : H < (2 : ℝ) ^ m := by
    have hlt := (div_lt_iff₀ hlog2).mp hm
    have hexp := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_log (by linarith : 0 < H), ← Real.log_pow, Real.exp_log (by positivity)] at hexp
    exact hexp
  let k : ℕ := m + 1
  have hstep := hH k k
  dsimp only at hstep
  have hexp_lhs : (k + k) ^ 2 = 2 * k ^ 2 + (k ^ 2 + k ^ 2) := by ring
  rw [hexp_lhs, mul_assoc, ← pow_add (2 : ℝ) (k ^ 2), pow_add (2 : ℝ) (2 * k ^ 2)] at hstep
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k ^ 2 + k ^ 2) := by positivity
  have hcancel : (2 : ℝ) ^ (2 * k ^ 2) ≤ H ^ (k + k) := le_of_mul_le_mul_right hstep hpos
  have hHpow : H ^ (k + k) < ((2 : ℝ) ^ m) ^ (k + k) :=
    pow_lt_pow_left₀ hH_lt (by linarith) (by omega)
  have hpow_le : ((2 : ℝ) ^ m) ^ (k + k) < (2 : ℝ) ^ (2 * k ^ 2) := by
    rw [← pow_mul]
    refine pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) ?_
    have : m * (k + k) < 2 * k ^ 2 := by
      dsimp only [k]; nlinarith
    exact this
  linarith

/-- The super-exponential weight `M_k = 2 ^ (k ^ 2)` fails `(G_0)`. -/
theorem not_hasScaleGrowth_zero_two_pow_sq :
    ¬ HasScaleGrowth (fun k : ℕ ↦ (2 : ℝ) ^ (k ^ 2)) 0 :=
  fun h ↦ not_hasModerateGrowth_two_pow_sq
    ((isWeightSeq_two_pow_sq.hasScaleGrowth_zero_iff_hasModerateGrowth
      isProperWeight_two_pow_sq).mp h)

end

end Ultradifferentiable
