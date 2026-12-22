/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bernoulli–Verhulst Generalized Logistic Differential Equations

Closed-form trajectory calculus, Bernoulli linearization uniqueness, carrying-capacity asymptotics,
shape-exponent comparison, inflection peak growth rate, and sharpness witnesses for the scalar
Bernoulli–Verhulst (Richards) generalized logistic differential equation
`y'(t) = r * y(t) * (1 - (y(t) / K) ^ θ)`:

1. **Vector field, solution predicates, and closed-form trajectory**:
   `ODE.bernoulliVerhulstField`, `ODE.IsBernoulliVerhulstSolOn`, `ODE.IsBernoulliVerhulstSol`,
   `ODE.bernoulliVerhulstDenom`, and `ODE.bernoulliVerhulstSol`, together with ratio-power and
   affine-combination representations.
2. **Initial values, positivity domains, equilibrium, and Verhulst specialization**:
   initial evaluations at `t₀`, lower bound `1 ≤ bernoulliVerhulstDenom` and forward positivity on
   `[t₀, ∞)`, global positivity on `ℝ` for `0 < y₀ ≤ K`, carrying-capacity constancy at `y₀ = K`,
   and specialization at `θ = 1` to the classical Verhulst logistic formula.
3. **Pointwise differentiation, forward positivity invariance, and IVP equivalence**:
   pointwise derivative `ODE.hasDerivAt_bernoulliVerhulstSol` on positivity domains, forward
   positivity preservation `ODE.pos_of_isBernoulliVerhulstSolOn_Icc`, Bernoulli linearization
   uniqueness `ODE.eqOn_bernoulliVerhulstSol_of_isBernoulliVerhulstSolOn` via constancy of
   `exp (r * θ * (t - t₀)) * (y(t) ^ (-θ) - K ^ (-θ))`, and unconditional IVP equivalence
   `ODE.isBernoulliVerhulstSolOn_Icc_iff_eqOn` on `[t₀, t₁]`.
4. **Monotonicity, Malthusian envelope, asymptotic limit, and supremum**:
   sub-capacity bounds `y(t) < K` and `y(t) ≤ K`, strict and non-strict monotonicity on `[t₀, ∞)`,
   exponential upper bound `ODE.bernoulliVerhulstSol_le_exp_mul`, convergence
   `ODE.tendsto_bernoulliVerhulstSol_atTop` to `K` for all `y₀ > 0`, and least upper bound
   `ODE.sSup_bernoulliVerhulstSol_image_Ici` equal to `K` when `0 < y₀ ≤ K`.
5. **Shape-exponent speed comparison and inflection peak growth rate**:
   strict `θ`-monotonicity `ODE.bernoulliVerhulstSol_lt_of_theta_lt` for `0 < y₀ < K` and `t₀ < t`,
   and unique global peak growth rate `r * K * θ / (1 + θ) ^ (1 + 1 / θ)` attained on `(0, ∞)` at
   `ODE.bernoulliVerhulstInflectionLevel K θ = K * (1 + θ) ^ (-(1 / θ))`.
6. **Fractional positive witness and negative-exponent finite-time extinction sharpness**:
   `ODE.exists_bernoulliVerhulstSol_strictMono_witness` (`θ = 1 / 2`) and
   `ODE.exists_neg_theta_finite_time_extinction` (`θ = -1 < 0`, hitting `0` at `t = log 2`).

## Main declarations

- `ODE.bernoulliVerhulstField`, `ODE.IsBernoulliVerhulstSolOn`, `ODE.IsBernoulliVerhulstSol`,
  `ODE.bernoulliVerhulstDenom`, `ODE.bernoulliVerhulstSol`,
  `ODE.bernoulliVerhulstDenom_eq_div_rpow`, `ODE.bernoulliVerhulstSol_eq_div_rpow`.
- `ODE.bernoulliVerhulstDenom_self`, `ODE.bernoulliVerhulstSol_self`,
  `ODE.one_le_bernoulliVerhulstDenom_of_le`, `ODE.bernoulliVerhulstDenom_pos_of_le`,
  `ODE.bernoulliVerhulstSol_pos_of_le`, `ODE.bernoulliVerhulstDenom_pos_of_le_carryingCapacity`,
  `ODE.bernoulliVerhulstSol_pos_of_le_carryingCapacity`, `ODE.bernoulliVerhulstSol_eq_const_of_eq`,
  `ODE.bernoulliVerhulstSol_theta_one`, `ODE.bernoulliVerhulstSol_theta_one_eq_verhulst`.
- `ODE.hasDerivAt_bernoulliVerhulstSol`, `ODE.isBernoulliVerhulstSolOn_Ici`,
  `ODE.isBernoulliVerhulstSolOn_Icc`, `ODE.isBernoulliVerhulstSol_of_le_carryingCapacity`,
  `ODE.pos_of_isBernoulliVerhulstSolOn_Icc`,
  `ODE.bernoulliVerhulstDenom_pos_of_isBernoulliVerhulstSolOn`,
  `ODE.eqOn_bernoulliVerhulstSol_of_isBernoulliVerhulstSolOn`,
  `ODE.isBernoulliVerhulstSolOn_Icc_iff_denom_pos_and_eqOn`,
  `ODE.isBernoulliVerhulstSolOn_Icc_iff_eqOn`.
- `ODE.bernoulliVerhulstSol_lt_of_lt`, `ODE.bernoulliVerhulstSol_le_of_le`,
  `ODE.strictMono_bernoulliVerhulstSol`, `ODE.strictMonoOn_bernoulliVerhulstSol_Ici`,
  `ODE.monotone_bernoulliVerhulstSol`, `ODE.monotoneOn_bernoulliVerhulstSol_Ici`,
  `ODE.bernoulliVerhulstSol_le_exp_mul`, `ODE.tendsto_bernoulliVerhulstSol_atTop`,
  `ODE.sSup_bernoulliVerhulstSol_image_Ici`.
- `ODE.bernoulliVerhulstSol_lt_of_theta_lt`, `ODE.bernoulliVerhulstInflectionLevel`,
  `ODE.bernoulliVerhulstInflectionLevel_pos`, `ODE.bernoulliVerhulstInflectionLevel_lt`,
  `ODE.bernoulliVerhulstField_inflectionLevel`, `ODE.bernoulliVerhulstField_le_peak`,
  `ODE.bernoulliVerhulstField_eq_peak_iff`.
- `ODE.exists_bernoulliVerhulstSol_strictMono_witness`,
  `ODE.exists_neg_theta_finite_time_extinction`.

## References

* Jacques Demongeot, Pierre Magal, Kayode Oshnubi, *Forecasting the changes between endemic and
  epidemic phases of a contagious disease, with the example of COVID-19*, arXiv:2309.17026
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace ODE

/-! ## Generalized Logistic Vector Field, Solutions, and Closed-Form Trajectory -/

section CoreDefs

/-- The Bernoulli–Verhulst (Richards) generalized logistic scalar vector field
`f(y) = r * y * (1 - (y / K) ^ θ)` with Malthusian growth rate `r`, carrying capacity `K`, and
shape exponent `θ`. -/
def bernoulliVerhulstField (r K θ y : ℝ) : ℝ := r * y * (1 - (y / K) ^ θ)

theorem bernoulliVerhulstField_def (r K θ : ℝ) :
    bernoulliVerhulstField r K θ = fun y ↦ r * y * (1 - (y / K) ^ θ) := rfl

@[simp, grind =] theorem bernoulliVerhulstField_apply (r K θ y : ℝ) :
    bernoulliVerhulstField r K θ y = r * y * (1 - (y / K) ^ θ) := rfl

/-- At `y = 0`, `ODE.bernoulliVerhulstField` vanishes. -/
theorem bernoulliVerhulstField_zero (r K θ : ℝ) : bernoulliVerhulstField r K θ 0 = 0 := by simp

/-- At any nonzero carrying capacity `K ≠ 0`, `ODE.bernoulliVerhulstField r K θ K = 0`. -/
theorem bernoulliVerhulstField_self {r K θ : ℝ} (hK : K ≠ 0) :
    bernoulliVerhulstField r K θ K = 0 := by simp [div_self hK]

/-- Ratio-power representation `r * y * (1 - y ^ θ / K ^ θ)` of `ODE.bernoulliVerhulstField`
for `0 ≤ y` and `0 ≤ K`. -/
theorem bernoulliVerhulstField_eq_div_rpow {r K θ y : ℝ} (hy : 0 ≤ y) (hK : 0 ≤ K) :
    bernoulliVerhulstField r K θ y = r * y * (1 - y ^ θ / K ^ θ) := by
  rw [bernoulliVerhulstField_apply, Real.div_rpow hy hK θ]

/-- A function `y : ℝ → ℝ` solves the Bernoulli–Verhulst ODE `y' = f_{r,K,θ}(y)` within a subset
`s ⊆ ℝ` if at every `t ∈ s`, `y` has within-set derivative `bernoulliVerhulstField r K θ (y t)`
at `t`. -/
def IsBernoulliVerhulstSolOn (r K θ : ℝ) (y : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt y (bernoulliVerhulstField r K θ (y t)) s t

theorem isBernoulliVerhulstSolOn_def (r K θ : ℝ) (y : ℝ → ℝ) (s : Set ℝ) :
    IsBernoulliVerhulstSolOn r K θ y s =
      ∀ t ∈ s, HasDerivWithinAt y (bernoulliVerhulstField r K θ (y t)) s t := rfl

@[simp, grind =] theorem isBernoulliVerhulstSolOn_iff (r K θ : ℝ) (y : ℝ → ℝ) (s : Set ℝ) :
    IsBernoulliVerhulstSolOn r K θ y s ↔
      ∀ t ∈ s, HasDerivWithinAt y (bernoulliVerhulstField r K θ (y t)) s t := Iff.rfl

/-- Subset monotonicity of `ODE.IsBernoulliVerhulstSolOn`. -/
theorem IsBernoulliVerhulstSolOn.mono {r K θ : ℝ} {y : ℝ → ℝ} {s₁ s₂ : Set ℝ}
    (hy : IsBernoulliVerhulstSolOn r K θ y s₂) (hs : s₁ ⊆ s₂) :
    IsBernoulliVerhulstSolOn r K θ y s₁ :=
  fun t ht ↦ (hy t (hs ht)).mono hs

/-- Every Bernoulli–Verhulst solution on `s` is continuous on `s`. -/
theorem IsBernoulliVerhulstSolOn.continuousOn {r K θ : ℝ} {y : ℝ → ℝ} {s : Set ℝ}
    (hy : IsBernoulliVerhulstSolOn r K θ y s) : ContinuousOn y s :=
  fun t ht ↦ (hy t ht).continuousWithinAt

/-- Congruence of `ODE.IsBernoulliVerhulstSolOn` under pointwise equality on `s`. -/
theorem IsBernoulliVerhulstSolOn.congr {r K θ : ℝ} {y₁ y₂ : ℝ → ℝ} {s : Set ℝ}
    (hy₁ : IsBernoulliVerhulstSolOn r K θ y₁ s) (heq : EqOn y₂ y₁ s) :
    IsBernoulliVerhulstSolOn r K θ y₂ s :=
  fun t ht ↦ by rw [heq ht]; exact (hy₁ t ht).congr heq (heq ht)

/-- A function `y : ℝ → ℝ` solves the Bernoulli–Verhulst ODE `y' = f_{r,K,θ}(y)` globally on `ℝ`. -/
def IsBernoulliVerhulstSol (r K θ : ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt y (bernoulliVerhulstField r K θ (y t)) t

theorem isBernoulliVerhulstSol_def (r K θ : ℝ) (y : ℝ → ℝ) :
    IsBernoulliVerhulstSol r K θ y =
      ∀ t, HasDerivAt y (bernoulliVerhulstField r K θ (y t)) t := rfl

@[simp, grind =] theorem isBernoulliVerhulstSol_iff (r K θ : ℝ) (y : ℝ → ℝ) :
    IsBernoulliVerhulstSol r K θ y ↔
      ∀ t, HasDerivAt y (bernoulliVerhulstField r K θ (y t)) t := Iff.rfl

/-- Every global Bernoulli–Verhulst solution restricts to a solution on any subset `s ⊆ ℝ`. -/
theorem IsBernoulliVerhulstSol.on {r K θ : ℝ} {y : ℝ → ℝ}
    (hy : IsBernoulliVerhulstSol r K θ y) (s : Set ℝ) : IsBernoulliVerhulstSolOn r K θ y s :=
  fun t _ ↦ (hy t).hasDerivWithinAt

/-- Every global Bernoulli–Verhulst solution is continuous on `ℝ`. -/
theorem IsBernoulliVerhulstSol.continuous {r K θ : ℝ} {y : ℝ → ℝ}
    (hy : IsBernoulliVerhulstSol r K θ y) : Continuous y :=
  continuous_iff_continuousAt.mpr fun t ↦ (hy t).continuousAt

/-- Denominator factor `1 + (y₀ / K) ^ θ * (exp (r * θ * (t - t₀)) - 1)` of the closed-form
Bernoulli–Verhulst trajectory. -/
def bernoulliVerhulstDenom (r K θ t₀ y₀ t : ℝ) : ℝ :=
  1 + (y₀ / K) ^ θ * (Real.exp (r * θ * (t - t₀)) - 1)

theorem bernoulliVerhulstDenom_def (r K θ t₀ y₀ : ℝ) :
    bernoulliVerhulstDenom r K θ t₀ y₀ =
      fun t ↦ 1 + (y₀ / K) ^ θ * (Real.exp (r * θ * (t - t₀)) - 1) := rfl

@[grind =] theorem bernoulliVerhulstDenom_apply (r K θ t₀ y₀ t : ℝ) :
    bernoulliVerhulstDenom r K θ t₀ y₀ t =
      1 + (y₀ / K) ^ θ * (Real.exp (r * θ * (t - t₀)) - 1) := rfl

/-- Ratio-power equivalence for `ODE.bernoulliVerhulstDenom` when `0 ≤ y₀` and `0 ≤ K`, rewriting
`(y₀ / K) ^ θ` as `y₀ ^ θ / K ^ θ`. -/
theorem bernoulliVerhulstDenom_eq_div_rpow {r K θ t₀ y₀ t : ℝ} (hy₀ : 0 ≤ y₀) (hK : 0 ≤ K) :
    bernoulliVerhulstDenom r K θ t₀ y₀ t =
      1 + (y₀ ^ θ / K ^ θ) * (Real.exp (r * θ * (t - t₀)) - 1) := by
  rw [bernoulliVerhulstDenom_apply, Real.div_rpow hy₀ hK θ]

/-- Affine-combination rearrangement `(1 - (y₀ / K) ^ θ) + (y₀ / K) ^ θ * exp (r * θ * (t - t₀))`
of `ODE.bernoulliVerhulstDenom`. -/
theorem bernoulliVerhulstDenom_eq_sub_add_mul_exp (r K θ t₀ y₀ t : ℝ) :
    bernoulliVerhulstDenom r K θ t₀ y₀ t =
      (1 - (y₀ / K) ^ θ) + (y₀ / K) ^ θ * Real.exp (r * θ * (t - t₀)) := by
  rw [bernoulliVerhulstDenom_apply]; ring

/-- Closed-form Bernoulli–Verhulst trajectory
`y(t) = exp (r * (t - t₀)) * y₀ / bernoulliVerhulstDenom r K θ t₀ y₀ t ^ (1 / θ)`. -/
def bernoulliVerhulstSol (r K θ t₀ y₀ t : ℝ) : ℝ :=
  Real.exp (r * (t - t₀)) * y₀ / bernoulliVerhulstDenom r K θ t₀ y₀ t ^ (1 / θ)

theorem bernoulliVerhulstSol_def (r K θ t₀ y₀ : ℝ) :
    bernoulliVerhulstSol r K θ t₀ y₀ =
      fun t ↦ Real.exp (r * (t - t₀)) * y₀ / bernoulliVerhulstDenom r K θ t₀ y₀ t ^ (1 / θ) := rfl

@[grind =] theorem bernoulliVerhulstSol_apply (r K θ t₀ y₀ t : ℝ) :
    bernoulliVerhulstSol r K θ t₀ y₀ t =
      Real.exp (r * (t - t₀)) * y₀ / bernoulliVerhulstDenom r K θ t₀ y₀ t ^ (1 / θ) := rfl

/-- Ratio-power representation of `ODE.bernoulliVerhulstSol` for `0 ≤ y₀` and `0 ≤ K`. -/
theorem bernoulliVerhulstSol_eq_div_rpow {r K θ t₀ y₀ t : ℝ} (hy₀ : 0 ≤ y₀) (hK : 0 ≤ K) :
    bernoulliVerhulstSol r K θ t₀ y₀ t =
      Real.exp (r * (t - t₀)) * y₀ /
        (1 + (y₀ ^ θ / K ^ θ) * (Real.exp (r * θ * (t - t₀)) - 1)) ^ (1 / θ) := by
  rw [bernoulliVerhulstSol_apply, bernoulliVerhulstDenom_eq_div_rpow hy₀ hK]

end CoreDefs

/-! ## Initial Values, Positivity Domains, Equilibrium, and Verhulst Specialization -/

section DomainAndSpecializations

/-- At the initial time `t₀`, `ODE.bernoulliVerhulstDenom` evaluates to `1`. -/
@[simp, grind =] theorem bernoulliVerhulstDenom_self (r K θ t₀ y₀ : ℝ) :
    bernoulliVerhulstDenom r K θ t₀ y₀ t₀ = 1 := by simp [bernoulliVerhulstDenom_apply]

/-- At the initial time `t₀`, `ODE.bernoulliVerhulstSol` evaluates to the initial value `y₀`. -/
@[simp, grind =] theorem bernoulliVerhulstSol_self (r K θ t₀ y₀ : ℝ) :
    bernoulliVerhulstSol r K θ t₀ y₀ t₀ = y₀ := by simp [bernoulliVerhulstSol_apply]

/-- Forward lower bound `1 ≤ bernoulliVerhulstDenom r K θ t₀ y₀ t` for `r, K, θ, y₀ > 0` and
`t₀ ≤ t`. -/
theorem one_le_bernoulliVerhulstDenom_of_le {r K θ t₀ y₀ t : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ) (hy₀ : 0 < y₀) (ht : t₀ ≤ t) :
    1 ≤ bernoulliVerhulstDenom r K θ t₀ y₀ t := by
  rw [bernoulliVerhulstDenom_apply]
  have ha : 0 ≤ (y₀ / K) ^ θ := Real.rpow_nonneg (div_nonneg hy₀.le hK.le) θ
  have hexp : 1 ≤ Real.exp (r * θ * (t - t₀)) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg hr.le hθ.le) (sub_nonneg.mpr ht))
  linarith [mul_nonneg ha (sub_nonneg.mpr hexp)]

/-- Strict forward positivity `0 < bernoulliVerhulstDenom r K θ t₀ y₀ t` for `r, K, θ, y₀ > 0` and
`t₀ ≤ t`. -/
theorem bernoulliVerhulstDenom_pos_of_le {r K θ t₀ y₀ t : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ) (hy₀ : 0 < y₀) (ht : t₀ ≤ t) :
    0 < bernoulliVerhulstDenom r K θ t₀ y₀ t :=
  lt_of_lt_of_le zero_lt_one (one_le_bernoulliVerhulstDenom_of_le hr hK hθ hy₀ ht)

/-- Strict forward positivity `0 < bernoulliVerhulstSol r K θ t₀ y₀ t` for `r, K, θ, y₀ > 0` and
`t₀ ≤ t`. -/
theorem bernoulliVerhulstSol_pos_of_le {r K θ t₀ y₀ t : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ) (hy₀ : 0 < y₀) (ht : t₀ ≤ t) :
    0 < bernoulliVerhulstSol r K θ t₀ y₀ t := by
  rw [bernoulliVerhulstSol_apply]
  exact div_pos (mul_pos (Real.exp_pos _) hy₀)
    (Real.rpow_pos_of_pos (bernoulliVerhulstDenom_pos_of_le hr hK hθ hy₀ ht) (1 / θ))

/-- Global positivity `0 < bernoulliVerhulstDenom r K θ t₀ y₀ t` on all of `ℝ` when `0 < θ`,
`0 < y₀`, and `y₀ ≤ K`. -/
theorem bernoulliVerhulstDenom_pos_of_le_carryingCapacity {r K θ t₀ y₀ t : ℝ}
    (hθ : 0 < θ) (hy₀ : 0 < y₀) (hy₀K : y₀ ≤ K) :
    0 < bernoulliVerhulstDenom r K θ t₀ y₀ t := by
  have hK : 0 < K := hy₀.trans_le hy₀K
  rw [bernoulliVerhulstDenom_eq_sub_add_mul_exp]
  have hdiv_pos : 0 < y₀ / K := div_pos hy₀ hK
  have hdiv_le : y₀ / K ≤ 1 := (div_le_one hK).mpr hy₀K
  exact add_pos_of_nonneg_of_pos
    (sub_nonneg.mpr (Real.rpow_le_one hdiv_pos.le hdiv_le hθ.le))
    (mul_pos (Real.rpow_pos_of_pos hdiv_pos θ) (Real.exp_pos _))

/-- Global positivity `0 < bernoulliVerhulstSol r K θ t₀ y₀ t` on all of `ℝ` when `0 < θ`,
`0 < y₀`, and `y₀ ≤ K`. -/
theorem bernoulliVerhulstSol_pos_of_le_carryingCapacity {r K θ t₀ y₀ t : ℝ}
    (hθ : 0 < θ) (hy₀ : 0 < y₀) (hy₀K : y₀ ≤ K) :
    0 < bernoulliVerhulstSol r K θ t₀ y₀ t := by
  rw [bernoulliVerhulstSol_apply]
  exact div_pos (mul_pos (Real.exp_pos _) hy₀)
    (Real.rpow_pos_of_pos (bernoulliVerhulstDenom_pos_of_le_carryingCapacity hθ hy₀ hy₀K) (1 / θ))

/-- At `y₀ = K` (`0 < K`), `ODE.bernoulliVerhulstDenom` simplifies to `exp (r * θ * (t - t₀))`. -/
theorem bernoulliVerhulstDenom_eq_exp_of_eq {r K θ t₀ y₀ t : ℝ}
    (hK : 0 < K) (hy₀ : y₀ = K) :
    bernoulliVerhulstDenom r K θ t₀ y₀ t = Real.exp (r * θ * (t - t₀)) := by
  subst hy₀; rw [bernoulliVerhulstDenom_apply, div_self hK.ne', Real.one_rpow, one_mul]; ring

/-- Equilibrium constancy: when `0 < K`, `θ ≠ 0`, and `y₀ = K`, `ODE.bernoulliVerhulstSol` is
identically equal to `K` on `ℝ`. -/
theorem bernoulliVerhulstSol_eq_const_of_eq {r K θ t₀ y₀ t : ℝ}
    (hK : 0 < K) (hθ : θ ≠ 0) (hy₀ : y₀ = K) :
    bernoulliVerhulstSol r K θ t₀ y₀ t = K := by
  rw [bernoulliVerhulstSol_apply, bernoulliVerhulstDenom_eq_exp_of_eq hK hy₀, hy₀, ← Real.exp_mul]
  have hexp_eq : r * θ * (t - t₀) * (1 / θ) = r * (t - t₀) := by field_simp [hθ]
  rw [hexp_eq, mul_div_cancel_left₀ K (Real.exp_ne_zero _)]

/-- Specialization of `ODE.bernoulliVerhulstSol` at `θ = 1` to the classical Verhulst logistic
ratio formula. -/
theorem bernoulliVerhulstSol_theta_one (r K t₀ y₀ t : ℝ) :
    bernoulliVerhulstSol r K 1 t₀ y₀ t =
      Real.exp (r * (t - t₀)) * y₀ / (1 + (y₀ / K) * (Real.exp (r * (t - t₀)) - 1)) := by
  simp [bernoulliVerhulstSol_apply, bernoulliVerhulstDenom_apply]

/-- Specialization of `ODE.bernoulliVerhulstSol` at `θ = 1` and `K ≠ 0` to Verhulst's standard
carrying-capacity form `K * y₀ / (y₀ + (K - y₀) * exp (-(r * (t - t₀))))`. -/
theorem bernoulliVerhulstSol_theta_one_eq_verhulst {r K t₀ y₀ t : ℝ} (hK : K ≠ 0) :
    bernoulliVerhulstSol r K 1 t₀ y₀ t =
      K * y₀ / (y₀ + (K - y₀) * Real.exp (-(r * (t - t₀)))) := by
  rw [bernoulliVerhulstSol_theta_one]
  set E := Real.exp (r * (t - t₀))
  have hE_ne : E ≠ 0 := Real.exp_ne_zero _
  have hKE_ne : K * E⁻¹ ≠ 0 := mul_ne_zero hK (inv_ne_zero hE_ne)
  rw [Real.exp_neg (r * (t - t₀))]
  have hnum : K * y₀ = K * E⁻¹ * (E * y₀) := by field_simp [hE_ne]
  have hden : y₀ + (K - y₀) * E⁻¹ = K * E⁻¹ * (1 + y₀ / K * (E - 1)) := by
    field_simp [hK, hE_ne]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hKE_ne]

end DomainAndSpecializations

/-! ## Pointwise Derivative, Positivity Preservation, and IVP Equivalence -/

section IVPEquivalence

/-- Normalized ratio-power identity `(y(t) / K) ^ θ = (y₀ / K) ^ θ * exp (r * θ * (t - t₀)) / u(t)`
whenever `0 < K`, `0 < y₀`, `θ ≠ 0`, and `0 < bernoulliVerhulstDenom r K θ t₀ y₀ t`. -/
theorem div_carryingCapacity_rpow_bernoulliVerhulstSol {r K θ t₀ y₀ t : ℝ}
    (hK : 0 < K) (hy₀ : 0 < y₀) (hθ : θ ≠ 0)
    (hu : 0 < bernoulliVerhulstDenom r K θ t₀ y₀ t) :
    (bernoulliVerhulstSol r K θ t₀ y₀ t / K) ^ θ =
      (y₀ / K) ^ θ * Real.exp (r * θ * (t - t₀)) / bernoulliVerhulstDenom r K θ t₀ y₀ t := by
  set u := bernoulliVerhulstDenom r K θ t₀ y₀ t
  have hu_pow_pos : 0 < u ^ (1 / θ) := Real.rpow_pos_of_pos hu (1 / θ)
  have hquot : bernoulliVerhulstSol r K θ t₀ y₀ t / K =
      (Real.exp (r * (t - t₀)) * (y₀ / K)) / u ^ (1 / θ) := by
    rw [bernoulliVerhulstSol_apply]; ring
  have hexp_arg : r * (t - t₀) * θ = r * θ * (t - t₀) := by ring
  rw [hquot, Real.div_rpow (mul_nonneg (Real.exp_nonneg _) (div_nonneg hy₀.le hK.le)) hu_pow_pos.le,
    Real.mul_rpow (Real.exp_nonneg _) (div_nonneg hy₀.le hK.le), ← Real.exp_mul, hexp_arg,
    ← Real.rpow_mul hu.le, one_div_mul_cancel hθ, Real.rpow_one, mul_comm _ ((y₀ / K) ^ θ)]

/-- Normalized crowding-gap identity
`1 - (y(t) / K) ^ θ = (1 - (y₀ / K) ^ θ) / bernoulliVerhulstDenom r K θ t₀ y₀ t` whenever
`0 < K`, `0 < y₀`, `θ ≠ 0`, and `0 < bernoulliVerhulstDenom r K θ t₀ y₀ t`. -/
theorem one_sub_div_carryingCapacity_rpow_bernoulliVerhulstSol {r K θ t₀ y₀ t : ℝ}
    (hK : 0 < K) (hy₀ : 0 < y₀) (hθ : θ ≠ 0)
    (hu : 0 < bernoulliVerhulstDenom r K θ t₀ y₀ t) :
    1 - (bernoulliVerhulstSol r K θ t₀ y₀ t / K) ^ θ =
      (1 - (y₀ / K) ^ θ) / bernoulliVerhulstDenom r K θ t₀ y₀ t := by
  rw [div_carryingCapacity_rpow_bernoulliVerhulstSol hK hy₀ hθ hu, one_sub_div hu.ne',
    bernoulliVerhulstDenom_apply]
  congr 1; ring

private lemma hasDerivAt_bernoulliVerhulstDenom (r K θ t₀ y₀ t : ℝ) :
    HasDerivAt (bernoulliVerhulstDenom r K θ t₀ y₀)
      ((y₀ / K) ^ θ * (r * θ) * Real.exp (r * θ * (t - t₀))) t := by
  have hlin : HasDerivAt (fun s ↦ r * θ * (s - t₀)) (r * θ) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (r * θ)
  have hmul := ((hlin.exp.sub_const 1).const_mul ((y₀ / K) ^ θ)).const_add 1
  rw [bernoulliVerhulstDenom_def]
  convert hmul using 1; ring

/-- Pointwise derivative of `ODE.bernoulliVerhulstSol` at any `t` where the denominator factor is
strictly positive (`0 < K`, `0 < y₀`, `θ ≠ 0`). -/
theorem hasDerivAt_bernoulliVerhulstSol {r K θ t₀ y₀ t : ℝ}
    (hK : 0 < K) (hy₀ : 0 < y₀) (hθ : θ ≠ 0)
    (hu : 0 < bernoulliVerhulstDenom r K θ t₀ y₀ t) :
    HasDerivAt (bernoulliVerhulstSol r K θ t₀ y₀)
      (bernoulliVerhulstField r K θ (bernoulliVerhulstSol r K θ t₀ y₀ t)) t := by
  set u := bernoulliVerhulstDenom r K θ t₀ y₀
  have hnum : HasDerivAt (fun s ↦ Real.exp (r * (s - t₀)) * y₀)
      (r * (Real.exp (r * (t - t₀)) * y₀)) t := by
    have hlin : HasDerivAt (fun s ↦ r * (s - t₀)) r t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul r
    convert hlin.exp.mul_const y₀ using 1; ring
  have hden : HasDerivAt (fun s ↦ u s ^ (1 / θ))
      ((1 / θ) * u t ^ (1 / θ - 1) *
        ((y₀ / K) ^ θ * (r * θ) * Real.exp (r * θ * (t - t₀)))) t := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (hasDerivAt_bernoulliVerhulstDenom r K θ t₀ y₀ t).rpow_const (p := 1 / θ) (Or.inl hu.ne')
  have hut_pow_pos : 0 < u t ^ (1 / θ) := Real.rpow_pos_of_pos hu (1 / θ)
  have hquot := hnum.fun_div hden hut_pow_pos.ne'
  nth_rw 1 [bernoulliVerhulstSol_def]
  refine hquot.congr_deriv ?_
  rw [bernoulliVerhulstField_apply, div_carryingCapacity_rpow_bernoulliVerhulstSol hK hy₀ hθ hu,
    bernoulliVerhulstSol_apply, Real.rpow_sub hu, Real.rpow_one]
  dsimp only [u] at hu hut_pow_pos ⊢
  have hut_ne : bernoulliVerhulstDenom r K θ t₀ y₀ t ≠ 0 := hu.ne'
  have hut_pow_ne : bernoulliVerhulstDenom r K θ t₀ y₀ t ^ (1 / θ) ≠ 0 := hut_pow_pos.ne'
  field_simp [hθ, hut_ne, hut_pow_ne]

/-- For `r, K, θ, y₀ > 0`, `ODE.bernoulliVerhulstSol r K θ t₀ y₀` solves the Bernoulli–Verhulst ODE
on `[t₀, ∞)`. -/
theorem isBernoulliVerhulstSolOn_Ici {r K θ t₀ y₀ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ) (hy₀ : 0 < y₀) :
    IsBernoulliVerhulstSolOn r K θ (bernoulliVerhulstSol r K θ t₀ y₀) (Ici t₀) :=
  fun _ ht ↦
    (hasDerivAt_bernoulliVerhulstSol hK hy₀ hθ.ne'
      (bernoulliVerhulstDenom_pos_of_le hr hK hθ hy₀ ht)).hasDerivWithinAt

/-- For `r, K, θ, y₀ > 0`, `ODE.bernoulliVerhulstSol r K θ t₀ y₀` solves the Bernoulli–Verhulst ODE
on any closed interval `[t₀, t₁]`. -/
theorem isBernoulliVerhulstSolOn_Icc {r K θ t₀ t₁ y₀ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ) (hy₀ : 0 < y₀) :
    IsBernoulliVerhulstSolOn r K θ (bernoulliVerhulstSol r K θ t₀ y₀) (Icc t₀ t₁) :=
  (isBernoulliVerhulstSolOn_Ici hr hK hθ hy₀).mono Icc_subset_Ici_self

/-- In the sub-capacity regime `0 < y₀ ≤ K` (`0 < θ`), `ODE.bernoulliVerhulstSol r K θ t₀ y₀`
solves the Bernoulli–Verhulst ODE globally on `ℝ`. -/
theorem isBernoulliVerhulstSol_of_le_carryingCapacity {r K θ t₀ y₀ : ℝ}
    (hθ : 0 < θ) (hy₀ : 0 < y₀) (hy₀K : y₀ ≤ K) :
    IsBernoulliVerhulstSol r K θ (bernoulliVerhulstSol r K θ t₀ y₀) :=
  fun _ ↦
    hasDerivAt_bernoulliVerhulstSol (hy₀.trans_le hy₀K) hy₀ hθ.ne'
      (bernoulliVerhulstDenom_pos_of_le_carryingCapacity hθ hy₀ hy₀K)

/-- Forward positivity preservation: for `r, K, θ, y₀ > 0` and `t₀ ≤ t₁`, any solution `y` of the
Bernoulli–Verhulst ODE on `[t₀, t₁]` with `y t₀ = y₀` satisfies `0 < y t` for all
`t ∈ [t₀, t₁]`. -/
theorem pos_of_isBernoulliVerhulstSolOn_Icc {r K θ t₀ t₁ y₀ : ℝ} {y : ℝ → ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ) (hy₀_pos : 0 < y₀) (ht₀₁ : t₀ ≤ t₁)
    (hy : IsBernoulliVerhulstSolOn r K θ y (Icc t₀ t₁)) (hy₀ : y t₀ = y₀) :
    ∀ t ∈ Icc t₀ t₁, 0 < y t := by
  by_contra! hnot
  rcases hnot with ⟨t_bad, ht_bad, hyt_bad⟩
  let yExt : ℝ → ℝ := fun s ↦ y (projIcc t₀ t₁ ht₀₁ s)
  have hyExt_cont : Continuous yExt :=
    hy.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun _ ↦ Subtype.mem _
  have hyExt_eq : ∀ s ∈ Icc t₀ t₁, yExt s = y s := fun s hs ↦ by
    simp [yExt, projIcc_of_mem ht₀₁ hs]
  let Z : Set ℝ := Icc t₀ t₁ ∩ {s | yExt s ≤ 0}
  have hZ_ne : Z.Nonempty := ⟨t_bad, ht_bad, by simpa [hyExt_eq t_bad ht_bad] using hyt_bad⟩
  have hZ_bdd : BddBelow Z := bddBelow_Icc.mono inter_subset_left
  have hZ_closed : IsClosed Z := isClosed_Icc.inter (isClosed_le hyExt_cont continuous_const)
  set sStar := sInf Z
  have hsStar_mem : sStar ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have hsStar_Icc : sStar ∈ Icc t₀ t₁ := hsStar_mem.1
  have hysStar_le : y sStar ≤ 0 := by simpa [hyExt_eq sStar hsStar_Icc] using hsStar_mem.2
  have ht₀_not_mem : t₀ ∉ Z := fun hmem ↦ by
    have ht₀_le : y t₀ ≤ 0 := by simpa [hyExt_eq t₀ (left_mem_Icc.mpr ht₀₁)] using hmem.2
    linarith
  have ht₀_lt : t₀ < sStar := lt_of_le_of_ne hsStar_Icc.1 fun h ↦ ht₀_not_mem (h ▸ hsStar_mem)
  have hpos_before : ∀ s ∈ Ico t₀ sStar, 0 < y s := by
    intro s hs; by_contra! hle
    have hs_Icc : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.le.trans hsStar_Icc.2⟩
    exact not_lt_of_ge (csInf_le hZ_bdd ⟨hs_Icc, by simpa [hyExt_eq s hs_Icc] using hle⟩) hs.2
  have hleft_lim : Tendsto yExt (𝓝[<] sStar) (𝓝 (yExt sStar)) :=
    hyExt_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev_nonneg : ∀ᶠ s in 𝓝[<] sStar, 0 ≤ yExt s := by
    filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with s hs
    rw [hyExt_eq s ⟨hs.1.le, hs.2.le.trans hsStar_Icc.2⟩]
    exact (hpos_before s ⟨hs.1.le, hs.2⟩).le
  have hysStar_zero : y sStar = 0 := le_antisymm hysStar_le
    (by simpa [hyExt_eq sStar hsStar_Icc] using ge_of_tendsto hleft_lim hev_nonneg)
  have hnhds_ltK : yExt ⁻¹' Iio K ∈ 𝓝 sStar :=
    hyExt_cont.continuousAt (Iio_mem_nhds (by simpa [hyExt_eq sStar hsStar_Icc, hysStar_zero]))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds_ltK
  set t₂ := max ((t₀ + sStar) / 2) (sStar - δ / 2)
  have ht₀_lt_t₂ : t₀ < t₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht₂_lt_sStar : t₂ < sStar := max_lt (by linarith) (by linarith)
  have hsub : Icc t₂ sStar ⊆ Icc t₀ t₁ :=
    fun s hs ↦ ⟨ht₀_lt_t₂.le.trans hs.1, hs.2.trans hsStar_Icc.2⟩
  have hltK_on : ∀ s ∈ Icc t₂ sStar, y s < K := fun s hs ↦ by
    have hdist : s ∈ Metric.ball sStar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      linarith [hs.1, le_max_right ((t₀ + sStar) / 2) (sStar - δ / 2)]
    simpa [hyExt_eq s (hsub hs)] using hball hdist
  have hmono : MonotoneOn y (Icc t₂ sStar) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₂ sStar)
      (hy.continuousOn.mono hsub)
      (fun s hs ↦ (hy s (hsub (interior_subset hs))).mono (interior_subset.trans hsub)) ?_
    intro s hs; rw [interior_Icc] at hs
    have hs_pos : 0 < y s := hpos_before s ⟨ht₀_lt_t₂.le.trans hs.1.le, hs.2⟩
    have hrpow_lt : (y s / K) ^ θ < 1 := Real.rpow_lt_one (div_nonneg hs_pos.le hK.le)
      ((div_lt_one hK).mpr (hltK_on s (Ioo_subset_Icc_self hs))) hθ
    rw [bernoulliVerhulstField_apply]
    exact (mul_pos (mul_pos hr hs_pos) (sub_pos.mpr hrpow_lt)).le
  have ht₂_le_zero : y t₂ ≤ 0 := hysStar_zero ▸ hmono
    (left_mem_Icc.mpr ht₂_lt_sStar.le) (right_mem_Icc.mpr ht₂_lt_sStar.le) ht₂_lt_sStar.le
  linarith [hpos_before t₂ ⟨ht₀_lt_t₂.le, ht₂_lt_sStar⟩]

private lemma mul_exp_mul_rpow_neg_eq_denom {r K θ t₀ t₁ y₀ : ℝ} {y : ℝ → ℝ}
    (ht₀₁ : t₀ ≤ t₁) (hK : 0 < K) (hy_pos : ∀ t ∈ Icc t₀ t₁, 0 < y t)
    (hy : IsBernoulliVerhulstSolOn r K θ y (Icc t₀ t₁)) (hy₀ : y t₀ = y₀) :
    ∀ t ∈ Icc t₀ t₁,
      y₀ ^ θ * Real.exp (r * θ * (t - t₀)) * y t ^ (-θ) =
        bernoulliVerhulstDenom r K θ t₀ y₀ t := by
  let z : ℝ → ℝ := fun s ↦ Real.exp (r * θ * (s - t₀)) * (y s ^ (-θ) - K ^ (-θ))
  have hz_deriv : ∀ s ∈ Icc t₀ t₁, HasDerivWithinAt z 0 (Icc t₀ t₁) s := by
    intro s hs
    have hys : 0 < y s := hy_pos s hs
    have hexp : HasDerivWithinAt (fun x ↦ Real.exp (r * θ * (x - t₀)))
        (Real.exp (r * θ * (s - t₀)) * (r * θ)) (Icc t₀ t₁) s := by
      have hlin : HasDerivAt (fun x ↦ r * θ * (x - t₀)) (r * θ) s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (r * θ)
      exact hlin.exp.hasDerivWithinAt
    have hy_pow : HasDerivWithinAt (fun x ↦ y x ^ (-θ) - K ^ (-θ))
        ((-θ) * y s ^ (-θ - 1) * bernoulliVerhulstField r K θ (y s)) (Icc t₀ t₁) s := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hy s hs).rpow_const (p := -θ) (Or.inl hys.ne')).sub_const (K ^ (-θ))
    refine (hexp.fun_mul hy_pow).congr_deriv ?_
    have hpow1 : y s ^ (-θ - 1) * y s = y s ^ (-θ) := calc
      y s ^ (-θ - 1) * y s = y s ^ (-θ - 1) * y s ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = y s ^ (-θ - 1 + 1) := (Real.rpow_add hys (-θ - 1) 1).symm
      _ = y s ^ (-θ) := by congr 1; ring
    have hpow2 : y s ^ (-θ) * (y s / K) ^ θ = K ^ (-θ) := by
      rw [Real.div_rpow hys.le hK.le, ← mul_div_assoc, ← Real.rpow_add hys, neg_add_cancel,
        Real.rpow_zero, one_div, ← Real.rpow_neg hK.le]
    rw [bernoulliVerhulstField_apply]
    calc
      Real.exp (r * θ * (s - t₀)) * (r * θ) * (y s ^ (-θ) - K ^ (-θ)) +
          Real.exp (r * θ * (s - t₀)) * (-θ * y s ^ (-θ - 1) * (r * y s * (1 - (y s / K) ^ θ)))
        = Real.exp (r * θ * (s - t₀)) * (r * θ) * (y s ^ (-θ) - K ^ (-θ)) -
            Real.exp (r * θ * (s - t₀)) * (r * θ) *
              ((y s ^ (-θ - 1) * y s) * (1 - (y s / K) ^ θ)) := by ring
      _ = Real.exp (r * θ * (s - t₀)) * (r * θ) * (y s ^ (-θ) - K ^ (-θ)) -
            Real.exp (r * θ * (s - t₀)) * (r * θ) *
              (y s ^ (-θ) - y s ^ (-θ) * (y s / K) ^ θ) := by rw [hpow1]; ring
      _ = 0 := by rw [hpow2]; ring
  have hz_cont : ContinuousOn z (Icc t₀ t₁) := fun s hs ↦ (hz_deriv s hs).continuousWithinAt
  have hz_mono : MonotoneOn z (Icc t₀ t₁) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁) hz_cont
      (fun s hs ↦ (hz_deriv s (interior_subset hs)).mono interior_subset) fun _ _ ↦ le_rfl
  have hz_anti : AntitoneOn z (Icc t₀ t₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁) hz_cont
      (fun s hs ↦ (hz_deriv s (interior_subset hs)).mono interior_subset) fun _ _ ↦ le_rfl
  have ht₀_mem : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr ht₀₁
  have hy₀_pos : 0 < y₀ := hy₀ ▸ hy_pos t₀ ht₀_mem
  intro t ht
  have hzt : z t = y₀ ^ (-θ) - K ^ (-θ) :=
    (le_antisymm (hz_anti ht₀_mem ht ht.1) (hz_mono ht₀_mem ht ht.1)).trans (by simp [z, hy₀])
  have hlin : Real.exp (r * θ * (t - t₀)) * y t ^ (-θ) =
      y₀ ^ (-θ) + K ^ (-θ) * (Real.exp (r * θ * (t - t₀)) - 1) := by
    dsimp [z] at hzt; linarith
  have hy₀_cancel : y₀ ^ θ * y₀ ^ (-θ) = 1 := by
    rw [← Real.rpow_add hy₀_pos, add_neg_cancel, Real.rpow_zero]
  have hy₀K : y₀ ^ θ * K ^ (-θ) = (y₀ / K) ^ θ := by
    rw [Real.rpow_neg hK.le, ← div_eq_mul_inv, ← Real.div_rpow hy₀_pos.le hK.le]
  calc
    y₀ ^ θ * Real.exp (r * θ * (t - t₀)) * y t ^ (-θ)
      = y₀ ^ θ * (Real.exp (r * θ * (t - t₀)) * y t ^ (-θ)) := by ring
    _ = y₀ ^ θ * y₀ ^ (-θ) + (y₀ ^ θ * K ^ (-θ)) * (Real.exp (r * θ * (t - t₀)) - 1) := by
        rw [hlin]; ring
    _ = bernoulliVerhulstDenom r K θ t₀ y₀ t := by
        rw [hy₀_cancel, hy₀K, bernoulliVerhulstDenom_apply]

/-- Any positive solution `y` of the Bernoulli–Verhulst ODE on `[t₀, t₁]` (`t₀ ≤ t₁`, `0 < K`)
with `y t₀ = y₀` forces `0 < bernoulliVerhulstDenom r K θ t₀ y₀ t` on `[t₀, t₁]`. -/
theorem bernoulliVerhulstDenom_pos_of_isBernoulliVerhulstSolOn {r K θ t₀ t₁ y₀ : ℝ} {y : ℝ → ℝ}
    (ht₀₁ : t₀ ≤ t₁) (hK : 0 < K) (hy_pos : ∀ t ∈ Icc t₀ t₁, 0 < y t)
    (hy : IsBernoulliVerhulstSolOn r K θ y (Icc t₀ t₁)) (hy₀ : y t₀ = y₀) :
    ∀ t ∈ Icc t₀ t₁, 0 < bernoulliVerhulstDenom r K θ t₀ y₀ t := by
  have hy₀_pos : 0 < y₀ := hy₀ ▸ hy_pos t₀ (left_mem_Icc.mpr ht₀₁)
  intro t ht
  rw [← mul_exp_mul_rpow_neg_eq_denom ht₀₁ hK hy_pos hy hy₀ t ht]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hy₀_pos θ) (Real.exp_pos _))
    (Real.rpow_pos_of_pos (hy_pos t ht) (-θ))

/-- Bernoulli linearization uniqueness: any positive solution `y` of the Bernoulli–Verhulst ODE on
`[t₀, t₁]` (`t₀ ≤ t₁`, `0 < K`, `θ ≠ 0`) with `y t₀ = y₀` agrees on `[t₀, t₁]` with
`ODE.bernoulliVerhulstSol r K θ t₀ y₀`. -/
theorem eqOn_bernoulliVerhulstSol_of_isBernoulliVerhulstSolOn {r K θ t₀ t₁ y₀ : ℝ} {y : ℝ → ℝ}
    (ht₀₁ : t₀ ≤ t₁) (hK : 0 < K) (hθ : θ ≠ 0) (hy_pos : ∀ t ∈ Icc t₀ t₁, 0 < y t)
    (hy : IsBernoulliVerhulstSolOn r K θ y (Icc t₀ t₁)) (hy₀ : y t₀ = y₀) :
    EqOn y (bernoulliVerhulstSol r K θ t₀ y₀) (Icc t₀ t₁) := by
  have hy₀_pos : 0 < y₀ := hy₀ ▸ hy_pos t₀ (left_mem_Icc.mpr ht₀₁)
  intro t ht
  have hyt_pos : 0 < y t := hy_pos t ht
  have hid := mul_exp_mul_rpow_neg_eq_denom ht₀₁ hK hy_pos hy hy₀ t ht
  have hu_rpow : bernoulliVerhulstDenom r K θ t₀ y₀ t ^ (1 / θ) =
      y₀ * Real.exp (r * (t - t₀)) * (y t)⁻¹ := by
    rw [← hid,
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hy₀_pos.le θ) (Real.exp_nonneg _))
        (Real.rpow_nonneg hyt_pos.le (-θ)),
      Real.mul_rpow (Real.rpow_nonneg hy₀_pos.le θ) (Real.exp_nonneg _),
      ← Real.rpow_mul hy₀_pos.le, mul_one_div_cancel hθ, Real.rpow_one,
      ← Real.exp_mul, ← Real.rpow_mul hyt_pos.le]
    have hexp_eq : r * θ * (t - t₀) * (1 / θ) = r * (t - t₀) := by field_simp [hθ]
    have hneg_eq : -θ * (1 / θ) = -1 := by field_simp [hθ]
    rw [hexp_eq, hneg_eq, Real.rpow_neg_one]
  rw [bernoulliVerhulstSol_apply, hu_rpow]
  have hy₀_ne : y₀ ≠ 0 := hy₀_pos.ne'
  have hyt_ne : y t ≠ 0 := hyt_pos.ne'
  have hexp_ne : Real.exp (r * (t - t₀)) ≠ 0 := Real.exp_ne_zero _
  field_simp [hy₀_ne, hyt_ne, hexp_ne]

/-- General closed-interval IVP characterization for positive functions (`t₀ ≤ t₁`, `0 < K`,
`θ ≠ 0`): `y` solves the Bernoulli–Verhulst ODE on `[t₀, t₁]` with `y t₀ = y₀` if and only if
`0 < y₀`, the denominator factor is positive on `[t₀, t₁]`, and `y` agrees on `[t₀, t₁]` with
`ODE.bernoulliVerhulstSol r K θ t₀ y₀`. -/
theorem isBernoulliVerhulstSolOn_Icc_iff_denom_pos_and_eqOn {r K θ t₀ t₁ y₀ : ℝ} {y : ℝ → ℝ}
    (ht₀₁ : t₀ ≤ t₁) (hK : 0 < K) (hθ : θ ≠ 0) (hy_pos : ∀ t ∈ Icc t₀ t₁, 0 < y t) :
    (IsBernoulliVerhulstSolOn r K θ y (Icc t₀ t₁) ∧ y t₀ = y₀) ↔
      (0 < y₀ ∧ (∀ t ∈ Icc t₀ t₁, 0 < bernoulliVerhulstDenom r K θ t₀ y₀ t) ∧
        EqOn y (bernoulliVerhulstSol r K θ t₀ y₀) (Icc t₀ t₁)) := by
  constructor
  · rintro ⟨hy, hy₀⟩
    exact ⟨hy₀ ▸ hy_pos t₀ (left_mem_Icc.mpr ht₀₁),
      bernoulliVerhulstDenom_pos_of_isBernoulliVerhulstSolOn ht₀₁ hK hy_pos hy hy₀,
      eqOn_bernoulliVerhulstSol_of_isBernoulliVerhulstSolOn ht₀₁ hK hθ hy_pos hy hy₀⟩
  · rintro ⟨hy₀_pos, hden_pos, heq⟩
    have hsol : IsBernoulliVerhulstSolOn r K θ (bernoulliVerhulstSol r K θ t₀ y₀) (Icc t₀ t₁) :=
      fun _ ht ↦ (hasDerivAt_bernoulliVerhulstSol hK hy₀_pos hθ (hden_pos _ ht)).hasDerivWithinAt
    exact ⟨hsol.congr heq, by rw [heq (left_mem_Icc.mpr ht₀₁), bernoulliVerhulstSol_self]⟩

/-- Unconditional closed-interval IVP characterization in the positive parameter regime
(`r, K, θ, y₀ > 0`, `t₀ ≤ t₁`): an arbitrary function `y : ℝ → ℝ` solves the Bernoulli–Verhulst
ODE on `[t₀, t₁]` with `y t₀ = y₀` if and only if `y` agrees on `[t₀, t₁]` with
`ODE.bernoulliVerhulstSol r K θ t₀ y₀`. -/
theorem isBernoulliVerhulstSolOn_Icc_iff_eqOn {r K θ t₀ t₁ y₀ : ℝ} {y : ℝ → ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ) (hy₀_pos : 0 < y₀) (ht₀₁ : t₀ ≤ t₁) :
    (IsBernoulliVerhulstSolOn r K θ y (Icc t₀ t₁) ∧ y t₀ = y₀) ↔
      EqOn y (bernoulliVerhulstSol r K θ t₀ y₀) (Icc t₀ t₁) := by
  constructor
  · rintro ⟨hy, hy₀⟩
    exact eqOn_bernoulliVerhulstSol_of_isBernoulliVerhulstSolOn ht₀₁ hK hθ.ne'
      (pos_of_isBernoulliVerhulstSolOn_Icc hr hK hθ hy₀_pos ht₀₁ hy hy₀) hy hy₀
  · intro heq
    exact ⟨(isBernoulliVerhulstSolOn_Icc hr hK hθ hy₀_pos).congr heq,
      by rw [heq (left_mem_Icc.mpr ht₀₁), bernoulliVerhulstSol_self]⟩

end IVPEquivalence

/-! ## Monotonicity, Envelope Bounds, and Carrying-Capacity Asymptotics -/

section Asymptotics

/-- Strict sub-capacity upper bound: when `0 < θ` and `0 < y₀ < K`, `ODE.bernoulliVerhulstSol`
remains strictly below `K` at all times `t ∈ ℝ`. -/
theorem bernoulliVerhulstSol_lt_of_lt {r K θ t₀ y₀ t : ℝ}
    (hθ : 0 < θ) (hy₀ : 0 < y₀) (hy₀K : y₀ < K) :
    bernoulliVerhulstSol r K θ t₀ y₀ t < K := by
  have hK : 0 < K := hy₀.trans hy₀K
  have hu : 0 < bernoulliVerhulstDenom r K θ t₀ y₀ t :=
    bernoulliVerhulstDenom_pos_of_le_carryingCapacity hθ hy₀ hy₀K.le
  have ha_lt : (y₀ / K) ^ θ < 1 :=
    Real.rpow_lt_one (div_nonneg hy₀.le hK.le) ((div_lt_one hK).mpr hy₀K) hθ
  have hgap_pos : 0 < 1 - (bernoulliVerhulstSol r K θ t₀ y₀ t / K) ^ θ := by
    rw [one_sub_div_carryingCapacity_rpow_bernoulliVerhulstSol hK hy₀ hθ.ne' hu]
    exact div_pos (sub_pos.mpr ha_lt) hu
  by_contra! hge
  exact not_le_of_gt (sub_pos.mp hgap_pos) (Real.one_le_rpow ((one_le_div hK).mpr hge) hθ.le)

/-- Sub-capacity upper bound: when `0 < θ` and `0 < y₀ ≤ K`, `ODE.bernoulliVerhulstSol` satisfies
`y(t) ≤ K` at all times `t ∈ ℝ`. -/
theorem bernoulliVerhulstSol_le_of_le {r K θ t₀ y₀ t : ℝ}
    (hθ : 0 < θ) (hy₀ : 0 < y₀) (hy₀K : y₀ ≤ K) :
    bernoulliVerhulstSol r K θ t₀ y₀ t ≤ K := by
  rcases hy₀K.lt_or_eq with hlt | heq
  · exact (bernoulliVerhulstSol_lt_of_lt hθ hy₀ hlt).le
  · exact (bernoulliVerhulstSol_eq_const_of_eq (hy₀.trans_le hy₀K) hθ.ne' heq).le

/-- Strict global monotonicity of `ODE.bernoulliVerhulstSol` when `0 < r`, `0 < θ`, and
`0 < y₀ < K`. -/
theorem strictMono_bernoulliVerhulstSol {r K θ t₀ y₀ : ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hy₀ : 0 < y₀) (hy₀K : y₀ < K) :
    StrictMono (bernoulliVerhulstSol r K θ t₀ y₀) := by
  have hK : 0 < K := hy₀.trans hy₀K
  have hsol := isBernoulliVerhulstSol_of_le_carryingCapacity (r := r) (t₀ := t₀) hθ hy₀ hy₀K.le
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hsol t).deriv, bernoulliVerhulstField_apply]
  have hy_pos : 0 < bernoulliVerhulstSol r K θ t₀ y₀ t :=
    bernoulliVerhulstSol_pos_of_le_carryingCapacity hθ hy₀ hy₀K.le
  have hrpow_lt : (bernoulliVerhulstSol r K θ t₀ y₀ t / K) ^ θ < 1 :=
    Real.rpow_lt_one (div_nonneg hy_pos.le hK.le)
      ((div_lt_one hK).mpr (bernoulliVerhulstSol_lt_of_lt hθ hy₀ hy₀K)) hθ
  exact mul_pos (mul_pos hr hy_pos) (sub_pos.mpr hrpow_lt)

/-- Strict forward monotonicity of `ODE.bernoulliVerhulstSol` on `[t₀, ∞)` when `0 < r`, `0 < θ`,
and `0 < y₀ < K`. -/
theorem strictMonoOn_bernoulliVerhulstSol_Ici {r K θ t₀ y₀ : ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hy₀ : 0 < y₀) (hy₀K : y₀ < K) :
    StrictMonoOn (bernoulliVerhulstSol r K θ t₀ y₀) (Ici t₀) :=
  (strictMono_bernoulliVerhulstSol hr hθ hy₀ hy₀K).strictMonoOn (Ici t₀)

/-- Global monotonicity of `ODE.bernoulliVerhulstSol` when `0 < r`, `0 < θ`, and `0 < y₀ ≤ K`. -/
theorem monotone_bernoulliVerhulstSol {r K θ t₀ y₀ : ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hy₀ : 0 < y₀) (hy₀K : y₀ ≤ K) :
    Monotone (bernoulliVerhulstSol r K θ t₀ y₀) := by
  rcases hy₀K.lt_or_eq with hlt | heq
  · exact (strictMono_bernoulliVerhulstSol hr hθ hy₀ hlt).monotone
  · intro s₁ s₂ _
    rw [bernoulliVerhulstSol_eq_const_of_eq (hy₀.trans_le hy₀K) hθ.ne' heq,
      bernoulliVerhulstSol_eq_const_of_eq (hy₀.trans_le hy₀K) hθ.ne' heq]

/-- Forward monotonicity of `ODE.bernoulliVerhulstSol` on `[t₀, ∞)` when `0 < r`, `0 < θ`, and
`0 < y₀ ≤ K`. -/
theorem monotoneOn_bernoulliVerhulstSol_Ici {r K θ t₀ y₀ : ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hy₀ : 0 < y₀) (hy₀K : y₀ ≤ K) :
    MonotoneOn (bernoulliVerhulstSol r K θ t₀ y₀) (Ici t₀) :=
  (monotone_bernoulliVerhulstSol hr hθ hy₀ hy₀K).monotoneOn (Ici t₀)

/-- Malthusian exponential envelope: for `r, K, θ, y₀ > 0` and `t₀ ≤ t`,
`bernoulliVerhulstSol r K θ t₀ y₀ t ≤ exp (r * (t - t₀)) * y₀`. -/
theorem bernoulliVerhulstSol_le_exp_mul {r K θ t₀ y₀ t : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ) (hy₀ : 0 < y₀) (ht : t₀ ≤ t) :
    bernoulliVerhulstSol r K θ t₀ y₀ t ≤ Real.exp (r * (t - t₀)) * y₀ := by
  rw [bernoulliVerhulstSol_apply]
  exact div_le_self (mul_nonneg (Real.exp_nonneg _) hy₀.le)
    (Real.one_le_rpow (one_le_bernoulliVerhulstDenom_of_le hr hK hθ hy₀ ht)
      (one_div_nonneg.mpr hθ.le))

/-- Asymptotic convergence to carrying capacity: for `r, K, θ, y₀ > 0`,
`lim_{t → +∞} bernoulliVerhulstSol r K θ t₀ y₀ t = K`. -/
theorem tendsto_bernoulliVerhulstSol_atTop {r K θ t₀ y₀ : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ) (hy₀ : 0 < y₀) :
    Tendsto (bernoulliVerhulstSol r K θ t₀ y₀) atTop (𝓝 K) := by
  set a := (y₀ / K) ^ θ
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (div_pos hy₀ hK) θ
  let w : ℝ → ℝ := fun t ↦ a + (1 - a) * Real.exp (-(r * θ * (t - t₀)))
  have hev_eq : (fun t ↦ y₀ / w t ^ (1 / θ)) =ᶠ[atTop] bernoulliVerhulstSol r K θ t₀ y₀ := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hu_pos : 0 < bernoulliVerhulstDenom r K θ t₀ y₀ t :=
      bernoulliVerhulstDenom_pos_of_le hr hK hθ hy₀ ht
    have hu_fac : bernoulliVerhulstDenom r K θ t₀ y₀ t =
        Real.exp (r * θ * (t - t₀)) * w t := by
      have hexp_inv : Real.exp (r * θ * (t - t₀)) * Real.exp (-(r * θ * (t - t₀))) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        bernoulliVerhulstDenom r K θ t₀ y₀ t
          = (1 - a) * 1 + a * Real.exp (r * θ * (t - t₀)) := by
              rw [bernoulliVerhulstDenom_eq_sub_add_mul_exp]; ring
        _ = (1 - a) * (Real.exp (r * θ * (t - t₀)) * Real.exp (-(r * θ * (t - t₀)))) +
              a * Real.exp (r * θ * (t - t₀)) := by rw [hexp_inv]
        _ = Real.exp (r * θ * (t - t₀)) * w t := by dsimp [w]; ring
    have hw_pos : 0 < w t := pos_of_mul_pos_right (hu_fac ▸ hu_pos) (Real.exp_nonneg _)
    rw [bernoulliVerhulstSol_apply, hu_fac, Real.mul_rpow (Real.exp_nonneg _) hw_pos.le,
      ← Real.exp_mul]
    have hexp_eq : r * θ * (t - t₀) * (1 / θ) = r * (t - t₀) := by field_simp [hθ.ne']
    rw [hexp_eq, mul_div_mul_left y₀ (w t ^ (1 / θ)) (Real.exp_ne_zero _)]
  have hexp_zero : Tendsto (fun t ↦ Real.exp (-(r * θ * (t - t₀)))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t ↦ r * θ * (t - t₀)) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hr hθ) (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
  have hw_lim : Tendsto w atTop (𝓝 a) := by
    simpa [w] using tendsto_const_nhds.add (hexp_zero.const_mul (1 - a))
  have hw_rpow_lim : Tendsto (fun t ↦ w t ^ (1 / θ)) atTop (𝓝 (y₀ / K)) := by
    have ha_rpow : a ^ (1 / θ) = y₀ / K := by
      dsimp [a]
      rw [← Real.rpow_mul (div_nonneg hy₀.le hK.le), mul_one_div_cancel hθ.ne', Real.rpow_one]
    rw [← ha_rpow]
    exact (continuousAt_id.rpow_const (Or.inl ha_pos.ne')).tendsto.comp hw_lim
  have hquot_lim : Tendsto (fun t ↦ y₀ / w t ^ (1 / θ)) atTop (𝓝 K) := by
    rw [← div_div_cancel₀ (a := y₀) (b := K) hy₀.ne']
    exact tendsto_const_nhds.div hw_rpow_lim (div_pos hy₀ hK).ne'
  exact hquot_lim.congr' hev_eq

/-- Least upper bound of `ODE.bernoulliVerhulstSol` on `[t₀, ∞)` equals the carrying capacity `K`
whenever `0 < r`, `0 < θ`, and `0 < y₀ ≤ K`. -/
theorem sSup_bernoulliVerhulstSol_image_Ici {r K θ t₀ y₀ : ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hy₀ : 0 < y₀) (hy₀K : y₀ ≤ K) :
    sSup (bernoulliVerhulstSol r K θ t₀ y₀ '' Ici t₀) = K := by
  have hK : 0 < K := hy₀.trans_le hy₀K
  set A := bernoulliVerhulstSol r K θ t₀ y₀ '' Ici t₀
  have hK_ub : K ∈ upperBounds A := by
    rintro _ ⟨t, _, rfl⟩; exact bernoulliVerhulstSol_le_of_le hθ hy₀ hy₀K
  have hK_lub : IsLUB A K := ⟨hK_ub, fun M hM ↦ by
    refine le_of_tendsto (tendsto_bernoulliVerhulstSol_atTop (t₀ := t₀) hr hK hθ hy₀) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact hM (mem_image_of_mem _ ht)⟩
  exact hK_lub.sSup_eq

end Asymptotics

/-! ## Shape-Exponent Speed Comparison and Inflection Growth Peak -/

section ShapeExponentAndPeak

/-- Strict monotonicity of sub-capacity trajectories with respect to the shape exponent `θ`:
for `0 < r`, `0 < y₀ < K`, `t₀ < t`, and `0 < θ₁ < θ₂`,
`bernoulliVerhulstSol r K θ₁ t₀ y₀ t < bernoulliVerhulstSol r K θ₂ t₀ y₀ t`. -/
theorem bernoulliVerhulstSol_lt_of_theta_lt {r K θ₁ θ₂ t₀ y₀ t : ℝ}
    (hr : 0 < r) (hy₀ : 0 < y₀) (hy₀K : y₀ < K) (ht : t₀ < t)
    (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂) :
    bernoulliVerhulstSol r K θ₁ t₀ y₀ t < bernoulliVerhulstSol r K θ₂ t₀ y₀ t := by
  have hK : 0 < K := hy₀.trans hy₀K
  have hθ₂ : 0 < θ₂ := hθ₁.trans hθ₁₂
  set y₁ := bernoulliVerhulstSol r K θ₁ t₀ y₀
  set y₂ := bernoulliVerhulstSol r K θ₂ t₀ y₀
  let d : ℝ → ℝ := fun s ↦ y₂ s - y₁ s
  have hy₁_sol : IsBernoulliVerhulstSol r K θ₁ y₁ :=
    isBernoulliVerhulstSol_of_le_carryingCapacity hθ₁ hy₀ hy₀K.le
  have hy₂_sol : IsBernoulliVerhulstSol r K θ₂ y₂ :=
    isBernoulliVerhulstSol_of_le_carryingCapacity hθ₂ hy₀ hy₀K.le
  have hd_cont : Continuous d := hy₂_sol.continuous.sub hy₁_sol.continuous
  have hd_deriv : ∀ s, HasDerivAt d
      (bernoulliVerhulstField r K θ₂ (y₂ s) - bernoulliVerhulstField r K θ₁ (y₁ s)) s :=
    fun s ↦ (hy₂_sol s).sub (hy₁_sol s)
  have hfield_lt : ∀ w, 0 < w → w < K →
      bernoulliVerhulstField r K θ₁ w < bernoulliVerhulstField r K θ₂ w := fun w hw_pos hw_lt ↦ by
    have hrpow_lt : (w / K) ^ θ₂ < (w / K) ^ θ₁ :=
      Real.rpow_lt_rpow_of_exponent_gt (div_pos hw_pos hK) ((div_lt_one hK).mpr hw_lt) hθ₁₂
    rw [bernoulliVerhulstField_apply, bernoulliVerhulstField_apply]
    linarith [mul_pos (mul_pos hr hw_pos) (sub_pos.mpr hrpow_lt)]
  have hd_t₀ : d t₀ = 0 := by simp [d, y₁, y₂]
  have hL₀_pos : 0 < bernoulliVerhulstField r K θ₂ (y₂ t₀) -
      bernoulliVerhulstField r K θ₁ (y₁ t₀) := by
    simp only [y₁, y₂, bernoulliVerhulstSol_self]
    exact sub_pos.mpr (hfield_lt y₀ hy₀ hy₀K)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <|
    (hd_deriv t₀).tendsto_slope_zero_right.eventually (Ioi_mem_nhds hL₀_pos)
  set h₁ := min (δ / 2) ((t - t₀) / 2)
  have hh₁_pos : 0 < h₁ := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr ht))
  have hh₁_lt_δ : h₁ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  set t₁ := t₀ + h₁
  have ht₁_lt_t : t₁ < t := by linarith [min_le_right (δ / 2) ((t - t₀) / 2)]
  have hdt₁_pos : 0 < d t₁ := by
    have hq : 0 < h₁⁻¹ * (d (t₀ + h₁) - d t₀) := by
      simpa [smul_eq_mul] using hδ_sub ⟨hh₁_pos, hh₁_lt_δ⟩
    rw [hd_t₀, sub_zero] at hq
    exact pos_of_mul_pos_right hq (inv_nonneg.mpr hh₁_pos.le)
  by_contra! hle_end
  let S : Set ℝ := Icc t₁ t ∩ {s | d s ≤ 0}
  have hS_ne : S.Nonempty := ⟨t, right_mem_Icc.mpr ht₁_lt_t.le, sub_nonpos.mpr hle_end⟩
  have hS_bdd : BddBelow S := bddBelow_Icc.mono inter_subset_left
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hd_cont continuous_const)
  set sStar := sInf S
  have hsStar_mem : sStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_not_mem : t₁ ∉ S := fun hmem ↦ not_lt_of_ge hmem.2 hdt₁_pos
  have ht₁_lt_sStar : t₁ < sStar :=
    lt_of_le_of_ne hsStar_mem.1.1 fun h ↦ ht₁_not_mem (h ▸ hsStar_mem)
  have hpos_before : ∀ x ∈ Ico t₁ sStar, 0 < d x := by
    intro x hx; by_contra! hdx
    exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hx.1, hx.2.le.trans hsStar_mem.1.2⟩, hdx⟩) hx.2
  have hleft_lim : Tendsto d (𝓝[<] sStar) (𝓝 (d sStar)) :=
    hd_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hd_sStar_nonneg : 0 ≤ d sStar := by
    refine ge_of_tendsto hleft_lim ?_
    filter_upwards [Ioo_mem_nhdsLT ht₁_lt_sStar] with x hx
    exact (hpos_before x ⟨hx.1.le, hx.2⟩).le
  have hd_sStar_zero : d sStar = 0 := le_antisymm hsStar_mem.2 hd_sStar_nonneg
  have hL_star_pos : 0 < bernoulliVerhulstField r K θ₂ (y₂ sStar) -
      bernoulliVerhulstField r K θ₁ (y₁ sStar) := by
    rw [sub_eq_zero.mp hd_sStar_zero]
    exact sub_pos.mpr (hfield_lt (y₁ sStar)
      (bernoulliVerhulstSol_pos_of_le_carryingCapacity hθ₁ hy₀ hy₀K.le)
      (bernoulliVerhulstSol_lt_of_lt hθ₁ hy₀ hy₀K))
  have hL_star_nonpos : bernoulliVerhulstField r K θ₂ (y₂ sStar) -
      bernoulliVerhulstField r K θ₁ (y₁ sStar) ≤ 0 := by
    refine le_of_tendsto (hd_deriv sStar).tendsto_slope_zero_left ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr ht₁_lt_sStar)] with h hh
    simp only [smul_eq_mul, hd_sStar_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hh.2.le)
      (hpos_before (sStar + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩).le
  linarith

/-- Inflection level `y_* = K * (1 + θ) ^ (-(1 / θ))` at which `ODE.bernoulliVerhulstField r K θ`
attains its global maximum on `(0, ∞)` when `r, K, θ > 0`. -/
def bernoulliVerhulstInflectionLevel (K θ : ℝ) : ℝ := K * (1 + θ) ^ (-(1 / θ))

theorem bernoulliVerhulstInflectionLevel_def (K : ℝ) :
    bernoulliVerhulstInflectionLevel K = fun θ ↦ K * (1 + θ) ^ (-(1 / θ)) := rfl

@[simp, grind =] theorem bernoulliVerhulstInflectionLevel_apply (K θ : ℝ) :
    bernoulliVerhulstInflectionLevel K θ = K * (1 + θ) ^ (-(1 / θ)) := rfl

/-- Strict positivity `0 < bernoulliVerhulstInflectionLevel K θ` for `0 < K` and `0 < θ`. -/
theorem bernoulliVerhulstInflectionLevel_pos {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) :
    0 < bernoulliVerhulstInflectionLevel K θ := by
  rw [bernoulliVerhulstInflectionLevel_apply]
  exact mul_pos hK (Real.rpow_pos_of_pos (by linarith) _)

/-- Sub-capacity bound `bernoulliVerhulstInflectionLevel K θ < K` for `0 < K` and `0 < θ`. -/
theorem bernoulliVerhulstInflectionLevel_lt {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) :
    bernoulliVerhulstInflectionLevel K θ < K := by
  rw [bernoulliVerhulstInflectionLevel_apply]
  have hpow_lt : (1 + θ) ^ (-(1 / θ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_neg_of_pos (one_div_pos.mpr hθ))
  simpa using mul_lt_mul_of_pos_left hpow_lt hK

/-- Value of `ODE.bernoulliVerhulstField` at `ODE.bernoulliVerhulstInflectionLevel K θ` equals the
peak growth rate `r * K * θ / (1 + θ) ^ (1 + 1 / θ)`. -/
theorem bernoulliVerhulstField_inflectionLevel {r K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) :
    bernoulliVerhulstField r K θ (bernoulliVerhulstInflectionLevel K θ) =
      r * K * θ / (1 + θ) ^ (1 + 1 / θ) := by
  have h1θ_pos : 0 < 1 + θ := by linarith
  rw [bernoulliVerhulstField_apply, bernoulliVerhulstInflectionLevel_apply,
    mul_div_cancel_left₀ _ hK.ne', ← Real.rpow_mul h1θ_pos.le, neg_mul, one_div_mul_cancel hθ.ne',
    Real.rpow_neg_one, Real.rpow_add h1θ_pos, Real.rpow_one, Real.rpow_neg h1θ_pos.le]
  have hpow_ne : (1 + θ) ^ (1 / θ) ≠ 0 := (Real.rpow_pos_of_pos h1θ_pos _).ne'
  field_simp [h1θ_pos.ne', hpow_ne]; ring

private lemma young_gap_nonneg_and_eq_zero_iff {θ q : ℝ} (hθ : 0 < θ) (hq : 0 < q) :
    0 ≤ q ^ (1 + θ) - (1 + θ) * q + θ ∧
      (q ^ (1 + θ) - (1 + θ) * q + θ = 0 ↔ q = 1) := by
  let g : ℝ → ℝ := fun x ↦ x ^ (1 + θ) - (1 + θ) * x + θ
  have hg1 : g 1 = 0 := by simp [g]
  have hg_deriv : ∀ x, 0 < x → HasDerivAt g ((1 + θ) * (x ^ θ - 1)) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun s ↦ s ^ (1 + θ)) ((1 + θ) * x ^ θ) x := by
      simpa [add_sub_cancel_left] using (hasDerivAt_id x).rpow_const (p := 1 + θ) (Or.inl hx.ne')
    have h2 : HasDerivAt (fun s ↦ (1 + θ) * s) (1 + θ) x := by
      simpa using (hasDerivAt_id x).const_mul (1 + θ)
    convert (h1.sub h2).add_const θ using 1; ring
  have hpos_of_ne : ∀ x, 0 < x → x ≠ 1 → 0 < g x := fun x hx hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hanti : StrictAntiOn g (Icc x 1) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc x 1)
          (fun s hs ↦ (hg_deriv s (hx.trans_le hs.1)).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hg_deriv s (hx.trans_le (interior_subset hs).1)).hasDerivWithinAt) ?_
        intro s hs; rw [interior_Icc] at hs
        exact mul_neg_of_pos_of_neg (by linarith)
          (sub_neg.mpr (Real.rpow_lt_one (hx.trans hs.1).le hs.2 hθ))
      exact hg1 ▸ hanti (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
    · have hmono : StrictMonoOn g (Icc 1 x) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 1 x)
          (fun s hs ↦ (hg_deriv s (zero_lt_one.trans_le hs.1)).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hg_deriv s (zero_lt_one.trans_le (interior_subset hs).1)).hasDerivWithinAt)
          ?_
        intro s hs; rw [interior_Icc] at hs
        exact mul_pos (by linarith) (sub_pos.mpr (Real.one_lt_rpow hs.1 hθ))
      exact hg1 ▸ hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
  refine ⟨?_, ⟨fun h0 ↦ by by_contra hne; exact (hpos_of_ne q hq hne).ne' h0, ?_⟩⟩
  · by_cases hq1 : q = 1
    · rw [hq1]; exact hg1.ge
    · exact (hpos_of_ne q hq hq1).le
  · rintro rfl; exact hg1

private lemma bernoulliVerhulstField_peak_sub_eq {r K θ y : ℝ}
    (hK : 0 < K) (hθ : 0 < θ) (hy : 0 < y) :
    r * K * θ / (1 + θ) ^ (1 + 1 / θ) - bernoulliVerhulstField r K θ y =
      (r * bernoulliVerhulstInflectionLevel K θ / (1 + θ)) *
        ((y / bernoulliVerhulstInflectionLevel K θ) ^ (1 + θ) -
          (1 + θ) * (y / bernoulliVerhulstInflectionLevel K θ) + θ) := by
  set yStar := bernoulliVerhulstInflectionLevel K θ
  have hyStar_pos : 0 < yStar := bernoulliVerhulstInflectionLevel_pos hK hθ
  set q := y / yStar
  have hq_pos : 0 < q := div_pos hy hyStar_pos
  have h1θ_pos : 0 < 1 + θ := by linarith
  have hy_eq : y = q * yStar := (div_mul_cancel₀ y hyStar_pos.ne').symm
  have hyStar_rpow : (yStar / K) ^ θ = (1 + θ)⁻¹ := by
    dsimp [yStar]
    rw [mul_div_cancel_left₀ _ hK.ne', ← Real.rpow_mul h1θ_pos.le, neg_mul,
      one_div_mul_cancel hθ.ne', Real.rpow_neg_one]
  have hyK_rpow : (y / K) ^ θ = q ^ θ / (1 + θ) := by
    rw [hy_eq, mul_div_assoc, Real.mul_rpow hq_pos.le (div_nonneg hyStar_pos.le hK.le),
      hyStar_rpow, div_eq_mul_inv]
  rw [← bernoulliVerhulstField_inflectionLevel (r := r) hK hθ]
  have hpeak_val : bernoulliVerhulstField r K θ yStar = r * yStar * θ / (1 + θ) := by
    rw [bernoulliVerhulstField_apply, hyStar_rpow]; field_simp [h1θ_pos.ne']; ring
  rw [hpeak_val, bernoulliVerhulstField_apply, hyK_rpow, hy_eq, Real.rpow_add hq_pos, Real.rpow_one]
  field_simp [h1θ_pos.ne']; ring

/-- Global peak growth rate bound: for `r, K, θ, y > 0`,
`bernoulliVerhulstField r K θ y ≤ r * K * θ / (1 + θ) ^ (1 + 1 / θ)`. -/
theorem bernoulliVerhulstField_le_peak {r K θ y : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ) (hy : 0 < y) :
    bernoulliVerhulstField r K θ y ≤ r * K * θ / (1 + θ) ^ (1 + 1 / θ) := by
  rw [← sub_nonneg, bernoulliVerhulstField_peak_sub_eq hK hθ hy]
  have hyStar_pos : 0 < bernoulliVerhulstInflectionLevel K θ :=
    bernoulliVerhulstInflectionLevel_pos hK hθ
  exact mul_nonneg (div_pos (mul_pos hr hyStar_pos) (by linarith)).le
    (young_gap_nonneg_and_eq_zero_iff hθ (div_pos hy hyStar_pos)).1

/-- Uniqueness of the peak growth rate on `(0, ∞)`: for `r, K, θ, y > 0`,
`bernoulliVerhulstField r K θ y` equals `r * K * θ / (1 + θ) ^ (1 + 1 / θ)` if and only if
`y = bernoulliVerhulstInflectionLevel K θ`. -/
theorem bernoulliVerhulstField_eq_peak_iff {r K θ y : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hθ : 0 < θ) (hy : 0 < y) :
    bernoulliVerhulstField r K θ y = r * K * θ / (1 + θ) ^ (1 + 1 / θ) ↔
      y = bernoulliVerhulstInflectionLevel K θ := by
  have hyStar_pos : 0 < bernoulliVerhulstInflectionLevel K θ :=
    bernoulliVerhulstInflectionLevel_pos hK hθ
  have hpref : 0 < r * bernoulliVerhulstInflectionLevel K θ / (1 + θ) :=
    div_pos (mul_pos hr hyStar_pos) (by linarith)
  rw [eq_comm, ← sub_eq_zero, bernoulliVerhulstField_peak_sub_eq hK hθ hy,
    mul_eq_zero, or_iff_right hpref.ne',
    (young_gap_nonneg_and_eq_zero_iff hθ (div_pos hy hyStar_pos)).2,
    div_eq_one_iff_eq hyStar_pos.ne']

end ShapeExponentAndPeak

/-! ## Fractional Positive Witness and Negative-Exponent Extinction Sharpness -/

section Witnesses

/-- Nontrivial fractional-exponent sub-capacity witness (`r = 1`, `K = 4`, `θ = 1 / 2`, `t₀ = 0`,
`y₀ = 1`): `ODE.bernoulliVerhulstSol 1 4 (1 / 2) 0 1` solves the ODE globally on `ℝ`, is strictly
increasing on `[0, ∞)` with limit `4`, crosses the inflection level `16 / 9` at `t = 2 * log 2`
with peak growth rate `16 / 27`, and evaluates to `9 / 4` at `t = 2 * log 3`. -/
theorem exists_bernoulliVerhulstSol_strictMono_witness :
    ∃ (r K θ y₀ : ℝ), 0 < r ∧ 0 < K ∧ 0 < θ ∧ θ ≠ 1 ∧ 0 < y₀ ∧ y₀ < K ∧
      IsBernoulliVerhulstSol r K θ (bernoulliVerhulstSol r K θ 0 y₀) ∧
      StrictMonoOn (bernoulliVerhulstSol r K θ 0 y₀) (Ici 0) ∧
      Tendsto (bernoulliVerhulstSol r K θ 0 y₀) atTop (𝓝 K) ∧
      bernoulliVerhulstSol r K θ 0 y₀ (2 * Real.log 2) = bernoulliVerhulstInflectionLevel K θ ∧
      bernoulliVerhulstInflectionLevel K θ = 16 / 9 ∧
      bernoulliVerhulstField r K θ (16 / 9) = 16 / 27 ∧
      bernoulliVerhulstSol r K θ 0 y₀ (2 * Real.log 3) = 9 / 4 := by
  have hquarter : ((1 : ℝ) / 4) ^ ((1 : ℝ) / 2) = 1 / 2 := by
    have hsq : ((1 : ℝ) / 2) ^ (2 : ℕ) = 1 / 4 := by norm_num
    rw [← hsq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h1div : (1 : ℝ) / (1 / 2) = (2 : ℕ) := by norm_num
  have hneg : -((1 : ℝ) / (1 / 2)) = -((2 : ℕ) : ℝ) := by norm_num
  refine ⟨1, 4, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    isBernoulliVerhulstSol_of_le_carryingCapacity (by norm_num) (by norm_num) (by norm_num),
    strictMonoOn_bernoulliVerhulstSol_Ici (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    tendsto_bernoulliVerhulstSol_atTop (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ?_, ?_, ?_, ?_⟩
  · have hexp_half : Real.exp (1 * (1 / 2) * (2 * Real.log 2 - 0)) = 2 := by
      rw [(by ring : (1 : ℝ) * (1 / 2) * (2 * Real.log 2 - 0) = Real.log 2),
        Real.exp_log (by norm_num)]
    have hexp_two : Real.exp (1 * (2 * Real.log 2 - 0)) = 4 := by
      have h2 : (1 : ℝ) * (2 * Real.log 2 - 0) = Real.log 4 := by
        rw [(by norm_num : (4 : ℝ) = 2 ^ (2 : ℕ)), Real.log_pow]; ring
      rw [h2, Real.exp_log (by norm_num)]
    rw [bernoulliVerhulstSol_apply, bernoulliVerhulstDenom_apply, hquarter, hexp_half, hexp_two,
      bernoulliVerhulstInflectionLevel_apply, hneg, h1div, Real.rpow_neg (by norm_num),
      Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  · rw [bernoulliVerhulstInflectionLevel_apply, hneg, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  · rw [bernoulliVerhulstField_apply, (by norm_num : (16 : ℝ) / 9 / 4 = (2 / 3) ^ (2 : ℕ)),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  · have hexp_half : Real.exp (1 * (1 / 2) * (2 * Real.log 3 - 0)) = 3 := by
      rw [(by ring : (1 : ℝ) * (1 / 2) * (2 * Real.log 3 - 0) = Real.log 3),
        Real.exp_log (by norm_num)]
    have hexp_two : Real.exp (1 * (2 * Real.log 3 - 0)) = 9 := by
      have h2 : (1 : ℝ) * (2 * Real.log 3 - 0) = Real.log 9 := by
        rw [(by norm_num : (9 : ℝ) = 3 ^ (2 : ℕ)), Real.log_pow]; ring
      rw [h2, Real.exp_log (by norm_num)]
    rw [bernoulliVerhulstSol_apply, bernoulliVerhulstDenom_apply, hquarter, hexp_half, hexp_two,
      h1div, Real.rpow_natCast]
    norm_num

/-- Negative-exponent finite-time extinction sharpness witness (`r = 1`, `K = 2`, `θ = -1 < 0`,
`t₀ = 0`, `y₀ = 1 < K`): `y(t) = 2 - exp t` solves the Bernoulli–Verhulst ODE on `[0, log 2)` and
agrees there with `ODE.bernoulliVerhulstSol 1 2 (-1) 0 1`, yet hits `0` at the finite time
`t_* = log 2 > 0` where `bernoulliVerhulstDenom 1 2 (-1) 0 1 (log 2) = 0`. -/
theorem exists_neg_theta_finite_time_extinction :
    ∃ (r K θ y₀ tStar : ℝ) (y : ℝ → ℝ),
      0 < r ∧ 0 < y₀ ∧ y₀ < K ∧ θ < 0 ∧ 0 < tStar ∧
      y 0 = y₀ ∧
      (∀ t ∈ Ico 0 tStar, 0 < y t) ∧
      EqOn y (bernoulliVerhulstSol r K θ 0 y₀) (Ico 0 tStar) ∧
      IsBernoulliVerhulstSolOn r K θ y (Ico 0 tStar) ∧
      bernoulliVerhulstDenom r K θ 0 y₀ tStar = 0 ∧
      y tStar = 0 := by
  refine ⟨1, 2, -1, 1, Real.log 2, fun t ↦ 2 - Real.exp t,
    by norm_num, by norm_num, by norm_num, by norm_num, Real.log_pos (by norm_num),
    by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hexp_lt : Real.exp t < 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_lt_exp.mpr ht.2
    linarith
  · intro t ht
    have hexp_lt : Real.exp t < 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_lt_exp.mpr ht.2
    have hyt_pos : 0 < 2 - Real.exp t := by linarith
    have hhalf_inv : ((1 : ℝ) / 2) ^ (-1 : ℝ) = 2 := by rw [Real.rpow_neg_one]; norm_num
    have hden_eq : bernoulliVerhulstDenom 1 2 (-1) 0 1 t = Real.exp (-t) * (2 - Real.exp t) := by
      rw [bernoulliVerhulstDenom_apply, hhalf_inv, (by ring : (1 : ℝ) * -1 * (t - 0) = -t),
        mul_sub, Real.exp_neg]
      field_simp [Real.exp_ne_zero t]; ring
    rw [bernoulliVerhulstSol_apply, hden_eq, (by norm_num : (1 : ℝ) / -1 = -1),
      (by ring : (1 : ℝ) * (t - 0) = t), Real.rpow_neg_one, Real.exp_neg]
    field_simp [Real.exp_ne_zero t, hyt_pos.ne']
  · intro t ht
    have hexp_lt : Real.exp t < 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_lt_exp.mpr ht.2
    have hyt_ne : 2 - Real.exp t ≠ 0 := by linarith
    have hd : HasDerivAt (fun s ↦ 2 - Real.exp s) (-Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_sub 2
    refine hd.hasDerivWithinAt.congr_deriv ?_
    rw [bernoulliVerhulstField_apply, Real.rpow_neg_one]
    field_simp [hyt_ne]; ring
  · rw [bernoulliVerhulstDenom_apply, Real.rpow_neg_one,
      (by ring : (1 : ℝ) * -1 * (Real.log 2 - 0) = -Real.log 2),
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · dsimp only; rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), sub_self]

end Witnesses

end ODE
