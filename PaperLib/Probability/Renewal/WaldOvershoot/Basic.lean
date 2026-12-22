module

public import TauCeti.Probability.Renewal.Measure

/-!
# First-Passage Events, Remainder Predicates, and Asymptotic Renewal Constants

This module introduces the basic definitions and structural lemmas for Wald's renewal overshoot
identity and excess-life renewal remainder analysis:

- First-passage level events `ProbabilityTheory.firstPassageLevelEvent` and measurability.
- Polynomial and exponential renewal remainder predicates
  `ProbabilityTheory.HasPolyRenewalRemainder` and `ProbabilityTheory.HasExpRenewalRemainder`,
  monotonicity, exponential-to-polynomial dominance, and the closed-form Erlang-2 renewal function
  `ProbabilityTheory.erlangTwoRenewalFun`.
- Asymptotic renewal moments and constants `MeasureTheory.Measure.renewalMean`,
  `MeasureTheory.Measure.renewalSecondMoment`, `MeasureTheory.Measure.renewalAsymptoticSlope`,
  `MeasureTheory.Measure.renewalAsymptoticIntercept`, `MeasureTheory.Measure.linearRenewalApprox`,
  `MeasureTheory.Measure.renewalRemainder`, and `MeasureTheory.Measure.renewalRemainderExt`,
  together with positivity and renewal-function bridge identities.

## Main declarations

- `ProbabilityTheory.firstPassageLevelEvent`, `ProbabilityTheory.HasPolyRenewalRemainder`,
  `ProbabilityTheory.HasExpRenewalRemainder`, `ProbabilityTheory.erlangTwoRenewalFun`.
- `MeasureTheory.Measure.renewalMean`, `MeasureTheory.Measure.renewalSecondMoment`,
  `MeasureTheory.Measure.renewalAsymptoticSlope`,
  `MeasureTheory.Measure.renewalAsymptoticIntercept`, `MeasureTheory.Measure.linearRenewalApprox`,
  `MeasureTheory.Measure.renewalRemainder`, `MeasureTheory.Measure.renewalRemainderExt`,
  `MeasureTheory.Measure.renewalMean_pos`, `MeasureTheory.Measure.renewalAsymptoticSlope_pos`,
  `MeasureTheory.Measure.renewalMeasure_real_Iic_eq_one_add`,
  `MeasureTheory.Measure.renewalMeasure_real_Iic_mul_renewalMean`.

## References

* Kateryna Akbash, Ivan Matsak, Oleg Zakusylo, *Estimates of the probability of a regenerative
  process reaching a high level*, arXiv:2510.24600 (2025) (source licensed under CC0 1.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### First-passage events, remainder predicates, and the Erlang-2 renewal function -/

section FirstPassageDefs

/-- For `H : ℕ → Ω → ℝ`, threshold `x : ℝ`, and step `m : ℕ`, the first-passage event over level `x`
at step `m` is `{ω | (∀ i < m, H i ω ≤ x) ∧ x < H m ω}`. -/
def firstPassageLevelEvent {Ω : Type*} (H : ℕ → Ω → ℝ) (x : ℝ) (m : ℕ) : Set Ω :=
  {ω | (∀ i < m, H i ω ≤ x) ∧ x < H m ω}

/-- Definitional equation for `firstPassageLevelEvent H x m`. -/
theorem firstPassageLevelEvent_def {Ω : Type*} (H : ℕ → Ω → ℝ) (x : ℝ) (m : ℕ) :
    firstPassageLevelEvent H x m = {ω | (∀ i < m, H i ω ≤ x) ∧ x < H m ω} := (rfl)

/-- Membership characterization for `firstPassageLevelEvent H x m`. -/
@[simp, grind =]
theorem mem_firstPassageLevelEvent_iff {Ω : Type*} {H : ℕ → Ω → ℝ} {x : ℝ} {m : ℕ} {ω : Ω} :
    ω ∈ firstPassageLevelEvent H x m ↔ (∀ i < m, H i ω ≤ x) ∧ x < H m ω := Iff.rfl

/-- At step `0`, the first-passage event over `x` is `{ω | x < H 0 ω}`. -/
@[simp, grind =]
theorem firstPassageLevelEvent_zero {Ω : Type*} (H : ℕ → Ω → ℝ) (x : ℝ) :
    firstPassageLevelEvent H x 0 = {ω | x < H 0 ω} := by ext ω; simp

/-- If `H i` is measurable for every `i ≤ m`, `firstPassageLevelEvent H x m` is measurable. -/
theorem measurableSet_firstPassageLevelEvent_of_le {Ω : Type*} [MeasurableSpace Ω]
    {H : ℕ → Ω → ℝ} (x : ℝ) {m : ℕ} (hH : ∀ i ≤ m, Measurable (H i)) :
    MeasurableSet (firstPassageLevelEvent H x m) := by
  have hpre : {ω | ∀ i < m, H i ω ≤ x} = ⋂ i ∈ Finset.range m, {ω | H i ω ≤ x} := by ext ω; simp
  rw [firstPassageLevelEvent_def, Set.ofPred_and, hpre]
  exact (Finset.measurableSet_biInter (Finset.range m) fun i hi ↦
    measurableSet_le (hH i (Nat.le_of_lt (Finset.mem_range.1 hi))) measurable_const).inter
    (measurableSet_lt measurable_const (hH m le_rfl))

/-- If every `H k` is measurable, each `firstPassageLevelEvent H x m` is measurable. -/
theorem measurableSet_firstPassageLevelEvent {Ω : Type*} [MeasurableSpace Ω]
    {H : ℕ → Ω → ℝ} (hH : ∀ k, Measurable (H k)) (x : ℝ) (m : ℕ) :
    MeasurableSet (firstPassageLevelEvent H x m) :=
  measurableSet_firstPassageLevelEvent_of_le x fun i _ ↦ hH i

end FirstPassageDefs

section RemainderPredicates

/-- A function `G : ℝ → ℝ` satisfies the polynomial renewal remainder bound with parameters
`(cR, cR', κ, Cφ)` if `0 < Cφ` and
`|G x - (cR * x + cR')| ≤ Cφ * (1 + x) ^ (-(κ - 2))` for `x > 0`. -/
def HasPolyRenewalRemainder (G : ℝ → ℝ) (cR cR' κ Cφ : ℝ) : Prop :=
  0 < Cφ ∧ ∀ x > 0, |G x - (cR * x + cR')| ≤ Cφ * (1 + x) ^ (-(κ - 2))

/-- Definitional equivalence for `HasPolyRenewalRemainder`. -/
@[simp, grind =]
theorem hasPolyRenewalRemainder_iff {G : ℝ → ℝ} {cR cR' κ Cφ : ℝ} :
    HasPolyRenewalRemainder G cR cR' κ Cφ ↔
      0 < Cφ ∧ ∀ x > 0, |G x - (cR * x + cR')| ≤ Cφ * (1 + x) ^ (-(κ - 2)) := Iff.rfl

/-- Increasing the prefactor `Cφ` preserves `HasPolyRenewalRemainder`. -/
theorem HasPolyRenewalRemainder.mono_const {G : ℝ → ℝ} {cR cR' κ Cφ₁ Cφ₂ : ℝ}
    (h : HasPolyRenewalRemainder G cR cR' κ Cφ₁) (hC : Cφ₁ ≤ Cφ₂) :
    HasPolyRenewalRemainder G cR cR' κ Cφ₂ :=
  ⟨lt_of_lt_of_le h.1 hC, fun x hx ↦
    (h.2 x hx).trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _))⟩

/-- Lowering the moment parameter `κ` weakens the polynomial decay rate on `(0, ∞)`. -/
theorem HasPolyRenewalRemainder.mono_exponent {G : ℝ → ℝ} {cR cR' κ₁ κ₂ Cφ : ℝ}
    (h : HasPolyRenewalRemainder G cR cR' κ₂ Cφ) (hκ : κ₁ ≤ κ₂) :
    HasPolyRenewalRemainder G cR cR' κ₁ Cφ :=
  ⟨h.1, fun x hx ↦ (h.2 x hx).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      h.1.le)⟩

/-- A function `G : ℝ → ℝ` satisfies the exponential renewal remainder bound with parameters
`(cR, cR', Cφ, Cφ')` if `0 < Cφ`, `0 < Cφ'`, and `|G x - (cR * x + cR')| ≤ Cφ * exp (-Cφ' * x)`
for every `x > 0`. -/
def HasExpRenewalRemainder (G : ℝ → ℝ) (cR cR' Cφ Cφ' : ℝ) : Prop :=
  0 < Cφ ∧ 0 < Cφ' ∧ ∀ x > 0, |G x - (cR * x + cR')| ≤ Cφ * Real.exp (-Cφ' * x)

/-- Definitional equivalence for `HasExpRenewalRemainder`. -/
@[simp, grind =]
theorem hasExpRenewalRemainder_iff {G : ℝ → ℝ} {cR cR' Cφ Cφ' : ℝ} :
    HasExpRenewalRemainder G cR cR' Cφ Cφ' ↔
      0 < Cφ ∧ 0 < Cφ' ∧ ∀ x > 0, |G x - (cR * x + cR')| ≤ Cφ * Real.exp (-Cφ' * x) := Iff.rfl

/-- Enlarging `Cφ` and shrinking a positive rate `Cφ'` preserves `HasExpRenewalRemainder`. -/
theorem HasExpRenewalRemainder.mono_const {G : ℝ → ℝ} {cR cR' Cφ₁ Cφ₂ Cφ₁' Cφ₂' : ℝ}
    (h : HasExpRenewalRemainder G cR cR' Cφ₁ Cφ₁') (hC : Cφ₁ ≤ Cφ₂)
    (hC'_pos : 0 < Cφ₂') (hC' : Cφ₂' ≤ Cφ₁') :
    HasExpRenewalRemainder G cR cR' Cφ₂ Cφ₂' :=
  ⟨lt_of_lt_of_le h.1 hC, hC'_pos, fun x hx ↦ (h.2.2 x hx).trans <|
    mul_le_mul hC (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_nonneg _)
      (lt_of_lt_of_le h.1 hC).le⟩

/-- Any function with an exponential renewal remainder satisfies the polynomial renewal remainder
bound of every real order `κ`. -/
theorem HasExpRenewalRemainder.exists_hasPolyRenewalRemainder {G : ℝ → ℝ} {cR cR' Cφ Cφ' : ℝ}
    (h : HasExpRenewalRemainder G cR cR' Cφ Cφ') (κ : ℝ) :
    ∃ C₁ > 0, HasPolyRenewalRemainder G cR cR' κ C₁ := by
  rcases h with ⟨hCφ, hCφ', hbd⟩
  let m : ℕ := ⌈κ - 2⌉₊
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos m)
  have hpow_pos : 0 < Cφ' ^ m := pow_pos hCφ' m
  let K : ℝ := (m.factorial : ℝ) * Real.exp Cφ' / Cφ' ^ m
  have hK_pos : 0 < K := by positivity
  refine ⟨Cφ * K, mul_pos hCφ hK_pos, mul_pos hCφ hK_pos, fun x hx ↦ ?_⟩
  have hx1_pos : 0 < 1 + x := by linarith
  have hfact := Real.pow_div_factorial_le_exp (Cφ' * (1 + x)) (by positivity) m
  have hexp_split : Real.exp (Cφ' * (1 + x)) = Real.exp Cφ' * Real.exp (Cφ' * x) := by
    rw [mul_add, mul_one, Real.exp_add]
  have hpow_le : (1 + x) ^ m * Real.exp (-Cφ' * x) ≤ K := by
    have h1 : Cφ' ^ m * (1 + x) ^ m ≤ (m.factorial : ℝ) * (Real.exp Cφ' * Real.exp (Cφ' * x)) := by
      have h0 := (div_le_iff₀ hm_pos).1 hfact
      rwa [← mul_pow, ← hexp_split, mul_comm (m.factorial : ℝ)]
    have h2 : Cφ' ^ m * ((1 + x) ^ m * Real.exp (-Cφ' * x)) ≤
        (m.factorial : ℝ) * Real.exp Cφ' := by
      calc Cφ' ^ m * ((1 + x) ^ m * Real.exp (-Cφ' * x))
          = (Cφ' ^ m * (1 + x) ^ m) * Real.exp (-Cφ' * x) := by ring
        _ ≤ ((m.factorial : ℝ) * (Real.exp Cφ' * Real.exp (Cφ' * x))) * Real.exp (-Cφ' * x) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = (m.factorial : ℝ) * Real.exp Cφ' * (Real.exp (Cφ' * x) * Real.exp (-Cφ' * x)) := by ring
        _ = (m.factorial : ℝ) * Real.exp Cφ' := by
            rw [← Real.exp_add, show Cφ' * x + -Cφ' * x = 0 by ring, Real.exp_zero, mul_one]
    exact (le_div_iff₀ hpow_pos).2 (by simpa [mul_comm] using h2)
  have hrpow_le : (1 + x) ^ (κ - 2) ≤ (1 + x) ^ m := by
    rw [← Real.rpow_natCast (1 + x) m]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil (κ - 2))
  have hexp_le : Real.exp (-Cφ' * x) ≤ K * (1 + x) ^ (-(κ - 2)) := by
    have hprod := (mul_le_mul_of_nonneg_right hrpow_le (Real.exp_nonneg _)).trans hpow_le
    calc Real.exp (-Cφ' * x)
        = ((1 + x) ^ (κ - 2) * Real.exp (-Cφ' * x)) * (1 + x) ^ (-(κ - 2)) := by
          rw [mul_comm _ ((1 + x) ^ (-(κ - 2))), ← mul_assoc,
            ← Real.rpow_add hx1_pos (-(κ - 2)) (κ - 2), neg_add_cancel, Real.rpow_zero, one_mul]
      _ ≤ K * (1 + x) ^ (-(κ - 2)) :=
          mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hx1_pos.le _)
  exact (hbd x hx).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hexp_le hCφ.le)

/-- The closed-form Erlang-2 renewal function
`m_λ(x) = (2 * lam * x + Real.exp (-2 * lam * x) - 1) / 4`. -/
noncomputable def erlangTwoRenewalFun (lam : ℝ) (x : ℝ) : ℝ :=
  (2 * lam * x + Real.exp (-2 * lam * x) - 1) / 4

/-- Function-level definitional equation for `erlangTwoRenewalFun lam`. -/
theorem erlangTwoRenewalFun_def (lam : ℝ) :
    erlangTwoRenewalFun lam = fun x ↦ (2 * lam * x + Real.exp (-2 * lam * x) - 1) / 4 := (rfl)

/-- Pointwise evaluation of `erlangTwoRenewalFun lam x`. -/
@[simp, grind =]
theorem erlangTwoRenewalFun_apply (lam x : ℝ) :
    erlangTwoRenewalFun lam x = (2 * lam * x + Real.exp (-2 * lam * x) - 1) / 4 := (rfl)

end RemainderPredicates

end ProbabilityTheory

namespace MeasureTheory.Measure

/-! ### Asymptotic renewal moments, linear approximation, and renewal remainder -/

section RenewalRemainderDefs

/-- The first real moment `μ₁(F) = ∫ u, (u : ℝ) ∂F` of a Borel measure `F` on `ℝ≥0`. -/
noncomputable def renewalMean (F : Measure ℝ≥0) : ℝ := ∫ u, (u : ℝ) ∂F

/-- Function-level definitional equation for `MeasureTheory.Measure.renewalMean`. -/
theorem renewalMean_def : renewalMean = fun F : Measure ℝ≥0 ↦ ∫ u, (u : ℝ) ∂F := (rfl)

/-- Evaluation of `F.renewalMean` as the Bochner integral `∫ u, (u : ℝ) ∂F`. -/
@[simp, grind =]
theorem renewalMean_apply (F : Measure ℝ≥0) : F.renewalMean = ∫ u, (u : ℝ) ∂F := (rfl)

/-- The second real moment `μ₂(F) = ∫ u, (u : ℝ) ^ 2 ∂F` of a Borel measure `F` on `ℝ≥0`. -/
noncomputable def renewalSecondMoment (F : Measure ℝ≥0) : ℝ := ∫ u, (u : ℝ) ^ 2 ∂F

/-- Function-level definitional equation for `MeasureTheory.Measure.renewalSecondMoment`. -/
theorem renewalSecondMoment_def : renewalSecondMoment = fun F : Measure ℝ≥0 ↦ ∫ u, (u : ℝ) ^ 2 ∂F :=
  (rfl)

/-- Evaluation of `F.renewalSecondMoment` as the Bochner integral `∫ u, (u : ℝ) ^ 2 ∂F`. -/
@[simp, grind =]
theorem renewalSecondMoment_apply (F : Measure ℝ≥0) : F.renewalSecondMoment = ∫ u, (u : ℝ) ^ 2 ∂F :=
  (rfl)

/-- The asymptotic renewal slope `c_R(F) = (F.renewalMean)⁻¹` of a Borel measure `F` on `ℝ≥0`. -/
noncomputable def renewalAsymptoticSlope (F : Measure ℝ≥0) : ℝ := (F.renewalMean)⁻¹

/-- Function-level definitional equation for `MeasureTheory.Measure.renewalAsymptoticSlope`. -/
theorem renewalAsymptoticSlope_def : renewalAsymptoticSlope = fun F ↦ (F.renewalMean)⁻¹ := (rfl)

/-- Evaluation of `F.renewalAsymptoticSlope` as `F.renewalMean⁻¹`. -/
@[simp, grind =]
theorem renewalAsymptoticSlope_apply (F : Measure ℝ≥0) :
    F.renewalAsymptoticSlope = F.renewalMean⁻¹ := (rfl)

/-- The second-moment asymptotic renewal intercept
`c'_R(F) = F.renewalSecondMoment / (2 * F.renewalMean ^ 2)` of a Borel measure `F` on `ℝ≥0`. -/
noncomputable def renewalAsymptoticIntercept (F : Measure ℝ≥0) : ℝ :=
  F.renewalSecondMoment / (2 * F.renewalMean ^ 2)

/-- Function-level definitional equation for `MeasureTheory.Measure.renewalAsymptoticIntercept`. -/
theorem renewalAsymptoticIntercept_def :
    renewalAsymptoticIntercept =
      fun F : Measure ℝ≥0 ↦ F.renewalSecondMoment / (2 * F.renewalMean ^ 2) := (rfl)

/-- Evaluation of `F.renewalAsymptoticIntercept` as
`F.renewalSecondMoment / (2 * F.renewalMean ^ 2)`. -/
@[simp, grind =]
theorem renewalAsymptoticIntercept_apply (F : Measure ℝ≥0) :
    F.renewalAsymptoticIntercept = F.renewalSecondMoment / (2 * F.renewalMean ^ 2) := (rfl)

/-- The two-term linear renewal approximation `L_F(x)`, equal to `0` for `x < 0` and
`F.renewalAsymptoticSlope * x + F.renewalAsymptoticIntercept` for `0 ≤ x`. -/
noncomputable def linearRenewalApprox (F : Measure ℝ≥0) (x : ℝ) : ℝ :=
  if x < 0 then 0 else F.renewalAsymptoticSlope * x + F.renewalAsymptoticIntercept

/-- Definitional equation for `F.linearRenewalApprox x`. -/
theorem linearRenewalApprox_def (F : Measure ℝ≥0) (x : ℝ) :
    F.linearRenewalApprox x =
      if x < 0 then 0 else F.renewalAsymptoticSlope * x + F.renewalAsymptoticIntercept := (rfl)

/-- On `(-∞, 0)`, the linear renewal approximation `F.linearRenewalApprox x` vanishes. -/
@[simp, grind =]
theorem linearRenewalApprox_of_neg (F : Measure ℝ≥0) {x : ℝ} (hx : x < 0) :
    F.linearRenewalApprox x = 0 := by rw [linearRenewalApprox_def, ite_eq_left hx]

/-- On `[0, ∞)`, `F.linearRenewalApprox x` equals
`F.renewalAsymptoticSlope * x + F.renewalAsymptoticIntercept`. -/
@[simp, grind =]
theorem linearRenewalApprox_of_nonneg (F : Measure ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    F.linearRenewalApprox x = F.renewalAsymptoticSlope * x + F.renewalAsymptoticIntercept := by
  rw [linearRenewalApprox_def, ite_eq_right (not_lt.2 hx)]

/-- The renewal remainder `Δ_F(t) = U([0, t]) - (c_R(F) t + c'_R(F))` on `ℝ≥0`. -/
noncomputable def renewalRemainder (F : Measure ℝ≥0) (t : ℝ≥0) : ℝ :=
  F.renewalMeasure.real (Set.Iic t) -
    (F.renewalAsymptoticSlope * (t : ℝ) + F.renewalAsymptoticIntercept)

/-- Function-level definitional equation for `F.renewalRemainder`. -/
theorem renewalRemainder_def (F : Measure ℝ≥0) :
    F.renewalRemainder = fun t : ℝ≥0 ↦
      F.renewalMeasure.real (Set.Iic t) -
        (F.renewalAsymptoticSlope * (t : ℝ) + F.renewalAsymptoticIntercept) := (rfl)

/-- Pointwise evaluation of `F.renewalRemainder t`. -/
@[simp, grind =]
theorem renewalRemainder_apply (F : Measure ℝ≥0) (t : ℝ≥0) :
    F.renewalRemainder t =
      F.renewalMeasure.real (Set.Iic t) -
        (F.renewalAsymptoticSlope * (t : ℝ) + F.renewalAsymptoticIntercept) := (rfl)

/-- Extension of `F.renewalRemainder` from `ℝ≥0` to `ℝ` by `0` on `(-∞, 0)`. -/
noncomputable def renewalRemainderExt (F : Measure ℝ≥0) (x : ℝ) : ℝ :=
  if 0 ≤ x then F.renewalRemainder x.toNNReal else 0

/-- Definitional equation for `F.renewalRemainderExt x`. -/
theorem renewalRemainderExt_def (F : Measure ℝ≥0) (x : ℝ) :
    F.renewalRemainderExt x = if 0 ≤ x then F.renewalRemainder x.toNNReal else 0 := (rfl)

/-- On `(-∞, 0)`, the extended renewal remainder `F.renewalRemainderExt x` vanishes. -/
@[simp, grind =]
theorem renewalRemainderExt_of_neg (F : Measure ℝ≥0) {x : ℝ} (hx : x < 0) :
    F.renewalRemainderExt x = 0 := by rw [renewalRemainderExt_def, ite_eq_right (not_le.2 hx)]

/-- On `[0, ∞)`, `F.renewalRemainderExt x` agrees with `F.renewalRemainder x.toNNReal`. -/
theorem renewalRemainderExt_of_nonneg (F : Measure ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    F.renewalRemainderExt x = F.renewalRemainder x.toNNReal := by
  rw [renewalRemainderExt_def, ite_eq_left hx]

/-- On coerced non-negative reals `t : ℝ≥0`, `F.renewalRemainderExt (t : ℝ)` equals
`F.renewalRemainder t`. -/
@[simp, grind =]
theorem renewalRemainderExt_coe (F : Measure ℝ≥0) (t : ℝ≥0) :
    F.renewalRemainderExt (t : ℝ) = F.renewalRemainder t := by
  rw [renewalRemainderExt_of_nonneg F t.coe_nonneg, Real.toNNReal_coe]

/-- The first real moment `F.renewalMean` of any measure on `ℝ≥0` is non-negative. -/
theorem renewalMean_nonneg (F : Measure ℝ≥0) : 0 ≤ F.renewalMean := by
  rw [renewalMean_apply]; exact integral_nonneg fun u ↦ u.coe_nonneg

/-- The second real moment `F.renewalSecondMoment` of any measure on `ℝ≥0` is non-negative. -/
theorem renewalSecondMoment_nonneg (F : Measure ℝ≥0) : 0 ≤ F.renewalSecondMoment := by
  rw [renewalSecondMoment_apply]; exact integral_nonneg fun u ↦ sq_nonneg (u : ℝ)

/-- The asymptotic renewal slope `F.renewalAsymptoticSlope` is non-negative. -/
theorem renewalAsymptoticSlope_nonneg (F : Measure ℝ≥0) : 0 ≤ F.renewalAsymptoticSlope := by
  rw [renewalAsymptoticSlope_apply]; exact inv_nonneg.2 F.renewalMean_nonneg

/-- The asymptotic renewal intercept `F.renewalAsymptoticIntercept` is non-negative. -/
theorem renewalAsymptoticIntercept_nonneg (F : Measure ℝ≥0) : 0 ≤ F.renewalAsymptoticIntercept := by
  rw [renewalAsymptoticIntercept_apply]
  exact div_nonneg F.renewalSecondMoment_nonneg (by positivity)

/-- When `(u : ℝ)` is `F`-integrable, `ENNReal.ofReal F.renewalMean` equals the extended first
moment `∫⁻ u, (u : ℝ≥0∞) ∂F`. -/
theorem ofReal_renewalMean {F : Measure ℝ≥0} (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) :
    ENNReal.ofReal F.renewalMean = ∫⁻ u, (u : ℝ≥0∞) ∂F := by
  rw [renewalMean_apply,
    ofReal_integral_eq_lintegral_ofReal hm1 (Eventually.of_forall fun u ↦ u.coe_nonneg)]
  exact lintegral_congr fun u ↦ ENNReal.ofReal_coe_nnreal

/-- For a probability measure `F` on `ℝ≥0` with `F {0} < 1` and integrable first moment, the mean
`F.renewalMean` is strictly positive. -/
theorem renewalMean_pos {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hF : F {0} < 1)
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) : 0 < F.renewalMean := by
  refine lt_of_le_of_ne F.renewalMean_nonneg fun h0 ↦ hF.ne ?_
  have hlint : ∫⁻ u, (u : ℝ≥0∞) ∂F = 0 := by
    rw [← F.ofReal_renewalMean hm1, ← h0, ENNReal.ofReal_zero]
  refine (mem_ae_iff_prob_eq_one (measurableSet_singleton 0)).1 ?_
  filter_upwards [(lintegral_eq_zero_iff measurable_coe_nnreal_ennreal).1 hlint] with u hu
  simpa using hu

/-- For a probability measure `F` on `ℝ≥0` with `F {0} < 1` and integrable first moment, the
asymptotic renewal slope `F.renewalAsymptoticSlope` is strictly positive. -/
theorem renewalAsymptoticSlope_pos {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hF : F {0} < 1)
    (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) : 0 < F.renewalAsymptoticSlope := by
  rw [renewalAsymptoticSlope_apply]; exact inv_pos.2 (F.renewalMean_pos hF hm1)

/-- For a probability measure `F` on `ℝ≥0` with `F {0} < 1` and integrable first moment,
`F.renewalAsymptoticSlope * F.renewalMean = 1`. -/
theorem renewalAsymptoticSlope_mul_renewalMean {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hF : F {0} < 1) (hm1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F) :
    F.renewalAsymptoticSlope * F.renewalMean = 1 := by
  rw [renewalAsymptoticSlope_apply]; exact inv_mul_cancel₀ (F.renewalMean_pos hF hm1).ne'

/-- For a probability measure `F` on `ℝ≥0` with `F {0} < 1`, the real-valued renewal mass of
`[0, t]` equals `1 + (F.renewalFunction t).toReal`. -/
theorem renewalMeasure_real_Iic_eq_one_add {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hF : F {0} < 1) (t : ℝ≥0) :
    F.renewalMeasure.real (Set.Iic t) = 1 + (F.renewalFunction t).toReal := by
  rw [measureReal_def, F.renewalMeasure_Iic t,
    ENNReal.toReal_add ENNReal.one_ne_top (F.renewalFunction_lt_top hF t).ne, ENNReal.toReal_one]

/-- For a probability measure `F` on `ℝ≥0` with `F {0} < 1`, multiplying `U([0, t])` by
`F.renewalMean` gives `(1 + (F.renewalFunction t).toReal) * F.renewalMean`. -/
theorem renewalMeasure_real_Iic_mul_renewalMean {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    (hF : F {0} < 1) (t : ℝ≥0) :
    F.renewalMeasure.real (Set.Iic t) * F.renewalMean =
      (1 + (F.renewalFunction t).toReal) * F.renewalMean := by
  rw [F.renewalMeasure_real_Iic_eq_one_add hF t]

end RenewalRemainderDefs

end MeasureTheory.Measure
