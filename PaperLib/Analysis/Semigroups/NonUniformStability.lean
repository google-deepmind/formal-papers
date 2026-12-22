module

public import PaperLib.Analysis.Semigroups.KorevaarNewman
public import PaperLib.Analysis.Semigroups.Spectral

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Resolvent.NeumannSeries
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Non-Uniform Stability of Strongly Continuous Semigroups

This module develops the non-uniform stability theory for strongly continuous one-parameter
semigroups (`C₀`-semigroups) on normed and complex Banach spaces:

* Canonical predicates `IsStronglyStable`, `IsPolynomiallyStableOfOrder`, and
  `IsLogarithmicallyStableOfOrder`, with `_def`, `_iff`, monotonicity, implication bridges, and
  `R(0, A)` characterizations.
* A unified resolvent lower-bound engine yielding the necessary imaginary-axis resolvent bounds
  for polynomial stability (forward Borichev–Tomilov) and logarithmic stability (forward
  Batty–Duyckaerts), plus sharp optimality negations from exponential resolvent lower bounds.
* The Arendt–Batty–Lyubich–Vũ strong stability theorem and the full Batty–Duyckaerts logarithmic
  stability equivalences (both explicit and `limsup` forms), derived from the quantitative
  Korevaar–Newman rectangle contour estimate in `PaperLib.Analysis.Semigroups.KorevaarNewman`.

## Main declarations

* `StronglyContinuousSemigroup.IsStronglyStable`,
  `StronglyContinuousSemigroup.IsPolynomiallyStableOfOrder`,
  `StronglyContinuousSemigroup.IsLogarithmicallyStableOfOrder` — canonical non-uniform stability
  predicates with `_def`, `_iff`, monotonicity, implication bridges, and `R(0, A)` equivalences.
* `StronglyContinuousSemigroup.IsPolynomiallyStableOfOrder.resolvent_poly_imag`,
  `StronglyContinuousSemigroup.IsLogarithmicallyStableOfOrder.resolvent_exp_imag` — necessary
  imaginary-axis resolvent bounds from polynomial and logarithmic stability.
* `StronglyContinuousSemigroup.not_tendsto_log_pow_mul_norm_resolvent_zero_of_exp_lower_bound`,
  `StronglyContinuousSemigroup.not_isLogarithmicallyStableOfOrder_of_exp_lower_bound`,
  `StronglyContinuousSemigroup.not_isPolynomiallyStableOfOrder_of_exp_lower_bound` — sharp
  optimality negations from exponential resolvent lower bounds along `iℝ`.
* `StronglyContinuousSemigroup.isStronglyStable_of_imag_subset_resolventSet` — Arendt–Batty–
  Lyubich–Vũ strong stability criterion.
* `StronglyContinuousSemigroup.isLogarithmicallyStableOfOrder_iff_resolvent_exp_imag`,
  `StronglyContinuousSemigroup.isLogarithmicallyStableOfOrder_iff_limsup_exp_resolvent_imag` —
  Batty–Duyckaerts logarithmic stability equivalences.
* Positive and negative `[Nontrivial]` witnesses on `ℂ`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Semigroups

namespace StronglyContinuousSemigroup

/-! ### Section 1: Canonical non-uniform stability predicates -/

section StabilityPredicates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A `C₀`-semigroup `S` is **strongly stable** if every orbit converges to `0` as `t → ∞`. -/
@[expose]
def IsStronglyStable (S : StronglyContinuousSemigroup X) : Prop :=
  ∀ x : X, Tendsto (fun t : ℝ ↦ S.realOperator t x) atTop (𝓝 0)

/-- Unfolding equation for `StronglyContinuousSemigroup.IsStronglyStable`. -/
theorem isStronglyStable_def (S : StronglyContinuousSemigroup X) :
    S.IsStronglyStable =
      (∀ x : X, Tendsto (fun t : ℝ ↦ S.realOperator t x) atTop (𝓝 0)) :=
  rfl

@[simp, grind =]
theorem isStronglyStable_iff (S : StronglyContinuousSemigroup X) :
    S.IsStronglyStable ↔ ∀ x : X, Tendsto (fun t : ℝ ↦ S.realOperator t x) atTop (𝓝 0) :=
  Iff.rfl

/-- A `C₀`-semigroup `S` is **polynomially stable of order `α`** (`α > 0`) if `S` is uniformly
bounded and `‖S(t) x‖ ≤ C (1 + t)^{-α} ‖A x‖` for all `t ≥ 0` and `x ∈ D(A)`. -/
@[expose]
def IsPolynomiallyStableOfOrder (S : StronglyContinuousSemigroup X) (α : ℝ) : Prop :=
  (∃ M : ℝ, S.HasGrowthBound 0 M) ∧ 0 < α ∧
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : S.generator.domain,
      ‖S.realOperator t (x : X)‖ ≤ C * (1 + t) ^ (-α) * ‖S.generator x‖

/-- Unfolding equation for `StronglyContinuousSemigroup.IsPolynomiallyStableOfOrder`. -/
theorem isPolynomiallyStableOfOrder_def (S : StronglyContinuousSemigroup X) (α : ℝ) :
    S.IsPolynomiallyStableOfOrder α =
      ((∃ M : ℝ, S.HasGrowthBound 0 M) ∧ 0 < α ∧
        ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : S.generator.domain,
          ‖S.realOperator t (x : X)‖ ≤ C * (1 + t) ^ (-α) * ‖S.generator x‖) :=
  rfl

@[simp, grind =]
theorem isPolynomiallyStableOfOrder_iff (S : StronglyContinuousSemigroup X) (α : ℝ) :
    S.IsPolynomiallyStableOfOrder α ↔
      (∃ M : ℝ, S.HasGrowthBound 0 M) ∧ 0 < α ∧
        ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : S.generator.domain,
          ‖S.realOperator t (x : X)‖ ≤ C * (1 + t) ^ (-α) * ‖S.generator x‖ :=
  Iff.rfl

/-- A `C₀`-semigroup `S` is **logarithmically stable of order `α`** (`α > 0`) if `S` is uniformly
bounded and `‖S(t) x‖ ≤ C (log (2 + t))^{-α} ‖A x‖` for all `t ≥ 0` and `x ∈ D(A)`. -/
@[expose]
def IsLogarithmicallyStableOfOrder (S : StronglyContinuousSemigroup X) (α : ℝ) : Prop :=
  (∃ M : ℝ, S.HasGrowthBound 0 M) ∧ 0 < α ∧
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : S.generator.domain,
      ‖S.realOperator t (x : X)‖ ≤ C * (Real.log (2 + t)) ^ (-α) * ‖S.generator x‖

/-- Unfolding equation for `StronglyContinuousSemigroup.IsLogarithmicallyStableOfOrder`. -/
theorem isLogarithmicallyStableOfOrder_def (S : StronglyContinuousSemigroup X) (α : ℝ) :
    S.IsLogarithmicallyStableOfOrder α =
      ((∃ M : ℝ, S.HasGrowthBound 0 M) ∧ 0 < α ∧
        ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : S.generator.domain,
          ‖S.realOperator t (x : X)‖ ≤ C * (Real.log (2 + t)) ^ (-α) * ‖S.generator x‖) :=
  rfl

@[simp, grind =]
theorem isLogarithmicallyStableOfOrder_iff (S : StronglyContinuousSemigroup X) (α : ℝ) :
    S.IsLogarithmicallyStableOfOrder α ↔
      (∃ M : ℝ, S.HasGrowthBound 0 M) ∧ 0 < α ∧
        ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x : S.generator.domain,
          ‖S.realOperator t (x : X)‖ ≤ C * (Real.log (2 + t)) ^ (-α) * ‖S.generator x‖ :=
  Iff.rfl

/-- Uniform exponential stability implies strong stability. -/
theorem IsUniformlyExponentiallyStable.isStronglyStable {S : StronglyContinuousSemigroup X}
    (h : S.IsUniformlyExponentiallyStable) : S.IsStronglyStable := by
  obtain ⟨ε, hε, M, hb⟩ := S.isUniformlyExponentiallyStable_iff.mp h
  intro x
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ((S.realOperator t).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg x))) ?_
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-ε * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hε)
  simpa using (hexp.const_mul M).mul_const ‖x‖

/-- Polynomial stability is monotone downward in the decay exponent `α`. -/
theorem IsPolynomiallyStableOfOrder.mono {S : StronglyContinuousSemigroup X} {α β : ℝ}
    (h : S.IsPolynomiallyStableOfOrder α) (hβ : 0 < β) (hβα : β ≤ α) :
    S.IsPolynomiallyStableOfOrder β := by
  rcases h with ⟨hb, _, C, hC⟩
  refine ⟨hb, hβ, max C 0, fun t ht x ↦ ?_⟩
  have hpow : (1 + t) ^ (-α) ≤ (1 + t) ^ (-β) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hβα)
  exact (hC t ht x).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_left C 0) hpow (Real.rpow_nonneg (by linarith) _) (le_max_right C 0))
    (norm_nonneg _)

/-- Logarithmic stability is monotone downward in the decay exponent `α`. -/
theorem IsLogarithmicallyStableOfOrder.mono {S : StronglyContinuousSemigroup X} {α β : ℝ}
    (h : S.IsLogarithmicallyStableOfOrder α) (hβ : 0 < β) (hβα : β ≤ α) :
    S.IsLogarithmicallyStableOfOrder β := by
  rcases h with ⟨hb, _, C, hC⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨hb, hβ, max C 0 * (Real.log 2) ^ (β - α), fun t ht x ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log (2 + t) := Real.log_le_log two_pos (by linarith)
  have hlog_pos : 0 < Real.log (2 + t) := hlog2.trans_le hlog_ge
  have hpow : (Real.log (2 + t)) ^ (-α) ≤ (Real.log 2) ^ (β - α) * (Real.log (2 + t)) ^ (-β) := by
    have hle := Real.rpow_le_rpow_of_nonpos hlog2 hlog_ge (sub_nonpos.mpr hβα)
    rw [show -α = (β - α) + (-β) by ring, Real.rpow_add hlog_pos]
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hlog_pos.le _)
  have h1 : C * (Real.log (2 + t)) ^ (-α) ≤
      max C 0 * (Real.log 2) ^ (β - α) * (Real.log (2 + t)) ^ (-β) := by
    calc C * (Real.log (2 + t)) ^ (-α)
        ≤ max C 0 * ((Real.log 2) ^ (β - α) * (Real.log (2 + t)) ^ (-β)) :=
          mul_le_mul (le_max_left C 0) hpow (Real.rpow_nonneg hlog_pos.le _) (le_max_right C 0)
      _ = max C 0 * (Real.log 2) ^ (β - α) * (Real.log (2 + t)) ^ (-β) := by ring
  exact (hC t ht x).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))

/-- For a uniformly bounded `C₀`-semigroup on a Banach space, strong decay on `D(A)` extends by
density to strong stability on `X`. -/
theorem isStronglyStable_of_tendsto_domain [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (hdom : ∀ x : S.generator.domain, Tendsto (fun t : ℝ ↦ S.realOperator t (x : X)) atTop (𝓝 0)) :
    S.IsStronglyStable := by
  intro x
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  obtain ⟨y, hy_ball, hy_mem⟩ := Metric.dense_iff.mp S.dense_domain x (ε / (2 * M)) (by positivity)
  have hy_dom : y ∈ S.generator.domain := by rwa [S.generator_domain]
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp (hdom ⟨y, hy_dom⟩)) (ε / 2) (half_pos hε)
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right T 0) ht
  have h1 : ‖S.realOperator t y‖ < ε / 2 := by
    simpa [dist_zero_right] using hT t (le_trans (le_max_left T 0) ht)
  have h2 : ‖S.realOperator t (x - y)‖ < ε / 2 := by
    have hnorm : ‖S.realOperator t‖ ≤ M := by simpa using hb.bound t ht0
    have hdist : ‖x - y‖ < ε / (2 * M) := by
      simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hy_ball
    calc ‖S.realOperator t (x - y)‖
        ≤ M * ‖x - y‖ := ((S.realOperator t).le_opNorm _).trans (by gcongr)
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hdist hM_pos
      _ = ε / 2 := by field_simp
  rw [dist_zero_right]
  have hsplit : S.realOperator t x = S.realOperator t (x - y) + S.realOperator t y := by
    rw [← (S.realOperator t).map_add, sub_add_cancel]
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Logarithmic stability of any positive order implies strong stability on a Banach space. -/
theorem IsLogarithmicallyStableOfOrder.isStronglyStable [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {α : ℝ} (h : S.IsLogarithmicallyStableOfOrder α) :
    S.IsStronglyStable := by
  rcases h with ⟨⟨M, hb⟩, hα, C, hC⟩
  refine isStronglyStable_of_tendsto_domain hb fun x ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hC t ht x) ?_
  have hlog : Tendsto (fun t : ℝ ↦ Real.log (2 + t)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 2 tendsto_id)
  simpa using (((tendsto_rpow_neg_atTop hα).comp hlog).const_mul C).mul_const ‖S.generator x‖

/-- Polynomial stability of order `α` implies logarithmic stability of every order `β > 0`. -/
theorem IsPolynomiallyStableOfOrder.isLogarithmicallyStableOfOrder
    {S : StronglyContinuousSemigroup X} {α β : ℝ} (h : S.IsPolynomiallyStableOfOrder α)
    (hβ : 0 < β) : S.IsLogarithmicallyStableOfOrder β := by
  rcases h with ⟨hb, hα, C, hC⟩
  refine ⟨hb, hβ, max C 0 * ((β / α) ^ β * (2 : ℝ) ^ α), fun t ht x ↦ ?_⟩
  have h2t : 0 < 2 + t := by linarith
  have h1t : 0 < 1 + t := by linarith
  have hlog_pos : 0 < Real.log (2 + t) := Real.log_pos (by linarith)
  have hlog_le : Real.log (2 + t) ≤ (β / α) * (2 + t) ^ (α / β) := by
    have h1 : Real.log ((2 + t) ^ (α / β)) ≤ (2 + t) ^ (α / β) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2t _)).trans (by linarith)
    rw [Real.log_rpow h2t] at h1
    calc Real.log (2 + t) = (β / α) * ((α / β) * Real.log (2 + t)) := by field_simp
      _ ≤ (β / α) * (2 + t) ^ (α / β) := by gcongr
  have hpow : (Real.log (2 + t)) ^ β * (1 + t) ^ (-α) ≤ (β / α) ^ β * (2 : ℝ) ^ α := by
    have h1 : (Real.log (2 + t)) ^ β ≤ (β / α) ^ β * (2 + t) ^ α := by
      calc (Real.log (2 + t)) ^ β
          ≤ ((β / α) * (2 + t) ^ (α / β)) ^ β := Real.rpow_le_rpow hlog_pos.le hlog_le hβ.le
        _ = (β / α) ^ β * (2 + t) ^ α := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h2t.le,
              div_mul_cancel₀ _ hβ.ne']
    have h2 : (2 + t) ^ α ≤ (2 : ℝ) ^ α * (1 + t) ^ α := by
      rw [← Real.mul_rpow (by positivity) h1t.le]
      exact Real.rpow_le_rpow h2t.le (by linarith) hα.le
    have h12 : (Real.log (2 + t)) ^ β ≤ (β / α) ^ β * ((2 : ℝ) ^ α * (1 + t) ^ α) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc (Real.log (2 + t)) ^ β * (1 + t) ^ (-α)
        ≤ ((β / α) ^ β * ((2 : ℝ) ^ α * (1 + t) ^ α)) * (1 + t) ^ (-α) :=
          mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg h1t.le _)
      _ = (β / α) ^ β * (2 : ℝ) ^ α * ((1 + t) ^ α * (1 + t) ^ (-α)) := by ring
      _ = (β / α) ^ β * (2 : ℝ) ^ α := by
          rw [← Real.rpow_add h1t, add_neg_cancel, Real.rpow_zero, mul_one]
  have h1 : (1 + t) ^ (-α) ≤ (β / α) ^ β * (2 : ℝ) ^ α * (Real.log (2 + t)) ^ (-β) := by
    calc (1 + t) ^ (-α)
        = ((Real.log (2 + t)) ^ β * (1 + t) ^ (-α)) * (Real.log (2 + t)) ^ (-β) := by
          rw [mul_right_comm, ← Real.rpow_add hlog_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ ≤ (β / α) ^ β * (2 : ℝ) ^ α * (Real.log (2 + t)) ^ (-β) := by gcongr
  have hcoef : C * (1 + t) ^ (-α) ≤
      max C 0 * ((β / α) ^ β * (2 : ℝ) ^ α) * (Real.log (2 + t)) ^ (-β) := by
    calc C * (1 + t) ^ (-α)
        ≤ max C 0 * ((β / α) ^ β * (2 : ℝ) ^ α * (Real.log (2 + t)) ^ (-β)) :=
          mul_le_mul (le_max_left C 0) h1 (Real.rpow_nonneg h1t.le _) (le_max_right C 0)
      _ = max C 0 * ((β / α) ^ β * (2 : ℝ) ^ α) * (Real.log (2 + t)) ^ (-β) := by ring
  exact (hC t ht x).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

/-- Polynomial stability implies strong stability on a Banach space. -/
theorem IsPolynomiallyStableOfOrder.isStronglyStable [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {α : ℝ} (h : S.IsPolynomiallyStableOfOrder α) :
    S.IsStronglyStable :=
  (h.isLogarithmicallyStableOfOrder zero_lt_one).isStronglyStable

end StabilityPredicates

section ResolventZeroEquiv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- When `0 ∈ ρ(A)`, a decay bound `‖S(t) x‖ ≤ c ‖A x‖` on `D(A)` is equivalent to the
operator-norm bound `‖S(t) ∘ R(0, A)‖ ≤ c`. -/
theorem forall_domain_norm_le_iff_norm_comp_resolvent_zero {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {t c : ℝ} (hc : 0 ≤ c) :
    (∀ x : S.generator.domain, ‖S.realOperator t (x : X)‖ ≤ c * ‖S.generator x‖) ↔
      ‖S.realOperator t ∘L
        (LinearPMap.resolvent (S.complexGenerator hS) 0).restrictScalars ℝ‖ ≤ c := by
  let A := S.complexGenerator hS
  let R0 := LinearPMap.resolvent A 0
  constructor
  · intro h
    refine ContinuousLinearMap.opNorm_le_bound _ hc fun y ↦ ?_
    have hmem : R0 y ∈ S.generator.domain := by
      have h1 : R0 y ∈ A.domain := LinearPMap.resolvent_mem_domain h0 y
      simpa [A, S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, S.generator_domain]
        using h1
    have hgen : S.generator ⟨R0 y, hmem⟩ = -y := by
      have hA : A ⟨R0 y, LinearPMap.resolvent_mem_domain h0 y⟩ = -y := by
        simpa [A, R0] using LinearPMap.apply_resolvent h0 y
      simpa [A, S.complexGenerator_apply hS] using hA
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', hgen,
      norm_neg] using h ⟨R0 y, hmem⟩
  · intro h x
    have hx_mem : (x : X) ∈ A.domain := by
      simpa [A, S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, S.generator_domain]
        using x.property
    have hleft : R0 (-S.generator x) = (x : X) := by
      simpa [A, R0, S.complexGenerator_apply hS] using
        LinearPMap.resolvent_smul_sub_apply h0 ⟨(x : X), hx_mem⟩
    have hbound := (S.realOperator t ∘L R0.restrictScalars ℝ).le_opNorm (-S.generator x)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', hleft,
      norm_neg] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- When `0 ∈ ρ(A)`, polynomial stability of order `α` is equivalent to
`‖S(t) ∘ R(0, A)‖ ≤ C (1 + t)^{-α}` for all `t ≥ 0`. -/
theorem isPolynomiallyStableOfOrder_iff_resolvent_zero {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    (α : ℝ) :
    S.IsPolynomiallyStableOfOrder α ↔
      (∃ M : ℝ, S.HasGrowthBound 0 M) ∧ 0 < α ∧
        ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          ‖S.realOperator t ∘L
            (LinearPMap.resolvent (S.complexGenerator hS) 0).restrictScalars ℝ‖ ≤
              C * (1 + t) ^ (-α) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, fun t ht ↦ ?_⟩
    have hpow : 0 ≤ (1 + t) ^ (-α) := Real.rpow_nonneg (by linarith) _
    refine (forall_domain_norm_le_iff_norm_comp_resolvent_zero hS h0
      (mul_nonneg (le_max_right C 0) hpow)).mp fun x ↦ (hC t ht x).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) hpow)
      (norm_nonneg _)
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, fun t ht x ↦ ?_⟩
    have hpow : 0 ≤ (1 + t) ^ (-α) := Real.rpow_nonneg (by linarith) _
    exact ((forall_domain_norm_le_iff_norm_comp_resolvent_zero hS h0
      (mul_nonneg (le_max_right C 0) hpow)).mpr
      ((hC t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hpow))) x

/-- When `0 ∈ ρ(A)`, logarithmic stability of order `α` is equivalent to
`‖S(t) ∘ R(0, A)‖ ≤ C (log (2 + t))^{-α}` for all `t ≥ 0`. -/
theorem isLogarithmicallyStableOfOrder_iff_resolvent_zero {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    (α : ℝ) :
    S.IsLogarithmicallyStableOfOrder α ↔
      (∃ M : ℝ, S.HasGrowthBound 0 M) ∧ 0 < α ∧
        ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
          ‖S.realOperator t ∘L
            (LinearPMap.resolvent (S.complexGenerator hS) 0).restrictScalars ℝ‖ ≤
              C * (Real.log (2 + t)) ^ (-α) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, fun t ht ↦ ?_⟩
    have hpow : 0 ≤ (Real.log (2 + t)) ^ (-α) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    refine (forall_domain_norm_le_iff_norm_comp_resolvent_zero hS h0
      (mul_nonneg (le_max_right C 0) hpow)).mp fun x ↦ (hC t ht x).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) hpow)
      (norm_nonneg _)
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, fun t ht x ↦ ?_⟩
    have hpow : 0 ≤ (Real.log (2 + t)) ^ (-α) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
    exact ((forall_domain_norm_le_iff_norm_comp_resolvent_zero hS h0
      (mul_nonneg (le_max_right C 0) hpow)).mpr
      ((hC t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hpow))) x

end ResolventZeroEquiv

/-! ### Section 2: Resolvent lower-bound engine and necessary resolvent bounds -/

section ResolventLowerBound

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- If `S` is uniformly bounded and `‖x‖ ≤ K ‖(iω - A) x‖` on `D(A)` for some `K > 0`, then
`iω ∈ ρ(A)` and `‖R(iω, A)‖ ≤ K`. -/
theorem mem_resolventSet_and_norm_resolvent_le_of_imag_lower_bound
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M) (ω : ℝ) {K : ℝ} (hK : 0 < K)
    (hlb : ∀ x : (S.complexGenerator hS).domain,
      ‖(x : X)‖ ≤ K * ‖((ω : ℂ) * I) • (x : X) - S.complexGenerator hS x‖) :
    (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet ∧
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ K := by
  let A := S.complexGenerator hS
  set σ : ℝ := 1 / (4 * K)
  have hσ_pos : 0 < σ := by positivity
  set z : ℂ := (σ : ℂ) + (ω : ℂ) * I
  have hz_mem : z ∈ A.continuousResolventSet :=
    S.mem_continuousResolventSet_complexGenerator hS hb (by simp [z, hσ_pos])
  have hRz_norm : ‖LinearPMap.resolvent A z‖ ≤ (4 / 3) * K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    let x : A.domain := ⟨LinearPMap.resolvent A z y, LinearPMap.resolvent_mem_domain hz_mem y⟩
    have hx_eq : ((ω : ℂ) * I) • (x : X) - A x = y - (σ : ℂ) • (x : X) := by
      have h2 : z • (x : X) - A x = y := LinearPMap.smul_sub_apply_resolvent hz_mem y
      calc ((ω : ℂ) * I) • (x : X) - A x = (z • (x : X) - A x) - (σ : ℂ) • (x : X) := by
            simp only [z, add_smul]; abel
        _ = y - (σ : ℂ) • (x : X) := by rw [h2]
    have h1 := hlb x
    rw [hx_eq] at h1
    have h2 : ‖y - (σ : ℂ) • (x : X)‖ ≤ ‖y‖ + σ * ‖(x : X)‖ :=
      (norm_sub_le _ _).trans <| by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
    have hKσ : K * σ = 1 / 4 := by dsimp [σ]; field_simp
    have h3 : ‖(x : X)‖ ≤ K * ‖y‖ + (1 / 4) * ‖(x : X)‖ := by
      calc ‖(x : X)‖ ≤ K * (‖y‖ + σ * ‖(x : X)‖) := h1.trans (mul_le_mul_of_nonneg_left h2 hK.le)
        _ = K * ‖y‖ + (K * σ) * ‖(x : X)‖ := by ring
        _ = K * ‖y‖ + (1 / 4) * ‖(x : X)‖ := by rw [hKσ]
    linarith
  have hdist : ‖(ω : ℂ) * I - z‖ * ‖LinearPMap.resolvent A z‖ < 1 := by
    have hsub : ‖(ω : ℂ) * I - z‖ = σ := by
      rw [show (ω : ℂ) * I - z = -(σ : ℂ) by dsimp [z]; ring, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hσ_pos.le]
    rw [hsub]
    calc σ * ‖LinearPMap.resolvent A z‖ ≤ σ * ((4 / 3) * K) := by gcongr
      _ = 1 / 3 := by dsimp [σ]; field_simp
      _ < 1 := by norm_num
  have hiω_mem : (ω : ℂ) * I ∈ A.continuousResolventSet :=
    TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one hz_mem hdist
  refine ⟨hiω_mem, ContinuousLinearMap.opNorm_le_bound _ hK.le fun y ↦ ?_⟩
  let x : A.domain :=
    ⟨LinearPMap.resolvent A ((ω : ℂ) * I) y, LinearPMap.resolvent_mem_domain hiω_mem y⟩
  have h1 := hlb x
  have h2 : ((ω : ℂ) * I) • (x : X) - A x = y := LinearPMap.smul_sub_apply_resolvent hiω_mem y
  rw [h2] at h1
  exact h1

/-- Quantitative resolvent bound at `iω` from a single-time domain decay estimate
`‖S(T) x‖ ≤ η ‖A x‖`: whenever `η * |ω| ≤ 1 / 2`, we have `iω ∈ ρ(A)` and
`‖R(iω, A)‖ ≤ 2 * (η + M * T)`. -/
theorem mem_resolventSet_and_norm_resolvent_imag_le_of_decay
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {M : ℝ}
    (hb : S.HasGrowthBound 0 M) {T η : ℝ} (hT : 0 ≤ T) (hη : 0 < η)
    (hdec : ∀ x : S.generator.domain, ‖S.realOperator T (x : X)‖ ≤ η * ‖S.generator x‖)
    {ω : ℝ} (hω : η * |ω| ≤ 1 / 2) :
    (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet ∧
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ 2 * (η + M * T) := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  refine mem_resolventSet_and_norm_resolvent_le_of_imag_lower_bound hS hb ω (by positivity)
    fun x ↦ ?_
  set y : X := ((ω : ℂ) * I) • (x : X) - S.complexGenerator hS x
  have hftc := exp_neg_smul_realOperator_sub_eq_integral S hS ((ω : ℂ) * I) hT x
  have hexp_norm : ∀ t : ℝ, ‖Complex.exp (-(((ω : ℂ) * I) * (t : ℂ)))‖ = 1 := fun t ↦ by
    rw [Complex.norm_exp]; simp
  have hint_bound : ‖∫ t in (0 : ℝ)..T,
      Complex.exp (-(((ω : ℂ) * I) * (t : ℂ))) •
        S.realOperator t (S.complexGenerator hS x - ((ω : ℂ) * I) • (x : X))‖ ≤
      M * T * ‖y‖ := by
    have hle : ∀ t ∈ uIoc 0 T,
        ‖Complex.exp (-(((ω : ℂ) * I) * (t : ℂ))) •
          S.realOperator t (S.complexGenerator hS x - ((ω : ℂ) * I) • (x : X))‖ ≤ M * ‖y‖ := by
      intro t ht
      rw [uIoc_of_le hT] at ht
      rw [norm_smul, hexp_norm t, one_mul,
        show S.complexGenerator hS x - ((ω : ℂ) * I) • (x : X) = -y by simp [y],
        map_neg, norm_neg]
      exact ((S.realOperator t).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (by simpa using hb.bound t ht.1.le) (norm_nonneg y))
    simpa [abs_of_nonneg hT, mul_assoc, mul_left_comm, mul_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const hle
  have hx_le : ‖(x : X)‖ ≤ ‖S.realOperator T (x : X)‖ + M * T * ‖y‖ := by
    have h1 : (x : X) = Complex.exp (-(((ω : ℂ) * I) * (T : ℂ))) • S.realOperator T (x : X) -
        ∫ t in (0 : ℝ)..T, Complex.exp (-(((ω : ℂ) * I) * (t : ℂ))) •
          S.realOperator t (S.complexGenerator hS x - ((ω : ℂ) * I) • (x : X)) := by
      rw [← hftc]; abel
    have h2 : ‖(x : X)‖ ≤ ‖Complex.exp (-(((ω : ℂ) * I) * (T : ℂ))) • S.realOperator T (x : X)‖ +
        ‖∫ t in (0 : ℝ)..T, Complex.exp (-(((ω : ℂ) * I) * (t : ℂ))) •
          S.realOperator t (S.complexGenerator hS x - ((ω : ℂ) * I) • (x : X))‖ := by
      conv_lhs => rw [h1]
      exact norm_sub_le _ _
    rw [norm_smul, hexp_norm T, one_mul] at h2
    linarith
  have hx_dom : (x : X) ∈ S.generator.domain := by
    rw [S.generator_domain]
    have hx' : (x : X) ∈ S.complexDomain hS := by
      rw [← S.complexGenerator_domain hS]; exact x.property
    exact (S.mem_complexDomain_iff hS _).mp hx'
  have hx_gen : ‖S.generator ⟨(x : X), hx_dom⟩‖ ≤ |ω| * ‖(x : X)‖ + ‖y‖ := by
    have heq : S.generator ⟨(x : X), hx_dom⟩ = ((ω : ℂ) * I) • (x : X) - y := by
      simp [y, S.complexGenerator_apply hS]
    rw [heq]
    exact (norm_sub_le _ _).trans <| by
      rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hST : ‖S.realOperator T (x : X)‖ ≤ η * (|ω| * ‖(x : X)‖ + ‖y‖) :=
    (hdec ⟨(x : X), hx_dom⟩).trans (mul_le_mul_of_nonneg_left hx_gen hη.le)
  have hmul : η * |ω| * ‖(x : X)‖ ≤ (1 / 2) * ‖(x : X)‖ :=
    mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  linarith

/-- Forward direction of the Borichev–Tomilov theorem: polynomial stability of order `α > 0`
implies `iℝ ⊆ ρ(A)` and a polynomial resolvent bound `‖R(iω, A)‖ ≤ K (1 + |ω|)^{1/α}`. -/
theorem IsPolynomiallyStableOfOrder.resolvent_poly_imag {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {α : ℝ} (h : S.IsPolynomiallyStableOfOrder α) :
    (∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet) ∧
      ∃ K : ℝ, ∀ ω : ℝ,
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤
          K * (1 + |ω|) ^ (1 / α) := by
  rcases h with ⟨⟨M, hb⟩, hα, C, hC⟩
  set C₁ : ℝ := max C 1
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le (le_max_right C 1)
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  have hpoint : ∀ ω : ℝ,
      (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet ∧
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤
          (2 * (1 + M * (2 * C₁) ^ (1 / α))) * (1 + |ω|) ^ (1 / α) := by
    intro ω
    set T : ℝ := (2 * C₁ * (1 + |ω|)) ^ (1 / α)
    have hT_nonneg : 0 ≤ T := Real.rpow_nonneg (by positivity) _
    set η : ℝ := C₁ * (1 + T) ^ (-α)
    have hη_pos : 0 < η := by positivity
    have hdec : ∀ x : S.generator.domain, ‖S.realOperator T (x : X)‖ ≤ η * ‖S.generator x‖ :=
      fun x ↦ (hC T hT_nonneg x).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg (by linarith) _))
        (norm_nonneg _)
    have hTα : T ^ α = 2 * C₁ * (1 + |ω|) := by
      dsimp [T]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    have hinv : (1 + T) ^ (-α) ≤ (2 * C₁ * (1 + |ω|))⁻¹ := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_anti₀ (by positivity) (hTα ▸ Real.rpow_le_rpow hT_nonneg (by linarith) hα.le)
    have hηω : η * |ω| ≤ 1 / 2 := by
      have h1 : η * |ω| ≤ C₁ * (2 * C₁ * (1 + |ω|))⁻¹ * (1 + |ω|) := by
        dsimp only [η]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hC₁_pos.le)
          (abs_nonneg ω)).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have h1ω : 1 + |ω| ≠ 0 := by positivity
      exact h1.trans_eq (by field_simp [hC₁_pos.ne', h1ω])
    obtain ⟨hmem, hnorm⟩ :=
      mem_resolventSet_and_norm_resolvent_imag_le_of_decay hS hb hT_nonneg hη_pos hdec hηω
    refine ⟨hmem, hnorm.trans ?_⟩
    have hη_le : η ≤ 1 := by
      have h1 : (1 + T) ^ (-α) ≤ (2 * C₁)⁻¹ :=
        hinv.trans (inv_anti₀ (by positivity) (by nlinarith [abs_nonneg ω]))
      calc η = C₁ * (1 + T) ^ (-α) := rfl
        _ ≤ C₁ * (2 * C₁)⁻¹ := mul_le_mul_of_nonneg_left h1 hC₁_pos.le
        _ = 1 / 2 := by field_simp [hC₁_pos.ne']
        _ ≤ 1 := by norm_num
    have h1ω_ge : 1 ≤ (1 + |ω|) ^ (1 / α) :=
      Real.one_le_rpow (by linarith [abs_nonneg ω]) (by positivity)
    have hT_eq : T = (2 * C₁) ^ (1 / α) * (1 + |ω|) ^ (1 / α) :=
      Real.mul_rpow (by positivity) (by positivity)
    rw [hT_eq]
    nlinarith [hη_le, h1ω_ge, hM_pos]
  exact ⟨fun ω ↦ (hpoint ω).1, 2 * (1 + M * (2 * C₁) ^ (1 / α)), fun ω ↦ (hpoint ω).2⟩

/-- Shared step for logarithmic decay: if `‖S(t) x‖ ≤ C₁ (log (2 + t))^{-α} ‖A x‖` holds at
`T = exp ((2 C₁ (1 + |ω|))^{1/α})`, then `iω ∈ ρ(A)` and `‖R(iω, A)‖ ≤ 2 (1 + M T)`. -/
private lemma resolvent_imag_le_of_log_decay_at {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M α C₁ : ℝ} (hb : S.HasGrowthBound 0 M) (hα : 0 < α)
    (hC₁ : 0 < C₁) (ω : ℝ)
    (hdec : ∀ x : S.generator.domain,
      ‖S.realOperator (Real.exp ((2 * C₁ * (1 + |ω|)) ^ (1 / α))) (x : X)‖ ≤
        C₁ * (Real.log (2 + Real.exp ((2 * C₁ * (1 + |ω|)) ^ (1 / α)))) ^ (-α) *
          ‖S.generator x‖) :
    (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet ∧
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤
        2 * (1 + M * Real.exp ((2 * C₁ * (1 + |ω|)) ^ (1 / α))) := by
  set u : ℝ := (2 * C₁ * (1 + |ω|)) ^ (1 / α)
  have hu_pos : 0 < u := by positivity
  set T : ℝ := Real.exp u
  have hlog_gt : u < Real.log (2 + T) := by
    calc u = Real.log (Real.exp u) := (Real.log_exp u).symm
      _ < Real.log (2 + T) := Real.log_lt_log (Real.exp_pos u) (by dsimp [T]; linarith)
  have hlog_pos : 0 < Real.log (2 + T) := hu_pos.trans hlog_gt
  set η : ℝ := C₁ * (Real.log (2 + T)) ^ (-α)
  have huα : u ^ α = 2 * C₁ * (1 + |ω|) := by
    dsimp [u]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
  have hlog_inv : (Real.log (2 + T)) ^ (-α) ≤ (2 * C₁ * (1 + |ω|))⁻¹ := by
    rw [Real.rpow_neg hlog_pos.le]
    exact inv_anti₀ (by positivity) (huα ▸ Real.rpow_le_rpow hu_pos.le hlog_gt.le hα.le)
  have hηω : η * |ω| ≤ 1 / 2 := by
    have h1 : η * |ω| ≤ C₁ * (2 * C₁ * (1 + |ω|))⁻¹ * (1 + |ω|) := by
      dsimp only [η]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_inv hC₁.le)
        (abs_nonneg ω)).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have h1ω : 1 + |ω| ≠ 0 := by positivity
    exact h1.trans_eq (by field_simp [hC₁.ne', h1ω])
  have hη_le : η ≤ 1 := by
    have h1 : (Real.log (2 + T)) ^ (-α) ≤ (2 * C₁)⁻¹ :=
      hlog_inv.trans (inv_anti₀ (by positivity) (by nlinarith [abs_nonneg ω]))
    calc η = C₁ * (Real.log (2 + T)) ^ (-α) := rfl
      _ ≤ C₁ * (2 * C₁)⁻¹ := mul_le_mul_of_nonneg_left h1 hC₁.le
      _ = 1 / 2 := by field_simp [hC₁.ne']
      _ ≤ 1 := by norm_num
  obtain ⟨hmem, hnorm⟩ := mem_resolventSet_and_norm_resolvent_imag_le_of_decay hS hb
    (Real.exp_pos u).le (by positivity) hdec hηω
  exact ⟨hmem, hnorm.trans (by linarith)⟩

/-- Forward direction of the Batty–Duyckaerts theorem: logarithmic stability of order `α > 0`
implies `iℝ ⊆ ρ(A)` and `‖R(iω, A)‖ ≤ C * exp (c * |ω|^{1/α})`. -/
theorem IsLogarithmicallyStableOfOrder.resolvent_exp_imag {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {α : ℝ} (h : S.IsLogarithmicallyStableOfOrder α) :
    (∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet) ∧
      ∃ C > 0, ∃ c > 0, ∀ ω : ℝ,
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤
          C * Real.exp (c * |ω| ^ (1 / α)) := by
  rcases h with ⟨⟨M, hb⟩, hα, C₀, hC₀⟩
  set C₁ : ℝ := max C₀ 1
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le (le_max_right C₀ 1)
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  set c : ℝ := (4 * C₁) ^ (1 / α)
  have hpoint : ∀ ω : ℝ,
      (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet ∧
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤
          (2 * (1 + M * Real.exp c)) * Real.exp (c * |ω| ^ (1 / α)) := by
    intro ω
    have hlog_nn : 0 ≤ (Real.log (2 + Real.exp ((2 * C₁ * (1 + |ω|)) ^ (1 / α)))) ^ (-α) :=
      Real.rpow_nonneg
        (Real.log_nonneg (by linarith [Real.exp_pos ((2 * C₁ * (1 + |ω|)) ^ (1 / α))])) _
    obtain ⟨hmem, hnorm⟩ := resolvent_imag_le_of_log_decay_at hS hb hα hC₁_pos ω fun x ↦
      (hC₀ _ (Real.exp_pos _).le x).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hlog_nn) (norm_nonneg _)
    refine ⟨hmem, hnorm.trans ?_⟩
    have hu_le : (2 * C₁ * (1 + |ω|)) ^ (1 / α) ≤ c + c * |ω| ^ (1 / α) := by
      have hmax : 1 + |ω| ≤ 2 * max 1 |ω| := by
        rcases le_total 1 |ω| with h1 | h1
        · rw [max_eq_right h1]; linarith
        · rw [max_eq_left h1]; linarith
      calc (2 * C₁ * (1 + |ω|)) ^ (1 / α)
          ≤ (4 * C₁ * max 1 |ω|) ^ (1 / α) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
        _ = c * (max 1 |ω|) ^ (1 / α) :=
            Real.mul_rpow (by positivity) (le_trans zero_le_one (le_max_left 1 |ω|))
        _ ≤ c * (1 + |ω| ^ (1 / α)) := by
            gcongr
            rcases le_total 1 |ω| with h1 | h1
            · rw [max_eq_right h1]; linarith
            · rw [max_eq_left h1, Real.one_rpow]
              linarith [Real.rpow_nonneg (abs_nonneg ω) (1 / α)]
        _ = c + c * |ω| ^ (1 / α) := by ring
    have hT_le : Real.exp ((2 * C₁ * (1 + |ω|)) ^ (1 / α)) ≤
        Real.exp c * Real.exp (c * |ω| ^ (1 / α)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hu_le
    have hexp_ge : 1 ≤ Real.exp (c * |ω| ^ (1 / α)) := Real.one_le_exp (by positivity)
    nlinarith [hT_le, hexp_ge, hM_pos]
  exact ⟨fun ω ↦ (hpoint ω).1, 2 * (1 + M * Real.exp c), by positivity, c, by positivity,
    fun ω ↦ (hpoint ω).2⟩

/-- **Sharp optimality negation for logarithmic decay**: if `S` is uniformly bounded with
`0 ∈ ρ(A)` and there exists an unbounded sequence `ω_n` along `iℝ` with
`‖R(iω_n, A)‖ ≥ C exp(c |ω_n|^{1/α})` (`C, c, α > 0`), then `(log (2 + t))^α ‖S(t) R(0, A)‖`
does NOT tend to `0` as `t → ∞`. -/
theorem not_tendsto_log_pow_mul_norm_resolvent_zero_of_exp_lower_bound
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {M α C c : ℝ}
    (hb : S.HasGrowthBound 0 M) (hα : 0 < α) (hC : 0 < C) (hc : 0 < c)
    (h0 : (0 : ℂ) ∈ (S.complexGenerator hS).continuousResolventSet)
    {ω : ℕ → ℝ} (hω_top : Tendsto (fun n ↦ |ω n|) atTop atTop)
    (hlb : ∀ n, C * Real.exp (c * |ω n| ^ (1 / α)) ≤
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω n : ℂ) * I)‖) :
    ¬ Tendsto (fun t : ℝ ↦
        (Real.log (2 + t)) ^ α *
          ‖S.realOperator t ∘L
            (LinearPMap.resolvent (S.complexGenerator hS) 0).restrictScalars ℝ‖)
      atTop (𝓝 0) := by
  intro htend
  have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
  set ε : ℝ := (c / 4) ^ α / 4
  have hε_pos : 0 < ε := by positivity
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε_pos
  have hT₀_dec : ∀ t : ℝ, max T₀ 0 ≤ t → ∀ x : S.generator.domain,
      ‖S.realOperator t (x : X)‖ ≤ (ε * (Real.log (2 + t)) ^ (-α)) * ‖S.generator x‖ := by
    intro t ht
    have hlog_pos : 0 < Real.log (2 + t) := Real.log_pos (by linarith [le_max_right T₀ 0])
    have hlt : (Real.log (2 + t)) ^ α *
        ‖S.realOperator t ∘L
          (LinearPMap.resolvent (S.complexGenerator hS) 0).restrictScalars ℝ‖ ≤ ε := by
      have h1 := hT₀ t (le_trans (le_max_left T₀ 0) ht)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1.le
    have hbound : ‖S.realOperator t ∘L
        (LinearPMap.resolvent (S.complexGenerator hS) 0).restrictScalars ℝ‖ ≤
        ε * (Real.log (2 + t)) ^ (-α) := by
      calc _ = ((Real.log (2 + t)) ^ α *
              ‖S.realOperator t ∘L
                (LinearPMap.resolvent (S.complexGenerator hS) 0).restrictScalars ℝ‖) *
              (Real.log (2 + t)) ^ (-α) := by
            rw [mul_right_comm, ← Real.rpow_add hlog_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ ε * (Real.log (2 + t)) ^ (-α) := by gcongr
    exact (forall_domain_norm_le_iff_norm_comp_resolvent_zero hS h0 (by positivity)).mpr hbound
  have hpow_top : Tendsto (fun n ↦ |ω n| ^ (1 / α)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hα)).comp hω_top
  have hev1 : ∀ᶠ n in atTop, 1 ≤ |ω n| := hω_top.eventually (eventually_ge_atTop 1)
  have hev2 : ∀ᶠ n in atTop, max T₀ 0 ≤ Real.exp ((2 * ε * (1 + |ω n|)) ^ (1 / α)) :=
    (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (one_div_pos.mpr hα)).comp
      ((tendsto_atTop_add_const_left atTop 1 hω_top).const_mul_atTop (by positivity)))).eventually
      (eventually_ge_atTop _)
  have hev3 : ∀ᶠ n in atTop, (2 + 2 * M) / C < Real.exp ((c / 2) * |ω n| ^ (1 / α)) :=
    (Real.tendsto_exp_atTop.comp (hpow_top.const_mul_atTop (by positivity))).eventually
      (eventually_gt_atTop _)
  obtain ⟨n, h1, h2, h3⟩ := (hev1.and (hev2.and hev3)).exists
  have hupper := (resolvent_imag_le_of_log_decay_at hS hb hα hε_pos (ω n) (hT₀_dec _ h2)).2
  have hu_le : (2 * ε * (1 + |ω n|)) ^ (1 / α) ≤ (c / 2) * |ω n| ^ (1 / α) := by
    have h4ε : 4 * ε = (c / 4) ^ α := by dsimp [ε]; ring
    calc (2 * ε * (1 + |ω n|)) ^ (1 / α)
        ≤ (4 * ε * |ω n|) ^ (1 / α) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      _ = (4 * ε) ^ (1 / α) * |ω n| ^ (1 / α) := Real.mul_rpow (by positivity) (abs_nonneg _)
      _ = (c / 4) * |ω n| ^ (1 / α) := by
          rw [h4ε, ← Real.rpow_mul (by positivity), mul_one_div_cancel hα.ne', Real.rpow_one]
      _ ≤ (c / 2) * |ω n| ^ (1 / α) := by gcongr; linarith
  have hT_le : Real.exp ((2 * ε * (1 + |ω n|)) ^ (1 / α)) ≤
      Real.exp ((c / 2) * |ω n| ^ (1 / α)) := Real.exp_le_exp.mpr hu_le
  have hexp_ge1 : 1 ≤ Real.exp ((c / 2) * |ω n| ^ (1 / α)) := Real.one_le_exp (by positivity)
  have hstrict : (2 + 2 * M) * Real.exp ((c / 2) * |ω n| ^ (1 / α)) <
      C * Real.exp (c * |ω n| ^ (1 / α)) := by
    have hmul := mul_lt_mul_of_pos_left h3 hC
    rw [mul_div_cancel₀ _ hC.ne'] at hmul
    calc (2 + 2 * M) * Real.exp ((c / 2) * |ω n| ^ (1 / α))
        < (C * Real.exp ((c / 2) * |ω n| ^ (1 / α))) * Real.exp ((c / 2) * |ω n| ^ (1 / α)) := by
          gcongr
      _ = C * Real.exp (c * |ω n| ^ (1 / α)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  nlinarith [hlb n, hupper, hT_le, hexp_ge1, hstrict, hM_pos]

/-- Under an exponential resolvent lower bound `‖R(iω_n, A)‖ ≥ C exp(c |ω_n|^{1/α})`, the
semigroup cannot be logarithmically stable of any strictly higher order `β > α`. -/
theorem not_isLogarithmicallyStableOfOrder_of_exp_lower_bound
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {α β C c : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hC : 0 < C) (hc : 0 < c)
    {ω : ℕ → ℝ} (hω_top : Tendsto (fun n ↦ |ω n|) atTop atTop)
    (hlb : ∀ n, C * Real.exp (c * |ω n| ^ (1 / α)) ≤
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω n : ℂ) * I)‖) :
    ¬ S.IsLogarithmicallyStableOfOrder β := by
  intro hstab
  obtain ⟨_, K, hK, c', hc', hup⟩ := hstab.resolvent_exp_imag hS
  have hβ_pos : 0 < β := hα.trans hαβ
  have hdiff : 0 < 1 / α - 1 / β := sub_pos.mpr (one_div_lt_one_div_of_lt hα hαβ)
  have hratio_top : Tendsto (fun n ↦ c * |ω n| ^ (1 / α) - c' * |ω n| ^ (1 / β)) atTop atTop := by
    have h1 : Tendsto (fun n ↦ |ω n| ^ (1 / β) * (c * |ω n| ^ (1 / α - 1 / β) - c'))
        atTop atTop :=
      Tendsto.atTop_mul_atTop₀ ((tendsto_rpow_atTop (one_div_pos.mpr hβ_pos)).comp hω_top)
        (tendsto_atTop_add_const_right atTop (-c')
          (((tendsto_rpow_atTop hdiff).comp hω_top).const_mul_atTop hc))
    refine h1.congr' ?_
    filter_upwards [hω_top.eventually (eventually_gt_atTop 0)] with n hn
    rw [mul_sub, mul_left_comm, ← Real.rpow_add hn, add_sub_cancel]; ring
  obtain ⟨n, hn⟩ := (hratio_top.eventually (eventually_gt_atTop (Real.log (K / C)))).exists
  have hexp : K / C < Real.exp (c * |ω n| ^ (1 / α) - c' * |ω n| ^ (1 / β)) := by
    rw [← Real.exp_log (div_pos hK hC)]; exact Real.exp_lt_exp.mpr hn
  rw [Real.exp_sub, div_lt_div_iff₀ hC (Real.exp_pos _)] at hexp
  linarith [hlb n, hup (ω n)]

/-- Under an exponential resolvent lower bound `‖R(iω_n, A)‖ ≥ C exp(c |ω_n|^{1/α})`, the
semigroup cannot be polynomially stable of any order `γ`. -/
theorem not_isPolynomiallyStableOfOrder_of_exp_lower_bound
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {α γ C c : ℝ}
    (hα : 0 < α) (hC : 0 < C) (hc : 0 < c)
    {ω : ℕ → ℝ} (hω_top : Tendsto (fun n ↦ |ω n|) atTop atTop)
    (hlb : ∀ n, C * Real.exp (c * |ω n| ^ (1 / α)) ≤
      ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω n : ℂ) * I)‖) :
    ¬ S.IsPolynomiallyStableOfOrder γ := fun hpoly ↦
  not_isLogarithmicallyStableOfOrder_of_exp_lower_bound hS hα (lt_add_one α) hC hc hω_top hlb
    (hpoly.isLogarithmicallyStableOfOrder (by linarith))

end ResolventLowerBound

/-! ### Section 3: Arendt–Batty–Lyubich–Vũ and Batty–Duyckaerts theorems -/

section ABLVAndBattyDuyckaerts

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Arendt–Batty–Lyubich–Vũ strong stability criterion** (complex Banach spaces):
if `S` is a uniformly bounded complex-linear `C₀`-semigroup with `iℝ ⊆ ρ(A)`, then `S` is
strongly stable (`S(t) x → 0` as `t → ∞` for every `x ∈ X`). -/
theorem isStronglyStable_of_imag_subset_resolventSet {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M)
    (h_imag : ∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet) :
    S.IsStronglyStable := by
  let A := S.complexGenerator hS
  have h0 : (0 : ℂ) ∈ A.continuousResolventSet := by simpa using h_imag 0
  refine isStronglyStable_of_tendsto_domain hb fun x ↦ ?_
  have hx_mem : (x : X) ∈ A.domain := by
    simpa [A, S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, S.generator_domain]
      using x.property
  set y : X := -S.generator x
  have hxy : LinearPMap.resolvent A 0 y = (x : X) := by
    simpa [A, y, S.complexGenerator_apply hS] using
      LinearPMap.resolvent_smul_sub_apply h0 ⟨(x : X), hx_mem⟩
  rw [← hxy, Metric.tendsto_atTop]
  intro ε hε
  by_cases hy : y = 0
  · refine ⟨0, fun t _ ↦ ?_⟩; simpa [hy, dist_zero_right] using hε
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set R : ℝ := max 1 (8 * M ^ 2 * ‖y‖ / ε)
  have hR : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  have hcont : Continuous (fun ω : ℝ ↦ ‖LinearPMap.resolvent A ((ω : ℂ) * I)‖) :=
    continuous_norm.comp <| continuous_iff_continuousAt.mpr fun ω ↦
      ContinuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) * I)
        (LinearPMap.analyticOnNhd_resolvent A _ (h_imag ω)).continuousAt
        ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * I).continuousAt)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
    hcont.continuousOn
  set M_R : ℝ := max 1 M₀
  have hMR : 1 ≤ M_R := le_max_left _ _
  have hbound : ∀ ω ∈ Icc (-R) R, ‖LinearPMap.resolvent A ((ω : ℂ) * I)‖ ≤ M_R := fun ω hω ↦ by
    have := hM₀ ω hω
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_right 1 M₀)
  set δ : ℝ := 1 / (2 * M_R)
  have hδ_pos : 0 < δ := by positivity
  have htail : Tendsto (fun T : ℝ ↦
      (2 * M_R / (R ^ 2 * T ^ 2) + 2 * R * M_R * Real.exp (-δ * T) / δ) * ‖y‖) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun T : ℝ ↦ 2 * M_R / (R ^ 2 * T ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun T : ℝ ↦ R ^ 2 * T ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)
      simpa using tendsto_const_nhds.div_atTop hsq
    have ht2 : Tendsto (fun T : ℝ ↦ 2 * R * M_R * Real.exp (-δ * T) / δ) atTop (𝓝 0) := by
      have hexp : Tendsto (fun T : ℝ ↦ Real.exp (-δ * T)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ_pos)
      simpa using (hexp.const_mul (2 * R * M_R)).div_const δ
    simpa using (ht1.add ht2).mul_const ‖y‖
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) (half_pos hε)
  refine ⟨max T₀ 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right T₀ 1) hT)
  have hcontour := norm_realOperator_resolvent_zero_le_contour hS hb h_imag hR hMR hbound hT_pos y
  have hfirst : 4 * M ^ 2 / R * ‖y‖ ≤ ε / 2 := by
    have hMne : M ≠ 0 := (zero_lt_one.trans_le hb.one_le).ne'
    have hR_ge : 8 * M ^ 2 * ‖y‖ / ε ≤ R := le_max_right _ _
    calc 4 * M ^ 2 / R * ‖y‖ = (4 * M ^ 2 * ‖y‖) / R := by ring
      _ ≤ (4 * M ^ 2 * ‖y‖) / (8 * M ^ 2 * ‖y‖ / ε) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hR_ge
      _ = ε / 2 := by field_simp [hMne, hy_pos.ne', hε.ne']; ring
  have hsecond :
      (2 * M_R / (R ^ 2 * T ^ 2) + 2 * R * M_R * Real.exp (-δ * T) / δ) * ‖y‖ < ε / 2 := by
    have h1 := hT₀ T (le_trans (le_max_left T₀ 1) hT)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    exact h1
  rw [dist_zero_right]
  have hcontour' :
      ‖S.realOperator T (A.resolvent 0 y)‖ ≤
        4 * M ^ 2 / R * ‖y‖ +
          (2 * M_R / (R ^ 2 * T ^ 2) + 2 * R * M_R * Real.exp (-δ * T) / δ) * ‖y‖ := by
    simpa only [A, δ, add_mul, add_assoc] using hcontour
  linarith

private lemma contour_exp_tail_le {r m t : ℝ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (htm : 8 * m * (Real.log r + Real.log m + 1) ≤ t) :
    2 * r * m * Real.exp (-(1 / (2 * m)) * t) / (1 / (2 * m)) ≤ 1 / r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hexp_arg : -(1 / (2 * m)) * t ≤ -(4 * Real.log r + 4 * Real.log m + 4) := by
    have h1 : 4 * (Real.log r + Real.log m + 1) ≤ (1 / (2 * m)) * t := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
    linarith
  have hexp4r : Real.exp (-(4 * Real.log r)) = (r ^ (4 : ℕ))⁻¹ := by
    rw [Real.exp_neg, show (4 : ℝ) * Real.log r = ((4 : ℕ) : ℝ) * Real.log r by norm_num,
      Real.exp_natCast_mul, Real.exp_log hr_pos]
  have hexp4m : Real.exp (-(4 * Real.log m)) = (m ^ (4 : ℕ))⁻¹ := by
    rw [Real.exp_neg, show (4 : ℝ) * Real.log m = ((4 : ℕ) : ℝ) * Real.log m by norm_num,
      Real.exp_natCast_mul, Real.exp_log hm_pos]
  have hexp_le : Real.exp (-(1 / (2 * m)) * t) ≤
      (1 / 4) * (r ^ (4 : ℕ))⁻¹ * (m ^ (4 : ℕ))⁻¹ := by
    have he4 : Real.exp (-4) ≤ 1 / 4 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (4 : ℝ)])
    calc Real.exp (-(1 / (2 * m)) * t)
        ≤ Real.exp (-(4 * Real.log r + 4 * Real.log m + 4)) := Real.exp_le_exp.mpr hexp_arg
      _ = Real.exp (-4) * Real.exp (-(4 * Real.log r)) * Real.exp (-(4 * Real.log m)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = Real.exp (-4) * (r ^ (4 : ℕ))⁻¹ * (m ^ (4 : ℕ))⁻¹ := by rw [hexp4r, hexp4m]
      _ ≤ (1 / 4) * (r ^ (4 : ℕ))⁻¹ * (m ^ (4 : ℕ))⁻¹ := by gcongr
  have hrew : 2 * r * m * Real.exp (-(1 / (2 * m)) * t) / (1 / (2 * m)) =
      4 * r * m ^ 2 * Real.exp (-(1 / (2 * m)) * t) := by
    field_simp [hm_pos.ne']; ring
  rw [hrew]
  calc 4 * r * m ^ 2 * Real.exp (-(1 / (2 * m)) * t)
      ≤ 4 * r * m ^ 2 * ((1 / 4) * (r ^ 4)⁻¹ * (m ^ 4)⁻¹) := by gcongr
    _ = 1 / (r ^ 3 * m ^ 2) := by field_simp [hr_pos.ne', hm_pos.ne']
    _ ≤ 1 / r := by
        refine one_div_le_one_div_of_le hr_pos ?_
        have hr3 : r ≤ r ^ 3 := le_self_pow₀ hr (by decide)
        have hm2 : 1 ≤ m ^ 2 := one_le_pow₀ hm
        nlinarith

/-- Backward direction of the Batty–Duyckaerts theorem (on any complex Banach space):
if `S` is uniformly bounded, `iℝ ⊆ ρ(A)`, and `‖R(iω, A)‖ ≤ C exp(c |ω|^{1/α})` (`α, C, c > 0`),
then `S` is logarithmically stable of order `α`. -/
theorem isLogarithmicallyStableOfOrder_of_resolvent_exp_imag {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M α C c : ℝ} (hb : S.HasGrowthBound 0 M) (hα : 0 < α)
    (hC : 0 < C) (hc : 0 < c)
    (h_imag : ∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet)
    (hup : ∀ ω : ℝ, ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤
      C * Real.exp (c * |ω| ^ (1 / α))) :
    S.IsLogarithmicallyStableOfOrder α := by
  let A := S.complexGenerator hS
  have h0 : (0 : ℂ) ∈ A.continuousResolventSet := by simpa using h_imag 0
  rw [isLogarithmicallyStableOfOrder_iff_resolvent_zero hS h0 α]
  refine ⟨⟨M, hb⟩, hα, ?_⟩
  set C₁ : ℝ := max C 1
  have hC₁ : 1 ≤ C₁ := le_max_right C 1
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁
  set k : ℝ := 2 * (Real.log C₁ + c) + α + 12
  have hk_pos : 0 < k := by linarith [Real.log_nonneg hC₁]
  set T₀ : ℝ := Real.exp k
  set K_small : ℝ := M * ‖LinearPMap.resolvent A 0‖ * (Real.log (2 + T₀)) ^ α
  set K_large : ℝ := (4 * M ^ 2 + 2) * k ^ α
  refine ⟨max K_small K_large, fun t ht ↦ ?_⟩
  have hlog_pos : 0 < Real.log (2 + t) := Real.log_pos (by linarith)
  rcases le_or_gt t T₀ with hle | hgt
  · have hlog_le : Real.log (2 + t) ≤ Real.log (2 + T₀) :=
      Real.log_le_log (by linarith) (by linarith)
    have hpow : 1 ≤ (Real.log (2 + T₀)) ^ α * (Real.log (2 + t)) ^ (-α) := by
      have h1 : (Real.log (2 + t)) ^ α ≤ (Real.log (2 + T₀)) ^ α :=
        Real.rpow_le_rpow hlog_pos.le hlog_le hα.le
      calc 1 = (Real.log (2 + t)) ^ α * (Real.log (2 + t)) ^ (-α) := by
            rw [← Real.rpow_add hlog_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ (Real.log (2 + T₀)) ^ α * (Real.log (2 + t)) ^ (-α) := by gcongr
    have hnorm : ‖S.realOperator t ∘L (LinearPMap.resolvent A 0).restrictScalars ℝ‖ ≤
        M * ‖LinearPMap.resolvent A 0‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
        rw [ContinuousLinearMap.norm_restrictScalars]
        exact mul_le_mul_of_nonneg_right (by simpa using hb.bound t ht) (norm_nonneg _)
    calc ‖S.realOperator t ∘L (LinearPMap.resolvent A 0).restrictScalars ℝ‖
        ≤ M * ‖LinearPMap.resolvent A 0‖ * 1 := by linarith
      _ ≤ M * ‖LinearPMap.resolvent A 0‖ *
            ((Real.log (2 + T₀)) ^ α * (Real.log (2 + t)) ^ (-α)) := by
          have : 0 ≤ M * ‖LinearPMap.resolvent A 0‖ := by positivity [hb.one_le]
          gcongr
      _ = K_small * (Real.log (2 + t)) ^ (-α) := by dsimp [K_small]; ring
      _ ≤ max K_small K_large * (Real.log (2 + t)) ^ (-α) := by gcongr; exact le_max_left _ _
  · have ht_pos : 0 < t := (Real.exp_pos k).trans hgt
    have hlog_ge_k : k ≤ Real.log (2 + t) := by
      calc k = Real.log (Real.exp k) := (Real.log_exp k).symm
        _ ≤ Real.log (2 + t) := Real.log_le_log (Real.exp_pos k) (by dsimp [T₀] at hgt; linarith)
    set R : ℝ := (Real.log (2 + t) / k) ^ α
    have hR : 1 ≤ R := Real.one_le_rpow ((one_le_div hk_pos).mpr hlog_ge_k) hα.le
    have hR_pos : 0 < R := zero_lt_one.trans_le hR
    have hR_inv : R ^ (1 / α) = Real.log (2 + t) / k := by
      dsimp [R]; rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hα.ne', Real.rpow_one]
    set M_R : ℝ := C₁ * Real.exp (c * R ^ (1 / α))
    have hMR : 1 ≤ M_R := one_le_mul_of_one_le_of_one_le hC₁ (Real.one_le_exp (by positivity))
    have hMR_pos : 0 < M_R := zero_lt_one.trans_le hMR
    have hbound : ∀ ω ∈ Icc (-R) R, ‖LinearPMap.resolvent A ((ω : ℂ) * I)‖ ≤ M_R := fun ω hω ↦
      (hup ω).trans <| mul_le_mul (le_max_left C 1)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg ω) (abs_le.mpr hω) (by positivity)) hc.le))
        (Real.exp_pos _).le hC₁_pos.le
    have hlogR_le : Real.log R ≤ α * R ^ (1 / α) := by
      have h1 : Real.log (R ^ (1 / α)) ≤ R ^ (1 / α) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hR_pos _)).trans (by linarith)
      rw [Real.log_rpow hR_pos] at h1
      calc Real.log R = α * (1 / α * Real.log R) := by field_simp
        _ ≤ α * R ^ (1 / α) := by gcongr
    have hlogMR_eq : Real.log M_R = Real.log C₁ + c * R ^ (1 / α) := by
      dsimp [M_R]; rw [Real.log_mul hC₁_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hR_ge1_pow : 1 ≤ R ^ (1 / α) := Real.one_le_rpow hR (by positivity)
    set L : ℝ := Real.log R + Real.log M_R + 1
    have hL_ge1 : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hR, Real.log_nonneg hMR]
    have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
    have ht_ge : 8 * M_R * L ≤ t := by
      have hlog_lhs : Real.log (8 * M_R * L) ≤ Real.log t := by
        have h1 : Real.log (8 * M_R * L) = Real.log 8 + Real.log M_R + Real.log L := by
          rw [Real.log_mul (by positivity) hL_pos.ne', Real.log_mul (by norm_num) hMR_pos.ne']
        have hlog8 : Real.log 8 ≤ 8 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
        have hlogt : Real.log (2 + t) - 1 ≤ Real.log t := by
          have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have ht2 : 2 ≤ t := by
            have hk2 : 2 ≤ k := by dsimp [k]; linarith [Real.log_nonneg hC₁]
            have : Real.exp 2 ≤ t := (Real.exp_le_exp.mpr hk2).trans hgt.le
            linarith [Real.add_one_le_exp (2 : ℝ)]
          have h2t : 2 + t ≤ Real.exp 1 * t := by nlinarith
          have := Real.log_le_log (by linarith) h2t
          rw [Real.log_mul (Real.exp_pos 1).ne' ht_pos.ne', Real.log_exp] at this
          linarith
        have hsum_le : 9 + Real.log R + 2 * Real.log M_R ≤ (k - 1) * R ^ (1 / α) := by
          have hC1_nn : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
          rw [hlogMR_eq]
          have : (2 * (Real.log C₁ + c) + α + 11) * R ^ (1 / α) = (k - 1) * R ^ (1 / α) := by
            dsimp [k]; ring
          rw [← this]
          nlinarith [hlogR_le, hR_ge1_pow, hC1_nn]
        have hkR : k * R ^ (1 / α) = Real.log (2 + t) := by
          rw [hR_inv, mul_div_cancel₀ _ hk_pos.ne']
        have : (k - 1) * R ^ (1 / α) ≤ Real.log (2 + t) - 1 := by nlinarith [hkR, hR_ge1_pow]
        dsimp [L] at hlogL
        linarith
      exact (Real.log_le_log_iff (by positivity) ht_pos).mp hlog_lhs
    have htail1 : 2 * M_R / (R ^ 2 * t ^ 2) ≤ 1 / R := by
      have ht_ge_MR : 8 * M_R ≤ t := by nlinarith [ht_ge, hL_ge1, hMR_pos]
      have hden : 2 * M_R * R ≤ R ^ 2 * t ^ 2 := by
        have h1 : 2 * M_R ≤ t ^ 2 := by nlinarith [ht_ge_MR, hMR]
        have h2 : R ≤ R ^ 2 := by nlinarith [hR]
        nlinarith [h1, h2, hR_pos, hMR_pos]
      rw [div_le_div_iff₀ (by positivity) hR_pos]; linarith
    have htail2' := contour_exp_tail_le hR hMR ht_ge
    have hR_inv_eq : 1 / R = k ^ α * (Real.log (2 + t)) ^ (-α) := by
      have h1 : R * (k ^ α * (Real.log (2 + t)) ^ (-α)) = 1 := by
        dsimp only [R]
        rw [Real.div_rpow hlog_pos.le hk_pos.le, div_mul_eq_mul_div,
          mul_left_comm, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hk_pos α).ne',
          ← Real.rpow_add hlog_pos, add_neg_cancel, Real.rpow_zero]
      exact (eq_one_div_of_mul_eq_one_right h1).symm
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hcont_x := norm_realOperator_resolvent_zero_le_contour hS hb h_imag hR hMR hbound ht_pos x
    have hcomb : 4 * M ^ 2 / R + 2 * M_R / (R ^ 2 * t ^ 2) +
        2 * R * M_R * Real.exp (-(1 / (2 * M_R)) * t) / (1 / (2 * M_R)) ≤
        max K_small K_large * (Real.log (2 + t)) ^ (-α) := by
      calc _ ≤ 4 * M ^ 2 / R + 1 / R + 1 / R := add_le_add (add_le_add le_rfl htail1) htail2'
        _ = (4 * M ^ 2 + 2) * (1 / R) := by ring
        _ = K_large * (Real.log (2 + t)) ^ (-α) := by rw [hR_inv_eq]; dsimp [K_large]; ring
        _ ≤ max K_small K_large * (Real.log (2 + t)) ^ (-α) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlog_pos.le _)
    exact hcont_x.trans (mul_le_mul_of_nonneg_right hcomb (norm_nonneg x))

/-- **Batty–Duyckaerts Theorem** (explicit bound form, on any complex Banach space):
for a uniformly bounded complex-linear `C₀`-semigroup `S` and `α > 0`, `S` is logarithmically
stable of order `α` if and only if `iℝ ⊆ ρ(A)` and there exist `C, c > 0` such that
`‖R(iω, A)‖ ≤ C exp(c |ω|^{1/α})` for all `ω ∈ ℝ`. -/
theorem isLogarithmicallyStableOfOrder_iff_resolvent_exp_imag {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {M α : ℝ} (hb : S.HasGrowthBound 0 M) (hα : 0 < α) :
    S.IsLogarithmicallyStableOfOrder α ↔
      (∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet) ∧
        ∃ C > 0, ∃ c > 0, ∀ ω : ℝ,
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤
            C * Real.exp (c * |ω| ^ (1 / α)) :=
  ⟨fun h ↦ h.resolvent_exp_imag hS,
    fun ⟨h_imag, _, hC, _, hc, hup⟩ ↦
      isLogarithmicallyStableOfOrder_of_resolvent_exp_imag hS hb hα hC hc h_imag hup⟩

/-- **Batty–Duyckaerts Theorem** (`limsup` form, on any complex Banach space):
for a uniformly bounded complex-linear `C₀`-semigroup `S` and `α > 0`, `S` is logarithmically
stable of order `α` if and only if `iℝ ⊆ ρ(A)` and there exists `c > 0` such that
`limsup_{|ω| → ∞} exp(-c |ω|^{1/α}) ‖R(iω, A)‖ < ∞` (valued in `ℝ≥0∞`). -/
theorem isLogarithmicallyStableOfOrder_iff_limsup_exp_resolvent_imag
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) {M α : ℝ}
    (hb : S.HasGrowthBound 0 M) (hα : 0 < α) :
    S.IsLogarithmicallyStableOfOrder α ↔
      (∀ ω : ℝ, (ω : ℂ) * I ∈ (S.complexGenerator hS).continuousResolventSet) ∧
        ∃ c > 0,
          limsup (fun ω : ℝ ↦
            ENNReal.ofReal (Real.exp (-c * |ω| ^ (1 / α)) *
              ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖))
            (cocompact ℝ) < ⊤ := by
  rw [isLogarithmicallyStableOfOrder_iff_resolvent_exp_imag hS hb hα]
  refine and_congr_right fun h_imag ↦ ⟨?_, ?_⟩
  · rintro ⟨C, hC, c, hc, hup⟩
    refine ⟨c, hc, ?_⟩
    have hle : limsup (fun ω : ℝ ↦
        ENNReal.ofReal (Real.exp (-c * |ω| ^ (1 / α)) *
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖))
        (cocompact ℝ) ≤ ENNReal.ofReal C := by
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun ω ↦ ?_)
      apply ENNReal.ofReal_le_ofReal
      calc Real.exp (-c * |ω| ^ (1 / α)) *
              ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖
          ≤ Real.exp (-c * |ω| ^ (1 / α)) * (C * Real.exp (c * |ω| ^ (1 / α))) := by
            gcongr; exact hup ω
        _ = C * (Real.exp (-c * |ω| ^ (1 / α)) * Real.exp (c * |ω| ^ (1 / α))) := by ring
        _ = C := by rw [← Real.exp_add]; simp
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · rintro ⟨c, hc, hlt⟩
    set L := limsup (fun ω : ℝ ↦
      ENNReal.ofReal (Real.exp (-c * |ω| ^ (1 / α)) *
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖))
      (cocompact ℝ)
    have hL_fin : L ≠ ⊤ := hlt.ne
    set B : ℝ := L.toReal + 1
    have hL_lt : L < ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_toReal hL_fin]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (lt_add_one _)
    have hB_ev := eventually_lt_of_limsup_lt hL_lt
    have hev : ∀ᶠ ω in cocompact ℝ,
        Real.exp (-c * |ω| ^ (1 / α)) *
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ B := by
      filter_upwards [hB_ev] with ω hω
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hω.le
    rw [cocompact_eq_atBot_atTop, eventually_sup] at hev
    obtain ⟨a, ha⟩ := eventually_atBot.mp hev.1
    obtain ⟨b, hb'⟩ := eventually_atTop.mp hev.2
    set R : ℝ := max (max (-a) b) 1
    have hcont : Continuous (fun ω : ℝ ↦
        ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖) :=
      continuous_norm.comp <| continuous_iff_continuousAt.mpr fun ω ↦
        ContinuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) * I)
          (LinearPMap.analyticOnNhd_resolvent _ _ (h_imag ω)).continuousAt
          ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * I).continuousAt)
    obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-R) R)
      hcont.continuousOn
    refine ⟨max (max K₀ B) 1, by positivity, c, hc, fun ω ↦ ?_⟩
    by_cases hω : ω ∈ Icc (-R) R
    · have h1 := hK₀ ω hω
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      have hexp1 : 1 ≤ Real.exp (c * |ω| ^ (1 / α)) := Real.one_le_exp (by positivity)
      calc ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖
          ≤ K₀ * 1 := by linarith
        _ ≤ max (max K₀ B) 1 * Real.exp (c * |ω| ^ (1 / α)) :=
            mul_le_mul ((le_max_left K₀ B).trans (le_max_left _ _)) hexp1 zero_le_one
              (by positivity)
    · have hout : ω ≤ a ∨ b ≤ ω := by
        rw [mem_Icc] at hω; push Not at hω
        by_cases h1 : ω < -R
        · left; linarith [le_max_left (-a) b, le_max_left (max (-a) b) 1]
        · right; have := hω (not_lt.mp h1)
          linarith [le_max_right (-a) b, le_max_left (max (-a) b) 1]
      have hBω : Real.exp (-c * |ω| ^ (1 / α)) *
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ ≤ B :=
        hout.elim (ha ω) (hb' ω)
      have hmul := mul_le_mul_of_nonneg_right hBω (Real.exp_pos (c * |ω| ^ (1 / α))).le
      have hcancel : Real.exp (-c * |ω| ^ (1 / α)) *
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ *
          Real.exp (c * |ω| ^ (1 / α)) =
          ‖LinearPMap.resolvent (S.complexGenerator hS) ((ω : ℂ) * I)‖ := by
        rw [mul_right_comm, ← Real.exp_add]; simp
      rw [hcancel] at hmul
      exact hmul.trans <| mul_le_mul_of_nonneg_right
        ((le_max_right K₀ B).trans (le_max_left _ _)) (Real.exp_pos _).le

end ABLVAndBattyDuyckaerts

end StronglyContinuousSemigroup

/-! ### Section 4: Positive and negative `[Nontrivial]` witnesses on `ℂ` -/

section Witnesses

/-- Positive nontrivial witness on `ℂ`: `ofBounded ((-1 : ℝ) • id)` is strongly stable,
polynomially stable of every order `α > 0`, and logarithmically stable of every order `α > 0`. -/
theorem ofBounded_neg_one_id_complex_stabilities {α : ℝ} (hα : 0 < α) :
    let S := StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℂ)
    S.IsStronglyStable ∧ S.IsPolynomiallyStableOfOrder α ∧ S.IsLogarithmicallyStableOfOrder α := by
  let S := StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℂ)
  have hS_eq : S = (StronglyContinuousSemigroup.id ℂ).expShift 1 := by
    refine StronglyContinuousSemigroup.ext fun t ↦ ContinuousLinearMap.ext fun x ↦ ?_
    have h1 : (t : ℝ) • ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℂ) =
        (-(1 * (t : ℝ))) • (1 : ℂ →L[ℝ] ℂ) := by
      rw [ContinuousLinearMap.one_def, smul_smul]; congr 1; ring
    rw [StronglyContinuousSemigroup.ofBounded_apply_apply,
      StronglyContinuousSemigroup.expShift_apply_apply,
      StronglyContinuousSemigroup.id_apply_apply, h1, NormedSpace.exp_real_smul_one,
      ContinuousLinearMap.one_def]
    rfl
  have hexp : S.IsUniformlyExponentiallyStable := by
    rw [StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_growthBound_lt_zero,
      hS_eq, StronglyContinuousSemigroup.growthBound_expShift,
      StronglyContinuousSemigroup.growthBound_id]
    simp
  have hb0 : S.HasGrowthBound 0 1 := by
    rw [hS_eq]
    simpa using ((StronglyContinuousSemigroup.id_hasGrowthBound (X := ℂ)).expShift
      (lambda := 1)).mono_omega (by norm_num : (0 : ℝ) - 1 ≤ 0)
  have hpoly : S.IsPolynomiallyStableOfOrder α := by
    refine ⟨⟨1, hb0⟩, hα, Real.exp 1 * (max α 1) ^ α, fun t ht x ↦ ?_⟩
    have hgen : S.generator x = -(x : ℂ) := by
      have hA := StronglyContinuousSemigroup.ofBounded_generator
        ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℂ)
      have hev := LinearPMap.congr_fun hA x.property Submodule.mem_top
      simpa [S] using hev
    have hSt : ∀ z : ℂ, S.realOperator t z = Real.exp (-t) • z := fun z ↦ by
      rw [hS_eq, StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ _ _ ht,
        StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply_apply,
        one_mul]
    rw [hSt, hgen, norm_smul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1t : 0 < 1 + t := by linarith
    have hexp_bound : Real.exp (-t) * (1 + t) ^ α ≤ Real.exp 1 * (max α 1) ^ α := by
      set k : ℝ := max α 1
      have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_right α 1)
      have h1 : (1 + t) / k ≤ Real.exp ((1 + t) / k) := by
        linarith [Real.add_one_le_exp ((1 + t) / k)]
      have h2 : ((1 + t) / k) ^ α ≤ Real.exp (1 + t) := by
        calc ((1 + t) / k) ^ α
            ≤ (Real.exp ((1 + t) / k)) ^ α := Real.rpow_le_rpow (by positivity) h1 hα.le
          _ = Real.exp (α * ((1 + t) / k)) := by rw [← Real.exp_mul]; congr 1; ring
          _ ≤ Real.exp (1 + t) := Real.exp_le_exp.mpr <| by
              have hαk : α / k ≤ 1 := (div_le_one hk_pos).mpr (le_max_left α 1)
              have : α * ((1 + t) / k) = (α / k) * (1 + t) := by ring
              rw [this]; nlinarith
      have h3 : (1 + t) ^ α ≤ k ^ α * Real.exp (1 + t) := by
        rw [Real.div_rpow h1t.le hk_pos.le, div_le_iff₀ (Real.rpow_pos_of_pos hk_pos α)] at h2
        linarith
      calc Real.exp (-t) * (1 + t) ^ α
          ≤ Real.exp (-t) * (k ^ α * Real.exp (1 + t)) := by gcongr
        _ = (Real.exp (-t) * Real.exp (1 + t)) * k ^ α := by ring
        _ = Real.exp 1 * k ^ α := by rw [← Real.exp_add]; congr 2; ring
    have hmul : Real.exp (-t) ≤ Real.exp 1 * (max α 1) ^ α * (1 + t) ^ (-α) := by
      calc Real.exp (-t) = (Real.exp (-t) * (1 + t) ^ α) * (1 + t) ^ (-α) := by
            rw [mul_assoc, ← Real.rpow_add h1t, add_neg_cancel, Real.rpow_zero, mul_one]
        _ ≤ Real.exp 1 * (max α 1) ^ α * (1 + t) ^ (-α) := by gcongr
    exact mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
  exact ⟨hexp.isStronglyStable, hpoly, hpoly.isLogarithmicallyStableOfOrder hα⟩

/-- Negative nontrivial witness: on any nontrivial real normed space `X`, the identity semigroup
is not strongly stable, not polynomially stable, and not logarithmically stable. -/
theorem not_id_nonuniform_stabilities {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] (α : ℝ) :
    ¬ (StronglyContinuousSemigroup.id X).IsStronglyStable ∧
      ¬ (StronglyContinuousSemigroup.id X).IsPolynomiallyStableOfOrder α ∧
      ¬ (StronglyContinuousSemigroup.id X).IsLogarithmicallyStableOfOrder α := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hid_apply : ∀ t : ℝ, (StronglyContinuousSemigroup.id X).realOperator t x = x := fun t ↦ by
    rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply_apply]
  have hnot_strong : ¬ (StronglyContinuousSemigroup.id X).IsStronglyStable := by
    intro h
    have ht := h x
    have hconst : (fun t : ℝ ↦ (StronglyContinuousSemigroup.id X).realOperator t x) =
        fun _ ↦ x := funext hid_apply
    rw [hconst] at ht
    exact hx (tendsto_nhds_unique tendsto_const_nhds ht)
  have hx_dom : x ∈ (StronglyContinuousSemigroup.id X).generator.domain := by
    rw [StronglyContinuousSemigroup.id_generator_eq_zero]; trivial
  have hgen : (StronglyContinuousSemigroup.id X).generator ⟨x, hx_dom⟩ = 0 := by
    have h0 := LinearPMap.congr_fun (StronglyContinuousSemigroup.id_generator_eq_zero (X := X))
      hx_dom Submodule.mem_top
    simpa using h0
  have hnot_poly : ¬ (StronglyContinuousSemigroup.id X).IsPolynomiallyStableOfOrder α := by
    rintro ⟨_, _, C, hC⟩
    have h0 := hC 0 le_rfl ⟨x, hx_dom⟩
    rw [hid_apply, hgen, norm_zero, mul_zero] at h0
    exact hx (norm_le_zero_iff.mp h0)
  have hnot_log : ¬ (StronglyContinuousSemigroup.id X).IsLogarithmicallyStableOfOrder α := by
    rintro ⟨_, _, C, hC⟩
    have h0 := hC 0 le_rfl ⟨x, hx_dom⟩
    rw [hid_apply, hgen, norm_zero, mul_zero] at h0
    exact hx (norm_le_zero_iff.mp h0)
  exact ⟨hnot_strong, hnot_poly, hnot_log⟩

end Witnesses

end TauCeti.Semigroups

end
