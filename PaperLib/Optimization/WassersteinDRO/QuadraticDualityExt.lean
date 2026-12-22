/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.WassersteinDRO.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Finite-Dimensional Strong Duality for Type-2 Wasserstein Ambiguity Balls

Reusable duality theory for the worst-case expectation problem over the squared-distance optimal
transport ambiguity ball `Optimization.transportAmbiguityBall (fun z ↦ edist z.1 z.2 ^ (2 : ℝ))
S (MeasureTheory.finiteProbMeasure ξHat w) ε` (equivalently the type-2 Wasserstein ball
`ChanceConstrained.wassersteinAmbiguityBall 2 S (MeasureTheory.finiteProbMeasure ξHat w) √ε`):

1. **Quadratic Wasserstein Lagrangian dual objective and feasible set**:
   `Optimization.quadWassersteinDualObj` and `Optimization.quadWassersteinDualFeasible`, together
   with sufficient quadratic-growth and linear-growth upper boundedness criteria for the inner
   sample suprema `ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2` on `S`.
2. **Second-moment inheritance and quadratic-growth integrability**: probability measures inside
   the squared-distance transport ball inherit `TauCeti.HasFiniteMoment 2` from the empirical
   center `finiteProbMeasure ξHat w`, making any measurable function `f` with quadratic growth on
   `S` integrable throughout the ambiguity ball.
3. **Weak duality**: pointwise and inf–sup weak duality for all radii `0 ≤ ε`.
4. **Strong duality, dual attainment, and shadow-cost slope bound (`0 < ε`)**: Hahn–Banach
   separation in `EuclideanSpace ℝ (Fin 2)` establishes dual attainment `lam★ ≥ 0` and zero
   duality gap for arbitrary measurable quadratic-growth objectives on arbitrary nonempty
   supports `S` whenever `0 < ε`, together with exact bridges to `wassersteinAmbiguityBall 2`
   and the right-slope bound `(v (ε + Δε) - v ε) / Δε ≤ lam★` for any dual minimizer `lam★`.
5. **Non-vacuity and sharpness witnesses**: nontrivial witnesses on `ℝ` exhibiting active
   outward mass transport on a bounded interval and quadratic threshold criticality on `Set.univ`.

## Main declarations

- `Optimization.quadWassersteinDualObj`, `Optimization.quadWassersteinDualObj_def`,
  `Optimization.quadWassersteinDualObj_apply`, `Optimization.quadWassersteinDualFeasible`,
  `Optimization.quadWassersteinDualFeasible_def`,
  `Optimization.mem_quadWassersteinDualFeasible_iff`,
  `Optimization.mem_quadWassersteinDualFeasible_iff_of_pos`.
- `Optimization.bddAbove_sub_mul_norm_sq_of_quadGrowth`,
  `Optimization.bddAbove_sub_mul_norm_sq_of_linearGrowth`,
  `Optimization.bddAbove_sub_mul_norm_sq_of_lt`,
  `Optimization.hasFiniteMoment_two_of_mem_quadTransportBall`,
  `Optimization.integrable_of_mem_quadTransportBall_of_quadGrowth`,
  `Optimization.bddAbove_integral_quadTransportBall_of_quadGrowth`.
- `Optimization.integral_le_quadWassersteinDualObj`,
  `Optimization.sSup_integral_le_sInf_quadWassersteinDualObj`.
- `Optimization.exists_isLeast_quadWassersteinDualObj_of_pos_of_bddAbove`,
  `Optimization.exists_isLeast_quadWassersteinDualObj_of_pos`,
  `Optimization.sSup_integral_quadTransportBall_eq_sInf`,
  `Optimization.sInf_integral_quadTransportBall_eq_sSup`,
  `Optimization.sSup_integral_quadWassersteinBall_eq_sInf`,
  `Optimization.quadWasserstein_slope_le_of_dual_attained`.
- `Optimization.quadWasserstein_duality_real_witness`,
  `Optimization.quadWasserstein_duality_univ_threshold_witness`.

## References

* Jean-Sébastien Brouillon, Andrea Martin, John Lygeros, Florian Dörfler, Giancarlo Ferrari
  Trecate, *Distributionally Robust Infinite-horizon Control: from a pool of samples to the
  design of dependable controllers*, arXiv:2312.07324 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Optimization

/-! ### 1. Quadratic Wasserstein dual objective and growth bounds -/

section DualObj

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]

/-- The finite-dimensional Lagrangian dual objective for worst-case expectation over a
squared-distance (`p = 2`) Wasserstein ambiguity ball around `finiteProbMeasure ξHat w`:
`lam * ε + ∑ i, w i * sSup ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2) '' S)`. -/
@[expose] def quadWassersteinDualObj (S : Set E) (ξHat : κ → E) (w : κ → ℝ) (ε : ℝ) (f : E → ℝ)
    (lam : ℝ) : ℝ :=
  lam * ε + ∑ i, w i * sSup ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2) '' S)

/-- Definitional unfolding of `Optimization.quadWassersteinDualObj`. -/
theorem quadWassersteinDualObj_def (S : Set E) (ξHat : κ → E) (w : κ → ℝ) (ε : ℝ) (f : E → ℝ)
    (lam : ℝ) :
    quadWassersteinDualObj S ξHat w ε f lam =
      lam * ε + ∑ i, w i * sSup ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2) '' S) :=
  rfl

/-- Evaluation formula for `Optimization.quadWassersteinDualObj`. -/
@[simp, grind =]
theorem quadWassersteinDualObj_apply (S : Set E) (ξHat : κ → E) (w : κ → ℝ) (ε : ℝ) (f : E → ℝ)
    (lam : ℝ) :
    quadWassersteinDualObj S ξHat w ε f lam =
      lam * ε + ∑ i, w i * sSup ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2) '' S) :=
  rfl

end DualObj

section DualFeasible

variable {κ E : Type*} [NormedAddCommGroup E]

/-- Set of nonnegative dual multipliers `lam` for which every positively weighted sample
subproblem `ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2` is bounded above on `S`. -/
@[expose] def quadWassersteinDualFeasible (S : Set E) (ξHat : κ → E) (w : κ → ℝ) (f : E → ℝ) :
    Set ℝ :=
  {lam : ℝ | 0 ≤ lam ∧ ∀ i, 0 < w i →
    BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2) '' S)}

/-- Definitional unfolding of `Optimization.quadWassersteinDualFeasible`. -/
theorem quadWassersteinDualFeasible_def (S : Set E) (ξHat : κ → E) (w : κ → ℝ) (f : E → ℝ) :
    quadWassersteinDualFeasible S ξHat w f =
      {lam : ℝ | 0 ≤ lam ∧ ∀ i, 0 < w i →
        BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2) '' S)} :=
  rfl

/-- Membership characterization for `Optimization.quadWassersteinDualFeasible`. -/
theorem mem_quadWassersteinDualFeasible_iff {S : Set E} {ξHat : κ → E} {w : κ → ℝ} {f : E → ℝ}
    {lam : ℝ} :
    lam ∈ quadWassersteinDualFeasible S ξHat w f ↔
      0 ≤ lam ∧ ∀ i, 0 < w i → BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2) '' S) :=
  Iff.rfl

/-- When every sample weight is strictly positive, dual feasibility requires upper boundedness at
all indices `i : κ`. -/
theorem mem_quadWassersteinDualFeasible_iff_of_pos {S : Set E} {ξHat : κ → E} {w : κ → ℝ}
    (hw : ∀ i, 0 < w i) {f : E → ℝ} {lam : ℝ} :
    lam ∈ quadWassersteinDualFeasible S ξHat w f ↔
      0 ≤ lam ∧ ∀ i, BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2) '' S) := by
  simp [mem_quadWassersteinDualFeasible_iff, hw]

end DualFeasible

section GrowthBounds

variable {κ E : Type*} [NormedAddCommGroup E]

/-- Quadratic growth `f ξ ≤ C₁ + C₂ * ‖ξ‖ ^ 2` on `S` implies boundedness of
`ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2` on `S` whenever `0 ≤ lam` and `2 * C₂ ≤ lam`. -/
theorem bddAbove_sub_mul_norm_sq_of_quadGrowth {S : Set E} {ξHat : κ → E} {f : E → ℝ}
    {C₁ C₂ lam : ℝ} (hf : ∀ ξ ∈ S, f ξ ≤ C₁ + C₂ * ‖ξ‖ ^ 2) (hlam0 : 0 ≤ lam)
    (hlamC : 2 * C₂ ≤ lam) (i : κ) :
    BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2) '' S) := by
  refine ⟨C₁ + lam * ‖ξHat i‖ ^ 2, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  have htri : ‖ξ‖ ≤ ‖ξ - ξHat i‖ + ‖ξHat i‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (ξ - ξHat i) (ξHat i)
  have hsq : ‖ξ‖ ^ 2 ≤ 2 * ‖ξ - ξHat i‖ ^ 2 + 2 * ‖ξHat i‖ ^ 2 := by
    have htri_sq : ‖ξ‖ ^ 2 ≤ (‖ξ - ξHat i‖ + ‖ξHat i‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg ξ, norm_nonneg (ξ - ξHat i), norm_nonneg (ξHat i)]) htri
    nlinarith [sq_nonneg (‖ξ - ξHat i‖ - ‖ξHat i‖)]
  have hf_le : f ξ ≤ C₁ + C₂ * ‖ξ‖ ^ 2 := hf ξ hξ
  have hgrowth : C₂ * ‖ξ‖ ^ 2 ≤ (lam / 2) * ‖ξ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  nlinarith

/-- Linear growth `f ξ ≤ C₁ + C₂ * ‖ξ‖` on `S` implies boundedness of
`ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2` on `S` for every strictly positive `lam > 0`. -/
theorem bddAbove_sub_mul_norm_sq_of_linearGrowth {S : Set E} {ξHat : κ → E} {f : E → ℝ}
    {C₁ C₂ lam : ℝ} (hf : ∀ ξ ∈ S, f ξ ≤ C₁ + C₂ * ‖ξ‖) (hlam : 0 < lam) (i : κ) :
    BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2) '' S) := by
  let B : ℝ := max C₂ 0
  refine ⟨C₁ + B * ‖ξHat i‖ + B ^ 2 / (4 * lam), ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  have htri : ‖ξ‖ ≤ ‖ξ - ξHat i‖ + ‖ξHat i‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (ξ - ξHat i) (ξHat i)
  have hf_le : f ξ ≤ C₁ + B * ‖ξ‖ := (hf ξ hξ).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) _)
  have hB : B * ‖ξ‖ ≤ B * ‖ξ - ξHat i‖ + B * ‖ξHat i‖ := by
    simpa [mul_add] using mul_le_mul_of_nonneg_left htri (le_max_right _ _)
  have hcomp : B * ‖ξ - ξHat i‖ - lam * ‖ξ - ξHat i‖ ^ 2 ≤ B ^ 2 / (4 * lam) := by
    have hsq : 0 ≤ (2 * lam * ‖ξ - ξHat i‖ - B) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ (2 * lam * ‖ξ - ξHat i‖ - B) ^ 2 / (4 * lam) := div_nonneg hsq (by positivity)
    have hne : lam ≠ 0 := hlam.ne'
    have hid : (2 * lam * ‖ξ - ξHat i‖ - B) ^ 2 / (4 * lam) =
        lam * ‖ξ - ξHat i‖ ^ 2 - B * ‖ξ - ξHat i‖ + B ^ 2 / (4 * lam) := by
      field_simp; ring
    linarith
  linarith

/-- Strict multiplier transfer for quadratic penalties: if `0 ≤ lam < μ` and
`ξ ↦ f ξ - lam * ‖ξ - ξHat i₀‖ ^ 2` is bounded above on `S` at a single index `i₀`, then
`ξ ↦ f ξ - μ * ‖ξ - ξHat i‖ ^ 2` is bounded above on `S` for every index `i : κ`. -/
theorem bddAbove_sub_mul_norm_sq_of_lt {S : Set E} {ξHat : κ → E} {f : E → ℝ} {lam μ : ℝ}
    (hlam : 0 ≤ lam) (hlt : lam < μ) (i₀ : κ)
    (hbdd : BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i₀‖ ^ 2) '' S)) (i : κ) :
    BddAbove ((fun ξ ↦ f ξ - μ * ‖ξ - ξHat i‖ ^ 2) '' S) := by
  obtain ⟨M, hM⟩ := hbdd
  let d : ℝ := ‖ξHat i - ξHat i₀‖
  let δ : ℝ := μ - lam
  have hδ : 0 < δ := sub_pos.mpr hlt
  refine ⟨M + lam * d ^ 2 + (lam * d) ^ 2 / δ, ?_⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  have htri : ‖ξ - ξHat i₀‖ ≤ ‖ξ - ξHat i‖ + d := by
    simpa [d, sub_add_sub_cancel] using norm_add_le (ξ - ξHat i) (ξHat i - ξHat i₀)
  have htri_low : -(‖ξ - ξHat i‖ + d) ≤ ‖ξ - ξHat i₀‖ := by
    linarith [norm_nonneg (ξ - ξHat i₀), norm_nonneg (ξ - ξHat i), norm_nonneg (ξHat i - ξHat i₀)]
  have htri_sq : ‖ξ - ξHat i₀‖ ^ 2 ≤ ‖ξ - ξHat i‖ ^ 2 + 2 * d * ‖ξ - ξHat i‖ + d ^ 2 := by
    have hsq1 : ‖ξ - ξHat i₀‖ ^ 2 ≤ (‖ξ - ξHat i‖ + d) ^ 2 := sq_le_sq' htri_low htri
    nlinarith
  have h1 : f ξ - lam * ‖ξ - ξHat i₀‖ ^ 2 ≤ M := hM ⟨ξ, hξ, rfl⟩
  have hlam_tri : lam * ‖ξ - ξHat i₀‖ ^ 2 ≤
      lam * ‖ξ - ξHat i‖ ^ 2 + 2 * lam * d * ‖ξ - ξHat i‖ + lam * d ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left htri_sq hlam]
  have hcomp : 2 * lam * d * ‖ξ - ξHat i‖ - δ * ‖ξ - ξHat i‖ ^ 2 ≤ (lam * d) ^ 2 / δ := by
    have hsq : 0 ≤ (δ * ‖ξ - ξHat i‖ - lam * d) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
    have hne : δ ≠ 0 := hδ.ne'
    have hid : (δ * ‖ξ - ξHat i‖ - lam * d) ^ 2 / δ =
        δ * ‖ξ - ξHat i‖ ^ 2 - 2 * lam * d * ‖ξ - ξHat i‖ + (lam * d) ^ 2 / δ := by
      field_simp; ring
    linarith
  have hsplit : μ * ‖ξ - ξHat i‖ ^ 2 = lam * ‖ξ - ξHat i‖ ^ 2 + δ * ‖ξ - ξHat i‖ ^ 2 := by
    dsimp [δ]; ring
  dsimp only
  rw [hsplit]
  linarith

end GrowthBounds

section Integrability

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Every probability measure in the squared-distance transport ambiguity ball centered at
`finiteProbMeasure ξHat w` (`IsWeightVec w`) has finite second moment. -/
theorem hasFiniteMoment_two_of_mem_quadTransportBall {S : Set E} {ξHat : κ → E}
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} {Q : Measure E}
    (hQ : Q ∈ transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
      (finiteProbMeasure ξHat w) ε) :
    TauCeti.HasFiniteMoment 2 Q := by
  have : IsProbabilityMeasure Q := hQ.1
  have : IsProbabilityMeasure (finiteProbMeasure ξHat w) :=
    isProbabilityMeasure_finiteProbMeasure ξHat hw
  have hW_ne : TauCeti.wassersteinEDist 2 Q (finiteProbMeasure ξHat w) ≠ ⊤ := by
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    have hpow_le : TauCeti.wassersteinEDist 2 (finiteProbMeasure ξHat w) Q ^ (2 : ℝ) ≤
        ENNReal.ofReal ε := by
      rw [← h2, TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist (by norm_num)
        (by simp), h2]
      simpa using hQ.2.2
    have hpow_ne : TauCeti.wassersteinEDist 2 (finiteProbMeasure ξHat w) Q ^ (2 : ℝ) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpow_le
    intro htop
    rw [TauCeti.wassersteinEDist_comm measurable_edist, htop] at hpow_ne
    simp at hpow_ne
  rw [TauCeti.wassersteinEDist_comm measurable_edist] at hW_ne
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist (hw.hasFiniteMoment_finiteProbMeasure ξHat 2)).2 hW_ne

/-- Every measurable function `f : E → ℝ` with quadratic growth `|f ξ| ≤ C₁ + C₂ * ‖ξ‖ ^ 2` on
`S` is integrable against every measure in the squared-distance transport ambiguity ball around
`finiteProbMeasure ξHat w`. -/
theorem integrable_of_mem_quadTransportBall_of_quadGrowth {S : Set E} {ξHat : κ → E}
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} {Q : Measure E}
    (hQ : Q ∈ transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
      (finiteProbMeasure ξHat w) ε)
    {f : E → ℝ} (hf_meas : Measurable f) {C₁ C₂ : ℝ}
    (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖ ^ 2) :
    Integrable f Q := by
  have : IsProbabilityMeasure Q := hQ.1
  have hmom := hasFiniteMoment_two_of_mem_quadTransportBall hw hQ
  have hint_sq : Integrable (fun ξ : E ↦ ‖ξ‖ ^ 2) Q := by
    have hr := hmom.memLp_id.integrable_norm_rpow (by norm_num) (by simp)
    simpa [Real.rpow_two] using hr
  let A : ℝ := max C₁ 0
  let B : ℝ := max C₂ 0
  have hint_bound : Integrable (fun ξ : E ↦ A + B * ‖ξ‖ ^ 2) Q :=
    (integrable_const A).add (hint_sq.const_mul B)
  have hae : ∀ᵐ ξ ∂Q, ‖f ξ‖ ≤ ‖A + B * ‖ξ‖ ^ 2‖ := by
    refine (ae_iff.mpr hQ.2.1).mono fun ξ hξ ↦ ?_
    have hAB : 0 ≤ A + B * ‖ξ‖ ^ 2 :=
      add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) (sq_nonneg _))
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hAB]
    refine (hgrowth ξ hξ).trans ?_
    exact add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  exact hint_bound.mono hf_meas.aestronglyMeasurable hae

end Integrability

/-! ### 2. Weak type-2 Wasserstein duality -/

section WeakDuality

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
private lemma finiteProbMeasure_ae_mem_pos_weight [MeasurableSingletonClass E]
    (ξHat : κ → E) (w : κ → ℝ) :
    ∀ᵐ y ∂finiteProbMeasure ξHat w, ∃ i : κ, 0 < w i ∧ ξHat i = y := by
  rw [ae_iff, finiteProbMeasure_apply_of_measurableSingletonClass]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : 0 < w i
  · simp only [not_exists, not_and, mul_eq_zero, ENNReal.ofReal_eq_zero,
      Set.indicator_apply_eq_zero, Set.mem_ofPred_eq, Pi.one_apply, one_ne_zero, imp_false,
      not_forall, not_not]
    exact Or.inr ⟨i, hi, rfl⟩
  · have hle : w i ≤ 0 := not_lt.mp hi
    rw [ENNReal.ofReal_eq_zero.mpr hle, zero_mul]

/-- **Pointwise weak type-2 Wasserstein duality**: for `hw : IsWeightVec w`, `0 ≤ ε`, and any
`lam ∈ quadWassersteinDualFeasible S ξHat w f`, every `Q` in the squared-distance transport
ambiguity ball with `Integrable f Q` satisfies
`∫ ξ, f ξ ∂Q ≤ quadWassersteinDualObj S ξHat w ε f lam`. -/
theorem integral_le_quadWassersteinDualObj {S : Set E} {ξHat : κ → E} {w : κ → ℝ}
    (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε) {f : E → ℝ} {Q : Measure E}
    (hQ : Q ∈ transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
      (finiteProbMeasure ξHat w) ε)
    (hf : Integrable f Q) {lam : ℝ}
    (hlam_mem : lam ∈ quadWassersteinDualFeasible S ξHat w f) :
    ∫ ξ, f ξ ∂Q ≤ quadWassersteinDualObj S ξHat w ε f lam := by
  classical
  rcases hlam_mem with ⟨hlam, hbdd⟩
  have : IsProbabilityMeasure Q := hQ.1
  let P₀ : Measure E := finiteProbMeasure ξHat w
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_finiteProbMeasure ξHat hw
  let h : E → ℝ := fun y ↦ sSup ((fun ξ ↦ f ξ - lam * ‖ξ - y‖ ^ 2) '' S)
  rw [quadWassersteinDualObj_apply]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let δ' : ℝ := δ / (lam + 1)
  have hδ' : 0 < δ' := div_pos hδ (by linarith)
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have h2_cast : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  have hW_pow : TauCeti.wassersteinEDist 2 Q P₀ ^ (2 : ℝ) ≤ ENNReal.ofReal ε := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist, ← h2,
      TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist (by norm_num) (by simp), h2]
    simpa [P₀] using hQ.2.2
  have hpow_lt : TauCeti.wassersteinEDist 2 Q P₀ ^ (2 : ℝ) <
      (ENNReal.ofReal (Real.sqrt (ε + δ'))) ^ (2 : ℝ) := by
    refine hW_pow.trans_lt ?_
    rw [h2_cast, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hlt : TauCeti.wassersteinEDist 2 Q P₀ < ENNReal.ofReal (Real.sqrt (ε + δ')) :=
    (ENNReal.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hpow_lt
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt
  have hπ_rpow : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π < ENNReal.ofReal (ε + δ') := by
    have hlin := TauCeti.eLpNorm_rpow_eq_lintegral (μ := π) (p := 2) (by norm_num) (by simp)
      measurable_edist.aemeasurable
    rw [h2] at hlin
    rw [← hlin]
    have hpow_lt' := (ENNReal.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) < 2)).mpr hπ_lt
    simp only [h2_cast, ENNReal.rpow_natCast] at hpow_lt' ⊢
    rwa [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)] at hpow_lt'
  have hlin_dist : ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π < ENNReal.ofReal (ε + δ') := by
    refine lt_of_eq_of_lt ?_ hπ_rpow
    refine lintegral_congr fun z ↦ ?_
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    simp
  have hint_norm : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π := by
    refine ⟨(((continuous_fst.sub continuous_snd).norm).pow 2).measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hfin : (∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π) < ⊤ :=
      hlin_dist.trans_le le_top
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hfin
  have hint_norm_le : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π ≤ ε + δ' := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all π fun z : E × E ↦ sq_nonneg ‖z.1 - z.2‖) hint_norm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hlin_dist.le
  have hint_fst : Integrable (fun z : E × E ↦ f z.1) π := hπ.integrable_comp_fst hf
  have hint_h : Integrable h P₀ := integrable_finiteProbMeasure ξHat w h
  have hint_snd : Integrable (fun z : E × E ↦ h z.2) π := hπ.integrable_comp_snd hint_h
  have hae_fst : ∀ᵐ z ∂π, z.1 ∈ S :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_iff.mpr hQ.2.1)
  have hae_snd : ∀ᵐ z ∂π, ∃ i : κ, 0 < w i ∧ ξHat i = z.2 :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae
      (finiteProbMeasure_ae_mem_pos_weight ξHat w)
  have hae_ineq : ∀ᵐ z ∂π, f z.1 - lam * ‖z.1 - z.2‖ ^ 2 ≤ h z.2 := by
    filter_upwards [hae_fst, hae_snd] with z hz1 ⟨i, hi_pos, hi_eq⟩
    dsimp [h]
    rw [← hi_eq]
    exact le_csSup (hbdd i hi_pos) ⟨z.1, hz1, rfl⟩
  have hint_mono : ∫ z, (f z.1 - lam * ‖z.1 - z.2‖ ^ 2) ∂π ≤ ∫ z, h z.2 ∂π :=
    integral_mono_ae (hint_fst.sub (hint_norm.const_mul lam)) hint_snd hae_ineq
  rw [integral_sub hint_fst (hint_norm.const_mul lam), integral_const_mul,
    hπ.integral_comp_fst hf.aestronglyMeasurable,
    hπ.integral_comp_snd hint_h.aestronglyMeasurable] at hint_mono
  have hP0_eq : ∫ y, h y ∂P₀ = ∑ i, w i * h (ξHat i) := by
    simpa [P₀, smul_eq_mul] using integral_finiteProbMeasure ξHat hw.nonneg h
  rw [hP0_eq] at hint_mono
  have hmul_le : lam * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π ≤ lam * (ε + δ') :=
    mul_le_mul_of_nonneg_left hint_norm_le hlam
  have hlam_δ : lam * δ' ≤ δ := by
    have hle1 : lam / (lam + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc
      lam * δ' = (lam / (lam + 1)) * δ := by dsimp [δ']; ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hle1 hδ.le
      _ = δ := one_mul δ
  linarith [hint_mono, hmul_le, hlam_δ]

/-- Boundedness of the primal worst-case expectation over the squared-distance transport ambiguity
ball around `finiteProbMeasure ξHat w` under quadratic growth on `S` and `0 ≤ ε`. -/
theorem bddAbove_integral_quadTransportBall_of_quadGrowth {S : Set E} {ξHat : κ → E}
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε) {f : E → ℝ} (hf_meas : Measurable f)
    {C₁ C₂ : ℝ} (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖ ^ 2) :
    BddAbove ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
        (finiteProbMeasure ξHat w) ε) := by
  let lam : ℝ := 2 * max C₂ 0
  have hlam0 : 0 ≤ lam := by positivity
  have hlamC : 2 * C₂ ≤ lam := by linarith [le_max_left C₂ 0]
  have hmem : lam ∈ quadWassersteinDualFeasible S ξHat w f :=
    ⟨hlam0, fun i _ ↦ bddAbove_sub_mul_norm_sq_of_quadGrowth
      (fun ξ hξ ↦ (le_abs_self (f ξ)).trans (hgrowth ξ hξ)) hlam0 hlamC i⟩
  refine ⟨quadWassersteinDualObj S ξHat w ε f lam, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact integral_le_quadWassersteinDualObj hw hε hQ
    (integrable_of_mem_quadTransportBall_of_quadGrowth hw hQ hf_meas hgrowth) hmem

/-- **Weak type-2 Wasserstein duality (sup–inf inequality)**: when `∀ i, ξHat i ∈ S`,
`hw : IsWeightVec w`, `0 ≤ ε`, `f` is integrable throughout the ball, and
`quadWassersteinDualFeasible S ξHat w f` is nonempty, the primal supremum never exceeds the dual
infimum. -/
theorem sSup_integral_le_sInf_quadWassersteinDualObj {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 ≤ ε) {f : E → ℝ}
    (hf : ∀ Q ∈ transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
      (finiteProbMeasure ξHat w) ε, Integrable f Q)
    (hneD : (quadWassersteinDualFeasible S ξHat w f).Nonempty) :
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
        (finiteProbMeasure ξHat w) ε) ≤
      sInf (quadWassersteinDualObj S ξHat w ε f '' quadWassersteinDualFeasible S ξHat w f) := by
  have hP₀_mem : finiteProbMeasure ξHat w ∈
      transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
        (finiteProbMeasure ξHat w) ε := by
    have : IsProbabilityMeasure (finiteProbMeasure ξHat w) :=
      isProbabilityMeasure_finiteProbMeasure ξHat hw
    refine self_mem_transportAmbiguityBall ((measurable_edist.pow_const (2 : ℝ)))
      (fun x ↦ by simp) S _ ?_ ε
    rw [finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Set.indicator_of_notMem, hξ i]
  refine le_csInf (hneD.image _) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine csSup_le (Set.Nonempty.image _ ⟨_, hP₀_mem⟩) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact integral_le_quadWassersteinDualObj hw hε hQ (hf Q hQ) hlam

end WeakDuality

/-! ### 3. Strong type-2 Wasserstein duality (`0 < ε`) -/

section SepSet

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]

private def quadSepSet (S : Set E) (ξHat : κ → E) (w : κ → ℝ) (ε pStar : ℝ) (f : E → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ (m : κ → ℕ) (zPts : ∀ i, Fin (m i) → E) (α : ∀ i, Fin (m i) → ℝ) (t v : ℝ),
    (∀ i, IsWeightVec (α i)) ∧ (∀ i r, zPts i r ∈ S) ∧
    (∑ i, w i * ∑ r, α i r * ‖zPts i r - ξHat i‖ ^ 2 < t) ∧
    (v < ∑ i, w i * ∑ r, α i r * f (zPts i r)) ∧
    z = WithLp.toLp 2 ![t - ε, pStar - v]}

private lemma quadSepSet_nonempty {S : Set E} {ξHat : κ → E} (hξ : ∀ i, ξHat i ∈ S)
    {w : κ → ℝ} (ε pStar : ℝ) (f : E → ℝ) :
    (quadSepSet S ξHat w ε pStar f).Nonempty := by
  refine ⟨WithLp.toLp 2 ![1 - ε, pStar - (∑ i, w i * f (ξHat i) - 1)],
    fun _ ↦ 1, fun i _ ↦ ξHat i, fun _ _ ↦ 1, 1, (∑ i, w i * f (ξHat i)) - 1,
    fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩, fun i _ ↦ hξ i, ?_, ?_, rfl⟩ <;> simp

private lemma quadSepSet_convex {S : Set E} {ξHat : κ → E} {w : κ → ℝ} (ε pStar : ℝ)
    (f : E → ℝ) :
    Convex ℝ (quadSepSet S ξHat w ε pStar f) := by
  rintro _ ⟨m₁, z₁, α₁, t₁, v₁, hα₁, hz₁, ht₁, hv₁, rfl⟩
    _ ⟨m₂, z₂, α₂, t₂, v₂, hα₂, hz₂, ht₂, hv₂, rfl⟩ a b ha hb hab
  let m : κ → ℕ := fun i ↦ m₁ i + m₂ i
  let zPts : ∀ i, Fin (m i) → E := fun i ↦ Fin.append (z₁ i) (z₂ i)
  let α : ∀ i, Fin (m i) → ℝ := fun i ↦ Fin.append (fun r ↦ a * α₁ i r) (fun r ↦ b * α₂ i r)
  have hα_w : ∀ i, IsWeightVec (α i) := fun i ↦ by
    refine ⟨Fin.addCases (fun r₁ ↦ by simp [α, mul_nonneg ha ((hα₁ i).nonneg r₁)])
      (fun r₂ ↦ by simp [α, mul_nonneg hb ((hα₂ i).nonneg r₂)]), ?_⟩
    dsimp only [m, α]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← Finset.mul_sum,
      (hα₁ i).sum_eq_one, (hα₂ i).sum_eq_one, mul_one, hab]
  have hz_S : ∀ i r, zPts i r ∈ S := fun i r ↦
    Fin.addCases (fun r₁ ↦ by simpa [zPts] using hz₁ i r₁)
      (fun r₂ ↦ by simpa [zPts] using hz₂ i r₂) r
  have hsplit (F : κ → E → ℝ) :
      ∑ i, w i * ∑ r, α i r * F i (zPts i r) =
        a * (∑ i, w i * ∑ r, α₁ i r * F i (z₁ i r)) +
          b * (∑ i, w i * ∑ r, α₂ i r * F i (z₂ i r)) := by
    have hterm : ∀ i, ∑ r, α i r * F i (zPts i r) =
        a * (∑ r, α₁ i r * F i (z₁ i r)) + b * (∑ r, α₂ i r * F i (z₂ i r)) := fun i ↦ by
      dsimp only [m, α, zPts]
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, mul_assoc, ← Finset.mul_sum]
    simp_rw [hterm, mul_add, Finset.sum_add_distrib]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_ <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  have ht_lt : ∑ i, w i * ∑ r, α i r * ‖zPts i r - ξHat i‖ ^ 2 < a * t₁ + b * t₂ := by
    rw [hsplit fun i z ↦ ‖z - ξHat i‖ ^ 2]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [ht₂]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht₁ ha_pos)
        (mul_le_mul_of_nonneg_left ht₂.le hb)
  have hv_lt : a * v₁ + b * v₂ < ∑ i, w i * ∑ r, α i r * f (zPts i r) := by
    rw [hsplit fun _ ↦ f]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp [hv₂]
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hv₁ ha_pos)
        (mul_le_mul_of_nonneg_left hv₂.le hb)
  refine ⟨m, zPts, α, a * t₁ + b * t₂, a * v₁ + b * v₂, hα_w, hz_S, ht_lt, hv_lt, ?_⟩
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext k
  fin_cases k
  · simp only [Fin.isValue, Fin.zero_eta, WithLp.equiv_apply, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul]
    calc
      a * (t₁ - ε) + b * (t₂ - ε) = a * t₁ + b * t₂ - (a + b) * ε := by ring
      _ = a * t₁ + b * t₂ - ε := by rw [hab, one_mul]
  · simp only [Fin.isValue, Fin.mk_one, WithLp.equiv_apply, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    calc
      a * (pStar - v₁) + b * (pStar - v₂) = (a + b) * pStar - (a * v₁ + b * v₂) := by ring
      _ = pStar - (a * v₁ + b * v₂) := by rw [hab, one_mul]

private lemma quadSepSet_isOpen {S : Set E} {ξHat : κ → E} {w : κ → ℝ} (ε pStar : ℝ)
    (f : E → ℝ) :
    IsOpen (quadSepSet S ξHat w ε pStar f) := by
  rw [Metric.isOpen_iff]
  rintro z₀ ⟨m, zPts, α, t₀, v₀, hα, hz, ht₀, hv₀, rfl⟩
  let δ : ℝ := min (t₀ - ∑ i, w i * ∑ r, α i r * ‖zPts i r - ξHat i‖ ^ 2)
    ((∑ i, w i * ∑ r, α i r * f (zPts i r)) - v₀)
  refine ⟨δ, lt_min (sub_pos.mpr ht₀) (sub_pos.mpr hv₀), fun z hz_ball ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz_ball
  have hcoord : ∀ k : Fin 2, |(z - WithLp.toLp 2 ![t₀ - ε, pStar - v₀]).ofLp k| < δ := fun k ↦
    lt_of_le_of_lt
      (by simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (z - WithLp.toLp 2 ![t₀ - ε, pStar - v₀]) k)
      hz_ball
  have ht_lt : ∑ i, w i * ∑ r, α i r * ‖zPts i r - ξHat i‖ ^ 2 < ε + z.ofLp 0 := by
    have h0 := hcoord 0
    have hsub : t₀ - (ε + z.ofLp 0) = -(z - WithLp.toLp 2 ![t₀ - ε, pStar - v₀]).ofLp 0 := by
      simp only [PiLp.sub_apply, Matrix.cons_val_zero]
      ring
    have := (le_abs_self (t₀ - (ε + z.ofLp 0))).trans_lt
      (by rwa [hsub, abs_neg] : |t₀ - (ε + z.ofLp 0)| < δ) |>.trans_le (min_le_left _ _)
    linarith
  have hv_lt : pStar - z.ofLp 1 < ∑ i, w i * ∑ r, α i r * f (zPts i r) := by
    have h1 := hcoord 1
    have hsub : (pStar - z.ofLp 1) - v₀ = -(z - WithLp.toLp 2 ![t₀ - ε, pStar - v₀]).ofLp 1 := by
      simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have := (le_abs_self ((pStar - z.ofLp 1) - v₀)).trans_lt
      (by rwa [hsub, abs_neg] : |(pStar - z.ofLp 1) - v₀| < δ) |>.trans_le (min_le_right _ _)
    linarith
  refine ⟨m, zPts, α, ε + z.ofLp 0, pStar - z.ofLp 1, hα, hz, ht_lt, hv_lt, ?_⟩
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext k; fin_cases k <;> simp

end SepSet

section StrongDuality

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma finiteProbMeasure_center_mem_quadBall {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) (ε : ℝ) :
    finiteProbMeasure ξHat w ∈
      transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
        (finiteProbMeasure ξHat w) ε := by
  have : IsProbabilityMeasure (finiteProbMeasure ξHat w) :=
    isProbabilityMeasure_finiteProbMeasure ξHat hw
  refine self_mem_transportAmbiguityBall (measurable_edist.pow_const (2 : ℝ))
    (fun x ↦ by simp) S _ ?_ ε
  rw [finiteProbMeasure_apply_of_measurableSingletonClass]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [Set.indicator_of_notMem, hξ i]

private lemma mixtureMeasure_mem_quadBall_of_fin {S : Set E} {ξHat : κ → E} {w : κ → ℝ}
    (hw : IsWeightVec w) (ε : ℝ) (m : κ → ℕ) (zPts : ∀ i, Fin (m i) → E)
    (α : ∀ i, Fin (m i) → ℝ) (hα : ∀ i, IsWeightVec (α i)) (hz : ∀ i r, zPts i r ∈ S)
    (ht : ∑ i, w i * ∑ r, α i r * ‖zPts i r - ξHat i‖ ^ 2 ≤ ε) :
    (∑ i : κ, ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)) ∈
      transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
        (finiteProbMeasure ξHat w) ε := by
  let Q : Measure E := ∑ i : κ, ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [show Q = Measure.sum fun i : κ ↦ ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)
      by simp [Q, Measure.sum_fintype], Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have hunit : ∀ i, finiteProbMeasure (zPts i) (α i) Set.univ = 1 := fun i ↦
      (isProbabilityMeasure_finiteProbMeasure (zPts i) (hα i)).measure_univ
    simp_rw [smul_apply, smul_eq_mul, hunit, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw.nonneg i), hw.sum_eq_one, ENNReal.ofReal_one]
  have hQ_supp : Q Sᶜ = 0 := by
    rw [show Q = Measure.sum fun i : κ ↦ ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)
      by simp [Q, Measure.sum_fintype], Measure.sum_apply_eq_zero]
    intro i
    rw [smul_apply, smul_eq_mul, finiteProbMeasure_apply_of_measurableSingletonClass]
    have hsub : ∑ r : Fin (m i), ENNReal.ofReal (α i r) * (Sᶜ).indicator 1 (zPts i r) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [Set.indicator_of_notMem, hz i r]
    rw [hsub, mul_zero]
  let π_i : κ → Measure (E × E) := fun i ↦
    ENNReal.ofReal (w i) • discreteCouplingMeasure (fun _ : Unit ↦ ξHat i) (zPts i)
      (fun _ r ↦ α i r)
  have hdisc : ∀ i, IsDiscreteCoupling (fun _ : Unit ↦ (1 : ℝ)) (α i) (fun _ r ↦ α i r) :=
    fun i ↦ ⟨fun _ r ↦ (hα i).nonneg r, fun _ ↦ (hα i).sum_eq_one, fun r ↦ by simp⟩
  have hleft : ∀ i, finiteProbMeasure (fun _ : Unit ↦ ξHat i) (fun _ : Unit ↦ (1 : ℝ)) =
      Measure.dirac (ξHat i) := fun i ↦ by
    rw [finiteProbMeasure_def]
    simp
  have hπ_coup : ∀ i, TauCeti.IsCoupling (π_i i)
      (ENNReal.ofReal (w i) • Measure.dirac (ξHat i))
      (ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)) := fun i ↦ by
    simpa only [hleft i] using (isCoupling_discreteCouplingMeasure (fun _ : Unit ↦ ξHat i) (zPts i)
      (hdisc i)).smul (ENNReal.ofReal (w i))
  let π : Measure (E × E) := Measure.sum π_i
  have hπ : TauCeti.IsCoupling π (finiteProbMeasure ξHat w) Q := by
    have hsum := TauCeti.IsCoupling.sum hπ_coup
    simpa only [π, Q, finiteProbMeasure_def, Measure.sum_fintype] using hsum
  have hlint : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π ≤ ENNReal.ofReal ε := by
    rw [lintegral_sum_measure, tsum_fintype]
    have hterm : ∀ i : κ, ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂π_i i =
        ENNReal.ofReal (w i * ∑ r, α i r * ‖zPts i r - ξHat i‖ ^ 2) := fun i ↦ by
      rw [lintegral_smul_measure, lintegral_discreteCouplingMeasure]
      simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, smul_eq_mul,
        edist_dist, dist_eq_norm, norm_sub_rev (ξHat i)]
      rw [ENNReal.ofReal_mul (hw.nonneg i),
        ENNReal.ofReal_sum_of_nonneg fun r _ ↦ mul_nonneg ((hα i).nonneg r) (sq_nonneg _)]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ENNReal.ofReal_mul ((hα i).nonneg r), ENNReal.ofReal_pow (norm_nonneg _)]
      simp
    simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      mul_nonneg (hw.nonneg i) (Finset.sum_nonneg fun r _ ↦
        mul_nonneg ((hα i).nonneg r) (sq_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal ht
  have hW : TauCeti.transportCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      (finiteProbMeasure ξHat w) Q ≤ ENNReal.ofReal ε :=
    (TauCeti.transportCost_le_lintegral hπ _).trans hlint
  exact ⟨hQ_prob, hQ_supp, hW⟩

private lemma exists_sep_vector_quadWassersteinDual {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) (ε : ℝ) {f : E → ℝ}
    (hf : ∀ Q ∈ transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
      (finiteProbMeasure ξHat w) ε, Integrable f Q)
    (hbddP : BddAbove ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
        (finiteProbMeasure ξHat w) ε)) :
    let pStar : ℝ := sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
        (finiteProbMeasure ξHat w) ε)
    ∃ c d : ℝ, (c ≠ 0 ∨ d ≠ 0) ∧
      ∀ (m : κ → ℕ) (zPts : ∀ i, Fin (m i) → E) (α : ∀ i, Fin (m i) → ℝ),
        (∀ i, IsWeightVec (α i)) → (∀ i r, zPts i r ∈ S) →
        ∀ (t v : ℝ), ∑ i, w i * ∑ r, α i r * ‖zPts i r - ξHat i‖ ^ 2 ≤ t →
        v < ∑ i, w i * ∑ r, α i r * f (zPts i r) →
        0 ≤ c * (t - ε) + d * (pStar - v) := by
  intro pStar
  let P := transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
    (finiteProbMeasure ξHat w) ε
  let W := quadSepSet S ξHat w ε pStar f
  have hW_ne : W.Nonempty := quadSepSet_nonempty hξ ε pStar f
  have h0_not_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ W := by
    rintro ⟨m, zPts, α, t, v, hα, hz, ht, hv, heq⟩
    have ht_eq : t = ε := sub_eq_zero.mp (by simpa using congrFun (congrArg WithLp.ofLp heq.symm) 0)
    have hv_eq : v = pStar :=
      (sub_eq_zero.mp (by simpa using congrFun (congrArg WithLp.ofLp heq.symm) 1)).symm
    let Q : Measure E := ∑ i : κ, ENNReal.ofReal (w i) • finiteProbMeasure (zPts i) (α i)
    have hQ_mem : Q ∈ P := mixtureMeasure_mem_quadBall_of_fin hw ε m zPts α hα hz (ht_eq ▸ ht.le)
    have hint_Q : Integrable f Q := hf Q hQ_mem
    have hQ_int : ∫ ξ, f ξ ∂Q = ∑ i, w i * ∑ r, α i r * f (zPts i r) := by
      rw [integral_finsetSum_measure (fun i _ ↦
        (integrable_finiteProbMeasure (zPts i) (α i) f).smul_measure ENNReal.ofReal_ne_top)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hw.nonneg i),
        integral_finiteProbMeasure (zPts i) (hα i).nonneg f]
      simp [smul_eq_mul]
    have hle : ∫ ξ, f ξ ∂Q ≤ pStar := le_csSup hbddP ⟨Q, hQ_mem, rfl⟩
    linarith [hQ_int, hv_eq, hv]
  obtain ⟨φ, hφW⟩ := geometric_hahn_banach_point_open (quadSepSet_convex ε pStar f)
    (quadSepSet_isOpen ε pStar f) h0_not_mem
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let c : ℝ := φ e0
  let d : ℝ := φ e1
  have hphi_eq : ∀ x y : ℝ, φ (WithLp.toLp 2 ![x, y]) = c * x + d * y := fun x y ↦ by
    have hvec : WithLp.toLp 2 ![x, y] = x • e0 + y • e1 := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
      funext k
      fin_cases k <;> simp [e0, e1]
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hne : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h0
    rw [not_or, not_ne_iff, not_ne_iff] at h0
    obtain ⟨z₀, hz₀⟩ := hW_ne
    have hlt := hφW z₀ hz₀
    have hcomp : z₀ = WithLp.toLp 2 ![z₀.ofLp 0, z₀.ofLp 1] := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
      funext k
      fin_cases k <;> rfl
    rw [map_zero, hcomp, hphi_eq, h0.1, h0.2, zero_mul, zero_mul, add_zero] at hlt
    exact lt_irrefl _ hlt
  refine ⟨c, d, hne, fun m zPts α hα hz t v ht hv ↦ ?_⟩
  refine neg_nonpos.mp (le_of_forall_pos_le_add fun η hη ↦ ?_)
  have h_pos : ∀ δ : ℝ, 0 < δ → 0 ≤ c * (t - ε) + d * (pStar - v) + |c| * δ := fun δ hδ ↦ by
    have ht' : ∑ i, w i * ∑ r, α i r * ‖zPts i r - ξHat i‖ ^ 2 < t + δ :=
      ht.trans_lt (lt_add_of_pos_right t hδ)
    have hlt := hφW _ ⟨m, zPts, α, t + δ, v, hα, hz, ht', hv, rfl⟩
    rw [map_zero, hphi_eq] at hlt
    have hcδ : c * δ ≤ |c| * δ := mul_le_mul_of_nonneg_right (le_abs_self c) hδ.le
    linarith
  rcases eq_or_ne c 0 with hc0 | hc_ne
  · have h1 := h_pos 1 zero_lt_one
    rw [hc0] at h1 ⊢
    simp only [abs_zero, zero_mul, add_zero, zero_add] at h1 ⊢
    linarith
  · have hδ_pos : 0 < η / |c| := div_pos hη (abs_pos.mpr hc_ne)
    have hmul := h_pos (η / |c|) hδ_pos
    have hcab : |c| * (η / |c|) = η := mul_div_cancel₀ η (abs_pos.mpr hc_ne).ne'
    linarith

/-- **Strong type-2 Wasserstein duality and dual attainment (positive radius `0 < ε`, general
bounded primal)**: when all sample points `ξHat i` lie in `S`, `hw : IsWeightVec w`, `0 < ε`, `f`
is integrable throughout the ball, and the primal supremum `p★` is bounded above, there exists
`lam★ ∈ quadWassersteinDualFeasible S ξHat w f` attaining `p★` with zero duality gap. -/
theorem exists_isLeast_quadWassersteinDualObj_of_pos_of_bddAbove {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 < ε) {f : E → ℝ}
    (hf : ∀ Q ∈ transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
      (finiteProbMeasure ξHat w) ε, Integrable f Q)
    (hbddP : BddAbove ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
        (finiteProbMeasure ξHat w) ε)) :
    ∃ lam : ℝ,
      lam ∈ quadWassersteinDualFeasible S ξHat w f ∧
      IsLeast (quadWassersteinDualObj S ξHat w ε f '' quadWassersteinDualFeasible S ξHat w f)
        (quadWassersteinDualObj S ξHat w ε f lam) ∧
      quadWassersteinDualObj S ξHat w ε f lam =
        sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
          transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
            (finiteProbMeasure ξHat w) ε) := by
  classical
  let P := transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
    (finiteProbMeasure ξHat w) ε
  let pStar : ℝ := sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) '' P)
  obtain ⟨c, d, hcd_ne, hsep⟩ := exists_sep_vector_quadWassersteinDual hξ hw ε hf hbddP
  let v₀ : ℝ := ∑ i, w i * f (ξHat i)
  have hc_nonneg : 0 ≤ c := by
    by_contra hc; push Not at hc
    let t : ℝ := ε + (|d * (pStar - (v₀ - 1))| + 1) / (-c)
    have ht0 : 0 ≤ t := add_nonneg hε.le (div_nonneg (by positivity) (neg_pos.mpr hc).le)
    have hle := hsep (fun _ ↦ 1) (fun i _ ↦ ξHat i) (fun _ _ ↦ 1)
      (fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩) (fun i _ ↦ hξ i) t (v₀ - 1)
      (by simpa using ht0) (by simp [v₀])
    have hneg : c * (t - ε) = -(|d * (pStar - (v₀ - 1))| + 1) := by
      have hsub : t - ε = (|d * (pStar - (v₀ - 1))| + 1) / (-c) := by dsimp [t]; ring
      have hne : c ≠ 0 := hc.ne
      rw [hsub]; field_simp
    linarith [le_abs_self (d * (pStar - (v₀ - 1)))]
  have hd_nonneg : 0 ≤ d := by
    by_contra hd; push Not at hd
    let A : ℝ := c * (0 - ε) + d * pStar
    let v : ℝ := min (v₀ - 1) (-((|A| + 1) / (-d)))
    have hv_lt : v < ∑ i, w i * ∑ _r : Fin 1, (1 : ℝ) * f (ξHat i) := by
      simp only [Fin.sum_univ_one, one_mul]
      exact (min_le_left _ _).trans_lt (sub_one_lt v₀)
    have hle := hsep (fun _ ↦ 1) (fun i _ ↦ ξHat i) (fun _ _ ↦ 1)
      (fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩) (fun i _ ↦ hξ i) 0 v (by simp) hv_lt
    have hdv : -d * v ≤ -(|A| + 1) := by
      have h1 : v ≤ -((|A| + 1) / (-d)) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left h1 (neg_pos.mpr hd).le
      have hne : d ≠ 0 := hd.ne
      have heq : (-d) * (-((|A| + 1) / (-d))) = -(|A| + 1) := by field_simp
      linarith
    have hrew : c * (0 - ε) + d * (pStar - v) = A + (-d) * v := by dsimp [A]; ring
    linarith [le_abs_self A, hrew, hdv, hle]
  have hd_pos : 0 < d := by
    refine lt_of_le_of_ne hd_nonneg fun hd0 ↦ ?_
    have hd_eq : d = 0 := hd0.symm
    have hc_ne : c ≠ 0 := hcd_ne.resolve_right (not_ne_iff.mpr hd_eq)
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg hc_ne.symm
    have hle := hsep (fun _ ↦ 1) (fun i _ ↦ ξHat i) (fun _ _ ↦ 1)
      (fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩) (fun i _ ↦ hξ i) 0 (v₀ - 1)
      (by simp) (by simp [v₀])
    rw [hd_eq, zero_mul, add_zero, zero_sub] at hle
    nlinarith
  let lam : ℝ := c / d
  have hlam : 0 ≤ lam := div_nonneg hc_nonneg hd_pos.le
  have hpointwise : ∀ y : κ → E, (∀ i, y i ∈ S) →
      lam * ε + ∑ i, w i * (f (y i) - lam * ‖y i - ξHat i‖ ^ 2) ≤ pStar := by
    intro y hy
    let t : ℝ := ∑ i, w i * ‖y i - ξHat i‖ ^ 2
    let sumf : ℝ := ∑ i, w i * f (y i)
    have hle_eta : ∀ η : ℝ, 0 < η → 0 ≤ lam * (t - ε) + (pStar - (sumf - η)) := by
      intro η hη
      have h0 := hsep (fun _ ↦ 1) (fun i _ ↦ y i) (fun _ _ ↦ 1)
        (fun _ ↦ ⟨fun _ ↦ zero_le_one, by simp⟩) (fun i _ ↦ hy i) t (sumf - η)
        (by simp [t]) (by simp [sumf, hη])
      have hdiv := mul_nonneg (inv_nonneg.mpr hd_pos.le) h0
      have hne : d ≠ 0 := hd_pos.ne'
      have hrew : d⁻¹ * (c * (t - ε) + d * (pStar - (sumf - η))) =
          lam * (t - ε) + (pStar - (sumf - η)) := by
        dsimp [lam]; field_simp
      rwa [hrew] at hdiv
    have hlim : 0 ≤ lam * (t - ε) + (pStar - sumf) :=
      neg_nonpos.mp (le_of_forall_pos_le_add fun η hη ↦ by linarith [hle_eta η hη])
    have hsum_eq : sumf - lam * t = ∑ i, w i * (f (y i) - lam * ‖y i - ξHat i‖ ^ 2) := by
      simp only [sumf, t, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith [hsum_eq]
  have hbdd_pos : ∀ i, 0 < w i → BddAbove ((fun ξ ↦ f ξ - lam * ‖ξ - ξHat i‖ ^ 2) '' S) := by
    intro i hi_pos
    let rest : ℝ := ∑ j ∈ Finset.univ.erase i, w j * f (ξHat j)
    refine ⟨(pStar - lam * ε - rest) / w i, ?_⟩
    rintro _ ⟨ξ, hξ_mem, rfl⟩
    let y : κ → E := fun j ↦ if j = i then ξ else ξHat j
    have hy : ∀ j, y j ∈ S := fun j ↦ by dsimp [y]; split_ifs <;> [exact hξ_mem; exact hξ j]
    have hsum : ∑ j, w j * (f (y j) - lam * ‖y j - ξHat j‖ ^ 2) =
        w i * (f ξ - lam * ‖ξ - ξHat i‖ ^ 2) + rest := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp [y]
      · exact Finset.sum_congr rfl fun j hj ↦ by simp [y, Finset.ne_of_mem_erase hj]
    have hp := hpointwise y hy
    rw [hsum] at hp
    exact (le_div_iff₀ hi_pos).mpr (by linarith)
  have hlam_mem : lam ∈ quadWassersteinDualFeasible S ξHat w f := ⟨hlam, hbdd_pos⟩
  have hdual_le : quadWassersteinDualObj S ξHat w ε f lam ≤ pStar := by
    rw [quadWassersteinDualObj_apply]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hnear : ∀ i : κ, 0 < w i → ∃ ξ ∈ S,
        sSup ((fun ζ ↦ f ζ - lam * ‖ζ - ξHat i‖ ^ 2) '' S) - η <
          f ξ - lam * ‖ξ - ξHat i‖ ^ 2 := fun i _ ↦ by
      obtain ⟨_, ⟨ξ, hξ_i, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (s := (fun ζ ↦ f ζ - lam * ‖ζ - ξHat i‖ ^ 2) '' S)
          ⟨_, ⟨ξHat i, hξ i, rfl⟩⟩ (sub_lt_self _ hη)
      exact ⟨ξ, hξ_i, hlt⟩
    let y : κ → E := fun i ↦ if hi : 0 < w i then (hnear i hi).choose else ξHat i
    have hy_mem : ∀ i, y i ∈ S := fun i ↦ by
      dsimp [y]
      split_ifs with hi
      · exact (hnear i hi).choose_spec.1
      · exact hξ i
    have hy_le : ∀ i, w i * (sSup ((fun ζ ↦ f ζ - lam * ‖ζ - ξHat i‖ ^ 2) '' S) - η) ≤
        w i * (f (y i) - lam * ‖y i - ξHat i‖ ^ 2) := fun i ↦ by
      by_cases hi : 0 < w i
      · have hy_lt : sSup ((fun ζ ↦ f ζ - lam * ‖ζ - ξHat i‖ ^ 2) '' S) - η <
            f (y i) - lam * ‖y i - ξHat i‖ ^ 2 := by
          simpa [y, hi] using (hnear i hi).choose_spec.2
        exact mul_le_mul_of_nonneg_left hy_lt.le hi.le
      · have hwi0 : w i = 0 := le_antisymm (not_lt.mp hi) (hw.nonneg i)
        simp only [hwi0, zero_mul, le_refl]
    have hp := hpointwise y hy_mem
    have hsum_near : ∑ i, w i * (sSup ((fun ζ ↦ f ζ - lam * ‖ζ - ξHat i‖ ^ 2) '' S) - η) ≤
        ∑ i, w i * (f (y i) - lam * ‖y i - ξHat i‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ hy_le i
    have hsum_split : ∑ i, w i * (sSup ((fun ζ ↦ f ζ - lam * ‖ζ - ξHat i‖ ^ 2) '' S) - η) =
        (∑ i, w i * sSup ((fun ζ ↦ f ζ - lam * ‖ζ - ξHat i‖ ^ 2) '' S)) - η := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.sum_eq_one, one_mul]
    linarith [hsum_split, hsum_near, hp]
  have hpStar_le_of : ∀ {mu : ℝ}, mu ∈ quadWassersteinDualFeasible S ξHat w f →
      pStar ≤ quadWassersteinDualObj S ξHat w ε f mu := fun {mu} hmu ↦
    csSup_le (Set.Nonempty.image _ ⟨_, finiteProbMeasure_center_mem_quadBall hξ hw ε⟩)
      fun _ ⟨Q, hQ, hQeq⟩ ↦
        hQeq ▸ integral_le_quadWassersteinDualObj hw hε.le hQ (hf Q hQ) hmu
  have heq : quadWassersteinDualObj S ξHat w ε f lam = pStar :=
    le_antisymm hdual_le (hpStar_le_of hlam_mem)
  refine ⟨lam, hlam_mem, ⟨⟨lam, hlam_mem, rfl⟩, ?_⟩, heq⟩
  rintro _ ⟨mu, hmu, rfl⟩
  exact heq ▸ hpStar_le_of hmu

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma sSup_integral_neg_eq_neg_sInf_quad {S : Set E} {P₀ : Measure E} {ε : ℝ}
    (f : E → ℝ) :
    sSup ((fun Q ↦ ∫ ξ, -f ξ ∂Q) ''
        transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S P₀ ε) =
      -sInf ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S P₀ ε) := by
  have himg : (fun Q ↦ ∫ ξ, -f ξ ∂Q) ''
      transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S P₀ ε =
      Neg.neg '' ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S P₀ ε) := by
    ext y; simp [integral_neg, neg_eq_iff_eq_neg]
  rw [himg, Set.image_neg_eq_neg, Real.sSup_neg]

/-- **Strong type-2 Wasserstein duality and dual attainment (`0 < ε`, measurable quadratic
growth)**: for any measurable objective `f` with quadratic growth `|f ξ| ≤ C₁ + C₂ * ‖ξ‖ ^ 2` on
`S` and `0 < ε`, dual attainment and zero duality gap hold against
`Optimization.quadWassersteinDualObj`. -/
theorem exists_isLeast_quadWassersteinDualObj_of_pos {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 < ε)
    {f : E → ℝ} (hf_meas : Measurable f) {C₁ C₂ : ℝ}
    (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖ ^ 2) :
    ∃ lam : ℝ,
      lam ∈ quadWassersteinDualFeasible S ξHat w f ∧
      IsLeast (quadWassersteinDualObj S ξHat w ε f '' quadWassersteinDualFeasible S ξHat w f)
        (quadWassersteinDualObj S ξHat w ε f lam) ∧
      quadWassersteinDualObj S ξHat w ε f lam =
        sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
          transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
            (finiteProbMeasure ξHat w) ε) :=
  exists_isLeast_quadWassersteinDualObj_of_pos_of_bddAbove hξ hw hε
    (fun _ hQ ↦ integrable_of_mem_quadTransportBall_of_quadGrowth hw hQ hf_meas hgrowth)
    (bddAbove_integral_quadTransportBall_of_quadGrowth hw hε.le hf_meas hgrowth)

/-- **Strong type-2 Wasserstein duality (`sup = inf`, positive radius `0 < ε`)**. -/
theorem sSup_integral_quadTransportBall_eq_sInf {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 < ε)
    {f : E → ℝ} (hf_meas : Measurable f) {C₁ C₂ : ℝ}
    (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖ ^ 2) :
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
          (finiteProbMeasure ξHat w) ε) =
      sInf (quadWassersteinDualObj S ξHat w ε f '' quadWassersteinDualFeasible S ξHat w f) := by
  obtain ⟨_, _, hleast, heq⟩ :=
    exists_isLeast_quadWassersteinDualObj_of_pos hξ hw hε hf_meas hgrowth
  exact heq.symm.trans hleast.csInf_eq.symm

/-- **Inf–sup minimization form of strong type-2 Wasserstein duality (`0 < ε`)** for expected
profit / utility objectives. -/
theorem sInf_integral_quadTransportBall_eq_sSup {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 < ε)
    {f : E → ℝ} (hf_meas : Measurable f) {C₁ C₂ : ℝ}
    (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖ ^ 2) :
    sInf ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
          (finiteProbMeasure ξHat w) ε) =
      -sInf (quadWassersteinDualObj S ξHat w ε (fun ξ ↦ -f ξ) ''
        quadWassersteinDualFeasible S ξHat w (fun ξ ↦ -f ξ)) := by
  have hsup := sSup_integral_quadTransportBall_eq_sInf hξ hw hε hf_meas.neg
    fun ξ hξ_mem ↦ by simpa [abs_neg] using hgrowth ξ hξ_mem
  simp only [Pi.neg_apply, sSup_integral_neg_eq_neg_sInf_quad] at hsup
  exact neg_eq_iff_eq_neg.mp hsup

/-- **Strong type-2 Wasserstein duality on `ChanceConstrained.wassersteinAmbiguityBall 2`**:
expressing the squared-radius `W_2(P₀, Q) ≤ √ε` ball directly via `wassersteinAmbiguityBall 2`. -/
theorem sSup_integral_quadWassersteinBall_eq_sInf {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} (hε : 0 < ε)
    {f : E → ℝ} (hf_meas : Measurable f) {C₁ C₂ : ℝ}
    (hgrowth : ∀ ξ ∈ S, |f ξ| ≤ C₁ + C₂ * ‖ξ‖ ^ 2) :
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        ChanceConstrained.wassersteinAmbiguityBall 2 S (finiteProbMeasure ξHat w) (Real.sqrt ε)) =
      sInf (quadWassersteinDualObj S ξHat w ε f '' quadWassersteinDualFeasible S ξHat w f) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hball := transportAmbiguityBall_edist_rpow_eq_wassersteinAmbiguityBall
    (Ξ := E) (p := 2) (by norm_num) (by simp) S (finiteProbMeasure ξHat w) hε.le
  rw [h2] at hball
  rw [Real.sqrt_eq_rpow, one_div, ← hball]
  exact sSup_integral_quadTransportBall_eq_sInf hξ hw hε hf_meas hgrowth

/-- **Shadow-cost slope bound**: if `lam` is dual-feasible and attains the worst-case value at
radius `ε ≥ 0`, then every right difference quotient `(v (ε + Δε) - v ε) / Δε` (`Δε > 0`) is
bounded above by `lam`. -/
theorem quadWasserstein_slope_le_of_dual_attained {S : Set E} {ξHat : κ → E}
    (hξ : ∀ i, ξHat i ∈ S) {w : κ → ℝ} (hw : IsWeightVec w) {ε Δε : ℝ} (hε : 0 ≤ ε)
    (hΔ : 0 < Δε) {f : E → ℝ}
    (hf_int : ∀ Q ∈ transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
      (finiteProbMeasure ξHat w) (ε + Δε), Integrable f Q)
    {lam : ℝ} (hlam_mem : lam ∈ quadWassersteinDualFeasible S ξHat w f)
    (hatt : quadWassersteinDualObj S ξHat w ε f lam =
      sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
          (finiteProbMeasure ξHat w) ε)) :
    (sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
          (finiteProbMeasure ξHat w) (ε + Δε)) -
      sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
          (finiteProbMeasure ξHat w) ε)) / Δε ≤ lam := by
  have hsup_le : sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      transportAmbiguityBall (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) S
        (finiteProbMeasure ξHat w) (ε + Δε)) ≤
      quadWassersteinDualObj S ξHat w (ε + Δε) f lam := by
    refine csSup_le (Set.Nonempty.image _
      ⟨_, finiteProbMeasure_center_mem_quadBall hξ hw (ε + Δε)⟩) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact integral_le_quadWassersteinDualObj hw (by linarith) hQ (hf_int Q hQ) hlam_mem
  have hdiff : quadWassersteinDualObj S ξHat w (ε + Δε) f lam -
      quadWassersteinDualObj S ξHat w ε f lam = lam * Δε := by
    simp only [quadWassersteinDualObj_apply]
    ring
  rw [← hatt, div_le_iff₀ hΔ]
  linarith

end StrongDuality

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Active type-2 Wasserstein duality witness on `ℝ`: for `S = Set.Icc (-2 : ℝ) 2`, samples
`![-1, 1]` with weights `![1 / 2, 1 / 2]`, `ε = 1`, and quadratic loss `f ξ = ξ ^ 2`, strong
duality holds with common optimal value `4`, attained by outward transport to `![-2, 2]` and dual
multiplier `lam★ = 2`. -/
theorem quadWasserstein_duality_real_witness :
    let S : Set ℝ := Set.Icc (-2 : ℝ) 2
    let ξHat : Fin 2 → ℝ := ![-1, 1]
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f : ℝ → ℝ := fun ξ ↦ ξ ^ 2
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        transportAmbiguityBall (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) S
          (finiteProbMeasure ξHat w) 1) = 4 ∧
      quadWassersteinDualObj S ξHat w 1 f 2 = 4 := by
  intro S ξHat w f
  have hw : IsWeightVec w := ⟨fun i ↦ by fin_cases i <;> norm_num [w],
    by simp [w, Fin.sum_univ_two]; norm_num⟩
  have hdual : quadWassersteinDualObj S ξHat w 1 f 2 = 4 := by
    rw [quadWassersteinDualObj_apply]
    have hsm1 : sSup ((fun ξ : ℝ ↦ ξ ^ 2 - 2 * ‖ξ - (-1)‖ ^ 2) '' S) = 2 := by
      refine le_antisymm (csSup_le ⟨2, ⟨-2, ⟨by norm_num, by norm_num⟩, by norm_num⟩⟩ ?_)
        (le_csSup ⟨2, ?_⟩ ⟨-2, ⟨by norm_num, by norm_num⟩, by norm_num⟩)
      · rintro _ ⟨ξ, _, rfl⟩
        dsimp only; rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (ξ + 2)]
      · rintro _ ⟨ξ, _, rfl⟩
        dsimp only; rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (ξ + 2)]
    have hs1 : sSup ((fun ξ : ℝ ↦ ξ ^ 2 - 2 * ‖ξ - 1‖ ^ 2) '' S) = 2 := by
      refine le_antisymm (csSup_le ⟨2, ⟨2, ⟨by norm_num, by norm_num⟩, by norm_num⟩⟩ ?_)
        (le_csSup ⟨2, ?_⟩ ⟨2, ⟨by norm_num, by norm_num⟩, by norm_num⟩)
      · rintro _ ⟨ξ, _, rfl⟩
        dsimp only; rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (ξ - 2)]
      · rintro _ ⟨ξ, _, rfl⟩
        dsimp only; rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (ξ - 2)]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ξHat, w]
    rw [hsm1, hs1]
    norm_num
  have hmem2 : (2 : ℝ) ∈ quadWassersteinDualFeasible S ξHat w f :=
    ⟨by norm_num, fun i _ ↦ bddAbove_sub_mul_norm_sq_of_quadGrowth (C₁ := 0) (C₂ := 1)
      (fun ξ _ ↦ by
        dsimp [f]
        simp only [sq_abs]
        linarith [sq_nonneg ξ])
      (by norm_num) (by norm_num) i⟩
  have hξ : ∀ i, ξHat i ∈ S := fun i ↦ by fin_cases i <;> norm_num [ξHat, S]
  have hle : sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      transportAmbiguityBall (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) S
        (finiteProbMeasure ξHat w) 1) ≤ 4 := by
    rw [← hdual]
    refine csSup_le (Set.Nonempty.image _
      ⟨_, finiteProbMeasure_center_mem_quadBall hξ hw 1⟩) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact integral_le_quadWassersteinDualObj hw zero_le_one hQ
      (integrable_of_mem_quadTransportBall_of_quadGrowth (C₁ := 0) (C₂ := 1) (f := f) hw hQ
        (measurable_id.pow_const 2)
        fun ξ _ ↦ by dsimp [f]; rw [abs_of_nonneg (sq_nonneg ξ)]; simp)
      hmem2
  let target : Fin 2 → ℝ := ![-2, 2]
  let Q₁ : Measure ℝ := finiteProbMeasure target w
  have hQ₁_mem : Q₁ ∈ transportAmbiguityBall (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) S
      (finiteProbMeasure ξHat w) 1 := by
    have hprob : IsProbabilityMeasure Q₁ := isProbabilityMeasure_finiteProbMeasure _ hw
    have hsupp : Q₁ Sᶜ = 0 := by
      rw [finiteProbMeasure_apply_of_measurableSingletonClass]
      simp [Fin.sum_univ_two, Set.indicator_of_notMem, S, target]
    refine ⟨hprob, hsupp, ?_⟩
    let W : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then w i else 0
    have hW : IsDiscreteCoupling w w W := isDiscreteCoupling_diag hw.nonneg
    have hπ := isCoupling_discreteCouplingMeasure ξHat target hW
    refine (TauCeti.transportCost_le_lintegral hπ
      (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))).trans ?_
    rw [lintegral_discreteCouplingMeasure]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, W, w,
      ξHat, target, ↓reduceIte, edist_dist, Real.dist_eq]
    norm_num
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hbddP := bddAbove_integral_quadTransportBall_of_quadGrowth (S := S) (ξHat := ξHat)
    (ε := (1 : ℝ)) (C₁ := 0) (C₂ := 1) (f := f) hw zero_le_one (measurable_id.pow_const 2)
    fun ξ _ ↦ by dsimp [f]; rw [abs_of_nonneg (sq_nonneg ξ)]; simp
  have hge : 4 ≤ sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      transportAmbiguityBall (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) S
        (finiteProbMeasure ξHat w) 1) := by
    have hdir := le_csSup hbddP ⟨Q₁, hQ₁_mem, rfl⟩
    have hQ₁_int : ∫ ξ, f ξ ∂Q₁ = 4 := by
      dsimp only [Q₁]
      rw [integral_finiteProbMeasure _ hw.nonneg]
      simp [w, f, target, Fin.sum_univ_two]
      norm_num
    linarith [hdir, hQ₁_int]
  exact ⟨le_antisymm hle hge, hdual⟩

/-- Threshold sharpness witness on `Set.univ : Set ℝ`: for `f ξ = 2 * ξ ^ 2`, `ξHat = ![0]`,
`w = ![1]`, and `ε = 1 / 4`, the dual multiplier `lam = 2` attains strong duality with value
`1 / 2`, whereas `lam = 1` lies strictly outside `quadWassersteinDualFeasible`. -/
theorem quadWasserstein_duality_univ_threshold_witness :
    let ξHat : Fin 1 → ℝ := ![0]
    let w : Fin 1 → ℝ := ![1]
    let f : ℝ → ℝ := fun ξ ↦ 2 * ξ ^ 2
    sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
        transportAmbiguityBall (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) Set.univ
          (finiteProbMeasure ξHat w) (1 / 4)) = 1 / 2 ∧
      (2 : ℝ) ∈ quadWassersteinDualFeasible Set.univ ξHat w f ∧
      (1 : ℝ) ∉ quadWassersteinDualFeasible Set.univ ξHat w f := by
  intro ξHat w f
  have hw : IsWeightVec w := ⟨fun _ ↦ by simp [w], by simp [w]⟩
  have hmem2 : (2 : ℝ) ∈ quadWassersteinDualFeasible Set.univ ξHat w f := by
    refine ⟨by norm_num, fun i _ ↦ ⟨0, ?_⟩⟩
    rintro _ ⟨ξ, _, rfl⟩
    fin_cases i
    dsimp [f, ξHat]
    simp only [sq_abs, sub_zero, sub_self, le_refl]
  have hnot1 : (1 : ℝ) ∉ quadWassersteinDualFeasible Set.univ ξHat w f := by
    rintro ⟨_, hbdd⟩
    obtain ⟨M, hM⟩ := hbdd 0 (by simp [w])
    have hpt := hM ⟨|M| + 1, Set.mem_univ _, rfl⟩
    dsimp [f, ξHat] at hpt
    simp only [sub_zero, one_mul, sq_abs] at hpt
    have hsq : (|M| + 1) ^ 2 = M ^ 2 + 2 * |M| + 1 := by
      have : |M| ^ 2 = M ^ 2 := sq_abs M
      nlinarith
    have hge_M : M + 1 ≤ (|M| + 1) ^ 2 := by
      nlinarith [le_abs_self M, abs_nonneg M, sq_nonneg M]
    linarith
  have hdual2 : quadWassersteinDualObj Set.univ ξHat w (1 / 4) f 2 = 1 / 2 := by
    rw [quadWassersteinDualObj_apply]
    have hsup0 : sSup ((fun ξ : ℝ ↦ f ξ - 2 * ‖ξ - 0‖ ^ 2) '' Set.univ) = 0 := by
      have hset : (fun ξ : ℝ ↦ f ξ - 2 * ‖ξ - 0‖ ^ 2) '' (Set.univ : Set ℝ) = {0} := by
        ext y
        simp [f, Real.norm_eq_abs, sq_abs]
      rw [hset, csSup_singleton]
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, ξHat, w, hsup0]
    norm_num
  have hle : sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      transportAmbiguityBall (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) Set.univ
        (finiteProbMeasure ξHat w) (1 / 4)) ≤ 1 / 2 := by
    rw [← hdual2]
    refine csSup_le (Set.Nonempty.image _
      ⟨_, finiteProbMeasure_center_mem_quadBall (fun _ ↦ Set.mem_univ _) hw (1 / 4)⟩) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact integral_le_quadWassersteinDualObj hw (by norm_num) hQ
      (integrable_of_mem_quadTransportBall_of_quadGrowth (C₁ := 0) (C₂ := 2) (f := f) hw hQ
        (measurable_const.mul (measurable_id.pow_const 2))
        fun ξ _ ↦ by
          dsimp [f]
          rw [abs_of_nonneg (by positivity : 0 ≤ 2 * ξ ^ 2), zero_add]
          simp only [sq_abs, le_refl])
      hmem2
  let target : Fin 1 → ℝ := ![1 / 2]
  let Q₁ : Measure ℝ := finiteProbMeasure target w
  have hQ₁_mem : Q₁ ∈ transportAmbiguityBall (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) Set.univ
      (finiteProbMeasure ξHat w) (1 / 4) := by
    refine ⟨isProbabilityMeasure_finiteProbMeasure _ hw, by simp, ?_⟩
    let W : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    have hW : IsDiscreteCoupling w w W := ⟨fun _ _ ↦ zero_le_one, by simp [w, W], by simp [w, W]⟩
    have hπ := isCoupling_discreteCouplingMeasure ξHat target hW
    refine (TauCeti.transportCost_le_lintegral hπ
      (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))).trans ?_
    rw [lintegral_discreteCouplingMeasure]
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, W, ξHat, target,
      edist_dist, Real.dist_eq]
    rw [ENNReal.ofReal_one, one_mul]
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by norm_num [abs_of_neg])
  have hbddP := bddAbove_integral_quadTransportBall_of_quadGrowth (S := Set.univ) (ξHat := ξHat)
    (ε := (1 / 4 : ℝ)) (C₁ := 0) (C₂ := 2) (f := f) hw (by norm_num)
    (measurable_const.mul (measurable_id.pow_const 2))
    fun ξ _ ↦ by
      dsimp [f]
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * ξ ^ 2), zero_add]
      simp only [sq_abs, le_refl]
  have hge : 1 / 2 ≤ sSup ((fun Q ↦ ∫ ξ, f ξ ∂Q) ''
      transportAmbiguityBall (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) Set.univ
        (finiteProbMeasure ξHat w) (1 / 4)) := by
    have hdir := le_csSup hbddP ⟨Q₁, hQ₁_mem, rfl⟩
    have hQ₁_int : ∫ ξ, f ξ ∂Q₁ = 1 / 2 := by
      dsimp only [Q₁]
      rw [integral_finiteProbMeasure _ hw.nonneg]
      simp [w, f, target]
      norm_num
    linarith [hdir, hQ₁_int]
  exact ⟨le_antisymm hle hge, hmem2, hnot1⟩

end Witnesses

end Optimization
