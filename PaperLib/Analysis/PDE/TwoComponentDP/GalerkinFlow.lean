/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.TwoComponentDP.TameEnergy
public import PaperLib.Analysis.ODE.NonautonomousFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two-Component Degasperis–Procesi System: Band-Limited Galerkin Flow and Tame Energy Bootstrap

Construction of the band-limited Galerkin ODE flow on `H³(ℝ) × H²(ℝ)` via `ODE.nonautFlow` and
radial cutoff, proof of invariance of the band-limited frequency subspace, first-exit-time
bootstrap eliminating the radial cutoff on short intervals around `t₀`, and the resulting
unmodified Galerkin ODE, integral identity, and two-sided tame `H³ × H²` energy estimates —
all proved under standard Lean axioms.

## Main declarations

* `PaperLib.PDE.TwoComponentDP.DPState`: product Sobolev state space `RealHk 3 × RealHk 2`.
* `PaperLib.PDE.TwoComponentDP.localRadius`, `PaperLib.PDE.TwoComponentDP.localHalfWidth`: explicit
  cutoff radius and uniform local existence half-width determined by `‖u₀‖_{H³}² + ‖ρ₀‖_{H²}²`.
* `PaperLib.PDE.TwoComponentDP.galerkinVecField`,
  `PaperLib.PDE.TwoComponentDP.exists_lip_galerkinVecField`,
  `PaperLib.PDE.TwoComponentDP.continuous_galerkinVecField`: radially truncated band-limited
  Galerkin vector field and its global Lipschitz continuity.
* `PaperLib.PDE.TwoComponentDP.galerkinFlow`, `PaperLib.PDE.TwoComponentDP.freqProj_galerkinFlow`:
  Galerkin ODE flow on `[a, b]` and invariance of the frequency-projected subspace `P_R H³ × P_R
  H²`.
* `PaperLib.PDE.TwoComponentDP.hasDerivWithinAt_norm_sq_add_norm_sq`: differentiation formula for
  the `H³(ℝ) × H²(ℝ)` energy functional.
* `PaperLib.PDE.TwoComponentDP.norm_galerkinFlow_lt_localRadius`,
  `PaperLib.PDE.TwoComponentDP.hasDerivWithinAt_galerkinFlow_unmodified`,
  `PaperLib.PDE.TwoComponentDP.galerkinFlow_energy_le_tame`,
  `PaperLib.PDE.TwoComponentDP.galerkinFlow_energy_le_two_mul`,
  `PaperLib.PDE.TwoComponentDP.galerkinFlow_integral_eq`: first-exit-time cutoff elimination,
  unmodified Galerkin ODE, two-sided tame energy bound, uniform factor-of-2 energy bound, and
  integral formulation.

## Formalization notes

None.

## References

* Jinlu Li, Min Li, Weipeng Zhu, *Ill-posedness for the two component Degasperis-Procesi
  equation in critical Besov space*, arXiv:2204.14151 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open PDE.TwoComponentDP

namespace PaperLib.PDE.TwoComponentDP

open Filter Function MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Real Topology

/-! ### 1. State Space, Cutoff Radius, Half-Width, and Truncated Galerkin Vector Field -/

/-- State space `H³(ℝ) × H²(ℝ)` for the two-component Degasperis–Procesi Galerkin system. -/
abbrev DPState : Type := RealHk 3 × RealHk 2

/-- Explicit radial cutoff threshold `2 √(‖u₀‖² + ‖ρ₀‖² + 1) + 1` for initial data `(u₀, ρ₀)`. -/
def localRadius (u₀ : RealHk 3) (ρ₀ : RealHk 2) : ℝ :=
  2 * Real.sqrt (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2 + 1) + 1

/-- Defining formula for `localRadius`. -/
theorem localRadius_def (u₀ : RealHk 3) (ρ₀ : RealHk 2) :
    localRadius u₀ ρ₀ = 2 * Real.sqrt (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2 + 1) + 1 := by
  simp only [localRadius]

/-- Lower bound `3 ≤ localRadius u₀ ρ₀`. -/
theorem three_le_localRadius (u₀ : RealHk 3) (ρ₀ : RealHk 2) :
    3 ≤ localRadius u₀ ρ₀ := by
  rw [localRadius_def]
  have h1 : (1 : ℝ) ≤ Real.sqrt (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2 + 1) := by
    have hge : (1 : ℝ) ≤ ‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2 + 1 := by
      nlinarith [sq_nonneg ‖u₀‖, sq_nonneg ‖ρ₀‖]
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hge
  linarith

/-- Strict positivity `0 < localRadius u₀ ρ₀`. -/
theorem localRadius_pos (u₀ : RealHk 3) (ρ₀ : RealHk 2) :
    0 < localRadius u₀ ρ₀ :=
  lt_of_lt_of_le (by norm_num) (three_le_localRadius u₀ ρ₀)

/-- Any state `(u, ρ)` whose squared energy is at most twice the initial squared energy lies
strictly inside the open ball of radius `localRadius u₀ ρ₀`. -/
theorem lt_localRadius_of_sq_add_sq_le {u₀ u : RealHk 3} {ρ₀ ρ : RealHk 2}
    (h : ‖u‖ ^ 2 + ‖ρ‖ ^ 2 ≤ 2 * (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2)) :
    ‖(u, ρ)‖ < localRadius u₀ ρ₀ := by
  rw [localRadius_def, Prod.norm_def]
  have hsq : (max ‖u‖ ‖ρ‖) ^ 2 ≤ 4 * (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2 + 1) := by
    rcases le_total ‖u‖ ‖ρ‖ with hle | hle
    · rw [max_eq_right hle]
      nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖u₀‖, sq_nonneg ‖ρ₀‖]
    · rw [max_eq_left hle]
      nlinarith [sq_nonneg ‖ρ‖, sq_nonneg ‖u₀‖, sq_nonneg ‖ρ₀‖]
  have hnn : 0 ≤ ‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2 + 1 := by positivity
  have hle_sqrt : max ‖u‖ ‖ρ‖ ≤ 2 * Real.sqrt (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2 + 1) := by
    have hsq2 : (2 * Real.sqrt (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2 + 1)) ^ 2 =
        4 * (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2 + 1) := by
      rw [mul_pow, Real.sq_sqrt hnn]
      ring
    have hrhs_nn : 0 ≤ 2 * Real.sqrt (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2 + 1) := by positivity
    have hmax_nn : 0 ≤ max ‖u‖ ‖ρ‖ := le_trans (norm_nonneg u) (le_max_left ‖u‖ ‖ρ‖)
    nlinarith
  linarith

/-- Uniform local time half-width `1 / (12 * tameEnergyConst * localRadius u₀ ρ₀)`. -/
def localHalfWidth (u₀ : RealHk 3) (ρ₀ : RealHk 2) : ℝ :=
  1 / (12 * tameEnergyConst * localRadius u₀ ρ₀)

/-- Defining formula for `localHalfWidth`. -/
theorem localHalfWidth_def (u₀ : RealHk 3) (ρ₀ : RealHk 2) :
    localHalfWidth u₀ ρ₀ = 1 / (12 * tameEnergyConst * localRadius u₀ ρ₀) := by
  simp only [localHalfWidth]

/-- Strict positivity `0 < localHalfWidth u₀ ρ₀`. -/
theorem localHalfWidth_pos (u₀ : RealHk 3) (ρ₀ : RealHk 2) :
    0 < localHalfWidth u₀ ρ₀ := by
  rw [localHalfWidth_def, tameEnergyConst_def]
  have hR := localRadius_pos u₀ ρ₀
  positivity

/-- Monotonicity: larger initial `H³ × H²` energy gives a smaller or equal `localHalfWidth`. -/
theorem localHalfWidth_antitone {u₁ u₂ : RealHk 3} {ρ₁ ρ₂ : RealHk 2}
    (h : ‖u₁‖ ^ 2 + ‖ρ₁‖ ^ 2 ≤ ‖u₂‖ ^ 2 + ‖ρ₂‖ ^ 2) :
    localHalfWidth u₂ ρ₂ ≤ localHalfWidth u₁ ρ₁ := by
  rw [localHalfWidth_def, localHalfWidth_def]
  have hC : (0 : ℝ) < tameEnergyConst := by rw [tameEnergyConst_def]; norm_num
  have hR1 : 0 < localRadius u₁ ρ₁ := localRadius_pos u₁ ρ₁
  have hR_le : localRadius u₁ ρ₁ ≤ localRadius u₂ ρ₂ := by
    rw [localRadius_def, localRadius_def]
    have hsqrt : Real.sqrt (‖u₁‖ ^ 2 + ‖ρ₁‖ ^ 2 + 1) ≤ Real.sqrt (‖u₂‖ ^ 2 + ‖ρ₂‖ ^ 2 + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- Radially truncated band-limited Galerkin vector field on `DPState`. -/
def galerkinVecField (R B : ℝ) (z : DPState) : DPState :=
  let z' := radialCutoff B z
  (freqProj R 2 3 (dpRhsU z'.1 z'.2), freqProj R 1 2 (dpRhsRho z'.1 z'.2))

/-- Defining formula for `galerkinVecField`. -/
theorem galerkinVecField_def (R B : ℝ) (z : DPState) :
    galerkinVecField R B z =
      (freqProj R 2 3 (dpRhsU (radialCutoff B z).1 (radialCutoff B z).2),
        freqProj R 1 2 (dpRhsRho (radialCutoff B z).1 (radialCutoff B z).2)) := by
  simp only [galerkinVecField]

/-- On the closed ball `‖z‖ ≤ B`, `galerkinVecField R B z` agrees with the unmodified band-limited
Galerkin vector field. -/
theorem galerkinVecField_eq_of_norm_le {R B : ℝ} {z : DPState} (hz : ‖z‖ ≤ B) :
    galerkinVecField R B z =
      (freqProj R 2 3 (dpRhsU z.1 z.2), freqProj R 1 2 (dpRhsRho z.1 z.2)) := by
  rw [galerkinVecField_def, radialCutoff_eq_self hz]

/-- Global Lipschitz estimate for `galerkinVecField R B` on `DPState` (`0 ≤ B`). -/
theorem exists_lip_galerkinVecField (R B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, ∀ z₁ z₂ : DPState,
      ‖galerkinVecField R B z₁ - galerkinVecField R B z₂‖ ≤ K * ‖z₁ - z₂‖ := by
  refine ⟨1600 * B * max ‖freqProj R 2 3‖ ‖freqProj R 1 2‖, fun z₁ z₂ ↦ ?_⟩
  set w₁ : DPState := radialCutoff B z₁
  set w₂ : DPState := radialCutoff B z₂
  have hw₁ : ‖w₁‖ ≤ B := norm_radialCutoff_le hB z₁
  have hw₂ : ‖w₂‖ ≤ B := norm_radialCutoff_le hB z₂
  have hw_sub : ‖w₁ - w₂‖ ≤ 2 * ‖z₁ - z₂‖ := norm_radialCutoff_sub_le hB z₁ z₂
  have hsum : ‖w₁.1‖ + ‖w₂.1‖ + ‖w₁.2‖ + ‖w₂.2‖ ≤ 4 * B := by
    have h1 : ‖w₁.1‖ ≤ B := (le_max_left ‖w₁.1‖ ‖w₁.2‖).trans hw₁
    have h2 : ‖w₁.2‖ ≤ B := (le_max_right ‖w₁.1‖ ‖w₁.2‖).trans hw₁
    have h3 : ‖w₂.1‖ ≤ B := (le_max_left ‖w₂.1‖ ‖w₂.2‖).trans hw₂
    have h4 : ‖w₂.2‖ ≤ B := (le_max_right ‖w₂.1‖ ‖w₂.2‖).trans hw₂
    linarith
  have hdiff : ‖w₁.1 - w₂.1‖ + ‖w₁.2 - w₂.2‖ ≤ 4 * ‖z₁ - z₂‖ := by
    have h1 : ‖w₁.1 - w₂.1‖ ≤ ‖w₁ - w₂‖ := le_max_left _ _
    have h2 : ‖w₁.2 - w₂.2‖ ≤ ‖w₁ - w₂‖ := le_max_right _ _
    linarith
  have hquad : 100 * (‖w₁.1‖ + ‖w₂.1‖ + ‖w₁.2‖ + ‖w₂.2‖) * (‖w₁.1 - w₂.1‖ + ‖w₁.2 - w₂.2‖) ≤
      1600 * B * ‖z₁ - z₂‖ := by
    have hmul := mul_le_mul hsum hdiff (by positivity) (by positivity)
    linarith
  set M : ℝ := max ‖freqProj R 2 3‖ ‖freqProj R 1 2‖
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have hc1 : ‖freqProj R 2 3 (dpRhsU w₁.1 w₁.2) - freqProj R 2 3 (dpRhsU w₂.1 w₂.2)‖ ≤
      1600 * B * M * ‖z₁ - z₂‖ := by
    rw [← map_sub]
    have h1 := (freqProj R 2 3).le_opNorm (dpRhsU w₁.1 w₁.2 - dpRhsU w₂.1 w₂.2)
    have h2 := (norm_dpRhsU_sub_le w₁.1 w₂.1 w₁.2 w₂.2).trans hquad
    have h3 : ‖freqProj R 2 3‖ * ‖dpRhsU w₁.1 w₁.2 - dpRhsU w₂.1 w₂.2‖ ≤
        M * (1600 * B * ‖z₁ - z₂‖) :=
      mul_le_mul (le_max_left _ _) h2 (norm_nonneg _) hM_nn
    linarith
  have hc2 : ‖freqProj R 1 2 (dpRhsRho w₁.1 w₁.2) - freqProj R 1 2 (dpRhsRho w₂.1 w₂.2)‖ ≤
      1600 * B * M * ‖z₁ - z₂‖ := by
    rw [← map_sub]
    have h1 := (freqProj R 1 2).le_opNorm (dpRhsRho w₁.1 w₁.2 - dpRhsRho w₂.1 w₂.2)
    have h2 := (norm_dpRhsRho_sub_le w₁.1 w₂.1 w₁.2 w₂.2).trans hquad
    have h3 : ‖freqProj R 1 2‖ * ‖dpRhsRho w₁.1 w₁.2 - dpRhsRho w₂.1 w₂.2‖ ≤
        M * (1600 * B * ‖z₁ - z₂‖) :=
      mul_le_mul (le_max_right _ _) h2 (norm_nonneg _) hM_nn
    linarith
  rw [galerkinVecField_def, galerkinVecField_def, Prod.norm_def]
  exact max_le hc1 hc2

/-- Global continuity of `galerkinVecField R B` on `DPState` (`0 ≤ B`). -/
theorem continuous_galerkinVecField (R B : ℝ) (hB : 0 ≤ B) :
    Continuous (galerkinVecField R B) := by
  obtain ⟨K, hK⟩ := exists_lip_galerkinVecField R B hB
  let Knn : NNReal := Real.toNNReal (max K 0)
  have hlip : LipschitzWith Knn (galerkinVecField R B) :=
    LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right K 0)]
      exact (hK z₁ z₂).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))
  exact hlip.continuous

/-! ### 2. Band-Limited Galerkin Flow via `ODE.nonautFlow` -/

/-- Band-limited Galerkin ODE flow on `[a, b]` starting at `(P_R u₀, P_R ρ₀)` at time `t₀`. -/
def galerkinFlow (R B a b t₀ : ℝ) (u₀ : RealHk 3) (ρ₀ : RealHk 2) : ℝ → DPState :=
  ODE.nonautFlow (fun _ z ↦ galerkinVecField R B z) a b t₀ (freqProj R 3 3 u₀, freqProj R 2 2 ρ₀)

/-- Defining formula for `galerkinFlow`. -/
theorem galerkinFlow_def (R B a b t₀ : ℝ) (u₀ : RealHk 3) (ρ₀ : RealHk 2) :
    galerkinFlow R B a b t₀ u₀ ρ₀ =
      ODE.nonautFlow (fun _ z ↦ galerkinVecField R B z) a b t₀
        (freqProj R 3 3 u₀, freqProj R 2 2 ρ₀) := by
  simp only [galerkinFlow]

/-- Initial condition for `galerkinFlow` at `t₀ ∈ [a, b]`. -/
@[simp, grind =]
theorem galerkinFlow_init {R B a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (u₀ : RealHk 3) (ρ₀ : RealHk 2) :
    galerkinFlow R B a b t₀ u₀ ρ₀ t₀ = (freqProj R 3 3 u₀, freqProj R 2 2 ρ₀) := by
  rw [galerkinFlow_def]
  exact ODE.nonautFlow_init _ ht₀ _

private lemma continuousOn_uncurry_galerkinVecField (R B a b : ℝ) (hB : 0 ≤ B) :
    ContinuousOn (uncurry (fun (_ : ℝ) (z : DPState) ↦ galerkinVecField R B z))
      (Set.Icc a b ×ˢ Set.univ) :=
  ((continuous_galerkinVecField R B hB).comp continuous_snd).continuousOn

/-- Continuity of `galerkinFlow R B a b t₀ u₀ ρ₀` on `[a, b]`. -/
theorem continuousOn_galerkinFlow {R B a b t₀ : ℝ} (hB : 0 ≤ B) (ht₀ : t₀ ∈ Set.Icc a b)
    (u₀ : RealHk 3) (ρ₀ : RealHk 2) :
    ContinuousOn (galerkinFlow R B a b t₀ u₀ ρ₀) (Set.Icc a b) := by
  obtain ⟨K, hK⟩ := exists_lip_galerkinVecField R B hB
  rw [galerkinFlow_def]
  exact ODE.continuousOn_nonautFlow ht₀ (continuousOn_uncurry_galerkinVecField R B a b hB)
    (fun _ _ x y ↦ hK x y) _

/-- Within-interval derivative of `galerkinFlow R B a b t₀ u₀ ρ₀` at every `t ∈ [a, b]`. -/
theorem hasDerivWithinAt_galerkinFlow {R B a b t₀ : ℝ} (hB : 0 ≤ B) (ht₀ : t₀ ∈ Set.Icc a b)
    (u₀ : RealHk 3) (ρ₀ : RealHk 2) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (galerkinFlow R B a b t₀ u₀ ρ₀)
      (galerkinVecField R B (galerkinFlow R B a b t₀ u₀ ρ₀ t)) (Set.Icc a b) t := by
  obtain ⟨K, hK⟩ := exists_lip_galerkinVecField R B hB
  rw [galerkinFlow_def]
  exact ODE.hasDerivWithinAt_nonautFlow ht₀ (continuousOn_uncurry_galerkinVecField R B a b hB)
    (fun _ _ x y ↦ hK x y) _ ht

private lemma eq_zero_of_hasDerivWithinAt_zero_on_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b) {w : ℝ → E}
    (hw₀ : w t₀ = 0) (hw' : ∀ s ∈ Set.Icc a b, HasDerivWithinAt w 0 (Set.Icc a b) s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : w t = 0 := by
  rcases eq_or_lt_of_le (ht₀.1.trans ht₀.2) with rfl | hab
  · have ht_eq : t = a := le_antisymm ht.2 ht.1
    have ht₀_eq : t₀ = a := le_antisymm ht₀.2 ht₀.1
    rw [ht_eq, ← ht₀_eq, hw₀]
  · have hfderiv : ∀ s ∈ Set.Icc a b, fderivWithin ℝ w (Set.Icc a b) s = 0 := fun s hs ↦ by
      rw [(hw' s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab s hs)]
      ext
      simp
    have hdiff : ∀ s ∈ Set.Icc a b, DifferentiableWithinAt ℝ w (Set.Icc a b) s :=
      fun s hs ↦ (hw' s hs).differentiableWithinAt
    rw [(convex_Icc a b).is_const_of_fderivWithin_eq_zero hdiff hfderiv ht ht₀, hw₀]

/-- **Band-limitedness invariance**: for every `t ∈ [a, b]`, `galerkinFlow R B a b t₀ u₀ ρ₀ t`
remains in the frequency-projected subspace `P_R H³(ℝ) × P_R H²(ℝ)`. -/
theorem freqProj_galerkinFlow {R B a b t₀ : ℝ} (hB : 0 ≤ B) (ht₀ : t₀ ∈ Set.Icc a b)
    (u₀ : RealHk 3) (ρ₀ : RealHk 2) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    freqProj R 3 3 (galerkinFlow R B a b t₀ u₀ ρ₀ t).1 =
        (galerkinFlow R B a b t₀ u₀ ρ₀ t).1 ∧
      freqProj R 2 2 (galerkinFlow R B a b t₀ u₀ ρ₀ t).2 =
        (galerkinFlow R B a b t₀ u₀ ρ₀ t).2 := by
  set z := galerkinFlow R B a b t₀ u₀ ρ₀
  have h1 : freqProj R 3 3 (z t).1 - (z t).1 = 0 := by
    refine eq_zero_of_hasDerivWithinAt_zero_on_Icc
      (w := fun τ ↦ freqProj R 3 3 (z τ).1 - (z τ).1) ht₀ ?_ (fun s hs ↦ ?_) ht
    · dsimp only [z]
      rw [galerkinFlow_init ht₀ u₀ ρ₀, freqProj_idem, sub_self]
    · have hz := hasDerivWithinAt_galerkinFlow (R := R) hB ht₀ u₀ ρ₀ hs
      have hfst : HasDerivWithinAt (fun τ ↦ (z τ).1) (galerkinVecField R B (z s)).1
          (Set.Icc a b) s :=
        (ContinuousLinearMap.fst ℝ (RealHk 3) (RealHk 2)).hasFDerivAt.comp_hasDerivWithinAt s hz
      have hproj : HasDerivWithinAt (fun τ ↦ freqProj R 3 3 (z τ).1)
          (freqProj R 3 3 (galerkinVecField R B (z s)).1) (Set.Icc a b) s :=
        (freqProj R 3 3).hasFDerivAt.comp_hasDerivWithinAt s hfst
      have hsub := hproj.sub hfst
      have hid : freqProj R 3 3 (galerkinVecField R B (z s)).1 -
          (galerkinVecField R B (z s)).1 = 0 := by
        rw [galerkinVecField_def, freqProj_freqProj, min_self, sub_self]
      rwa [hid] at hsub
  have h2 : freqProj R 2 2 (z t).2 - (z t).2 = 0 := by
    refine eq_zero_of_hasDerivWithinAt_zero_on_Icc
      (w := fun τ ↦ freqProj R 2 2 (z τ).2 - (z τ).2) ht₀ ?_ (fun s hs ↦ ?_) ht
    · dsimp only [z]
      rw [galerkinFlow_init ht₀ u₀ ρ₀, freqProj_idem, sub_self]
    · have hz := hasDerivWithinAt_galerkinFlow (R := R) hB ht₀ u₀ ρ₀ hs
      have hsnd : HasDerivWithinAt (fun τ ↦ (z τ).2) (galerkinVecField R B (z s)).2
          (Set.Icc a b) s :=
        (ContinuousLinearMap.snd ℝ (RealHk 3) (RealHk 2)).hasFDerivAt.comp_hasDerivWithinAt s hz
      have hproj : HasDerivWithinAt (fun τ ↦ freqProj R 2 2 (z τ).2)
          (freqProj R 2 2 (galerkinVecField R B (z s)).2) (Set.Icc a b) s :=
        (freqProj R 2 2).hasFDerivAt.comp_hasDerivWithinAt s hsnd
      have hsub := hproj.sub hsnd
      have hid : freqProj R 2 2 (galerkinVecField R B (z s)).2 -
          (galerkinVecField R B (z s)).2 = 0 := by
        rw [galerkinVecField_def, freqProj_freqProj, min_self, sub_self]
      rwa [hid] at hsub
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

/-! ### 3. Energy Derivative, First-Exit Bootstrap, Unmodified ODE, and Tame Energy Bound -/

private lemma hasDerivWithinAt_realHk_norm_sq (k : ℕ) {f : ℝ → RealHk k} {f' : RealHk k}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun τ ↦ ‖f τ‖ ^ 2) (2 * ⟪hkEmbed k (f t), hkEmbed k f'⟫_ℝ) s t := by
  have hemb : HasDerivWithinAt (fun τ ↦ hkEmbed k (f τ)) (hkEmbed k f') s t :=
    (hkEmbed k).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hf
  have hinner := hemb.inner ℝ hemb
  have hfun : (fun τ ↦ ‖f τ‖ ^ 2) = fun τ ↦ ⟪hkEmbed k (f τ), hkEmbed k (f τ)⟫_ℝ := by
    ext τ
    rw [real_inner_self_eq_norm_sq, (hkEmbed k).norm_map]
  rw [hfun]
  refine hinner.congr_deriv ?_
  rw [real_inner_comm (hkEmbed k f') (hkEmbed k (f t))]
  ring

/-- Derivative of the `H³(ℝ) × H²(ℝ)` squared energy functional along differentiable curves. -/
theorem hasDerivWithinAt_norm_sq_add_norm_sq {u : ℝ → RealHk 3} {ρ : ℝ → RealHk 2}
    {u' : RealHk 3} {ρ' : RealHk 2} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u u' s t) (hρ : HasDerivWithinAt ρ ρ' s t) :
    HasDerivWithinAt (fun τ ↦ ‖u τ‖ ^ 2 + ‖ρ τ‖ ^ 2)
      (2 * (⟪hkEmbed 3 (u t), hkEmbed 3 u'⟫_ℝ + ⟪hkEmbed 2 (ρ t), hkEmbed 2 ρ'⟫_ℝ)) s t := by
  have hsum := (hasDerivWithinAt_realHk_norm_sq 3 hu).add (hasDerivWithinAt_realHk_norm_sq 2 hρ)
  exact hsum.congr_deriv (by ring)

private lemma w1Infty_add_lInfty_le_three_norm (z : DPState) :
    w1InftyNormH3 z.1 + lInftyNormHk (Nat.le_succ 1) z.2 ≤ 3 * ‖z‖ := by
  rw [w1InftyNormH3_def]
  have h1 : lInftyNormHk (Nat.one_le_of_lt (Nat.succ_pos 2)) z.1 ≤ ‖z.1‖ :=
    lInftyNormHk_le_norm _ z.1
  have h2 : lInftyNormHk (Nat.le_succ 1) (TauCeti.wkpDeriv1D 2 z.1) ≤ ‖z.1‖ :=
    (lInftyNormHk_le_norm _ _).trans (TauCeti.norm_wkpDeriv1D_le 2 z.1)
  have h3 : lInftyNormHk (Nat.le_succ 1) z.2 ≤ ‖z.2‖ :=
    lInftyNormHk_le_norm _ z.2
  have hz1 : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
  have hz2 : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
  linarith

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma galerkinFlow_energy_init_le (R B a b t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc a b)
    (u₀ : RealHk 3) (ρ₀ : RealHk 2) :
    ‖(galerkinFlow R B a b t₀ u₀ ρ₀ t₀).1‖ ^ 2 + ‖(galerkinFlow R B a b t₀ u₀ ρ₀ t₀).2‖ ^ 2 ≤
      ‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2 := by
  rw [galerkinFlow_init ht₀ u₀ ρ₀]
  have h1 : ‖freqProj R 3 3 u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_freqProj_le R 3 u₀) 2
  have h2 : ‖freqProj R 2 2 ρ₀‖ ^ 2 ≤ ‖ρ₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_freqProj_le R 2 ρ₀) 2
  linarith

private lemma galerkinFlow_energy_deriv_abs_le {R B a b t₀ : ℝ} (hB : 0 ≤ B)
    (ht₀ : t₀ ∈ Set.Icc a b) (u₀ : RealHk 3) (ρ₀ : RealHk 2) {s : ℝ}
    (hs : s ∈ Set.Icc a b) (hnorm : ‖galerkinFlow R B a b t₀ u₀ ρ₀ s‖ ≤ B) :
    let z := galerkinFlow R B a b t₀ u₀ ρ₀
    |2 * (⟪hkEmbed 3 (z s).1, hkEmbed 3 (galerkinVecField R B (z s)).1⟫_ℝ +
        ⟪hkEmbed 2 (z s).2, hkEmbed 2 (galerkinVecField R B (z s)).2⟫_ℝ)| ≤
      2 * tameEnergyConst *
        (w1InftyNormH3 (z s).1 + lInftyNormHk (Nat.le_succ 1) (z s).2) *
        (‖(z s).1‖ ^ 2 + ‖(z s).2‖ ^ 2) := by
  intro z
  have hband := freqProj_galerkinFlow (R := R) hB ht₀ u₀ ρ₀ hs
  have hvf := galerkinVecField_eq_of_norm_le (R := R) hnorm
  rw [hvf, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  have htame := abs_inner_galerkinRhs_le_tame hband.1 hband.2
  linarith

private lemma galerkinFlow_energy_le_two_mul_on_subinterval {R a b t₀ c d : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b) (hcd_sub : Set.Icc c d ⊆ Set.Icc a b) (ht₀_cd : t₀ ∈ Set.Icc c d)
    {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    (hwidth : ∀ t ∈ Set.Icc a b, |t - t₀| ≤ localHalfWidth u₀ ρ₀)
    (hbound : ∀ s ∈ Set.Icc c d,
      ‖galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ s‖ ≤ localRadius u₀ ρ₀)
    {t : ℝ} (ht : t ∈ Set.Icc c d) :
    ‖(galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).1‖ ^ 2 +
        ‖(galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).2‖ ^ 2 ≤
      2 * (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) := by
  set B := localRadius u₀ ρ₀
  have hB_pos : 0 < B := localRadius_pos u₀ ρ₀
  have hB : 0 ≤ B := hB_pos.le
  set z := galerkinFlow R B a b t₀ u₀ ρ₀
  set E : ℝ → ℝ := fun τ ↦ ‖(z τ).1‖ ^ 2 + ‖(z τ).2‖ ^ 2
  set E' : ℝ → ℝ := fun τ ↦
    2 * (⟪hkEmbed 3 (z τ).1, hkEmbed 3 (galerkinVecField R B (z τ)).1⟫_ℝ +
      ⟪hkEmbed 2 (z τ).2, hkEmbed 2 (galerkinVecField R B (z τ)).2⟫_ℝ)
  have hz_cont : ContinuousOn z (Set.Icc a b) := continuousOn_galerkinFlow hB ht₀ u₀ ρ₀
  have hE_cont : ContinuousOn E (Set.Icc c d) :=
    (((continuous_norm.comp continuous_fst).pow 2).add
      ((continuous_norm.comp continuous_snd).pow 2)).comp_continuousOn (hz_cont.mono hcd_sub)
  have hE_deriv : ∀ s ∈ Set.Icc c d, HasDerivWithinAt E (E' s) (Set.Icc c d) s := fun s hs ↦ by
    have hz := (hasDerivWithinAt_galerkinFlow (R := R) hB ht₀ u₀ ρ₀ (hcd_sub hs)).mono hcd_sub
    have h1 := (ContinuousLinearMap.fst ℝ (RealHk 3) (RealHk 2)).hasFDerivAt.comp_hasDerivWithinAt
      s hz
    have h2 := (ContinuousLinearMap.snd ℝ (RealHk 3) (RealHk 2)).hasFDerivAt.comp_hasDerivWithinAt
      s hz
    exact hasDerivWithinAt_norm_sq_add_norm_sq h1 h2
  have hC_pos : (0 : ℝ) < tameEnergyConst := by rw [tameEnergyConst_def]; norm_num
  have hle : ∀ s ∈ Set.Icc c d, |E' s| ≤ (6 * tameEnergyConst * B) * 1 * E s := fun s hs ↦ by
    have h1 := galerkinFlow_energy_deriv_abs_le hB ht₀ u₀ ρ₀ (hcd_sub hs) (hbound s hs)
    have h2 : w1InftyNormH3 (z s).1 + lInftyNormHk (Nat.le_succ 1) (z s).2 ≤ 3 * B :=
      (w1Infty_add_lInfty_le_three_norm (z s)).trans (by linarith [hbound s hs])
    have hE_nn : 0 ≤ E s := by positivity
    have hmul : 2 * tameEnergyConst *
        (w1InftyNormH3 (z s).1 + lInftyNormHk (Nat.le_succ 1) (z s).2) * E s ≤
        (6 * tameEnergyConst * B) * 1 * E s := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * tameEnergyConst)) hE_nn
      linarith
    exact h1.trans hmul
  have hgr := tame_gronwall_of_abs_deriv_le ht₀_cd hE_cont hE_deriv
    (fun _ _ ↦ zero_le_one) continuousOn_const hle t ht
  have hint : |∫ _ in t₀..t, (1 : ℝ)| = |t - t₀| := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [hint] at hgr
  have hw : |t - t₀| ≤ localHalfWidth u₀ ρ₀ := hwidth t (hcd_sub ht)
  have hexp_arg : 6 * tameEnergyConst * B * |t - t₀| ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 6 * tameEnergyConst * B)
    refine hmul.trans_eq ?_
    rw [localHalfWidth_def]
    dsimp only [B]
    have hB_ne : localRadius u₀ ρ₀ ≠ 0 := hB_pos.ne'
    have hC_ne : tameEnergyConst ≠ 0 := hC_pos.ne'
    field_simp [hB_ne, hC_ne]
    ring
  have hexp_le : Real.exp (6 * tameEnergyConst * B * |t - t₀|) ≤ 2 :=
    (Real.exp_le_exp.mpr hexp_arg).trans exp_half_le_two
  have hE0 : E t₀ ≤ ‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2 := galerkinFlow_energy_init_le R B a b t₀ ht₀ u₀ ρ₀
  have hE0_nn : 0 ≤ E t₀ := by positivity
  calc E t ≤ E t₀ * Real.exp (6 * tameEnergyConst * B * |t - t₀|) := hgr
    _ ≤ (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) * 2 :=
        mul_le_mul hE0 hexp_le (Real.exp_nonneg _) (by positivity)
    _ = 2 * (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) := by ring

/-- **First-exit-time bootstrap**: on any interval `[a, b]` around `t₀ ∈ [a, b]` of half-width at
most `localHalfWidth u₀ ρ₀`, the Galerkin trajectory stays strictly inside the open ball of radius
`localRadius u₀ ρ₀`. -/
theorem norm_galerkinFlow_lt_localRadius {R a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    (hwidth : ∀ t ∈ Set.Icc a b, |t - t₀| ≤ localHalfWidth u₀ ρ₀) :
    ∀ t ∈ Set.Icc a b,
      ‖galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t‖ < localRadius u₀ ρ₀ := by
  set B := localRadius u₀ ρ₀
  have hB : 0 ≤ B := (localRadius_pos u₀ ρ₀).le
  set z := galerkinFlow R B a b t₀ u₀ ρ₀
  have hz_cont : ContinuousOn z (Set.Icc a b) := continuousOn_galerkinFlow hB ht₀ u₀ ρ₀
  have hz0_lt : ‖z t₀‖ < B := by
    have hE0 := galerkinFlow_energy_init_le R B a b t₀ ht₀ u₀ ρ₀
    have h2 : ‖(z t₀).1‖ ^ 2 + ‖(z t₀).2‖ ^ 2 ≤ 2 * (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) := by
      nlinarith [sq_nonneg ‖u₀‖, sq_nonneg ‖ρ₀‖]
    exact lt_localRadius_of_sq_add_sq_le h2
  have hright : ∀ t ∈ Set.Icc t₀ b, ‖z t‖ < B := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁, hge⟩ := hnot
    set S : Set ℝ := Set.Icc t₀ b ∩ (fun τ ↦ ‖z τ‖) ⁻¹' Set.Ici B
    have hS_ne : S.Nonempty := ⟨t₁, ht₁, hge⟩
    have hS_bdd : BddBelow S := ⟨t₀, fun s hs ↦ hs.1.1⟩
    have hnorm_cont : ContinuousOn (fun τ ↦ ‖z τ‖) (Set.Icc t₀ b) :=
      continuous_norm.comp_continuousOn (hz_cont.mono (Set.Icc_subset_Icc_left ht₀.1))
    have hS_closed : IsClosed S :=
      hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_lt : t₀ < tstar := lt_of_le_of_ne htstar_mem.1.1 fun heq ↦ by
      have : B ≤ ‖z t₀‖ := heq ▸ htstar_mem.2
      linarith
    have hbound_lt : ∀ s ∈ Set.Ico t₀ tstar, ‖z s‖ ≤ B := fun s hs ↦ by
      by_contra hgt
      push Not at hgt
      have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, hgt.le⟩
      exact not_lt_of_ge (csInf_le hS_bdd hs_mem) hs.2
    have hbound_star : ‖z tstar‖ ≤ B := by
      have hsub : Set.Ico t₀ tstar ⊆ Set.Icc a b := fun s hs ↦
        ⟨ht₀.1.trans hs.1, hs.2.le.trans htstar_mem.1.2⟩
      have hne : (𝓝[Set.Ico t₀ tstar] tstar).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ico ht₀_lt.ne]; exact ⟨ht₀_lt.le, le_rfl⟩)
      have htend : Tendsto (fun s ↦ ‖z s‖) (𝓝[Set.Ico t₀ tstar] tstar) (𝓝 ‖z tstar‖) :=
        ((continuous_norm.comp_continuousOn hz_cont).continuousWithinAt
          ⟨ht₀.1.trans htstar_mem.1.1, htstar_mem.1.2⟩).tendsto.mono_left
          (nhdsWithin_mono tstar hsub)
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall hbound_lt)
    have hbound : ∀ s ∈ Set.Icc t₀ tstar, ‖z s‖ ≤ B := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact hbound_star
      · exact hbound_lt s ⟨hs.1, hlt⟩
    have hE_star := galerkinFlow_energy_le_two_mul_on_subinterval ht₀
      (fun s hs ↦ ⟨ht₀.1.trans hs.1, hs.2.trans htstar_mem.1.2⟩) ⟨le_rfl, ht₀_lt.le⟩
      hwidth hbound ⟨ht₀_lt.le, le_rfl⟩
    have hlt_star : ‖z tstar‖ < B := lt_localRadius_of_sq_add_sq_le hE_star
    exact not_lt_of_ge htstar_mem.2 hlt_star
  have hleft : ∀ t ∈ Set.Icc a t₀, ‖z t‖ < B := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₁, ht₁, hge⟩ := hnot
    set S : Set ℝ := Set.Icc a t₀ ∩ (fun τ ↦ ‖z τ‖) ⁻¹' Set.Ici B
    have hS_ne : S.Nonempty := ⟨t₁, ht₁, hge⟩
    have hS_bdd : BddAbove S := ⟨t₀, fun s hs ↦ hs.1.2⟩
    have hnorm_cont : ContinuousOn (fun τ ↦ ‖z τ‖) (Set.Icc a t₀) :=
      continuous_norm.comp_continuousOn (hz_cont.mono (Set.Icc_subset_Icc_right ht₀.2))
    have hS_closed : IsClosed S :=
      hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    set tstar : ℝ := sSup S
    have htstar_mem : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have htstar_lt : tstar < t₀ := lt_of_le_of_ne htstar_mem.1.2 fun heq ↦ by
      have : B ≤ ‖z t₀‖ := heq ▸ htstar_mem.2
      linarith
    have hbound_gt : ∀ s ∈ Set.Ioc tstar t₀, ‖z s‖ ≤ B := fun s hs ↦ by
      by_contra hgt
      push Not at hgt
      have hs_mem : s ∈ S := ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩, hgt.le⟩
      exact not_lt_of_ge (le_csSup hS_bdd hs_mem) hs.1
    have hbound_star : ‖z tstar‖ ≤ B := by
      have hsub : Set.Ioc tstar t₀ ⊆ Set.Icc a b := fun s hs ↦
        ⟨htstar_mem.1.1.trans hs.1.le, hs.2.trans ht₀.2⟩
      have hne : (𝓝[Set.Ioc tstar t₀] tstar).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioc htstar_lt.ne]; exact ⟨le_rfl, htstar_lt.le⟩)
      have htend : Tendsto (fun s ↦ ‖z s‖) (𝓝[Set.Ioc tstar t₀] tstar) (𝓝 ‖z tstar‖) :=
        ((continuous_norm.comp_continuousOn hz_cont).continuousWithinAt
          ⟨htstar_mem.1.1, htstar_mem.1.2.trans ht₀.2⟩).tendsto.mono_left
          (nhdsWithin_mono tstar hsub)
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall hbound_gt)
    have hbound : ∀ s ∈ Set.Icc tstar t₀, ‖z s‖ ≤ B := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hlt
      · exact hbound_star
      · exact hbound_gt s ⟨hlt, hs.2⟩
    have hE_star := galerkinFlow_energy_le_two_mul_on_subinterval ht₀
      (fun s hs ↦ ⟨htstar_mem.1.1.trans hs.1, hs.2.trans ht₀.2⟩) ⟨htstar_lt.le, le_rfl⟩
      hwidth hbound ⟨le_rfl, htstar_lt.le⟩
    have hlt_star : ‖z tstar‖ < B := lt_localRadius_of_sq_add_sq_le hE_star
    exact not_lt_of_ge htstar_mem.2 hlt_star
  intro t ht
  rcases le_total t₀ t with hle | hge
  · exact hright t ⟨hle, ht.2⟩
  · exact hleft t ⟨ht.1, hge⟩

/-- **Unmodified Galerkin ODE**: on any interval `[a, b]` around `t₀ ∈ [a, b]` of half-width at
most `localHalfWidth u₀ ρ₀`, the radial cutoff is inactive and `galerkinFlow` solves the exact
band-limited Galerkin ODE system. -/
theorem hasDerivWithinAt_galerkinFlow_unmodified {R a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    (hwidth : ∀ t ∈ Set.Icc a b, |t - t₀| ≤ localHalfWidth u₀ ρ₀)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun τ ↦ (galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ τ).1)
        (freqProj R 2 3
          (dpRhsU (galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).1
            (galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).2))
        (Set.Icc a b) t ∧
      HasDerivWithinAt (fun τ ↦ (galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ τ).2)
        (freqProj R 1 2
          (dpRhsRho (galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).1
            (galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).2))
        (Set.Icc a b) t := by
  have hB : 0 ≤ localRadius u₀ ρ₀ := (localRadius_pos u₀ ρ₀).le
  have hz := hasDerivWithinAt_galerkinFlow (R := R) hB ht₀ u₀ ρ₀ ht
  have hlt := norm_galerkinFlow_lt_localRadius (R := R) ht₀ hwidth t ht
  rw [galerkinVecField_eq_of_norm_le hlt.le] at hz
  exact ⟨(ContinuousLinearMap.fst ℝ (RealHk 3) (RealHk 2)).hasFDerivAt.comp_hasDerivWithinAt t hz,
    (ContinuousLinearMap.snd ℝ (RealHk 3) (RealHk 2)).hasFDerivAt.comp_hasDerivWithinAt t hz⟩

/-- **Two-sided tame `H³ × H²` energy bound** for the band-limited Galerkin flow on intervals of
half-width at most `localHalfWidth u₀ ρ₀`. -/
theorem galerkinFlow_energy_le_tame {R a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    (hwidth : ∀ t ∈ Set.Icc a b, |t - t₀| ≤ localHalfWidth u₀ ρ₀)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖(galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).1‖ ^ 2 +
        ‖(galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).2‖ ^ 2 ≤
      (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) *
        Real.exp (2 * tameEnergyConst *
          |∫ s in t₀..t,
            (w1InftyNormH3 (galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ s).1 +
              lInftyNormHk (Nat.le_succ 1)
                (galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ s).2)|) := by
  set B := localRadius u₀ ρ₀
  have hB : 0 ≤ B := (localRadius_pos u₀ ρ₀).le
  set z := galerkinFlow R B a b t₀ u₀ ρ₀
  set E : ℝ → ℝ := fun τ ↦ ‖(z τ).1‖ ^ 2 + ‖(z τ).2‖ ^ 2
  set E' : ℝ → ℝ := fun τ ↦
    2 * (⟪hkEmbed 3 (z τ).1, hkEmbed 3 (galerkinVecField R B (z τ)).1⟫_ℝ +
      ⟪hkEmbed 2 (z τ).2, hkEmbed 2 (galerkinVecField R B (z τ)).2⟫_ℝ)
  set g : ℝ → ℝ := fun τ ↦ w1InftyNormH3 (z τ).1 + lInftyNormHk (Nat.le_succ 1) (z τ).2
  have hz_cont : ContinuousOn z (Set.Icc a b) := continuousOn_galerkinFlow hB ht₀ u₀ ρ₀
  have hE_cont : ContinuousOn E (Set.Icc a b) :=
    (((continuous_norm.comp continuous_fst).pow 2).add
      ((continuous_norm.comp continuous_snd).pow 2)).comp_continuousOn hz_cont
  have hE_deriv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt E (E' s) (Set.Icc a b) s := fun s hs ↦ by
    have hz := hasDerivWithinAt_galerkinFlow (R := R) hB ht₀ u₀ ρ₀ hs
    exact hasDerivWithinAt_norm_sq_add_norm_sq
      ((ContinuousLinearMap.fst ℝ (RealHk 3) (RealHk 2)).hasFDerivAt.comp_hasDerivWithinAt s hz)
      ((ContinuousLinearMap.snd ℝ (RealHk 3) (RealHk 2)).hasFDerivAt.comp_hasDerivWithinAt s hz)
  have hg_nn : ∀ s ∈ Set.Icc a b, 0 ≤ g s := fun s _ ↦
    add_nonneg (w1InftyNormH3_nonneg _) (lInftyNormHk_nonneg _ _)
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (continuous_w1InftyNormH3.comp_continuousOn (continuous_fst.comp_continuousOn hz_cont)).add
      ((continuous_lInftyNormHk (Nat.le_succ 1)).comp_continuousOn
        (continuous_snd.comp_continuousOn hz_cont))
  have hle : ∀ s ∈ Set.Icc a b, |E' s| ≤ (2 * tameEnergyConst) * g s * E s := fun s hs ↦
    galerkinFlow_energy_deriv_abs_le hB ht₀ u₀ ρ₀ hs
      (norm_galerkinFlow_lt_localRadius ht₀ hwidth s hs).le
  have hgr := tame_gronwall_of_abs_deriv_le ht₀ hE_cont hE_deriv hg_nn hg_cont hle t ht
  have hE0 := galerkinFlow_energy_init_le R B a b t₀ ht₀ u₀ ρ₀
  exact hgr.trans (mul_le_mul_of_nonneg_right hE0 (Real.exp_nonneg _))

/-- Uniform factor-of-2 `H³ × H²` energy bound for the Galerkin flow on intervals of half-width at
most `localHalfWidth u₀ ρ₀`. -/
theorem galerkinFlow_energy_le_two_mul {R a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    (hwidth : ∀ t ∈ Set.Icc a b, |t - t₀| ≤ localHalfWidth u₀ ρ₀)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖(galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).1‖ ^ 2 +
        ‖(galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).2‖ ^ 2 ≤
      2 * (‖u₀‖ ^ 2 + ‖ρ₀‖ ^ 2) :=
  galerkinFlow_energy_le_two_mul_on_subinterval ht₀ Subset.rfl ht₀ hwidth
    (fun s hs ↦ (norm_galerkinFlow_lt_localRadius ht₀ hwidth s hs).le) ht

/-- **Integral formulation** of the unmodified band-limited Galerkin flow on intervals of half-width
at most `localHalfWidth u₀ ρ₀`. -/
theorem galerkinFlow_integral_eq {R a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {u₀ : RealHk 3} {ρ₀ : RealHk 2}
    (hwidth : ∀ t ∈ Set.Icc a b, |t - t₀| ≤ localHalfWidth u₀ ρ₀)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).1 =
        freqProj R 3 3 u₀ +
          ∫ s in t₀..t,
            freqProj R 2 3
              (dpRhsU (galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ s).1
                (galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ s).2) ∧
      (galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ t).2 =
        freqProj R 2 2 ρ₀ +
          ∫ s in t₀..t,
            freqProj R 1 2
              (dpRhsRho (galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ s).1
                (galerkinFlow R (localRadius u₀ ρ₀) a b t₀ u₀ ρ₀ s).2) := by
  set B := localRadius u₀ ρ₀
  have hB : 0 ≤ B := (localRadius_pos u₀ ρ₀).le
  set z := galerkinFlow R B a b t₀ u₀ ρ₀
  obtain ⟨K, hK⟩ := exists_lip_galerkinVecField R B hB
  have hint_z : z t = (freqProj R 3 3 u₀, freqProj R 2 2 ρ₀) +
      ∫ s in t₀..t, galerkinVecField R B (z s) := by
    rw [show z = galerkinFlow R B a b t₀ u₀ ρ₀ from rfl, galerkinFlow_def]
    exact ODE.nonautFlow_eq_integral ht₀ (continuousOn_uncurry_galerkinVecField R B a b hB)
      (fun _ _ x y ↦ hK x y) _ ht
  have hcont_vf : ContinuousOn (fun s ↦ galerkinVecField R B (z s)) (Set.Icc a b) :=
    (continuous_galerkinVecField R B hB).comp_continuousOn (continuousOn_galerkinFlow hB ht₀ u₀ ρ₀)
  have hint_able : IntervalIntegrable (fun s ↦ galerkinVecField R B (z s)) volume t₀ t :=
    (hcont_vf.mono (Set.uIcc_subset_Icc ht₀ ht)).intervalIntegrable
  have hcongr1 : ∫ s in t₀..t, (galerkinVecField R B (z s)).1 =
      ∫ s in t₀..t, freqProj R 2 3 (dpRhsU (z s).1 (z s).2) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hs_ab : s ∈ Set.Icc a b := Set.uIcc_subset_Icc ht₀ ht hs
      rw [galerkinVecField_eq_of_norm_le (norm_galerkinFlow_lt_localRadius ht₀ hwidth s hs_ab).le]
  have hcongr2 : ∫ s in t₀..t, (galerkinVecField R B (z s)).2 =
      ∫ s in t₀..t, freqProj R 1 2 (dpRhsRho (z s).1 (z s).2) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      have hs_ab : s ∈ Set.Icc a b := Set.uIcc_subset_Icc ht₀ ht hs
      rw [galerkinVecField_eq_of_norm_le (norm_galerkinFlow_lt_localRadius ht₀ hwidth s hs_ab).le]
  have h1 : (z t).1 =
    freqProj R 3 3 u₀ + ∫ s in t₀..t, freqProj R 2 3 (dpRhsU (z s).1 (z s).2) := by
    have hfst := congrArg (ContinuousLinearMap.fst ℝ (RealHk 3) (RealHk 2)) hint_z
    rw [map_add,
      ← (ContinuousLinearMap.fst ℝ (RealHk 3) (RealHk 2)).intervalIntegral_comp_comm hint_able]
      at hfst
    simpa only [ContinuousLinearMap.coe_fst', hcongr1] using hfst
  have h2 : (z t).2 =
    freqProj R 2 2 ρ₀ + ∫ s in t₀..t, freqProj R 1 2 (dpRhsRho (z s).1 (z s).2) := by
    have hsnd := congrArg (ContinuousLinearMap.snd ℝ (RealHk 3) (RealHk 2)) hint_z
    rw [map_add,
      ← (ContinuousLinearMap.snd ℝ (RealHk 3) (RealHk 2)).intervalIntegral_comp_comm hint_able]
      at hsnd
    simpa only [ContinuousLinearMap.coe_snd', hcongr2] using hsnd
  exact ⟨h1, h2⟩

end PaperLib.PDE.TwoComponentDP
