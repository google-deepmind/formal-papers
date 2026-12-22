/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.SimpleProbBase

/-!
# Configuration Model Simple-Pairing Probability Asymptotics

This module combines `SimpleProbBase` with the three-stage two-sided switching ratio bounds from
`SwitchingRatios` and `DoubleSwitch` to establish McKay–Wormald / Bollobás non-asymptotic and
asymptotic bounds on the simplicity probability of the Bollobás configuration model, together
with the residual degree-sequence ratio comparison and `[Nontrivial]` non-vacuity witnesses.

## Main declarations

* `SimpleGraph.abs_log_configPairingMeasure_real_isSimplePairing_add_le`:
  explicit non-asymptotic log-asymptotic bound
  `|log P(IsSimplePairing) + λ(d) + λ(d) ^ 2| ≤ 1200 * Δ ^ 4 / L` whenever `Even L` and
  `10000 * Δ ^ 4 ≤ L`.
* `SimpleGraph.configPairingMeasure_real_isSimplePairing_bounds`:
  two-sided exponential bounds
  `exp (-λ(d) - λ(d) ^ 2 - 1200 * Δ ^ 4 / L) ≤ P(IsSimplePairing)` and
  `P(IsSimplePairing) ≤ exp (-λ(d) - λ(d) ^ 2 + 1200 * Δ ^ 4 / L)`.
* `SimpleGraph.tendsto_configPairingMeasure_real_isSimplePairing_div_exp`:
  asymptotic limit `P(IsSimplePairing) / exp (-λ(d) - λ(d) ^ 2) → 1` whenever `Δ ^ 4 / L → 0`.
* `SimpleGraph.abs_configLambda_sub_le` and
  `SimpleGraph.abs_configPairingMeasure_real_isSimplePairing_div_sub_one_le`:
  residual degree sequence comparison for `r ≤ d` with `∑ v, (d v - r v) ≤ 2 * m`.
* `SimpleGraph.exists_nontrivial_configPairingMeasure_real_isSimplePairing_bounds`:
  `[Nontrivial]` non-vacuity witness with `0 < configLambda d` and `0 < P(IsSimplePairing) < 1`.
* Re-exported from `SimpleProbBase`: `SimpleGraph.configLambda`,
  `SimpleGraph.configPairingMeasure_real_isSimplePairing`,
  `SimpleGraph.configPairingMeasure_real_isSimplePairing_exp_lower`,
  `SimpleGraph.card_pairingClass_zero_pos`.
-/

open scoped BigOperators Finset Nat
open MeasureTheory ProbabilityTheory Filter Topology

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-! ### Section 1: Sharp Lower Bounds via Reverse Switching Deficits -/

section LowerBounds

variable [DecidableEq V]

/-- Pure real arithmetic helper for Stage 2 lower-bound exponential cap (`q ≤ K₂ + 2`). -/
private lemma stage2_sharp_exp_arg_le_two {Δ L M l q : ℝ} (hΔ : 1 ≤ Δ) (hLR : 10000 * Δ ^ 4 ≤ L)
    (hM0 : 0 ≤ M) (hlogR : 50 * M ^ 2 ≤ L) (hlogΔ : 700 * M * Δ ^ 2 ≤ L)
    (hl : l ≤ 6 * Δ + M) (hq0 : 0 ≤ q) (hq : q ≤ 8 * Δ ^ 2 + M) :
    (8 * l + 40 * Δ ^ 2) * q + 16 * q ^ 2 ≤ 2 * L := by
  have hlq : l * q ≤ (6 * Δ + M) * (8 * Δ ^ 2 + M) := mul_le_mul hl hq hq0 (by positivity)
  have hq2 : q ^ 2 ≤ (8 * Δ ^ 2 + M) ^ 2 := pow_le_pow_left₀ hq0 hq 2
  have hΔ12 : Δ ≤ Δ ^ 2 := by nlinarith
  have hΔ23 : Δ ^ 2 ≤ Δ ^ 3 := by nlinarith
  have hΔ34 : Δ ^ 3 ≤ Δ ^ 4 := by nlinarith
  have hMΔ : M * Δ ≤ M * Δ ^ 2 := by nlinarith
  nlinarith

/-- Pure real arithmetic helper for Stage 1 lower-bound exponential cap (`q ≤ K₁`). -/
private lemma stage1_sharp_exp_arg_le_half {Δ L M q : ℝ} (hΔ : 1 ≤ Δ) (hLR : 10000 * Δ ^ 4 ≤ L)
    (hM0 : 0 ≤ M) (hlogR : 50 * M ^ 2 ≤ L) (hlogΔ : 700 * M * Δ ^ 2 ≤ L)
    (hq0 : 0 ≤ q) (hq : q ≤ 6 * Δ + M) :
    12 * Δ ^ 2 * q + 4 * q ^ 2 ≤ L / 2 := by
  have hq2 : q ^ 2 ≤ (6 * Δ + M) ^ 2 := pow_le_pow_left₀ hq0 hq 2
  have hΔ12 : Δ ≤ Δ ^ 2 := by nlinarith
  have hΔ23 : Δ ^ 2 ≤ Δ ^ 3 := by nlinarith
  have hΔ34 : Δ ^ 3 ≤ Δ ^ 4 := by nlinarith
  have hMΔ : M * Δ ≤ M * Δ ^ 2 := by nlinarith
  nlinarith

/-- Pure real helper for the subtracted numerator bound in Stage 2 reverse switching. -/
private lemma stage2_sub_num_le {Δ l km1 k lam : ℝ} (hΔ : 1 ≤ Δ) (hl0 : 0 ≤ l)
    (hkm1_0 : 0 ≤ km1) (hkm1 : km1 ≤ k) (hlam0 : 0 ≤ lam) (hlam : lam ≤ Δ / 2) :
    (4 * (2 * l + 4 * km1) * Δ + 5 * Δ ^ 2 + Δ ^ 3) * lam ≤
      (4 * l * Δ ^ 2 + 3 * Δ ^ 4) + 8 * Δ ^ 2 * k := by
  have hΔ0 : 0 ≤ Δ := by linarith
  have hΔ23 : Δ ^ 2 ≤ Δ ^ 3 := by nlinarith
  have h1 : 4 * (2 * l + 4 * km1) * Δ + 5 * Δ ^ 2 + Δ ^ 3 ≤
      8 * l * Δ + 16 * k * Δ + 6 * Δ ^ 3 := by
    have hkΔ : km1 * Δ ≤ k * Δ := mul_le_mul_of_nonneg_right hkm1 hΔ0
    linarith
  have hpos : 0 ≤ 8 * l * Δ + 16 * k * Δ + 6 * Δ ^ 3 := by
    have hk0 : 0 ≤ k := hkm1_0.trans hkm1
    positivity
  calc (4 * (2 * l + 4 * km1) * Δ + 5 * Δ ^ 2 + Δ ^ 3) * lam
      ≤ (8 * l * Δ + 16 * k * Δ + 6 * Δ ^ 3) * lam :=
        mul_le_mul_of_nonneg_right h1 hlam0
    _ ≤ (8 * l * Δ + 16 * k * Δ + 6 * Δ ^ 3) * (Δ / 2) :=
        mul_le_mul_of_nonneg_left hlam hpos
    _ = (4 * l * Δ ^ 2 + 3 * Δ ^ 4) + 8 * Δ ^ 2 * k := by ring

/-- Pure real polynomial ratio bounds for `1 ≤ k` in Stage 2 reverse switching. -/
private lemma stage2_rat_bounds {k : ℝ} (hk : 1 ≤ k) :
    (k + 1) / k ≤ 2 ∧ (k + 2) ^ 2 / (k * (k + 1)) ≤ 9 / 2 ∧ (k + 1) ^ 2 / k ≤ 4 * k := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k * (k + 1) := by positivity
  refine ⟨(div_le_iff₀ hk0).mpr (by linarith), (div_le_iff₀ hk1).mpr ?_, (div_le_iff₀ hk0).mpr ?_⟩
  · have hsq : 0 ≤ (k - 1) * (7 * k + 8) := mul_nonneg (by linarith) (by positivity)
    linarith [show (9 / 2 : ℝ) * (k * (k + 1)) - (k + 2) ^ 2 =
      ((k - 1) * (7 * k + 8)) / 2 by ring]
  · have hsq : 0 ≤ (k - 1) * (3 * k + 1) := mul_nonneg (by linarith) (by positivity)
    linarith [show 4 * k * k - (k + 1) ^ 2 = (k - 1) * (3 * k + 1) by ring]

/-- Pure real constant bounds for Stage 2 higher-order error terms under `10000 * Δ ^ 4 ≤ L`. -/
private lemma stage2_const_bounds {Δ L μ : ℝ} (hΔ : 1 ≤ Δ) (hL : 10000 * Δ ^ 4 ≤ L)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ Δ ^ 2 / 4) :
    μ ^ 2 ≤ Δ ^ 4 / 16 ∧ μ ^ 3 ≤ Δ ^ 6 / 64 ∧ 9 * (Δ ^ 6 / L) ≤ 4 * Δ ^ 4 ∧
      192 * μ / L ≤ 4 ∧ 1152 * μ ^ 2 / L ^ 2 ≤ 1 ∧ 2304 * μ * Δ ^ 4 / L ^ 3 ≤ 1 := by
  have hΔ0 : 0 < Δ := by linarith
  have hΔ4ge1 : 1 ≤ Δ ^ 4 := one_le_pow₀ hΔ
  have hLpos : 0 < L := by linarith
  have hμ2 : μ ^ 2 ≤ Δ ^ 4 / 16 := (pow_le_pow_left₀ hμ0 hμ 2).trans_eq (by ring)
  have hμ3 : μ ^ 3 ≤ Δ ^ 6 / 64 := (pow_le_pow_left₀ hμ0 hμ 3).trans_eq (by ring)
  have hΔ24 : Δ ^ 2 ≤ Δ ^ 4 := by
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hΔ : 1 ≤ Δ ^ 2) (by positivity : 0 ≤ Δ ^ 2),
      show Δ ^ 2 * 1 = Δ ^ 2 by ring, show Δ ^ 2 * Δ ^ 2 = Δ ^ 4 by ring]
  have h9 : 9 * (Δ ^ 6 / L) ≤ 4 * Δ ^ 4 := by
    rw [mul_div_assoc', div_le_iff₀ hLpos]
    have h68 : Δ ^ 6 ≤ Δ ^ 8 := by
      linarith [mul_le_mul_of_nonneg_right hΔ24 (by positivity : 0 ≤ Δ ^ 4),
        show Δ ^ 2 * Δ ^ 4 = Δ ^ 6 by ring, show Δ ^ 4 * Δ ^ 4 = Δ ^ 8 by ring]
    have h8pos : 0 ≤ Δ ^ 8 := by positivity
    have hL4 : 40000 * Δ ^ 8 ≤ 4 * Δ ^ 4 * L := by
      linarith [mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 4 * Δ ^ 4),
        show 4 * Δ ^ 4 * (10000 * Δ ^ 4) = 40000 * Δ ^ 8 by ring]
    linarith
  have h192 : 192 * μ / L ≤ 4 := (div_le_iff₀ hLpos).mpr (by linarith)
  have h1152 : 1152 * μ ^ 2 / L ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have hL2 : 100000000 * Δ ^ 8 ≤ L ^ 2 :=
      (show 100000000 * Δ ^ 8 = (10000 * Δ ^ 4) ^ 2 by ring).trans_le
        (pow_le_pow_left₀ (by positivity) hL 2)
    have hΔ48 : Δ ^ 4 ≤ Δ ^ 8 := by
      linarith [mul_le_mul_of_nonneg_right hΔ4ge1 (by positivity : 0 ≤ Δ ^ 4),
        show 1 * Δ ^ 4 = Δ ^ 4 by ring, show Δ ^ 4 * Δ ^ 4 = Δ ^ 8 by ring]
    linarith
  have h2304 : 2304 * μ * Δ ^ 4 / L ^ 3 ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    have hL3 : (10000 : ℝ) ^ 3 * Δ ^ 12 ≤ L ^ 3 :=
      (show (10000 : ℝ) ^ 3 * Δ ^ 12 = (10000 * Δ ^ 4) ^ 3 by ring).trans_le
        (pow_le_pow_left₀ (by positivity) hL 3)
    have hΔ6 : Δ ^ 6 ≤ Δ ^ 12 := by
      linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hΔ : 1 ≤ Δ ^ 6) (by positivity : 0 ≤ Δ ^ 6),
        show 1 * Δ ^ 6 = Δ ^ 6 by ring, show Δ ^ 6 * Δ ^ 6 = Δ ^ 12 by ring]
    have hμΔ4 : 2304 * μ * Δ ^ 4 ≤ 576 * Δ ^ 6 := by
      linarith [mul_le_mul_of_nonneg_right hμ (by positivity : 0 ≤ 2304 * Δ ^ 4),
        show (Δ ^ 2 / 4) * (2304 * Δ ^ 4) = 576 * Δ ^ 6 by ring]
    linarith [mul_le_mul_of_nonneg_right (by norm_num : (576 : ℝ) ≤ (10000 : ℝ) ^ 3)
      (by positivity : 0 ≤ Δ ^ 12)]
  exact ⟨hμ2, hμ3, h9, h192, h1152, h2304⟩

/-- One-step deficit bound for Stage 2 reverse switching. -/
private lemma stage2_deficit_step (d : V → ℕ)
    (hΔ : 1 ≤ Finset.univ.sup d)
    (hL : 10000 * (Finset.univ.sup d) ^ 4 ≤ ∑ v : V, d v)
    (l : ℕ) (hl : l < 6 * Finset.univ.sup d + Nat.log 2 (∑ v : V, d v) + 1)
    (hC0 : #(pairingClass d l 0 0) ≠ 0)
    (ha_ub : ∀ q ≤ 6 * (Finset.univ.sup d) ^ 2 + Nat.log 2 (∑ v : V, d v) + 1 + 2,
      (#(pairingClass d l q 0) : ℝ) / (#(pairingClass d l 0 0) : ℝ) ≤
        8 * (((configLambda d) ^ 2) ^ q / (q ! : ℝ)))
    (k : ℕ) (hk1 : 1 ≤ k)
    (hkK : k ≤ 6 * (Finset.univ.sup d) ^ 2 + Nat.log 2 (∑ v : V, d v) + 1) :
    (((configLambda d) ^ 2) / (k : ℝ)) *
        ((#(pairingClass d l (k - 1) 0) : ℝ) / (#(pairingClass d l 0 0) : ℝ)) -
      ((#(pairingClass d l k 0) : ℝ) / (#(pairingClass d l 0 0) : ℝ)) ≤
    (((16 * (l : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2 +
        24 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 4) / ((∑ v : V, d v : ℕ) : ℝ)) +
      (40 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2 / ((∑ v : V, d v : ℕ) : ℝ)) * (k : ℝ) +
      (1 / ((∑ v : V, d v : ℕ) : ℝ)) * (k : ℝ) ^ 2) *
      (((configLambda d) ^ 2) ^ (k - 1) / (k ! : ℝ)) := by
  set Δ := Finset.univ.sup d
  set L := ∑ v : V, d v
  rcases cutoff_bounds hΔ hL with ⟨hΔ2, hΔ3, hΔ4, _, _, h20K1, h20K2, h20K2Δ, _⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hLR : 10000 * (Δ : ℝ) ^ 4 ≤ L := by exact_mod_cast hL
  have hlam_nn : 0 ≤ configLambda d := configLambda_nonneg d
  have hlam_le : configLambda d ≤ (Δ : ℝ) / 2 := configLambda_le_half_sup d
  have hL2 : (degFactorialTwo d : ℝ) = 2 * (L : ℝ) * configLambda d :=
    degFactorialTwo_eq_two_mul_sum_mul_configLambda (by omega)
  have hC0pos : (0 : ℝ) < #(pairingClass d l 0 0) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)
  set μ : ℝ := (configLambda d) ^ 2
  have hμ_nn : 0 ≤ μ := by positivity
  have hμ_le : μ ≤ (Δ : ℝ) ^ 2 / 4 := by
    calc μ = (configLambda d) ^ 2 := rfl
      _ ≤ ((Δ : ℝ) / 2) ^ 2 := pow_le_pow_left₀ hlam_nn hlam_le 2
      _ = (Δ : ℝ) ^ 2 / 4 := by ring
  rcases stage2_const_bounds hΔR hLR hμ_nn hμ_le with ⟨hμ2, hμ3, h9, h192, h1152, h2304⟩
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hrat_all := stage2_rat_bounds hk1R
  have hk_rat1 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 2 := by push_cast; exact hrat_all.1
  have hk_rat2 : ((k + 2 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ 9 / 2 := by
    push_cast; exact hrat_all.2.1
  have hk_sq : ((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ≤ 4 * (k : ℝ) := by push_cast; exact hrat_all.2.2
  let a : ℕ → ℝ := fun q ↦ (#(pairingClass d l q 0) : ℝ) / (#(pairingClass d l 0 0) : ℝ)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hfac_k : (k : ℝ) * ((k - 1)! : ℝ) = (k ! : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega : k ≠ 0)
  have hrawN := card_pairingClass_multi_mul_ge d l k hk1
  set SubN : ℕ := 4 * (2 * l + 4 * (k - 1)) * Δ * degFactorialTwo d +
    5 * Δ ^ 2 * degFactorialTwo d + Δ ^ 3 * degFactorialTwo d
  have hsubR : (degFactorialTwo d : ℝ) ^ 2 - (SubN : ℝ) ≤
      (((degFactorialTwo d) ^ 2 - SubN : ℕ) : ℝ) := by
    have hR : ((degFactorialTwo d : ℝ) ^ 2) ≤
        (((degFactorialTwo d) ^ 2 - SubN : ℕ) : ℝ) + (SubN : ℝ) := by
      exact_mod_cast (le_tsub_add (a := SubN) (b := (degFactorialTwo d) ^ 2))
    linarith
  have hrawR : (#(pairingClass d l (k - 1) 0) : ℝ) * ((degFactorialTwo d : ℝ) ^ 2 - (SubN : ℝ)) ≤
      (#(pairingClass d l k 0) : ℝ) * (4 * (k : ℝ) * (L : ℝ) ^ 2) +
      (#(pairingClass d l (k + 1) 0) : ℝ) * (32 * ((k + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ)) +
      (#(pairingClass d l (k + 2) 0) : ℝ) * (64 * ((k + 2 : ℕ) : ℝ) ^ 3) +
      (#(pairingClass d l k 1) : ℝ) * (48 * (k : ℝ) * (L : ℝ)) +
      (#(pairingClass d l (k + 1) 1) : ℝ) * (288 * ((k + 1 : ℕ) : ℝ) ^ 2) +
      (#(pairingClass d l k 2) : ℝ) * (576 * (k : ℝ)) := by
    have hcast : (#(pairingClass d l (k - 1) 0) : ℝ) *
        (((degFactorialTwo d) ^ 2 - SubN : ℕ) : ℝ) ≤
        (#(pairingClass d l k 0) : ℝ) * (4 * (k : ℝ) * (L : ℝ) ^ 2) +
        (#(pairingClass d l (k + 1) 0) : ℝ) * (32 * ((k + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ)) +
        (#(pairingClass d l (k + 2) 0) : ℝ) * (64 * ((k + 2 : ℕ) : ℝ) ^ 3) +
        (#(pairingClass d l k 1) : ℝ) * (48 * (k : ℝ) * (L : ℝ)) +
        (#(pairingClass d l (k + 1) 1) : ℝ) * (288 * ((k + 1 : ℕ) : ℝ) ^ 2) +
        (#(pairingClass d l k 2) : ℝ) * (576 * (k : ℝ)) := by exact_mod_cast hrawN
    exact (mul_le_mul_of_nonneg_left hsubR (Nat.cast_nonneg _)).trans hcast
  set D : ℝ := (#(pairingClass d l 0 0) : ℝ) * (4 * (k : ℝ) * (L : ℝ) ^ 2)
  have hDpos : 0 < D := by positivity
  have hdiv_step : (μ / (k : ℝ)) * a (k - 1) - a k ≤
      ((SubN : ℝ) / (4 * (k : ℝ) * (L : ℝ) ^ 2)) * a (k - 1) +
      (8 * ((k + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (L : ℝ))) * a (k + 1) +
      (16 * ((k + 2 : ℕ) : ℝ) ^ 3 / ((k : ℝ) * (L : ℝ) ^ 2)) * a (k + 2) +
      (12 / (L : ℝ)) * ((#(pairingClass d l k 1) : ℝ) / (#(pairingClass d l 0 0) : ℝ)) +
      (72 * ((k + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (L : ℝ) ^ 2)) *
        ((#(pairingClass d l (k + 1) 1) : ℝ) / (#(pairingClass d l 0 0) : ℝ)) +
      (144 / (L : ℝ) ^ 2) *
        ((#(pairingClass d l k 2) : ℝ) / (#(pairingClass d l 0 0) : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hrawR hDpos.le
    have hlhs_eq : (#(pairingClass d l (k - 1) 0) : ℝ) *
        ((degFactorialTwo d : ℝ) ^ 2 - (SubN : ℝ)) / D =
        (μ / (k : ℝ)) * a (k - 1) - ((SubN : ℝ) / (4 * (k : ℝ) * (L : ℝ) ^ 2)) * a (k - 1) := by
      simp only [D, a, μ, hL2]; field_simp; ring
    have hrhs_eq : ((#(pairingClass d l k 0) : ℝ) * (4 * (k : ℝ) * (L : ℝ) ^ 2) +
        (#(pairingClass d l (k + 1) 0) : ℝ) * (32 * ((k + 1 : ℕ) : ℝ) ^ 2 * (L : ℝ)) +
        (#(pairingClass d l (k + 2) 0) : ℝ) * (64 * ((k + 2 : ℕ) : ℝ) ^ 3) +
        (#(pairingClass d l k 1) : ℝ) * (48 * (k : ℝ) * (L : ℝ)) +
        (#(pairingClass d l (k + 1) 1) : ℝ) * (288 * ((k + 1 : ℕ) : ℝ) ^ 2) +
        (#(pairingClass d l k 2) : ℝ) * (576 * (k : ℝ))) / D =
        a k +
        (8 * ((k + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (L : ℝ))) * a (k + 1) +
        (16 * ((k + 2 : ℕ) : ℝ) ^ 3 / ((k : ℝ) * (L : ℝ) ^ 2)) * a (k + 2) +
        (12 / (L : ℝ)) * ((#(pairingClass d l k 1) : ℝ) / (#(pairingClass d l 0 0) : ℝ)) +
        (72 * ((k + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (L : ℝ) ^ 2)) *
          ((#(pairingClass d l (k + 1) 1) : ℝ) / (#(pairingClass d l 0 0) : ℝ)) +
        (144 / (L : ℝ) ^ 2) *
          ((#(pairingClass d l k 2) : ℝ) / (#(pairingClass d l 0 0) : ℝ)) := by
      simp only [D, a]; field_simp; ring
    rw [hlhs_eq, hrhs_eq] at h1
    linarith
  have hpow_k : μ ^ k = μ * μ ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hpow_k1 : μ ^ (k + 1) = μ ^ 2 * μ ^ (k - 1) := by rw [pow_succ', hpow_k]; ring
  have hpow_k2 : μ ^ (k + 2) = μ ^ 3 * μ ^ (k - 1) := by rw [pow_succ', hpow_k1]; ring
  have hfac_k1 : ((k + 1)! : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfac_k2 : ((k + 2)! : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hfac_nn : 0 ≤ μ ^ (k - 1) / (k ! : ℝ) := by positivity
  have ht0 : ((SubN : ℝ) / (4 * (k : ℝ) * (L : ℝ) ^ 2)) * a (k - 1) ≤
      ((16 * (l : ℝ) * (Δ : ℝ) ^ 2 + 12 * (Δ : ℝ) ^ 4) / (L : ℝ) +
        (32 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (k : ℝ)) * (μ ^ (k - 1) / (k ! : ℝ)) := by
    have ha1 : a (k - 1) ≤ 8 * (μ ^ (k - 1) / ((k - 1)! : ℝ)) := ha_ub (k - 1) (by omega)
    have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hSubR : (SubN : ℝ) =
        (4 * (2 * (l : ℝ) + 4 * ((k - 1 : ℕ) : ℝ)) * (Δ : ℝ) + 5 * (Δ : ℝ) ^ 2 + (Δ : ℝ) ^ 3) *
          (degFactorialTwo d : ℝ) := by
      simp only [SubN]; push_cast; ring
    have hnum := stage2_sub_num_le (l := (l : ℝ)) (km1 := ((k - 1 : ℕ) : ℝ))
      hΔR (Nat.cast_nonneg l) (Nat.cast_nonneg (k - 1)) hkm1 hlam_nn hlam_le
    have hrew1 : (SubN : ℝ) / (4 * (k : ℝ) * (L : ℝ) ^ 2) =
        ((4 * (2 * (l : ℝ) + 4 * ((k - 1 : ℕ) : ℝ)) * (Δ : ℝ) +
          5 * (Δ : ℝ) ^ 2 + (Δ : ℝ) ^ 3) * (configLambda d)) / (2 * (k : ℝ) * (L : ℝ)) := by
      rw [hSubR, hL2]
      have hneL : (L : ℝ) ≠ 0 := hLpos.ne'
      have hnek : (k : ℝ) ≠ 0 := hkpos.ne'
      field_simp [hneL, hnek]; ring
    rw [hrew1]
    have hpos_a : 0 ≤ a (k - 1) := div_nonneg (Nat.cast_nonneg _) hC0pos.le
    calc ((4 * (2 * (l : ℝ) + 4 * ((k - 1 : ℕ) : ℝ)) * (Δ : ℝ) +
            5 * (Δ : ℝ) ^ 2 + (Δ : ℝ) ^ 3) * (configLambda d)) / (2 * (k : ℝ) * (L : ℝ)) *
            a (k - 1)
        ≤ (((4 * (l : ℝ) * (Δ : ℝ) ^ 2 + 3 * (Δ : ℝ) ^ 4) + 8 * (Δ : ℝ) ^ 2 * (k : ℝ)) /
            (2 * (k : ℝ) * (L : ℝ))) * (8 * (μ ^ (k - 1) / ((k - 1)! : ℝ))) :=
          mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity)) ha1 hpos_a (by positivity)
      _ = ((16 * (l : ℝ) * (Δ : ℝ) ^ 2 + 12 * (Δ : ℝ) ^ 4) / (L : ℝ) +
            (32 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (k : ℝ)) * (μ ^ (k - 1) / (k ! : ℝ)) := by
          rw [← hfac_k]
          have hneL : (L : ℝ) ≠ 0 := hLpos.ne'
          have hnek : (k : ℝ) ≠ 0 := hkpos.ne'
          have hnef : ((k - 1)! : ℝ) ≠ 0 := by positivity
          field_simp [hneL, hnek, hnef]; ring
  have ht1 : (8 * ((k + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (L : ℝ))) * a (k + 1) ≤
      (8 * (Δ : ℝ) ^ 4 / (L : ℝ)) * (μ ^ (k - 1) / (k ! : ℝ)) := by
    have ha1 : a (k + 1) ≤ 8 * (μ ^ (k + 1) / ((k + 1)! : ℝ)) := ha_ub (k + 1) (by omega)
    calc (8 * ((k + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (L : ℝ))) * a (k + 1)
        ≤ (8 * ((k + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (L : ℝ))) *
            (8 * (μ ^ (k + 1) / ((k + 1)! : ℝ))) :=
          mul_le_mul_of_nonneg_left ha1 (by positivity)
      _ = (64 * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) * (μ ^ 2 / (L : ℝ))) *
            (μ ^ (k - 1) / (k ! : ℝ)) := by
          rw [hpow_k1, hfac_k1]; field_simp; ring
      _ ≤ (64 * 2 * (((Δ : ℝ) ^ 4 / 16) / (L : ℝ))) * (μ ^ (k - 1) / (k ! : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hfac_nn
          exact mul_le_mul (by linarith) (div_le_div_of_nonneg_right hμ2 hLpos.le)
            (by positivity) (by positivity)
      _ = (8 * (Δ : ℝ) ^ 4 / (L : ℝ)) * (μ ^ (k - 1) / (k ! : ℝ)) := by ring
  have ht2 : (16 * ((k + 2 : ℕ) : ℝ) ^ 3 / ((k : ℝ) * (L : ℝ) ^ 2)) * a (k + 2) ≤
      (4 * (Δ : ℝ) ^ 4 / (L : ℝ)) * (μ ^ (k - 1) / (k ! : ℝ)) := by
    have ha2 : a (k + 2) ≤ 8 * (μ ^ (k + 2) / ((k + 2)! : ℝ)) := ha_ub (k + 2) (by omega)
    calc (16 * ((k + 2 : ℕ) : ℝ) ^ 3 / ((k : ℝ) * (L : ℝ) ^ 2)) * a (k + 2)
        ≤ (16 * ((k + 2 : ℕ) : ℝ) ^ 3 / ((k : ℝ) * (L : ℝ) ^ 2)) *
            (8 * (μ ^ (k + 2) / ((k + 2)! : ℝ))) :=
          mul_le_mul_of_nonneg_left ha2 (by positivity)
      _ = (128 * (((k + 2 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) *
            (μ ^ 3 / (L : ℝ) ^ 2)) * (μ ^ (k - 1) / (k ! : ℝ)) := by
          rw [hpow_k2, hfac_k2]; field_simp; ring
      _ ≤ (128 * (9 / 2) * (((Δ : ℝ) ^ 6 / 64) / (L : ℝ) ^ 2)) *
            (μ ^ (k - 1) / (k ! : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hfac_nn
          exact mul_le_mul (by linarith) (div_le_div_of_nonneg_right hμ3 (by positivity))
            (by positivity) (by positivity)
      _ = (9 * ((Δ : ℝ) ^ 6 / (L : ℝ)) / (L : ℝ)) * (μ ^ (k - 1) / (k ! : ℝ)) := by ring
      _ ≤ (4 * (Δ : ℝ) ^ 4 / (L : ℝ)) * (μ ^ (k - 1) / (k ! : ℝ)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h9 hLpos.le) hfac_nn
  have hcond3_k : 2 * (2 * l + 4 * k + 2 * (k * Δ) + 6 * Δ ^ 2) ≤ L := by
    have : k * Δ ≤ (6 * Δ ^ 2 + Nat.log 2 L + 1 + 2) * Δ := Nat.mul_le_mul_right Δ (by omega)
    have : k ≤ k * Δ := Nat.le_mul_of_pos_right k hΔ
    have : Δ ^ 2 ≤ Δ ^ 4 := hΔ3.trans hΔ4
    omega
  have ht3 : (12 / (L : ℝ)) *
      ((#(pairingClass d l k 1) : ℝ) / (#(pairingClass d l 0 0) : ℝ)) ≤
      (4 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (k : ℝ) * (μ ^ (k - 1) / (k ! : ℝ)) := by
    have he1 := card_pairingClass_excess_le_exp_term d l k hΔ hcond3_k 1 (Nat.mul_pos hk1 hΔ)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at he1
    have ha_k : a k ≤ 8 * (μ ^ k / (k ! : ℝ)) := ha_ub k (by omega)
    have he1' : (#(pairingClass d l k 1) : ℝ) / (#(pairingClass d l 0 0) : ℝ) ≤
        a k * (2 * (k : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) := by
      dsimp only [a]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right he1 hC0pos.le
    calc (12 / (L : ℝ)) * ((#(pairingClass d l k 1) : ℝ) / (#(pairingClass d l 0 0) : ℝ))
        ≤ (12 / (L : ℝ)) * (a k * (2 * (k : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left he1' (by positivity)
      _ ≤ (12 / (L : ℝ)) * ((8 * (μ ^ k / (k ! : ℝ))) *
            (2 * (k : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha_k (by positivity))
            (by positivity)
      _ = (192 * μ / (L : ℝ)) * (((Δ : ℝ) ^ 2 / (L : ℝ)) * (k : ℝ) *
            (μ ^ (k - 1) / (k ! : ℝ))) := by rw [hpow_k]; ring
      _ ≤ 4 * (((Δ : ℝ) ^ 2 / (L : ℝ)) * (k : ℝ) * (μ ^ (k - 1) / (k ! : ℝ))) :=
          mul_le_mul_of_nonneg_right h192 (by positivity)
      _ = (4 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (k : ℝ) * (μ ^ (k - 1) / (k ! : ℝ)) := by ring
  have hcond3_k1 : 2 * (2 * l + 4 * (k + 1) + 2 * ((k + 1) * Δ) + 6 * Δ ^ 2) ≤ L := by
    have : (k + 1) * Δ ≤ (6 * Δ ^ 2 + Nat.log 2 L + 1 + 2) * Δ :=
      Nat.mul_le_mul_right Δ (by omega)
    have : k + 1 ≤ (k + 1) * Δ := Nat.le_mul_of_pos_right (k + 1) hΔ
    have : Δ ^ 2 ≤ Δ ^ 4 := hΔ3.trans hΔ4
    omega
  have ht4 : (72 * ((k + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (L : ℝ) ^ 2)) *
      ((#(pairingClass d l (k + 1) 1) : ℝ) / (#(pairingClass d l 0 0) : ℝ)) ≤
      (4 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (k : ℝ) * (μ ^ (k - 1) / (k ! : ℝ)) := by
    have he1 := card_pairingClass_excess_le_exp_term d l (k + 1) hΔ hcond3_k1 1
      (Nat.mul_pos (Nat.succ_pos k) hΔ)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at he1
    have ha_k1 : a (k + 1) ≤ 8 * (μ ^ (k + 1) / ((k + 1)! : ℝ)) := ha_ub (k + 1) (by omega)
    have he1' : (#(pairingClass d l (k + 1) 1) : ℝ) / (#(pairingClass d l 0 0) : ℝ) ≤
        a (k + 1) * (2 * ((k + 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) := by
      dsimp only [a]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right he1 hC0pos.le
    calc (72 * ((k + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (L : ℝ) ^ 2)) *
            ((#(pairingClass d l (k + 1) 1) : ℝ) / (#(pairingClass d l 0 0) : ℝ))
        ≤ (72 * ((k + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (L : ℝ) ^ 2)) *
            (a (k + 1) * (2 * ((k + 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left he1' (by positivity)
      _ ≤ (72 * ((k + 1 : ℕ) : ℝ) ^ 2 / ((k : ℝ) * (L : ℝ) ^ 2)) *
            ((8 * (μ ^ (k + 1) / ((k + 1)! : ℝ))) *
              (2 * ((k + 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha_k1 (by positivity))
            (by positivity)
      _ = ((1152 * μ ^ 2 / (L : ℝ) ^ 2) * (((k + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ))) *
            (((Δ : ℝ) ^ 2 / (L : ℝ)) * (μ ^ (k - 1) / (k ! : ℝ))) := by
          rw [hpow_k1, hfac_k1]; field_simp; ring
      _ ≤ (1 * (4 * (k : ℝ))) * (((Δ : ℝ) ^ 2 / (L : ℝ)) * (μ ^ (k - 1) / (k ! : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1152 hk_sq (by positivity) zero_le_one) (by positivity)
      _ = (4 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (k : ℝ) * (μ ^ (k - 1) / (k ! : ℝ)) := by ring
  have ht5 : (144 / (L : ℝ) ^ 2) *
      ((#(pairingClass d l k 2) : ℝ) / (#(pairingClass d l 0 0) : ℝ)) ≤
      (1 / (L : ℝ)) * (k : ℝ) ^ 2 * (μ ^ (k - 1) / (k ! : ℝ)) := by
    by_cases hkΔ : 2 ≤ k * Δ
    · have he2 := card_pairingClass_excess_le_exp_term d l k hΔ hcond3_k 2 hkΔ
      have ha_k : a k ≤ 8 * (μ ^ k / (k ! : ℝ)) := ha_ub k (by omega)
      have he2' : (#(pairingClass d l k 2) : ℝ) / (#(pairingClass d l 0 0) : ℝ) ≤
          a k * ((2 * (k : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) ^ 2 / (2 ! : ℝ)) := by
        dsimp only [a]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right he2 hC0pos.le
      have hfac2 : (2 ! : ℝ) = 2 := by exact_mod_cast Nat.factorial_two
      calc (144 / (L : ℝ) ^ 2) *
              ((#(pairingClass d l k 2) : ℝ) / (#(pairingClass d l 0 0) : ℝ))
          ≤ (144 / (L : ℝ) ^ 2) *
              (a k * ((2 * (k : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) ^ 2 / (2 ! : ℝ))) :=
            mul_le_mul_of_nonneg_left he2' (by positivity)
        _ ≤ (144 / (L : ℝ) ^ 2) *
              ((8 * (μ ^ k / (k ! : ℝ))) *
                ((2 * (k : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) ^ 2 / (2 ! : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha_k (by positivity))
              (by positivity)
        _ = (2304 * μ * (Δ : ℝ) ^ 4 / (L : ℝ) ^ 3) *
              ((1 / (L : ℝ)) * (k : ℝ) ^ 2 * (μ ^ (k - 1) / (k ! : ℝ))) := by
            rw [hpow_k, hfac2]; ring
        _ ≤ 1 * ((1 / (L : ℝ)) * (k : ℝ) ^ 2 * (μ ^ (k - 1) / (k ! : ℝ))) :=
            mul_le_mul_of_nonneg_right h2304 (by positivity)
        _ = (1 / (L : ℝ)) * (k : ℝ) ^ 2 * (μ ^ (k - 1) / (k ! : ℝ)) := by ring
    · have hempty : pairingClass d l k 2 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ
        rcases mem_pairingClass.mp hσ with ⟨hσp, _, hpc, htc⟩
        have hle : excessMultiCount σ ≤ multiPairCount σ * Δ :=
          excessMultiCount_le_multiPairCount_mul_sup hσp
        rw [hpc, htc] at hle
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hfac_nn
  have hsum_err : (((16 * (l : ℝ) * (Δ : ℝ) ^ 2 + 24 * (Δ : ℝ) ^ 4) / (L : ℝ)) +
      (40 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (k : ℝ) +
      (1 / (L : ℝ)) * (k : ℝ) ^ 2) * (μ ^ (k - 1) / (k ! : ℝ)) =
      ((16 * (l : ℝ) * (Δ : ℝ) ^ 2 + 12 * (Δ : ℝ) ^ 4) / (L : ℝ) +
        (32 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (k : ℝ)) * (μ ^ (k - 1) / (k ! : ℝ)) +
      (8 * (Δ : ℝ) ^ 4 / (L : ℝ)) * (μ ^ (k - 1) / (k ! : ℝ)) +
      (4 * (Δ : ℝ) ^ 4 / (L : ℝ)) * (μ ^ (k - 1) / (k ! : ℝ)) +
      (4 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (k : ℝ) * (μ ^ (k - 1) / (k ! : ℝ)) +
      (4 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (k : ℝ) * (μ ^ (k - 1) / (k ! : ℝ)) +
      (1 / (L : ℝ)) * (k : ℝ) ^ 2 * (μ ^ (k - 1) / (k ! : ℝ)) := by ring
  linarith

/-- Sharp Stage 2 sum lower bound for fixed `l < K₁`:
for `1 ≤ Δ` and `10000 * Δ ^ 4 ≤ L`,
`#C(l, 0, 0) * exp(λ^2) * (1 - (16 * l * Δ^2 + 86 * Δ^4) / L) ≤ ∑_{p < K₂} #C(l, p, 0)`. -/
private lemma sum_pairingClass_multi_ge (d : V → ℕ)
    (hΔ : 1 ≤ Finset.univ.sup d)
    (hL : 10000 * (Finset.univ.sup d) ^ 4 ≤ ∑ v : V, d v)
    (l : ℕ) (hl : l < 6 * Finset.univ.sup d + Nat.log 2 (∑ v : V, d v) + 1) :
    (#(pairingClass d l 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) *
        (1 - (16 * (l : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2 +
          86 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 4) / ((∑ v : V, d v : ℕ) : ℝ)) ≤
      ∑ p ∈ Finset.range (6 * (Finset.univ.sup d) ^ 2 + Nat.log 2 (∑ v : V, d v) + 1),
        (#(pairingClass d l p 0) : ℝ) := by
  set Δ := Finset.univ.sup d
  set L := ∑ v : V, d v
  set K₂ : ℕ := 6 * Δ ^ 2 + Nat.log 2 L + 1
  by_cases hC0 : #(pairingClass d l 0 0) = 0
  · rw [hC0]; simp only [Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rcases cutoff_bounds hΔ hL with ⟨hΔ2, hΔ3, hΔ4, _, hlog2sq, h20K1, h20K2, _, hlogΔ⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hLR : 10000 * (Δ : ℝ) ^ 4 ≤ L := by exact_mod_cast hL
  have hlogR : 50 * ((Nat.log 2 L + 1 : ℕ) : ℝ) ^ 2 ≤ L := by exact_mod_cast hlog2sq
  have hlam_nn : 0 ≤ configLambda d := configLambda_nonneg d
  have hlam_le : configLambda d ≤ (Δ : ℝ) / 2 := configLambda_le_half_sup d
  have hC0pos : (0 : ℝ) < #(pairingClass d l 0 0) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)
  set μ : ℝ := (configLambda d) ^ 2
  have hμ_nn : 0 ≤ μ := by positivity
  have hμ_le : μ ≤ (Δ : ℝ) ^ 2 / 4 := by
    calc μ = (configLambda d) ^ 2 := rfl
      _ ≤ ((Δ : ℝ) / 2) ^ 2 := pow_le_pow_left₀ hlam_nn hlam_le 2
      _ = (Δ : ℝ) ^ 2 / 4 := by ring
  let a : ℕ → ℝ := fun q ↦ (#(pairingClass d l q 0) : ℝ) / (#(pairingClass d l 0 0) : ℝ)
  have ha0 : a 0 = 1 := by simp [a, hC0pos.ne']
  have ha_ub : ∀ q, q ≤ K₂ + 2 → a q ≤ 8 * (μ ^ q / (q ! : ℝ)) := fun q hq ↦ by
    have hcond : 2 * (2 * l + 4 * (K₂ + 2) + 10 * Δ ^ 2) ≤ L := by
      have : Δ ≤ Δ ^ 4 := hΔ2.trans (hΔ3.trans hΔ4)
      have : Δ ^ 2 ≤ Δ ^ 4 := hΔ3.trans hΔ4
      omega
    have hS2 := card_pairingClass_multi_le_sharp d l (K₂ + 2) hΔ hcond q hq
    have hexp_arg : (4 * (2 * (l : ℝ) + 10 * (Δ : ℝ) ^ 2) / (L : ℝ)) * (q : ℝ) +
        (16 / (L : ℝ)) * (q : ℝ) ^ 2 ≤ 2 := by
      have hlR : (l : ℝ) ≤ 6 * (Δ : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : l ≤ 6 * Δ + (Nat.log 2 L + 1))
      have hqR : (q : ℝ) ≤ 8 * (Δ : ℝ) ^ 2 + ((Nat.log 2 L + 1 : ℕ) : ℝ) := by
        have : 1 ≤ Δ ^ 2 := Nat.one_le_pow 2 Δ hΔ
        exact_mod_cast (by omega : q ≤ 8 * Δ ^ 2 + (Nat.log 2 L + 1))
      rw [show (4 * (2 * (l : ℝ) + 10 * (Δ : ℝ) ^ 2) / (L : ℝ)) * (q : ℝ) +
          (16 / (L : ℝ)) * (q : ℝ) ^ 2 =
          ((8 * (l : ℝ) + 40 * (Δ : ℝ) ^ 2) * (q : ℝ) + 16 * (q : ℝ) ^ 2) / (L : ℝ) by ring,
        div_le_iff₀ hLpos]
      exact stage2_sharp_exp_arg_le_two hΔR hLR (by positivity) hlogR hlogΔ
        hlR (Nat.cast_nonneg _) hqR
    have hexp2 : Real.exp 2 ≤ 8 := by
      have h1 : Real.exp 1 ≤ 2.8 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ (2.8 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h1 2
        _ ≤ 8 := by norm_num
    have hexp_le : Real.exp ((4 * (2 * (l : ℝ) + 10 * (Δ : ℝ) ^ 2) / (L : ℝ)) * (q : ℝ) +
        (16 / (L : ℝ)) * (q : ℝ) ^ 2) ≤ 8 :=
      (Real.exp_le_exp.mpr hexp_arg).trans hexp2
    dsimp only [a]
    rw [div_le_iff₀ hC0pos]
    calc (#(pairingClass d l q 0) : ℝ)
        ≤ (#(pairingClass d l 0 0) : ℝ) * (μ ^ q / (q ! : ℝ)) *
            Real.exp ((4 * (2 * (l : ℝ) + 10 * (Δ : ℝ) ^ 2) / (L : ℝ)) * (q : ℝ) +
              (16 / (L : ℝ)) * (q : ℝ) ^ 2) := hS2
      _ ≤ (#(pairingClass d l 0 0) : ℝ) * (μ ^ q / (q ! : ℝ)) * 8 := by gcongr
      _ = 8 * (μ ^ q / (q ! : ℝ)) * (#(pairingClass d l 0 0) : ℝ) := by ring
  set α₀ : ℝ := (16 * (l : ℝ) * (Δ : ℝ) ^ 2 + 24 * (Δ : ℝ) ^ 4) / (L : ℝ)
  set α₁ : ℝ := 40 * (Δ : ℝ) ^ 2 / (L : ℝ)
  set α₂ : ℝ := 1 / (L : ℝ)
  have hdef := deficit_le_of_step (a := a) (μ' := μ) (μp := μ) (α₀ := α₀) (α₁ := α₁) (α₂ := α₂)
    (K := K₂) ha0 hμ_nn le_rfl (by positivity) (by positivity) (by positivity)
    (fun k hk1 hkK ↦ stage2_deficit_step d hΔ hL l hl hC0 ha_ub k hk1 hkK)
  have hsum_def : ∑ p ∈ Finset.range K₂, μ ^ p / (p ! : ℝ) - ∑ p ∈ Finset.range K₂, a p ≤
      (α₀ + α₁ * (μ + 1) + α₂ * (μ ^ 2 + 3 * μ + 1)) * Real.exp μ := by
    have hK2pos : 1 ≤ K₂ := by omega
    rw [← Finset.sum_sub_distrib, show K₂ = (K₂ - 1) + 1 by omega, Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ha0, sub_self, add_zero]
    have h1 : ∑ j ∈ Finset.range (K₂ - 1), (μ ^ (j + 1) / ((j + 1)! : ℝ) - a (j + 1)) ≤
        ∑ j ∈ Finset.range (K₂ - 1),
          (α₀ * ((j + 1 : ℕ) : ℝ) + α₁ * ((j + 1 : ℕ) : ℝ) ^ 2 + α₂ * ((j + 1 : ℕ) : ℝ) ^ 3) *
            (μ ^ j / ((j + 1)! : ℝ)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj' : j < K₂ - 1 := Finset.mem_range.mp hj
      simpa only [Nat.add_sub_cancel] using hdef (j + 1) (by omega) (by omega)
    exact h1.trans (sum_deficit_bound_le hμ_nn (by positivity) (by positivity) (by positivity) _)
  have htail : Real.exp μ - ∑ p ∈ Finset.range K₂, μ ^ p / (p ! : ℝ) ≤
      (2 * (Δ : ℝ) ^ 4 / (L : ℝ)) * Real.exp μ := by
    have h4μ : 4 * μ ≤ (K₂ : ℝ) := by
      have : (Δ : ℝ) ^ 2 ≤ (K₂ : ℝ) := by exact_mod_cast (by omega : Δ ^ 2 ≤ K₂)
      linarith
    have h1 := exp_sub_sum_range_le hμ_nn (by omega : 1 ≤ K₂) h4μ
    have hrat : 3 * μ / (K₂ : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 6 * (Δ : ℝ) ^ 2 ≤ (K₂ : ℝ) := by exact_mod_cast (by omega : 6 * Δ ^ 2 ≤ K₂)
      linarith
    have hpow : (3 * μ / (K₂ : ℝ)) ^ K₂ ≤ 1 / (L : ℝ) := by
      calc (3 * μ / (K₂ : ℝ)) ^ K₂
          ≤ (1 / 2 : ℝ) ^ K₂ := pow_le_pow_left₀ (by positivity) hrat K₂
        _ ≤ (1 / 2 : ℝ) ^ (Nat.log 2 L + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        _ ≤ 1 / (L : ℝ) := half_pow_log2_succ_le (by omega)
    have h1le_exp : 1 ≤ Real.exp μ := Real.one_le_exp hμ_nn
    have hΔ4ge1 : (1 : ℝ) ≤ (Δ : ℝ) ^ 4 := one_le_pow₀ hΔR
    calc Real.exp μ - ∑ p ∈ Finset.range K₂, μ ^ p / (p ! : ℝ)
        ≤ 2 * (3 * μ / (K₂ : ℝ)) ^ K₂ := h1
      _ ≤ 2 * (1 / (L : ℝ)) := by gcongr
      _ = 2 / (L : ℝ) := by ring
      _ ≤ (2 * (Δ : ℝ) ^ 4 / (L : ℝ)) * 1 := by rw [mul_one]; gcongr; linarith
      _ ≤ (2 * (Δ : ℝ) ^ 4 / (L : ℝ)) * Real.exp μ := by gcongr
  have hα_tot : α₀ + α₁ * (μ + 1) + α₂ * (μ ^ 2 + 3 * μ + 1) + 2 * (Δ : ℝ) ^ 4 / (L : ℝ) ≤
      (16 * (l : ℝ) * (Δ : ℝ) ^ 2 + 86 * (Δ : ℝ) ^ 4) / (L : ℝ) := by
    simp only [α₀, α₁, α₂]
    have hμ2 : μ ^ 2 ≤ (Δ : ℝ) ^ 4 / 16 := by
      calc μ ^ 2 ≤ ((Δ : ℝ) ^ 2 / 4) ^ 2 := pow_le_pow_left₀ hμ_nn hμ_le 2
        _ = (Δ : ℝ) ^ 4 / 16 := by ring
    have hΔ24 : (Δ : ℝ) ^ 2 ≤ (Δ : ℝ) ^ 4 := by exact_mod_cast (hΔ3.trans hΔ4)
    have hΔ14 : (1 : ℝ) ≤ (Δ : ℝ) ^ 4 := one_le_pow₀ hΔR
    have h40μ : 40 * (Δ : ℝ) ^ 2 * μ ≤ 10 * (Δ : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hμ_le (show (0 : ℝ) ≤ 40 * (Δ : ℝ) ^ 2 by positivity)
      linarith [show 40 * (Δ : ℝ) ^ 2 * ((Δ : ℝ) ^ 2 / 4) = 10 * (Δ : ℝ) ^ 4 by ring]
    have h3μ : 3 * μ ≤ (Δ : ℝ) ^ 4 := by linarith
    rw [show (16 * (l : ℝ) * (Δ : ℝ) ^ 2 + 24 * (Δ : ℝ) ^ 4) / (L : ℝ) +
        40 * (Δ : ℝ) ^ 2 / (L : ℝ) * (μ + 1) +
        1 / (L : ℝ) * (μ ^ 2 + 3 * μ + 1) + 2 * (Δ : ℝ) ^ 4 / (L : ℝ) =
        (16 * (l : ℝ) * (Δ : ℝ) ^ 2 + 26 * (Δ : ℝ) ^ 4 + 40 * (Δ : ℝ) ^ 2 * μ +
          40 * (Δ : ℝ) ^ 2 + μ ^ 2 + 3 * μ + 1) / (L : ℝ) by ring]
    apply div_le_div_of_nonneg_right _ hLpos.le
    linarith
  have hsum_a_ge : Real.exp μ * (1 - (16 * (l : ℝ) * (Δ : ℝ) ^ 2 + 86 * (Δ : ℝ) ^ 4) / (L : ℝ)) ≤
      ∑ p ∈ Finset.range K₂, a p := by
    have hmul := mul_le_mul_of_nonneg_right hα_tot (Real.exp_pos μ).le
    linarith
  have hsum_eq : ∑ p ∈ Finset.range K₂, a p =
      (∑ p ∈ Finset.range K₂, (#(pairingClass d l p 0) : ℝ)) / (#(pairingClass d l 0 0) : ℝ) := by
    simp only [a, div_eq_mul_inv, ← Finset.sum_mul]
  rw [hsum_eq, le_div_iff₀ hC0pos] at hsum_a_ge
  linarith

/-- Sharp lower bound on `#(pairingFinset (HalfEdge d))`:
for `Even L`, `1 ≤ Δ`, and `10000 * Δ ^ 4 ≤ L`,
`#C(0, 0, 0) * exp(λ + λ^2 - 430 * Δ^4 / L) ≤ #(pairingFinset (HalfEdge d))`. -/
private lemma card_pairingFinset_ge_sharp (d : V → ℕ)
    (heven : Even (∑ v : V, d v))
    (hΔ : 1 ≤ Finset.univ.sup d)
    (hL : 10000 * (Finset.univ.sup d) ^ 4 ≤ ∑ v : V, d v) :
    (#(pairingClass d 0 0 0) : ℝ) *
        Real.exp (configLambda d + (configLambda d) ^ 2 -
          430 * (((Finset.univ.sup d : ℕ) : ℝ) ^ 4 / ((∑ v : V, d v : ℕ) : ℝ))) ≤
      (#(pairingFinset (HalfEdge d)) : ℝ) := by
  set Δ := Finset.univ.sup d
  set L := ∑ v : V, d v
  set K₁ : ℕ := 6 * Δ + Nat.log 2 L + 1
  set K₂ : ℕ := 6 * Δ ^ 2 + Nat.log 2 L + 1
  rcases cutoff_bounds hΔ hL with ⟨hΔ2, hΔ3, hΔ4, hL10000, hlog2sq, h20K1, h20K2, _, hlogΔ⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hLR : 10000 * (Δ : ℝ) ^ 4 ≤ L := by exact_mod_cast hL
  have hlogR : 50 * ((Nat.log 2 L + 1 : ℕ) : ℝ) ^ 2 ≤ L := by exact_mod_cast hlog2sq
  have hlam_nn : 0 ≤ configLambda d := configLambda_nonneg d
  have hlam_le : configLambda d ≤ (Δ : ℝ) / 2 := configLambda_le_half_sup d
  have hL2 : (degFactorialTwo d : ℝ) = 2 * (L : ℝ) * configLambda d :=
    degFactorialTwo_eq_two_mul_sum_mul_configLambda (by omega)
  have h1000Δ3 : 1000 * (Finset.univ.sup d) ^ 3 ≤ ∑ v : V, d v :=
    (Nat.mul_le_mul_right _ (by omega : 1000 ≤ 10000)).trans
      (Nat.mul_le_mul_left 10000 hΔ4 |>.trans hL)
  have hC0pos : (0 : ℝ) < #(pairingClass d 0 0 0) :=
    Nat.cast_pos.mpr (card_pairingClass_zero_pos d heven h1000Δ3)
  let b : ℕ → ℝ := fun k ↦ (#(pairingClass d k 0 0) : ℝ) / (#(pairingClass d 0 0 0) : ℝ)
  have hb0 : b 0 = 1 := by simp [b, hC0pos.ne']
  have hb_ub : ∀ q, q ≤ K₁ → b q ≤ 2 * ((configLambda d) ^ q / (q ! : ℝ)) := fun q hq ↦ by
    have hcond1 : 2 * (2 * K₁ + 6 * Δ ^ 2) ≤ L := by
      have : Δ ^ 2 ≤ Δ ^ 4 := hΔ3.trans hΔ4
      omega
    have hS1 := card_pairingClass_loop_le_sharp d K₁ hΔ hcond1 q hq
    have hexp_arg :
        (12 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (q : ℝ) + (4 / (L : ℝ)) * (q : ℝ) ^ 2 ≤ 1 / 2 := by
      have hqR : (q : ℝ) ≤ 6 * (Δ : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : q ≤ 6 * Δ + (Nat.log 2 L + 1))
      rw [show (12 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (q : ℝ) + (4 / (L : ℝ)) * (q : ℝ) ^ 2 =
          (12 * (Δ : ℝ) ^ 2 * (q : ℝ) + 4 * (q : ℝ) ^ 2) / (L : ℝ) by ring,
        div_le_iff₀ hLpos]
      have harg := stage1_sharp_exp_arg_le_half hΔR hLR (by positivity) hlogR hlogΔ
        (Nat.cast_nonneg _) hqR
      linarith
    have hexp_le : Real.exp ((12 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (q : ℝ) +
        (4 / (L : ℝ)) * (q : ℝ) ^ 2) ≤ 2 := by
      linarith [exp_le_one_add_two_mul (by positivity) hexp_arg]
    dsimp only [b]
    rw [div_le_iff₀ hC0pos]
    calc (#(pairingClass d q 0 0) : ℝ)
        ≤ (#(pairingClass d 0 0 0) : ℝ) * ((configLambda d) ^ q / (q ! : ℝ)) *
            Real.exp ((12 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (q : ℝ) + (4 / (L : ℝ)) * (q : ℝ) ^ 2) := hS1
      _ ≤ (#(pairingClass d 0 0 0) : ℝ) * ((configLambda d) ^ q / (q ! : ℝ)) * 2 := by gcongr
      _ = 2 * ((configLambda d) ^ q / (q ! : ℝ)) * (#(pairingClass d 0 0 0) : ℝ) := by ring
  set β₀ : ℝ := 4 * (Δ : ℝ) ^ 3 / (L : ℝ)
  set β₁ : ℝ := 4 * (Δ : ℝ) / (L : ℝ)
  have hstep : ∀ k, 1 ≤ k → k ≤ K₁ →
      (configLambda d / (k : ℝ)) * b (k - 1) - b k ≤
        (β₀ + β₁ * (k : ℝ) + 0 * (k : ℝ) ^ 2) * ((configLambda d) ^ (k - 1) / (k ! : ℝ)) := by
    intro k hk1 hkK
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hfac_k : (k : ℝ) * ((k - 1)! : ℝ) = (k ! : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : k ≠ 0)
    have hrawN := card_pairingClass_loop_mul_ge d k hk1
    have hsubR : (degFactorialTwo d : ℝ) - 4 * ((k - 1 : ℕ) : ℝ) * (Δ : ℝ) ≤
        ((degFactorialTwo d - 4 * (k - 1) * Δ : ℕ) : ℝ) := by
      have hR : (degFactorialTwo d : ℝ) ≤
          ((degFactorialTwo d - 4 * (k - 1) * Δ : ℕ) : ℝ) + 4 * ((k - 1 : ℕ) : ℝ) * (Δ : ℝ) := by
        exact_mod_cast (le_tsub_add (a := 4 * (k - 1) * Δ) (b := degFactorialTwo d))
      linarith
    have hrawR : (#(pairingClass d (k - 1) 0 0) : ℝ) *
        ((degFactorialTwo d : ℝ) - 4 * ((k - 1 : ℕ) : ℝ) * (Δ : ℝ)) ≤
        (#(pairingClass d k 0 0) : ℝ) * (2 * (k : ℝ) * (L : ℝ)) +
        (#(pairingClass d k 1 0) : ℝ) * (8 * (k : ℝ)) := by
      have hcast : (#(pairingClass d (k - 1) 0 0) : ℝ) *
          ((degFactorialTwo d - 4 * (k - 1) * Δ : ℕ) : ℝ) ≤
          (#(pairingClass d k 0 0) : ℝ) * (2 * (k : ℝ) * (L : ℝ)) +
          (#(pairingClass d k 1 0) : ℝ) * (8 * (k : ℝ)) := by exact_mod_cast hrawN
      exact (mul_le_mul_of_nonneg_left hsubR (Nat.cast_nonneg _)).trans hcast
    set D : ℝ := (#(pairingClass d 0 0 0) : ℝ) * (2 * (k : ℝ) * (L : ℝ))
    have hDpos : 0 < D := by positivity
    have hdiv_step : (configLambda d / (k : ℝ)) * b (k - 1) - b k ≤
        (2 * ((k - 1 : ℕ) : ℝ) * (Δ : ℝ) / ((k : ℝ) * (L : ℝ))) * b (k - 1) +
        (4 / (L : ℝ)) * ((#(pairingClass d k 1 0) : ℝ) / (#(pairingClass d 0 0 0) : ℝ)) := by
      have h1 := div_le_div_of_nonneg_right hrawR hDpos.le
      have hlhs_eq : (#(pairingClass d (k - 1) 0 0) : ℝ) *
          ((degFactorialTwo d : ℝ) - 4 * ((k - 1 : ℕ) : ℝ) * (Δ : ℝ)) / D =
          (configLambda d / (k : ℝ)) * b (k - 1) -
          (2 * ((k - 1 : ℕ) : ℝ) * (Δ : ℝ) / ((k : ℝ) * (L : ℝ))) * b (k - 1) := by
        simp only [D, b, hL2]; field_simp; ring
      have hrhs_eq : ((#(pairingClass d k 0 0) : ℝ) * (2 * (k : ℝ) * (L : ℝ)) +
          (#(pairingClass d k 1 0) : ℝ) * (8 * (k : ℝ))) / D =
          b k + (4 / (L : ℝ)) *
            ((#(pairingClass d k 1 0) : ℝ) / (#(pairingClass d 0 0 0) : ℝ)) := by
        simp only [D, b]; field_simp; ring
      rw [hlhs_eq, hrhs_eq] at h1
      linarith
    have hpow_k : (configLambda d) ^ k = configLambda d * (configLambda d) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have ht1 : (2 * ((k - 1 : ℕ) : ℝ) * (Δ : ℝ) / ((k : ℝ) * (L : ℝ))) * b (k - 1) ≤
        β₁ * (k : ℝ) * ((configLambda d) ^ (k - 1) / (k ! : ℝ)) := by
      have hb1 := hb_ub (k - 1) (by omega)
      have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      calc (2 * ((k - 1 : ℕ) : ℝ) * (Δ : ℝ) / ((k : ℝ) * (L : ℝ))) * b (k - 1)
          ≤ (2 * (k : ℝ) * (Δ : ℝ) / ((k : ℝ) * (L : ℝ))) *
              (2 * ((configLambda d) ^ (k - 1) / ((k - 1)! : ℝ))) :=
            mul_le_mul (by gcongr) hb1 (by dsimp only [b]; positivity) (by positivity)
        _ = β₁ * (k : ℝ) * ((configLambda d) ^ (k - 1) / (k ! : ℝ)) := by
            simp only [β₁]; rw [← hfac_k]; field_simp; ring
    have ht2 : (4 / (L : ℝ)) * ((#(pairingClass d k 1 0) : ℝ) / (#(pairingClass d 0 0 0) : ℝ)) ≤
        β₀ * ((configLambda d) ^ (k - 1) / (k ! : ℝ)) := by
      have hcond2 : 2 * (2 * k + 4 * 1 + 10 * Δ ^ 2) ≤ L := by
        have : Δ ^ 2 ≤ Δ ^ 4 := hΔ3.trans hΔ4
        omega
      have hm1 := card_pairingClass_multi_le_coarse d k 1 hΔ hcond2 1 le_rfl
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hm1
      have hm1' : (#(pairingClass d k 1 0) : ℝ) / (#(pairingClass d 0 0 0) : ℝ) ≤
          b k * (4 * (configLambda d) ^ 2) := by
        dsimp only [b]; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hm1 hC0pos.le
      have hbk := hb_ub k hkK
      have hlam3 : (configLambda d) ^ 3 ≤ (Δ : ℝ) ^ 3 / 8 := by
        have h1 : (configLambda d) ^ 3 ≤ ((Δ : ℝ) / 2) ^ 3 := pow_le_pow_left₀ hlam_nn hlam_le 3
        linarith [show ((Δ : ℝ) / 2) ^ 3 = (Δ : ℝ) ^ 3 / 8 by ring]
      calc (4 / (L : ℝ)) * ((#(pairingClass d k 1 0) : ℝ) / (#(pairingClass d 0 0 0) : ℝ))
          ≤ (4 / (L : ℝ)) * (b k * (4 * (configLambda d) ^ 2)) := by gcongr
        _ ≤ (4 / (L : ℝ)) * ((2 * ((configLambda d) ^ k / (k ! : ℝ))) *
              (4 * (configLambda d) ^ 2)) := by gcongr
        _ = (32 * (configLambda d) ^ 3 / (L : ℝ)) * ((configLambda d) ^ (k - 1) / (k ! : ℝ)) := by
            rw [hpow_k]; ring
        _ ≤ β₀ * ((configLambda d) ^ (k - 1) / (k ! : ℝ)) := by
            simp only [β₀]
            have h32 : 32 * (configLambda d) ^ 3 / (L : ℝ) ≤ 4 * (Δ : ℝ) ^ 3 / (L : ℝ) := by
              apply div_le_div_of_nonneg_right _ hLpos.le
              linarith
            exact mul_le_mul_of_nonneg_right h32 (by positivity)
    have hsum_err : (β₀ + β₁ * (k : ℝ) + 0 * (k : ℝ) ^ 2) *
        ((configLambda d) ^ (k - 1) / (k ! : ℝ)) =
        β₁ * (k : ℝ) * ((configLambda d) ^ (k - 1) / (k ! : ℝ)) +
        β₀ * ((configLambda d) ^ (k - 1) / (k ! : ℝ)) := by ring
    linarith
  have hdef := deficit_le_of_step hb0 hlam_nn le_rfl (by positivity) (by positivity) le_rfl hstep
  have hsum_def : ∑ l ∈ Finset.range K₁, (configLambda d) ^ l / (l ! : ℝ) -
      ∑ l ∈ Finset.range K₁, b l ≤
      (β₀ + β₁ * (configLambda d + 1)) * Real.exp (configLambda d) := by
    have hK1pos : 1 ≤ K₁ := by omega
    rw [← Finset.sum_sub_distrib, show K₁ = (K₁ - 1) + 1 by omega, Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, hb0, sub_self, add_zero]
    have h1 : ∑ j ∈ Finset.range (K₁ - 1),
          ((configLambda d) ^ (j + 1) / ((j + 1)! : ℝ) - b (j + 1)) ≤
        ∑ j ∈ Finset.range (K₁ - 1),
          (β₀ * ((j + 1 : ℕ) : ℝ) + β₁ * ((j + 1 : ℕ) : ℝ) ^ 2 + 0 * ((j + 1 : ℕ) : ℝ) ^ 3) *
            ((configLambda d) ^ j / ((j + 1)! : ℝ)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj' : j < K₁ - 1 := Finset.mem_range.mp hj
      simpa only [Nat.add_sub_cancel] using hdef (j + 1) (by omega) (by omega)
    have h2 := sum_deficit_bound_le (μ := configLambda d) (α₀ := β₀) (α₁ := β₁) (α₂ := 0)
      hlam_nn (by positivity) (by positivity) le_rfl (K₁ - 1)
    exact (h1.trans h2).trans_eq (by ring)
  have htail : Real.exp (configLambda d) - ∑ l ∈ Finset.range K₁, (configLambda d) ^ l / (l ! : ℝ) ≤
      (2 * (Δ : ℝ) ^ 4 / (L : ℝ)) * Real.exp (configLambda d) := by
    have h4l : 4 * configLambda d ≤ (K₁ : ℝ) := by
      have : 2 * (Δ : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast (by omega : 2 * Δ ≤ K₁)
      linarith
    have h1 := exp_sub_sum_range_le hlam_nn (by omega : 1 ≤ K₁) h4l
    have hrat : 3 * configLambda d / (K₁ : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 6 * (Δ : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast (by omega : 6 * Δ ≤ K₁)
      linarith
    have hpow : (3 * configLambda d / (K₁ : ℝ)) ^ K₁ ≤ 1 / (L : ℝ) := by
      calc (3 * configLambda d / (K₁ : ℝ)) ^ K₁
          ≤ (1 / 2 : ℝ) ^ K₁ := pow_le_pow_left₀ (by positivity) hrat K₁
        _ ≤ (1 / 2 : ℝ) ^ (Nat.log 2 L + 1) :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        _ ≤ 1 / (L : ℝ) := half_pow_log2_succ_le (by omega)
    have h1le_exp : 1 ≤ Real.exp (configLambda d) := Real.one_le_exp hlam_nn
    have hΔ4ge1 : (1 : ℝ) ≤ (Δ : ℝ) ^ 4 := one_le_pow₀ hΔR
    calc Real.exp (configLambda d) - ∑ l ∈ Finset.range K₁, (configLambda d) ^ l / (l ! : ℝ)
        ≤ 2 * (3 * configLambda d / (K₁ : ℝ)) ^ K₁ := h1
      _ ≤ 2 * (1 / (L : ℝ)) := by gcongr
      _ = 2 / (L : ℝ) := by ring
      _ ≤ (2 * (Δ : ℝ) ^ 4 / (L : ℝ)) * 1 := by rw [mul_one]; gcongr; linarith
      _ ≤ (2 * (Δ : ℝ) ^ 4 / (L : ℝ)) * Real.exp (configLambda d) := by gcongr
  have hsum_b_ge : Real.exp (configLambda d) * (1 - 12 * (Δ : ℝ) ^ 4 / (L : ℝ)) ≤
      ∑ l ∈ Finset.range K₁, b l := by
    have hβ : β₀ + β₁ * (configLambda d + 1) + 2 * (Δ : ℝ) ^ 4 / (L : ℝ) ≤
        12 * (Δ : ℝ) ^ 4 / (L : ℝ) := by
      simp only [β₀, β₁]
      have hΔ14 : (Δ : ℝ) ≤ (Δ : ℝ) ^ 4 := by exact_mod_cast (hΔ2.trans (hΔ3.trans hΔ4))
      have hΔ24 : (Δ : ℝ) ^ 2 ≤ (Δ : ℝ) ^ 4 := by exact_mod_cast (hΔ3.trans hΔ4)
      have hΔ34 : (Δ : ℝ) ^ 3 ≤ (Δ : ℝ) ^ 4 := by exact_mod_cast hΔ4
      rw [show 4 * (Δ : ℝ) ^ 3 / (L : ℝ) + 4 * (Δ : ℝ) / (L : ℝ) * (configLambda d + 1) +
          2 * (Δ : ℝ) ^ 4 / (L : ℝ) =
          (4 * (Δ : ℝ) ^ 3 + 4 * (Δ : ℝ) * configLambda d + 4 * (Δ : ℝ) + 2 * (Δ : ℝ) ^ 4) /
            (L : ℝ) by ring]
      apply div_le_div_of_nonneg_right _ hLpos.le
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hβ (Real.exp_pos (configLambda d)).le
    linarith
  have hsum_b_le : ∑ l ∈ Finset.range K₁, b l ≤ 2 * Real.exp (configLambda d) := by
    calc ∑ l ∈ Finset.range K₁, b l
        ≤ ∑ l ∈ Finset.range K₁, 2 * ((configLambda d) ^ l / (l ! : ℝ)) :=
          Finset.sum_le_sum fun l hl ↦ hb_ub l (Finset.mem_range.mp hl).le
      _ = 2 * ∑ l ∈ Finset.range K₁, (configLambda d) ^ l / (l ! : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ 2 * Real.exp (configLambda d) := by gcongr; exact Real.sum_le_exp_of_nonneg hlam_nn K₁
  have hsum_lb_le : ∑ l ∈ Finset.range K₁, (l : ℝ) * b l ≤
      (Δ : ℝ) * Real.exp (configLambda d) := by
    calc ∑ l ∈ Finset.range K₁, (l : ℝ) * b l
        ≤ ∑ l ∈ Finset.range K₁, (l : ℝ) * (2 * ((configLambda d) ^ l / (l ! : ℝ))) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          exact mul_le_mul_of_nonneg_left (hb_ub l (Finset.mem_range.mp hl).le) (Nat.cast_nonneg _)
      _ = 2 * ∑ l ∈ Finset.range K₁, (l : ℝ) * (configLambda d) ^ l / (l ! : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ ≤ 2 * (configLambda d * Real.exp (configLambda d)) := by
          gcongr; exact sum_mul_pow_div_factorial_le hlam_nn K₁
      _ ≤ (Δ : ℝ) * Real.exp (configLambda d) := by
          have := mul_le_mul_of_nonneg_right hlam_le (Real.exp_pos (configLambda d)).le
          linarith
  have hcomb_b : Real.exp (configLambda d) * (1 - 210 * (Δ : ℝ) ^ 4 / (L : ℝ)) ≤
      ∑ l ∈ Finset.range K₁,
        b l * (1 - (16 * (l : ℝ) * (Δ : ℝ) ^ 2 + 86 * (Δ : ℝ) ^ 4) / (L : ℝ)) := by
    have hsplit : ∑ l ∈ Finset.range K₁,
        b l * (1 - (16 * (l : ℝ) * (Δ : ℝ) ^ 2 + 86 * (Δ : ℝ) ^ 4) / (L : ℝ)) =
        ∑ l ∈ Finset.range K₁, b l -
        (16 * (Δ : ℝ) ^ 2 / (L : ℝ)) * ∑ l ∈ Finset.range K₁, (l : ℝ) * b l -
        (86 * (Δ : ℝ) ^ 4 / (L : ℝ)) * ∑ l ∈ Finset.range K₁, b l := by
      have hrew : ∀ l : ℕ,
          b l * (1 - (16 * (l : ℝ) * (Δ : ℝ) ^ 2 + 86 * (Δ : ℝ) ^ 4) / (L : ℝ)) =
          b l - (16 * (Δ : ℝ) ^ 2 / (L : ℝ)) * ((l : ℝ) * b l) -
            (86 * (Δ : ℝ) ^ 4 / (L : ℝ)) * b l := fun l ↦ by ring
      simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left hsum_lb_le
      (show 0 ≤ 16 * (Δ : ℝ) ^ 2 / (L : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsum_b_le
      (show 0 ≤ 86 * (Δ : ℝ) ^ 4 / (L : ℝ) by positivity)
    have hΔ34 : (Δ : ℝ) ^ 3 ≤ (Δ : ℝ) ^ 4 := by exact_mod_cast hΔ4
    have h3 : 16 * (Δ : ℝ) ^ 2 / (L : ℝ) * ((Δ : ℝ) * Real.exp (configLambda d)) ≤
        16 * (Δ : ℝ) ^ 4 / (L : ℝ) * Real.exp (configLambda d) := by
      have : 16 * (Δ : ℝ) ^ 2 / (L : ℝ) * ((Δ : ℝ) * Real.exp (configLambda d)) =
          16 * (Δ : ℝ) ^ 3 / (L : ℝ) * Real.exp (configLambda d) := by ring
      rw [this]; gcongr
    have h210 : Real.exp (configLambda d) * (1 - 210 * (Δ : ℝ) ^ 4 / (L : ℝ)) ≤
        Real.exp (configLambda d) * (1 - 12 * (Δ : ℝ) ^ 4 / (L : ℝ)) -
        16 * (Δ : ℝ) ^ 4 / (L : ℝ) * Real.exp (configLambda d) -
        86 * (Δ : ℝ) ^ 4 / (L : ℝ) * (2 * Real.exp (configLambda d)) := by
      have hnn : 0 ≤ (Δ : ℝ) ^ 4 / (L : ℝ) * Real.exp (configLambda d) := by positivity
      linarith [show Real.exp (configLambda d) * (1 - 12 * (Δ : ℝ) ^ 4 / (L : ℝ)) -
        16 * (Δ : ℝ) ^ 4 / (L : ℝ) * Real.exp (configLambda d) -
        86 * (Δ : ℝ) ^ 4 / (L : ℝ) * (2 * Real.exp (configLambda d)) -
        Real.exp (configLambda d) * (1 - 210 * (Δ : ℝ) ^ 4 / (L : ℝ)) =
        10 * ((Δ : ℝ) ^ 4 / (L : ℝ) * Real.exp (configLambda d)) by ring]
    linarith
  have hlow_ge : (#(pairingClass d 0 0 0) : ℝ) *
      Real.exp (configLambda d + (configLambda d) ^ 2) *
        (1 - 210 * ((Δ : ℝ) ^ 4 / (L : ℝ))) ≤
      ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂, (#(pairingClass d l p 0) : ℝ) := by
    have hstep1 : (#(pairingClass d 0 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) *
        (Real.exp (configLambda d) * (1 - 210 * (Δ : ℝ) ^ 4 / (L : ℝ))) ≤
        ∑ l ∈ Finset.range K₁, (#(pairingClass d l 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) *
          (1 - (16 * (l : ℝ) * (Δ : ℝ) ^ 2 + 86 * (Δ : ℝ) ^ 4) / (L : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hcomb_b
        (show 0 ≤ (#(pairingClass d 0 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) by positivity)
      refine hmul.trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [b]
      field_simp [hC0pos.ne']
    have hstep2 : ∑ l ∈ Finset.range K₁, (#(pairingClass d l 0 0) : ℝ) *
        Real.exp ((configLambda d) ^ 2) *
          (1 - (16 * (l : ℝ) * (Δ : ℝ) ^ 2 + 86 * (Δ : ℝ) ^ 4) / (L : ℝ)) ≤
        ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂, (#(pairingClass d l p 0) : ℝ) :=
      Finset.sum_le_sum fun l hl ↦ sum_pairingClass_multi_ge d hΔ hL l (Finset.mem_range.mp hl)
    calc (#(pairingClass d 0 0 0) : ℝ) * Real.exp (configLambda d + (configLambda d) ^ 2) *
            (1 - 210 * ((Δ : ℝ) ^ 4 / (L : ℝ)))
        = (#(pairingClass d 0 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) *
            (Real.exp (configLambda d) * (1 - 210 * (Δ : ℝ) ^ 4 / (L : ℝ))) := by
          rw [Real.exp_add]; ring
      _ ≤ ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂, (#(pairingClass d l p 0) : ℝ) :=
          hstep1.trans hstep2
  have hsub_P : ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂, (#(pairingClass d l p 0) : ℝ) ≤
      (#(pairingFinset (HalfEdge d)) : ℝ) := by
    have h1 : ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂, (#(pairingClass d l p 0) : ℝ) ≤
        ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂,
          ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ) := by
      refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun p _ ↦ ?_
      exact Finset.single_le_sum
        (f := fun t ↦ (#(pairingClass d l p t) : ℝ))
        (fun t _ ↦ Nat.cast_nonneg _)
        (Finset.mem_range.mpr (Nat.succ_pos (p * Δ)))
    have h2 : (∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂,
          ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ)) =
        (#((pairingFinset (HalfEdge d)).filter fun σ ↦
          loopCount σ < K₁ ∧ multiPairCount σ < K₂) : ℝ) := by
      exact_mod_cast (card_filter_lt_eq_sum_pairingClass d K₁ K₂).symm
    have h3 : (#((pairingFinset (HalfEdge d)).filter fun σ ↦
          loopCount σ < K₁ ∧ multiPairCount σ < K₂) : ℝ) ≤
        (#(pairingFinset (HalfEdge d)) : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    linarith
  have hsmall : 210 * ((Δ : ℝ) ^ 4 / (L : ℝ)) ≤ 1 / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hLpos]; linarith
  have hexp_ge : Real.exp (-(430 * ((Δ : ℝ) ^ 4 / (L : ℝ)))) ≤
      1 - 210 * ((Δ : ℝ) ^ 4 / (L : ℝ)) := by
    have h1 : Real.exp (-(420 * ((Δ : ℝ) ^ 4 / (L : ℝ)))) ≤
        1 - 210 * ((Δ : ℝ) ^ 4 / (L : ℝ)) := by
      have hlog := neg_two_mul_le_log_one_sub (x := 210 * ((Δ : ℝ) ^ 4 / (L : ℝ)))
        (by positivity) hsmall
      have hpos : 0 < 1 - 210 * ((Δ : ℝ) ^ 4 / (L : ℝ)) := by linarith
      rw [Real.le_log_iff_exp_le hpos] at hlog
      rw [show -(2 * (210 * ((Δ : ℝ) ^ 4 / (L : ℝ)))) = -(420 * ((Δ : ℝ) ^ 4 / (L : ℝ))) by ring]
        at hlog
      exact hlog
    have h2 : Real.exp (-(430 * ((Δ : ℝ) ^ 4 / (L : ℝ)))) ≤
        Real.exp (-(420 * ((Δ : ℝ) ^ 4 / (L : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      have : (0 : ℝ) ≤ (Δ : ℝ) ^ 4 / (L : ℝ) := by positivity
      linarith
    exact h2.trans h1
  have hpre_nn : 0 ≤ (#(pairingClass d 0 0 0) : ℝ) *
      Real.exp (configLambda d + (configLambda d) ^ 2) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  calc (#(pairingClass d 0 0 0) : ℝ) *
          Real.exp (configLambda d + (configLambda d) ^ 2 - 430 * ((Δ : ℝ) ^ 4 / (L : ℝ)))
      = (#(pairingClass d 0 0 0) : ℝ) * Real.exp (configLambda d + (configLambda d) ^ 2) *
          Real.exp (-(430 * ((Δ : ℝ) ^ 4 / (L : ℝ)))) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ (#(pairingClass d 0 0 0) : ℝ) * Real.exp (configLambda d + (configLambda d) ^ 2) *
          (1 - 210 * ((Δ : ℝ) ^ 4 / (L : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_ge hpre_nn
    _ ≤ (#(pairingFinset (HalfEdge d)) : ℝ) := hlow_ge.trans hsub_P

end LowerBounds

/-! ### Section 2: Main Non-Asymptotic and Asymptotic Simplicity Probability Theorems -/

section MainTheorems

/-- **Explicit non-asymptotic log-asymptotic bound for configuration model simplicity**:
for any finite degree sequence `d : V → ℕ` with even total degree `L = ∑ v, d v` and
`10000 * Δ ^ 4 ≤ L` (where `Δ = Finset.univ.sup d`),
`|Real.log ((configPairingMeasure d).real {σ | IsSimplePairing σ}) + λ(d) + λ(d) ^ 2| ≤`
`1200 * Δ ^ 4 / L`. -/
theorem abs_log_configPairingMeasure_real_isSimplePairing_add_le [DecidableEq V] (d : V → ℕ)
    [MeasurableSpace (Equiv.Perm (HalfEdge d))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge d))]
    (heven : Even (∑ v : V, d v))
    (hL : 10000 * (Finset.univ.sup d) ^ 4 ≤ ∑ v : V, d v) :
    |Real.log ((configPairingMeasure d).real {σ | IsSimplePairing σ}) +
        configLambda d + (configLambda d) ^ 2| ≤
      1200 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 4 / ((∑ v : V, d v : ℕ) : ℝ) := by
  by_cases hΔ0 : Finset.univ.sup d = 0
  · rw [configPairingMeasure_real_isSimplePairing_of_sup_eq_zero hΔ0,
      configLambda_eq_zero_of_sup_eq_zero hΔ0, hΔ0]
    simp
  have hΔ : 1 ≤ Finset.univ.sup d := Nat.pos_of_ne_zero hΔ0
  set Δ := Finset.univ.sup d
  set L := ∑ v : V, d v
  set K₁ : ℕ := 6 * Δ + Nat.log 2 L + 1
  set K₂ : ℕ := 6 * Δ ^ 2 + Nat.log 2 L + 1
  rcases cutoff_bounds hΔ hL with ⟨hΔ2, hΔ3, hΔ4, hL10000, _, h20K1, h20K2, _, _⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL10000R : (10000 : ℝ) ≤ L := by exact_mod_cast hL10000
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hLR : 10000 * (Δ : ℝ) ^ 4 ≤ L := by exact_mod_cast hL
  have hlam_nn : 0 ≤ configLambda d := configLambda_nonneg d
  have hlam_le : configLambda d ≤ (Δ : ℝ) / 2 := configLambda_le_half_sup d
  have hPpos : (0 : ℝ) < #(pairingFinset (HalfEdge d)) := by
    have hne : (pairingFinset (HalfEdge d)).Nonempty :=
      pairingFinset_nonempty_iff.mpr (by rwa [card_halfEdge])
    exact Nat.cast_pos.mpr hne.card_pos
  have h1000Δ3 : 1000 * (Finset.univ.sup d) ^ 3 ≤ ∑ v : V, d v :=
    (Nat.mul_le_mul_right _ (by omega : 1000 ≤ 10000)).trans
      (Nat.mul_le_mul_left 10000 hΔ4 |>.trans hL)
  have hC0pos : (0 : ℝ) < #(pairingClass d 0 0 0) :=
    Nat.cast_pos.mpr (card_pairingClass_zero_pos d heven h1000Δ3)
  set p := (configPairingMeasure d).real {σ | IsSimplePairing σ}
  have hp_eq : p = (#(pairingClass d 0 0 0) : ℝ) / (#(pairingFinset (HalfEdge d)) : ℝ) :=
    configPairingMeasure_real_isSimplePairing d
  have hp_pos : 0 < p := by rw [hp_eq]; positivity
  have hlog_ge : -(configLambda d + (configLambda d) ^ 2 + 1200 * ((Δ : ℝ) ^ 4 / (L : ℝ))) ≤
      Real.log p := by
    have htail1 : (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K₁ ≤ loopCount σ) : ℝ) ≤
        (#(pairingFinset (HalfEdge d)) : ℝ) / (L : ℝ) := by
      have h1 := card_loopCount_ge_le d heven (by omega : 1 ≤ K₁) (by omega)
      have hrat : 6 * configLambda d / (K₁ : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : 6 * (Δ : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast (by omega : 6 * Δ ≤ K₁)
        linarith
      have hpow : (6 * configLambda d / (K₁ : ℝ)) ^ K₁ ≤ 1 / (L : ℝ) := by
        calc (6 * configLambda d / (K₁ : ℝ)) ^ K₁
            ≤ (1 / 2 : ℝ) ^ K₁ := pow_le_pow_left₀ (by positivity) hrat K₁
          _ ≤ (1 / 2 : ℝ) ^ (Nat.log 2 L + 1) :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ ≤ 1 / (L : ℝ) := half_pow_log2_succ_le (by omega)
      calc (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K₁ ≤ loopCount σ) : ℝ)
          ≤ (#(pairingFinset (HalfEdge d)) : ℝ) * (6 * configLambda d / (K₁ : ℝ)) ^ K₁ := h1
        _ ≤ (#(pairingFinset (HalfEdge d)) : ℝ) * (1 / (L : ℝ)) := by gcongr
        _ = (#(pairingFinset (HalfEdge d)) : ℝ) / (L : ℝ) := by ring
    have htail2 : (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K₂ ≤ multiPairCount σ) : ℝ) ≤
        (#(pairingFinset (HalfEdge d)) : ℝ) / (L : ℝ) := by
      have h1 := card_multiPairCount_ge_le d heven (by omega : 1 ≤ K₂) (by omega)
      have hlam2 : (configLambda d) ^ 2 ≤ (Δ : ℝ) ^ 2 / 4 := by nlinarith
      have hrat : 12 * (configLambda d) ^ 2 / (K₂ : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : 6 * (Δ : ℝ) ^ 2 ≤ (K₂ : ℝ) := by exact_mod_cast (by omega : 6 * Δ ^ 2 ≤ K₂)
        linarith
      have hpow : (12 * (configLambda d) ^ 2 / (K₂ : ℝ)) ^ K₂ ≤ 1 / (L : ℝ) := by
        calc (12 * (configLambda d) ^ 2 / (K₂ : ℝ)) ^ K₂
            ≤ (1 / 2 : ℝ) ^ K₂ := pow_le_pow_left₀ (by positivity) hrat K₂
          _ ≤ (1 / 2 : ℝ) ^ (Nat.log 2 L + 1) :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ ≤ 1 / (L : ℝ) := half_pow_log2_succ_le (by omega)
      calc (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K₂ ≤ multiPairCount σ) : ℝ)
          ≤ (#(pairingFinset (HalfEdge d)) : ℝ) * (12 * (configLambda d) ^ 2 / (K₂ : ℝ)) ^ K₂ := h1
        _ ≤ (#(pairingFinset (HalfEdge d)) : ℝ) * (1 / (L : ℝ)) := by gcongr
        _ = (#(pairingFinset (HalfEdge d)) : ℝ) / (L : ℝ) := by ring
    have hcov : (#(pairingFinset (HalfEdge d)) : ℝ) * (1 - 2 / (L : ℝ)) ≤
        (#(pairingClass d 0 0 0) : ℝ) *
          Real.exp (configLambda d + (configLambda d) ^ 2 + 270 * ((Δ : ℝ) ^ 4 / (L : ℝ))) := by
      have hpart : (#((pairingFinset (HalfEdge d)).filter fun σ ↦
          loopCount σ < K₁ ∧ multiPairCount σ < K₂) : ℝ) =
          ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂,
            ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ) := by
        exact_mod_cast card_filter_lt_eq_sum_pairingClass d K₁ K₂
      have hle_all : (#(pairingFinset (HalfEdge d)) : ℝ) ≤
          (#((pairingFinset (HalfEdge d)).filter fun σ ↦
              loopCount σ < K₁ ∧ multiPairCount σ < K₂) : ℝ) +
          (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K₁ ≤ loopCount σ) : ℝ) +
          (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K₂ ≤ multiPairCount σ) : ℝ) := by
        exact_mod_cast card_pairingFinset_le_low_add_tails d K₁ K₂
      have hlow_ub : ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂,
            ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ) ≤
          (#(pairingClass d 0 0 0) : ℝ) *
            Real.exp (configLambda d + (configLambda d) ^ 2 + 270 * ((Δ : ℝ) ^ 4 / (L : ℝ))) :=
        sum_low_defect_le d hΔ hL
      have hring_p : (#(pairingFinset (HalfEdge d)) : ℝ) * (1 - 2 / (L : ℝ)) =
          (#(pairingFinset (HalfEdge d)) : ℝ) -
            (#(pairingFinset (HalfEdge d)) : ℝ) / (L : ℝ) -
            (#(pairingFinset (HalfEdge d)) : ℝ) / (L : ℝ) := by ring
      linarith
    have h2L : 2 / (L : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hLpos]; linarith
    have h1sub_pos : 0 < 1 - 2 / (L : ℝ) := by linarith
    have h1sub_ge : Real.exp (-(4 / (L : ℝ))) ≤ 1 - 2 / (L : ℝ) := by
      have h := neg_two_mul_le_log_one_sub (x := 2 / (L : ℝ)) (by positivity) h2L
      rw [Real.le_log_iff_exp_le h1sub_pos] at h
      rw [show -(2 * (2 / (L : ℝ))) = -(4 / (L : ℝ)) by ring] at h
      exact h
    have hp_ge : Real.exp (-(configLambda d + (configLambda d) ^ 2 +
        274 * ((Δ : ℝ) ^ 4 / (L : ℝ)))) ≤ p := by
      have hΔ4ge1 : (1 : ℝ) ≤ (Δ : ℝ) ^ 4 := one_le_pow₀ hΔR
      have h4le : 4 / (L : ℝ) ≤ 4 * ((Δ : ℝ) ^ 4 / (L : ℝ)) := by
        rw [mul_div_assoc']; gcongr; linarith
      rw [hp_eq, le_div_iff₀ hPpos]
      calc Real.exp (-(configLambda d + (configLambda d) ^ 2 + 274 * ((Δ : ℝ) ^ 4 / (L : ℝ)))) *
              (#(pairingFinset (HalfEdge d)) : ℝ)
          ≤ Real.exp (-(configLambda d + (configLambda d) ^ 2 + 270 * ((Δ : ℝ) ^ 4 / (L : ℝ)))) *
              Real.exp (-(4 / (L : ℝ))) * (#(pairingFinset (HalfEdge d)) : ℝ) := by
            rw [← Real.exp_add]
            gcongr; linarith
        _ ≤ Real.exp (-(configLambda d + (configLambda d) ^ 2 + 270 * ((Δ : ℝ) ^ 4 / (L : ℝ)))) *
              (1 - 2 / (L : ℝ)) * (#(pairingFinset (HalfEdge d)) : ℝ) := by gcongr
        _ = Real.exp (-(configLambda d + (configLambda d) ^ 2 + 270 * ((Δ : ℝ) ^ 4 / (L : ℝ)))) *
              ((#(pairingFinset (HalfEdge d)) : ℝ) * (1 - 2 / (L : ℝ))) := by ring
        _ ≤ Real.exp (-(configLambda d + (configLambda d) ^ 2 + 270 * ((Δ : ℝ) ^ 4 / (L : ℝ)))) *
              ((#(pairingClass d 0 0 0) : ℝ) *
                Real.exp (configLambda d + (configLambda d) ^ 2 +
                  270 * ((Δ : ℝ) ^ 4 / (L : ℝ)))) := by
            gcongr
        _ = (#(pairingClass d 0 0 0) : ℝ) := by
            rw [mul_comm (#(pairingClass d 0 0 0) : ℝ), ← mul_assoc, ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, one_mul]
    have hlog1 := (Real.le_log_iff_exp_le hp_pos).mpr hp_ge
    have : (0 : ℝ) ≤ (Δ : ℝ) ^ 4 / (L : ℝ) := by positivity
    linarith
  have hlog_le : Real.log p ≤
      -(configLambda d + (configLambda d) ^ 2) + 1200 * ((Δ : ℝ) ^ 4 / (L : ℝ)) := by
    have hP_ge := card_pairingFinset_ge_sharp d heven hΔ hL
    have hp_le : p ≤ Real.exp (-(configLambda d + (configLambda d) ^ 2) +
        430 * ((Δ : ℝ) ^ 4 / (L : ℝ))) := by
      rw [hp_eq, div_le_iff₀ hPpos]
      calc (#(pairingClass d 0 0 0) : ℝ)
          = Real.exp (-(configLambda d + (configLambda d) ^ 2) + 430 * ((Δ : ℝ) ^ 4 / (L : ℝ))) *
              ((#(pairingClass d 0 0 0) : ℝ) *
                Real.exp (configLambda d + (configLambda d) ^ 2 -
                  430 * ((Δ : ℝ) ^ 4 / (L : ℝ)))) := by
            rw [mul_comm (#(pairingClass d 0 0 0) : ℝ), ← mul_assoc, ← Real.exp_add]
            have : (-(configLambda d + (configLambda d) ^ 2) + 430 * ((Δ : ℝ) ^ 4 / (L : ℝ))) +
                (configLambda d + (configLambda d) ^ 2 - 430 * ((Δ : ℝ) ^ 4 / (L : ℝ))) = 0 := by
              ring
            rw [this, Real.exp_zero, one_mul]
        _ ≤ Real.exp (-(configLambda d + (configLambda d) ^ 2) + 430 * ((Δ : ℝ) ^ 4 / (L : ℝ))) *
              (#(pairingFinset (HalfEdge d)) : ℝ) := by gcongr
    have hlog1 := (Real.log_le_iff_le_exp hp_pos).mpr hp_le
    have : (0 : ℝ) ≤ (Δ : ℝ) ^ 4 / (L : ℝ) := by positivity
    linarith
  rw [abs_le]
  have hrew : 1200 * ((Δ : ℝ) ^ 4 / (L : ℝ)) = 1200 * (Δ : ℝ) ^ 4 / (L : ℝ) := by ring
  constructor <;> linarith

/-- **Two-sided non-asymptotic exponential bounds for configuration model simplicity**:
for any finite degree sequence `d : V → ℕ` with even total degree `L = ∑ v, d v` and
`10000 * Δ ^ 4 ≤ L` (where `Δ = Finset.univ.sup d`),
`exp (-λ - λ^2 - 1200 * Δ^4 / L) ≤ P(IsSimplePairing) ≤ exp (-λ - λ^2 + 1200 * Δ^4 / L)`. -/
theorem configPairingMeasure_real_isSimplePairing_bounds [DecidableEq V] (d : V → ℕ)
    [MeasurableSpace (Equiv.Perm (HalfEdge d))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge d))]
    (heven : Even (∑ v : V, d v))
    (hL : 10000 * (Finset.univ.sup d) ^ 4 ≤ ∑ v : V, d v) :
    Real.exp (-configLambda d - (configLambda d) ^ 2 -
        1200 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 4 / ((∑ v : V, d v : ℕ) : ℝ)) ≤
      (configPairingMeasure d).real {σ | IsSimplePairing σ} ∧
    (configPairingMeasure d).real {σ | IsSimplePairing σ} ≤
      Real.exp (-configLambda d - (configLambda d) ^ 2 +
        1200 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 4 / ((∑ v : V, d v : ℕ) : ℝ)) := by
  have hlog := abs_log_configPairingMeasure_real_isSimplePairing_add_le d heven hL
  rw [abs_le] at hlog
  have hpos : 0 < (configPairingMeasure d).real {σ | IsSimplePairing σ} := by
    have hΔ3 : 1000 * (Finset.univ.sup d) ^ 3 ≤ ∑ v : V, d v := by
      have h1 : (Finset.univ.sup d) ^ 3 ≤ (Finset.univ.sup d) ^ 4 := by
        by_cases h0 : Finset.univ.sup d = 0
        · simp [h0]
        · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) (by omega)
      omega
    exact (Real.exp_pos _).trans_le
      (configPairingMeasure_real_isSimplePairing_exp_lower d heven hΔ3)
  constructor
  · exact (Real.le_log_iff_exp_le hpos).mp (by linarith)
  · exact (Real.log_le_iff_le_exp hpos).mp (by linarith)

/-- **McKay–Wormald asymptotic simplicity probability**: along any filter `l` on finite degree
sequences `d i : V i → ℕ` with eventually even total degree and `Δ(d i) ^ 4 / L(d i) → 0`,
`(configPairingMeasure (d i)).real {σ | IsSimplePairing σ} / exp (-λ(d i) - λ(d i) ^ 2) → 1`. -/
theorem tendsto_configPairingMeasure_real_isSimplePairing_div_exp
    {ι : Type*} {l : Filter ι}
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (d : ∀ i, V i → ℕ)
    [∀ i, MeasurableSpace (Equiv.Perm (HalfEdge (d i)))]
    [∀ i, MeasurableSingletonClass (Equiv.Perm (HalfEdge (d i)))]
    (heven : ∀ᶠ i in l, Even (∑ v : V i, d i v))
    (hΔL : Tendsto (fun i ↦ ((Finset.univ.sup (d i) : ℕ) : ℝ) ^ 4 /
        ((∑ v : V i, d i v : ℕ) : ℝ)) l (nhds 0)) :
    Tendsto (fun i ↦
        (configPairingMeasure (d i)).real {σ | IsSimplePairing σ} /
          Real.exp (-configLambda (d i) - (configLambda (d i)) ^ 2))
      l (nhds 1) := by
  have hsmall : ∀ᶠ i in l,
      ((Finset.univ.sup (d i) : ℕ) : ℝ) ^ 4 / ((∑ v : V i, d i v : ℕ) : ℝ) < 1 / 10000 :=
    hΔL.eventually (gt_mem_nhds (by norm_num))
  have hbounds : ∀ᶠ i in l,
      Real.exp (-1200 * (((Finset.univ.sup (d i) : ℕ) : ℝ) ^ 4 /
          ((∑ v : V i, d i v : ℕ) : ℝ))) ≤
        (configPairingMeasure (d i)).real {σ | IsSimplePairing σ} /
          Real.exp (-configLambda (d i) - (configLambda (d i)) ^ 2) ∧
      (configPairingMeasure (d i)).real {σ | IsSimplePairing σ} /
          Real.exp (-configLambda (d i) - (configLambda (d i)) ^ 2) ≤
        Real.exp (1200 * (((Finset.univ.sup (d i) : ℕ) : ℝ) ^ 4 /
          ((∑ v : V i, d i v : ℕ) : ℝ))) := by
    filter_upwards [heven, hsmall] with i hi_even hi_small
    have hL : 10000 * (Finset.univ.sup (d i)) ^ 4 ≤ ∑ v : V i, d i v := by
      by_cases hL0 : ∑ v : V i, d i v = 0
      · have hd0 : ∀ v : V i, d i v = 0 := fun v ↦
          (Finset.sum_eq_zero_iff.mp hL0) v (Finset.mem_univ v)
        have hsup0 : Finset.univ.sup (d i) = 0 :=
          Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ ↦ (hd0 v).le)
        rw [hsup0, hL0]; norm_num
      · have hLpos : (0 : ℝ) < (∑ v : V i, d i v : ℕ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
        rw [div_lt_iff₀ hLpos] at hi_small
        have hR : (10000 : ℝ) * ((Finset.univ.sup (d i) : ℕ) : ℝ) ^ 4 ≤
            ((∑ v : V i, d i v : ℕ) : ℝ) := by linarith
        exact_mod_cast hR
    rcases configPairingMeasure_real_isSimplePairing_bounds (d i) hi_even hL with ⟨hlo, hhi⟩
    have hepos : 0 < Real.exp (-configLambda (d i) - (configLambda (d i)) ^ 2) := Real.exp_pos _
    constructor
    · rw [le_div_iff₀ hepos, ← Real.exp_add]
      refine (Real.exp_le_exp.mpr ?_).trans hlo
      ring_nf; rfl
    · rw [div_le_iff₀ hepos, ← Real.exp_add]
      refine hhi.trans (Real.exp_le_exp.mpr ?_)
      ring_nf; rfl
  have hexp0 : ContinuousAt Real.exp 0 := Real.continuous_exp.continuousAt
  have hlo_lim : Tendsto (fun i ↦ Real.exp (-1200 * (((Finset.univ.sup (d i) : ℕ) : ℝ) ^ 4 /
      ((∑ v : V i, d i v : ℕ) : ℝ)))) l (nhds 1) := by
    have h0 : Tendsto (fun i ↦ -1200 * (((Finset.univ.sup (d i) : ℕ) : ℝ) ^ 4 /
        ((∑ v : V i, d i v : ℕ) : ℝ))) l (nhds 0) := by
      simpa using hΔL.const_mul (-1200 : ℝ)
    have hcomp := hexp0.tendsto.comp h0
    rwa [Real.exp_zero] at hcomp
  have hhi_lim : Tendsto (fun i ↦ Real.exp (1200 * (((Finset.univ.sup (d i) : ℕ) : ℝ) ^ 4 /
      ((∑ v : V i, d i v : ℕ) : ℝ)))) l (nhds 1) := by
    have h0 : Tendsto (fun i ↦ 1200 * (((Finset.univ.sup (d i) : ℕ) : ℝ) ^ 4 /
        ((∑ v : V i, d i v : ℕ) : ℝ))) l (nhds 0) := by
      simpa using hΔL.const_mul (1200 : ℝ)
    have hcomp := hexp0.tendsto.comp h0
    rwa [Real.exp_zero] at hcomp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

end MainTheorems

/-! ### Section 3: Residual Degree-Sequence Comparison -/

section ResidualComparison

/-- **Stability of `configLambda` under degree reduction**:
if `r v ≤ d v` for all `v` and `∑ v, (d v - r v) ≤ 2 * m`, then
`|configLambda r - configLambda d| ≤ 2 * m * Δ / L`, where `Δ = Finset.univ.sup d` and
`L = ∑ v, d v`. -/
theorem abs_configLambda_sub_le {d r : V → ℕ} {m : ℕ}
    (hrd : ∀ v, r v ≤ d v)
    (hsum : ∑ v : V, (d v - r v) ≤ 2 * m) :
    |configLambda r - configLambda d| ≤
      2 * (m : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) / ((∑ v : V, d v : ℕ) : ℝ) := by
  set L_d : ℕ := ∑ v : V, d v
  set L_r : ℕ := ∑ v : V, r v
  set Δ : ℕ := Finset.univ.sup d
  by_cases hLd0 : L_d = 0
  · have hd0 : ∀ v : V, d v = 0 := fun v ↦ (Finset.sum_eq_zero_iff.mp hLd0) v (Finset.mem_univ v)
    have hr0 : ∀ v : V, r v = 0 := fun v ↦ Nat.eq_zero_of_le_zero ((hrd v).trans (hd0 v).le)
    have hΔ0 : Δ = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ ↦ (hd0 v).le)
    have hΔr0 : Finset.univ.sup r = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ ↦ (hr0 v).le)
    rw [configLambda_eq_zero_of_sup_eq_zero hΔ0, configLambda_eq_zero_of_sup_eq_zero hΔr0, hΔ0]
    simp
  have hLd_pos : (0 : ℝ) < L_d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hLd0)
  have hLr_le_Ld : L_r ≤ L_d := Finset.sum_le_sum fun v _ ↦ hrd v
  have hsup_le : Finset.univ.sup r ≤ Δ :=
    Finset.sup_le fun v _ ↦ (hrd v).trans (Finset.le_sup (Finset.mem_univ v))
  have hdiff_L : L_d - L_r = ∑ v : V, (d v - r v) := by
    have hadd : L_r + ∑ v : V, (d v - r v) = L_d := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ Nat.add_sub_of_le (hrd v)
    omega
  by_cases hLr0 : L_r = 0
  · have hr0 : ∀ v : V, r v = 0 := fun v ↦ (Finset.sum_eq_zero_iff.mp hLr0) v (Finset.mem_univ v)
    have hΔr0 : Finset.univ.sup r = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ ↦ (hr0 v).le)
    rw [configLambda_eq_zero_of_sup_eq_zero hΔr0, zero_sub, abs_neg,
      abs_of_nonneg (configLambda_nonneg d)]
    have hLd_le_2m : (L_d : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : L_d ≤ 2 * m)
    have hlam_le : configLambda d ≤ (Δ : ℝ) / 2 := configLambda_le_half_sup d
    have h1 : (Δ : ℝ) / 2 ≤ 2 * (m : ℝ) * (Δ : ℝ) / (L_d : ℝ) := by
      rw [le_div_iff₀ hLd_pos]; nlinarith
    exact hlam_le.trans h1
  have hLr_pos : (0 : ℝ) < L_r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hLr0)
  have hL2_le : degFactorialTwo r ≤ degFactorialTwo d := by
    rw [degFactorialTwo_def, degFactorialTwo_def]
    exact Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul (hrd v) (Nat.sub_le_sub_right (hrd v) 1)
  have hL2_diff : degFactorialTwo d - degFactorialTwo r ≤ 4 * m * Δ := by
    have h1 : degFactorialTwo d - degFactorialTwo r =
        ∑ v : V, (d v * (d v - 1) - r v * (r v - 1)) := by
      have hadd : degFactorialTwo r + ∑ v : V, (d v * (d v - 1) - r v * (r v - 1)) =
          degFactorialTwo d := by
        rw [degFactorialTwo_def, degFactorialTwo_def, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ Nat.add_sub_of_le ?_
        exact Nat.mul_le_mul (hrd v) (Nat.sub_le_sub_right (hrd v) 1)
      omega
    rw [h1]
    have hterm : ∀ v ∈ (Finset.univ : Finset V),
        d v * (d v - 1) - r v * (r v - 1) ≤ 2 * Δ * (d v - r v) := fun v _ ↦ by
      have hv : d v ≤ Δ := Finset.le_sup (Finset.mem_univ v)
      have hrv : r v ≤ d v := hrd v
      rcases Nat.eq_zero_or_pos (r v) with hr0 | hrpos
      · rw [hr0]; simp only [Nat.zero_sub, mul_zero, Nat.sub_zero]
        calc d v * (d v - 1) ≤ d v * d v := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ ≤ Δ * d v := Nat.mul_le_mul_right _ hv
          _ ≤ 2 * Δ * d v := Nat.mul_le_mul_right _ (by omega)
      · have hprod : d v * (d v - 1) - r v * (r v - 1) = (d v - r v) * (d v + r v - 1) := by
          zify [hrv, Nat.one_le_iff_ne_zero.mpr (by omega : d v ≠ 0),
            Nat.one_le_iff_ne_zero.mpr (by omega : r v ≠ 0),
            Nat.one_le_iff_ne_zero.mpr (by omega : d v + r v ≠ 0),
            Nat.mul_le_mul hrv (Nat.sub_le_sub_right hrv 1)]
          ring
        rw [hprod, mul_comm]
        exact Nat.mul_le_mul_right _ (by omega)
    calc ∑ v : V, (d v * (d v - 1) - r v * (r v - 1))
        ≤ ∑ v : V, (2 * Δ * (d v - r v)) := Finset.sum_le_sum hterm
      _ = 2 * Δ * ∑ v : V, (d v - r v) := by rw [← Finset.mul_sum]
      _ ≤ 2 * Δ * (2 * m) := Nat.mul_le_mul_left _ hsum
      _ = 4 * m * Δ := by ring
  set A : ℝ := ((degFactorialTwo d - degFactorialTwo r : ℕ) : ℝ) / (2 * (L_d : ℝ))
  set B : ℝ := configLambda r * (((L_d - L_r : ℕ) : ℝ) / (L_d : ℝ))
  have hdecomp : configLambda d - configLambda r = A - B := by
    have hd_lam : configLambda d = (degFactorialTwo d : ℝ) / (2 * (L_d : ℝ)) := configLambda_def d
    have hr_lam : configLambda r = (degFactorialTwo r : ℝ) / (2 * (L_r : ℝ)) := configLambda_def r
    rw [hd_lam]
    simp only [A, B, hr_lam, Nat.cast_sub hL2_le, Nat.cast_sub hLr_le_Ld]
    field_simp [hLd_pos.ne', hLr_pos.ne']; ring
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := mul_nonneg (configLambda_nonneg r) (by positivity)
  have hA_le : A ≤ 2 * (m : ℝ) * (Δ : ℝ) / (L_d : ℝ) := by
    simp only [A]
    have hR : ((degFactorialTwo d - degFactorialTwo r : ℕ) : ℝ) ≤ 4 * (m : ℝ) * (Δ : ℝ) := by
      exact_mod_cast hL2_diff
    rw [div_le_div_iff₀ (by positivity) hLd_pos]
    nlinarith
  have hB_le : B ≤ 2 * (m : ℝ) * (Δ : ℝ) / (L_d : ℝ) := by
    simp only [B]
    have hlam_r : configLambda r ≤ (Δ : ℝ) / 2 :=
      (configLambda_le_half_sup r).trans (by
        have : ((Finset.univ.sup r : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hsup_le
        linarith)
    have hdiff_R : ((L_d - L_r : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      exact_mod_cast (by omega : L_d - L_r ≤ 2 * m)
    have h1 : configLambda r * (((L_d - L_r : ℕ) : ℝ) / (L_d : ℝ)) ≤
        (m : ℝ) * (Δ : ℝ) / (L_d : ℝ) :=
      calc configLambda r * (((L_d - L_r : ℕ) : ℝ) / (L_d : ℝ))
          ≤ ((Δ : ℝ) / 2) * (2 * (m : ℝ) / (L_d : ℝ)) :=
            mul_le_mul hlam_r (div_le_div_of_nonneg_right hdiff_R hLd_pos.le)
              (by positivity) (by positivity)
        _ = (m : ℝ) * (Δ : ℝ) / (L_d : ℝ) := by ring
    have hnn : (0 : ℝ) ≤ (m : ℝ) * (Δ : ℝ) / (L_d : ℝ) := by positivity
    linarith [show 2 * (m : ℝ) * (Δ : ℝ) / (L_d : ℝ) = 2 * ((m : ℝ) * (Δ : ℝ) / (L_d : ℝ)) by ring]
  rw [show configLambda r - configLambda d = -(configLambda d - configLambda r) by ring,
    abs_neg, hdecomp, abs_le]
  constructor <;> linarith

/-- **Residual degree-sequence simplicity ratio comparison**:
if `r v ≤ d v` for all `v`, `∑ v, (d v - r v) ≤ 2 * m`, both total degrees are even,
`10000 * Δ ^ 4 ≤ ∑ v, r v`, and `16 * m * Δ ^ 2 ≤ ∑ v, r v` (where `Δ = Finset.univ.sup d`), then
`|P_r(IsSimplePairing) / P_d(IsSimplePairing) - 1| ≤ (4800 * Δ ^ 4 + 8 * m * Δ ^ 2) / ∑ v, r v`. -/
theorem abs_configPairingMeasure_real_isSimplePairing_div_sub_one_le [DecidableEq V]
    {d r : V → ℕ} {m : ℕ}
    [MeasurableSpace (Equiv.Perm (HalfEdge d))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge d))]
    [MeasurableSpace (Equiv.Perm (HalfEdge r))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge r))]
    (hrd : ∀ v, r v ≤ d v)
    (hsum : ∑ v : V, (d v - r v) ≤ 2 * m)
    (heven_d : Even (∑ v : V, d v))
    (heven_r : Even (∑ v : V, r v))
    (hL_r : 10000 * (Finset.univ.sup d) ^ 4 ≤ ∑ v : V, r v)
    (hm : 16 * m * (Finset.univ.sup d) ^ 2 ≤ ∑ v : V, r v) :
    |(configPairingMeasure r).real {σ | IsSimplePairing σ} /
        (configPairingMeasure d).real {σ | IsSimplePairing σ} - 1| ≤
      (4800 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 4 +
        8 * (m : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2) /
        ((∑ v : V, r v : ℕ) : ℝ) := by
  by_cases hΔ0 : Finset.univ.sup d = 0
  · have hsup_r0 : Finset.univ.sup r = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun v _ ↦
        (hrd v).trans ((Finset.le_sup (Finset.mem_univ v)).trans hΔ0.le))
    rw [configPairingMeasure_real_isSimplePairing_of_sup_eq_zero hΔ0,
      configPairingMeasure_real_isSimplePairing_of_sup_eq_zero hsup_r0, hΔ0]
    simp
  have hΔ : 1 ≤ Finset.univ.sup d := Nat.pos_of_ne_zero hΔ0
  set Δ := Finset.univ.sup d
  set L_d := ∑ v : V, d v
  set L_r := ∑ v : V, r v
  have hsup_r_le : Finset.univ.sup r ≤ Δ :=
    Finset.sup_le fun v _ ↦ (hrd v).trans (Finset.le_sup (Finset.mem_univ v))
  have hLr_le_Ld : L_r ≤ L_d := Finset.sum_le_sum fun v _ ↦ hrd v
  have hΔ4ge1 : 1 ≤ Δ ^ 4 := one_le_pow₀ hΔ
  have hLr_pos : (0 : ℝ) < L_r := by exact_mod_cast (by omega : 0 < L_r)
  have hLd_pos : (0 : ℝ) < L_d := by exact_mod_cast (by omega : 0 < L_d)
  have hLr_le_LdR : (L_r : ℝ) ≤ (L_d : ℝ) := by exact_mod_cast hLr_le_Ld
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hL_d_cond : 10000 * Δ ^ 4 ≤ L_d := hL_r.trans hLr_le_Ld
  have hL_r_cond : 10000 * (Finset.univ.sup r) ^ 4 ≤ L_r :=
    (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left hsup_r_le 4)).trans hL_r
  have hlog_d := abs_log_configPairingMeasure_real_isSimplePairing_add_le d heven_d hL_d_cond
  have hlog_r := abs_log_configPairingMeasure_real_isSimplePairing_add_le r heven_r hL_r_cond
  have hlam_diff := abs_configLambda_sub_le hrd hsum
  have hΔ34 : Δ ^ 3 ≤ Δ ^ 4 := Nat.pow_le_pow_right hΔ (by omega)
  have h1000_d : 1000 * (Finset.univ.sup d) ^ 3 ≤ ∑ v : V, d v :=
    (Nat.mul_le_mul_right _ (by omega : 1000 ≤ 10000)).trans
      ((Nat.mul_le_mul_left 10000 hΔ34).trans hL_d_cond)
  have hPd_pos : 0 < (configPairingMeasure d).real {σ | IsSimplePairing σ} :=
    (Real.exp_pos _).trans_le
      (configPairingMeasure_real_isSimplePairing_exp_lower d heven_d h1000_d)
  have hPr_pos : 0 < (configPairingMeasure r).real {σ | IsSimplePairing σ} := by
    have h1 : (Finset.univ.sup r) ^ 3 ≤ Δ ^ 4 :=
      (Nat.pow_le_pow_left hsup_r_le 3).trans hΔ34
    have h1000_r : 1000 * (Finset.univ.sup r) ^ 3 ≤ ∑ v : V, r v :=
      (Nat.mul_le_mul_right _ (by omega : 1000 ≤ 10000)).trans
        ((Nat.mul_le_mul_left 10000 h1).trans hL_r)
    exact (Real.exp_pos _).trans_le
      (configPairingMeasure_real_isSimplePairing_exp_lower r heven_r h1000_r)
  set x : ℝ := Real.log ((configPairingMeasure r).real {σ | IsSimplePairing σ} /
      (configPairingMeasure d).real {σ | IsSimplePairing σ})
  have hexp_x : Real.exp x = (configPairingMeasure r).real {σ | IsSimplePairing σ} /
      (configPairingMeasure d).real {σ | IsSimplePairing σ} :=
    Real.exp_log (div_pos hPr_pos hPd_pos)
  have hx_eq : x =
      (Real.log ((configPairingMeasure r).real {σ | IsSimplePairing σ}) +
        configLambda r + (configLambda r) ^ 2) -
      (Real.log ((configPairingMeasure d).real {σ | IsSimplePairing σ}) +
        configLambda d + (configLambda d) ^ 2) -
      (configLambda r - configLambda d) * (1 + configLambda r + configLambda d) := by
    simp only [x, Real.log_div hPr_pos.ne' hPd_pos.ne']; ring
  have hlam_sum : 1 + configLambda r + configLambda d ≤ 2 * (Δ : ℝ) := by
    have h1 : configLambda r ≤ (Δ : ℝ) / 2 :=
      (configLambda_le_half_sup r).trans (by
        have : ((Finset.univ.sup r : ℕ) : ℝ) ≤ Δ := by exact_mod_cast hsup_r_le
        linarith)
    have h2 : configLambda d ≤ (Δ : ℝ) / 2 := configLambda_le_half_sup d
    linarith
  have hterm3 : |(configLambda r - configLambda d) * (1 + configLambda r + configLambda d)| ≤
      4 * (m : ℝ) * (Δ : ℝ) ^ 2 / (L_r : ℝ) := by
    have hsum_nn : 0 ≤ 1 + configLambda r + configLambda d := by
      have := configLambda_nonneg r; have := configLambda_nonneg d; linarith
    rw [abs_mul, abs_of_nonneg hsum_nn]
    calc |configLambda r - configLambda d| * (1 + configLambda r + configLambda d)
        ≤ (2 * (m : ℝ) * (Δ : ℝ) / (L_d : ℝ)) * (2 * (Δ : ℝ)) :=
          mul_le_mul hlam_diff hlam_sum hsum_nn (by positivity)
      _ = 4 * (m : ℝ) * (Δ : ℝ) ^ 2 / (L_d : ℝ) := by ring
      _ ≤ 4 * (m : ℝ) * (Δ : ℝ) ^ 2 / (L_r : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hLr_pos hLr_le_LdR
  have hterm1 : |Real.log ((configPairingMeasure r).real {σ | IsSimplePairing σ}) +
      configLambda r + (configLambda r) ^ 2| ≤ 1200 * (Δ : ℝ) ^ 4 / (L_r : ℝ) := by
    refine hlog_r.trans ?_
    have hsupR : ((Finset.univ.sup r : ℕ) : ℝ) ^ 4 ≤ (Δ : ℝ) ^ 4 := by
      exact_mod_cast Nat.pow_le_pow_left hsup_r_le 4
    gcongr
  have hterm2 : |Real.log ((configPairingMeasure d).real {σ | IsSimplePairing σ}) +
      configLambda d + (configLambda d) ^ 2| ≤ 1200 * (Δ : ℝ) ^ 4 / (L_r : ℝ) :=
    hlog_d.trans (div_le_div_of_nonneg_left (by positivity) hLr_pos hLr_le_LdR)
  have hx_bound : |x| ≤ (2400 * (Δ : ℝ) ^ 4 + 4 * (m : ℝ) * (Δ : ℝ) ^ 2) / (L_r : ℝ) := by
    rw [hx_eq]
    have htri := abs_sub_le
      ((Real.log ((configPairingMeasure r).real {σ | IsSimplePairing σ}) +
        configLambda r + (configLambda r) ^ 2) -
      (Real.log ((configPairingMeasure d).real {σ | IsSimplePairing σ}) +
        configLambda d + (configLambda d) ^ 2))
      0 ((configLambda r - configLambda d) * (1 + configLambda r + configLambda d))
    simp only [sub_zero, zero_sub, abs_neg] at htri
    have htri2 := abs_sub_le
      (Real.log ((configPairingMeasure r).real {σ | IsSimplePairing σ}) +
        configLambda r + (configLambda r) ^ 2)
      0
      (Real.log ((configPairingMeasure d).real {σ | IsSimplePairing σ}) +
        configLambda d + (configLambda d) ^ 2)
    simp only [sub_zero, zero_sub, abs_neg] at htri2
    have hsum_eq : 1200 * (Δ : ℝ) ^ 4 / (L_r : ℝ) + 1200 * (Δ : ℝ) ^ 4 / (L_r : ℝ) +
        4 * (m : ℝ) * (Δ : ℝ) ^ 2 / (L_r : ℝ) =
        (2400 * (Δ : ℝ) ^ 4 + 4 * (m : ℝ) * (Δ : ℝ) ^ 2) / (L_r : ℝ) := by ring
    linarith
  have hx_half : |x| ≤ 1 / 2 := by
    refine hx_bound.trans ?_
    rw [div_le_iff₀ hLr_pos]
    have hLr_R : 10000 * (Δ : ℝ) ^ 4 ≤ (L_r : ℝ) := by exact_mod_cast hL_r
    have hm_R : 16 * (m : ℝ) * (Δ : ℝ) ^ 2 ≤ (L_r : ℝ) := by exact_mod_cast hm
    linarith
  rw [← hexp_x]
  calc |Real.exp x - 1| ≤ 2 * |x| := abs_exp_sub_one_le_two_mul hx_half
    _ ≤ 2 * ((2400 * (Δ : ℝ) ^ 4 + 4 * (m : ℝ) * (Δ : ℝ) ^ 2) / (L_r : ℝ)) := by gcongr
    _ = (4800 * (Δ : ℝ) ^ 4 + 8 * (m : ℝ) * (Δ : ℝ) ^ 2) / (L_r : ℝ) := by ring

end ResidualComparison

/-! ### Section 4: Non-Vacuity Witness on a `[Nontrivial]` Carrier -/

section NonVacuity

/-- Non-vacuity witness for the McKay–Wormald non-asymptotic simplicity bounds on a `[Nontrivial]`
finite vertex type (`Fin 160000` with constant degree `2`): `configLambda d = 1 / 2 > 0`, the
hypotheses `Even L` and `10000 * Δ ^ 4 ≤ L` hold, and the simplicity probability lies strictly
inside `(0, 1)`. -/
theorem exists_nontrivial_configPairingMeasure_real_isSimplePairing_bounds :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V) (d : V → ℕ)
      (_ : MeasurableSpace (Equiv.Perm (HalfEdge d)))
      (_ : MeasurableSingletonClass (Equiv.Perm (HalfEdge d))),
      Even (∑ v : V, d v) ∧
      10000 * (Finset.univ.sup d) ^ 4 ≤ ∑ v : V, d v ∧
      0 < configLambda d ∧
      0 < (configPairingMeasure d).real {σ | IsSimplePairing σ} ∧
      (configPairingMeasure d).real {σ | IsSimplePairing σ} < 1 := by
  let V := Fin 160000
  let d : V → ℕ := fun _ ↦ 2
  let _ : MeasurableSpace (Equiv.Perm (HalfEdge d)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (HalfEdge d)) := ⟨fun _ ↦ trivial⟩
  have hsum : ∑ v : V, d v = 320000 := by simp [V, d]
  have hsup : Finset.univ.sup d = 2 := by
    have hne : (Finset.univ : Finset V).Nonempty := ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    exact Finset.sup_const hne 2
  have heven : Even (∑ v : V, d v) := by rw [hsum]; exact ⟨160000, rfl⟩
  have hL : 10000 * (Finset.univ.sup d) ^ 4 ≤ ∑ v : V, d v := by rw [hsum, hsup]; norm_num
  have hlam : configLambda d = 1 / 2 := by
    rw [configLambda_def, degFactorialTwo_def, hsum]
    have h2 : ∑ v : V, d v * (d v - 1) = 320000 := by simp [V, d]
    rw [h2]; norm_num
  rcases configPairingMeasure_real_isSimplePairing_bounds d heven hL with ⟨hlo, hhi⟩
  refine ⟨V, inferInstance, inferInstance, inferInstance, d, inferInstance, inferInstance,
    heven, hL, by rw [hlam]; norm_num, (Real.exp_pos _).trans_le hlo, ?_⟩
  refine hhi.trans_lt ?_
  rw [Real.exp_lt_one_iff, hlam, hsum, hsup]
  norm_num

end NonVacuity

end SimpleGraph
