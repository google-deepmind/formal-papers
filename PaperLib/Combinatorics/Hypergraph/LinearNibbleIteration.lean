module

public import PaperLib.Combinatorics.Hypergraph.LinearNibbleConcentration
public import PaperLib.Combinatorics.Hypergraph.LinearNibbleSchedule

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Hypergraph Nibble Iteration and Proof of Alon–Kim–Spencer

This module completes the single-step nibble construction and derives the Alon–Kim–Spencer
near-perfect matching theorem under standard Lean axioms:

1. `TauCeti.UniformHypergraph.exists_linearNibble_nextStep`: for any finite linear `k`-uniform
   hypergraph `G` (`k ≥ 3`) with all vertex degrees within `ε_t * D_t` of `D_t`
   (`2 ^ 20 * k ^ 12 * L ^ 2 ≤ D_t ≤ exp L`, `100 * k ^ 2 ≤ L`, `0 ≤ ε_t ≤ 1 / (16 * k)`), there
   exists a matching `M ⊆ G.edges` and disjoint subsets `V', W_thin` partitioning the uncovered
   vertices with controlled sizes and induced degrees on `V'`. When `|W|` is small
   (`|W| ≤ 16 * d * D_t`) this follows by a direct union bound over the concentration tails from
   `LinearNibbleConcentration`; when `|W|` is large (`16 * d * D_t < |W|`) it follows via the
   conditional Lovász Local Lemma (`weightedPiProb_and_good_le_of_localLemma`) combined with
   Markov's inequality for thinned coins and Chebyshev's second-moment inequality for surviving
   vertices.
2. `Combinatorics.LinearNibble.alonKimSpencer_regular_nearPerfectMatching_proof`: iterating
   `exists_linearNibble_nextStep` along the deterministic nibble schedule from
   `LinearNibbleSchedule` proves the Alon–Kim–Spencer theorem under standard Lean axioms.

## Main declarations

- `TauCeti.UniformHypergraph.exists_linearNibble_nextStep`
- `Combinatorics.LinearNibble.alonKimSpencer_regular_nearPerfectMatching_proof`

## Formalization notes

None.

## References

* Anish Gupta, *A rate for the average vacancy of uniformly random matchings in linear
  hypergraphs*, arXiv:2609.26133 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Metric.NaorNeiman ProbabilityTheory Combinatorics.LinearNibble
open PaperLib.Combinatorics.Hypergraph

namespace TauCeti.UniformHypergraph

/-! ### 1. Parameter Bounds and Elementary Inequalities -/

section ParamAndLLLBounds

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1mx : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1mx
    have hmx2 : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    linarith [show (1 - (m : ℝ) * x) * (1 - x) =
      1 - ((m : ℝ) + 1) * x + (m : ℝ) * x ^ 2 by ring]

private lemma one_le_one_add_two_mul_mul_one_sub_pow_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {m : ℕ} (hmx : (m : ℝ) * x ≤ 1 / 2) :
    1 ≤ (1 + 2 * ((m : ℝ) * x)) * (1 - x) ^ m ∧ 1 / 2 ≤ (1 - x) ^ m := by
  set u : ℝ := (m : ℝ) * x
  have hu0 : 0 ≤ u := mul_nonneg (Nat.cast_nonneg m) hx0
  have hpow : 1 - u ≤ (1 - x) ^ m := one_sub_mul_le_one_sub_pow hx1 m
  have hmul := mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ 1 + 2 * u)
  have hquad : 1 ≤ (1 + 2 * u) * (1 - u) := by
    nlinarith [mul_nonneg hu0 (by linarith : 0 ≤ 1 - 2 * u)]
  exact ⟨hquad.trans hmul, by linarith⟩

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma exp_neg_three_le_one_eighth : Real.exp (-3 : ℝ) ≤ 1 / 8 := by
  have h2 : (8 : ℝ) ≤ Real.exp 3 := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) two_le_exp_one 3
      _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith)

private lemma nibble_base_params {k : ℕ} {D_t ε_t L : ℝ} (hk3 : 3 ≤ k)
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t)
    (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) :
    100 * (k : ℝ) ^ 2 ≤ D_t ∧ 900 ≤ L ∧ 900 ≤ D_t ∧ 0 < D_t ∧ ε_t ≤ 1 / 48 := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL900 : (900 : ℝ) ≤ L := by nlinarith
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))
  have hL2_le_Dt : L ^ 2 ≤ D_t := (le_mul_of_one_le_left (sq_nonneg L) hpow).trans hDt_lo
  have hDt100 : 100 * (k : ℝ) ^ 2 ≤ D_t :=
    (by nlinarith : 100 * (k : ℝ) ^ 2 ≤ L ^ 2).trans hL2_le_Dt
  have hDt900 : (900 : ℝ) ≤ D_t := by nlinarith
  have hε48 : ε_t ≤ 1 / 48 :=
    hε1.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  exact ⟨hDt100, hL900, hDt900, by linarith, hε48⟩

private lemma exp_bound_lll_d {k : ℕ} {D_t L : ℝ} (hk3 : 3 ≤ k) (hL : 100 * (k : ℝ) ^ 2 ≤ L)
    (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t) (hDt_hi : D_t ≤ Real.exp L) :
    let M_deg : ℕ := Nat.floor (2 * D_t)
    let d : ℕ := 64 * k ^ 5 * M_deg ^ 5 + 64 * k ^ 3 * M_deg ^ 3 + 1
    let p_lll : ℝ := 3 * Real.exp (-L ^ 2)
    16 * ((d : ℝ) + 1) * D_t * p_lll ≤ 1 / 8 ∧
      4 * p_lll * ((d : ℝ) + 1) ≤ 1 ∧
      4 * (d : ℝ) * p_lll ≤ 1 / 2 ∧
      16 * (d : ℝ) * D_t * p_lll ≤ 1 / 8 ∧
      2 * p_lll ≤ 1 := by
  intro M_deg d p_lll
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  obtain ⟨_, hL900, hDt900, hDt_pos, _⟩ :=
    nibble_base_params hk3 hL hDt_lo (le_refl (1 / (16 * (k : ℝ))))
  have hDt1 : 1 ≤ D_t := by linarith
  have hM_le : (M_deg : ℝ) ≤ 2 * D_t := Nat.floor_le (by positivity)
  have hM_nn : (0 : ℝ) ≤ M_deg := Nat.cast_nonneg M_deg
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hd_poly : (d : ℝ) + 1 ≤ 4096 * (k : ℝ) ^ 5 * D_t ^ 5 := by
    have hd_cast : (d : ℝ) + 1 =
        64 * (k : ℝ) ^ 5 * (M_deg : ℝ) ^ 5 + 64 * (k : ℝ) ^ 3 * (M_deg : ℝ) ^ 3 + 2 := by
      dsimp [d]; push_cast; ring
    have hM5 : (M_deg : ℝ) ^ 5 ≤ 32 * D_t ^ 5 := by
      calc (M_deg : ℝ) ^ 5 ≤ (2 * D_t) ^ 5 := pow_le_pow_left₀ hM_nn hM_le 5
        _ = 32 * D_t ^ 5 := by ring
    have hM3 : (M_deg : ℝ) ^ 3 ≤ 8 * D_t ^ 5 := by
      have h1 : (M_deg : ℝ) ^ 3 ≤ (2 * D_t) ^ 3 := pow_le_pow_left₀ hM_nn hM_le 3
      have h2 : D_t ^ 3 ≤ D_t ^ 5 := pow_le_pow_right₀ hDt1 (by omega)
      nlinarith
    have hk3_5 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 5 := pow_le_pow_right₀ hk1 (by omega)
    have h1_kd : 1 ≤ (k : ℝ) ^ 5 * D_t ^ 5 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk1) (one_le_pow₀ hDt1)
    have hterm1 : 64 * (k : ℝ) ^ 5 * (M_deg : ℝ) ^ 5 ≤ 2048 * (k : ℝ) ^ 5 * D_t ^ 5 := by
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) ^ 5 by positivity]
    have hterm2 : 64 * (k : ℝ) ^ 3 * (M_deg : ℝ) ^ 3 ≤ 512 * (k : ℝ) ^ 5 * D_t ^ 5 := by
      have hk_m3 : (k : ℝ) ^ 3 * (M_deg : ℝ) ^ 3 ≤ (k : ℝ) ^ 5 * (8 * D_t ^ 5) :=
        mul_le_mul hk3_5 hM3 (by positivity) (by positivity)
      nlinarith
    linarith
  have hexp_d1 : (d : ℝ) + 1 ≤ Real.exp (6 * L) := by
    have h2_12 : (4096 : ℝ) ≤ Real.exp 12 := by
      calc (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
        _ ≤ (Real.exp 1) ^ 12 := pow_le_pow_left₀ (by norm_num) two_le_exp_one 12
        _ = Real.exp 12 := by rw [← Real.exp_natCast_mul]; norm_num
    have hk5 : (k : ℝ) ^ 5 ≤ Real.exp (5 * (k : ℝ)) := by
      have h1 := pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (k : ℝ)] : (k : ℝ) ≤ Real.exp (k : ℝ)) 5
      rwa [← Real.exp_natCast_mul, Nat.cast_ofNat] at h1
    have hDt5 : D_t ^ 5 ≤ Real.exp (5 * L) := by
      have h1 := pow_le_pow_left₀ hDt_pos.le hDt_hi 5
      rwa [← Real.exp_natCast_mul, Nat.cast_ofNat] at h1
    have h12_5k : (12 : ℝ) + 5 * (k : ℝ) ≤ L := by nlinarith
    calc (d : ℝ) + 1
        ≤ 4096 * (k : ℝ) ^ 5 * D_t ^ 5 := hd_poly
      _ ≤ Real.exp 12 * Real.exp (5 * (k : ℝ)) * Real.exp (5 * L) :=
            mul_le_mul (mul_le_mul h2_12 hk5 (by positivity) (by positivity))
              hDt5 (by positivity) (by positivity)
      _ = Real.exp (12 + 5 * (k : ℝ) + 5 * L) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (L + 5 * L) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (6 * L) := by ring_nf
  have hmain : 16 * ((d : ℝ) + 1) * D_t * p_lll ≤ 1 / 8 := by
    have h48 : (48 : ℝ) ≤ Real.exp 6 := by
      calc (48 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
        _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) two_le_exp_one 6
        _ = Real.exp 6 := by rw [← Real.exp_natCast_mul]; norm_num
    have harg : 6 + 7 * L - L ^ 2 ≤ -3 := by nlinarith
    calc 16 * ((d : ℝ) + 1) * D_t * p_lll
        = 48 * ((d : ℝ) + 1) * D_t * Real.exp (-L ^ 2) := by dsimp [p_lll]; ring
      _ ≤ Real.exp 6 * Real.exp (6 * L) * Real.exp L * Real.exp (-L ^ 2) :=
            mul_le_mul (mul_le_mul (mul_le_mul h48 hexp_d1 (by positivity) (by positivity))
              hDt_hi hDt_pos.le (by positivity)) le_rfl (Real.exp_pos _).le (by positivity)
      _ = Real.exp (6 + 7 * L - L ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-3 : ℝ) := Real.exp_le_exp.mpr harg
      _ ≤ 1 / 8 := exp_neg_three_le_one_eighth
  have hp_nn : 0 ≤ p_lll := by dsimp [p_lll]; positivity
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  refine ⟨hmain, ?_, ?_, ?_, ?_⟩
  · have h1 : 4 * p_lll * ((d : ℝ) + 1) ≤ 16 * ((d : ℝ) + 1) * D_t * p_lll := by
      nlinarith [show 0 ≤ ((d : ℝ) + 1) * p_lll by positivity]
    linarith
  · have h1 : 4 * (d : ℝ) * p_lll ≤ 16 * ((d : ℝ) + 1) * D_t * p_lll := by
      have : (d : ℝ) * p_lll ≤ ((d : ℝ) + 1) * D_t * p_lll := by
        nlinarith [mul_nonneg hd_nn hp_nn]
      linarith [show 0 ≤ ((d : ℝ) + 1) * D_t * p_lll by positivity]
    linarith
  · have h1 : 16 * (d : ℝ) * D_t * p_lll ≤ 16 * ((d : ℝ) + 1) * D_t * p_lll := by
      nlinarith [show 0 ≤ D_t * p_lll by positivity]
    exact h1.trans hmain
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    have h1 : 2 * p_lll ≤ 16 * ((d : ℝ) + 1) * D_t * p_lll := by
      have h11 : (1 : ℝ) ≤ ((d : ℝ) + 1) * D_t := one_le_mul_of_one_le_of_one_le hd1 hDt1
      nlinarith [mul_le_mul_of_nonneg_right h11 hp_nn]
    linarith

private lemma tail_exp_bounds {k : ℕ} {L : ℝ} (hk3 : 3 ≤ k) (hL : 100 * (k : ℝ) ^ 2 ≤ L) :
    2 * Real.exp (-L ^ 2 / (12 * (k : ℝ) ^ 3)) ≤ 1 / 4 ∧ Real.exp (-L) ≤ 1 / 4 := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL900 : (900 : ℝ) ≤ L := by nlinarith
  have h1 : -L ^ 2 / (12 * (k : ℝ) ^ 3) ≤ -3 := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have hk4 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ k) (by omega : 3 ≤ 4)
    have hL2 : 10000 * (k : ℝ) ^ 4 ≤ L ^ 2 := by nlinarith
    nlinarith
  have h2 : -L ≤ -3 := by linarith
  have h3 := (Real.exp_le_exp.mpr h1).trans exp_neg_three_le_one_eighth
  have h4 := (Real.exp_le_exp.mpr h2).trans exp_neg_three_le_one_eighth
  exact ⟨by linarith, by linarith⟩

private noncomputable def nibbleStepDelta (k : ℕ) : ℝ := 1 / (16 * (k : ℝ))

private noncomputable def nibbleStepMStar (k : ℕ) (D_t ε_t : ℝ) : ℝ :=
  nibbleMStar k D_t ε_t (nibbleStepDelta k)

private noncomputable def nibbleStepWeight {k : ℕ} {W : Type*} [DecidableEq W]
    (G : UniformHypergraph k W) (D_t ε_t : ℝ) : ↥G.edges ⊕ W → Bool → ℝ :=
  nibbleWeight G (nibbleStepDelta k / D_t) (nibbleStepMStar k D_t ε_t)

private noncomputable def nibbleLLLDeg (k : ℕ) (D_t : ℝ) : ℕ :=
  64 * k ^ 5 * (Nat.floor (2 * D_t)) ^ 5 + 64 * k ^ 3 * (Nat.floor (2 * D_t)) ^ 3 + 1

private noncomputable def nibbleLLLP (L : ℝ) : ℝ := 3 * Real.exp (-L ^ 2)

private lemma nibble_probWeight_and_params {k : ℕ} {W : Type*} [DecidableEq W]
    (G : UniformHypergraph k W) (hk3 : 3 ≤ k) {D_t ε_t L : ℝ}
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t)
    (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) (hlin : G.IsLinear)
    (hdeg : ∀ v : W, (1 - ε_t) * D_t ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ (1 + ε_t) * D_t) :
    100 * (k : ℝ) ^ 2 ≤ D_t ∧ 0 < D_t ∧ ε_t ≤ 1 / 48 ∧ 0 < nibbleStepDelta k ∧
      (k : ℝ) * nibbleStepDelta k ≤ 1 / 16 ∧ IsProbWeight (nibbleStepWeight G D_t ε_t) := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  obtain ⟨hDt100, _, _, hDt_pos, hε48⟩ := nibble_base_params hk3 hL hDt_lo hε1
  have hδ0 : 0 < nibbleStepDelta k := by dsimp [nibbleStepDelta]; positivity
  have hkδ : (k : ℝ) * nibbleStepDelta k ≤ 1 / 16 := by
    dsimp [nibbleStepDelta]; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hp0 : 0 ≤ nibbleStepDelta k / D_t := div_nonneg hδ0.le hDt_pos.le
  have hp1 : nibbleStepDelta k / D_t ≤ 1 := (div_le_one hDt_pos).mpr (by nlinarith)
  have hw : IsProbWeight (nibbleStepWeight G D_t ε_t) := by
    dsimp only [nibbleStepWeight, nibbleStepMStar]
    exact isProbWeight_nibbleWeight G hp0 hp1
      (thinSurviveProb_nonneg hk3 hDt100 hε0 hε1 hδ0 hkδ hlin hdeg)
      (thinSurviveProb_le_one hk3 hDt100 hε0 hε1 hδ0 hkδ hlin hdeg)
  exact ⟨hDt100, hDt_pos, hε48, hδ0, hkδ, hw⟩

private lemma weightedPiProb_nibbleStep_survivingVertex_eq {k : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] (G : UniformHypergraph k W) (hk3 : 3 ≤ k) {D_t ε_t L : ℝ}
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t)
    (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) (hlin : G.IsLinear)
    (hdeg : ∀ v : W, (1 - ε_t) * D_t ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (u : W) :
    weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦ u ∈ nibbleSurvivingVertices G f) =
      1 - nibbleStepMStar k D_t ε_t := by
  obtain ⟨hDt100, hDt_pos, _, hδ0, hkδ, _⟩ :=
    nibble_probWeight_and_params G hk3 hL hDt_lo hε0 hε1 hlin hdeg
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hp0 : 0 ≤ nibbleStepDelta k / D_t := div_nonneg hδ0.le hDt_pos.le
  have hp1 : nibbleStepDelta k / D_t ≤ 1 := (div_le_one hDt_pos).mpr (by nlinarith)
  obtain ⟨hm_le, hm_half, _, _⟩ :=
    matchedVertexProb_bounds hk3 hDt100 hε0 hε1 hδ0 hkδ hlin hdeg u
  exact weightedPiProb_nibbleSurvivingVertex_eq hp0 hp1
    (thinSurviveProb_nonneg hk3 hDt100 hε0 hε1 hδ0 hkδ hlin hdeg)
    (thinSurviveProb_le_one hk3 hDt100 hε0 hε1 hδ0 hkδ hlin hdeg) u
    (ne_of_lt (lt_of_le_of_lt (hm_le.trans hm_half) (by norm_num)))

end ParamAndLLLBounds

/-! ### 2. Single-Step Existence: Small and Large Vertex Sets -/

section SmallAndLargeCases

private noncomputable def condConfigWeight {α : Type*} [Fintype α] {β : α → Type*}
    (w : ∀ a, β a → ℝ) (P : (∀ a, β a) → Prop) (f : ∀ a, β a) : ℝ := by
  classical exact if P f then configWeight w f else 0

private lemma condConfigWeight_nonneg {α : Type*} [Fintype α] {β : α → Type*}
    [∀ a, Fintype (β a)] {w : ∀ a, β a → ℝ} (hw : IsProbWeight w)
    (P : (∀ a, β a) → Prop) (f : ∀ a, β a) : 0 ≤ condConfigWeight w P f := by
  classical
  dsimp only [condConfigWeight]
  split_ifs
  · exact configWeight_nonneg hw f
  · exact le_rfl

private lemma condConfigWeight_eq_of_pos {α : Type*} [Fintype α] {β : α → Type*}
    {w : ∀ a, β a → ℝ} {P : (∀ a, β a) → Prop} {f : ∀ a, β a} (hf : P f) :
    condConfigWeight w P f = configWeight w f := by
  classical simp [condConfigWeight, hf]

private lemma sum_condConfigWeight_eq {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ a, Fintype (β a)] (w : ∀ a, β a → ℝ) (P : (∀ a, β a) → Prop) :
    ∑ f : (∀ a, β a), condConfigWeight w P f = weightedPiProb w P := by
  classical
  rw [weightedPiProb_eq]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hf : P f <;> simp [condConfigWeight, hf]

private lemma sum_condConfigWeight_mul_ite {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ a, Fintype (β a)] (w : ∀ a, β a → ℝ) (P Q : (∀ a, β a) → Prop) [DecidablePred Q] :
    (∑ f : (∀ a, β a), condConfigWeight w P f * (if Q f then (1 : ℝ) else 0)) =
      weightedPiProb w (fun f ↦ Q f ∧ P f) := by
  classical
  rw [weightedPiProb_eq]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hP : P f <;> by_cases hQ : Q f <;> simp [condConfigWeight, hP, hQ]

private def nibbleBadEvent {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : UniformHypergraph k W) (w : ↥G.edges ⊕ W → Bool → ℝ) (L D_t : ℝ) (v : W)
    (f : ↥G.edges ⊕ W → Bool) : Prop :=
  (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t ≤
    |(#(nibbleIncidentAfter G v f) : ℝ) -
      ∑ g : ↥G.edges ⊕ W → Bool, configWeight w g * (#(nibbleIncidentAfter G v g) : ℝ)|

private def nibbleGoodEvent {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : UniformHypergraph k W) (D_t ε_t L : ℝ) (f : ↥G.edges ⊕ W → Bool) : Prop :=
  ∀ v : W, ¬nibbleBadEvent G (nibbleStepWeight G D_t ε_t) L D_t v f

private def GoodNibbleConfig {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : UniformHypergraph k W) (D_t ε_t L : ℝ) (f : ↥G.edges ⊕ W → Bool) : Prop :=
  nibbleGoodEvent G D_t ε_t L f ∧
    (#(nibbleSurvivingVertices G f) : ℝ) ≤
      (1 - nibbleStepMStar k D_t ε_t + L / Real.sqrt D_t) * (Fintype.card W : ℝ) ∧
    (#(Finset.univ.filter fun v : W ↦ f (Sum.inr v) = false) : ℝ) ≤
      64 * (ε_t + 1 / D_t) * (Fintype.card W : ℝ) + 8 * L

private lemma nibbleBadEvent_local {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : UniformHypergraph k W) (w : ↥G.edges ⊕ W → Bool → ℝ) (L D_t : ℝ) (v : W)
    {f g : ↥G.edges ⊕ W → Bool} (hfg : ∀ a ∈ nibbleBadSupport G v, f a = g a) :
    nibbleBadEvent G w L D_t v f ↔ nibbleBadEvent G w L D_t v g := by
  simp only [nibbleBadEvent, nibbleIncidentAfter_local G v hfg]

private lemma card_filter_bad_supp_deg_le {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : UniformHypergraph k W) {M_deg : ℕ} (hdeg : ∀ u : W, G.degree u ≤ M_deg) (v : W) :
    (Finset.univ.filter fun u : W ↦
      u ≠ v ∧ ¬Disjoint (nibbleBadSupport G v) (nibbleBadSupport G u)).card ≤
      64 * k ^ 5 * M_deg ^ 5 + 64 * k ^ 3 * M_deg ^ 3 + 1 := by
  have hsub : (Finset.univ.filter fun u : W ↦
      u ≠ v ∧ ¬Disjoint (nibbleBadSupport G v) (nibbleBadSupport G u)) ⊆
      Finset.univ.filter fun u : W ↦
        ¬Disjoint (nibbleBadSupport G v) (nibbleBadSupport G u) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.2
  exact (Finset.card_le_card hsub).trans (card_filter_not_disjoint_nibbleBadSupport_le G hdeg v)

private lemma nibble_lll_setup {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : UniformHypergraph k W) (hk3 : 3 ≤ k) {D_t ε_t L : ℝ}
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t)
    (hDt_hi : D_t ≤ Real.exp L) (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hlin : G.IsLinear)
    (hdeg : ∀ v : W, (1 - ε_t) * D_t ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ (1 + ε_t) * D_t) :
    (∀ u : W, G.degree u ≤ Nat.floor (2 * D_t)) ∧
      (∀ v : W, (Finset.univ.filter fun u : W ↦
        u ≠ v ∧ ¬Disjoint (nibbleBadSupport G v) (nibbleBadSupport G u)).card ≤
          nibbleLLLDeg k D_t) ∧
      (∀ v : W, weightedPiProb (nibbleStepWeight G D_t ε_t)
        (nibbleBadEvent G (nibbleStepWeight G D_t ε_t) L D_t v) ≤ nibbleLLLP L) ∧
      4 * nibbleLLLP L * ((nibbleLLLDeg k D_t : ℝ) + 1) ≤ 1 ∧
      16 * (nibbleLLLDeg k D_t : ℝ) * D_t * nibbleLLLP L ≤ 1 / 8 ∧
      1 / 2 ≤ (1 - 2 * nibbleLLLP L) ^ nibbleLLLDeg k D_t ∧
      1 ≤ (1 + 4 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
        (1 - 2 * nibbleLLLP L) ^ nibbleLLLDeg k D_t ∧
      1 ≤ (1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
        (1 - 2 * nibbleLLLP L) ^ (2 * nibbleLLLDeg k D_t) ∧
      1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L ≤ 2 := by
  dsimp only [nibbleLLLDeg, nibbleLLLP]
  obtain ⟨_, _, hε48, hδ0, hkδ, _⟩ :=
    nibble_probWeight_and_params G hk3 hL hDt_lo hε0 hε1 hlin hdeg
  have hlll := exp_bound_lll_d hk3 hL hDt_lo hDt_hi
  dsimp only at hlll
  set M_deg : ℕ := Nat.floor (2 * D_t)
  set d : ℕ := 64 * k ^ 5 * M_deg ^ 5 + 64 * k ^ 3 * M_deg ^ 3 + 1
  set p_lll : ℝ := 3 * Real.exp (-L ^ 2)
  have hdeg_M : ∀ u : W, G.degree u ≤ M_deg := fun u ↦
    Nat.le_floor (by nlinarith [(hdeg u).2])
  have hp_lll0 : 0 ≤ p_lll := by dsimp [p_lll]; positivity
  have h2p1 : 2 * p_lll ≤ 1 := hlll.2.2.2.2
  have hdx : (d : ℝ) * (2 * p_lll) ≤ 1 / 2 := by linarith [hlll.2.2.1]
  have h2dx : ((2 * d : ℕ) : ℝ) * (2 * p_lll) ≤ 1 / 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; linarith [hlll.2.2.1]
  have hd_bnd := one_le_one_add_two_mul_mul_one_sub_pow_nonneg (by linarith) h2p1 hdx
  have h2d_bnd := one_le_one_add_two_mul_mul_one_sub_pow_nonneg (by linarith) h2p1 h2dx
  refine ⟨hdeg_M, fun v ↦ card_filter_bad_supp_deg_le G hdeg_M v, fun v ↦ ?_,
    hlll.2.1, hlll.2.2.2.1, hd_bnd.2, by linarith [hd_bnd.1], ?_, by linarith [hlll.2.2.1]⟩
  · dsimp only [nibbleStepWeight, nibbleStepMStar]
    exact nibbleIncidentAfter_tail_bound hk3 hL hDt_lo hε0 hε1 hδ0 hkδ hlin hdeg v
  · rw [Nat.cast_mul, Nat.cast_ofNat] at h2d_bnd
    linarith [h2d_bnd.1]

private lemma exists_nibble_config_small_N {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : UniformHypergraph k W) [Nonempty W] (hk3 : 3 ≤ k) {D_t ε_t L : ℝ}
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t)
    (hDt_hi : D_t ≤ Real.exp L) (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hlin : G.IsLinear)
    (hdeg : ∀ v : W, (1 - ε_t) * D_t ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (hN_le : (Fintype.card W : ℝ) ≤ 16 * (nibbleLLLDeg k D_t : ℝ) * D_t) :
    ∃ f : ↥G.edges ⊕ W → Bool, GoodNibbleConfig G D_t ε_t L f := by
  classical
  obtain ⟨_, _, _, hδ0, hkδ, hw⟩ :=
    nibble_probWeight_and_params G hk3 hL hDt_lo hε0 hε1 hlin hdeg
  obtain ⟨_, _, hprob_lll, _, h16d, _, _, _, _⟩ :=
    nibble_lll_setup G hk3 hL hDt_lo hDt_hi hε0 hε1 hlin hdeg
  set N : ℝ := (Fintype.card W : ℝ)
  have hexp := tail_exp_bounds hk3 hL
  let E₁ : (↥G.edges ⊕ W → Bool) → Prop := fun f ↦
    (L / Real.sqrt D_t) * N ≤
      |(#(nibbleSurvivingVertices G f) : ℝ) - (1 - nibbleStepMStar k D_t ε_t) * N|
  let E₂ : (↥G.edges ⊕ W → Bool) → Prop := fun f ↦
    64 * (ε_t + 1 / D_t) * N + 8 * L ≤
      (#(Finset.univ.filter fun v : W ↦ f (Sum.inr v) = false) : ℝ)
  let badAny : (↥G.edges ⊕ W → Bool) → Prop :=
    fun f ↦ ∃ v : W, nibbleBadEvent G (nibbleStepWeight G D_t ε_t) L D_t v f
  have hP_bad : weightedPiProb (nibbleStepWeight G D_t ε_t) badAny ≤ 1 / 4 := by
    have hcongr : weightedPiProb (nibbleStepWeight G D_t ε_t) badAny =
        weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦ ∃ v ∈ (Finset.univ : Finset W),
          nibbleBadEvent G (nibbleStepWeight G D_t ε_t) L D_t v f) :=
      weightedPiProb_congr fun f ↦ by simp [badAny]
    have hub : (∑ v : W, weightedPiProb (nibbleStepWeight G D_t ε_t)
        (nibbleBadEvent G (nibbleStepWeight G D_t ε_t) L D_t v)) ≤ N * nibbleLLLP L := by
      calc (∑ v : W, weightedPiProb (nibbleStepWeight G D_t ε_t)
            (nibbleBadEvent G (nibbleStepWeight G D_t ε_t) L D_t v))
          ≤ ∑ _v : W, nibbleLLLP L := Finset.sum_le_sum fun v _ ↦ hprob_lll v
        _ = N * nibbleLLLP L := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hNp : N * nibbleLLLP L ≤ 1 / 4 := by
      have hp_nn : 0 ≤ nibbleLLLP L := by dsimp [nibbleLLLP]; positivity
      exact (mul_le_mul_of_nonneg_right hN_le hp_nn).trans (by linarith [h16d])
    rw [hcongr]
    exact (weightedPiProb_exists_mem_le hw Finset.univ
      (nibbleBadEvent G (nibbleStepWeight G D_t ε_t) L D_t)).trans (hub.trans hNp)
  have hP_E₁ : weightedPiProb (nibbleStepWeight G D_t ε_t) E₁ ≤ 1 / 4 :=
    (card_nibbleSurvivingVertices_tail_bound hk3 hL hDt_lo hε0 hε1 hδ0 hkδ hlin hdeg
      ‹Nonempty W›).trans hexp.1
  have hP_E₂ : weightedPiProb (nibbleStepWeight G D_t ε_t) E₂ ≤ 1 / 4 :=
    (card_thinned_coins_tail_bound hk3 hL hDt_lo hε0 hε1 hδ0 hkδ hlin hdeg).trans hexp.2
  have hunion :
      weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦ badAny f ∨ E₁ f ∨ E₂ f) ≤ 3 / 4 := by
    have h1 := weightedPiProb_or_le hw badAny (fun f ↦ E₁ f ∨ E₂ f)
    have h2 := weightedPiProb_or_le hw E₁ E₂
    linarith
  have hgood_pos :
      0 < weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦ ¬(badAny f ∨ E₁ f ∨ E₂ f)) := by
    have hna := weightedPiProb_not_and (nibbleStepWeight G D_t ε_t)
      (fun f ↦ badAny f ∨ E₁ f ∨ E₂ f) (fun _ ↦ True)
    rw [weightedPiProb_true hw] at hna
    have hcongr1 : weightedPiProb (nibbleStepWeight G D_t ε_t)
        (fun f ↦ ¬(badAny f ∨ E₁ f ∨ E₂ f) ∧ True) =
        weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦ ¬(badAny f ∨ E₁ f ∨ E₂ f)) :=
      weightedPiProb_congr fun _ ↦ by simp
    have hcongr2 : weightedPiProb (nibbleStepWeight G D_t ε_t)
        (fun f ↦ (badAny f ∨ E₁ f ∨ E₂ f) ∧ True) =
        weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦ badAny f ∨ E₁ f ∨ E₂ f) :=
      weightedPiProb_congr fun _ ↦ by simp
    rw [hcongr1, hcongr2] at hna
    linarith
  obtain ⟨f, hf⟩ := exists_of_weightedPiProb_pos hgood_pos
  dsimp only [badAny, E₁, E₂] at hf
  push Not at hf
  rcases hf with ⟨hgood, hE₁, hE₂⟩
  refine ⟨f, hgood, ?_, hE₂.le⟩
  have hlt : (#(nibbleSurvivingVertices G f) : ℝ) - (1 - nibbleStepMStar k D_t ε_t) * N <
      (L / Real.sqrt D_t) * N :=
    (le_abs_self _).trans_lt hE₁
  linarith [show (1 - nibbleStepMStar k D_t ε_t + L / Real.sqrt D_t) * N =
    (1 - nibbleStepMStar k D_t ε_t) * N + (L / Real.sqrt D_t) * N by ring]

private lemma weightedPiProb_thinned_and_good_sum_le {k : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] (G : UniformHypergraph k W) (hk3 : 3 ≤ k) {D_t ε_t L : ℝ}
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t)
    (hDt_hi : D_t ≤ Real.exp L) (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hlin : G.IsLinear)
    (hdeg : ∀ v : W, (1 - ε_t) * D_t ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (hw : IsProbWeight (nibbleStepWeight G D_t ε_t)) :
    ∑ f : ↥G.edges ⊕ W → Bool,
        condConfigWeight (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) f *
          (#(Finset.univ.filter fun v : W ↦ f (Sum.inr v) = false) : ℝ) ≤
      (ε_t + 1 / D_t) * (Fintype.card W : ℝ) *
        weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := by
  classical
  obtain ⟨hDt100, hDt_pos, _, hδ0, hkδ, _⟩ :=
    nibble_probWeight_and_params G hk3 hL hDt_lo hε0 hε1 hlin hdeg
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hp0 : 0 ≤ nibbleStepDelta k / D_t := div_nonneg hδ0.le hDt_pos.le
  have hp1 : nibbleStepDelta k / D_t ≤ 1 := (div_le_one hDt_pos).mpr (by nlinarith)
  obtain ⟨hdeg_M, hdeg_lll, hprob_lll, hcrit, _, hpow_half, _, _, _⟩ :=
    nibble_lll_setup G hk3 hL hDt_lo hDt_hi hε0 hε1 hlin hdeg
  have hp_lll0 : 0 ≤ nibbleLLLP L := by dsimp [nibbleLLLP]; positivity
  have hcard : ∀ f : ↥G.edges ⊕ W → Bool,
      (#(Finset.univ.filter fun v : W ↦ f (Sum.inr v) = false) : ℝ) =
      ∑ v : W, if f (Sum.inr v) = false then (1 : ℝ) else 0 := fun f ↦ by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by by_cases h : f (Sum.inr v) = false <;> simp [h]
  have hswap : (∑ f : ↥G.edges ⊕ W → Bool,
        condConfigWeight (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) f *
          (#(Finset.univ.filter fun v : W ↦ f (Sum.inr v) = false) : ℝ)) =
      ∑ v : W, weightedPiProb (nibbleStepWeight G D_t ε_t)
        (fun f ↦ f (Sum.inr v) = false ∧ nibbleGoodEvent G D_t ε_t L f) := by
    simp_rw [hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦
      sum_condConfigWeight_mul_ite (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) _
  have hterm : ∀ v : W, weightedPiProb (nibbleStepWeight G D_t ε_t)
        (fun f ↦ f (Sum.inr v) = false ∧ nibbleGoodEvent G D_t ε_t L f) ≤
      (ε_t + 1 / D_t) *
        weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := fun v ↦ by
    have hdegE : (Finset.univ.filter fun u : W ↦
        ¬Disjoint ({Sum.inr v} : Finset (↥G.edges ⊕ W)) (nibbleBadSupport G u)).card ≤
          nibbleLLLDeg k D_t := by
      refine (Finset.card_le_card fun u hu ↦ ?_).trans
        (card_filter_not_disjoint_nibbleBadSupport_le G hdeg_M v)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      obtain ⟨a, ha1, ha2⟩ := Finset.not_disjoint_iff.mp hu
      have hav : a = Sum.inr v := Finset.mem_singleton.mp ha1
      exact Finset.not_disjoint_iff.mpr ⟨Sum.inr v, mem_nibbleBadSupport_self G v, hav ▸ ha2⟩
    have hcond := weightedPiProb_and_good_le_of_localLemma hw (nibbleBadSupport G)
      (nibbleBadEvent G (nibbleStepWeight G D_t ε_t) L D_t)
      (nibbleBadEvent_local G (nibbleStepWeight G D_t ε_t) L D_t)
      hdeg_lll hp_lll0 hcrit hprob_lll {Sum.inr v} (fun f ↦ f (Sum.inr v) = false)
      (fun _ _ hfg ↦ nibbleThinnedCoin_local G v hfg) hdegE
    have hthin : weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦ f (Sum.inr v) = false) ≤
        8 * (k : ℝ) * nibbleStepDelta k * (ε_t + 1 / D_t) :=
      (weightedPiProb_nibbleThinnedCoin_eq hp0 hp1
        (thinSurviveProb_nonneg hk3 hDt100 hε0 hε1 hδ0 hkδ hlin hdeg)
        (thinSurviveProb_le_one hk3 hDt100 hε0 hε1 hδ0 hkδ hlin hdeg) v).trans_le
        (one_sub_thinSurviveProb_le hk3 hDt100 hε0 hε1 hδ0 hkδ hlin hdeg v)
    have hkδ_eq : 8 * (k : ℝ) * nibbleStepDelta k * (ε_t + 1 / D_t) =
        (1 / 2 : ℝ) * (ε_t + 1 / D_t) := by
      dsimp [nibbleStepDelta]; field_simp; ring
    rw [hkδ_eq] at hthin
    have hZ0 : 0 ≤ weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) :=
      weightedPiProb_nonneg hw _
    have hP0 : 0 ≤ weightedPiProb (nibbleStepWeight G D_t ε_t)
        (fun f ↦ f (Sum.inr v) = false ∧ nibbleGoodEvent G D_t ε_t L f) :=
      weightedPiProb_nonneg hw _
    have hmul_half : weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ f (Sum.inr v) = false ∧ nibbleGoodEvent G D_t ε_t L f) * (1 / 2) ≤
        (1 / 2) * (ε_t + 1 / D_t) *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) :=
      (mul_le_mul_of_nonneg_left hpow_half hP0).trans
        (hcond.trans (mul_le_mul_of_nonneg_right hthin hZ0))
    linarith
  rw [hswap]
  calc ∑ v : W, weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ f (Sum.inr v) = false ∧ nibbleGoodEvent G D_t ε_t L f)
      ≤ ∑ _v : W, (ε_t + 1 / D_t) *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) :=
          Finset.sum_le_sum fun v _ ↦ hterm v
    _ = (ε_t + 1 / D_t) * (Fintype.card W : ℝ) *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma weightedPiProb_surv_compl_and_good_sum_le {k : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] (G : UniformHypergraph k W) (hk3 : 3 ≤ k) {D_t ε_t L : ℝ}
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t)
    (hDt_hi : D_t ≤ Real.exp L) (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hlin : G.IsLinear)
    (hdeg : ∀ v : W, (1 - ε_t) * D_t ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (hw : IsProbWeight (nibbleStepWeight G D_t ε_t)) :
    ∑ f : ↥G.edges ⊕ W → Bool,
        condConfigWeight (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) f *
          (∑ u : W, if u ∉ nibbleSurvivingVertices G f then (1 : ℝ) else 0) ≤
      (1 + 4 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
        nibbleStepMStar k D_t ε_t * (Fintype.card W : ℝ) *
        weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := by
  classical
  obtain ⟨hdeg_M, hdeg_lll, hprob_lll, hcrit, _, _, hinv_d, _, _⟩ :=
    nibble_lll_setup G hk3 hL hDt_lo hDt_hi hε0 hε1 hlin hdeg
  have hp_lll0 : 0 ≤ nibbleLLLP L := by dsimp [nibbleLLLP]; positivity
  have hswap : (∑ f : ↥G.edges ⊕ W → Bool,
        condConfigWeight (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) f *
          (∑ u : W, if u ∉ nibbleSurvivingVertices G f then (1 : ℝ) else 0)) =
      ∑ u : W, weightedPiProb (nibbleStepWeight G D_t ε_t)
        (fun f ↦ u ∉ nibbleSurvivingVertices G f ∧ nibbleGoodEvent G D_t ε_t L f) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦
      sum_condConfigWeight_mul_ite (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) _
  have hterm : ∀ u : W, weightedPiProb (nibbleStepWeight G D_t ε_t)
        (fun f ↦ u ∉ nibbleSurvivingVertices G f ∧ nibbleGoodEvent G D_t ε_t L f) ≤
      (1 + 4 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) * nibbleStepMStar k D_t ε_t *
        weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := fun u ↦ by
    have hdegE : (Finset.univ.filter fun w' : W ↦
        ¬Disjoint (nibbleSurvSupport G u) (nibbleBadSupport G w')).card ≤ nibbleLLLDeg k D_t := by
      refine (Finset.card_le_card fun w' hw' ↦ ?_).trans
        (card_filter_not_disjoint_nibbleBadSupport_le G hdeg_M u)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
      exact fun hd ↦ hw' (hd.mono_left (nibbleSurvSupport_subset_nibbleBadSupport G (by omega) u))
    have hlocE : ∀ f g : ↥G.edges ⊕ W → Bool, (∀ a ∈ nibbleSurvSupport G u, f a = g a) →
        (u ∉ nibbleSurvivingVertices G f ↔ u ∉ nibbleSurvivingVertices G g) :=
      fun f g hfg ↦ not_congr (mem_nibbleSurvivingVertices_local G u hfg)
    have hcond := weightedPiProb_and_good_le_of_localLemma hw (nibbleBadSupport G)
      (nibbleBadEvent G (nibbleStepWeight G D_t ε_t) L D_t)
      (nibbleBadEvent_local G (nibbleStepWeight G D_t ε_t) L D_t)
      hdeg_lll hp_lll0 hcrit hprob_lll (nibbleSurvSupport G u)
      (fun f ↦ u ∉ nibbleSurvivingVertices G f) hlocE hdegE
    have hcomp : weightedPiProb (nibbleStepWeight G D_t ε_t)
        (fun f ↦ u ∉ nibbleSurvivingVertices G f) = nibbleStepMStar k D_t ε_t := by
      have hna := weightedPiProb_not_and (nibbleStepWeight G D_t ε_t)
        (fun f ↦ u ∈ nibbleSurvivingVertices G f) (fun _ ↦ True)
      rw [weightedPiProb_true hw] at hna
      have hc1 : weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ u ∉ nibbleSurvivingVertices G f ∧ True) =
          weightedPiProb (nibbleStepWeight G D_t ε_t)
            (fun f ↦ u ∉ nibbleSurvivingVertices G f) :=
        weightedPiProb_congr fun _ ↦ by simp
      have hc2 : weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ u ∈ nibbleSurvivingVertices G f ∧ True) =
          weightedPiProb (nibbleStepWeight G D_t ε_t)
            (fun f ↦ u ∈ nibbleSurvivingVertices G f) :=
        weightedPiProb_congr fun _ ↦ by simp
      have hsurv_eq : weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ u ∈ nibbleSurvivingVertices G f) = 1 - nibbleStepMStar k D_t ε_t :=
        weightedPiProb_nibbleStep_survivingVertex_eq G hk3 hL hDt_lo hε0 hε1 hlin hdeg u
      rw [hc1, hc2, hsurv_eq] at hna
      linarith
    have hP0 : 0 ≤ weightedPiProb (nibbleStepWeight G D_t ε_t)
        (fun f ↦ u ∉ nibbleSurvivingVertices G f ∧ nibbleGoodEvent G D_t ε_t L f) :=
      weightedPiProb_nonneg hw _
    calc weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ u ∉ nibbleSurvivingVertices G f ∧ nibbleGoodEvent G D_t ε_t L f)
        ≤ weightedPiProb (nibbleStepWeight G D_t ε_t)
            (fun f ↦ u ∉ nibbleSurvivingVertices G f ∧ nibbleGoodEvent G D_t ε_t L f) *
            ((1 + 4 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
              (1 - 2 * nibbleLLLP L) ^ nibbleLLLDeg k D_t) :=
          le_mul_of_one_le_right hP0 hinv_d
      _ = (1 + 4 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
            (weightedPiProb (nibbleStepWeight G D_t ε_t)
              (fun f ↦ u ∉ nibbleSurvivingVertices G f ∧ nibbleGoodEvent G D_t ε_t L f) *
              (1 - 2 * nibbleLLLP L) ^ nibbleLLLDeg k D_t) := by ring
      _ ≤ (1 + 4 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
            (nibbleStepMStar k D_t ε_t *
              weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L)) :=
          mul_le_mul_of_nonneg_left (hcomp ▸ hcond) (by positivity)
      _ = (1 + 4 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) * nibbleStepMStar k D_t ε_t *
            weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := by ring
  rw [hswap]
  calc ∑ u : W, weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ u ∉ nibbleSurvivingVertices G f ∧ nibbleGoodEvent G D_t ε_t L f)
      ≤ ∑ _u : W, (1 + 4 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
          nibbleStepMStar k D_t ε_t *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) :=
          Finset.sum_le_sum fun u _ ↦ hterm u
    _ = (1 + 4 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
          nibbleStepMStar k D_t ε_t * (Fintype.card W : ℝ) *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma weightedPiProb_surv_sq_and_good_sum_le {k : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] (G : UniformHypergraph k W) (hk3 : 3 ≤ k) {D_t ε_t L : ℝ}
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t)
    (hDt_hi : D_t ≤ Real.exp L) (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hlin : G.IsLinear)
    (hdeg : ∀ v : W, (1 - ε_t) * D_t ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (hw : IsProbWeight (nibbleStepWeight G D_t ε_t)) :
    ∑ f : ↥G.edges ⊕ W → Bool,
        condConfigWeight (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) f *
          (#(nibbleSurvivingVertices G f) : ℝ) ^ 2 ≤
      ((1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
          (1 - nibbleStepMStar k D_t ε_t) ^ 2 * (Fintype.card W : ℝ) ^ 2 +
        2 * (nibbleLLLDeg k D_t : ℝ) * (Fintype.card W : ℝ)) *
        weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := by
  classical
  obtain ⟨hdeg_M, hdeg_lll, hprob_lll, hcrit, _, _, _, hinv_2d, h8dp1⟩ :=
    nibble_lll_setup G hk3 hL hDt_lo hDt_hi hε0 hε1 hlin hdeg
  have hp_lll0 : 0 ≤ nibbleLLLP L := by dsimp [nibbleLLLP]; positivity
  have hsq : ∀ f : ↥G.edges ⊕ W → Bool, (#(nibbleSurvivingVertices G f) : ℝ) ^ 2 =
      ∑ u : W, ∑ v : W, if u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f
        then (1 : ℝ) else 0 := fun f ↦ by
    have h1 : (#(nibbleSurvivingVertices G f) : ℝ) =
        ∑ u : W, if u ∈ nibbleSurvivingVertices G f then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    rw [sq, h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hu : u ∈ nibbleSurvivingVertices G f <;>
      by_cases hv : v ∈ nibbleSurvivingVertices G f <;> simp [hu, hv]
  have hswap : (∑ f : ↥G.edges ⊕ W → Bool,
        condConfigWeight (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) f *
          (#(nibbleSurvivingVertices G f) : ℝ) ^ 2) =
      ∑ u : W, ∑ v : W, weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦
        (u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f) ∧
          nibbleGoodEvent G D_t ε_t L f) := by
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦
      sum_condConfigWeight_mul_ite (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) _
  have hZ0 : 0 ≤ weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) :=
    weightedPiProb_nonneg hw _
  have hpair_cond : ∀ u v : W, weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦
        (u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f) ∧
          nibbleGoodEvent G D_t ε_t L f) ≤
      (1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
        weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦
          u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f) *
        weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := fun u v ↦ by
    have hdegE : (Finset.univ.filter fun w' : W ↦
        ¬Disjoint (nibbleSurvSupport G u ∪ nibbleSurvSupport G v)
          (nibbleBadSupport G w')).card ≤ 2 * nibbleLLLDeg k D_t := by
      have hsub : (Finset.univ.filter fun w' : W ↦
          ¬Disjoint (nibbleSurvSupport G u ∪ nibbleSurvSupport G v) (nibbleBadSupport G w')) ⊆
          (Finset.univ.filter fun w' : W ↦
            ¬Disjoint (nibbleBadSupport G u) (nibbleBadSupport G w')) ∪
          (Finset.univ.filter fun w' : W ↦
            ¬Disjoint (nibbleBadSupport G v) (nibbleBadSupport G w')) := fun w' hw' ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hw' ⊢
        by_contra hnot; push Not at hnot
        exact hw' (Finset.disjoint_union_left.mpr
          ⟨hnot.1.mono_left (nibbleSurvSupport_subset_nibbleBadSupport G (by omega) u),
            hnot.2.mono_left (nibbleSurvSupport_subset_nibbleBadSupport G (by omega) v)⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        ((Nat.add_le_add (card_filter_not_disjoint_nibbleBadSupport_le G hdeg_M u)
          (card_filter_not_disjoint_nibbleBadSupport_le G hdeg_M v)).trans_eq
            (two_mul (nibbleLLLDeg k D_t)).symm))
    have hlocE : ∀ f g : ↥G.edges ⊕ W → Bool,
        (∀ a ∈ nibbleSurvSupport G u ∪ nibbleSurvSupport G v, f a = g a) →
        ((u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f) ↔
          (u ∈ nibbleSurvivingVertices G g ∧ v ∈ nibbleSurvivingVertices G g)) := fun f g hfg ↦
      and_congr
        (mem_nibbleSurvivingVertices_local G u fun a ha ↦ hfg a (Finset.mem_union_left _ ha))
        (mem_nibbleSurvivingVertices_local G v fun a ha ↦ hfg a (Finset.mem_union_right _ ha))
    have hcond := weightedPiProb_and_good_le_of_localLemma hw (nibbleBadSupport G)
      (nibbleBadEvent G (nibbleStepWeight G D_t ε_t) L D_t)
      (nibbleBadEvent_local G (nibbleStepWeight G D_t ε_t) L D_t)
      hdeg_lll hp_lll0 hcrit hprob_lll (nibbleSurvSupport G u ∪ nibbleSurvSupport G v)
      (fun f ↦ u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f) hlocE hdegE
    have hP0 : 0 ≤ weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦
        (u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f) ∧
          nibbleGoodEvent G D_t ε_t L f) :=
      weightedPiProb_nonneg hw _
    calc weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦
          (u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f) ∧
            nibbleGoodEvent G D_t ε_t L f)
        ≤ _ * ((1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
            (1 - 2 * nibbleLLLP L) ^ (2 * nibbleLLLDeg k D_t)) :=
          le_mul_of_one_le_right hP0 hinv_2d
      _ = (1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
            (weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦
              (u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f) ∧
                nibbleGoodEvent G D_t ε_t L f) *
              (1 - 2 * nibbleLLLP L) ^ (2 * nibbleLLLDeg k D_t)) := by ring
      _ ≤ (1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
            (weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦
              u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f) *
              weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L)) :=
          mul_le_mul_of_nonneg_left hcond (by positivity)
      _ = (1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦
            u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f) *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := by ring
  have hpair_ub : ∀ u v : W, weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦
        (u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f) ∧
          nibbleGoodEvent G D_t ε_t L f) ≤
      (1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
        (1 - nibbleStepMStar k D_t ε_t) ^ 2 *
        weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) +
        (if ¬Disjoint (nibbleSurvSupport G u) (nibbleSurvSupport G v) then
          2 * weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L)
        else 0) := fun u v ↦ by
    by_cases hdisj : Disjoint (nibbleSurvSupport G u) (nibbleSurvSupport G v)
    · simp only [hdisj, not_true_eq_false, ↓reduceIte, add_zero]
      have hind := weightedPiProb_and_eq_mul_of_disjoint_support hw (nibbleSurvSupport G u)
        (fun f ↦ u ∈ nibbleSurvivingVertices G f) (fun f ↦ v ∈ nibbleSurvivingVertices G f)
        (fun f g hfg ↦ mem_nibbleSurvivingVertices_local G u hfg)
        (fun f g hfg ↦ mem_nibbleSurvivingVertices_local G v fun a ha ↦
          hfg a (Finset.disjoint_right.mp hdisj ha))
      have hu_eq : weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ u ∈ nibbleSurvivingVertices G f) = 1 - nibbleStepMStar k D_t ε_t :=
        weightedPiProb_nibbleStep_survivingVertex_eq G hk3 hL hDt_lo hε0 hε1 hlin hdeg u
      have hv_eq : weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ v ∈ nibbleSurvivingVertices G f) = 1 - nibbleStepMStar k D_t ε_t :=
        weightedPiProb_nibbleStep_survivingVertex_eq G hk3 hL hDt_lo hε0 hε1 hlin hdeg v
      rw [hu_eq, hv_eq, ← sq] at hind
      exact hind ▸ hpair_cond u v
    · simp only [hdisj, not_false_eq_true, ↓reduceIte]
      have hle1 : weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦
          u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f) ≤ 1 :=
        (weightedPiProb_mono hw (Q := fun _ ↦ True) fun _ _ ↦ trivial).trans_eq
          (weightedPiProb_true hw)
      have h2Z : weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦
          (u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f) ∧
            nibbleGoodEvent G D_t ε_t L f) ≤
          2 * weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) :=
        (hpair_cond u v).trans (mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_right (by positivity) hle1).trans h8dp1) hZ0)
      have hnn : 0 ≤ (1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
          (1 - nibbleStepMStar k D_t ε_t) ^ 2 *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) :=
        mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hZ0
      linarith
  have hnd_sum : ∑ u : W, ∑ v : W,
      (if ¬Disjoint (nibbleSurvSupport G u) (nibbleSurvSupport G v) then
        2 * weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) else 0) ≤
      2 * (nibbleLLLDeg k D_t : ℝ) * (Fintype.card W : ℝ) *
        weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := by
    have hrow : ∀ u : W, (∑ v : W,
        if ¬Disjoint (nibbleSurvSupport G u) (nibbleSurvSupport G v) then
          2 * weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) else 0) ≤
        (nibbleLLLDeg k D_t : ℝ) * (2 *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L)) :=
      fun u ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard_le : (Finset.univ.filter fun v : W ↦
            ¬Disjoint (nibbleSurvSupport G u) (nibbleSurvSupport G v)).card ≤
              nibbleLLLDeg k D_t := by
          refine (Finset.card_le_card fun v hv ↦ ?_).trans
            (card_filter_not_disjoint_nibbleBadSupport_le G hdeg_M u)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact fun hd ↦ hv (hd.mono
            (nibbleSurvSupport_subset_nibbleBadSupport G (by omega) u)
            (nibbleSurvSupport_subset_nibbleBadSupport G (by omega) v))
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (mul_nonneg (by norm_num) hZ0)
    calc ∑ u : W, ∑ v : W, _
        ≤ ∑ _u : W, (nibbleLLLDeg k D_t : ℝ) * (2 *
            weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L)) :=
          Finset.sum_le_sum fun u _ ↦ hrow u
      _ = 2 * (nibbleLLLDeg k D_t : ℝ) * (Fintype.card W : ℝ) *
            weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hswap]
  calc ∑ u : W, ∑ v : W, weightedPiProb (nibbleStepWeight G D_t ε_t) (fun f ↦
        (u ∈ nibbleSurvivingVertices G f ∧ v ∈ nibbleSurvivingVertices G f) ∧
          nibbleGoodEvent G D_t ε_t L f)
      ≤ ∑ u : W, ∑ v : W, ((1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
            (1 - nibbleStepMStar k D_t ε_t) ^ 2 *
            weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) +
          if ¬Disjoint (nibbleSurvSupport G u) (nibbleSurvSupport G v) then
            2 * weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L)
          else 0) :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpair_ub u v
    _ = ((1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
          (1 - nibbleStepMStar k D_t ε_t) ^ 2 * (Fintype.card W : ℝ) ^ 2) *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) +
          ∑ u : W, ∑ v : W, if ¬Disjoint (nibbleSurvSupport G u) (nibbleSurvSupport G v) then
            2 * weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L)
          else 0 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ ((1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
            (1 - nibbleStepMStar k D_t ε_t) ^ 2 * (Fintype.card W : ℝ) ^ 2 +
          2 * (nibbleLLLDeg k D_t : ℝ) * (Fintype.card W : ℝ)) *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := by
          linarith [hnd_sum]

private lemma second_moment_good_le {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : UniformHypergraph k W) [Nonempty W] (hk3 : 3 ≤ k) {D_t ε_t L : ℝ}
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t)
    (hDt_hi : D_t ≤ Real.exp L) (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hlin : G.IsLinear)
    (hdeg : ∀ v : W, (1 - ε_t) * D_t ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (hw : IsProbWeight (nibbleStepWeight G D_t ε_t)) :
    ∑ f : ↥G.edges ⊕ W → Bool,
        condConfigWeight (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) f *
          ((#(nibbleSurvivingVertices G f) : ℝ) -
            (1 - nibbleStepMStar k D_t ε_t) * (Fintype.card W : ℝ)) ^ 2 ≤
      (8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L * (Fintype.card W : ℝ) ^ 2 +
        2 * (nibbleLLLDeg k D_t : ℝ) * (Fintype.card W : ℝ)) *
        weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := by
  classical
  obtain ⟨hDt100, _, _, hδ0, hkδ, _⟩ :=
    nibble_probWeight_and_params G hk3 hL hDt_lo hε0 hε1 hlin hdeg
  obtain ⟨v₀⟩ := ‹Nonempty W›
  have hm_bounds := matchedVertexProb_bounds hk3 hDt100 hε0 hε1 hδ0 hkδ hlin hdeg v₀
  have hm_half : nibbleStepMStar k D_t ε_t ≤ 1 / 2 := hm_bounds.2.1
  have hm_lo : (1 / 4 : ℝ) * nibbleStepDelta k ≤ nibbleStepMStar k D_t ε_t := hm_bounds.2.2.1
  have hm1 : 0 ≤ 1 - nibbleStepMStar k D_t ε_t := by linarith
  set N : ℝ := (Fintype.card W : ℝ)
  let μ : ℝ := (1 - nibbleStepMStar k D_t ε_t) * N
  let S_comp : (↥G.edges ⊕ W → Bool) → ℝ := fun f ↦
    ∑ u : W, if u ∉ nibbleSurvivingVertices G f then (1 : ℝ) else 0
  have hcard_comp : ∀ f : ↥G.edges ⊕ W → Bool,
      (#(nibbleSurvivingVertices G f) : ℝ) = N - S_comp f := fun f ↦ by
    have hsum1 : (#(nibbleSurvivingVertices G f) : ℝ) + S_comp f = N := by
      have hV : (#(nibbleSurvivingVertices G f) : ℝ) =
          ∑ u : W, if u ∈ nibbleSurvivingVertices G f then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      rw [hV, ← Finset.sum_add_distrib]
      calc ∑ u : W, ((if u ∈ nibbleSurvivingVertices G f then (1 : ℝ) else 0) +
              if u ∉ nibbleSurvivingVertices G f then (1 : ℝ) else 0)
          = ∑ _u : W, (1 : ℝ) := Finset.sum_congr rfl fun u _ ↦ by
              by_cases hu : u ∈ nibbleSurvivingVertices G f <;> simp [hu]
        _ = N := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  have hexp_f : ∀ f : ↥G.edges ⊕ W → Bool,
      ((#(nibbleSurvivingVertices G f) : ℝ) - (1 - nibbleStepMStar k D_t ε_t) * N) ^ 2 =
      (#(nibbleSurvivingVertices G f) : ℝ) ^ 2 + 2 * μ * S_comp f + (-2 * μ * N + μ ^ 2) :=
    fun f ↦ by
      calc ((#(nibbleSurvivingVertices G f) : ℝ) - (1 - nibbleStepMStar k D_t ε_t) * N) ^ 2
          = (#(nibbleSurvivingVertices G f) : ℝ) ^ 2 -
              2 * μ * (#(nibbleSurvivingVertices G f) : ℝ) + μ ^ 2 := by dsimp [μ]; ring
        _ = (#(nibbleSurvivingVertices G f) : ℝ) ^ 2 - 2 * μ * (N - S_comp f) + μ ^ 2 := by
              rw [hcard_comp f]
        _ = (#(nibbleSurvivingVertices G f) : ℝ) ^ 2 + 2 * μ * S_comp f + (-2 * μ * N + μ ^ 2) := by
              ring
  rw [Finset.sum_congr rfl fun f _ ↦ by rw [hexp_f f, mul_add, mul_add],
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 := weightedPiProb_surv_sq_and_good_sum_le G hk3 hL hDt_lo hDt_hi hε0 hε1 hlin hdeg hw
  have h2 := mul_le_mul_of_nonneg_left
    (weightedPiProb_surv_compl_and_good_sum_le G hk3 hL hDt_lo hDt_hi hε0 hε1 hlin hdeg hw)
    (by dsimp [μ]; positivity : 0 ≤ 2 * μ)
  have h2_eq : ∑ f : ↥G.edges ⊕ W → Bool,
        condConfigWeight (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) f *
          (2 * μ * S_comp f) =
      2 * μ * ∑ f : ↥G.edges ⊕ W → Bool,
        condConfigWeight (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) f *
          S_comp f := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f _ ↦ by ring
  have h3_eq : ∑ f : ↥G.edges ⊕ W → Bool,
        condConfigWeight (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) f *
          (-2 * μ * N + μ ^ 2) =
      (-2 * μ * N + μ ^ 2) *
        weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := by
    rw [← Finset.sum_mul, sum_condConfigWeight_eq]; ring
  rw [h2_eq, h3_eq]
  have hZ0 : 0 ≤ weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) :=
    weightedPiProb_nonneg hw _
  have hp_lll0 : 0 ≤ nibbleLLLP L := by dsimp [nibbleLLLP]; positivity
  have hcancel : 2 * μ * ((1 + 4 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
          nibbleStepMStar k D_t ε_t * N *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L)) +
      (-2 * μ * N + μ ^ 2) *
        weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) +
      ((1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
          (1 - nibbleStepMStar k D_t ε_t) ^ 2 * N ^ 2 +
        2 * (nibbleLLLDeg k D_t : ℝ) * N) *
        weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) ≤
      (8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L * N ^ 2 +
        2 * (nibbleLLLDeg k D_t : ℝ) * N) *
        weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := by
    have hid : 2 * μ * ((1 + 4 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
            nibbleStepMStar k D_t ε_t * N *
            weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L)) +
        (-2 * μ * N + μ ^ 2) *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) +
        ((1 + 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L) *
            (1 - nibbleStepMStar k D_t ε_t) ^ 2 * N ^ 2 +
          2 * (nibbleLLLDeg k D_t : ℝ) * N) *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) =
        (8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L * (1 - nibbleStepMStar k D_t ε_t) * N ^ 2 +
          2 * (nibbleLLLDeg k D_t : ℝ) * N) *
          weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L) := by
      dsimp [μ]; ring
    rw [hid]
    refine mul_le_mul_of_nonneg_right ?_ hZ0
    have hcoeff : 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L *
          (1 - nibbleStepMStar k D_t ε_t) * N ^ 2 ≤
        8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L * N ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (by linarith)) (sq_nonneg N)
    linarith
  linarith [h1, h2, hcancel]

private lemma exists_nibble_config_large_N {k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : UniformHypergraph k W) [Nonempty W] (hk3 : 3 ≤ k) {D_t ε_t L : ℝ}
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t)
    (hDt_hi : D_t ≤ Real.exp L) (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hlin : G.IsLinear)
    (hdeg : ∀ v : W, (1 - ε_t) * D_t ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (hN_gt : 16 * (nibbleLLLDeg k D_t : ℝ) * D_t < (Fintype.card W : ℝ)) :
    ∃ f : ↥G.edges ⊕ W → Bool, GoodNibbleConfig G D_t ε_t L f := by
  classical
  obtain ⟨_, hDt_pos, _, _, _, hw⟩ :=
    nibble_probWeight_and_params G hk3 hL hDt_lo hε0 hε1 hlin hdeg
  obtain ⟨_, hdeg_lll, hprob_lll, hcrit, h16d, _, _, _, _⟩ :=
    nibble_lll_setup G hk3 hL hDt_lo hDt_hi hε0 hε1 hlin hdeg
  set N : ℝ := (Fintype.card W : ℝ)
  have hp_lll0 : 0 ≤ nibbleLLLP L := by dsimp [nibbleLLLP]; positivity
  set Z : ℝ := weightedPiProb (nibbleStepWeight G D_t ε_t) (nibbleGoodEvent G D_t ε_t L)
  have hZ_pos : 0 < Z := weightedPiProb_good_pos_of_localLemma hw (nibbleBadSupport G)
    (nibbleBadEvent G (nibbleStepWeight G D_t ε_t) L D_t)
    (nibbleBadEvent_local G (nibbleStepWeight G D_t ε_t) L D_t) hdeg_lll hp_lll0 hcrit hprob_lll
  have hN_pos : 0 < N := lt_of_le_of_lt (by positivity) hN_gt
  let E₁ : (↥G.edges ⊕ W → Bool) → Prop := fun f ↦
    (1 - nibbleStepMStar k D_t ε_t + L / Real.sqrt D_t) * N < (#(nibbleSurvivingVertices G f) : ℝ)
  let E₂ : (↥G.edges ⊕ W → Bool) → Prop := fun f ↦
    64 * (ε_t + 1 / D_t) * N + 8 * L <
      (#(Finset.univ.filter fun v : W ↦ f (Sum.inr v) = false) : ℝ)
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL900 : (900 : ℝ) ≤ L := by nlinarith
  have hE₂_bound : weightedPiProb (nibbleStepWeight G D_t ε_t)
      (fun f ↦ E₂ f ∧ nibbleGoodEvent G D_t ε_t L f) ≤ (1 / 64 : ℝ) * Z := by
    let thresh₂ : ℝ := 64 * (ε_t + 1 / D_t) * N + 8 * L
    have hsum₂ := weightedPiProb_thinned_and_good_sum_le G hk3 hL hDt_lo hDt_hi hε0 hε1 hlin hdeg
      hw
    have hmarkov : thresh₂ * weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ E₂ f ∧ nibbleGoodEvent G D_t ε_t L f) ≤
        (ε_t + 1 / D_t) * N * Z := by
      rw [weightedPiProb_eq, Finset.mul_sum]
      refine (Finset.sum_le_sum fun f _ ↦ ?_).trans hsum₂
      by_cases hfg : E₂ f ∧ nibbleGoodEvent G D_t ε_t L f
      · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hfg), condConfigWeight_eq_of_pos hfg.2,
          mul_comm thresh₂]
        dsimp only [thresh₂]
        exact mul_le_mul_of_nonneg_left hfg.1.le (configWeight_nonneg hw f)
      · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hfg hp), mul_zero]
        exact mul_nonneg (condConfigWeight_nonneg hw _ f) (Nat.cast_nonneg _)
    have hcoeff_pos : 0 < 64 * ((ε_t + 1 / D_t) * N) := by positivity
    have hP0 : 0 ≤ weightedPiProb (nibbleStepWeight G D_t ε_t)
        (fun f ↦ E₂ f ∧ nibbleGoodEvent G D_t ε_t L f) := weightedPiProb_nonneg hw _
    have hle_thresh : 64 * ((ε_t + 1 / D_t) * N) ≤ thresh₂ := by
      dsimp [thresh₂]; linarith [show (0 : ℝ) ≤ 8 * L by linarith]
    have hmul := (mul_le_mul_of_nonneg_right hle_thresh hP0).trans hmarkov
    have hrhs : (ε_t + 1 / D_t) * N * Z = (64 * ((ε_t + 1 / D_t) * N)) * ((1 / 64 : ℝ) * Z) := by
      ring
    rw [hrhs] at hmul
    exact le_of_mul_le_mul_left hmul hcoeff_pos
  have hE₁_bound : weightedPiProb (nibbleStepWeight G D_t ε_t)
      (fun f ↦ E₁ f ∧ nibbleGoodEvent G D_t ε_t L f) ≤ (1 / 2 : ℝ) * Z := by
    let dev : ℝ := (L / Real.sqrt D_t) * N
    have hdev_pos : 0 < dev := by positivity
    have hdev_sq : dev ^ 2 = (L ^ 2 / D_t) * N ^ 2 := by
      dsimp [dev]; rw [mul_pow, div_pow, Real.sq_sqrt hDt_pos.le]
    have hsum₁ := second_moment_good_le G hk3 hL hDt_lo hDt_hi hε0 hε1 hlin hdeg hw
    have hcheb : dev ^ 2 * weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ E₁ f ∧ nibbleGoodEvent G D_t ε_t L f) ≤
        (8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L * N ^ 2 +
          2 * (nibbleLLLDeg k D_t : ℝ) * N) * Z := by
      rw [weightedPiProb_eq, Finset.mul_sum]
      refine (Finset.sum_le_sum fun f _ ↦ ?_).trans hsum₁
      by_cases hfg : E₁ f ∧ nibbleGoodEvent G D_t ε_t L f
      · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hfg), condConfigWeight_eq_of_pos hfg.2,
          mul_comm (dev ^ 2)]
        have hlt : dev <
            (#(nibbleSurvivingVertices G f) : ℝ) - (1 - nibbleStepMStar k D_t ε_t) * N := by
          have := hfg.1
          dsimp [E₁] at this
          dsimp [dev]
          linarith [show (1 - nibbleStepMStar k D_t ε_t + L / Real.sqrt D_t) * N =
            (1 - nibbleStepMStar k D_t ε_t) * N + (L / Real.sqrt D_t) * N by ring]
        have hsq_le : dev ^ 2 ≤
            ((#(nibbleSurvivingVertices G f) : ℝ) - (1 - nibbleStepMStar k D_t ε_t) * N) ^ 2 :=
          pow_le_pow_left₀ hdev_pos.le hlt.le 2
        exact mul_le_mul_of_nonneg_left hsq_le (configWeight_nonneg hw f)
      · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hfg hp), mul_zero]
        exact mul_nonneg (condConfigWeight_nonneg hw _ f) (sq_nonneg _)
    have hL2_ge1 : 1 ≤ L ^ 2 := by nlinarith
    have hterm1 : 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L * N ^ 2 ≤
        (1 / 4 : ℝ) * (L ^ 2 / D_t) * N ^ 2 := by
      have h1 : 32 * (nibbleLLLDeg k D_t : ℝ) * D_t * nibbleLLLP L ≤ 1 := by linarith [h16d]
      have h2 : 8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L ≤ (1 / 4 : ℝ) * (1 / D_t) := by
        rw [mul_one_div, le_div_iff₀ hDt_pos]; linarith
      have h3 : (1 / 4 : ℝ) * (1 / D_t) ≤ (1 / 4 : ℝ) * (L ^ 2 / D_t) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL2_ge1 hDt_pos.le) (by norm_num)
      exact mul_le_mul_of_nonneg_right (h2.trans h3) (sq_nonneg N)
    have hterm2 : 2 * (nibbleLLLDeg k D_t : ℝ) * N ≤ (1 / 4 : ℝ) * (L ^ 2 / D_t) * N ^ 2 := by
      have h1 : 2 * (nibbleLLLDeg k D_t : ℝ) * N * D_t ≤ (1 / 8 : ℝ) * N ^ 2 := by nlinarith
      have h2 : 2 * (nibbleLLLDeg k D_t : ℝ) * N ≤ (1 / 8 : ℝ) * (N ^ 2 / D_t) := by
        rw [← mul_div_assoc, le_div_iff₀ hDt_pos]; linarith
      have h3 : (1 / 8 : ℝ) * (N ^ 2 / D_t) ≤ (1 / 4 : ℝ) * (L ^ 2 / D_t) * N ^ 2 := by
        have : (1 / 8 : ℝ) ≤ (1 / 4 : ℝ) * L ^ 2 := by linarith
        calc (1 / 8 : ℝ) * (N ^ 2 / D_t)
            ≤ ((1 / 4 : ℝ) * L ^ 2) * (N ^ 2 / D_t) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = (1 / 4 : ℝ) * (L ^ 2 / D_t) * N ^ 2 := by ring
      exact h2.trans h3
    have hrhs_le : (8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L * N ^ 2 +
          2 * (nibbleLLLDeg k D_t : ℝ) * N) * Z ≤ dev ^ 2 * ((1 / 2 : ℝ) * Z) := by
      rw [hdev_sq]
      calc (8 * (nibbleLLLDeg k D_t : ℝ) * nibbleLLLP L * N ^ 2 +
              2 * (nibbleLLLDeg k D_t : ℝ) * N) * Z
          ≤ ((1 / 4 : ℝ) * (L ^ 2 / D_t) * N ^ 2 + (1 / 4 : ℝ) * (L ^ 2 / D_t) * N ^ 2) * Z :=
            mul_le_mul_of_nonneg_right (add_le_add hterm1 hterm2) hZ_pos.le
        _ = (L ^ 2 / D_t) * N ^ 2 * ((1 / 2 : ℝ) * Z) := by ring
    exact le_of_mul_le_mul_left (hcheb.trans hrhs_le) (sq_pos_of_pos hdev_pos)
  have hgood_both_pos : 0 < weightedPiProb (nibbleStepWeight G D_t ε_t)
      (fun f ↦ (¬E₁ f ∧ ¬E₂ f) ∧ nibbleGoodEvent G D_t ε_t L f) := by
    have hna := weightedPiProb_not_and (nibbleStepWeight G D_t ε_t)
      (fun f ↦ E₁ f ∨ E₂ f) (nibbleGoodEvent G D_t ε_t L)
    have hcongr : weightedPiProb (nibbleStepWeight G D_t ε_t)
        (fun f ↦ ¬(E₁ f ∨ E₂ f) ∧ nibbleGoodEvent G D_t ε_t L f) =
        weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ (¬E₁ f ∧ ¬E₂ f) ∧ nibbleGoodEvent G D_t ε_t L f) :=
      weightedPiProb_congr fun f ↦ and_congr_left fun _ ↦ not_or
    have hunion : weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ (E₁ f ∨ E₂ f) ∧ nibbleGoodEvent G D_t ε_t L f) ≤
        weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ E₁ f ∧ nibbleGoodEvent G D_t ε_t L f) +
          weightedPiProb (nibbleStepWeight G D_t ε_t)
            (fun f ↦ E₂ f ∧ nibbleGoodEvent G D_t ε_t L f) := by
      have hcon : weightedPiProb (nibbleStepWeight G D_t ε_t)
          (fun f ↦ (E₁ f ∨ E₂ f) ∧ nibbleGoodEvent G D_t ε_t L f) =
          weightedPiProb (nibbleStepWeight G D_t ε_t)
            (fun f ↦ (E₁ f ∧ nibbleGoodEvent G D_t ε_t L f) ∨
              (E₂ f ∧ nibbleGoodEvent G D_t ε_t L f)) :=
        weightedPiProb_congr fun f ↦ or_and_right
      rw [hcon]
      exact weightedPiProb_or_le hw _ _
    rw [← hcongr, hna]
    linarith
  obtain ⟨f, ⟨hnE₁, hnE₂⟩, hgood⟩ := exists_of_weightedPiProb_pos hgood_both_pos
  exact ⟨f, hgood, not_lt.mp hnE₁, not_lt.mp hnE₂⟩

end SmallAndLargeCases

/-! ### 3. Main Single-Step Lemma and Alon–Kim–Spencer Proof -/

section MainResults

private lemma exists_nibble_config.{u} {k : ℕ} {W : Type u} [Fintype W] [DecidableEq W]
    (G : UniformHypergraph k W) [Nonempty W] (hk3 : 3 ≤ k) {D_t ε_t L : ℝ}
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t)
    (hDt_hi : D_t ≤ Real.exp L) (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hlin : G.IsLinear)
    (hdeg : ∀ v : W, (1 - ε_t) * D_t ≤ (G.degree v : ℝ) ∧ (G.degree v : ℝ) ≤ (1 + ε_t) * D_t) :
    ∃ f : ↥G.edges ⊕ W → Bool, GoodNibbleConfig G D_t ε_t L f := by
  by_cases hN : (Fintype.card W : ℝ) ≤ 16 * (nibbleLLLDeg k D_t : ℝ) * D_t
  · exact exists_nibble_config_small_N G hk3 hL hDt_lo hDt_hi hε0 hε1 hlin hdeg hN
  · exact exists_nibble_config_large_N G hk3 hL hDt_lo hDt_hi hε0 hε1 hlin hdeg (lt_of_not_ge hN)

/-- Single randomized nibble step on a finite linear `k`-uniform hypergraph `G` (`k ≥ 3`) whose
vertex degrees satisfy `|deg_G(v) - D_t| ≤ ε_t * D_t`, producing a matching `M ⊆ G.edges` and a
partition `V' ⊔ W_thin` of the uncovered vertices meeting the deterministic nibble schedule size
and degree invariants. -/
theorem exists_linearNibble_nextStep.{u} {k : ℕ} {W : Type u} [Fintype W] [DecidableEq W]
    (G : UniformHypergraph k W) (hk3 : 3 ≤ k) {D_t ε_t L : ℝ}
    (hL : 100 * (k : ℝ) ^ 2 ≤ L)
    (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t)
    (hDt_hi : D_t ≤ Real.exp L)
    (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hlin : G.IsLinear)
    (hdeg : ∀ v : W, |(G.degree v : ℝ) - D_t| ≤ ε_t * D_t) :
    ∃ (M : Finset (Finset W)) (V' W_thin : Finset W),
      M ⊆ G.edges ∧ (M : Set (Finset W)).PairwiseDisjoint id ∧
        Disjoint V' (M.biUnion id) ∧
        Disjoint W_thin (M.biUnion id) ∧
        Disjoint V' W_thin ∧
        (Fintype.card W : ℝ) - (k : ℝ) * (#M : ℝ) = (#V' : ℝ) + (#W_thin : ℝ) ∧
        (#V' : ℝ) ≤
          (1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ))) + L / Real.sqrt D_t) *
            (Fintype.card W : ℝ) ∧
        (#W_thin : ℝ) ≤
          64 * (ε_t + 1 / D_t) * (Fintype.card W : ℝ) + 8 * L ∧
        ∀ v ∈ V',
          |((G.induce V').degree v : ℝ) -
              (1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ)))) ^ (k - 1) * D_t| ≤
            (ε_t + ((2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 +
              (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t) /
                ((1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ)))) ^ (k - 1) * D_t)) *
              ((1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ)))) ^ (k - 1) * D_t) := by
  classical
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  obtain ⟨hDt100, hL900, _, hDt_pos, _⟩ := nibble_base_params hk3 hL hDt_lo hε1
  rcases isEmpty_or_nonempty W with hW_empty | hW_ne
  · refine ⟨∅, ∅, ∅, Finset.empty_subset _, by simp, by simp, by simp, by simp, ?_, ?_, ?_, by simp⟩
    · simp [Fintype.card_eq_zero]
    · simp [Fintype.card_eq_zero]
    · simp only [Finset.card_empty, CharP.cast_eq_zero, Fintype.card_eq_zero, mul_zero]
      linarith
  have hdeg' : ∀ v : W, (1 - ε_t) * D_t ≤ (G.degree v : ℝ) ∧
      (G.degree v : ℝ) ≤ (1 + ε_t) * D_t := fun v ↦ by
    have h := abs_sub_le_iff.mp (hdeg v)
    constructor <;> linarith
  obtain ⟨f, hf⟩ := exists_nibble_config G hk3 hL hDt_lo hDt_hi hε0 hε1 hlin hdeg'
  dsimp only [GoodNibbleConfig, nibbleGoodEvent, nibbleStepWeight, nibbleStepMStar,
    nibbleStepDelta] at hf
  rcases hf with ⟨hgood, hsurv, hthin⟩
  set δ : ℝ := 1 / (16 * (k : ℝ))
  set mStar : ℝ := nibbleMStar k D_t ε_t δ
  set w := nibbleWeight G (δ / D_t) mStar
  refine ⟨nibbleMatching G f, nibbleSurvivingVertices G f, nibbleThinnedVertices G f,
    nibbleMatching_subset G f, nibbleMatching_pairwiseDisjoint G f,
    disjoint_nibbleSurvivingVertices_nibbleMatching G f,
    disjoint_nibbleThinnedVertices_nibbleMatching G f,
    disjoint_nibbleSurvivingVertices_nibbleThinnedVertices G f,
    card_nibbleSurvivingVertices_add_thinned G f, hsurv, ?_, ?_⟩
  · exact (by exact_mod_cast card_nibbleThinnedVertices_le G f :
      (#(nibbleThinnedVertices G f) : ℝ) ≤
        (#(Finset.univ.filter fun v : W ↦ f (Sum.inr v) = false) : ℝ)).trans hthin
  · intro v hv
    have hδ0 : 0 < δ := by dsimp [δ]; positivity
    have hkδ : (k : ℝ) * δ ≤ 1 / 16 := by
      dsimp [δ]; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    obtain ⟨_, hm_half, _, _⟩ :=
      matchedVertexProb_bounds hk3 hDt100 hε0 hε1 hδ0 hkδ hlin hdeg' v
    have hq_pos : 0 < 1 - mStar := by linarith
    have hDnext_pos : 0 < (1 - mStar) ^ (k - 1) * D_t :=
      mul_pos (pow_pos hq_pos _) hDt_pos
    have hdeg_ind : ((G.induce (nibbleSurvivingVertices G f)).degree v : ℝ) =
        (#(nibbleIncidentAfter G v f) : ℝ) := by
      exact_mod_cast degree_induce_eq_card_nibbleIncidentAfter G hv
    have hconc : |(#(nibbleIncidentAfter G v f) : ℝ) -
        ∑ g : ↥G.edges ⊕ W → Bool, configWeight w g * (#(nibbleIncidentAfter G v g) : ℝ)| ≤
        (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t := (not_le.mp (hgood v)).le
    have hexp_eq : (∑ g : ↥G.edges ⊕ W → Bool, configWeight w g *
        (#(nibbleIncidentAfter G v g) : ℝ)) =
        ∑ e ∈ G.incEdges v, edgeSurviveExpect G (δ / D_t) mStar (e.erase v) :=
      sum_configWeight_card_nibbleIncidentAfter_eq G (δ / D_t) mStar v
    have hexp_app := sum_edgeSurviveExpect_approx hk3 hDt100 hε0 hε1 hδ0 hkδ hlin hdeg' v
    have hdeg_v : |(1 - mStar) ^ (k - 1) * (G.degree v : ℝ) - (1 - mStar) ^ (k - 1) * D_t| ≤
        ε_t * ((1 - mStar) ^ (k - 1) * D_t) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hq_pos.le _)]
      calc (1 - mStar) ^ (k - 1) * |(G.degree v : ℝ) - D_t|
          ≤ (1 - mStar) ^ (k - 1) * (ε_t * D_t) :=
            mul_le_mul_of_nonneg_left (hdeg v) (pow_nonneg hq_pos.le _)
        _ = ε_t * ((1 - mStar) ^ (k - 1) * D_t) := by ring
    have hrhs_eq : (ε_t + ((2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 +
        (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t) / ((1 - mStar) ^ (k - 1) * D_t)) *
        ((1 - mStar) ^ (k - 1) * D_t) =
        ε_t * ((1 - mStar) ^ (k - 1) * D_t) + (2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 +
          (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t := by
      rw [add_mul, div_mul_cancel₀ _ hDnext_pos.ne']
      ring
    rw [hdeg_ind, hrhs_eq]
    rw [hexp_eq] at hconc
    have htri1 := abs_sub_le (#(nibbleIncidentAfter G v f) : ℝ)
      (∑ e ∈ G.incEdges v, edgeSurviveExpect G (δ / D_t) mStar (e.erase v))
      ((1 - mStar) ^ (k - 1) * (G.degree v : ℝ))
    have htri2 := abs_sub_le (#(nibbleIncidentAfter G v f) : ℝ)
      ((1 - mStar) ^ (k - 1) * (G.degree v : ℝ)) ((1 - mStar) ^ (k - 1) * D_t)
    linarith

end MainResults

end TauCeti.UniformHypergraph

namespace Combinatorics.LinearNibble

open TauCeti (UniformHypergraph)
open TauCeti.UniformHypergraph

/-- **Alon–Kim–Spencer Near-Perfect Matching Theorem** (proved under standard Lean axioms):
for every `k ≥ 3`, there exist `D₀ ≥ 2` and `C, c ≥ 0` (depending only on `k`) such that every
strictly `D`-regular (`D ≥ D₀`) linear `k`-uniform hypergraph `H` on `Fin n` admits a matching
`M ⊆ H.edges` leaving at most `C * n * D ^ (-1 / (k - 1)) * (log D) ^ c` vertices uncovered. -/
theorem alonKimSpencer_regular_nearPerfectMatching_proof (k : ℕ) (hk : 3 ≤ k) :
    ∃ D₀ : ℕ, 2 ≤ D₀ ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∃ c : ℝ, 0 ≤ c ∧
          ∀ {n D : ℕ} (H : UniformHypergraph k (Fin n)),
            D₀ ≤ D → H.IsLinear → (∀ v : Fin n, H.degree v = D) →
              ∃ M : Finset (Finset (Fin n)),
                M ⊆ H.edges ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧
                  ((n : ℝ) - (k : ℝ) * (#M : ℝ)) ≤
                    C * (n : ℝ) * (D : ℝ) ^ (-((k : ℝ) - 1)⁻¹) * (Real.log (D : ℝ)) ^ c := by
  refine ⟨Nat.ceil (Real.exp (100 * (k : ℝ) ^ 2)) + 2, by omega,
    (2 : ℝ) ^ (2 * k + 56) * (k : ℝ) ^ 14, by positivity, 2, by norm_num, ?_⟩
  intro n D H hD hlin hreg
  obtain ⟨hL, hD_floor⟩ := nibbleSchedule_threshold hk hD
  have hexp_le_D : Real.exp (100 * (k : ℝ) ^ 2) ≤ (D : ℝ) := by
    have hD' : (Nat.ceil (Real.exp (100 * (k : ℝ) ^ 2)) : ℝ) + 2 ≤ (D : ℝ) := by exact_mod_cast hD
    linarith [Nat.le_ceil (Real.exp (100 * (k : ℝ) ^ 2))]
  have hD_pos : (0 : ℝ) < D := lt_of_lt_of_le (Real.exp_pos _) hexp_le_D
  have hD_hi : (D : ℝ) ≤ Real.exp (Real.log (D : ℝ)) := (Real.exp_log hD_pos).symm.le
  obtain ⟨T, hT_le, hT_floor, hT_stop⟩ := nibbleSchedule_exists_stop hk hL hD_floor hD_hi
  have hstep : ∀ t < T, ∀ {W : Type} [Fintype W] [DecidableEq W]
      (G : UniformHypergraph k W), G.IsLinear →
      (∀ v : W, |(G.degree v : ℝ) - nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) t| ≤
        nibbleScheduleEps k (D : ℝ) (Real.log (D : ℝ)) t *
          nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) t) →
      ∃ (M : Finset (Finset W)) (V' W_thin : Finset W),
        M ⊆ G.edges ∧ (M : Set (Finset W)).PairwiseDisjoint id ∧
          Disjoint V' (M.biUnion id) ∧
          (Fintype.card W : ℝ) - (k : ℝ) * (#M : ℝ) = (#V' : ℝ) + (#W_thin : ℝ) ∧
          (#V' : ℝ) ≤
            (1 - nibbleMStar k (nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) t)
              (nibbleScheduleEps k (D : ℝ) (Real.log (D : ℝ)) t) (1 / (16 * (k : ℝ))) +
              Real.log (D : ℝ) /
                Real.sqrt (nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) t)) *
              (Fintype.card W : ℝ) ∧
          (#W_thin : ℝ) ≤
            64 * (nibbleScheduleEps k (D : ℝ) (Real.log (D : ℝ)) t +
              1 / nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) t) *
              (Fintype.card W : ℝ) + 8 * Real.log (D : ℝ) ∧
          ∀ v ∈ V', |((G.induce V').degree v : ℝ) -
            nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) (t + 1)| ≤
            nibbleScheduleEps k (D : ℝ) (Real.log (D : ℝ)) (t + 1) *
              nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) (t + 1) := by
    intro t ht W _ _ G hG_lin hG_deg
    obtain ⟨hε0, _, hε1, hDt_le, _, _⟩ :=
      nibbleSchedule_bounds hk hL hD_floor hT_floor (Nat.le_of_lt ht)
    have hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * (Real.log (D : ℝ)) ^ 2 ≤
        nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) t := by
      have hfl := hT_floor t ht
      rw [nibbleFloor_def] at hfl
      have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 20 ≤ 2 * k + 36)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity))
        (sq_nonneg _)).trans hfl
    have hDt_hi : nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) t ≤ Real.exp (Real.log (D : ℝ)) :=
      hDt_le.trans hD_hi
    obtain ⟨M, V', W_thin, hM_sub, hM_disj, hV'_disj, _, _, hcard, hV'_card, hW_card, hdeg_next⟩ :=
      exists_linearNibble_nextStep.{0} G hk hL hDt_lo hDt_hi hε0 hε1 hG_lin hG_deg
    refine ⟨M, V', W_thin, hM_sub, hM_disj, hV'_disj, hcard, hV'_card, hW_card, ?_⟩
    simpa only [← nibbleScheduleD_succ, ← nibbleScheduleEps_succ] using hdeg_next
  obtain ⟨M, hM_sub, hM_disj, hbound⟩ :=
    nibble_matching_lift_iterate.{0} hk hD hlin hreg hT_le hT_floor hT_stop hstep
  refine ⟨M, hM_sub, hM_disj, ?_⟩
  simpa only [Fintype.card_fin, ← Real.rpow_natCast, Nat.cast_ofNat] using hbound

end Combinatorics.LinearNibble
