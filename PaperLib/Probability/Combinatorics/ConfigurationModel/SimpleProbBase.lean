/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.DoubleSwitch
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Configuration Model Simple-Pairing Probability Asymptotics: Series and Upper/Lower Sum Helpers

This module provides the analytical series helpers, factorial-moment tail bounds, unconditional
exponential lower bound on simplicity probability, and sharp upper/lower defect-sum bounds used
by `PaperLib.Probability.Combinatorics.ConfigurationModel.SimpleProb`.

## Main definitions

* `SimpleGraph.configLambda`: the McKay–Wormald parameter
  `λ(d) = (∑ v, d v * (d v - 1)) / (2 * ∑ v, d v)`.

## Main results

* `SimpleGraph.configPairingMeasure_real_isSimplePairing`: expresses
  `(configPairingMeasure d).real {σ | IsSimplePairing σ}` as `#(pairingClass d 0 0 0) / #P`.
* `SimpleGraph.configPairingMeasure_real_isSimplePairing_exp_lower`: unconditional finite
  exponential lower bound `exp (-20 * Δ ^ 2)` whenever `Even L` and `1000 * Δ ^ 3 ≤ L`.
* `SimpleGraph.card_pairingClass_zero_pos`: nonemptiness of simple pairings under
  `Even L` and `1000 * Δ ^ 3 ≤ L`.
-/

open scoped BigOperators Finset Nat
open MeasureTheory ProbabilityTheory Filter Topology

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-! ### Section 1: Parameter `configLambda` and Basic Probability Bridge -/

/-- The McKay–Wormald simplicity parameter
`λ(d) = (∑ v, d v * (d v - 1)) / (2 * ∑ v, d v)`. -/
noncomputable def configLambda (d : V → ℕ) : ℝ :=
  (degFactorialTwo d : ℝ) / (2 * (∑ v : V, d v : ℕ))

/-- Definitional equality for `SimpleGraph.configLambda`. -/
theorem configLambda_def (d : V → ℕ) :
    configLambda d = (degFactorialTwo d : ℝ) / (2 * (∑ v : V, d v : ℕ)) := rfl

/-- `configLambda d` is non-negative. -/
theorem configLambda_nonneg (d : V → ℕ) : 0 ≤ configLambda d := by
  unfold configLambda
  positivity

/-- Upper bound `configLambda d ≤ Δ / 2` where `Δ = Finset.univ.sup d`. -/
theorem configLambda_le_half_sup (d : V → ℕ) :
    configLambda d ≤ ((Finset.univ.sup d : ℕ) : ℝ) / 2 := by
  unfold configLambda
  set L : ℕ := ∑ v : V, d v
  set Δ : ℕ := Finset.univ.sup d
  by_cases hL : L = 0
  · rw [hL]; simp only [Nat.cast_zero, mul_zero, div_zero]; positivity
  · have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hle : (degFactorialTwo d : ℝ) ≤ (L : ℝ) * (Δ : ℝ) := by
      exact_mod_cast degFactorialTwo_le_sum_mul_sup d
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- When every vertex has degree `0`, `configLambda d = 0`. -/
theorem configLambda_eq_zero_of_sup_eq_zero {d : V → ℕ} (hΔ : Finset.univ.sup d = 0) :
    configLambda d = 0 := by
  have hd : ∀ v : V, d v = 0 := fun v ↦
    Nat.eq_zero_of_le_zero ((Finset.le_sup (f := d) (Finset.mem_univ v)).trans hΔ.le)
  simp [configLambda, degFactorialTwo_def, hd]

/-- Express `(configPairingMeasure d).real {σ | IsSimplePairing σ}` as the ratio
`#(pairingClass d 0 0 0) / #(pairingFinset (HalfEdge d))`. -/
theorem configPairingMeasure_real_isSimplePairing [DecidableEq V] (d : V → ℕ)
    [MeasurableSpace (Equiv.Perm (HalfEdge d))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge d))] :
    (configPairingMeasure d).real {σ | IsSimplePairing σ} =
      (#(pairingClass d 0 0 0) : ℝ) / (#(pairingFinset (HalfEdge d)) : ℝ) := by
  rw [configPairingMeasure_def, Measure.real_def]
  have hS : {σ : Equiv.Perm (HalfEdge d) | IsSimplePairing σ} =
      (pairingClass d 0 0 0 : Set (Equiv.Perm (HalfEdge d))) := by
    ext σ
    simp only [Finset.mem_coe, Set.mem_ofPred_eq, mem_pairingClass_zero_iff]
  have hinter : pairingFinset (HalfEdge d) ∩ pairingClass d 0 0 0 = pairingClass d 0 0 0 := by
    ext σ
    simp only [Finset.mem_inter, mem_pairingFinset, mem_pairingClass_zero_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.isPairing, h⟩⟩
  rw [hS, ProbabilityTheory.uniformOn_apply_finset, hinter, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- When all vertex degrees are `0`, the unique pairing on the empty half-edge type is simple, so
`(configPairingMeasure d).real {σ | IsSimplePairing σ} = 1`. -/
theorem configPairingMeasure_real_isSimplePairing_of_sup_eq_zero [DecidableEq V] {d : V → ℕ}
    [MeasurableSpace (Equiv.Perm (HalfEdge d))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge d))]
    (hΔ : Finset.univ.sup d = 0) :
    (configPairingMeasure d).real {σ | IsSimplePairing σ} = 1 := by
  have hd : ∀ v : V, d v = 0 := fun v ↦
    Nat.eq_zero_of_le_zero ((Finset.le_sup (f := d) (Finset.mem_univ v)).trans hΔ.le)
  have hEmpty : IsEmpty (HalfEdge d) := ⟨fun x ↦ by
    have hlt := x.2.isLt
    have h0 := hd x.1
    omega⟩
  have hcard : #(pairingFinset (HalfEdge d)) = 1 := by
    have h0 : Fintype.card (HalfEdge d) = 2 * 0 := by
      rw [card_halfEdge]; simp [hd]
    simpa using card_pairingFinset (α := HalfEdge d) h0
  have hcls : pairingClass d 0 0 0 = pairingFinset (HalfEdge d) := by
    ext σ
    simp only [mem_pairingClass_zero_iff, mem_pairingFinset]
    refine ⟨fun h ↦ h.isPairing, fun h ↦ ?_⟩
    rw [isSimplePairing_iff]
    exact ⟨h, fun x ↦ hEmpty.elim x, fun x ↦ hEmpty.elim x⟩
  rw [configPairingMeasure_real_isSimplePairing, hcls, hcard]
  norm_num

/-! ### Section 2: Elementary Analytical and Series Helpers -/

/-- Elementary factorial lower bound `(k : ℝ) ^ k ≤ 3 ^ k * (k ! : ℝ)` for all `k : ℕ`. -/
lemma pow_le_three_pow_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ (3 : ℝ) ^ k * (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hpow : ((n + 1 : ℝ) / n) ^ n ≤ 3 := by
        have h1 : (n + 1 : ℝ) / n = 1 + 1 / (n : ℝ) := by field_simp
        rw [h1]
        have h2 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp (n * (1 / (n : ℝ))) := by
          calc (1 + 1 / (n : ℝ)) ^ n
              ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) n
            _ = Real.exp (n * (1 / (n : ℝ))) := by rw [← Real.exp_natCast_mul]
        have h3 : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
        rw [h3] at h2
        exact h2.trans (Real.exp_one_lt_d9.le.trans (by norm_num))
      have hstep : ((n + 1 : ℝ)) ^ n ≤ 3 * (n : ℝ) ^ n := by
        rw [div_pow] at hpow
        have hnpos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (by linarith) n
        exact (div_le_iff₀ hnpos).mp hpow
      calc ((n + 1 : ℕ) : ℝ) ^ (n + 1)
          = ((n + 1 : ℝ)) ^ n * (n + 1 : ℝ) := by push_cast; ring
        _ ≤ (3 * (n : ℝ) ^ n) * (n + 1 : ℝ) := by gcongr
        _ ≤ (3 * ((3 : ℝ) ^ n * (n ! : ℝ))) * (n + 1 : ℝ) := by gcongr
        _ = (3 : ℝ) ^ (n + 1) * (((n + 1)! : ℕ) : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring

/-- First-moment exponential series bound:
`∑ k ∈ range K, k * x ^ k / k! ≤ x * Real.exp x` for `0 ≤ x`. -/
lemma sum_mul_pow_div_factorial_le {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    ∑ k ∈ Finset.range K, (k : ℝ) * x ^ k / (k ! : ℝ) ≤ x * Real.exp x := by
  cases K with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    have hrew : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) * x ^ (j + 1) / ((j + 1)! : ℝ) =
        x * (x ^ j / (j ! : ℝ)) := fun j ↦ by
      rw [Nat.factorial_succ, pow_succ]
      have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hf : (j ! : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    simp_rw [hrew, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx m) hx

/-- Second-moment exponential series bound:
`∑ k ∈ range K, k ^ 2 * x ^ k / k! ≤ (x ^ 2 + x) * Real.exp x` for `0 ≤ x`. -/
lemma sum_sq_mul_pow_div_factorial_le {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    ∑ k ∈ Finset.range K, (k : ℝ) ^ 2 * x ^ k / (k ! : ℝ) ≤
      (x ^ 2 + x) * Real.exp x := by
  cases K with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_div, add_zero]
    have hrew : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * x ^ (j + 1) / ((j + 1)! : ℝ) =
        x * ((j : ℝ) * x ^ j / (j ! : ℝ)) + x * (x ^ j / (j ! : ℝ)) := fun j ↦ by
      rw [Nat.factorial_succ, pow_succ]
      have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hf : (j ! : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := sum_mul_pow_div_factorial_le hx m
    have h2 := Real.sum_le_exp_of_nonneg hx m
    nlinarith

/-- Tail bound for the exponential series: for `0 ≤ x`, `1 ≤ K`, and `4 * x ≤ K`,
`Real.exp x - ∑ k ∈ Finset.range K, x ^ k / k! ≤ 2 * (3 * x / K) ^ K`. -/
lemma exp_sub_sum_range_le {x : ℝ} {K : ℕ} (hx : 0 ≤ x) (hK : 1 ≤ K)
    (h4x : 4 * x ≤ K) :
    Real.exp x - ∑ k ∈ Finset.range K, x ^ k / (k ! : ℝ) ≤ 2 * (3 * x / K) ^ K := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hratio : x / (K : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hKpos]; linarith
  have htail : Real.exp x - ∑ k ∈ Finset.range K, x ^ k / (k ! : ℝ) =
      ∑' j : ℕ, x ^ (K + j) / ((K + j)! : ℝ) := by
    have hsum : HasSum (fun k : ℕ ↦ x ^ k / (k ! : ℝ)) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp x
    have hshift := (hasSum_nat_add_iff' K).mpr hsum
    have hcomm : (fun j : ℕ ↦ x ^ (j + K) / ((j + K)! : ℝ)) =
        (fun j : ℕ ↦ x ^ (K + j) / ((K + j)! : ℝ)) := by
      funext j; rw [Nat.add_comm]
    rw [hcomm] at hshift
    exact hshift.tsum_eq.symm
  rw [htail]
  have hterm : ∀ j : ℕ, x ^ (K + j) / ((K + j)! : ℝ) ≤
      (x ^ K / (K ! : ℝ)) * (1 / 4 : ℝ) ^ j := fun j ↦ by
    have hfac : (K ! : ℝ) * (K : ℝ) ^ j ≤ ((K + j)! : ℝ) := by
      induction j with
      | zero => simp
      | succ m ihm =>
        have hstep : ((K + (m + 1))! : ℝ) = ((K + m + 1 : ℕ) : ℝ) * ((K + m)! : ℝ) := by
          rw [show K + (m + 1) = (K + m) + 1 by omega, Nat.factorial_succ]; push_cast; ring
        rw [hstep, pow_succ]
        have hle : (K : ℝ) ≤ (K + m + 1 : ℕ) := by exact_mod_cast (by omega : K ≤ K + m + 1)
        calc (K ! : ℝ) * ((K : ℝ) ^ m * K)
            = (K : ℝ) * ((K ! : ℝ) * (K : ℝ) ^ m) := by ring
          _ ≤ ((K + m + 1 : ℕ) : ℝ) * ((K + m)! : ℝ) :=
            mul_le_mul hle ihm (by positivity) (by positivity)
    calc x ^ (K + j) / ((K + j)! : ℝ)
        = (x ^ K * x ^ j) / ((K + j)! : ℝ) := by rw [pow_add]
      _ ≤ (x ^ K * x ^ j) / ((K ! : ℝ) * (K : ℝ) ^ j) := by gcongr
      _ = (x ^ K / (K ! : ℝ)) * (x / (K : ℝ)) ^ j := by rw [div_pow]; ring
      _ ≤ (x ^ K / (K ! : ℝ)) * (1 / 4 : ℝ) ^ j := by gcongr
  have hgeom : Summable (fun j : ℕ ↦ (x ^ K / (K ! : ℝ)) * (1 / 4 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  have hsumm : Summable (fun j : ℕ ↦ x ^ (K + j) / ((K + j)! : ℝ)) :=
    Summable.of_nonneg_of_le (fun j ↦ by positivity) hterm hgeom
  have htsum_le : ∑' j : ℕ, x ^ (K + j) / ((K + j)! : ℝ) ≤
      (x ^ K / (K ! : ℝ)) * (4 / 3 : ℝ) := by
    calc ∑' j : ℕ, x ^ (K + j) / ((K + j)! : ℝ)
        ≤ ∑' j : ℕ, (x ^ K / (K ! : ℝ)) * (1 / 4 : ℝ) ^ j := hsumm.tsum_le_tsum hterm hgeom
      _ = (x ^ K / (K ! : ℝ)) * ∑' j : ℕ, (1 / 4 : ℝ) ^ j := tsum_mul_left
      _ = (x ^ K / (K ! : ℝ)) * (4 / 3 : ℝ) := by
        rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
  have hfacK : x ^ K / (K ! : ℝ) ≤ (3 * x / K) ^ K := by
    have h3 := pow_le_three_pow_mul_factorial K
    rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_nonneg hx K]
  have hnonneg : (0 : ℝ) ≤ (3 * x / K) ^ K := by positivity
  linarith [mul_le_mul_of_nonneg_right hfacK (show (0 : ℝ) ≤ 4 / 3 by norm_num)]

/-- Elementary bound `(1 - x)⁻¹ ≤ Real.exp (2 * x)` for `0 ≤ x ≤ 1 / 2`. -/
lemma inv_one_sub_le_exp_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [inv_le_iff_one_le_mul₀' hpos]
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  nlinarith

/-- Elementary bound `Real.exp x ≤ 1 + 2 * x` for `0 ≤ x ≤ 1 / 2`. -/
lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h := Real.exp_bound' (x := x) (n := 2) hx0 (by linarith) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at h
  nlinarith

/-- Elementary bound `|Real.exp x - 1| ≤ 2 * |x|` for `|x| ≤ 1 / 2`. -/
lemma abs_exp_sub_one_le_two_mul {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  rw [abs_le] at hx ⊢
  constructor
  · have h := Real.add_one_le_exp x
    have h2 : -|x| ≤ x := neg_abs_le x
    linarith [abs_nonneg x]
  · by_cases h0 : 0 ≤ x
    · rw [abs_of_nonneg h0]
      linarith [exp_le_one_add_two_mul h0 hx.2]
    · push Not at h0
      have : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr h0.le
      linarith [abs_nonneg x]

/-- Elementary bound `-(2 * x) ≤ Real.log (1 - x)` for `0 ≤ x ≤ 1 / 2`. -/
lemma neg_two_mul_le_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -(2 * x) ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [Real.le_log_iff_exp_le hpos, Real.exp_neg]
  have h := inv_one_sub_le_exp_two_mul hx0 hx
  exact (inv_le_comm₀ hpos (Real.exp_pos _)).mp h

/-- Elementary bound `Real.exp y ≤ 1 + 2 * y` for `0 ≤ y ≤ 1`. -/
private lemma exp_le_one_add_two_mul_of_le_one {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1) :
    Real.exp y ≤ 1 + 2 * y := by
  have h := Real.exp_bound' (x := y) (n := 3) hy0 hy (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at h
  have h3 : (3 ! : ℝ) = 6 := by norm_num
  rw [h3] at h
  nlinarith [sq_nonneg y]

/-- Elementary bound `Real.exp x ≤ 1 + 4 * x` for `0 ≤ x ≤ 2`. -/
lemma exp_le_one_add_four_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2) :
    Real.exp x ≤ 1 + 4 * x := by
  have hy := exp_le_one_add_two_mul_of_le_one (y := x / 2) (by linarith) (by linarith)
  have hsq : Real.exp x = (Real.exp (x / 2)) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [hsq]
  have h1 : (Real.exp (x / 2)) ^ 2 ≤ (1 + 2 * (x / 2)) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hy 2
  nlinarith

/-- Elementary bound `(1 / 2 : ℝ) ^ (Nat.log 2 n + 1) ≤ 1 / (n : ℝ)` for `1 ≤ n`. -/
lemma half_pow_log2_succ_le {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ^ (Nat.log 2 n + 1) ≤ 1 / (n : ℝ) := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hleR : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt.le
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) hleR

/-- Elementary bound `50 * (Nat.log 2 n + 1) ^ 2 ≤ n` for all `n ≥ 10000`. -/
lemma fifty_mul_log2_succ_sq_le {n : ℕ} (hn : 10000 ≤ n) :
    50 * (Nat.log 2 n + 1) ^ 2 ≤ n := by
  have hpow : ∀ k : ℕ, 14 ≤ k → 50 * (k + 1) ^ 2 ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 14
      · have hm14 : m + 1 = 14 := by omega
        rw [hm14]; norm_num
      · have ih' := ih (by omega)
        have h1 : 50 * (m + 1 + 1) ^ 2 ≤ 2 * (50 * (m + 1) ^ 2) := by nlinarith
        calc 50 * (m + 1 + 1) ^ 2 ≤ 2 * (50 * (m + 1) ^ 2) := h1
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih'
          _ = 2 ^ (m + 1) := by rw [pow_succ']
  by_cases hlog : 14 ≤ Nat.log 2 n
  · exact (hpow (Nat.log 2 n) hlog).trans (Nat.pow_log_le_self 2 (by omega))
  · have : Nat.log 2 n ≤ 13 := by omega
    nlinarith

/-- Auxiliary arithmetic bounds on `K₁ = 6 * Δ + Nat.log 2 L + 1` and
`K₂ = 6 * Δ ^ 2 + Nat.log 2 L + 1` when `1 ≤ Δ` and `10000 * Δ ^ 4 ≤ L`. -/
lemma cutoff_bounds {Δ L : ℕ} (hΔ : 1 ≤ Δ) (hL : 10000 * Δ ^ 4 ≤ L) :
    Δ ≤ Δ ^ 2 ∧ Δ ^ 2 ≤ Δ ^ 3 ∧ Δ ^ 3 ≤ Δ ^ 4 ∧
    10000 ≤ L ∧
    50 * (Nat.log 2 L + 1) ^ 2 ≤ L ∧
    20 * (6 * Δ + Nat.log 2 L + 1) ≤ L ∧
    20 * (6 * Δ ^ 2 + Nat.log 2 L + 1) ≤ L ∧
    20 * ((6 * Δ ^ 2 + Nat.log 2 L + 1 + 2) * Δ) ≤ L ∧
    700 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2 ≤ (L : ℝ) := by
  have hΔ2 : Δ ≤ Δ ^ 2 := by nlinarith
  have hΔ3 : Δ ^ 2 ≤ Δ ^ 3 := by nlinarith
  have hΔ4 : Δ ^ 3 ≤ Δ ^ 4 := by nlinarith
  have hΔ4ge1 : 1 ≤ Δ ^ 4 := by nlinarith
  have hL10000 : 10000 ≤ L := by omega
  have hlog2sq : 50 * (Nat.log 2 L + 1) ^ 2 ≤ L := fifty_mul_log2_succ_sq_le hL10000
  have h50log : 50 * (Nat.log 2 L + 1) ≤ L := by nlinarith
  have hlogΔR : 700 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2 ≤ (L : ℝ) := by
    have hlogR : 50 * ((Nat.log 2 L + 1 : ℕ) : ℝ) ^ 2 ≤ L := by exact_mod_cast hlog2sq
    have hLR : 10000 * (Δ : ℝ) ^ 4 ≤ L := by exact_mod_cast hL
    have hsq : (700 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2) ^ 2 ≤ (L : ℝ) ^ 2 := by
      have h5 : (700 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2) ^ 2 ≤
          (50 * ((Nat.log 2 L + 1 : ℕ) : ℝ) ^ 2) * (10000 * (Δ : ℝ) ^ 4) := by
        nlinarith [sq_nonneg (((Nat.log 2 L + 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2)]
      calc (700 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2) ^ 2
          ≤ (50 * ((Nat.log 2 L + 1 : ℕ) : ℝ) ^ 2) * (10000 * (Δ : ℝ) ^ 4) := h5
        _ ≤ (L : ℝ) * (L : ℝ) := by gcongr
        _ = (L : ℝ) ^ 2 := by ring
    nlinarith [sq_nonneg (700 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * (Δ : ℝ) ^ 2 - (L : ℝ))]
  have h20K1 : 20 * (6 * Δ + Nat.log 2 L + 1) ≤ L := by omega
  have h20K2 : 20 * (6 * Δ ^ 2 + Nat.log 2 L + 1) ≤ L := by omega
  have h20K2Δ : 20 * ((6 * Δ ^ 2 + Nat.log 2 L + 1 + 2) * Δ) ≤ L := by
    have hlogΔN : 700 * ((Nat.log 2 L + 1) * Δ) ≤ L := by
      have h1 : (700 : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ) * (Δ : ℝ) ≤ (L : ℝ) := by
        have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
        have : (0 : ℝ) ≤ ((Nat.log 2 L + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      have hcast : ((700 * ((Nat.log 2 L + 1) * Δ) : ℕ) : ℝ) =
          (700 : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ) * (Δ : ℝ) := by push_cast; ring
      exact_mod_cast (hcast.le.trans h1)
    have h2 : (6 * Δ ^ 2 + Nat.log 2 L + 1 + 2) * Δ =
        6 * Δ ^ 3 + (Nat.log 2 L + 1) * Δ + 2 * Δ := by ring
    omega
  exact ⟨hΔ2, hΔ3, hΔ4, hL10000, hlog2sq, h20K1, h20K2, h20K2Δ, hlogΔR⟩

/-- Upper recurrence bound: if `a 0 = 1`, `0 ≤ μ`, `0 ≤ ε₁`, and for all `1 ≤ k ≤ K`
we have `a k ≤ (μ / k) * Real.exp (ε₀ + ε₁ * k) * a (k - 1)`, then
`a k ≤ (μ ^ k / k!) * Real.exp (ε₀ * k + ε₁ * k ^ 2)` for all `k ≤ K`. -/
lemma seq_le_of_step_exp {a : ℕ → ℝ} {μ ε₀ ε₁ : ℝ} {K : ℕ}
    (h0 : a 0 = 1) (hμ : 0 ≤ μ) (hε₁ : 0 ≤ ε₁)
    (hstep : ∀ k, 1 ≤ k → k ≤ K →
      a k ≤ (μ / (k : ℝ)) * Real.exp (ε₀ + ε₁ * k) * a (k - 1)) :
    ∀ k, k ≤ K → a k ≤ (μ ^ k / (k ! : ℝ)) * Real.exp (ε₀ * k + ε₁ * (k : ℝ) ^ 2) := by
  intro k hk
  induction k with
  | zero => simp [h0]
  | succ n ih =>
    have hnK : n ≤ K := by omega
    have h1 := hstep (n + 1) (by omega) hk
    simp only [Nat.add_sub_cancel] at h1
    have hih := ih hnK
    have hfac : ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) = ((n + 1)! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hexp_le : (ε₀ + ε₁ * ((n + 1 : ℕ) : ℝ)) + (ε₀ * n + ε₁ * (n : ℝ) ^ 2) ≤
        ε₀ * ((n + 1 : ℕ) : ℝ) + ε₁ * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    calc a (n + 1)
        ≤ (μ / ((n + 1 : ℕ) : ℝ)) * Real.exp (ε₀ + ε₁ * ((n + 1 : ℕ) : ℝ)) * a n := h1
      _ ≤ (μ / ((n + 1 : ℕ) : ℝ)) * Real.exp (ε₀ + ε₁ * ((n + 1 : ℕ) : ℝ)) *
            ((μ ^ n / (n ! : ℝ)) * Real.exp (ε₀ * n + ε₁ * (n : ℝ) ^ 2)) := by gcongr
      _ = (μ ^ (n + 1) / ((n + 1)! : ℝ)) *
            (Real.exp (ε₀ + ε₁ * ((n + 1 : ℕ) : ℝ)) * Real.exp (ε₀ * n + ε₁ * (n : ℝ) ^ 2)) := by
          rw [pow_succ, ← hfac]; ring
      _ = (μ ^ (n + 1) / ((n + 1)! : ℝ)) *
            Real.exp ((ε₀ + ε₁ * ((n + 1 : ℕ) : ℝ)) + (ε₀ * n + ε₁ * (n : ℝ) ^ 2)) := by
          rw [← Real.exp_add]
      _ ≤ (μ ^ (n + 1) / ((n + 1)! : ℝ)) *
            Real.exp (ε₀ * ((n + 1 : ℕ) : ℝ) + ε₁ * ((n + 1 : ℕ) : ℝ) ^ 2) := by gcongr

/-- Lower-deficit induction: if `a 0 = 1`, `0 ≤ μ' ≤ μp`, `0 ≤ α₀, α₁, α₂`, and for all
`1 ≤ k ≤ K` we have
`(μ' / k) * a (k - 1) - a k ≤ (α₀ + α₁ * k + α₂ * k ^ 2) * (μp ^ (k - 1) / k!)`, then
`μ' ^ k / k! - a k ≤ (α₀ * k + α₁ * k ^ 2 + α₂ * k ^ 3) * (μp ^ (k - 1) / k!)` for all
`1 ≤ k ≤ K`. -/
lemma deficit_le_of_step {a : ℕ → ℝ} {μ' μp α₀ α₁ α₂ : ℝ} {K : ℕ}
    (h0 : a 0 = 1) (hμ' : 0 ≤ μ') (hμle : μ' ≤ μp)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hstep : ∀ k, 1 ≤ k → k ≤ K →
      (μ' / (k : ℝ)) * a (k - 1) - a k ≤
        (α₀ + α₁ * k + α₂ * (k : ℝ) ^ 2) * (μp ^ (k - 1) / (k ! : ℝ))) :
    ∀ k, 1 ≤ k → k ≤ K →
      μ' ^ k / (k ! : ℝ) - a k ≤
        (α₀ * k + α₁ * (k : ℝ) ^ 2 + α₂ * (k : ℝ) ^ 3) * (μp ^ (k - 1) / (k ! : ℝ)) := by
  intro k hk1 hkK
  induction k with
  | zero => omega
  | succ n ih =>
    have hst := hstep (n + 1) (by omega) hkK
    simp only [Nat.add_sub_cancel] at hst
    cases n with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, div_one, pow_one, Nat.factorial_one, pow_zero,
        mul_one, one_pow, Nat.sub_self, h0] at hst ⊢
      linarith
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hih := ih hm1 (by omega)
      set k1 : ℝ := ((m + 1 : ℕ) : ℝ)
      set k2 : ℝ := ((m + 1 + 1 : ℕ) : ℝ)
      set P1 : ℝ := α₀ * k1 + α₁ * k1 ^ 2 + α₂ * k1 ^ 3
      set P2 : ℝ := α₀ * k2 + α₁ * k2 ^ 2 + α₂ * k2 ^ 3
      set f1 : ℝ := ((m + 1)! : ℝ)
      set f2 : ℝ := ((m + 1 + 1)! : ℝ)
      have hfac : k2 * f1 = f2 := by
        simp only [k2, f1, f2, Nat.factorial_succ]; push_cast; ring
      have hμ_nonneg : 0 ≤ μp := hμ'.trans hμle
      have h1 : μ' ^ (m + 1 + 1) / f2 - a (m + 1 + 1) =
          (μ' / k2) * (μ' ^ (m + 1) / f1 - a (m + 1)) +
          ((μ' / k2) * a (m + 1) - a (m + 1 + 1)) := by
        rw [pow_succ, ← hfac]; ring
      rw [h1]
      have hterm1 : (μ' / k2) * (μ' ^ (m + 1) / f1 - a (m + 1)) ≤ P1 * (μp ^ (m + 1) / f2) := by
        have hmul := mul_le_mul_of_nonneg_left hih (show 0 ≤ μ' / k2 by positivity)
        have hP1 : 0 ≤ P1 := by positivity
        calc (μ' / k2) * (μ' ^ (m + 1) / f1 - a (m + 1))
            ≤ (μ' / k2) * (P1 * (μp ^ m / f1)) := hmul
          _ = P1 * ((μ' * μp ^ m) / f2) := by rw [← hfac]; ring
          _ ≤ P1 * ((μp * μp ^ m) / f2) := by gcongr
          _ = P1 * (μp ^ (m + 1) / f2) := by rw [← pow_succ']
      have hpoly : P1 + (α₀ + α₁ * k2 + α₂ * k2 ^ 2) ≤ P2 := by
        simp only [P1, P2, k1, k2]
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        push_cast; nlinarith [sq_nonneg ((m : ℝ) + 1)]
      have hfac_nn : 0 ≤ μp ^ (m + 1) / f2 := by positivity
      calc (μ' / k2) * (μ' ^ (m + 1) / f1 - a (m + 1)) +
            ((μ' / k2) * a (m + 1) - a (m + 1 + 1))
          ≤ P1 * (μp ^ (m + 1) / f2) + (α₀ + α₁ * k2 + α₂ * k2 ^ 2) * (μp ^ (m + 1) / f2) :=
            add_le_add hterm1 hst
        _ = (P1 + (α₀ + α₁ * k2 + α₂ * k2 ^ 2)) * (μp ^ (m + 1) / f2) := by ring
        _ ≤ P2 * (μp ^ (m + 1) / f2) := mul_le_mul_of_nonneg_right hpoly hfac_nn

/-- Summing the deficit bound over `j ∈ Finset.range K`:
`∑ j ∈ range K, (α₀ * (j + 1) + α₁ * (j + 1)^2 + α₂ * (j + 1)^3) * μ ^ j / (j + 1)! ≤`
`(α₀ + α₁ * (μ + 1) + α₂ * (μ ^ 2 + 3 * μ + 1)) * Real.exp μ`. -/
lemma sum_deficit_bound_le {μ α₀ α₁ α₂ : ℝ} (hμ : 0 ≤ μ)
    (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (K : ℕ) :
    ∑ j ∈ Finset.range K,
      (α₀ * ((j + 1 : ℕ) : ℝ) + α₁ * ((j + 1 : ℕ) : ℝ) ^ 2 + α₂ * ((j + 1 : ℕ) : ℝ) ^ 3) *
        (μ ^ j / ((j + 1)! : ℝ)) ≤
      (α₀ + α₁ * (μ + 1) + α₂ * (μ ^ 2 + 3 * μ + 1)) * Real.exp μ := by
  have hrew : ∀ j : ℕ,
      (α₀ * ((j + 1 : ℕ) : ℝ) + α₁ * ((j + 1 : ℕ) : ℝ) ^ 2 + α₂ * ((j + 1 : ℕ) : ℝ) ^ 3) *
        (μ ^ j / ((j + 1)! : ℝ)) =
      (α₀ + α₁ + α₂) * (μ ^ j / (j ! : ℝ)) +
        (α₁ + 2 * α₂) * ((j : ℝ) * μ ^ j / (j ! : ℝ)) +
        α₂ * ((j : ℝ) ^ 2 * μ ^ j / (j ! : ℝ)) := fun j ↦ by
    rw [Nat.factorial_succ]
    have hj : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : (j ! : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h0 := Real.sum_le_exp_of_nonneg hμ K
  have h1 := sum_mul_pow_div_factorial_le hμ K
  have h2 := sum_sq_mul_pow_div_factorial_le hμ K
  have he : 0 ≤ Real.exp μ := (Real.exp_pos μ).le
  nlinarith

/-- Helper: `(degFactorialTwo d : ℝ) = 2 * (∑ v, d v : ℕ) * configLambda d` when `∑ v, d v ≠ 0`. -/
lemma degFactorialTwo_eq_two_mul_sum_mul_configLambda {d : V → ℕ}
    (hL : ∑ v : V, d v ≠ 0) :
    (degFactorialTwo d : ℝ) = 2 * ((∑ v : V, d v : ℕ) : ℝ) * configLambda d := by
  have hLpos : ((∑ v : V, d v : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  rw [configLambda_def]
  field_simp

/-! ### Section 3: Partitioning, Tails, and Unconditional Exponential Lower Bound -/

section ExpLowerBound

variable [DecidableEq V]

/-- Partition of the low-defect pairings
`{σ ∈ pairingFinset | loopCount σ < K₁ ∧ multiPairCount σ < K₂}` into `pairingClass d l p t`. -/
lemma card_filter_lt_eq_sum_pairingClass (d : V → ℕ) (K₁ K₂ : ℕ) :
    #((pairingFinset (HalfEdge d)).filter fun σ ↦
        loopCount σ < K₁ ∧ multiPairCount σ < K₂) =
      ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂,
        ∑ t ∈ Finset.range (p * Finset.univ.sup d + 1), #(pairingClass d l p t) := by
  set P := pairingFinset (HalfEdge d)
  set F := P.filter fun σ ↦ loopCount σ < K₁ ∧ multiPairCount σ < K₂
  have h1 : #F = ∑ l ∈ Finset.range K₁, #(F.filter fun σ ↦ loopCount σ = l) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext σ
      simp only [F, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨loopCount σ, h.2.1, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
    · intro l₁ _ l₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h₁ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
  rw [h1]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' : l < K₁ := Finset.mem_range.mp hl
  have h2 : #(F.filter fun σ ↦ loopCount σ = l) =
      ∑ p ∈ Finset.range K₂,
        #((F.filter fun σ ↦ loopCount σ = l).filter fun σ ↦ multiPairCount σ = p) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext σ
      simp only [F, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨multiPairCount σ, h.1.2.2, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h₁ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
  rw [h2]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' : p < K₂ := Finset.mem_range.mp hp
  set Flp := (F.filter fun σ ↦ loopCount σ = l).filter fun σ ↦ multiPairCount σ = p
  rw [← Finset.card_biUnion]
  · congr 1; ext σ
    simp only [Flp, F, P, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      mem_pairingClass, mem_pairingFinset]
    constructor
    · rintro ⟨⟨⟨hσ, _, _⟩, hlc⟩, hpc⟩
      refine ⟨excessMultiCount σ, ?_, hσ, hlc, hpc, rfl⟩
      have hle := excessMultiCount_le_multiPairCount_mul_sup hσ
      rw [hpc] at hle
      omega
    · rintro ⟨t, _, hσ, hlc, hpc, _⟩
      exact ⟨⟨⟨hσ, hlc ▸ hl', hpc ▸ hp'⟩, hlc⟩, hpc⟩
  · intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro σ h₁ h₂
    simp only [mem_pairingClass] at h₁ h₂
    exact hne (h₁.2.2.2.symm.trans h₂.2.2.2)

/-- Complement inclusion: every pairing either satisfies `loopCount σ < K₁ ∧ multiPairCount σ < K₂`,
or has `K₁ ≤ loopCount σ`, or has `K₂ ≤ multiPairCount σ`. -/
lemma card_pairingFinset_le_low_add_tails (d : V → ℕ) (K₁ K₂ : ℕ) :
    #(pairingFinset (HalfEdge d)) ≤
      #((pairingFinset (HalfEdge d)).filter fun σ ↦
          loopCount σ < K₁ ∧ multiPairCount σ < K₂) +
      #((pairingFinset (HalfEdge d)).filter fun σ ↦ K₁ ≤ loopCount σ) +
      #((pairingFinset (HalfEdge d)).filter fun σ ↦ K₂ ≤ multiPairCount σ) := by
  set P := pairingFinset (HalfEdge d)
  set A := P.filter fun σ ↦ loopCount σ < K₁ ∧ multiPairCount σ < K₂
  set B := P.filter fun σ ↦ K₁ ≤ loopCount σ
  set C := P.filter fun σ ↦ K₂ ≤ multiPairCount σ
  have hsub : P ⊆ A ∪ B ∪ C := by
    intro σ hσ
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : loopCount σ < K₁
    · by_cases h2 : multiPairCount σ < K₂
      · exact Or.inl (Or.inl ⟨hσ, h1, h2⟩)
      · exact Or.inr ⟨hσ, by omega⟩
    · exact Or.inl (Or.inr ⟨hσ, by omega⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

/-- Helper: if `2 * m ≤ L`, then `(L : ℝ) / 2 ≤ ((L - m : ℕ) : ℝ)`. -/
private lemma half_le_nat_sub_of_two_mul_le {L m : ℕ} (h : 2 * m ≤ L) :
    (L : ℝ) / 2 ≤ ((L - m : ℕ) : ℝ) := by
  rw [Nat.cast_sub (by omega)]
  have hR : (2 : ℝ) * (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast h
  linarith

/-- Helper: inductive Poisson-term upper bound `a n ≤ a 0 * (c ^ n / n!)` from step ratio
`a (k + 1) ≤ (c / (k + 1)) * a k`. -/
private lemma seq_le_mul_pow_div_factorial {a : ℕ → ℝ} {c : ℝ} {K : ℕ} (hc : 0 ≤ c)
    (hstep : ∀ k, k < K → a (k + 1) ≤ (c / ((k + 1 : ℕ) : ℝ)) * a k) :
    ∀ n, n ≤ K → a n ≤ a 0 * (c ^ n / (n ! : ℝ)) := by
  intro n hn
  induction n with
  | zero => simp
  | succ k ih =>
    have hfac : ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) = ((k + 1)! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    calc a (k + 1)
        ≤ (c / ((k + 1 : ℕ) : ℝ)) * a k := hstep k (by omega)
      _ ≤ (c / ((k + 1 : ℕ) : ℝ)) * (a 0 * (c ^ k / (k ! : ℝ))) := by
          gcongr; exact ih (by omega)
      _ = a 0 * (c ^ (k + 1) / ((k + 1)! : ℝ)) := by rw [pow_succ, ← hfac]; ring

/-- Tail bound from `card_pairingFinset_filter_loopCount_ge_mul_le`:
if `Even L`, `4 * K ≤ L`, `1 ≤ K`, then
`#({loopCount ≥ K}) ≤ #P * (6 * configLambda d / K) ^ K`. -/
lemma card_loopCount_ge_le (d : V → ℕ) {K : ℕ}
    (heven : Even (∑ v : V, d v)) (hK1 : 1 ≤ K) (h4K : 4 * K ≤ ∑ v : V, d v) :
    (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K ≤ loopCount σ) : ℝ) ≤
      (#(pairingFinset (HalfEdge d)) : ℝ) * (6 * configLambda d / (K : ℝ)) ^ K := by
  set L := ∑ v : V, d v
  set L₂ := degFactorialTwo d
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hraw : (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K ≤ loopCount σ) : ℝ) *
      ((2 : ℝ) ^ K * (K ! : ℝ) * ((L - 2 * K : ℕ) : ℝ) ^ K) ≤
      (#(pairingFinset (HalfEdge d)) : ℝ) * (L₂ : ℝ) ^ K := by
    exact_mod_cast card_pairingFinset_filter_loopCount_ge_mul_le (d := d) heven (by omega)
  have hLsub : (L : ℝ) / 2 ≤ ((L - 2 * K : ℕ) : ℝ) :=
    half_le_nat_sub_of_two_mul_le (by omega)
  have hfac := pow_le_three_pow_mul_factorial K
  have hlam : (L₂ : ℝ) = 2 * (L : ℝ) * configLambda d :=
    degFactorialTwo_eq_two_mul_sum_mul_configLambda (by omega)
  have hden_ge : ((K : ℝ) / 3) ^ K * (L : ℝ) ^ K ≤
      (2 : ℝ) ^ K * (K ! : ℝ) * ((L - 2 * K : ℕ) : ℝ) ^ K := by
    have h1 : (2 : ℝ) ^ K * ((L : ℝ) / 2) ^ K = (L : ℝ) ^ K := by rw [← mul_pow]; ring_nf
    calc ((K : ℝ) / 3) ^ K * (L : ℝ) ^ K
        = ((K : ℝ) ^ K / (3 : ℝ) ^ K) * (L : ℝ) ^ K := by rw [div_pow]
      _ ≤ (K ! : ℝ) * (L : ℝ) ^ K := by
          gcongr; rw [div_le_iff₀ (by positivity)]; linarith
      _ = (2 : ℝ) ^ K * (K ! : ℝ) * ((L : ℝ) / 2) ^ K := by rw [← h1]; ring
      _ ≤ (2 : ℝ) ^ K * (K ! : ℝ) * ((L - 2 * K : ℕ) : ℝ) ^ K := by gcongr
  have hnum_eq : (L₂ : ℝ) ^ K = ((6 * configLambda d / (K : ℝ)) ^ K) *
      (((K : ℝ) / 3) ^ K * (L : ℝ) ^ K) := by
    rw [hlam, ← mul_pow, ← mul_pow]; congr 1; field_simp; ring
  have hden_ge_pos : (0 : ℝ) < ((K : ℝ) / 3) ^ K * (L : ℝ) ^ K := by positivity
  have hstep : (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K ≤ loopCount σ) : ℝ) *
      (((K : ℝ) / 3) ^ K * (L : ℝ) ^ K) ≤
      (#(pairingFinset (HalfEdge d)) : ℝ) *
        (((6 * configLambda d / (K : ℝ)) ^ K) * (((K : ℝ) / 3) ^ K * (L : ℝ) ^ K)) :=
    (mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg _)).trans (hraw.trans_eq (by rw [hnum_eq]))
  nlinarith

/-- Tail bound from `card_pairingFinset_filter_multiPairCount_ge_mul_le`:
if `Even L`, `8 * K ≤ L`, `1 ≤ K`, then
`#({multiPairCount ≥ K}) ≤ #P * (12 * (configLambda d) ^ 2 / K) ^ K`. -/
lemma card_multiPairCount_ge_le (d : V → ℕ) {K : ℕ}
    (heven : Even (∑ v : V, d v)) (hK1 : 1 ≤ K) (h8K : 8 * K ≤ ∑ v : V, d v) :
    (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K ≤ multiPairCount σ) : ℝ) ≤
      (#(pairingFinset (HalfEdge d)) : ℝ) * (12 * (configLambda d) ^ 2 / (K : ℝ)) ^ K := by
  set L := ∑ v : V, d v
  set L₂ := degFactorialTwo d
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hraw : (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K ≤ multiPairCount σ) : ℝ) *
      ((4 : ℝ) ^ K * (K ! : ℝ) * ((L - 4 * K : ℕ) : ℝ) ^ (2 * K)) ≤
      (#(pairingFinset (HalfEdge d)) : ℝ) * (L₂ : ℝ) ^ (2 * K) := by
    exact_mod_cast card_pairingFinset_filter_multiPairCount_ge_mul_le (d := d) heven (by omega)
  have hLsub : (L : ℝ) / 2 ≤ ((L - 4 * K : ℕ) : ℝ) :=
    half_le_nat_sub_of_two_mul_le (by omega)
  have hfac := pow_le_three_pow_mul_factorial K
  have hlam : (L₂ : ℝ) = 2 * (L : ℝ) * configLambda d :=
    degFactorialTwo_eq_two_mul_sum_mul_configLambda (by omega)
  have hden_ge : ((K : ℝ) / 3) ^ K * (L : ℝ) ^ (2 * K) ≤
      (4 : ℝ) ^ K * (K ! : ℝ) * ((L - 4 * K : ℕ) : ℝ) ^ (2 * K) := by
    have h1 : (4 : ℝ) ^ K * ((L : ℝ) / 2) ^ (2 * K) = (L : ℝ) ^ (2 * K) := by
      rw [pow_mul, pow_mul, ← mul_pow]; congr 1; ring
    calc ((K : ℝ) / 3) ^ K * (L : ℝ) ^ (2 * K)
        = ((K : ℝ) ^ K / (3 : ℝ) ^ K) * (L : ℝ) ^ (2 * K) := by rw [div_pow]
      _ ≤ (K ! : ℝ) * (L : ℝ) ^ (2 * K) := by
          gcongr; rw [div_le_iff₀ (by positivity)]; linarith
      _ = (4 : ℝ) ^ K * (K ! : ℝ) * ((L : ℝ) / 2) ^ (2 * K) := by rw [← h1]; ring
      _ ≤ (4 : ℝ) ^ K * (K ! : ℝ) * ((L - 4 * K : ℕ) : ℝ) ^ (2 * K) := by gcongr
  have hnum_eq : (L₂ : ℝ) ^ (2 * K) = ((12 * (configLambda d) ^ 2 / (K : ℝ)) ^ K) *
      (((K : ℝ) / 3) ^ K * (L : ℝ) ^ (2 * K)) := by
    rw [hlam, pow_mul (L : ℝ) 2 K, pow_mul (2 * (L : ℝ) * configLambda d) 2 K,
      ← mul_pow, ← mul_pow]
    congr 1; field_simp; ring
  have hden_ge_pos : (0 : ℝ) < ((K : ℝ) / 3) ^ K * (L : ℝ) ^ (2 * K) := by positivity
  have hstep : (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K ≤ multiPairCount σ) : ℝ) *
      (((K : ℝ) / 3) ^ K * (L : ℝ) ^ (2 * K)) ≤
      (#(pairingFinset (HalfEdge d)) : ℝ) *
        (((12 * (configLambda d) ^ 2 / (K : ℝ)) ^ K) *
          (((K : ℝ) / 3) ^ K * (L : ℝ) ^ (2 * K))) :=
    (mul_le_mul_of_nonneg_left hden_ge (Nat.cast_nonneg _)).trans (hraw.trans_eq (by rw [hnum_eq]))
  nlinarith

/-- Stage 3 upper bound in real form: if `1 ≤ Δ` and
`2 * (2 * l + 4 * p + 2 * (p * Δ) + 6 * Δ ^ 2) ≤ L`, then for all `t ≤ p * Δ`,
`#(pairingClass d l p t) ≤ #(pairingClass d l p 0) * ((2 * p * Δ ^ 2 / L) ^ t / t!)`. -/
lemma card_pairingClass_excess_le_exp_term (d : V → ℕ) (l p : ℕ)
    (hΔ : 1 ≤ Finset.univ.sup d)
    (hL : 2 * (2 * l + 4 * p + 2 * (p * Finset.univ.sup d) + 6 * (Finset.univ.sup d) ^ 2) ≤
      ∑ w : V, d w) :
    ∀ t, t ≤ p * Finset.univ.sup d →
      (#(pairingClass d l p t) : ℝ) ≤
        (#(pairingClass d l p 0) : ℝ) *
          ((2 * (p : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2 / ((∑ w : V, d w : ℕ) : ℝ)) ^ t /
            (t ! : ℝ)) := by
  set Δ := Finset.univ.sup d; set L := ∑ w : V, d w
  have hΔ2 : 1 ≤ Δ ^ 2 := by nlinarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine seq_le_mul_pow_div_factorial (a := fun t ↦ (#(pairingClass d l p t) : ℝ))
    (by positivity) fun k hk ↦ ?_
  have hraw : (#(pairingClass d l p (k + 1)) : ℝ) *
      (2 * ((k + 1 : ℕ) : ℝ) * ((L - (2 * l + 4 * p + 2 * (k + 1) + 6 * Δ ^ 2) : ℕ) : ℝ)) ≤
      (#(pairingClass d l p k) : ℝ) * (2 * (p : ℝ) * (Δ : ℝ) ^ 2) := by
    have h := card_pairingClass_excess_mul_le d l p (k + 1) (by omega) hΔ
    simp only [Nat.add_sub_cancel] at h; exact_mod_cast h
  have hsub := half_le_nat_sub_of_two_mul_le
    (L := L) (m := 2 * l + 4 * p + 2 * (k + 1) + 6 * Δ ^ 2) (by omega)
  have h1 : ((k + 1 : ℕ) : ℝ) * (L : ℝ) ≤
      2 * ((k + 1 : ℕ) : ℝ) * ((L - (2 * l + 4 * p + 2 * (k + 1) + 6 * Δ ^ 2) : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hstep_k := (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans hraw
  rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- Coarse Stage 2 upper bound in real form: if `1 ≤ Δ` and
`2 * (2 * l + 4 * K₂ + 10 * Δ ^ 2) ≤ L`, then for all `p ≤ K₂`,
`#C(l, p, 0) ≤ #C(l, 0, 0) * ((4 * λ ^ 2) ^ p / p!)`. -/
lemma card_pairingClass_multi_le_coarse (d : V → ℕ) (l K₂ : ℕ)
    (hΔ : 1 ≤ Finset.univ.sup d)
    (hL : 2 * (2 * l + 4 * K₂ + 10 * (Finset.univ.sup d) ^ 2) ≤ ∑ w : V, d w) :
    ∀ p, p ≤ K₂ →
      (#(pairingClass d l p 0) : ℝ) ≤
        (#(pairingClass d l 0 0) : ℝ) * ((4 * (configLambda d) ^ 2) ^ p / (p ! : ℝ)) := by
  set Δ := Finset.univ.sup d; set L := ∑ w : V, d w
  have hΔ2 : 1 ≤ Δ ^ 2 := by nlinarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL2 : (degFactorialTwo d : ℝ) = 2 * (L : ℝ) * configLambda d :=
    degFactorialTwo_eq_two_mul_sum_mul_configLambda (by omega)
  refine seq_le_mul_pow_div_factorial (a := fun p ↦ (#(pairingClass d l p 0) : ℝ))
    (by positivity) fun k hk ↦ ?_
  have hraw : (#(pairingClass d l (k + 1) 0) : ℝ) *
      (4 * ((k + 1 : ℕ) : ℝ) * ((L - (2 * l + 4 * (k + 1) + 10 * Δ ^ 2) : ℕ) : ℝ) ^ 2) ≤
      (#(pairingClass d l k 0) : ℝ) * (degFactorialTwo d : ℝ) ^ 2 := by
    have h := card_pairingClass_multi_mul_le d l (k + 1) (by omega) hΔ
    simp only [Nat.add_sub_cancel] at h; exact_mod_cast h
  have hsub := half_le_nat_sub_of_two_mul_le
    (L := L) (m := 2 * l + 4 * (k + 1) + 10 * Δ ^ 2) (by omega)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hsq : (L : ℝ) ^ 2 / 4 ≤ ((L - (2 * l + 4 * (k + 1) + 10 * Δ ^ 2) : ℕ) : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hsub 2; linarith
  have hmul : ((k + 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 ≤
      4 * ((k + 1 : ℕ) : ℝ) * ((L - (2 * l + 4 * (k + 1) + 10 * Δ ^ 2) : ℕ) : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have h1 : (#(pairingClass d l (k + 1) 0) : ℝ) * (((k + 1 : ℕ) : ℝ) * (L : ℝ) ^ 2) ≤
      (#(pairingClass d l k 0) : ℝ) * (4 * (L : ℝ) ^ 2 * (configLambda d) ^ 2) :=
    (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)).trans
      (hraw.trans_eq (by rw [hL2]; ring))
  have hL2pos : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  nlinarith

/-- Coarse Stage 1 upper bound in real form: if `1 ≤ Δ` and
`2 * (2 * K₁ + 6 * Δ ^ 2) ≤ L`, then for all `l ≤ K₁`,
`#C(l, 0, 0) ≤ #C(0, 0, 0) * ((2 * λ) ^ l / l!)`. -/
lemma card_pairingClass_loop_le_coarse (d : V → ℕ) (K₁ : ℕ)
    (hΔ : 1 ≤ Finset.univ.sup d)
    (hL : 2 * (2 * K₁ + 6 * (Finset.univ.sup d) ^ 2) ≤ ∑ w : V, d w) :
    ∀ l, l ≤ K₁ →
      (#(pairingClass d l 0 0) : ℝ) ≤
        (#(pairingClass d 0 0 0) : ℝ) * ((2 * configLambda d) ^ l / (l ! : ℝ)) := by
  set Δ := Finset.univ.sup d; set L := ∑ w : V, d w
  have hΔ2 : 1 ≤ Δ ^ 2 := by nlinarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL2 : (degFactorialTwo d : ℝ) = 2 * (L : ℝ) * configLambda d :=
    degFactorialTwo_eq_two_mul_sum_mul_configLambda (by omega)
  have hlam_nn : 0 ≤ configLambda d := configLambda_nonneg d
  refine seq_le_mul_pow_div_factorial (a := fun l ↦ (#(pairingClass d l 0 0) : ℝ))
    (by positivity) fun k hk ↦ ?_
  have hraw : (#(pairingClass d (k + 1) 0 0) : ℝ) *
      (2 * ((k + 1 : ℕ) : ℝ) * ((L - (2 * (k + 1) + 6 * Δ ^ 2) : ℕ) : ℝ)) ≤
      (#(pairingClass d k 0 0) : ℝ) * (degFactorialTwo d : ℝ) := by
    have h := card_pairingClass_loop_mul_le d (k + 1) (by omega) hΔ
    simp only [Nat.add_sub_cancel] at h; exact_mod_cast h
  have hsub := half_le_nat_sub_of_two_mul_le
    (L := L) (m := 2 * (k + 1) + 6 * Δ ^ 2) (by omega)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have hmul : ((k + 1 : ℕ) : ℝ) * (L : ℝ) ≤
      2 * ((k + 1 : ℕ) : ℝ) * ((L - (2 * (k + 1) + 6 * Δ ^ 2) : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have h1 : (#(pairingClass d (k + 1) 0 0) : ℝ) * (((k + 1 : ℕ) : ℝ) * (L : ℝ)) ≤
      (#(pairingClass d k 0 0) : ℝ) * (2 * (L : ℝ) * configLambda d) :=
    (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)).trans (hraw.trans_eq (by rw [hL2]))
  nlinarith

/-- Coarse three-stage upper bound on the low-defect sum:
for `1 ≤ Δ` and `1000 * Δ ^ 3 ≤ L` (with `K₁ = 6 * Δ + 2`, `K₂ = 6 * Δ ^ 2 + 2`),
`∑_{l < K₁} ∑_{p < K₂} ∑_{t ≤ p * Δ} #C(l, p, t) ≤ exp (Δ + 4 * λ ^ 2 + 2 * λ) * #C(0, 0, 0)`. -/
private lemma sum_low_defect_le_coarse (d : V → ℕ)
    (hΔ : 1 ≤ Finset.univ.sup d)
    (hL : 1000 * (Finset.univ.sup d) ^ 3 ≤ ∑ v : V, d v) :
    let Δ := Finset.univ.sup d
    let K₁ := 6 * Δ + 2
    let K₂ := 6 * Δ ^ 2 + 2
    ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂,
      ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ) ≤
      Real.exp ((Δ : ℝ) + 4 * (configLambda d) ^ 2 + 2 * configLambda d) *
        (#(pairingClass d 0 0 0) : ℝ) := by
  intro Δ K₁ K₂
  have hΔ2 : Finset.univ.sup d ≤ (Finset.univ.sup d) ^ 2 := by nlinarith
  have hΔ3 : (Finset.univ.sup d) ^ 2 ≤ (Finset.univ.sup d) ^ 3 := by nlinarith
  have hΔ3ge1 : 1 ≤ (Finset.univ.sup d) ^ 3 := by nlinarith
  have hlam_nn : 0 ≤ configLambda d := configLambda_nonneg d
  have hLpos : (0 : ℝ) < (∑ v : V, d v : ℕ) := by
    have : 0 < ∑ v : V, d v := by omega
    exact_mod_cast this
  have hstage3 : ∀ l < K₁, ∀ p < K₂,
      ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ) ≤
        Real.exp (Δ : ℝ) * (#(pairingClass d l p 0) : ℝ) := fun l hl p hp ↦ by
    have hcond : 2 * (2 * l + 4 * p + 2 * (p * Δ) + 6 * Δ ^ 2) ≤ ∑ v : V, d v := by
      have h1 : p * Δ ≤ 6 * (Finset.univ.sup d) ^ 3 + 2 * Finset.univ.sup d := by
        calc p * Δ ≤ K₂ * Δ := Nat.mul_le_mul_right Δ hp.le
          _ = 6 * (Finset.univ.sup d) ^ 3 + 2 * Finset.univ.sup d := by dsimp only [Δ, K₂]; ring
      dsimp only [Δ, K₁, K₂] at hl hp h1 ⊢; omega
    have hbound := card_pairingClass_excess_le_exp_term d l p hΔ hcond
    have hsum : ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ) ≤
        (#(pairingClass d l p 0) : ℝ) *
          ∑ t ∈ Finset.range (p * Δ + 1),
            (2 * (p : ℝ) * (Δ : ℝ) ^ 2 / ((∑ v : V, d v : ℕ) : ℝ)) ^ t / (t ! : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t ht ↦ hbound t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    have hexp : ∑ t ∈ Finset.range (p * Δ + 1),
        (2 * (p : ℝ) * (Δ : ℝ) ^ 2 / ((∑ v : V, d v : ℕ) : ℝ)) ^ t / (t ! : ℝ) ≤
        Real.exp (Δ : ℝ) := by
      refine (Real.sum_le_exp_of_nonneg (by positivity) _).trans (Real.exp_le_exp.mpr ?_)
      rw [div_le_iff₀ hLpos]
      have hpR : (p : ℝ) ≤ 6 * (Δ : ℝ) ^ 2 + 2 := by
        have : p ≤ 6 * Δ ^ 2 + 2 := hp.le
        exact_mod_cast this
      have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
      have hLR : 1000 * (Δ : ℝ) ^ 3 ≤ ((∑ v : V, d v : ℕ) : ℝ) := by exact_mod_cast hL
      nlinarith
    exact hsum.trans (by
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _))
  have hstage2 : ∀ l < K₁,
      ∑ p ∈ Finset.range K₂, (#(pairingClass d l p 0) : ℝ) ≤
        Real.exp (4 * (configLambda d) ^ 2) * (#(pairingClass d l 0 0) : ℝ) := fun l hl ↦ by
    have hcond : 2 * (2 * l + 4 * K₂ + 10 * Δ ^ 2) ≤ ∑ v : V, d v := by
      dsimp only [Δ, K₁, K₂] at hl ⊢; omega
    have hrec := card_pairingClass_multi_le_coarse d l K₂ hΔ hcond
    have hsum : ∑ p ∈ Finset.range K₂, (#(pairingClass d l p 0) : ℝ) ≤
        (#(pairingClass d l 0 0) : ℝ) *
          ∑ p ∈ Finset.range K₂, (4 * (configLambda d) ^ 2) ^ p / (p ! : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp ↦ hrec p (Finset.mem_range.mp hp).le
    have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ 4 * (configLambda d) ^ 2 by positivity) K₂
    exact hsum.trans (by
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _))
  have hstage1 : ∑ l ∈ Finset.range K₁, (#(pairingClass d l 0 0) : ℝ) ≤
      Real.exp (2 * configLambda d) * (#(pairingClass d 0 0 0) : ℝ) := by
    have hcond : 2 * (2 * K₁ + 6 * Δ ^ 2) ≤ ∑ v : V, d v := by
      dsimp only [Δ, K₁] at ⊢; omega
    have hrec := card_pairingClass_loop_le_coarse d K₁ hΔ hcond
    have hsum : ∑ l ∈ Finset.range K₁, (#(pairingClass d l 0 0) : ℝ) ≤
        (#(pairingClass d 0 0 0) : ℝ) *
          ∑ l ∈ Finset.range K₁, (2 * configLambda d) ^ l / (l ! : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l hl ↦ hrec l (Finset.mem_range.mp hl).le
    have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * configLambda d by positivity) K₁
    exact hsum.trans (by
      rw [mul_comm (Real.exp _)]
      exact mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _))
  calc ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂,
          ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ)
      ≤ ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂,
          Real.exp (Δ : ℝ) * (#(pairingClass d l p 0) : ℝ) :=
        Finset.sum_le_sum fun l hl ↦ Finset.sum_le_sum fun p hp ↦
          hstage3 l (Finset.mem_range.mp hl) p (Finset.mem_range.mp hp)
    _ = Real.exp (Δ : ℝ) * ∑ l ∈ Finset.range K₁,
          ∑ p ∈ Finset.range K₂, (#(pairingClass d l p 0) : ℝ) := by simp_rw [← Finset.mul_sum]
    _ ≤ Real.exp (Δ : ℝ) * ∑ l ∈ Finset.range K₁,
          Real.exp (4 * (configLambda d) ^ 2) * (#(pairingClass d l 0 0) : ℝ) := by
        gcongr with l hl; exact hstage2 l (Finset.mem_range.mp hl)
    _ = Real.exp (Δ : ℝ) * Real.exp (4 * (configLambda d) ^ 2) *
          ∑ l ∈ Finset.range K₁, (#(pairingClass d l 0 0) : ℝ) := by rw [← Finset.mul_sum]; ring
    _ ≤ Real.exp (Δ : ℝ) * Real.exp (4 * (configLambda d) ^ 2) *
          (Real.exp (2 * configLambda d) * (#(pairingClass d 0 0 0) : ℝ)) := by gcongr
    _ = Real.exp ((Δ : ℝ) + 4 * (configLambda d) ^ 2 + 2 * configLambda d) *
          (#(pairingClass d 0 0 0) : ℝ) := by rw [Real.exp_add, Real.exp_add]; ring

/-- **Unconditional finite exponential lower bound on simplicity probability**:
for any finite degree sequence `d : V → ℕ` with even total degree `L = ∑ v, d v` and
`1000 * Δ ^ 3 ≤ L` (where `Δ = Finset.univ.sup d`),
`(configPairingMeasure d).real {σ | IsSimplePairing σ} ≥ Real.exp (-20 * (Δ : ℝ) ^ 2)`.
In particular, a simple pairing exists whenever `Even L` and `1000 * Δ ^ 3 ≤ L`. -/
theorem configPairingMeasure_real_isSimplePairing_exp_lower (d : V → ℕ)
    [MeasurableSpace (Equiv.Perm (HalfEdge d))]
    [MeasurableSingletonClass (Equiv.Perm (HalfEdge d))]
    (heven : Even (∑ v : V, d v))
    (hL : 1000 * (Finset.univ.sup d) ^ 3 ≤ ∑ v : V, d v) :
    Real.exp (-20 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2) ≤
      (configPairingMeasure d).real {σ | IsSimplePairing σ} := by
  by_cases hΔ0 : Finset.univ.sup d = 0
  · rw [configPairingMeasure_real_isSimplePairing_of_sup_eq_zero hΔ0, hΔ0]
    simp
  have hΔ : 1 ≤ Finset.univ.sup d := Nat.pos_of_ne_zero hΔ0
  have hΔ2 : Finset.univ.sup d ≤ (Finset.univ.sup d) ^ 2 := by nlinarith
  have hΔ3 : (Finset.univ.sup d) ^ 2 ≤ (Finset.univ.sup d) ^ 3 := by nlinarith
  let Δ := Finset.univ.sup d
  let K₁ : ℕ := 6 * Δ + 2
  let K₂ : ℕ := 6 * Δ ^ 2 + 2
  have h4K1 : 4 * K₁ ≤ ∑ v : V, d v := by dsimp only [Δ, K₁]; omega
  have h8K2 : 8 * K₂ ≤ ∑ v : V, d v := by dsimp only [Δ, K₂]; omega
  have hPpos : (0 : ℝ) < #(pairingFinset (HalfEdge d)) := by
    have hne : (pairingFinset (HalfEdge d)).Nonempty :=
      pairingFinset_nonempty_iff.mpr (by rwa [card_halfEdge])
    exact Nat.cast_pos.mpr hne.card_pos
  have hlam_nn : 0 ≤ configLambda d := configLambda_nonneg d
  have hlam_le : configLambda d ≤ (Δ : ℝ) / 2 := configLambda_le_half_sup d
  have htail1 : (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K₁ ≤ loopCount σ) : ℝ) ≤
      (#(pairingFinset (HalfEdge d)) : ℝ) / 4 := by
    have h1 := card_loopCount_ge_le d heven (by omega : 1 ≤ K₁) h4K1
    have hratio : 6 * configLambda d / (K₁ : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (K₁ : ℝ) = 6 * (Δ : ℝ) + 2 := by push_cast [K₁]; ring
      linarith
    have hpow : (6 * configLambda d / (K₁ : ℝ)) ^ K₁ ≤ (1 / 2 : ℝ) ^ 2 := by
      calc (6 * configLambda d / (K₁ : ℝ)) ^ K₁
          ≤ (1 / 2 : ℝ) ^ K₁ := pow_le_pow_left₀ (by positivity) hratio K₁
        _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    nlinarith
  have htail2 : (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K₂ ≤ multiPairCount σ) : ℝ) ≤
      (#(pairingFinset (HalfEdge d)) : ℝ) / 4 := by
    have h1 := card_multiPairCount_ge_le d heven (by omega : 1 ≤ K₂) h8K2
    have hlam2 : (configLambda d) ^ 2 ≤ (Δ : ℝ) ^ 2 / 4 := by nlinarith
    have hratio : 12 * (configLambda d) ^ 2 / (K₂ : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (K₂ : ℝ) = 6 * (Δ : ℝ) ^ 2 + 2 := by push_cast [K₂]; ring
      linarith
    have hpow : (12 * (configLambda d) ^ 2 / (K₂ : ℝ)) ^ K₂ ≤ (1 / 2 : ℝ) ^ 2 := by
      calc (12 * (configLambda d) ^ 2 / (K₂ : ℝ)) ^ K₂
          ≤ (1 / 2 : ℝ) ^ K₂ := pow_le_pow_left₀ (by positivity) hratio K₂
        _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    nlinarith
  have hlow_ge : (#(pairingFinset (HalfEdge d)) : ℝ) / 2 ≤
      ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂,
        ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ) := by
    have hpart : (#((pairingFinset (HalfEdge d)).filter fun σ ↦
        loopCount σ < K₁ ∧ multiPairCount σ < K₂) : ℝ) =
        ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂,
          ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ) := by
      exact_mod_cast card_filter_lt_eq_sum_pairingClass d K₁ K₂
    have hcov : (#(pairingFinset (HalfEdge d)) : ℝ) ≤
        (#((pairingFinset (HalfEdge d)).filter fun σ ↦
            loopCount σ < K₁ ∧ multiPairCount σ < K₂) : ℝ) +
        (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K₁ ≤ loopCount σ) : ℝ) +
        (#((pairingFinset (HalfEdge d)).filter fun σ ↦ K₂ ≤ multiPairCount σ) : ℝ) := by
      exact_mod_cast card_pairingFinset_le_low_add_tails d K₁ K₂
    linarith
  have hcomb : (#(pairingFinset (HalfEdge d)) : ℝ) / 2 ≤
      Real.exp ((Δ : ℝ) + 4 * (configLambda d) ^ 2 + 2 * configLambda d) *
        (#(pairingClass d 0 0 0) : ℝ) :=
    hlow_ge.trans (sum_low_defect_le_coarse d hΔ hL)
  have h2le : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hexp_le : (2 : ℝ) * Real.exp ((Δ : ℝ) + 4 * (configLambda d) ^ 2 + 2 * configLambda d) ≤
      Real.exp (20 * (Δ : ℝ) ^ 2) := by
    calc (2 : ℝ) * Real.exp ((Δ : ℝ) + 4 * (configLambda d) ^ 2 + 2 * configLambda d)
        ≤ Real.exp (1 : ℝ) *
            Real.exp ((Δ : ℝ) + 4 * (configLambda d) ^ 2 + 2 * configLambda d) := by
          gcongr
      _ = Real.exp (1 + (Δ : ℝ) + 4 * (configLambda d) ^ 2 + 2 * configLambda d) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (20 * (Δ : ℝ) ^ 2) := by
          apply Real.exp_le_exp.mpr; nlinarith
  have hC0_ge : (#(pairingFinset (HalfEdge d)) : ℝ) ≤
      Real.exp (20 * (Δ : ℝ) ^ 2) * (#(pairingClass d 0 0 0) : ℝ) := by
    have hCnn : (0 : ℝ) ≤ #(pairingClass d 0 0 0) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hexp_le hCnn]
  rw [configPairingMeasure_real_isSimplePairing, le_div_iff₀ hPpos,
    show (-20 : ℝ) * (Δ : ℝ) ^ 2 = -(20 * (Δ : ℝ) ^ 2) by ring, Real.exp_neg]
  have hepos : 0 < Real.exp (20 * (Δ : ℝ) ^ 2) := Real.exp_pos _
  rw [inv_mul_le_iff₀ hepos]
  linarith

/-- Nonemptiness of simple pairings under the exponential lower bound condition:
if `Even (∑ v, d v)` and `1000 * Δ ^ 3 ≤ ∑ v, d v`, then `0 < #(pairingClass d 0 0 0)`. -/
theorem card_pairingClass_zero_pos (d : V → ℕ)
    (heven : Even (∑ v : V, d v))
    (hL : 1000 * (Finset.univ.sup d) ^ 3 ≤ ∑ v : V, d v) :
    0 < #(pairingClass d 0 0 0) := by
  let _ : MeasurableSpace (Equiv.Perm (HalfEdge d)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (HalfEdge d)) := ⟨fun _ ↦ trivial⟩
  have hlow := configPairingMeasure_real_isSimplePairing_exp_lower d heven hL
  rw [configPairingMeasure_real_isSimplePairing] at hlow
  have hPpos : (0 : ℝ) < #(pairingFinset (HalfEdge d)) := by
    have hne : (pairingFinset (HalfEdge d)).Nonempty :=
      pairingFinset_nonempty_iff.mpr (by rwa [card_halfEdge])
    exact Nat.cast_pos.mpr hne.card_pos
  have hpos : (0 : ℝ) < #(pairingClass d 0 0 0) := by
    have he : (0 : ℝ) < Real.exp (-20 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2) := Real.exp_pos _
    have hdiv : (0 : ℝ) < (#(pairingClass d 0 0 0) : ℝ) / (#(pairingFinset (HalfEdge d)) : ℝ) :=
      he.trans_le hlow
    rwa [div_pos_iff_of_pos_right hPpos] at hdiv
  exact Nat.cast_pos.mp hpos

end ExpLowerBound

/-! ### Section 4: Sharp Stage-by-Stage Upper Bounds -/

section SharpUpperBound

variable [DecidableEq V]

/-- Helper: `((L - m : ℕ) : ℝ) = (L : ℝ) * (1 - (m : ℝ) / (L : ℝ))` when `m ≤ L` and `0 < L`. -/
private lemma nat_sub_eq_mul_one_sub_div {L m : ℕ} (hL : 0 < L) (hm : m ≤ L) :
    ((L - m : ℕ) : ℝ) = (L : ℝ) * (1 - (m : ℝ) / (L : ℝ)) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [Nat.cast_sub hm]; field_simp

/-- Sharp Stage 2 termwise upper bound: for `1 ≤ Δ`, `2 * (2 * l + 4 * K₂ + 10 * Δ ^ 2) ≤ L`,
and `p ≤ K₂`, `#C(l, p, 0) ≤ #C(l, 0, 0) * ((λ ^ 2) ^ p / p!) *`
`exp ((4 * (2 * l + 10 * Δ ^ 2) / L) * p + (16 / L) * p ^ 2)`. -/
lemma card_pairingClass_multi_le_sharp (d : V → ℕ) (l K₂ : ℕ)
    (hΔ : 1 ≤ Finset.univ.sup d)
    (hL : 2 * (2 * l + 4 * K₂ + 10 * (Finset.univ.sup d) ^ 2) ≤ ∑ w : V, d w) :
    ∀ p, p ≤ K₂ →
      (#(pairingClass d l p 0) : ℝ) ≤
        (#(pairingClass d l 0 0) : ℝ) * (((configLambda d) ^ 2) ^ p / (p ! : ℝ)) *
          Real.exp ((4 * (2 * (l : ℝ) + 10 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2) /
            ((∑ w : V, d w : ℕ) : ℝ)) * (p : ℝ) +
            (16 / ((∑ w : V, d w : ℕ) : ℝ)) * (p : ℝ) ^ 2) := by
  intro p hp
  set Δ := Finset.univ.sup d
  set L := ∑ w : V, d w
  have hΔ2 : 1 ≤ Δ ^ 2 := by nlinarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL2 : (degFactorialTwo d : ℝ) = 2 * (L : ℝ) * configLambda d :=
    degFactorialTwo_eq_two_mul_sum_mul_configLambda (by omega)
  by_cases hC0 : #(pairingClass d l 0 0) = 0
  · have hcoarse := card_pairingClass_multi_le_coarse d l K₂ hΔ hL p hp
    rw [hC0] at hcoarse ⊢
    simp only [Nat.cast_zero, zero_mul] at hcoarse ⊢
    exact le_antisymm hcoarse (Nat.cast_nonneg _) |>.le
  · have hC0pos : (0 : ℝ) < #(pairingClass d l 0 0) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)
    let a : ℕ → ℝ := fun q ↦ (#(pairingClass d l q 0) : ℝ) / (#(pairingClass d l 0 0) : ℝ)
    have ha := seq_le_of_step_exp (a := a) (μ := (configLambda d) ^ 2)
      (ε₀ := 4 * (2 * (l : ℝ) + 10 * (Δ : ℝ) ^ 2) / (L : ℝ))
      (ε₁ := 16 / (L : ℝ)) (K := K₂)
      (by simp [a, hC0pos.ne']) (by positivity) (by positivity)
      (fun k hk1 hkK ↦ by
        have hraw : (#(pairingClass d l k 0) : ℝ) *
            (4 * (k : ℝ) * ((L - (2 * l + 4 * k + 10 * Δ ^ 2) : ℕ) : ℝ) ^ 2) ≤
            (#(pairingClass d l (k - 1) 0) : ℝ) * (degFactorialTwo d : ℝ) ^ 2 := by
          exact_mod_cast card_pairingClass_multi_mul_le d l k hk1 hΔ
        set m : ℕ := 2 * l + 4 * k + 10 * Δ ^ 2
        have hle_half : 2 * m ≤ L := by dsimp only [m]; omega
        set x : ℝ := (m : ℝ) / (L : ℝ)
        have hx_half : x ≤ 1 / 2 := by
          rw [div_le_iff₀ hLpos]
          have : (2 : ℝ) * (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle_half
          linarith
        have hsub_eq : ((L - m : ℕ) : ℝ) = (L : ℝ) * (1 - x) :=
          nat_sub_eq_mul_one_sub_div (by omega) (by omega)
        have h1sub_pos : 0 < 1 - x := by linarith
        have hinv_sq : ((1 - x) ^ 2)⁻¹ ≤ Real.exp (4 * x) := by
          have hinv1 := inv_one_sub_le_exp_two_mul (by positivity) hx_half
          calc ((1 - x) ^ 2)⁻¹ = (1 - x)⁻¹ ^ 2 := by rw [inv_pow]
            _ ≤ (Real.exp (2 * x)) ^ 2 := pow_le_pow_left₀ (by positivity) hinv1 2
            _ = Real.exp (4 * x) := by rw [← Real.exp_natCast_mul]; ring_nf
        have h4x_eq : 4 * x = 4 * (2 * (l : ℝ) + 10 * (Δ : ℝ) ^ 2) / (L : ℝ) +
            (16 / (L : ℝ)) * (k : ℝ) := by
          simp only [x, m]; push_cast; ring
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
        have hstepC : (#(pairingClass d l k 0) : ℝ) ≤
            ((configLambda d) ^ 2 / (k : ℝ)) * ((1 - x) ^ 2)⁻¹ *
              (#(pairingClass d l (k - 1) 0) : ℝ) := by
          rw [hsub_eq, hL2] at hraw
          have hden : (0 : ℝ) < 4 * (k : ℝ) * ((L : ℝ) * (1 - x)) ^ 2 := by positivity
          exact ((le_div_iff₀ hden).mpr hraw).trans_eq (by field_simp; ring)
        have hstepC2 : (#(pairingClass d l k 0) : ℝ) ≤
            ((configLambda d) ^ 2 / (k : ℝ)) * Real.exp (4 * x) *
              (#(pairingClass d l (k - 1) 0) : ℝ) :=
          hstepC.trans (by gcongr)
        rw [h4x_eq] at hstepC2
        dsimp only [a]
        rw [div_le_iff₀ hC0pos]
        exact hstepC2.trans_eq (by field_simp))
      p hp
    dsimp only [a] at ha
    rw [div_le_iff₀ hC0pos] at ha
    linarith

/-- Sharp Stage 1 termwise upper bound: for `1 ≤ Δ`, `2 * (2 * K₁ + 6 * Δ ^ 2) ≤ L`,
and `l ≤ K₁`,
`#C(l, 0, 0) ≤ #C(0, 0, 0) * (λ ^ l / l!) * exp ((12 * Δ ^ 2 / L) * l + (4 / L) * l ^ 2)`. -/
lemma card_pairingClass_loop_le_sharp (d : V → ℕ) (K₁ : ℕ)
    (hΔ : 1 ≤ Finset.univ.sup d)
    (hL : 2 * (2 * K₁ + 6 * (Finset.univ.sup d) ^ 2) ≤ ∑ w : V, d w) :
    ∀ l, l ≤ K₁ →
      (#(pairingClass d l 0 0) : ℝ) ≤
        (#(pairingClass d 0 0 0) : ℝ) * ((configLambda d) ^ l / (l ! : ℝ)) *
          Real.exp ((12 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 2 /
            ((∑ w : V, d w : ℕ) : ℝ)) * (l : ℝ) +
            (4 / ((∑ w : V, d w : ℕ) : ℝ)) * (l : ℝ) ^ 2) := by
  intro l hl
  set Δ := Finset.univ.sup d
  set L := ∑ w : V, d w
  have hΔ2 : 1 ≤ Δ ^ 2 := by nlinarith
  have hlam_nn : 0 ≤ configLambda d := configLambda_nonneg d
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL2 : (degFactorialTwo d : ℝ) = 2 * (L : ℝ) * configLambda d :=
    degFactorialTwo_eq_two_mul_sum_mul_configLambda (by omega)
  by_cases hC0 : #(pairingClass d 0 0 0) = 0
  · have hcoarse := card_pairingClass_loop_le_coarse d K₁ hΔ hL l hl
    rw [hC0] at hcoarse ⊢
    simp only [Nat.cast_zero, zero_mul] at hcoarse ⊢
    exact le_antisymm hcoarse (Nat.cast_nonneg _) |>.le
  · have hC0pos : (0 : ℝ) < #(pairingClass d 0 0 0) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)
    let a : ℕ → ℝ := fun k ↦ (#(pairingClass d k 0 0) : ℝ) / (#(pairingClass d 0 0 0) : ℝ)
    have ha := seq_le_of_step_exp (a := a) (μ := configLambda d)
      (ε₀ := 12 * (Δ : ℝ) ^ 2 / (L : ℝ)) (ε₁ := 4 / (L : ℝ)) (K := K₁)
      (by simp [a, hC0pos.ne']) hlam_nn (by positivity)
      (fun k hk1 hkK ↦ by
        have hraw : (#(pairingClass d k 0 0) : ℝ) *
            (2 * (k : ℝ) * ((L - (2 * k + 6 * Δ ^ 2) : ℕ) : ℝ)) ≤
            (#(pairingClass d (k - 1) 0 0) : ℝ) * (degFactorialTwo d : ℝ) := by
          exact_mod_cast card_pairingClass_loop_mul_le d k hk1 hΔ
        set m : ℕ := 2 * k + 6 * Δ ^ 2
        have hle_half : 2 * m ≤ L := by dsimp only [m]; omega
        set x : ℝ := (m : ℝ) / (L : ℝ)
        have hx_half : x ≤ 1 / 2 := by
          rw [div_le_iff₀ hLpos]
          have : (2 : ℝ) * (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle_half
          linarith
        have hsub_eq : ((L - m : ℕ) : ℝ) = (L : ℝ) * (1 - x) :=
          nat_sub_eq_mul_one_sub_div (by omega) (by omega)
        have h1sub_pos : 0 < 1 - x := by linarith
        have hinv := inv_one_sub_le_exp_two_mul (by positivity) hx_half
        have h2x_eq : 2 * x = 12 * (Δ : ℝ) ^ 2 / (L : ℝ) + (4 / (L : ℝ)) * (k : ℝ) := by
          simp only [x, m]; push_cast; ring
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
        have hstepC : (#(pairingClass d k 0 0) : ℝ) ≤
            (configLambda d / (k : ℝ)) * (1 - x)⁻¹ * (#(pairingClass d (k - 1) 0 0) : ℝ) := by
          rw [hsub_eq, hL2] at hraw
          have hden : (0 : ℝ) < 2 * (k : ℝ) * ((L : ℝ) * (1 - x)) := by positivity
          exact ((le_div_iff₀ hden).mpr hraw).trans_eq (by field_simp)
        have hstepC2 : (#(pairingClass d k 0 0) : ℝ) ≤
            (configLambda d / (k : ℝ)) * Real.exp (2 * x) *
              (#(pairingClass d (k - 1) 0 0) : ℝ) :=
          hstepC.trans (by gcongr)
        rw [h2x_eq] at hstepC2
        dsimp only [a]
        rw [div_le_iff₀ hC0pos]
        exact hstepC2.trans_eq (by field_simp))
      l hl
    dsimp only [a] at ha
    rw [div_le_iff₀ hC0pos] at ha
    linarith

/-- Pure real arithmetic helper for Stage 2 exponential-argument upper bound. -/
private lemma stage2_exp_arg_le_two {Δ L M l p : ℝ} (hΔ : 1 ≤ Δ) (hLR : 10000 * Δ ^ 4 ≤ L)
    (hM0 : 0 ≤ M) (hlogR : 50 * M ^ 2 ≤ L) (hlogΔ : 700 * M * Δ ^ 2 ≤ L)
    (hl : l ≤ 6 * Δ + M) (hp0 : 0 ≤ p) (hp : p ≤ 6 * Δ ^ 2 + M) :
    (8 * l + 42 * Δ ^ 2) * p + 16 * p ^ 2 ≤ 2 * L := by
  have hlp : l * p ≤ (6 * Δ + M) * (6 * Δ ^ 2 + M) := mul_le_mul hl hp hp0 (by positivity)
  have hp2 : p ^ 2 ≤ (6 * Δ ^ 2 + M) ^ 2 := pow_le_pow_left₀ hp0 hp 2
  have hΔ12 : Δ ≤ Δ ^ 2 := by nlinarith
  have hΔ23 : Δ ^ 2 ≤ Δ ^ 3 := by nlinarith
  have hΔ34 : Δ ^ 3 ≤ Δ ^ 4 := by nlinarith
  have hMΔ : M * Δ ≤ M * Δ ^ 2 := by nlinarith
  nlinarith

/-- Pure real arithmetic helper for Stage 1 exponential-argument upper bound. -/
private lemma stage1_exp_arg_le_half {Δ L M l lam : ℝ} (hΔ : 1 ≤ Δ) (hLR : 10000 * Δ ^ 4 ≤ L)
    (hM0 : 0 ≤ M) (hlogR : 50 * M ^ 2 ≤ L) (hlogΔ : 700 * M * Δ ^ 2 ≤ L)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ Δ / 2) (hl0 : 0 ≤ l) (hl : l ≤ 6 * Δ + M) :
    (12 * Δ ^ 2 + 32 * lam ^ 2) * l + 4 * l ^ 2 + 70 * Δ ^ 4 ≤ L / 2 := by
  have hlam2 : lam ^ 2 ≤ Δ ^ 2 / 4 := by nlinarith
  have hl2 : l ^ 2 ≤ (6 * Δ + M) ^ 2 := pow_le_pow_left₀ hl0 hl 2
  have hΔ12 : Δ ≤ Δ ^ 2 := by nlinarith
  have hΔ23 : Δ ^ 2 ≤ Δ ^ 3 := by nlinarith
  have hΔ34 : Δ ^ 3 ≤ Δ ^ 4 := by nlinarith
  have hMΔ : M * Δ ≤ M * Δ ^ 2 := by nlinarith
  have h1 : (12 * Δ ^ 2 + 32 * lam ^ 2) * l ≤ 20 * Δ ^ 2 * (6 * Δ + M) := by nlinarith
  nlinarith

/-- Sharp Stage 2+3 combined upper bound for fixed `l < K₁`:
`∑_{p < K₂} ∑_{t ≤ p * Δ} #C(l, p, t) ≤ #C(l, 0, 0) * exp(λ^2) * (1 + (32*l*λ^2 + 70*Δ^4)/L)`. -/
private lemma sum_low_defect_stage23_le (d : V → ℕ)
    (hΔ : 1 ≤ Finset.univ.sup d)
    (hL : 10000 * (Finset.univ.sup d) ^ 4 ≤ ∑ v : V, d v)
    (l : ℕ) (hl : l < 6 * Finset.univ.sup d + Nat.log 2 (∑ v : V, d v) + 1) :
    ∑ p ∈ Finset.range (6 * (Finset.univ.sup d) ^ 2 + Nat.log 2 (∑ v : V, d v) + 1),
      ∑ t ∈ Finset.range (p * Finset.univ.sup d + 1), (#(pairingClass d l p t) : ℝ) ≤
      (#(pairingClass d l 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) *
        (1 + (32 * (l : ℝ) * (configLambda d) ^ 2 +
          70 * ((Finset.univ.sup d : ℕ) : ℝ) ^ 4) / ((∑ v : V, d v : ℕ) : ℝ)) := by
  set Δ := Finset.univ.sup d; set L := ∑ v : V, d v
  set K₂ : ℕ := 6 * Δ ^ 2 + Nat.log 2 L + 1
  rcases cutoff_bounds hΔ hL with ⟨hΔ2, hΔ3, hΔ4, hL10000, hlog2sq, h20K1, h20K2, h10K2Δ, hlogΔ⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hLR : 10000 * (Δ : ℝ) ^ 4 ≤ L := by exact_mod_cast hL
  have hlam_nn : 0 ≤ configLambda d := configLambda_nonneg d
  have hlam_le : configLambda d ≤ (Δ : ℝ) / 2 := configLambda_le_half_sup d
  have hlogR : 50 * ((Nat.log 2 L + 1 : ℕ) : ℝ) ^ 2 ≤ L := by exact_mod_cast hlog2sq
  have hcond2 : 2 * (2 * l + 4 * K₂ + 10 * Δ ^ 2) ≤ L := by omega
  have hS2 := card_pairingClass_multi_le_sharp d l K₂ hΔ hcond2
  set ε₀ : ℝ := (8 * (l : ℝ) + 42 * (Δ : ℝ) ^ 2) / (L : ℝ)
  set ε₁ : ℝ := 16 / (L : ℝ)
  have hterm : ∀ p ∈ Finset.range K₂,
      ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ) ≤
      (#(pairingClass d l 0 0) : ℝ) * (((configLambda d) ^ 2) ^ p / (p ! : ℝ)) *
        (1 + 4 * (ε₀ * (p : ℝ) + ε₁ * (p : ℝ) ^ 2)) := fun p hp ↦ by
    have hp' : p < K₂ := Finset.mem_range.mp hp
    have hpΔ : p * Δ ≤ (6 * Δ ^ 2 + Nat.log 2 L + 1 + 2) * Δ :=
      Nat.mul_le_mul_right Δ (by omega)
    have hcond3 : 2 * (2 * l + 4 * p + 2 * (p * Δ) + 6 * Δ ^ 2) ≤ L := by
      have hp_le_pΔ : p ≤ p * Δ := Nat.le_mul_of_pos_right p hΔ
      have : Δ ^ 2 ≤ Δ ^ 4 := hΔ3.trans hΔ4
      omega
    have hS3 : ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ) ≤
        (#(pairingClass d l p 0) : ℝ) * Real.exp (2 * (p : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) := by
      have hb := card_pairingClass_excess_le_exp_term d l p hΔ hcond3
      calc ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ)
          ≤ ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p 0) : ℝ) *
              ((2 * (p : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) ^ t / (t ! : ℝ)) :=
            Finset.sum_le_sum fun t ht ↦ hb t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
        _ = (#(pairingClass d l p 0) : ℝ) * ∑ t ∈ Finset.range (p * Δ + 1),
              (2 * (p : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) ^ t / (t ! : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (#(pairingClass d l p 0) : ℝ) * Real.exp (2 * (p : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) := by
            gcongr; exact Real.sum_le_exp_of_nonneg (by positivity) _
    have h2 := hS2 p hp'.le
    have hexp_comb : ((4 * (2 * (l : ℝ) + 10 * (Δ : ℝ) ^ 2) / (L : ℝ)) * (p : ℝ) +
        (16 / (L : ℝ)) * (p : ℝ) ^ 2) + 2 * (p : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ) =
        ε₀ * (p : ℝ) + ε₁ * (p : ℝ) ^ 2 := by simp only [ε₀, ε₁]; ring
    have hsmall : ε₀ * (p : ℝ) + ε₁ * (p : ℝ) ^ 2 ≤ 2 := by
      have hlR : (l : ℝ) ≤ 6 * (Δ : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : l ≤ 6 * Δ + (Nat.log 2 L + 1))
      have hpR : (p : ℝ) ≤ 6 * (Δ : ℝ) ^ 2 + ((Nat.log 2 L + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : p ≤ 6 * Δ ^ 2 + (Nat.log 2 L + 1))
      simp only [ε₀, ε₁]
      rw [show (8 * (l : ℝ) + 42 * (Δ : ℝ) ^ 2) / (L : ℝ) * (p : ℝ) +
          16 / (L : ℝ) * (p : ℝ) ^ 2 =
          ((8 * (l : ℝ) + 42 * (Δ : ℝ) ^ 2) * (p : ℝ) + 16 * (p : ℝ) ^ 2) / (L : ℝ) by ring,
        div_le_iff₀ hLpos]
      exact stage2_exp_arg_le_two hΔR hLR (by positivity) hlogR hlogΔ hlR
        (Nat.cast_nonneg _) hpR
    have hexp_le := exp_le_one_add_four_mul
      (show 0 ≤ ε₀ * (p : ℝ) + ε₁ * (p : ℝ) ^ 2 by positivity) hsmall
    calc ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ)
        ≤ (#(pairingClass d l p 0) : ℝ) * Real.exp (2 * (p : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) := hS3
      _ ≤ ((#(pairingClass d l 0 0) : ℝ) * (((configLambda d) ^ 2) ^ p / (p ! : ℝ)) *
            Real.exp ((4 * (2 * (l : ℝ) + 10 * (Δ : ℝ) ^ 2) / (L : ℝ)) * (p : ℝ) +
              (16 / (L : ℝ)) * (p : ℝ) ^ 2)) *
            Real.exp (2 * (p : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) := by gcongr
      _ = (#(pairingClass d l 0 0) : ℝ) * (((configLambda d) ^ 2) ^ p / (p ! : ℝ)) *
            Real.exp (ε₀ * (p : ℝ) + ε₁ * (p : ℝ) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, hexp_comb]
      _ ≤ (#(pairingClass d l 0 0) : ℝ) * (((configLambda d) ^ 2) ^ p / (p ! : ℝ)) *
            (1 + 4 * (ε₀ * (p : ℝ) + ε₁ * (p : ℝ) ^ 2)) := by gcongr
  have hsum1 : ∑ p ∈ Finset.range K₂,
      ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ) ≤
      (#(pairingClass d l 0 0) : ℝ) *
        (∑ p ∈ Finset.range K₂, ((configLambda d) ^ 2) ^ p / (p ! : ℝ) +
         4 * ε₀ * ∑ p ∈ Finset.range K₂, (p : ℝ) * ((configLambda d) ^ 2) ^ p / (p ! : ℝ) +
         4 * ε₁ * ∑ p ∈ Finset.range K₂, (p : ℝ) ^ 2 * ((configLambda d) ^ 2) ^ p / (p ! : ℝ)) := by
    have hrew : ∀ p : ℕ, (#(pairingClass d l 0 0) : ℝ) * (((configLambda d) ^ 2) ^ p / (p ! : ℝ)) *
        (1 + 4 * (ε₀ * (p : ℝ) + ε₁ * (p : ℝ) ^ 2)) =
        (#(pairingClass d l 0 0) : ℝ) *
          (((configLambda d) ^ 2) ^ p / (p ! : ℝ) +
           4 * ε₀ * ((p : ℝ) * ((configLambda d) ^ 2) ^ p / (p ! : ℝ)) +
           4 * ε₁ * ((p : ℝ) ^ 2 * ((configLambda d) ^ 2) ^ p / (p ! : ℝ))) := fun p ↦ by ring
    exact (Finset.sum_le_sum hterm).trans_eq (by
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum])
  have hs0 := Real.sum_le_exp_of_nonneg (show 0 ≤ (configLambda d) ^ 2 by positivity) K₂
  have hs1 := sum_mul_pow_div_factorial_le (show 0 ≤ (configLambda d) ^ 2 by positivity) K₂
  have hs2 := sum_sq_mul_pow_div_factorial_le (show 0 ≤ (configLambda d) ^ 2 by positivity) K₂
  have hcoeff : 4 * ε₀ * (configLambda d) ^ 2 +
      4 * ε₁ * (((configLambda d) ^ 2) ^ 2 + (configLambda d) ^ 2) ≤
      (32 * (l : ℝ) * (configLambda d) ^ 2 + 70 * (Δ : ℝ) ^ 4) / (L : ℝ) := by
    simp only [ε₀, ε₁]
    rw [show 4 * ((8 * (l : ℝ) + 42 * (Δ : ℝ) ^ 2) / (L : ℝ)) * (configLambda d) ^ 2 +
        4 * (16 / (L : ℝ)) * (((configLambda d) ^ 2) ^ 2 + (configLambda d) ^ 2) =
        (32 * (l : ℝ) * (configLambda d) ^ 2 + 168 * (Δ : ℝ) ^ 2 * (configLambda d) ^ 2 +
          64 * (configLambda d) ^ 4 + 64 * (configLambda d) ^ 2) / (L : ℝ) by ring]
    apply div_le_div_of_nonneg_right _ hLpos.le
    have hlam2 : (configLambda d) ^ 2 ≤ (Δ : ℝ) ^ 2 / 4 := by nlinarith
    have hlam4 : (configLambda d) ^ 4 ≤ (Δ : ℝ) ^ 4 / 16 := by nlinarith
    have hΔ24 : (Δ : ℝ) ^ 2 ≤ (Δ : ℝ) ^ 4 := by exact_mod_cast (hΔ3.trans hΔ4)
    nlinarith
  have hmid : ∑ p ∈ Finset.range K₂, ((configLambda d) ^ 2) ^ p / (p ! : ℝ) +
      4 * ε₀ * ∑ p ∈ Finset.range K₂, (p : ℝ) * ((configLambda d) ^ 2) ^ p / (p ! : ℝ) +
      4 * ε₁ * ∑ p ∈ Finset.range K₂, (p : ℝ) ^ 2 * ((configLambda d) ^ 2) ^ p / (p ! : ℝ) ≤
      Real.exp ((configLambda d) ^ 2) *
        (1 + (32 * (l : ℝ) * (configLambda d) ^ 2 + 70 * (Δ : ℝ) ^ 4) / (L : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 4 * ε₀ by positivity)
    have h2 := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ 4 * ε₁ by positivity)
    have h3 := mul_le_mul_of_nonneg_left hcoeff (Real.exp_pos ((configLambda d) ^ 2)).le
    linarith
  exact (hsum1.trans (mul_le_mul_of_nonneg_left hmid (Nat.cast_nonneg _))).trans_eq (by ring)

/-- Sharp upper bound on the low-defect sum:
for `1 ≤ Δ` and `10000 * Δ ^ 4 ≤ L`,
`∑_{l < K₁} ∑_{p < K₂} ∑_{t ≤ p * Δ} #C(l, p, t) ≤ #C(0, 0, 0) * exp (λ + λ^2 + 270 * Δ^4 / L)`
where `K₁ = 6 * Δ + Nat.log 2 L + 1` and `K₂ = 6 * Δ ^ 2 + Nat.log 2 L + 1`. -/
lemma sum_low_defect_le (d : V → ℕ)
    (hΔ : 1 ≤ Finset.univ.sup d)
    (hL : 10000 * (Finset.univ.sup d) ^ 4 ≤ ∑ v : V, d v) :
    ∑ l ∈ Finset.range (6 * Finset.univ.sup d + Nat.log 2 (∑ v : V, d v) + 1),
      ∑ p ∈ Finset.range (6 * (Finset.univ.sup d) ^ 2 + Nat.log 2 (∑ v : V, d v) + 1),
        ∑ t ∈ Finset.range (p * Finset.univ.sup d + 1), (#(pairingClass d l p t) : ℝ) ≤
      (#(pairingClass d 0 0 0) : ℝ) *
        Real.exp (configLambda d + (configLambda d) ^ 2 +
          270 * (((Finset.univ.sup d : ℕ) : ℝ) ^ 4 / ((∑ v : V, d v : ℕ) : ℝ))) := by
  set Δ := Finset.univ.sup d; set L := ∑ v : V, d v
  set K₁ : ℕ := 6 * Δ + Nat.log 2 L + 1
  set K₂ : ℕ := 6 * Δ ^ 2 + Nat.log 2 L + 1
  rcases cutoff_bounds hΔ hL with ⟨hΔ2, hΔ3, hΔ4, hL10000, hlog2sq, h20K1, h20K2, h10K2Δ, hlogΔ⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hLR : 10000 * (Δ : ℝ) ^ 4 ≤ L := by exact_mod_cast hL
  have hlam_nn : 0 ≤ configLambda d := configLambda_nonneg d
  have hlam_le : configLambda d ≤ (Δ : ℝ) / 2 := configLambda_le_half_sup d
  have hlogR : 50 * ((Nat.log 2 L + 1 : ℕ) : ℝ) ^ 2 ≤ L := by exact_mod_cast hlog2sq
  have hcond1 : 2 * (2 * K₁ + 6 * Δ ^ 2) ≤ L := by
    have : Δ ^ 2 ≤ Δ ^ 4 := hΔ3.trans hΔ4
    omega
  have hS1 := card_pairingClass_loop_le_sharp d K₁ hΔ hcond1
  set A₀ : ℝ := 1 + 140 * (Δ : ℝ) ^ 4 / (L : ℝ)
  set A₁ : ℝ := 2 * (12 * (Δ : ℝ) ^ 2 + 32 * (configLambda d) ^ 2) / (L : ℝ)
  set A₂ : ℝ := 8 / (L : ℝ)
  have hterm_l : ∀ l ∈ Finset.range K₁,
      ∑ p ∈ Finset.range K₂, ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ) ≤
        (#(pairingClass d 0 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) *
          (A₀ * ((configLambda d) ^ l / (l ! : ℝ)) +
           A₁ * ((l : ℝ) * (configLambda d) ^ l / (l ! : ℝ)) +
           A₂ * ((l : ℝ) ^ 2 * (configLambda d) ^ l / (l ! : ℝ))) := fun l hl ↦ by
    have hl' : l < K₁ := Finset.mem_range.mp hl
    have h1 := sum_low_defect_stage23_le d hΔ hL l hl'
    have h2 := hS1 l hl'.le
    set e1 : ℝ := (12 * (Δ : ℝ) ^ 2 / (L : ℝ)) * (l : ℝ) + (4 / (L : ℝ)) * (l : ℝ) ^ 2
    set e2 : ℝ := (32 * (l : ℝ) * (configLambda d) ^ 2 + 70 * (Δ : ℝ) ^ 4) / (L : ℝ)
    have h3 : 1 + e2 ≤ Real.exp e2 := by linarith [Real.add_one_le_exp e2]
    have hsmall : e1 + e2 ≤ 1 / 2 := by
      have hlR : (l : ℝ) ≤ 6 * (Δ : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : l ≤ 6 * Δ + (Nat.log 2 L + 1))
      have heq : e1 + e2 =
          ((12 * (Δ : ℝ) ^ 2 + 32 * (configLambda d) ^ 2) * (l : ℝ) +
            4 * (l : ℝ) ^ 2 + 70 * (Δ : ℝ) ^ 4) / (L : ℝ) := by simp only [e1, e2]; ring
      rw [heq, div_le_iff₀ hLpos]
      linarith [stage1_exp_arg_le_half hΔR hLR (by positivity) hlogR hlogΔ
        hlam_nn hlam_le (Nat.cast_nonneg _) hlR]
    have hexp_bound := exp_le_one_add_two_mul (by positivity) hsmall
    have hlin : 1 + 2 * (e1 + e2) = A₀ + A₁ * (l : ℝ) + A₂ * (l : ℝ) ^ 2 := by
      simp only [e1, e2, A₀, A₁, A₂]; ring
    calc ∑ p ∈ Finset.range K₂, ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ)
        ≤ (#(pairingClass d l 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) * (1 + e2) := h1
      _ ≤ ((#(pairingClass d 0 0 0) : ℝ) * ((configLambda d) ^ l / (l ! : ℝ)) * Real.exp e1) *
            Real.exp ((configLambda d) ^ 2) * Real.exp e2 := by gcongr
      _ = (#(pairingClass d 0 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) *
            ((configLambda d) ^ l / (l ! : ℝ)) * (Real.exp e1 * Real.exp e2) := by ring
      _ = (#(pairingClass d 0 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) *
            ((configLambda d) ^ l / (l ! : ℝ)) * Real.exp (e1 + e2) := by rw [← Real.exp_add]
      _ ≤ (#(pairingClass d 0 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) *
            ((configLambda d) ^ l / (l ! : ℝ)) * (1 + 2 * (e1 + e2)) := by gcongr
      _ = (#(pairingClass d 0 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) *
            (A₀ * ((configLambda d) ^ l / (l ! : ℝ)) +
             A₁ * ((l : ℝ) * (configLambda d) ^ l / (l ! : ℝ)) +
             A₂ * ((l : ℝ) ^ 2 * (configLambda d) ^ l / (l ! : ℝ))) := by rw [hlin]; ring
  have hsum_all : ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂,
      ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ) ≤
      (#(pairingClass d 0 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) *
        (A₀ * ∑ l ∈ Finset.range K₁, (configLambda d) ^ l / (l ! : ℝ) +
         A₁ * ∑ l ∈ Finset.range K₁, (l : ℝ) * (configLambda d) ^ l / (l ! : ℝ) +
         A₂ * ∑ l ∈ Finset.range K₁, (l : ℝ) ^ 2 * (configLambda d) ^ l / (l ! : ℝ)) :=
    (Finset.sum_le_sum hterm_l).trans_eq (by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum])
  have hs0 := Real.sum_le_exp_of_nonneg hlam_nn K₁
  have hs1 := sum_mul_pow_div_factorial_le hlam_nn K₁
  have hs2 := sum_sq_mul_pow_div_factorial_le hlam_nn K₁
  have hA_bound : A₀ + A₁ * configLambda d + A₂ * ((configLambda d) ^ 2 + configLambda d) ≤
      1 + 270 * ((Δ : ℝ) ^ 4 / (L : ℝ)) := by
    simp only [A₀, A₁, A₂]
    have hlam2 : (configLambda d) ^ 2 ≤ (Δ : ℝ) ^ 2 / 4 := by nlinarith
    have hlam3 : (configLambda d) ^ 3 ≤ (Δ : ℝ) ^ 3 / 8 := by nlinarith [sq_nonneg (configLambda d)]
    have hΔ14 : (Δ : ℝ) ≤ (Δ : ℝ) ^ 4 := by exact_mod_cast (hΔ2.trans (hΔ3.trans hΔ4))
    have hΔ24 : (Δ : ℝ) ^ 2 ≤ (Δ : ℝ) ^ 4 := by exact_mod_cast (hΔ3.trans hΔ4)
    have hΔ34 : (Δ : ℝ) ^ 3 ≤ (Δ : ℝ) ^ 4 := by exact_mod_cast hΔ4
    rw [show 1 + 140 * (Δ : ℝ) ^ 4 / (L : ℝ) +
        2 * (12 * (Δ : ℝ) ^ 2 + 32 * (configLambda d) ^ 2) / (L : ℝ) * configLambda d +
        8 / (L : ℝ) * ((configLambda d) ^ 2 + configLambda d) =
        1 + (140 * (Δ : ℝ) ^ 4 + 24 * (Δ : ℝ) ^ 2 * configLambda d +
          64 * (configLambda d) ^ 3 + 8 * (configLambda d) ^ 2 + 8 * configLambda d) / (L : ℝ)
        by ring,
      show 1 + 270 * ((Δ : ℝ) ^ 4 / (L : ℝ)) = 1 + (270 * (Δ : ℝ) ^ 4) / (L : ℝ) by ring]
    gcongr; nlinarith
  have h1 : A₀ * ∑ l ∈ Finset.range K₁, (configLambda d) ^ l / (l ! : ℝ) +
      A₁ * ∑ l ∈ Finset.range K₁, (l : ℝ) * (configLambda d) ^ l / (l ! : ℝ) +
      A₂ * ∑ l ∈ Finset.range K₁, (l : ℝ) ^ 2 * (configLambda d) ^ l / (l ! : ℝ) ≤
      (1 + 270 * ((Δ : ℝ) ^ 4 / (L : ℝ))) * Real.exp (configLambda d) := by
    have hA0nn : 0 ≤ A₀ := by positivity
    have hA1nn : 0 ≤ A₁ := by positivity
    have hA2nn : 0 ≤ A₂ := by positivity
    have henn : 0 ≤ Real.exp (configLambda d) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left hs0 hA0nn, mul_le_mul_of_nonneg_left hs1 hA1nn,
      mul_le_mul_of_nonneg_left hs2 hA2nn, mul_le_mul_of_nonneg_right hA_bound henn]
  have h1exp : 1 + 270 * ((Δ : ℝ) ^ 4 / (L : ℝ)) ≤
      Real.exp (270 * ((Δ : ℝ) ^ 4 / (L : ℝ))) := by
    linarith [Real.add_one_le_exp (270 * ((Δ : ℝ) ^ 4 / (L : ℝ)))]
  have hpre_nn : 0 ≤ (#(pairingClass d 0 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
  calc ∑ l ∈ Finset.range K₁, ∑ p ∈ Finset.range K₂,
          ∑ t ∈ Finset.range (p * Δ + 1), (#(pairingClass d l p t) : ℝ)
      ≤ (#(pairingClass d 0 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) *
          ((1 + 270 * ((Δ : ℝ) ^ 4 / (L : ℝ))) * Real.exp (configLambda d)) :=
        hsum_all.trans (mul_le_mul_of_nonneg_left h1 hpre_nn)
    _ ≤ (#(pairingClass d 0 0 0) : ℝ) * Real.exp ((configLambda d) ^ 2) *
          (Real.exp (270 * ((Δ : ℝ) ^ 4 / (L : ℝ))) * Real.exp (configLambda d)) := by gcongr
    _ = (#(pairingClass d 0 0 0) : ℝ) *
          Real.exp (configLambda d + (configLambda d) ^ 2 +
            270 * ((Δ : ℝ) ^ 4 / (L : ℝ))) := by
        rw [Real.exp_add, Real.exp_add]; ring

end SharpUpperBound

end SimpleGraph
