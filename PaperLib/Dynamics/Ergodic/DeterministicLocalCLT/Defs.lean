module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.InfinitePi

/-!
# Kosloff–Volný Coboundary Series Definitions and Convolution Weights

This module develops the foundational scale parameters, block-sequence specification, coboundary
series observable, and discrete convolution weight combinatorics for the Kosloff–Volný
construction of zero-mean `L²` integer-valued observables satisfying the lattice local central
limit theorem:

1. **Scale sequences**: the super-exponential delay sequence `kvScaleDelay k = 2 ^ (k ^ 2)`, the
   alternating dyadic/coprime step-length sequence `kvScaleStep k`, and the variance weights
   `kvScaleAlphaSq k` and `kvScaleAlpha k = √(kvScaleAlphaSq k)`.
2. **Block-sequence predicate and observable**: the independence and symmetric three-point law
   predicate `IsKVBlockSeq μ T fBar` on `{-1, 0, 1}`, the `k`-th coboundary term
   `kvCoboundaryTerm T fBar k`, the series observable `kvObservable T fBar`, and positive and
   negative witnesses on nontrivial spaces.
3. **Discrete convolution weights**: the closed-form rectangle diagonal count
   `kvConvWeight n p r = min (min (r + 1) (n + p - 1 - r)) (min n p)`, its fiberwise convolution
   identity on `Finset.range n ×ˢ Finset.range p`, and first-, second-, and fourth-moment bounds.

## Main definitions

* `PaperLib.Dynamics.kvScaleDelay`, `PaperLib.Dynamics.kvScaleStep`,
  `PaperLib.Dynamics.kvScaleAlphaSq`, `PaperLib.Dynamics.kvScaleAlpha`: scale parameters `d_k`,
  `p_k`, `α_k ^ 2`, and `α_k`.
* `PaperLib.Dynamics.IsKVBlockSeq`: joint independence and marginal law specification for a
  Kosloff–Volný block sequence `fBar : ℕ → X → ℤ`.
* `PaperLib.Dynamics.kvCoboundaryTerm`, `PaperLib.Dynamics.kvObservable`: single-scale
  coboundary sum `f_k` and series observable `f = ∑' k, f_k`.
* `PaperLib.Dynamics.kvConvWeight`: discrete convolution weights counting diagonal pairs in
  `Finset.range n ×ˢ Finset.range p`.

## Main results

* `PaperLib.Dynamics.kvScaleStep_two_mul_add_one`,
  `PaperLib.Dynamics.kvScaleStep_le_kvScaleDelay`, `PaperLib.Dynamics.kvScaleAlphaSq_le_quarter`,
  `PaperLib.Dynamics.inv_two_pow_four_mul_le_kvScaleAlphaSq`: dyadic comparison and amplitude
  bounds for the scale parameters.
* `PaperLib.Dynamics.isKVBlockSeq_of_measurePreserving`,
  `PaperLib.Dynamics.exists_isKVBlockSeq_nontrivial`,
  `PaperLib.Dynamics.not_isKVBlockSeq_const_zero`: measure-preserving characterization plus
  positive and negative witnesses on nontrivial and constant-zero systems.
* `PaperLib.Dynamics.sum_kvConvWeight`, `PaperLib.Dynamics.sum_kvConvWeight_sq_le`,
  `PaperLib.Dynamics.sum_kvConvWeight_pow_four_le`,
  `PaperLib.Dynamics.sub_mul_sq_le_sum_kvConvWeight_sq`: discrete convolution weight identities
  and moment bounds.

## References

* Z. Kosloff and D. Volný, *Local limit theorem in deterministic systems*,
  *Ann. Inst. H. Poincaré Probab. Statist.* **58** (2022), 548–566,
  doi:10.1214/21-AIHP1169.
* D. Volný, *Approximating martingales and the central limit theorem for strictly stationary
  processes*, *Stochastic Process. Appl.* **44** (1993), 41–74,
  doi:10.1016/0304-4149(93)90037-5.
* R. Burton and M. Denker, *On the central limit theorem for dynamical systems*,
  *Trans. Amer. Math. Soc.* **302** (1987), 715–726,
  doi:10.1090/S0002-9947-1987-0891642-6.
* K. Petersen, *Ergodic Theory*, Cambridge University Press, 1983,
  doi:10.1017/CBO9780511608728.
* Wen Huang, Song Shao, Xiangdong Ye, *A counterexample on polynomial multiple convergence
  without commutativity*, arXiv:2301.12409 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PaperLib.Dynamics

/-! ### Kosloff–Volný Scale Parameters -/

/-- The delay sequence `d_k = 2 ^ (k ^ 2)` in the Kosloff–Volný coboundary series construction. -/
def kvScaleDelay (k : ℕ) : ℕ := 2 ^ (k ^ 2)

theorem kvScaleDelay_def (k : ℕ) : kvScaleDelay k = 2 ^ (k ^ 2) := by
  rfl

@[simp, grind =]
theorem kvScaleDelay_zero : kvScaleDelay 0 = 1 := by
  simp [kvScaleDelay]

@[simp, grind =]
theorem kvScaleDelay_one : kvScaleDelay 1 = 2 := by
  simp [kvScaleDelay]

/-- Every delay parameter `kvScaleDelay k = 2 ^ (k ^ 2)` is strictly positive. -/
theorem kvScaleDelay_pos (k : ℕ) : 0 < kvScaleDelay k := by
  rw [kvScaleDelay_def]
  positivity

/-- The step-length sequence `p_k = 2 ^ k` for even `k` and `p_k = 2 ^ (k - 1) + 1` for odd `k`,
pairing consecutive even/odd scales into coprime step lengths `2 ^ (2m)` and `2 ^ (2m) + 1`. -/
def kvScaleStep (k : ℕ) : ℕ :=
  if Even k then 2 ^ k else 2 ^ (k - 1) + 1

theorem kvScaleStep_def (k : ℕ) :
    kvScaleStep k = if Even k then 2 ^ k else 2 ^ (k - 1) + 1 := by
  rfl

@[simp, grind =]
theorem kvScaleStep_zero : kvScaleStep 0 = 1 := by
  simp [kvScaleStep]

@[simp, grind =]
theorem kvScaleStep_one : kvScaleStep 1 = 2 := by
  simp [kvScaleStep]

/-- At even indices `k`, `kvScaleStep k = 2 ^ k`. -/
theorem kvScaleStep_of_even {k : ℕ} (hk : Even k) : kvScaleStep k = 2 ^ k := by
  simp [kvScaleStep, hk]

/-- At odd indices `k`, `kvScaleStep k = 2 ^ (k - 1) + 1`. -/
theorem kvScaleStep_of_not_even {k : ℕ} (hk : ¬ Even k) :
    kvScaleStep k = 2 ^ (k - 1) + 1 := by
  simp [kvScaleStep, hk]

/-- Consecutive even/odd step lengths satisfy
`kvScaleStep (2 * m + 1) = kvScaleStep (2 * m) + 1`. -/
theorem kvScaleStep_two_mul_add_one (m : ℕ) :
    kvScaleStep (2 * m + 1) = kvScaleStep (2 * m) + 1 := by
  have hodd : ¬ Even (2 * m + 1) := by
    rw [Nat.not_even_iff_odd]
    exact ⟨m, rfl⟩
  rw [kvScaleStep_of_not_even hodd, kvScaleStep_of_even ⟨m, by ring⟩]
  simp

/-- Lower dyadic bound `2 ^ (k - 1) ≤ kvScaleStep k` for all `k : ℕ`. -/
theorem two_pow_pred_le_kvScaleStep (k : ℕ) : 2 ^ (k - 1) ≤ kvScaleStep k := by
  by_cases h : Even k
  · rw [kvScaleStep_of_even h]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k 1)
  · rw [kvScaleStep_of_not_even h]
    exact Nat.le_succ _

/-- Upper dyadic bound `kvScaleStep k ≤ 2 ^ k` for `1 ≤ k`. -/
theorem kvScaleStep_le_two_pow {k : ℕ} (hk : 1 ≤ k) : kvScaleStep k ≤ 2 ^ k := by
  by_cases h : Even k
  · rw [kvScaleStep_of_even h]
  · rw [kvScaleStep_of_not_even h]
    have h2 : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
      rw [← two_mul, ← pow_succ', Nat.sub_add_cancel hk]
    have hp1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    omega

/-- For `1 ≤ k`, the step length satisfies `2 ≤ kvScaleStep k`. -/
theorem two_le_kvScaleStep {k : ℕ} (hk : 1 ≤ k) : 2 ≤ kvScaleStep k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp
  · exact (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ k - 1)).trans
      (two_pow_pred_le_kvScaleStep k)

/-- Every step length `kvScaleStep k` is strictly positive. -/
theorem kvScaleStep_pos (k : ℕ) : 0 < kvScaleStep k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact lt_of_lt_of_le (by norm_num) (two_le_kvScaleStep hk)

/-- For `1 ≤ k`, the step length never exceeds the delay: `kvScaleStep k ≤ kvScaleDelay k`. -/
theorem kvScaleStep_le_kvScaleDelay {k : ℕ} (hk : 1 ≤ k) :
    kvScaleStep k ≤ kvScaleDelay k := by
  rw [kvScaleDelay_def]
  exact (kvScaleStep_le_two_pow hk).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

/-- The squared amplitude weight
`α_k ^ 2 = (4 * k * (log (k + 1) / log 2) * p_k ^ 2)⁻¹` for `k ≥ 1`, and `0` at `k = 0`. -/
noncomputable def kvScaleAlphaSq (k : ℕ) : ℝ :=
  if k = 0 then 0
  else ((4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) * (kvScaleStep k : ℝ) ^ 2)⁻¹

theorem kvScaleAlphaSq_def (k : ℕ) :
    kvScaleAlphaSq k =
      if k = 0 then 0
      else ((4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) *
        (kvScaleStep k : ℝ) ^ 2)⁻¹ := by
  rfl

@[simp, grind =]
theorem kvScaleAlphaSq_zero : kvScaleAlphaSq 0 = 0 := by
  simp [kvScaleAlphaSq]

@[simp, grind =]
theorem kvScaleAlphaSq_one : kvScaleAlphaSq 1 = 1 / 16 := by
  have hlog : Real.log (2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [kvScaleAlphaSq_def]
  simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, kvScaleStep_one, Nat.cast_ofNat]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, div_self hlog]
  norm_num

/-- Formula for `kvScaleAlphaSq k` when `1 ≤ k`. -/
theorem kvScaleAlphaSq_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    kvScaleAlphaSq k =
      ((4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) *
        (kvScaleStep k : ℝ) ^ 2)⁻¹ := by
  have hkne : k ≠ 0 := by omega
  simp [kvScaleAlphaSq_def, hkne]

private lemma one_le_log_add_one_div_log_two {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ Real.log ((k : ℝ) + 1) / Real.log 2 := by
  rw [one_le_div (Real.log_pos (by norm_num))]
  exact Real.log_le_log (by norm_num) (by exact_mod_cast Nat.succ_le_succ hk)

/-- For `1 ≤ k`, `kvScaleAlphaSq k` is strictly positive. -/
theorem kvScaleAlphaSq_pos {k : ℕ} (hk : 1 ≤ k) : 0 < kvScaleAlphaSq k := by
  rw [kvScaleAlphaSq_of_one_le hk]
  have hp : (0 : ℝ) < kvScaleStep k := Nat.cast_pos.mpr (kvScaleStep_pos k)
  have hL : (0 : ℝ) < Real.log ((k : ℝ) + 1) / Real.log 2 :=
    lt_of_lt_of_le zero_lt_one (one_le_log_add_one_div_log_two hk)
  positivity

/-- For all `k : ℕ`, `0 ≤ kvScaleAlphaSq k`. -/
theorem kvScaleAlphaSq_nonneg (k : ℕ) : 0 ≤ kvScaleAlphaSq k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact (kvScaleAlphaSq_pos hk).le

/-- Uniform upper bound `kvScaleAlphaSq k ≤ 1 / 4` for all `k : ℕ`. -/
theorem kvScaleAlphaSq_le_quarter (k : ℕ) : kvScaleAlphaSq k ≤ 1 / 4 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · rw [kvScaleAlphaSq_of_one_le hk]
    have hp : (2 : ℝ) ≤ kvScaleStep k := by exact_mod_cast two_le_kvScaleStep hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hL := one_le_log_add_one_div_log_two hk
    have hp2 : (4 : ℝ) ≤ (kvScaleStep k : ℝ) ^ 2 := by nlinarith
    have h4k : (4 : ℝ) ≤ (4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) := by nlinarith
    have hden : (16 : ℝ) ≤
        (4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) * (kvScaleStep k : ℝ) ^ 2 := by
      nlinarith
    have hinv : ((4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) *
        (kvScaleStep k : ℝ) ^ 2)⁻¹ ≤ (16 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hden
    linarith

/-- Exponential lower bound `((2 : ℝ) ^ (4 * k))⁻¹ ≤ kvScaleAlphaSq k` for `1 ≤ k`. -/
theorem inv_two_pow_four_mul_le_kvScaleAlphaSq {k : ℕ} (hk : 1 ≤ k) :
    ((2 : ℝ) ^ (4 * k))⁻¹ ≤ kvScaleAlphaSq k := by
  have h2k_nat : 2 * k ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have h2m : 2 ≤ 2 ^ m :=
        (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) hm)
      rw [pow_succ']
      omega
  have h2k : 2 * (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h2k_nat
  have hp_le : (kvScaleStep k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast kvScaleStep_le_two_pow hk
  have hlog_le : Real.log ((k : ℝ) + 1) / Real.log 2 ≤ (k : ℝ) := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num)), ← Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast]
    have hk1_le : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
    exact Real.log_le_log (by positivity) (by exact_mod_cast hk1_le)
  have hden_pos : 0 < (4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) *
      (kvScaleStep k : ℝ) ^ 2 := by
    have hp0 : (0 : ℝ) < kvScaleStep k := Nat.cast_pos.mpr (kvScaleStep_pos k)
    have hl0 : (0 : ℝ) < Real.log ((k : ℝ) + 1) / Real.log 2 :=
      lt_of_lt_of_le zero_lt_one (one_le_log_add_one_div_log_two hk)
    positivity
  have h4k_le : (4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) ≤
      (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    calc (4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2)
        ≤ (4 : ℝ) * (k : ℝ) * (k : ℝ) := by gcongr
      _ = (2 * (k : ℝ)) * (2 * (k : ℝ)) := by ring
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := by gcongr
  have hden_le : (4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) *
      (kvScaleStep k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (4 * k) := by
    calc (4 : ℝ) * (k : ℝ) * (Real.log ((k : ℝ) + 1) / Real.log 2) * (kvScaleStep k : ℝ) ^ 2
        ≤ ((2 : ℝ) ^ k * (2 : ℝ) ^ k) * ((2 : ℝ) ^ k) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ (4 * k) := by
        rw [← pow_add, ← pow_mul, ← pow_add]
        congr 1
        ring
  rw [kvScaleAlphaSq_of_one_le hk]
  exact inv_anti₀ hden_pos hden_le

/-- Cancellation identity `kvScaleAlphaSq k * (kvScaleStep k) ^ 2 = log 2 / (4 * k * log (k + 1))`
for `1 ≤ k`. -/
theorem kvScaleAlphaSq_mul_step_sq {k : ℕ} (hk : 1 ≤ k) :
    kvScaleAlphaSq k * (kvScaleStep k : ℝ) ^ 2 =
      Real.log 2 / (4 * (k : ℝ) * Real.log ((k : ℝ) + 1)) := by
  rw [kvScaleAlphaSq_of_one_le hk]
  have hp_ne : (kvScaleStep k : ℝ) ≠ 0 := by exact_mod_cast (kvScaleStep_pos k).ne'
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogk_ne : Real.log ((k : ℝ) + 1) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))).ne'
  field_simp [hp_ne, hk_ne, hlog2_ne, hlogk_ne]

/-- The amplitude weight `α_k = √(α_k ^ 2)` in the Kosloff–Volný construction. -/
noncomputable def kvScaleAlpha (k : ℕ) : ℝ :=
  Real.sqrt (kvScaleAlphaSq k)

theorem kvScaleAlpha_def (k : ℕ) : kvScaleAlpha k = Real.sqrt (kvScaleAlphaSq k) := by
  rfl

@[simp, grind =]
theorem kvScaleAlpha_zero : kvScaleAlpha 0 = 0 := by
  rw [kvScaleAlpha_def, kvScaleAlphaSq_zero, Real.sqrt_zero]

@[simp, grind =]
theorem kvScaleAlpha_sq (k : ℕ) : kvScaleAlpha k ^ 2 = kvScaleAlphaSq k := by
  rw [kvScaleAlpha_def]
  exact Real.sq_sqrt (kvScaleAlphaSq_nonneg k)

/-- For all `k : ℕ`, `0 ≤ kvScaleAlpha k`. -/
theorem kvScaleAlpha_nonneg (k : ℕ) : 0 ≤ kvScaleAlpha k := by
  rw [kvScaleAlpha_def]
  exact Real.sqrt_nonneg _

/-- For `1 ≤ k`, `0 < kvScaleAlpha k`. -/
theorem kvScaleAlpha_pos {k : ℕ} (hk : 1 ≤ k) : 0 < kvScaleAlpha k := by
  rw [kvScaleAlpha_def]
  exact Real.sqrt_pos.mpr (kvScaleAlphaSq_pos hk)

/-! ### Block-Sequence Specification and Coboundary Observable -/

/-- A sequence of `{-1, 0, 1}`-valued observables `fBar : ℕ → X → ℤ` is a Kosloff–Volný block
sequence for `(X, μ, T)` if for every `k ≥ 1`, the iterates `(fBar k ∘ T^[j])_{0 ≤ j ≤ 2 d_k + p_k}`
are measurable, mutually independent with symmetric three-point law
`(α_k ^ 2 / 2, 1 - α_k ^ 2, α_k ^ 2 / 2)` on `{-1, 0, 1}`, and for `k ≥ 2` the `k`-th block is
independent of `(fBar l ∘ T^[j])_{1 ≤ l < k, 0 ≤ j ≤ 2 d_k + p_k}`. -/
def IsKVBlockSeq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : X → X) (fBar : ℕ → X → ℤ) : Prop :=
  (∀ k, 1 ≤ k → Measurable (fBar k)) ∧
  (∀ k, 1 ≤ k → ∀ x, fBar k x ∈ ({-1, 0, 1} : Set ℤ)) ∧
  (∀ k, 1 ≤ k → iIndepFun (fun j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1) ↦
      fBar k ∘ T^[j.val]) μ) ∧
  (∀ k, 1 ≤ k → ∀ j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1),
    μ.real {x | fBar k (T^[j.val] x) = 1} = kvScaleAlphaSq k / 2 ∧
    μ.real {x | fBar k (T^[j.val] x) = -1} = kvScaleAlphaSq k / 2 ∧
    μ.real {x | fBar k (T^[j.val] x) = 0} = 1 - kvScaleAlphaSq k) ∧
  (∀ k, 2 ≤ k → IndepFun
    (fun x (j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1)) ↦ fBar k (T^[j.val] x))
    (fun x (p : {l : ℕ // 1 ≤ l ∧ l < k} ×
        Fin (2 * kvScaleDelay k + kvScaleStep k + 1)) ↦
      fBar p.1.val (T^[p.2.val] x)) μ)

theorem isKVBlockSeq_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : X → X) (fBar : ℕ → X → ℤ) :
    IsKVBlockSeq μ T fBar =
      ((∀ k, 1 ≤ k → Measurable (fBar k)) ∧
      (∀ k, 1 ≤ k → ∀ x, fBar k x ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ k, 1 ≤ k → iIndepFun (fun j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1) ↦
          fBar k ∘ T^[j.val]) μ) ∧
      (∀ k, 1 ≤ k → ∀ j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1),
        μ.real {x | fBar k (T^[j.val] x) = 1} = kvScaleAlphaSq k / 2 ∧
        μ.real {x | fBar k (T^[j.val] x) = -1} = kvScaleAlphaSq k / 2 ∧
        μ.real {x | fBar k (T^[j.val] x) = 0} = 1 - kvScaleAlphaSq k) ∧
      (∀ k, 2 ≤ k → IndepFun
        (fun x (j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1)) ↦ fBar k (T^[j.val] x))
        (fun x (p : {l : ℕ // 1 ≤ l ∧ l < k} ×
            Fin (2 * kvScaleDelay k + kvScaleStep k + 1)) ↦
          fBar p.1.val (T^[p.2.val] x)) μ)) := by
  rfl

@[grind =]
theorem isKVBlockSeq_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : X → X) (fBar : ℕ → X → ℤ) :
    IsKVBlockSeq μ T fBar ↔
      (∀ k, 1 ≤ k → Measurable (fBar k)) ∧
      (∀ k, 1 ≤ k → ∀ x, fBar k x ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ k, 1 ≤ k → iIndepFun (fun j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1) ↦
          fBar k ∘ T^[j.val]) μ) ∧
      (∀ k, 1 ≤ k → ∀ j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1),
        μ.real {x | fBar k (T^[j.val] x) = 1} = kvScaleAlphaSq k / 2 ∧
        μ.real {x | fBar k (T^[j.val] x) = -1} = kvScaleAlphaSq k / 2 ∧
        μ.real {x | fBar k (T^[j.val] x) = 0} = 1 - kvScaleAlphaSq k) ∧
      (∀ k, 2 ≤ k → IndepFun
        (fun x (j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1)) ↦ fBar k (T^[j.val] x))
        (fun x (p : {l : ℕ // 1 ≤ l ∧ l < k} ×
            Fin (2 * kvScaleDelay k + kvScaleStep k + 1)) ↦
          fBar p.1.val (T^[p.2.val] x)) μ) := by
  rfl

/-- Measurability projection for `IsKVBlockSeq`. -/
theorem IsKVBlockSeq.measurable_fBar {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} {fBar : ℕ → X → ℤ}
    (h : IsKVBlockSeq μ T fBar) : ∀ k, 1 ≤ k → Measurable (fBar k) := by
  exact h.1

/-- Range projection `fBar k x ∈ {-1, 0, 1}` for `IsKVBlockSeq`. -/
theorem IsKVBlockSeq.mem_range_fBar {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} {fBar : ℕ → X → ℤ}
    (h : IsKVBlockSeq μ T fBar) : ∀ k, 1 ≤ k → ∀ x, fBar k x ∈ ({-1, 0, 1} : Set ℤ) := by
  exact h.2.1

/-- Within-scale mutual independence projection for `IsKVBlockSeq`. -/
theorem IsKVBlockSeq.iIndepFun_iterate {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} {fBar : ℕ → X → ℤ}
    (h : IsKVBlockSeq μ T fBar) :
    ∀ k, 1 ≤ k → iIndepFun (fun j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1) ↦
        fBar k ∘ T^[j.val]) μ := by
  exact h.2.2.1

/-- Marginal symmetric three-point law projection for `IsKVBlockSeq`. -/
theorem IsKVBlockSeq.measureReal_iterate {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} {fBar : ℕ → X → ℤ}
    (h : IsKVBlockSeq μ T fBar) :
    ∀ k, 1 ≤ k → ∀ j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1),
      μ.real {x | fBar k (T^[j.val] x) = 1} = kvScaleAlphaSq k / 2 ∧
      μ.real {x | fBar k (T^[j.val] x) = -1} = kvScaleAlphaSq k / 2 ∧
      μ.real {x | fBar k (T^[j.val] x) = 0} = 1 - kvScaleAlphaSq k := by
  exact h.2.2.2.1

/-- Cross-scale independence from earlier blocks `1 ≤ l < k` for `IsKVBlockSeq`. -/
theorem IsKVBlockSeq.indepFun_past {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} {fBar : ℕ → X → ℤ}
    (h : IsKVBlockSeq μ T fBar) :
    ∀ k, 2 ≤ k → IndepFun
      (fun x (j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1)) ↦ fBar k (T^[j.val] x))
      (fun x (p : {l : ℕ // 1 ≤ l ∧ l < k} ×
          Fin (2 * kvScaleDelay k + kvScaleStep k + 1)) ↦
        fBar p.1.val (T^[p.2.val] x)) μ := by
  exact h.2.2.2.2

/-- Under a measure-preserving map `T`, checking the symmetric three-point marginal law at
iterate `0` suffices for all iterates in `IsKVBlockSeq`. -/
theorem isKVBlockSeq_of_measurePreserving {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} {fBar : ℕ → X → ℤ} (hT : MeasurePreserving T μ μ)
    (hmeas : ∀ k, 1 ≤ k → Measurable (fBar k))
    (hrange : ∀ k, 1 ≤ k → ∀ x, fBar k x ∈ ({-1, 0, 1} : Set ℤ))
    (hiindep : ∀ k, 1 ≤ k → iIndepFun
      (fun j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1) ↦ fBar k ∘ T^[j.val]) μ)
    (hmarg : ∀ k, 1 ≤ k → μ.real {x | fBar k x = 1} = kvScaleAlphaSq k / 2 ∧
      μ.real {x | fBar k x = -1} = kvScaleAlphaSq k / 2 ∧
      μ.real {x | fBar k x = 0} = 1 - kvScaleAlphaSq k)
    (hindep : ∀ k, 2 ≤ k → IndepFun
      (fun x (j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1)) ↦ fBar k (T^[j.val] x))
      (fun x (p : {l : ℕ // 1 ≤ l ∧ l < k} ×
          Fin (2 * kvScaleDelay k + kvScaleStep k + 1)) ↦ fBar p.1.val (T^[p.2.val] x)) μ) :
    IsKVBlockSeq μ T fBar := by
  refine ⟨hmeas, hrange, hiindep, fun k hk j ↦ ?_, hindep⟩
  have hpre : ∀ c : ℤ, μ.real {x | fBar k (T^[j.val] x) = c} = μ.real {x | fBar k x = c} :=
    fun c ↦ by
      have hs : MeasurableSet {x | fBar k x = c} := (hmeas k hk) (measurableSet_singleton c)
      rw [Measure.real_def, Measure.real_def,
        show {x | fBar k (T^[j.val] x) = c} = T^[j.val] ⁻¹' {x | fBar k x = c} from rfl,
        (hT.iterate j.val).measure_preimage hs.nullMeasurableSet]
  simpa [hpre] using hmarg k hk

/-- The `k`-th coboundary term
`f_k(x) = ∑ j ∈ Finset.range p_k, (fBar k (T^[j] x) - fBar k (T^[j + d_k] x))` for `k ≥ 1`,
and `0` at `k = 0`. -/
def kvCoboundaryTerm {X : Type*} (T : X → X) (fBar : ℕ → X → ℤ) (k : ℕ) (x : X) : ℤ :=
  if k = 0 then 0
  else ∑ j ∈ Finset.range (kvScaleStep k),
    (fBar k (T^[j] x) - fBar k (T^[j + kvScaleDelay k] x))

theorem kvCoboundaryTerm_def {X : Type*} (T : X → X) (fBar : ℕ → X → ℤ) (k : ℕ) (x : X) :
    kvCoboundaryTerm T fBar k x =
      if k = 0 then 0
      else ∑ j ∈ Finset.range (kvScaleStep k),
        (fBar k (T^[j] x) - fBar k (T^[j + kvScaleDelay k] x)) := by
  rfl

@[simp, grind =]
theorem kvCoboundaryTerm_zero {X : Type*} (T : X → X) (fBar : ℕ → X → ℤ) (x : X) :
    kvCoboundaryTerm T fBar 0 x = 0 := by
  simp [kvCoboundaryTerm]

/-- Formula for `kvCoboundaryTerm T fBar k x` when `1 ≤ k`. -/
theorem kvCoboundaryTerm_of_one_le {X : Type*} (T : X → X) (fBar : ℕ → X → ℤ)
    {k : ℕ} (hk : 1 ≤ k) (x : X) :
    kvCoboundaryTerm T fBar k x =
      ∑ j ∈ Finset.range (kvScaleStep k),
        (fBar k (T^[j] x) - fBar k (T^[j + kvScaleDelay k] x)) := by
  have hkne : k ≠ 0 := by omega
  simp [kvCoboundaryTerm_def, hkne]

/-- The Kosloff–Volný integer-valued coboundary series observable `f(x) = ∑' k, f_k(x)`. -/
noncomputable def kvObservable {X : Type*} (T : X → X) (fBar : ℕ → X → ℤ) (x : X) : ℤ :=
  ∑' k : ℕ, kvCoboundaryTerm T fBar k x

theorem kvObservable_def {X : Type*} (T : X → X) (fBar : ℕ → X → ℤ) (x : X) :
    kvObservable T fBar x = ∑' k : ℕ, kvCoboundaryTerm T fBar k x := by
  rfl

/-! ### Positive and Negative Witnesses -/

private noncomputable def kvWitnessCoordLaw (k : ℕ) : Measure (Fin 3) :=
  if k = 0 then Measure.dirac (1 : Fin 3)
  else
    ENNReal.ofReal (kvScaleAlphaSq k / 2) • Measure.dirac (0 : Fin 3) +
    ENNReal.ofReal (1 - kvScaleAlphaSq k) • Measure.dirac (1 : Fin 3) +
    ENNReal.ofReal (kvScaleAlphaSq k / 2) • Measure.dirac (2 : Fin 3)

private lemma isProbabilityMeasure_kvWitnessCoordLaw (k : ℕ) :
    IsProbabilityMeasure (kvWitnessCoordLaw k) := by
  refine ⟨?_⟩
  unfold kvWitnessCoordLaw
  split_ifs with hk
  · simp
  · have h0 : 0 ≤ kvScaleAlphaSq k / 2 := by linarith [kvScaleAlphaSq_nonneg k]
    have h1 : 0 ≤ 1 - kvScaleAlphaSq k := by linarith [kvScaleAlphaSq_le_quarter k]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (by linarith) h0,
      show kvScaleAlphaSq k / 2 + (1 - kvScaleAlphaSq k) +
        kvScaleAlphaSq k / 2 = 1 by ring, ENNReal.ofReal_one]

private def kvWitnessFin3ToInt : Fin 3 → ℤ
  | 0 => -1
  | 1 => 0
  | 2 => 1

/-- Positive witness: there exists a `[Nontrivial]` probability-preserving system `(X, μ, T)`
admitting a Kosloff–Volný block sequence `fBar`, realized on the product shift space
`(ℕ × ℤ) → Fin 3`. -/
theorem exists_isKVBlockSeq_nontrivial :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : Nontrivial X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (T : X → X) (fBar : ℕ → X → ℤ),
      MeasurePreserving T μ μ ∧ IsKVBlockSeq μ T fBar := by
  let X := (ℕ × ℤ) → Fin 3
  have : ∀ p : ℕ × ℤ, IsProbabilityMeasure (kvWitnessCoordLaw p.1) := fun p ↦
    isProbabilityMeasure_kvWitnessCoordLaw p.1
  let μ : Measure X := Measure.infinitePi (fun p : ℕ × ℤ ↦ kvWitnessCoordLaw p.1)
  have hNontriv : Nontrivial X :=
    ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by
      have h0 := congr_fun h (0, 0)
      norm_num at h0⟩⟩
  let e : (ℕ × ℤ) ≃ (ℕ × ℤ) := Equiv.prodCongr (Equiv.refl ℕ) (Equiv.addRight (1 : ℤ))
  let T : X → X := fun ω p ↦ ω (e p)
  have hT_mp : MeasurePreserving T μ μ := by
    refine ⟨Measurable.of_eval fun p ↦ measurable_pi_apply (e p), ?_⟩
    have hpi := Measure.infinitePi_map_piCongrLeft
      (μ := fun p : ℕ × ℤ ↦ kvWitnessCoordLaw p.1) e.symm
    have hfun : (MeasurableEquiv.piCongrLeft (fun _ : ℕ × ℤ ↦ Fin 3) e.symm : X → X) = T := by
      funext ω p
      simp [T, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hlaw : (fun p : ℕ × ℤ ↦ kvWitnessCoordLaw (e.symm p).1) =
        fun p : ℕ × ℤ ↦ kvWitnessCoordLaw p.1 := by
      funext p
      simp [e]
    rwa [hfun, hlaw] at hpi
  have hT_iter : ∀ n (ω : X) (p : ℕ × ℤ), T^[n] ω p = ω (p.1, p.2 + (n : ℤ)) := fun n ↦ by
    induction n with
    | zero => intro ω p; simp
    | succ n ih =>
      intro ω p
      rw [Function.iterate_succ_apply']
      change T^[n] ω (p.1, p.2 + 1) = ω (p.1, p.2 + (n + 1 : ℕ))
      rw [ih]
      congr 1
      push_cast
      ring_nf
  let fBar : ℕ → X → ℤ := fun k ω ↦ kvWitnessFin3ToInt (ω (k, 0))
  have hcoord : iIndepFun (fun p : ℕ × ℤ ↦ fun ω : X ↦ ω p) μ :=
    iIndepFun_infinitePi (P := fun p : ℕ × ℤ ↦ kvWitnessCoordLaw p.1) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id)
  refine ⟨X, inferInstance, hNontriv, μ, inferInstance, T, fBar, hT_mp,
    isKVBlockSeq_of_measurePreserving hT_mp
      (fun k _ ↦ (Measurable.of_discrete (f := kvWitnessFin3ToInt)).comp
        (measurable_pi_apply (k, 0)))
      (fun k _ ω ↦ by
        dsimp only [fBar]
        generalize ω (k, 0) = b
        fin_cases b <;> simp [kvWitnessFin3ToInt])
      ?_ ?_ ?_⟩
  · intro k _
    have hinj : Function.Injective
        (fun j : Fin (2 * kvScaleDelay k + kvScaleStep k + 1) ↦ (k, (j.val : ℤ))) :=
      fun a b hab ↦ Fin.ext (Int.ofNat.inj (congr_arg Prod.snd hab))
    exact ((hcoord.precomp hinj).comp (fun _ ↦ kvWitnessFin3ToInt)
      (fun _ ↦ Measurable.of_discrete)).congr fun j ↦
        ae_of_all μ fun ω ↦ by simp [fBar, hT_iter]
  · intro k hk
    have heval := Measure.infinitePi_map_eval (fun p : ℕ × ℤ ↦ kvWitnessCoordLaw p.1) (k, 0)
    have hval : ∀ (a : Fin 3) (c : ℤ), (∀ b : Fin 3, kvWitnessFin3ToInt b = c ↔ b = a) →
        μ.real {ω : X | fBar k ω = c} = (kvWitnessCoordLaw k).real {a} := fun a c hiff ↦ by
      rw [show {ω : X | fBar k ω = c} = (fun ω : X ↦ ω (k, 0)) ⁻¹' {a} from
          Set.ext fun ω ↦ hiff (ω (k, 0)),
        Measure.real_def, Measure.real_def, ← heval,
        Measure.map_apply (measurable_pi_apply (k, 0)) (measurableSet_singleton a)]
    have ha0 : 0 ≤ kvScaleAlphaSq k / 2 := by linarith [kvScaleAlphaSq_nonneg k]
    have ha1 : 0 ≤ 1 - kvScaleAlphaSq k := by linarith [kvScaleAlphaSq_le_quarter k]
    have hkne : k ≠ 0 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hval 2 1 (fun b ↦ by fin_cases b <;> decide), Measure.real_def, kvWitnessCoordLaw]
      simp [hkne, ENNReal.toReal_ofReal ha0]
    · rw [hval 0 (-1) (fun b ↦ by fin_cases b <;> decide), Measure.real_def, kvWitnessCoordLaw]
      simp [hkne, ENNReal.toReal_ofReal ha0]
    · rw [hval 1 0 (fun b ↦ by fin_cases b <;> decide), Measure.real_def, kvWitnessCoordLaw]
      simp [hkne, ENNReal.toReal_ofReal ha1]
  · intro k _
    let N := 2 * kvScaleDelay k + kvScaleStep k + 1
    let S : Set (ℕ × ℤ) := {p | p.1 = k}
    let R : Set (ℕ × ℤ) := {p | 1 ≤ p.1 ∧ p.1 < k}
    have hdisj : Disjoint S R := Set.disjoint_left.mpr fun p hS hR ↦ by
      simp only [S, R, Set.mem_ofPred_eq] at hS hR
      omega
    have hind := hcoord.indepFun_set S R hdisj (fun p ↦ measurable_pi_apply p)
    let φ : (S → Fin 3) → (Fin N → ℤ) := fun g j ↦ kvWitnessFin3ToInt (g ⟨(k, (j.val : ℤ)), rfl⟩)
    let ψ : (R → Fin 3) → (({l : ℕ // 1 ≤ l ∧ l < k} × Fin N) → ℤ) := fun g p ↦
      kvWitnessFin3ToInt (g ⟨(p.1.val, (p.2.val : ℤ)), p.1.property⟩)
    have hφ : Measurable φ :=
      Measurable.of_eval fun _ ↦
        (Measurable.of_discrete (f := kvWitnessFin3ToInt)).comp (measurable_pi_apply _)
    have hψ : Measurable ψ :=
      Measurable.of_eval fun _ ↦
        (Measurable.of_discrete (f := kvWitnessFin3ToInt)).comp (measurable_pi_apply _)
    exact (hind.comp hφ hψ).congr
      (ae_of_all μ fun ω ↦ by funext j; simp [φ, fBar, hT_iter])
      (ae_of_all μ fun ω ↦ by funext p; simp [ψ, fBar, hT_iter])

/-- Negative witness: on any measurable space `(X, μ)` and map `T : X → X` (in particular on any
`[Nontrivial]` probability space), the identically zero sequence fails `IsKVBlockSeq` because
`μ.real {x | 0 = 1} = 0 ≠ kvScaleAlphaSq 1 / 2`. -/
theorem not_isKVBlockSeq_const_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : X → X) :
    ¬ IsKVBlockSeq μ T (fun _ _ ↦ (0 : ℤ)) := by
  intro h
  have hmarg := (h.measureReal_iterate 1 le_rfl ⟨0, by positivity⟩).1
  rw [show {_x : X | (0 : ℤ) = 1} = ∅ by ext; simp, Measure.real_def, measure_empty,
    ENNReal.toReal_zero, kvScaleAlphaSq_one] at hmarg
  norm_num at hmarg

/-! ### Discrete Convolution Weights -/

/-- Discrete convolution weight `kvConvWeight n p r = min (min (r + 1) (n + p - 1 - r)) (min n p)`,
counting pairs `(m, j) ∈ Finset.range n ×ˢ Finset.range p` with `m + j = r`. -/
def kvConvWeight (n p r : ℕ) : ℕ :=
  min (min (r + 1) (n + p - 1 - r)) (min n p)

theorem kvConvWeight_def (n p r : ℕ) :
    kvConvWeight n p r = min (min (r + 1) (n + p - 1 - r)) (min n p) := by
  rfl

/-- Upper bound `kvConvWeight n p r ≤ n`. -/
theorem kvConvWeight_le_left (n p r : ℕ) : kvConvWeight n p r ≤ n := by
  rw [kvConvWeight_def]
  omega

/-- Upper bound `kvConvWeight n p r ≤ p`. -/
theorem kvConvWeight_le_right (n p r : ℕ) : kvConvWeight n p r ≤ p := by
  rw [kvConvWeight_def]
  omega

/-- Plateau identity `kvConvWeight n p r = p` on the interior range `p - 1 ≤ r < n`. -/
theorem kvConvWeight_eq_right {n p r : ℕ} (hp : p - 1 ≤ r) (hr : r < n) :
    kvConvWeight n p r = p := by
  rw [kvConvWeight_def]
  omega

/-- Combinatorial characterization of `kvConvWeight n p r` as the cardinality of the diagonal
fiber `{(m, j) ∈ Finset.range n ×ˢ Finset.range p | m + j = r}`. -/
theorem kvConvWeight_eq_card_filter (n p r : ℕ) :
    kvConvWeight n p r =
      ((Finset.range n ×ˢ Finset.range p).filter (fun q ↦ q.1 + q.2 = r)).card := by
  rw [kvConvWeight_def]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · symm
    refine (Finset.card_bij (t := Finset.Ico (r + 1 - p) (min n (r + 1))) (fun q _ ↦ q.1)
      (fun q hq ↦ ?_)
      (fun a ha b hb hEq ↦ Prod.ext hEq ?_)
      (fun m hm ↦ ?_)).trans ?_
    · rcases Finset.mem_filter.mp hq with ⟨hprod, hsum⟩
      rcases Finset.mem_product.mp hprod with ⟨hm, hj⟩
      rw [Finset.mem_range] at hm hj
      rw [Finset.mem_Ico]
      omega
    · have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      omega
    · rw [Finset.mem_Ico] at hm
      refine ⟨(m, r - m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
    · rw [Nat.card_Ico]
      omega

/-- Fiberwise grouping of a double sum over `Finset.range n ×ˢ Finset.range p` by `m + j = r`. -/
theorem sum_kvConvWeight_nsmul {M : Type*} [AddCommMonoid M] {n p : ℕ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (h : ℕ → M) :
    ∑ m ∈ Finset.range n, ∑ j ∈ Finset.range p, h (m + j) =
      ∑ r ∈ Finset.range (n + p - 1), kvConvWeight n p r • h r := by
  rw [← Finset.sum_product']
  have hmaps : ∀ q ∈ Finset.range n ×ˢ Finset.range p, q.1 + q.2 ∈ Finset.range (n + p - 1) := by
    intro q hq
    rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
    rw [Finset.mem_range] at *
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ h r) fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2],
    Finset.sum_const, ← kvConvWeight_eq_card_filter]

/-- Total mass identity `∑ r ∈ Finset.range (n + p - 1), kvConvWeight n p r = n * p`
for `1 ≤ n` and `1 ≤ p`. -/
theorem sum_kvConvWeight {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ∑ r ∈ Finset.range (n + p - 1), kvConvWeight n p r = n * p := by
  simpa using (sum_kvConvWeight_nsmul hn hp (fun _ ↦ (1 : ℕ))).symm

/-- Second-moment upper bound
`∑ r ∈ Finset.range (n + p - 1), (kvConvWeight n p r) ^ 2 ≤ min n p * (n * p)`. -/
theorem sum_kvConvWeight_sq_le {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ∑ r ∈ Finset.range (n + p - 1), (kvConvWeight n p r) ^ 2 ≤ min n p * (n * p) := by
  refine (Finset.sum_le_sum fun r _ ↦ ?_).trans_eq
    (by rw [← Finset.mul_sum, sum_kvConvWeight hn hp])
  rw [sq]
  exact Nat.mul_le_mul_right _ (le_min (kvConvWeight_le_left n p r) (kvConvWeight_le_right n p r))

/-- Fourth-moment upper bound
`∑ r ∈ Finset.range (n + p - 1), (kvConvWeight n p r) ^ 4 ≤ n * p ^ 4`. -/
theorem sum_kvConvWeight_pow_four_le {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    ∑ r ∈ Finset.range (n + p - 1), (kvConvWeight n p r) ^ 4 ≤ n * p ^ 4 := by
  refine (Finset.sum_le_sum (g := fun r ↦ p ^ 3 * kvConvWeight n p r) fun r _ ↦ ?_).trans_eq
    (by rw [← Finset.mul_sum, sum_kvConvWeight hn hp]; ring)
  rw [show kvConvWeight n p r ^ 4 = kvConvWeight n p r ^ 3 * kvConvWeight n p r by ring]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (kvConvWeight_le_right n p r) 3)

/-- Second-moment lower bound
`(n - p) * p ^ 2 ≤ ∑ r ∈ Finset.range (n + p - 1), (kvConvWeight n p r) ^ 2` for `1 ≤ p ≤ n`. -/
theorem sub_mul_sq_le_sum_kvConvWeight_sq {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    (n - p) * p ^ 2 ≤ ∑ r ∈ Finset.range (n + p - 1), (kvConvWeight n p r) ^ 2 := by
  have hsub : Finset.Ico (p - 1) n ⊆ Finset.range (n + p - 1) := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr
    rw [Finset.mem_range]
    omega
  calc (n - p) * p ^ 2
      ≤ (n - (p - 1)) * p ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = ∑ r ∈ Finset.Ico (p - 1) n, (kvConvWeight n p r) ^ 2 := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ p ^ 2) fun r hr ↦ by
          rw [kvConvWeight_eq_right (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2],
          Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    _ ≤ ∑ r ∈ Finset.range (n + p - 1), (kvConvWeight n p r) ^ 2 :=
        Finset.sum_le_sum_of_subset hsub

end PaperLib.Dynamics
