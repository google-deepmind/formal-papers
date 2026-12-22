module

public import PaperLib.Probability.Control.WeightedSupSpace
public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import PaperLib.Probability.StochasticApproximation.StepSize

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Algorithmic Damping Kernels, Weighted Sup-Space Geometry, and Unichain Poisson Potentials

Deterministic algorithmic-clock damping products, finite-dimensional weighted supremum spaces, and
Lipschitz regularity of shifted fundamental matrix Poisson potentials for parametric unichain
Markov chains:

1. **Algorithmic damping kernels (`ProbabilityTheory.saDamping`, `ProbabilityTheory.saPolyScale`)**:
   backward products `χ(n, m) = ∏ k ∈ Finset.Ico m (n + 1), (1 - a k)`, monotonicity and unit-sum
   telescoping bounds `∑ k ∈ Finset.Icc n₀ m, χ(m, k + 1) * a k ≤ 1`, polynomial kernel bounds
   `χ(n, m + 1) * a m ≤ d₃ * 2 ^ d₁ * β_{n₀}(n)` under `d₁ / k ≤ a k ≤ d₃ / k ^ d₂`, and
   convexity-based exponential damping sums `∑ m ∈ Finset.Icc n₀ n, a m * exp(-(1 - α) b_{n₀}(m))`.
2. **Weighted supremum space geometry (`ProbabilityTheory.WeightedSupFun.instFiniteDimensional`)**:
   canonical linear equivalence between `WeightedSupFun ι v` and `ι → ℝ` on finite index types
   `ι`, inducing `FiniteDimensional ℝ`, `ProperSpace`, `SecondCountableTopology`, and compact
   closed balls, together with the all-ones vector `saOneVec` and norm constant `saKappa = ‖1‖_v`.
3. **Unichain Poisson potentials (`ProbabilityTheory.shiftedFundMatrix`)**:
   shifted fundamental matrix `(1 - Q + eeᵀ)⁻¹` for finite unichain stochastic matrices `Q`,
   continuity of `Q ↦ shiftedFundMatrix Q` on unichain matrices via Cramer's adjugate formula, and
   uniform boundedness and Lipschitz regularity on closed balls for parametric unichain families.

## Main declarations

* `ProbabilityTheory.saDamping`, `ProbabilityTheory.saPolyScale`,
  `ProbabilityTheory.saDamping_add_sum_saDamping_mul`,
  `ProbabilityTheory.sum_saDamping_mul_le_one`, `ProbabilityTheory.sum_saDamping_mul_one_sub_le`,
  `ProbabilityTheory.saDamping_le_exp_neg_sum`, `ProbabilityTheory.saDamping_le_rpow_div`,
  `ProbabilityTheory.saDamping_mul_le_saPolyScale`, `ProbabilityTheory.saPolyScale_le_mul_succ`,
  `ProbabilityTheory.sum_mul_exp_neg_stepClock_le`.
* `ProbabilityTheory.WeightedSupFun.toFunLinearEquiv`,
  `ProbabilityTheory.WeightedSupFun.instFiniteDimensional`,
  `ProbabilityTheory.saOneVec`, `ProbabilityTheory.saKappa`, `ProbabilityTheory.saKappa_pos`,
  `ProbabilityTheory.one_div_weight_le_saKappa`,
  `ProbabilityTheory.norm_le_saKappa_mul_of_abs_le`.
* `ProbabilityTheory.shiftedFundMatrix`, `ProbabilityTheory.shiftedFundMatrix_mulVec_poisson`,
  `ProbabilityTheory.stationary_eq_sum_shiftedFundMatrix`,
  `ProbabilityTheory.continuousAt_shiftedFundMatrix`,
  `ProbabilityTheory.exists_lipschitzOn_shiftedFundMatrix`.

## References

* Shaan Ul Haque, Vivek Borkar, *Concentration bounds for SSP Q-learning for average cost MDPs*,
  arXiv:2206.03328 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix Set Topology
open scoped BigOperators NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Algorithmic Damping Products and Polynomial Step-Size Kernels -/

section DampingProducts

/-- Backward algorithmic damping product `χ(n, m) = ∏ k ∈ Finset.Ico m (n + 1), (1 - a k)` for
a step-size sequence `a : ℕ → ℝ`. Equals `1` whenever `n < m` (in particular `χ(n, n + 1) = 1`). -/
def saDamping (a : ℕ → ℝ) (n m : ℕ) : ℝ :=
  ∏ k ∈ Finset.Ico m (n + 1), (1 - a k)

/-- Definitional unfolding of `ProbabilityTheory.saDamping`. -/
lemma saDamping_def (a : ℕ → ℝ) (n m : ℕ) :
    saDamping a n m = ∏ k ∈ Finset.Ico m (n + 1), (1 - a k) :=
  rfl

/-- At `m = n + 1`, the backward damping product `saDamping a n (n + 1)` equals `1`. -/
@[simp, grind =]
lemma saDamping_self_succ (a : ℕ → ℝ) (n : ℕ) : saDamping a n (n + 1) = 1 := by
  simp [saDamping]

/-- Whenever `n < m`, `Finset.Ico m (n + 1)` is empty so `saDamping a n m = 1`. -/
lemma saDamping_eq_one_of_lt {a : ℕ → ℝ} {n m : ℕ} (hnm : n < m) : saDamping a n m = 1 := by
  rw [saDamping_def, Finset.Ico_eq_empty_of_le (by omega), Finset.prod_empty]

/-- One-step left-endpoint identity `saDamping a n k + saDamping a n (k + 1) * a k =
saDamping a n (k + 1)` for `k ≤ n`. -/
lemma saDamping_add_saDamping_mul {a : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n) :
    saDamping a n k + saDamping a n (k + 1) * a k = saDamping a n (k + 1) := by
  have hlt : k < n + 1 := Nat.lt_succ_of_le hkn
  have hmem : k ∈ Finset.Ico k (n + 1) := Finset.left_mem_Ico.mpr hlt
  have herase : (Finset.Ico k (n + 1)).erase k = Finset.Ico (k + 1) (n + 1) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_Ico]
    omega
  rw [saDamping_def, saDamping_def,
    ← Finset.mul_prod_erase (Finset.Ico k (n + 1)) (fun j ↦ 1 - a j) hmem, herase]
  ring

/-- Forward-endpoint recurrence `saDamping a (n + 1) m = (1 - a (n + 1)) * saDamping a n m` for
`m ≤ n + 1`. -/
lemma saDamping_succ_left {a : ℕ → ℝ} {n m : ℕ} (hmn : m ≤ n + 1) :
    saDamping a (n + 1) m = (1 - a (n + 1)) * saDamping a n m := by
  rw [saDamping_def, saDamping_def, Finset.prod_Ico_succ_top hmn, mul_comm]

/-- Nonnegativity of `saDamping a n m` when `a k ≤ 1` on `Finset.Ico m (n + 1)`. -/
lemma saDamping_nonneg {a : ℕ → ℝ} {n m : ℕ} (ha : ∀ k ∈ Finset.Ico m (n + 1), a k ≤ 1) :
    0 ≤ saDamping a n m :=
  Finset.prod_nonneg fun k hk ↦ sub_nonneg.mpr (ha k hk)

/-- Unit upper bound `saDamping a n m ≤ 1` when `0 ≤ a k ≤ 1` on `Finset.Ico m (n + 1)`. -/
lemma saDamping_le_one {a : ℕ → ℝ} {n m : ℕ}
    (ha0 : ∀ k ∈ Finset.Ico m (n + 1), 0 ≤ a k)
    (ha1 : ∀ k ∈ Finset.Ico m (n + 1), a k ≤ 1) :
    saDamping a n m ≤ 1 :=
  Finset.prod_le_one₀ (fun k hk ↦ sub_nonneg.mpr (ha1 k hk)) fun k hk ↦
    sub_le_self 1 (ha0 k hk)

/-- Monotonicity of `saDamping a n ·` in its second argument when `0 ≤ a k ≤ 1`. -/
lemma saDamping_mono_right {a : ℕ → ℝ} {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hm₂ : m₂ ≤ n + 1)
    (ha0 : ∀ k ∈ Finset.Ico m₁ (n + 1), 0 ≤ a k)
    (ha1 : ∀ k ∈ Finset.Ico m₁ (n + 1), a k ≤ 1) :
    saDamping a n m₁ ≤ saDamping a n m₂ := by
  rw [saDamping_def, saDamping_def, ← Finset.prod_Ico_consecutive _ hm hm₂]
  have hle1 : (∏ k ∈ Finset.Ico m₁ m₂, (1 - a k)) ≤ 1 :=
    Finset.prod_le_one₀
      (fun k hk ↦ sub_nonneg.mpr (ha1 k (Finset.Ico_subset_Ico_right hm₂ hk)))
      (fun k hk ↦ sub_le_self 1 (ha0 k (Finset.Ico_subset_Ico_right hm₂ hk)))
  have hnn : 0 ≤ ∏ k ∈ Finset.Ico m₂ (n + 1), (1 - a k) :=
    Finset.prod_nonneg fun k hk ↦ sub_nonneg.mpr (ha1 k (Finset.Ico_subset_Ico_left hm hk))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 hnn

/-- Telescoping helper for sums over `Finset.Ico n₀ n`. -/
private lemma sum_Ico_sub_eq {f : ℕ → ℝ} {n₀ n : ℕ} (h : n₀ ≤ n) :
    ∑ k ∈ Finset.Ico n₀ n, (f (k + 1) - f k) = f n - f n₀ := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hid : ∑ k ∈ Finset.range (n - n₀), (f (n₀ + k + 1) - f (n₀ + k)) =
      f (n₀ + (n - n₀)) - f (n₀ + 0) :=
    Finset.sum_range_sub (fun k ↦ f (n₀ + k)) (n - n₀)
  simpa only [Nat.add_sub_cancel' h, add_zero] using hid

/-- Telescoping identity `saDamping a m n₀ + ∑ k ∈ Finset.Icc n₀ m, saDamping a m (k + 1) * a k = 1`
for `n₀ ≤ m + 1`. -/
theorem saDamping_add_sum_saDamping_mul {a : ℕ → ℝ} {n₀ m : ℕ} (h : n₀ ≤ m + 1) :
    saDamping a m n₀ + ∑ k ∈ Finset.Icc n₀ m, saDamping a m (k + 1) * a k = 1 := by
  have hIco : Finset.Icc n₀ m = Finset.Ico n₀ (m + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIco]
  have hid : ∀ k ∈ Finset.Ico n₀ (m + 1),
      saDamping a m (k + 1) * a k = saDamping a m (k + 1) - saDamping a m k := fun k hk ↦ by
    have h1 := saDamping_add_saDamping_mul (a := a) (n := m) (k := k)
      (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2)
    linarith
  rw [Finset.sum_congr rfl hid, sum_Ico_sub_eq h, saDamping_self_succ]
  ring

/-- Unit-sum bound `∑ k ∈ Finset.Icc n₀ m, saDamping a m (k + 1) * a k ≤ 1` whenever `a k ≤ 1` on
`Finset.Ico n₀ (m + 1)`. -/
theorem sum_saDamping_mul_le_one {a : ℕ → ℝ} {n₀ m : ℕ}
    (ha1 : ∀ k ∈ Finset.Ico n₀ (m + 1), a k ≤ 1) :
    ∑ k ∈ Finset.Icc n₀ m, saDamping a m (k + 1) * a k ≤ 1 := by
  rcases le_or_gt n₀ (m + 1) with h | h
  · have hnn := saDamping_nonneg ha1
    linarith [saDamping_add_sum_saDamping_mul (a := a) h]
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
    exact zero_le_one

/-- Scaled contraction sum bound: for `0 ≤ α < 1` and `(1 - α) * a k ≤ 1` on `Ico n₀ (m + 1)`,
`∑ k ∈ Finset.Icc n₀ m, saDamping (fun j ↦ (1 - α) * a j) m (k + 1) * a k ≤ 1 / (1 - α)`. -/
theorem sum_saDamping_mul_one_sub_le {a : ℕ → ℝ} {α : ℝ} {n₀ m : ℕ} (hα : α < 1)
    (ha1 : ∀ k ∈ Finset.Ico n₀ (m + 1), (1 - α) * a k ≤ 1) :
    ∑ k ∈ Finset.Icc n₀ m,
        saDamping (fun j ↦ (1 - α) * a j) m (k + 1) * a k ≤ 1 / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hmul : (1 - α) *
      (∑ k ∈ Finset.Icc n₀ m, saDamping (fun j ↦ (1 - α) * a j) m (k + 1) * a k) ≤ 1 := by
    rw [Finset.mul_sum]
    have heq : ∑ k ∈ Finset.Icc n₀ m,
        (1 - α) * (saDamping (fun j ↦ (1 - α) * a j) m (k + 1) * a k) =
        ∑ k ∈ Finset.Icc n₀ m,
          saDamping (fun j ↦ (1 - α) * a j) m (k + 1) * ((1 - α) * a k) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [heq]
    exact sum_saDamping_mul_le_one ha1
  exact (le_div_iff₀' h1α).mpr hmul

/-- Exponential upper bound `saDamping a n m ≤ Real.exp (-∑ k ∈ Finset.Ico m (n + 1), a k)`
whenever `a k ≤ 1` on `Finset.Ico m (n + 1)`. -/
theorem saDamping_le_exp_neg_sum {a : ℕ → ℝ} {n m : ℕ}
    (ha1 : ∀ k ∈ Finset.Ico m (n + 1), a k ≤ 1) :
    saDamping a n m ≤ Real.exp (-∑ k ∈ Finset.Ico m (n + 1), a k) := by
  rw [saDamping_def, ← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun k hk ↦ sub_nonneg.mpr (ha1 k hk))
    fun k _ ↦ Real.one_sub_le_exp_neg (a k)

/-- Polynomial step-size scale function `β_k(n)`: equals `k ^ (d₁ - d₂) / n ^ d₁` when
`d₁ ≤ d₂`, and `1 / n ^ d₂` when `d₂ < d₁`. -/
noncomputable def saPolyScale (d₁ d₂ : ℝ) (k n : ℕ) : ℝ :=
  if d₁ ≤ d₂ then 1 / ((k : ℝ) ^ (d₂ - d₁) * (n : ℝ) ^ d₁) else 1 / (n : ℝ) ^ d₂

/-- Definitional unfolding of `ProbabilityTheory.saPolyScale`. -/
lemma saPolyScale_def (d₁ d₂ : ℝ) (k n : ℕ) :
    saPolyScale d₁ d₂ k n =
      if d₁ ≤ d₂ then 1 / ((k : ℝ) ^ (d₂ - d₁) * (n : ℝ) ^ d₁) else 1 / (n : ℝ) ^ d₂ :=
  rfl

/-- Positivity of `saPolyScale d₁ d₂ k n` for positive indices `1 ≤ k` and `1 ≤ n`. -/
lemma saPolyScale_pos (d₁ d₂ : ℝ) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    0 < saPolyScale d₁ d₂ k n := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [saPolyScale_def]
  split_ifs <;> positivity

/-- Elementary logarithmic step bound: `Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / k`
for all `k ≥ 1`. -/
private lemma log_succ_sub_log_le_inv {k : ℕ} (hk : 1 ≤ k) :
    Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
  have hsub : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
    push_cast
    field_simp [hk_pos.ne']
    ring
  linarith

/-- Polynomial damping bound `saDamping a n (m + 1) ≤ ((m + 1 : ℝ) / n) ^ d₁` when `1 ≤ m + 1 ≤ n`
and `d₁ / k ≤ a k ≤ 1` for all `k ∈ Finset.Ico (m + 1) (n + 1)`. -/
theorem saDamping_le_rpow_div {a : ℕ → ℝ} {d₁ : ℝ} (hd₁ : 0 ≤ d₁) {m n : ℕ}
    (hm1 : 1 ≤ m + 1) (hmn : m + 1 ≤ n)
    (ha_lo : ∀ k ∈ Finset.Ico (m + 1) (n + 1), d₁ / (k : ℝ) ≤ a k)
    (ha_hi : ∀ k ∈ Finset.Ico (m + 1) (n + 1), a k ≤ 1) :
    saDamping a n (m + 1) ≤ (((m + 1 : ℕ) : ℝ) / (n : ℝ)) ^ d₁ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hlog_sum :
      d₁ * (Real.log (n : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.Ico (m + 1) (n + 1), a k := by
    have htele : ∑ k ∈ Finset.Ico (m + 1) (n + 1),
        (Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ)) =
        Real.log (((n + 1 : ℕ) : ℝ)) - Real.log ((m + 1 : ℕ) : ℝ) :=
      sum_Ico_sub_eq (f := fun k : ℕ ↦ Real.log (k : ℝ)) (by omega : m + 1 ≤ n + 1)
    have hle_n : Real.log (n : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ)) :=
      Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
    have hsum_inv :
        Real.log (n : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
          ∑ k ∈ Finset.Ico (m + 1) (n + 1), 1 / (k : ℝ) := by
      calc Real.log (n : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)
          ≤ Real.log (((n + 1 : ℕ) : ℝ)) - Real.log ((m + 1 : ℕ) : ℝ) := by linarith
        _ = ∑ k ∈ Finset.Ico (m + 1) (n + 1),
              (Real.log (((k + 1 : ℕ) : ℝ)) - Real.log (k : ℝ)) := htele.symm
        _ ≤ ∑ k ∈ Finset.Ico (m + 1) (n + 1), 1 / (k : ℝ) :=
            Finset.sum_le_sum fun k hk ↦
              log_succ_sub_log_le_inv (hm1.trans (Finset.mem_Ico.mp hk).1)
    calc d₁ * (Real.log (n : ℝ) - Real.log ((m + 1 : ℕ) : ℝ))
        ≤ d₁ * ∑ k ∈ Finset.Ico (m + 1) (n + 1), 1 / (k : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_inv hd₁
      _ = ∑ k ∈ Finset.Ico (m + 1) (n + 1), d₁ / (k : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_one_div]
      _ ≤ ∑ k ∈ Finset.Ico (m + 1) (n + 1), a k := Finset.sum_le_sum ha_lo
  calc saDamping a n (m + 1)
      ≤ Real.exp (-∑ k ∈ Finset.Ico (m + 1) (n + 1), a k) := saDamping_le_exp_neg_sum ha_hi
    _ ≤ Real.exp (-(d₁ * (Real.log (n : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)))) :=
        Real.exp_le_exp.mpr (neg_le_neg hlog_sum)
    _ = (((m + 1 : ℕ) : ℝ) / (n : ℝ)) ^ d₁ := by
        rw [Real.rpow_def_of_pos (div_pos hm1_pos hn_pos),
          Real.log_div hm1_pos.ne' hn_pos.ne']
        ring_nf

/-- Polynomial step-size kernel bound: for `1 ≤ n₀ ≤ m ≤ n`, `0 < d₁`, `0 < d₂ ≤ 1`, and
`d₁ / k ≤ a k ≤ min 1 (d₃ / k ^ d₂)` on `[n₀, n]`,
`saDamping a n (m + 1) * a m ≤ (d₃ * 2 ^ d₁) * saPolyScale d₁ d₂ n₀ n`. -/
theorem saDamping_mul_le_saPolyScale {a : ℕ → ℝ} {d₁ d₂ d₃ : ℝ}
    (hd₁ : 0 < d₁) (_hd₂_pos : 0 < d₂) (_hd₂_le : d₂ ≤ 1) (_hd₃ : 0 ≤ d₃)
    {n₀ m n : ℕ} (hn₀ : 1 ≤ n₀) (hnm : n₀ ≤ m) (hmn : m ≤ n)
    (ha_lo : ∀ k ∈ Finset.Icc n₀ n, d₁ / (k : ℝ) ≤ a k)
    (ha_hi : ∀ k ∈ Finset.Icc n₀ n, a k ≤ d₃ / (k : ℝ) ^ d₂)
    (ha_le1 : ∀ k ∈ Finset.Icc n₀ n, a k ≤ 1) :
    saDamping a n (m + 1) * a m ≤ (d₃ * (2 : ℝ) ^ d₁) * saPolyScale d₁ d₂ n₀ n := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast (by omega : 0 < n₀)
  have ham_nn : 0 ≤ a m :=
    (div_nonneg hd₁.le hm_pos.le).trans (ha_lo m (Finset.mem_Icc.mpr ⟨hnm, hmn⟩))
  have hdamp_le : saDamping a n (m + 1) ≤ (2 : ℝ) ^ d₁ * ((m : ℝ) / (n : ℝ)) ^ d₁ := by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · rw [saDamping_self_succ, div_self hn_pos.ne', Real.one_rpow, mul_one]
      exact Real.one_le_rpow (by norm_num) hd₁.le
    · have ha_lo' : ∀ k ∈ Finset.Ico (m + 1) (n + 1), d₁ / (k : ℝ) ≤ a k := fun k hk ↦ by
        have hk_mem := Finset.mem_Ico.mp hk
        have hk_le : k ≤ n := by omega
        exact ha_lo k (Finset.mem_Icc.mpr ⟨by omega, hk_le⟩)
      have ha_hi' : ∀ k ∈ Finset.Ico (m + 1) (n + 1), a k ≤ 1 := fun k hk ↦ by
        have hk_mem := Finset.mem_Ico.mp hk
        have hk_le : k ≤ n := by omega
        exact ha_le1 k (Finset.mem_Icc.mpr ⟨by omega, hk_le⟩)
      have hd := saDamping_le_rpow_div (a := a) hd₁.le (by omega) hlt ha_lo' ha_hi'
      have hm1_le : (((m + 1 : ℕ) : ℝ) / (n : ℝ)) ^ d₁ ≤ ((2 * (m : ℝ)) / (n : ℝ)) ^ d₁ := by
        refine Real.rpow_le_rpow (by positivity) ?_ hd₁.le
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        have hm1_nat : m + 1 ≤ 2 * m := by omega
        exact_mod_cast hm1_nat
      have hsplit : ((2 * (m : ℝ)) / (n : ℝ)) ^ d₁ = (2 : ℝ) ^ d₁ * ((m : ℝ) / (n : ℝ)) ^ d₁ := by
        rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
      exact hd.trans (hm1_le.trans_eq hsplit)
  have ham_le : a m ≤ d₃ / (m : ℝ) ^ d₂ := ha_hi m (Finset.mem_Icc.mpr ⟨hnm, hmn⟩)
  have hprod_le : saDamping a n (m + 1) * a m ≤
      (d₃ * (2 : ℝ) ^ d₁) * ((m : ℝ) ^ (d₁ - d₂) / (n : ℝ) ^ d₁) := by
    calc saDamping a n (m + 1) * a m
        ≤ ((2 : ℝ) ^ d₁ * ((m : ℝ) / (n : ℝ)) ^ d₁) * (d₃ / (m : ℝ) ^ d₂) :=
          mul_le_mul hdamp_le ham_le ham_nn (by positivity)
      _ = (d₃ * (2 : ℝ) ^ d₁) * ((m : ℝ) ^ (d₁ - d₂) / (n : ℝ) ^ d₁) := by
          rw [Real.div_rpow hm_pos.le hn_pos.le, Real.rpow_sub hm_pos]
          ring
  refine hprod_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [saPolyScale_def]
  split_ifs with h12
  · have hm_pow : (n₀ : ℝ) ^ (d₂ - d₁) ≤ (m : ℝ) ^ (d₂ - d₁) :=
      Real.rpow_le_rpow hn₀_pos.le (by exact_mod_cast hnm) (sub_nonneg.mpr h12)
    have heq1 : (m : ℝ) ^ (d₁ - d₂) / (n : ℝ) ^ d₁ =
        1 / ((m : ℝ) ^ (d₂ - d₁) * (n : ℝ) ^ d₁) := by
      rw [← neg_sub d₂ d₁, Real.rpow_neg hm_pos.le]
      field_simp [(Real.rpow_pos_of_pos hm_pos (d₂ - d₁)).ne',
        (Real.rpow_pos_of_pos hn_pos d₁).ne']
    rw [heq1]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hm_pow (Real.rpow_nonneg hn_pos.le d₁))
  · have h21 : 0 ≤ d₁ - d₂ := by linarith
    have hm_pow : (m : ℝ) ^ (d₁ - d₂) ≤ (n : ℝ) ^ (d₁ - d₂) :=
      Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hmn) h21
    calc (m : ℝ) ^ (d₁ - d₂) / (n : ℝ) ^ d₁
        ≤ (n : ℝ) ^ (d₁ - d₂) / (n : ℝ) ^ d₁ :=
          div_le_div_of_nonneg_right hm_pow (Real.rpow_nonneg hn_pos.le d₁)
      _ = 1 / (n : ℝ) ^ d₂ := by
          rw [Real.rpow_sub hn_pos]
          field_simp [(Real.rpow_pos_of_pos hn_pos d₁).ne',
            (Real.rpow_pos_of_pos hn_pos d₂).ne']

/-- Predecessor step comparison for `saPolyScale`: for `0 ≤ d₁`, `0 ≤ d₂`, `1 ≤ n₀`, and
`1 ≤ m`, `saPolyScale d₁ d₂ n₀ m ≤ (2 : ℝ) ^ max d₁ d₂ * saPolyScale d₁ d₂ n₀ (m + 1)`. -/
theorem saPolyScale_le_mul_succ (d₁ d₂ : ℝ) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    {n₀ m : ℕ} (hn₀ : 1 ≤ n₀) (hm : 1 ≤ m) :
    saPolyScale d₁ d₂ n₀ m ≤ (2 : ℝ) ^ max d₁ d₂ * saPolyScale d₁ d₂ n₀ (m + 1) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hm_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast (by omega : m + 1 ≤ 2 * m)
  rw [saPolyScale_def, saPolyScale_def]
  split_ifs with h12
  · have hpow : ((m + 1 : ℕ) : ℝ) ^ d₁ ≤ (2 : ℝ) ^ d₁ * (m : ℝ) ^ d₁ := by
      calc ((m + 1 : ℕ) : ℝ) ^ d₁
          ≤ (2 * (m : ℝ)) ^ d₁ := Real.rpow_le_rpow (by positivity) hm_le hd₁
        _ = (2 : ℝ) ^ d₁ * (m : ℝ) ^ d₁ := Real.mul_rpow (by norm_num) hm_pos.le
    have h2le : (2 : ℝ) ^ d₁ ≤ (2 : ℝ) ^ max d₁ d₂ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left d₁ d₂)
    calc 1 / ((n₀ : ℝ) ^ (d₂ - d₁) * (m : ℝ) ^ d₁)
        = (2 : ℝ) ^ d₁ / ((n₀ : ℝ) ^ (d₂ - d₁) * ((2 : ℝ) ^ d₁ * (m : ℝ) ^ d₁)) := by
          have h2ne : (2 : ℝ) ^ d₁ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) d₁).ne'
          field_simp [h2ne]
      _ ≤ (2 : ℝ) ^ max d₁ d₂ / ((n₀ : ℝ) ^ (d₂ - d₁) * ((m + 1 : ℕ) : ℝ) ^ d₁) := by
          refine div_le_div₀ (by positivity) h2le (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hn₀_pos.le _)
      _ = (2 : ℝ) ^ max d₁ d₂ * (1 / ((n₀ : ℝ) ^ (d₂ - d₁) * ((m + 1 : ℕ) : ℝ) ^ d₁)) := by
          ring
  · have hpow : ((m + 1 : ℕ) : ℝ) ^ d₂ ≤ (2 : ℝ) ^ d₂ * (m : ℝ) ^ d₂ := by
      calc ((m + 1 : ℕ) : ℝ) ^ d₂
          ≤ (2 * (m : ℝ)) ^ d₂ := Real.rpow_le_rpow (by positivity) hm_le hd₂
        _ = (2 : ℝ) ^ d₂ * (m : ℝ) ^ d₂ := Real.mul_rpow (by norm_num) hm_pos.le
    have h2le : (2 : ℝ) ^ d₂ ≤ (2 : ℝ) ^ max d₁ d₂ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right d₁ d₂)
    calc 1 / (m : ℝ) ^ d₂
        = (2 : ℝ) ^ d₂ / ((2 : ℝ) ^ d₂ * (m : ℝ) ^ d₂) := by
          have h2ne : (2 : ℝ) ^ d₂ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) d₂).ne'
          field_simp [h2ne]
      _ ≤ (2 : ℝ) ^ max d₁ d₂ / ((m + 1 : ℕ) : ℝ) ^ d₂ :=
          div_le_div₀ (by positivity) h2le (by positivity) hpow
      _ = (2 : ℝ) ^ max d₁ d₂ * (1 / ((m + 1 : ℕ) : ℝ) ^ d₂) := by ring

/-- Convexity exponential damping inequality: for `0 ≤ u ≤ 1`,
`Real.exp (-u) ≤ 1 - (1 - Real.exp (-1)) * u`. -/
lemma exp_neg_le_one_sub_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (-u) ≤ 1 - (1 - Real.exp (-1)) * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)
  simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at hconv
  linarith

/-- Transient exponential-step telescoping bound: for `0 ≤ α < 1` and `0 ≤ a k ≤ 1` on `[n₀, n]`,
`∑ m ∈ Finset.Icc n₀ n, a m * Real.exp (-(1 - α) * (stepClock a (m + 1) - stepClock a n₀)) ≤
  1 / ((1 - Real.exp (-1)) * (1 - α))`. -/
theorem sum_mul_exp_neg_stepClock_le {a : ℕ → ℝ} {α : ℝ} {n₀ n : ℕ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (ha0 : ∀ k ∈ Finset.Icc n₀ n, 0 ≤ a k)
    (ha1 : ∀ k ∈ Finset.Icc n₀ n, a k ≤ 1) :
    ∑ m ∈ Finset.Icc n₀ n,
        a m * Real.exp (-(1 - α) * (stepClock a (m + 1) - stepClock a n₀)) ≤
      1 / ((1 - Real.exp (-1)) * (1 - α)) := by
  set c : ℝ := 1 - Real.exp (-1)
  have hc_pos : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc_le : c ≤ 1 := by linarith [Real.exp_pos (-1 : ℝ)]
  set η : ℝ := c * (1 - α)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hη_pos : 0 < η := mul_pos hc_pos h1α
  have hexp_le : ∀ m ∈ Finset.Icc n₀ n,
      Real.exp (-(1 - α) * (stepClock a (m + 1) - stepClock a n₀)) ≤
        ∏ k ∈ Finset.Ico n₀ (m + 1), (1 - η * a k) := by
    intro m hm
    have hn₀m : n₀ ≤ m := (Finset.mem_Icc.mp hm).1
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    rw [stepClock_sub_of_le (by omega : n₀ ≤ m + 1), neg_mul, Finset.mul_sum,
      ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun k _ ↦ (Real.exp_pos _).le) fun k hk ↦ ?_
    have hk_mem : k ∈ Finset.Icc n₀ n :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1,
        (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2).trans hmn⟩
    have hu0 : 0 ≤ (1 - α) * a k := mul_nonneg h1α.le (ha0 k hk_mem)
    have hu1 : (1 - α) * a k ≤ 1 := by nlinarith [ha0 k hk_mem, ha1 k hk_mem]
    simpa [η, mul_assoc] using exp_neg_le_one_sub_of_mem_Icc hu0 hu1
  let P : ℕ → ℝ := fun m ↦ ∏ k ∈ Finset.Ico n₀ m, (1 - η * a k)
  have hP_nn : ∀ m ∈ Finset.Icc n₀ (n + 1), 0 ≤ P m := fun m hm ↦
    Finset.prod_nonneg fun k hk ↦ by
      have hk_mem : k ∈ Finset.Icc n₀ n :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1,
          Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Finset.mem_Ico.mp hk).2
            (Finset.mem_Icc.mp hm).2)⟩
      have hη1 : η ≤ 1 := by nlinarith
      have hηa : η * a k ≤ 1 := by nlinarith [ha0 k hk_mem, ha1 k hk_mem]
      linarith
  have hsum_le :
      ∑ m ∈ Finset.Icc n₀ n, a m * Real.exp (-(1 - α) * (stepClock a (m + 1) - stepClock a n₀)) ≤
        ∑ m ∈ Finset.Icc n₀ n, a m * P m := by
    refine Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left ?_ (ha0 m hm)
    have hn₀m : n₀ ≤ m := (Finset.mem_Icc.mp hm).1
    have hP1 : P (m + 1) = P m * (1 - η * a m) :=
      Finset.prod_Ico_succ_top hn₀m (fun k ↦ 1 - η * a k)
    have hPm_nn : 0 ≤ P m :=
      hP_nn m (Finset.mem_Icc.mpr ⟨hn₀m, (Finset.mem_Icc.mp hm).2.trans (Nat.le_succ n)⟩)
    have h1η_le : 1 - η * a m ≤ 1 := by
      have : 0 ≤ η * a m := mul_nonneg hη_pos.le (ha0 m hm)
      linarith
    have hP_mono : P (m + 1) ≤ P m := by
      rw [hP1]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1η_le hPm_nn
    exact (hexp_le m hm).trans hP_mono
  have hterm_eq : ∀ m ∈ Finset.Icc n₀ n,
      η * (a m * P m) = P m - P (m + 1) := fun m hm ↦ by
    have hn₀m : n₀ ≤ m := (Finset.mem_Icc.mp hm).1
    have hP : P (m + 1) = P m * (1 - η * a m) :=
      Finset.prod_Ico_succ_top hn₀m (fun k ↦ 1 - η * a k)
    rw [hP]
    ring
  have htele : η * ∑ m ∈ Finset.Icc n₀ n, a m * P m ≤ 1 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm_eq]
    rcases le_or_gt n₀ n with hn₀n | hn₀n
    · have hIco : Finset.Icc n₀ n = Finset.Ico n₀ (n + 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [hIco]
      have hid : ∀ m ∈ Finset.Ico n₀ (n + 1), P m - P (m + 1) = -(P (m + 1) - P m) :=
        fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hid, Finset.sum_neg_distrib, sum_Ico_sub_eq (by omega : n₀ ≤ n + 1)]
      have hPn0 : P n₀ = 1 := by simp [P]
      have hPn1 : 0 ≤ P (n + 1) := hP_nn (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      linarith
    · rw [Finset.Icc_eq_empty_of_lt hn₀n, Finset.sum_empty]
      exact zero_le_one
  exact hsum_le.trans ((le_div_iff₀' hη_pos).mpr htele)

end DampingProducts

/-! ### 2. Finite-Dimensional Weighted Supremum Space Geometry -/

section WeightedSupGeometry

/-- Canonical linear equivalence `WeightedSupFun ι v ≃ₗ[ℝ] (ι → ℝ)` on any finite index
type `ι` with pointwise positive weight `v`. -/
noncomputable def WeightedSupFun.toFunLinearEquiv (ι : Type*) [Fintype ι] (v : ι → ℝ)
    [MeasureTheory.IsPosWeight v] : WeightedSupFun ι v ≃ₗ[ℝ] (ι → ℝ) where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g :=
    let s : ℝ≥0 := Finset.univ.sup (fun i ↦ ‖g i / v i‖₊)
    WeightedSupFun.ofFun g s.coe_nonneg fun i ↦ by
      have hle : ‖g i / v i‖₊ ≤ s := Finset.le_sup (f := fun j ↦ ‖g j / v j‖₊) (Finset.mem_univ i)
      have hle_real : |g i| / v i ≤ (s : ℝ) := by
        have h0 : ‖g i / v i‖ = |g i| / v i := by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (MeasureTheory.isPosWeight_pos v i)]
        exact h0 ▸ (NNReal.coe_le_coe.mpr hle)
      exact (div_le_iff₀ (MeasureTheory.isPosWeight_pos v i)).mp hle_real
  left_inv f := WeightedSupFun.ext fun _ ↦ rfl
  right_inv g := funext fun _ ↦ rfl

/-- On a finite index type `ι`, `WeightedSupFun ι v` is finite-dimensional over `ℝ`. -/
instance WeightedSupFun.instFiniteDimensional (ι : Type*) [Finite ι] (v : ι → ℝ)
    [MeasureTheory.IsPosWeight v] : FiniteDimensional ℝ (WeightedSupFun ι v) :=
  have := Fintype.ofFinite ι
  (WeightedSupFun.toFunLinearEquiv ι v).symm.finiteDimensional

/-- The all-ones vector `1 ∈ WeightedSupFun ι v` on a finite index type `ι` with positive weight
`v`. -/
noncomputable def saOneVec (ι : Type*) [Fintype ι] (v : ι → ℝ) [MeasureTheory.IsPosWeight v] :
    WeightedSupFun ι v :=
  let s : ℝ≥0 := Finset.univ.sup (fun i ↦ ‖(1 : ℝ) / v i‖₊)
  WeightedSupFun.ofFun (fun _ ↦ 1) s.coe_nonneg fun i ↦ by
    have hle : ‖(1 : ℝ) / v i‖₊ ≤ s :=
      Finset.le_sup (f := fun j ↦ ‖(1 : ℝ) / v j‖₊) (Finset.mem_univ i)
    have hle_real : |(1 : ℝ)| / v i ≤ (s : ℝ) := by
      have h0 : ‖(1 : ℝ) / v i‖ = |(1 : ℝ)| / v i := by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (MeasureTheory.isPosWeight_pos v i)]
      exact h0 ▸ (NNReal.coe_le_coe.mpr hle)
    exact (div_le_iff₀ (MeasureTheory.isPosWeight_pos v i)).mp hle_real

@[simp, grind =]
lemma saOneVec_apply (ι : Type*) [Fintype ι] (v : ι → ℝ) [MeasureTheory.IsPosWeight v] (i : ι) :
    saOneVec ι v i = 1 :=
  rfl

/-- Norm constant `κ = ‖1‖_v` of the all-ones vector in `WeightedSupFun ι v`. -/
noncomputable def saKappa (ι : Type*) [Fintype ι] (v : ι → ℝ) [MeasureTheory.IsPosWeight v] : ℝ :=
  ‖saOneVec ι v‖

/-- Positivity of `saKappa ι v` whenever `ι` is nonempty. -/
lemma saKappa_pos (ι : Type*) [Fintype ι] [Nonempty ι] (v : ι → ℝ)
    [MeasureTheory.IsPosWeight v] : 0 < saKappa ι v := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 : (1 : ℝ) / v i₀ ≤ saKappa ι v := by
    simpa [saKappa] using WeightedSupFun.abs_div_weight_le_norm (saOneVec ι v) i₀
  exact lt_of_lt_of_le (one_div_pos.mpr (MeasureTheory.isPosWeight_pos v i₀)) h1

/-- Reciprocal weight bound `1 / v i ≤ saKappa ι v` for every coordinate `i : ι`. -/
lemma one_div_weight_le_saKappa {ι : Type*} [Fintype ι] {v : ι → ℝ}
    [MeasureTheory.IsPosWeight v] (i : ι) :
    1 / v i ≤ saKappa ι v := by
  simpa [saKappa] using WeightedSupFun.abs_div_weight_le_norm (saOneVec ι v) i

/-- Coordinate domination `‖f‖ ≤ saKappa ι v * C` whenever `|f i| ≤ C` (`0 ≤ C`) for all
`i : ι`. -/
theorem norm_le_saKappa_mul_of_abs_le {ι : Type*} [Fintype ι] {v : ι → ℝ}
    [MeasureTheory.IsPosWeight v] (f : WeightedSupFun ι v) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i, |f i| ≤ C) :
    ‖f‖ ≤ saKappa ι v * C := by
  refine (WeightedSupFun.norm_le_iff (mul_nonneg (norm_nonneg _) hC)).mpr fun i ↦ ?_
  calc |f i| ≤ C := hf i
    _ = (1 / v i * C) * v i := by field_simp [(MeasureTheory.isPosWeight_pos v i).ne']
    _ ≤ (saKappa ι v * C) * v i := by
        gcongr
        · exact (MeasureTheory.isPosWeight_pos v i).le
        · exact one_div_weight_le_saKappa i

end WeightedSupGeometry

/-! ### 3. Shifted Fundamental Matrix Poisson Potentials for Parametric Unichains -/

section UnichainPoissonPotential

/-- Shifted fundamental matrix `(1 - Q + eeᵀ)⁻¹` associated with a matrix `Q : Matrix S S ℝ`.
When `Q` is row-stochastic and unichain, `1 - Q + eeᵀ` is invertible and `shiftedFundMatrix Q`
solves the Poisson equation `(1 - Q) *ᵥ (shiftedFundMatrix Q *ᵥ g) = g - (π_Q ⬝ᵥ g) • 1`. -/
noncomputable def shiftedFundMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) : Matrix S S ℝ :=
  (1 - Q + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹

/-- Definitional unfolding of `ProbabilityTheory.shiftedFundMatrix`. -/
lemma shiftedFundMatrix_def {S : Type*} [Fintype S] [DecidableEq S] (Q : Matrix S S ℝ) :
    shiftedFundMatrix Q = (1 - Q + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ :=
  rfl

/-- Exact Poisson potential equation for `shiftedFundMatrix`: for every unichain stochastic
matrix `Q` (`hQ : Q.IsUnichain`) and every vector `g : S → ℝ`,
`((shiftedFundMatrix Q *ᵥ g) i) - ∑ j, Q i j * ((shiftedFundMatrix Q *ᵥ g) j) =
  g i - ∑ j, hQ.stationary j * g j`. -/
theorem shiftedFundMatrix_mulVec_poisson {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsUnichain) (g : S → ℝ) (i : S) :
    (shiftedFundMatrix Q *ᵥ g) i - ∑ j : S, Q i j * (shiftedFundMatrix Q *ᵥ g) j =
      g i - ∑ j : S, hQ.stationary j * g j := by
  have h := congrFun (hQ.one_sub_mulVec_one_sub_add_ones_inv_mulVec g) i
  change ((1 - Q) *ᵥ (shiftedFundMatrix Q *ᵥ g)) i = (g - (hQ.stationary ⬝ᵥ g) • (1 : S → ℝ)) i at h
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
    Matrix.mulVec, dotProduct] using h

/-- Stationary distribution representation via `shiftedFundMatrix`: for any `i₀ : S` and `j : S`,
`hQ.stationary j = ∑ a : S, shiftedFundMatrix Q a j`. -/
theorem stationary_eq_sum_shiftedFundMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsUnichain) (j : S) :
    hQ.stationary j = ∑ a : S, shiftedFundMatrix Q a j :=
  (hQ.sum_one_sub_add_ones_inv_col j).symm

/-- Continuity of `Q ↦ shiftedFundMatrix Q` at every unichain stochastic matrix `Q₀`. -/
theorem continuousAt_shiftedFundMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {Q₀ : Matrix S S ℝ} (hQ₀ : Q₀.IsUnichain) :
    ContinuousAt (shiftedFundMatrix (S := S)) Q₀ := by
  let B : Matrix S S ℝ → Matrix S S ℝ := fun Q ↦ 1 - Q + Matrix.of fun _ _ : S ↦ (1 : ℝ)
  have hB_cont : Continuous B := (continuous_const.sub continuous_id).add continuous_const
  have hdet_ne : (B Q₀).det ≠ 0 :=
    IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det (B Q₀)).mp hQ₀.isUnit_one_sub_add_ones)
  have hdet_cont : Continuous fun Q : Matrix S S ℝ ↦ (B Q).det :=
    Continuous.matrix_det hB_cont
  have hadj_cont : Continuous fun Q : Matrix S S ℝ ↦ (B Q).adjugate :=
    Continuous.matrix_adjugate hB_cont
  have hcramer_cont : ContinuousAt
      (fun Q : Matrix S S ℝ ↦ (B Q).det⁻¹ • (B Q).adjugate) Q₀ :=
    (hdet_cont.continuousAt.inv₀ hdet_ne).smul hadj_cont.continuousAt
  refine hcramer_cont.congr ?_
  filter_upwards [hdet_cont.continuousAt.eventually_ne hdet_ne] with Q hQ_det
  have hunit : IsUnit (B Q) := (Matrix.isUnit_iff_isUnit_det (B Q)).mpr (Ne.isUnit hQ_det)
  exact (Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hQ_det, one_smul])).symm

/-- Entrywise bound and Lipschitz continuity of `shiftedFundMatrix (P ·)` and stationary
distributions on any closed ball `Metric.closedBall (0 : E) R` where `P x` is unichain and
entrywise Lipschitz. -/
theorem exists_lipschitzOn_shiftedFundMatrix {E S : Type*} [SeminormedAddCommGroup E]
    [ProperSpace E] [Fintype S] [DecidableEq S]
    {P : E → Matrix S S ℝ} {L₁ R : ℝ} (hL₁ : 0 ≤ L₁)
    (hP_uni : ∀ x ∈ Metric.closedBall (0 : E) R, (P x).IsUnichain)
    (hP_lip : ∀ x z i, ∑ j : S, |P x i j - P z i j| ≤ L₁ * ‖x - z‖) :
    ∃ M_inv ≥ 0,
      (∀ x ∈ Metric.closedBall (0 : E) R, ∀ i j, |shiftedFundMatrix (P x) i j| ≤ M_inv) ∧
      (∀ x ∈ Metric.closedBall (0 : E) R, ∀ z ∈ Metric.closedBall (0 : E) R, ∀ i j,
        |shiftedFundMatrix (P x) i j - shiftedFundMatrix (P z) i j| ≤
          (M_inv ^ 2 * (Fintype.card S : ℝ) * L₁) * ‖x - z‖) := by
  have hP_cont : Continuous P := by
    change Continuous fun x i j ↦ P x i j
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    rw [Metric.continuous_iff]
    intro x ε hε
    rcases eq_or_lt_of_le hL₁ with rfl | hL_pos
    · refine ⟨1, zero_lt_one, fun z _ ↦ ?_⟩
      have hsum := hP_lip z x i
      rw [zero_mul] at hsum
      have hij : |P z i j - P x i j| ≤ 0 :=
        (Finset.single_le_sum (fun b _ ↦ abs_nonneg (P z i b - P x i b))
          (Finset.mem_univ j)).trans hsum
      simpa [Real.dist_eq, abs_eq_zero.mp (le_antisymm hij (abs_nonneg _))] using hε
    · refine ⟨ε / L₁, div_pos hε hL_pos, fun z hz ↦ ?_⟩
      have hij : |P z i j - P x i j| ≤ L₁ * ‖z - x‖ :=
        (Finset.single_le_sum (fun b _ ↦ abs_nonneg (P z i b - P x i b))
          (Finset.mem_univ j)).trans (hP_lip z x i)
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hz
      calc |P z i j - P x i j| ≤ L₁ * ‖z - x‖ := hij
        _ < L₁ * (ε / L₁) := mul_lt_mul_of_pos_left hz hL_pos
        _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  by_cases hne : (Metric.closedBall (0 : E) R).Nonempty
  · let φ : E → ℝ := fun x ↦ ∑ i : S, ∑ j : S, |shiftedFundMatrix (P x) i j|
    have hsum_cont : ∀ (s : Finset S) (g : S → E → ℝ),
        (∀ i ∈ s, ContinuousOn (g i) (Metric.closedBall (0 : E) R)) →
        ContinuousOn (fun x ↦ ∑ i ∈ s, g i x) (Metric.closedBall (0 : E) R) := by
      intro s g hg
      induction s using Finset.induction with
      | empty => simpa using continuousOn_const
      | insert a s has ih =>
        have hsum_eq : (fun x ↦ ∑ i ∈ insert a s, g i x) =
            fun x ↦ g a x + ∑ i ∈ s, g i x := by
          ext x
          exact Finset.sum_insert has
        rw [hsum_eq]
        exact (hg a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hφ_cont : ContinuousOn φ (Metric.closedBall (0 : E) R) := by
      refine hsum_cont Finset.univ (fun i x ↦ ∑ j : S, |shiftedFundMatrix (P x) i j|)
        fun i _ ↦ hsum_cont Finset.univ (fun j x ↦ |shiftedFundMatrix (P x) i j|)
          fun j _ x hx ↦ ?_
      have hsf : ContinuousAt (fun y ↦ shiftedFundMatrix (P y)) x :=
        (continuousAt_shiftedFundMatrix (hP_uni x hx)).comp hP_cont.continuousAt
      exact (((continuous_apply j).continuousAt.comp
        ((continuous_apply i).continuousAt.comp hsf)).abs).continuousWithinAt
    obtain ⟨x_max, _, hx_max⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn hne hφ_cont
    set M_inv : ℝ := φ x_max
    have hM_nn : 0 ≤ M_inv :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hbound : ∀ x ∈ Metric.closedBall (0 : E) R, ∀ i j,
        |shiftedFundMatrix (P x) i j| ≤ M_inv := fun x hx i j ↦
      (Finset.single_le_sum (fun b _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
        ((Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)).trans (hx_max hx))
    refine ⟨M_inv, hM_nn, hbound, fun x hx z hz i j ↦ ?_⟩
    let E1 : Matrix S S ℝ := Matrix.of fun _ _ ↦ 1
    let Bx : Matrix S S ℝ := 1 - P x + E1
    let Bz : Matrix S S ℝ := 1 - P z + E1
    have hBx_inv : shiftedFundMatrix (P x) * Bx = 1 := (hP_uni x hx).inv_mul_one_sub_add_ones
    have hBz_inv : Bz * shiftedFundMatrix (P z) = 1 := (hP_uni z hz).one_sub_add_ones_mul_inv
    have hdiff_mat : shiftedFundMatrix (P x) - shiftedFundMatrix (P z) =
        shiftedFundMatrix (P x) * (P x - P z) * shiftedFundMatrix (P z) := by
      have hB_diff : Bz - Bx = P x - P z := by
        dsimp only [Bx, Bz]
        abel
      calc shiftedFundMatrix (P x) - shiftedFundMatrix (P z)
          = shiftedFundMatrix (P x) * 1 - 1 * shiftedFundMatrix (P z) := by
            rw [Matrix.mul_one, Matrix.one_mul]
        _ = shiftedFundMatrix (P x) * (Bz * shiftedFundMatrix (P z)) -
              (shiftedFundMatrix (P x) * Bx) * shiftedFundMatrix (P z) := by
            rw [hBz_inv, hBx_inv]
        _ = shiftedFundMatrix (P x) * Bz * shiftedFundMatrix (P z) -
              shiftedFundMatrix (P x) * Bx * shiftedFundMatrix (P z) := by
            rw [← Matrix.mul_assoc]
        _ = shiftedFundMatrix (P x) * (Bz - Bx) * shiftedFundMatrix (P z) := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = shiftedFundMatrix (P x) * (P x - P z) * shiftedFundMatrix (P z) := by
            rw [hB_diff]
    have hentry : (shiftedFundMatrix (P x) - shiftedFundMatrix (P z)) i j =
        ∑ a : S, ∑ b : S, shiftedFundMatrix (P x) i a * (P x a b - P z a b) *
          shiftedFundMatrix (P z) b j := by
      rw [hdiff_mat, Matrix.mul_apply]
      have hinner : ∀ b : S, (shiftedFundMatrix (P x) * (P x - P z)) i b *
          shiftedFundMatrix (P z) b j =
          ∑ a : S, shiftedFundMatrix (P x) i a * (P x a b - P z a b) *
            shiftedFundMatrix (P z) b j := fun b ↦ by
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [Matrix.sub_apply]
      rw [Finset.sum_congr rfl fun b _ ↦ hinner b, Finset.sum_comm]
    calc |(shiftedFundMatrix (P x) - shiftedFundMatrix (P z)) i j|
        = |∑ a : S, ∑ b : S, shiftedFundMatrix (P x) i a * (P x a b - P z a b) *
            shiftedFundMatrix (P z) b j| := by rw [hentry]
      _ ≤ ∑ a : S, ∑ b : S, |shiftedFundMatrix (P x) i a * (P x a b - P z a b) *
            shiftedFundMatrix (P z) b j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a : S, ∑ b : S, M_inv * |P x a b - P z a b| * M_inv := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (hbound x hx i a) (abs_nonneg _))
            (hbound z hz b j) (abs_nonneg _) (mul_nonneg hM_nn (abs_nonneg _))
      _ = M_inv ^ 2 * ∑ a : S, ∑ b : S, |P x a b - P z a b| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
      _ ≤ M_inv ^ 2 * ∑ _a : S, L₁ * ‖x - z‖ := by
          gcongr
          exact hP_lip x z _
      _ = (M_inv ^ 2 * (Fintype.card S : ℝ) * L₁) * ‖x - z‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  · refine ⟨0, le_rfl, fun x hx ↦ (hne ⟨x, hx⟩).elim, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩

end UnichainPoissonPotential

end ProbabilityTheory
