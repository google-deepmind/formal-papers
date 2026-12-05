/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.NormedConvexDuality
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive-Optimistic FTRL and Anytime Online-to-Batch Conversion

Reusable Layer 3 optimization infrastructure for 1-indexed weighted online averages, anytime
online-to-batch conversion with Bregman and dual-norm smoothness residual terms, and
Adaptive-Optimistic Follow-the-Regularized-Leader (AO-FTRL) on real inner product spaces:

1. **Weighted prefix sums and online averages**: 1-indexed cumulative weights
   `Optimization.weightedPrefixSum`, convex mixing coefficients `Optimization.stepMixCoeff`,
   weighted averages `Optimization.weightedAvg`, recursive convex-combination characterization,
   convex-set invariance, and the iterate-difference decomposition
   `α t • (x t - xStar) = α t • (xBar t - xStar) +`
   `weightedPrefixSum α (t - 1) • (xBar t - xBar (t - 1))` (for any `xBar 0`).
2. **Anytime online-to-batch conversion (Joulani–Raj–György–Szepesvári 2020)**: exact Bregman
   divergence identity `Optimization.onlineToBatch_bregman_eq`, dual-norm gradient-Lipschitz
   smoothness `Optimization.isSmoothWrt_of_dualNorm_lipschitzGrad`, and smooth online-to-batch
   suboptimality bounds `Optimization.onlineToBatch_sub_le_of_bregman_ge` and
   `Optimization.onlineToBatch_sub_le`.
3. **Adaptive-Optimistic FTRL (`Optimization.aoftrlObj`, `Optimization.aoftrlStep`)**: strong
   convexity, coercive unique attainment on nonempty closed convex sets in finite dimensions,
   unconstrained and interior closed-form characterizations (`w = (-β) • v`), the general
   dual-norm AO-FTRL regret bound `Optimization.aoftrl_regret_le` under nonincreasing positive
   step sizes, Hilbert-space AO-FTRL and FTRL specializations, and positive/sharpness witnesses.

## Main declarations

- **Weighted prefix sums and online averages**: `Optimization.weightedPrefixSum`,
  `Optimization.weightedPrefixSum_def`, `Optimization.weightedPrefixSum_zero`,
  `Optimization.weightedPrefixSum_one`, `Optimization.weightedPrefixSum_succ`,
  `Optimization.weightedPrefixSum_pos`, `Optimization.weightedPrefixSum_nonneg`,
  `Optimization.weightedPrefixSum_natCast`, `Optimization.stepMixCoeff`,
  `Optimization.stepMixCoeff_def`, `Optimization.weightedAvg`, `Optimization.weightedAvg_def`,
  `Optimization.weightedAvg_one`, `Optimization.weightedAvg_succ_eq_mix`,
  `Optimization.eq_weightedAvg_of_mix_recurrence`, `Optimization.weightedAvg_mem_of_convex`,
  `Optimization.smul_sub_eq_smul_sub_add_weightedPrefixSum`.
- **Anytime online-to-batch conversion**: `Optimization.onlineToBatch_bregman_eq`,
  `Optimization.isSmoothWrt_of_dualNorm_lipschitzGrad`,
  `Optimization.onlineToBatch_sub_le_of_bregman_ge`, `Optimization.onlineToBatch_sub_le`.
- **Adaptive-Optimistic FTRL**: `Optimization.aoftrlObj`, `Optimization.aoftrlObj_def`,
  `Optimization.aoftrlObj_apply`, `Optimization.aoftrlObj_zero`, `Optimization.aoftrlCumVec`,
  `Optimization.aoftrlCumVec_def`, `Optimization.aoftrlStepObj`, `Optimization.aoftrlStepObj_def`,
  `Optimization.aoftrlStepObj_apply`, `Optimization.strongConvexOn_half_norm_sq_hilbert`,
  `Optimization.strongConvexOn_aoftrlObj`, `Optimization.continuousOn_aoftrlObj`,
  `Optimization.existsUnique_isMinOn_aoftrlObj_hilbert`, `Optimization.aoftrlStep`,
  `Optimization.aoftrlStep_def`, `Optimization.aoftrlStep_mem_of_exists`,
  `Optimization.isMinOn_aoftrlStep_of_exists`, `Optimization.aoftrlStep_mem`,
  `Optimization.isMinOn_aoftrlStep`, `Optimization.isMinOn_aoftrlObj_univ_iff`,
  `Optimization.eq_neg_smul_of_isMinOn_aoftrlObj_of_mem_interior`,
  `Optimization.aoftrl_regret_le`, `Optimization.aoftrl_regret_le_hilbert`,
  `Optimization.ftrl_regret_le_hilbert`.
- **Positive and sharpness witnesses**: `Optimization.exists_aoftrl_quadratic_witness`,
  `Optimization.not_aoftrl_regret_le_of_increasing_stepsize`.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Optimization

/-! ### Auxiliary 1-indexed summation helpers -/

section IccHelpers

private lemma icc_one_succ (t : ℕ) :
    Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
  ext s
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma sum_Icc_one_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 (t + 1), f s = (∑ s ∈ Finset.Icc 1 t, f s) + f (t + 1) := by
  rw [icc_one_succ, Finset.sum_insert (by simp), add_comm]

private lemma sum_Icc_one_eq_sub_one_add {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Icc 1 t, f s = (∑ s ∈ Finset.Icc 1 (t - 1), f s) + f t := by
  have ht_eq : t = (t - 1) + 1 := (Nat.sub_add_cancel ht).symm
  conv_lhs => rw [ht_eq]
  rw [sum_Icc_one_succ, ← ht_eq]

private lemma sum_Icc_one_sub {M : Type*} [AddCommGroup M] (g : ℕ → M) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, (g t - g (t - 1)) = g T - g 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_Icc_one_succ, ih, Nat.add_sub_cancel]
    abel

private lemma sum_Icc_one_succ_sub {M : Type*} [AddCommGroup M] (g : ℕ → M)
    {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 (T - 1), (g (t + 1) - g t) = g T - g 1 := by
  have hcongr : ∑ t ∈ Finset.Icc 1 (T - 1), (g (t + 1) - g t) =
      ∑ t ∈ Finset.Icc 1 (T - 1), (g (t + 1) - g (t - 1 + 1)) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    rw [Nat.sub_add_cancel ht1]
  rw [hcongr, sum_Icc_one_sub (fun k ↦ g (k + 1)) (T - 1), zero_add, Nat.sub_add_cancel hT]

private lemma sum_Icc_one_eq_first_add {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, f t = f 1 + ∑ t ∈ Finset.Icc 1 (T - 1), f (t + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, (Nat.sub_add_cancel hT).symm⟩
  rw [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_one_succ f (k + 1), ih (Nat.le_add_left 1 k),
      sum_Icc_one_succ (fun t ↦ f (t + 1)) k, add_assoc]

end IccHelpers

/-! ### Weighted prefix sums and online averages -/

section WeightedAvg

/-- 1-indexed cumulative weight prefix sum `∑ s ∈ Finset.Icc 1 t, α s` (`0` at `t = 0`). -/
def weightedPrefixSum (α : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t, α s

/-- Definitional unfolding of `Optimization.weightedPrefixSum`. -/
theorem weightedPrefixSum_def (α : ℕ → ℝ) (t : ℕ) :
    weightedPrefixSum α t = ∑ s ∈ Finset.Icc 1 t, α s :=
  rfl

/-- At `t = 0`, the 1-indexed weighted prefix sum vanishes. -/
@[simp, grind =]
theorem weightedPrefixSum_zero (α : ℕ → ℝ) : weightedPrefixSum α 0 = 0 := by
  simp [weightedPrefixSum]

/-- At `t = 1`, the 1-indexed weighted prefix sum equals `α 1`. -/
@[simp, grind =]
theorem weightedPrefixSum_one (α : ℕ → ℝ) : weightedPrefixSum α 1 = α 1 := by
  simp [weightedPrefixSum]

/-- One-step recurrence for `Optimization.weightedPrefixSum`. -/
theorem weightedPrefixSum_succ (α : ℕ → ℝ) (t : ℕ) :
    weightedPrefixSum α (t + 1) = weightedPrefixSum α t + α (t + 1) :=
  sum_Icc_one_succ α t

/-- Splitting off the `t`-th weight from `weightedPrefixSum α t` when `1 ≤ t`. -/
theorem weightedPrefixSum_eq_sub_one_add (α : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    weightedPrefixSum α t = weightedPrefixSum α (t - 1) + α t :=
  sum_Icc_one_eq_sub_one_add α ht

/-- Positivity of `weightedPrefixSum α t` when `1 ≤ t` and all weights on `1..t` are positive. -/
theorem weightedPrefixSum_pos {α : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hα : ∀ s ∈ Finset.Icc 1 t, 0 < α s) :
    0 < weightedPrefixSum α t :=
  Finset.sum_pos hα ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩

/-- Nonnegativity of `weightedPrefixSum α t` when all weights on `1..t` are nonnegative. -/
theorem weightedPrefixSum_nonneg {α : ℕ → ℝ} {t : ℕ}
    (hα : ∀ s ∈ Finset.Icc 1 t, 0 ≤ α s) :
    0 ≤ weightedPrefixSum α t :=
  Finset.sum_nonneg hα

/-- Closed-form triangular sum `∑_{s=1}^t s = t (t + 1) / 2` for linear weights `α s = s`. -/
theorem weightedPrefixSum_natCast (t : ℕ) :
    weightedPrefixSum (fun s : ℕ ↦ (s : ℝ)) t = (t : ℝ) * ((t : ℝ) + 1) / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [weightedPrefixSum_succ, ih]
    push_cast
    ring

/-- Step convex-mixing coefficient `α t / weightedPrefixSum α t`. -/
noncomputable def stepMixCoeff (α : ℕ → ℝ) (t : ℕ) : ℝ :=
  α t / weightedPrefixSum α t

/-- Definitional unfolding of `Optimization.stepMixCoeff`. -/
theorem stepMixCoeff_def (α : ℕ → ℝ) (t : ℕ) :
    stepMixCoeff α t = α t / weightedPrefixSum α t :=
  rfl

/-- At `t = 1` with `α 1 ≠ 0`, `stepMixCoeff α 1 = 1`. -/
theorem stepMixCoeff_one {α : ℕ → ℝ} (hα : α 1 ≠ 0) : stepMixCoeff α 1 = 1 := by
  rw [stepMixCoeff_def, weightedPrefixSum_one, div_self hα]

/-- Nonnegativity of `stepMixCoeff α t` under nonnegative weights on `1..t`. -/
theorem stepMixCoeff_nonneg {α : ℕ → ℝ} {t : ℕ}
    (hα : ∀ s ∈ Finset.Icc 1 t, 0 ≤ α s) :
    0 ≤ stepMixCoeff α t := by
  by_cases ht : 1 ≤ t
  · exact div_nonneg (hα t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)) (weightedPrefixSum_nonneg hα)
  · have ht0 : t = 0 := by omega
    subst ht0
    simp [stepMixCoeff_def]

/-- Upper bound `stepMixCoeff α t ≤ 1` when `1 ≤ t` and weights on `1..t` are nonnegative. -/
theorem stepMixCoeff_le_one {α : ℕ → ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hα : ∀ s ∈ Finset.Icc 1 t, 0 ≤ α s) :
    stepMixCoeff α t ≤ 1 := by
  rw [stepMixCoeff_def]
  have hsum_nn := weightedPrefixSum_nonneg hα
  by_cases hsum0 : weightedPrefixSum α t = 0
  · simp [hsum0]
  · have hsum_pos : 0 < weightedPrefixSum α t := lt_of_le_of_ne hsum_nn (Ne.symm hsum0)
    have hprev_nn : 0 ≤ weightedPrefixSum α (t - 1) := weightedPrefixSum_nonneg fun s hs ↦
      hα s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
        (Finset.mem_Icc.mp hs).2.trans (by omega)⟩)
    rw [div_le_one hsum_pos, weightedPrefixSum_eq_sub_one_add α ht]
    linarith

/-- 1-indexed weighted online average `(weightedPrefixSum α t)⁻¹ • ∑ s ∈ Finset.Icc 1 t, α s • x s`.
-/
noncomputable def weightedAvg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (α : ℕ → ℝ) (x : ℕ → E) (t : ℕ) : E :=
  (weightedPrefixSum α t)⁻¹ • ∑ s ∈ Finset.Icc 1 t, α s • x s

/-- Definitional unfolding of `Optimization.weightedAvg`. -/
theorem weightedAvg_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (α : ℕ → ℝ) (x : ℕ → E) (t : ℕ) :
    weightedAvg α x t = (weightedPrefixSum α t)⁻¹ • ∑ s ∈ Finset.Icc 1 t, α s • x s :=
  rfl

/-- At `t = 1` with `α 1 ≠ 0`, `weightedAvg α x 1 = x 1`. -/
theorem weightedAvg_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {α : ℕ → ℝ} (hα : α 1 ≠ 0) (x : ℕ → E) :
    weightedAvg α x 1 = x 1 := by
  rw [weightedAvg_def, weightedPrefixSum_one, Finset.Icc_self, Finset.sum_singleton,
    ← mul_smul, inv_mul_cancel₀ hα, one_smul]

private lemma weightedPrefixSum_smul_weightedAvg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {α : ℕ → ℝ} (x : ℕ → E) {m : ℕ} (hsum : weightedPrefixSum α m ≠ 0) :
    weightedPrefixSum α m • weightedAvg α x m = ∑ s ∈ Finset.Icc 1 m, α s • x s := by
  rw [weightedAvg_def, ← mul_smul, mul_inv_cancel₀ hsum, one_smul]

/-- Recursive convex-combination update satisfied by `Optimization.weightedAvg`. -/
theorem weightedAvg_succ_eq_mix {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {α : ℕ → ℝ} (x : ℕ → E) (t : ℕ)
    (hsum : weightedPrefixSum α t ≠ 0) (hsum_succ : weightedPrefixSum α (t + 1) ≠ 0) :
    weightedAvg α x (t + 1) =
      (1 - stepMixCoeff α (t + 1)) • weightedAvg α x t + stepMixCoeff α (t + 1) • x (t + 1) := by
  have h1 : 1 - stepMixCoeff α (t + 1) =
      (weightedPrefixSum α (t + 1))⁻¹ * weightedPrefixSum α t := by
    rw [stepMixCoeff_def]
    have hsucc_eq := weightedPrefixSum_succ α t
    field_simp [hsum_succ]
    linarith
  have h2 : stepMixCoeff α (t + 1) =
      (weightedPrefixSum α (t + 1))⁻¹ * α (t + 1) := by
    rw [stepMixCoeff_def, div_eq_inv_mul]
  rw [h1, h2, mul_smul, weightedPrefixSum_smul_weightedAvg x hsum,
    mul_smul, ← smul_add, ← sum_Icc_one_succ (fun s ↦ α s • x s) t, ← weightedAvg_def]

/-- Any 1-indexed sequence initialized at `xBar 1 = x 1` and updated via `stepMixCoeff` coincides
with `weightedAvg α x` on `1..T`. -/
theorem eq_weightedAvg_of_mix_recurrence {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {α : ℕ → ℝ} {x xBar : ℕ → E} {T : ℕ} (hT : 1 ≤ T)
    (hsum : ∀ t ∈ Finset.Icc 1 T, weightedPrefixSum α t ≠ 0)
    (h1 : xBar 1 = x 1)
    (hrec : ∀ t, 1 ≤ t → t < T →
      xBar (t + 1) = (1 - stepMixCoeff α (t + 1)) • xBar t + stepMixCoeff α (t + 1) • x (t + 1)) :
    ∀ t ∈ Finset.Icc 1 T, xBar t = weightedAvg α x t := by
  intro t ht
  induction t with
  | zero =>
    exfalso
    exact absurd (Finset.mem_Icc.mp ht).1 (by omega)
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have hα1 : α 1 ≠ 0 := by
        simpa [weightedPrefixSum_one] using hsum 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)
      rw [zero_add, h1, weightedAvg_one hα1]
    · have hk1 : 1 ≤ k := by omega
      have hkT : k < T := lt_of_lt_of_le (Nat.lt_succ_self k) (Finset.mem_Icc.mp ht).2
      have hk_mem : k ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hk1, hkT.le⟩
      rw [hrec k hk1 hkT, ih hk_mem,
        weightedAvg_succ_eq_mix x k (hsum k hk_mem) (hsum (k + 1) ht)]

private lemma convex_sum_mem {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {X : Set E} (hX : Convex ℝ X) {s : Finset ι} {w : ι → ℝ} {x : ι → E}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, x i ∈ X) :
    ∑ i ∈ s, w i • x i ∈ X := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hw_sum
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hw_sum ⊢
    by_cases hwa : w a = 1
    · have hrest : ∑ i ∈ s, w i = 0 := by linarith
      have hw0 : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
          hw_nn i (Finset.mem_insert_of_mem hi)).mp hrest
      have hsum0 : ∑ i ∈ s, w i • x i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hw0 i hi, zero_smul]
      rw [hwa, one_smul, hsum0, add_zero]
      exact hx a (Finset.mem_insert_self a s)
    · have hwa_le : w a ≤ 1 := by
        have : 0 ≤ ∑ i ∈ s, w i :=
          Finset.sum_nonneg fun i hi ↦ hw_nn i (Finset.mem_insert_of_mem hi)
        linarith
      have hrem_pos : 0 < 1 - w a := sub_pos.mpr (lt_of_le_of_ne hwa_le hwa)
      have hih : ∑ i ∈ s, (w i / (1 - w a)) • x i ∈ X := by
        refine ih (fun i hi ↦ div_nonneg (hw_nn i (Finset.mem_insert_of_mem hi)) hrem_pos.le)
          ?_ (fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))
        rw [← Finset.sum_div, div_eq_iff hrem_pos.ne']
        linarith
      have hcomb := hX (hx a (Finset.mem_insert_self a s)) hih
        (hw_nn a (Finset.mem_insert_self a s)) hrem_pos.le (add_sub_cancel (w a) 1)
      have hfactor : (1 - w a) • ∑ i ∈ s, (w i / (1 - w a)) • x i = ∑ i ∈ s, w i • x i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_smul, mul_div_cancel₀ _ hrem_pos.ne']
      rwa [hfactor] at hcomb

/-- Convex-set invariance of `Optimization.weightedAvg` under nonnegative weights with positive sum.
-/
theorem weightedAvg_mem_of_convex {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {X : Set E} (hX : Convex ℝ X) {α : ℕ → ℝ} {x : ℕ → E} {t : ℕ}
    (hα : ∀ s ∈ Finset.Icc 1 t, 0 ≤ α s) (hsum : 0 < weightedPrefixSum α t)
    (hx : ∀ s ∈ Finset.Icc 1 t, x s ∈ X) :
    weightedAvg α x t ∈ X := by
  have heq : weightedAvg α x t =
      ∑ s ∈ Finset.Icc 1 t, (α s / weightedPrefixSum α t) • x s := by
    rw [weightedAvg_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [div_eq_inv_mul, mul_smul]
  rw [heq]
  refine convex_sum_mem hX (fun s hs ↦ div_nonneg (hα s hs) hsum.le) ?_ hx
  rw [← Finset.sum_div, ← weightedPrefixSum_def, div_self hsum.ne']

/-- Fundamental iterate-difference decomposition for weighted averages (valid for any `xBar 0 : E`
since `weightedPrefixSum α 0 = 0`). -/
theorem smul_sub_eq_smul_sub_add_weightedPrefixSum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α : ℕ → ℝ} {x xBar : ℕ → E} {t : ℕ} (ht : 1 ≤ t)
    (hsum : weightedPrefixSum α t ≠ 0)
    (hprev : t = 1 ∨ weightedPrefixSum α (t - 1) ≠ 0)
    (hxBar : ∀ s ∈ Finset.Icc 1 t, xBar s = weightedAvg α x s) (xStar : E) :
    α t • (x t - xStar) =
      α t • (xBar t - xStar) + weightedPrefixSum α (t - 1) • (xBar t - xBar (t - 1)) := by
  have hxt : xBar t = weightedAvg α x t := hxBar t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)
  rcases hprev with rfl | hsum_prev
  · have hα1 : α 1 ≠ 0 := by simpa [weightedPrefixSum_one] using hsum
    simp [hxt, weightedAvg_one hα1]
  · have ht2 : 2 ≤ t := by
      by_contra hlt
      have ht1 : t = 1 := by omega
      subst ht1
      exact hsum_prev (weightedPrefixSum_zero α)
    have hprev_mem : t - 1 ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hxprev : xBar (t - 1) = weightedAvg α x (t - 1) := hxBar (t - 1) hprev_mem
    have hSt : weightedPrefixSum α t • xBar t = ∑ s ∈ Finset.Icc 1 t, α s • x s := by
      rw [hxt, weightedPrefixSum_smul_weightedAvg x hsum]
    have hSprev : weightedPrefixSum α (t - 1) • xBar (t - 1) =
        ∑ s ∈ Finset.Icc 1 (t - 1), α s • x s := by
      rw [hxprev, weightedPrefixSum_smul_weightedAvg x hsum_prev]
    have hsplit : ∑ s ∈ Finset.Icc 1 t, α s • x s =
        (∑ s ∈ Finset.Icc 1 (t - 1), α s • x s) + α t • x t :=
      sum_Icc_one_eq_sub_one_add (fun s ↦ α s • x s) ht
    have hcomb : α t • (xBar t - xStar) + weightedPrefixSum α (t - 1) • (xBar t - xBar (t - 1)) =
        (weightedPrefixSum α (t - 1) + α t) • xBar t -
          weightedPrefixSum α (t - 1) • xBar (t - 1) - α t • xStar := by
      rw [smul_sub, smul_sub, add_smul]
      abel
    rw [hcomb, ← weightedPrefixSum_eq_sub_one_add α ht, hSt, hSprev, hsplit, add_sub_cancel_left,
      ← smul_sub]

end WeightedAvg

/-! ### Anytime online-to-batch conversion -/

section OnlineToBatch

/-- **Anytime online-to-batch Bregman identity** (Joulani–Raj–György–Szepesvári 2020):
exact decomposition of `weightedPrefixSum α T * (f (xBar T) - f xStar)` into linearized gradient
regret minus comparator and iterate-drift Bregman divergences. -/
theorem onlineToBatch_bregman_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {α : ℕ → ℝ} {x xBar : ℕ → E} {T : ℕ} (hT : 1 ≤ T)
    (hα : ∀ t ∈ Finset.Icc 1 T, 0 < α t)
    (hxBar : ∀ t ∈ Finset.Icc 1 T, xBar t = weightedAvg α x t)
    (hf : ∀ t ∈ Finset.Icc 1 T, DifferentiableAt ℝ f (xBar t)) (xStar : E) :
    weightedPrefixSum α T * (f (xBar T) - f xStar) =
      (∑ t ∈ Finset.Icc 1 T, α t * ⟪∇ f (xBar t), x t - xStar⟫_ℝ) -
        (∑ t ∈ Finset.Icc 1 T, α t * bregmanDivergence f xStar (xBar t)) -
        (∑ t ∈ Finset.Icc 1 T,
          weightedPrefixSum α (t - 1) * bregmanDivergence f (xBar (t - 1)) (xBar t)) := by
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      weightedPrefixSum α t * (f (xBar t) - f xStar) -
        weightedPrefixSum α (t - 1) * (f (xBar (t - 1)) - f xStar) =
      α t * ⟪∇ f (xBar t), x t - xStar⟫_ℝ -
        α t * bregmanDivergence f xStar (xBar t) -
        weightedPrefixSum α (t - 1) * bregmanDivergence f (xBar (t - 1)) (xBar t) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hα_sub : ∀ s ∈ Finset.Icc 1 t, 0 < α s := fun s hs ↦
      hα s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans htT⟩)
    have hsum_ne : weightedPrefixSum α t ≠ 0 := (weightedPrefixSum_pos ht1 hα_sub).ne'
    have hprev_ne : t = 1 ∨ weightedPrefixSum α (t - 1) ≠ 0 := by
      by_cases h1 : t = 1
      · exact Or.inl h1
      · refine Or.inr (weightedPrefixSum_pos (by omega) fun s hs ↦ ?_).ne'
        exact hα_sub s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
          (Finset.mem_Icc.mp hs).2.trans (by omega)⟩)
    have hxBar_sub : ∀ s ∈ Finset.Icc 1 t, xBar s = weightedAvg α x s := fun s hs ↦
      hxBar s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans htT⟩)
    have hdecomp := smul_sub_eq_smul_sub_add_weightedPrefixSum ht1 hsum_ne hprev_ne hxBar_sub xStar
    have hinner : α t * ⟪∇ f (xBar t), x t - xStar⟫_ℝ =
        α t * ⟪∇ f (xBar t), xBar t - xStar⟫_ℝ +
          weightedPrefixSum α (t - 1) * ⟪∇ f (xBar t), xBar t - xBar (t - 1)⟫_ℝ := by
      have hin := congr_arg (fun v : E ↦ ⟪∇ f (xBar t), v⟫_ℝ) hdecomp
      simpa only [inner_add_right, inner_smul_right] using hin
    have hgrad := (hf t ht).hasGradientAt.hasFDerivAt
    have hb1 : bregmanDivergence f xStar (xBar t) =
        f xStar - f (xBar t) + ⟪∇ f (xBar t), xBar t - xStar⟫_ℝ := by
      rw [hgrad.bregmanDivergence_eq, InnerProductSpace.toDual_apply_apply,
        show xStar - xBar t = -(xBar t - xStar) by abel, inner_neg_right]
      ring
    have hb2 : bregmanDivergence f (xBar (t - 1)) (xBar t) =
        f (xBar (t - 1)) - f (xBar t) + ⟪∇ f (xBar t), xBar t - xBar (t - 1)⟫_ℝ := by
      rw [hgrad.bregmanDivergence_eq, InnerProductSpace.toDual_apply_apply,
        show xBar (t - 1) - xBar t = -(xBar t - xBar (t - 1)) by abel, inner_neg_right]
      ring
    rw [weightedPrefixSum_eq_sub_one_add α ht1, hinner, hb1, hb2]
    ring
  let g : ℕ → ℝ := fun t ↦ weightedPrefixSum α t * (f (xBar t) - f xStar)
  have htel : ∑ t ∈ Finset.Icc 1 T, (g t - g (t - 1)) =
      weightedPrefixSum α T * (f (xBar T) - f xStar) := by
    rw [sum_Icc_one_eq_first_add (fun t ↦ g t - g (t - 1)) hT]
    have hcongr : ∑ t ∈ Finset.Icc 1 (T - 1), (g (t + 1) - g (t + 1 - 1)) =
        ∑ t ∈ Finset.Icc 1 (T - 1), (g (t + 1) - g t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Nat.add_sub_cancel]
    rw [hcongr, sum_Icc_one_succ_sub g hT]
    simp [g]
  rw [← htel, Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_sub_distrib]

/-- Global `L`-Lipschitz gradients with respect to a dual-norm pair `(p, q)` imply
`TauCeti.IsSmoothWrt Set.univ p L f`. -/
theorem isSmoothWrt_of_dualNorm_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p q : E → ℝ} {L : ℝ} {f : E → ℝ}
    (hd : TauCeti.IsDualNormPair p q) (hL : 0 ≤ L)
    (hf : ∀ x : E, DifferentiableAt ℝ f x)
    (hlip : ∀ x y : E, q (∇ f x - ∇ f y) ≤ L * p (x - y)) :
    TauCeti.IsSmoothWrt Set.univ p L f := by
  refine ⟨fun x _ ↦ hf x, fun x _ y _ ↦ ?_⟩
  let γ : ℝ → E := AffineMap.lineMap x y
  let φ : ℝ → ℝ := fun t ↦ f (γ t)
  let φ' : ℝ → ℝ := fun t ↦ ⟪∇ f (γ t), y - x⟫_ℝ
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hcomp :=
      (hf (γ t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
    simpa only [Function.comp_def, φ, φ', InnerProductSpace.toDual_apply_apply] using hcomp
  let C : ℝ := L * (p (y - x)) ^ 2
  let ψ : ℝ → ℝ := fun t ↦ f x + φ' 0 * t + (C / 2) * t ^ 2 - φ t
  let ψ' : ℝ → ℝ := fun t ↦ φ' 0 + C * t - φ' t
  have hψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ f x + φ' 0 * r) (φ' 0) t := by
      simpa using ((hasDerivAt_id t).const_mul (φ' 0)).const_add (f x)
    have h2 : HasDerivAt (fun r : ℝ ↦ (C / 2) * r ^ 2) (C * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (C / 2) using 1
      push_cast
      ring
    exact (h1.add h2).sub (hφ t)
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := fun t _ ↦ (hψ t).continuousAt.continuousWithinAt
  have hψ'_nn : ∀ t ∈ interior (Icc (0 : ℝ) 1), 0 ≤ ψ' t := by
    intro t ht
    rw [interior_Icc] at ht
    have hγ0 : γ 0 = x := AffineMap.lineMap_apply_zero x y
    have hγ_sub : γ t - x = t • (y - x) := by
      simp only [γ, AffineMap.lineMap_apply_module]
      module
    have hdiff : φ' t - φ' 0 = ⟪y - x, ∇ f (γ t) - ∇ f x⟫_ℝ := by
      simp only [φ', hγ0]
      rw [← inner_sub_left, real_inner_comm]
    have hprod_eq : p (y - x) * p (γ t - x) = (p (y - x)) ^ 2 * t := by
      rw [hγ_sub, hd.smul_left t (y - x), abs_of_nonneg ht.1.le]
      ring
    have hL_mul : L * (p (y - x) * p (γ t - x)) ≤ C * t := by
      have hm := mul_le_mul_of_nonneg_left (le_of_eq hprod_eq) hL
      simpa only [C, mul_assoc] using hm
    have hbound : φ' t - φ' 0 ≤ C * t := by
      calc
        φ' t - φ' 0 = ⟪y - x, ∇ f (γ t) - ∇ f x⟫_ℝ := hdiff
        _ ≤ p (y - x) * q (∇ f (γ t) - ∇ f x) := hd.inner_le _ _
        _ ≤ p (y - x) * (L * p (γ t - x)) :=
          mul_le_mul_of_nonneg_left (hlip (γ t) x) (hd.nonneg_left (y - x))
        _ = L * (p (y - x) * p (γ t - x)) := by ring
        _ ≤ C * t := hL_mul
    simp only [ψ']
    linarith
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hψ_cont
    (fun t _ ↦ (hψ t).hasDerivWithinAt) hψ'_nn
  have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hγ1 : γ 1 = y := AffineMap.lineMap_apply_one x y
  have hγ0 : γ 0 = x := AffineMap.lineMap_apply_zero x y
  simp only [ψ, φ, φ', C, hγ0, hγ1] at h01
  rw [(hf x).hasGradientAt.hasFDerivAt.bregmanDivergence_eq y, InnerProductSpace.toDual_apply_apply]
  linarith

/-- Smooth anytime online-to-batch suboptimality upper bound from a Bregman lower bound
`(q (∇ f u - ∇ f v)) ^ 2 ≤ 2 * L * bregmanDivergence f u v` on `X`. -/
theorem onlineToBatch_sub_le_of_bregman_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : Set E} {f : E → ℝ} {q : E → ℝ} {L : ℝ}
    {α : ℕ → ℝ} {x xBar : ℕ → E} {T : ℕ} (hT : 1 ≤ T) (hL : 0 < L)
    (hq_neg : ∀ v : E, q (-v) = q v)
    (hα : ∀ t ∈ Finset.Icc 1 T, 0 < α t)
    (hxBar : ∀ t ∈ Finset.Icc 1 T, xBar t = weightedAvg α x t)
    (hf : ∀ t ∈ Finset.Icc 1 T, DifferentiableAt ℝ f (xBar t))
    {xStar : E} (hxStar : xStar ∈ X)
    (hxBar_mem : ∀ t ∈ Finset.Icc 1 T, xBar t ∈ X)
    (hbreg : ∀ u ∈ X, ∀ v ∈ X, (q (∇ f u - ∇ f v)) ^ 2 ≤ 2 * L * bregmanDivergence f u v) :
    f (xBar T) - f xStar ≤
      (weightedPrefixSum α T)⁻¹ *
        ((∑ t ∈ Finset.Icc 1 T, α t * ⟪∇ f (xBar t), x t - xStar⟫_ℝ) -
          (∑ t ∈ Finset.Icc 1 T, (α t / (2 * L)) * (q (∇ f (xBar t) - ∇ f xStar)) ^ 2) -
          (∑ t ∈ Finset.Icc 1 T,
            (weightedPrefixSum α (t - 1) / (2 * L)) *
              (q (∇ f (xBar (t - 1)) - ∇ f (xBar t))) ^ 2)) := by
  have h2L : 0 < 2 * L := by positivity
  have hdiv_le : ∀ {c : ℝ} {u v : E}, 0 ≤ c → u ∈ X → v ∈ X →
      (c / (2 * L)) * (q (∇ f u - ∇ f v)) ^ 2 ≤ c * bregmanDivergence f u v := by
    intro c u v hc hu hv
    have hq_le : (q (∇ f u - ∇ f v)) ^ 2 / (2 * L) ≤ bregmanDivergence f u v := by
      rw [div_le_iff₀ h2L]
      linarith [hbreg u hu v hv]
    have hmul := mul_le_mul_of_nonneg_left hq_le hc
    calc
      (c / (2 * L)) * (q (∇ f u - ∇ f v)) ^ 2 = c * ((q (∇ f u - ∇ f v)) ^ 2 / (2 * L)) := by
        ring
      _ ≤ c * bregmanDivergence f u v := hmul
  have hsum1 : ∑ t ∈ Finset.Icc 1 T, (α t / (2 * L)) * (q (∇ f (xBar t) - ∇ f xStar)) ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 T, α t * bregmanDivergence f xStar (xBar t) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hneg : q (∇ f (xBar t) - ∇ f xStar) = q (∇ f xStar - ∇ f (xBar t)) := by
      rw [← hq_neg (∇ f xStar - ∇ f (xBar t)), neg_sub]
    rw [hneg]
    exact hdiv_le (hα t ht).le hxStar (hxBar_mem t ht)
  have hsum2 :
      ∑ t ∈ Finset.Icc 1 T,
        (weightedPrefixSum α (t - 1) / (2 * L)) * (q (∇ f (xBar (t - 1)) - ∇ f (xBar t))) ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 T,
        weightedPrefixSum α (t - 1) * bregmanDivergence f (xBar (t - 1)) (xBar t) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    by_cases h1 : t = 1
    · subst h1
      simp
    · have hprev_mem : t - 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hprev_nn : 0 ≤ weightedPrefixSum α (t - 1) := weightedPrefixSum_nonneg fun s hs ↦
        (hα s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
          (Finset.mem_Icc.mp hs).2.trans (by omega)⟩)).le
      exact hdiv_le hprev_nn (hxBar_mem (t - 1) hprev_mem) (hxBar_mem t ht)
  have heq := onlineToBatch_bregman_eq hT hα hxBar hf xStar
  have hAT_pos : 0 < weightedPrefixSum α T := weightedPrefixSum_pos hT hα
  have hmul_le : weightedPrefixSum α T * (f (xBar T) - f xStar) ≤
      (∑ t ∈ Finset.Icc 1 T, α t * ⟪∇ f (xBar t), x t - xStar⟫_ℝ) -
        (∑ t ∈ Finset.Icc 1 T, (α t / (2 * L)) * (q (∇ f (xBar t) - ∇ f xStar)) ^ 2) -
        (∑ t ∈ Finset.Icc 1 T,
          (weightedPrefixSum α (t - 1) / (2 * L)) *
            (q (∇ f (xBar (t - 1)) - ∇ f (xBar t))) ^ 2) := by
    linarith
  have hinv := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hAT_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hAT_pos.ne', one_mul] at hinv

/-- **Smooth anytime online-to-batch suboptimality upper bound** for a convex potential `f` with
`L`-Lipschitz gradient with respect to a dual-norm pair `(p, q)` (`0 < L`). -/
theorem onlineToBatch_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p q : E → ℝ} {L : ℝ} {f : E → ℝ} {α : ℕ → ℝ} {x xBar : ℕ → E} {T : ℕ}
    (hT : 1 ≤ T) (hd : TauCeti.IsDualNormPair p q) (hL : 0 < L)
    (hα : ∀ t ∈ Finset.Icc 1 T, 0 < α t)
    (hxBar : ∀ t ∈ Finset.Icc 1 T, xBar t = weightedAvg α x t)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : ∀ x : E, DifferentiableAt ℝ f x)
    (hlip : ∀ x y : E, q (∇ f x - ∇ f y) ≤ L * p (x - y)) (xStar : E) :
    f (xBar T) - f xStar ≤
      (weightedPrefixSum α T)⁻¹ *
        ((∑ t ∈ Finset.Icc 1 T, α t * ⟪∇ f (xBar t), x t - xStar⟫_ℝ) -
          (∑ t ∈ Finset.Icc 1 T, (α t / (2 * L)) * (q (∇ f (xBar t) - ∇ f xStar)) ^ 2) -
          (∑ t ∈ Finset.Icc 1 T,
            (weightedPrefixSum α (t - 1) / (2 * L)) *
              (q (∇ f (xBar (t - 1)) - ∇ f (xBar t))) ^ 2)) := by
  have hf_sm := isSmoothWrt_of_dualNorm_lipschitzGrad hd hL.le hf_diff hlip
  exact onlineToBatch_sub_le_of_bregman_ge hT hL hd.neg_right hα hxBar (fun t _ ↦ hf_diff _)
    (Set.mem_univ xStar) (fun _ _ ↦ Set.mem_univ _)
    fun u _ v _ ↦ TauCeti.dual_norm_gradient_sub_sq_le_two_mul_bregman hd hL hf_conv hf_sm u v

end OnlineToBatch

/-! ### Adaptive-Optimistic FTRL objective, existence, and regret bound -/

section AoFtrl

/-- Regularized linear subproblem objective `w ↦ ⟪v, w⟫_ℝ + (1 / (2 * β)) * (p w) ^ 2` for AO-FTRL.
-/
noncomputable def aoftrlObj {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (p : W → ℝ) (v : W) (β : ℝ) (w : W) : ℝ :=
  ⟪v, w⟫_ℝ + (1 / (2 * β)) * (p w) ^ 2

/-- Definitional unfolding of `Optimization.aoftrlObj`. -/
theorem aoftrlObj_def {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (p : W → ℝ) (v : W) (β : ℝ) :
    aoftrlObj p v β = fun w ↦ ⟪v, w⟫_ℝ + (1 / (2 * β)) * (p w) ^ 2 :=
  rfl

/-- Pointwise evaluation of `Optimization.aoftrlObj`. -/
@[simp, grind =]
theorem aoftrlObj_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (p : W → ℝ) (v : W) (β : ℝ) (w : W) :
    aoftrlObj p v β w = ⟪v, w⟫_ℝ + (1 / (2 * β)) * (p w) ^ 2 :=
  rfl

/-- Evaluation of `Optimization.aoftrlObj` at `0` when `p 0 = 0`. -/
theorem aoftrlObj_zero {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {p : W → ℝ} (hp0 : p 0 = 0) (v : W) (β : ℝ) :
    aoftrlObj p v β 0 = 0 := by
  simp [aoftrlObj, hp0]

/-- Cumulative hinted gradient vector `(∑ s ∈ Finset.Icc 1 (t - 1), α s • g s) + α t • gHint t`.
-/
def aoftrlCumVec {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (α : ℕ → ℝ) (g gHint : ℕ → W) (t : ℕ) : W :=
  (∑ s ∈ Finset.Icc 1 (t - 1), α s • g s) + α t • gHint t

/-- Definitional unfolding of `Optimization.aoftrlCumVec`. -/
theorem aoftrlCumVec_def {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (α : ℕ → ℝ) (g gHint : ℕ → W) (t : ℕ) :
    aoftrlCumVec α g gHint t = (∑ s ∈ Finset.Icc 1 (t - 1), α s • g s) + α t • gHint t :=
  rfl

/-- Round-`t` Adaptive-Optimistic FTRL objective `aoftrlObj p (aoftrlCumVec α g gHint t) β`. -/
noncomputable def aoftrlStepObj {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (p : W → ℝ) (α : ℕ → ℝ) (g gHint : ℕ → W) (β : ℝ) (t : ℕ) (w : W) : ℝ :=
  aoftrlObj p (aoftrlCumVec α g gHint t) β w

/-- Definitional unfolding of `Optimization.aoftrlStepObj`. -/
theorem aoftrlStepObj_def {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (p : W → ℝ) (α : ℕ → ℝ) (g gHint : ℕ → W) (β : ℝ) (t : ℕ) :
    aoftrlStepObj p α g gHint β t = aoftrlObj p (aoftrlCumVec α g gHint t) β :=
  rfl

/-- Pointwise evaluation of `Optimization.aoftrlStepObj`. -/
@[simp, grind =]
theorem aoftrlStepObj_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (p : W → ℝ) (α : ℕ → ℝ) (g gHint : ℕ → W) (β : ℝ) (t : ℕ) (w : W) :
    aoftrlStepObj p α g gHint β t w =
      ⟪aoftrlCumVec α g gHint t, w⟫_ℝ + (1 / (2 * β)) * (p w) ^ 2 :=
  rfl

/-- On any convex subset `WSet` of a real inner product space, `w ↦ (1 / 2) * ‖w‖ ^ 2` is
`1`-strongly convex with respect to `norm`. -/
theorem strongConvexOn_half_norm_sq_hilbert {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {WSet : Set W} (hW : Convex ℝ WSet) :
    TauCeti.IsStronglyConvexWrt WSet norm 1 (fun w ↦ (1 / 2) * ‖w‖ ^ 2) := by
  rw [TauCeti.isStronglyConvexWrt_iff_bregmanDivergence_ge hW
    (fun c v ↦ by rw [norm_smul, Real.norm_eq_abs])
    (fun x _ ↦ (hasFDerivAt_half_norm_sq x).differentiableAt)]
  intro x _ y _
  rw [bregmanDivergence_half_norm_sq]

/-- `(1 / β)`-strong convexity of `aoftrlObj p v β` on `WSet` with respect to `p` when
`w ↦ (1 / 2) * (p w) ^ 2` is `1`-strongly convex on `WSet` with respect to `p` and `0 < β`. -/
theorem strongConvexOn_aoftrlObj {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {WSet : Set W} {p : W → ℝ} (v : W) {β : ℝ} (hβ : 0 < β)
    (hpsi : TauCeti.IsStronglyConvexWrt WSet p 1 (fun w ↦ (1 / 2) * (p w) ^ 2)) :
    TauCeti.IsStronglyConvexWrt WSet p (1 / β) (aoftrlObj p v β) := by
  have hscaled := hpsi.const_mul (by positivity : 0 ≤ 1 / β)
  refine ⟨hpsi.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsc := hscaled.2 hx hy ha hb hab
  dsimp only at hsc
  have hlin : ⟪v, a • x + b • y⟫_ℝ = a * ⟪v, x⟫_ℝ + b * ⟪v, y⟫_ℝ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hcoef : (1 / β) * ((1 / 2) * (p x) ^ 2) = (1 / (2 * β)) * (p x) ^ 2 := by ring
  have hcoef_y : (1 / β) * ((1 / 2) * (p y) ^ 2) = (1 / (2 * β)) * (p y) ^ 2 := by ring
  have hcoef_m : (1 / β) * ((1 / 2) * (p (a • x + b • y)) ^ 2) =
      (1 / (2 * β)) * (p (a • x + b • y)) ^ 2 := by ring
  have hcoef_xy : 1 / β * 1 / 2 * (p (x - y)) ^ 2 = 1 / β / 2 * (p (x - y)) ^ 2 := by ring
  rw [hcoef, hcoef_y, hcoef_m, hcoef_xy] at hsc
  simp only [aoftrlObj_apply, hlin]
  linarith

/-- Continuity of `aoftrlObj p v β` on `WSet` when `p` is continuous on `WSet`. -/
theorem continuousOn_aoftrlObj {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {WSet : Set W} {p : W → ℝ} (v : W) (β : ℝ) (hp : ContinuousOn p WSet) :
    ContinuousOn (aoftrlObj p v β) WSet := by
  rw [aoftrlObj_def]
  exact (by fun_prop : Continuous fun w : W ↦ ⟪v, w⟫_ℝ).continuousOn.add
    (continuousOn_const.mul (hp.pow 2))

private lemma eq_of_isMinOn_of_strictConvexOn {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {WSet : Set W} {F : W → ℝ} {w₁ w₂ : W}
    (hF : StrictConvexOn ℝ WSet F) (hw₁ : w₁ ∈ WSet) (hw₂ : w₂ ∈ WSet)
    (hmin₁ : IsMinOn F WSet w₁) (hmin₂ : IsMinOn F WSet w₂) :
    w₁ = w₂ := by
  by_contra hne
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid : (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂ ∈ WSet :=
    hF.1 hw₁ hw₂ hhalf.le hhalf.le hsum
  have hlt := hF.2 hw₁ hw₂ hne hhalf hhalf hsum
  simp only [smul_eq_mul] at hlt
  have h1 : F w₁ ≤ F ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) := hmin₁ hmid
  have h2 : F w₂ ≤ F w₁ := hmin₂ hw₁
  linarith

/-- **Existence and uniqueness of the Hilbert-space AO-FTRL minimizer** on an arbitrary nonempty
closed convex set `WSet` in finite dimensions via coercivity on `WSet ∩ Metric.closedBall 0 R`. -/
theorem existsUnique_isMinOn_aoftrlObj_hilbert {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {WSet : Set W} (v : W) {β : ℝ}
    (hW_closed : IsClosed WSet) (hW_conv : Convex ℝ WSet) (hW_ne : WSet.Nonempty)
    (hβ : 0 < β) :
    ∃! w, w ∈ WSet ∧ IsMinOn (aoftrlObj norm v β) WSet w := by
  let f : W → ℝ := aoftrlObj norm v β
  obtain ⟨w₀, hw₀⟩ := hW_ne
  let R : ℝ := max 1 (max ‖w₀‖ (2 * β * (‖v‖ + |f w₀| + 1)))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRw₀ : ‖w₀‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRβ : 2 * β * (‖v‖ + |f w₀| + 1) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  let K : Set W := WSet ∩ Metric.closedBall 0 R
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    (hW_closed.inter Metric.isClosed_closedBall)
    (Metric.isBounded_closedBall.subset Set.inter_subset_right)
  have hw₀K : w₀ ∈ K := ⟨hw₀, by simpa [Metric.mem_closedBall, dist_zero_right] using hRw₀⟩
  have hf_cont : ContinuousOn f K := continuousOn_aoftrlObj v β continuous_norm.continuousOn
  obtain ⟨w, hwK, hminK⟩ := hK_comp.exists_isMinOn ⟨w₀, hw₀K⟩ hf_cont
  have hcoercive : ∀ y : W, y ∉ Metric.closedBall 0 R → f w₀ < f y := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have hy1 : 1 < ‖y‖ := lt_of_le_of_lt hR1 hy
    have hyβ : 2 * β * (‖v‖ + |f w₀| + 1) < ‖y‖ := lt_of_le_of_lt hRβ hy
    have hcs : -‖v‖ * ‖y‖ ≤ ⟪v, y⟫_ℝ := by
      have habs : |⟪v, y⟫_ℝ| ≤ ‖v‖ * ‖y‖ := abs_real_inner_le_norm v y
      linarith [(abs_le.mp habs).1]
    have hquad_gt : ‖y‖ * (‖v‖ + |f w₀| + 1) < (1 / (2 * β)) * ‖y‖ ^ 2 := by
      have h2β : 0 < 2 * β := by positivity
      have hmul : ‖y‖ * (2 * β * (‖v‖ + |f w₀| + 1)) < ‖y‖ * ‖y‖ :=
        mul_lt_mul_of_pos_left hyβ (zero_lt_one.trans hy1)
      have hlhs : (‖y‖ * (‖v‖ + |f w₀| + 1)) * (2 * β) =
          ‖y‖ * (2 * β * (‖v‖ + |f w₀| + 1)) := by
        ring
      have hrhs : ((1 / (2 * β)) * ‖y‖ ^ 2) * (2 * β) = ‖y‖ * ‖y‖ := by
        field_simp [hβ.ne']
      exact (mul_lt_mul_iff_left₀ h2β).mp (by linarith)
    have hlin_gt : ‖v‖ * ‖y‖ + |f w₀| + 1 < ‖y‖ * (‖v‖ + |f w₀| + 1) := by
      have hpos : 0 < |f w₀| + 1 := by positivity
      nlinarith
    have hw₀_le : ⟪v, w₀⟫_ℝ + (1 / (2 * β)) * ‖w₀‖ ^ 2 ≤ |f w₀| := le_abs_self (f w₀)
    simp only [f, aoftrlObj_apply]
    linarith
  have hminW : IsMinOn f WSet w := by
    intro y hy
    by_cases hyB : y ∈ Metric.closedBall 0 R
    · exact hminK ⟨hy, hyB⟩
    · have hw_le : f w ≤ f w₀ := hminK hw₀K
      exact hw_le.trans (hcoercive y hyB).le
  refine ⟨w, ⟨hwK.1, hminW⟩, fun z ⟨hzW, hminz⟩ ↦ ?_⟩
  have hsc := strongConvexOn_aoftrlObj v hβ (strongConvexOn_half_norm_sq_hilbert hW_conv)
  have hstrict : StrictConvexOn ℝ WSet f :=
    (TauCeti.isStronglyConvexWrt_norm_iff.mp hsc).strictConvexOn (by positivity)
  exact eq_of_isMinOn_of_strictConvexOn hstrict hzW hwK.1 hminz hminW

/-- Canonical Adaptive-Optimistic FTRL step operator returning a minimizer of
`aoftrlStepObj p α g gHint β t` on `WSet` whenever one exists, and `0` otherwise. -/
noncomputable def aoftrlStep {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (WSet : Set W) (p : W → ℝ) (α : ℕ → ℝ) (g gHint : ℕ → W) (β : ℝ) (t : ℕ) : W :=
  @dite W (∃ w ∈ WSet, IsMinOn (aoftrlStepObj p α g gHint β t) WSet w)
    (Classical.propDecidable _) Classical.choose (fun _ ↦ 0)

/-- Definitional unfolding of `Optimization.aoftrlStep`. -/
theorem aoftrlStep_def {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (WSet : Set W) (p : W → ℝ) (α : ℕ → ℝ) (g gHint : ℕ → W) (β : ℝ) (t : ℕ) :
    aoftrlStep WSet p α g gHint β t =
      @dite W (∃ w ∈ WSet, IsMinOn (aoftrlStepObj p α g gHint β t) WSet w)
        (Classical.propDecidable _) Classical.choose (fun _ ↦ 0) :=
  rfl

/-- Feasibility of `aoftrlStep` whenever a minimizer exists on `WSet`. -/
theorem aoftrlStep_mem_of_exists {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {WSet : Set W} {p : W → ℝ} {α : ℕ → ℝ} {g gHint : ℕ → W} {β : ℝ} {t : ℕ}
    (h : ∃ w ∈ WSet, IsMinOn (aoftrlStepObj p α g gHint β t) WSet w) :
    aoftrlStep WSet p α g gHint β t ∈ WSet := by
  rw [aoftrlStep_def, dite_eq_left h]
  exact (Classical.choose_spec h).1

/-- Optimality of `aoftrlStep` whenever a minimizer exists on `WSet`. -/
theorem isMinOn_aoftrlStep_of_exists {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {WSet : Set W} {p : W → ℝ} {α : ℕ → ℝ} {g gHint : ℕ → W} {β : ℝ} {t : ℕ}
    (h : ∃ w ∈ WSet, IsMinOn (aoftrlStepObj p α g gHint β t) WSet w) :
    IsMinOn (aoftrlStepObj p α g gHint β t) WSet (aoftrlStep WSet p α g gHint β t) := by
  rw [aoftrlStep_def, dite_eq_left h]
  exact (Classical.choose_spec h).2

/-- Feasibility of `aoftrlStep WSet norm α g gHint β t` on a nonempty closed convex set `WSet` in
finite dimensions for `0 < β`. -/
theorem aoftrlStep_mem {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {WSet : Set W} (α : ℕ → ℝ) (g gHint : ℕ → W) {β : ℝ} (t : ℕ)
    (hW_closed : IsClosed WSet) (hW_conv : Convex ℝ WSet) (hW_ne : WSet.Nonempty) (hβ : 0 < β) :
    aoftrlStep WSet norm α g gHint β t ∈ WSet :=
  aoftrlStep_mem_of_exists
    (existsUnique_isMinOn_aoftrlObj_hilbert (aoftrlCumVec α g gHint t)
      hW_closed hW_conv hW_ne hβ).exists

/-- Optimality of `aoftrlStep WSet norm α g gHint β t` on a nonempty closed convex set `WSet` in
finite dimensions for `0 < β`. -/
theorem isMinOn_aoftrlStep {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {WSet : Set W} (α : ℕ → ℝ) (g gHint : ℕ → W) {β : ℝ} (t : ℕ)
    (hW_closed : IsClosed WSet) (hW_conv : Convex ℝ WSet) (hW_ne : WSet.Nonempty) (hβ : 0 < β) :
    IsMinOn (aoftrlStepObj norm α g gHint β t) WSet (aoftrlStep WSet norm α g gHint β t) :=
  isMinOn_aoftrlStep_of_exists
    (existsUnique_isMinOn_aoftrlObj_hilbert (aoftrlCumVec α g gHint t)
      hW_closed hW_conv hW_ne hβ).exists

/-- Uniqueness identification of `aoftrlStep WSet norm` with any minimizer `w ∈ WSet`. -/
theorem aoftrlStep_eq_of_isMinOn {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {WSet : Set W} {α : ℕ → ℝ} {g gHint : ℕ → W} {β : ℝ} {t : ℕ} {w : W}
    (hW_conv : Convex ℝ WSet) (hβ : 0 < β) (hw : w ∈ WSet)
    (hmin : IsMinOn (aoftrlStepObj norm α g gHint β t) WSet w) :
    aoftrlStep WSet norm α g gHint β t = w := by
  have hex : ∃ z ∈ WSet, IsMinOn (aoftrlStepObj norm α g gHint β t) WSet z := ⟨w, hw, hmin⟩
  have hsc := strongConvexOn_aoftrlObj (aoftrlCumVec α g gHint t) hβ
    (strongConvexOn_half_norm_sq_hilbert hW_conv)
  have hstrict : StrictConvexOn ℝ WSet (aoftrlStepObj norm α g gHint β t) :=
    (TauCeti.isStronglyConvexWrt_norm_iff.mp hsc).strictConvexOn (by positivity)
  exact eq_of_isMinOn_of_strictConvexOn hstrict (aoftrlStep_mem_of_exists hex) hw
    (isMinOn_aoftrlStep_of_exists hex) hmin

private lemma aoftrlObj_norm_sub_eq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (v : W) {β : ℝ} (hβ : 0 < β) (y : W) :
    aoftrlObj norm v β y - aoftrlObj norm v β ((-β) • v) =
      (1 / (2 * β)) * ‖y - (-β) • v‖ ^ 2 := by
  have hnorm_v : ‖(-β) • v‖ ^ 2 = β ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hβ, mul_pow]
  have hinner_v : ⟪v, (-β) • v⟫_ℝ = -β * ‖v‖ ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hdiff : y - (-β) • v = y + β • v := by
    rw [neg_smul, sub_neg_eq_add]
  have hnorm_diff : ‖y - (-β) • v‖ ^ 2 = ‖y‖ ^ 2 + 2 * β * ⟪v, y⟫_ℝ + β ^ 2 * ‖v‖ ^ 2 := by
    rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hβ.le, inner_smul_right,
      real_inner_comm]
    ring
  simp only [aoftrlObj_apply, hnorm_v, hinner_v, hnorm_diff]
  field_simp [hβ.ne']
  ring

/-- Closed-form unconstrained characterization: `w` minimizes `aoftrlObj norm v β` over `Set.univ`
(`0 < β`) if and only if `w = (-β) • v`. -/
theorem isMinOn_aoftrlObj_univ_iff {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (v : W) {β : ℝ} (hβ : 0 < β) (w : W) :
    IsMinOn (aoftrlObj norm v β) Set.univ w ↔ w = (-β) • v := by
  constructor
  · intro hmin
    have hle : aoftrlObj norm v β w ≤ aoftrlObj norm v β ((-β) • v) := hmin (Set.mem_univ _)
    have hdiff := aoftrlObj_norm_sub_eq v hβ w
    have hpos : 0 < 1 / (2 * β) := by positivity
    have hsq : ‖w - (-β) • v‖ ^ 2 ≤ 0 := by nlinarith
    have h0 : ‖w - (-β) • v‖ = 0 := by nlinarith [norm_nonneg (w - (-β) • v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · rintro rfl y -
    change aoftrlObj norm v β ((-β) • v) ≤ aoftrlObj norm v β y
    have hdiff := aoftrlObj_norm_sub_eq v hβ y
    have hnn : 0 ≤ (1 / (2 * β)) * ‖y - (-β) • v‖ ^ 2 := by positivity
    linarith

/-- Any minimizer `w` of `aoftrlObj norm v β` over `WSet` (`0 < β`) that lies in `interior WSet`
equals `(-β) • v`. -/
theorem eq_neg_smul_of_isMinOn_aoftrlObj_of_mem_interior {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {WSet : Set W} (v : W) {β : ℝ} (hβ : 0 < β) {w : W}
    (hmin : IsMinOn (aoftrlObj norm v β) WSet w) (hw_int : w ∈ interior WSet) :
    w = (-β) • v := by
  let wStar : W := (-β) • v
  let u : W := w - wStar
  have hnhds : WSet ∈ 𝓝 w := mem_interior_iff_mem_nhds.mp hw_int
  have hcont : Continuous (fun t : ℝ ↦ w - t • u) := by fun_prop
  have ht_nhds : {t : ℝ | w - t • u ∈ WSet} ∈ 𝓝 (0 : ℝ) := by
    have h0 : w - (0 : ℝ) • u = w := by simp
    exact hcont.continuousAt.preimage_mem_nhds (by simpa [h0] using hnhds)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp ht_nhds
  let t : ℝ := min (1 / 2) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_mem : w - t • u ∈ WSet := by
    apply hδ_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hle : aoftrlObj norm v β w ≤ aoftrlObj norm v β (w - t • u) := hmin ht_mem
  have hsub_u : (w - t • u) - wStar = (1 - t) • u := by
    simp only [u]
    module
  have hnorm_u : ‖(w - t • u) - wStar‖ ^ 2 = (1 - t) ^ 2 * ‖u‖ ^ 2 := by
    rw [hsub_u, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]
  have hd1 : aoftrlObj norm v β w - aoftrlObj norm v β wStar = (1 / (2 * β)) * ‖u‖ ^ 2 :=
    aoftrlObj_norm_sub_eq v hβ w
  have hd2 : aoftrlObj norm v β (w - t • u) - aoftrlObj norm v β wStar =
      (1 / (2 * β)) * ‖(w - t • u) - wStar‖ ^ 2 :=
    aoftrlObj_norm_sub_eq v hβ (w - t • u)
  rw [hnorm_u] at hd2
  have hquad : (1 - (1 - t) ^ 2) * ((1 / (2 * β)) * ‖u‖ ^ 2) ≤ 0 := by
    have hdiff : (1 / (2 * β)) * ‖u‖ ^ 2 ≤ (1 - t) ^ 2 * ((1 / (2 * β)) * ‖u‖ ^ 2) := by
      linarith
    linarith
  have hfac_pos : 0 < (1 - (1 - t) ^ 2) * (1 / (2 * β)) := by
    have h1 : 0 < 1 - (1 - t) ^ 2 := by nlinarith
    positivity
  have hmul_le : ((1 - (1 - t) ^ 2) * (1 / (2 * β))) * ‖u‖ ^ 2 ≤ 0 := by linarith
  have hu_sq : ‖u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hmul_le hfac_pos
  have hu0 : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
  exact sub_eq_zero.mp (norm_eq_zero.mp hu0)

private lemma isMinOn_stronglyConvexWrt_gap {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {WSet : Set W} {p : W → ℝ} {σ : ℝ} {f : W → ℝ} {w y : W}
    (hf : TauCeti.IsStronglyConvexWrt WSet p σ f) (hw : w ∈ WSet) (hy : y ∈ WSet)
    (hmin : IsMinOn f WSet w) :
    f w + σ / 2 * (p (w - y)) ^ 2 ≤ f y := by
  have hslope : ∀ t ∈ Ioo (0 : ℝ) 1,
      (1 - t) * (σ / 2 * (p (w - y)) ^ 2) ≤ f y - f w := by
    intro t ht
    have hmem : (1 - t) • w + t • y ∈ WSet :=
      hf.1 hw hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hle : f w ≤ f ((1 - t) • w + t • y) := hmin hmem
    have hsc := hf.2 hw hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hprod : t * ((1 - t) * (σ / 2 * (p (w - y)) ^ 2)) ≤ t * (f y - f w) := by
      linarith
    exact le_of_mul_le_mul_left hprod ht.1
  have htend : Tendsto (fun t : ℝ ↦ (1 - t) * (σ / 2 * (p (w - y)) ^ 2))
      (𝓝[>] 0) (𝓝 ((1 - 0) * (σ / 2 * (p (w - y)) ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hlim := le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
  simp only [sub_zero, one_mul] at hlim
  linarith

/-- **Adaptive-Optimistic FTRL Regret Bound** for an arbitrary dual-norm pair `(p, q)` and
nonincreasing positive step sizes `β 1 ≥ β 2 ≥ ⋯ ≥ β T > 0`. -/
theorem aoftrl_regret_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {WSet : Set W} {p q : W → ℝ} {α : ℕ → ℝ} {g gHint : ℕ → W} {β : ℕ → ℝ} {w : ℕ → W}
    {T : ℕ} {u : W} (hT : 1 ≤ T) (hd : TauCeti.IsDualNormPair p q)
    (hpsi : TauCeti.IsStronglyConvexWrt WSet p 1 (fun w ↦ (1 / 2) * (p w) ^ 2))
    (hβ_pos : ∀ t ∈ Finset.Icc 1 T, 0 < β t)
    (hβ_anti : ∀ s t, 1 ≤ s → s ≤ t → t ≤ T → β t ≤ β s)
    (hw : ∀ t ∈ Finset.Icc 1 T, w t ∈ WSet ∧ IsMinOn (aoftrlStepObj p α g gHint (β t) t) WSet (w t))
    (hu : u ∈ WSet) :
    ∑ t ∈ Finset.Icc 1 T, α t * ⟪g t, w t - u⟫_ℝ ≤
      (p u) ^ 2 / (2 * β T) +
        (1 / 2) * ∑ t ∈ Finset.Icc 1 T, (α t) ^ 2 * β t * (q (g t - gHint t)) ^ 2 := by
  let F : ℕ → W → ℝ := fun t z ↦ aoftrlStepObj p α g gHint (β t) t z
  let R : ℕ → W → ℝ := fun t z ↦ (1 / (2 * β t)) * (p z) ^ 2
  have hgap : ∀ {t : ℕ} {y : W}, t ∈ Finset.Icc 1 T → y ∈ WSet →
      F t (w t) + R t (w t - y) ≤ F t y := by
    intro t y ht hy
    have hsc := strongConvexOn_aoftrlObj (aoftrlCumVec α g gHint t) (hβ_pos t ht) hpsi
    have hmin := isMinOn_stronglyConvexWrt_gap hsc (hw t ht).1 hy (hw t ht).2
    have hcoef : (1 / β t) / 2 * (p (w t - y)) ^ 2 = R t (w t - y) := by
      simp only [R]
      ring
    rwa [hcoef] at hmin
  have hF_diff : ∀ t ∈ Finset.Icc 1 (T - 1),
      F (t + 1) (w (t + 1)) - F t (w t) ≥
        R t (w t - w (t + 1)) +
          ⟪α t • (g t - gHint t), w (t + 1)⟫_ℝ +
          ⟪α (t + 1) • gHint (t + 1), w (t + 1)⟫_ℝ +
          (R (t + 1) (w (t + 1)) - R t (w (t + 1))) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T - 1 := (Finset.mem_Icc.mp ht).2
    have ht_mem : t ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨ht1, by omega⟩
    have ht1_mem : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hg := hgap ht_mem (hw (t + 1) ht1_mem).1
    have hvec : aoftrlCumVec α g gHint (t + 1) =
        aoftrlCumVec α g gHint t + α t • (g t - gHint t) + α (t + 1) • gHint (t + 1) := by
      simp only [aoftrlCumVec_def, Nat.add_sub_cancel,
        sum_Icc_one_eq_sub_one_add (fun s ↦ α s • g s) ht1, smul_sub]
      abel
    have hF_id : F (t + 1) (w (t + 1)) - F t (w (t + 1)) =
        ⟪α t • (g t - gHint t), w (t + 1)⟫_ℝ +
          ⟪α (t + 1) • gHint (t + 1), w (t + 1)⟫_ℝ +
          (R (t + 1) (w (t + 1)) - R t (w (t + 1))) := by
      simp only [F, R, aoftrlStepObj_apply, hvec, inner_add_left]
      ring
    linarith
  have hreg_nn : ∀ t ∈ Finset.Icc 1 (T - 1), 0 ≤ R (t + 1) (w (t + 1)) - R t (w (t + 1)) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T - 1 := (Finset.mem_Icc.mp ht).2
    have hβt : 0 < β t := hβ_pos t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)
    have hβt1 : 0 < β (t + 1) := hβ_pos (t + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hle : β (t + 1) ≤ β t := hβ_anti t (t + 1) ht1 (Nat.le_succ t) (by omega)
    have hinv : 1 / (2 * β t) ≤ 1 / (2 * β (t + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    simp only [R]
    nlinarith [sq_nonneg (p (w (t + 1)))]
  have hsum_F := sum_Icc_one_succ_sub (fun t ↦ F t (w t)) hT
  have hsum_step :
      ∑ t ∈ Finset.Icc 1 (T - 1),
        (R t (w t - w (t + 1)) +
          ⟪α t • (g t - gHint t), w (t + 1)⟫_ℝ +
          ⟪α (t + 1) • gHint (t + 1), w (t + 1)⟫_ℝ) ≤
      F T (w T) - F 1 (w 1) := by
    calc
      ∑ t ∈ Finset.Icc 1 (T - 1),
          (R t (w t - w (t + 1)) +
            ⟪α t • (g t - gHint t), w (t + 1)⟫_ℝ +
            ⟪α (t + 1) • gHint (t + 1), w (t + 1)⟫_ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 (T - 1),
            (R t (w t - w (t + 1)) +
              ⟪α t • (g t - gHint t), w (t + 1)⟫_ℝ +
              ⟪α (t + 1) • gHint (t + 1), w (t + 1)⟫_ℝ +
              (R (t + 1) (w (t + 1)) - R t (w (t + 1)))) :=
          Finset.sum_le_sum fun t ht ↦ by linarith [hreg_nn t ht]
      _ ≤ ∑ t ∈ Finset.Icc 1 (T - 1), (F (t + 1) (w (t + 1)) - F t (w t)) :=
          Finset.sum_le_sum fun t ht ↦ hF_diff t ht
      _ = F T (w T) - F 1 (w 1) := hsum_F
  have hT_mem : T ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hT, le_rfl⟩
  have h1_mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  have hgap_T := hgap hT_mem hu
  have hF1 : F 1 (w 1) = ⟪α 1 • gHint 1, w 1⟫_ℝ + R 1 (w 1) := by
    simp [F, R, aoftrlStepObj_apply, aoftrlCumVec_def]
  have hR1_nn : 0 ≤ R 1 (w 1) := by
    have hβ1 := hβ_pos 1 h1_mem
    simp only [R]
    positivity
  have hFT_u : F T u =
      (∑ t ∈ Finset.Icc 1 T, ⟪α t • g t, u⟫_ℝ) - ⟪α T • (g T - gHint T), u⟫_ℝ + R T u := by
    have hvecT : aoftrlCumVec α g gHint T =
        (∑ t ∈ Finset.Icc 1 T, α t • g t) - α T • (g T - gHint T) := by
      simp only [aoftrlCumVec_def, sum_Icc_one_eq_sub_one_add (fun s ↦ α s • g s) hT, smul_sub]
      abel
    simp only [F, R, aoftrlStepObj_apply, hvecT, inner_sub_left, sum_inner]
  let wNext : ℕ → W := fun t ↦ if t = T then u else w (t + 1)
  have hhint_shift :
      ⟪α 1 • gHint 1, w 1⟫_ℝ +
        ∑ t ∈ Finset.Icc 1 (T - 1), ⟪α (t + 1) • gHint (t + 1), w (t + 1)⟫_ℝ =
        ∑ t ∈ Finset.Icc 1 T, ⟪α t • gHint t, w t⟫_ℝ :=
    (sum_Icc_one_eq_first_add (fun t ↦ ⟪α t • gHint t, w t⟫_ℝ) hT).symm
  have hnext_split : ∀ (f' : ℕ → W → ℝ),
      ∑ t ∈ Finset.Icc 1 T, f' t (wNext t) =
        (∑ t ∈ Finset.Icc 1 (T - 1), f' t (w (t + 1))) + f' T u := by
    intro f'
    rw [sum_Icc_one_eq_sub_one_add (fun t ↦ f' t (wNext t)) hT]
    have hcongr : ∑ t ∈ Finset.Icc 1 (T - 1), f' t (wNext t) =
        ∑ t ∈ Finset.Icc 1 (T - 1), f' t (w (t + 1)) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hne : t ≠ T := by have := (Finset.mem_Icc.mp ht).2; omega
      simp [wNext, hne]
    rw [hcongr]
    simp [wNext]
  have hR_next := hnext_split (fun t z ↦ R t (w t - z))
  have hG_next := hnext_split (fun t z ↦ ⟪α t • (g t - gHint t), z⟫_ℝ)
  have htotal :
      ∑ t ∈ Finset.Icc 1 T, (⟪α t • g t, w t⟫_ℝ - ⟪α t • g t, u⟫_ℝ) ≤
        R T u +
          ∑ t ∈ Finset.Icc 1 T,
            (⟪α t • (g t - gHint t), w t - wNext t⟫_ℝ - R t (w t - wNext t)) := by
    have hident :
        ∑ t ∈ Finset.Icc 1 T, ⟪α t • g t, w t⟫_ℝ =
          (∑ t ∈ Finset.Icc 1 T, ⟪α t • gHint t, w t⟫_ℝ) +
            (∑ t ∈ Finset.Icc 1 T, ⟪α t • (g t - gHint t), wNext t⟫_ℝ) +
            (∑ t ∈ Finset.Icc 1 T, ⟪α t • (g t - gHint t), w t - wNext t⟫_ℝ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [smul_sub, inner_sub_left, inner_sub_right]
      ring
    have hsum_add :
        ∑ t ∈ Finset.Icc 1 (T - 1),
          (R t (w t - w (t + 1)) +
            ⟪α t • (g t - gHint t), w (t + 1)⟫_ℝ +
            ⟪α (t + 1) • gHint (t + 1), w (t + 1)⟫_ℝ) =
        (∑ t ∈ Finset.Icc 1 (T - 1), R t (w t - w (t + 1))) +
          (∑ t ∈ Finset.Icc 1 (T - 1), ⟪α t • (g t - gHint t), w (t + 1)⟫_ℝ) +
          (∑ t ∈ Finset.Icc 1 (T - 1), ⟪α (t + 1) • gHint (t + 1), w (t + 1)⟫_ℝ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hsum_sub :
        ∑ t ∈ Finset.Icc 1 T, (⟪α t • g t, w t⟫_ℝ - ⟪α t • g t, u⟫_ℝ) =
          (∑ t ∈ Finset.Icc 1 T, ⟪α t • g t, w t⟫_ℝ) -
            (∑ t ∈ Finset.Icc 1 T, ⟪α t • g t, u⟫_ℝ) :=
      Finset.sum_sub_distrib _ _
    have hsum_diff :
        ∑ t ∈ Finset.Icc 1 T,
          (⟪α t • (g t - gHint t), w t - wNext t⟫_ℝ - R t (w t - wNext t)) =
        (∑ t ∈ Finset.Icc 1 T, ⟪α t • (g t - gHint t), w t - wNext t⟫_ℝ) -
          (∑ t ∈ Finset.Icc 1 T, R t (w t - wNext t)) :=
      Finset.sum_sub_distrib _ _
    linarith
  have hterm_le : ∀ t ∈ Finset.Icc 1 T,
      ⟪α t • (g t - gHint t), w t - wNext t⟫_ℝ - R t (w t - wNext t) ≤
        (1 / 2) * ((α t) ^ 2 * β t * (q (g t - gHint t)) ^ 2) := by
    intro t ht
    have hβt : 0 < β t := hβ_pos t ht
    have hcs : ⟪α t • (g t - gHint t), w t - wNext t⟫_ℝ ≤
        p (w t - wNext t) * (|α t| * q (g t - gHint t)) := by
      rw [real_inner_comm]
      exact (hd.inner_le _ _).trans (by rw [hd.smul_right])
    have hyoung : p (w t - wNext t) * (|α t| * q (g t - gHint t)) ≤
        R t (w t - wNext t) + (1 / 2) * ((α t) ^ 2 * β t * (q (g t - gHint t)) ^ 2) := by
      have h2β : 0 < 2 * β t := by positivity
      have hsq : 0 ≤ (p (w t - wNext t) - β t * (|α t| * q (g t - gHint t))) ^ 2 := sq_nonneg _
      have hrhs : (R t (w t - wNext t) +
          (1 / 2) * ((α t) ^ 2 * β t * (q (g t - gHint t)) ^ 2)) * (2 * β t) =
          (p (w t - wNext t)) ^ 2 + (β t * (|α t| * q (g t - gHint t))) ^ 2 := by
        simp only [R]
        rw [← sq_abs (α t)]
        field_simp [hβt.ne']
      exact (mul_le_mul_iff_left₀ h2β).mp (by nlinarith)
    linarith
  have hsum_terms :
      ∑ t ∈ Finset.Icc 1 T, (⟪α t • (g t - gHint t), w t - wNext t⟫_ℝ - R t (w t - wNext t)) ≤
        (1 / 2) * ∑ t ∈ Finset.Icc 1 T, (α t) ^ 2 * β t * (q (g t - gHint t)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_le
  have hlhs_eq :
      ∑ t ∈ Finset.Icc 1 T, α t * ⟪g t, w t - u⟫_ℝ =
        ∑ t ∈ Finset.Icc 1 T, (⟪α t • g t, w t⟫_ℝ - ⟪α t • g t, u⟫_ℝ) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [inner_sub_right, inner_smul_left, inner_smul_left, RCLike.conj_to_real, mul_sub]
  have hRu_eq : R T u = (p u) ^ 2 / (2 * β T) := by
    simp only [R]
    ring
  linarith

/-- **Hilbert-space Adaptive-Optimistic FTRL Regret Bound** for the canonical step operator
`aoftrlStep WSet norm α g gHint (β t) t` on a nonempty closed convex set `WSet` in finite
dimensions. -/
theorem aoftrl_regret_le_hilbert {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {WSet : Set W} {α : ℕ → ℝ} {g gHint : ℕ → W} {β : ℕ → ℝ}
    {T : ℕ} {u : W} (hT : 1 ≤ T)
    (hW_closed : IsClosed WSet) (hW_conv : Convex ℝ WSet) (hW_ne : WSet.Nonempty)
    (hβ_pos : ∀ t ∈ Finset.Icc 1 T, 0 < β t)
    (hβ_anti : ∀ s t, 1 ≤ s → s ≤ t → t ≤ T → β t ≤ β s)
    (hu : u ∈ WSet) :
    ∑ t ∈ Finset.Icc 1 T, α t * ⟪g t, aoftrlStep WSet norm α g gHint (β t) t - u⟫_ℝ ≤
      ‖u‖ ^ 2 / (2 * β T) +
        (1 / 2) * ∑ t ∈ Finset.Icc 1 T, (α t) ^ 2 * β t * ‖g t - gHint t‖ ^ 2 :=
  aoftrl_regret_le hT TauCeti.isDualNormPair_norm (strongConvexOn_half_norm_sq_hilbert hW_conv)
    hβ_pos hβ_anti
    (fun t ht ↦ ⟨aoftrlStep_mem α g gHint t hW_closed hW_conv hW_ne (hβ_pos t ht),
      isMinOn_aoftrlStep α g gHint t hW_closed hW_conv hW_ne (hβ_pos t ht)⟩)
    hu

/-- **Standard (non-optimistic) Hilbert-space FTRL Regret Bound** obtained by specializing
`aoftrl_regret_le_hilbert` to `gHint = 0`. -/
theorem ftrl_regret_le_hilbert {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {WSet : Set W} {α : ℕ → ℝ} {g : ℕ → W} {β : ℕ → ℝ}
    {T : ℕ} {u : W} (hT : 1 ≤ T)
    (hW_closed : IsClosed WSet) (hW_conv : Convex ℝ WSet) (hW_ne : WSet.Nonempty)
    (hβ_pos : ∀ t ∈ Finset.Icc 1 T, 0 < β t)
    (hβ_anti : ∀ s t, 1 ≤ s → s ≤ t → t ≤ T → β t ≤ β s)
    (hu : u ∈ WSet) :
    ∑ t ∈ Finset.Icc 1 T, α t * ⟪g t, aoftrlStep WSet norm α g 0 (β t) t - u⟫_ℝ ≤
      ‖u‖ ^ 2 / (2 * β T) +
        (1 / 2) * ∑ t ∈ Finset.Icc 1 T, (α t) ^ 2 * β t * ‖g t‖ ^ 2 := by
  simpa only [Pi.zero_apply, sub_zero] using
    aoftrl_regret_le_hilbert (gHint := 0) hT hW_closed hW_conv hW_ne hβ_pos hβ_anti hu

end AoFtrl

/-! ### Positive and sharpness witnesses -/

section Witnesses

/-- **Positive quadratic witness**: on `W = WSet = ℝ` with `f x = (1 / 2) * x ^ 2` (`L = 1`),
`T = 2`, `α t = 1`, `β 1 = 1 ≥ β 2 = 1 / 2`, `g 1 = 1`, `g 2 = -1`, `gHint = 0`, and `u = 0`,
the canonical AO-FTRL iterates and their weighted averages simultaneously satisfy
`aoftrl_regret_le_hilbert` and `onlineToBatch_sub_le`. -/
theorem exists_aoftrl_quadratic_witness :
    ∃ (WSet : Set ℝ) (f : ℝ → ℝ) (α g gHint β : ℕ → ℝ) (T : ℕ) (u : ℝ),
      1 ≤ T ∧ IsClosed WSet ∧ Convex ℝ WSet ∧ WSet.Nonempty ∧
      ConvexOn ℝ Set.univ f ∧ (∀ x : ℝ, DifferentiableAt ℝ f x) ∧
      (∀ x y : ℝ, ‖∇ f x - ∇ f y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ t ∈ Finset.Icc 1 T, 0 < α t) ∧
      (∀ t ∈ Finset.Icc 1 T, 0 < β t) ∧
      (∀ s t, 1 ≤ s → s ≤ t → t ≤ T → β t ≤ β s) ∧
      u ∈ WSet ∧
      (let w := fun t ↦ aoftrlStep WSet norm α g gHint (β t) t
       let xBar := weightedAvg α w
       (∀ t ∈ Finset.Icc 1 T, w t ∈ WSet) ∧
       ∑ t ∈ Finset.Icc 1 T, α t * ⟪g t, w t - u⟫_ℝ ≤
         ‖u‖ ^ 2 / (2 * β T) +
           (1 / 2) * ∑ t ∈ Finset.Icc 1 T, (α t) ^ 2 * β t * ‖g t - gHint t‖ ^ 2 ∧
       f (xBar T) - f u ≤
         (weightedPrefixSum α T)⁻¹ *
           ((∑ t ∈ Finset.Icc 1 T, α t * ⟪∇ f (xBar t), w t - u⟫_ℝ) -
             (∑ t ∈ Finset.Icc 1 T, (α t / (2 * 1)) * ‖∇ f (xBar t) - ∇ f u‖ ^ 2) -
             (∑ t ∈ Finset.Icc 1 T,
               (weightedPrefixSum α (t - 1) / (2 * 1)) *
                 ‖∇ f (xBar (t - 1)) - ∇ f (xBar t)‖ ^ 2))) := by
  let f : ℝ → ℝ := fun x ↦ (1 / 2) * x ^ 2
  let α : ℕ → ℝ := fun _ ↦ 1
  let g : ℕ → ℝ := fun t ↦ if t = 1 then 1 else -1
  let gHint : ℕ → ℝ := fun _ ↦ 0
  let β : ℕ → ℝ := fun t ↦ if t = 1 then 1 else 1 / 2
  have hf_eq : f = fun x : ℝ ↦ (1 / 2) * ‖x‖ ^ 2 := by
    ext x
    simp [f, sq_abs]
  have hf_conv : ConvexOn ℝ Set.univ f := by
    rw [hf_eq]
    exact (strongConvexOn_half_norm_sq_hilbert convex_univ).convexOn zero_le_one
  have hgrad : ∀ x : ℝ, HasGradientAt f x x := fun x ↦ by
    have hd : HasDerivAt f ((1 / 2) * ((2 : ℕ) * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul (1 / 2)
    convert hd.hasGradientAt' using 1
    push_cast
    ring
  have hf_diff : ∀ x : ℝ, DifferentiableAt ℝ f x := fun x ↦ (hgrad x).differentiableAt
  have hgrad_eq : ∀ x : ℝ, ∇ f x = x := fun x ↦
    (hf_diff x).hasGradientAt.unique (hgrad x)
  have hlip : ∀ x y : ℝ, ‖∇ f x - ∇ f y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    rw [hgrad_eq x, hgrad_eq y, one_mul]
  have hα_pos : ∀ t ∈ Finset.Icc 1 2, 0 < α t := fun _ _ ↦ by norm_num [α]
  have hβ_pos : ∀ t ∈ Finset.Icc 1 2, 0 < β t := fun t ht ↦ by
    have ht_cases : t = 1 ∨ t = 2 := by have := Finset.mem_Icc.mp ht; omega
    rcases ht_cases with rfl | rfl <;> norm_num [β]
  have hβ_anti : ∀ s t, 1 ≤ s → s ≤ t → t ≤ 2 → β t ≤ β s := fun s t hs hst ht ↦ by
    have hs_cases : s = 1 ∨ s = 2 := by omega
    have ht_cases : t = 1 ∨ t = 2 := by omega
    rcases hs_cases with rfl | rfl <;> rcases ht_cases with rfl | rfl
    · norm_num [β]
    · norm_num [β]
    · omega
    · norm_num [β]
  refine ⟨Set.univ, f, α, g, gHint, β, 2, 0, by norm_num, isClosed_univ, convex_univ,
    Set.univ_nonempty, hf_conv, hf_diff, hlip, hα_pos, hβ_pos, hβ_anti, Set.mem_univ 0,
    fun t _ ↦ Set.mem_univ _,
    aoftrl_regret_le_hilbert (by norm_num) isClosed_univ convex_univ Set.univ_nonempty
      hβ_pos hβ_anti (Set.mem_univ 0),
    onlineToBatch_sub_le (by norm_num) TauCeti.isDualNormPair_norm zero_lt_one hα_pos
      (fun _ _ ↦ rfl) hf_conv hf_diff hlip 0⟩

/-- **Sharpness witness**: nonincreasing step sizes `β t ≤ β s` (`s ≤ t`) cannot be omitted from
`aoftrl_regret_le`: on `W = WSet = ℝ` with `T = 2`, `α 1 = α 2 = 1`, exact hints
`g 1 = gHint 1 = 2` and `g 2 = gHint 2 = -1`, `u = 0`, and increasing step sizes
`β 1 = 1 < 5 = β 2`, the unique unconstrained minimizers `w 1 = -2` and `w 2 = -5` violate the
AO-FTRL regret bound (`1 > 0`). -/
theorem not_aoftrl_regret_le_of_increasing_stepsize :
    ∃ (WSet : Set ℝ) (α g gHint β w : ℕ → ℝ) (T : ℕ) (u : ℝ),
      1 ≤ T ∧ Convex ℝ WSet ∧
      (∀ t ∈ Finset.Icc 1 T, 0 < β t) ∧ β 1 < β 2 ∧
      (∀ t ∈ Finset.Icc 1 T,
        w t ∈ WSet ∧ IsMinOn (aoftrlStepObj norm α g gHint (β t) t) WSet (w t)) ∧
      u ∈ WSet ∧
      ¬ (∑ t ∈ Finset.Icc 1 T, α t * ⟪g t, w t - u⟫_ℝ ≤
          ‖u‖ ^ 2 / (2 * β T) +
            (1 / 2) * ∑ t ∈ Finset.Icc 1 T, (α t) ^ 2 * β t * ‖g t - gHint t‖ ^ 2) := by
  let α : ℕ → ℝ := fun _ ↦ 1
  let g : ℕ → ℝ := fun t ↦ if t = 1 then 2 else -1
  let β : ℕ → ℝ := fun t ↦ if t = 1 then 1 else 5
  let w : ℕ → ℝ := fun t ↦ if t = 1 then -2 else -5
  refine ⟨Set.univ, α, g, g, β, w, 2, 0, by norm_num, convex_univ, ?_, by norm_num [β], ?_,
    Set.mem_univ 0, ?_⟩
  · intro t ht
    have ht_cases : t = 1 ∨ t = 2 := by have := Finset.mem_Icc.mp ht; omega
    rcases ht_cases with rfl | rfl <;> norm_num [β]
  · intro t ht
    refine ⟨Set.mem_univ _, ?_⟩
    have ht_cases : t = 1 ∨ t = 2 := by have := Finset.mem_Icc.mp ht; omega
    rcases ht_cases with rfl | rfl
    · rw [aoftrlStepObj_def, isMinOn_aoftrlObj_univ_iff _ (by norm_num [β])]
      simp [w, β, α, g, aoftrlCumVec_def]
    · rw [aoftrlStepObj_def, isMinOn_aoftrlObj_univ_iff _ (by norm_num [β])]
      rw [aoftrlCumVec_def, show 2 - 1 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton]
      simp only [w, β, α, g, ↓reduceIte, smul_eq_mul]
      norm_num
  · rw [sum_Icc_one_succ _ 1, Finset.Icc_self, Finset.sum_singleton,
      sum_Icc_one_succ _ 1, Finset.Icc_self, Finset.sum_singleton]
    simp only [α, g, β, w, ↓reduceIte, sub_self, norm_zero, RCLike.inner_apply, conj_trivial]
    norm_num

end Witnesses

end Optimization
