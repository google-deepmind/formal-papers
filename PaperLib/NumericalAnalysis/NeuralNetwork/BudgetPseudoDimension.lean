/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pollard Pseudo-Dimension Bounds for Budgeted ReLU Function Classes

This module establishes (under standard Lean axioms) Pollard pseudo-dimension upper bounds for
parameter- and depth-budgeted feedforward ReLU artificial neural network (`NeuralNetwork.ANN` with
`NeuralNetwork.relu`) function classes across all compatible layer-width architectures.

While `PseudoDimension` bounds the pseudo-dimension of a *fixed* network architecture `dims`,
many statistical learning arguments require bounding the complexity of the union over *all*
architectures of depth `≤ D` and total parameter count `≤ W`. Partitioning networks into
degenerate zero-width architectures (which realize only constant functions and hence at most
`m + 1` threshold patterns) and positive-width architectures indexed injectively by the shifted
partial-sum subset of their hidden widths (`≤ 2 ^ W` distinct architectures, each bounded by
`ANN.card_thresholdPatterns_reluArchClass_le_pow`), we prove that pseudo-shattering `m` points
with `W ≥ 2` forces `(m : ℝ) ≤ 64 * W * D * Real.log W`.

## Main declarations

- `NeuralNetwork.reluBudgetClass`, `NeuralNetwork.reluBudgetClass_def`,
  `NeuralNetwork.mem_reluBudgetClass_iff`: scalar function class `(Fin z → ℝ) → ℝ` realized by
  ReLU networks with `inDim = z`, `outDim = 1`, `length ≤ D`, and `paramCount ≤ W`.
- `NeuralNetwork.reluEuclidBudgetClass`, `NeuralNetwork.reluEuclidBudgetClass_def`,
  `NeuralNetwork.mem_reluEuclidBudgetClass_iff`: Euclidean-space counterpart on
  `EuclideanSpace ℝ (Fin z) → ℝ`.
- `NeuralNetwork.ANN.pseudoShatters_reluBudgetClass_le`,
  `NeuralNetwork.ANN.pseudoShatters_reluEuclidBudgetClass_le`: upper bound
  `(m : ℝ) ≤ 64 * W * D * Real.log W` on the number of pseudo-shattered points for `2 ≤ W`.
- `NeuralNetwork.ANN.hasPseudoDimLe_reluBudgetClass`,
  `NeuralNetwork.ANN.hasPseudoDimLe_reluEuclidBudgetClass`: `ProbabilityTheory.HasPseudoDimLe`
  bounds with explicit constant `⌊64 * W * D * Real.log W⌋₊`.
- `NeuralNetwork.exists_pseudoShatters_reluBudgetClass_two`,
  `NeuralNetwork.not_pseudoShatters_reluBudgetClass_one_two_three`: non-vacuity and negative
  sharpness witnesses for `reluBudgetClass 1 1 2`.

## References

- P. L. Bartlett, N. Harvey, C. Liaw, A. Mehrabian, *Nearly-tight VC-dimension and
  pseudodimension bounds for piecewise linear neural networks*, J. Mach. Learn. Res. 20 (2019),
  1–17.
* Jifan Zhang, Miklos Racz, Suqi Liu, *Toward a Unified Statistical Theory of Multi-View
  Pretraining for Neural Knowledge Graph Learning*, arXiv:2607.26346 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Matrix BigOperators

namespace NeuralNetwork

/-- Class of scalar functions `(Fin z → ℝ) → ℝ` realized by ReLU networks `Φ : ANN` with
`Φ.inDim = z`, `Φ.outDim = 1`, `Φ.length ≤ D`, and `Φ.paramCount ≤ W`. -/
def reluBudgetClass (z D W : ℕ) : Set ((Fin z → ℝ) → ℝ) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
    Φ.length ≤ D ∧ Φ.paramCount ≤ W ∧ f = fun x ↦ Φ.realizeAt relu hin hout x 0}

lemma reluBudgetClass_def (z D W : ℕ) :
    reluBudgetClass z D W =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
        Φ.length ≤ D ∧ Φ.paramCount ≤ W ∧ f = fun x ↦ Φ.realizeAt relu hin hout x 0} := by
  unfold reluBudgetClass; rfl

@[simp, grind =]
theorem mem_reluBudgetClass_iff {z D W : ℕ} {f : (Fin z → ℝ) → ℝ} :
    f ∈ reluBudgetClass z D W ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
        Φ.length ≤ D ∧ Φ.paramCount ≤ W ∧ f = fun x ↦ Φ.realizeAt relu hin hout x 0 := by
  unfold reluBudgetClass; rfl

/-- Euclidean-space counterpart of `reluBudgetClass z D W` on `EuclideanSpace ℝ (Fin z)`. -/
def reluEuclidBudgetClass (z D W : ℕ) : Set (EuclideanSpace ℝ (Fin z) → ℝ) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
    Φ.length ≤ D ∧ Φ.paramCount ≤ W ∧ f = fun x ↦ Φ.realizeAt relu hin hout x.ofLp 0}

lemma reluEuclidBudgetClass_def (z D W : ℕ) :
    reluEuclidBudgetClass z D W =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
        Φ.length ≤ D ∧ Φ.paramCount ≤ W ∧ f = fun x ↦ Φ.realizeAt relu hin hout x.ofLp 0} := by
  unfold reluEuclidBudgetClass; rfl

@[simp, grind =]
theorem mem_reluEuclidBudgetClass_iff {z D W : ℕ} {f : EuclideanSpace ℝ (Fin z) → ℝ} :
    f ∈ reluEuclidBudgetClass z D W ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = z) (hout : Φ.outDim = 1),
        Φ.length ≤ D ∧ Φ.paramCount ≤ W ∧ f = fun x ↦ Φ.realizeAt relu hin hout x.ofLp 0 := by
  unfold reluEuclidBudgetClass; rfl

private def hiddenList (Φ : ANN) : List ℕ :=
  List.ofFn fun i : Fin (Φ.length - 1) ↦ Φ.dimAt (i.val + 1)

private def partialSumSet (W : ℕ) : List ℕ → ℕ → Finset (Fin W)
  | [], _ => ∅
  | d :: ds, acc =>
    let s := acc + d
    let rest := partialSumSet W ds s
    if h : 0 < s ∧ s ≤ W then insert ⟨s - 1, by omega⟩ rest else rest

private lemma mem_partialSumSet_ge (W : ℕ) :
    ∀ (ds : List ℕ) (acc : ℕ), (∀ d ∈ ds, 1 ≤ d) →
      ∀ x ∈ partialSumSet W ds acc, acc ≤ x.val
  | [], _, _, _, hx => (Finset.notMem_empty _ hx).elim
  | d :: ds, acc, hpos, x, hx => by
    have hd : 1 ≤ d := hpos d (by simp)
    have hrest := mem_partialSumSet_ge W ds (acc + d) (fun a ha ↦ hpos a (by simp [ha]))
    dsimp only [partialSumSet] at hx; split_ifs at hx with h
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · dsimp; omega
      · have := hrest x hx'; omega
    · have := hrest x hx; omega

private lemma partialSumSet_inj (W : ℕ) :
    ∀ (ds₁ ds₂ : List ℕ) (acc : ℕ),
      (∀ d ∈ ds₁, 1 ≤ d) → (∀ d ∈ ds₂, 1 ≤ d) →
      acc + ds₁.sum ≤ W → acc + ds₂.sum ≤ W →
      partialSumSet W ds₁ acc = partialSumSet W ds₂ acc → ds₁ = ds₂
  | [], [], _, _, _, _, _, _ => rfl
  | [], d₂ :: ds₂, acc, _, hp₂, _, hs₂, heq => by
    have hd₂ : 1 ≤ d₂ := hp₂ d₂ (by simp)
    have hcond : 0 < acc + d₂ ∧ acc + d₂ ≤ W := by simp [List.sum_cons] at hs₂; omega
    have hmem : (⟨acc + d₂ - 1, by omega⟩ : Fin W) ∈ partialSumSet W (d₂ :: ds₂) acc := by
      simp [partialSumSet, hcond]
    rw [← heq] at hmem; exact (Finset.notMem_empty _ hmem).elim
  | d₁ :: ds₁, [], acc, hp₁, _, hs₁, _, heq => by
    have hd₁ : 1 ≤ d₁ := hp₁ d₁ (by simp)
    have hcond : 0 < acc + d₁ ∧ acc + d₁ ≤ W := by simp [List.sum_cons] at hs₁; omega
    have hmem : (⟨acc + d₁ - 1, by omega⟩ : Fin W) ∈ partialSumSet W (d₁ :: ds₁) acc := by
      simp [partialSumSet, hcond]
    rw [heq] at hmem; exact (Finset.notMem_empty _ hmem).elim
  | d₁ :: ds₁, d₂ :: ds₂, acc, hp₁, hp₂, hs₁, hs₂, heq => by
    have hd₁ : 1 ≤ d₁ := hp₁ d₁ (by simp); have hd₂ : 1 ≤ d₂ := hp₂ d₂ (by simp)
    have hp₁' : ∀ d ∈ ds₁, 1 ≤ d := fun d hd ↦ hp₁ d (by simp [hd])
    have hp₂' : ∀ d ∈ ds₂, 1 ≤ d := fun d hd ↦ hp₂ d (by simp [hd])
    simp only [List.sum_cons] at hs₁ hs₂
    have hc₁ : 0 < acc + d₁ ∧ acc + d₁ ≤ W := by omega
    have hc₂ : 0 < acc + d₂ ∧ acc + d₂ ≤ W := by omega
    let m₁ : Fin W := ⟨acc + d₁ - 1, by omega⟩
    let m₂ : Fin W := ⟨acc + d₂ - 1, by omega⟩
    have h1 : partialSumSet W (d₁ :: ds₁) acc = insert m₁ (partialSumSet W ds₁ (acc + d₁)) := by
      simp [partialSumSet, hc₁, m₁]
    have h2 : partialSumSet W (d₂ :: ds₂) acc = insert m₂ (partialSumSet W ds₂ (acc + d₂)) := by
      simp [partialSumSet, hc₂, m₂]
    rw [h1, h2] at heq
    have hm1_le : m₂.val ≤ m₁.val := by
      rcases Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self _ _) with h | h
      · rw [h]
      · have := mem_partialSumSet_ge W ds₂ (acc + d₂) hp₂' m₁ h; dsimp [m₁, m₂] at *; omega
    have hm2_le : m₁.val ≤ m₂.val := by
      rcases Finset.mem_insert.mp (heq.symm ▸ Finset.mem_insert_self _ _) with h | h
      · rw [h]
      · have := mem_partialSumSet_ge W ds₁ (acc + d₁) hp₁' m₂ h; dsimp [m₁, m₂] at *; omega
    have hd_eq : d₁ = d₂ := by dsimp [m₁, m₂] at hm1_le hm2_le; omega
    subst hd_eq
    have hnot1 : m₁ ∉ partialSumSet W ds₁ (acc + d₁) := fun h ↦ by
      have := mem_partialSumSet_ge W ds₁ (acc + d₁) hp₁' m₁ h; dsimp [m₁] at this; omega
    have hnot2 : m₁ ∉ partialSumSet W ds₂ (acc + d₁) := fun h ↦ by
      have := mem_partialSumSet_ge W ds₂ (acc + d₁) hp₂' m₁ h; dsimp [m₁] at this; omega
    have hrest_eq : partialSumSet W ds₁ (acc + d₁) = partialSumSet W ds₂ (acc + d₁) := by
      have := congrArg (fun S ↦ S.erase m₁) heq
      rwa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at this
    exact congrArg (d₁ :: ·) (partialSumSet_inj W ds₁ ds₂ (acc + d₁) hp₁' hp₂'
      (by omega) (by omega) hrest_eq)

private lemma dims_eq_of_hiddenList_eq {z : ℕ} {Φ₁ Φ₂ : ANN}
    (hin₁ : Φ₁.inDim = z) (hout₁ : Φ₁.outDim = 1)
    (hin₂ : Φ₂.inDim = z) (hout₂ : Φ₂.outDim = 1)
    (hh : hiddenList Φ₁ = hiddenList Φ₂) : Φ₁.dims = Φ₂.dims := by
  have hlen_sub : Φ₁.length - 1 = Φ₂.length - 1 := by
    simpa [hiddenList] using congrArg List.length hh
  have hlen : Φ₁.length = Φ₂.length := by
    have := Φ₁.one_le_length; have := Φ₂.one_le_length; omega
  rw [ANN.dims_eq_ofFn_dimAt, ANN.dims_eq_ofFn_dimAt]
  refine List.ext_getElem (by simp [hlen]) fun j hj₁ hj₂ ↦ ?_
  rw [List.length_ofFn] at hj₁ hj₂; simp only [List.getElem_ofFn]
  by_cases hj0 : j = 0
  · subst hj0; rw [ANN.dimAt_zero, ANN.dimAt_zero, hin₁, hin₂]
  · by_cases hjl : j = Φ₁.length
    · subst hjl; rw [ANN.dimAt_length, hlen, ANN.dimAt_length, hout₁, hout₂]
    · have hj_lt1 : j - 1 < (hiddenList Φ₁).length := by simp [hiddenList]; omega
      have hj_lt2 : j - 1 < (hiddenList Φ₂).length := hh ▸ hj_lt1
      have hget : (hiddenList Φ₁)[j - 1]'hj_lt1 = (hiddenList Φ₂)[j - 1]'hj_lt2 := by
        simpa [List.getElem?_eq_getElem hj_lt1, List.getElem?_eq_getElem hj_lt2] using
          congrArg (fun l : List ℕ ↦ l[j - 1]?) hh
      simpa [hiddenList, Nat.sub_add_cancel (by omega : 1 ≤ j)] using hget

private lemma card_thresholdPatterns_const_le {α : Type*} {m : ℕ}
    (x : Fin m → α) (y : Fin m → ℝ) :
    (thresholdPatterns {f : α → ℝ | ∀ a₁ a₂, f a₁ = f a₂} x y).card ≤ m + 1 := by
  let S := thresholdPatterns {f : α → ℝ | ∀ a₁ a₂, f a₁ = f a₂} x y
  let cardOf : (Fin m → Bool) → Fin (m + 1) := fun γ ↦
    ⟨(Finset.univ.filter fun r : Fin m ↦ γ r = true).card,
      Nat.lt_succ_of_le (by
        simpa using Finset.card_le_univ (Finset.univ.filter fun r : Fin m ↦ γ r = true))⟩
  have hinj : Set.InjOn cardOf (S : Set (Fin m → Bool)) := by
    intro γ₁ hγ₁ γ₂ hγ₂ heq
    obtain ⟨f₁, hf₁, h1⟩ := mem_thresholdPatterns_iff.mp hγ₁
    obtain ⟨f₂, hf₂, h2⟩ := mem_thresholdPatterns_iff.mp hγ₂
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact funext fun r ↦ Fin.elim0 r
    · let a₀ : α := x ⟨0, hm⟩
      have hcard_eq : (Finset.univ.filter fun r : Fin m ↦ γ₁ r = true).card =
          (Finset.univ.filter fun r : Fin m ↦ γ₂ r = true).card := congrArg Fin.val heq
      have hset_eq : (Finset.univ.filter fun r : Fin m ↦ γ₁ r = true) =
          (Finset.univ.filter fun r : Fin m ↦ γ₂ r = true) := by
        rcases le_total (f₁ a₀) (f₂ a₀) with hle | hle
        · exact Finset.eq_of_subset_of_card_le (fun r hr ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            rw [← h1 r, decide_eq_true_eq, hf₁ (x r) a₀] at hr
            rw [← h2 r, decide_eq_true_eq, hf₂ (x r) a₀]; linarith) hcard_eq.ge
        · exact (Finset.eq_of_subset_of_card_le (fun r hr ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            rw [← h2 r, decide_eq_true_eq, hf₂ (x r) a₀] at hr
            rw [← h1 r, decide_eq_true_eq, hf₁ (x r) a₀]; linarith) hcard_eq.le).symm
      ext r
      have hiff : γ₁ r = true ↔ γ₂ r = true := by
        simpa [Finset.mem_filter] using Finset.ext_iff.mp hset_eq r
      cases hγ₁r : γ₁ r <;> cases hγ₂r : γ₂ r <;> simp_all
  calc S.card ≤ (Finset.univ : Finset (Fin (m + 1))).card :=
        Finset.card_le_card_of_injOn cardOf (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = m + 1 := Fintype.card_fin (m + 1)

private lemma add_one_le_two_pow_sub_one : ∀ m : ℕ, 5 ≤ m → m + 1 ≤ 2 ^ (m - 1)
  | 0, h | 1, h | 2, h | 3, h | 4, h => by omega
  | 5, _ => by norm_num
  | m + 6, _ => by
    have ih := add_one_le_two_pow_sub_one (m + 5) (by omega)
    have : 2 ^ (m + 6 - 1) = 2 * 2 ^ (m + 5 - 1) := by
      rw [show m + 6 - 1 = (m + 5 - 1) + 1 by omega, pow_succ]; ring
    omega

namespace ANN

/-- **Pollard pseudo-dimension bound for parameter- and depth-budgeted ReLU classes**
(coordinate space `Fin z → ℝ`): for `W ≥ 2`, pseudo-shattering `m` points by
`reluBudgetClass z D W` forces `(m : ℝ) ≤ 64 * W * D * Real.log W`. -/
theorem pseudoShatters_reluBudgetClass_le {z D W m : ℕ} (hW : 2 ≤ W)
    {x : Fin m → Fin z → ℝ} {y : Fin m → ℝ}
    (hshat : ProbabilityTheory.PseudoShatters (reluBudgetClass z D W) x y) :
    (m : ℝ) ≤ 64 * (W : ℝ) * (D : ℝ) * Real.log (W : ℝ) := by
  classical
  have hW_r : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogW : (2 / 3 : ℝ) < Real.log (W : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hW_r)
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.cast_zero]; positivity
  rcases Nat.eq_zero_or_pos D with rfl | hD_pos
  · obtain ⟨_, ⟨Φ, _, _, hlen, _, _⟩, _⟩ := hshat (fun _ ↦ false)
    have := Φ.one_le_length; omega
  by_cases hm5 : m < 5
  · have hm_r : (m : ℝ) ≤ 4 := by exact_mod_cast (by omega : m ≤ 4)
    have hD_r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
    nlinarith [mul_le_mul (show (2 : ℝ) ≤ (W : ℝ) * (D : ℝ) by nlinarith) hlogW.le
      (by norm_num) (by positivity)]
  push Not at hm5
  set D' : ℕ := min D W
  have hD'_pos : 1 ≤ D' := le_min hD_pos (by omega)
  have hD'_le_D : D' ≤ D := min_le_left D W
  have hD'_le_W : D' ≤ W := min_le_right D W
  let patOf : Finset (Fin W) → Finset (Fin m → Bool) := fun S ↦
    if h : ∃ Φ : ANN, Φ.inDim = z ∧ Φ.outDim = 1 ∧ Φ.HasPosDims ∧ Φ.length ≤ D ∧
        Φ.paramCount ≤ W ∧ partialSumSet W (hiddenList Φ) 0 = S then
      thresholdPatterns (reluArchClass z h.choose.dims) x y
    else ∅
  have hpos_props : ∀ Φ : ANN, Φ.HasPosDims → Φ.paramCount ≤ W →
      (∀ d ∈ hiddenList Φ, 1 ≤ d) ∧ (hiddenList Φ).sum ≤ W ∧ 2 * Φ.length ≤ W := by
    intro Φ hpos hpc
    have hdim_pos : ∀ k ≤ Φ.length, 1 ≤ Φ.dimAt k := fun k hk ↦ (Φ.hasPosDims_iff.mp hpos) k hk
    refine ⟨fun d hd ↦ ?_, ?_, ?_⟩
    · simp only [hiddenList, List.mem_ofFn] at hd
      rcases hd with ⟨i, rfl⟩; exact hdim_pos (i.val + 1) (by omega)
    · rw [hiddenList, List.sum_ofFn, Fin.sum_univ_eq_sum_range (fun k ↦ Φ.dimAt (k + 1))]
      calc ∑ k ∈ Finset.range (Φ.length - 1), Φ.dimAt (k + 1)
          ≤ ∑ k ∈ Finset.range Φ.length, Φ.dimAt (k + 1) * (Φ.dimAt k + 1) :=
            (Finset.sum_le_sum fun k _ ↦ Nat.le_mul_of_pos_right _ (by omega)).trans
              (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
        _ = Φ.paramCount := Φ.paramCount_eq_sum_dimAt.symm
        _ ≤ W := hpc
    · calc 2 * Φ.length = ∑ _k ∈ Finset.range Φ.length, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ k ∈ Finset.range Φ.length, Φ.dimAt (k + 1) * (Φ.dimAt k + 1) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hlt := Finset.mem_range.mp hk
              have := hdim_pos (k + 1) (by omega); have := hdim_pos k (by omega); nlinarith
        _ = Φ.paramCount := Φ.paramCount_eq_sum_dimAt.symm
        _ ≤ W := hpc
  let constPats := thresholdPatterns {f : (Fin z → ℝ) → ℝ | ∀ a₁ a₂, f a₁ = f a₂} x y
  have hsub : thresholdPatterns (reluBudgetClass z D W) x y ⊆
      constPats ∪ Finset.univ.biUnion patOf := by
    intro γ hγ
    obtain ⟨f, ⟨Φ, hin, hout, hlen, hpc, rfl⟩, hγf⟩ := mem_thresholdPatterns_iff.mp hγ
    by_cases hpos : Φ.HasPosDims
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨partialSumSet W (hiddenList Φ) 0, Finset.mem_univ _, ?_⟩)
      have hex : ∃ Ψ : ANN, Ψ.inDim = z ∧ Ψ.outDim = 1 ∧ Ψ.HasPosDims ∧ Ψ.length ≤ D ∧
          Ψ.paramCount ≤ W ∧
          partialSumSet W (hiddenList Ψ) 0 = partialSumSet W (hiddenList Φ) 0 :=
        ⟨Φ, hin, hout, hpos, hlen, hpc, rfl⟩
      dsimp only [patOf]; rw [dite_eq_left hex]
      obtain ⟨hψ_in, hψ_out, hψ_pos, _, hψ_pc, hψ_set⟩ := hex.choose_spec
      obtain ⟨hp1, hs1, _⟩ := hpos_props Φ hpos hpc
      obtain ⟨hp2, hs2, _⟩ := hpos_props hex.choose hψ_pos hψ_pc
      have hdims := dims_eq_of_hiddenList_eq hin hout hψ_in hψ_out
        (partialSumSet_inj W (hiddenList Φ) (hiddenList hex.choose) 0 hp1 hp2
          (by omega) (by omega) hψ_set.symm)
      exact mem_thresholdPatterns_iff.mpr ⟨_, ⟨Φ, hin, hout, hdims, rfl⟩, hγf⟩
    · refine Finset.mem_union_left _
        (mem_thresholdPatterns_iff.mpr ⟨fun u ↦ Φ.realizeAt relu hin hout u 0, fun a₁ a₂ ↦ ?_,
          hγf⟩)
      rw [Φ.hasPosDims_iff] at hpos; push Not at hpos
      obtain ⟨l, hl_le, hl0⟩ := hpos
      have hl_lt : l < Φ.length := lt_of_le_of_ne hl_le fun heq ↦ by
        subst heq; rw [Φ.dimAt_length, hout] at hl0; omega
      exact congrArg (fun v ↦ castVec hout.symm v 0)
        (Φ.chain.realize_eq_of_dimAt_eq_zero relu hl_lt (Nat.eq_zero_of_le_zero hl0)
          (castVec hin a₁) (castVec hin a₂))
  have hpat_card : ∀ S : Finset (Fin W), (patOf S).card ≤ (5 * m * W ^ 2) ^ (W * D') := fun S ↦ by
    dsimp only [patOf]; split_ifs with hex
    · obtain ⟨hψ_in, hψ_out, hψ_pos, hψ_len, hψ_pc, _⟩ := hex.choose_spec
      have h2L := (hpos_props hex.choose hψ_pos hψ_pc).2.2
      have hL_le : hex.choose.length ≤ D' := le_min hψ_len (by omega)
      refine (card_thresholdPatterns_reluArchClass_le_pow hm_pos hex.choose hψ_pos hψ_in hψ_out
        x y).trans ?_
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hψ_pc 2)) _).trans
        (Nat.pow_le_pow_right (by nlinarith) (Nat.mul_le_mul hψ_pc hL_le))
    · simp
  have h2m_le : 2 ^ m ≤ (m + 1) + 2 ^ W * (5 * m * W ^ 2) ^ (W * D') := by
    rw [← pseudoShatters_iff_card_thresholdPatterns_eq.mp hshat]
    calc (thresholdPatterns (reluBudgetClass z D W) x y).card
        ≤ constPats.card + (Finset.univ.biUnion patOf).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      _ ≤ (m + 1) + ∑ S : Finset (Fin W), (patOf S).card :=
          Nat.add_le_add (card_thresholdPatterns_const_le x y) Finset.card_biUnion_le
      _ ≤ (m + 1) + ∑ _S : Finset (Fin W), (5 * m * W ^ 2) ^ (W * D') :=
          Nat.add_le_add_left (Finset.sum_le_sum fun S _ ↦ hpat_card S) _
      _ = (m + 1) + 2 ^ W * (5 * m * W ^ 2) ^ (W * D') := by simp
  have hpow_nat : 2 ^ m ≤ (20 * m * W ^ 2) ^ (W * D') := by
    have hm1 := add_one_le_two_pow_sub_one m hm5
    have hsplit : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
      rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hdouble : 2 ^ m ≤ 2 ^ (W + 1) * (5 * m * W ^ 2) ^ (W * D') := by
      rw [pow_succ', mul_assoc]; omega
    have h4 : 2 ^ (W + 1) ≤ 4 ^ (W * D') :=
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith : W + 1 ≤ 2 * (W * D'))).trans_eq
        (by rw [pow_mul]; norm_num)
    exact hdouble.trans ((Nat.mul_le_mul_right _ h4).trans_eq (by rw [← mul_pow]; congr 1; ring))
  have hlog_ineq : (m : ℝ) * Real.log 2 ≤
      (W : ℝ) * (D' : ℝ) * Real.log ((20 : ℝ) * (m : ℝ) * (W : ℝ) ^ 2) := by
    simpa [Real.log_pow, Nat.cast_mul, mul_assoc] using
      Real.log_le_log (by positivity) (by exact_mod_cast hpow_nat :
        (2 : ℝ) ^ m ≤ ((20 : ℝ) * (m : ℝ) * (W : ℝ) ^ 2) ^ (W * D'))
  let A : ℝ := (W : ℝ) * (D' : ℝ) / Real.log 2
  let B : ℝ := 20 * (W : ℝ) ^ 2
  have hA_pos : 0 < A := by positivity
  have hm_le_AB : (m : ℝ) ≤ A * Real.log (B * (m : ℝ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    simpa [show B * (m : ℝ) = 20 * (m : ℝ) * (W : ℝ) ^ 2 by dsimp [B]; ring, mul_assoc] using
      hlog_ineq
  have hlog_split : Real.log (B * (m : ℝ)) ≤ Real.log (2 * A * B) + (m : ℝ) / (2 * A) - 1 := by
    rw [show B * (m : ℝ) = (2 * A * B) * ((m : ℝ) / (2 * A)) by field_simp [hA_pos.ne'],
      Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / (2 * A) by positivity)]
  have hm_le_twoA : (m : ℝ) ≤ 2 * A * Real.log (2 * A * B) := by
    have h1 := hm_le_AB.trans (mul_le_mul_of_nonneg_left hlog_split hA_pos.le)
    have h2 : A * (Real.log (2 * A * B) + (m : ℝ) / (2 * A) - 1) =
        A * Real.log (2 * A * B) + (m : ℝ) / 2 - A := by field_simp [hA_pos.ne']
    linarith
  have htwoA_le : 2 * A ≤ 3 * (W : ℝ) * (D' : ℝ) := by
    have h3 : 2 / Real.log 2 < 3 := by rw [div_lt_iff₀ (by linarith)]; linarith
    calc 2 * A = (2 / Real.log 2) * ((W : ℝ) * (D' : ℝ)) := by dsimp [A]; ring
      _ ≤ 3 * (W : ℝ) * (D' : ℝ) :=
          (mul_le_mul_of_nonneg_right h3.le (by positivity)).trans_eq (by ring)
  have htwoAB_le : 2 * A * B ≤ (W : ℝ) ^ 10 := by
    have h1 : 2 * A * B ≤ 3 * (W : ℝ) * (D' : ℝ) * (20 * (W : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right htwoA_le (by positivity)
    have h2 : 3 * (W : ℝ) * (D' : ℝ) * (20 * (W : ℝ) ^ 2) ≤ 60 * (W : ℝ) ^ 4 := by
      have : (D' : ℝ) * (W : ℝ) ^ 3 ≤ (W : ℝ) * (W : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hD'_le_W) (by positivity)
      nlinarith
    have h64 : (64 : ℝ) ≤ (W : ℝ) ^ 6 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hW_r 6; norm_num at this; exact this
    have : 60 * (W : ℝ) ^ 4 ≤ (W : ℝ) ^ 10 :=
      (mul_le_mul_of_nonneg_right (by linarith : (60 : ℝ) ≤ (W : ℝ) ^ 6) (by positivity)).trans_eq
        (by ring)
    linarith
  have hlog_twoAB : Real.log (2 * A * B) ≤ 10 * Real.log (W : ℝ) :=
    (Real.log_le_log (by positivity) htwoAB_le).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlog_nn : 0 ≤ Real.log (2 * A * B) := Real.log_nonneg (by
    have hWD' : (2 : ℝ) ≤ (W : ℝ) * (D' : ℝ) := by
      have : (1 : ℝ) ≤ (D' : ℝ) := by exact_mod_cast hD'_pos
      nlinarith
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hA1 : 1 ≤ 2 * A := by
      rw [show 2 * A = 2 * ((W : ℝ) * (D' : ℝ)) / Real.log 2 by dsimp [A]; ring,
        le_div_iff₀ (by linarith)]; linarith
    have hB1 : 80 ≤ B := by dsimp [B]; nlinarith
    nlinarith)
  have hD'_D : (D' : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD'_le_D
  calc (m : ℝ) ≤ (2 * A) * Real.log (2 * A * B) := hm_le_twoA
    _ ≤ (3 * (W : ℝ) * (D' : ℝ)) * (10 * Real.log (W : ℝ)) :=
        mul_le_mul htwoA_le hlog_twoAB hlog_nn (by positivity)
    _ = 30 * (W : ℝ) * (D' : ℝ) * Real.log (W : ℝ) := by ring
    _ ≤ 64 * (W : ℝ) * (D : ℝ) * Real.log (W : ℝ) := by
        have : (W : ℝ) * (D' : ℝ) * Real.log (W : ℝ) ≤ (W : ℝ) * (D : ℝ) * Real.log (W : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD'_D (by positivity)) (by linarith)
        nlinarith [show 0 ≤ (W : ℝ) * (D : ℝ) * Real.log (W : ℝ) by positivity]

/-- Euclidean-space version of `pseudoShatters_reluBudgetClass_le`. -/
theorem pseudoShatters_reluEuclidBudgetClass_le {z D W m : ℕ} (hW : 2 ≤ W)
    {x : Fin m → EuclideanSpace ℝ (Fin z)} {y : Fin m → ℝ}
    (hshat : ProbabilityTheory.PseudoShatters (reluEuclidBudgetClass z D W) x y) :
    (m : ℝ) ≤ 64 * (W : ℝ) * (D : ℝ) * Real.log (W : ℝ) := by
  refine pseudoShatters_reluBudgetClass_le hW (x := fun r ↦ (x r).ofLp) (y := y) fun γ ↦ ?_
  obtain ⟨f, ⟨Φ, hin, hout, hlen, hpc, rfl⟩, hγ⟩ := hshat γ
  exact ⟨fun u ↦ Φ.realizeAt relu hin hout u 0, ⟨Φ, hin, hout, hlen, hpc, rfl⟩, hγ⟩

/-- Pollard pseudo-dimension bound for `reluBudgetClass z D W` (`W ≥ 2`). -/
theorem hasPseudoDimLe_reluBudgetClass {z D W : ℕ} (hW : 2 ≤ W) :
    ProbabilityTheory.HasPseudoDimLe (reluBudgetClass z D W)
      ⌊64 * (W : ℝ) * (D : ℝ) * Real.log (W : ℝ)⌋₊ := by
  rw [ProbabilityTheory.hasPseudoDimLe_iff]
  intro x y hshat
  exact Nat.not_succ_le_self _ (Nat.le_floor (pseudoShatters_reluBudgetClass_le hW hshat))

/-- Pollard pseudo-dimension bound for `reluEuclidBudgetClass z D W` (`W ≥ 2`). -/
theorem hasPseudoDimLe_reluEuclidBudgetClass {z D W : ℕ} (hW : 2 ≤ W) :
    ProbabilityTheory.HasPseudoDimLe (reluEuclidBudgetClass z D W)
      ⌊64 * (W : ℝ) * (D : ℝ) * Real.log (W : ℝ)⌋₊ := by
  rw [ProbabilityTheory.hasPseudoDimLe_iff]
  intro x y hshat
  exact Nat.not_succ_le_self _ (Nat.le_floor (pseudoShatters_reluEuclidBudgetClass_le hW hshat))

end ANN

/-- Non-vacuity witness: `reluBudgetClass 1 1 2` pseudo-shatters `2` distinct points in `ℝ¹`. -/
theorem exists_pseudoShatters_reluBudgetClass_two :
    ∃ (x : Fin 2 → Fin 1 → ℝ) (y : Fin 2 → ℝ),
      ProbabilityTheory.PseudoShatters (reluBudgetClass 1 1 2) x y := by
  obtain ⟨x, y, hshat⟩ := exists_pseudoShatters_reluArchClass_two
  refine ⟨x, y, hshat.mono_left fun f hf ↦ ?_⟩
  obtain ⟨Φ, hin, hout, hdims, rfl⟩ := hf
  have hlen : Φ.length = 1 := by
    have := congrArg List.length hdims; rw [ANN.length_dims] at this; simp at this; omega
  have hpc : Φ.paramCount = 2 :=
    ANN.paramCount_eq_of_dims_eq (Φ₂ := ANN.single ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ), 0⟩) hdims
  exact ⟨Φ, hin, hout, hlen.le, hpc.le, rfl⟩

/-- Negative sharpness witness: `reluBudgetClass 1 1 2` cannot pseudo-shatter `3` collinear
points `(0, 1, 2)` with zero thresholds. -/
theorem not_pseudoShatters_reluBudgetClass_one_two_three :
    ¬ ProbabilityTheory.PseudoShatters (reluBudgetClass 1 1 2)
      (fun r : Fin 3 ↦ fun _ : Fin 1 ↦ (r : ℝ)) (fun _ : Fin 3 ↦ 0) := by
  intro hshat
  refine not_pseudoShatters_reluArchClass_one_one_three (hshat.mono_left fun f hf ↦ ?_)
  obtain ⟨Φ, hin, hout, hlen, _, rfl⟩ := hf
  have hlen1 : Φ.length = 1 := by have := Φ.one_le_length; omega
  have h0 : Φ.dimAt 0 = 1 := by rw [ANN.dimAt_zero, hin]
  have hd1 : Φ.dimAt 1 = 1 := by conv_lhs => rw [← hlen1, ANN.dimAt_length, hout]
  have hdims : Φ.dims = [1, 1] := by
    rw [ANN.dims_eq_ofFn_dimAt, hlen1]
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.length_ofFn] at hk₁
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [h0, hd1]
  exact ⟨Φ, hin, hout, hdims, rfl⟩

end NeuralNetwork

end
