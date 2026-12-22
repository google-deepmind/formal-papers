/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.ManyValued.IntuitionisticFuzzy.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Intuitionistic Fuzzy Values: Complete Lattice, Subspace Topology, and Algebraic Operations

This module develops the foundational theory of intuitionistic fuzzy values (IFVs, also called
intuitionistic fuzzy numbers or elements of the Atanassov triangle
$L^* = \{(\mu, \nu) \in [0, 1]^2 \mid \mu + \nu \le 1\}$):

1. **Carrier, invariants, and AIFS bridges** (`IntuitionisticFuzzy.IFV`): membership grade
   `mem : ℝ`, non-membership grade `nonMem : ℝ`, unit-interval coercions `memUnit`, `nonMemUnit`,
   and `oneSubNonMemUnit`, hesitancy margin `hesitancy`, score degree `score`, accuracy degree
   `accuracy`, involutive complement `compl`, and canonical order isomorphisms
   `IFV.aifsOrderIsoFun : AIFS U ≃o (U → IFV)` and `IFV.orderIsoAIFSPUnit : IFV ≃o AIFS PUnit`.
2. **Complete lattice structure** (`IFV.instCompleteLattice`): Atanassov's partial order
   `α ≤ β ↔ α.mem ≤ β.mem ∧ β.nonMem ≤ α.nonMem`, bottom `⟨0, 1⟩`, top `⟨1, 0⟩`, joins, meets,
   arbitrary suprema and infima, and order-reversing complement `compl_le_compl_iff`.
3. **Subspace topology of $\mathbb{R}^2$** (`IFV.instTopologicalSpace`): induced from `ℝ × ℝ` via
   `IFV.toProd`, yielding a Hausdorff (`T2Space`) topology in which `mem`, `nonMem`, `hesitancy`,
   `score`, and `accuracy` are continuous.
4. **Basic operational laws** (`IFV.oplus`, `IFV.otimes`, `IFV.smul`, `IFV.rpow`): the Atanassov–
   De–Biswas–Roy–Xu–Cai algebraic sum, algebraic product, positive real scalar multiplication, and
   positive real exponentiation, together with their closure, commutativity, identity, and
   De Morgan duality laws.

## Main definitions

* `IntuitionisticFuzzy.IFV`: intuitionistic fuzzy value `⟨μ, ν⟩` with `0 ≤ μ`, `0 ≤ ν`, and
  `μ + ν ≤ 1`.
* `IntuitionisticFuzzy.IFV.memUnit`, `IntuitionisticFuzzy.IFV.nonMemUnit`,
  `IntuitionisticFuzzy.IFV.oneSubNonMemUnit`: unit-interval interval-endpoint views.
* `IntuitionisticFuzzy.IFV.hesitancy`, `IntuitionisticFuzzy.IFV.score`,
  `IntuitionisticFuzzy.IFV.accuracy`, `IntuitionisticFuzzy.IFV.compl`: hesitancy margin, score
  degree, accuracy degree, and Atanassov complement.
* `IntuitionisticFuzzy.IFV.instCompleteLattice`, `IntuitionisticFuzzy.IFV.ofAIFS`,
  `IntuitionisticFuzzy.IFV.toAIFS`, `IntuitionisticFuzzy.IFV.aifsOrderIsoFun`,
  `IntuitionisticFuzzy.IFV.orderIsoAIFSPUnit`: complete lattice order and AIFS bridges.
* `IntuitionisticFuzzy.IFV.toProd`, `IntuitionisticFuzzy.IFV.instTopologicalSpace`: coordinate
  embedding into `ℝ × ℝ` and induced subspace topology.
* `IntuitionisticFuzzy.IFV.oplus`, `IntuitionisticFuzzy.IFV.otimes`,
  `IntuitionisticFuzzy.IFV.smul`, `IntuitionisticFuzzy.IFV.rpow`: algebraic sum, algebraic
  product, positive real scalar multiplication, and positive real exponentiation.

## Main results

* `IntuitionisticFuzzy.IFV.mem_mem_Icc`, `IntuitionisticFuzzy.IFV.nonMem_mem_Icc`,
  `IntuitionisticFuzzy.IFV.hesitancy_mem_Icc`, `IntuitionisticFuzzy.IFV.score_mem_Icc`,
  `IntuitionisticFuzzy.IFV.accuracy_mem_Icc`,
  `IntuitionisticFuzzy.IFV.eq_iff_score_and_accuracy`,
  `IntuitionisticFuzzy.IFV.score_strictMono`: bounds, determination by score and accuracy, and
  strict monotonicity of `score`.
* `IntuitionisticFuzzy.IFV.compl_compl`, `IntuitionisticFuzzy.IFV.compl_le_compl_iff`,
  `IntuitionisticFuzzy.IFV.eq_bot_iff_nonMem_eq_one`,
  `IntuitionisticFuzzy.IFV.eq_top_iff_mem_eq_one`: lattice boundary and order-duality properties.
* `IntuitionisticFuzzy.IFV.isEmbedding_toProd`, `IntuitionisticFuzzy.IFV.instT2Space`,
  `IntuitionisticFuzzy.IFV.continuous_iff`, `IntuitionisticFuzzy.IFV.continuous_mem`,
  `IntuitionisticFuzzy.IFV.continuous_nonMem`, `IntuitionisticFuzzy.IFV.continuous_hesitancy`,
  `IntuitionisticFuzzy.IFV.continuous_score`, `IntuitionisticFuzzy.IFV.continuous_accuracy`:
  Hausdorff subspace topology and continuity of coordinate invariants.
* `IntuitionisticFuzzy.IFV.oplus_comm`, `IntuitionisticFuzzy.IFV.otimes_comm`,
  `IntuitionisticFuzzy.IFV.oplus_bot`, `IntuitionisticFuzzy.IFV.otimes_top`,
  `IntuitionisticFuzzy.IFV.top_otimes`, `IntuitionisticFuzzy.IFV.compl_oplus`,
  `IntuitionisticFuzzy.IFV.compl_otimes`, `IntuitionisticFuzzy.IFV.compl_smul`,
  `IntuitionisticFuzzy.IFV.compl_rpow`, `IntuitionisticFuzzy.IFV.smul_one`,
  `IntuitionisticFuzzy.IFV.rpow_one`: commutativity, identities, and De Morgan dualities for
  operational laws.

## References

* K. T. Atanassov, *Intuitionistic fuzzy sets* (1986), Fuzzy Sets and Systems 20(1), 87–96,
  doi:10.1016/s0165-0114(86)80034-3.
* K. T. Atanassov, *New operations defined over the intuitionistic fuzzy sets* (1994), Fuzzy Sets
  and Systems, doi:10.1016/0165-0114(94)90229-1.
* K. T. Atanassov, *Intuitionistic Fuzzy Sets: Theory and Applications* (1999), Studies in
  Fuzziness and Soft Computing 35, Physica-Verlag, Heidelberg, ISBN 978-3-7908-1228-2.
* S. K. De, R. Biswas, and A. R. Roy, *Some operations on intuitionistic fuzzy sets* (2000),
  Fuzzy Sets and Systems, doi:10.1016/s0165-0114(98)00191-2.
* Z. Xu and X. Cai, *Recent advances in intuitionistic fuzzy information aggregation* (2010),
  Fuzzy Optimization and Decision Making, doi:10.1007/s10700-010-9090-1.
* Z. Xu (2007), Intuitionistic fuzzy aggregation operators, IEEE Trans. Fuzzy Syst. 15(6),
  1179-1187 (coined 'intuitionistic fuzzy value (IFV)' and standardized the operational laws;
  cited in paper as Xu2007)
* S.-M. Chen and J.-M. Tan (1994), Handling multicriteria fuzzy decision-making problems based
  on vague set theory, Fuzzy Sets Syst. 67(2), 163-172 (introduced the score function μ - ν)
* D. H. Hong and C.-H. Choi (2000), Multicriteria fuzzy decision-making problems based on vague
  set theory, Fuzzy Sets Syst. 114(1), 103-113 (introduced the accuracy function μ + ν)
* Xinxing Wu, Zhiyi Zhu, Chuan Chen, Guanrong Chen, Peide Liu, *A Monotonous Intuitionistic
  Fuzzy TOPSIS Method under General Linear Orders via Admissible Distance Measures*,
  arXiv:2206.02567 (2022) (source licensed under CC BY 4.0).

## Tags

intuitionistic fuzzy value, Atanassov triangle, complete lattice, subspace topology, score degree,
accuracy degree
-/

public section

namespace IntuitionisticFuzzy

/-- An intuitionistic fuzzy value (IFV), i.e., a pair `⟨μ, ν⟩ ∈ [0, 1]²` with `μ + ν ≤ 1`. -/
@[ext]
structure IFV where
  /-- The membership degree `μ ∈ [0, 1]`. -/
  mem : ℝ
  /-- The non-membership degree `ν ∈ [0, 1]`. -/
  nonMem : ℝ
  /-- Membership degree is nonnegative. -/
  mem_nonneg : 0 ≤ mem
  /-- Non-membership degree is nonnegative. -/
  nonMem_nonneg : 0 ≤ nonMem
  /-- The sum of membership and non-membership degrees is at most `1`. -/
  mem_add_nonMem_le_one : mem + nonMem ≤ 1

namespace IFV

/-- Every membership degree of an IFV is at most `1`. -/
theorem mem_le_one (α : IFV) : α.mem ≤ 1 := by
  linarith [α.nonMem_nonneg, α.mem_add_nonMem_le_one]

/-- Every non-membership degree of an IFV is at most `1`. -/
theorem nonMem_le_one (α : IFV) : α.nonMem ≤ 1 := by
  linarith [α.mem_nonneg, α.mem_add_nonMem_le_one]

/-- Every membership degree lies in `[0, 1]`. -/
theorem mem_mem_Icc (α : IFV) : α.mem ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨α.mem_nonneg, α.mem_le_one⟩

/-- Every non-membership degree lies in `[0, 1]`. -/
theorem nonMem_mem_Icc (α : IFV) : α.nonMem ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨α.nonMem_nonneg, α.nonMem_le_one⟩

/-- The membership degree of `α` viewed in `unitInterval`. -/
@[expose] def memUnit (α : IFV) : unitInterval := ⟨α.mem, α.mem_mem_Icc⟩

/-- Definitional unfolding of `IFV.memUnit`. -/
lemma memUnit_def (α : IFV) : α.memUnit = ⟨α.mem, α.mem_mem_Icc⟩ := rfl

/-- Real coercion of `α.memUnit` equals `α.mem`. -/
@[simp, grind =] lemma coe_memUnit (α : IFV) : (α.memUnit : ℝ) = α.mem := rfl

/-- The non-membership degree of `α` viewed in `unitInterval`. -/
@[expose] def nonMemUnit (α : IFV) : unitInterval := ⟨α.nonMem, α.nonMem_mem_Icc⟩

/-- Definitional unfolding of `IFV.nonMemUnit`. -/
lemma nonMemUnit_def (α : IFV) : α.nonMemUnit = ⟨α.nonMem, α.nonMem_mem_Icc⟩ := rfl

/-- Real coercion of `α.nonMemUnit` equals `α.nonMem`. -/
@[simp, grind =] lemma coe_nonMemUnit (α : IFV) : (α.nonMemUnit : ℝ) = α.nonMem := rfl

/-- The upper interval endpoint `1 - ν_α` of `α` viewed in `unitInterval`. -/
@[expose] def oneSubNonMemUnit (α : IFV) : unitInterval :=
  ⟨1 - α.nonMem, ⟨by linarith [α.nonMem_le_one], by linarith [α.nonMem_nonneg]⟩⟩

/-- Definitional unfolding of `IFV.oneSubNonMemUnit`. -/
lemma oneSubNonMemUnit_def (α : IFV) :
    α.oneSubNonMemUnit =
      ⟨1 - α.nonMem, ⟨by linarith [α.nonMem_le_one], by linarith [α.nonMem_nonneg]⟩⟩ := rfl

/-- Real coercion of `α.oneSubNonMemUnit` equals `1 - α.nonMem`. -/
@[simp, grind =] lemma coe_oneSubNonMemUnit (α : IFV) :
    (α.oneSubNonMemUnit : ℝ) = 1 - α.nonMem := rfl

/-- The interval endpoints satisfy `μ_α ≤ 1 - ν_α` in `unitInterval`. -/
theorem memUnit_le_oneSubNonMemUnit (α : IFV) : α.memUnit ≤ α.oneSubNonMemUnit := by
  change α.mem ≤ 1 - α.nonMem
  linarith [α.mem_add_nonMem_le_one]

/-- The hesitancy (indeterminacy) degree `π_α = 1 - μ_α - ν_α`. -/
@[expose] def hesitancy (α : IFV) : ℝ := 1 - α.mem - α.nonMem

/-- Evaluation of `IFV.hesitancy`. -/
@[grind =] lemma hesitancy_apply (α : IFV) : α.hesitancy = 1 - α.mem - α.nonMem := rfl

/-- The hesitancy degree of an IFV is nonnegative. -/
theorem hesitancy_nonneg (α : IFV) : 0 ≤ α.hesitancy := by
  rw [hesitancy_apply]
  linarith [α.mem_add_nonMem_le_one]

/-- The hesitancy degree of an IFV is at most `1`. -/
theorem hesitancy_le_one (α : IFV) : α.hesitancy ≤ 1 := by
  rw [hesitancy_apply]
  linarith [α.mem_nonneg, α.nonMem_nonneg]

/-- The hesitancy degree lies in `[0, 1]`. -/
theorem hesitancy_mem_Icc (α : IFV) : α.hesitancy ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨α.hesitancy_nonneg, α.hesitancy_le_one⟩

/-- Membership, non-membership, and hesitancy sum to `1`. -/
theorem mem_add_nonMem_add_hesitancy (α : IFV) : α.mem + α.nonMem + α.hesitancy = 1 := by
  rw [hesitancy_apply]
  ring

/-- The score degree `s(α) = μ_α - ν_α`. -/
@[expose] def score (α : IFV) : ℝ := α.mem - α.nonMem

/-- Evaluation of `IFV.score`. -/
@[grind =] lemma score_apply (α : IFV) : α.score = α.mem - α.nonMem := rfl

/-- The score degree lies in `[-1, 1]`. -/
theorem score_mem_Icc (α : IFV) : α.score ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [score_apply]
  exact ⟨by linarith [α.mem_nonneg, α.nonMem_le_one],
    by linarith [α.mem_le_one, α.nonMem_nonneg]⟩

/-- The absolute difference of two score degrees is at most `2`. -/
theorem abs_score_sub_le_two (α β : IFV) : |α.score - β.score| ≤ 2 := by
  have hα := α.score_mem_Icc
  have hβ := β.score_mem_Icc
  rw [abs_le]
  exact ⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hβ.1]⟩

/-- The accuracy degree `h(α) = μ_α + ν_α`. -/
@[expose] def accuracy (α : IFV) : ℝ := α.mem + α.nonMem

/-- Evaluation of `IFV.accuracy`. -/
@[grind =] lemma accuracy_apply (α : IFV) : α.accuracy = α.mem + α.nonMem := rfl

/-- The accuracy degree lies in `[0, 1]`. -/
theorem accuracy_mem_Icc (α : IFV) : α.accuracy ∈ Set.Icc (0 : ℝ) 1 := by
  rw [accuracy_apply]
  exact ⟨by linarith [α.mem_nonneg, α.nonMem_nonneg], α.mem_add_nonMem_le_one⟩

/-- The absolute difference of two accuracy degrees is at most `1`. -/
theorem abs_accuracy_sub_le_one (α β : IFV) : |α.accuracy - β.accuracy| ≤ 1 := by
  have hα := α.accuracy_mem_Icc
  have hβ := β.accuracy_mem_Icc
  rw [abs_le]
  exact ⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hβ.1]⟩

/-- Two IFVs are equal if and only if their score and accuracy degrees both coincide. -/
theorem eq_iff_score_and_accuracy {α β : IFV} :
    α = β ↔ α.score = β.score ∧ α.accuracy = β.accuracy := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hs, ha⟩
    simp only [score_apply, accuracy_apply] at hs ha
    ext <;> linarith

/-- The Atanassov complement `αᶜ = ⟨ν_α, μ_α⟩`. -/
@[expose] def compl (α : IFV) : IFV where
  mem := α.nonMem
  nonMem := α.mem
  mem_nonneg := α.nonMem_nonneg
  nonMem_nonneg := α.mem_nonneg
  mem_add_nonMem_le_one := by linarith [α.mem_add_nonMem_le_one]

/-- The membership degree of `α.compl` is `α.nonMem`. -/
@[simp, grind =] lemma mem_compl (α : IFV) : α.compl.mem = α.nonMem := rfl

/-- The non-membership degree of `α.compl` is `α.mem`. -/
@[simp, grind =] lemma nonMem_compl (α : IFV) : α.compl.nonMem = α.mem := rfl

/-- Atanassov complement is an involution on `IFV`. -/
@[simp, grind =] theorem compl_compl (α : IFV) : α.compl.compl = α := by
  ext <;> rfl

/-- Atanassov complement preserves hesitancy. -/
theorem hesitancy_compl (α : IFV) : α.compl.hesitancy = α.hesitancy := by
  simp only [hesitancy_apply, mem_compl, nonMem_compl]
  ring

/-- Atanassov complement negates the score degree. -/
theorem score_compl (α : IFV) : α.compl.score = -α.score := by
  simp only [score_apply, mem_compl, nonMem_compl]
  ring

/-- Atanassov complement preserves the accuracy degree. -/
theorem accuracy_compl (α : IFV) : α.compl.accuracy = α.accuracy := by
  simp only [accuracy_apply, mem_compl, nonMem_compl, add_comm]

private lemma bddAbove_mem_image (S : Set IFV) : BddAbove (IFV.mem '' S) :=
  ⟨1, by rintro _ ⟨α, -, rfl⟩; exact α.mem_le_one⟩

private lemma bddBelow_mem_image (S : Set IFV) : BddBelow (IFV.mem '' S) :=
  ⟨0, by rintro _ ⟨α, -, rfl⟩; exact α.mem_nonneg⟩

private lemma bddAbove_nonMem_image (S : Set IFV) : BddAbove (IFV.nonMem '' S) :=
  ⟨1, by rintro _ ⟨α, -, rfl⟩; exact α.nonMem_le_one⟩

private lemma bddBelow_nonMem_image (S : Set IFV) : BddBelow (IFV.nonMem '' S) :=
  ⟨0, by rintro _ ⟨α, -, rfl⟩; exact α.nonMem_nonneg⟩

/-- Atanassov's partial order complete lattice structure on `IFV`:
`α ≤ β ↔ α.mem ≤ β.mem ∧ β.nonMem ≤ α.nonMem`. -/
noncomputable instance instCompleteLattice : CompleteLattice IFV where
  le α β := α.mem ≤ β.mem ∧ β.nonMem ≤ α.nonMem
  le_refl α := ⟨le_refl α.mem, le_refl α.nonMem⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
  le_antisymm _ _ h₁ h₂ := by
    ext
    · exact le_antisymm h₁.1 h₂.1
    · exact le_antisymm h₂.2 h₁.2
  sup α β :=
    { mem := α.mem ⊔ β.mem
      nonMem := α.nonMem ⊓ β.nonMem
      mem_nonneg := le_sup_of_le_left α.mem_nonneg
      nonMem_nonneg := le_inf α.nonMem_nonneg β.nonMem_nonneg
      mem_add_nonMem_le_one := by
        rcases le_total α.mem β.mem with h | h
        · rw [sup_eq_right.mpr h]
          linarith [inf_le_right (a := α.nonMem) (b := β.nonMem), β.mem_add_nonMem_le_one]
        · rw [sup_eq_left.mpr h]
          linarith [inf_le_left (a := α.nonMem) (b := β.nonMem), α.mem_add_nonMem_le_one] }
  le_sup_left _ _ := ⟨le_sup_left, inf_le_left⟩
  le_sup_right _ _ := ⟨le_sup_right, inf_le_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨sup_le h₁.1 h₂.1, le_inf h₁.2 h₂.2⟩
  inf α β :=
    { mem := α.mem ⊓ β.mem
      nonMem := α.nonMem ⊔ β.nonMem
      mem_nonneg := le_inf α.mem_nonneg β.mem_nonneg
      nonMem_nonneg := le_sup_of_le_left α.nonMem_nonneg
      mem_add_nonMem_le_one := by
        rcases le_total α.nonMem β.nonMem with h | h
        · rw [sup_eq_right.mpr h]
          linarith [inf_le_right (a := α.mem) (b := β.mem), β.mem_add_nonMem_le_one]
        · rw [sup_eq_left.mpr h]
          linarith [inf_le_left (a := α.mem) (b := β.mem), α.mem_add_nonMem_le_one] }
  inf_le_left _ _ := ⟨inf_le_left, le_sup_left⟩
  inf_le_right _ _ := ⟨inf_le_right, le_sup_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨le_inf h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩
  bot :=
    { mem := 0
      nonMem := 1
      mem_nonneg := le_refl 0
      nonMem_nonneg := zero_le_one
      mem_add_nonMem_le_one := by norm_num }
  bot_le α := ⟨α.mem_nonneg, α.nonMem_le_one⟩
  top :=
    { mem := 1
      nonMem := 0
      mem_nonneg := zero_le_one
      nonMem_nonneg := le_refl 0
      mem_add_nonMem_le_one := by norm_num }
  le_top α := ⟨α.mem_le_one, α.nonMem_nonneg⟩
  sSup S := by
    classical
    exact
      { mem := if S.Nonempty then sSup (IFV.mem '' S) else 0
        nonMem := if S.Nonempty then sInf (IFV.nonMem '' S) else 1
        mem_nonneg := by
          split_ifs with hS
          · obtain ⟨α, hα⟩ := hS
            exact le_trans α.mem_nonneg
              (le_csSup (bddAbove_mem_image S) ⟨α, hα, rfl⟩)
          · exact le_refl 0
        nonMem_nonneg := by
          split_ifs with hS
          · exact le_csInf (hS.image IFV.nonMem) fun _ ⟨α, _, hα⟩ ↦ hα ▸ α.nonMem_nonneg
          · exact zero_le_one
        mem_add_nonMem_le_one := by
          split_ifs with hS
          · have hle : sSup (IFV.mem '' S) ≤ 1 - sInf (IFV.nonMem '' S) := by
              refine csSup_le (hS.image IFV.mem) ?_
              rintro _ ⟨α, hα, rfl⟩
              have hinf : sInf (IFV.nonMem '' S) ≤ α.nonMem :=
                csInf_le (bddBelow_nonMem_image S) ⟨α, hα, rfl⟩
              linarith [α.mem_add_nonMem_le_one]
            linarith
          · norm_num }
  isLUB_sSup S := by
    classical
    refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · have hS : S.Nonempty := ⟨α, hα⟩
      refine ⟨?_, ?_⟩
      · change α.mem ≤ if S.Nonempty then sSup (IFV.mem '' S) else 0
        simp only [hS, ↓reduceIte]
        exact le_csSup (bddAbove_mem_image S) ⟨α, hα, rfl⟩
      · change (if S.Nonempty then sInf (IFV.nonMem '' S) else 1) ≤ α.nonMem
        simp only [hS, ↓reduceIte]
        exact csInf_le (bddBelow_nonMem_image S) ⟨α, hα, rfl⟩
    · refine ⟨?_, ?_⟩
      · change (if S.Nonempty then sSup (IFV.mem '' S) else 0) ≤ β.mem
        split_ifs with hS
        · refine csSup_le (hS.image IFV.mem) ?_
          rintro _ ⟨α, hα, rfl⟩
          exact (hβ hα).1
        · exact β.mem_nonneg
      · change β.nonMem ≤ if S.Nonempty then sInf (IFV.nonMem '' S) else 1
        split_ifs with hS
        · refine le_csInf (hS.image IFV.nonMem) ?_
          rintro _ ⟨α, hα, rfl⟩
          exact (hβ hα).2
        · exact β.nonMem_le_one
  sInf S := by
    classical
    exact
      { mem := if S.Nonempty then sInf (IFV.mem '' S) else 1
        nonMem := if S.Nonempty then sSup (IFV.nonMem '' S) else 0
        mem_nonneg := by
          split_ifs with hS
          · exact le_csInf (hS.image IFV.mem) fun _ ⟨α, _, hα⟩ ↦ hα ▸ α.mem_nonneg
          · exact zero_le_one
        nonMem_nonneg := by
          split_ifs with hS
          · obtain ⟨α, hα⟩ := hS
            exact le_trans α.nonMem_nonneg
              (le_csSup (bddAbove_nonMem_image S) ⟨α, hα, rfl⟩)
          · exact le_refl 0
        mem_add_nonMem_le_one := by
          split_ifs with hS
          · have hle : sSup (IFV.nonMem '' S) ≤ 1 - sInf (IFV.mem '' S) := by
              refine csSup_le (hS.image IFV.nonMem) ?_
              rintro _ ⟨α, hα, rfl⟩
              have hinf : sInf (IFV.mem '' S) ≤ α.mem :=
                csInf_le (bddBelow_mem_image S) ⟨α, hα, rfl⟩
              linarith [α.mem_add_nonMem_le_one]
            linarith
          · norm_num }
  isGLB_sInf S := by
    classical
    refine ⟨fun α hα ↦ ?_, fun β hβ ↦ ?_⟩
    · have hS : S.Nonempty := ⟨α, hα⟩
      refine ⟨?_, ?_⟩
      · change (if S.Nonempty then sInf (IFV.mem '' S) else 1) ≤ α.mem
        simp only [hS, ↓reduceIte]
        exact csInf_le (bddBelow_mem_image S) ⟨α, hα, rfl⟩
      · change α.nonMem ≤ if S.Nonempty then sSup (IFV.nonMem '' S) else 0
        simp only [hS, ↓reduceIte]
        exact le_csSup (bddAbove_nonMem_image S) ⟨α, hα, rfl⟩
    · refine ⟨?_, ?_⟩
      · change β.mem ≤ if S.Nonempty then sInf (IFV.mem '' S) else 1
        split_ifs with hS
        · refine le_csInf (hS.image IFV.mem) ?_
          rintro _ ⟨α, hα, rfl⟩
          exact (hβ hα).1
        · exact β.mem_le_one
      · change (if S.Nonempty then sSup (IFV.nonMem '' S) else 0) ≤ β.nonMem
        split_ifs with hS
        · refine csSup_le (hS.image IFV.nonMem) ?_
          rintro _ ⟨α, hα, rfl⟩
          exact (hβ hα).2
        · exact β.nonMem_nonneg

/-- `IFV` is inhabited by `⊥ = ⟨0, 1⟩`. -/
noncomputable instance instInhabited : Inhabited IFV := ⟨⊥⟩

/-- `IFV` is nontrivial since `⊥ = ⟨0, 1⟩ ≠ ⟨1, 0⟩ = ⊤`. -/
instance instNontrivial : Nontrivial IFV :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    have hm : (⊥ : IFV).mem = (⊤ : IFV).mem := congr_arg IFV.mem h
    change (0 : ℝ) = 1 at hm
    norm_num at hm⟩⟩

/-- Order characterization of Atanassov's partial order on `IFV`. -/
@[grind =] lemma le_iff {α β : IFV} :
    α ≤ β ↔ α.mem ≤ β.mem ∧ β.nonMem ≤ α.nonMem := Iff.rfl

/-- Membership degree of `⊥ = ⟨0, 1⟩`. -/
@[simp, grind =] lemma bot_mem : (⊥ : IFV).mem = 0 := rfl

/-- Non-membership degree of `⊥ = ⟨0, 1⟩`. -/
@[simp, grind =] lemma bot_nonMem : (⊥ : IFV).nonMem = 1 := rfl

/-- Membership degree of `⊤ = ⟨1, 0⟩`. -/
@[simp, grind =] lemma top_mem : (⊤ : IFV).mem = 1 := rfl

/-- Non-membership degree of `⊤ = ⟨1, 0⟩`. -/
@[simp, grind =] lemma top_nonMem : (⊤ : IFV).nonMem = 0 := rfl

/-- Membership degree of the join `α ⊔ β`. -/
@[simp, grind =] lemma sup_mem (α β : IFV) : (α ⊔ β).mem = α.mem ⊔ β.mem := rfl

/-- Non-membership degree of the join `α ⊔ β`. -/
@[simp, grind =] lemma sup_nonMem (α β : IFV) : (α ⊔ β).nonMem = α.nonMem ⊓ β.nonMem := rfl

/-- Membership degree of the meet `α ⊓ β`. -/
@[simp, grind =] lemma inf_mem (α β : IFV) : (α ⊓ β).mem = α.mem ⊓ β.mem := rfl

/-- Non-membership degree of the meet `α ⊓ β`. -/
@[simp, grind =] lemma inf_nonMem (α β : IFV) : (α ⊓ β).nonMem = α.nonMem ⊔ β.nonMem := rfl

/-- `α.memUnit = 0` at `⊥`. -/
@[simp, grind =] lemma memUnit_bot : (⊥ : IFV).memUnit = 0 := by
  apply Subtype.ext
  simp

/-- `oneSubNonMemUnit ⊥ = 0`. -/
@[simp, grind =] lemma oneSubNonMemUnit_bot : (⊥ : IFV).oneSubNonMemUnit = 0 := by
  apply Subtype.ext
  simp [coe_oneSubNonMemUnit]

/-- `memUnit ⊤ = 1`. -/
@[simp, grind =] lemma memUnit_top : (⊤ : IFV).memUnit = 1 := by
  apply Subtype.ext
  simp

/-- `oneSubNonMemUnit ⊤ = 1`. -/
@[simp, grind =] lemma oneSubNonMemUnit_top : (⊤ : IFV).oneSubNonMemUnit = 1 := by
  apply Subtype.ext
  simp [coe_oneSubNonMemUnit]

/-- Complement reverses Atanassov's partial order on `IFV`. -/
theorem compl_le_compl_iff {α β : IFV} : α.compl ≤ β.compl ↔ β ≤ α := by
  simp only [le_iff, mem_compl, nonMem_compl]
  exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

/-- `α.score = -1` if and only if `α = ⊥ = ⟨0, 1⟩`. -/
theorem score_eq_neg_one_iff {α : IFV} : α.score = -1 ↔ α = ⊥ := by
  constructor
  · intro h
    rw [score_apply] at h
    ext
    · rw [bot_mem]; linarith [α.mem_nonneg, α.nonMem_le_one]
    · rw [bot_nonMem]; linarith [α.mem_nonneg, α.nonMem_le_one]
  · rintro rfl
    norm_num [score_apply]

/-- `α.score = 1` if and only if `α = ⊤ = ⟨1, 0⟩`. -/
theorem score_eq_one_iff {α : IFV} : α.score = 1 ↔ α = ⊤ := by
  constructor
  · intro h
    rw [score_apply] at h
    ext
    · rw [top_mem]; linarith [α.mem_le_one, α.nonMem_nonneg]
    · rw [top_nonMem]; linarith [α.mem_le_one, α.nonMem_nonneg]
  · rintro rfl
    norm_num [score_apply]

/-- `α.score` is strictly increasing under Atanassov's partial order. -/
theorem score_strictMono : StrictMono IFV.score := by
  intro α β h
  have hle : α ≤ β := le_of_lt h
  have hne : α ≠ β := ne_of_lt h
  simp only [score_apply]
  by_contra hge
  push Not at hge
  have h1 : α.mem = β.mem := by linarith [hle.1, hle.2]
  have h2 : α.nonMem = β.nonMem := by linarith [hle.1, hle.2]
  exact hne (IFV.ext h1 h2)

/-- `α = ⊥` if and only if `α.nonMem = 1`. -/
theorem eq_bot_iff_nonMem_eq_one {α : IFV} : α = ⊥ ↔ α.nonMem = 1 := by
  constructor
  · rintro rfl; exact bot_nonMem
  · intro h
    ext
    · rw [bot_mem]; linarith [α.mem_nonneg, α.mem_add_nonMem_le_one]
    · rw [bot_nonMem]; exact h

/-- `α = ⊤` if and only if `α.mem = 1`. -/
theorem eq_top_iff_mem_eq_one {α : IFV} : α = ⊤ ↔ α.mem = 1 := by
  constructor
  · rintro rfl; exact top_mem
  · intro h
    ext
    · rw [top_mem]; exact h
    · rw [top_nonMem]; linarith [α.nonMem_nonneg, α.mem_add_nonMem_le_one]

/-- Extract the IFV value of an AIFS `A : AIFS U` at a point `u : U`. -/
@[expose] def ofAIFS {U : Type*} (A : AIFS U) (u : U) : IFV where
  mem := A.mem u
  nonMem := A.nonMem u
  mem_nonneg := A.mem_nonneg u
  nonMem_nonneg := A.nonMem_nonneg u
  mem_add_nonMem_le_one := A.mem_add_nonMem_le_one u

/-- Membership degree of `ofAIFS A u`. -/
@[simp, grind =] lemma mem_ofAIFS {U : Type*} (A : AIFS U) (u : U) :
    (ofAIFS A u).mem = A.mem u := rfl

/-- Non-membership degree of `ofAIFS A u`. -/
@[simp, grind =] lemma nonMem_ofAIFS {U : Type*} (A : AIFS U) (u : U) :
    (ofAIFS A u).nonMem = A.nonMem u := rfl

/-- Hesitancy of `ofAIFS A u` coincides with `A.hesitancy u`. -/
lemma hesitancy_ofAIFS {U : Type*} (A : AIFS U) (u : U) :
    (ofAIFS A u).hesitancy = A.hesitancy u := by
  simp only [hesitancy_apply, mem_ofAIFS, nonMem_ofAIFS, AIFS.hesitancy_apply]
  ring

/-- Complement commutes with pointwise evaluation `ofAIFS`. -/
@[simp, grind =] lemma ofAIFS_compl {U : Type*} (A : AIFS U) (u : U) :
    ofAIFS A.compl u = (ofAIFS A u).compl := by
  ext <;> rfl

/-- Build an AIFS on `U` from a family of IFVs `f : U → IFV`. -/
@[expose] def toAIFS {U : Type*} (f : U → IFV) : AIFS U where
  mem u := (f u).mem
  nonMem u := (f u).nonMem
  mem_nonneg u := (f u).mem_nonneg
  nonMem_nonneg u := (f u).nonMem_nonneg
  mem_add_nonMem_le_one u := (f u).mem_add_nonMem_le_one

/-- Membership degree of `toAIFS f`. -/
@[simp, grind =] lemma mem_toAIFS {U : Type*} (f : U → IFV) (u : U) :
    (toAIFS f).mem u = (f u).mem := rfl

/-- Non-membership degree of `toAIFS f`. -/
@[simp, grind =] lemma nonMem_toAIFS {U : Type*} (f : U → IFV) (u : U) :
    (toAIFS f).nonMem u = (f u).nonMem := rfl

/-- Evaluating `toAIFS f` at `u` recovers `f u`. -/
@[simp, grind =] lemma ofAIFS_toAIFS {U : Type*} (f : U → IFV) (u : U) :
    ofAIFS (toAIFS f) u = f u := by
  ext <;> rfl

/-- Reassembling `ofAIFS A` recovers `A`. -/
@[simp, grind =] lemma toAIFS_ofAIFS {U : Type*} (A : AIFS U) :
    toAIFS (ofAIFS A) = A := by
  ext u <;> rfl

/-- Canonical order isomorphism between `AIFS U` and `U → IFV`. -/
@[expose] def aifsOrderIsoFun (U : Type*) : AIFS U ≃o (U → IFV) where
  toFun := ofAIFS
  invFun := toAIFS
  left_inv := toAIFS_ofAIFS
  right_inv f := funext fun u ↦ ofAIFS_toAIFS f u
  map_rel_iff' := Iff.rfl

/-- Evaluation of `aifsOrderIsoFun U` on `A`. -/
@[simp, grind =] lemma aifsOrderIsoFun_apply {U : Type*} (A : AIFS U) (u : U) :
    aifsOrderIsoFun U A u = ofAIFS A u := rfl

/-- Evaluation of `(aifsOrderIsoFun U).symm` on `f`. -/
@[simp, grind =] lemma aifsOrderIsoFun_symm_apply {U : Type*} (f : U → IFV) :
    (aifsOrderIsoFun U).symm f = toAIFS f := rfl

/-- Canonical order isomorphism between `IFV` and `AIFS PUnit`. -/
@[expose] def orderIsoAIFSPUnit : IFV ≃o AIFS PUnit where
  toFun α := toAIFS (fun _ ↦ α)
  invFun A := ofAIFS A PUnit.unit
  left_inv α := ofAIFS_toAIFS (fun _ ↦ α) PUnit.unit
  right_inv A := by
    ext ⟨⟩ <;> rfl
  map_rel_iff' := ⟨fun h ↦ h PUnit.unit, fun h _ ↦ h⟩

/-- Evaluation of `orderIsoAIFSPUnit`. -/
@[simp, grind =] lemma orderIsoAIFSPUnit_apply (α : IFV) :
    orderIsoAIFSPUnit α = toAIFS (fun _ ↦ α) := rfl

/-- Inverse evaluation of `orderIsoAIFSPUnit`. -/
@[simp, grind =] lemma orderIsoAIFSPUnit_symm_apply (A : AIFS PUnit) :
    orderIsoAIFSPUnit.symm A = ofAIFS A PUnit.unit := rfl

/-- Canonical coordinate embedding `IFV → ℝ × ℝ` sending `α ↦ (α.mem, α.nonMem)`. -/
@[expose] def toProd (α : IFV) : ℝ × ℝ := (α.mem, α.nonMem)

/-- Evaluation of `IFV.toProd`. -/
@[grind =] lemma toProd_apply (α : IFV) : α.toProd = (α.mem, α.nonMem) := rfl

/-- The coordinate map `IFV.toProd` is injective. -/
theorem toProd_injective : Function.Injective toProd := by
  intro α β h
  have h1 : α.mem = β.mem := congr_arg Prod.fst h
  have h2 : α.nonMem = β.nonMem := congr_arg Prod.snd h
  exact IFV.ext h1 h2

/-- The subspace topology on `IFV` induced by the coordinate embedding `toProd : IFV → ℝ × ℝ`. -/
instance instTopologicalSpace : TopologicalSpace IFV :=
  TopologicalSpace.induced toProd inferInstance

/-- `toProd : IFV → ℝ × ℝ` is a topological inducing map by definition. -/
theorem isInducing_toProd : Topology.IsInducing toProd := ⟨rfl⟩

/-- `toProd : IFV → ℝ × ℝ` is a topological embedding into `ℝ × ℝ`. -/
theorem isEmbedding_toProd : Topology.IsEmbedding toProd :=
  ⟨isInducing_toProd, toProd_injective⟩

/-- `toProd : IFV → ℝ × ℝ` is continuous. -/
@[fun_prop] theorem continuous_toProd : Continuous toProd := isInducing_toProd.continuous

/-- A map into `IFV` is continuous if and only if its membership and non-membership components
are continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → IFV} :
    Continuous f ↔ Continuous (fun x ↦ (f x).mem) ∧ Continuous (fun x ↦ (f x).nonMem) := by
  rw [isInducing_toProd.continuous_iff]
  exact continuous_prodMk

/-- The membership degree map `IFV.mem : IFV → ℝ` is continuous. -/
@[fun_prop] theorem continuous_mem : Continuous IFV.mem := continuous_fst.comp continuous_toProd

/-- The non-membership degree map `IFV.nonMem : IFV → ℝ` is continuous. -/
@[fun_prop] theorem continuous_nonMem : Continuous IFV.nonMem :=
  continuous_snd.comp continuous_toProd

/-- The hesitancy map `IFV.hesitancy : IFV → ℝ` is continuous. -/
@[fun_prop] theorem continuous_hesitancy : Continuous IFV.hesitancy := by
  have h : IFV.hesitancy = fun α ↦ 1 - α.mem - α.nonMem := funext hesitancy_apply
  rw [h]
  exact (continuous_const.sub continuous_mem).sub continuous_nonMem

/-- The score map `IFV.score : IFV → ℝ` is continuous. -/
@[fun_prop] theorem continuous_score : Continuous IFV.score := by
  have h : IFV.score = fun α ↦ α.mem - α.nonMem := funext score_apply
  rw [h]
  exact continuous_mem.sub continuous_nonMem

/-- The accuracy map `IFV.accuracy : IFV → ℝ` is continuous. -/
@[fun_prop] theorem continuous_accuracy : Continuous IFV.accuracy := by
  have h : IFV.accuracy = fun α ↦ α.mem + α.nonMem := funext accuracy_apply
  rw [h]
  exact continuous_mem.add continuous_nonMem

/-- `IFV` is a Hausdorff (`T2Space`) topological space as a subspace of `ℝ × ℝ`. -/
instance instT2Space : T2Space IFV := isEmbedding_toProd.t2Space

/-- Algebraic sum `α ⊕ β = ⟨μ_α + μ_β - μ_α μ_β, ν_α ν_β⟩` on `IFV`. -/
@[expose] def oplus (α β : IFV) : IFV where
  mem := α.mem + β.mem - α.mem * β.mem
  nonMem := α.nonMem * β.nonMem
  mem_nonneg := by
    have h1 : α.mem * β.mem ≤ β.mem := mul_le_of_le_one_left β.mem_nonneg α.mem_le_one
    linarith [α.mem_nonneg]
  nonMem_nonneg := mul_nonneg α.nonMem_nonneg β.nonMem_nonneg
  mem_add_nonMem_le_one := by
    have h1 : α.nonMem ≤ 1 - α.mem := by linarith [α.mem_add_nonMem_le_one]
    have h2 : β.nonMem ≤ 1 - β.mem := by linarith [β.mem_add_nonMem_le_one]
    have hmul : α.nonMem * β.nonMem ≤ (1 - α.mem) * (1 - β.mem) :=
      mul_le_mul h1 h2 β.nonMem_nonneg (by linarith [α.mem_le_one])
    linarith

/-- Membership degree of `α.oplus β`. -/
@[simp, grind =] lemma mem_oplus (α β : IFV) :
    (α.oplus β).mem = α.mem + β.mem - α.mem * β.mem := rfl

/-- Non-membership degree of `α.oplus β`. -/
@[simp, grind =] lemma nonMem_oplus (α β : IFV) :
    (α.oplus β).nonMem = α.nonMem * β.nonMem := rfl

/-- Algebraic product `α ⊗ β = ⟨μ_α μ_β, ν_α + ν_β - ν_α ν_β⟩` on `IFV`. -/
@[expose] def otimes (α β : IFV) : IFV where
  mem := α.mem * β.mem
  nonMem := α.nonMem + β.nonMem - α.nonMem * β.nonMem
  mem_nonneg := mul_nonneg α.mem_nonneg β.mem_nonneg
  nonMem_nonneg := by
    have h1 : α.nonMem * β.nonMem ≤ β.nonMem :=
      mul_le_of_le_one_left β.nonMem_nonneg α.nonMem_le_one
    linarith [α.nonMem_nonneg]
  mem_add_nonMem_le_one := by
    have h1 : α.mem ≤ 1 - α.nonMem := by linarith [α.mem_add_nonMem_le_one]
    have h2 : β.mem ≤ 1 - β.nonMem := by linarith [β.mem_add_nonMem_le_one]
    have hmul : α.mem * β.mem ≤ (1 - α.nonMem) * (1 - β.nonMem) :=
      mul_le_mul h1 h2 β.mem_nonneg (by linarith [α.nonMem_le_one])
    linarith

/-- Membership degree of `α.otimes β`. -/
@[simp, grind =] lemma mem_otimes (α β : IFV) :
    (α.otimes β).mem = α.mem * β.mem := rfl

/-- Non-membership degree of `α.otimes β`. -/
@[simp, grind =] lemma nonMem_otimes (α β : IFV) :
    (α.otimes β).nonMem = α.nonMem + β.nonMem - α.nonMem * β.nonMem := rfl

/-- Positive real scalar multiplication `λ · α = ⟨1 - (1 - μ_α)^λ, ν_α^λ⟩` (`λ > 0`) on `IFV`. -/
@[expose] noncomputable def smul (lam : ℝ) (hlam : 0 < lam) (α : IFV) : IFV where
  mem := 1 - (1 - α.mem) ^ lam
  nonMem := α.nonMem ^ lam
  mem_nonneg := by
    have hle : (1 - α.mem) ^ lam ≤ 1 :=
      Real.rpow_le_one (by linarith [α.mem_le_one]) (by linarith [α.mem_nonneg]) hlam.le
    linarith
  nonMem_nonneg := Real.rpow_nonneg α.nonMem_nonneg lam
  mem_add_nonMem_le_one := by
    have hle : α.nonMem ^ lam ≤ (1 - α.mem) ^ lam :=
      Real.rpow_le_rpow α.nonMem_nonneg (by linarith [α.mem_add_nonMem_le_one]) hlam.le
    linarith

/-- Membership degree of `IFV.smul lam hlam α`. -/
@[simp, grind =] lemma mem_smul (lam : ℝ) (hlam : 0 < lam) (α : IFV) :
    (smul lam hlam α).mem = 1 - (1 - α.mem) ^ lam := rfl

/-- Non-membership degree of `IFV.smul lam hlam α`. -/
@[simp, grind =] lemma nonMem_smul (lam : ℝ) (hlam : 0 < lam) (α : IFV) :
    (smul lam hlam α).nonMem = α.nonMem ^ lam := rfl

/-- Positive real exponentiation `α^λ = ⟨μ_α^λ, 1 - (1 - ν_α)^λ⟩` (`λ > 0`) on `IFV`. -/
@[expose] noncomputable def rpow (α : IFV) (lam : ℝ) (hlam : 0 < lam) : IFV where
  mem := α.mem ^ lam
  nonMem := 1 - (1 - α.nonMem) ^ lam
  mem_nonneg := Real.rpow_nonneg α.mem_nonneg lam
  nonMem_nonneg := by
    have hle : (1 - α.nonMem) ^ lam ≤ 1 :=
      Real.rpow_le_one (by linarith [α.nonMem_le_one]) (by linarith [α.nonMem_nonneg]) hlam.le
    linarith
  mem_add_nonMem_le_one := by
    have hle : α.mem ^ lam ≤ (1 - α.nonMem) ^ lam :=
      Real.rpow_le_rpow α.mem_nonneg (by linarith [α.mem_add_nonMem_le_one]) hlam.le
    linarith

/-- Membership degree of `IFV.rpow α lam hlam`. -/
@[simp, grind =] lemma mem_rpow (α : IFV) (lam : ℝ) (hlam : 0 < lam) :
    (rpow α lam hlam).mem = α.mem ^ lam := rfl

/-- Non-membership degree of `IFV.rpow α lam hlam`. -/
@[simp, grind =] lemma nonMem_rpow (α : IFV) (lam : ℝ) (hlam : 0 < lam) :
    (rpow α lam hlam).nonMem = 1 - (1 - α.nonMem) ^ lam := rfl

/-- Algebraic sum `oplus` is commutative. -/
theorem oplus_comm (α β : IFV) : α.oplus β = β.oplus α := by
  ext <;> simp only [mem_oplus, nonMem_oplus] <;> ring

/-- Algebraic product `otimes` is commutative. -/
theorem otimes_comm (α β : IFV) : α.otimes β = β.otimes α := by
  ext <;> simp only [mem_otimes, nonMem_otimes] <;> ring

/-- `⊥ = ⟨0, 1⟩` is a right identity for `oplus`. -/
@[simp, grind =] theorem oplus_bot (α : IFV) : α.oplus ⊥ = α := by
  ext <;> simp [mem_oplus, nonMem_oplus]

/-- `⊤ = ⟨1, 0⟩` is a right identity for `otimes`. -/
@[simp, grind =] theorem otimes_top (α : IFV) : α.otimes ⊤ = α := by
  ext <;> simp [mem_otimes, nonMem_otimes]

/-- `⊤ = ⟨1, 0⟩` is a left identity for `otimes`. -/
@[simp, grind =] theorem top_otimes (α : IFV) : (⊤ : IFV).otimes α = α := by
  rw [otimes_comm, otimes_top]

/-- De Morgan duality between `compl`, `oplus`, and `otimes`. -/
theorem compl_oplus (α β : IFV) : (α.oplus β).compl = α.compl.otimes β.compl := by
  ext <;> simp [mem_compl, nonMem_compl, mem_oplus, nonMem_oplus, mem_otimes, nonMem_otimes]

/-- De Morgan duality between `compl`, `otimes`, and `oplus`. -/
theorem compl_otimes (α β : IFV) : (α.otimes β).compl = α.compl.oplus β.compl := by
  ext <;> simp [mem_compl, nonMem_compl, mem_oplus, nonMem_oplus, mem_otimes, nonMem_otimes]

/-- De Morgan duality between `compl`, `smul`, and `rpow`. -/
theorem compl_smul (lam : ℝ) (hlam : 0 < lam) (α : IFV) :
    (smul lam hlam α).compl = rpow α.compl lam hlam := by
  ext <;> simp [mem_compl, nonMem_compl, mem_smul, nonMem_smul, mem_rpow, nonMem_rpow]

/-- De Morgan duality between `compl`, `rpow`, and `smul`. -/
theorem compl_rpow (α : IFV) (lam : ℝ) (hlam : 0 < lam) :
    (rpow α lam hlam).compl = smul lam hlam α.compl := by
  ext <;> simp [mem_compl, nonMem_compl, mem_smul, nonMem_smul, mem_rpow, nonMem_rpow]

/-- Scalar multiplication by `1` is the identity on `IFV`. -/
@[simp, grind =] theorem smul_one (α : IFV) : smul 1 zero_lt_one α = α := by
  ext <;> simp [mem_smul, nonMem_smul]

/-- Exponentiation by `1` is the identity on `IFV`. -/
@[simp, grind =] theorem rpow_one (α : IFV) : rpow α 1 zero_lt_one = α := by
  ext <;> simp [mem_rpow, nonMem_rpow]

end IFV

end IntuitionisticFuzzy
