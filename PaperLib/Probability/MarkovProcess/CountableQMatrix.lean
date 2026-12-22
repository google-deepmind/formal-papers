/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.Composition.Prod
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Countable-State Q-Matrices, Transformations, and Jump-Holding Kernels

This module defines continuous-time Markov chain generator $Q$-matrices on an arbitrary state
space $S$, without requiring finiteness or conservativity, together with their fundamental
structural transformations and discrete-time embedded jump-chain / holding-time kernels.

## Main declarations

* `ProbabilityTheory.QMatrix`, `ProbabilityTheory.QMatrix.totalRate`,
  `ProbabilityTheory.QMatrix.cemeteryRate`, `ProbabilityTheory.QMatrix.applyOp`:
  sub-conservative $Q$-matrices $Q : S \to S \to \mathbb{R}$ with diagonal exit rate
  $Q(x) = -Q(x, x)$, cemetery rate $Q(x, \partial) = Q(x) - \sum_{y \neq x} Q(x, y) \ge 0$,
  and generator action $Q f(x) = \sum_{y} Q(x, y) f(y)$.
* `ProbabilityTheory.QMatrix.equiv`, `ProbabilityTheory.QMatrix.restrictSet`,
  `ProbabilityTheory.QMatrix.stopOn`, `ProbabilityTheory.QMatrix.expKill`,
  `ProbabilityTheory.QMatrix.diagKill`, `ProbabilityTheory.QMatrix.dual`:
  transport along state equivalences, restriction $Q^A$ to $A^c$, stopping $\overline{Q}^A$ on
  $A$, constant killing $Q^{(q)}$, state-dependent killing $Q^c$, and $\pi$-duality
  $\widehat{Q}(y, x) = \pi(x) Q(x, y) / \pi(y)$.
* `ProbabilityTheory.QMatrix.holdMeasure`, `ProbabilityTheory.QMatrix.jumpStateMeasure`,
  `ProbabilityTheory.QMatrix.holdKernel`, `ProbabilityTheory.QMatrix.jumpStateKernel`,
  `ProbabilityTheory.QMatrix.jumpHoldKernel`:
  exponential holding-time measures and embedded jump-chain transition kernels on
  $\mathbb{R}_{\ge 0}^\infty \times \mathrm{Option}\,S$ (with `none` modeling the cemetery state
  $\partial$).
* `ProbabilityTheory.zeroQMatrix`, `ProbabilityTheory.twoStateKillQMatrix`,
  `ProbabilityTheory.pureBirthQMatrix`:
  non-degenerate finite and infinite countable-state witnesses.

## References

* R. Loeffen, P. Patie, J. Wang, *Fluctuation theory of continuous-time skip-free downward
  Markov chains with applications to branching processes with immigration*, arXiv:2208.14425
  (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Countable-state sub-conservative Q-matrices -/

/-- A continuous-time Markov chain generator ($Q$-matrix) on a state space `S`, allowing
state-dependent killing (sub-conservativity). For `x ≠ y`, `rate x y ≥ 0`; `rate x x ≤ 0`;
the off-diagonal row sum `∑' y, {x}ᶜ.indicator (rate x) y` converges and is bounded above by
`-rate x x`. -/
structure QMatrix (S : Type*) where
  /-- Transition rate matrix `Q(x, y)`. -/
  rate : S → S → ℝ
  /-- Off-diagonal transition rates are nonnegative. -/
  nonneg_offDiag : ∀ x y, x ≠ y → 0 ≤ rate x y
  /-- Diagonal transition rates are nonpositive. -/
  diag_nonpos : ∀ x, rate x x ≤ 0
  /-- Off-diagonal entries along each row are summable. -/
  summable_offDiag : ∀ x, Summable (fun y ↦ Set.indicator {x}ᶜ (rate x) y)
  /-- Sub-conservativity: the total off-diagonal jump rate is at most `-Q(x, x)`. -/
  subconservative : ∀ x, (∑' y, Set.indicator {x}ᶜ (rate x) y) ≤ -rate x x

namespace QMatrix

section Core

variable {S : Type*} (Q : QMatrix S)

instance : CoeFun (QMatrix S) (fun _ ↦ S → S → ℝ) := ⟨QMatrix.rate⟩

@[ext]
theorem ext {Q₁ Q₂ : QMatrix S} (h : ∀ x y, Q₁ x y = Q₂ x y) : Q₁ = Q₂ := by
  cases Q₁; cases Q₂; congr; ext x y; exact h x y

/-- Off-diagonal entries of `Q` are nonnegative. -/
lemma nonneg_of_ne {x y : S} (hxy : x ≠ y) : 0 ≤ Q x y := Q.nonneg_offDiag x y hxy

/-- Every off-diagonal indicator term along row `x` is nonnegative. -/
lemma indicator_nonneg (x y : S) : 0 ≤ Set.indicator {x}ᶜ (Q x) y := by
  by_cases hy : y = x
  · subst hy; simp
  · rw [Set.indicator_of_mem (by simp [hy])]; exact Q.nonneg_of_ne (Ne.symm hy)

/-- Diagonal entries of `Q` are nonpositive. -/
lemma diag_nonpos_apply (x : S) : Q x x ≤ 0 := Q.diag_nonpos x

/-- Total exit rate `Q(x) := -Q(x, x) ≥ 0` out of state `x`. -/
noncomputable def totalRate (x : S) : ℝ := -Q x x

/-- Definitional unfolding of `ProbabilityTheory.QMatrix.totalRate`. -/
lemma totalRate_def : Q.totalRate = fun x ↦ -Q x x := by unfold totalRate; rfl

/-- Evaluation of `ProbabilityTheory.QMatrix.totalRate`. -/
@[simp, grind =]
lemma totalRate_apply (x : S) : Q.totalRate x = -Q x x := by unfold totalRate; rfl

/-- `Q.totalRate x` is nonnegative. -/
lemma totalRate_nonneg (x : S) : 0 ≤ Q.totalRate x := neg_nonneg.mpr (Q.diag_nonpos x)

/-- Relation between `Q x x` and `Q.totalRate x`. -/
lemma diag_eq_neg_totalRate (x : S) : Q x x = -Q.totalRate x := by simp

private lemma summable_singleton_indicator (x : S) : Summable (Set.indicator {x} (Q x)) := by
  classical
  exact (hasSum_ite_eq x (Q x x)).summable.congr fun y ↦ by
    by_cases hy : y = x
    · subst hy; simp
    · simp [Set.indicator_of_notMem, hy]

/-- Every row of `Q` is summable. -/
lemma summable_row (x : S) : Summable (Q x) := by
  refine ((Q.summable_offDiag x).add (Q.summable_singleton_indicator x)).congr fun y ↦ ?_
  by_cases hy : y = x
  · subst hy; simp
  · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]

/-- Every row of `Q` is absolutely summable. -/
lemma summable_abs_row (x : S) : Summable (fun y ↦ |Q x y|) := by
  classical
  have hdiag : Summable (fun y ↦ |Set.indicator {x} (Q x) y|) :=
    (hasSum_ite_eq x |Q x x|).summable.congr fun y ↦ by
      by_cases hy : y = x
      · subst hy; simp
      · simp [Set.indicator_of_notMem, hy]
  have hoff : Summable (fun y ↦ |Set.indicator {x}ᶜ (Q x) y|) :=
    (Q.summable_offDiag x).congr fun y ↦ (abs_of_nonneg (Q.indicator_nonneg x y)).symm
  refine (hoff.add hdiag).congr fun y ↦ ?_
  by_cases hy : y = x
  · subst hy; simp
  · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]

/-- Decomposition of `∑' y, Q x y` into diagonal and off-diagonal sums. -/
lemma tsum_row_eq_diag_add_offDiag (x : S) :
    (∑' y, Q x y) = Q x x + ∑' y, Set.indicator {x}ᶜ (Q x) y := by
  classical
  have hEq : Q x = fun y ↦ Set.indicator {x} (Q x) y + Set.indicator {x}ᶜ (Q x) y := by
    ext y
    by_cases hy : y = x
    · subst hy; simp
    · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]
  have hsing : (∑' y, Set.indicator {x} (Q x) y) = Q x x := by
    simp [Set.indicator_apply]
  conv_lhs => rw [hEq]
  rw [Summable.tsum_add (Q.summable_singleton_indicator x) (Q.summable_offDiag x), hsing]

/-- Total off-diagonal jump rate out of `x` is at most `Q.totalRate x`. -/
lemma tsum_offDiag_le_totalRate (x : S) :
    (∑' y, Set.indicator {x}ᶜ (Q x) y) ≤ Q.totalRate x := by
  simpa [totalRate_apply] using Q.subconservative x

/-- Every entry `Q x y` is bounded in absolute value by `Q.totalRate x`. -/
lemma abs_entry_le_totalRate (x y : S) : |Q x y| ≤ Q.totalRate x := by
  by_cases hy : y = x
  · rcases hy with rfl; simp [abs_of_nonpos (Q.diag_nonpos _)]
  · rw [abs_of_nonneg (Q.nonneg_of_ne (Ne.symm hy))]
    have hle : Set.indicator {x}ᶜ (Q x) y ≤ ∑' z, Set.indicator {x}ᶜ (Q x) z :=
      (Q.summable_offDiag x).le_tsum y (fun z _ ↦ Q.indicator_nonneg x z)
    rw [Set.indicator_of_mem (by simp [hy])] at hle
    exact hle.trans (Q.tsum_offDiag_le_totalRate x)

/-- Killing (cemetery) rate `Q(x, ∂) := Q(x) - ∑_{y ≠ x} Q(x, y) ≥ 0`. -/
noncomputable def cemeteryRate (x : S) : ℝ :=
  Q.totalRate x - ∑' y, Set.indicator {x}ᶜ (Q x) y

/-- Definitional unfolding of `ProbabilityTheory.QMatrix.cemeteryRate`. -/
lemma cemeteryRate_def :
    Q.cemeteryRate = fun x ↦ Q.totalRate x - ∑' y, Set.indicator {x}ᶜ (Q x) y := by
  unfold cemeteryRate; rfl

/-- Evaluation of `ProbabilityTheory.QMatrix.cemeteryRate`. -/
@[simp, grind =]
lemma cemeteryRate_apply (x : S) :
    Q.cemeteryRate x = Q.totalRate x - ∑' y, Set.indicator {x}ᶜ (Q x) y := by
  unfold cemeteryRate; rfl

/-- `Q.cemeteryRate x` is nonnegative by sub-conservativity. -/
lemma cemeteryRate_nonneg (x : S) : 0 ≤ Q.cemeteryRate x :=
  sub_nonneg.mpr (Q.tsum_offDiag_le_totalRate x)

/-- Identity `(∑' y, Set.indicator {x}ᶜ (Q x) y) + Q.cemeteryRate x = Q.totalRate x`. -/
lemma tsum_offDiag_add_cemeteryRate (x : S) :
    (∑' y, Set.indicator {x}ᶜ (Q x) y) + Q.cemeteryRate x = Q.totalRate x := by
  simp [cemeteryRate_apply]

/-- Relation `Q.cemeteryRate x = -(∑' y, Q x y)`. -/
lemma cemeteryRate_eq_neg_tsum_row (x : S) :
    Q.cemeteryRate x = -∑' y, Q x y := by
  rw [Q.tsum_row_eq_diag_add_offDiag x, cemeteryRate_apply, totalRate_apply]
  ring

/-- Row sum `∑' y, Q x y = -Q.cemeteryRate x ≤ 0`. -/
lemma tsum_row_eq_neg_cemeteryRate (x : S) :
    (∑' y, Q x y) = -Q.cemeteryRate x := by
  rw [Q.cemeteryRate_eq_neg_tsum_row x, neg_neg]

/-- Row sum of `Q` is nonpositive. -/
lemma tsum_row_nonpos (x : S) : (∑' y, Q x y) ≤ 0 := by
  rw [Q.tsum_row_eq_neg_cemeteryRate x]
  exact neg_nonpos.mpr (Q.cemeteryRate_nonneg x)

/-- `Q.cemeteryRate x ≤ Q.totalRate x`. -/
lemma cemeteryRate_le_totalRate (x : S) : Q.cemeteryRate x ≤ Q.totalRate x := by
  rw [cemeteryRate_apply]
  exact sub_le_self _ (tsum_nonneg (fun y ↦ Q.indicator_nonneg x y))

/-- Generator action `(Q f)(x) := ∑' y, Q x y * f y`. -/
noncomputable def applyOp (f : S → ℝ) (x : S) : ℝ := ∑' y, Q x y * f y

/-- Definitional unfolding of `ProbabilityTheory.QMatrix.applyOp`. -/
lemma applyOp_def (f : S → ℝ) : Q.applyOp f = fun x ↦ ∑' y, Q x y * f y := by
  unfold applyOp; rfl

/-- Evaluation of `ProbabilityTheory.QMatrix.applyOp`. -/
@[simp, grind =]
lemma applyOp_apply (f : S → ℝ) (x : S) : Q.applyOp f x = ∑' y, Q x y * f y := by
  unfold applyOp; rfl

/-- Summability of `y ↦ Q x y * f y` when `f` is bounded. -/
lemma summable_mul_of_bounded {f : S → ℝ} {M : ℝ} (hf : ∀ y, |f y| ≤ M) (x : S) :
    Summable (fun y ↦ Q x y * f y) := by
  refine Summable.of_norm_bounded ((Q.summable_abs_row x).mul_left M) fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hf y) (abs_nonneg (Q x y))

/-- Summability of `y ↦ Q x y * f y` when `y ↦ |Q x y * f y|` is summable. -/
lemma summable_mul_of_abs {f : S → ℝ} {x : S} (hf : Summable (fun y ↦ |Q x y * f y|)) :
    Summable (fun y ↦ Q x y * f y) :=
  Summable.of_norm hf

/-- Generator action on a constant function `fun _ ↦ c`. -/
lemma applyOp_const (c : ℝ) (x : S) :
    Q.applyOp (fun _ ↦ c) x = -Q.cemeteryRate x * c := by
  rw [applyOp_apply, tsum_mul_right, Q.tsum_row_eq_neg_cemeteryRate x]

/-- Additivity of `Q.applyOp`. -/
lemma applyOp_add {f g : S → ℝ} {x : S}
    (hf : Summable (fun y ↦ Q x y * f y)) (hg : Summable (fun y ↦ Q x y * g y)) :
    Q.applyOp (f + g) x = Q.applyOp f x + Q.applyOp g x := by
  simp only [applyOp_apply, Pi.add_apply, mul_add]
  exact Summable.tsum_add hf hg

/-- Scalar linearity of `Q.applyOp`. -/
lemma applyOp_const_mul (c : ℝ) (f : S → ℝ) (x : S) :
    Q.applyOp (fun y ↦ c * f y) x = c * Q.applyOp f x := by
  simp only [applyOp_apply]
  calc ∑' y, Q x y * (c * f y)
      = ∑' y, c * (Q x y * f y) := tsum_congr fun y ↦ by ring
    _ = c * ∑' y, Q x y * f y := tsum_mul_left

/-- On a finite state space, `Q.applyOp f x` equals the finite sum `∑ y, Q x y * f y`. -/
lemma applyOp_eq_finset_sum [Fintype S] (f : S → ℝ) (x : S) :
    Q.applyOp f x = ∑ y : S, Q x y * f y := by
  rw [applyOp_apply, tsum_fintype]

end Core

/-! ### Structural transformations on Q-matrices -/

section Transformations

variable {S S' : Type*}

/-- Transport of a `QMatrix` along a bijection `e : S ≃ S'`. -/
noncomputable def equiv (e : S ≃ S') (Q : QMatrix S) : QMatrix S' where
  rate x' y' := Q (e.symm x') (e.symm y')
  nonneg_offDiag x' y' hxy := Q.nonneg_offDiag _ _ (fun h ↦ hxy (e.symm.injective h))
  diag_nonpos x' := Q.diag_nonpos (e.symm x')
  summable_offDiag x' := by
    have hcomp := (Q.summable_offDiag (e.symm x')).comp_injective e.symm.injective
    refine hcomp.congr fun y' ↦ ?_
    by_cases hy' : y' = x'
    · subst hy'; simp
    · have hne : e.symm y' ≠ e.symm x' := fun h ↦ hy' (e.symm.injective h)
      simp [Function.comp_apply, Set.indicator_of_mem, hy', hne]
  subconservative x' := by
    have hsum : (∑' y', Set.indicator {x'}ᶜ (fun z' ↦ Q (e.symm x') (e.symm z')) y') =
        ∑' y, Set.indicator {e.symm x'}ᶜ (Q (e.symm x')) y := by
      calc (∑' y', Set.indicator {x'}ᶜ (fun z' ↦ Q (e.symm x') (e.symm z')) y')
          = ∑' y', Set.indicator {e.symm x'}ᶜ (Q (e.symm x')) (e.symm y') := by
            refine tsum_congr fun y' ↦ ?_
            by_cases hy' : y' = x'
            · subst hy'; simp
            · have hne : e.symm y' ≠ e.symm x' := fun h ↦ hy' (e.symm.injective h)
              simp [Set.indicator_of_mem, hy', hne]
        _ = ∑' y, Set.indicator {e.symm x'}ᶜ (Q (e.symm x')) y := e.symm.tsum_eq _
    rw [hsum]
    exact Q.subconservative (e.symm x')

/-- Pointwise evaluation of `Q.equiv e`. -/
@[simp, grind =]
lemma equiv_apply (e : S ≃ S') (Q : QMatrix S) (x' y' : S') :
    Q.equiv e x' y' = Q (e.symm x') (e.symm y') := by unfold equiv; rfl

/-- Total exit rate under `Q.equiv e`. -/
lemma equiv_totalRate (e : S ≃ S') (Q : QMatrix S) (x' : S') :
    (Q.equiv e).totalRate x' = Q.totalRate (e.symm x') := by
  simp [totalRate_apply]

/-- Killing (restriction) of `Q` upon hitting a subset `A : Set S`: the killed chain evolves on
the state space `↥Aᶜ` with rates `Q^A(x, y) = Q(x, y)` for `x, y ∈ Aᶜ`. -/
noncomputable def restrictSet (Q : QMatrix S) (A : Set S) : QMatrix ↥Aᶜ where
  rate x y := Q x.val y.val
  nonneg_offDiag x y hxy := Q.nonneg_offDiag x.val y.val (fun h ↦ hxy (Subtype.ext h))
  diag_nonpos x := Q.diag_nonpos x.val
  summable_offDiag x := by
    have hcomp := (Q.summable_offDiag x.val).subtype (fun y ↦ y ∈ Aᶜ)
    refine hcomp.congr fun y ↦ ?_
    by_cases hy : y = x
    · subst hy; simp
    · have hne : y.val ≠ x.val := fun h ↦ hy (Subtype.ext h)
      simp [Function.comp_apply, Set.indicator_of_mem, hy, hne]
  subconservative x := by
    have hle : (∑' y : ↥Aᶜ, Set.indicator {x}ᶜ (fun z ↦ Q x.val z.val) y) ≤
        ∑' y : S, Set.indicator {x.val}ᶜ (Q x.val) y := by
      calc ∑' y : ↥Aᶜ, Set.indicator {x}ᶜ (fun z ↦ Q x.val z.val) y
          = ∑' y : ↥Aᶜ, Set.indicator {x.val}ᶜ (Q x.val) y.val := by
            refine tsum_congr fun y ↦ ?_
            by_cases hy : y = x
            · subst hy; simp
            · have hne : y.val ≠ x.val := fun h ↦ hy (Subtype.ext h)
              simp [Set.indicator_of_mem, hy, hne]
        _ ≤ ∑' y : S, Set.indicator {x.val}ᶜ (Q x.val) y :=
            Summable.tsum_subtype_le _ Aᶜ (fun y ↦ Q.indicator_nonneg x.val y)
              (Q.summable_offDiag x.val)
    exact hle.trans (Q.subconservative x.val)

/-- Pointwise evaluation of `Q.restrictSet A`. -/
@[simp, grind =]
lemma restrictSet_apply (Q : QMatrix S) (A : Set S) (x y : ↥Aᶜ) :
    Q.restrictSet A x y = Q x.val y.val := by unfold restrictSet; rfl

/-- Total exit rate of `Q.restrictSet A` agrees with `Q.totalRate` on `Aᶜ`. -/
lemma restrictSet_totalRate (Q : QMatrix S) (A : Set S) (x : ↥Aᶜ) :
    (Q.restrictSet A).totalRate x = Q.totalRate x.val := by
  simp [totalRate_apply]

/-- Stopping of `Q` upon hitting a subset `A : Set S`: rows `x ∈ A` are set identically to `0`,
making states in `A` absorbing. -/
noncomputable def stopOn (Q : QMatrix S) (A : Set S) : QMatrix S where
  rate x y := @ite _ (x ∈ A) (Classical.propDecidable _) 0 (Q x y)
  nonneg_offDiag x y hxy := by
    classical
    split_ifs
    · exact le_rfl
    · exact Q.nonneg_offDiag x y hxy
  diag_nonpos x := by
    classical
    split_ifs
    · exact le_rfl
    · exact Q.diag_nonpos x
  summable_offDiag x := by
    classical
    by_cases hx : x ∈ A
    · convert summable_zero with y; simp [Set.indicator_apply, hx]
    · exact (Q.summable_offDiag x).congr fun y ↦ by simp [Set.indicator_apply, hx]
  subconservative x := by
    classical
    by_cases hx : x ∈ A
    · simp [Set.indicator_apply, hx]
    · have hEq : (fun y ↦ Set.indicator {x}ᶜ (fun z ↦ @ite _ (x ∈ A)
          (Classical.propDecidable _) (0 : ℝ) (Q x z)) y) =
          fun y ↦ Set.indicator {x}ᶜ (Q x) y := by
        ext y; simp [Set.indicator_apply, hx]
      rw [hEq]; simp only [hx, ↓reduceIte]
      exact Q.subconservative x

/-- Evaluation of `Q.stopOn A` at a state `x ∈ A`. -/
@[simp]
lemma stopOn_apply_of_mem (Q : QMatrix S) {A : Set S} {x : S} (hx : x ∈ A) (y : S) :
    Q.stopOn A x y = 0 := by
  unfold stopOn
  exact ite_eq_left hx

/-- Evaluation of `Q.stopOn A` at a state `x ∉ A`. -/
@[simp]
lemma stopOn_apply_of_notMem (Q : QMatrix S) {A : Set S} {x : S} (hx : x ∉ A) (y : S) :
    Q.stopOn A x y = Q x y := by
  unfold stopOn
  exact ite_eq_right hx

/-- Total exit rate of `Q.stopOn A` at `x ∈ A` is `0`. -/
lemma stopOn_totalRate_of_mem (Q : QMatrix S) {A : Set S} {x : S} (hx : x ∈ A) :
    (Q.stopOn A).totalRate x = 0 := by
  simp [Q.stopOn_apply_of_mem hx]

/-- Total exit rate of `Q.stopOn A` at `x ∉ A` is `Q.totalRate x`. -/
lemma stopOn_totalRate_of_notMem (Q : QMatrix S) {A : Set S} {x : S} (hx : x ∉ A) :
    (Q.stopOn A).totalRate x = Q.totalRate x := by
  simp [Q.stopOn_apply_of_notMem hx]

/-- State-dependent diagonal killing `Q^c(x, y) = Q(x, y) - c(x) δ_{x, y}` for `c ≥ 0`. -/
noncomputable def diagKill (Q : QMatrix S) (c : S → ℝ) (hc : ∀ x, 0 ≤ c x) : QMatrix S where
  rate x y := @ite _ (x = y) (Classical.propDecidable _) (Q x x - c x) (Q x y)
  nonneg_offDiag x y hxy := by
    classical
    rw [ite_eq_right hxy]
    exact Q.nonneg_offDiag x y hxy
  diag_nonpos x := by
    classical
    rw [ite_eq_left rfl]
    linarith [Q.diag_nonpos x, hc x]
  summable_offDiag x := by
    classical
    refine (Q.summable_offDiag x).congr fun y ↦ ?_
    by_cases hy : y = x
    · subst hy; simp
    · simp [Set.indicator_of_mem, hy, Ne.symm hy]
  subconservative x := by
    classical
    have hEq : (fun y ↦ Set.indicator {x}ᶜ (fun z ↦ if x = z then Q x x - c x else Q x z) y) =
        fun y ↦ Set.indicator {x}ᶜ (Q x) y := by
      ext y
      by_cases hy : y = x
      · subst hy; simp
      · simp [Set.indicator_of_mem, hy, Ne.symm hy]
    rw [hEq, ite_eq_left rfl]
    linarith [Q.subconservative x, hc x]

/-- Pointwise evaluation of `Q.diagKill c hc`. -/
@[simp]
lemma diagKill_apply_eq_ite (Q : QMatrix S) (c : S → ℝ) (hc : ∀ x, 0 ≤ c x) (x y : S)
    [Decidable (x = y)] :
    Q.diagKill c hc x y = if x = y then Q x x - c x else Q x y := by
  unfold diagKill
  dsimp
  split_ifs <;> rfl

/-- Diagonal evaluation of `Q.diagKill c hc`. -/
@[simp]
lemma diagKill_diag (Q : QMatrix S) (c : S → ℝ) (hc : ∀ x, 0 ≤ c x) (x : S) :
    Q.diagKill c hc x x = Q x x - c x := by
  classical
  rw [diagKill_apply_eq_ite, ite_eq_left rfl]

/-- Off-diagonal evaluation of `Q.diagKill c hc`. -/
@[simp]
lemma diagKill_of_ne (Q : QMatrix S) (c : S → ℝ) (hc : ∀ x, 0 ≤ c x) {x y : S} (hxy : x ≠ y) :
    Q.diagKill c hc x y = Q x y := by
  classical
  rw [diagKill_apply_eq_ite, ite_eq_right hxy]

/-- Total exit rate of `Q.diagKill c hc`. -/
lemma diagKill_totalRate (Q : QMatrix S) (c : S → ℝ) (hc : ∀ x, 0 ≤ c x) (x : S) :
    (Q.diagKill c hc).totalRate x = Q.totalRate x + c x := by
  rw [totalRate_apply, diagKill_diag, totalRate_apply]
  ring

/-- Cemetery rate of `Q.diagKill c hc`. -/
lemma diagKill_cemeteryRate (Q : QMatrix S) (c : S → ℝ) (hc : ∀ x, 0 ≤ c x) (x : S) :
    (Q.diagKill c hc).cemeteryRate x = Q.cemeteryRate x + c x := by
  have hEq : (fun y ↦ Set.indicator {x}ᶜ (Q.diagKill c hc x) y) =
      fun y ↦ Set.indicator {x}ᶜ (Q x) y := by
    ext y
    by_cases hy : y = x
    · subst hy; simp
    · simp [Set.indicator_of_mem, hy, Ne.symm hy]
  rw [cemeteryRate_apply, hEq, diagKill_totalRate, cemeteryRate_apply]
  ring

/-- Constant exponential killing `Q^{(q)}(x, y) = Q(x, y) - q δ_{x, y}` for `q ≥ 0`. -/
noncomputable def expKill (Q : QMatrix S) {q : ℝ} (hq : 0 ≤ q) : QMatrix S :=
  Q.diagKill (fun _ ↦ q) (fun _ ↦ hq)

/-- Definitional unfolding of `ProbabilityTheory.QMatrix.expKill`. -/
lemma expKill_def (Q : QMatrix S) {q : ℝ} (hq : 0 ≤ q) :
    Q.expKill hq = Q.diagKill (fun _ ↦ q) (fun _ ↦ hq) := by unfold expKill; rfl

/-- Evaluation of `Q.expKill hq`. -/
@[simp]
lemma expKill_apply_eq_ite (Q : QMatrix S) {q : ℝ} (hq : 0 ≤ q) (x y : S)
    [Decidable (x = y)] :
    Q.expKill hq x y = if x = y then Q x x - q else Q x y := by
  rw [expKill_def, diagKill_apply_eq_ite]

/-- Total exit rate of `Q.expKill hq`. -/
lemma expKill_totalRate (Q : QMatrix S) {q : ℝ} (hq : 0 ≤ q) (x : S) :
    (Q.expKill hq).totalRate x = Q.totalRate x + q := by
  rw [expKill_def, diagKill_totalRate]

/-- Cemetery rate of `Q.expKill hq`. -/
lemma expKill_cemeteryRate (Q : QMatrix S) {q : ℝ} (hq : 0 ≤ q) (x : S) :
    (Q.expKill hq).cemeteryRate x = Q.cemeteryRate x + q := by
  rw [expKill_def, diagKill_cemeteryRate]

/-- Time-reversed / `π`-dual `Q`-matrix `Q̂(y, x) := π(x) Q(x, y) / π(y)` with respect to a
strictly positive `Q`-excessive weight `π : S → (0, ∞)`. -/
noncomputable def dual (Q : QMatrix S) (π : S → ℝ) (hπ_pos : ∀ x, 0 < π x)
    (hπ_sum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hπ_exc : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y)) :
    QMatrix S where
  rate y x := π x * Q x y / π y
  nonneg_offDiag y x hyx :=
    div_nonneg (mul_nonneg (hπ_pos x).le (Q.nonneg_offDiag x y (Ne.symm hyx)))
      (hπ_pos y).le
  diag_nonpos y := by
    rw [mul_div_cancel_left₀ _ (hπ_pos y).ne']
    exact Q.diag_nonpos y
  summable_offDiag y := by
    have hsm := (hπ_sum y).div_const (π y)
    refine hsm.congr fun x ↦ ?_
    by_cases hx : x = y
    · subst hx; simp
    · simp [Set.indicator_of_mem, hx]
  subconservative y := by
    have hEq : (fun x ↦ Set.indicator {y}ᶜ (fun z ↦ π z * Q z y / π y) x) =
        fun x ↦ (π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) / π y := by
      ext x
      by_cases hx : x = y
      · subst hx; simp
      · simp [Set.indicator_of_mem, hx]
    rw [hEq, tsum_div_const]
    have hdiv : (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) / π y ≤
        -(π y * Q y y) / π y :=
      div_le_div_of_nonneg_right (hπ_exc y) (hπ_pos y).le
    have hdiag : -(π y * Q y y / π y) = -(π y * Q y y) / π y := (neg_div _ _).symm
    simpa [hdiag] using hdiv

/-- Pointwise evaluation of `Q.dual π`. -/
@[simp, grind =]
lemma dual_apply (Q : QMatrix S) (π : S → ℝ) (hπ_pos : ∀ x, 0 < π x)
    (hπ_sum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hπ_exc : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y))
    (y x : S) :
    Q.dual π hπ_pos hπ_sum hπ_exc y x = π x * Q x y / π y := by unfold dual; rfl

/-- Diagonal entries and exit rates are preserved by `Q.dual`. -/
lemma dual_totalRate (Q : QMatrix S) (π : S → ℝ) (hπ_pos : ∀ x, 0 < π x)
    (hπ_sum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hπ_exc : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y))
    (y : S) :
    (Q.dual π hπ_pos hπ_sum hπ_exc).totalRate y = Q.totalRate y := by
  rw [totalRate_apply, dual_apply, mul_comm (π y), mul_div_cancel_right₀ _ (hπ_pos y).ne',
    totalRate_apply]

/-- Taking the `π`-dual twice recovers `Q`. -/
lemma dual_dual (Q : QMatrix S) (π : S → ℝ) (hπ_pos : ∀ x, 0 < π x)
    (hπ_sum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hπ_exc : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y))
    (hπ_sum₂ : ∀ x, Summable (fun y ↦ π y * Set.indicator {x}ᶜ (fun z ↦
      Q.dual π hπ_pos hπ_sum hπ_exc z x) y))
    (hπ_exc₂ : ∀ x, (∑' y, π y * Set.indicator {x}ᶜ (fun z ↦
      Q.dual π hπ_pos hπ_sum hπ_exc z x) y) ≤
        -(π x * Q.dual π hπ_pos hπ_sum hπ_exc x x)) :
    (Q.dual π hπ_pos hπ_sum hπ_exc).dual π hπ_pos hπ_sum₂ hπ_exc₂ = Q := by
  ext x y
  rw [dual_apply, dual_apply]
  field_simp [(hπ_pos x).ne', (hπ_pos y).ne']

/-- Pointwise rate commutation between `dual` and `restrictSet`: `(Q̂)^A` equals `(Q^A)̂` on
entries. -/
lemma dual_restrictSet_rate (Q : QMatrix S) (π : S → ℝ) (hπ_pos : ∀ x, 0 < π x)
    (hπ_sum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hπ_exc : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y))
    (A : Set S) (y x : ↥Aᶜ) :
    (Q.dual π hπ_pos hπ_sum hπ_exc).restrictSet A y x =
      π x.val * Q.restrictSet A x y / π y.val := by
  simp [restrictSet_apply, dual_apply]

end Transformations

/-! ### Exponential holding-time measures and embedded jump-chain kernels -/

section JumpHoldKernels

variable {S : Type*} (Q : QMatrix S)

/-- Extended holding-time distribution in state `y : Option S`. For the cemetery state `none`
or an absorbing state `some x` with `Q.totalRate x = 0`, it puts point mass `1` at `⊤`. For a
non-absorbing state `some x` with `Q.totalRate x > 0`, it is the pushforward of `expMeasure
(Q.totalRate x)` to `ℝ≥0∞` via `ENNReal.ofReal`. -/
noncomputable def holdMeasure (y : Option S) : Measure ℝ≥0∞ :=
  match y with
  | none => Measure.dirac ⊤
  | some x =>
      @ite _ (Q.totalRate x = 0) (Classical.propDecidable _) (Measure.dirac ⊤)
        ((expMeasure (Q.totalRate x)).map ENNReal.ofReal)

/-- Definitional unfolding of `ProbabilityTheory.QMatrix.holdMeasure` at `none`. -/
@[simp]
lemma holdMeasure_none : Q.holdMeasure none = Measure.dirac ⊤ := by unfold holdMeasure; rfl

/-- Evaluation of `Q.holdMeasure (some x)` when `Q.totalRate x = 0`. -/
lemma holdMeasure_of_totalRate_eq_zero {x : S} (hx : Q.totalRate x = 0) :
    Q.holdMeasure (some x) = Measure.dirac ⊤ := by
  unfold holdMeasure
  exact ite_eq_left hx

/-- Evaluation of `Q.holdMeasure (some x)` when `0 < Q.totalRate x`. -/
lemma holdMeasure_of_totalRate_pos {x : S} (hx : 0 < Q.totalRate x) :
    Q.holdMeasure (some x) = (expMeasure (Q.totalRate x)).map ENNReal.ofReal := by
  unfold holdMeasure
  exact ite_eq_right hx.ne'

/-- Every `Q.holdMeasure y` is a probability measure on `ℝ≥0∞`. -/
instance instIsProbabilityMeasureHoldMeasure (y : Option S) :
    IsProbabilityMeasure (Q.holdMeasure y) := by
  cases y with
  | none => rw [holdMeasure_none]; infer_instance
  | some x =>
      rcases eq_or_lt_of_le (Q.totalRate_nonneg x) with h0 | hpos
      · rw [Q.holdMeasure_of_totalRate_eq_zero h0.symm]; infer_instance
      · rw [Q.holdMeasure_of_totalRate_pos hpos]
        have : IsProbabilityMeasure (expMeasure (Q.totalRate x)) :=
          isProbabilityMeasure_expMeasure hpos
        infer_instance

/-- Probability of holding strictly past finite time `t : ℝ≥0` from `some x`:
`Q.holdMeasure (some x) (Set.Ioi (t : ℝ≥0∞)) = ENNReal.ofReal (Real.exp (-Q.totalRate x * t))`. -/
lemma holdMeasure_Ioi_coe (x : S) (t : ℝ≥0) :
    Q.holdMeasure (some x) (Set.Ioi (t : ℝ≥0∞)) =
      ENNReal.ofReal (Real.exp (-Q.totalRate x * t)) := by
  rcases eq_or_lt_of_le (Q.totalRate_nonneg x) with h0 | hpos
  · rw [Q.holdMeasure_of_totalRate_eq_zero h0.symm, Measure.dirac_apply' _ measurableSet_Ioi,
      ← h0]
    simp
  · rw [Q.holdMeasure_of_totalRate_pos hpos,
      Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi]
    have hpre : ENNReal.ofReal ⁻¹' Set.Ioi (t : ℝ≥0∞) = Set.Ioi (t : ℝ) := by
      ext r
      simp only [Set.mem_preimage, Set.mem_Ioi]
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.coe_nonneg]
    have : IsProbabilityMeasure (expMeasure (Q.totalRate x)) :=
      isProbabilityMeasure_expMeasure hpos
    have hcdf : (expMeasure (Q.totalRate x)) (Set.Iic (t : ℝ)) =
        ENNReal.ofReal (1 - Real.exp (-(Q.totalRate x * (t : ℝ)))) := by
      have h1 : (expMeasure (Q.totalRate x)).real (Set.Iic (t : ℝ)) =
          1 - Real.exp (-(Q.totalRate x * (t : ℝ))) := by
        rw [← cdf_eq_real, cdf_expMeasure_eq hpos (t : ℝ), ite_eq_left t.coe_nonneg]
      rw [← h1, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have h1eq : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    have hsub_nn : 0 ≤ 1 - Real.exp (-(Q.totalRate x * (t : ℝ))) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hpos.le t.coe_nonneg)))
    rw [hpre, ← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
      measure_univ, hcdf, h1eq, ← ENNReal.ofReal_sub _ hsub_nn]
    congr 1
    rw [neg_mul]
    ring

/-- Holding time is strictly positive with probability `1`: `Q.holdMeasure y {0} = 0`. -/
lemma holdMeasure_singleton_zero (y : Option S) : Q.holdMeasure y {0} = 0 := by
  cases y with
  | none =>
      rw [holdMeasure_none, Measure.dirac_apply' _ (measurableSet_singleton 0)]
      simp
  | some x =>
      rcases eq_or_lt_of_le (Q.totalRate_nonneg x) with h0 | hpos
      · rw [Q.holdMeasure_of_totalRate_eq_zero h0.symm,
          Measure.dirac_apply' _ (measurableSet_singleton 0)]
        simp
      · rw [Q.holdMeasure_of_totalRate_pos hpos,
          Measure.map_apply ENNReal.measurable_ofReal (measurableSet_singleton 0)]
        have hsub : ENNReal.ofReal ⁻¹' {0} ⊆ Set.Iic (0 : ℝ) := fun r hr ↦ by
          simpa using hr
        refine measure_mono_null hsub ?_
        have : IsProbabilityMeasure (expMeasure (Q.totalRate x)) :=
          isProbabilityMeasure_expMeasure hpos
        have hcdf0 : (expMeasure (Q.totalRate x)).real (Set.Iic (0 : ℝ)) = 0 := by
          rw [← cdf_eq_real, cdf_expMeasure_eq hpos 0, ite_eq_left le_rfl]
          simp
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hcdf0
        rcases hcdf0 with h0 | htop
        · exact h0
        · exact absurd htop (measure_ne_top _ _)

/-- Probability mass of `⊤` under `Q.holdMeasure (some x)`: `1` if `Q.totalRate x = 0`, else `0`. -/
lemma holdMeasure_singleton_top (x : S) [Decidable (Q.totalRate x = 0)] :
    Q.holdMeasure (some x) {⊤} = if Q.totalRate x = 0 then 1 else 0 := by
  split_ifs with h0
  · rw [Q.holdMeasure_of_totalRate_eq_zero h0, Measure.dirac_apply' _ (measurableSet_singleton ⊤)]
    simp
  · have hpos : 0 < Q.totalRate x := lt_of_le_of_ne (Q.totalRate_nonneg x) (Ne.symm h0)
    rw [Q.holdMeasure_of_totalRate_pos hpos,
      Measure.map_apply ENNReal.measurable_ofReal (measurableSet_singleton ⊤)]
    have hempty : ENNReal.ofReal ⁻¹' ({⊤} : Set ℝ≥0∞) = ∅ := by
      ext r; simp [ENNReal.ofReal_ne_top]
    rw [hempty, measure_empty]

/-- Mean holding time `∫⁻ h, h ∂(Q.holdMeasure (some x))`: `⊤` if `Q.totalRate x = 0`, and
`(ENNReal.ofReal (Q.totalRate x))⁻¹` if `0 < Q.totalRate x`. -/
lemma lintegral_id_holdMeasure (x : S) [Decidable (Q.totalRate x = 0)] :
    ∫⁻ h, h ∂(Q.holdMeasure (some x)) =
      if Q.totalRate x = 0 then ⊤ else (ENNReal.ofReal (Q.totalRate x))⁻¹ := by
  split_ifs with h0
  · rw [Q.holdMeasure_of_totalRate_eq_zero h0, lintegral_dirac]
  · have hpos : 0 < Q.totalRate x := lt_of_le_of_ne (Q.totalRate_nonneg x) (Ne.symm h0)
    rw [Q.holdMeasure_of_totalRate_pos hpos]
    change (∫⁻ h, id h ∂(expMeasure (Q.totalRate x)).map ENNReal.ofReal) = _
    rw [lintegral_map measurable_id ENNReal.measurable_ofReal]
    simp_rw [id_eq]
    have hpdf : expMeasure (Q.totalRate x) =
        volume.withDensity (fun r ↦ ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) r)) := rfl
    rw [hpdf, lintegral_withDensity_eq_lintegral_mul volume
      (Measurable.ennreal_ofReal (measurable_exponentialPDFReal (Q.totalRate x)))
      ENNReal.measurable_ofReal]
    have hsplit : ∫⁻ r : ℝ, ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) r) *
          ENNReal.ofReal r =
        ∫⁻ r in Set.Ioi (0 : ℝ), exponentialPDF (Q.totalRate x) r * ENNReal.ofReal r := by
      have hzero : ∫⁻ r in (Set.Ioi (0 : ℝ))ᶜ,
          exponentialPDF (Q.totalRate x) r * ENNReal.ofReal r = 0 := by
        refine setLIntegral_eq_zero measurableSet_Ioi.compl fun r hr ↦ ?_
        have hr0 : r ≤ 0 := not_lt.mp (by simpa using hr)
        simp [ENNReal.ofReal_eq_zero.mpr hr0]
      calc ∫⁻ r : ℝ, ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) r) * ENNReal.ofReal r
          = (∫⁻ r in Set.Ioi (0 : ℝ), exponentialPDF (Q.totalRate x) r * ENNReal.ofReal r) +
              ∫⁻ r in (Set.Ioi (0 : ℝ))ᶜ,
                exponentialPDF (Q.totalRate x) r * ENNReal.ofReal r :=
            (lintegral_add_compl (fun r ↦ exponentialPDF (Q.totalRate x) r * ENNReal.ofReal r)
              measurableSet_Ioi).symm
        _ = ∫⁻ r in Set.Ioi (0 : ℝ), exponentialPDF (Q.totalRate x) r * ENNReal.ofReal r := by
            rw [hzero, add_zero]
    change (∫⁻ r : ℝ, ENNReal.ofReal (exponentialPDFReal (Q.totalRate x) r) *
      ENNReal.ofReal r) = _
    rw [hsplit]
    have hcongr : ∫⁻ r in Set.Ioi (0 : ℝ),
        exponentialPDF (Q.totalRate x) r * ENNReal.ofReal r =
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r * (Q.totalRate x * Real.exp (-(Q.totalRate x * r)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [exponentialPDF_of_nonneg (le_of_lt hr), ← ENNReal.ofReal_mul (by positivity), mul_comm r]
    rw [hcongr]
    have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun u : ℝ ↦ -((u + (Q.totalRate x)⁻¹) * Real.exp (-(Q.totalRate x * u))))
          (r * (Q.totalRate x * Real.exp (-(Q.totalRate x * r)))) r := by
      intro r _
      have hd1 : HasDerivAt (fun u : ℝ ↦ u + (Q.totalRate x)⁻¹) 1 r := (hasDerivAt_id r).add_const _
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(Q.totalRate x * u)))
          (Real.exp (-(Q.totalRate x * r)) * (-Q.totalRate x)) r := by
        simpa [neg_mul] using ((hasDerivAt_id r).const_mul (-Q.totalRate x)).exp
      convert (hd1.mul hd2).neg using 1
      have hne : Q.totalRate x ≠ 0 := hpos.ne'
      field_simp [hne]; ring
    have hlim : Tendsto (fun u : ℝ ↦ -((u + (Q.totalRate x)⁻¹) * Real.exp (-(Q.totalRate x * u))))
        atTop (𝓝 0) := by
      have hpow : Tendsto (fun u : ℝ ↦ (u + (Q.totalRate x)⁻¹) * Real.exp (-(Q.totalRate x * u)))
          atTop (𝓝 0) := by
        have ht1 : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hlin : Tendsto (fun u : ℝ ↦ Q.totalRate x * u) atTop atTop :=
          Tendsto.const_mul_atTop hpos tendsto_id
        have ht2 : Tendsto (fun u : ℝ ↦ (Q.totalRate x * u) * Real.exp (-(Q.totalRate x * u)))
            atTop (𝓝 0) := ht1.comp hlin
        have ht3 : Tendsto (fun u : ℝ ↦ Real.exp (-(Q.totalRate x * u))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
        have heq : (fun u : ℝ ↦ (u + (Q.totalRate x)⁻¹) * Real.exp (-(Q.totalRate x * u))) =
            fun u ↦ (Q.totalRate x)⁻¹ * ((Q.totalRate x * u) * Real.exp (-(Q.totalRate x * u))) +
              (Q.totalRate x)⁻¹ * Real.exp (-(Q.totalRate x * u)) := by
          ext u
          have hne : Q.totalRate x ≠ 0 := hpos.ne'
          field_simp [hne]
        rw [heq]
        simpa using (ht2.const_mul (Q.totalRate x)⁻¹).add (ht3.const_mul (Q.totalRate x)⁻¹)
      simpa using hpow.neg
    have hint : IntegrableOn (fun r ↦ r * (Q.totalRate x * Real.exp (-(Q.totalRate x * r))))
        (Set.Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg
        (hderiv 0 (Set.mem_Ici.mpr le_rfl)).continuousAt.continuousWithinAt
        (fun r hr ↦ hderiv r hr.le)
        (fun r hr ↦ mul_nonneg hr.le (mul_nonneg hpos.le (Real.exp_pos _).le)) hlim
    have hval : ∫ r in Set.Ioi (0 : ℝ), r * (Q.totalRate x * Real.exp (-(Q.totalRate x * r))) =
        (Q.totalRate x)⁻¹ := by
      have hi := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
      simpa using hi
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
          mul_nonneg hr.le (mul_nonneg hpos.le (Real.exp_pos _).le)),
      hval, ENNReal.ofReal_inv_of_pos hpos]

section JumpStateMeasure

variable [MeasurableSpace S]

/-- Embedded jump-chain transition measure on `Option S` from state `y : Option S`.
At `none`, it stays at `none`. At `some x` with `Q.totalRate x = 0`, it stays at `some x`.
At `some x` with `Q.totalRate x > 0`, it jumps to `some z` (`z ≠ x`) with probability
`Q x z / Q.totalRate x`, and to the cemetery `none` with probability
`Q.cemeteryRate x / Q.totalRate x`. -/
noncomputable def jumpStateMeasure (y : Option S) : Measure (Option S) :=
  match y with
  | none => Measure.dirac none
  | some x =>
      @ite _ (Q.totalRate x = 0) (Classical.propDecidable _) (Measure.dirac (some x))
        (ENNReal.ofReal (Q.cemeteryRate x / Q.totalRate x) • Measure.dirac none +
          Measure.sum fun z : S ↦
            ENNReal.ofReal (Set.indicator {x}ᶜ (Q x) z / Q.totalRate x) • Measure.dirac (some z))

/-- Evaluation of `Q.jumpStateMeasure none`. -/
@[simp]
lemma jumpStateMeasure_none : Q.jumpStateMeasure none = Measure.dirac none := by
  unfold jumpStateMeasure; rfl

/-- Evaluation of `Q.jumpStateMeasure (some x)` when `Q.totalRate x = 0`. -/
lemma jumpStateMeasure_of_totalRate_eq_zero {x : S} (hx : Q.totalRate x = 0) :
    Q.jumpStateMeasure (some x) = Measure.dirac (some x) := by
  unfold jumpStateMeasure
  exact ite_eq_left hx

/-- Evaluation of `Q.jumpStateMeasure (some x)` when `0 < Q.totalRate x`. -/
lemma jumpStateMeasure_of_totalRate_pos {x : S} (hx : 0 < Q.totalRate x) :
    Q.jumpStateMeasure (some x) =
      ENNReal.ofReal (Q.cemeteryRate x / Q.totalRate x) • Measure.dirac none +
        Measure.sum fun z : S ↦
          ENNReal.ofReal (Set.indicator {x}ᶜ (Q x) z / Q.totalRate x) • Measure.dirac (some z) := by
  unfold jumpStateMeasure
  exact ite_eq_right hx.ne'

/-- Probability of jumping directly from `some x` to `none` (cemetery). -/
lemma jumpStateMeasure_singleton_none (x : S) [Decidable (Q.totalRate x = 0)] :
    Q.jumpStateMeasure (some x) {none} =
      if Q.totalRate x = 0 then 0 else ENNReal.ofReal (Q.cemeteryRate x / Q.totalRate x) := by
  have hnone : MeasurableSet ({none} : Set (Option S)) := Option.measurableSet_none
  split_ifs with h0
  · rw [Q.jumpStateMeasure_of_totalRate_eq_zero h0, Measure.dirac_apply' _ hnone]
    simp
  · have hpos : 0 < Q.totalRate x := lt_of_le_of_ne (Q.totalRate_nonneg x) (Ne.symm h0)
    rw [Q.jumpStateMeasure_of_totalRate_pos hpos, add_apply,
      smul_apply, Measure.dirac_apply' _ hnone, Measure.sum_apply _ hnone]
    have hsum0 : (∑' z : S, (ENNReal.ofReal (Set.indicator {x}ᶜ (Q x) z / Q.totalRate x) •
        Measure.dirac (some z)) {none}) = 0 := by
      have hterm : ∀ z : S, (ENNReal.ofReal (Set.indicator {x}ᶜ (Q x) z / Q.totalRate x) •
          Measure.dirac (some z)) {none} = 0 := fun z ↦ by
        rw [smul_apply, Measure.dirac_apply' _ hnone]; simp
      simp_rw [hterm, tsum_zero]
    rw [hsum0]
    simp

/-- Probability of jumping directly from `some x` to `some z`. -/
lemma jumpStateMeasure_singleton_some [MeasurableSingletonClass S] (x z : S)
    [Decidable (Q.totalRate x = 0)] [Decidable (x = z)] :
    Q.jumpStateMeasure (some x) {some z} =
      if Q.totalRate x = 0 then (if x = z then 1 else 0)
      else ENNReal.ofReal (Set.indicator {x}ᶜ (Q x) z / Q.totalRate x) := by
  classical
  have hsing : ∀ w : S, MeasurableSet ({some w} : Set (Option S)) := fun w ↦ by
    simpa using Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton w)
  split_ifs with h0 hxz
  · subst hxz
    rw [Q.jumpStateMeasure_of_totalRate_eq_zero h0, Measure.dirac_apply' _ (hsing x)]
    simp
  · rw [Q.jumpStateMeasure_of_totalRate_eq_zero h0, Measure.dirac_apply' _ (hsing z)]
    simp [hxz]
  · have hpos : 0 < Q.totalRate x := lt_of_le_of_ne (Q.totalRate_nonneg x) (Ne.symm h0)
    rw [Q.jumpStateMeasure_of_totalRate_pos hpos, add_apply,
      smul_apply, Measure.dirac_apply' _ (hsing z), Measure.sum_apply _ (hsing z)]
    simp only [Set.mem_singleton_iff, reduceCtorEq, Set.indicator_of_notMem, not_false_eq_true,
      smul_eq_mul, mul_zero, zero_add]
    calc ∑' w : S, (ENNReal.ofReal (Set.indicator {x}ᶜ (Q x) w / Q.totalRate x) •
            Measure.dirac (some w)) {some z}
        = ∑' w : S, if w = z then
            ENNReal.ofReal (Set.indicator {x}ᶜ (Q x) z / Q.totalRate x) else 0 := by
          refine tsum_congr fun w ↦ ?_
          by_cases hw : w = z
          · subst hw; simp [Measure.dirac_apply' _ (hsing w)]
          · simp [Measure.dirac_apply' _ (hsing z), hw]
      _ = ENNReal.ofReal (Set.indicator {x}ᶜ (Q x) z / Q.totalRate x) := tsum_ite_eq z _

/-- Probability of self-transition in the jump chain vanishes whenever `0 < Q.totalRate x`. -/
lemma jumpStateMeasure_singleton_some_self [MeasurableSingletonClass S] {x : S}
    (hx : 0 < Q.totalRate x) :
    Q.jumpStateMeasure (some x) {some x} = 0 := by
  classical
  rw [Q.jumpStateMeasure_singleton_some x x, ite_eq_right hx.ne']
  simp

/-- Every `Q.jumpStateMeasure y` is a probability measure on `Option S`. -/
instance instIsProbabilityMeasureJumpStateMeasure (y : Option S) :
    IsProbabilityMeasure (Q.jumpStateMeasure y) := by
  cases y with
  | none => rw [jumpStateMeasure_none]; infer_instance
  | some x =>
      rcases eq_or_lt_of_le (Q.totalRate_nonneg x) with h0 | hpos
      · rw [Q.jumpStateMeasure_of_totalRate_eq_zero h0.symm]; infer_instance
      · refine ⟨?_⟩
        rw [Q.jumpStateMeasure_of_totalRate_pos hpos, add_apply, smul_apply,
          Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.sum_apply _ MeasurableSet.univ]
        simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
          mul_one]
        have hsum_nn : Summable (fun z : S ↦ Set.indicator {x}ᶜ (Q x) z / Q.totalRate x) :=
          (Q.summable_offDiag x).div_const (Q.totalRate x)
        have hnn : ∀ z : S, 0 ≤ Set.indicator {x}ᶜ (Q x) z / Q.totalRate x := fun z ↦
          div_nonneg (Q.indicator_nonneg x z) hpos.le
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_nn,
          ← ENNReal.ofReal_add (div_nonneg (Q.cemeteryRate_nonneg x) hpos.le)
            (tsum_nonneg hnn),
          tsum_div_const, ← add_div, add_comm, Q.tsum_offDiag_add_cemeteryRate x,
          div_self hpos.ne', ENNReal.ofReal_one]

section Kernels

variable [Countable S] [MeasurableSingletonClass S]

/-- Markov kernel `Option S → Measure ℝ≥0∞` assigning the exponential holding-time law. -/
noncomputable def holdKernel : Kernel (Option S) ℝ≥0∞ where
  toFun := Q.holdMeasure
  measurable' := Option.measurable_iff.mpr (measurable_of_countable _)

/-- Pointwise evaluation of `Q.holdKernel`. -/
@[simp]
lemma holdKernel_apply (y : Option S) : Q.holdKernel y = Q.holdMeasure y := by
  unfold holdKernel; rfl

instance instIsMarkovKernelHoldKernel : IsMarkovKernel Q.holdKernel :=
  ⟨fun y ↦ by rw [holdKernel_apply]; infer_instance⟩

/-- Markov kernel `Option S → Measure (Option S)` for the embedded discrete-time jump chain. -/
noncomputable def jumpStateKernel : Kernel (Option S) (Option S) where
  toFun := Q.jumpStateMeasure
  measurable' := Option.measurable_iff.mpr (measurable_of_countable _)

/-- Pointwise evaluation of `Q.jumpStateKernel`. -/
@[simp]
lemma jumpStateKernel_apply (y : Option S) : Q.jumpStateKernel y = Q.jumpStateMeasure y := by
  unfold jumpStateKernel; rfl

instance instIsMarkovKernelJumpStateKernel : IsMarkovKernel Q.jumpStateKernel :=
  ⟨fun y ↦ by rw [jumpStateKernel_apply]; infer_instance⟩

/-- Joint Markov kernel on `ℝ≥0∞ × Option S` advancing `(h, y)` to a conditionally independent
holding-time/next-state pair `(H', Y')` drawn from `Q.holdKernel y` and `Q.jumpStateKernel y`. -/
noncomputable def jumpHoldKernel : Kernel (ℝ≥0∞ × Option S) (ℝ≥0∞ × Option S) :=
  (Q.holdKernel.prod Q.jumpStateKernel).comap Prod.snd measurable_snd

/-- Pointwise evaluation of `Q.jumpHoldKernel`. -/
@[simp]
lemma jumpHoldKernel_apply (p : ℝ≥0∞ × Option S) :
    Q.jumpHoldKernel p = (Q.holdMeasure p.2).prod (Q.jumpStateMeasure p.2) := by
  simp [jumpHoldKernel, Kernel.prod_apply]

instance instIsMarkovKernelJumpHoldKernel : IsMarkovKernel Q.jumpHoldKernel := by
  rw [jumpHoldKernel]; infer_instance

end Kernels

end JumpStateMeasure

end JumpHoldKernels

end QMatrix

/-! ### Concrete finite and infinite-state Q-matrix witnesses -/

section Witnesses

/-- The zero $Q$-matrix on any state space `S` (every state is absorbing). -/
noncomputable def zeroQMatrix (S : Type*) : QMatrix S where
  rate _ _ := 0
  nonneg_offDiag _ _ _ := le_rfl
  diag_nonpos _ := le_rfl
  summable_offDiag _ := by simp [summable_zero]
  subconservative _ := by simp

/-- Evaluation of `zeroQMatrix`. -/
@[simp]
lemma zeroQMatrix_apply {S : Type*} (x y : S) : zeroQMatrix S x y = 0 := by
  unfold zeroQMatrix; rfl

/-- Two-state non-conservative `QMatrix` on `Bool` with flip rates `a, b ≥ 0` and uniform killing
rate `c ≥ 0` (so `Q.cemeteryRate = c`). -/
noncomputable def twoStateKillQMatrix (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    QMatrix Bool where
  rate x y :=
    match x, y with
    | false, false => -(a + c)
    | false, true => a
    | true, false => b
    | true, true => -(b + c)
  nonneg_offDiag x y hxy := by
    cases x <;> cases y
    · exact absurd rfl hxy
    · exact ha
    · exact hb
    · exact absurd rfl hxy
  diag_nonpos x := by cases x <;> simp <;> linarith
  summable_offDiag _ :=
    summable_of_ne_finset_zero (s := Finset.univ) fun y hy ↦ (hy (Finset.mem_univ y)).elim
  subconservative x := by
    cases x <;> simp [Set.indicator_apply, Bool.false_eq_true] <;> linarith

/-- Evaluation of `twoStateKillQMatrix`. -/
@[simp]
lemma twoStateKillQMatrix_apply {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (x y : Bool) :
    twoStateKillQMatrix a b c ha hb hc x y =
      match x, y with
      | false, false => -(a + c)
      | false, true => a
      | true, false => b
      | true, true => -(b + c) := by
  unfold twoStateKillQMatrix; rfl

/-- Cemetery rate of `twoStateKillQMatrix a b c` equals `c`. -/
lemma twoStateKillQMatrix_cemeteryRate {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (x : Bool) : (twoStateKillQMatrix a b c ha hb hc).cemeteryRate x = c := by
  rw [QMatrix.cemeteryRate_eq_neg_tsum_row, tsum_fintype, Fintype.sum_bool]
  cases x <;> simp [twoStateKillQMatrix_apply]

/-- Pure-birth `QMatrix` on `ℕ` with jump rates `λ n ≥ 0` from `n` to `n + 1` (infinite countable
state space witness, explosive e.g. for `λ n = (n + 1)^2`). -/
noncomputable def pureBirthQMatrix (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) : QMatrix ℕ where
  rate x y := if y = x + 1 then r x else if y = x then -r x else 0
  nonneg_offDiag x y hxy := by
    by_cases h1 : y = x + 1
    · simp [h1, hr x]
    · simp [h1, hxy.symm]
  diag_nonpos x := by
    simp [hr x]
  summable_offDiag x := by
    refine (hasSum_ite_eq (x + 1) (r x)).summable.congr fun y ↦ ?_
    by_cases h1 : y = x + 1
    · simp [h1]
    · by_cases hy : y = x <;> simp [h1, hy]
  subconservative x := by
    have hoff :
        (fun y ↦ Set.indicator {x}ᶜ
          (fun z ↦ if z = x + 1 then r x else if z = x then -r x else 0) y) =
        fun y ↦ if y = x + 1 then r x else 0 := by
      ext y
      by_cases h1 : y = x + 1
      · simp [h1]
      · by_cases hy : y = x <;> simp [h1, hy]
    have hne : x ≠ x + 1 := by omega
    rw [hoff, tsum_ite_eq, ite_eq_right hne, ite_eq_left rfl, neg_neg]

/-- Evaluation of `pureBirthQMatrix`. -/
@[simp]
lemma pureBirthQMatrix_apply (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (x y : ℕ) :
    pureBirthQMatrix r hr x y = if y = x + 1 then r x else if y = x then -r x else 0 := by
  unfold pureBirthQMatrix; rfl

/-- `pureBirthQMatrix` is conservative (`cemeteryRate = 0` everywhere). -/
lemma pureBirthQMatrix_cemeteryRate (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (x : ℕ) :
    (pureBirthQMatrix r hr).cemeteryRate x = 0 := by
  rw [QMatrix.cemeteryRate_apply, QMatrix.totalRate_apply]
  have hoff : (fun y ↦ Set.indicator {x}ᶜ (pureBirthQMatrix r hr x) y) =
      fun y ↦ if y = x + 1 then r x else 0 := by
    ext y
    by_cases h1 : y = x + 1
    · simp [pureBirthQMatrix_apply, h1]
    · by_cases hy : y = x <;> simp [pureBirthQMatrix_apply, h1, hy]
  have hne : x ≠ x + 1 := by omega
  rw [hoff, tsum_ite_eq, pureBirthQMatrix_apply, ite_eq_right hne, ite_eq_left rfl]
  ring

end Witnesses

end ProbabilityTheory
