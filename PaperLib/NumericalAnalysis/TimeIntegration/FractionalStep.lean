/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import TauCeti.Analysis.Semigroups.Group.Basic

import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Two-Split Fractional-Step Methods, Order Conditions, and Adjoint Invariance

Compositional `s`-stage two-split fractional-step integrators `M = (α^[1], α^[2])`, adjoint
inversion on reversible propagators, Lipschitz flows, strongly continuous operator groups, and
matrix exponentials, Baker–Campbell–Hausdorff algebraic order conditions through order `p = 4`,
degree-4 Lyndon commutator defects and local error measure `LEM_3`, adjoint invariance of all
order conditions and `LEM_3`, and constant-flow consistency / single-slot separation results.
All theorems in this module are proved unconditionally under standard Lean axioms.

## Main definitions

* `NumericalAnalysis.TwoSplitMethod`: an `s`-stage two-split fractional-step method specified by
  real stage weight vectors `weights1` and `weights2` on `Fin s`.
* `NumericalAnalysis.TwoSplitMethod.adjoint`, `NumericalAnalysis.TwoSplitMethod.IsPalindromic`,
  `NumericalAnalysis.TwoSplitMethod.subintegrationCount`: time-reversed adjoint method `M*`,
  palindromic symmetry, and nonzero-weight sub-integration count `f(M)`.
* `NumericalAnalysis.TwoSplitMethod.fractionalStep`,
  `NumericalAnalysis.TwoSplitMethod.matrixExpStep`: sequential composition of two time-indexed
  propagators and its linear matrix-exponential specialization.
* `NumericalAnalysis.lieTrotterTwoSplit`, `NumericalAnalysis.strangTwoSplit`: canonical 1-stage
  Lie–Trotter and 2-stage Strang two-split methods.
* `NumericalAnalysis.TwoSplitMethod.IsSplitOrderOne`,
  `NumericalAnalysis.TwoSplitMethod.IsOrderOne`, `NumericalAnalysis.TwoSplitMethod.IsOrderTwo`,
  `NumericalAnalysis.TwoSplitMethod.IsOrderThree`, `NumericalAnalysis.TwoSplitMethod.IsOrderFour`:
  Baker–Campbell–Hausdorff algebraic order conditions up to order `p = 4`.
* `NumericalAnalysis.TwoSplitMethod.lyndonDefect41`,
  `NumericalAnalysis.TwoSplitMethod.lyndonDefect42`,
  `NumericalAnalysis.TwoSplitMethod.lyndonDefect43`, `NumericalAnalysis.TwoSplitMethod.lem3`:
  degree-4 Lyndon commutator defect functionals `λ_{4,1}, λ_{4,2}, λ_{4,3}` and third-order
  local error measure `LEM_3`.

## Main results

* `NumericalAnalysis.TwoSplitMethod.fractionalStep_adjoint_comp_eq_id`,
  `NumericalAnalysis.TwoSplitMethod.fractionalStep_flowOfLipschitz_adjoint_comp`,
  `NumericalAnalysis.TwoSplitMethod.fractionalStep_group_adjoint_comp`,
  `NumericalAnalysis.TwoSplitMethod.matrixExpStep_adjoint_comp_eq_id`: exact adjoint inversion
  for reversible propagators, Lipschitz vector-field flows, strongly continuous operator groups,
  and matrix exponentials.
* `NumericalAnalysis.TwoSplitMethod.isOrderThree_alt_iff`,
  `NumericalAnalysis.TwoSplitMethod.isOrderFour_iff_lem3_eq_zero`: alternative order-3
  equivalence under order-1 consistency and characterization of order 4 by `LEM_3 = 0`.
* `NumericalAnalysis.TwoSplitMethod.IsSplitOrderOne.adjoint`,
  `NumericalAnalysis.TwoSplitMethod.IsOrderTwo.adjoint`,
  `NumericalAnalysis.TwoSplitMethod.IsOrderThree.adjoint`,
  `NumericalAnalysis.TwoSplitMethod.IsOrderFour.adjoint`,
  `NumericalAnalysis.TwoSplitMethod.lyndonDefect41_adjoint`,
  `NumericalAnalysis.TwoSplitMethod.lyndonDefect42_adjoint`,
  `NumericalAnalysis.TwoSplitMethod.lyndonDefect43_adjoint`,
  `NumericalAnalysis.TwoSplitMethod.lem3_adjoint`: adjoint invariance of order properties up to
  order 4, Lyndon defects, and `LEM_3`.
* `NumericalAnalysis.TwoSplitMethod.isSplitOrderOne_iff_fractionalStep_real`,
  `NumericalAnalysis.TwoSplitMethod.isSplitOrderOne_mk_butcher_iff`,
  `NumericalAnalysis.TwoSplitMethod.exists_weights2_sum_one_not_isSplitOrderOne`,
  `NumericalAnalysis.TwoSplitMethod.exists_weights1_sum_one_not_isSplitOrderOne`,
  `NumericalAnalysis.lieTrotterTwoSplit_isSplitOrderOne`,
  `NumericalAnalysis.not_lieTrotterTwoSplit_isOrderTwo`,
  `NumericalAnalysis.strangTwoSplit_isOrderTwo`: constant-flow exactness characterization,
  single-slot separation from `ButcherTableau.IsOrderOne`, and canonical scheme orders.

## References

* E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, Springer-Verlag, Berlin, 2002,
  doi:10.1007/978-3-662-05018-7.
* S. Blanes and F. Casas, *A Concise Introduction to Geometric Numerical Integration*,
  Chapman & Hall/CRC, 2016, doi:10.1201/b21563.
* W. Hundsdorfer and J. G. Verwer, *Numerical Solution of Time-Dependent
  Advection-Diffusion-Reaction Equations*, Springer-Verlag, Berlin, 2003,
  doi:10.1007/978-3-662-09017-6.
* G. Strang, *On the Construction and Comparison of Difference Schemes*, SIAM Journal on
  Numerical Analysis **5** (1968), 506–517, doi:10.1137/0705041.
* H. Yoshida, *Construction of higher order symplectic integrators*, Physics Letters A **150**
  (1990), 262–268, doi:10.1016/0375-9601(90)90092-3.
* Siqi Wei, Victoria Guenter, Raymond J. Spiteri, *Improving the stability and efficiency of
  high-order operator-splitting methods*, arXiv:2501.02310 (2025) (source licensed under CC BY
  4.0).

## Tags

operator splitting, fractional-step method, Lie–Trotter splitting, Strang splitting,
Baker–Campbell–Hausdorff order conditions, adjoint method, Lyndon defect
-/

public section

open scoped Matrix

namespace NumericalAnalysis

/-! ### Two-Split Fractional-Step Methods, Adjoints, and Propagator Composition -/

/-- An `s`-stage two-split compositional fractional-step method specified by stage weights
`weights1` and `weights2` on `Fin s`. -/
@[ext]
structure TwoSplitMethod (s : ℕ) where
  /-- Stage time-step fractions `α_k^{[1]}` for the first operator slot. -/
  weights1 : Fin s → ℝ
  /-- Stage time-step fractions `α_k^{[2]}` for the second operator slot. -/
  weights2 : Fin s → ℝ

namespace TwoSplitMethod

section BasicDefs

variable {s : ℕ}

/-- The adjoint method `M*` obtained by reversing stage order (`Fin.rev`) and swapping the two
operator slots. -/
@[expose] def adjoint (M : TwoSplitMethod s) : TwoSplitMethod s where
  weights1 := fun k ↦ M.weights2 k.rev
  weights2 := fun k ↦ M.weights1 k.rev

/-- Definitional unfolding of `TwoSplitMethod.adjoint`. -/
lemma adjoint_def (M : TwoSplitMethod s) :
    M.adjoint = ⟨fun k ↦ M.weights2 k.rev, fun k ↦ M.weights1 k.rev⟩ := rfl

/-- First-slot evaluation formula for `TwoSplitMethod.adjoint`. -/
@[simp, grind =] lemma adjoint_weights1 (M : TwoSplitMethod s) (k : Fin s) :
    M.adjoint.weights1 k = M.weights2 k.rev := rfl

/-- Second-slot evaluation formula for `TwoSplitMethod.adjoint`. -/
@[simp, grind =] lemma adjoint_weights2 (M : TwoSplitMethod s) (k : Fin s) :
    M.adjoint.weights2 k = M.weights1 k.rev := rfl

/-- Taking the adjoint twice recovers the original two-split method. -/
@[simp, grind =] theorem adjoint_adjoint (M : TwoSplitMethod s) : M.adjoint.adjoint = M := by
  ext k <;> simp

/-- A two-split method is palindromic if it equals its own adjoint (`M.adjoint = M`). -/
@[expose] def IsPalindromic (M : TwoSplitMethod s) : Prop := M.adjoint = M

/-- Definitional equality unfolding `IsPalindromic`. -/
lemma isPalindromic_def (M : TwoSplitMethod s) : M.IsPalindromic = (M.adjoint = M) := rfl

/-- Characterization of `IsPalindromic` via `M.adjoint = M`. -/
@[simp, grind =] lemma isPalindromic_iff {M : TwoSplitMethod s} :
    M.IsPalindromic ↔ M.adjoint = M := Iff.rfl

/-- Componentwise characterization of a palindromic two-split method. -/
theorem isPalindromic_iff_forall {M : TwoSplitMethod s} :
    M.IsPalindromic ↔ ∀ k : Fin s, M.weights2 k.rev = M.weights1 k := by
  constructor
  · intro h k
    have hk := congrArg (fun N : TwoSplitMethod s ↦ N.weights1 k) h
    simpa using hk
  · intro h
    ext k
    · exact h k
    · simpa using (h k.rev).symm

/-- Sub-integration count `f(M)` counting nonzero weights across both operator slots. -/
@[expose] noncomputable def subintegrationCount (M : TwoSplitMethod s) : ℕ :=
  (Finset.univ.filter fun k : Fin s ↦ M.weights1 k ≠ 0).card +
    (Finset.univ.filter fun k : Fin s ↦ M.weights2 k ≠ 0).card

/-- Definitional unfolding of `subintegrationCount`. -/
lemma subintegrationCount_def (M : TwoSplitMethod s) :
    M.subintegrationCount =
      (Finset.univ.filter fun k : Fin s ↦ M.weights1 k ≠ 0).card +
        (Finset.univ.filter fun k : Fin s ↦ M.weights2 k ≠ 0).card := rfl

private lemma card_filter_rev {s : ℕ} (f : Fin s → ℝ) :
    (Finset.univ.filter fun k : Fin s ↦ f k.rev ≠ 0).card =
      (Finset.univ.filter fun k : Fin s ↦ f k ≠ 0).card :=
  Finset.card_bij (fun k _ ↦ k.rev)
    (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ Fin.rev_inj.mp h)
    fun b hb ↦ ⟨b.rev, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hb).2⟩, Fin.rev_rev b⟩

/-- Taking the adjoint preserves the sub-integration count. -/
@[simp, grind =] theorem subintegrationCount_adjoint (M : TwoSplitMethod s) :
    M.adjoint.subintegrationCount = M.subintegrationCount := by
  rw [subintegrationCount_def, subintegrationCount_def, add_comm]
  exact congrArg₂ (· + ·) (card_filter_rev M.weights1) (card_filter_rev M.weights2)

/-- Trivial upper bound `M.subintegrationCount ≤ 2 * s`. -/
theorem subintegrationCount_le (M : TwoSplitMethod s) : M.subintegrationCount ≤ 2 * s := by
  have h1 : (Finset.univ.filter fun k : Fin s ↦ M.weights1 k ≠ 0).card ≤ s :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin s)
  have h2 : (Finset.univ.filter fun k : Fin s ↦ M.weights2 k ≠ 0).card ≤ s :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin s)
  rw [subintegrationCount_def]
  omega

end BasicDefs

section Propagators

variable {s : ℕ}

/-- Sequential fractional-step composition of propagators `φ₁, φ₂ : ℝ → E → E` over step `dt`
along stages `0, 1, ..., s - 1`. -/
@[expose] def fractionalStep {E : Type*} (M : TwoSplitMethod s) (φ₁ φ₂ : ℝ → E → E) (dt : ℝ)
    (x : E) : E :=
  (List.finRange s).foldl (fun y k ↦ φ₂ (M.weights2 k * dt) (φ₁ (M.weights1 k * dt) y)) x

/-- Definitional unfolding of `fractionalStep`. -/
lemma fractionalStep_def {E : Type*} (M : TwoSplitMethod s) (φ₁ φ₂ : ℝ → E → E) (dt : ℝ) :
    M.fractionalStep φ₁ φ₂ dt =
      fun x ↦ (List.finRange s).foldl
        (fun y k ↦ φ₂ (M.weights2 k * dt) (φ₁ (M.weights1 k * dt) y)) x := rfl

private lemma foldl_adjoint_comp_eq_id {α E : Type*} (l : List α)
    (g₁ g₂ : α → E → E) (h₁ h₂ : α → E → E)
    (hrev₁ : ∀ a x, h₁ a (g₁ a x) = x) (hrev₂ : ∀ a x, h₂ a (g₂ a x) = x) (x : E) :
    l.reverse.foldl (fun y a ↦ h₁ a (h₂ a y)) (l.foldl (fun y a ↦ g₂ a (g₁ a y)) x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
    rw [ih (g₂ a (g₁ a x)), hrev₂, hrev₁]

/-- **Adjoint Inversion for General Reversible Propagators**: if `φ₁ (-t) (φ₁ t x) = x` and
`φ₂ (-t) (φ₂ t x) = x` for all `t, x`, then `M.adjoint.fractionalStep φ₂ φ₁ (-dt)` is the exact
left inverse of `M.fractionalStep φ₁ φ₂ dt`. -/
theorem fractionalStep_adjoint_comp_eq_id {E : Type*} (M : TwoSplitMethod s)
    {φ₁ φ₂ : ℝ → E → E} (hrev₁ : ∀ t x, φ₁ (-t) (φ₁ t x) = x)
    (hrev₂ : ∀ t x, φ₂ (-t) (φ₂ t x) = x) (dt : ℝ) (x : E) :
    M.adjoint.fractionalStep φ₂ φ₁ (-dt) (M.fractionalStep φ₁ φ₂ dt x) = x := by
  have hrev_fin : (List.finRange s).reverse = (List.finRange s).map Fin.rev := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange,
        List.getElem_map, Fin.rev]
      ext
      simp
      omega
  rw [fractionalStep_def]
  dsimp only
  have hfold : (List.finRange s).foldl
        (fun y k ↦ φ₁ (M.adjoint.weights2 k * (-dt)) (φ₂ (M.adjoint.weights1 k * (-dt)) y))
        (M.fractionalStep φ₁ φ₂ dt x) =
      (List.finRange s).reverse.foldl
        (fun y k ↦ φ₁ (-(M.weights1 k * dt)) (φ₂ (-(M.weights2 k * dt)) y))
        ((List.finRange s).foldl
          (fun y k ↦ φ₂ (M.weights2 k * dt) (φ₁ (M.weights1 k * dt) y)) x) := by
    rw [hrev_fin, List.foldl_map, fractionalStep_def]
    congr 1
    ext y k
    simp [mul_neg]
  rw [hfold]
  exact foldl_adjoint_comp_eq_id (List.finRange s)
    (fun k y ↦ φ₁ (M.weights1 k * dt) y) (fun k y ↦ φ₂ (M.weights2 k * dt) y)
    (fun k y ↦ φ₁ (-(M.weights1 k * dt)) y) (fun k y ↦ φ₂ (-(M.weights2 k * dt)) y)
    (fun k y ↦ hrev₁ _ y) (fun k y ↦ hrev₂ _ y) x

/-- Adjoint inversion specialized to `TauCeti.flowOfLipschitz` flows of globally Lipschitz vector
fields on a Banach space `E`. -/
theorem fractionalStep_flowOfLipschitz_adjoint_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (M : TwoSplitMethod s) {f₁ f₂ : E → E} {K₁ K₂ : NNReal}
    (hf₁ : LipschitzWith K₁ f₁) (hf₂ : LipschitzWith K₂ f₂) (dt : ℝ) (x : E) :
    M.adjoint.fractionalStep (TauCeti.flowOfLipschitz f₂ hf₂) (TauCeti.flowOfLipschitz f₁ hf₁)
      (-dt) (M.fractionalStep (TauCeti.flowOfLipschitz f₁ hf₁) (TauCeti.flowOfLipschitz f₂ hf₂)
        dt x) = x :=
  M.fractionalStep_adjoint_comp_eq_id
    (fun t y ↦ by rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply])
    (fun t y ↦ by rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]) dt x

/-- Adjoint inversion specialized to `StronglyContinuousGroup` operator propagators. -/
theorem fractionalStep_group_adjoint_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : TwoSplitMethod s)
    (G₁ G₂ : TauCeti.Semigroups.StronglyContinuousGroup E) (dt : ℝ) (x : E) :
    M.adjoint.fractionalStep (fun t y ↦ G₂ t y) (fun t y ↦ G₁ t y) (-dt)
      (M.fractionalStep (fun t y ↦ G₁ t y) (fun t y ↦ G₂ t y) dt x) = x :=
  M.fractionalStep_adjoint_comp_eq_id
    (fun t y ↦ by rw [← G₁.map_add_apply, neg_add_cancel, G₁.map_zero_apply])
    (fun t y ↦ by rw [← G₂.map_add_apply, neg_add_cancel, G₂.map_zero_apply]) dt x

/-- Linear matrix-exponential splitting propagator
`∏_{k=s-1}^{0} exp(α_k^{[2]} dt B) exp(α_k^{[1]} dt A)`. -/
@[expose] noncomputable def matrixExpStep {n : Type*} [Fintype n] [DecidableEq n]
    (M : TwoSplitMethod s) (A B : Matrix n n ℝ) (dt : ℝ) : Matrix n n ℝ :=
  (List.finRange s).foldl
    (fun acc k ↦ NormedSpace.exp ((M.weights2 k * dt) • B) *
      NormedSpace.exp ((M.weights1 k * dt) • A) * acc) 1

/-- Definitional unfolding of `matrixExpStep`. -/
lemma matrixExpStep_def {n : Type*} [Fintype n] [DecidableEq n]
    (M : TwoSplitMethod s) (A B : Matrix n n ℝ) (dt : ℝ) :
    M.matrixExpStep A B dt = (List.finRange s).foldl
      (fun acc k ↦ NormedSpace.exp ((M.weights2 k * dt) • B) *
        NormedSpace.exp ((M.weights1 k * dt) • A) * acc) 1 := rfl

/-- Action of `matrixExpStep M A B dt` by `mulVec` agrees with `fractionalStep` of the linear
matrix exponential flows. -/
theorem matrixExpStep_mulVec_eq_fractionalStep {n : Type*} [Fintype n] [DecidableEq n]
    (M : TwoSplitMethod s) (A B : Matrix n n ℝ) (dt : ℝ) (x : n → ℝ) :
    (M.matrixExpStep A B dt) *ᵥ x =
      M.fractionalStep (fun t y ↦ NormedSpace.exp (t • A) *ᵥ y)
        (fun t y ↦ NormedSpace.exp (t • B) *ᵥ y) dt x := by
  rw [matrixExpStep_def, fractionalStep_def]
  suffices h : ∀ (l : List (Fin s)) (C : Matrix n n ℝ),
      (l.foldl (fun acc k ↦ NormedSpace.exp ((M.weights2 k * dt) • B) *
        NormedSpace.exp ((M.weights1 k * dt) • A) * acc) C) *ᵥ x =
      l.foldl (fun y k ↦ NormedSpace.exp ((M.weights2 k * dt) • B) *ᵥ
        (NormedSpace.exp ((M.weights1 k * dt) • A) *ᵥ y)) (C *ᵥ x) by
    simpa [Matrix.one_mulVec] using h (List.finRange s) 1
  intro l C
  induction l generalizing C with
  | nil => rfl
  | cons k t ih =>
    simp only [List.foldl_cons]
    rw [ih, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Exact adjoint inversion identity for matrix exponential splitting propagators:
`M.adjoint.matrixExpStep B A (-dt) * M.matrixExpStep A B dt = 1`. -/
theorem matrixExpStep_adjoint_comp_eq_id {n : Type*} [Fintype n] [DecidableEq n]
    (M : TwoSplitMethod s) (A B : Matrix n n ℝ) (dt : ℝ) :
    M.adjoint.matrixExpStep B A (-dt) * M.matrixExpStep A B dt = 1 := by
  ext i j
  have hv := M.fractionalStep_adjoint_comp_eq_id
    (φ₁ := fun t y ↦ NormedSpace.exp (t • A) *ᵥ y)
    (φ₂ := fun t y ↦ NormedSpace.exp (t • B) *ᵥ y)
    (fun t y ↦ by rw [Matrix.mulVec_mulVec, neg_smul, Matrix.exp_neg_mul_exp, Matrix.one_mulVec])
    (fun t y ↦ by rw [Matrix.mulVec_mulVec, neg_smul, Matrix.exp_neg_mul_exp, Matrix.one_mulVec])
    dt (Pi.single j 1)
  rw [← matrixExpStep_mulVec_eq_fractionalStep, ← matrixExpStep_mulVec_eq_fractionalStep,
    Matrix.mulVec_mulVec] at hv
  have hvi := congrFun hv i
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using hvi

end Propagators

end TwoSplitMethod

section CanonicalTwoSplits

/-- The 1-stage first-order Lie–Trotter two-split method (`α^[1] = (1)`, `α^[2] = (1)`). -/
@[expose] def lieTrotterTwoSplit : TwoSplitMethod 1 where
  weights1 := fun _ ↦ 1
  weights2 := fun _ ↦ 1

/-- Definitional unfolding of `lieTrotterTwoSplit`. -/
lemma lieTrotterTwoSplit_def : lieTrotterTwoSplit = ⟨fun _ ↦ 1, fun _ ↦ 1⟩ := rfl

/-- First-slot weight formula for `lieTrotterTwoSplit`. -/
@[simp, grind =] lemma lieTrotterTwoSplit_weights1 (k : Fin 1) :
    lieTrotterTwoSplit.weights1 k = 1 := rfl

/-- Second-slot weight formula for `lieTrotterTwoSplit`. -/
@[simp, grind =] lemma lieTrotterTwoSplit_weights2 (k : Fin 1) :
    lieTrotterTwoSplit.weights2 k = 1 := rfl

/-- Lie–Trotter is palindromic as a 2-split method (`M* = M`). -/
theorem lieTrotterTwoSplit_isPalindromic : lieTrotterTwoSplit.IsPalindromic := by
  ext <;> simp

/-- Lie–Trotter requires 2 sub-integrations. -/
theorem lieTrotterTwoSplit_subintegrationCount : lieTrotterTwoSplit.subintegrationCount = 2 := by
  simp [TwoSplitMethod.subintegrationCount_def]

/-- The 2-stage second-order Strang two-split method (`α^[1] = (1/2, 1/2)`, `α^[2] = (1, 0)`). -/
@[expose] noncomputable def strangTwoSplit : TwoSplitMethod 2 where
  weights1 := fun _ ↦ 1 / 2
  weights2 := fun k ↦ match k.val with | 0 => 1 | _ => 0

/-- Definitional unfolding of `strangTwoSplit`. -/
lemma strangTwoSplit_def :
    strangTwoSplit = ⟨fun _ ↦ 1 / 2, fun k ↦ match k.val with | 0 => 1 | _ => 0⟩ := rfl

/-- First-slot weight formula for `strangTwoSplit`. -/
@[simp, grind =] lemma strangTwoSplit_weights1 (k : Fin 2) :
    strangTwoSplit.weights1 k = 1 / 2 := rfl

/-- Second-slot entry `α_0^[2] = 1` for `strangTwoSplit`. -/
@[simp, grind =] lemma strangTwoSplit_weights2_zero : strangTwoSplit.weights2 0 = 1 := rfl

/-- Second-slot entry `α_1^[2] = 0` for `strangTwoSplit`. -/
@[simp, grind =] lemma strangTwoSplit_weights2_one : strangTwoSplit.weights2 1 = 0 := rfl

/-- Strang splitting requires 3 sub-integrations. -/
theorem strangTwoSplit_subintegrationCount : strangTwoSplit.subintegrationCount = 3 := by
  rw [TwoSplitMethod.subintegrationCount_def]
  have h1 : (Finset.univ.filter fun k : Fin 2 ↦ strangTwoSplit.weights1 k ≠ 0).card = 2 := by
    have heq :
        (Finset.univ.filter fun k : Fin 2 ↦ strangTwoSplit.weights1 k ≠ 0) = Finset.univ := by
      ext k; fin_cases k <;> norm_num
    rw [heq, Finset.card_fin]
  have h2 : (Finset.univ.filter fun k : Fin 2 ↦ strangTwoSplit.weights2 k ≠ 0).card = 1 := by
    have heq : (Finset.univ.filter fun k : Fin 2 ↦ strangTwoSplit.weights2 k ≠ 0) = {0} := by
      ext k; fin_cases k <;> simp
    rw [heq, Finset.card_singleton]
  omega

/-- The 2-stage representation `strangTwoSplit` is not palindromic under `TwoSplitMethod.adjoint`
(since `α^[2]_0 = 1 ≠ 1/2 = α^[1]_1`). -/
theorem not_strangTwoSplit_isPalindromic : ¬ strangTwoSplit.IsPalindromic := by
  intro h
  have h0 := congrArg (fun M : TwoSplitMethod 2 ↦ M.weights1 0) h
  norm_num [TwoSplitMethod.adjoint_weights1] at h0

end CanonicalTwoSplits

/-! ### Order Conditions up to Order Four, Lyndon Defects, and Adjoint Invariance -/

namespace TwoSplitMethod

section OrderConditions

variable {s : ℕ}

/-- First-order consistency of a two-split method: both weight vectors sum to `1`. -/
@[expose] def IsSplitOrderOne (M : TwoSplitMethod s) : Prop :=
  (∑ k : Fin s, M.weights1 k) = 1 ∧ (∑ k : Fin s, M.weights2 k) = 1

/-- Definitional equality unfolding `IsSplitOrderOne`. -/
lemma isSplitOrderOne_def (M : TwoSplitMethod s) :
    M.IsSplitOrderOne = ((∑ k : Fin s, M.weights1 k) = 1 ∧ (∑ k : Fin s, M.weights2 k) = 1) :=
  rfl

/-- Characterization of `IsSplitOrderOne` via unit weight sums in both slots. -/
@[simp, grind =] lemma isSplitOrderOne_iff {M : TwoSplitMethod s} :
    M.IsSplitOrderOne ↔ (∑ k : Fin s, M.weights1 k) = 1 ∧ (∑ k : Fin s, M.weights2 k) = 1 :=
  Iff.rfl

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Transparent compatibility alias for `TwoSplitMethod.IsSplitOrderOne`. Distinct from
`NystromTableau.IsOrderOne` (velocity weight sum `= 1`) and `ButcherTableau.IsOrderOne`
(single-tableau quadrature weight sum `= 1`), since two-split consistency requires unit sums in
both operator slots (`TwoSplitMethod.isSplitOrderOne_iff_fractionalStep_real`). -/
abbrev IsOrderOne (M : TwoSplitMethod s) : Prop :=
  M.IsSplitOrderOne

/-- Definitional equality unfolding `IsOrderOne`. -/
lemma isOrderOne_def (M : TwoSplitMethod s) :
    M.IsOrderOne = ((∑ k : Fin s, M.weights1 k) = 1 ∧ (∑ k : Fin s, M.weights2 k) = 1) := rfl

/-- Compatibility characterization of `IsOrderOne` via unit weight sums in both slots. -/
lemma isOrderOne_iff {M : TwoSplitMethod s} :
    M.IsOrderOne ↔ (∑ k : Fin s, M.weights1 k) = 1 ∧ (∑ k : Fin s, M.weights2 k) = 1 :=
  Iff.rfl

/-- Second-order conditions for a two-split method: `IsSplitOrderOne` together with
`∑_i α_i^{[2]} ∑_{k ≤ i} α_k^{[1]} = 1/2`. -/
@[expose] def IsOrderTwo (M : TwoSplitMethod s) : Prop :=
  M.IsOrderOne ∧
    (∑ i : Fin s, M.weights2 i * ∑ k ∈ Finset.univ.filter (· ≤ i), M.weights1 k) = 1 / 2

/-- Definitional equality unfolding `IsOrderTwo`. -/
lemma isOrderTwo_def (M : TwoSplitMethod s) :
    M.IsOrderTwo = (M.IsOrderOne ∧
      (∑ i : Fin s, M.weights2 i * ∑ k ∈ Finset.univ.filter (· ≤ i), M.weights1 k) = 1 / 2) :=
  rfl

/-- Characterization of `IsOrderTwo`. -/
@[simp, grind =] lemma isOrderTwo_iff {M : TwoSplitMethod s} :
    M.IsOrderTwo ↔ M.IsOrderOne ∧
      (∑ i : Fin s, M.weights2 i * ∑ k ∈ Finset.univ.filter (· ≤ i), M.weights1 k) = 1 / 2 :=
  Iff.rfl

/-- Order-2 implies order-1. -/
theorem IsOrderTwo.isSplitOrderOne {M : TwoSplitMethod s} (h : M.IsOrderTwo) :
    M.IsSplitOrderOne := h.1

/-- Compatibility alias for `IsOrderTwo.isSplitOrderOne`. -/
theorem IsOrderTwo.isOrderOne {M : TwoSplitMethod s} (h : M.IsOrderTwo) : M.IsOrderOne := h.1

/-- Third-order conditions for a two-split method: `IsOrderTwo` together with the two degree-3
commutator conditions `∑_i α_i^{[2]} (∑_{k > i} α_k^{[1]})^2 = 1/3` and
`∑_i α_i^{[1]} (∑_{k ≥ i} α_k^{[2]})^2 = 1/3`. -/
@[expose] def IsOrderThree (M : TwoSplitMethod s) : Prop :=
  M.IsOrderTwo ∧
    (∑ i : Fin s, M.weights2 i * (∑ k ∈ Finset.univ.filter (i < ·), M.weights1 k) ^ 2) = 1 / 3 ∧
    (∑ i : Fin s, M.weights1 i * (∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) ^ 2) = 1 / 3

/-- Definitional equality unfolding `IsOrderThree`. -/
lemma isOrderThree_def (M : TwoSplitMethod s) :
    M.IsOrderThree = (M.IsOrderTwo ∧
      (∑ i : Fin s, M.weights2 i * (∑ k ∈ Finset.univ.filter (i < ·), M.weights1 k) ^ 2) = 1 / 3 ∧
      (∑ i : Fin s, M.weights1 i * (∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) ^ 2) =
        1 / 3) := rfl

/-- Characterization of `IsOrderThree`. -/
@[simp, grind =] lemma isOrderThree_iff {M : TwoSplitMethod s} :
    M.IsOrderThree ↔ M.IsOrderTwo ∧
      (∑ i : Fin s, M.weights2 i * (∑ k ∈ Finset.univ.filter (i < ·), M.weights1 k) ^ 2) = 1 / 3 ∧
      (∑ i : Fin s, M.weights1 i * (∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) ^ 2) =
        1 / 3 := Iff.rfl

/-- Order-3 implies order-2. -/
theorem IsOrderThree.isOrderTwo {M : TwoSplitMethod s} (h : M.IsOrderThree) : M.IsOrderTwo := h.1

/-- Order-3 implies order-1. -/
theorem IsOrderThree.isSplitOrderOne {M : TwoSplitMethod s} (h : M.IsOrderThree) :
    M.IsSplitOrderOne := h.1.1

/-- Compatibility alias for `IsOrderThree.isSplitOrderOne`. -/
theorem IsOrderThree.isOrderOne {M : TwoSplitMethod s} (h : M.IsOrderThree) : M.IsOrderOne := h.1.1

/-- First degree-4 Lyndon commutator defect functional `λ_{4,1}(M)`. -/
@[expose] def lyndonDefect41 (M : TwoSplitMethod s) : ℝ :=
  4 * (∑ i : Fin s, M.weights2 i * (∑ k ∈ Finset.univ.filter (i < ·), M.weights1 k) ^ 3) - 1

/-- Definitional unfolding of `lyndonDefect41`. -/
lemma lyndonDefect41_def (M : TwoSplitMethod s) :
    M.lyndonDefect41 =
      4 * (∑ i : Fin s, M.weights2 i * (∑ k ∈ Finset.univ.filter (i < ·), M.weights1 k) ^ 3) - 1 :=
  rfl

/-- Second degree-4 Lyndon commutator defect functional `λ_{4,2}(M)`. -/
@[expose] def lyndonDefect42 (M : TwoSplitMethod s) : ℝ :=
  6 * ((∑ i : Fin s, M.weights2 i ^ 2 *
          (∑ k ∈ Finset.univ.filter (i < ·), M.weights1 k) ^ 2) +
        2 * ∑ i : Fin s, M.weights2 i * ∑ k ∈ Finset.univ.filter (i < ·),
          M.weights2 k * (∑ l ∈ Finset.univ.filter (k < ·), M.weights1 l) ^ 2) - 1

/-- Definitional unfolding of `lyndonDefect42`. -/
lemma lyndonDefect42_def (M : TwoSplitMethod s) :
    M.lyndonDefect42 =
      6 * ((∑ i : Fin s, M.weights2 i ^ 2 *
              (∑ k ∈ Finset.univ.filter (i < ·), M.weights1 k) ^ 2) +
            2 * ∑ i : Fin s, M.weights2 i * ∑ k ∈ Finset.univ.filter (i < ·),
              M.weights2 k * (∑ l ∈ Finset.univ.filter (k < ·), M.weights1 l) ^ 2) - 1 := rfl

/-- Third degree-4 Lyndon commutator defect functional `λ_{4,3}(M)`. -/
@[expose] def lyndonDefect43 (M : TwoSplitMethod s) : ℝ :=
  4 * (∑ i : Fin s, M.weights1 i * (∑ k ∈ Finset.univ.filter (· < i), M.weights2 k) ^ 3) - 1

/-- Definitional unfolding of `lyndonDefect43`. -/
lemma lyndonDefect43_def (M : TwoSplitMethod s) :
    M.lyndonDefect43 =
      4 * (∑ i : Fin s, M.weights1 i * (∑ k ∈ Finset.univ.filter (· < i), M.weights2 k) ^ 3) - 1 :=
  rfl

/-- Fourth-order conditions for a two-split method: `IsOrderThree` and vanishing of the three
degree-4 Lyndon defect functionals `λ_{4,1}, λ_{4,2}, λ_{4,3}`. -/
@[expose] def IsOrderFour (M : TwoSplitMethod s) : Prop :=
  M.IsOrderThree ∧ M.lyndonDefect41 = 0 ∧ M.lyndonDefect42 = 0 ∧ M.lyndonDefect43 = 0

/-- Definitional equality unfolding `IsOrderFour`. -/
lemma isOrderFour_def (M : TwoSplitMethod s) :
    M.IsOrderFour =
      (M.IsOrderThree ∧ M.lyndonDefect41 = 0 ∧ M.lyndonDefect42 = 0 ∧ M.lyndonDefect43 = 0) :=
  rfl

/-- Characterization of `IsOrderFour`. -/
@[simp, grind =] lemma isOrderFour_iff {M : TwoSplitMethod s} :
    M.IsOrderFour ↔
      M.IsOrderThree ∧ M.lyndonDefect41 = 0 ∧ M.lyndonDefect42 = 0 ∧ M.lyndonDefect43 = 0 :=
  Iff.rfl

/-- Order-4 implies order-3. -/
theorem IsOrderFour.isOrderThree {M : TwoSplitMethod s} (h : M.IsOrderFour) : M.IsOrderThree :=
  h.1

/-- Third-order Lyndon local error measure `LEM_3(M) = √(λ_{4,1}^2 + λ_{4,2}^2 + λ_{4,3}^2)`. -/
@[expose] noncomputable def lem3 (M : TwoSplitMethod s) : ℝ :=
  Real.sqrt (M.lyndonDefect41 ^ 2 + M.lyndonDefect42 ^ 2 + M.lyndonDefect43 ^ 2)

/-- Definitional unfolding of `lem3`. -/
lemma lem3_def (M : TwoSplitMethod s) :
    M.lem3 = Real.sqrt (M.lyndonDefect41 ^ 2 + M.lyndonDefect42 ^ 2 + M.lyndonDefect43 ^ 2) := rfl

/-- Nonnegativity of `lem3`. -/
theorem lem3_nonneg (M : TwoSplitMethod s) : 0 ≤ M.lem3 := Real.sqrt_nonneg _

/-- Exact squared form `M.lem3 ^ 2 = λ_{4,1}^2 + λ_{4,2}^2 + λ_{4,3}^2`. -/
theorem lem3_sq (M : TwoSplitMethod s) :
    M.lem3 ^ 2 = M.lyndonDefect41 ^ 2 + M.lyndonDefect42 ^ 2 + M.lyndonDefect43 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- For a third-order method, `M.lem3 = 0` if and only if `M.IsOrderFour`. -/
theorem isOrderFour_iff_lem3_eq_zero {M : TwoSplitMethod s} (h3 : M.IsOrderThree) :
    M.IsOrderFour ↔ M.lem3 = 0 := by
  rw [isOrderFour_iff, lem3_def, Real.sqrt_eq_zero (by positivity)]
  constructor
  · rintro ⟨_, h1, h2, h3'⟩; simp [h1, h2, h3']
  · intro hsum
    have h1 : M.lyndonDefect41 ^ 2 = 0 := by
      nlinarith [sq_nonneg M.lyndonDefect42, sq_nonneg M.lyndonDefect43]
    have h2 : M.lyndonDefect42 ^ 2 = 0 := by
      nlinarith [sq_nonneg M.lyndonDefect41, sq_nonneg M.lyndonDefect43]
    have h3' : M.lyndonDefect43 ^ 2 = 0 := by
      nlinarith [sq_nonneg M.lyndonDefect41, sq_nonneg M.lyndonDefect42]
    exact ⟨h3, sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2, sq_eq_zero_iff.mp h3'⟩

/-! #### Summation-by-Parts Identities, Alternative Order-3 Equivalence, and Adjoint Invariance -/

private lemma sum_filter_le_add_lt {s : ℕ} (f : Fin s → ℝ) (i : Fin s) :
    (∑ k ∈ Finset.univ.filter (· ≤ i), f k) + (∑ k ∈ Finset.univ.filter (i < ·), f k) =
      ∑ k : Fin s, f k := by
  rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun k _ hk1 hk2 ↦ not_lt_of_ge hk1 hk2)]
  congr 1
  ext k
  simp [le_or_gt]

private lemma sum_filter_lt_add_ge {s : ℕ} (f : Fin s → ℝ) (i : Fin s) :
    (∑ k ∈ Finset.univ.filter (· < i), f k) + (∑ k ∈ Finset.univ.filter (i ≤ ·), f k) =
      ∑ k : Fin s, f k := by
  rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun k _ hk1 hk2 ↦ not_le_of_gt hk1 hk2)]
  congr 1
  ext k
  simp [lt_or_ge]

private lemma sum_filter_rev {s : ℕ} (p : Fin s → Prop) [DecidablePred p]
    (q : Fin s → Prop) [DecidablePred q] (hq : ∀ j : Fin s, q j.rev ↔ p j) (f : Fin s → ℝ) :
    (∑ k ∈ Finset.univ.filter q, f k.rev) = ∑ k ∈ Finset.univ.filter p, f k :=
  Finset.sum_bij (fun k _ ↦ k.rev) (fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (hq k.rev).mp (by simpa using hk))
    (fun _ _ _ _ h ↦ Fin.rev_inj.mp h)
    (fun k hk ↦ ⟨k.rev, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact (hq k).mpr hk, Fin.rev_rev k⟩)
    (fun _ _ ↦ rfl)

private lemma sum_mul_filter_lt_eq_sum_mul_filter_le {s : ℕ} (a b : Fin s → ℝ) :
    (∑ i : Fin s, a i * ∑ k ∈ Finset.univ.filter (· < i), b k) +
      (∑ i : Fin s, b i * ∑ k ∈ Finset.univ.filter (· ≤ i), a k) =
      (∑ i : Fin s, a i) * (∑ j : Fin s, b j) := by
  have hswap : (∑ i : Fin s, a i * ∑ k ∈ Finset.univ.filter (· < i), b k) =
      ∑ k : Fin s, b k * ∑ i ∈ Finset.univ.filter (k < ·), a i := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hswap, ← Finset.sum_add_distrib]
  have hrow : ∀ k : Fin s,
      b k * (∑ i ∈ Finset.univ.filter (k < ·), a i) +
        b k * (∑ i ∈ Finset.univ.filter (· ≤ k), a i) =
      b k * ∑ i : Fin s, a i := fun k ↦ by
    rw [← mul_add, add_comm (∑ i ∈ Finset.univ.filter (k < ·), a i), sum_filter_le_add_lt]
  simp_rw [hrow, ← Finset.sum_mul, mul_comm]

/-- Exact summation-by-parts identity relating the two prefix/suffix order-2 expressions. -/
theorem sum_weights1_prefix2_add_weights2_prefix1 (M : TwoSplitMethod s) :
    (∑ i : Fin s, M.weights1 i * ∑ k ∈ Finset.univ.filter (· < i), M.weights2 k) +
      (∑ i : Fin s, M.weights2 i * ∑ k ∈ Finset.univ.filter (· ≤ i), M.weights1 k) =
      (∑ i : Fin s, M.weights1 i) * (∑ j : Fin s, M.weights2 j) :=
  sum_mul_filter_lt_eq_sum_mul_filter_le M.weights1 M.weights2

/-- Under `M.IsOrderOne`, the alternative third-order form
`∑ i, α_i^{[1]} (∑_{k < i} α_k^{[2]})^2 = 1/3` holds together with the second order-3 condition if
and only if `M.IsOrderTwo` and the second order-3 condition hold. -/
theorem isOrderThree_alt_iff {M : TwoSplitMethod s} (h1 : M.IsOrderOne) :
    ((∑ i : Fin s, M.weights1 i * (∑ k ∈ Finset.univ.filter (· < i), M.weights2 k) ^ 2) = 1 / 3 ∧
      (∑ i : Fin s, M.weights1 i * (∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) ^ 2) = 1 / 3) ↔
      (M.IsOrderTwo ∧
        (∑ i : Fin s, M.weights1 i * (∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) ^ 2) =
          1 / 3) := by
  have hge : ∀ i : Fin s, (∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) =
      1 - ∑ k ∈ Finset.univ.filter (· < i), M.weights2 k := fun i ↦ by
    linarith [sum_filter_lt_add_ge M.weights2 i, h1.2]
  have hdiff : (∑ i : Fin s, M.weights1 i * (∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) ^ 2) -
      (∑ i : Fin s, M.weights1 i * (∑ k ∈ Finset.univ.filter (· < i), M.weights2 k) ^ 2) =
      2 * (∑ i : Fin s, M.weights2 i * ∑ k ∈ Finset.univ.filter (· ≤ i), M.weights1 k) - 1 := by
    have hexp : ∀ i : Fin s,
        M.weights1 i * (∑ k ∈ Finset.univ.filter (i ≤ ·), M.weights2 k) ^ 2 -
          M.weights1 i * (∑ k ∈ Finset.univ.filter (· < i), M.weights2 k) ^ 2 =
          M.weights1 i - 2 * (M.weights1 i * ∑ k ∈ Finset.univ.filter (· < i), M.weights2 k) := by
      intro i; rw [hge i]; ring
    rw [← Finset.sum_sub_distrib]
    simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, h1.1]
    have hsbp := sum_weights1_prefix2_add_weights2_prefix1 M
    rw [h1.1, h1.2, mul_one] at hsbp
    linarith
  rw [isOrderTwo_iff]
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨⟨h1, ?_⟩, hb⟩
    linarith
  · rintro ⟨⟨_, h2⟩, hb⟩
    refine ⟨?_, hb⟩
    linarith

/-- Order-1 consistency is invariant under taking the adjoint. -/
theorem IsSplitOrderOne.adjoint {M : TwoSplitMethod s} (h : M.IsSplitOrderOne) :
    M.adjoint.IsSplitOrderOne := by
  rw [isSplitOrderOne_iff]
  refine ⟨?_, ?_⟩
  · exact (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).trans h.2
  · exact (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).trans h.1

/-- Characterization `M.adjoint.IsSplitOrderOne ↔ M.IsSplitOrderOne`. -/
theorem isSplitOrderOne_adjoint_iff {M : TwoSplitMethod s} :
    M.adjoint.IsSplitOrderOne ↔ M.IsSplitOrderOne :=
  ⟨fun h ↦ M.adjoint_adjoint ▸ h.adjoint, IsSplitOrderOne.adjoint⟩

/-- Compatibility alias for `IsSplitOrderOne.adjoint`. -/
theorem IsOrderOne.adjoint {M : TwoSplitMethod s} (h : M.IsOrderOne) : M.adjoint.IsOrderOne :=
  IsSplitOrderOne.adjoint h

/-- Compatibility alias for `isSplitOrderOne_adjoint_iff`. -/
theorem isOrderOne_adjoint_iff {M : TwoSplitMethod s} :
    M.adjoint.IsOrderOne ↔ M.IsOrderOne :=
  isSplitOrderOne_adjoint_iff

/-- Order-2 consistency is invariant under taking the adjoint. -/
theorem IsOrderTwo.adjoint {M : TwoSplitMethod s} (h : M.IsOrderTwo) : M.adjoint.IsOrderTwo := by
  have h1 : M.adjoint.IsOrderOne := h.isOrderOne.adjoint
  rw [isOrderTwo_iff]
  refine ⟨h1, ?_⟩
  have hsbp := sum_weights1_prefix2_add_weights2_prefix1 M
  rw [h.isOrderOne.1, h.isOrderOne.2, mul_one, isOrderTwo_iff.mp h |>.2] at hsbp
  have hsum : (∑ i : Fin s, M.adjoint.weights2 i *
        ∑ k ∈ Finset.univ.filter (· ≤ i), M.adjoint.weights1 k) =
      ∑ i : Fin s, M.weights1 i * ∑ k ∈ Finset.univ.filter (· < i), M.weights2 k := by
    have hinner : ∀ i : Fin s, (∑ k ∈ Finset.univ.filter (· ≤ i), M.adjoint.weights1 k) =
        ∑ k ∈ Finset.univ.filter (i.rev ≤ ·), M.weights2 k := fun i ↦
      sum_filter_rev (i.rev ≤ ·) (· ≤ i) (fun j ↦ by simp [Fin.rev_le_iff]) M.weights2
    calc
      (∑ i : Fin s, M.adjoint.weights2 i *
          ∑ k ∈ Finset.univ.filter (· ≤ i), M.adjoint.weights1 k)
          = ∑ i : Fin s, M.weights1 i.rev * ∑ k ∈ Finset.univ.filter (i.rev ≤ ·), M.weights2 k := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [adjoint_weights2, hinner]
      _ = ∑ j : Fin s, M.weights1 j * ∑ k ∈ Finset.univ.filter (j ≤ ·), M.weights2 k :=
            Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
      _ = ∑ j : Fin s, M.weights1 j * (1 - ∑ k ∈ Finset.univ.filter (· < j), M.weights2 k) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← h.isOrderOne.2, ← sum_filter_lt_add_ge M.weights2 j]
            ring
      _ = 1 - ∑ j : Fin s, M.weights1 j * ∑ k ∈ Finset.univ.filter (· < j), M.weights2 k := by
            simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, h.isOrderOne.1]
      _ = ∑ j : Fin s, M.weights1 j * ∑ k ∈ Finset.univ.filter (· < j), M.weights2 k := by
            linarith
  rw [hsum]
  linarith

/-- Characterization `M.adjoint.IsOrderTwo ↔ M.IsOrderTwo`. -/
theorem isOrderTwo_adjoint_iff {M : TwoSplitMethod s} :
    M.adjoint.IsOrderTwo ↔ M.IsOrderTwo :=
  ⟨fun h ↦ M.adjoint_adjoint ▸ h.adjoint, IsOrderTwo.adjoint⟩

/-- Order-3 accuracy is invariant under taking the adjoint. -/
theorem IsOrderThree.adjoint {M : TwoSplitMethod s} (h : M.IsOrderThree) :
    M.adjoint.IsOrderThree := by
  rw [isOrderThree_iff]
  refine ⟨h.isOrderTwo.adjoint, ?_, ?_⟩
  · have hinner : ∀ i : Fin s, (∑ k ∈ Finset.univ.filter (i < ·), M.adjoint.weights1 k) =
        ∑ k ∈ Finset.univ.filter (· < i.rev), M.weights2 k := fun i ↦
      sum_filter_rev (· < i.rev) (i < ·) (fun j ↦ by simp [Fin.lt_rev_iff]) M.weights2
    calc
      (∑ i : Fin s, M.adjoint.weights2 i *
          (∑ k ∈ Finset.univ.filter (i < ·), M.adjoint.weights1 k) ^ 2)
          = ∑ i : Fin s, M.weights1 i.rev *
              (∑ k ∈ Finset.univ.filter (· < i.rev), M.weights2 k) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [adjoint_weights2, hinner]
      _ = ∑ j : Fin s, M.weights1 j * (∑ k ∈ Finset.univ.filter (· < j), M.weights2 k) ^ 2 :=
            Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
      _ = 1 / 3 := ((isOrderThree_alt_iff h.isOrderOne).mpr ⟨h.isOrderTwo, h.2.2⟩).1
  · have hinner : ∀ i : Fin s, (∑ k ∈ Finset.univ.filter (i ≤ ·), M.adjoint.weights2 k) =
        ∑ k ∈ Finset.univ.filter (· ≤ i.rev), M.weights1 k := fun i ↦
      sum_filter_rev (· ≤ i.rev) (i ≤ ·) (fun j ↦ by simp [Fin.le_rev_iff]) M.weights1
    have hcompl : ∀ j : Fin s, (∑ k ∈ Finset.univ.filter (· ≤ j), M.weights1 k) =
        1 - ∑ k ∈ Finset.univ.filter (j < ·), M.weights1 k := fun j ↦ by
      linarith [sum_filter_le_add_lt M.weights1 j, h.isOrderOne.1]
    have hsum_gt : (∑ j : Fin s, M.weights2 j * ∑ k ∈ Finset.univ.filter (j < ·), M.weights1 k) =
        1 / 2 := by
      have hexp : ∀ j : Fin s, M.weights2 j * ∑ k ∈ Finset.univ.filter (j < ·), M.weights1 k =
          M.weights2 j - M.weights2 j * ∑ k ∈ Finset.univ.filter (· ≤ j), M.weights1 k := fun j ↦ by
        have hlt : ∑ k ∈ Finset.univ.filter (j < ·), M.weights1 k =
            1 - ∑ k ∈ Finset.univ.filter (· ≤ j), M.weights1 k := by
          linarith [hcompl j]
        rw [hlt]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, h.isOrderOne.2, h.isOrderTwo.2]
      norm_num
    calc
      (∑ i : Fin s, M.adjoint.weights1 i *
          (∑ k ∈ Finset.univ.filter (i ≤ ·), M.adjoint.weights2 k) ^ 2)
          = ∑ i : Fin s, M.weights2 i.rev *
              (∑ k ∈ Finset.univ.filter (· ≤ i.rev), M.weights1 k) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [adjoint_weights1, hinner]
      _ = ∑ j : Fin s, M.weights2 j * (∑ k ∈ Finset.univ.filter (· ≤ j), M.weights1 k) ^ 2 :=
            Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
      _ = ∑ j : Fin s, M.weights2 j * (1 - ∑ k ∈ Finset.univ.filter (j < ·), M.weights1 k) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hcompl j]
      _ = (∑ j : Fin s, M.weights2 j) -
            2 * (∑ j : Fin s, M.weights2 j * ∑ k ∈ Finset.univ.filter (j < ·), M.weights1 k) +
            ∑ j : Fin s, M.weights2 j * (∑ k ∈ Finset.univ.filter (j < ·), M.weights1 k) ^ 2 := by
            have hexp2 : ∀ j : Fin s, M.weights2 j *
                (1 - ∑ k ∈ Finset.univ.filter (j < ·), M.weights1 k) ^ 2 =
                M.weights2 j - 2 * (M.weights2 j * ∑ k ∈ Finset.univ.filter (j < ·), M.weights1 k) +
                  M.weights2 j * (∑ k ∈ Finset.univ.filter (j < ·), M.weights1 k) ^ 2 :=
              fun j ↦ by ring
            simp_rw [hexp2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 1 - 2 * (1 / 2) + 1 / 3 := by rw [h.isOrderOne.2, hsum_gt, h.2.1]
      _ = 1 / 3 := by norm_num

/-- Characterization `M.adjoint.IsOrderThree ↔ M.IsOrderThree`. -/
theorem isOrderThree_adjoint_iff {M : TwoSplitMethod s} :
    M.adjoint.IsOrderThree ↔ M.IsOrderThree :=
  ⟨fun h ↦ M.adjoint_adjoint ▸ h.adjoint, IsOrderThree.adjoint⟩

/-- Adjoint identity `λ_{4,1}(M*) = λ_{4,3}(M)`. -/
@[simp, grind =] theorem lyndonDefect41_adjoint (M : TwoSplitMethod s) :
    M.adjoint.lyndonDefect41 = M.lyndonDefect43 := by
  have hinner : ∀ i : Fin s, (∑ k ∈ Finset.univ.filter (i < ·), M.adjoint.weights1 k) =
      ∑ k ∈ Finset.univ.filter (· < i.rev), M.weights2 k := fun i ↦
    sum_filter_rev (· < i.rev) (i < ·) (fun j ↦ by simp [Fin.lt_rev_iff]) M.weights2
  rw [lyndonDefect41_def, lyndonDefect43_def]
  congr 1; congr 1
  calc
    (∑ i : Fin s, M.adjoint.weights2 i *
        (∑ k ∈ Finset.univ.filter (i < ·), M.adjoint.weights1 k) ^ 3)
        = ∑ i : Fin s, M.weights1 i.rev *
            (∑ k ∈ Finset.univ.filter (· < i.rev), M.weights2 k) ^ 3 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [adjoint_weights2, hinner]
    _ = ∑ j : Fin s, M.weights1 j * (∑ k ∈ Finset.univ.filter (· < j), M.weights2 k) ^ 3 :=
          Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl

/-- Adjoint identity `λ_{4,3}(M*) = λ_{4,1}(M)`. -/
@[simp, grind =] theorem lyndonDefect43_adjoint (M : TwoSplitMethod s) :
    M.adjoint.lyndonDefect43 = M.lyndonDefect41 := by
  simpa using (lyndonDefect41_adjoint M.adjoint).symm

private lemma sum_sq_prefix_shift_eq {s : ℕ} (a b : Fin s → ℝ) :
    (∑ k : Fin s, (∑ i ∈ Finset.univ.filter (· ≤ k), b i) ^ 2 *
        (∑ l ∈ Finset.univ.filter (k < ·), a l) ^ 2) =
      ∑ k : Fin s, (∑ i ∈ Finset.univ.filter (· < k), b i) ^ 2 *
        (∑ l ∈ Finset.univ.filter (k ≤ ·), a l) ^ 2 := by
  cases s with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hlast : (∑ i ∈ Finset.univ.filter (· ≤ Fin.last m), b i) ^ 2 *
        (∑ l ∈ Finset.univ.filter (Fin.last m < ·), a l) ^ 2 = 0 := by
      have hemp : Finset.univ.filter (Fin.last m < ·) = ∅ := by
        ext l; simp [not_lt_of_ge (Fin.le_last l)]
      simp [hemp]
    have hfirst : (∑ i ∈ Finset.univ.filter (· < (0 : Fin (m + 1))), b i) ^ 2 *
        (∑ l ∈ Finset.univ.filter ((0 : Fin (m + 1)) ≤ ·), a l) ^ 2 = 0 := by
      have hemp : Finset.univ.filter (· < (0 : Fin (m + 1))) = ∅ := by
        ext i; simp
      rw [hemp, Finset.sum_empty, zero_pow two_ne_zero, zero_mul]
    rw [hlast, hfirst, add_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hb : Finset.univ.filter (· ≤ k.castSucc) = Finset.univ.filter (· < k.succ) := by
      ext i; simp [Fin.le_castSucc_iff]
    have ha : Finset.univ.filter (k.castSucc < ·) = Finset.univ.filter (k.succ ≤ ·) := by
      ext l; simp [Fin.castSucc_lt_iff_succ_le]
    rw [hb, ha]

private lemma lyndonDefect42_inner_eq {s : ℕ} (a b : Fin s → ℝ) :
    (∑ i : Fin s, b i ^ 2 * (∑ k ∈ Finset.univ.filter (i < ·), a k) ^ 2) +
      2 * (∑ i : Fin s, b i * ∑ k ∈ Finset.univ.filter (i < ·),
        b k * (∑ l ∈ Finset.univ.filter (k < ·), a l) ^ 2) =
      ∑ k : Fin s, (∑ i ∈ Finset.univ.filter (· < k), b i) ^ 2 *
        ((∑ l ∈ Finset.univ.filter (k ≤ ·), a l) ^ 2 -
          (∑ l ∈ Finset.univ.filter (k < ·), a l) ^ 2) := by
  have hswap : (∑ i : Fin s, b i * ∑ k ∈ Finset.univ.filter (i < ·),
        b k * (∑ l ∈ Finset.univ.filter (k < ·), a l) ^ 2) =
      ∑ k : Fin s, b k * (∑ i ∈ Finset.univ.filter (· < k), b i) *
        (∑ l ∈ Finset.univ.filter (k < ·), a l) ^ 2 := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have hdiff : ∀ k : Fin s,
      b k ^ 2 + 2 * (b k * ∑ i ∈ Finset.univ.filter (· < k), b i) =
        (∑ i ∈ Finset.univ.filter (· ≤ k), b i) ^ 2 -
          (∑ i ∈ Finset.univ.filter (· < k), b i) ^ 2 := fun k ↦ by
    have hsplit : (∑ i ∈ Finset.univ.filter (· ≤ k), b i) =
        b k + ∑ i ∈ Finset.univ.filter (· < k), b i := by
      have hu : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
        ext j; simp [le_iff_eq_or_lt, eq_comm]
      rw [hu, Finset.sum_insert (by simp)]
    rw [hsplit]; ring
  calc
    (∑ i : Fin s, b i ^ 2 * (∑ k ∈ Finset.univ.filter (i < ·), a k) ^ 2) +
        2 * (∑ i : Fin s, b i * ∑ k ∈ Finset.univ.filter (i < ·),
          b k * (∑ l ∈ Finset.univ.filter (k < ·), a l) ^ 2)
        = ∑ k : Fin s, (b k ^ 2 + 2 * (b k * ∑ i ∈ Finset.univ.filter (· < k), b i)) *
            (∑ l ∈ Finset.univ.filter (k < ·), a l) ^ 2 := by
          rw [hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin s, ((∑ i ∈ Finset.univ.filter (· ≤ k), b i) ^ 2 -
            (∑ i ∈ Finset.univ.filter (· < k), b i) ^ 2) *
          (∑ l ∈ Finset.univ.filter (k < ·), a l) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hdiff k]
    _ = (∑ k : Fin s, (∑ i ∈ Finset.univ.filter (· ≤ k), b i) ^ 2 *
            (∑ l ∈ Finset.univ.filter (k < ·), a l) ^ 2) -
          ∑ k : Fin s, (∑ i ∈ Finset.univ.filter (· < k), b i) ^ 2 *
            (∑ l ∈ Finset.univ.filter (k < ·), a l) ^ 2 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
    _ = (∑ k : Fin s, (∑ i ∈ Finset.univ.filter (· < k), b i) ^ 2 *
            (∑ l ∈ Finset.univ.filter (k ≤ ·), a l) ^ 2) -
          ∑ k : Fin s, (∑ i ∈ Finset.univ.filter (· < k), b i) ^ 2 *
            (∑ l ∈ Finset.univ.filter (k < ·), a l) ^ 2 := by
          rw [sum_sq_prefix_shift_eq a b]
    _ = ∑ k : Fin s, (∑ i ∈ Finset.univ.filter (· < k), b i) ^ 2 *
          ((∑ l ∈ Finset.univ.filter (k ≤ ·), a l) ^ 2 -
            (∑ l ∈ Finset.univ.filter (k < ·), a l) ^ 2) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Adjoint invariance `λ_{4,2}(M*) = λ_{4,2}(M)` (holds unconditionally for all `M`). -/
@[simp, grind =] theorem lyndonDefect42_adjoint (M : TwoSplitMethod s) :
    M.adjoint.lyndonDefect42 = M.lyndonDefect42 := by
  rw [lyndonDefect42_def, lyndonDefect42_def]
  congr 1; congr 1
  rw [lyndonDefect42_inner_eq]
  have h1 : ∀ k : Fin s, (∑ i ∈ Finset.univ.filter (· < k), M.adjoint.weights2 i) =
      ∑ i ∈ Finset.univ.filter (k.rev < ·), M.weights1 i := fun k ↦
    sum_filter_rev (k.rev < ·) (· < k) (fun j ↦ by simp only [Fin.lt_def, Fin.val_rev]; omega)
      M.weights1
  have h2 : ∀ k : Fin s, (∑ l ∈ Finset.univ.filter (k ≤ ·), M.adjoint.weights1 l) =
      ∑ l ∈ Finset.univ.filter (· ≤ k.rev), M.weights2 l := fun k ↦
    sum_filter_rev (· ≤ k.rev) (k ≤ ·) (fun j ↦ by simp [Fin.le_rev_iff]) M.weights2
  have h3 : ∀ k : Fin s, (∑ l ∈ Finset.univ.filter (k < ·), M.adjoint.weights1 l) =
      ∑ l ∈ Finset.univ.filter (· < k.rev), M.weights2 l := fun k ↦
    sum_filter_rev (· < k.rev) (k < ·) (fun j ↦ by simp [Fin.lt_rev_iff]) M.weights2
  have hsq_diff : ∀ j : Fin s,
      (∑ l ∈ Finset.univ.filter (· ≤ j), M.weights2 l) ^ 2 -
        (∑ l ∈ Finset.univ.filter (· < j), M.weights2 l) ^ 2 =
        M.weights2 j ^ 2 + 2 * (M.weights2 j * ∑ l ∈ Finset.univ.filter (· < j), M.weights2 l) := by
    intro j
    have hsplit : (∑ l ∈ Finset.univ.filter (· ≤ j), M.weights2 l) =
        M.weights2 j + ∑ l ∈ Finset.univ.filter (· < j), M.weights2 l := by
      have hu : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
        ext i; simp [le_iff_eq_or_lt, eq_comm]
      rw [hu, Finset.sum_insert (by simp)]
    rw [hsplit]; ring
  calc
    (∑ k : Fin s, (∑ i ∈ Finset.univ.filter (· < k), M.adjoint.weights2 i) ^ 2 *
        ((∑ l ∈ Finset.univ.filter (k ≤ ·), M.adjoint.weights1 l) ^ 2 -
          (∑ l ∈ Finset.univ.filter (k < ·), M.adjoint.weights1 l) ^ 2))
        = ∑ k : Fin s, (∑ i ∈ Finset.univ.filter (k.rev < ·), M.weights1 i) ^ 2 *
            ((∑ l ∈ Finset.univ.filter (· ≤ k.rev), M.weights2 l) ^ 2 -
              (∑ l ∈ Finset.univ.filter (· < k.rev), M.weights2 l) ^ 2) := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [h1 k, h2 k, h3 k]
    _ = ∑ j : Fin s, (∑ i ∈ Finset.univ.filter (j < ·), M.weights1 i) ^ 2 *
          ((∑ l ∈ Finset.univ.filter (· ≤ j), M.weights2 l) ^ 2 -
            (∑ l ∈ Finset.univ.filter (· < j), M.weights2 l) ^ 2) :=
          Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
    _ = ∑ j : Fin s, (M.weights2 j ^ 2 * (∑ i ∈ Finset.univ.filter (j < ·), M.weights1 i) ^ 2 +
          2 * (M.weights2 j * (∑ l ∈ Finset.univ.filter (· < j), M.weights2 l) *
            (∑ i ∈ Finset.univ.filter (j < ·), M.weights1 i) ^ 2)) := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hsq_diff j]; ring
    _ = (∑ i : Fin s, M.weights2 i ^ 2 * (∑ k ∈ Finset.univ.filter (i < ·), M.weights1 k) ^ 2) +
          2 * ∑ i : Fin s, M.weights2 i * ∑ k ∈ Finset.univ.filter (i < ·),
            M.weights2 k * (∑ l ∈ Finset.univ.filter (k < ·), M.weights1 l) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 2
          simp_rw [Finset.mul_sum, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Finset.sum_mul, ite_mul, zero_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs <;> ring

/-- Adjoint invariance of `LEM_3(M)`. -/
@[simp, grind =] theorem lem3_adjoint (M : TwoSplitMethod s) : M.adjoint.lem3 = M.lem3 := by
  simp only [lem3_def, lyndonDefect41_adjoint, lyndonDefect42_adjoint, lyndonDefect43_adjoint]
  ring_nf

/-- Order-4 accuracy is invariant under taking the adjoint. -/
theorem IsOrderFour.adjoint {M : TwoSplitMethod s} (h : M.IsOrderFour) :
    M.adjoint.IsOrderFour := by
  rw [isOrderFour_iff]
  exact ⟨h.isOrderThree.adjoint, by simp [h.2.1, h.2.2.1, h.2.2.2]⟩

/-- Characterization `M.adjoint.IsOrderFour ↔ M.IsOrderFour`. -/
theorem isOrderFour_adjoint_iff {M : TwoSplitMethod s} :
    M.adjoint.IsOrderFour ↔ M.IsOrderFour :=
  ⟨fun h ↦ M.adjoint_adjoint ▸ h.adjoint, IsOrderFour.adjoint⟩

end OrderConditions

/-! ### First-Order Exactness, Single-Slot Separation, and Canonical Method Orders -/

section OrderOneComparison

variable {s : ℕ}

private lemma foldl_add_smul {α E : Type*} [AddCommGroup E] [Module ℝ E] (l : List α)
    (c₁ c₂ : α → ℝ) (v₁ v₂ : E) (dt : ℝ) (x : E) :
    l.foldl (fun y k ↦ (y + (c₁ k * dt) • v₁) + (c₂ k * dt) • v₂) x =
      x + ((l.map c₁).sum * dt) • v₁ + ((l.map c₂).sum * dt) • v₂ := by
  induction l generalizing x with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, add_mul, add_mul, add_smul, add_smul]
    abel

/-- Action of a two-split method on constant-velocity translation flows `φ₁ t y = y + t • v₁`
and `φ₂ t y = y + t • v₂` over a real module `E`. -/
theorem fractionalStep_add_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : TwoSplitMethod s) (v₁ v₂ : E) (dt : ℝ) (x : E) :
    M.fractionalStep (fun t y ↦ y + t • v₁) (fun t y ↦ y + t • v₂) dt x =
      x + ((∑ k : Fin s, M.weights1 k) * dt) • v₁ +
        ((∑ k : Fin s, M.weights2 k) * dt) • v₂ := by
  rw [fractionalStep_def]
  dsimp only
  rw [foldl_add_smul]
  rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]

/-- `TwoSplitMethod.IsSplitOrderOne` holds if and only if `M.fractionalStep` is exact on all
constant-velocity split scalar flows `φ₁ t y = y + t * v₁`, `φ₂ t y = y + t * v₂`. -/
theorem isSplitOrderOne_iff_fractionalStep_real (M : TwoSplitMethod s) :
    M.IsSplitOrderOne ↔
      ∀ (v₁ v₂ dt x : ℝ),
        M.fractionalStep (fun t y ↦ y + t * v₁) (fun t y ↦ y + t * v₂) dt x =
          x + dt * (v₁ + v₂) := by
  constructor
  · intro h v₁ v₂ dt x
    have hsm := M.fractionalStep_add_smul_eq v₁ v₂ dt x
    simp only [smul_eq_mul] at hsm
    rw [hsm, h.1, h.2, one_mul]
    ring
  · intro h
    rw [isSplitOrderOne_iff]
    constructor
    · have h1 := h 1 0 1 0
      have hsm := M.fractionalStep_add_smul_eq (1 : ℝ) 0 1 0
      simp only [smul_eq_mul, mul_one, mul_zero, zero_add, add_zero] at h1 hsm
      linarith
    · have h2 := h 0 1 1 0
      have hsm := M.fractionalStep_add_smul_eq (0 : ℝ) 1 1 0
      simp only [smul_eq_mul, mul_one, mul_zero, zero_add, add_zero] at h2 hsm
      linarith

/-- Constructing a two-split method from the weight vectors of two `ButcherTableau`s satisfies
`IsSplitOrderOne` if and only if both single-tableau schemes satisfy `ButcherTableau.IsOrderOne`. -/
theorem isSplitOrderOne_mk_butcher_iff (T₁ T₂ : ButcherTableau s) :
    ({ weights1 := T₁.weights, weights2 := T₂.weights } : TwoSplitMethod s).IsSplitOrderOne ↔
      T₁.IsOrderOne ∧ T₂.IsOrderOne := by
  rw [isSplitOrderOne_iff, ButcherTableau.isOrderOne_iff, ButcherTableau.isOrderOne_iff]

/-- Unlike single-tableau `ButcherTableau.IsOrderOne` or velocity-only
`NystromTableau.IsOrderOne`, unit weight sum in the second operator slot alone does not imply
`TwoSplitMethod.IsSplitOrderOne`. -/
theorem exists_weights2_sum_one_not_isSplitOrderOne :
    ∃ M : TwoSplitMethod 1, (∑ k : Fin 1, M.weights2 k) = 1 ∧ ¬ M.IsSplitOrderOne := by
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 1⟩, by simp, ?_⟩
  simp [isSplitOrderOne_iff]

/-- Unit weight sum in the first operator slot alone also does not imply
`TwoSplitMethod.IsSplitOrderOne`. -/
theorem exists_weights1_sum_one_not_isSplitOrderOne :
    ∃ M : TwoSplitMethod 1, (∑ k : Fin 1, M.weights1 k) = 1 ∧ ¬ M.IsSplitOrderOne := by
  refine ⟨⟨fun _ ↦ 1, fun _ ↦ 0⟩, by simp, ?_⟩
  simp [isSplitOrderOne_iff]

end OrderOneComparison

end TwoSplitMethod

section CanonicalTwoSplitOrders

/-- Lie–Trotter two-split satisfies order-1 consistency `IsSplitOrderOne`. -/
theorem lieTrotterTwoSplit_isSplitOrderOne : lieTrotterTwoSplit.IsSplitOrderOne := by
  simp [TwoSplitMethod.isSplitOrderOne_iff]

/-- Lie–Trotter two-split is strictly first-order (does not satisfy `IsOrderTwo`). -/
theorem not_lieTrotterTwoSplit_isOrderTwo : ¬ lieTrotterTwoSplit.IsOrderTwo := by
  rw [TwoSplitMethod.isOrderTwo_iff]
  intro ⟨_, h2⟩
  have hf : (Finset.univ.filter (· ≤ (0 : Fin 1))) = {0} := by ext k; fin_cases k; simp
  simp only [Fin.sum_univ_one, hf, Finset.sum_singleton, lieTrotterTwoSplit_weights2,
    lieTrotterTwoSplit_weights1] at h2
  norm_num at h2

/-- Strang two-split satisfies order-1 consistency `IsSplitOrderOne`. -/
theorem strangTwoSplit_isSplitOrderOne : strangTwoSplit.IsSplitOrderOne := by
  rw [TwoSplitMethod.isSplitOrderOne_iff, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-- Strang two-split satisfies second-order consistency `IsOrderTwo`. -/
theorem strangTwoSplit_isOrderTwo : strangTwoSplit.IsOrderTwo := by
  rw [TwoSplitMethod.isOrderTwo_iff]
  refine ⟨strangTwoSplit_isSplitOrderOne, ?_⟩
  rw [Fin.sum_univ_two]
  have hf0 : (Finset.univ.filter (· ≤ (0 : Fin 2))) = {0} := by ext k; fin_cases k <;> simp
  have hf1 : (Finset.univ.filter (· ≤ (1 : Fin 2))) = Finset.univ := by ext k; fin_cases k <;> simp
  rw [hf0, hf1, Finset.sum_singleton, Fin.sum_univ_two]
  norm_num

end CanonicalTwoSplitOrders

end NumericalAnalysis
