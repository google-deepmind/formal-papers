/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.MatrixRiccati
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Normed

import PaperLib.Analysis.ODE.HamiltonianRiccati
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Rectangular Matrix Radon Lemma and Riccati–Linear Block Correspondence

Compatibility and block-predicate wrapper layer over `PaperLib.Analysis.ODE.MatrixRiccati` for
rectangular `m × n` matrix Riccati differential equations
`W'(t) = M₂₁(t) + M₂₂(t) * W(t) - W(t) * M₁₁(t) - W(t) * M₁₂(t) * W(t)` and the homogeneous
`(n + m) × n` linear block matrix system `Y'(t) = M(t) * Y(t)`, `M = fromBlocks M₁₁ M₁₂ M₂₁ M₂₂`,
`Y = fromRows Q P`, via `W = P * Q⁻¹` on arbitrary order-connected real intervals `J ⊆ ℝ`.

## Main declarations

* **Block matrix derivative calculus**: `Matrix.hasDerivWithinAt_iff_entry`,
  `Matrix.hasDerivAt_iff_entry`, `Matrix.hasDerivWithinAt_fromRows_iff`,
  `Matrix.hasDerivAt_fromRows_iff`, `Matrix.hasDerivWithinAt_fromBlocks_iff`,
  `Matrix.continuousOn_of_entries`, `Matrix.continuousOn_fromBlocks`.
* **Rectangular matrix Riccati equation**: `Matrix.riccatiRHS`, `Matrix.riccatiRHS_def`,
  `Matrix.riccatiRHS_apply`, `Matrix.IsRectRiccatiSolOn`, `Matrix.isRectRiccatiSolOn_def`,
  `Matrix.isRectRiccatiSolOn_iff`, `Matrix.isRectRiccatiSolOn_iff_ode`,
  `Matrix.IsBlockLinearSolOn`, `Matrix.isBlockLinearSolOn_def`, `Matrix.isBlockLinearSolOn_iff`,
  `Matrix.isBlockLinearSolOn_iff_ode`.
* **Radon Lemma (forward, converse, and propagator representation)**:
  `Matrix.hasDerivWithinAt_inv_rect`, `Matrix.hasDerivWithinAt_mul_inv_riccati`,
  `Matrix.isRectRiccatiSolOn_mul_inv`, `Matrix.mul_eq_of_isBlockLinearSolOn`,
  `Matrix.exists_isBlockLinearSolOn_of_isRectRiccatiSolOn`,
  `Matrix.isRectRiccatiSolOn_iff_exists_isBlockLinearSolOn`,
  `Matrix.radonFundamental`, `Matrix.radonFundamental_def`,
  `Matrix.isRectRiccatiSolOn_radonFundamental`.
* **`[Nontrivial]` `2 × 1` witnesses**: `Matrix.radonCouplingRow`, `Matrix.radonOscSubmatrix`,
  `Matrix.radonDampedOscBlock`, `Matrix.exists_finTwo_finOne_global_and_finiteTime_blowup`.

## References

* Olga S. Rozanova, Maria I. Delova, *On Radially Symmetric Oscillations of a Collisional Cold
  Plasma*, arXiv:2301.00782 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Matrix Matrix.Norms.Operator Topology

namespace Matrix

/-! ### 1. Matrix Entry, Block, and Inversion Calculus -/

section EntryBlockCalculus

/-- Equivalence between `HasDerivWithinAt` on a real matrix path and entrywise
`HasDerivWithinAt` across all `(i, j)`. -/
theorem hasDerivWithinAt_iff_entry {m n : Type*} [Finite m] [Finite n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt X X' s t ↔ ∀ i j, HasDerivWithinAt (fun τ ↦ X τ i j) (X' i j) s t :=
  ODE.hasDerivWithinAt_matrix_iff

/-- Equivalence between `HasDerivAt` on a real matrix path and entrywise `HasDerivAt`. -/
theorem hasDerivAt_iff_entry {m n : Type*} [Finite m] [Finite n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt X X' t ↔ ∀ i j, HasDerivAt (fun τ ↦ X τ i j) (X' i j) t :=
  ODE.hasDerivAt_matrix_iff

/-- A matrix-valued path is `ContinuousOn J` when each of its entries is `ContinuousOn J`. -/
theorem continuousOn_of_entries {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℝ} {J : Set ℝ} (hA : ∀ i j, ContinuousOn (fun t ↦ A t i j) J) :
    ContinuousOn A J :=
  ODE.continuousOn_matrix_iff.mpr hA

/-- Characterization of `HasDerivWithinAt` for a vertically stacked block matrix
`fromRows (Q τ) (P τ)`. -/
theorem hasDerivWithinAt_fromRows_iff {n m k : Type*} [Finite n] [Finite m] [Finite k]
    {Q : ℝ → Matrix n k ℝ} {P : ℝ → Matrix m k ℝ}
    {Q' : Matrix n k ℝ} {P' : Matrix m k ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun τ ↦ fromRows (Q τ) (P τ)) (fromRows Q' P') s t ↔
      HasDerivWithinAt Q Q' s t ∧ HasDerivWithinAt P P' s t :=
  ODE.hasDerivWithinAt_fromRows_iff

/-- Characterization of `HasDerivAt` for a vertically stacked block matrix
`fromRows (Q τ) (P τ)`. -/
theorem hasDerivAt_fromRows_iff {n m k : Type*} [Finite n] [Finite m] [Finite k]
    {Q : ℝ → Matrix n k ℝ} {P : ℝ → Matrix m k ℝ}
    {Q' : Matrix n k ℝ} {P' : Matrix m k ℝ} {t : ℝ} :
    HasDerivAt (fun τ ↦ fromRows (Q τ) (P τ)) (fromRows Q' P') t ↔
      HasDerivAt Q Q' t ∧ HasDerivAt P P' t :=
  ODE.hasDerivAt_fromRows_iff

/-- Characterization of `HasDerivWithinAt` for a `2 × 2` block matrix
`fromBlocks (A τ) (B τ) (C τ) (D τ)`. -/
theorem hasDerivWithinAt_fromBlocks_iff {n m l k : Type*}
    [Finite n] [Finite m] [Finite l] [Finite k]
    {A : ℝ → Matrix n l ℝ} {B : ℝ → Matrix n k ℝ}
    {C : ℝ → Matrix m l ℝ} {D : ℝ → Matrix m k ℝ}
    {A' : Matrix n l ℝ} {B' : Matrix n k ℝ} {C' : Matrix m l ℝ} {D' : Matrix m k ℝ}
    {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun τ ↦ fromBlocks (A τ) (B τ) (C τ) (D τ)) (fromBlocks A' B' C' D') s t ↔
      HasDerivWithinAt A A' s t ∧ HasDerivWithinAt B B' s t ∧
        HasDerivWithinAt C C' s t ∧ HasDerivWithinAt D D' s t :=
  ODE.hasDerivWithinAt_fromBlocks_iff

/-- Continuity on `J` of a `2 × 2` block matrix path from continuity on `J` of its four blocks. -/
theorem continuousOn_fromBlocks {n m l k : Type*}
    [Finite n] [Finite m] [Finite l] [Finite k]
    {A : ℝ → Matrix n l ℝ} {B : ℝ → Matrix n k ℝ}
    {C : ℝ → Matrix m l ℝ} {D : ℝ → Matrix m k ℝ} {J : Set ℝ}
    (hA : ContinuousOn A J) (hB : ContinuousOn B J)
    (hC : ContinuousOn C J) (hD : ContinuousOn D J) :
    ContinuousOn (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) J :=
  ODE.continuousOn_fromBlocks hA hB hC hD

/-- Derivative of square matrix inversion within a set `s` at a point `t` where `IsUnit (Q t)`. -/
theorem hasDerivWithinAt_inv_rect {n : Type*} [Fintype n] [DecidableEq n]
    {Q : ℝ → Matrix n n ℝ} {Q' : Matrix n n ℝ} {s : Set ℝ} {t : ℝ}
    (hQ : HasDerivWithinAt Q Q' s t) (hQu : IsUnit (Q t)) :
    HasDerivWithinAt (fun τ ↦ (Q τ)⁻¹) (-(Q t)⁻¹ * Q' * (Q t)⁻¹) s t :=
  Matrix.hasDerivWithinAt_inv hQ hQu

end EntryBlockCalculus

/-! ### 2. Rectangular Riccati Equation and Linear Block Predicates -/

section RiccatiPredicates

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Right-hand side of the non-symmetric rectangular `m × n` matrix Riccati ODE
`W'(t) = M₂₁(t) + M₂₂(t) * W(t) - W(t) * M₁₁(t) - W(t) * M₁₂(t) * W(t)`. -/
@[expose] def riccatiRHS (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ) (t : ℝ) (W : Matrix m n ℝ) :
    Matrix m n ℝ :=
  ODE.riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ t W

theorem riccatiRHS_def (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ) :
    riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ =
      fun t W ↦ M₂₁ t + M₂₂ t * W - W * M₁₁ t - W * M₁₂ t * W := rfl

@[simp, grind =]
theorem riccatiRHS_apply (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ) (t : ℝ) (W : Matrix m n ℝ) :
    riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ t W =
      M₂₁ t + M₂₂ t * W - W * M₁₁ t - W * M₁₂ t * W := rfl

/-- A matrix-valued curve `W : ℝ → Matrix m n ℝ` solves the rectangular Riccati ODE
associated with `(M₁₁, M₁₂, M₂₁, M₂₂)` on a subset `J ⊆ ℝ` if at every `t ∈ J`,
`HasDerivWithinAt W (riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ t (W t)) J t`. -/
@[expose] def IsRectRiccatiSolOn (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (W : ℝ → Matrix m n ℝ) (J : Set ℝ) : Prop :=
  ODE.IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J

theorem isRectRiccatiSolOn_def (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (W : ℝ → Matrix m n ℝ) (J : Set ℝ) :
    IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J =
      (∀ t ∈ J, HasDerivWithinAt W (riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ t (W t)) J t) := rfl

@[grind =]
theorem isRectRiccatiSolOn_iff {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {J : Set ℝ} :
    IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J ↔
      ∀ t ∈ J, HasDerivWithinAt W (riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ t (W t)) J t := Iff.rfl

/-- Compatibility equivalence between `Matrix.IsRectRiccatiSolOn` and the canonical
`ODE.IsMatrixRiccatiSolOn` predicate. -/
theorem isRectRiccatiSolOn_iff_ode {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {J : Set ℝ} :
    IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J ↔
      ODE.IsMatrixRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J := Iff.rfl

/-- A block matrix curve `(Q, P)` (`Q : ℝ → Matrix n n ℝ`, `P : ℝ → Matrix m n ℝ`) solves the
homogeneous linear `(n + m) × n` block ODE `Y' = M * Y` on `J ⊆ ℝ` with `Y = fromRows Q P` and
`M = fromBlocks M₁₁ M₁₂ M₂₁ M₂₂`. -/
@[expose] def IsBlockLinearSolOn (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (Q : ℝ → Matrix n n ℝ) (P : ℝ → Matrix m n ℝ) (J : Set ℝ) : Prop :=
  ODE.IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J

theorem isBlockLinearSolOn_def (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (Q : ℝ → Matrix n n ℝ) (P : ℝ → Matrix m n ℝ) (J : Set ℝ) :
    IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J =
      (∀ t ∈ J, HasDerivWithinAt (fun τ ↦ fromRows (Q τ) (P τ))
        (fromBlocks (M₁₁ t) (M₁₂ t) (M₂₁ t) (M₂₂ t) * fromRows (Q t) (P t)) J t) :=
  propext ODE.isRadonLinearSolOn_iff_fromRows

@[grind =]
theorem isBlockLinearSolOn_iff {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {J : Set ℝ} :
    IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J ↔
      (∀ t ∈ J, HasDerivWithinAt Q (M₁₁ t * Q t + M₁₂ t * P t) J t ∧
        HasDerivWithinAt P (M₂₁ t * Q t + M₂₂ t * P t) J t) := by
  rw [IsBlockLinearSolOn, ODE.isRadonLinearSolOn_iff]
  exact ⟨fun ⟨h1, h2⟩ t ht ↦ ⟨h1 t ht, h2 t ht⟩,
    fun h ↦ ⟨fun t ht ↦ (h t ht).1, fun t ht ↦ (h t ht).2⟩⟩

/-- Compatibility equivalence between `Matrix.IsBlockLinearSolOn` and the canonical
`ODE.IsRadonLinearSolOn` predicate. -/
theorem isBlockLinearSolOn_iff_ode {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {J : Set ℝ} :
    IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J ↔
      ODE.IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J := Iff.rfl

/-- Every solution of `IsRectRiccatiSolOn` on `J` is continuous on `J`. -/
theorem IsRectRiccatiSolOn.continuousOn {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {J : Set ℝ}
    (hW : IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J) : ContinuousOn W J :=
  ODE.IsMatrixRiccatiSolOn.continuousOn hW

/-- Every block linear solution `(Q, P)` on `J` has continuous upper block `Q` on `J`. -/
theorem IsBlockLinearSolOn.continuousOn_fst {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {J : Set ℝ}
    (hQP : IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J) : ContinuousOn Q J :=
  (ODE.IsRadonLinearSolOn.continuousOn hQP).1

/-- Every block linear solution `(Q, P)` on `J` has continuous lower block `P` on `J`. -/
theorem IsBlockLinearSolOn.continuousOn_snd {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {J : Set ℝ}
    (hQP : IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J) : ContinuousOn P J :=
  (ODE.IsRadonLinearSolOn.continuousOn hQP).2

end RiccatiPredicates

/-! ### 3. Rectangular Matrix Radon Lemma (Forward, Converse, and Propagator Form) -/

section MatrixRadon

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Pointwise forward Radon lemma** for rectangular `m × n` matrices:
if `Q'(t) = M₁₁(t) * Q(t) + M₁₂(t) * P(t)` and `P'(t) = M₂₁(t) * Q(t) + M₂₂(t) * P(t)` within `J`
at `t` and `IsUnit (Q t)`, then `W(τ) := P(τ) * (Q(τ))⁻¹` satisfies the rectangular matrix Riccati
derivative identity `W'(t) = M₂₁(t) + M₂₂(t) * W(t) - W(t) * M₁₁(t) - W(t) * M₁₂(t) * W(t)`. -/
theorem hasDerivWithinAt_mul_inv_riccati [DecidableEq n]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {J : Set ℝ} {t : ℝ}
    (hQ : HasDerivWithinAt Q (M₁₁ t * Q t + M₁₂ t * P t) J t)
    (hP : HasDerivWithinAt P (M₂₁ t * Q t + M₂₂ t * P t) J t)
    (hQu : IsUnit (Q t)) :
    HasDerivWithinAt (fun τ ↦ P τ * (Q τ)⁻¹)
      (riccatiRHS M₁₁ M₁₂ M₂₁ M₂₂ t (P t * (Q t)⁻¹)) J t :=
  ODE.hasDerivWithinAt_mul_inv_of_radon hQ hP
    (isUnit_iff_ne_zero.1 ((isUnit_iff_isUnit_det _).1 hQu))

/-- **Forward rectangular matrix Radon lemma on a set `J`:**
if `(Q, P)` solves the linear block system `IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J` and
`IsUnit (Q t)` for all `t ∈ J`, then `W(t) := P(t) * (Q(t))⁻¹` solves `IsRectRiccatiSolOn` on
`J`. -/
theorem isRectRiccatiSolOn_mul_inv [DecidableEq n]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {J : Set ℝ}
    (hQP : IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J) (hQu : ∀ t ∈ J, IsUnit (Q t)) :
    IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ P t * (Q t)⁻¹) J :=
  ODE.isMatrixRiccatiSolOn_mul_inv_of_isRadonLinearSolOn hQP fun t ht ↦
    isUnit_iff_ne_zero.1 ((isUnit_iff_isUnit_det _).1 (hQu t ht))

/-- **Uniqueness/compatibility along any linear block trajectory:**
on an order-connected interval `J ⊆ ℝ` containing `t₀`, if `W` solves the rectangular Riccati ODE
`IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J`, `(Q, P)` solves `IsBlockLinearSolOn` on `J`,
`M₁₂` and `M₂₂` are continuous on `J`, and `P t₀ = W t₀ * Q t₀`, then `P t = W t * Q t` for all
`t ∈ J` (and hence `W t = P t * (Q t)⁻¹` wherever `Q t` is a unit). -/
theorem mul_eq_of_isBlockLinearSolOn {J : Set ℝ} (hJ : J.OrdConnected)
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {Q : ℝ → Matrix n n ℝ} {P : ℝ → Matrix m n ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ J) (hM₁₂ : ContinuousOn M₁₂ J) (hM₂₂ : ContinuousOn M₂₂ J)
    (hW : IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J)
    (hQP : IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J)
    (hinit : P t₀ = W t₀ * Q t₀) :
    ∀ t ∈ J, P t = W t * Q t :=
  ODE.mul_eq_of_isRadonLinearSolOn hJ ht₀ hM₁₂ hM₂₂ hW hQP hinit

/-- **Converse rectangular matrix Radon lemma on any order-connected interval `J ⊆ ℝ`:**
given a solution `W : ℝ → Matrix m n ℝ` of `IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J` with
`M₁₁` and `M₁₂` continuous on `J`, `t₀ ∈ J`, and a unit initial matrix `Q₀ : Matrix n n ℝ`,
there exist `(Q, P)` solving `IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J` with `Q t₀ = Q₀`,
`P t₀ = W t₀ * Q₀`, `IsUnit (Q t)` for all `t ∈ J`, and `W t = P t * (Q t)⁻¹` for all `t ∈ J`. -/
theorem exists_isBlockLinearSolOn_of_isRectRiccatiSolOn [DecidableEq n]
    {J : Set ℝ} (hJ : J.OrdConnected)
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hM₁₁ : ContinuousOn M₁₁ J) (hM₁₂ : ContinuousOn M₁₂ J)
    (hW : IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J)
    (Q₀ : Matrix n n ℝ) (hQ₀ : IsUnit Q₀) :
    ∃ Q : ℝ → Matrix n n ℝ, ∃ P : ℝ → Matrix m n ℝ,
      IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J ∧
      Q t₀ = Q₀ ∧ P t₀ = W t₀ * Q₀ ∧
      (∀ t ∈ J, IsUnit (Q t)) ∧ (∀ t ∈ J, W t = P t * (Q t)⁻¹) :=
  ODE.exists_isRadonLinearSolOn_of_isMatrixRiccatiSolOn_init hJ ht₀ hM₁₁ hM₁₂ hW Q₀ hQ₀

/-- **Full rectangular Radon equivalence theorem on any order-connected interval `J ⊆ ℝ`:**
with continuous coefficient blocks `M₁₁, M₁₂` on `J` and `t₀ ∈ J`, `W : ℝ → Matrix m n ℝ` solves
`IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J` if and only if there exists a linear block solution
`(Q, P)` of `IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J` with `Q t₀ = 1`, `P t₀ = W t₀`,
`IsUnit (Q t)` everywhere on `J`, and `W t = P t * (Q t)⁻¹` on `J`. -/
theorem isRectRiccatiSolOn_iff_exists_isBlockLinearSolOn [DecidableEq n]
    {J : Set ℝ} (hJ : J.OrdConnected)
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    {W : ℝ → Matrix m n ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hM₁₁ : ContinuousOn M₁₁ J) (hM₁₂ : ContinuousOn M₁₂ J) :
    IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ W J ↔
      ∃ Q : ℝ → Matrix n n ℝ, ∃ P : ℝ → Matrix m n ℝ,
        IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P J ∧
        Q t₀ = 1 ∧ P t₀ = W t₀ ∧
        (∀ t ∈ J, IsUnit (Q t)) ∧ (∀ t ∈ J, W t = P t * (Q t)⁻¹) :=
  ODE.isMatrixRiccatiSolOn_iff_exists_isRadonLinearSolOn hJ ht₀ hM₁₁ hM₁₂

/-- Fundamental `(n + m) × n` block trajectory generated by the two-parameter Dyson propagator of
`M = fromBlocks M₁₁ M₁₂ M₂₁ M₂₂` from initial state `fromRows 1 W₀` at time `t₀`. -/
@[expose] noncomputable def radonFundamental [DecidableEq m] [DecidableEq n]
    (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (W₀ : Matrix m n ℝ) (t₀ t : ℝ) : Matrix (n ⊕ m) n ℝ :=
  ODE.radonFundamental M₁₁ M₁₂ M₂₁ M₂₂ W₀ t₀ t

theorem radonFundamental_def [DecidableEq m] [DecidableEq n]
    (M₁₁ : ℝ → Matrix n n ℝ) (M₁₂ : ℝ → Matrix n m ℝ)
    (M₂₁ : ℝ → Matrix m n ℝ) (M₂₂ : ℝ → Matrix m m ℝ)
    (W₀ : Matrix m n ℝ) (t₀ t : ℝ) :
    radonFundamental M₁₁ M₁₂ M₂₁ M₂₂ W₀ t₀ t =
      TauCeti.linearPropagator (fun s ↦ fromBlocks (M₁₁ s) (M₁₂ s) (M₂₁ s) (M₂₂ s)) t t₀ *
        fromRows (1 : Matrix n n ℝ) W₀ := rfl

/-- **Dyson propagator construction for the rectangular Riccati Cauchy problem:**
for continuous `M₁₁, M₁₂, M₂₁, M₂₂` on `ℝ`, the upper and lower block rows `Q` and `P` of
`radonFundamental` solve `IsBlockLinearSolOn` globally on `ℝ` with `Q t₀ = 1` and `P t₀ = W₀`, and
`P t * (Q t)⁻¹` solves `IsRectRiccatiSolOn` on any set `J ⊆ ℝ` where `Q` stays invertible. -/
theorem isRectRiccatiSolOn_radonFundamental [DecidableEq m] [DecidableEq n]
    {M₁₁ : ℝ → Matrix n n ℝ} {M₁₂ : ℝ → Matrix n m ℝ}
    {M₂₁ : ℝ → Matrix m n ℝ} {M₂₂ : ℝ → Matrix m m ℝ}
    (hM₁₁ : Continuous M₁₁) (hM₁₂ : Continuous M₁₂)
    (hM₂₁ : Continuous M₂₁) (hM₂₂ : Continuous M₂₂)
    (W₀ : Matrix m n ℝ) (t₀ : ℝ) :
    let Y := radonFundamental M₁₁ M₁₂ M₂₁ M₂₂ W₀ t₀
    let Q := fun t ↦ (Y t).toRows₁
    let P := fun t ↦ (Y t).toRows₂
    IsBlockLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ Q P univ ∧
      Q t₀ = 1 ∧ P t₀ = W₀ ∧
      ∀ {J : Set ℝ}, (∀ t ∈ J, IsUnit (Q t)) →
        IsRectRiccatiSolOn M₁₁ M₁₂ M₂₁ M₂₂ (fun t ↦ P t * (Q t)⁻¹) J :=
  ODE.isMatrixRiccatiSolOn_radonFundamental hM₁₁ hM₁₂ hM₂₁ hM₂₂ W₀ t₀

end MatrixRadon

/-! ### 4. `[Nontrivial]` `2 × 1` Rectangular Radon Witnesses -/

section Witnesses

/-- Upper-right `1 × 2` coupling block `[1, 0]` of `radonDampedOscBlock`. -/
@[expose] def radonCouplingRow : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Lower-right `2 × 2` oscillator block `[[-ν, -1], [1, 0]]`. -/
@[expose] def radonOscSubmatrix (ν : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -ν else -1) else (if j = 0 then 1 else 0)

/-- `2 × 1` damped harmonic oscillator block matrix `[[0, 1, 0], [0, -ν, -1], [0, 1, 0]]` on
`(Fin 1 ⊕ Fin 2)`. -/
@[expose] def radonDampedOscBlock (ν : ℝ) : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ :=
  fromBlocks 0 radonCouplingRow 0 (radonOscSubmatrix ν)

theorem radonCouplingRow_def :
    radonCouplingRow = Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0 := rfl

theorem radonOscSubmatrix_def (ν : ℝ) :
    radonOscSubmatrix ν =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then -ν else -1) else (if j = 0 then 1 else 0) := rfl

theorem radonDampedOscBlock_def (ν : ℝ) :
    radonDampedOscBlock ν = fromBlocks 0 radonCouplingRow 0 (radonOscSubmatrix ν) := rfl

@[simp, grind =]
theorem radonCouplingRow_apply (i : Fin 1) (j : Fin 2) :
    radonCouplingRow i j = if j = 0 then 1 else 0 := rfl

@[simp, grind =]
theorem radonOscSubmatrix_apply (ν : ℝ) (i j : Fin 2) :
    radonOscSubmatrix ν i j =
      if i = 0 then (if j = 0 then -ν else -1) else (if j = 0 then 1 else 0) := rfl

@[simp, grind =]
theorem radonDampedOscBlock_toBlocks₁₂ (ν : ℝ) :
    (radonDampedOscBlock ν).toBlocks₁₂ = radonCouplingRow := rfl

@[simp, grind =]
theorem radonDampedOscBlock_toBlocks₂₂ (ν : ℝ) :
    (radonDampedOscBlock ν).toBlocks₂₂ = radonOscSubmatrix ν := rfl

/-- Constant global `2 × 1` Riccati witness vs finite-time blowup witness (`ν = 0`, `Q(t) = cos t`
vanishing at `t_* = π / 2` with `(p₁(π/2), p₂(π/2)) = (-1, 0) ≠ 0`). -/
theorem exists_finTwo_finOne_global_and_finiteTime_blowup :
    (∃ W₀ : Matrix (Fin 2) (Fin 1) ℝ,
      IsRectRiccatiSolOn (fun _ ↦ 0) (fun _ ↦ radonCouplingRow)
        (fun _ ↦ 0) (fun _ ↦ radonOscSubmatrix 2) (fun _ ↦ W₀) univ ∧
      W₀ 0 0 = -1) ∧
    (∃ Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ, ∃ P : ℝ → Matrix (Fin 2) (Fin 1) ℝ,
      IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ radonCouplingRow)
        (fun _ ↦ 0) (fun _ ↦ radonOscSubmatrix 0) Q P univ ∧
      Q 0 = 1 ∧ P 0 = Matrix.of (fun i _ ↦ if i = 0 then 0 else 1) ∧
      (∀ t ∈ Ico (0 : ℝ) (Real.pi / 2), IsUnit (Q t)) ∧
      IsRectRiccatiSolOn (fun _ ↦ 0) (fun _ ↦ radonCouplingRow)
        (fun _ ↦ 0) (fun _ ↦ radonOscSubmatrix 0) (fun t ↦ P t * (Q t)⁻¹)
        (Ico 0 (Real.pi / 2)) ∧
      ¬ IsUnit (Q (Real.pi / 2)) ∧ P (Real.pi / 2) ≠ 0) := by
  refine ⟨⟨Matrix.of fun i _ ↦ if i = 0 then (-1 : ℝ) else 1, ?_, by simp⟩, ?_⟩
  · intro t _
    have hzero : riccatiRHS (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ radonCouplingRow)
        (fun _ ↦ 0) (fun _ ↦ radonOscSubmatrix 2) t
        (Matrix.of fun i _ ↦ if i = 0 then (-1 : ℝ) else 1) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [riccatiRHS_apply, Matrix.mul_apply, Fin.sum_univ_two] ; ring
    change HasDerivWithinAt (fun _ ↦ Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then (-1 : ℝ) else 1)
      (riccatiRHS (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ ↦ radonCouplingRow)
        (fun _ ↦ 0) (fun _ ↦ radonOscSubmatrix 2) t
        (Matrix.of fun i _ ↦ if i = 0 then (-1 : ℝ) else 1)) univ t
    rw [hzero]
    exact hasDerivWithinAt_const t univ _
  · let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.of fun _ _ ↦ Real.cos t
    let P : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun t ↦
      Matrix.of fun i _ ↦ if i = 0 then -Real.sin t else Real.cos t
    have hBL : IsBlockLinearSolOn (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ ↦ radonCouplingRow) (fun _ ↦ 0) (fun _ ↦ radonOscSubmatrix 0) Q P univ := by
      rw [isBlockLinearSolOn_iff]
      intro t _
      refine ⟨hasDerivWithinAt_iff_entry.2 fun i j ↦ ?_, hasDerivWithinAt_iff_entry.2 fun i j ↦ ?_⟩
      · fin_cases i; fin_cases j
        refine ((Real.hasDerivAt_cos t).hasDerivWithinAt (s := univ)).congr
          (fun _ _ ↦ rfl) rfl |>.congr_deriv ?_
        simp [P, Matrix.mul_apply]
      · fin_cases i <;> fin_cases j
        · refine ((Real.hasDerivAt_sin t).neg.hasDerivWithinAt (s := univ)).congr
            (fun _ _ ↦ rfl) rfl |>.congr_deriv ?_
          simp [P, Matrix.mul_apply]
        · refine ((Real.hasDerivAt_cos t).hasDerivWithinAt (s := univ)).congr
            (fun _ _ ↦ rfl) rfl |>.congr_deriv ?_
          simp [P, Matrix.mul_apply]
    have hQu : ∀ t ∈ Ico (0 : ℝ) (Real.pi / 2), IsUnit (Q t) := fun t ht ↦ by
      have hpos : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩).ne'
      rw [Matrix.isUnit_iff_isUnit_det]
      simpa [Q, Matrix.det_unique] using hpos.isUnit
    refine ⟨Q, P, hBL, by ext i j; fin_cases i; fin_cases j; simp [Q],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [P], hQu,
      isRectRiccatiSolOn_mul_inv (ODE.IsRadonLinearSolOn.mono hBL (subset_univ _)) hQu, ?_, ?_⟩
    · intro hunit
      have hdet := ((Matrix.isUnit_iff_isUnit_det _).1 hunit).ne_zero
      simp [Q, Matrix.det_unique, Real.cos_pi_div_two] at hdet
    · intro hP0
      have h00 := congrFun (congrFun hP0 0) 0
      simp [P, Real.sin_pi_div_two] at h00

end Witnesses

end Matrix

end
