module

public import PaperLib.Computability.Complexity.BinaryArith.PolyTime
public import PaperLib.Computability.Complexity.DelimitedList
public import PaperLib.Computability.ParameterizedComplexity.Basic
public import PaperLib.Optimization.IntegerProgramming.Basic

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FinCases

/-!
# Integer Half-Space Feasibility Systems, Polyhedral Bridges, and Base Cases

This module formalizes finite-dimensional integer linear half-space feasibility problems
`A *ᵥ x ≤ b` (`Optimization.IntHalfspaceProblem`), bridges them to rational polyhedra and integer
hulls in `ℝ^n`, provides an equality-and-box system constructor (`ofEqAndBox`) and an injective
prefix-free binary encoding (`encodeIntHalfspaceProblem`), and proves unconditional
polynomial-time base cases (`numRows = 0` and `numVars = 0`) and an integrality-gap sharpness
witness under standard Lean axioms.

## Main declarations

- `Optimization.IntHalfspaceProblem`, `Optimization.IntHalfspaceProblem.IsFeasible`,
  `Optimization.IntHalfspaceProblem.realPolyhedron`,
  `Optimization.IntHalfspaceProblem.isRationalPolyhedron_realPolyhedron`,
  `Optimization.IntHalfspaceProblem.isFeasible_iff_realPolyhedron_inter_intPoints_nonempty`,
  `Optimization.IntHalfspaceProblem.isFeasible_iff_integerHull_nonempty`: integer half-space
  systems and equivalence with lattice-point nonemptiness and integer hulls of rational polyhedra.
- `Optimization.IntHalfspaceProblem.ofEqAndBox`,
  `Optimization.IntHalfspaceProblem.ofEqAndBox_toIntList`,
  `Optimization.IntHalfspaceProblem.isFeasible_ofEqAndBox_iff`: encoding integer linear equality
  systems `Aeq *ᵥ y = beq` with box bounds `ℓ ≤ y ≤ u` as half-space systems.
- `Optimization.IntHalfspaceProblem.toIntList`, `Optimization.encodeIntHalfspaceProblem`,
  `Optimization.encodeIntHalfspaceProblem_injective`,
  `Optimization.length_encodeIntHalfspaceProblem_le`,
  `Optimization.intHalfspaceFeasibleLanguage`: prefix-free binary encoding, injectivity, explicit
  logarithmic bit-length upper bound, and feasibility decision language.
- `Optimization.IntHalfspaceProblem.isFeasible_of_numRows_eq_zero`,
  `Optimization.intHalfspaceFeasibleZeroRows_inP`,
  `Optimization.IntHalfspaceProblem.isFeasible_of_numVars_eq_zero_iff`,
  `Optimization.intHalfspaceFeasibleZeroVars_inP`,
  `Optimization.exists_realPolyhedron_nonempty_and_not_isFeasible`: unconditional polynomial-time
  base cases and integrality-gap sharpness witness proved under standard Lean axioms.

## References

* Riley Brown, Istvan Miklos, *Fixed-Parameter Tractability of $t$-Uniform Hypergraphicality*,
  arXiv:2606.08523 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

open Computability Turing
open scoped Matrix

/-! ### Section 1: Integer Half-Space Feasibility Carrier and Polyhedral Bridges -/

/-- Finite-dimensional integer linear inequality feasibility problem `A *ᵥ x ≤ b` with `numRows`
inequality constraints in `numVars` integer decision variables. -/
@[ext]
structure IntHalfspaceProblem where
  /-- Number of linear inequality rows (`m`). -/
  numRows : ℕ
  /-- Number of integer decision variables (`n`, ambient dimension). -/
  numVars : ℕ
  /-- Integer constraint matrix `A ∈ ℤ^{numRows × numVars}`. -/
  A : Matrix (Fin numRows) (Fin numVars) ℤ
  /-- Integer right-hand side vector `b ∈ ℤ^{numRows}`. -/
  b : Fin numRows → ℤ

/-- An integer half-space system `P` is feasible if there exists an integer vector
`x : Fin P.numVars → ℤ` satisfying `P.A *ᵥ x ≤ P.b` coordinatewise. -/
def IntHalfspaceProblem.IsFeasible (P : IntHalfspaceProblem) : Prop :=
  ∃ x : Fin P.numVars → ℤ, P.A *ᵥ x ≤ P.b

/-- Definitional equality for `Optimization.IntHalfspaceProblem.IsFeasible`. -/
theorem IntHalfspaceProblem.isFeasible_def (P : IntHalfspaceProblem) :
    P.IsFeasible = (∃ x : Fin P.numVars → ℤ, P.A *ᵥ x ≤ P.b) := by
  rfl

/-- Equivalence characterization of `Optimization.IntHalfspaceProblem.IsFeasible`. -/
@[simp, grind =]
theorem IntHalfspaceProblem.isFeasible_iff {P : IntHalfspaceProblem} :
    P.IsFeasible ↔ ∃ x : Fin P.numVars → ℤ, P.A *ᵥ x ≤ P.b := by
  rfl

/-- Real relaxation polyhedron $\{x \in \mathbb{R}^{\mathrm{numVars}} \mid A x \le b\}$ associated
to an integer half-space system `P`. -/
noncomputable def IntHalfspaceProblem.realPolyhedron (P : IntHalfspaceProblem) :
    Set (Fin P.numVars → ℝ) :=
  (P.A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (P.b i : ℝ))

/-- Definitional equality for `Optimization.IntHalfspaceProblem.realPolyhedron`. -/
theorem IntHalfspaceProblem.realPolyhedron_def (P : IntHalfspaceProblem) :
    P.realPolyhedron =
      (P.A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun i ↦ (P.b i : ℝ)) := by
  rfl

/-- Membership in `P.realPolyhedron` holds if and only if the real-cast linear inequality system
`(P.A.map Int.cast) *ᵥ x ≤ (P.b ·)` holds coordinatewise. -/
@[simp, grind =]
theorem IntHalfspaceProblem.mem_realPolyhedron_iff {P : IntHalfspaceProblem}
    {x : Fin P.numVars → ℝ} :
    x ∈ P.realPolyhedron ↔ (P.A.map (Int.cast : ℤ → ℝ)) *ᵥ x ≤ fun i ↦ (P.b i : ℝ) := by
  rfl

/-- Every integer half-space system `P` cuts out a rational polyhedron in `Fin P.numVars → ℝ`
with respect to the standard integer lattice
`TauCeti.Toric.isIntegralLattice_intCast_compLeft (Fin P.numVars)`. -/
theorem IntHalfspaceProblem.isRationalPolyhedron_realPolyhedron (P : IntHalfspaceProblem) :
    TauCeti.IsRationalPolyhedron
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft (Fin P.numVars)) P.realPolyhedron := by
  exact isRationalPolyhedron_int_halfspacePolyhedron P.A P.b

/-- An integer half-space system `P` is feasible if and only if its real relaxation polyhedron
`P.realPolyhedron` contains a lattice point in `intPoints (Fin P.numVars)`. -/
theorem IntHalfspaceProblem.isFeasible_iff_realPolyhedron_inter_intPoints_nonempty
    (P : IntHalfspaceProblem) :
    P.IsFeasible ↔ (P.realPolyhedron ∩ intPoints (Fin P.numVars)).Nonempty := by
  rw [P.isFeasible_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j ↦ (x j : ℝ), ?_, intCast_mem_intPoints x⟩
    rw [P.mem_realPolyhedron_iff, Pi.le_def]
    intro i
    have hrow : ((P.A.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (x j : ℝ)) i =
        ((P.A *ᵥ x) i : ℝ) := by
      simp [Matrix.mulVec, dotProduct]
    rw [hrow]
    exact Int.cast_le.mpr (hx i)
  · rintro ⟨y, hyP, ⟨x, rfl⟩⟩
    refine ⟨x, fun i ↦ ?_⟩
    have hi := P.mem_realPolyhedron_iff.mp hyP i
    have hrow :
        ((P.A.map (Int.cast : ℤ → ℝ)) *ᵥ ((Int.castAddHom ℝ).compLeft (Fin P.numVars)) x) i =
          ((P.A *ᵥ x) i : ℝ) := by
      simp [Matrix.mulVec, dotProduct]
    rw [hrow] at hi
    exact Int.cast_le.mp hi

/-- An integer half-space system `P` is feasible if and only if the integer hull
`integerHull P.realPolyhedron` is nonempty. -/
theorem IntHalfspaceProblem.isFeasible_iff_integerHull_nonempty (P : IntHalfspaceProblem) :
    P.IsFeasible ↔ (integerHull P.realPolyhedron).Nonempty := by
  rw [integerHull_nonempty_iff, P.isFeasible_iff_realPolyhedron_inter_intPoints_nonempty]

/-! ### Section 2: Equality-and-Box Half-Space Constructor (`ofEqAndBox`) -/

/-- Constructs an `IntHalfspaceProblem` in `n` variables with `2 * mEq + 2 * n` inequality rows
encoding the linear equality system `Aeq *ᵥ y = beq` (`Aeq *ᵥ y ≤ beq` and `-Aeq *ᵥ y ≤ -beq`)
together with coordinatewise box bounds `ℓ ≤ y ≤ u` (`-y_j ≤ -ℓ_j` and `y_j ≤ u_j`). -/
def IntHalfspaceProblem.ofEqAndBox {mEq n : ℕ}
    (Aeq : Matrix (Fin mEq) (Fin n) ℤ) (beq : Fin mEq → ℤ) (ℓ u : Fin n → ℤ) :
    IntHalfspaceProblem where
  numRows := 2 * mEq + 2 * n
  numVars := n
  A := Matrix.of fun i j ↦
    if h₁ : i.val < mEq then
      Aeq ⟨i.val, h₁⟩ j
    else if _ : i.val < 2 * mEq then
      -Aeq ⟨i.val - mEq, by omega⟩ j
    else if _ : i.val < 2 * mEq + n then
      if j.val = i.val - 2 * mEq then -1 else 0
    else
      if j.val = i.val - (2 * mEq + n) then 1 else 0
  b := fun i ↦
    if h₁ : i.val < mEq then
      beq ⟨i.val, h₁⟩
    else if _ : i.val < 2 * mEq then
      -beq ⟨i.val - mEq, by omega⟩
    else if _ : i.val < 2 * mEq + n then
      -ℓ ⟨i.val - 2 * mEq, by omega⟩
    else
      u ⟨i.val - (2 * mEq + n), by omega⟩

/-- Number of inequality rows of `IntHalfspaceProblem.ofEqAndBox`. -/
@[simp]
theorem IntHalfspaceProblem.ofEqAndBox_numRows {mEq n : ℕ}
    (Aeq : Matrix (Fin mEq) (Fin n) ℤ) (beq : Fin mEq → ℤ) (ℓ u : Fin n → ℤ) :
    (IntHalfspaceProblem.ofEqAndBox Aeq beq ℓ u).numRows = 2 * mEq + 2 * n := by
  rfl

/-- Number of decision variables of `IntHalfspaceProblem.ofEqAndBox`. -/
@[simp]
theorem IntHalfspaceProblem.ofEqAndBox_numVars {mEq n : ℕ}
    (Aeq : Matrix (Fin mEq) (Fin n) ℤ) (beq : Fin mEq → ℤ) (ℓ u : Fin n → ℤ) :
    (IntHalfspaceProblem.ofEqAndBox Aeq beq ℓ u).numVars = n := by
  rfl

/-- Matrix entry formula for `IntHalfspaceProblem.ofEqAndBox`. -/
@[simp]
theorem IntHalfspaceProblem.ofEqAndBox_A {mEq n : ℕ}
    (Aeq : Matrix (Fin mEq) (Fin n) ℤ) (beq : Fin mEq → ℤ) (ℓ u : Fin n → ℤ)
    (i : Fin (IntHalfspaceProblem.ofEqAndBox Aeq beq ℓ u).numRows)
    (j : Fin (IntHalfspaceProblem.ofEqAndBox Aeq beq ℓ u).numVars) :
    (IntHalfspaceProblem.ofEqAndBox Aeq beq ℓ u).A i j =
      if h₁ : i.val < mEq then
        Aeq ⟨i.val, h₁⟩ ⟨j.val, j.isLt.trans_eq (ofEqAndBox_numVars Aeq beq ℓ u)⟩
      else if _ : i.val < 2 * mEq then
        -Aeq ⟨i.val - mEq, by omega⟩
          ⟨j.val, j.isLt.trans_eq (ofEqAndBox_numVars Aeq beq ℓ u)⟩
      else if _ : i.val < 2 * mEq + n then
        if j.val = i.val - 2 * mEq then -1 else 0
      else
        if j.val = i.val - (2 * mEq + n) then 1 else 0 := by
  rfl

/-- Right-hand side entry formula for `IntHalfspaceProblem.ofEqAndBox`. -/
@[simp]
theorem IntHalfspaceProblem.ofEqAndBox_b {mEq n : ℕ}
    (Aeq : Matrix (Fin mEq) (Fin n) ℤ) (beq : Fin mEq → ℤ) (ℓ u : Fin n → ℤ)
    (i : Fin (IntHalfspaceProblem.ofEqAndBox Aeq beq ℓ u).numRows) :
    (IntHalfspaceProblem.ofEqAndBox Aeq beq ℓ u).b i =
      if h₁ : i.val < mEq then
        beq ⟨i.val, h₁⟩
      else if _ : i.val < 2 * mEq then
        -beq ⟨i.val - mEq, by omega⟩
      else if _ : i.val < 2 * mEq + n then
        -ℓ ⟨i.val - 2 * mEq, by omega⟩
      else
        u ⟨i.val - (2 * mEq + n),
          by have := i.isLt.trans_eq (ofEqAndBox_numRows Aeq beq ℓ u); omega⟩ := by
  rfl

/-- Feasibility of `IntHalfspaceProblem.ofEqAndBox Aeq beq ℓ u` is equivalent to existence of an
integer solution `y : Fin n → ℤ` to `Aeq *ᵥ y = beq` within the box `ℓ ≤ y ≤ u`. -/
theorem IntHalfspaceProblem.isFeasible_ofEqAndBox_iff {mEq n : ℕ}
    (Aeq : Matrix (Fin mEq) (Fin n) ℤ) (beq : Fin mEq → ℤ) (ℓ u : Fin n → ℤ) :
    (IntHalfspaceProblem.ofEqAndBox Aeq beq ℓ u).IsFeasible ↔
      ∃ y : Fin n → ℤ, Aeq *ᵥ y = beq ∧ ∀ j : Fin n, ℓ j ≤ y j ∧ y j ≤ u j := by
  let A : Matrix (Fin (2 * mEq + 2 * n)) (Fin n) ℤ :=
    (IntHalfspaceProblem.ofEqAndBox Aeq beq ℓ u).A
  let b : Fin (2 * mEq + 2 * n) → ℤ :=
    (IntHalfspaceProblem.ofEqAndBox Aeq beq ℓ u).b
  change (∃ y : Fin n → ℤ, A *ᵥ y ≤ b) ↔ _
  refine exists_congr fun y ↦ ?_
  have hpos (r : Fin mEq) :
      (A *ᵥ y) ⟨r.val, by omega⟩ = (Aeq *ᵥ y) r := by
    simp [A, IntHalfspaceProblem.ofEqAndBox, r.isLt, Matrix.mulVec, dotProduct]
  have hneg (r : Fin mEq) :
      (A *ᵥ y) ⟨mEq + r.val, by omega⟩ = -(Aeq *ᵥ y) r := by
    have h1 : ¬ mEq + r.val < mEq := by omega
    have h2 : mEq + r.val < 2 * mEq := by omega
    simp [A, IntHalfspaceProblem.ofEqAndBox, h1, h2, Matrix.mulVec, dotProduct,
      ← Finset.sum_neg_distrib]
  have hlow (k : Fin n) :
      (A *ᵥ y) ⟨2 * mEq + k.val, by omega⟩ = -y k := by
    have h1 : ¬ 2 * mEq + k.val < mEq := by omega
    have h2 : ¬ 2 * mEq + k.val < 2 * mEq := by omega
    have h3 : 2 * mEq + k.val < 2 * mEq + n := by omega
    have hsub : 2 * mEq + k.val - 2 * mEq = k.val := by omega
    simp only [A, IntHalfspaceProblem.ofEqAndBox, Matrix.mulVec, dotProduct, Matrix.of_apply,
      h1, h2, h3, ↓reduceDIte, hsub]
    have hterm : (fun j : Fin n ↦ (if j.val = k.val then (-1 : ℤ) else 0) * y j) =
        fun j : Fin n ↦ if j = k then -y k else 0 := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp
      · have hval : j.val ≠ k.val := fun hv ↦ hjk (Fin.ext hv)
        simp [hjk, hval]
    rw [hterm]
    simp
  have hupp (k : Fin n) :
      (A *ᵥ y) ⟨2 * mEq + n + k.val, by omega⟩ = y k := by
    have h1 : ¬ 2 * mEq + n + k.val < mEq := by omega
    have h2 : ¬ 2 * mEq + n + k.val < 2 * mEq := by omega
    have h3 : ¬ 2 * mEq + n + k.val < 2 * mEq + n := by omega
    have hsub : 2 * mEq + n + k.val - (2 * mEq + n) = k.val := by omega
    simp only [A, IntHalfspaceProblem.ofEqAndBox, Matrix.mulVec, dotProduct, Matrix.of_apply,
      h1, h2, h3, ↓reduceDIte, hsub]
    have hterm : (fun j : Fin n ↦ (if j.val = k.val then (1 : ℤ) else 0) * y j) =
        fun j : Fin n ↦ if j = k then y k else 0 := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp
      · have hval : j.val ≠ k.val := fun hv ↦ hjk (Fin.ext hv)
        simp [hjk, hval]
    rw [hterm]
    simp
  constructor
  · intro hy
    refine ⟨funext fun r ↦ ?_, fun k ↦ ⟨?_, ?_⟩⟩
    · have hbp : b ⟨r.val, by omega⟩ = beq r := by
        simp [b, IntHalfspaceProblem.ofEqAndBox, r.isLt]
      have hbn : b ⟨mEq + r.val, by omega⟩ = -beq r := by
        have h1 : ¬ mEq + r.val < mEq := by omega
        have h2 : mEq + r.val < 2 * mEq := by omega
        simp [b, IntHalfspaceProblem.ofEqAndBox, h1, h2]
      have hp : (Aeq *ᵥ y) r ≤ beq r :=
        ((hpos r).symm.trans_le (hy ⟨r.val, by omega⟩)).trans_eq hbp
      have hn : -(Aeq *ᵥ y) r ≤ -beq r :=
        ((hneg r).symm.trans_le (hy ⟨mEq + r.val, by omega⟩)).trans_eq hbn
      exact le_antisymm hp (neg_le_neg_iff.mp hn)
    · have hbl : b ⟨2 * mEq + k.val, by omega⟩ = -ℓ k := by
        have h1 : ¬ 2 * mEq + k.val < mEq := by omega
        have h2 : ¬ 2 * mEq + k.val < 2 * mEq := by omega
        have h3 : 2 * mEq + k.val < 2 * mEq + n := by omega
        simp [b, IntHalfspaceProblem.ofEqAndBox, h1, h2, h3]
      have hl : -y k ≤ -ℓ k :=
        ((hlow k).symm.trans_le (hy ⟨2 * mEq + k.val, by omega⟩)).trans_eq hbl
      exact neg_le_neg_iff.mp hl
    · have hbu : b ⟨2 * mEq + n + k.val, by omega⟩ = u k := by
        have h1 : ¬ 2 * mEq + n + k.val < mEq := by omega
        have h2 : ¬ 2 * mEq + n + k.val < 2 * mEq := by omega
        have h3 : ¬ 2 * mEq + n + k.val < 2 * mEq + n := by omega
        have hsub : 2 * mEq + n + k.val - (2 * mEq + n) = k.val := by omega
        simp [b, IntHalfspaceProblem.ofEqAndBox, h1, h2, h3, hsub]
      exact ((hupp k).symm.trans_le (hy ⟨2 * mEq + n + k.val, by omega⟩)).trans_eq hbu
  · rintro ⟨heq, hbox⟩ i
    by_cases h1 : i.val < mEq
    · let r : Fin mEq := ⟨i.val, h1⟩
      have hi : i = ⟨r.val, by dsimp [r]; omega⟩ := rfl
      rw [hi, hpos r, heq]
      simp [b, IntHalfspaceProblem.ofEqAndBox, r.isLt]
    · by_cases h2 : i.val < 2 * mEq
      · let r : Fin mEq := ⟨i.val - mEq, by omega⟩
        have hi : i = ⟨mEq + r.val, by dsimp [r]; omega⟩ := Fin.ext (by dsimp [r]; omega)
        rw [hi, hneg r, heq]
        have hn1 : ¬ mEq + r.val < mEq := by omega
        have hn2 : mEq + r.val < 2 * mEq := by omega
        simp [b, IntHalfspaceProblem.ofEqAndBox, hn1, hn2]
      · by_cases h3 : i.val < 2 * mEq + n
        · let k : Fin n := ⟨i.val - 2 * mEq, by omega⟩
          have hi : i = ⟨2 * mEq + k.val, by dsimp [k]; omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hi, hlow k]
          have hk1 : ¬ 2 * mEq + k.val < mEq := by omega
          have hk2 : ¬ 2 * mEq + k.val < 2 * mEq := by omega
          have hk3 : 2 * mEq + k.val < 2 * mEq + n := by omega
          have hbl : b ⟨2 * mEq + k.val, by omega⟩ = -ℓ k := by
            simp [b, IntHalfspaceProblem.ofEqAndBox, hk1, hk2, hk3]
          exact (neg_le_neg (hbox k).1).trans_eq hbl.symm
        · let k : Fin n := ⟨i.val - (2 * mEq + n), by omega⟩
          have hi : i = ⟨2 * mEq + n + k.val, by dsimp [k]; omega⟩ := Fin.ext (by dsimp [k]; omega)
          rw [hi, hupp k]
          have hk1 : ¬ 2 * mEq + n + k.val < mEq := by omega
          have hk2 : ¬ 2 * mEq + n + k.val < 2 * mEq := by omega
          have hk3 : ¬ 2 * mEq + n + k.val < 2 * mEq + n := by omega
          have hsub : 2 * mEq + n + k.val - (2 * mEq + n) = k.val := by omega
          have hbu : b ⟨2 * mEq + n + k.val, by omega⟩ = u k := by
            simp [b, IntHalfspaceProblem.ofEqAndBox, hk1, hk2, hk3, hsub]
          rw [hbu]
          exact (hbox k).2

/-! ### Section 3: Prefix-Free Binary Encoding and Bit-Length Bounds -/

/-- Row-major integer list representation of `P`: starts with `(P.numRows : ℤ)` and
`(P.numVars : ℤ)`, followed for each row `i : Fin P.numRows` by `P.b i` and the row entries
`P.A i j` for `j : Fin P.numVars`. -/
def IntHalfspaceProblem.toIntList (P : IntHalfspaceProblem) : List ℤ :=
  (P.numRows : ℤ) :: (P.numVars : ℤ) ::
    ((List.finRange P.numRows).flatMap fun i ↦
      P.b i :: (List.finRange P.numVars).map fun j ↦ P.A i j)

/-- Definitional equality for `Optimization.IntHalfspaceProblem.toIntList`. -/
theorem IntHalfspaceProblem.toIntList_def (P : IntHalfspaceProblem) :
    P.toIntList =
      (P.numRows : ℤ) :: (P.numVars : ℤ) ::
        ((List.finRange P.numRows).flatMap fun i ↦
          P.b i :: (List.finRange P.numVars).map fun j ↦ P.A i j) := by
  rfl

/-- Exact token count of `P.toIntList`: `2 + P.numRows * (1 + P.numVars)`. -/
@[simp]
theorem IntHalfspaceProblem.length_toIntList (P : IntHalfspaceProblem) :
    P.toIntList.length = 2 + P.numRows * (1 + P.numVars) := by
  simp only [IntHalfspaceProblem.toIntList, List.length_cons, List.length_flatMap, List.length_map,
    List.length_finRange]
  have hmap : List.map (fun _ : Fin P.numRows ↦ P.numVars + 1) (List.finRange P.numRows) =
      List.replicate P.numRows (1 + P.numVars) := by
    rw [Nat.add_comm P.numVars 1, List.map_const', List.length_finRange]
  rw [hmap, List.sum_replicate, smul_eq_mul]
  omega

private lemma finRange_split_flatMap {α : Type*} {N a b : ℕ} (hN : N = a + b)
    (f : Fin N → List α) :
    (List.finRange N).flatMap f =
      (List.finRange a).flatMap (fun i ↦ f ⟨i.val, by omega⟩) ++
        (List.finRange b).flatMap (fun i ↦ f ⟨a + i.val, by omega⟩) := by
  subst hN
  have hmap : (List.finRange (a + b)).map f =
      (List.finRange a).map (fun i ↦ f ⟨i.val, by omega⟩) ++
        (List.finRange b).map (fun i ↦ f ⟨a + i.val, by omega⟩) := by
    refine List.ext_getElem (by simp) fun k h₁ h₂ ↦ ?_
    rw [List.getElem_map, List.getElem_finRange]
    by_cases hk : k < a
    · rw [List.getElem_append_left (by simp [hk]), List.getElem_map, List.getElem_finRange]
      rfl
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
      simp only [List.length_map, List.length_finRange]
      congr 1
      ext
      dsimp
      omega
  rw [List.flatMap_def, List.flatMap_def, List.flatMap_def, ← List.flatten_append, hmap]

/-- Explicit `List ℤ` expansion of `(IntHalfspaceProblem.ofEqAndBox Aeq beq ℓ u).toIntList`
into its four row blocks over `Fin mEq` and `Fin n`. -/
theorem IntHalfspaceProblem.ofEqAndBox_toIntList {mEq n : ℕ}
    (Aeq : Matrix (Fin mEq) (Fin n) ℤ) (beq : Fin mEq → ℤ) (ℓ u : Fin n → ℤ) :
    (IntHalfspaceProblem.ofEqAndBox Aeq beq ℓ u).toIntList =
      ((2 * mEq + 2 * n : ℕ) : ℤ) :: (n : ℤ) ::
        (((List.finRange mEq).flatMap fun r ↦
            beq r :: (List.finRange n).map fun j ↦ Aeq r j) ++
          ((List.finRange mEq).flatMap fun r ↦
            (-beq r) :: (List.finRange n).map fun j ↦ -Aeq r j) ++
          ((List.finRange n).flatMap fun k ↦
            (-ℓ k) :: (List.finRange n).map fun j ↦ if j = k then (-1 : ℤ) else 0) ++
          ((List.finRange n).flatMap fun k ↦
            u k :: (List.finRange n).map fun j ↦ if j = k then (1 : ℤ) else 0)) := by
  dsimp only [IntHalfspaceProblem.toIntList, IntHalfspaceProblem.ofEqAndBox]
  simp only [List.cons.injEq, true_and]
  rw [finRange_split_flatMap (N := 2 * mEq + 2 * n) (a := 2 * mEq) (b := 2 * n) rfl,
    finRange_split_flatMap (N := 2 * mEq) (a := mEq) (b := mEq) (by omega),
    finRange_split_flatMap (N := 2 * n) (a := n) (b := n) (by omega)]
  simp only [List.append_assoc]
  congr 1
  · refine List.flatMap_congr fun r _ ↦ ?_
    simp [r.isLt]
  congr 1
  · refine List.flatMap_congr fun r _ ↦ ?_
    have h1 : ¬ mEq + r.val < mEq := by omega
    have h2 : mEq + r.val < 2 * mEq := by omega
    simp [h1, h2]
  congr 1
  · refine List.flatMap_congr fun k _ ↦ ?_
    have h1 : ¬ 2 * mEq + k.val < mEq := by omega
    have h2 : ¬ 2 * mEq + k.val < 2 * mEq := by omega
    have h3 : 2 * mEq + k.val < 2 * mEq + n := by omega
    have hsub : 2 * mEq + k.val - 2 * mEq = k.val := by omega
    simp only [Matrix.of_apply, h1, h2, h3, ↓reduceDIte, hsub, List.cons.injEq, true_and]
    refine List.map_congr_left fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · have hval : j.val ≠ k.val := fun hv ↦ hjk (Fin.ext hv)
      simp [hjk, hval]
  · refine List.flatMap_congr fun k _ ↦ ?_
    have h1 : ¬ 2 * mEq + (n + k.val) < mEq := by omega
    have h2 : ¬ 2 * mEq + (n + k.val) < 2 * mEq := by omega
    have h3 : ¬ 2 * mEq + (n + k.val) < 2 * mEq + n := by omega
    have hsub : 2 * mEq + (n + k.val) - (2 * mEq + n) = k.val := by omega
    simp only [Matrix.of_apply, h1, h2, h3, ↓reduceDIte, hsub, List.cons.injEq, true_and]
    refine List.map_congr_left fun j _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · have hval : j.val ≠ k.val := fun hv ↦ hjk (Fin.ext hv)
      simp [hjk, hval]

/-- Canonical prefix-free binary encoding of an integer half-space system `P`, defined as
`Computability.encodeBinaryIntList P.toIntList`. -/
def encodeIntHalfspaceProblem (P : IntHalfspaceProblem) : List Bool :=
  Computability.encodeBinaryIntList P.toIntList

/-- Definitional equality for `Optimization.encodeIntHalfspaceProblem`. -/
theorem encodeIntHalfspaceProblem_def (P : IntHalfspaceProblem) :
    encodeIntHalfspaceProblem P = Computability.encodeBinaryIntList P.toIntList := by
  rfl

private lemma flatMap_eq_of_length_eq {α β : Type*} (xs : List α) (f g : α → List β) (k : ℕ)
    (hf : ∀ x ∈ xs, (f x).length = k) (hg : ∀ x ∈ xs, (g x).length = k)
    (heq : xs.flatMap f = xs.flatMap g) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil =>
    intro _ hx
    cases hx
  | cons a xs ih =>
    simp only [List.flatMap_cons] at heq
    have hlen : (f a).length = (g a).length := by
      rw [hf a List.mem_cons_self, hg a List.mem_cons_self]
    obtain ⟨hfa, hrest⟩ := List.append_inj heq hlen
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hfa
    · exact ih (fun y hy ↦ hf y (List.mem_cons_of_mem a hy))
        (fun y hy ↦ hg y (List.mem_cons_of_mem a hy)) hrest x hmem

/-- `encodeIntHalfspaceProblem` is injective on all `IntHalfspaceProblem` instances, including
degenerate dimensions `numRows = 0` and `numVars = 0`. -/
theorem encodeIntHalfspaceProblem_injective :
    Function.Injective encodeIntHalfspaceProblem := by
  intro P₁ P₂ h
  have hlist : P₁.toIntList = P₂.toIntList :=
    Computability.encodeBinaryIntList_injective h
  rcases P₁ with ⟨m₁, n₁, A₁, b₁⟩
  rcases P₂ with ⟨m₂, n₂, A₂, b₂⟩
  simp only [IntHalfspaceProblem.toIntList, List.cons.injEq, Nat.cast_inj] at hlist
  obtain ⟨rfl, rfl, hrows⟩ := hlist
  have hrow_eq := flatMap_eq_of_length_eq (List.finRange m₁)
    (fun i ↦ b₁ i :: (List.finRange n₁).map fun j ↦ A₁ i j)
    (fun i ↦ b₂ i :: (List.finRange n₁).map fun j ↦ A₂ i j)
    (n₁ + 1) (by simp) (by simp) hrows
  have hb : b₁ = b₂ := by
    funext i
    exact (List.cons.inj (hrow_eq i (List.mem_finRange i))).1
  have hA : A₁ = A₂ := by
    ext i j
    have hmap := (List.cons.inj (hrow_eq i (List.mem_finRange i))).2
    exact List.map_eq_map_iff.mp hmap j (List.mem_finRange j)
  subst hb hA
  rfl

/-- Explicit logarithmic bit-length upper bound for `encodeIntHalfspaceProblem P` in terms of
`P.numRows`, `P.numVars`, and the binary sizes of all entries of `P.b` and `P.A`. -/
theorem length_encodeIntHalfspaceProblem_le (P : IntHalfspaceProblem) :
    (encodeIntHalfspaceProblem P).length ≤
      2 * (Nat.log 2 P.numRows + 3) + 2 * (Nat.log 2 P.numVars + 3) +
        ∑ i : Fin P.numRows,
          (2 * (Nat.log 2 (P.b i).natAbs + 3) +
            ∑ j : Fin P.numVars, 2 * (Nat.log 2 (P.A i j).natAbs + 3)) := by
  refine (Computability.length_encodeBinaryIntList_le_sum P.toIntList).trans_eq ?_
  let w : ℤ → ℕ := fun z ↦ 2 * (Nat.log 2 z.natAbs + 3)
  change (P.toIntList.map w).sum = _
  simp only [IntHalfspaceProblem.toIntList, List.map_cons, List.sum_cons, List.map_flatMap]
  have hw_nat (k : ℕ) : w (k : ℤ) = 2 * (Nat.log 2 k + 3) := by
    simp [w]
  rw [hw_nat P.numRows, hw_nat P.numVars]
  have hflat : ∀ (xs : List (Fin P.numRows)) (g : Fin P.numRows → List ℕ),
      (xs.flatMap g).sum = (xs.map fun i ↦ (g i).sum).sum := by
    intro xs g
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [hflat, ← Fin.sum_univ_def]
  have hinner (i : Fin P.numRows) :
      (w (P.b i) :: List.map (w ∘ fun j ↦ P.A i j) (List.finRange P.numVars)).sum =
        2 * (Nat.log 2 (P.b i).natAbs + 3) +
          ∑ j : Fin P.numVars, 2 * (Nat.log 2 (P.A i j).natAbs + 3) := by
    rw [List.sum_cons, ← Fin.sum_univ_def]
    rfl
  simp only [List.map_map, hinner]
  omega

/-- Decision language of feasible integer half-space systems `{P | P.IsFeasible}`. -/
def intHalfspaceFeasibleLanguage : Set IntHalfspaceProblem :=
  {P | P.IsFeasible}

/-- Definitional equality for `Optimization.intHalfspaceFeasibleLanguage`. -/
theorem intHalfspaceFeasibleLanguage_def :
    intHalfspaceFeasibleLanguage = {P | P.IsFeasible} := by
  rfl

/-- Membership in `Optimization.intHalfspaceFeasibleLanguage` is `P.IsFeasible`. -/
@[simp, grind =]
theorem mem_intHalfspaceFeasibleLanguage_iff {P : IntHalfspaceProblem} :
    P ∈ intHalfspaceFeasibleLanguage ↔ P.IsFeasible := by
  rfl

/-! ### Section 4: Unmarked Polynomial-Time Base Cases and Sharpness Under Standard Lean Axioms -/

/-- Every integer half-space system with zero inequality rows (`P.numRows = 0`) is feasible,
witnessed by `0 : Fin P.numVars → ℤ`. -/
theorem IntHalfspaceProblem.isFeasible_of_numRows_eq_zero {P : IntHalfspaceProblem}
    (h : P.numRows = 0) : P.IsFeasible := by
  exact ⟨0, fun i ↦ Fin.elim0 (h ▸ i)⟩

/-- Restricted to systems with zero inequality rows (`P.numRows = 0`), integer half-space
feasibility belongs to `Computability.InP` under standard Lean axioms. -/
theorem intHalfspaceFeasibleZeroRows_inP :
    Computability.InP (encodeIntHalfspaceProblem ∘ Subtype.val)
      {P : {P : IntHalfspaceProblem // P.numRows = 0} | P.val.IsFeasible} := by
  have huniv :
      {P : {P : IntHalfspaceProblem // P.numRows = 0} | P.val.IsFeasible} = Set.univ :=
    Set.eq_univ_of_forall fun P ↦ IntHalfspaceProblem.isFeasible_of_numRows_eq_zero P.property
  rw [huniv]
  exact Computability.InP.univ (encodeIntHalfspaceProblem ∘ Subtype.val)

/-- An integer half-space system with zero variables (`P.numVars = 0`) is feasible if and only if
every right-hand side entry satisfies `0 ≤ P.b i`. -/
theorem IntHalfspaceProblem.isFeasible_of_numVars_eq_zero_iff {P : IntHalfspaceProblem}
    (h : P.numVars = 0) :
    P.IsFeasible ↔ ∀ i : Fin P.numRows, 0 ≤ P.b i := by
  rw [P.isFeasible_iff]
  have hempty : ∀ x : Fin P.numVars → ℤ, P.A *ᵥ x = 0 := by
    intro x
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 (h ▸ j)
  constructor
  · rintro ⟨x, hx⟩ i
    have hi := hx i
    rw [hempty x, Pi.zero_apply] at hi
    exact hi
  · intro hb
    refine ⟨0, ?_⟩
    rw [hempty 0]
    exact hb

private def noNegTokenAfterDelim (L : List Bool) (p : ℕ) : Bool :=
  !((!L.getD (2 * p) false) && L.getD (2 * (p + 1)) false && L.getD (2 * (p + 1) + 1) false)

private def allTokensNonnegBool (L : List Bool) : Bool :=
  !(L.getD 0 false && L.getD 1 false) &&
    (List.range (L.length / 2)).all (noNegTokenAfterDelim L)

private lemma length_doubleBits (bs : List Bool) :
    (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons _ _ ih => simp; omega

private lemma getD_doubleBits_even (bs : List Bool) (p : ℕ) (hp : p < bs.length) :
    (bs.flatMap fun b ↦ [true, b]).getD (2 * p) false = true := by
  induction bs generalizing p with
  | nil => cases hp
  | cons b bs ih =>
    cases p with
    | zero => rfl
    | succ p' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hp
      have hidx : 2 * (p' + 1) = 2 * p' + 2 := by omega
      rw [hidx]
      exact ih p' hp

private lemma getD_append_left_of_lt {α : Type*} (xs ys : List α) (d : α) (i : ℕ)
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_add_length {α : Type*} (xs ys : List α) (d : α) (i : ℕ) :
    (xs ++ ys).getD (xs.length + i) d = ys.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right xs.length i)]

private lemma length_encodeBinaryIntList_even (zs : List ℤ) :
    ∃ m : ℕ, (Computability.encodeBinaryIntList zs).length = 2 * m := by
  induction zs with
  | nil => exact ⟨0, by simp⟩
  | cons z zs ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨(Computability.encodeBinaryInt z).length + 1 + m, ?_⟩
    rw [Computability.encodeBinaryIntList_cons]
    simp only [List.length_append, List.length_cons, List.length_nil, length_doubleBits, hm]
    omega

private lemma allTokensNonnegBool_encodeBinaryIntList (zs : List ℤ) :
    allTokensNonnegBool (Computability.encodeBinaryIntList zs) = true ↔ ∀ z ∈ zs, 0 ≤ z := by
  induction zs with
  | nil =>
    simp [allTokensNonnegBool]
  | cons z zs ih =>
    let bs := Computability.encodeBinaryInt z
    let k := bs.length
    let tok := bs.flatMap (fun b ↦ [true, b]) ++ [false, false]
    let rest := Computability.encodeBinaryIntList zs
    have hL : Computability.encodeBinaryIntList (z :: zs) = tok ++ rest :=
      Computability.encodeBinaryIntList_cons z zs
    have htok_len : tok.length = 2 * (k + 1) := by
      simp only [tok, List.length_append, List.length_cons, List.length_nil, length_doubleBits, k]
      omega
    rcases length_encodeBinaryIntList_even zs with ⟨m, hm⟩
    have hdiv : (tok ++ rest).length / 2 = (k + 1) + rest.length / 2 := by
      rw [List.length_append, htok_len, hm]
      omega
    have hhead :
        (!((tok ++ rest).getD 0 false && (tok ++ rest).getD 1 false)) = decide (0 ≤ z) := by
      have hdec : bs = decide (z < 0) :: encodeBinaryNat z.natAbs :=
        Computability.encodeBinaryInt_def z
      have htok_exp : tok ++ rest =
          true :: decide (z < 0) ::
            ((encodeBinaryNat z.natAbs).flatMap (fun b ↦ [true, b]) ++ [false, false] ++ rest) := by
        simp [tok, hdec, List.append_assoc]
      rw [htok_exp]
      by_cases hz : 0 ≤ z
      · have hlt : ¬ z < 0 := by omega
        simp [hz, hlt]
      · have hlt : z < 0 := by omega
        simp [hz, hlt]
    have hlt_k (p : ℕ) (hp : p < k) : noNegTokenAfterDelim (tok ++ rest) p = true := by
      have hp_tok : 2 * p < (bs.flatMap fun b ↦ [true, b]).length := by
        rw [length_doubleBits]
        omega
      have hp_all : 2 * p < tok.length := by
        rw [htok_len]
        omega
      have hg0 : (tok ++ rest).getD (2 * p) false = true := by
        rw [getD_append_left_of_lt tok rest false (2 * p) hp_all,
          getD_append_left_of_lt _ [false, false] false (2 * p) hp_tok]
        exact getD_doubleBits_even bs p hp
      unfold noNegTokenAfterDelim
      rw [hg0]
      simp
    have heq_k : noNegTokenAfterDelim (tok ++ rest) k =
        !(rest.getD 0 false && rest.getD 1 false) := by
      have hlen_bs : (bs.flatMap fun b ↦ [true, b]).length = 2 * k := length_doubleBits bs
      have hg0 : (tok ++ rest).getD (2 * k) false = false := by
        have hk_lt : 2 * k < tok.length := by omega
        rw [getD_append_left_of_lt tok rest false (2 * k) hk_lt]
        have hidx : 2 * k = (bs.flatMap fun b ↦ [true, b]).length + 0 := by omega
        rw [hidx, getD_append_add_length]
        rfl
      have hg1 : (tok ++ rest).getD (2 * (k + 1)) false = rest.getD 0 false := by
        have hidx : 2 * (k + 1) = tok.length + 0 := by omega
        rw [hidx, getD_append_add_length]
      have hg2 : (tok ++ rest).getD (2 * (k + 1) + 1) false = rest.getD 1 false := by
        have hidx : 2 * (k + 1) + 1 = tok.length + 1 := by omega
        rw [hidx, getD_append_add_length]
      unfold noNegTokenAfterDelim
      rw [hg0, hg1, hg2]
      simp
    have hgt_k (q : ℕ) :
        noNegTokenAfterDelim (tok ++ rest) (k + 1 + q) = noNegTokenAfterDelim rest q := by
      have hg0 : (tok ++ rest).getD (2 * (k + 1 + q)) false = rest.getD (2 * q) false := by
        have hidx : 2 * (k + 1 + q) = tok.length + 2 * q := by omega
        rw [hidx, getD_append_add_length]
      have hg1 : (tok ++ rest).getD (2 * (k + 1 + q + 1)) false =
          rest.getD (2 * (q + 1)) false := by
        have hidx : 2 * (k + 1 + q + 1) = tok.length + 2 * (q + 1) := by omega
        rw [hidx, getD_append_add_length]
      have hg2 : (tok ++ rest).getD (2 * (k + 1 + q + 1) + 1) false =
          rest.getD (2 * (q + 1) + 1) false := by
        have hidx : 2 * (k + 1 + q + 1) + 1 = tok.length + (2 * (q + 1) + 1) := by omega
        rw [hidx, getD_append_add_length]
      unfold noNegTokenAfterDelim
      rw [hg0, hg1, hg2]
    have hstep : allTokensNonnegBool (tok ++ rest) =
        (decide (0 ≤ z) && allTokensNonnegBool rest) := by
      rw [Bool.eq_iff_iff]
      unfold allTokensNonnegBool
      rw [hhead, hdiv]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
      refine ⟨fun ⟨hz, hall⟩ ↦ ⟨hz, ?_, fun q hq ↦ ?_⟩, fun ⟨hz, hr0, hall⟩ ↦ ⟨hz, fun p hp ↦ ?_⟩⟩
      · rw [← heq_k]
        exact hall k (by omega)
      · rw [← hgt_k q]
        exact hall (k + 1 + q) (by omega)
      · by_cases hpk : p < k
        · exact hlt_k p hpk
        · by_cases hpeq : p = k
          · subst hpeq
            exact heq_k.trans hr0
          · have hq : p = k + 1 + (p - (k + 1)) := by omega
            rw [hq, hgt_k]
            exact hall (p - (k + 1)) (by omega)
    rw [hL, hstep, Bool.and_eq_true, decide_eq_true_eq, ih, List.forall_mem_cons]

private lemma computableInPolyTime_allTokensNonnegBool :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool allTokensNonnegBool := by
  let eL : List Bool → List Bool := id
  let eLP := encodeProdList eL unaryUnit
  have hbound : ComputableInPolyTime eL unaryUnit (fun L ↦ L.length / 2) :=
    ((computableInPolyTime_length eL).prodMk
      (computableInPolyTime_const eL unaryUnit 2)).comp computableInPolyTime_div_unary
  have hL : ComputableInPolyTime eLP eL Prod.fst := computableInPolyTime_fst eL unaryUnit
  have hp : ComputableInPolyTime eLP unaryUnit Prod.snd := computableInPolyTime_snd eL unaryUnit
  have h2 : ComputableInPolyTime eLP unaryUnit (fun _ ↦ 2) :=
    computableInPolyTime_const eLP unaryUnit 2
  have h2p : ComputableInPolyTime eLP unaryUnit (fun q ↦ 2 * q.2) :=
    (h2.prodMk hp).comp computableInPolyTime_mul_unary
  have hp1 : ComputableInPolyTime eLP unaryUnit (fun q ↦ q.2 + 1) :=
    hp.comp computableInPolyTime_succ_unary
  have h2p1 : ComputableInPolyTime eLP unaryUnit (fun q ↦ 2 * (q.2 + 1)) :=
    (h2.prodMk hp1).comp computableInPolyTime_mul_unary
  have h2p1_1 : ComputableInPolyTime eLP unaryUnit (fun q ↦ 2 * (q.2 + 1) + 1) :=
    h2p1.comp computableInPolyTime_succ_unary
  have hb0 : ComputableInPolyTime eLP encodeBool (fun q ↦ q.1.getD (2 * q.2) false) :=
    (hL.prodMk h2p).comp computableInPolyTime_list_getD
  have hb1 : ComputableInPolyTime eLP encodeBool (fun q ↦ q.1.getD (2 * (q.2 + 1)) false) :=
    (hL.prodMk h2p1).comp computableInPolyTime_list_getD
  have hb2 : ComputableInPolyTime eLP encodeBool (fun q ↦ q.1.getD (2 * (q.2 + 1) + 1) false) :=
    (hL.prodMk h2p1_1).comp computableInPolyTime_list_getD
  have hpred : ComputableInPolyTime eLP encodeBool (fun q ↦ noNegTokenAfterDelim q.1 q.2) :=
    ((hb0.not.and hb1).and hb2).not
  have hg0 : ComputableInPolyTime eL encodeBool (fun L ↦ L.getD 0 false) :=
    ((computableInPolyTime_id eL).prodMk
      (computableInPolyTime_const eL unaryUnit 0)).comp computableInPolyTime_list_getD
  have hg1 : ComputableInPolyTime eL encodeBool (fun L ↦ L.getD 1 false) :=
    ((computableInPolyTime_id eL).prodMk
      (computableInPolyTime_const eL unaryUnit 1)).comp computableInPolyTime_list_getD
  exact ((hg0.and hg1).not).and (hbound.forall_lt hpred)

/-- Restricted to systems with zero decision variables (`P.numVars = 0`), integer half-space
feasibility belongs to `Computability.InP` under standard Lean axioms. -/
theorem intHalfspaceFeasibleZeroVars_inP :
    Computability.InP (encodeIntHalfspaceProblem ∘ Subtype.val)
      {P : {P : IntHalfspaceProblem // P.numVars = 0} | P.val.IsFeasible} := by
  let eSub : {P : IntHalfspaceProblem // P.numVars = 0} → List Bool :=
    encodeIntHalfspaceProblem ∘ Subtype.val
  have heSub : ComputableInPolyTime eSub (id : List Bool → List Bool) eSub :=
    ComputableInPolyTime.reencode (computableInPolyTime_id (id : List Bool → List Bool))
      (fun _ ↦ rfl)
  have hdec : ComputableInPolyTime eSub encodeBool (fun P ↦ allTokensNonnegBool (eSub P)) :=
    heSub.comp computableInPolyTime_allTokensNonnegBool
  have heq :
      {P : {P : IntHalfspaceProblem // P.numVars = 0} | P.val.IsFeasible} =
        {P : {P : IntHalfspaceProblem // P.numVars = 0} | allTokensNonnegBool (eSub P) = true} := by
    ext P
    simp only [Set.mem_ofPred_eq, eSub, Function.comp_apply, encodeIntHalfspaceProblem_def,
      allTokensNonnegBool_encodeBinaryIntList,
      IntHalfspaceProblem.isFeasible_of_numVars_eq_zero_iff P.property]
    have hlist : P.val.toIntList =
        (P.val.numRows : ℤ) :: 0 :: (List.finRange P.val.numRows).map P.val.b := by
      rcases P with ⟨⟨m, n, A, b⟩, hn⟩
      dsimp only at hn
      subst hn
      simp only [IntHalfspaceProblem.toIntList, Nat.cast_zero, List.finRange_zero, List.map_nil,
        List.cons.injEq, true_and]
      induction List.finRange m with
      | nil => rfl
      | cons i xs ih => simp [ih]
    rw [hlist]
    simp only [List.forall_mem_cons, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    exact ⟨fun hb ↦ ⟨Nat.cast_nonneg P.val.numRows, le_rfl, hb⟩, fun ⟨_, _, hb⟩ ↦ hb⟩
  rw [heq]
  exact Computability.InP.of_bool_computableInPolyTime _ hdec

/-- Integrality-gap sharpness witness: there exists a 1-variable, 2-row integer half-space system
($2 x_0 \le 1$ and $-2 x_0 \le -1$, cutting out $\{1/2\} \subseteq \mathbb{R}^1$) whose real
relaxation polyhedron is nonempty while the integer system is infeasible. -/
theorem exists_realPolyhedron_nonempty_and_not_isFeasible :
    ∃ P : IntHalfspaceProblem,
      P.numVars = 1 ∧ P.numRows = 2 ∧ P.realPolyhedron.Nonempty ∧ ¬ P.IsFeasible := by
  let P : IntHalfspaceProblem :=
    { numRows := 2
      numVars := 1
      A := Matrix.of fun i _ ↦ if i.val = 0 then (2 : ℤ) else (-2 : ℤ)
      b := fun i ↦ if i.val = 0 then (1 : ℤ) else (-1 : ℤ) }
  refine ⟨P, rfl, rfl, ⟨fun _ ↦ (1 / 2 : ℝ), ?_⟩, ?_⟩
  · rw [P.mem_realPolyhedron_iff, Pi.le_def]
    intro i
    fin_cases i <;> norm_num [P, Matrix.mulVec, dotProduct]
  · rw [P.isFeasible_iff]
    rintro ⟨z, hz⟩
    have h0 := hz 0
    have h1 := hz 1
    simp only [P, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Fin.val_zero,
      ↓reduceIte, Fin.val_one, one_ne_zero] at h0 h1
    omega

end Optimization
