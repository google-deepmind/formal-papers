module

public import PaperLib.Computability.Complexity.BinaryArith.PolyTime
public import PaperLib.Computability.Complexity.DelimitedList
public import PaperLib.Computability.ParameterizedComplexity.Basic
public import PaperLib.Optimization.IntegerProgramming.HalfspaceSystem

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic.FinCases

/-!
# Box-Constrained Equality Integer Linear Programming Systems

Defines the canonical carrier `Optimization.BoxEqualityILP` for box-constrained integer linear
equality feasibility systems
$$A x = b, \qquad \ell \le x \le u, \qquad x \in \mathbb{Z}^d,$$
together with polyhedral and half-space bridges (`toIntHalfspace`, `realPolyhedron`), the
paired coefficient-bound parameter
`boxEqualityILPParam P = Nat.pair P.numEqs (Nat.pair P.numVars P.maxAbsEntry)`, the prefix-free
binary encoding `encodeBoxEqualityILP`, exact token-lookup formulas for `toIntList`, injectivity,
and the decision language `boxEqualityILPFeasibleLanguage`, all under standard Lean axioms.

## Main declarations

- `Optimization.BoxEqualityILP`, `Optimization.BoxEqualityILP.IsFeasible`,
  `Optimization.BoxEqualityILP.toIntHalfspace`, `Optimization.BoxEqualityILP.realPolyhedron`,
  `Optimization.BoxEqualityILP.isRationalPolyhedron_realPolyhedron`,
  `Optimization.BoxEqualityILP.isFeasible_iff_realPolyhedron_inter_intPoints_nonempty`:
  equality-and-box ILP systems and rational-polyhedron bridges.
- `Optimization.BoxEqualityILP.maxAbsEntry`, `Optimization.boxEqualityILPParam`:
  parameterization by `(numEqs, numVars, maxAbsEntry)`.
- `Optimization.BoxEqualityILP.toIntList`, `Optimization.encodeBoxEqualityILP`,
  `Optimization.encodeBoxEqualityILP_injective`, `Optimization.boxEqualityILPFeasibleLanguage`:
  injective prefix-free binary encoding, random-access token-lookup formulas, and decision language.

## References

* Riley Brown, Istvan Miklos, *Fixed-Parameter Tractability of $t$-Uniform Hypergraphicality*,
  arXiv:2606.08523 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

open Computability
open scoped Matrix

/-! ### Section 1: Box-Constrained Equality ILP Carrier and Polyhedral Bridges -/

/-- Finite-dimensional box-constrained integer linear equality feasibility problem
`A *ᵥ x = b` with `lb ≤ x ≤ ub` in `numVars` integer variables and `numEqs` linear equations. -/
@[ext]
structure BoxEqualityILP where
  /-- Number of linear equality constraints (`k`). -/
  numEqs : ℕ
  /-- Number of integer decision variables (`d`). -/
  numVars : ℕ
  /-- Integer constraint matrix `A ∈ ℤ^{numEqs × numVars}`. -/
  A : Matrix (Fin numEqs) (Fin numVars) ℤ
  /-- Integer right-hand side vector `b ∈ ℤ^{numEqs}`. -/
  b : Fin numEqs → ℤ
  /-- Coordinatewise integer lower bounds `lb ∈ ℤ^{numVars}`. -/
  lb : Fin numVars → ℤ
  /-- Coordinatewise integer upper bounds `ub ∈ ℤ^{numVars}`. -/
  ub : Fin numVars → ℤ

/-- A box-constrained equality ILP `P` is feasible if there exists `x : Fin P.numVars → ℤ`
satisfying `P.A *ᵥ x = P.b` and `P.lb j ≤ x j ≤ P.ub j` for all `j`. -/
def BoxEqualityILP.IsFeasible (P : BoxEqualityILP) : Prop :=
  ∃ x : Fin P.numVars → ℤ,
    P.A *ᵥ x = P.b ∧ ∀ j : Fin P.numVars, P.lb j ≤ x j ∧ x j ≤ P.ub j

/-- Definitional equality for `Optimization.BoxEqualityILP.IsFeasible`. -/
theorem BoxEqualityILP.isFeasible_def (P : BoxEqualityILP) :
    P.IsFeasible =
      (∃ x : Fin P.numVars → ℤ,
        P.A *ᵥ x = P.b ∧ ∀ j : Fin P.numVars, P.lb j ≤ x j ∧ x j ≤ P.ub j) := by
  rfl

/-- Equivalence characterization of `Optimization.BoxEqualityILP.IsFeasible`. -/
@[simp, grind =]
theorem BoxEqualityILP.isFeasible_iff {P : BoxEqualityILP} :
    P.IsFeasible ↔
      ∃ x : Fin P.numVars → ℤ,
        P.A *ᵥ x = P.b ∧ ∀ j : Fin P.numVars, P.lb j ≤ x j ∧ x j ≤ P.ub j := by
  rfl

/-- Converts a box-constrained equality system `P` into the canonical `IntHalfspaceProblem`
using `IntHalfspaceProblem.ofEqAndBox`. -/
def BoxEqualityILP.toIntHalfspace (P : BoxEqualityILP) : IntHalfspaceProblem :=
  IntHalfspaceProblem.ofEqAndBox P.A P.b P.lb P.ub

/-- Definitional equality for `Optimization.BoxEqualityILP.toIntHalfspace`. -/
theorem BoxEqualityILP.toIntHalfspace_def (P : BoxEqualityILP) :
    P.toIntHalfspace = IntHalfspaceProblem.ofEqAndBox P.A P.b P.lb P.ub := by
  rfl

@[simp]
theorem BoxEqualityILP.toIntHalfspace_numRows (P : BoxEqualityILP) :
    P.toIntHalfspace.numRows = 2 * P.numEqs + 2 * P.numVars := by
  rw [BoxEqualityILP.toIntHalfspace_def, IntHalfspaceProblem.ofEqAndBox_numRows]

@[simp]
theorem BoxEqualityILP.toIntHalfspace_numVars (P : BoxEqualityILP) :
    P.toIntHalfspace.numVars = P.numVars := by
  rw [BoxEqualityILP.toIntHalfspace_def, IntHalfspaceProblem.ofEqAndBox_numVars]

/-- Feasibility of `P : BoxEqualityILP` agrees with feasibility of `P.toIntHalfspace`. -/
theorem BoxEqualityILP.isFeasible_iff_toIntHalfspace (P : BoxEqualityILP) :
    P.IsFeasible ↔ P.toIntHalfspace.IsFeasible :=
  (IntHalfspaceProblem.isFeasible_ofEqAndBox_iff P.A P.b P.lb P.ub).symm

private def boxInequalityA (P : BoxEqualityILP) :
    Matrix (Fin (2 * P.numEqs + 2 * P.numVars)) (Fin P.numVars) ℤ :=
  Matrix.of fun i j ↦
    if h₁ : i.val < P.numEqs then P.A ⟨i.val, h₁⟩ j
    else if _ : i.val < 2 * P.numEqs then -P.A ⟨i.val - P.numEqs, by omega⟩ j
    else if _ : i.val < 2 * P.numEqs + P.numVars then
      if j.val = i.val - 2 * P.numEqs then -1 else 0
    else if j.val = i.val - (2 * P.numEqs + P.numVars) then 1 else 0

private def boxInequalityB (P : BoxEqualityILP) : Fin (2 * P.numEqs + 2 * P.numVars) → ℤ :=
  fun i ↦
    if h₁ : i.val < P.numEqs then P.b ⟨i.val, h₁⟩
    else if _ : i.val < 2 * P.numEqs then -P.b ⟨i.val - P.numEqs, by omega⟩
    else if _ : i.val < 2 * P.numEqs + P.numVars then -P.lb ⟨i.val - 2 * P.numEqs, by omega⟩
    else P.ub ⟨i.val - (2 * P.numEqs + P.numVars), by omega⟩

/-- Real relaxation polyhedron $\{x \in \mathbb{R}^{d} \mid A x = b,\; \ell \le x \le u\}$
associated to `P`. -/
noncomputable def BoxEqualityILP.realPolyhedron (P : BoxEqualityILP) :
    Set (Fin P.numVars → ℝ) :=
  {x | (P.A.map (Int.cast : ℤ → ℝ)) *ᵥ x = (fun i ↦ (P.b i : ℝ)) ∧
    ∀ j : Fin P.numVars, (P.lb j : ℝ) ≤ x j ∧ x j ≤ (P.ub j : ℝ)}

/-- Definitional equality for `Optimization.BoxEqualityILP.realPolyhedron`. -/
theorem BoxEqualityILP.realPolyhedron_def (P : BoxEqualityILP) :
    P.realPolyhedron =
      {x | (P.A.map (Int.cast : ℤ → ℝ)) *ᵥ x = (fun i ↦ (P.b i : ℝ)) ∧
        ∀ j : Fin P.numVars, (P.lb j : ℝ) ≤ x j ∧ x j ≤ (P.ub j : ℝ)} := by
  rfl

/-- Coordinatewise characterization of membership in `P.realPolyhedron`. -/
@[simp, grind =]
theorem BoxEqualityILP.mem_realPolyhedron_iff {P : BoxEqualityILP} {x : Fin P.numVars → ℝ} :
    x ∈ P.realPolyhedron ↔
      (P.A.map (Int.cast : ℤ → ℝ)) *ᵥ x = (fun i ↦ (P.b i : ℝ)) ∧
        ∀ j : Fin P.numVars, (P.lb j : ℝ) ≤ x j ∧ x j ≤ (P.ub j : ℝ) := by
  rfl

private lemma BoxEqualityILP.realPolyhedron_eq_halfspace (P : BoxEqualityILP) :
    P.realPolyhedron =
      ((boxInequalityA P).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun i ↦ (boxInequalityB P i : ℝ)) := by
  ext x
  rw [BoxEqualityILP.mem_realPolyhedron_iff, Matrix.mem_halfspacePolyhedron_iff]
  let A' := (boxInequalityA P).map (Int.cast : ℤ → ℝ)
  let b' := fun i ↦ (boxInequalityB P i : ℝ)
  change _ ↔ (∀ i, (A' *ᵥ x) i ≤ b' i)
  have hpos (r : Fin P.numEqs) :
      (A' *ᵥ x) ⟨r.val, by omega⟩ = ((P.A.map (Int.cast : ℤ → ℝ)) *ᵥ x) r := by
    simp [A', boxInequalityA, r.isLt, Matrix.mulVec, dotProduct]
  have hneg (r : Fin P.numEqs) :
      (A' *ᵥ x) ⟨P.numEqs + r.val, by omega⟩ =
        -((P.A.map (Int.cast : ℤ → ℝ)) *ᵥ x) r := by
    have h1 : ¬ P.numEqs + r.val < P.numEqs := by omega
    have h2 : P.numEqs + r.val < 2 * P.numEqs := by omega
    simp [A', boxInequalityA, h1, h2, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  have hlow (k : Fin P.numVars) :
      (A' *ᵥ x) ⟨2 * P.numEqs + k.val, by omega⟩ = -x k := by
    have h1 : ¬ 2 * P.numEqs + k.val < P.numEqs := by omega
    have h2 : ¬ 2 * P.numEqs + k.val < 2 * P.numEqs := by omega
    have h3 : 2 * P.numEqs + k.val < 2 * P.numEqs + P.numVars := by omega
    have hsub : 2 * P.numEqs + k.val - 2 * P.numEqs = k.val := by omega
    simp only [A', Matrix.map_apply, boxInequalityA, Matrix.mulVec, dotProduct,
      Matrix.of_apply, h1, h2, h3, ↓reduceDIte, hsub]
    have hterm : (fun j : Fin P.numVars ↦
        (((if j.val = k.val then (-1 : ℤ) else 0) : ℤ) : ℝ) * x j) =
        fun j : Fin P.numVars ↦ if j = k then -x k else 0 := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp
      · have hval : j.val ≠ k.val := fun hv ↦ hjk (Fin.ext hv)
        simp [hjk, hval]
    rw [hterm]
    simp
  have hupp (k : Fin P.numVars) :
      (A' *ᵥ x) ⟨2 * P.numEqs + P.numVars + k.val, by omega⟩ = x k := by
    have h1 : ¬ 2 * P.numEqs + P.numVars + k.val < P.numEqs := by omega
    have h2 : ¬ 2 * P.numEqs + P.numVars + k.val < 2 * P.numEqs := by omega
    have h3 : ¬ 2 * P.numEqs + P.numVars + k.val < 2 * P.numEqs + P.numVars := by omega
    have hsub : 2 * P.numEqs + P.numVars + k.val - (2 * P.numEqs + P.numVars) = k.val := by omega
    simp only [A', Matrix.map_apply, boxInequalityA, Matrix.mulVec, dotProduct,
      Matrix.of_apply, h1, h2, h3, ↓reduceDIte, hsub]
    have hterm : (fun j : Fin P.numVars ↦
        (((if j.val = k.val then (1 : ℤ) else 0) : ℤ) : ℝ) * x j) =
        fun j : Fin P.numVars ↦ if j = k then x k else 0 := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp
      · have hval : j.val ≠ k.val := fun hv ↦ hjk (Fin.ext hv)
        simp [hjk, hval]
    rw [hterm]
    simp
  constructor
  · rintro ⟨heq, hbox⟩ i
    by_cases h1 : i.val < P.numEqs
    · let r : Fin P.numEqs := ⟨i.val, h1⟩
      have hi : i = ⟨r.val, by omega⟩ := rfl
      simp [hi, b', hpos r, heq, boxInequalityB, r.isLt]
    · by_cases h2 : i.val < 2 * P.numEqs
      · let r : Fin P.numEqs := ⟨i.val - P.numEqs, by omega⟩
        have hi : i = ⟨P.numEqs + r.val, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        have hn1 : ¬ P.numEqs + r.val < P.numEqs := by omega
        have hn2 : P.numEqs + r.val < 2 * P.numEqs := by omega
        simp [hi, b', hneg r, heq, boxInequalityB, hn1, hn2]
      · by_cases h3 : i.val < 2 * P.numEqs + P.numVars
        · let k : Fin P.numVars := ⟨i.val - 2 * P.numEqs, by omega⟩
          have hi : i = ⟨2 * P.numEqs + k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          have hk1 : ¬ 2 * P.numEqs + k.val < P.numEqs := by omega
          have hk2 : ¬ 2 * P.numEqs + k.val < 2 * P.numEqs := by omega
          have hk3 : 2 * P.numEqs + k.val < 2 * P.numEqs + P.numVars := by omega
          simpa [hi, b', hlow k, boxInequalityB, hk1, hk2, hk3] using neg_le_neg (hbox k).1
        · let k : Fin P.numVars := ⟨i.val - (2 * P.numEqs + P.numVars), by omega⟩
          have hi : i = ⟨2 * P.numEqs + P.numVars + k.val, by omega⟩ :=
            Fin.ext (by dsimp [k]; omega)
          have hk1 : ¬ 2 * P.numEqs + P.numVars + k.val < P.numEqs := by omega
          have hk2 : ¬ 2 * P.numEqs + P.numVars + k.val < 2 * P.numEqs := by omega
          have hk3 : ¬ 2 * P.numEqs + P.numVars + k.val < 2 * P.numEqs + P.numVars := by omega
          have hsub : 2 * P.numEqs + P.numVars + k.val - (2 * P.numEqs + P.numVars) = k.val := by
            omega
          simpa [hi, b', hupp k, boxInequalityB, hk1, hk2, hk3, hsub] using (hbox k).2
  · intro hx
    refine ⟨funext fun r ↦ le_antisymm ?_ ?_, fun k ↦ ⟨?_, ?_⟩⟩
    · simpa [b', hpos r, boxInequalityB, r.isLt] using hx ⟨r.val, by omega⟩
    · have h1 : ¬ P.numEqs + r.val < P.numEqs := by omega
      have h2 : P.numEqs + r.val < 2 * P.numEqs := by omega
      have hn := hx ⟨P.numEqs + r.val, by omega⟩
      simpa [b', hneg r, boxInequalityB, h1, h2] using hn
    · have h1 : ¬ 2 * P.numEqs + k.val < P.numEqs := by omega
      have h2 : ¬ 2 * P.numEqs + k.val < 2 * P.numEqs := by omega
      have h3 : 2 * P.numEqs + k.val < 2 * P.numEqs + P.numVars := by omega
      have hn := hx ⟨2 * P.numEqs + k.val, by omega⟩
      simpa [b', hlow k, boxInequalityB, h1, h2, h3] using hn
    · have h1 : ¬ 2 * P.numEqs + P.numVars + k.val < P.numEqs := by omega
      have h2 : ¬ 2 * P.numEqs + P.numVars + k.val < 2 * P.numEqs := by omega
      have h3 : ¬ 2 * P.numEqs + P.numVars + k.val < 2 * P.numEqs + P.numVars := by omega
      have hsub : 2 * P.numEqs + P.numVars + k.val - (2 * P.numEqs + P.numVars) = k.val := by omega
      have hn := hx ⟨2 * P.numEqs + P.numVars + k.val, by omega⟩
      simpa [b', hupp k, boxInequalityB, h1, h2, h3, hsub] using hn

/-- Every `P.realPolyhedron` is a rational polyhedron with respect to
`TauCeti.Toric.isIntegralLattice_intCast_compLeft`. -/
theorem BoxEqualityILP.isRationalPolyhedron_realPolyhedron (P : BoxEqualityILP) :
    TauCeti.IsRationalPolyhedron
      (TauCeti.Toric.isIntegralLattice_intCast_compLeft (Fin P.numVars)) P.realPolyhedron := by
  rw [P.realPolyhedron_eq_halfspace]
  exact isRationalPolyhedron_int_halfspacePolyhedron (boxInequalityA P) (boxInequalityB P)

/-- `P : BoxEqualityILP` is feasible if and only if `P.realPolyhedron ∩ intPoints` is nonempty. -/
theorem BoxEqualityILP.isFeasible_iff_realPolyhedron_inter_intPoints_nonempty
    (P : BoxEqualityILP) :
    P.IsFeasible ↔ (P.realPolyhedron ∩ intPoints (Fin P.numVars)).Nonempty := by
  rw [BoxEqualityILP.isFeasible_iff]
  constructor
  · rintro ⟨x, hxA, hbox⟩
    refine ⟨fun j ↦ (x j : ℝ), BoxEqualityILP.mem_realPolyhedron_iff.mpr ⟨?_, ?_⟩,
      intCast_mem_intPoints x⟩
    · ext i
      have hrow : ((P.A.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (x j : ℝ)) i =
          ((P.A *ᵥ x) i : ℝ) := by
        simp [Matrix.mulVec, dotProduct]
      rw [hrow, hxA]
    · intro j
      exact ⟨Int.cast_le.mpr (hbox j).1, Int.cast_le.mpr (hbox j).2⟩
  · rintro ⟨y, hyP, ⟨x, rfl⟩⟩
    rw [BoxEqualityILP.mem_realPolyhedron_iff] at hyP
    refine ⟨x, funext fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := congrFun hyP.1 i
      have hrow : ((P.A.map (Int.cast : ℤ → ℝ)) *ᵥ
          (Int.castAddHom ℝ).compLeft (Fin P.numVars) x) i = ((P.A *ᵥ x) i : ℝ) := by
        simp [Matrix.mulVec, dotProduct]
      rw [hrow] at hi
      exact Int.cast_injective hi
    · exact ⟨Int.cast_le.mp (hyP.2 j).1, Int.cast_le.mp (hyP.2 j).2⟩

/-! ### Section 2: Maximum Coefficient Bound, Parameterization, and Binary Encoding -/

/-- Maximum absolute value among all matrix entries `P.A i j` (equal to `0` when `numEqs = 0` or
`numVars = 0`). -/
def BoxEqualityILP.maxAbsEntry (P : BoxEqualityILP) : ℕ :=
  Finset.univ.sup fun ij : Fin P.numEqs × Fin P.numVars ↦ (P.A ij.1 ij.2).natAbs

/-- Definitional equality for `Optimization.BoxEqualityILP.maxAbsEntry`. -/
theorem BoxEqualityILP.maxAbsEntry_def (P : BoxEqualityILP) :
    P.maxAbsEntry =
      Finset.univ.sup fun ij : Fin P.numEqs × Fin P.numVars ↦ (P.A ij.1 ij.2).natAbs := by
  rfl

/-- Every matrix entry `(P.A i j).natAbs` is bounded above by `P.maxAbsEntry`. -/
theorem BoxEqualityILP.natAbs_le_maxAbsEntry (P : BoxEqualityILP)
    (i : Fin P.numEqs) (j : Fin P.numVars) :
    (P.A i j).natAbs ≤ P.maxAbsEntry :=
  Finset.le_sup (f := fun ij : Fin P.numEqs × Fin P.numVars ↦ (P.A ij.1 ij.2).natAbs)
    (Finset.mem_univ (i, j))

/-- Characterization `P.maxAbsEntry ≤ M ↔ ∀ i j, (P.A i j).natAbs ≤ M`. -/
theorem BoxEqualityILP.maxAbsEntry_le_iff (P : BoxEqualityILP) (M : ℕ) :
    P.maxAbsEntry ≤ M ↔ ∀ (i : Fin P.numEqs) (j : Fin P.numVars), (P.A i j).natAbs ≤ M := by
  rw [BoxEqualityILP.maxAbsEntry_def, Finset.sup_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h ⟨i, j⟩ _ ↦ h i j⟩

/-- If `P.numEqs = 0`, then `P.maxAbsEntry = 0`. -/
@[simp]
theorem BoxEqualityILP.maxAbsEntry_eq_zero_of_numEqs_eq_zero {P : BoxEqualityILP}
    (h : P.numEqs = 0) : P.maxAbsEntry = 0 := by
  rw [← Nat.le_zero, P.maxAbsEntry_le_iff]
  intro i
  exact Fin.elim0 (h ▸ i)

/-- Standard parameter `Nat.pair P.numEqs (Nat.pair P.numVars P.maxAbsEntry)` encoding
`(numEqs, numVars, maxAbsEntry)` as `ℕ` for bounded-coefficient box-constrained equality integer
linear programming. -/
def boxEqualityILPParam (P : BoxEqualityILP) : ℕ :=
  Nat.pair P.numEqs (Nat.pair P.numVars P.maxAbsEntry)

/-- Unapplied definitional equality for `Optimization.boxEqualityILPParam`. -/
theorem boxEqualityILPParam_def :
    boxEqualityILPParam = fun P ↦ Nat.pair P.numEqs (Nat.pair P.numVars P.maxAbsEntry) := by
  rfl

/-- Evaluating `boxEqualityILPParam P` yields
`Nat.pair P.numEqs (Nat.pair P.numVars P.maxAbsEntry)`. -/
@[simp, grind =]
theorem boxEqualityILPParam_apply (P : BoxEqualityILP) :
    boxEqualityILPParam P = Nat.pair P.numEqs (Nat.pair P.numVars P.maxAbsEntry) := by
  rfl

/-- Canonical row-major integer list serialization of `P : BoxEqualityILP`:
`[(P.numEqs : ℤ), (P.numVars : ℤ)]` followed by row-major `[P.b i, P.A i 0, ..., P.A i (d - 1)]`,
lower bounds `P.lb`, and upper bounds `P.ub`. -/
def BoxEqualityILP.toIntList (P : BoxEqualityILP) : List ℤ :=
  (P.numEqs : ℤ) :: (P.numVars : ℤ) ::
    (((List.finRange P.numEqs).flatMap fun i ↦
        P.b i :: (List.finRange P.numVars).map fun j ↦ P.A i j) ++
      (List.finRange P.numVars).map P.lb ++
      (List.finRange P.numVars).map P.ub)

/-- Definitional equality for `Optimization.BoxEqualityILP.toIntList`. -/
theorem BoxEqualityILP.toIntList_def (P : BoxEqualityILP) :
    P.toIntList =
      (P.numEqs : ℤ) :: (P.numVars : ℤ) ::
        (((List.finRange P.numEqs).flatMap fun i ↦
            P.b i :: (List.finRange P.numVars).map fun j ↦ P.A i j) ++
          (List.finRange P.numVars).map P.lb ++
          (List.finRange P.numVars).map P.ub) := by
  rfl

/-- Exact token count of `P.toIntList`: `2 + P.numEqs * (1 + P.numVars) + 2 * P.numVars`. -/
@[simp]
theorem BoxEqualityILP.length_toIntList (P : BoxEqualityILP) :
    P.toIntList.length = 2 + P.numEqs * (1 + P.numVars) + 2 * P.numVars := by
  simp only [BoxEqualityILP.toIntList, List.length_cons, List.length_append, List.length_flatMap,
    List.length_map, List.length_finRange]
  have hmap : List.map (fun _ : Fin P.numEqs ↦ P.numVars + 1) (List.finRange P.numEqs) =
      List.replicate P.numEqs (1 + P.numVars) := by
    rw [Nat.add_comm P.numVars 1, List.map_const', List.length_finRange]
  rw [hmap, List.sum_replicate, smul_eq_mul]
  omega

private lemma getD_append_left_lt {α : Type*} (xs ys : List α) (d : α) (n : ℕ)
    (hn : n < xs.length) : (xs ++ ys).getD n d = xs.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hn]

private lemma getD_append_right_le {α : Type*} (xs ys : List α) (d : α) (n : ℕ)
    (hn : xs.length ≤ n) : (xs ++ ys).getD n d = ys.getD (n - xs.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hn]

private lemma length_eqRows_box (P : BoxEqualityILP) :
    ((List.finRange P.numEqs).flatMap fun i ↦
      P.b i :: (List.finRange P.numVars).map fun j ↦ P.A i j).length =
      P.numEqs * (1 + P.numVars) := by
  simp only [List.length_flatMap, List.length_cons, List.length_map, List.length_finRange]
  have hmap : List.map (fun _ : Fin P.numEqs ↦ P.numVars + 1) (List.finRange P.numEqs) =
      List.replicate P.numEqs (1 + P.numVars) := by
    rw [Nat.add_comm P.numVars 1, List.map_const', List.length_finRange]
  rw [hmap, List.sum_replicate, smul_eq_mul]

private lemma getD_flatMap_fixed {α β : Type*} (xs : List α) (f : α → List β) (m : ℕ)
    (hf : ∀ x ∈ xs, (f x).length = m) (d : β) (i : ℕ) (hi : i < xs.length) (r : ℕ)
    (hr : r < m) :
    (xs.flatMap f).getD (i * m + r) d = (f xs[i]).getD r d := by
  induction xs generalizing i with
  | nil => cases hi
  | cons a xs ih =>
    have hfa : (f a).length = m := hf a List.mem_cons_self
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      exact getD_append_left_lt _ _ d r (by rw [hfa]; exact hr)
    | succ i' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hge : (f a).length ≤ (i' + 1) * m + r := by
        rw [hfa, Nat.succ_mul]
        omega
      rw [getD_append_right_le _ _ d _ hge, hfa,
        show (i' + 1) * m + r - m = i' * m + r by rw [Nat.succ_mul]; omega]
      exact ih (fun y hy ↦ hf y (List.mem_cons_of_mem a hy)) i' hi

/-- Token `0` of `P.toIntList` equals `(P.numEqs : ℤ)`. -/
theorem BoxEqualityILP.getD_toIntList_zero (P : BoxEqualityILP) :
    P.toIntList.getD 0 0 = (P.numEqs : ℤ) := by
  rfl

/-- Token `1` of `P.toIntList` equals `(P.numVars : ℤ)`. -/
theorem BoxEqualityILP.getD_toIntList_one (P : BoxEqualityILP) :
    P.toIntList.getD 1 0 = (P.numVars : ℤ) := by
  rfl

/-- Token `2 + i * (1 + P.numVars)` of `P.toIntList` equals `P.b i`. -/
theorem BoxEqualityILP.getD_toIntList_b (P : BoxEqualityILP) (i : Fin P.numEqs) :
    P.toIntList.getD (2 + i.val * (1 + P.numVars)) 0 = P.b i := by
  rw [BoxEqualityILP.toIntList_def,
    show 2 + i.val * (1 + P.numVars) = (i.val * (1 + P.numVars)).succ.succ by omega,
    List.getD_cons_succ, List.getD_cons_succ, List.append_assoc]
  have hlt : i.val * (1 + P.numVars) < ((List.finRange P.numEqs).flatMap fun r ↦
      P.b r :: (List.finRange P.numVars).map fun j ↦ P.A r j).length := by
    rw [length_eqRows_box]
    have hi : i.val + 1 ≤ P.numEqs := i.isLt
    calc i.val * (1 + P.numVars) < (i.val + 1) * (1 + P.numVars) := by nlinarith
      _ ≤ P.numEqs * (1 + P.numVars) := Nat.mul_le_mul_right _ hi
  rw [getD_append_left_lt _ _ 0 _ hlt]
  have hfm := getD_flatMap_fixed (List.finRange P.numEqs)
    (fun r ↦ P.b r :: (List.finRange P.numVars).map fun j ↦ P.A r j)
    (1 + P.numVars) (by intro r _; simp; omega) 0 i.val (by simp) 0 (by omega)
  rw [Nat.add_zero] at hfm
  rw [hfm]
  simp

/-- Token `2 + i * (1 + P.numVars) + 1 + j` of `P.toIntList` equals `P.A i j`. -/
theorem BoxEqualityILP.getD_toIntList_A (P : BoxEqualityILP)
    (i : Fin P.numEqs) (j : Fin P.numVars) :
    P.toIntList.getD (2 + i.val * (1 + P.numVars) + 1 + j.val) 0 = P.A i j := by
  rw [BoxEqualityILP.toIntList_def,
    show 2 + i.val * (1 + P.numVars) + 1 + j.val =
      (i.val * (1 + P.numVars) + (1 + j.val)).succ.succ by omega,
    List.getD_cons_succ, List.getD_cons_succ, List.append_assoc]
  have hlt : i.val * (1 + P.numVars) + (1 + j.val) < ((List.finRange P.numEqs).flatMap fun r ↦
      P.b r :: (List.finRange P.numVars).map fun c ↦ P.A r c).length := by
    rw [length_eqRows_box]
    have hi : i.val + 1 ≤ P.numEqs := i.isLt
    have hj : 1 + j.val < 1 + P.numVars := by omega
    calc i.val * (1 + P.numVars) + (1 + j.val) < (i.val + 1) * (1 + P.numVars) := by nlinarith
      _ ≤ P.numEqs * (1 + P.numVars) := Nat.mul_le_mul_right _ hi
  rw [getD_append_left_lt _ _ 0 _ hlt]
  have hfm := getD_flatMap_fixed (List.finRange P.numEqs)
    (fun r ↦ P.b r :: (List.finRange P.numVars).map fun c ↦ P.A r c)
    (1 + P.numVars) (by intro r _; simp; omega) 0 i.val (by simp) (1 + j.val) (by omega)
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at hfm
  rw [hfm, show 1 + j.val = j.val.succ from by omega, List.getD_cons_succ]
  simp [List.getD_eq_getElem?_getD, j.isLt]

/-- Token `2 + P.numEqs * (1 + P.numVars) + j` of `P.toIntList` equals `P.lb j`. -/
theorem BoxEqualityILP.getD_toIntList_lb (P : BoxEqualityILP) (j : Fin P.numVars) :
    P.toIntList.getD (2 + P.numEqs * (1 + P.numVars) + j.val) 0 = P.lb j := by
  rw [BoxEqualityILP.toIntList_def,
    show 2 + P.numEqs * (1 + P.numVars) + j.val =
      (P.numEqs * (1 + P.numVars) + j.val).succ.succ by omega,
    List.getD_cons_succ, List.getD_cons_succ]
  have hlt_lb : P.numEqs * (1 + P.numVars) + j.val <
      (((List.finRange P.numEqs).flatMap fun r ↦
          P.b r :: (List.finRange P.numVars).map fun c ↦ P.A r c) ++
        (List.finRange P.numVars).map P.lb).length := by
    rw [List.length_append, length_eqRows_box, List.length_map, List.length_finRange]
    exact Nat.add_lt_add_left j.isLt _
  rw [getD_append_left_lt _ _ 0 _ hlt_lb]
  rw [getD_append_right_le _ _ 0 _ (by rw [length_eqRows_box]; exact Nat.le_add_right _ _)]
  rw [length_eqRows_box, Nat.add_sub_cancel_left]
  simp [List.getD_eq_getElem?_getD, j.isLt]

/-- Token `2 + P.numEqs * (1 + P.numVars) + P.numVars + j` of `P.toIntList` equals `P.ub j`. -/
theorem BoxEqualityILP.getD_toIntList_ub (P : BoxEqualityILP) (j : Fin P.numVars) :
    P.toIntList.getD (2 + P.numEqs * (1 + P.numVars) + P.numVars + j.val) 0 = P.ub j := by
  rw [BoxEqualityILP.toIntList_def,
    show 2 + P.numEqs * (1 + P.numVars) + P.numVars + j.val =
      (P.numEqs * (1 + P.numVars) + P.numVars + j.val).succ.succ by omega,
    List.getD_cons_succ, List.getD_cons_succ]
  rw [getD_append_right_le _ _ 0 _ (by
    rw [List.length_append, length_eqRows_box, List.length_map, List.length_finRange]; omega)]
  rw [List.length_append, length_eqRows_box, List.length_map, List.length_finRange,
    show P.numEqs * (1 + P.numVars) + P.numVars + j.val -
      (P.numEqs * (1 + P.numVars) + P.numVars) = j.val by omega]
  simp [List.getD_eq_getElem?_getD, j.isLt]

/-- Canonical prefix-free binary encoding of `P : BoxEqualityILP`, defined as
`Computability.encodeBinaryIntList P.toIntList`. -/
def encodeBoxEqualityILP (P : BoxEqualityILP) : List Bool :=
  Computability.encodeBinaryIntList P.toIntList

/-- Definitional equality for `Optimization.encodeBoxEqualityILP`. -/
theorem encodeBoxEqualityILP_def (P : BoxEqualityILP) :
    encodeBoxEqualityILP P = Computability.encodeBinaryIntList P.toIntList := by
  rfl

private lemma flatMap_eq_of_len {α β : Type*} (xs : List α) (f g : α → List β) (k : ℕ)
    (hf : ∀ x ∈ xs, (f x).length = k) (hg : ∀ x ∈ xs, (g x).length = k)
    (heq : xs.flatMap f = xs.flatMap g) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => intro _ hx; cases hx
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

/-- `encodeBoxEqualityILP` is injective on all `BoxEqualityILP` instances, including degenerate
dimensions `numEqs = 0` or `numVars = 0`. -/
theorem encodeBoxEqualityILP_injective : Function.Injective encodeBoxEqualityILP := by
  intro P₁ P₂ h
  have hlist : P₁.toIntList = P₂.toIntList :=
    Computability.encodeBinaryIntList_injective h
  rcases P₁ with ⟨k₁, d₁, A₁, b₁, l₁, u₁⟩
  rcases P₂ with ⟨k₂, d₂, A₂, b₂, l₂, u₂⟩
  simp only [BoxEqualityILP.toIntList, List.cons.injEq, Nat.cast_inj] at hlist
  obtain ⟨rfl, rfl, hbody⟩ := hlist
  have hlen_rows1 :
      ((List.finRange k₁).flatMap fun i ↦
        b₁ i :: (List.finRange d₁).map fun j ↦ A₁ i j).length = k₁ * (1 + d₁) := by
    simp only [List.length_flatMap, List.length_cons, List.length_map, List.length_finRange]
    have hmap : List.map (fun _ : Fin k₁ ↦ d₁ + 1) (List.finRange k₁) =
        List.replicate k₁ (1 + d₁) := by
      rw [Nat.add_comm d₁ 1, List.map_const', List.length_finRange]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hlen_rows2 :
      ((List.finRange k₁).flatMap fun i ↦
        b₂ i :: (List.finRange d₁).map fun j ↦ A₂ i j).length = k₁ * (1 + d₁) := by
    simp only [List.length_flatMap, List.length_cons, List.length_map, List.length_finRange]
    have hmap : List.map (fun _ : Fin k₁ ↦ d₁ + 1) (List.finRange k₁) =
        List.replicate k₁ (1 + d₁) := by
      rw [Nat.add_comm d₁ 1, List.map_const', List.length_finRange]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  obtain ⟨hpref, hu⟩ := List.append_inj hbody (by simp [hlen_rows1, hlen_rows2])
  obtain ⟨hrows, hl⟩ := List.append_inj hpref (by simp [hlen_rows1, hlen_rows2])
  have hrow_eq := flatMap_eq_of_len (List.finRange k₁)
    (fun i ↦ b₁ i :: (List.finRange d₁).map fun j ↦ A₁ i j)
    (fun i ↦ b₂ i :: (List.finRange d₁).map fun j ↦ A₂ i j)
    (1 + d₁) (by intro _ _; simp; omega) (by intro _ _; simp; omega) hrows
  have hb : b₁ = b₂ := funext fun i ↦ (List.cons.inj (hrow_eq i (List.mem_finRange i))).1
  have hA : A₁ = A₂ := by
    ext i j
    have hmap := (List.cons.inj (hrow_eq i (List.mem_finRange i))).2
    exact List.map_eq_map_iff.mp hmap j (List.mem_finRange j)
  have hlb : l₁ = l₂ := funext fun j ↦ List.map_eq_map_iff.mp hl j (List.mem_finRange j)
  have hub : u₁ = u₂ := funext fun j ↦ List.map_eq_map_iff.mp hu j (List.mem_finRange j)
  subst hb hA hlb hub
  rfl

/-- Decision language of feasible box-constrained equality integer programs
`{P : BoxEqualityILP | P.IsFeasible}`. -/
def boxEqualityILPFeasibleLanguage : Set BoxEqualityILP :=
  {P | P.IsFeasible}

/-- Definitional equality for `Optimization.boxEqualityILPFeasibleLanguage`. -/
theorem boxEqualityILPFeasibleLanguage_def :
    boxEqualityILPFeasibleLanguage = {P | P.IsFeasible} := by
  rfl

/-- Membership in `Optimization.boxEqualityILPFeasibleLanguage` is `P.IsFeasible`. -/
@[simp, grind =]
theorem mem_boxEqualityILPFeasibleLanguage_iff {P : BoxEqualityILP} :
    P ∈ boxEqualityILPFeasibleLanguage ↔ P.IsFeasible := by
  rfl

end Optimization
