module

public import PaperLib.Combinatorics.Ramsey.RadoNumber
public import PaperLib.Combinatorics.Ramsey.PartitionRegular
public import PaperLib.Combinatorics.ExtremalGraphTheory.SchurNumbers

import Mathlib.Algebra.BigOperators.Fin

/-!
# Off-Diagonal Two-Color Rado Numbers and Linear Equation Systems

This module develops two-color off-diagonal Rado numbers `Combinatorics.offDiagRadoNumber` on
positive-integer intervals `{1, ..., n}`, diagonal reductions to classical two-color Rado numbers
`Combinatorics.radoNumber`, bundled integer linear equations `Combinatorics.LinearEquation` via
`Combinatorics.linearEqSolSet` and `Matrix.singleEqMatrix`, Schur's equation `x₁ + x₂ = x₃` and
its diagonal evaluation `R(x₁ + x₂ = x₃, x₁ + x₂ = x₃) = 5` from `Nat.schurNumber 2 = 5`, and
global coloring bridges on `ℕ → Fin 2`.

## Main declarations

- `Combinatorics.HasOffDiagMonoSolAt`, `Combinatorics.hasOffDiagMonoSolAt_def`,
  `Combinatorics.hasOffDiagMonoSolAt_iff`, `Combinatorics.HasOffDiagMonoSolAt.mono_nat`,
  `Combinatorics.HasOffDiagMonoSolAt.anti_left`, `Combinatorics.HasOffDiagMonoSolAt.anti_right`:
  finitary off-diagonal two-color monochromatic solution predicate on `{1, ..., n}` and its
  monotonicity properties.
- `Combinatorics.offDiagRadoNumber`, `Combinatorics.offDiagRadoNumber_def`,
  `Combinatorics.one_le_offDiagRadoNumber`, `Combinatorics.offDiagRadoNumber_le_iff`,
  `Combinatorics.lt_offDiagRadoNumber_iff`, `Combinatorics.offDiagRadoNumber_ne_top_iff`,
  `Combinatorics.offDiagRadoNumber_eq_top_iff`, `Combinatorics.offDiagRadoNumber_eq_coe_iff`,
  `Combinatorics.offDiagRadoNumber_eq_coe_iff_of_two_le`,
  `Combinatorics.offDiagRadoNumber_anti_left`, `Combinatorics.offDiagRadoNumber_anti_right`:
  off-diagonal two-color Rado number `R(S₀, S₁) ∈ ℕ∞`, threshold characterizations, and
  antitonicity.
- `Combinatorics.hasOffDiagMonoSolAt_self_iff`, `Combinatorics.offDiagRadoNumber_self`:
  diagonal reductions `HasOffDiagMonoSolAt S S n ↔ HasMonoSolAt S 2 n` and
  `offDiagRadoNumber S S = radoNumber S 2`.
- `Combinatorics.LinearEquation`, `Combinatorics.LinearEquation.solSet`,
  `Combinatorics.LinearEquation.solSet_def`, `Combinatorics.LinearEquation.mem_solSet_iff`,
  `Combinatorics.LinearEquation.toMatrix`, `Combinatorics.LinearEquation.toMatrix_def`,
  `Combinatorics.LinearEquation.toMatrix_apply`, `Combinatorics.schurLinearEq`,
  `Combinatorics.schurLinearEq_def`, `Combinatorics.schurLinearEq_coeffs`,
  `Combinatorics.schurLinearEq_rhs`, `Combinatorics.schurLinearEq_toMatrix`,
  `Combinatorics.hasMonoSolAt_schurLinearEq_iff`, `Combinatorics.radoNumber_schurLinearEq`,
  `Combinatorics.offDiagRadoNumber_schurLinearEq_eq_five`: bundled integer linear equations,
  matrix representation, and Schur's diagonal Rado evaluation.
- `Combinatorics.IsOffDiagColoring`, `Combinatorics.isOffDiagColoring_def`,
  `Combinatorics.isOffDiagColoring_iff`, `Combinatorics.hasOffDiagMonoSolAt_iff_forall_coloring`,
  `Combinatorics.lt_offDiagRadoNumber_of_not_coloring`,
  `Combinatorics.coe_add_one_le_offDiagRadoNumber`,
  `Combinatorics.offDiagRadoNumber_le_coe_of_contradiction`,
  `Combinatorics.offDiagRadoNumber_eq_top_of_forall_coloring`: global `ℕ → Fin 2` coloring
  equivalences and upper, lower, and infinite Rado number criteria.

## References

* Rajat Adak, Yash Bakshi, L. Sunil Chandran, Saraswati Girish Nanoti, *Off-diagonal Rado number
  for $x+y+c=z$ and $x+qy=z$*, arXiv:2602.23954 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### 1. Off-Diagonal Two-Color Rado Numbers on Positive-Integer Intervals -/

section OffDiagonalRadoNumbers

/-- Finitary off-diagonal two-color monochromatic solution predicate at threshold `n`: `1 ≤ n` and
every `2`-coloring `χ` of `{1, ..., n}` admits either a `0`-monochromatic tuple in
`{1, ..., n}^ι₀ ∩ S₀` or a `1`-monochromatic tuple in `{1, ..., n}^ι₁ ∩ S₁`. -/
def HasOffDiagMonoSolAt {ι₀ ι₁ : Type*}
    (S₀ : Set (ι₀ → ℕ+)) (S₁ : Set (ι₁ → ℕ+)) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ χ : {m : ℕ // 1 ≤ m ∧ m ≤ n} → Fin 2,
    (∃ x : ι₀ → {m : ℕ // 1 ≤ m ∧ m ≤ n}, toPNatVec x ∈ S₀ ∧ ∀ i : ι₀, χ (x i) = 0) ∨
    (∃ y : ι₁ → {m : ℕ // 1 ≤ m ∧ m ≤ n}, toPNatVec y ∈ S₁ ∧ ∀ j : ι₁, χ (y j) = 1)

/-- Definitional equality for `Combinatorics.HasOffDiagMonoSolAt`. -/
lemma hasOffDiagMonoSolAt_def {ι₀ ι₁ : Type*}
    (S₀ : Set (ι₀ → ℕ+)) (S₁ : Set (ι₁ → ℕ+)) (n : ℕ) :
    HasOffDiagMonoSolAt S₀ S₁ n =
      (1 ≤ n ∧ ∀ χ : {m : ℕ // 1 ≤ m ∧ m ≤ n} → Fin 2,
        (∃ x : ι₀ → {m : ℕ // 1 ≤ m ∧ m ≤ n}, toPNatVec x ∈ S₀ ∧ ∀ i : ι₀, χ (x i) = 0) ∨
        (∃ y : ι₁ → {m : ℕ // 1 ≤ m ∧ m ≤ n}, toPNatVec y ∈ S₁ ∧ ∀ j : ι₁, χ (y j) = 1)) := by
  rfl

/-- Unfolding equivalence for `Combinatorics.HasOffDiagMonoSolAt`. -/
lemma hasOffDiagMonoSolAt_iff {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)} {n : ℕ} :
    HasOffDiagMonoSolAt S₀ S₁ n ↔
      1 ≤ n ∧ ∀ χ : {m : ℕ // 1 ≤ m ∧ m ≤ n} → Fin 2,
        (∃ x : ι₀ → {m : ℕ // 1 ≤ m ∧ m ≤ n}, toPNatVec x ∈ S₀ ∧ ∀ i : ι₀, χ (x i) = 0) ∨
        (∃ y : ι₁ → {m : ℕ // 1 ≤ m ∧ m ≤ n}, toPNatVec y ∈ S₁ ∧ ∀ j : ι₁, χ (y j) = 1) := by
  rfl

/-- Upward monotonicity of `Combinatorics.HasOffDiagMonoSolAt` in the interval endpoint `n`. -/
theorem HasOffDiagMonoSolAt.mono_nat {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)} {m n : ℕ}
    (hmn : m ≤ n) (hm : HasOffDiagMonoSolAt S₀ S₁ m) :
    HasOffDiagMonoSolAt S₀ S₁ n := by
  rw [hasOffDiagMonoSolAt_iff] at hm ⊢
  refine ⟨hm.1.trans hmn, fun χ ↦ ?_⟩
  rcases hm.2 fun k ↦ χ ⟨k.val, k.property.1, k.property.2.trans hmn⟩ with
      ⟨x, hxS, hx0⟩ | ⟨y, hyS, hy1⟩
  · refine Or.inl ⟨fun i ↦ ⟨(x i).val, (x i).property.1, (x i).property.2.trans hmn⟩, ?_, hx0⟩
    have heq : toPNatVec (fun i ↦ (⟨(x i).val, (x i).property.1, (x i).property.2.trans hmn⟩ :
        {k : ℕ // 1 ≤ k ∧ k ≤ n})) = toPNatVec x := by
      ext i
      exact PNat.eq (by simp [coe_toPNatVec_apply])
    rwa [heq]
  · refine Or.inr ⟨fun j ↦ ⟨(y j).val, (y j).property.1, (y j).property.2.trans hmn⟩, ?_, hy1⟩
    have heq : toPNatVec (fun j ↦ (⟨(y j).val, (y j).property.1, (y j).property.2.trans hmn⟩ :
        {k : ℕ // 1 ≤ k ∧ k ≤ n})) = toPNatVec y := by
      ext j
      exact PNat.eq (by simp [coe_toPNatVec_apply])
    rwa [heq]

/-- Enlarging the left solution set `S₀ ⊆ T₀` preserves `Combinatorics.HasOffDiagMonoSolAt`. -/
theorem HasOffDiagMonoSolAt.anti_left {ι₀ ι₁ : Type*}
    {S₀ T₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)} {n : ℕ}
    (hST : S₀ ⊆ T₀) (h : HasOffDiagMonoSolAt S₀ S₁ n) :
    HasOffDiagMonoSolAt T₀ S₁ n := by
  rw [hasOffDiagMonoSolAt_iff] at h ⊢
  refine ⟨h.1, fun χ ↦ ?_⟩
  rcases h.2 χ with ⟨x, hxS, hx0⟩ | ⟨y, hyS, hy1⟩
  · exact Or.inl ⟨x, hST hxS, hx0⟩
  · exact Or.inr ⟨y, hyS, hy1⟩

/-- Enlarging the right solution set `S₁ ⊆ T₁` preserves `Combinatorics.HasOffDiagMonoSolAt`. -/
theorem HasOffDiagMonoSolAt.anti_right {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ T₁ : Set (ι₁ → ℕ+)} {n : ℕ}
    (hST : S₁ ⊆ T₁) (h : HasOffDiagMonoSolAt S₀ S₁ n) :
    HasOffDiagMonoSolAt S₀ T₁ n := by
  rw [hasOffDiagMonoSolAt_iff] at h ⊢
  refine ⟨h.1, fun χ ↦ ?_⟩
  rcases h.2 χ with ⟨x, hxS, hx0⟩ | ⟨y, hyS, hy1⟩
  · exact Or.inl ⟨x, hxS, hx0⟩
  · exact Or.inr ⟨y, hST hyS, hy1⟩

/-- Two-color off-diagonal Rado number `R(S₀, S₁) ∈ ℕ∞`, defined as the smallest `n ≥ 1` such that
every `2`-coloring of `{1, ..., n}` admits either a `0`-monochromatic solution in `S₀` or a
`1`-monochromatic solution in `S₁`, or `⊤` if no such `n` exists. -/
noncomputable def offDiagRadoNumber {ι₀ ι₁ : Type*}
    (S₀ : Set (ι₀ → ℕ+)) (S₁ : Set (ι₁ → ℕ+)) : ℕ∞ :=
  sInf {z : ℕ∞ | ∃ n : ℕ, HasOffDiagMonoSolAt S₀ S₁ n ∧ z = (n : ℕ∞)}

/-- Definitional equality for `Combinatorics.offDiagRadoNumber`. -/
lemma offDiagRadoNumber_def {ι₀ ι₁ : Type*}
    (S₀ : Set (ι₀ → ℕ+)) (S₁ : Set (ι₁ → ℕ+)) :
    offDiagRadoNumber S₀ S₁ =
      sInf {z : ℕ∞ | ∃ n : ℕ, HasOffDiagMonoSolAt S₀ S₁ n ∧ z = (n : ℕ∞)} := by
  rfl

/-- Every off-diagonal Rado number in `ℕ∞` is at least `1`. -/
theorem one_le_offDiagRadoNumber {ι₀ ι₁ : Type*}
    (S₀ : Set (ι₀ → ℕ+)) (S₁ : Set (ι₁ → ℕ+)) :
    (1 : ℕ∞) ≤ offDiagRadoNumber S₀ S₁ := by
  rw [offDiagRadoNumber_def, le_sInf_iff]
  rintro _ ⟨n, hn, rfl⟩
  exact Nat.one_le_cast.mpr (hasOffDiagMonoSolAt_iff.mp hn).1

/-- Upper-bound characterization `offDiagRadoNumber S₀ S₁ ≤ n ↔ HasOffDiagMonoSolAt S₀ S₁ n`. -/
theorem offDiagRadoNumber_le_iff {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)} {n : ℕ} :
    offDiagRadoNumber S₀ S₁ ≤ (n : ℕ∞) ↔ HasOffDiagMonoSolAt S₀ S₁ n := by
  constructor
  · intro hle
    by_contra hnot
    have hgt : ((n + 1 : ℕ) : ℕ∞) ≤ offDiagRadoNumber S₀ S₁ := by
      rw [offDiagRadoNumber_def, le_sInf_iff]
      rintro _ ⟨m, hm, rfl⟩
      exact Nat.cast_le.mpr (Nat.lt_of_not_ge fun hmn ↦ hnot (hm.mono_nat hmn))
    have : (n + 1 : ℕ) ≤ n := Nat.cast_le.mp (hgt.trans hle)
    omega
  · intro hn
    rw [offDiagRadoNumber_def]
    exact sInf_le ⟨n, hn, rfl⟩

/-- Strict lower-bound characterization
`n < offDiagRadoNumber S₀ S₁ ↔ ¬ HasOffDiagMonoSolAt S₀ S₁ n`. -/
theorem lt_offDiagRadoNumber_iff {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)} {n : ℕ} :
    (n : ℕ∞) < offDiagRadoNumber S₀ S₁ ↔ ¬ HasOffDiagMonoSolAt S₀ S₁ n := by
  rw [← not_le, offDiagRadoNumber_le_iff]

/-- Finiteness characterization
`offDiagRadoNumber S₀ S₁ ≠ ⊤ ↔ ∃ n, HasOffDiagMonoSolAt S₀ S₁ n`. -/
theorem offDiagRadoNumber_ne_top_iff {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)} :
    offDiagRadoNumber S₀ S₁ ≠ ⊤ ↔ ∃ n : ℕ, HasOffDiagMonoSolAt S₀ S₁ n := by
  rw [offDiagRadoNumber_def, ne_eq, sInf_eq_top]
  simp

/-- Infiniteness characterization
`offDiagRadoNumber S₀ S₁ = ⊤ ↔ ∀ n, ¬ HasOffDiagMonoSolAt S₀ S₁ n`. -/
theorem offDiagRadoNumber_eq_top_iff {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)} :
    offDiagRadoNumber S₀ S₁ = ⊤ ↔ ∀ n : ℕ, ¬ HasOffDiagMonoSolAt S₀ S₁ n := by
  rw [← not_iff_not, not_forall_not]
  exact offDiagRadoNumber_ne_top_iff

/-- Exact integer-value characterization of `offDiagRadoNumber S₀ S₁ = n`. -/
theorem offDiagRadoNumber_eq_coe_iff {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)} {n : ℕ} :
    offDiagRadoNumber S₀ S₁ = (n : ℕ∞) ↔
      HasOffDiagMonoSolAt S₀ S₁ n ∧ ∀ m < n, ¬ HasOffDiagMonoSolAt S₀ S₁ m := by
  constructor
  · intro heq
    refine ⟨offDiagRadoNumber_le_iff.mp (le_of_eq heq),
      fun m hm ↦ lt_offDiagRadoNumber_iff.mp ?_⟩
    rw [heq]
    exact Nat.cast_lt.mpr hm
  · rintro ⟨hn, hmin⟩
    apply le_antisymm (offDiagRadoNumber_le_iff.mpr hn)
    rw [offDiagRadoNumber_def, le_sInf_iff]
    rintro _ ⟨m, hm, rfl⟩
    exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦ hmin m hlt hm)

/-- Two-point characterization `offDiagRadoNumber S₀ S₁ = n` for `2 ≤ n` via `n` and `n - 1`. -/
theorem offDiagRadoNumber_eq_coe_iff_of_two_le {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)} {n : ℕ} (hn : 2 ≤ n) :
    offDiagRadoNumber S₀ S₁ = (n : ℕ∞) ↔
      HasOffDiagMonoSolAt S₀ S₁ n ∧ ¬ HasOffDiagMonoSolAt S₀ S₁ (n - 1) := by
  rw [offDiagRadoNumber_eq_coe_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h (n - 1) (by omega), fun h m hm hmono ↦ ?_⟩
  exact h (hmono.mono_nat (by omega))

/-- Enlarging the left solution set `S₀ ⊆ T₀` decreases or preserves `offDiagRadoNumber`. -/
theorem offDiagRadoNumber_anti_left {ι₀ ι₁ : Type*}
    {S₀ T₀ : Set (ι₀ → ℕ+)} (hST : S₀ ⊆ T₀) (S₁ : Set (ι₁ → ℕ+)) :
    offDiagRadoNumber T₀ S₁ ≤ offDiagRadoNumber S₀ S₁ := by
  conv_rhs => rw [offDiagRadoNumber_def]
  rw [le_sInf_iff]
  rintro _ ⟨n, hn, rfl⟩
  exact offDiagRadoNumber_le_iff.mpr (hn.anti_left hST)

/-- Enlarging the right solution set `S₁ ⊆ T₁` decreases or preserves `offDiagRadoNumber`. -/
theorem offDiagRadoNumber_anti_right {ι₀ ι₁ : Type*}
    (S₀ : Set (ι₀ → ℕ+)) {S₁ T₁ : Set (ι₁ → ℕ+)} (hST : S₁ ⊆ T₁) :
    offDiagRadoNumber S₀ T₁ ≤ offDiagRadoNumber S₀ S₁ := by
  conv_rhs => rw [offDiagRadoNumber_def]
  rw [le_sInf_iff]
  rintro _ ⟨n, hn, rfl⟩
  exact offDiagRadoNumber_le_iff.mpr (hn.anti_right hST)

end OffDiagonalRadoNumbers

/-! ### 2. Diagonal Reductions to Classical Two-Color Rado Numbers -/

section DiagonalReduction

/-- On identical systems `S`, `HasOffDiagMonoSolAt S S n` coincides with `HasMonoSolAt S 2 n`. -/
theorem hasOffDiagMonoSolAt_self_iff {ι : Type*} (S : Set (ι → ℕ+)) (n : ℕ) :
    HasOffDiagMonoSolAt S S n ↔ HasMonoSolAt S 2 n := by
  rw [hasOffDiagMonoSolAt_iff, hasMonoSolAt_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun χ ↦ ?_
  constructor
  · rintro (⟨x, hxS, hx0⟩ | ⟨y, hyS, hy1⟩)
    · exact ⟨x, hxS, isMonoTuple_iff.mpr ⟨0, hx0⟩⟩
    · exact ⟨y, hyS, isMonoTuple_iff.mpr ⟨1, hy1⟩⟩
  · rintro ⟨x, hxS, hmono⟩
    obtain ⟨c, hc⟩ := isMonoTuple_iff.mp hmono
    fin_cases c
    · exact Or.inl ⟨x, hxS, hc⟩
    · exact Or.inr ⟨x, hxS, hc⟩

/-- Diagonal reduction: `offDiagRadoNumber S S = radoNumber S 2`. -/
theorem offDiagRadoNumber_self {ι : Type*} (S : Set (ι → ℕ+)) :
    offDiagRadoNumber S S = radoNumber S 2 := by
  simp only [offDiagRadoNumber_def, radoNumber_def, hasOffDiagMonoSolAt_self_iff]

end DiagonalReduction

/-! ### 3. Integer Linear Equations and Schur's Equation -/

section LinearEquations

/-- A single linear equation `∑ i, coeffs i * x i = rhs` with integer coefficients over variables
indexed by `ι`. -/
@[ext]
structure LinearEquation (ι : Type*) where
  /-- Integer coefficients `coeffs : ι → ℤ`. -/
  coeffs : ι → ℤ
  /-- Integer right-hand side `rhs : ℤ`. -/
  rhs : ℤ

/-- Positive-integer solution set of a `Combinatorics.LinearEquation`. -/
def LinearEquation.solSet {ι : Type*} [Fintype ι] (E : LinearEquation ι) : Set (ι → ℕ+) :=
  linearEqSolSet E.coeffs E.rhs

/-- Definitional equality for `Combinatorics.LinearEquation.solSet`. -/
lemma LinearEquation.solSet_def {ι : Type*} [Fintype ι] (E : LinearEquation ι) :
    E.solSet = linearEqSolSet E.coeffs E.rhs := by
  rfl

/-- Membership characterization for `Combinatorics.LinearEquation.solSet`. -/
@[simp, grind =]
lemma LinearEquation.mem_solSet_iff {ι : Type*} [Fintype ι]
    {E : LinearEquation ι} {x : ι → ℕ+} :
    x ∈ E.solSet ↔ ∑ i : ι, E.coeffs i * ((x i : ℕ) : ℤ) = E.rhs := by
  rw [LinearEquation.solSet_def, mem_linearEqSolSet_iff]

/-- Homogeneous `1 × ι` coefficient matrix `Matrix.singleEqMatrix E.coeffs` attached to `E`. -/
def LinearEquation.toMatrix {ι : Type*} (E : LinearEquation ι) : Matrix Unit ι ℤ :=
  Matrix.singleEqMatrix E.coeffs

/-- Definitional equality for `Combinatorics.LinearEquation.toMatrix`. -/
lemma LinearEquation.toMatrix_def {ι : Type*} (E : LinearEquation ι) :
    E.toMatrix = Matrix.singleEqMatrix E.coeffs := by
  rfl

/-- Entry evaluation of `E.toMatrix` at `(u, i)`. -/
@[simp, grind =]
lemma LinearEquation.toMatrix_apply {ι : Type*} (E : LinearEquation ι) (u : Unit) (i : ι) :
    E.toMatrix u i = E.coeffs i := by
  rw [LinearEquation.toMatrix_def, Matrix.singleEqMatrix_apply]

/-- Schur's linear equation `x₁ + x₂ - x₃ = 0` (`x₁ + x₂ = x₃`) in `Fin 3`. -/
def schurLinearEq : LinearEquation (Fin 3) :=
  ⟨![1, 1, -1], 0⟩

/-- Definitional equality for `Combinatorics.schurLinearEq`. -/
lemma schurLinearEq_def : schurLinearEq = ⟨![1, 1, -1], 0⟩ := by
  rfl

/-- Coefficient vector of `Combinatorics.schurLinearEq`. -/
@[simp]
lemma schurLinearEq_coeffs : schurLinearEq.coeffs = ![1, 1, -1] := by
  rfl

/-- Right-hand side of `Combinatorics.schurLinearEq`. -/
@[simp]
lemma schurLinearEq_rhs : schurLinearEq.rhs = 0 := by
  rfl

/-- Matrix identification `schurLinearEq.toMatrix = Matrix.schurMatrix ℤ`. -/
theorem schurLinearEq_toMatrix : schurLinearEq.toMatrix = Matrix.schurMatrix ℤ := by
  rw [LinearEquation.toMatrix_def, schurLinearEq_coeffs, Matrix.schurMatrix_def]

private lemma mem_schurLinearEq_solSet_iff {x : Fin 3 → ℕ+} :
    x ∈ schurLinearEq.solSet ↔ (x 0 : ℕ) + (x 1 : ℕ) = (x 2 : ℕ) := by
  rw [LinearEquation.mem_solSet_iff, schurLinearEq_coeffs, schurLinearEq_rhs, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, one_mul, neg_mul]
  omega

/-- Equivalence between `HasMonoSolAt schurLinearEq.solSet r n` and `Nat.IsSchurRamsey n r`. -/
theorem hasMonoSolAt_schurLinearEq_iff {r n : ℕ} :
    HasMonoSolAt schurLinearEq.solSet r n ↔ Nat.IsSchurRamsey n r := by
  rw [hasMonoSolAt_iff, Nat.isSchurRamsey_iff]
  constructor
  · rintro ⟨hn, hmono⟩
    refine ⟨hn, fun c ↦ ?_⟩
    obtain ⟨x, hxS, hxc⟩ := hmono fun m ↦ c m.val
    obtain ⟨col, hcol⟩ := isMonoTuple_iff.mp hxc
    have hsum : (x 0).val + (x 1).val = (x 2).val := by
      simpa [coe_toPNatVec_apply] using mem_schurLinearEq_solSet_iff.mp hxS
    exact ⟨(x 0).val, (x 1).val, (x 2).val,
      Finset.mem_Icc.mpr (x 0).property, Finset.mem_Icc.mpr (x 1).property,
      Finset.mem_Icc.mpr (x 2).property,
      hsum, (hcol 0).trans (hcol 1).symm, (hcol 1).trans (hcol 2).symm⟩
  · rintro ⟨hn, hschur⟩
    refine ⟨hn, fun χ ↦ ?_⟩
    let c : ℕ → Fin r := fun m ↦ if hm : 1 ≤ m ∧ m ≤ n then χ ⟨m, hm⟩ else χ ⟨1, le_rfl, hn⟩
    obtain ⟨a, b, d, ha, hb, hd, habd, hca, hcb⟩ := hschur c
    rw [Finset.mem_Icc] at ha hb hd
    let x : Fin 3 → {m : ℕ // 1 ≤ m ∧ m ≤ n} := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩]
    refine ⟨x, ?_, isMonoTuple_iff.mpr ⟨c a, fun i ↦ ?_⟩⟩
    · rw [mem_schurLinearEq_solSet_iff]
      simpa [x, coe_toPNatVec_apply] using habd
    · fin_cases i
      · change χ ⟨a, ha⟩ = c a
        simp [c, ha]
      · change χ ⟨b, hb⟩ = c a
        simpa [c, hb] using hca.symm
      · change χ ⟨d, hd⟩ = c a
        simpa [c, hd] using (hca.trans hcb).symm

/-- Exact evaluation `radoNumber schurLinearEq.solSet r = (Nat.schurNumber r : ℕ∞)`. -/
theorem radoNumber_schurLinearEq (r : ℕ) :
    radoNumber schurLinearEq.solSet r = (Nat.schurNumber r : ℕ∞) := by
  refine radoNumber_eq_coe_iff.mpr
    ⟨hasMonoSolAt_schurLinearEq_iff.mpr (Nat.isSchurRamsey_schurNumber r), fun m hm ↦ ?_⟩
  rw [hasMonoSolAt_schurLinearEq_iff]
  exact Nat.lt_schurNumber_iff.mp hm

/-- Diagonal two-color off-diagonal Rado number of Schur's equation:
`offDiagRadoNumber schurLinearEq.solSet schurLinearEq.solSet = 5`. -/
theorem offDiagRadoNumber_schurLinearEq_eq_five :
    offDiagRadoNumber schurLinearEq.solSet schurLinearEq.solSet = 5 := by
  rw [offDiagRadoNumber_self, radoNumber_schurLinearEq, Nat.schurNumber_two]
  norm_num

end LinearEquations

/-! ### 4. Global Coloring Bridges on `ℕ → Fin 2` -/

section GlobalColoringBridges

/-- Monochromatic-solution predicate for a global coloring `χ : ℕ → Fin 2` up to threshold `N`:
holds when either `S₀` admits a `0`-monochromatic solution in `{1, ..., N}^ι₀` or `S₁` admits a
`1`-monochromatic solution in `{1, ..., N}^ι₁` (its negation asserts avoidance). -/
def IsOffDiagColoring {ι₀ ι₁ : Type*}
    (S₀ : Set (ι₀ → ℕ+)) (S₁ : Set (ι₁ → ℕ+)) (N : ℕ) (χ : ℕ → Fin 2) : Prop :=
  (∃ x : ι₀ → ℕ+, (∀ i : ι₀, (x i : ℕ) ≤ N) ∧ (∀ i : ι₀, χ (x i : ℕ) = 0) ∧ x ∈ S₀) ∨
  (∃ y : ι₁ → ℕ+, (∀ j : ι₁, (y j : ℕ) ≤ N) ∧ (∀ j : ι₁, χ (y j : ℕ) = 1) ∧ y ∈ S₁)

/-- Definitional equality for `Combinatorics.IsOffDiagColoring`. -/
lemma isOffDiagColoring_def {ι₀ ι₁ : Type*}
    (S₀ : Set (ι₀ → ℕ+)) (S₁ : Set (ι₁ → ℕ+)) (N : ℕ) (χ : ℕ → Fin 2) :
    IsOffDiagColoring S₀ S₁ N χ =
      ((∃ x : ι₀ → ℕ+, (∀ i : ι₀, (x i : ℕ) ≤ N) ∧ (∀ i : ι₀, χ (x i : ℕ) = 0) ∧ x ∈ S₀) ∨
       (∃ y : ι₁ → ℕ+, (∀ j : ι₁, (y j : ℕ) ≤ N) ∧ (∀ j : ι₁, χ (y j : ℕ) = 1) ∧ y ∈ S₁)) := by
  rfl

/-- Unfolding equivalence for `Combinatorics.IsOffDiagColoring`. -/
lemma isOffDiagColoring_iff {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)} {N : ℕ} {χ : ℕ → Fin 2} :
    IsOffDiagColoring S₀ S₁ N χ ↔
      (∃ x : ι₀ → ℕ+, (∀ i : ι₀, (x i : ℕ) ≤ N) ∧ (∀ i : ι₀, χ (x i : ℕ) = 0) ∧ x ∈ S₀) ∨
      (∃ y : ι₁ → ℕ+, (∀ j : ι₁, (y j : ℕ) ≤ N) ∧ (∀ j : ι₁, χ (y j : ℕ) = 1) ∧ y ∈ S₁) := by
  rfl

/-- Equivalence between `HasOffDiagMonoSolAt S₀ S₁ N` and universal validity of
`IsOffDiagColoring S₀ S₁ N χ` across all global colorings `χ : ℕ → Fin 2` when `1 ≤ N`. -/
theorem hasOffDiagMonoSolAt_iff_forall_coloring {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)} {N : ℕ} :
    HasOffDiagMonoSolAt S₀ S₁ N ↔
      1 ≤ N ∧ ∀ χ : ℕ → Fin 2, IsOffDiagColoring S₀ S₁ N χ := by
  rw [hasOffDiagMonoSolAt_iff]
  refine and_congr_right fun _ ↦ ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
  · rcases h fun m ↦ χ m.val with ⟨x, hxS, hx0⟩ | ⟨y, hyS, hy1⟩
    · exact Or.inl ⟨toPNatVec x,
        fun i ↦ by simpa [coe_toPNatVec_apply] using (x i).property.2,
        fun i ↦ by simpa [coe_toPNatVec_apply] using hx0 i, hxS⟩
    · exact Or.inr ⟨toPNatVec y,
        fun j ↦ by simpa [coe_toPNatVec_apply] using (y j).property.2,
        fun j ↦ by simpa [coe_toPNatVec_apply] using hy1 j, hyS⟩
  · let χ' : ℕ → Fin 2 := fun m ↦ if hm : 1 ≤ m ∧ m ≤ N then χ ⟨m, hm⟩ else 0
    rcases h χ' with ⟨x, hxN, hx0, hxS⟩ | ⟨y, hyN, hy1, hyS⟩
    · let x' : ι₀ → {m : ℕ // 1 ≤ m ∧ m ≤ N} := fun i ↦ ⟨(x i : ℕ), (x i).pos, hxN i⟩
      have hx' : toPNatVec x' = x := by
        ext i
        exact PNat.eq (coe_toPNatVec_apply x' i)
      refine Or.inl ⟨x', hx' ▸ hxS, fun i ↦ ?_⟩
      have hmem : 1 ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ N := ⟨(x i).pos, hxN i⟩
      simpa [χ', x', hmem] using hx0 i
    · let y' : ι₁ → {m : ℕ // 1 ≤ m ∧ m ≤ N} := fun j ↦ ⟨(y j : ℕ), (y j).pos, hyN j⟩
      have hy' : toPNatVec y' = y := by
        ext j
        exact PNat.eq (coe_toPNatVec_apply y' j)
      refine Or.inr ⟨y', hy' ▸ hyS, fun j ↦ ?_⟩
      have hmem : 1 ≤ (y j : ℕ) ∧ (y j : ℕ) ≤ N := ⟨(y j).pos, hyN j⟩
      simpa [χ', y', hmem] using hy1 j

/-- Strict lower-bound criterion: any global coloring `χ : ℕ → Fin 2` failing
`IsOffDiagColoring S₀ S₁ N χ` witnesses `(N : ℕ∞) < offDiagRadoNumber S₀ S₁`. -/
theorem lt_offDiagRadoNumber_of_not_coloring {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)} {N : ℕ} {χ : ℕ → Fin 2}
    (hχ : ¬ IsOffDiagColoring S₀ S₁ N χ) :
    (N : ℕ∞) < offDiagRadoNumber S₀ S₁ := by
  rw [lt_offDiagRadoNumber_iff, hasOffDiagMonoSolAt_iff_forall_coloring]
  exact fun ⟨_, hall⟩ ↦ hχ (hall χ)

/-- Inclusive lower-bound criterion: any global coloring `χ : ℕ → Fin 2` failing
`IsOffDiagColoring S₀ S₁ N χ` witnesses `((N + 1 : ℕ) : ℕ∞) ≤ offDiagRadoNumber S₀ S₁`. -/
theorem coe_add_one_le_offDiagRadoNumber {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)} {N : ℕ} {χ : ℕ → Fin 2}
    (hχ : ¬ IsOffDiagColoring S₀ S₁ N χ) :
    ((N + 1 : ℕ) : ℕ∞) ≤ offDiagRadoNumber S₀ S₁ :=
  Order.add_one_le_of_lt (lt_offDiagRadoNumber_of_not_coloring hχ)

/-- Contradiction upper-bound criterion: if `1 ≤ N` and assuming `¬ IsOffDiagColoring S₀ S₁ N χ`
yields `False` for every `χ : ℕ → Fin 2`, then `offDiagRadoNumber S₀ S₁ ≤ (N : ℕ∞)`. -/
theorem offDiagRadoNumber_le_coe_of_contradiction {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)} {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ χ : ℕ → Fin 2, ¬ IsOffDiagColoring S₀ S₁ N χ → False) :
    offDiagRadoNumber S₀ S₁ ≤ (N : ℕ∞) := by
  rw [offDiagRadoNumber_le_iff, hasOffDiagMonoSolAt_iff_forall_coloring]
  exact ⟨hN, fun χ ↦ by_contra (h χ)⟩

/-- Infiniteness criterion: if every `N ≥ 1` admits a global coloring `χ : ℕ → Fin 2` failing
`IsOffDiagColoring S₀ S₁ N χ`, then `offDiagRadoNumber S₀ S₁ = ⊤`. -/
theorem offDiagRadoNumber_eq_top_of_forall_coloring {ι₀ ι₁ : Type*}
    {S₀ : Set (ι₀ → ℕ+)} {S₁ : Set (ι₁ → ℕ+)}
    (h : ∀ N : ℕ, 1 ≤ N → ∃ χ : ℕ → Fin 2, ¬ IsOffDiagColoring S₀ S₁ N χ) :
    offDiagRadoNumber S₀ S₁ = ⊤ := by
  rw [offDiagRadoNumber_eq_top_iff]
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact fun h0 ↦ absurd (hasOffDiagMonoSolAt_iff.mp h0).1 (by decide)
  · obtain ⟨χ, hχ⟩ := h n hn
    rw [hasOffDiagMonoSolAt_iff_forall_coloring]
    exact fun ⟨_, hall⟩ ↦ hχ (hall χ)

end GlobalColoringBridges

end Combinatorics
