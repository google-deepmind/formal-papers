module

public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quadratic Unconstrained Binary Optimization, Slack Reductions, and Ising Expansions

Domain-agnostic optimization infrastructure for Quadratic Unconstrained Binary Optimization
(QUBO), Mixed-Binary Optimization (MBO), binary-ancilla integer encodings, inequality-to-equality
slack reductions, exact quadratic penalty theory, and the general QUBO-plus-slack Ising spin
expansion, built on `PaperLib.UnitCommitment.IsBinaryVec` and canonical `Mathlib` carriers
(`Matrix`, `dotProduct`, `Matrix.mulVec`, `Matrix.IsSymm`, `Equiv`, and `Fintype`).

## Main declarations

- **Binary-vector API** (`PaperLib.UnitCommitment`): `isBinaryVec_zero`, `isBinaryVec_one`,
  `IsBinaryVec.nonneg`, `IsBinaryVec.le_one`, `IsBinaryVec.sq_eq`, `IsBinaryVec.one_sub`,
  `isBinaryVec_iff_mul_one_sub_eq_zero`, `isBinaryVec_iff_sq_eq`.
- **Ising spins, binary–Ising bijection, and binary-ancilla encoding** (`Optimization.Qubo`):
  `IsIsingSpinVec`, `isIsingSpinVec_iff_sq_eq_one`, `isingToBinary`, `binaryToIsing`,
  `isingBinaryEquiv`, `isBinaryVec_isingToBinary_iff`, `isIsingSpinVec_binaryToIsing_iff`,
  `binaryAncillaVal`, `binaryAncillaOfNat`, `exists_isBinaryVec_binaryAncillaVal_eq_iff`.
- **QUBO and Mixed-Binary Optimization**: `quboObj`, `quboObj_zero`, `quboObj_eq_sum`,
  `IsQUBOMinSol`, `exists_isQUBOMinSol`, `mboObj`, `IsMBOMinSol`, `IsMBOMinSol.isQUBOMinSol`,
  `isMBOMinSol_singleton_iff`.
- **Slack reductions and exact quadratic penalty theory**: `IsThresholdFeasible`, `slackResidual`,
  `canonicalSlack`, `IsSlackEquality`, `IsUniformSlackEquality`,
  `isSlackEquality_iff_eq_canonicalSlack`, `existsUnique_isSlackEquality`,
  `isThresholdFeasible_iff_existsUnique_nonneg_isSlackEquality`,
  `isThresholdFeasible_iff_exists_nonneg_isSlackEquality`,
  `exists_nonneg_isUniformSlackEquality_iff`, `cardinalitySlackPenalty`,
  `directCardinalityPenalty`, `slackPenaltySq`, `scalarSlackPenalty`, `vectorSlackPenalty`,
  `exists_nonneg_cardinalitySlackPenalty_eq_zero_iff`, `directCardinalityPenalty_eq_zero_iff`,
  `slackPenaltySq_eq_zero_iff`, `scalarSlackPenalty_eq_zero_iff`,
  `vectorSlackPenalty_eq_zero_iff`, `sum_max_zero_sub_sq_le_slackPenaltySq`,
  `slackPenaltySq_max_zero_sub`, `isSlackEquality_of_penalized_le`.
- **QUBO + slack-penalty Ising spin expansion**: `isingZZTerm`, `isingZFieldCoeff`,
  `isingZFieldTerm`, `isingZSqTerm`, `isingConstTerm`, `isingThreeTermConst`,
  `quboObj_add_vectorSlackPenalty_isingToBinary`,
  `quboObj_add_vectorSlackPenalty_isingToBinary_of_isIsingSpinVec`,
  `quboObj_isingToBinary`, `isQUBOMinSol_isingToBinary_iff`.

## References

* Amit Verma, Mark Lewis, *Variable Reduction For Quadratic Unconstrained Binary Optimization*,
  arXiv:2105.07032 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

/-! ### Supplementary algebraic API for `PaperLib.UnitCommitment.IsBinaryVec` -/

namespace PaperLib.UnitCommitment

section BinaryVecExtra

variable {ι R : Type*}

/-- The zero vector is binary. -/
theorem isBinaryVec_zero [Zero R] [One R] : IsBinaryVec (0 : ι → R) :=
  (isBinaryVec_iff _).mpr fun _ ↦ Or.inl rfl

/-- The all-ones vector is binary. -/
theorem isBinaryVec_one [Zero R] [One R] : IsBinaryVec (1 : ι → R) :=
  (isBinaryVec_iff _).mpr fun _ ↦ Or.inr rfl

/-- Every coordinate of a binary vector is nonnegative. -/
theorem IsBinaryVec.nonneg [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    {x : ι → R} (hx : IsBinaryVec x) (i : ι) : 0 ≤ x i :=
  ((isUnitBoxVec_iff x).mp hx.isUnitBoxVec i).1

/-- Every coordinate of a binary vector is at most `1`. -/
theorem IsBinaryVec.le_one [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    {x : ι → R} (hx : IsBinaryVec x) (i : ι) : x i ≤ 1 :=
  ((isUnitBoxVec_iff x).mp hx.isUnitBoxVec i).2

/-- Every coordinate of a binary vector satisfies `x i ^ 2 = x i`. -/
theorem IsBinaryVec.sq_eq [MonoidWithZero R]
    {x : ι → R} (hx : IsBinaryVec x) (i : ι) : x i ^ 2 = x i := by
  rcases (isBinaryVec_iff x).mp hx i with h0 | h1
  · rw [h0, sq, mul_zero]
  · rw [h1, one_pow]

/-- The entrywise complement `1 - x` of a binary vector `x` is binary. -/
theorem IsBinaryVec.one_sub [AddGroupWithOne R]
    {x : ι → R} (hx : IsBinaryVec x) : IsBinaryVec (1 - x) :=
  (isBinaryVec_iff _).mpr fun i ↦ by
    rcases (isBinaryVec_iff x).mp hx i with h0 | h1
    · right; simp [h0]
    · left; simp [h1]

/-- Over a ring without zero divisors, `x` is binary iff `x i * (1 - x i) = 0` for all `i`. -/
theorem isBinaryVec_iff_mul_one_sub_eq_zero [Ring R] [NoZeroDivisors R] {x : ι → R} :
    IsBinaryVec x ↔ ∀ i, x i * (1 - x i) = 0 := by
  rw [isBinaryVec_iff]
  exact forall_congr' fun i ↦ by rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : R))]

/-- Over a ring without zero divisors, `x` is binary iff `x i ^ 2 = x i` for all `i`. -/
theorem isBinaryVec_iff_sq_eq [Ring R] [NoZeroDivisors R] {x : ι → R} :
    IsBinaryVec x ↔ ∀ i, x i ^ 2 = x i := by
  rw [isBinaryVec_iff_mul_one_sub_eq_zero]
  refine forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [mul_sub, mul_one, ← sq, h, sub_self]⟩
  have h' : x i - x i ^ 2 = 0 := by
    calc
      x i - x i ^ 2 = x i * (1 - x i) := by rw [mul_sub, mul_one, sq]
      _ = 0 := h
  exact (sub_eq_zero.mp h').symm

end BinaryVecExtra

end PaperLib.UnitCommitment

namespace Optimization.Qubo

/-! ### Ising spins, binary–Ising bijection, and binary-ancilla encoding -/

section IsingSpin

variable {ι R : Type*}

/-- A vector `z : ι → R` is an Ising spin vector if every coordinate equals `1` or `-1`. -/
def IsIsingSpinVec [One R] [Neg R] (z : ι → R) : Prop := ∀ i, z i = 1 ∨ z i = -1

lemma isIsingSpinVec_def [One R] [Neg R] (z : ι → R) :
    IsIsingSpinVec z = (∀ i, z i = 1 ∨ z i = -1) := rfl

@[simp, grind =] lemma isIsingSpinVec_iff [One R] [Neg R] (z : ι → R) :
    IsIsingSpinVec z ↔ ∀ i, z i = 1 ∨ z i = -1 := Iff.rfl

/-- The all-ones vector is an Ising spin vector. -/
theorem isIsingSpinVec_one [One R] [Neg R] : IsIsingSpinVec (1 : ι → R) := fun _ ↦ Or.inl rfl

/-- The all-minus-ones vector is an Ising spin vector. -/
theorem isIsingSpinVec_neg_one [One R] [Neg R] : IsIsingSpinVec (-1 : ι → R) := fun _ ↦ Or.inr rfl

/-- Every coordinate of an Ising spin vector squares to `1`. -/
theorem IsIsingSpinVec.sq_eq_one [Ring R] {z : ι → R} (hz : IsIsingSpinVec z) (i : ι) :
    z i ^ 2 = 1 := by
  rcases hz i with h1 | hm1
  · rw [h1, one_pow]
  · rw [hm1]; simp

/-- Over a ring without zero divisors, `z` is an Ising spin vector iff `z i ^ 2 = 1` for all `i`. -/
theorem isIsingSpinVec_iff_sq_eq_one [Ring R] [NoZeroDivisors R] {z : ι → R} :
    IsIsingSpinVec z ↔ ∀ i, z i ^ 2 = 1 :=
  forall_congr' fun i ↦ (sq_eq_one_iff (a := z i)).symm

/-- Affine map sending Ising spins `z ∈ {-1, 1}^ι` to binary vectors via `x_i = (1 - z_i) / 2`. -/
noncomputable def isingToBinary (z : ι → ℝ) : ι → ℝ := fun i ↦ (1 - z i) / 2

lemma isingToBinary_def (z : ι → ℝ) : isingToBinary z = fun i ↦ (1 - z i) / 2 := rfl

@[simp, grind =] lemma isingToBinary_apply (z : ι → ℝ) (i : ι) :
    isingToBinary z i = (1 - z i) / 2 := rfl

/-- Affine map sending binary vectors `x ∈ {0, 1}^ι` to Ising spins via `z_i = 1 - 2 x_i`. -/
def binaryToIsing (x : ι → ℝ) : ι → ℝ := fun i ↦ 1 - 2 * x i

lemma binaryToIsing_def (x : ι → ℝ) : binaryToIsing x = fun i ↦ 1 - 2 * x i := rfl

@[simp, grind =] lemma binaryToIsing_apply (x : ι → ℝ) (i : ι) :
    binaryToIsing x i = 1 - 2 * x i := rfl

@[simp] lemma binaryToIsing_isingToBinary (z : ι → ℝ) : binaryToIsing (isingToBinary z) = z := by
  ext i; simp only [binaryToIsing_apply, isingToBinary_apply]; ring

@[simp] lemma isingToBinary_binaryToIsing (x : ι → ℝ) : isingToBinary (binaryToIsing x) = x := by
  ext i; simp only [isingToBinary_apply, binaryToIsing_apply]; ring

/-- Explicit affine equivalence between Ising spin space and binary space on `ℝ^ι`. -/
noncomputable def isingBinaryEquiv : (ι → ℝ) ≃ (ι → ℝ) where
  toFun := isingToBinary
  invFun := binaryToIsing
  left_inv := binaryToIsing_isingToBinary
  right_inv := isingToBinary_binaryToIsing

@[simp, grind =] lemma isingBinaryEquiv_apply (z : ι → ℝ) :
    isingBinaryEquiv z = isingToBinary z := rfl

@[simp, grind =] lemma isingBinaryEquiv_symm_apply (x : ι → ℝ) :
    isingBinaryEquiv.symm x = binaryToIsing x := rfl

/-- `isingToBinary z` is a binary vector if and only if `z` is an Ising spin vector. -/
theorem isBinaryVec_isingToBinary_iff (z : ι → ℝ) :
    PaperLib.UnitCommitment.IsBinaryVec (isingToBinary z) ↔ IsIsingSpinVec z := by
  rw [PaperLib.UnitCommitment.isBinaryVec_iff, isIsingSpinVec_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [isingToBinary_apply]
  constructor
  · rintro (h0 | h1) <;> [left; right] <;> linarith
  · rintro (h1 | hm1)
    · left; rw [h1]; norm_num
    · right; rw [hm1]; norm_num

/-- `binaryToIsing x` is an Ising spin vector if and only if `x` is a binary vector. -/
theorem isIsingSpinVec_binaryToIsing_iff (x : ι → ℝ) :
    IsIsingSpinVec (binaryToIsing x) ↔ PaperLib.UnitCommitment.IsBinaryVec x := by
  rw [← isBinaryVec_isingToBinary_iff, isingToBinary_binaryToIsing]

end IsingSpin

section BinaryAncilla

/-- Real value decoded from an `m`-bit ancilla vector `a : Fin m → ℝ`:
`∑ k : Fin m, 2^k * a k`. -/
def binaryAncillaVal {m : ℕ} (a : Fin m → ℝ) : ℝ := ∑ k : Fin m, (2 : ℝ) ^ (k : ℕ) * a k

lemma binaryAncillaVal_def {m : ℕ} (a : Fin m → ℝ) :
    binaryAncillaVal a = ∑ k : Fin m, (2 : ℝ) ^ (k : ℕ) * a k := rfl

@[simp, grind =] lemma binaryAncillaVal_apply {m : ℕ} (a : Fin m → ℝ) :
    binaryAncillaVal a = ∑ k : Fin m, (2 : ℝ) ^ (k : ℕ) * a k := rfl

/-- Canonical `m`-bit binary vector encoding the low `m` bits of a natural number `N`. -/
def binaryAncillaOfNat (m N : ℕ) : Fin m → ℝ := fun k ↦ if N.testBit k.val then 1 else 0

lemma binaryAncillaOfNat_def (m N : ℕ) :
    binaryAncillaOfNat m N = fun k ↦ if N.testBit k.val then 1 else 0 := rfl

@[simp, grind =] lemma binaryAncillaOfNat_apply (m N : ℕ) (k : Fin m) :
    binaryAncillaOfNat m N k = if N.testBit k.val then 1 else 0 := rfl

/-- The all-zeros ancilla vector decodes to `0`. -/
theorem binaryAncillaVal_zero (m : ℕ) : binaryAncillaVal (0 : Fin m → ℝ) = 0 := by simp

/-- The all-ones `m`-bit ancilla vector decodes to `2^m - 1`. -/
theorem binaryAncillaVal_one (m : ℕ) : binaryAncillaVal (1 : Fin m → ℝ) = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [binaryAncillaVal_def, Fin.sum_univ_castSucc]
    simp only [Pi.one_apply, mul_one, Fin.val_castSucc, Fin.val_last]
    have hih : ∑ k : Fin m, (2 : ℝ) ^ (k : ℕ) = (2 : ℝ) ^ m - 1 := by simpa using ih
    rw [hih, pow_succ]; ring

/-- Any entrywise nonnegative ancilla vector decodes to a nonnegative real value. -/
theorem binaryAncillaVal_nonneg {m : ℕ} {a : Fin m → ℝ} (ha : ∀ k, 0 ≤ a k) :
    0 ≤ binaryAncillaVal a :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (ha k)

/-- Any ancilla vector bounded entrywise by `1` decodes to at most `2^m - 1`. -/
theorem binaryAncillaVal_le {m : ℕ} {a : Fin m → ℝ} (ha : ∀ k, a k ≤ 1) :
    binaryAncillaVal a ≤ (2 : ℝ) ^ m - 1 := by
  calc
    binaryAncillaVal a ≤ binaryAncillaVal (1 : Fin m → ℝ) :=
      Finset.sum_le_sum fun k _ ↦ by
        simpa using mul_le_mul_of_nonneg_left (ha k) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k : ℕ))
    _ = (2 : ℝ) ^ m - 1 := binaryAncillaVal_one m

/-- `binaryAncillaOfNat m N` is always a binary vector. -/
theorem isBinaryVec_binaryAncillaOfNat (m N : ℕ) :
    PaperLib.UnitCommitment.IsBinaryVec (binaryAncillaOfNat m N) :=
  (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun k ↦ by
    simp only [binaryAncillaOfNat_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private lemma sum_two_pow_testBit_eq (m : ℕ) :
    ∀ N : ℕ, N < 2 ^ m →
      ∑ k : Fin m, 2 ^ (k : ℕ) * (if N.testBit k.val then 1 else 0) = N := by
  induction m with
  | zero =>
    intro N hN
    simp only [pow_zero] at hN
    obtain rfl : N = 0 := by omega
    simp
  | succ m ih =>
    intro N hN
    rw [Fin.sum_univ_succ]
    have hdiv : N / 2 < 2 ^ m := by rw [pow_succ'] at hN; omega
    have hbit0 :
        2 ^ ((0 : Fin (m + 1)) : ℕ) * (if N.testBit (0 : Fin (m + 1)).val then 1 else 0) =
          N % 2 := by
      simp only [Fin.val_zero, pow_zero, one_mul, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one N with h | h <;> simp [h]
    have htail :
        ∑ k : Fin m, 2 ^ (k.succ : ℕ) * (if N.testBit k.succ.val then 1 else 0) = 2 * (N / 2) := by
      calc
        ∑ k : Fin m, 2 ^ (k.succ : ℕ) * (if N.testBit k.succ.val then 1 else 0)
            = ∑ k : Fin m, 2 * (2 ^ (k : ℕ) * (if (N / 2).testBit k.val then 1 else 0)) :=
              Finset.sum_congr rfl fun k _ ↦ by
                simp only [Fin.val_succ, Nat.testBit_succ, pow_succ', mul_assoc]
        _ = 2 * ∑ k : Fin m, 2 ^ (k : ℕ) * (if (N / 2).testBit k.val then 1 else 0) :=
              (Finset.mul_sum _ _ _).symm
        _ = 2 * (N / 2) := by rw [ih (N / 2) hdiv]
    rw [hbit0, htail]; omega

/-- When `N < 2^m`, `binaryAncillaOfNat m N` decodes exactly to `(N : ℝ)`. -/
theorem binaryAncillaVal_binaryAncillaOfNat {m N : ℕ} (hN : N < 2 ^ m) :
    binaryAncillaVal (binaryAncillaOfNat m N) = (N : ℝ) := by
  have hcast :
      ((∑ k : Fin m, 2 ^ (k : ℕ) * (if N.testBit k.val then 1 else 0) : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast sum_two_pow_testBit_eq m N hN
  rw [← hcast, binaryAncillaVal_def]
  push_cast
  exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : N.testBit k.val = true <;> simp [h]

/-- **Exact Binary-Ancilla Integer Representability Theorem**: a natural number `N` admits an
`m`-bit binary representation `∑_{k < m} 2^k a_k = N` if and only if `N < 2^m`. -/
theorem exists_isBinaryVec_binaryAncillaVal_eq_iff {m N : ℕ} :
    (∃ a : Fin m → ℝ, PaperLib.UnitCommitment.IsBinaryVec a ∧ binaryAncillaVal a = (N : ℝ)) ↔
      N < 2 ^ m := by
  constructor
  · rintro ⟨a, ha, hval⟩
    have hle : (N : ℝ) ≤ (2 : ℝ) ^ m - 1 := hval ▸ binaryAncillaVal_le fun k ↦ ha.le_one k
    have hlt : (N : ℝ) < (2 : ℝ) ^ m := by linarith
    exact_mod_cast hlt
  · intro hN
    exact ⟨fun k ↦ if N.testBit k.val then 1 else 0,
      isBinaryVec_binaryAncillaOfNat m N, binaryAncillaVal_binaryAncillaOfNat hN⟩

end BinaryAncilla

/-! ### Quadratic Unconstrained Binary Optimization (QUBO) and Mixed-Binary Optimization (MBO) -/

section QuboAndMbo

variable {ι Y : Type*} [Fintype ι]

/-- The QUBO quadratic objective `x ↦ xᵀ A x + bᵀ x + c` on `ℝ^ι`. -/
def quboObj (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ A *ᵥ x + b ⬝ᵥ x + c

lemma quboObj_def (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (x : ι → ℝ) :
    quboObj A b c x = x ⬝ᵥ A *ᵥ x + b ⬝ᵥ x + c := rfl

@[simp, grind =] lemma quboObj_apply (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (x : ι → ℝ) :
    quboObj A b c x = x ⬝ᵥ A *ᵥ x + b ⬝ᵥ x + c := rfl

/-- Evaluating a QUBO objective at `0` recovers its constant offset `c`. -/
theorem quboObj_zero (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) : quboObj A b c 0 = c := by simp

/-- Coordinate sum expansion of the QUBO objective. -/
theorem quboObj_eq_sum (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (x : ι → ℝ) :
    quboObj A b c x = (∑ i, ∑ j, A i j * x i * x j) + (∑ i, b i * x i) + c := by
  rw [quboObj_def]
  have hquad : x ⬝ᵥ A *ᵥ x = ∑ i, ∑ j, A i j * x i * x j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]; rfl

/-- Predicate asserting that `x` is a global minimizer of `(A, b, c)` over `{0, 1}^ι`. -/
def IsQUBOMinSol (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (x : ι → ℝ) : Prop :=
  PaperLib.UnitCommitment.IsBinaryVec x ∧ ∀ x', PaperLib.UnitCommitment.IsBinaryVec x' →
    quboObj A b c x ≤ quboObj A b c x'

lemma isQUBOMinSol_def (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (x : ι → ℝ) :
    IsQUBOMinSol A b c x = (PaperLib.UnitCommitment.IsBinaryVec x ∧
      ∀ x', PaperLib.UnitCommitment.IsBinaryVec x' → quboObj A b c x ≤ quboObj A b c x') := rfl

@[simp, grind =] lemma isQUBOMinSol_iff (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (x : ι → ℝ) :
    IsQUBOMinSol A b c x ↔ PaperLib.UnitCommitment.IsBinaryVec x ∧
      ∀ x', PaperLib.UnitCommitment.IsBinaryVec x' → quboObj A b c x ≤ quboObj A b c x' := Iff.rfl

/-- Every QUBO minimizer is a binary vector. -/
theorem IsQUBOMinSol.isBinaryVec {A : Matrix ι ι ℝ} {b : ι → ℝ} {c : ℝ} {x : ι → ℝ}
    (h : IsQUBOMinSol A b c x) : PaperLib.UnitCommitment.IsBinaryVec x := h.1

/-- Every QUBO minimizer achieves objective value at most that of any binary vector. -/
theorem IsQUBOMinSol.le_of_isBinaryVec {A : Matrix ι ι ℝ} {b : ι → ℝ} {c : ℝ} {x x' : ι → ℝ}
    (h : IsQUBOMinSol A b c x) (hx' : PaperLib.UnitCommitment.IsBinaryVec x') :
    quboObj A b c x ≤ quboObj A b c x' := h.2 x' hx'

/-- **Unconditional QUBO Existence Theorem**: every finite-dimensional QUBO problem admits a global
binary minimizer. -/
theorem exists_isQUBOMinSol (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) :
    ∃ x, IsQUBOMinSol A b c x := by
  have hfin : {x : ι → ℝ | PaperLib.UnitCommitment.IsBinaryVec x}.Finite :=
    PaperLib.UnitCommitment.finite_isBinaryVec
  have hne : hfin.toFinset.Nonempty :=
    hfin.toFinset_nonempty.mpr ⟨0, PaperLib.UnitCommitment.isBinaryVec_zero⟩
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image hfin.toFinset (quboObj A b c) hne
  exact ⟨x, hfin.mem_toFinset.mp hx, fun x' hx' ↦ hmin x' (hfin.mem_toFinset.mpr hx')⟩

/-- Mixed-binary optimization (MBO) objective `(x, y) ↦ xᵀ A(y) x + b(y)ᵀ x + c(y)` coupling
binary variables `x : ι → ℝ` with auxiliary variables `y : Y`. -/
def mboObj (A : Y → Matrix ι ι ℝ) (b : Y → ι → ℝ) (c : Y → ℝ) (x : ι → ℝ) (y : Y) : ℝ :=
  quboObj (A y) (b y) (c y) x

lemma mboObj_def (A : Y → Matrix ι ι ℝ) (b : Y → ι → ℝ) (c : Y → ℝ) (x : ι → ℝ) (y : Y) :
    mboObj A b c x y = quboObj (A y) (b y) (c y) x := rfl

@[simp, grind =] lemma mboObj_apply (A : Y → Matrix ι ι ℝ) (b : Y → ι → ℝ) (c : Y → ℝ)
    (x : ι → ℝ) (y : Y) : mboObj A b c x y = x ⬝ᵥ A y *ᵥ x + b y ⬝ᵥ x + c y := rfl

/-- Predicate asserting that `(x, y)` is a global minimizer of `(A, b, c)` over `{0, 1}^ι × S`. -/
def IsMBOMinSol (A : Y → Matrix ι ι ℝ) (b : Y → ι → ℝ) (c : Y → ℝ)
    (S : Set Y) (x : ι → ℝ) (y : Y) : Prop :=
  PaperLib.UnitCommitment.IsBinaryVec x ∧ y ∈ S ∧
    ∀ x' y', PaperLib.UnitCommitment.IsBinaryVec x' → y' ∈ S → mboObj A b c x y ≤ mboObj A b c x' y'

lemma isMBOMinSol_def (A : Y → Matrix ι ι ℝ) (b : Y → ι → ℝ) (c : Y → ℝ)
    (S : Set Y) (x : ι → ℝ) (y : Y) :
    IsMBOMinSol A b c S x y = (PaperLib.UnitCommitment.IsBinaryVec x ∧ y ∈ S ∧
      ∀ x' y', PaperLib.UnitCommitment.IsBinaryVec x' → y' ∈ S →
        mboObj A b c x y ≤ mboObj A b c x' y') := rfl

@[simp, grind =] lemma isMBOMinSol_iff (A : Y → Matrix ι ι ℝ) (b : Y → ι → ℝ) (c : Y → ℝ)
    (S : Set Y) (x : ι → ℝ) (y : Y) :
    IsMBOMinSol A b c S x y ↔ PaperLib.UnitCommitment.IsBinaryVec x ∧ y ∈ S ∧
      ∀ x' y', PaperLib.UnitCommitment.IsBinaryVec x' → y' ∈ S →
        mboObj A b c x y ≤ mboObj A b c x' y' := Iff.rfl

/-- The binary component of an MBO minimizer is binary. -/
theorem IsMBOMinSol.isBinaryVec {A : Y → Matrix ι ι ℝ} {b : Y → ι → ℝ} {c : Y → ℝ}
    {S : Set Y} {x : ι → ℝ} {y : Y} (h : IsMBOMinSol A b c S x y) :
    PaperLib.UnitCommitment.IsBinaryVec x := h.1

/-- The auxiliary component of an MBO minimizer lies in `S`. -/
theorem IsMBOMinSol.mem {A : Y → Matrix ι ι ℝ} {b : Y → ι → ℝ} {c : Y → ℝ}
    {S : Set Y} {x : ι → ℝ} {y : Y} (h : IsMBOMinSol A b c S x y) : y ∈ S := h.2.1

/-- An MBO minimizer achieves objective value at most that of any feasible pair `(x', y')`. -/
theorem IsMBOMinSol.le {A : Y → Matrix ι ι ℝ} {b : Y → ι → ℝ} {c : Y → ℝ}
    {S : Set Y} {x x' : ι → ℝ} {y y' : Y} (h : IsMBOMinSol A b c S x y)
    (hx' : PaperLib.UnitCommitment.IsBinaryVec x') (hy' : y' ∈ S) :
    mboObj A b c x y ≤ mboObj A b c x' y' := h.2.2 x' y' hx' hy'

/-- Fixing the optimal auxiliary variable `y` of an MBO minimizer reduces `x` to a QUBO minimizer
for `(A y, b y, c y)`. -/
theorem IsMBOMinSol.isQUBOMinSol {A : Y → Matrix ι ι ℝ} {b : Y → ι → ℝ} {c : Y → ℝ}
    {S : Set Y} {x : ι → ℝ} {y : Y} (h : IsMBOMinSol A b c S x y) :
    IsQUBOMinSol (A y) (b y) (c y) x :=
  ⟨h.1, fun x' hx' ↦ h.2.2 x' y hx' h.2.1⟩

/-- Over a singleton feasible set `{y₀}`, MBO minimization is equivalent to fixing `y = y₀` and
solving the induced QUBO problem `(A y₀, b y₀, c y₀)`. -/
theorem isMBOMinSol_singleton_iff (A : Y → Matrix ι ι ℝ) (b : Y → ι → ℝ) (c : Y → ℝ)
    (y₀ : Y) (x : ι → ℝ) (y : Y) :
    IsMBOMinSol A b c {y₀} x y ↔ y = y₀ ∧ IsQUBOMinSol (A y₀) (b y₀) (c y₀) x := by
  constructor
  · intro h
    have hy : y = y₀ := Set.mem_singleton_iff.mp h.mem
    subst hy
    exact ⟨rfl, h.isQUBOMinSol⟩
  · rintro ⟨rfl, hq⟩
    refine ⟨hq.isBinaryVec, Set.mem_singleton y, fun x' y' hx' hy' ↦ ?_⟩
    have hy'eq : y' = y := Set.mem_singleton_iff.mp hy'
    subst hy'eq
    exact hq.le_of_isBinaryVec hx'

end QuboAndMbo

/-! ### Inequality-to-equality slack reductions and exact quadratic penalty theory -/

section SlackReduction

variable {ι : Type*}

/-- Entrywise upper-threshold feasibility: `x i ≤ α i` for every coordinate `i`. -/
def IsThresholdFeasible (x α : ι → ℝ) : Prop := ∀ i, x i ≤ α i

lemma isThresholdFeasible_def (x α : ι → ℝ) : IsThresholdFeasible x α = (∀ i, x i ≤ α i) := rfl

@[simp, grind =] lemma isThresholdFeasible_iff (x α : ι → ℝ) :
    IsThresholdFeasible x α ↔ ∀ i, x i ≤ α i := Iff.rfl

/-- Coordinatewise slack equality residual `i ↦ x i - α i + s i`. -/
def slackResidual (x α s : ι → ℝ) : ι → ℝ := fun i ↦ x i - α i + s i

lemma slackResidual_def (x α s : ι → ℝ) :
    slackResidual x α s = fun i ↦ x i - α i + s i := rfl

@[simp, grind =] lemma slackResidual_apply (x α s : ι → ℝ) (i : ι) :
    slackResidual x α s i = x i - α i + s i := rfl

/-- Canonical slack vector `i ↦ α i - x i` turning `x ≤ α` into exact equality. -/
def canonicalSlack (x α : ι → ℝ) : ι → ℝ := fun i ↦ α i - x i

lemma canonicalSlack_def (x α : ι → ℝ) : canonicalSlack x α = fun i ↦ α i - x i := rfl

@[simp, grind =] lemma canonicalSlack_apply (x α : ι → ℝ) (i : ι) :
    canonicalSlack x α i = α i - x i := rfl

/-- Coordinatewise slack equality constraint `x i - α i + s i = 0` for all `i`. -/
def IsSlackEquality (x α s : ι → ℝ) : Prop := ∀ i, x i - α i + s i = 0

lemma isSlackEquality_def (x α s : ι → ℝ) :
    IsSlackEquality x α s = (∀ i, x i - α i + s i = 0) := rfl

@[simp, grind =] lemma isSlackEquality_iff (x α s : ι → ℝ) :
    IsSlackEquality x α s ↔ ∀ i, x i - α i + s i = 0 := Iff.rfl

/-- Uniform scalar slack equality constraint `x i - α i + s₀ = 0` for all `i`. -/
def IsUniformSlackEquality (x α : ι → ℝ) (s₀ : ℝ) : Prop := ∀ i, x i - α i + s₀ = 0

lemma isUniformSlackEquality_def (x α : ι → ℝ) (s₀ : ℝ) :
    IsUniformSlackEquality x α s₀ = (∀ i, x i - α i + s₀ = 0) := rfl

@[simp, grind =] lemma isUniformSlackEquality_iff (x α : ι → ℝ) (s₀ : ℝ) :
    IsUniformSlackEquality x α s₀ ↔ ∀ i, x i - α i + s₀ = 0 := Iff.rfl

/-- A slack vector `s` satisfies `IsSlackEquality x α s` iff `s = canonicalSlack x α`. -/
theorem isSlackEquality_iff_eq_canonicalSlack (x α s : ι → ℝ) :
    IsSlackEquality x α s ↔ s = canonicalSlack x α := by
  rw [isSlackEquality_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [canonicalSlack_apply]
  constructor <;> intro h <;> linarith

/-- Every pair `(x, α)` determines a unique slack vector satisfying `IsSlackEquality x α s`. -/
theorem existsUnique_isSlackEquality (x α : ι → ℝ) : ∃! s, IsSlackEquality x α s :=
  ⟨canonicalSlack x α, (isSlackEquality_iff_eq_canonicalSlack x α _).mpr rfl,
    fun s hs ↦ (isSlackEquality_iff_eq_canonicalSlack x α s).mp hs⟩

/-- Entrywise threshold feasibility `x ≤ α` is equivalent to the existence of a unique nonnegative
slack vector `s` satisfying `x - α + s = 0`. -/
theorem isThresholdFeasible_iff_existsUnique_nonneg_isSlackEquality (x α : ι → ℝ) :
    IsThresholdFeasible x α ↔ ∃! s, (∀ i, 0 ≤ s i) ∧ IsSlackEquality x α s := by
  constructor
  · intro hx
    refine ⟨canonicalSlack x α,
      ⟨fun i ↦ sub_nonneg.mpr (hx i), (isSlackEquality_iff_eq_canonicalSlack x α _).mpr rfl⟩,
      fun s hs ↦ (isSlackEquality_iff_eq_canonicalSlack x α s).mp hs.2⟩
  · rintro ⟨s, ⟨hs0, hseq⟩, _⟩ i
    rw [(isSlackEquality_iff_eq_canonicalSlack x α s).mp hseq] at hs0
    exact sub_nonneg.mp (hs0 i)

/-- Entrywise threshold feasibility `x ≤ α` is equivalent to the existence of a nonnegative slack
vector `s` satisfying `x - α + s = 0`. -/
theorem isThresholdFeasible_iff_exists_nonneg_isSlackEquality (x α : ι → ℝ) :
    IsThresholdFeasible x α ↔ ∃ s, (∀ i, 0 ≤ s i) ∧ IsSlackEquality x α s := by
  rw [isThresholdFeasible_iff_existsUnique_nonneg_isSlackEquality]
  exact ⟨fun ⟨s, hs, _⟩ ↦ ⟨s, hs⟩, fun ⟨s, hs⟩ ↦ ⟨s, hs, fun s' hs' ↦ by
    rw [(isSlackEquality_iff_eq_canonicalSlack x α s').mp hs'.2,
      (isSlackEquality_iff_eq_canonicalSlack x α s).mp hs.2]⟩⟩

/-- Over a nonempty index set, a nonnegative uniform scalar slack `s₀ ≥ 0` satisfying
`x i - α i + s₀ = 0` for all `i` exists iff `x ≤ α` and `α i - x i` is constant in `i`. -/
theorem exists_nonneg_isUniformSlackEquality_iff [Nonempty ι] (x α : ι → ℝ) :
    (∃ s₀, 0 ≤ s₀ ∧ IsUniformSlackEquality x α s₀) ↔
      IsThresholdFeasible x α ∧ ∀ i j, α i - x i = α j - x j := by
  constructor
  · rintro ⟨s₀, hs₀, heq⟩
    exact ⟨fun i ↦ by linarith [heq i], fun i j ↦ by linarith [heq i, heq j]⟩
  · rintro ⟨hfeas, hconst⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨α i₀ - x i₀, sub_nonneg.mpr (hfeas i₀), fun i ↦ by linarith [hconst i i₀]⟩

end SlackReduction

section QuadraticPenalty

variable {ι : Type*} [Fintype ι]

/-- Quadratic cardinality-with-slack penalty `A * ((∑ i, x i) + s - K)^2` enforcing `∑ i, x i ≤ K`
via a nonnegative scalar slack `s`. -/
def cardinalitySlackPenalty (A K : ℝ) (x : ι → ℝ) (s : ℝ) : ℝ :=
  A * ((∑ i, x i) + s - K) ^ 2

lemma cardinalitySlackPenalty_def (A K : ℝ) (x : ι → ℝ) (s : ℝ) :
    cardinalitySlackPenalty A K x s = A * ((∑ i, x i) + s - K) ^ 2 := rfl

@[simp, grind =] lemma cardinalitySlackPenalty_apply (A K : ℝ) (x : ι → ℝ) (s : ℝ) :
    cardinalitySlackPenalty A K x s = A * ((∑ i, x i) + s - K) ^ 2 := rfl

/-- Direct quadratic cardinality penalty `A * ((∑ i, x i) - K)^2` enforcing `∑ i, x i = K`. -/
def directCardinalityPenalty (A K : ℝ) (x : ι → ℝ) : ℝ := A * ((∑ i, x i) - K) ^ 2

lemma directCardinalityPenalty_def (A K : ℝ) (x : ι → ℝ) :
    directCardinalityPenalty A K x = A * ((∑ i, x i) - K) ^ 2 := rfl

@[simp, grind =] lemma directCardinalityPenalty_apply (A K : ℝ) (x : ι → ℝ) :
    directCardinalityPenalty A K x = A * ((∑ i, x i) - K) ^ 2 := rfl

/-- Unweighted sum of squared slack residuals `∑ i, (x i - α i + s i)^2`. -/
def slackPenaltySq (x α s : ι → ℝ) : ℝ := ∑ i, (x i - α i + s i) ^ 2

lemma slackPenaltySq_def (x α s : ι → ℝ) :
    slackPenaltySq x α s = ∑ i, (x i - α i + s i) ^ 2 := rfl

@[simp, grind =] lemma slackPenaltySq_apply (x α s : ι → ℝ) :
    slackPenaltySq x α s = ∑ i, (x i - α i + s i) ^ 2 := rfl

/-- Scalar-weighted quadratic slack penalty `β * slackPenaltySq x α s`. -/
def scalarSlackPenalty (β : ℝ) (x α s : ι → ℝ) : ℝ := β * slackPenaltySq x α s

lemma scalarSlackPenalty_def (β : ℝ) (x α s : ι → ℝ) :
    scalarSlackPenalty β x α s = β * slackPenaltySq x α s := rfl

@[simp, grind =] lemma scalarSlackPenalty_apply (β : ℝ) (x α s : ι → ℝ) :
    scalarSlackPenalty β x α s = β * ∑ i, (x i - α i + s i) ^ 2 := rfl

/-- Coordinatewise-weighted quadratic slack penalty `∑ i, β i * (x i - α i + s i)^2`. -/
def vectorSlackPenalty (β : ι → ℝ) (x α s : ι → ℝ) : ℝ := ∑ i, β i * (x i - α i + s i) ^ 2

lemma vectorSlackPenalty_def (β : ι → ℝ) (x α s : ι → ℝ) :
    vectorSlackPenalty β x α s = ∑ i, β i * (x i - α i + s i) ^ 2 := rfl

@[simp, grind =] lemma vectorSlackPenalty_apply (β : ι → ℝ) (x α s : ι → ℝ) :
    vectorSlackPenalty β x α s = ∑ i, β i * (x i - α i + s i) ^ 2 := rfl

/-- A constant weight vector reduces `vectorSlackPenalty` to `scalarSlackPenalty`. -/
theorem vectorSlackPenalty_const (β : ℝ) (x α s : ι → ℝ) :
    vectorSlackPenalty (fun _ ↦ β) x α s = scalarSlackPenalty β x α s := by
  simp [Finset.mul_sum]

/-- `slackPenaltySq` is always nonnegative. -/
theorem slackPenaltySq_nonneg (x α s : ι → ℝ) : 0 ≤ slackPenaltySq x α s :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `scalarSlackPenalty` is nonnegative whenever `0 ≤ β`. -/
theorem scalarSlackPenalty_nonneg {β : ℝ} (hβ : 0 ≤ β) (x α s : ι → ℝ) :
    0 ≤ scalarSlackPenalty β x α s :=
  mul_nonneg hβ (slackPenaltySq_nonneg x α s)

/-- `vectorSlackPenalty` is nonnegative whenever all weights `β i` are nonnegative. -/
theorem vectorSlackPenalty_nonneg {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i) (x α s : ι → ℝ) :
    0 ≤ vectorSlackPenalty β x α s :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hβ i) (sq_nonneg _)

/-- For `A ≠ 0`, a nonnegative scalar slack zeroes `cardinalitySlackPenalty A K x s` iff
`∑ i, x i ≤ K`. -/
theorem exists_nonneg_cardinalitySlackPenalty_eq_zero_iff {A : ℝ} (hA : A ≠ 0)
    (K : ℝ) (x : ι → ℝ) :
    (∃ s, 0 ≤ s ∧ cardinalitySlackPenalty A K x s = 0) ↔ ∑ i, x i ≤ K := by
  constructor
  · rintro ⟨s, hs, hpen⟩
    rw [cardinalitySlackPenalty_def, mul_eq_zero, sq_eq_zero_iff] at hpen
    rcases hpen with hA0 | hsum
    · exact absurd hA0 hA
    · linarith
  · intro hle
    exact ⟨K - ∑ i, x i, sub_nonneg.mpr hle, by rw [cardinalitySlackPenalty_def]; ring⟩

/-- For `A ≠ 0`, `directCardinalityPenalty A K x` vanishes iff `∑ i, x i = K`. -/
theorem directCardinalityPenalty_eq_zero_iff {A : ℝ} (hA : A ≠ 0) (K : ℝ) (x : ι → ℝ) :
    directCardinalityPenalty A K x = 0 ↔ ∑ i, x i = K := by
  rw [directCardinalityPenalty_def, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  exact or_iff_right hA

/-- `slackPenaltySq x α s` vanishes iff `IsSlackEquality x α s` holds. -/
theorem slackPenaltySq_eq_zero_iff (x α s : ι → ℝ) :
    slackPenaltySq x α s = 0 ↔ IsSlackEquality x α s := by
  rw [slackPenaltySq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, isSlackEquality_iff]

/-- For `β ≠ 0`, `scalarSlackPenalty β x α s` vanishes iff `IsSlackEquality x α s`. -/
theorem scalarSlackPenalty_eq_zero_iff {β : ℝ} (hβ : β ≠ 0) (x α s : ι → ℝ) :
    scalarSlackPenalty β x α s = 0 ↔ IsSlackEquality x α s := by
  rw [scalarSlackPenalty_def, mul_eq_zero, or_iff_right hβ, slackPenaltySq_eq_zero_iff]

/-- Under strictly positive weights `0 < β i`, `vectorSlackPenalty β x α s` vanishes iff
`IsSlackEquality x α s`. -/
theorem vectorSlackPenalty_eq_zero_iff {β : ι → ℝ} (hβ : ∀ i, 0 < β i) (x α s : ι → ℝ) :
    vectorSlackPenalty β x α s = 0 ↔ IsSlackEquality x α s := by
  rw [vectorSlackPenalty_def,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hβ i).le (sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, isSlackEquality_iff]
  exact forall_congr' fun i ↦ by rw [mul_eq_zero, sq_eq_zero_iff, or_iff_right (hβ i).ne']

/-- Over nonnegative slacks `s ≥ 0`, `slackPenaltySq x α s` is bounded below by the squared
positive threshold violation `∑ i, (max 0 (x i - α i))^2`. -/
theorem sum_max_zero_sub_sq_le_slackPenaltySq (x α s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∑ i, (max 0 (x i - α i)) ^ 2 ≤ slackPenaltySq x α s := by
  rw [slackPenaltySq_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases h : x i - α i ≤ 0
  · rw [max_eq_left h, zero_pow two_ne_zero]; exact sq_nonneg _
  · push Not at h
    rw [max_eq_right h.le]
    have hle : x i - α i ≤ x i - α i + s i := by linarith [hs i]
    nlinarith

/-- The optimal nonnegative slack `s_i = max(0, α_i - x_i)` attains the exact lower bound
`∑ i, (max 0 (x i - α i))^2`. -/
theorem slackPenaltySq_max_zero_sub (x α : ι → ℝ) :
    slackPenaltySq x α (fun i ↦ max 0 (α i - x i)) = ∑ i, (max 0 (x i - α i)) ^ 2 := by
  rw [slackPenaltySq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i ≤ α i
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring
  · push Not at h
    rw [max_eq_left (by linarith : α i - x i ≤ 0), max_eq_right (by linarith : 0 ≤ x i - α i),
      add_zero]

/-- **General Exact Penalty Feasibility Theorem**: given an objective `F`, a binary lower bound
`F_min ≤ F x`, a feasible binary reference `(xStar, sStar)` with `IsSlackEquality xStar α sStar`, a
positive violation gap `δ > 0` bounding `slackPenaltySq x₀ α s₀` below whenever
`¬ IsSlackEquality x₀ α s₀`, and a penalty weight `β > (F xStar - F_min) / δ`, every binary vector
`x₀` with penalized value at most that of `(xStar, sStar)` satisfies `IsSlackEquality x₀ α s₀`. -/
theorem isSlackEquality_of_penalized_le
    (F : (ι → ℝ) → ℝ) (α xStar sStar x₀ s₀ : ι → ℝ) (F_min δ β : ℝ)
    (hxStar : PaperLib.UnitCommitment.IsBinaryVec xStar) (hStar_eq : IsSlackEquality xStar α sStar)
    (hx₀ : PaperLib.UnitCommitment.IsBinaryVec x₀)
    (hF_min : ∀ x, PaperLib.UnitCommitment.IsBinaryVec x → F_min ≤ F x)
    (hδ : 0 < δ) (hgap : ¬ IsSlackEquality x₀ α s₀ → δ ≤ slackPenaltySq x₀ α s₀)
    (hβ : (F xStar - F_min) / δ < β)
    (hle : F x₀ + scalarSlackPenalty β x₀ α s₀ ≤ F xStar + scalarSlackPenalty β xStar α sStar) :
    IsSlackEquality x₀ α s₀ := by
  by_contra hne
  have hFStar : F_min ≤ F xStar := hF_min xStar hxStar
  have hFx₀ : F_min ≤ F x₀ := hF_min x₀ hx₀
  have hβ_pos : 0 < β := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr hFStar) hδ.le) hβ
  have hmul : F xStar - F_min < β * δ := (div_lt_iff₀ hδ).mp hβ
  have hpen_ge : β * δ ≤ scalarSlackPenalty β x₀ α s₀ :=
    mul_le_mul_of_nonneg_left (hgap hne) hβ_pos.le
  have hStar_zero : scalarSlackPenalty β xStar α sStar = 0 :=
    (scalarSlackPenalty_eq_zero_iff hβ_pos.ne' xStar α sStar).mpr hStar_eq
  linarith

end QuadraticPenalty

/-! ### General QUBO + slack-penalty Ising spin expansion -/

section IsingExpansion

variable {ι : Type*} [Fintype ι]

/-- Spin-spin quadratic Ising coupling term `(zᵀ A z) / 4`. -/
noncomputable def isingZZTerm (A : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ := (z ⬝ᵥ A *ᵥ z) / 4

lemma isingZZTerm_def (A : Matrix ι ι ℝ) (z : ι → ℝ) :
    isingZZTerm A z = (z ⬝ᵥ A *ᵥ z) / 4 := rfl

@[simp, grind =] lemma isingZZTerm_apply (A : Matrix ι ι ℝ) (z : ι → ℝ) :
    isingZZTerm A z = (z ⬝ᵥ A *ᵥ z) / 4 := rfl

/-- Coordinate sum form of `isingZZTerm`. -/
theorem isingZZTerm_eq_sum (A : Matrix ι ι ℝ) (z : ι → ℝ) :
    isingZZTerm A z = (∑ i, ∑ j, A i j * z i * z j) / 4 := by
  rw [isingZZTerm_def]; congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Local linear magnetic field coefficient at coordinate `i` arising from `x = (1 - z) / 2` in
`quboObj A b c x + vectorSlackPenalty β x α s`. -/
noncomputable def isingZFieldCoeff (A : Matrix ι ι ℝ) (b β α s : ι → ℝ) (i : ι) : ℝ :=
  -((∑ j, A i j) / 2 + b i / 2 + β i * (2⁻¹ - α i + s i))

lemma isingZFieldCoeff_def (A : Matrix ι ι ℝ) (b β α s : ι → ℝ) (i : ι) :
    isingZFieldCoeff A b β α s i = -((∑ j, A i j) / 2 + b i / 2 + β i * (2⁻¹ - α i + s i)) := rfl

@[simp, grind =] lemma isingZFieldCoeff_apply (A : Matrix ι ι ℝ) (b β α s : ι → ℝ) (i : ι) :
    isingZFieldCoeff A b β α s i = -((∑ j, A i j) / 2 + b i / 2 + β i * (2⁻¹ - α i + s i)) := rfl

/-- Linear Ising magnetic-field term `∑ i, isingZFieldCoeff A b β α s i * z i`. -/
noncomputable def isingZFieldTerm (A : Matrix ι ι ℝ) (b β α s z : ι → ℝ) : ℝ :=
  ∑ i, isingZFieldCoeff A b β α s i * z i

lemma isingZFieldTerm_def (A : Matrix ι ι ℝ) (b β α s z : ι → ℝ) :
    isingZFieldTerm A b β α s z = ∑ i, isingZFieldCoeff A b β α s i * z i := rfl

@[simp, grind =] lemma isingZFieldTerm_apply (A : Matrix ι ι ℝ) (b β α s z : ι → ℝ) :
    isingZFieldTerm A b β α s z =
      ∑ i, -(((∑ j, A i j) / 2 + b i / 2 + β i * (2⁻¹ - α i + s i)) * z i) :=
  Finset.sum_congr rfl fun i _ ↦ by rw [isingZFieldCoeff_apply, neg_mul]

/-- Pure quadratic spin-square term `(∑ i, β i * z i ^ 2) / 4` from the diagonal slack penalty. -/
noncomputable def isingZSqTerm (β z : ι → ℝ) : ℝ := (∑ i, β i * z i ^ 2) / 4

lemma isingZSqTerm_def (β z : ι → ℝ) : isingZSqTerm β z = (∑ i, β i * z i ^ 2) / 4 := rfl

@[simp, grind =] lemma isingZSqTerm_apply (β z : ι → ℝ) :
    isingZSqTerm β z = (∑ i, β i * z i ^ 2) / 4 := rfl

/-- On any Ising spin vector `z ∈ {-1, 1}^ι`, `isingZSqTerm β z` collapses to `(∑ i, β i) / 4`. -/
theorem isingZSqTerm_of_isIsingSpinVec (β : ι → ℝ) {z : ι → ℝ} (hz : IsIsingSpinVec z) :
    isingZSqTerm β z = (∑ i, β i) / 4 := by
  rw [isingZSqTerm_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hz.sq_eq_one i, mul_one]

/-- Constant offset in the 4-term Ising expansion of `quboObj + vectorSlackPenalty`. -/
noncomputable def isingConstTerm (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (β α s : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, A i j) / 4 + (∑ i, b i) / 2 + c + ∑ i, β i * (2⁻¹ - α i + s i) ^ 2

lemma isingConstTerm_def (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (β α s : ι → ℝ) :
    isingConstTerm A b c β α s =
      (∑ i, ∑ j, A i j) / 4 + (∑ i, b i) / 2 + c + ∑ i, β i * (2⁻¹ - α i + s i) ^ 2 := rfl

@[simp, grind =] lemma isingConstTerm_apply (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ)
    (β α s : ι → ℝ) : isingConstTerm A b c β α s =
      (∑ i, ∑ j, A i j) / 4 + (∑ i, b i) / 2 + c + ∑ i, β i * (2⁻¹ - α i + s i) ^ 2 := rfl

/-- Constant offset in the 3-term Ising Hamiltonian on `{-1, 1}^ι`, absorbing `(∑ i, β i) / 4`. -/
noncomputable def isingThreeTermConst (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ)
    (β α s : ι → ℝ) : ℝ :=
  isingConstTerm A b c β α s + (∑ i, β i) / 4

lemma isingThreeTermConst_def (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (β α s : ι → ℝ) :
    isingThreeTermConst A b c β α s = isingConstTerm A b c β α s + (∑ i, β i) / 4 := rfl

@[simp, grind =] lemma isingThreeTermConst_apply (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ)
    (β α s : ι → ℝ) : isingThreeTermConst A b c β α s =
      (∑ i, ∑ j, A i j) / 4 + (∑ i, b i) / 2 + c + ∑ i, β i * (2⁻¹ - α i + s i) ^ 2 +
        (∑ i, β i) / 4 := rfl

/-- **Exact 4-Term QUBO + Slack-Penalty Ising Expansion**: for symmetric `A` and arbitrary
`z : ι → ℝ`, substituting `x = isingToBinary z` expands
`quboObj A b c x + vectorSlackPenalty β x α s` into its `ZZ` coupling, linear `Z` field, `Z²`
spin-square, and constant terms. -/
theorem quboObj_add_vectorSlackPenalty_isingToBinary
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b : ι → ℝ) (c : ℝ) (β α s z : ι → ℝ) :
    quboObj A b c (isingToBinary z) + vectorSlackPenalty β (isingToBinary z) α s =
      isingZZTerm A z + isingZFieldTerm A b β α s z + isingZSqTerm β z +
        isingConstTerm A b c β α s := by
  have hsymm : ∀ i j, A j i = A i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
  have hquad :
      ∑ i, ∑ j, A i j * ((1 - z i) / 2) * ((1 - z j) / 2) =
        (∑ i, ∑ j, A i j * z i * z j) / 4 - (∑ i, (∑ j, A i j) / 2 * z i) +
          (∑ i, ∑ j, A i j) / 4 := by
    have h1 :
        ∑ i, ∑ j, A i j * ((1 - z i) / 2) * ((1 - z j) / 2) =
          (∑ i, ∑ j, A i j * z i * z j) / 4 - (∑ i, ∑ j, A i j * z i) / 4 -
            (∑ i, ∑ j, A i j * z j) / 4 + (∑ i, ∑ j, A i j) / 4 := by
      simp only [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ i, ∑ j, A i j * z j = ∑ i, ∑ j, A i j * z i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm i j]
    have h3 : (∑ i, ∑ j, A i j * z i) / 2 = ∑ i, (∑ j, A i j) / 2 * z i := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, div_mul_eq_mul_div]
    rw [h1, h2]; linarith
  have hlin : ∑ i, b i * ((1 - z i) / 2) = (∑ i, b i) / 2 - ∑ i, b i / 2 * z i := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hpen :
      ∑ i, β i * ((1 - z i) / 2 - α i + s i) ^ 2 =
        (∑ i, β i * (2⁻¹ - α i + s i) ^ 2) - (∑ i, β i * (2⁻¹ - α i + s i) * z i) +
          (∑ i, β i * z i ^ 2) / 4 := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hfield :
      isingZFieldTerm A b β α s z =
        -(∑ i, (∑ j, A i j) / 2 * z i) - (∑ i, b i / 2 * z i) -
          (∑ i, β i * (2⁻¹ - α i + s i) * z i) := by
    rw [isingZFieldTerm_def]
    simp only [isingZFieldCoeff_apply, neg_mul, Finset.sum_neg_distrib, add_mul,
      Finset.sum_add_distrib]
    ring
  rw [quboObj_eq_sum, vectorSlackPenalty_def, isingZZTerm_eq_sum, isingZSqTerm_def,
    isingConstTerm_def]
  simp only [isingToBinary_apply]
  rw [hquad, hlin, hpen, hfield]; ring

/-- **3-Term Spin-Vector Ising Reduction**: on Ising spin vectors `z ∈ {-1, 1}^ι` (where
`z i ^ 2 = 1`), the `Z²` term collapses into the constant offset `isingThreeTermConst`. -/
theorem quboObj_add_vectorSlackPenalty_isingToBinary_of_isIsingSpinVec
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b : ι → ℝ) (c : ℝ) (β α s : ι → ℝ)
    {z : ι → ℝ} (hz : IsIsingSpinVec z) :
    quboObj A b c (isingToBinary z) + vectorSlackPenalty β (isingToBinary z) α s =
      isingZZTerm A z + isingZFieldTerm A b β α s z + isingThreeTermConst A b c β α s := by
  rw [quboObj_add_vectorSlackPenalty_isingToBinary hA b c β α s z,
    isingZSqTerm_of_isIsingSpinVec β hz, isingThreeTermConst_def]
  ring

/-- Pure QUBO Ising expansion (specialization `β = 0`). -/
theorem quboObj_isingToBinary
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (b : ι → ℝ) (c : ℝ) (z : ι → ℝ) :
    quboObj A b c (isingToBinary z) =
      isingZZTerm A z + isingZFieldTerm A b 0 0 0 z + isingConstTerm A b c 0 0 0 := by
  have h := quboObj_add_vectorSlackPenalty_isingToBinary hA b c 0 0 0 z
  have hpen : vectorSlackPenalty (0 : ι → ℝ) (isingToBinary z) 0 0 = 0 := by simp
  have hsq : isingZSqTerm (0 : ι → ℝ) z = 0 := by simp
  linarith

/-- Minimizing a QUBO objective over binary vectors is equivalent to minimizing the pulled-back
Ising objective over Ising spin vectors. -/
theorem isQUBOMinSol_isingToBinary_iff (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) (z : ι → ℝ) :
    IsQUBOMinSol A b c (isingToBinary z) ↔
      IsIsingSpinVec z ∧ ∀ z', IsIsingSpinVec z' →
        quboObj A b c (isingToBinary z) ≤ quboObj A b c (isingToBinary z') := by
  rw [isQUBOMinSol_iff, isBinaryVec_isingToBinary_iff]
  refine and_congr_right fun _ ↦ ⟨fun h z' hz' ↦ h _ ((isBinaryVec_isingToBinary_iff z').mpr hz'),
    fun h x' hx' ↦ ?_⟩
  have hz' : IsIsingSpinVec (binaryToIsing x') := (isIsingSpinVec_binaryToIsing_iff x').mpr hx'
  simpa [isingToBinary_binaryToIsing] using h (binaryToIsing x') hz'

end IsingExpansion

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

private lemma quboObj_zero_fin_two (c : ℝ) (x : Fin 2 → ℝ) :
    quboObj (0 : Matrix (Fin 2) (Fin 2) ℝ) ![-1, 1] c x = -x 0 + x 1 + c := by
  rw [quboObj_eq_sum]
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Positive `Fin 2` witness: `![1, -1]` is an Ising spin vector. -/
theorem isIsingSpinVec_fin_two_witness : IsIsingSpinVec (![(1 : ℝ), -1]) := fun i ↦ by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Negative `Fin 2` witness: `![0, 1]` is not an Ising spin vector. -/
theorem not_isIsingSpinVec_fin_two_witness : ¬ IsIsingSpinVec (![(0 : ℝ), 1]) := fun h ↦ by
  rcases h 0 with h0 | h0 <;> norm_num at h0

/-- Positive `Fin 2` witness for `IsQUBOMinSol`: `![1, 0]` minimizes `-x₀ + x₁` on `{0, 1}²`. -/
theorem isQUBOMinSol_fin_two_witness :
    IsQUBOMinSol (0 : Matrix (Fin 2) (Fin 2) ℝ) ![-1, 1] 0 ![1, 0] := by
  refine ⟨(PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
    fin_cases i <;> [exact Or.inr rfl; exact Or.inl rfl], fun x' hx' ↦ ?_⟩
  rw [quboObj_zero_fin_two, quboObj_zero_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [hx'.le_one 0, hx'.nonneg 1]

/-- Negative `Fin 2` witness for `IsQUBOMinSol`: `![0, 1]` fails to minimize `-x₀ + x₁`. -/
theorem not_isQUBOMinSol_fin_two_witness :
    ¬ IsQUBOMinSol (0 : Matrix (Fin 2) (Fin 2) ℝ) ![-1, 1] 0 ![0, 1] := fun h ↦ by
  have hle := h.le_of_isBinaryVec isQUBOMinSol_fin_two_witness.isBinaryVec
  rw [quboObj_zero_fin_two, quboObj_zero_fin_two] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  linarith

/-- Positive `Fin 2` witness for `IsMBOMinSol`: `(![1, 0], 0)` minimizes `-x₀ + x₁ + y`. -/
theorem isMBOMinSol_fin_two_witness :
    IsMBOMinSol (fun (_ : ℝ) ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ ↦ ![-1, 1]) (fun y ↦ y) (Set.Icc (0 : ℝ) 1) ![1, 0] 0 := by
  refine ⟨isQUBOMinSol_fin_two_witness.isBinaryVec, ⟨le_rfl, zero_le_one⟩, fun x' y' hx' hy' ↦ ?_⟩
  rw [mboObj_def, mboObj_def, quboObj_zero_fin_two, quboObj_zero_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [hx'.le_one 0, hx'.nonneg 1, hy'.1]

/-- Negative `Fin 2` witness for `IsMBOMinSol`: `(![1, 0], 1)` fails to minimize `-x₀ + x₁ + y`. -/
theorem not_isMBOMinSol_fin_two_witness :
    ¬ IsMBOMinSol (fun (_ : ℝ) ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ))
      (fun _ ↦ ![-1, 1]) (fun y ↦ y) (Set.Icc (0 : ℝ) 1) ![1, 0] 1 := fun h ↦ by
  have hle := h.le isQUBOMinSol_fin_two_witness.isBinaryVec ⟨le_rfl, zero_le_one⟩
  rw [mboObj_def, mboObj_def, quboObj_zero_fin_two, quboObj_zero_fin_two] at hle
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  linarith

/-- Positive and negative `Fin 2` witnesses for `IsThresholdFeasible`, `IsSlackEquality`, and
`IsUniformSlackEquality`. -/
theorem slack_predicates_fin_two_witnesses :
    IsThresholdFeasible (![(1 : ℝ), 0]) ![1, 1] ∧ ¬ IsThresholdFeasible (![(2 : ℝ), 0]) ![1, 1] ∧
      IsSlackEquality (![(1 : ℝ), 0]) ![1, 1] ![0, 1] ∧
      ¬ IsSlackEquality (![(1 : ℝ), 0]) ![1, 1] ![0, 0] ∧
      IsUniformSlackEquality (![(0 : ℝ), 0]) ![1, 1] 1 ∧
      ¬ IsUniformSlackEquality (![(1 : ℝ), 0]) ![1, 1] 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro h; have := h 0; norm_num at this
  · intro i; fin_cases i <;> norm_num
  · intro h; have := h 1; norm_num at this
  · intro i; fin_cases i <;> norm_num
  · intro h; have := h 1; norm_num at this

/-- Sharpness witness for `vectorSlackPenalty_eq_zero_iff`: mixed-sign weights `![1, -1]` yield
`vectorSlackPenalty = 0` while `IsSlackEquality` fails. -/
theorem vectorSlackPenalty_zero_without_pos_weights_witness :
    vectorSlackPenalty (![(1 : ℝ), -1]) ![1, 1] ![0, 0] ![0, 0] = 0 ∧
      ¬ IsSlackEquality (![(1 : ℝ), 1]) ![0, 0] ![0, 0] := by
  refine ⟨by simp [Fin.sum_univ_two], fun h ↦ by have := h 0; norm_num at this⟩

end Witnesses

end Optimization.Qubo
