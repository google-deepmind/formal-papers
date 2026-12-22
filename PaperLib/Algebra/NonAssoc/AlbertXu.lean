/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssoc.Novikov
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.SimpleRing.Defs

import Mathlib.Data.Nat.Multiplicity
import Mathlib.RingTheory.SimpleRing.Field

/-!
# Albert–Frank–Osborn–Xu Divided-Power Novikov Algebras

This module constructs and analyzes the finite-dimensional divided-power left Novikov algebras
`LeftNovikovRing.AlbertXu R m a b` of rank `m` over a commutative ring `R`, introduced in positive
characteristic by Albert, Frank, Osborn, and Xu. All results are proved under standard Lean axioms.

## Mathematical overview

1. **Carrier, linear structure, and shifted basis** (`LeftNovikovRing.AlbertXu`):
   For `m : ℕ` and parameters `a b : R`, `LeftNovikovRing.AlbertXu R m a b` wraps `Fin m → R` as a
   free finite `R`-module of rank `m`, equipped with linear equivalences `ofVec` and `toVec`,
   canonical basis `basis R m a b : Module.Basis (Fin m) R (AlbertXu R m a b)`, and integer-shifted
   divided-power basis elements `y R m a b k` (`-1 ≤ k ≤ m - 2`, vanishing outside this range)
   where `basis r` corresponds to `y (r - 1)`.
2. **Deformed divided-power multiplication**:
   On standard basis elements `e_r = basis r` and `e_s = basis s` (`r, s : Fin m`), multiplication
   is defined `R`-bilinearly by:
   - `e_0 * e_0 = a • e_{m - 1}`,
   - `e_0 * e_1 = e_0 + b • e_{m - 1}` (when `2 ≤ m`),
   - `e_r * e_s = ((r + s - 1).choose (s - 1) : R) • e_{r + s - 1}` when `1 ≤ s`,
     `r + s - 1 < m`, and `(r, s) ∉ {(0, 0), (0, 1)}`, and `0` otherwise.
   Equivalently, on the shifted basis `{y_{-1}, y_0, …, y_{m - 2}}`, one has
   `y_{-1} * y_{-1} = a • y_{m - 2}`, `y_{-1} * y_0 = y_{-1} + b • y_{m - 2}`,
   `y_i * y_{-1} = 0` for `i ≥ 0`, and `y_i * y_j = ((i + j + 1).choose j : R) • y_{i + j}` for
   `j ≥ 0` and `(i, j) ≠ (-1, 0)`.
3. **Left Novikov structure for binomial-vanishing ranks and prime powers**:
   Right-commutativity `(x * y) * z = (x * z) * y` holds unconditionally for every `m : ℕ` and
   every commutative ring `R` (`mul_right_comm_unconditional`). Left-symmetry of the associator
   holds whenever `((m.choose k : ℕ) : R) = 0` for all `1 ≤ k < m`
   (`leftNovikovRingOfChooseEqZero`). In particular, when `p` is prime and `[CharP R p]`,
   `AlbertXu R (p ^ n) a b` is canonically a `LeftNovikovRing` and `LeftNovikovAlgebra R` for every
   `n : ℕ`.
4. **Simplicity, non-associativity, and non-left-quasiregularity**:
   - Over a field `F` of characteristic `p`, `AlbertXu F (p ^ n) a b` is a simple non-unital
     non-associative ring (`IsSimpleRing`) whenever `(1 ≤ n ∧ (2 < p ∨ 2 ≤ n ∨ a ≠ 0 ∨ b ≠ 0))` or
     `(n = 0 ∧ a ≠ 0)` (`isSimpleRing`, `isSimpleRing_of_two_lt_prime`). Remarkably, for
     `p ^ n ≥ 2` under these conditions, every additive two-sided ring ideal automatically absorbs
     `F`-scalars.
   - Whenever `[Nontrivial R]` and `3 ≤ m`, `AlbertXu R m a b` is non-associative
     (`exists_mul_assoc_ne`); hence for `m = p ^ n ≥ 3` in characteristic `p`, it admits no left
     multiplicative identity (`not_exists_left_id`).
   - Right multiplication by `y_0 = basis 1` acts as
     `x * basis 1 = x + (toVec x 0 * b) • basis (m - 1)` (`mul_basis_one`). Consequently, for
     `[Nontrivial R]` and `3 ≤ m`, `y_0` is not left quasiregular: there is no `x` satisfying
     `basis 1 + x = x * basis 1` (`not_exists_add_eq_mul_basis_one`,
     `not_exists_add_eq_mul_y_zero`). For `m = 1` over a field with `a ≠ 0`, `a⁻¹ • basis 0` is a
     non-left-quasiregular idempotent (`not_exists_add_eq_mul_rank_one`).

## Main declarations

* `LeftNovikovRing.AlbertXu`, `LeftNovikovRing.AlbertXu.ofVec`, `LeftNovikovRing.AlbertXu.toVec`,
  `LeftNovikovRing.AlbertXu.basis`, `LeftNovikovRing.AlbertXu.finrank_eq`,
  `LeftNovikovRing.AlbertXu.y`.
* `LeftNovikovRing.AlbertXu.instNonUnitalNonAssocRing`, `LeftNovikovRing.AlbertXu.basis_mul_basis`,
  `LeftNovikovRing.AlbertXu.y_neg_one_mul_y_neg_one`,
  `LeftNovikovRing.AlbertXu.y_neg_one_mul_y_zero`,
  `LeftNovikovRing.AlbertXu.y_mul_y_neg_one`, `LeftNovikovRing.AlbertXu.y_mul_y_of_nonneg`.
* `LeftNovikovRing.AlbertXu.mul_right_comm_unconditional`,
  `LeftNovikovRing.AlbertXu.leftNovikovRingOfChooseEqZero`,
  `LeftNovikovRing.AlbertXu.leftNovikovAlgebraOfChooseEqZero`,
  `LeftNovikovRing.AlbertXu.instLeftNovikovRing`,
  `LeftNovikovRing.AlbertXu.instLeftNovikovAlgebra`.
* `LeftNovikovRing.AlbertXu.mul_basis_one`, `LeftNovikovRing.AlbertXu.exists_mul_assoc_ne`,
  `LeftNovikovRing.AlbertXu.not_exists_left_id`,
  `LeftNovikovRing.AlbertXu.not_exists_add_eq_mul_basis_one`,
  `LeftNovikovRing.AlbertXu.not_exists_add_eq_mul_y_zero`,
  `LeftNovikovRing.AlbertXu.not_exists_add_eq_mul_rank_one`,
  `LeftNovikovRing.AlbertXu.isSimpleRing_of_three_le_pow`,
  `LeftNovikovRing.AlbertXu.isSimpleRing_of_two_lt_prime`,
  `LeftNovikovRing.AlbertXu.isSimpleRing`.

## References

* A. S. Panasenko, *On radicals of Novikov algebras*, arXiv:2212.13358 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace LeftNovikovRing

/-- The Albert–Frank–Osborn–Xu divided-power algebra carrier `A_m(a, b)` of rank `m` over `R`
with deformation scalars `a, b : R`. -/
@[ext]
structure AlbertXu (R : Type*) (m : ℕ) (a b : R) where
  /-- Wraps a coordinate vector `Fin m → R` into `AlbertXu R m a b`. -/
  raw ::
  /-- Underlying coordinate vector in `Fin m → R`. -/
  val : Fin m → R

namespace AlbertXu

/-! ### 1. Carrier, module structure, basis, and degree-shifted basis -/

section ModuleStructure
variable {R : Type*} {m : ℕ} {a b : R}

/-- Zero element of `AlbertXu R m a b`. -/
instance instZero [Zero R] : Zero (AlbertXu R m a b) := ⟨⟨0⟩⟩

/-- Default inhabited element `0` of `AlbertXu R m a b`. -/
instance instInhabited [Zero R] : Inhabited (AlbertXu R m a b) := ⟨0⟩

/-- Pointwise addition on `AlbertXu R m a b`. -/
instance instAdd [Add R] : Add (AlbertXu R m a b) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Pointwise negation on `AlbertXu R m a b`. -/
instance instNeg [Neg R] : Neg (AlbertXu R m a b) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Pointwise subtraction on `AlbertXu R m a b`. -/
instance instSub [Sub R] : Sub (AlbertXu R m a b) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Coordinatewise scalar multiplication on `AlbertXu R m a b`. -/
instance instSMul {S : Type*} [SMul S R] : SMul S (AlbertXu R m a b) :=
  ⟨fun s x ↦ ⟨s • x.val⟩⟩

@[simp, grind =] theorem zero_val [Zero R] : (0 : AlbertXu R m a b).val = 0 := by rfl

@[simp, grind =] theorem add_val [Add R] (x y : AlbertXu R m a b) :
    (x + y).val = x.val + y.val := by rfl

@[simp, grind =] theorem neg_val [Neg R] (x : AlbertXu R m a b) : (-x).val = -x.val := by rfl

@[simp, grind =] theorem sub_val [Sub R] (x y : AlbertXu R m a b) :
    (x - y).val = x.val - y.val := by rfl

@[simp, grind =] theorem smul_val {S : Type*} [SMul S R] (s : S) (x : AlbertXu R m a b) :
    (s • x).val = s • x.val := by rfl

@[simp, grind =] theorem zero_val_apply [Zero R] (i : Fin m) :
    (0 : AlbertXu R m a b).val i = 0 := by rfl

@[simp, grind =] theorem add_val_apply [Add R] (x y : AlbertXu R m a b) (i : Fin m) :
    (x + y).val i = x.val i + y.val i := by rfl

@[simp, grind =] theorem neg_val_apply [Neg R] (x : AlbertXu R m a b) (i : Fin m) :
    (-x).val i = -x.val i := by rfl

@[simp, grind =] theorem sub_val_apply [Sub R] (x y : AlbertXu R m a b) (i : Fin m) :
    (x - y).val i = x.val i - y.val i := by rfl

@[simp, grind =] theorem smul_val_apply {S : Type*} [SMul S R] (s : S) (x : AlbertXu R m a b)
    (i : Fin m) : (s • x).val i = s • x.val i := by rfl

/-- Additive commutative group structure on `AlbertXu R m a b`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (AlbertXu R m a b) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ AlbertXu.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] theorem sum_val [AddCommGroup R] {ι : Type*} (s : Finset ι) (f : ι → AlbertXu R m a b) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ hi ih => simp [Finset.sum_insert hi, ih]

@[simp] theorem sum_val_apply [AddCommGroup R] {ι : Type*} (s : Finset ι)
    (f : ι → AlbertXu R m a b) (j : Fin m) :
    (∑ i ∈ s, f i).val j = ∑ i ∈ s, (f i).val j := by
  rw [sum_val, Finset.sum_apply]

/-- `AlbertXu R m a b` is nontrivial whenever `R` is nontrivial and `m ≠ 0`. -/
instance instNontrivial [Nontrivial R] [NeZero m] :
    Nontrivial (AlbertXu R m a b) := by
  obtain ⟨r₁, r₂, hr⟩ := exists_pair_ne R
  exact ⟨⟨⟨fun _ ↦ r₁⟩, ⟨fun _ ↦ r₂⟩, fun h ↦
    hr (congrFun (congrArg val h) ⟨0, NeZero.pos m⟩)⟩⟩

/-- `AlbertXu R 0 a b` is a subsingleton. -/
instance instSubsingletonZero {R : Type*} (a b : R) : Subsingleton (AlbertXu R 0 a b) :=
  ⟨fun x y ↦ AlbertXu.ext (Subsingleton.elim x.val y.val)⟩

end ModuleStructure

section LinearEquiv
variable {R : Type*} [Ring R] {m : ℕ} {a b : R}

/-- `R`-module structure on `AlbertXu R m a b`. -/
instance instModule : Module R (AlbertXu R m a b) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ AlbertXu.ext) (fun _ _ ↦ rfl)

/-- Canonical `R`-linear equivalence wrapping `Fin m → R` into `AlbertXu R m a b`. -/
def ofVec : (Fin m → R) ≃ₗ[R] AlbertXu R m a b where
  toFun v := ⟨v⟩
  invFun := val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `R`-linear equivalence unwrapping `AlbertXu R m a b` to `Fin m → R`. -/
def toVec : AlbertXu R m a b ≃ₗ[R] (Fin m → R) := ofVec.symm

/-- `toVec` is the inverse of `ofVec`. -/
theorem toVec_def : (toVec : AlbertXu R m a b ≃ₗ[R] (Fin m → R)) = ofVec.symm := by rfl

@[simp, grind =] theorem val_ofVec (v : Fin m → R) :
    (ofVec (m := m) (a := a) (b := b) v).val = v := by rfl

@[simp, grind =] theorem toVec_apply (x : AlbertXu R m a b) : toVec x = x.val := by rfl

@[simp, grind =] theorem ofVec_val (x : AlbertXu R m a b) : ofVec x.val = x := by rfl

@[grind =] theorem toVec_ofVec (v : Fin m → R) :
    toVec (ofVec (m := m) (a := a) (b := b) v) = v := by rfl

@[grind =] theorem ofVec_toVec (x : AlbertXu R m a b) : ofVec (toVec x) = x := by rfl

@[simp] theorem ofVec_symm :
    (ofVec : (Fin m → R) ≃ₗ[R] AlbertXu R m a b).symm = toVec := by rfl

@[simp] theorem toVec_symm :
    (toVec : AlbertXu R m a b ≃ₗ[R] (Fin m → R)).symm = ofVec := by rfl

end LinearEquiv

section Basis
variable (R : Type*) [Ring R] (m : ℕ) (a b : R)

/-- Standard `R`-basis `{e_0, …, e_{m - 1}}` of `AlbertXu R m a b`. -/
noncomputable def basis : Module.Basis (Fin m) R (AlbertXu R m a b) :=
  (Pi.basisFun R (Fin m)).map ofVec

/-- Explicit definition of `basis` via `Pi.basisFun` and `ofVec`. -/
theorem basis_def : basis R m a b = (Pi.basisFun R (Fin m)).map ofVec := by rfl

variable {R m a b}

@[simp] theorem toVec_basis_apply (r s : Fin m) :
    toVec (basis R m a b r) s = if s = r then 1 else 0 := by
  classical
  change (Pi.basisFun R (Fin m) r) s = if s = r then 1 else 0
  rw [Pi.basisFun_apply, Pi.single_apply]

@[simp] theorem val_basis_apply (r s : Fin m) :
    (basis R m a b r).val s = if s = r then 1 else 0 :=
  toVec_basis_apply (a := a) (b := b) r s

@[simp] theorem basis_repr_apply (x : AlbertXu R m a b) (r : Fin m) :
    (basis R m a b).repr x r = toVec x r := by
  simp [basis]

/-- Coordinate expansion of any element of `AlbertXu R m a b` along `basis`. -/
theorem eq_sum_basis (x : AlbertXu R m a b) :
    x = ∑ r : Fin m, toVec x r • basis R m a b r := by
  simpa [basis_repr_apply] using ((basis R m a b).sum_repr x).symm

/-- `AlbertXu R m a b` is a free `R`-module. -/
instance instModuleFree : Module.Free R (AlbertXu R m a b) :=
  Module.Free.of_basis (basis R m a b)

/-- `AlbertXu R m a b` is a finitely generated `R`-module (hence `FiniteDimensional` over any
division ring or field). -/
instance instModuleFinite : Module.Finite R (AlbertXu R m a b) :=
  Module.Finite.of_basis (basis R m a b)

/-- The `R`-module `finrank` of `AlbertXu R m a b` equals `m`. -/
@[simp] theorem finrank_eq [StrongRankCondition R] (m : ℕ) (a b : R) :
    Module.finrank R (AlbertXu R m a b) = m := by
  rw [Module.finrank_eq_card_basis (basis R m a b), Fintype.card_fin]

/-- Basis elements of `AlbertXu R m a b` are nonzero over any nontrivial ring. -/
theorem basis_ne_zero [Nontrivial R] (r : Fin m) : basis R m a b r ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg val h) r
  simp at h1

end Basis

section ShiftedBasis

/-- Degree-shifted divided-power basis element `y_k` (`k : ℤ`) of `AlbertXu R m a b`, equal to
`basis R m a b ⟨(k + 1).toNat, _⟩` for `-1 ≤ k ≤ m - 2` and `0` outside this range. -/
noncomputable def y (R : Type*) [CommRing R] (m : ℕ) (a b : R) (k : ℤ) : AlbertXu R m a b :=
  if hk : -1 ≤ k ∧ k + 1 < (m : ℤ) then
    basis R m a b ⟨(k + 1).toNat, by omega⟩
  else
    0

/-- Unapplied definition of `y`. -/
theorem y_def (R : Type*) [CommRing R] (m : ℕ) (a b : R) :
    y R m a b = fun k : ℤ ↦
      if hk : -1 ≤ k ∧ k + 1 < (m : ℤ) then
        basis R m a b ⟨(k + 1).toNat, by omega⟩
      else 0 := by rfl

theorem y_eq_basis {R : Type*} [CommRing R] {m : ℕ} (a b : R) {k : ℤ}
    (hk1 : -1 ≤ k) (hk2 : k + 1 < (m : ℤ)) :
    y R m a b k = basis R m a b ⟨(k + 1).toNat, by omega⟩ := by
  rw [y, dite_eq_left_of_eq_true (eq_true ⟨hk1, hk2⟩)]

@[simp] theorem y_of_lt_neg_one {R : Type*} [CommRing R] {m : ℕ} (a b : R) {k : ℤ}
    (hk : k < -1) : y R m a b k = 0 := by
  have hnot : ¬(-1 ≤ k ∧ k + 1 < (m : ℤ)) := by omega
  rw [y, dite_eq_right_of_eq_false (eq_false hnot)]

@[simp] theorem y_of_le_add_one {R : Type*} [CommRing R] {m : ℕ} (a b : R) {k : ℤ}
    (hk : (m : ℤ) ≤ k + 1) : y R m a b k = 0 := by
  have hnot : ¬(-1 ≤ k ∧ k + 1 < (m : ℤ)) := by omega
  rw [y, dite_eq_right_of_eq_false (eq_false hnot)]

theorem basis_eq_y {R : Type*} [CommRing R] {m : ℕ} (a b : R) (r : Fin m) :
    basis R m a b r = y R m a b ((r.val : ℤ) - 1) := by
  have hrlt : r.val < m := r.isLt
  rw [y_eq_basis a b (by omega) (by omega)]
  congr 1
  ext
  simp

end ShiftedBasis

/-! ### 2. Deformed divided-power multiplication -/

section Multiplication
variable {R : Type*} [CommRing R] {m : ℕ} {a b : R}

/-- Bilinear multiplication instance on `AlbertXu R m a b`. -/
noncomputable instance instMul : Mul (AlbertXu R m a b) where
  mul x z := ∑ r : Fin m, ∑ s : Fin m, (x.val r * z.val s) •
    (if r.val = 0 ∧ s.val = 0 then
      a • basis R m a b ⟨m - 1, by have := r.isLt; omega⟩
    else if r.val = 0 ∧ s.val = 1 then
      basis R m a b ⟨0, by have := r.isLt; omega⟩ +
        b • basis R m a b ⟨m - 1, by have := r.isLt; omega⟩
    else if h : 1 ≤ s.val ∧ r.val + s.val - 1 < m then
      ((r.val + s.val - 1).choose (s.val - 1) : R) •
        basis R m a b ⟨r.val + s.val - 1, h.2⟩
    else
      0)

/-- Product of two standard basis elements `e_r` and `e_s` in `AlbertXu R m a b`. -/
private noncomputable def basisMul (m : ℕ) (a b : R) (r s : Fin m) : AlbertXu R m a b :=
  if r.val = 0 ∧ s.val = 0 then
    a • basis R m a b ⟨m - 1, by have := r.isLt; omega⟩
  else if r.val = 0 ∧ s.val = 1 then
    basis R m a b ⟨0, by have := r.isLt; omega⟩ +
      b • basis R m a b ⟨m - 1, by have := r.isLt; omega⟩
  else if h : 1 ≤ s.val ∧ r.val + s.val - 1 < m then
    ((r.val + s.val - 1).choose (s.val - 1) : R) •
      basis R m a b ⟨r.val + s.val - 1, h.2⟩
  else
    0

/-- Coordinate expansion of multiplication on `AlbertXu R m a b`. -/
private theorem mul_eq_sum_basisMul (x z : AlbertXu R m a b) :
    x * z = ∑ r : Fin m, ∑ s : Fin m, (x.val r * z.val s) • basisMul m a b r s := by rfl

/-- Distributive non-unital non-associative ring structure on `AlbertXu R m a b`. -/
noncomputable instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (AlbertXu R m a b) where
  __ := (inferInstance : AddCommGroup (AlbertXu R m a b))
  left_distrib x y z := by
    simp only [mul_eq_sum_basisMul, add_val_apply, mul_add, add_smul, Finset.sum_add_distrib]
  right_distrib x y z := by
    simp only [mul_eq_sum_basisMul, add_val_apply, add_mul, add_smul, Finset.sum_add_distrib]
  zero_mul x := by simp [mul_eq_sum_basisMul]
  mul_zero x := by simp [mul_eq_sum_basisMul]

/-- Scalar tower compatibility `c • (x * y) = (c • x) * y` on `AlbertXu R m a b`. -/
instance instIsScalarTower : IsScalarTower R (AlbertXu R m a b) (AlbertXu R m a b) where
  smul_assoc c x y := by
    simp only [mul_eq_sum_basisMul, smul_val_apply, smul_eq_mul, Finset.smul_sum, mul_assoc,
      mul_smul]

/-- Right scalar compatibility `c • (x * y) = x * (c • y)` on `AlbertXu R m a b`. -/
instance instSMulCommClass : SMulCommClass R (AlbertXu R m a b) (AlbertXu R m a b) where
  smul_comm c x y := by
    simp only [mul_eq_sum_basisMul, smul_val_apply, smul_eq_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_smul, mul_left_comm]

private theorem basis_mul_basis_eq_basisMul (r s : Fin m) :
    basis R m a b r * basis R m a b s = basisMul m a b r s := by
  classical
  rw [mul_eq_sum_basisMul, Finset.sum_eq_single r, Finset.sum_eq_single s]
  · simp
  · intro s' _ hs'
    rw [val_basis_apply, val_basis_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hs', mul_zero,
      zero_smul]
  · intro hs
    exact False.elim (hs (Finset.mem_univ s))
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun s' _ ↦ ?_
    rw [val_basis_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hr', zero_mul, zero_smul]
  · intro hr
    exact False.elim (hr (Finset.mem_univ r))

/-- Explicit multiplication formula on standard basis elements `basis r * basis s`. -/
theorem basis_mul_basis (r s : Fin m) :
    basis R m a b r * basis R m a b s =
      if r.val = 0 ∧ s.val = 0 then
        a • basis R m a b ⟨m - 1, by have := r.isLt; omega⟩
      else if r.val = 0 ∧ s.val = 1 then
        basis R m a b ⟨0, by have := r.isLt; omega⟩ +
          b • basis R m a b ⟨m - 1, by have := r.isLt; omega⟩
      else if h : 1 ≤ s.val ∧ r.val + s.val - 1 < m then
        ((r.val + s.val - 1).choose (s.val - 1) : R) •
          basis R m a b ⟨r.val + s.val - 1, h.2⟩
      else
        0 :=
  basis_mul_basis_eq_basisMul r s

@[simp] theorem basis_zero_mul_basis_zero (hm : 1 ≤ m) :
    basis R m a b ⟨0, by omega⟩ * basis R m a b ⟨0, by omega⟩ =
      a • basis R m a b ⟨m - 1, by omega⟩ := by
  rw [basis_mul_basis]
  simp

theorem basis_zero_mul_basis_one (hm : 2 ≤ m) :
    basis R m a b ⟨0, by omega⟩ * basis R m a b ⟨1, by omega⟩ =
      basis R m a b ⟨0, by omega⟩ + b • basis R m a b ⟨m - 1, by omega⟩ := by
  rw [basis_mul_basis]
  simp

@[simp] theorem basis_mul_basis_zero {r : Fin m} (hr : 1 ≤ r.val) :
    basis R m a b r * basis R m a b ⟨0, by have := r.isLt; omega⟩ = 0 := by
  rw [basis_mul_basis]
  have hr0 : r.val ≠ 0 := by omega
  simp [hr0]

@[simp] theorem basis_zero_mul_basis_of_two_le {s : Fin m} (hs : 2 ≤ s.val) :
    basis R m a b ⟨0, by have := s.isLt; omega⟩ * basis R m a b s =
      basis R m a b ⟨s.val - 1, by have := s.isLt; omega⟩ := by
  have hslt : s.val < m := s.isLt
  have hs0 : s.val ≠ 0 := by omega
  have hs1 : s.val ≠ 1 := by omega
  have hcond : 1 ≤ s.val ∧ s.val - 1 < m := by omega
  rw [basis_mul_basis]
  simp only [true_and, hs0, hs1, ↓reduceIte, zero_add]
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  simp

@[simp] theorem basis_mul_basis_one {r : Fin m} (hr : 1 ≤ r.val) :
    basis R m a b r * basis R m a b ⟨1, by have := r.isLt; omega⟩ = basis R m a b r := by
  have hrlt : r.val < m := r.isLt
  have hr0 : r.val ≠ 0 := by omega
  have hcond : 1 ≤ 1 ∧ r.val + 1 - 1 < m := ⟨le_refl 1, by omega⟩
  rw [basis_mul_basis]
  simp only [hr0, false_and, ↓reduceIte]
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  simp

theorem basis_mul_basis_of_pos {r s : Fin m} (hr : 1 ≤ r.val) (hs : 1 ≤ s.val) :
    basis R m a b r * basis R m a b s =
      if h : r.val + s.val - 1 < m then
        ((r.val + s.val - 1).choose (s.val - 1) : R) •
          basis R m a b ⟨r.val + s.val - 1, h⟩
      else 0 := by
  have hr0 : r.val ≠ 0 := by omega
  rw [basis_mul_basis]
  simp [hr0, hs]

/-- Shifted-basis product `y_{-1} * y_{-1} = a • y_{m - 2}` when `1 ≤ m`. -/
@[simp] theorem y_neg_one_mul_y_neg_one (hm : 1 ≤ m) (a b : R) :
    y R m a b (-1) * y R m a b (-1) = a • y R m a b ((m : ℤ) - 2) := by
  rw [y_eq_basis a b (le_refl (-1)) (by omega), y_eq_basis a b (by omega) (by omega)]
  have hidx : (⟨((m : ℤ) - 2 + 1).toNat, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
    ext; simp; omega
  rw [hidx]
  exact basis_zero_mul_basis_zero (R := R) (a := a) (b := b) hm

/-- Shifted-basis product `y_{-1} * y_0 = y_{-1} + b • y_{m - 2}` when `2 ≤ m`. -/
@[simp] theorem y_neg_one_mul_y_zero (hm : 2 ≤ m) (a b : R) :
    y R m a b (-1) * y R m a b 0 = y R m a b (-1) + b • y R m a b ((m : ℤ) - 2) := by
  rw [y_eq_basis a b (le_refl (-1)) (by omega), y_eq_basis a b (by omega) (by omega),
    y_eq_basis a b (by omega) (by omega)]
  have hidx : (⟨((m : ℤ) - 2 + 1).toNat, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
    ext; simp; omega
  rw [hidx]
  exact basis_zero_mul_basis_one (R := R) (a := a) (b := b) hm

/-- Shifted-basis product `y_i * y_{-1} = 0` for `0 ≤ i`. -/
@[simp] theorem y_mul_y_neg_one {i : ℤ} (hi : 0 ≤ i) (a b : R) :
    y R m a b i * y R m a b (-1) = 0 := by
  by_cases hm : 1 ≤ m
  · by_cases hi2 : i + 1 < (m : ℤ)
    · rw [y_eq_basis a b (by omega) hi2, y_eq_basis a b (le_refl (-1)) (by omega)]
      have hpos : 1 ≤ (⟨(i + 1).toNat, by omega⟩ : Fin m).val := by simp; omega
      exact basis_mul_basis_zero hpos
    · rw [y_of_le_add_one a b (by omega), zero_mul]
  · have hm0 : m = 0 := by omega
    subst hm0
    exact Subsingleton.elim _ _

/-- Shifted-basis divided-power formula `y_i * y_j = C(i + j + 1, j) • y_{i + j}` for `-1 ≤ i`,
`0 ≤ j ≤ m - 2`, and `(i, j) ≠ (-1, 0)`. -/
theorem y_mul_y_of_nonneg {i j : ℤ} (hi1 : -1 ≤ i) (hi2 : i ≤ (m : ℤ) - 2)
    (hj1 : 0 ≤ j) (hj2 : j ≤ (m : ℤ) - 2) (hne : ¬(i = -1 ∧ j = 0)) (a b : R) :
    y R m a b i * y R m a b j =
      ((i + j + 1).toNat.choose j.toNat : R) • y R m a b (i + j) := by
  rw [y_eq_basis a b hi1 (by omega), y_eq_basis a b (by omega) (by omega), basis_mul_basis]
  have hnot00 : ¬((i + 1).toNat = 0 ∧ (j + 1).toNat = 0) := by omega
  have hnot01 : ¬((i + 1).toNat = 0 ∧ (j + 1).toNat = 1) := by omega
  have hs1 : 1 ≤ (j + 1).toNat := by omega
  have hsum : (i + 1).toNat + (j + 1).toNat - 1 = (i + j + 1).toNat := by omega
  have hjnat : (j + 1).toNat - 1 = j.toNat := by omega
  simp only [hnot00, hnot01, ↓reduceIte]
  by_cases hlt : (i + 1).toNat + (j + 1).toNat - 1 < m
  · rw [dite_eq_left_of_eq_true (eq_true ⟨hs1, hlt⟩), y_eq_basis a b (by omega) (by omega)]
    congr 1
    · rw [hsum, hjnat]
    · congr 1; ext; simp; omega
  · have hnot : ¬(1 ≤ (j + 1).toNat ∧ (i + 1).toNat + (j + 1).toNat - 1 < m) :=
      fun h ↦ hlt h.2
    rw [dite_eq_right_of_eq_false (eq_false hnot), y_of_le_add_one a b (by omega), smul_zero]

/-- `R`-trilinear extension principle on `AlbertXu R m a b`: two trilinear expressions in
`(x, y, z)` agree everywhere if they agree on all basis triples `(basis r, basis s, basis t)`. -/
private theorem trilinear_ext_basis
    (F G : AlbertXu R m a b →ₗ[R] AlbertXu R m a b →ₗ[R] AlbertXu R m a b →ₗ[R]
      AlbertXu R m a b)
    (h : ∀ r s t : Fin m, F (basis R m a b r) (basis R m a b s) (basis R m a b t) =
      G (basis R m a b r) (basis R m a b s) (basis R m a b t))
    (x y z : AlbertXu R m a b) : F x y z = G x y z :=
  DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun
    ((basis R m a b).ext fun r ↦ (basis R m a b).ext fun s ↦ (basis R m a b).ext fun t ↦ h r s t)
    x) y) z

end Multiplication

/-! ### 3. Right-commutativity and left Novikov structure in prime-power rank -/

section NovikovStructure
variable {R : Type*} [CommRing R] {m : ℕ} {a b : R}

/-- Trinomial rearrangement `C(u + v, v) * C(u + v + w, w) = C(u + w, w) * C(u + v + w, v)`. -/
private theorem choose_trinomial_comm (u v w : ℕ) :
    (u + v).choose v * (u + v + w).choose w =
      (u + w).choose w * (u + v + w).choose v := by
  apply Nat.mul_right_cancel (by positivity : 0 < u.factorial * v.factorial * w.factorial)
  have h1 := Nat.add_choose_mul_factorial_mul_factorial u v
  have h2 := Nat.add_choose_mul_factorial_mul_factorial (u + v) w
  have h3 := Nat.add_choose_mul_factorial_mul_factorial u w
  have h4 := Nat.add_choose_mul_factorial_mul_factorial (u + w) v
  rw [show u + w + v = u + v + w by omega] at h4
  calc (u + v).choose v * (u + v + w).choose w * (u.factorial * v.factorial * w.factorial)
      = (u + v + w).choose w * ((u + v).choose v * u.factorial * v.factorial) * w.factorial := by
          ring
    _ = (u + v + w).factorial := by rw [h1, h2]
    _ = (u + v + w).choose v * ((u + w).choose w * u.factorial * w.factorial) * v.factorial := by
          rw [← h4, ← h3]
    _ = (u + w).choose w * (u + v + w).choose v *
          (u.factorial * v.factorial * w.factorial) := by ring

/-- Factorial identity underlying left-symmetry on positive-degree basis triples (`1 ≤ r, s`,
`2 ≤ t`). -/
private theorem choose_assoc_pos_identity {r s t : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 2 ≤ t) :
    (r + s - 1).choose (s - 1) * (r + s + t - 2).choose (t - 1) +
        (r + s + t - 2).choose (t - 2) * (r + s).choose r =
      (s + t - 1).choose (t - 1) * (r + s + t - 2).choose (s + t - 2) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
  obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [show r' + 1 + (s' + 1) - 1 = r' + 1 + s' by omega, show s' + 1 - 1 = s' by omega,
    show r' + 1 + (s' + 1) + (t' + 2) - 2 = (r' + 1 + s') + (t' + 1) by omega,
    show t' + 2 - 1 = t' + 1 by omega, show t' + 2 - 2 = t' by omega,
    show s' + 1 + (t' + 2) - 1 = (s' + 1) + (t' + 1) by omega,
    show s' + 1 + (t' + 2) - 2 = s' + (t' + 1) by omega]
  apply Nat.mul_right_cancel
    (by positivity : 0 < (r' + 1).factorial * (s' + 1).factorial * (t' + 1).factorial)
  have hf1 := Nat.add_choose_mul_factorial_mul_factorial (r' + 1) s'
  have hf2 := Nat.add_choose_mul_factorial_mul_factorial (r' + 1 + s') (t' + 1)
  have hf3 := Nat.add_choose_mul_factorial_mul_factorial (r' + 1 + (s' + 1)) t'
  have hf4 := Nat.add_choose_mul_factorial_mul_factorial (s' + 1) (r' + 1)
  have hf5 := Nat.add_choose_mul_factorial_mul_factorial (s' + 1) (t' + 1)
  have hf6 := Nat.add_choose_mul_factorial_mul_factorial (r' + 1) (s' + (t' + 1))
  rw [show s' + 1 + (r' + 1) = r' + 1 + (s' + 1) by omega] at hf4
  have hst_fact : (s' + 1 + (t' + 1)).factorial =
      (s' + t' + 2) * (s' + (t' + 1)).factorial := by
    rw [show s' + 1 + (t' + 1) = (s' + (t' + 1)) + 1 by omega, Nat.factorial_succ,
      show s' + (t' + 1) + 1 = s' + t' + 2 by omega]
  have hterm1 : (r' + 1 + s').choose s' * (r' + 1 + s' + (t' + 1)).choose (t' + 1) *
      ((r' + 1).factorial * (s' + 1).factorial * (t' + 1).factorial) =
      (s' + 1) * (r' + 1 + s' + (t' + 1)).factorial := by
    calc _ = (s' + 1) * ((r' + 1 + s' + (t' + 1)).choose (t' + 1) *
              ((r' + 1 + s').choose s' * (r' + 1).factorial * s'.factorial) *
              (t' + 1).factorial) := by rw [Nat.factorial_succ s']; ring
      _ = (s' + 1) * (r' + 1 + s' + (t' + 1)).factorial := by rw [hf1, hf2]
  have hterm2 : (r' + 1 + s' + (t' + 1)).choose t' * (r' + 1 + (s' + 1)).choose (r' + 1) *
      ((r' + 1).factorial * (s' + 1).factorial * (t' + 1).factorial) =
      (t' + 1) * (r' + 1 + s' + (t' + 1)).factorial := by
    calc _ = (t' + 1) * ((r' + 1 + s' + (t' + 1)).choose t' *
              ((r' + 1 + (s' + 1)).choose (r' + 1) * (s' + 1).factorial * (r' + 1).factorial) *
              t'.factorial) := by rw [Nat.factorial_succ t']; ring
      _ = (t' + 1) * (r' + 1 + s' + (t' + 1)).factorial := by
            rw [hf4, show r' + 1 + s' + (t' + 1) = (r' + 1 + (s' + 1)) + t' by omega, hf3]
  have hterm3 : (s' + 1 + (t' + 1)).choose (t' + 1) *
      (r' + 1 + s' + (t' + 1)).choose (s' + (t' + 1)) *
      ((r' + 1).factorial * (s' + 1).factorial * (t' + 1).factorial) =
      (s' + t' + 2) * (r' + 1 + s' + (t' + 1)).factorial := by
    apply Nat.mul_right_cancel (Nat.factorial_pos (s' + (t' + 1)))
    calc _ = ((s' + 1 + (t' + 1)).choose (t' + 1) * (s' + 1).factorial * (t' + 1).factorial) *
              ((r' + 1 + s' + (t' + 1)).choose (s' + (t' + 1)) * (r' + 1).factorial *
                (s' + (t' + 1)).factorial) := by ring
      _ = (s' + 1 + (t' + 1)).factorial * (r' + 1 + s' + (t' + 1)).factorial := by
            rw [hf5, show r' + 1 + s' + (t' + 1) = (r' + 1) + (s' + (t' + 1)) by omega, hf6]
      _ = (s' + t' + 2) * (r' + 1 + s' + (t' + 1)).factorial * (s' + (t' + 1)).factorial := by
            rw [hst_fact]; ring
  rw [Nat.add_mul, hterm1, hterm2, hterm3, ← Nat.add_mul]
  congr 1; omega

/-- Right-commutativity `(e_r * e_s) * e_t = (e_r * e_t) * e_s` on standard basis triples. -/
private theorem basis_mul_right_comm (r s t : Fin m) :
    (basis R m a b r * basis R m a b s) * basis R m a b t =
      (basis R m a b r * basis R m a b t) * basis R m a b s := by
  rcases r with ⟨rv, hrlt⟩; rcases s with ⟨sv, hslt⟩; rcases t with ⟨tv, htlt⟩
  by_cases hst : sv = tv
  · subst hst; rfl
  by_cases hm2 : 2 ≤ m
  · by_cases hr0 : rv = 0
    · subst hr0
      have h00_1 : (basis R m a b ⟨0, by omega⟩ * basis R m a b ⟨0, by omega⟩) *
          basis R m a b ⟨1, by omega⟩ =
          (basis R m a b ⟨0, by omega⟩ * basis R m a b ⟨1, by omega⟩) *
          basis R m a b ⟨0, by omega⟩ := by
        rw [basis_zero_mul_basis_zero (by omega), basis_zero_mul_basis_one hm2, smul_mul_assoc,
          basis_mul_basis_one (by simp; omega), add_mul, basis_zero_mul_basis_zero (by omega),
          smul_mul_assoc, basis_mul_basis_zero (by simp; omega), smul_zero, add_zero]
      have h00_k : ∀ (kv : ℕ) (hkv : kv < m), 2 ≤ kv →
          (basis R m a b ⟨0, by omega⟩ * basis R m a b ⟨0, by omega⟩) * basis R m a b ⟨kv, hkv⟩ =
            (basis R m a b ⟨0, by omega⟩ * basis R m a b ⟨kv, hkv⟩) *
              basis R m a b ⟨0, by omega⟩ := by
        intro kv hkv hk
        rw [basis_zero_mul_basis_zero (by omega), basis_zero_mul_basis_of_two_le (by simp; omega),
          smul_mul_assoc, basis_mul_basis_zero (by simp; omega),
          basis_mul_basis_of_pos (by simp; omega) (by simp; omega),
          dite_eq_right_of_eq_false (eq_false (show ¬(m - 1 + kv - 1 < m) by omega)), smul_zero]
      have h01_k : ∀ (kv : ℕ) (hkv : kv < m), 2 ≤ kv →
          (basis R m a b ⟨0, by omega⟩ * basis R m a b ⟨1, by omega⟩) * basis R m a b ⟨kv, hkv⟩ =
            (basis R m a b ⟨0, by omega⟩ * basis R m a b ⟨kv, hkv⟩) *
              basis R m a b ⟨1, by omega⟩ := by
        intro kv hkv hk
        rw [basis_zero_mul_basis_one hm2, basis_zero_mul_basis_of_two_le (by simp; omega),
          add_mul, basis_zero_mul_basis_of_two_le (by simp; omega), smul_mul_assoc,
          basis_mul_basis_one (by simp; omega),
          basis_mul_basis_of_pos (by simp; omega) (by simp; omega),
          dite_eq_right_of_eq_false (eq_false (show ¬(m - 1 + kv - 1 < m) by omega)),
          smul_zero, add_zero]
      rcases eq_or_ne sv 0 with rfl | hs0
      · rcases eq_or_ne tv 1 with rfl | ht1
        · exact h00_1
        · exact h00_k tv htlt (by omega)
      · rcases eq_or_ne tv 0 with rfl | ht0
        · rcases eq_or_ne sv 1 with rfl | hs1
          · exact h00_1.symm
          · exact (h00_k sv hslt (by omega)).symm
        · rcases eq_or_ne sv 1 with rfl | hs1
          · exact h01_k tv htlt (by omega)
          · rcases eq_or_ne tv 1 with rfl | ht1
            · exact (h01_k sv hslt (by omega)).symm
            · rw [basis_zero_mul_basis_of_two_le (by simp; omega),
                basis_zero_mul_basis_of_two_le (by simp; omega),
                basis_mul_basis_of_pos (by simp; omega) (by simp; omega),
                basis_mul_basis_of_pos (by simp; omega) (by simp; omega)]
              by_cases hlt : sv - 1 + tv - 1 < m
              · rw [dite_eq_left_of_eq_true (eq_true hlt),
                  dite_eq_left_of_eq_true (eq_true (show tv - 1 + sv - 1 < m by omega))]
                congr 1
                · congr 1
                  change (sv - 1 + tv - 1).choose (tv - 1) = (tv - 1 + sv - 1).choose (sv - 1)
                  rw [show sv - 1 + tv - 1 = tv - 1 + sv - 1 by omega]
                  exact Nat.choose_symm_of_eq_add (by omega)
                · exact congrArg _ (Fin.ext (show sv - 1 + tv - 1 = tv - 1 + sv - 1 by omega))
              · rw [dite_eq_right_of_eq_false (eq_false hlt),
                  dite_eq_right_of_eq_false (eq_false (show ¬(tv - 1 + sv - 1 < m) by omega))]
    · have hr1 : 1 ≤ rv := by omega
      have hpos_zero : ∀ (uv : ℕ) (huv : uv < m),
          (basis R m a b ⟨rv, hrlt⟩ * basis R m a b ⟨0, by omega⟩) * basis R m a b ⟨uv, huv⟩ =
            (basis R m a b ⟨rv, hrlt⟩ * basis R m a b ⟨uv, huv⟩) *
              basis R m a b ⟨0, by omega⟩ := by
        intro uv huv
        rw [basis_mul_basis_zero hr1, zero_mul]
        rcases eq_or_ne uv 0 with rfl | hu0
        · rw [basis_mul_basis_zero hr1, zero_mul]
        · rw [basis_mul_basis_of_pos hr1 (by simp; omega)]
          split_ifs with hlt
          · rw [smul_mul_assoc, basis_mul_basis_zero (by simp; omega), smul_zero]
          · rw [zero_mul]
      rcases eq_or_ne sv 0 with rfl | hs0
      · exact hpos_zero tv htlt
      · rcases eq_or_ne tv 0 with rfl | ht0
        · exact (hpos_zero sv hslt).symm
        · have hs1 : 1 ≤ sv := by omega
          have ht1 : 1 ≤ tv := by omega
          by_cases htot : rv + sv + tv - 2 < m
          · rw [basis_mul_basis_of_pos hr1 hs1,
              dite_eq_left_of_eq_true (eq_true (show rv + sv - 1 < m by omega)),
              smul_mul_assoc, basis_mul_basis_of_pos (by simp; omega) ht1,
              basis_mul_basis_of_pos hr1 ht1,
              dite_eq_left_of_eq_true (eq_true (show rv + tv - 1 < m by omega)),
              smul_mul_assoc, basis_mul_basis_of_pos (by simp; omega) hs1,
              dite_eq_left_of_eq_true (eq_true (show rv + sv - 1 + tv - 1 < m by omega)),
              dite_eq_left_of_eq_true (eq_true (show rv + tv - 1 + sv - 1 < m by omega)),
              smul_smul, smul_smul]
            congr 1
            · rw [← Nat.cast_mul, ← Nat.cast_mul]; congr 1
              change (rv + sv - 1).choose (sv - 1) * (rv + sv - 1 + tv - 1).choose (tv - 1) =
                (rv + tv - 1).choose (tv - 1) * (rv + tv - 1 + sv - 1).choose (sv - 1)
              rw [show rv + sv - 1 + tv - 1 = rv + (sv - 1) + (tv - 1) by omega,
                show rv + tv - 1 + sv - 1 = rv + (sv - 1) + (tv - 1) by omega,
                show rv + sv - 1 = rv + (sv - 1) by omega,
                show rv + tv - 1 = rv + (tv - 1) by omega]
              exact choose_trinomial_comm rv (sv - 1) (tv - 1)
            · exact congrArg _ (Fin.ext (show rv + sv - 1 + tv - 1 = rv + tv - 1 + sv - 1 by omega))
          · have hzero : ∀ (u v : ℕ) (hu : u < m) (hv : v < m), 1 ≤ u → 1 ≤ v →
                ¬(rv + u + v - 2 < m) →
                (basis R m a b ⟨rv, hrlt⟩ * basis R m a b ⟨u, hu⟩) *
                  basis R m a b ⟨v, hv⟩ = 0 := by
              intro u v hu hv hu1 hv1 hnot
              rw [basis_mul_basis_of_pos hr1 hu1]
              by_cases hlt_ru : rv + u - 1 < m
              · rw [dite_eq_left_of_eq_true (eq_true hlt_ru), smul_mul_assoc,
                  basis_mul_basis_of_pos (by simp; omega) hv1,
                  dite_eq_right_of_eq_false (eq_false (show ¬(rv + u - 1 + v - 1 < m) by omega)),
                  smul_zero]
              · rw [dite_eq_right_of_eq_false (eq_false hlt_ru), zero_mul]
            rw [hzero sv tv hslt htlt hs1 ht1 htot, hzero tv sv htlt hslt ht1 hs1 (by omega)]
  · exact False.elim (hst (by omega))

/-- Bundled trilinear map `(x, y, z) ↦ (x * y) * z`. -/
private noncomputable def mulLeftAssocLinear (m : ℕ) (a b : R) :
    AlbertXu R m a b →ₗ[R] AlbertXu R m a b →ₗ[R] AlbertXu R m a b →ₗ[R]
      AlbertXu R m a b where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦ (x * y) * z
          map_add' := mul_add (x * y)
          map_smul' := fun c z ↦ by simp [mul_smul_comm] }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by simp [mul_add, add_mul]
      map_smul' := fun c y ↦ LinearMap.ext fun z ↦ by simp [mul_smul_comm, smul_mul_assoc] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp [add_mul]
  map_smul' c x := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp [smul_mul_assoc]

/-- Bundled trilinear map `(x, y, z) ↦ x * (y * z)`. -/
private noncomputable def mulRightAssocLinear (m : ℕ) (a b : R) :
    AlbertXu R m a b →ₗ[R] AlbertXu R m a b →ₗ[R] AlbertXu R m a b →ₗ[R]
      AlbertXu R m a b where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦ x * (y * z)
          map_add' := fun z₁ z₂ ↦ by simp [mul_add]
          map_smul' := fun c z ↦ by simp [mul_smul_comm] }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by simp [add_mul, mul_add]
      map_smul' := fun c y ↦ LinearMap.ext fun z ↦ by simp [smul_mul_assoc, mul_smul_comm] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp [add_mul]
  map_smul' c x := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp [smul_mul_assoc]

/-- **Unconditional right-commutativity** of `AlbertXu R m a b` for every commutative ring `R`
and every rank `m : ℕ`. -/
theorem mul_right_comm_unconditional (x y z : AlbertXu R m a b) :
    (x * y) * z = (x * z) * y := by
  let F := mulLeftAssocLinear m a b
  let G : AlbertXu R m a b →ₗ[R] AlbertXu R m a b →ₗ[R] AlbertXu R m a b →ₗ[R]
      AlbertXu R m a b :=
    { toFun := fun u ↦ (F u).flip
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by simp [F]
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by simp [F] }
  exact trilinear_ext_basis F G basis_mul_right_comm x y z

/-- Associator formula on positive-degree basis triples `(e_r, e_s, e_t)` with `1 ≤ r, s`. -/
private theorem basis_associator_of_pos {r s t : Fin m} (hr : 1 ≤ r.val) (hs : 1 ≤ s.val) :
    (basis R m a b r * basis R m a b s) * basis R m a b t -
        basis R m a b r * (basis R m a b s * basis R m a b t) =
      if h : 2 ≤ t.val ∧ r.val + s.val + t.val - 2 < m then
        -(((r.val + s.val + t.val - 2).choose (t.val - 2) *
            (r.val + s.val).choose r.val : ℕ) : R) •
          basis R m a b ⟨r.val + s.val + t.val - 2, h.2⟩
      else 0 := by
  rcases r with ⟨rv, hrlt⟩; rcases s with ⟨sv, hslt⟩; rcases t with ⟨tv, htlt⟩
  simp only at hr hs ⊢
  rcases eq_or_ne tv 0 with rfl | ht0
  · rw [dite_eq_right_of_eq_false (eq_false (by omega)), basis_mul_basis_zero hs, mul_zero,
      sub_zero, basis_mul_basis_of_pos hr hs]
    split_ifs with hlt
    · rw [smul_mul_assoc, basis_mul_basis_zero (by simp; omega), smul_zero]
    · rw [zero_mul]
  · rcases eq_or_ne tv 1 with rfl | ht1
    · rw [dite_eq_right_of_eq_false (eq_false (by omega)), basis_mul_basis_one hs,
        basis_mul_basis_of_pos hr hs]
      split_ifs with hlt
      · rw [smul_mul_assoc, basis_mul_basis_one (by simp; omega), sub_self]
      · rw [zero_mul, sub_self]
    · have ht2 : 2 ≤ tv := by omega
      have ht1' : 1 ≤ tv := by omega
      by_cases htot : rv + sv + tv - 2 < m
      · have hlt1 : rv + sv - 1 + tv - 1 < m := by omega
        have hlt2 : rv + (sv + tv - 1) - 1 < m := by omega
        rw [dite_eq_left_of_eq_true (eq_true ⟨ht2, htot⟩), basis_mul_basis_of_pos hr hs,
          dite_eq_left_of_eq_true (eq_true (show rv + sv - 1 < m by omega)), smul_mul_assoc,
          basis_mul_basis_of_pos (by simp; omega) ht1', basis_mul_basis_of_pos hs ht1',
          dite_eq_left_of_eq_true (eq_true (show sv + tv - 1 < m by omega)), mul_smul_comm,
          basis_mul_basis_of_pos hr (by simp; omega), dite_eq_left_of_eq_true (eq_true hlt1),
          dite_eq_left_of_eq_true (eq_true hlt2), smul_smul, smul_smul,
          show (⟨rv + sv - 1 + tv - 1, hlt1⟩ : Fin m) = ⟨rv + sv + tv - 2, htot⟩ from
            Fin.ext (show rv + sv - 1 + tv - 1 = rv + sv + tv - 2 by omega),
          show (⟨rv + (sv + tv - 1) - 1, hlt2⟩ : Fin m) = ⟨rv + sv + tv - 2, htot⟩ from
            Fin.ext (show rv + (sv + tv - 1) - 1 = rv + sv + tv - 2 by omega), ← sub_smul]
        congr 1
        have hid := congrArg (Nat.cast (R := R)) (choose_assoc_pos_identity hr hs ht2)
        change (((rv + sv - 1).choose (sv - 1) : R) *
            ((rv + sv - 1 + tv - 1).choose (tv - 1) : R)) -
            (((sv + tv - 1).choose (tv - 1) : R) *
              ((rv + (sv + tv - 1) - 1).choose (sv + tv - 1 - 1) : R)) =
          -((((rv + sv + tv - 2).choose (tv - 2) * (rv + sv).choose rv : ℕ) : R))
        rw [show rv + sv - 1 + tv - 1 = rv + sv + tv - 2 by omega,
          show rv + (sv + tv - 1) - 1 = rv + sv + tv - 2 by omega,
          show sv + tv - 1 - 1 = sv + tv - 2 by omega]
        push_cast at hid ⊢
        rw [← hid]; ring
      · rw [dite_eq_right_of_eq_false (eq_false (fun h ↦ htot h.2))]
        have hlhs : (basis R m a b ⟨rv, hrlt⟩ * basis R m a b ⟨sv, hslt⟩) *
            basis R m a b ⟨tv, htlt⟩ = 0 := by
          rw [basis_mul_basis_of_pos hr hs]
          by_cases hlt_rs : rv + sv - 1 < m
          · rw [dite_eq_left_of_eq_true (eq_true hlt_rs), smul_mul_assoc,
              basis_mul_basis_of_pos (by simp; omega) ht1',
              dite_eq_right_of_eq_false (eq_false (show ¬(rv + sv - 1 + tv - 1 < m) by omega)),
              smul_zero]
          · rw [dite_eq_right_of_eq_false (eq_false hlt_rs), zero_mul]
        have hrhs : basis R m a b ⟨rv, hrlt⟩ *
            (basis R m a b ⟨sv, hslt⟩ * basis R m a b ⟨tv, htlt⟩) = 0 := by
          rw [basis_mul_basis_of_pos hs ht1']
          by_cases hlt_st : sv + tv - 1 < m
          · rw [dite_eq_left_of_eq_true (eq_true hlt_st), mul_smul_comm,
              basis_mul_basis_of_pos hr (by simp; omega),
              dite_eq_right_of_eq_false (eq_false (show ¬(rv + (sv + tv - 1) - 1 < m) by omega)),
              smul_zero]
          · rw [dite_eq_right_of_eq_false (eq_false hlt_st), mul_zero]
        rw [hlhs, hrhs, sub_zero]

/-- Left-symmetry of the associator on `(basis 0, basis s, basis t)` when `1 ≤ s.val` and all
intermediate binomial coefficients `C(m, k)` (`1 ≤ k < m`) vanish in `R`. -/
private theorem basis_zero_assoc_symm_of_choose_eq_zero
    (hchoose : ∀ k : ℕ, 1 ≤ k → k < m → ((m.choose k : ℕ) : R) = 0)
    (hm2 : 2 ≤ m) {s t : Fin m} (hs : 1 ≤ s.val) :
    (basis R m a b ⟨0, by omega⟩ * basis R m a b s) * basis R m a b t -
        basis R m a b ⟨0, by omega⟩ * (basis R m a b s * basis R m a b t) =
      (basis R m a b s * basis R m a b ⟨0, by omega⟩) * basis R m a b t -
        basis R m a b s * (basis R m a b ⟨0, by omega⟩ * basis R m a b t) := by
  rcases s with ⟨sv, hslt⟩; rcases t with ⟨tv, htlt⟩; simp only at hs
  have hm_zero : (m : R) = 0 := by
    simpa [Nat.choose_one_right] using hchoose 1 (le_refl 1) hm2
  have hm1_cast : ((m - 1 : ℕ) : R) = -1 := by
    have hadd : ((m - 1 + 1 : ℕ) : R) = (m : R) := congrArg (Nat.cast (R := R)) (by omega)
    rw [Nat.cast_add, Nat.cast_one, hm_zero] at hadd
    exact eq_neg_of_add_eq_zero_left hadd
  have hm1_choose : (m - 1).choose (m - 2) = m - 1 := by
    have h1 : m - 1 = (m - 2) + 1 := by omega
    rw [h1, Nat.choose_succ_self_right, ← h1]
  rcases eq_or_ne sv 1 with rfl | hs1
  · rcases eq_or_ne tv 0 with rfl | ht0
    · rw [basis_zero_mul_basis_one hm2, add_mul, basis_zero_mul_basis_zero (by omega),
        smul_mul_assoc, basis_mul_basis_zero (by simp; omega), smul_zero, add_zero,
        basis_mul_basis_zero hs, mul_zero, sub_zero, zero_mul, zero_sub,
        mul_smul_comm, basis_mul_basis_of_pos hs (by simp; omega)]
      have hlt : 1 + (m - 1) - 1 < m := by omega
      rw [dite_eq_left_of_eq_true (eq_true hlt), smul_smul,
        show (⟨1 + (m - 1) - 1, hlt⟩ : Fin m) = ⟨m - 1, by omega⟩ from
          Fin.ext (show 1 + (m - 1) - 1 = m - 1 by omega), ← neg_smul]
      congr 1
      change a = -(a * (((1 + (m - 1) - 1).choose (m - 1 - 1) : ℕ) : R))
      rw [show 1 + (m - 1) - 1 = m - 1 by omega, show m - 1 - 1 = m - 2 by omega,
        hm1_choose, hm1_cast]; ring
    · rcases eq_or_ne tv 1 with rfl | ht1
      · have he01 : basis R m a b ⟨0, by omega⟩ * basis R m a b ⟨1, htlt⟩ =
            basis R m a b ⟨0, by omega⟩ + b • basis R m a b ⟨m - 1, by omega⟩ :=
          basis_zero_mul_basis_one hm2
        rw [basis_zero_mul_basis_one hm2, add_mul, basis_zero_mul_basis_one hm2,
          smul_mul_assoc, basis_mul_basis_one (by simp; omega), basis_mul_basis_one hs,
          basis_mul_basis_zero hs, zero_mul, zero_sub, he01, mul_add,
          basis_mul_basis_zero hs, zero_add, mul_smul_comm,
          basis_mul_basis_of_pos hs (by simp; omega)]
        have hlt : 1 + (m - 1) - 1 < m := by omega
        rw [dite_eq_left_of_eq_true (eq_true hlt), smul_smul,
          show (⟨1 + (m - 1) - 1, hlt⟩ : Fin m) = ⟨m - 1, by omega⟩ from
            Fin.ext (show 1 + (m - 1) - 1 = m - 1 by omega),
          show basis R m a b ⟨0, by omega⟩ + b • basis R m a b ⟨m - 1, by omega⟩ +
              b • basis R m a b ⟨m - 1, by omega⟩ -
              (basis R m a b ⟨0, by omega⟩ + b • basis R m a b ⟨m - 1, by omega⟩) =
              b • basis R m a b ⟨m - 1, by omega⟩ by abel, ← neg_smul]
        congr 1
        change b = -(b * (((1 + (m - 1) - 1).choose (m - 1 - 1) : ℕ) : R))
        rw [show 1 + (m - 1) - 1 = m - 1 by omega, show m - 1 - 1 = m - 2 by omega,
          hm1_choose, hm1_cast]; ring
      · have ht2 : 2 ≤ tv := by omega
        have hlt_1t : 1 + tv - 1 < m := by omega
        have hlt_t1 : 1 + (tv - 1) - 1 < m := by omega
        rw [basis_zero_mul_basis_one hm2, add_mul, basis_zero_mul_basis_of_two_le ht2,
          smul_mul_assoc, basis_mul_basis_of_pos (by simp; omega) (by simp; omega),
          basis_mul_basis_of_pos hs (by simp; omega), basis_mul_basis_zero hs, zero_mul, zero_sub,
          basis_mul_basis_of_pos hs (by simp; omega),
          dite_eq_right_of_eq_false (eq_false (show ¬(m - 1 + tv - 1 < m) by omega)),
          smul_zero, add_zero, dite_eq_left_of_eq_true (eq_true hlt_1t), mul_smul_comm,
          show (⟨1 + tv - 1, hlt_1t⟩ : Fin m) = ⟨tv, htlt⟩ from
            Fin.ext (show 1 + tv - 1 = tv by omega),
          basis_zero_mul_basis_of_two_le ht2, dite_eq_left_of_eq_true (eq_true hlt_t1),
          show (⟨1 + (tv - 1) - 1, hlt_t1⟩ : Fin m) = ⟨tv - 1, by omega⟩ from
            Fin.ext (show 1 + (tv - 1) - 1 = tv - 1 by omega),
          show basis R m a b ⟨tv - 1, by omega⟩ -
              (((1 + tv - 1).choose (tv - 1) : ℕ) : R) • basis R m a b ⟨tv - 1, by omega⟩ =
              (1 - (((1 + tv - 1).choose (tv - 1) : ℕ) : R)) •
                basis R m a b ⟨tv - 1, by omega⟩ by rw [sub_smul, one_smul], ← neg_smul]
        congr 1
        change 1 - (((1 + tv - 1).choose (tv - 1) : ℕ) : R) =
          -(((1 + (tv - 1) - 1).choose (tv - 1 - 1) : ℕ) : R)
        rw [show (1 + tv - 1).choose (tv - 1) = tv by
              rw [show 1 + tv - 1 = (tv - 1) + 1 by omega, Nat.choose_succ_self_right]; omega,
            show (1 + (tv - 1) - 1).choose (tv - 1 - 1) = tv - 1 by
              rw [show 1 + (tv - 1) - 1 = (tv - 2) + 1 by omega,
                show tv - 1 - 1 = tv - 2 by omega, Nat.choose_succ_self_right]; omega,
            show ((tv : ℕ) : R) = ((tv - 1 : ℕ) : R) + 1 by
              simpa using congrArg (Nat.cast (R := R)) (by omega : tv = (tv - 1) + 1)]
        ring
  · have hs2 : 2 ≤ sv := by omega
    rw [basis_mul_basis_zero hs, zero_mul, zero_sub]
    rcases eq_or_ne tv 0 with rfl | ht0
    · rw [basis_zero_mul_basis_of_two_le hs2, basis_mul_basis_zero (by simp; omega),
        basis_mul_basis_zero hs, mul_zero, sub_self, basis_zero_mul_basis_zero (by omega),
        mul_smul_comm, basis_mul_basis_of_pos hs (by simp; omega),
        dite_eq_right_of_eq_false (eq_false (show ¬(sv + (m - 1) - 1 < m) by omega)),
        smul_zero, neg_zero]
    · rcases eq_or_ne tv 1 with rfl | ht1
      · rw [basis_zero_mul_basis_of_two_le hs2, basis_mul_basis_one (by simp; omega),
          basis_mul_basis_one hs, basis_zero_mul_basis_of_two_le hs2, sub_self,
          basis_zero_mul_basis_one hm2, mul_add, basis_mul_basis_zero hs, zero_add,
          mul_smul_comm, basis_mul_basis_of_pos hs (by simp; omega),
          dite_eq_right_of_eq_false (eq_false (show ¬(sv + (m - 1) - 1 < m) by omega)),
          smul_zero, neg_zero]
      · have ht2 : 2 ≤ tv := by omega
        rw [basis_zero_mul_basis_of_two_le hs2, basis_zero_mul_basis_of_two_le ht2,
          basis_mul_basis_of_pos (by simp; omega) (by simp; omega),
          basis_mul_basis_of_pos hs (by simp; omega), basis_mul_basis_of_pos hs (by simp; omega)]
        rcases lt_trichotomy (sv + tv - 1) m with hlt | heq | hgt
        · have hlt1 : sv - 1 + tv - 1 < m := by omega
          have hlt2 : sv + (tv - 1) - 1 < m := by omega
          rw [dite_eq_left_of_eq_true (eq_true hlt1), dite_eq_left_of_eq_true (eq_true hlt),
            mul_smul_comm, basis_zero_mul_basis_of_two_le (by simp; omega),
            dite_eq_left_of_eq_true (eq_true hlt2),
            show (⟨sv - 1 + tv - 1, hlt1⟩ : Fin m) = ⟨sv + tv - 2, by omega⟩ from
              Fin.ext (show sv - 1 + tv - 1 = sv + tv - 2 by omega),
            show (⟨(⟨sv + tv - 1, hlt⟩ : Fin m).val - 1, by omega⟩ : Fin m) =
              ⟨sv + tv - 2, by omega⟩ from Fin.ext (show sv + tv - 1 - 1 = sv + tv - 2 by omega),
            show (⟨sv + (tv - 1) - 1, hlt2⟩ : Fin m) = ⟨sv + tv - 2, by omega⟩ from
              Fin.ext (show sv + (tv - 1) - 1 = sv + tv - 2 by omega), ← sub_smul, ← neg_smul]
          congr 1
          change (((sv - 1 + tv - 1).choose (tv - 1) : ℕ) : R) -
              (((sv + tv - 1).choose (tv - 1) : ℕ) : R) =
            -(((sv + (tv - 1) - 1).choose (tv - 1 - 1) : ℕ) : R)
          have hpascal : (sv + tv - 1).choose (tv - 1) =
              (sv + tv - 2).choose (tv - 2) + (sv + tv - 2).choose (tv - 1) := by
            rw [show sv + tv - 1 = (sv + tv - 2) + 1 by omega,
              show tv - 1 = (tv - 2) + 1 by omega, Nat.choose_succ_succ]
          rw [show sv - 1 + tv - 1 = sv + tv - 2 by omega,
            show sv + (tv - 1) - 1 = sv + tv - 2 by omega, show tv - 1 - 1 = tv - 2 by omega,
            hpascal, Nat.cast_add]; ring
        · have hlt1 : sv - 1 + tv - 1 < m := by omega
          have hlt2 : sv + (tv - 1) - 1 < m := by omega
          rw [dite_eq_left_of_eq_true (eq_true hlt1),
            dite_eq_right_of_eq_false (eq_false (show ¬(sv + tv - 1 < m) by omega)),
            mul_zero, sub_zero, dite_eq_left_of_eq_true (eq_true hlt2), ← neg_smul,
            show (⟨sv - 1 + tv - 1, hlt1⟩ : Fin m) = ⟨m - 1, by omega⟩ from
              Fin.ext (show sv - 1 + tv - 1 = m - 1 by omega),
            show (⟨sv + (tv - 1) - 1, hlt2⟩ : Fin m) = ⟨m - 1, by omega⟩ from
              Fin.ext (show sv + (tv - 1) - 1 = m - 1 by omega)]
          congr 1
          change (((sv - 1 + tv - 1).choose (tv - 1) : ℕ) : R) =
            -(((sv + (tv - 1) - 1).choose (tv - 1 - 1) : ℕ) : R)
          have ha3 : tv - 1 - 1 = tv - 2 := by omega
          rw [show sv - 1 + tv - 1 = m - 1 by omega,
            show sv + (tv - 1) - 1 = m - 1 by omega, ha3]
          have hpascal : (m - 1).choose (tv - 2) + (m - 1).choose (tv - 1) = m.choose (tv - 1) := by
            have hp := (Nat.choose_eq_choose_pred_add (n := m) (k := tv - 1)
              (by omega) (by omega)).symm
            rwa [ha3] at hp
          exact eq_neg_of_add_eq_zero_left <| by
            rw [add_comm, ← Nat.cast_add, hpascal]
            exact hchoose (tv - 1) (by omega) (by omega)
        · rw [dite_eq_right_of_eq_false (eq_false (show ¬(sv - 1 + tv - 1 < m) by omega)),
            dite_eq_right_of_eq_false (eq_false (show ¬(sv + tv - 1 < m) by omega)),
            mul_zero, sub_zero,
            dite_eq_right_of_eq_false (eq_false (show ¬(sv + (tv - 1) - 1 < m) by omega)),
            neg_zero]

/-- Left-symmetry of the associator on all basis triples when `C(m, k) = 0` in `R` for
`1 ≤ k < m`. -/
private theorem basis_assoc_symm_of_choose_eq_zero
    (hchoose : ∀ k : ℕ, 1 ≤ k → k < m → ((m.choose k : ℕ) : R) = 0)
    (r s t : Fin m) :
    (basis R m a b r * basis R m a b s) * basis R m a b t -
        basis R m a b r * (basis R m a b s * basis R m a b t) =
      (basis R m a b s * basis R m a b r) * basis R m a b t -
        basis R m a b s * (basis R m a b r * basis R m a b t) := by
  rcases r with ⟨rv, hrlt⟩; rcases s with ⟨sv, hslt⟩
  by_cases hrs : rv = sv
  · subst hrs; rfl
  by_cases hm2 : 2 ≤ m
  · rcases eq_or_ne rv 0 with rfl | hr0
    · exact basis_zero_assoc_symm_of_choose_eq_zero hchoose hm2 (by simp; omega)
    · rcases eq_or_ne sv 0 with rfl | hs0
      · exact (basis_zero_assoc_symm_of_choose_eq_zero hchoose hm2 (by simp; omega)).symm
      · rw [basis_associator_of_pos (by simp; omega) (by simp; omega),
          basis_associator_of_pos (by simp; omega) (by simp; omega)]
        dsimp only
        by_cases hlt : 2 ≤ t.val ∧ rv + sv + t.val - 2 < m
        · rw [dite_eq_left_of_eq_true (eq_true hlt),
            dite_eq_left_of_eq_true (eq_true ⟨hlt.1, by omega⟩)]
          congr 1
          · congr 2
            rw [show rv + sv + t.val - 2 = sv + rv + t.val - 2 by omega,
              show (rv + sv).choose rv = (sv + rv).choose sv by
                rw [Nat.add_comm rv sv]
                exact Nat.choose_symm_of_eq_add (Nat.add_comm sv rv)]
          · exact congrArg _ (Fin.ext (show rv + sv + t.val - 2 = sv + rv + t.val - 2 by omega))
        · rw [dite_eq_right_of_eq_false (eq_false hlt),
            dite_eq_right_of_eq_false (eq_false (by omega))]
  · exact False.elim (hrs (by omega))

/-- **Binomial criterion for the Albert–Xu left Novikov structure**: whenever every intermediate
binomial coefficient `C(m, k)` (`1 ≤ k < m`) vanishes in `R`, `AlbertXu R m a b` is a left
Novikov ring. -/
@[expose, instance_reducible]
noncomputable def leftNovikovRingOfChooseEqZero
    (hchoose : ∀ k : ℕ, 1 ≤ k → k < m → ((m.choose k : ℕ) : R) = 0) :
    LeftNovikovRing (AlbertXu R m a b) where
  __ := (inferInstance : NonUnitalNonAssocRing (AlbertXu R m a b))
  assoc_symm' x y z := by
    let A := mulLeftAssocLinear m a b - mulRightAssocLinear m a b
    let B : AlbertXu R m a b →ₗ[R] AlbertXu R m a b →ₗ[R] AlbertXu R m a b →ₗ[R]
        AlbertXu R m a b :=
      { toFun := fun u ↦
          { toFun := fun v ↦ A v u
            map_add' := fun v₁ v₂ ↦ by simp [map_add]
            map_smul' := fun c v ↦ by simp [map_smul] }
        map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by simp [map_add]
        map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by simp [map_smul] }
    exact trilinear_ext_basis A B (basis_assoc_symm_of_choose_eq_zero hchoose) x y z
  mul_right_comm' := mul_right_comm_unconditional

/-- `LeftNovikovAlgebra R` structure accompanying `leftNovikovRingOfChooseEqZero`. -/
@[expose, instance_reducible]
noncomputable def leftNovikovAlgebraOfChooseEqZero
    (hchoose : ∀ k : ℕ, 1 ≤ k → k < m → ((m.choose k : ℕ) : R) = 0) :
    @LeftNovikovAlgebra R (AlbertXu R m a b) _ (leftNovikovRingOfChooseEqZero hchoose) :=
  let _ : LeftNovikovRing (AlbertXu R m a b) := leftNovikovRingOfChooseEqZero hchoose
  { __ := (inferInstance : Module R (AlbertXu R m a b))
    smul_assoc := smul_mul_assoc
    smul_comm := fun c x y ↦ (mul_smul_comm c x y).symm }

/-- In prime characteristic `p`, `AlbertXu R (p ^ n) a b` is a `LeftNovikovRing` for every
`n : ℕ` (including `n = 0`). -/
noncomputable instance instLeftNovikovRing {p : ℕ} [hp : Fact p.Prime] [CharP R p] {n : ℕ}
    {a b : R} : LeftNovikovRing (AlbertXu R (p ^ n) a b) :=
  leftNovikovRingOfChooseEqZero fun k hk1 hk2 ↦ by
    rw [CharP.cast_eq_zero_iff R p]
    exact hp.out.dvd_choose_pow (by omega) (by omega)

/-- In prime characteristic `p`, `AlbertXu R (p ^ n) a b` is a `LeftNovikovAlgebra R` for every
`n : ℕ`. -/
noncomputable instance instLeftNovikovAlgebra {p : ℕ} [Fact p.Prime] [CharP R p] {n : ℕ}
    {a b : R} : LeftNovikovAlgebra R (AlbertXu R (p ^ n) a b) where
  __ := (inferInstance : Module R (AlbertXu R (p ^ n) a b))
  smul_assoc := smul_mul_assoc
  smul_comm c x y := (mul_smul_comm c x y).symm

end NovikovStructure

/-! ### 4. Right action of `y_0`, non-associativity, non-quasiregularity, and simplicity -/

section NonAssocAndQuasiregular
variable {R : Type*} [CommRing R]

/-- Right multiplication by `e_1 = y_0` on `AlbertXu R m a b` (`2 ≤ m`):
`x * basis 1 = x + (toVec x 0 * b) • basis (m - 1)`. -/
@[simp] theorem mul_basis_one {m : ℕ} (hm : 2 ≤ m) (a b : R) (x : AlbertXu R m a b) :
    x * basis R m a b ⟨1, by omega⟩ =
      x + (toVec x ⟨0, by omega⟩ * b) • basis R m a b ⟨m - 1, by omega⟩ := by
  conv_lhs => rw [eq_sum_basis x]
  rw [Finset.sum_mul]
  have hterm : ∀ r : Fin m,
      (toVec x r • basis R m a b r) * basis R m a b ⟨1, by omega⟩ =
        toVec x r • basis R m a b r +
          if r = ⟨0, by omega⟩ then
            (toVec x ⟨0, by omega⟩ * b) • basis R m a b ⟨m - 1, by omega⟩
          else 0 := by
    intro r
    rw [smul_mul_assoc]
    by_cases hr0 : r = ⟨0, by omega⟩
    · subst hr0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), basis_zero_mul_basis_one hm,
        smul_add, smul_smul]
    · have hr1 : 1 ≤ r.val := by have : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h); omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0), basis_mul_basis_one hr1, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, ← eq_sum_basis x]
  simp

/-- Shifted-basis form of right multiplication by `y_0`:
`x * y 0 = x + (toVec x 0 * b) • y (m - 2)` when `2 ≤ m`. -/
theorem mul_y_zero {m : ℕ} (hm : 2 ≤ m) (a b : R) (x : AlbertXu R m a b) :
    x * y R m a b 0 = x + (toVec x ⟨0, by omega⟩ * b) • y R m a b ((m : ℤ) - 2) := by
  rw [y_eq_basis a b (by omega) (by omega), y_eq_basis a b (by omega) (by omega),
    show (⟨((0 : ℤ) + 1).toNat, by omega⟩ : Fin m) = ⟨1, by omega⟩ from Fin.ext rfl,
    show (⟨((m : ℤ) - 2 + 1).toNat, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ from
      Fin.ext (show ((m : ℤ) - 2 + 1).toNat = m - 1 by omega)]
  exact mul_basis_one hm a b x

/-- Whenever `[Nontrivial R]` and `3 ≤ m`, `AlbertXu R m a b` is non-associative:
`(e_0 * e_1) * e_2 = e_1` whereas `e_0 * (e_1 * e_2) = 2 • e_1`. -/
theorem exists_mul_assoc_ne [Nontrivial R] {m : ℕ} (hm : 3 ≤ m) (a b : R) :
    ∃ x y z : AlbertXu R m a b, (x * y) * z ≠ x * (y * z) := by
  refine ⟨basis R m a b ⟨0, by omega⟩, basis R m a b ⟨1, by omega⟩,
    basis R m a b ⟨2, by omega⟩, ?_⟩
  have hlhs : (basis R m a b ⟨0, by omega⟩ * basis R m a b ⟨1, by omega⟩) *
      basis R m a b ⟨2, by omega⟩ = basis R m a b ⟨1, by omega⟩ := by
    rw [basis_zero_mul_basis_one (by omega), add_mul,
      basis_zero_mul_basis_of_two_le (by simp), smul_mul_assoc,
      basis_mul_basis_of_pos (by simp; omega) (by simp),
      dite_eq_right_of_eq_false (eq_false (show ¬(m - 1 + 2 - 1 < m) by omega)),
      smul_zero, add_zero]
    rfl
  have hrhs : basis R m a b ⟨0, by omega⟩ *
      (basis R m a b ⟨1, by omega⟩ * basis R m a b ⟨2, by omega⟩) =
      (2 : R) • basis R m a b ⟨1, by omega⟩ := by
    rw [basis_mul_basis_of_pos (by simp) (by simp)]
    have hlt : 1 + 2 - 1 < m := by omega
    rw [dite_eq_left_of_eq_true (eq_true hlt), mul_smul_comm,
      show (⟨1 + 2 - 1, hlt⟩ : Fin m) = ⟨2, by omega⟩ from Fin.ext rfl,
      basis_zero_mul_basis_of_two_le (by simp)]
    norm_num
  rw [hlhs, hrhs]
  intro heq
  have hcoord := congrFun (congrArg val heq) ⟨1, by omega⟩
  simp only [smul_val_apply, val_basis_apply, ↓reduceIte, smul_eq_mul, mul_one] at hcoord
  have h10 : (1 : R) = 0 := by
    calc (1 : R) = (2 : R) - 1 := by norm_num
      _ = 1 - 1 := by rw [← hcoord]
      _ = 0 := sub_self 1
  exact one_ne_zero h10

/-- In prime characteristic `p`, `AlbertXu R (p ^ n) a b` admits no left multiplicative identity
whenever `[Nontrivial R]` and `3 ≤ p ^ n`. -/
theorem not_exists_left_id [Nontrivial R] {p : ℕ} [Fact p.Prime] [CharP R p] {n : ℕ}
    (hq : 3 ≤ p ^ n) (a b : R) :
    ¬∃ e : AlbertXu R (p ^ n) a b, ∀ x : AlbertXu R (p ^ n) a b, e * x = x := by
  rintro ⟨e, he⟩
  obtain ⟨x, y, z, hne⟩ := exists_mul_assoc_ne (R := R) hq a b
  exact hne (LeftNovikovRing.mul_assoc_of_left_id he x y z)

/-- Non-left-quasiregularity of `e_1 = basis 1` when `[Nontrivial R]` and `3 ≤ m`: there is no
`x` satisfying `basis 1 + x = x * basis 1`. -/
theorem not_exists_add_eq_mul_basis_one [Nontrivial R] {m : ℕ} (hm : 3 ≤ m) (a b : R) :
    ¬∃ x : AlbertXu R m a b,
      basis R m a b ⟨1, by omega⟩ + x = x * basis R m a b ⟨1, by omega⟩ := by
  rintro ⟨x, hx⟩
  rw [mul_basis_one (by omega), add_comm (basis R m a b ⟨1, by omega⟩) x] at hx
  have hcoord := congrFun (congrArg val (add_left_cancel hx)) ⟨1, by omega⟩
  have hne : (⟨1, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  simp only [val_basis_apply, smul_val_apply, ↓reduceIte, hne, smul_zero] at hcoord
  exact one_ne_zero hcoord

/-- Shifted-basis form of non-left-quasiregularity of `y 0` when `[Nontrivial R]` and `3 ≤ m`. -/
theorem not_exists_add_eq_mul_y_zero [Nontrivial R] {m : ℕ} (hm : 3 ≤ m) (a b : R) :
    ¬∃ x : AlbertXu R m a b, y R m a b 0 + x = x * y R m a b 0 := by
  rw [y_eq_basis a b (by omega) (by omega),
    show (⟨((0 : ℤ) + 1).toNat, by omega⟩ : Fin m) = ⟨1, by omega⟩ from Fin.ext rfl]
  exact not_exists_add_eq_mul_basis_one hm a b

/-- In rank `m = 1` over a field `F` with `a ≠ 0`, `a⁻¹ • basis 0` is nonzero and not left
quasiregular (`u + x ≠ x * u` for all `x`). -/
theorem not_exists_add_eq_mul_rank_one {F : Type*} [Field F] {a : F} (ha : a ≠ 0) (b : F) :
    ¬∃ x : AlbertXu F 1 a b,
      a⁻¹ • basis F 1 a b ⟨0, by omega⟩ + x = x * (a⁻¹ • basis F 1 a b ⟨0, by omega⟩) := by
  rintro ⟨x, hx⟩
  have hx_eq : x = toVec x ⟨0, by omega⟩ • basis F 1 a b ⟨0, by omega⟩ := by
    simpa [Fin.sum_univ_one] using eq_sum_basis x
  have hmul : x * (a⁻¹ • basis F 1 a b ⟨0, by omega⟩) = x := by
    conv_lhs => rw [hx_eq]
    rw [mul_smul_comm, smul_mul_assoc, basis_zero_mul_basis_zero (le_refl 1),
      smul_smul, smul_smul, show (⟨1 - 1, by omega⟩ : Fin 1) = ⟨0, by omega⟩ from rfl]
    conv_rhs => rw [hx_eq]
    congr 1
    calc a⁻¹ * toVec x ⟨0, by omega⟩ * a = toVec x ⟨0, by omega⟩ * (a⁻¹ * a) := by ring
      _ = toVec x ⟨0, by omega⟩ := by rw [inv_mul_cancel₀ ha, mul_one]
  rw [hmul, add_eq_right] at hx
  exact inv_ne_zero ha (by simpa using congrFun (congrArg val hx) ⟨0, by omega⟩)

end NonAssocAndQuasiregular

section Simplicity
variable {F : Type*} [Field F]

/-- In characteristic `p`, `((p ^ n - 1).choose k : F) = (-1) ^ k` for `k ≤ p ^ n - 1`. -/
private theorem natCast_choose_prime_pow_sub_one {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    {n k : ℕ} (hk : k ≤ p ^ n - 1) :
    (((p ^ n - 1).choose k : ℕ) : F) = (-1 : F) ^ k := by
  have hqpos : 1 ≤ p ^ n := Nat.one_le_pow n p hp.out.pos
  induction k with
  | zero => simp
  | succ k ih =>
    have hpascal : (p ^ n - 1).choose k + (p ^ n - 1).choose (k + 1) = (p ^ n).choose (k + 1) := by
      simpa using (Nat.choose_eq_choose_pred_add (n := p ^ n) (k := k + 1) hqpos (by omega)).symm
    have hzero : (((p ^ n).choose (k + 1) : ℕ) : F) = 0 := by
      rw [CharP.cast_eq_zero_iff F p]
      exact hp.out.dvd_choose_pow (by omega) (by omega)
    have hsum : (((p ^ n - 1).choose k : ℕ) : F) + (((p ^ n - 1).choose (k + 1) : ℕ) : F) = 0 := by
      rw [← Nat.cast_add, hpascal, hzero]
    rw [eq_neg_of_add_eq_zero_right hsum, ih (by omega), pow_succ]; ring

/-- Helper: every nonzero two-sided ideal contains a nonzero element. -/
private theorem exists_ne_zero_of_ne_bot {m : ℕ} {a b : F}
    {I : TwoSidedIdeal (AlbertXu F m a b)} (hI : I ≠ ⊥) : ∃ x ∈ I, x ≠ 0 := by
  by_contra h; push Not at h
  refine hI (TwoSidedIdeal.ext fun x ↦ ?_)
  simp only [TwoSidedIdeal.mem_bot]
  exact ⟨h x, fun hx ↦ hx ▸ I.zero_mem⟩

/-- Once `basis 1 ∈ I` in `AlbertXu F m a b` (`2 ≤ m`), every element belongs to `I` (`I = ⊤`). -/
private theorem twoSidedIdeal_eq_top_of_basis_one_mem {m : ℕ} (hm : 2 ≤ m) {a b : F}
    {I : TwoSidedIdeal (AlbertXu F m a b)} (h1 : basis F m a b ⟨1, by omega⟩ ∈ I) :
    I = ⊤ := by
  rw [eq_top_iff]; intro v _
  have hpos_mem : ∀ (r : Fin m), 1 ≤ r.val → ∀ c : F, c • basis F m a b r ∈ I := by
    intro r hr c
    have hm_left := I.mul_mem_left (c • basis F m a b r) _ h1
    rwa [smul_mul_assoc, basis_mul_basis_one hr] at hm_left
  have hzero_mem : ∀ c : F, c • basis F m a b ⟨0, by omega⟩ ∈ I := by
    intro c
    have hm_left := I.mul_mem_left (c • basis F m a b ⟨0, by omega⟩) _ h1
    rw [smul_mul_assoc, basis_zero_mul_basis_one hm, smul_add, smul_smul] at hm_left
    simpa using I.sub_mem hm_left (hpos_mem ⟨m - 1, by omega⟩ (by simp; omega) (c * b))
  rw [eq_sum_basis v]
  refine sum_mem fun r _ ↦ ?_
  by_cases hr0 : r.val = 0
  · rw [show r = ⟨0, by omega⟩ from Fin.ext hr0]; exact hzero_mem (toVec v ⟨0, by omega⟩)
  · exact hpos_mem r (by omega) (toVec v r)

/-- Downward shift along `basis 0 * basis (k + 1) = basis k`: if `basis (m - 1) ∈ I` and
`2 ≤ m`, then `basis 1 ∈ I`. -/
private theorem basis_one_mem_of_basis_last_mem {m : ℕ} (hm : 2 ≤ m) {a b : F}
    {I : TwoSidedIdeal (AlbertXu F m a b)} (hlast : basis F m a b ⟨m - 1, by omega⟩ ∈ I) :
    basis F m a b ⟨1, by omega⟩ ∈ I := by
  suffices ∀ d : ℕ, d ≤ m - 2 → basis F m a b ⟨m - 1 - d, by omega⟩ ∈ I by
    have h := this (m - 2) (le_refl _)
    rwa [show (⟨m - 1 - (m - 2), by omega⟩ : Fin m) = ⟨1, by omega⟩ from
      Fin.ext (show m - 1 - (m - 2) = 1 by omega)] at h
  intro d hd
  induction d with
  | zero => simpa using hlast
  | succ d ih =>
    have hm_left := I.mul_mem_left (basis F m a b ⟨0, by omega⟩) _ (ih (by omega))
    rw [basis_zero_mul_basis_of_two_le (by simp; omega)] at hm_left
    rwa [show (⟨(⟨m - 1 - d, by omega⟩ : Fin m).val - 1, by omega⟩ : Fin m) =
        ⟨m - 1 - (d + 1), by omega⟩ from
      Fin.ext (show m - 1 - d - 1 = m - 1 - (d + 1) by omega)] at hm_left

/-- **Simplicity of `AlbertXu F (p ^ n) a b` for `3 ≤ p ^ n`**: over any field `F` of prime
characteristic `p`, `AlbertXu F (p ^ n) a b` is a simple non-unital non-associative ring for all
`a b : F` whenever `3 ≤ p ^ n`. -/
theorem isSimpleRing_of_three_le_pow {p : ℕ} [hp : Fact p.Prime] [CharP F p] {n : ℕ}
    (hq : 3 ≤ p ^ n) (a b : F) :
    IsSimpleRing (AlbertXu F (p ^ n) a b) := by
  set q := p ^ n with hq_def
  have : NeZero q := ⟨by omega⟩
  refine ⟨⟨fun I ↦ or_iff_not_imp_left.mpr fun hI ↦ ?_⟩⟩
  obtain ⟨x, hxI, hx0⟩ := exists_ne_zero_of_ne_bot hI
  suffices hlast : basis F q a b ⟨q - 1, by omega⟩ ∈ I from
    twoSidedIdeal_eq_top_of_basis_one_mem (by omega)
      (basis_one_mem_of_basis_last_mem (by omega) hlast)
  by_cases hpos_supp : ∃ s : Fin q, 1 ≤ s.val ∧ toVec x s ≠ 0
  · classical
    let P : ℕ → Prop := fun sv ↦ ∃ hs : sv < q, 1 ≤ sv ∧ toVec x ⟨sv, hs⟩ ≠ 0
    have hP_ex : ∃ sv, P sv := by obtain ⟨⟨sv, hsv⟩, h1, hne⟩ := hpos_supp; exact ⟨sv, hsv, h1, hne⟩
    let s₀ := Nat.find hP_ex
    obtain ⟨hs₀_lt, hs₀_ge, hxs₀⟩ := Nat.find_spec hP_ex
    have hs₀_min : ∀ (s : Fin q), 1 ≤ s.val → s.val < s₀ → toVec x s = 0 := fun s hs1 hslt ↦ by
      by_contra hne; exact Nat.find_min hP_ex hslt ⟨s.isLt, hs1, hne⟩
    let t : Fin q := ⟨q - s₀, by omega⟩
    have ht1 : 1 ≤ t.val := by simp [t]; omega
    have hprod : ∀ d : F, (d • basis F q a b t) * x =
        (d * toVec x ⟨s₀, hs₀_lt⟩ * (((q - 1).choose (s₀ - 1) : ℕ) : F)) •
          basis F q a b ⟨q - 1, by omega⟩ := by
      intro d
      conv_lhs => rw [eq_sum_basis x]
      rw [Finset.mul_sum]
      have hterm : ∀ s : Fin q, (d • basis F q a b t) * (toVec x s • basis F q a b s) =
          if s = ⟨s₀, hs₀_lt⟩ then
            (d * toVec x ⟨s₀, hs₀_lt⟩ * (((q - 1).choose (s₀ - 1) : ℕ) : F)) •
              basis F q a b ⟨q - 1, by omega⟩
          else 0 := by
        intro s
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        by_cases hs_eq : s = ⟨s₀, hs₀_lt⟩
        · subst hs_eq
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), basis_mul_basis_of_pos ht1 hs₀_ge]
          have hlt : t.val + s₀ - 1 < q := by simp [t]; omega
          rw [dite_eq_left_of_eq_true (eq_true hlt), smul_smul,
            show (⟨t.val + s₀ - 1, hlt⟩ : Fin q) = ⟨q - 1, by omega⟩ from
              Fin.ext (show q - s₀ + s₀ - 1 = q - 1 by omega),
            show t.val + s₀ - 1 = q - 1 by simp [t]; omega]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs_eq)]
          rcases eq_or_ne s.val 0 with hs0 | hs0
          · rw [show s = ⟨0, by omega⟩ from Fin.ext hs0, basis_mul_basis_zero ht1, smul_zero]
          · rcases lt_trichotomy s.val s₀ with hslt | hseq | hsgt
            · rw [hs₀_min s (by omega) hslt, mul_zero, zero_smul]
            · exact False.elim (hs_eq (Fin.ext hseq))
            · rw [basis_mul_basis_of_pos ht1 (by omega),
                dite_eq_right_of_eq_false (eq_false (by simp [t]; omega)), smul_zero]
      simp_rw [hterm]; simp
    have hbinom_ne : (((q - 1).choose (s₀ - 1) : ℕ) : F) ≠ 0 := by
      rw [hq_def, natCast_choose_prime_pow_sub_one (F := F) (by omega)]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    let u : F := toVec x ⟨s₀, hs₀_lt⟩ * (((q - 1).choose (s₀ - 1) : ℕ) : F)
    have hm_left := I.mul_mem_left (u⁻¹ • basis F q a b t) x hxI
    rw [hprod u⁻¹] at hm_left
    rwa [show u⁻¹ * toVec x ⟨s₀, hs₀_lt⟩ * (((q - 1).choose (s₀ - 1) : ℕ) : F) = 1 by
      rw [mul_assoc]; exact inv_mul_cancel₀ (mul_ne_zero hxs₀ hbinom_ne), one_smul] at hm_left
  · push Not at hpos_supp
    set c₀ : F := toVec x ⟨0, by omega⟩
    have hx_eq : x = c₀ • basis F q a b ⟨0, by omega⟩ := by
      conv_lhs => rw [eq_sum_basis x]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · intro s _ hs_ne
        have hs1 : 1 ≤ s.val := by have : s.val ≠ 0 := fun h ↦ hs_ne (Fin.ext h); omega
        rw [hpos_supp s hs1, zero_smul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hc0 : c₀ ≠ 0 := fun hc ↦ hx0 (by rw [hx_eq, hc, zero_smul])
    have hm_right := I.mul_mem_right x (c₀⁻¹ • basis F q a b ⟨2, by omega⟩) hxI
    rw [hx_eq, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hc0, one_smul,
      basis_zero_mul_basis_of_two_le (by simp)] at hm_right
    have hm_last := I.mul_mem_left (basis F q a b ⟨q - 1, by omega⟩) _ (by simpa using hm_right)
    rwa [basis_mul_basis_one (by simp; omega)] at hm_last

/-- **Simplicity of odd-characteristic Albert–Xu Novikov algebras** (`2 < p`, `1 ≤ n`):
for every prime `p > 2`, every `n ≥ 1`, and all parameters `a b : F` over a field `F` of
characteristic `p`, `AlbertXu F (p ^ n) a b` is a simple non-unital non-associative ring. -/
theorem isSimpleRing_of_two_lt_prime {p : ℕ} [Fact p.Prime] [CharP F p] (hp : 2 < p)
    {n : ℕ} (hn : 1 ≤ n) (a b : F) :
    IsSimpleRing (AlbertXu F (p ^ n) a b) :=
  isSimpleRing_of_three_le_pow
    (calc 3 ≤ p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn) a b

/-- Simplicity in the remaining prime-power boundary case `m = 2` (`p = 2, n = 1`) when
`a ≠ 0 ∨ b ≠ 0`. -/
private theorem isSimpleRing_two_of_ne_zero {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    IsSimpleRing (AlbertXu F 2 a b) := by
  refine ⟨⟨fun I ↦ or_iff_not_imp_left.mpr fun hI ↦ ?_⟩⟩
  obtain ⟨x, hxI, hx0⟩ := exists_ne_zero_of_ne_bot hI
  suffices h1 : basis F 2 a b ⟨1, by omega⟩ ∈ I from
    twoSidedIdeal_eq_top_of_basis_one_mem (le_refl 2) h1
  set c₀ : F := toVec x ⟨0, by omega⟩; set c₁ : F := toVec x ⟨1, by omega⟩
  have hx_decomp : x = c₀ • basis F 2 a b ⟨0, by omega⟩ + c₁ • basis F 2 a b ⟨1, by omega⟩ := by
    simpa [Fin.sum_univ_two, c₀, c₁] using eq_sum_basis x
  by_cases hx1 : c₁ ≠ 0
  · have hm_left := I.mul_mem_left (c₁⁻¹ • basis F 2 a b ⟨1, by omega⟩) x hxI
    rw [hx_decomp, mul_add, smul_mul_assoc, mul_smul_comm, basis_mul_basis_zero (by simp),
      smul_zero, smul_zero, zero_add, smul_mul_assoc, mul_smul_comm,
      basis_mul_basis_one (by simp), smul_smul, inv_mul_cancel₀ hx1, one_smul] at hm_left
    exact hm_left
  · push Not at hx1
    rw [hx1, zero_smul, add_zero] at hx_decomp
    have hx0_ne : c₀ ≠ 0 := fun h ↦ hx0 (by rw [hx_decomp, h, zero_smul])
    rcases hab with ha | hb
    · have hm_right := I.mul_mem_right x ((c₀ * a)⁻¹ • basis F 2 a b ⟨0, by omega⟩) hxI
      rw [hx_decomp, smul_mul_assoc, mul_smul_comm, basis_zero_mul_basis_zero (by omega),
        smul_smul, smul_smul] at hm_right
      have hsc : c₀ * (c₀ * a)⁻¹ * a = 1 := by
        calc c₀ * (c₀ * a)⁻¹ * a = (c₀ * a)⁻¹ * (c₀ * a) := by ring
          _ = 1 := inv_mul_cancel₀ (mul_ne_zero hx0_ne ha)
      rwa [show (⟨2 - 1, by omega⟩ : Fin 2) = ⟨1, by omega⟩ from rfl, hsc, one_smul] at hm_right
    · have hm1 := I.mul_mem_right x ((c₀ * b)⁻¹ • basis F 2 a b ⟨1, by omega⟩) hxI
      rw [hx_decomp, smul_mul_assoc, mul_smul_comm, basis_zero_mul_basis_one (le_refl 2),
        smul_add, smul_add, smul_smul, smul_smul, smul_smul] at hm1
      have hm2 := I.mul_mem_left (basis F 2 a b ⟨1, by omega⟩) _ hm1
      rw [show (⟨2 - 1, by omega⟩ : Fin 2) = ⟨1, by omega⟩ from rfl, mul_add, mul_smul_comm,
        basis_mul_basis_zero (by simp), smul_zero, zero_add, mul_smul_comm,
        basis_mul_basis_one (by simp)] at hm2
      have hsc : c₀ * (c₀ * b)⁻¹ * b = 1 := by
        calc c₀ * (c₀ * b)⁻¹ * b = (c₀ * b)⁻¹ * (c₀ * b) := by ring
          _ = 1 := inv_mul_cancel₀ (mul_ne_zero hx0_ne hb)
      rwa [hsc, one_smul] at hm2

/-- Simplicity in the 1-dimensional boundary case `m = 1` when `a ≠ 0`. -/
private theorem isSimpleRing_one_of_ne_zero {a : F} (ha : a ≠ 0) (b : F) :
    IsSimpleRing (AlbertXu F 1 a b) := by
  refine ⟨⟨fun I ↦ or_iff_not_imp_left.mpr fun hI ↦ ?_⟩⟩
  obtain ⟨x, hxI, hx0⟩ := exists_ne_zero_of_ne_bot hI
  set c₀ : F := toVec x ⟨0, by omega⟩
  have hx_eq : x = c₀ • basis F 1 a b ⟨0, by omega⟩ := by
    simpa [Fin.sum_univ_one, c₀] using eq_sum_basis x
  have hx0_ne : c₀ ≠ 0 := fun h ↦ hx0 (by rw [hx_eq, h, zero_smul])
  rw [eq_top_iff]; intro v _
  set v₀ : F := toVec v ⟨0, by omega⟩
  have hv_eq : v = v₀ • basis F 1 a b ⟨0, by omega⟩ := by
    simpa [Fin.sum_univ_one, v₀] using eq_sum_basis v
  have hm := I.mul_mem_right x ((v₀ * (c₀ * a)⁻¹) • basis F 1 a b ⟨0, by omega⟩) hxI
  rw [hx_eq, smul_mul_assoc, mul_smul_comm, basis_zero_mul_basis_zero (le_refl 1),
    smul_smul, smul_smul] at hm
  have hsc : c₀ * (v₀ * (c₀ * a)⁻¹) * a = v₀ := by
    calc c₀ * (v₀ * (c₀ * a)⁻¹) * a = v₀ * ((c₀ * a)⁻¹ * (c₀ * a)) := by ring
      _ = v₀ := by rw [inv_mul_cancel₀ (mul_ne_zero hx0_ne ha), mul_one]
  rwa [show (⟨1 - 1, by omega⟩ : Fin 1) = ⟨0, by omega⟩ from rfl, hsc, ← hv_eq] at hm

/-- Arithmetic helper: if `p` is prime, `1 ≤ n`, and `p ^ n < 3`, then `p = 2` and `n = 1`. -/
private theorem prime_pow_eq_two_of_lt_three {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hlt : ¬(3 ≤ p ^ n)) : p = 2 ∧ n = 1 := by
  have hp_ge : 2 ≤ p := hp.two_le
  have hp_le : p ≤ p ^ n := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hn
  have hp2 : p = 2 := by omega
  refine ⟨hp2, ?_⟩
  subst hp2
  by_contra hne
  have h4 : 4 ≤ 2 ^ n :=
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **Full simplicity theorem for Albert–Xu Novikov algebras `AlbertXu F (p ^ n) a b`** over a
field `F` of prime characteristic `p`. -/
theorem isSimpleRing {p : ℕ} [hp : Fact p.Prime] [CharP F p] {n : ℕ} {a b : F}
    (h : (1 ≤ n ∧ (2 < p ∨ 2 ≤ n ∨ a ≠ 0 ∨ b ≠ 0)) ∨ (n = 0 ∧ a ≠ 0)) :
    IsSimpleRing (AlbertXu F (p ^ n) a b) := by
  rcases h with ⟨hn1, hcases⟩ | ⟨rfl, ha⟩
  · rcases hcases with hp2 | hn2 | ha | hb
    · exact isSimpleRing_of_two_lt_prime hp2 hn1 a b
    · have hq : 3 ≤ p ^ n :=
        calc 3 ≤ 2 ^ 2 := by decide
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.out.two_le 2
          _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn2
      exact isSimpleRing_of_three_le_pow hq a b
    · by_cases hq : 3 ≤ p ^ n
      · exact isSimpleRing_of_three_le_pow hq a b
      · obtain ⟨rfl, rfl⟩ := prime_pow_eq_two_of_lt_three hp.out hn1 hq
        exact isSimpleRing_two_of_ne_zero (Or.inl ha)
    · by_cases hq : 3 ≤ p ^ n
      · exact isSimpleRing_of_three_le_pow hq a b
      · obtain ⟨rfl, rfl⟩ := prime_pow_eq_two_of_lt_three hp.out hn1 hq
        exact isSimpleRing_two_of_ne_zero (Or.inr hb)
  · exact isSimpleRing_one_of_ne_zero ha b

end Simplicity

end AlbertXu
end LeftNovikovRing
