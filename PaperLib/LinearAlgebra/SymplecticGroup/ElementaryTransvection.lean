module

public import PaperLib.LinearAlgebra.SymplecticGroup.FormPreserving
public import PaperLib.GroupTheory.ArithmeticLattice.SymplecticPerfect

import Mathlib.Tactic.Group

/-!
# Elementary Symplectic Transvections, Steinberg Relations, and the Split-Coordinate Bridge

This module develops the block-diagonal elementary symplectic transvections on `Fin (2 * m)` over
any commutative ring `R`, proving their preservation of `Matrix.symplecticBlockDiag m R`, the
three rank-two Steinberg commutator identities, and the exact subgroup isomorphism identifying
`Matrix.GeneralLinearGroup.symplecticElemSubgroup m R` with
`TauCeti.GLSymplecticFin.symplecticElementarySubgroup m R` under standard Lean axioms.

## Main declarations

* `Matrix.symplecticPairFlip`, `Matrix.symplecticSign`, `Matrix.symplecticElemMatrix`, and
  `Matrix.symplecticBlockDiag_apply_eq_ite`.
* `Matrix.GeneralLinearGroup.symplecticElemUnit` and its functoriality, preservation, and
  flip-symmetry API (`symplecticElemUnit_mem_stdSymplecticSubgroup`,
  `symplecticElemUnit_symm_flip`).
* `Matrix.GeneralLinearGroup.commutator_symplecticElemUnit_long_short`,
  `commutator_symplecticElemUnit_short_short`, `commutator_symplecticElemUnit_short_long`.
* `Matrix.GeneralLinearGroup.symplecticElemSubgroup`,
  `map_symplecticElemSubgroup_stdSymplecticEquivGLSymplecticFin`,
  `symplecticElemSubgroup_eq_stdSymplecticSubgroup_of_isLocalRing`, and integral witnesses.

## References

* Ruddarraju Amrutha, Pratyusha Chattopadhyay, *Equality of elementary symplectic group and
  symplectic group*, arXiv:2412.10696 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

/-! ## 1. Symplectic pair flip, sign, and elementary symplectic matrices -/

namespace Matrix

section PairFlipAndSign

/-- The canonical involutive pair flip on `Fin (2 * m)`, exchanging `2 * r` and `2 * r + 1`. -/
def symplecticPairFlip {m : ℕ} (i : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if (i : ℕ) % 2 = 0 then (i : ℕ) + 1 else (i : ℕ) - 1,
    by have hi := i.isLt; split_ifs <;> omega⟩

/-- Definitional unfolding of `Matrix.symplecticPairFlip`. -/
theorem symplecticPairFlip_def {m : ℕ} (i : Fin (2 * m)) :
    symplecticPairFlip i =
      ⟨if (i : ℕ) % 2 = 0 then (i : ℕ) + 1 else (i : ℕ) - 1,
        by have hi := i.isLt; split_ifs <;> omega⟩ := by rfl

/-- `Matrix.symplecticPairFlip` is an involution. -/
@[simp]
theorem symplecticPairFlip_symplecticPairFlip {m : ℕ} (i : Fin (2 * m)) :
    symplecticPairFlip (symplecticPairFlip i) = i := by
  ext; rw [symplecticPairFlip_def, symplecticPairFlip_def]; dsimp only
  have hi := i.isLt; split_ifs <;> omega

/-- `Matrix.symplecticPairFlip` has no fixed points. -/
theorem symplecticPairFlip_ne {m : ℕ} (i : Fin (2 * m)) : symplecticPairFlip i ≠ i := by
  intro h; have hval := congrArg Fin.val h; rw [symplecticPairFlip_def] at hval; dsimp at hval
  split_ifs at hval <;> omega

/-- `Matrix.symplecticPairFlip` is injective. -/
theorem symplecticPairFlip_injective {m : ℕ} :
    Function.Injective (symplecticPairFlip (m := m)) :=
  Function.Involutive.injective symplecticPairFlip_symplecticPairFlip

/-- `symplecticPairFlip i = j ↔ i = symplecticPairFlip j`. -/
theorem symplecticPairFlip_eq_iff {m : ℕ} (i j : Fin (2 * m)) :
    symplecticPairFlip i = j ↔ i = symplecticPairFlip j :=
  ⟨fun h ↦ h ▸ (symplecticPairFlip_symplecticPairFlip i).symm,
    fun h ↦ h ▸ symplecticPairFlip_symplecticPairFlip j⟩

/-- The sum `i + symplecticPairFlip i` is always odd, so `(-1)^(i + symplecticPairFlip i) = -1`. -/
theorem symplecticPairFlip_add_parity {m : ℕ} (R : Type*) [Ring R] (i : Fin (2 * m)) :
    (-1 : R) ^ ((i : ℕ) + (symplecticPairFlip i : ℕ)) = -1 := by
  rw [symplecticPairFlip_def]; dsimp only
  have ⟨k, hk⟩ : ∃ k : ℕ,
      (i : ℕ) + (if (i : ℕ) % 2 = 0 then (i : ℕ) + 1 else (i : ℕ) - 1) = 2 * k + 1 := by
    split_ifs with h <;> [exact ⟨(i : ℕ), by omega⟩; exact ⟨(i : ℕ) - 1, by omega⟩]
  rw [hk, pow_add, pow_mul, pow_one]; norm_num

private theorem neg_one_pow_symplecticPairFlip {m : ℕ} (R : Type*) [Ring R] (i : Fin (2 * m)) :
    (-1 : R) ^ (symplecticPairFlip i : ℕ) = -((-1 : R) ^ (i : ℕ)) := by
  rw [symplecticPairFlip_def]; dsimp only; split_ifs with h
  · rw [pow_succ, show (i : ℕ) = 2 * ((i : ℕ) / 2) by omega, pow_mul]; norm_num
  · rw [show (i : ℕ) - 1 = 2 * ((i : ℕ) / 2) by omega, pow_mul]
    conv_rhs => rw [show (i : ℕ) = 2 * ((i : ℕ) / 2) + 1 by omega, pow_add, pow_mul, pow_one]
    norm_num

/-- Entrywise characterization of `Matrix.symplecticBlockDiag m R` via
`Matrix.symplecticPairFlip`. -/
theorem symplecticBlockDiag_apply_eq_ite {m : ℕ} (R : Type*) [Ring R] (i j : Fin (2 * m)) :
    symplecticBlockDiag m R i j =
      if j = symplecticPairFlip i then (-1 : R) ^ (i : ℕ) else 0 := by
  rw [symplecticBlockDiag_apply, symplecticPairFlip_def]
  have hi_lt := i.isLt
  by_cases hj : j = ⟨if (i : ℕ) % 2 = 0 then (i : ℕ) + 1 else (i : ℕ) - 1,
      by split_ifs <;> omega⟩
  · have hval := congrArg Fin.val hj
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim)]
    by_cases hi : (i : ℕ) % 2 = 0
    · simp only [hi, ↓reduceIte] at hval
      have hpow : (-1 : R) ^ (i : ℕ) = 1 := by
        rw [show (i : ℕ) = 2 * ((i : ℕ) / 2) by omega, pow_mul]; norm_num
      simp [show (i : ℕ) / 2 = (j : ℕ) / 2 by omega, hi, show (j : ℕ) % 2 = 1 by omega, hpow]
    · simp only [hi, ↓reduceIte] at hval
      have hpow : (-1 : R) ^ (i : ℕ) = -1 := by
        rw [show (i : ℕ) = 2 * ((i : ℕ) / 2) + 1 by omega, pow_add, pow_mul, pow_one]; norm_num
      simp [show (i : ℕ) / 2 = (j : ℕ) / 2 by omega, show (i : ℕ) % 2 = 1 by omega,
        show (j : ℕ) % 2 = 0 by omega, hpow]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
    have hval : (j : ℕ) ≠ if (i : ℕ) % 2 = 0 then (i : ℕ) + 1 else (i : ℕ) - 1 :=
      fun h ↦ hj (Fin.ext h)
    by_cases hdiv : (i : ℕ) / 2 = (j : ℕ) / 2
    · simp only [hdiv, ↓reduceIte]; split_ifs at hval with hi
      · simp [hi, show (j : ℕ) % 2 ≠ 1 by omega]
      · simp [hi, show (j : ℕ) % 2 ≠ 0 by omega]
    · simp [hdiv]

/-- The parity sign `(-1)^(i + j)` governing the paired off-diagonal entry of an elementary
symplectic matrix. -/
def symplecticSign {m : ℕ} (R : Type*) [Ring R] (i j : Fin (2 * m)) : R :=
  (-1 : R) ^ ((i : ℕ) + (j : ℕ))

/-- Definitional unfolding of `Matrix.symplecticSign`. -/
theorem symplecticSign_def {m : ℕ} (R : Type*) [Ring R] (i j : Fin (2 * m)) :
    symplecticSign R i j = (-1 : R) ^ ((i : ℕ) + (j : ℕ)) := by rfl

/-- Symmetry of `Matrix.symplecticSign`: `symplecticSign R i j = symplecticSign R j i`. -/
theorem symplecticSign_symm {m : ℕ} (R : Type*) [Ring R] (i j : Fin (2 * m)) :
    symplecticSign R i j = symplecticSign R j i := by
  rw [symplecticSign_def, symplecticSign_def, Nat.add_comm]

/-- Applying `Matrix.symplecticPairFlip` on the left negates `Matrix.symplecticSign`. -/
theorem symplecticSign_flip_left {m : ℕ} (R : Type*) [Ring R] (i j : Fin (2 * m)) :
    symplecticSign R (symplecticPairFlip i) j = -symplecticSign R i j := by
  rw [symplecticSign_def, symplecticSign_def, pow_add, pow_add, neg_one_pow_symplecticPairFlip,
    neg_mul]

/-- Applying `Matrix.symplecticPairFlip` on the right negates `Matrix.symplecticSign`. -/
theorem symplecticSign_flip_right {m : ℕ} (R : Type*) [Ring R] (i j : Fin (2 * m)) :
    symplecticSign R i (symplecticPairFlip j) = -symplecticSign R i j := by
  rw [symplecticSign_symm, symplecticSign_flip_left, symplecticSign_symm]

private theorem symplecticSign_sq {m : ℕ} (R : Type*) [Ring R] (i j : Fin (2 * m)) :
    symplecticSign R i j * symplecticSign R i j = 1 := by
  rw [symplecticSign_def, ← pow_add, ← two_mul, pow_mul]; norm_num

private theorem symplecticSign_mul_symplecticSign {m : ℕ} (R : Type*) [Ring R]
    (i j k : Fin (2 * m)) :
    symplecticSign R i j * symplecticSign R j k = symplecticSign R i k := by
  rw [symplecticSign_def, symplecticSign_def, symplecticSign_def, ← pow_add,
    show (i : ℕ) + (j : ℕ) + ((j : ℕ) + (k : ℕ)) = ((i : ℕ) + (k : ℕ)) + 2 * (j : ℕ) by omega,
    pow_add, pow_mul]; norm_num

end PairFlipAndSign

section ElemMatrix

/-- The elementary symplectic matrix `E_{i, j}(a)` on `Fin (2 * m)` with respect to
`Matrix.symplecticBlockDiag m R`. -/
def symplecticElemMatrix {m : ℕ} {R : Type*} [Ring R] {i j : Fin (2 * m)}
    (_hij : i ≠ j) (a : R) : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  if i = symplecticPairFlip j then 1 + single i j a
  else 1 + single i j a -
    single (symplecticPairFlip j) (symplecticPairFlip i) (symplecticSign R i j * a)

/-- Definitional unfolding of `Matrix.symplecticElemMatrix`. -/
theorem symplecticElemMatrix_def {m : ℕ} {R : Type*} [Ring R] {i j : Fin (2 * m)}
    (hij : i ≠ j) (a : R) :
    symplecticElemMatrix hij a =
      if i = symplecticPairFlip j then 1 + single i j a
      else 1 + single i j a -
        single (symplecticPairFlip j) (symplecticPairFlip i) (symplecticSign R i j * a) := by rfl

/-- Entrywise formula for `Matrix.symplecticElemMatrix`. -/
@[simp]
theorem symplecticElemMatrix_apply {m : ℕ} {R : Type*} [Ring R] {i j : Fin (2 * m)}
    (hij : i ≠ j) (a : R) (r s : Fin (2 * m)) :
    symplecticElemMatrix hij a r s =
      (if r = s then (1 : R) else 0) + (if r = i ∧ s = j then a else 0) -
        if i ≠ symplecticPairFlip j ∧ r = symplecticPairFlip j ∧ s = symplecticPairFlip i
        then symplecticSign R i j * a else 0 := by
  rw [symplecticElemMatrix_def]
  by_cases h : i = symplecticPairFlip j <;>
    simp [h, Matrix.one_apply, Matrix.single_apply, eq_comm]

private theorem symplecticElemMatrix_mul {m : ℕ} {R : Type*} [Ring R] {i j : Fin (2 * m)}
    (hij : i ≠ j) (a b : R) :
    symplecticElemMatrix hij a * symplecticElemMatrix hij b = symplecticElemMatrix hij (a + b) := by
  rw [symplecticElemMatrix_def, symplecticElemMatrix_def, symplecticElemMatrix_def]
  split_ifs with h
  · simp only [add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, add_assoc, ← Matrix.single_add]
  · have h1 : symplecticPairFlip i ≠ symplecticPairFlip j := symplecticPairFlip_injective.ne hij
    simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ h1,
      Matrix.single_mul_single_of_ne _ _ _ _ (symplecticPairFlip_ne j).symm,
      Matrix.single_mul_single_of_ne _ _ _ _ (symplecticPairFlip_ne i), sub_zero, add_zero]
    rw [Matrix.single_add, Matrix.single_add]
    abel

/-- Multiplying `Matrix.symplecticElemMatrix hij a` by `Matrix.symplecticElemMatrix hij (-a)`
yields `1`. -/
theorem symplecticElemMatrix_mul_neg {m : ℕ} {R : Type*} [Ring R] {i j : Fin (2 * m)}
    (hij : i ≠ j) (a : R) :
    symplecticElemMatrix hij a * symplecticElemMatrix hij (-a) = 1 := by
  rw [symplecticElemMatrix_mul, add_neg_cancel, symplecticElemMatrix_def]
  split_ifs <;> simp

/-- Transposing `Matrix.symplecticElemMatrix hij a` swaps `i` and `j`. -/
theorem symplecticElemMatrix_transpose {m : ℕ} {R : Type*} [Ring R] {i j : Fin (2 * m)}
    (hij : i ≠ j) (a : R) :
    (symplecticElemMatrix hij a)ᵀ = symplecticElemMatrix hij.symm a := by
  rw [symplecticElemMatrix_def, symplecticElemMatrix_def]
  have heq : i = symplecticPairFlip j ↔ j = symplecticPairFlip i := by
    rw [eq_comm, symplecticPairFlip_eq_iff, eq_comm]
  by_cases h1 : i = symplecticPairFlip j
  · have h2 : j = symplecticPairFlip i := heq.mp h1
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim),
      ite_eq_left_iff.mpr (fun hn ↦ (hn h2).elim)]
    simp [Matrix.transpose_add, Matrix.transpose_single]
  · have h2 : j ≠ symplecticPairFlip i := fun h ↦ h1 (heq.mpr h)
    rw [ite_eq_right_iff.mpr (fun hp ↦ (h1 hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h2 hp).elim)]
    simp [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_single,
      symplecticSign_symm]

end ElemMatrix

end Matrix

/-! ## 2. Elementary symplectic units and Steinberg commutator identities -/

namespace Matrix.GeneralLinearGroup

section ElemUnit

variable {m : ℕ} {R : Type*} [CommRing R]

/-- The elementary symplectic unit `E_{i, j}(a)` in `GL (Fin (2 * m)) R`. -/
def symplecticElemUnit {i j : Fin (2 * m)} (hij : i ≠ j) (a : R) : GL (Fin (2 * m)) R where
  val := Matrix.symplecticElemMatrix hij a
  inv := Matrix.symplecticElemMatrix hij (-a)
  val_inv := Matrix.symplecticElemMatrix_mul_neg hij a
  inv_val := by simpa only [neg_neg] using Matrix.symplecticElemMatrix_mul_neg hij (-a)

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.symplecticElemUnit`. -/
theorem symplecticElemUnit_def {i j : Fin (2 * m)} (hij : i ≠ j) (a : R) :
    symplecticElemUnit hij a =
      { val := Matrix.symplecticElemMatrix hij a
        inv := Matrix.symplecticElemMatrix hij (-a)
        val_inv := Matrix.symplecticElemMatrix_mul_neg hij a
        inv_val := by
          simpa only [neg_neg] using Matrix.symplecticElemMatrix_mul_neg hij (-a) } := by
  rfl

/-- Underlying matrix of `symplecticElemUnit hij a`. -/
@[simp, grind =]
theorem coe_symplecticElemUnit {i j : Fin (2 * m)} (hij : i ≠ j) (a : R) :
    ((symplecticElemUnit hij a : GL (Fin (2 * m)) R) : Matrix (Fin (2 * m)) (Fin (2 * m)) R) =
      Matrix.symplecticElemMatrix hij a := by rfl

/-- Underlying matrix of `(symplecticElemUnit hij a)⁻¹`. -/
theorem coe_inv_symplecticElemUnit {i j : Fin (2 * m)} (hij : i ≠ j) (a : R) :
    (((symplecticElemUnit hij a)⁻¹ : GL (Fin (2 * m)) R) : Matrix (Fin (2 * m)) (Fin (2 * m)) R) =
      Matrix.symplecticElemMatrix hij (-a) := by rfl

/-- The elementary symplectic unit with parameter `0` is `1`. -/
@[simp]
theorem symplecticElemUnit_zero {i j : Fin (2 * m)} (hij : i ≠ j) :
    symplecticElemUnit hij (0 : R) = 1 :=
  Units.ext (by
    rw [coe_symplecticElemUnit, Units.val_one, Matrix.symplecticElemMatrix_def]
    split_ifs <;> simp)

/-- Additivity of parameters for `symplecticElemUnit`. -/
theorem symplecticElemUnit_add {i j : Fin (2 * m)} (hij : i ≠ j) (a b : R) :
    symplecticElemUnit hij (a + b) = symplecticElemUnit hij a * symplecticElemUnit hij b :=
  Units.ext (by
    rw [Units.val_mul, coe_symplecticElemUnit, coe_symplecticElemUnit, coe_symplecticElemUnit]
    exact (Matrix.symplecticElemMatrix_mul hij a b).symm)

/-- Inverting an elementary symplectic unit negates its parameter. -/
@[simp]
theorem symplecticElemUnit_inv {i j : Fin (2 * m)} (hij : i ≠ j) (a : R) :
    (symplecticElemUnit hij a)⁻¹ = symplecticElemUnit hij (-a) :=
  Units.ext (by rw [coe_inv_symplecticElemUnit, coe_symplecticElemUnit])

/-- Entrywise application of a ring homomorphism commutes with `symplecticElemUnit`. -/
@[simp]
theorem map_symplecticElemUnit {S : Type*} [CommRing S] (f : R →+* S)
    {i j : Fin (2 * m)} (hij : i ≠ j) (a : R) :
    Matrix.GeneralLinearGroup.map f (symplecticElemUnit hij a) =
      symplecticElemUnit hij (f a) := by
  ext r s; simp [Matrix.GeneralLinearGroup.map_apply, apply_ite f, Matrix.symplecticSign_def]

private theorem single_mul_symplecticBlockDiag {p q : Fin (2 * m)} (c : R) :
    Matrix.single p q c * Matrix.symplecticBlockDiag m R =
      Matrix.single p (Matrix.symplecticPairFlip q) (c * (-1 : R) ^ (q : ℕ)) := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single q]
  · simp only [Matrix.single_apply, Matrix.symplecticBlockDiag_apply_eq_ite]
    by_cases hr : p = r
    · by_cases hs : s = Matrix.symplecticPairFlip q
      · subst hr hs; simp
      · have hs' : Matrix.symplecticPairFlip q ≠ s := fun h ↦ hs h.symm
        simp [hr, hs, hs']
    · simp [hr]
  · intro k _ hk; simp [Ne.symm hk]
  · intro hq; exact False.elim (hq (Finset.mem_univ q))

private theorem symplecticBlockDiag_mul_single {p q : Fin (2 * m)} (c : R) :
    Matrix.symplecticBlockDiag m R * Matrix.single p q c =
      Matrix.single (Matrix.symplecticPairFlip p) q (-((-1 : R) ^ (p : ℕ)) * c) := by
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · simp only [Matrix.single_apply, Matrix.symplecticBlockDiag_apply_eq_ite]
    have hflip : p = Matrix.symplecticPairFlip r ↔ Matrix.symplecticPairFlip p = r := by
      rw [Matrix.symplecticPairFlip_eq_iff, eq_comm]
    by_cases hr : Matrix.symplecticPairFlip p = r
    · by_cases hs : q = s
      · subst hr hs; simp [Matrix.neg_one_pow_symplecticPairFlip]
      · simp [hs]
    · have hr' : p ≠ Matrix.symplecticPairFlip r := fun h ↦ hr (hflip.mp h)
      simp [hr, hr']
  · intro k _ hk; simp [Ne.symm hk]
  · intro hp; exact False.elim (hp (Finset.mem_univ p))

/-- Every elementary symplectic unit `symplecticElemUnit hij a` preserves
`Matrix.symplecticBlockDiag m R`. -/
theorem symplecticElemUnit_mem_stdSymplecticSubgroup {i j : Fin (2 * m)} (hij : i ≠ j) (a : R) :
    symplecticElemUnit hij a ∈ stdSymplecticSubgroup m R := by
  rw [mem_stdSymplecticSubgroup_iff, coe_symplecticElemUnit, Matrix.symplecticElemMatrix_def]
  set J := Matrix.symplecticBlockDiag m R
  split_ifs with h
  · have hσi : Matrix.symplecticPairFlip i = j := (Matrix.symplecticPairFlip_eq_iff i j).mpr h
    have hcancel : Matrix.single j j (a * (-1 : R) ^ (i : ℕ)) +
        Matrix.single j j (-((-1 : R) ^ (i : ℕ)) * a) = 0 := by
      rw [← Matrix.single_add, neg_mul, mul_comm a, add_neg_cancel, Matrix.single_zero]
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul,
      single_mul_symplecticBlockDiag, symplecticBlockDiag_mul_single, hσi,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, add_assoc J, hcancel, add_zero]
  · have hsign : Matrix.symplecticSign R i j * (-1 : R) ^ (j : ℕ) = (-1 : R) ^ (i : ℕ) := by
      rw [Matrix.symplecticSign_def, ← pow_add,
        show (i : ℕ) + (j : ℕ) + (j : ℕ) = (i : ℕ) + 2 * (j : ℕ) by omega,
        pow_add, pow_mul]; norm_num
    have hpow_j := Matrix.neg_one_pow_symplecticPairFlip R j
    let D := Matrix.single i j a -
      Matrix.single (Matrix.symplecticPairFlip j) (Matrix.symplecticPairFlip i)
        (Matrix.symplecticSign R i j * a)
    have hDt : (1 + D)ᵀ = 1 + Dᵀ := by rw [Matrix.transpose_add, Matrix.transpose_one]
    have hDtJ : Dᵀ * J =
        Matrix.single j (Matrix.symplecticPairFlip i) (a * (-1 : R) ^ (i : ℕ)) +
          Matrix.single (Matrix.symplecticPairFlip i) j (a * (-1 : R) ^ (i : ℕ)) := by
      rw [Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single, Matrix.sub_mul,
        single_mul_symplecticBlockDiag, single_mul_symplecticBlockDiag,
        Matrix.symplecticPairFlip_symplecticPairFlip, hpow_j, sub_eq_add_neg, Matrix.single_neg]
      congr 2; rw [mul_neg, neg_neg, mul_right_comm, hsign, mul_comm]
    have hJD : J * D = -(Dᵀ * J) := by
      rw [hDtJ, Matrix.mul_sub, symplecticBlockDiag_mul_single, symplecticBlockDiag_mul_single,
        Matrix.symplecticPairFlip_symplecticPairFlip, hpow_j, sub_eq_add_neg, neg_add,
        add_comm (Matrix.single (Matrix.symplecticPairFlip i) j _)]
      congr 1
      · congr 2; rw [neg_neg, ← mul_assoc, mul_comm ((-1 : R) ^ (j : ℕ)), hsign, mul_comm]
      · rw [Matrix.single_neg]; congr 1; rw [neg_mul, mul_comm]
    have hquad : Dᵀ * J * D = 0 := by
      rw [hDtJ]
      simp [D, Matrix.add_mul, Matrix.mul_sub,
        Matrix.single_mul_single_of_ne _ _ _ _ (Matrix.symplecticPairFlip_ne i),
        Matrix.single_mul_single_of_ne _ _ _ _ (Matrix.symplecticPairFlip_ne j).symm,
        Matrix.single_mul_single_of_ne _ _ _ _ (Matrix.symplecticPairFlip_injective.ne hij),
        Matrix.single_mul_single_of_ne _ _ _ _ hij.symm]
    rw [add_sub_assoc]
    change (1 + D)ᵀ * J * (1 + D) = J
    rw [hDt, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.add_mul J (Dᵀ * J) D, hJD, hquad, add_zero, add_assoc J, add_neg_cancel, add_zero]

/-- Symmetry of `symplecticElemUnit` under index flipping and sign twist:
`E_{i, j}(a) = E_{σ j, σ i}(-symplecticSign R i j * a)`. -/
theorem symplecticElemUnit_symm_flip {i j : Fin (2 * m)} (hij : i ≠ j) (a : R) :
    symplecticElemUnit hij a =
      symplecticElemUnit (Matrix.symplecticPairFlip_injective.ne hij.symm)
        (-Matrix.symplecticSign R i j * a) := by
  apply Units.ext
  rw [coe_symplecticElemUnit, coe_symplecticElemUnit, Matrix.symplecticElemMatrix_def,
    Matrix.symplecticElemMatrix_def]
  by_cases h : i = Matrix.symplecticPairFlip j
  · have h' : Matrix.symplecticPairFlip j =
        Matrix.symplecticPairFlip (Matrix.symplecticPairFlip i) := by
      rw [Matrix.symplecticPairFlip_symplecticPairFlip, h]
    have hsign : Matrix.symplecticSign R (Matrix.symplecticPairFlip j) j = -1 := by
      rw [Matrix.symplecticSign_def, Nat.add_comm, Matrix.symplecticPairFlip_add_parity]
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), ite_eq_left_iff.mpr (fun hn ↦ (hn h').elim),
      h, hsign, neg_neg, one_mul, Matrix.symplecticPairFlip_symplecticPairFlip]
  · have h' : Matrix.symplecticPairFlip j ≠
        Matrix.symplecticPairFlip (Matrix.symplecticPairFlip i) := by
      rw [Matrix.symplecticPairFlip_symplecticPairFlip]; exact Ne.symm h
    have hsign :
        Matrix.symplecticSign R (Matrix.symplecticPairFlip j) (Matrix.symplecticPairFlip i) =
          Matrix.symplecticSign R i j := by
      rw [Matrix.symplecticSign_flip_left, Matrix.symplecticSign_flip_right, neg_neg,
        Matrix.symplecticSign_symm]
    rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h' hp).elim),
      Matrix.symplecticPairFlip_symplecticPairFlip,
      Matrix.symplecticPairFlip_symplecticPairFlip, hsign]
    have hsq : Matrix.symplecticSign R i j * (-Matrix.symplecticSign R i j * a) = -a := by
      calc Matrix.symplecticSign R i j * (-Matrix.symplecticSign R i j * a)
          = -(Matrix.symplecticSign R i j * Matrix.symplecticSign R i j) * a := by ring
        _ = -a := by rw [Matrix.symplecticSign_sq, neg_mul, one_mul]
    rw [hsq, ← Matrix.single_neg, neg_mul, ← Matrix.single_neg]; abel

/-! ### Steinberg symplectic commutator identities -/

private theorem coe_commutator_one_add_of_sq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : GL n R} {A B : Matrix n n R}
    (hX : (X : Matrix n n R) = 1 + A) (hXinv : ((X⁻¹ : GL n R) : Matrix n n R) = 1 - A)
    (hY : (Y : Matrix n n R) = 1 + B) (hYinv : ((Y⁻¹ : GL n R) : Matrix n n R) = 1 - B)
    (hA2 : A * A = 0) (hB2 : B * B = 0) :
    ((⁅X, Y⁆ : GL n R) : Matrix n n R) =
      1 + (A * B - B * A) + B * A * B - A * B * A + A * B * A * B := by
  rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, hX, hXinv, hY, hYinv]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc, hA2, hB2, Matrix.mul_zero, add_zero]
  abel

private theorem symplecticElemUnit_long_parts {i j : Fin (2 * m)} (hij : i ≠ j)
    (hσ : i = Matrix.symplecticPairFlip j) (a : R) :
    let D := Matrix.single i j a
    (symplecticElemUnit hij a : Matrix (Fin (2 * m)) (Fin (2 * m)) R) = 1 + D ∧
      (((symplecticElemUnit hij a)⁻¹ : GL (Fin (2 * m)) R) :
        Matrix (Fin (2 * m)) (Fin (2 * m)) R) = 1 - D ∧ D * D = 0 := by
  refine ⟨?_, ?_, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _⟩
  · simp [Matrix.symplecticElemMatrix_def, hσ]
  · simp [Matrix.symplecticElemMatrix_def, hσ, ← Matrix.single_neg, sub_eq_add_neg]

private theorem symplecticElemUnit_short_parts {i j : Fin (2 * m)} (hij : i ≠ j)
    (hσ : i ≠ Matrix.symplecticPairFlip j) (a : R) :
    let D := Matrix.single i j a -
      Matrix.single (Matrix.symplecticPairFlip j) (Matrix.symplecticPairFlip i)
        (Matrix.symplecticSign R i j * a)
    (symplecticElemUnit hij a : Matrix (Fin (2 * m)) (Fin (2 * m)) R) = 1 + D ∧
      (((symplecticElemUnit hij a)⁻¹ : GL (Fin (2 * m)) R) :
        Matrix (Fin (2 * m)) (Fin (2 * m)) R) = 1 - D ∧ D * D = 0 := by
  refine ⟨by simp [Matrix.symplecticElemMatrix_def, hσ, add_sub_assoc], ?_, ?_⟩
  · simp only [coe_inv_symplecticElemUnit, Matrix.symplecticElemMatrix_def,
      ite_eq_right_iff.mpr (fun h ↦ (hσ h).elim), mul_neg, ← Matrix.single_neg, sub_neg_eq_add]
    abel
  · simp [Matrix.sub_mul, Matrix.mul_sub,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ (Matrix.symplecticPairFlip_injective.ne hij),
      Matrix.single_mul_single_of_ne _ _ _ _ (Matrix.symplecticPairFlip_ne j).symm,
      Matrix.single_mul_single_of_ne _ _ _ _ (Matrix.symplecticPairFlip_ne i)]

/-- **Steinberg long-short commutator identity:** for `i ≠ j` and `σ i ≠ j`,
`⁅E_{i, σ i}(a), E_{σ i, j}(b)⁆ = E_{i, j}(ab) * E_{σ j, j}(ε_{ij} a b²)`. -/
theorem commutator_symplecticElemUnit_long_short {i j : Fin (2 * m)}
    (hij : i ≠ j) (hσij : Matrix.symplecticPairFlip i ≠ j) (a b : R) :
    ⁅symplecticElemUnit (Matrix.symplecticPairFlip_ne i).symm a,
        symplecticElemUnit hσij b⁆ =
      symplecticElemUnit hij (a * b) *
        symplecticElemUnit (Matrix.symplecticPairFlip_ne j)
          (Matrix.symplecticSign R i j * a * b ^ 2) := by
  have hiσj : i ≠ Matrix.symplecticPairFlip j :=
    fun h ↦ hσij ((Matrix.symplecticPairFlip_eq_iff i j).mpr h)
  have hσij_ne : Matrix.symplecticPairFlip i ≠ Matrix.symplecticPairFlip j :=
    Matrix.symplecticPairFlip_injective.ne hij
  obtain ⟨hX, hXinv, hA2⟩ := symplecticElemUnit_long_parts
    (Matrix.symplecticPairFlip_ne i).symm (Matrix.symplecticPairFlip_symplecticPairFlip i).symm a
  obtain ⟨hY, hYinv, hB2⟩ := symplecticElemUnit_short_parts hσij hσij_ne b
  set A := Matrix.single i (Matrix.symplecticPairFlip i) a
  have hB : Matrix.single (Matrix.symplecticPairFlip i) j b -
      Matrix.single (Matrix.symplecticPairFlip j)
          (Matrix.symplecticPairFlip (Matrix.symplecticPairFlip i))
        (Matrix.symplecticSign R (Matrix.symplecticPairFlip i) j * b) =
      Matrix.single (Matrix.symplecticPairFlip i) j b +
        Matrix.single (Matrix.symplecticPairFlip j) i (Matrix.symplecticSign R i j * b) := by
    rw [Matrix.symplecticPairFlip_symplecticPairFlip, Matrix.symplecticSign_flip_left, neg_mul,
      ← Matrix.single_neg, sub_neg_eq_add]
  rw [hB] at hY hYinv hB2
  set B := Matrix.single (Matrix.symplecticPairFlip i) j b +
    Matrix.single (Matrix.symplecticPairFlip j) i (Matrix.symplecticSign R i j * b)
  have hAB : A * B = Matrix.single i j (a * b) := by
    simp [A, B, Matrix.mul_add, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hσij_ne]
  have hBA : B * A = Matrix.single (Matrix.symplecticPairFlip j) (Matrix.symplecticPairFlip i)
      (Matrix.symplecticSign R i j * (a * b)) := by
    simp only [A, B, Matrix.add_mul, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, zero_add,
      Matrix.single_mul_single_same]; congr 1; ring
  have hBAB : B * A * B = Matrix.single (Matrix.symplecticPairFlip j) j
      (Matrix.symplecticSign R i j * a * b ^ 2) := by
    simp only [hBA, B, Matrix.mul_add, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hσij_ne, add_zero]; congr 1; ring
  have hABA : A * B * A = 0 := by rw [hAB]; exact Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _
  have hABAB : A * B * A * B = 0 := by rw [hABA, Matrix.zero_mul]
  apply Units.ext
  rw [coe_commutator_one_add_of_sq_zero hX hXinv hY hYinv hA2 hB2,
    hABAB, hABA, hBAB, hAB, hBA, sub_zero, add_zero,
    Units.val_mul, coe_symplecticElemUnit, coe_symplecticElemUnit,
    Matrix.symplecticElemMatrix_def, Matrix.symplecticElemMatrix_def,
    ite_eq_right_iff.mpr (fun h ↦ (hiσj h).elim), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.single_mul_single_of_ne _ _ _ _ (Matrix.symplecticPairFlip_ne j).symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hσij_ne, add_zero, sub_zero]
  abel

/-- **Steinberg short-short commutator identity:** when `i, j, k, σ i, σ j, σ k` are pairwise
distinct, `⁅E_{i, k}(a), E_{k, j}(b)⁆ = E_{i, j}(ab)`. -/
theorem commutator_symplecticElemUnit_short_short {i j k : Fin (2 * m)}
    (hij : i ≠ j) (hσ : i ≠ Matrix.symplecticPairFlip j) (hik : i ≠ k) (hkj : k ≠ j)
    (hkσi : k ≠ Matrix.symplecticPairFlip i) (hkσj : k ≠ Matrix.symplecticPairFlip j) (a b : R) :
    ⁅symplecticElemUnit hik a, symplecticElemUnit hkj b⁆ = symplecticElemUnit hij (a * b) := by
  have hiσk : i ≠ Matrix.symplecticPairFlip k :=
    fun h ↦ hkσi ((Matrix.symplecticPairFlip_eq_iff k i).mp h.symm)
  have hσik : Matrix.symplecticPairFlip i ≠ k := hkσi.symm
  have hσiσj : Matrix.symplecticPairFlip i ≠ Matrix.symplecticPairFlip j :=
    Matrix.symplecticPairFlip_injective.ne hij
  have hσkj : Matrix.symplecticPairFlip k ≠ j :=
    fun h ↦ hkσj ((Matrix.symplecticPairFlip_eq_iff k j).mp h)
  have hσki : Matrix.symplecticPairFlip k ≠ i :=
    fun h ↦ hkσi ((Matrix.symplecticPairFlip_eq_iff k i).mp h)
  obtain ⟨hX, hXinv, hA2⟩ := symplecticElemUnit_short_parts hik hiσk a
  obtain ⟨hY, hYinv, hB2⟩ := symplecticElemUnit_short_parts hkj hkσj b
  set A := Matrix.single i k a -
    Matrix.single (Matrix.symplecticPairFlip k) (Matrix.symplecticPairFlip i)
      (Matrix.symplecticSign R i k * a)
  set B := Matrix.single k j b -
    Matrix.single (Matrix.symplecticPairFlip j) (Matrix.symplecticPairFlip k)
      (Matrix.symplecticSign R k j * b)
  have hAB : A * B = Matrix.single i j (a * b) := by
    simp [A, B, Matrix.sub_mul, Matrix.mul_sub, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hkσj,
      Matrix.single_mul_single_of_ne _ _ _ _ hσik,
      Matrix.single_mul_single_of_ne _ _ _ _ hσiσj]
  have hBA : B * A = Matrix.single (Matrix.symplecticPairFlip j) (Matrix.symplecticPairFlip i)
      (Matrix.symplecticSign R i j * (a * b)) := by
    simp only [A, B, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ hσkj.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ hσki,
      Matrix.single_mul_single_same, sub_zero, zero_sub, neg_neg]
    congr 1
    calc (Matrix.symplecticSign R k j * b) * (Matrix.symplecticSign R i k * a)
        = (Matrix.symplecticSign R i k * Matrix.symplecticSign R k j) * (a * b) := by ring
      _ = Matrix.symplecticSign R i j * (a * b) := by rw [Matrix.symplecticSign_mul_symplecticSign]
  have hBAB : B * A * B = 0 := by
    simp [hBA, B, Matrix.mul_sub, Matrix.single_mul_single_of_ne _ _ _ _ hσik,
      Matrix.single_mul_single_of_ne _ _ _ _ hσiσj]
  have hABA : A * B * A = 0 := by
    simp [hAB, A, Matrix.mul_sub, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ hσkj.symm]
  have hABAB : A * B * A * B = 0 := by rw [hABA, Matrix.zero_mul]
  apply Units.ext
  rw [coe_commutator_one_add_of_sq_zero hX hXinv hY hYinv hA2 hB2,
    hABAB, hABA, hBAB, hAB, hBA, add_zero, sub_zero, add_zero,
    coe_symplecticElemUnit, Matrix.symplecticElemMatrix_def,
    ite_eq_right_iff.mpr (fun h ↦ (hσ h).elim)]
  abel

/-- **Steinberg short-long commutator identity:** for `i ≠ k` and `k ≠ σ i`,
`⁅E_{i, k}(a), E_{k, σ i}(b)⁆ = E_{i, σ i}(2 a b)`. -/
theorem commutator_symplecticElemUnit_short_long {i k : Fin (2 * m)}
    (hik : i ≠ k) (hkσ : k ≠ Matrix.symplecticPairFlip i) (a b : R) :
    ⁅symplecticElemUnit hik a, symplecticElemUnit hkσ b⁆ =
      symplecticElemUnit (Matrix.symplecticPairFlip_ne i).symm (2 * a * b) := by
  have hiσk : i ≠ Matrix.symplecticPairFlip k :=
    fun h ↦ hkσ ((Matrix.symplecticPairFlip_eq_iff k i).mp h.symm)
  have hσki : Matrix.symplecticPairFlip k ≠ i := hiσk.symm
  have hσik : Matrix.symplecticPairFlip i ≠ k := hkσ.symm
  have hσii : Matrix.symplecticPairFlip i ≠ i := Matrix.symplecticPairFlip_ne i
  have hkσi' : k ≠ Matrix.symplecticPairFlip (Matrix.symplecticPairFlip i) := by
    rw [Matrix.symplecticPairFlip_symplecticPairFlip]; exact hik.symm
  obtain ⟨hX, hXinv, hA2⟩ := symplecticElemUnit_short_parts hik hiσk a
  obtain ⟨hY, hYinv, hB2⟩ := symplecticElemUnit_short_parts hkσ hkσi' b
  have hB : Matrix.single k (Matrix.symplecticPairFlip i) b -
      Matrix.single (Matrix.symplecticPairFlip (Matrix.symplecticPairFlip i))
          (Matrix.symplecticPairFlip k)
        (Matrix.symplecticSign R k (Matrix.symplecticPairFlip i) * b) =
      Matrix.single k (Matrix.symplecticPairFlip i) b +
        Matrix.single i (Matrix.symplecticPairFlip k) (Matrix.symplecticSign R i k * b) := by
    rw [Matrix.symplecticPairFlip_symplecticPairFlip, Matrix.symplecticSign_flip_right,
      Matrix.symplecticSign_symm R k i, neg_mul, ← Matrix.single_neg, sub_neg_eq_add]
  rw [hB] at hY hYinv hB2
  set A := Matrix.single i k a -
    Matrix.single (Matrix.symplecticPairFlip k) (Matrix.symplecticPairFlip i)
      (Matrix.symplecticSign R i k * a)
  set B := Matrix.single k (Matrix.symplecticPairFlip i) b +
    Matrix.single i (Matrix.symplecticPairFlip k) (Matrix.symplecticSign R i k * b)
  have hAB : A * B = Matrix.single i (Matrix.symplecticPairFlip i) (a * b) := by
    simp [A, B, Matrix.sub_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hik.symm,
      Matrix.single_mul_single_of_ne _ _ _ _ hσik,
      Matrix.single_mul_single_of_ne _ _ _ _ hσii]
  have hBA : B * A = -(Matrix.single i (Matrix.symplecticPairFlip i) (a * b)) := by
    simp only [A, B, Matrix.add_mul, Matrix.mul_sub,
      Matrix.single_mul_single_of_ne _ _ _ _ hσii,
      Matrix.single_mul_single_of_ne _ _ _ _ (Matrix.symplecticPairFlip_injective.ne hik),
      Matrix.single_mul_single_of_ne _ _ _ _ hσki,
      Matrix.single_mul_single_same, zero_sub, zero_add]
    congr 2
    calc (Matrix.symplecticSign R i k * b) * (Matrix.symplecticSign R i k * a)
        = (Matrix.symplecticSign R i k * Matrix.symplecticSign R i k) * (a * b) := by ring
      _ = a * b := by rw [Matrix.symplecticSign_sq, one_mul]
  have hBAB : B * A * B = 0 := by
    simp [hBA, B, Matrix.mul_add, Matrix.single_mul_single_of_ne _ _ _ _ hσik,
      Matrix.single_mul_single_of_ne _ _ _ _ hσii]
  have hABA : A * B * A = 0 := by
    simp [hAB, A, Matrix.mul_sub, Matrix.single_mul_single_of_ne _ _ _ _ hσii,
      Matrix.single_mul_single_of_ne _ _ _ _ (Matrix.symplecticPairFlip_injective.ne hik)]
  have hABAB : A * B * A * B = 0 := by rw [hABA, Matrix.zero_mul]
  apply Units.ext
  rw [coe_commutator_one_add_of_sq_zero hX hXinv hY hYinv hA2 hB2,
    hABAB, hABA, hBAB, hAB, hBA, sub_neg_eq_add, add_zero, sub_zero, add_zero,
    ← Matrix.single_add, coe_symplecticElemUnit, Matrix.symplecticElemMatrix_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Matrix.symplecticPairFlip_symplecticPairFlip i).symm h)]
  congr 2; ring

end ElemUnit

/-! ## 3. Elementary symplectic subgroup, `TauCeti` bridge, and integral witnesses -/

section ElemSubgroup

variable (m : ℕ) (R : Type*) [CommRing R]

/-- The **elementary symplectic subgroup** of `GL (Fin (2 * m)) R`, generated by all
`Matrix.GeneralLinearGroup.symplecticElemUnit hij a`. -/
def symplecticElemSubgroup : Subgroup (GL (Fin (2 * m)) R) :=
  Subgroup.closure
    {g | ∃ (i j : Fin (2 * m)) (hij : i ≠ j) (a : R), symplecticElemUnit hij a = g}

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.symplecticElemSubgroup`. -/
theorem symplecticElemSubgroup_def :
    symplecticElemSubgroup m R =
      Subgroup.closure
        {g | ∃ (i j : Fin (2 * m)) (hij : i ≠ j) (a : R), symplecticElemUnit hij a = g} := by
  rfl

variable {m R}

/-- Every elementary symplectic unit lies in `symplecticElemSubgroup`. -/
@[simp]
theorem symplecticElemUnit_mem_symplecticElemSubgroup {i j : Fin (2 * m)} (hij : i ≠ j) (a : R) :
    symplecticElemUnit hij a ∈ symplecticElemSubgroup m R :=
  Subgroup.subset_closure ⟨i, j, hij, a, rfl⟩

/-- `symplecticElemSubgroup m R ≤ H` iff `H` contains every elementary symplectic unit. -/
theorem symplecticElemSubgroup_le_iff {H : Subgroup (GL (Fin (2 * m)) R)} :
    symplecticElemSubgroup m R ≤ H ↔
      ∀ (i j : Fin (2 * m)) (hij : i ≠ j) (a : R), symplecticElemUnit hij a ∈ H := by
  rw [symplecticElemSubgroup_def, Subgroup.closure_le]
  exact ⟨fun h i j hij a ↦ h ⟨i, j, hij, a, rfl⟩,
    by rintro h _ ⟨i, j, hij, a, rfl⟩; exact h i j hij a⟩

end ElemSubgroup

/-- Every element of `symplecticElemSubgroup m R` preserves `Matrix.symplecticBlockDiag m R`. -/
theorem symplecticElemSubgroup_le_stdSymplecticSubgroup (m : ℕ) (R : Type*) [CommRing R] :
    symplecticElemSubgroup m R ≤ stdSymplecticSubgroup m R :=
  symplecticElemSubgroup_le_iff.mpr fun _ _ hij a ↦
    symplecticElemUnit_mem_stdSymplecticSubgroup hij a

section ElemSubgroupMap

variable {m : ℕ} {R : Type*} [CommRing R]

/-- Change of coefficient ring maps `symplecticElemSubgroup m R` into
`symplecticElemSubgroup m S`. -/
theorem map_symplecticElemSubgroup_le {S : Type*} [CommRing S] (f : R →+* S) :
    (symplecticElemSubgroup m R).map (Matrix.GeneralLinearGroup.map f) ≤
      symplecticElemSubgroup m S := by
  rw [Subgroup.map_le_iff_le_comap, symplecticElemSubgroup_le_iff]
  intro i j hij a; rw [Subgroup.mem_comap, map_symplecticElemUnit]
  exact symplecticElemUnit_mem_symplecticElemSubgroup hij (f a)

/-- A surjective ring homomorphism maps `symplecticElemSubgroup m R` onto
`symplecticElemSubgroup m S`. -/
theorem map_symplecticElemSubgroup_eq_of_surjective {S : Type*} [CommRing S]
    {f : R →+* S} (hf : Function.Surjective f) :
    (symplecticElemSubgroup m R).map (Matrix.GeneralLinearGroup.map f) =
      symplecticElemSubgroup m S := by
  refine le_antisymm (map_symplecticElemSubgroup_le f) ?_
  rw [symplecticElemSubgroup_le_iff]
  intro i j hij b; obtain ⟨a, rfl⟩ := hf b
  exact ⟨symplecticElemUnit hij a, symplecticElemUnit_mem_symplecticElemSubgroup hij a,
    map_symplecticElemUnit f hij a⟩

end ElemSubgroupMap

private theorem symplecticPairFlip_symplecticInterleaveEquiv_swap {m : ℕ} (q : Fin m ⊕ Fin m) :
    Matrix.symplecticPairFlip (Matrix.symplecticInterleaveEquiv m q) =
      Matrix.symplecticInterleaveEquiv m q.swap := by
  ext; rcases q with r | r <;>
    simp [Matrix.symplecticPairFlip_def, Matrix.symplecticInterleaveEquiv_inl,
      Matrix.symplecticInterleaveEquiv_inr]

section ElemSubgroupBridge

variable {m : ℕ} {R : Type*} [CommRing R]

private theorem submatrix_symplecticElemUnit {p q : Fin m ⊕ Fin m}
    (hij : Matrix.symplecticInterleaveEquiv m p ≠ Matrix.symplecticInterleaveEquiv m q)
    (a : R) :
    (((stdSymplecticEquivGLSymplecticFin m R
        ⟨symplecticElemUnit hij a, symplecticElemUnit_mem_stdSymplecticSubgroup hij a⟩ :
          TauCeti.GLSymplecticFin m R) : GL (Fin (m + m)) R) :
        Matrix (Fin (m + m)) (Fin (m + m)) R) =
      if p = q.swap then 1 + Matrix.single (finSumFinEquiv p) (finSumFinEquiv q) a
      else 1 + Matrix.single (finSumFinEquiv p) (finSumFinEquiv q) a -
        Matrix.single (finSumFinEquiv q.swap) (finSumFinEquiv p.swap)
          (Matrix.symplecticSign R (Matrix.symplecticInterleaveEquiv m p)
            (Matrix.symplecticInterleaveEquiv m q) * a) := by
  have h1 : (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) R).submatrix
      ((Matrix.symplecticInterleaveEquiv m).symm.trans finSumFinEquiv).symm
      ((Matrix.symplecticInterleaveEquiv m).symm.trans finSumFinEquiv).symm = 1 := by
    ext x y; simp [Matrix.submatrix_apply, Matrix.one_apply]
  have hs : ∀ u v : Fin m ⊕ Fin m, ∀ c : R,
      (Matrix.single (Matrix.symplecticInterleaveEquiv m u)
          (Matrix.symplecticInterleaveEquiv m v) c).submatrix
        ((Matrix.symplecticInterleaveEquiv m).symm.trans finSumFinEquiv).symm
        ((Matrix.symplecticInterleaveEquiv m).symm.trans finSumFinEquiv).symm =
      Matrix.single (finSumFinEquiv u) (finSumFinEquiv v) c := fun u v c ↦ by
    ext x y; simp [Matrix.submatrix_apply, Matrix.single_apply, Equiv.eq_symm_apply]
  rw [coe_stdSymplecticEquivGLSymplecticFin, Equiv.coe_reindexGL]
  dsimp only
  rw [coe_symplecticElemUnit, Matrix.symplecticElemMatrix_def,
    symplecticPairFlip_symplecticInterleaveEquiv_swap,
    symplecticPairFlip_symplecticInterleaveEquiv_swap]
  simp only [(Matrix.symplecticInterleaveEquiv m).injective.eq_iff]
  split_ifs
  · rw [Matrix.submatrix_add]; simp only [Pi.add_apply, h1, hs]
  · rw [Matrix.submatrix_sub, Matrix.submatrix_add]
    simp only [Pi.sub_apply, Pi.add_apply, h1, hs]

private theorem symplecticSign_symplecticInterleaveEquiv (p q : Fin m ⊕ Fin m) :
    Matrix.symplecticSign R (Matrix.symplecticInterleaveEquiv m p)
        (Matrix.symplecticInterleaveEquiv m q) =
      match p, q with
      | .inl _, .inl _ => 1
      | .inr _, .inr _ => 1
      | .inl _, .inr _ => -1
      | .inr _, .inl _ => -1 := by
  rcases p with r | r <;> rcases q with s | s <;>
    simp only [Matrix.symplecticSign_def, Matrix.symplecticInterleaveEquiv_inl,
      Matrix.symplecticInterleaveEquiv_inr]
  · rw [show 2 * (r : ℕ) + 1 + (2 * (s : ℕ) + 1) = 2 * ((r : ℕ) + (s : ℕ) + 1) by omega, pow_mul]
    norm_num
  · rw [show 2 * (r : ℕ) + 1 + 2 * (s : ℕ) = 2 * ((r : ℕ) + (s : ℕ)) + 1 by omega,
      pow_add, pow_mul, pow_one]; norm_num
  · rw [show 2 * (r : ℕ) + (2 * (s : ℕ) + 1) = 2 * ((r : ℕ) + (s : ℕ)) + 1 by omega,
      pow_add, pow_mul, pow_one]; norm_num
  · rw [show 2 * (r : ℕ) + 2 * (s : ℕ) = 2 * ((r : ℕ) + (s : ℕ)) by omega, pow_mul]; norm_num

private theorem bridge_positiveLong (r : Fin m)
    (hij : Matrix.symplecticInterleaveEquiv m (Sum.inl r) ≠
      Matrix.symplecticInterleaveEquiv m (Sum.inr r))
    (a : R) :
    stdSymplecticEquivGLSymplecticFin m R
        ⟨symplecticElemUnit hij a, symplecticElemUnit_mem_stdSymplecticSubgroup hij a⟩ =
      TauCeti.GLSymplecticFin.positiveLongRootTransvectionUnit r a := by
  apply Subtype.ext; apply Units.ext
  rw [submatrix_symplecticElemUnit hij a,
    TauCeti.GLSymplecticFin.coe_positiveLongRootTransvectionUnit,
    TauCeti.coe_transvectionUnit_eq_one_add_single]
  simp

private theorem bridge_negativeLong (r : Fin m)
    (hij : Matrix.symplecticInterleaveEquiv m (Sum.inr r) ≠
      Matrix.symplecticInterleaveEquiv m (Sum.inl r))
    (a : R) :
    stdSymplecticEquivGLSymplecticFin m R
        ⟨symplecticElemUnit hij a, symplecticElemUnit_mem_stdSymplecticSubgroup hij a⟩ =
      TauCeti.GLSymplecticFin.negativeLongRootTransvectionUnit r a := by
  apply Subtype.ext; apply Units.ext
  rw [submatrix_symplecticElemUnit hij a,
    TauCeti.GLSymplecticFin.coe_negativeLongRootTransvectionUnit,
    TauCeti.coe_transvectionUnit_eq_one_add_single]
  simp

private theorem bridge_difference {r s : Fin m} (hrs : r ≠ s)
    (hij : Matrix.symplecticInterleaveEquiv m (Sum.inl r) ≠
      Matrix.symplecticInterleaveEquiv m (Sum.inl s))
    (a : R) :
    stdSymplecticEquivGLSymplecticFin m R
        ⟨symplecticElemUnit hij a, symplecticElemUnit_mem_stdSymplecticSubgroup hij a⟩ =
      TauCeti.GLSymplecticFin.differenceShortRootUnit hrs a := by
  apply Subtype.ext; apply Units.ext
  rw [submatrix_symplecticElemUnit hij a,
    TauCeti.GLSymplecticFin.coe_differenceShortRootUnit_eq_one_add_single_sub_single,
    symplecticSign_symplecticInterleaveEquiv]
  simp

private theorem bridge_positiveSum {r s : Fin m} (hrs : r ≠ s)
    (hij : Matrix.symplecticInterleaveEquiv m (Sum.inl r) ≠
      Matrix.symplecticInterleaveEquiv m (Sum.inr s))
    (a : R) :
    stdSymplecticEquivGLSymplecticFin m R
        ⟨symplecticElemUnit hij a, symplecticElemUnit_mem_stdSymplecticSubgroup hij a⟩ =
      TauCeti.GLSymplecticFin.positiveSumShortRootUnit hrs a := by
  apply Subtype.ext; apply Units.ext
  have hzero :
      Matrix.single (finSumFinEquiv (Sum.inl r : Fin m ⊕ Fin m))
          (finSumFinEquiv (Sum.inr s : Fin m ⊕ Fin m)) a *
        Matrix.single (finSumFinEquiv (Sum.inl s : Fin m ⊕ Fin m))
          (finSumFinEquiv (Sum.inr r : Fin m ⊕ Fin m)) a = 0 := by
    apply Matrix.single_mul_single_of_ne; exact finSumFinEquiv.injective.ne Sum.inr_ne_inl
  rw [submatrix_symplecticElemUnit hij a,
    TauCeti.GLSymplecticFin.coe_positiveSumShortRootUnit, Units.val_mul,
    TauCeti.coe_transvectionUnit_eq_one_add_single,
    TauCeti.coe_transvectionUnit_eq_one_add_single, symplecticSign_symplecticInterleaveEquiv]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hzero, add_zero,
    Sum.swap_inr, Sum.swap_inl, Sum.inl.injEq, hrs, ↓reduceIte, neg_one_mul, ← Matrix.single_neg,
    sub_neg_eq_add]

private theorem bridge_negativeSum {r s : Fin m} (hrs : r ≠ s)
    (hij : Matrix.symplecticInterleaveEquiv m (Sum.inr r) ≠
      Matrix.symplecticInterleaveEquiv m (Sum.inl s))
    (a : R) :
    stdSymplecticEquivGLSymplecticFin m R
        ⟨symplecticElemUnit hij a, symplecticElemUnit_mem_stdSymplecticSubgroup hij a⟩ =
      TauCeti.GLSymplecticFin.negativeSumShortRootUnit hrs a := by
  apply Subtype.ext; apply Units.ext
  have hzero :
      Matrix.single (finSumFinEquiv (Sum.inr r : Fin m ⊕ Fin m))
          (finSumFinEquiv (Sum.inl s : Fin m ⊕ Fin m)) a *
        Matrix.single (finSumFinEquiv (Sum.inr s : Fin m ⊕ Fin m))
          (finSumFinEquiv (Sum.inl r : Fin m ⊕ Fin m)) a = 0 := by
    apply Matrix.single_mul_single_of_ne; exact finSumFinEquiv.injective.ne Sum.inl_ne_inr
  rw [submatrix_symplecticElemUnit hij a,
    TauCeti.GLSymplecticFin.coe_negativeSumShortRootUnit, Units.val_mul,
    TauCeti.coe_transvectionUnit_eq_one_add_single,
    TauCeti.coe_transvectionUnit_eq_one_add_single, symplecticSign_symplecticInterleaveEquiv]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hzero, add_zero,
    Sum.swap_inl, Sum.swap_inr, Sum.inr.injEq, hrs, ↓reduceIte, neg_one_mul, ← Matrix.single_neg,
    sub_neg_eq_add]

private theorem symplecticElemUnit_mem_bridge_comap {i j : Fin (2 * m)} (hij : i ≠ j) (a : R) :
    stdSymplecticEquivGLSymplecticFin m R
        ⟨symplecticElemUnit hij a, symplecticElemUnit_mem_stdSymplecticSubgroup hij a⟩ ∈
      TauCeti.GLSymplecticFin.symplecticElementarySubgroup m R := by
  obtain ⟨pi, rfl⟩ := (Matrix.symplecticInterleaveEquiv m).surjective i
  obtain ⟨pj, rfl⟩ := (Matrix.symplecticInterleaveEquiv m).surjective j
  rcases pi with r | r <;> rcases pj with s | s
  · have hrs : r ≠ s := fun h ↦ hij (by subst h; rfl)
    rw [bridge_difference hrs hij a]
    exact TauCeti.GLSymplecticFin.differenceShortRootUnit_mem_symplecticElementarySubgroup hrs a
  · by_cases hrs : r = s
    · subst hrs; rw [bridge_positiveLong r hij a]
      exact
        TauCeti.GLSymplecticFin.positiveLongRootTransvectionUnit_mem_symplecticElementarySubgroup
          r a
    · rw [bridge_positiveSum hrs hij a]
      exact TauCeti.GLSymplecticFin.positiveSumShortRootUnit_mem_symplecticElementarySubgroup hrs a
  · by_cases hrs : r = s
    · subst hrs; rw [bridge_negativeLong r hij a]
      exact
        TauCeti.GLSymplecticFin.negativeLongRootTransvectionUnit_mem_symplecticElementarySubgroup
          r a
    · rw [bridge_negativeSum hrs hij a]
      exact TauCeti.GLSymplecticFin.negativeSumShortRootUnit_mem_symplecticElementarySubgroup hrs a
  · have hrs : s ≠ r := fun h ↦ hij (by subst h; rfl)
    have hflip : symplecticElemUnit hij a =
        symplecticElemUnit
          ((Matrix.symplecticInterleaveEquiv m).injective.ne (Sum.inl_injective.ne hrs))
          (-Matrix.symplecticSign R (Matrix.symplecticInterleaveEquiv m (Sum.inr r))
            (Matrix.symplecticInterleaveEquiv m (Sum.inr s)) * a) := by
      convert symplecticElemUnit_symm_flip hij a using 2
      · exact (symplecticPairFlip_symplecticInterleaveEquiv_swap (Sum.inr s)).symm
      · exact (symplecticPairFlip_symplecticInterleaveEquiv_swap (Sum.inr r)).symm
    have hsub : (⟨symplecticElemUnit hij a,
        symplecticElemUnit_mem_stdSymplecticSubgroup hij a⟩ : stdSymplecticSubgroup m R) =
        ⟨symplecticElemUnit _ _, symplecticElemUnit_mem_stdSymplecticSubgroup _ _⟩ :=
      Subtype.ext hflip
    rw [hsub, bridge_difference hrs _ _]
    exact TauCeti.GLSymplecticFin.differenceShortRootUnit_mem_symplecticElementarySubgroup hrs _

end ElemSubgroupBridge

/-- **Symplectic elementary subgroup bridge:** the standard block-diagonal elementary subgroup
`symplecticElemSubgroup m R` (viewed inside `stdSymplecticSubgroup m R`) maps under
`stdSymplecticEquivGLSymplecticFin m R` onto
`TauCeti.GLSymplecticFin.symplecticElementarySubgroup m R`. -/
theorem map_symplecticElemSubgroup_stdSymplecticEquivGLSymplecticFin
    (m : ℕ) (R : Type*) [CommRing R] :
    ((symplecticElemSubgroup m R).subgroupOf (stdSymplecticSubgroup m R)).map
        (stdSymplecticEquivGLSymplecticFin m R).toMonoidHom =
      TauCeti.GLSymplecticFin.symplecticElementarySubgroup m R := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap]
    have hle : symplecticElemSubgroup m R ≤
        ((TauCeti.GLSymplecticFin.symplecticElementarySubgroup m R).comap
          (stdSymplecticEquivGLSymplecticFin m R).toMonoidHom).map
            (stdSymplecticSubgroup m R).subtype := by
      rw [symplecticElemSubgroup_le_iff]
      intro i j hij a
      exact ⟨⟨symplecticElemUnit hij a, symplecticElemUnit_mem_stdSymplecticSubgroup hij a⟩,
        symplecticElemUnit_mem_bridge_comap hij a, rfl⟩
    intro x hx; obtain ⟨y, hy, hyx⟩ := hle hx; exact Subtype.ext hyx ▸ hy
  · rw [TauCeti.GLSymplecticFin.symplecticElementarySubgroup_le_iff]
    intro root c; rw [Subgroup.mem_map]
    cases root with
    | positiveLong r =>
      refine ⟨⟨symplecticElemUnit
          ((Matrix.symplecticInterleaveEquiv m).injective.ne (Sum.inl_ne_inr (a := r) (b := r)))
          c.toAdd,
        symplecticElemUnit_mem_stdSymplecticSubgroup _ _⟩,
        symplecticElemUnit_mem_symplecticElemSubgroup _ _, ?_⟩
      rw [MulEquiv.coe_toMonoidHom, TauCeti.GLSymplecticFin.RootSubgroupIndex.hom_positiveLong,
        TauCeti.GLSymplecticFin.positiveLongRootTransvectionHom_apply]
      exact bridge_positiveLong r _ c.toAdd
    | negativeLong r =>
      refine ⟨⟨symplecticElemUnit
          ((Matrix.symplecticInterleaveEquiv m).injective.ne (Sum.inr_ne_inl (a := r) (b := r)))
          c.toAdd,
        symplecticElemUnit_mem_stdSymplecticSubgroup _ _⟩,
        symplecticElemUnit_mem_symplecticElemSubgroup _ _, ?_⟩
      rw [MulEquiv.coe_toMonoidHom, TauCeti.GLSymplecticFin.RootSubgroupIndex.hom_negativeLong,
        TauCeti.GLSymplecticFin.negativeLongRootTransvectionHom_apply]
      exact bridge_negativeLong r _ c.toAdd
    | difference r s hrs =>
      refine ⟨⟨symplecticElemUnit
          ((Matrix.symplecticInterleaveEquiv m).injective.ne (Sum.inl_injective.ne hrs)) c.toAdd,
        symplecticElemUnit_mem_stdSymplecticSubgroup _ _⟩,
        symplecticElemUnit_mem_symplecticElemSubgroup _ _, ?_⟩
      rw [MulEquiv.coe_toMonoidHom, TauCeti.GLSymplecticFin.RootSubgroupIndex.hom_difference,
        TauCeti.GLSymplecticFin.differenceShortRootHom_apply]
      exact bridge_difference hrs _ c.toAdd
    | positiveSum r s hrs =>
      refine ⟨⟨symplecticElemUnit
          ((Matrix.symplecticInterleaveEquiv m).injective.ne (Sum.inl_ne_inr (a := r) (b := s)))
          c.toAdd,
        symplecticElemUnit_mem_stdSymplecticSubgroup _ _⟩,
        symplecticElemUnit_mem_symplecticElemSubgroup _ _, ?_⟩
      rw [MulEquiv.coe_toMonoidHom, TauCeti.GLSymplecticFin.RootSubgroupIndex.hom_positiveSum,
        TauCeti.GLSymplecticFin.positiveSumShortRootHom_apply]
      exact bridge_positiveSum hrs.ne _ c.toAdd
    | negativeSum r s hrs =>
      refine ⟨⟨symplecticElemUnit
          ((Matrix.symplecticInterleaveEquiv m).injective.ne
            (Sum.inr_ne_inl : (Sum.inr r : Fin m ⊕ Fin m) ≠ Sum.inl s))
          c.toAdd,
        symplecticElemUnit_mem_stdSymplecticSubgroup _ _⟩,
        symplecticElemUnit_mem_symplecticElemSubgroup _ _, ?_⟩
      rw [MulEquiv.coe_toMonoidHom, TauCeti.GLSymplecticFin.RootSubgroupIndex.hom_negativeSum,
        TauCeti.GLSymplecticFin.negativeSumShortRootHom_apply]
      exact bridge_negativeSum hrs.ne _ c.toAdd

/-- Over a commutative local ring `R`, `symplecticElemSubgroup m R` equals the full standard
symplectic subgroup `stdSymplecticSubgroup m R`. -/
theorem symplecticElemSubgroup_eq_stdSymplecticSubgroup_of_isLocalRing
    (m : ℕ) (R : Type*) [CommRing R] [IsLocalRing R] :
    symplecticElemSubgroup m R = stdSymplecticSubgroup m R := by
  refine le_antisymm (symplecticElemSubgroup_le_stdSymplecticSubgroup m R) fun g hg ↦ ?_
  have htop : ((symplecticElemSubgroup m R).subgroupOf (stdSymplecticSubgroup m R)).map
      (stdSymplecticEquivGLSymplecticFin m R).toMonoidHom = ⊤ := by
    rw [map_symplecticElemSubgroup_stdSymplecticEquivGLSymplecticFin,
      TauCeti.GLSymplecticFin.symplecticElementarySubgroup_eq_top_of_isLocalRing]
  have hmem : stdSymplecticEquivGLSymplecticFin m R ⟨g, hg⟩ ∈
      ((symplecticElemSubgroup m R).subgroupOf (stdSymplecticSubgroup m R)).map
        (stdSymplecticEquivGLSymplecticFin m R).toMonoidHom :=
    htop.symm ▸ Subgroup.mem_top _
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hmem
  have hy' : y.val = g :=
      congrArg Subtype.val ((stdSymplecticEquivGLSymplecticFin m R).injective hyx)
  exact hy' ▸ hy

/-! ### Integral and nontriviality witnesses -/

/-- Positive integral witness: `symplecticElemSubgroup 2 ℤ` contains a nontrivial element. -/
theorem exists_mem_symplecticElemSubgroup_int_ne_one :
    ∃ g ∈ symplecticElemSubgroup 2 ℤ, g ≠ 1 := by
  refine ⟨symplecticElemUnit (by decide : (0 : Fin (2 * 2)) ≠ 2) 1,
    symplecticElemUnit_mem_symplecticElemSubgroup _ _, fun h ↦ ?_⟩
  have h02 := congrArg (fun x : GL (Fin (2 * 2)) ℤ ↦ (x : Matrix (Fin 4) (Fin 4) ℤ) 0 2) h
  simp only [coe_symplecticElemUnit, Matrix.symplecticElemMatrix_apply,
    Matrix.symplecticPairFlip_def, Fin.val_zero, Units.val_one, Matrix.one_apply] at h02
  norm_num at h02

/-- For every `m > 0` and nontrivial commutative ring `R`, `symplecticElemSubgroup m R ≠ ⊥`. -/
theorem symplecticElemSubgroup_ne_bot_of_pos {m : ℕ} (hm : 0 < m)
    {R : Type*} [CommRing R] [Nontrivial R] :
    symplecticElemSubgroup m R ≠ ⊥ := by
  intro hbot
  let i0 : Fin (2 * m) := ⟨0, by omega⟩
  let i1 : Fin (2 * m) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hflip : i0 = Matrix.symplecticPairFlip i1 := by
    ext; rw [Matrix.symplecticPairFlip_def]; dsimp [i0, i1]
  have hg : symplecticElemUnit h01 (1 : R) = 1 := by
    rw [← Subgroup.mem_bot, ← hbot]; exact symplecticElemUnit_mem_symplecticElemSubgroup h01 1
  have h01_entry := congrArg (fun x : GL (Fin (2 * m)) R ↦
    (x : Matrix (Fin (2 * m)) (Fin (2 * m)) R) i0 i1) hg
  simp only [coe_symplecticElemUnit, Matrix.symplecticElemMatrix_apply, hflip,
    Units.val_one, Matrix.one_apply] at h01_entry
  simp at h01_entry

/-- Negative integral witness: `!![1, 0; 0, -1] ∉ symplecticElemSubgroup 1 ℤ`. -/
theorem exists_not_mem_symplecticElemSubgroup_int :
    ∃ g : GL (Fin (2 * 1)) ℤ, g ∉ symplecticElemSubgroup 1 ℤ := by
  obtain ⟨g, _, hg⟩ := exists_not_mem_stdSymplecticSubgroup_int
  exact ⟨g, fun h ↦ hg (symplecticElemSubgroup_le_stdSymplecticSubgroup 1 ℤ h)⟩

end Matrix.GeneralLinearGroup
