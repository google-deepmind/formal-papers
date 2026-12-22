module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Equivalence

import Mathlib.Algebra.Field.ZMod

/-!
# Cyclic Codes, Generator Polynomials, Reciprocal Duality, and Recursive Codes

Algebraic theory of cyclic linear codes on `Fin n` built on `TauCeti.LinearCode`,
`Submodule.euclideanDual`, and `TauCeti.permutationAut`:

1. Cyclic shift permutation `TauCeti.cyclicShiftPerm`, equivalence `TauCeti.cyclicShiftEquiv`,
   endomorphism `TauCeti.cyclicShift`, predicate `TauCeti.IsCyclicCode`, automorphism-group
   characterization, elementary examples, and invariance under `Submodule.euclideanDual`.
2. Polynomial–codeword correspondence `TauCeti.polyToCodeword` and `TauCeti.codewordToPoly`,
   degree bounds, inverse identities, injectivity, and the shift formula
   `TauCeti.codewordToPoly_cyclicShift`.
3. Generator-polynomial codes `TauCeti.cyclicCodeOfGenPoly`, algebraic identities, cyclicity, and
   exact dimension `n - g.natDegree` over a field.
4. Reciprocal polynomial evaluation (`TauCeti.aeval_reverse_eq_pow_mul`,
   `TauCeti.eval_reverse_eq_pow_mul`) and Euclidean duality
   (`TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq`).
5. Recursive polynomials (`TauCeti.IsRecursivePoly`) and recursive codes (`TauCeti.recursiveCode`),
   cyclicity, generator-polynomial identification, dimension, and reciprocal duality.
6. Concrete `[Nontrivial]` positive and negative witnesses on `ZMod 2`.

## Main declarations

* `TauCeti.cyclicShiftPerm`, `TauCeti.cyclicShiftEquiv`, `TauCeti.cyclicShift`,
  `TauCeti.IsCyclicCode`, `TauCeti.isCyclicCode_iff_map_le`, `TauCeti.isCyclicCode_iff_map_eq`,
  `TauCeti.isCyclicCode_iff_mem_permutationAut`, `TauCeti.IsCyclicCode.euclideanDual`.
* `TauCeti.polyToCodeword`, `TauCeti.codewordToPoly`, `TauCeti.codewordToPoly_cyclicShift`.
* `TauCeti.cyclicCodeOfGenPoly`, `TauCeti.isCyclicCode_cyclicCodeOfGenPoly`,
  `TauCeti.finrank_cyclicCodeOfGenPoly`.
* `TauCeti.aeval_reverse_eq_pow_mul`, `TauCeti.eval_reverse_eq_pow_mul`,
  `TauCeti.reverse_dvd_X_pow_sub_one`, `TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq`,
  `TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_dvd`.
* `TauCeti.IsRecursivePoly`, `TauCeti.recursiveCode`, `TauCeti.isCyclicCode_recursiveCode`,
  `TauCeti.recursiveCode_eq_cyclicCodeOfGenPoly_of_mul_eq`,
  `TauCeti.recursiveCode_eq_cyclicCodeOfGenPoly_div`, `TauCeti.finrank_recursiveCode`,
  `TauCeti.recursiveCode_reverse_eq_euclideanDual`.
* `TauCeti.isCyclicCode_singleParityCheckCode_zmod_two_fin_three`,
  `TauCeti.not_isCyclicCode_span_single_zmod_two_fin_three`,
  `TauCeti.exists_ne_zero_isRecursivePoly_zmod_two_three`,
  `TauCeti.exists_not_isRecursivePoly_zmod_two_three`.
-/

@[expose] public section

open Finset Polynomial

namespace TauCeti

/-! ### Cyclic coordinate shift and `IsCyclicCode` -/

section CyclicShiftPerm

/-- The cyclic shift permutation on `Fin n` sending `i ↦ i + 1 (mod n)` (identity on `Fin 0`). -/
def cyclicShiftPerm : (n : ℕ) → Equiv.Perm (Fin n)
  | 0 => Equiv.refl (Fin 0)
  | m + 1 =>
    { toFun := fun i ↦ ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      invFun := fun i ↦ ⟨(i.val + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
      left_inv := fun i ↦ Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod, Nat.add_assoc, show 1 + m = m + 1 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.isLt])
      right_inv := fun i ↦ Fin.ext (by
        dsimp only
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]) }

/-- Value formula for `cyclicShiftPerm n` when `n ≠ 0`. -/
theorem cyclicShiftPerm_apply_val {n : ℕ} [NeZero n] (i : Fin n) :
    (cyclicShiftPerm n i : ℕ) = ((i : ℕ) + 1) % n := by
  cases n with | zero => exact absurd rfl (NeZero.ne 0) | succ m => rfl

/-- Value formula for `(cyclicShiftPerm n).symm` when `n ≠ 0`. -/
theorem cyclicShiftPerm_symm_apply_val {n : ℕ} [NeZero n] (i : Fin n) :
    ((cyclicShiftPerm n).symm i : ℕ) = ((i : ℕ) + (n - 1)) % n := by
  cases n with | zero => exact absurd rfl (NeZero.ne 0) | succ m => rfl

/-- The inverse cyclic shift on `Fin (m + 1)` sends `0` to `Fin.last m`. -/
@[simp]
theorem cyclicShiftPerm_symm_zero {m : ℕ} :
    (cyclicShiftPerm (m + 1)).symm 0 = Fin.last m :=
  Fin.ext (by
    rw [cyclicShiftPerm_symm_apply_val, Fin.val_zero, zero_add, Nat.add_sub_cancel,
      Nat.mod_eq_of_lt (Nat.lt_succ_self m), Fin.val_last])

/-- The inverse cyclic shift on `Fin (m + 1)` sends `i.succ` to `i.castSucc`. -/
@[simp]
theorem cyclicShiftPerm_symm_succ {m : ℕ} (i : Fin m) :
    (cyclicShiftPerm (m + 1)).symm i.succ = i.castSucc :=
  Fin.ext (by
    rw [cyclicShiftPerm_symm_apply_val, Fin.val_succ, Nat.add_sub_cancel,
      show (i : ℕ) + 1 + m = (i : ℕ) + (m + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_lt i.isLt), Fin.val_castSucc])

private lemma cyclicShiftPerm_pow_apply_val {n : ℕ} [NeZero n] (k : ℕ) (i : Fin n) :
    (((cyclicShiftPerm n) ^ k) i : ℕ) = ((i : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

/-- The `n`-th power of `cyclicShiftPerm n` is the identity permutation. -/
@[simp]
theorem cyclicShiftPerm_pow_self (n : ℕ) : (cyclicShiftPerm n) ^ n = 1 := by
  cases n with
  | zero => exact pow_zero _
  | succ m =>
    ext i
    rw [cyclicShiftPerm_pow_apply_val, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt,
      Equiv.Perm.one_apply]

end CyclicShiftPerm

section CyclicShiftExplicit

/-- The right cyclic-shift linear equivalence on `Fin n → R`, induced by `cyclicShiftPerm n`. -/
def cyclicShiftEquiv (R : Type*) [Semiring R] (n : ℕ) : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
  LinearEquiv.funCongrLeft R R (cyclicShiftPerm n).symm

/-- Defining equation for `cyclicShiftEquiv`. -/
theorem cyclicShiftEquiv_def (R : Type*) [Semiring R] (n : ℕ) :
    cyclicShiftEquiv R n = LinearEquiv.funCongrLeft R R (cyclicShiftPerm n).symm := (rfl)

/-- `cyclicShiftEquiv R n` belongs to `permutationGroup R (Fin n)`. -/
theorem cyclicShiftEquiv_mem_permutationGroup (R : Type*) [Semiring R] (n : ℕ) :
    cyclicShiftEquiv R n ∈ permutationGroup R (Fin n) :=
  funCongrLeft_mem_permutationGroup (cyclicShiftPerm n)

/-- Coordinate evaluation of `cyclicShiftEquiv R n`. -/
@[simp, grind =]
theorem cyclicShiftEquiv_apply {R : Type*} [Semiring R] (n : ℕ) (v : Fin n → R) (i : Fin n) :
    cyclicShiftEquiv R n v i = v ((cyclicShiftPerm n).symm i) := (rfl)

/-- Coordinate evaluation of `(cyclicShiftEquiv R n).symm`. -/
@[simp, grind =]
theorem cyclicShiftEquiv_symm_apply {R : Type*} [Semiring R] (n : ℕ) (v : Fin n → R) (i : Fin n) :
    (cyclicShiftEquiv R n).symm v i = v (cyclicShiftPerm n i) := (rfl)

private lemma cyclicShiftEquiv_pow_apply {R : Type*} [Semiring R] (n k : ℕ) (v : Fin n → R)
    (i : Fin n) :
    ((cyclicShiftEquiv R n) ^ k) v i = v (((cyclicShiftPerm n) ^ k).symm i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, cyclicShiftEquiv_apply, ih]
    rfl

/-- The `n`-th power of `cyclicShiftEquiv R n` is the identity equivalence. -/
@[simp]
theorem cyclicShiftEquiv_pow_self (R : Type*) [Semiring R] (n : ℕ) :
    (cyclicShiftEquiv R n) ^ n = 1 := by
  ext v i
  rw [cyclicShiftEquiv_pow_apply, cyclicShiftPerm_pow_self]
  rfl

/-- The right cyclic-shift linear endomorphism sending `(v_0, …, v_{n-1})` to
`(v_{n-1}, v_0, …, v_{n-2})`. -/
def cyclicShift (R : Type*) [Semiring R] (n : ℕ) : (Fin n → R) →ₗ[R] (Fin n → R) :=
  (cyclicShiftEquiv R n).toLinearMap

/-- Defining equation for `cyclicShift`. -/
theorem cyclicShift_def (R : Type*) [Semiring R] (n : ℕ) :
    cyclicShift R n = (cyclicShiftEquiv R n).toLinearMap := (rfl)

end CyclicShiftExplicit

section CyclicShiftSemiring

variable {R : Type*} [Semiring R]

/-- Coordinate evaluation of `cyclicShift R n`. -/
@[simp, grind =]
theorem cyclicShift_apply (n : ℕ) (v : Fin n → R) (i : Fin n) :
    cyclicShift R n v i = v ((cyclicShiftPerm n).symm i) := (rfl)

/-- At coordinate `0`, `cyclicShift R (m + 1) v` equals `v (Fin.last m)`. -/
theorem cyclicShift_apply_zero {m : ℕ} (v : Fin (m + 1) → R) :
    cyclicShift R (m + 1) v 0 = v (Fin.last m) := by simp

/-- At coordinate `i.succ`, `cyclicShift R (m + 1) v` equals `v i.castSucc`. -/
theorem cyclicShift_apply_succ {m : ℕ} (v : Fin (m + 1) → R) (i : Fin m) :
    cyclicShift R (m + 1) v i.succ = v i.castSucc := by simp

private lemma cyclicShift_apply_zero_of_neZero {n : ℕ} [NeZero n] (v : Fin n → R) :
    cyclicShift R n v ⟨0, NeZero.pos n⟩ = v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  rw [cyclicShift_apply]
  congr 1
  refine Fin.ext ?_
  rw [cyclicShiftPerm_symm_apply_val, zero_add,
    Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos n) Nat.one_pos)]

private lemma cyclicShift_apply_of_pos {n : ℕ} [NeZero n] (v : Fin n → R) {i : Fin n}
    (hi : 0 < (i : ℕ)) :
    cyclicShift R n v i = v ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := by
  rw [cyclicShift_apply]
  congr 1
  refine Fin.ext ?_
  rw [cyclicShiftPerm_symm_apply_val]
  have hpos : 0 < n := NeZero.pos n
  rw [show (i : ℕ) + (n - 1) = ((i : ℕ) - 1) + n by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- A linear code `C : LinearCode R (Fin n)` is **cyclic** if it is closed under `cyclicShift R n`.
-/
def IsCyclicCode {n : ℕ} (C : LinearCode R (Fin n)) : Prop :=
  ∀ v ∈ C, cyclicShift R n v ∈ C

/-- Unfolding `IsCyclicCode` to pointwise closure under `cyclicShift R n`. -/
@[simp, grind =]
theorem isCyclicCode_iff {n : ℕ} {C : LinearCode R (Fin n)} :
    IsCyclicCode C ↔ ∀ v ∈ C, cyclicShift R n v ∈ C := Iff.rfl

/-- A linear code is cyclic if and only if `C.map (cyclicShift R n) ≤ C`. -/
theorem isCyclicCode_iff_map_le {n : ℕ} {C : LinearCode R (Fin n)} :
    IsCyclicCode C ↔ C.map (cyclicShift R n) ≤ C := by
  rw [isCyclicCode_iff, Submodule.map_le_iff_le_comap]; rfl

/-- Over any semiring `R`, a linear code is cyclic if and only if `C.map (cyclicShift R n) = C`. -/
theorem isCyclicCode_iff_map_eq {n : ℕ} {C : LinearCode R (Fin n)} :
    IsCyclicCode C ↔ C.map (cyclicShift R n) = C := by
  constructor
  · intro hC
    refine le_antisymm (isCyclicCode_iff_map_le.mp hC) fun v hv ↦ ?_
    have hpow : ∀ k : ℕ, ((cyclicShiftEquiv R n) ^ k) v ∈ C := fun k ↦ by
      induction k with
      | zero => simpa using hv
      | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hC _ ih
    cases n with
    | zero => exact ⟨v, hv, Subsingleton.elim _ _⟩
    | succ m =>
      refine ⟨((cyclicShiftEquiv R (m + 1)) ^ m) v, hpow m, ?_⟩
      change cyclicShiftEquiv R (m + 1) (((cyclicShiftEquiv R (m + 1)) ^ m) v) = v
      rw [← mul_apply_eq_comp, ← pow_succ', cyclicShiftEquiv_pow_self]; rfl
  · exact fun h ↦ isCyclicCode_iff_map_le.mpr h.le

/-- `C` is cyclic if and only if `cyclicShiftEquiv R n ∈ permutationAut C`. -/
theorem isCyclicCode_iff_mem_permutationAut {n : ℕ} {C : LinearCode R (Fin n)} :
    IsCyclicCode C ↔ cyclicShiftEquiv R n ∈ permutationAut C := by
  rw [mem_permutationAut, and_iff_right (cyclicShiftEquiv_mem_permutationGroup R n),
    isCyclicCode_iff_map_eq, cyclicShift_def]

/-- The zero code `⊥` is cyclic. -/
theorem isCyclicCode_bot (n : ℕ) : IsCyclicCode (⊥ : LinearCode R (Fin n)) := by
  intro v hv; rw [Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]

/-- The full word space `⊤` is cyclic. -/
theorem isCyclicCode_top (n : ℕ) : IsCyclicCode (⊤ : LinearCode R (Fin n)) :=
  fun _ _ ↦ Submodule.mem_top

/-- The repetition code `repetitionCode R (Fin n)` is cyclic. -/
theorem isCyclicCode_repetitionCode (n : ℕ) : IsCyclicCode (repetitionCode R (Fin n)) := by
  intro v hv
  obtain ⟨a, rfl⟩ := (mem_repetitionCode R (Fin n)).mp hv
  exact (mem_repetitionCode R (Fin n)).mpr ⟨a, funext fun _ ↦ rfl⟩

/-- The single-parity-check code `singleParityCheckCode R (Fin n)` is cyclic. -/
theorem isCyclicCode_singleParityCheckCode (n : ℕ) :
    IsCyclicCode (singleParityCheckCode R (Fin n)) := by
  intro v hv
  rw [mem_singleParityCheckCode] at hv ⊢
  simpa only [cyclicShift_apply] using (Equiv.sum_comp (cyclicShiftPerm n).symm v).trans hv

end CyclicShiftSemiring

section CyclicShiftCommSemiring

variable {R : Type*} [CommSemiring R]

/-- The cyclic shift preserves the Euclidean dot product on `Fin n → R`. -/
@[simp]
theorem dotProduct_cyclicShift {n : ℕ} (u v : Fin n → R) :
    cyclicShift R n u ⬝ᵥ cyclicShift R n v = u ⬝ᵥ v := by
  simp only [dotProduct, cyclicShift_apply]
  exact Equiv.sum_comp (cyclicShiftPerm n).symm (fun i ↦ u i * v i)

/-- The Euclidean dual of a cyclic code over any commutative semiring is cyclic. -/
theorem IsCyclicCode.euclideanDual {n : ℕ} {C : LinearCode R (Fin n)} (hC : IsCyclicCode C) :
    IsCyclicCode (Submodule.euclideanDual C) := by
  have hmap : C.map (cyclicShift R n) = C := isCyclicCode_iff_map_eq.mp hC
  intro y hy
  rw [Submodule.mem_euclideanDual] at hy ⊢
  intro x hx
  rw [← hmap, Submodule.mem_map] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  rw [dotProduct_cyclicShift]
  exact hy u hu

end CyclicShiftCommSemiring

/-! ### Polynomial-to-codeword identification -/

noncomputable section PolyCodewordBridge

variable {R : Type*} [Semiring R]

/-- The `R`-linear truncation map `R[X] →ₗ[R] (Fin n → R)` extracting the first `n` coefficients. -/
def polyToCodeword (n : ℕ) : R[X] →ₗ[R] (Fin n → R) where
  toFun f i := f.coeff (i : ℕ)
  map_add' f g := funext fun i ↦ coeff_add f g (i : ℕ)
  map_smul' c f := funext fun i ↦ AddMonoidAlgebra.coeff_smul_apply c f (i : ℕ)

/-- Defining equation for `polyToCodeword`. -/
theorem polyToCodeword_def (n : ℕ) :
    polyToCodeword (R := R) n =
      { toFun := fun f i ↦ f.coeff (i : ℕ)
        map_add' := (polyToCodeword n).map_add'
        map_smul' := (polyToCodeword n).map_smul' } := (rfl)

/-- Coordinate evaluation of `polyToCodeword n`. -/
@[simp, grind =]
theorem polyToCodeword_apply (n : ℕ) (f : R[X]) (i : Fin n) :
    polyToCodeword n f i = f.coeff (i : ℕ) := (rfl)

/-- The `R`-linear embedding `(Fin n → R) →ₗ[R] R[X]` sending `v` to
`∑ i : Fin n, monomial i (v i)`. -/
def codewordToPoly {n : ℕ} : (Fin n → R) →ₗ[R] R[X] where
  toFun v := ∑ i : Fin n, Polynomial.monomial (i : ℕ) (v i)
  map_add' _ _ := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, Polynomial.smul_monomial, Finset.smul_sum, RingHom.id_apply]

/-- Defining equation for `codewordToPoly`. -/
theorem codewordToPoly_def (n : ℕ) :
    codewordToPoly (R := R) (n := n) =
      { toFun := fun v ↦ ∑ i : Fin n, Polynomial.monomial (i : ℕ) (v i)
        map_add' := codewordToPoly.map_add'
        map_smul' := codewordToPoly.map_smul' } := (rfl)

private lemma coeff_codewordToPoly_eq_ite {n : ℕ} (v : Fin n → R) (k : ℕ) :
    (codewordToPoly v).coeff k = if h : k < n then v ⟨k, h⟩ else 0 := by
  classical
  change (Polynomial.lcoeff R k) (∑ i : Fin n, Polynomial.monomial (i : ℕ) (v i)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro i _ hi
      have hne : (i : ℕ) ≠ k := fun hval ↦ hi (Fin.ext hval)
      simp [hne]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : (i : ℕ) ≠ k := fun hval ↦ h (hval ▸ i.isLt)
    simp [hne]

/-- For every `i : Fin n`, the `i`-th coefficient of `codewordToPoly v` is `v i`. -/
@[simp, grind =]
theorem coeff_codewordToPoly {n : ℕ} (v : Fin n → R) (i : Fin n) :
    (codewordToPoly v).coeff (i : ℕ) = v i := by
  rw [coeff_codewordToPoly_eq_ite]; simp [i.isLt]

/-- Every coefficient of `codewordToPoly v` at index `k ≥ n` vanishes. -/
theorem coeff_codewordToPoly_of_ge {n : ℕ} (v : Fin n → R) {k : ℕ} (hk : n ≤ k) :
    (codewordToPoly v).coeff k = 0 := by
  rw [coeff_codewordToPoly_eq_ite]; simp [Nat.not_lt.mpr hk]

/-- The polynomial `codewordToPoly v` has `degree` strictly less than `n`. -/
theorem degree_codewordToPoly_lt {n : ℕ} (v : Fin n → R) :
    (codewordToPoly v).degree < (n : WithBot ℕ) :=
  (Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun _ hm ↦ coeff_codewordToPoly_of_ge v hm

/-- When `n ≠ 0`, `codewordToPoly v` has `natDegree` strictly less than `n`. -/
theorem natDegree_codewordToPoly_lt {n : ℕ} [NeZero n] (v : Fin n → R) :
    (codewordToPoly v).natDegree < n := by
  by_cases hv : codewordToPoly v = 0
  · rw [hv, Polynomial.natDegree_zero]; exact NeZero.pos n
  · exact (Polynomial.natDegree_lt_iff_degree_lt hv).mpr (degree_codewordToPoly_lt v)

/-- `polyToCodeword n` is a left inverse to `codewordToPoly`. -/
@[simp, grind =]
theorem polyToCodeword_codewordToPoly {n : ℕ} (v : Fin n → R) :
    polyToCodeword n (codewordToPoly v) = v :=
  funext fun i ↦ coeff_codewordToPoly v i

/-- `codewordToPoly` recovers any polynomial `f` of `degree < n` from `polyToCodeword n f`. -/
theorem codewordToPoly_polyToCodeword_of_degree_lt {n : ℕ} {f : R[X]}
    (hf : f.degree < (n : WithBot ℕ)) :
    codewordToPoly (polyToCodeword n f) = f := by
  ext k
  rw [coeff_codewordToPoly_eq_ite]
  split_ifs with hk
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_degree_lt
      (hf.trans_le (Nat.cast_le.mpr (Nat.not_lt.mp hk)))).symm

/-- `codewordToPoly` recovers any polynomial `f` of `natDegree < n` from `polyToCodeword n f`. -/
theorem codewordToPoly_polyToCodeword_of_natDegree_lt {n : ℕ} {f : R[X]} (hf : f.natDegree < n) :
    codewordToPoly (polyToCodeword n f) = f := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · exact codewordToPoly_polyToCodeword_of_degree_lt
      ((Polynomial.natDegree_lt_iff_degree_lt hf0).mp hf)

/-- `codewordToPoly` is injective. -/
theorem codewordToPoly_injective {n : ℕ} :
    Function.Injective (codewordToPoly (R := R) (n := n)) :=
  Function.LeftInverse.injective polyToCodeword_codewordToPoly

/-- Evaluating `codewordToPoly v` at `x : R` equals `∑ i : Fin n, v i * x ^ (i : ℕ)`. -/
theorem eval_codewordToPoly {n : ℕ} (v : Fin n → R) (x : R) :
    (codewordToPoly v).eval x = ∑ i : Fin n, v i * x ^ (i : ℕ) := by
  classical
  change (∑ i : Fin n, Polynomial.monomial (i : ℕ) (v i)).eval x = _
  refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Polynomial.eval_add, Polynomial.eval_monomial, ih, Finset.sum_insert ha]

end PolyCodewordBridge

/-- Over a commutative ring `R` and `n ≠ 0`, right cyclic shifting multiplies `codewordToPoly v`
by `X` modulo `X ^ n - 1`. -/
theorem codewordToPoly_cyclicShift {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (v : Fin n → R) :
    codewordToPoly (cyclicShift R n v) =
      X * codewordToPoly v -
        C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * (X ^ n - 1) := by
  have hpos : 0 < n := NeZero.pos n
  set c : R := v ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩
  rw [show X * codewordToPoly v - C c * (X ^ n - 1) =
    X * codewordToPoly v - C c * X ^ n + C c by ring]
  ext k
  rw [coeff_codewordToPoly_eq_ite, coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C]
  cases k with
  | zero =>
    have h0n : (0 : ℕ) ≠ n := (NeZero.ne n).symm
    simp only [hpos, ↓reduceDIte, coeff_X_mul_zero, h0n, ↓reduceIte, sub_zero, zero_add]
    exact cyclicShift_apply_zero_of_neZero v
  | succ m =>
    rw [coeff_X_mul, coeff_codewordToPoly_eq_ite]
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
    by_cases hm : m + 1 < n
    · have hmn : m < n := Nat.lt_of_succ_lt hm
      have hne : m + 1 ≠ n := Nat.ne_of_lt hm
      simp only [hm, hmn, hne, ↓reduceDIte, ↓reduceIte, sub_zero]
      exact cyclicShift_apply_of_pos v (i := ⟨m + 1, hm⟩) (Nat.succ_pos m)
    · by_cases hmeq : m + 1 = n
      · have hmn : m < n := by omega
        simp only [hmn, hmeq, lt_irrefl, ↓reduceDIte, ↓reduceIte]
        have hidx : (⟨m, hmn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx, sub_self]
      · have hmn : ¬ m < n := by omega
        simp only [hm, hmn, hmeq, ↓reduceDIte, ↓reduceIte, sub_zero]

/-! ### Generator-polynomial cyclic codes -/

noncomputable section GeneratorPolynomialCode

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The **generator-polynomial linear code** `cyclicCodeOfGenPoly n g ≤ Fin n → R` of words whose
associated polynomial is divisible by `g`. -/
def cyclicCodeOfGenPoly (n : ℕ) (g : R[X]) : LinearCode R (Fin n) where
  carrier := {v : Fin n → R | g ∣ codewordToPoly v}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢; rw [map_add]; exact dvd_add hu hv
  smul_mem' c {v} hv := by
    rw [Set.mem_ofPred_eq] at hv ⊢; rw [map_smul, smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hv (C c)

/-- Defining equation for `cyclicCodeOfGenPoly`. -/
theorem cyclicCodeOfGenPoly_def (n : ℕ) (g : R[X]) :
    cyclicCodeOfGenPoly n g =
      { carrier := {v : Fin n → R | g ∣ codewordToPoly v}
        zero_mem' := (cyclicCodeOfGenPoly n g).zero_mem'
        add_mem' := (cyclicCodeOfGenPoly n g).add_mem'
        smul_mem' := (cyclicCodeOfGenPoly n g).smul_mem' } := (rfl)

/-- A word belongs to `cyclicCodeOfGenPoly n g` if and only if `g ∣ codewordToPoly v`. -/
@[simp, grind =]
theorem mem_cyclicCodeOfGenPoly {n : ℕ} {g : R[X]} {v : Fin n → R} :
    v ∈ cyclicCodeOfGenPoly n g ↔ g ∣ codewordToPoly v := Iff.rfl

/-- If `f` has `degree < n` and `g ∣ f`, then `polyToCodeword n f ∈ cyclicCodeOfGenPoly n g`. -/
theorem polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt {n : ℕ} {g f : R[X]}
    (hf : f.degree < (n : WithBot ℕ)) (hg : g ∣ f) :
    polyToCodeword n f ∈ cyclicCodeOfGenPoly n g := by
  rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hf]; exact hg

/-- Generator polynomial `1` produces the full word space `⊤`. -/
@[simp]
theorem cyclicCodeOfGenPoly_one (n : ℕ) : cyclicCodeOfGenPoly (R := R) n 1 = ⊤ := by ext v; simp

/-- Rescaling the generator polynomial by a unit constant leaves `cyclicCodeOfGenPoly` unchanged. -/
theorem cyclicCodeOfGenPoly_C_mul_unit (n : ℕ) (u : Rˣ) (g : R[X]) :
    cyclicCodeOfGenPoly n (C (u : R) * g) = cyclicCodeOfGenPoly n g := by
  ext v; simp only [mem_cyclicCodeOfGenPoly]
  exact (u.map (C : R →+* R[X]).toMonoidHom).isUnit.mul_left_dvd

/-- `cyclicCodeOfGenPoly` is antitone with respect to polynomial divisibility. -/
theorem cyclicCodeOfGenPoly_antitone {n : ℕ} {g₁ g₂ : R[X]} (h : g₁ ∣ g₂) :
    cyclicCodeOfGenPoly n g₂ ≤ cyclicCodeOfGenPoly n g₁ := fun _ hv ↦ dvd_trans h hv

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Negating the generator polynomial leaves `cyclicCodeOfGenPoly` unchanged. -/
@[simp]
theorem cyclicCodeOfGenPoly_neg (n : ℕ) (g : R[X]) :
    cyclicCodeOfGenPoly n (-g) = cyclicCodeOfGenPoly n g := by ext v; simp

/-- Over any commutative ring `R`, `X - 1` generates `singleParityCheckCode R (Fin n)`. -/
theorem cyclicCodeOfGenPoly_X_sub_one (n : ℕ) :
    cyclicCodeOfGenPoly (R := R) n (X - 1) = singleParityCheckCode R (Fin n) := by
  ext v
  rw [mem_cyclicCodeOfGenPoly, mem_singleParityCheckCode, ← C_1, Polynomial.dvd_iff_isRoot,
    Polynomial.IsRoot.def, eval_codewordToPoly]
  simp

/-- Over a nontrivial commutative ring `R` with `n ≠ 0`, `X ^ n - 1` generates `⊥`. -/
theorem cyclicCodeOfGenPoly_X_pow_sub_one [Nontrivial R] {n : ℕ} [NeZero n] :
    cyclicCodeOfGenPoly (R := R) n (X ^ n - 1) = ⊥ := by
  ext v
  rw [mem_cyclicCodeOfGenPoly, Submodule.mem_bot]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  apply codewordToPoly_injective
  rw [map_zero]
  by_contra hv0
  have hq0 : q ≠ 0 := fun h ↦ hv0 (by simpa [h] using hq)
  have hmon : (X ^ n - 1 : R[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)
  have hXn_deg : (X ^ n - 1 : R[X]).degree = (n : WithBot ℕ) := by
    simpa only [C_1] using degree_X_pow_sub_C (NeZero.pos n) (1 : R)
  have hq_nonneg : (0 : WithBot ℕ) ≤ q.degree := by
    rw [Polynomial.degree_eq_natDegree hq0]; exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
  have hle : (n : WithBot ℕ) ≤ (codewordToPoly v).degree := by
    rw [hq, mul_comm, hmon.degree_mul, hXn_deg]
    simpa only [zero_add] using add_le_add_left hq_nonneg (n : WithBot ℕ)
  exact not_lt_of_ge hle (degree_codewordToPoly_lt v)

/-- Whenever `g ∣ X ^ n - 1` (`n ≠ 0`), `cyclicCodeOfGenPoly n g` is a cyclic code. -/
theorem isCyclicCode_cyclicCodeOfGenPoly {n : ℕ} [NeZero n] {g : R[X]} (hg : g ∣ X ^ n - 1) :
    IsCyclicCode (cyclicCodeOfGenPoly n g) := by
  intro v hv
  rw [mem_cyclicCodeOfGenPoly] at hv ⊢
  rw [codewordToPoly_cyclicShift]
  exact dvd_sub (dvd_mul_of_dvd_right hv X) (dvd_mul_of_dvd_right hg _)

/-- Any divisor of `X ^ n - 1` over a nontrivial commutative ring (`n ≠ 0`) is nonzero. -/
theorem ne_zero_of_dvd_X_pow_sub_one [Nontrivial R] {n : ℕ} [NeZero n] {g : R[X]}
    (hg : g ∣ X ^ n - 1) : g ≠ 0 := by
  rintro rfl
  have hmon : (X ^ n - 1 : R[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)
  exact hmon.ne_zero (zero_dvd_iff.mp hg)

/-- Over an integral domain (`n ≠ 0`), every divisor `g ∣ X ^ n - 1` satisfies `g.natDegree ≤ n`. -/
theorem natDegree_le_of_dvd_X_pow_sub_one [IsDomain R] {n : ℕ} [NeZero n] {g : R[X]}
    (hg : g ∣ X ^ n - 1) : g.natDegree ≤ n := by
  have hXn0 : (X ^ n - 1 : R[X]) ≠ 0 := by
    simpa only [C_1] using (monic_X_pow_sub_C (1 : R) (NeZero.ne n)).ne_zero
  calc
    g.natDegree ≤ (X ^ n - 1 : R[X]).natDegree := Polynomial.natDegree_le_of_dvd hg hXn0
    _ = n := by rw [← C_1, natDegree_X_pow_sub_C]

end CommRing

section FieldDimension

variable {F : Type*} [Field F]

/-- Over a field `F` (`n ≠ 0`), if `g ∣ X ^ n - 1`, then
`Module.finrank F (cyclicCodeOfGenPoly n g) = n - g.natDegree`. -/
theorem finrank_cyclicCodeOfGenPoly {n : ℕ} [NeZero n] {g : F[X]} (hg : g ∣ X ^ n - 1) :
    Module.finrank F (cyclicCodeOfGenPoly n g) = n - g.natDegree := by
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  have hgn : g.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_one hg
  have hdeg_mul : ∀ q : Polynomial.degreeLT F (n - g.natDegree),
      (q.val * g).degree < (n : WithBot ℕ) := fun q ↦ by
    by_cases hq0 : q.val = 0
    · rw [hq0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · have hqdeg :=
      (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr (Polynomial.mem_degreeLT.mp q.property)
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq0 hg0), Polynomial.natDegree_mul hq0 hg0]
      exact Nat.cast_lt.mpr (by omega)
  let φ : Polynomial.degreeLT F (n - g.natDegree) →ₗ[F] cyclicCodeOfGenPoly n g :=
    { toFun := fun q ↦ ⟨polyToCodeword n (q.val * g),
        polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt (hdeg_mul q) (dvd_mul_left g q.val)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun q₁ q₂ hq ↦ Subtype.ext (mul_right_cancel₀ hg0 ?_), fun ⟨v, hv⟩ ↦ ?_⟩
    · rw [← codewordToPoly_polyToCodeword_of_degree_lt (hdeg_mul q₁),
        ← codewordToPoly_polyToCodeword_of_degree_lt (hdeg_mul q₂)]
      exact congrArg codewordToPoly (congrArg Subtype.val hq)
    · obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
      have hq_mem : q ∈ Polynomial.degreeLT F (n - g.natDegree) := by
        rw [Polynomial.mem_degreeLT]
        by_cases hq0 : q = 0
        · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hvdeg := degree_codewordToPoly_lt v
          rw [hq, Polynomial.degree_eq_natDegree (mul_ne_zero hg0 hq0),
            Polynomial.natDegree_mul hg0 hq0, Nat.cast_lt] at hvdeg
          rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]; omega
      refine ⟨⟨q, hq_mem⟩, Subtype.ext ?_⟩
      change polyToCodeword n (q * g) = v
      rw [mul_comm, ← hq, polyToCodeword_codewordToPoly]
  rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq,
    (Polynomial.degreeLTEquiv F (n - g.natDegree)).finrank_eq, Module.finrank_fin_fun]

end FieldDimension

end GeneratorPolynomialCode

/-! ### Reciprocal polynomial evaluation and Euclidean duality -/

section ReciprocalAndDuality

/-- For `f ∈ R[X]` over a commutative semiring `R` and `x ≠ 0` in a semifield `K` over `R`,
`aeval x f.reverse = x ^ f.natDegree * aeval x⁻¹ f`. -/
theorem aeval_reverse_eq_pow_mul {R K : Type*} [CommSemiring R] [Semifield K] [Algebra R K]
    (f : R[X]) {x : K} (hx : x ≠ 0) :
    aeval x f.reverse = x ^ f.natDegree * aeval x⁻¹ f := by
  let _ : Invertible x⁻¹ := ⟨x, mul_inv_cancel₀ hx, inv_mul_cancel₀ hx⟩
  have hid := eval₂_reverse_mul_pow (algebraMap R K) x⁻¹ f
  have hinv : (⅟x⁻¹ : K) = x := rfl
  rw [hinv, ← aeval_def, ← aeval_def, inv_pow] at hid
  calc
    aeval x f.reverse = aeval x f.reverse * ((x ^ f.natDegree)⁻¹ * x ^ f.natDegree) := by
      rw [inv_mul_cancel₀ (pow_ne_zero _ hx), mul_one]
    _ = (aeval x f.reverse * (x ^ f.natDegree)⁻¹) * x ^ f.natDegree := by ring
    _ = x ^ f.natDegree * aeval x⁻¹ f := by rw [hid, mul_comm]

/-- Over a semifield `F`, `f.reverse.eval x = x ^ f.natDegree * f.eval x⁻¹` for `x ≠ 0`. -/
theorem eval_reverse_eq_pow_mul {F : Type*} [Semifield F] (f : F[X]) {x : F} (hx : x ≠ 0) :
    f.reverse.eval x = x ^ f.natDegree * f.eval x⁻¹ := by
  simpa only [aeval_def, Algebra.algebraMap_self, eval] using
    aeval_reverse_eq_pow_mul (R := F) f hx

/-- Over any nontrivial ring `R`, `(X ^ n - 1 : R[X]).reverse = -(X ^ n - 1)`. -/
theorem reverse_X_pow_sub_one {R : Type*} [Ring R] [Nontrivial R] (n : ℕ) :
    (X ^ n - 1 : R[X]).reverse = -(X ^ n - 1) := by
  have hsub : (X ^ n - 1 : R[X]) = X ^ n + C (-1 : R) := by rw [map_neg, C_1, sub_eq_add_neg]
  have hrev_pow : (X ^ n : R[X]).reverse = 1 := by
    rw [← one_mul (X ^ n : R[X]), reverse_mul_X_pow, ← C_1, reverse_C, C_1]
  rw [hsub, reverse_add_C, hrev_pow, natDegree_X_pow, map_neg, C_1, neg_one_mul,
    neg_add, neg_neg, add_comm]

/-- Every divisor `f ∣ X ^ n - 1` over a nontrivial commutative ring (`n ≠ 0`) has `f.eval 0 ≠ 0`.
-/
theorem eval_zero_ne_zero_of_dvd_X_pow_sub_one {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] {f : R[X]} (hf : f ∣ X ^ n - 1) : f.eval 0 ≠ 0 := by
  obtain ⟨g, hg⟩ := hf
  intro h0
  have hev := congrArg (eval 0) hg
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_mul, h0, zero_mul,
    zero_pow (NeZero.ne n), zero_sub] at hev
  exact one_ne_zero (neg_eq_zero.mp hev)

/-- Every divisor `f ∣ X ^ n - 1` over a nontrivial commutative ring (`n ≠ 0`) satisfies
`f.reverse.natDegree = f.natDegree`. -/
theorem natDegree_reverse_of_dvd_X_pow_sub_one {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] {f : R[X]} (hf : f ∣ X ^ n - 1) : f.reverse.natDegree = f.natDegree := by
  have hc0 : f.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using eval_zero_ne_zero_of_dvd_X_pow_sub_one hf
  rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0),
    Nat.sub_zero]

private lemma reverse_reverse_of_dvd_X_pow_sub_one {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] {f : R[X]} (hf : f ∣ X ^ n - 1) : f.reverse.reverse = f := by
  ext k
  rw [coeff_reverse, coeff_reverse, natDegree_reverse_of_dvd_X_pow_sub_one hf, revAt_invol]

/-- Over an integral domain `R`, if `f * g = X ^ n - 1`, then `f.reverse ∣ X ^ n - 1`. -/
theorem reverse_dvd_X_pow_sub_one {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {f g : R[X]} (hfg : f * g = X ^ n - 1) : f.reverse ∣ X ^ n - 1 :=
  ⟨-g.reverse, by rw [mul_neg, ← reverse_mul_of_domain, hfg, reverse_X_pow_sub_one, neg_neg]⟩

private lemma reflect_eq_reverse_mul_X_pow {R : Type*} [Semiring R] {N : ℕ} {p : R[X]}
    (hp : p.natDegree ≤ N) :
    Polynomial.reflect N p = p.reverse * X ^ (N - p.natDegree) := by
  ext m
  rw [coeff_reflect, coeff_mul_X_pow']
  split_ifs with hm
  · rw [coeff_reverse]
    by_cases hmN : m ≤ N
    · rw [revAt_le hmN, revAt_le (by omega)]; congr 1; omega
    · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hmN), revAt_eq_self_of_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · have hmN : m ≤ N := by omega
    rw [revAt_le hmN, coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma coeff_mul_reflect_eq_dotProduct {R : Type*} [CommSemiring R] {n : ℕ} [NeZero n]
    (x y : Fin n → R) :
    (codewordToPoly x * Polynomial.reflect (n - 1) (codewordToPoly y)).coeff (n - 1) = x ⬝ᵥ y := by
  have hsucc : (n - 1).succ = n := Nat.succ_pred_eq_of_pos (NeZero.pos n)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (codewordToPoly x).coeff i *
      (Polynomial.reflect (n - 1) (codewordToPoly y)).coeff j),
    hsucc, dotProduct, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrev : revAt (n - 1) (n - 1 - (i : ℕ)) = (i : ℕ) := by
    rw [revAt_le (Nat.sub_le _ _)]; omega
  rw [coeff_codewordToPoly, coeff_reflect, hrev, coeff_codewordToPoly]

/-- **Euclidean dual of a cyclic code**: over a field `F` (`n ≠ 0`), if `f * g = X ^ n - 1`, then
`Submodule.euclideanDual (cyclicCodeOfGenPoly n g) = cyclicCodeOfGenPoly n f.reverse`. -/
theorem euclideanDual_cyclicCodeOfGenPoly_of_mul_eq {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {f g : F[X]} (hfg : f * g = X ^ n - 1) :
    Submodule.euclideanDual (cyclicCodeOfGenPoly n g) = cyclicCodeOfGenPoly n f.reverse := by
  have hpos : 0 < n := NeZero.pos n
  have hf_dvd : f ∣ X ^ n - 1 := ⟨g, hfg.symm⟩
  have hg_dvd : g ∣ X ^ n - 1 := ⟨f, by rw [← hfg, mul_comm]⟩
  have hf0 : f ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hf_dvd
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg_dvd
  have hfrev_dvd : f.reverse ∣ X ^ n - 1 := reverse_dvd_X_pow_sub_one hfg
  have hle : cyclicCodeOfGenPoly n f.reverse ≤
      Submodule.euclideanDual (cyclicCodeOfGenPoly n g) := by
    intro y hy
    rw [Submodule.mem_euclideanDual]
    intro x hx
    rw [← coeff_mul_reflect_eq_dotProduct x y]
    obtain ⟨q₁, hq₁⟩ := mem_cyclicCodeOfGenPoly.mp hx
    obtain ⟨q₂, hq₂⟩ := mem_cyclicCodeOfGenPoly.mp hy
    set a := codewordToPoly x
    set b := codewordToPoly y
    have ha_deg : a.natDegree ≤ n - 1 := Nat.le_sub_one_of_lt (natDegree_codewordToPoly_lt x)
    have hb_deg : b.natDegree ≤ n - 1 := Nat.le_sub_one_of_lt (natDegree_codewordToPoly_lt y)
    have href := reflect_eq_reverse_mul_X_pow hb_deg
    have hbrev : b.reverse = f * q₂.reverse := by
      rw [hq₂, reverse_mul_of_domain, reverse_reverse_of_dvd_X_pow_sub_one hf_dvd]
    obtain ⟨r, hr⟩ : (X ^ n - 1 : F[X]) ∣ a * Polynomial.reflect (n - 1) b :=
      ⟨q₁ * q₂.reverse * X ^ (n - 1 - b.natDegree), by rw [hq₁, href, hbrev, ← hfg]; ring⟩
    rw [hr]
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := by
        simpa only [C_1] using (monic_X_pow_sub_C (1 : F) (NeZero.ne n)).ne_zero
      have hXn_deg : (X ^ n - 1 : F[X]).natDegree = n := by rw [← C_1, natDegree_X_pow_sub_C]
      have hab_ne : a * Polynomial.reflect (n - 1) b ≠ 0 := hr ▸ mul_ne_zero hXn0 hr0
      have hbref_deg : (Polynomial.reflect (n - 1) b).natDegree ≤ n - 1 := by
        rw [href]
        calc
          (b.reverse * X ^ (n - 1 - b.natDegree)).natDegree
              ≤ b.reverse.natDegree + (X ^ (n - 1 - b.natDegree) : F[X]).natDegree :=
            natDegree_mul_le
          _ ≤ b.natDegree + (n - 1 - b.natDegree) :=
            Nat.add_le_add (reverse_natDegree_le b) (natDegree_X_pow_le _)
          _ = n - 1 := Nat.add_sub_cancel' hb_deg
      have hr_bound : n + r.natDegree ≤ (n - 1) + (n - 1) := by
        calc
          n + r.natDegree = ((X ^ n - 1) * r).natDegree := by
            rw [natDegree_mul hXn0 hr0, hXn_deg]
          _ = a.natDegree + (Polynomial.reflect (n - 1) b).natDegree := by
            rw [← hr, natDegree_mul (left_ne_zero_of_mul hab_ne) (right_ne_zero_of_mul hab_ne)]
          _ ≤ (n - 1) + (n - 1) := Nat.add_le_add ha_deg hbref_deg
      have hr_lt : r.natDegree < n - 1 := by omega
      have hnot_le : ¬ n ≤ n - 1 := by omega
      rw [sub_mul, one_mul, coeff_sub, coeff_X_pow_mul']
      simp [hnot_le, coeff_eq_zero_of_natDegree_lt hr_lt]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hsum_deg : f.natDegree + g.natDegree = n := by
    rw [← natDegree_mul hf0 hg0, hfg, ← C_1, natDegree_X_pow_sub_C]
  have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (cyclicCodeOfGenPoly n g)
  rw [finrank_cyclicCodeOfGenPoly hg_dvd, Fintype.card_fin] at hdual_dim
  rw [finrank_cyclicCodeOfGenPoly hfrev_dvd, natDegree_reverse_of_dvd_X_pow_sub_one hf_dvd]
  omega

/-- Over a field `F` (`n ≠ 0`), for `g ∣ X ^ n - 1`, the Euclidean dual of
`cyclicCodeOfGenPoly n g` equals `cyclicCodeOfGenPoly n ((X ^ n - 1) / g).reverse`. -/
theorem euclideanDual_cyclicCodeOfGenPoly_of_dvd {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g : F[X]} (hg : g ∣ X ^ n - 1) :
    Submodule.euclideanDual (cyclicCodeOfGenPoly n g) =
      cyclicCodeOfGenPoly n ((X ^ n - 1) / g).reverse :=
  euclideanDual_cyclicCodeOfGenPoly_of_mul_eq
    (by rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_one hg) hg)

end ReciprocalAndDuality

/-! ### Recursive polynomials and recursive cyclic codes -/

noncomputable section RecursiveCodes

section CommRing

variable {R : Type*} [CommRing R]

/-- A polynomial `a ∈ R[X]` is **recursive** for `f ∈ R[X]` at length `n` if `a.degree < n` and
`X ^ n - 1 ∣ a * f`. -/
def IsRecursivePoly (n : ℕ) (f a : R[X]) : Prop :=
  a.degree < (n : WithBot ℕ) ∧ (X ^ n - 1 : R[X]) ∣ a * f

/-- Unfolding `IsRecursivePoly` to its degree and divisibility conditions. -/
@[simp, grind =]
theorem isRecursivePoly_iff {n : ℕ} {f a : R[X]} :
    IsRecursivePoly n f a ↔ a.degree < (n : WithBot ℕ) ∧ (X ^ n - 1 : R[X]) ∣ a * f := Iff.rfl

/-- For `n ≠ 0`, `IsRecursivePoly n f a ↔ a.natDegree < n ∧ (X ^ n - 1) ∣ a * f`. -/
theorem isRecursivePoly_iff_natDegree_lt {n : ℕ} [NeZero n] {f a : R[X]} :
    IsRecursivePoly n f a ↔ a.natDegree < n ∧ (X ^ n - 1 : R[X]) ∣ a * f := by
  rw [isRecursivePoly_iff]
  refine and_congr_left' ?_
  by_cases ha0 : a = 0
  · subst ha0; simp [NeZero.pos n]
  · exact (Polynomial.natDegree_lt_iff_degree_lt ha0).symm

/-- The **recursive code** `recursiveCode n f ≤ Fin n → R` of words whose codeword polynomial
satisfies `IsRecursivePoly n f`. -/
def recursiveCode (n : ℕ) (f : R[X]) : LinearCode R (Fin n) where
  carrier := {v : Fin n → R | IsRecursivePoly n f (codewordToPoly v)}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq, isRecursivePoly_iff] at hu hv ⊢
    exact ⟨degree_codewordToPoly_lt _, by rw [map_add, add_mul]; exact dvd_add hu.2 hv.2⟩
  smul_mem' c {v} hv := by
    rw [Set.mem_ofPred_eq, isRecursivePoly_iff] at hv ⊢
    refine ⟨degree_codewordToPoly_lt _, ?_⟩
    rw [map_smul, smul_eq_C_mul, mul_assoc]; exact dvd_mul_of_dvd_right hv.2 (C c)

/-- Defining equation for `recursiveCode`. -/
theorem recursiveCode_def (n : ℕ) (f : R[X]) :
    recursiveCode n f =
      { carrier := {v : Fin n → R | IsRecursivePoly n f (codewordToPoly v)}
        zero_mem' := (recursiveCode n f).zero_mem'
        add_mem' := (recursiveCode n f).add_mem'
        smul_mem' := (recursiveCode n f).smul_mem' } := (rfl)

/-- A word belongs to `recursiveCode n f` iff `IsRecursivePoly n f (codewordToPoly v)`. -/
@[simp, grind =]
theorem mem_recursiveCode_iff {n : ℕ} {f : R[X]} {v : Fin n → R} :
    v ∈ recursiveCode n f ↔ IsRecursivePoly n f (codewordToPoly v) := Iff.rfl

/-- A word belongs to `recursiveCode n f` iff `X ^ n - 1 ∣ codewordToPoly v * f`. -/
theorem mem_recursiveCode_iff_dvd_mul {n : ℕ} {f : R[X]} {v : Fin n → R} :
    v ∈ recursiveCode n f ↔ (X ^ n - 1 : R[X]) ∣ codewordToPoly v * f := by
  rw [mem_recursiveCode_iff, isRecursivePoly_iff, and_iff_right (degree_codewordToPoly_lt v)]

/-- For every `f ∈ R[X]` and `n ≠ 0`, `recursiveCode n f` is a cyclic code. -/
theorem isCyclicCode_recursiveCode {n : ℕ} [NeZero n] (f : R[X]) :
    IsCyclicCode (recursiveCode n f) := by
  intro v hv
  rw [mem_recursiveCode_iff_dvd_mul] at hv ⊢
  rw [codewordToPoly_cyclicShift]
  rw [show (X * codewordToPoly v -
      C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * (X ^ n - 1)) * f =
    X * (codewordToPoly v * f) -
      (C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * f) * (X ^ n - 1) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right hv X) (dvd_mul_left _ _)

end CommRing

section DomainAndField

/-- Over an integral domain `R` (`n ≠ 0`), if `f * g = X ^ n - 1`, then
`recursiveCode n f = cyclicCodeOfGenPoly n g`. -/
theorem recursiveCode_eq_cyclicCodeOfGenPoly_of_mul_eq {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} [NeZero n] {f g : R[X]} (hfg : f * g = X ^ n - 1) :
    recursiveCode n f = cyclicCodeOfGenPoly n g := by
  have hf0 : f ≠ 0 := ne_zero_of_dvd_X_pow_sub_one ⟨g, hfg.symm⟩
  ext v
  rw [mem_recursiveCode_iff_dvd_mul, mem_cyclicCodeOfGenPoly, ← hfg, mul_comm f g,
    mul_dvd_mul_iff_right hf0]

variable {F : Type*} [Field F]

/-- Over a field `F` (`n ≠ 0`), for `f ∣ X ^ n - 1`,
`recursiveCode n f = cyclicCodeOfGenPoly n ((X ^ n - 1) / f)`. -/
theorem recursiveCode_eq_cyclicCodeOfGenPoly_div {n : ℕ} [NeZero n] {f : F[X]}
    (hf : f ∣ X ^ n - 1) :
    recursiveCode n f = cyclicCodeOfGenPoly n ((X ^ n - 1) / f) :=
  recursiveCode_eq_cyclicCodeOfGenPoly_of_mul_eq
    (EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_one hf) hf)

/-- Over a field `F` (`n ≠ 0`), for `f ∣ X ^ n - 1`,
`Module.finrank F (recursiveCode n f) = f.natDegree`. -/
theorem finrank_recursiveCode {n : ℕ} [NeZero n] {f : F[X]} (hf : f ∣ X ^ n - 1) :
    Module.finrank F (recursiveCode n f) = f.natDegree := by
  have hf0 : f ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hf
  have hmul : f * ((X ^ n - 1) / f) = X ^ n - 1 := EuclideanDomain.mul_div_cancel' hf0 hf
  have hdiv_dvd : (X ^ n - 1) / f ∣ (X ^ n - 1 : F[X]) :=
    ⟨f, ((mul_comm _ f).trans hmul).symm⟩
  have hdiv0 : (X ^ n - 1) / f ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hdiv_dvd
  have hdeg_sum : f.natDegree + ((X ^ n - 1) / f).natDegree = n := by
    rw [← natDegree_mul hf0 hdiv0, hmul, ← C_1, natDegree_X_pow_sub_C]
  rw [recursiveCode_eq_cyclicCodeOfGenPoly_div hf, finrank_cyclicCodeOfGenPoly hdiv_dvd]; omega

/-- Over a field `F` (`n ≠ 0`), for `f ∣ X ^ n - 1`,
`recursiveCode n f.reverse = Submodule.euclideanDual (cyclicCodeOfGenPoly n f)`. -/
theorem recursiveCode_reverse_eq_euclideanDual {n : ℕ} [NeZero n] {f : F[X]}
    (hf : f ∣ X ^ n - 1) :
    recursiveCode n f.reverse = Submodule.euclideanDual (cyclicCodeOfGenPoly n f) := by
  have hmul : (X ^ n - 1) / f * f = X ^ n - 1 := by
    rw [mul_comm]; exact EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_one hf) hf
  have hrev_mul : f.reverse * (-((X ^ n - 1) / f).reverse) = X ^ n - 1 := by
    rw [mul_neg, ← reverse_mul_of_domain, mul_comm, hmul, reverse_X_pow_sub_one, neg_neg]
  rw [recursiveCode_eq_cyclicCodeOfGenPoly_of_mul_eq hrev_mul, cyclicCodeOfGenPoly_neg,
    euclideanDual_cyclicCodeOfGenPoly_of_mul_eq hmul]

end DomainAndField

end RecursiveCodes

/-! ### Concrete `[Nontrivial]` positive and negative witnesses over `ZMod 2` -/

section ConcreteWitnesses

/-- Local primality fact for `2`, used in the concrete `ZMod 2` witnesses below. -/
local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Positive witness: `singleParityCheckCode (ZMod 2) (Fin 3)` is a cyclic code. -/
theorem isCyclicCode_singleParityCheckCode_zmod_two_fin_three :
    IsCyclicCode (singleParityCheckCode (ZMod 2) (Fin 3)) :=
  isCyclicCode_singleParityCheckCode 3

/-- Negative witness: `Submodule.span (ZMod 2) {![1, 0, 0]}` on `Fin 3` is not cyclic. -/
theorem not_isCyclicCode_span_single_zmod_two_fin_three :
    ¬ IsCyclicCode (Submodule.span (ZMod 2) ({(![1, 0, 0] : Fin 3 → ZMod 2)} :
      Set (Fin 3 → ZMod 2))) := by
  intro hcyc
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (hcyc _ (Submodule.subset_span (Set.mem_singleton _)))
  have h1 := congrFun ha 1
  have hshift1 : cyclicShift (ZMod 2) 3 (![1, 0, 0] : Fin 3 → ZMod 2) 1 = 1 := by
    simpa using cyclicShift_apply_succ (R := ZMod 2) (![1, 0, 0] : Fin 3 → ZMod 2) (0 : Fin 2)
  rw [hshift1, Pi.smul_apply] at h1
  simp at h1

/-- Positive witness: `X ^ 2 + X + 1 ∈ (ZMod 2)[X]` is nonzero and recursive for `X - 1` at `n = 3`.
-/
theorem exists_ne_zero_isRecursivePoly_zmod_two_three :
    ∃ a : (ZMod 2)[X], a ≠ 0 ∧ IsRecursivePoly 3 (X - 1) a := by
  refine ⟨X ^ 2 + X + 1, fun h0 ↦ by simpa using congrArg (eval 0) h0, ?_⟩
  rw [isRecursivePoly_iff_natDegree_lt]
  refine ⟨?_, ⟨1, by ring⟩⟩
  have h1 : (X ^ 2 + X : (ZMod 2)[X]).natDegree ≤ 2 :=
    le_trans (natDegree_add_le (X ^ 2) X)
      (max_le (natDegree_X_pow_le 2) (le_trans natDegree_X_le (by omega)))
  have h2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree ≤ 2 :=
    le_trans (natDegree_add_le (X ^ 2 + X) 1) (max_le h1 (by simp))
  omega

/-- Negative witness: `1 ∈ (ZMod 2)[X]` has degree `< 3` and is not recursive for `X - 1` at
`n = 3`. -/
theorem exists_not_isRecursivePoly_zmod_two_three :
    ∃ a : (ZMod 2)[X], a.degree < (3 : WithBot ℕ) ∧ ¬ IsRecursivePoly 3 (X - 1) a := by
  refine ⟨1, by simp, ?_⟩
  rw [isRecursivePoly_iff]
  rintro ⟨_, hdvd⟩
  rw [one_mul] at hdvd
  have hXsub0 : (X - 1 : (ZMod 2)[X]) ≠ 0 := fun h0 ↦ by simpa using congrArg (eval 0) h0
  have hle := Polynomial.natDegree_le_of_dvd hdvd hXsub0
  rw [← C_1, natDegree_X_pow_sub_C, natDegree_X_sub_C] at hle
  omega

end ConcreteWitnesses

end TauCeti
