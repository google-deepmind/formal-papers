module

public import PaperLib.InformationTheory.QuantumCode.ErrorBasis
public import PaperLib.LinearAlgebra.QuantumInformation.CommutingTorsionUnitary
public import PaperLib.LinearAlgebra.QuantumInformation.Defs

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.Data.ZMod.Pow

/-!
# Generalized Weyl–Pauli Operators, Nice Error Bases on `ZMod q`, and Single-Qubit Pauli Bridge

This module constructs the generalized Weyl shift and clock matrices (`weylXPow`, `weylX`,
`weylZPow`, `weylZ`) and the generalized Weyl–Pauli error basis (`weylPauliMat`,
`weylCommPhase`) on `ZMod q`, proves that `(weylPauliMat q, (0, 0), weylCommPhase q, q)` forms a
nice error basis for every `[NeZero q]`, builds the Hermitian single-qubit Pauli basis
`qubitPauliMat` directly from `pauliXMat`, `pauliZMat`, and `pauliYMat` together with exact phase
and `ZMod 2` reindexing bridges to `pauliFinTwoOp`, and provides concrete `q = 2` and `q = 3`
separation witnesses.

## Main declarations

* **Weyl shift and clock operators**: `weylXPow`, `weylX`, `weylZPow`, `weylZ`,
  `weylXPow_mul`, `weylXPow_mem_unitaryGroup`, `weylX_trace`, `weylX_pow`, `weylZPow_mul`,
  `weylZPow_mem_unitaryGroup`, `weylZ_trace`, `weylZ_pow`, `weylZPow_mul_weylXPow`,
  `weylXPow_mul_weylZPow`, `weylZ_mul_weylX`, `weylX_mul_weylZ`,
  `sum_stdPrimitiveRoot_pow_val_mul`.
* **Generalized Weyl–Pauli error basis**: `weylPauliMat`, `weylCommPhase`,
  `weylCommPhase_eq_mul_inv`, `weylPauliMat_mul`, `weylPauliMat_conjTranspose`,
  `weylPauliMat_transpose`, `weylPauliMat_map_star`, `weylPauliMat_trace`,
  `weylPauliMat_comm_mul`, `isUnitaryBasis_weylPauliMat`, `isErrorBasis_weylPauliMat`,
  `conjIdx_weylPauliMat`, `conjScalar_weylPauliMat`, `sum_weylCommPhase_eq_zero_of_ne`,
  `sum_weylCommPhase`.
* **Hermitian single-qubit Pauli basis and bridges**: `qubitPauliMat`, `qubitPhase`,
  `finTwoEquivZModTwo`, `qubitPauliMat_isHermitian`, `qubitPauliMat_conjTranspose`,
  `qubitPauliMat_mul_self`, `qubitPauliMat_transpose`, `qubitPauliMat_map_star`,
  `qubitPauliMat_trace`, `qubitPauliMat_det`, `qubitPhase_smul_pauliFinTwoOp`,
  `isUnitaryBasis_qubitPauliMat`, `isErrorBasis_qubitPauliMat`, `conjIdx_qubitPauliMat`,
  `conjScalar_qubitPauliMat`, `reindexOp_weylPauliMat_two`, `reindexCommPhase_weylCommPhase_two`.
* **Concrete `q = 2` and `q = 3` witnesses**: `stdPrimitiveRoot_two`,
  `weylX_two_isHermitian`, `weylZ_two_isHermitian`, `weylX_two_mul_weylZ_two`,
  `weylX_three_mul_weylZ_three_ne`, `not_isHermitian_weylX_three`,
  `not_isHermitian_weylZ_three`, `weylPauliMat_three_one_one_map_star`,
  `weylPauliMat_three_one_one_map_star_ne`, `conjIdx_weylPauliMat_three_one_one`.

## References

* ChunJun Cao, Brad Lackey, *Quantum Weight Enumerators and Tensor Networks*, arXiv:2211.02756
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Kronecker Matrix

namespace QuantumInformation

private lemma stdPrimitiveRoot_ne_zero (q : ℕ) : stdPrimitiveRoot q ≠ 0 := by
  intro h0
  have hn := norm_stdPrimitiveRoot q
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

private lemma stdPrimitiveRoot_pow_ne_zero (q k : ℕ) : stdPrimitiveRoot q ^ k ≠ 0 :=
  pow_ne_zero k (stdPrimitiveRoot_ne_zero q)

private lemma star_stdPrimitiveRoot (q : ℕ) :
    star (stdPrimitiveRoot q) = (stdPrimitiveRoot q)⁻¹ :=
  (Complex.inv_eq_conj (norm_stdPrimitiveRoot q)).symm

private lemma stdPrimitiveRoot_pow_i_pow_order (q : ℕ) [NeZero q] (i : ZMod q) :
    (stdPrimitiveRoot q ^ i.val) ^ q = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_stdPrimitiveRoot q).pow_eq_one, one_pow]

private lemma stdPrimitiveRoot_pow_val_mul (q : ℕ) [NeZero q] (a b : ZMod q) :
    stdPrimitiveRoot q ^ (a * b).val = stdPrimitiveRoot q ^ (a.val * b.val) := by
  rw [TauCeti.pow_val_mul (isPrimitiveRoot_stdPrimitiveRoot q).pow_eq_one, ← pow_mul]

private lemma eq_of_smul_eq_smul_of_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Nonempty α) {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) {c₁ c₂ : ℂ}
    (h : c₁ • U = c₂ • U) : c₁ = c₂ := by
  have h1 := congrArg (· * Uᴴ) h
  rw [Matrix.smul_mul, Matrix.smul_mul, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff.mp hU] at h1
  obtain ⟨a₀⟩ := hα
  simpa using congr_fun₂ h1 a₀ a₀

private lemma eq_add_iff_eq_add_neg {G : Type*} [AddCommGroup G] (i j a : G) :
    j = i + a ↔ i = j + (-a) := by
  constructor <;> intro h <;> subst h <;> abel

private lemma zmod_one_eq_zero_iff (q : ℕ) [NeZero q] : (1 : ZMod q) = 0 ↔ q = 1 :=
  ⟨fun h ↦ Nat.eq_one_of_dvd_one ((ZMod.natCast_eq_zero_iff 1 q).mp (by simpa using h)),
   fun h ↦ by subst h; rfl⟩

/-! ### 1. Generalized Weyl shift and clock operators on `ZMod q` -/

section WeylOperators

/-- Generalized Weyl shift power `X^a` on `ZMod q`, sending computational basis vector `|j⟩` to
`|j + a⟩`. -/
def weylXPow (q : ℕ) (a : ZMod q) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.of fun i j ↦ if i = j + a then 1 else 0

/-- Definitional expansion of `weylXPow`. -/
theorem weylXPow_def (q : ℕ) (a : ZMod q) :
    weylXPow q a = Matrix.of fun i j ↦ if i = j + a then 1 else 0 := rfl

/-- Entrywise evaluation of `weylXPow`. -/
@[simp, grind =]
theorem weylXPow_apply (q : ℕ) (a i j : ZMod q) :
    weylXPow q a i j = if i = j + a then 1 else 0 := rfl

/-- Zero power of the generalized Weyl shift is the identity matrix. -/
@[simp]
theorem weylXPow_zero (q : ℕ) : weylXPow q 0 = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- Transpose of `weylXPow q a` equals `weylXPow q (-a)`. -/
@[simp]
theorem weylXPow_transpose (q : ℕ) (a : ZMod q) :
    (weylXPow q a)ᵀ = weylXPow q (-a) := by
  ext i j
  rw [Matrix.transpose_apply, weylXPow_apply, weylXPow_apply]
  by_cases h : j = i + a
  · have h' := (eq_add_iff_eq_add_neg i j a).mp h
    split_ifs
    rfl
  · have h' : i ≠ j + -a := fun heq ↦ h ((eq_add_iff_eq_add_neg i j a).mpr heq)
    split_ifs
    rfl

/-- Entrywise complex conjugation leaves `weylXPow` invariant. -/
theorem weylXPow_map_star (q : ℕ) (a : ZMod q) :
    (weylXPow q a).map star = weylXPow q a := by
  ext i j
  simp only [Matrix.map_apply, weylXPow_apply]
  split_ifs <;> simp

/-- Conjugate transpose of `weylXPow q a` equals `weylXPow q (-a)`. -/
@[simp]
theorem weylXPow_conjTranspose (q : ℕ) (a : ZMod q) :
    (weylXPow q a)ᴴ = weylXPow q (-a) := by
  ext i j
  rw [Matrix.conjTranspose_apply, weylXPow_apply, weylXPow_apply]
  by_cases h : j = i + a
  · have h' := (eq_add_iff_eq_add_neg i j a).mp h
    split_ifs
    exact star_one ℂ
  · have h' : i ≠ j + -a := fun heq ↦ h ((eq_add_iff_eq_add_neg i j a).mpr heq)
    split_ifs
    exact star_zero ℂ

/-- Multiplication law for generalized Weyl shift powers: `X^a₁ * X^a₂ = X^(a₁ + a₂)`. -/
theorem weylXPow_mul (q : ℕ) [NeZero q] (a₁ a₂ : ZMod q) :
    weylXPow q a₁ * weylXPow q a₂ = weylXPow q (a₁ + a₂) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [weylXPow_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (j + a₂)]
  · simp [add_assoc, add_comm a₂ a₁]
  · intro k _ hk
    simp [hk]
  · intro hk
    exact absurd (Finset.mem_univ _) hk

/-- Action of `weylXPow q a` on a standard basis vector: `X^a |j⟩ = |j + a⟩`. -/
theorem weylXPow_mulVec_single (q : ℕ) [NeZero q] (a j : ZMod q) :
    weylXPow q a *ᵥ Pi.single j 1 = Pi.single (j + a) 1 := by
  ext i
  rw [Matrix.mulVec_single]
  simp [Pi.single_apply]

/-- Every generalized Weyl shift power is unitary. -/
theorem weylXPow_mem_unitaryGroup (q : ℕ) [NeZero q] (a : ZMod q) :
    weylXPow q a ∈ Matrix.unitaryGroup (ZMod q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, weylXPow_conjTranspose,
    weylXPow_mul, add_neg_cancel, weylXPow_zero]

/-- Trace of `weylXPow q a` equals `q` at `a = 0` and `0` otherwise. -/
theorem weylXPow_trace (q : ℕ) [NeZero q] (a : ZMod q) :
    (weylXPow q a).trace = if a = 0 then (q : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, weylXPow_apply]
  by_cases ha : a = 0
  · subst ha
    simp [ZMod.card]
  · have hne : ∀ i : ZMod q, i ≠ i + a := fun i h ↦
      ha (add_left_cancel (h.symm.trans (add_zero i).symm))
    simp [ha, hne]

/-- Generalized Weyl shift operator `X = weylXPow q 1` on `ZMod q`. -/
def weylX (q : ℕ) : Matrix (ZMod q) (ZMod q) ℂ := weylXPow q 1

/-- Definitional expansion of `weylX`. -/
theorem weylX_def (q : ℕ) : weylX q = weylXPow q 1 := rfl

/-- Entrywise evaluation of `weylX`. -/
@[simp, grind =]
theorem weylX_apply (q : ℕ) (i j : ZMod q) :
    weylX q i j = if i = j + 1 then 1 else 0 := rfl

/-- Transpose of `weylX q` equals `weylXPow q (-1)`. -/
theorem weylX_transpose (q : ℕ) : (weylX q)ᵀ = weylXPow q (-1) := by
  rw [weylX_def, weylXPow_transpose]

/-- Entrywise complex conjugation leaves `weylX q` invariant. -/
theorem weylX_map_star (q : ℕ) : (weylX q).map star = weylX q := by
  rw [weylX_def, weylXPow_map_star]

/-- Conjugate transpose of `weylX q` equals `weylXPow q (-1)`. -/
theorem weylX_conjTranspose (q : ℕ) : (weylX q)ᴴ = weylXPow q (-1) := by
  rw [weylX_def, weylXPow_conjTranspose]

/-- The generalized Weyl shift `weylX q` is unitary. -/
theorem weylX_mem_unitaryGroup (q : ℕ) [NeZero q] :
    weylX q ∈ Matrix.unitaryGroup (ZMod q) ℂ := by
  rw [weylX_def]; exact weylXPow_mem_unitaryGroup q 1

/-- Trace of `weylX q` is `1` when `q = 1` and `0` for `q ≥ 2`. -/
theorem weylX_trace (q : ℕ) [NeZero q] :
    (weylX q).trace = if q = 1 then 1 else 0 := by
  rw [weylX_def, weylXPow_trace]; simp only [zmod_one_eq_zero_iff]; split_ifs with h <;> simp [h]

/-- Action of `weylX q` on a standard basis vector: `X|j⟩ = |j + 1⟩`. -/
theorem weylX_mulVec_single (q : ℕ) [NeZero q] (j : ZMod q) :
    weylX q *ᵥ Pi.single j 1 = Pi.single (j + 1) 1 := by
  rw [weylX_def]; exact weylXPow_mulVec_single q 1 j

/-- Natural powers of `weylX q` recover `weylXPow q (k : ZMod q)`. -/
theorem weylX_pow (q : ℕ) [NeZero q] (k : ℕ) :
    weylX q ^ k = weylXPow q (k : ZMod q) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, weylX_def, weylXPow_mul, Nat.cast_succ]

/-- Residue-indexed power `(weylX q) ^ a.val = weylXPow q a`. -/
theorem weylX_pow_val (q : ℕ) [NeZero q] (a : ZMod q) :
    weylX q ^ a.val = weylXPow q a := by
  rw [weylX_pow, ZMod.natCast_zmod_val]

/-- The generalized Weyl shift `weylX q` has torsion `q`: `X^q = 1`. -/
theorem weylX_pow_order (q : ℕ) [NeZero q] : weylX q ^ q = 1 := by
  rw [weylX_pow, ZMod.natCast_self, weylXPow_zero]

/-- Generalized Weyl clock power `Z^b` on `ZMod q`, diagonal with entries
`stdPrimitiveRoot q ^ (b.val * i.val)`. -/
def weylZPow (q : ℕ) (b : ZMod q) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.diagonal fun i ↦ stdPrimitiveRoot q ^ (b.val * i.val)

/-- Definitional expansion of `weylZPow`. -/
theorem weylZPow_def (q : ℕ) (b : ZMod q) :
    weylZPow q b = Matrix.diagonal fun i ↦ stdPrimitiveRoot q ^ (b.val * i.val) := rfl

/-- Entrywise evaluation of `weylZPow`. -/
@[simp, grind =]
theorem weylZPow_apply (q : ℕ) (b i j : ZMod q) :
    weylZPow q b i j = if i = j then stdPrimitiveRoot q ^ (b.val * i.val) else 0 := by
  rw [weylZPow_def, Matrix.diagonal_apply]

/-- Zero power of the generalized Weyl clock is the identity matrix. -/
@[simp]
theorem weylZPow_zero (q : ℕ) : weylZPow q 0 = 1 := by
  rw [weylZPow_def]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- Transpose leaves `weylZPow q b` invariant (it is diagonal). -/
@[simp]
theorem weylZPow_transpose (q : ℕ) (b : ZMod q) :
    (weylZPow q b)ᵀ = weylZPow q b := by
  rw [weylZPow_def, Matrix.diagonal_transpose]

private lemma star_stdPrimitiveRoot_pow_mul (q : ℕ) (b i : ZMod q) :
    star (stdPrimitiveRoot q ^ (b.val * i.val)) = stdPrimitiveRoot q ^ ((-b).val * i.val) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [stdPrimitiveRoot_zero]
  · have : NeZero q := ⟨hq0⟩
    rw [star_pow, star_stdPrimitiveRoot]
    have hmul :
        stdPrimitiveRoot q ^ ((-b).val * i.val) * stdPrimitiveRoot q ^ (b.val * i.val) = 1 := by
      rw [mul_comm (-b).val i.val, mul_comm b.val i.val, pow_mul, pow_mul,
        ← TauCeti.pow_val_add (stdPrimitiveRoot_pow_i_pow_order q i), neg_add_cancel,
        ZMod.val_zero, pow_zero]
    rw [inv_pow]
    exact (eq_inv_of_mul_eq_one_left hmul).symm

/-- Entrywise complex conjugation sends `weylZPow q b` to `weylZPow q (-b)`. -/
theorem weylZPow_map_star (q : ℕ) (b : ZMod q) :
    (weylZPow q b).map star = weylZPow q (-b) := by
  ext i j
  simp only [Matrix.map_apply, weylZPow_apply]
  split_ifs with h
  · exact star_stdPrimitiveRoot_pow_mul q b i
  · exact star_zero ℂ

/-- Conjugate transpose of `weylZPow q b` equals `weylZPow q (-b)`. -/
@[simp]
theorem weylZPow_conjTranspose (q : ℕ) (b : ZMod q) :
    (weylZPow q b)ᴴ = weylZPow q (-b) := by
  rw [weylZPow_def, weylZPow_def, Matrix.diagonal_conjTranspose]
  congr 1
  ext i
  exact star_stdPrimitiveRoot_pow_mul q b i

/-- Multiplication law for generalized Weyl clock powers: `Z^b₁ * Z^b₂ = Z^(b₁ + b₂)`. -/
theorem weylZPow_mul (q : ℕ) [NeZero q] (b₁ b₂ : ZMod q) :
    weylZPow q b₁ * weylZPow q b₂ = weylZPow q (b₁ + b₂) := by
  rw [weylZPow_def, weylZPow_def, weylZPow_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  rw [mul_comm b₁.val i.val, mul_comm b₂.val i.val, mul_comm (b₁ + b₂).val i.val,
    pow_mul, pow_mul, pow_mul,
    TauCeti.pow_val_add (stdPrimitiveRoot_pow_i_pow_order q i)]

/-- Action of `weylZPow q b` on a standard basis vector: `Z^b |j⟩ = ζ^{b j} |j⟩`. -/
theorem weylZPow_mulVec_single (q : ℕ) [NeZero q] (b j : ZMod q) :
    weylZPow q b *ᵥ Pi.single j 1 = (stdPrimitiveRoot q ^ (b.val * j.val)) • Pi.single j 1 := by
  ext i
  rw [weylZPow_def, Matrix.mulVec_diagonal]
  by_cases hi : i = j <;> simp [hi]

/-- Every generalized Weyl clock power is unitary. -/
theorem weylZPow_mem_unitaryGroup (q : ℕ) [NeZero q] (b : ZMod q) :
    weylZPow q b ∈ Matrix.unitaryGroup (ZMod q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, weylZPow_conjTranspose,
    weylZPow_mul, add_neg_cancel, weylZPow_zero]

/-- Discrete Fourier orthogonality sum for `stdPrimitiveRoot q`:
`∑ k : ZMod q, stdPrimitiveRoot q ^ (k * a).val = if a = 0 then (q : ℂ) else 0`. -/
theorem sum_stdPrimitiveRoot_pow_val_mul (q : ℕ) [NeZero q] (a : ZMod q) :
    ∑ k : ZMod q, stdPrimitiveRoot q ^ (k * a).val = if a = 0 then (q : ℂ) else 0 := by
  classical
  simpa [AddChar.zmodChar_apply, ZMod.card] using
    AddChar.sum_mulShift a
      (AddChar.zmodChar_primitive_of_primitive_root q (isPrimitiveRoot_stdPrimitiveRoot q))

/-- Trace of `weylZPow q b` equals `q` at `b = 0` and `0` otherwise. -/
theorem weylZPow_trace (q : ℕ) [NeZero q] (b : ZMod q) :
    (weylZPow q b).trace = if b = 0 then (q : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, weylZPow_apply, ite_true]
  have hsum : ∀ i : ZMod q,
      stdPrimitiveRoot q ^ (b.val * i.val) = stdPrimitiveRoot q ^ (i * b).val := fun i ↦ by
    rw [mul_comm b.val i.val, ← stdPrimitiveRoot_pow_val_mul q i b]
  simp_rw [hsum]
  exact sum_stdPrimitiveRoot_pow_val_mul q b

/-- Generalized Weyl clock operator `Z = weylZPow q 1` on `ZMod q`. -/
def weylZ (q : ℕ) : Matrix (ZMod q) (ZMod q) ℂ := weylZPow q 1

/-- Definitional expansion of `weylZ`. -/
theorem weylZ_def (q : ℕ) : weylZ q = weylZPow q 1 := rfl

private lemma stdPrimitiveRoot_pow_one_val_mul (q : ℕ) (i : ZMod q) :
    stdPrimitiveRoot q ^ ((1 : ZMod q).val * i.val) = stdPrimitiveRoot q ^ i.val := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have : NeZero q := ⟨hq0⟩
    rw [mul_comm, pow_mul, TauCeti.pow_val_one (stdPrimitiveRoot_pow_i_pow_order q i)]

/-- Entrywise evaluation of `weylZ`. -/
@[simp, grind =]
theorem weylZ_apply (q : ℕ) (i j : ZMod q) :
    weylZ q i j = if i = j then stdPrimitiveRoot q ^ i.val else 0 := by
  rw [weylZ_def, weylZPow_apply]
  split_ifs
  · exact stdPrimitiveRoot_pow_one_val_mul q i
  · rfl

/-- Diagonal representation of `weylZ q`. -/
theorem weylZ_eq_diagonal (q : ℕ) :
    weylZ q = Matrix.diagonal fun i ↦ stdPrimitiveRoot q ^ i.val := by
  ext i j; simp [Matrix.diagonal_apply]

/-- Transpose leaves `weylZ q` invariant. -/
theorem weylZ_transpose (q : ℕ) : (weylZ q)ᵀ = weylZ q := by
  rw [weylZ_def, weylZPow_transpose]

/-- Entrywise complex conjugation sends `weylZ q` to `weylZPow q (-1)`. -/
theorem weylZ_map_star (q : ℕ) : (weylZ q).map star = weylZPow q (-1) := by
  rw [weylZ_def, weylZPow_map_star]

/-- Conjugate transpose of `weylZ q` equals `weylZPow q (-1)`. -/
theorem weylZ_conjTranspose (q : ℕ) : (weylZ q)ᴴ = weylZPow q (-1) := by
  rw [weylZ_def, weylZPow_conjTranspose]

/-- The generalized Weyl clock `weylZ q` is unitary. -/
theorem weylZ_mem_unitaryGroup (q : ℕ) [NeZero q] :
    weylZ q ∈ Matrix.unitaryGroup (ZMod q) ℂ := by
  rw [weylZ_def]; exact weylZPow_mem_unitaryGroup q 1

/-- Trace of `weylZ q` is `1` when `q = 1` and `0` for `q ≥ 2`. -/
theorem weylZ_trace (q : ℕ) [NeZero q] :
    (weylZ q).trace = if q = 1 then 1 else 0 := by
  rw [weylZ_def, weylZPow_trace]; simp only [zmod_one_eq_zero_iff]; split_ifs with h <;> simp [h]

/-- Action of `weylZ q` on a standard basis vector: `Z|j⟩ = ζ^j |j⟩`. -/
theorem weylZ_mulVec_single (q : ℕ) [NeZero q] (j : ZMod q) :
    weylZ q *ᵥ Pi.single j 1 = (stdPrimitiveRoot q ^ j.val) • Pi.single j 1 := by
  rw [weylZ_def, weylZPow_mulVec_single, stdPrimitiveRoot_pow_one_val_mul]

/-- Natural powers of `weylZ q` recover `weylZPow q (k : ZMod q)`. -/
theorem weylZ_pow (q : ℕ) [NeZero q] (k : ℕ) :
    weylZ q ^ k = weylZPow q (k : ZMod q) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, weylZ_def, weylZPow_mul, Nat.cast_succ]

/-- Residue-indexed power `(weylZ q) ^ b.val = weylZPow q b`. -/
theorem weylZ_pow_val (q : ℕ) [NeZero q] (b : ZMod q) :
    weylZ q ^ b.val = weylZPow q b := by
  rw [weylZ_pow, ZMod.natCast_zmod_val]

/-- The generalized Weyl clock `weylZ q` has torsion `q`: `Z^q = 1`. -/
theorem weylZ_pow_order (q : ℕ) [NeZero q] : weylZ q ^ q = 1 := by
  rw [weylZ_pow, ZMod.natCast_self, weylZPow_zero]

/-- Weyl commutation relation: `Z^b X^a = ζ^{b a} X^a Z^b`. -/
theorem weylZPow_mul_weylXPow (q : ℕ) [NeZero q] (b a : ZMod q) :
    weylZPow q b * weylXPow q a =
      (stdPrimitiveRoot q ^ (b.val * a.val)) • (weylXPow q a * weylZPow q b) := by
  ext i j
  simp only [weylZPow_def]
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul, weylXPow_apply]
  split_ifs with h
  · subst h
    rw [mul_one, one_mul, pow_mul,
      TauCeti.pow_val_add (stdPrimitiveRoot_pow_i_pow_order q b), ← pow_mul, ← pow_mul,
      mul_comm b.val a.val, mul_comm b.val j.val, mul_comm]
  · simp

/-- Weyl commutation relation: `X^a Z^b = ζ^{-a b} Z^b X^a`. -/
theorem weylXPow_mul_weylZPow (q : ℕ) [NeZero q] (a b : ZMod q) :
    weylXPow q a * weylZPow q b =
      (stdPrimitiveRoot q ^ (a.val * b.val))⁻¹ • (weylZPow q b * weylXPow q a) := by
  rw [weylZPow_mul_weylXPow, mul_comm b.val a.val, smul_smul,
    inv_mul_cancel₀ (stdPrimitiveRoot_pow_ne_zero q (a.val * b.val)), one_smul]

/-- Fundamental Weyl generator commutation relation: `Z X = ζ X Z`. -/
theorem weylZ_mul_weylX (q : ℕ) [NeZero q] :
    weylZ q * weylX q = stdPrimitiveRoot q • (weylX q * weylZ q) := by
  rw [weylZ_def, weylX_def, weylZPow_mul_weylXPow, stdPrimitiveRoot_pow_one_val_mul,
    TauCeti.pow_val_one (isPrimitiveRoot_stdPrimitiveRoot q).pow_eq_one]

/-- Fundamental Weyl generator commutation relation: `X Z = ζ⁻¹ Z X`. -/
theorem weylX_mul_weylZ (q : ℕ) [NeZero q] :
    weylX q * weylZ q = (stdPrimitiveRoot q)⁻¹ • (weylZ q * weylX q) := by
  rw [weylZ_mul_weylX, smul_smul, inv_mul_cancel₀ (stdPrimitiveRoot_ne_zero q), one_smul]

end WeylOperators

/-! ### 2. Generalized Weyl–Pauli error basis -/

section WeylPauliBasis

/-- Generalized Weyl–Pauli operator `X^{p₁} Z^{p₂}` indexed by `p : ZMod q × ZMod q`. -/
def weylPauliMat (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) : Matrix (ZMod q) (ZMod q) ℂ :=
  weylXPow q p.1 * weylZPow q p.2

/-- Definitional expansion of `weylPauliMat`. -/
theorem weylPauliMat_def (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) :
    weylPauliMat q p = weylXPow q p.1 * weylZPow q p.2 := rfl

/-- Entrywise evaluation of `weylPauliMat`. -/
@[simp, grind =]
theorem weylPauliMat_apply (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) (i j : ZMod q) :
    weylPauliMat q p i j = if i = j + p.1 then stdPrimitiveRoot q ^ (p.2.val * j.val) else 0 := by
  rw [weylPauliMat_def, weylZPow_def, Matrix.mul_diagonal, weylXPow_apply]
  split_ifs with h
  · rw [one_mul]
  · rw [zero_mul]

/-- The `(0, 0)` Weyl–Pauli operator is the identity matrix. -/
@[simp]
theorem weylPauliMat_zero_zero (q : ℕ) [NeZero q] : weylPauliMat q (0, 0) = 1 := by
  rw [weylPauliMat_def, weylXPow_zero, weylZPow_zero, Matrix.one_mul]

/-- Evaluating `weylPauliMat` at `(a, 0)` yields `weylXPow q a`. -/
theorem weylPauliMat_fst_zero (q : ℕ) [NeZero q] (a : ZMod q) :
    weylPauliMat q (a, 0) = weylXPow q a := by
  rw [weylPauliMat_def, weylZPow_zero, Matrix.mul_one]

/-- Evaluating `weylPauliMat` at `(0, b)` yields `weylZPow q b`. -/
theorem weylPauliMat_zero_snd (q : ℕ) [NeZero q] (b : ZMod q) :
    weylPauliMat q (0, b) = weylZPow q b := by
  rw [weylPauliMat_def, weylXPow_zero, Matrix.one_mul]

/-- Every generalized Weyl–Pauli operator is unitary. -/
theorem weylPauliMat_mem_unitaryGroup (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) :
    weylPauliMat q p ∈ Matrix.unitaryGroup (ZMod q) ℂ := by
  rw [weylPauliMat_def]
  exact Submonoid.mul_mem _ (weylXPow_mem_unitaryGroup q p.1) (weylZPow_mem_unitaryGroup q p.2)

/-- Product law for generalized Weyl–Pauli operators:
`E_p E_r = ζ^{p₂ r₁} E_{p + r}`. -/
theorem weylPauliMat_mul (q : ℕ) [NeZero q] (p r : ZMod q × ZMod q) :
    weylPauliMat q p * weylPauliMat q r =
      (stdPrimitiveRoot q ^ (p.2.val * r.1.val)) • weylPauliMat q (p + r) := by
  rw [weylPauliMat_def, weylPauliMat_def, weylPauliMat_def]
  calc
    (weylXPow q p.1 * weylZPow q p.2) * (weylXPow q r.1 * weylZPow q r.2)
      = weylXPow q p.1 * ((weylZPow q p.2 * weylXPow q r.1) * weylZPow q r.2) := by
        simp only [Matrix.mul_assoc]
    _ = weylXPow q p.1 * (((stdPrimitiveRoot q ^ (p.2.val * r.1.val)) •
          (weylXPow q r.1 * weylZPow q p.2)) * weylZPow q r.2) := by
        rw [weylZPow_mul_weylXPow]
    _ = (stdPrimitiveRoot q ^ (p.2.val * r.1.val)) •
          ((weylXPow q p.1 * weylXPow q r.1) * (weylZPow q p.2 * weylZPow q r.2)) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (stdPrimitiveRoot q ^ (p.2.val * r.1.val)) •
          (weylXPow q (p + r).1 * weylZPow q (p + r).2) := by
        rw [weylXPow_mul, weylZPow_mul]; rfl

/-- Conjugate transpose of a generalized Weyl–Pauli operator:
`(E_p)ᴴ = ζ^{p₁ p₂} E_{-p}`. -/
theorem weylPauliMat_conjTranspose (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) :
    (weylPauliMat q p)ᴴ = (stdPrimitiveRoot q ^ (p.1.val * p.2.val)) • weylPauliMat q (-p) := by
  rw [weylPauliMat_def, Matrix.conjTranspose_mul, weylZPow_conjTranspose, weylXPow_conjTranspose,
    weylZPow_mul_weylXPow]
  change _ • weylPauliMat q (-p) = _
  congr 1
  rw [← stdPrimitiveRoot_pow_val_mul q (-p.2) (-p.1), neg_mul_neg, mul_comm p.2 p.1,
    stdPrimitiveRoot_pow_val_mul]

/-- Transpose of a generalized Weyl–Pauli operator:
`(E_p)ᵀ = (ζ^{p₁ p₂})⁻¹ E_{(-p₁, p₂)}`. -/
theorem weylPauliMat_transpose (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) :
    (weylPauliMat q p)ᵀ =
      (stdPrimitiveRoot q ^ (p.1.val * p.2.val))⁻¹ • weylPauliMat q (-p.1, p.2) := by
  rw [weylPauliMat_def, Matrix.transpose_mul, weylZPow_transpose, weylXPow_transpose,
    weylZPow_mul_weylXPow]
  change _ • weylPauliMat q (-p.1, p.2) = _
  congr 1
  refine eq_inv_of_mul_eq_one_left ?_
  rw [mul_comm p.1.val p.2.val, pow_mul, pow_mul,
    ← TauCeti.pow_val_add (stdPrimitiveRoot_pow_i_pow_order q p.2), neg_add_cancel,
    ZMod.val_zero, pow_zero]

/-- Entrywise complex conjugation of a generalized Weyl–Pauli operator:
`E_{(p₁, p₂)}.map star = E_{(p₁, -p₂)}`. -/
theorem weylPauliMat_map_star (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) :
    (weylPauliMat q p).map star = weylPauliMat q (p.1, -p.2) := by
  ext i j
  simp only [Matrix.map_apply, weylPauliMat_apply]
  split_ifs with h
  · exact star_stdPrimitiveRoot_pow_mul q p.2 j
  · exact star_zero ℂ

/-- Trace of a generalized Weyl–Pauli operator:
`Tr(E_p) = q` if `p = (0, 0)` and `0` otherwise. -/
theorem weylPauliMat_trace (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) :
    (weylPauliMat q p).trace = if p = (0, 0) then (q : ℂ) else 0 := by
  rcases p with ⟨a, b⟩
  by_cases ha : a = 0
  · subst ha
    rw [weylPauliMat_zero_snd, weylZPow_trace]
    simp
  · have htr : (weylPauliMat q (a, b)).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, weylPauliMat_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : i ≠ i + a := fun h ↦ ha (add_left_cancel (h.symm.trans (add_zero i).symm))
      simp [hne]
    rw [htr]
    simp [ha]

/-- Generalized Weyl–Pauli commutation phase `ζ^{p₂ r₁ - p₁ r₂}`. -/
def weylCommPhase (q : ℕ) (p r : ZMod q × ZMod q) : ℂ :=
  stdPrimitiveRoot q ^ ((p.2.val * r.1.val : ℤ) - (p.1.val * r.2.val : ℤ))

/-- Definitional expansion of `weylCommPhase`. -/
theorem weylCommPhase_def (q : ℕ) (p r : ZMod q × ZMod q) :
    weylCommPhase q p r =
      stdPrimitiveRoot q ^ ((p.2.val * r.1.val : ℤ) - (p.1.val * r.2.val : ℤ)) := rfl

/-- Pointwise evaluation of `weylCommPhase`. -/
@[simp, grind =]
theorem weylCommPhase_apply (q : ℕ) (p r : ZMod q × ZMod q) :
    weylCommPhase q p r =
      stdPrimitiveRoot q ^ ((p.2.val * r.1.val : ℤ) - (p.1.val * r.2.val : ℤ)) := rfl

/-- Product-inverse decomposition of `weylCommPhase`:
`weylCommPhase q p r = ζ^{p₂ r₁} * (ζ^{p₁ r₂})⁻¹`. -/
theorem weylCommPhase_eq_mul_inv (q : ℕ) (p r : ZMod q × ZMod q) :
    weylCommPhase q p r =
      stdPrimitiveRoot q ^ (p.2.val * r.1.val) * (stdPrimitiveRoot q ^ (p.1.val * r.2.val))⁻¹ := by
  rw [weylCommPhase_apply, zpow_sub₀ (stdPrimitiveRoot_ne_zero q), div_eq_mul_inv,
    ← Nat.cast_mul, ← Nat.cast_mul, zpow_natCast, zpow_natCast]

/-- Every `weylCommPhase q p r` is a `q`-th root of unity. -/
theorem weylCommPhase_pow (q : ℕ) (p r : ZMod q × ZMod q) :
    weylCommPhase q p r ^ q = 1 := by
  by_cases hq0 : q = 0
  · subst hq0
    simp
  · have : NeZero q := ⟨hq0⟩
    rw [weylCommPhase_apply, ← zpow_natCast, ← zpow_mul, mul_comm _ (q : ℤ), zpow_mul,
      zpow_natCast, (isPrimitiveRoot_stdPrimitiveRoot q).pow_eq_one, one_zpow]

/-- Residue-representative form of `weylCommPhase`:
`weylCommPhase q p r = stdPrimitiveRoot q ^ (p.2 * r.1 - p.1 * r.2).val`. -/
theorem weylCommPhase_eq_pow_val (q : ℕ) [NeZero q] (p r : ZMod q × ZMod q) :
    weylCommPhase q p r = stdPrimitiveRoot q ^ (p.2 * r.1 - p.1 * r.2).val := by
  rw [weylCommPhase_eq_mul_inv]
  have hζ := (isPrimitiveRoot_stdPrimitiveRoot q).pow_eq_one
  have hmul :
      stdPrimitiveRoot q ^ (p.2 * r.1 - p.1 * r.2).val * stdPrimitiveRoot q ^ (p.1.val * r.2.val) =
        stdPrimitiveRoot q ^ (p.2.val * r.1.val) := by
    rw [← stdPrimitiveRoot_pow_val_mul q p.1 r.2, ← TauCeti.pow_val_add hζ,
      sub_add_cancel, stdPrimitiveRoot_pow_val_mul]
  exact ((eq_mul_inv_iff_mul_eq₀ (stdPrimitiveRoot_pow_ne_zero q (p.1.val * r.2.val))).mpr
    hmul).symm

/-- Twisted commutation law for generalized Weyl–Pauli operators:
`E_p E_r = weylCommPhase q p r • (E_r E_p)`. -/
theorem weylPauliMat_comm_mul (q : ℕ) [NeZero q] (p r : ZMod q × ZMod q) :
    weylPauliMat q p * weylPauliMat q r =
      weylCommPhase q p r • (weylPauliMat q r * weylPauliMat q p) := by
  rw [weylPauliMat_mul, weylPauliMat_mul, add_comm r p, smul_smul, weylCommPhase_eq_mul_inv,
    mul_comm r.2.val p.1.val, mul_assoc,
    inv_mul_cancel₀ (stdPrimitiveRoot_pow_ne_zero q (p.1.val * r.2.val)), mul_one]

/-- For `[NeZero q]`, `weylPauliMat q` with distinguished index `(0, 0)` is a unitary basis on
`ZMod q`. -/
theorem isUnitaryBasis_weylPauliMat (q : ℕ) [NeZero q] :
    IsUnitaryBasis (weylPauliMat q) ((0 : ZMod q), (0 : ZMod q)) where
  nonempty_site := ⟨0⟩
  card_eq_sq := by rw [Fintype.card_prod, sq]
  op_idIdx := weylPauliMat_zero_zero q
  mem_unitaryGroup := weylPauliMat_mem_unitaryGroup q
  trace_conjTranspose_mul_ne p r hpr := by
    rw [weylPauliMat_conjTranspose, Matrix.smul_mul, weylPauliMat_mul, smul_smul,
      Matrix.trace_smul, smul_eq_mul, weylPauliMat_trace]
    have hne : -p + r ≠ (0, 0) := fun h ↦ hpr (neg_add_eq_zero.mp h)
    simp only [hne, ite_false, mul_zero]

/-- For `[NeZero q]`, `(weylPauliMat q, (0, 0), weylCommPhase q, q)` is a nice error basis on
`ZMod q`. -/
theorem isErrorBasis_weylPauliMat (q : ℕ) [NeZero q] :
    IsErrorBasis (weylPauliMat q) ((0 : ZMod q), (0 : ZMod q)) (weylCommPhase q) q where
  toIsUnitaryBasis := isUnitaryBasis_weylPauliMat q
  rootOrder_pos := NeZero.pos q
  comm_mul := weylPauliMat_comm_mul q
  commPhase_pow := weylCommPhase_pow q

/-- Adjoint-permutation index of `weylPauliMat q p` is `-p`. -/
@[simp]
theorem conjIdx_weylPauliMat (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) :
    (isErrorBasis_weylPauliMat q).conjIdx p = -p :=
  ((isErrorBasis_weylPauliMat q).eq_conjIdx_of_conjTranspose_eq_smul
    (weylPauliMat_conjTranspose q p)).symm

/-- Adjoint scalar of `weylPauliMat q p` is `stdPrimitiveRoot q ^ (p.1.val * p.2.val)`. -/
@[simp]
theorem conjScalar_weylPauliMat (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) :
    (isErrorBasis_weylPauliMat q).conjScalar p = stdPrimitiveRoot q ^ (p.1.val * p.2.val) := by
  have h1 := (isErrorBasis_weylPauliMat q).op_conjTranspose_eq_smul p
  rw [conjIdx_weylPauliMat, weylPauliMat_conjTranspose] at h1
  exact (eq_of_smul_eq_smul_of_mem_unitaryGroup ⟨0⟩ (weylPauliMat_mem_unitaryGroup q (-p)) h1).symm

/-- Character sum vanishing for `weylCommPhase q` at any non-identity index `p ≠ (0, 0)`. -/
theorem sum_weylCommPhase_eq_zero_of_ne (q : ℕ) [NeZero q] {p : ZMod q × ZMod q}
    (hp : p ≠ (0, 0)) :
    ∑ r : ZMod q × ZMod q, weylCommPhase q p r = 0 :=
  (isErrorBasis_weylPauliMat q).sum_commPhase_eq_zero_of_ne_idIdx hp

/-- Full character sum evaluation for `weylCommPhase q`:
`∑ r : ZMod q × ZMod q, weylCommPhase q p r = if p = (0, 0) then (q : ℂ) ^ 2 else 0`. -/
theorem sum_weylCommPhase (q : ℕ) [NeZero q] (p : ZMod q × ZMod q) :
    ∑ r : ZMod q × ZMod q, weylCommPhase q p r = if p = (0, 0) then (q : ℂ) ^ 2 else 0 := by
  by_cases hp : p = (0, 0)
  · subst hp
    simp only [weylCommPhase_apply, ZMod.val_zero, Nat.cast_zero, zero_mul, sub_self, zpow_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, mul_one,
      ite_true]
    push_cast
    ring
  · simp only [hp, ite_false]
    exact sum_weylCommPhase_eq_zero_of_ne q hp

end WeylPauliBasis

/-! ### 3. Hermitian single-qubit Pauli basis and `ZMod 2` bridge -/

section QubitPauliBasis

/-- Hermitian single-qubit Pauli basis `{I, X, Z, Y}` indexed by `Fin 2 × Fin 2`, built directly
from `pauliXMat`, `pauliZMat`, and `pauliYMat`. -/
def qubitPauliMat (p : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  match p with
  | (0, 0) => 1
  | (1, 0) => pauliXMat.map Complex.ofReal
  | (0, 1) => pauliZMat.map Complex.ofReal
  | (1, 1) => pauliYMat

/-- Definitional expansion of `qubitPauliMat`. -/
theorem qubitPauliMat_def (p : Fin 2 × Fin 2) :
    qubitPauliMat p = match p with
      | (0, 0) => 1
      | (1, 0) => pauliXMat.map Complex.ofReal
      | (0, 1) => pauliZMat.map Complex.ofReal
      | (1, 1) => pauliYMat := rfl

/-- Evaluation of `qubitPauliMat` at `(0, 0)` as the identity matrix `1`. -/
@[simp, grind =]
theorem qubitPauliMat_zero_zero : qubitPauliMat (0, 0) = 1 := rfl

/-- Evaluation of `qubitPauliMat` at `(1, 0)` as the complexified Pauli-`X` matrix. -/
@[simp, grind =]
theorem qubitPauliMat_one_zero : qubitPauliMat (1, 0) = pauliXMat.map Complex.ofReal := rfl

/-- Evaluation of `qubitPauliMat` at `(0, 1)` as the complexified Pauli-`Z` matrix. -/
@[simp, grind =]
theorem qubitPauliMat_zero_one : qubitPauliMat (0, 1) = pauliZMat.map Complex.ofReal := rfl

/-- Evaluation of `qubitPauliMat` at `(1, 1)` as the Pauli-`Y` matrix. -/
@[simp, grind =]
theorem qubitPauliMat_one_one : qubitPauliMat (1, 1) = pauliYMat := rfl

private lemma isHermitian_map_ofReal {α : Type*} {M : Matrix α α ℝ} (hM : M.IsHermitian) :
    (M.map Complex.ofReal).IsHermitian := by
  ext i j
  have hij := congr_fun₂ hM i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial] at hij ⊢
  simpa [Complex.conj_ofReal] using congrArg Complex.ofReal hij

private lemma transpose_map_ofReal {α : Type*} (M : Matrix α α ℝ) :
    (M.map Complex.ofReal)ᵀ = Mᵀ.map Complex.ofReal := by
  ext i j
  rfl

/-- Every matrix in the single-qubit Pauli basis `qubitPauliMat` is Hermitian. -/
theorem qubitPauliMat_isHermitian (p : Fin 2 × Fin 2) : (qubitPauliMat p).IsHermitian := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · exact Matrix.isHermitian_one
  · exact isHermitian_map_ofReal pauliZMat_isHermitian
  · exact isHermitian_map_ofReal pauliXMat_isHermitian
  · exact pauliYMat_isHermitian

/-- Every matrix in `qubitPauliMat` equals its conjugate transpose. -/
@[simp]
theorem qubitPauliMat_conjTranspose (p : Fin 2 × Fin 2) :
    (qubitPauliMat p)ᴴ = qubitPauliMat p :=
  qubitPauliMat_isHermitian p

/-- Every matrix in `qubitPauliMat` is involutive: `σ_p ^ 2 = 1`. -/
@[simp]
theorem qubitPauliMat_mul_self (p : Fin 2 × Fin 2) :
    qubitPauliMat p * qubitPauliMat p = 1 := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · simp
  · change qubitPauliMat (0, 1) * qubitPauliMat (0, 1) = 1
    rw [qubitPauliMat_zero_one, show pauliZMat.map Complex.ofReal =
      pauliZMat.map Complex.ofRealHom from rfl, ← Matrix.map_mul, pauliZMat_mul_self]
    simp
  · change qubitPauliMat (1, 0) * qubitPauliMat (1, 0) = 1
    rw [qubitPauliMat_one_zero, show pauliXMat.map Complex.ofReal =
      pauliXMat.map Complex.ofRealHom from rfl, ← Matrix.map_mul, pauliXMat_mul_self]
    simp
  · simp

/-- Every matrix in `qubitPauliMat` is unitary. -/
theorem qubitPauliMat_mem_unitaryGroup (p : Fin 2 × Fin 2) :
    qubitPauliMat p ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, qubitPauliMat_conjTranspose,
    qubitPauliMat_mul_self]

/-- Transpose of `qubitPauliMat p` negates at `(1, 1)` (Pauli `Y`) and fixes all other indices. -/
theorem qubitPauliMat_transpose (p : Fin 2 × Fin 2) :
    (qubitPauliMat p)ᵀ = if p = (1, 1) then -qubitPauliMat p else qubitPauliMat p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · simp
  · simp [transpose_map_ofReal]
  · simp [transpose_map_ofReal]
  · simp

/-- Entrywise complex conjugation of `qubitPauliMat p` negates at `(1, 1)` and fixes all others. -/
theorem qubitPauliMat_map_star (p : Fin 2 × Fin 2) :
    (qubitPauliMat p).map star = if p = (1, 1) then -qubitPauliMat p else qubitPauliMat p := by
  rw [← Matrix.conjTranspose_transpose, qubitPauliMat_conjTranspose, qubitPauliMat_transpose]

/-- Trace of `qubitPauliMat p` equals `2` at `(0, 0)` and `0` otherwise. -/
theorem qubitPauliMat_trace (p : Fin 2 × Fin 2) :
    (qubitPauliMat p).trace = if p = (0, 0) then 2 else 0 := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [Matrix.trace, Fin.sum_univ_two]

/-- Determinant of `qubitPauliMat p` equals `1` at `(0, 0)` and `-1` otherwise. -/
theorem qubitPauliMat_det (p : Fin 2 × Fin 2) :
    (qubitPauliMat p).det = if p = (0, 0) then 1 else -1 := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [Matrix.det_fin_two]

/-- Phase factor `if p = (1, 1) then Complex.I else 1` converting `pauliFinTwoOp` into the
Hermitian single-qubit Pauli basis `qubitPauliMat`. -/
def qubitPhase (p : Fin 2 × Fin 2) : ℂ :=
  if p = (1, 1) then Complex.I else 1

/-- Definitional expansion of `qubitPhase`. -/
theorem qubitPhase_def (p : Fin 2 × Fin 2) :
    qubitPhase p = if p = (1, 1) then Complex.I else 1 := rfl

/-- Pointwise evaluation of `qubitPhase`. -/
@[simp, grind =]
theorem qubitPhase_apply (p : Fin 2 × Fin 2) :
    qubitPhase p = if p = (1, 1) then Complex.I else 1 := rfl

/-- Exact phase bridge between `pauliFinTwoOp` and `qubitPauliMat`:
`qubitPhase p • pauliFinTwoOp p = qubitPauliMat p`. -/
theorem qubitPhase_smul_pauliFinTwoOp (p : Fin 2 × Fin 2) :
    qubitPhase p • pauliFinTwoOp p = qubitPauliMat p := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliFinTwoOp_def])

/-- The Hermitian single-qubit Pauli matrices `qubitPauliMat` form a unitary basis on `Fin 2`. -/
theorem isUnitaryBasis_qubitPauliMat :
    IsUnitaryBasis qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) where
  nonempty_site := ⟨0⟩
  card_eq_sq := by simp
  op_idIdx := qubitPauliMat_zero_zero
  mem_unitaryGroup := qubitPauliMat_mem_unitaryGroup
  trace_conjTranspose_mul_ne p q hpq := by
    rw [← qubitPhase_smul_pauliFinTwoOp p, ← qubitPhase_smul_pauliFinTwoOp q,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      isUnitaryBasis_pauliFinTwo.trace_conjTranspose_mul_ne hpq, mul_zero, mul_zero]

/-- The Hermitian single-qubit Pauli matrices `qubitPauliMat` form a nice error basis of order `2`
on `Fin 2` with commutation phase `pauliFinTwoCommPhase`. -/
theorem isErrorBasis_qubitPauliMat :
    IsErrorBasis qubitPauliMat ((0 : Fin 2), (0 : Fin 2)) pauliFinTwoCommPhase 2 where
  toIsUnitaryBasis := isUnitaryBasis_qubitPauliMat
  rootOrder_pos := by decide
  comm_mul p q := by
    rw [← qubitPhase_smul_pauliFinTwoOp p, ← qubitPhase_smul_pauliFinTwoOp q, Matrix.smul_mul,
      Matrix.mul_smul, isErrorBasis_pauliFinTwo.comm_mul p q]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  commPhase_pow := isErrorBasis_pauliFinTwo.commPhase_pow

/-- Since every `qubitPauliMat p` is Hermitian, its adjoint-permutation index is `p` itself. -/
@[simp]
theorem conjIdx_qubitPauliMat (p : Fin 2 × Fin 2) :
    isErrorBasis_qubitPauliMat.conjIdx p = p :=
  (isErrorBasis_qubitPauliMat.eq_conjIdx_of_conjTranspose_eq_smul (c := 1)
    (by rw [qubitPauliMat_conjTranspose, one_smul])).symm

/-- Since every `qubitPauliMat p` is Hermitian, its adjoint scalar is `1`. -/
@[simp]
theorem conjScalar_qubitPauliMat (p : Fin 2 × Fin 2) :
    isErrorBasis_qubitPauliMat.conjScalar p = 1 := by
  have h1 := isErrorBasis_qubitPauliMat.op_conjTranspose_eq_smul p
  rw [conjIdx_qubitPauliMat, qubitPauliMat_conjTranspose] at h1
  conv_lhs at h1 => rw [← one_smul ℂ (qubitPauliMat p)]
  exact (eq_of_smul_eq_smul_of_mem_unitaryGroup ⟨0⟩ (qubitPauliMat_mem_unitaryGroup p) h1).symm

/-- Canonical equivalence between `Fin 2` and `ZMod 2`. -/
def finTwoEquivZModTwo : Fin 2 ≃ ZMod 2 := (ZMod.finEquiv 2).toEquiv

/-- Definitional expansion of `finTwoEquivZModTwo`. -/
theorem finTwoEquivZModTwo_def : finTwoEquivZModTwo = (ZMod.finEquiv 2).toEquiv := rfl

/-- Evaluation of `finTwoEquivZModTwo` as the natural cast into `ZMod 2`. -/
@[simp, grind =]
theorem finTwoEquivZModTwo_apply (i : Fin 2) :
    finTwoEquivZModTwo i = ((i : ℕ) : ZMod 2) := by
  fin_cases i <;> rfl

/-- Evaluating `finTwoEquivZModTwo` at `0` gives `0 : ZMod 2`. -/
theorem finTwoEquivZModTwo_zero : finTwoEquivZModTwo 0 = 0 := by simp

/-- Evaluating `finTwoEquivZModTwo` at `1` gives `1 : ZMod 2`. -/
theorem finTwoEquivZModTwo_one : finTwoEquivZModTwo 1 = 1 := by simp

/-- Evaluating `finTwoEquivZModTwo.symm` at `0` gives `0 : Fin 2`. -/
theorem finTwoEquivZModTwo_symm_zero : finTwoEquivZModTwo.symm 0 = 0 := by
  rw [Equiv.symm_apply_eq, finTwoEquivZModTwo_zero]

/-- Evaluating `finTwoEquivZModTwo.symm` at `1` gives `1 : Fin 2`. -/
theorem finTwoEquivZModTwo_symm_one : finTwoEquivZModTwo.symm 1 = 1 := by
  rw [Equiv.symm_apply_eq, finTwoEquivZModTwo_one]

/-- The standard primitive `2`-nd root of unity `stdPrimitiveRoot 2` equals `-1`. -/
theorem stdPrimitiveRoot_two : stdPrimitiveRoot 2 = -1 := by
  rw [stdPrimitiveRoot_def]
  have harg : (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

/-- Reindexing `weylPauliMat 2` along `finTwoEquivZModTwo` yields `pauliFinTwoOp` identically. -/
theorem reindexOp_weylPauliMat_two :
    reindexOp finTwoEquivZModTwo.symm
        (Equiv.prodCongr finTwoEquivZModTwo.symm finTwoEquivZModTwo.symm)
        (weylPauliMat 2) =
      pauliFinTwoOp := by
  funext p
  ext i j
  simp only [reindexOp_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_symm,
    weylPauliMat_apply, stdPrimitiveRoot_two, pauliFinTwoOp_def]
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [ZMod.val_zero, ZMod.val_one, show (1 : ZMod 2) + 1 = 0 from rfl,
      show (0 : ZMod 2) ≠ 1 from by decide, show (1 : ZMod 2) ≠ 0 from by decide]

/-- Reindexing `weylCommPhase 2` along `finTwoEquivZModTwo` yields `pauliFinTwoCommPhase`. -/
theorem reindexCommPhase_weylCommPhase_two :
    reindexCommPhase (Equiv.prodCongr finTwoEquivZModTwo.symm finTwoEquivZModTwo.symm)
        (weylCommPhase 2) =
      pauliFinTwoCommPhase := by
  funext p q
  simp only [reindexCommPhase_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_symm,
    weylCommPhase_apply, stdPrimitiveRoot_two, pauliFinTwoCommPhase_apply]
  rcases p with ⟨a₁, b₁⟩
  rcases q with ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [ZMod.val_zero, ZMod.val_one]

end QubitPauliBasis

/-! ### 4. Concrete `q = 2` and `q = 3` separation witnesses -/

section ConcreteWitnesses

/-- At `q = 2`, the Weyl shift `weylX 2` is Hermitian. -/
theorem weylX_two_isHermitian : (weylX 2).IsHermitian := by
  rw [Matrix.IsHermitian, weylX_conjTranspose, weylX_def]; congr 1

/-- At `q = 2`, the Weyl clock `weylZ 2` is Hermitian. -/
theorem weylZ_two_isHermitian : (weylZ 2).IsHermitian := by
  rw [Matrix.IsHermitian, weylZ_conjTranspose, weylZ_def]; congr 1

/-- At `q = 2`, `weylX 2` and `weylZ 2` anticommute: `X Z = -(Z X)`. -/
theorem weylX_two_mul_weylZ_two : weylX 2 * weylZ 2 = -(weylZ 2 * weylX 2) := by
  rw [weylX_mul_weylZ, stdPrimitiveRoot_two, inv_neg, inv_one, neg_one_smul]

/-- At `q = 2`, `weylX 2` and `weylZ 2` do not commute. -/
theorem weylX_two_mul_weylZ_two_ne : weylX 2 * weylZ 2 ≠ weylZ 2 * weylX 2 := by
  intro h
  have hneg : weylX 2 * weylZ 2 = -(weylX 2 * weylZ 2) := by
    calc weylX 2 * weylZ 2 = -(weylZ 2 * weylX 2) := weylX_two_mul_weylZ_two
      _ = -(weylX 2 * weylZ 2) := by rw [h]
  have hM : (weylX 2 * weylZ 2) * (weylX 2 * weylZ 2)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp
      (Submonoid.mul_mem _ (weylX_mem_unitaryGroup 2) (weylZ_mem_unitaryGroup 2))
  have h1 : (1 : Matrix (ZMod 2) (ZMod 2) ℂ) = -1 := by
    calc (1 : Matrix (ZMod 2) (ZMod 2) ℂ)
        = (weylX 2 * weylZ 2) * (weylX 2 * weylZ 2)ᴴ := hM.symm
      _ = (-(weylX 2 * weylZ 2)) * (weylX 2 * weylZ 2)ᴴ := by nth_rw 1 [hneg]
      _ = -((weylX 2 * weylZ 2) * (weylX 2 * weylZ 2)ᴴ) := neg_mul _ _
      _ = -1 := by rw [hM]
  have h00 := congr_fun₂ h1 0 0
  simp only [Matrix.one_apply_eq, Matrix.neg_apply] at h00
  norm_num at h00

/-- At `q = 3`, `weylX 3` and `weylZ 3` do not commute. -/
theorem weylX_three_mul_weylZ_three_ne : weylX 3 * weylZ 3 ≠ weylZ 3 * weylX 3 := by
  intro h
  have h1 : stdPrimitiveRoot 3 • (weylX 3 * weylZ 3) = weylX 3 * weylZ 3 := by
    rw [← weylZ_mul_weylX, h]
  have hζ : stdPrimitiveRoot 3 = 1 := by
    conv_rhs at h1 => rw [← one_smul ℂ (weylX 3 * weylZ 3)]
    exact eq_of_smul_eq_smul_of_mem_unitaryGroup ⟨0⟩
      (Submonoid.mul_mem _ (weylX_mem_unitaryGroup 3) (weylZ_mem_unitaryGroup 3)) h1
  exact stdPrimitiveRoot_ne_one (by decide : 1 < 3) hζ

/-- At `q = 3`, the Weyl shift `weylX 3` is not Hermitian (unlike `weylX 2`). -/
theorem not_isHermitian_weylX_three : ¬ (weylX 3).IsHermitian := by
  intro h
  rw [Matrix.IsHermitian, weylX_conjTranspose, weylX_def] at h
  have h10 := congr_fun₂ h 1 0
  simp only [weylXPow_apply, zero_add, ite_true] at h10
  exact zero_ne_one h10

/-- At `q = 3`, the Weyl clock `weylZ 3` is not Hermitian (unlike `weylZ 2`). -/
theorem not_isHermitian_weylZ_three : ¬ (weylZ 3).IsHermitian := by
  intro h
  have h11 := congr_fun₂ h 1 1
  simp only [Matrix.conjTranspose_apply, weylZ_apply, ite_true, ZMod.val_one] at h11
  rw [pow_one, star_stdPrimitiveRoot] at h11
  have hζ2 : stdPrimitiveRoot 3 ^ 2 = 1 := by
    rw [sq]
    nth_rw 1 [← h11]
    exact inv_mul_cancel₀ (stdPrimitiveRoot_ne_zero 3)
  have h3 : (3 : ℕ) ∣ 2 := (isPrimitiveRoot_stdPrimitiveRoot 3).dvd_of_pow_eq_one 2 hζ2
  omega

/-- Entrywise complex conjugation of `weylPauliMat 3 (1, 1)` equals `weylPauliMat 3 (1, 2)`. -/
theorem weylPauliMat_three_one_one_map_star :
    (weylPauliMat 3 (1, 1)).map star = weylPauliMat 3 (1, 2) := by
  rw [weylPauliMat_map_star]
  rfl

/-- Entrywise complex conjugation of `weylPauliMat 3 (1, 1)` is distinct from
`weylPauliMat 3 (1, 1)`. -/
theorem weylPauliMat_three_one_one_map_star_ne :
    (weylPauliMat 3 (1, 1)).map star ≠ weylPauliMat 3 (1, 1) := by
  rw [weylPauliMat_three_one_one_map_star]
  exact (isUnitaryBasis_weylPauliMat 3).op_injective.ne (by decide)

/-- At `q = 3`, the adjoint-permutation index of `weylPauliMat 3 (1, 1)` is `(2, 2)`. -/
theorem conjIdx_weylPauliMat_three_one_one :
    (isErrorBasis_weylPauliMat 3).conjIdx (1, 1) = (2, 2) := by
  rw [conjIdx_weylPauliMat]
  decide

end ConcreteWitnesses

end QuantumInformation
