module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Cayley Transform and O'Dorney's Signature-Matrix Bound

This module develops the real Cayley transform `(1 - A) * (1 + A)⁻¹` on skew-symmetric and
orthogonal matrices and proves O'Dorney's signature-matrix Cayley bound theorem, all under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Skew-symmetric matrices**: `Matrix.IsSkewSymm` (`Aᵀ = -A`), closure under negation, addition,
   subtraction, and scalar multiplication, vanishing of diagonal entries `A i i = 0`, and vanishing
   of the quadratic form `x ⬝ᵥ (A *ᵥ x) = 0` in the absence of `2`-torsion.
2. **Signature matrices**: `Matrix.IsSignature` (diagonal matrices with diagonal entries in
   `{1, -1}`), construction `Matrix.signatureOfSigns` from boolean sign assignments `ε : n → Bool`,
   orthogonality (`Zᵀ = Z`, `Z * Z = 1`, `Z.det ^ 2 = 1`), and enumeration
   `Matrix.card_posDetSignatureSigns` showing `(posDetSignatureSigns n).card = 2 ^ (|n| - 1)` when
   `Nonempty n`.
3. **Real Cayley transform (Eves, 1966)**: `Matrix.realCayley`, invertibility of `1 + A` and `1 - A`
   for real skew-symmetric `A`, orthogonality `Matrix.IsSkewSymm.realCayley_mem_orthogonalGroup`,
   involutivity `Matrix.IsSkewSymm.realCayley_realCayley`, and the converse
   `Matrix.isSkewSymm_realCayley_of_mem_orthogonalGroup` for orthogonal matrices `S` with
   `IsUnit (1 + S).det`.
4. **Determinant `-1` orthogonal matrices**:
   `Matrix.det_one_add_eq_zero_of_mem_orthogonalGroup_of_det_eq_neg_one` showing `(1 + S).det = 0`
   when `S ∈ orthogonalGroup n ℝ` has `S.det = -1`, together with
   `Matrix.det_mul_orthogonalDiagonalReflection_eq_one` showing multiplication by a diagonal
   reflection restores determinant `1`.
5. **O'Dorney's signature-matrix Cayley bound (O'Dorney, 2014)**:
   `Matrix.exists_signature_realCayley_abs_le_one`, proving that every real orthogonal matrix `S`
   admits a signature matrix `Z` and a skew-symmetric matrix `A` such that `S * Z = realCayley A`,
   `|A i j| ≤ 1` for all `i, j`, and `(S * Z).det = 1` whenever `Nonempty n`.

## Main declarations

* `Matrix.IsSkewSymm`, `Matrix.isSkewSymm_def`, `Matrix.IsSkewSymm.diag_eq_zero`,
  `Matrix.IsSkewSymm.dotProduct_mulVec_self`
* `Matrix.IsSignature`, `Matrix.signatureOfSigns`, `Matrix.IsSignature.mem_orthogonalGroup`,
  `Matrix.posDetSignatureSigns`, `Matrix.card_posDetSignatureSigns`
* `Matrix.realCayley`, `Matrix.IsSkewSymm.isUnit_det_one_add`,
  `Matrix.IsSkewSymm.realCayley_mem_orthogonalGroup`, `Matrix.IsSkewSymm.realCayley_realCayley`,
  `Matrix.isSkewSymm_realCayley_of_mem_orthogonalGroup`
* `Matrix.det_one_add_eq_zero_of_mem_orthogonalGroup_of_det_eq_neg_one`,
  `Matrix.det_mul_orthogonalDiagonalReflection_eq_one`
* `Matrix.exists_signature_realCayley_abs_le_one`

## References

* Hank Flury, Jan Hannig, Richard Smith, *Constrained Fiducial Inference for Gaussian Models*,
  arXiv:2602.11080 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Section 1: Skew-Symmetric Matrices -/

section SkewSymm

/-- A square matrix `A` is skew-symmetric if `Aᵀ = -A`. -/
@[expose] def IsSkewSymm {n R : Type*} [Neg R] (A : Matrix n n R) : Prop :=
  Aᵀ = -A

/-- Unfolding of `Matrix.IsSkewSymm`. -/
theorem isSkewSymm_def {n R : Type*} [Neg R] (A : Matrix n n R) :
    A.IsSkewSymm ↔ Aᵀ = -A :=
  Iff.rfl

/-- Entrywise characterization of `Matrix.IsSkewSymm`. -/
theorem IsSkewSymm.ext_iff {n R : Type*} [Neg R] {A : Matrix n n R} :
    A.IsSkewSymm ↔ ∀ i j, A j i = -A i j :=
  ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ Matrix.ext fun i j ↦ h i j⟩

/-- Entrywise constructor for `Matrix.IsSkewSymm`. -/
theorem IsSkewSymm.ext {n R : Type*} [Neg R] {A : Matrix n n R}
    (h : ∀ i j, A j i = -A i j) : A.IsSkewSymm :=
  Matrix.ext h

/-- Entrywise transposition identity for a skew-symmetric matrix. -/
theorem IsSkewSymm.apply {n R : Type*} [Neg R] {A : Matrix n n R}
    (hA : A.IsSkewSymm) (i j : n) : A j i = -A i j :=
  IsSkewSymm.ext_iff.1 hA i j

/-- Transpose identity `Aᵀ = -A` for a skew-symmetric matrix. -/
theorem IsSkewSymm.transpose_eq {n R : Type*} [Neg R] {A : Matrix n n R}
    (hA : A.IsSkewSymm) : Aᵀ = -A :=
  hA

@[simp]
theorem isSkewSymm_zero {n R : Type*} [AddGroup R] :
    (0 : Matrix n n R).IsSkewSymm := by
  rw [isSkewSymm_def, transpose_zero, neg_zero]

@[simp]
theorem IsSkewSymm.neg {n R : Type*} [AddGroup R] {A : Matrix n n R}
    (hA : A.IsSkewSymm) : (-A).IsSkewSymm := by
  rw [isSkewSymm_def, transpose_neg, hA.transpose_eq]

@[simp]
theorem isSkewSymm_neg_iff {n R : Type*} [AddGroup R] (A : Matrix n n R) :
    (-A).IsSkewSymm ↔ A.IsSkewSymm := by
  refine ⟨fun h ↦ ?_, IsSkewSymm.neg⟩
  rw [← neg_neg A]
  exact h.neg

@[simp]
theorem IsSkewSymm.add {n R : Type*} [AddCommGroup R] {A B : Matrix n n R}
    (hA : A.IsSkewSymm) (hB : B.IsSkewSymm) : (A + B).IsSkewSymm := by
  rw [isSkewSymm_def, transpose_add, hA.transpose_eq, hB.transpose_eq, neg_add]

@[simp]
theorem IsSkewSymm.sub {n R : Type*} [AddCommGroup R] {A B : Matrix n n R}
    (hA : A.IsSkewSymm) (hB : B.IsSkewSymm) : (A - B).IsSkewSymm := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

@[simp]
theorem IsSkewSymm.smul {n R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {c : R} {A : Matrix n n M} (hA : A.IsSkewSymm) : (c • A).IsSkewSymm := by
  rw [isSkewSymm_def, transpose_smul, hA.transpose_eq, smul_neg]

/-- Diagonal entries of a skew-symmetric matrix vanish when multiplication by `2` is regular. -/
theorem IsSkewSymm.diag_eq_zero {n R : Type*} [Ring R] (h2 : IsSMulRegular R (2 : R))
    {A : Matrix n n R} (hA : A.IsSkewSymm) (i : n) : A i i = 0 := by
  have h : A i i = -A i i := hA.apply i i
  apply h2
  change (2 : R) * A i i = (2 : R) * 0
  rw [mul_zero, two_mul]
  nth_rw 2 [h]
  exact add_neg_cancel (A i i)

/-- Diagonal entries of a real skew-symmetric matrix vanish. -/
theorem IsSkewSymm.diag_eq_zero_real {n : Type*} {A : Matrix n n ℝ}
    (hA : A.IsSkewSymm) (i : n) : A i i = 0 :=
  hA.diag_eq_zero (fun _ _ h ↦ mul_left_cancel₀ two_ne_zero h) i

/-- The quadratic form `x ⬝ᵥ (A *ᵥ x)` of a skew-symmetric matrix vanishes when `2` is regular. -/
theorem IsSkewSymm.dotProduct_mulVec_self {n R : Type*} [Fintype n] [CommRing R]
    (h2 : IsSMulRegular R (2 : R)) {A : Matrix n n R} (hA : A.IsSkewSymm) (x : n → R) :
    x ⬝ᵥ (A *ᵥ x) = 0 := by
  have h1 : x ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ x) ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have h2' : (Aᵀ *ᵥ x) ⬝ᵥ x = -(x ⬝ᵥ (A *ᵥ x)) := by
    rw [hA.transpose_eq, neg_mulVec, neg_dotProduct, dotProduct_comm]
  have h3 : x ⬝ᵥ (A *ᵥ x) = -(x ⬝ᵥ (A *ᵥ x)) := h1.trans h2'
  apply h2
  change (2 : R) * (x ⬝ᵥ (A *ᵥ x)) = (2 : R) * 0
  rw [mul_zero, two_mul]
  nth_rw 2 [h3]
  exact add_neg_cancel _

/-- The quadratic form `x ⬝ᵥ (A *ᵥ x)` of a real skew-symmetric matrix vanishes. -/
theorem IsSkewSymm.dotProduct_mulVec_self_real {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSkewSymm) (x : n → ℝ) : x ⬝ᵥ (A *ᵥ x) = 0 :=
  hA.dotProduct_mulVec_self (fun _ _ h ↦ mul_left_cancel₀ two_ne_zero h) x

end SkewSymm

/-! ### Section 2: Signature Matrices -/

section Signature

/-- A square matrix `Z` is a signature matrix if it is diagonal with diagonal entries in
`{1, -1}`. -/
@[expose] def IsSignature {n R : Type*} [Zero R] [One R] [Neg R] (Z : Matrix n n R) : Prop :=
  Z.IsDiag ∧ ∀ i, Z i i = 1 ∨ Z i i = -1

/-- Unfolding of `Matrix.IsSignature`. -/
theorem isSignature_def {n R : Type*} [Zero R] [One R] [Neg R] (Z : Matrix n n R) :
    Z.IsSignature ↔ Z.IsDiag ∧ ∀ i, Z i i = 1 ∨ Z i i = -1 :=
  Iff.rfl

/-- A signature matrix is diagonal. -/
theorem IsSignature.isDiag {n R : Type*} [Zero R] [One R] [Neg R] {Z : Matrix n n R}
    (hZ : Z.IsSignature) : Z.IsDiag :=
  hZ.1

/-- Each diagonal entry of a signature matrix equals `1` or `-1`. -/
theorem IsSignature.diag_eq_one_or_neg_one {n R : Type*} [Zero R] [One R] [Neg R]
    {Z : Matrix n n R} (hZ : Z.IsSignature) (i : n) : Z i i = 1 ∨ Z i i = -1 :=
  hZ.2 i

/-- Off-diagonal entries of a signature matrix vanish. -/
theorem IsSignature.apply_ne {n R : Type*} [Zero R] [One R] [Neg R] {Z : Matrix n n R}
    (hZ : Z.IsSignature) {i j : n} (hij : i ≠ j) : Z i j = 0 :=
  hZ.1 hij

/-- Each diagonal entry of a signature matrix squares to `1`. -/
theorem IsSignature.diag_sq {n R : Type*} [Ring R] {Z : Matrix n n R}
    (hZ : Z.IsSignature) (i : n) : Z i i ^ 2 = 1 := by
  rcases hZ.2 i with h | h <;> simp [h]

/-- A signature matrix is symmetric (`Zᵀ = Z`). -/
theorem IsSignature.transpose_eq {n R : Type*} [Zero R] [One R] [Neg R] {Z : Matrix n n R}
    (hZ : Z.IsSignature) : Zᵀ = Z :=
  hZ.1.isSymm.eq

@[simp]
theorem isSignature_one {n R : Type*} [DecidableEq n] [Zero R] [One R] [Neg R] :
    (1 : Matrix n n R).IsSignature :=
  ⟨isDiag_one, fun i ↦ Or.inl (one_apply_eq i)⟩

/-- A signature matrix is involutive (`Z * Z = 1`). -/
theorem IsSignature.mul_self {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {Z : Matrix n n R} (hZ : Z.IsSignature) : Z * Z = 1 := by
  rw [← hZ.1.diagonal_diag, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  simpa [sq] using hZ.diag_sq i

/-- The square of a signature matrix is the identity (`Z ^ 2 = 1`). -/
theorem IsSignature.sq_eq_one {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {Z : Matrix n n R} (hZ : Z.IsSignature) : Z ^ 2 = 1 := by
  rw [sq]
  exact hZ.mul_self

/-- The determinant of a signature matrix satisfies `Z.det ^ 2 = 1`. -/
theorem IsSignature.det_sq_eq_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {Z : Matrix n n R} (hZ : Z.IsSignature) : Z.det ^ 2 = 1 := by
  rw [← det_pow, hZ.sq_eq_one, det_one]

/-- The determinant of a signature matrix is a unit. -/
theorem IsSignature.isUnit_det {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {Z : Matrix n n R} (hZ : Z.IsSignature) : IsUnit Z.det :=
  isUnit_det_of_left_inverse hZ.mul_self

/-- Every signature matrix lies in the orthogonal group. -/
theorem IsSignature.mem_orthogonalGroup {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {Z : Matrix n n R} (hZ : Z.IsSignature) : Z ∈ orthogonalGroup n R := by
  rw [mem_orthogonalGroup_iff, hZ.transpose_eq]
  exact hZ.mul_self

/-- The signature matrix associated to a boolean sign assignment `ε : n → Bool`, with diagonal
entry `1` if `ε i = true` and `-1` if `ε i = false`. -/
@[expose] def signatureOfSigns {n R : Type*} [DecidableEq n] [Zero R] [One R] [Neg R]
    (ε : n → Bool) : Matrix n n R :=
  diagonal fun i ↦ if ε i then 1 else -1

/-- Unfolding of `Matrix.signatureOfSigns`. -/
theorem signatureOfSigns_def {n R : Type*} [DecidableEq n] [Zero R] [One R] [Neg R]
    (ε : n → Bool) :
    (signatureOfSigns ε : Matrix n n R) = diagonal fun i ↦ if ε i then 1 else -1 :=
  rfl

@[simp]
theorem signatureOfSigns_apply_same {n R : Type*} [DecidableEq n] [Zero R] [One R] [Neg R]
    (ε : n → Bool) (i : n) :
    (signatureOfSigns ε : Matrix n n R) i i = if ε i then 1 else -1 :=
  diagonal_apply_eq _ i

@[simp]
theorem signatureOfSigns_apply_ne {n R : Type*} [DecidableEq n] [Zero R] [One R] [Neg R]
    (ε : n → Bool) {i j : n} (hij : i ≠ j) :
    (signatureOfSigns ε : Matrix n n R) i j = 0 :=
  diagonal_apply_ne _ hij

@[simp]
theorem isSignature_signatureOfSigns {n R : Type*} [DecidableEq n] [Zero R] [One R] [Neg R]
    (ε : n → Bool) : (signatureOfSigns ε : Matrix n n R).IsSignature :=
  ⟨isDiag_diagonal _, fun i ↦ by by_cases h : ε i <;> simp [h]⟩

/-- The determinant of `Matrix.signatureOfSigns ε` is the product of its diagonal signs. -/
theorem det_signatureOfSigns {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (ε : n → Bool) :
    (signatureOfSigns ε : Matrix n n R).det = ∏ i, if ε i then (1 : R) else -1 :=
  det_diagonal

/-- The finite set of boolean sign assignments `ε : n → Bool` whose real signature matrix
has determinant `1`. -/
noncomputable def posDetSignatureSigns (n : Type*) [Fintype n] [DecidableEq n] :
    Finset (n → Bool) :=
  Finset.univ.filter fun ε ↦ (signatureOfSigns (R := ℝ) ε).det = 1

@[simp]
theorem mem_posDetSignatureSigns_iff {n : Type*} [Fintype n] [DecidableEq n]
    (ε : n → Bool) :
    ε ∈ posDetSignatureSigns n ↔ (signatureOfSigns (R := ℝ) ε).det = 1 := by
  simp [posDetSignatureSigns]

/-- For a nonempty finite index type `n`, exactly half of the `2 ^ |n|` signature matrices have
determinant `1`. -/
theorem card_posDetSignatureSigns {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    (posDetSignatureSigns n).card = 2 ^ (Fintype.card n - 1) := by
  let i₀ : n := Classical.arbitrary n
  let flip : (n → Bool) → (n → Bool) := fun ε ↦ Function.update ε i₀ (!ε i₀)
  have hflip_inv : Function.Involutive flip := by
    intro ε
    funext j
    by_cases hj : j = i₀
    · subst hj
      simp [flip]
    · simp [flip, hj]
  have hdet_flip : ∀ ε : n → Bool,
      (signatureOfSigns (R := ℝ) (flip ε)).det = -(signatureOfSigns (R := ℝ) ε).det := by
    intro ε
    rw [det_signatureOfSigns, det_signatureOfSigns]
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ if flip ε i then (1 : ℝ) else -1)
        (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ if ε i then (1 : ℝ) else -1)
        (Finset.mem_univ i₀)]
    have hrest : (∏ i ∈ Finset.univ.erase i₀, if flip ε i then (1 : ℝ) else -1) =
        ∏ i ∈ Finset.univ.erase i₀, if ε i then (1 : ℝ) else -1 := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i₀ := (Finset.mem_erase.1 hj).1
      simp [flip, hne]
    rw [hrest, ← neg_mul]
    congr 1
    simp only [flip, Function.update_self]
    cases ε i₀ <;> simp
  have hpart : posDetSignatureSigns n ∪ (posDetSignatureSigns n).image flip = Finset.univ := by
    ext ε
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    have hsq : (signatureOfSigns (R := ℝ) ε).det ^ 2 = 1 :=
      (isSignature_signatureOfSigns ε).det_sq_eq_one
    rcases sq_eq_one_iff.1 hsq with h1 | hm1
    · exact Or.inl ((mem_posDetSignatureSigns_iff ε).2 h1)
    · refine Or.inr ⟨flip ε, (mem_posDetSignatureSigns_iff (flip ε)).2 ?_, hflip_inv ε⟩
      rw [hdet_flip, hm1, neg_neg]
  have hdisj : Disjoint (posDetSignatureSigns n) ((posDetSignatureSigns n).image flip) := by
    rw [Finset.disjoint_left]
    intro ε h1 h2
    rcases Finset.mem_image.1 h2 with ⟨ε', hε', rfl⟩
    rw [mem_posDetSignatureSigns_iff, hdet_flip,
      (mem_posDetSignatureSigns_iff ε').1 hε'] at h1
    linarith
  have hcard_union : (posDetSignatureSigns n ∪ (posDetSignatureSigns n).image flip).card =
      2 * (posDetSignatureSigns n).card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hflip_inv.injective, two_mul]
  rw [hpart, Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at hcard_union
  have hpos : 1 ≤ Fintype.card n := Fintype.card_pos
  have hpow : 2 ^ Fintype.card n = 2 * 2 ^ (Fintype.card n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  omega

end Signature

/-! ### Section 3: The Real Cayley Transform (Eves, 1966) -/

section Cayley

/-- The Cayley transform `(1 - A) * (1 + A)⁻¹` of a square matrix `A`. -/
@[expose] noncomputable def realCayley {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) : Matrix n n R :=
  (1 - A) * (1 + A)⁻¹

/-- Definitional unfolding of `Matrix.realCayley`. -/
theorem realCayley_def {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) :
    realCayley A = (1 - A) * (1 + A)⁻¹ :=
  rfl

@[simp]
theorem realCayley_zero {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] :
    realCayley (0 : Matrix n n R) = 1 := by
  simp [realCayley_def]

/-- `1 - A` and `1 + A` commute for every square matrix `A`. -/
theorem commute_one_sub_one_add {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (A : Matrix n n R) : Commute (1 - A) (1 + A) := by
  rw [Commute, SemiconjBy]
  noncomm_ring

/-- When `1 + A` has unit determinant, `realCayley A = (1 + A)⁻¹ * (1 - A)`. -/
theorem realCayley_eq_inv_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (h : IsUnit (1 + A).det) :
    realCayley A = (1 + A)⁻¹ * (1 - A) := by
  rw [realCayley_def]
  calc (1 - A) * (1 + A)⁻¹
      = ((1 + A)⁻¹ * ((1 + A) * (1 - A))) * (1 + A)⁻¹ := by
        rw [nonsing_inv_mul_cancel_left (1 + A) (1 - A) h]
    _ = (1 + A)⁻¹ * (((1 + A) * (1 - A)) * (1 + A)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (1 + A)⁻¹ * (((1 - A) * (1 + A)) * (1 + A)⁻¹) := by
        rw [(commute_one_sub_one_add A).eq]
    _ = (1 + A)⁻¹ * (1 - A) := by
        rw [mul_nonsing_inv_cancel_right (1 + A) (1 - A) h]

/-- For a real skew-symmetric matrix `A`, `1 + A` has unit determinant. -/
theorem IsSkewSymm.isUnit_det_one_add {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSkewSymm) : IsUnit (1 + A).det := by
  have hker : LinearMap.ker (Matrix.toLinAlgEquiv' (1 + A)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    rw [Matrix.toLinAlgEquiv'_apply] at hx
    have hdot : x ⬝ᵥ x = 0 := by
      have h0 : x ⬝ᵥ ((1 + A) *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
      rw [add_mulVec, one_mulVec, dotProduct_add, hA.dotProduct_mulVec_self_real, add_zero] at h0
      exact h0
    ext i
    have hsum : ∑ j : n, x j * x j = 0 := hdot
    have hmem := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (x j))).1 hsum i
      (Finset.mem_univ i)
    exact mul_self_eq_zero.1 hmem
  have hunit_lin : IsUnit (Matrix.toLinAlgEquiv' (1 + A)) :=
    (LinearMap.isUnit_iff_ker_eq_bot _).2 hker
  obtain ⟨u, hu⟩ := hunit_lin
  have hunit_mat : IsUnit (1 + A) := by
    rw [isUnit_iff_exists_inv]
    refine ⟨Matrix.toLinAlgEquiv'.symm (↑u⁻¹), ?_⟩
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul, ← hu, AlgEquiv.apply_symm_apply, Units.mul_inv, map_one]
  exact (Matrix.isUnit_iff_isUnit_det _).1 hunit_mat

/-- For a real skew-symmetric matrix `A`, `1 - A` has unit determinant. -/
theorem IsSkewSymm.isUnit_det_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSkewSymm) : IsUnit (1 - A).det := by
  rw [sub_eq_add_neg]
  exact hA.neg.isUnit_det_one_add

/-- Right multiplication identity `realCayley A * (1 + A) = 1 - A` for skew-symmetric `A`. -/
theorem IsSkewSymm.realCayley_mul_one_add {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSkewSymm) :
    realCayley A * (1 + A) = 1 - A := by
  rw [realCayley_def, mul_assoc, nonsing_inv_mul _ hA.isUnit_det_one_add, mul_one]

/-- Left multiplication identity `(1 + A) * realCayley A = 1 - A` for skew-symmetric `A`. -/
theorem IsSkewSymm.one_add_mul_realCayley {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSkewSymm) :
    (1 + A) * realCayley A = 1 - A := by
  rw [realCayley_eq_inv_mul hA.isUnit_det_one_add, ← mul_assoc,
    mul_nonsing_inv _ hA.isUnit_det_one_add, one_mul]

/-- The Cayley transform of a real skew-symmetric matrix lies in the orthogonal group. -/
theorem IsSkewSymm.realCayley_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSkewSymm) :
    realCayley A ∈ orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff']
  have h1A : (1 + A)ᵀ = 1 - A := by
    rw [transpose_add, transpose_one, hA.transpose_eq, sub_eq_add_neg]
  have h1sA : (1 - A)ᵀ = 1 + A := by
    rw [transpose_sub, transpose_one, hA.transpose_eq, sub_neg_eq_add]
  have hT : (realCayley A)ᵀ = (1 - A)⁻¹ * (1 + A) := by
    rw [realCayley_def, transpose_mul, transpose_nonsing_inv, h1A, h1sA]
  rw [hT, realCayley_eq_inv_mul hA.isUnit_det_one_add, mul_assoc, ← mul_assoc (1 + A),
    mul_nonsing_inv _ hA.isUnit_det_one_add, one_mul,
    nonsing_inv_mul _ hA.isUnit_det_one_sub]

private lemma isUnit_det_one_add_realCayley_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM1 : IsUnit (1 + M).det) :
    IsUnit (1 + realCayley M).det := by
  have hmul : (1 + realCayley M) * (1 + M) = (2 : ℝ) • (1 : Matrix n n ℝ) := by
    have hM : realCayley M * (1 + M) = 1 - M := by
      rw [realCayley_def, mul_assoc, nonsing_inv_mul _ hM1, mul_one]
    rw [add_mul, one_mul, hM, add_add_sub_cancel]
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hdet : (1 + realCayley M).det * (1 + M).det = ((2 : ℝ) • (1 : Matrix n n ℝ)).det := by
    rw [← det_mul, hmul]
  have h2det : IsUnit ((2 : ℝ) • (1 : Matrix n n ℝ)).det := by
    rw [det_smul, det_one, mul_one]
    exact Ne.isUnit (pow_ne_zero _ two_ne_zero)
  rw [← hdet] at h2det
  exact isUnit_of_mul_isUnit_left h2det

private lemma realCayley_realCayley_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM1 : IsUnit (1 + M).det) :
    realCayley (realCayley M) = M := by
  have hM : realCayley M * (1 + M) = 1 - M := by
    rw [realCayley_def, mul_assoc, nonsing_inv_mul _ hM1, mul_one]
  have h1 : (1 + realCayley M) * (1 + M) = (2 : ℝ) • (1 : Matrix n n ℝ) := by
    rw [add_mul, one_mul, hM, add_add_sub_cancel]
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h2 : (1 - realCayley M) * (1 + M) = (2 : ℝ) • M := by
    rw [sub_mul, one_mul, hM, add_sub_sub_cancel]
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h3 : (1 - realCayley M) * (1 + M) = (M * (1 + realCayley M)) * (1 + M) := by
    rw [h2, mul_assoc, h1, mul_smul_comm, mul_one]
  have h4 : 1 - realCayley M = M * (1 + realCayley M) := by
    have hcancel := congrArg (· * (1 + M)⁻¹) h3
    rwa [mul_nonsing_inv_cancel_right (1 + M) (1 - realCayley M) hM1,
      mul_nonsing_inv_cancel_right (1 + M) (M * (1 + realCayley M)) hM1] at hcancel
  rw [realCayley_def, h4,
    mul_nonsing_inv_cancel_right (1 + realCayley M) M (isUnit_det_one_add_realCayley_of_isUnit hM1)]

/-- For a real skew-symmetric matrix `A`, `1 + realCayley A` has unit determinant. -/
theorem IsSkewSymm.isUnit_det_one_add_realCayley {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSkewSymm) :
    IsUnit (1 + realCayley A).det :=
  isUnit_det_one_add_realCayley_of_isUnit hA.isUnit_det_one_add

/-- The real Cayley transform is an involution on real skew-symmetric matrices. -/
theorem IsSkewSymm.realCayley_realCayley {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSkewSymm) :
    realCayley (realCayley A) = A :=
  realCayley_realCayley_of_isUnit hA.isUnit_det_one_add

/-- **Eves's Real Cayley Transform Theorem**: If `S ∈ orthogonalGroup n ℝ` satisfies
`IsUnit (1 + S).det`, then `realCayley S` is skew-symmetric and
`realCayley (realCayley S) = S`. -/
theorem isSkewSymm_realCayley_of_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S ∈ orthogonalGroup n ℝ) (hS1 : IsUnit (1 + S).det) :
    (realCayley S).IsSkewSymm ∧ realCayley (realCayley S) = S := by
  have hST : Sᵀ * S = 1 := (mem_orthogonalGroup_iff' n ℝ).1 hS
  have h1ST : IsUnit (1 + Sᵀ).det := by
    have htr : (1 + S)ᵀ = 1 + Sᵀ := by rw [transpose_add, transpose_one]
    rw [← htr, det_transpose]
    exact hS1
  have hcross1 : (1 + Sᵀ) * (1 - S) = Sᵀ - S := by
    calc (1 + Sᵀ) * (1 - S) = 1 - S + Sᵀ - Sᵀ * S := by noncomm_ring
      _ = 1 - S + Sᵀ - 1 := by rw [hST]
      _ = Sᵀ - S := by abel
  have hcross2 : (1 - Sᵀ) * (1 + S) = S - Sᵀ := by
    calc (1 - Sᵀ) * (1 + S) = 1 + S - Sᵀ - Sᵀ * S := by noncomm_ring
      _ = 1 + S - Sᵀ - 1 := by rw [hST]
      _ = S - Sᵀ := by abel
  have hskew : (realCayley S).IsSkewSymm := by
    rw [isSkewSymm_def, realCayley_def, transpose_mul, transpose_nonsing_inv,
      transpose_add, transpose_sub, transpose_one]
    have hLHS : (1 + Sᵀ) * ((1 + Sᵀ)⁻¹ * (1 - Sᵀ)) * (1 + S) = S - Sᵀ := by
      rw [← mul_assoc (1 + Sᵀ), mul_nonsing_inv _ h1ST, one_mul, hcross2]
    have hRHS : (1 + Sᵀ) * (-((1 - S) * (1 + S)⁻¹)) * (1 + S) = S - Sᵀ := by
      rw [mul_neg, neg_mul, mul_assoc (1 + Sᵀ),
        nonsing_inv_mul_cancel_right (1 + S) (1 - S) hS1, hcross1, neg_sub]
    have heq : (1 + Sᵀ) * ((1 + Sᵀ)⁻¹ * (1 - Sᵀ)) * (1 + S) =
        (1 + Sᵀ) * (-((1 - S) * (1 + S)⁻¹)) * (1 + S) :=
      hLHS.trans hRHS.symm
    have hcancelL := congrArg ((1 + Sᵀ)⁻¹ * ·) heq
    rw [← mul_assoc (1 + Sᵀ)⁻¹, nonsing_inv_mul_cancel_left (1 + Sᵀ) _ h1ST,
      ← mul_assoc (1 + Sᵀ)⁻¹, nonsing_inv_mul_cancel_left (1 + Sᵀ) _ h1ST] at hcancelL
    have hcancelR := congrArg (· * (1 + S)⁻¹) hcancelL
    rwa [mul_nonsing_inv_cancel_right (1 + S) _ hS1,
      mul_nonsing_inv_cancel_right (1 + S) _ hS1] at hcancelR
  exact ⟨hskew, realCayley_realCayley_of_isUnit hS1⟩

end Cayley

/-! ### Section 4: Determinant `-1` Orthogonal Matrices -/

section DetNegOne

/-- An orthogonal matrix of determinant `-1` has `-1` as an eigenvalue, so `(1 + S).det = 0`. -/
theorem det_one_add_eq_zero_of_mem_orthogonalGroup_of_det_eq_neg_one
    {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ}
    (hS : S ∈ orthogonalGroup n ℝ) (hdet : S.det = -1) :
    (1 + S).det = 0 := by
  have h1 : (S + 1) * Sᵀ = (1 + S)ᵀ := by
    rw [add_mul, (mem_orthogonalGroup_iff n ℝ).1 hS, one_mul, transpose_add, transpose_one]
  have h2 : (1 + S).det = -(1 + S).det := by
    calc (1 + S).det = (1 + S)ᵀ.det := (det_transpose _).symm
      _ = ((S + 1) * Sᵀ).det := by rw [h1]
      _ = (S + 1).det * Sᵀ.det := det_mul _ _
      _ = (1 + S).det * S.det := by rw [add_comm, det_transpose]
      _ = -(1 + S).det := by rw [hdet, mul_neg_one]
  linarith

/-- Multiplying a matrix of determinant `-1` by a diagonal reflection yields determinant `1`. -/
theorem det_mul_orthogonalDiagonalReflection_eq_one
    {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {S : Matrix n n R}
    (hdet : S.det = -1) (i : n) :
    (S * (TauCeti.orthogonalDiagonalReflection R i : Matrix n n R)).det = 1 := by
  rw [det_mul, TauCeti.det_orthogonalDiagonalReflection, hdet]
  ring

end DetNegOne

/-! ### Section 5: O'Dorney's Signature-Matrix Cayley Bound Theorem -/

section ODorney

private def signOn {n R : Type*} [DecidableEq n] [Zero R] [One R] [Neg R]
    (s : Finset n) (ε : n → Bool) : Matrix n n R :=
  diagonal fun i ↦ if i ∈ s then (if ε i then 1 else -1) else 0

private lemma signOn_empty {n R : Type*} [DecidableEq n] [Zero R] [One R] [Neg R]
    (ε : n → Bool) : (signOn (∅ : Finset n) ε : Matrix n n R) = 0 := by
  ext i j
  simp [signOn]

private lemma signOn_univ {n R : Type*} [Fintype n] [DecidableEq n] [Zero R] [One R] [Neg R]
    (ε : n → Bool) : (signOn Finset.univ ε : Matrix n n R) = signatureOfSigns ε := by
  ext i j
  simp [signOn, signatureOfSigns]

private lemma sum_det_signOn_add {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (h2 : IsSMulRegular R (2 : R)) (s : Finset n) (M : Matrix n n R) :
    ∑ ε : n → Bool, (signOn s ε + M).det = (2 : R) ^ Fintype.card n * M.det := by
  induction s using Finset.induction_on with
  | empty =>
    simp [signOn_empty]
  | @insert a s ha ih =>
    let flip : (n → Bool) → (n → Bool) := fun ε ↦ Function.update ε a (!ε a)
    have hflip_inv : Function.Involutive flip := by
      intro ε
      funext j
      by_cases hj : j = a
      · subst hj; simp [flip]
      · simp [flip, hj]
    have hpair : ∀ ε : n → Bool,
        (signOn (insert a s) ε + M).det + (signOn (insert a s) (flip ε) + M).det =
          (2 : R) * (signOn s ε + M).det := by
      intro ε
      let B : Matrix n n R := signOn s ε + M
      have hB_eq : ∀ b : Bool,
          signOn (insert a s) (Function.update ε a b) + M =
            B.updateRow a (B a + Pi.single a (if b then (1 : R) else -1)) := by
        intro b
        ext i j
        by_cases hi : i = a
        · subst hi
          by_cases hj : j = i
          · subst hj
            dsimp only [B]
            rw [updateRow_self, Pi.add_apply, Pi.single_eq_same]
            unfold signOn
            simp [ha]
            ring
          · dsimp only [B]
            rw [updateRow_self, Pi.add_apply, Pi.single_apply]
            unfold signOn
            simp [hj, Ne.symm hj]
        · have hdiag : (signOn (insert a s) (Function.update ε a b) : Matrix n n R) i j =
              (signOn s ε : Matrix n n R) i j := by
            unfold signOn
            by_cases hij : i = j
            · subst hij
              simp [hi]
            · simp [hij]
          dsimp only [B]
          rw [updateRow_ne hi, Matrix.add_apply, Matrix.add_apply, hdiag]
      have h1 : signOn (insert a s) ε + M =
          B.updateRow a (B a + Pi.single a (if ε a then (1 : R) else -1)) := by
        have hupd : Function.update ε a (ε a) = ε := Function.update_eq_self a ε
        conv_lhs => rw [← hupd]
        exact hB_eq (ε a)
      have h2' : signOn (insert a s) (flip ε) + M =
          B.updateRow a (B a + Pi.single a (if !ε a then (1 : R) else -1)) :=
        hB_eq (!ε a)
      rw [h1, h2', det_updateRow_add, det_updateRow_add]
      have hneg : (B.updateRow a (Pi.single a (if !ε a then (1 : R) else -1))).det =
          -(B.updateRow a (Pi.single a (if ε a then (1 : R) else -1))).det := by
        have hsingle : Pi.single a (if !ε a then (1 : R) else -1) =
            (-1 : R) • Pi.single a (if ε a then (1 : R) else -1) := by
          ext j
          by_cases hj : j = a
          · rw [hj]; cases ε a <;> simp
          · simp [hj]
        rw [hsingle, det_updateRow_smul, neg_one_mul]
      have hBa : B.updateRow a (B a) = B := by
        ext i j
        by_cases hi : i = a
        · subst hi; simp
        · simp [hi]
      rw [hneg, hBa]
      dsimp only [B]
      ring
    have hsum_flip : ∑ ε : n → Bool, (signOn (insert a s) (flip ε) + M).det =
        ∑ ε : n → Bool, (signOn (insert a s) ε + M).det :=
      Equiv.sum_comp hflip_inv.toPerm (fun ε ↦ (signOn (insert a s) ε + M).det)
    have hdouble : (2 : R) * ∑ ε : n → Bool, (signOn (insert a s) ε + M).det =
        (2 : R) * ∑ ε : n → Bool, (signOn s ε + M).det := by
      calc (2 : R) * ∑ ε : n → Bool, (signOn (insert a s) ε + M).det
          = (∑ ε : n → Bool, (signOn (insert a s) ε + M).det) +
              ∑ ε : n → Bool, (signOn (insert a s) (flip ε) + M).det := by
            rw [hsum_flip, two_mul]
        _ = ∑ ε : n → Bool,
              ((signOn (insert a s) ε + M).det + (signOn (insert a s) (flip ε) + M).det) := by
            rw [← Finset.sum_add_distrib]
        _ = ∑ ε : n → Bool, (2 : R) * (signOn s ε + M).det := by
            refine Finset.sum_congr rfl fun ε _ ↦ hpair ε
        _ = (2 : R) * ∑ ε : n → Bool, (signOn s ε + M).det := by
            rw [Finset.mul_sum]
    have hstep : ∑ ε : n → Bool, (signOn (insert a s) ε + M).det =
        ∑ ε : n → Bool, (signOn s ε + M).det :=
      h2 hdouble
    rw [hstep, ih]

private lemma sum_det_signatureOfSigns_add {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    ∑ ε : n → Bool, (signatureOfSigns (R := ℝ) ε + M).det =
      (2 : ℝ) ^ Fintype.card n * M.det := by
  have h := sum_det_signOn_add (fun _ _ h ↦ mul_left_cancel₀ two_ne_zero h) Finset.univ M
  simpa [signOn_univ] using h

private lemma exists_signatureOfSigns_add_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S ∈ orthogonalGroup n ℝ) :
    ∃ ε : n → Bool, (signatureOfSigns (R := ℝ) ε + S).det ≠ 0 := by
  by_contra h
  push Not at h
  have hsum := sum_det_signatureOfSigns_add S
  rw [Finset.sum_eq_zero (fun ε _ ↦ h ε)] at hsum
  have hpow : ((2 : ℝ) ^ Fintype.card n) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hdet0 : S.det = 0 := (mul_eq_zero.1 hsum.symm).resolve_left hpow
  have hsq : S.det ^ 2 = 1 := by
    have hd := congrArg Matrix.det ((mem_orthogonalGroup_iff' n ℝ).1 hS)
    rw [det_mul, det_transpose, det_one, ← sq] at hd
    exact hd
  rw [hdet0] at hsq
  norm_num at hsq

private lemma det_one_sub_mul_one_add_skew_single_pair {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSkewSymm) {i j : n} (hij : i ≠ j) :
    (1 - (1 + A) * (single i i (1 : ℝ) + single j j 1)).det = A i j ^ 2 := by
  let P : Matrix n n ℝ := (1 + A) * (single i i (1 : ℝ) + single j j 1)
  let M : Matrix n n ℝ := 1 - P
  have hM_col_other : ∀ r c : n, c ≠ i → c ≠ j → M r c = if r = c then 1 else 0 := by
    intro r c hci hcj
    dsimp only [M, P]
    rw [Matrix.sub_apply, Matrix.one_apply, mul_add, Matrix.add_apply,
      Matrix.mul_apply, Matrix.mul_apply]
    simp [hci.symm, hcj.symm]
  have hM_col_i : ∀ r : n, M r i = -A r i := by
    intro r
    have hmul : P r i = (1 + A) r i := by
      dsimp only [P]
      rw [mul_add, Matrix.add_apply]
      have h1 : ((1 + A) * single i i (1 : ℝ)) r i = (1 + A) r i := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have h2 : ((1 + A) * single j j (1 : ℝ)) r i = 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_zero]
        intro k _
        simp [hij.symm]
      rw [h1, h2, add_zero]
    dsimp only [M]
    rw [Matrix.sub_apply, hmul, Matrix.add_apply, Matrix.one_apply]
    ring
  have hM_col_j : ∀ r : n, M r j = -A r j := by
    intro r
    have hmul : P r j = (1 + A) r j := by
      dsimp only [P]
      rw [mul_add, Matrix.add_apply]
      have h1 : ((1 + A) * single i i (1 : ℝ)) r j = 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_zero]
        intro k _
        simp [hij]
      have h2 : ((1 + A) * single j j (1 : ℝ)) r j = (1 + A) r j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [h1, h2, zero_add]
    dsimp only [M]
    rw [Matrix.sub_apply, hmul, Matrix.add_apply, Matrix.one_apply]
    ring
  change M.det = A i j ^ 2
  rw [det_apply]
  have honly : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm n)),
      σ ≠ Equiv.swap i j →
      Equiv.Perm.sign σ • ∏ c : n, M (σ c) c = 0 := by
    intro σ _ hne
    by_cases hfix : ∀ c : n, c ≠ i → c ≠ j → σ c = c
    · have hσi : σ i = i ∨ σ i = j := by
        by_contra hnot
        push Not at hnot
        have hfix_self := hfix (σ i) hnot.1 hnot.2
        exact hnot.1 (σ.injective hfix_self)
      rcases hσi with hσi | hσi
      · have hprod0 : ∏ c : n, M (σ c) c = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rw [hσi, hM_col_i, hA.diag_eq_zero_real i, neg_zero]
        rw [hprod0, smul_zero]
      · have hσj : σ j = i := by
          by_contra hne_i
          have hne_j : σ j ≠ j := fun hj ↦ hij (σ.injective (hσi.trans hj.symm))
          have hfix_self := hfix (σ j) hne_i hne_j
          exact hne_j (σ.injective hfix_self)
        exfalso
        apply hne
        ext c
        by_cases hci : c = i
        · subst hci; simp [hσi]
        · by_cases hcj : c = j
          · subst hcj; simp [hσj, Equiv.swap_apply_right]
          · simp [hfix c hci hcj, Equiv.swap_apply_of_ne_of_ne hci hcj]
    · push Not at hfix
      rcases hfix with ⟨c, hci, hcj, hσc⟩
      have hprod0 : ∏ r : n, M (σ r) r = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
        rw [hM_col_other (σ c) c hci hcj, ite_eq_right_iff.mpr (fun h ↦ absurd h hσc)]
      rw [hprod0, smul_zero]
  rw [Finset.sum_eq_single (Equiv.swap i j) honly (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Equiv.Perm.sign_swap hij]
  have hprod_swap : ∏ c : n, M ((Equiv.swap i j) c) c = M j i * M i j := by
    have hsplit1 := Finset.mul_prod_erase Finset.univ (fun c ↦ M ((Equiv.swap i j) c) c)
      (Finset.mem_univ i)
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
    have hsplit2 := Finset.mul_prod_erase (Finset.univ.erase i)
      (fun c ↦ M ((Equiv.swap i j) c) c) hj_mem
    have hrest : ∏ c ∈ (Finset.univ.erase i).erase j, M ((Equiv.swap i j) c) c = 1 := by
      refine Finset.prod_eq_one fun c hc ↦ ?_
      have hcj : c ≠ j := (Finset.mem_erase.1 hc).1
      have hci : c ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
      rw [Equiv.swap_apply_of_ne_of_ne hci hcj, hM_col_other c c hci hcj,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    rw [← hsplit1, ← hsplit2, hrest, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_one]
  rw [hprod_swap, hM_col_i j, hM_col_j i, hA.apply i j]
  simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
  ring

private lemma det_flip_two_signs_add {n : Type*} [Fintype n] [DecidableEq n]
    {ε₀ : n → Bool} {S : Matrix n n ℝ} (hS : S ∈ orthogonalGroup n ℝ)
    (hDS : IsUnit (signatureOfSigns (R := ℝ) ε₀ + S).det) {i j : n} (hij : i ≠ j) :
    let D : Matrix n n ℝ := signatureOfSigns ε₀
    let U : Matrix n n ℝ := S * D
    let A : Matrix n n ℝ := realCayley U
    let ε' : n → Bool := Function.update (Function.update ε₀ i (!ε₀ i)) j (!ε₀ j)
    |(signatureOfSigns (R := ℝ) ε' + S).det| = |(D + S).det| * A i j ^ 2 := by
  intro D U A ε'
  have hD : D.IsSignature := isSignature_signatureOfSigns ε₀
  have hU_orth : U ∈ orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff'] at hS ⊢
    calc (S * D)ᵀ * (S * D) = Dᵀ * (Sᵀ * (S * D)) := by rw [transpose_mul, mul_assoc]
      _ = Dᵀ * (Sᵀ * S * D) := by rw [← mul_assoc (Sᵀ)]
      _ = D * (1 * D) := by rw [hD.transpose_eq, hS]
      _ = 1 := by rw [one_mul, hD.mul_self]
  have h1U_eq : 1 + U = (D + S) * D := by
    rw [add_mul, hD.mul_self]
  have h1U : IsUnit (1 + U).det := by
    rw [h1U_eq, det_mul]
    exact hDS.mul hD.isUnit_det
  have hA : A.IsSkewSymm := (isSkewSymm_realCayley_of_mem_orthogonalGroup hU_orth h1U).1
  let D' : Matrix n n ℝ := signatureOfSigns ε'
  let Rhs : Matrix n n ℝ := 1 - (2 : ℝ) • (single i i (1 : ℝ) + single j j 1)
  have hD'D : D' * D = Rhs := by
    ext r c
    by_cases hrc : r = c
    · subst hrc
      have hdiag : (D' * D) r r =
          (if ε' r then (1 : ℝ) else -1) * (if ε₀ r then (1 : ℝ) else -1) := by
        simp [D', D, signatureOfSigns_def]
      rw [hdiag]
      by_cases hri : r = i
      · subst hri
        have hε'r : ε' r = !ε₀ r := by simp [ε', hij]
        have hrhs : Rhs r r = -1 := by
          dsimp only [Rhs]
          rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.add_apply,
            single_apply, single_apply, smul_eq_mul]
          simp [hij.symm]
          ring
        rw [hε'r, hrhs]
        cases ε₀ r <;> norm_num
      · by_cases hrj : r = j
        · subst hrj
          have hε'r : ε' r = !ε₀ r := by simp [ε']
          have hrhs : Rhs r r = -1 := by
            dsimp only [Rhs]
            rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.add_apply,
              single_apply, single_apply, smul_eq_mul]
            simp [Ne.symm hri]
            ring
          rw [hε'r, hrhs]
          cases ε₀ r <;> norm_num
        · have hε'r : ε' r = ε₀ r := by simp [ε', hri, hrj]
          have hrhs : Rhs r r = 1 := by
            dsimp only [Rhs]
            rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.add_apply,
              single_apply, single_apply, smul_eq_mul]
            simp [Ne.symm hri, Ne.symm hrj]
          rw [hε'r, hrhs]
          cases ε₀ r <;> norm_num
    · have hlhs : (D' * D) r c = 0 := by
        simp [D', D, signatureOfSigns_def, diagonal_apply_ne _ hrc]
      have hrhs : Rhs r c = 0 := by
        dsimp only [Rhs]
        rw [Matrix.sub_apply, Matrix.one_apply_ne hrc, Matrix.smul_apply, Matrix.add_apply,
          single_apply, single_apply, smul_eq_mul]
        by_cases hir : i = r <;> by_cases hjr : j = r <;> simp_all
      rw [hlhs, hrhs]
  have h2inv : (2 : ℝ) • (1 + U)⁻¹ = 1 + A := by
    have hmul : (1 + A) * (1 + U) = (2 : ℝ) • (1 : Matrix n n ℝ) := by
      rw [add_mul, one_mul]
      have hAU : A * (1 + U) = 1 - U := by
        rw [show A = realCayley U from rfl, realCayley_def, mul_assoc,
          nonsing_inv_mul _ h1U, mul_one]
      rw [hAU, add_add_sub_cancel]
      ext r c
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hcancel := congrArg (· * (1 + U)⁻¹) hmul
    rw [mul_nonsing_inv_cancel_right (1 + U) (1 + A) h1U, smul_mul_assoc, one_mul] at hcancel
    exact hcancel.symm
  have hfactor : (D' + S) * D =
      (1 + U) * (1 - (1 + A) * (single i i (1 : ℝ) + single j j 1)) := by
    calc (D' + S) * D = D' * D + U := by rw [add_mul]
      _ = (1 + U) - (2 : ℝ) • (single i i (1 : ℝ) + single j j 1) := by
          rw [hD'D]; dsimp only [Rhs]; abel
      _ = (1 + U) * 1 - ((1 + U) * (1 + U)⁻¹) *
            ((2 : ℝ) • (single i i (1 : ℝ) + single j j 1)) := by
          rw [mul_one, mul_nonsing_inv _ h1U, one_mul]
      _ = (1 + U) * (1 - ((2 : ℝ) • (1 + U)⁻¹) *
            (single i i (1 : ℝ) + single j j 1)) := by
          rw [mul_sub, mul_assoc (1 + U) (1 + U)⁻¹, mul_smul_comm, smul_mul_assoc]
      _ = (1 + U) * (1 - (1 + A) * (single i i (1 : ℝ) + single j j 1)) := by
          rw [h2inv]
  have hdet_eq : (D' + S).det * D.det = (D + S).det * D.det * A i j ^ 2 := by
    have hd := congrArg Matrix.det hfactor
    rw [det_mul, det_mul, det_one_sub_mul_one_add_skew_single_pair hA hij, h1U_eq, det_mul] at hd
    exact hd
  have hD_ne : D.det ≠ 0 := hD.isUnit_det.ne_zero
  have hdet_cancel : (D' + S).det = (D + S).det * A i j ^ 2 := by
    apply mul_right_cancel₀ hD_ne
    linarith
  rw [show (signatureOfSigns (R := ℝ) ε' + S).det = (D' + S).det from rfl, hdet_cancel,
    abs_mul, abs_of_nonneg (sq_nonneg (A i j))]

/-- **O'Dorney's Signature-Matrix Cayley Bound Theorem**: For every real orthogonal matrix `S`,
there exist a signature matrix `Z` and a skew-symmetric matrix `A` such that `S * Z = realCayley A`,
every entry of `A` satisfies `|A i j| ≤ 1`, and `(S * Z).det = 1` whenever `Nonempty n`. -/
theorem exists_signature_realCayley_abs_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S ∈ orthogonalGroup n ℝ) :
    ∃ (Z A : Matrix n n ℝ), Z.IsSignature ∧ A.IsSkewSymm ∧
      S * Z = realCayley A ∧ (∀ i j, |A i j| ≤ 1) ∧ (Nonempty n → (S * Z).det = 1) := by
  let f : (n → Bool) → ℝ := fun ε ↦ |(signatureOfSigns (R := ℝ) ε + S).det|
  obtain ⟨ε₀, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  obtain ⟨ε₁, hε₁⟩ := exists_signatureOfSigns_add_det_ne_zero hS
  have hf_pos : 0 < f ε₀ := lt_of_lt_of_le (abs_pos.2 hε₁) (hmax ε₁ (Finset.mem_univ ε₁))
  let D : Matrix n n ℝ := signatureOfSigns ε₀
  have hD : D.IsSignature := isSignature_signatureOfSigns ε₀
  have hDS : IsUnit (D + S).det := Ne.isUnit (abs_pos.1 hf_pos)
  let U : Matrix n n ℝ := S * D
  have hU_orth : U ∈ orthogonalGroup n ℝ := by
    rw [mem_orthogonalGroup_iff'] at hS ⊢
    calc (S * D)ᵀ * (S * D) = Dᵀ * (Sᵀ * (S * D)) := by rw [transpose_mul, mul_assoc]
      _ = Dᵀ * (Sᵀ * S * D) := by rw [← mul_assoc (Sᵀ)]
      _ = D * (1 * D) := by rw [hD.transpose_eq, hS]
      _ = 1 := by rw [one_mul, hD.mul_self]
  have h1U : IsUnit (1 + U).det := by
    have h1U_eq : 1 + U = (D + S) * D := by rw [add_mul, hD.mul_self]
    rw [h1U_eq, det_mul]
    exact hDS.mul hD.isUnit_det
  obtain ⟨hA_skew, hA_cayley⟩ := isSkewSymm_realCayley_of_mem_orthogonalGroup hU_orth h1U
  refine ⟨D, realCayley U, hD, hA_skew, hA_cayley.symm, fun i j ↦ ?_, fun _ ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [hA_skew.diag_eq_zero_real i, abs_zero]
      exact zero_le_one
    · let ε' : n → Bool := Function.update (Function.update ε₀ i (!ε₀ i)) j (!ε₀ j)
      have hflip := det_flip_two_signs_add hS hDS hij
      dsimp only at hflip
      have hle : f ε' ≤ f ε₀ := hmax ε' (Finset.mem_univ ε')
      change |(signatureOfSigns (R := ℝ) ε' + S).det| ≤ |(D + S).det| at hle
      rw [hflip] at hle
      have hsq_le : (realCayley U) i j ^ 2 ≤ 1 := by
        nlinarith [show (0 : ℝ) < |(D + S).det| from hf_pos]
      exact (sq_le_one_iff_abs_le_one _).1 hsq_le
  · rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hU_orth with h1 | hm1
    · exact h1
    · exfalso
      have hzero := det_one_add_eq_zero_of_mem_orthogonalGroup_of_det_eq_neg_one hU_orth hm1
      exact h1U.ne_zero hzero

end ODorney

end Matrix
