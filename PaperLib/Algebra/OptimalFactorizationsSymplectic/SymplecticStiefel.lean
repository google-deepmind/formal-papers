module

public import PaperLib.Algebra.OptimalFactorizationsSymplectic.TransvectionGeneration

import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.LinearAlgebra.SymplecticGroup.BlockSucc

/-!
# Symplectic Stiefel Spaces, Symplectic Pseudo-Inverses, and Homogeneous Quotients

Rectangular symplectic Stiefel spaces `Matrix.symplecticStiefelSet`, the one-sided symplectic
pseudo-inverse `Matrix.symplecticPseudoInv`, sharp non-uniqueness of left inverses for `0 < k < n`,
the dimension threshold `Fintype.card k ≤ Fintype.card l` over fields, transitive left action of
`Matrix.symplecticGroup`, and the homogeneous quotient identification
`Sp(2n, K) / Sp(2(n - k), K) ≃ SpSt(2k, 2n, K)` under standard Lean axioms.

## Main declarations

- `Matrix.symplecticStiefelSet`, `Matrix.symplecticPseudoInv`,
  `Matrix.symplecticPseudoInv_mul_self_of_mem`,
  `Matrix.symplecticPseudoInv_mul_J_mul_transpose_of_mem`,
  `Matrix.mul_symplecticPseudoInv_of_mem_symplecticGroup`,
  `Matrix.mul_eq_one_iff_sub_symplecticPseudoInv_mul_eq_zero`: rectangular symplectic Stiefel space,
  symplectic pseudo-inverse, left-inverse and symplectic co-preservation laws, and characterization
  of arbitrary left inverses.
- `Matrix.mulVec_injective_of_mem_symplecticStiefelSet`,
  `Matrix.card_le_of_mem_symplecticStiefelSet`, `Matrix.symplecticStiefelSet_nonempty_iff`:
  injectivity of symplectic Stiefel embeddings and the sharp dimension threshold
  `Fintype.card k ≤ Fintype.card l` over fields.
- `Matrix.symplecticStiefelInclusion`, `Matrix.symplecticStiefelStabilizer`,
  `Matrix.exists_symplecticGroup_mul_symplecticStiefelInclusion_eq`,
  `Matrix.exists_ne_symplecticPseudoInv_mul_eq_one_iff`,
  `Matrix.symplecticStiefelQuotientEquiv`, `Matrix.symplecticStiefelStabilizerMulEquiv`: canonical
  coordinate symplectic Stiefel inclusion, left-inverse non-uniqueness when `0 < k < n`, transitive
  symplectic group action, orbit-stabilizer bijection onto `symplecticStiefelSet (Fin k) (Fin n) K`,
  and group isomorphism `symplecticStiefelStabilizer R hkn ≃* symplecticGroup (Fin (n - k)) R`.

## References

* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Symplectic Stiefel space and symplectic pseudo-inverse -/

section SymplecticStiefelCommRing

/-- The **symplectic Stiefel space** `symplecticStiefelSet k l R` of rectangular symplectic
embeddings `(k ⊕ k → R) → (l ⊕ l → R)`, consisting of matrices `U` satisfying
`Uᵀ * J l R * U = J k R`. -/
def symplecticStiefelSet (k l : Type*) [DecidableEq k] [Fintype l] [DecidableEq l]
    (R : Type*) [CommRing R] : Set (Matrix (l ⊕ l) (k ⊕ k) R) :=
  {U | Uᵀ * J l R * U = J k R}

/-- Definitional equality for `Matrix.symplecticStiefelSet`. -/
theorem symplecticStiefelSet_def (k l : Type*) [DecidableEq k] [Fintype l]
    [DecidableEq l] (R : Type*) [CommRing R] :
    symplecticStiefelSet k l R = {U | Uᵀ * J l R * U = J k R} := by
  rfl

/-- At equal index types `k = l`, `Matrix.symplecticStiefelSet l l R` coincides with the carrier of
`Matrix.symplecticGroup l R`. -/
theorem symplecticStiefelSet_self_eq_symplecticGroup (l : Type*) [Fintype l] [DecidableEq l]
    (R : Type*) [CommRing R] :
    symplecticStiefelSet l l R = {U | U ∈ symplecticGroup l R} := by
  ext U
  exact SymplecticGroup.mem_iff'.symm

variable {k l R : Type*} [DecidableEq k] [Fintype l] [DecidableEq l] [CommRing R]

@[simp, grind =]
theorem mem_symplecticStiefelSet_iff {U : Matrix (l ⊕ l) (k ⊕ k) R} :
    U ∈ symplecticStiefelSet k l R ↔ Uᵀ * J l R * U = J k R := by
  rfl

/-- Sign-invariance of `Matrix.symplecticStiefelSet` under replacing `J` by `-J`. -/
theorem transpose_mul_neg_J_mul_eq_neg_J_iff_mem_symplecticStiefelSet
    {U : Matrix (l ⊕ l) (k ⊕ k) R} :
    Uᵀ * (-J l R) * U = -J k R ↔ U ∈ symplecticStiefelSet k l R := by
  rw [mem_symplecticStiefelSet_iff, Matrix.mul_neg, Matrix.neg_mul, neg_inj]

/-- Composition closure of `Matrix.symplecticStiefelSet`: if `V ∈ symplecticStiefelSet l m R` and
`U ∈ symplecticStiefelSet k l R`, then `V * U ∈ symplecticStiefelSet k m R`. -/
theorem mul_mem_symplecticStiefelSet {m : Type*} [Fintype m] [DecidableEq m]
    {V : Matrix (m ⊕ m) (l ⊕ l) R} {U : Matrix (l ⊕ l) (k ⊕ k) R}
    (hV : V ∈ symplecticStiefelSet l m R) (hU : U ∈ symplecticStiefelSet k l R) :
    V * U ∈ symplecticStiefelSet k m R := by
  rw [mem_symplecticStiefelSet_iff] at hV hU ⊢
  calc
    (V * U)ᵀ * J m R * (V * U) = Uᵀ * (Vᵀ * J m R * V) * U := by
      rw [transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = J k R := by rw [hV, hU]

/-- Left multiplication by any symplectic matrix `S ∈ symplecticGroup l R` preserves
`symplecticStiefelSet k l R`. -/
theorem mul_mem_symplecticStiefelSet_of_mem_symplecticGroup
    {S : Matrix (l ⊕ l) (l ⊕ l) R} {U : Matrix (l ⊕ l) (k ⊕ k) R}
    (hS : S ∈ symplecticGroup l R) (hU : U ∈ symplecticStiefelSet k l R) :
    S * U ∈ symplecticStiefelSet k l R :=
  mul_mem_symplecticStiefelSet (SymplecticGroup.mem_iff'.mp hS) hU

variable [Fintype k]

/-- The **symplectic pseudo-inverse** `U.symplecticPseudoInv := (J k R)ᵀ * Uᵀ * J l R` of a
rectangular matrix `U : Matrix (l ⊕ l) (k ⊕ k) R`. -/
def symplecticPseudoInv (U : Matrix (l ⊕ l) (k ⊕ k) R) : Matrix (k ⊕ k) (l ⊕ l) R :=
  (J k R)ᵀ * Uᵀ * J l R

/-- Definitional equality for `Matrix.symplecticPseudoInv`. -/
theorem symplecticPseudoInv_def (U : Matrix (l ⊕ l) (k ⊕ k) R) :
    U.symplecticPseudoInv = (J k R)ᵀ * Uᵀ * J l R := by
  rfl

/-- Negation identity `-(J k R * Uᵀ * J l R) = U.symplecticPseudoInv`. -/
theorem neg_J_mul_transpose_mul_J (U : Matrix (l ⊕ l) (k ⊕ k) R) :
    -(J k R * Uᵀ * J l R) = U.symplecticPseudoInv := by
  rw [symplecticPseudoInv_def, J_transpose, Matrix.neg_mul, Matrix.neg_mul]

/-- Sign-invariance of `Matrix.symplecticPseudoInv` under replacing `J` by `-J` on both spaces:
`(-J k R)ᵀ * Uᵀ * (-J l R) = U.symplecticPseudoInv`. -/
theorem transpose_neg_J_mul_transpose_mul_neg_J (U : Matrix (l ⊕ l) (k ⊕ k) R) :
    (-J k R)ᵀ * Uᵀ * (-J l R) = U.symplecticPseudoInv := by
  rw [transpose_neg, J_transpose, neg_neg, Matrix.mul_neg, neg_J_mul_transpose_mul_J]

/-- Explicit formula `-J k R * Uᵀ * J l R = U.symplecticPseudoInv`. -/
theorem neg_J_mul_transpose_mul_J_eq_symplecticPseudoInv (U : Matrix (l ⊕ l) (k ⊕ k) R) :
    -J k R * Uᵀ * J l R = U.symplecticPseudoInv := by
  rw [Matrix.neg_mul, Matrix.neg_mul, neg_J_mul_transpose_mul_J]

/-- For every `U ∈ symplecticStiefelSet k l R`, `U.symplecticPseudoInv` is a left inverse of `U`:
`U.symplecticPseudoInv * U = 1`. -/
theorem symplecticPseudoInv_mul_self_of_mem {U : Matrix (l ⊕ l) (k ⊕ k) R}
    (hU : U ∈ symplecticStiefelSet k l R) :
    U.symplecticPseudoInv * U = 1 := by
  rw [← neg_J_mul_transpose_mul_J_eq_symplecticPseudoInv, Matrix.mul_assoc,
    Matrix.mul_assoc (-J k R), ← Matrix.mul_assoc Uᵀ, mem_symplecticStiefelSet_iff.mp hU,
    neg_J_mul_J]

/-- Every symplectic Stiefel matrix `U ∈ symplecticStiefelSet k l R` induces an injective linear
map `x ↦ U *ᵥ x`. -/
theorem mulVec_injective_of_mem_symplecticStiefelSet {U : Matrix (l ⊕ l) (k ⊕ k) R}
    (hU : U ∈ symplecticStiefelSet k l R) :
    Function.Injective U.mulVec := by
  intro x y hxy
  have h := congrArg U.symplecticPseudoInv.mulVec hxy
  rwa [mulVec_mulVec, mulVec_mulVec, symplecticPseudoInv_mul_self_of_mem hU, one_mulVec,
    one_mulVec] at h

/-- Symplectic co-preservation of `Matrix.symplecticPseudoInv`: if
`U ∈ symplecticStiefelSet k l R`, then
`U.symplecticPseudoInv * J l R * (U.symplecticPseudoInv)ᵀ = J k R`. -/
theorem symplecticPseudoInv_mul_J_mul_transpose_of_mem {U : Matrix (l ⊕ l) (k ⊕ k) R}
    (hU : U ∈ symplecticStiefelSet k l R) :
    U.symplecticPseudoInv * J l R * (U.symplecticPseudoInv)ᵀ = J k R := by
  have hUJ : U.symplecticPseudoInv * J l R = J k R * Uᵀ := by
    rw [symplecticPseudoInv_def, J_transpose, Matrix.mul_assoc, J_squared, Matrix.mul_neg,
      Matrix.mul_one, Matrix.neg_mul, neg_neg]
  have hUt : (U.symplecticPseudoInv)ᵀ = -(J l R * (U * J k R)) := by
    simp [symplecticPseudoInv_def, transpose_mul, Matrix.mul_assoc]
  have hmid : (J k R * Uᵀ) * (J l R * (U * J k R)) = -J k R := by
    calc
      (J k R * Uᵀ) * (J l R * (U * J k R))
        = J k R * ((Uᵀ * J l R * U) * J k R) := by simp only [Matrix.mul_assoc]
      _ = J k R * (J k R * J k R) := by rw [mem_symplecticStiefelSet_iff.mp hU]
      _ = -J k R := by rw [J_squared, Matrix.mul_neg, Matrix.mul_one]
  rw [hUJ, hUt, Matrix.mul_neg, hmid, neg_neg]

/-- Sign-reversed symplectic co-preservation of `Matrix.symplecticPseudoInv`: if
`U ∈ symplecticStiefelSet k l R`, then
`U.symplecticPseudoInv * (-J l R) * (U.symplecticPseudoInv)ᵀ = -J k R`. -/
theorem symplecticPseudoInv_mul_neg_J_mul_transpose_of_mem {U : Matrix (l ⊕ l) (k ⊕ k) R}
    (hU : U ∈ symplecticStiefelSet k l R) :
    U.symplecticPseudoInv * (-J l R) * (U.symplecticPseudoInv)ᵀ = -J k R := by
  rw [Matrix.mul_neg, Matrix.neg_mul, symplecticPseudoInv_mul_J_mul_transpose_of_mem hU]

/-- For a square symplectic matrix `U ∈ symplecticGroup l R`, `U.symplecticPseudoInv` coincides
with the nonsingular matrix inverse `U⁻¹`. -/
theorem symplecticPseudoInv_eq_inv_of_mem_symplecticGroup {U : Matrix (l ⊕ l) (l ⊕ l) R}
    (hU : U ∈ symplecticGroup l R) :
    U.symplecticPseudoInv = U⁻¹ := by
  rw [SymplecticGroup.inv_eq_symplectic_inv U hU, neg_J_mul_transpose_mul_J_eq_symplecticPseudoInv]

/-- For a square symplectic matrix `U ∈ symplecticGroup l R`, `U.symplecticPseudoInv` is also a
right inverse: `U * U.symplecticPseudoInv = 1`. -/
theorem mul_symplecticPseudoInv_of_mem_symplecticGroup {U : Matrix (l ⊕ l) (l ⊕ l) R}
    (hU : U ∈ symplecticGroup l R) :
    U * U.symplecticPseudoInv = 1 := by
  rw [← neg_J_mul_transpose_mul_J_eq_symplecticPseudoInv]
  calc
    U * (-J l R * Uᵀ * J l R) = -(U * J l R * Uᵀ) * J l R := by noncomm_ring
    _ = (-J l R) * J l R := by rw [SymplecticGroup.mem_iff.mp hU]
    _ = 1 := neg_J_mul_J l R

/-- When `k = l` and `U ∈ symplecticStiefelSet l l R`, `U.symplecticPseudoInv` is a right inverse
of `U`: `U * U.symplecticPseudoInv = 1`. -/
theorem mul_symplecticPseudoInv_of_mem_self {U : Matrix (l ⊕ l) (l ⊕ l) R}
    (hU : U ∈ symplecticStiefelSet l l R) :
    U * U.symplecticPseudoInv = 1 :=
  mul_symplecticPseudoInv_of_mem_symplecticGroup (SymplecticGroup.mem_iff'.mpr hU)

/-- Affine characterization of all left inverses of `U ∈ symplecticStiefelSet k l R`: a matrix `L`
satisfies `L * U = 1` if and only if `(L - U.symplecticPseudoInv) * U = 0`. -/
theorem mul_eq_one_iff_sub_symplecticPseudoInv_mul_eq_zero {U : Matrix (l ⊕ l) (k ⊕ k) R}
    (hU : U ∈ symplecticStiefelSet k l R) (L : Matrix (k ⊕ k) (l ⊕ l) R) :
    L * U = 1 ↔ (L - U.symplecticPseudoInv) * U = 0 := by
  rw [Matrix.sub_mul, symplecticPseudoInv_mul_self_of_mem hU, sub_eq_zero]

end SymplecticStiefelCommRing

/-! ### Canonical coordinate inclusion, stabilizer subgroup, and homogeneous quotient -/

section SymplecticStiefelInclusion

variable {R : Type*} [CommRing R]

/-- The canonical coordinate symplectic Stiefel inclusion
`Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) R` for `hkn : k ≤ n`, sending `Sum.inl i` to
`Sum.inl (Fin.castLE hkn i)` and `Sum.inr i` to `Sum.inr (Fin.castLE hkn i)`. -/
def symplecticStiefelInclusion {k n : ℕ} (hkn : k ≤ n) :
    Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) R :=
  (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).submatrix id
    (Sum.map (Fin.castLE hkn) (Fin.castLE hkn))

/-- Definitional equality for `Matrix.symplecticStiefelInclusion`. -/
theorem symplecticStiefelInclusion_def {k n : ℕ} (hkn : k ≤ n) :
    symplecticStiefelInclusion (R := R) hkn =
      (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R).submatrix id
        (Sum.map (Fin.castLE hkn) (Fin.castLE hkn)) := by
  rfl

@[simp, grind =]
theorem symplecticStiefelInclusion_apply {k n : ℕ} (hkn : k ≤ n) (x : Fin n ⊕ Fin n)
    (y : Fin k ⊕ Fin k) :
    symplecticStiefelInclusion (R := R) hkn x y =
      if x = Sum.map (Fin.castLE hkn) (Fin.castLE hkn) y then 1 else 0 := by
  rw [symplecticStiefelInclusion_def, submatrix_apply, Matrix.one_apply]
  rfl

@[grind =]
theorem symplecticStiefelInclusion_mulVec_single_inl {k n : ℕ} (hkn : k ≤ n) (i : Fin k) (c : R) :
    symplecticStiefelInclusion (R := R) hkn *ᵥ Pi.single (Sum.inl i) c =
      Pi.single (Sum.inl (Fin.castLE hkn i)) c := by
  ext x
  by_cases hx : x = Sum.inl (Fin.castLE hkn i) <;> simp [hx, mulVec_single]

@[grind =]
theorem symplecticStiefelInclusion_mulVec_single_inr {k n : ℕ} (hkn : k ≤ n) (i : Fin k) (c : R) :
    symplecticStiefelInclusion (R := R) hkn *ᵥ Pi.single (Sum.inr i) c =
      Pi.single (Sum.inr (Fin.castLE hkn i)) c := by
  ext x
  by_cases hx : x = Sum.inr (Fin.castLE hkn i) <;> simp [hx, mulVec_single]

private lemma mul_symplecticStiefelInclusion {m : Type*} {k n : ℕ} (hkn : k ≤ n)
    (A : Matrix m (Fin n ⊕ Fin n) R) :
    A * symplecticStiefelInclusion (R := R) hkn =
      A.submatrix id (Sum.map (Fin.castLE hkn) (Fin.castLE hkn)) := by
  ext i y
  simp [Matrix.mul_apply, symplecticStiefelInclusion_apply]

private lemma transpose_symplecticStiefelInclusion_mul {m : Type*} {k n : ℕ} (hkn : k ≤ n)
    (B : Matrix (Fin n ⊕ Fin n) m R) :
    (symplecticStiefelInclusion (R := R) hkn)ᵀ * B =
      B.submatrix (Sum.map (Fin.castLE hkn) (Fin.castLE hkn)) id := by
  ext x j
  simp [Matrix.mul_apply, symplecticStiefelInclusion_apply]

/-- For every `hkn : k ≤ n`, `symplecticStiefelInclusion hkn` belongs to
`symplecticStiefelSet (Fin k) (Fin n) R`. -/
theorem symplecticStiefelInclusion_mem {k n : ℕ} (hkn : k ≤ n) :
    symplecticStiefelInclusion (R := R) hkn ∈ symplecticStiefelSet (Fin k) (Fin n) R := by
  rw [mem_symplecticStiefelSet_iff, Matrix.mul_assoc, mul_symplecticStiefelInclusion,
    transpose_symplecticStiefelInclusion_mul]
  ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, Fin.castLE_inj]

/-- The symplectic pseudo-inverse of `symplecticStiefelInclusion hkn` equals its transpose. -/
@[simp]
theorem symplecticPseudoInv_symplecticStiefelInclusion {k n : ℕ} (hkn : k ≤ n) :
    (symplecticStiefelInclusion (R := R) hkn).symplecticPseudoInv =
      (symplecticStiefelInclusion (R := R) hkn)ᵀ := by
  have hJcomm :
      J (Fin n) R * symplecticStiefelInclusion (R := R) hkn =
        symplecticStiefelInclusion (R := R) hkn * J (Fin k) R := by
    rw [mul_symplecticStiefelInclusion]
    ext (i | i) (j | j)
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, J, fromBlocks_apply₁₁,
        fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.one_apply, mul_zero, Finset.sum_const_zero,
        zero_add, mul_ite, mul_one]
      simp [symplecticStiefelInclusion_apply]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, J, fromBlocks_apply₁₂,
        fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, mul_zero,
        Finset.sum_const_zero, add_zero, mul_neg, mul_ite, mul_one, Finset.sum_neg_distrib]
      simp [symplecticStiefelInclusion_apply, Matrix.one_apply]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, J, fromBlocks_apply₁₁,
        fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.one_apply, mul_zero, Finset.sum_const_zero,
        zero_add, mul_ite, mul_one]
      simp [symplecticStiefelInclusion_apply, Matrix.one_apply]
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, J, fromBlocks_apply₁₂,
        fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, mul_zero,
        Finset.sum_const_zero, add_zero, mul_neg, mul_ite, mul_one, Finset.sum_neg_distrib]
      simp [symplecticStiefelInclusion_apply]
  have hcomm :
      (symplecticStiefelInclusion (R := R) hkn)ᵀ * J (Fin n) R =
        J (Fin k) R * (symplecticStiefelInclusion (R := R) hkn)ᵀ := by
    have ht := congrArg transpose hJcomm
    simpa only [transpose_mul, J_transpose, Matrix.mul_neg, Matrix.neg_mul, neg_inj] using ht
  rw [← neg_J_mul_transpose_mul_J_eq_symplecticPseudoInv, Matrix.mul_assoc, hcomm,
    ← Matrix.mul_assoc, neg_J_mul_J, Matrix.one_mul]

/-- Over a nontrivial commutative ring `R`, whenever `0 < k` and `k < n`, the canonical inclusion
`U = symplecticStiefelInclusion (le_of_lt hkn)` admits a left inverse `L * U = 1` distinct from
`U.symplecticPseudoInv`. -/
theorem exists_ne_symplecticPseudoInv_mul_symplecticStiefelInclusion_eq_one [Nontrivial R]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    ∃ L : Matrix (Fin k ⊕ Fin k) (Fin n ⊕ Fin n) R,
      L ≠ (symplecticStiefelInclusion (R := R) (le_of_lt hkn)).symplecticPseudoInv ∧
        L * symplecticStiefelInclusion (R := R) (le_of_lt hkn) = 1 := by
  set ι := symplecticStiefelInclusion (R := R) (le_of_lt hkn)
  set E : Matrix (Fin k ⊕ Fin k) (Fin n ⊕ Fin n) R :=
    single (Sum.inl ⟨0, hk⟩) (Sum.inl ⟨k, hkn⟩) 1
  refine ⟨ι.symplecticPseudoInv + E, ?_, ?_⟩
  · intro hEq
    have hE0 : E = 0 := add_eq_left.mp hEq
    have h10 := congrFun (congrFun hE0 (Sum.inl ⟨0, hk⟩)) (Sum.inl ⟨k, hkn⟩)
    simp [E] at h10
  · rw [mul_eq_one_iff_sub_symplecticPseudoInv_mul_eq_zero (symplecticStiefelInclusion_mem _),
      add_sub_cancel_left, mul_symplecticStiefelInclusion]
    ext a (y | y)
    · have hne : (Sum.inl ⟨k, hkn⟩ : Fin n ⊕ Fin n) ≠ Sum.inl (Fin.castLE (le_of_lt hkn) y) := by
        intro h
        have hv : k = y.val := congrArg Fin.val (Sum.inl.inj h)
        omega
      simp [E, single, hne]
    · simp [E, single]

/-- Sharp characterization of left-inverse non-uniqueness for `symplecticStiefelInclusion hkn` over
a nontrivial commutative ring `R`: a left inverse distinct from the symplectic pseudo-inverse exists
if and only if `0 < k ∧ k < n`. -/
theorem exists_ne_symplecticPseudoInv_mul_symplecticStiefelInclusion_eq_one_iff [Nontrivial R]
    {k n : ℕ} (hkn : k ≤ n) :
    (∃ L : Matrix (Fin k ⊕ Fin k) (Fin n ⊕ Fin n) R,
      L ≠ (symplecticStiefelInclusion (R := R) hkn).symplecticPseudoInv ∧
        L * symplecticStiefelInclusion (R := R) hkn = 1) ↔
      0 < k ∧ k < n := by
  constructor
  · rintro ⟨L, hne, hLU⟩
    refine ⟨?_, ?_⟩
    · by_contra hk0
      have hk : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst hk
      exact hne (Matrix.ext fun x ↦ isEmptyElim x)
    · refine lt_of_le_of_ne hkn ?_
      rintro rfl
      have hmem := symplecticStiefelInclusion_mem (R := R) (le_refl k)
      have hEq : L = (symplecticStiefelInclusion (R := R) (le_refl k)).symplecticPseudoInv := by
        calc
          L = L * (symplecticStiefelInclusion (R := R) (le_refl k) *
              (symplecticStiefelInclusion (R := R) (le_refl k)).symplecticPseudoInv) := by
                rw [mul_symplecticPseudoInv_of_mem_self hmem, Matrix.mul_one]
          _ = (L * symplecticStiefelInclusion (R := R) (le_refl k)) *
              (symplecticStiefelInclusion (R := R) (le_refl k)).symplecticPseudoInv := by
                rw [Matrix.mul_assoc]
          _ = (symplecticStiefelInclusion (R := R) (le_refl k)).symplecticPseudoInv := by
                rw [hLU, Matrix.one_mul]
      exact hne hEq
  · rintro ⟨hk, hlt⟩
    exact exists_ne_symplecticPseudoInv_mul_symplecticStiefelInclusion_eq_one hk hlt

end SymplecticStiefelInclusion

section SymplecticStiefelStabilizer

/-- The **stabilizer subgroup** in `Matrix.symplecticGroup (Fin n) R` of the canonical coordinate
inclusion `symplecticStiefelInclusion hkn`. -/
def symplecticStiefelStabilizer (R : Type*) [CommRing R] {k n : ℕ} (hkn : k ≤ n) :
    Subgroup (symplecticGroup (Fin n) R) where
  carrier := {S | S.val * symplecticStiefelInclusion (R := R) hkn =
    symplecticStiefelInclusion (R := R) hkn}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Submonoid.coe_mul, Matrix.mul_assoc, hb, ha]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    calc
      (a⁻¹ : symplecticGroup (Fin n) R).val * symplecticStiefelInclusion (R := R) hkn
        = (a⁻¹ : symplecticGroup (Fin n) R).val *
            (a.val * symplecticStiefelInclusion (R := R) hkn) := by rw [ha]
      _ = ((a⁻¹ * a : symplecticGroup (Fin n) R)).val *
            symplecticStiefelInclusion (R := R) hkn := by
            rw [Submonoid.coe_mul, Matrix.mul_assoc]
      _ = symplecticStiefelInclusion (R := R) hkn := by simp

/-- Definitional equality for `Matrix.symplecticStiefelStabilizer` via its underlying carrier. -/
theorem symplecticStiefelStabilizer_def (R : Type*) [CommRing R] {k n : ℕ} (hkn : k ≤ n) :
    (symplecticStiefelStabilizer R hkn : Set (symplecticGroup (Fin n) R)) =
      {S | S.val * symplecticStiefelInclusion (R := R) hkn =
        symplecticStiefelInclusion (R := R) hkn} := by
  rfl

@[simp, grind =]
theorem mem_symplecticStiefelStabilizer_iff {R : Type*} [CommRing R] {k n : ℕ} {hkn : k ≤ n}
    {S : symplecticGroup (Fin n) R} :
    S ∈ symplecticStiefelStabilizer R hkn ↔
      S.val * symplecticStiefelInclusion (R := R) hkn =
        symplecticStiefelInclusion (R := R) hkn := by
  rfl

private def finSplitEquiv {k n : ℕ} (hkn : k ≤ n) : Fin n ≃ Fin k ⊕ Fin (n - k) :=
  (finCongr (Nat.add_sub_of_le hkn).symm).trans finSumFinEquiv.symm

private lemma finSplitEquiv_symm_inl {k n : ℕ} (hkn : k ≤ n) (i : Fin k) :
    (finSplitEquiv hkn).symm (Sum.inl i) = Fin.castLE hkn i := by
  ext
  simp [finSplitEquiv]

private lemma finSplitEquiv_symm_inr {k n : ℕ} (hkn : k ≤ n) (j : Fin (n - k)) :
    (finSplitEquiv hkn).symm (Sum.inr j) = finCongr (Nat.add_sub_of_le hkn) (Fin.natAdd k j) := by
  ext
  simp [finSplitEquiv]

private def finSplitSumEquiv {k n : ℕ} (hkn : k ≤ n) :
    Fin n ⊕ Fin n ≃ (Fin k ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin (n - k)) :=
  (Equiv.sumCongr (finSplitEquiv hkn) (finSplitEquiv hkn)).trans
    (Equiv.sumSumSumComm (Fin k) (Fin (n - k)) (Fin k) (Fin (n - k)))

private lemma finSplitSumEquiv_symm_inl {k n : ℕ} (hkn : k ≤ n) (y : Fin k ⊕ Fin k) :
    (finSplitSumEquiv hkn).symm (Sum.inl y) = Sum.map (Fin.castLE hkn) (Fin.castLE hkn) y := by
  rcases y with i | i <;> simp [finSplitSumEquiv, finSplitEquiv_symm_inl]

private lemma finSplitSumEquiv_symm_inr {k n : ℕ} (hkn : k ≤ n) (z : Fin (n - k) ⊕ Fin (n - k)) :
    (finSplitSumEquiv hkn).symm (Sum.inr z) =
      Sum.map (finCongr (Nat.add_sub_of_le hkn) ∘ Fin.natAdd k)
        (finCongr (Nat.add_sub_of_le hkn) ∘ Fin.natAdd k) z := by
  rcases z with j | j <;> simp [finSplitSumEquiv, finSplitEquiv_symm_inr]

private lemma fromBlocks_J_submatrix_finSplitSumEquiv {R : Type*} [CommRing R] {k n : ℕ}
    (hkn : k ≤ n) :
    (fromBlocks (J (Fin k) R) 0 0 (J (Fin (n - k)) R)).submatrix (finSplitSumEquiv hkn)
        (finSplitSumEquiv hkn) = J (Fin n) R := by
  ext (a | a) (b | b) <;>
    · simp only [submatrix_apply, finSplitSumEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr]
      have hab : (a = b) ↔ finSplitEquiv hkn a = finSplitEquiv hkn b :=
        (finSplitEquiv hkn).injective.eq_iff.symm
      rcases h₁ : finSplitEquiv hkn a with i | j <;>
        rcases h₂ : finSplitEquiv hkn b with i' | j' <;>
        simp [J, Matrix.one_apply, hab, h₁, h₂]

private lemma submatrix_finSplitSumEquiv_mem_symplecticGroup_iff {R : Type*} [CommRing R]
    {k n : ℕ} (hkn : k ≤ n)
    (X : Matrix ((Fin k ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin (n - k)))
      ((Fin k ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin (n - k))) R) :
    X.submatrix (finSplitSumEquiv hkn) (finSplitSumEquiv hkn) ∈ symplecticGroup (Fin n) R ↔
      Xᵀ * fromBlocks (J (Fin k) R) 0 0 (J (Fin (n - k)) R) * X =
        fromBlocks (J (Fin k) R) 0 0 (J (Fin (n - k)) R) := by
  rw [SymplecticGroup.mem_iff', ← fromBlocks_J_submatrix_finSplitSumEquiv (R := R) hkn,
    transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa using congrArg
    (fun Y ↦ Y.submatrix (finSplitSumEquiv hkn).symm (finSplitSumEquiv hkn).symm) h

private lemma stabilizer_submatrix_eq_fromBlocks {R : Type*} [CommRing R] {k n : ℕ} (hkn : k ≤ n)
    {S : symplecticGroup (Fin n) R} (hS : S ∈ symplecticStiefelStabilizer R hkn) :
    let X := S.val.submatrix (finSplitSumEquiv hkn).symm (finSplitSumEquiv hkn).symm
    X = fromBlocks 1 0 0 X.toBlocks₂₂ ∧ X.toBlocks₂₂ ∈ symplecticGroup (Fin (n - k)) R := by
  set e := finSplitSumEquiv hkn
  set X := S.val.submatrix e.symm e.symm
  have hcol : ∀ (x : (Fin k ⊕ Fin k) ⊕ (Fin (n - k) ⊕ Fin (n - k))) (y : Fin k ⊕ Fin k),
      X x (Sum.inl y) = if x = Sum.inl y then 1 else 0 := by
    intro x y
    have hmul := congrFun (congrFun (mem_symplecticStiefelStabilizer_iff.mp hS) (e.symm x)) y
    rw [mul_symplecticStiefelInclusion] at hmul
    simpa [X, e, symplecticStiefelInclusion_apply, ← finSplitSumEquiv_symm_inl hkn y,
      (finSplitSumEquiv hkn).symm.injective.eq_iff] using hmul
  have hX₁₁ : X.toBlocks₁₁ = 1 := by
    ext x y
    simpa [toBlocks₁₁, Matrix.one_apply] using hcol (Sum.inl x) y
  have hX₂₁ : X.toBlocks₂₁ = 0 := by
    ext x y
    simpa [toBlocks₂₁] using hcol (Sum.inr x) y
  have hXform : X = fromBlocks 1 X.toBlocks₁₂ 0 X.toBlocks₂₂ := by
    conv_lhs => rw [← X.fromBlocks_toBlocks, hX₁₁, hX₂₁]
  have hSX : X.submatrix e e = S.val := by simp [X]
  have hmem : X.submatrix e e ∈ symplecticGroup (Fin n) R := hSX ▸ S.property
  rw [submatrix_finSplitSumEquiv_mem_symplecticGroup_iff hkn, hXform] at hmem
  simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj, transpose_one,
    transpose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add] at hmem
  obtain ⟨-, hJB, -, hBD⟩ := hmem
  have hB0 : X.toBlocks₁₂ = 0 := by
    have h1 := congrArg (fun M ↦ (-J (Fin k) R) * M) hJB
    rwa [← Matrix.mul_assoc, neg_J_mul_J, Matrix.one_mul, Matrix.mul_zero] at h1
  rw [hB0, transpose_zero, Matrix.zero_mul, Matrix.zero_mul, zero_add] at hBD
  exact ⟨hB0 ▸ hXform, SymplecticGroup.mem_iff'.mpr hBD⟩

/-- Canonical group isomorphism identifying `Matrix.symplecticStiefelStabilizer R hkn` with
`Matrix.symplecticGroup (Fin (n - k)) R` over any commutative ring `R`. -/
def symplecticStiefelStabilizerMulEquiv (R : Type*) [CommRing R] {k n : ℕ} (hkn : k ≤ n) :
    symplecticStiefelStabilizer R hkn ≃* symplecticGroup (Fin (n - k)) R where
  toFun S :=
    ⟨(S.val.val.submatrix (finSplitSumEquiv hkn).symm (finSplitSumEquiv hkn).symm).toBlocks₂₂,
      (stabilizer_submatrix_eq_fromBlocks hkn S.property).2⟩
  invFun D :=
    ⟨⟨(fromBlocks (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R) 0 0 D.val).submatrix
        (finSplitSumEquiv hkn) (finSplitSumEquiv hkn), by
        rw [submatrix_finSplitSumEquiv_mem_symplecticGroup_iff hkn]
        simp [fromBlocks_transpose, fromBlocks_multiply,
          SymplecticGroup.mem_iff'.mp D.property]⟩, by
      rw [mem_symplecticStiefelStabilizer_iff, mul_symplecticStiefelInclusion]
      ext x y
      rw [← (finSplitSumEquiv hkn).symm_apply_apply x]
      rcases (finSplitSumEquiv hkn) x with x₁ | x₂
      · simp [← finSplitSumEquiv_symm_inl hkn y, Matrix.one_apply,
          (finSplitSumEquiv hkn).symm.injective.eq_iff]
      · simp [← finSplitSumEquiv_symm_inl hkn y,
          (finSplitSumEquiv hkn).symm.injective.eq_iff]⟩
  left_inv S := by
    ext1
    ext1
    have hX := (stabilizer_submatrix_eq_fromBlocks hkn S.property).1
    change ((fromBlocks 1 0 0
      (S.val.val.submatrix (finSplitSumEquiv hkn).symm
        (finSplitSumEquiv hkn).symm).toBlocks₂₂).submatrix
      (finSplitSumEquiv hkn) (finSplitSumEquiv hkn)) = S.val.val
    rw [← hX]
    simp
  right_inv D := by
    ext1
    simp
  map_mul' S₁ S₂ := by
    apply Subtype.ext
    set e := finSplitSumEquiv hkn
    have h₁ := (stabilizer_submatrix_eq_fromBlocks hkn S₁.property).1
    have h₂ := (stabilizer_submatrix_eq_fromBlocks hkn S₂.property).1
    have hprod : (S₁.val.val * S₂.val.val).submatrix e.symm e.symm =
        (S₁.val.val.submatrix e.symm e.symm) * (S₂.val.val.submatrix e.symm e.symm) := by
      rw [submatrix_mul_equiv]
    change ((S₁.val.val * S₂.val.val).submatrix e.symm e.symm).toBlocks₂₂ =
      (S₁.val.val.submatrix e.symm e.symm).toBlocks₂₂ *
        (S₂.val.val.submatrix e.symm e.symm).toBlocks₂₂
    rw [hprod, h₁, h₂, fromBlocks_multiply]
    simp

@[simp]
theorem symplecticStiefelStabilizerMulEquiv_apply_coe {R : Type*} [CommRing R] {k n : ℕ}
    (hkn : k ≤ n) (S : symplecticStiefelStabilizer R hkn) :
    ((symplecticStiefelStabilizerMulEquiv R hkn S : symplecticGroup (Fin (n - k)) R) :
        Matrix (Fin (n - k) ⊕ Fin (n - k)) (Fin (n - k) ⊕ Fin (n - k)) R) =
      S.val.val.submatrix
        (Sum.map (finCongr (Nat.add_sub_of_le hkn) ∘ Fin.natAdd k)
          (finCongr (Nat.add_sub_of_le hkn) ∘ Fin.natAdd k))
        (Sum.map (finCongr (Nat.add_sub_of_le hkn) ∘ Fin.natAdd k)
          (finCongr (Nat.add_sub_of_le hkn) ∘ Fin.natAdd k)) := by
  ext x y
  change S.val.val ((finSplitSumEquiv hkn).symm (Sum.inr x))
    ((finSplitSumEquiv hkn).symm (Sum.inr y)) = _
  rw [finSplitSumEquiv_symm_inr, finSplitSumEquiv_symm_inr]
  rfl

@[simp]
theorem coe_symplecticStiefelStabilizerMulEquiv_symm_mul_inclusion {R : Type*} [CommRing R]
    {k n : ℕ} (hkn : k ≤ n) (D : symplecticGroup (Fin (n - k)) R) :
    (((symplecticStiefelStabilizerMulEquiv R hkn).symm D : symplecticStiefelStabilizer R hkn) :
        symplecticGroup (Fin n) R).val * symplecticStiefelInclusion (R := R) hkn =
      symplecticStiefelInclusion (R := R) hkn :=
  mem_symplecticStiefelStabilizer_iff.mp
    ((symplecticStiefelStabilizerMulEquiv R hkn).symm D).property

end SymplecticStiefelStabilizer

/-! ### Dimension criterion, transitive symplectic action, and orbit-stabilizer quotient -/

section SymplecticStiefelField

variable {K : Type*} [Field K]

/-- Over a field `K`, if `symplecticStiefelSet k l K` contains a matrix `U`, then
`Fintype.card k ≤ Fintype.card l`. -/
theorem card_le_of_mem_symplecticStiefelSet {k l : Type*} [Fintype k] [DecidableEq k]
    [Fintype l] [DecidableEq l] {U : Matrix (l ⊕ l) (k ⊕ k) K}
    (hU : U ∈ symplecticStiefelSet k l K) :
    Fintype.card k ≤ Fintype.card l := by
  have h1 : (U.symplecticPseudoInv * U).rank = Fintype.card (k ⊕ k) := by
    rw [symplecticPseudoInv_mul_self_of_mem hU, rank_one]
  have h2 : (U.symplecticPseudoInv * U).rank ≤ U.rank := rank_mul_le_right _ _
  have h3 : U.rank ≤ Fintype.card (l ⊕ l) := rank_le_card_height U
  rw [Fintype.card_sum] at h1 h3
  omega

private lemma single_inl_dotProduct_J_mulVec_single_inr {l : Type*} [Fintype l] [DecidableEq l]
    (i : l) :
    (Pi.single (Sum.inl i) (1 : K) : l ⊕ l → K) ⬝ᵥ
      (J l K *ᵥ (Pi.single (Sum.inr i) 1 : l ⊕ l → K)) = -1 := by
  rw [mulVec_single_one]
  simp [J]

private lemma J_submatrix_sumCongr {l l' : Type*} [DecidableEq l] [DecidableEq l'] (σ : l ≃ l') :
    (J l' K).submatrix (Equiv.sumCongr σ σ) (Equiv.sumCongr σ σ) = J l K := by
  ext (i | i) (j | j)
  · simp [J]
  · simp [J, Matrix.one_apply, σ.injective.eq_iff]
  · simp [J, Matrix.one_apply, σ.injective.eq_iff]
  · simp [J]

/-- Over a field `K`, `symplecticStiefelSet k l K` is nonempty if and only if
`Fintype.card k ≤ Fintype.card l`. -/
theorem symplecticStiefelSet_nonempty_iff {k l : Type*} [Fintype k] [DecidableEq k]
    [Fintype l] [DecidableEq l] :
    (symplecticStiefelSet k l K).Nonempty ↔ Fintype.card k ≤ Fintype.card l := by
  constructor
  · rintro ⟨U, hU⟩
    exact card_le_of_mem_symplecticStiefelSet hU
  · intro hle
    set e_l := Equiv.sumCongr (Fintype.equivFin l) (Fintype.equivFin l)
    set e_k := Equiv.sumCongr (Fintype.equivFin k) (Fintype.equivFin k)
    set ι := symplecticStiefelInclusion (R := K) hle
    refine ⟨ι.submatrix e_l e_k, ?_⟩
    rw [mem_symplecticStiefelSet_iff, ← J_submatrix_sumCongr (Fintype.equivFin l),
      ← J_submatrix_sumCongr (Fintype.equivFin k), transpose_submatrix, submatrix_mul_equiv,
      submatrix_mul_equiv, mem_symplecticStiefelSet_iff.mp (symplecticStiefelInclusion_mem hle)]

private def sumZeroSuccEquiv (m : ℕ) :
    Fin (m + 1) ⊕ Fin (m + 1) ≃ (Fin 1 ⊕ Fin 1) ⊕ (Fin m ⊕ Fin m) where
  toFun
    | Sum.inl x => Fin.cases (Sum.inl (Sum.inl 0)) (fun i ↦ Sum.inr (Sum.inl i)) x
    | Sum.inr x => Fin.cases (Sum.inl (Sum.inr 0)) (fun i ↦ Sum.inr (Sum.inr i)) x
  invFun
    | Sum.inl (Sum.inl _) => Sum.inl 0
    | Sum.inl (Sum.inr _) => Sum.inr 0
    | Sum.inr (Sum.inl i) => Sum.inl i.succ
    | Sum.inr (Sum.inr i) => Sum.inr i.succ
  left_inv
    | Sum.inl x => by induction x using Fin.cases <;> rfl
    | Sum.inr x => by induction x using Fin.cases <;> rfl
  right_inv
    | Sum.inl (Sum.inl i) => by rw [Subsingleton.elim i 0]; rfl
    | Sum.inl (Sum.inr i) => by rw [Subsingleton.elim i 0]; rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl

private lemma fromBlocks_J_submatrix_sumZeroSuccEquiv (m : ℕ) :
    (fromBlocks (J (Fin 1) K) 0 0 (J (Fin m) K)).submatrix (sumZeroSuccEquiv m)
        (sumZeroSuccEquiv m) = J (Fin (m + 1)) K := by
  ext (x | x) (y | y) <;>
    induction x using Fin.cases <;> induction y using Fin.cases <;>
    simp [sumZeroSuccEquiv, J, Matrix.one_apply, Fin.succ_ne_zero, eq_comm (a := (0 : Fin (m + 1)))]

private lemma fromBlocks_inclusion_submatrix_sumZeroSuccEquiv {k m : ℕ} (hkn : k + 1 ≤ m + 1) :
    (fromBlocks (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) 0 0
        (symplecticStiefelInclusion (R := K) (Nat.le_of_succ_le_succ hkn))).submatrix
      (sumZeroSuccEquiv m) (sumZeroSuccEquiv k) =
      symplecticStiefelInclusion (R := K) hkn := by
  ext (x | x) (y | y) <;>
    induction x using Fin.cases <;> induction y using Fin.cases <;>
    simp [sumZeroSuccEquiv, symplecticStiefelInclusion_apply, Fin.succ_ne_zero,
      eq_comm (a := (0 : Fin (m + 1))), Fin.castLE_succ]

/-- **Transitivity of `Matrix.symplecticGroup (Fin n) K` on
`symplecticStiefelSet (Fin k) (Fin n) K`** over an arbitrary field `K`: every rectangular
symplectic Stiefel matrix `U` has the form `S.val * symplecticStiefelInclusion hkn` for some
`S : symplecticGroup (Fin n) K`. -/
theorem exists_symplecticGroup_mul_symplecticStiefelInclusion_eq :
    ∀ {k n : ℕ} (hkn : k ≤ n) {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) K},
      U ∈ symplecticStiefelSet (Fin k) (Fin n) K →
      ∃ S : symplecticGroup (Fin n) K, S.val * symplecticStiefelInclusion hkn = U
  | 0, n, _, U, _ =>
    ⟨1, Matrix.ext fun _ y ↦ isEmptyElim y⟩
  | k + 1, 0, hkn, _, _ => absurd hkn (Nat.not_succ_le_zero k)
  | k + 1, m + 1, hkn, U, hU => by
    have hkm : k ≤ m := Nat.le_of_succ_le_succ hkn
    set e₀ : Fin (k + 1) ⊕ Fin (k + 1) → K := Pi.single (Sum.inl 0) 1
    set f₀ : Fin (k + 1) ⊕ Fin (k + 1) → K := Pi.single (Sum.inr 0) 1
    have hpair : (U *ᵥ e₀) ⬝ᵥ (J (Fin (m + 1)) K *ᵥ (U *ᵥ f₀)) = -1 := by
      have hEq : (U *ᵥ e₀) ⬝ᵥ (J (Fin (m + 1)) K *ᵥ (U *ᵥ f₀)) =
          e₀ ⬝ᵥ ((Uᵀ * J (Fin (m + 1)) K * U) *ᵥ f₀) := by
        calc
          (U *ᵥ e₀) ⬝ᵥ (J (Fin (m + 1)) K *ᵥ (U *ᵥ f₀))
            = (J (Fin (m + 1)) K *ᵥ (U *ᵥ f₀)) ⬝ᵥ (U *ᵥ e₀) := dotProduct_comm _ _
          _ = ((J (Fin (m + 1)) K *ᵥ (U *ᵥ f₀)) ᵥ* U) ⬝ᵥ e₀ := dotProduct_mulVec _ _ _
          _ = e₀ ⬝ᵥ (Uᵀ *ᵥ (J (Fin (m + 1)) K *ᵥ (U *ᵥ f₀))) := by
                rw [← mulVec_transpose, dotProduct_comm]
          _ = e₀ ⬝ᵥ ((Uᵀ * J (Fin (m + 1)) K * U) *ᵥ f₀) := by
                rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      rw [hEq, mem_symplecticStiefelSet_iff.mp hU]
      exact single_inl_dotProduct_J_mulVec_single_inr 0
    obtain ⟨A, hAfac, hAe, hAf⟩ :=
      exists_hasSymplecticTransvectionFactorization_four_mulVec_hyperbolic (0 : Fin (m + 1)) hpair
    set gA : symplecticGroup (Fin (m + 1)) K := ⟨A, hAfac.mem_symplecticGroup⟩
    set U₁ := A * U
    have hU₁ : U₁ ∈ symplecticStiefelSet (Fin (k + 1)) (Fin (m + 1)) K :=
      mul_mem_symplecticStiefelSet_of_mem_symplecticGroup gA.property hU
    have hU₁e : U₁ *ᵥ e₀ = Pi.single (Sum.inl (0 : Fin (m + 1))) 1 := by
      rw [← mulVec_mulVec, hAe]
    have hU₁f : U₁ *ᵥ f₀ = Pi.single (Sum.inr (0 : Fin (m + 1))) 1 := by
      rw [← mulVec_mulVec, hAf]
    have hcol_inl : ∀ x, U₁ x (Sum.inl 0) =
        (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : K) : _ → K) x := by
      intro x
      simpa [e₀, mulVec_single_one, col_apply] using congrFun hU₁e x
    have hcol_inr : ∀ x, U₁ x (Sum.inr 0) =
        (Pi.single (Sum.inr (0 : Fin (m + 1))) (1 : K) : _ → K) x := by
      intro x
      simpa [f₀, mulVec_single_one, col_apply] using congrFun hU₁f x
    have hrow_zero : ∀ y : Fin k ⊕ Fin k,
        U₁ (Sum.inl 0) (Sum.map Fin.succ Fin.succ y) = 0 ∧
          U₁ (Sum.inr 0) (Sum.map Fin.succ Fin.succ y) = 0 := by
      intro y
      have h₁ := congrFun (congrFun (mem_symplecticStiefelSet_iff.mp hU₁) (Sum.inl 0))
        (Sum.map Fin.succ Fin.succ y)
      have h₂ := congrFun (congrFun (mem_symplecticStiefelSet_iff.mp hU₁) (Sum.inr 0))
        (Sum.map Fin.succ Fin.succ y)
      have hJ₁ : J (Fin (k + 1)) K (Sum.inl 0) (Sum.map Fin.succ Fin.succ y) = 0 := by
        rcases y with i | i <;> simp [J, Fin.succ_ne_zero, eq_comm]
      have hJ₂ : J (Fin (k + 1)) K (Sum.inr 0) (Sum.map Fin.succ Fin.succ y) = 0 := by
        rcases y with i | i <;> simp [J, Fin.succ_ne_zero, eq_comm]
      rw [hJ₁] at h₁
      rw [hJ₂] at h₂
      simp only [Matrix.mul_apply, transpose_apply, hcol_inl, hcol_inr, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Fintype.sum_sum_type, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at h₁ h₂
      simp only [J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply, zero_mul, neg_mul, ite_mul, one_mul,
        zero_add, add_zero, Finset.sum_const_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, neg_eq_zero] at h₁ h₂
      exact ⟨h₂, h₁⟩
    set U' : Matrix (Fin m ⊕ Fin m) (Fin k ⊕ Fin k) K :=
      U₁.submatrix (Sum.map Fin.succ Fin.succ) (Sum.map Fin.succ Fin.succ)
    have hU₁_split :
        (fromBlocks (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) 0 0 U').submatrix
          (sumZeroSuccEquiv m) (sumZeroSuccEquiv k) = U₁ := by
      ext (x | x) (y | y) <;>
        (induction x using Fin.cases with | zero => _ | succ xi => _) <;>
        (induction y using Fin.cases with | zero => _ | succ yj => _)
      · simpa [sumZeroSuccEquiv] using (hcol_inl (Sum.inl 0)).symm
      · simpa [sumZeroSuccEquiv] using (hrow_zero (Sum.inl yj)).1.symm
      · simpa [sumZeroSuccEquiv, Pi.single_apply, Fin.succ_ne_zero] using
          (hcol_inl (Sum.inl xi.succ)).symm
      · rfl
      · simpa [sumZeroSuccEquiv] using (hcol_inr (Sum.inl 0)).symm
      · simpa [sumZeroSuccEquiv] using (hrow_zero (Sum.inr yj)).1.symm
      · simpa [sumZeroSuccEquiv] using (hcol_inr (Sum.inl xi.succ)).symm
      · rfl
      · simpa [sumZeroSuccEquiv] using (hcol_inl (Sum.inr 0)).symm
      · simpa [sumZeroSuccEquiv] using (hrow_zero (Sum.inl yj)).2.symm
      · simpa [sumZeroSuccEquiv] using (hcol_inl (Sum.inr xi.succ)).symm
      · rfl
      · simpa [sumZeroSuccEquiv] using (hcol_inr (Sum.inr 0)).symm
      · simpa [sumZeroSuccEquiv] using (hrow_zero (Sum.inr yj)).2.symm
      · simpa [sumZeroSuccEquiv, Pi.single_apply, Fin.succ_ne_zero] using
          (hcol_inr (Sum.inr xi.succ)).symm
      · rfl
    have hU'_mem : U' ∈ symplecticStiefelSet (Fin k) (Fin m) K := by
      have hmem₁ := mem_symplecticStiefelSet_iff.mp hU₁
      rw [← hU₁_split, ← fromBlocks_J_submatrix_sumZeroSuccEquiv (K := K) m,
        ← fromBlocks_J_submatrix_sumZeroSuccEquiv (K := K) k, transpose_submatrix,
        submatrix_mul_equiv, submatrix_mul_equiv] at hmem₁
      have hblocks := congrArg
        (fun Y ↦ Y.submatrix (sumZeroSuccEquiv k).symm (sumZeroSuccEquiv k).symm) hmem₁
      simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id, fromBlocks_transpose,
        fromBlocks_multiply, fromBlocks_inj, transpose_one, transpose_zero, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hblocks
      exact mem_symplecticStiefelSet_iff.mpr hblocks.2.2.2
    obtain ⟨S', hS'⟩ := exists_symplecticGroup_mul_symplecticStiefelInclusion_eq hkm hU'_mem
    set M₁ : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) K :=
      (fromBlocks (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) 0 0 S'.val).submatrix
        (sumZeroSuccEquiv m) (sumZeroSuccEquiv m)
    have hM₁_mem : M₁ ∈ symplecticGroup (Fin (m + 1)) K := by
      rw [SymplecticGroup.mem_iff', ← fromBlocks_J_submatrix_sumZeroSuccEquiv (K := K) m,
        transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
      congr 1
      simp [fromBlocks_transpose, fromBlocks_multiply, SymplecticGroup.mem_iff'.mp S'.property]
    have hM₁_mul : M₁ * symplecticStiefelInclusion hkn = U₁ := by
      rw [← fromBlocks_inclusion_submatrix_sumZeroSuccEquiv (K := K) hkn, submatrix_mul_equiv,
        fromBlocks_multiply]
      simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hS']
      exact hU₁_split
    refine ⟨gA⁻¹ * ⟨M₁, hM₁_mem⟩, ?_⟩
    rw [Submonoid.coe_mul, Matrix.mul_assoc, hM₁_mul]
    calc
      (gA⁻¹ : symplecticGroup (Fin (m + 1)) K).val * (gA.val * U)
        = ((gA⁻¹ * gA : symplecticGroup (Fin (m + 1)) K)).val * U := by
            rw [Submonoid.coe_mul, Matrix.mul_assoc]
      _ = U := by simp

/-- Bundled universal quantification of the transitive symplectic action on
`Matrix.symplecticStiefelSet (Fin k) (Fin n) K`. -/
theorem forall_mem_symplecticStiefelSet_exists_symplecticGroup_mul_eq {k n : ℕ} (hkn : k ≤ n) :
    ∀ U ∈ symplecticStiefelSet (Fin k) (Fin n) K,
      ∃ S : symplecticGroup (Fin n) K, S.val * symplecticStiefelInclusion hkn = U :=
  fun _ hU ↦ exists_symplecticGroup_mul_symplecticStiefelInclusion_eq hkn hU

/-- Over a field `K`, whenever `0 < k` and `k < n`, every
`U ∈ symplecticStiefelSet (Fin k) (Fin n) K` admits a left inverse `L * U = 1` distinct from
`U.symplecticPseudoInv`. -/
theorem exists_ne_symplecticPseudoInv_mul_eq_one_of_mem {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) K}
    (hU : U ∈ symplecticStiefelSet (Fin k) (Fin n) K) :
    ∃ L : Matrix (Fin k ⊕ Fin k) (Fin n ⊕ Fin n) K,
      L ≠ U.symplecticPseudoInv ∧ L * U = 1 := by
  obtain ⟨S, rfl⟩ :=
    exists_symplecticGroup_mul_symplecticStiefelInclusion_eq (le_of_lt hkn) hU
  obtain ⟨L₀, hL₀_ne, hL₀_mul⟩ :=
    exists_ne_symplecticPseudoInv_mul_symplecticStiefelInclusion_eq_one (R := K) hk hkn
  set ι := symplecticStiefelInclusion (R := K) (le_of_lt hkn)
  have hpseudo : (S.val * ι).symplecticPseudoInv = ι.symplecticPseudoInv * (S⁻¹ : _).val := by
    have hStJ : S.valᵀ * J (Fin n) K = J (Fin n) K * (S⁻¹ : symplecticGroup (Fin n) K).val := by
      rw [SymplecticGroup.coe_inv]
      calc
        S.valᵀ * J (Fin n) K = (J (Fin n) K * (-J (Fin n) K)) * (S.valᵀ * J (Fin n) K) := by
          rw [J_mul_neg_J, Matrix.one_mul]
        _ = J (Fin n) K * ((-J (Fin n) K) * S.valᵀ * J (Fin n) K) := by noncomm_ring
    rw [symplecticPseudoInv_def, symplecticPseudoInv_def, transpose_mul]
    calc
      (J (Fin k) K)ᵀ * (ιᵀ * S.valᵀ) * J (Fin n) K
        = ((J (Fin k) K)ᵀ * ιᵀ) * (S.valᵀ * J (Fin n) K) := by simp only [Matrix.mul_assoc]
      _ = ((J (Fin k) K)ᵀ * ιᵀ * J (Fin n) K) * (S⁻¹ : symplecticGroup (Fin n) K).val := by
          rw [hStJ, ← Matrix.mul_assoc]
  refine ⟨L₀ * (S⁻¹ : symplecticGroup (Fin n) K).val, ?_, ?_⟩
  · intro hEq
    rw [hpseudo] at hEq
    apply hL₀_ne
    calc
      L₀ = (L₀ * (S⁻¹ : symplecticGroup (Fin n) K).val) * S.val := by
        rw [Matrix.mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
          Matrix.mul_one]
      _ = (ι.symplecticPseudoInv * (S⁻¹ : symplecticGroup (Fin n) K).val) * S.val := by rw [hEq]
      _ = ι.symplecticPseudoInv := by
        rw [Matrix.mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
          Matrix.mul_one]
  · calc
      L₀ * (S⁻¹ : symplecticGroup (Fin n) K).val * (S.val * ι)
        = L₀ * (((S⁻¹ * S : symplecticGroup (Fin n) K)).val * ι) := by
            rw [Submonoid.coe_mul]
            simp only [Matrix.mul_assoc]
      _ = 1 := by simp [hL₀_mul]

/-- Over a field `K`, for any `U ∈ symplecticStiefelSet (Fin k) (Fin n) K`, there exists a left
inverse `L * U = 1` distinct from `U.symplecticPseudoInv` if and only if `0 < k ∧ k < n`. -/
theorem exists_ne_symplecticPseudoInv_mul_eq_one_iff {k n : ℕ}
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) K}
    (hU : U ∈ symplecticStiefelSet (Fin k) (Fin n) K) :
    (∃ L : Matrix (Fin k ⊕ Fin k) (Fin n ⊕ Fin n) K, L ≠ U.symplecticPseudoInv ∧ L * U = 1) ↔
      0 < k ∧ k < n := by
  have hkn : k ≤ n := by
    simpa using card_le_of_mem_symplecticStiefelSet hU
  constructor
  · rintro ⟨L, hne, hLU⟩
    refine ⟨?_, ?_⟩
    · by_contra hk0
      have hk : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst hk
      exact hne (Matrix.ext fun x ↦ isEmptyElim x)
    · refine lt_of_le_of_ne hkn ?_
      rintro rfl
      refine hne ?_
      calc
        L = L * (U * U.symplecticPseudoInv) := by
          rw [mul_symplecticPseudoInv_of_mem_self hU, Matrix.mul_one]
        _ = (L * U) * U.symplecticPseudoInv := by rw [Matrix.mul_assoc]
        _ = U.symplecticPseudoInv := by rw [hLU, Matrix.one_mul]
  · rintro ⟨hk, hlt⟩
    exact exists_ne_symplecticPseudoInv_mul_eq_one_of_mem hk hlt hU

end SymplecticStiefelField

section SymplecticStiefelQuotient

/-- **Orbit-stabilizer bijection** identifying the left coset quotient
`symplecticGroup (Fin n) K ⧸ symplecticStiefelStabilizer K hkn` with the symplectic Stiefel space
`symplecticStiefelSet (Fin k) (Fin n) K` via `S ↦ S.val * symplecticStiefelInclusion hkn`. -/
noncomputable def symplecticStiefelQuotientEquiv (K : Type*) [Field K] {k n : ℕ} (hkn : k ≤ n) :
    (symplecticGroup (Fin n) K ⧸ symplecticStiefelStabilizer K hkn) ≃
      symplecticStiefelSet (Fin k) (Fin n) K :=
  Equiv.ofBijective
    (fun q ↦ Quotient.liftOn' q
      (fun S ↦ ⟨S.val * symplecticStiefelInclusion (R := K) hkn,
        mul_mem_symplecticStiefelSet_of_mem_symplecticGroup S.property
          (symplecticStiefelInclusion_mem hkn)⟩)
      fun S₁ S₂ hrel ↦ by
        apply Subtype.ext
        have hstab : S₁⁻¹ * S₂ ∈ symplecticStiefelStabilizer K hkn :=
          QuotientGroup.leftRel_apply.mp hrel
        have hmul := mem_symplecticStiefelStabilizer_iff.mp hstab
        calc
          S₁.val * symplecticStiefelInclusion (R := K) hkn
            = S₁.val * ((S₁⁻¹ * S₂).val * symplecticStiefelInclusion (R := K) hkn) := by rw [hmul]
          _ = ((S₁ * (S₁⁻¹ * S₂) : symplecticGroup (Fin n) K)).val *
                symplecticStiefelInclusion (R := K) hkn := by
                rw [← Matrix.mul_assoc, ← Submonoid.coe_mul]
          _ = S₂.val * symplecticStiefelInclusion (R := K) hkn := by simp)
    ⟨fun q₁ q₂ hEq ↦ by
      refine Quotient.inductionOn₂ q₁ q₂ (fun S₁ S₂ h ↦ ?_) hEq
      have hmat : S₁.val * symplecticStiefelInclusion (R := K) hkn =
          S₂.val * symplecticStiefelInclusion (R := K) hkn := congrArg Subtype.val h
      refine Quotient.sound' (QuotientGroup.leftRel_apply.mpr ?_)
      rw [mem_symplecticStiefelStabilizer_iff, Submonoid.coe_mul, Matrix.mul_assoc, ← hmat,
        ← Matrix.mul_assoc, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, Matrix.one_mul],
     fun U ↦ by
      obtain ⟨S, hS⟩ := exists_symplecticGroup_mul_symplecticStiefelInclusion_eq hkn U.property
      exact ⟨(S : symplecticGroup (Fin n) K ⧸ symplecticStiefelStabilizer K hkn),
        Subtype.ext hS⟩⟩

@[simp]
theorem symplecticStiefelQuotientEquiv_mk {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    (S : symplecticGroup (Fin n) K) :
    ((symplecticStiefelQuotientEquiv K hkn
        (S : symplecticGroup (Fin n) K ⧸ symplecticStiefelStabilizer K hkn) :
        symplecticStiefelSet (Fin k) (Fin n) K) :
      Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) K) =
      S.val * symplecticStiefelInclusion (R := K) hkn := by
  rfl

@[simp]
theorem symplecticStiefelQuotientEquiv_symm_apply_eq_mk_iff {K : Type*} [Field K] {k n : ℕ}
    (hkn : k ≤ n) (U : symplecticStiefelSet (Fin k) (Fin n) K) (S : symplecticGroup (Fin n) K) :
    (symplecticStiefelQuotientEquiv K hkn).symm U =
        (S : symplecticGroup (Fin n) K ⧸ symplecticStiefelStabilizer K hkn) ↔
      S.val * symplecticStiefelInclusion (R := K) hkn = U.val := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, symplecticStiefelQuotientEquiv_mk, eq_comm]

end SymplecticStiefelQuotient

end Matrix

end
