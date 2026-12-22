module

public import PaperLib.LinearAlgebra.Matrix.IntegerLattice
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Rat.Cast.Defs

import Mathlib.GroupTheory.Index
import TauCeti.LinearAlgebra.FreeModule.CardQuotient

/-!
# Divisibility, Greatest Common Divisors, and Least Common Multiples of Integer Matrices

Multiplicative divisibility theory of square integer matrices (MacDuffee, *The Theory of Matrices*;
Newman, *Integral Matrices*) in arbitrary finite dimension over `Mathlib` and `TauCeti`:
left/right divisors and multiples (`IsLeftDivisor`, `IsRightDivisor`, `IsRightMultiple`,
`IsLeftMultiple`), greatest common divisors and Bezout identities (`IsGcld`, `IsGcldFamily`,
`IsGcrd`, `IsGcrdFamily`), least common multiples (`IsLcrm`, `IsLcrmFamily`, `IsLclm`,
`IsLclmFamily`), coprimeness and the index-determinant product formula (`IsLeftCoprime`,
`IsRightCoprime`), and Smith-form constructions with non-commuting `Fin 2` witnesses.

## Main declarations

* `Matrix.IsLeftDivisor`, `Matrix.IsRightDivisor`, `Matrix.IsRightMultiple`,
  `Matrix.IsLeftMultiple`, `Matrix.isLeftDivisor_iff_intLatticeSubgroup_le`,
  `Matrix.isLeftDivisor_iff_exists_rat_inv_mul`.
* `Matrix.IsCommonLeftDivisor`, `Matrix.IsGcld`, `Matrix.IsGcldFamily`,
  `Matrix.IsCommonRightDivisor`, `Matrix.IsGcrd`, `Matrix.IsGcrdFamily`,
  `Matrix.isGcld_iff_intLatticeSubgroup_eq_sup`, `Matrix.exists_isGcld`,
  `Matrix.bezout_of_isGcld`, `Matrix.bezout_of_isGcrd`.
* `Matrix.IsCommonRightMultiple`, `Matrix.IsLcrm`, `Matrix.IsLcrmFamily`,
  `Matrix.IsCommonLeftMultiple`, `Matrix.IsLclm`, `Matrix.IsLclmFamily`,
  `Matrix.isLcrm_iff_intLatticeSubgroup_eq_inf`, `Matrix.exists_isLcrm`,
  `Matrix.isLcrmFamily_fin_succ_iff`, `Matrix.isLcrmFamily_subtype_ne_iff`.
* `Matrix.IsLeftCoprime`, `Matrix.IsRightCoprime`,
  `Matrix.natAbs_det_mul_natAbs_det_of_isLcrm_of_isGcld`,
  `Matrix.Commute.isLcrm_mul_of_isLeftCoprime`,
  `Matrix.Commute.isLeftCoprime_iff_isRightCoprime`,
  `Matrix.isLcrmFamily_mul_left_prod_of_pairwise_commute_isLeftCoprime`.
* `Matrix.isGcld_and_bezout_of_mul_fromCols_mul_eq`, `Matrix.exists_smith_gcld_bezout`,
  `Matrix.isLcrm_mul_of_isRightCoprime`, `Matrix.isLcrm_of_smith_scaled_inv`,
  `Matrix.noncomm_isGcld_isLcrm_fin_two_witness`.

## References

* Li Xiao, Haiye Huo, Xiang-Gen Xia, *Robust Multidimentional Chinese Remainder Theorem for
  Integer Vector Reconstruction*, arXiv:2311.11804 (2023) (source licensed under CC0 1.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Left and right divisors and multiples -/

section DivisorsAndMultiples
variable {ι : Type*} [Fintype ι]

/-- `A` is a left divisor of `M` over `ℤ` if `M = A * K` for some integer matrix `K`. -/
def IsLeftDivisor (A M : Matrix ι ι ℤ) : Prop := ∃ K : Matrix ι ι ℤ, M = A * K

/-- Definitional equation for `Matrix.IsLeftDivisor`. -/
theorem isLeftDivisor_def (A M : Matrix ι ι ℤ) :
    A.IsLeftDivisor M = (∃ K : Matrix ι ι ℤ, M = A * K) := propext Iff.rfl

/-- Characterization of `Matrix.IsLeftDivisor` by right-factor existence. -/
@[simp, grind =] theorem isLeftDivisor_iff {A M : Matrix ι ι ℤ} :
    A.IsLeftDivisor M ↔ ∃ K : Matrix ι ι ℤ, M = A * K := Iff.rfl

/-- Left divisibility of square integer matrices is reflexive. -/
theorem IsLeftDivisor.refl (A : Matrix ι ι ℤ) : A.IsLeftDivisor A := by
  classical exact ⟨1, (Matrix.mul_one A).symm⟩

/-- Left divisibility of square integer matrices is transitive. -/
theorem IsLeftDivisor.trans {A B C : Matrix ι ι ℤ}
    (hAB : A.IsLeftDivisor B) (hBC : B.IsLeftDivisor C) : A.IsLeftDivisor C := by
  rcases hAB with ⟨K₁, rfl⟩; rcases hBC with ⟨K₂, rfl⟩
  exact ⟨K₁ * K₂, Matrix.mul_assoc A K₁ K₂⟩

/-- Every matrix `A` is a left divisor of `A * B`. -/
theorem isLeftDivisor_mul_right (A B : Matrix ι ι ℤ) : A.IsLeftDivisor (A * B) := ⟨B, rfl⟩

/-- `A` left-divides `M` if and only if `M.intLatticeSubgroup ≤ A.intLatticeSubgroup`. -/
theorem isLeftDivisor_iff_intLatticeSubgroup_le {A M : Matrix ι ι ℤ} :
    A.IsLeftDivisor M ↔ M.intLatticeSubgroup ≤ A.intLatticeSubgroup := by
  classical
  refine ⟨fun ⟨K, h⟩ ↦ h ▸ intLatticeSubgroup_mul_le A K, fun hle ↦ ?_⟩
  choose k hk using fun j : ι ↦
    mem_intLatticeSubgroup_iff.mp (hle (mem_intLatticeSubgroup_iff.mpr ⟨Pi.single j 1, rfl⟩))
  refine ⟨Matrix.of fun i j ↦ k j i, Matrix.ext fun i j ↦ ?_⟩
  have hij := congrFun (hk j) i
  rw [mulVec_single_one] at hij
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col] using hij.symm

/-- `A` is a right divisor of `M` over `ℤ` if `M = K * A` for some integer matrix `K`. -/
def IsRightDivisor (A M : Matrix ι ι ℤ) : Prop := ∃ K : Matrix ι ι ℤ, M = K * A

/-- Definitional equation for `Matrix.IsRightDivisor`. -/
theorem isRightDivisor_def (A M : Matrix ι ι ℤ) :
    A.IsRightDivisor M = (∃ K : Matrix ι ι ℤ, M = K * A) := propext Iff.rfl

/-- Characterization of `Matrix.IsRightDivisor` by left-factor existence. -/
@[simp, grind =] theorem isRightDivisor_iff {A M : Matrix ι ι ℤ} :
    A.IsRightDivisor M ↔ ∃ K : Matrix ι ι ℤ, M = K * A := Iff.rfl

/-- Right divisibility is transpose-dual to left divisibility. -/
theorem isRightDivisor_iff_transpose {A M : Matrix ι ι ℤ} :
    A.IsRightDivisor M ↔ Aᵀ.IsLeftDivisor Mᵀ :=
  ⟨fun ⟨K, h⟩ ↦ ⟨Kᵀ, by rw [h, transpose_mul]⟩,
   fun ⟨K, h⟩ ↦ ⟨Kᵀ, by simpa [transpose_mul] using congrArg transpose h⟩⟩

/-- Right divisibility of square integer matrices is reflexive. -/
theorem IsRightDivisor.refl (A : Matrix ι ι ℤ) : A.IsRightDivisor A :=
  isRightDivisor_iff_transpose.mpr (IsLeftDivisor.refl Aᵀ)

/-- Right divisibility of square integer matrices is transitive. -/
theorem IsRightDivisor.trans {A B C : Matrix ι ι ℤ}
    (hAB : A.IsRightDivisor B) (hBC : B.IsRightDivisor C) : A.IsRightDivisor C :=
  isRightDivisor_iff_transpose.mpr
    ((isRightDivisor_iff_transpose.mp hAB).trans (isRightDivisor_iff_transpose.mp hBC))

section Decidable
variable [DecidableEq ι]

/-- Every unimodular integer matrix (`IsUnit U.det`) is a left divisor of any matrix `M`. -/
theorem isLeftDivisor_of_isUnit_det {U M : Matrix ι ι ℤ} (hU : IsUnit U.det) :
    U.IsLeftDivisor M :=
  ⟨U⁻¹ * M, by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv U hU, Matrix.one_mul]⟩

/-- A left divisor divides the determinant in `ℤ`. -/
theorem IsLeftDivisor.det_dvd {A M : Matrix ι ι ℤ} (h : A.IsLeftDivisor M) : A.det ∣ M.det := by
  rcases h with ⟨K, rfl⟩; exact ⟨K.det, Matrix.det_mul A K⟩

/-- A left divisor divides the absolute determinant in `ℕ`. -/
theorem IsLeftDivisor.natAbs_det_dvd {A M : Matrix ι ι ℤ} (h : A.IsLeftDivisor M) :
    A.det.natAbs ∣ M.det.natAbs := Int.natAbs_dvd_natAbs.mpr h.det_dvd

/-- For nonsingular `A`, `A` left-divides `M` iff `(A : Matrix ι ι ℚ)⁻¹ * M` is integral. -/
theorem isLeftDivisor_iff_exists_rat_inv_mul {A M : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    A.IsLeftDivisor M ↔ ∃ K : Matrix ι ι ℤ,
      (A.map (Int.castRingHom ℚ))⁻¹ * M.map (Int.castRingHom ℚ) =
        K.map (Int.castRingHom ℚ) := by
  let f := Int.castRingHom ℚ
  have hdetQ : (A.map f).det ≠ 0 := by
    have h := RingHom.map_det f A
    rw [RingHom.mapMatrix_apply] at h; rw [← h]
    simpa [f] using hA
  have hunit : IsUnit (A.map f).det := isUnit_iff_ne_zero.mpr hdetQ
  refine ⟨fun ⟨K, h⟩ ↦ ⟨K, by
    rw [h, Matrix.map_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]⟩,
    fun ⟨K, hK⟩ ↦ ⟨K, Matrix.ext fun i j ↦ ?_⟩⟩
  have hmul : M.map f = (A * K).map f := by
    rw [Matrix.map_mul, ← hK, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  simpa [f] using congr_fun₂ hmul i j

/-- `A` is a nonsingular right multiple of `M` if `A.det ≠ 0` and `M.IsLeftDivisor A`. -/
def IsRightMultiple (A M : Matrix ι ι ℤ) : Prop := A.det ≠ 0 ∧ M.IsLeftDivisor A

/-- Definitional equation for `Matrix.IsRightMultiple`. -/
theorem isRightMultiple_def (A M : Matrix ι ι ℤ) :
    A.IsRightMultiple M = (A.det ≠ 0 ∧ M.IsLeftDivisor A) := propext Iff.rfl

/-- Simp characterization of `Matrix.IsRightMultiple`. -/
@[simp, grind =] theorem isRightMultiple_iff {A M : Matrix ι ι ℤ} :
    A.IsRightMultiple M ↔ A.det ≠ 0 ∧ M.IsLeftDivisor A := Iff.rfl

/-- For nonsingular `M`, `A.IsRightMultiple M` iff `A = M * P` with `P.det ≠ 0`. -/
theorem isRightMultiple_iff_exists_mul_det_ne_zero {A M : Matrix ι ι ℤ} (hM : M.det ≠ 0) :
    A.IsRightMultiple M ↔ ∃ P : Matrix ι ι ℤ, P.det ≠ 0 ∧ A = M * P :=
  ⟨fun ⟨hA, P, hP⟩ ↦ ⟨P, fun hP0 ↦ hA (by rw [hP, det_mul, hP0, mul_zero]), hP⟩,
   fun ⟨P, hP, hEq⟩ ↦ ⟨by rw [hEq, det_mul]; exact mul_ne_zero hM hP, P, hEq⟩⟩

/-- `A` is a nonsingular left multiple of `M` if `A.det ≠ 0` and `M.IsRightDivisor A`. -/
def IsLeftMultiple (A M : Matrix ι ι ℤ) : Prop := A.det ≠ 0 ∧ M.IsRightDivisor A

/-- Definitional equation for `Matrix.IsLeftMultiple`. -/
theorem isLeftMultiple_def (A M : Matrix ι ι ℤ) :
    A.IsLeftMultiple M = (A.det ≠ 0 ∧ M.IsRightDivisor A) := propext Iff.rfl

/-- Simp characterization of `Matrix.IsLeftMultiple`. -/
@[simp, grind =] theorem isLeftMultiple_iff {A M : Matrix ι ι ℤ} :
    A.IsLeftMultiple M ↔ A.det ≠ 0 ∧ M.IsRightDivisor A := Iff.rfl

/-- Left multiples are transpose-dual to right multiples. -/
theorem isLeftMultiple_iff_transpose {A M : Matrix ι ι ℤ} :
    A.IsLeftMultiple M ↔ Aᵀ.IsRightMultiple Mᵀ := by
  rw [isLeftMultiple_iff, isRightMultiple_iff, det_transpose, isRightDivisor_iff_transpose]

/-- For nonsingular `M`, `A.IsLeftMultiple M` iff `A = P * M` with `P.det ≠ 0`. -/
theorem isLeftMultiple_iff_exists_mul_det_ne_zero {A M : Matrix ι ι ℤ} (hM : M.det ≠ 0) :
    A.IsLeftMultiple M ↔ ∃ P : Matrix ι ι ℤ, P.det ≠ 0 ∧ A = P * M :=
  ⟨fun ⟨hA, P, hP⟩ ↦ ⟨P, fun hP0 ↦ hA (by rw [hP, det_mul, hP0, zero_mul]), hP⟩,
   fun ⟨P, hP, hEq⟩ ↦ ⟨by rw [hEq, det_mul]; exact mul_ne_zero hP hM, P, hEq⟩⟩

end Decidable
end DivisorsAndMultiples

/-! ### 2. Greatest common left and right divisors and Bezout's identity -/

section GreatestCommonDivisors
variable {ι : Type*} [Fintype ι]

/-- `A` is a common left divisor of `M` and `N`. -/
def IsCommonLeftDivisor (A M N : Matrix ι ι ℤ) : Prop := A.IsLeftDivisor M ∧ A.IsLeftDivisor N

/-- Definitional equation for `Matrix.IsCommonLeftDivisor`. -/
theorem isCommonLeftDivisor_def (A M N : Matrix ι ι ℤ) :
    A.IsCommonLeftDivisor M N = (A.IsLeftDivisor M ∧ A.IsLeftDivisor N) := propext Iff.rfl

/-- Simp characterization of `Matrix.IsCommonLeftDivisor`. -/
@[simp, grind =] theorem isCommonLeftDivisor_iff {A M N : Matrix ι ι ℤ} :
    A.IsCommonLeftDivisor M N ↔ A.IsLeftDivisor M ∧ A.IsLeftDivisor N := Iff.rfl

/-- `G` is a greatest common left divisor (`gcld`) of `M` and `N`. -/
def IsGcld (M N G : Matrix ι ι ℤ) : Prop :=
  G.IsLeftDivisor M ∧ G.IsLeftDivisor N ∧
    ∀ C : Matrix ι ι ℤ, C.IsLeftDivisor M → C.IsLeftDivisor N → C.IsLeftDivisor G

/-- Definitional equation for `Matrix.IsGcld`. -/
theorem isGcld_def (M N G : Matrix ι ι ℤ) :
    M.IsGcld N G = (G.IsLeftDivisor M ∧ G.IsLeftDivisor N ∧
      ∀ C : Matrix ι ι ℤ, C.IsLeftDivisor M → C.IsLeftDivisor N → C.IsLeftDivisor G) :=
  propext Iff.rfl

/-- Simp characterization of `Matrix.IsGcld`. -/
@[simp, grind =] theorem isGcld_iff {M N G : Matrix ι ι ℤ} :
    M.IsGcld N G ↔ G.IsLeftDivisor M ∧ G.IsLeftDivisor N ∧
      ∀ C : Matrix ι ι ℤ, C.IsLeftDivisor M → C.IsLeftDivisor N → C.IsLeftDivisor G := Iff.rfl

/-- Symmetry of `Matrix.IsGcld` in its first two arguments. -/
theorem IsGcld.symm {M N G : Matrix ι ι ℤ} (h : M.IsGcld N G) : N.IsGcld M G :=
  ⟨h.2.1, h.1, fun C hCN hCM ↦ h.2.2 C hCM hCN⟩

/-- `G` is a greatest common left divisor of an indexed family `M : κ → Matrix ι ι ℤ`. -/
def IsGcldFamily {κ : Type*} (M : κ → Matrix ι ι ℤ) (G : Matrix ι ι ℤ) : Prop :=
  (∀ k, G.IsLeftDivisor (M k)) ∧
    ∀ C : Matrix ι ι ℤ, (∀ k, C.IsLeftDivisor (M k)) → C.IsLeftDivisor G

/-- Definitional equation for `Matrix.IsGcldFamily`. -/
theorem isGcldFamily_def {κ : Type*} (M : κ → Matrix ι ι ℤ) (G : Matrix ι ι ℤ) :
    IsGcldFamily M G = ((∀ k, G.IsLeftDivisor (M k)) ∧
      ∀ C : Matrix ι ι ℤ, (∀ k, C.IsLeftDivisor (M k)) → C.IsLeftDivisor G) := propext Iff.rfl

/-- Simp characterization of `Matrix.IsGcldFamily`. -/
@[simp, grind =] theorem isGcldFamily_iff {κ : Type*} {M : κ → Matrix ι ι ℤ} {G : Matrix ι ι ℤ} :
    IsGcldFamily M G ↔ (∀ k, G.IsLeftDivisor (M k)) ∧
      ∀ C : Matrix ι ι ℤ, (∀ k, C.IsLeftDivisor (M k)) → C.IsLeftDivisor G := Iff.rfl

/-- `A` is a common right divisor of `M` and `N`. -/
def IsCommonRightDivisor (A M N : Matrix ι ι ℤ) : Prop := A.IsRightDivisor M ∧ A.IsRightDivisor N

/-- Definitional equation for `Matrix.IsCommonRightDivisor`. -/
theorem isCommonRightDivisor_def (A M N : Matrix ι ι ℤ) :
    A.IsCommonRightDivisor M N = (A.IsRightDivisor M ∧ A.IsRightDivisor N) := propext Iff.rfl

/-- Simp characterization of `Matrix.IsCommonRightDivisor`. -/
@[simp, grind =] theorem isCommonRightDivisor_iff {A M N : Matrix ι ι ℤ} :
    A.IsCommonRightDivisor M N ↔ A.IsRightDivisor M ∧ A.IsRightDivisor N := Iff.rfl

/-- Common right divisors correspond under transpose to common left divisors. -/
theorem isCommonRightDivisor_iff_transpose {A M N : Matrix ι ι ℤ} :
    A.IsCommonRightDivisor M N ↔ Aᵀ.IsCommonLeftDivisor Mᵀ Nᵀ := by
  simp only [isCommonRightDivisor_iff, isCommonLeftDivisor_iff, isRightDivisor_iff_transpose]

/-- `G` is a greatest common right divisor (`gcrd`) of `M` and `N`. -/
def IsGcrd (M N G : Matrix ι ι ℤ) : Prop :=
  G.IsRightDivisor M ∧ G.IsRightDivisor N ∧
    ∀ C : Matrix ι ι ℤ, C.IsRightDivisor M → C.IsRightDivisor N → C.IsRightDivisor G

/-- Definitional equation for `Matrix.IsGcrd`. -/
theorem isGcrd_def (M N G : Matrix ι ι ℤ) :
    M.IsGcrd N G = (G.IsRightDivisor M ∧ G.IsRightDivisor N ∧
      ∀ C : Matrix ι ι ℤ, C.IsRightDivisor M → C.IsRightDivisor N → C.IsRightDivisor G) :=
  propext Iff.rfl

/-- Simp characterization of `Matrix.IsGcrd`. -/
@[simp, grind =] theorem isGcrd_iff {M N G : Matrix ι ι ℤ} :
    M.IsGcrd N G ↔ G.IsRightDivisor M ∧ G.IsRightDivisor N ∧
      ∀ C : Matrix ι ι ℤ, C.IsRightDivisor M → C.IsRightDivisor N → C.IsRightDivisor G := Iff.rfl

/-- Transpose duality between `IsGcrd` and `IsGcld`. -/
theorem isGcrd_iff_transpose {M N G : Matrix ι ι ℤ} : M.IsGcrd N G ↔ Mᵀ.IsGcld Nᵀ Gᵀ := by
  simp only [isGcrd_iff, isGcld_iff, isRightDivisor_iff_transpose]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h C hCM hCN ↦ ?_, fun h C hCM hCN ↦ h Cᵀ hCM hCN⟩
  simpa using h Cᵀ (by simpa using hCM) (by simpa using hCN)

/-- Symmetry of `Matrix.IsGcrd` in its first two arguments. -/
theorem IsGcrd.symm {M N G : Matrix ι ι ℤ} (h : M.IsGcrd N G) : N.IsGcrd M G :=
  ⟨h.2.1, h.1, fun C hCN hCM ↦ h.2.2 C hCM hCN⟩

/-- `G` is a greatest common right divisor of an indexed family `M : κ → Matrix ι ι ℤ`. -/
def IsGcrdFamily {κ : Type*} (M : κ → Matrix ι ι ℤ) (G : Matrix ι ι ℤ) : Prop :=
  (∀ k, G.IsRightDivisor (M k)) ∧
    ∀ C : Matrix ι ι ℤ, (∀ k, C.IsRightDivisor (M k)) → C.IsRightDivisor G

/-- Definitional equation for `Matrix.IsGcrdFamily`. -/
theorem isGcrdFamily_def {κ : Type*} (M : κ → Matrix ι ι ℤ) (G : Matrix ι ι ℤ) :
    IsGcrdFamily M G = ((∀ k, G.IsRightDivisor (M k)) ∧
      ∀ C : Matrix ι ι ℤ, (∀ k, C.IsRightDivisor (M k)) → C.IsRightDivisor G) := propext Iff.rfl

/-- Simp characterization of `Matrix.IsGcrdFamily`. -/
@[simp, grind =] theorem isGcrdFamily_iff {κ : Type*} {M : κ → Matrix ι ι ℤ} {G : Matrix ι ι ℤ} :
    IsGcrdFamily M G ↔ (∀ k, G.IsRightDivisor (M k)) ∧
      ∀ C : Matrix ι ι ℤ, (∀ k, C.IsRightDivisor (M k)) → C.IsRightDivisor G := Iff.rfl

/-- Transpose duality between `IsGcrdFamily` and `IsGcldFamily`. -/
theorem isGcrdFamily_iff_transpose {κ : Type*} {M : κ → Matrix ι ι ℤ} {G : Matrix ι ι ℤ} :
    IsGcrdFamily M G ↔ IsGcldFamily (fun k ↦ (M k)ᵀ) Gᵀ := by
  simp only [isGcrdFamily_iff, isGcldFamily_iff, isRightDivisor_iff_transpose]
  refine and_congr_right fun _ ↦ ⟨fun h C hC ↦ ?_, fun h C hC ↦ h Cᵀ hC⟩
  simpa using h Cᵀ fun k ↦ by simpa using hC k

/-- `G` is a `gcld` of `M` and `N` iff `G.intLatticeSubgroup` equals the sum of their lattices. -/
theorem isGcld_iff_intLatticeSubgroup_eq_sup {M N G : Matrix ι ι ℤ} :
    M.IsGcld N G ↔ G.intLatticeSubgroup = M.intLatticeSubgroup ⊔ N.intLatticeSubgroup := by
  simp only [isGcld_iff, isLeftDivisor_iff_intLatticeSubgroup_le]
  refine ⟨fun ⟨hM, hN, hmax⟩ ↦ le_antisymm ?_ (sup_le hM hN),
    fun hEq ↦ ⟨hEq ▸ le_sup_left, hEq ▸ le_sup_right, fun C hCM hCN ↦ hEq ▸ sup_le hCM hCN⟩⟩
  let L := M.intLatticeSubgroup ⊔ N.intLatticeSubgroup
  simpa [L] using hmax L.intLatticeMatrix (by simp [L]) (by simp [L])

/-- `G` is a `gcld` of a family `M` iff `L_G = ⨆ k, (M k).intLatticeSubgroup`. -/
theorem isGcldFamily_iff_intLatticeSubgroup_eq_iSup {κ : Type*}
    {M : κ → Matrix ι ι ℤ} {G : Matrix ι ι ℤ} :
    IsGcldFamily M G ↔ G.intLatticeSubgroup = ⨆ k, (M k).intLatticeSubgroup := by
  simp only [isGcldFamily_iff, isLeftDivisor_iff_intLatticeSubgroup_le]
  let f : κ → AddSubgroup (ι → ℤ) := fun k ↦ (M k).intLatticeSubgroup
  refine ⟨fun ⟨hdiv, hmax⟩ ↦ le_antisymm ?_ (iSup_le hdiv),
    fun hEq ↦ ⟨fun k ↦ hEq ▸ le_iSup f k, fun C hC ↦ hEq ▸ iSup_le hC⟩⟩
  let L := ⨆ k, f k
  simpa [L, f] using hmax L.intLatticeMatrix fun k ↦ by
    rw [AddSubgroup.intLatticeMatrix_spec]; exact le_iSup f k

/-- Every pair of square integer matrices admits a greatest common left divisor. -/
theorem exists_isGcld (M N : Matrix ι ι ℤ) : ∃ G : Matrix ι ι ℤ, M.IsGcld N G :=
  ⟨(M.intLatticeSubgroup ⊔ N.intLatticeSubgroup).intLatticeMatrix,
   isGcld_iff_intLatticeSubgroup_eq_sup.mpr (AddSubgroup.intLatticeMatrix_spec _)⟩

/-- Every family of square integer matrices admits a greatest common left divisor. -/
theorem exists_isGcldFamily {κ : Type*} (M : κ → Matrix ι ι ℤ) :
    ∃ G : Matrix ι ι ℤ, IsGcldFamily M G :=
  ⟨(⨆ k, (M k).intLatticeSubgroup).intLatticeMatrix,
   isGcldFamily_iff_intLatticeSubgroup_eq_iSup.mpr (AddSubgroup.intLatticeMatrix_spec _)⟩

/-- Every pair of square integer matrices admits a greatest common right divisor. -/
theorem exists_isGcrd (M N : Matrix ι ι ℤ) : ∃ G : Matrix ι ι ℤ, M.IsGcrd N G := by
  obtain ⟨G, hG⟩ := exists_isGcld Mᵀ Nᵀ
  exact ⟨Gᵀ, isGcrd_iff_transpose.mpr (by simpa using hG)⟩

/-- Every family of square integer matrices admits a greatest common right divisor. -/
theorem exists_isGcrdFamily {κ : Type*} (M : κ → Matrix ι ι ℤ) :
    ∃ G : Matrix ι ι ℤ, IsGcrdFamily M G := by
  obtain ⟨G, hG⟩ := exists_isGcldFamily fun k ↦ (M k)ᵀ
  exact ⟨Gᵀ, isGcrdFamily_iff_transpose.mpr (by simpa using hG)⟩

/-- **Bezout's identity for `IsGcld`.** Any `gcld` `G` of `M, N` is `M * P + N * Q`. -/
theorem bezout_of_isGcld {M N G : Matrix ι ι ℤ} (hG : M.IsGcld N G) :
    ∃ P Q : Matrix ι ι ℤ, M * P + N * Q = G := by
  classical
  have hsup := isGcld_iff_intLatticeSubgroup_eq_sup.mp hG
  have hcol : ∀ j : ι, ∃ p q : ι → ℤ, M *ᵥ p + N *ᵥ q = G.col j := fun j ↦ by
    have hmem : G *ᵥ Pi.single j 1 ∈ M.intLatticeSubgroup ⊔ N.intLatticeSubgroup :=
      hsup ▸ ⟨Pi.single j 1, rfl⟩
    rw [mulVec_single_one] at hmem
    rcases AddSubgroup.mem_sup.mp hmem with ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, huv⟩
    exact ⟨p, q, huv⟩
  choose p q hpq using hcol
  refine ⟨Matrix.of fun i j ↦ p j i, Matrix.of fun i j ↦ q j i, Matrix.ext fun i j ↦ ?_⟩
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.add_apply, Matrix.col] using
    congrFun (hpq j) i

/-- Bezout characterization of `Matrix.IsGcld`. -/
theorem isGcld_iff_bezout {M N G : Matrix ι ι ℤ} :
    M.IsGcld N G ↔
      G.IsLeftDivisor M ∧ G.IsLeftDivisor N ∧ ∃ P Q : Matrix ι ι ℤ, M * P + N * Q = G := by
  refine ⟨fun hG ↦ ⟨hG.1, hG.2.1, bezout_of_isGcld hG⟩, fun ⟨hGM, hGN, P, Q, hPQ⟩ ↦ ?_⟩
  refine ⟨hGM, hGN, fun C ⟨X, hX⟩ ⟨Y, hY⟩ ↦ ⟨X * P + Y * Q, ?_⟩⟩
  rw [← hPQ, hX, hY, mul_add, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **Bezout's identity for `IsGcrd`.** Any `gcrd` `G` of `M, N` is `P * M + Q * N`. -/
theorem bezout_of_isGcrd {M N G : Matrix ι ι ℤ} (hG : M.IsGcrd N G) :
    ∃ P Q : Matrix ι ι ℤ, P * M + Q * N = G := by
  obtain ⟨P, Q, hPQ⟩ := bezout_of_isGcld (isGcrd_iff_transpose.mp hG)
  exact ⟨Pᵀ, Qᵀ, by simpa [transpose_add, transpose_mul] using congrArg transpose hPQ⟩

section Decidable
variable [DecidableEq ι]

/-- If `M.det ≠ 0` or `N.det ≠ 0`, then any `gcld` `G` of `M` and `N` satisfies `G.det ≠ 0`. -/
theorem IsGcld.det_ne_zero {M N G : Matrix ι ι ℤ} (hG : M.IsGcld N G)
    (hMN : M.det ≠ 0 ∨ N.det ≠ 0) : G.det ≠ 0 := by
  rcases hMN with hM | hN
  · rcases hG.1 with ⟨K, hK⟩; exact fun h0 ↦ hM (by rw [hK, det_mul, h0, zero_mul])
  · rcases hG.2.1 with ⟨K, hK⟩; exact fun h0 ↦ hN (by rw [hK, det_mul, h0, zero_mul])

private lemma exists_mul_isUnit_det_of_mutual_leftDivisor {A B : Matrix ι ι ℤ}
    (hA : A.det ≠ 0) (hAB : A.IsLeftDivisor B) (hBA : B.IsLeftDivisor A) :
    ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ B = A * U := by
  rcases hAB with ⟨U, rfl⟩; rcases hBA with ⟨V, hV⟩
  refine ⟨U, IsUnit.of_mul_eq_one V.det ?_, rfl⟩
  apply mul_left_cancel₀ hA
  calc A.det * (U.det * V.det) = (A * U * V).det := by simp [det_mul, mul_assoc]
    _ = A.det * 1 := by rw [← hV, mul_one]

/-- Any two `gcld`s of `M` and `N` with `G.det ≠ 0` differ by right unimodular multiplication. -/
theorem IsGcld.exists_mul_isUnit_det {M N G G' : Matrix ι ι ℤ}
    (hG : M.IsGcld N G) (hG' : M.IsGcld N G') (hdet : G.det ≠ 0) :
    ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ G' = G * U :=
  exists_mul_isUnit_det_of_mutual_leftDivisor hdet (hG'.2.2 G hG.1 hG.2.1)
    (hG.2.2 G' hG'.1 hG'.2.1)

/-- For `G.det ≠ 0` with `M.IsGcld N G`, `M.IsGcld N G'` iff `G' = G * U` with `IsUnit U.det`. -/
theorem isGcld_iff_exists_mul_isUnit_det {M N G G' : Matrix ι ι ℤ}
    (hG : M.IsGcld N G) (hdet : G.det ≠ 0) :
    M.IsGcld N G' ↔ ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ G' = G * U := by
  refine ⟨fun hG' ↦ hG.exists_mul_isUnit_det hG' hdet, fun ⟨U, hU, hEq⟩ ↦ ?_⟩
  rw [hEq, isGcld_iff_intLatticeSubgroup_eq_sup, intLatticeSubgroup_mul_of_isUnit_det hU]
  exact isGcld_iff_intLatticeSubgroup_eq_sup.mp hG

/-- Every common left divisor `C` of `M` and `N` satisfies `|det C| ∣ |det G|` for a `gcld` `G`. -/
theorem IsGcld.natAbs_det_dvd {M N G C : Matrix ι ι ℤ}
    (hG : M.IsGcld N G) (hCM : C.IsLeftDivisor M) (hCN : C.IsLeftDivisor N) :
    C.det.natAbs ∣ G.det.natAbs := (hG.2.2 C hCM hCN).natAbs_det_dvd

/-- Every common left divisor `C` of `M, N` (not both singular) has `|det C| ≤ |det G|`. -/
theorem IsGcld.natAbs_det_le {M N G C : Matrix ι ι ℤ}
    (hG : M.IsGcld N G) (hMN : M.det ≠ 0 ∨ N.det ≠ 0)
    (hCM : C.IsLeftDivisor M) (hCN : C.IsLeftDivisor N) :
    C.det.natAbs ≤ G.det.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr (hG.det_ne_zero hMN)) (hG.natAbs_det_dvd hCM hCN)

end Decidable
end GreatestCommonDivisors

/-! ### 3. Least common right and left multiples -/

section LeastCommonMultiples
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `R` is a nonsingular common right multiple of `M` and `N`. -/
def IsCommonRightMultiple (R M N : Matrix ι ι ℤ) : Prop :=
  R.IsRightMultiple M ∧ R.IsRightMultiple N

/-- Definitional equation for `Matrix.IsCommonRightMultiple`. -/
theorem isCommonRightMultiple_def (R M N : Matrix ι ι ℤ) :
    R.IsCommonRightMultiple M N = (R.IsRightMultiple M ∧ R.IsRightMultiple N) := propext Iff.rfl

/-- Simp characterization of `Matrix.IsCommonRightMultiple`. -/
@[simp, grind =] theorem isCommonRightMultiple_iff {R M N : Matrix ι ι ℤ} :
    R.IsCommonRightMultiple M N ↔ R.IsRightMultiple M ∧ R.IsRightMultiple N := Iff.rfl

/-- `R` is a least common right multiple (`lcrm`) of `M` and `N`. -/
def IsLcrm (M N R : Matrix ι ι ℤ) : Prop :=
  R.IsRightMultiple M ∧ R.IsRightMultiple N ∧
    ∀ C : Matrix ι ι ℤ, C.IsRightMultiple M → C.IsRightMultiple N → C.IsRightMultiple R

/-- Definitional equation for `Matrix.IsLcrm`. -/
theorem isLcrm_def (M N R : Matrix ι ι ℤ) :
    M.IsLcrm N R = (R.IsRightMultiple M ∧ R.IsRightMultiple N ∧
      ∀ C : Matrix ι ι ℤ, C.IsRightMultiple M → C.IsRightMultiple N → C.IsRightMultiple R) :=
  propext Iff.rfl

/-- Simp characterization of `Matrix.IsLcrm`. -/
@[simp, grind =] theorem isLcrm_iff {M N R : Matrix ι ι ℤ} :
    M.IsLcrm N R ↔ R.IsRightMultiple M ∧ R.IsRightMultiple N ∧
      ∀ C : Matrix ι ι ℤ, C.IsRightMultiple M → C.IsRightMultiple N → C.IsRightMultiple R :=
  Iff.rfl

/-- Symmetry of `Matrix.IsLcrm` in its first two arguments. -/
theorem IsLcrm.symm {M N R : Matrix ι ι ℤ} (h : M.IsLcrm N R) : N.IsLcrm M R :=
  ⟨h.2.1, h.1, fun C hCN hCM ↦ h.2.2 C hCM hCN⟩

/-- `R` is a least common right multiple of an indexed family `M : κ → Matrix ι ι ℤ`. -/
def IsLcrmFamily {κ : Type*} (M : κ → Matrix ι ι ℤ) (R : Matrix ι ι ℤ) : Prop :=
  R.det ≠ 0 ∧ (∀ k, (M k).IsLeftDivisor R) ∧
    ∀ C : Matrix ι ι ℤ, C.det ≠ 0 → (∀ k, (M k).IsLeftDivisor C) → R.IsLeftDivisor C

/-- Definitional equation for `Matrix.IsLcrmFamily`. -/
theorem isLcrmFamily_def {κ : Type*} (M : κ → Matrix ι ι ℤ) (R : Matrix ι ι ℤ) :
    IsLcrmFamily M R = (R.det ≠ 0 ∧ (∀ k, (M k).IsLeftDivisor R) ∧
      ∀ C : Matrix ι ι ℤ, C.det ≠ 0 → (∀ k, (M k).IsLeftDivisor C) → R.IsLeftDivisor C) :=
  propext Iff.rfl

/-- Simp characterization of `Matrix.IsLcrmFamily`. -/
@[simp, grind =] theorem isLcrmFamily_iff {κ : Type*} {M : κ → Matrix ι ι ℤ} {R : Matrix ι ι ℤ} :
    IsLcrmFamily M R ↔ R.det ≠ 0 ∧ (∀ k, (M k).IsLeftDivisor R) ∧
      ∀ C : Matrix ι ι ℤ, C.det ≠ 0 → (∀ k, (M k).IsLeftDivisor C) → R.IsLeftDivisor C := Iff.rfl

/-- `R` is a nonsingular common left multiple of `M` and `N`. -/
def IsCommonLeftMultiple (R M N : Matrix ι ι ℤ) : Prop :=
  R.IsLeftMultiple M ∧ R.IsLeftMultiple N

/-- Definitional equation for `Matrix.IsCommonLeftMultiple`. -/
theorem isCommonLeftMultiple_def (R M N : Matrix ι ι ℤ) :
    R.IsCommonLeftMultiple M N = (R.IsLeftMultiple M ∧ R.IsLeftMultiple N) := propext Iff.rfl

/-- Simp characterization of `Matrix.IsCommonLeftMultiple`. -/
@[simp, grind =] theorem isCommonLeftMultiple_iff {R M N : Matrix ι ι ℤ} :
    R.IsCommonLeftMultiple M N ↔ R.IsLeftMultiple M ∧ R.IsLeftMultiple N := Iff.rfl

/-- Common left multiples correspond under transpose to common right multiples. -/
theorem isCommonLeftMultiple_iff_transpose {R M N : Matrix ι ι ℤ} :
    R.IsCommonLeftMultiple M N ↔ Rᵀ.IsCommonRightMultiple Mᵀ Nᵀ := by
  simp only [isCommonLeftMultiple_iff, isCommonRightMultiple_iff, isLeftMultiple_iff_transpose]

/-- `R` is a least common left multiple (`lclm`) of `M` and `N`. -/
def IsLclm (M N R : Matrix ι ι ℤ) : Prop :=
  R.IsLeftMultiple M ∧ R.IsLeftMultiple N ∧
    ∀ C : Matrix ι ι ℤ, C.IsLeftMultiple M → C.IsLeftMultiple N → C.IsLeftMultiple R

/-- Definitional equation for `Matrix.IsLclm`. -/
theorem isLclm_def (M N R : Matrix ι ι ℤ) :
    M.IsLclm N R = (R.IsLeftMultiple M ∧ R.IsLeftMultiple N ∧
      ∀ C : Matrix ι ι ℤ, C.IsLeftMultiple M → C.IsLeftMultiple N → C.IsLeftMultiple R) :=
  propext Iff.rfl

/-- Simp characterization of `Matrix.IsLclm`. -/
@[simp, grind =] theorem isLclm_iff {M N R : Matrix ι ι ℤ} :
    M.IsLclm N R ↔ R.IsLeftMultiple M ∧ R.IsLeftMultiple N ∧
      ∀ C : Matrix ι ι ℤ, C.IsLeftMultiple M → C.IsLeftMultiple N → C.IsLeftMultiple R :=
  Iff.rfl

/-- Symmetry of `Matrix.IsLclm` in its first two arguments. -/
theorem IsLclm.symm {M N R : Matrix ι ι ℤ} (h : M.IsLclm N R) : N.IsLclm M R :=
  ⟨h.2.1, h.1, fun C hCN hCM ↦ h.2.2 C hCM hCN⟩

/-- Transpose duality between `IsLclm` and `IsLcrm`. -/
theorem isLclm_iff_transpose {M N R : Matrix ι ι ℤ} : M.IsLclm N R ↔ Mᵀ.IsLcrm Nᵀ Rᵀ := by
  simp only [isLclm_iff, isLcrm_iff, isLeftMultiple_iff_transpose]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h C hCM hCN ↦ ?_, fun h C hCM hCN ↦ h Cᵀ hCM hCN⟩
  simpa using h Cᵀ (by simpa using hCM) (by simpa using hCN)

/-- `R` is a least common left multiple of an indexed family `M : κ → Matrix ι ι ℤ`. -/
def IsLclmFamily {κ : Type*} (M : κ → Matrix ι ι ℤ) (R : Matrix ι ι ℤ) : Prop :=
  R.det ≠ 0 ∧ (∀ k, (M k).IsRightDivisor R) ∧
    ∀ C : Matrix ι ι ℤ, C.det ≠ 0 → (∀ k, (M k).IsRightDivisor C) → R.IsRightDivisor C

/-- Definitional equation for `Matrix.IsLclmFamily`. -/
theorem isLclmFamily_def {κ : Type*} (M : κ → Matrix ι ι ℤ) (R : Matrix ι ι ℤ) :
    IsLclmFamily M R = (R.det ≠ 0 ∧ (∀ k, (M k).IsRightDivisor R) ∧
      ∀ C : Matrix ι ι ℤ, C.det ≠ 0 → (∀ k, (M k).IsRightDivisor C) → R.IsRightDivisor C) :=
  propext Iff.rfl

/-- Simp characterization of `Matrix.IsLclmFamily`. -/
@[simp, grind =] theorem isLclmFamily_iff {κ : Type*} {M : κ → Matrix ι ι ℤ} {R : Matrix ι ι ℤ} :
    IsLclmFamily M R ↔ R.det ≠ 0 ∧ (∀ k, (M k).IsRightDivisor R) ∧
      ∀ C : Matrix ι ι ℤ, C.det ≠ 0 → (∀ k, (M k).IsRightDivisor C) → R.IsRightDivisor C :=
  Iff.rfl

/-- Transpose duality between `IsLclmFamily` and `IsLcrmFamily`. -/
theorem isLclmFamily_iff_transpose {κ : Type*} {M : κ → Matrix ι ι ℤ} {R : Matrix ι ι ℤ} :
    IsLclmFamily M R ↔ IsLcrmFamily (fun k ↦ (M k)ᵀ) Rᵀ := by
  simp only [isLclmFamily_iff, isLcrmFamily_iff, det_transpose, isRightDivisor_iff_transpose]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h C hCdet hC ↦ ?_, fun h C hCdet hC ↦ h Cᵀ (by simpa using hCdet) hC⟩
  simpa using h Cᵀ (by simpa using hCdet) fun k ↦ by simpa using hC k

private lemma finiteIndex_intLatticeSubgroup {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    A.intLatticeSubgroup.FiniteIndex :=
  AddSubgroup.finiteIndex_iff.mpr
    (by rw [index_intLatticeSubgroup hA]; exact Int.natAbs_ne_zero.mpr hA)

private lemma det_ne_zero_of_finiteIndex_intLatticeSubgroup {A : Matrix ι ι ℤ}
    (hfin : A.intLatticeSubgroup.FiniteIndex) : A.det ≠ 0 := by
  intro hdet
  have hlin : LinearMap.det A.mulVecLin = 0 := by
    rw [Matrix.det_mulVecLin, hdet]
  have : Infinite ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) :=
    LinearMap.infinite_quotient_range_of_det_eq_zero hlin
  have : Finite ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin) := by
    change Finite ((ι → ℤ) ⧸ A.intLatticeSubgroup)
    exact AddSubgroup.finite_quotient_of_finiteIndex
  exact not_finite ((ι → ℤ) ⧸ LinearMap.range A.mulVecLin)

/-- For nonsingular `M, N`, `R` is an `lcrm` iff `R.intLatticeSubgroup` is their intersection. -/
theorem isLcrm_iff_intLatticeSubgroup_eq_inf {M N R : Matrix ι ι ℤ}
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    M.IsLcrm N R ↔ R.intLatticeSubgroup = M.intLatticeSubgroup ⊓ N.intLatticeSubgroup := by
  have := finiteIndex_intLatticeSubgroup hM
  have := finiteIndex_intLatticeSubgroup hN
  let L := M.intLatticeSubgroup ⊓ N.intLatticeSubgroup
  have hLfin : L.FiniteIndex := inferInstance
  refine ⟨fun ⟨⟨_, hMR⟩, ⟨_, hNR⟩, hmin⟩ ↦ le_antisymm
    (le_inf (isLeftDivisor_iff_intLatticeSubgroup_le.mp hMR)
      (isLeftDivisor_iff_intLatticeSubgroup_le.mp hNR)) ?_, fun hEq ↦ ?_⟩
  · let C := L.intLatticeMatrix
    have hCdet : C.det ≠ 0 :=
      det_ne_zero_of_finiteIndex_intLatticeSubgroup (by simpa [C] using hLfin)
    have hRC := (hmin C ⟨hCdet, isLeftDivisor_iff_intLatticeSubgroup_le.mpr (by simp [C, L])⟩
      ⟨hCdet, isLeftDivisor_iff_intLatticeSubgroup_le.mpr (by simp [C, L])⟩).2
    simpa [C, L] using isLeftDivisor_iff_intLatticeSubgroup_le.mp hRC
  · have hRdet : R.det ≠ 0 := det_ne_zero_of_finiteIndex_intLatticeSubgroup (hEq.symm ▸ hLfin)
    refine ⟨⟨hRdet, isLeftDivisor_iff_intLatticeSubgroup_le.mpr (hEq ▸ inf_le_left)⟩,
      ⟨hRdet, isLeftDivisor_iff_intLatticeSubgroup_le.mpr (hEq ▸ inf_le_right)⟩, ?_⟩
    rintro C ⟨hCdet, hCM⟩ ⟨_, hCN⟩
    exact ⟨hCdet, isLeftDivisor_iff_intLatticeSubgroup_le.mpr (hEq ▸ le_inf
      (isLeftDivisor_iff_intLatticeSubgroup_le.mp hCM)
      (isLeftDivisor_iff_intLatticeSubgroup_le.mp hCN))⟩

/-- For a finite family of nonsingular matrices, `IsLcrmFamily M R` iff `L_R = ⨅ k, L_{M k}`. -/
theorem isLcrmFamily_iff_intLatticeSubgroup_eq_iInf {κ : Type*} [Finite κ]
    {M : κ → Matrix ι ι ℤ} {R : Matrix ι ι ℤ} (hM : ∀ k, (M k).det ≠ 0) :
    IsLcrmFamily M R ↔ R.intLatticeSubgroup = ⨅ k, (M k).intLatticeSubgroup := by
  let f : κ → AddSubgroup (ι → ℤ) := fun k ↦ (M k).intLatticeSubgroup
  let L := ⨅ k, f k
  have hLfin : L.FiniteIndex :=
    AddSubgroup.finiteIndex_iInf fun k ↦ finiteIndex_intLatticeSubgroup (hM k)
  refine ⟨fun ⟨_, hMR, hmin⟩ ↦ le_antisymm
    (le_iInf fun k ↦ isLeftDivisor_iff_intLatticeSubgroup_le.mp (hMR k)) ?_, fun hEq ↦ ?_⟩
  · let C := L.intLatticeMatrix
    have hCdet : C.det ≠ 0 :=
      det_ne_zero_of_finiteIndex_intLatticeSubgroup (by simpa [C] using hLfin)
    have hRC := hmin C hCdet fun k ↦ isLeftDivisor_iff_intLatticeSubgroup_le.mpr
      (by rw [AddSubgroup.intLatticeMatrix_spec]; exact iInf_le f k)
    simpa [C, L, f] using isLeftDivisor_iff_intLatticeSubgroup_le.mp hRC
  · have hRdet : R.det ≠ 0 := det_ne_zero_of_finiteIndex_intLatticeSubgroup (hEq.symm ▸ hLfin)
    exact ⟨hRdet, fun k ↦ isLeftDivisor_iff_intLatticeSubgroup_le.mpr (hEq ▸ iInf_le f k),
      fun C _ hC ↦ isLeftDivisor_iff_intLatticeSubgroup_le.mpr
        (hEq ▸ le_iInf fun k ↦ isLeftDivisor_iff_intLatticeSubgroup_le.mp (hC k))⟩

/-- Any two nonsingular square integer matrices admit a least common right multiple. -/
theorem exists_isLcrm {M N : Matrix ι ι ℤ} (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∃ R : Matrix ι ι ℤ, M.IsLcrm N R :=
  ⟨(M.intLatticeSubgroup ⊓ N.intLatticeSubgroup).intLatticeMatrix,
   (isLcrm_iff_intLatticeSubgroup_eq_inf hM hN).mpr (AddSubgroup.intLatticeMatrix_spec _)⟩

/-- Every finite family of nonsingular square integer matrices admits an `lcrm`. -/
theorem exists_isLcrmFamily {κ : Type*} [Finite κ] {M : κ → Matrix ι ι ℤ}
    (hM : ∀ k, (M k).det ≠ 0) : ∃ R : Matrix ι ι ℤ, IsLcrmFamily M R :=
  ⟨(⨅ k, (M k).intLatticeSubgroup).intLatticeMatrix,
   (isLcrmFamily_iff_intLatticeSubgroup_eq_iInf hM).mpr (AddSubgroup.intLatticeMatrix_spec _)⟩

/-- Any two nonsingular square integer matrices admit a least common left multiple. -/
theorem exists_isLclm {M N : Matrix ι ι ℤ} (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    ∃ R : Matrix ι ι ℤ, M.IsLclm N R := by
  obtain ⟨R, hR⟩ := exists_isLcrm (det_transpose M ▸ hM) (det_transpose N ▸ hN)
  exact ⟨Rᵀ, isLclm_iff_transpose.mpr (by simpa using hR)⟩

/-- Every finite family of nonsingular square integer matrices admits an `lclm`. -/
theorem exists_isLclmFamily {κ : Type*} [Finite κ] {M : κ → Matrix ι ι ℤ}
    (hM : ∀ k, (M k).det ≠ 0) : ∃ R : Matrix ι ι ℤ, IsLclmFamily M R := by
  obtain ⟨R, hR⟩ := exists_isLcrmFamily (M := fun k ↦ (M k)ᵀ) fun k ↦ det_transpose (M k) ▸ hM k
  exact ⟨Rᵀ, isLclmFamily_iff_transpose.mpr (by simpa using hR)⟩

/-- Any two `lcrm`s of `M` and `N` differ by right multiplication by a unimodular matrix. -/
theorem IsLcrm.exists_mul_isUnit_det {M N R R' : Matrix ι ι ℤ}
    (hR : M.IsLcrm N R) (hR' : M.IsLcrm N R') :
    ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ R' = R * U :=
  exists_mul_isUnit_det_of_mutual_leftDivisor hR.1.1 (hR.2.2 R' hR'.1 hR'.2.1).2
    (hR'.2.2 R hR.1 hR.2.1).2

/-- Given `hR : M.IsLcrm N R`, `M.IsLcrm N R'` iff `R' = R * U` with `IsUnit U.det`. -/
theorem isLcrm_iff_exists_mul_isUnit_det {M N R R' : Matrix ι ι ℤ} (hR : M.IsLcrm N R) :
    M.IsLcrm N R' ↔ ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ R' = R * U := by
  refine ⟨fun hR' ↦ hR.exists_mul_isUnit_det hR', fun ⟨U, hU, hEq⟩ ↦ ?_⟩
  subst hEq
  have hRU : (R * U).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hR.1.1 hU.ne_zero
  have hRRU : R.IsLeftDivisor (R * U) := ⟨U, rfl⟩
  have hRUR : (R * U).IsLeftDivisor R :=
    ⟨U⁻¹, by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv U hU, Matrix.mul_one]⟩
  exact ⟨⟨hRU, hR.1.2.trans hRRU⟩, ⟨hRU, hR.2.1.2.trans hRRU⟩,
    fun C hCM hCN ↦ ⟨hCM.1, hRUR.trans (hR.2.2 C hCM hCN).2⟩⟩

/-- Any two `lclm`s of `M` and `N` differ by left multiplication by a unimodular matrix. -/
theorem IsLclm.exists_isUnit_det_mul {M N R R' : Matrix ι ι ℤ}
    (hR : M.IsLclm N R) (hR' : M.IsLclm N R') :
    ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ R' = U * R := by
  obtain ⟨U, hU, hEq⟩ := (isLclm_iff_transpose.mp hR).exists_mul_isUnit_det
    (isLclm_iff_transpose.mp hR')
  exact ⟨Uᵀ, by simpa using hU, by simpa [transpose_mul] using congrArg transpose hEq⟩

/-- Given `hR : M.IsLclm N R`, `M.IsLclm N R'` iff `R' = U * R` with `IsUnit U.det`. -/
theorem isLclm_iff_exists_isUnit_det_mul {M N R R' : Matrix ι ι ℤ} (hR : M.IsLclm N R) :
    M.IsLclm N R' ↔ ∃ U : Matrix ι ι ℤ, IsUnit U.det ∧ R' = U * R := by
  rw [isLclm_iff_transpose, isLcrm_iff_exists_mul_isUnit_det (isLclm_iff_transpose.mp hR)]
  exact ⟨fun ⟨U, hU, hEq⟩ ↦ ⟨Uᵀ, by simpa using hU,
      by simpa [transpose_mul] using congrArg transpose hEq⟩,
    fun ⟨U, hU, hEq⟩ ↦ ⟨Uᵀ, by simpa using hU, by rw [hEq, transpose_mul]⟩⟩

/-- An `lcrm` `R` of `M, N` divides `|det C|` for every common right multiple `C`. -/
theorem IsLcrm.natAbs_det_dvd {M N R C : Matrix ι ι ℤ} (hR : M.IsLcrm N R)
    (hCM : C.IsRightMultiple M) (hCN : C.IsRightMultiple N) :
    R.det.natAbs ∣ C.det.natAbs := (hR.2.2 C hCM hCN).2.natAbs_det_dvd

/-- An `lcrm` `R` minimizes `|det R|` among all nonsingular common right multiples `C`. -/
theorem IsLcrm.natAbs_det_le {M N R C : Matrix ι ι ℤ} (hR : M.IsLcrm N R)
    (hCM : C.IsRightMultiple M) (hCN : C.IsRightMultiple N) :
    R.det.natAbs ≤ C.det.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hCM.1) (hR.natAbs_det_dvd hCM hCN)

/-- Iterative `Fin (L + 1)` step for `Matrix.IsLcrmFamily`. -/
theorem isLcrmFamily_fin_succ_iff {L : ℕ} {M : Fin (L + 1) → Matrix ι ι ℤ} {Rprev R : Matrix ι ι ℤ}
    (hprev : IsLcrmFamily (fun i : Fin L ↦ M i.castSucc) Rprev) :
    IsLcrmFamily M R ↔ Rprev.IsLcrm (M (Fin.last L)) R := by
  have hchar : ∀ X : Matrix ι ι ℤ, X.det ≠ 0 → ((∀ i : Fin (L + 1), (M i).IsLeftDivisor X) ↔
      Rprev.IsLeftDivisor X ∧ (M (Fin.last L)).IsLeftDivisor X) := fun X hX ↦
    ⟨fun h ↦ ⟨hprev.2.2 X hX fun i ↦ h i.castSucc, h (Fin.last L)⟩,
     fun ⟨h1, h2⟩ i ↦ Fin.lastCases h2 (fun j ↦ (hprev.2.1 j).trans h1) i⟩
  refine ⟨fun ⟨hRdet, hMR, hmin⟩ ↦ ?_, fun ⟨⟨hRdet, hR1⟩, ⟨_, hR2⟩, hmin⟩ ↦ ?_⟩
  · have hsplit := (hchar R hRdet).mp hMR
    exact ⟨⟨hRdet, hsplit.1⟩, ⟨hRdet, hsplit.2⟩,
      fun C ⟨hCdet, hC1⟩ ⟨_, hC2⟩ ↦ ⟨hCdet, hmin C hCdet ((hchar C hCdet).mpr ⟨hC1, hC2⟩)⟩⟩
  · exact ⟨hRdet, (hchar R hRdet).mpr ⟨hR1, hR2⟩, fun C hCdet hC ↦
      (hmin C ⟨hCdet, ((hchar C hCdet).mp hC).1⟩ ⟨hCdet, ((hchar C hCdet).mp hC).2⟩).2⟩

/-- Redundant modulus deletion in `Matrix.IsLcrmFamily` when `M i₂` left-divides `M i₁`. -/
theorem isLcrmFamily_subtype_ne_iff {κ : Type*} {M : κ → Matrix ι ι ℤ} {R : Matrix ι ι ℤ}
    {i₁ i₂ : κ} (hne : i₁ ≠ i₂) (hdvd : (M i₂).IsLeftDivisor (M i₁)) :
    IsLcrmFamily M R ↔ IsLcrmFamily (fun j : {k // k ≠ i₂} ↦ M j.val) R := by
  classical
  have hchar : ∀ X : Matrix ι ι ℤ,
      (∀ k : κ, (M k).IsLeftDivisor X) ↔ ∀ j : {k // k ≠ i₂}, (M j.val).IsLeftDivisor X :=
    fun X ↦ ⟨fun h j ↦ h j.val, fun h k ↦ if hk : k = i₂ then hk ▸ hdvd.trans (h ⟨i₁, hne⟩)
      else h ⟨k, hk⟩⟩
  simp only [isLcrmFamily_iff, hchar]

end LeastCommonMultiples

/-! ### 4. Determinant product formula and commuting coprimeness -/

section CoprimeAndDeterminantProduct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `M` and `N` are left-coprime if every common left divisor has unit determinant. -/
def IsLeftCoprime (M N : Matrix ι ι ℤ) : Prop :=
  ∀ G : Matrix ι ι ℤ, G.IsLeftDivisor M → G.IsLeftDivisor N → IsUnit G.det

/-- Definitional equation for `Matrix.IsLeftCoprime`. -/
theorem isLeftCoprime_def (M N : Matrix ι ι ℤ) :
    M.IsLeftCoprime N =
      (∀ G : Matrix ι ι ℤ, G.IsLeftDivisor M → G.IsLeftDivisor N → IsUnit G.det) := propext Iff.rfl

/-- Simp characterization of `Matrix.IsLeftCoprime`. -/
@[simp, grind =] theorem isLeftCoprime_iff {M N : Matrix ι ι ℤ} :
    M.IsLeftCoprime N ↔
      ∀ G : Matrix ι ι ℤ, G.IsLeftDivisor M → G.IsLeftDivisor N → IsUnit G.det := Iff.rfl

/-- Symmetry of `Matrix.IsLeftCoprime`. -/
theorem IsLeftCoprime.symm {M N : Matrix ι ι ℤ} (h : M.IsLeftCoprime N) : N.IsLeftCoprime M :=
  fun G hN hM ↦ h G hM hN

/-- `M` and `N` are right-coprime if every common right divisor has unit determinant. -/
def IsRightCoprime (M N : Matrix ι ι ℤ) : Prop :=
  ∀ G : Matrix ι ι ℤ, G.IsRightDivisor M → G.IsRightDivisor N → IsUnit G.det

/-- Definitional equation for `Matrix.IsRightCoprime`. -/
theorem isRightCoprime_def (M N : Matrix ι ι ℤ) :
    M.IsRightCoprime N =
      (∀ G : Matrix ι ι ℤ, G.IsRightDivisor M → G.IsRightDivisor N → IsUnit G.det) :=
  propext Iff.rfl

/-- Simp characterization of `Matrix.IsRightCoprime`. -/
@[simp, grind =] theorem isRightCoprime_iff {M N : Matrix ι ι ℤ} :
    M.IsRightCoprime N ↔
      ∀ G : Matrix ι ι ℤ, G.IsRightDivisor M → G.IsRightDivisor N → IsUnit G.det := Iff.rfl

/-- Symmetry of `Matrix.IsRightCoprime`. -/
theorem IsRightCoprime.symm {M N : Matrix ι ι ℤ} (h : M.IsRightCoprime N) : N.IsRightCoprime M :=
  fun G hN hM ↦ h G hM hN

/-- Transpose duality between `IsRightCoprime` and `IsLeftCoprime`. -/
theorem isRightCoprime_iff_transpose {M N : Matrix ι ι ℤ} :
    M.IsRightCoprime N ↔ Mᵀ.IsLeftCoprime Nᵀ := by
  simp only [isRightCoprime_iff, isLeftCoprime_iff, isRightDivisor_iff_transpose]
  exact ⟨fun h G hGM hGN ↦ by simpa using h Gᵀ (by simpa using hGM) (by simpa using hGN),
    fun h G hGM hGN ↦ by simpa using h Gᵀ hGM hGN⟩

/-- `M` and `N` are left-coprime if and only if `1` is a `gcld` of `M` and `N`. -/
theorem isLeftCoprime_iff_isGcld_one {M N : Matrix ι ι ℤ} :
    M.IsLeftCoprime N ↔ M.IsGcld N 1 := by
  refine ⟨fun h ↦ ⟨⟨M, (one_mul M).symm⟩, ⟨N, (one_mul N).symm⟩,
    fun C hCM hCN ↦ isLeftDivisor_of_isUnit_det (h C hCM hCN)⟩,
    fun ⟨_, _, hmax⟩ G hGM hGN ↦ ?_⟩
  rcases hmax G hGM hGN with ⟨K, hK⟩
  exact IsUnit.of_mul_eq_one K.det (by rw [← det_mul, ← hK, det_one])

/-- Bezout characterization of `Matrix.IsLeftCoprime`: `M * P + N * Q = 1`. -/
theorem isLeftCoprime_iff_bezout {M N : Matrix ι ι ℤ} :
    M.IsLeftCoprime N ↔ ∃ P Q : Matrix ι ι ℤ, M * P + N * Q = 1 := by
  rw [isLeftCoprime_iff_isGcld_one, isGcld_iff_bezout]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨⟨M, (one_mul M).symm⟩, ⟨N, (one_mul N).symm⟩, h⟩⟩

/-- `M` and `N` are right-coprime if and only if `1` is a `gcrd` of `M` and `N`. -/
theorem isRightCoprime_iff_isGcrd_one {M N : Matrix ι ι ℤ} :
    M.IsRightCoprime N ↔ M.IsGcrd N 1 := by
  rw [isRightCoprime_iff_transpose, isGcrd_iff_transpose, transpose_one,
    isLeftCoprime_iff_isGcld_one]

/-- Bezout characterization of `Matrix.IsRightCoprime`: `P * M + Q * N = 1`. -/
theorem isRightCoprime_iff_bezout {M N : Matrix ι ι ℤ} :
    M.IsRightCoprime N ↔ ∃ P Q : Matrix ι ι ℤ, P * M + Q * N = 1 := by
  rw [isRightCoprime_iff_transpose, isLeftCoprime_iff_bezout]
  exact ⟨fun ⟨P, Q, h⟩ ↦
      ⟨Pᵀ, Qᵀ, by simpa [transpose_add, transpose_mul] using congrArg transpose h⟩,
    fun ⟨P, Q, h⟩ ↦
      ⟨Pᵀ, Qᵀ, by simpa [transpose_add, transpose_mul] using congrArg transpose h⟩⟩

/-- Integer matrices with coprime determinants are left-coprime. -/
theorem IsLeftCoprime.of_isCoprime_det {M N : Matrix ι ι ℤ} (h : IsCoprime M.det N.det) :
    M.IsLeftCoprime N := fun _ hGM hGN ↦ h.isUnit_of_dvd' hGM.det_dvd hGN.det_dvd

/-- Integer matrices with coprime determinants are right-coprime. -/
theorem IsRightCoprime.of_isCoprime_det {M N : Matrix ι ι ℤ} (h : IsCoprime M.det N.det) :
    M.IsRightCoprime N :=
  isRightCoprime_iff_transpose.mpr (IsLeftCoprime.of_isCoprime_det (by simpa using h))

/-- **Determinant product formula for `IsLcrm` and `IsGcld`.** -/
theorem natAbs_det_mul_natAbs_det_of_isLcrm_of_isGcld {M N R G : Matrix ι ι ℤ}
    (hM : M.det ≠ 0) (hN : N.det ≠ 0) (hR : M.IsLcrm N R) (hG : M.IsGcld N G) :
    R.det.natAbs * G.det.natAbs = M.det.natAbs * N.det.natAbs := by
  let LM := M.intLatticeSubgroup
  let LN := N.intLatticeSubgroup
  rw [← index_intLatticeSubgroup hR.1.1, ← index_intLatticeSubgroup (hG.det_ne_zero (.inl hM)),
    ← index_intLatticeSubgroup hM, ← index_intLatticeSubgroup hN,
    (isLcrm_iff_intLatticeSubgroup_eq_inf hM hN).mp hR,
    isGcld_iff_intLatticeSubgroup_eq_sup.mp hG]
  have h1 := AddSubgroup.relIndex_mul_index (inf_le_left : LM ⊓ LN ≤ LM)
  have h2 : (LM ⊓ LN).relIndex LM = LN.relIndex LM :=
    congrArg AddSubgroup.index (by ext ⟨x, hx⟩; simp : (LM ⊓ LN).addSubgroupOf LM = _)
  have h3 := AddSubgroup.relIndex_sup_right LM LN
  have h4 := AddSubgroup.relIndex_mul_index (le_sup_right : LN ≤ LM ⊔ LN)
  calc (LM ⊓ LN).index * (LM ⊔ LN).index
      = (LN.relIndex LM * LM.index) * (LM ⊔ LN).index := by rw [← h2, h1]
    _ = LM.index * (LN.relIndex (LM ⊔ LN) * (LM ⊔ LN).index) := by rw [h3]; ring
    _ = LM.index * LN.index := by rw [h4]

private lemma mul_left_cancel_of_det_ne_zero {M A B : Matrix ι ι ℤ}
    (hM : M.det ≠ 0) (h : M * A = M * B) : A = B := by
  have hadj : M.det • A = M.det • B := by
    calc M.det • A = (M.adjugate * M) * A := by rw [adjugate_mul, Matrix.smul_mul, one_mul]
      _ = M.adjugate * (M * B) := by rw [Matrix.mul_assoc, h]
      _ = M.det • B := by rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, one_mul]
  ext i j
  exact mul_left_cancel₀ hM (by simpa [smul_eq_mul] using congr_fun₂ hadj i j)

/-- If `M` and `N` commute, are nonsingular, and are left-coprime, then `M * N` is an `lcrm`. -/
theorem Commute.isLcrm_mul_of_isLeftCoprime {M N : Matrix ι ι ℤ}
    (hcomm : Commute M N) (hM : M.det ≠ 0) (hN : N.det ≠ 0) (hcop : M.IsLeftCoprime N) :
    M.IsLcrm N (M * N) := by
  obtain ⟨R, hR⟩ := exists_isLcrm hM hN
  have hprod := natAbs_det_mul_natAbs_det_of_isLcrm_of_isGcld hM hN hR
    (isLeftCoprime_iff_isGcld_one.mp hcop)
  rw [det_one, Int.natAbs_one, mul_one, ← Int.natAbs_mul, ← det_mul] at hprod
  have hMN_det : (M * N).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hM hN
  rcases (hR.2.2 (M * N) ⟨hMN_det, N, rfl⟩ ⟨hMN_det, M, hcomm.eq⟩).2 with ⟨U, hU⟩
  have hU1 : U.det.natAbs = 1 := mul_left_cancel₀ (Int.natAbs_ne_zero.mpr hR.1.1)
    (by rw [← Int.natAbs_mul, ← det_mul, ← hU, hprod, mul_one])
  exact (isLcrm_iff_exists_mul_isUnit_det hR).mpr ⟨U, Int.isUnit_iff_natAbs_eq.mpr hU1, hU⟩

private lemma commute_isRightCoprime_of_isLeftCoprime {M N : Matrix ι ι ℤ}
    (hcomm : Commute M N) (hM : M.det ≠ 0) (hN : N.det ≠ 0) (hcop : M.IsLeftCoprime N) :
    M.IsRightCoprime N := by
  rintro G ⟨M₁, hM₁⟩ ⟨N₁, hN₁⟩
  have hGdet : G.det ≠ 0 := fun h0 ↦ hM (by rw [hM₁, det_mul, h0, mul_zero])
  have hN₁det : N₁.det ≠ 0 := fun h0 ↦ hN (by rw [hN₁, det_mul, h0, zero_mul])
  have hEqG : (M * N₁) * G = (N * M₁) * G := by
    rw [Matrix.mul_assoc, ← hN₁, hcomm.eq, hM₁, Matrix.mul_assoc]
  have hEq : M * N₁ = N * M₁ := by
    have hT := mul_left_cancel_of_det_ne_zero (det_transpose G ▸ hGdet)
      (by simpa [transpose_mul] using congrArg transpose hEqG)
    simpa using congrArg transpose hT
  have hCdet : (M * N₁).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hM hN₁det
  have hlcm := Commute.isLcrm_mul_of_isLeftCoprime hcomm hM hN hcop
  rcases (hlcm.2.2 (M * N₁) ⟨hCdet, N₁, rfl⟩ ⟨hCdet, M₁, hEq⟩).2 with ⟨K, hK⟩
  refine IsUnit.of_mul_eq_one K.det (mul_left_cancel₀ hCdet ?_)
  calc (M * N₁).det * (G.det * K.det) = (M * (N₁ * G) * K).det := by simp [det_mul, mul_assoc]
    _ = (M * N₁).det * 1 := by rw [← hN₁, ← hK, mul_one]

/-- For commuting nonsingular integer matrices, left and right coprimeness coincide. -/
theorem Commute.isLeftCoprime_iff_isRightCoprime {M N : Matrix ι ι ℤ}
    (hcomm : Commute M N) (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    M.IsLeftCoprime N ↔ M.IsRightCoprime N := by
  refine ⟨commute_isRightCoprime_of_isLeftCoprime hcomm hM hN, fun hrcop ↦ ?_⟩
  have hcommT : Commute Mᵀ Nᵀ := by
    change Mᵀ * Nᵀ = Nᵀ * Mᵀ; rw [← transpose_mul, hcomm.symm.eq, transpose_mul]
  simpa using isRightCoprime_iff_transpose.mp (commute_isRightCoprime_of_isLeftCoprime hcommT
    (det_transpose M ▸ hM) (det_transpose N ▸ hN) (isRightCoprime_iff_transpose.mp hrcop))

/-- If `M` and `N` commute, are nonsingular, and are left-coprime, then `M * N` is an `lclm`. -/
theorem Commute.isLclm_mul_of_isLeftCoprime {M N : Matrix ι ι ℤ}
    (hcomm : Commute M N) (hM : M.det ≠ 0) (hN : N.det ≠ 0) (hcop : M.IsLeftCoprime N) :
    M.IsLclm N (M * N) := by
  rw [isLclm_iff_transpose, hcomm.eq, transpose_mul]
  have hcommT : Commute Mᵀ Nᵀ := by
    change Mᵀ * Nᵀ = Nᵀ * Mᵀ; rw [← transpose_mul, hcomm.symm.eq, transpose_mul]
  exact Commute.isLcrm_mul_of_isLeftCoprime hcommT (det_transpose M ▸ hM) (det_transpose N ▸ hN)
    (isRightCoprime_iff_transpose.mp
      ((Commute.isLeftCoprime_iff_isRightCoprime hcomm hM hN).mp hcop))

/-- If `A` commutes with `B₁` and is left-coprime to `B₁, B₂`, it is left-coprime to `B₁ * B₂`. -/
theorem isLeftCoprime_mul_right_of_commute {A B₁ B₂ : Matrix ι ι ℤ}
    (hcomm : Commute A B₁) (h1 : A.IsLeftCoprime B₁) (h2 : A.IsLeftCoprime B₂) :
    A.IsLeftCoprime (B₁ * B₂) := by
  rcases isLeftCoprime_iff_bezout.mp h1 with ⟨P₁, Q₁, hPQ₁⟩
  rcases isLeftCoprime_iff_bezout.mp h2 with ⟨P₂, Q₂, hPQ₂⟩
  refine isLeftCoprime_iff_bezout.mpr ⟨P₁ + B₁ * P₂ * Q₁, Q₂ * Q₁, ?_⟩
  calc A * (P₁ + B₁ * P₂ * Q₁) + B₁ * B₂ * (Q₂ * Q₁)
      = A * P₁ + (A * B₁) * P₂ * Q₁ + B₁ * B₂ * Q₂ * Q₁ := by
          simp only [mul_add, Matrix.mul_assoc, add_assoc]
    _ = A * P₁ + B₁ * (A * P₂ + B₂ * Q₂) * Q₁ := by
          rw [hcomm.eq]; simp only [mul_add, add_mul, Matrix.mul_assoc, add_assoc]
    _ = 1 := by rw [hPQ₂, Matrix.mul_one, hPQ₁]

private lemma isLeftCoprime_list_prod_of_commute {A : Matrix ι ι ℤ} {l : List (Matrix ι ι ℤ)}
    (hcomm : ∀ B ∈ l, Commute A B) (hcop : ∀ B ∈ l, A.IsLeftCoprime B) :
    A.IsLeftCoprime l.prod := by
  induction l with
  | nil => exact isLeftCoprime_iff_bezout.mpr ⟨0, 1, by simp⟩
  | cons B bs ih =>
    rw [List.prod_cons]
    exact isLeftCoprime_mul_right_of_commute (hcomm B List.mem_cons_self)
      (hcop B List.mem_cons_self) (ih (fun X hX ↦ hcomm X (List.mem_cons_of_mem B hX))
        (fun X hX ↦ hcop X (List.mem_cons_of_mem B hX)))

/-- Scaling left-coprime matrices `A, B` on the left by `M` yields `gcld` equal to `M`. -/
theorem isGcld_mul_left_of_isLeftCoprime (M : Matrix ι ι ℤ) {A B : Matrix ι ι ℤ}
    (hcop : A.IsLeftCoprime B) : (M * A).IsGcld (M * B) M := by
  rcases isLeftCoprime_iff_bezout.mp hcop with ⟨P, Q, hPQ⟩
  exact isGcld_iff_bezout.mpr ⟨⟨A, rfl⟩, ⟨B, rfl⟩, P, Q,
    by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← mul_add, hPQ, Matrix.mul_one]⟩

/-- Scaling a nonempty family on the left by nonsingular `M` scales its `lcrm` by `M`. -/
theorem isLcrmFamily_mul_left_iff {κ : Type*} [Nonempty κ] {M : Matrix ι ι ℤ} (hM : M.det ≠ 0)
    {Γ : κ → Matrix ι ι ℤ} {R : Matrix ι ι ℤ} :
    IsLcrmFamily (fun k ↦ M * Γ k) (M * R) ↔ IsLcrmFamily Γ R := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  constructor
  · rintro ⟨hMRdet, hdiv, hmin⟩
    refine ⟨fun h0 ↦ hMRdet (by rw [det_mul, h0, mul_zero]), fun k ↦ ?_, fun C hCdet hC ↦ ?_⟩
    · rcases hdiv k with ⟨X, hX⟩
      exact ⟨X, mul_left_cancel_of_det_ne_zero hM (by simpa [Matrix.mul_assoc] using hX)⟩
    · have hMCdet : (M * C).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hM hCdet
      rcases hmin (M * C) hMCdet (fun k ↦ by
        rcases hC k with ⟨X, rfl⟩; exact ⟨X, by simp [Matrix.mul_assoc]⟩) with ⟨Z, hZ⟩
      exact ⟨Z, mul_left_cancel_of_det_ne_zero hM (by simpa [Matrix.mul_assoc] using hZ)⟩
  · rintro ⟨hRdet, hdiv, hmin⟩
    refine ⟨by rw [det_mul]; exact mul_ne_zero hM hRdet,
      fun k ↦ by rcases hdiv k with ⟨X, rfl⟩; exact ⟨X, by simp [Matrix.mul_assoc]⟩,
      fun C hCdet hC ↦ ?_⟩
    rcases hC k₀ with ⟨X₀, hX₀⟩
    let C₀ := Γ k₀ * X₀
    have hMC₀ : C = M * C₀ := by simpa [C₀, Matrix.mul_assoc] using hX₀
    have hC₀det : C₀.det ≠ 0 := fun h0 ↦ hCdet (by rw [hMC₀, det_mul, h0, mul_zero])
    have hC₀ : ∀ k, (Γ k).IsLeftDivisor C₀ := fun k ↦ by
      rcases hC k with ⟨X, hX⟩
      exact ⟨X, mul_left_cancel_of_det_ne_zero hM (by rw [← hMC₀, hX, Matrix.mul_assoc])⟩
    rcases hmin C₀ hC₀det hC₀ with ⟨Z, hZ⟩
    exact ⟨Z, by rw [hMC₀, hZ, Matrix.mul_assoc]⟩

/-- The ordered product `(List.ofFn Γ).prod` is an `lcrm` of a pairwise commuting left-coprime
nonsingular family `Γ : Fin L → Matrix ι ι ℤ`. -/
theorem isLcrmFamily_prod_of_pairwise_commute_isLeftCoprime {L : ℕ} {Γ : Fin L → Matrix ι ι ℤ}
    (hdet : ∀ i, (Γ i).det ≠ 0) (hcomm : Pairwise fun i j ↦ Commute (Γ i) (Γ j))
    (hcop : Pairwise fun i j ↦ (Γ i).IsLeftCoprime (Γ j)) :
    IsLcrmFamily Γ (List.ofFn Γ).prod := by
  induction L with
  | zero => exact ⟨by simp, fun i ↦ Fin.elim0 i, fun C _ _ ↦ ⟨C, by simp⟩⟩
  | succ n ih =>
    let Γprev : Fin n → Matrix ι ι ℤ := fun i ↦ Γ i.castSucc
    have hprev := ih (fun i ↦ hdet i.castSucc)
      (fun i j hij ↦ hcomm (Fin.castSucc_inj.not.mpr hij))
      (fun i j hij ↦ hcop (Fin.castSucc_inj.not.mpr hij))
    rw [isLcrmFamily_fin_succ_iff hprev, List.ofFn_succ', List.prod_concat]
    have hcomm_all : ∀ B ∈ List.ofFn Γprev, Commute (Γ (Fin.last n)) B := fun B hB ↦ by
      rcases List.mem_ofFn.mp hB with ⟨i, rfl⟩; exact hcomm (Fin.castSucc_ne_last i).symm
    have hcop_all : ∀ B ∈ List.ofFn Γprev, (Γ (Fin.last n)).IsLeftCoprime B := fun B hB ↦ by
      rcases List.mem_ofFn.mp hB with ⟨i, rfl⟩; exact hcop (Fin.castSucc_ne_last i).symm
    have hcomm_prod : Commute (List.ofFn Γprev).prod (Γ (Fin.last n)) :=
      (Commute.list_prod_right _ _ hcomm_all).symm
    exact Commute.isLcrm_mul_of_isLeftCoprime hcomm_prod hprev.1 (hdet (Fin.last n))
      (isLeftCoprime_list_prod_of_commute hcomm_all hcop_all).symm

/-- For `L ≥ 1`, `M * (List.ofFn Γ).prod` is an `lcrm` of `fun i ↦ M * Γ i` whenever `M` is
nonsingular and `Γ` is a pairwise commuting left-coprime nonsingular family. -/
theorem isLcrmFamily_mul_left_prod_of_pairwise_commute_isLeftCoprime {L : ℕ} [NeZero L]
    {M : Matrix ι ι ℤ} (hM : M.det ≠ 0) {Γ : Fin L → Matrix ι ι ℤ}
    (hdet : ∀ i, (Γ i).det ≠ 0) (hcomm : Pairwise fun i j ↦ Commute (Γ i) (Γ j))
    (hcop : Pairwise fun i j ↦ (Γ i).IsLeftCoprime (Γ j)) :
    IsLcrmFamily (fun i ↦ M * Γ i) (M * (List.ofFn Γ).prod) :=
  (isLcrmFamily_mul_left_iff hM).mpr
    (isLcrmFamily_prod_of_pairwise_commute_isLeftCoprime hdet hcomm hcop)

end CoprimeAndDeterminantProduct

/-! ### 5. Smith-form constructions and non-commutative `Fin 2` witnesses -/

section SmithConstructionsAndWitnesses

/-- **Block `[M  N]` Smith-form construction of `gcld` and Bezout matrices.** -/
theorem isGcld_and_bezout_of_mul_fromCols_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N Λ : Matrix ι ι ℤ} {U : GL ι ℤ} {V : GL (ι ⊕ ι) ℤ}
    (hUV : (U : Matrix ι ι ℤ) * fromCols M N *
      (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) = fromCols Λ 0) :
    let G := (↑U⁻¹ : Matrix ι ι ℤ) * Λ
    M.IsGcld N G ∧
      M * (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ).toBlocks₁₁ +
        N * (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ).toBlocks₂₁ = G := by
  intro G
  have hMV : fromCols M N * (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) = fromCols G 0 := by
    calc fromCols M N * (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)
        = (↑U⁻¹ : Matrix ι ι ℤ) * ((U : Matrix ι ι ℤ) * fromCols M N *
            (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)) := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      _ = fromCols G 0 := by rw [hUV]; ext i (j | j) <;> simp [G, Matrix.mul_apply]
  have hbez : M * (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ).toBlocks₁₁ +
      N * (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ).toBlocks₂₁ = G := by
    have hblk := hMV
    rw [← fromBlocks_toBlocks (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ), fromCols_mul_fromBlocks] at hblk
    exact ((fromCols_ext_iff _ _ _ _).mp hblk).1
  have hMN : fromCols M N = fromCols G 0 * (↑V⁻¹ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) := by
    rw [← hMV, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [← fromBlocks_toBlocks (↑V⁻¹ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ), fromCols_mul_fromBlocks,
    zero_mul, zero_mul, add_zero, add_zero] at hMN
  rcases (fromCols_ext_iff _ _ _ _).mp hMN with ⟨hM, hN⟩
  exact ⟨isGcld_iff_bezout.mpr ⟨⟨_, hM⟩, ⟨_, hN⟩, _, _, hbez⟩, hbez⟩

/-- Rectangular Smith-form realization of a `gcld` and Bezout matrices on `Fin D`. -/
theorem exists_smith_gcld_bezout {D : ℕ} (M N : Matrix (Fin D) (Fin D) ℤ) :
    ∃ (r : ℕ) (_ : r ≤ D) (U : GL (Fin D) ℤ) (V : GL (Fin D ⊕ Fin D) ℤ) (d : Fin r → ℤ),
      (∀ i, 0 < d i) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
      let G := (↑U⁻¹ : Matrix (Fin D) (Fin D) ℤ) * rectDiagonal D D d
      M.IsGcld N G ∧
        M * (V : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ).toBlocks₁₁ +
          N * (V : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ).toBlocks₂₁ = G := by
  let e : Fin D ⊕ Fin D ≃ Fin (D + D) := finSumFinEquiv
  obtain ⟨r, hrD, _, U, V₀, d, hd_pos, hd_dvd, hSNF⟩ :=
    exists_rect_smith_normal_form ((fromCols M N).submatrix id e.symm)
  let V : GL (Fin D ⊕ Fin D) ℤ :=
    ⟨(V₀ : Matrix _ _ ℤ).submatrix e e, (↑V₀⁻¹ : Matrix _ _ ℤ).submatrix e e,
      by rw [submatrix_mul_equiv, Units.mul_inv, submatrix_one_equiv],
      by rw [submatrix_mul_equiv, Units.inv_mul, submatrix_one_equiv]⟩
  have hUV : (U : Matrix (Fin D) (Fin D) ℤ) * fromCols M N *
      (V : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ) = fromCols (rectDiagonal D D d) 0 := by
    have hsub : (U : Matrix (Fin D) (Fin D) ℤ) * fromCols M N *
        (V : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℤ) =
        ((U : Matrix (Fin D) (Fin D) ℤ) * (fromCols M N).submatrix id e.symm *
          (V₀ : Matrix _ _ ℤ)).submatrix id e := by
      have hMN : (U : Matrix (Fin D) (Fin D) ℤ) * fromCols M N =
          ((U : Matrix (Fin D) (Fin D) ℤ) * (fromCols M N).submatrix id e.symm).submatrix id e := by
        ext i j; simp [Matrix.mul_apply]
      change ((U : Matrix (Fin D) (Fin D) ℤ) * fromCols M N) *
        (V₀ : Matrix _ _ ℤ).submatrix e e = _
      rw [hMN, submatrix_mul_equiv]
    rw [hsub, hSNF]
    ext i (j | j)
    · simp [rectDiagonal_def, e]
    · exact rectDiagonal_apply_ne D (D + D) d (by simp [e]; omega)
  obtain ⟨hG, hbez⟩ := isGcld_and_bezout_of_mul_fromCols_mul_eq hUV
  exact ⟨r, hrD, U, V, d, hd_pos, hd_dvd, hG, hbez⟩

/-- **Right-coprime fraction construction of `lcrm`.** -/
theorem isLcrm_mul_of_isRightCoprime {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N P Q : Matrix ι ι ℤ} (hM : M.det ≠ 0) (hP : P.det ≠ 0)
    (hcop : P.IsRightCoprime Q) (hEq : M * P = N * Q) : M.IsLcrm N (M * P) := by
  let R := M * P
  have hd : R.det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hM hP
  rcases isRightCoprime_iff_bezout.mp hcop with ⟨A, B, hAB⟩
  refine ⟨⟨hd, P, rfl⟩, ⟨hd, Q, hEq⟩, fun C ⟨hCdet, X, hX⟩ ⟨_, Y, hY⟩ ↦ ⟨hCdet, A * X + B * Y, ?_⟩⟩
  let Z := R.adjugate * C
  have hPZ : P * Z = R.det • X := by
    have hRadj : R.adjugate = P.adjugate * M.adjugate := adjugate_mul_distrib M P
    calc P * Z = (P * P.adjugate) * ((M.adjugate * M) * X) := by
            simp only [Z, hRadj, hX, Matrix.mul_assoc]
      _ = (P.det • (1 : Matrix ι ι ℤ)) * ((M.det • (1 : Matrix ι ι ℤ)) * X) := by
            rw [mul_adjugate, adjugate_mul]
      _ = R.det • X := by
            rw [Matrix.smul_mul, one_mul, Matrix.smul_mul, one_mul, smul_smul,
              mul_comm P.det, ← det_mul]
  have hQZ : Q * Z = R.det • Y := by
    have hRadj : R.adjugate = Q.adjugate * N.adjugate := by
      rw [show R = N * Q from hEq, adjugate_mul_distrib]
    have hdetNQ : Q.det * N.det = R.det := by rw [mul_comm, ← det_mul, ← hEq]
    calc Q * Z = (Q * Q.adjugate) * ((N.adjugate * N) * Y) := by
            simp only [Z, hRadj, hY, Matrix.mul_assoc]
      _ = (Q.det • (1 : Matrix ι ι ℤ)) * ((N.det • (1 : Matrix ι ι ℤ)) * Y) := by
            rw [mul_adjugate, adjugate_mul]
      _ = R.det • Y := by
            rw [Matrix.smul_mul, one_mul, Matrix.smul_mul, one_mul, smul_smul, hdetNQ]
  have hZ : Z = R.det • (A * X + B * Y) := by
    calc Z = (A * P + B * Q) * Z := by rw [hAB, one_mul]
      _ = A * (P * Z) + B * (Q * Z) := by rw [add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = R.det • (A * X + B * Y) := by rw [hPZ, hQZ, Matrix.mul_smul, Matrix.mul_smul, smul_add]
  have hdC : R.det • C = R.det • (R * (A * X + B * Y)) := by
    calc R.det • C = (R * R.adjugate) * C := by rw [mul_adjugate, Matrix.smul_mul, one_mul]
      _ = R * Z := Matrix.mul_assoc R R.adjugate C
      _ = R.det • (R * (A * X + B * Y)) := by rw [hZ, Matrix.mul_smul]
  ext i j
  exact mul_left_cancel₀ hd (by simpa [smul_eq_mul] using congr_fun₂ hdC i j)

/-- **Smith-form scaled-inverse construction of `lcrm`.** -/
theorem isLcrm_of_smith_scaled_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N S : Matrix ι ι ℤ} {d : ℤ} (hM : M.det ≠ 0) (hd : d ≠ 0) (hMS : M * S = d • N)
    {U V : GL ι ℤ} {δ α β : ι → ℤ}
    (hSNF : (U : Matrix ι ι ℤ) * S * (V : Matrix ι ι ℤ) = diagonal δ)
    (hα : ∀ i, α i ≠ 0) (hcop : ∀ i, IsCoprime (α i) (β i))
    (hfrac : ∀ i, d * α i = δ i * β i) :
    M.IsLcrm N (M * ((↑U⁻¹ : Matrix ι ι ℤ) * diagonal α)) := by
  let P : Matrix ι ι ℤ := (↑U⁻¹ : Matrix ι ι ℤ) * diagonal α
  let Q : Matrix ι ι ℤ := (V : Matrix ι ι ℤ) * diagonal β
  have hSV : S * (V : Matrix ι ι ℤ) = (↑U⁻¹ : Matrix ι ι ℤ) * diagonal δ := by
    rw [← hSNF, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, one_mul]
  have hdEq : d • (M * P) = d • (N * Q) := by
    have hdiag : d • diagonal α = diagonal δ * diagonal β := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [hfrac i]
      · simp [diagonal_apply_ne _ hij]
    calc d • (M * P) = M * ((↑U⁻¹ : Matrix ι ι ℤ) * (d • diagonal α)) := by
            rw [← Matrix.mul_smul, ← Matrix.mul_smul]
      _ = (M * S) * (V : Matrix ι ι ℤ) * diagonal β := by
            rw [hdiag, ← Matrix.mul_assoc (↑U⁻¹ : Matrix ι ι ℤ), ← hSV]
            simp only [Matrix.mul_assoc]
      _ = d • (N * Q) := by rw [hMS, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have hEq : M * P = N * Q := Matrix.ext fun i j ↦
    mul_left_cancel₀ hd (by simpa [smul_eq_mul] using congr_fun₂ hdEq i j)
  have hUdet : (↑U⁻¹ : Matrix ι ι ℤ).det ≠ 0 := by
    have h1 := congrArg det U.mul_inv
    rw [det_mul, det_one] at h1
    exact right_ne_zero_of_mul_eq_one h1
  have hPdet : P.det ≠ 0 := by
    rw [det_mul, det_diagonal]
    exact mul_ne_zero hUdet (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hα i)
  choose u v huv using hcop
  have hrcop : P.IsRightCoprime Q := by
    refine isRightCoprime_iff_bezout.mpr
      ⟨diagonal u * (U : Matrix ι ι ℤ), diagonal v * (↑V⁻¹ : Matrix ι ι ℤ), ?_⟩
    have hUP : (U : Matrix ι ι ℤ) * P = diagonal α := by simp [P, ← Matrix.mul_assoc]
    have hVQ : (↑V⁻¹ : Matrix ι ι ℤ) * Q = diagonal β := by simp [Q, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc, hUP, Matrix.mul_assoc, hVQ, diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [huv i]
    · simp [hij]
  exact isLcrm_mul_of_isRightCoprime hM hPdet hrcop hEq

/-- Concrete `Fin 2` non-commutative witnesses for `IsGcld`, `IsLcrm`, and sharpness of
`Commute` in `Commute.isLcrm_mul_of_isLeftCoprime`. -/
theorem noncomm_isGcld_isLcrm_fin_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![6, 2], ![0, 6]]
    let N : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![10, 0], ![2, 10]]
    let G : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 0], ![0, 2]]
    let R : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![150, 80], ![0, 6]]
    let M' : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![3, 1], ![0, 3]]
    let N' : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![5, 0], ![1, 5]]
    ¬ Commute M N ∧ M.IsGcld N G ∧ M.IsLcrm N R ∧
      M'.IsLeftCoprime N' ∧ ¬ M'.IsLcrm N' (M' * N') := by
  intro M N G R M' N'
  have hnc : ¬ Commute M N := fun h ↦ by
    have h00 := congr_fun₂ h.eq 0 0; revert h00; decide
  have hcop' : M'.IsLeftCoprime N' :=
    IsLeftCoprime.of_isCoprime_det (by rw [det_fin_two, det_fin_two]; decide)
  have hGM : M = G * M' := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hGN : N = G * N' := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hG : M.IsGcld N G := hGM ▸ hGN ▸ isGcld_mul_left_of_isLeftCoprime G hcop'
  let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![25, 13], ![0, 1]]
  let Q : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![15, 8], ![-3, -1]]
  have hMP : R = M * P := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hNQ : R = N * Q := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hR : M.IsLcrm N R := hMP ▸ isLcrm_mul_of_isRightCoprime
    (by rw [det_fin_two]; decide) (by rw [det_fin_two]; decide)
    (IsRightCoprime.of_isCoprime_det (by rw [det_fin_two, det_fin_two]; decide))
    (hMP.symm.trans hNQ)
  have hnotLcrm : ¬ M'.IsLcrm N' (M' * N') := by
    rintro ⟨_, ⟨_, K, hK⟩, _⟩
    have h00 : (16 : ℤ) = 5 * K 0 0 := by
      simpa [M', N', Matrix.mul_apply, Fin.sum_univ_two] using congr_fun₂ hK 0 0
    omega
  exact ⟨hnc, hG, hR, hcop', hnotLcrm⟩

end SmithConstructionsAndWitnesses

end Matrix
