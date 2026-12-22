module

public import PaperLib.KnotTheory.Slice.FoxMilnor
public import TauCeti.KnotTheory.SeifertMatrix.Polynomial.Conway

import PaperLib.KnotTheory.BraidWord.Homogeneous
import PaperLib.KnotTheory.SeifertMatrix.IntersectionForm

/-!
# Nonsingular Seifert Matrices, Tube-Compression Reduction, and Algebraic Monodromy

This module develops nonsingular and unimodular Seifert matrices, minimal `S`-equivalence size and
algebraic genus on `IntegralSquareMatrix`, algebraic and rational Seifert monodromy operators,
Trotter's primitive isotropic tube-compression reduction for singular matrices with unimodular
intersection form, and Trotter's determinant invariance, monodromy characteristic polynomial, and
algebraic fiberedness theorems.

## Main declarations

* `TauCeti.KnotTheory.IsNonsingularSeifertMatrix`, `TauCeti.KnotTheory.IsUnimodularSeifertMatrix`:
  nonsingularity (`V.det ≠ 0`) and unimodularity (`IsUnit V.det`) of square matrices, with closure
  laws, enlargement singularity (`det_enlargeColumn_eq_zero`, `det_enlargeRow_eq_zero`), and
  witnesses on `trefoilSeifertMatrix`, `figureEightSeifertMatrix`, and `stevedoreSeifertMatrix`.
* `TauCeti.KnotTheory.IntegralSquareMatrix.minSEquivSize`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.algebraicGenus`: minimal matrix size and algebraic genus
  within an `S`-equivalence class on `IntegralSquareMatrix`.
* `TauCeti.KnotTheory.seifertMonodromy`, `TauCeti.KnotTheory.rationalSeifertMonodromy`: algebraic
  Seifert monodromy `V⁻¹ * Vᵀ` over commutative rings and rational Seifert monodromy over `ℚ`.
* `TauCeti.KnotTheory.exists_congr_col_last_eq_zero_row_last_eq_single`,
  `TauCeti.KnotTheory.exists_sEquivalent_fin_of_det_eq_zero`,
  `TauCeti.KnotTheory.exists_sEquivalent_smaller_of_det_eq_zero`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.isNonsingularSeifertMatrix_of_sEquivalent_minSEquivSize`,
  `TauCeti.KnotTheory.exists_sEquivalent_isNonsingularSeifertMatrix`,
  `TauCeti.KnotTheory.degenerateNonKnotMatrix`: primitive isotropic basis extension, Trotter's
  tube-compression reduction, existence of nonsingular minimal-size representatives, and sharpness
  when `V - Vᵀ` is not unimodular.
* `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.size_eq_of_isNonsingularSeifertMatrix`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.det_eq_of_isNonsingularSeifertMatrix`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.minSEquivSize_eq_natDegree_conwayPolynomial`,
  `TauCeti.KnotTheory.IsUnimodularSeifertMatrix.toLaurent_charpoly_seifertMonodromy`,
  `TauCeti.KnotTheory.IsUnimodularSeifertMatrix.coeff_charpoly_seifertMonodromy_sub`,
  `TauCeti.KnotTheory.IntegralSquareMatrix.SEquivalent.charpoly_rationalSeifertMonodromy_eq`,
  `TauCeti.KnotTheory.exists_sEquivalent_isUnimodularSeifertMatrix_iff`: sign-exact determinant and
  size invariance for nonsingular representatives, Conway-degree formula for minimal size and
  algebraic genus, monodromy characteristic polynomial and reciprocity, rational monodromy
  invariance, and the Conway leading-coefficient criterion for unimodular `S`-equivalence.
-/

@[expose] public section

open Matrix LaurentPolynomial
open scoped Polynomial

namespace TauCeti.KnotTheory

/-! ### 1. Nonsingular and Unimodular Seifert Matrices -/

section Predicates

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A square matrix `V` over a commutative ring `R` is a *nonsingular Seifert matrix* if its
determinant is nonzero (`V.det ≠ 0`). -/
def IsNonsingularSeifertMatrix (V : Matrix ι ι R) : Prop := V.det ≠ 0

/-- Defining formula for `IsNonsingularSeifertMatrix`. -/
theorem isNonsingularSeifertMatrix_def (V : Matrix ι ι R) :
    IsNonsingularSeifertMatrix V = (V.det ≠ 0) := rfl

/-- Characterization of `IsNonsingularSeifertMatrix V` as `V.det ≠ 0`. -/
@[simp, grind =]
theorem isNonsingularSeifertMatrix_iff {V : Matrix ι ι R} :
    IsNonsingularSeifertMatrix V ↔ V.det ≠ 0 := Iff.rfl

/-- A square matrix `V` over a commutative ring `R` is a *unimodular Seifert matrix* if its
determinant is a unit (`IsUnit V.det`). -/
def IsUnimodularSeifertMatrix (V : Matrix ι ι R) : Prop := IsUnit V.det

/-- Defining formula for `IsUnimodularSeifertMatrix`. -/
theorem isUnimodularSeifertMatrix_def (V : Matrix ι ι R) :
    IsUnimodularSeifertMatrix V = IsUnit V.det := rfl

/-- Characterization of `IsUnimodularSeifertMatrix V` as `IsUnit V.det`. -/
@[simp, grind =]
theorem isUnimodularSeifertMatrix_iff {V : Matrix ι ι R} :
    IsUnimodularSeifertMatrix V ↔ IsUnit V.det := Iff.rfl

/-- A finite square matrix is unimodular if and only if it is a unit in the matrix ring. -/
theorem isUnimodularSeifertMatrix_iff_isUnit {V : Matrix ι ι R} :
    IsUnimodularSeifertMatrix V ↔ IsUnit V :=
  (Matrix.isUnit_iff_isUnit_det V).symm

/-- Over a nontrivial commutative ring, every unimodular Seifert matrix is nonsingular. -/
theorem IsUnimodularSeifertMatrix.isNonsingularSeifertMatrix [Nontrivial R] {V : Matrix ι ι R}
    (hV : IsUnimodularSeifertMatrix V) : IsNonsingularSeifertMatrix V :=
  hV.ne_zero

/-- Every matrix on an empty index set has determinant `1` and is therefore unimodular. -/
theorem isUnimodularSeifertMatrix_of_isEmpty [IsEmpty ι] (V : Matrix ι ι R) :
    IsUnimodularSeifertMatrix V := by simp

/-- Simultaneous bijective reindexing preserves nonsingularity. -/
theorem IsNonsingularSeifertMatrix.submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) {V : Matrix ι ι R} (hV : IsNonsingularSeifertMatrix V) :
    IsNonsingularSeifertMatrix (V.submatrix e e) := by simpa using hV

/-- Simultaneous bijective reindexing preserves unimodularity. -/
theorem IsUnimodularSeifertMatrix.submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) {V : Matrix ι ι R} (hV : IsUnimodularSeifertMatrix V) :
    IsUnimodularSeifertMatrix (V.submatrix e e) := by simpa using hV

/-- Congruence `V ↦ P * V * Pᵀ` by an invertible matrix `P` (`IsUnit P.det`) preserves
nonsingularity. -/
theorem IsNonsingularSeifertMatrix.congr {P V : Matrix ι ι R} (hP : IsUnit P.det)
    (hV : IsNonsingularSeifertMatrix V) : IsNonsingularSeifertMatrix (P * V * Pᵀ) := by
  rw [isNonsingularSeifertMatrix_iff, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  intro h0
  have h1 : P.det * V.det = 0 := hP.mul_left_eq_zero.mp h0
  exact hV (hP.mul_right_eq_zero.mp h1)

/-- Congruence `V ↦ P * V * Pᵀ` by an invertible matrix `P` (`IsUnit P.det`) preserves
unimodularity. -/
theorem IsUnimodularSeifertMatrix.congr {P V : Matrix ι ι R} (hP : IsUnit P.det)
    (hV : IsUnimodularSeifertMatrix V) : IsUnimodularSeifertMatrix (P * V * Pᵀ) := by
  simpa only [isUnimodularSeifertMatrix_iff, det_mul, det_transpose] using (hP.mul hV).mul hP

/-- Transposing a nonsingular Seifert matrix preserves nonsingularity. -/
theorem IsNonsingularSeifertMatrix.transpose {V : Matrix ι ι R}
    (hV : IsNonsingularSeifertMatrix V) : IsNonsingularSeifertMatrix Vᵀ := by simpa using hV

/-- Transposing a unimodular Seifert matrix preserves unimodularity. -/
theorem IsUnimodularSeifertMatrix.transpose {V : Matrix ι ι R}
    (hV : IsUnimodularSeifertMatrix V) : IsUnimodularSeifertMatrix Vᵀ := by simpa using hV

/-- Negating a nonsingular Seifert matrix preserves nonsingularity. -/
theorem IsNonsingularSeifertMatrix.neg {V : Matrix ι ι R}
    (hV : IsNonsingularSeifertMatrix V) : IsNonsingularSeifertMatrix (-V) := by
  rw [isNonsingularSeifertMatrix_iff, Matrix.det_neg]
  have hu : IsUnit ((-1 : R) ^ Fintype.card ι) := (isUnit_one.neg).pow (Fintype.card ι)
  exact fun h0 ↦ hV (hu.mul_right_eq_zero.mp h0)

/-- Negating a unimodular Seifert matrix preserves unimodularity. -/
theorem IsUnimodularSeifertMatrix.neg {V : Matrix ι ι R}
    (hV : IsUnimodularSeifertMatrix V) : IsUnimodularSeifertMatrix (-V) := by
  simpa only [isUnimodularSeifertMatrix_iff, det_neg] using
    ((isUnit_one.neg).pow (Fintype.card ι)).mul hV

/-- Over a commutative ring without zero divisors, the orthogonal block sum of two nonsingular
Seifert matrices is nonsingular. -/
theorem IsNonsingularSeifertMatrix.fromBlocks_zero [NoZeroDivisors R] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {V : Matrix ι ι R} {W : Matrix κ κ R}
    (hV : IsNonsingularSeifertMatrix V) (hW : IsNonsingularSeifertMatrix W) :
    IsNonsingularSeifertMatrix (Matrix.fromBlocks V 0 0 W) := by
  rw [isNonsingularSeifertMatrix_iff, Matrix.det_fromBlocks_zero₂₁]
  exact mul_ne_zero hV hW

/-- The orthogonal block sum of two unimodular Seifert matrices is unimodular. -/
theorem IsUnimodularSeifertMatrix.fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {V : Matrix ι ι R} {W : Matrix κ κ R}
    (hV : IsUnimodularSeifertMatrix V) (hW : IsUnimodularSeifertMatrix W) :
    IsUnimodularSeifertMatrix (Matrix.fromBlocks V 0 0 W) := by
  rw [isUnimodularSeifertMatrix_iff, Matrix.det_fromBlocks_zero₂₁]
  exact hV.mul hW

/-- Every elementary column enlargement has determinant `0` because its row `Sum.inr 1` vanishes
identically. -/
@[simp]
theorem det_enlargeColumn_eq_zero (V : Matrix ι ι R) (ξ : ι → R) :
    (enlargeColumn V ξ).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero (Sum.inr 1) fun j ↦ ?_
  rcases j with j | j
  · simp
  · fin_cases j <;> simp

/-- Every elementary row enlargement has determinant `0` because its column `Sum.inr 1` vanishes
identically. -/
@[simp]
theorem det_enlargeRow_eq_zero (V : Matrix ι ι R) (η : ι → R) :
    (enlargeRow V η).det = 0 := by
  rw [enlargeRow_def, Matrix.det_transpose, det_enlargeColumn_eq_zero]

/-- No elementary column enlargement is nonsingular. -/
theorem not_isNonsingularSeifertMatrix_enlargeColumn (V : Matrix ι ι R) (ξ : ι → R) :
    ¬ IsNonsingularSeifertMatrix (enlargeColumn V ξ) := by simp

/-- No elementary row enlargement is nonsingular. -/
theorem not_isNonsingularSeifertMatrix_enlargeRow (V : Matrix ι ι R) (η : ι → R) :
    ¬ IsNonsingularSeifertMatrix (enlargeRow V η) := by simp

end Predicates

section ConcreteWitnesses

/-- The Seifert matrix of the right-handed trefoil `3₁` has determinant `1`. -/
@[simp]
theorem det_trefoilSeifertMatrix : trefoilSeifertMatrix.det = 1 := by rw [Matrix.det_fin_two]; simp

/-- The Seifert matrix of the right-handed trefoil `3₁` is unimodular. -/
theorem isUnimodularSeifertMatrix_trefoilSeifertMatrix :
    IsUnimodularSeifertMatrix trefoilSeifertMatrix := by simp

/-- The Seifert matrix of the figure-eight knot `4₁` has determinant `-1`. -/
@[simp]
theorem det_figureEightSeifertMatrix : figureEightSeifertMatrix.det = -1 := by
  rw [Matrix.det_fin_two]; simp

/-- The Seifert matrix of the figure-eight knot `4₁` is unimodular. -/
theorem isUnimodularSeifertMatrix_figureEightSeifertMatrix :
    IsUnimodularSeifertMatrix figureEightSeifertMatrix := by
  rw [isUnimodularSeifertMatrix_iff, det_figureEightSeifertMatrix]
  exact isUnit_one.neg

/-- The Seifert matrix of the stevedore knot `6₁` has determinant `-2`. -/
@[simp]
theorem det_stevedoreSeifertMatrix : stevedoreSeifertMatrix.det = -2 := by
  rw [Matrix.det_fin_two]; simp

/-- The Seifert matrix of the stevedore knot `6₁` is nonsingular (`det = -2 ≠ 0`). -/
theorem isNonsingularSeifertMatrix_stevedoreSeifertMatrix :
    IsNonsingularSeifertMatrix stevedoreSeifertMatrix := by simp

/-- The Seifert matrix of the stevedore knot `6₁` is not unimodular over `ℤ` (`det = -2`). -/
theorem not_isUnimodularSeifertMatrix_stevedoreSeifertMatrix :
    ¬ IsUnimodularSeifertMatrix stevedoreSeifertMatrix := by
  rw [isUnimodularSeifertMatrix_iff, det_stevedoreSeifertMatrix]
  intro hu
  rcases Int.isUnit_eq_one_or hu with h | h <;> omega

end ConcreteWitnesses

/-! ### 2. Minimal `S`-Equivalence Size, Algebraic Genus, and Seifert Monodromy -/

namespace IntegralSquareMatrix

/-- Minimal size `m : ℕ` among all integral square matrices `S`-equivalent to `X`. -/
noncomputable def minSEquivSize (X : IntegralSquareMatrix) : ℕ :=
  sInf {m : ℕ | ∃ W : Matrix (Fin m) (Fin m) ℤ, X.SEquivalent ⟨m, W⟩}

/-- Defining formula for `IntegralSquareMatrix.minSEquivSize`. -/
theorem minSEquivSize_def (X : IntegralSquareMatrix) :
    X.minSEquivSize = sInf {m : ℕ | ∃ W : Matrix (Fin m) (Fin m) ℤ, X.SEquivalent ⟨m, W⟩} := rfl

/-- Algebraic genus `⌊minSEquivSize X / 2⌋` of an `S`-equivalence class on
`IntegralSquareMatrix`. -/
noncomputable def algebraicGenus (X : IntegralSquareMatrix) : ℕ :=
  X.minSEquivSize / 2

/-- Defining formula for `IntegralSquareMatrix.algebraicGenus`. -/
theorem algebraicGenus_def (X : IntegralSquareMatrix) :
    X.algebraicGenus = X.minSEquivSize / 2 := rfl

/-- Every `X : IntegralSquareMatrix` is `S`-equivalent to a representative achieving
`X.minSEquivSize`. -/
theorem exists_sEquivalent_minSEquivSize (X : IntegralSquareMatrix) :
    ∃ W : Matrix (Fin X.minSEquivSize) (Fin X.minSEquivSize) ℤ,
      X.SEquivalent ⟨X.minSEquivSize, W⟩ := by
  have hne : ({m : ℕ | ∃ W : Matrix (Fin m) (Fin m) ℤ, X.SEquivalent ⟨m, W⟩}).Nonempty :=
    ⟨X.1, X.2, by rcases X with ⟨n, V⟩; exact SEquivalent.refl _⟩
  exact Nat.sInf_mem hne

/-- If `X` is `S`-equivalent to `Y`, then `X.minSEquivSize ≤ Y.1`. -/
theorem minSEquivSize_le_of_sEquivalent {X Y : IntegralSquareMatrix} (h : X.SEquivalent Y) :
    X.minSEquivSize ≤ Y.1 := by
  refine Nat.sInf_le ?_
  rcases Y with ⟨m, W⟩
  exact ⟨W, h⟩

/-- The minimal `S`-equivalence size of `X` never exceeds its ambient size `X.1`. -/
theorem minSEquivSize_le_fst (X : IntegralSquareMatrix) : X.minSEquivSize ≤ X.1 :=
  minSEquivSize_le_of_sEquivalent (SEquivalent.refl X)

/-- `S`-equivalent integral square matrices have identical minimal `S`-equivalence size. -/
theorem SEquivalent.minSEquivSize_eq {X Y : IntegralSquareMatrix} (h : X.SEquivalent Y) :
    X.minSEquivSize = Y.minSEquivSize := by
  have hset : {m : ℕ | ∃ W : Matrix (Fin m) (Fin m) ℤ, X.SEquivalent ⟨m, W⟩} =
      {m : ℕ | ∃ W : Matrix (Fin m) (Fin m) ℤ, Y.SEquivalent ⟨m, W⟩} := by
    ext m
    exact ⟨fun ⟨W, hXW⟩ ↦ ⟨W, h.symm.trans hXW⟩, fun ⟨W, hYW⟩ ↦ ⟨W, h.trans hYW⟩⟩
  rw [minSEquivSize_def, minSEquivSize_def, hset]

/-- `S`-equivalent integral square matrices have identical algebraic genus. -/
theorem SEquivalent.algebraicGenus_eq {X Y : IntegralSquareMatrix} (h : X.SEquivalent Y) :
    X.algebraicGenus = Y.algebraicGenus := by
  rw [algebraicGenus_def, algebraicGenus_def, h.minSEquivSize_eq]

/-- The minimal `S`-equivalence size has the same parity as `X.1`. -/
theorem minSEquivSize_mod_two_eq (X : IntegralSquareMatrix) :
    X.minSEquivSize % 2 = X.1 % 2 := by
  obtain ⟨W, hXW⟩ := X.exists_sEquivalent_minSEquivSize
  exact hXW.symm.size_mod_two_eq

end IntegralSquareMatrix

section Monodromy

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The *algebraic Seifert monodromy* `M_V = V⁻¹ * Vᵀ` of a square matrix `V` over `R`
(meaningful when `hV : IsUnimodularSeifertMatrix V`, i.e. `IsUnit V.det`). -/
noncomputable def seifertMonodromy (V : Matrix ι ι R) : Matrix ι ι R :=
  V⁻¹ * Vᵀ

/-- Defining formula for `seifertMonodromy`. -/
theorem seifertMonodromy_def (V : Matrix ι ι R) :
    seifertMonodromy V = V⁻¹ * Vᵀ := rfl

/-- For a unimodular Seifert matrix `V`, multiplying `seifertMonodromy V` on the left by `V`
recovers `Vᵀ`. -/
theorem IsUnimodularSeifertMatrix.mul_seifertMonodromy {V : Matrix ι ι R}
    (hV : IsUnimodularSeifertMatrix V) :
    V * seifertMonodromy V = Vᵀ :=
  Matrix.mul_nonsing_inv_cancel_left V Vᵀ hV

/-- For a unimodular Seifert matrix `V`, the algebraic Seifert monodromy has determinant `1`. -/
theorem IsUnimodularSeifertMatrix.det_seifertMonodromy {V : Matrix ι ι R}
    (hV : IsUnimodularSeifertMatrix V) :
    (seifertMonodromy V).det = 1 := by
  rw [seifertMonodromy_def, Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_transpose]
  exact Ring.inverse_mul_cancel V.det hV

/-- The *rational Seifert monodromy* `(V_ℚ)⁻¹ * (V_ℚ)ᵀ` of an integral square matrix `V`,
obtained by scalar extension along `ℤ → ℚ` (meaningful when `IsNonsingularSeifertMatrix V`). -/
noncomputable def rationalSeifertMonodromy (V : Matrix ι ι ℤ) : Matrix ι ι ℚ :=
  seifertMonodromy (V.map (Int.castRingHom ℚ))

/-- Defining formula for `rationalSeifertMonodromy`. -/
theorem rationalSeifertMonodromy_def (V : Matrix ι ι ℤ) :
    rationalSeifertMonodromy V = seifertMonodromy (V.map (Int.castRingHom ℚ)) := rfl

/-- Scalar extension to `ℚ` sends every nonsingular integral Seifert matrix to a unimodular
matrix over `ℚ`. -/
theorem IsNonsingularSeifertMatrix.isUnimodularSeifertMatrix_map_rat {V : Matrix ι ι ℤ}
    (hV : IsNonsingularSeifertMatrix V) :
    IsUnimodularSeifertMatrix (V.map (Int.castRingHom ℚ)) := by
  rw [isUnimodularSeifertMatrix_iff, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Int.coe_castRingHom]
  exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hV)

/-- For a nonsingular integral Seifert matrix `V`, the rational Seifert monodromy has
determinant `1`. -/
theorem IsNonsingularSeifertMatrix.det_rationalSeifertMonodromy {V : Matrix ι ι ℤ}
    (hV : IsNonsingularSeifertMatrix V) :
    (rationalSeifertMonodromy V).det = 1 :=
  hV.isUnimodularSeifertMatrix_map_rat.det_seifertMonodromy

end Monodromy

/-! ### 3. Trotter's Primitive Isotropic Tube-Compression Reduction -/

section Compression

/-- `S`-equivalence preserves the determinant of the skew-symmetric intersection form `V - Vᵀ`. -/
theorem IntegralSquareMatrix.SEquivalent.det_sub_transpose_eq {X Y : IntegralSquareMatrix}
    (h : X.SEquivalent Y) :
    (X.2 - X.2ᵀ).det = (Y.2 - Y.2ᵀ).det := by
  rw [← eval₂_one_alexander X.2, ← eval₂_one_alexander Y.2, h.alexander_eq]

/-- `S`-equivalence preserves and reflects unimodularity of the intersection form `V - Vᵀ`. -/
theorem IntegralSquareMatrix.SEquivalent.isUnit_det_sub_transpose_iff {X Y : IntegralSquareMatrix}
    (h : X.SEquivalent Y) :
    IsUnit (X.2 - X.2ᵀ).det ↔ IsUnit (Y.2 - Y.2ᵀ).det := by
  rw [h.det_sub_transpose_eq]

/-- Over an integral domain `R`, a finite square matrix `V` has determinant `0` if and only if the
kernel of `V.mulVecLin` is nontrivial. -/
theorem det_eq_zero_iff_ker_mulVecLin_ne_bot {R : Type*} [CommRing R] [IsDomain R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι R) :
    V.det = 0 ↔ LinearMap.ker V.mulVecLin ≠ ⊥ := by
  rw [← Matrix.exists_mulVec_eq_zero_iff, Submodule.ne_bot_iff]
  exact ⟨fun ⟨v, hv, h0⟩ ↦ ⟨v, h0, hv⟩, fun ⟨v, h0, hv⟩ ↦ ⟨v, hv, h0⟩⟩

/-- Over an integral domain `R`, a finite square matrix `V` has determinant `0` if and only if the
kernel of `Vᵀ.mulVecLin` is nontrivial. -/
theorem det_eq_zero_iff_ker_transpose_mulVecLin_ne_bot {R : Type*} [CommRing R] [IsDomain R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι R) :
    V.det = 0 ↔ LinearMap.ker Vᵀ.mulVecLin ≠ ⊥ := by
  rw [← Matrix.det_transpose, det_eq_zero_iff_ker_mulVecLin_ne_bot]

private lemma exists_primitive_ker_and_dual {n : ℕ} {V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ}
    (hI : IsUnit (V - Vᵀ).det) (hdet : V.det = 0) :
    ∃ (e₀ : Module.Basis (Fin (n + 2)) ℤ (Fin (n + 2) → ℤ)) (v₀ : Fin (n + 2) → ℤ),
      V *ᵥ e₀ (Fin.last (n + 1)) = 0 ∧ e₀ (Fin.last (n + 1)) ⬝ᵥ (V *ᵥ v₀) = 1 := by
  obtain ⟨u₀, hu₀_ne, hu₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let K : Submodule ℤ (Fin (n + 2) → ℤ) := LinearMap.ker V.mulVecLin
  let ⟨k, s⟩ := K.smithNormalForm (Pi.basisFun ℤ (Fin (n + 2)))
  have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hu₀_ne (by
    subst hk0
    exact congrArg Subtype.val (s.bN.ext_elem (x := ⟨u₀, hu₀_ker⟩) (y := 0) fun i ↦ i.elim0))
  let j₀ : Fin k := ⟨0, hk⟩
  let v₁ : Fin (n + 2) → ℤ := s.bM (s.f j₀)
  have hv₁_ker : V *ᵥ v₁ = 0 := by
    have hb0_ne : (s.bN j₀ : Fin (n + 2) → ℤ) ≠ 0 := Subtype.coe_ne_coe.mpr (s.bN.ne_zero j₀)
    have ha0_ne : s.a j₀ ≠ 0 := fun h0 ↦ hb0_ne (by rw [s.snf j₀, h0, zero_smul])
    have h1 : V *ᵥ (s.bN j₀ : Fin (n + 2) → ℤ) = 0 := (s.bN j₀).property
    rw [s.snf j₀, Matrix.mulVec_smul, smul_eq_zero] at h1
    exact h1.resolve_left ha0_ne
  let e₀ := s.bM.reindex (Equiv.swap (s.f j₀) (Fin.last (n + 1)))
  have he₀_last : e₀ (Fin.last (n + 1)) = v₁ := by simp [e₀, v₁]
  let w : Fin (n + 2) → ℤ := fun m ↦ e₀.coord (Fin.last (n + 1)) (Pi.single m 1)
  have hvw : v₁ ⬝ᵥ w = 1 := by
    have hcoord : ∀ x : Fin (n + 2) → ℤ, x ⬝ᵥ w = e₀.coord (Fin.last (n + 1)) x := fun x ↦ by
      conv_rhs => rw [← Finset.univ_sum_single x]
      rw [map_sum, dotProduct]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsmul : Pi.single m (x m) = x m • (Pi.single m 1 : Fin (n + 2) → ℤ) := by
        ext r; simp [Pi.single_apply]
      rw [hsmul, map_smul, smul_eq_mul]
    rw [hcoord, ← he₀_last, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  let v₀ : Fin (n + 2) → ℤ := (V - Vᵀ)⁻¹ *ᵥ w
  have hVT : v₁ ⬝ᵥ (Vᵀ *ᵥ v₀) = 0 := by
    rw [dotProduct_mulVec, vecMul_transpose, hv₁_ker, zero_dotProduct]
  have hv₀ : v₁ ⬝ᵥ (V *ᵥ v₀) = 1 := by
    have hsub : v₁ ⬝ᵥ (V *ᵥ v₀) = v₁ ⬝ᵥ ((V - Vᵀ) *ᵥ v₀) := by
      simp [Matrix.sub_mulVec, dotProduct_sub, hVT]
    rw [hsub]; dsimp only [v₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (V - Vᵀ) hI, Matrix.one_mulVec, hvw]
  exact ⟨e₀, v₀, by rw [he₀_last, hv₁_ker], by rw [he₀_last, hv₀]⟩

/-- **Primitive isotropic basis extension under unimodular intersection**: if
`V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ` satisfies `IsUnit (V - Vᵀ).det` and `V.det = 0`, then
there exists an unimodular matrix `Q` (`IsUnit Q.det`) such that in `Q * V * Qᵀ`, the last column
vanishes identically and the last row equals `Pi.single (Fin.castSucc (Fin.last n)) 1`. -/
theorem exists_congr_col_last_eq_zero_row_last_eq_single {n : ℕ}
    {V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ}
    (hI : IsUnit (V - Vᵀ).det) (hdet : V.det = 0) :
    ∃ Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ, IsUnit Q.det ∧
      (∀ i, (Q * V * Qᵀ) i (Fin.last (n + 1)) = 0) ∧
      (Q * V * Qᵀ) (Fin.last (n + 1)) = Pi.single (Fin.castSucc (Fin.last n)) 1 := by
  obtain ⟨e₀, v₀_raw, hv₁_ker, hφ_v₀_raw⟩ := exists_primitive_ker_and_dual hI hdet
  let v₁ : Fin (n + 2) → ℤ := e₀ (Fin.last (n + 1))
  let φ : (Fin (n + 2) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ v₁ ⬝ᵥ (V *ᵥ x)
      map_add' := fun x y ↦ by rw [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun r x ↦ by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl }
  have hφ_v₁ : φ v₁ = 0 := by simp [φ, v₁, hv₁_ker]
  let ιN : (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin (n + 2) → ℤ) :=
    { toFun := fun y ↦ ∑ j : Fin (n + 1), y j • e₀ j.castSucc
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by simp [Finset.smul_sum, mul_smul] }
  let ψ : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ := φ.comp ιN
  let y₀ : Fin (n + 1) → ℤ := fun j ↦ e₀.repr v₀_raw j.castSucc
  have hψ_y₀ : ψ y₀ = 1 := by
    have hsum : ιN y₀ + (e₀.repr v₀_raw (Fin.last (n + 1))) • v₁ = v₀_raw := by
      have hrepr := e₀.sum_repr v₀_raw; rw [Fin.sum_univ_castSucc] at hrepr; exact hrepr
    have h1 := congrArg φ hsum
    rw [map_add, map_smul, hφ_v₁, smul_zero, add_zero] at h1
    exact h1.trans hφ_v₀_raw
  let splitN : (LinearMap.ker ψ × ℤ) ≃ₗ[ℤ] (Fin (n + 1) → ℤ) :=
    { toFun := fun p ↦ p.1.val + p.2 • y₀
      map_add' := fun p q ↦ by
        change (p.1.val + q.1.val) + (p.2 + q.2) • y₀ = (p.1.val + p.2 • y₀) + (q.1.val + q.2 • y₀)
        rw [add_smul]; abel
      map_smul' := fun r p ↦ by
        change r • p.1.val + (r * p.2) • y₀ = r • (p.1.val + p.2 • y₀)
        rw [smul_add, mul_smul]
      invFun := fun y ↦ (⟨y - ψ y • y₀, by
        rw [LinearMap.mem_ker, map_sub, map_smul, hψ_y₀, smul_eq_mul, mul_one, sub_self]⟩, ψ y)
      left_inv := fun ⟨⟨u, hu⟩, t⟩ ↦ by
        have hψt : ψ (u + t • y₀) = t := by
          rw [map_add, (show ψ u = 0 from hu), zero_add, map_smul, hψ_y₀, smul_eq_mul, mul_one]
        ext
        · change (u + t • y₀ - ψ (u + t • y₀) • y₀) _ = u _; rw [hψt, add_sub_cancel_right]
        · exact hψt
      right_inv := fun y ↦ sub_add_cancel y (ψ y • y₀) }
  have hrank : Module.finrank ℤ (LinearMap.ker ψ) = n := by
    have h1 := splitN.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at h1; omega
  let bU := (Module.finBasis ℤ (LinearMap.ker ψ)).reindex (finCongr hrank)
  let bN1 := (bU.prod (Module.Basis.singleton (Fin 1) ℤ)).map splitN
  let e_sum : ((Fin (n + 1) → ℤ) × (Fin 1 → ℤ)) ≃ₗ[ℤ] (Fin (n + 2) → ℤ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin (n + 1)) (Fin 1) ℤ ℤ).symm.trans
      ((e₀.reindex (finSumFinEquiv (m := n + 1) (n := 1)).symm).equivFun.symm)
  let σ_idx : (Fin n ⊕ Fin 1) ⊕ Fin 1 ≃ Fin n ⊕ Fin 2 :=
    (Equiv.sumAssoc (Fin n) (Fin 1) (Fin 1)).trans
      (Equiv.sumCongr (Equiv.refl (Fin n)) (finSumFinEquiv (m := 1) (n := 1)))
  let B := ((bN1.prod (Pi.basisFun ℤ (Fin 1))).map e_sum).reindex σ_idx
  have he_sum : ∀ (y : Fin (n + 1) → ℤ) (z : Fin 1 → ℤ), e_sum (y, z) = ιN y + z 0 • v₁ :=
    fun y z ↦ by
      change (e₀.reindex (finSumFinEquiv (m := n + 1) (n := 1)).symm).equivFun.symm
        (Sum.elim y z) = _
      rw [Module.Basis.equivFun_symm_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
      simp only [Sum.elim_inl, Sum.elim_inr, Module.Basis.reindex_apply, Equiv.symm_symm]
      have hc : ∀ j : Fin (n + 1), finSumFinEquiv (m := n + 1) (n := 1) (.inl j) = j.castSucc :=
        fun j ↦ by ext; simp
      have hl : finSumFinEquiv (m := n + 1) (n := 1) (.inr 0) = Fin.last (n + 1) := by ext; simp
      simp only [hc, hl, v₁, ιN, LinearMap.coe_mk, AddHom.coe_mk]
  have hB_inl : ∀ i : Fin n, B (.inl i) = ιN (bU i).val := fun i ↦ by
    have hσ : σ_idx.symm (.inl i) = .inl (.inl i) := rfl
    rw [Module.Basis.reindex_apply, hσ, Module.Basis.map_apply, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, he_sum, Pi.zero_apply,
      zero_smul, add_zero]; simp [bN1, splitN, Module.Basis.prod_apply]
  have hB_inr0 : B (.inr 0) = ιN y₀ := by
    have hσ : σ_idx.symm (.inr 0) = .inl (.inr 0) := rfl
    rw [Module.Basis.reindex_apply, hσ, Module.Basis.map_apply, Module.Basis.prod_apply]
    simp only [Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply, he_sum, Pi.zero_apply,
      zero_smul, add_zero]; simp [bN1, splitN, Module.Basis.prod_apply]
  have hB_inr1 : B (.inr 1) = v₁ := by
    have hσ : σ_idx.symm (.inr 1) = .inr 0 := rfl
    rw [Module.Basis.reindex_apply, hσ, Module.Basis.map_apply, Module.Basis.prod_apply]
    simp [he_sum]
  let P : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℤ := Matrix.of fun p q ↦ B p (finSumFinEquiv q)
  let P_inv : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℤ :=
    Matrix.of fun q p ↦ B.repr (Pi.basisFun ℤ (Fin (n + 2)) (finSumFinEquiv q)) p
  have hP_inv_P : P_inv * P = 1 := by
    ext q r; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum := congrFun (B.sum_repr (Pi.basisFun ℤ (Fin (n + 2)) (finSumFinEquiv q)))
      (finSumFinEquiv r)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply,
      Pi.single_apply, finSumFinEquiv.injective.eq_iff] at hsum
    simpa [P, P_inv, eq_comm] using hsum
  have hP_unit : IsUnit P.det :=
    IsUnit.of_mul_eq_one P_inv.det (by rw [mul_comm, ← det_mul, hP_inv_P, det_one])
  let W_sum := P * V.submatrix finSumFinEquiv finSumFinEquiv * Pᵀ
  have hW_entry : ∀ p q, W_sum p q = B p ⬝ᵥ (V *ᵥ B q) := fun p q ↦ by
    simp only [W_sum, P, Matrix.mul_apply, transpose_apply, submatrix_apply, of_apply, dotProduct,
      mulVec, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine (finSumFinEquiv.sum_comp (fun a ↦ ∑ c, B p a * V a (finSumFinEquiv c) *
      B q (finSumFinEquiv c))).trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    exact (finSumFinEquiv.sum_comp (fun c ↦ B p a * V a c * B q c)).trans
      (Finset.sum_congr rfl fun c _ ↦ mul_assoc _ _ _)
  let Q_fin := P.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hQ_congr : Q_fin * V * Q_finᵀ = W_sum.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    have hV_sub : V = (V.submatrix finSumFinEquiv finSumFinEquiv).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by ext; simp
    have hQT : Q_finᵀ = Pᵀ.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
    conv_lhs => rw [hV_sub, hQT]
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have hinr1 : (finSumFinEquiv (m := n) (n := 2)).symm (Fin.last (n + 1)) = .inr 1 :=
    (finSumFinEquiv (m := n) (n := 2)).injective (by ext; simp)
  have hinr0 : (finSumFinEquiv (m := n) (n := 2)).symm (Fin.castSucc (Fin.last n)) = .inr 0 :=
    (finSumFinEquiv (m := n) (n := 2)).injective (by ext; simp)
  refine ⟨Q_fin, (Matrix.det_submatrix_equiv_self finSumFinEquiv.symm P).symm ▸ hP_unit,
    fun i ↦ ?_, ?_⟩
  · rw [hQ_congr, submatrix_apply, hinr1, hW_entry, hB_inr1, hv₁_ker, dotProduct_zero]
  · ext j; rw [hQ_congr, submatrix_apply, hinr1, hW_entry, hB_inr1]
    rcases hjs : (finSumFinEquiv (m := n) (n := 2)).symm j with k | k
    · rw [hB_inl, Pi.single_eq_of_ne (fun h ↦ by simp [h, hinr0] at hjs)]; exact (bU k).property
    · fin_cases k
      · have hj_eq : j = Fin.castSucc (Fin.last n) :=
          (finSumFinEquiv (m := n) (n := 2)).symm.injective (hjs.trans hinr0.symm)
        subst hj_eq; rw [show B (Sum.inr ⟨0, _⟩) = B (.inr 0) from rfl, hB_inr0, Pi.single_eq_same]
        exact hψ_y₀
      · rw [show B (Sum.inr ⟨1, _⟩) = B (.inr 1) from rfl, hB_inr1,
          Pi.single_eq_of_ne (fun h ↦ by simp [h, hinr0] at hjs)]; exact hφ_v₁

/-- **Trotter's primitive tube-compression reduction** (`Fin (n + 2)` form): if
`V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ` has unimodular intersection form `IsUnit (V - Vᵀ).det`
and `V.det = 0`, then `⟨n + 2, V⟩` is `S`-equivalent via an explicit single row-enlargement and
unimodular congruence to some `⟨n, W⟩` with `(W - Wᵀ).det = (V - Vᵀ).det`. -/
theorem exists_sEquivalent_fin_of_det_eq_zero {n : ℕ}
    {V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ}
    (hI : IsUnit (V - Vᵀ).det) (hdet : V.det = 0) :
    ∃ W : Matrix (Fin n) (Fin n) ℤ, IntegralSquareMatrix.SEquivalent ⟨n + 2, V⟩ ⟨n, W⟩ ∧
      (W - Wᵀ).det = (V - Vᵀ).det ∧
      ∃ (R_mat : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) (η : Fin n → ℤ),
        IsUnit R_mat.det ∧ R_mat * V * R_matᵀ = enlargeRowFin W η := by
  obtain ⟨Q_fin, hQ_unit, hcol_fin, hrow_fin⟩ :=
    exists_congr_col_last_eq_zero_row_last_eq_single hI hdet
  let W_sum : Matrix (Fin n ⊕ Fin 2) (Fin n ⊕ Fin 2) ℤ :=
    (Q_fin * V * Q_finᵀ).submatrix finSumFinEquiv finSumFinEquiv
  have hinr1 : finSumFinEquiv (m := n) (n := 2) (.inr 1) = Fin.last (n + 1) := by ext; simp
  have hinr0 : finSumFinEquiv (m := n) (n := 2) (.inr 0) = Fin.castSucc (Fin.last n) := by ext; simp
  have hcol : ∀ p, W_sum p (.inr 1) = 0 := fun p ↦ by simp [W_sum, hinr1, hcol_fin]
  have hrow : W_sum (.inr 1) = Pi.single (.inr 0) ((1 : ℤˣ) : ℤ) := by
    ext q; simp only [W_sum, submatrix_apply, hinr1, Units.val_one]
    rw [congrFun hrow_fin (finSumFinEquiv q), ← hinr0]
    by_cases hq : q = .inr 0
    · subst hq; simp
    · rw [Pi.single_eq_of_ne (finSumFinEquiv.injective.ne hq), Pi.single_eq_of_ne hq]
  obtain ⟨P, η, hP_unit, hPW⟩ := exists_mul_mul_transpose_eq_enlargeRow W_sum hrow hcol
  let P_fin := P.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let R_mat := P_fin * Q_fin
  have hR_unit : IsUnit R_mat.det := by
    rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self]; exact hP_unit.mul hQ_unit
  have hR_congr : R_mat * V * R_matᵀ = enlargeRowFin W_sum.toBlocks₁₁ η := by
    have hQV : Q_fin * V * Q_finᵀ =
        W_sum.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by ext; simp [W_sum]
    have hPT : P_finᵀ = Pᵀ.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
    calc R_mat * V * R_matᵀ
        = P_fin * (Q_fin * V * Q_finᵀ) * P_finᵀ := by simp [R_mat, transpose_mul, Matrix.mul_assoc]
      _ = (P * W_sum * Pᵀ).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
          rw [hQV, hPT, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      _ = enlargeRowFin W_sum.toBlocks₁₁ η := by rw [hPW, enlargeRowFin_def]
  have hSE : IntegralSquareMatrix.SEquivalent ⟨n + 2, V⟩ ⟨n, W_sum.toBlocks₁₁⟩ :=
    (IntegralSquareMatrix.sEquivalent_congr V R_mat hR_unit).trans
      (hR_congr ▸ (IntegralSquareMatrix.sEquivalent_enlargeRow W_sum.toBlocks₁₁ η).symm)
  exact ⟨W_sum.toBlocks₁₁, hSE, hSE.symm.det_sub_transpose_eq, R_mat, η, hR_unit, hR_congr⟩

/-- **Trotter's primitive tube-compression reduction** (general size `m` form): if
`V : Matrix (Fin m) (Fin m) ℤ` satisfies `IsUnit (V - Vᵀ).det` and `V.det = 0`, then `2 ≤ m` and
`⟨m, V⟩` is `S`-equivalent to an `(m - 2) × (m - 2)` integer matrix. -/
theorem exists_sEquivalent_smaller_of_det_eq_zero {m : ℕ} {V : Matrix (Fin m) (Fin m) ℤ}
    (hI : IsUnit (V - Vᵀ).det) (hdet : V.det = 0) :
    ∃ (n : ℕ) (W : Matrix (Fin n) (Fin n) ℤ),
      n + 2 = m ∧ IntegralSquareMatrix.SEquivalent ⟨m, V⟩ ⟨n, W⟩ := by
  obtain ⟨k, hk⟩ : Even m := by
    simpa using ((isKnotSeifertMatrix_int_iff_isUnit V).mpr hI).even_card
  rcases k with _ | k
  · simp only [Nat.zero_add] at hk
    subst hk
    simp at hdet
  · have hm : 2 * k + 2 = m := by omega
    subst hm
    obtain ⟨W, hW, -⟩ := exists_sEquivalent_fin_of_det_eq_zero hI hdet
    exact ⟨2 * k, W, rfl, hW⟩

/-- Every minimal-size representative in the `S`-equivalence class of an integral square matrix `X`
with unimodular intersection form `IsUnit (X.2 - X.2ᵀ).det` is nonsingular. -/
theorem IntegralSquareMatrix.isNonsingularSeifertMatrix_of_sEquivalent_minSEquivSize
    {X : IntegralSquareMatrix} (hI : IsUnit (X.2 - X.2ᵀ).det)
    {W : Matrix (Fin X.minSEquivSize) (Fin X.minSEquivSize) ℤ}
    (hXW : X.SEquivalent ⟨X.minSEquivSize, W⟩) :
    IsNonsingularSeifertMatrix W := by
  rw [isNonsingularSeifertMatrix_iff]
  intro hdet
  have hIW : IsUnit (W - Wᵀ).det := (hXW.isUnit_det_sub_transpose_iff).mp hI
  obtain ⟨n, W', hn, hWW'⟩ := exists_sEquivalent_smaller_of_det_eq_zero hIW hdet
  have hle : X.minSEquivSize ≤ n := X.minSEquivSize_le_of_sEquivalent (hXW.trans hWW')
  omega

/-- Every `X : IntegralSquareMatrix` with unimodular intersection form `IsUnit (X.2 - X.2ᵀ).det`
is `S`-equivalent to a nonsingular integral square matrix of even size `2 * k`. -/
theorem exists_sEquivalent_isNonsingularSeifertMatrix {X : IntegralSquareMatrix}
    (hI : IsUnit (X.2 - X.2ᵀ).det) :
    ∃ (k : ℕ) (W : Matrix (Fin (2 * k)) (Fin (2 * k)) ℤ),
      X.SEquivalent ⟨2 * k, W⟩ ∧ IsNonsingularSeifertMatrix W := by
  obtain ⟨W₀, hXW₀⟩ := X.exists_sEquivalent_minSEquivSize
  have hns : IsNonsingularSeifertMatrix W₀ :=
    X.isNonsingularSeifertMatrix_of_sEquivalent_minSEquivSize hI hXW₀
  have hIW₀ : IsUnit (W₀ - W₀ᵀ).det := (hXW₀.isUnit_det_sub_transpose_iff).mp hI
  obtain ⟨k, hk⟩ : Even X.minSEquivSize := by
    simpa using ((isKnotSeifertMatrix_int_iff_isUnit W₀).mpr hIW₀).even_card
  have h2k : X.minSEquivSize = 2 * k := by omega
  let e : Fin (2 * k) ≃ Fin X.minSEquivSize := finCongr h2k.symm
  exact ⟨k, W₀.submatrix e e,
    hXW₀.trans (IntegralSquareMatrix.sEquivalent_of_equiv e W₀), hns.submatrix_equiv e⟩

/-- The singular `2 × 2` integer matrix `Matrix.of ![![0, 2], ![0, 0]]`, witnessing the sharpness
of `IsUnit (V - Vᵀ).det` in Trotter's tube-compression theorem. -/
def degenerateNonKnotMatrix : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 2], ![0, 0]]

/-- Defining formula for `degenerateNonKnotMatrix`. -/
theorem degenerateNonKnotMatrix_def :
    degenerateNonKnotMatrix = Matrix.of ![![0, 2], ![0, 0]] := rfl

/-- Entrywise evaluation of `degenerateNonKnotMatrix`. -/
@[simp, grind =]
theorem degenerateNonKnotMatrix_apply (i j : Fin 2) :
    degenerateNonKnotMatrix i j = Matrix.of ![![(0 : ℤ), 2], ![0, 0]] i j := rfl

/-- `degenerateNonKnotMatrix` has determinant `0`. -/
@[simp]
theorem det_degenerateNonKnotMatrix : degenerateNonKnotMatrix.det = 0 := by
  rw [Matrix.det_fin_two]; simp

/-- `degenerateNonKnotMatrix` is singular (`¬ IsNonsingularSeifertMatrix`). -/
theorem not_isNonsingularSeifertMatrix_degenerateNonKnotMatrix :
    ¬ IsNonsingularSeifertMatrix degenerateNonKnotMatrix := by simp

/-- The skew-symmetric form of `degenerateNonKnotMatrix` has determinant `4`. -/
@[simp]
theorem det_sub_transpose_degenerateNonKnotMatrix :
    (degenerateNonKnotMatrix - degenerateNonKnotMatrixᵀ).det = 4 := by
  rw [Matrix.det_fin_two]; simp

/-- The skew-symmetric form of `degenerateNonKnotMatrix` is not unimodular over `ℤ`. -/
theorem not_isUnit_det_sub_transpose_degenerateNonKnotMatrix :
    ¬ IsUnit (degenerateNonKnotMatrix - degenerateNonKnotMatrixᵀ).det := by
  rw [det_sub_transpose_degenerateNonKnotMatrix]
  intro hu
  rcases Int.isUnit_eq_one_or hu with h | h <;> omega

/-- Despite having determinant `0`, `⟨2, degenerateNonKnotMatrix⟩` is not `S`-equivalent to any
`0 × 0` integer matrix. -/
theorem not_sEquivalent_degenerateNonKnotMatrix_fin_zero (U : Matrix (Fin 0) (Fin 0) ℤ) :
    ¬ IntegralSquareMatrix.SEquivalent ⟨2, degenerateNonKnotMatrix⟩ ⟨0, U⟩ := by
  intro h
  have hdet := h.det_sub_transpose_eq
  simp only [det_sub_transpose_degenerateNonKnotMatrix, Matrix.det_isEmpty] at hdet
  omega

/-- Specializing `not_sEquivalent_degenerateNonKnotMatrix_fin_zero` to the zero `0 × 0`
matrix. -/
theorem not_sEquivalent_degenerateNonKnotMatrix_zero :
    ¬ IntegralSquareMatrix.SEquivalent ⟨2, degenerateNonKnotMatrix⟩ ⟨0, 0⟩ :=
  not_sEquivalent_degenerateNonKnotMatrix_fin_zero 0

/-- The minimal `S`-equivalence size of `⟨2, degenerateNonKnotMatrix⟩` is `2`, even though its
determinant is `0`. -/
theorem minSEquivSize_degenerateNonKnotMatrix :
    IntegralSquareMatrix.minSEquivSize ⟨2, degenerateNonKnotMatrix⟩ = 2 := by
  set X : IntegralSquareMatrix := ⟨2, degenerateNonKnotMatrix⟩
  have hle : IntegralSquareMatrix.minSEquivSize X ≤ 2 := IntegralSquareMatrix.minSEquivSize_le_fst X
  have hmod : IntegralSquareMatrix.minSEquivSize X % 2 = 2 % 2 :=
    IntegralSquareMatrix.minSEquivSize_mod_two_eq X
  obtain ⟨W, hXW⟩ := IntegralSquareMatrix.exists_sEquivalent_minSEquivSize X
  have hne0 : IntegralSquareMatrix.minSEquivSize X ≠ 0 := by
    intro h0
    have hX0 : X.SEquivalent ⟨0, W.submatrix (finCongr h0.symm) (finCongr h0.symm)⟩ :=
      hXW.trans (IntegralSquareMatrix.sEquivalent_of_equiv (finCongr h0.symm) W)
    exact not_sEquivalent_degenerateNonKnotMatrix_fin_zero _ hX0
  omega

end Compression

/-! ### 4. Trotter's Determinant Invariance, Monodromy Polynomial, and Algebraic Fiberedness -/

section TrotterInvariance

/-- **Trotter's size invariance**: any two `S`-equivalent nonsingular integral square matrices have
equal sizes. -/
theorem IntegralSquareMatrix.SEquivalent.size_eq_of_isNonsingularSeifertMatrix {n₁ n₂ : ℕ}
    {W₁ : Matrix (Fin n₁) (Fin n₁) ℤ} {W₂ : Matrix (Fin n₂) (Fin n₂) ℤ}
    (h : IntegralSquareMatrix.SEquivalent ⟨n₁, W₁⟩ ⟨n₂, W₂⟩)
    (h₁ : IsNonsingularSeifertMatrix W₁) (h₂ : IsNonsingularSeifertMatrix W₂) :
    n₁ = n₂ := by
  have hd₁ := Matrix.natDegree_conwayPolynomial_of_det_ne_zero h₁
  have hd₂ := Matrix.natDegree_conwayPolynomial_of_det_ne_zero h₂
  rw [Fintype.card_fin] at hd₁ hd₂
  rw [← hd₁, ← hd₂, h.conwayPolynomial_eq]

/-- **Trotter's sign-exact determinant invariance**: any two `S`-equivalent nonsingular integral
square matrices have identical determinants (`W₁.det = W₂.det`). -/
theorem IntegralSquareMatrix.SEquivalent.det_eq_of_isNonsingularSeifertMatrix {n₁ n₂ : ℕ}
    {W₁ : Matrix (Fin n₁) (Fin n₁) ℤ} {W₂ : Matrix (Fin n₂) (Fin n₂) ℤ}
    (h : IntegralSquareMatrix.SEquivalent ⟨n₁, W₁⟩ ⟨n₂, W₂⟩)
    (h₁ : IsNonsingularSeifertMatrix W₁) (h₂ : IsNonsingularSeifertMatrix W₂) :
    W₁.det = W₂.det := by
  have hn : n₁ = n₂ := h.size_eq_of_isNonsingularSeifertMatrix h₁ h₂
  subst hn
  have hc₁ := W₁.coeff_conwayPolynomial_card
  have hc₂ := W₂.coeff_conwayPolynomial_card
  rw [Fintype.card_fin] at hc₁ hc₂
  have hcoeff : (-1 : ℤ) ^ n₁ * W₁.det = (-1 : ℤ) ^ n₁ * W₂.det := by
    rw [← hc₁, ← hc₂, h.conwayPolynomial_eq]
  have hsq : (-1 : ℤ) ^ n₁ * (-1 : ℤ) ^ n₁ = 1 := by
    rw [← mul_pow, neg_one_mul, _root_.neg_neg, one_pow]
  calc W₁.det = ((-1 : ℤ) ^ n₁ * (-1 : ℤ) ^ n₁) * W₁.det := by rw [hsq, one_mul]
    _ = (-1 : ℤ) ^ n₁ * ((-1 : ℤ) ^ n₁ * W₁.det) := by ring
    _ = (-1 : ℤ) ^ n₁ * ((-1 : ℤ) ^ n₁ * W₂.det) := by rw [hcoeff]
    _ = ((-1 : ℤ) ^ n₁ * (-1 : ℤ) ^ n₁) * W₂.det := by ring
    _ = W₂.det := by rw [hsq, one_mul]

/-- For every integral square matrix `X` with unimodular intersection form
`IsUnit (X.2 - X.2ᵀ).det`, its minimal `S`-equivalence size equals the natural degree of its
Conway polynomial. -/
theorem IntegralSquareMatrix.minSEquivSize_eq_natDegree_conwayPolynomial
    {X : IntegralSquareMatrix} (hI : IsUnit (X.2 - X.2ᵀ).det) :
    X.minSEquivSize = X.2.conwayPolynomial.natDegree := by
  obtain ⟨W, hXW⟩ := X.exists_sEquivalent_minSEquivSize
  have hns : IsNonsingularSeifertMatrix W :=
    X.isNonsingularSeifertMatrix_of_sEquivalent_minSEquivSize hI hXW
  have hd := Matrix.natDegree_conwayPolynomial_of_det_ne_zero hns
  rw [Fintype.card_fin] at hd
  rw [← hd, hXW.conwayPolynomial_eq]

/-- For every integral square matrix `X` with unimodular intersection form
`IsUnit (X.2 - X.2ᵀ).det`, twice its algebraic genus equals the natural degree of its Conway
polynomial (`2 * X.algebraicGenus = X.2.conwayPolynomial.natDegree`). -/
theorem IntegralSquareMatrix.two_mul_algebraicGenus_eq_natDegree_conwayPolynomial
    {X : IntegralSquareMatrix} (hI : IsUnit (X.2 - X.2ᵀ).det) :
    2 * X.algebraicGenus = X.2.conwayPolynomial.natDegree := by
  obtain ⟨W, hXW⟩ := X.exists_sEquivalent_minSEquivSize
  have hIW : IsUnit (W - Wᵀ).det := (hXW.isUnit_det_sub_transpose_iff).mp hI
  obtain ⟨k, hk⟩ : Even X.minSEquivSize := by
    simpa using ((isKnotSeifertMatrix_int_iff_isUnit W).mpr hIW).even_card
  rw [algebraicGenus_def, ← X.minSEquivSize_eq_natDegree_conwayPolynomial hI]
  omega

end TrotterInvariance

section MonodromyCharpoly

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Polynomial factorization of the characteristic polynomial of `seifertMonodromy V` for a
unimodular matrix `V`: `charpoly(V⁻¹ * Vᵀ) = (det V)⁻¹ * det(X • V - Vᵀ)` in `R[X]`. -/
theorem IsUnimodularSeifertMatrix.charpoly_seifertMonodromy {V : Matrix ι ι R}
    (hV : IsUnimodularSeifertMatrix V) :
    (seifertMonodromy V).charpoly =
      Polynomial.C (↑(isUnimodularSeifertMatrix_iff.mp hV).unit⁻¹ : R) *
        ((Polynomial.X : R[X]) • V.map Polynomial.C - (V.map Polynomial.C)ᵀ).det := by
  let hu : IsUnit V.det := isUnimodularSeifertMatrix_iff.mp hV
  have hmul : V.map Polynomial.C * charmatrix (seifertMonodromy V) =
      (Polynomial.X : R[X]) • V.map Polynomial.C - (V.map Polynomial.C)ᵀ := by
    rw [charmatrix, Matrix.mul_sub, RingHom.mapMatrix_apply, ← Matrix.map_mul,
      hV.mul_seifertMonodromy, Matrix.transpose_map,
      ← Matrix.scalar_comm Polynomial.X Polynomial.commute_X, Matrix.scalar_apply,
      ← Matrix.smul_eq_diagonal_mul]
  have hdet_poly : Polynomial.C V.det * (seifertMonodromy V).charpoly =
      ((Polynomial.X : R[X]) • V.map Polynomial.C - (V.map Polynomial.C)ᵀ).det := by
    have hmap_det : (V.map (Polynomial.C : R →+* R[X])).det = Polynomial.C V.det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [charpoly, ← hmap_det, ← Matrix.det_mul, hmul]
  have hunit : (↑hu.unit⁻¹ : R) * V.det = 1 := by simp
  rw [← one_mul (seifertMonodromy V).charpoly, ← map_one Polynomial.C, ← hunit, map_mul,
    mul_assoc, hdet_poly]

/-- Under `Polynomial.toLaurent`, the characteristic polynomial of `seifertMonodromy V` equals
`(det V)⁻¹ * det(alexanderMatrix V)` in `R[T;T⁻¹]`. -/
theorem IsUnimodularSeifertMatrix.toLaurent_charpoly_seifertMonodromy {V : Matrix ι ι R}
    (hV : IsUnimodularSeifertMatrix V) :
    Polynomial.toLaurent (seifertMonodromy V).charpoly =
      LaurentPolynomial.C (↑(isUnimodularSeifertMatrix_iff.mp hV).unit⁻¹ : R) *
        (alexanderMatrix V).det := by
  rw [hV.charpoly_seifertMonodromy, map_mul, Polynomial.toLaurent_C]
  congr 1
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp [alexanderMatrix_apply]

/-- Expressing `Polynomial.toLaurent (seifertMonodromy V).charpoly` in terms of the normalized
Alexander polynomial `alexander V` for any unimodular matrix `V` (matching the even-size formula
when `Even (Fintype.card ι)`, and holding unconditionally for every finite index type `ι`). -/
theorem IsUnimodularSeifertMatrix.toLaurent_charpoly_seifertMonodromy_eq_mul_alexander
    {V : Matrix ι ι R} (hV : IsUnimodularSeifertMatrix V) :
    Polynomial.toLaurent (seifertMonodromy V).charpoly =
      LaurentPolynomial.C (↑(isUnimodularSeifertMatrix_iff.mp hV).unit⁻¹ : R) *
        LaurentPolynomial.T ((Fintype.card ι / 2 : ℕ) : ℤ) * alexander V := by
  have hT : (LaurentPolynomial.T ((Fintype.card ι / 2 : ℕ) : ℤ) : R[T;T⁻¹]) *
      LaurentPolynomial.T (-((Fintype.card ι / 2 : ℕ) : ℤ)) = 1 := by
    rw [← T_add, add_neg_cancel, T_zero]
  rw [hV.toLaurent_charpoly_seifertMonodromy, alexander_def, mul_assoc (C _), ← mul_assoc (T _),
    hT, one_mul]

/-- Laurent reciprocity law for the monodromy characteristic polynomial of a unimodular matrix `V`:
`invert (toLaurent (charpoly M_V)) = (-1)^|ι| * T (-|ι|) * toLaurent (charpoly M_V)`. -/
theorem IsUnimodularSeifertMatrix.invert_toLaurent_charpoly_seifertMonodromy {V : Matrix ι ι R}
    (hV : IsUnimodularSeifertMatrix V) :
    LaurentPolynomial.invert (Polynomial.toLaurent (seifertMonodromy V).charpoly) =
      (-1 : R[T;T⁻¹]) ^ Fintype.card ι * LaurentPolynomial.T (-(Fintype.card ι : ℤ)) *
        Polynomial.toLaurent (seifertMonodromy V).charpoly := by
  rw [hV.toLaurent_charpoly_seifertMonodromy, map_mul, invert_C, invert_det_alexanderMatrix]
  ring

/-- Even-size specialization of `invert_toLaurent_charpoly_seifertMonodromy`: when `Even |ι|`,
`T |ι| * invert (toLaurent (charpoly M_V)) = toLaurent (charpoly M_V)`. -/
theorem IsUnimodularSeifertMatrix.invert_toLaurent_charpoly_seifertMonodromy_of_even
    {V : Matrix ι ι R} (hV : IsUnimodularSeifertMatrix V) (heven : Even (Fintype.card ι)) :
    LaurentPolynomial.T (Fintype.card ι : ℤ) *
        LaurentPolynomial.invert (Polynomial.toLaurent (seifertMonodromy V).charpoly) =
      Polynomial.toLaurent (seifertMonodromy V).charpoly := by
  rw [hV.invert_toLaurent_charpoly_seifertMonodromy, heven.neg_one_pow, one_mul, ← mul_assoc,
    ← T_add, add_neg_cancel, T_zero, one_mul]

/-- Palindromic coefficient symmetry of `(seifertMonodromy V).charpoly` for any unimodular matrix
`V` of even size `Fintype.card ι = 2 * g`: `coeff r = coeff (2 * g - r)` for `r ≤ 2 * g`. -/
theorem IsUnimodularSeifertMatrix.coeff_charpoly_seifertMonodromy_sub {V : Matrix ι ι R}
    (hV : IsUnimodularSeifertMatrix V) {g r : ℕ} (hcard : Fintype.card ι = 2 * g)
    (hr : r ≤ 2 * g) :
    (seifertMonodromy V).charpoly.coeff r =
      (seifertMonodromy V).charpoly.coeff (2 * g - r) := by
  have htoL : ∀ (p : R[X]) (d : ℕ), (Polynomial.toLaurent p).coeff (d : ℤ) = p.coeff d :=
    fun p d ↦ by rw [← coeff_trunc, Polynomial.trunc_toLaurent]
  have hrec := congrArg (fun f : R[T;T⁻¹] ↦ f.coeff ((2 * g - r : ℕ) : ℤ))
    (hV.invert_toLaurent_charpoly_seifertMonodromy_of_even ⟨g, by omega⟩)
  have hsub : ((2 * g - r : ℕ) : ℤ) - (Fintype.card ι : ℤ) = -(r : ℤ) := by omega
  rw [T_mul, coeff_mul_T, hsub, LaurentPolynomial.invert_apply, _root_.neg_neg, htoL, htoL] at hrec
  exact hrec

/-- **Trotter's rational monodromy invariance**: any two `S`-equivalent nonsingular integral square
matrices have identical rational monodromy characteristic polynomials in `ℚ[X]`. -/
theorem IntegralSquareMatrix.SEquivalent.charpoly_rationalSeifertMonodromy_eq {n₁ n₂ : ℕ}
    {W₁ : Matrix (Fin n₁) (Fin n₁) ℤ} {W₂ : Matrix (Fin n₂) (Fin n₂) ℤ}
    (h : IntegralSquareMatrix.SEquivalent ⟨n₁, W₁⟩ ⟨n₂, W₂⟩)
    (h₁ : IsNonsingularSeifertMatrix W₁) (h₂ : IsNonsingularSeifertMatrix W₂) :
    (rationalSeifertMonodromy W₁).charpoly = (rationalSeifertMonodromy W₂).charpoly := by
  apply Polynomial.toLaurent_injective
  have hn : n₁ = n₂ := h.size_eq_of_isNonsingularSeifertMatrix h₁ h₂
  have hdet : W₁.det = W₂.det := h.det_eq_of_isNonsingularSeifertMatrix h₁ h₂
  have hu₁ := h₁.isUnimodularSeifertMatrix_map_rat
  have hu₂ := h₂.isUnimodularSeifertMatrix_map_rat
  let u₁ : IsUnit (W₁.map (Int.castRingHom ℚ)).det := isUnimodularSeifertMatrix_iff.mp hu₁
  let u₂ : IsUnit (W₂.map (Int.castRingHom ℚ)).det := isUnimodularSeifertMatrix_iff.mp hu₂
  have hinv_eq : (↑u₁.unit⁻¹ : ℚ) = (↑u₂.unit⁻¹ : ℚ) := by
    have hu_eq : u₁.unit = u₂.unit := Units.ext (by
      rw [IsUnit.unit_spec, IsUnit.unit_spec, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
        ← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom, hdet])
    rw [hu_eq]
  have halex_Q : alexander (W₁.map (Int.castRingHom ℚ)) =
      alexander (W₂.map (Int.castRingHom ℚ)) := by
    rw [← map_alexander, ← map_alexander, h.alexander_eq]
  have hT_eq : (LaurentPolynomial.T ((Fintype.card (Fin n₁) / 2 : ℕ) : ℤ) : ℚ[T;T⁻¹]) =
      LaurentPolynomial.T ((Fintype.card (Fin n₂) / 2 : ℕ) : ℤ) := by
    rw [Fintype.card_fin, Fintype.card_fin, hn]
  rw [rationalSeifertMonodromy_def, rationalSeifertMonodromy_def,
    hu₁.toLaurent_charpoly_seifertMonodromy_eq_mul_alexander,
    hu₂.toLaurent_charpoly_seifertMonodromy_eq_mul_alexander,
    hT_eq, halex_Q]
  change LaurentPolynomial.C (↑u₁.unit⁻¹ : ℚ) * _ * _ =
    LaurentPolynomial.C (↑u₂.unit⁻¹ : ℚ) * _ * _
  rw [hinv_eq]

end MonodromyCharpoly

section AlgebraicFiberedness

/-- **Algebraic fiberedness / unimodular `S`-equivalence criterion**: an integral square matrix `X`
with unimodular intersection form `IsUnit (X.2 - X.2ᵀ).det` is `S`-equivalent to a unimodular
integral square matrix if and only if the leading coefficient of `X.2.conwayPolynomial` is a unit
in `ℤ`. -/
theorem exists_sEquivalent_isUnimodularSeifertMatrix_iff {X : IntegralSquareMatrix}
    (hI : IsUnit (X.2 - X.2ᵀ).det) :
    (∃ (m : ℕ) (W : Matrix (Fin m) (Fin m) ℤ),
      X.SEquivalent ⟨m, W⟩ ∧ IsUnimodularSeifertMatrix W) ↔
      IsUnit X.2.conwayPolynomial.leadingCoeff := by
  constructor
  · rintro ⟨m, W, hXW, hW⟩
    rw [hXW.conwayPolynomial_eq]
    exact Matrix.isUnit_leadingCoeff_conwayPolynomial_of_isUnit_det hW
  · intro hlc
    obtain ⟨W, hXW⟩ := X.exists_sEquivalent_minSEquivSize
    have hns : IsNonsingularSeifertMatrix W :=
      X.isNonsingularSeifertMatrix_of_sEquivalent_minSEquivSize hI hXW
    refine ⟨X.minSEquivSize, W, hXW, ?_⟩
    rw [hXW.conwayPolynomial_eq, Matrix.leadingCoeff_conwayPolynomial_of_det_ne_zero hns,
      Fintype.card_fin] at hlc
    exact isUnit_of_mul_isUnit_right hlc

/-- Non-fibered knot witness: `⟨2, stevedoreSeifertMatrix⟩` is not `S`-equivalent to any unimodular
integral square matrix. -/
theorem not_exists_sEquivalent_stevedoreSeifertMatrix_isUnimodularSeifertMatrix :
    ¬ ∃ (m : ℕ) (W : Matrix (Fin m) (Fin m) ℤ),
      IntegralSquareMatrix.SEquivalent ⟨2, stevedoreSeifertMatrix⟩ ⟨m, W⟩ ∧
        IsUnimodularSeifertMatrix W := by
  rintro ⟨m, W, hSW, hW⟩
  have hdet := hSW.det_eq_of_isNonsingularSeifertMatrix
    isNonsingularSeifertMatrix_stevedoreSeifertMatrix hW.isNonsingularSeifertMatrix
  exact not_isUnimodularSeifertMatrix_stevedoreSeifertMatrix
    (isUnimodularSeifertMatrix_iff.mpr (hdet ▸ hW))

/-- Positive fibered witness: `⟨2, trefoilSeifertMatrix⟩` is `S`-equivalent to a unimodular
integral square matrix (namely itself). -/
theorem exists_sEquivalent_trefoilSeifertMatrix_isUnimodularSeifertMatrix :
    ∃ (m : ℕ) (W : Matrix (Fin m) (Fin m) ℤ),
      IntegralSquareMatrix.SEquivalent ⟨2, trefoilSeifertMatrix⟩ ⟨m, W⟩ ∧
        IsUnimodularSeifertMatrix W :=
  ⟨2, trefoilSeifertMatrix, IntegralSquareMatrix.SEquivalent.refl _,
    isUnimodularSeifertMatrix_trefoilSeifertMatrix⟩

/-- Positive fibered witness: `⟨2, figureEightSeifertMatrix⟩` is `S`-equivalent to a unimodular
integral square matrix (namely itself). -/
theorem exists_sEquivalent_figureEightSeifertMatrix_isUnimodularSeifertMatrix :
    ∃ (m : ℕ) (W : Matrix (Fin m) (Fin m) ℤ),
      IntegralSquareMatrix.SEquivalent ⟨2, figureEightSeifertMatrix⟩ ⟨m, W⟩ ∧
        IsUnimodularSeifertMatrix W :=
  ⟨2, figureEightSeifertMatrix, IntegralSquareMatrix.SEquivalent.refl _,
    isUnimodularSeifertMatrix_figureEightSeifertMatrix⟩

end AlgebraicFiberedness

end TauCeti.KnotTheory
