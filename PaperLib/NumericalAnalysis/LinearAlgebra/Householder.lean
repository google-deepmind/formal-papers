module

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Householder.Reflector

/-!
# Householder Reflections, Givens Rotations, and Unitary Hessenberg–QR Reduction

This module develops rank-one Householder reflection matrices, planar Givens rotation matrices,
cancellation-free coordinate elimination on Euclidean spaces, rectangular and thin QR
factorizations, and unitary upper-Hessenberg and Hermitian tridiagonal reductions inside
`namespace Matrix`.

## Main declarations

* `Matrix.IsUnitaryCols`, `Matrix.IsUpperTrapezoidal`, `Matrix.IsTridiagonal`: rectangular
  unitary-column predicate `Qᴴ * Q = 1`, rectangular upper-trapezoidal predicate on `Fin m × Fin n`,
  and tridiagonal predicate on `Fin n × Fin n`, with `[Nontrivial]` witnesses.
* `Matrix.householder`, `Matrix.householderPhase`, `Matrix.householderTarget`,
  `Matrix.householderElimVec`: Householder reflection `I - (2 / ‖v‖²) v vᴴ`, Hermitian involution
  and unitary group membership, scalar invariance, real determinant `-1`, action on `v` and `v⊥`,
  and cancellation-free coordinate compression onto `EuclideanSpace.single k 1`.
* `Matrix.givensMatrix`, `Matrix.givensCos`, `Matrix.givensSin`: planar Givens rotation matrix,
  unitary group membership, determinant `1`, and constructive annihilation parameters.
* `Matrix.exists_qr_factorization`, `Matrix.exists_thin_qr_factorization`, `Matrix.thin_qr_unique`,
  `Matrix.exists_unitary_conj_isUpperHessenberg`,
  `Matrix.exists_unitary_conj_isTridiagonal_of_isHermitian`: full rectangular QR, thin QR with
  positive-diagonal uniqueness at full rank, and unitary Hessenberg and tridiagonal reductions.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

/-! ### 1. Matrices with unitary columns (`Matrix.IsUnitaryCols`) -/

section IsUnitaryColsSemiring
variable {m n p 𝕜 : Type*} [Fintype m] [Semiring 𝕜] [StarRing 𝕜]

/-- A rectangular matrix `Q : Matrix m n 𝕜` has *unitary* (orthonormal) columns if `Qᴴ * Q = 1`. -/
def IsUnitaryCols [DecidableEq n] (Q : Matrix m n 𝕜) : Prop := Qᴴ * Q = 1

/-- Definitional unfolding of `Matrix.IsUnitaryCols`. -/
theorem isUnitaryCols_def [DecidableEq n] (Q : Matrix m n 𝕜) :
    Q.IsUnitaryCols ↔ Qᴴ * Q = 1 := by rfl

/-- Simplification characterization of `Matrix.IsUnitaryCols`. -/
@[simp, grind =] theorem isUnitaryCols_iff [DecidableEq n] {Q : Matrix m n 𝕜} :
    Q.IsUnitaryCols ↔ Qᴴ * Q = 1 := by rfl

/-- The identity matrix has unitary columns. -/
theorem isUnitaryCols_one [DecidableEq m] : (1 : Matrix m m 𝕜).IsUnitaryCols := by simp

/-- Unitary-column matrices are closed under matrix multiplication. -/
theorem IsUnitaryCols.mul [Fintype n] [DecidableEq n] [DecidableEq p]
    {Q₁ : Matrix m n 𝕜} {Q₂ : Matrix n p 𝕜}
    (h₁ : Q₁.IsUnitaryCols) (h₂ : Q₂.IsUnitaryCols) : (Q₁ * Q₂).IsUnitaryCols := by
  rw [isUnitaryCols_iff, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᴴ,
    isUnitaryCols_iff.mp h₁, Matrix.one_mul, isUnitaryCols_iff.mp h₂]

/-- If `Q` has unitary columns, left-multiplying column vectors by `Q` is injective. -/
theorem IsUnitaryCols.mulVec_injective [Fintype n] [DecidableEq n]
    {Q : Matrix m n 𝕜} (hQ : Q.IsUnitaryCols) : Function.Injective Q.mulVec := fun x y hxy ↦ by
  have hmul : (Qᴴ * Q) *ᵥ x = (Qᴴ * Q) *ᵥ y := by rw [← mulVec_mulVec, ← mulVec_mulVec, hxy]
  simpa only [isUnitaryCols_iff.mp hQ, one_mulVec] using hmul

/-- Unitary columns preserve Hermitian Gram matrices: `(Q * M)ᴴ * (Q * M) = Mᴴ * M`. -/
theorem IsUnitaryCols.conjTranspose_mul_self_mul [Fintype n] [DecidableEq n]
    {Q : Matrix m n 𝕜} (hQ : Q.IsUnitaryCols) (M : Matrix n p 𝕜) : (Q * M)ᴴ * (Q * M) = Mᴴ * M := by
  calc (Q * M)ᴴ * (Q * M) = Mᴴ * (Qᴴ * Q) * M := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Mᴴ * M := by rw [isUnitaryCols_iff.mp hQ, Matrix.mul_one]

/-- Coefficient recovery for a unitary-column matrix: `A = Q * M → Qᴴ * A = M`. -/
theorem IsUnitaryCols.conjTranspose_mul_of_eq_mul [Fintype n] [DecidableEq n]
    {Q : Matrix m n 𝕜} (hQ : Q.IsUnitaryCols) {A : Matrix m p 𝕜} {M : Matrix n p 𝕜}
    (hA : A = Q * M) : Qᴴ * A = M := by
  rw [hA, ← Matrix.mul_assoc, isUnitaryCols_iff.mp hQ, Matrix.one_mul]

/-- Over a nontrivial star semiring and nonempty column type, `0` does not have unitary columns. -/
theorem not_isUnitaryCols_zero [Nonempty n] [DecidableEq n] [Nontrivial 𝕜] :
    ¬ (0 : Matrix m n 𝕜).IsUnitaryCols := by
  obtain ⟨j⟩ := ‹Nonempty n›; rw [isUnitaryCols_iff]
  intro h; have hj := congrFun (congrFun h j) j; simp at hj
end IsUnitaryColsSemiring

section IsUnitaryColsComm
variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- A square matrix in `unitaryGroup m 𝕜` has unitary columns. -/
theorem IsUnitaryCols.of_mem_unitaryGroup [DecidableEq m] [CommRing 𝕜] [StarRing 𝕜]
    {Q : Matrix m m 𝕜} (hQ : Q ∈ unitaryGroup m 𝕜) : Q.IsUnitaryCols := by
  rwa [isUnitaryCols_iff, ← star_eq_conjTranspose, ← mem_unitaryGroup_iff']

/-- Over a commutative star semiring, `Q.IsUnitaryCols` implies `Q.mulVecLin` is injective. -/
theorem IsUnitaryCols.mulVecLin_injective [CommSemiring 𝕜] [StarRing 𝕜]
    {Q : Matrix m n 𝕜} (hQ : Q.IsUnitaryCols) : Function.Injective Q.mulVecLin :=
  hQ.mulVec_injective

/-- Under `StrongRankCondition`, `Q.IsUnitaryCols` implies `Q.rank = Fintype.card n`. -/
theorem IsUnitaryCols.rank_eq_card [CommSemiring 𝕜] [StarRing 𝕜] [StrongRankCondition 𝕜]
    {Q : Matrix m n 𝕜} (hQ : Q.IsUnitaryCols) : Q.rank = Fintype.card n := by
  rw [← Q.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hQ.mulVecLin_injective,
    Module.finrank_fintype_fun_eq_card]

/-- Under `StrongRankCondition`, `Q.IsUnitaryCols` implies `Fintype.card n ≤ Fintype.card m`. -/
theorem IsUnitaryCols.card_le [CommSemiring 𝕜] [StarRing 𝕜] [StrongRankCondition 𝕜]
    {Q : Matrix m n 𝕜} (hQ : Q.IsUnitaryCols) : Fintype.card n ≤ Fintype.card m :=
  hQ.rank_eq_card ▸ Q.rank_le_card_height

/-- Positive witness for `Matrix.IsUnitaryCols` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_isUnitaryCols_fin_two : ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsUnitaryCols :=
  ⟨1, isUnitaryCols_one⟩

/-- Negative witness for `Matrix.IsUnitaryCols` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_not_isUnitaryCols_fin_two : ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, ¬ Q.IsUnitaryCols :=
  ⟨0, not_isUnitaryCols_zero⟩
end IsUnitaryColsComm

/-! ### 2. Rectangular upper-trapezoidal and square tridiagonal predicates -/

section TrapezoidalAndTridiagonal
variable {m n : ℕ} {R : Type*}

/-- A rectangular matrix `A : Matrix (Fin m) (Fin n) R` is *upper trapezoidal* if `A i j = 0`
whenever `(j : ℕ) < (i : ℕ)`. -/
def IsUpperTrapezoidal [Zero R] (A : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ ⦃i : Fin m⦄ ⦃j : Fin n⦄, (j : ℕ) < (i : ℕ) → A i j = 0

/-- Definitional unfolding of `Matrix.IsUpperTrapezoidal`. -/
theorem isUpperTrapezoidal_def [Zero R] (A : Matrix (Fin m) (Fin n) R) :
    A.IsUpperTrapezoidal ↔ ∀ ⦃i : Fin m⦄ ⦃j : Fin n⦄, (j : ℕ) < (i : ℕ) → A i j = 0 := by rfl

/-- Simplification characterization of `Matrix.IsUpperTrapezoidal`. -/
@[simp, grind =] theorem isUpperTrapezoidal_iff [Zero R] {A : Matrix (Fin m) (Fin n) R} :
    A.IsUpperTrapezoidal ↔ ∀ i : Fin m, ∀ j : Fin n, (j : ℕ) < (i : ℕ) → A i j = 0 := by rfl

/-- For square `Fin n × Fin n` matrices, `Matrix.IsUpperTrapezoidal` coincides with
`Matrix.IsUpperTriangular`. -/
theorem isUpperTrapezoidal_iff_isUpperTriangular [Zero R] {A : Matrix (Fin n) (Fin n) R} :
    A.IsUpperTrapezoidal ↔ A.IsUpperTriangular := by rfl

/-- The zero matrix is upper trapezoidal. -/
theorem isUpperTrapezoidal_zero [Zero R] :
    (0 : Matrix (Fin m) (Fin n) R).IsUpperTrapezoidal := fun _ _ _ ↦ rfl

/-- The identity matrix is upper trapezoidal. -/
theorem isUpperTrapezoidal_one [Zero R] [One R] :
    (1 : Matrix (Fin n) (Fin n) R).IsUpperTrapezoidal :=
  isUpperTrapezoidal_iff_isUpperTriangular.mpr blockTriangular_one

/-- Positive witness for `Matrix.IsUpperTrapezoidal` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_isUpperTrapezoidal_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsUpperTrapezoidal ∧ A ≠ 0 :=
  ⟨1, isUpperTrapezoidal_one, one_ne_zero⟩

/-- Negative witness for `Matrix.IsUpperTrapezoidal` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_not_isUpperTrapezoidal_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, ¬ A.IsUpperTrapezoidal :=
  ⟨single 1 0 1, fun h ↦ by have h10 := @h 1 0 (by decide); simp at h10⟩

/-- Characterization of `Matrix.IsTridiagonal` via integer index distance `|i - j| > 1`. -/
theorem isTridiagonal_iff_natAbs [Zero R] {A : Matrix (Fin n) (Fin n) R} :
    A.IsTridiagonal ↔ ∀ i j : Fin n, 1 < ((i : ℤ) - (j : ℤ)).natAbs → A i j = 0 := by
  rw [isTridiagonal_iff]
  exact ⟨fun h i j hij ↦ h i j (by omega), fun h i j hij ↦ h i j (by omega)⟩

/-- Positive witness for `Matrix.IsTridiagonal` on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem exists_isTridiagonal_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsTridiagonal ∧ A ≠ 0 :=
  ⟨1, isTridiagonal_one, one_ne_zero⟩

/-- Negative witness for `Matrix.IsTridiagonal` on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem exists_not_isTridiagonal_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, ¬ A.IsTridiagonal :=
  ⟨single 2 0 1, fun h ↦ by
    have h20 := isTridiagonal_iff.mp h 2 0 (Or.inr (by decide)); simp at h20⟩
end TrapezoidalAndTridiagonal

/-! ### 3. Householder reflection matrices and cancellation-free coordinate elimination -/

section Householder
variable {𝕜 I : Type*} [RCLike 𝕜]

/-- The *Householder reflection matrix* `H(v) ∈ M_{I × I}(𝕜)` associated to a Euclidean vector
`v : EuclideanSpace 𝕜 I`, equal to `1` when `v = 0` and `1 - (2 / ‖v‖²) v vᴴ` when `v ≠ 0`. -/
noncomputable def householder [Fintype I] [DecidableEq I]
    (v : EuclideanSpace 𝕜 I) : Matrix I I 𝕜 :=
  if v = 0 then 1 else 1 - (2 / ‖v‖ ^ 2 : ℝ) • vecMulVec v.ofLp (star v.ofLp)

/-- Definitional formula for `Matrix.householder`. -/
theorem householder_def [Fintype I] [DecidableEq I] (v : EuclideanSpace 𝕜 I) :
    householder v =
      if v = 0 then 1 else 1 - (2 / ‖v‖ ^ 2 : ℝ) • vecMulVec v.ofLp (star v.ofLp) := by rfl

/-- The Householder matrix of the zero vector is the identity matrix. -/
@[simp, grind =] theorem householder_zero [Fintype I] [DecidableEq I] :
    householder (0 : EuclideanSpace 𝕜 I) = 1 := by simp [householder]

/-- Rank-one reflection formula for `Matrix.householder v` when `v ≠ 0`. -/
theorem householder_of_ne_zero [Fintype I] [DecidableEq I] {v : EuclideanSpace 𝕜 I} (hv : v ≠ 0) :
    householder v = 1 - (2 / ‖v‖ ^ 2 : ℝ) • vecMulVec v.ofLp (star v.ofLp) := by
  simp [householder, hv]

/-- Entrywise formula for `Matrix.householder v`. -/
@[simp, grind =] theorem householder_apply [Fintype I] [DecidableEq I]
    (v : EuclideanSpace 𝕜 I) (i j : I) :
    householder v i j =
      if v = 0 then (1 : Matrix I I 𝕜) i j
      else (1 : Matrix I I 𝕜) i j - (2 / ‖v‖ ^ 2 : ℝ) • (v.ofLp i * star (v.ofLp j)) := by
  by_cases hv : v = 0 <;> simp [householder, hv, vecMulVec_apply]

private lemma star_ofLp_dotProduct_self [Fintype I] (v : EuclideanSpace 𝕜 I) :
    star v.ofLp ⬝ᵥ v.ofLp = algebraMap ℝ 𝕜 (‖v‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, RCLike.algebraMap_eq_ofReal]; simp [dotProduct, RCLike.conj_mul]

private lemma star_ofLp_dotProduct_eq_inner [Fintype I] (v w : EuclideanSpace 𝕜 I) :
    star v.ofLp ⬝ᵥ w.ofLp = @inner 𝕜 _ _ v w := by
  rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]

private lemma householder_mulVec_of_ne_zero [Fintype I] [DecidableEq I]
    {v : EuclideanSpace 𝕜 I} (hv : v ≠ 0) (w : I → 𝕜) :
    householder v *ᵥ w = w - ((2 / ‖v‖ ^ 2 : ℝ) • (star v.ofLp ⬝ᵥ w)) • v.ofLp := by
  ext j
  simp only [householder, hv, ↓reduceIte, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec,
    Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
  rw [mul_comm (v.ofLp j), RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul, mul_assoc]

/-- Every Householder matrix `H(v)` is Hermitian (`H(v)ᴴ = H(v)`). -/
theorem isHermitian_householder [Fintype I] [DecidableEq I]
    (v : EuclideanSpace 𝕜 I) : (householder v).IsHermitian := by
  unfold householder; split_ifs with hv
  · exact isHermitian_one
  · rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial,
      conjTranspose_vecMulVec, star_star]

/-- The conjugate transpose of `Matrix.householder v` equals `Matrix.householder v`. -/
@[simp, grind =] theorem conjTranspose_householder [Fintype I] [DecidableEq I]
    (v : EuclideanSpace 𝕜 I) : (householder v)ᴴ = householder v :=
  (isHermitian_householder v).eq

/-- Every Householder matrix belongs to the unitary group `unitaryGroup I 𝕜`. -/
theorem householder_mem_unitaryGroup [Fintype I] [DecidableEq I]
    (v : EuclideanSpace 𝕜 I) : householder v ∈ unitaryGroup I 𝕜 := by
  unfold householder; split_ifs with hv
  · exact Submonoid.one_mem _
  · have hs : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    exact one_sub_smul_vecMulVec_mem_unitary (star_ofLp_dotProduct_self v) (by field_simp)

/-- Every Householder matrix is involutive: `H(v) * H(v) = 1`. -/
@[simp, grind =] theorem householder_mul_self [Fintype I] [DecidableEq I]
    (v : EuclideanSpace 𝕜 I) : householder v * householder v = 1 := by
  have h := mem_unitaryGroup_iff'.mp (householder_mem_unitaryGroup v)
  rwa [star_eq_conjTranspose, conjTranspose_householder] at h

/-- Every Householder matrix squares to the identity: `H(v) ^ 2 = 1`. -/
@[simp] theorem householder_sq [Fintype I] [DecidableEq I]
    (v : EuclideanSpace 𝕜 I) : householder v ^ 2 = 1 := by rw [sq, householder_mul_self]

/-- Nonzero scalar invariance of Householder matrices: `H(α • v) = H(v)` for `α ≠ 0`. -/
theorem householder_smul [Fintype I] [DecidableEq I]
    {α : 𝕜} (hα : α ≠ 0) (v : EuclideanSpace 𝕜 I) : householder (α • v) = householder v := by
  by_cases hv : v = 0
  · simp [hv]
  · have hαv : α • v ≠ 0 := smul_ne_zero hα hv
    have hα_norm : ‖α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hα)
    ext i j
    simp only [householder_apply, hαv, hv, ↓reduceIte, norm_smul, mul_pow, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, star_mul', RCLike.real_smul_eq_coe_mul]
    congr 1
    have hmul : α * v.ofLp i * (star α * star (v.ofLp j)) =
        ((‖α‖ ^ 2 : ℝ) : 𝕜) * (v.ofLp i * star (v.ofLp j)) := by
      calc α * v.ofLp i * (star α * star (v.ofLp j))
          = (α * star α) * (v.ofLp i * star (v.ofLp j)) := by ring
        _ = ((‖α‖ ^ 2 : ℝ) : 𝕜) * (v.ofLp i * star (v.ofLp j)) := by
          rw [RCLike.star_def, RCLike.mul_conj]; norm_cast
    rw [hmul, ← mul_assoc, ← RCLike.ofReal_mul]
    have hdiv : 2 / (‖α‖ ^ 2 * ‖v‖ ^ 2) * ‖α‖ ^ 2 = 2 / ‖v‖ ^ 2 := by field_simp
    rw [hdiv]

/-- At `v = 0`, the determinant of `H(0) = 1` is `1`. -/
theorem det_householder_zero [Fintype I] [DecidableEq I] :
    (householder (0 : EuclideanSpace 𝕜 I)).det = 1 := by simp

/-- Over `ℝ`, every nonzero vector `v` yields an improper reflection with `det H(v) = -1`. -/
theorem det_householder_of_ne_zero [Fintype I] [DecidableEq I]
    {v : EuclideanSpace ℝ I} (hv : v ≠ 0) : (householder v).det = -1 := by
  have hvec : (2 / ‖v‖ ^ 2 : ℝ) • vecMulVec v.ofLp (star v.ofLp) =
      vecMulVec ((2 / ‖v‖ ^ 2 : ℝ) • v.ofLp) v.ofLp := by rw [smul_vecMulVec, star_trivial]
  rw [householder_of_ne_zero hv, hvec, TauCeti.det_one_sub_vecMulVec, dotProduct_smul, smul_eq_mul]
  have hdot : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  rw [hdot, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]; norm_num

/-- A Householder reflection negates its defining vector: `H(v) v = -v` (including `v = 0`). -/
@[simp] theorem householder_toEuclideanLin_self [Fintype I] [DecidableEq I]
    (v : EuclideanSpace 𝕜 I) : (householder v).toEuclideanLin v = -v := by
  by_cases hv : v = 0
  · simp [hv]
  · ext j
    rw [toLpLin_apply, WithLp.ofLp_toLp, householder_mulVec_of_ne_zero hv,
      star_ofLp_dotProduct_self, RCLike.algebraMap_eq_ofReal]
    have hnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have htwo : (2 / ‖v‖ ^ 2 : ℝ) • ((‖v‖ ^ 2 : ℝ) : 𝕜) = (2 : 𝕜) := by
      rw [RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul, div_mul_cancel₀ _ hnorm]; norm_cast
    rw [htwo]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_neg, Pi.neg_apply]; ring

/-- A Householder reflection fixes every Euclidean vector orthogonal to `v`:
`⟪v, w⟫ = 0 → H(v) w = w`. -/
theorem householder_toEuclideanLin_of_inner_eq_zero [Fintype I] [DecidableEq I]
    {v w : EuclideanSpace 𝕜 I} (hvw : @inner 𝕜 _ _ v w = 0) :
    (householder v).toEuclideanLin w = w := by
  by_cases hv : v = 0
  · simp [hv]
  · ext j
    rw [toLpLin_apply, WithLp.ofLp_toLp, householder_mulVec_of_ne_zero hv,
      star_ofLp_dotProduct_eq_inner, hvw, smul_zero, zero_smul, sub_zero]

/-- Unit-modulus phase factor `ω(z) = 1` if `z = 0` and `z / ‖z‖` if `z ≠ 0`, used to avoid
subtractive cancellation in Householder coordinate elimination. -/
noncomputable def householderPhase (z : 𝕜) : 𝕜 := if z = 0 then 1 else z / (‖z‖ : 𝕜)

/-- Definitional formula for `Matrix.householderPhase`. -/
theorem householderPhase_def (z : 𝕜) :
    householderPhase z = if z = 0 then 1 else z / (‖z‖ : 𝕜) := by rfl

/-- The Householder phase factor at `0` equals `1`. -/
@[simp, grind =] theorem householderPhase_zero : householderPhase (0 : 𝕜) = 1 := by
  simp [householderPhase]

/-- The phase factor `householderPhase z` always has norm `1`. -/
@[simp, grind =] theorem norm_householderPhase (z : 𝕜) : ‖householderPhase z‖ = 1 := by
  unfold householderPhase; split_ifs with hz
  · simp
  · rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

/-- Polar identity `star z * householderPhase z = ‖z‖`. -/
@[grind =] theorem star_mul_householderPhase (z : 𝕜) :
    star z * householderPhase z = (‖z‖ : 𝕜) := by
  unfold householderPhase; split_ifs with hz
  · simp [hz]
  · have hnz : (‖z‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [mul_div_assoc', RCLike.star_def, RCLike.conj_mul, sq, mul_div_cancel_right₀ _ hnz]

/-- Conjugate polar identity `star (householderPhase z) * z = ‖z‖`. -/
theorem star_householderPhase_mul (z : 𝕜) : star (householderPhase z) * z = (‖z‖ : 𝕜) := by
  have h := congrArg star (star_mul_householderPhase z)
  rwa [star_mul, star_star, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.star_def] at h

/-- Cancellation-free target scalar `τ = -ω(x_k) ‖x‖` for compressing `x` onto axis `k`. -/
noncomputable def householderTarget [Fintype I] (k : I) (x : EuclideanSpace 𝕜 I) : 𝕜 :=
  -householderPhase (x.ofLp k) * (‖x‖ : 𝕜)

/-- Definitional formula for `Matrix.householderTarget`. -/
theorem householderTarget_def [Fintype I] (k : I) (x : EuclideanSpace 𝕜 I) :
    householderTarget k x = -householderPhase (x.ofLp k) * (‖x‖ : 𝕜) := by rfl

/-- The target scalar `τ = householderTarget k x` satisfies `‖τ‖ = ‖x‖`. -/
@[simp, grind =] theorem norm_householderTarget [Fintype I] (k : I) (x : EuclideanSpace 𝕜 I) :
    ‖householderTarget k x‖ = ‖x‖ := by simp [householderTarget, norm_mul]

/-- Cancellation-free Householder vector `v = x - τ e_k = x + ω(x_k) ‖x‖ e_k` for compressing `x`
onto the `k`-th standard basis vector. -/
noncomputable def householderElimVec [Fintype I] [DecidableEq I]
    (k : I) (x : EuclideanSpace 𝕜 I) : EuclideanSpace 𝕜 I :=
  x - householderTarget k x • EuclideanSpace.single k 1

/-- Definitional formula for `Matrix.householderElimVec`. -/
theorem householderElimVec_def [Fintype I] [DecidableEq I]
    (k : I) (x : EuclideanSpace 𝕜 I) :
    householderElimVec k x = x - householderTarget k x • EuclideanSpace.single k 1 := by rfl

/-- Exact norm-square identity `‖v‖² = 2 ‖x‖ (‖x‖ + ‖x_k‖)` for `householderElimVec k x`. -/
theorem norm_sq_householderElimVec [Fintype I] [DecidableEq I]
    (k : I) (x : EuclideanSpace 𝕜 I) :
    ‖householderElimVec k x‖ ^ 2 = 2 * ‖x‖ * (‖x‖ + ‖x.ofLp k‖) := by
  set τ := householderTarget k x
  have hinner : @inner 𝕜 _ _ x (τ • EuclideanSpace.single k 1) =
      -((‖x‖ * ‖x.ofLp k‖ : ℝ) : 𝕜) := by
    rw [inner_smul_right, PiLp.inner_apply, Finset.sum_eq_single k]
    · simp only [PiLp.single_apply, ↓reduceIte, RCLike.inner_apply, one_mul, ← RCLike.star_def]
      calc τ * star (x.ofLp k)
          = -(star (x.ofLp k) * householderPhase (x.ofLp k)) * (‖x‖ : 𝕜) := by
            simp only [τ, householderTarget]; ring
        _ = -(‖x.ofLp k‖ : 𝕜) * (‖x‖ : 𝕜) := by rw [star_mul_householderPhase]
        _ = -((‖x‖ * ‖x.ofLp k‖ : ℝ) : 𝕜) := by push_cast; ring
    · intro j _ hjk; simp [hjk]
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  rw [householderElimVec, @norm_sub_sq 𝕜, norm_smul, norm_householderTarget]
  have hsingle : ‖(EuclideanSpace.single k (1 : 𝕜))‖ = 1 := by simp
  rw [hsingle, mul_one, hinner, map_neg, RCLike.ofReal_re]; ring

/-- Subtractive-cancellation-free lower bound `2 ‖x‖² ≤ ‖householderElimVec k x‖²`. -/
theorem two_mul_norm_sq_le_norm_sq_householderElimVec [Fintype I] [DecidableEq I]
    (k : I) (x : EuclideanSpace 𝕜 I) : 2 * ‖x‖ ^ 2 ≤ ‖householderElimVec k x‖ ^ 2 := by
  rw [norm_sq_householderElimVec]; nlinarith [norm_nonneg x, norm_nonneg (x.ofLp k)]

/-- Cancellation-free coordinate elimination: `H(v) x = τ e_k`, annihilating every coordinate
`j ≠ k` while setting the `k`-th coordinate to `τ` of norm `‖x‖`. -/
@[simp] theorem householder_householderElimVec_toEuclideanLin [Fintype I] [DecidableEq I]
    (k : I) (x : EuclideanSpace 𝕜 I) :
    (householder (householderElimVec k x)).toEuclideanLin x =
      householderTarget k x • EuclideanSpace.single k 1 := by
  by_cases hx : x = 0
  · subst hx; simp [householderElimVec, householderTarget]
  · set v := householderElimVec k x
    set τ := householderTarget k x
    have hv0 : v ≠ 0 := fun hv_zero ↦ by
      have hsq : ‖v‖ ^ 2 = 0 := by simp [hv_zero]
      have hle := two_mul_norm_sq_le_norm_sq_householderElimVec k x
      have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      linarith
    have hvx : star v.ofLp ⬝ᵥ x.ofLp = ((‖x‖ * (‖x‖ + ‖x.ofLp k‖) : ℝ) : 𝕜) := by
      rw [star_ofLp_dotProduct_eq_inner, show v = x - τ • EuclideanSpace.single k 1 from rfl,
        inner_sub_left, inner_self_eq_norm_sq_to_K, inner_smul_left]
      have hsingle : @inner 𝕜 _ _ (EuclideanSpace.single k 1) x = x.ofLp k := by
        rw [PiLp.inner_apply, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · exact fun h ↦ absurd (Finset.mem_univ k) h
      have hτx : (starRingEnd 𝕜) τ * x.ofLp k = -((‖x‖ * ‖x.ofLp k‖ : ℝ) : 𝕜) := by
        calc (starRingEnd 𝕜) τ * x.ofLp k
            = -(star (householderPhase (x.ofLp k)) * x.ofLp k) * (‖x‖ : 𝕜) := by
              simp only [τ, householderTarget, map_mul, map_neg, RCLike.conj_ofReal,
                RCLike.star_def]; ring
          _ = -(‖x.ofLp k‖ : 𝕜) * (‖x‖ : 𝕜) := by rw [star_householderPhase_mul]
          _ = -((‖x‖ * ‖x.ofLp k‖ : ℝ) : 𝕜) := by push_cast; ring
      rw [hsingle, hτx]; push_cast; ring
    have hnorm : ‖v‖ ^ 2 = 2 * ‖x‖ * (‖x‖ + ‖x.ofLp k‖) := norm_sq_householderElimVec k x
    have hdenom : ‖x‖ * (‖x‖ + ‖x.ofLp k‖) ≠ 0 := fun h0 ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0) (by rw [hnorm]; linarith)
    have hcoeff : (2 / ‖v‖ ^ 2 : ℝ) • ((‖x‖ * (‖x‖ + ‖x.ofLp k‖) : ℝ) : 𝕜) = 1 := by
      rw [RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_mul, hnorm]
      simp [show 2 / (2 * ‖x‖ * (‖x‖ + ‖x.ofLp k‖)) * (‖x‖ * (‖x‖ + ‖x.ofLp k‖)) = 1 by field_simp]
    ext j
    rw [toLpLin_apply, WithLp.ofLp_toLp, householder_mulVec_of_ne_zero hv0, hvx, hcoeff, one_smul]
    simp [show v.ofLp j = x.ofLp j - (τ • EuclideanSpace.single k 1).ofLp j from rfl]

/-- Off-target coordinates vanish after Householder elimination: `(H(v) x)_j = 0` for `j ≠ k`. -/
theorem householder_householderElimVec_apply_of_ne [Fintype I] [DecidableEq I]
    {k j : I} (hjk : j ≠ k) (x : EuclideanSpace 𝕜 I) :
    ((householder (householderElimVec k x)).toEuclideanLin x).ofLp j = 0 := by
  rw [householder_householderElimVec_toEuclideanLin]; simp [hjk]

/-- Target coordinate norm equals `‖x‖`: `‖(H(v) x)_k‖ = ‖x‖`. -/
theorem norm_householder_householderElimVec_apply_self [Fintype I] [DecidableEq I]
    (k : I) (x : EuclideanSpace 𝕜 I) :
    ‖((householder (householderElimVec k x)).toEuclideanLin x).ofLp k‖ = ‖x‖ := by
  rw [householder_householderElimVec_toEuclideanLin]; simp [norm_householderTarget]
end Householder

/-! ### 4. Planar Givens rotation matrices and constructive annihilation parameters -/

section GivensDef
variable {𝕜 I : Type*} [Star 𝕜] [Zero 𝕜] [One 𝕜] [Neg 𝕜] [DecidableEq I]

/-- The *planar Givens matrix* `G(p, q, c, s) ∈ M_{I × I}(𝕜)`, agreeing with `1` outside the
`{p, q} × {p, q}` principal block where `G_{p p} = c`, `G_{p q} = s`, `G_{q p} = -star s`, and
`G_{q q} = star c` (when `p ≠ q`). -/
def givensMatrix (p q : I) (c s : 𝕜) : Matrix I I 𝕜 :=
  of fun i j ↦
    if i = p then if j = p then c else if j = q then s else 0
    else if i = q then if j = p then -star s else if j = q then star c else 0
    else if i = j then 1 else 0

/-- Definitional formula for `Matrix.givensMatrix`. -/
theorem givensMatrix_def (p q : I) (c s : 𝕜) :
    givensMatrix p q c s =
      of fun i j ↦
        if i = p then if j = p then c else if j = q then s else 0
        else if i = q then if j = p then -star s else if j = q then star c else 0
        else if i = j then 1 else 0 := by rfl

/-- The `(p, p)` entry of `Matrix.givensMatrix p q c s` equals `c`. -/
@[simp, grind =] theorem givensMatrix_apply_pp (p q : I) (c s : 𝕜) :
    givensMatrix p q c s p p = c := by simp [givensMatrix]

/-- For `p ≠ q`, the `(p, q)` entry of `Matrix.givensMatrix p q c s` equals `s`. -/
@[simp, grind =] theorem givensMatrix_apply_pq {p q : I} (hpq : p ≠ q) (c s : 𝕜) :
    givensMatrix p q c s p q = s := by simp [givensMatrix, hpq.symm]

/-- For `p ≠ q`, the `(q, p)` entry of `Matrix.givensMatrix p q c s` equals `-star s`. -/
@[simp, grind =] theorem givensMatrix_apply_qp {p q : I} (hpq : p ≠ q) (c s : 𝕜) :
    givensMatrix p q c s q p = -star s := by simp [givensMatrix, hpq.symm]

/-- For `p ≠ q`, the `(q, q)` entry of `Matrix.givensMatrix p q c s` equals `star c`. -/
@[simp, grind =] theorem givensMatrix_apply_qq {p q : I} (hpq : p ≠ q) (c s : 𝕜) :
    givensMatrix p q c s q q = star c := by simp [givensMatrix, hpq.symm]

/-- Outside rows `p` and `q`, `Matrix.givensMatrix p q c s` agrees with the identity matrix. -/
@[simp, grind =] theorem givensMatrix_apply_of_ne_row {p q i : I} (hip : i ≠ p) (hiq : i ≠ q)
    (c s : 𝕜) (j : I) : givensMatrix p q c s i j = if i = j then 1 else 0 := by
  simp [givensMatrix, hip, hiq]

/-- Outside columns `p` and `q`, `Matrix.givensMatrix p q c s` agrees with the identity matrix. -/
@[simp, grind =] theorem givensMatrix_apply_of_ne_col {p q j : I} (hjp : j ≠ p) (hjq : j ≠ q)
    (c s : 𝕜) (i : I) : givensMatrix p q c s i j = if i = j then 1 else 0 := by
  by_cases hip : i = p
  · subst hip; simp [givensMatrix, hjp, hjq, Ne.symm hjp]
  · by_cases hiq : i = q
    · subst hiq; simp [givensMatrix, hip, hjp, hjq, Ne.symm hjq]
    · simp [givensMatrix, hip, hiq]
end GivensDef

section GivensUnitary
variable {𝕜 I : Type*} [RCLike 𝕜]

private lemma givensMatrix_unitary_and_det [Fintype I] [DecidableEq I]
    {p q : I} (hpq : p ≠ q) {c s : 𝕜} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    givensMatrix p q c s ∈ unitaryGroup I 𝕜 ∧ (givensMatrix p q c s).det = 1 := by
  classical
  let e := (Equiv.sumCompl (fun i : I ↦ i = p ∨ i = q)).symm
  let e₂ : Fin 2 ≃ {i : I // i = p ∨ i = q} :=
    { toFun := fun k ↦ if k = 0 then ⟨p, Or.inl rfl⟩ else ⟨q, Or.inr rfl⟩
      invFun := fun x ↦ if x.val = p then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> simp [hpq.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hpq.symm] }
  let eFull := (Equiv.sumCongr e₂ (Equiv.refl _)).trans e.symm
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := of fun i j ↦
    if i = 0 then (if j = 0 then c else s) else (if j = 0 then -star s else star c)
  have hre : reindex eFull.symm eFull.symm (givensMatrix p q c s) = fromBlocks B 0 0 1 := by
    ext (i | i) (j | j)
    · fin_cases i <;> fin_cases j <;> simp [eFull, e, e₂, B, givensMatrix, hpq.symm]
    · fin_cases i <;> simp [eFull, e, e₂, givensMatrix,
        show j.val ≠ p from fun h ↦ j.property (Or.inl h), show j.val ≠ q from fun h ↦ j.property
            (Or.inr h)]
    · fin_cases j <;> simp [eFull, e, e₂, givensMatrix,
        show i.val ≠ p from fun h ↦ i.property (Or.inl h), show i.val ≠ q from fun h ↦ i.property
            (Or.inr h)]
    · rw [reindex_apply, Equiv.symm_symm, submatrix_apply, fromBlocks_apply₂₂, Matrix.one_apply]
      simp [eFull, e, givensMatrix, Subtype.ext_iff,
        show i.val ≠ p from fun h ↦ i.property (Or.inl h), show i.val ≠ q from fun h ↦ i.property
            (Or.inr h)]
  have hBB : Bᴴ * B = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, conjTranspose_apply, RCLike.star_def,
        map_neg, RCLike.conj_conj, neg_mul, mul_neg, neg_neg, one_apply_eq, one_apply_ne, ne_eq,
        zero_ne_one, one_ne_zero, not_false_eq_true, B, of_apply, ↓reduceIte]
    · rw [RCLike.conj_mul, RCLike.mul_conj]; exact_mod_cast hcs
    · ring
    · ring
    · rw [RCLike.conj_mul, RCLike.mul_conj, add_comm]; exact_mod_cast hcs
  refine ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    apply (reindexAlgEquiv 𝕜 𝕜 eFull.symm).injective
    rw [map_mul, map_one]
    change reindex eFull.symm eFull.symm (givensMatrix p q c s)ᴴ *
      reindex eFull.symm eFull.symm (givensMatrix p q c s) = 1
    rw [← conjTranspose_reindex, hre, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [hBB, fromBlocks_one]
  · rw [← det_reindex_self eFull.symm, hre, det_fromBlocks_zero₂₁, det_one, mul_one, det_fin_two]
    have hB : B 0 0 = c ∧ B 0 1 = s ∧ B 1 0 = -star s ∧ B 1 1 = star c := ⟨rfl, rfl, rfl, rfl⟩
    rw [hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, mul_neg, sub_neg_eq_add, RCLike.star_def,
      RCLike.mul_conj, RCLike.mul_conj]
    exact_mod_cast hcs

/-- When `p ≠ q` and `‖c‖² + ‖s‖² = 1`, the planar Givens matrix belongs to `unitaryGroup I 𝕜`. -/
theorem givensMatrix_mem_unitaryGroup [Fintype I] [DecidableEq I]
    {p q : I} (hpq : p ≠ q) {c s : 𝕜} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    givensMatrix p q c s ∈ unitaryGroup I 𝕜 :=
  (givensMatrix_unitary_and_det hpq hcs).1

/-- When `p ≠ q` and `‖c‖² + ‖s‖² = 1`, the planar Givens matrix has determinant `1`
(hence lies in the special unitary group). -/
theorem det_givensMatrix [Fintype I] [DecidableEq I]
    {p q : I} (hpq : p ≠ q) {c s : 𝕜} (hcs : ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1) :
    (givensMatrix p q c s).det = 1 :=
  (givensMatrix_unitary_and_det hpq hcs).2

/-- Constructive Givens cosine parameter `c(a, b)` for annihilating `b` against `a`, equal to `1`
when `a = b = 0` and `star a / √(‖a‖² + ‖b‖²)` otherwise. -/
noncomputable def givensCos (a b : 𝕜) : 𝕜 :=
  if a = 0 ∧ b = 0 then 1 else star a / (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : 𝕜)

/-- Definitional formula for `Matrix.givensCos`. -/
theorem givensCos_def (a b : 𝕜) :
    givensCos a b =
      if a = 0 ∧ b = 0 then 1 else star a / (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : 𝕜) := by rfl

/-- Constructive Givens sine parameter `s(a, b)` for annihilating `b` against `a`, equal to `0`
when `a = b = 0` and `star b / √(‖a‖² + ‖b‖²)` otherwise. -/
noncomputable def givensSin (a b : 𝕜) : 𝕜 :=
  if a = 0 ∧ b = 0 then 0 else star b / (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : 𝕜)

/-- Definitional formula for `Matrix.givensSin`. -/
theorem givensSin_def (a b : 𝕜) :
    givensSin a b =
      if a = 0 ∧ b = 0 then 0 else star b / (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : 𝕜) := by rfl

/-- At `(0, 0)`, the constructive Givens cosine parameter equals `1`. -/
@[simp, grind =] theorem givensCos_zero_zero : givensCos (0 : 𝕜) 0 = 1 := by simp [givensCos]

/-- At `(0, 0)`, the constructive Givens sine parameter equals `0`. -/
@[simp, grind =] theorem givensSin_zero_zero : givensSin (0 : 𝕜) 0 = 0 := by simp [givensSin]

private lemma givensCos_sin_props (a b : 𝕜) :
    (‖givensCos a b‖ ^ 2 + ‖givensSin a b‖ ^ 2 = 1) ∧
      (givensCos a b * a + givensSin a b * b = (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : 𝕜)) ∧
      (-star (givensSin a b) * a + star (givensCos a b) * b = 0) := by
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp
  · have hpos : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rcases not_and_or.mp hab with ha | hb
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr ha)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hb))
    have hrpos : 0 < Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := Real.sqrt_pos.mpr hpos
    have hrK : (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hrpos.ne'
    have hrsq : Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨?_, ?_, ?_⟩
    · simp only [givensCos, givensSin, hab, ↓reduceIte, norm_div, norm_star, RCLike.norm_ofReal]
      rw [abs_of_pos hrpos, div_pow, div_pow, ← add_div, hrsq, div_self hpos.ne']
    · simp only [givensCos, givensSin, hab, ↓reduceIte]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, RCLike.star_def,
        RCLike.conj_mul, RCLike.conj_mul]
      have hnum : (‖a‖ : 𝕜) ^ 2 + (‖b‖ : 𝕜) ^ 2 =
          (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : 𝕜) ^ 2 := by exact_mod_cast hrsq.symm
      rw [hnum, sq, mul_div_cancel_right₀ _ hrK]
    · simp only [givensCos, givensSin, hab, ↓reduceIte, star_div₀, star_star]
      have hconj : star (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : 𝕜) =
          (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : 𝕜) := by rw [RCLike.star_def, RCLike.conj_ofReal]
      rw [hconj]; ring

/-- Normalization identity `‖givensCos a b‖² + ‖givensSin a b‖² = 1`. -/
@[simp, grind =] theorem norm_sq_givensCos_add_norm_sq_givensSin (a b : 𝕜) :
    ‖givensCos a b‖ ^ 2 + ‖givensSin a b‖ ^ 2 = 1 := (givensCos_sin_props a b).1

/-- Givens compression identity `givensCos a b * a + givensSin a b * b = √(‖a‖² + ‖b‖²)`. -/
@[simp, grind =] theorem givensCos_mul_add_givensSin_mul (a b : 𝕜) :
    givensCos a b * a + givensSin a b * b = (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : 𝕜) :=
  (givensCos_sin_props a b).2.1

/-- Givens annihilation identity `-star (givensSin a b) * a + star (givensCos a b) * b = 0`. -/
@[grind =] theorem neg_star_givensSin_mul_add_star_givensCos_mul (a b : 𝕜) :
    -star (givensSin a b) * a + star (givensCos a b) * b = 0 := (givensCos_sin_props a b).2.2

/-- Existence of planar Givens parameters `(c, s)` satisfying `‖c‖² + ‖s‖² = 1`,
`c a + s b = √(‖a‖² + ‖b‖²)`, and `-star s * a + star c * b = 0`. -/
theorem exists_givens_annihilate (a b : 𝕜) :
    ∃ c s : 𝕜, ‖c‖ ^ 2 + ‖s‖ ^ 2 = 1 ∧
      c * a + s * b = (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : 𝕜) ∧ -star s * a + star c * b = 0 :=
  ⟨givensCos a b, givensSin a b, norm_sq_givensCos_add_norm_sq_givensSin a b,
    givensCos_mul_add_givensSin_mul a b, neg_star_givensSin_mul_add_star_givensCos_mul a b⟩
end GivensUnitary

/-! ### 5. Rectangular and thin QR factorizations and unitary Hessenberg–tridiagonal reduction -/

section QRAndHessenberg
variable {𝕜 : Type*} [RCLike 𝕜]

private def liftUnitary {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ U i' j') j) i

@[simp] private lemma liftUnitary_zero_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) :
    liftUnitary U 0 0 = 1 := rfl

@[simp] private lemma liftUnitary_zero_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) (j : Fin m) :
    liftUnitary U 0 j.succ = 0 := rfl

@[simp] private lemma liftUnitary_succ_zero {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) (i : Fin m) :
    liftUnitary U i.succ 0 = 0 := rfl

@[simp] private lemma liftUnitary_succ_succ {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) (i j : Fin m) :
    liftUnitary U i.succ j.succ = U i j := rfl

private lemma liftUnitary_conjTranspose {m : ℕ} (U : Matrix (Fin m) (Fin m) 𝕜) :
    (liftUnitary U)ᴴ = liftUnitary Uᴴ := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

private lemma liftUnitary_mul {m : ℕ} (U V : Matrix (Fin m) (Fin m) 𝕜) :
    liftUnitary U * liftUnitary V = liftUnitary (U * V) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [Matrix.mul_apply]

private lemma liftUnitary_one {m : ℕ} : liftUnitary (1 : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
  ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma liftUnitary_mem_unitaryGroup {m : ℕ} {U : Matrix (Fin m) (Fin m) 𝕜}
    (hU : U ∈ unitaryGroup (Fin m) 𝕜) : liftUnitary U ∈ unitaryGroup (Fin (m + 1)) 𝕜 := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, liftUnitary_conjTranspose,
    liftUnitary_mul, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU, liftUnitary_one]

private lemma exists_unitary_conjTranspose_mulVec_eq_norm {m : ℕ} (x : Fin (m + 1) → 𝕜) :
    ∃ U ∈ unitaryGroup (Fin (m + 1)) 𝕜,
      Uᴴ *ᵥ x = (‖WithLp.toLp 2 x‖ : 𝕜) • Pi.single 0 1 := by
  let xL : EuclideanSpace 𝕜 (Fin (m + 1)) := WithLp.toLp 2 x
  let H := householder (householderElimVec 0 xL)
  let ω := -householderPhase (x 0)
  have hω_norm : ‖ω‖ = 1 := by simp [ω]
  have hω_unit : (starRingEnd 𝕜) ω * ω = 1 := by
    rw [RCLike.conj_mul]; exact_mod_cast (show ‖ω‖ ^ 2 = 1 by rw [hω_norm, one_pow])
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := diagonal (Fin.cases ω (fun _ ↦ 1))
  have hD_mem : D ∈ unitaryGroup (Fin (m + 1)) 𝕜 := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal]
    convert diagonal_one (n := Fin (m + 1)) (α := 𝕜) with i
    cases i using Fin.cases <;> simp [hω_unit]
  refine ⟨H * D, Submonoid.mul_mem _ (householder_mem_unitaryGroup _) hD_mem, ?_⟩
  rw [conjTranspose_mul, conjTranspose_householder, ← mulVec_mulVec]
  have hHx : H *ᵥ x = (ω * (‖xL‖ : 𝕜)) • Pi.single 0 1 := by
    simpa [H, xL, ω, toLpLin_apply, householderTarget] using
      congrArg WithLp.ofLp (householder_householderElimVec_toEuclideanLin 0 xL)
  rw [hHx]; ext i; cases i using Fin.cases
  · simp only [D, diagonal_conjTranspose, mulVec_diagonal, Pi.star_apply, Fin.cases_zero,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, RCLike.star_def, ← mul_assoc,
      hω_unit, one_mul, xL]
  · simp [D, diagonal_conjTranspose, mulVec_diagonal]

/-- **Full rectangular QR factorization**: every matrix `A : Matrix (Fin m) (Fin n) 𝕜` over `ℝ` or
`ℂ` factors as `A = Q * R` with `Q ∈ unitaryGroup (Fin m) 𝕜` and `R` upper trapezoidal with
nonnegative real diagonal entries (`0 ≤ R i j` whenever `(i : ℕ) = (j : ℕ)`). -/
theorem exists_qr_factorization {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ Q ∈ unitaryGroup (Fin m) 𝕜, ∃ R : Matrix (Fin m) (Fin n) 𝕜,
      R.IsUpperTrapezoidal ∧
      (∀ i : Fin m, ∀ j : Fin n, (i : ℕ) = (j : ℕ) → 0 ≤ R i j) ∧ A = Q * R := by
  induction n generalizing m with
  | zero =>
    exact ⟨1, Submonoid.one_mem _, A, fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j, by simp⟩
  | succ n ih =>
    cases m with
    | zero =>
      exact ⟨1, Submonoid.one_mem _, A, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩
    | succ m =>
      obtain ⟨U₀, hU₀, hU₀_col⟩ := exists_unitary_conjTranspose_mulVec_eq_norm (fun i ↦ A i 0)
      let M := U₀ᴴ * A
      let B₁ : Matrix (Fin m) (Fin n) 𝕜 := of fun i j ↦ M i.succ j.succ
      obtain ⟨Q₁, hQ₁, R₁, hR₁_trap, hR₁_diag, hB₁⟩ := ih B₁
      let Q := U₀ * liftUnitary Q₁
      have hQ : Q ∈ unitaryGroup (Fin (m + 1)) 𝕜 :=
        Submonoid.mul_mem _ hU₀ (liftUnitary_mem_unitaryGroup hQ₁)
      let R := Qᴴ * A
      have hR_eq : R = (liftUnitary Q₁)ᴴ * M := by
        simp [R, Q, M, conjTranspose_mul, Matrix.mul_assoc]
      have hM_col0 : ∀ i : Fin (m + 1), M i 0 =
          ((‖WithLp.toLp 2 (fun k ↦ A k 0)‖ : 𝕜) • Pi.single (0 : Fin (m + 1)) (1 : 𝕜)) i :=
        fun i ↦ by simpa [M, mulVec, dotProduct, Matrix.mul_apply] using congrFun hU₀_col i
      have hR_00 : R 0 0 = (‖WithLp.toLp 2 (fun k ↦ A k 0)‖ : 𝕜) := by
        rw [hR_eq, liftUnitary_conjTranspose, Matrix.mul_apply, Fin.sum_univ_succ]; simp [hM_col0]
      have hR_succ_0 : ∀ i : Fin m, R i.succ 0 = 0 := fun i ↦ by
        rw [hR_eq, liftUnitary_conjTranspose, Matrix.mul_apply, Fin.sum_univ_succ]; simp [hM_col0]
      have hR_succ_succ : ∀ (i : Fin m) (j : Fin n), R i.succ j.succ = R₁ i j := fun i j ↦ by
        have hQ₁R₁ : Q₁ᴴ * B₁ = R₁ := by
          rw [hB₁, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
            mem_unitaryGroup_iff'.mp hQ₁, Matrix.one_mul]
        rw [← hQ₁R₁, hR_eq, liftUnitary_conjTranspose, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [B₁, Matrix.mul_apply]
      refine ⟨Q, hQ, R, fun i j hji ↦ ?_, fun i j hij ↦ ?_, ?_⟩
      · cases i using Fin.cases with
        | zero => simp at hji
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact hR_succ_0 i'
          | succ j' => rw [hR_succ_succ]; exact hR₁_trap (Nat.succ_lt_succ_iff.mp hji)
      · cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => rw [hR_00]; exact RCLike.ofReal_nonneg.mpr (norm_nonneg _)
          | succ _ => simp at hij
        | succ i' =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j' => rw [hR_succ_succ]; exact hR₁_diag i' j' (Nat.succ.inj hij)
      · dsimp [R]
        rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, mem_unitaryGroup_iff.mp hQ, Matrix.one_mul]

/-- **Thin QR factorization**: when `n ≤ m`, every matrix `A : Matrix (Fin m) (Fin n) 𝕜` factors as
`A = Q₁ * R₁` with `Q₁.IsUnitaryCols` (`Q₁ᴴ * Q₁ = 1`) and `R₁` upper triangular with nonnegative
real diagonal entries; moreover, if `A.rank = n`, every diagonal entry of `R₁` is strictly
positive. -/
theorem exists_thin_qr_factorization {m n : ℕ} (hmn : n ≤ m) (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (Q₁ : Matrix (Fin m) (Fin n) 𝕜) (R₁ : Matrix (Fin n) (Fin n) 𝕜),
      Q₁.IsUnitaryCols ∧ R₁.IsUpperTriangular ∧ (∀ j : Fin n, 0 ≤ R₁ j j) ∧
      A = Q₁ * R₁ ∧ (A.rank = n → ∀ j : Fin n, 0 < R₁ j j) := by
  obtain ⟨Q, hQ, R, hR_trap, hR_diag, hA⟩ := exists_qr_factorization A
  let Q₁ : Matrix (Fin m) (Fin n) 𝕜 := Q.submatrix id (Fin.castLE hmn)
  let R₁ : Matrix (Fin n) (Fin n) 𝕜 := R.submatrix (Fin.castLE hmn) id
  have hQ₁ : Q₁.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j
    have hQQ : (Qᴴ * Q) (Fin.castLE hmn i) (Fin.castLE hmn j) =
        (1 : Matrix (Fin m) (Fin m) 𝕜) (Fin.castLE hmn i) (Fin.castLE hmn j) := by
      rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hQ]
    simpa only [Q₁, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq,
      Matrix.one_apply, Fin.castLE_inj] using hQQ
  have hR₁_tri : R₁.IsUpperTriangular := fun _ _ hji ↦ hR_trap (by simpa using hji)
  have hR₁_nonneg : ∀ j : Fin n, 0 ≤ R₁ j j := fun j ↦ hR_diag (Fin.castLE hmn j) j rfl
  have hA_eq : A = Q₁ * R₁ := by
    rw [hA]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsub : Finset.univ.image (Fin.castLE hmn) ⊆ (Finset.univ : Finset (Fin m)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hmn hab]; rfl
    · intro k _ hk
      have hkn : n ≤ (k : ℕ) := by
        by_contra hlt
        exact hk (Finset.mem_image.mpr ⟨⟨k, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [hR_trap (lt_of_lt_of_le j.isLt hkn), mul_zero]
  refine ⟨Q₁, R₁, hQ₁, hR₁_tri, hR₁_nonneg, hA_eq, fun hrank j ↦ ?_⟩
  have hR₁_rank : R₁.rank = n := by
    have hle1 : A.rank ≤ R₁.rank := hA_eq ▸ rank_mul_le_right Q₁ R₁
    have hle2 : R₁.rank ≤ n := by simpa using R₁.rank_le_card_width
    omega
  have hcard : R₁.rank = Fintype.card (Fin n) := hR₁_rank.trans (Fintype.card_fin n).symm
  have hsurj : R₁.mulVec.Surjective := mulVec_surjective_iff_rank_eq_card.mpr hcard
  have hdet_ne : R₁.det ≠ 0 :=
    ((isUnit_iff_isUnit_det R₁).mp (mulVec_surjective_iff_isUnit.mp hsurj)).ne_zero
  rw [det_of_isUpperTriangular hR₁_tri] at hdet_ne
  exact lt_of_le_of_ne (hR₁_nonneg j)
    ((Finset.prod_ne_zero_iff.mp hdet_ne) j (Finset.mem_univ j)).symm

/-- **Uniqueness of positive-diagonal thin QR factorization**: any two factorizations
`A = Q₁ * R₁ = Q₂ * R₂` with unitary columns, upper-triangular right factors, and strictly positive
real diagonals satisfy `Q₁ = Q₂` and `R₁ = R₂`. -/
theorem thin_qr_unique {m n : ℕ} {A Q₁ Q₂ : Matrix (Fin m) (Fin n) 𝕜}
    {R₁ R₂ : Matrix (Fin n) (Fin n) 𝕜}
    (hQ₁ : Q₁.IsUnitaryCols) (hR₁ : R₁.IsUpperTriangular) (hR₁_pos : ∀ j, 0 < R₁ j j)
    (hA₁ : A = Q₁ * R₁)
    (hQ₂ : Q₂.IsUnitaryCols) (hR₂ : R₂.IsUpperTriangular) (hR₂_pos : ∀ j, 0 < R₂ j j)
    (hA₂ : A = Q₂ * R₂) : Q₁ = Q₂ ∧ R₁ = R₂ := by
  have hdet₁ : IsUnit R₁.det := by
    rw [det_of_isUpperTriangular hR₁, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR₁_pos j).ne'
  let _ : Invertible R₁ := invertibleOfIsUnitDet R₁ hdet₁
  have hR₁_inv_tri : R₁⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hR₁
  have hM_tri : (R₂ * R₁⁻¹).IsUpperTriangular := hR₂.mul hR₁_inv_tri
  have hgram : R₁ᴴ * R₁ = R₂ᴴ * R₂ :=
    (hA₁ ▸ hQ₁.conjTranspose_mul_self_mul R₁).symm.trans (hA₂ ▸ hQ₂.conjTranspose_mul_self_mul R₂)
  have hM_unitary : R₂ * R₁⁻¹ ∈ unitaryGroup (Fin n) 𝕜 := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have hinv_conj : (R₁⁻¹)ᴴ * R₁ᴴ = 1 := by
      rw [← conjTranspose_mul, mul_nonsing_inv R₁ hdet₁, conjTranspose_one]
    calc (R₂ * R₁⁻¹)ᴴ * (R₂ * R₁⁻¹) = (R₁⁻¹)ᴴ * (R₂ᴴ * R₂) * R₁⁻¹ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (R₁⁻¹)ᴴ * (R₁ᴴ * R₁) * R₁⁻¹ := by rw [← hgram]
      _ = ((R₁⁻¹)ᴴ * R₁ᴴ) * (R₁ * R₁⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_conj, mul_nonsing_inv R₁ hdet₁, one_mul]
  have hM_pos : ∀ j : Fin n, 0 < (R₂ * R₁⁻¹) j j := fun j ↦ by
    rw [mul_apply_diag_of_isUpperTriangular hR₂ hR₁_inv_tri]
    obtain ⟨r₁, hr₁, hr₁_eq⟩ := RCLike.pos_iff_exists_ofReal.mp (hR₁_pos j)
    obtain ⟨r₂, hr₂, hr₂_eq⟩ := RCLike.pos_iff_exists_ofReal.mp (hR₂_pos j)
    have hinv_diag : R₁⁻¹ j j * R₁ j j = 1 := inv_apply_diag_mul_of_isUpperTriangular hR₁ j
    have hinv_eq : R₁⁻¹ j j = ((r₁⁻¹ : ℝ) : 𝕜) := by
      apply mul_right_cancel₀ (hR₁_pos j).ne'
      rw [hinv_diag, ← hr₁_eq, ← RCLike.ofReal_mul, inv_mul_cancel₀ hr₁.ne', RCLike.ofReal_one]
    rw [← hr₂_eq, hinv_eq, ← RCLike.ofReal_mul]
    exact RCLike.ofReal_pos.mpr (mul_pos hr₂ (inv_pos.mpr hr₁))
  have hM_one : R₂ * R₁⁻¹ = 1 := hM_tri.eq_one_of_mem_unitaryGroup hM_unitary hM_pos
  have hR_eq : R₁ = R₂ := by
    calc R₁ = 1 * R₁ := (Matrix.one_mul R₁).symm
      _ = (R₂ * R₁⁻¹) * R₁ := by rw [← hM_one]
      _ = R₂ * (R₁⁻¹ * R₁) := by rw [Matrix.mul_assoc]
      _ = R₂ := by rw [nonsing_inv_mul R₁ hdet₁, Matrix.mul_one]
  refine ⟨?_, hR_eq⟩
  calc Q₁ = Q₁ * (R₁ * R₁⁻¹) := by rw [mul_nonsing_inv R₁ hdet₁, Matrix.mul_one]
    _ = A * R₁⁻¹ := by rw [← Matrix.mul_assoc, ← hA₁]
    _ = (Q₂ * R₁) * R₁⁻¹ := by rw [hA₂, ← hR_eq]
    _ = Q₂ := by rw [Matrix.mul_assoc, mul_nonsing_inv R₁ hdet₁, Matrix.mul_one]

private lemma exists_hessenberg_fixing_first (n : ℕ) (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ Q ∈ unitaryGroup (Fin n) 𝕜,
      (∀ h : 0 < n, Q *ᵥ Pi.single ⟨0, h⟩ 1 = Pi.single ⟨0, h⟩ 1) ∧
      (Qᴴ * A * Q).IsUpperHessenberg := by
  match n, A with
  | 0, A =>
    exact ⟨1, Submonoid.one_mem _, fun h ↦ absurd h (Nat.not_lt_zero 0), by
      rw [isUpperHessenberg_fin_iff]; intro i; exact Fin.elim0 i⟩
  | 1, A =>
    exact ⟨1, Submonoid.one_mem _, fun _ ↦ one_mulVec _, by
      rw [isUpperHessenberg_fin_iff]; intro i j hij; omega⟩
  | m + 2, A =>
    let uL : EuclideanSpace 𝕜 (Fin (m + 1)) := WithLp.toLp 2 (fun i ↦ A i.succ 0)
    let H₁ := householder (householderElimVec 0 uL)
    have hH₁_unit : H₁ ∈ unitaryGroup (Fin (m + 1)) 𝕜 := householder_mem_unitaryGroup _
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := of fun i j ↦ A i.succ j.succ
    obtain ⟨Q₁, hQ₁_unit, hQ₁_e0, hQ₁_hess⟩ :=
      exists_hessenberg_fixing_first (m + 1) (H₁ᴴ * B * H₁)
    let W := H₁ * Q₁
    have hW_unit : W ∈ unitaryGroup (Fin (m + 1)) 𝕜 := Submonoid.mul_mem _ hH₁_unit hQ₁_unit
    let Q := liftUnitary W
    refine ⟨Q, liftUnitary_mem_unitaryGroup hW_unit, ?_, ?_⟩
    · intro _; ext i; cases i using Fin.cases <;> simp [Q, mulVec, dotProduct, Fin.sum_univ_succ]
    · have he0 : Q₁ *ᵥ Pi.single (0 : Fin (m + 1)) 1 = Pi.single 0 1 := hQ₁_e0 (Nat.succ_pos m)
      have hQ₁_adj_e0 : Q₁ᴴ *ᵥ Pi.single (0 : Fin (m + 1)) 1 = Pi.single 0 1 := by
        calc Q₁ᴴ *ᵥ Pi.single 0 1 = Q₁ᴴ *ᵥ (Q₁ *ᵥ Pi.single 0 1) := by rw [he0]
          _ = (Q₁ᴴ * Q₁) *ᵥ Pi.single 0 1 := by rw [mulVec_mulVec]
          _ = Pi.single 0 1 := by
            rw [← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hQ₁_unit, one_mulVec]
      have hH₁_u : H₁ᴴ *ᵥ (fun k : Fin (m + 1) ↦ A k.succ 0) =
          householderTarget 0 uL • Pi.single 0 1 := by
        rw [conjTranspose_householder]
        simpa [H₁, uL, toLpLin_apply] using
          congrArg WithLp.ofLp (householder_householderElimVec_toEuclideanLin 0 uL)
      have hW_u : Wᴴ *ᵥ (fun k : Fin (m + 1) ↦ A k.succ 0) =
          householderTarget 0 uL • Pi.single 0 1 := by
        rw [conjTranspose_mul, ← mulVec_mulVec, hH₁_u, mulVec_smul, hQ₁_adj_e0]
      rw [isUpperHessenberg_fin_iff]; intro i j hji
      cases i using Fin.cases with
      | zero => simp at hji
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          have hi'_ne : i' ≠ 0 := Fin.ne_of_gt (by simp at hji; omega : 0 < (i' : ℕ))
          have hentry : (Qᴴ * A * Q) i'.succ 0 =
              (Wᴴ *ᵥ fun k : Fin (m + 1) ↦ A k.succ 0) i' := by
            simp only [Q, liftUnitary_conjTranspose, Matrix.mul_assoc]
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            simp only [liftUnitary_succ_zero, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp
          rw [hentry, hW_u]; simp [hi'_ne]
        | succ j' =>
          have hentry : (Qᴴ * A * Q) i'.succ j'.succ = (Q₁ᴴ * (H₁ᴴ * B * H₁) * Q₁) i' j' := by
            have hassoc : Q₁ᴴ * (H₁ᴴ * B * H₁) * Q₁ = Wᴴ * (B * W) := by
              simp [W, conjTranspose_mul, Matrix.mul_assoc]
            rw [hassoc]; simp only [Q, liftUnitary_conjTranspose, Matrix.mul_assoc]
            rw [Matrix.mul_apply, Fin.sum_univ_succ]
            simp only [liftUnitary_succ_zero, zero_mul, zero_add, liftUnitary_succ_succ]
            rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            congr 1; rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [B, Matrix.mul_apply]
          rw [hentry]
          exact (isUpperHessenberg_fin_iff.mp hQ₁_hess) i' j' (by simp at hji ⊢; omega)

/-- **Unitary upper-Hessenberg reduction**: every square matrix `A : Matrix (Fin n) (Fin n) 𝕜`
over `ℝ` or `ℂ` is unitarily similar to an upper-Hessenberg matrix `Qᴴ * A * Q`. -/
theorem exists_unitary_conj_isUpperHessenberg {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ Q ∈ unitaryGroup (Fin n) 𝕜, (Qᴴ * A * Q).IsUpperHessenberg := by
  obtain ⟨Q, hQ, -, hhess⟩ := exists_hessenberg_fixing_first n A
  exact ⟨Q, hQ, hhess⟩

/-- Every Hermitian upper-Hessenberg matrix on `Fin n` is tridiagonal. -/
theorem isTridiagonal_of_isHermitian_of_isUpperHessenberg {n : ℕ}
    {H : Matrix (Fin n) (Fin n) 𝕜} (hH : H.IsHermitian) (hhess : H.IsUpperHessenberg) :
    H.IsTridiagonal := by
  rw [isTridiagonal_iff]
  intro i j hij; rcases hij with hij | hji
  · rw [← hH.eq, conjTranspose_apply, (isUpperHessenberg_fin_iff.mp hhess) j i hij, star_zero]
  · exact (isUpperHessenberg_fin_iff.mp hhess) i j hji

/-- **Hermitian tridiagonal reduction**: every Hermitian matrix `A : Matrix (Fin n) (Fin n) 𝕜`
over `ℝ` or `ℂ` is unitarily similar to a Hermitian tridiagonal matrix `Qᴴ * A * Q`. -/
theorem exists_unitary_conj_isTridiagonal_of_isHermitian {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    ∃ Q ∈ unitaryGroup (Fin n) 𝕜,
      (Qᴴ * A * Q).IsHermitian ∧ (Qᴴ * A * Q).IsTridiagonal := by
  obtain ⟨Q, hQ, hhess⟩ := exists_unitary_conj_isUpperHessenberg A
  have hHerm : (Qᴴ * A * Q).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
      Matrix.mul_assoc]
  exact ⟨Q, hQ, hHerm, isTridiagonal_of_isHermitian_of_isUpperHessenberg hHerm hhess⟩
end QRAndHessenberg
end Matrix
