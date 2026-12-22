module

public import PaperLib.LinearAlgebra.Matrix.CoreEP.Basic
public import PaperLib.RingTheory.CoreInverse.PseudoCore
public import Mathlib.Algebra.Order.Star.Rat

/-!
# Composite Generalized Inverses and Core–EP / `k`-EP Matrices

This module develops composite generalized inverses built from `drazinInverse A`, `A.pinv`, and
`corePart A` over star-ordered fields:

1. **Subspace identities and Greville's power formula**: column and null spaces of `A.pinv`,
   `A * A.pinv`, and `A.pinv * A`, subspace inclusion criteria, Drazin–Penrose absorption, and
   `drazinInverse A = A ^ m * (A ^ (2 * m + 1)).pinv * A ^ m` for `drazinIndex A ≤ m`.
2. **EP, Core–EP, and `k`-EP predicates**: `PaperLib.Matrix.IsEP`, `PaperLib.Matrix.IsCoreEP`,
   and `PaperLib.Matrix.IsKEP`, range characterization of EP matrices, group invertibility, and
   `drazinInverse A = A.pinv`.
3. **Composite generalized inverses and unique characterizations**:
   `PaperLib.Matrix.coreEPInverse` (bridged to `StarRing.pseudoCoreInverse`),
   `PaperLib.Matrix.dmpInverse`, `PaperLib.Matrix.mpdInverse`, `PaperLib.Matrix.cmpInverse`, and
   `PaperLib.Matrix.cceInverse`, with equational and `PaperLib.Matrix.IsOuterInverseWith`
   characterizations.
4. **Equivalence of Core–EP, `k`-EP, and coincidence of composite inverses**: algebraic proof that
   `IsCoreEP A ↔ IsKEP A ↔ dmpInverse A = mpdInverse A ↔ cmpInverse A = drazinInverse A`, with
   concrete index-`2` separation on `Fin 3` over `ℚ`.

## Main declarations

* `PaperLib.Matrix.range_pinv`, `PaperLib.Matrix.ker_pinv`, `PaperLib.Matrix.range_mul_pinv`,
  `PaperLib.Matrix.ker_mul_pinv`, `PaperLib.Matrix.range_pinv_mul`,
  `PaperLib.Matrix.ker_pinv_mul`, `PaperLib.Matrix.range_le_iff_mul_pinv_mul`,
  `PaperLib.Matrix.ker_le_iff_mul_pinv_mul`,
  `PaperLib.Matrix.drazinInverse_eq_pow_mul_pinv_mul_pow`.
* `PaperLib.Matrix.IsEP`, `PaperLib.Matrix.isEP_iff_range_eq_range_conjTranspose`,
  `PaperLib.Matrix.IsEP.drazinInverse_eq_pinv`, `PaperLib.Matrix.IsCoreEP`,
  `PaperLib.Matrix.IsKEP`.
* `PaperLib.Matrix.coreEPInverse`, `PaperLib.Matrix.coreEPInverse_eq_pseudoCoreInverse`,
  `PaperLib.Matrix.eq_coreEPInverse_iff`, `PaperLib.Matrix.dmpInverse`,
  `PaperLib.Matrix.eq_dmpInverse_iff`, `PaperLib.Matrix.isOuterInverseWith_dmpInverse`,
  `PaperLib.Matrix.mpdInverse`, `PaperLib.Matrix.eq_mpdInverse_iff`,
  `PaperLib.Matrix.isOuterInverseWith_mpdInverse`, `PaperLib.Matrix.cmpInverse`,
  `PaperLib.Matrix.eq_cmpInverse_iff`, `PaperLib.Matrix.cceInverse`.
* `PaperLib.Matrix.isCoreEP_iff_isKEP`, `PaperLib.Matrix.isCoreEP_iff_dmpInverse_eq_mpdInverse`,
  `PaperLib.Matrix.isCoreEP_iff_cmpInverse_eq_drazinInverse`,
  `PaperLib.Matrix.isKEP_iff_cmpInverse_eq_dmpInverse_eq_mpdInverse_eq_drazinInverse`,
  `PaperLib.Matrix.isCoreEP_finThreeCoreEPBenchmark`,
  `PaperLib.Matrix.not_isEP_finThreeCoreEPBenchmark`.
## References

* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, doi:10.1007/b97366.
* S. L. Campbell and C. D. Meyer, *Generalized Inverses of Linear Transformations*, SIAM, 2009,
  doi:10.1137/1.9780898719048.
* K. Manjunatha Prasad and K. S. Mohana, *Core–EP inverse*, Linear Multilinear Algebra (2013),
  doi:10.1080/03081087.2013.791690.
* S. B. Malik and N. Thome, *On a new generalized inverse for matrices of an arbitrary index*,
  Appl. Math. Comput. (2013), doi:10.1016/j.amc.2013.10.060.
* M. Mehdipour and A. Salemi, *On a new generalized inverse of matrices*, Linear Multilinear
  Algebra (2017), doi:10.1080/03081087.2017.1336200.
* D. E. Ferreyra, F. E. Levis, and N. Thome, *Revisiting the core EP inverse and its extension to
  rectangular matrices*, Quaest. Math. (2017), doi:10.2989/16073606.2017.1377779.
* Ehsan Kheirandish, Abbas Salemi, Néstor Thome, *Properties of core-EP matrices and binary
  relationships*, arXiv:2407.02602 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Subspace identities for `pinv`, orthogonal projectors, and Greville's power formula -/

section PinvSubspaces

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- Over a star-ordered field `R`, the column space of `A.pinv` equals the column space of `Aᴴ`. -/
theorem range_pinv (A : Matrix m n R) :
    LinearMap.range A.pinv.mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  refine le_antisymm ?_ ?_
  · have h1 : A.pinv = Aᴴ * (A.pinvᴴ * A.pinv) := by
      calc A.pinv = (A.pinv * A)ᴴ * A.pinv := by
              conv_lhs => rw [← pinv_mul_self_mul_pinv A]
              rw [(isHermitian_pinv_mul A).eq]
        _ = Aᴴ * (A.pinvᴴ * A.pinv) := by rw [conjTranspose_mul, Matrix.mul_assoc]
    conv_lhs => rw [h1]
    rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range _ Aᴴ.mulVecLin
  · have h2 : Aᴴ = A.pinv * (A * Aᴴ) := by
      calc Aᴴ = (A.pinv * A)ᴴ * Aᴴ := by
              conv_lhs => rw [← mul_pinv_mul_self A, Matrix.mul_assoc]
              exact conjTranspose_mul A (A.pinv * A)
        _ = A.pinv * (A * Aᴴ) := by rw [(isHermitian_pinv_mul A).eq, Matrix.mul_assoc]
    conv_lhs => rw [h2]
    rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range _ A.pinv.mulVecLin

/-- Over a star-ordered field `R`, the null space of `A.pinv` equals the null space of `Aᴴ`. -/
theorem ker_pinv (A : Matrix m n R) :
    LinearMap.ker A.pinv.mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  refine le_antisymm ?_ ?_
  · conv_rhs => rw [← conjTranspose_mul_self_mul_pinv A]
    rw [mulVecLin_mul]; exact LinearMap.ker_le_ker_comp A.pinv.mulVecLin (Aᴴ * A).mulVecLin
  · have h2 : A.pinv = (A.pinv * A.pinvᴴ) * Aᴴ := by
      calc A.pinv = A.pinv * (A * A.pinv)ᴴ := by
              conv_lhs => rw [← pinv_mul_self_mul_pinv A, Matrix.mul_assoc]
              rw [(isHermitian_mul_pinv A).eq]
        _ = (A.pinv * A.pinvᴴ) * Aᴴ := by rw [conjTranspose_mul, Matrix.mul_assoc]
    conv_rhs => rw [h2]
    rw [mulVecLin_mul]; exact LinearMap.ker_le_ker_comp Aᴴ.mulVecLin (A.pinv * A.pinvᴴ).mulVecLin

/-- Over a star-ordered field `R`, the column space of `A * A.pinv` equals the column space of `A`.
-/
theorem range_mul_pinv (A : Matrix m n R) :
    LinearMap.range (A * A.pinv).mulVecLin = LinearMap.range A.mulVecLin := by
  refine le_antisymm (by rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _) ?_
  conv_lhs => rw [← mul_pinv_mul_self A]
  rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range A.mulVecLin (A * A.pinv).mulVecLin

/-- Over a star-ordered field `R`, the null space of `A * A.pinv` equals the null space of `Aᴴ`. -/
theorem ker_mul_pinv (A : Matrix m n R) :
    LinearMap.ker (A * A.pinv).mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  rw [← ker_pinv]
  refine le_antisymm ?_ (by rw [mulVecLin_mul]; exact LinearMap.ker_le_ker_comp _ _)
  conv_rhs => rw [← pinv_mul_self_mul_pinv A]
  rw [Matrix.mul_assoc, mulVecLin_mul A.pinv (A * A.pinv)]
  exact LinearMap.ker_le_ker_comp (A * A.pinv).mulVecLin A.pinv.mulVecLin

/-- Over a star-ordered field `R`, the column space of `A.pinv * A` equals the column space of
`Aᴴ`. -/
theorem range_pinv_mul (A : Matrix m n R) :
    LinearMap.range (A.pinv * A).mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  rw [← range_pinv]; simpa only [pinv_pinv] using range_mul_pinv A.pinv

/-- Over a star-ordered field `R`, the null space of `A.pinv * A` equals the null space of `A`. -/
theorem ker_pinv_mul (A : Matrix m n R) :
    LinearMap.ker (A.pinv * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  refine le_antisymm ?_ (by rw [mulVecLin_mul]; exact LinearMap.ker_le_ker_comp _ _)
  conv_rhs => rw [← mul_pinv_mul_self A]
  rw [Matrix.mul_assoc, mulVecLin_mul A (A.pinv * A)]
  exact LinearMap.ker_le_ker_comp (A.pinv * A).mulVecLin A.mulVecLin

private lemma sub_pinv_mul_mulVec_mem_ker (A : Matrix m n R) (y : n → R) :
    y - (A.pinv * A) *ᵥ y ∈ LinearMap.ker A.mulVecLin := by
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec y A (A.pinv * A),
    ← Matrix.mul_assoc, mul_pinv_mul_self, sub_self]

/-- Over a star-ordered field `R`, `LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin` holds
if and only if `A * A.pinv * B = B`. -/
theorem range_le_iff_mul_pinv_mul {k : Type*} [Fintype k] {A : Matrix m n R} {B : Matrix m k R} :
    LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin ↔ A * A.pinv * B = B := by
  refine ⟨fun hle ↦ ?_, fun heq ↦ ?_⟩
  · have hmv : ∀ x : k → R, (A * A.pinv * B) *ᵥ x = B *ᵥ x := fun x ↦ by
      obtain ⟨y, hy⟩ : B *ᵥ x ∈ LinearMap.range A.mulVecLin := hle ⟨x, rfl⟩
      rw [mulVecLin_apply] at hy
      rw [← mulVec_mulVec x (A * A.pinv) B, ← hy, mulVec_mulVec, mul_pinv_mul_self]
    classical
    ext i j; simpa only [mulVec_single_one, col_apply] using congrFun (hmv (Pi.single j 1)) i
  · rw [← heq, Matrix.mul_assoc, mulVecLin_mul]
    exact LinearMap.range_comp_le_range (A.pinv * B).mulVecLin A.mulVecLin

/-- Over a star-ordered field `R`, `LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin` holds if
and only if `B * A.pinv * A = B`. -/
theorem ker_le_iff_mul_pinv_mul {k : Type*} {A : Matrix m n R} {B : Matrix k n R} :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker B.mulVecLin ↔ B * A.pinv * A = B := by
  refine ⟨fun hle ↦ ?_, fun heq x hx ↦ ?_⟩
  · have hmv : ∀ x : n → R, (B * A.pinv * A) *ᵥ x = B *ᵥ x := fun x ↦ by
      have hBx : x - (A.pinv * A) *ᵥ x ∈ LinearMap.ker B.mulVecLin :=
        hle (sub_pinv_mul_mulVec_mem_ker A x)
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
        sub_eq_zero] at hBx
      exact hBx.symm
    classical
    ext i j; simpa only [mulVec_single_one, col_apply] using congrFun (hmv (Pi.single j 1)) i
  · have hAx : A *ᵥ x = 0 := LinearMap.mem_ker.mp hx
    rw [LinearMap.mem_ker, mulVecLin_apply, ← heq, ← mulVec_mulVec, hAx, mulVec_zero]

private lemma range_conjTranspose_le_iff_ker_le {k : Type*} [Fintype k]
    {X : Matrix m n R} {Y : Matrix k n R} :
    LinearMap.range Xᴴ.mulVecLin ≤ LinearMap.range Yᴴ.mulVecLin ↔
      LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
  rw [range_le_iff_mul_pinv_mul, ker_le_iff_mul_pinv_mul]
  have hY : Yᴴ * Yᴴ.pinv = Y.pinv * Y := by
    rw [pinv_conjTranspose, ← conjTranspose_mul, (isHermitian_pinv_mul Y).eq]
  rw [hY, ← conjTranspose_inj, conjTranspose_mul, conjTranspose_conjTranspose,
    (isHermitian_pinv_mul Y).eq, ← Matrix.mul_assoc]

end PinvSubspaces

section GrevillePowerFormula

variable {R n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype n] [DecidableEq n]

/-- Unconditional right Penrose absorption `drazinInverse A * A.pinv * A = drazinInverse A` for any
square matrix `A` over a star-ordered field `R`. -/
@[simp, grind =] theorem drazinInverse_mul_pinv_mul_self (A : Matrix n n R) :
    drazinInverse A * A.pinv * A = drazinInverse A := by
  calc drazinInverse A * A.pinv * A
      = drazinInverse A ^ 2 * (A * A.pinv * A) := by
          conv_lhs => enter [1, 1]; rw [← drazinInverse_sq_mul_self A]
          simp only [Matrix.mul_assoc]
    _ = drazinInverse A := by rw [mul_pinv_mul_self, drazinInverse_sq_mul_self]

/-- Unconditional left Penrose absorption `A * A.pinv * drazinInverse A = drazinInverse A` for any
square matrix `A` over a star-ordered field `R`. -/
@[simp, grind =] theorem mul_pinv_mul_drazinInverse (A : Matrix n n R) :
    A * A.pinv * drazinInverse A = drazinInverse A := by
  calc A * A.pinv * drazinInverse A
      = (A * A.pinv * A) * drazinInverse A ^ 2 := by
          conv_lhs => enter [2]; rw [← mul_drazinInverse_sq A]
          simp only [Matrix.mul_assoc]
    _ = drazinInverse A := by rw [mul_pinv_mul_self, mul_drazinInverse_sq]

/-- **Greville's power formula for the Drazin inverse**: over a star-ordered field `R`, for any
square matrix `A : Matrix n n R` and any `m : ℕ` with `drazinIndex A ≤ m`,
`drazinInverse A = A ^ m * (A ^ (2 * m + 1)).pinv * A ^ m`. -/
theorem drazinInverse_eq_pow_mul_pinv_mul_pow {A : Matrix n n R} {m : ℕ}
    (hm : drazinIndex A ≤ m) :
    drazinInverse A = A ^ m * (A ^ (2 * m + 1)).pinv * A ^ m := by
  have hdm : IsDrazinInverseOf A (drazinInverse A) m :=
    (isDrazinInverseOf_drazinInverse A).mono hm
  have hexp : 2 * m + 1 = m + (m + 1) := by omega
  have hR : A ^ m = A ^ (2 * m + 1) * drazinInverse A ^ (m + 1) :=
    hexp ▸ (hdm.pow_add_mul_pow_eq (m + 1)).symm
  have hL : A ^ m = drazinInverse A ^ (m + 1) * A ^ (2 * m + 1) :=
    hexp ▸ (hdm.pow_mul_pow_add_eq (m + 1)).symm
  calc drazinInverse A
      = drazinInverse A ^ (m + 1) * (A ^ (2 * m + 1) * drazinInverse A ^ (m + 1)) := by
          rw [← hR, ← eq_pow_succ_mul_pow_of_commute_of_mul_self hdm.commute hdm.mul_self m]
    _ = (drazinInverse A ^ (m + 1) * A ^ (2 * m + 1)) * (A ^ (2 * m + 1)).pinv *
          (A ^ (2 * m + 1) * drazinInverse A ^ (m + 1)) := by
          conv_lhs => enter [2, 1]; rw [← mul_pinv_mul_self (A ^ (2 * m + 1))]
          simp only [Matrix.mul_assoc]
    _ = A ^ m * (A ^ (2 * m + 1)).pinv * A ^ m := by rw [← hL, ← hR]

/-- Specialization of Greville's power formula at `m = drazinIndex A`. -/
theorem drazinInverse_eq_pow_drazinIndex_mul_pinv (A : Matrix n n R) :
    drazinInverse A =
      A ^ drazinIndex A * (A ^ (2 * drazinIndex A + 1)).pinv * A ^ drazinIndex A :=
  drazinInverse_eq_pow_mul_pinv_mul_pow le_rfl

end GrevillePowerFormula

/-! ### 2. EP, Core–EP, and `k`-EP matrix predicates -/

section EPPredicateBasic

variable {R n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype n]

/-- A square matrix `A : Matrix n n R` over a star-ordered field `R` is **EP** (equal-projector /
range-Hermitian) if `A * A.pinv = A.pinv * A`. -/
def IsEP (A : Matrix n n R) : Prop := A * A.pinv = A.pinv * A

/-- Definitional unfolding of `PaperLib.Matrix.IsEP`. -/
theorem isEP_def (A : Matrix n n R) : IsEP A ↔ A * A.pinv = A.pinv * A := Iff.rfl

/-- Equational characterization of `PaperLib.Matrix.IsEP`. -/
@[grind =] theorem isEP_iff {A : Matrix n n R} :
    IsEP A ↔ A * A.pinv = A.pinv * A := Iff.rfl

/-- An EP matrix commutes with its Moore–Penrose pseudoinverse. -/
theorem IsEP.commute_pinv {A : Matrix n n R} (h : IsEP A) : Commute A A.pinv := h

/-- **Subspace characterization of EP matrices**: over a star-ordered field `R`, `A` is EP if and
only if `LinearMap.range A.mulVecLin = LinearMap.range Aᴴ.mulVecLin`. -/
theorem isEP_iff_range_eq_range_conjTranspose {A : Matrix n n R} :
    IsEP A ↔ LinearMap.range A.mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  refine ⟨fun h ↦ by rw [← range_mul_pinv, isEP_iff.mp h, range_pinv_mul], fun hr ↦ ?_⟩
  have h1 : A * A.pinv * (A.pinv * A) = A.pinv * A :=
    range_le_iff_mul_pinv_mul.mp (by rw [range_pinv_mul, hr])
  have h2 : A.pinv * A * (A * A.pinv) = A * A.pinv := by
    have hr' : LinearMap.range (A * A.pinv).mulVecLin ≤ LinearMap.range A.pinv.mulVecLin := by
      rw [range_mul_pinv, range_pinv, hr]
    simpa only [pinv_pinv] using range_le_iff_mul_pinv_mul.mp hr'
  rw [isEP_iff, ← (isHermitian_pinv_mul A).eq, ← h1, conjTranspose_mul,
    (isHermitian_pinv_mul A).eq, (isHermitian_mul_pinv A).eq, h2]

/-- The zero matrix `0 : Matrix n n R` is EP. -/
@[simp] theorem isEP_zero : IsEP (0 : Matrix n n R) := by simp [isEP_iff]

/-- Every Hermitian matrix over a star-ordered field `R` is EP. -/
theorem IsHermitian.isEP {A : Matrix n n R} (hA : A.IsHermitian) : IsEP A :=
  isEP_iff_range_eq_range_conjTranspose.mpr (by rw [hA.eq])

/-- `A.pinv` is EP if and only if `A` is EP. -/
@[simp] theorem isEP_pinv_iff {A : Matrix n n R} : IsEP A.pinv ↔ IsEP A := by
  rw [isEP_iff, pinv_pinv, eq_comm, ← isEP_iff]

/-- `Aᴴ` is EP if and only if `A` is EP. -/
@[simp] theorem isEP_conjTranspose_iff {A : Matrix n n R} : IsEP Aᴴ ↔ IsEP A := by
  rw [isEP_iff_range_eq_range_conjTranspose, conjTranspose_conjTranspose, eq_comm,
    ← isEP_iff_range_eq_range_conjTranspose]

end EPPredicateBasic

section CoreEPAndKEPPredicates

variable {R n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype n] [DecidableEq n]

/-- The identity matrix `1 : Matrix n n R` is EP. -/
@[simp] theorem isEP_one : IsEP (1 : Matrix n n R) := by simp [isEP_iff]

/-- Every invertible square matrix `A : Matrix n n R` is EP. -/
theorem IsUnit.isEP {A : Matrix n n R} (hA : IsUnit A) : IsEP A := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  rw [isEP_iff, IsUnit.pinv_eq_inv hA, A.mul_nonsing_inv hdet, A.nonsing_inv_mul hdet]

/-- Every EP matrix is group invertible, with `A.pinv` serving as its index-`1` Drazin inverse. -/
theorem IsEP.isGroupInvertible {A : Matrix n n R} (hA : IsEP A) : IsGroupInvertible A :=
  ⟨A.pinv, isDrazinInverseOf_one_iff_mul_and_comm.mpr
    ⟨mul_pinv_mul_self A, pinv_mul_self_mul_pinv A, hA⟩⟩

/-- For any EP matrix `A`, its Drazin (group) inverse coincides with `A.pinv`. -/
theorem IsEP.drazinInverse_eq_pinv {A : Matrix n n R} (hA : IsEP A) :
    drazinInverse A = A.pinv :=
  (eq_drazinInverse_of_group_inverse (mul_pinv_mul_self A) (pinv_mul_self_mul_pinv A) hA).symm

/-- A square matrix `A : Matrix n n R` is **Core–EP** if `A.pinv` commutes with `corePart A`. -/
def IsCoreEP (A : Matrix n n R) : Prop := A.pinv * corePart A = corePart A * A.pinv

/-- Definitional unfolding of `PaperLib.Matrix.IsCoreEP`. -/
theorem isCoreEP_def (A : Matrix n n R) :
    IsCoreEP A ↔ A.pinv * corePart A = corePart A * A.pinv := Iff.rfl

/-- Equational characterization of `PaperLib.Matrix.IsCoreEP`. -/
@[grind =] theorem isCoreEP_iff {A : Matrix n n R} :
    IsCoreEP A ↔ A.pinv * corePart A = corePart A * A.pinv := Iff.rfl

/-- The zero matrix `0 : Matrix n n R` is Core–EP. -/
@[simp] theorem isCoreEP_zero : IsCoreEP (0 : Matrix n n R) := by simp [isCoreEP_iff]

/-- The identity matrix `1 : Matrix n n R` is Core–EP. -/
@[simp] theorem isCoreEP_one : IsCoreEP (1 : Matrix n n R) := by simp [isCoreEP_iff]

/-- Every EP matrix is Core–EP. -/
theorem IsEP.isCoreEP {A : Matrix n n R} (hA : IsEP A) : IsCoreEP A := by
  rw [isCoreEP_iff, corePart_eq_self_iff_isGroupInvertible.mpr hA.isGroupInvertible, hA.symm]

/-- `Aᴴ` is Core–EP if and only if `A` is Core–EP. -/
@[simp] theorem isCoreEP_conjTranspose_iff {A : Matrix n n R} : IsCoreEP Aᴴ ↔ IsCoreEP A := by
  rw [isCoreEP_iff, isCoreEP_iff, pinv_conjTranspose, corePart_conjTranspose,
    ← conjTranspose_mul, ← conjTranspose_mul, conjTranspose_inj, eq_comm]

/-- A square matrix `A : Matrix n n R` is **`k`-EP** (at its Drazin index `k = drazinIndex A`) if
`A ^ drazinIndex A` commutes with `A.pinv`. -/
def IsKEP (A : Matrix n n R) : Prop :=
  A ^ drazinIndex A * A.pinv = A.pinv * A ^ drazinIndex A

/-- Definitional unfolding of `PaperLib.Matrix.IsKEP`. -/
theorem isKEP_def (A : Matrix n n R) :
    IsKEP A ↔ A ^ drazinIndex A * A.pinv = A.pinv * A ^ drazinIndex A := Iff.rfl

/-- Equational characterization of `PaperLib.Matrix.IsKEP`. -/
@[grind =] theorem isKEP_iff {A : Matrix n n R} :
    IsKEP A ↔ A ^ drazinIndex A * A.pinv = A.pinv * A ^ drazinIndex A := Iff.rfl

/-- The zero matrix `0 : Matrix n n R` is `k`-EP. -/
@[simp] theorem isKEP_zero : IsKEP (0 : Matrix n n R) := by simp [isKEP_iff]

/-- The identity matrix `1 : Matrix n n R` is `k`-EP. -/
@[simp] theorem isKEP_one : IsKEP (1 : Matrix n n R) := by simp [isKEP_iff]

/-- `Aᴴ` is `k`-EP if and only if `A` is `k`-EP. -/
@[simp] theorem isKEP_conjTranspose_iff {A : Matrix n n R} : IsKEP Aᴴ ↔ IsKEP A := by
  rw [isKEP_iff, isKEP_iff, drazinIndex_conjTranspose, pinv_conjTranspose,
    ← conjTranspose_pow, ← conjTranspose_mul, ← conjTranspose_mul, conjTranspose_inj, eq_comm]

end CoreEPAndKEPPredicates

/-! ### 3. Composite generalized inverses and unique characterizations -/

section CompositeInverses

variable {R n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype n] [DecidableEq n]

/-- The **Core–EP inverse** (Manjunatha Prasad–Mohana) of `A : Matrix n n R` over a star-ordered
field `R`, defined by `drazinInverse A * A ^ drazinIndex A * (A ^ drazinIndex A).pinv`. -/
noncomputable def coreEPInverse (A : Matrix n n R) : Matrix n n R :=
  drazinInverse A * A ^ drazinIndex A * (A ^ drazinIndex A).pinv

/-- Definitional unfolding of `PaperLib.Matrix.coreEPInverse`. -/
theorem coreEPInverse_def (A : Matrix n n R) :
    coreEPInverse A = drazinInverse A * A ^ drazinIndex A * (A ^ drazinIndex A).pinv := by rfl

/-- `coreEPInverse (0 : Matrix n n R) = 0`. -/
@[simp, grind =] theorem coreEPInverse_zero : coreEPInverse (0 : Matrix n n R) = 0 := by
  simp [coreEPInverse_def]

/-- `coreEPInverse (1 : Matrix n n R) = 1`. -/
@[simp, grind =] theorem coreEPInverse_one : coreEPInverse (1 : Matrix n n R) = 1 := by
  simp [coreEPInverse_def]

/-- **Bridge between the matrix Core–EP inverse and Gao–Chen's involutive pseudo-core inverse**:
over a star-ordered field `R`, `coreEPInverse A = StarRing.pseudoCoreInverse A` for every
`A : Matrix n n R`. -/
theorem coreEPInverse_eq_pseudoCoreInverse (A : Matrix n n R) :
    coreEPInverse A = StarRing.pseudoCoreInverse A := by
  rcases Nat.eq_zero_or_pos (drazinIndex A) with hk0 | hkpos
  · have hcore : coreEPInverse A = drazinInverse A := by
      rw [coreEPInverse_def, hk0, pow_zero, Matrix.mul_one, pinv_one, Matrix.mul_one]
    have hdA : drazinInverse A * A = 1 := by
      simpa only [hk0, pow_zero, Matrix.one_mul] using pow_drazinIndex_mul_drazinInverse_mul A
    have hpc : StarRing.IsPseudoCoreInverseOf A (drazinInverse A) 1 :=
      StarRing.isPseudoCoreInverseOf_iff.mpr
        ⟨le_rfl, by rw [sq, ← Matrix.mul_assoc, hdA, Matrix.one_mul, pow_one],
          mul_drazinInverse_sq A, by rw [(mul_drazinInverse_comm A).trans hdA, star_one]⟩
    exact hcore.trans hpc.eq_pseudoCoreInverse
  · have hpos : posDrazinIndex A = drazinIndex A := by
      rw [(isDrazinInvertible A).posDrazinIndex_eq_max_drazinIndex_one, max_eq_left hkpos]
    have h13 : StarRing.IsOneThreeInverse (A ^ drazinIndex A) (A ^ drazinIndex A).pinv :=
      StarRing.isOneThreeInverse_iff.mpr ⟨mul_pinv_mul_self (A ^ drazinIndex A), by
        rw [star_eq_conjTranspose, (isHermitian_mul_pinv (A ^ drazinIndex A)).eq]⟩
    exact (StarRing.pseudoCoreInverse_eq_drazinInverse_mul_pow_of_isOneThreeInverse
      (isDrazinInvertible A) hpos.le h13).symm

/-- Left multiplication by `A` turns `coreEPInverse A` into the orthogonal projector onto
`LinearMap.range (A ^ drazinIndex A).mulVecLin`. -/
@[simp, grind =] theorem mul_coreEPInverse (A : Matrix n n R) :
    A * coreEPInverse A = A ^ drazinIndex A * (A ^ drazinIndex A).pinv := by
  have hd : A * (drazinInverse A * A ^ drazinIndex A) = A ^ drazinIndex A := by
    rw [← Matrix.mul_assoc, mul_drazinInverse_comm, Matrix.mul_assoc, ← pow_succ',
      drazinInverse_mul_pow_succ_drazinIndex]
  rw [coreEPInverse_def, ← Matrix.mul_assoc, hd]

/-- `coreEPInverse A` is an outer `{2}`-inverse of `A`. -/
theorem isOuterInverse_coreEPInverse (A : Matrix n n R) :
    A.IsOuterInverse (coreEPInverse A) := by
  rw [isOuterInverse_iff, Matrix.mul_assoc (coreEPInverse A) A (coreEPInverse A), mul_coreEPInverse]
  calc coreEPInverse A * (A ^ drazinIndex A * (A ^ drazinIndex A).pinv)
      = drazinInverse A *
          (A ^ drazinIndex A * (A ^ drazinIndex A).pinv * A ^ drazinIndex A) *
          (A ^ drazinIndex A).pinv := by rw [coreEPInverse_def]; simp only [Matrix.mul_assoc]
    _ = coreEPInverse A := by rw [mul_pinv_mul_self, ← coreEPInverse_def]

/-- The column space of `coreEPInverse A` equals `LinearMap.range (A ^ drazinIndex A).mulVecLin`. -/
theorem range_coreEPInverse (A : Matrix n n R) :
    LinearMap.range (coreEPInverse A).mulVecLin =
      LinearMap.range (A ^ drazinIndex A).mulVecLin := by
  refine le_antisymm ?_ ?_
  · rw [← range_drazinInverse, coreEPInverse_def, Matrix.mul_assoc, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ (drazinInverse A).mulVecLin
  · have habs : coreEPInverse A * A ^ (drazinIndex A + 1) = A ^ drazinIndex A := by
      calc coreEPInverse A * A ^ (drazinIndex A + 1)
          = drazinInverse A *
              (A ^ drazinIndex A * (A ^ drazinIndex A).pinv * A ^ drazinIndex A) * A := by
              rw [coreEPInverse_def, pow_succ]; simp only [Matrix.mul_assoc]
        _ = A ^ drazinIndex A := by
              rw [mul_pinv_mul_self, Matrix.mul_assoc, ← pow_succ,
                drazinInverse_mul_pow_succ_drazinIndex]
    conv_lhs => rw [← habs]
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range (A ^ (drazinIndex A + 1)).mulVecLin
      (coreEPInverse A).mulVecLin

/-- The column space of `(coreEPInverse A)ᴴ` equals `LinearMap.range (A ^ drazinIndex A).mulVecLin`.
-/
theorem range_conjTranspose_coreEPInverse (A : Matrix n n R) :
    LinearMap.range (coreEPInverse A)ᴴ.mulVecLin =
      LinearMap.range (A ^ drazinIndex A).mulVecLin := by
  have hle : LinearMap.range (coreEPInverse A)ᴴ.mulVecLin ≤
      LinearMap.range (A ^ drazinIndex A).mulVecLin := by
    have hct : (coreEPInverse A)ᴴ =
        A ^ drazinIndex A * ((A ^ drazinIndex A).pinv * (drazinInverse A)ᴴ) := by
      calc (coreEPInverse A)ᴴ
          = (A ^ drazinIndex A * (A ^ drazinIndex A).pinv)ᴴ * (drazinInverse A)ᴴ := by
              rw [coreEPInverse_def, Matrix.mul_assoc, conjTranspose_mul]
        _ = A ^ drazinIndex A * ((A ^ drazinIndex A).pinv * (drazinInverse A)ᴴ) := by
              rw [(isHermitian_mul_pinv (A ^ drazinIndex A)).eq, Matrix.mul_assoc]
    rw [hct, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ (A ^ drazinIndex A).mulVecLin
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  calc Module.finrank R (LinearMap.range (coreEPInverse A)ᴴ.mulVecLin)
      = (coreEPInverse A)ᴴ.rank := finrank_range_mulVecLin _
    _ = (coreEPInverse A).rank := rank_conjTranspose (coreEPInverse A)
    _ = Module.finrank R (LinearMap.range (coreEPInverse A).mulVecLin) :=
        (finrank_range_mulVecLin _).symm
    _ = Module.finrank R (LinearMap.range (A ^ drazinIndex A).mulVecLin) := by
        rw [range_coreEPInverse]

/-- **Manjunatha Prasad–Mohana unique subspace characterization of the Core–EP inverse**: over a
star-ordered field `R`, `X = coreEPInverse A` holds if and only if `A.IsOuterInverse X`,
`LinearMap.range X.mulVecLin = LinearMap.range (A ^ drazinIndex A).mulVecLin`, and
`LinearMap.range Xᴴ.mulVecLin = LinearMap.range (A ^ drazinIndex A).mulVecLin`. -/
theorem eq_coreEPInverse_iff {A X : Matrix n n R} :
    X = coreEPInverse A ↔
      A.IsOuterInverse X ∧
        LinearMap.range X.mulVecLin = LinearMap.range (A ^ drazinIndex A).mulVecLin ∧
        LinearMap.range Xᴴ.mulVecLin = LinearMap.range (A ^ drazinIndex A).mulVecLin := by
  refine ⟨fun h ↦ h ▸ ⟨isOuterInverse_coreEPInverse A, range_coreEPInverse A,
    range_conjTranspose_coreEPInverse A⟩, fun ⟨hOut, hr, hrH⟩ ↦ ?_⟩
  have hrH_eq : LinearMap.range Xᴴ.mulVecLin = LinearMap.range (coreEPInverse A)ᴴ.mulVecLin :=
    hrH.trans (range_conjTranspose_coreEPInverse A).symm
  have hker : LinearMap.ker X.mulVecLin = LinearMap.ker (coreEPInverse A).mulVecLin :=
    le_antisymm (range_conjTranspose_le_iff_ker_le.mp hrH_eq.ge)
      (range_conjTranspose_le_iff_ker_le.mp hrH_eq.le)
  exact IsOuterInverseWith.unique
    ((isOuterInverseWith_def _ _ _ _).mpr ⟨hOut, hr, hker⟩)
    ((isOuterInverseWith_def _ _ _ _).mpr
      ⟨isOuterInverse_coreEPInverse A, range_coreEPInverse A, rfl⟩)

/-- The **DMP inverse** (Malik–Thome) of a square matrix `A : Matrix n n R` over a star-ordered
field `R`, defined by `drazinInverse A * A * A.pinv`. -/
noncomputable def dmpInverse (A : Matrix n n R) : Matrix n n R := drazinInverse A * A * A.pinv

/-- Definitional unfolding of `PaperLib.Matrix.dmpInverse`. -/
theorem dmpInverse_def (A : Matrix n n R) : dmpInverse A = drazinInverse A * A * A.pinv := by rfl

/-- `dmpInverse (0 : Matrix n n R) = 0`. -/
@[simp, grind =] theorem dmpInverse_zero : dmpInverse (0 : Matrix n n R) = 0 := by
  simp [dmpInverse_def]

/-- `dmpInverse (1 : Matrix n n R) = 1`. -/
@[simp, grind =] theorem dmpInverse_one : dmpInverse (1 : Matrix n n R) = 1 := by
  simp [dmpInverse_def]

/-- Right multiplication of `dmpInverse A` by `A` recovers the Fitting projector
`drazinInverse A * A`. -/
@[simp, grind =] theorem dmpInverse_mul_self (A : Matrix n n R) :
    dmpInverse A * A = drazinInverse A * A := by
  rw [dmpInverse_def, Matrix.mul_assoc (drazinInverse A) A A.pinv, Matrix.mul_assoc,
    mul_pinv_mul_self]

/-- Left multiplication of `dmpInverse A` by `A ^ drazinIndex A` yields
`A ^ drazinIndex A * A.pinv`. -/
@[simp, grind =] theorem pow_drazinIndex_mul_dmpInverse (A : Matrix n n R) :
    A ^ drazinIndex A * dmpInverse A = A ^ drazinIndex A * A.pinv := by
  calc A ^ drazinIndex A * dmpInverse A
      = (A ^ drazinIndex A * drazinInverse A * A) * A.pinv := by
          rw [dmpInverse_def]; simp only [Matrix.mul_assoc]
    _ = A ^ drazinIndex A * A.pinv := by rw [pow_drazinIndex_mul_drazinInverse_mul]

/-- `dmpInverse A` is an outer `{2}`-inverse of `A`. -/
theorem isOuterInverse_dmpInverse (A : Matrix n n R) : A.IsOuterInverse (dmpInverse A) := by
  rw [isOuterInverse_iff]
  calc dmpInverse A * A * dmpInverse A
      = (drazinInverse A * A * drazinInverse A) * A * A.pinv := by
          rw [dmpInverse_mul_self, dmpInverse_def]; simp only [Matrix.mul_assoc]
    _ = dmpInverse A := by rw [drazinInverse_mul_self, ← dmpInverse_def]

/-- Left multiplication of `dmpInverse A` by `drazinInverse A` yields
`drazinInverse A ^ 2 * A * A.pinv`. -/
theorem drazinInverse_mul_dmpInverse (A : Matrix n n R) :
    drazinInverse A * dmpInverse A = drazinInverse A ^ 2 * A * A.pinv := by
  rw [dmpInverse_def, sq, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- Right multiplication of `dmpInverse A` by `drazinInverse A` yields `drazinInverse A ^ 2`. -/
@[simp, grind =] theorem dmpInverse_mul_drazinInverse (A : Matrix n n R) :
    dmpInverse A * drazinInverse A = drazinInverse A ^ 2 := by
  calc dmpInverse A * drazinInverse A
      = drazinInverse A * (A * A.pinv * drazinInverse A) := by
          rw [dmpInverse_def]; simp only [Matrix.mul_assoc]
    _ = drazinInverse A ^ 2 := by rw [mul_pinv_mul_drazinInverse, sq]

/-- Positive powers of the DMP inverse satisfy `dmpInverse A ^ m = drazinInverse A ^ m * A * A.pinv`
for every `1 ≤ m`. -/
theorem dmpInverse_pow {A : Matrix n n R} {m : ℕ} (hm : 1 ≤ m) :
    dmpInverse A ^ m = drazinInverse A ^ m * A * A.pinv := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  induction r with
  | zero => simp [dmpInverse_def]
  | succ r ih =>
    calc dmpInverse A ^ (r + 2)
        = drazinInverse A ^ (r + 1) * (A * A.pinv * drazinInverse A) * A * A.pinv := by
            rw [pow_succ (dmpInverse A) (r + 1), ih (Nat.succ_pos r), dmpInverse_def]
            simp only [Matrix.mul_assoc]
      _ = drazinInverse A ^ (r + 2) * A * A.pinv := by rw [mul_pinv_mul_drazinInverse, ← pow_succ]

/-- **Malik–Thome three-equation characterization of the DMP inverse**: over a star-ordered field
`R`, `X = dmpInverse A` holds if and only if `X * A * X = X`, `X * A = drazinInverse A * A`, and
`A ^ drazinIndex A * X = A ^ drazinIndex A * A.pinv`. -/
theorem eq_dmpInverse_iff {A X : Matrix n n R} :
    X = dmpInverse A ↔
      X * A * X = X ∧ X * A = drazinInverse A * A ∧
        A ^ drazinIndex A * X = A ^ drazinIndex A * A.pinv := by
  refine ⟨fun h ↦ h ▸ ⟨isOuterInverse_dmpInverse A, dmpInverse_mul_self A,
    pow_drazinIndex_mul_dmpInverse A⟩, fun ⟨hXAX, hXA, hAkX⟩ ↦ ?_⟩
  have hd : drazinInverse A = drazinInverse A ^ (drazinIndex A + 1) * A ^ drazinIndex A :=
    eq_pow_succ_mul_pow_of_commute_of_mul_self (commute_drazinInverse A)
      (drazinInverse_mul_self A) (drazinIndex A)
  calc X = (X * A) * X := hXAX.symm
    _ = (A * drazinInverse A) * X := by rw [hXA, mul_drazinInverse_comm]
    _ = (A * drazinInverse A ^ (drazinIndex A + 1)) * (A ^ drazinIndex A * X) := by
          conv_lhs => enter [1, 2]; rw [hd]
          simp only [Matrix.mul_assoc]
    _ = A * (drazinInverse A ^ (drazinIndex A + 1) * A ^ drazinIndex A) * A.pinv := by
          rw [hAkX]; simp only [Matrix.mul_assoc]
    _ = dmpInverse A := by rw [← hd, mul_drazinInverse_comm, ← dmpInverse_def]

/-- **Ferreyra–Levis–Thome prescribed-subspace outer-inverse characterization of `dmpInverse`**:
`dmpInverse A` is the unique outer `{2}`-inverse of `A` with column space
`LinearMap.range (A ^ drazinIndex A).mulVecLin` and null space
`LinearMap.ker (A ^ drazinIndex A * A.pinv).mulVecLin`. -/
theorem isOuterInverseWith_dmpInverse (A : Matrix n n R) :
    IsOuterInverseWith A (LinearMap.range (A ^ drazinIndex A).mulVecLin)
      (LinearMap.ker (A ^ drazinIndex A * A.pinv).mulVecLin) (dmpInverse A) := by
  refine (isOuterInverseWith_def _ _ _ _).mpr
    ⟨isOuterInverse_dmpInverse A, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [← range_drazinInverse, dmpInverse_def, Matrix.mul_assoc, mulVecLin_mul]
    exact LinearMap.range_comp_le_range (A * A.pinv).mulVecLin (drazinInverse A).mulVecLin
  · have habs : dmpInverse A * A ^ (drazinIndex A + 1) = A ^ drazinIndex A := by
      rw [pow_succ', ← Matrix.mul_assoc, dmpInverse_mul_self, Matrix.mul_assoc, ← pow_succ',
        drazinInverse_mul_pow_succ_drazinIndex]
    conv_lhs => rw [← habs]
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ (dmpInverse A).mulVecLin
  · rw [← pow_drazinIndex_mul_dmpInverse, mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp (dmpInverse A).mulVecLin (A ^ drazinIndex A).mulVecLin
  · have hd : drazinInverse A = drazinInverse A ^ (drazinIndex A + 1) * A ^ drazinIndex A :=
      eq_pow_succ_mul_pow_of_commute_of_mul_self (commute_drazinInverse A)
        (drazinInverse_mul_self A) (drazinIndex A)
    have hfac : dmpInverse A =
        (A * drazinInverse A ^ (drazinIndex A + 1)) * (A ^ drazinIndex A * A.pinv) := by
      calc dmpInverse A = (A * drazinInverse A) * A.pinv := by
              rw [dmpInverse_def, mul_drazinInverse_comm]
        _ = (A * drazinInverse A ^ (drazinIndex A + 1)) * (A ^ drazinIndex A * A.pinv) := by
              conv_lhs => enter [1, 2]; rw [hd]
              simp only [Matrix.mul_assoc]
    conv_rhs => rw [hfac, mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp (A ^ drazinIndex A * A.pinv).mulVecLin
      (A * drazinInverse A ^ (drazinIndex A + 1)).mulVecLin

/-- The **MPD inverse** (Malik–Thome) of a square matrix `A : Matrix n n R` over a star-ordered
field `R`, defined by `A.pinv * A * drazinInverse A`. -/
noncomputable def mpdInverse (A : Matrix n n R) : Matrix n n R := A.pinv * A * drazinInverse A

/-- Definitional unfolding of `PaperLib.Matrix.mpdInverse`. -/
theorem mpdInverse_def (A : Matrix n n R) :
    mpdInverse A = A.pinv * A * drazinInverse A := by rfl

/-- `mpdInverse (0 : Matrix n n R) = 0`. -/
@[simp, grind =] theorem mpdInverse_zero : mpdInverse (0 : Matrix n n R) = 0 := by
  simp [mpdInverse_def]

/-- `mpdInverse (1 : Matrix n n R) = 1`. -/
@[simp, grind =] theorem mpdInverse_one : mpdInverse (1 : Matrix n n R) = 1 := by
  simp [mpdInverse_def]

/-- Conjugate-transpose duality `(dmpInverse A)ᴴ = mpdInverse Aᴴ`. -/
@[simp, grind =] theorem conjTranspose_dmpInverse (A : Matrix n n R) :
    (dmpInverse A)ᴴ = mpdInverse Aᴴ := by
  rw [dmpInverse_def, mpdInverse_def, conjTranspose_mul, conjTranspose_mul,
    pinv_conjTranspose, drazinInverse_conjTranspose, Matrix.mul_assoc]

/-- Conjugate-transpose duality `(mpdInverse A)ᴴ = dmpInverse Aᴴ`. -/
@[simp, grind =] theorem conjTranspose_mpdInverse (A : Matrix n n R) :
    (mpdInverse A)ᴴ = dmpInverse Aᴴ := by
  simpa only [conjTranspose_conjTranspose] using
    congrArg conjTranspose (conjTranspose_dmpInverse Aᴴ).symm

/-- Left multiplication of `mpdInverse A` by `A` recovers the Fitting projector
`A * drazinInverse A`. -/
@[simp, grind =] theorem mul_mpdInverse (A : Matrix n n R) :
    A * mpdInverse A = A * drazinInverse A := by
  rw [mpdInverse_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_pinv_mul_self]

/-- Right multiplication of `mpdInverse A` by `A ^ drazinIndex A` yields
`A.pinv * A ^ drazinIndex A`. -/
@[simp, grind =] theorem mpdInverse_mul_pow_drazinIndex (A : Matrix n n R) :
    mpdInverse A * A ^ drazinIndex A = A.pinv * A ^ drazinIndex A := by
  have hd : A * drazinInverse A * A ^ drazinIndex A = A ^ drazinIndex A := by
    rw [mul_drazinInverse_comm, Matrix.mul_assoc, ← pow_succ',
      drazinInverse_mul_pow_succ_drazinIndex]
  calc mpdInverse A * A ^ drazinIndex A
      = A.pinv * (A * drazinInverse A * A ^ drazinIndex A) := by
          rw [mpdInverse_def]; simp only [Matrix.mul_assoc]
    _ = A.pinv * A ^ drazinIndex A := by rw [hd]

/-- `mpdInverse A` is an outer `{2}`-inverse of `A`. -/
theorem isOuterInverse_mpdInverse (A : Matrix n n R) : A.IsOuterInverse (mpdInverse A) := by
  rw [← isOuterInverse_conjTranspose_iff, conjTranspose_mpdInverse]
  exact isOuterInverse_dmpInverse Aᴴ

/-- Left multiplication of `mpdInverse A` by `drazinInverse A` yields `drazinInverse A ^ 2`. -/
@[simp, grind =] theorem drazinInverse_mul_mpdInverse (A : Matrix n n R) :
    drazinInverse A * mpdInverse A = drazinInverse A ^ 2 := by
  calc drazinInverse A * mpdInverse A
      = (drazinInverse A * A.pinv * A) * drazinInverse A := by
          rw [mpdInverse_def]; simp only [Matrix.mul_assoc]
    _ = drazinInverse A ^ 2 := by rw [drazinInverse_mul_pinv_mul_self, sq]

/-- **Unique three-equation characterization of the MPD inverse**: over a star-ordered field `R`,
`X = mpdInverse A` holds if and only if `X * A * X = X`, `A * X = A * drazinInverse A`, and
`X * A ^ drazinIndex A = A.pinv * A ^ drazinIndex A`. -/
theorem eq_mpdInverse_iff {A X : Matrix n n R} :
    X = mpdInverse A ↔
      X * A * X = X ∧ A * X = A * drazinInverse A ∧
        X * A ^ drazinIndex A = A.pinv * A ^ drazinIndex A := by
  rw [← conjTranspose_inj (A := X) (B := mpdInverse A), conjTranspose_mpdInverse,
    eq_dmpInverse_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
      congrArg conjTranspose h1
  · simpa only [conjTranspose_mul, conjTranspose_conjTranspose, drazinInverse_conjTranspose] using
      congrArg conjTranspose h2
  · simpa only [conjTranspose_mul, conjTranspose_pow, conjTranspose_conjTranspose,
      drazinIndex_conjTranspose, pinv_conjTranspose] using congrArg conjTranspose h3
  · simpa only [conjTranspose_mul, Matrix.mul_assoc] using congrArg conjTranspose h1
  · simpa only [conjTranspose_mul, drazinInverse_conjTranspose] using congrArg conjTranspose h2
  · simpa only [conjTranspose_mul, conjTranspose_pow, drazinIndex_conjTranspose,
      pinv_conjTranspose] using congrArg conjTranspose h3

/-- **Ferreyra–Levis–Thome prescribed-subspace outer-inverse characterization of `mpdInverse`**:
`mpdInverse A` is the unique outer `{2}`-inverse of `A` with column space
`LinearMap.range (A.pinv * A ^ drazinIndex A).mulVecLin` and null space
`LinearMap.ker (A ^ drazinIndex A).mulVecLin`. -/
theorem isOuterInverseWith_mpdInverse (A : Matrix n n R) :
    IsOuterInverseWith A (LinearMap.range (A.pinv * A ^ drazinIndex A).mulVecLin)
      (LinearMap.ker (A ^ drazinIndex A).mulVecLin) (mpdInverse A) := by
  refine (isOuterInverseWith_def _ _ _ _).mpr
    ⟨isOuterInverse_mpdInverse A, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · have hd : drazinInverse A = A ^ drazinIndex A * drazinInverse A ^ (drazinIndex A + 1) :=
      eq_pow_mul_pow_succ_of_commute_of_mul_self (commute_drazinInverse A)
        (drazinInverse_mul_self A) (drazinIndex A)
    have hfac : mpdInverse A =
        (A.pinv * A ^ drazinIndex A) * (A * drazinInverse A ^ (drazinIndex A + 1)) := by
      calc mpdInverse A
          = A.pinv * (A * A ^ drazinIndex A) * drazinInverse A ^ (drazinIndex A + 1) := by
              rw [mpdInverse_def]; conv_lhs => enter [2]; rw [hd]
              simp only [Matrix.mul_assoc]
        _ = (A.pinv * A ^ drazinIndex A) * (A * drazinInverse A ^ (drazinIndex A + 1)) := by
              rw [← pow_succ', pow_succ]; simp only [Matrix.mul_assoc]
    rw [hfac, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ (A.pinv * A ^ drazinIndex A).mulVecLin
  · rw [← mpdInverse_mul_pow_drazinIndex, mulVecLin_mul]
    exact LinearMap.range_comp_le_range (A ^ drazinIndex A).mulVecLin (mpdInverse A).mulVecLin
  · have habs : A ^ (drazinIndex A + 1) * mpdInverse A = A ^ drazinIndex A := by
      rw [pow_succ, Matrix.mul_assoc, mul_mpdInverse, ← Matrix.mul_assoc, ← pow_succ,
        pow_succ_drazinIndex_mul_drazinInverse]
    conv_rhs => rw [← habs]
    rw [mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp (mpdInverse A).mulVecLin (A ^ (drazinIndex A + 1)).mulVecLin
  · rw [← ker_drazinInverse, mpdInverse_def, mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp (drazinInverse A).mulVecLin (A.pinv * A).mulVecLin

/-- The **CMP inverse** (Mehdipoor–Salemi) of a square matrix `A : Matrix n n R` over a
star-ordered field `R`, defined by `A.pinv * corePart A * A.pinv`. -/
noncomputable def cmpInverse (A : Matrix n n R) : Matrix n n R := A.pinv * corePart A * A.pinv

/-- Definitional unfolding of `PaperLib.Matrix.cmpInverse`. -/
theorem cmpInverse_def (A : Matrix n n R) :
    cmpInverse A = A.pinv * corePart A * A.pinv := by rfl

/-- `cmpInverse (0 : Matrix n n R) = 0`. -/
@[simp, grind =] theorem cmpInverse_zero : cmpInverse (0 : Matrix n n R) = 0 := by
  simp [cmpInverse_def]

/-- `cmpInverse (1 : Matrix n n R) = 1`. -/
@[simp, grind =] theorem cmpInverse_one : cmpInverse (1 : Matrix n n R) = 1 := by
  simp [cmpInverse_def]

/-- Conjugate transposition commutes with `PaperLib.Matrix.cmpInverse`. -/
@[simp, grind =] theorem conjTranspose_cmpInverse (A : Matrix n n R) :
    (cmpInverse A)ᴴ = cmpInverse Aᴴ := by
  rw [cmpInverse_def, cmpInverse_def, conjTranspose_mul, conjTranspose_mul,
    pinv_conjTranspose, corePart_conjTranspose, Matrix.mul_assoc]

/-- Decomposition `cmpInverse A = mpdInverse A * A * A.pinv`. -/
theorem cmpInverse_eq_mpdInverse_mul_pinv (A : Matrix n n R) :
    cmpInverse A = mpdInverse A * A * A.pinv := by
  rw [cmpInverse_def, mpdInverse_def, corePart_def]; simp only [Matrix.mul_assoc]

/-- Decomposition `cmpInverse A = A.pinv * A * dmpInverse A`. -/
theorem cmpInverse_eq_pinv_mul_dmpInverse (A : Matrix n n R) :
    cmpInverse A = A.pinv * A * dmpInverse A := by
  rw [cmpInverse_def, dmpInverse_def, corePart_def]; simp only [Matrix.mul_assoc]

/-- Left multiplication of `cmpInverse A` by `A` yields `corePart A * A.pinv`. -/
@[simp, grind =] theorem mul_cmpInverse (A : Matrix n n R) :
    A * cmpInverse A = corePart A * A.pinv := by
  have h : A * A.pinv * corePart A = corePart A := by
    calc A * A.pinv * corePart A
        = (A * A.pinv * drazinInverse A) * A ^ 2 := by
            rw [corePart_eq_drazinInverse_mul_sq]; simp only [Matrix.mul_assoc]
      _ = corePart A := by rw [mul_pinv_mul_drazinInverse, ← corePart_eq_drazinInverse_mul_sq]
  calc A * cmpInverse A
      = (A * A.pinv * corePart A) * A.pinv := by
          rw [cmpInverse_def]; simp only [Matrix.mul_assoc]
    _ = corePart A * A.pinv := by rw [h]

/-- Right multiplication of `cmpInverse A` by `A` yields `A.pinv * corePart A`. -/
@[simp, grind =] theorem cmpInverse_mul_self (A : Matrix n n R) :
    cmpInverse A * A = A.pinv * corePart A := by
  have h : corePart A * A.pinv * A = corePart A := by
    calc corePart A * A.pinv * A
        = A ^ 2 * (drazinInverse A * A.pinv * A) := by
            rw [corePart_eq_sq_mul_drazinInverse]; simp only [Matrix.mul_assoc]
      _ = corePart A := by rw [drazinInverse_mul_pinv_mul_self, ← corePart_eq_sq_mul_drazinInverse]
  calc cmpInverse A * A
      = A.pinv * (corePart A * A.pinv * A) := by
          rw [cmpInverse_def]; simp only [Matrix.mul_assoc]
    _ = A.pinv * corePart A := by rw [h]

/-- `cmpInverse A` is an outer `{2}`-inverse of `A`. -/
theorem isOuterInverse_cmpInverse (A : Matrix n n R) : A.IsOuterInverse (cmpInverse A) := by
  have h : corePart A * A.pinv * corePart A = corePart A := by
    calc corePart A * A.pinv * corePart A
        = A ^ 2 * (drazinInverse A * A.pinv * A) * drazinInverse A * A := by
            conv_lhs => enter [1, 1]; rw [corePart_eq_sq_mul_drazinInverse]
            conv_lhs => enter [2]; rw [corePart_def]
            simp only [Matrix.mul_assoc]
      _ = corePart A * drazinInverse A * A := by
            rw [drazinInverse_mul_pinv_mul_self, ← corePart_eq_sq_mul_drazinInverse]
      _ = corePart A := by rw [corePart_mul_drazinInverse, ← corePart_def]
  rw [isOuterInverse_iff]
  calc cmpInverse A * A * cmpInverse A
      = A.pinv * (corePart A * A.pinv * corePart A) * A.pinv := by
          rw [cmpInverse_mul_self, cmpInverse_def]; simp only [Matrix.mul_assoc]
    _ = cmpInverse A := by rw [h, ← cmpInverse_def]

/-- **Kheirandish–Salemi three-equation characterization of the CMP inverse**: over a star-ordered
field `R`, `X = cmpInverse A` holds if and only if `X * A * X = X`, `A * X = corePart A * A.pinv`,
and `X * A = A.pinv * corePart A`. -/
theorem eq_cmpInverse_iff {A X : Matrix n n R} :
    X = cmpInverse A ↔
      X * A * X = X ∧ A * X = corePart A * A.pinv ∧ X * A = A.pinv * corePart A := by
  refine ⟨fun h ↦ h ▸ ⟨isOuterInverse_cmpInverse A, mul_cmpInverse A, cmpInverse_mul_self A⟩,
    fun ⟨hXAX, hAX, hXA⟩ ↦ ?_⟩
  calc X = (X * A) * X := hXAX.symm
    _ = A.pinv * (A * drazinInverse A) * (A * X) := by
          rw [hXA, corePart_def]; simp only [Matrix.mul_assoc]
    _ = A.pinv * (A * drazinInverse A * corePart A) * A.pinv := by
          rw [hAX]; simp only [Matrix.mul_assoc]
    _ = cmpInverse A := by rw [mul_drazinInverse_mul_corePart, ← cmpInverse_def]

/-- The **CCE inverse** of a square matrix `A : Matrix n n R` over a star-ordered field `R`,
defined by `A.pinv * A * coreEPInverse A * A * A.pinv`. -/
noncomputable def cceInverse (A : Matrix n n R) : Matrix n n R :=
  A.pinv * A * coreEPInverse A * A * A.pinv

/-- Definitional unfolding of `PaperLib.Matrix.cceInverse`. -/
theorem cceInverse_def (A : Matrix n n R) :
    cceInverse A = A.pinv * A * coreEPInverse A * A * A.pinv := by rfl

/-- `cceInverse (0 : Matrix n n R) = 0`. -/
@[simp, grind =] theorem cceInverse_zero : cceInverse (0 : Matrix n n R) = 0 := by
  simp [cceInverse_def]

/-- `cceInverse (1 : Matrix n n R) = 1`. -/
@[simp, grind =] theorem cceInverse_one : cceInverse (1 : Matrix n n R) = 1 := by
  simp [cceInverse_def]

/-- Left multiplication of `cceInverse A` by `A` yields
`A ^ drazinIndex A * (A ^ drazinIndex A).pinv * A * A.pinv`. -/
@[simp, grind =] theorem mul_cceInverse (A : Matrix n n R) :
    A * cceInverse A = A ^ drazinIndex A * (A ^ drazinIndex A).pinv * A * A.pinv := by
  calc A * cceInverse A
      = (A * A.pinv * A) * coreEPInverse A * A * A.pinv := by
          rw [cceInverse_def]; simp only [Matrix.mul_assoc]
    _ = A ^ drazinIndex A * (A ^ drazinIndex A).pinv * A * A.pinv := by
          rw [mul_pinv_mul_self, mul_coreEPInverse]

/-- Right multiplication of `cceInverse A` by `A` yields `A.pinv * A * coreEPInverse A * A`. -/
@[simp, grind =] theorem cceInverse_mul_self (A : Matrix n n R) :
    cceInverse A * A = A.pinv * A * coreEPInverse A * A := by
  calc cceInverse A * A
      = A.pinv * A * coreEPInverse A * (A * A.pinv * A) := by
          rw [cceInverse_def]; simp only [Matrix.mul_assoc]
    _ = A.pinv * A * coreEPInverse A * A := by rw [mul_pinv_mul_self]

/-- `cceInverse A` is an outer `{2}`-inverse of `A`. -/
theorem isOuterInverse_cceInverse (A : Matrix n n R) : A.IsOuterInverse (cceInverse A) := by
  rw [isOuterInverse_iff, cceInverse_mul_self]
  calc (A.pinv * A * coreEPInverse A * A) * cceInverse A
      = A.pinv * A * coreEPInverse A * (A * A.pinv * A) * coreEPInverse A * A * A.pinv := by
          rw [cceInverse_def]; simp only [Matrix.mul_assoc]
    _ = A.pinv * A * (coreEPInverse A * A * coreEPInverse A) * A * A.pinv := by
          rw [mul_pinv_mul_self]; simp only [Matrix.mul_assoc]
    _ = cceInverse A := by
          rw [(isOuterInverse_coreEPInverse A).mul_mul_eq_right, ← cceInverse_def]

end CompositeInverses

/-! ### 4. Equivalence of Core–EP, `k`-EP, and coincidence of composite inverses -/

private lemma ker_le_ker_pow_of_pos {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    {A : Matrix n n K} {k : ℕ} (hk : 1 ≤ k) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker (A ^ k).mulVecLin := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [pow_succ, mulVecLin_mul]; exact LinearMap.ker_le_ker_comp A.mulVecLin (A ^ r).mulVecLin

section CoreEPKEPEquivalence

variable {R n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype n] [DecidableEq n]

private lemma isCoreEP_imp_isKEP {A : Matrix n n R} (hA : IsCoreEP A) : IsKEP A := by
  rcases Nat.eq_zero_or_pos (drazinIndex A) with hk0 | hkpos
  · rw [isKEP_iff, hk0, pow_zero, Matrix.one_mul, Matrix.mul_one]
  · rw [isKEP_iff, ← pow_corePart_eq_pow hkpos le_rfl]
    exact (Commute.pow_right (isCoreEP_iff.mp hA) (drazinIndex A)).symm.eq

private lemma isKEP_imp_mpdInverse_eq_drazinInverse {A : Matrix n n R} (hA : IsKEP A) :
    mpdInverse A = drazinInverse A := by
  rcases Nat.eq_zero_or_pos (drazinIndex A) with hk0 | hkpos
  · have hu : IsUnit A := drazinIndex_eq_zero_iff_isUnit.mp hk0
    rw [mpdInverse_def, IsUnit.pinv_eq_inv hu,
      A.nonsing_inv_mul ((isUnit_iff_isUnit_det A).mp hu), Matrix.one_mul]
  · have hmv : ∀ z : n → R,
        (A.pinv * A * A ^ drazinIndex A) *ᵥ z = A ^ drazinIndex A *ᵥ z := fun z ↦ by
      have hu_ker : A ^ drazinIndex A *ᵥ z - (A.pinv * A * A ^ drazinIndex A) *ᵥ z ∈
          LinearMap.ker (A ^ drazinIndex A).mulVecLin := by
        rw [← mulVec_mulVec z (A.pinv * A) (A ^ drazinIndex A)]
        exact ker_le_ker_pow_of_pos hkpos (sub_pinv_mul_mulVec_mem_ker A (A ^ drazinIndex A *ᵥ z))
      have hcomm : A.pinv * A * A ^ drazinIndex A = A ^ drazinIndex A * A.pinv * A := by
        rw [Matrix.mul_assoc A.pinv A, ← pow_succ', pow_succ, ← Matrix.mul_assoc,
          ← isKEP_iff.mp hA]
      have hu_rng : A ^ drazinIndex A *ᵥ z - (A.pinv * A * A ^ drazinIndex A) *ᵥ z ∈
          LinearMap.range (A ^ drazinIndex A).mulVecLin :=
        ⟨z - (A.pinv * A) *ᵥ z, by
          rw [mulVecLin_apply, mulVec_sub, mulVec_mulVec z (A ^ drazinIndex A) (A.pinv * A),
            ← Matrix.mul_assoc, ← hcomm]⟩
      exact (sub_eq_zero.mp (Submodule.disjoint_def.mp
        (isCompl_range_pow_drazinIndex_ker_pow_drazinIndex A).disjoint _ hu_rng hu_ker)).symm
    have hpow : A.pinv * A * A ^ drazinIndex A = A ^ drazinIndex A := Matrix.ext fun i j ↦ by
      simpa only [mulVec_single_one, col_apply] using congrFun (hmv (Pi.single j 1)) i
    have hd : drazinInverse A = A ^ drazinIndex A * drazinInverse A ^ (drazinIndex A + 1) :=
      eq_pow_mul_pow_succ_of_commute_of_mul_self (commute_drazinInverse A)
        (drazinInverse_mul_self A) (drazinIndex A)
    calc mpdInverse A
        = (A.pinv * A * A ^ drazinIndex A) * drazinInverse A ^ (drazinIndex A + 1) := by
            rw [mpdInverse_def]; conv_lhs => enter [2]; rw [hd]
            rw [← Matrix.mul_assoc]
      _ = drazinInverse A := by rw [hpow, ← hd]

private lemma isKEP_imp_dmp_and_mpd_eq_drazinInverse {A : Matrix n n R} (hA : IsKEP A) :
    dmpInverse A = drazinInverse A ∧ mpdInverse A = drazinInverse A := by
  refine ⟨?_, isKEP_imp_mpdInverse_eq_drazinInverse hA⟩
  have hAH : mpdInverse Aᴴ = drazinInverse Aᴴ :=
    isKEP_imp_mpdInverse_eq_drazinInverse (isKEP_conjTranspose_iff.mpr hA)
  rwa [← conjTranspose_dmpInverse, drazinInverse_conjTranspose, conjTranspose_inj] at hAH

private lemma dmp_eq_mpd_imp_eq_drazinInverse {A : Matrix n n R}
    (heq : dmpInverse A = mpdInverse A) :
    dmpInverse A = drazinInverse A ∧ mpdInverse A = drazinInverse A := by
  suffices hmpd : mpdInverse A = drazinInverse A from ⟨heq.trans hmpd, hmpd⟩
  rcases Nat.eq_zero_or_pos (drazinIndex A) with hk0 | hkpos
  · have hu : IsUnit A := drazinIndex_eq_zero_iff_isUnit.mp hk0
    rw [mpdInverse_def, IsUnit.pinv_eq_inv hu,
      A.nonsing_inv_mul ((isUnit_iff_isUnit_det A).mp hu), Matrix.one_mul]
  · have hmv : ∀ z : n → R, mpdInverse A *ᵥ z = drazinInverse A *ᵥ z := fun z ↦ by
      have hu_ker : drazinInverse A *ᵥ z - mpdInverse A *ᵥ z ∈
          LinearMap.ker (A ^ drazinIndex A).mulVecLin := by
        rw [mpdInverse_def, ← mulVec_mulVec z (A.pinv * A) (drazinInverse A)]
        exact ker_le_ker_pow_of_pos hkpos (sub_pinv_mul_mulVec_mem_ker A (drazinInverse A *ᵥ z))
      have hu_rng : drazinInverse A *ᵥ z - mpdInverse A *ᵥ z ∈
          LinearMap.range (A ^ drazinIndex A).mulVecLin := by
        rw [← range_drazinInverse, ← heq, dmpInverse_def, Matrix.mul_assoc]
        exact ⟨z - (A * A.pinv) *ᵥ z, by
          rw [mulVecLin_apply, mulVec_sub, mulVec_mulVec z (drazinInverse A) (A * A.pinv)]⟩
      exact (sub_eq_zero.mp (Submodule.disjoint_def.mp
        (isCompl_range_pow_drazinIndex_ker_pow_drazinIndex A).disjoint _ hu_rng hu_ker)).symm
    ext i j
    simpa only [mulVec_single_one, col_apply] using congrFun (hmv (Pi.single j 1)) i

private lemma cmpInverse_eq_drazinInverse_imp_isCoreEP {A : Matrix n n R}
    (hcmp : cmpInverse A = drazinInverse A) : IsCoreEP A := by
  have h1 : corePart A * A.pinv = A * drazinInverse A := by rw [← mul_cmpInverse, hcmp]
  have h2 : A.pinv * corePart A = A * drazinInverse A := by
    rw [← cmpInverse_mul_self, hcmp, mul_drazinInverse_comm]
  exact isCoreEP_iff.mpr (h2.trans h1.symm)

/-- For a Core–EP matrix `A`, `dmpInverse A = drazinInverse A`. -/
theorem IsCoreEP.dmpInverse_eq_drazinInverse {A : Matrix n n R} (hA : IsCoreEP A) :
    dmpInverse A = drazinInverse A :=
  (isKEP_imp_dmp_and_mpd_eq_drazinInverse (isCoreEP_imp_isKEP hA)).1

/-- For a Core–EP matrix `A`, `mpdInverse A = drazinInverse A`. -/
theorem IsCoreEP.mpdInverse_eq_drazinInverse {A : Matrix n n R} (hA : IsCoreEP A) :
    mpdInverse A = drazinInverse A :=
  (isKEP_imp_dmp_and_mpd_eq_drazinInverse (isCoreEP_imp_isKEP hA)).2

/-- For a Core–EP matrix `A`, `cmpInverse A = drazinInverse A`. -/
theorem IsCoreEP.cmpInverse_eq_drazinInverse {A : Matrix n n R} (hA : IsCoreEP A) :
    cmpInverse A = drazinInverse A := by
  rw [cmpInverse_eq_pinv_mul_dmpInverse, hA.dmpInverse_eq_drazinInverse, ← mpdInverse_def,
    hA.mpdInverse_eq_drazinInverse]

/-- **Equivalence of Core–EP and `k`-EP matrices**: over a star-ordered field `R`, `IsCoreEP A`
holds if and only if `IsKEP A`. -/
theorem isCoreEP_iff_isKEP {A : Matrix n n R} : IsCoreEP A ↔ IsKEP A := by
  refine ⟨isCoreEP_imp_isKEP, fun hK ↦ cmpInverse_eq_drazinInverse_imp_isCoreEP ?_⟩
  obtain ⟨hdmp, hmpd⟩ := isKEP_imp_dmp_and_mpd_eq_drazinInverse hK
  rw [cmpInverse_eq_pinv_mul_dmpInverse, hdmp, ← mpdInverse_def, hmpd]

/-- Over a star-ordered field `R`, `A` is Core–EP if and only if `dmpInverse A = mpdInverse A`. -/
theorem isCoreEP_iff_dmpInverse_eq_mpdInverse {A : Matrix n n R} :
    IsCoreEP A ↔ dmpInverse A = mpdInverse A := by
  refine ⟨fun hA ↦ hA.dmpInverse_eq_drazinInverse.trans hA.mpdInverse_eq_drazinInverse.symm,
    fun heq ↦ cmpInverse_eq_drazinInverse_imp_isCoreEP ?_⟩
  obtain ⟨hdmp, hmpd⟩ := dmp_eq_mpd_imp_eq_drazinInverse heq
  rw [cmpInverse_eq_pinv_mul_dmpInverse, hdmp, ← mpdInverse_def, hmpd]

/-- Over a star-ordered field `R`, `A` is Core–EP if and only if `cmpInverse A = drazinInverse A`.
-/
theorem isCoreEP_iff_cmpInverse_eq_drazinInverse {A : Matrix n n R} :
    IsCoreEP A ↔ cmpInverse A = drazinInverse A :=
  ⟨IsCoreEP.cmpInverse_eq_drazinInverse, cmpInverse_eq_drazinInverse_imp_isCoreEP⟩

/-- Over a star-ordered field `R`, `A` is Core–EP if and only if both
`dmpInverse A = drazinInverse A` and `mpdInverse A = drazinInverse A`. -/
theorem isCoreEP_iff_dmpInverse_eq_drazinInverse_and_mpdInverse_eq_drazinInverse
    {A : Matrix n n R} :
    IsCoreEP A ↔ dmpInverse A = drazinInverse A ∧ mpdInverse A = drazinInverse A :=
  ⟨fun hA ↦ ⟨hA.dmpInverse_eq_drazinInverse, hA.mpdInverse_eq_drazinInverse⟩,
    fun ⟨hdmp, hmpd⟩ ↦ isCoreEP_iff_dmpInverse_eq_mpdInverse.mpr (hdmp.trans hmpd.symm)⟩

/-- **`k`-EP coincidence theorem for composite generalized inverses**: over a star-ordered field
`R`, `A` is `k`-EP if and only if `cmpInverse A = dmpInverse A`, `dmpInverse A = mpdInverse A`, and
`mpdInverse A = drazinInverse A`. -/
theorem isKEP_iff_cmpInverse_eq_dmpInverse_eq_mpdInverse_eq_drazinInverse {A : Matrix n n R} :
    IsKEP A ↔
      cmpInverse A = dmpInverse A ∧
        dmpInverse A = mpdInverse A ∧
        mpdInverse A = drazinInverse A := by
  rw [← isCoreEP_iff_isKEP]
  refine ⟨fun hA ↦ ⟨hA.cmpInverse_eq_drazinInverse.trans hA.dmpInverse_eq_drazinInverse.symm,
      hA.dmpInverse_eq_drazinInverse.trans hA.mpdInverse_eq_drazinInverse.symm,
      hA.mpdInverse_eq_drazinInverse⟩,
    fun ⟨_, heq, _⟩ ↦ isCoreEP_iff_dmpInverse_eq_mpdInverse.mpr heq⟩

end CoreEPKEPEquivalence

section FinThreeCoreEPWitness

/-- The Moore–Penrose pseudoinverse of `PaperLib.Matrix.finThreeCoreEPBenchmark`
(`diag(1) ⊕ J_2(0)` over `ℚ`) is its transpose
`Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0]]`. -/
theorem pinv_finThreeCoreEPBenchmark :
    finThreeCoreEPBenchmark.pinv = Matrix.of ![![(1 : ℚ), 0, 0], ![0, 0, 0], ![0, 1, 0]] := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_iff.mpr ?_)
  refine ⟨?_, ?_, IsHermitian.ext fun i j ↦ ?_, IsHermitian.ext fun i j ↦ ?_⟩ <;>
    first
    | (ext i j; fin_cases i <;> fin_cases j <;>
        simp [finThreeCoreEPBenchmark_def, Matrix.mul_apply, Fin.sum_univ_three])
    | (fin_cases i <;> fin_cases j <;>
        simp [finThreeCoreEPBenchmark_def, Matrix.mul_apply, Fin.sum_univ_three])

/-- `PaperLib.Matrix.finThreeCoreEPBenchmark` is Core–EP. -/
theorem isCoreEP_finThreeCoreEPBenchmark : IsCoreEP finThreeCoreEPBenchmark := by
  rw [isCoreEP_iff, pinv_finThreeCoreEPBenchmark, corePart_finThreeCoreEPBenchmark]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- `PaperLib.Matrix.finThreeCoreEPBenchmark` is `k`-EP (at `k = drazinIndex = 2`). -/
theorem isKEP_finThreeCoreEPBenchmark : IsKEP finThreeCoreEPBenchmark :=
  isCoreEP_iff_isKEP.mp isCoreEP_finThreeCoreEPBenchmark

/-- `PaperLib.Matrix.finThreeCoreEPBenchmark` is not EP. -/
theorem not_isEP_finThreeCoreEPBenchmark : ¬ IsEP finThreeCoreEPBenchmark :=
  fun h ↦ not_isGroupInvertible_finThreeCoreEPBenchmark h.isGroupInvertible

/-- Concrete `Fin 3` separation witness over `ℚ`: `Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 0, 0]]`
is Core–EP and `k`-EP with exact Drazin index `2`, yet is not EP. -/
theorem finThreeCoreEPBenchmark_coreEP_not_ep :
    let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 0, 0]]
    IsCoreEP A ∧ IsKEP A ∧ drazinIndex A = 2 ∧ ¬ IsEP A := by
  intro A
  have hA : A = finThreeCoreEPBenchmark := finThreeCoreEPBenchmark_def.symm
  rw [hA]
  exact ⟨isCoreEP_finThreeCoreEPBenchmark, isKEP_finThreeCoreEPBenchmark,
    drazinIndex_finThreeCoreEPBenchmark, not_isEP_finThreeCoreEPBenchmark⟩

end FinThreeCoreEPWitness

end PaperLib.Matrix
