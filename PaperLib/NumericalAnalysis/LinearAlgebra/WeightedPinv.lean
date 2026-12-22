module

public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning

import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm

/-!
# Orthogonal Range Projectors, Joint Gram Matrices, and Eldén's Weighted Pseudoinverse

This module develops orthogonal column-space projectors, joint Gram operators, and Eldén's
weighted Moore–Penrose pseudoinverse over star-ordered fields and `RCLike` scalar fields under
standard Lean axioms:

1. **Orthogonal column-space projector (`Matrix.rangeProj`)**: algebraic projector identities for
   `A.rangeProj = A * A.pinv` over star-ordered fields, Hermitian symmetry and positive
   semidefiniteness, duality `G.nullSpaceProj = 1 - G.rangeProj` for Hermitian `G`, and
   identification of `A.rangeProj.toEuclideanLin` with the orthogonal projection
   `(LinearMap.range A.toEuclideanLin).starProjection` along with its Euclidean range and kernel.
2. **Eldén's weighted pseudoinverse (`Matrix.weightedPinv`) and joint Gram matrix
   (`Matrix.jointGram`)**: closed-form matrix algebra of
   `K.weightedPinv L = (1 - (L * K.nullSpaceProj).pinv * L) * K.pinv` and
   `K.jointGram L = Kᴴ * K + Lᴴ * L`, reflexive `{1,2}`- and least-squares `{1,3}`-inverse
   properties, right-absorption of `(K.jointGram L).rangeProj` by `K` and `L`, joint-Gram
   null-space orthogonality `K.nullSpaceProj * K.jointGram L * K.weightedPinv L = 0`, Hermitian
   symmetry of `K.jointGram L * K.weightedPinv L * K`, and the Euclidean subspace identities
   `ker(Kᴴ K + Lᴴ L) = ker K ⊓ ker L`, `range(Kᴴ K + Lᴴ L) = (ker K ⊓ ker L)ᗮ`, and
   `range (K.weightedPinv L) ≤ range (K.jointGram L)`.
3. **Concrete `Fin 2` separation witnesses**: explicit `2 × 2` matrices witnessing strict
   separation `K.weightedPinv L ≠ K.pinv` over any star-ordered field and nonzero `K, L` over
   `[RCLike 𝕜]` whose joint Gram operator has a nontrivial kernel.

## Main declarations

- `Matrix.rangeProj`, `Matrix.toEuclideanLin_rangeProj_eq_starProjection_range`,
  `Matrix.range_toEuclideanLin_rangeProj`, `Matrix.ker_toEuclideanLin_rangeProj`: orthogonal
  column-space projector `A * A.pinv` and its Euclidean `starProjection`, range, and kernel.
- `Matrix.weightedPinv`, `Matrix.mul_weightedPinv`, `Matrix.mul_weightedPinv_mul_self`,
  `Matrix.weightedPinv_mul_mul_weightedPinv`, `Matrix.isReflexiveInverse_weightedPinv`,
  `Matrix.isLeastSquaresInverse_weightedPinv`: Eldén's weighted pseudoinverse and generalized
  inverse identities.
- `Matrix.jointGram`, `Matrix.mul_rangeProj_jointGram_left`,
  `Matrix.mul_rangeProj_jointGram_right`, `Matrix.rangeProj_jointGram_mul_weightedPinv`,
  `Matrix.nullSpaceProj_mul_jointGram_mul_weightedPinv`,
  `Matrix.isHermitian_jointGram_mul_weightedPinv_mul`, `Matrix.ker_toEuclideanLin_jointGram`,
  `Matrix.range_toEuclideanLin_jointGram`, `Matrix.range_toEuclideanLin_weightedPinv_le`: joint
  Gram matrix algebra and Euclidean subspace calculus.
- `Matrix.exists_weightedPinv_ne_pinv_fin_two`, `Matrix.exists_ker_jointGram_ne_bot_fin_two`:
  concrete `Fin 2` separation and joint-kernel witnesses.

## References

* Haibo Li, *Krylov iterative methods for linear least squares problems with linear equality
  constraints*, arXiv:2501.01655 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Orthogonal Column-Space Projector (`Matrix.rangeProj`) -/

section RangeProjAlgebra

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- The *orthogonal range projector* `A.rangeProj = A * A.pinv : Matrix m m R` onto the column
space of a rectangular matrix `A : Matrix m n R` over a star-ordered field `R`. -/
noncomputable def rangeProj (A : Matrix m n R) : Matrix m m R := A * A.pinv

/-- Definitional expansion of `Matrix.rangeProj`. -/
theorem rangeProj_def (A : Matrix m n R) : A.rangeProj = A * A.pinv := by rfl

/-- The range projector of the zero matrix is zero. -/
@[simp, grind =] theorem rangeProj_zero : (0 : Matrix m n R).rangeProj = 0 := by
  simp [rangeProj_def]

/-- `A.rangeProj` is Hermitian. -/
@[simp] theorem isHermitian_rangeProj (A : Matrix m n R) : A.rangeProj.IsHermitian :=
  isHermitian_mul_pinv A

/-- Conjugate-transpose invariance `(A.rangeProj)ᴴ = A.rangeProj`. -/
@[simp, grind =] theorem conjTranspose_rangeProj (A : Matrix m n R) :
    A.rangeProjᴴ = A.rangeProj := (isHermitian_rangeProj A).eq

/-- Idempotence of `Matrix.rangeProj`: `A.rangeProj * A.rangeProj = A.rangeProj`. -/
@[simp, grind =] theorem rangeProj_mul_self (A : Matrix m n R) :
    A.rangeProj * A.rangeProj = A.rangeProj := by
  rw [rangeProj_def, ← Matrix.mul_assoc, mul_pinv_mul_self]

/-- `A.rangeProj` acts as the identity on the columns of `A`: `A.rangeProj * A = A`. -/
@[simp, grind =] theorem rangeProj_mul_eq_self (A : Matrix m n R) : A.rangeProj * A = A :=
  mul_pinv_mul_self A

/-- Right-absorption of `A.rangeProj` by `Aᴴ`: `Aᴴ * A.rangeProj = Aᴴ`. -/
@[simp, grind =] theorem conjTranspose_mul_rangeProj (A : Matrix m n R) :
    Aᴴ * A.rangeProj = Aᴴ := by
  calc Aᴴ * A.rangeProj = Aᴴ * A.rangeProjᴴ := by rw [conjTranspose_rangeProj]
    _ = (A.rangeProj * A)ᴴ := (conjTranspose_mul A.rangeProj A).symm
    _ = Aᴴ := by rw [rangeProj_mul_eq_self]

/-- Right-absorption of `A.rangeProj` by `A.pinv`: `A.pinv * A.rangeProj = A.pinv`. -/
@[simp, grind =] theorem mul_pinv_rangeProj (A : Matrix m n R) :
    A.pinv * A.rangeProj = A.pinv := by
  rw [rangeProj_def, ← Matrix.mul_assoc, pinv_mul_self_mul_pinv]

/-- `A.rangeProj` is positive semidefinite. -/
theorem posSemidef_rangeProj (A : Matrix m n R) : A.rangeProj.PosSemidef := by
  have h : A.rangeProj = A.rangeProjᴴ * A.rangeProj := by
    rw [conjTranspose_rangeProj, rangeProj_mul_self]
  rw [h]; exact posSemidef_conjTranspose_mul_self A.rangeProj

end RangeProjAlgebra

section RangeProjSquare

variable {R m : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m]

/-- The range projector of the identity matrix is the identity. -/
@[simp, grind =] theorem rangeProj_one [DecidableEq m] : (1 : Matrix m m R).rangeProj = 1 := by
  simp [rangeProj_def]

/-- The Moore–Penrose pseudoinverse of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.isHermitian_pinv {G : Matrix m m R} (hG : G.IsHermitian) :
    G.pinv.IsHermitian := by rw [IsHermitian, ← pinv_conjTranspose, hG.eq]

/-- For a Hermitian matrix `G`, `G.pinv * G = G.rangeProj`. -/
theorem IsHermitian.pinv_mul_eq_rangeProj {G : Matrix m m R} (hG : G.IsHermitian) :
    G.pinv * G = G.rangeProj := by
  calc G.pinv * G = (G.pinv * G)ᴴ := (isHermitian_pinv_mul G).eq.symm
    _ = Gᴴ * G.pinvᴴ := conjTranspose_mul G.pinv G
    _ = G * G.pinv := by rw [hG.eq, hG.isHermitian_pinv.eq]
    _ = G.rangeProj := (rangeProj_def G).symm

/-- For a Hermitian matrix `G`, `G.nullSpaceProj = 1 - G.rangeProj`. -/
theorem IsHermitian.nullSpaceProj_eq_one_sub_rangeProj [DecidableEq m] {G : Matrix m m R}
    (hG : G.IsHermitian) : G.nullSpaceProj = 1 - G.rangeProj := by
  rw [nullSpaceProj_def, hG.pinv_mul_eq_rangeProj]

end RangeProjSquare

section RangeProjEuclidean

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Over `[RCLike 𝕜]`, `A.rangeProj.toEuclideanLin` coincides with the orthogonal projection onto
`LinearMap.range A.toEuclideanLin`. -/
theorem toEuclideanLin_rangeProj_eq_starProjection_range (A : Matrix m n 𝕜) :
    A.rangeProj.toEuclideanLin =
      (LinearMap.range A.toEuclideanLin).starProjection.toLinearMap := by
  refine LinearMap.ext fun y ↦ ?_
  have hmem : A.rangeProj.toEuclideanLin y ∈ LinearMap.range A.toEuclideanLin := by
    refine ⟨A.pinv.toEuclideanLin y, ?_⟩
    rw [rangeProj_def, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  have horth : (1 - A.rangeProj).toEuclideanLin y ∈ (LinearMap.range A.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨x, rfl⟩
    have hA : Aᴴ * (1 - A.rangeProj) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, conjTranspose_mul_rangeProj, sub_self]
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hA, map_zero,
      LinearMap.zero_apply, inner_zero_right]
  have hsplit : y = A.rangeProj.toEuclideanLin y + (1 - A.rangeProj).toEuclideanLin y := by
    rw [← LinearMap.add_apply, ← map_add, add_sub_cancel, toEuclideanLin, toLpLin_one,
      LinearMap.id_apply]
  have hproj : (LinearMap.range A.toEuclideanLin).starProjection y =
      A.rangeProj.toEuclideanLin y := by
    conv_lhs => rw [hsplit]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem,
      (Submodule.starProjection_apply_eq_zero_iff _).mpr horth, add_zero]
  simpa only [ContinuousLinearMap.coe_coe] using hproj.symm

/-- The Euclidean range of `A.rangeProj` equals the Euclidean range of `A`. -/
@[simp, grind =] theorem range_toEuclideanLin_rangeProj (A : Matrix m n 𝕜) :
    LinearMap.range A.rangeProj.toEuclideanLin = LinearMap.range A.toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    refine ⟨A.pinv.toEuclideanLin y, ?_⟩
    rw [rangeProj_def, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  · rintro _ ⟨x, rfl⟩
    refine ⟨A.toEuclideanLin x, ?_⟩
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, ← toEuclideanLin, rangeProj_mul_eq_self]

/-- The Euclidean kernel of `A.rangeProj` is the orthogonal complement of `range A`. -/
theorem ker_toEuclideanLin_rangeProj (A : Matrix m n 𝕜) :
    LinearMap.ker A.rangeProj.toEuclideanLin = (LinearMap.range A.toEuclideanLin)ᗮ := by
  ext y
  rw [LinearMap.mem_ker, toEuclideanLin_rangeProj_eq_starProjection_range,
    ContinuousLinearMap.coe_coe, Submodule.starProjection_apply_eq_zero_iff]

end RangeProjEuclidean

/-! ### 2. Eldén's Weighted Pseudoinverse and Joint Gram Matrix -/

section WeightedPinvAlgebra

variable {R m n p : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]

/-- **Eldén's weighted pseudoinverse**
`K.weightedPinv L = (1 - (L * K.nullSpaceProj).pinv * L) * K.pinv` of `K : Matrix m n R` with
seminorm weight `L : Matrix p n R` over a star-ordered field `R`. -/
noncomputable def weightedPinv (K : Matrix m n R) (L : Matrix p n R) : Matrix n m R :=
  (1 - (L * K.nullSpaceProj).pinv * L) * K.pinv

/-- Definitional expansion of `Matrix.weightedPinv`. -/
theorem weightedPinv_def (K : Matrix m n R) (L : Matrix p n R) :
    K.weightedPinv L = (1 - (L * K.nullSpaceProj).pinv * L) * K.pinv := by rfl

/-- The weighted pseudoinverse of the zero matrix is zero for any weight `L`. -/
@[simp, grind =] theorem weightedPinv_zero_left (L : Matrix p n R) :
    (0 : Matrix m n R).weightedPinv L = 0 := by simp [weightedPinv_def]

/-- With zero weight `L = 0`, Eldén's weighted pseudoinverse reduces to `K.pinv`. -/
@[simp, grind =] theorem weightedPinv_zero_right (K : Matrix m n R) :
    K.weightedPinv (0 : Matrix p n R) = K.pinv := by simp [weightedPinv_def]

private lemma mul_pinv_mul_nullSpaceProj_eq_zero (K : Matrix m n R) (L : Matrix p n R) :
    K * (L * K.nullSpaceProj).pinv = 0 :=
  mul_pinv_eq_zero_of_mul_conjTranspose_eq_zero (mul_conjTranspose_mul_nullSpaceProj K L)

private lemma nullSpaceProj_mul_pinv_mul_nullSpaceProj (K : Matrix m n R) (L : Matrix p n R) :
    K.nullSpaceProj * (L * K.nullSpaceProj).pinv = (L * K.nullSpaceProj).pinv := by
  conv_lhs => enter [1]; rw [nullSpaceProj_def]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, mul_pinv_mul_nullSpaceProj_eq_zero,
    Matrix.mul_zero, sub_zero]

/-- Left-multiplying `K.weightedPinv L` by `K` recovers `K * K.pinv`. -/
@[simp, grind =] theorem mul_weightedPinv (K : Matrix m n R) (L : Matrix p n R) :
    K * K.weightedPinv L = K * K.pinv := by
  calc K * K.weightedPinv L
      = (K - (K * (L * K.nullSpaceProj).pinv) * L) * K.pinv := by
          rw [weightedPinv_def, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
            Matrix.mul_assoc K]
    _ = K * K.pinv := by rw [mul_pinv_mul_nullSpaceProj_eq_zero, Matrix.zero_mul, sub_zero]

/-- Left-multiplying `K.weightedPinv L` by `K` yields the column-space projector `K.rangeProj`. -/
theorem mul_weightedPinv_eq_rangeProj (K : Matrix m n R) (L : Matrix p n R) :
    K * K.weightedPinv L = K.rangeProj := by
  rw [mul_weightedPinv, ← rangeProj_def]

/-- First Penrose equation for `K.weightedPinv L`: `K * K.weightedPinv L * K = K`. -/
@[grind =] theorem mul_weightedPinv_mul_self (K : Matrix m n R) (L : Matrix p n R) :
    K * K.weightedPinv L * K = K := by rw [mul_weightedPinv, mul_pinv_mul_self]

/-- Second Penrose equation for `K.weightedPinv L`:
`K.weightedPinv L * K * K.weightedPinv L = K.weightedPinv L`. -/
@[simp, grind =] theorem weightedPinv_mul_mul_weightedPinv (K : Matrix m n R)
    (L : Matrix p n R) :
    K.weightedPinv L * K * K.weightedPinv L = K.weightedPinv L := by
  calc K.weightedPinv L * K * K.weightedPinv L
      = K.weightedPinv L * (K * K.weightedPinv L) := by rw [Matrix.mul_assoc]
    _ = (1 - (L * K.nullSpaceProj).pinv * L) * (K.pinv * K * K.pinv) := by
          rw [mul_weightedPinv, weightedPinv_def]; simp only [Matrix.mul_assoc]
    _ = K.weightedPinv L := by rw [pinv_mul_self_mul_pinv, ← weightedPinv_def]

/-- `K.weightedPinv L` is a reflexive `{1,2}`-inverse of `K`. -/
theorem isReflexiveInverse_weightedPinv (K : Matrix m n R) (L : Matrix p n R) :
    IsReflexiveInverse K (K.weightedPinv L) :=
  ⟨mul_weightedPinv_mul_self K L, weightedPinv_mul_mul_weightedPinv K L⟩

/-- `K.weightedPinv L` is a least-squares `{1,3}`-inverse of `K`. -/
theorem isLeastSquaresInverse_weightedPinv (K : Matrix m n R) (L : Matrix p n R) :
    IsLeastSquaresInverse K (K.weightedPinv L) :=
  ⟨mul_weightedPinv_mul_self K L, by rw [mul_weightedPinv]; exact isHermitian_mul_pinv K⟩

end WeightedPinvAlgebra

section JointGramDefs

/-- The *joint Gram matrix* `K.jointGram L = Kᴴ * K + Lᴴ * L : Matrix n n R` of `K : Matrix m n R`
and `L : Matrix p n R`. -/
def jointGram {m n p R : Type*} [Fintype m] [Fintype p] [AddCommMonoid R] [Mul R] [Star R]
    (K : Matrix m n R) (L : Matrix p n R) : Matrix n n R := Kᴴ * K + Lᴴ * L

/-- Definitional expansion of `Matrix.jointGram`. -/
theorem jointGram_def {m n p R : Type*} [Fintype m] [Fintype p] [AddCommMonoid R] [Mul R] [Star R]
    (K : Matrix m n R) (L : Matrix p n R) : K.jointGram L = Kᴴ * K + Lᴴ * L := by rfl

/-- Symmetry in the two matrix arguments: `K.jointGram L = L.jointGram K`. -/
theorem jointGram_comm {m n p R : Type*} [Fintype m] [Fintype p] [AddCommMonoid R] [Mul R]
    [Star R] (K : Matrix m n R) (L : Matrix p n R) : K.jointGram L = L.jointGram K :=
  add_comm _ _

/-- With zero primary matrix `K = 0`, `(0 : Matrix m n R).jointGram L = Lᴴ * L`. -/
@[simp, grind =] theorem jointGram_zero_left {m n p R : Type*} [Fintype m] [Fintype p]
    [NonUnitalSemiring R] [StarRing R] (L : Matrix p n R) :
    (0 : Matrix m n R).jointGram L = Lᴴ * L := by
  simp [jointGram_def]

/-- With zero weight `L = 0`, `K.jointGram (0 : Matrix p n R) = Kᴴ * K`. -/
@[simp, grind =] theorem jointGram_zero_right {m n p R : Type*} [Fintype m] [Fintype p]
    [NonUnitalSemiring R] [StarRing R] (K : Matrix m n R) :
    K.jointGram (0 : Matrix p n R) = Kᴴ * K := by
  simp [jointGram_def]

/-- `K.jointGram L` is Hermitian over any non-unital star-semiring. -/
@[simp] theorem isHermitian_jointGram {m n p R : Type*} [Fintype m] [Fintype p]
    [NonUnitalSemiring R] [StarRing R] (K : Matrix m n R) (L : Matrix p n R) :
    (K.jointGram L).IsHermitian :=
  (isHermitian_conjTranspose_mul_self K).add (isHermitian_conjTranspose_mul_self L)

/-- Conjugate-transpose invariance `(K.jointGram L)ᴴ = K.jointGram L`. -/
@[simp, grind =] theorem conjTranspose_jointGram {m n p R : Type*} [Fintype m] [Fintype p]
    [NonUnitalSemiring R] [StarRing R] (K : Matrix m n R) (L : Matrix p n R) :
    (K.jointGram L)ᴴ = K.jointGram L := (isHermitian_jointGram K L).eq

/-- `K.jointGram L` equals `(fromRows K L)ᴴ * fromRows K L`. -/
theorem conjTranspose_fromRows_mul_self {m n p R : Type*} [Fintype m] [Fintype p]
    [AddCommMonoid R] [Mul R] [Star R] (K : Matrix m n R) (L : Matrix p n R) :
    (fromRows K L)ᴴ * fromRows K L = K.jointGram L := by
  ext i j
  simp [jointGram_def, Matrix.mul_apply, Fintype.sum_sum_type]

/-- Over a star-ordered ring `R`, `K.jointGram L` is positive semidefinite. -/
theorem posSemidef_jointGram {m n p R : Type*} [Fintype m] [Finite n] [Fintype p] [Ring R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] (K : Matrix m n R) (L : Matrix p n R) :
    (K.jointGram L).PosSemidef :=
  (posSemidef_conjTranspose_mul_self K).add (posSemidef_conjTranspose_mul_self L)

end JointGramDefs

section JointGramStarOrdered

variable {R m n p : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype p]

private lemma fromRows_mul_rangeProj_jointGram (K : Matrix m n R) (L : Matrix p n R) :
    fromRows K L * (K.jointGram L).rangeProj = fromRows K L := by
  have h := conjTranspose_mul_self_mul_pinv_mul_conjTranspose (fromRows K L)
  rw [conjTranspose_fromRows_mul_self, ← rangeProj_def] at h
  simpa only [conjTranspose_mul, conjTranspose_rangeProj, conjTranspose_conjTranspose] using
    congrArg conjTranspose h

/-- Right-absorption of `(K.jointGram L).rangeProj` by `K`:
`K * (K.jointGram L).rangeProj = K`. -/
@[simp, grind =] theorem mul_rangeProj_jointGram_left (K : Matrix m n R) (L : Matrix p n R) :
    K * (K.jointGram L).rangeProj = K := by
  have h := fromRows_mul_rangeProj_jointGram K L
  rw [fromRows_mul] at h
  ext i j; exact congrFun (congrArg (fun M ↦ M (Sum.inl i)) h) j

/-- Right-absorption of `(K.jointGram L).rangeProj` by `L`:
`L * (K.jointGram L).rangeProj = L`. -/
@[simp, grind =] theorem mul_rangeProj_jointGram_right (K : Matrix m n R) (L : Matrix p n R) :
    L * (K.jointGram L).rangeProj = L := by
  have h := fromRows_mul_rangeProj_jointGram K L
  rw [fromRows_mul] at h
  ext i j; exact congrFun (congrArg (fun M ↦ M (Sum.inr i)) h) j

/-- Left-absorption `(K.jointGram L).rangeProj * Kᴴ = Kᴴ`. -/
@[simp, grind =] theorem rangeProj_jointGram_mul_conjTranspose_left (K : Matrix m n R)
    (L : Matrix p n R) : (K.jointGram L).rangeProj * Kᴴ = Kᴴ := by
  simpa only [conjTranspose_mul, conjTranspose_rangeProj] using
    congrArg conjTranspose (mul_rangeProj_jointGram_left K L)

/-- Left-absorption `(K.jointGram L).rangeProj * Lᴴ = Lᴴ`. -/
@[simp, grind =] theorem rangeProj_jointGram_mul_conjTranspose_right (K : Matrix m n R)
    (L : Matrix p n R) : (K.jointGram L).rangeProj * Lᴴ = Lᴴ := by
  simpa only [conjTranspose_mul, conjTranspose_rangeProj] using
    congrArg conjTranspose (mul_rangeProj_jointGram_right K L)

variable [DecidableEq n]

/-- Every column of `K.weightedPinv L` is fixed by `(K.jointGram L).rangeProj`:
`(K.jointGram L).rangeProj * K.weightedPinv L = K.weightedPinv L`. -/
@[simp, grind =] theorem rangeProj_jointGram_mul_weightedPinv (K : Matrix m n R)
    (L : Matrix p n R) : (K.jointGram L).rangeProj * K.weightedPinv L = K.weightedPinv L := by
  set G := K.jointGram L
  have hGK : G.nullSpaceProj * Kᴴ = 0 := by
    rw [(isHermitian_jointGram K L).nullSpaceProj_eq_one_sub_rangeProj, Matrix.sub_mul,
      Matrix.one_mul, rangeProj_jointGram_mul_conjTranspose_left, sub_self]
  have hGL : G.nullSpaceProj * Lᴴ = 0 := by
    rw [(isHermitian_jointGram K L).nullSpaceProj_eq_one_sub_rangeProj, Matrix.sub_mul,
      Matrix.one_mul, rangeProj_jointGram_mul_conjTranspose_right, sub_self]
  have hGKpinv : G.nullSpaceProj * K.pinv = 0 :=
    mul_pinv_eq_zero_of_mul_conjTranspose_eq_zero hGK
  have hGKP : G.nullSpaceProj * K.nullSpaceProj = G.nullSpaceProj := by
    rw [nullSpaceProj_def K, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hGKpinv,
      Matrix.zero_mul, sub_zero]
  have hGB : G.nullSpaceProj * (L * K.nullSpaceProj)ᴴ = 0 := by
    rw [conjTranspose_mul, conjTranspose_nullSpaceProj, ← Matrix.mul_assoc, hGKP, hGL]
  have hGBpinv : G.nullSpaceProj * (L * K.nullSpaceProj).pinv = 0 :=
    mul_pinv_eq_zero_of_mul_conjTranspose_eq_zero hGB
  have hGW : G.nullSpaceProj * K.weightedPinv L = 0 := by
    rw [weightedPinv_def, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc G.nullSpaceProj, hGBpinv, Matrix.zero_mul, sub_zero, hGKpinv]
  rw [(isHermitian_jointGram K L).nullSpaceProj_eq_one_sub_rangeProj, Matrix.sub_mul,
    Matrix.one_mul, sub_eq_zero] at hGW
  exact hGW.symm

/-- Joint-Gram null-space orthogonality identity for Eldén's weighted pseudoinverse:
`K.nullSpaceProj * K.jointGram L * K.weightedPinv L = 0`. -/
@[simp, grind =] theorem nullSpaceProj_mul_jointGram_mul_weightedPinv (K : Matrix m n R)
    (L : Matrix p n R) : K.nullSpaceProj * K.jointGram L * K.weightedPinv L = 0 := by
  set B := L * K.nullSpaceProj
  have hLB : L * B.pinv = B * B.pinv := by
    conv_lhs => rw [← nullSpaceProj_mul_pinv_mul_nullSpaceProj K L]
    rw [← Matrix.mul_assoc]
  have hBLB : Bᴴ * L * B.pinv = Bᴴ := by
    rw [Matrix.mul_assoc, hLB, ← Matrix.mul_assoc, conjTranspose_mul_self_mul_pinv]
  have hBLW : Bᴴ * L * K.weightedPinv L = 0 := by
    calc Bᴴ * L * K.weightedPinv L
        = (Bᴴ * L - (Bᴴ * L * B.pinv) * L) * K.pinv := by
            rw [weightedPinv_def, ← Matrix.mul_assoc (Bᴴ * L), Matrix.mul_sub, Matrix.mul_one,
              Matrix.mul_assoc (Bᴴ * L) B.pinv L]
      _ = 0 := by rw [hBLB, sub_self, Matrix.zero_mul]
  have hPB : K.nullSpaceProj * Lᴴ = Bᴴ := by
    dsimp [B]; rw [conjTranspose_mul, conjTranspose_nullSpaceProj]
  calc K.nullSpaceProj * K.jointGram L * K.weightedPinv L
      = (K.nullSpaceProj * Kᴴ) * K * K.weightedPinv L +
          (K.nullSpaceProj * Lᴴ) * L * K.weightedPinv L := by
          rw [jointGram_def, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc,
            ← Matrix.mul_assoc]
    _ = 0 := by
          rw [nullSpaceProj_mul_conjTranspose, Matrix.zero_mul, Matrix.zero_mul, zero_add, hPB,
            hBLW]

/-- The matrix `K.jointGram L * K.weightedPinv L * K` is Hermitian. -/
theorem isHermitian_jointGram_mul_weightedPinv_mul (K : Matrix m n R) (L : Matrix p n R) :
    (K.jointGram L * K.weightedPinv L * K).IsHermitian := by
  set W := K.weightedPinv L
  set G := K.jointGram L
  have hKWK : K * (1 - W * K) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_weightedPinv_mul_self, sub_self]
  have hP : K.nullSpaceProj * (1 - W * K) = 1 - W * K := by
    rw [nullSpaceProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hKWK,
      Matrix.mul_zero, sub_zero]
  have hPh : (1 - W * K)ᴴ * K.nullSpaceProj = (1 - W * K)ᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_nullSpaceProj] using congrArg conjTranspose hP
  have hzero : (1 - W * K)ᴴ * (G * W * K) = 0 := by
    calc (1 - W * K)ᴴ * (G * W * K)
        = ((1 - W * K)ᴴ * K.nullSpaceProj) * (G * W * K) := by rw [hPh]
      _ = (1 - W * K)ᴴ * (K.nullSpaceProj * G * W) * K := by simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [nullSpaceProj_mul_jointGram_mul_weightedPinv, Matrix.mul_zero, Matrix.zero_mul]
  rw [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hzero
  have hassoc : (W * K)ᴴ * (G * W * K) = (W * K)ᴴ * G * (W * K) := by
    simp only [Matrix.mul_assoc]
  rw [hzero, hassoc]
  exact isHermitian_conjTranspose_mul_mul (W * K) (isHermitian_jointGram K L)

end JointGramStarOrdered

section JointGramEuclidean

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]

/-- Sesquilinear expansion of the joint Gram operator on `EuclideanSpace 𝕜 n`:
`⟪(K.jointGram L).toEuclideanLin x, y⟫_𝕜 = ⟪K x, K y⟫_𝕜 + ⟪L x, L y⟫_𝕜`. -/
theorem inner_jointGram_toEuclideanLin_left (K : Matrix m n 𝕜) (L : Matrix p n 𝕜)
    (x y : EuclideanSpace 𝕜 n) :
    ⟪(K.jointGram L).toEuclideanLin x, y⟫_𝕜 =
      ⟪K.toEuclideanLin x, K.toEuclideanLin y⟫_𝕜 +
        ⟪L.toEuclideanLin x, L.toEuclideanLin y⟫_𝕜 := by
  classical
  rw [jointGram_def, map_add, LinearMap.add_apply, inner_add_left]
  congr 1
  · rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, ← toEuclideanLin,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  · rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, ← toEuclideanLin,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- Quadratic-form identity for `K.jointGram L`:
`RCLike.re ⟪(K.jointGram L).toEuclideanLin x, x⟫_𝕜 = ‖K x‖ ^ 2 + ‖L x‖ ^ 2`. -/
theorem re_inner_jointGram_toEuclideanLin_self (K : Matrix m n 𝕜) (L : Matrix p n 𝕜)
    (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪(K.jointGram L).toEuclideanLin x, x⟫_𝕜 =
      ‖K.toEuclideanLin x‖ ^ 2 + ‖L.toEuclideanLin x‖ ^ 2 := by
  rw [inner_jointGram_toEuclideanLin_left, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq]

/-- The Euclidean kernel of `K.jointGram L` is the intersection of the kernels of `K` and `L`. -/
theorem ker_toEuclideanLin_jointGram (K : Matrix m n 𝕜) (L : Matrix p n 𝕜) :
    LinearMap.ker (K.jointGram L).toEuclideanLin =
      LinearMap.ker K.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin := by
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_inf]
  refine ⟨fun hx ↦ ?_, fun ⟨hK, hL⟩ ↦ ?_⟩
  · have hre := re_inner_jointGram_toEuclideanLin_self K L x
    rw [hx, inner_zero_left, map_zero] at hre
    have h1 : 0 ≤ ‖K.toEuclideanLin x‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖L.toEuclideanLin x‖ ^ 2 := sq_nonneg _
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)),
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩
  · refine ext_inner_right 𝕜 fun y ↦ ?_
    rw [inner_jointGram_toEuclideanLin_left, hK, hL, inner_zero_left, inner_zero_left, add_zero,
      inner_zero_left]

/-- The Euclidean range of `K.jointGram L` is the orthogonal complement of `ker K ⊓ ker L`. -/
theorem range_toEuclideanLin_jointGram (K : Matrix m n 𝕜) (L : Matrix p n 𝕜) :
    LinearMap.range (K.jointGram L).toEuclideanLin =
      (LinearMap.ker K.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin)ᗮ := by
  have hadj : (K.jointGram L).toEuclideanLin.adjoint = (K.jointGram L).toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_jointGram]
  rw [← ker_toEuclideanLin_jointGram, LinearMap.orthogonal_ker, hadj]

/-- The Euclidean range of `K.weightedPinv L` is contained in the Euclidean range of
`K.jointGram L`. -/
theorem range_toEuclideanLin_weightedPinv_le [DecidableEq m] (K : Matrix m n 𝕜)
    (L : Matrix p n 𝕜) :
    LinearMap.range (K.weightedPinv L).toEuclideanLin ≤
      LinearMap.range (K.jointGram L).toEuclideanLin := by
  rintro _ ⟨g, rfl⟩
  refine ⟨((K.jointGram L).pinv * K.weightedPinv L).toEuclideanLin g, ?_⟩
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, ← toEuclideanLin, ← Matrix.mul_assoc,
    ← rangeProj_def, rangeProj_jointGram_mul_weightedPinv]

end JointGramEuclidean

/-! ### 3. Concrete `Fin 2` Separation Witnesses -/

section FinTwoWitnesses

private lemma pinv_fin_two_upper_unit {R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] :
    (Matrix.of ![![(0 : R), 1], ![0, 0]]).pinv = Matrix.of ![![(0 : R), 0], ![1, 0]] := by
  let E : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 1], ![0, 0]]
  let F : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 0], ![1, 0]]
  have hEF : E * F = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, F, Matrix.mul_apply, Fin.sum_univ_two]
  have hFE : F * E = Matrix.of ![![0, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, F, Matrix.mul_apply, Fin.sum_univ_two]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hEF]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.mul_assoc, hEF]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hEF]; refine IsHermitian.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp
  · rw [hFE]; refine IsHermitian.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp

private lemma weightedPinv_fin_two_proj_upper {R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] :
    (Matrix.of ![![(1 : R), 0], ![0, 0]]).weightedPinv (Matrix.of ![![(1 : R), 1], ![0, 0]]) =
      Matrix.of ![![(1 : R), 0], ![-1, 0]] := by
  let K : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 0], ![0, 0]]
  let L : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![1, 1], ![0, 0]]
  have hKpinv : K.pinv = K := pinv_fin_two_proj
  have hKP : K.nullSpaceProj = Matrix.of ![![0, 0], ![0, 1]] := by
    rw [nullSpaceProj_def, hKpinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hLK : L * K.nullSpaceProj = Matrix.of ![![0, 1], ![0, 0]] := by
    rw [hKP]
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  rw [show Matrix.of ![![(1 : R), 0], ![0, 0]] = K from rfl,
    show Matrix.of ![![(1 : R), 1], ![0, 0]] = L from rfl,
    weightedPinv_def, hLK, pinv_fin_two_upper_unit, hKpinv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [K, L, Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete `Fin 2` separation witness: over any star-ordered field `R`, there exist `2 × 2`
matrices `K` and `L` such that Eldén's weighted pseudoinverse `K.weightedPinv L` differs strictly
from the unweighted Moore–Penrose pseudoinverse `K.pinv`. -/
theorem exists_weightedPinv_ne_pinv_fin_two {R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] :
    ∃ K L : Matrix (Fin 2) (Fin 2) R, K.weightedPinv L ≠ K.pinv := by
  refine ⟨Matrix.of ![![1, 0], ![0, 0]], Matrix.of ![![1, 1], ![0, 0]], ?_⟩
  rw [weightedPinv_fin_two_proj_upper, pinv_fin_two_proj]
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 1 0) h
  simp at h10

/-- Concrete `Fin 2` witness of nonzero `2 × 2` matrices `K, L` over `[RCLike 𝕜]` whose joint Gram
operator has a nontrivial kernel `LinearMap.ker (K.jointGram L).toEuclideanLin ≠ ⊥`. -/
theorem exists_ker_jointGram_ne_bot_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    ∃ K L : Matrix (Fin 2) (Fin 2) 𝕜,
      K ≠ 0 ∧ L ≠ 0 ∧ LinearMap.ker (K.jointGram L).toEuclideanLin ≠ ⊥ := by
  let K : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 0], ![0, 0]]
  let L : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 0], ![1, 0]]
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![0, 1]
  refine ⟨K, L,
    fun hK ↦ by simpa [K] using congrArg (fun M ↦ M 0 0) hK,
    fun hL ↦ by simpa [L] using congrArg (fun M ↦ M 1 0) hL, ?_⟩
  intro hbot
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    simpa [e₁] using congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v 1) h
  have hKe : K.toEuclideanLin e₁ = 0 := by
    ext i; fin_cases i <;> simp [K, e₁, toLpLin_apply]
  have hLe : L.toEuclideanLin e₁ = 0 := by
    ext i; fin_cases i <;> simp [L, e₁, toLpLin_apply]
  have hmem : e₁ ∈ LinearMap.ker (K.jointGram L).toEuclideanLin := by
    rw [ker_toEuclideanLin_jointGram]
    exact ⟨LinearMap.mem_ker.mpr hKe, LinearMap.mem_ker.mpr hLe⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact he₁_ne hmem

end FinTwoWitnesses

end Matrix
