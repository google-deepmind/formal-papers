module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Frame-Induced Sub-Riemannian Metrics and Horizontal Inner Products

This module develops the finite-dimensional linear-algebraic theory of frame-induced sub-Riemannian
metrics, orthogonal-complement Riemannian metric completions, horizontal frame orthonormality, and
horizontal gradient inner-product isomorphisms over star-ordered fields `R` and over `ℝ`, built on
the Moore–Penrose pseudoinverse `Matrix.pinv` from
`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`.

Given a horizontal frame matrix `a : Matrix ι κ R` and an orthonormal complementary vertical frame
`c : Matrix ι μ R` with `aᴴ * c = 0` and `cᴴ * c = 1`, the degenerate Gram matrix `a * aᴴ` models
the sub-Riemannian cometric while `(a * aᴴ).pinv` defines the horizontal inner product and
`g = (a * aᴴ).pinv + c * cᴴ` defines its Riemannian metric completion:

1. **Hermitian pseudoinverse and idempotent rank rigidity**: Hermitian invariance
   `IsHermitian.pinv`, commutation `A * A.pinv = A.pinv * A`, the Gram factorization
   `(a * aᴴ).pinv = a.pinvᴴ * a.pinv`, unconditional positive semidefiniteness of `(a * aᴴ).pinv`,
   and the full-rank idempotent identity `E = 1`.
2. **Gram range projector and orthogonal-complement metric completion**: two-sided inverse
   identities and unit/positive-definiteness criteria for `a * aᴴ + c * cᴴ` and
   `(a * aᴴ).pinv + c * cᴴ`, together with the rank-dimension completeness theorem showing that
   full column rank of `a`, `aᴴ * c = 0`, `cᴴ * c = 1`, and
   `Fintype.card ι = Fintype.card κ + Fintype.card μ` automatically imply
   `(a * aᴴ) * (a * aᴴ).pinv + c * cᴴ = 1` and `(a * aᴴ + c * cᴴ)⁻¹ = (a * aᴴ).pinv + c * cᴴ`.
3. **Horizontal frame orthonormality**: `aᴴ * (a * aᴴ).pinv * a = 1`,
   `aᴴ * ((a * aᴴ).pinv + c * cᴴ) * a = 1`, `aᴴ * ((a * aᴴ).pinv + c * cᴴ) * c = 0`, and
   `cᴴ * ((a * aᴴ).pinv + c * cᴴ) * c = 1`, together with their real transpose specializations.
4. **Horizontal gradient inner-product isomorphism**: unconditional equality of the frame-coordinate
   inner product `(aᵀ *ᵥ u) ⬝ᵥ (aᵀ *ᵥ v)` with the horizontal-metric inner product
   `((a * aᵀ) *ᵥ u) ⬝ᵥ ((a * aᵀ).pinv *ᵥ ((a * aᵀ) *ᵥ v))` and its completed-metric form, plus
   the column expansion `(a * aᵀ) *ᵥ v = ∑ j, ((aᵀ *ᵥ v) j) • a.col j`.
5. **Square invertible recovery and concrete witnesses**: recovery `(a * aᴴ).pinv = (a * aᴴ)⁻¹`
   when `IsUnit a`, the canonical `3 × 2` Heisenberg horizontal frame `Matrix.heisenbergFrame` and
   unit normal `Matrix.heisenbergNormal`, and sharp `Fin 2` counterexamples showing necessity of
   full column rank and frame orthogonality.

## Main declarations

- `Matrix.IsHermitian.pinv`, `Matrix.IsHermitian.mul_pinv_eq_pinv_mul`:
  Hermitian invariance and commutation of `Matrix.pinv`.
- `Matrix.pinv_mul_conjTranspose_self`, `Matrix.mul_conjTranspose_mul_pinv_eq`,
  `Matrix.posSemidef_pinv_mul_conjTranspose_self`:
  pseudoinverse factorization, range projector identity, and positive semidefiniteness for Gram
  matrices `a * aᴴ`.
- `Matrix.eq_one_of_isIdempotentElem_of_rank_eq_card`:
  full-rank idempotent rigidity.
- `Matrix.inv_mul_conjTranspose_add_mul_conjTranspose`,
  `Matrix.mul_conjTranspose_mul_pinv_add_mul_conjTranspose_eq_one`,
  `Matrix.inv_mul_conjTranspose_add_of_mulVec_injective`:
  orthogonal-complement metric completion and its rank-dimension criterion over star-ordered fields.
- `Matrix.inv_mul_transpose_add_mul_transpose`,
  `Matrix.inv_mul_transpose_add_of_mulVec_injective`,
  `Matrix.posDef_mul_transpose_add_mul_transpose`,
  `Matrix.posDef_pinv_mul_transpose_add_mul_transpose`:
  real metric completion inversion and positive definiteness.
- `Matrix.conjTranspose_mul_pinv_mul_conjTranspose_mul_self`,
  `Matrix.transpose_mul_pinv_mul_transpose_mul_self`,
  `Matrix.conjTranspose_mul_frameMetric_mul_self`,
  `Matrix.conjTranspose_mul_frameMetric_mul_normal`,
  `Matrix.normal_conjTranspose_mul_frameMetric_mul_normal`:
  horizontal and vertical frame orthonormality under the horizontal and completed metrics.
- `Matrix.dotProduct_transpose_mulVec_eq_pinv`,
  `Matrix.dotProduct_mul_transpose_mulVec_frameMetric`,
  `Matrix.mul_transpose_mulVec_eq_sum_smul_col`:
  horizontal gradient inner-product isomorphism and frame-column expansion.
- `Matrix.IsUnit.pinv_mul_conjTranspose_self`, `Matrix.IsUnit.pinv_mul_transpose_self`:
  square invertible Gram recovery.
- `Matrix.heisenbergFrame`, `Matrix.heisenbergNormal`, `Matrix.heisenbergMetric_inv`,
  `Matrix.heisenbergMetric_posDef`, `Matrix.heisenbergFrame_orthonormal`,
  `Matrix.heisenbergFrame_horizontalGrad`:
  3D Heisenberg horizontal frame and metric completion witness.
- `Matrix.not_transpose_mul_pinv_mul_self_of_zero_fin_two`,
  `Matrix.exists_nonorthogonal_inv_ne_pinv_add_fin_two`:
  sharpness counterexamples on `Fin 2`.
-/

@[expose] public section

namespace Matrix

/-! ### Idempotent rank rigidity over a field -/

section IdempotentRank

variable {K ι : Type*} [Field K] [Fintype ι]

/-- Over a field `K`, a square idempotent matrix of full rank equals the identity matrix `1`. -/
theorem eq_one_of_isIdempotentElem_of_rank_eq_card [DecidableEq ι] {E : Matrix ι ι K}
    (hE : IsIdempotentElem E) (hrank : E.rank = Fintype.card ι) :
    E = 1 := by
  have hsurj : Function.Surjective E.mulVec := mulVec_surjective_iff_rank_eq_card.mpr hrank
  refine Matrix.mulVecLin_injective (LinearMap.ext fun y ↦ ?_)
  obtain ⟨x, rfl⟩ := hsurj y
  simp only [Matrix.mulVecLin_apply, mulVec_mulVec, hE.eq, Matrix.one_mul]

end IdempotentRank

/-! ### Hermitian pseudoinverses and Gram matrix identities -/

section HermitianPinv

variable {ι κ R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype ι] [Fintype κ]

/-- The Moore–Penrose pseudoinverse of a Hermitian matrix is Hermitian. -/
theorem IsHermitian.pinv {A : Matrix ι ι R} (hA : A.IsHermitian) : A.pinv.IsHermitian := by
  rw [IsHermitian, ← pinv_conjTranspose, hA.eq]

/-- A Hermitian matrix commutes with its Moore–Penrose pseudoinverse: `A * A.pinv = A.pinv * A`. -/
theorem IsHermitian.mul_pinv_eq_pinv_mul {A : Matrix ι ι R} (hA : A.IsHermitian) :
    A * A.pinv = A.pinv * A := by
  calc A * A.pinv
      = (A * A.pinv)ᴴ := (isHermitian_mul_pinv A).eq.symm
    _ = A.pinvᴴ * Aᴴ := conjTranspose_mul A A.pinv
    _ = A.pinv * A := by rw [hA.pinv.eq, hA.eq]

/-- **Gram pseudoinverse factorization**: for any matrix `a : Matrix ι κ R` over a star-ordered
field `R`, `(a * aᴴ).pinv = a.pinvᴴ * a.pinv`. -/
theorem pinv_mul_conjTranspose_self (a : Matrix ι κ R) :
    (a * aᴴ).pinv = a.pinvᴴ * a.pinv := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hAG : (a * aᴴ) * (a.pinvᴴ * a.pinv) = a * a.pinv := by
    calc (a * aᴴ) * (a.pinvᴴ * a.pinv)
        = a * (a.pinv * a)ᴴ * a.pinv := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = a * (a.pinv * a) * a.pinv := by rw [(isHermitian_pinv_mul a).eq]
      _ = (a * a.pinv * a) * a.pinv := by simp only [Matrix.mul_assoc]
      _ = a * a.pinv := by rw [mul_pinv_mul_self]
  have hGA : (a.pinvᴴ * a.pinv) * (a * aᴴ) = a * a.pinv := by
    calc (a.pinvᴴ * a.pinv) * (a * aᴴ)
        = a.pinvᴴ * (a.pinv * a) * aᴴ := by simp only [Matrix.mul_assoc]
      _ = a.pinvᴴ * (a.pinv * a)ᴴ * aᴴ := by rw [(isHermitian_pinv_mul a).eq]
      _ = a.pinvᴴ * (aᴴ * a.pinvᴴ) * aᴴ := by rw [conjTranspose_mul]
      _ = (a.pinvᴴ * aᴴ) * (a.pinvᴴ * aᴴ) := by simp only [Matrix.mul_assoc]
      _ = (a * a.pinv)ᴴ * (a * a.pinv)ᴴ := by rw [conjTranspose_mul]
      _ = (a * a.pinv) * (a * a.pinv) := by rw [(isHermitian_mul_pinv a).eq]
      _ = a * a.pinv := (isMoorePenroseInverse_pinv a).isInnerInverse.isIdempotentElem_mul_left.eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hAG, ← Matrix.mul_assoc, mul_pinv_mul_self]
  · calc (a.pinvᴴ * a.pinv) * (a * aᴴ) * (a.pinvᴴ * a.pinv)
        = (a * a.pinv) * (a.pinvᴴ * a.pinv) := by rw [hGA]
      _ = ((a * a.pinv)ᴴ * a.pinvᴴ) * a.pinv := by
            rw [(isHermitian_mul_pinv a).eq, ← Matrix.mul_assoc]
      _ = (a.pinv * (a * a.pinv))ᴴ * a.pinv := by rw [← conjTranspose_mul]
      _ = (a.pinv * a * a.pinv)ᴴ * a.pinv := by rw [Matrix.mul_assoc]
      _ = a.pinvᴴ * a.pinv := by rw [pinv_mul_self_mul_pinv]
  · rw [hAG]
    exact isHermitian_mul_pinv a
  · rw [hGA]
    exact isHermitian_mul_pinv a

/-- The range projector of the Gram matrix `a * aᴴ` coincides with the range projector `a * a.pinv`
of `a`. -/
theorem mul_conjTranspose_mul_pinv_eq (a : Matrix ι κ R) :
    (a * aᴴ) * (a * aᴴ).pinv = a * a.pinv := by
  calc (a * aᴴ) * (a * aᴴ).pinv
      = (a * aᴴ) * (a.pinvᴴ * a.pinv) := by rw [pinv_mul_conjTranspose_self]
    _ = a * (a.pinv * a)ᴴ * a.pinv := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = a * (a.pinv * a) * a.pinv := by rw [(isHermitian_pinv_mul a).eq]
    _ = (a * a.pinv * a) * a.pinv := by simp only [Matrix.mul_assoc]
    _ = a * a.pinv := by rw [mul_pinv_mul_self]

/-- The Moore–Penrose pseudoinverse `(a * aᴴ).pinv` of any Gram matrix `a * aᴴ` is positive
semidefinite. -/
theorem posSemidef_pinv_mul_conjTranspose_self (a : Matrix ι κ R) :
    (a * aᴴ).pinv.PosSemidef := by
  rw [pinv_mul_conjTranspose_self]
  exact posSemidef_conjTranspose_mul_self a.pinv

end HermitianPinv

/-! ### Gram range projector and orthogonal-complement metric completion -/

section OrthogonalityHelpers

variable {ι κ μ R : Type*} [Semiring R] [StarRing R] [Fintype ι] [Fintype κ] [Fintype μ]

private lemma gram_mul_normal_gram_eq_zero {a : Matrix ι κ R} {c : Matrix ι μ R}
    (hac : aᴴ * c = 0) :
    (a * aᴴ) * (c * cᴴ) = 0 := by
  calc (a * aᴴ) * (c * cᴴ)
      = a * (aᴴ * c) * cᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hac, Matrix.mul_zero, Matrix.zero_mul]

private lemma normal_gram_mul_gram_eq_zero {a : Matrix ι κ R} {c : Matrix ι μ R}
    (hac : aᴴ * c = 0) :
    (c * cᴴ) * (a * aᴴ) = 0 := by
  have h := congrArg conjTranspose (gram_mul_normal_gram_eq_zero hac)
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] using h

private lemma normal_gram_mul_self [DecidableEq μ] {c : Matrix ι μ R} (hc : cᴴ * c = 1) :
    (c * cᴴ) * (c * cᴴ) = c * cᴴ := by
  calc (c * cᴴ) * (c * cᴴ)
      = c * (cᴴ * c) * cᴴ := by simp only [Matrix.mul_assoc]
    _ = c * cᴴ := by rw [hc, Matrix.mul_one]

end OrthogonalityHelpers

section PinvOrthogonality

variable {ι κ μ R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype ι] [Fintype κ]

/-- If `aᴴ * c = 0`, then the Gram pseudoinverse `(a * aᴴ).pinv` annihilates `c` on the left. -/
theorem pinv_mul_conjTranspose_mul_eq_zero {a : Matrix ι κ R} {c : Matrix ι μ R}
    (hac : aᴴ * c = 0) :
    (a * aᴴ).pinv * c = 0 := by
  have hH : (a * aᴴ).IsHermitian := isHermitian_mul_conjTranspose_self a
  have hG : (a * aᴴ) * c = 0 := by
    rw [Matrix.mul_assoc, hac, Matrix.mul_zero]
  calc (a * aᴴ).pinv * c
      = ((a * aᴴ).pinv * (a * aᴴ) * (a * aᴴ).pinv) * c := by rw [pinv_mul_self_mul_pinv]
    _ = (a * aᴴ).pinv * ((a * aᴴ) * (a * aᴴ).pinv) * c := by simp only [Matrix.mul_assoc]
    _ = (a * aᴴ).pinv * ((a * aᴴ).pinv * (a * aᴴ)) * c := by rw [hH.mul_pinv_eq_pinv_mul]
    _ = ((a * aᴴ).pinv * (a * aᴴ).pinv) * ((a * aᴴ) * c) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hG, Matrix.mul_zero]

/-- If `aᴴ * c = 0`, then `cᴴ` annihilates the Gram pseudoinverse `(a * aᴴ).pinv` on the right. -/
theorem conjTranspose_mul_pinv_mul_conjTranspose_eq_zero {a : Matrix ι κ R} {c : Matrix ι μ R}
    (hac : aᴴ * c = 0) :
    cᴴ * (a * aᴴ).pinv = 0 := by
  have h := congrArg conjTranspose (pinv_mul_conjTranspose_mul_eq_zero hac)
  have hH : (a * aᴴ).pinv.IsHermitian := (isHermitian_mul_conjTranspose_self a).pinv
  simpa only [conjTranspose_mul, hH.eq, conjTranspose_zero] using h

end PinvOrthogonality

section MetricCompletion

variable {ι κ μ R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype ι] [Fintype κ] [Fintype μ]

/-- Right-inverse identity `(a * aᴴ + c * cᴴ) * ((a * aᴴ).pinv + c * cᴴ) = 1` for an
orthogonal-complement metric completion over a star-ordered field `R`. -/
theorem gramCompletion_mul_right [DecidableEq ι] [DecidableEq μ]
    {a : Matrix ι κ R} {c : Matrix ι μ R}
    (hac : aᴴ * c = 0) (hc : cᴴ * c = 1)
    (hcompl : (a * aᴴ) * (a * aᴴ).pinv + c * cᴴ = 1) :
    (a * aᴴ + c * cᴴ) * ((a * aᴴ).pinv + c * cᴴ) = 1 := by
  have h1 : (a * aᴴ) * (c * cᴴ) = 0 := gram_mul_normal_gram_eq_zero hac
  have h2 : (c * cᴴ) * (a * aᴴ).pinv = 0 := by
    rw [Matrix.mul_assoc, conjTranspose_mul_pinv_mul_conjTranspose_eq_zero hac, Matrix.mul_zero]
  have h3 : (c * cᴴ) * (c * cᴴ) = c * cᴴ := normal_gram_mul_self hc
  calc (a * aᴴ + c * cᴴ) * ((a * aᴴ).pinv + c * cᴴ)
      = (a * aᴴ) * (a * aᴴ).pinv + (a * aᴴ) * (c * cᴴ) +
          ((c * cᴴ) * (a * aᴴ).pinv + (c * cᴴ) * (c * cᴴ)) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    _ = (a * aᴴ) * (a * aᴴ).pinv + c * cᴴ := by rw [h1, h2, h3, add_zero, zero_add]
    _ = 1 := hcompl

/-- Left-inverse identity `((a * aᴴ).pinv + c * cᴴ) * (a * aᴴ + c * cᴴ) = 1` for an
orthogonal-complement metric completion over a star-ordered field `R`. -/
theorem gramCompletion_mul_left [DecidableEq ι] [DecidableEq μ]
    {a : Matrix ι κ R} {c : Matrix ι μ R}
    (hac : aᴴ * c = 0) (hc : cᴴ * c = 1)
    (hcompl : (a * aᴴ) * (a * aᴴ).pinv + c * cᴴ = 1) :
    ((a * aᴴ).pinv + c * cᴴ) * (a * aᴴ + c * cᴴ) = 1 := by
  have hH : (a * aᴴ).IsHermitian := isHermitian_mul_conjTranspose_self a
  have h1 : (a * aᴴ).pinv * (c * cᴴ) = 0 := by
    rw [← Matrix.mul_assoc, pinv_mul_conjTranspose_mul_eq_zero hac, Matrix.zero_mul]
  have h2 : (c * cᴴ) * (a * aᴴ) = 0 := normal_gram_mul_gram_eq_zero hac
  have h3 : (c * cᴴ) * (c * cᴴ) = c * cᴴ := normal_gram_mul_self hc
  calc ((a * aᴴ).pinv + c * cᴴ) * (a * aᴴ + c * cᴴ)
      = (a * aᴴ).pinv * (a * aᴴ) + (a * aᴴ).pinv * (c * cᴴ) +
          ((c * cᴴ) * (a * aᴴ) + (c * cᴴ) * (c * cᴴ)) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    _ = (a * aᴴ) * (a * aᴴ).pinv + c * cᴴ := by
          rw [← hH.mul_pinv_eq_pinv_mul, h1, h2, h3, add_zero, zero_add]
    _ = 1 := hcompl

/-- Invertibility of the completed Gram cometric `a * aᴴ + c * cᴴ`. -/
theorem isUnit_mul_conjTranspose_add_mul_conjTranspose [DecidableEq ι] [DecidableEq μ]
    {a : Matrix ι κ R} {c : Matrix ι μ R}
    (hac : aᴴ * c = 0) (hc : cᴴ * c = 1)
    (hcompl : (a * aᴴ) * (a * aᴴ).pinv + c * cᴴ = 1) :
    IsUnit (a * aᴴ + c * cᴴ) :=
  ⟨⟨a * aᴴ + c * cᴴ, (a * aᴴ).pinv + c * cᴴ,
    gramCompletion_mul_right hac hc hcompl, gramCompletion_mul_left hac hc hcompl⟩, rfl⟩

/-- Explicit inverse formula `(a * aᴴ + c * cᴴ)⁻¹ = (a * aᴴ).pinv + c * cᴴ` for an
orthogonal-complement metric completion over a star-ordered field `R`. -/
theorem inv_mul_conjTranspose_add_mul_conjTranspose [DecidableEq ι] [DecidableEq μ]
    {a : Matrix ι κ R} {c : Matrix ι μ R}
    (hac : aᴴ * c = 0) (hc : cᴴ * c = 1)
    (hcompl : (a * aᴴ) * (a * aᴴ).pinv + c * cᴴ = 1) :
    (a * aᴴ + c * cᴴ)⁻¹ = (a * aᴴ).pinv + c * cᴴ :=
  Matrix.inv_eq_right_inv (gramCompletion_mul_right hac hc hcompl)

/-- **Rank-dimension projector completeness criterion.** If `a : Matrix ι κ R` has full column
rank, `c : Matrix ι μ R` has orthonormal columns (`cᴴ * c = 1`) orthogonal to `a` (`aᴴ * c = 0`),
and `Fintype.card ι = Fintype.card κ + Fintype.card μ`, then the range projectors of `a * aᴴ` and
`c * cᴴ` sum to the identity: `(a * aᴴ) * (a * aᴴ).pinv + c * cᴴ = 1`. -/
theorem mul_conjTranspose_mul_pinv_add_mul_conjTranspose_eq_one
    [DecidableEq ι] [DecidableEq μ]
    {a : Matrix ι κ R} {c : Matrix ι μ R}
    (hac : aᴴ * c = 0) (hc : cᴴ * c = 1)
    (ha : Function.Injective a.mulVec)
    (hdim : Fintype.card ι = Fintype.card κ + Fintype.card μ) :
    (a * aᴴ) * (a * aᴴ).pinv + c * cᴴ = 1 := by
  let P : Matrix ι ι R := (a * aᴴ) * (a * aᴴ).pinv
  let Q : Matrix ι ι R := c * cᴴ
  have hP : IsIdempotentElem P :=
    (isMoorePenroseInverse_pinv (a * aᴴ)).isInnerInverse.isIdempotentElem_mul_left
  have hQ : IsIdempotentElem Q := normal_gram_mul_self hc
  have hPQ : P * Q = 0 := by
    calc P * Q
        = (a * aᴴ) * ((a * aᴴ).pinv * c) * cᴴ := by simp only [P, Q, Matrix.mul_assoc]
      _ = 0 := by rw [pinv_mul_conjTranspose_mul_eq_zero hac, Matrix.mul_zero, Matrix.zero_mul]
  have hQP : Q * P = 0 := by
    calc Q * P
        = ((c * cᴴ) * (a * aᴴ)) * (a * aᴴ).pinv := by simp only [P, Q, Matrix.mul_assoc]
      _ = 0 := by rw [normal_gram_mul_gram_eq_zero hac, Matrix.zero_mul]
  have hPQ_idem : IsIdempotentElem (P + Q) := by
    rw [IsIdempotentElem, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hP.eq, hQ.eq, hPQ, hQP,
      add_zero, zero_add]
  have hPrank : P.rank = Fintype.card κ := by
    classical
    calc P.rank
        = (a * aᴴ).rank := (isMoorePenroseInverse_pinv (a * aᴴ)).isInnerInverse.rank_mul_left
      _ = a.rank := rank_self_mul_conjTranspose a
      _ = Fintype.card κ :=
          (isUnit_conjTranspose_mul_self_iff_rank_eq_card a).mp
            ((isUnit_conjTranspose_mul_self_iff_mulVec_injective a).mpr ha)
  have hc_unit : IsUnit (cᴴ * c) := hc ▸ isUnit_one
  have hQrank : Q.rank = Fintype.card μ := by
    calc Q.rank
        = c.rank := rank_self_mul_conjTranspose c
      _ = Fintype.card μ := (isUnit_conjTranspose_mul_self_iff_rank_eq_card c).mp hc_unit
  have hrank : (P + Q).rank = Fintype.card ι := by
    rw [IsIdempotentElem.rank_add hP hQ hPQ hQP, hPrank, hQrank, hdim]
  exact eq_one_of_isIdempotentElem_of_rank_eq_card hPQ_idem hrank

/-- **Rank-dimension metric completion inverse formula** over a star-ordered field `R`: if
`aᴴ * c = 0`, `cᴴ * c = 1`, `Function.Injective a.mulVec`, and
`Fintype.card ι = Fintype.card κ + Fintype.card μ`, then
`(a * aᴴ + c * cᴴ)⁻¹ = (a * aᴴ).pinv + c * cᴴ`. -/
theorem inv_mul_conjTranspose_add_of_mulVec_injective
    [DecidableEq ι] [DecidableEq μ]
    {a : Matrix ι κ R} {c : Matrix ι μ R}
    (hac : aᴴ * c = 0) (hc : cᴴ * c = 1)
    (ha : Function.Injective a.mulVec)
    (hdim : Fintype.card ι = Fintype.card κ + Fintype.card μ) :
    (a * aᴴ + c * cᴴ)⁻¹ = (a * aᴴ).pinv + c * cᴴ :=
  inv_mul_conjTranspose_add_mul_conjTranspose hac hc
    (mul_conjTranspose_mul_pinv_add_mul_conjTranspose_eq_one hac hc ha hdim)

/-- Positive definiteness of the completed Gram cometric `a * aᴴ + c * cᴴ` over a star-ordered
field `R`. -/
theorem posDef_mul_conjTranspose_add_mul_conjTranspose [DecidableEq ι] [DecidableEq μ]
    {a : Matrix ι κ R} {c : Matrix ι μ R}
    (hac : aᴴ * c = 0) (hc : cᴴ * c = 1)
    (hcompl : (a * aᴴ) * (a * aᴴ).pinv + c * cᴴ = 1) :
    (a * aᴴ + c * cᴴ).PosDef := by
  have hpsd : (a * aᴴ + c * cᴴ).PosSemidef :=
    (posSemidef_self_mul_conjTranspose a).add (posSemidef_self_mul_conjTranspose c)
  exact hpsd.posDef_iff_isUnit.mpr
    (isUnit_mul_conjTranspose_add_mul_conjTranspose hac hc hcompl)

/-- Positive definiteness of the completed Riemannian metric `(a * aᴴ).pinv + c * cᴴ` over a
star-ordered field `R`. -/
theorem posDef_pinv_mul_conjTranspose_add_mul_conjTranspose [DecidableEq ι] [DecidableEq μ]
    {a : Matrix ι κ R} {c : Matrix ι μ R}
    (hac : aᴴ * c = 0) (hc : cᴴ * c = 1)
    (hcompl : (a * aᴴ) * (a * aᴴ).pinv + c * cᴴ = 1) :
    ((a * aᴴ).pinv + c * cᴴ).PosDef := by
  rw [← inv_mul_conjTranspose_add_mul_conjTranspose hac hc hcompl]
  exact (posDef_mul_conjTranspose_add_mul_conjTranspose hac hc hcompl).inv

end MetricCompletion

section RealMetricCompletion

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- Real metric completion inverse formula `(a * aᵀ + c * cᵀ)⁻¹ = (a * aᵀ).pinv + c * cᵀ` under
projector completeness. -/
theorem inv_mul_transpose_add_mul_transpose [DecidableEq ι] [DecidableEq μ]
    {a : Matrix ι κ ℝ} {c : Matrix ι μ ℝ}
    (hac : aᵀ * c = 0) (hc : cᵀ * c = 1)
    (hcompl : (a * aᵀ) * (a * aᵀ).pinv + c * cᵀ = 1) :
    (a * aᵀ + c * cᵀ)⁻¹ = (a * aᵀ).pinv + c * cᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    inv_mul_conjTranspose_add_mul_conjTranspose (R := ℝ)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hac)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hc)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hcompl)

/-- Real rank-dimension metric completion inverse formula: if `aᵀ * c = 0`, `cᵀ * c = 1`,
`Function.Injective a.mulVec`, and `Fintype.card ι = Fintype.card κ + Fintype.card μ`, then
`(a * aᵀ + c * cᵀ)⁻¹ = (a * aᵀ).pinv + c * cᵀ`. -/
theorem inv_mul_transpose_add_of_mulVec_injective [DecidableEq ι] [DecidableEq μ]
    {a : Matrix ι κ ℝ} {c : Matrix ι μ ℝ}
    (hac : aᵀ * c = 0) (hc : cᵀ * c = 1)
    (ha : Function.Injective a.mulVec)
    (hdim : Fintype.card ι = Fintype.card κ + Fintype.card μ) :
    (a * aᵀ + c * cᵀ)⁻¹ = (a * aᵀ).pinv + c * cᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    inv_mul_conjTranspose_add_of_mulVec_injective (R := ℝ)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hac)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hc) ha hdim

/-- Over `ℝ`, the completed Gram cometric `a * aᵀ + c * cᵀ` is positive definite under full column
rank, orthogonality, and dimension matching. -/
theorem posDef_mul_transpose_add_mul_transpose [DecidableEq μ]
    {a : Matrix ι κ ℝ} {c : Matrix ι μ ℝ}
    (hac : aᵀ * c = 0) (hc : cᵀ * c = 1)
    (ha : Function.Injective a.mulVec)
    (hdim : Fintype.card ι = Fintype.card κ + Fintype.card μ) :
    (a * aᵀ + c * cᵀ).PosDef := by
  classical
  have hac' : aᴴ * c = 0 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hac
  have hc' : cᴴ * c = 1 := by simpa only [conjTranspose_eq_transpose_of_trivial] using hc
  have hcompl := mul_conjTranspose_mul_pinv_add_mul_conjTranspose_eq_one hac' hc' ha hdim
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posDef_mul_conjTranspose_add_mul_conjTranspose hac' hc' hcompl

/-- Over `ℝ`, the completed Riemannian metric `(a * aᵀ).pinv + c * cᵀ` is positive definite under
full column rank, orthogonality, and dimension matching. -/
theorem posDef_pinv_mul_transpose_add_mul_transpose [DecidableEq μ]
    {a : Matrix ι κ ℝ} {c : Matrix ι μ ℝ}
    (hac : aᵀ * c = 0) (hc : cᵀ * c = 1)
    (ha : Function.Injective a.mulVec)
    (hdim : Fintype.card ι = Fintype.card κ + Fintype.card μ) :
    ((a * aᵀ).pinv + c * cᵀ).PosDef := by
  classical
  rw [← inv_mul_transpose_add_of_mulVec_injective hac hc ha hdim]
  exact (posDef_mul_transpose_add_mul_transpose hac hc ha hdim).inv

end RealMetricCompletion

/-! ### Horizontal frame orthonormality -/

section FrameOrthonormality

variable {ι κ μ R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype ι] [Fintype κ] [Fintype μ]

/-- **Horizontal frame orthonormality under the horizontal metric.** Over a star-ordered field `R`,
if `a : Matrix ι κ R` has full column rank (`Function.Injective a.mulVec`), then its columns form
an orthonormal frame for `(a * aᴴ).pinv`: `aᴴ * (a * aᴴ).pinv * a = 1`. -/
theorem conjTranspose_mul_pinv_mul_conjTranspose_mul_self [DecidableEq κ]
    {a : Matrix ι κ R} (ha : Function.Injective a.mulVec) :
    aᴴ * (a * aᴴ).pinv * a = 1 := by
  have hU : IsUnit (aᴴ * a) := (isUnit_conjTranspose_mul_self_iff_mulVec_injective a).mpr ha
  have hdet : IsUnit (aᴴ * a).det := (isUnit_iff_isUnit_det _).mp hU
  have hleft : (aᴴ * a)⁻¹ * (aᴴ * a) = 1 := (aᴴ * a).nonsing_inv_mul hdet
  have hright : (aᴴ * a) * (aᴴ * a)⁻¹ = 1 := (aᴴ * a).mul_nonsing_inv hdet
  let B : Matrix κ κ R := aᴴ * (a * aᴴ).pinv * a
  have hmid : (aᴴ * a) * B * (aᴴ * a) = (aᴴ * a) * (aᴴ * a) := by
    calc (aᴴ * a) * B * (aᴴ * a)
        = aᴴ * ((a * aᴴ) * (a * aᴴ).pinv * (a * aᴴ)) * a := by simp only [B, Matrix.mul_assoc]
      _ = aᴴ * (a * aᴴ) * a := by rw [mul_pinv_mul_self]
      _ = (aᴴ * a) * (aᴴ * a) := by simp only [Matrix.mul_assoc]
  calc B = ((aᴴ * a)⁻¹ * (aᴴ * a)) * B * ((aᴴ * a) * (aᴴ * a)⁻¹) := by
          rw [hleft, hright, Matrix.one_mul, Matrix.mul_one]
    _ = (aᴴ * a)⁻¹ * ((aᴴ * a) * B * (aᴴ * a)) * (aᴴ * a)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (aᴴ * a)⁻¹ * ((aᴴ * a) * (aᴴ * a)) * (aᴴ * a)⁻¹ := by rw [hmid]
    _ = ((aᴴ * a)⁻¹ * (aᴴ * a)) * ((aᴴ * a) * (aᴴ * a)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hleft, hright, Matrix.mul_one]

/-- The columns of `a` remain orthonormal under the completed metric `(a * aᴴ).pinv + c * cᴴ`
whenever `Function.Injective a.mulVec` and `aᴴ * c = 0`. -/
theorem conjTranspose_mul_frameMetric_mul_self [DecidableEq κ]
    {a : Matrix ι κ R} {c : Matrix ι μ R}
    (ha : Function.Injective a.mulVec) (hac : aᴴ * c = 0) :
    aᴴ * ((a * aᴴ).pinv + c * cᴴ) * a = 1 := by
  calc aᴴ * ((a * aᴴ).pinv + c * cᴴ) * a
      = aᴴ * (a * aᴴ).pinv * a + (aᴴ * c) * (cᴴ * a) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 := by rw [conjTranspose_mul_pinv_mul_conjTranspose_mul_self ha, hac, Matrix.zero_mul,
          add_zero]

/-- The horizontal frame `a` and orthogonal complement `c` are orthogonal under the completed
metric `(a * aᴴ).pinv + c * cᴴ` whenever `aᴴ * c = 0`. -/
theorem conjTranspose_mul_frameMetric_mul_normal
    {a : Matrix ι κ R} {c : Matrix ι μ R} (hac : aᴴ * c = 0) :
    aᴴ * ((a * aᴴ).pinv + c * cᴴ) * c = 0 := by
  calc aᴴ * ((a * aᴴ).pinv + c * cᴴ) * c
      = aᴴ * ((a * aᴴ).pinv * c) + (aᴴ * c) * (cᴴ * c) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [pinv_mul_conjTranspose_mul_eq_zero hac, hac, Matrix.mul_zero, Matrix.zero_mul,
          add_zero]

/-- The complementary vertical frame `c` is orthonormal under the completed metric
`(a * aᴴ).pinv + c * cᴴ` whenever `aᴴ * c = 0` and `cᴴ * c = 1`. -/
theorem normal_conjTranspose_mul_frameMetric_mul_normal [DecidableEq μ]
    {a : Matrix ι κ R} {c : Matrix ι μ R} (hac : aᴴ * c = 0) (hc : cᴴ * c = 1) :
    cᴴ * ((a * aᴴ).pinv + c * cᴴ) * c = 1 := by
  calc cᴴ * ((a * aᴴ).pinv + c * cᴴ) * c
      = (cᴴ * (a * aᴴ).pinv) * c + (cᴴ * c) * (cᴴ * c) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 := by rw [conjTranspose_mul_pinv_mul_conjTranspose_eq_zero hac, Matrix.zero_mul, hc,
          Matrix.mul_one, zero_add]

end FrameOrthonormality

section RealFrameOrthonormality

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- Over `ℝ`, a full-column-rank frame `a : Matrix ι κ ℝ` is orthonormal for `(a * aᵀ).pinv`:
`aᵀ * (a * aᵀ).pinv * a = 1`. -/
theorem transpose_mul_pinv_mul_transpose_mul_self [DecidableEq κ]
    {a : Matrix ι κ ℝ} (ha : Function.Injective a.mulVec) :
    aᵀ * (a * aᵀ).pinv * a = 1 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    conjTranspose_mul_pinv_mul_conjTranspose_mul_self (R := ℝ) ha

/-- Over `ℝ`, a full-column-rank frame `a` with `aᵀ * c = 0` is orthonormal for
`(a * aᵀ).pinv + c * cᵀ`. -/
theorem transpose_mul_frameMetric_mul_self [DecidableEq κ]
    {a : Matrix ι κ ℝ} {c : Matrix ι μ ℝ}
    (ha : Function.Injective a.mulVec) (hac : aᵀ * c = 0) :
    aᵀ * ((a * aᵀ).pinv + c * cᵀ) * a = 1 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    conjTranspose_mul_frameMetric_mul_self (R := ℝ) ha
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hac)

/-- Over `ℝ`, `aᵀ * c = 0` implies `aᵀ * ((a * aᵀ).pinv + c * cᵀ) * c = 0`. -/
theorem transpose_mul_frameMetric_mul_normal
    {a : Matrix ι κ ℝ} {c : Matrix ι μ ℝ} (hac : aᵀ * c = 0) :
    aᵀ * ((a * aᵀ).pinv + c * cᵀ) * c = 0 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    conjTranspose_mul_frameMetric_mul_normal (R := ℝ)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hac)

/-- Over `ℝ`, `aᵀ * c = 0` and `cᵀ * c = 1` imply `cᵀ * ((a * aᵀ).pinv + c * cᵀ) * c = 1`. -/
theorem normal_transpose_mul_frameMetric_mul_normal [DecidableEq μ]
    {a : Matrix ι κ ℝ} {c : Matrix ι μ ℝ} (hac : aᵀ * c = 0) (hc : cᵀ * c = 1) :
    cᵀ * ((a * aᵀ).pinv + c * cᵀ) * c = 1 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    normal_conjTranspose_mul_frameMetric_mul_normal (R := ℝ)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hac)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hc)

end RealFrameOrthonormality

/-! ### Horizontal gradient inner-product isomorphism and column expansion -/

section HorizontalGradient

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

/-- Over a star-ordered field `R`, the frame-coordinate Hermitian inner product of `aᴴ *ᵥ u` and
`aᴴ *ᵥ v` coincides unconditionally with the horizontal-metric inner product of the horizontal
gradients `(a * aᴴ) *ᵥ u` and `(a * aᴴ) *ᵥ v` under `(a * aᴴ).pinv`. -/
theorem dotProduct_star_conjTranspose_mulVec_eq {R : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    (a : Matrix ι κ R) (u v : ι → R) :
    star (aᴴ *ᵥ u) ⬝ᵥ (aᴴ *ᵥ v) =
      star ((a * aᴴ) *ᵥ u) ⬝ᵥ ((a * aᴴ).pinv *ᵥ ((a * aᴴ) *ᵥ v)) := by
  have h1 : star (aᴴ *ᵥ u) ⬝ᵥ (aᴴ *ᵥ v) = star u ⬝ᵥ ((a * aᴴ) *ᵥ v) := by
    calc star (aᴴ *ᵥ u) ⬝ᵥ (aᴴ *ᵥ v)
        = (star u ᵥ* aᴴᴴ) ⬝ᵥ (aᴴ *ᵥ v) := by rw [star_mulVec]
      _ = (star u ᵥ* a) ⬝ᵥ (aᴴ *ᵥ v) := by rw [conjTranspose_conjTranspose]
      _ = star u ⬝ᵥ (a *ᵥ (aᴴ *ᵥ v)) := by rw [← dotProduct_mulVec]
      _ = star u ⬝ᵥ ((a * aᴴ) *ᵥ v) := by rw [mulVec_mulVec]
  have h2 : star ((a * aᴴ) *ᵥ u) ⬝ᵥ ((a * aᴴ).pinv *ᵥ ((a * aᴴ) *ᵥ v)) =
      star u ⬝ᵥ ((a * aᴴ) *ᵥ v) := by
    calc star ((a * aᴴ) *ᵥ u) ⬝ᵥ ((a * aᴴ).pinv *ᵥ ((a * aᴴ) *ᵥ v))
        = (star u ᵥ* (a * aᴴ)ᴴ) ⬝ᵥ ((a * aᴴ).pinv *ᵥ ((a * aᴴ) *ᵥ v)) := by rw [star_mulVec]
      _ = (star u ᵥ* (a * aᴴ)) ⬝ᵥ ((a * aᴴ).pinv *ᵥ ((a * aᴴ) *ᵥ v)) := by
            rw [(isHermitian_mul_conjTranspose_self a).eq]
      _ = star u ⬝ᵥ ((a * aᴴ) *ᵥ ((a * aᴴ).pinv *ᵥ ((a * aᴴ) *ᵥ v))) := by
            rw [← dotProduct_mulVec]
      _ = star u ⬝ᵥ (((a * aᴴ) * (a * aᴴ).pinv * (a * aᴴ)) *ᵥ v) := by
            rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      _ = star u ⬝ᵥ ((a * aᴴ) *ᵥ v) := by rw [mul_pinv_mul_self]
  exact h1.trans h2.symm

/-- **Horizontal gradient inner-product isomorphism over `ℝ`.** For any matrix `a : Matrix ι κ ℝ`
(without any rank assumption) and vectors `u v : ι → ℝ`, the Euclidean inner product of the
horizontal derivatives `aᵀ *ᵥ u` and `aᵀ *ᵥ v` equals the horizontal-metric inner product of the
horizontal gradients `(a * aᵀ) *ᵥ u` and `(a * aᵀ) *ᵥ v` under `(a * aᵀ).pinv`. -/
theorem dotProduct_transpose_mulVec_eq_pinv (a : Matrix ι κ ℝ) (u v : ι → ℝ) :
    (aᵀ *ᵥ u) ⬝ᵥ (aᵀ *ᵥ v) =
      ((a * aᵀ) *ᵥ u) ⬝ᵥ ((a * aᵀ).pinv *ᵥ ((a * aᵀ) *ᵥ v)) := by
  simpa only [conjTranspose_eq_transpose_of_trivial, star_trivial] using
    dotProduct_star_conjTranspose_mulVec_eq (R := ℝ) a u v

/-- When `aᵀ * c = 0`, evaluating the completed metric `(a * aᵀ).pinv + c * cᵀ` on horizontal
gradients `(a * aᵀ) *ᵥ u` and `(a * aᵀ) *ᵥ v` recovers `(aᵀ *ᵥ u) ⬝ᵥ (aᵀ *ᵥ v)`. -/
theorem dotProduct_mul_transpose_mulVec_frameMetric
    {a : Matrix ι κ ℝ} {c : Matrix ι μ ℝ} (hac : aᵀ * c = 0) (u v : ι → ℝ) :
    ((a * aᵀ) *ᵥ u) ⬝ᵥ (((a * aᵀ).pinv + c * cᵀ) *ᵥ ((a * aᵀ) *ᵥ v)) =
      (aᵀ *ᵥ u) ⬝ᵥ (aᵀ *ᵥ v) := by
  have hca : (c * cᵀ) * (a * aᵀ) = 0 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      normal_gram_mul_gram_eq_zero (R := ℝ)
        (by simpa only [conjTranspose_eq_transpose_of_trivial] using hac)
  rw [add_mulVec, mulVec_mulVec v (c * cᵀ) (a * aᵀ), hca, zero_mulVec, add_zero,
    ← dotProduct_transpose_mulVec_eq_pinv]

/-- Column expansion of the horizontal gradient operator `(a * aᵀ) *ᵥ v` as the linear combination
of the frame columns weighted by the directional components `(aᵀ *ᵥ v) j`. -/
theorem mul_transpose_mulVec_eq_sum_smul_col {R : Type*} [CommSemiring R]
    (a : Matrix ι κ R) (v : ι → R) :
    (a * aᵀ) *ᵥ v = ∑ j : κ, ((aᵀ *ᵥ v) j) • a.col j := by
  ext i
  rw [← mulVec_mulVec, mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, col_apply, smul_eq_mul, mul_comm]

end HorizontalGradient

/-! ### Square invertible recovery -/

section SquareInvertible

variable {ι R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype ι] [DecidableEq ι]

/-- For an invertible square frame `a : Matrix ι ι R` over a star-ordered field `R`, the horizontal
metric `(a * aᴴ).pinv` coincides with the nonsingular inverse `(a * aᴴ)⁻¹`. -/
theorem IsUnit.pinv_mul_conjTranspose_self {a : Matrix ι ι R} (ha : IsUnit a) :
    (a * aᴴ).pinv = (a * aᴴ)⁻¹ := by
  have haH : IsUnit aᴴ := by
    rw [isUnit_iff_isUnit_det, det_conjTranspose]
    exact ((isUnit_iff_isUnit_det a).mp ha).star
  exact IsUnit.pinv_eq_inv (ha.mul haH)

/-- Over `ℝ`, for an invertible square frame `a : Matrix ι ι ℝ`, `(a * aᵀ).pinv = (a * aᵀ)⁻¹`. -/
theorem IsUnit.pinv_mul_transpose_self {a : Matrix ι ι ℝ} (ha : IsUnit a) :
    (a * aᵀ).pinv = (a * aᵀ)⁻¹ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    IsUnit.pinv_mul_conjTranspose_self (R := ℝ) ha

end SquareInvertible

/-! ### Concrete Heisenberg positive witness and sharpness counterexamples -/

section Witnesses

/-- The canonical `3 × 2` left-invariant horizontal frame matrix on the three-dimensional
Heisenberg group at `x : Fin 3 → ℝ`, with columns `a₀ = (1, 0, -x 1 / 2)` and
`a₁ = (0, 1, x 0 / 2)`. -/
noncomputable def heisenbergFrame (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1
    | 2, 0 => -x 1 / 2
    | 2, 1 => x 0 / 2

/-- Definitional unfolding of `Matrix.heisenbergFrame`. -/
theorem heisenbergFrame_def (x : Fin 3 → ℝ) :
    heisenbergFrame x = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => 1
      | 2, 0 => -x 1 / 2
      | 2, 1 => x 0 / 2 := rfl

@[simp, grind =] theorem heisenbergFrame_apply (x : Fin 3 → ℝ) (i : Fin 3) (j : Fin 2) :
    heisenbergFrame x i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => 1
      | 2, 0 => -x 1 / 2
      | 2, 1 => x 0 / 2 := rfl

/-- The unit Euclidean normal column vector `heisenbergNormal x : Matrix (Fin 3) (Fin 1) ℝ`
orthogonal to the Heisenberg horizontal distribution at `x : Fin 3 → ℝ`, given by
`(x 1 / 2, -x 0 / 2, 1) / √(1 + (x 0 / 2)² + (x 1 / 2)²)`. -/
noncomputable def heisenbergNormal (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  let s := Real.sqrt (1 + (x 0 / 2) ^ 2 + (x 1 / 2) ^ 2)
  Matrix.of fun i _ ↦
    match i with
    | 0 => (x 1 / 2) / s
    | 1 => (-x 0 / 2) / s
    | 2 => 1 / s

/-- Definitional unfolding of `Matrix.heisenbergNormal`. -/
theorem heisenbergNormal_def (x : Fin 3 → ℝ) :
    heisenbergNormal x =
      let s := Real.sqrt (1 + (x 0 / 2) ^ 2 + (x 1 / 2) ^ 2)
      Matrix.of fun i _ ↦
        match i with
        | 0 => (x 1 / 2) / s
        | 1 => (-x 0 / 2) / s
        | 2 => 1 / s := rfl

@[simp, grind =] theorem heisenbergNormal_apply (x : Fin 3 → ℝ) (i : Fin 3) (j : Fin 1) :
    heisenbergNormal x i j =
      match i with
      | 0 => (x 1 / 2) / Real.sqrt (1 + (x 0 / 2) ^ 2 + (x 1 / 2) ^ 2)
      | 1 => (-x 0 / 2) / Real.sqrt (1 + (x 0 / 2) ^ 2 + (x 1 / 2) ^ 2)
      | 2 => 1 / Real.sqrt (1 + (x 0 / 2) ^ 2 + (x 1 / 2) ^ 2) := rfl

/-- The Heisenberg horizontal frame `heisenbergFrame x` is orthogonal to `heisenbergNormal x`. -/
theorem heisenbergFrame_transpose_mul_heisenbergNormal (x : Fin 3 → ℝ) :
    (heisenbergFrame x)ᵀ * heisenbergNormal x = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three, heisenbergFrame_apply,
      heisenbergNormal_apply, Matrix.zero_apply] <;> ring

/-- The Heisenberg normal vector `heisenbergNormal x` has unit Euclidean norm. -/
theorem heisenbergNormal_transpose_mul_self (x : Fin 3 → ℝ) :
    (heisenbergNormal x)ᵀ * heisenbergNormal x = 1 := by
  set d : ℝ := 1 + (x 0 / 2) ^ 2 + (x 1 / 2) ^ 2
  have hpos : 0 < d := by positivity
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hpos.le
  ext i j
  fin_cases i
  fin_cases j
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three, heisenbergNormal_apply,
    one_apply_eq]
  have hsum : (x 1 / 2 / Real.sqrt d) * (x 1 / 2 / Real.sqrt d) +
      (-x 0 / 2 / Real.sqrt d) * (-x 0 / 2 / Real.sqrt d) +
      (1 / Real.sqrt d) * (1 / Real.sqrt d) = d / Real.sqrt d ^ 2 := by
    dsimp only [d]
    ring
  rw [hsum, hs, div_self hpos.ne']

/-- The Heisenberg horizontal frame `heisenbergFrame x` has full column rank everywhere. -/
theorem heisenbergFrame_mulVec_injective (x : Fin 3 → ℝ) :
    Function.Injective (heisenbergFrame x).mulVec := by
  intro u v huv
  ext j
  fin_cases j
  · change u 0 = v 0
    have h0 := congrFun huv 0
    simpa only [mulVec, dotProduct, Fin.sum_univ_two, heisenbergFrame_apply, one_mul, zero_mul,
      add_zero] using h0
  · change u 1 = v 1
    have h1 := congrFun huv 1
    simpa only [mulVec, dotProduct, Fin.sum_univ_two, heisenbergFrame_apply, zero_mul, one_mul,
      zero_add] using h1

/-- Explicit metric-completion inverse formula on the 3D Heisenberg group at every point `x`. -/
theorem heisenbergMetric_inv (x : Fin 3 → ℝ) :
    (heisenbergFrame x * (heisenbergFrame x)ᵀ + heisenbergNormal x * (heisenbergNormal x)ᵀ)⁻¹ =
      (heisenbergFrame x * (heisenbergFrame x)ᵀ).pinv +
        heisenbergNormal x * (heisenbergNormal x)ᵀ :=
  inv_mul_transpose_add_of_mulVec_injective
    (heisenbergFrame_transpose_mul_heisenbergNormal x)
    (heisenbergNormal_transpose_mul_self x)
    (heisenbergFrame_mulVec_injective x)
    (by decide)

/-- The completed Riemannian metric on the 3D Heisenberg group is positive definite at every `x`. -/
theorem heisenbergMetric_posDef (x : Fin 3 → ℝ) :
    ((heisenbergFrame x * (heisenbergFrame x)ᵀ).pinv +
      heisenbergNormal x * (heisenbergNormal x)ᵀ).PosDef :=
  posDef_pinv_mul_transpose_add_mul_transpose
    (heisenbergFrame_transpose_mul_heisenbergNormal x)
    (heisenbergNormal_transpose_mul_self x)
    (heisenbergFrame_mulVec_injective x)
    (by decide)

/-- The two Heisenberg horizontal vector fields form an orthonormal frame under the completed
Riemannian metric at every point `x`. -/
theorem heisenbergFrame_orthonormal (x : Fin 3 → ℝ) :
    (heisenbergFrame x)ᵀ *
      ((heisenbergFrame x * (heisenbergFrame x)ᵀ).pinv +
        heisenbergNormal x * (heisenbergNormal x)ᵀ) *
      heisenbergFrame x = 1 :=
  transpose_mul_frameMetric_mul_self
    (heisenbergFrame_mulVec_injective x)
    (heisenbergFrame_transpose_mul_heisenbergNormal x)

/-- Horizontal gradient expansion on the 3D Heisenberg group: `(a * aᵀ) *ᵥ v` is the linear
combination of the two horizontal columns weighted by the directional derivatives `(aᵀ *ᵥ v) 0`
and `(aᵀ *ᵥ v) 1`. -/
theorem heisenbergFrame_horizontalGrad (x v : Fin 3 → ℝ) :
    (heisenbergFrame x * (heisenbergFrame x)ᵀ) *ᵥ v =
      ((heisenbergFrame x)ᵀ *ᵥ v) 0 • (heisenbergFrame x).col 0 +
      ((heisenbergFrame x)ᵀ *ᵥ v) 1 • (heisenbergFrame x).col 1 := by
  rw [mul_transpose_mulVec_eq_sum_smul_col, Fin.sum_univ_two]

/-- **Sharpness witness (necessity of full column rank).** For the rank-deficient frame
`a = 0 : Matrix (Fin 2) (Fin 1) ℝ`, the horizontal frame orthonormality identity fails:
`aᵀ * (a * aᵀ).pinv * a ≠ 1`. -/
theorem not_transpose_mul_pinv_mul_self_of_zero_fin_two :
    let a : Matrix (Fin 2) (Fin 1) ℝ := 0
    aᵀ * (a * aᵀ).pinv * a ≠ 1 := by
  intro a h
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
  simp [a] at h00

/-- **Sharpness witness (necessity of frame orthogonality `aᵀ * c = 0`).** On `Fin 2`, the full
column-rank frame `a = (1, 0)ᵀ` and unit vector `c = (3 / 5, 4 / 5)ᵀ` satisfy `cᵀ * c = 1`,
`Function.Injective a.mulVec`, `Fintype.card (Fin 2) = Fintype.card (Fin 1) + Fintype.card (Fin 1)`,
and `IsUnit (a * aᵀ + c * cᵀ)`, yet `aᵀ * c ≠ 0` and
`(a * aᵀ + c * cᵀ)⁻¹ ≠ (a * aᵀ).pinv + c * cᵀ`. -/
theorem exists_nonorthogonal_inv_ne_pinv_add_fin_two :
    ∃ (a c : Matrix (Fin 2) (Fin 1) ℝ),
      Function.Injective a.mulVec ∧
      cᵀ * c = 1 ∧
      aᵀ * c ≠ 0 ∧
      IsUnit (a * aᵀ + c * cᵀ) ∧
      (a * aᵀ + c * cᵀ)⁻¹ ≠ (a * aᵀ).pinv + c * cᵀ := by
  let a : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ match i with | 0 => 1 | 1 => 0
  let c : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ match i with | 0 => 3 / 5 | 1 => 4 / 5
  have ha : Function.Injective a.mulVec := by
    intro u v huv
    ext j
    fin_cases j
    change u 0 = v 0
    have h0 := congrFun huv 0
    simpa only [a, mulVec, dotProduct, Fin.sum_univ_one, of_apply, one_mul] using h0
  have hc : cᵀ * c = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [c, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, of_apply, one_apply_eq]
    norm_num
  have hac : aᵀ * c ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    simp only [a, c, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, of_apply,
      Matrix.zero_apply] at h00
    norm_num at h00
  have haa : a * aᵀ = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a, Matrix.mul_apply]
  have hpinv : (a * aᵀ).pinv = a * aᵀ := by
    rw [haa]
    exact pinv_fin_two_proj (R := ℝ)
  have hM : a * aᵀ + c * cᵀ = Matrix.of ![![(34 : ℝ) / 25, 12 / 25], ![12 / 25, 16 / 25]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [a, c, Matrix.add_apply, Matrix.mul_apply, transpose_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, of_apply] <;> norm_num
  have hdet : (a * aᵀ + c * cᵀ).det = 16 / 25 := by
    rw [hM, det_fin_two]
    norm_num
  have hunit : IsUnit (a * aᵀ + c * cᵀ) := by
    rw [isUnit_iff_isUnit_det, hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hne : (a * aᵀ + c * cᵀ)⁻¹ ≠ (a * aᵀ).pinv + c * cᵀ := by
    intro hinv
    have hmul : (a * aᵀ + c * cᵀ) * ((a * aᵀ).pinv + c * cᵀ) = 1 := by
      rw [← hinv]
      exact (a * aᵀ + c * cᵀ).mul_nonsing_inv ((isUnit_iff_isUnit_det _).mp hunit)
    rw [hpinv, hM] at hmul
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hmul
    simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
      one_apply_eq] at h00
    norm_num at h00
  exact ⟨a, c, ha, hc, hac, hunit, hne⟩

end Witnesses

end Matrix
