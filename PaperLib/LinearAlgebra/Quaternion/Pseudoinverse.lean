module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
public import PaperLib.LinearAlgebra.Quaternion.SVD

/-!
# Star-Semiring Moore–Penrose Uniqueness and the Quaternionic Pseudoinverse

This module establishes Penrose's universal algebraic uniqueness theorem for the `{1,2,3,4}`
Moore–Penrose generalized inverse over an arbitrary involutive semiring (`[Semiring R]`
`[StarRing R]`, requiring neither commutativity, subtraction, division, nor `StarOrderedRing`
positivity, and therefore applying directly to both `ℍ[ℝ]` and dual quaternions `ℍ[ℝ[ε]]`),
extends generalized inverse rank calculus to `Matrix.divRingRank` over arbitrary division rings,
and constructs the canonical quaternionic Moore–Penrose pseudoinverse `Matrix.quatPinv` over
`ℍ[ℝ]` via the quaternionic singular value decomposition (`Matrix.exists_ordered_svd_quaternion`).

## Main declarations

- `Matrix.IsMoorePenroseInverse.mul_left_eq_of_starRing`,
  `Matrix.IsMoorePenroseInverse.mul_right_eq_of_starRing`,
  `Matrix.IsMoorePenroseInverse.eq_of_starRing`: universal uniqueness of the range projector,
  row-space projector, and Moore–Penrose `{1,2,3,4}`-inverse over any star-semiring.
- `Matrix.IsMoorePenroseInverse.reindex`, `Matrix.isMoorePenroseInverse_reindex_iff`,
  `Matrix.IsMoorePenroseInverse.unitary_mul_mul_conjTranspose`,
  `Matrix.IsUnit.isMoorePenroseInverse_ringInverse`: reindexing, unitary conjugation, and
  `Ring.inverse` compatibility of `Matrix.IsMoorePenroseInverse`.
- `Matrix.IsInnerInverse.divRingRank_mul_left`, `Matrix.IsInnerInverse.divRingRank_mul_right`,
  `Matrix.IsInnerInverse.divRingRank_le`, `Matrix.IsOuterInverse.divRingRank_le`,
  `Matrix.IsReflexiveInverse.divRingRank_eq`,
  `Matrix.IsInnerInverse.eq_one_of_divRingRank_eq_card_cols`,
  `Matrix.IsInnerInverse.eq_one_of_divRingRank_eq_card_rows`: division-ring rank identities and
  one-sided inverse criteria for Penrose generalized inverses over any division ring.
- `Matrix.isMoorePenroseInverse_of_quatSVD`, `Matrix.exists_isMoorePenroseInverse_quaternion`,
  `Matrix.existsUnique_isMoorePenroseInverse_quaternion`, `Matrix.quatPinv`, `Matrix.quatPinv_def`:
  existence, uniqueness, and definition of the quaternionic Moore–Penrose pseudoinverse.
- `Matrix.isMoorePenroseInverse_quatPinv`, `Matrix.eq_quatPinv_iff_isMoorePenroseInverse`,
  `Matrix.quatPinv_eq_iff_isMoorePenroseInverse`, `Matrix.mul_quatPinv_mul`,
  `Matrix.quatPinv_mul_self_mul`, `Matrix.isHermitian_mul_quatPinv`,
  `Matrix.isHermitian_quatPinv_mul`, `Matrix.quatPinv_zero`, `Matrix.quatPinv_one`,
  `Matrix.quatPinv_quatPinv`, `Matrix.quatPinv_conjTranspose`,
  `Matrix.IsUnit.quatPinv_eq_ringInverse`, `Matrix.quatToComplex_quatPinv`,
  `Matrix.quatPinv_eq_of_quatSVD`, `Matrix.divRingRank_quatPinv`,
  `Matrix.quatPinv_mul_self_of_divRingRank_eq`, `Matrix.mul_quatPinv_self_of_divRingRank_eq`:
  algebraic, complex-adjoint, spectral, and division-ring rank API for `Matrix.quatPinv`.
- `Matrix.quatPinvRectWitnessA`, `Matrix.quatPinvRectWitnessG`,
  `Matrix.quatPinv_quatPinvRectWitnessA`, `Matrix.exists_fin_two_three_quatPinv_noncomm_witness`:
  concrete `2 × 3` noncommutative quaternionic witness with full row rank `A * A.quatPinv = 1` and
  `A.quatPinv * A ≠ 1`.

## References

* Chen Ling, Liqun Qi, Hong Yan, *Minimax principle for eigenvalues of dual quaternion Hermitian
  matrices and generalized inverses of dual quaternion matrices*, arXiv:2203.03161 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Matrix

/-! ### 1. Universal star-semiring uniqueness and equivariance of Moore–Penrose inverses -/

private lemma reindex_mul_reindex {m m' n n' p p' R : Type*} [Semiring R] [Fintype n] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (e₃ : p ≃ p') (A : Matrix m n R) (B : Matrix n p R) :
    reindex e₁ e₂ A * reindex e₂ e₃ B = reindex e₁ e₃ (A * B) := by
  simp [reindex_apply]

section StarSemiringUniqueness

variable {m m' n n' R : Type*} [Semiring R] [StarRing R]

/-- **Penrose's left-projector uniqueness over an arbitrary star-semiring.** If `G₁` and `G₂` are
Moore–Penrose `{1,2,3,4}`-inverses of `A : Matrix m n R`, then `A * G₁ = A * G₂`. -/
theorem IsMoorePenroseInverse.mul_left_eq_of_starRing [Fintype m] [Fintype n]
    {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : A.IsMoorePenroseInverse G₁) (h₂ : A.IsMoorePenroseInverse G₂) :
    A * G₁ = A * G₂ :=
  calc A * G₁
      = (A * G₂ * A) * G₁ := by rw [h₂.1]
    _ = (A * G₂) * (A * G₁) := Matrix.mul_assoc (A * G₂) A G₁
    _ = (A * G₂)ᴴ * (A * G₁)ᴴ := by rw [h₂.isHermitian_mul_left.eq, h₁.isHermitian_mul_left.eq]
    _ = ((A * G₁) * (A * G₂))ᴴ := (conjTranspose_mul (A * G₁) (A * G₂)).symm
    _ = ((A * G₁ * A) * G₂)ᴴ := by rw [← Matrix.mul_assoc (A * G₁) A G₂]
    _ = (A * G₂)ᴴ := by rw [h₁.1]
    _ = A * G₂ := h₂.isHermitian_mul_left.eq

/-- **Penrose's right-projector uniqueness over an arbitrary star-semiring.** If `G₁` and `G₂` are
Moore–Penrose `{1,2,3,4}`-inverses of `A : Matrix m n R`, then `G₁ * A = G₂ * A`. -/
theorem IsMoorePenroseInverse.mul_right_eq_of_starRing [Fintype m] [Fintype n]
    {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : A.IsMoorePenroseInverse G₁) (h₂ : A.IsMoorePenroseInverse G₂) :
    G₁ * A = G₂ * A :=
  calc G₁ * A
      = G₁ * (A * G₂ * A) := by rw [h₂.1]
    _ = (G₁ * A) * (G₂ * A) := by simp only [Matrix.mul_assoc]
    _ = (G₁ * A)ᴴ * (G₂ * A)ᴴ := by rw [h₁.isHermitian_mul_right.eq, h₂.isHermitian_mul_right.eq]
    _ = ((G₂ * A) * (G₁ * A))ᴴ := (conjTranspose_mul (G₂ * A) (G₁ * A)).symm
    _ = (G₂ * (A * G₁ * A))ᴴ := by simp only [Matrix.mul_assoc]
    _ = (G₂ * A)ᴴ := by rw [h₁.1]
    _ = G₂ * A := h₂.isHermitian_mul_right.eq

/-- **Universal star-semiring uniqueness of the Moore–Penrose inverse.** Over any star-semiring
`R`, every matrix `A : Matrix m n R` admits at most one Moore–Penrose `{1,2,3,4}`-inverse. -/
theorem IsMoorePenroseInverse.eq_of_starRing [Fintype m] [Fintype n]
    {A : Matrix m n R} {G₁ G₂ : Matrix n m R}
    (h₁ : A.IsMoorePenroseInverse G₁) (h₂ : A.IsMoorePenroseInverse G₂) :
    G₁ = G₂ :=
  calc G₁
      = G₁ * A * G₁ := h₁.2.1.symm
    _ = (G₂ * A) * G₁ := by rw [h₁.mul_right_eq_of_starRing h₂]
    _ = G₂ * (A * G₁) := Matrix.mul_assoc G₂ A G₁
    _ = G₂ * (A * G₂) := by rw [h₁.mul_left_eq_of_starRing h₂]
    _ = G₂ * A * G₂ := (Matrix.mul_assoc G₂ A G₂).symm
    _ = G₂ := h₂.2.1

/-- Reindexing rows and columns along equivalences preserves `Matrix.IsMoorePenroseInverse` over
any star-semiring `R`. -/
theorem IsMoorePenroseInverse.reindex [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') {A : Matrix m n R} {G : Matrix n m R}
    (h : A.IsMoorePenroseInverse G) :
    (Matrix.reindex e₁ e₂ A).IsMoorePenroseInverse (Matrix.reindex e₂ e₁ G) := by
  rw [isMoorePenroseInverse_iff] at h ⊢
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reindex_mul_reindex, reindex_mul_reindex, h1]
  · rw [reindex_mul_reindex, reindex_mul_reindex, h2]
  · rw [reindex_mul_reindex, IsHermitian, conjTranspose_reindex, h3.eq]
  · rw [reindex_mul_reindex, IsHermitian, conjTranspose_reindex, h4.eq]

/-- Equivalence characterization of `Matrix.IsMoorePenroseInverse` under row and column
reindexing over any star-semiring `R`. -/
@[grind =]
theorem isMoorePenroseInverse_reindex_iff [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') {A : Matrix m n R} {G : Matrix n m R} :
    (Matrix.reindex e₁ e₂ A).IsMoorePenroseInverse (Matrix.reindex e₂ e₁ G) ↔
      A.IsMoorePenroseInverse G :=
  ⟨fun h ↦ by simpa using h.reindex e₁.symm e₂.symm, fun h ↦ h.reindex e₁ e₂⟩

end StarSemiringUniqueness

section StarRingUnitaryAndUnits

private lemma unitary_conjTranspose_mul_self {n R : Type*} [Ring R] [StarRing R]
    [Fintype n] [DecidableEq n] {U : Matrix n n R} (hU : U ∈ unitary (Matrix n n R)) :
    Uᴴ * U = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU

private lemma unitary_mul_conjTranspose_self {n R : Type*} [Ring R] [StarRing R]
    [Fintype n] [DecidableEq n] {U : Matrix n n R} (hU : U ∈ unitary (Matrix n n R)) :
    U * Uᴴ = 1 := by
  simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU

/-- Two-sided unitary conjugation preserves `Matrix.IsMoorePenroseInverse` over any star-ring `R`:
if `U` and `V` are unitary and `G` is a Moore–Penrose inverse of `D`, then `V * G * Uᴴ` is a
Moore–Penrose inverse of `U * D * Vᴴ`. -/
theorem IsMoorePenroseInverse.unitary_mul_mul_conjTranspose {m n R : Type*}
    [Ring R] [StarRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {D : Matrix m n R} {G : Matrix n m R} {U : Matrix m m R} {V : Matrix n n R}
    (hU : U ∈ unitary (Matrix m m R)) (hV : V ∈ unitary (Matrix n n R))
    (h : D.IsMoorePenroseInverse G) :
    (U * D * Vᴴ).IsMoorePenroseInverse (V * G * Uᴴ) := by
  rw [isMoorePenroseInverse_iff] at h ⊢
  rcases h with ⟨h1, h2, h3, h4⟩
  have hAG : (U * D * Vᴴ) * (V * G * Uᴴ) = U * (D * G) * Uᴴ := by
    calc (U * D * Vᴴ) * (V * G * Uᴴ)
        = U * D * (Vᴴ * V) * G * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * G) * Uᴴ := by
          rw [unitary_conjTranspose_mul_self hV, Matrix.mul_one, Matrix.mul_assoc U D G]
  have hGA : (V * G * Uᴴ) * (U * D * Vᴴ) = V * (G * D) * Vᴴ := by
    calc (V * G * Uᴴ) * (U * D * Vᴴ)
        = V * G * (Uᴴ * U) * D * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (G * D) * Vᴴ := by
          rw [unitary_conjTranspose_mul_self hU, Matrix.mul_one, Matrix.mul_assoc V G D]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (U * D * Vᴴ) * (V * G * Uᴴ) * (U * D * Vᴴ)
        = (U * (D * G) * Uᴴ) * (U * D * Vᴴ) := by rw [hAG]
      _ = U * (D * G) * (Uᴴ * U) * D * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * G * D) * Vᴴ := by
          rw [unitary_conjTranspose_mul_self hU, Matrix.mul_one, Matrix.mul_assoc U (D * G) D]
      _ = U * D * Vᴴ := by rw [h1]
  · calc (V * G * Uᴴ) * (U * D * Vᴴ) * (V * G * Uᴴ)
        = (V * (G * D) * Vᴴ) * (V * G * Uᴴ) := by rw [hGA]
      _ = V * (G * D) * (Vᴴ * V) * G * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (G * D * G) * Uᴴ := by
          rw [unitary_conjTranspose_mul_self hV, Matrix.mul_one, Matrix.mul_assoc V (G * D) G]
      _ = V * G * Uᴴ := by rw [h2]
  · rw [hAG, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      h3.eq]
    simp only [Matrix.mul_assoc]
  · rw [hGA, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      h4.eq]
    simp only [Matrix.mul_assoc]

/-- Over any star-ring `R`, if a square matrix `A : Matrix n n R` is a unit, then `Ring.inverse A`
is the Moore–Penrose `{1,2,3,4}`-inverse of `A`. -/
theorem IsUnit.isMoorePenroseInverse_ringInverse {n R : Type*} [Ring R] [StarRing R]
    [Fintype n] [DecidableEq n] {A : Matrix n n R} (hA : IsUnit A) :
    A.IsMoorePenroseInverse (Ring.inverse A) := by
  rw [isMoorePenroseInverse_iff, Ring.mul_inverse_cancel A hA, Ring.inverse_mul_cancel A hA,
    Matrix.one_mul, Matrix.one_mul]
  exact ⟨rfl, rfl, isHermitian_one, isHermitian_one⟩

end StarRingUnitaryAndUnits

/-! ### 2. Division-ring rank calculus for generalized inverses -/

section DivisionRingGeneralizedInverseRank

variable {m n D : Type*} [DivisionRing D] [Fintype m] [Fintype n]

/-- Over a division ring `D`, if `G` is an inner `{1}`-inverse of `A`, then
`(A * G).divRingRank = A.divRingRank`. -/
theorem IsInnerInverse.divRingRank_mul_left {A : Matrix m n D} {G : Matrix n m D}
    (h : A.IsInnerInverse G) : (A * G).divRingRank = A.divRingRank :=
  le_antisymm (divRingRank_mul_le_left A G) <| by
    simpa only [h.mul_mul_eq_self] using divRingRank_mul_le_left (A * G) A

/-- Over a division ring `D`, if `G` is an inner `{1}`-inverse of `A`, then
`(G * A).divRingRank = A.divRingRank`. -/
theorem IsInnerInverse.divRingRank_mul_right {A : Matrix m n D} {G : Matrix n m D}
    (h : A.IsInnerInverse G) : (G * A).divRingRank = A.divRingRank :=
  le_antisymm (divRingRank_mul_le_right G A) <| by
    simpa only [← Matrix.mul_assoc, h.mul_mul_eq_self] using divRingRank_mul_le_right A (G * A)

/-- Over a division ring `D`, any inner `{1}`-inverse `G` of `A` satisfies
`A.divRingRank ≤ G.divRingRank`. -/
theorem IsInnerInverse.divRingRank_le {A : Matrix m n D} {G : Matrix n m D}
    (h : A.IsInnerInverse G) : A.divRingRank ≤ G.divRingRank :=
  h.divRingRank_mul_left ▸ divRingRank_mul_le_right A G

/-- Over a division ring `D`, any outer `{2}`-inverse `G` of `A` satisfies
`G.divRingRank ≤ A.divRingRank`. -/
theorem IsOuterInverse.divRingRank_le {A : Matrix m n D} {G : Matrix n m D}
    (h : A.IsOuterInverse G) : G.divRingRank ≤ A.divRingRank :=
  h.isInnerInverse_symm.divRingRank_le

/-- Over a division ring `D`, every reflexive `{1,2}`-inverse `G` of `A` has the same division-ring
rank as `A`. -/
theorem IsReflexiveInverse.divRingRank_eq {A : Matrix m n D} {G : Matrix n m D}
    (h : IsReflexiveInverse A G) : G.divRingRank = A.divRingRank :=
  le_antisymm h.isOuterInverse.divRingRank_le h.isInnerInverse.divRingRank_le

private lemma eq_one_of_isUnit_of_isIdempotentElem {M : Type*} [Monoid M] {e : M}
    (hu : IsUnit e) (he : IsIdempotentElem e) : e = 1 := by
  obtain ⟨u, rfl⟩ := hu
  calc (u : M)
      = ↑u⁻¹ * ((u : M) * (u : M)) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ↑u⁻¹ * (u : M) := by rw [he]
    _ = 1 := Units.inv_mul u

/-- Over a division ring `D`, if `G` is an inner `{1}`-inverse of `A` and `A` has full column rank
`A.divRingRank = Fintype.card n`, then `G * A = 1`. -/
theorem IsInnerInverse.eq_one_of_divRingRank_eq_card_cols [DecidableEq n]
    {A : Matrix m n D} {G : Matrix n m D}
    (h : A.IsInnerInverse G) (hr : A.divRingRank = Fintype.card n) :
    G * A = 1 :=
  eq_one_of_isUnit_of_isIdempotentElem
    ((isUnit_iff_divRingRank_eq (G * A)).mpr (h.divRingRank_mul_right.trans hr))
    h.isIdempotentElem_mul_right

/-- Over a division ring `D`, if `G` is an inner `{1}`-inverse of `A` and `A` has full row rank
`A.divRingRank = Fintype.card m`, then `A * G = 1`. -/
theorem IsInnerInverse.eq_one_of_divRingRank_eq_card_rows [DecidableEq m]
    {A : Matrix m n D} {G : Matrix n m D}
    (h : A.IsInnerInverse G) (hr : A.divRingRank = Fintype.card m) :
    A * G = 1 :=
  eq_one_of_isUnit_of_isIdempotentElem
    ((isUnit_iff_divRingRank_eq (A * G)).mpr (h.divRingRank_mul_left.trans hr))
    h.isIdempotentElem_mul_left

end DivisionRingGeneralizedInverseRank

/-! ### 3. Quaternionic SVD construction and canonical `Matrix.quatPinv` -/

section QuatSVDPseudoinverse

private lemma coe_inv_real_quat (x : ℝ) : ((x : ℍ[ℝ]))⁻¹ = ((x⁻¹ : ℝ) : ℍ[ℝ]) := by
  by_cases hx : x = 0
  · simp [hx]
  · refine inv_eq_of_mul_eq_one_right ?_
    rw [← Quaternion.coe_mul, mul_inv_cancel₀ hx, Quaternion.coe_one]

private lemma rectDiagonal_mul_rectDiagonal_inv_real {p q r : ℕ} (σ : Fin r → ℝ) :
    rectDiagonal p q (fun i ↦ (σ i : ℍ[ℝ])) * rectDiagonal q p (fun i ↦ ((σ i)⁻¹ : ℍ[ℝ])) =
      diagonal fun i : Fin p ↦
        if h : (i : ℕ) < q ∧ (i : ℕ) < r then
          ((σ ⟨i, h.2⟩ * (σ ⟨i, h.2⟩)⁻¹ : ℝ) : ℍ[ℝ])
        else 0 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [diagonal_apply_eq]
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨i, h.1⟩ : Fin q)
        (fun k _ hk ↦ by
          rw [rectDiagonal_apply_ne p q _ (fun e ↦ hk (Fin.ext e.symm)), zero_mul])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim),
        rectDiagonal_apply_same p q _ i ⟨i, h.1⟩ rfl h.2,
        rectDiagonal_apply_same q p _ ⟨i, h.1⟩ i rfl h.2,
        coe_inv_real_quat, Quaternion.coe_mul]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hik : (i : ℕ) = (k : ℕ)
      · rw [rectDiagonal_apply_of_ge p q _
          (by by_contra hlt; exact h ⟨hik ▸ k.isLt, Nat.lt_of_not_le hlt⟩), zero_mul]
      · rw [rectDiagonal_apply_ne p q _ hik, zero_mul]
  · rw [diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : (i : ℕ) = (k : ℕ)
    · have hkj : (k : ℕ) ≠ (j : ℕ) := fun e ↦ hij (Fin.ext (hik.trans e))
      rw [rectDiagonal_apply_ne q p _ hkj, mul_zero]
    · rw [rectDiagonal_apply_ne p q _ hik, zero_mul]

/-- The real rectangular diagonal matrix `rectDiagonal q p (fun i ↦ ((σ i)⁻¹ : ℍ[ℝ]))` is the
Moore–Penrose inverse of `rectDiagonal p q (fun i ↦ (σ i : ℍ[ℝ]))`. -/
theorem isMoorePenroseInverse_rectDiagonal_quaternion {p q r : ℕ} (σ : Fin r → ℝ) :
    (rectDiagonal p q (fun i ↦ (σ i : ℍ[ℝ]))).IsMoorePenroseInverse
      (rectDiagonal q p (fun i ↦ ((σ i)⁻¹ : ℍ[ℝ]))) := by
  have hinv_eq : (fun i : Fin r ↦ ((σ i)⁻¹ : ℍ[ℝ])) =
      fun i : Fin r ↦ (((σ i)⁻¹ : ℝ) : ℍ[ℝ]) :=
    funext fun i ↦ coe_inv_real_quat (σ i)
  have h12 := rectDiagonal_mul_rectDiagonal_inv_real (p := p) (q := q) σ
  have h21 :
      rectDiagonal q p (fun i ↦ ((σ i)⁻¹ : ℍ[ℝ])) * rectDiagonal p q (fun i ↦ (σ i : ℍ[ℝ])) =
        diagonal fun j : Fin q ↦
          if h : (j : ℕ) < p ∧ (j : ℕ) < r then
            (((σ ⟨j, h.2⟩)⁻¹ * σ ⟨j, h.2⟩ : ℝ) : ℍ[ℝ])
          else 0 := by
    have h21' := rectDiagonal_mul_rectDiagonal_inv_real (p := q) (q := p) (fun i ↦ (σ i)⁻¹)
    simpa only [inv_inv, ← coe_inv_real_quat] using h21'
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h12]
    refine Matrix.ext fun i j ↦ ?_
    rw [diagonal_mul]
    by_cases h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r
    · have hqr : (i : ℕ) < q ∧ (i : ℕ) < r := ⟨h.1 ▸ j.isLt, h.2⟩
      rw [dite_eq_left hqr, rectDiagonal_apply_same p q _ i j h.1 h.2, ← Quaternion.coe_mul]
      congr 1
      by_cases hs : σ ⟨i, h.2⟩ = 0 <;> simp [hs]
    · rw [rectDiagonal_def, of_apply, dite_eq_right h, mul_zero]
  · rw [h21]
    refine Matrix.ext fun i j ↦ ?_
    rw [diagonal_mul]
    by_cases h : (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < r
    · have hpr : (i : ℕ) < p ∧ (i : ℕ) < r := ⟨h.1 ▸ j.isLt, h.2⟩
      rw [dite_eq_left hpr, hinv_eq, rectDiagonal_apply_same q p _ i j h.1 h.2,
        ← Quaternion.coe_mul]
      congr 1
      by_cases hs : σ ⟨i, h.2⟩ = 0 <;> simp [hs]
    · rw [rectDiagonal_def, of_apply, dite_eq_right h, mul_zero]
  · rw [h12, IsHermitian, diagonal_conjTranspose]
    refine congrArg diagonal (funext fun i ↦ ?_)
    rw [Pi.star_apply]
    split_ifs
    · exact Quaternion.star_coe _
    · exact star_zero ℍ[ℝ]
  · rw [h21, IsHermitian, diagonal_conjTranspose]
    refine congrArg diagonal (funext fun j ↦ ?_)
    rw [Pi.star_apply]
    split_ifs
    · exact Quaternion.star_coe _
    · exact star_zero ℍ[ℝ]

/-- **Moore–Penrose inverse from a quaternionic SVD.** If
`A = U * rectDiagonal p q (fun i ↦ (σ i : ℍ[ℝ])) * Vᴴ` with quaternionic unitary `U` and `V`, then
`V * rectDiagonal q p (fun i ↦ ((σ i)⁻¹ : ℍ[ℝ])) * Uᴴ` is a Moore–Penrose `{1,2,3,4}`-inverse of
`A`. -/
theorem isMoorePenroseInverse_of_quatSVD {p q r : ℕ}
    {A : Matrix (Fin p) (Fin q) ℍ[ℝ]}
    {U : Matrix (Fin p) (Fin p) ℍ[ℝ]} {V : Matrix (Fin q) (Fin q) ℍ[ℝ]}
    {σ : Fin r → ℝ}
    (hU : U ∈ unitary (Matrix (Fin p) (Fin p) ℍ[ℝ]))
    (hV : V ∈ unitary (Matrix (Fin q) (Fin q) ℍ[ℝ]))
    (hA : A = U * rectDiagonal p q (fun i ↦ (σ i : ℍ[ℝ])) * Vᴴ) :
    A.IsMoorePenroseInverse (V * rectDiagonal q p (fun i ↦ ((σ i)⁻¹ : ℍ[ℝ])) * Uᴴ) := by
  rw [hA]
  exact (isMoorePenroseInverse_rectDiagonal_quaternion σ).unitary_mul_mul_conjTranspose hU hV

end QuatSVDPseudoinverse

section QuatPinvGeneral

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Universal existence of the quaternionic Moore–Penrose inverse.** Every rectangular matrix
`A : Matrix m n ℍ[ℝ]` over finite index types admits a Moore–Penrose `{1,2,3,4}`-inverse. -/
theorem exists_isMoorePenroseInverse_quaternion (A : Matrix m n ℍ[ℝ]) :
    ∃ G : Matrix n m ℍ[ℝ], A.IsMoorePenroseInverse G := by
  let e₁ := Fintype.equivFin m
  let e₂ := Fintype.equivFin n
  obtain ⟨U, V, σ, hU, hV, _, _, hSVD⟩ := exists_ordered_svd_quaternion (Matrix.reindex e₁ e₂ A)
  have hG₀ := isMoorePenroseInverse_of_quatSVD hU hV hSVD
  refine ⟨Matrix.reindex e₂.symm e₁.symm
    (V * rectDiagonal (Fintype.card n) (Fintype.card m) (fun i ↦ ((σ i)⁻¹ : ℍ[ℝ])) * Uᴴ), ?_⟩
  simpa using hG₀.reindex e₁.symm e₂.symm

/-- **Existence and uniqueness of the quaternionic Moore–Penrose inverse.** Every rectangular
matrix `A : Matrix m n ℍ[ℝ]` over finite index types admits a unique Moore–Penrose
`{1,2,3,4}`-inverse. -/
theorem existsUnique_isMoorePenroseInverse_quaternion (A : Matrix m n ℍ[ℝ]) :
    ∃! G : Matrix n m ℍ[ℝ], A.IsMoorePenroseInverse G := by
  obtain ⟨G, hG⟩ := exists_isMoorePenroseInverse_quaternion A
  exact ⟨G, hG, fun _ hG' ↦ hG'.eq_of_starRing hG⟩

/-- The canonical **quaternionic Moore–Penrose pseudoinverse** `A.quatPinv : Matrix n m ℍ[ℝ]` of a
rectangular matrix `A : Matrix m n ℍ[ℝ]`. -/
noncomputable def quatPinv (A : Matrix m n ℍ[ℝ]) : Matrix n m ℍ[ℝ] :=
  (exists_isMoorePenroseInverse_quaternion A).choose

/-- Definitional unfolding of `Matrix.quatPinv` via
`Matrix.exists_isMoorePenroseInverse_quaternion`. -/
theorem quatPinv_def (A : Matrix m n ℍ[ℝ]) :
    A.quatPinv = (exists_isMoorePenroseInverse_quaternion A).choose := rfl

/-- `A.quatPinv` satisfies all four Moore–Penrose equations for `A`. -/
theorem isMoorePenroseInverse_quatPinv (A : Matrix m n ℍ[ℝ]) :
    A.IsMoorePenroseInverse A.quatPinv :=
  (exists_isMoorePenroseInverse_quaternion A).choose_spec

/-- Any Moore–Penrose `{1,2,3,4}`-inverse of `A : Matrix m n ℍ[ℝ]` equals `A.quatPinv`. -/
theorem IsMoorePenroseInverse.eq_quatPinv {A : Matrix m n ℍ[ℝ]} {G : Matrix n m ℍ[ℝ]}
    (h : A.IsMoorePenroseInverse G) : G = A.quatPinv :=
  h.eq_of_starRing (isMoorePenroseInverse_quatPinv A)

/-- Characterization of `A.quatPinv` as the unique Moore–Penrose `{1,2,3,4}`-inverse of `A`. -/
theorem eq_quatPinv_iff_isMoorePenroseInverse {A : Matrix m n ℍ[ℝ]} {G : Matrix n m ℍ[ℝ]} :
    G = A.quatPinv ↔ A.IsMoorePenroseInverse G :=
  ⟨fun h ↦ h ▸ isMoorePenroseInverse_quatPinv A, IsMoorePenroseInverse.eq_quatPinv⟩

/-- Symmetric equality characterization `A.quatPinv = G ↔ A.IsMoorePenroseInverse G`. -/
theorem quatPinv_eq_iff_isMoorePenroseInverse {A : Matrix m n ℍ[ℝ]} {G : Matrix n m ℍ[ℝ]} :
    A.quatPinv = G ↔ A.IsMoorePenroseInverse G := by
  rw [eq_comm, eq_quatPinv_iff_isMoorePenroseInverse]

/-- First Penrose equation for `Matrix.quatPinv`: `A * A.quatPinv * A = A`. -/
@[simp, grind =]
theorem mul_quatPinv_mul (A : Matrix m n ℍ[ℝ]) : A * A.quatPinv * A = A :=
  (isMoorePenroseInverse_quatPinv A).1

/-- Second Penrose equation for `Matrix.quatPinv`: `A.quatPinv * A * A.quatPinv = A.quatPinv`. -/
@[simp, grind =]
theorem quatPinv_mul_self_mul (A : Matrix m n ℍ[ℝ]) :
    A.quatPinv * A * A.quatPinv = A.quatPinv :=
  (isMoorePenroseInverse_quatPinv A).2.1

/-- Third Penrose equation for `Matrix.quatPinv`: `A * A.quatPinv` is Hermitian. -/
@[simp]
theorem isHermitian_mul_quatPinv (A : Matrix m n ℍ[ℝ]) : (A * A.quatPinv).IsHermitian :=
  (isMoorePenroseInverse_quatPinv A).2.2.1

/-- Fourth Penrose equation for `Matrix.quatPinv`: `A.quatPinv * A` is Hermitian. -/
@[simp]
theorem isHermitian_quatPinv_mul (A : Matrix m n ℍ[ℝ]) : (A.quatPinv * A).IsHermitian :=
  (isMoorePenroseInverse_quatPinv A).2.2.2

/-- `A.quatPinv` is a reflexive `{1,2}`-inverse of `A`. -/
theorem isReflexiveInverse_quatPinv (A : Matrix m n ℍ[ℝ]) :
    A.IsReflexiveInverse A.quatPinv :=
  (isMoorePenroseInverse_quatPinv A).isReflexiveInverse

/-- `A.quatPinv` is a least-squares `{1,3}`-inverse of `A`. -/
theorem isLeastSquaresInverse_quatPinv (A : Matrix m n ℍ[ℝ]) :
    A.IsLeastSquaresInverse A.quatPinv :=
  (isMoorePenroseInverse_quatPinv A).isLeastSquaresInverse

/-- `A.quatPinv` is a minimum-norm `{1,4}`-inverse of `A`. -/
theorem isMinNormInverse_quatPinv (A : Matrix m n ℍ[ℝ]) :
    A.IsMinNormInverse A.quatPinv :=
  (isMoorePenroseInverse_quatPinv A).isMinNormInverse

/-- Normal-equation matrix identity `Aᴴ * A * A.quatPinv = Aᴴ` for `Matrix.quatPinv`. -/
@[simp]
theorem conjTranspose_mul_self_mul_quatPinv (A : Matrix m n ℍ[ℝ]) :
    Aᴴ * A * A.quatPinv = Aᴴ :=
  (isLeastSquaresInverse_quatPinv A).conjTranspose_mul_self_mul

/-- The quaternionic Moore–Penrose pseudoinverse of `0 : Matrix m n ℍ[ℝ]` is `0`. -/
@[simp, grind =]
theorem quatPinv_zero : (0 : Matrix m n ℍ[ℝ]).quatPinv = 0 :=
  quatPinv_eq_iff_isMoorePenroseInverse.mpr isMoorePenroseInverse_zero

/-- Involution law `A.quatPinv.quatPinv = A` for the quaternionic Moore–Penrose pseudoinverse. -/
@[simp, grind =]
theorem quatPinv_quatPinv (A : Matrix m n ℍ[ℝ]) : A.quatPinv.quatPinv = A :=
  quatPinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_quatPinv A).symm

/-- Conjugate transposition commutes with `Matrix.quatPinv`: `(Aᴴ).quatPinv = (A.quatPinv)ᴴ`. -/
@[simp, grind =]
theorem quatPinv_conjTranspose (A : Matrix m n ℍ[ℝ]) : (Aᴴ).quatPinv = (A.quatPinv)ᴴ :=
  quatPinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_conjTranspose_iff.mpr (isMoorePenroseInverse_quatPinv A))

open scoped ComplexOrder in
/-- The symplectic complex adjoint `Matrix.quatToComplex` intertwines `Matrix.quatPinv` with the
complex Moore–Penrose pseudoinverse `Matrix.pinv`. -/
theorem quatToComplex_quatPinv (A : Matrix m n ℍ[ℝ]) :
    A.quatPinv.quatToComplex = A.quatToComplex.pinv := by
  refine eq_pinv_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← quatToComplex_mul, ← quatToComplex_mul, mul_quatPinv_mul]
  · rw [← quatToComplex_mul, ← quatToComplex_mul, quatPinv_mul_self_mul]
  · rw [← quatToComplex_mul, isHermitian_quatToComplex_iff]
    exact isHermitian_mul_quatPinv A
  · rw [← quatToComplex_mul, isHermitian_quatToComplex_iff]
    exact isHermitian_quatPinv_mul A

/-- The quaternionic Moore–Penrose pseudoinverse has the same division-ring rank as the original
matrix. -/
@[simp, grind =]
theorem divRingRank_quatPinv (A : Matrix m n ℍ[ℝ]) :
    A.quatPinv.divRingRank = A.divRingRank :=
  (isReflexiveInverse_quatPinv A).divRingRank_eq

end QuatPinvGeneral

section QuatPinvReindex

/-- Reindexing rows and columns commutes with `Matrix.quatPinv`. -/
@[grind =]
theorem quatPinv_reindex {m m' n n' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℍ[ℝ]) :
    (Matrix.reindex e₁ e₂ A).quatPinv = Matrix.reindex e₂ e₁ A.quatPinv :=
  quatPinv_eq_iff_isMoorePenroseInverse.mpr ((isMoorePenroseInverse_quatPinv A).reindex e₁ e₂)

end QuatPinvReindex

section QuatPinvSquareAndSVD

/-- The quaternionic Moore–Penrose pseudoinverse of `1 : Matrix n n ℍ[ℝ]` is `1`. -/
@[simp, grind =]
theorem quatPinv_one {n : Type*} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℍ[ℝ]).quatPinv = 1 :=
  quatPinv_eq_iff_isMoorePenroseInverse.mpr isMoorePenroseInverse_one

/-- For an invertible square quaternionic matrix `A : Matrix n n ℍ[ℝ]`, `A.quatPinv` coincides
with `Ring.inverse A`. -/
theorem IsUnit.quatPinv_eq_ringInverse {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℍ[ℝ]} (hA : IsUnit A) :
    A.quatPinv = Ring.inverse A :=
  quatPinv_eq_iff_isMoorePenroseInverse.mpr (IsUnit.isMoorePenroseInverse_ringInverse hA)

/-- Two-sided quaternionic unitary equivariance of `Matrix.quatPinv`:
`(U * A * Vᴴ).quatPinv = V * A.quatPinv * Uᴴ`. -/
theorem quatPinv_unitary_mul_mul_conjTranspose {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {U : Matrix m m ℍ[ℝ]} {V : Matrix n n ℍ[ℝ]} (A : Matrix m n ℍ[ℝ])
    (hU : U ∈ unitary (Matrix m m ℍ[ℝ])) (hV : V ∈ unitary (Matrix n n ℍ[ℝ])) :
    (U * A * Vᴴ).quatPinv = V * A.quatPinv * Uᴴ :=
  quatPinv_eq_iff_isMoorePenroseInverse.mpr
    ((isMoorePenroseInverse_quatPinv A).unitary_mul_mul_conjTranspose hU hV)

/-- **Explicit SVD formula for `Matrix.quatPinv`.** If
`A = U * rectDiagonal p q (fun i ↦ (σ i : ℍ[ℝ])) * Vᴴ` with quaternionic unitary `U` and `V`, then
`A.quatPinv = V * rectDiagonal q p (fun i ↦ ((σ i)⁻¹ : ℍ[ℝ])) * Uᴴ`. -/
theorem quatPinv_eq_of_quatSVD {p q r : ℕ}
    {A : Matrix (Fin p) (Fin q) ℍ[ℝ]}
    {U : Matrix (Fin p) (Fin p) ℍ[ℝ]} {V : Matrix (Fin q) (Fin q) ℍ[ℝ]}
    {σ : Fin r → ℝ}
    (hU : U ∈ unitary (Matrix (Fin p) (Fin p) ℍ[ℝ]))
    (hV : V ∈ unitary (Matrix (Fin q) (Fin q) ℍ[ℝ]))
    (hA : A = U * rectDiagonal p q (fun i ↦ (σ i : ℍ[ℝ])) * Vᴴ) :
    A.quatPinv = V * rectDiagonal q p (fun i ↦ ((σ i)⁻¹ : ℍ[ℝ])) * Uᴴ :=
  quatPinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_of_quatSVD hU hV hA)

end QuatPinvSquareAndSVD

/-! ### 4. Full-column-rank and full-row-rank identities for `Matrix.quatPinv` -/

section QuatPinvFullRank

/-- **Full-column-rank left-inverse identity.** If `A : Matrix m n ℍ[ℝ]` has full column rank
`A.divRingRank = Fintype.card n`, then `A.quatPinv * A = 1`. -/
theorem quatPinv_mul_self_of_divRingRank_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℍ[ℝ]} (h : A.divRingRank = Fintype.card n) :
    A.quatPinv * A = 1 :=
  (isMoorePenroseInverse_quatPinv A).isInnerInverse.eq_one_of_divRingRank_eq_card_cols h

/-- **Full-row-rank right-inverse identity.** If `A : Matrix m n ℍ[ℝ]` has full row rank
`A.divRingRank = Fintype.card m`, then `A * A.quatPinv = 1`. -/
theorem mul_quatPinv_self_of_divRingRank_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m n ℍ[ℝ]} (h : A.divRingRank = Fintype.card m) :
    A * A.quatPinv = 1 :=
  (isMoorePenroseInverse_quatPinv A).isInnerInverse.eq_one_of_divRingRank_eq_card_rows h

/-- If `A : Matrix m n ℍ[ℝ]` has full column rank `A.divRingRank = Fintype.card n`, then its Gram
matrix `Aᴴ * A` is invertible. -/
theorem isUnit_conjTranspose_mul_self_of_divRingRank_eq {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℍ[ℝ]} (h : A.divRingRank = Fintype.card n) :
    IsUnit (Aᴴ * A) := by
  rw [isUnit_iff_exists_mul_eq_one]
  refine ⟨A.quatPinv * (A.quatPinv)ᴴ, ?_⟩
  calc (Aᴴ * A) * (A.quatPinv * (A.quatPinv)ᴴ)
      = (Aᴴ * A * A.quatPinv) * (A.quatPinv)ᴴ := by simp only [Matrix.mul_assoc]
    _ = Aᴴ * (A.quatPinv)ᴴ := by rw [conjTranspose_mul_self_mul_quatPinv]
    _ = (A.quatPinv * A)ᴴ := (conjTranspose_mul A.quatPinv A).symm
    _ = 1 := by rw [quatPinv_mul_self_of_divRingRank_eq h, conjTranspose_one]

/-- **Full-column-rank Gram formula for `Matrix.quatPinv`.** If `A.divRingRank = Fintype.card n`,
then `A.quatPinv = Ring.inverse (Aᴴ * A) * Aᴴ`. -/
theorem quatPinv_eq_ringInverse_conjTranspose_mul_self_of_divRingRank_eq {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℍ[ℝ]} (h : A.divRingRank = Fintype.card n) :
    A.quatPinv = Ring.inverse (Aᴴ * A) * Aᴴ := by
  have hU : IsUnit (Aᴴ * A) := isUnit_conjTranspose_mul_self_of_divRingRank_eq h
  have hmul : (Aᴴ * A) * (A.quatPinv * (A.quatPinv)ᴴ) = 1 := by
    calc (Aᴴ * A) * (A.quatPinv * (A.quatPinv)ᴴ)
        = (Aᴴ * A * A.quatPinv) * (A.quatPinv)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (A.quatPinv * A)ᴴ := by rw [conjTranspose_mul_self_mul_quatPinv, conjTranspose_mul]
      _ = 1 := by rw [quatPinv_mul_self_of_divRingRank_eq h, conjTranspose_one]
  have hinv : Ring.inverse (Aᴴ * A) = A.quatPinv * (A.quatPinv)ᴴ := by
    calc Ring.inverse (Aᴴ * A)
        = Ring.inverse (Aᴴ * A) * ((Aᴴ * A) * (A.quatPinv * (A.quatPinv)ᴴ)) := by
            rw [hmul, Matrix.mul_one]
      _ = (Ring.inverse (Aᴴ * A) * (Aᴴ * A)) * (A.quatPinv * (A.quatPinv)ᴴ) := by
            rw [← Matrix.mul_assoc]
      _ = A.quatPinv * (A.quatPinv)ᴴ := by rw [Ring.inverse_mul_cancel _ hU, Matrix.one_mul]
  calc A.quatPinv
      = A.quatPinv * (A * A.quatPinv) := by rw [← Matrix.mul_assoc, quatPinv_mul_self_mul]
    _ = A.quatPinv * (A * A.quatPinv)ᴴ := by rw [(isHermitian_mul_quatPinv A).eq]
    _ = (A.quatPinv * (A.quatPinv)ᴴ) * Aᴴ := by rw [conjTranspose_mul, Matrix.mul_assoc]
    _ = Ring.inverse (Aᴴ * A) * Aᴴ := by rw [hinv]

/-- If `A : Matrix m n ℍ[ℝ]` has full row rank `A.divRingRank = Fintype.card m`, then its dual
Gram matrix `A * Aᴴ` is invertible. -/
theorem isUnit_self_mul_conjTranspose_of_divRingRank_eq {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m n ℍ[ℝ]} (h : A.divRingRank = Fintype.card m) :
    IsUnit (A * Aᴴ) := by
  rw [isUnit_iff_exists_eq_one_mul]
  refine ⟨(A.quatPinv)ᴴ * A.quatPinv, ?_⟩
  calc ((A.quatPinv)ᴴ * A.quatPinv) * (A * Aᴴ)
      = (A.quatPinv)ᴴ * ((A.quatPinv * A) * Aᴴ) := by simp only [Matrix.mul_assoc]
    _ = (A.quatPinv)ᴴ * ((A.quatPinv * A)ᴴ * Aᴴ) := by rw [(isHermitian_quatPinv_mul A).eq]
    _ = (A.quatPinv)ᴴ * (A * A.quatPinv * A)ᴴ := by
          rw [← conjTranspose_mul A (A.quatPinv * A), ← Matrix.mul_assoc]
    _ = (A.quatPinv)ᴴ * Aᴴ := by rw [mul_quatPinv_mul]
    _ = (A * A.quatPinv)ᴴ := (conjTranspose_mul A A.quatPinv).symm
    _ = 1 := by rw [mul_quatPinv_self_of_divRingRank_eq h, conjTranspose_one]

/-- **Full-row-rank Gram formula for `Matrix.quatPinv`.** If `A.divRingRank = Fintype.card m`,
then `A.quatPinv = Aᴴ * Ring.inverse (A * Aᴴ)`. -/
theorem quatPinv_eq_conjTranspose_mul_ringInverse_of_divRingRank_eq {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m n ℍ[ℝ]} (h : A.divRingRank = Fintype.card m) :
    A.quatPinv = Aᴴ * Ring.inverse (A * Aᴴ) := by
  have hU : IsUnit (A * Aᴴ) := isUnit_self_mul_conjTranspose_of_divRingRank_eq h
  have hmul : ((A.quatPinv)ᴴ * A.quatPinv) * (A * Aᴴ) = 1 := by
    calc ((A.quatPinv)ᴴ * A.quatPinv) * (A * Aᴴ)
        = (A.quatPinv)ᴴ * ((A.quatPinv * A)ᴴ * Aᴴ) := by
            rw [(isHermitian_quatPinv_mul A).eq]; simp only [Matrix.mul_assoc]
      _ = (A.quatPinv)ᴴ * (A * A.quatPinv * A)ᴴ := by
            rw [← conjTranspose_mul A (A.quatPinv * A), ← Matrix.mul_assoc]
      _ = (A * A.quatPinv)ᴴ := by rw [mul_quatPinv_mul, conjTranspose_mul]
      _ = 1 := by rw [mul_quatPinv_self_of_divRingRank_eq h, conjTranspose_one]
  have hinv : Ring.inverse (A * Aᴴ) = (A.quatPinv)ᴴ * A.quatPinv := by
    calc Ring.inverse (A * Aᴴ)
        = (((A.quatPinv)ᴴ * A.quatPinv) * (A * Aᴴ)) * Ring.inverse (A * Aᴴ) := by
            rw [hmul, Matrix.one_mul]
      _ = ((A.quatPinv)ᴴ * A.quatPinv) * ((A * Aᴴ) * Ring.inverse (A * Aᴴ)) := by
            rw [Matrix.mul_assoc]
      _ = (A.quatPinv)ᴴ * A.quatPinv := by rw [Ring.mul_inverse_cancel _ hU, Matrix.mul_one]
  calc A.quatPinv
      = (A.quatPinv * A) * A.quatPinv := (quatPinv_mul_self_mul A).symm
    _ = (A.quatPinv * A)ᴴ * A.quatPinv := by rw [(isHermitian_quatPinv_mul A).eq]
    _ = Aᴴ * ((A.quatPinv)ᴴ * A.quatPinv) := by rw [conjTranspose_mul, Matrix.mul_assoc]
    _ = Aᴴ * Ring.inverse (A * Aᴴ) := by rw [hinv]

end QuatPinvFullRank

/-! ### 5. Concrete `2 × 3` noncommutative quaternionic witness -/

section QuatPinvWitness

/-- Concrete `2 × 3` quaternionic matrix `[[1, i, j], [0, j, i]]` with genuinely noncommuting
imaginary entries `i, j ∈ ℍ[ℝ]` and orthogonal rows over `ℍ[ℝ]`. -/
def quatPinvRectWitnessA : Matrix (Fin 2) (Fin 3) ℍ[ℝ] :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => 1
    | 0, 1 => ⟨0, 1, 0, 0⟩
    | 0, 2 => ⟨0, 0, 1, 0⟩
    | 1, 0 => 0
    | 1, 1 => ⟨0, 0, 1, 0⟩
    | 1, 2 => ⟨0, 1, 0, 0⟩

/-- Explicit `3 × 2` Moore–Penrose pseudoinverse `[[1/3, 0], [-i/3, -j/2], [-j/3, -i/2]]` of
`Matrix.quatPinvRectWitnessA`. -/
noncomputable def quatPinvRectWitnessG : Matrix (Fin 3) (Fin 2) ℍ[ℝ] :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => ⟨1 / 3, 0, 0, 0⟩
    | 0, 1 => 0
    | 1, 0 => ⟨0, -(1 / 3 : ℝ), 0, 0⟩
    | 1, 1 => ⟨0, 0, -(1 / 2 : ℝ), 0⟩
    | 2, 0 => ⟨0, 0, -(1 / 3 : ℝ), 0⟩
    | 2, 1 => ⟨0, -(1 / 2 : ℝ), 0, 0⟩

private lemma quatPinvRectWitnessA_mul_G :
    quatPinvRectWitnessA * quatPinvRectWitnessG = 1 := by
  refine Matrix.ext fun r c ↦ ?_
  fin_cases r <;> fin_cases c <;>
    (apply QuaternionAlgebra.ext <;>
      norm_num [quatPinvRectWitnessA, quatPinvRectWitnessG, Matrix.mul_apply, Fin.sum_univ_three])

private lemma quatPinvRectWitnessG_eq_conjTranspose_mul_diag :
    quatPinvRectWitnessG =
      quatPinvRectWitnessAᴴ *
        diagonal (fun r : Fin 2 ↦
          if r = 0 then (⟨1 / 3, 0, 0, 0⟩ : ℍ[ℝ]) else ⟨1 / 2, 0, 0, 0⟩) := by
  refine Matrix.ext fun r c ↦ ?_
  fin_cases r <;> fin_cases c <;>
    (apply QuaternionAlgebra.ext <;>
      simp [quatPinvRectWitnessA, quatPinvRectWitnessG, mul_diagonal])

/-- Explicit evaluation and full-row-rank properties for `Matrix.quatPinvRectWitnessA`: its
imaginary entries `i` and `j` do not commute, its Moore–Penrose pseudoinverse equals
`Matrix.quatPinvRectWitnessG`, its division-ring rank is `2`, and `A * A.quatPinv = 1` whereas
`A.quatPinv * A ≠ 1`. -/
theorem quatPinv_quatPinvRectWitnessA :
    quatPinvRectWitnessA 0 1 * quatPinvRectWitnessA 0 2 ≠
        quatPinvRectWitnessA 0 2 * quatPinvRectWitnessA 0 1 ∧
      quatPinvRectWitnessA.quatPinv = quatPinvRectWitnessG ∧
      quatPinvRectWitnessA.divRingRank = 2 ∧
      quatPinvRectWitnessA * quatPinvRectWitnessA.quatPinv = 1 ∧
      quatPinvRectWitnessA.quatPinv * quatPinvRectWitnessA ≠ 1 := by
  have hnc : quatPinvRectWitnessA 0 1 * quatPinvRectWitnessA 0 2 ≠
      quatPinvRectWitnessA 0 2 * quatPinvRectWitnessA 0 1 := fun h ↦ by
    have hk := congrArg QuaternionAlgebra.imK h
    dsimp [quatPinvRectWitnessA] at hk
    norm_num at hk
  have hMP : quatPinvRectWitnessA.IsMoorePenroseInverse quatPinvRectWitnessG := by
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [quatPinvRectWitnessA_mul_G, Matrix.one_mul]
    · rw [Matrix.mul_assoc, quatPinvRectWitnessA_mul_G, Matrix.mul_one]
    · rw [quatPinvRectWitnessA_mul_G]
      exact isHermitian_one
    · rw [quatPinvRectWitnessG_eq_conjTranspose_mul_diag, IsHermitian, conjTranspose_mul,
        conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose]
      have hd :
          diagonal (star fun r : Fin 2 ↦
              if r = 0 then (⟨1 / 3, 0, 0, 0⟩ : ℍ[ℝ]) else ⟨1 / 2, 0, 0, 0⟩) =
            diagonal fun r : Fin 2 ↦
              if r = 0 then (⟨1 / 3, 0, 0, 0⟩ : ℍ[ℝ]) else ⟨1 / 2, 0, 0, 0⟩ :=
        congrArg diagonal (funext fun r ↦ by
          rw [Pi.star_apply]
          fin_cases r <;> (apply QuaternionAlgebra.ext <;> simp))
      rw [hd]
      simp only [Matrix.mul_assoc]
  have hpinv : quatPinvRectWitnessA.quatPinv = quatPinvRectWitnessG :=
    quatPinv_eq_iff_isMoorePenroseInverse.mpr hMP
  have hrank : quatPinvRectWitnessA.divRingRank = 2 := by
    apply le_antisymm
    · simpa using divRingRank_le_card_rows quatPinvRectWitnessA
    · calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]).divRingRank := by simp
        _ = (quatPinvRectWitnessA * quatPinvRectWitnessG).divRingRank := by
              rw [quatPinvRectWitnessA_mul_G]
        _ ≤ quatPinvRectWitnessA.divRingRank :=
              divRingRank_mul_le_left quatPinvRectWitnessA quatPinvRectWitnessG
  have hright : quatPinvRectWitnessA * quatPinvRectWitnessA.quatPinv = 1 :=
    mul_quatPinv_self_of_divRingRank_eq (by simpa using hrank)
  have hleft_ne : quatPinvRectWitnessA.quatPinv * quatPinvRectWitnessA ≠ 1 := fun h1 ↦ by
    rw [hpinv] at h1
    have h00 := congrArg QuaternionAlgebra.re (congr_fun₂ h1 0 0)
    simp [quatPinvRectWitnessA, quatPinvRectWitnessG, Matrix.mul_apply, Fin.sum_univ_two] at h00
  exact ⟨hnc, hpinv, hrank, hright, hleft_ne⟩

/-- Existential non-vacuity witness on `Matrix (Fin 2) (Fin 3) ℍ[ℝ]` with noncommuting imaginary
entries, explicit `Matrix.quatPinv`, full row rank `A * A.quatPinv = 1`, and
`A.quatPinv * A ≠ 1`. -/
theorem exists_fin_two_three_quatPinv_noncomm_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℍ[ℝ]) (G : Matrix (Fin 3) (Fin 2) ℍ[ℝ]),
      A 0 1 * A 0 2 ≠ A 0 2 * A 0 1 ∧
      A.quatPinv = G ∧
      A.divRingRank = 2 ∧
      A * A.quatPinv = 1 ∧
      A.quatPinv * A ≠ 1 :=
  ⟨quatPinvRectWitnessA, quatPinvRectWitnessG, quatPinv_quatPinvRectWitnessA⟩

end QuatPinvWitness

end Matrix
