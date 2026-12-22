module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.MatrixCompletion.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Ordered Strictly Positive Compact Singular Value Decomposition

This module formalizes the ordered strictly positive compact singular value decomposition
(compact SVD) of a real `n × m` matrix `A` of inner dimension `r`:
`A = U * diagonal σ * Vᵀ` with orthonormal columns `Uᵀ * U = 1`, `Vᵀ * V = 1`, strictly
positive singular values `0 < σ i`, and non-increasing ordering `Antitone σ`.

## Main Definitions and Results

- `Matrix.IsOrderedPosCompactSVD`: predicate asserting that `(U, σ, V)` forms an ordered
  strictly positive compact SVD of `A` of inner dimension `r`.
- `Matrix.isOrderedPosCompactSVD_iff_isPosCompactSVD_and_antitone`: characterization as a
  positive compact SVD (`Matrix.IsPosCompactSVD`) with antitone singular values.
- `Matrix.exists_isOrderedPosCompactSVD`: existence of an ordered strictly positive compact
  SVD of inner dimension `A.rank` for every real matrix `A`.
- `Matrix.orderedPosSVDU`, `Matrix.orderedPosSVDSigma`, `Matrix.orderedPosSVDV`: canonical
  choice extractors for the factors and singular values.
- `Matrix.IsOrderedPosCompactSVD.rank_eq`, `Matrix.IsOrderedPosCompactSVD.tikhonovMatrix_eq`,
  `Matrix.IsOrderedPosCompactSVD.pinv_eq`,
  `Matrix.IsOrderedPosCompactSVD.mul_transpose_eq_mul_pinv`,
  `Matrix.IsOrderedPosCompactSVD.mul_transpose_mulVec_eq_self_iff`,
  `Matrix.IsOrderedPosCompactSVD.col_mem_range`,
  `Matrix.IsOrderedPosCompactSVD.sum_sq_transpose_mulVec_le`, and
  `Matrix.IsOrderedPosCompactSVD.sigma_eq_singularValues`: rank, Tikhonov regularization,
  Moore–Penrose pseudoinverse, column-space projection, Bessel-type norm inequality, and
  identification with operator singular values.
- `Matrix.exists_isOrderedPosCompactSVD_fin_two` and
  `Matrix.exists_not_isOrderedPosCompactSVD_fin_two`: non-degenerate positive and negative
  `2 × 2` witnesses.

All proofs use standard Lean axioms.

## References

* Dimitrios G. Patsatzis, Alessandro Della Pia, Lucia Russo, Constantinos Siettos, *RANDSMAPs:
  Random-Feature/multi-Scale Neural Decoders with Mass Preservation*, arXiv:2601.14794 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open Filter
open scoped InnerProductSpace Topology

local instance instStarOrderedRingReal : StarOrderedRing ℝ := RCLike.toStarOrderedRing

/-- An ordered strictly positive compact singular value decomposition of a real `n × m` matrix
`A` of inner dimension `r`: `A = U * diagonal σ * Vᵀ` with orthonormal columns `Uᵀ * U = 1`
and `Vᵀ * V = 1`, strictly positive singular values `∀ i, 0 < σ i`, and non-increasing
ordering `Antitone σ`. -/
@[expose] def IsOrderedPosCompactSVD {n m r : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ) (V : Matrix (Fin m) (Fin r) ℝ) : Prop :=
  A = U * diagonal σ * Vᵀ ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 < σ i) ∧ Antitone σ

/-- Definitional expansion of `Matrix.IsOrderedPosCompactSVD`. -/
theorem isOrderedPosCompactSVD_def {n m r : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ) (V : Matrix (Fin m) (Fin r) ℝ) :
    IsOrderedPosCompactSVD A U σ V ↔
      A = U * diagonal σ * Vᵀ ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 < σ i) ∧ Antitone σ :=
  Iff.rfl

/-- Unfolding lemma for `Matrix.IsOrderedPosCompactSVD`. -/
@[simp, grind =] theorem isOrderedPosCompactSVD_iff {n m r : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ) (V : Matrix (Fin m) (Fin r) ℝ) :
    IsOrderedPosCompactSVD A U σ V ↔
      A = U * diagonal σ * Vᵀ ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 < σ i) ∧ Antitone σ :=
  Iff.rfl

/-- Factorization identity `A = U * diagonal σ * Vᵀ` for an ordered positive compact SVD. -/
theorem IsOrderedPosCompactSVD.eq_mul {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsOrderedPosCompactSVD A U σ V) : A = U * diagonal σ * Vᵀ :=
  h.1

/-- Left column orthonormality `Uᵀ * U = 1` for an ordered positive compact SVD. -/
theorem IsOrderedPosCompactSVD.left_orth {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsOrderedPosCompactSVD A U σ V) : Uᵀ * U = 1 :=
  h.2.1

/-- Right column orthonormality `Vᵀ * V = 1` for an ordered positive compact SVD. -/
theorem IsOrderedPosCompactSVD.right_orth {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsOrderedPosCompactSVD A U σ V) : Vᵀ * V = 1 :=
  h.2.2.1

/-- Strict positivity `0 < σ i` of every singular value in an ordered positive compact SVD. -/
theorem IsOrderedPosCompactSVD.pos_sv {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsOrderedPosCompactSVD A U σ V) (i : Fin r) : 0 < σ i :=
  h.2.2.2.1 i

/-- Non-increasing monotonicity `Antitone σ` of singular values in an ordered positive
compact SVD. -/
theorem IsOrderedPosCompactSVD.antitone_sv {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsOrderedPosCompactSVD A U σ V) : Antitone σ :=
  h.2.2.2.2

/-- Transposing an ordered positive compact SVD of `A` yields one of `Aᵀ`. -/
theorem IsOrderedPosCompactSVD.transpose {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsOrderedPosCompactSVD A U σ V) : IsOrderedPosCompactSVD Aᵀ V σ U := by
  rcases h with ⟨hA, hU, hV, hσ, hanti⟩
  refine ⟨?_, hV, hU, hσ, hanti⟩
  rw [hA]
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- Forget the ordering to obtain a `Matrix.IsPosCompactSVD`. -/
theorem IsOrderedPosCompactSVD.toIsPosCompactSVD {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsOrderedPosCompactSVD A U σ V) : IsPosCompactSVD U σ V A :=
  ⟨h.left_orth, h.right_orth, h.pos_sv, h.eq_mul⟩

/-- Equivalence between `Matrix.IsOrderedPosCompactSVD` and `Matrix.IsPosCompactSVD` paired with
antitone singular values. -/
theorem isOrderedPosCompactSVD_iff_isPosCompactSVD_and_antitone {n m r : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (U : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ)
    (V : Matrix (Fin m) (Fin r) ℝ) :
    IsOrderedPosCompactSVD A U σ V ↔ IsPosCompactSVD U σ V A ∧ Antitone σ := by
  constructor
  · intro h
    exact ⟨h.toIsPosCompactSVD, h.antitone_sv⟩
  · rintro ⟨⟨hU, hV, hσ, hA⟩, hanti⟩
    exact ⟨hA, hU, hV, hσ, hanti⟩

/-- Every real `n × m` matrix `A` admits an ordered strictly positive compact SVD of inner
dimension `A.rank`. -/
theorem exists_isOrderedPosCompactSVD {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    ∃ (U : Matrix (Fin n) (Fin A.rank) ℝ) (σ : Fin A.rank → ℝ) (V : Matrix (Fin m) (Fin A.rank) ℝ),
      IsOrderedPosCompactSVD A U σ V := by
  let D := canonicalThinSVD A
  have hD : D.IsOrderedThinSVD A := isOrderedThinSVD_canonicalThinSVD A
  have hr_le : A.rank ≤ min n m :=
    le_min (by simpa only [Fintype.card_fin] using A.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using A.rank_le_card_width)
  let emb : Fin A.rank → Fin (min n m) := Fin.castLE hr_le
  let U : Matrix (Fin n) (Fin A.rank) ℝ := D.U.submatrix id emb
  let σ : Fin A.rank → ℝ := fun i ↦ D.s (emb i)
  let V : Matrix (Fin m) (Fin A.rank) ℝ := D.V.submatrix id emb
  refine ⟨U, σ, V, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    have hAij : A i j = ∑ k : Fin (min n m), D.U i k * D.s k * D.V j k := by
      have h0 := congrFun (congrFun hD.1.2.2.2 i) j
      simpa only [CompactSVD.eval_apply] using h0
    rw [hAij, Matrix.mul_apply]
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin (min n m))),
        k ∉ Finset.univ.image emb → D.U i k * D.s k * D.V j k = 0 := by
      intro k _ hk
      have hnotlt : ¬ (k : ℕ) < A.rank := by
        intro hlt
        exact hk (Finset.mem_image.mpr ⟨⟨k, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have hs0 : D.s k = 0 := le_antisymm
        (not_lt.mp fun hpos ↦ hnotlt ((hD.singularValues_pos_iff_lt_rank k).mp hpos))
        (hD.1.2.2.1 k)
      simp only [hs0, mul_zero, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero]
    rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hr_le hab)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [U, σ, V, emb, Matrix.submatrix_apply, id_eq, Matrix.mul_diagonal,
      Matrix.transpose_apply, mul_assoc]
  · ext k₁ k₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot := hD.1.dotProduct_col_U (emb k₁) (emb k₂)
    have hinj : emb k₁ = emb k₂ ↔ k₁ = k₂ := (Fin.castLE_injective hr_le).eq_iff
    simpa only [U, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, dotProduct, hinj]
      using hdot
  · ext k₁ k₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot := hD.1.dotProduct_col_V (emb k₁) (emb k₂)
    have hinj : emb k₁ = emb k₂ ↔ k₁ = k₂ := (Fin.castLE_injective hr_le).eq_iff
    simpa only [V, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, dotProduct, hinj]
      using hdot
  · intro i
    exact (hD.singularValues_pos_iff_lt_rank (emb i)).mpr i.isLt
  · intro a b hab
    exact hD.2 hab

/-- Canonical left singular-vector matrix `U` of an ordered positive compact SVD of `A`. -/
noncomputable def orderedPosSVDU {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin A.rank) ℝ :=
  (exists_isOrderedPosCompactSVD A).choose

/-- Canonical strictly positive antitone singular-value vector `σ` of `A`. -/
noncomputable def orderedPosSVDSigma {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Fin A.rank → ℝ :=
  (exists_isOrderedPosCompactSVD A).choose_spec.choose

/-- Canonical right singular-vector matrix `V` of an ordered positive compact SVD of `A`. -/
noncomputable def orderedPosSVDV {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin m) (Fin A.rank) ℝ :=
  (exists_isOrderedPosCompactSVD A).choose_spec.choose_spec.choose

/-- The canonical triple `(orderedPosSVDU A, orderedPosSVDSigma A, orderedPosSVDV A)` is an
ordered strictly positive compact SVD of `A`. -/
theorem isOrderedPosCompactSVD_orderedPosSVD {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    IsOrderedPosCompactSVD A (orderedPosSVDU A) (orderedPosSVDSigma A) (orderedPosSVDV A) :=
  (exists_isOrderedPosCompactSVD A).choose_spec.choose_spec.choose_spec

/-- The inner dimension `r` of any ordered positive compact SVD of `A` equals `A.rank`. -/
theorem IsOrderedPosCompactSVD.rank_eq {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsOrderedPosCompactSVD A U σ V) : A.rank = r :=
  h.toIsPosCompactSVD.rank_eq

/-- The inner dimension `r` of any ordered positive compact SVD of `A` is at most `min n m`. -/
theorem IsOrderedPosCompactSVD.rank_le_min {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsOrderedPosCompactSVD A U σ V) : r ≤ min n m := by
  rw [← h.rank_eq]
  exact le_min (by simpa only [Fintype.card_fin] using A.rank_le_card_height)
    (by simpa only [Fintype.card_fin] using A.rank_le_card_width)

private lemma diagonal_mul_diagonal_inv_eq_one {r : ℕ} {σ : Fin r → ℝ} (hσ : ∀ i, 0 < σ i) :
    diagonal σ * diagonal (fun i ↦ (σ i)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal]
  convert diagonal_one (n := Fin r) (α := ℝ) with i
  exact mul_inv_cancel₀ (hσ i).ne'

/-- Explicit SVD formula for the Tikhonov-regularized pseudoinverse `A.tikhonovMatrix lam` for
every `lam > 0`. -/
theorem IsOrderedPosCompactSVD.tikhonovMatrix_eq {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsOrderedPosCompactSVD A U σ V) {lam : ℝ} (hlam : 0 < lam) :
    A.tikhonovMatrix lam = V * diagonal (fun i ↦ σ i / (σ i ^ 2 + lam)) * Uᵀ := by
  let d : Fin r → ℝ := fun i ↦ σ i / (σ i ^ 2 + lam)
  have hunit : IsUnit (Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
      isUnit_conjTranspose_mul_self_add_smul_one A hlam
  have hmul : (Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) * (V * diagonal d * Uᵀ) = Aᵀ := by
    have hAtA : Aᵀ * A = V * diagonal (fun i ↦ σ i ^ 2) * Vᵀ := by
      rw [h.eq_mul]
      simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ, h.left_orth, Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal σ), diagonal_mul_diagonal]
      congr 2
      ext i
      simp only [Matrix.diagonal_apply, sq]
    rw [Matrix.add_mul, hAtA]
    have hterm1 : (V * diagonal (fun i ↦ σ i ^ 2) * Vᵀ) * (V * diagonal d * Uᵀ) =
        V * diagonal (fun i ↦ σ i ^ 2 * d i) * Uᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᵀ, h.right_orth, Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have hterm2 : (lam • (1 : Matrix (Fin m) (Fin m) ℝ)) * (V * diagonal d * Uᵀ) =
        V * diagonal (fun i ↦ lam * d i) * Uᵀ := by
      ext j k
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Finset.mul_sum,
        mul_assoc, mul_left_comm]
    rw [hterm1, hterm2, ← Matrix.add_mul, ← Matrix.mul_add]
    have hdiag : (diagonal fun i ↦ σ i ^ 2 * d i) + (diagonal fun i ↦ lam * d i) = diagonal σ := by
      ext i j
      simp only [Matrix.add_apply, Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij
        have hpos : σ i ^ 2 + lam ≠ 0 := by positivity
        calc
          σ i ^ 2 * d i + lam * d i = (σ i ^ 2 + lam) * d i := by ring
          _ = σ i := by simp only [d, mul_div_cancel₀ _ hpos]
      · simp
    rw [hdiag, h.eq_mul]
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  rw [tikhonovMatrix_def]
  simp only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
  have hdet : IsUnit (Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  calc
    (Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ * Aᵀ
      = (Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *
          ((Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ)) * (V * diagonal d * Uᵀ)) := by
        rw [hmul]
    _ = ((Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ *
          (Aᵀ * A + lam • (1 : Matrix (Fin m) (Fin m) ℝ))) * (V * diagonal d * Uᵀ) := by
        rw [← Matrix.mul_assoc]
    _ = V * diagonal d * Uᵀ := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Explicit SVD formula `A.pinv = V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ` for the
Moore–Penrose pseudoinverse. -/
theorem IsOrderedPosCompactSVD.pinv_eq {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsOrderedPosCompactSVD A U σ V) :
    A.pinv = V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ := by
  have hlim1 : Tendsto (fun lam : ℝ ↦ A.tikhonovMatrix lam) (𝓝[>] 0) (𝓝 A.pinv) :=
    tendsto_tikhonovMatrix_nhdsWithin_zero A
  have hcont_diag : ContinuousAt (fun lam : ℝ ↦ diagonal (fun i ↦ σ i / (σ i ^ 2 + lam))) 0 := by
    refine continuousAt_pi.mpr fun a ↦ continuousAt_pi.mpr fun b ↦ ?_
    simp only [Matrix.diagonal_apply]
    split_ifs with hab
    · subst hab
      have hpos_a := h.pos_sv a
      have hden : σ a ^ 2 + 0 ≠ 0 := by positivity
      exact continuousAt_const.div (continuousAt_const.add continuousAt_id) hden
    · exact continuousAt_const
  have hcont_map : Continuous (fun M : Matrix (Fin r) (Fin r) ℝ ↦ V * M * Uᵀ) := by
    refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
    simp only [Matrix.mul_apply]
    fun_prop
  have hcont : ContinuousAt
      (fun lam : ℝ ↦ V * diagonal (fun i ↦ σ i / (σ i ^ 2 + lam)) * Uᵀ) 0 :=
    hcont_map.continuousAt.comp hcont_diag
  have hval0 : V * diagonal (fun i ↦ σ i / (σ i ^ 2 + 0)) * Uᵀ =
      V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ := by
    congr 2
    ext i
    simp only [Matrix.diagonal_apply]
    split_ifs with hi
    · subst hi
      rw [add_zero, sq, div_mul_eq_div_div, div_self (h.pos_sv i).ne', one_div]
    · rfl
  have hlim2 : Tendsto (fun lam : ℝ ↦ V * diagonal (fun i ↦ σ i / (σ i ^ 2 + lam)) * Uᵀ)
      (𝓝[>] 0) (𝓝 (V * diagonal (fun i ↦ (σ i)⁻¹) * Uᵀ)) := by
    rw [← hval0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun lam : ℝ ↦ A.tikhonovMatrix lam) =ᶠ[𝓝[>] 0]
      (fun lam : ℝ ↦ V * diagonal (fun i ↦ σ i / (σ i ^ 2 + lam)) * Uᵀ) :=
    eventually_nhdsWithin_of_forall fun _ hlam ↦ h.tikhonovMatrix_eq hlam
  exact tendsto_nhds_unique hlim1 (hlim2.congr' hev.symm)

/-- The orthogonal projector `U * Uᵀ` onto the column space of `A` equals `A * A.pinv`. -/
theorem IsOrderedPosCompactSVD.mul_transpose_eq_mul_pinv {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsOrderedPosCompactSVD A U σ V) :
    U * Uᵀ = A * A.pinv := by
  rw [h.pinv_eq, h.eq_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᵀ, h.right_orth, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal σ), diagonal_mul_diagonal_inv_eq_one h.pos_sv, Matrix.one_mul]

/-- The orthogonal projector `V * Vᵀ` onto the row space of `A` equals `A.pinv * A`. -/
theorem IsOrderedPosCompactSVD.transpose_mul_eq_pinv_mul {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsOrderedPosCompactSVD A U σ V) :
    V * Vᵀ = A.pinv * A := by
  rw [h.pinv_eq, h.eq_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᵀ, h.left_orth, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
  have hid : diagonal (fun i ↦ (σ i)⁻¹ * σ i) = (1 : Matrix (Fin r) (Fin r) ℝ) := by
    convert diagonal_one (n := Fin r) (α := ℝ) with i
    exact inv_mul_cancel₀ (h.pos_sv i).ne'
  rw [hid, Matrix.one_mul]

/-- Fixed-point characterization of the column space of `A`: `(U * Uᵀ) *ᵥ y = y` if and only
if `y` lies in the range of `A *ᵥ ·`. -/
theorem IsOrderedPosCompactSVD.mul_transpose_mulVec_eq_self_iff {n m r : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin m) (Fin r) ℝ} (h : IsOrderedPosCompactSVD A U σ V) (y : Fin n → ℝ) :
    (U * Uᵀ) *ᵥ y = y ↔ ∃ x : Fin m → ℝ, A *ᵥ x = y := by
  constructor
  · intro hy
    refine ⟨A.pinv *ᵥ y, ?_⟩
    rw [mulVec_mulVec, ← h.mul_transpose_eq_mul_pinv, hy]
  · rintro ⟨x, rfl⟩
    rw [mulVec_mulVec]
    congr 1
    rw [h.eq_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ, h.left_orth, Matrix.one_mul]

/-- Every left singular vector `U.col k` lies in the column space `LinearMap.range A.mulVecLin`. -/
theorem IsOrderedPosCompactSVD.col_mem_range {n m r : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (h : IsOrderedPosCompactSVD A U σ V) (k : Fin r) :
    U.col k ∈ LinearMap.range A.mulVecLin := by
  rw [LinearMap.mem_range]
  refine (h.mul_transpose_mulVec_eq_self_iff (U.col k)).mp ?_
  ext i
  have hcol : ((U * Uᵀ) * U) i k = U i k := by rw [Matrix.mul_assoc, h.left_orth, Matrix.mul_one]
  simpa only [Matrix.mul_apply, mulVec, dotProduct, Matrix.col_apply] using hcol

/-- Bessel-type norm inequality for the orthonormal columns of `U`:
`∑ k, ((Uᵀ *ᵥ y) k) ^ 2 ≤ ∑ i, y i ^ 2`. -/
theorem IsOrderedPosCompactSVD.sum_sq_transpose_mulVec_le {n m r : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin m) (Fin r) ℝ} (h : IsOrderedPosCompactSVD A U σ V) (y : Fin n → ℝ) :
    ∑ k : Fin r, ((Uᵀ *ᵥ y) k) ^ 2 ≤ ∑ i : Fin n, y i ^ 2 := by
  let p : Fin n → ℝ := (U * Uᵀ) *ᵥ y
  have hnonneg : 0 ≤ ∑ i : Fin n, (y i - p i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hp_eq : ∀ i : Fin n, p i = ∑ k : Fin r, U i k * (Uᵀ *ᵥ y) k := by
    intro i
    dsimp only [p]
    rw [← mulVec_mulVec]
    simp only [mulVec, dotProduct]
  have hp1 : ∑ i : Fin n, y i * p i = ∑ k : Fin r, ((Uᵀ *ᵥ y) k) ^ 2 := by
    calc
      ∑ i : Fin n, y i * p i
        = ∑ i : Fin n, ∑ k : Fin r, (U i k * y i) * (Uᵀ *ᵥ y) k := by
          refine Finset.sum_congr rfl fun (i : Fin n) _ ↦ ?_
          rw [hp_eq i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun (k : Fin r) _ ↦ by ring
      _ = ∑ k : Fin r, (∑ i : Fin n, Uᵀ k i * y i) * (Uᵀ *ᵥ y) k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun (k : Fin r) _ ↦ ?_
          simp only [Finset.sum_mul, Matrix.transpose_apply]
      _ = ∑ k : Fin r, ((Uᵀ *ᵥ y) k) ^ 2 := by
          refine Finset.sum_congr rfl fun (k : Fin r) _ ↦ ?_
          simp only [mulVec, dotProduct, sq]
  have hp2 : ∑ i : Fin n, p i ^ 2 = ∑ k : Fin r, ((Uᵀ *ᵥ y) k) ^ 2 := by
    calc
      ∑ i : Fin n, p i ^ 2
        = ∑ i : Fin n, (∑ k₁ : Fin r, U i k₁ * (Uᵀ *ᵥ y) k₁) *
            (∑ k₂ : Fin r, U i k₂ * (Uᵀ *ᵥ y) k₂) := by
          refine Finset.sum_congr rfl fun (i : Fin n) _ ↦ ?_
          rw [hp_eq i, sq]
      _ = ∑ k₁ : Fin r, ∑ k₂ : Fin r,
            ((Uᵀ *ᵥ y) k₁ * (Uᵀ *ᵥ y) k₂) * (∑ i : Fin n, U i k₁ * U i k₂) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun (k₁ : Fin r) _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun (k₂ : Fin r) _ ↦
            Finset.sum_congr rfl fun (i : Fin n) _ ↦ ?_
          ring
      _ = ∑ k₁ : Fin r, ∑ k₂ : Fin r,
            ((Uᵀ *ᵥ y) k₁ * (Uᵀ *ᵥ y) k₂) * (if k₁ = k₂ then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun (k₁ : Fin r) _ ↦
            Finset.sum_congr rfl fun (k₂ : Fin r) _ ↦ ?_
          have horth := congrFun (congrFun h.left_orth k₁) k₂
          have hsum : ∑ i : Fin n, U i k₁ * U i k₂ = if k₁ = k₂ then (1 : ℝ) else 0 := by
            simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using horth
          rw [hsum]
      _ = ∑ k : Fin r, ((Uᵀ *ᵥ y) k) ^ 2 := by
          refine Finset.sum_congr rfl fun (k₁ : Fin r) _ ↦ ?_
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
  have hexp : ∑ i : Fin n, (y i - p i) ^ 2 =
      ∑ i : Fin n, y i ^ 2 - ∑ k : Fin r, ((Uᵀ *ᵥ y) k) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp2]
    have htwo : ∑ i : Fin n, 2 * y i * p i = 2 * ∑ k : Fin r, ((Uᵀ *ᵥ y) k) ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, hp1]
    rw [htwo]
    ring
  linarith

private lemma sigma_eq_singularValues_of_le {n m r : ℕ} (hmn : m ≤ n)
    {A : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin m) (Fin r) ℝ} (h : IsOrderedPosCompactSVD A U σ V) (i : Fin r) :
    σ i = (toEuclideanLin A).singularValues
      (Fin.castLE (IsOrderedPosCompactSVD.rank_le_min h) i) := by
  have hrm : r ≤ m := le_trans (IsOrderedPosCompactSVD.rank_le_min h) (min_le_right n m)
  let _ : Nonempty (Fin m) := ⟨Fin.castLE hrm i⟩
  let sSet : Set (Fin m) := {k : Fin m | (k : ℕ) < r}
  let v₀ : Fin m → EuclideanSpace ℝ (Fin m) := fun k ↦
    if hk : (k : ℕ) < r then WithLp.toLp 2 (fun j ↦ V j ⟨k, hk⟩) else 0
  have hv_ortho : Orthonormal ℝ (sSet.domRestrict v₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    change (k₁ : ℕ) < r at hk₁
    change (k₂ : ℕ) < r at hk₂
    have hdot : dotProduct (fun j ↦ V j ⟨k₁, hk₁⟩) (fun j ↦ V j ⟨k₂, hk₂⟩) =
        if (⟨k₁, hk₁⟩ : Fin r) = ⟨k₂, hk₂⟩ then 1 else 0 := by
      have hent := congrFun (congrFun h.right_orth ⟨k₁, hk₁⟩) ⟨k₂, hk₂⟩
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using hent
    have heq_iff : ((⟨k₁, hk₁⟩ : Fin r) = ⟨k₂, hk₂⟩) ↔ ((⟨k₁, hk₁⟩ : sSet) = ⟨k₂, hk₂⟩) := by
      simp only [Fin.mk.injEq, Subtype.mk.injEq, Fin.val_eq_val]
    simp only [Set.domRestrict_apply, v₀, hk₁, hk₂, ↓reduceDIte, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    simpa only [dotProduct, mul_comm, heq_iff] using hdot
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  let s' : Fin m → ℝ := fun k ↦ if hk : (k : ℕ) < r then σ ⟨k, hk⟩ else 0
  have hs'_nonneg : ∀ k : Fin m, 0 ≤ s' k := by
    intro k
    simp only [s']
    split_ifs with hk
    · exact (h.pos_sv ⟨k, hk⟩).le
    · exact le_rfl
  have hs'_anti : Antitone s' := by
    intro k₁ k₂ hk
    simp only [s']
    split_ifs with h₂ h₁ h₁
    · exact h.antitone_sv hk
    · exfalso; exact h₁ (lt_of_le_of_lt hk h₂)
    · exact (h.pos_sv ⟨k₁, h₁⟩).le
    · exact le_rfl
  have heig : ∀ k : Fin m,
      (LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A) (b k) =
        ((s' k ^ 2 : ℝ) : ℝ) • b k := by
    intro k
    rw [LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
    by_cases hk : (k : ℕ) < r
    · let a : Fin r := ⟨k, hk⟩
      have hbk : b k = WithLp.toLp 2 (fun j ↦ V j a) := by
        have hkmem : k ∈ sSet := hk
        rw [hb k hkmem]
        simp only [v₀, hk, ↓reduceDIte, a]
      have hsk : s' k = σ a := by simp only [s', hk, ↓reduceDIte, a]
      rw [hbk, hsk]
      ext j
      have hgram : (Aᵀ * A) *ᵥ (fun l ↦ V l a) = (σ a ^ 2) • (fun l ↦ V l a) := by
        have hAtA : Aᵀ * A = V * diagonal (fun t ↦ σ t ^ 2) * Vᵀ := by
          rw [h.eq_mul]
          simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᵀ, h.left_orth, Matrix.one_mul,
            ← Matrix.mul_assoc (diagonal σ), diagonal_mul_diagonal]
          congr 2
          ext t
          simp only [Matrix.diagonal_apply, sq]
        rw [hAtA, ← mulVec_mulVec, ← mulVec_mulVec]
        have hVta : Vᵀ *ᵥ (fun l ↦ V l a) = Pi.single a 1 := by
          ext t
          have hent := congrFun (congrFun h.right_orth t) a
          simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, mulVec,
            dotProduct, Pi.single_apply, eq_comm] using hent
        rw [hVta]
        ext l
        simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, mul_comm]
      have hgram_j := congrFun hgram j
      simpa only [toEuclideanLin, toLpLin_apply, mulVec_mulVec, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_smul, WithLp.ofLp_toLp] using hgram_j
    · have hs0 : s' k = 0 := by simp only [s', hk, ↓reduceDIte]
      rw [hs0]
      norm_num
      have horth : ∀ a : Fin r, (Vᵀ *ᵥ (b k).ofLp) a = 0 := by
        intro a
        let ka : Fin m := Fin.castLE hrm a
        have hkamem : ka ∈ sSet := a.isLt
        have hne : ka ≠ k := fun h_eq ↦ hk (h_eq ▸ a.isLt)
        have hinner : ⟪b ka, b k⟫_ℝ = 0 := b.orthonormal.inner_eq_zero hne
        have hbka : b ka = WithLp.toLp 2 (fun j ↦ V j a) := by
          rw [hb ka hkamem]
          simp only [v₀, ka, Fin.val_castLE, a.isLt, ↓reduceDIte]
        rw [hbka] at hinner
        simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVec,
          Matrix.transpose_apply, dotProduct, mul_comm] using hinner
      ext j
      have hAtA : Aᵀ * A = V * diagonal (fun t ↦ σ t ^ 2) * Vᵀ := by
        rw [h.eq_mul]
        simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᵀ, h.left_orth, Matrix.one_mul,
          ← Matrix.mul_assoc (diagonal σ), diagonal_mul_diagonal]
        congr 2
        ext t
        simp only [Matrix.diagonal_apply, sq]
      have hzero_vec : (Aᵀ * A) *ᵥ (b k).ofLp = 0 := by
        rw [hAtA, ← mulVec_mulVec, ← mulVec_mulVec]
        have hVt0 : Vᵀ *ᵥ (b k).ofLp = 0 := funext horth
        rw [hVt0, mulVec_zero, mulVec_zero]
      simpa only [toEuclideanLin, toLpLin_apply, mulVec_mulVec, WithLp.ofLp_toLp,
        WithLp.ofLp_zero, Pi.zero_apply] using congrFun hzero_vec j
  have hanti_sq : Antitone (fun k : Fin m ↦ s' k ^ 2) :=
    fun a b hab ↦ pow_le_pow_left₀ (hs'_nonneg b) (hs'_anti hab) 2
  let k₀ : Fin m := Fin.castLE hrm i
  have hsq : (toEuclideanLin A).singularValues k₀ ^ 2 = s' k₀ ^ 2 :=
    (toEuclideanLin A).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti_sq heig k₀
  have hval : s' k₀ = (toEuclideanLin A).singularValues k₀ :=
    (sq_eq_sq₀ (hs'_nonneg k₀) ((toEuclideanLin A).singularValues_nonneg k₀)).mp hsq.symm
  have hcast_eq : (Fin.castLE (IsOrderedPosCompactSVD.rank_le_min h) i : Fin (min n m)) =
      Fin.cast (min_eq_right hmn).symm k₀ := Fin.ext rfl
  have hk₀_eq : s' k₀ = σ i := by simp only [s', k₀, Fin.val_castLE, i.isLt, ↓reduceDIte]
  rw [← hk₀_eq, hval, hcast_eq]
  congr 1

/-- The `i`-th singular value `σ i` of any ordered positive compact SVD of `A` equals the
`i`-th operator singular value `(toEuclideanLin A).singularValues`. -/
theorem IsOrderedPosCompactSVD.sigma_eq_singularValues {n m r : ℕ}
    {A : Matrix (Fin n) (Fin m) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ}
    {V : Matrix (Fin m) (Fin r) ℝ} (h : IsOrderedPosCompactSVD A U σ V) (i : Fin r) :
    σ i = (toEuclideanLin A).singularValues
      (Fin.castLE (IsOrderedPosCompactSVD.rank_le_min h) i) := by
  rcases le_total m n with hmn | hnm
  · exact sigma_eq_singularValues_of_le hmn h i
  · have ht := sigma_eq_singularValues_of_le hnm h.transpose i
    have hadj : (toEuclideanLin Aᵀ).singularValues = (toEuclideanLin A).singularValues := by
      rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.singularValues_adjoint]
    rw [hadj] at ht
    exact ht

/-- Non-degenerate `2 × 2` positive witness with distinct singular values `2 > 1 > 0` and
non-trivial orthogonal factors `U ≠ 1`, `V ≠ 1`. -/
theorem exists_isOrderedPosCompactSVD_fin_two :
    ∃ (A U V : Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ),
      A ≠ 0 ∧ U ≠ 1 ∧ V ≠ 1 ∧ σ ⟨1, by decide⟩ < σ ⟨0, by decide⟩ ∧
        IsOrderedPosCompactSVD A U σ V := by
  let U : Matrix (Fin 2) (Fin 2) ℝ := !![(3 : ℝ) / 5, -(4 : ℝ) / 5; (4 : ℝ) / 5, (3 : ℝ) / 5]
  let σ : Fin 2 → ℝ := ![2, 1]
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(5 : ℝ) / 13, -(12 : ℝ) / 13; (12 : ℝ) / 13, (5 : ℝ) / 13]
  let A : Matrix (Fin 2) (Fin 2) ℝ := U * diagonal σ * Vᵀ
  refine ⟨A, U, V, σ, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro hA0
    have h00 := congrFun (congrFun hA0 ⟨0, by decide⟩) ⟨0, by decide⟩
    simp only [A, U, V, σ, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.zero_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h00
    norm_num at h00
  · intro hU1
    have h00 := congrFun (congrFun hU1 ⟨0, by decide⟩) ⟨0, by decide⟩
    simp only [U, Matrix.one_apply] at h00
    norm_num at h00
  · intro hV1
    have h00 := congrFun (congrFun hV1 ⟨0, by decide⟩) ⟨0, by decide⟩
    simp only [V, Matrix.one_apply] at h00
    norm_num at h00
  · simp only [σ]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro i
    fin_cases i <;> simp [σ]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [σ]

/-- Non-degenerate `2 × 2` negative witness: a positive unordered compact SVD with
`0 < σ 0 < σ 1` fails `Matrix.IsOrderedPosCompactSVD` due to non-monotonicity of `σ`. -/
theorem exists_not_isOrderedPosCompactSVD_fin_two :
    ∃ (A U V : Matrix (Fin 2) (Fin 2) ℝ) (σ : Fin 2 → ℝ),
      A = U * diagonal σ * Vᵀ ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ (∀ i, 0 < σ i) ∧
        ¬ IsOrderedPosCompactSVD A U σ V := by
  let σ : Fin 2 → ℝ := ![1, 2]
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal σ
  refine ⟨A, 1, 1, σ, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [A, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  · simp only [Matrix.transpose_one, Matrix.one_mul]
  · simp only [Matrix.transpose_one, Matrix.one_mul]
  · intro i
    fin_cases i <;> simp [σ]
  · intro h
    have hanti := h.antitone_sv (show (⟨0, by decide⟩ : Fin 2) ≤ ⟨1, by decide⟩ by decide)
    simp only [σ] at hanti
    norm_num at hanti

end Matrix
