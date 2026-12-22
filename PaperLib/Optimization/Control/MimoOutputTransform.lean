module

public import PaperLib.Optimization.Control.MimoRelativeDegree

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# MIMO Output Transformation, Block-Upper-Triangular RREF, and Rank Criteria

Algebraic characterization of the existence and parameterization of nonsingular output
transformations `Ty : Matrix (Fin m) (Fin m) K` yielding a regular relative degree for a square
multi-input multi-output (MIMO) linear time-invariant system `(A, B, C)` with
`A : Matrix (Fin n) (Fin n) K`, `B : Matrix (Fin n) (Fin m) K`, and
`C : Matrix (Fin m) (Fin n) K`.

## Main declarations

- `Matrix.IsInvertibleBlockUpperTriangular`: invertible block upper-triangular matrices with
  unit determinant and group-like closure (`det_eq`, `isUnit_det`, `one`, `mul`, `inv`).
- `Matrix.outputControllabilityIndex`: least `1 ≤ i ≤ n` reaching full rank `m`, with
  monotonicity and left-multiplication invariance.
- `Matrix.hasRegularRelativeDegree_mul_left_iff_rref`: block-column RREF criterion.
- `Matrix.hasRegularRelativeDegree_mul_left_iff_of_blockUpper`,
  `Matrix.hasMimoRelativeDegree_le_of_blockUpper`,
  `Matrix.card_filter_eq_of_hasRegularRelativeDegreeWith_of_blockUpper`: full parameterization
  `Ty = P_σ * U * T_tilde` and uniqueness of the relative-degree multiset.
- `Matrix.disjoint_span_range_of_blockUpper_outputControllability`,
  `Matrix.rank_invertibilityMatrix_le_sum_rank_outputControllabilityMatrix`,
  `Matrix.hasRegularRelativeDegree_mul_left_iff_rank`,
  `Matrix.hasRegularRelativeDegree_mul_left_iff_rank_outputControllabilityIndex`: disjointness and
  invertibility-matrix rank criteria at `n` and `outputControllabilityIndex A B C`.

## References

* Shida Cao, Bin Zhou, Guang-Ren Duan, *Determination of the output injection of invertible
  linear systems for guaranteeing a regular relative degree*, arXiv:2609.20018 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Part 1: Invertible Block Upper-Triangular Matrices -/

section BlockUpperTriangular

/-- A square matrix `U : Matrix (Fin m) (Fin m) K` is invertible block upper-triangular with
respect to block sizes `g : Fin k → ℕ` summing to `m` if all blocks strictly below the block
diagonal vanish and every diagonal block has unit determinant. -/
def IsInvertibleBlockUpperTriangular {k m : ℕ} {K : Type*} [CommRing K]
    {g : Fin k → ℕ} (hg : ∑ j, g j = m) (U : Matrix (Fin m) (Fin m) K) : Prop :=
  (∀ (j₁ j₂ : Fin k), j₂ < j₁ → ∀ (s₁ : Fin (g j₁)) (s₂ : Fin (g j₂)),
    U ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j₁, s₁⟩)
      ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j₂, s₂⟩) = 0) ∧
  (∀ j : Fin k, IsUnit (Matrix.of fun (s₁ s₂ : Fin (g j)) ↦
    U ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s₁⟩)
      ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s₂⟩)).det)

/-- Definitional unfolding of `Matrix.IsInvertibleBlockUpperTriangular`. -/
theorem isInvertibleBlockUpperTriangular_def {k m : ℕ} {K : Type*} [CommRing K]
    {g : Fin k → ℕ} (hg : ∑ j, g j = m) (U : Matrix (Fin m) (Fin m) K) :
    IsInvertibleBlockUpperTriangular hg U =
      ((∀ (j₁ j₂ : Fin k), j₂ < j₁ → ∀ (s₁ : Fin (g j₁)) (s₂ : Fin (g j₂)),
        U ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j₁, s₁⟩)
          ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j₂, s₂⟩) = 0) ∧
      (∀ j : Fin k, IsUnit (Matrix.of fun (s₁ s₂ : Fin (g j)) ↦
        U ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s₁⟩)
          ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s₂⟩)).det)) := by
  unfold IsInvertibleBlockUpperTriangular; rfl

/-- Characterization of `Matrix.IsInvertibleBlockUpperTriangular`. -/
@[simp, grind =]
theorem isInvertibleBlockUpperTriangular_iff {k m : ℕ} {K : Type*} [CommRing K]
    {g : Fin k → ℕ} (hg : ∑ j, g j = m) (U : Matrix (Fin m) (Fin m) K) :
    IsInvertibleBlockUpperTriangular hg U ↔
      (∀ (j₁ j₂ : Fin k), j₂ < j₁ → ∀ (s₁ : Fin (g j₁)) (s₂ : Fin (g j₂)),
        U ((finSigmaFinEquiv ⟨j₁, s₁⟩).cast hg)
          ((finSigmaFinEquiv ⟨j₂, s₂⟩).cast hg) = 0) ∧
      (∀ j : Fin k, IsUnit (Matrix.of fun (s₁ s₂ : Fin (g j)) ↦
        U ((finSigmaFinEquiv ⟨j, s₁⟩).cast hg)
          ((finSigmaFinEquiv ⟨j, s₂⟩).cast hg)).det) := by
  rw [isInvertibleBlockUpperTriangular_def]; rfl

private lemma blockTriangular_of_below_zero {k m : ℕ} {K : Type*} [Zero K]
    {g : Fin k → ℕ} (hg : ∑ j, g j = m) {U : Matrix (Fin m) (Fin m) K}
    (hbelow : ∀ (j₁ j₂ : Fin k), j₂ < j₁ → ∀ (s₁ : Fin (g j₁)) (s₂ : Fin (g j₂)),
      U ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j₁, s₁⟩)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j₂, s₂⟩) = 0) :
    U.BlockTriangular fun idx ↦ ((finSigmaFinEquiv.trans (finCongr hg)).symm idx).1 := by
  let e := finSigmaFinEquiv.trans (finCongr hg); intro x y hlt
  obtain ⟨⟨j₁, s₁⟩, rfl⟩ := e.surjective x; obtain ⟨⟨j₂, s₂⟩, rfl⟩ := e.surjective y
  exact hbelow j₁ j₂ (by simpa [e] using hlt) s₁ s₂

private lemma det_eq_prod_of_blockUpper {k m : ℕ} {K : Type*} [CommRing K]
    {g : Fin k → ℕ} (hg : ∑ j, g j = m) {U : Matrix (Fin m) (Fin m) K}
    (hbelow : ∀ (j₁ j₂ : Fin k), j₂ < j₁ → ∀ (s₁ : Fin (g j₁)) (s₂ : Fin (g j₂)),
      U ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j₁, s₁⟩)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j₂, s₂⟩) = 0) :
    U.det = ∏ j : Fin k, (Matrix.of fun (s₁ s₂ : Fin (g j)) ↦
      U ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s₁⟩)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s₂⟩)).det := by
  let e := finSigmaFinEquiv.trans (finCongr hg); let b : Fin m → Fin k := fun idx ↦ (e.symm idx).1
  rw [(blockTriangular_of_below_zero hg hbelow).det_fintype]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let ej : Fin (g j) ≃ { idx : Fin m // b idx = j } :=
    Equiv.ofBijective (fun s ↦ ⟨e ⟨j, s⟩, by simp [b, e]⟩)
      ⟨fun s₁ s₂ h ↦ by simpa using e.injective (Subtype.ext_iff.mp h), fun ⟨idx, hidx⟩ ↦ by
        obtain ⟨⟨j', s⟩, rfl⟩ := e.surjective idx
        obtain rfl : j' = j := by simpa [b, e] using hidx
        exact ⟨s, rfl⟩⟩
  rw [← Matrix.det_reindex_self ej.symm]; exact congrArg Matrix.det (by ext s₁ s₂; rfl)

private lemma isInvertibleBlockUpperTriangular_of_blockUpper_of_isUnit_det
    {k m : ℕ} {K : Type*} [CommRing K] {g : Fin k → ℕ} (hg : ∑ j, g j = m)
    {U : Matrix (Fin m) (Fin m) K}
    (hbelow : ∀ (j₁ j₂ : Fin k), j₂ < j₁ → ∀ (s₁ : Fin (g j₁)) (s₂ : Fin (g j₂)),
      U ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j₁, s₁⟩)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j₂, s₂⟩) = 0)
    (hdet : IsUnit U.det) : IsInvertibleBlockUpperTriangular hg U := by
  rw [isInvertibleBlockUpperTriangular_iff]; refine ⟨hbelow, ?_⟩
  rw [det_eq_prod_of_blockUpper hg hbelow] at hdet; exact IsUnit.prod_univ_iff.mp hdet

/-- The determinant of an invertible block upper-triangular matrix equals the product of the
determinants of its diagonal blocks. -/
theorem IsInvertibleBlockUpperTriangular.det_eq {k m : ℕ} {K : Type*} [CommRing K]
    {g : Fin k → ℕ} {hg : ∑ j, g j = m} {U : Matrix (Fin m) (Fin m) K}
    (hU : IsInvertibleBlockUpperTriangular hg U) :
    U.det = ∏ j : Fin k, (Matrix.of fun (s₁ s₂ : Fin (g j)) ↦
      U ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s₁⟩)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s₂⟩)).det :=
  det_eq_prod_of_blockUpper hg ((isInvertibleBlockUpperTriangular_iff hg U).mp hU).1

/-- Every invertible block upper-triangular matrix has unit determinant. -/
theorem IsInvertibleBlockUpperTriangular.isUnit_det {k m : ℕ} {K : Type*} [CommRing K]
    {g : Fin k → ℕ} {hg : ∑ j, g j = m} {U : Matrix (Fin m) (Fin m) K}
    (hU : IsInvertibleBlockUpperTriangular hg U) : IsUnit U.det :=
  hU.det_eq ▸ IsUnit.prod_univ_iff.mpr ((isInvertibleBlockUpperTriangular_iff hg U).mp hU).2

/-- The identity matrix is invertible block upper-triangular for any block partition. -/
theorem IsInvertibleBlockUpperTriangular.one {k m : ℕ} {K : Type*} [CommRing K]
    {g : Fin k → ℕ} (hg : ∑ j, g j = m) :
    IsInvertibleBlockUpperTriangular hg (1 : Matrix (Fin m) (Fin m) K) := by
  rw [isInvertibleBlockUpperTriangular_iff]; refine ⟨fun j₁ j₂ hlt s₁ s₂ ↦ ?_, fun j ↦ ?_⟩
  · exact Matrix.one_apply_ne fun heq ↦
      hlt.ne (congrArg Sigma.fst ((finSigmaFinEquiv.trans (finCongr hg)).injective heq)).symm
  · rw [show (Matrix.of fun (s₁ s₂ : Fin (g j)) ↦
        (1 : Matrix (Fin m) (Fin m) K) ((finSigmaFinEquiv ⟨j, s₁⟩).cast hg)
          ((finSigmaFinEquiv ⟨j, s₂⟩).cast hg)) = 1 by
      ext s₁ s₂; simp [Matrix.one_apply], Matrix.det_one]; exact isUnit_one

/-- The product of two invertible block upper-triangular matrices is invertible block
upper-triangular. -/
theorem IsInvertibleBlockUpperTriangular.mul {k m : ℕ} {K : Type*} [CommRing K]
    {g : Fin k → ℕ} {hg : ∑ j, g j = m} {U V : Matrix (Fin m) (Fin m) K}
    (hU : IsInvertibleBlockUpperTriangular hg U) (hV : IsInvertibleBlockUpperTriangular hg V) :
    IsInvertibleBlockUpperTriangular hg (U * V) :=
  isInvertibleBlockUpperTriangular_of_blockUpper_of_isUnit_det hg
    (fun j₁ j₂ hlt s₁ s₂ ↦ ((blockTriangular_of_below_zero hg
      ((isInvertibleBlockUpperTriangular_iff hg U).mp hU).1).mul (blockTriangular_of_below_zero hg
        ((isInvertibleBlockUpperTriangular_iff hg V).mp hV).1)) (by simpa using hlt))
    (by rw [Matrix.det_mul]; exact hU.isUnit_det.mul hV.isUnit_det)

/-- The inverse of an invertible block upper-triangular matrix is invertible block
upper-triangular. -/
theorem IsInvertibleBlockUpperTriangular.inv {k m : ℕ} {K : Type*} [CommRing K]
    {g : Fin k → ℕ} {hg : ∑ j, g j = m} {U : Matrix (Fin m) (Fin m) K}
    (hU : IsInvertibleBlockUpperTriangular hg U) : IsInvertibleBlockUpperTriangular hg U⁻¹ := by
  have hdet : IsUnit U.det := hU.isUnit_det
  let : Invertible U := Matrix.invertibleOfIsUnitDet U hdet
  exact isInvertibleBlockUpperTriangular_of_blockUpper_of_isUnit_det hg
    (fun j₁ j₂ hlt s₁ s₂ ↦ (Matrix.blockTriangular_inv_of_blockTriangular
      (blockTriangular_of_below_zero hg
        ((isInvertibleBlockUpperTriangular_iff hg U).mp hU).1)) (by simpa using hlt))
    (IsUnit.of_mul_eq_one U.det
      (by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul U hdet, Matrix.det_one]))

end BlockUpperTriangular

/-! ### Part 2: Output Controllability Index and Rank Monotonicity -/

section OutputControllabilityIndex

/-- The output controllability index of `(A, B, C)`, defined as the least `1 ≤ i ≤ n` such that
`outputControllabilityMatrix A B C i` has full row rank `m` (and `0` if no such `i` exists). -/
noncomputable def outputControllabilityIndex {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) : ℕ :=
  sInf { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ (outputControllabilityMatrix A B C i).rank = m }

/-- Definitional unfolding of `Matrix.outputControllabilityIndex`. -/
theorem outputControllabilityIndex_def {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    outputControllabilityIndex A B C =
      sInf { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ (outputControllabilityMatrix A B C i).rank = m } := by
  unfold outputControllabilityIndex; rfl

/-- The rank of `outputControllabilityMatrix A B C i` is monotone nondecreasing in `i`. -/
theorem rank_outputControllabilityMatrix_mono {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    Monotone (fun i ↦ (outputControllabilityMatrix A B C i).rank) := by
  intro i j hij; dsimp only
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_); rintro _ ⟨⟨q, c⟩, rfl⟩
  exact Submodule.subset_span ⟨(⟨q.val, lt_of_lt_of_le q.isLt hij⟩, c),
    by ext a; simp [Matrix.col_apply, outputControllabilityMatrix_apply]⟩

/-- The rank of `outputControllabilityMatrix A B C i` is bounded above by `m`. -/
theorem rank_outputControllabilityMatrix_le {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : ℕ) :
    (outputControllabilityMatrix A B C i).rank ≤ m := by
  simpa [Fintype.card_fin] using Matrix.rank_le_card_height (outputControllabilityMatrix A B C i)

private lemma outputControllabilityMatrix_mul_left {n m : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (T : Matrix (Fin m) (Fin m) K) (i : ℕ) :
    outputControllabilityMatrix A B (T * C) i = T * outputControllabilityMatrix A B C i := by
  ext a ⟨q, c⟩; rw [Matrix.mul_apply, outputControllabilityMatrix_apply,
    show (T * C) * A ^ q.val * B = T * (C * A ^ q.val * B) by simp only [Matrix.mul_assoc],
    Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [outputControllabilityMatrix_apply]

/-- Left multiplication of `C` by a matrix `Ty` with unit determinant preserves the rank of
`outputControllabilityMatrix A B C i`. -/
theorem rank_outputControllabilityMatrix_mul_left {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det)
    (i : ℕ) :
    (outputControllabilityMatrix A B (Ty * C) i).rank =
      (outputControllabilityMatrix A B C i).rank := by
  rw [outputControllabilityMatrix_mul_left, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hTy]

/-- Left multiplication of `C` by a matrix `Ty` with unit determinant preserves
`outputControllabilityIndex A B C`. -/
theorem outputControllabilityIndex_mul_left {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det) :
    outputControllabilityIndex A B (Ty * C) = outputControllabilityIndex A B C := by
  simp only [outputControllabilityIndex_def, rank_outputControllabilityMatrix_mul_left _ _ _ hTy]

/-- When `0 < n` and `outputControllabilityMatrix A B C n` has rank `m`, the output
controllability index is at least `1`. -/
theorem one_le_outputControllabilityIndex {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hn : 0 < n)
    (hrank : (outputControllabilityMatrix A B C n).rank = m) :
    1 ≤ outputControllabilityIndex A B C := by
  have hne :
      { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ (outputControllabilityMatrix A B C i).rank = m }.Nonempty :=
    ⟨n, hn, le_rfl, hrank⟩
  rw [outputControllabilityIndex_def]; exact (Nat.sInf_mem hne).1

/-- Any `1 ≤ i ≤ n` at which `outputControllabilityMatrix A B C i` has rank `m` bounds
`outputControllabilityIndex A B C` from above. -/
theorem outputControllabilityIndex_le {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hrank : (outputControllabilityMatrix A B C i).rank = m) :
    outputControllabilityIndex A B C ≤ i := by
  rw [outputControllabilityIndex_def]; exact Nat.sInf_le ⟨hi1, hin, hrank⟩

/-- The output controllability index is always at most `n`. -/
theorem outputControllabilityIndex_le_self {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) : outputControllabilityIndex A B C ≤ n := by
  rw [outputControllabilityIndex_def]
  set S : Set ℕ := { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ (outputControllabilityMatrix A B C i).rank = m }
  by_cases hS : S.Nonempty
  · exact (Nat.sInf_mem hS).2.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Nat.sInf_empty]; exact Nat.zero_le n

/-- When `outputControllabilityMatrix A B C n` has rank `m`, `outputControllabilityMatrix` at
`outputControllabilityIndex A B C` also has rank `m`. -/
theorem rank_outputControllabilityMatrix_outputControllabilityIndex_eq {n m : ℕ} {K : Type*}
    [Field K] {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hrank : (outputControllabilityMatrix A B C n).rank = m) :
    (outputControllabilityMatrix A B C (outputControllabilityIndex A B C)).rank = m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [outputControllabilityMatrix_zero, Matrix.rank_zero] at hrank; subst hrank
    have hempty : { i : ℕ | 1 ≤ i ∧ i ≤ 0 ∧ (outputControllabilityMatrix A B C i).rank = 0 } =
        ∅ := by ext i; simp; omega
    rw [outputControllabilityIndex_def, hempty, Nat.sInf_empty, outputControllabilityMatrix_zero,
      Matrix.rank_zero]
  · have hne :
        { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ (outputControllabilityMatrix A B C i).rank = m }.Nonempty :=
      ⟨n, hn, le_rfl, hrank⟩
    rw [outputControllabilityIndex_def]; exact (Nat.sInf_mem hne).2.2

/-- Every `k` at or above `outputControllabilityIndex A B C` yields full rank `m` when
`outputControllabilityMatrix A B C n` has rank `m`. -/
theorem rank_outputControllabilityMatrix_eq_of_le {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hrank : (outputControllabilityMatrix A B C n).rank = m)
    {k : ℕ} (hk : outputControllabilityIndex A B C ≤ k) :
    (outputControllabilityMatrix A B C k).rank = m :=
  le_antisymm (rank_outputControllabilityMatrix_le A B C k)
    ((rank_outputControllabilityMatrix_outputControllabilityIndex_eq hrank).symm.trans_le
      (rank_outputControllabilityMatrix_mono A B C hk))

/-- Minimality characterization of `outputControllabilityIndex A B C`: if `1 ≤ k ≤ n`,
`outputControllabilityMatrix A B C k` has rank `m`, and `k ≤ outputControllabilityIndex A B C`,
then `outputControllabilityIndex A B C = k`. -/
theorem outputControllabilityIndex_eq_of_le {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hrank : (outputControllabilityMatrix A B C k).rank = m)
    (hle : k ≤ outputControllabilityIndex A B C) : outputControllabilityIndex A B C = k :=
  le_antisymm (outputControllabilityIndex_le hk1 hkn hrank) hle

end OutputControllabilityIndex

/-! ### Part 3: Block-RREF Triangularization and Private Linear Independence Helpers -/

section RrefHelpers

private lemma mul_outputControllabilityMatrix_apply {n m i : ℕ} {K : Type*} [Semiring K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (T : Matrix (Fin m) (Fin m) K)
    (a : Fin m) {k : ℕ} (hk : k < i) (c : Fin m) :
    (T * outputControllabilityMatrix A B C i) a (⟨k, hk⟩, c) = ((T * C) * A ^ k * B) a c := by
  rw [← outputControllabilityMatrix_mul_left, outputControllabilityMatrix_apply]

private lemma reindex_vcatBlocks_apply {K : Type*} {i m : ℕ} {g : Fin i → ℕ}
    (hg : ∑ j, g j = m) (G : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K)
    (j : Fin i) (s : Fin (g j)) (c : Fin m) :
    ((vcatBlocks G).reindex (finCongr hg) (Equiv.refl (Fin m)))
      ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) c = G j s c := by
  change (vcatBlocks G) ((finCongr hg).symm (finCongr hg (finSigmaFinEquiv ⟨j, s⟩))) c = G j s c
  rw [Equiv.symm_apply_apply, vcatBlocks_finSigmaFinEquiv]

private lemma isUnit_det_of_rank_eq {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (h : M.rank = m) : IsUnit M.det := by
  have hsurj : Function.Surjective M.transpose.mulVecLin :=
    LinearMap.injective_iff_surjective.mp (Matrix.mulVec_injective_iff.mpr
      (linearIndependent_iff_card_eq_finrank_span.mpr (by
        rw [Fintype.card_fin]; exact h.symm.trans (Matrix.finrank_span_range_row M).symm)))
  choose B hB using fun j : Fin m ↦ hsurj (Pi.single j 1)
  have hmul : M.transpose * Matrix.of (fun r c ↦ B c r) = 1 := by
    ext r c; simpa [Matrix.mulVecLin_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply,
      Matrix.one_apply, Pi.single_apply, mul_comm] using congr_fun (hB c) r
  exact IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_transpose M, ← Matrix.det_mul, hmul, det_one])

private lemma linearIndependent_row_of_isUnit_det {K : Type*} [Field K] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M.det) : LinearIndependent K M.row :=
  linearIndependent_iff_card_eq_finrank_span.mpr (by
    change Fintype.card (Fin m) = Module.finrank K (Submodule.span K (Set.range M.row))
    rw [Fintype.card_fin, Matrix.finrank_span_range_row,
      Matrix.rank_of_isUnit M ((Matrix.isUnit_iff_isUnit_det (A := M)).mpr hM), Fintype.card_fin])

private lemma sum_card_filter_eq {m i : ℕ} (r : Fin m → ℕ)
    (hr : ∀ k : Fin m, 1 ≤ r k ∧ r k ≤ i) :
    (∑ j : Fin i, (Finset.univ.filter fun k : Fin m ↦ r k = j.val + 1).card) = m := by
  let f : Fin m → Fin i := fun k ↦ ⟨r k - 1, by have := hr k; omega⟩
  have hpart := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
    (f := f) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_fin] at hpart; refine Eq.trans ?_ hpart.symm
  refine Finset.sum_congr rfl fun j _ ↦ congrArg Finset.card ?_
  ext k; have hk := hr k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.ext_iff]
  omega

private lemma span_row_mul_left {m : ℕ} {ρ : Type*} {K : Type*} [CommRing K]
    (T : Matrix (Fin m) (Fin m) K) (hT : IsUnit T.det) (M : Matrix (Fin m) ρ K) :
    Submodule.span K (Set.range (T * M).row) = Submodule.span K (Set.range M.row) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨T.row k, funext fun p ↦ by simp [Matrix.row_apply, Matrix.mul_apply]⟩
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨(T⁻¹).row k, funext fun p ↦ by
      have heq : (T⁻¹ * (T * M)) k p = M k p := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul T hT, Matrix.one_mul]
      simpa [Matrix.row_apply, Matrix.mul_apply] using heq⟩

private lemma mem_span_range_blockRrefDiagBlock_iff {K : Type*} [Field K] [DecidableEq K]
    {ρ : Type*} [Fintype ρ] {i m : ℕ} (M : Matrix ρ (Fin i × Fin m) K) (k : Fin i)
    (v : Fin m → K) :
    v ∈ Submodule.span K (Set.range (blockRrefDiagBlock M k)) ↔
      ∃ w ∈ Submodule.span K (Set.range M.row),
        (∀ k₀ < k, ∀ c : Fin m, w (k₀, c) = 0) ∧ (∀ c : Fin m, w (k, c) = v c) := by
  constructor
  · intro hv; change v ∈ Submodule.span K (Set.range fun s ↦ blockRrefDiagBlock M k s) at hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv; obtain ⟨α, rfl⟩ := hv
    exact ⟨∑ s, α s • blockRrefFullRow M k s, Submodule.sum_mem _ fun s _ ↦
        Submodule.smul_mem _ _ (blockRrefFullRow_mem_span_range M k s),
      fun k₀ hk₀ c ↦ by simp [blockRrefFullRow_eq_zero_of_lt M hk₀],
      fun c ↦ by simp [blockRrefFullRow_apply_self]⟩
  · rintro ⟨w, hw, hzero, hval⟩; obtain ⟨α, rfl⟩ := exists_coeffs_of_mem_span_range M hw
    have hα_lt : ∀ (m₀ : ℕ) (hm₀ : m₀ < i), (⟨m₀, hm₀⟩ : Fin i) < k →
        ∀ s, α ⟨m₀, hm₀⟩ s = 0 := fun m₀ ↦ Nat.strongRecOn m₀ fun m₀ ih hm₀ hk₀ ↦ by
      let k₀ : Fin i := ⟨m₀, hm₀⟩
      refine Fintype.linearIndependent_iff.mp (linearIndependent_blockRrefDiagBlock M k₀) _ ?_
      ext c; have hwc := hzero k₀ hk₀ c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hwc ⊢
      rw [← hwc, Finset.sum_eq_single k₀]
      · exact Finset.sum_congr rfl fun s _ ↦ by rw [blockRrefFullRow_apply_self]
      · intro j _ hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [ih j.val hlt j.isLt (hlt.trans hk₀)]
        · simp [blockRrefFullRow_eq_zero_of_lt M hgt]
      · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    change v ∈ Submodule.span K (Set.range fun s ↦ blockRrefDiagBlock M k s)
    rw [Submodule.mem_span_range_iff_exists_fun]; refine ⟨α k, funext fun c ↦ ?_⟩
    have hwc := hval c; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hwc ⊢
    rw [← hwc, Finset.sum_eq_single k]
    · exact Finset.sum_congr rfl fun s _ ↦ by rw [blockRrefFullRow_apply_self]
    · intro j _ hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hα_lt j.val j.isLt hlt]
      · simp [blockRrefFullRow_eq_zero_of_lt M hgt]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem

private lemma exists_mul_blockUpper_of_blockRref {K : Type*} [Field K] [DecidableEq K]
    {m i : ℕ} (M : Matrix (Fin m) (Fin i × Fin m) K) (hsum : ∑ j : Fin i, blockRrefRank M j = m) :
    ∃ T : Matrix (Fin m) (Fin m) K, IsUnit T.det ∧
      (∀ (j j' : Fin i), j' < j → ∀ (s : Fin (blockRrefRank M j)) (c : Fin m),
        (T * M) ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨j, s⟩) (j', c) = 0) ∧
      (∀ (j : Fin i) (s : Fin (blockRrefRank M j)) (c : Fin m),
        (T * M) ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨j, s⟩) (j, c) =
          blockRrefDiagBlock M j s c) := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  choose coeff hcoeff using fun (j : Fin i) (s : Fin (blockRrefRank M j)) ↦
    (Submodule.mem_span_range_iff_exists_fun (R := K)).mp (blockRrefFullRow_mem_span_range M j s)
  let T : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun idx a ↦ coeff (e.symm idx).1 (e.symm idx).2 a
  have hTM_row : ∀ j s, (T * M).row (e ⟨j, s⟩) = blockRrefFullRow M j s := fun j s ↦ by
    ext p; have hcp := congr_fun (hcoeff j s) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] at hcp
    rw [Matrix.row_apply, Matrix.mul_apply, ← hcp]
    exact Finset.sum_congr rfl fun a _ ↦ by dsimp [T]; rw [Equiv.symm_apply_apply]
  have hspan_le : Submodule.span K (Set.range M.row) ≤
      Submodule.span K (Set.range (T * M).row) := Submodule.span_le.mpr fun w hw ↦ by
    obtain ⟨α, rfl⟩ := exists_coeffs_of_mem_span_range M (Submodule.subset_span hw)
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun s _ ↦ ?_
    rw [← hTM_row j s]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e ⟨j, s⟩, rfl⟩)
  have hrank_T : T.rank = m := le_antisymm (Matrix.rank_le_height T) (by
    calc m = M.rank := hsum.symm.trans (sum_blockRrefRank_eq_rank M)
      _ ≤ (T * M).rank := by
        rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row]
        exact Submodule.finrank_mono hspan_le
      _ ≤ T.rank := Matrix.rank_mul_le_left T M)
  refine ⟨T, isUnit_det_of_rank_eq T hrank_T, fun j j' hlt s c ↦ ?_, fun j s c ↦ ?_⟩
  · change (T * M).row (e ⟨j, s⟩) (j', c) = 0; rw [hTM_row j s]
    exact blockRrefFullRow_eq_zero_of_lt M hlt s c
  · change (T * M).row (e ⟨j, s⟩) (j, c) = blockRrefDiagBlock M j s c
    rw [hTM_row j s, blockRrefFullRow_apply_self]

private lemma linearIndependent_diagBlock_of_isUnit_vcatBlocks {K : Type*} [Field K]
    {i m : ℕ} {g : Fin i → ℕ} (hg : ∑ j, g j = m) {G : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K}
    (hG : IsUnit ((vcatBlocks G).reindex (finCongr hg) (Equiv.refl (Fin m))).det) (j : Fin i) :
    LinearIndependent K (G j).row := by
  let V := (vcatBlocks G).reindex (finCongr hg) (Equiv.refl (Fin m))
  let ι : Fin (g j) → Fin m := fun s ↦ (finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩
  have hrow : V.row ∘ ι = (G j).row := by ext s c; exact reindex_vcatBlocks_apply hg G j s c
  rw [← hrow]; exact (linearIndependent_row_of_isUnit_det V hG).comp ι
    fun s₁ s₂ h ↦ by simpa using (finSigmaFinEquiv.trans (finCongr hg)).injective h

private lemma blockUpper_coeffs_eq_zero_of_lt {K : Type*} [Field K] {i m : ℕ}
    {g : Fin i → ℕ} (hg : ∑ j, g j = m) {M : Matrix (Fin m) (Fin i × Fin m) K}
    {G : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K}
    (hG_li : ∀ j : Fin i, LinearIndependent K (G j).row)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
      M ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j', c) = 0)
    (hdiag : ∀ (j : Fin i) (s : Fin (g j)) (c : Fin m),
      M ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j, c) = G j s c)
    {w : Fin m → K} {k₀ : ℕ}
    (hzero : ∀ j' : Fin i, j'.val < k₀ → ∀ c : Fin m, (∑ a : Fin m, w a * M a (j', c)) = 0) :
    ∀ (j : Fin i), j.val < k₀ → ∀ (s : Fin (g j)),
      w ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) = 0 := by
  let e := finSigmaFinEquiv.trans (finCongr hg); intro ⟨j_val, hj_lt⟩
  induction j_val using Nat.strongRecOn with
  | ind j_val ih =>
    intro hjk s; let j : Fin i := ⟨j_val, hj_lt⟩
    refine Fintype.linearIndependent_iff.mp (hG_li j) (fun s' ↦ w (e ⟨j, s'⟩)) ?_ s
    ext c; have hzc := hzero j hjk c; rw [← Equiv.sum_comp e, Fintype.sum_sigma] at hzc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply]
    rw [← hzc, Finset.sum_eq_single j]
    · exact Finset.sum_congr rfl fun s' _ ↦ by rw [hdiag j s' c]
    · intro j' _ hne; exact Finset.sum_eq_zero fun s' _ ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [ih j'.val hlt j'.isLt (lt_trans hlt hjk) s', zero_mul]
        · rw [hbelow j' j hgt s' c, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem

private lemma blockUpper_apply_diag_of_zero_lt {K : Type*} [Field K] {i m : ℕ}
    {g : Fin i → ℕ} (hg : ∑ j, g j = m) {M : Matrix (Fin m) (Fin i × Fin m) K}
    {G : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K}
    (hG_li : ∀ j : Fin i, LinearIndependent K (G j).row)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
      M ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j', c) = 0)
    (hdiag : ∀ (j : Fin i) (s : Fin (g j)) (c : Fin m),
      M ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j, c) = G j s c)
    {w : Fin m → K} {j₀ : Fin i}
    (hzero : ∀ j' : Fin i, j' < j₀ → ∀ c : Fin m, (∑ a : Fin m, w a * M a (j', c)) = 0)
    (c : Fin m) :
    (∑ a : Fin m, w a * M a (j₀, c)) =
      ∑ s : Fin (g j₀), w ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j₀, s⟩) * G j₀ s c := by
  let e := finSigmaFinEquiv.trans (finCongr hg)
  have hlt_zero := blockUpper_coeffs_eq_zero_of_lt hg hG_li hbelow hdiag (k₀ := j₀.val) hzero
  rw [← Equiv.sum_comp e, Fintype.sum_sigma, Finset.sum_eq_single j₀]
  · exact Finset.sum_congr rfl fun s _ ↦ by rw [hdiag j₀ s c]
  · intro j' _ hne; exact Finset.sum_eq_zero fun s _ ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hlt_zero j' hlt s, zero_mul]
      · rw [hbelow j' j₀ hgt s c, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ j₀) hmem

end RrefHelpers

/-! ### Part 4: RREF Criterion, Block-Upper Parameterization, and Disjointness -/

section RrefAndParameterization

/-- Whenever the block-column RREF ranks of `outputControllabilityMatrix A B C n` sum to `m`,
there exists an invertible matrix `T_rref` putting `T_rref * outputControllabilityMatrix A B C n`
into block upper-triangular form with diagonal blocks `blockRrefDiagBlock`. -/
theorem exists_mul_outputControllabilityMatrix_blockUpper_of_rref
    {n m : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K)
    (hsum : ∑ j : Fin n, blockRrefRank (outputControllabilityMatrix A B C n) j = m) :
    ∃ T_rref : Matrix (Fin m) (Fin m) K, IsUnit T_rref.det ∧
      (∀ (j j' : Fin n), j' < j →
        ∀ (s : Fin (blockRrefRank (outputControllabilityMatrix A B C n) j)) (c : Fin m),
          (T_rref * outputControllabilityMatrix A B C n)
            ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨j, s⟩) (j', c) = 0) ∧
      (∀ (j : Fin n) (s : Fin (blockRrefRank (outputControllabilityMatrix A B C n) j))
        (c : Fin m),
          (T_rref * outputControllabilityMatrix A B C n)
            ((finSigmaFinEquiv.trans (finCongr hsum)) ⟨j, s⟩) (j, c) =
            blockRrefDiagBlock (outputControllabilityMatrix A B C n) j s c) :=
  exists_mul_blockUpper_of_blockRref (outputControllabilityMatrix A B C n) hsum

/-- From any invertible block upper-triangularization of `outputControllabilityMatrix A B C i`
with nonsingular stacked diagonal blocks `G_tilde`, `T_tilde` itself yields a regular relative
degree with `r (e ⟨j, s⟩) = j.1 + 1`. -/
theorem hasRegularRelativeDegreeWith_of_blockUpper {n m i : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hin : i ≤ n) {T_tilde : Matrix (Fin m) (Fin m) K}
    {g : Fin i → ℕ} (hg : ∑ j, g j = m) (G_tilde : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K)
    (hG : IsUnit ((vcatBlocks G_tilde).reindex (finCongr hg) (Equiv.refl (Fin m))).det)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
      (T_tilde * outputControllabilityMatrix A B C i)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j', c) = 0)
    (hdiag : ∀ (j : Fin i) (s : Fin (g j)) (c : Fin m),
      (T_tilde * outputControllabilityMatrix A B C i)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j, c) = G_tilde j s c) :
    HasRegularRelativeDegreeWith A B (T_tilde * C)
      (fun k ↦ ((finSigmaFinEquiv.trans (finCongr hg)).symm k).1.val + 1) := by
  let e := finSigmaFinEquiv.trans (finCongr hg); let r : Fin m → ℕ := fun k ↦ (e.symm k).1.val + 1
  let coupl := (vcatBlocks G_tilde).reindex (finCongr hg) (Equiv.refl (Fin m))
  have hcoupl : mimoCouplingMatrix A B (T_tilde * C) r = coupl := by
    ext k c; obtain ⟨⟨j, s⟩, rfl⟩ := e.surjective k; dsimp only [coupl, e]
    rw [mimoCouplingMatrix_apply, show r (e ⟨j, s⟩) = j.val + 1 by simp [r], Nat.add_sub_cancel,
      ← mul_outputControllabilityMatrix_apply A B C T_tilde (e ⟨j, s⟩) j.isLt c, hdiag j s c,
      reindex_vcatBlocks_apply]
  have hli := linearIndependent_row_of_isUnit_det coupl hG
  rw [hasRegularRelativeDegreeWith_iff, hasMimoRelativeDegree_iff]
  refine ⟨fun k ↦ ?_, by rw [hcoupl]; exact hG⟩
  obtain ⟨⟨j, s⟩, rfl⟩ := e.surjective k
  change HasMimoRowRelativeDegree A B (T_tilde * C) (e ⟨j, s⟩) (r (e ⟨j, s⟩))
  rw [hasMimoRowRelativeDegree_iff, show r (e ⟨j, s⟩) = j.val + 1 by simp [r], Nat.add_sub_cancel]
  refine ⟨by omega, by have := j.isLt; omega, fun l hl ↦ ?_, fun hrow0 ↦ hli.ne_zero (e ⟨j, s⟩) ?_⟩
  · ext c; rw [← mul_outputControllabilityMatrix_apply A B C T_tilde (e ⟨j, s⟩)
      (lt_trans hl j.isLt) c]; exact hbelow j ⟨l, lt_trans hl j.isLt⟩ hl s c
  · ext c; dsimp only [coupl, e, Matrix.row_apply]
    rw [reindex_vcatBlocks_apply, ← hdiag j s c,
      mul_outputControllabilityMatrix_apply A B C T_tilde (e ⟨j, s⟩) j.isLt c]
    exact congr_fun hrow0 c

private lemma rref_criterion_of_le {n m kmax : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (hk : kmax ≤ n) :
    (∃ (Ty : Matrix (Fin m) (Fin m) K) (r : Fin m → ℕ),
      IsUnit Ty.det ∧ HasRegularRelativeDegreeWith A B (Ty * C) r ∧ ∀ k, r k ≤ kmax) ↔
      ∃ hsum : ∑ j : Fin kmax, blockRrefRank (outputControllabilityMatrix A B C kmax) j = m,
        IsUnit ((vcatBlocks (blockRrefDiagBlock (outputControllabilityMatrix A B C kmax))).reindex
          (finCongr hsum) (Equiv.refl (Fin m))).det := by
  let O := outputControllabilityMatrix A B C kmax
  let g := blockRrefRank O; let G := blockRrefDiagBlock O
  constructor
  · rintro ⟨Ty, r, hTy, hr, hr_le⟩; have hM_span := span_row_mul_left Ty hTy O
    rw [hasRegularRelativeDegreeWith_iff, hasMimoRelativeDegree_iff] at hr
    rcases hr with ⟨hr_deg, hr_det⟩; let D_Ty := mimoCouplingMatrix A B (Ty * C) r
    have hD_li := linearIndependent_row_of_isUnit_det D_Ty hr_det
    let Sj (j : Fin kmax) := { k : Fin m // r k = j.val + 1 }
    have hle_span : ∀ j, Submodule.span K (Set.range fun k : Sj j ↦ D_Ty.row k.val) ≤
        Submodule.span K (Set.range (G j)) := by
      refine fun j ↦ Submodule.span_le.mpr ?_; rintro _ ⟨⟨k, hkj⟩, rfl⟩
      have hkr := (hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hr_deg k)
      rw [SetLike.mem_coe, mem_span_range_blockRrefDiagBlock_iff]
      exact ⟨(Ty * O).row k, hM_span ▸ Submodule.subset_span ⟨k, rfl⟩,
        fun j₀ hj₀ c ↦ by rw [Matrix.row_apply, mul_outputControllabilityMatrix_apply]
                          exact congr_fun (hkr.2.2.1 j₀.val (by omega)) c,
        fun c ↦ by dsimp only [D_Ty, O]; rw [Matrix.row_apply, Matrix.row_apply,
          mul_outputControllabilityMatrix_apply, mimoCouplingMatrix_apply, hkj,
          Nat.add_sub_cancel]⟩
    have hli_S : ∀ j, LinearIndependent K (fun k : Sj j ↦ D_Ty.row k.val) :=
      fun j ↦ hD_li.comp Subtype.val Subtype.coe_injective
    have hcard_le : ∀ j, (Finset.univ.filter fun k : Fin m ↦ r k = j.val + 1).card ≤ g j := by
      intro j; rw [← Fintype.card_subtype (fun k : Fin m ↦ r k = j.val + 1)]
      calc Fintype.card (Sj j) = Module.finrank K (Submodule.span K
            (Set.range fun k : Sj j ↦ D_Ty.row k.val)) := (finrank_span_eq_card (hli_S j)).symm
        _ ≤ Module.finrank K (Submodule.span K (Set.range (G j))) :=
          Submodule.finrank_mono (hle_span j)
        _ = g j := finrank_span_range_blockRrefDiagBlock O j
    have hsum_card := sum_card_filter_eq r fun k ↦
      ⟨((hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hr_deg k)).1, hr_le k⟩
    have hsum : ∑ j : Fin kmax, g j = m := le_antisymm
      (by rw [sum_blockRrefRank_eq_rank O]; exact rank_outputControllabilityMatrix_le A B C kmax)
      (hsum_card ▸ Finset.sum_le_sum fun j _ ↦ hcard_le j)
    refine ⟨hsum, ?_⟩
    have hcard_eq : ∀ j, (Finset.univ.filter fun k : Fin m ↦ r k = j.val + 1).card = g j :=
      fun j ↦ (Finset.sum_eq_sum_iff_of_le (fun j' _ ↦ hcard_le j')).mp
        (hsum_card.trans hsum.symm) j (Finset.mem_univ j)
    have hspan_eq : ∀ j, Submodule.span K (Set.range (G j)) =
        Submodule.span K (Set.range fun k : Sj j ↦ D_Ty.row k.val) := fun j ↦
      (Submodule.eq_of_le_of_finrank_eq (hle_span j) (by
        rw [finrank_span_eq_card (hli_S j), Fintype.card_subtype, hcard_eq j,
          finrank_span_range_blockRrefDiagBlock])).symm
    have hvcat_span :
        Submodule.span K (Set.range (vcatBlocks G)) = Submodule.span K (Set.range D_Ty.row) := by
      rw [span_range_vcatBlocks_eq_iSup G]
      refine le_antisymm (iSup_le fun j ↦ (hspan_eq j).le.trans (Submodule.span_le.mpr ?_))
        (Submodule.span_le.mpr ?_)
      · rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨k.val, rfl⟩
      · rintro _ ⟨k, rfl⟩; have hk1 := ((hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hr_deg k)).1
        have hkl := hr_le k; let j : Fin kmax := ⟨r k - 1, by omega⟩
        exact Submodule.mem_iSup_of_mem j
          (hspan_eq j ▸ Submodule.subset_span ⟨⟨k, by dsimp [j]; omega⟩, rfl⟩)
    let V := (vcatBlocks G).reindex (finCongr hsum) (Equiv.refl (Fin m))
    exact isUnit_det_of_rank_eq V (by
      rw [Matrix.rank_reindex, ← Matrix.finrank_span_range_row,
        show (vcatBlocks G).row = vcatBlocks G from rfl, hvcat_span,
        Matrix.finrank_span_range_row,
        Matrix.rank_of_isUnit D_Ty ((Matrix.isUnit_iff_isUnit_det (A := D_Ty)).mpr hr_det),
        Fintype.card_fin])
  · rintro ⟨hsum, hdet⟩
    obtain ⟨T_rref, hT, hbelow, hdiag⟩ := exists_mul_blockUpper_of_blockRref O hsum
    let e := finSigmaFinEquiv.trans (finCongr hsum)
    refine ⟨T_rref, fun k ↦ (e.symm k).1.val + 1, hT,
      hasRegularRelativeDegreeWith_of_blockUpper hk hsum G hdet hbelow hdiag,
      fun k ↦ by dsimp only; have := (e.symm k).1.isLt; have := hk; omega⟩

/-- **RREF criterion for output-transformable regular relative degree**: there exists an
invertible output transformation `Ty` yielding regular relative degree for `(A, B, Ty * C)` if and
only if the block-column RREF ranks of `outputControllabilityMatrix A B C n` sum to `m` and the
stacked diagonal RREF block matrix has unit determinant. -/
theorem hasRegularRelativeDegree_mul_left_iff_rref {n m : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    (∃ Ty : Matrix (Fin m) (Fin m) K, IsUnit Ty.det ∧ HasRegularRelativeDegree A B (Ty * C)) ↔
      ∃ hsum : ∑ j : Fin n, blockRrefRank (outputControllabilityMatrix A B C n) j = m,
        IsUnit ((vcatBlocks (blockRrefDiagBlock (outputControllabilityMatrix A B C n))).reindex
          (finCongr hsum) (Equiv.refl (Fin m))).det := by
  constructor
  · rintro ⟨Ty, hTy, hreg⟩; obtain ⟨r, hr⟩ := (hasRegularRelativeDegree_iff _ _ _).mp hreg
    exact (rref_criterion_of_le A B C le_rfl).mp ⟨Ty, r, hTy, hr, fun k ↦
      ((hasMimoRowRelativeDegree_iff _ _ _ _ _).mp ((hasMimoRelativeDegree_iff _ _ _ _).mp
        ((hasRegularRelativeDegreeWith_iff _ _ _ _).mp hr).1 k)).2.1⟩
  · intro hrref; obtain ⟨Ty, r, hTy, hr, _⟩ := (rref_criterion_of_le A B C le_rfl).mpr hrref
    exact ⟨Ty, hTy, (hasRegularRelativeDegree_iff _ _ _).mpr ⟨r, hr⟩⟩

/-- Any invertible block upper-triangularization of `outputControllabilityMatrix A B C i` with
nonsingular stacked diagonal blocks `G_tilde` witnesses the existence of an invertible output
transformation yielding regular relative degree. -/
theorem exists_hasRegularRelativeDegree_mul_left_of_blockUpper {n m i : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hin : i ≤ n) {T_tilde : Matrix (Fin m) (Fin m) K}
    (hT : IsUnit T_tilde.det) {g : Fin i → ℕ} (hg : ∑ j, g j = m)
    (G_tilde : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K)
    (hG : IsUnit ((vcatBlocks G_tilde).reindex (finCongr hg) (Equiv.refl (Fin m))).det)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
      (T_tilde * outputControllabilityMatrix A B C i)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j', c) = 0)
    (hdiag : ∀ (j : Fin i) (s : Fin (g j)) (c : Fin m),
      (T_tilde * outputControllabilityMatrix A B C i)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j, c) = G_tilde j s c) :
    ∃ Ty : Matrix (Fin m) (Fin m) K, IsUnit Ty.det ∧ HasRegularRelativeDegree A B (Ty * C) :=
  ⟨T_tilde, hT, (hasRegularRelativeDegree_iff _ _ _).mpr
    ⟨_, hasRegularRelativeDegreeWith_of_blockUpper hin hg G_tilde hG hbelow hdiag⟩⟩

private lemma mul_inv_mul_ocm_apply {n m i : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) (C : Matrix (Fin m) (Fin n) K)
    {T_tilde : Matrix (Fin m) (Fin m) K} (hT : IsUnit T_tilde.det)
    (Ty : Matrix (Fin m) (Fin m) K) (k : Fin m) (j' : Fin i) (c : Fin m) :
    (∑ a : Fin m,
        (Ty * T_tilde⁻¹) k a * (T_tilde * outputControllabilityMatrix A B C i) a (j', c)) =
      ((Ty * C) * A ^ j'.val * B) k c := by
  have hWM : (Ty * T_tilde⁻¹) * (T_tilde * outputControllabilityMatrix A B C i) =
      Ty * outputControllabilityMatrix A B C i := by
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc Ty T_tilde⁻¹ T_tilde,
      Matrix.nonsing_inv_mul T_tilde hT, Matrix.mul_one]
  rw [← Matrix.mul_apply, hWM, mul_outputControllabilityMatrix_apply]

/-- Under an invertible block upper-triangularization of `outputControllabilityMatrix A B C i`
with nonsingular stacked diagonal blocks, every invertible `Ty` yielding `HasMimoRelativeDegree`
has all row relative degrees between `1` and `i`. -/
theorem hasMimoRelativeDegree_le_of_blockUpper {n m i : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {T_tilde : Matrix (Fin m) (Fin m) K} (hT : IsUnit T_tilde.det)
    {g : Fin i → ℕ} (hg : ∑ j, g j = m) (G_tilde : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K)
    (hG : IsUnit ((vcatBlocks G_tilde).reindex (finCongr hg) (Equiv.refl (Fin m))).det)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
      (T_tilde * outputControllabilityMatrix A B C i)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j', c) = 0)
    (hdiag : ∀ (j : Fin i) (s : Fin (g j)) (c : Fin m),
      (T_tilde * outputControllabilityMatrix A B C i)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j, c) = G_tilde j s c)
    {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det)
    {r : Fin m → ℕ} (hr : HasMimoRelativeDegree A B (Ty * C) r) :
    ∀ k : Fin m, 1 ≤ r k ∧ r k ≤ i := by
  let e := finSigmaFinEquiv.trans (finCongr hg)
  have hW_det : IsUnit (Ty * T_tilde⁻¹).det := by
    rw [Matrix.det_mul]; exact hTy.mul (IsUnit.of_mul_eq_one T_tilde.det
      (by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul T_tilde hT, det_one]))
  have hG_li := linearIndependent_diagBlock_of_isUnit_vcatBlocks hg hG
  rw [hasMimoRelativeDegree_iff] at hr
  intro k; have hk := (hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hr k)
  refine ⟨hk.1, ?_⟩; by_contra hgt; have hi_lt : i < r k := Nat.lt_of_not_ge hgt
  exact hW_det.ne_zero (Matrix.det_eq_zero_of_row_eq_zero k fun a ↦ by
    obtain ⟨⟨j, s⟩, rfl⟩ := e.surjective a
    exact blockUpper_coeffs_eq_zero_of_lt hg hG_li hbelow hdiag (fun j' _ c ↦ by
      rw [mul_inv_mul_ocm_apply A B C hT Ty k j' c]
      exact congr_fun (hk.2.2.1 j'.val (by omega)) c) j j.isLt s)

/-- Under an invertible block upper-triangularization of `outputControllabilityMatrix A B C i`
with nonsingular stacked diagonal blocks, every invertible `Ty` yielding regular relative degree
`r` realizes the exact relative-degree multiplicity `g j` at each order `j.1 + 1`. -/
theorem card_filter_eq_of_hasRegularRelativeDegreeWith_of_blockUpper {n m i : ℕ} {K : Type*}
    [Field K] {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {T_tilde : Matrix (Fin m) (Fin m) K} (hT : IsUnit T_tilde.det)
    {g : Fin i → ℕ} (hg : ∑ j, g j = m) (G_tilde : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K)
    (hG : IsUnit ((vcatBlocks G_tilde).reindex (finCongr hg) (Equiv.refl (Fin m))).det)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
      (T_tilde * outputControllabilityMatrix A B C i)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j', c) = 0)
    (hdiag : ∀ (j : Fin i) (s : Fin (g j)) (c : Fin m),
      (T_tilde * outputControllabilityMatrix A B C i)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j, c) = G_tilde j s c)
    {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det)
    {r : Fin m → ℕ} (hr : HasRegularRelativeDegreeWith A B (Ty * C) r) (j : Fin i) :
    (Finset.univ.filter fun k : Fin m ↦ r k = j.val + 1).card = g j := by
  let e := finSigmaFinEquiv.trans (finCongr hg)
  have hG_li := linearIndependent_diagBlock_of_isUnit_vcatBlocks hg hG
  rw [hasRegularRelativeDegreeWith_iff] at hr
  have hle_i := hasMimoRelativeDegree_le_of_blockUpper hT hg G_tilde hG hbelow hdiag hTy hr.1
  rw [hasMimoRelativeDegree_iff] at hr; let D_Ty := mimoCouplingMatrix A B (Ty * C) r
  have hD_li := linearIndependent_row_of_isUnit_det D_Ty hr.2
  have hcard_le : ∀ j' : Fin i, (Finset.univ.filter fun k : Fin m ↦ r k = j'.val + 1).card ≤
      g j' := fun j' ↦ by
    let S := Finset.univ.filter fun k : Fin m ↦ r k = j'.val + 1
    have hspan_le : Submodule.span K (Set.range fun k : S ↦ D_Ty.row k.val) ≤
        Submodule.span K (Set.range (G_tilde j').row) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨⟨k, hkS⟩, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hkS
      have hk := (hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hr.1 k)
      rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun s ↦ (Ty * T_tilde⁻¹) k (e ⟨j', s⟩), funext fun c ↦ ?_⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
      rw [← blockUpper_apply_diag_of_zero_lt hg hG_li hbelow hdiag (fun l hl c ↦ by
          rw [mul_inv_mul_ocm_apply A B C hT Ty k l c]
          exact congr_fun (hk.2.2.1 l.val (by omega)) c) c,
        mul_inv_mul_ocm_apply A B C hT Ty k j' c]
      simp [D_Ty, mimoCouplingMatrix_apply, hkS]
    have hli_S : LinearIndependent K (fun k : S ↦ D_Ty.row k.val) :=
      hD_li.comp (fun k : S ↦ k.val) Subtype.coe_injective
    calc S.card = Module.finrank K (Submodule.span K (Set.range fun k : S ↦ D_Ty.row k.val)) := by
          rw [finrank_span_eq_card hli_S, Fintype.card_coe]
      _ ≤ Module.finrank K (Submodule.span K (Set.range (G_tilde j').row)) :=
          Submodule.finrank_mono hspan_le
      _ = g j' := by rw [finrank_span_eq_card (hG_li j'), Fintype.card_fin]
  exact (Finset.sum_eq_sum_iff_of_le (fun j' _ ↦ hcard_le j')).mp
    ((sum_card_filter_eq r hle_i).trans hg.symm) j (Finset.mem_univ j)

/-- Every invertible output transformation yielding regular relative degree produces the same
relative-degree multiplicity at each order `j.1 + 1`, equal to `blockRrefRank` of
`outputControllabilityMatrix A B C n`. -/
theorem card_filter_eq_blockRrefRank_of_hasRegularRelativeDegreeWith {n m : ℕ} {K : Type*}
    [Field K] [DecidableEq K] {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det)
    {r : Fin m → ℕ} (hr : HasRegularRelativeDegreeWith A B (Ty * C) r) (j : Fin n) :
    (Finset.univ.filter fun k : Fin m ↦ r k = j.val + 1).card =
      blockRrefRank (outputControllabilityMatrix A B C n) j := by
  obtain ⟨hsum, hdet⟩ := (hasRegularRelativeDegree_mul_left_iff_rref A B C).mp
    ⟨Ty, hTy, (hasRegularRelativeDegree_iff _ _ _).mpr ⟨r, hr⟩⟩
  obtain ⟨T_rref, hT, hbelow, hdiag⟩ :=
    exists_mul_outputControllabilityMatrix_blockUpper_of_rref A B C hsum
  exact card_filter_eq_of_hasRegularRelativeDegreeWith_of_blockUpper hT hsum
    (blockRrefDiagBlock (outputControllabilityMatrix A B C n)) hdet hbelow hdiag hTy hr j

private lemma permMat_mul_inv {m : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin m)) :
    ((1 : Matrix (Fin m) (Fin m) K).submatrix σ id) *
      ((1 : Matrix (Fin m) (Fin m) K).submatrix σ.symm id) = 1 := by
  ext a c; rw [Matrix.mul_apply, Finset.sum_eq_single (σ a)]
  · simp [Matrix.one_apply]
  · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
  · intro hmem; exact absurd (Finset.mem_univ (σ a)) hmem

private lemma isUnit_det_permMat {m : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin m)) :
    IsUnit ((1 : Matrix (Fin m) (Fin m) K).submatrix σ id).det :=
  IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, permMat_mul_inv σ, det_one])

private lemma hasRegularRelativeDegreeWith_permMat_mul {n m : ℕ} {K : Type*} [CommRing K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {r : Fin m → ℕ} (hr : HasRegularRelativeDegreeWith A B C r)
    (σ : Equiv.Perm (Fin m)) :
    HasRegularRelativeDegreeWith A B (((1 : Matrix (Fin m) (Fin m) K).submatrix σ id) * C)
      (fun k ↦ r (σ k)) := by
  let Pσ : Matrix (Fin m) (Fin m) K := (1 : Matrix (Fin m) (Fin m) K).submatrix σ id
  have hrow_eq (k : Fin m) (l : ℕ) (c : Fin m) :
      ((Pσ * C) * A ^ l * B) k c = (C * A ^ l * B) (σ k) c := by
    rw [show (Pσ * C) * A ^ l * B = Pσ * (C * A ^ l * B) by simp only [Matrix.mul_assoc],
      Matrix.mul_apply, Finset.sum_eq_single (σ k)]
    · simp [Pσ, Matrix.submatrix_apply, Matrix.one_apply]
    · intro b _ hb; simp [Pσ, Matrix.submatrix_apply, Ne.symm hb]
    · intro hmem; exact absurd (Finset.mem_univ (σ k)) hmem
  rw [hasRegularRelativeDegreeWith_iff, hasMimoRelativeDegree_iff] at hr ⊢
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hk := (hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hr.1 (σ k))
    rw [hasMimoRowRelativeDegree_iff]
    exact ⟨hk.1, hk.2.1,
      fun l hl ↦ by ext c; rw [hrow_eq k l c]; exact congr_fun (hk.2.2.1 l hl) c,
      fun h0 ↦ hk.2.2.2 (funext fun c ↦ by
        rw [← hrow_eq k (r (σ k) - 1) c]; exact congr_fun h0 c)⟩
  · have hcoupl : mimoCouplingMatrix A B (Pσ * C) (fun k ↦ r (σ k)) =
        Pσ * mimoCouplingMatrix A B C r := by
      ext k c; rw [mimoCouplingMatrix_apply, hrow_eq k (r (σ k) - 1) c]
      symm; rw [Matrix.mul_apply, Finset.sum_eq_single (σ k)]
      · simp [Pσ, Matrix.submatrix_apply, Matrix.one_apply, mimoCouplingMatrix_apply]
      · intro b _ hb; simp [Pσ, Matrix.submatrix_apply, Ne.symm hb]
      · intro hmem; exact absurd (Finset.mem_univ (σ k)) hmem
    rw [hcoupl, Matrix.det_mul]; exact (isUnit_det_permMat σ).mul hr.2

/-- **Parameterization of all valid output transformations**: given any invertible block
upper-triangularization `T_tilde` of `outputControllabilityMatrix A B C i` with nonsingular
stacked diagonal blocks `G_tilde`, an invertible matrix `Ty` yields regular relative degree for
`(A, B, Ty * C)` if and only if `Ty = P_σ * U * T_tilde` for some row permutation `σ` and
invertible block upper-triangular matrix `U` with respect to the block partition `g`. -/
theorem hasRegularRelativeDegree_mul_left_iff_of_blockUpper {n m i : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hin : i ≤ n) {T_tilde : Matrix (Fin m) (Fin m) K}
    (hT : IsUnit T_tilde.det) {g : Fin i → ℕ} (hg : ∑ j, g j = m)
    (G_tilde : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K)
    (hG : IsUnit ((vcatBlocks G_tilde).reindex (finCongr hg) (Equiv.refl (Fin m))).det)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
      (T_tilde * outputControllabilityMatrix A B C i)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j', c) = 0)
    (hdiag : ∀ (j : Fin i) (s : Fin (g j)) (c : Fin m),
      (T_tilde * outputControllabilityMatrix A B C i)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j, c) = G_tilde j s c)
    {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det) :
    HasRegularRelativeDegree A B (Ty * C) ↔
      ∃ (σ : Equiv.Perm (Fin m)) (U : Matrix (Fin m) (Fin m) K),
        IsInvertibleBlockUpperTriangular hg U ∧
          Ty = ((1 : Matrix (Fin m) (Fin m) K).submatrix σ id) * U * T_tilde := by
  let e := finSigmaFinEquiv.trans (finCongr hg)
  constructor
  · intro hreg; obtain ⟨r, hr⟩ := (hasRegularRelativeDegree_iff _ _ _).mp hreg
    have hr_bnd := hasMimoRelativeDegree_le_of_blockUpper hT hg G_tilde hG hbelow hdiag hTy
      ((hasRegularRelativeDegreeWith_iff _ _ _ _).mp hr).1
    have hcard := card_filter_eq_of_hasRegularRelativeDegreeWith_of_blockUpper
      hT hg G_tilde hG hbelow hdiag hTy hr
    let φ : ∀ j : Fin i, { k : Fin m // r k = j.val + 1 } ≃ Fin (g j) := fun j ↦
      Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hcard j)
    have hstep : ∀ (j₀ j : Fin i) (_ : j₀ = j) (s : Fin (g j))
        (hk₀ : r ((φ j).symm s).val = j₀.val + 1),
        (⟨j₀, φ j₀ ⟨((φ j).symm s).val, hk₀⟩⟩ : Σ j, Fin (g j)) = ⟨j, s⟩ := by
      rintro _ j rfl s _; simp
    let ψ : Fin m ≃ Σ j : Fin i, Fin (g j) :=
      { toFun := fun k ↦
          ⟨⟨r k - 1, by have := hr_bnd k; omega⟩, φ _ ⟨k, by have := hr_bnd k; dsimp; omega⟩⟩
        invFun := fun p ↦ ((φ p.1).symm p.2).val
        left_inv := fun k ↦ by dsimp only; simp
        right_inv := fun ⟨j, s⟩ ↦ hstep _ j (Fin.ext (by
          have := ((φ j).symm s).property; dsimp only; omega)) s _ }
    let σ : Equiv.Perm (Fin m) := ψ.trans e
    let Pσ : Matrix (Fin m) (Fin m) K := (1 : Matrix (Fin m) (Fin m) K).submatrix σ id
    let Pσ' : Matrix (Fin m) (Fin m) K := (1 : Matrix (Fin m) (Fin m) K).submatrix σ.symm id
    let U : Matrix (Fin m) (Fin m) K := Pσ' * Ty * T_tilde⁻¹
    have hr_perm : ∀ j s, r (σ.symm (e ⟨j, s⟩)) = j.val + 1 := fun j s ↦ by
      change r (ψ.symm (e.symm (e ⟨j, s⟩))) = j.val + 1
      rw [Equiv.symm_apply_apply]; exact ((φ j).symm s).property
    have hU_det : IsUnit U.det := by
      have hT_inv : IsUnit (T_tilde⁻¹).det := IsUnit.of_mul_eq_one T_tilde.det
        (by rw [← Matrix.det_mul, Matrix.nonsing_inv_mul T_tilde hT, Matrix.det_one])
      simp only [U, Matrix.det_mul]; exact ((isUnit_det_permMat σ.symm).mul hTy).mul hT_inv
    have hTy_eq : Ty = Pσ * U * T_tilde := by
      simp only [U, Pσ, Pσ', Matrix.mul_assoc, Matrix.nonsing_inv_mul T_tilde hT, Matrix.mul_one]
      rw [← Matrix.mul_assoc Pσ, permMat_mul_inv σ, Matrix.one_mul]
    have hG_li := linearIndependent_diagBlock_of_isUnit_vcatBlocks hg hG
    rw [hasRegularRelativeDegreeWith_iff, hasMimoRelativeDegree_iff] at hr
    refine ⟨σ, U, isInvertibleBlockUpperTriangular_of_blockUpper_of_isUnit_det hg
      (fun j₁ j₂ hlt s₁ s₂ ↦ ?_) hU_det, hTy_eq⟩
    have hrk := hr_perm j₁ s₁
    have hk := (hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hr.1 (σ.symm (e ⟨j₁, s₁⟩)))
    refine blockUpper_coeffs_eq_zero_of_lt hg hG_li hbelow hdiag (k₀ := j₁.val) (fun j' hj' c ↦ ?_)
      j₂ hlt s₂
    have hUO : U * (T_tilde * outputControllabilityMatrix A B C i) =
        Pσ' * (Ty * outputControllabilityMatrix A B C i) := by
      simp only [U, ← Matrix.mul_assoc, Matrix.mul_assoc (Pσ' * Ty) T_tilde⁻¹ T_tilde,
        Matrix.nonsing_inv_mul T_tilde hT, Matrix.mul_one]
    have h := congr_arg (fun X : Matrix (Fin m) (Fin i × Fin m) K ↦ X (e ⟨j₁, s₁⟩) (j', c)) hUO
    rw [Matrix.mul_apply] at h; rw [h]; dsimp only [Pσ']
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm (e ⟨j₁, s₁⟩))]
    · rw [Matrix.submatrix_apply, id_eq, Matrix.one_apply_eq, one_mul,
        mul_outputControllabilityMatrix_apply]
      exact congr_fun (hk.2.2.1 j'.val (by omega)) c
    · intro b _ hb; rw [Matrix.submatrix_apply, id_eq,
        Matrix.one_apply_ne (fun heq ↦ hb heq.symm), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rintro ⟨σ, U, hU, rfl⟩
    obtain ⟨hU_below, hU_diag⟩ := (isInvertibleBlockUpperTriangular_iff hg U).mp hU
    let G' : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K := fun j ↦
      (Matrix.of fun s₁ s₂ : Fin (g j) ↦ U (e ⟨j, s₁⟩) (e ⟨j, s₂⟩)) * G_tilde j
    let U_diag : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun idx₁ idx₂ ↦ if (e.symm idx₁).1 = (e.symm idx₂).1 then U idx₁ idx₂ else 0
    have hU_diag_tri : IsInvertibleBlockUpperTriangular hg U_diag :=
      (isInvertibleBlockUpperTriangular_iff hg U_diag).mpr
        ⟨fun j₁ j₂ hlt s₁ s₂ ↦ by simp [U_diag, e, hlt.ne.symm],
         fun j ↦ by convert hU_diag j using 2; ext s₁ s₂; simp [U_diag, e]⟩
    let V := (vcatBlocks G_tilde).reindex (finCongr hg) (Equiv.refl (Fin m))
    let V' := (vcatBlocks G').reindex (finCongr hg) (Equiv.refl (Fin m))
    have hV'_eq : V' = U_diag * V := by
      ext idx c; obtain ⟨⟨j, s⟩, rfl⟩ := e.surjective idx
      rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sigma, Finset.sum_eq_single j]
      · dsimp only [V', V, e]; rw [reindex_vcatBlocks_apply]
        change (∑ s' : Fin (g j), U (e ⟨j, s⟩) (e ⟨j, s'⟩) * G_tilde j s' c) = _
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        have heq : (e.symm (e ⟨j, s⟩)).1 = (e.symm (e ⟨j, s'⟩)).1 := by simp [e]
        dsimp only [U_diag]; rw [Matrix.of_apply, ite_eq_left_iff.mpr fun h ↦ absurd heq h,
          reindex_vcatBlocks_apply]
      · intro j' _ hne; exact Finset.sum_eq_zero fun s' _ ↦ by
          have hne' : (e.symm (e ⟨j, s⟩)).1 ≠ (e.symm (e ⟨j', s'⟩)).1 := by
            simpa [e] using hne.symm
          dsimp only [U_diag]; rw [Matrix.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne',
            zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    have hG' : IsUnit V'.det := by
      rw [hV'_eq, Matrix.det_mul]; exact hU_diag_tri.isUnit_det.mul hG
    have hbelow' : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
        ((U * T_tilde) * outputControllabilityMatrix A B C i) (e ⟨j, s⟩) (j', c) = 0 :=
      fun j j' hlt s c ↦ by
        rw [Matrix.mul_assoc, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sigma]
        refine Finset.sum_eq_zero fun j'' _ ↦ Finset.sum_eq_zero fun s'' _ ↦ ?_
        rcases lt_trichotomy j'' j with h1 | rfl | h2
        · rw [show U (e ⟨j, s⟩) (e ⟨j'', s''⟩) = 0 from hU_below j j'' h1 s s'', zero_mul]
        · rw [hbelow j'' j' hlt s'' c, mul_zero]
        · rw [hbelow j'' j' (lt_trans hlt h2) s'' c, mul_zero]
    have hdiag' : ∀ (j : Fin i) (s : Fin (g j)) (c : Fin m),
        ((U * T_tilde) * outputControllabilityMatrix A B C i) (e ⟨j, s⟩) (j, c) =
          G' j s c := fun j s c ↦ by
      rw [Matrix.mul_assoc, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_sigma,
        Finset.sum_eq_single j]
      · exact Finset.sum_congr rfl fun s'' _ ↦ by rw [hdiag j s'' c]; rfl
      · intro j'' _ hne; exact Finset.sum_eq_zero fun s'' _ ↦ by
          rcases lt_or_gt_of_ne hne with h1 | h2
          · rw [show U (e ⟨j, s⟩) (e ⟨j'', s''⟩) = 0 from hU_below j j'' h1 s s'', zero_mul]
          · rw [hbelow j'' j h2 s'' c, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    rw [Matrix.mul_assoc ((1 : Matrix (Fin m) (Fin m) K).submatrix σ id), Matrix.mul_assoc]
    exact (hasRegularRelativeDegree_iff _ _ _).mpr ⟨_, hasRegularRelativeDegreeWith_permMat_mul
      (hasRegularRelativeDegreeWith_of_blockUpper hin hg G' hG' hbelow' hdiag') σ⟩

/-- **Disjointness of diagonal-block row spaces**: if `(A, B, C)` admits an invertible output
transformation yielding regular relative degree and `T * outputControllabilityMatrix A B C i`
(`0 < i ≤ n`) is block upper-triangular on its first `∑ j, g j ≤ m` rows with diagonal blocks
`Ghat`, then the row span of the trailing diagonal block `Ghat ⟨i - 1, _⟩` is disjoint from the
supremum of the row spans of all strictly preceding diagonal blocks `Ghat j`. -/
theorem disjoint_span_range_of_blockUpper_outputControllability {n m i : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K}
    (hreg : ∃ Ty : Matrix (Fin m) (Fin m) K,
      IsUnit Ty.det ∧ HasRegularRelativeDegree A B (Ty * C))
    (hi : 0 < i) (hin : i ≤ n) {T : Matrix (Fin m) (Fin m) K} (hT : IsUnit T.det)
    {g : Fin i → ℕ} (hg : ∑ j, g j ≤ m) (Ghat : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
      (T * outputControllabilityMatrix A B C i)
        (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩)) (j', c) = 0)
    (hdiag : ∀ (j : Fin i) (s : Fin (g j)) (c : Fin m),
      (T * outputControllabilityMatrix A B C i)
        (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩)) (j, c) = Ghat j s c) :
    Disjoint
      (Submodule.span K (Set.range (Ghat ⟨i - 1, Nat.sub_lt hi Nat.zero_lt_one⟩)))
      (⨆ (j : Fin i) (_ : j.val < i - 1), Submodule.span K (Set.range (Ghat j))) := by
  classical
  obtain ⟨hsum, hdet⟩ := (hasRegularRelativeDegree_mul_left_iff_rref A B C).mp hreg
  let O := outputControllabilityMatrix A B C n; let G := blockRrefDiagBlock O
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  let V := (vcatBlocks G).reindex (finCongr hsum) (Equiv.refl (Fin m))
  have hG_all_li :
      LinearIndependent K (fun p : Σ j : Fin n, Fin (blockRrefRank O j) ↦ G p.1 p.2) := by
    have hcomp : V.row ∘ e = fun p : Σ j : Fin n, Fin (blockRrefRank O j) ↦ G p.1 p.2 :=
      funext fun p ↦ funext fun c ↦ reindex_vcatBlocks_apply hsum G p.1 p.2 c
    rw [← hcomp]; exact (linearIndependent_row_of_isUnit_det V hdet).comp e e.injective
  have hspan_O := span_row_mul_left T hT O
  have hsub : ∀ j : Fin i, Submodule.span K (Set.range (Ghat j)) ≤
      Submodule.span K (Set.range (G ⟨j.val, lt_of_lt_of_le j.isLt hin⟩)) := by
    intro j; refine Submodule.span_le.mpr ?_; rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe,
      mem_span_range_blockRrefDiagBlock_iff O ⟨j.val, lt_of_lt_of_le j.isLt hin⟩]
    refine ⟨(T * O).row (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩)),
      hspan_O ▸ Submodule.subset_span ⟨_, rfl⟩, fun k₀ hk₀ c ↦ ?_, fun c ↦ ?_⟩
    · have hk₀i : k₀.val < i := lt_trans hk₀ j.isLt
      rw [Matrix.row_apply, mul_outputControllabilityMatrix_apply,
        ← mul_outputControllabilityMatrix_apply A B C T _ hk₀i]
      exact hbelow j ⟨k₀.val, hk₀i⟩ hk₀ s c
    · rw [Matrix.row_apply, mul_outputControllabilityMatrix_apply,
        ← mul_outputControllabilityMatrix_apply A B C T _ j.isLt]
      exact hdiag j s c
  let k₀ : Fin i := ⟨i - 1, Nat.sub_lt hi Nat.zero_lt_one⟩
  let k₀ₙ : Fin n := ⟨i - 1, lt_of_lt_of_le k₀.isLt hin⟩
  refine (hG_all_li.disjoint_span_image
    (s := { p : Σ j : Fin n, Fin (blockRrefRank O j) | p.1 = k₀ₙ })
    (t := { p : Σ j : Fin n, Fin (blockRrefRank O j) | p.1 < k₀ₙ })
    (Set.disjoint_left.mpr fun p hp1 hp2 ↦ ne_of_lt hp2 hp1)).mono
    ((hsub k₀).trans (Submodule.span_mono ?_)) (iSup₂_le fun j hj ↦
      (hsub j).trans (Submodule.span_mono ?_))
  · rintro _ ⟨s, rfl⟩; exact ⟨⟨k₀ₙ, s⟩, rfl, rfl⟩
  · rintro _ ⟨s, rfl⟩; exact ⟨⟨⟨j.val, lt_of_lt_of_le j.isLt hin⟩, s⟩, hj, rfl⟩

/-- Lattice-infimum formulation of
`Matrix.disjoint_span_range_of_blockUpper_outputControllability`. -/
theorem inf_span_range_eq_bot_of_blockUpper_outputControllability {n m i : ℕ} {K : Type*}
    [Field K] {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K}
    (hreg : ∃ Ty : Matrix (Fin m) (Fin m) K,
      IsUnit Ty.det ∧ HasRegularRelativeDegree A B (Ty * C))
    (hi : 0 < i) (hin : i ≤ n) {T : Matrix (Fin m) (Fin m) K} (hT : IsUnit T.det)
    {g : Fin i → ℕ} (hg : ∑ j, g j ≤ m) (Ghat : ∀ j : Fin i, Matrix (Fin (g j)) (Fin m) K)
    (hbelow : ∀ (j j' : Fin i), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
      (T * outputControllabilityMatrix A B C i)
        (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩)) (j', c) = 0)
    (hdiag : ∀ (j : Fin i) (s : Fin (g j)) (c : Fin m),
      (T * outputControllabilityMatrix A B C i)
        (Fin.castLE hg (finSigmaFinEquiv ⟨j, s⟩)) (j, c) = Ghat j s c) :
    Submodule.span K (Set.range (Ghat ⟨i - 1, Nat.sub_lt hi Nat.zero_lt_one⟩)) ⊓
      (⨆ (j : Fin i) (_ : j.val < i - 1), Submodule.span K (Set.range (Ghat j))) = ⊥ :=
  (disjoint_span_range_of_blockUpper_outputControllability hreg hi hin hT hg Ghat
    hbelow hdiag).eq_bot

end RrefAndParameterization

/-! ### Part 5: Invertibility-Matrix Rank Criteria -/

section RankCriteria

private lemma finrank_iSup_le_sum_finrank {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] {k : ℕ} (S : Fin k → Submodule K V) :
    Module.finrank K ↥(⨆ j : Fin k, S j) ≤ ∑ j : Fin k, Module.finrank K (S j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : (⨆ j : Fin (k + 1), S j) = (⨆ j : Fin k, S j.castSucc) ⊔ S (Fin.last k) :=
      le_antisymm (iSup_le (Fin.lastCases le_sup_right fun j' ↦
          le_sup_of_le_left (le_iSup (fun j'' : Fin k ↦ S j''.castSucc) j')))
        (sup_le (iSup_le fun j' ↦ le_iSup S j'.castSucc) (le_iSup S (Fin.last k)))
    rw [hsplit, Fin.sum_univ_castSucc]
    have := Submodule.finrank_sup_add_finrank_inf_eq (⨆ j : Fin k, S j.castSucc) (S (Fin.last k))
    have := ih (fun j ↦ S j.castSucc); omega

/-- Unconditional upper bound: the rank of `invertibilityMatrix A B C k` is bounded above by the
sum of the ranks of the first `k` output controllability matrices
`outputControllabilityMatrix A B C (j + 1)`. -/
theorem rank_invertibilityMatrix_le_sum_rank_outputControllabilityMatrix
    {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    (invertibilityMatrix A B C k).rank ≤
      ∑ j : Fin k, (outputControllabilityMatrix A B C (j.val + 1)).rank := by
  let D := invertibilityMatrix A B C k
  let R : Fin k → Submodule K (Fin k × Fin m → K) := fun p ↦
    Submodule.span K (Set.range fun a : Fin m ↦ D.row (p, a))
  have hspan_D : Submodule.span K (Set.range D.row) = ⨆ p : Fin k, R p := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun p ↦ Submodule.span_le.mpr ?_)
    · rintro _ ⟨⟨p, a⟩, rfl⟩; exact Submodule.mem_iSup_of_mem p (Submodule.subset_span ⟨a, rfl⟩)
    · rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨(p, a), rfl⟩
  have hfin_R (p : Fin k) :
      Module.finrank K (R p) = (outputControllabilityMatrix A B C (p.val + 1)).rank := by
    let Φ : (Fin (p.val + 1) × Fin m → K) →ₗ[K] (Fin k × Fin m → K) :=
      { toFun := fun v (q', c) ↦
          if hq : k - 1 - p.val ≤ q'.val then v (⟨q'.val - (k - 1 - p.val), by omega⟩, c) else 0
        map_add' := fun u v ↦ by ext ⟨q', c⟩; dsimp; split_ifs <;> simp
        map_smul' := fun r v ↦ by ext ⟨q', c⟩; dsimp; split_ifs <;> simp }
    have hΦ_inj : Function.Injective Φ := fun u v huv ↦ by
      ext ⟨q, c⟩
      have he := congr_fun huv
        (⟨q.val + (k - 1 - p.val), by have := p.isLt; have := q.isLt; omega⟩, c)
      dsimp [Φ] at he; rw [dite_eq_left (Nat.le_add_left _ _), dite_eq_left (Nat.le_add_left _ _)]
        at he
      simpa [show q.val + (k - 1 - p.val) - (k - 1 - p.val) = q.val by omega] using he
    have hrow_eq (a : Fin m) :
        Φ ((outputControllabilityMatrix A B C (p.val + 1)).row a) = D.row (p, a) := by
      ext ⟨q', c⟩; dsimp [Φ]; by_cases hq : k - 1 - p.val ≤ q'.val
      · rw [dite_eq_left hq]; simp [D, invertibilityMatrix_apply,
          show ¬ p.val + q'.val < k - 1 by omega,
          show p.val + q'.val + 1 - k = q'.val - (k - 1 - p.val) by omega,
          outputControllabilityMatrix_apply]
      · rw [dite_eq_right hq]
        simp [D, invertibilityMatrix_apply, show p.val + q'.val < k - 1 by omega]
    have hR_map : R p = (Submodule.span K
        (Set.range (outputControllabilityMatrix A B C (p.val + 1)).row)).map Φ := by
      rw [Submodule.map_span]; exact congrArg (Submodule.span K) (Set.ext fun w ↦
        ⟨by rintro ⟨a, rfl⟩; exact ⟨_, ⟨a, rfl⟩, hrow_eq a⟩,
         by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, (hrow_eq a).symm⟩⟩)
    rw [hR_map, (Submodule.equivMapOfInjective Φ hΦ_inj _).finrank_eq.symm,
      Matrix.finrank_span_range_row]
  rw [← Matrix.finrank_span_range_row, hspan_D]
  exact (finrank_iSup_le_sum_finrank R).trans_eq (Finset.sum_congr rfl fun p _ ↦ hfin_R p)

private def blockDiagRepeat {m : ℕ} {K : Type*} [Zero K]
    (M : Matrix (Fin m) (Fin m) K) (k : ℕ) : Matrix (Fin k × Fin m) (Fin k × Fin m) K :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.2 q.2 else 0

private lemma isUnit_det_blockDiagRepeat {m : ℕ} {K : Type*} [CommRing K]
    (M : Matrix (Fin m) (Fin m) K) (hM : IsUnit M.det) (k : ℕ) :
    IsUnit (blockDiagRepeat M k).det := by
  have hmul : blockDiagRepeat M k * blockDiagRepeat M⁻¹ k = 1 := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagRepeat, Matrix.of_apply,
      Matrix.one_apply, Prod.ext_iff]
    by_cases hpq : p₁ = q₁
    · subst hpq; simp only [true_and]; rw [Finset.sum_eq_single p₁]
      · simp only [↓reduceIte, ← Matrix.mul_apply, Matrix.mul_nonsing_inv M hM, Matrix.one_apply]
      · intro r _ hr; simp [Ne.symm hr]
      · intro hmem; exact absurd (Finset.mem_univ p₁) hmem
    · simp only [hpq, ↓reduceIte, false_and]
      exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ by
        split_ifs with h1 h2 <;> simp_all
  exact IsUnit.of_mul_eq_one (blockDiagRepeat M⁻¹ k).det (by rw [← Matrix.det_mul, hmul, det_one])

private lemma invertibilityMatrix_mul_left {n m : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (T : Matrix (Fin m) (Fin m) K) (k : ℕ) :
    invertibilityMatrix A B (T * C) k = blockDiagRepeat T k * invertibilityMatrix A B C k := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p₁, invertibilityMatrix_apply]
  · simp only [blockDiagRepeat, Matrix.of_apply, ↓reduceIte, invertibilityMatrix_apply]
    split_ifs with hlt
    · simp
    · rw [show (T * C) * A ^ (p₁.val + q₁.val + 1 - k) * B =
          T * (C * A ^ (p₁.val + q₁.val + 1 - k) * B) by simp only [Matrix.mul_assoc],
        Matrix.mul_apply]
  · intro r _ hr; exact Finset.sum_eq_zero fun c _ ↦ by simp [blockDiagRepeat, hr.symm]
  · intro hmem; exact absurd (Finset.mem_univ p₁) hmem

private lemma rank_outputControllabilityMatrix_prefix_of_blockUpper
    {n m kmax : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {T : Matrix (Fin m) (Fin m) K} (hT : IsUnit T.det)
    {g : Fin kmax → ℕ} (hg : ∑ j, g j = m) {G : ∀ j : Fin kmax, Matrix (Fin (g j)) (Fin m) K}
    (hG_li : ∀ j : Fin kmax, LinearIndependent K (G j).row)
    (hbelow : ∀ (j j' : Fin kmax), j' < j → ∀ (s : Fin (g j)) (c : Fin m),
      (T * outputControllabilityMatrix A B C kmax)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j', c) = 0)
    (hdiag : ∀ (j : Fin kmax) (s : Fin (g j)) (c : Fin m),
      (T * outputControllabilityMatrix A B C kmax)
        ((finSigmaFinEquiv.trans (finCongr hg)) ⟨j, s⟩) (j, c) = G j s c)
    (p : Fin kmax) :
    (outputControllabilityMatrix A B C (p.val + 1)).rank =
      ∑ j ∈ Finset.univ.filter (fun j : Fin kmax ↦ j.val ≤ p.val), g j := by
  let e := finSigmaFinEquiv.trans (finCongr hg)
  let Op := T * outputControllabilityMatrix A B C (p.val + 1)
  have hOp_eq : ∀ (k : Fin m) (q : Fin (p.val + 1)) (c : Fin m), Op k (q, c) =
      (T * outputControllabilityMatrix A B C kmax) k
        (⟨q.val, lt_of_lt_of_le q.isLt (Nat.succ_le_of_lt p.isLt)⟩, c) := fun k q c ↦ by
    dsimp [Op]; rw [mul_outputControllabilityMatrix_apply, mul_outputControllabilityMatrix_apply]
  let S := Finset.univ.filter (fun j : Fin kmax ↦ j.val ≤ p.val)
  let Idx := Σ j : S, Fin (g j.val)
  have hspan_Op : Submodule.span K (Set.range Op.row) =
      Submodule.span K (Set.range fun idx : Idx ↦ Op.row (e ⟨idx.1.val, idx.2⟩)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩; obtain ⟨⟨j, s⟩, rfl⟩ := e.surjective k
      by_cases hj : j.val ≤ p.val
      · exact Submodule.subset_span ⟨⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩, s⟩, rfl⟩
      · rw [show Op.row (e ⟨j, s⟩) = 0 by
          ext ⟨q, c⟩; rw [Matrix.row_apply, hOp_eq]
          exact hbelow j ⟨q.val, lt_of_lt_of_le q.isLt (Nat.succ_le_of_lt p.isLt)⟩
            (by change q.val < j.val; have := q.isLt; omega) s c]
        exact Submodule.zero_mem _
    · rintro _ ⟨idx, rfl⟩; exact Submodule.subset_span ⟨e ⟨idx.1.val, idx.2⟩, rfl⟩
  have hli_Op : LinearIndependent K (fun idx : Idx ↦ Op.row (e ⟨idx.1.val, idx.2⟩)) := by
    rw [Fintype.linearIndependent_iff]; intro α hα
    have hα_lt : ∀ (m₀ : ℕ) (hm₀ : m₀ < kmax) (hmS : (⟨m₀, hm₀⟩ : Fin kmax) ∈ S) s,
        α ⟨⟨⟨m₀, hm₀⟩, hmS⟩, s⟩ = 0 := by
      intro m₀; induction m₀ using Nat.strongRecOn with
      | ind m₀ ih =>
        intro hm₀ hmS s; have hjp : m₀ ≤ p.val := (Finset.mem_filter.mp hmS).2
        refine Fintype.linearIndependent_iff.mp (hG_li ⟨m₀, hm₀⟩)
          (fun s' ↦ α ⟨⟨⟨m₀, hm₀⟩, hmS⟩, s'⟩) ?_ s
        ext c; have hαc := congr_fun hα (⟨m₀, by omega⟩, c)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
          Pi.zero_apply] at hαc ⊢
        symm; rw [← hαc, Fintype.sum_sigma, Finset.sum_eq_single ⟨⟨m₀, hm₀⟩, hmS⟩]
        · exact Finset.sum_congr rfl fun s' _ ↦ by
            rw [hOp_eq]; exact congrArg (_ * ·) (hdiag ⟨m₀, hm₀⟩ s' c)
        · intro j' _ hne; exact Finset.sum_eq_zero fun s' _ ↦ by
            rcases lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h) : j'.val ≠ ⟨m₀, hm₀⟩) with hlt | hgt
            · rw [ih j'.val.val hlt j'.val.isLt j'.property s', zero_mul]
            · rw [hOp_eq]; exact mul_eq_zero_of_right _ (hbelow j'.val ⟨m₀, hm₀⟩ hgt s' c)
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    intro ⟨⟨j, hjS⟩, s⟩; exact hα_lt j.val j.isLt hjS s
  rw [← rank_outputControllabilityMatrix_mul_left A B C hT (p.val + 1),
    outputControllabilityMatrix_mul_left]
  change Op.rank = ∑ j ∈ S, g j
  rw [← Matrix.finrank_span_range_row, hspan_Op, finrank_span_eq_card hli_Op, Fintype.card_sigma]
  simp only [Fintype.card_fin]; rw [← Finset.sum_coe_sort S]

private lemma rank_invertibilityMatrix_eq_iff_blockUpper
    {n m kmax : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K)
    (hrank : (outputControllabilityMatrix A B C kmax).rank = m) :
    (invertibilityMatrix A B C kmax).rank =
        ∑ j : Fin kmax, (outputControllabilityMatrix A B C (j.val + 1)).rank ↔
      ∃ hsum : ∑ j : Fin kmax, blockRrefRank (outputControllabilityMatrix A B C kmax) j = m,
        IsUnit ((vcatBlocks (blockRrefDiagBlock (outputControllabilityMatrix A B C kmax))).reindex
          (finCongr hsum) (Equiv.refl (Fin m))).det := by
  let O := outputControllabilityMatrix A B C kmax
  let g := blockRrefRank O; let G := blockRrefDiagBlock O
  have hsum : ∑ j : Fin kmax, g j = m := by rw [sum_blockRrefRank_eq_rank O, hrank]
  obtain ⟨T, hT, hbelow, hdiag⟩ := exists_mul_blockUpper_of_blockRref O hsum
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  have hO_rank : ∀ p : Fin kmax, (outputControllabilityMatrix A B C (p.val + 1)).rank =
      ∑ j ∈ Finset.univ.filter (fun j : Fin kmax ↦ j.val ≤ p.val), g j :=
    fun p ↦ rank_outputControllabilityMatrix_prefix_of_blockUpper hT hsum
      (fun j ↦ linearIndependent_blockRrefDiagBlock O j) hbelow hdiag p
  let D' := invertibilityMatrix A B (T * C) kmax
  have hD'_rank : D'.rank = (invertibilityMatrix A B C kmax).rank := by
    dsimp [D']; rw [invertibilityMatrix_mul_left,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_blockDiagRepeat T hT kmax)]
  let Idx := Σ p : Fin kmax, Σ j : { j : Fin kmax // j.val ≤ p.val }, Fin (g j.val)
  have hcard_Idx :
      Fintype.card Idx = ∑ p : Fin kmax, (outputControllabilityMatrix A B C (p.val + 1)).rank := by
    simp only [Idx, Fintype.card_sigma, Fintype.card_fin]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hO_rank p, ← Finset.sum_coe_sort (Finset.univ.filter (fun j : Fin kmax ↦ j.val ≤ p.val))]
    exact Finset.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) (fun _ ↦ by simp)
      (fun _ _ ↦ rfl)
  have hD'_row_lt : ∀ (p j : Fin kmax), p.val < j.val →
      ∀ (s : Fin (g j)) (q : Fin kmax) (c : Fin m),
      D' (p, e ⟨j, s⟩) (q, c) = 0 := fun p j hpj s q c ↦ by
    dsimp only [D']; rw [invertibilityMatrix_apply]; dsimp only; split_ifs with hlt
    · rfl
    · have hexp_lt : p.val + q.val + 1 - kmax < j.val := by have := q.isLt; omega
      rw [← mul_outputControllabilityMatrix_apply A B C T _ (lt_trans hexp_lt j.isLt)]
      exact hbelow j ⟨p.val + q.val + 1 - kmax, lt_trans hexp_lt j.isLt⟩ hexp_lt s c
  have hD'_span : Submodule.span K (Set.range D'.row) =
      Submodule.span K (Set.range fun idx : Idx ↦ D'.row (idx.1, e ⟨idx.2.1.val, idx.2.2⟩)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨⟨p, k⟩, rfl⟩; obtain ⟨⟨j, s⟩, rfl⟩ := e.surjective k
      by_cases hjp : j.val ≤ p.val
      · exact Submodule.subset_span ⟨⟨p, ⟨j, hjp⟩, s⟩, rfl⟩
      · rw [show D'.row (p, e ⟨j, s⟩) = 0 by
          ext ⟨q, c⟩; exact hD'_row_lt p j (Nat.lt_of_not_ge hjp) s q c]
        exact Submodule.zero_mem _
    · rintro _ ⟨idx, rfl⟩; exact Submodule.subset_span ⟨(idx.1, e ⟨idx.2.1.val, idx.2.2⟩), rfl⟩
  have hD'_diag_row : ∀ (j : Fin kmax) (s : Fin (g j)) (q : Fin kmax) (c : Fin m),
      D' (j, e ⟨j, s⟩) (q, c) = if q.val = kmax - 1 then G j s c else 0 := fun j s q c ↦ by
    dsimp only [D']; rw [invertibilityMatrix_apply]; dsimp only; split_ifs with hlt hq
    · exfalso; have := j.isLt; omega
    · rfl
    · have hexp : j.val + q.val + 1 - kmax = j.val := by have := j.isLt; omega
      rw [← mul_outputControllabilityMatrix_apply A B C T _
        (by omega : j.val + q.val + 1 - kmax < kmax)]
      exact (congr_arg (fun idx : Fin kmax ↦
        (T * outputControllabilityMatrix A B C kmax) (e ⟨j, s⟩) (idx, c))
        (Fin.ext hexp)).trans (hdiag j s c)
    · have hexp_lt : j.val + q.val + 1 - kmax < j.val := by have := q.isLt; omega
      rw [← mul_outputControllabilityMatrix_apply A B C T _ (lt_trans hexp_lt j.isLt)]
      exact hbelow j ⟨j.val + q.val + 1 - kmax, lt_trans hexp_lt j.isLt⟩ hexp_lt s c
  constructor
  · intro heq; refine ⟨hsum, ?_⟩
    have hfin_eq : Fintype.card Idx = Module.finrank K (Submodule.span K (Set.range D'.row)) := by
      rw [hcard_Idx, ← heq, ← hD'_rank, Matrix.finrank_span_range_row]
    rw [hD'_span] at hfin_eq
    have hli_Idx := linearIndependent_iff_card_eq_finrank_span.mpr hfin_eq
    let V := (vcatBlocks G).reindex (finCongr hsum) (Equiv.refl (Fin m))
    have hli_V : LinearIndependent K V.row := by
      rw [Fintype.linearIndependent_iff]; intro α hα
      let β : Idx → K := fun idx ↦
        if h : idx.2.1.val = idx.1 then α (e ⟨idx.1, idx.2.2.cast (by rw [h])⟩) else 0
      have hβ_sum : ∑ idx : Idx, β idx • D'.row (idx.1, e ⟨idx.2.1.val, idx.2.2⟩) = 0 := by
        ext ⟨q, c⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply]
        have hsplit (p : Fin kmax) : (∑ x : Σ j : { j : Fin kmax // j.val ≤ p.val }, Fin (g j.val),
              β ⟨p, x⟩ * D' (p, e ⟨x.1.val, x.2⟩) (q, c)) =
            ∑ s : Fin (g p), α (e ⟨p, s⟩) * D' (p, e ⟨p, s⟩) (q, c) := by
          rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨p, le_rfl⟩]
          · exact Finset.sum_congr rfl fun s _ ↦ by simp [β]
          · intro j _ hne; exact Finset.sum_eq_zero fun s _ ↦ by
              simp [β, show j.val ≠ p from fun h ↦ hne (Subtype.ext h)]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [Fintype.sum_sigma]; simp_rw [hsplit]; by_cases hq : q.val = kmax - 1
        · have hαc := congr_fun hα c
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
            Pi.zero_apply] at hαc
          rw [← Equiv.sum_comp e, Fintype.sum_sigma] at hαc; rw [← hαc]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp only [V, e]; rw [hD'_diag_row p s q c, ite_eq_left_iff.mpr fun h ↦ absurd hq h,
            reindex_vcatBlocks_apply]
        · exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun s _ ↦ by
            rw [hD'_diag_row p s q c, ite_eq_right_iff.mpr fun h ↦ absurd h hq, mul_zero]
      have hβ0 := Fintype.linearIndependent_iff.mp hli_Idx β hβ_sum
      intro k; obtain ⟨⟨j, s⟩, rfl⟩ := e.surjective k; simpa [β] using hβ0 ⟨j, ⟨j, le_rfl⟩, s⟩
    exact isUnit_det_of_rank_eq V (by
      rw [← Matrix.finrank_span_range_row, finrank_span_eq_card hli_V, Fintype.card_fin])
  · rintro ⟨hsum', hdet'⟩
    let V := (vcatBlocks G).reindex (finCongr hsum) (Equiv.refl (Fin m))
    have hV_det : IsUnit V.det := by convert hdet'
    have hG_all_li :
        LinearIndependent K (fun p : Σ j : Fin kmax, Fin (g j) ↦ (G p.1).row p.2) := by
      have hcomp : V.row ∘ e = fun p : Σ j : Fin kmax, Fin (g j) ↦ (G p.1).row p.2 :=
        funext fun p ↦ funext fun c ↦ reindex_vcatBlocks_apply hsum G p.1 p.2 c
      rw [← hcomp]; exact (linearIndependent_row_of_isUnit_det V hV_det).comp e e.injective
    have hli_Idx :
        LinearIndependent K (fun idx : Idx ↦ D'.row (idx.1, e ⟨idx.2.1.val, idx.2.2⟩)) := by
      rw [Fintype.linearIndependent_iff]; intro α hα
      have hby_col : ∀ (q₀ : ℕ) (hq₀ : q₀ < kmax) (idx : Idx),
          kmax - 1 - idx.1.val + idx.2.1.val.val = q₀ → α idx = 0 := by
        intro q₀; induction q₀ using Nat.strongRecOn with
        | ind q₀ ih =>
          intro hq₀
          let β : (Σ j : Fin kmax, Fin (g j)) → K := fun p ↦
            if h : p.1.val + (kmax - 1 - q₀) < kmax then
              α ⟨⟨p.1.val + (kmax - 1 - q₀), h⟩, ⟨p.1, Nat.le_add_right _ _⟩, p.2⟩ else 0
          have hG_comb : (∑ p : Σ j : Fin kmax, Fin (g j), β p • (G p.1).row p.2) = 0 := by
            ext c; have hαc := congr_fun hα (⟨q₀, hq₀⟩, c)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
              Pi.zero_apply] at hαc ⊢
            let P₁ : Idx → Prop := fun idx ↦ kmax - 1 - idx.1.val + idx.2.1.val.val = q₀
            have hterm (idx : Idx) :
                α idx * D' (idx.1, e ⟨idx.2.1.val, idx.2.2⟩) (⟨q₀, hq₀⟩, c) =
                  if P₁ idx then α idx * G idx.2.1.val idx.2.2 c else 0 := by
              rcases idx with ⟨p, ⟨j, hjp⟩, s⟩; dsimp only [P₁]
              rcases Nat.lt_trichotomy (kmax - 1 - p.val + j.val) q₀ with hlt | heq | hgt
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne,
                  ih _ hlt (by have := j.isLt; omega) ⟨p, ⟨j, hjp⟩, s⟩ rfl, zero_mul]
              · have hnotlt : ¬ p.val + q₀ < kmax - 1 := by omega
                have hexp : p.val + q₀ + 1 - kmax = j.val := by have := p.isLt; omega
                rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h]; dsimp only [D']
                rw [invertibilityMatrix_apply]; dsimp only
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotlt,
                  ← mul_outputControllabilityMatrix_apply A B C T _
                    (by omega : p.val + q₀ + 1 - kmax < kmax)]
                exact congrArg (α ⟨p, ⟨j, hjp⟩, s⟩ * ·) ((congr_arg (fun idx : Fin kmax ↦
                  (T * outputControllabilityMatrix A B C kmax) (e ⟨j, s⟩) (idx, c))
                  (Fin.ext hexp)).trans (hdiag j s c))
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']; dsimp only [D']
                rw [invertibilityMatrix_apply]; dsimp only; split_ifs with hlt
                · rw [mul_zero]
                · have hexp_lt : p.val + q₀ + 1 - kmax < j.val := by omega
                  rw [← mul_outputControllabilityMatrix_apply A B C T _ (lt_trans hexp_lt j.isLt),
                    hbelow j ⟨p.val + q₀ + 1 - kmax, lt_trans hexp_lt j.isLt⟩ hexp_lt s c, mul_zero]
            simp_rw [hterm, ← Finset.sum_filter] at hαc
            have hT_split := Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun p : Σ j : Fin kmax, Fin (g j) ↦ p.1.val + (kmax - 1 - q₀) < kmax)
              (fun p : Σ j : Fin kmax, Fin (g j) ↦ β p * G p.1 p.2 c)
            have hT₂ : (∑ p ∈ Finset.univ.filter (fun p : Σ j : Fin kmax, Fin (g j) ↦
                  ¬ p.1.val + (kmax - 1 - q₀) < kmax), β p * G p.1 p.2 c) = 0 :=
              Finset.sum_eq_zero fun p hp ↦ by
                dsimp only [β]; rw [dite_eq_right (Finset.mem_filter.mp hp).2, zero_mul]
            rw [← hT_split, hT₂, add_zero, ← hαc]
            refine Finset.sum_bij'
              (fun p hp ↦ ⟨⟨p.1.val + (kmax - 1 - q₀), (Finset.mem_filter.mp hp).2⟩,
                ⟨p.1, Nat.le_add_right _ _⟩, p.2⟩) (fun idx _ ↦ ⟨idx.2.1.val, idx.2.2⟩)
              (fun p hp ↦ by simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and]
                             at hp ⊢; omega)
              (fun idx hidx ↦ by
                simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
                have := idx.1.isLt; have := idx.2.1.property; omega)
              (fun _ _ ↦ rfl)
              (fun ⟨⟨p', hp'⟩, ⟨⟨j', hj'⟩, hjp'⟩, s'⟩ hidx ↦ by
                simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
                obtain rfl : j' + (kmax - 1 - q₀) = p' := by omega
                rfl)
              (fun p hp ↦ by dsimp only [β]; rw [dite_eq_left (Finset.mem_filter.mp hp).2])
          intro ⟨⟨p', hp'⟩, ⟨⟨j', hj'⟩, hjp'⟩, s'⟩ hidx; dsimp only at hidx hjp'
          have h0 := Fintype.linearIndependent_iff.mp hG_all_li β hG_comb ⟨⟨j', hj'⟩, s'⟩
          dsimp only [β] at h0; rw [dite_eq_left (by omega : j' + (kmax - 1 - q₀) < kmax)] at h0
          obtain rfl : j' + (kmax - 1 - q₀) = p' := by omega
          exact h0
      intro ⟨p, ⟨j, hjp⟩, s⟩
      exact hby_col (kmax - 1 - p.val + j.val) (by have := j.isLt; omega) ⟨p, ⟨j, hjp⟩, s⟩ rfl
    rw [← hD'_rank, ← Matrix.finrank_span_range_row, hD'_span, finrank_span_eq_card hli_Idx,
      hcard_Idx]

/-- **Rank criterion at order `n`**: there exists an invertible output transformation `Ty` such
that `(A, B, Ty * C)` has regular relative degree if and only if
`(invertibilityMatrix A B C n).rank` equals
`∑ j : Fin n, (outputControllabilityMatrix A B C (j.1 + 1)).rank` and
`(outputControllabilityMatrix A B C n).rank = m`. -/
theorem hasRegularRelativeDegree_mul_left_iff_rank {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    (∃ Ty : Matrix (Fin m) (Fin m) K, IsUnit Ty.det ∧ HasRegularRelativeDegree A B (Ty * C)) ↔
      (invertibilityMatrix A B C n).rank =
        ∑ j : Fin n, (outputControllabilityMatrix A B C (j.val + 1)).rank ∧
      (outputControllabilityMatrix A B C n).rank = m := by
  classical
  constructor
  · intro hreg; obtain ⟨hsum, hdet⟩ := (hasRegularRelativeDegree_mul_left_iff_rref A B C).mp hreg
    have hrank : (outputControllabilityMatrix A B C n).rank = m := by
      rw [← sum_blockRrefRank_eq_rank, hsum]
    exact ⟨(rank_invertibilityMatrix_eq_iff_blockUpper A B C hrank).mpr ⟨hsum, hdet⟩, hrank⟩
  · rintro ⟨heq, hrank⟩
    exact (hasRegularRelativeDegree_mul_left_iff_rref A B C).mpr
      ((rank_invertibilityMatrix_eq_iff_blockUpper A B C hrank).mp heq)

private lemma row_ne_zero_of_rank_eq_height {m : ℕ} {ρ : Type*} [Finite ρ] {K : Type*} [Field K]
    (M : Matrix (Fin m) ρ K) (hrank : M.rank = m) (k : Fin m) : M.row k ≠ 0 := by
  intro hrow0
  have hsub : M.rank ≤ (Finset.univ.erase k : Finset (Fin m)).card := by
    apply Matrix.rank_le_card_of_support_subset; intro i hi
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_univ,
      Set.mem_singleton_iff, true_and]
    intro hik; subst hik; exact hi hrow0
  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin] at hsub
  have hm : 0 < m := Fin.pos k; omega

/-- **Rank criterion at the output controllability index**: there exists an invertible output
transformation `Ty` such that `(A, B, Ty * C)` has regular relative degree if and only if
`(invertibilityMatrix A B C noc).rank` equals
`∑ j : Fin noc, (outputControllabilityMatrix A B C (j.1 + 1)).rank` and
`(outputControllabilityMatrix A B C n).rank = m`, where
`noc = outputControllabilityIndex A B C`. -/
theorem hasRegularRelativeDegree_mul_left_iff_rank_outputControllabilityIndex
    {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    (∃ Ty : Matrix (Fin m) (Fin m) K, IsUnit Ty.det ∧ HasRegularRelativeDegree A B (Ty * C)) ↔
      let noc := outputControllabilityIndex A B C
      (invertibilityMatrix A B C noc).rank =
        ∑ j : Fin noc, (outputControllabilityMatrix A B C (j.val + 1)).rank ∧
      (outputControllabilityMatrix A B C n).rank = m := by
  classical
  dsimp only; set noc := outputControllabilityIndex A B C
  constructor
  · intro hreg
    have hrank_n : (outputControllabilityMatrix A B C n).rank = m :=
      ((hasRegularRelativeDegree_mul_left_iff_rank A B C).mp hreg).2
    have hrank_noc := rank_outputControllabilityMatrix_outputControllabilityIndex_eq hrank_n
    rcases hreg with ⟨Ty, hTy, hrel⟩
    obtain ⟨r, hr⟩ := (hasRegularRelativeDegree_iff _ _ _).mp hrel
    have hr_le : ∀ k : Fin m, r k ≤ noc := fun k ↦ by
      by_contra hgt; have hnoc_lt : noc < r k := Nat.lt_of_not_ge hgt
      have hk := (hasMimoRowRelativeDegree_iff _ _ _ _ _).mp
        ((hasMimoRelativeDegree_iff _ _ _ _).mp
          ((hasRegularRelativeDegreeWith_iff _ _ _ _).mp hr).1 k)
      have hrow0 : (Ty * outputControllabilityMatrix A B C noc).row k = 0 := by
        ext ⟨q, c⟩; rw [Matrix.row_apply, mul_outputControllabilityMatrix_apply]
        exact congr_fun (hk.2.2.1 q.val (by have := q.isLt; omega)) c
      exact row_ne_zero_of_rank_eq_height _
        (by rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hTy, hrank_noc]) k hrow0
    exact ⟨(rank_invertibilityMatrix_eq_iff_blockUpper A B C hrank_noc).mpr
      ((rref_criterion_of_le A B C (outputControllabilityIndex_le_self A B C)).mp
        ⟨Ty, r, hTy, hr, hr_le⟩), hrank_n⟩
  · rintro ⟨heq, hrank_n⟩
    have hrank_noc := rank_outputControllabilityMatrix_outputControllabilityIndex_eq hrank_n
    obtain ⟨Ty, r, hTy, hr, _⟩ := (rref_criterion_of_le A B C
      (outputControllabilityIndex_le_self A B C)).mpr
      ((rank_invertibilityMatrix_eq_iff_blockUpper A B C hrank_noc).mp heq)
    exact ⟨Ty, hTy, (hasRegularRelativeDegree_iff _ _ _).mpr ⟨r, hr⟩⟩

end RankCriteria

end Matrix
end
