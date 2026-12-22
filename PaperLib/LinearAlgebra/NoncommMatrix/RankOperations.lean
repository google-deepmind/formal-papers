module

public import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Tactic.FinCases

/-!
# Division-Ring Matrix Rank Operations, Block Ranks, Submatrix Bounds, and Hermitian Pivots

This module extends `PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank` with dual
row/column fundamental spaces (`Matrix.rightRowSpace`, `Matrix.leftColSpace`), conjugate-transpose
rank invariance, block-diagonal and anti-diagonal rank additivity, row/column deletion bounds,
the pendant pivot rank-two identity, invertible diagonal scaling invariance, division-ring
homomorphism rank preservation, and Hermitian full-rank principal submatrices with row replacement.

## Main declarations

- `Matrix.rightRowSpace`, `Matrix.leftColSpace`: right row space (`Rᵐᵒᵖ`-submodule of `n → R`)
  and left column space (`R`-submodule of `m → R`) over any semiring `R`, with span and membership
  characterizations and `Matrix.finrank_rightRowSpace_eq_finrank_leftColSpace`.
- `Matrix.divRingRank_conjTranspose`, `Matrix.finrank_rightRowSpace_eq_divRingRank_conjTranspose`:
  conjugate-transpose rank invariance `(Aᴴ).divRingRank = A.divRingRank` over a `[StarRing D]`,
  and identification of right row rank with `(A.map star).divRingRank`.
- `Matrix.divRingRank_fromBlocks_zero`, `Matrix.divRingRank_fromBlocks_antiDiag`,
  `Matrix.divRingRank_blockDiagonal'`: exact additivity of division-ring rank on `2 × 2`
  block-diagonal, block-anti-diagonal, and dependent `blockDiagonal'` matrices.
- `Matrix.divRingRank_submatrix_row_add_one_ge`, `Matrix.divRingRank_submatrix_col_add_one_ge`,
  `Matrix.divRingRank_submatrix_compl_singleton_le`,
  `Matrix.le_divRingRank_submatrix_compl_singleton_add_two`,
  `Matrix.divRingRank_eq_divRingRank_submatrix_compl_pair_add_two`: rank deletion bounds and the
  pendant pivot rank-two deflation identity.
- `Matrix.divRingRank_diagonal_mul_mul_diagonal`,
  `Matrix.divRingRank_diagonal_mul_conjTranspose_diagonal`, `Matrix.divRingRank_map`,
  `Matrix.divRingRank_map_of_field`: diagonal scaling invariance and rank preservation under
  division-ring and field embeddings.
- `Matrix.IsHermitian.exists_principal_submatrix_isUnit`,
  `Matrix.IsHermitian.exists_row_eq_sum_and_isUnit_replace`: existence of a full-rank invertible
  principal submatrix for any Hermitian matrix over a `[DivisionRing D] [StarRing D]`, and
  basis-exchange row replacement preserving principal invertibility.
- Concrete quaternion examples over `ℍ[ℚ]` illustrating rank coincidence for Hermitian matrices,
  left/right row-rank asymmetry, and invertible Hermitian principal submatrices.

## References

* Yong Lu, Qi Shen, *The row left rank of a quaternion unit gain graph in terms of maximum
  degree*, arXiv:2504.06674 (2025) (source licensed under CC0 1.0).
-/

public section

namespace Matrix

open scoped Matrix Quaternion

/-! ### Private opposite-ring and dimension helpers -/

section PrivateHelpers

/-- Canonical `Dᵐᵒᵖ`-linear equivalence `(n → D) ≃ₗ[Dᵐᵒᵖ] (n → Dᵐᵒᵖ)` given entrywise by
`MulOpposite.op`. -/
private def piOpEquiv (n D : Type*) [Semiring D] : (n → D) ≃ₗ[Dᵐᵒᵖ] (n → Dᵐᵒᵖ) where
  toFun x i := MulOpposite.op (x i)
  invFun x i := MulOpposite.unop (x i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    ext i
    change MulOpposite.op (x i * MulOpposite.unop c) = c * MulOpposite.op (x i)
    rw [MulOpposite.op_mul, MulOpposite.op_unop]

private lemma finite_pi_op (n D : Type*) [Finite n] [DivisionRing D] :
    Module.Finite Dᵐᵒᵖ (n → D) := Module.Finite.equiv (piOpEquiv n D).symm

private lemma finite_rightColSpace {m n D : Type*} [Fintype n] [DivisionRing D]
    (A : Matrix m n D) : Module.Finite Dᵐᵒᵖ A.rightColSpace := by
  have : Module.Finite Dᵐᵒᵖ (n → D) := finite_pi_op n D
  exact Module.Finite.range A.rightMulVecLin

private lemma finite_leftRowSpace {m n D : Type*} [Fintype m] [DivisionRing D]
    (A : Matrix m n D) : Module.Finite D A.leftRowSpace := by
  rw [leftRowSpace_def]
  exact Module.Finite.range A.leftVecMulLin

/-- Any additive equivalence intertwined with a ring isomorphism between finite-dimensional vector
spaces over division rings preserves `Module.finrank`. -/
private lemma finrank_eq_of_ringEquiv {R S M N : Type*}
    [DivisionRing R] [DivisionRing S] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module S N] [Module.Finite R M]
    (e : R ≃+* S) (f : M ≃+ N) (hf : ∀ r x, f (r • x) = e r • f x) :
    Module.finrank R M = Module.finrank S N := by
  have hf_symm : ∀ s y, f.symm (s • y) = e.symm s • f.symm y := fun s y ↦ f.injective <| by
    rw [f.apply_symm_apply, hf, e.apply_symm_apply, f.apply_symm_apply]
  let b := Module.finBasis R M
  have hli : LinearIndependent S (fun i ↦ f (b i)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 : f.symm (∑ j, g j • f (b j)) = 0 := by rw [hg, map_zero]
    rw [map_sum] at h0
    have h1 : ∑ j, e.symm (g j) • b j = 0 := by
      simpa only [hf_symm, AddEquiv.symm_apply_apply] using h0
    exact e.symm.injective
      (((Fintype.linearIndependent_iff.mp b.linearIndependent) _ h1 i).trans (map_zero e.symm).symm)
  have hsp : ⊤ ≤ Submodule.span S (Set.range fun i ↦ f (b i)) := fun y _ ↦ by
    have hfy : y = ∑ i, e (b.repr (f.symm y) i) • f (b i) := by
      simpa only [AddEquiv.apply_symm_apply, map_sum, hf] using
        congrArg f (b.sum_repr (f.symm y)).symm
    rw [hfy]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]

private lemma finrank_span_singleton_le_one {R M : Type*} [DivisionRing R] [AddCommGroup M]
    [Module R M] (v : M) : Module.finrank R (Submodule.span R {v}) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv; rw [Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
  · rw [finrank_span_singleton hv]

end PrivateHelpers

/-! ### Right row space, left column space, and conjugate-transpose rank invariance -/

section RightRowLeftCol

variable {m n R D : Type*} [Semiring R] [DivisionRing D]

/-- The right row space of `A : Matrix m n R`, defined as `Aᵀ.rightColSpace` (an `Rᵐᵒᵖ`-submodule
of `n → R`). -/
@[expose] def rightRowSpace [Fintype m] (A : Matrix m n R) : Submodule Rᵐᵒᵖ (n → R) :=
  Aᵀ.rightColSpace

/-- The left column space of `A : Matrix m n R`, defined as `Aᵀ.leftRowSpace` (an `R`-submodule
of `m → R`). -/
@[expose] def leftColSpace [Fintype n] (A : Matrix m n R) : Submodule R (m → R) :=
  Aᵀ.leftRowSpace

/-- Definitional expansion of `Matrix.rightRowSpace`. -/
theorem rightRowSpace_def [Fintype m] (A : Matrix m n R) :
    A.rightRowSpace = Aᵀ.rightColSpace := rfl

/-- Definitional expansion of `Matrix.leftColSpace`. -/
theorem leftColSpace_def [Fintype n] (A : Matrix m n R) :
    A.leftColSpace = Aᵀ.leftRowSpace := rfl

/-- The right row space of `A` equals the `Rᵐᵒᵖ`-span of its rows. -/
theorem rightRowSpace_eq_span_rows [Fintype m] (A : Matrix m n R) :
    A.rightRowSpace = Submodule.span Rᵐᵒᵖ (Set.range A.row) := by
  rw [rightRowSpace_def, rightColSpace_eq_span_cols, col_transpose]

/-- The left column space of `A` equals the `R`-span of its columns. -/
theorem leftColSpace_eq_span_cols [Fintype n] (A : Matrix m n R) :
    A.leftColSpace = Submodule.span R (Set.range A.col) := by
  rw [leftColSpace_def, leftRowSpace_eq_span_rows, row_transpose]

/-- Membership characterization of `Matrix.rightRowSpace`. -/
theorem mem_rightRowSpace_iff [Fintype m] (A : Matrix m n R) (w : n → R) :
    w ∈ A.rightRowSpace ↔ ∃ y : m → R, Aᵀ *ᵥ y = w :=
  mem_rightColSpace_iff Aᵀ w

/-- Membership characterization of `Matrix.leftColSpace`. -/
theorem mem_leftColSpace_iff [Fintype n] (A : Matrix m n R) (v : m → R) :
    v ∈ A.leftColSpace ↔ ∃ x : n → R, x ᵥ* Aᵀ = v :=
  mem_leftRowSpace_iff Aᵀ v

/-- Every row `A.row i` belongs to `A.rightRowSpace`. -/
theorem row_mem_rightRowSpace [Fintype m] (A : Matrix m n R) (i : m) :
    A.row i ∈ A.rightRowSpace :=
  A.rightRowSpace_eq_span_rows.symm ▸ Submodule.subset_span ⟨i, rfl⟩

/-- Every column `A.col j` belongs to `A.leftColSpace`. -/
theorem col_mem_leftColSpace [Fintype n] (A : Matrix m n R) (j : n) :
    A.col j ∈ A.leftColSpace :=
  A.leftColSpace_eq_span_cols.symm ▸ Submodule.subset_span ⟨j, rfl⟩

/-- Equality of right row rank and left column rank over an arbitrary division ring `D`. -/
theorem finrank_rightRowSpace_eq_finrank_leftColSpace [Fintype m] [Fintype n]
    (A : Matrix m n D) :
    Module.finrank Dᵐᵒᵖ A.rightRowSpace = Module.finrank D A.leftColSpace := by
  rw [rightRowSpace_def, leftColSpace_def, finrank_rightColSpace_eq_finrank_leftRowSpace]

/-- Conjugate-transpose invariance of division-ring matrix rank over
`[DivisionRing D] [StarRing D]`: `(Aᴴ).divRingRank = A.divRingRank`. -/
theorem divRingRank_conjTranspose [StarRing D] [Fintype m] [Fintype n] (A : Matrix m n D) :
    Aᴴ.divRingRank = A.divRingRank := by
  have hmul : ∀ x : n → D, (fun j ↦ star (x j)) ᵥ* Aᴴ = fun i ↦ star ((A *ᵥ x) i) := fun x ↦ by
    ext i
    simp only [vecMul, mulVec, dotProduct, conjTranspose_apply, ← star_mul, star_sum]
  have hmem : ∀ v : m → D, v ∈ A.rightColSpace ↔ (fun i ↦ star (v i)) ∈ Aᴴ.leftRowSpace :=
    fun v ↦ by
      simp only [mem_rightColSpace_iff, mem_leftRowSpace_iff]
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨fun j ↦ star (x j), by rw [hmul, hx]⟩,
        fun ⟨y, hy⟩ ↦ ⟨fun j ↦ star (y j), funext fun i ↦ star_injective ?_⟩⟩
      have hyi := congrFun hy i
      have hmul' := congrFun (hmul (fun j ↦ star (y j))) i
      simp only [star_star] at hmul'
      exact hmul'.symm.trans hyi
  let f : A.rightColSpace ≃+ Aᴴ.leftRowSpace :=
    { toFun := fun v ↦ ⟨fun i ↦ star (v.val i), (hmem v.val).mp v.property⟩
      invFun := fun w ↦ ⟨fun i ↦ star (w.val i),
        (hmem (fun i ↦ star (w.val i))).mpr (by simpa only [star_star] using w.property)⟩
      left_inv := fun v ↦ by apply Subtype.ext; ext i; exact star_star (v.val i)
      right_inv := fun w ↦ by apply Subtype.ext; ext i; exact star_star (w.val i)
      map_add' := fun u v ↦ by apply Subtype.ext; ext i; exact star_add (u.val i) (v.val i) }
  have hf : ∀ (c : Dᵐᵒᵖ) (v : A.rightColSpace),
      f (c • v) = (starRingEquiv (R := D)).symm c • f v := fun c v ↦ by
    apply Subtype.ext; ext i
    change star (v.val i * MulOpposite.unop c) = star (MulOpposite.unop c) * star (v.val i)
    exact star_mul _ _
  have : Module.Finite Dᵐᵒᵖ A.rightColSpace := finite_rightColSpace A
  have hrank := finrank_eq_of_ringEquiv (starRingEquiv (R := D)).symm f hf
  rw [divRingRank_eq_finrank_leftRowSpace Aᴴ, ← hrank, divRingRank_def]

/-- Over `[DivisionRing D] [StarRing D]`, the right row rank of `A` equals
`(A.map star).divRingRank` (equivalently `Aᵀ.divRingRank`, which over noncommutative `D` may
differ from `A.divRingRank`). -/
theorem finrank_rightRowSpace_eq_divRingRank_conjTranspose [StarRing D] [Fintype m] [Fintype n]
    (A : Matrix m n D) :
    Module.finrank Dᵐᵒᵖ A.rightRowSpace = (A.map star).divRingRank := by
  have hct : Aᵀᴴ = A.map star := by
    ext i j
    simp [conjTranspose_apply]
  rw [rightRowSpace_def, ← divRingRank_def, ← divRingRank_conjTranspose Aᵀ, hct]

end RightRowLeftCol

/-! ### Block-diagonal and anti-diagonal rank additivity -/

section BlockRank

variable {D : Type*} [DivisionRing D]

/-- Division-ring rank is additive across `2 × 2` block-diagonal matrices `fromBlocks A 0 0 B`. -/
theorem divRingRank_fromBlocks_zero {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₁ D) (B : Matrix m₂ n₂ D) :
    (fromBlocks A 0 0 B).divRingRank = A.divRingRank + B.divRingRank := by
  have hmul : ∀ x : n₁ ⊕ n₂ → D,
      fromBlocks A (0 : Matrix m₁ n₂ D) (0 : Matrix m₂ n₁ D) B *ᵥ x =
        Sum.elim (A *ᵥ (x ∘ Sum.inl)) (B *ᵥ (x ∘ Sum.inr)) := fun x ↦ by
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  have hmem : ∀ v : m₁ ⊕ m₂ → D,
      v ∈ (fromBlocks A (0 : Matrix m₁ n₂ D) (0 : Matrix m₂ n₁ D) B).rightColSpace ↔
        v ∘ Sum.inl ∈ A.rightColSpace ∧ v ∘ Sum.inr ∈ B.rightColSpace := fun v ↦ by
    simp only [mem_rightColSpace_iff]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨⟨x ∘ Sum.inl, ?_⟩, ⟨x ∘ Sum.inr, ?_⟩⟩ <;> ext i <;> simp [hmul]
    · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
      refine ⟨Sum.elim x₁ x₂, ?_⟩
      ext (i | i) <;> simp [hmul, hx₁, hx₂]
  let e : (fromBlocks A (0 : Matrix m₁ n₂ D) (0 : Matrix m₂ n₁ D) B).rightColSpace ≃ₗ[Dᵐᵒᵖ]
      A.rightColSpace × B.rightColSpace :=
    { toFun := fun v ↦
        (⟨v.val ∘ Sum.inl, ((hmem v.val).mp v.property).1⟩, ⟨v.val ∘ Sum.inr,
            ((hmem v.val).mp v.property).2⟩)
      invFun := fun p ↦ ⟨Sum.elim p.1.val p.2.val, (hmem _).mpr ⟨p.1.property, p.2.property⟩⟩
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ by cases i <;> rfl)
      right_inv := fun p ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite Dᵐᵒᵖ A.rightColSpace := finite_rightColSpace A
  have : Module.Finite Dᵐᵒᵖ B.rightColSpace := finite_rightColSpace B
  rw [divRingRank_def, e.finrank_eq, Module.finrank_prod, divRingRank_def, divRingRank_def]

/-- Division-ring rank is additive across `2 × 2` block-anti-diagonal matrices
`fromBlocks 0 A B 0`. -/
theorem divRingRank_fromBlocks_antiDiag {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m₁ n₂ D) (B : Matrix m₂ n₁ D) :
    (fromBlocks 0 A B 0).divRingRank = A.divRingRank + B.divRingRank := by
  have hre : (fromBlocks (0 : Matrix m₁ n₁ D) A B 0).reindex
      (Equiv.refl _) (Equiv.sumComm n₁ n₂) =
      fromBlocks A (0 : Matrix m₁ n₁ D) (0 : Matrix m₂ n₂ D) B := by
    ext (i | i) (j | j) <;> rfl
  rw [← divRingRank_reindex (fromBlocks (0 : Matrix m₁ n₁ D) A B 0)
      (Equiv.refl _) (Equiv.sumComm n₁ n₂), hre, divRingRank_fromBlocks_zero]

/-- Division-ring rank is additive across dependently indexed block-diagonal matrices
`Matrix.blockDiagonal' B`. -/
theorem divRingRank_blockDiagonal' {o : Type*} [DecidableEq o] [Fintype o]
    {m' n' : o → Type*} [∀ i, Fintype (n' i)] (B : ∀ i, Matrix (m' i) (n' i) D) :
    (Matrix.blockDiagonal' B).divRingRank = ∑ i, (B i).divRingRank := by
  have hmul : ∀ (x : (Σ i, n' i) → D) (k : o),
      (fun i ↦ (Matrix.blockDiagonal' B *ᵥ x) ⟨k, i⟩) = B k *ᵥ (fun j ↦ x ⟨k, j⟩) := fun x k ↦ by
    ext i
    simp only [mulVec, dotProduct, blockDiagonal'_apply, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single k]
    · simp
    · intro k' hk'
      exact Finset.sum_eq_zero fun j _ ↦ by rw [dite_eq_right hk'.symm, zero_mul]
  have hmem : ∀ v : (Σ i, m' i) → D,
      v ∈ (Matrix.blockDiagonal' B).rightColSpace ↔
        ∀ k : o, (fun i ↦ v ⟨k, i⟩) ∈ (B k).rightColSpace :=
    fun v ↦ by
      simp only [mem_rightColSpace_iff]
      constructor
      · rintro ⟨x, rfl⟩ k
        exact ⟨fun j ↦ x ⟨k, j⟩, (hmul x k).symm⟩
      · intro hv
        choose x hx using hv
        refine ⟨fun ⟨k, j⟩ ↦ x k j, ?_⟩
        ext ⟨k, i⟩
        exact congrFun (hmul (fun ⟨k, j⟩ ↦ x k j) k) i |>.trans (congrFun (hx k) i)
  let e : (Matrix.blockDiagonal' B).rightColSpace ≃ₗ[Dᵐᵒᵖ] (∀ k : o, (B k).rightColSpace) :=
    { toFun := fun v k ↦ ⟨fun i ↦ v.val ⟨k, i⟩, (hmem v.val).mp v.property k⟩
      invFun := fun w ↦ ⟨fun ⟨k, i⟩ ↦ (w k).val i, (hmem _).mpr fun k ↦ (w k).property⟩
      left_inv := fun v ↦ Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
      right_inv := fun w ↦ funext fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : ∀ k : o, Module.Finite Dᵐᵒᵖ (B k).rightColSpace := fun k ↦ finite_rightColSpace (B k)
  rw [divRingRank_def, e.finrank_eq, Module.finrank_pi_fintype]
  rfl

end BlockRank

/-! ### Submatrix deletion bounds and pendant pivot identity -/

section SubmatrixDeletion

variable {m n V D : Type*} [DivisionRing D]

/-- Deleting a single row lowers the division-ring rank by at most `1`. -/
theorem divRingRank_submatrix_row_add_one_ge [Fintype n] (A : Matrix m n D) (i : m) :
    A.divRingRank ≤ (A.submatrix ((↑) : ({i}ᶜ : Set m) → m) id).divRingRank + 1 := by
  classical
  let eᵢ : m → D := Pi.single i (1 : D)
  let f : (m → D) →ₗ[Dᵐᵒᵖ] (({i}ᶜ : Set m) → D) :=
    LinearMap.funLeft Dᵐᵒᵖ D ((↑) : ({i}ᶜ : Set m) → m)
  let g : A.rightColSpace →ₗ[Dᵐᵒᵖ] (({i}ᶜ : Set m) → D) := f.domRestrict A.rightColSpace
  have hker : LinearMap.ker g ≤ Submodule.comap A.rightColSpace.subtype
      (Submodule.span Dᵐᵒᵖ {eᵢ}) := by
    intro v hv
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton]
    refine ⟨MulOpposite.op (v.val i), funext fun k ↦ ?_⟩
    by_cases hk : k = i
    · subst hk; simp [eᵢ]
    · have hfk : f v.val ⟨k, hk⟩ = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨k, hk⟩
      have hvk : v.val k = 0 := by simpa [f, LinearMap.funLeft_apply] using hfk
      simp [eᵢ, hk, hvk]
  have hker_dim : Module.finrank Dᵐᵒᵖ (LinearMap.ker g) ≤ 1 := by
    have : Module.Finite Dᵐᵒᵖ (Submodule.span Dᵐᵒᵖ {eᵢ}) :=
      Module.Finite.span_of_finite Dᵐᵒᵖ (Set.finite_singleton _)
    have hmap_le : (LinearMap.ker g).map A.rightColSpace.subtype ≤
        Submodule.span Dᵐᵒᵖ {eᵢ} :=
      Submodule.map_le_iff_le_comap.mpr hker
    calc
      Module.finrank Dᵐᵒᵖ (LinearMap.ker g) =
          Module.finrank Dᵐᵒᵖ ((LinearMap.ker g).map A.rightColSpace.subtype) :=
        (Submodule.equivMapOfInjective A.rightColSpace.subtype
          A.rightColSpace.injective_subtype _).finrank_eq
      _ ≤ Module.finrank Dᵐᵒᵖ (Submodule.span Dᵐᵒᵖ {eᵢ}) :=
        Submodule.finrank_mono hmap_le
      _ ≤ 1 := finrank_span_singleton_le_one eᵢ
  have hrange : LinearMap.range g = (A.submatrix ((↑) : ({i}ᶜ : Set m) → m) id).rightColSpace := by
    ext w
    simp only [LinearMap.mem_range, mem_rightColSpace_iff]
    constructor
    · rintro ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨A *ᵥ x, ⟨x, rfl⟩⟩, rfl⟩
  have : Module.Finite Dᵐᵒᵖ A.rightColSpace := finite_rightColSpace A
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, ← divRingRank_def, ← divRingRank_def] at hrn
  omega

/-- Deleting a single column lowers the division-ring rank by at most `1`. -/
theorem divRingRank_submatrix_col_add_one_ge [Fintype n] [DecidableEq n]
    (A : Matrix m n D) (j : n) :
    A.divRingRank ≤ (A.submatrix id ((↑) : ({j}ᶜ : Set n) → n)).divRingRank + 1 := by
  let B : Matrix m ({j}ᶜ : Set n) D := A.submatrix id ((↑) : ({j}ᶜ : Set n) → n)
  let L : Submodule Dᵐᵒᵖ (m → D) := Submodule.span Dᵐᵒᵖ {A.col j}
  have hle : A.rightColSpace ≤ B.rightColSpace ⊔ L := by
    rw [rightColSpace_eq_span_cols, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = j
    · subst hk
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    · have hcol : A.col k = B.col ⟨k, hk⟩ := rfl
      rw [hcol]
      exact Submodule.mem_sup_left (B.col_mem_rightColSpace ⟨k, hk⟩)
  have : Module.Finite Dᵐᵒᵖ B.rightColSpace := finite_rightColSpace B
  have : Module.Finite Dᵐᵒᵖ L := Module.Finite.span_of_finite Dᵐᵒᵖ (Set.finite_singleton _)
  have : Module.Finite Dᵐᵒᵖ ↥(B.rightColSpace ⊔ L) := inferInstance
  have hmono : A.divRingRank ≤ Module.finrank Dᵐᵒᵖ ↥(B.rightColSpace ⊔ L) := by
    rw [divRingRank_def]
    exact Submodule.finrank_mono hle
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq B.rightColSpace L
  have hL : Module.finrank Dᵐᵒᵖ L ≤ 1 := finrank_span_singleton_le_one (A.col j)
  have hB_eq : Module.finrank Dᵐᵒᵖ B.rightColSpace =
      (A.submatrix id ((↑) : ({j}ᶜ : Set n) → n)).divRingRank := rfl
  rw [hB_eq] at hmod
  omega

/-- Deleting one row and one column cannot increase the division-ring rank. -/
theorem divRingRank_submatrix_compl_singleton_le [Fintype V] [DecidableEq V]
    (A : Matrix V V D) (v : V) :
    (A.submatrix ((↑) : ({v}ᶜ : Set V) → V) ((↑) : ({v}ᶜ : Set V) → V)).divRingRank ≤
      A.divRingRank :=
  divRingRank_submatrix_le A _ _

/-- Deleting one row and one column decreases the division-ring rank by at most `2`. -/
theorem le_divRingRank_submatrix_compl_singleton_add_two [Fintype V] [DecidableEq V]
    (A : Matrix V V D) (v : V) :
    A.divRingRank ≤
      (A.submatrix ((↑) : ({v}ᶜ : Set V) → V) ((↑) : ({v}ᶜ : Set V) → V)).divRingRank + 2 := by
  have h1 := divRingRank_submatrix_row_add_one_ge A v
  have h2 := divRingRank_submatrix_col_add_one_ge
    (A.submatrix ((↑) : ({v}ᶜ : Set V) → V) id) v
  have heq : (A.submatrix ((↑) : ({v}ᶜ : Set V) → V) id).submatrix id ((↑) : ({v}ᶜ : Set V) → V) =
      A.submatrix ((↑) : ({v}ᶜ : Set V) → V) ((↑) : ({v}ᶜ : Set V) → V) := rfl
  rw [heq] at h2
  omega

/-- Pendant pivot rank-two identity: if `x ≠ y`, row `x` and column `x` of `A : Matrix V V D`
vanish away from `(x, y)` and `(y, x)` respectively, and `A x y ≠ 0` and `A y x ≠ 0`, then
deleting `{x, y}` lowers `divRingRank` by exactly `2`. -/
theorem divRingRank_eq_divRingRank_submatrix_compl_pair_add_two [Fintype V] [DecidableEq V]
    (A : Matrix V V D) {x y : V} (hxy : x ≠ y)
    (hxrow : ∀ j ≠ y, A x j = 0) (hxcol : ∀ i ≠ y, A i x = 0)
    (hAxy : A x y ≠ 0) (hAyx : A y x ≠ 0) :
    A.divRingRank =
      (A.submatrix ((↑) : ({x, y}ᶜ : Set V) → V) ((↑) : ({x, y}ᶜ : Set V) → V)).divRingRank +
        2 := by
  have hxx : A x x = 0 := hxrow x hxy
  let A₁ := A.pivotDeflate x y
  let A₂ := A₁.pivotDeflate y x
  have hA₁_yx : A₁ y x = A y x := by
    simp [A₁, pivotDeflate_apply, hxx]
  have hA₁_yx_ne : A₁ y x ≠ 0 := hA₁_yx ▸ hAyx
  have hrank1 : A₁.divRingRank + 1 = A.divRingRank := divRingRank_pivotDeflate_add_one hAxy
  have hrank2 : A₂.divRingRank + 1 = A₁.divRingRank := divRingRank_pivotDeflate_add_one hA₁_yx_ne
  have hA₂_outside : ∀ a b : V, (a = x ∨ a = y ∨ b = x ∨ b = y) → A₂ a b = 0 := by
    intro a b hab
    rcases hab with h | h | h | h
    · rw [h]
      have h1 : A₁ x b = 0 := pivotDeflate_apply_row_eq_zero hAxy b
      have h2 : A₁ x x = 0 := pivotDeflate_apply_row_eq_zero hAxy x
      simp [A₂, pivotDeflate_apply, h1, h2]
    · rw [h]; exact pivotDeflate_apply_row_eq_zero hA₁_yx_ne b
    · rw [h]; exact pivotDeflate_apply_col_eq_zero hA₁_yx_ne a
    · rw [h]
      have h1 : A₁ a y = 0 := pivotDeflate_apply_col_eq_zero hAxy a
      have h2 : A₁ y y = 0 := pivotDeflate_apply_col_eq_zero hAxy y
      simp [A₂, pivotDeflate_apply, h1, h2]
  have hA₂_inside : ∀ (a b : ({x, y}ᶜ : Set V)), A₂ a.val b.val = A a.val b.val := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have hay : a ≠ y := fun h ↦ ha (by simp [h])
    have hby : b ≠ y := fun h ↦ hb (by simp [h])
    have hAxb : A x b = 0 := hxrow b hby
    have hAax : A a x = 0 := hxcol a hay
    have hA₁_ab : A₁ a b = A a b := by simp [A₁, pivotDeflate_apply, hAxb]
    have hA₁_ax : A₁ a x = 0 := by simp [A₁, pivotDeflate_apply, hAax, hxx]
    simp [A₂, pivotDeflate_apply, hA₁_ab, hA₁_ax]
  let S := A.submatrix ((↑) : ({x, y}ᶜ : Set V) → V) ((↑) : ({x, y}ᶜ : Set V) → V)
  have hmul : ∀ u : V → D,
      (fun a : ({x, y}ᶜ : Set V) ↦ (A₂ *ᵥ u) a.val) =
          S *ᵥ (fun b : ({x, y}ᶜ : Set V) ↦ u b.val) := by
    intro u
    ext a
    simp only [mulVec, dotProduct, S, submatrix_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype (p := fun b ↦ b ∈ ({x, y}ᶜ : Set V))]
    have hzero : ∑ b : {b : V // b ∉ ({x, y}ᶜ : Set V)}, A₂ a.val b.val * u b.val = 0 := by
      refine Finset.sum_eq_zero fun ⟨b, hb⟩ _ ↦ ?_
      have hmem : b = x ∨ b = y := by simpa using Set.notMem_compl_iff.mp hb
      have h0 : A₂ a.val b = 0 := hA₂_outside a.val b (by rcases hmem with rfl | rfl <;> simp)
      simp [h0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hA₂_inside a b]
  have hmem : ∀ v : V → D,
      v ∈ A₂.rightColSpace ↔
        (∀ a : V, a ∉ ({x, y}ᶜ : Set V) → v a = 0) ∧
          (fun a : ({x, y}ᶜ : Set V) ↦ v a.val) ∈ S.rightColSpace := by
    intro v
    simp only [mem_rightColSpace_iff]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨fun a ha ↦ ?_, ⟨fun b ↦ u b.val, (hmul u).symm⟩⟩
      simp only [mulVec, dotProduct]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hmem' : a = x ∨ a = y := by simpa using Set.notMem_compl_iff.mp ha
      have h0 : A₂ a b = 0 := hA₂_outside a b (by rcases hmem' with rfl | rfl <;> simp)
      simp [h0]
    · rintro ⟨hv0, ⟨u, hu⟩⟩
      let uExt : V → D := fun b ↦ if hb : b ∈ ({x, y}ᶜ : Set V) then u ⟨b, hb⟩ else 0
      refine ⟨uExt, ?_⟩
      ext a
      by_cases ha : a ∈ ({x, y}ᶜ : Set V)
      · have hmu := congrFun (hmul uExt) ⟨a, ha⟩
        have huExt : (fun b : ({x, y}ᶜ : Set V) ↦ uExt b.val) = u :=
          funext fun ⟨b, hb⟩ ↦ by dsimp only [uExt]; rw [dite_eq_left hb]
        rw [huExt] at hmu
        exact hmu.trans (congrFun hu ⟨a, ha⟩)
      · rw [hv0 a ha]
        simp only [mulVec, dotProduct]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hmem' : a = x ∨ a = y := by simpa using Set.notMem_compl_iff.mp ha
        have h0 : A₂ a b = 0 := hA₂_outside a b (by rcases hmem' with rfl | rfl <;> simp)
        simp [h0]
  let e : A₂.rightColSpace ≃ₗ[Dᵐᵒᵖ] S.rightColSpace :=
    { toFun := fun v ↦ ⟨fun a ↦ v.val a.val, ((hmem v.val).mp v.property).2⟩
      invFun := fun w ↦ ⟨fun a ↦ if ha : a ∈ ({x, y}ᶜ : Set V) then w.val ⟨a, ha⟩ else 0,
        (hmem _).mpr ⟨fun a ha ↦ by simp [ha], by
          have : (fun a : ({x, y}ᶜ : Set V) ↦
              if ha : a.val ∈ ({x, y}ᶜ : Set V) then w.val ⟨a.val, ha⟩ else 0) = w.val :=
            funext fun ⟨a, ha⟩ ↦ by simp [ha]
          rw [this]; exact w.property⟩⟩
      left_inv := fun v ↦ Subtype.ext (funext fun a ↦ by
        by_cases ha : a ∈ ({x, y}ᶜ : Set V)
        · simp [ha]
        · simp [ha, ((hmem v.val).mp v.property).1 a ha])
      right_inv := fun w ↦ Subtype.ext (funext fun ⟨a, ha⟩ ↦ by simp [ha])
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrankS : A₂.divRingRank = S.divRingRank := by
    rw [divRingRank_def, e.finrank_eq, divRingRank_def]
  dsimp only [S] at hrankS
  omega

end SubmatrixDeletion

/-! ### Diagonal scaling and homomorphism rank preservation -/

section ScalingAndEmbedding

variable {m n D : Type*} [DivisionRing D]

private lemma isUnit_diagonal_of_ne_zero [DecidableEq m] [Fintype m]
    {d : m → D} (hd : ∀ i, d i ≠ 0) : IsUnit (diagonal d) := by
  refine ⟨⟨diagonal d, diagonal (fun i ↦ (d i)⁻¹), ?_, ?_⟩, rfl⟩
  · ext i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [hd i]
    · simp [hij]
  · ext i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [hd i]
    · simp [hij]

/-- Scaling on the left and right by invertible diagonal matrices preserves division-ring matrix
rank. -/
theorem divRingRank_diagonal_mul_mul_diagonal [DecidableEq m] [Fintype m]
    [DecidableEq n] [Fintype n] (A : Matrix m n D)
    {d₁ : m → D} {d₂ : n → D} (hd₁ : ∀ i, d₁ i ≠ 0) (hd₂ : ∀ j, d₂ j ≠ 0) :
    (diagonal d₁ * A * diagonal d₂).divRingRank = A.divRingRank := by
  rw [divRingRank_eq_of_mul_isUnit (isUnit_diagonal_of_ne_zero hd₂),
    divRingRank_eq_of_isUnit_mul (isUnit_diagonal_of_ne_zero hd₁)]

/-- Congruence scaling `diagonal d * A * (diagonal d)ᴴ` by a nonvanishing diagonal matrix preserves
division-ring matrix rank. -/
theorem divRingRank_diagonal_mul_conjTranspose_diagonal [StarRing D]
    [DecidableEq m] [Fintype m] (A : Matrix m m D) {d : m → D} (hd : ∀ i, d i ≠ 0) :
    (diagonal d * A * (diagonal d)ᴴ).divRingRank = A.divRingRank := by
  rw [diagonal_conjTranspose]
  exact divRingRank_diagonal_mul_mul_diagonal A hd fun i ↦ star_ne_zero.mpr (hd i)

/-- Any ring homomorphism `f : D₁ →+* D₂` between division rings preserves `Matrix.divRingRank`. -/
theorem divRingRank_map {D₁ D₂ : Type*} [DivisionRing D₁] [DivisionRing D₂]
    [Fintype n] (f : D₁ →+* D₂) (M : Matrix m n D₁) :
    (M.map f).divRingRank = M.divRingRank := by
  classical
  let r := M.divRingRank
  obtain ⟨U, V, hUV⟩ := exists_eq_mul_fin_divRingRank M
  have hmap_mul : M.map f = U.map f * V.map f := by
    ext i j
    have hM := congrArg (fun X : Matrix m n D₁ ↦ f (X i j)) hUV
    simpa [Matrix.mul_apply, map_sum, map_mul] using hM
  have hle : (M.map f).divRingRank ≤ r := by
    rw [hmap_mul]
    exact (divRingRank_mul_le_left (U.map f) (V.map f)).trans
      ((divRingRank_le_card_cols (U.map f)).trans_eq (Fintype.card_fin _))
  obtain ⟨s, hs_card, hs_li⟩ := exists_linearIndependent_cols_card_eq_divRingRank M
  let C : Matrix m s D₁ := M.submatrix id ((↑) : s → n)
  have hC_inj : Function.Injective C.rightMulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, rightMulVecLin_apply, mulVec_eq_sum_smul_col] at hx
    have hsum : ∑ j : s, MulOpposite.op (x j) • M.col j.val = 0 := hx
    ext j
    exact MulOpposite.op_injective (Fintype.linearIndependent_iff.mp hs_li _ hsum j)
  let W : Submodule D₁ (s → D₁) := Submodule.span D₁ (Set.range C.row)
  have hW_top : W = ⊤ := by
    by_contra hne
    let Q := (s → D₁) ⧸ W
    have hQ : Nontrivial Q := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨q₀, hq₀⟩ := exists_ne (0 : Q)
    obtain ⟨κ, b, hb_inj, hb_sp, hb_li⟩ :=
      exists_linearIndependent' (K := D₁) (fun x : Q ↦ x)
    let bas := Module.Basis.mk hb_li (le_of_eq (hb_sp.trans (by simp)).symm)
    have hnonzero : ∃ k : κ, bas.repr q₀ k ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : q₀ = 0 := bas.repr.map_eq_zero_iff.mp (Finsupp.ext hall)
      exact hq₀ h0
    obtain ⟨k, hk⟩ := hnonzero
    let φ : Q →ₗ[D₁] D₁ := bas.coord k
    let ψ : (s → D₁) →ₗ[D₁] D₁ := φ.comp W.mkQ
    let x : s → D₁ := fun j ↦ ψ (Pi.single j 1)
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hψ0 : ψ = 0 := by
        apply LinearMap.ext
        intro v
        have hv : v = ∑ j : s, v j • Pi.single j (1 : D₁) := by
          ext j'; simp [Finset.sum_apply, Pi.single_apply]
        have hx0' : ∀ j : s, ψ (Pi.single j 1) = 0 := fun j ↦ congrFun hx0 j
        calc
          ψ v = ψ (∑ j : s, v j • Pi.single j (1 : D₁)) := congrArg ψ hv
          _ = ∑ j : s, v j • ψ (Pi.single j 1) := by simp [map_sum]
          _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hx0' j, smul_zero]
      have hφq : φ q₀ ≠ 0 := hk
      obtain ⟨v₀, rfl⟩ := Submodule.Quotient.mk_surjective W q₀
      exact hφq (LinearMap.congr_fun hψ0 v₀)
    have hCx : C *ᵥ x = 0 := by
      ext i
      have hi : C.row i ∈ W := Submodule.subset_span ⟨i, rfl⟩
      have hψi : ψ (C.row i) = 0 := by
        change φ (W.mkQ (C.row i)) = 0
        have hmk : W.mkQ (C.row i) = 0 :=
          LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact hi)
        rw [hmk, map_zero]
      have hrow : C.row i = ∑ j : s, C i j • Pi.single j (1 : D₁) := by
        ext j'; simp [Finset.sum_apply, Pi.single_apply]
      calc
        (C *ᵥ x) i = ∑ j : s, C i j * x j := rfl
        _ = ψ (∑ j : s, C i j • Pi.single j (1 : D₁)) := by
          simp [x, map_sum, map_smul, smul_eq_mul]
        _ = ψ (C.row i) := congrArg ψ hrow.symm
        _ = 0 := hψi
    exact hx_ne (hC_inj (by simpa [rightMulVecLin_apply] using hCx))
  obtain ⟨τ, a, ha_inj, ha_sp, ha_li⟩ := exists_linearIndependent' (K := D₁) C.row
  have : Finite τ := ha_li.finite_of_isNoetherian
  have : Fintype τ := Fintype.ofFinite τ
  let t : Finset m := Finset.univ.image a
  let eτ : τ ≃ t := Equiv.ofBijective
    (fun k ↦ ⟨a k, Finset.mem_image_of_mem a (Finset.mem_univ k)⟩)
    ⟨fun k₁ k₂ h ↦ ha_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨k, rfl⟩⟩
  have hsp_eq : Submodule.span D₁ (Set.range (C.row ∘ a)) = ⊤ := ha_sp.trans hW_top
  let b := (Module.Basis.span ha_li).map (LinearEquiv.ofEq _ _ hsp_eq)
  have ht_card : t.card = s.card := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ,
      ← Module.finrank_eq_card_basis b, finrank_top, Module.finrank_pi, Fintype.card_coe]
  let B : Matrix t s D₁ := C.submatrix ((↑) : t → m) id
  have hB_row : B.leftRowSpace = ⊤ := by
    rw [leftRowSpace_eq_span_rows, eq_top_iff, ← hsp_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨eτ k, rfl⟩
  have hB_rank : B.divRingRank = s.card := by
    rw [divRingRank_eq_finrank_leftRowSpace, hB_row, finrank_top,
      Module.finrank_pi, Fintype.card_coe]
  let e : s ≃ t := Fintype.equivOfCardEq (by simp [ht_card])
  let B' : Matrix s s D₁ := B.submatrix e id
  have hB'_rank : B'.divRingRank = Fintype.card s := by
    rw [show B' = B.reindex e.symm (Equiv.refl _) from rfl, divRingRank_reindex, hB_rank]
    exact (Fintype.card_coe s).symm
  obtain ⟨u, hu⟩ := (isUnit_iff_divRingRank_eq B').mpr hB'_rank
  let uInv : Matrix s s D₁ := ↑u⁻¹
  have hu₁ : B' * uInv = 1 := hu ▸ u.mul_inv
  have hu₂ : uInv * B' = 1 := hu ▸ u.inv_mul
  have hmap₁ : B'.map f * uInv.map f = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix s s D₁ ↦ f (M i j)) hu₁
    simpa [Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply, apply_ite] using h
  have hmap₂ : uInv.map f * B'.map f = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix s s D₁ ↦ f (M i j)) hu₂
    simpa [Matrix.mul_apply, map_sum, map_mul, Matrix.one_apply, apply_ite] using h
  have hB'_unit : IsUnit (B'.map f) := ⟨⟨B'.map f, uInv.map f, hmap₁, hmap₂⟩, rfl⟩
  have hge : r ≤ (M.map f).divRingRank := by
    have h1 : (B'.map f).divRingRank = Fintype.card s :=
      (isUnit_iff_divRingRank_eq (B'.map f)).mp hB'_unit
    have h2 : B'.map f = (M.map f).submatrix (fun j ↦ (e j).val) ((↑) : s → n) := rfl
    have h3 : (B'.map f).divRingRank ≤ (M.map f).divRingRank := by
      rw [h2]; exact divRingRank_submatrix_le (M.map f) _ _
    have h4 : Fintype.card s = s.card := Fintype.card_coe s
    omega
  exact le_antisymm hle hge

/-- Embedding a matrix over a field `K` into a division ring `D` via `f : K →+* D` preserves
rank: `(M.map f).divRingRank = M.rank`. -/
theorem divRingRank_map_of_field {K : Type*} [Field K] [Fintype n] (f : K →+* D)
    (M : Matrix m n K) :
    (M.map f).divRingRank = M.rank :=
  (divRingRank_map f M).trans (divRingRank_eq_rank_of_field M)

end ScalingAndEmbedding

/-! ### Hermitian full-rank principal submatrices and row replacement -/

section HermitianPrincipal

variable {V D : Type*} [DivisionRing D] [StarRing D]

/-- Private bridge: if `A : Matrix V V D` is Hermitian and `s : Finset V` has
`s.card = A.divRingRank` and its row submatrix `A.submatrix ((↑) : s → V) id` has rank `s.card`,
then the principal `s × s` submatrix of `A` is a unit. -/
private lemma isUnit_principal_submatrix_of_row_rank [Fintype V] [DecidableEq V]
    {A : Matrix V V D} (hA : A.IsHermitian) {s : Finset V}
    (hs_card : s.card = A.divRingRank)
    (hR_rank : (A.submatrix ((↑) : s → V) id).divRingRank = s.card) :
    IsUnit (A.submatrix ((↑) : s → V) ((↑) : s → V)) := by
  let R : Matrix s V D := A.submatrix ((↑) : s → V) id
  let C : Matrix V s D := A.submatrix id ((↑) : s → V)
  have hR_conj : Rᴴ = C := by
    ext i j
    simpa [R, C, conjTranspose_apply] using hA.apply i j.val
  have hC_rank : C.divRingRank = A.divRingRank := by
    rw [← hR_conj, divRingRank_conjTranspose, hR_rank, hs_card]
  have hle : C.rightColSpace ≤ A.rightColSpace := by
    rw [rightColSpace_eq_span_cols, rightColSpace_eq_span_cols]
    exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.val, rfl⟩)
  have : Module.Finite Dᵐᵒᵖ A.rightColSpace := finite_rightColSpace A
  have hcol_eq : C.rightColSpace = A.rightColSpace :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [← divRingRank_def, ← divRingRank_def, hC_rank])
  have hcol_mem : ∀ k : V, ∃ q : s → D, C *ᵥ q = A.col k := fun k ↦
    (mem_rightColSpace_iff C (A.col k)).mp (hcol_eq.symm ▸ A.col_mem_rightColSpace k)
  choose q hq using hcol_mem
  let Q : Matrix s V D := of fun j k ↦ q k j
  have hCQ : C * Q = A := by
    ext i k
    have hqi := congrFun (hq k) i
    simpa [Q, Matrix.mul_apply, mulVec, dotProduct] using hqi
  let B : Matrix s s D := A.submatrix ((↑) : s → V) ((↑) : s → V)
  have hBQ : B * Q = R := by
    ext i k
    have hik := congrArg (fun M : Matrix V V D ↦ M i.val k) hCQ
    simpa [B, R, C, Matrix.mul_apply] using hik
  have hB_ge : s.card ≤ B.divRingRank := by
    have hR_rank' : R.divRingRank = s.card := hR_rank
    rw [← hR_rank', ← hBQ]
    exact divRingRank_mul_le_left B Q
  have hB_le : B.divRingRank ≤ Fintype.card s := divRingRank_le_card_cols B
  have hB_eq : B.divRingRank = Fintype.card s := by
    have hcard : Fintype.card s = s.card := Fintype.card_coe s
    omega
  exact (isUnit_iff_divRingRank_eq B).mpr hB_eq

/-- Every Hermitian matrix `A : Matrix V V D` over a division ring with `StarRing` admits an
invertible principal submatrix of size `A.divRingRank`. -/
theorem IsHermitian.exists_principal_submatrix_isUnit [Fintype V] [DecidableEq V]
    {A : Matrix V V D} (hA : A.IsHermitian) :
    ∃ s : Finset V, s.card = A.divRingRank ∧
      IsUnit (A.submatrix ((↑) : s → V) ((↑) : s → V)) := by
  obtain ⟨s, hs_card, hs_li⟩ := exists_linearIndependent_cols_card_eq_divRingRank A
  let C : Matrix V s D := A.submatrix id ((↑) : s → V)
  have hC_li : LinearIndependent Dᵐᵒᵖ (fun j : s ↦ C.col j) := hs_li
  have hC_rank : C.divRingRank = s.card := by
    have h1 : Fintype.card s ≤ C.divRingRank := by
      have : Module.Finite Dᵐᵒᵖ C.rightColSpace := finite_rightColSpace C
      let v : s → C.rightColSpace := fun j ↦ ⟨C.col j, C.col_mem_rightColSpace j⟩
      have hv : LinearIndependent Dᵐᵒᵖ v := hC_li.of_comp C.rightColSpace.subtype
      rw [divRingRank_def]
      exact hv.fintype_card_le_finrank
    have h2 : C.divRingRank ≤ Fintype.card s := divRingRank_le_card_cols C
    have hcard : Fintype.card s = s.card := Fintype.card_coe s
    omega
  let R : Matrix s V D := A.submatrix ((↑) : s → V) id
  have hC_conj : Cᴴ = R := by
    ext i j
    simpa [C, R, conjTranspose_apply] using hA.apply i.val j
  have hR_rank : R.divRingRank = s.card := by
    rw [← hC_conj, divRingRank_conjTranspose, hC_rank]
  exact ⟨s, hs_card, isUnit_principal_submatrix_of_row_rank hA hs_card hR_rank⟩

/-- Given a Hermitian matrix `A : Matrix V V D`, an invertible full-rank principal submatrix on
`s : Finset V`, and `v ∉ s`, row `v` is a left `D`-linear combination of the rows indexed by `s`,
and replacing any index `x ∈ s` with a nonzero coefficient by `v` preserves cardinality and
principal invertibility. -/
theorem IsHermitian.exists_row_eq_sum_and_isUnit_replace [Fintype V] [DecidableEq V]
    {A : Matrix V V D} (hA : A.IsHermitian) {s : Finset V}
    (hs_card : s.card = A.divRingRank)
    (hs_unit : IsUnit (A.submatrix ((↑) : s → V) ((↑) : s → V)))
    {v : V} (hv : v ∉ s) :
    ∃ c : s → D, (∀ j : V, A v j = ∑ i : s, c i * A i.val j) ∧
      ∀ x : s, c x ≠ 0 →
        let s' := insert v (s.erase x.val)
        s'.card = A.divRingRank ∧ IsUnit (A.submatrix ((↑) : s' → V) ((↑) : s' → V)) := by
  let R : Matrix s V D := A.submatrix ((↑) : s → V) id
  let B : Matrix s s D := A.submatrix ((↑) : s → V) ((↑) : s → V)
  have hB_rank : B.divRingRank = s.card := by
    rw [(isUnit_iff_divRingRank_eq B).mp hs_unit, Fintype.card_coe]
  have hR_rank : R.divRingRank = A.divRingRank := by
    have h1 : B.divRingRank ≤ R.divRingRank := divRingRank_submatrix_le R id ((↑) : s → V)
    have h2 : R.divRingRank ≤ A.divRingRank := divRingRank_submatrix_le A ((↑) : s → V) id
    omega
  have hR_le : R.leftRowSpace ≤ A.leftRowSpace := by
    rw [leftRowSpace_eq_span_rows, leftRowSpace_eq_span_rows]
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩)
  have : Module.Finite D A.leftRowSpace := finite_leftRowSpace A
  have hR_eq : R.leftRowSpace = A.leftRowSpace := Submodule.eq_of_le_of_finrank_eq hR_le <| by
    rw [← divRingRank_eq_finrank_leftRowSpace, ← divRingRank_eq_finrank_leftRowSpace, hR_rank]
  have hv_mem : A.row v ∈ R.leftRowSpace := hR_eq.symm ▸ A.row_mem_leftRowSpace v
  obtain ⟨c, hc⟩ := (mem_leftRowSpace_iff R (A.row v)).mp hv_mem
  refine ⟨c, fun j ↦ ?_, fun x hcx ↦ ?_⟩
  · have hcj := congrFun hc j
    simpa [R, vecMul, dotProduct, row_apply] using hcj.symm
  · dsimp only
    let s' := insert v (s.erase x.val)
    have hcard_s' : s'.card = A.divRingRank := by
      have hv_erase : v ∉ s.erase x.val := fun h ↦ hv (Finset.mem_of_mem_erase h)
      have hpos : 0 < s.card := Finset.card_pos.mpr ⟨x.val, x.property⟩
      rw [Finset.card_insert_of_notMem hv_erase, Finset.card_erase_of_mem x.property]
      omega
    let R' : Matrix s' V D := A.submatrix ((↑) : s' → V) id
    have hR'_le : R'.leftRowSpace ≤ A.leftRowSpace := by
      rw [leftRowSpace_eq_span_rows, leftRowSpace_eq_span_rows]
      exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.val, rfl⟩)
    have hR_le_R' : R.leftRowSpace ≤ R'.leftRowSpace := by
      rw [leftRowSpace_eq_span_rows, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hix : i = x
      · have hv_row : A.row v = ∑ k : s, c k • A.row k.val := by
          ext j
          have hcj := congrFun hc j
          simpa [R, vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcj.symm
        have hsplit : A.row v =
            c x • A.row x.val + ∑ k ∈ Finset.univ.erase x, c k • A.row k.val := by
          rw [hv_row, ← Finset.add_sum_erase Finset.univ (fun k : s ↦ c k • A.row k.val)
            (Finset.mem_univ x)]
        have hx_expr : A.row x.val =
            (c x)⁻¹ • (A.row v - ∑ k ∈ Finset.univ.erase x, c k • A.row k.val) := by
          rw [hsplit, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hcx, one_smul]
        have hv_in : A.row v ∈ R'.leftRowSpace := by
          have hv' : v ∈ s' := Finset.mem_insert_self v _
          exact R'.row_mem_leftRowSpace ⟨v, hv'⟩
        have hsum_in : (∑ k ∈ Finset.univ.erase x, c k • A.row k.val) ∈ R'.leftRowSpace := by
          refine R'.leftRowSpace.sum_mem fun k hk ↦ R'.leftRowSpace.smul_mem _ ?_
          have hkx : k.val ≠ x.val := fun h ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h)
          have hk' : k.val ∈ s' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hkx, k.property⟩)
          exact R'.row_mem_leftRowSpace ⟨k.val, hk'⟩
        have hrow_eq : R.row i = A.row x.val := by rw [hix]; rfl
        rw [hrow_eq, hx_expr]
        exact R'.leftRowSpace.smul_mem _ (R'.leftRowSpace.sub_mem hv_in hsum_in)
      · have hix' : i.val ≠ x.val := fun h ↦ hix (Subtype.ext h)
        have hi' : i.val ∈ s' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hix', i.property⟩)
        exact R'.row_mem_leftRowSpace ⟨i.val, hi'⟩
    have hR'_eq : R'.leftRowSpace = A.leftRowSpace := le_antisymm hR'_le (hR_eq ▸ hR_le_R')
    have hR'_rank : R'.divRingRank = s'.card := by
      rw [divRingRank_eq_finrank_leftRowSpace, hR'_eq, ← divRingRank_eq_finrank_leftRowSpace,
        hcard_s']
    exact ⟨hcard_s', isUnit_principal_submatrix_of_row_rank hA hcard_s' hR'_rank⟩

end HermitianPrincipal

/-! ### Concrete examples over the rational quaternions `ℍ[ℚ]` -/

section QuaternionWitnesses

private abbrev qI : ℍ[ℚ] := ⟨0, 1, 0, 0⟩

private abbrev qJ : ℍ[ℚ] := ⟨0, 0, 1, 0⟩

private abbrev qK : ℍ[ℚ] := ⟨0, 0, 0, 1⟩

/-- Over `ℍ[ℚ]`, the Hermitian matrix `[[1, i], [-i, 1]]` has all four ranks
(`rightColSpace`, `leftRowSpace`, `rightRowSpace`, `leftColSpace`) equal to `1`. -/
theorem exists_all_four_ranks_eq_one_quaternion :
    ∃ A : Matrix (Fin 2) (Fin 2) ℍ[ℚ],
      A.IsHermitian ∧
      Module.finrank ℍ[ℚ]ᵐᵒᵖ A.rightColSpace = 1 ∧
      Module.finrank ℍ[ℚ] A.leftRowSpace = 1 ∧
      Module.finrank ℍ[ℚ]ᵐᵒᵖ A.rightRowSpace = 1 ∧
      Module.finrank ℍ[ℚ] A.leftColSpace = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℚ] :=
    of fun r c ↦ match r, c with | 0, 0 => 1 | 0, 1 => qI | 1, 0 => -qI | 1, 1 => 1
  have hHerm : A.IsHermitian := IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> (apply QuaternionAlgebra.ext <;> simp [A, qI])
  have hcol1 : A.col 1 = MulOpposite.op qI • A.col 0 := funext fun r ↦ by
    fin_cases r <;> (apply QuaternionAlgebra.ext <;> simp [A, qI])
  have hcol0_ne : A.col 0 ≠ 0 := fun h0 ↦ by
    have hre := congrArg QuaternionAlgebra.re (congrFun h0 0); simp [A] at hre
  have hright : A.rightColSpace = Submodule.span ℍ[ℚ]ᵐᵒᵖ {A.col 0} := by
    rw [rightColSpace_eq_span_cols]
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨0, rfl⟩)))
    rintro _ ⟨c, rfl⟩; fin_cases c
    · exact Submodule.subset_span rfl
    · change A.col 1 ∈ _; rw [hcol1]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hrank : A.divRingRank = 1 := by
    rw [divRingRank_def, hright, finrank_span_singleton hcol0_ne]
  have hTcol1 : Aᵀ.col 1 = MulOpposite.op (-qI) • Aᵀ.col 0 := funext fun r ↦ by
    fin_cases r <;> (apply QuaternionAlgebra.ext <;> simp [A, qI])
  have hTcol0_ne : Aᵀ.col 0 ≠ 0 := fun h0 ↦ by
    have hre := congrArg QuaternionAlgebra.re (congrFun h0 0); simp [A] at hre
  have hTright : Aᵀ.rightColSpace = Submodule.span ℍ[ℚ]ᵐᵒᵖ {Aᵀ.col 0} := by
    rw [rightColSpace_eq_span_cols]
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨0, rfl⟩)))
    rintro _ ⟨c, rfl⟩; fin_cases c
    · exact Submodule.subset_span rfl
    · change Aᵀ.col 1 ∈ _; rw [hTcol1]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hTrank : Aᵀ.divRingRank = 1 := by
    rw [divRingRank_def, hTright, finrank_span_singleton hTcol0_ne]
  refine ⟨A, hHerm, hrank, ?_, hTrank, ?_⟩
  · rw [← divRingRank_eq_finrank_leftRowSpace, hrank]
  · rw [← finrank_rightRowSpace_eq_finrank_leftColSpace, rightRowSpace_def,
      ← divRingRank_def, hTrank]

/-- Over `ℍ[ℚ]`, the matrix `[[1 + k, j + i], [-i, 1]]` has left row rank equal to right column
rank equal to `1`, whereas its right row rank and left column rank equal `2`. -/
theorem exists_rowLeft_ne_rowRight_quaternion :
    ∃ B : Matrix (Fin 2) (Fin 2) ℍ[ℚ],
      Module.finrank ℍ[ℚ] B.leftRowSpace = 1 ∧
      Module.finrank ℍ[ℚ]ᵐᵒᵖ B.rightColSpace = 1 ∧
      Module.finrank ℍ[ℚ]ᵐᵒᵖ B.rightRowSpace = 2 ∧
      Module.finrank ℍ[ℚ] B.leftColSpace = 2 := by
  let B : Matrix (Fin 2) (Fin 2) ℍ[ℚ] :=
    of fun r c ↦ match r, c with
      | 0, 0 => 1 + qK | 0, 1 => qJ + qI | 1, 0 => -qI | 1, 1 => 1
  have hrow0 : B.row 0 = (qJ + qI) • B.row 1 := funext fun c ↦ by
    fin_cases c <;> (apply QuaternionAlgebra.ext <;> simp [B, qI, qJ, qK])
  have hrow1_ne : B.row 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg QuaternionAlgebra.re (congrFun h0 1); simp [B] at hre
  have hleftRow : B.leftRowSpace = Submodule.span ℍ[ℚ] {B.row 1} := by
    rw [leftRowSpace_eq_span_rows]
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨1, rfl⟩)))
    rintro _ ⟨r, rfl⟩; fin_cases r
    · change B.row 0 ∈ _; rw [hrow0]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · exact Submodule.subset_span rfl
  have hlrank : Module.finrank ℍ[ℚ] B.leftRowSpace = 1 := by
    rw [hleftRow, finrank_span_singleton hrow1_ne]
  have hrrank : Module.finrank ℍ[ℚ]ᵐᵒᵖ B.rightColSpace = 1 := by
    rw [← divRingRank_def, divRingRank_eq_finrank_leftRowSpace, hlrank]
  have hTinj : Function.Injective Bᵀ.rightMulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, rightMulVecLin_apply] at hx
    have h0 : (1 + qK) * x 0 + (-qI) * x 1 = 0 := by
      simpa [B, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 0
    have h1 : (qJ + qI) * x 0 + x 1 = 0 := by
      simpa [B, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 1
    have hx1 : x 1 = -((qJ + qI) * x 0) := eq_neg_of_add_eq_zero_right h1
    have h2 : (1 + qK + qI * (qJ + qI)) * x 0 = 0 := by
      rw [hx1] at h0
      simpa only [neg_mul, mul_neg, neg_neg, mul_assoc, add_mul] using h0
    have hcoef_ne : (1 + qK + qI * (qJ + qI) : ℍ[ℚ]) ≠ 0 := fun hc ↦ by
      have hk := congrArg QuaternionAlgebra.imK hc; simp [qI, qJ, qK] at hk
    have hx0 : x 0 = 0 := (mul_eq_zero.mp h2).resolve_left hcoef_ne
    have hx1' : x 1 = 0 := by rw [hx1, hx0, mul_zero, neg_zero]
    exact funext fun c ↦ by fin_cases c <;> assumption
  have hTunit : IsUnit Bᵀ := (isUnit_iff_injective_rightMulVecLin Bᵀ).mpr hTinj
  have hTrank : Bᵀ.divRingRank = 2 := by
    simpa using (isUnit_iff_divRingRank_eq Bᵀ).mp hTunit
  refine ⟨B, hlrank, hrrank, ?_, ?_⟩
  · rw [rightRowSpace_def, ← divRingRank_def, hTrank]
  · rw [← finrank_rightRowSpace_eq_finrank_leftColSpace, rightRowSpace_def,
      ← divRingRank_def, hTrank]

/-- Over `ℍ[ℚ]`, there exists a `3 × 3` Hermitian matrix of rank `2` with a singular `{0, 1}`
principal submatrix and an invertible `{0, 2}` principal submatrix. -/
theorem exists_hermitian_principal_submatrix_quaternion :
    ∃ H : Matrix (Fin 3) (Fin 3) ℍ[ℚ],
      H.IsHermitian ∧ H.divRingRank = 2 ∧
      ¬ IsUnit (H.submatrix ((↑) : ({0, 1} : Finset (Fin 3)) → Fin 3)
        ((↑) : ({0, 1} : Finset (Fin 3)) → Fin 3)) ∧
      IsUnit (H.submatrix ((↑) : ({0, 2} : Finset (Fin 3)) → Fin 3)
        ((↑) : ({0, 2} : Finset (Fin 3)) → Fin 3)) := by
  let qTwo : ℍ[ℚ] := ⟨2, 0, 0, 0⟩
  let H : Matrix (Fin 3) (Fin 3) ℍ[ℚ] :=
    of fun r c ↦ match r, c with
      | 0, 0 => 1 | 0, 1 => qI | 0, 2 => qJ
      | 1, 0 => -qI | 1, 1 => 1 | 1, 2 => -qK
      | 2, 0 => -qJ | 2, 1 => qK | 2, 2 => qTwo
  have hHerm : H.IsHermitian := IsHermitian.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> (apply QuaternionAlgebra.ext <;> simp [H, qI, qJ, qK, qTwo])
  have hcol1 : H.col 1 = MulOpposite.op qI • H.col 0 := funext fun r ↦ by
    fin_cases r <;> (apply QuaternionAlgebra.ext <;> simp [H, qI, qJ, qK])
  let s : Finset (Fin 3) := {0, 2}
  have hs_card : s.card = 2 := by decide
  have hs_le : H.rightColSpace ≤ Submodule.span ℍ[ℚ]ᵐᵒᵖ (Set.range fun j : s ↦ H.col j.val) := by
    rw [rightColSpace_eq_span_cols, Submodule.span_le]
    rintro _ ⟨c, rfl⟩; fin_cases c
    · exact Submodule.subset_span ⟨⟨0, by simp [s]⟩, rfl⟩
    · change H.col 1 ∈ _; rw [hcol1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by simp [s]⟩, rfl⟩)
    · exact Submodule.subset_span ⟨⟨2, by simp [s]⟩, rfl⟩
  have hrank_le : H.divRingRank ≤ 2 := by
    let g : s → (Fin 3 → ℍ[ℚ]) := fun j ↦ H.col j.val
    have : Module.Finite ℍ[ℚ]ᵐᵒᵖ ↥(Submodule.span ℍ[ℚ]ᵐᵒᵖ (Set.range g)) :=
      Module.Finite.span_of_finite ℍ[ℚ]ᵐᵒᵖ (Set.finite_range g)
    have hle_card : Module.finrank ℍ[ℚ]ᵐᵒᵖ (Submodule.span ℍ[ℚ]ᵐᵒᵖ (Set.range g)) ≤
        Fintype.card s := finrank_range_le_card (R := ℍ[ℚ]ᵐᵒᵖ) g
    calc
      H.divRingRank ≤ Module.finrank ℍ[ℚ]ᵐᵒᵖ (Submodule.span ℍ[ℚ]ᵐᵒᵖ (Set.range g)) :=
        Submodule.finrank_mono hs_le
      _ ≤ Fintype.card s := hle_card
      _ = 2 := by simpa [Fintype.card_coe] using hs_card
  let B₀₂ := H.submatrix ((↑) : ({0, 2} : Finset (Fin 3)) → Fin 3)
    ((↑) : ({0, 2} : Finset (Fin 3)) → Fin 3)
  let B₀₂Inv : Matrix ({0, 2} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) ℍ[ℚ] :=
    of fun r c ↦ match r.val, c.val with
      | 0, 0 => qTwo | 0, 2 => -qJ | 2, 0 => qJ | 2, 2 => 1 | _, _ => 0
  have hsum₀₂ : ∀ f : ({0, 2} : Finset (Fin 3)) → ℍ[ℚ],
      ∑ k : ({0, 2} : Finset (Fin 3)), f k =
        f ⟨0, by simp⟩ + f ⟨2, by simp⟩ := by
    intro f
    have h0 : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by simp
    have h2 : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by simp
    have h02 : (⟨0, h0⟩ : ({0, 2} : Finset (Fin 3))) ≠ ⟨2, h2⟩ := by simp
    have huniv : (Finset.univ : Finset ({0, 2} : Finset (Fin 3))) =
        {⟨0, h0⟩, ⟨2, h2⟩} := by
      ext ⟨k, hk⟩
      fin_cases k <;> simp at hk ⊢
    rw [huniv, Finset.sum_pair h02]
  have hB₀₂₁ : B₀₂ * B₀₂Inv = 1 := Matrix.ext fun ⟨r, hr⟩ ⟨c, hc⟩ ↦ by
    rw [Matrix.mul_apply, hsum₀₂]
    have hr' : r = 0 ∨ r = 2 := by simpa using hr
    have hc' : c = 0 ∨ c = 2 := by simpa using hc
    rcases hr' with rfl | rfl <;> rcases hc' with rfl | rfl
    · apply QuaternionAlgebra.ext <;> simp [B₀₂, B₀₂Inv, H, qJ, qTwo]
      norm_num
    · apply QuaternionAlgebra.ext <;> simp [B₀₂, B₀₂Inv, H, qJ, qTwo]
    · apply QuaternionAlgebra.ext <;> simp [B₀₂, B₀₂Inv, H, qJ, qTwo]
    · apply QuaternionAlgebra.ext <;> simp [B₀₂, B₀₂Inv, H, qJ, qTwo]
      norm_num
  have hB₀₂₂ : B₀₂Inv * B₀₂ = 1 := Matrix.ext fun ⟨r, hr⟩ ⟨c, hc⟩ ↦ by
    rw [Matrix.mul_apply, hsum₀₂]
    have hr' : r = 0 ∨ r = 2 := by simpa using hr
    have hc' : c = 0 ∨ c = 2 := by simpa using hc
    rcases hr' with rfl | rfl <;> rcases hc' with rfl | rfl
    · apply QuaternionAlgebra.ext <;> simp [B₀₂, B₀₂Inv, H, qJ, qTwo]
      norm_num
    · apply QuaternionAlgebra.ext <;> simp [B₀₂, B₀₂Inv, H, qJ, qTwo]
    · apply QuaternionAlgebra.ext <;> simp [B₀₂, B₀₂Inv, H, qJ, qTwo]
    · apply QuaternionAlgebra.ext <;> simp [B₀₂, B₀₂Inv, H, qJ, qTwo]
      norm_num
  have hB₀₂_unit : IsUnit B₀₂ := ⟨⟨B₀₂, B₀₂Inv, hB₀₂₁, hB₀₂₂⟩, rfl⟩
  have hB₀₂_rank : B₀₂.divRingRank = 2 := by
    rw [(isUnit_iff_divRingRank_eq B₀₂).mp hB₀₂_unit, Fintype.card_coe]
    decide
  have hrank_ge : 2 ≤ H.divRingRank := by
    rw [← hB₀₂_rank]; exact divRingRank_submatrix_le H _ _
  let B₀₁ := H.submatrix ((↑) : ({0, 1} : Finset (Fin 3)) → Fin 3)
    ((↑) : ({0, 1} : Finset (Fin 3)) → Fin 3)
  have hsum₀₁ : ∀ f : ({0, 1} : Finset (Fin 3)) → ℍ[ℚ],
      ∑ k : ({0, 1} : Finset (Fin 3)), f k =
        f ⟨0, by simp⟩ + f ⟨1, by simp⟩ := by
    intro f
    have h0 : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by simp
    have h1 : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by simp
    have h01 : (⟨0, h0⟩ : ({0, 1} : Finset (Fin 3))) ≠ ⟨1, h1⟩ := by simp
    have huniv : (Finset.univ : Finset ({0, 1} : Finset (Fin 3))) =
        {⟨0, h0⟩, ⟨1, h1⟩} := by
      ext ⟨k, hk⟩
      fin_cases k <;> simp at hk ⊢
    rw [huniv, Finset.sum_pair h01]
  have hB₀₁_not_unit : ¬ IsUnit B₀₁ := by
    intro hU
    have hinj := (isUnit_iff_injective_rightMulVecLin B₀₁).mp hU
    let x : ({0, 1} : Finset (Fin 3)) → ℍ[ℚ] := fun i ↦ if i.val = 0 then qI else -1
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have := congrArg QuaternionAlgebra.imI (congrFun h0 ⟨0, by simp⟩)
      simp [x, qI] at this
    have hBx : B₀₁ *ᵥ x = 0 := funext fun ⟨r, hr⟩ ↦ by
      rw [mulVec, dotProduct, hsum₀₁]
      have hr' : r = 0 ∨ r = 1 := by simpa using hr
      rcases hr' with rfl | rfl <;>
        · apply QuaternionAlgebra.ext <;>
            simp [B₀₁, H, x, qI]
    exact hx_ne (hinj (by simpa [rightMulVecLin_apply] using hBx))
  exact ⟨H, hHerm, by omega, hB₀₁_not_unit, hB₀₂_unit⟩

end QuaternionWitnesses

end Matrix
