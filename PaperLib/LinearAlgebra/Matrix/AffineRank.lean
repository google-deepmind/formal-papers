module

public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.LinearCombination

/-!
# Row-Basis Coordinate Projections and Affine Column Rank

This module develops row-basis coordinate projection isomorphisms for matrices over a field,
all-ones row bordering and matrix affine column rank, homogenization-based affine rank of finite
vector sets, equivalence with `AffineIndependent`, and functional/determinant/block-row pivot
lemmas.

## Main declarations

* `Matrix.exists_rowBasisFinset`, `Matrix.rowBasisFinset`, `Matrix.card_rowBasisFinset`,
  `Matrix.linearIndependent_rowBasisFinset`, `Matrix.span_rowBasisFinset`,
  `Matrix.colSpaceProjLinearMap`, `Matrix.colSpaceProjLinearMap_injective`,
  `Matrix.colSpaceProjEquiv`, `Matrix.eq_of_col_restrict_eq`, `Matrix.rowProjVec`,
  `Matrix.sum_rowProjVec_smul_row`, `Matrix.rowProjVec_unique`,
  `Matrix.apply_eq_dotProduct_rowProjVec`.
* `Matrix.prependRow`, `Matrix.prependCol`, `Matrix.borderOnesRow`,
  `Matrix.rank_le_rank_borderOnesRow`, `Matrix.rank_borderOnesRow_le_rank_succ`,
  `Matrix.rank_borderOnesRow_eq_rank_iff`, `Matrix.rank_borderOnesRow_eq_rank_of_mem_rowSpan`.
* `Matrix.affineColRank`, `Matrix.affineColRank_eq_rank_borderOnesRow`,
  `Matrix.rank_le_affineColRank`, `Matrix.affineColRank_le_rank_succ`,
  `Matrix.affineColRank_eq_rank_iff`, `Matrix.affineColRank_eq_rank_of_mem_rowSpan`,
  `Matrix.affineColRank_eq_affineRank_cols`.
* `Finset.affineRank`, `Finset.affineRank_empty`, `Finset.affineRank_singleton`,
  `Finset.affineRank_mono`, `Finset.finrank_span_le_affineRank`,
  `Finset.affineRank_le_finrank_span_succ`,
  `Finset.affineRank_eq_finrank_span_of_exists_functional_eq_one`, `Finset.affineRank_image_le`,
  `Finset.affineRank_image_of_injective`, `Finset.affineRank_image_add_const`,
  `linearIndependent_prod_one_iff_affineIndependent`,
  `Finset.affineRank_le_iff_forall_not_affineIndependent`.
* `Finset.affineRank_insert_of_linearMap_ne`, `Finset.affineRank_insert_insert_of_det_ne_zero`,
  `Finset.affineRank_add_two_le_of_det_ne_zero`, `Matrix.affineColRank_prependRow_const`,
  `Matrix.affineColRank_prependCol_prependRow_const`.
-/

public section

open Finset Function

/-! ### Row-basis coordinate projections -/

namespace Matrix

section RowBasis

variable {m n F : Type*} [Field F]

/-- Every matrix over a field with finite row and column index sets admits a finset `I` of row
indices of cardinality `M.rank` whose rows are linearly independent and span the row space of
`M`. -/
theorem exists_rowBasisFinset [Finite m] [Finite n] (M : Matrix m n F) :
    ∃ I : Finset m,
      I.card = M.rank ∧
      LinearIndependent F (fun i : I ↦ M i) ∧
      Submodule.span F (Set.range fun i : I ↦ M i) = Submodule.span F (Set.range M) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' F (fun i : m ↦ M i)
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let I : Finset m := Finset.univ.image a
  let e : κ ≃ I :=
    { toFun := fun k ↦ ⟨a k, Finset.mem_image_of_mem a (Finset.mem_univ k)⟩
      invFun := fun i ↦ (Finset.mem_image.mp i.property).choose
      left_inv := fun k ↦
        ha (Finset.mem_image.mp (Finset.mem_image_of_mem a (Finset.mem_univ k))).choose_spec.2
      right_inv := fun i ↦ Subtype.ext (Finset.mem_image.mp i.property).choose_spec.2 }
  have hli_I : LinearIndependent F (fun i : I ↦ M i) := (linearIndependent_equiv e).mp hli
  have hspan_I : Submodule.span F (Set.range fun i : I ↦ M i) =
      Submodule.span F (Set.range M) := by
    have hset : Set.range (fun i : I ↦ M i) = Set.range ((fun i : m ↦ M i) ∘ a) := by
      ext v
      exact ⟨fun ⟨i, hi⟩ ↦
        ⟨e.symm i, (congrArg (fun x : I ↦ M x.val) (e.apply_symm_apply i)).trans hi⟩,
        fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩⟩
    rw [hset]
    exact hspan
  have hcard : I.card = M.rank := by
    have hfin : Module.finrank F (Submodule.span F (Set.range fun i : I ↦ M i)) = Fintype.card I :=
      (linearIndependent_iff_card_eq_finrank_span.mp hli_I).symm
    have hrow : Set.range M.row = Set.range M := rfl
    rw [← M.finrank_span_range_row, hrow, ← hspan_I]
    simpa [Fintype.card_coe] using hfin.symm
  exact ⟨I, hcard, hli_I, hspan_I⟩

/-- A chosen row-basis index finset of `M` of size `M.rank`. -/
noncomputable def rowBasisFinset [Finite m] [Finite n] (M : Matrix m n F) : Finset m :=
  (exists_rowBasisFinset M).choose

/-- The row-basis finset `M.rowBasisFinset` has cardinality `M.rank`. -/
theorem card_rowBasisFinset [Finite m] [Finite n] (M : Matrix m n F) :
    M.rowBasisFinset.card = M.rank := (exists_rowBasisFinset M).choose_spec.1

/-- The rows indexed by `M.rowBasisFinset` are linearly independent over `F`. -/
theorem linearIndependent_rowBasisFinset [Finite m] [Finite n] (M : Matrix m n F) :
    LinearIndependent F (fun i : M.rowBasisFinset ↦ M i) :=
  (exists_rowBasisFinset M).choose_spec.2.1

/-- The rows indexed by `M.rowBasisFinset` span the entire row space of `M`. -/
theorem span_rowBasisFinset [Finite m] [Finite n] (M : Matrix m n F) :
    Submodule.span F (Set.range fun i : M.rowBasisFinset ↦ M i) =
      Submodule.span F (Set.range M) :=
  (exists_rowBasisFinset M).choose_spec.2.2

/-- Coordinate restriction of the column space `Submodule.span F (Set.range Mᵀ)` to a finset `I` of
row indices. -/
def colSpaceProjLinearMap (M : Matrix m n F) (I : Finset m) :
    Submodule.span F (Set.range Mᵀ) →ₗ[F] (I → F) :=
  (LinearMap.funLeft F F ((↑) : I → m)).comp (Submodule.span F (Set.range Mᵀ)).subtype

/-- Definitional expansion of `Matrix.colSpaceProjLinearMap`. -/
theorem colSpaceProjLinearMap_def (M : Matrix m n F) (I : Finset m) :
    M.colSpaceProjLinearMap I =
      (LinearMap.funLeft F F ((↑) : I → m)).comp (Submodule.span F (Set.range Mᵀ)).subtype := by
  rfl

/-- Evaluation of `Matrix.colSpaceProjLinearMap` on a column-space vector and row index `i : I`. -/
@[simp, grind =]
theorem colSpaceProjLinearMap_apply (M : Matrix m n F) (I : Finset m)
    (v : Submodule.span F (Set.range Mᵀ)) (i : I) :
    M.colSpaceProjLinearMap I v i = (v : m → F) i := by rfl

/-- Coordinate restriction to any row-spanning finset `I` is injective on the column space of
`M`. -/
theorem colSpaceProjLinearMap_injective (M : Matrix m n F) {I : Finset m}
    (hI_span : Submodule.span F (Set.range fun i : I ↦ M i) = Submodule.span F (Set.range M)) :
    Function.Injective (M.colSpaceProjLinearMap I) := by
  rw [injective_iff_map_eq_zero]
  intro ⟨v, hv⟩ hzero
  ext r
  have hr_mem : M r ∈ Submodule.span F (Set.range fun i : I ↦ M i) :=
    hI_span.symm ▸ Submodule.subset_span ⟨r, rfl⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hr_mem
  obtain ⟨c, hc⟩ := hr_mem
  have hval : ∀ w ∈ Submodule.span F (Set.range Mᵀ), w r = ∑ i : I, c i * w i := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply] using
        (congrFun hc j).symm
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy, mul_add, Finset.sum_add_distrib]
    | smul a x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hvi : ∀ i : I, v i = 0 := fun i ↦ congrFun hzero i
  simpa [hvi] using hval v hv

/-- Linear equivalence identifying the column space `Submodule.span F (Set.range Mᵀ)` with its
coordinate projection in `I → F` for any row-spanning finset `I`. -/
noncomputable def colSpaceProjEquiv (M : Matrix m n F) {I : Finset m}
    (hI_span : Submodule.span F (Set.range fun i : I ↦ M i) = Submodule.span F (Set.range M)) :
    Submodule.span F (Set.range Mᵀ) ≃ₗ[F] LinearMap.range (M.colSpaceProjLinearMap I) :=
  LinearEquiv.ofInjective (M.colSpaceProjLinearMap I) (M.colSpaceProjLinearMap_injective hI_span)

/-- Coercing `M.colSpaceProjEquiv hI_span v` to `I → F` evaluates `v` on `I`. -/
@[simp, grind =]
theorem coe_colSpaceProjEquiv_apply (M : Matrix m n F) {I : Finset m}
    (hI_span : Submodule.span F (Set.range fun i : I ↦ M i) = Submodule.span F (Set.range M))
    (v : Submodule.span F (Set.range Mᵀ)) (i : I) :
    ((M.colSpaceProjEquiv hI_span v : I → F) i) = (v : m → F) i := by rfl

/-- Two columns of `M` that agree on a row-spanning finset `I` are identical everywhere. -/
theorem eq_of_col_restrict_eq (M : Matrix m n F) {I : Finset m}
    (hI_span : Submodule.span F (Set.range fun i : I ↦ M i) = Submodule.span F (Set.range M))
    {j₁ j₂ : n} (h : ∀ i : I, M i j₁ = M i j₂) : Mᵀ j₁ = Mᵀ j₂ := by
  let v₁ : Submodule.span F (Set.range Mᵀ) := ⟨Mᵀ j₁, Submodule.subset_span ⟨j₁, rfl⟩⟩
  let v₂ : Submodule.span F (Set.range Mᵀ) := ⟨Mᵀ j₂, Submodule.subset_span ⟨j₂, rfl⟩⟩
  have heq : M.colSpaceProjLinearMap I v₁ = M.colSpaceProjLinearMap I v₂ := by ext i; exact h i
  exact congrArg Subtype.val (M.colSpaceProjLinearMap_injective hI_span heq)

/-- Given a linearly independent, row-spanning finset `I`, `M.rowProjVec hI_li hI_span r` is the
unique coordinate vector in `I → F` expressing row `M r` in terms of `{M i : i ∈ I}`. -/
noncomputable def rowProjVec (M : Matrix m n F) {I : Finset m}
    (hI_li : LinearIndependent F (fun i : I ↦ M i))
    (hI_span : Submodule.span F (Set.range fun i : I ↦ M i) = Submodule.span F (Set.range M))
    (r : m) : I → F :=
  fun i ↦ (Module.Basis.span hI_li).repr ⟨M r, hI_span.symm ▸ Submodule.subset_span ⟨r, rfl⟩⟩ i

/-- Definitional expansion of `Matrix.rowProjVec`. -/
theorem rowProjVec_def (M : Matrix m n F) {I : Finset m}
    (hI_li : LinearIndependent F (fun i : I ↦ M i))
    (hI_span : Submodule.span F (Set.range fun i : I ↦ M i) = Submodule.span F (Set.range M))
    (r : m) :
    M.rowProjVec hI_li hI_span r =
      fun i ↦ (Module.Basis.span hI_li).repr
        ⟨M r, hI_span.symm ▸ Submodule.subset_span ⟨r, rfl⟩⟩ i := by rfl

/-- Row `M r` equals the linear combination of basis rows `{M i : i ∈ I}` weighted by
`M.rowProjVec hI_li hI_span r`. -/
theorem sum_rowProjVec_smul_row (M : Matrix m n F) {I : Finset m}
    (hI_li : LinearIndependent F (fun i : I ↦ M i))
    (hI_span : Submodule.span F (Set.range fun i : I ↦ M i) = Submodule.span F (Set.range M))
    (r : m) :
    ∑ i : I, M.rowProjVec hI_li hI_span r i • M i = M r := by
  let x : Submodule.span F (Set.range fun i : I ↦ M i) :=
    ⟨M r, hI_span.symm ▸ Submodule.subset_span ⟨r, rfl⟩⟩
  simpa [rowProjVec_def, x, Module.Basis.span_apply] using
    congrArg Subtype.val ((Module.Basis.span hI_li).sum_repr x)

/-- Uniqueness of the row-basis coordinate vector `M.rowProjVec`. -/
theorem rowProjVec_unique (M : Matrix m n F) {I : Finset m}
    (hI_li : LinearIndependent F (fun i : I ↦ M i))
    (hI_span : Submodule.span F (Set.range fun i : I ↦ M i) = Submodule.span F (Set.range M))
    (r : m) {c : I → F} (hc : ∑ i : I, c i • M i = M r) :
    c = M.rowProjVec hI_li hI_span r := by
  have hdiff : ∑ i : I, (c i - M.rowProjVec hI_li hI_span r i) • M i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hc, M.sum_rowProjVec_smul_row hI_li hI_span r,
      sub_self]
  ext i
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hI_li) _ hdiff i)

/-- Every vector `v` in the column space of `M` satisfies `v r = rowProjVec r ⬝ᵥ (v ∘ (↑))` at
every row `r`. -/
theorem apply_eq_dotProduct_rowProjVec (M : Matrix m n F) {I : Finset m}
    (hI_li : LinearIndependent F (fun i : I ↦ M i))
    (hI_span : Submodule.span F (Set.range fun i : I ↦ M i) = Submodule.span F (Set.range M))
    (r : m) {v : m → F} (hv : v ∈ Submodule.span F (Set.range Mᵀ)) :
    v r = dotProduct (M.rowProjVec hI_li hI_span r) (fun i : I ↦ v i) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    simpa [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.transpose_apply] using (congrFun (M.sum_rowProjVec_smul_row hI_li hI_span r) j).symm
  | zero => simp [dotProduct]
  | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, ← dotProduct_add]; rfl
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, hx, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

end RowBasis

/-! ### Row/column prepending and all-ones row bordering -/

section Bordering

variable {m n R : Type*}

/-- Prepend a single row `r : n → R` to `M : Matrix m n R` at index `none : Option m`. -/
def prependRow (M : Matrix m n R) (r : n → R) : Matrix (Option m) n R :=
  Matrix.of fun o j ↦ o.elim (r j) (fun i ↦ M i j)

theorem prependRow_def (M : Matrix m n R) (r : n → R) :
    M.prependRow r = Matrix.of fun o j ↦ o.elim (r j) (fun i ↦ M i j) := by rfl

@[simp, grind =] theorem prependRow_none (M : Matrix m n R) (r : n → R) (j : n) :
    M.prependRow r none j = r j := by rfl

@[simp, grind =] theorem prependRow_some (M : Matrix m n R) (r : n → R) (i : m) (j : n) :
    M.prependRow r (some i) j = M i j := by rfl

/-- Prepend a single column `v : m → R` to `M : Matrix m n R` at index `none : Option n`. -/
def prependCol (M : Matrix m n R) (v : m → R) : Matrix m (Option n) R :=
  Matrix.of fun i o ↦ o.elim (v i) (fun j ↦ M i j)

theorem prependCol_def (M : Matrix m n R) (v : m → R) :
    M.prependCol v = Matrix.of fun i o ↦ o.elim (v i) (fun j ↦ M i j) := by rfl

@[simp, grind =] theorem prependCol_none (M : Matrix m n R) (v : m → R) (i : m) :
    M.prependCol v i none = v i := by rfl

@[simp, grind =] theorem prependCol_some (M : Matrix m n R) (v : m → R) (i : m) (j : n) :
    M.prependCol v i (some j) = M i j := by rfl

/-- Border `M : Matrix m n R` on top by an all-ones row indexed by `none : Option m`. -/
def borderOnesRow [One R] (M : Matrix m n R) : Matrix (Option m) n R :=
  M.prependRow (fun _ ↦ 1)

theorem borderOnesRow_def [One R] (M : Matrix m n R) :
    M.borderOnesRow = Matrix.of fun o j ↦ o.elim (1 : R) (fun i ↦ M i j) := by rfl

@[simp, grind =] theorem borderOnesRow_none [One R] (M : Matrix m n R) (j : n) :
    M.borderOnesRow none j = 1 := by rfl

@[simp, grind =] theorem borderOnesRow_some [One R] (M : Matrix m n R) (i : m) (j : n) :
    M.borderOnesRow (some i) j = M i j := by rfl

private lemma span_range_prependRow {F : Type*} [Field F] (M : Matrix m n F) (r : n → F) :
    Submodule.span F (Set.range (M.prependRow r).row) =
      Submodule.span F (Set.range M.row) ⊔ Submodule.span F {r} := by
  rw [← Submodule.span_union]
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨o, rfl⟩
    cases o with
    | none => exact Or.inr rfl
    | some i => exact Or.inl ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨some i, rfl⟩
    · exact ⟨none, rfl⟩

section FieldBordering

variable {F : Type*} [Field F] [Finite m] [Finite n]

/-- Adding an all-ones row cannot decrease the rank of a matrix over a field. -/
theorem rank_le_rank_borderOnesRow (M : Matrix m n F) :
    M.rank ≤ M.borderOnesRow.rank := by
  rw [← M.finrank_span_range_row, ← M.borderOnesRow.finrank_span_range_row,
    borderOnesRow, span_range_prependRow]
  exact Submodule.finrank_mono le_sup_left

/-- Adding an all-ones row increases the rank of a matrix over a field by at most `1`. -/
theorem rank_borderOnesRow_le_rank_succ (M : Matrix m n F) :
    M.borderOnesRow.rank ≤ M.rank + 1 := by
  rw [← M.finrank_span_range_row, ← M.borderOnesRow.finrank_span_range_row,
    borderOnesRow, span_range_prependRow]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span F (Set.range M.row))
    (Submodule.span F ({fun _ : n ↦ (1 : F)} : Set (n → F)))
  have h1 : Module.finrank F (Submodule.span F ({fun _ : n ↦ (1 : F)} : Set (n → F))) ≤ 1 := by
    by_cases h0 : (fun _ : n ↦ (1 : F)) = 0
    · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
    · rw [finrank_span_singleton h0]
  omega

/-- Adding an all-ones row preserves matrix rank if and only if the all-ones vector lies in the row
space of `M`. -/
theorem rank_borderOnesRow_eq_rank_iff (M : Matrix m n F) :
    M.borderOnesRow.rank = M.rank ↔
      (fun _ : n ↦ (1 : F)) ∈ Submodule.span F (Set.range M) := by
  rw [← M.finrank_span_range_row, ← M.borderOnesRow.finrank_span_range_row,
    borderOnesRow, span_range_prependRow]
  have hle : Submodule.span F (Set.range M.row) ≤
      Submodule.span F (Set.range M.row) ⊔ Submodule.span F {fun _ : n ↦ (1 : F)} := le_sup_left
  constructor
  · intro hfin
    have heq := Submodule.eq_of_le_of_finrank_eq hle hfin.symm
    have hmem : (fun _ : n ↦ (1 : F)) ∈
        Submodule.span F (Set.range M.row) ⊔ Submodule.span F {fun _ : n ↦ (1 : F)} :=
      Submodule.mem_sup_right (Submodule.subset_span rfl)
    rwa [← heq] at hmem
  · intro hmem
    have hsup : Submodule.span F ({fun _ : n ↦ (1 : F)} : Set (n → F)) ≤
        Submodule.span F (Set.range M.row) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    rw [sup_eq_left.mpr hsup]

/-- If the all-ones vector lies in the row space of `M`, then `M.borderOnesRow.rank = M.rank`. -/
theorem rank_borderOnesRow_eq_rank_of_mem_rowSpan (M : Matrix m n F)
    (h : (fun _ : n ↦ (1 : F)) ∈ Submodule.span F (Set.range M)) :
    M.borderOnesRow.rank = M.rank := M.rank_borderOnesRow_eq_rank_iff.mpr h

end FieldBordering

/-! ### Affine column rank of matrices -/

/-- The affine column rank of a matrix `M : Matrix m n F`, defined as the rank of the bordered
matrix `M.borderOnesRow` obtained by adjoining an all-ones row. -/
noncomputable def affineColRank {F : Type*} [Field F] (M : Matrix m n F) : ℕ :=
  M.borderOnesRow.rank

theorem affineColRank_def {F : Type*} [Field F] (M : Matrix m n F) :
    M.affineColRank = M.borderOnesRow.rank := by rfl

/-- The affine column rank equals the rank of `M.borderOnesRow`. -/
theorem affineColRank_eq_rank_borderOnesRow {F : Type*} [Field F] (M : Matrix m n F) :
    M.affineColRank = M.borderOnesRow.rank := by rfl

/-- The linear rank of `M` is at most its affine column rank. -/
theorem rank_le_affineColRank {F : Type*} [Field F] [Finite m] [Finite n] (M : Matrix m n F) :
    M.rank ≤ M.affineColRank := M.rank_le_rank_borderOnesRow

/-- The affine column rank of `M` exceeds its linear rank by at most `1`. -/
theorem affineColRank_le_rank_succ {F : Type*} [Field F] [Finite m] [Finite n] (M : Matrix m n F) :
    M.affineColRank ≤ M.rank + 1 := M.rank_borderOnesRow_le_rank_succ

/-- `M.affineColRank = M.rank` if and only if the all-ones vector lies in the row space of `M`. -/
theorem affineColRank_eq_rank_iff {F : Type*} [Field F] [Finite m] [Finite n] (M : Matrix m n F) :
    M.affineColRank = M.rank ↔ (fun _ : n ↦ (1 : F)) ∈ Submodule.span F (Set.range M) :=
  M.rank_borderOnesRow_eq_rank_iff

/-- If the all-ones vector lies in the row space of `M`, then `M.affineColRank = M.rank`. -/
theorem affineColRank_eq_rank_of_mem_rowSpan {F : Type*} [Field F] [Finite m] [Finite n]
    (M : Matrix m n F) (h : (fun _ : n ↦ (1 : F)) ∈ Submodule.span F (Set.range M)) :
    M.affineColRank = M.rank := M.rank_borderOnesRow_eq_rank_of_mem_rowSpan h

end Bordering

end Matrix

/-! ### Homogenization affine rank of finite vector sets -/

section AffineIndependenceBridge

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A family `p : ι → V` is affinely independent over `F` if and only if its homogenization
`i ↦ (p i, 1)` in `V × F` is linearly independent over `F`. -/
theorem linearIndependent_prod_one_iff_affineIndependent (p : ι → V) :
    LinearIndependent F (fun i ↦ (p i, (1 : F))) ↔ AffineIndependent F p := by
  rw [linearIndependent_iff', affineIndependent_iff]
  refine forall₂_congr fun s w ↦ ?_
  have hsum : (∑ i ∈ s, w i • (p i, (1 : F))) = (∑ i ∈ s, w i • p i, ∑ i ∈ s, w i) := by
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [hsum, Prod.mk_eq_zero]
  exact ⟨fun h h0 h1 ↦ h ⟨h1, h0⟩, fun h ⟨h1, h0⟩ ↦ h h0 h1⟩

end AffineIndependenceBridge

namespace Finset

/-- The affine rank of a finite set of vectors `C : Finset V` over `F`, defined as the vector-space
dimension of the span of its homogenization `{(v, 1) : v ∈ C}` inside `V × F`. -/
noncomputable def affineRank (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (C : Finset V) : ℕ :=
  Module.finrank F (Submodule.span F ((fun v : V ↦ (v, (1 : F))) '' (C : Set V)))

theorem affineRank_def (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (C : Finset V) :
    C.affineRank F =
      Module.finrank F (Submodule.span F ((fun v : V ↦ (v, (1 : F))) '' (C : Set V))) := by rfl

@[simp] theorem affineRank_empty (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V] :
    (∅ : Finset V).affineRank F = 0 := by
  rw [affineRank_def, Finset.coe_empty, Set.image_empty, Submodule.span_empty, finrank_bot]

@[simp] theorem affineRank_singleton (F : Type*) [Field F] {V : Type*} [AddCommGroup V]
    [Module F V] (v : V) : ({v} : Finset V).affineRank F = 1 := by
  rw [affineRank_def, Finset.coe_singleton, Set.image_singleton]
  exact finrank_span_singleton fun h ↦ one_ne_zero (congrArg Prod.snd h)

section AffineRank

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma finiteDimensional_span_hom (C : Finset V) :
    FiniteDimensional F (Submodule.span F ((fun v : V ↦ (v, (1 : F))) '' (C : Set V))) :=
  FiniteDimensional.span_of_finite F (C.finite_toSet.image _)

/-- Affine rank is monotone with respect to finset inclusion. -/
theorem affineRank_mono {A B : Finset V} (h : A ⊆ B) :
    A.affineRank F ≤ B.affineRank F := by
  have := finiteDimensional_span_hom (F := F) B
  rw [affineRank_def, affineRank_def]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h)))

/-- The linear span dimension of `C` is at most its affine rank. -/
theorem finrank_span_le_affineRank (C : Finset V) :
    Module.finrank F (Submodule.span F (C : Set V)) ≤ C.affineRank F := by
  have := finiteDimensional_span_hom (F := F) C
  rw [affineRank_def]
  have hmap : (Submodule.span F ((fun v : V ↦ (v, (1 : F))) '' (C : Set V))).map
      (LinearMap.fst F V F) = Submodule.span F (C : Set V) := by
    rw [Submodule.map_span, ← Set.image_comp]; simp
  rw [← hmap]
  exact Submodule.finrank_map_le _ _

/-- The affine rank of `C` exceeds the dimension of its linear span by at most `1`. -/
theorem affineRank_le_finrank_span_succ (C : Finset V) :
    C.affineRank F ≤ Module.finrank F (Submodule.span F (C : Set V)) + 1 := by
  have : FiniteDimensional F (Submodule.span F (C : Set V)) :=
    FiniteDimensional.span_of_finite F C.finite_toSet
  rw [affineRank_def]
  let P : Submodule F (V × F) := (Submodule.span F (C : Set V)).prod (⊤ : Submodule F F)
  let e : P ≃ₗ[F] Submodule.span F (C : Set V) × F :=
    { toFun := fun x ↦ (⟨x.val.1, x.property.1⟩, x.val.2)
      invFun := fun y ↦ ⟨(y.1.val, y.2), y.1.property, trivial⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : FiniteDimensional F P := e.symm.finiteDimensional
  have hle : Submodule.span F ((fun v : V ↦ (v, (1 : F))) '' (C : Set V)) ≤ P :=
    Submodule.span_le.mpr fun _ ⟨_, hv, hx⟩ ↦ hx ▸ ⟨Submodule.subset_span hv, trivial⟩
  have hfin := Submodule.finrank_mono hle
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self] at hfin
  exact hfin

/-- If some linear functional takes the constant value `1` on `C`, then the affine rank of `C`
equals the dimension of its linear span. -/
theorem affineRank_eq_finrank_span_of_exists_functional_eq_one (C : Finset V)
    (h : ∃ f : V →ₗ[F] F, ∀ v ∈ C, f v = 1) :
    C.affineRank F = Module.finrank F (Submodule.span F (C : Set V)) := by
  obtain ⟨f, hf⟩ := h
  rw [affineRank_def]
  let g : V →ₗ[F] V × F := LinearMap.id.prod f
  have hmap : (Submodule.span F (C : Set V)).map g =
      Submodule.span F ((fun v : V ↦ (v, (1 : F))) '' (C : Set V)) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Finset.mem_coe, g]
    refine exists_congr fun v ↦ ⟨fun ⟨hv, hx⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hx⟩ ↦ ⟨hv, ?_⟩⟩
    · simpa [hf v hv] using hx
    · simpa [hf v hv] using hx
  have hg_inj : Function.Injective g := fun _ _ hxy ↦ congrArg Prod.fst hxy
  rw [← hmap]
  exact (Submodule.equivMapOfInjective g hg_inj _).finrank_eq.symm

private lemma map_span_hom_image [AddCommGroup W] [Module F W] [DecidableEq W]
    (f : V →ₗ[F] W) (C : Finset V) :
    (Submodule.span F ((fun v : V ↦ (v, (1 : F))) '' (C : Set V))).map
        (f.prodMap (LinearMap.id : F →ₗ[F] F)) =
      Submodule.span F ((fun w : W ↦ (w, (1 : F))) '' ((C.image f : Finset W) : Set W)) := by
  rw [Submodule.map_span]; congr 1; ext x; simp

/-- Applying a linear map cannot increase affine rank. -/
theorem affineRank_image_le [AddCommGroup W] [Module F W] [DecidableEq W]
    (f : V →ₗ[F] W) (C : Finset V) : (C.image f).affineRank F ≤ C.affineRank F := by
  have := finiteDimensional_span_hom (F := F) C
  rw [affineRank_def, affineRank_def, ← map_span_hom_image]
  exact Submodule.finrank_map_le _ _

/-- Applying an injective linear map preserves affine rank. -/
theorem affineRank_image_of_injective [AddCommGroup W] [Module F W] [DecidableEq W]
    {f : V →ₗ[F] W} (hf : Function.Injective f) (C : Finset V) :
    (C.image f).affineRank F = C.affineRank F := by
  rw [affineRank_def, affineRank_def, ← map_span_hom_image]
  have hg_inj : Function.Injective (f.prodMap (LinearMap.id : F →ₗ[F] F)) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
      simp only [LinearMap.prodMap_apply, LinearMap.id_apply, Prod.mk.injEq] at h
      exact Prod.ext (hf h.1) h.2
  exact (Submodule.equivMapOfInjective _ hg_inj _).finrank_eq.symm

/-- Translating every vector in `C` by a constant vector `a` preserves affine rank. -/
theorem affineRank_image_add_const [DecidableEq V] (C : Finset V) (a : V) :
    (C.image (· + a)).affineRank F = C.affineRank F := by
  rw [affineRank_def, affineRank_def]
  let e : (V × F) ≃ₗ[F] (V × F) :=
    { toFun := fun p ↦ (p.1 + p.2 • a, p.2)
      invFun := fun p ↦ (p.1 - p.2 • a, p.2)
      map_add' := fun _ _ ↦ by
        ext
        · simp [add_smul]; abel
        · rfl
      map_smul' := fun _ _ ↦ by
        ext
        · simp [smul_add, mul_smul]
        · rfl
      left_inv := fun _ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext <;> simp }
  have hmap : (Submodule.span F ((fun v : V ↦ (v, (1 : F))) '' (C : Set V))).map
      (e : V × F →ₗ[F] V × F) =
      Submodule.span F ((fun v : V ↦ (v, (1 : F))) '' ((C.image (· + a) : Finset V) : Set V)) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, e]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v + a, ⟨v, hv, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨(v, 1), ⟨v, hv, rfl⟩, by simp⟩
  rw [← hmap]
  exact LinearEquiv.finrank_map_eq e _

/-- **Affine-independence characterization of affine rank**: `C.affineRank F ≤ r` if and only if
no `(r + 1)`-element subset of `C` is affinely independent over `F`. -/
theorem affineRank_le_iff_forall_not_affineIndependent (C : Finset V) (r : ℕ) :
    C.affineRank F ≤ r ↔
      ∀ s : Finset V, s ⊆ C → s.card = r + 1 → ¬ AffineIndependent F ((↑) : s → V) := by
  classical
  have := finiteDimensional_span_hom (F := F) C
  let S := Submodule.span F ((fun v : V ↦ (v, (1 : F))) '' (C : Set V))
  constructor
  · intro hle s hs hcard haff
    have hli : LinearIndependent F (fun x : s ↦ ((x : V), (1 : F))) :=
      (linearIndependent_prod_one_iff_affineIndependent _).mpr haff
    have hspan_le : Submodule.span F (Set.range fun x : s ↦ ((x : V), (1 : F))) ≤ S :=
      Submodule.span_le.mpr fun _ ⟨x, hx⟩ ↦ hx ▸ Submodule.subset_span ⟨x.val, hs x.property, rfl⟩
    have hfin : s.card ≤ C.affineRank F := by
      have hcard_eq : Fintype.card s =
          Module.finrank F (Submodule.span F (Set.range fun x : s ↦ ((x : V), (1 : F)))) :=
        linearIndependent_iff_card_eq_finrank_span.mp hli
      rw [← Fintype.card_coe, hcard_eq]
      exact Submodule.finrank_mono hspan_le
    omega
  · intro hno
    by_contra hlt
    push Not at hlt
    obtain ⟨κ, a, ha, hspan, hli⟩ :=
      exists_linearIndependent' F (fun x : C ↦ ((x : V), (1 : F)))
    have : Finite κ := Finite.of_injective a ha
    have : Fintype κ := Fintype.ofFinite κ
    have hrange_eq : Set.range (fun x : C ↦ ((x : V), (1 : F))) =
        (fun v : V ↦ (v, (1 : F))) '' (C : Set V) := by ext p; simp
    have hcard_κ : C.affineRank F = Fintype.card κ := by
      rw [affineRank_def, ← hrange_eq, ← hspan]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
    have hr1_le : r + 1 ≤ Fintype.card κ := by omega
    let emb : Fin (r + 1) ↪ κ :=
      (Fin.castLEEmb hr1_le).trans (Fintype.equivFin κ).symm.toEmbedding
    let f : Fin (r + 1) → V := fun i ↦ (a (emb i) : V)
    have hf_inj : Function.Injective f := fun _ _ hij ↦ emb.injective (ha (Subtype.ext hij))
    let s : Finset V := Finset.univ.image f
    have hs_sub : s ⊆ C := fun _ hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact (a (emb i)).property
    have hs_card : s.card = r + 1 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    have hli_f : LinearIndependent F (fun i : Fin (r + 1) ↦ (f i, (1 : F))) :=
      hli.comp emb emb.injective
    let es : Fin (r + 1) ≃ s :=
      { toFun := fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
        invFun := fun x ↦ (Finset.mem_image.mp x.property).choose
        left_inv := fun i ↦
          hf_inj (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ i))).choose_spec.2
        right_inv := fun x ↦ Subtype.ext (Finset.mem_image.mp x.property).choose_spec.2 }
    exact hno s hs_sub hs_card
      ((linearIndependent_prod_one_iff_affineIndependent _).mp
        ((linearIndependent_equiv es).mp hli_f))

/-! ### Affine-rank pivot lemmas -/

/-- **Single-functional affine-rank pivot**: if a linear functional `f : V →ₗ[F] F` is constant
equal to `d` on `A` and takes a value `μ ≠ d` on `w`, then inserting `w` increases the affine rank
by exactly `1`. -/
theorem affineRank_insert_of_linearMap_ne [DecidableEq V] (A : Finset V) (w : V)
    (f : V →ₗ[F] F) {d μ : F} (hne : d ≠ μ)
    (hA : ∀ v ∈ A, f v = d) (hw : f w = μ) :
    (insert w A).affineRank F = A.affineRank F + 1 := by
  have := finiteDimensional_span_hom (F := F) A
  let S := Submodule.span F ((fun v : V ↦ (v, (1 : F))) '' (A : Set V))
  let Φ : V × F →ₗ[F] F := f.comp (LinearMap.fst F V F) - d • (LinearMap.snd F V F)
  have hS_le : S ≤ LinearMap.ker Φ :=
    Submodule.span_le.mpr fun _ ⟨v, hv, hx⟩ ↦ hx ▸ by simp [Φ, hA v hv]
  have hw_notMem : (w, (1 : F)) ∉ S := fun hmem ↦
    (by simp [Φ, hw, sub_ne_zero, hne.symm] : Φ (w, (1 : F)) ≠ 0) (hS_le hmem)
  have hspan_insert :
      Submodule.span F ((fun v : V ↦ (v, (1 : F))) '' ((insert w A : Finset V) : Set V)) =
        S ⊔ Submodule.span F {(w, (1 : F))} := by
    rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
  have hinf : S ⊓ Submodule.span F {(w, (1 : F))} = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxS, hxW⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hxW
    obtain ⟨c, rfl⟩ := hxW
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact (hw_notMem (by
        simpa [inv_smul_smul₀ hc, inv_mul_cancel₀ hc] using S.smul_mem c⁻¹ hxS)).elim
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span F {(w, (1 : F))})
  rw [hinf, finrank_bot, add_zero,
    finrank_span_singleton fun h ↦ one_ne_zero (congrArg Prod.snd h)] at hgrass
  rw [affineRank_def, hspan_insert, hgrass, affineRank_def]

private lemma eq_zero_of_two_by_two_det_ne_zero {a₁ b₁ a₂ b₂ c₀ c₁ : F}
    (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (h1 : c₀ * a₁ + c₁ * b₁ = 0) (h2 : c₀ * a₂ + c₁ * b₂ = 0) : c₀ = 0 ∧ c₁ = 0 := by
  have hc0 : c₀ * (a₁ * b₂ - a₂ * b₁) = 0 := by linear_combination b₂ * h1 - b₁ * h2
  have hc1 : c₁ * (a₁ * b₂ - a₂ * b₁) = 0 := by linear_combination -a₂ * h1 + a₁ * h2
  exact ⟨(mul_eq_zero.mp hc0).resolve_right hdet, (mul_eq_zero.mp hc1).resolve_right hdet⟩

/-- **Two-functional determinant pivot (equality form)**: if linear functionals `f₁, f₂ : V →ₗ[F] F`
are constant on `A` with values `d₁, d₂` and the `2 × 2` shifted evaluation determinant on `u, w`
is nonzero, then inserting `u` and `w` increases the affine rank of `A` by exactly `2`. -/
theorem affineRank_insert_insert_of_det_ne_zero [DecidableEq V] (A : Finset V) (u w : V)
    (f₁ f₂ : V →ₗ[F] F) {d₁ d₂ : F}
    (hA : ∀ v ∈ A, f₁ v = d₁ ∧ f₂ v = d₂)
    (hdet : (f₁ u - d₁) * (f₂ w - d₂) - (f₂ u - d₂) * (f₁ w - d₁) ≠ 0) :
    (insert u (insert w A)).affineRank F = A.affineRank F + 2 := by
  have := finiteDimensional_span_hom (F := F) A
  let S := Submodule.span F ((fun v : V ↦ (v, (1 : F))) '' (A : Set V))
  let Φ₁ : V × F →ₗ[F] F := f₁.comp (LinearMap.fst F V F) - d₁ • (LinearMap.snd F V F)
  let Φ₂ : V × F →ₗ[F] F := f₂.comp (LinearMap.fst F V F) - d₂ • (LinearMap.snd F V F)
  have hS_le : ∀ x ∈ S, Φ₁ x = 0 ∧ Φ₂ x = 0 := fun x hx ↦ by
    have h1 : S ≤ LinearMap.ker Φ₁ :=
      Submodule.span_le.mpr fun _ ⟨v, hv, hy⟩ ↦ hy ▸ by simp [Φ₁, (hA v hv).1]
    have h2 : S ≤ LinearMap.ker Φ₂ :=
      Submodule.span_le.mpr fun _ ⟨v, hv, hy⟩ ↦ hy ▸ by simp [Φ₂, (hA v hv).2]
    exact ⟨h1 hx, h2 hx⟩
  have hΦ_zero : ∀ c : Fin 2 → F,
      Φ₁ (∑ i : Fin 2, c i • ![((u, (1 : F))), ((w, (1 : F)))] i) = 0 →
      Φ₂ (∑ i : Fin 2, c i • ![((u, (1 : F))), ((w, (1 : F)))] i) = 0 →
      ∀ i, c i = 0 := by
    intro c h1 h2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h1 h2
    have h1₀ : c 0 * f₁ u + c 1 * f₁ w - d₁ * (c 0 + c 1) = 0 := by
      simpa [Φ₁, smul_eq_mul] using h1
    have h2₀ : c 0 * f₂ u + c 1 * f₂ w - d₂ * (c 0 + c 1) = 0 := by
      simpa [Φ₂, smul_eq_mul] using h2
    have h1' : c 0 * (f₁ u - d₁) + c 1 * (f₁ w - d₁) = 0 := by linear_combination h1₀
    have h2' : c 0 * (f₂ u - d₂) + c 1 * (f₂ w - d₂) = 0 := by linear_combination h2₀
    obtain ⟨hc0, hc1⟩ := eq_zero_of_two_by_two_det_ne_zero hdet h1' h2'
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  have hli_pair : LinearIndependent F ![((u, (1 : F))), ((w, (1 : F)))] :=
    Fintype.linearIndependent_iff.mpr fun c hc ↦
      hΦ_zero c (by rw [hc, map_zero]) (by rw [hc, map_zero])
  let U := Submodule.span F (Set.range ![((u, (1 : F))), ((w, (1 : F)))])
  have : FiniteDimensional F U := FiniteDimensional.span_of_finite F (Set.finite_range _)
  have hfinU : Module.finrank F U = 2 := by
    simpa [U, Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hli_pair).symm
  have hinf : S ⊓ U = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxS, hxU⟩
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hxU
    obtain ⟨c, rfl⟩ := hxU
    obtain ⟨h1, h2⟩ := hS_le _ hxS
    simp [hΦ_zero c h1 h2]
  have hrangeU : Set.range ![((u, (1 : F))), ((w, (1 : F)))] = {(u, (1 : F)), (w, (1 : F))} := by
    ext x; simp [or_comm]
  have hspan_eq :
      Submodule.span F ((fun v : V ↦ (v, (1 : F))) ''
        ((insert u (insert w A) : Finset V) : Set V)) = S ⊔ U := by
    rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, Set.image_insert_eq,
      Submodule.span_insert, Submodule.span_insert]
    have hU : U = Submodule.span F {(u, (1 : F))} ⊔ Submodule.span F {(w, (1 : F))} := by
      rw [← Submodule.span_union, Set.singleton_union, ← hrangeU]
    rw [hU]; ac_rfl
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S U
  rw [hinf, finrank_bot, add_zero, hfinU] at hgrass
  rw [affineRank_def, hspan_eq, hgrass, affineRank_def]

/-- **Two-functional determinant pivot**: under the hypotheses of
`Finset.affineRank_insert_insert_of_det_ne_zero`, inserting `u` and `w` increases the affine rank
by at least `2`. -/
theorem affineRank_add_two_le_of_det_ne_zero [DecidableEq V] (A : Finset V) (u w : V)
    (f₁ f₂ : V →ₗ[F] F) {d₁ d₂ : F}
    (hA : ∀ v ∈ A, f₁ v = d₁ ∧ f₂ v = d₂)
    (hdet : (f₁ u - d₁) * (f₂ w - d₂) - (f₂ u - d₂) * (f₁ w - d₁) ≠ 0) :
    A.affineRank F + 2 ≤ (insert u (insert w A)).affineRank F :=
  (affineRank_insert_insert_of_det_ne_zero A u w f₁ f₂ hA hdet).ge

end AffineRank

end Finset

/-! ### Equivalence between matrix affine column rank and column-set affine rank -/

namespace Matrix

section AffineColRankEquiv

variable {m n F : Type*} [Field F]

/-- The affine column rank of `M : Matrix m n F` equals the affine rank of its set of column
vectors `Finset.univ.image fun j ↦ Mᵀ j`. -/
theorem affineColRank_eq_affineRank_cols [Fintype n] [DecidableEq (m → F)] (M : Matrix m n F) :
    M.affineColRank = (Finset.univ.image fun j ↦ Mᵀ j).affineRank F := by
  rw [affineColRank_def, ← finrank_span_range_col, Finset.affineRank_def]
  let e : (Option m → F) ≃ₗ[F] ((m → F) × F) :=
    { toFun := fun w ↦ (fun i ↦ w (some i), w none)
      invFun := fun p o ↦ o.elim p.2 p.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun w ↦ by ext o; cases o <;> rfl
      right_inv := fun _ ↦ rfl }
  have hmap : (Submodule.span F (Set.range M.borderOnesRow.col)).map
      (e : (Option m → F) →ₗ[F] (m → F) × F) =
      Submodule.span F ((fun v : m → F ↦ (v, (1 : F))) ''
        ((Finset.univ.image fun j ↦ Mᵀ j : Finset (m → F)) : Set (m → F))) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨Mᵀ j, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨M.borderOnesRow.col j, ⟨j, rfl⟩, rfl⟩
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq e _).symm

/-- Prepending (or deleting) any constant row `fun _ ↦ d` preserves `Matrix.affineColRank`,
including when `d = 0`. -/
theorem affineColRank_prependRow_const [Finite n] (M : Matrix m n F) (d : F) :
    (M.prependRow (fun _ ↦ d)).affineColRank = M.affineColRank := by
  classical
  have : Fintype n := Fintype.ofFinite n
  rw [affineColRank_eq_affineRank_cols, affineColRank_eq_affineRank_cols]
  let f : (m → F) →ₗ[F] (Option m → F) :=
    { toFun := fun v o ↦ o.elim 0 v
      map_add' := fun _ _ ↦ by ext o; cases o <;> simp
      map_smul' := fun _ _ ↦ by ext o; cases o <;> simp }
  have hf_inj : Function.Injective f := fun _ _ h ↦ by ext i; exact congrFun h (some i)
  let a : Option m → F := fun o ↦ o.elim d (fun _ ↦ 0)
  have hcols : (Finset.univ.image fun j ↦ (M.prependRow (fun _ ↦ d))ᵀ j) =
      ((Finset.univ.image fun j ↦ Mᵀ j).image f).image (· + a) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨f (Mᵀ j), ⟨Mᵀ j, ⟨j, rfl⟩, rfl⟩, by ext o; cases o <;> simp [f, a]⟩
    · rintro ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j, by ext o; cases o <;> simp [f, a]⟩
  rw [hcols, Finset.affineRank_image_add_const, Finset.affineRank_image_of_injective hf_inj]

/-- **Block-row affine-rank pivot**: bordering `M` with a constant top row `d` and an extra column
whose top entry is `μ ≠ d` increases `Matrix.affineColRank` by exactly `1` (even when `d = 0`). -/
theorem affineColRank_prependCol_prependRow_const [Finite n] (M : Matrix m n F) (v : m → F)
    {d μ : F} (hne : d ≠ μ) :
    ((M.prependCol v).prependRow fun o ↦ o.elim μ (fun _ ↦ d)).affineColRank =
      M.affineColRank + 1 := by
  classical
  have : Fintype n := Fintype.ofFinite n
  let N := (M.prependCol v).prependRow fun o ↦ o.elim μ (fun _ ↦ d)
  let A : Finset (Option m → F) := Finset.univ.image fun j ↦ (M.prependRow (fun _ ↦ d))ᵀ j
  let w : Option m → F := fun o ↦ o.elim μ v
  have hN_cols : (Finset.univ.image fun o ↦ Nᵀ o) = insert w A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, A]
    constructor
    · rintro ⟨o, rfl⟩
      cases o with
      | none => exact Or.inl (by ext r; cases r <;> rfl)
      | some j => exact Or.inr ⟨j, by ext r; cases r <;> rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨none, by ext r; cases r <;> rfl⟩
      · exact ⟨some j, by ext r; cases r <;> rfl⟩
  rw [affineColRank_eq_affineRank_cols, hN_cols]
  have hpivot := Finset.affineRank_insert_of_linearMap_ne (F := F) A w
    (LinearMap.proj (R := F) (none : Option m)) hne
    (fun x hx ↦ by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; rfl) rfl
  rw [hpivot, ← affineColRank_eq_affineRank_cols, affineColRank_prependRow_const]

end AffineColRankEquiv

end Matrix
