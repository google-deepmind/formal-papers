module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Division-Ring Matrix Rank, Schur-Complement Block Inversion, and Pivot Deflation

This module develops fundamental matrix rank theory and noncommutative block algebra over arbitrary
semirings, rings, and division rings without assuming commutativity of scalar multiplication.

Over a noncommutative division ring `D`, multiplying a matrix `A : Matrix m n D` on the right by a
column vector `x : n → D` is right `D`-linear, i.e., `Dᵐᵒᵖ`-linear, while multiplying on the left
by a row vector `y : m → D` is left `D`-linear. The canonical rank `Matrix.divRingRank A` is the
`Dᵐᵒᵖ`-dimension of `A.rightColSpace`, which coincides with the left `D`-dimension of
`A.leftRowSpace`, with the maximum cardinality of right-linearly independent columns, and with
`Matrix.rank A` over commutative fields.

## Main declarations

- `Matrix.rightMulVecLin`, `Matrix.leftVecMulLin`: canonical `Rᵐᵒᵖ`-linear right action
  `x ↦ A *ᵥ x` and `R`-linear left action `y ↦ y ᵥ* A` over any semiring `R`.
- `Matrix.rightColSpace`, `Matrix.leftRowSpace`: right column space and left row space as
  submodules over `Rᵐᵒᵖ` and `R`, bridged to `Submodule.span` of columns and rows.
- `Matrix.divRingRank`: division-ring matrix rank `Module.finrank Dᵐᵒᵖ A.rightColSpace`, with
  monotonicity, invariance under units and reindexing, field coincidence, rank-nullity
  (`Matrix.finrank_ker_rightMulVecLin_add_divRingRank`), maximum right-linearly independent columns
  characterization, rank factorization (`Matrix.exists_eq_mul_fin_divRingRank`), and equality of
  right column rank and left row rank (`Matrix.finrank_rightColSpace_eq_finrank_leftRowSpace`).
- `Matrix.isUnit_iff_injective_rightMulVecLin`, `Matrix.isUnit_iff_divRingRank_eq`,
  `Matrix.mul_eq_one_iff_eq_one_mul`: Dedekind finiteness and invertibility characterizations for
  square matrices over a division ring.
- `Matrix.noncommBlockInv`: explicit noncommutative `2 × 2` block Schur-complement inverse over any
  ring `R`, with two-sided inverse proofs, `Ring.inverse` identification, and the Schur-bordered
  CUR increment identity (`Matrix.fromCols_mul_noncommBlockInv_mul_fromRows`).
- `Matrix.pivotDeflate`: rank-one cross (pivot) deflation over a division ring `D`, with row/column
  annihilation, projection factorizations, and the exact rank reduction theorem
  `Matrix.divRingRank_pivotDeflate_add_one`.
- Non-vacuity and noncommutativity witnesses over the rational Hamilton quaternions `ℍ[ℚ]`.

## References

* Salman Ahmadi-Asl, Yang Zhang, *Efficient Low-Rank Approximation of Quaternion Matrices via
  Adaptive Cross Approximation*, arXiv:2610.39901 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped Matrix Quaternion

/-! ### Right-linear multiplication map, left-linear multiplication map, and fundamental spaces -/

section LinearMapsSemiring

variable {l m n p R : Type*} [Semiring R]

/-- The right `R`-linear (i.e., `Rᵐᵒᵖ`-linear) map `(n → R) →ₗ[Rᵐᵒᵖ] (m → R)` given by
`x ↦ A *ᵥ x` over an arbitrary semiring `R`. -/
def rightMulVecLin [Fintype n] (A : Matrix m n R) : (n → R) →ₗ[Rᵐᵒᵖ] (m → R) :=
  Matrix.mulVecBilin R Rᵐᵒᵖ A

/-- The left `R`-linear map `(m → R) →ₗ[R] (n → R)` given by `y ↦ y ᵥ* A` over an arbitrary
semiring `R`. -/
def leftVecMulLin [Fintype m] (A : Matrix m n R) : (m → R) →ₗ[R] (n → R) :=
  A.vecMulLinear

/-- Definitional expansion of `Matrix.rightMulVecLin`. -/
theorem rightMulVecLin_def [Fintype n] (A : Matrix m n R) :
    A.rightMulVecLin = Matrix.mulVecBilin R Rᵐᵒᵖ A := rfl

/-- Definitional expansion of `Matrix.leftVecMulLin`. -/
theorem leftVecMulLin_def [Fintype m] (A : Matrix m n R) :
    A.leftVecMulLin = A.vecMulLinear := rfl

@[simp, grind =] theorem rightMulVecLin_apply [Fintype n] (A : Matrix m n R) (x : n → R) :
    A.rightMulVecLin x = A *ᵥ x := rfl

@[simp, grind =] theorem leftVecMulLin_apply [Fintype m] (A : Matrix m n R) (y : m → R) :
    A.leftVecMulLin y = y ᵥ* A := rfl

@[simp] theorem rightMulVecLin_zero [Fintype n] : (0 : Matrix m n R).rightMulVecLin = 0 :=
  LinearMap.ext zero_mulVec

@[simp] theorem rightMulVecLin_one [DecidableEq n] [Fintype n] :
    (1 : Matrix n n R).rightMulVecLin = LinearMap.id := LinearMap.ext one_mulVec

theorem rightMulVecLin_add [Fintype n] (A B : Matrix m n R) :
    (A + B).rightMulVecLin = A.rightMulVecLin + B.rightMulVecLin :=
  LinearMap.ext (add_mulVec A B)

theorem rightMulVecLin_mul [Fintype p] [Fintype n] (A : Matrix m p R) (B : Matrix p n R) :
    (A * B).rightMulVecLin = A.rightMulVecLin.comp B.rightMulVecLin :=
  LinearMap.ext fun x ↦ (mulVec_mulVec x A B).symm

theorem rightMulVecLin_submatrix [Fintype n] [Fintype l]
    (A : Matrix m n R) (r : p → m) (e : l ≃ n) :
    (A.submatrix r e).rightMulVecLin =
      (LinearMap.funLeft Rᵐᵒᵖ R r).comp
        (A.rightMulVecLin.comp (LinearMap.funLeft Rᵐᵒᵖ R e.symm)) := by
  refine LinearMap.ext fun x ↦ funext fun i ↦ ?_
  simp only [rightMulVecLin_apply, LinearMap.comp_apply, LinearMap.funLeft_apply, mulVec,
    dotProduct, submatrix_apply]
  simpa using e.sum_comp (fun j ↦ A (r i) j * x (e.symm j))

theorem rightMulVecLin_reindex [Fintype n] [Fintype l]
    (A : Matrix m n R) (e₁ : m ≃ p) (e₂ : n ≃ l) :
    (A.reindex e₁ e₂).rightMulVecLin =
      (LinearEquiv.funCongrLeft Rᵐᵒᵖ R e₁.symm : (m → R) →ₗ[Rᵐᵒᵖ] (p → R)).comp
        (A.rightMulVecLin.comp
          (LinearEquiv.funCongrLeft Rᵐᵒᵖ R e₂ : (l → R) →ₗ[Rᵐᵒᵖ] (n → R))) :=
  rightMulVecLin_submatrix A e₁.symm e₂.symm

@[simp] theorem leftVecMulLin_zero [Fintype m] : (0 : Matrix m n R).leftVecMulLin = 0 :=
  LinearMap.ext vecMul_zero

@[simp] theorem leftVecMulLin_one [DecidableEq m] [Fintype m] :
    (1 : Matrix m m R).leftVecMulLin = LinearMap.id := LinearMap.ext vecMul_one

theorem leftVecMulLin_add [Fintype m] (A B : Matrix m n R) :
    (A + B).leftVecMulLin = A.leftVecMulLin + B.leftVecMulLin := LinearMap.ext (vecMul_add A B)

theorem leftVecMulLin_mul [Fintype m] [Fintype p] (A : Matrix m p R) (B : Matrix p n R) :
    (A * B).leftVecMulLin = B.leftVecMulLin.comp A.leftVecMulLin :=
  LinearMap.ext fun y ↦ (vecMul_vecMul y A B).symm

/-- The right column space of `A : Matrix m n R`, defined as the range of `A.rightMulVecLin`
(an `Rᵐᵒᵖ`-submodule of `m → R`). -/
def rightColSpace [Fintype n] (A : Matrix m n R) : Submodule Rᵐᵒᵖ (m → R) :=
  LinearMap.range A.rightMulVecLin

/-- The left row space of `A : Matrix m n R`, defined as the range of `A.leftVecMulLin`
(an `R`-submodule of `n → R`). -/
def leftRowSpace [Fintype m] (A : Matrix m n R) : Submodule R (n → R) :=
  LinearMap.range A.leftVecMulLin

/-- Definitional expansion of `Matrix.rightColSpace`. -/
theorem rightColSpace_def [Fintype n] (A : Matrix m n R) :
    A.rightColSpace = LinearMap.range A.rightMulVecLin := rfl

/-- Definitional expansion of `Matrix.leftRowSpace`. -/
theorem leftRowSpace_def [Fintype m] (A : Matrix m n R) :
    A.leftRowSpace = LinearMap.range A.leftVecMulLin := rfl

@[simp, grind =] theorem mem_rightColSpace_iff [Fintype n] (A : Matrix m n R) (v : m → R) :
    v ∈ A.rightColSpace ↔ ∃ x : n → R, A *ᵥ x = v := Iff.rfl

@[simp, grind =] theorem mem_leftRowSpace_iff [Fintype m] (A : Matrix m n R) (w : n → R) :
    w ∈ A.leftRowSpace ↔ ∃ y : m → R, y ᵥ* A = w := Iff.rfl

/-- Right matrix-vector multiplication `A *ᵥ x` expressed as the right `R`-linear combination of
the columns of `A` with coordinates `x`. -/
theorem mulVec_eq_sum_smul_col [Fintype n] (A : Matrix m n R) (x : n → R) :
    A *ᵥ x = ∑ j : n, MulOpposite.op (x j) • A.col j := by
  ext i; simp [mulVec, dotProduct, Finset.sum_apply]

/-- The right column space of `A` equals the `Rᵐᵒᵖ`-span of its columns. -/
theorem rightColSpace_eq_span_cols [Fintype n] (A : Matrix m n R) :
    A.rightColSpace = Submodule.span Rᵐᵒᵖ (Set.range A.col) := by
  classical
  apply le_antisymm
  · rintro v ⟨x, rfl⟩
    rw [rightMulVecLin_apply, mulVec_eq_sum_smul_col]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, by simp [rightMulVecLin_apply]⟩

/-- The left row space of `A` equals the `R`-span of its rows. -/
theorem leftRowSpace_eq_span_rows [Fintype m] (A : Matrix m n R) :
    A.leftRowSpace = Submodule.span R (Set.range A.row) := range_vecMulLinear A

@[simp] theorem rightColSpace_zero [Fintype n] : (0 : Matrix m n R).rightColSpace = ⊥ :=
  by rw [rightColSpace_def, rightMulVecLin_zero, LinearMap.range_zero]

@[simp] theorem rightColSpace_one [DecidableEq n] [Fintype n] :
    (1 : Matrix n n R).rightColSpace = ⊤ :=
  by rw [rightColSpace_def, rightMulVecLin_one, LinearMap.range_id]

@[simp] theorem leftRowSpace_zero [Fintype m] : (0 : Matrix m n R).leftRowSpace = ⊥ :=
  by rw [leftRowSpace_def, leftVecMulLin_zero, LinearMap.range_zero]

@[simp] theorem leftRowSpace_one [DecidableEq m] [Fintype m] :
    (1 : Matrix m m R).leftRowSpace = ⊤ :=
  by rw [leftRowSpace_def, leftVecMulLin_one, LinearMap.range_id]

theorem col_mem_rightColSpace [Fintype n] (A : Matrix m n R) (j : n) :
    A.col j ∈ A.rightColSpace := A.rightColSpace_eq_span_cols.symm ▸ Submodule.subset_span ⟨j, rfl⟩

theorem row_mem_leftRowSpace [Fintype m] (A : Matrix m n R) (i : m) :
    A.row i ∈ A.leftRowSpace := A.leftRowSpace_eq_span_rows.symm ▸ Submodule.subset_span ⟨i, rfl⟩

end LinearMapsSemiring

section LinearMapsRing

variable {m n R : Type*} [Ring R]

theorem rightMulVecLin_sub [Fintype n] (A B : Matrix m n R) :
    (A - B).rightMulVecLin = A.rightMulVecLin - B.rightMulVecLin := LinearMap.ext (sub_mulVec A B)

theorem rightMulVecLin_neg [Fintype n] (A : Matrix m n R) :
    (-A).rightMulVecLin = -A.rightMulVecLin := LinearMap.ext fun x ↦ neg_mulVec x A

theorem leftVecMulLin_sub [Fintype m] (A B : Matrix m n R) :
    (A - B).leftVecMulLin = A.leftVecMulLin - B.leftVecMulLin := LinearMap.ext (vecMul_sub A B)

theorem leftVecMulLin_neg [Fintype m] (A : Matrix m n R) :
    (-A).leftVecMulLin = -A.leftVecMulLin := LinearMap.ext fun y ↦ vecMul_neg y A

end LinearMapsRing

/-! ### Private module-dimension helpers over opposite division rings -/

section OpModuleHelpers

/-- Canonical `Dᵐᵒᵖ`-linear equivalence `(n → D) ≃ₗ[Dᵐᵒᵖ] (n → Dᵐᵒᵖ)` given entrywise by
`MulOpposite.op`. -/
private def piOpLinearEquiv (n D : Type*) [Semiring D] : (n → D) ≃ₗ[Dᵐᵒᵖ] (n → Dᵐᵒᵖ) where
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
    Module.Finite Dᵐᵒᵖ (n → D) := Module.Finite.equiv (piOpLinearEquiv n D).symm

private lemma finrank_pi_op (n D : Type*) [Fintype n] [DivisionRing D] :
    Module.finrank Dᵐᵒᵖ (n → D) = Fintype.card n :=
  (piOpLinearEquiv n D).finrank_eq.trans (Module.finrank_pi Dᵐᵒᵖ)

private lemma finite_rightColSpace {m n D : Type*} [Fintype n] [DivisionRing D]
    (A : Matrix m n D) : Module.Finite Dᵐᵒᵖ A.rightColSpace := by
  have : Module.Finite Dᵐᵒᵖ (n → D) := finite_pi_op n D
  exact Module.Finite.range A.rightMulVecLin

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

end OpModuleHelpers

/-! ### Division-ring rank, rank-nullity, and row-rank equals column-rank -/

section DivRingRank

variable {m m₀ n n₀ p D : Type*} [DivisionRing D]

/-- The rank of a matrix `A : Matrix m n D` over a division ring `D`, defined as the
`Dᵐᵒᵖ`-dimension of its right column space `A.rightColSpace`. -/
noncomputable def divRingRank [Fintype n] (A : Matrix m n D) : ℕ :=
  Module.finrank Dᵐᵒᵖ A.rightColSpace

/-- Definitional expansion of `Matrix.divRingRank`. -/
theorem divRingRank_def [Fintype n] (A : Matrix m n D) :
    A.divRingRank = Module.finrank Dᵐᵒᵖ A.rightColSpace := rfl

@[simp] theorem divRingRank_zero [Fintype n] : (0 : Matrix m n D).divRingRank = 0 :=
  by rw [divRingRank_def, rightColSpace_zero, finrank_bot]

@[simp] theorem divRingRank_one [DecidableEq n] [Fintype n] :
    (1 : Matrix n n D).divRingRank = Fintype.card n :=
  by rw [divRingRank_def, rightColSpace_one, finrank_top, finrank_pi_op]

/-- A matrix over a division ring has rank zero if and only if it is the zero matrix. -/
theorem divRingRank_eq_zero_iff [Fintype n] (A : Matrix m n D) : A.divRingRank = 0 ↔ A = 0 := by
  have : Module.Finite Dᵐᵒᵖ A.rightColSpace := finite_rightColSpace A
  rw [divRingRank_def, Submodule.finrank_eq_zero]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ h ▸ rightColSpace_zero⟩
  have hcol : A.col j = 0 := by
    have hm := A.col_mem_rightColSpace j; rw [h, Submodule.mem_bot] at hm; exact hm
  simpa [col_apply] using congrFun hcol i

/-- The rank of `A : Matrix m n D` is at most the number of rows `Fintype.card m`. -/
theorem divRingRank_le_card_rows [Fintype m] [Fintype n] (A : Matrix m n D) :
    A.divRingRank ≤ Fintype.card m := by
  have : Module.Finite Dᵐᵒᵖ (m → D) := finite_pi_op m D
  exact (Submodule.finrank_le A.rightColSpace).trans_eq (finrank_pi_op m D)

/-- The rank of `A : Matrix m n D` is at most the number of columns `Fintype.card n`. -/
theorem divRingRank_le_card_cols [Fintype n] (A : Matrix m n D) :
    A.divRingRank ≤ Fintype.card n := by
  have : Module.Finite Dᵐᵒᵖ (n → D) := finite_pi_op n D
  exact A.rightMulVecLin.finrank_range_le.trans_eq (finrank_pi_op n D)

/-- Rank-nullity theorem for `Matrix.rightMulVecLin` over a division ring `D`: the nullity plus the
rank equals the number of columns. -/
theorem finrank_ker_rightMulVecLin_add_divRingRank [Fintype n] (A : Matrix m n D) :
    Module.finrank Dᵐᵒᵖ (LinearMap.ker A.rightMulVecLin) + A.divRingRank = Fintype.card n := by
  have : Module.Finite Dᵐᵒᵖ (n → D) := finite_pi_op n D
  rw [divRingRank_def, rightColSpace_def, add_comm, A.rightMulVecLin.finrank_range_add_finrank_ker,
    finrank_pi_op]

/-- The rank of a matrix product `A * B` is at most the rank of the left factor `A`. -/
theorem divRingRank_mul_le_left [Fintype p] [Fintype n] (A : Matrix m p D) (B : Matrix p n D) :
    (A * B).divRingRank ≤ A.divRingRank := by
  have : Module.Finite Dᵐᵒᵖ (LinearMap.range A.rightMulVecLin) := finite_rightColSpace A
  rw [divRingRank_def, divRingRank_def, rightColSpace_def, rightColSpace_def, rightMulVecLin_mul]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range B.rightMulVecLin A.rightMulVecLin)

/-- The rank of a matrix product `A * B` is at most the rank of the right factor `B`. -/
theorem divRingRank_mul_le_right [Fintype p] [Fintype n] (A : Matrix m p D) (B : Matrix p n D) :
    (A * B).divRingRank ≤ B.divRingRank := by
  have : Module.Finite Dᵐᵒᵖ (LinearMap.range B.rightMulVecLin) := finite_rightColSpace B
  rw [divRingRank_def, divRingRank_def, rightColSpace_def, rightColSpace_def, rightMulVecLin_mul,
    LinearMap.range_comp]
  exact Submodule.finrank_map_le A.rightMulVecLin (LinearMap.range B.rightMulVecLin)

/-- Left multiplication by a unit preserves division-ring matrix rank. -/
theorem divRingRank_eq_of_isUnit_mul [DecidableEq m] [Fintype m] [Fintype n]
    {U : Matrix m m D} (hU : IsUnit U) (A : Matrix m n D) :
    (U * A).divRingRank = A.divRingRank := by
  obtain ⟨u, rfl⟩ := hU
  refine le_antisymm (divRingRank_mul_le_right (u : Matrix m m D) A) ?_
  have h := divRingRank_mul_le_right (↑u⁻¹ : Matrix m m D) ((u : Matrix m m D) * A)
  rwa [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at h

/-- Right multiplication by a unit preserves division-ring matrix rank. -/
theorem divRingRank_eq_of_mul_isUnit [DecidableEq n] [Fintype n]
    {V : Matrix n n D} (hV : IsUnit V) (A : Matrix m n D) :
    (A * V).divRingRank = A.divRingRank := by
  obtain ⟨v, rfl⟩ := hV
  refine le_antisymm (divRingRank_mul_le_left A (v : Matrix n n D)) ?_
  have h := divRingRank_mul_le_left (A * (v : Matrix n n D)) (↑v⁻¹ : Matrix n n D)
  rwa [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h

/-- Taking any submatrix does not increase division-ring matrix rank. -/
theorem divRingRank_submatrix_le [Fintype n] [Fintype n₀]
    (A : Matrix m n D) (r : m₀ → m) (c : n₀ → n) :
    (A.submatrix r c).divRingRank ≤ A.divRingRank := by
  have : Module.Finite Dᵐᵒᵖ A.rightColSpace := finite_rightColSpace A
  have hle1 : (A.submatrix id c).divRingRank ≤ A.divRingRank := by
    apply Submodule.finrank_mono
    rw [rightColSpace_eq_span_cols, rightColSpace_eq_span_cols]
    exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨c j, rfl⟩)
  have : Module.Finite Dᵐᵒᵖ (A.submatrix id c).rightColSpace :=
    finite_rightColSpace (A.submatrix id c)
  let f : (m → D) →ₗ[Dᵐᵒᵖ] (m₀ → D) := LinearMap.funLeft Dᵐᵒᵖ D r
  have hmap : (A.submatrix r c).rightColSpace =
      Submodule.map f (A.submatrix id c).rightColSpace := by
    ext v
    simp only [mem_rightColSpace_iff, Submodule.mem_map, f]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨(A.submatrix id c) *ᵥ x, ⟨x, rfl⟩,
        by ext i; simpa [mulVec, dotProduct] using congrFun hx i⟩,
      fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, by ext i; simpa [mulVec, dotProduct] using congrFun hx i⟩⟩
  have hle2 : (A.submatrix r c).divRingRank ≤ (A.submatrix id c).divRingRank := by
    rw [divRingRank_def, hmap]
    exact Submodule.finrank_map_le f (A.submatrix id c).rightColSpace
  exact hle2.trans hle1

/-- Reindexing rows and columns preserves division-ring matrix rank. -/
theorem divRingRank_reindex [Fintype n] [Fintype n₀]
    (A : Matrix m n D) (e₁ : m ≃ m₀) (e₂ : n ≃ n₀) :
    (A.reindex e₁ e₂).divRingRank = A.divRingRank := by
  refine le_antisymm (divRingRank_submatrix_le A e₁.symm e₂.symm) ?_
  have h := divRingRank_submatrix_le (A.reindex e₁ e₂) e₁ e₂
  have hEq : (A.reindex e₁ e₂).submatrix e₁ e₂ = A := by ext i j; simp [reindex_apply]
  rwa [hEq] at h

/-- Over a commutative field `K`, `Matrix.divRingRank` agrees with Mathlib's `Matrix.rank`. -/
theorem divRingRank_eq_rank_of_field {K : Type*} [Field K] [Fintype n] (A : Matrix m n K) :
    A.divRingRank = A.rank := by
  let e : K ≃+* Kᵐᵒᵖ :=
    { toFun := MulOpposite.op, invFun := MulOpposite.unop,
      left_inv := MulOpposite.unop_op, right_inv := MulOpposite.op_unop,
      map_mul' := fun x y ↦ by rw [MulOpposite.op_mul, mul_comm],
      map_add' := MulOpposite.op_add }
  have hmem : ∀ v : m → K, v ∈ LinearMap.range A.mulVecLin ↔ v ∈ A.rightColSpace := fun v ↦ by
    simp [mem_rightColSpace_iff]
  let f : LinearMap.range A.mulVecLin ≃+ A.rightColSpace :=
    { toFun := fun v ↦ ⟨v.val, (hmem v.val).mp v.property⟩,
      invFun := fun v ↦ ⟨v.val, (hmem v.val).mpr v.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hf : ∀ (c : K) (v : LinearMap.range A.mulVecLin), f (c • v) = e c • f v := fun c v ↦ by
    apply Subtype.ext; ext i; exact mul_comm c (v.val i)
  have : Module.Finite K (LinearMap.range A.mulVecLin) := Module.Finite.range A.mulVecLin
  exact (finrank_eq_of_ringEquiv e f hf).symm.trans (Matrix.finrank_range_mulVecLin A)

/-- Every matrix `A : Matrix m n D` over a division ring admits a rank factorization `A = U * V`
with inner dimension `A.divRingRank`. -/
theorem exists_eq_mul_fin_divRingRank [Fintype n] (A : Matrix m n D) :
    ∃ U : Matrix m (Fin A.divRingRank) D, ∃ V : Matrix (Fin A.divRingRank) n D, A = U * V := by
  have : Module.Finite Dᵐᵒᵖ A.rightColSpace := finite_rightColSpace A
  let b : Module.Basis (Fin A.divRingRank) Dᵐᵒᵖ A.rightColSpace :=
    Module.finBasis Dᵐᵒᵖ A.rightColSpace
  let U : Matrix m (Fin A.divRingRank) D := of fun i k ↦ (b k : m → D) i
  let V : Matrix (Fin A.divRingRank) n D :=
    of fun k j ↦ MulOpposite.unop (b.repr ⟨A.col j, A.col_mem_rightColSpace j⟩ k)
  refine ⟨U, V, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  have hval := congrArg (fun u : A.rightColSpace ↦ (u : m → D) i)
    (b.sum_repr ⟨A.col j, A.col_mem_rightColSpace j⟩)
  simpa only [U, V, of_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, MulOpposite.smul_eq_mul_unop, col_apply] using hval.symm

/-- For any matrix `A : Matrix m n D` over a division ring, the left row rank is at most the right
column rank. -/
private lemma finrank_leftRowSpace_le_finrank_rightColSpace [Fintype m] [Fintype n]
    (A : Matrix m n D) :
    Module.finrank D A.leftRowSpace ≤ Module.finrank Dᵐᵒᵖ A.rightColSpace := by
  obtain ⟨U, V, hUV⟩ := exists_eq_mul_fin_divRingRank A
  have hle : A.leftRowSpace ≤ V.leftRowSpace := by
    rintro w ⟨y, rfl⟩
    exact ⟨y ᵥ* U, by rw [leftVecMulLin_apply, leftVecMulLin_apply, vecMul_vecMul, ← hUV]⟩
  have : Module.Finite D V.leftRowSpace := by
    rw [leftRowSpace_def]; exact Module.Finite.range V.leftVecMulLin
  calc
    Module.finrank D A.leftRowSpace ≤ Module.finrank D V.leftRowSpace := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin A.divRingRank) := by
      rw [leftRowSpace_def]; exact V.leftVecMulLin.finrank_range_le.trans_eq (Module.finrank_pi D)
    _ = Module.finrank Dᵐᵒᵖ A.rightColSpace := Fintype.card_fin A.divRingRank

/-- Opposite-transpose duality: the right column space of `(A.map MulOpposite.op)ᵀ` over
`(Dᵐᵒᵖ)ᵐᵒᵖ` has the same dimension as the left row space of `A` over `D`. -/
theorem divRingRank_map_op_transpose_eq_finrank_leftRowSpace [Fintype m] (A : Matrix m n D) :
    ((A.map MulOpposite.op)ᵀ).divRingRank = Module.finrank D A.leftRowSpace := by
  let e : D ≃+* (Dᵐᵒᵖ)ᵐᵒᵖ :=
    { toFun := fun r ↦ MulOpposite.op (MulOpposite.op r),
      invFun := fun r ↦ MulOpposite.unop (MulOpposite.unop r),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ by simp, map_add' := fun _ _ ↦ by simp }
  let B : Matrix n m Dᵐᵒᵖ := (A.map MulOpposite.op)ᵀ
  have hmul : ∀ y : m → D, B *ᵥ (fun i ↦ MulOpposite.op (y i)) =
      fun j ↦ MulOpposite.op ((y ᵥ* A) j) := fun y ↦ by
    ext j
    simp only [B, mulVec, vecMul, dotProduct, transpose_apply, map_apply, ← MulOpposite.op_mul]
    exact (map_sum MulOpposite.opAddEquiv _ _).symm
  have hmem : ∀ w : n → D, w ∈ A.leftRowSpace ↔ (fun j ↦ MulOpposite.op (w j)) ∈ B.rightColSpace :=
    fun w ↦ by
      simp only [mem_leftRowSpace_iff, mem_rightColSpace_iff]
      refine ⟨fun ⟨y, hy⟩ ↦ ⟨fun i ↦ MulOpposite.op (y i), by rw [hmul, hy]⟩,
        fun ⟨x, hx⟩ ↦ ⟨fun i ↦ MulOpposite.unop (x i), funext fun j ↦ MulOpposite.op_injective ?_⟩⟩
      simpa only [MulOpposite.op_unop] using
        (congrFun (hmul (fun i ↦ MulOpposite.unop (x i))) j).symm.trans (congrFun hx j)
  let f : A.leftRowSpace ≃+ B.rightColSpace :=
    { toFun := fun w ↦ ⟨fun j ↦ MulOpposite.op (w.val j), (hmem w.val).mp w.property⟩,
      invFun := fun u ↦ ⟨fun j ↦ MulOpposite.unop (u.val j),
        (hmem (fun j ↦ MulOpposite.unop (u.val j))).mpr (by simp)⟩,
      left_inv := fun _ ↦ by apply Subtype.ext; ext j; simp,
      right_inv := fun _ ↦ by apply Subtype.ext; ext j; simp,
      map_add' := fun _ _ ↦ by apply Subtype.ext; ext j; simp }
  have hf : ∀ (r : D) (w : A.leftRowSpace), f (r • w) = e r • f w := fun r w ↦ by
    apply Subtype.ext; ext j
    change MulOpposite.op (r * w.val j) = MulOpposite.op (w.val j) * MulOpposite.op r
    exact MulOpposite.op_mul r (w.val j)
  have : Module.Finite D A.leftRowSpace := by
    rw [leftRowSpace_def]; exact Module.Finite.range A.leftVecMulLin
  exact (finrank_eq_of_ringEquiv e f hf).symm

/-- Equality of right column rank and left row rank over an arbitrary division ring `D`. -/
theorem finrank_rightColSpace_eq_finrank_leftRowSpace [Fintype m] [Fintype n] (A : Matrix m n D) :
    Module.finrank Dᵐᵒᵖ A.rightColSpace = Module.finrank D A.leftRowSpace := by
  apply le_antisymm
  · let B : Matrix n m Dᵐᵒᵖ := (A.map MulOpposite.op)ᵀ
    have hB := finrank_leftRowSpace_le_finrank_rightColSpace B
    have hB_col : Module.finrank (Dᵐᵒᵖ)ᵐᵒᵖ B.rightColSpace = Module.finrank D A.leftRowSpace :=
      divRingRank_map_op_transpose_eq_finrank_leftRowSpace A
    have hmap : A.rightColSpace.map (piOpLinearEquiv m D : (m → D) →ₗ[Dᵐᵒᵖ] (m → Dᵐᵒᵖ)) =
        B.leftRowSpace := by
      ext u
      simp only [Submodule.mem_map, mem_rightColSpace_iff, mem_leftRowSpace_iff]
      have hmul : ∀ x : n → D, (fun j ↦ MulOpposite.op (x j)) ᵥ* B =
          piOpLinearEquiv m D (A *ᵥ x) := fun x ↦ by
        ext i
        simp only [B, piOpLinearEquiv, vecMul, dotProduct, transpose_apply, map_apply,
          ← MulOpposite.op_mul]
        exact (map_sum MulOpposite.opAddEquiv _ _).symm
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨fun j ↦ MulOpposite.op (x j), hmul x⟩
      · rintro ⟨y, rfl⟩
        refine ⟨A *ᵥ (fun j ↦ MulOpposite.unop (y j)), ⟨fun j ↦ MulOpposite.unop (y j), rfl⟩, ?_⟩
        simpa [MulOpposite.op_unop] using (hmul (fun j ↦ MulOpposite.unop (y j))).symm
    have hB_row : Module.finrank Dᵐᵒᵖ B.leftRowSpace = Module.finrank Dᵐᵒᵖ A.rightColSpace := by
      rw [← hmap, LinearEquiv.finrank_map_eq]
    linarith
  · exact finrank_leftRowSpace_le_finrank_rightColSpace A

/-- `Matrix.divRingRank A` equals the left `D`-dimension of `A.leftRowSpace`. -/
theorem divRingRank_eq_finrank_leftRowSpace [Fintype m] [Fintype n] (A : Matrix m n D) :
    A.divRingRank = Module.finrank D A.leftRowSpace :=
  finrank_rightColSpace_eq_finrank_leftRowSpace A

/-- Opposite-transpose preserves division-ring matrix rank. -/
theorem divRingRank_map_op_transpose [Fintype m] [Fintype n] (A : Matrix m n D) :
    ((A.map MulOpposite.op)ᵀ).divRingRank = A.divRingRank := by
  rw [divRingRank_map_op_transpose_eq_finrank_leftRowSpace, divRingRank_eq_finrank_leftRowSpace]

/-! ### Maximum right-linearly independent columns characterization -/

/-- Any subset of columns of `A` that is right-linearly independent has cardinality at most
`A.divRingRank`. -/
theorem card_le_divRingRank_of_linearIndependent_cols [Fintype n] (A : Matrix m n D)
    {s : Finset n} (hs : LinearIndependent Dᵐᵒᵖ (fun j : s ↦ A.col j)) :
    s.card ≤ A.divRingRank := by
  have : Module.Finite Dᵐᵒᵖ A.rightColSpace := finite_rightColSpace A
  let v : s → A.rightColSpace := fun j ↦ ⟨A.col j, A.col_mem_rightColSpace j⟩
  have hv : LinearIndependent Dᵐᵒᵖ v := hs.of_comp A.rightColSpace.subtype
  rw [divRingRank_def]
  simpa only [Fintype.card_coe] using hv.fintype_card_le_finrank

/-- Every matrix `A : Matrix m n D` admits a subset of `A.divRingRank` right-linearly independent
columns. -/
theorem exists_linearIndependent_cols_card_eq_divRingRank [Fintype n] (A : Matrix m n D) :
    ∃ s : Finset n, s.card = A.divRingRank ∧ LinearIndependent Dᵐᵒᵖ (fun j : s ↦ A.col j) := by
  classical
  obtain ⟨κ, a, ha_inj, ha_sp, ha_li⟩ := exists_linearIndependent' (K := Dᵐᵒᵖ) A.col
  have : Finite κ := Finite.of_injective a ha_inj
  have : Fintype κ := Fintype.ofFinite κ
  let s : Finset n := Finset.univ.image a
  let e : κ ≃ s := Equiv.ofBijective
    (fun k ↦ ⟨a k, Finset.mem_image_of_mem a (Finset.mem_univ k)⟩)
    ⟨fun k₁ k₂ h ↦ ha_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨k, rfl⟩⟩
  have hs_li : LinearIndependent Dᵐᵒᵖ (fun j : s ↦ A.col j) := by
    have hcomp : (fun j : s ↦ A.col j) = (A.col ∘ a) ∘ e.symm := by
      ext j i
      have hj : a (e.symm j) = j.val := congrArg Subtype.val (e.apply_symm_apply j)
      simp [hj]
    rw [hcomp]; exact ha_li.comp e.symm e.symm.injective
  have hsp_eq : Submodule.span Dᵐᵒᵖ (Set.range (A.col ∘ a)) = A.rightColSpace :=
    ha_sp.trans A.rightColSpace_eq_span_cols.symm
  let b := (Module.Basis.span ha_li).map (LinearEquiv.ofEq _ _ hsp_eq)
  have hcard : s.card = A.divRingRank := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, divRingRank_def,
      Module.finrank_eq_card_basis b]
  exact ⟨s, hcard, hs_li⟩

/-- Maximum right-linearly independent columns characterization of `Matrix.divRingRank`:
`A.divRingRank` equals the supremum of cardinalities of right-linearly independent column
subsets. -/
theorem divRingRank_eq_sSup_card_linearIndependent_cols [Fintype n] (A : Matrix m n D) :
    A.divRingRank =
      sSup {k : ℕ | ∃ s : Finset n, s.card = k ∧ LinearIndependent Dᵐᵒᵖ (fun j : s ↦ A.col j)} := by
  let S : Set ℕ :=
    {k : ℕ | ∃ s : Finset n, s.card = k ∧ LinearIndependent Dᵐᵒᵖ (fun j : s ↦ A.col j)}
  have hmem : A.divRingRank ∈ S := exists_linearIndependent_cols_card_eq_divRingRank A
  have hub : ∀ k ∈ S, k ≤ A.divRingRank := fun _ ⟨_, hcard, hli⟩ ↦
    hcard ▸ card_le_divRingRank_of_linearIndependent_cols A hli
  exact le_antisymm (le_csSup ⟨A.divRingRank, hub⟩ hmem) (csSup_le ⟨A.divRingRank, hmem⟩ hub)

/-- Explicit rank characterization: `A.divRingRank = r` if and only if `A` has `r` right-linearly
independent columns and no `r + 1` right-linearly independent columns. -/
theorem divRingRank_eq_iff_linearIndependent_cols [Fintype n] (A : Matrix m n D) (r : ℕ) :
    A.divRingRank = r ↔
      (∃ s : Finset n, s.card = r ∧ LinearIndependent Dᵐᵒᵖ (fun j : s ↦ A.col j)) ∧
      ¬ ∃ s : Finset n, s.card = r + 1 ∧ LinearIndependent Dᵐᵒᵖ (fun j : s ↦ A.col j) := by
  constructor
  · rintro rfl
    refine ⟨exists_linearIndependent_cols_card_eq_divRingRank A, fun ⟨s, hcard, hli⟩ ↦ ?_⟩
    have := card_le_divRingRank_of_linearIndependent_cols A hli
    omega
  · rintro ⟨⟨s, hs_card, hs_li⟩, hno⟩
    have hge : r ≤ A.divRingRank := hs_card ▸ card_le_divRingRank_of_linearIndependent_cols A hs_li
    have hle : A.divRingRank ≤ r := by
      by_contra hgt; push Not at hgt
      obtain ⟨t, ht_card, ht_li⟩ := exists_linearIndependent_cols_card_eq_divRingRank A
      obtain ⟨u, hu_sub, hu_card⟩ := Finset.exists_subset_card_eq (by omega : r + 1 ≤ t.card)
      have hinj : Function.Injective (fun j : u ↦ (⟨j.val, hu_sub j.property⟩ : t)) :=
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      exact hno ⟨u, hu_card, ht_li.comp (fun j : u ↦ ⟨j.val, hu_sub j.property⟩) hinj⟩
    omega

/-! ### Dedekind finiteness and invertibility characterizations over a division ring -/

section SquareDedekindFinite

variable [DecidableEq n] [Fintype n]

/-- A square matrix over a division ring is a unit if and only if its right-linear multiplication
map is injective. -/
theorem isUnit_iff_injective_rightMulVecLin (A : Matrix n n D) :
    IsUnit A ↔ Function.Injective A.rightMulVecLin := by
  have : Module.Finite Dᵐᵒᵖ (n → D) := finite_pi_op n D
  constructor
  · rintro ⟨u, rfl⟩ x y hxy
    have h := congrArg (fun v ↦ (↑u⁻¹ : Matrix n n D) *ᵥ v) hxy
    simpa only [rightMulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec] using h
  · intro hinj
    let e : (n → D) ≃ₗ[Dᵐᵒᵖ] (n → D) :=
      LinearMap.linearEquivOfInjective A.rightMulVecLin hinj rfl
    let B : Matrix n n D := of fun i j ↦ e.symm (Pi.single j 1) i
    have hB : ∀ x : n → D, B *ᵥ x = e.symm x := fun x ↦ by
      have hx : x = ∑ j : n, MulOpposite.op (x j) • Pi.single j (1 : D) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      calc
        B *ᵥ x = ∑ j : n, MulOpposite.op (x j) • B.col j := mulVec_eq_sum_smul_col B x
        _ = ∑ j : n, MulOpposite.op (x j) • e.symm (Pi.single j 1) :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
        _ = e.symm (∑ j : n, MulOpposite.op (x j) • Pi.single j (1 : D)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (map_smul e.symm _ _).symm
        _ = e.symm x := by rw [← hx]
    have hAB : A * B = 1 := by
      ext i j
      simpa [mulVec_single_one] using congrFun
        (by rw [← mulVec_mulVec, hB, one_mulVec]; exact e.apply_symm_apply (Pi.single j 1) :
          (A * B) *ᵥ Pi.single j (1 : D) = (1 : Matrix n n D) *ᵥ Pi.single j 1) i
    have hBA : B * A = 1 := by
      ext i j
      simpa [mulVec_single_one] using congrFun
        (by rw [← mulVec_mulVec, hB, one_mulVec]; exact e.symm_apply_apply (Pi.single j 1) :
          (B * A) *ᵥ Pi.single j (1 : D) = (1 : Matrix n n D) *ᵥ Pi.single j 1) i
    exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩

/-- A square matrix `A : Matrix n n D` over a division ring is a unit if and only if it has full
rank `Fintype.card n`. -/
theorem isUnit_iff_divRingRank_eq (A : Matrix n n D) :
    IsUnit A ↔ A.divRingRank = Fintype.card n := by
  have : Module.Finite Dᵐᵒᵖ (n → D) := finite_pi_op n D
  have : Module.Finite Dᵐᵒᵖ (LinearMap.ker A.rightMulVecLin) :=
    Submodule.finiteDimensional_of_le (le_top : LinearMap.ker A.rightMulVecLin ≤ ⊤)
  rw [isUnit_iff_injective_rightMulVecLin, ← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have := finrank_ker_rightMulVecLin_add_divRingRank A
  omega

/-- A square matrix `A : Matrix n n D` over a division ring is a unit if and only if it admits a
left inverse. -/
theorem isUnit_iff_exists_eq_one_mul (A : Matrix n n D) :
    IsUnit A ↔ ∃ B : Matrix n n D, B * A = 1 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨(↑u⁻¹ : Matrix n n D), hu ▸ Units.inv_mul u⟩, fun ⟨B, hBA⟩ ↦ ?_⟩
  rw [isUnit_iff_injective_rightMulVecLin]
  intro x y hxy
  simpa only [rightMulVecLin_apply, mulVec_mulVec, hBA, one_mulVec] using
    congrArg (fun v ↦ B *ᵥ v) hxy

/-- Dedekind finiteness for square matrices over a division ring: `A * B = 1` if and only if
`B * A = 1`. -/
theorem mul_eq_one_iff_eq_one_mul (A B : Matrix n n D) :
    A * B = 1 ↔ B * A = 1 := by
  have hdir : ∀ X Y : Matrix n n D, Y * X = 1 → X * Y = 1 := fun X Y hYX ↦ by
    obtain ⟨u, rfl⟩ := (isUnit_iff_exists_eq_one_mul X).mpr ⟨Y, hYX⟩
    have hY : Y = (↑u⁻¹ : Matrix n n D) := by
      rw [← Matrix.mul_one Y, ← Units.mul_inv u, ← Matrix.mul_assoc, hYX, Matrix.one_mul]
    rw [hY, Units.mul_inv]
  exact ⟨hdir B A, hdir A B⟩

/-- A square matrix `A : Matrix n n D` over a division ring is a unit if and only if it admits a
right inverse. -/
theorem isUnit_iff_exists_mul_eq_one (A : Matrix n n D) :
    IsUnit A ↔ ∃ B : Matrix n n D, A * B = 1 := by
  rw [isUnit_iff_exists_eq_one_mul]
  exact exists_congr fun B ↦ (mul_eq_one_iff_eq_one_mul A B).symm

end SquareDedekindFinite

end DivRingRank

/-! ### Noncommutative block Schur-complement inverse and bordered CUR increment identity -/

section NoncommSchurBlock

variable {k l m n R : Type*} [Ring R] [Fintype k] [Fintype l]

/-- Explicit noncommutative `2 × 2` block Schur-complement inverse formula for `fromBlocks W p q a`,
given `WInv` (inverse of `W`) and `SInv` (inverse of the Schur complement `a - q * WInv * p`). -/
def noncommBlockInv (WInv : Matrix k k R) (p : Matrix k l R) (q : Matrix l k R)
    (SInv : Matrix l l R) : Matrix (k ⊕ l) (k ⊕ l) R :=
  fromBlocks (WInv + WInv * p * SInv * q * WInv) (-(WInv * p * SInv)) (-(SInv * q * WInv)) SInv

/-- Definitional expansion of `Matrix.noncommBlockInv`. -/
theorem noncommBlockInv_def (WInv : Matrix k k R) (p : Matrix k l R) (q : Matrix l k R)
    (SInv : Matrix l l R) :
    noncommBlockInv WInv p q SInv =
      fromBlocks (WInv + WInv * p * SInv * q * WInv)
        (-(WInv * p * SInv)) (-(SInv * q * WInv)) SInv := rfl

@[simp, grind =] theorem toBlocks₁₁_noncommBlockInv (WInv : Matrix k k R) (p : Matrix k l R)
    (q : Matrix l k R) (SInv : Matrix l l R) :
    (noncommBlockInv WInv p q SInv).toBlocks₁₁ = WInv + WInv * p * SInv * q * WInv := rfl

@[simp, grind =] theorem toBlocks₁₂_noncommBlockInv (WInv : Matrix k k R) (p : Matrix k l R)
    (q : Matrix l k R) (SInv : Matrix l l R) :
    (noncommBlockInv WInv p q SInv).toBlocks₁₂ = -(WInv * p * SInv) := rfl

@[simp, grind =] theorem toBlocks₂₁_noncommBlockInv (WInv : Matrix k k R) (p : Matrix k l R)
    (q : Matrix l k R) (SInv : Matrix l l R) :
    (noncommBlockInv WInv p q SInv).toBlocks₂₁ = -(SInv * q * WInv) := rfl

@[simp, grind =] theorem toBlocks₂₂_noncommBlockInv (WInv : Matrix k k R) (p : Matrix k l R)
    (q : Matrix l k R) (SInv : Matrix l l R) :
    (noncommBlockInv WInv p q SInv).toBlocks₂₂ = SInv := rfl

/-- Right block-inverse identity for `Matrix.noncommBlockInv` over an arbitrary ring `R`. -/
theorem fromBlocks_mul_noncommBlockInv [DecidableEq k] [DecidableEq l]
    (W WInv : Matrix k k R) (p : Matrix k l R) (q : Matrix l k R) (a SInv : Matrix l l R)
    (hW₁ : W * WInv = 1) (hS₁ : (a - q * WInv * p) * SInv = 1) :
    fromBlocks W p q a * noncommBlockInv WInv p q SInv = 1 := by
  rw [noncommBlockInv_def, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · simp only [Matrix.mul_add, Matrix.mul_neg, ← Matrix.mul_assoc, hW₁, Matrix.one_mul,
      add_neg_cancel_right]
  · simp only [Matrix.mul_neg, ← Matrix.mul_assoc, hW₁, Matrix.one_mul, neg_add_cancel]
  · trans q * WInv - ((a - q * WInv * p) * SInv) * (q * WInv)
    · rw [Matrix.sub_mul, Matrix.sub_mul]
      simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg,
        neg_add_rev, neg_neg]
      abel
    · rw [hS₁, Matrix.one_mul, sub_self]
  · trans (a - q * WInv * p) * SInv
    · rw [Matrix.sub_mul]; simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
    · exact hS₁

/-- Left block-inverse identity for `Matrix.noncommBlockInv` over an arbitrary ring `R`. -/
theorem noncommBlockInv_mul_fromBlocks [DecidableEq k] [DecidableEq l]
    (W WInv : Matrix k k R) (p : Matrix k l R) (q : Matrix l k R) (a SInv : Matrix l l R)
    (hW₂ : WInv * W = 1) (hS₂ : SInv * (a - q * WInv * p) = 1) :
    noncommBlockInv WInv p q SInv * fromBlocks W p q a = 1 := by
  rw [noncommBlockInv_def, fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, hW₂, Matrix.mul_one,
      add_neg_cancel_right]
  · trans WInv * p - WInv * p * (SInv * (a - q * WInv * p))
    · rw [Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg,
        neg_add_rev, neg_neg]
      abel
    · rw [hS₂, Matrix.mul_one, sub_self]
  · simp only [Matrix.neg_mul, Matrix.mul_assoc, hW₂, Matrix.mul_one, neg_add_cancel]
  · trans SInv * (a - q * WInv * p)
    · rw [Matrix.mul_sub]; simp only [Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
    · exact hS₂

/-- A `2 × 2` block matrix over an arbitrary ring `R` is a unit whenever its top-left block `W`
and its Schur complement `a - q * WInv * p` admit two-sided inverses. -/
theorem isUnit_fromBlocks_of_schur [DecidableEq k] [DecidableEq l]
    (W WInv : Matrix k k R) (p : Matrix k l R) (q : Matrix l k R) (a SInv : Matrix l l R)
    (hW₁ : W * WInv = 1) (hW₂ : WInv * W = 1)
    (hS₁ : (a - q * WInv * p) * SInv = 1) (hS₂ : SInv * (a - q * WInv * p) = 1) :
    IsUnit (fromBlocks W p q a) :=
  ⟨⟨fromBlocks W p q a, noncommBlockInv WInv p q SInv,
    fromBlocks_mul_noncommBlockInv W WInv p q a SInv hW₁ hS₁,
    noncommBlockInv_mul_fromBlocks W WInv p q a SInv hW₂ hS₂⟩, rfl⟩

/-- `Ring.inverse` of a `2 × 2` block matrix over an arbitrary ring `R` equals
`Matrix.noncommBlockInv` whenever `W` and the Schur complement are two-sided invertible. -/
theorem ringInverse_fromBlocks_eq_noncommBlockInv [DecidableEq k] [DecidableEq l]
    (W WInv : Matrix k k R) (p : Matrix k l R) (q : Matrix l k R) (a SInv : Matrix l l R)
    (hW₁ : W * WInv = 1) (hW₂ : WInv * W = 1)
    (hS₁ : (a - q * WInv * p) * SInv = 1) (hS₂ : SInv * (a - q * WInv * p) = 1) :
    Ring.inverse (fromBlocks W p q a) = noncommBlockInv WInv p q SInv :=
  Ring.inverse_unit
    ⟨fromBlocks W p q a, noncommBlockInv WInv p q SInv,
      fromBlocks_mul_noncommBlockInv W WInv p q a SInv hW₁ hS₁,
      noncommBlockInv_mul_fromBlocks W WInv p q a SInv hW₂ hS₂⟩

/-- Schur-bordered CUR increment identity over an arbitrary ring `R`, expressing
`fromCols C c * noncommBlockInv WInv p q SInv * fromRows R₀ r` as the prior CUR term
`C * WInv * R₀` plus the rank-update term `(c - C * WInv * p) * SInv * (r - q * WInv * R₀)`. -/
theorem fromCols_mul_noncommBlockInv_mul_fromRows
    (C : Matrix m k R) (c : Matrix m l R) (R₀ : Matrix k n R) (r : Matrix l n R)
    (WInv : Matrix k k R) (p : Matrix k l R) (q : Matrix l k R) (SInv : Matrix l l R) :
    fromCols C c * noncommBlockInv WInv p q SInv * fromRows R₀ r =
      C * WInv * R₀ + (c - C * WInv * p) * SInv * (r - q * WInv * R₀) := by
  rw [noncommBlockInv_def, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, sub_eq_add_neg, neg_add_rev, neg_neg]
  abel

end NoncommSchurBlock

/-! ### Rank-one pivot deflation (cross deflation) over a division ring -/

section PivotDeflate

variable {m n D : Type*} [DivisionRing D]

/-- Rank-one pivot (cross) deflation of `R : Matrix m n D` at pivot `(i, j)`:
`(R.pivotDeflate i j) a b = R a b - R a j * (R i j)⁻¹ * R i b`. -/
def pivotDeflate (R : Matrix m n D) (i : m) (j : n) : Matrix m n D :=
  of fun a b ↦ R a b - R a j * (R i j)⁻¹ * R i b

/-- Definitional expansion of `Matrix.pivotDeflate`. -/
theorem pivotDeflate_def (R : Matrix m n D) (i : m) (j : n) :
    R.pivotDeflate i j = of fun a b ↦ R a b - R a j * (R i j)⁻¹ * R i b := rfl

@[simp, grind =] theorem pivotDeflate_apply (R : Matrix m n D) (i : m) (j : n) (a : m) (b : n) :
    R.pivotDeflate i j a b = R a b - R a j * (R i j)⁻¹ * R i b := rfl

/-- Pivot deflation annihilates the pivot row `i` whenever `R i j ≠ 0`. -/
theorem pivotDeflate_apply_row_eq_zero {R : Matrix m n D} {i : m} {j : n}
    (h : R i j ≠ 0) (b : n) : R.pivotDeflate i j i b = 0 := by simp [mul_inv_cancel₀ h]

/-- Pivot deflation annihilates the pivot column `j` whenever `R i j ≠ 0`. -/
theorem pivotDeflate_apply_col_eq_zero {R : Matrix m n D} {i : m} {j : n}
    (h : R i j ≠ 0) (a : m) : R.pivotDeflate i j a j = 0 := by simp [mul_assoc, inv_mul_cancel₀ h]

/-- Left-projection factorization of `Matrix.pivotDeflate`:
`R.pivotDeflate i j = (1 - u eᵢᵀ) * R` where `u a = R a j * (R i j)⁻¹`. -/
theorem pivotDeflate_eq_mul [DecidableEq m] [Fintype m] (R : Matrix m n D) (i : m) (j : n) :
    R.pivotDeflate i j = (1 - of fun a b ↦ if b = i then R a j * (R i j)⁻¹ else 0) * R := by
  ext a b
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply, pivotDeflate_apply]
  congr 1; symm
  exact (Finset.sum_eq_single i (fun c _ hc ↦ by simp [hc]) (by simp)).trans (by simp)

/-- Right-projection factorization of `Matrix.pivotDeflate`:
`R.pivotDeflate i j = R * (1 - eⱼ vᵀ)` where `v b = (R i j)⁻¹ * R i b`. -/
theorem pivotDeflate_eq_mul_right [DecidableEq n] [Fintype n] (R : Matrix m n D) (i : m) (j : n) :
    R.pivotDeflate i j = R * (1 - of fun a b ↦ if a = j then (R i j)⁻¹ * R i b else 0) := by
  ext a b
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply, pivotDeflate_apply]
  congr 1; symm
  exact (Finset.sum_eq_single j (fun c _ hc ↦ by simp [hc]) (by simp)).trans (by simp [mul_assoc])

/-- Exact rank reduction under pivot deflation: if `R i j ≠ 0`, then
`(R.pivotDeflate i j).divRingRank + 1 = R.divRingRank`. -/
theorem divRingRank_pivotDeflate_add_one [Fintype n] {R : Matrix m n D} {i : m} {j : n}
    (h : R i j ≠ 0) : (R.pivotDeflate i j).divRingRank + 1 = R.divRingRank := by
  let R' := R.pivotDeflate i j
  let L : Submodule Dᵐᵒᵖ (m → D) := Submodule.span Dᵐᵒᵖ {R.col j}
  have hcol_rel : ∀ b : n, R'.col b = R.col b - MulOpposite.op ((R i j)⁻¹ * R i b) • R.col j :=
    fun b ↦ funext fun a ↦ by simp [R', mul_assoc]
  have hsup : R'.rightColSpace ⊔ L = R.rightColSpace := by
    apply le_antisymm
    · refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (R.col_mem_rightColSpace j)))
      rw [rightColSpace_eq_span_cols, Submodule.span_le]; rintro _ ⟨b, rfl⟩; rw [hcol_rel b]
      exact R.rightColSpace.sub_mem (R.col_mem_rightColSpace b)
        (R.rightColSpace.smul_mem _ (R.col_mem_rightColSpace j))
    · rw [rightColSpace_eq_span_cols, Submodule.span_le]; rintro _ ⟨b, rfl⟩
      rw [show R.col b = R'.col b + MulOpposite.op ((R i j)⁻¹ * R i b) • R.col j by
        rw [hcol_rel b, sub_add_cancel]]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (R'.col_mem_rightColSpace b))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  have hinf : R'.rightColSpace ⊓ L = ⊥ := by
    rw [eq_bot_iff]; rintro v ⟨hvR', hvL⟩; rw [Submodule.mem_bot]
    obtain ⟨x, rfl⟩ := (mem_rightColSpace_iff R' v).mp hvR'
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvL
    have hi0 : (R' *ᵥ x) i = 0 := by
      simp only [mulVec, dotProduct]
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [show R' i b = 0 from pivotDeflate_apply_row_eq_zero h b, zero_mul]
    have hic : R i j * MulOpposite.unop c = 0 := by
      simpa [col_apply] using (congrFun hc i).trans hi0
    have hc0 : c = 0 := MulOpposite.unop_injective
      (((mul_eq_zero.mp hic).resolve_left h).trans MulOpposite.unop_zero.symm)
    rw [← hc, hc0, zero_smul]
  have : Module.Finite Dᵐᵒᵖ R'.rightColSpace := finite_rightColSpace R'
  have : Module.Finite Dᵐᵒᵖ L := Module.Finite.span_of_finite Dᵐᵒᵖ (Set.finite_singleton _)
  have hcol_ne : R.col j ≠ 0 := fun h0 ↦ h (by simpa [col_apply] using congrFun h0 i)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq R'.rightColSpace L
  rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton hcol_ne] at hmod
  exact hmod.symm

/-- A matrix over a division ring with a nonzero entry has rank at least `1`. -/
theorem one_le_divRingRank_of_ne_zero [Fintype n] {R : Matrix m n D} {i : m} {j : n}
    (h : R i j ≠ 0) : 1 ≤ R.divRingRank := by have := divRingRank_pivotDeflate_add_one h; omega

/-- Pivot deflation at a nonzero entry decreases division-ring matrix rank by exactly `1`. -/
theorem divRingRank_pivotDeflate [Fintype n] {R : Matrix m n D} {i : m} {j : n}
    (h : R i j ≠ 0) : (R.pivotDeflate i j).divRingRank = R.divRingRank - 1 := by
  have := divRingRank_pivotDeflate_add_one h; omega

end PivotDeflate

/-! ### Non-vacuity and noncommutativity witnesses over the rational quaternions `ℍ[ℚ]` -/

section QuaternionWitnesses

private abbrev qI : ℍ[ℚ] := ⟨0, 1, 0, 0⟩

private abbrev qJ : ℍ[ℚ] := ⟨0, 0, 1, 0⟩

private abbrev qK : ℍ[ℚ] := ⟨0, 0, 0, 1⟩

/-- Concrete separation witness over `ℍ[ℚ]`: the `2 × 2` matrix `[[1, j], [i, -k]]` is invertible
with right column rank `2`, whereas its columns are left-linearly dependent so its left column
space has dimension `1`. -/
theorem exists_divRingRank_ne_leftColRank_quaternion :
    ∃ A : Matrix (Fin 2) (Fin 2) ℍ[ℚ],
      IsUnit A ∧ A.divRingRank = 2 ∧
      Module.finrank ℍ[ℚ] (Submodule.span ℍ[ℚ] (Set.range A.col)) = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℍ[ℚ] :=
    of fun r c ↦ match r, c with | 0, 0 => 1 | 0, 1 => qJ | 1, 0 => qI | 1, 1 => -qK
  have hcol1 : A.col 1 = qJ • A.col 0 := funext fun r ↦ by
    fin_cases r <;> (apply QuaternionAlgebra.ext <;> simp [A, qI, qJ, qK])
  have hcol0_ne : A.col 0 ≠ 0 := fun h0 ↦ by
    have hre := congrArg QuaternionAlgebra.re (congrFun h0 0); simp [A] at hre
  have hleft : Submodule.span ℍ[ℚ] (Set.range A.col) = Submodule.span ℍ[ℚ] {A.col 0} := by
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨0, rfl⟩)))
    rintro _ ⟨c, rfl⟩; fin_cases c
    · exact Submodule.subset_span rfl
    · change A.col 1 ∈ _; rw [hcol1]; exact Submodule.smul_mem _ qJ (Submodule.subset_span rfl)
  have hinj : Function.Injective A.rightMulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, rightMulVecLin_apply] at hx
    have h0 : x 0 + qJ * x 1 = 0 := by
      simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 0
    have h1 : qI * x 0 + (-qK) * x 1 = 0 := by
      simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 1
    have hx0 : x 0 = -(qJ * x 1) := eq_neg_of_add_eq_zero_left h0
    have h2 : (-(qI * qJ) + (-qK)) * x 1 = 0 := by
      rw [hx0] at h1; simpa only [mul_neg, mul_assoc, add_mul, neg_mul] using h1
    have hcoef_ne : -(qI * qJ) + (-qK) ≠ 0 := fun hc ↦ by
      have hk := congrArg QuaternionAlgebra.imK hc; simp [qI, qJ, qK] at hk
    have hx1 : x 1 = 0 := (mul_eq_zero.mp h2).resolve_left hcoef_ne
    have hx0' : x 0 = 0 := by rw [hx0, hx1, mul_zero, neg_zero]
    exact funext fun c ↦ by fin_cases c <;> assumption
  have hunit : IsUnit A := (isUnit_iff_injective_rightMulVecLin A).mpr hinj
  exact ⟨A, hunit, by simpa using (isUnit_iff_divRingRank_eq A).mp hunit,
    by rw [hleft, finrank_span_singleton hcol0_ne]⟩

/-- Noncommutativity witness for pivot deflation over `ℍ[ℚ]`: the correct middle-inverse scaling
`R 1 0 * (R 0 0)⁻¹ * R 0 1` differs from the wrong right-inverse scaling
`R 1 0 * R 0 1 * (R 0 0)⁻¹`, and pivot deflation strictly lowers rank from `2` to `1`. -/
theorem exists_pivotDeflate_scaling_order_ne_quaternion :
    ∃ R : Matrix (Fin 2) (Fin 2) ℍ[ℚ],
      R 0 0 ≠ 0 ∧ R 1 0 * (R 0 0)⁻¹ * R 0 1 ≠ R 1 0 * R 0 1 * (R 0 0)⁻¹ ∧
      R.divRingRank = 2 ∧ (R.pivotDeflate 0 0).divRingRank = 1 := by
  let R : Matrix (Fin 2) (Fin 2) ℍ[ℚ] :=
    of fun r c ↦ match r, c with | 0, 0 => qI | 0, 1 => qK | 1, 0 => qJ | 1, 1 => 0
  have h00 : R 0 0 ≠ 0 := fun h ↦ by
    have hi := congrArg QuaternionAlgebra.imI h; simp [R, qI] at hi
  have hqI_inv : qI⁻¹ = -qI := inv_eq_of_mul_eq_one_right (by apply QuaternionAlgebra.ext <;> simp)
  have hne : R 1 0 * (R 0 0)⁻¹ * R 0 1 ≠ R 1 0 * R 0 1 * (R 0 0)⁻¹ := fun h ↦ by
    have hre := congrArg QuaternionAlgebra.re h
    simp [R, hqI_inv, qI, qJ, qK] at hre; norm_num at hre
  have h11_ne : (R.pivotDeflate 0 0) 1 1 ≠ 0 := fun h ↦ by
    have hre := congrArg QuaternionAlgebra.re h; simp [R, hqI_inv, qI, qJ, qK] at hre
  have hdef_ge := one_le_divRingRank_of_ne_zero h11_ne
  have hred := divRingRank_pivotDeflate_add_one h00
  have hle : R.divRingRank ≤ 2 := by simpa using divRingRank_le_card_cols R
  exact ⟨R, h00, hne, by omega, by omega⟩

/-- Concrete noncommutative block Schur-complement inverse witness over `ℍ[ℚ]`. -/
theorem exists_noncommBlockInv_quaternion :
    ∃ (W WInv p q a SInv : Matrix (Fin 1) (Fin 1) ℍ[ℚ]),
      fromBlocks W p q a * noncommBlockInv WInv p q SInv = 1 ∧
      noncommBlockInv WInv p q SInv * fromBlocks W p q a = 1 := by
  let W : Matrix (Fin 1) (Fin 1) ℍ[ℚ] := 1
  let p : Matrix (Fin 1) (Fin 1) ℍ[ℚ] := of fun _ _ ↦ qJ
  let q : Matrix (Fin 1) (Fin 1) ℍ[ℚ] := of fun _ _ ↦ qI
  let a : Matrix (Fin 1) (Fin 1) ℍ[ℚ] := of fun _ _ ↦ -qK
  let sInvVal : ℍ[ℚ] := ⟨0, 0, 0, (1 : ℚ) / 2⟩
  let SInv : Matrix (Fin 1) (Fin 1) ℍ[ℚ] := of fun _ _ ↦ sInvVal
  have hS₁ : (a - q * W * p) * SInv = 1 := Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j
    apply QuaternionAlgebra.ext <;>
      simp [a, q, W, p, SInv, sInvVal, qI, qJ, qK, Matrix.mul_apply]; norm_num
  have hS₂ : SInv * (a - q * W * p) = 1 := Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j
    apply QuaternionAlgebra.ext <;>
      simp [a, q, W, p, SInv, sInvVal, qI, qJ, qK, Matrix.mul_apply]; norm_num
  exact ⟨W, W, p, q, a, SInv,
    fromBlocks_mul_noncommBlockInv W W p q a SInv (Matrix.one_mul 1) hS₁,
    noncommBlockInv_mul_fromBlocks W W p q a SInv (Matrix.one_mul 1) hS₂⟩

end QuaternionWitnesses

end Matrix
