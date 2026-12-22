module

public import PaperLib.LinearAlgebra.ColFiniteMatrix.Ring
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Fintype.Fin

/-!
# Row-Finite Infinite Matrices and Lower-Triangular Toeplitz Algebras

Associative unital ring and algebra structure on row-finite $(I \times I)$-matrices
`Matrix.RowFinite I R`, left sequence action on unrestricted families $I \to R$, the unital subring
of lower-triangular $(\mathbb{N} \times \mathbb{N})$-matrices with its leading $T \times T$
principal truncation homomorphism to `Matrix (Fin T) (Fin T) R`, infinite lower-triangular Toeplitz
matrices, the Ford–Savostyanov–Zamarashkin recursive inversion theorem over division rings, and
explicit difference and shift benchmarks.

## Main declarations

* `Matrix.RowFinite`, `Matrix.RowFinite.diagonal`, `Matrix.RowFinite.mul_val_apply_eq_sum`,
  `Matrix.RowFinite.mulVec`, `Matrix.RowFinite.mulVec_mul`.
* `Matrix.IsLowerTriangularNat`, `Matrix.RowFinite.lowerTriangularSubring`, `Matrix.truncFin`,
  `Matrix.RowFinite.lowerTriangularTruncRingHom`,
  `Matrix.RowFinite.truncFin_mul_eq_one_of_isLowerTriangularNat`.
* `Matrix.lowerToeplitzInf`, `Matrix.RowFinite.lowerToeplitz`, `Matrix.RowFinite.lowerToeplitz_mul`,
  `Matrix.RowFinite.commute_lowerToeplitz`.
* `Matrix.lowerToeplitzInvSeq`, `Matrix.RowFinite.lowerToeplitz_mul_invSeq`,
  `Matrix.RowFinite.invSeq_mul_lowerToeplitz`, `Matrix.RowFinite.isUnit_lowerToeplitz_iff`,
  `Matrix.RowFinite.eq_lowerToeplitz_invSeq_of_mul_eq_one`,
  `Matrix.RowFinite.eq_lowerToeplitz_invSeq_of_mul_eq_one_left`.
* `Matrix.geomDiffSeq`, `Matrix.RowFinite.lowerToeplitz_geomDiffSeq_mul`,
  `Matrix.RowFinite.mul_lowerToeplitz_geomDiffSeq`, `Matrix.lowerToeplitzInvSeq_geomDiffSeq`,
  `Matrix.RowFinite.lowerToeplitz_geomDiffSeq_one_sq_mul`,
  `Matrix.RowFinite.mul_lowerToeplitz_geomDiffSeq_one_sq`,
  `Matrix.RowFinite.not_isUnit_lowerToeplitz_single_one_rat`,
  `Matrix.not_isColFinite_lowerToeplitzInf_const_one`.

## References

* Mattia Zorzi, *A second-order generalization of TC and DC kernels*, arXiv:2109.09562 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace Matrix

/-- Carrier $M_{\mathrm{rf}}(I, R)$ of `(I × I)`-matrices over `R` having finitely many nonzero
entries in each row. -/
@[ext]
structure RowFinite (I : Type u) (R : Type v) [Zero R] : Type (max u v) where
  /-- The underlying `(I × I)`-matrix of a row-finite matrix. -/
  val : Matrix I I R
  /-- Each row of `val` has finitely many nonzero entries. -/
  isRowFinite : val.IsRowFinite

namespace RowFinite

section Zero

variable {I : Type u} {R : Type v} [Zero R]

/-- `RowFinite.val` is injective. -/
theorem val_injective : Function.Injective (RowFinite.val (I := I) (R := R)) :=
  fun _ _ ↦ RowFinite.ext

/-- Entrywise extensionality for row-finite matrices. -/
theorem ext_apply {A B : RowFinite I R} (h : ∀ i j : I, A.val i j = B.val i j) : A = B :=
  RowFinite.ext (Matrix.ext h)

/-- Zero row-finite matrix. -/
instance instZero : Zero (RowFinite I R) := ⟨⟨0, isRowFinite_zero⟩⟩

/-- Default `Inhabited` instance on `RowFinite I R` given by the zero matrix. -/
instance instInhabited : Inhabited (RowFinite I R) := ⟨0⟩

@[simp, grind =] theorem zero_val : (0 : RowFinite I R).val = 0 := rfl

theorem zero_val_apply (i j : I) : (0 : RowFinite I R).val i j = 0 := rfl

end Zero

section Ring

variable {I : Type u} {R : Type v} [Ring R]

/-- Entrywise addition of row-finite matrices. -/
instance instAdd : Add (RowFinite I R) :=
  ⟨fun A B ↦ ⟨A.val + B.val, A.isRowFinite.add B.isRowFinite⟩⟩

@[simp, grind =] theorem add_val (A B : RowFinite I R) : (A + B).val = A.val + B.val := rfl

theorem add_val_apply (A B : RowFinite I R) (i j : I) :
    (A + B).val i j = A.val i j + B.val i j := rfl

/-- Entrywise negation of a row-finite matrix. -/
instance instNeg : Neg (RowFinite I R) := ⟨fun A ↦ ⟨-A.val, A.isRowFinite.neg⟩⟩

@[simp, grind =] theorem neg_val (A : RowFinite I R) : (-A).val = -A.val := rfl

theorem neg_val_apply (A : RowFinite I R) (i j : I) : (-A).val i j = -A.val i j := rfl

/-- Entrywise subtraction of row-finite matrices. -/
instance instSub : Sub (RowFinite I R) :=
  ⟨fun A B ↦ ⟨A.val - B.val, A.isRowFinite.sub B.isRowFinite⟩⟩

@[simp, grind =] theorem sub_val (A B : RowFinite I R) : (A - B).val = A.val - B.val := rfl

theorem sub_val_apply (A B : RowFinite I R) (i j : I) :
    (A - B).val i j = A.val i j - B.val i j := rfl

/-- Natural-number scalar multiplication on row-finite matrices. -/
instance instSMulNat : SMul ℕ (RowFinite I R) :=
  ⟨fun n A ↦ ⟨n • A.val, fun i ↦ (A.isRowFinite i).subset fun _ hj h0 ↦ hj (by simp [h0])⟩⟩

@[simp, grind =] theorem nsmul_val (n : ℕ) (A : RowFinite I R) : (n • A).val = n • A.val := rfl

/-- Integer scalar multiplication on row-finite matrices. -/
instance instSMulInt : SMul ℤ (RowFinite I R) :=
  ⟨fun n A ↦ ⟨n • A.val, fun i ↦ (A.isRowFinite i).subset fun _ hj h0 ↦ hj (by simp [h0])⟩⟩

@[simp, grind =] theorem zsmul_val (n : ℤ) (A : RowFinite I R) : (n • A).val = n • A.val := rfl

/-- Left scalar multiplication by `R` on row-finite matrices. -/
instance instSMul : SMul R (RowFinite I R) :=
  ⟨fun r A ↦ ⟨r • A.val, fun i ↦ (A.isRowFinite i).subset fun _ hj h0 ↦ hj (by simp [h0])⟩⟩

@[simp, grind =] theorem smul_val (r : R) (A : RowFinite I R) : (r • A).val = r • A.val := rfl

theorem smul_val_apply (r : R) (A : RowFinite I R) (i j : I) :
    (r • A).val i j = r * A.val i j := rfl

/-- Abelian group structure on `RowFinite I R` under entrywise addition. -/
instance instAddCommGroup : AddCommGroup (RowFinite I R) :=
  val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Left `R`-module structure on `RowFinite I R`. -/
instance instModule : Module R (RowFinite I R) :=
  Function.Injective.module R ⟨⟨RowFinite.val, zero_val⟩, add_val⟩ val_injective smul_val

/-- Diagonal row-finite matrix associated to a diagonal entry family `d : I → R`. -/
noncomputable def diagonal (d : I → R) : RowFinite I R where
  val := Matrix.of fun i j ↦ @ite R (i = j) (Classical.propDecidable _) (d i) 0
  isRowFinite i := (Set.finite_singleton i).subset fun _ hj ↦ by
    rw [Set.mem_singleton_iff]; by_contra hij; exact hj (by simp [Matrix.of_apply, Ne.symm hij])

theorem diagonal_def (d : I → R) (i j : I) :
    (diagonal d).val i j = @ite R (i = j) (Classical.propDecidable _) (d i) 0 := rfl

@[simp] theorem diagonal_val_apply_same (d : I → R) (i : I) : (diagonal d).val i i = d i := by
  classical change (if i = i then d i else 0) = d i; simp

theorem diagonal_val_apply_ne (d : I → R) {i j : I} (h : i ≠ j) : (diagonal d).val i j = 0 := by
  classical change (if i = j then d i else 0) = 0; simp [h]

/-- Multiplicative identity in `RowFinite I R`, given by the diagonal matrix of ones. -/
noncomputable instance instOne : One (RowFinite I R) := ⟨diagonal fun _ ↦ 1⟩

theorem one_def : (1 : RowFinite I R) = diagonal fun _ ↦ 1 := rfl

@[simp] theorem one_val_apply_same (i : I) : (1 : RowFinite I R).val i i = 1 :=
  diagonal_val_apply_same _ i

theorem one_val_apply_ne {i j : I} (h : i ≠ j) : (1 : RowFinite I R).val i j = 0 :=
  diagonal_val_apply_ne _ h

/-- Row-finiteness is preserved under the matrix product $\sum_k A_{i, k} B_{k, j}$. -/
theorem mul_isRowFinite (A B : RowFinite I R) :
    (Matrix.of fun i j ↦ ∑ᶠ k : I, A.val i k * B.val k j).IsRowFinite := by
  classical
  intro i
  let S : Finset I := (A.isRowFinite i).toFinset
  let U : Finset I := S.biUnion fun k ↦ (B.isRowFinite k).toFinset
  refine U.finite_toSet.subset fun j hj ↦ ?_
  rw [Finset.mem_coe]
  by_contra hjU
  apply hj; rw [Matrix.of_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  by_cases hkS : k ∈ S
  · have hbkj : B.val k j = 0 := by
      by_contra hne
      exact hjU (Finset.mem_biUnion.mpr ⟨k, hkS, (B.isRowFinite k).mem_toFinset.mpr hne⟩)
    simp [hbkj]
  · have haik : A.val i k = 0 := by
      by_contra hne; exact hkS ((A.isRowFinite i).mem_toFinset.mpr hne)
    simp [haik]

/-- Matrix multiplication on `RowFinite I R` defined by
$(A B)_{i, j} = \sum_k A_{i, k} B_{k, j}$. -/
noncomputable instance instMul : Mul (RowFinite I R) :=
  ⟨fun A B ↦ ⟨Matrix.of fun i j ↦ ∑ᶠ k : I, A.val i k * B.val k j, mul_isRowFinite A B⟩⟩

@[simp, grind =] theorem mul_val_apply (A B : RowFinite I R) (i j : I) :
    (A * B).val i j = ∑ᶠ k : I, A.val i k * B.val k j := rfl

/-- Evaluation of the row-finite matrix product $(A B)_{i, j}$ over any `Finset` containing the
row support $\{k \mid A_{i, k} \neq 0\}$. -/
theorem mul_val_apply_eq_sum (A B : RowFinite I R) (i j : I) {s : Finset I}
    (hs : ∀ k : I, A.val i k ≠ 0 → k ∈ s) :
    (A * B).val i j = ∑ k ∈ s, A.val i k * B.val k j := by
  rw [mul_val_apply, finsum_eq_sum_of_support_subset]
  exact fun k hk ↦ hs k fun h0 ↦ hk (by simp [h0])

private theorem add_row_supp_subset (A B : RowFinite I R) (i : I) {S : Finset I}
    (hA : ∀ k : I, A.val i k ≠ 0 → k ∈ S) (hB : ∀ k : I, B.val i k ≠ 0 → k ∈ S) :
    ∀ k : I, (A + B).val i k ≠ 0 → k ∈ S := fun k hk ↦ by
  by_contra hkS
  have ha0 : A.val i k = 0 := by by_contra hne; exact hkS (hA k hne)
  have hb0 : B.val i k = 0 := by by_contra hne; exact hkS (hB k hne)
  exact hk (by simp [ha0, hb0])

private theorem mul_val_ne_zero_mem_biUnion [DecidableEq I] (A B : RowFinite I R) (i m : I)
    {S : Finset I} (hS : ∀ k : I, A.val i k ≠ 0 → k ∈ S)
    {T : I → Finset I} (hT : ∀ k m : I, B.val k m ≠ 0 → m ∈ T k)
    (hm : (A * B).val i m ≠ 0) :
    m ∈ S.biUnion T := by
  by_contra hmU
  apply hm
  rw [mul_val_apply_eq_sum A B i m hS]
  refine Finset.sum_eq_zero fun k hkS ↦ ?_
  have hbkm : B.val k m = 0 := by
    by_contra hne
    exact hmU (Finset.mem_biUnion.mpr ⟨k, hkS, hT k m hne⟩)
  simp [hbkm]

/-- Associative unital ring structure on row-finite matrices $M_{\mathrm{rf}}(I, R)$. -/
noncomputable instance instRing : Ring (RowFinite I R) where
  __ := instAddCommGroup
  one := 1
  mul := (· * ·)
  zero_mul B := ext_apply fun _ _ ↦ by simp
  mul_zero A := ext_apply fun _ _ ↦ by simp
  mul_assoc A B C := by
    classical
    refine ext_apply fun i l ↦ ?_
    let S : Finset I := (A.isRowFinite i).toFinset
    let T : I → Finset I := fun k ↦ (B.isRowFinite k).toFinset
    let U : Finset I := S.biUnion T
    have hS : ∀ k : I, A.val i k ≠ 0 → k ∈ S := fun _ hk ↦ (A.isRowFinite i).mem_toFinset.mpr hk
    have hT : ∀ k m : I, B.val k m ≠ 0 → m ∈ T k := fun k _ h ↦
      (B.isRowFinite k).mem_toFinset.mpr h
    have hAB : ∀ m : I, (A * B).val i m ≠ 0 → m ∈ U := fun _ hm ↦
      mul_val_ne_zero_mem_biUnion A B i _ hS hT hm
    rw [mul_val_apply_eq_sum (A * B) C i l hAB, mul_val_apply_eq_sum A (B * C) i l hS]
    have hL : ∑ m ∈ U, (A * B).val i m * C.val m l =
        ∑ m ∈ U, ∑ k ∈ S, A.val i k * B.val k m * C.val m l :=
      Finset.sum_congr rfl fun m _ ↦ by rw [mul_val_apply_eq_sum A B i m hS, Finset.sum_mul]
    have hR : ∑ k ∈ S, A.val i k * (B * C).val k l =
        ∑ k ∈ S, ∑ m ∈ U, A.val i k * (B.val k m * C.val m l) :=
      Finset.sum_congr rfl fun k hkS ↦ by
        rw [mul_val_apply_eq_sum B C k l (fun m hm ↦
          Finset.mem_biUnion.mpr ⟨k, hkS, hT k m hm⟩), Finset.mul_sum]
    rw [hL, hR, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  one_mul B := ext_apply fun i j ↦ by
    rw [mul_val_apply]
    calc
      (∑ᶠ k : I, (1 : RowFinite I R).val i k * B.val k j) =
          (1 : RowFinite I R).val i i * B.val i j :=
        finsum_eq_single _ i fun k hki ↦ by rw [one_val_apply_ne (Ne.symm hki), zero_mul]
      _ = B.val i j := by rw [one_val_apply_same, one_mul]
  mul_one A := ext_apply fun i j ↦ by
    rw [mul_val_apply]
    calc
      (∑ᶠ k : I, A.val i k * (1 : RowFinite I R).val k j) =
          A.val i j * (1 : RowFinite I R).val j j :=
        finsum_eq_single _ j fun k hkj ↦ by rw [one_val_apply_ne hkj, mul_zero]
      _ = A.val i j := by rw [one_val_apply_same, mul_one]
  left_distrib A B C := by
    classical
    refine ext_apply fun i j ↦ ?_
    let S : Finset I := (A.isRowFinite i).toFinset
    have hS : ∀ k : I, A.val i k ≠ 0 → k ∈ S := fun _ hk ↦ (A.isRowFinite i).mem_toFinset.mpr hk
    rw [mul_val_apply_eq_sum A (B + C) i j hS, add_val_apply, mul_val_apply_eq_sum A B i j hS,
      mul_val_apply_eq_sum A C i j hS, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ mul_add (A.val i k) (B.val k j) (C.val k j)
  right_distrib A B C := by
    classical
    refine ext_apply fun i j ↦ ?_
    let S : Finset I := (A.isRowFinite i).toFinset ∪ (B.isRowFinite i).toFinset
    have hA : ∀ k : I, A.val i k ≠ 0 → k ∈ S := fun _ hk ↦
      Finset.mem_union_left _ ((A.isRowFinite i).mem_toFinset.mpr hk)
    have hB : ∀ k : I, B.val i k ≠ 0 → k ∈ S := fun _ hk ↦
      Finset.mem_union_right _ ((B.isRowFinite i).mem_toFinset.mpr hk)
    rw [mul_val_apply_eq_sum (A + B) C i j (add_row_supp_subset A B i hA hB), add_val_apply,
      mul_val_apply_eq_sum A C i j hA, mul_val_apply_eq_sum B C i j hB, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ add_mul (A.val i k) (B.val i k) (C.val k j)

/-- Left linear action of a row-finite matrix `A : RowFinite I R` on an arbitrary family
`x : I → R`, defined by $(A x)_i = \sum_k A_{i, k} x_k$. -/
noncomputable def mulVec (A : RowFinite I R) (x : I → R) : I → R :=
  fun i ↦ ∑ᶠ k : I, A.val i k * x k

theorem mulVec_def (A : RowFinite I R) (x : I → R) :
    A.mulVec x = fun i ↦ ∑ᶠ k : I, A.val i k * x k := rfl

@[simp, grind =]
theorem mulVec_apply (A : RowFinite I R) (x : I → R) (i : I) :
    A.mulVec x i = ∑ᶠ k : I, A.val i k * x k := rfl

/-- Evaluation of `(A.mulVec x) i` over any `Finset` containing `{k | A.val i k ≠ 0}`. -/
theorem mulVec_apply_eq_sum (A : RowFinite I R) (x : I → R) (i : I) {s : Finset I}
    (hs : ∀ k : I, A.val i k ≠ 0 → k ∈ s) :
    A.mulVec x i = ∑ k ∈ s, A.val i k * x k := by
  rw [mulVec_apply, finsum_eq_sum_of_support_subset]
  exact fun k hk ↦ hs k fun h0 ↦ hk (by simp [h0])

@[simp]
theorem mulVec_zero (x : I → R) : (0 : RowFinite I R).mulVec x = 0 := by ext i; simp

/-- The identity row-finite matrix acts as the identity on `I → R`. -/
@[simp]
theorem mulVec_one (x : I → R) : (1 : RowFinite I R).mulVec x = x := by
  ext i
  rw [mulVec_apply]
  calc
    (∑ᶠ k : I, (1 : RowFinite I R).val i k * x k) = (1 : RowFinite I R).val i i * x i :=
      finsum_eq_single _ i fun k hki ↦ by rw [one_val_apply_ne (Ne.symm hki), zero_mul]
    _ = x i := by rw [one_val_apply_same, one_mul]

/-- Addition of row-finite matrices distributes over sequence evaluation. -/
@[simp]
theorem mulVec_add (A B : RowFinite I R) (x : I → R) :
    (A + B).mulVec x = A.mulVec x + B.mulVec x := by
  classical
  ext i
  let S : Finset I := (A.isRowFinite i).toFinset ∪ (B.isRowFinite i).toFinset
  have hA : ∀ k : I, A.val i k ≠ 0 → k ∈ S := fun _ hk ↦
    Finset.mem_union_left _ ((A.isRowFinite i).mem_toFinset.mpr hk)
  have hB : ∀ k : I, B.val i k ≠ 0 → k ∈ S := fun _ hk ↦
    Finset.mem_union_right _ ((B.isRowFinite i).mem_toFinset.mpr hk)
  rw [Pi.add_apply, mulVec_apply_eq_sum (A + B) x i (add_row_supp_subset A B i hA hB),
    mulVec_apply_eq_sum A x i hA, mulVec_apply_eq_sum B x i hB, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ add_mul (A.val i k) (B.val i k) (x k)

/-- Matrix multiplication in `RowFinite I R` corresponds to composition of `mulVec` actions on
`I → R`. -/
@[simp]
theorem mulVec_mul (A B : RowFinite I R) (x : I → R) :
    (A * B).mulVec x = A.mulVec (B.mulVec x) := by
  classical
  ext i
  let S : Finset I := (A.isRowFinite i).toFinset
  let T : I → Finset I := fun k ↦ (B.isRowFinite k).toFinset
  let U : Finset I := S.biUnion T
  have hS : ∀ k : I, A.val i k ≠ 0 → k ∈ S := fun _ hk ↦ (A.isRowFinite i).mem_toFinset.mpr hk
  have hT : ∀ k m : I, B.val k m ≠ 0 → m ∈ T k := fun k _ h ↦
    (B.isRowFinite k).mem_toFinset.mpr h
  have hAB : ∀ m : I, (A * B).val i m ≠ 0 → m ∈ U := fun _ hm ↦
    mul_val_ne_zero_mem_biUnion A B i _ hS hT hm
  rw [mulVec_apply_eq_sum (A * B) x i hAB, mulVec_apply_eq_sum A (B.mulVec x) i hS]
  have hL : ∑ m ∈ U, (A * B).val i m * x m =
      ∑ m ∈ U, ∑ k ∈ S, A.val i k * B.val k m * x m :=
    Finset.sum_congr rfl fun m _ ↦ by rw [mul_val_apply_eq_sum A B i m hS, Finset.sum_mul]
  have hR : ∑ k ∈ S, A.val i k * B.mulVec x k =
      ∑ k ∈ S, ∑ m ∈ U, A.val i k * (B.val k m * x m) :=
    Finset.sum_congr rfl fun k hkS ↦ by
      rw [mulVec_apply_eq_sum B x k (fun m hm ↦
        Finset.mem_biUnion.mpr ⟨k, hkS, hT k m hm⟩), Finset.mul_sum]
  rw [hL, hR, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

end Ring

section Algebra

variable {I : Type u} {R : Type v} [CommRing R]

/-- Unital `R`-algebra structure on `RowFinite I R` over a commutative ring `R`. -/
noncomputable instance instAlgebra : Algebra R (RowFinite I R) :=
  Algebra.ofModule
    (fun r A B ↦ by
      classical
      refine ext_apply fun i j ↦ ?_
      let S : Finset I := (A.isRowFinite i).toFinset
      have hA : ∀ k : I, A.val i k ≠ 0 → k ∈ S := fun _ hk ↦
        (A.isRowFinite i).mem_toFinset.mpr hk
      have hrA : ∀ k : I, (r • A).val i k ≠ 0 → k ∈ S := fun k hk ↦
        hA k fun h0 ↦ hk (by simp [h0])
      rw [mul_val_apply_eq_sum (r • A) B i j hrA, smul_val_apply,
        mul_val_apply_eq_sum A B i j hA, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ mul_assoc r (A.val i k) (B.val k j))
    (fun r A B ↦ by
      classical
      refine ext_apply fun i j ↦ ?_
      let S : Finset I := (A.isRowFinite i).toFinset
      have hA : ∀ k : I, A.val i k ≠ 0 → k ∈ S := fun _ hk ↦
        (A.isRowFinite i).mem_toFinset.mpr hk
      rw [mul_val_apply_eq_sum A (r • B) i j hA, smul_val_apply,
        mul_val_apply_eq_sum A B i j hA, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ mul_left_comm (A.val i k) r (B.val k j))

/-- The scalar `algebraMap` into `RowFinite I R` sends `r` to the constant diagonal matrix. -/
theorem algebraMap_eq_diagonal (r : R) :
    algebraMap R (RowFinite I R) r = diagonal fun _ ↦ r := by
  classical
  refine ext_apply fun i j ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_val_apply, diagonal_def]
  by_cases hij : i = j
  · subst hij; simp
  · simp [one_val_apply_ne hij, hij]

end Algebra

end RowFinite

section LowerTriangular

/-- Predicate characterizing lower-triangular `(ℕ × ℕ)`-matrices: $A_{i, j} = 0$ for $i < j$. -/
def IsLowerTriangularNat {R : Type v} [Zero R] (A : Matrix ℕ ℕ R) : Prop :=
  ∀ i j : ℕ, i < j → A i j = 0

theorem isLowerTriangularNat_def {R : Type v} [Zero R] (A : Matrix ℕ ℕ R) :
    A.IsLowerTriangularNat = ∀ i j : ℕ, i < j → A i j = 0 := rfl

@[simp, grind =]
theorem isLowerTriangularNat_iff {R : Type v} [Zero R] {A : Matrix ℕ ℕ R} :
    A.IsLowerTriangularNat ↔ ∀ i j : ℕ, i < j → A i j = 0 := Iff.rfl

/-- Every lower-triangular `(ℕ × ℕ)`-matrix is row-finite, since row `i` is supported in
`{0, ..., i}`. -/
theorem IsLowerTriangularNat.isRowFinite {R : Type v} [Zero R] {A : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangularNat) : A.IsRowFinite := by
  intro i
  refine (Finset.range (i + 1)).finite_toSet.subset fun j hj ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hle
  exact hj (hA i j (Nat.lt_of_succ_le (Nat.not_lt.mp hle)))

theorem isLowerTriangularNat_zero {R : Type v} [Zero R] :
    (0 : Matrix ℕ ℕ R).IsLowerTriangularNat := fun _ _ _ ↦ rfl

theorem isLowerTriangularNat_one {R : Type v} [Zero R] [One R] :
    (1 : Matrix ℕ ℕ R).IsLowerTriangularNat := fun _ _ hij ↦ Matrix.one_apply_ne hij.ne

theorem IsLowerTriangularNat.add {R : Type v} [AddZeroClass R] {A B : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangularNat) (hB : B.IsLowerTriangularNat) :
    (A + B).IsLowerTriangularNat := fun i j hij ↦ by simp [hA i j hij, hB i j hij]

theorem IsLowerTriangularNat.neg {R : Type v} [Ring R] {A : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangularNat) : (-A).IsLowerTriangularNat := fun i j hij ↦ by simp [hA i j hij]

theorem IsLowerTriangularNat.sub {R : Type v} [Ring R] {A B : Matrix ℕ ℕ R}
    (hA : A.IsLowerTriangularNat) (hB : B.IsLowerTriangularNat) :
    (A - B).IsLowerTriangularNat := fun i j hij ↦ by simp [hA i j hij, hB i j hij]

/-- Leading `T × T` principal submatrix truncation $\tau_T : M_{\mathbb{N}}(R) \to M_T(R)$. -/
def truncFin {R : Type v} (T : ℕ) (A : Matrix ℕ ℕ R) : Matrix (Fin T) (Fin T) R :=
  Matrix.of fun i j : Fin T ↦ A i j

theorem truncFin_def {R : Type v} (T : ℕ) (A : Matrix ℕ ℕ R) :
    truncFin T A = Matrix.of fun i j : Fin T ↦ A i j := rfl

@[simp, grind =] theorem truncFin_apply {R : Type v} (T : ℕ) (A : Matrix ℕ ℕ R) (i j : Fin T) :
    truncFin T A i j = A i j := rfl

@[simp] theorem truncFin_zero {R : Type v} [Zero R] (T : ℕ) :
    truncFin T (0 : Matrix ℕ ℕ R) = 0 := rfl

@[simp] theorem truncFin_add {R : Type v} [Add R] (T : ℕ) (A B : Matrix ℕ ℕ R) :
    truncFin T (A + B) = truncFin T A + truncFin T B := rfl

@[simp] theorem truncFin_neg {R : Type v} [Neg R] (T : ℕ) (A : Matrix ℕ ℕ R) :
    truncFin T (-A) = -truncFin T A := rfl

@[simp] theorem truncFin_sub {R : Type v} [Sub R] (T : ℕ) (A B : Matrix ℕ ℕ R) :
    truncFin T (A - B) = truncFin T A - truncFin T B := rfl

@[simp] theorem truncFin_one {R : Type v} [Zero R] [One R] (T : ℕ) :
    truncFin T (1 : Matrix ℕ ℕ R) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Fin.val_ne_of_ne hij)]

namespace RowFinite

section SubringAndTrunc

variable {R : Type v} [Ring R]

/-- The identity in `RowFinite ℕ R` is lower-triangular. -/
theorem isLowerTriangularNat_one : (1 : RowFinite ℕ R).val.IsLowerTriangularNat :=
  fun _ _ hij ↦ one_val_apply_ne hij.ne

/-- Every diagonal matrix in `RowFinite ℕ R` is lower-triangular. -/
theorem isLowerTriangularNat_diagonal (d : ℕ → R) : (diagonal d).val.IsLowerTriangularNat :=
  fun _ _ hij ↦ diagonal_val_apply_ne d hij.ne

/-- Product of two lower-triangular matrices in `RowFinite ℕ R` is lower-triangular. -/
theorem isLowerTriangularNat_mul {A B : RowFinite ℕ R}
    (hA : A.val.IsLowerTriangularNat) (hB : B.val.IsLowerTriangularNat) :
    (A * B).val.IsLowerTriangularNat := by
  intro i j hij
  rw [mul_val_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  rcases lt_or_ge i k with hik | hki
  · simp [hA i k hik]
  · simp [hB k j (lt_of_le_of_lt hki hij)]

/-- Nonnegative powers of a lower-triangular matrix in `RowFinite ℕ R` are lower-triangular. -/
theorem isLowerTriangularNat_pow {A : RowFinite ℕ R}
    (hA : A.val.IsLowerTriangularNat) (n : ℕ) : (A ^ n).val.IsLowerTriangularNat := by
  induction n with
  | zero => simpa using isLowerTriangularNat_one
  | succ _ ih => simpa [pow_succ] using isLowerTriangularNat_mul ih hA

/-- For a lower-triangular `A : RowFinite ℕ R`, the `(i, j)`-entry of `A * B` reduces to the finite
sum over `Finset.range (i + 1)`. -/
theorem mul_val_apply_of_isLowerTriangularNat {A : RowFinite ℕ R} (B : RowFinite ℕ R)
    (hA : A.val.IsLowerTriangularNat) (i j : ℕ) :
    (A * B).val i j = ∑ k ∈ Finset.range (i + 1), A.val i k * B.val k j :=
  mul_val_apply_eq_sum A B i j fun k hk ↦ Finset.mem_range.mpr <| by
    by_contra hle; exact hk (hA i k (Nat.lt_of_succ_le (Nat.not_lt.mp hle)))

variable (R) in
/-- The unital subring $M_{\mathrm{lt}}(\mathbb{N}, R) \le M_{\mathrm{rf}}(\mathbb{N}, R)$ of
lower-triangular infinite matrices. -/
noncomputable def lowerTriangularSubring : Subring (RowFinite ℕ R) where
  carrier := {A : RowFinite ℕ R | A.val.IsLowerTriangularNat}
  mul_mem' hA hB := isLowerTriangularNat_mul hA hB
  one_mem' := isLowerTriangularNat_one
  add_mem' hA hB := hA.add hB
  zero_mem' := isLowerTriangularNat_zero
  neg_mem' hA := hA.neg

theorem lowerTriangularSubring_def :
    (lowerTriangularSubring R : Set (RowFinite ℕ R)) =
      {A : RowFinite ℕ R | A.val.IsLowerTriangularNat} := rfl

@[simp, grind =] theorem mem_lowerTriangularSubring_iff {A : RowFinite ℕ R} :
    A ∈ lowerTriangularSubring R ↔ A.val.IsLowerTriangularNat := Iff.rfl

/-- Leading `T × T` truncation sends `(1 : RowFinite ℕ R)` to `1 : Matrix (Fin T) (Fin T) R`. -/
@[simp] theorem truncFin_one_val (T : ℕ) : truncFin T (1 : RowFinite ℕ R).val = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [one_val_apply_ne (Fin.val_ne_of_ne hij), Matrix.one_apply_ne hij]

/-- Leading `T × T` truncation preserves matrix multiplication whenever the left factor is
lower-triangular. -/
theorem truncFin_mul_of_isLowerTriangularNat {A : RowFinite ℕ R} (B : RowFinite ℕ R) (T : ℕ)
    (hA : A.val.IsLowerTriangularNat) :
    truncFin T (A * B).val = truncFin T A.val * truncFin T B.val := by
  ext i j
  have hsupp : ∀ k : ℕ, A.val i k ≠ 0 → k ∈ Finset.range T := fun k hk ↦
    Finset.mem_range.mpr <| by
      by_contra hge; exact hk (hA i k (lt_of_lt_of_le i.isLt (Nat.not_lt.mp hge)))
  rw [truncFin_apply, Matrix.mul_apply, mul_val_apply_eq_sum A B i j hsupp,
    ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Leading `T × T` truncation preserves nonnegative powers of lower-triangular row-finite
matrices. -/
theorem truncFin_pow_of_isLowerTriangularNat {A : RowFinite ℕ R} (T : ℕ)
    (hA : A.val.IsLowerTriangularNat) (n : ℕ) :
    truncFin T (A ^ n).val = truncFin T A.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, truncFin_mul_of_isLowerTriangularNat A T (isLowerTriangularNat_pow hA n), ih,
      pow_succ]

variable (R) in
/-- Leading `T × T` principal truncation packaged as a unital ring homomorphism from the
lower-triangular subring $M_{\mathrm{lt}}(\mathbb{N}, R)$ to $M_T(R)$. -/
noncomputable def lowerTriangularTruncRingHom (T : ℕ) :
    lowerTriangularSubring R →+* Matrix (Fin T) (Fin T) R where
  toFun A := truncFin T A.val.val
  map_one' := truncFin_one_val T
  map_mul' A B := truncFin_mul_of_isLowerTriangularNat B.val T A.property
  map_zero' := rfl
  map_add' _ _ := rfl

theorem lowerTriangularTruncRingHom_def (T : ℕ) (A : lowerTriangularSubring R) :
    lowerTriangularTruncRingHom R T A = truncFin T A.val.val := rfl

@[simp, grind =] theorem lowerTriangularTruncRingHom_apply (T : ℕ) (A : lowerTriangularSubring R) :
    lowerTriangularTruncRingHom R T A = truncFin T A.val.val := rfl

/-- If two lower-triangular matrices `A, B : RowFinite ℕ R` are mutual inverses, then their leading
`T × T` truncations are mutual inverses in `Matrix (Fin T) (Fin T) R` for every `T : ℕ`. -/
theorem truncFin_mul_eq_one_of_isLowerTriangularNat {A B : RowFinite ℕ R} (T : ℕ)
    (hA : A.val.IsLowerTriangularNat) (hB : B.val.IsLowerTriangularNat)
    (hAB : A * B = 1) (hBA : B * A = 1) :
    truncFin T A.val * truncFin T B.val = 1 ∧ truncFin T B.val * truncFin T A.val = 1 :=
  ⟨by rw [← truncFin_mul_of_isLowerTriangularNat B T hA, hAB, truncFin_one_val],
    by rw [← truncFin_mul_of_isLowerTriangularNat A T hB, hBA, truncFin_one_val]⟩

end SubringAndTrunc

end RowFinite

end LowerTriangular

section LowerToeplitz

/-- Infinite lower-triangular Toeplitz matrix $\mathrm{Tpl}(a)$ on `ℕ × ℕ` associated to a sequence
`a : ℕ → R`, with entry `a (i - j)` for `j ≤ i` and `0` for `i < j`. -/
def lowerToeplitzInf {R : Type v} [Zero R] (a : ℕ → R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ if j ≤ i then a (i - j) else 0

theorem lowerToeplitzInf_def {R : Type v} [Zero R] (a : ℕ → R) :
    lowerToeplitzInf a = Matrix.of fun i j ↦ if j ≤ i then a (i - j) else 0 := rfl

@[simp, grind =] theorem lowerToeplitzInf_apply {R : Type v} [Zero R] (a : ℕ → R) (i j : ℕ) :
    lowerToeplitzInf a i j = if j ≤ i then a (i - j) else 0 := rfl

/-- On and below the main diagonal (`j ≤ i`), `lowerToeplitzInf a i j = a (i - j)`. -/
theorem lowerToeplitzInf_apply_of_le {R : Type v} [Zero R] (a : ℕ → R) {i j : ℕ} (h : j ≤ i) :
    lowerToeplitzInf a i j = a (i - j) := by simp [h]

/-- Strictly above the main diagonal (`i < j`), `lowerToeplitzInf a i j = 0`. -/
theorem lowerToeplitzInf_apply_of_lt {R : Type v} [Zero R] (a : ℕ → R) {i j : ℕ} (h : i < j) :
    lowerToeplitzInf a i j = 0 := by simp [Nat.not_le_of_lt h]

/-- `lowerToeplitzInf a` is lower-triangular. -/
theorem isLowerTriangularNat_lowerToeplitzInf {R : Type v} [Zero R] (a : ℕ → R) :
    (lowerToeplitzInf a).IsLowerTriangularNat := fun _ _ h ↦ lowerToeplitzInf_apply_of_lt a h

/-- `lowerToeplitzInf a` is row-finite. -/
theorem isRowFinite_lowerToeplitzInf {R : Type v} [Zero R] (a : ℕ → R) :
    (lowerToeplitzInf a).IsRowFinite := (isLowerTriangularNat_lowerToeplitzInf a).isRowFinite

/-- Forming the infinite lower-triangular Toeplitz matrix is injective in the symbol sequence. -/
theorem lowerToeplitzInf_injective {R : Type v} [Zero R] :
    Function.Injective (lowerToeplitzInf (R := R)) := fun _ _ hab ↦
  funext fun k ↦ by simpa using congrFun (congrFun hab k) 0

namespace RowFinite

section ToeplitzRing

variable {R : Type v} [Ring R]

/-- Infinite lower-triangular Toeplitz matrix $\mathrm{Tpl}(a)$ packaged as an element of
`RowFinite ℕ R`. -/
def lowerToeplitz (a : ℕ → R) : RowFinite ℕ R :=
  ⟨lowerToeplitzInf a, isRowFinite_lowerToeplitzInf a⟩

theorem lowerToeplitz_def (a : ℕ → R) :
    lowerToeplitz a = ⟨lowerToeplitzInf a, isRowFinite_lowerToeplitzInf a⟩ := rfl

@[simp, grind =] theorem lowerToeplitz_val (a : ℕ → R) :
    (lowerToeplitz a).val = lowerToeplitzInf a := rfl

/-- `RowFinite.lowerToeplitz` is injective in the symbol sequence `a : ℕ → R`. -/
theorem lowerToeplitz_injective : Function.Injective (lowerToeplitz (R := R)) :=
  fun _ _ hab ↦ lowerToeplitzInf_injective (congrArg RowFinite.val hab)

/-- Every lower-triangular Toeplitz matrix belongs to `lowerTriangularSubring R`. -/
theorem lowerToeplitz_mem_lowerTriangularSubring (a : ℕ → R) :
    lowerToeplitz a ∈ lowerTriangularSubring R := isLowerTriangularNat_lowerToeplitzInf a

@[simp] theorem lowerToeplitz_zero : lowerToeplitz (0 : ℕ → R) = 0 :=
  ext_apply fun _ _ ↦ by simp

/-- The unit impulse sequence `Pi.single 0 1` maps under `lowerToeplitz` to the identity matrix. -/
@[simp] theorem lowerToeplitz_one : lowerToeplitz (Pi.single 0 (1 : R)) = 1 := by
  refine ext_apply fun i j ↦ ?_
  rw [lowerToeplitz_val, lowerToeplitzInf_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [one_val_apply_ne hij]
    split_ifs with hle
    · exact Pi.single_eq_of_ne (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle (Ne.symm hij))) 1
    · rfl

/-- `lowerToeplitz` preserves pointwise addition of sequences. -/
theorem lowerToeplitz_add (a b : ℕ → R) :
    lowerToeplitz (a + b) = lowerToeplitz a + lowerToeplitz b := by
  refine ext_apply fun i j ↦ ?_
  rw [add_val_apply]; simp only [lowerToeplitz_val, lowerToeplitzInf_apply]; split_ifs <;> simp

/-- `lowerToeplitz` commutes with negation of sequences. -/
theorem lowerToeplitz_neg (a : ℕ → R) : lowerToeplitz (-a) = -lowerToeplitz a := by
  refine ext_apply fun i j ↦ ?_
  rw [neg_val_apply]; simp only [lowerToeplitz_val, lowerToeplitzInf_apply]; split_ifs <;> simp

/-- `lowerToeplitz` preserves pointwise subtraction of sequences. -/
theorem lowerToeplitz_sub (a b : ℕ → R) :
    lowerToeplitz (a - b) = lowerToeplitz a - lowerToeplitz b := by
  rw [sub_eq_add_neg, lowerToeplitz_add, lowerToeplitz_neg, ← sub_eq_add_neg]

/-- `lowerToeplitz` commutes with left scalar multiplication by `R`. -/
theorem lowerToeplitz_smul (r : R) (a : ℕ → R) :
    lowerToeplitz (r • a) = r • lowerToeplitz a := by
  refine ext_apply fun i j ↦ ?_
  rw [smul_val_apply]; simp only [lowerToeplitz_val, lowerToeplitzInf_apply]; split_ifs <;> simp

/-- Cauchy convolution product of infinite lower-triangular Toeplitz matrices:
$\mathrm{Tpl}(a) \mathrm{Tpl}(b) =
  \mathrm{Tpl}\!\left(k \mapsto \sum_{j = 0}^k a_{k - j} b_j\right)$. -/
theorem lowerToeplitz_mul (a b : ℕ → R) :
    lowerToeplitz a * lowerToeplitz b =
      lowerToeplitz (fun k ↦ ∑ j ∈ Finset.range (k + 1), a (k - j) * b j) := by
  refine ext_apply fun i j ↦ ?_
  rcases lt_or_ge i j with hij | hji
  · have hprod := isLowerTriangularNat_mul (A := lowerToeplitz a) (B := lowerToeplitz b)
      (isLowerTriangularNat_lowerToeplitzInf a) (isLowerTriangularNat_lowerToeplitzInf b) i j hij
    rw [hprod, lowerToeplitz_val, lowerToeplitzInf_apply_of_lt _ hij]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
    rw [mul_val_apply_of_isLowerTriangularNat (lowerToeplitz b)
      (isLowerTriangularNat_lowerToeplitzInf a) (j + k) j]
    have hsplit : j + k + 1 = j + (k + 1) := Nat.add_assoc j k 1
    rw [hsplit, Finset.sum_range_add]
    have hzero :
        ∑ m ∈ Finset.range j,
          (lowerToeplitz a).val (j + k) m * (lowerToeplitz b).val m j = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [lowerToeplitz_val]
      rw [lowerToeplitzInf_apply_of_lt b (Finset.mem_range.mp hm), mul_zero]
    rw [hzero, zero_add]
    simp only [lowerToeplitz_val]
    rw [lowerToeplitzInf_apply_of_le _ (Nat.le_add_right j k), Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hjl : j + l ≤ j + k := Nat.add_le_add_left hlk j
    rw [lowerToeplitzInf_apply_of_le a hjl, Nat.add_sub_add_left,
      lowerToeplitzInf_apply_of_le b (Nat.le_add_right j l), Nat.add_sub_cancel_left]

end ToeplitzRing

section ToeplitzComm

variable {R : Type v} [CommRing R]

/-- Over a commutative ring `R`, any two infinite lower-triangular Toeplitz matrices commute. -/
theorem commute_lowerToeplitz (a b : ℕ → R) :
    Commute (lowerToeplitz a) (lowerToeplitz b) := by
  rw [Commute, SemiconjBy, lowerToeplitz_mul, lowerToeplitz_mul]
  congr 1
  ext k
  have href := Finset.sum_range_reflect (fun j ↦ b (k - j) * a j) (k + 1)
  simp only [Nat.add_sub_cancel] at href
  rw [← href]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.sub_sub_self hjk, mul_comm]

theorem lowerToeplitz_mul_comm (a b : ℕ → R) :
    lowerToeplitz a * lowerToeplitz b = lowerToeplitz b * lowerToeplitz a :=
  commute_lowerToeplitz a b

end ToeplitzComm

end RowFinite

end LowerToeplitz

section Inversion

variable {K : Type v} [DivisionRing K]

/-- Recursive inverse symbol sequence of an infinite lower-triangular Toeplitz matrix over a
division ring `K` (Ford, Savostyanov, and Zamarashkin, 2014):
$b_0 = a_0^{-1}$ and $b_k = -a_0^{-1} \sum_{j = 0}^{k - 1} a_{k - j} b_j$ for $k \ge 1$. -/
def lowerToeplitzInvSeq (a : ℕ → K) : ℕ → K
  | 0 => (a 0)⁻¹
  | k + 1 => -(a 0)⁻¹ * ∑ j : Fin (k + 1), a (k + 1 - j.val) * lowerToeplitzInvSeq a j.val
termination_by k => k
decreasing_by exact j.isLt

@[simp, grind =] theorem lowerToeplitzInvSeq_zero (a : ℕ → K) :
    lowerToeplitzInvSeq a 0 = (a 0)⁻¹ := by rw [lowerToeplitzInvSeq]

theorem lowerToeplitzInvSeq_zero_eq_one_div (a : ℕ → K) :
    lowerToeplitzInvSeq a 0 = 1 / a 0 := by rw [lowerToeplitzInvSeq_zero, one_div]

/-- Successor recurrence for `lowerToeplitzInvSeq`. -/
theorem lowerToeplitzInvSeq_succ (a : ℕ → K) (k : ℕ) :
    lowerToeplitzInvSeq a (k + 1) =
      -(a 0)⁻¹ * ∑ j ∈ Finset.range (k + 1), a (k + 1 - j) * lowerToeplitzInvSeq a j := by
  rw [lowerToeplitzInvSeq, ← Fin.sum_univ_eq_sum_range]

/-- Positive-index recurrence for `lowerToeplitzInvSeq` written with `-(1 / a 0)`. -/
theorem lowerToeplitzInvSeq_of_pos (a : ℕ → K) {k : ℕ} (hk : 0 < k) :
    lowerToeplitzInvSeq a k =
      -(1 / a 0) * ∑ j ∈ Finset.range k, a (k - j) * lowerToeplitzInvSeq a j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [lowerToeplitzInvSeq_succ, one_div]

namespace RowFinite

/-- Ford–Savostyanov–Zamarashkin right-inverse identity: over a division ring `K`, if `a 0 ≠ 0`,
then $\mathrm{Tpl}(a) \mathrm{Tpl}(\mathrm{lowerToeplitzInvSeq}(a)) = 1$ in `RowFinite ℕ K`. -/
theorem lowerToeplitz_mul_invSeq {a : ℕ → K} (ha : a 0 ≠ 0) :
    lowerToeplitz a * lowerToeplitz (lowerToeplitzInvSeq a) = 1 := by
  rw [lowerToeplitz_mul, ← lowerToeplitz_one]; congr 1; ext k
  cases k with
  | zero => simp [mul_inv_cancel₀ ha]
  | succ m =>
    rw [Finset.sum_range_succ, Nat.sub_self, lowerToeplitzInvSeq_succ,
      Pi.single_eq_of_ne (Nat.succ_ne_zero m)]
    set S : K := ∑ j ∈ Finset.range (m + 1), a (m + 1 - j) * lowerToeplitzInvSeq a j
    have hcancel : a 0 * (-(a 0)⁻¹ * S) = -S := by
      rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    rw [hcancel, add_neg_cancel]

/-- Ford–Savostyanov–Zamarashkin left-inverse identity: over a division ring `K`, if `a 0 ≠ 0`,
then $\mathrm{Tpl}(\mathrm{lowerToeplitzInvSeq}(a)) \mathrm{Tpl}(a) = 1$ in `RowFinite ℕ K`. -/
theorem invSeq_mul_lowerToeplitz {a : ℕ → K} (ha : a 0 ≠ 0) :
    lowerToeplitz (lowerToeplitzInvSeq a) * lowerToeplitz a = 1 := by
  let b : ℕ → K := lowerToeplitzInvSeq a
  have hb0 : b 0 ≠ 0 := by
    rw [show b 0 = (a 0)⁻¹ from lowerToeplitzInvSeq_zero a]; exact inv_ne_zero ha
  have hab : lowerToeplitz a * lowerToeplitz b = 1 := lowerToeplitz_mul_invSeq ha
  have hbc : lowerToeplitz b * lowerToeplitz (lowerToeplitzInvSeq b) = 1 :=
    lowerToeplitz_mul_invSeq hb0
  have hac : lowerToeplitz a = lowerToeplitz (lowerToeplitzInvSeq b) := calc
    lowerToeplitz a = lowerToeplitz a *
        (lowerToeplitz b * lowerToeplitz (lowerToeplitzInvSeq b)) := by rw [hbc, mul_one]
    _ = (lowerToeplitz a * lowerToeplitz b) * lowerToeplitz (lowerToeplitzInvSeq b) :=
      (mul_assoc _ _ _).symm
    _ = lowerToeplitz (lowerToeplitzInvSeq b) := by rw [hab, one_mul]
  simpa [b, ← hac] using hbc

/-- Uniqueness of right inverses in `RowFinite ℕ K`: if `a 0 ≠ 0` and
`lowerToeplitz a * X = 1`, then `X = lowerToeplitz (lowerToeplitzInvSeq a)`. -/
theorem eq_lowerToeplitz_invSeq_of_mul_eq_one {a : ℕ → K} (ha : a 0 ≠ 0)
    {X : RowFinite ℕ K} (hX : lowerToeplitz a * X = 1) :
    X = lowerToeplitz (lowerToeplitzInvSeq a) := calc
  X = (lowerToeplitz (lowerToeplitzInvSeq a) * lowerToeplitz a) * X := by
    rw [invSeq_mul_lowerToeplitz ha, one_mul]
  _ = lowerToeplitz (lowerToeplitzInvSeq a) * (lowerToeplitz a * X) := mul_assoc _ _ _
  _ = lowerToeplitz (lowerToeplitzInvSeq a) := by rw [hX, mul_one]

/-- Uniqueness of left inverses in `RowFinite ℕ K`: if `a 0 ≠ 0` and
`X * lowerToeplitz a = 1`, then `X = lowerToeplitz (lowerToeplitzInvSeq a)`. -/
theorem eq_lowerToeplitz_invSeq_of_mul_eq_one_left {a : ℕ → K} (ha : a 0 ≠ 0)
    {X : RowFinite ℕ K} (hX : X * lowerToeplitz a = 1) :
    X = lowerToeplitz (lowerToeplitzInvSeq a) := calc
  X = X * (lowerToeplitz a * lowerToeplitz (lowerToeplitzInvSeq a)) := by
    rw [lowerToeplitz_mul_invSeq ha, mul_one]
  _ = (X * lowerToeplitz a) * lowerToeplitz (lowerToeplitzInvSeq a) := (mul_assoc _ _ _).symm
  _ = lowerToeplitz (lowerToeplitzInvSeq a) := by rw [hX, one_mul]

/-- Bundled unit in `(RowFinite ℕ K)ˣ` associated to `a : ℕ → K` with `a 0 ≠ 0`. -/
noncomputable def lowerToeplitzUnit {a : ℕ → K} (ha : a 0 ≠ 0) : (RowFinite ℕ K)ˣ where
  val := lowerToeplitz a
  inv := lowerToeplitz (lowerToeplitzInvSeq a)
  val_inv := lowerToeplitz_mul_invSeq ha
  inv_val := invSeq_mul_lowerToeplitz ha

@[simp] theorem coe_lowerToeplitzUnit {a : ℕ → K} (ha : a 0 ≠ 0) :
    ((lowerToeplitzUnit ha : (RowFinite ℕ K)ˣ) : RowFinite ℕ K) = lowerToeplitz a := rfl

@[simp] theorem coe_inv_lowerToeplitzUnit {a : ℕ → K} (ha : a 0 ≠ 0) :
    (((lowerToeplitzUnit ha)⁻¹ : (RowFinite ℕ K)ˣ) : RowFinite ℕ K) =
      lowerToeplitz (lowerToeplitzInvSeq a) := rfl

/-- Ford–Savostyanov–Zamarashkin invertibility criterion: over a division ring `K`, an infinite
lower-triangular Toeplitz matrix `lowerToeplitz a` is a unit in `RowFinite ℕ K` if and only if its
main-diagonal entry `a 0` is nonzero. -/
theorem isUnit_lowerToeplitz_iff {a : ℕ → K} : IsUnit (lowerToeplitz a) ↔ a 0 ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩ ha0
    have hmul : lowerToeplitz a * (↑u⁻¹ : RowFinite ℕ K) = 1 := by rw [← hu, Units.mul_inv]
    have h00 := congrFun (congrFun (congrArg RowFinite.val hmul) 0) 0
    rw [mul_val_apply_of_isLowerTriangularNat _ (isLowerTriangularNat_lowerToeplitzInf a) 0 0,
      Finset.sum_range_one, lowerToeplitz_val, lowerToeplitzInf_apply_of_le a le_rfl,
      Nat.sub_self, ha0, zero_mul, one_val_apply_same] at h00
    exact zero_ne_one h00
  · exact fun ha ↦ ⟨lowerToeplitzUnit ha, rfl⟩

/-- Leading `T × T` finite Toeplitz truncations of `a` and `lowerToeplitzInvSeq a` are mutual
inverses in `Matrix (Fin T) (Fin T) K` whenever `a 0 ≠ 0`. -/
theorem truncFin_lowerToeplitz_mul_invSeq {a : ℕ → K} (T : ℕ) (ha : a 0 ≠ 0) :
    truncFin T (lowerToeplitzInf a) * truncFin T (lowerToeplitzInf (lowerToeplitzInvSeq a)) = 1 ∧
      truncFin T (lowerToeplitzInf (lowerToeplitzInvSeq a)) * truncFin T (lowerToeplitzInf a) =
        1 :=
  truncFin_mul_eq_one_of_isLowerTriangularNat T (isLowerTriangularNat_lowerToeplitzInf a)
    (isLowerTriangularNat_lowerToeplitzInf (lowerToeplitzInvSeq a))
    (lowerToeplitz_mul_invSeq ha) (invSeq_mul_lowerToeplitz ha)

end RowFinite

/-- Involution property of `lowerToeplitzInvSeq` on sequences with `a 0 ≠ 0`. -/
theorem lowerToeplitzInvSeq_invSeq {a : ℕ → K} (ha : a 0 ≠ 0) :
    lowerToeplitzInvSeq (lowerToeplitzInvSeq a) = a := by
  have hb0 : lowerToeplitzInvSeq a 0 ≠ 0 := by rw [lowerToeplitzInvSeq_zero]; exact inv_ne_zero ha
  exact RowFinite.lowerToeplitz_injective
    (RowFinite.eq_lowerToeplitz_invSeq_of_mul_eq_one hb0
      (RowFinite.invSeq_mul_lowerToeplitz ha)).symm

end Inversion

section Examples

/-- Symbol sequence $(1, -\alpha, 0, 0, \dots)$ of the first-order geometric difference operator. -/
def geomDiffSeq {R : Type v} [Ring R] (α : R) : ℕ → R
  | 0 => 1 | 1 => -α | _ + 2 => 0

@[simp, grind =] theorem geomDiffSeq_zero {R : Type v} [Ring R] (α : R) : geomDiffSeq α 0 = 1 := rfl

@[simp, grind =] theorem geomDiffSeq_one {R : Type v} [Ring R] (α : R) : geomDiffSeq α 1 = -α := rfl

@[simp, grind =] theorem geomDiffSeq_add_two {R : Type v} [Ring R] (α : R) (k : ℕ) :
    geomDiffSeq α (k + 2) = 0 := rfl

namespace RowFinite

/-- Right inverse of the first-order geometric difference operator over any associative unital ring:
$\mathrm{Tpl}(1, -\alpha, 0, \dots) \, \mathrm{Tpl}(1, \alpha, \alpha^2, \dots) = 1$. -/
theorem lowerToeplitz_geomDiffSeq_mul {R : Type v} [Ring R] (α : R) :
    lowerToeplitz (geomDiffSeq α) * lowerToeplitz (fun k ↦ α ^ k) = 1 := by
  rw [lowerToeplitz_mul, ← lowerToeplitz_one]; congr 1; ext k
  match k with
  | 0 => simp
  | 1 => rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  | m + 2 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Pi.single_eq_of_ne (by omega)]
    have hzero : ∑ j ∈ Finset.range (m + 1), geomDiffSeq α (m + 2 - j) * α ^ j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [show m + 2 - j = (m - j) + 2 by omega, geomDiffSeq_add_two, zero_mul]
    rw [hzero, zero_add, show m + 2 - (m + 1) = 1 by omega, Nat.sub_self, geomDiffSeq_one,
      geomDiffSeq_zero, one_mul, neg_mul, ← pow_succ', neg_add_cancel]

/-- Left inverse of the first-order geometric difference operator over any associative unital ring:
$\mathrm{Tpl}(1, \alpha, \alpha^2, \dots) \, \mathrm{Tpl}(1, -\alpha, 0, \dots) = 1$. -/
theorem mul_lowerToeplitz_geomDiffSeq {R : Type v} [Ring R] (α : R) :
    lowerToeplitz (fun k ↦ α ^ k) * lowerToeplitz (geomDiffSeq α) = 1 := by
  rw [lowerToeplitz_mul, ← lowerToeplitz_one]; congr 1; ext k
  match k with
  | 0 => simp
  | 1 => rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  | m + 2 =>
    rw [show m + 2 + 1 = 2 + (m + 1) by omega, Finset.sum_range_add, Pi.single_eq_of_ne (by omega)]
    have htail : ∑ l ∈ Finset.range (m + 1), α ^ (m + 2 - (2 + l)) * geomDiffSeq α (2 + l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [Nat.add_comm 2 l, geomDiffSeq_add_two, mul_zero]
    rw [htail, add_zero, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero,
      show m + 2 - 1 = m + 1 by omega, geomDiffSeq_zero, geomDiffSeq_one, mul_one, mul_neg,
      ← pow_succ, add_neg_cancel]

private theorem lowerToeplitz_const_one_mul_self {R : Type v} [Ring R] :
    lowerToeplitz (fun _ : ℕ ↦ (1 : R)) * lowerToeplitz (fun _ : ℕ ↦ (1 : R)) =
      lowerToeplitz (fun k ↦ ((k + 1 : ℕ) : R)) := by
  rw [lowerToeplitz_mul]; congr 1; ext k; simp

/-- Iterated unit difference right inverse over any associative unital ring:
$\mathrm{Tpl}(1, -1, 0, \dots)^2 \, \mathrm{Tpl}(1, 2, 3, \dots) = 1$. -/
theorem lowerToeplitz_geomDiffSeq_one_sq_mul {R : Type v} [Ring R] :
    lowerToeplitz (geomDiffSeq (1 : R)) ^ 2 * lowerToeplitz (fun k ↦ ((k + 1 : ℕ) : R)) = 1 := by
  set D := lowerToeplitz (geomDiffSeq (1 : R))
  set S := lowerToeplitz (fun _ : ℕ ↦ (1 : R))
  have hd : D * S = 1 := by simpa [D, S] using lowerToeplitz_geomDiffSeq_mul (1 : R)
  have hassoc : (D * D) * (S * S) = D * ((D * S) * S) := by simp only [mul_assoc]
  rw [sq, ← lowerToeplitz_const_one_mul_self, hassoc, hd, one_mul, hd]

/-- Iterated unit difference left inverse over any associative unital ring:
$\mathrm{Tpl}(1, 2, 3, \dots) \, \mathrm{Tpl}(1, -1, 0, \dots)^2 = 1$. -/
theorem mul_lowerToeplitz_geomDiffSeq_one_sq {R : Type v} [Ring R] :
    lowerToeplitz (fun k ↦ ((k + 1 : ℕ) : R)) * lowerToeplitz (geomDiffSeq (1 : R)) ^ 2 = 1 := by
  set D := lowerToeplitz (geomDiffSeq (1 : R))
  set S := lowerToeplitz (fun _ : ℕ ↦ (1 : R))
  have hs : S * D = 1 := by simpa [D, S] using mul_lowerToeplitz_geomDiffSeq (1 : R)
  have hassoc : (S * S) * (D * D) = S * ((S * D) * D) := by simp only [mul_assoc]
  rw [sq, ← lowerToeplitz_const_one_mul_self, hassoc, hs, one_mul, hs]

/-- Sharpness witness for `isUnit_lowerToeplitz_iff`: the unilateral lower shift
`lowerToeplitz (Pi.single 1 1)` over `ℚ` has zero diagonal entry and is not invertible. -/
theorem not_isUnit_lowerToeplitz_single_one_rat :
    ¬ IsUnit (lowerToeplitz (Pi.single 1 (1 : ℚ))) := by rw [isUnit_lowerToeplitz_iff]; simp

end RowFinite

/-- Over any division ring `K`, the Ford–Savostyanov–Zamarashkin recursive inverse sequence of
`geomDiffSeq α` equals the geometric power sequence `k ↦ α ^ k`. -/
@[simp] theorem lowerToeplitzInvSeq_geomDiffSeq {K : Type v} [DivisionRing K] (α : K) :
    lowerToeplitzInvSeq (geomDiffSeq α) = fun k ↦ α ^ k := by
  have h0 : geomDiffSeq α 0 ≠ 0 := by simp
  exact RowFinite.lowerToeplitz_injective
    (RowFinite.eq_lowerToeplitz_invSeq_of_mul_eq_one h0
      (RowFinite.lowerToeplitz_geomDiffSeq_mul α)).symm

/-- Non-column-finiteness witness: the infinite lower-triangular all-ones Toeplitz matrix over `ℤ`
(inverse of the unit difference operator) is row-finite and lower-triangular, but not
column-finite. -/
theorem not_isColFinite_lowerToeplitzInf_const_one :
    ¬ (lowerToeplitzInf (fun _ : ℕ ↦ (1 : ℤ))).IsColFinite :=
  fun hcol ↦ Set.infinite_univ (α := ℕ) ((hcol 0).subset fun _ _ ↦ by simp)

end Examples

end Matrix
