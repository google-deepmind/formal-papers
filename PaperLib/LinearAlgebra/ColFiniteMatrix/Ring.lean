module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Rings of Column-Finite Infinite Matrices and Endomorphism Isomorphism

Support-finiteness predicates on $(I \times I)$-matrices over an associative unital ring $R$, the
associative unital ring `Matrix.ColFinite I R` of column-finite $(I \times I)$-matrices, and its
canonical ring isomorphism with $\mathrm{End}_{R^{\mathrm{op}}}(I \to_0 R^{\mathrm{op}})$:

* `Matrix.IsColFinite`, `Matrix.IsRowFinite`, `Matrix.IsRowColFinite`, `Matrix.IsFinSupport`.
* `Matrix.ColFinite` ring structure with product $(A B)_{i, j} = \sum_k A_{i, k} B_{k, j}$.
* `Matrix.ColFinite.ringEquivEnd` and `Matrix.ColFinite.rank_freeModule_eq_card`.

## Main declarations

* `Matrix.IsColFinite`, `Matrix.IsRowFinite`, `Matrix.IsRowColFinite`, `Matrix.IsFinSupport`.
* `Matrix.ColFinite`, `Matrix.ColFinite.diagonal`, `Matrix.ColFinite.ringEquivEnd`,
  `Matrix.ColFinite.freeModuleBasis`, `Matrix.ColFinite.rank_freeModule_eq_card`.

## References

* O. Bezushchak, *Derivations of rings of infinite matrices*, arXiv:2310.11509 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace Matrix

section Predicates

variable {I : Type u} {R : Type v} [Zero R]

/-- A square `(I × I)`-matrix is column-finite if each column has finitely many nonzero entries. -/
def IsColFinite (A : Matrix I I R) : Prop := ∀ j : I, {i : I | A i j ≠ 0}.Finite

theorem isColFinite_def (A : Matrix I I R) : A.IsColFinite = ∀ j : I, {i : I | A i j ≠ 0}.Finite :=
  rfl

@[simp, grind =]
theorem isColFinite_iff {A : Matrix I I R} : A.IsColFinite ↔ ∀ j : I, {i : I | A i j ≠ 0}.Finite :=
  Iff.rfl

/-- A square `(I × I)`-matrix is row-finite if each row has finitely many nonzero entries. -/
def IsRowFinite (A : Matrix I I R) : Prop := ∀ i : I, {j : I | A i j ≠ 0}.Finite

theorem isRowFinite_def (A : Matrix I I R) : A.IsRowFinite = ∀ i : I, {j : I | A i j ≠ 0}.Finite :=
  rfl

@[simp, grind =]
theorem isRowFinite_iff {A : Matrix I I R} : A.IsRowFinite ↔ ∀ i : I, {j : I | A i j ≠ 0}.Finite :=
  Iff.rfl

/-- A square `(I × I)`-matrix is row-and-column-finite if every row and every column has finitely
many nonzero entries. -/
def IsRowColFinite (A : Matrix I I R) : Prop := A.IsColFinite ∧ A.IsRowFinite

theorem isRowColFinite_def (A : Matrix I I R) :
    A.IsRowColFinite = (A.IsColFinite ∧ A.IsRowFinite) := rfl

@[simp, grind =]
theorem isRowColFinite_iff {A : Matrix I I R} :
    A.IsRowColFinite ↔ A.IsColFinite ∧ A.IsRowFinite := Iff.rfl

/-- A square `(I × I)`-matrix has finite support if it has finitely many nonzero entries in total.
-/
def IsFinSupport (A : Matrix I I R) : Prop := {p : I × I | A p.1 p.2 ≠ 0}.Finite

theorem isFinSupport_def (A : Matrix I I R) : A.IsFinSupport = {p : I × I | A p.1 p.2 ≠ 0}.Finite :=
  rfl

@[simp, grind =]
theorem isFinSupport_iff {A : Matrix I I R} : A.IsFinSupport ↔ {p : I × I | A p.1 p.2 ≠ 0}.Finite :=
  Iff.rfl

theorem IsFinSupport.isColFinite {A : Matrix I I R} (hA : A.IsFinSupport) : A.IsColFinite := by
  intro j
  refine Set.Finite.of_finite_image (f := fun i ↦ (i, j)) (hA.subset ?_) ?_
  · rintro _ ⟨i, hi, rfl⟩; exact hi
  · intro a _ b _ hab; exact (Prod.mk.inj hab).1

theorem IsFinSupport.isRowFinite {A : Matrix I I R} (hA : A.IsFinSupport) : A.IsRowFinite := by
  intro i
  refine Set.Finite.of_finite_image (f := fun j ↦ (i, j)) (hA.subset ?_) ?_
  · rintro _ ⟨j, hj, rfl⟩; exact hj
  · intro a _ b _ hab; exact (Prod.mk.inj hab).2

theorem IsFinSupport.isRowColFinite {A : Matrix I I R} (hA : A.IsFinSupport) :
    A.IsRowColFinite := ⟨hA.isColFinite, hA.isRowFinite⟩

theorem isFinSupport_zero : (0 : Matrix I I R).IsFinSupport := by simp [IsFinSupport]

theorem isColFinite_zero : (0 : Matrix I I R).IsColFinite := isFinSupport_zero.isColFinite

theorem isRowFinite_zero : (0 : Matrix I I R).IsRowFinite := isFinSupport_zero.isRowFinite

theorem isRowColFinite_zero : (0 : Matrix I I R).IsRowColFinite :=
  isFinSupport_zero.isRowColFinite

end Predicates

section RingClosure

variable {I : Type u} {R : Type v} [Ring R]

theorem IsColFinite.add {A B : Matrix I I R} (hA : A.IsColFinite) (hB : B.IsColFinite) :
    (A + B).IsColFinite := by
  intro j
  refine ((hA j).union (hB j)).subset fun i hi ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Classical.not_not] at h
  exact hi (by simp [h.1, h.2])

theorem IsColFinite.neg {A : Matrix I I R} (hA : A.IsColFinite) : (-A).IsColFinite := by
  intro j; simpa [IsColFinite] using hA j

theorem IsColFinite.sub {A B : Matrix I I R} (hA : A.IsColFinite) (hB : B.IsColFinite) :
    (A - B).IsColFinite := sub_eq_add_neg A B ▸ hA.add hB.neg

theorem IsRowFinite.add {A B : Matrix I I R} (hA : A.IsRowFinite) (hB : B.IsRowFinite) :
    (A + B).IsRowFinite := by
  intro i
  refine ((hA i).union (hB i)).subset fun j hj ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Classical.not_not] at h
  exact hj (by simp [h.1, h.2])

theorem IsRowFinite.neg {A : Matrix I I R} (hA : A.IsRowFinite) : (-A).IsRowFinite := by
  intro i; simpa [IsRowFinite] using hA i

theorem IsRowFinite.sub {A B : Matrix I I R} (hA : A.IsRowFinite) (hB : B.IsRowFinite) :
    (A - B).IsRowFinite := sub_eq_add_neg A B ▸ hA.add hB.neg

theorem IsFinSupport.add {A B : Matrix I I R} (hA : A.IsFinSupport) (hB : B.IsFinSupport) :
    (A + B).IsFinSupport := by
  refine (hA.union hB).subset fun p hp ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Classical.not_not] at h
  exact hp (by simp [h.1, h.2])

theorem IsFinSupport.neg {A : Matrix I I R} (hA : A.IsFinSupport) : (-A).IsFinSupport := by
  simpa [IsFinSupport] using hA

theorem IsFinSupport.sub {A B : Matrix I I R} (hA : A.IsFinSupport) (hB : B.IsFinSupport) :
    (A - B).IsFinSupport := sub_eq_add_neg A B ▸ hA.add hB.neg

end RingClosure

section Witnesses

/-- Non-vacuity witness: there exists a nonzero column-finite `(ℕ × ℕ)`-matrix over `ℤ`. -/
theorem exists_isColFinite_matrix_nat_int : ∃ A : Matrix ℕ ℕ ℤ, A ≠ 0 ∧ A.IsColFinite := by
  refine ⟨Matrix.diagonal fun _ ↦ (1 : ℤ), fun h ↦ ?_, fun j ↦ ?_⟩
  · have h0 : (Matrix.diagonal fun _ : ℕ ↦ (1 : ℤ)) 0 0 = 0 := congrFun (congrFun h 0) 0
    simp at h0
  · refine (Set.finite_singleton j).subset fun i hi ↦ ?_
    rw [Set.mem_singleton_iff]; by_contra hij; exact hi (Matrix.diagonal_apply_ne _ hij)

/-- Non-tautology witness: the all-ones `(ℕ × ℕ)`-matrix over `ℤ` is not column-finite. -/
theorem exists_not_isColFinite_matrix_nat_int : ∃ A : Matrix ℕ ℕ ℤ, ¬ A.IsColFinite :=
  ⟨fun _ _ ↦ 1, fun h ↦ Set.infinite_univ (α := ℕ) ((h 0).subset fun _ _ ↦ by simp)⟩

/-- Non-tautology witness: the `(ℕ × ℕ)`-matrix supported on row `0` with all ones is column-finite
but not row-finite (hence not row-and-column-finite). -/
theorem exists_isColFinite_and_not_isRowColFinite_nat_int :
    ∃ A : Matrix ℕ ℕ ℤ, A.IsColFinite ∧ ¬ A.IsRowColFinite := by
  refine ⟨fun i _ ↦ if i = 0 then 1 else 0, fun _ ↦ ?_, fun h ↦ ?_⟩
  · refine (Set.finite_singleton 0).subset fun i hi ↦ ?_
    rw [Set.mem_singleton_iff]; by_contra hi0; exact hi (by simp [hi0])
  · exact Set.infinite_univ (α := ℕ) ((h.2 0).subset fun _ _ ↦ by simp)

/-- Non-tautology witness: the identity `(ℕ × ℕ)`-matrix over `ℤ` is row-and-column-finite but does
not have finite total support. -/
theorem exists_isRowColFinite_and_not_isFinSupport_nat_int :
    ∃ A : Matrix ℕ ℕ ℤ, A.IsRowColFinite ∧ ¬ A.IsFinSupport := by
  refine ⟨Matrix.diagonal fun _ ↦ (1 : ℤ), ⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun hfin ↦ ?_⟩
  · refine (Set.finite_singleton j).subset fun i hi ↦ ?_
    rw [Set.mem_singleton_iff]; by_contra hij; exact hi (Matrix.diagonal_apply_ne _ hij)
  · refine (Set.finite_singleton i).subset fun j hj ↦ ?_
    rw [Set.mem_singleton_iff]; by_contra hij; exact hj (Matrix.diagonal_apply_ne _ (Ne.symm hij))
  · have h_inf : (Set.range fun n : ℕ ↦ (n, n)).Infinite :=
      Set.infinite_range_of_injective fun _ _ hab ↦ (Prod.mk.inj hab).1
    exact h_inf (hfin.subset fun _ ⟨n, h⟩ ↦ by subst h; simp)

end Witnesses

/-- The carrier $M(I, R)$ of `(I × I)`-matrices over `R` having finitely many nonzero entries in
each column. -/
def ColFinite (I : Type u) (R : Type v) [Ring R] : Type (max u v) :=
  {A : Matrix I I R // A.IsColFinite}

namespace ColFinite

section Basic

variable {I : Type u} {R : Type v} [Ring R]

instance instFunLike : FunLike (ColFinite I R) I (I → R) where
  coe A := A.val
  coe_injective := Subtype.val_injective

/-- Every `A : ColFinite I R` has finite column support in each column `j`. -/
theorem col_finite (A : ColFinite I R) (j : I) : {i : I | A i j ≠ 0}.Finite := A.property j

/-- Construct an element of `ColFinite I R` from a matrix and its column-finiteness proof. -/
def ofMatrix (A : Matrix I I R) (hA : A.IsColFinite) : ColFinite I R := ⟨A, hA⟩

@[simp, grind =]
theorem ofMatrix_apply (A : Matrix I I R) (hA : A.IsColFinite) (i j : I) :
    ofMatrix A hA i j = A i j := rfl

/-- The underlying `Matrix I I R` of a column-finite matrix. -/
def toMatrix (A : ColFinite I R) : Matrix I I R := A.val

theorem toMatrix_def (A : ColFinite I R) : A.toMatrix = A.val := rfl

@[simp, grind =]
theorem toMatrix_apply (A : ColFinite I R) (i j : I) : A.toMatrix i j = A i j := rfl

theorem toMatrix_isColFinite (A : ColFinite I R) : A.toMatrix.IsColFinite := A.property

theorem toMatrix_injective : Function.Injective (toMatrix (I := I) (R := R)) :=
  Subtype.val_injective

@[ext]
theorem ext {A B : ColFinite I R} (h : ∀ i j : I, A i j = B i j) : A = B :=
  Subtype.ext (Matrix.ext h)

instance instZero : Zero (ColFinite I R) := ⟨⟨0, isColFinite_zero⟩⟩

@[simp, norm_cast] theorem coe_zero : ⇑(0 : ColFinite I R) = 0 := rfl

theorem zero_apply (i j : I) : (0 : ColFinite I R) i j = 0 := rfl

instance instAdd : Add (ColFinite I R) := ⟨fun A B ↦ ⟨A.val + B.val, A.property.add B.property⟩⟩

@[simp, grind =]
theorem add_apply (A B : ColFinite I R) (i j : I) : (A + B) i j = A i j + B i j := rfl

instance instNeg : Neg (ColFinite I R) := ⟨fun A ↦ ⟨-A.val, A.property.neg⟩⟩

@[simp, grind =]
theorem neg_apply (A : ColFinite I R) (i j : I) : (-A) i j = -A i j := rfl

instance instSub : Sub (ColFinite I R) := ⟨fun A B ↦ ⟨A.val - B.val, A.property.sub B.property⟩⟩

@[simp, grind =]
theorem sub_apply (A B : ColFinite I R) (i j : I) : (A - B) i j = A i j - B i j := rfl

instance instSMulNat : SMul ℕ (ColFinite I R) :=
  ⟨fun n A ↦ ⟨n • A.val, fun j ↦ (A.property j).subset fun _ hi h0 ↦ hi (by simp [h0])⟩⟩

@[simp, grind =]
theorem nsmul_apply (n : ℕ) (A : ColFinite I R) (i j : I) : (n • A) i j = n • A i j := rfl

instance instSMulInt : SMul ℤ (ColFinite I R) :=
  ⟨fun n A ↦ ⟨n • A.val, fun j ↦ (A.property j).subset fun _ hi h0 ↦ hi (by simp [h0])⟩⟩

@[simp, grind =]
theorem zsmul_apply (n : ℤ) (A : ColFinite I R) (i j : I) : (n • A) i j = n • A i j := rfl

instance instAddCommGroup : AddCommGroup (ColFinite I R) :=
  toMatrix_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Diagonal column-finite matrix associated to a diagonal entry family `d : I → R`. -/
noncomputable def diagonal (d : I → R) : ColFinite I R :=
  ⟨Matrix.of fun i j ↦ @ite R (i = j) (Classical.propDecidable _) (d i) 0, fun j ↦ by
    refine (Set.finite_singleton j).subset fun i hi ↦ ?_
    rw [Set.mem_singleton_iff]
    by_contra hij; exact hi (by simp [Matrix.of_apply, hij])⟩

theorem diagonal_def (d : I → R) (i j : I) :
    diagonal d i j = @ite R (i = j) (Classical.propDecidable _) (d i) 0 := rfl

@[simp]
theorem diagonal_apply_same (d : I → R) (i : I) : diagonal d i i = d i := by
  classical change (if i = i then d i else 0) = d i; simp

theorem diagonal_apply_ne (d : I → R) {i j : I} (h : i ≠ j) : diagonal d i j = 0 := by
  classical change (if i = j then d i else 0) = 0; simp [h]

noncomputable instance instOne : One (ColFinite I R) := ⟨diagonal fun _ ↦ 1⟩

theorem one_def : (1 : ColFinite I R) = diagonal fun _ ↦ 1 := rfl

@[simp] theorem one_apply_same (i : I) : (1 : ColFinite I R) i i = 1 := diagonal_apply_same _ i

theorem one_apply_ne {i j : I} (h : i ≠ j) : (1 : ColFinite I R) i j = 0 := diagonal_apply_ne _ h

/-- Product of two column-finite matrices is column-finite. -/
theorem mul_isColFinite (A B : ColFinite I R) :
    (Matrix.of fun i j ↦ ∑ᶠ k : I, A i k * B k j).IsColFinite := by
  classical
  intro j
  let S : Finset I := (B.col_finite j).toFinset
  let U : Finset I := S.biUnion fun k ↦ (A.col_finite k).toFinset
  refine U.finite_toSet.subset fun i hi ↦ ?_
  rw [Finset.mem_coe]
  by_contra hiU
  apply hi
  rw [Matrix.of_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun k ↦ ?_
  by_cases hkS : k ∈ S
  · have hik : A i k = 0 := by
      by_contra hne
      exact hiU (Finset.mem_biUnion.mpr ⟨k, hkS, (A.col_finite k).mem_toFinset.mpr hne⟩)
    simp [hik]
  · have hbk : B k j = 0 := by
      by_contra hne
      exact hkS ((B.col_finite j).mem_toFinset.mpr hne)
    simp [hbk]

noncomputable instance instMul : Mul (ColFinite I R) :=
  ⟨fun A B ↦ ⟨Matrix.of fun i j ↦ ∑ᶠ k : I, A i k * B k j, mul_isColFinite A B⟩⟩

@[simp, grind =]
theorem mul_apply (A B : ColFinite I R) (i j : I) : (A * B) i j = ∑ᶠ k : I, A i k * B k j := rfl

theorem mul_apply_eq_sum_finset (A B : ColFinite I R) (i j : I) {s : Finset I}
    (hs : ∀ k : I, B k j ≠ 0 → k ∈ s) :
    (A * B) i j = ∑ k ∈ s, A i k * B k j := by
  rw [mul_apply, finsum_eq_sum_of_support_subset]
  exact fun k hk ↦ hs k fun h0 ↦ hk (by simp [h0])

end Basic

section EndEquiv

variable {I : Type u} {R : Type v} [Ring R]

/-- The `j`-th column of `A : ColFinite I R` as a finitely supported vector in `I →₀ Rᵐᵒᵖ`. -/
noncomputable def colFinsupp (A : ColFinite I R) (j : I) : I →₀ Rᵐᵒᵖ := by
  classical
  exact Finsupp.onFinset (A.col_finite j).toFinset (fun i ↦ MulOpposite.op (A i j)) fun i hi ↦
    (A.col_finite j).mem_toFinset.mpr fun h0 ↦ hi (h0 ▸ MulOpposite.op_zero)

@[simp, grind =]
theorem colFinsupp_apply (A : ColFinite I R) (j i : I) :
    colFinsupp A j i = MulOpposite.op (A i j) := by classical simp [colFinsupp]

/-- The `Rᵐᵒᵖ`-linear endomorphism of `I →₀ Rᵐᵒᵖ` corresponding to `A : ColFinite I R`. -/
noncomputable def toEnd (A : ColFinite I R) : Module.End Rᵐᵒᵖ (I →₀ Rᵐᵒᵖ) :=
  Finsupp.lsum ℤ fun j ↦ LinearMap.smulRight (1 : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) (colFinsupp A j)

theorem toEnd_def (A : ColFinite I R) :
    toEnd A =
      Finsupp.lsum ℤ fun j ↦ LinearMap.smulRight (1 : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) (colFinsupp A j) := rfl

@[simp]
theorem toEnd_single (A : ColFinite I R) (j : I) (c : Rᵐᵒᵖ) :
    toEnd A (Finsupp.single j c) = c • colFinsupp A j := by simp [toEnd]

theorem toEnd_single_one_apply (A : ColFinite I R) (j i : I) :
    toEnd A (Finsupp.single j 1) i = MulOpposite.op (A i j) := by simp

/-- Reconstruction of a column-finite matrix from an `Rᵐᵒᵖ`-linear endomorphism of `I →₀ Rᵐᵒᵖ`. -/
noncomputable def ofEnd (T : Module.End Rᵐᵒᵖ (I →₀ Rᵐᵒᵖ)) : ColFinite I R :=
  ⟨Matrix.of fun i j ↦ (T (Finsupp.single j 1) i).unop, fun j ↦ by
    refine (T (Finsupp.single j 1)).support.finite_toSet.subset fun i hi ↦ ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    exact fun h0 ↦ hi (by simp [Matrix.of_apply, h0])⟩

@[simp, grind =]
theorem ofEnd_apply (T : Module.End Rᵐᵒᵖ (I →₀ Rᵐᵒᵖ)) (i j : I) :
    ofEnd T i j = (T (Finsupp.single j 1) i).unop := rfl

@[simp] theorem ofEnd_toEnd (A : ColFinite I R) : ofEnd (toEnd A) = A := by ext i j; simp

@[simp]
theorem toEnd_ofEnd (T : Module.End Rᵐᵒᵖ (I →₀ Rᵐᵒᵖ)) : toEnd (ofEnd T) = T := by
  refine Finsupp.lhom_ext fun j c ↦ ?_
  ext i
  have hc : Finsupp.single j c = c • Finsupp.single j (1 : Rᵐᵒᵖ) := by simp
  rw [toEnd_single, smul_apply, colFinsupp_apply, ofEnd_apply, hc, map_smul,
    smul_apply, MulOpposite.op_unop]

theorem toEnd_injective : Function.Injective (toEnd (I := I) (R := R)) :=
  Function.LeftInverse.injective ofEnd_toEnd

@[simp]
theorem toEnd_zero : toEnd (0 : ColFinite I R) = 0 := by
  refine Finsupp.lhom_ext fun j c ↦ ?_; ext i; simp

@[simp]
theorem toEnd_one : toEnd (1 : ColFinite I R) = 1 := by
  refine Finsupp.lhom_ext fun j c ↦ ?_
  ext i
  classical
  simp only [toEnd_single, smul_apply, colFinsupp_apply, one_apply_eq_self]
  by_cases hij : i = j
  · subst hij; simp
  · rw [one_apply_ne hij, Finsupp.single_eq_of_ne hij]; simp

@[simp]
theorem toEnd_add (A B : ColFinite I R) : toEnd (A + B) = toEnd A + toEnd B := by
  refine Finsupp.lhom_ext fun j c ↦ ?_; ext i; simp [MulOpposite.op_add, mul_add]

private theorem finsupp_finset_sum_apply {α : Type*} (s : Finset α) (f : α → (I →₀ Rᵐᵒᵖ))
    (i : I) : (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has _ => simp [Finset.sum_insert has]

@[simp]
theorem toEnd_mul (A B : ColFinite I R) : toEnd (A * B) = toEnd A * toEnd B := by
  classical
  refine Finsupp.lhom_ext fun j c ↦ ?_
  ext i
  have hc : Finsupp.single j c = c • Finsupp.single j (1 : Rᵐᵒᵖ) := by simp
  rw [toEnd_single, smul_apply, colFinsupp_apply, mul_apply_eq_comp, hc, map_smul,
    map_smul, smul_apply, toEnd_single, one_smul]
  rw [mul_apply_eq_sum_finset A B i j (s := (colFinsupp B j).support)]
  · have hsum_op :
        MulOpposite.op (∑ k ∈ (colFinsupp B j).support, A i k * B k j) =
          ∑ k ∈ (colFinsupp B j).support, MulOpposite.op (B k j) * MulOpposite.op (A i k) := by
      simp [MulOpposite.op_mul]
    have hsum_eval :
        (toEnd A (colFinsupp B j)) i =
          ∑ k ∈ (colFinsupp B j).support, MulOpposite.op (B k j) * MulOpposite.op (A i k) := by
      rw [toEnd_def, Finsupp.lsum_apply, Finsupp.sum, finsupp_finset_sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [smul_eq_mul]
    rw [smul_eq_mul, smul_eq_mul, hsum_op, hsum_eval]
  · intro k hk
    rw [Finsupp.mem_support_iff, colFinsupp_apply]
    exact fun h0 ↦ hk (MulOpposite.op_inj.mp (by simpa using h0))

@[simp]
theorem toEnd_neg (A : ColFinite I R) : toEnd (-A) = -toEnd A := by
  refine eq_neg_of_add_eq_zero_right ?_
  rw [← toEnd_add, add_neg_cancel, toEnd_zero]

@[simp]
theorem toEnd_sub (A B : ColFinite I R) : toEnd (A - B) = toEnd A - toEnd B := by
  rw [sub_eq_add_neg, toEnd_add, toEnd_neg, sub_eq_add_neg]

noncomputable instance instRing : Ring (ColFinite I R) where
  __ := instAddCommGroup
  one := 1
  mul := (· * ·)
  zero_mul a := toEnd_injective (by simp)
  mul_zero a := toEnd_injective (by simp)
  mul_assoc a b c := toEnd_injective (by simp [mul_assoc])
  one_mul a := toEnd_injective (by simp)
  mul_one a := toEnd_injective (by simp)
  left_distrib a b c := toEnd_injective (by simp [mul_add])
  right_distrib a b c := toEnd_injective (by simp [add_mul])

/-- The canonical ring isomorphism $M(I, R) \simeq \mathrm{End}_{R^{\mathrm{op}}}(I \to_0
R^{\mathrm{op}})$ between the ring of column-finite `(I × I)`-matrices over `R` and the
endomorphism ring of the free `Rᵐᵒᵖ`-module on `I`. -/
noncomputable def ringEquivEnd : ColFinite I R ≃+* Module.End Rᵐᵒᵖ (I →₀ Rᵐᵒᵖ) where
  toFun := toEnd
  invFun := ofEnd
  left_inv := ofEnd_toEnd
  right_inv := toEnd_ofEnd
  map_mul' := toEnd_mul
  map_add' := toEnd_add

@[simp] theorem ringEquivEnd_apply (A : ColFinite I R) : ringEquivEnd A = toEnd A := rfl

@[simp]
theorem ringEquivEnd_symm_apply (T : Module.End Rᵐᵒᵖ (I →₀ Rᵐᵒᵖ)) :
    ringEquivEnd.symm T = ofEnd T := rfl

/-- Canonical `I`-indexed `Rᵐᵒᵖ`-basis of the free module `I →₀ Rᵐᵒᵖ` whose endomorphism ring is
isomorphic to `ColFinite I R` (valid over any ring `R` without rank hypotheses). -/
noncomputable def freeModuleBasis : Module.Basis I Rᵐᵒᵖ (I →₀ Rᵐᵒᵖ) :=
  Finsupp.basisSingleOne

theorem freeModuleBasis_def :
    freeModuleBasis (I := I) (R := R) = Finsupp.basisSingleOne := rfl

@[simp]
theorem freeModuleBasis_apply (i : I) :
    freeModuleBasis (I := I) (R := R) i = Finsupp.single i 1 := by
  simp [freeModuleBasis_def]

/-- Under `StrongRankCondition Rᵐᵒᵖ`, the free `Rᵐᵒᵖ`-module `I →₀ Rᵐᵒᵖ` whose endomorphism ring is
isomorphic to `ColFinite I R` has rank equal to the lifted cardinality of `I`. -/
theorem rank_freeModule_eq_card [StrongRankCondition Rᵐᵒᵖ] :
    Module.rank Rᵐᵒᵖ (I →₀ Rᵐᵒᵖ) = Cardinal.lift.{v} (Cardinal.mk I) := by
  have h := (freeModuleBasis (I := I) (R := R)).mk_eq_rank
  rw [Cardinal.lift_id'.{u, v}, Cardinal.lift_umax.{u, v}] at h
  exact h.symm

end EndEquiv

end ColFinite

end Matrix
