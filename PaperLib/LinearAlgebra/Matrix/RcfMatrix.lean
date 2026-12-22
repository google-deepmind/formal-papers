module

public import PaperLib.LinearAlgebra.Matrix.FinSuppMatrix
public import PaperLib.RingTheory.TwoSidedIdeal.Mul
public import Mathlib.Logic.Equiv.PartialEquiv

/-!
# Row- and Column-Finite Matrices

This module develops the unital ring and algebra `Matrix.RcfMatrix X A` of row- and column-finite
$X \times X$-indexed matrices over $A$, together with elementary matrices, diagonal subset
projections, partial permutation matrices, finitely supported ideals, subset-supported subrings,
structural maps, and finite-index equivalence:

1. **Carrier, supports, and ring/algebra structure**: `Matrix.RcfMatrix X A` with `entry`,
   `finite_row`, `finite_col`, `rowSupport`, `colSupport`, `AddCommGroup`, `SMulZeroClass`,
   `Module R`, `IsScalarTower`, `SMulCommClass`, `NonUnitalSemiring`, `Semiring`, `NonUnitalRing`,
   `Ring`, `Algebra k`, `Nontrivial`, and multiplication entry formulas.
2. **Elementary matrices, transpose, diagonal projections, and partial permutations**: `single`,
   `transpose`, `diagProjSet S`, and `partialPerm f` (`f : PartialEquiv X X`) with composition,
   transpose-symmetry, idempotent projection, and single-matrix action laws.
3. **Finitely supported ideals and subset-supported subrings**: `IsFinSupp`, `finIdeal X A`,
   `finSubideal X I` (preserving `⊤`, `⊥`, order, `⊓`, `⊔`, ideal product `*`, and injectivity for
   `[Nonempty X]`), `IsSupportedOn S`, `finSupportedOn S A`, and `ofFinSupp`.
4. **Structural maps, finite-index equivalence, and witnesses**: `extendByZero`, `restrict`,
   `mapEntry`, `mapEntryAlgHom`, `blockFlatten`, `toMatrixAlgEquiv`, and concrete `[Nontrivial]`
   positive and negative witnesses on `Fin 2`, `ℕ`, and `ℤ`.

## Main declarations

* `Matrix.RcfMatrix`, `Matrix.RcfMatrix.ext`, `Matrix.RcfMatrix.rowSupport`,
  `Matrix.RcfMatrix.colSupport`, `Matrix.RcfMatrix.entry_mul_eq_sum_rowSupport`,
  `Matrix.RcfMatrix.entry_mul_eq_sum_colSupport`, `Matrix.RcfMatrix.entry_mul_eq_finsum`,
  `Matrix.RcfMatrix.entry_mul_eq_sum_of_subset`.
* `Matrix.RcfMatrix.single`, `Matrix.RcfMatrix.single_mul_single`,
  `Matrix.RcfMatrix.mul_single_entry`, `Matrix.RcfMatrix.single_mul_entry`,
  `Matrix.RcfMatrix.single_mul_mul_single`.
* `Matrix.RcfMatrix.transpose`, `Matrix.RcfMatrix.diagProjSet`, `Matrix.RcfMatrix.partialPerm`,
  `Matrix.RcfMatrix.partialPerm_trans`, `Matrix.RcfMatrix.partialPerm_symm`,
  `Matrix.RcfMatrix.partialPerm_mul_symm`, `Matrix.RcfMatrix.symm_mul_partialPerm`.
* `Matrix.RcfMatrix.IsFinSupp`, `Matrix.RcfMatrix.sum_single_of_isFinSupp`,
  `Matrix.RcfMatrix.finIdeal`, `Matrix.RcfMatrix.finSubideal`,
  `Matrix.RcfMatrix.finSubideal_mul`, `Matrix.RcfMatrix.finSubideal_injective`,
  `Matrix.RcfMatrix.IsSupportedOn`, `Matrix.RcfMatrix.finSupportedOn`,
  `Matrix.RcfMatrix.ofFinSupp`, `Matrix.RcfMatrix.range_ofFinSupp`.
* `Matrix.RcfMatrix.extendByZero`, `Matrix.RcfMatrix.restrict`, `Matrix.RcfMatrix.mapEntry`,
  `Matrix.RcfMatrix.mapEntryAlgHom`, `Matrix.RcfMatrix.blockFlatten`,
  `Matrix.RcfMatrix.toMatrixAlgEquiv`.
* `Matrix.RcfMatrix.exists_algEquiv_fin2_int`, `Matrix.RcfMatrix.one_notMem_finIdeal_nat_int`,
  `Matrix.RcfMatrix.finIdeal_nat_int_lt_top`.
-/

@[expose] public section

namespace Matrix

universe u v w

/-! ### Row- and column-finite matrix carrier, supports, elementary matrices, and transpose -/

/-- The type of row- and column-finite $X \times X$-indexed matrices over $A$: functions
`X → X → A` for which every row and every column has only finitely many nonzero entries. -/
structure RcfMatrix (X : Type u) (A : Type v) [Zero A] where
  /-- The `(x, y)` entry of a row- and column-finite matrix. -/
  entry : X → X → A
  /-- Every row contains only finitely many nonzero entries. -/
  finite_row : ∀ x : X, Set.Finite {y : X | entry x y ≠ 0}
  /-- Every column contains only finitely many nonzero entries. -/
  finite_col : ∀ y : X, Set.Finite {x : X | entry x y ≠ 0}

namespace RcfMatrix

section Zero
variable {X : Type u} {A : Type v} [Zero A]

/-- Two row- and column-finite matrices are equal if all their entries coincide. -/
@[ext] theorem ext {M N : RcfMatrix X A} (h : ∀ x y, M.entry x y = N.entry x y) : M = N := by
  cases M; cases N; congr; funext x y; exact h x y

@[simp] theorem entry_mk (f : X → X → A) (hr : ∀ x, Set.Finite {y | f x y ≠ 0})
    (hc : ∀ y, Set.Finite {x | f x y ≠ 0}) (x y : X) : (mk f hr hc).entry x y = f x y := rfl

/-- The zero row- and column-finite matrix. -/
instance instZero : Zero (RcfMatrix X A) where
  zero := ⟨fun _ _ ↦ 0, fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Default inhabitant of `RcfMatrix X A`, given by `0`. -/
instance instInhabited : Inhabited (RcfMatrix X A) := ⟨0⟩

@[simp, grind =] theorem entry_zero (x y : X) : (0 : RcfMatrix X A).entry x y = 0 := rfl

/-- The finite set of column indices where row `x` of `M` is nonzero. -/
noncomputable def rowSupport (M : RcfMatrix X A) (x : X) : Finset X := (M.finite_row x).toFinset

/-- The finite set of row indices where column `y` of `M` is nonzero. -/
noncomputable def colSupport (M : RcfMatrix X A) (y : X) : Finset X := (M.finite_col y).toFinset

theorem rowSupport_def (M : RcfMatrix X A) (x : X) :
    M.rowSupport x = (M.finite_row x).toFinset := rfl

theorem colSupport_def (M : RcfMatrix X A) (y : X) :
    M.colSupport y = (M.finite_col y).toFinset := rfl

@[simp, grind =] theorem mem_rowSupport_iff {M : RcfMatrix X A} {x y : X} :
    y ∈ M.rowSupport x ↔ M.entry x y ≠ 0 := by simp [rowSupport_def]

@[simp, grind =] theorem mem_colSupport_iff {M : RcfMatrix X A} {x y : X} :
    x ∈ M.colSupport y ↔ M.entry x y ≠ 0 := by simp [colSupport_def]

@[simp] theorem rowSupport_zero (x : X) : (0 : RcfMatrix X A).rowSupport x = ∅ := by ext y; simp

@[simp] theorem colSupport_zero (y : X) : (0 : RcfMatrix X A).colSupport y = ∅ := by ext x; simp

/-- Entries outside `M.rowSupport x` vanish in row `x`. -/
theorem entry_eq_zero_of_notMem_rowSupport {M : RcfMatrix X A} {x y : X}
    (hy : y ∉ M.rowSupport x) : M.entry x y = 0 := by
  by_contra h; exact hy (mem_rowSupport_iff.mpr h)

/-- Entries outside `M.colSupport y` vanish in column `y`. -/
theorem entry_eq_zero_of_notMem_colSupport {M : RcfMatrix X A} {x y : X}
    (hx : x ∉ M.colSupport y) : M.entry x y = 0 := by
  by_contra h; exact hx (mem_colSupport_iff.mpr h)

/-- The elementary matrix with entry `a` at position `(x, y)` and `0` elsewhere. -/
noncomputable def single (x y : X) (a : A) : RcfMatrix X A where
  entry i j := @ite _ (x = i ∧ y = j) (Classical.propDecidable _) a 0
  finite_row i := (Set.finite_singleton y).subset fun _ hj ↦ by
    by_contra hne; exact hj (by simp [Ne.symm hne])
  finite_col j := (Set.finite_singleton x).subset fun _ hi ↦ by
    by_contra hne; exact hi (by simp [Ne.symm hne])

@[simp, grind =] theorem entry_single_same (x y : X) (a : A) : (single x y a).entry x y = a := by
  change @ite _ (x = x ∧ y = y) (Classical.propDecidable _) a 0 = a; simp

/-- Evaluating `single x y a` at a distinct index pair `(i, j)` yields `0`. -/
theorem entry_single_of_ne {x y i j : X} (h : (x, y) ≠ (i, j)) (a : A) :
    (single x y a).entry i j = 0 := by
  change @ite _ (x = i ∧ y = j) (Classical.propDecidable _) a 0 = 0
  have h' : ¬(x = i ∧ y = j) := fun hij ↦ h (Prod.ext hij.1 hij.2)
  simp [h']

/-- Entry evaluation formula for the elementary matrix `single x y a`. -/
theorem entry_single [DecidableEq X] (x y i j : X) (a : A) :
    (single x y a).entry i j = if x = i ∧ y = j then a else 0 := by
  by_cases h : x = i ∧ y = j
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [h, entry_single_of_ne (fun hp ↦ h (Prod.mk.inj hp)) a]

@[simp] theorem single_zero (x y : X) : single x y (0 : A) = 0 := by
  classical
  ext i j; simp [entry_single]

/-- For fixed coordinates `(x, y)`, `single x y` is injective in the entry value. -/
theorem single_injective (x y : X) : Function.Injective (single x y : A → RcfMatrix X A) :=
  fun _ _ h ↦ by simpa only [entry_single_same] using congr_arg (fun M ↦ M.entry x y) h

/-- `RcfMatrix X A` is nontrivial whenever `X` is nonempty and `A` is nontrivial. -/
instance instNontrivial [Nonempty X] [Nontrivial A] : Nontrivial (RcfMatrix X A) := by
  obtain ⟨x⟩ := ‹Nonempty X›; obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact ⟨⟨single x x a, single x x b, fun h ↦ hab (single_injective x x h)⟩⟩

/-- The transpose of a row- and column-finite matrix, exchanging rows and columns. -/
def transpose (M : RcfMatrix X A) : RcfMatrix X A where
  entry x y := M.entry y x
  finite_row := M.finite_col
  finite_col := M.finite_row

@[simp, grind =] theorem entry_transpose (M : RcfMatrix X A) (x y : X) :
    M.transpose.entry x y = M.entry y x := rfl

@[simp] theorem transpose_transpose (M : RcfMatrix X A) : M.transpose.transpose = M := rfl

@[simp] theorem transpose_zero : (0 : RcfMatrix X A).transpose = 0 := rfl

@[simp] theorem transpose_single (x y : X) (a : A) : (single x y a).transpose = single y x a := by
  classical
  ext i j; simp only [entry_transpose, entry_single, and_comm]

end Zero

/-! ### Scalar multiplication, additive monoid, additive group, and module structures -/

section SMul
variable {R : Type*} {X : Type u} {A : Type v} [Zero A] [SMulZeroClass R A]

/-- Entrywise zero-preserving scalar multiplication on `RcfMatrix X A`. -/
instance instSMulZeroClass : SMulZeroClass R (RcfMatrix X A) where
  smul r M :=
    { entry := fun x y ↦ r • M.entry x y
      finite_row := fun x ↦ (M.finite_row x).subset fun _ hy h0 ↦ hy (by rw [h0, smul_zero])
      finite_col := fun y ↦ (M.finite_col y).subset fun _ hx h0 ↦ hx (by rw [h0, smul_zero]) }
  smul_zero r := ext fun _ _ ↦ smul_zero r

@[simp, grind =] theorem entry_smul (r : R) (M : RcfMatrix X A) (x y : X) :
    (r • M).entry x y = r • M.entry x y := rfl

@[simp] theorem single_smul (r : R) (x y : X) (a : A) : single x y (r • a) = r • single x y a := by
  classical
  ext i j; by_cases h : x = i ∧ y = j <;> simp [entry_single, h]

@[simp] theorem transpose_smul (r : R) (M : RcfMatrix X A) :
    (r • M).transpose = r • M.transpose := rfl

end SMul

section AddCommMonoid
variable {X : Type u} {A : Type v} [AddCommMonoid A]

/-- Entrywise addition on `RcfMatrix X A`. -/
instance instAdd : Add (RcfMatrix X A) where
  add M N :=
    { entry := fun x y ↦ M.entry x y + N.entry x y
      finite_row := fun x ↦ ((M.finite_row x).union (N.finite_row x)).subset fun _ hy ↦ by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hy (by rw [h.1, h.2, add_zero])
      finite_col := fun y ↦ ((M.finite_col y).union (N.finite_col y)).subset fun _ hx ↦ by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hx (by rw [h.1, h.2, add_zero]) }

@[simp, grind =] theorem entry_add (M N : RcfMatrix X A) (x y : X) :
    (M + N).entry x y = M.entry x y + N.entry x y := rfl

/-- Additive commutative monoid structure on `RcfMatrix X A`. -/
instance instAddCommMonoid : AddCommMonoid (RcfMatrix X A) where
  add_assoc _ _ _ := ext fun _ _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ _ ↦ zero_add _
  add_zero _ := ext fun _ _ ↦ add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := ext fun _ _ ↦ zero_nsmul _
  nsmul_succ n _ := ext fun _ _ ↦ succ_nsmul _ n
  add_comm _ _ := ext fun _ _ ↦ add_comm _ _

@[simp, grind =] theorem entry_sum {ι : Type*} (s : Finset ι) (f : ι → RcfMatrix X A) (x y : X) :
    (∑ i ∈ s, f i).entry x y = ∑ i ∈ s, (f i).entry x y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Elementary matrix formation is additive in the entry value. -/
theorem single_add (x y : X) (a b : A) : single x y (a + b) = single x y a + single x y b := by
  classical
  ext i j; by_cases h : x = i ∧ y = j <;> simp [entry_single, h]

@[simp] theorem transpose_add (M N : RcfMatrix X A) :
    (M + N).transpose = M.transpose + N.transpose := rfl

/-- Left `R`-module structure on `RcfMatrix X A`. -/
instance instModule {R : Type*} [Semiring R] [Module R A] : Module R (RcfMatrix X A) where
  one_smul _ := ext fun _ _ ↦ one_smul R _
  mul_smul _ _ _ := ext fun _ _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ _ ↦ zero_smul R _

end AddCommMonoid

section AddCommGroup
variable {X : Type u} {A : Type v} [AddCommGroup A]

/-- Entrywise negation on `RcfMatrix X A`. -/
instance instNeg : Neg (RcfMatrix X A) where
  neg M :=
    { entry := fun x y ↦ -M.entry x y
      finite_row := fun x ↦ (M.finite_row x).subset fun _ hy h0 ↦ hy (by rw [h0, neg_zero])
      finite_col := fun y ↦ (M.finite_col y).subset fun _ hx h0 ↦ hx (by rw [h0, neg_zero]) }

/-- Entrywise subtraction on `RcfMatrix X A`. -/
instance instSub : Sub (RcfMatrix X A) where
  sub M N :=
    { entry := fun x y ↦ M.entry x y - N.entry x y
      finite_row := fun x ↦ ((M.finite_row x).union (N.finite_row x)).subset fun _ hy ↦ by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hy (by rw [h.1, h.2, sub_zero])
      finite_col := fun y ↦ ((M.finite_col y).union (N.finite_col y)).subset fun _ hx ↦ by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hx (by rw [h.1, h.2, sub_zero]) }

@[simp, grind =] theorem entry_neg (M : RcfMatrix X A) (x y : X) :
    (-M).entry x y = -M.entry x y := rfl

@[simp, grind =] theorem entry_sub (M N : RcfMatrix X A) (x y : X) :
    (M - N).entry x y = M.entry x y - N.entry x y := rfl

/-- Additive commutative group structure on `RcfMatrix X A`. -/
instance instAddCommGroup : AddCommGroup (RcfMatrix X A) where
  sub_eq_add_neg _ _ := ext fun _ _ ↦ sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' _ := ext fun _ _ ↦ zero_zsmul _
  zsmul_succ' n _ := ext fun _ _ ↦ SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := ext fun _ _ ↦ SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := ext fun _ _ ↦ neg_add_cancel _

@[simp] theorem single_neg (x y : X) (a : A) : single x y (-a) = -single x y a := by
  classical
  ext i j; by_cases h : x = i ∧ y = j <;> simp [entry_single, h]

/-- Elementary matrix formation preserves subtraction in the entry value. -/
theorem single_sub (x y : X) (a b : A) : single x y (a - b) = single x y a - single x y b := by
  classical
  ext i j; by_cases h : x = i ∧ y = j <;> simp [entry_single, h]

@[simp] theorem transpose_neg (M : RcfMatrix X A) : (-M).transpose = -M.transpose := rfl

end AddCommGroup

/-! ### Matrix multiplication, identity, ring, and algebra structures -/

section NonUnitalSemiring
variable {X : Type u} {A : Type v} [NonUnitalSemiring A]

/-- Matrix multiplication on `RcfMatrix X A`, summing over row supports. -/
noncomputable instance instMul : Mul (RcfMatrix X A) where
  mul M N :=
    { entry := fun x y ↦ ∑ z ∈ M.rowSupport x, M.entry x z * N.entry z y
      finite_row := fun x ↦ ((M.finite_row x).biUnion fun z _ ↦ N.finite_row z).subset fun _ hy ↦ by
        obtain ⟨z, hz, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
        exact Set.mem_iUnion₂.mpr ⟨z, mem_rowSupport_iff.mp hz,
          fun h0 ↦ hterm (by rw [h0, mul_zero])⟩
      finite_col := fun y ↦ ((N.finite_col y).biUnion fun z _ ↦ M.finite_col z).subset fun _ hx ↦ by
        obtain ⟨z, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        exact Set.mem_iUnion₂.mpr ⟨z, fun h0 ↦ hterm (by rw [h0, mul_zero]),
          fun h0 ↦ hterm (by rw [h0, zero_mul])⟩ }

/-- Entry multiplication formula summed over `M.rowSupport x`. -/
theorem entry_mul_eq_sum_rowSupport (M N : RcfMatrix X A) (x y : X) :
    (M * N).entry x y = ∑ z ∈ M.rowSupport x, M.entry x z * N.entry z y := rfl

/-- Entry multiplication formula summed over any finset `F` containing all nonzero summands. -/
theorem entry_mul_eq_sum_of_subset {M N : RcfMatrix X A} {x y : X} {F : Finset X}
    (hF : ∀ z, M.entry x z * N.entry z y ≠ 0 → z ∈ F) :
    (M * N).entry x y = ∑ z ∈ F, M.entry x z * N.entry z y := by
  classical
  rw [entry_mul_eq_sum_rowSupport]
  have h1 : (∑ z ∈ M.rowSupport x, M.entry x z * N.entry z y) =
      ∑ z ∈ M.rowSupport x ∪ F, M.entry x z * N.entry z y :=
    Finset.sum_subset Finset.subset_union_left fun _ _ hz ↦ by
      rw [entry_eq_zero_of_notMem_rowSupport hz, zero_mul]
  have h2 : (∑ z ∈ F, M.entry x z * N.entry z y) =
      ∑ z ∈ M.rowSupport x ∪ F, M.entry x z * N.entry z y :=
    Finset.sum_subset Finset.subset_union_right fun z _ hz ↦ by
      by_contra hne; exact hz (hF z hne)
  exact h1.trans h2.symm

/-- Entry multiplication formula summed over `N.colSupport y`. -/
theorem entry_mul_eq_sum_colSupport (M N : RcfMatrix X A) (x y : X) :
    (M * N).entry x y = ∑ z ∈ N.colSupport y, M.entry x z * N.entry z y :=
  entry_mul_eq_sum_of_subset fun _ hz ↦
    mem_colSupport_iff.mpr fun h0 ↦ hz (by rw [h0, mul_zero])

/-- Entry multiplication formula expressed as a `finsum` over `X`. -/
theorem entry_mul_eq_finsum (M N : RcfMatrix X A) (x y : X) :
    (M * N).entry x y = ∑ᶠ z : X, M.entry x z * N.entry z y := by
  rw [entry_mul_eq_sum_rowSupport]
  refine (finsum_eq_sum_of_support_subset _ (s := M.rowSupport x) fun z hz ↦ ?_).symm
  rw [Finset.mem_coe, mem_rowSupport_iff]
  exact fun h0 ↦ hz (by dsimp only; rw [h0, zero_mul])

/-- Non-unital semiring structure on `RcfMatrix X A`. -/
noncomputable instance instNonUnitalSemiring : NonUnitalSemiring (RcfMatrix X A) where
  left_distrib _ _ _ := ext fun _ _ ↦ by
    simp only [entry_add, entry_mul_eq_sum_rowSupport, mul_add, Finset.sum_add_distrib]
  right_distrib _ _ _ := ext fun _ _ ↦ by
    rw [entry_add, entry_mul_eq_sum_colSupport, entry_mul_eq_sum_colSupport,
      entry_mul_eq_sum_colSupport, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [entry_add, add_mul]
  zero_mul _ := ext fun _ _ ↦ by simp [entry_mul_eq_sum_rowSupport]
  mul_zero _ := ext fun _ _ ↦ by simp [entry_mul_eq_sum_rowSupport]
  mul_assoc L M N := ext fun x y ↦ by
    rw [entry_mul_eq_sum_colSupport (L * M) N, entry_mul_eq_sum_rowSupport L (M * N)]
    simp_rw [entry_mul_eq_sum_rowSupport L M, entry_mul_eq_sum_colSupport M N,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- Scalar associativity `(r • M) * N = r • (M * N)` on `RcfMatrix X A`. -/
instance instIsScalarTower {R : Type*} [Semiring R] [Module R A] [IsScalarTower R A A] :
    IsScalarTower R (RcfMatrix X A) (RcfMatrix X A) where
  smul_assoc r M N := ext fun _ _ ↦ by
    simp only [smul_eq_mul, entry_smul]
    rw [entry_mul_eq_sum_colSupport, entry_mul_eq_sum_colSupport, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [entry_smul, smul_mul_assoc]

/-- Right scalar commutativity `M * (r • N) = r • (M * N)` on `RcfMatrix X A`. -/
instance instSMulCommClass {R : Type*} [Semiring R] [Module R A] [SMulCommClass R A A] :
    SMulCommClass R (RcfMatrix X A) (RcfMatrix X A) where
  smul_comm r M N := ext fun _ _ ↦ by
    simp only [smul_eq_mul, entry_smul]
    rw [entry_mul_eq_sum_rowSupport, entry_mul_eq_sum_rowSupport, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [entry_smul, mul_smul_comm]

/-- Entry evaluation of right multiplication by an elementary matrix `M * single x y a`. -/
theorem mul_single_entry [DecidableEq X] (M : RcfMatrix X A) (x y : X) (a : A) (i j : X) :
    (M * single x y a).entry i j = if y = j then M.entry i x * a else 0 := by
  rw [entry_mul_eq_sum_of_subset (F := {x}) fun z hz ↦ by
    rw [Finset.mem_singleton]; by_contra hzx
    exact hz (by rw [entry_single_of_ne (fun hp ↦ hzx (Prod.mk.inj hp).1.symm), mul_zero])]
  rw [Finset.sum_singleton, entry_single]; by_cases h : y = j <;> simp [h]

/-- Entry evaluation of left multiplication by an elementary matrix `single x y a * M`. -/
theorem single_mul_entry [DecidableEq X] (x y : X) (a : A) (M : RcfMatrix X A) (i j : X) :
    (single x y a * M).entry i j = if x = i then a * M.entry y j else 0 := by
  rw [entry_mul_eq_sum_of_subset (F := {y}) fun z hz ↦ by
    rw [Finset.mem_singleton]; by_contra hzy
    exact hz (by rw [entry_single_of_ne (fun hp ↦ hzy (Prod.mk.inj hp).2.symm), zero_mul])]
  rw [Finset.sum_singleton, entry_single]; by_cases h : x = i <;> simp [h]

@[simp] theorem single_mul_single_same (x y z : X) (a b : A) :
    single x y a * single y z b = single x z (a * b) := by
  classical
  ext i j; rw [single_mul_entry, entry_single, entry_single]
  by_cases hi : x = i <;> by_cases hj : z = j <;> simp [hi, hj]

/-- The product of two elementary matrices with mismatched inner indices vanishes. -/
theorem single_mul_single_of_ne {x y y' z : X} (h : y ≠ y') (a b : A) :
    single x y a * single y' z b = 0 := by
  classical
  ext i j
  rw [single_mul_entry, entry_zero, entry_single_of_ne (fun hp ↦ h (Prod.mk.inj hp).1.symm),
    mul_zero, ite_self]

/-- Multiplication rule for elementary matrices `single x y a * single y' z b`. -/
theorem single_mul_single [DecidableEq X] (x y y' z : X) (a b : A) :
    single x y a * single y' z b = if y = y' then single x z (a * b) else 0 := by
  by_cases h : y = y'
  · subst h; simp
  · simp [h, single_mul_single_of_ne h]

/-- Sandwiching any matrix `M` between two elementary matrices isolates `M.entry y₁ x₂`. -/
theorem single_mul_mul_single (x₁ y₁ : X) (a : A) (M : RcfMatrix X A) (x₂ y₂ : X) (b : A) :
    single x₁ y₁ a * M * single x₂ y₂ b = single x₁ y₂ (a * M.entry y₁ x₂ * b) := by
  classical
  ext i j; rw [mul_single_entry, single_mul_entry, entry_single]
  by_cases hi : x₁ = i <;> by_cases hj : y₂ = j <;> simp [hi, hj]

end NonUnitalSemiring

section One
variable {X : Type u} {A : Type v} [Zero A] [One A]

/-- The identity matrix in `RcfMatrix X A`, with `1` on the diagonal and `0` off the diagonal. -/
noncomputable instance instOne : One (RcfMatrix X A) where
  one :=
    { entry := fun x y ↦ @ite _ (x = y) (Classical.propDecidable _) 1 0
      finite_row := fun x ↦ (Set.finite_singleton x).subset fun _ hy ↦ by
        by_contra hne; exact hy (by simp [Ne.symm hne])
      finite_col := fun y ↦ (Set.finite_singleton y).subset fun x hx ↦ by
        by_contra hne; rw [Set.mem_singleton_iff] at hne; exact hx (by simp [hne]) }

@[simp, grind =] theorem entry_one_same (x : X) : (1 : RcfMatrix X A).entry x x = 1 := by
  change @ite _ (x = x) (Classical.propDecidable _) 1 0 = 1; simp

/-- Off-diagonal entries of the identity matrix vanish. -/
theorem entry_one_of_ne {x y : X} (h : x ≠ y) : (1 : RcfMatrix X A).entry x y = 0 := by
  change @ite _ (x = y) (Classical.propDecidable _) 1 0 = 0; simp [h]

/-- Entry evaluation formula for the identity matrix `1 : RcfMatrix X A`. -/
theorem entry_one [DecidableEq X] (x y : X) :
    (1 : RcfMatrix X A).entry x y = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h; simp
  · simp [h, entry_one_of_ne h]

@[simp] theorem transpose_one : (1 : RcfMatrix X A).transpose = 1 := by
  classical
  ext x y; simp only [entry_transpose, entry_one, eq_comm]

/-- The diagonal projection matrix with `1` at `(x, x)` for `x ∈ S` and `0` elsewhere. -/
noncomputable def diagProjSet (S : Set X) : RcfMatrix X A where
  entry x y := @ite _ (x = y ∧ x ∈ S) (Classical.propDecidable _) 1 0
  finite_row x := (Set.finite_singleton x).subset fun _ hy ↦ by
    by_contra hne; exact hy (by simp [Ne.symm hne])
  finite_col y := (Set.finite_singleton y).subset fun x hx ↦ by
    by_contra hne; rw [Set.mem_singleton_iff] at hne; exact hx (by simp [hne])

/-- Entry evaluation formula for `diagProjSet S`. -/
theorem entry_diagProjSet (S : Set X) (x y : X) [Decidable (x = y ∧ x ∈ S)] :
    (diagProjSet (A := A) S).entry x y = if x = y ∧ x ∈ S then 1 else 0 := by
  change @ite _ (x = y ∧ x ∈ S) (Classical.propDecidable _) 1 0 = _
  by_cases h : x = y ∧ x ∈ S <;> simp [h]

@[simp] theorem diagProjSet_univ : diagProjSet (A := A) (Set.univ : Set X) = 1 := by
  classical
  ext x y; simp [entry_diagProjSet, entry_one]

@[simp] theorem diagProjSet_empty : diagProjSet (A := A) (∅ : Set X) = 0 := by
  classical
  ext x y; simp [entry_diagProjSet]

/-- The partial permutation matrix associated to `f : PartialEquiv X X`, with entry `1` at
`(x, f x)` for `x ∈ f.source` and `0` elsewhere. -/
noncomputable def partialPerm (f : PartialEquiv X X) : RcfMatrix X A where
  entry x y := @ite _ (x ∈ f.source ∧ f x = y) (Classical.propDecidable _) 1 0
  finite_row x := (Set.finite_singleton (f x)).subset fun _ hy ↦ by
    by_contra hne; exact hy (by simp [Ne.symm hne])
  finite_col y := (Set.finite_singleton (f.symm y)).subset fun x hx ↦ by
    by_contra hne
    have h' : ¬(x ∈ f.source ∧ f x = y) := fun ⟨hxs, hfxy⟩ ↦ hne (by
      rw [Set.mem_singleton_iff, ← hfxy, f.left_inv hxs])
    exact hx (by simp [h'])

/-- Entry evaluation formula for `partialPerm f`. -/
theorem entry_partialPerm (f : PartialEquiv X X) (x y : X) [Decidable (x ∈ f.source ∧ f x = y)] :
    (partialPerm (A := A) f).entry x y = if x ∈ f.source ∧ f x = y then 1 else 0 := by
  change @ite _ (x ∈ f.source ∧ f x = y) (Classical.propDecidable _) 1 0 = _
  by_cases h : x ∈ f.source ∧ f x = y <;> simp [h]

/-- The partial permutation matrix of `f.symm` equals the transpose of `partialPerm f`. -/
theorem partialPerm_symm (f : PartialEquiv X X) :
    partialPerm (A := A) f.symm = (partialPerm f).transpose := by
  classical
  ext x y; rw [entry_transpose, entry_partialPerm, entry_partialPerm]
  have hiff : (x ∈ f.target ∧ f.symm x = y) ↔ (y ∈ f.source ∧ f y = x) :=
    ⟨fun ⟨hxt, hxy⟩ ↦ ⟨hxy ▸ f.map_target hxt, hxy ▸ f.right_inv hxt⟩,
      fun ⟨hys, hyx⟩ ↦ ⟨hyx ▸ f.map_source hys, hyx ▸ f.left_inv hys⟩⟩
  simp [hiff]

end One

section Semiring
variable {X : Type u} {A : Type v} [Semiring A]

/-- Unital semiring structure on `RcfMatrix X A`. -/
noncomputable instance instSemiring : Semiring (RcfMatrix X A) where
  __ := instNonUnitalSemiring
  __ := instOne
  one_mul _ := ext fun x _ ↦ by
    classical
    rw [entry_mul_eq_sum_of_subset (F := {x}) fun z hz ↦ by
      rw [Finset.mem_singleton]; by_contra hzx
      exact hz (by rw [entry_one_of_ne (Ne.symm hzx), zero_mul])]
    simp
  mul_one _ := ext fun _ y ↦ by
    classical
    rw [entry_mul_eq_sum_of_subset (F := {y}) fun z hz ↦ by
      rw [Finset.mem_singleton]; by_contra hzy
      exact hz (by rw [entry_one_of_ne hzy, mul_zero])]
    simp

/-- `k`-algebra structure on `RcfMatrix X A` via scalar multiples of the identity matrix. -/
noncomputable instance instAlgebra {k : Type*} [CommSemiring k] [Algebra k A] :
    Algebra k (RcfMatrix X A) where
  algebraMap :=
    { toFun := fun r ↦ r • (1 : RcfMatrix X A)
      map_one' := one_smul k _
      map_mul' := fun _ _ ↦ by rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_smul]
      map_zero' := zero_smul k _
      map_add' := fun r s ↦ add_smul r s _ }
  commutes' _ _ := by
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, smul_mul_assoc, one_mul,
      mul_smul_comm, mul_one]
  smul_def' _ _ := by
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, smul_mul_assoc, one_mul]

/-- Entry evaluation formula for `algebraMap k (RcfMatrix X A) r`. -/
theorem entry_algebraMap {k : Type*} [CommSemiring k] [Algebra k A] [DecidableEq X]
    (r : k) (x y : X) :
    (algebraMap k (RcfMatrix X A) r).entry x y = if x = y then algebraMap k A r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, entry_smul, entry_one]
  by_cases h : x = y <;> simp [h, Algebra.algebraMap_eq_smul_one]

/-- The product of two diagonal subset projections is the projection onto their intersection. -/
theorem diagProjSet_mul_diagProjSet (S T : Set X) :
    diagProjSet (A := A) S * diagProjSet T = diagProjSet (S ∩ T) := by
  classical
  ext x y
  rw [entry_mul_eq_sum_of_subset (F := {x}) fun z hz ↦ by
    rw [Finset.mem_singleton]; by_contra hzx
    exact hz (by simp [entry_diagProjSet, Ne.symm hzx])]
  rw [Finset.sum_singleton, entry_diagProjSet, entry_diagProjSet, entry_diagProjSet]
  by_cases hxy : x = y
  · subst hxy; by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT]
  · simp [hxy]

@[simp] theorem diagProjSet_mul_self (S : Set X) :
    diagProjSet (A := A) S * diagProjSet S = diagProjSet S := by
  rw [diagProjSet_mul_diagProjSet, Set.inter_self]

/-- Left multiplication of an elementary matrix by `diagProjSet S` filters by `x ∈ S`. -/
theorem diagProjSet_mul_single (S : Set X) (x y : X) (a : A) [Decidable (x ∈ S)] :
    diagProjSet S * single x y a = if x ∈ S then single x y a else 0 := by
  classical
  by_cases hx : x ∈ S
  · simp only [hx, ↓reduceIte]; ext i j; rw [mul_single_entry, entry_diagProjSet, entry_single]
    by_cases hi : x = i
    · subst hi; by_cases hj : y = j <;> simp [hx, hj]
    · simp [hi, Ne.symm hi]
  · simp only [hx, ↓reduceIte]; ext i j; rw [mul_single_entry, entry_diagProjSet, entry_zero]
    by_cases hi : i = x
    · subst hi; simp [hx]
    · simp [hi]

/-- Right multiplication of an elementary matrix by `diagProjSet S` filters by `y ∈ S`. -/
theorem single_mul_diagProjSet (S : Set X) (x y : X) (a : A) [Decidable (y ∈ S)] :
    single x y a * diagProjSet S = if y ∈ S then single x y a else 0 := by
  classical
  by_cases hy : y ∈ S
  · simp only [hy, ↓reduceIte]; ext i j; rw [single_mul_entry, entry_diagProjSet, entry_single]
    by_cases hj : y = j
    · subst hj; by_cases hi : x = i <;> simp [hy, hi]
    · simp [hj]
  · simp only [hy, ↓reduceIte]; ext i j
    rw [single_mul_entry, entry_diagProjSet, entry_zero]; simp [hy]

/-- Diagonal projections onto disjoint sets have zero product. -/
theorem diagProjSet_mul_eq_zero_of_disjoint {S T : Set X} (h : Disjoint S T) :
    diagProjSet (A := A) S * diagProjSet T = 0 := by
  rw [diagProjSet_mul_diagProjSet, h.inter_eq, diagProjSet_empty]

/-- Partial permutation matrix formation is multiplicative with respect to `PartialEquiv.trans`. -/
theorem partialPerm_trans (f g : PartialEquiv X X) :
    partialPerm (A := A) (f.trans g) = partialPerm f * partialPerm g := by
  classical
  ext x y
  rw [entry_mul_eq_sum_of_subset (F := {f x}) fun z hz ↦ by
    rw [Finset.mem_singleton]; by_contra hzf
    exact hz (by simp [entry_partialPerm, Ne.symm hzf])]
  rw [Finset.sum_singleton, entry_partialPerm, entry_partialPerm, entry_partialPerm]
  simp only [PartialEquiv.trans_source, Set.mem_inter_iff, Set.mem_preimage,
    PartialEquiv.trans_apply]
  by_cases hxs : x ∈ f.source <;> by_cases hgs : f x ∈ g.source <;> by_cases hgy : g (f x) = y <;>
    simp [hxs, hgs, hgy]

/-- Right-multiplying `partialPerm f` by `partialPerm f.symm` yields `diagProjSet f.source`. -/
theorem partialPerm_mul_symm (f : PartialEquiv X X) :
    partialPerm (A := A) f * partialPerm f.symm = diagProjSet f.source := by
  classical
  rw [← partialPerm_trans]; ext x y; rw [entry_partialPerm, entry_diagProjSet]
  by_cases hxs : x ∈ f.source
  · simp [hxs, f.map_source hxs, f.left_inv hxs]
  · simp [hxs]

/-- Left-multiplying `partialPerm f` by `partialPerm f.symm` yields `diagProjSet f.target`. -/
theorem symm_mul_partialPerm (f : PartialEquiv X X) :
    partialPerm (A := A) f.symm * partialPerm f = diagProjSet f.target := by
  simpa only [PartialEquiv.symm_symm, PartialEquiv.symm_source] using
    partialPerm_mul_symm (A := A) f.symm

/-- Left action of a partial permutation matrix on an elementary matrix. -/
theorem partialPerm_mul_single (f : PartialEquiv X X) (x y : X) (a : A)
    [Decidable (x ∈ f.target)] :
    partialPerm f * single x y a = if x ∈ f.target then single (f.symm x) y a else 0 := by
  classical
  by_cases hxt : x ∈ f.target
  · simp only [hxt, ↓reduceIte]; ext i j; rw [mul_single_entry, entry_partialPerm, entry_single]
    have hiff : (i ∈ f.source ∧ f i = x) ↔ f.symm x = i :=
      ⟨fun ⟨his, hfi⟩ ↦ hfi ▸ f.left_inv his,
        fun h ↦ ⟨h ▸ f.map_target hxt, h ▸ f.right_inv hxt⟩⟩
    by_cases hi : f.symm x = i <;> by_cases hj : y = j <;> simp [hiff, hi, hj]
  · simp only [hxt, ↓reduceIte]; ext i j; rw [mul_single_entry, entry_partialPerm, entry_zero]
    have hno : ¬(i ∈ f.source ∧ f i = x) := fun ⟨his, hfi⟩ ↦ hxt (hfi ▸ f.map_source his)
    simp [hno]

/-- Right action of a partial permutation matrix on an elementary matrix. -/
theorem single_mul_partialPerm (f : PartialEquiv X X) (x y : X) (a : A)
    [Decidable (y ∈ f.source)] :
    single x y a * partialPerm f = if y ∈ f.source then single x (f y) a else 0 := by
  classical
  by_cases hys : y ∈ f.source
  · simp only [hys, ↓reduceIte]; ext i j; rw [single_mul_entry, entry_partialPerm, entry_single]
    by_cases hi : x = i <;> by_cases hj : f y = j <;> simp [hys, hi, hj]
  · simp only [hys, ↓reduceIte]; ext i j; rw [single_mul_entry, entry_partialPerm, entry_zero]
    simp [hys]

end Semiring

section NonUnitalRing
variable {X : Type u} {A : Type v} [NonUnitalRing A]
/-- Non-unital ring structure on `RcfMatrix X A`. -/
noncomputable instance instNonUnitalRing : NonUnitalRing (RcfMatrix X A) :=
  { instNonUnitalSemiring, instAddCommGroup with }
end NonUnitalRing

section Ring
variable {X : Type u} {A : Type v} [Ring A]
/-- Unital ring structure on `RcfMatrix X A`. -/
noncomputable instance instRing : Ring (RcfMatrix X A) :=
  { instSemiring, instAddCommGroup with }
end Ring

/-! ### Finitely supported matrices, two-sided ideals, and subset-supported subrings -/

section FinSuppPredicate
variable {X : Type u} {A : Type v} [Zero A]

/-- A row- and column-finite matrix is finitely supported if it has only finitely many nonzero
entries across all index pairs `(x, y) : X × X`. -/
def IsFinSupp (M : RcfMatrix X A) : Prop := Set.Finite {p : X × X | M.entry p.1 p.2 ≠ 0}

theorem isFinSupp_def (M : RcfMatrix X A) :
    M.IsFinSupp = Set.Finite {p : X × X | M.entry p.1 p.2 ≠ 0} := rfl

theorem isFinSupp_iff {M : RcfMatrix X A} :
    M.IsFinSupp ↔ Set.Finite {p : X × X | M.entry p.1 p.2 ≠ 0} := Iff.rfl

@[simp] theorem isFinSupp_zero : (0 : RcfMatrix X A).IsFinSupp := by simp [isFinSupp_iff]

@[simp] theorem isFinSupp_single (x y : X) (a : A) : (single x y a).IsFinSupp :=
  (Set.finite_singleton (x, y)).subset fun _ hp ↦ by
    by_contra hne; exact hp (entry_single_of_ne (Ne.symm hne) a)

/-- Scalar multiplication preserves finite support. -/
theorem IsFinSupp.smul {R : Type*} [SMulZeroClass R A] (r : R) {M : RcfMatrix X A}
    (hM : M.IsFinSupp) : (r • M).IsFinSupp :=
  hM.subset fun _ hp h0 ↦ hp (by rw [entry_smul, h0, smul_zero])

/-- Every matrix over a finite index type has finite support. -/
theorem isFinSupp_of_finite [Finite X] (M : RcfMatrix X A) : M.IsFinSupp := Set.toFinite _

/-- A matrix `M` is supported on a subset `S : Set X` if every nonzero entry lies in `S × S`. -/
def IsSupportedOn (S : Set X) (M : RcfMatrix X A) : Prop :=
  ∀ x y, M.entry x y ≠ 0 → x ∈ S ∧ y ∈ S

theorem isSupportedOn_def (S : Set X) (M : RcfMatrix X A) :
    M.IsSupportedOn S = (∀ x y, M.entry x y ≠ 0 → x ∈ S ∧ y ∈ S) := rfl

theorem isSupportedOn_iff {S : Set X} {M : RcfMatrix X A} :
    M.IsSupportedOn S ↔ ∀ x y, M.entry x y ≠ 0 → x ∈ S ∧ y ∈ S := Iff.rfl

@[simp] theorem isSupportedOn_zero (S : Set X) : (0 : RcfMatrix X A).IsSupportedOn S :=
  fun _ _ h ↦ (h rfl).elim

/-- Scalar multiplication preserves support inside `S`. -/
theorem IsSupportedOn.smul {R : Type*} [SMulZeroClass R A] {S : Set X} (r : R)
    {M : RcfMatrix X A} (hM : M.IsSupportedOn S) : (r • M).IsSupportedOn S :=
  fun x y h ↦ hM x y fun h0 ↦ h (by rw [entry_smul, h0, smul_zero])

/-- `single x y a` is supported on `S` whenever `x ∈ S` and `y ∈ S`. -/
theorem isSupportedOn_single {S : Set X} {x y : X} (hx : x ∈ S) (hy : y ∈ S) (a : A) :
    (single x y a).IsSupportedOn S := by
  intro i j hij
  have h : (x, y) = (i, j) := by by_contra hne; exact hij (entry_single_of_ne hne a)
  rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨hx, hy⟩

end FinSuppPredicate

section FinSuppAdd
variable {X : Type u} {A : Type v} [AddCommMonoid A]

/-- Addition preserves finite support. -/
theorem IsFinSupp.add {M N : RcfMatrix X A} (hM : M.IsFinSupp) (hN : N.IsFinSupp) :
    (M + N).IsFinSupp :=
  (hM.union hN).subset fun _ hp ↦ by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hp (by rw [entry_add, h.1, h.2, add_zero])

/-- Addition preserves support inside `S`. -/
theorem IsSupportedOn.add {S : Set X} {M N : RcfMatrix X A}
    (hM : M.IsSupportedOn S) (hN : N.IsSupportedOn S) : (M + N).IsSupportedOn S := by
  intro x y h
  by_cases hMx : M.entry x y = 0
  · exact hN x y fun hNx ↦ h (by rw [entry_add, hMx, hNx, add_zero])
  · exact hM x y hMx

/-- Every finitely supported matrix equals the finite sum of its elementary matrices over its
support. -/
theorem sum_single_of_isFinSupp {M : RcfMatrix X A} (hM : M.IsFinSupp) :
    (∑ p ∈ hM.toFinset, single p.1 p.2 (M.entry p.1 p.2)) = M := by
  classical
  ext x y; rw [entry_sum]
  by_cases hxy : M.entry x y = 0
  · rw [hxy]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpne : M.entry p.1 p.2 ≠ 0 := (Set.Finite.mem_toFinset hM).mp hp
    exact entry_single_of_ne (fun h ↦ hpne (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hxy)) _
  · have hmem : (x, y) ∈ hM.toFinset := (Set.Finite.mem_toFinset hM).mpr hxy
    rw [Finset.sum_eq_single (x, y) (fun _ _ hne ↦ entry_single_of_ne hne _)
      (fun h ↦ (h hmem).elim)]
    exact entry_single_same x y (M.entry x y)

end FinSuppAdd

section FinSuppGroup
variable {X : Type u} {A : Type v} [AddCommGroup A]

/-- Negation preserves finite support. -/
theorem IsFinSupp.neg {M : RcfMatrix X A} (hM : M.IsFinSupp) : (-M).IsFinSupp :=
  hM.subset fun _ hp h0 ↦ hp (by rw [entry_neg, h0, neg_zero])

/-- Subtraction preserves finite support. -/
theorem IsFinSupp.sub {M N : RcfMatrix X A} (hM : M.IsFinSupp) (hN : N.IsFinSupp) :
    (M - N).IsFinSupp := by rw [sub_eq_add_neg]; exact hM.add hN.neg

/-- Negation preserves support inside `S`. -/
theorem IsSupportedOn.neg {S : Set X} {M : RcfMatrix X A} (hM : M.IsSupportedOn S) :
    (-M).IsSupportedOn S :=
  fun x y h ↦ hM x y fun h0 ↦ h (by rw [entry_neg, h0, neg_zero])

/-- Subtraction preserves support inside `S`. -/
theorem IsSupportedOn.sub {S : Set X} {M N : RcfMatrix X A}
    (hM : M.IsSupportedOn S) (hN : N.IsSupportedOn S) : (M - N).IsSupportedOn S := by
  rw [sub_eq_add_neg]; exact hM.add hN.neg

end FinSuppGroup

section FinSuppMul
variable {X : Type u} {A : Type v} [NonUnitalSemiring A]

/-- Left multiplication by an arbitrary row- and column-finite matrix preserves finite support. -/
theorem IsFinSupp.mul_left (L : RcfMatrix X A) {M : RcfMatrix X A} (hM : M.IsFinSupp) :
    (L * M).IsFinSupp := by
  refine (hM.biUnion fun q _ ↦ (L.finite_col q.1).image fun x ↦ (x, q.2)).subset fun p hp ↦ ?_
  obtain ⟨z, hz, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  exact Set.mem_iUnion₂.mpr ⟨(z, p.2), fun h0 ↦ hterm (by rw [h0, mul_zero]),
    ⟨p.1, mem_rowSupport_iff.mp hz, rfl⟩⟩

/-- Right multiplication by an arbitrary row- and column-finite matrix preserves finite support. -/
theorem IsFinSupp.mul_right {M : RcfMatrix X A} (hM : M.IsFinSupp) (R : RcfMatrix X A) :
    (M * R).IsFinSupp := by
  refine (hM.biUnion fun q _ ↦ (R.finite_row q.2).image fun y ↦ (q.1, y)).subset fun p hp ↦ ?_
  obtain ⟨z, hz, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  exact Set.mem_iUnion₂.mpr ⟨(p.1, z), mem_rowSupport_iff.mp hz,
    ⟨p.2, fun h0 ↦ hterm (by rw [h0, mul_zero]), rfl⟩⟩

/-- Multiplication preserves support inside `S`. -/
theorem IsSupportedOn.mul {S : Set X} {M N : RcfMatrix X A}
    (hM : M.IsSupportedOn S) (hN : N.IsSupportedOn S) : (M * N).IsSupportedOn S := by
  intro x y hxy
  obtain ⟨z, hz, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  exact ⟨(hM x z (mem_rowSupport_iff.mp hz)).1,
    (hN z y fun h0 ↦ hterm (by rw [h0, mul_zero])).2⟩

private lemma mul_entry_of_finSupp {M' N' : FinSuppMatrix X A} {M N : RcfMatrix X A}
    (hM : ∀ x y, M.entry x y = M'.entry x y) (hN : ∀ x y, N.entry x y = N'.entry x y) (x y : X) :
    (M * N).entry x y = (M' * N').entry x y := by
  rw [FinSuppMatrix.entry_mul]
  rw [entry_mul_eq_sum_of_subset (F := M'.colSupport) fun z hz ↦
    FinSuppMatrix.mem_colSupport_iff.mpr ⟨x, fun h0 ↦ hz (by rw [hM, h0, zero_mul])⟩]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [hM, hN]

/-- The canonical non-unital `k`-algebra embedding `FinSuppMatrix X A →ₙₐ[k] RcfMatrix X A`. -/
noncomputable def ofFinSupp (k : Type*) [Semiring k] [Module k A] :
    FinSuppMatrix X A →ₙₐ[k] RcfMatrix X A where
  toFun M :=
    { entry := M.entry
      finite_row := fun x ↦ M.colSupport.finite_toSet.subset fun _ hy ↦
        Finset.mem_coe.mpr (FinSuppMatrix.mem_colSupport_iff.mpr ⟨x, hy⟩)
      finite_col := fun y ↦ M.rowSupport.finite_toSet.subset fun _ hx ↦
        Finset.mem_coe.mpr (FinSuppMatrix.mem_rowSupport_iff.mpr ⟨y, hx⟩) }
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := by
    exact ext fun x y ↦ (mul_entry_of_finSupp (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) x y).symm

@[simp, grind =] theorem entry_ofFinSupp {k : Type*} [Semiring k] [Module k A]
    (M : FinSuppMatrix X A) (x y : X) : (ofFinSupp k M).entry x y = M.entry x y := rfl

/-- `ofFinSupp k` is injective. -/
theorem ofFinSupp_injective (k : Type*) [Semiring k] [Module k A] :
    Function.Injective (ofFinSupp (X := X) (A := A) k) :=
  fun _ _ h ↦ FinSuppMatrix.ext fun x y ↦ congr_arg (fun T : RcfMatrix X A ↦ T.entry x y) h

@[simp] theorem ofFinSupp_single {k : Type*} [Semiring k] [Module k A] (x y : X) (a : A) :
    ofFinSupp k (FinSuppMatrix.single x y a) = single x y a := by
  classical
  ext i j; rw [entry_ofFinSupp, FinSuppMatrix.entry_single, entry_single]

/-- The range of `ofFinSupp k` is precisely the set of finitely supported matrices in
`RcfMatrix X A`. -/
theorem range_ofFinSupp (k : Type*) [Semiring k] [Module k A] :
    Set.range (ofFinSupp (X := X) (A := A) k) = {M : RcfMatrix X A | M.IsFinSupp} := by
  ext M; refine ⟨?_, ?_⟩
  · rintro ⟨F, rfl⟩
    exact F.toFinsupp.support.finite_toSet.subset fun _ hp ↦
      Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hp)
  · intro hM
    exact ⟨⟨Finsupp.onFinset hM.toFinset (fun p : X × X ↦ M.entry p.1 p.2) fun _ hp ↦
      (Set.Finite.mem_toFinset hM).mpr hp⟩, ext fun _ _ ↦ rfl⟩

end FinSuppMul

section Ideals

/-- The two-sided ideal of finitely supported matrices inside `RcfMatrix X A`. -/
noncomputable def finIdeal (X : Type u) (A : Type v) [NonUnitalRing A] :
    TwoSidedIdeal (RcfMatrix X A) :=
  TwoSidedIdeal.mk' {M : RcfMatrix X A | M.IsFinSupp}
    isFinSupp_zero (fun hM hN ↦ hM.add hN) (fun hM ↦ hM.neg)
    (fun {L _} hM ↦ hM.mul_left L) (fun {_ R} hM ↦ hM.mul_right R)

/-- For a two-sided ideal `I` of `A`, the two-sided ideal of finitely supported matrices in
`RcfMatrix X A` whose entries all lie in `I`. -/
noncomputable def finSubideal (X : Type u) {A : Type v} [NonUnitalRing A] (I : TwoSidedIdeal A) :
    TwoSidedIdeal (RcfMatrix X A) :=
  TwoSidedIdeal.mk' {M : RcfMatrix X A | M.IsFinSupp ∧ ∀ x y, M.entry x y ∈ I}
    ⟨isFinSupp_zero, fun _ _ ↦ I.zero_mem⟩
    (fun ⟨hM, hMI⟩ ⟨hN, hNI⟩ ↦ ⟨hM.add hN, fun x y ↦ I.add_mem (hMI x y) (hNI x y)⟩)
    (fun ⟨hM, hMI⟩ ↦ ⟨hM.neg, fun x y ↦ I.neg_mem (hMI x y)⟩)
    (fun {L _} ⟨hM, hMI⟩ ↦ ⟨hM.mul_left L, fun _ _ ↦
      sum_mem fun _ _ ↦ I.mul_mem_left _ _ (hMI _ _)⟩)
    (fun {_ R} ⟨hM, hMI⟩ ↦ ⟨hM.mul_right R, fun _ _ ↦
      sum_mem fun _ _ ↦ I.mul_mem_right _ _ (hMI _ _)⟩)

/-- The non-unital subring of finitely supported matrices in `RcfMatrix X A` supported on
`S : Set X`. -/
def finSupportedOn {X : Type u} (S : Set X) (A : Type v) [NonUnitalRing A] :
    NonUnitalSubring (RcfMatrix X A) where
  carrier := {M : RcfMatrix X A | M.IsFinSupp ∧ M.IsSupportedOn S}
  zero_mem' := ⟨isFinSupp_zero, isSupportedOn_zero S⟩
  add_mem' hM hN := ⟨hM.1.add hN.1, hM.2.add hN.2⟩
  neg_mem' hM := ⟨hM.1.neg, hM.2.neg⟩
  mul_mem' hM hN := ⟨hM.1.mul_right _, hM.2.mul hN.2⟩

variable {X : Type u} {A : Type v} [NonUnitalRing A]

@[simp, grind =] theorem mem_finIdeal_iff {M : RcfMatrix X A} :
    M ∈ finIdeal X A ↔ M.IsFinSupp :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

@[simp, grind =] theorem mem_finSubideal_iff {I : TwoSidedIdeal A} {M : RcfMatrix X A} :
    M ∈ finSubideal X I ↔ M.IsFinSupp ∧ ∀ x y, M.entry x y ∈ I :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

/-- A matrix unit `single x y a` lies in `finSubideal X I` iff `a ∈ I`. -/
theorem single_mem_finSubideal_iff {I : TwoSidedIdeal A} {x y : X} {a : A} :
    single x y a ∈ finSubideal X I ↔ a ∈ I := by
  classical
  rw [mem_finSubideal_iff]
  refine ⟨fun ⟨_, h⟩ ↦ by simpa only [entry_single_same] using h x y, fun ha ↦
    ⟨isFinSupp_single x y a, fun i j ↦ ?_⟩⟩
  rw [entry_single]; by_cases h : x = i ∧ y = j <;> simp [h, ha, I.zero_mem]

@[simp] theorem finSubideal_top : finSubideal X (⊤ : TwoSidedIdeal A) = finIdeal X A := by
  ext M; simp

@[simp] theorem finSubideal_bot : finSubideal X (⊥ : TwoSidedIdeal A) = ⊥ := by
  ext M; simp only [mem_finSubideal_iff, TwoSidedIdeal.mem_bot]
  exact ⟨fun ⟨_, h⟩ ↦ ext h, fun h ↦ by subst h; simp⟩

/-- `finSubideal X` is monotone in the coefficient ideal. -/
theorem finSubideal_mono {I J : TwoSidedIdeal A} (h : I ≤ J) :
    finSubideal X I ≤ finSubideal X J :=
  fun _ hM ↦ ⟨hM.1, fun x y ↦ h (hM.2 x y)⟩

/-- `finSubideal X` preserves binary infima of two-sided ideals. -/
theorem finSubideal_inf (I J : TwoSidedIdeal A) :
    finSubideal X (I ⊓ J) = finSubideal X I ⊓ finSubideal X J := by
  ext M; simp only [mem_finSubideal_iff, TwoSidedIdeal.mem_inf]
  exact ⟨fun ⟨hM, h⟩ ↦ ⟨⟨hM, fun x y ↦ (h x y).1⟩, ⟨hM, fun x y ↦ (h x y).2⟩⟩,
    fun ⟨⟨hM, hI⟩, ⟨_, hJ⟩⟩ ↦ ⟨hM, fun x y ↦ ⟨hI x y, hJ x y⟩⟩⟩

/-- `finSubideal X` preserves binary suprema of two-sided ideals. -/
theorem finSubideal_sup (I J : TwoSidedIdeal A) :
    finSubideal X (I ⊔ J) = finSubideal X I ⊔ finSubideal X J := by
  refine le_antisymm ?_ (sup_le (finSubideal_mono le_sup_left) (finSubideal_mono le_sup_right))
  intro M hM; rw [mem_finSubideal_iff] at hM; rw [← sum_single_of_isFinSupp hM.1]
  refine sum_mem fun p _ ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ := TwoSidedIdeal.mem_sup.mp (hM.2 p.1 p.2)
  rw [← hab, single_add]
  exact (finSubideal X I ⊔ finSubideal X J).add_mem
    (TwoSidedIdeal.mem_sup_left (single_mem_finSubideal_iff.mpr ha))
    (TwoSidedIdeal.mem_sup_right (single_mem_finSubideal_iff.mpr hb))

/-- `finSubideal X` preserves products of two-sided ideals. -/
theorem finSubideal_mul (I J : TwoSidedIdeal A) :
    finSubideal X (I * J) = finSubideal X I * finSubideal X J := by
  refine le_antisymm ?_ (TwoSidedIdeal.mul_le.mpr fun M hM N hN ↦ ?_)
  · intro M hM; rw [mem_finSubideal_iff] at hM; rw [← sum_single_of_isFinSupp hM.1]
    refine sum_mem fun p _ ↦ TwoSidedIdeal.mul_induction_on (hM.2 p.1 p.2) ?_ ?_ ?_ ?_
    · intro a ha b hb
      rw [← single_mul_single_same p.1 p.1 p.2 a b]
      exact TwoSidedIdeal.mul_mem_mul
        (single_mem_finSubideal_iff.mpr ha) (single_mem_finSubideal_iff.mpr hb)
    · rw [single_zero]; exact (finSubideal X I * finSubideal X J).zero_mem
    · intro _ _ ha hb; rw [single_add]; exact (finSubideal X I * finSubideal X J).add_mem ha hb
    · intro _ ha; rw [single_neg]; exact (finSubideal X I * finSubideal X J).neg_mem ha
  · rw [mem_finSubideal_iff] at hM hN ⊢
    exact ⟨hM.1.mul_right N, fun x y ↦
      sum_mem fun z _ ↦ TwoSidedIdeal.mul_mem_mul (hM.2 x z) (hN.2 z y)⟩

/-- Over a nonempty index type `X`, `finSubideal X` is injective on two-sided ideals of `A`. -/
theorem finSubideal_injective [Nonempty X] : Function.Injective (finSubideal X (A := A)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; intro I J hIJ; ext a
  rw [← single_mem_finSubideal_iff (X := X) (x := x₀) (y := x₀), hIJ, single_mem_finSubideal_iff]

@[simp, grind =] theorem mem_finSupportedOn_iff {S : Set X} {M : RcfMatrix X A} :
    M ∈ finSupportedOn S A ↔ M.IsFinSupp ∧ M.IsSupportedOn S := Iff.rfl

/-- An elementary matrix `single x y a` with `x, y ∈ S` lies in `finSupportedOn S A`. -/
theorem single_mem_finSupportedOn {S : Set X} {x y : X} (hx : x ∈ S) (hy : y ∈ S) (a : A) :
    single x y a ∈ finSupportedOn S A :=
  ⟨isFinSupp_single x y a, isSupportedOn_single hx hy a⟩

end Ideals

/-! ### Extension by zero, restriction, entrywise homs, flattening, and finite equivalence -/

section ExtendRestrict
variable {X : Type u} {A : Type v}

/-- Restricting a row- and column-finite matrix on `X` to a principal submatrix on `Ω : Set X`. -/
def restrict [Zero A] (Ω : Set X) (M : RcfMatrix X A) : RcfMatrix Ω A where
  entry x y := M.entry x.val y.val
  finite_row x := (M.finite_row x.val).preimage Subtype.val_injective.injOn
  finite_col y := (M.finite_col y.val).preimage Subtype.val_injective.injOn

@[simp, grind =] theorem entry_restrict [Zero A] (Ω : Set X) (M : RcfMatrix X A) (x y : Ω) :
    (restrict Ω M).entry x y = M.entry x.val y.val := rfl

private lemma mul_entry_of_extend [NonUnitalSemiring A] {Ω : Set X}
    {M' N' : RcfMatrix Ω A} {M N : RcfMatrix X A}
    (hM : ∀ x y, M.entry x y = @dite _ (x ∈ Ω) (Classical.propDecidable _)
      (fun hx ↦ @dite _ (y ∈ Ω) (Classical.propDecidable _)
        (fun hy ↦ M'.entry ⟨x, hx⟩ ⟨y, hy⟩) (fun _ ↦ 0)) (fun _ ↦ 0))
    (hN : ∀ x y, N.entry x y = @dite _ (x ∈ Ω) (Classical.propDecidable _)
      (fun hx ↦ @dite _ (y ∈ Ω) (Classical.propDecidable _)
        (fun hy ↦ N'.entry ⟨x, hx⟩ ⟨y, hy⟩) (fun _ ↦ 0)) (fun _ ↦ 0))
    (x y : X) :
    (M * N).entry x y = @dite _ (x ∈ Ω) (Classical.propDecidable _)
      (fun hx ↦ @dite _ (y ∈ Ω) (Classical.propDecidable _)
        (fun hy ↦ (M' * N').entry ⟨x, hx⟩ ⟨y, hy⟩) (fun _ ↦ 0)) (fun _ ↦ 0) := by
  by_cases hx : x ∈ Ω
  · by_cases hy : y ∈ Ω
    · simp only [hx, hy, ↓reduceDIte]
      let e : Ω ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
      rw [entry_mul_eq_sum_of_subset (F := (M'.rowSupport ⟨x, hx⟩).map e)]
      · rw [Finset.sum_map, entry_mul_eq_sum_rowSupport]
        exact Finset.sum_congr rfl fun z _ ↦ by
          rw [hM, hN]; simp only [e, Function.Embedding.coeFn_mk, hx, hy, z.property, ↓reduceDIte]
      · intro z hz
        by_cases hzΩ : z ∈ Ω
        · refine Finset.mem_map.mpr ⟨⟨z, hzΩ⟩, mem_rowSupport_iff.mpr fun h0 ↦ hz ?_, rfl⟩
          rw [hM]; simp only [hx, hzΩ, ↓reduceDIte]; rw [h0, zero_mul]
        · exact (hz (by rw [hM]; simp only [hx, hzΩ, ↓reduceDIte, zero_mul])).elim
    · simp only [hx, hy, ↓reduceDIte]; rw [entry_mul_eq_sum_rowSupport]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [hN]; by_cases hz : z ∈ Ω <;> simp only [hz, hy, ↓reduceDIte, mul_zero]
  · simp only [hx, ↓reduceDIte]; rw [entry_mul_eq_sum_rowSupport]
    exact Finset.sum_eq_zero fun z _ ↦ by rw [hM]; simp only [hx, ↓reduceDIte, zero_mul]

/-- Extending a matrix on `Ω : Set X` by zero outside `Ω × Ω`, as a non-unital `k`-algebra
homomorphism `RcfMatrix Ω A →ₙₐ[k] RcfMatrix X A`. -/
noncomputable def extendByZero (k : Type*) [Semiring k] [NonUnitalSemiring A] [Module k A]
    (Ω : Set X) : RcfMatrix Ω A →ₙₐ[k] RcfMatrix X A where
  toFun M :=
    { entry := fun x y ↦ @dite _ (x ∈ Ω) (Classical.propDecidable _)
        (fun hx ↦ @dite _ (y ∈ Ω) (Classical.propDecidable _)
          (fun hy ↦ M.entry ⟨x, hx⟩ ⟨y, hy⟩) (fun _ ↦ 0)) (fun _ ↦ 0)
      finite_row := fun x ↦ by
        by_cases hx : x ∈ Ω
        · refine ((M.finite_row ⟨x, hx⟩).image Subtype.val).subset fun y hy ↦ ?_
          by_cases hyΩ : y ∈ Ω
          · exact ⟨⟨y, hyΩ⟩, by simpa only [Set.mem_ofPred_eq, hx, hyΩ, ↓reduceDIte] using hy, rfl⟩
          · exact (hy (by simp only [hx, hyΩ, ↓reduceDIte])).elim
        · exact Set.finite_empty.subset fun _ hy ↦ (hy (by simp only [hx, ↓reduceDIte])).elim
      finite_col := fun y ↦ by
        by_cases hy : y ∈ Ω
        · refine ((M.finite_col ⟨y, hy⟩).image Subtype.val).subset fun x hx ↦ ?_
          by_cases hxΩ : x ∈ Ω
          · exact ⟨⟨x, hxΩ⟩, by simpa only [Set.mem_ofPred_eq, hxΩ, hy, ↓reduceDIte] using hx, rfl⟩
          · exact (hx (by simp only [hxΩ, ↓reduceDIte])).elim
        · exact Set.finite_empty.subset fun x hx ↦ by
            by_cases hxΩ : x ∈ Ω <;> exact (hx (by simp only [hxΩ, hy, ↓reduceDIte])).elim }
  map_zero' := ext fun x y ↦ by
    by_cases hx : x ∈ Ω
    · by_cases hy : y ∈ Ω <;> simp [hx, hy]
    · simp [hx]
  map_add' _ _ := ext fun x y ↦ by
    by_cases hx : x ∈ Ω
    · by_cases hy : y ∈ Ω <;> simp [hx, hy]
    · simp [hx]
  map_smul' _ _ := ext fun x y ↦ by
    by_cases hx : x ∈ Ω
    · by_cases hy : y ∈ Ω <;> simp [hx, hy]
    · simp [hx]
  map_mul' _ _ := by
    exact ext fun x y ↦ (mul_entry_of_extend (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) x y).symm

/-- Entry evaluation formula for `extendByZero k Ω M`. -/
theorem entry_extendByZero {k : Type*} [Semiring k] [NonUnitalSemiring A] [Module k A]
    (Ω : Set X) (M : RcfMatrix Ω A) (x y : X) [Decidable (x ∈ Ω)] [Decidable (y ∈ Ω)] :
    (extendByZero k Ω M).entry x y =
      if hx : x ∈ Ω then if hy : y ∈ Ω then M.entry ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0 := by
  change @dite _ (x ∈ Ω) (Classical.propDecidable _) _ _ = _
  by_cases hx : x ∈ Ω
  · by_cases hy : y ∈ Ω <;> simp [hx, hy]
  · simp [hx]

@[simp, grind =] theorem entry_extendByZero_of_mem {k : Type*} [Semiring k]
    [NonUnitalSemiring A] [Module k A] {Ω : Set X} (M : RcfMatrix Ω A)
    {x y : X} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    (extendByZero k Ω M).entry x y = M.entry ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  simp [entry_extendByZero, hx, hy]

/-- Restricting an extended matrix back to `Ω` recovers the original matrix. -/
@[simp] theorem restrict_extendByZero (k : Type*) [Semiring k] [NonUnitalSemiring A] [Module k A]
    (Ω : Set X) (M : RcfMatrix Ω A) : restrict Ω (extendByZero k Ω M) = M :=
  ext fun x y ↦ entry_extendByZero_of_mem (k := k) M x.property y.property

/-- `extendByZero k Ω` is injective. -/
theorem extendByZero_injective (k : Type*) [Semiring k] [NonUnitalSemiring A] [Module k A]
    (Ω : Set X) : Function.Injective (extendByZero (A := A) k Ω) :=
  Function.LeftInverse.injective (restrict_extendByZero k Ω)

@[simp] theorem extendByZero_single {k : Type*} [Semiring k] [NonUnitalSemiring A] [Module k A]
    (Ω : Set X) (x y : Ω) (a : A) :
    extendByZero k Ω (single x y a) = single x.val y.val a := by
  classical
  ext i j; rw [entry_extendByZero, entry_single]
  by_cases hi : i ∈ Ω
  · by_cases hj : j ∈ Ω
    · simp [hi, hj, entry_single, Subtype.ext_iff]
    · simp [hi, hj, show y.val ≠ j from fun h ↦ hj (h ▸ y.property)]
  · simp [hi, show x.val ≠ i from fun h ↦ hi (h ▸ x.property)]

/-- Extension by zero preserves and reflects finite support. -/
theorem extendByZero_isFinSupp_iff {k : Type*} [Semiring k] [NonUnitalSemiring A] [Module k A]
    (Ω : Set X) (M : RcfMatrix Ω A) : (extendByZero k Ω M).IsFinSupp ↔ M.IsFinSupp := by
  classical
  have hset : {p : X × X | (extendByZero k Ω M).entry p.1 p.2 ≠ 0} =
      Prod.map Subtype.val Subtype.val '' {p : Ω × Ω | M.entry p.1 p.2 ≠ 0} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
    refine ⟨fun h ↦ ?_, fun ⟨a, b, hab, ha, hb⟩ ↦ by
      subst ha; subst hb; simpa only [entry_extendByZero_of_mem (k :=
          k) M a.property b.property] using hab⟩
    by_cases hx : x ∈ Ω
    · by_cases hy : y ∈ Ω
      · exact ⟨⟨x, hx⟩, ⟨y, hy⟩,
          by simpa only [entry_extendByZero_of_mem (k := k) M hx hy] using h, rfl, rfl⟩
      · exact (h (by simp [entry_extendByZero, hx, hy])).elim
    · exact (h (by simp [entry_extendByZero, hx])).elim
  rw [isFinSupp_iff, isFinSupp_iff, hset]
  exact Set.finite_image_iff (Subtype.val_injective.prodMap Subtype.val_injective).injOn

/-- Every matrix extended by zero from `Ω` is supported on `Ω`. -/
theorem extendByZero_isSupportedOn {k : Type*} [Semiring k] [NonUnitalSemiring A] [Module k A]
    (Ω : Set X) (M : RcfMatrix Ω A) : (extendByZero k Ω M).IsSupportedOn Ω := by
  classical
  intro x y hxy
  by_cases hx : x ∈ Ω
  · by_cases hy : y ∈ Ω
    · exact ⟨hx, hy⟩
    · exact (hxy (by simp [entry_extendByZero, hx, hy])).elim
  · exact (hxy (by simp [entry_extendByZero, hx])).elim

end ExtendRestrict

section MapEntry
variable {X : Type u} {A : Type v} {B : Type w} [Semiring A] [Semiring B]

private lemma mul_entry_of_mapEntry (φ : A →+* B) {M' N' : RcfMatrix X A} {M N : RcfMatrix X B}
    (hM : ∀ x y, M.entry x y = φ (M'.entry x y)) (hN : ∀ x y, N.entry x y = φ (N'.entry x y))
    (x y : X) : (M * N).entry x y = φ ((M' * N').entry x y) := by
  rw [entry_mul_eq_sum_rowSupport M' N', map_sum]
  rw [entry_mul_eq_sum_of_subset (F := M'.rowSupport x) fun z hz ↦
    mem_rowSupport_iff.mpr fun h0 ↦ hz (by rw [hM, h0, map_zero, zero_mul])]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [hM, hN, map_mul]

/-- Applying a ring homomorphism `φ : A →+* B` entrywise induces a ring homomorphism
`RcfMatrix X A →+* RcfMatrix X B`. -/
noncomputable def mapEntry (φ : A →+* B) : RcfMatrix X A →+* RcfMatrix X B where
  toFun M :=
    { entry := fun x y ↦ φ (M.entry x y)
      finite_row := fun x ↦ (M.finite_row x).subset fun _ hy h0 ↦ hy (by rw [h0, map_zero])
      finite_col := fun y ↦ (M.finite_col y).subset fun _ hx h0 ↦ hx (by rw [h0, map_zero]) }
  map_one' := by
    classical
    ext x y; by_cases h : x = y <;> simp [entry_one, h]
  map_mul' _ _ := by
    exact ext fun x y ↦ (mul_entry_of_mapEntry φ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) x y).symm
  map_zero' := ext fun _ _ ↦ map_zero φ
  map_add' _ _ := ext fun _ _ ↦ map_add φ _ _

@[simp, grind =] theorem entry_mapEntry (φ : A →+* B) (M : RcfMatrix X A) (x y : X) :
    (mapEntry φ M).entry x y = φ (M.entry x y) := rfl

@[simp] theorem mapEntry_single (φ : A →+* B) (x y : X) (a : A) :
    mapEntry φ (single x y a) = single x y (φ a) := by
  classical
  ext i j; by_cases h : x = i ∧ y = j <;> simp [entry_single, h]

/-- Entrywise application of a ring homomorphism preserves finite support. -/
theorem mapEntry_isFinSupp (φ : A →+* B) {M : RcfMatrix X A} (hM : M.IsFinSupp) :
    (mapEntry φ M).IsFinSupp :=
  hM.subset fun _ hp h0 ↦ hp (by rw [entry_mapEntry, h0, map_zero])

@[simp] theorem mapEntry_id : mapEntry (RingHom.id A) = RingHom.id (RcfMatrix X A) := by
  ext _ _ _; rfl

theorem mapEntry_comp {C : Type*} [Semiring C] (ψ : B →+* C) (φ : A →+* B) :
    mapEntry (X := X) (ψ.comp φ) = (mapEntry ψ).comp (mapEntry φ) := by
  ext _ _ _; rfl

/-- Applying a `k`-algebra homomorphism `φ : A →ₐ[k] B` entrywise induces a `k`-algebra
homomorphism `RcfMatrix X A →ₐ[k] RcfMatrix X B`. -/
noncomputable def mapEntryAlgHom {k : Type*} [CommSemiring k] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) : RcfMatrix X A →ₐ[k] RcfMatrix X B where
  toRingHom := mapEntry φ.toRingHom
  commutes' r := by
    classical
    ext x y
    change φ ((algebraMap k (RcfMatrix X A) r).entry x y) = _
    rw [entry_algebraMap, entry_algebraMap]
    by_cases h : x = y <;> simp [h]

@[simp, grind =] theorem entry_mapEntryAlgHom {k : Type*} [CommSemiring k]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (M : RcfMatrix X A) (x y : X) :
    (mapEntryAlgHom φ M).entry x y = φ (M.entry x y) := rfl

@[simp] theorem mapEntryAlgHom_single {k : Type*} [CommSemiring k]
    [Algebra k A] [Algebra k B] (φ : A →ₐ[k] B) (x y : X) (a : A) :
    mapEntryAlgHom φ (single x y a) = single x y (φ a) :=
  mapEntry_single φ.toRingHom x y a

end MapEntry

section BlockFlatten
variable {Ω : Type u} {Λ : Type v} {B : Type w} [Semiring B]

private lemma mul_entry_of_blockFlatten {M' N' : RcfMatrix Ω (RcfMatrix Λ B)}
    {M N : RcfMatrix (Ω × Λ) B}
    (hM : ∀ p q, M.entry p q = (M'.entry p.1 q.1).entry p.2 q.2)
    (hN : ∀ p q, N.entry p q = (N'.entry p.1 q.1).entry p.2 q.2) (p q : Ω × Λ) :
    (M * N).entry p q = ((M' * N').entry p.1 q.1).entry p.2 q.2 := by
  classical
  let emb : ∀ ω : Ω, Λ ↪ Ω × Λ := fun ω ↦ ⟨fun l ↦ (ω, l), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let F : Finset (Ω × Λ) :=
    (M'.rowSupport p.1).biUnion fun ω ↦ ((M'.entry p.1 ω).rowSupport p.2).map (emb ω)
  rw [entry_mul_eq_sum_of_subset (F := F)]
  · rw [entry_mul_eq_sum_rowSupport M' N', entry_sum, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Finset.sum_map, entry_mul_eq_sum_rowSupport]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hM, hN]; rfl
    · intro ω _ ω' _ hne
      refine Finset.disjoint_left.mpr fun _ hp hp' ↦ ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hp'
      exact hne (Prod.mk.inj heq).1.symm
  · intro ⟨ω, l⟩ hnz
    have hMe : (M'.entry p.1 ω).entry p.2 l ≠ 0 := fun h0 ↦ hnz (by rw [hM, h0, zero_mul])
    exact Finset.mem_biUnion.mpr ⟨ω, mem_rowSupport_iff.mpr fun h0 ↦ hMe (by rw [h0, entry_zero]),
      Finset.mem_map.mpr ⟨l, mem_rowSupport_iff.mpr hMe, rfl⟩⟩

/-- Flattening a block row- and column-finite matrix `RcfMatrix Ω (RcfMatrix Λ B)` into
`RcfMatrix (Ω × Λ) B`, as an injective `k`-algebra homomorphism. -/
noncomputable def blockFlatten (k : Type*) [CommSemiring k] [Algebra k B] :
    RcfMatrix Ω (RcfMatrix Λ B) →ₐ[k] RcfMatrix (Ω × Λ) B where
  toFun M :=
    { entry := fun p q ↦ (M.entry p.1 q.1).entry p.2 q.2
      finite_row := fun p ↦
        ((M.finite_row p.1).biUnion fun ω _ ↦
          ((M.entry p.1 ω).finite_row p.2).image fun l ↦ (ω, l)).subset fun q hq ↦
          Set.mem_iUnion₂.mpr ⟨q.1, fun h0 ↦ hq (by rw [h0, entry_zero]), ⟨q.2, hq, rfl⟩⟩
      finite_col := fun q ↦
        ((M.finite_col q.1).biUnion fun ω _ ↦
          ((M.entry ω q.1).finite_col q.2).image fun l ↦ (ω, l)).subset fun p hp ↦
          Set.mem_iUnion₂.mpr ⟨p.1, fun h0 ↦ hp (by rw [h0, entry_zero]), ⟨p.2, hp, rfl⟩⟩ }
  map_one' := by
    classical
    ext ⟨ω₁, l₁⟩ ⟨ω₂, l₂⟩
    change ((1 : RcfMatrix Ω (RcfMatrix Λ B)).entry ω₁ ω₂).entry l₁ l₂ = _
    rw [entry_one, entry_one]
    by_cases hω : ω₁ = ω₂
    · subst hω; by_cases hl : l₁ = l₂ <;> simp [hl, entry_one]
    · simp [hω]
  map_mul' _ _ := by
    exact ext fun p q ↦ (mul_entry_of_blockFlatten (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p q).symm
  map_zero' := ext fun _ _ ↦ rfl
  map_add' _ _ := ext fun _ _ ↦ rfl
  commutes' r := by
    classical
    ext ⟨ω₁, l₁⟩ ⟨ω₂, l₂⟩
    change ((algebraMap k (RcfMatrix Ω (RcfMatrix Λ B)) r).entry ω₁ ω₂).entry l₁ l₂ = _
    rw [entry_algebraMap, entry_algebraMap]
    by_cases hω : ω₁ = ω₂
    · subst hω; simp only [↓reduceIte, entry_algebraMap]; by_cases hl : l₁ = l₂ <;> simp [hl]
    · simp [hω]

@[simp, grind =] theorem entry_blockFlatten {k : Type*} [CommSemiring k] [Algebra k B]
    (M : RcfMatrix Ω (RcfMatrix Λ B)) (p q : Ω × Λ) :
    (blockFlatten k M).entry p q = (M.entry p.1 q.1).entry p.2 q.2 := rfl

/-- `blockFlatten k` is injective. -/
theorem blockFlatten_injective (k : Type*) [CommSemiring k] [Algebra k B] :
    Function.Injective (blockFlatten (Ω := Ω) (Λ := Λ) (B := B) k) :=
  fun _ _ h ↦ ext fun ω₁ ω₂ ↦ ext fun l₁ l₂ ↦
    congr_arg (fun T : RcfMatrix (Ω × Λ) B ↦ T.entry (ω₁, l₁) (ω₂, l₂)) h

@[simp] theorem blockFlatten_single_single {k : Type*} [CommSemiring k] [Algebra k B]
    (ω₁ ω₂ : Ω) (l₁ l₂ : Λ) (b : B) :
    blockFlatten k (single ω₁ ω₂ (single l₁ l₂ b)) = single (ω₁, l₁) (ω₂, l₂) b := by
  classical
  ext ⟨ω, l⟩ ⟨ω', l'⟩
  rw [entry_blockFlatten, entry_single, entry_single]
  by_cases hω : ω₁ = ω ∧ ω₂ = ω'
  · rcases hω with ⟨rfl, rfl⟩; simp [entry_single]
  · have hne : ¬((ω₁, l₁) = (ω, l) ∧ (ω₂, l₂) = (ω', l')) :=
      fun h ↦ hω ⟨(Prod.mk.inj h.1).1, (Prod.mk.inj h.2).1⟩
    simp only [hω, hne, ↓reduceIte, entry_zero]

end BlockFlatten

section FiniteEquiv
variable {X : Type u} {A : Type v}

/-- For a finite index type `X`, `RcfMatrix X A` is isomorphic as a `k`-algebra to
`Matrix X X A`. -/
noncomputable def toMatrixAlgEquiv (k : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
    [Fintype X] [DecidableEq X] : RcfMatrix X A ≃ₐ[k] Matrix X X A where
  toFun M := Matrix.of M.entry
  invFun M := ⟨M, fun _ ↦ Set.toFinite _, fun _ ↦ Set.toFinite _⟩
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := by ext _ _; rfl
  map_mul' M N := by ext x y; exact entry_mul_eq_sum_of_subset fun _ _ ↦ Finset.mem_univ _
  map_add' _ _ := by ext _ _; rfl
  map_smul' _ _ := by ext _ _; rfl

@[simp, grind =] theorem toMatrixAlgEquiv_apply {k : Type*} [CommSemiring k] [Semiring A]
    [Algebra k A] [Fintype X] [DecidableEq X] (M : RcfMatrix X A) (x y : X) :
    toMatrixAlgEquiv k M x y = M.entry x y := rfl

@[simp, grind =] theorem toMatrixAlgEquiv_symm_apply {k : Type*} [CommSemiring k] [Semiring A]
    [Algebra k A] [Fintype X] [DecidableEq X] (M : Matrix X X A) (x y : X) :
    ((toMatrixAlgEquiv k).symm M).entry x y = M x y := rfl

/-- Over a finite index type `X`, every matrix is finitely supported so `finIdeal X A = ⊤`. -/
theorem finIdeal_eq_top_of_finite [Finite X] [NonUnitalRing A] : finIdeal X A = ⊤ := by
  ext M; simp [isFinSupp_of_finite]

end FiniteEquiv

/-! ### Non-vacuity and infinite-index sharpness witnesses -/

section Witnesses

/-- Over an infinite index type `X` and nontrivial `MulZeroOneClass` `A`, the identity matrix is
not finitely supported. -/
theorem not_isFinSupp_one_of_infinite {X : Type u} {A : Type v}
    [Infinite X] [MulZeroOneClass A] [Nontrivial A] :
    ¬ (1 : RcfMatrix X A).IsFinSupp := by
  intro hfin
  have huniv : Set.Finite (Set.univ : Set X) :=
    (hfin.image Prod.fst).subset fun x _ ↦ ⟨(x, x), by simp, rfl⟩
  exact Set.infinite_univ huniv

/-- Over an infinite index type `X` and nontrivial ring `A`, `1 ∉ finIdeal X A`. -/
theorem one_notMem_finIdeal_of_infinite {X : Type u} {A : Type v}
    [Infinite X] [Ring A] [Nontrivial A] : (1 : RcfMatrix X A) ∉ finIdeal X A := by
  rw [mem_finIdeal_iff]; exact not_isFinSupp_one_of_infinite

/-- Over an infinite index type `X` and nontrivial ring `A`, `finIdeal X A < ⊤`. -/
theorem finIdeal_lt_top_of_infinite {X : Type u} {A : Type v}
    [Infinite X] [Ring A] [Nontrivial A] : finIdeal X A < ⊤ :=
  lt_top_iff_ne_top.mpr fun h ↦
    one_notMem_finIdeal_of_infinite (by rw [h]; exact TwoSidedIdeal.mem_top (R := RcfMatrix X A))

/-- Concrete nontriviality and finite-index `ℤ`-algebra isomorphism witness for
`RcfMatrix (Fin 2) ℤ ≃ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem exists_algEquiv_fin2_int :
    Nonempty (RcfMatrix (Fin 2) ℤ ≃ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ) ∧
      Nontrivial (RcfMatrix (Fin 2) ℤ) :=
  ⟨⟨toMatrixAlgEquiv ℤ⟩, inferInstance⟩

/-- Concrete negative witness: the identity matrix `1 : RcfMatrix ℕ ℤ` does not lie in
`finIdeal ℕ ℤ`. -/
theorem one_notMem_finIdeal_nat_int : (1 : RcfMatrix ℕ ℤ) ∉ finIdeal ℕ ℤ :=
  one_notMem_finIdeal_of_infinite

/-- Concrete properness witness: `finIdeal ℕ ℤ < ⊤`, with a nonzero element inside
`finIdeal ℕ ℤ`. -/
theorem finIdeal_nat_int_lt_top :
    finIdeal ℕ ℤ < ⊤ ∧ ∃ M : RcfMatrix ℕ ℤ, M ∈ finIdeal ℕ ℤ ∧ M ≠ 0 :=
  ⟨finIdeal_lt_top_of_infinite, single 0 0 1, by simp, fun h ↦ by
    have h0 := congr_arg (fun T : RcfMatrix ℕ ℤ ↦ T.entry 0 0) h
    simp at h0⟩

end Witnesses

end RcfMatrix

end Matrix
