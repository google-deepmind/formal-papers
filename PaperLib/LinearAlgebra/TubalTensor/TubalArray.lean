module

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Third-Order Tubal Tensors: Slices, Tubes, Mode-3 Contractions, and Frobenius Geometry

Foundational algebraic, multilinear, and Euclidean Hilbert-space theory of third-order tubal
tensors `TubalArray n₁ n₂ n₃ α := n₁ → n₂ → n₃ → α` over arbitrary index and scalar types,
supporting dot notation (`A.tube i j`, `A.frontalSlice k`, `A.transpose`, `A.IsFDiagonal`,
`A.mode3Unfold`, `A.mode3Prod M`, `A.facewiseProd B`) and global Frobenius $L^2$ norm and inner
product instances keeping `AddCommGroup`, `Module`, `TopologicalSpace`, and `UniformSpace`
definitionally equal to `Pi`.

## Main declarations

* `TubalArray`, `TubalArray.of`, `TubalArray.map`: carrier, extensionality, and entrywise map.
* `TubalArray.tube`, `TubalArray.ofTubes`, `TubalArray.ofTubesLinearEquiv`,
  `TubalArray.frontalSlice`, `TubalArray.ofFrontalSlices`,
  `TubalArray.ofFrontalSlicesLinearEquiv`: mode-3 tubes and frontal-slice equivalences.
* `TubalArray.transpose`, `TubalArray.transposeLinearEquiv`, `TubalArray.IsFDiagonal`,
  `TubalArray.fDiagonal`: slicewise transposition and `f`-diagonal tensors.
* `TubalArray.mode3Unfold`, `TubalArray.mode3Fold`, `TubalArray.mode3UnfoldLinearEquiv`,
  `TubalArray.colMajorFinPairEquiv`, `TubalArray.mode3UnfoldFin`, `TubalArray.mode3FoldFin`,
  `TubalArray.mode3Prod`, `TubalArray.facewiseProd`: mode-3 matricizations, contractions, bridge
  to `Matrix.modeProd`, and frontal-slice multiplication.
* `TubalArray.instSeminormedAddCommGroup`, `TubalArray.instNormedAddCommGroup`,
  `TubalArray.instNormedSpace`, `TubalArray.instInnerProductSpace`: canonical Frobenius $L^2$
  geometry, slice decompositions, unfolding/transpose/mode-3 isometries, and submultiplicativity.

## References

* Elizabeth Newman, Katherine Keegan, *Optimal Matrix-Mimetic Tensor Algebras via Variable
  Projection*, arXiv:2406.06942 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ComplexConjugate InnerProductSpace

namespace TubalTensor

/-- `TubalArray n₁ n₂ n₃ α` is the type of third-order tubal arrays `n₁ → n₂ → n₃ → α` supporting
canonical Frobenius $L^2$ norm and inner product instances distinct from raw `Pi` $L^\infty$. -/
def TubalArray (n₁ n₂ n₃ α : Type*) : Type _ := n₁ → n₂ → n₃ → α

namespace TubalArray

/-! ### 1. Core Carrier, Extensionality, Pointwise Instances, and `map` -/

section Core
variable {n₁ n₂ n₃ α β γ R S : Type*}

theorem ext_iff {A B : TubalArray n₁ n₂ n₃ α} : (∀ i j k, A i j k = B i j k) ↔ A = B :=
  ⟨fun h ↦ funext fun i ↦ funext fun j ↦ funext (h i j), fun h _ _ _ ↦ by rw [h]⟩

/-- Two third-order tubal tensors are equal if all of their entries coincide. -/
@[ext] theorem ext {A B : TubalArray n₁ n₂ n₃ α} (h : ∀ i j k, A i j k = B i j k) : A = B :=
  ext_iff.mp h

/-- Canonical constructor equivalence casting `n₁ → n₂ → n₃ → α` to `TubalArray n₁ n₂ n₃ α`. -/
def of : (n₁ → n₂ → n₃ → α) ≃ TubalArray n₁ n₂ n₃ α := Equiv.refl _

theorem of_def : (of : (n₁ → n₂ → n₃ → α) ≃ TubalArray n₁ n₂ n₃ α) = Equiv.refl _ := rfl

@[simp, grind =] theorem of_apply (f : n₁ → n₂ → n₃ → α) (i : n₁) (j : n₂) (k : n₃) :
    of f i j k = f i j k := rfl

@[simp] theorem of_symm_apply (A : TubalArray n₁ n₂ n₃ α) (i : n₁) (j : n₂) (k : n₃) :
    of.symm A i j k = A i j k := rfl

/-- Nontriviality when all three index modes are nonempty and `α` is nontrivial. -/
instance instNontrivial [Nonempty n₁] [Nonempty n₂] [Nonempty n₃] [Nontrivial α] :
    Nontrivial (TubalArray n₁ n₂ n₃ α) := Function.nontrivial

/-- Decidable equality on finite third-order tensors with decidable entry equality. -/
instance instDecidableEq [Fintype n₁] [Fintype n₂] [Fintype n₃] [DecidableEq α] :
    DecidableEq (TubalArray n₁ n₂ n₃ α) := Fintype.decidablePiFintype

/-- Entrywise zero tensor. -/
instance instZero [Zero α] : Zero (TubalArray n₁ n₂ n₃ α) :=
  inferInstanceAs (Zero (n₁ → n₂ → n₃ → α))

/-- Entrywise addition of tubal tensors. -/
instance instAdd [Add α] : Add (TubalArray n₁ n₂ n₃ α) :=
  inferInstanceAs (Add (n₁ → n₂ → n₃ → α))

/-- Entrywise negation of tubal tensors. -/
instance instNeg [Neg α] : Neg (TubalArray n₁ n₂ n₃ α) :=
  inferInstanceAs (Neg (n₁ → n₂ → n₃ → α))

/-- Entrywise subtraction of tubal tensors. -/
instance instSub [Sub α] : Sub (TubalArray n₁ n₂ n₃ α) :=
  inferInstanceAs (Sub (n₁ → n₂ → n₃ → α))

/-- Entrywise scalar multiplication on tubal tensors. -/
instance instSMul [SMul R α] : SMul R (TubalArray n₁ n₂ n₃ α) :=
  inferInstanceAs (SMul R (n₁ → n₂ → n₃ → α))

/-- Entrywise additive commutative monoid structure. -/
instance instAddCommMonoid [AddCommMonoid α] : AddCommMonoid (TubalArray n₁ n₂ n₃ α) :=
  inferInstanceAs (AddCommMonoid (n₁ → n₂ → n₃ → α))

/-- Entrywise additive commutative group structure. -/
instance instAddCommGroup [AddCommGroup α] : AddCommGroup (TubalArray n₁ n₂ n₃ α) :=
  inferInstanceAs (AddCommGroup (n₁ → n₂ → n₃ → α))

/-- Commuting scalar actions inherited from `Pi`. -/
instance instSMulCommClass [SMul R α] [SMul S α] [SMulCommClass R S α] :
    SMulCommClass R S (TubalArray n₁ n₂ n₃ α) := Pi.smulCommClass

/-- Scalar tower compatibility inherited from `Pi`. -/
instance instIsScalarTower [SMul R S] [SMul R α] [SMul S α] [IsScalarTower R S α] :
    IsScalarTower R S (TubalArray n₁ n₂ n₃ α) := Pi.isScalarTower

/-- Module structure inherited entrywise from `Pi`. -/
instance instModule [Semiring R] [AddCommMonoid α] [Module R α] :
    Module R (TubalArray n₁ n₂ n₃ α) := inferInstanceAs (Module R (n₁ → n₂ → n₃ → α))

/-- Product topology on `TubalArray n₁ n₂ n₃ α`, definitionally equal to `Pi.topologicalSpace`. -/
instance instTopologicalSpace [TopologicalSpace α] : TopologicalSpace (TubalArray n₁ n₂ n₃ α) :=
  inferInstanceAs (TopologicalSpace (n₁ → n₂ → n₃ → α))

/-- Product uniformity on `TubalArray n₁ n₂ n₃ α`, definitionally equal to `Pi.uniformSpace`. -/
instance instUniformSpace [UniformSpace α] : UniformSpace (TubalArray n₁ n₂ n₃ α) :=
  inferInstanceAs (UniformSpace (n₁ → n₂ → n₃ → α))

/-- Continuity of entrywise addition on `TubalArray`. -/
instance instContinuousAdd [TopologicalSpace α] [Add α] [ContinuousAdd α] :
    ContinuousAdd (TubalArray n₁ n₂ n₃ α) := Pi.continuousAdd

/-- Joint continuity of scalar multiplication on `TubalArray`. -/
instance instContinuousSMul [TopologicalSpace R] [TopologicalSpace α] [SMul R α]
    [ContinuousSMul R α] : ContinuousSMul R (TubalArray n₁ n₂ n₃ α) :=
  inferInstanceAs (ContinuousSMul R (n₁ → n₂ → n₃ → α))

@[simp] theorem zero_apply [Zero α] (i : n₁) (j : n₂) (k : n₃) :
    (0 : TubalArray n₁ n₂ n₃ α) i j k = 0 := rfl

@[simp, grind =] theorem add_apply [Add α] (A B : TubalArray n₁ n₂ n₃ α) (i : n₁) (j : n₂)
    (k : n₃) : (A + B) i j k = A i j k + B i j k := rfl

@[simp, grind =] theorem neg_apply [Neg α] (A : TubalArray n₁ n₂ n₃ α) (i : n₁) (j : n₂)
    (k : n₃) : (-A) i j k = -A i j k := rfl

@[simp, grind =] theorem sub_apply [Sub α] (A B : TubalArray n₁ n₂ n₃ α) (i : n₁) (j : n₂)
    (k : n₃) : (A - B) i j k = A i j k - B i j k := rfl

@[simp, grind =] theorem smul_apply [SMul R α] (r : R) (A : TubalArray n₁ n₂ n₃ α)
    (i : n₁) (j : n₂) (k : n₃) : (r • A) i j k = r • A i j k := rfl

/-- Entrywise application of `f : α → β` to a tubal tensor `A : TubalArray n₁ n₂ n₃ α`. -/
def map (A : TubalArray n₁ n₂ n₃ α) (f : α → β) : TubalArray n₁ n₂ n₃ β :=
  of fun i j k ↦ f (A i j k)

theorem map_def (A : TubalArray n₁ n₂ n₃ α) (f : α → β) :
    A.map f = of fun i j k ↦ f (A i j k) := rfl

@[simp, grind =] theorem map_apply (A : TubalArray n₁ n₂ n₃ α) (f : α → β)
    (i : n₁) (j : n₂) (k : n₃) : A.map f i j k = f (A i j k) := rfl

@[simp] theorem map_id (A : TubalArray n₁ n₂ n₃ α) : A.map id = A := rfl

@[simp] theorem map_map (A : TubalArray n₁ n₂ n₃ α) (f : α → β) (g : β → γ) :
    (A.map f).map g = A.map (g ∘ f) := rfl
end Core

/-! ### 2. Tubes, Frontal Slices, Slicewise Transpose, and `f`-Diagonal Tensors -/

section TubesAndSlices
variable {n₁ n₂ n₃ m α R : Type*}
/-- The `(i, j)` mode-3 fiber (*tube*) `fun k ↦ A i j k` of a tubal tensor `A`. -/
def tube (A : TubalArray n₁ n₂ n₃ α) (i : n₁) (j : n₂) : n₃ → α := fun k ↦ A i j k

theorem tube_def (A : TubalArray n₁ n₂ n₃ α) (i : n₁) (j : n₂) :
    A.tube i j = fun k ↦ A i j k := rfl

@[simp, grind =] theorem tube_apply (A : TubalArray n₁ n₂ n₃ α) (i : n₁) (j : n₂) (k : n₃) :
    A.tube i j k = A i j k := rfl

@[simp] theorem tube_zero [Zero α] (i : n₁) (j : n₂) :
    (0 : TubalArray n₁ n₂ n₃ α).tube i j = 0 := rfl

@[simp, grind =] theorem tube_add [Add α] (A B : TubalArray n₁ n₂ n₃ α) (i : n₁) (j : n₂) :
    (A + B).tube i j = A.tube i j + B.tube i j := rfl

@[simp, grind =] theorem tube_smul [SMul R α] (r : R) (A : TubalArray n₁ n₂ n₃ α) (i : n₁)
    (j : n₂) : (r • A).tube i j = r • A.tube i j := rfl

/-- Two tubal tensors coincide if all of their mode-3 tubes agree. -/
theorem ext_tube {A B : TubalArray n₁ n₂ n₃ α} (h : ∀ i j, A.tube i j = B.tube i j) : A = B :=
  ext fun i j k ↦ congr_fun (h i j) k

/-- Equivalence assembling a matrix of tubes `Matrix n₁ n₂ (n₃ → α)` into a tubal tensor. -/
def ofTubes : Matrix n₁ n₂ (n₃ → α) ≃ TubalArray n₁ n₂ n₃ α :=
  { toFun := fun T ↦ of fun i j k ↦ T i j k, invFun := fun A ↦ Matrix.of fun i j ↦ A.tube i j
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

theorem ofTubes_def (T : Matrix n₁ n₂ (n₃ → α)) : ofTubes T = of fun i j k ↦ T i j k := rfl

@[simp, grind =] theorem ofTubes_apply (T : Matrix n₁ n₂ (n₃ → α)) (i : n₁) (j : n₂) (k : n₃) :
    ofTubes T i j k = T i j k := rfl

@[simp, grind =] theorem ofTubes_symm_apply (A : TubalArray n₁ n₂ n₃ α) (i : n₁) (j : n₂) :
    ofTubes.symm A i j = A.tube i j := rfl

@[simp, grind =] theorem tube_ofTubes (T : Matrix n₁ n₂ (n₃ → α)) (i : n₁) (j : n₂) :
    (ofTubes T).tube i j = T i j := rfl

/-- The `k`-th *frontal slice* `Matrix.of fun i j ↦ A i j k` of a tubal tensor `A`. -/
def frontalSlice (A : TubalArray n₁ n₂ n₃ α) (k : n₃) : Matrix n₁ n₂ α :=
  Matrix.of fun i j ↦ A i j k

theorem frontalSlice_def (A : TubalArray n₁ n₂ n₃ α) (k : n₃) :
    A.frontalSlice k = Matrix.of fun i j ↦ A i j k := rfl

@[simp, grind =] theorem frontalSlice_apply (A : TubalArray n₁ n₂ n₃ α) (k : n₃) (i : n₁)
    (j : n₂) : A.frontalSlice k i j = A i j k := rfl

@[simp] theorem frontalSlice_zero [Zero α] (k : n₃) :
    (0 : TubalArray n₁ n₂ n₃ α).frontalSlice k = 0 := rfl

@[simp, grind =] theorem frontalSlice_add [Add α] (A B : TubalArray n₁ n₂ n₃ α) (k : n₃) :
    (A + B).frontalSlice k = A.frontalSlice k + B.frontalSlice k := rfl

@[simp, grind =] theorem frontalSlice_neg [Neg α] (A : TubalArray n₁ n₂ n₃ α) (k : n₃) :
    (-A).frontalSlice k = -A.frontalSlice k := rfl

@[simp, grind =] theorem frontalSlice_sub [Sub α] (A B : TubalArray n₁ n₂ n₃ α) (k : n₃) :
    (A - B).frontalSlice k = A.frontalSlice k - B.frontalSlice k := rfl

@[simp, grind =] theorem frontalSlice_smul [SMul R α] (r : R) (A : TubalArray n₁ n₂ n₃ α)
    (k : n₃) : (r • A).frontalSlice k = r • A.frontalSlice k := rfl

/-- Frontal-slice extensionality for third-order tubal tensors. -/
theorem ext_frontalSlice {A B : TubalArray n₁ n₂ n₃ α}
    (h : ∀ k, A.frontalSlice k = B.frontalSlice k) : A = B :=
  ext fun i j k ↦ congr_fun (congr_fun (h k) i) j

/-- Equivalence assembling a family of frontal slices `n₃ → Matrix n₁ n₂ α` into a tubal tensor. -/
def ofFrontalSlices : (n₃ → Matrix n₁ n₂ α) ≃ TubalArray n₁ n₂ n₃ α :=
  { toFun := fun S ↦ of fun i j k ↦ S k i j, invFun := fun A k ↦ A.frontalSlice k
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

theorem ofFrontalSlices_def (S : n₃ → Matrix n₁ n₂ α) :
    ofFrontalSlices S = of fun i j k ↦ S k i j := rfl

@[simp, grind =] theorem ofFrontalSlices_apply (S : n₃ → Matrix n₁ n₂ α) (i : n₁) (j : n₂)
    (k : n₃) : ofFrontalSlices S i j k = S k i j := rfl

@[simp, grind =] theorem ofFrontalSlices_symm_apply (A : TubalArray n₁ n₂ n₃ α) (k : n₃) :
    ofFrontalSlices.symm A k = A.frontalSlice k := rfl

@[simp, grind =] theorem frontalSlice_ofFrontalSlices (S : n₃ → Matrix n₁ n₂ α) (k : n₃) :
    (ofFrontalSlices S).frontalSlice k = S k := rfl

/-- Slicewise transpose of a tubal tensor: `(A.transpose).frontalSlice k = (A.frontalSlice k)ᵀ`. -/
def transpose (A : TubalArray n₁ n₂ n₃ α) : TubalArray n₂ n₁ n₃ α := of fun i j k ↦ A j i k

theorem transpose_def (A : TubalArray n₁ n₂ n₃ α) : A.transpose = of fun i j k ↦ A j i k := rfl

@[simp, grind =] theorem transpose_apply (A : TubalArray n₁ n₂ n₃ α) (i : n₂) (j : n₁) (k : n₃) :
    A.transpose i j k = A j i k := rfl

@[simp, grind =] theorem frontalSlice_transpose (A : TubalArray n₁ n₂ n₃ α) (k : n₃) :
    A.transpose.frontalSlice k = (A.frontalSlice k)ᵀ := rfl

@[simp, grind =] theorem tube_transpose (A : TubalArray n₁ n₂ n₃ α) (i : n₂) (j : n₁) :
    A.transpose.tube i j = A.tube j i := rfl

@[simp, grind =] theorem transpose_transpose (A : TubalArray n₁ n₂ n₃ α) :
    A.transpose.transpose = A := rfl

@[simp] theorem transpose_zero [Zero α] : (0 : TubalArray n₁ n₂ n₃ α).transpose = 0 := rfl

@[simp, grind =] theorem transpose_add [Add α] (A B : TubalArray n₁ n₂ n₃ α) :
    (A + B).transpose = A.transpose + B.transpose := rfl

@[simp, grind =] theorem transpose_smul [SMul R α] (r : R) (A : TubalArray n₁ n₂ n₃ α) :
    (r • A).transpose = r • A.transpose := rfl

section LinearEquiv
variable (R) [Semiring R] [AddCommMonoid α] [Module R α]
/-- `TubalArray.ofTubes` bundled as an `R`-linear equivalence. -/
def ofTubesLinearEquiv : Matrix n₁ n₂ (n₃ → α) ≃ₗ[R] TubalArray n₁ n₂ n₃ α :=
  { ofTubes with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem ofTubesLinearEquiv_apply (T : Matrix n₁ n₂ (n₃ → α)) :
    ofTubesLinearEquiv R T = ofTubes T := rfl

@[simp, grind =] theorem ofTubesLinearEquiv_symm_apply (A : TubalArray n₁ n₂ n₃ α) :
    (ofTubesLinearEquiv R).symm A = ofTubes.symm A := rfl

/-- `TubalArray.ofFrontalSlices` bundled as an `R`-linear equivalence. -/
def ofFrontalSlicesLinearEquiv : (n₃ → Matrix n₁ n₂ α) ≃ₗ[R] TubalArray n₁ n₂ n₃ α :=
  { ofFrontalSlices with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem ofFrontalSlicesLinearEquiv_apply (S : n₃ → Matrix n₁ n₂ α) :
    ofFrontalSlicesLinearEquiv R S = ofFrontalSlices S := rfl

@[simp, grind =] theorem ofFrontalSlicesLinearEquiv_symm_apply (A : TubalArray n₁ n₂ n₃ α) :
    (ofFrontalSlicesLinearEquiv R).symm A = ofFrontalSlices.symm A := rfl

/-- Slicewise transposition bundled as an `R`-linear equivalence. -/
def transposeLinearEquiv : TubalArray n₁ n₂ n₃ α ≃ₗ[R] TubalArray n₂ n₁ n₃ α :=
  { toFun := transpose, invFun := transpose, left_inv := transpose_transpose
    right_inv := transpose_transpose, map_add' := transpose_add, map_smul' := transpose_smul }

@[simp, grind =] theorem transposeLinearEquiv_apply (A : TubalArray n₁ n₂ n₃ α) :
    transposeLinearEquiv R A = A.transpose := rfl

@[simp, grind =] theorem transposeLinearEquiv_symm_apply (A : TubalArray n₂ n₁ n₃ α) :
    (transposeLinearEquiv R).symm A = A.transpose := rfl
end LinearEquiv

/-- A third-order tensor `D : TubalArray m m n₃ α` is *`f`-diagonal* if every frontal slice
`D.frontalSlice k` is a diagonal matrix. -/
def IsFDiagonal [Zero α] (D : TubalArray m m n₃ α) : Prop := ∀ k, (D.frontalSlice k).IsDiag

theorem isFDiagonal_def [Zero α] (D : TubalArray m m n₃ α) :
    D.IsFDiagonal = ∀ k, (D.frontalSlice k).IsDiag := rfl

@[simp, grind =] theorem isFDiagonal_iff [Zero α] {D : TubalArray m m n₃ α} :
    D.IsFDiagonal ↔ ∀ k, (D.frontalSlice k).IsDiag := Iff.rfl

theorem isFDiagonal_iff_apply_eq_zero [Zero α] {D : TubalArray m m n₃ α} :
    D.IsFDiagonal ↔ ∀ i j k, i ≠ j → D i j k = 0 :=
  ⟨fun h i j k hij ↦ @h k i j hij, fun h k i j hij ↦ h i j k hij⟩

/-- Tube characterization of `IsFDiagonal`: every off-diagonal tube vanishes. -/
theorem isFDiagonal_iff_tube_eq_zero [Zero α] {D : TubalArray m m n₃ α} :
    D.IsFDiagonal ↔ ∀ i j, i ≠ j → D.tube i j = 0 := by
  rw [isFDiagonal_iff_apply_eq_zero]
  exact ⟨fun h i j hij ↦ funext fun k ↦ h i j k hij,
    fun h i j k hij ↦ congr_fun (h i j hij) k⟩

theorem IsFDiagonal.apply_eq_zero [Zero α] {D : TubalArray m m n₃ α} (hD : D.IsFDiagonal)
    {i j : m} (hij : i ≠ j) (k : n₃) : D i j k = 0 := hD k hij

theorem IsFDiagonal.tube_eq_zero [Zero α] {D : TubalArray m m n₃ α} (hD : D.IsFDiagonal)
    {i j : m} (hij : i ≠ j) : D.tube i j = 0 := isFDiagonal_iff_tube_eq_zero.mp hD i j hij

/-- Canonical `f`-diagonal tensor assembled from diagonal tubes `d : m → n₃ → α`. -/
def fDiagonal [DecidableEq m] [Zero α] (d : m → n₃ → α) : TubalArray m m n₃ α :=
  ofFrontalSlices fun k ↦ Matrix.diagonal fun i ↦ d i k

theorem fDiagonal_def [DecidableEq m] [Zero α] (d : m → n₃ → α) :
    fDiagonal d = ofFrontalSlices fun k ↦ Matrix.diagonal fun i ↦ d i k := rfl

@[simp, grind =] theorem frontalSlice_fDiagonal [DecidableEq m] [Zero α] (d : m → n₃ → α)
    (k : n₃) : (fDiagonal d).frontalSlice k = Matrix.diagonal fun i ↦ d i k := rfl

@[simp, grind =] theorem fDiagonal_apply_eq [DecidableEq m] [Zero α] (d : m → n₃ → α) (i : m)
    (k : n₃) : fDiagonal d i i k = d i k := Matrix.diagonal_apply_eq (fun r ↦ d r k) i

theorem fDiagonal_apply_ne [DecidableEq m] [Zero α] (d : m → n₃ → α) {i j : m} (hij : i ≠ j)
    (k : n₃) : fDiagonal d i j k = 0 := Matrix.diagonal_apply_ne (fun r ↦ d r k) hij

@[simp, grind =] theorem tube_fDiagonal_eq [DecidableEq m] [Zero α] (d : m → n₃ → α) (i : m) :
    (fDiagonal d).tube i i = d i := by ext k; simp

theorem tube_fDiagonal_ne [DecidableEq m] [Zero α] (d : m → n₃ → α) {i j : m} (hij : i ≠ j) :
    (fDiagonal d).tube i j = 0 := by ext k; exact fDiagonal_apply_ne d hij k

/-- Every `fDiagonal d` tensor is `f`-diagonal. -/
theorem isFDiagonal_fDiagonal [DecidableEq m] [Zero α] (d : m → n₃ → α) :
    (fDiagonal d).IsFDiagonal := fun k ↦ Matrix.isDiag_diagonal fun i ↦ d i k

/-- Every `f`-diagonal tensor equals `fDiagonal` of its diagonal tubes `fun i k ↦ D i i k`. -/
theorem IsFDiagonal.eq_fDiagonal [DecidableEq m] [Zero α] {D : TubalArray m m n₃ α}
    (hD : D.IsFDiagonal) : D = fDiagonal fun i k ↦ D i i k :=
  ext_frontalSlice fun k ↦ ((hD k).diagonal_diag).symm

/-- The zero tensor is `f`-diagonal. -/
theorem isFDiagonal_zero [Zero α] : (0 : TubalArray m m n₃ α).IsFDiagonal :=
  fun _ ↦ Matrix.isDiag_zero

/-- `IsFDiagonal` is closed under addition. -/
theorem IsFDiagonal.add [AddZeroClass α] {D₁ D₂ : TubalArray m m n₃ α}
    (h₁ : D₁.IsFDiagonal) (h₂ : D₂.IsFDiagonal) : (D₁ + D₂).IsFDiagonal := fun k ↦ (h₁ k).add (h₂ k)

/-- `IsFDiagonal` is closed under negation. -/
theorem IsFDiagonal.neg [SubtractionMonoid α] {D : TubalArray m m n₃ α}
    (hD : D.IsFDiagonal) : (-D).IsFDiagonal := fun k ↦ (hD k).neg

/-- `IsFDiagonal` is closed under subtraction. -/
theorem IsFDiagonal.sub [SubtractionMonoid α] {D₁ D₂ : TubalArray m m n₃ α}
    (h₁ : D₁.IsFDiagonal) (h₂ : D₂.IsFDiagonal) : (D₁ - D₂).IsFDiagonal := fun k ↦ (h₁ k).sub (h₂ k)

/-- `IsFDiagonal` is closed under scalar multiplication. -/
theorem IsFDiagonal.smul [Zero α] [SMulZeroClass R α] (r : R) {D : TubalArray m m n₃ α}
    (hD : D.IsFDiagonal) : (r • D).IsFDiagonal := fun k ↦ (hD k).smul r

/-- `IsFDiagonal` is closed under slicewise transposition. -/
theorem IsFDiagonal.transpose [Zero α] {D : TubalArray m m n₃ α}
    (hD : D.IsFDiagonal) : D.transpose.IsFDiagonal := fun k ↦ (hD k).transpose
end TubesAndSlices

/-! ### 3. Mode-3 Unfolding, Column-Major Ordering, Mode-3 Product, and Facewise Product -/

section Mode3Unfold
variable {n₁ n₂ n₃ α R : Type*}
/-- General-index mode-3 matricization of `A` into `Matrix n₃ (n₁ × n₂) α`. -/
def mode3Unfold (A : TubalArray n₁ n₂ n₃ α) : Matrix n₃ (n₁ × n₂) α :=
  Matrix.of fun k p ↦ A p.1 p.2 k

theorem mode3Unfold_def (A : TubalArray n₁ n₂ n₃ α) :
    A.mode3Unfold = Matrix.of fun k p ↦ A p.1 p.2 k := rfl

@[simp, grind =] theorem mode3Unfold_apply (A : TubalArray n₁ n₂ n₃ α) (k : n₃) (p : n₁ × n₂) :
    A.mode3Unfold k p = A p.1 p.2 k := rfl

/-- The `(i, j)`-th column of `A.mode3Unfold` is the tube `A.tube i j`. -/
@[simp, grind =] theorem col_mode3Unfold (A : TubalArray n₁ n₂ n₃ α) (i : n₁) (j : n₂) :
    A.mode3Unfold.col (i, j) = A.tube i j := rfl

/-- Inverse mode-3 folding sending `M : Matrix n₃ (n₁ × n₂) α` back to `TubalArray n₁ n₂ n₃ α`. -/
def mode3Fold (M : Matrix n₃ (n₁ × n₂) α) : TubalArray n₁ n₂ n₃ α :=
  of fun i j k ↦ M k (i, j)

theorem mode3Fold_def (M : Matrix n₃ (n₁ × n₂) α) :
    mode3Fold M = of fun i j k ↦ M k (i, j) := rfl

@[simp, grind =] theorem mode3Fold_apply (M : Matrix n₃ (n₁ × n₂) α) (i : n₁) (j : n₂) (k : n₃) :
    mode3Fold M i j k = M k (i, j) := rfl

@[simp, grind =] theorem mode3Fold_mode3Unfold (A : TubalArray n₁ n₂ n₃ α) :
    mode3Fold A.mode3Unfold = A := rfl

@[simp, grind =] theorem mode3Unfold_mode3Fold (M : Matrix n₃ (n₁ × n₂) α) :
    (mode3Fold M).mode3Unfold = M := rfl

@[simp, grind =] theorem mode3Unfold_add [Add α] (A B : TubalArray n₁ n₂ n₃ α) :
    (A + B).mode3Unfold = A.mode3Unfold + B.mode3Unfold := rfl

@[simp, grind =] theorem mode3Unfold_smul [SMul R α] (r : R) (A : TubalArray n₁ n₂ n₃ α) :
    (r • A).mode3Unfold = r • A.mode3Unfold := rfl

/-- Mode-3 unfolding bundled as an `R`-linear equivalence. -/
def mode3UnfoldLinearEquiv (R : Type*) [Semiring R] [AddCommMonoid α] [Module R α] :
    TubalArray n₁ n₂ n₃ α ≃ₗ[R] Matrix n₃ (n₁ × n₂) α :=
  { toFun := mode3Unfold, invFun := mode3Fold, left_inv := mode3Fold_mode3Unfold
    right_inv := mode3Unfold_mode3Fold, map_add' := mode3Unfold_add, map_smul' := mode3Unfold_smul }

@[simp, grind =] theorem mode3UnfoldLinearEquiv_apply (R : Type*) [Semiring R] [AddCommMonoid α]
    [Module R α] (A : TubalArray n₁ n₂ n₃ α) : mode3UnfoldLinearEquiv R A = A.mode3Unfold := rfl

@[simp, grind =] theorem mode3UnfoldLinearEquiv_symm_apply (R : Type*) [Semiring R]
    [AddCommMonoid α] [Module R α] (M : Matrix n₃ (n₁ × n₂) α) :
    (mode3UnfoldLinearEquiv R).symm M = mode3Fold M := rfl
end Mode3Unfold

section Mode3UnfoldFin
variable {m₁ m₂ : ℕ} {n₃ α R : Type*}

/-- Column-major bijection `Fin m₁ × Fin m₂ ≃ Fin (m₁ * m₂)` sending `(i, j) ↦ i + j * m₁`. -/
def colMajorFinPairEquiv : Fin m₁ × Fin m₂ ≃ Fin (m₁ * m₂) where
  toFun p := ⟨p.1.val + p.2.val * m₁, by
    calc p.1.val + p.2.val * m₁ < m₁ + p.2.val * m₁ := Nat.add_lt_add_right p.1.isLt _
      _ = (p.2.val + 1) * m₁ := by ring
      _ ≤ m₂ * m₁ := Nat.mul_le_mul_right m₁ (Nat.succ_le_of_lt p.2.isLt)
      _ = m₁ * m₂ := Nat.mul_comm m₂ m₁⟩
  invFun q :=
    have hq : q.val < m₁ * m₂ := q.isLt
    have hm₁ : 0 < m₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
    (⟨q.val % m₁, Nat.mod_lt q.val hm₁⟩,
      ⟨q.val / m₁, (Nat.div_lt_iff_lt_mul hm₁).mpr (Nat.mul_comm m₁ m₂ ▸ hq)⟩)
  left_inv := fun ⟨i, j⟩ ↦ by
    have hm₁ : 0 < m₁ := Nat.zero_le i.val |>.trans_lt i.isLt
    ext <;> dsimp
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    · rw [Nat.add_mul_div_right _ _ hm₁, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  right_inv q := by ext; dsimp; rw [Nat.mul_comm (q.val / m₁) m₁, Nat.mod_add_div]

@[simp, grind =] theorem val_colMajorFinPairEquiv (i : Fin m₁) (j : Fin m₂) :
    (colMajorFinPairEquiv (i, j)).val = i.val + j.val * m₁ := rfl

/-- One-based index bridge recovering `K(i, j) = i + (j - 1) * m₁`. -/
theorem val_colMajorFinPairEquiv_add_one (i : Fin m₁) (j : Fin m₂) :
    (colMajorFinPairEquiv (i, j)).val + 1 = (i.val + 1) + j.val * m₁ := by
  simp only [val_colMajorFinPairEquiv]; omega

/-- Column-major `Fin`-indexed mode-3 unfolding `Matrix n₃ (Fin (m₁ * m₂)) α`. -/
def mode3UnfoldFin (A : TubalArray (Fin m₁) (Fin m₂) n₃ α) : Matrix n₃ (Fin (m₁ * m₂)) α :=
  Matrix.of fun k q ↦ A (colMajorFinPairEquiv.symm q).1 (colMajorFinPairEquiv.symm q).2 k

theorem mode3UnfoldFin_def (A : TubalArray (Fin m₁) (Fin m₂) n₃ α) :
    A.mode3UnfoldFin = Matrix.of fun k q ↦
      A (colMajorFinPairEquiv.symm q).1 (colMajorFinPairEquiv.symm q).2 k := rfl

@[simp, grind =] theorem mode3UnfoldFin_apply (A : TubalArray (Fin m₁) (Fin m₂) n₃ α) (k : n₃)
    (q : Fin (m₁ * m₂)) :
    A.mode3UnfoldFin k q = A (colMajorFinPairEquiv.symm q).1 (colMajorFinPairEquiv.symm q).2 k :=
  rfl

/-- Evaluating `A.mode3UnfoldFin` at `colMajorFinPairEquiv (i, j)` recovers `A i j k`. -/
@[grind =] theorem mode3UnfoldFin_colMajorFinPairEquiv
    (A : TubalArray (Fin m₁) (Fin m₂) n₃ α) (k : n₃) (i : Fin m₁) (j : Fin m₂) :
    A.mode3UnfoldFin k (colMajorFinPairEquiv (i, j)) = A i j k := by simp [mode3UnfoldFin]

/-- The `colMajorFinPairEquiv (i, j)`-th column of `A.mode3UnfoldFin` equals `A.tube i j`. -/
@[simp, grind =] theorem col_mode3UnfoldFin (A : TubalArray (Fin m₁) (Fin m₂) n₃ α)
    (i : Fin m₁) (j : Fin m₂) :
    A.mode3UnfoldFin.col (colMajorFinPairEquiv (i, j)) = A.tube i j := by ext k; simp

/-- Inverse column-major mode-3 folding from `Matrix n₃ (Fin (m₁ * m₂)) α`. -/
def mode3FoldFin (M : Matrix n₃ (Fin (m₁ * m₂)) α) : TubalArray (Fin m₁) (Fin m₂) n₃ α :=
  of fun i j k ↦ M k (colMajorFinPairEquiv (i, j))

theorem mode3FoldFin_def (M : Matrix n₃ (Fin (m₁ * m₂)) α) :
    mode3FoldFin M = of fun i j k ↦ M k (colMajorFinPairEquiv (i, j)) := rfl

@[simp, grind =] theorem mode3FoldFin_apply (M : Matrix n₃ (Fin (m₁ * m₂)) α)
    (i : Fin m₁) (j : Fin m₂) (k : n₃) :
    mode3FoldFin M i j k = M k (colMajorFinPairEquiv (i, j)) := rfl

@[simp, grind =] theorem mode3FoldFin_mode3UnfoldFin (A : TubalArray (Fin m₁) (Fin m₂) n₃ α) :
    mode3FoldFin A.mode3UnfoldFin = A := by ext i j k; simp

@[simp, grind =] theorem mode3UnfoldFin_mode3FoldFin (M : Matrix n₃ (Fin (m₁ * m₂)) α) :
    (mode3FoldFin M).mode3UnfoldFin = M := by ext k q; simp

/-- Column-major mode-3 unfolding bundled as an `R`-linear equivalence. -/
def mode3UnfoldFinLinearEquiv (R : Type*) [Semiring R] [AddCommMonoid α] [Module R α] :
    TubalArray (Fin m₁) (Fin m₂) n₃ α ≃ₗ[R] Matrix n₃ (Fin (m₁ * m₂)) α :=
  { toFun := mode3UnfoldFin, invFun := mode3FoldFin, left_inv := mode3FoldFin_mode3UnfoldFin
    right_inv := mode3UnfoldFin_mode3FoldFin, map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem mode3UnfoldFinLinearEquiv_apply (R : Type*) [Semiring R]
    [AddCommMonoid α] [Module R α] (A : TubalArray (Fin m₁) (Fin m₂) n₃ α) :
    mode3UnfoldFinLinearEquiv R A = A.mode3UnfoldFin := rfl

@[simp, grind =] theorem mode3UnfoldFinLinearEquiv_symm_apply (R : Type*) [Semiring R]
    [AddCommMonoid α] [Module R α] (M : Matrix n₃ (Fin (m₁ * m₂)) α) :
    (mode3UnfoldFinLinearEquiv R).symm M = mode3FoldFin M := rfl
end Mode3UnfoldFin

section Mode3Prod
section Semiring
variable {n₁ n₂ n₃ p q m R : Type*} [Fintype n₃] [Semiring R]
/-- Mode-3 matrix–tensor product `A ×₃ M := mode3Fold (M * A.mode3Unfold)`. -/
def mode3Prod (A : TubalArray n₁ n₂ n₃ R) (M : Matrix p n₃ R) : TubalArray n₁ n₂ p R :=
  mode3Fold (M * A.mode3Unfold)

theorem mode3Prod_def (A : TubalArray n₁ n₂ n₃ R) (M : Matrix p n₃ R) :
    A.mode3Prod M = mode3Fold (M * A.mode3Unfold) := rfl

/-- Entrywise fiber contraction formula for `TubalArray.mode3Prod`. -/
@[simp, grind =] theorem mode3Prod_apply (A : TubalArray n₁ n₂ n₃ R) (M : Matrix p n₃ R)
    (i : n₁) (j : n₂) (l : p) : (A.mode3Prod M) i j l = ∑ k, M l k * A i j k := by
  simp [mode3Prod, Matrix.mul_apply]

/-- Mode-3 contraction acts on each tube `A.tube i j` by left matrix-vector multiplication. -/
@[simp, grind =] theorem tube_mode3Prod (A : TubalArray n₁ n₂ n₃ R) (M : Matrix p n₃ R)
    (i : n₁) (j : n₂) : (A.mode3Prod M).tube i j = M *ᵥ A.tube i j := by
  ext l; simp [Matrix.mulVec, dotProduct]

/-- Each frontal slice of `A.mode3Prod M` is a linear combination of the frontal slices of `A`. -/
theorem frontalSlice_mode3Prod (A : TubalArray n₁ n₂ n₃ R) (M : Matrix p n₃ R) (l : p) :
    (A.mode3Prod M).frontalSlice l = ∑ k, M l k • A.frontalSlice k := by
  ext i j; simp [Matrix.sum_apply]

/-- Mode-3 unfolding intertwines `A.mode3Prod M` with left matrix multiplication by `M`. -/
@[simp, grind =] theorem mode3Unfold_mode3Prod (A : TubalArray n₁ n₂ n₃ R) (M : Matrix p n₃ R) :
    (A.mode3Prod M).mode3Unfold = M * A.mode3Unfold := rfl

/-- Column-major mode-3 unfolding intertwines `A.mode3Prod M` with left multiplication by `M`. -/
@[simp, grind =] theorem mode3UnfoldFin_mode3Prod {m₁ m₂ : ℕ}
    (A : TubalArray (Fin m₁) (Fin m₂) n₃ R) (M : Matrix p n₃ R) :
    (A.mode3Prod M).mode3UnfoldFin = M * A.mode3UnfoldFin := by ext l q; simp [Matrix.mul_apply]

/-- On `Fin`-indexed spatial modes, `mode3Prod` coincides with folding `M * A.mode3UnfoldFin`. -/
theorem mode3Prod_eq_mode3FoldFin {m₁ m₂ : ℕ} (A : TubalArray (Fin m₁) (Fin m₂) n₃ R)
    (M : Matrix p n₃ R) : A.mode3Prod M = mode3FoldFin (M * A.mode3UnfoldFin) := by
  rw [← mode3UnfoldFin_mode3Prod, mode3FoldFin_mode3UnfoldFin]

/-- Contracting mode 3 by `1` acts as the identity on tubal tensors. -/
@[simp, grind =] theorem mode3Prod_one [DecidableEq n₃] (A : TubalArray n₁ n₂ n₃ R) :
    A.mode3Prod (1 : Matrix n₃ n₃ R) = A := by ext i j k; simp [Matrix.one_apply]

/-- Composition of mode-3 contractions: `(A.mode3Prod M₁).mode3Prod M₂ = A.mode3Prod (M₂ * M₁)`. -/
theorem mode3Prod_mode3Prod [Fintype p] (A : TubalArray n₁ n₂ n₃ R) (M₁ : Matrix p n₃ R)
    (M₂ : Matrix q p R) : (A.mode3Prod M₁).mode3Prod M₂ = A.mode3Prod (M₂ * M₁) := by
  simp [mode3Prod, Matrix.mul_assoc]

@[simp] theorem zero_mode3Prod (M : Matrix p n₃ R) :
    (0 : TubalArray n₁ n₂ n₃ R).mode3Prod M = 0 := by ext i j l; simp

@[simp] theorem mode3Prod_zero (A : TubalArray n₁ n₂ n₃ R) :
    A.mode3Prod (0 : Matrix p n₃ R) = 0 := by ext i j l; simp

theorem add_mode3Prod (A₁ A₂ : TubalArray n₁ n₂ n₃ R) (M : Matrix p n₃ R) :
    (A₁ + A₂).mode3Prod M = A₁.mode3Prod M + A₂.mode3Prod M := by
  ext i j l; simp [mul_add, Finset.sum_add_distrib]

theorem mode3Prod_add (A : TubalArray n₁ n₂ n₃ R) (M₁ M₂ : Matrix p n₃ R) :
    A.mode3Prod (M₁ + M₂) = A.mode3Prod M₁ + A.mode3Prod M₂ := by
  ext i j l; simp [add_mul, Finset.sum_add_distrib]

theorem mode3Prod_smul (A : TubalArray n₁ n₂ n₃ R) (c : R) (M : Matrix p n₃ R) :
    A.mode3Prod (c • M) = c • A.mode3Prod M := by ext i j l; simp [Finset.mul_sum, mul_assoc]

/-- Mode-3 contraction commutes with slicewise transposition. -/
theorem transpose_mode3Prod (A : TubalArray n₁ n₂ n₃ R) (M : Matrix p n₃ R) :
    (A.mode3Prod M).transpose = A.transpose.mode3Prod M := by ext i j l; simp

/-- Mode-3 contraction preserves `IsFDiagonal`. -/
theorem IsFDiagonal.mode3Prod {D : TubalArray m m n₃ R} (hD : D.IsFDiagonal)
    (M : Matrix p n₃ R) : (D.mode3Prod M).IsFDiagonal := by
  rw [isFDiagonal_iff_tube_eq_zero] at hD ⊢
  intro i j hij; rw [tube_mode3Prod, hD i j hij, Matrix.mulVec_zero]

/-- Mode-3 contraction on `fDiagonal d` transforms each diagonal tube by `M *ᵥ d i`. -/
theorem fDiagonal_mode3Prod [DecidableEq m] (d : m → n₃ → R) (M : Matrix p n₃ R) :
    (fDiagonal d).mode3Prod M = fDiagonal fun i ↦ M *ᵥ d i := by
  ext i j l; by_cases hij : i = j
  · subst hij; simp [Matrix.mulVec, dotProduct]
  · rw [(isFDiagonal_fDiagonal d).mode3Prod M |>.apply_eq_zero hij, fDiagonal_apply_ne _ hij]
end Semiring
section CommSemiring
variable {n₁ n₂ n₃ p R : Type*} [Fintype n₃] [CommSemiring R]
theorem smul_mode3Prod (c : R) (A : TubalArray n₁ n₂ n₃ R) (M : Matrix p n₃ R) :
    (c • A).mode3Prod M = c • A.mode3Prod M := by
  ext i j l; simp only [mode3Prod_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `A ↦ A.mode3Prod M` bundled as an `R`-linear map over a commutative semiring `R`. -/
def mode3ProdLinearMap (M : Matrix p n₃ R) :
    TubalArray n₁ n₂ n₃ R →ₗ[R] TubalArray n₁ n₂ p R :=
  { toFun := fun A ↦ A.mode3Prod M, map_add' := fun A₁ A₂ ↦ add_mode3Prod A₁ A₂ M
    map_smul' := fun c A ↦ smul_mode3Prod c A M }

@[simp, grind =] theorem mode3ProdLinearMap_apply (M : Matrix p n₃ R)
    (A : TubalArray n₁ n₂ n₃ R) : mode3ProdLinearMap M A = A.mode3Prod M := rfl
end CommSemiring
section ModeProdBridge
/-- Three-mode coordinate multi-index `(d : Fin 3) → Fin (![m₁, m₂, m₃] d)`. -/
def fin3MultiIndex {m₁ m₂ m₃ : ℕ} (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    (d : Fin 3) → Fin (![m₁, m₂, m₃] d) | 0 => i | 1 => j | 2 => k

/-- Canonical equivalence between `TubalArray (Fin m₁) (Fin m₂) (Fin m₃) α` and `Fin 3` arrays. -/
def equivFin3Array {m₁ m₂ m₃ : ℕ} {α : Type*} :
    TubalArray (Fin m₁) (Fin m₂) (Fin m₃) α ≃ (((d : Fin 3) → Fin (![m₁, m₂, m₃] d)) → α) where
  toFun A idx := A (idx 0) (idx 1) (idx 2)
  invFun G := of fun i j k ↦ G (fin3MultiIndex i j k)
  left_inv _ := rfl
  right_inv G := funext fun idx ↦ congr_arg G (funext fun d ↦ by fin_cases d <;> rfl)

@[simp, grind =] theorem equivFin3Array_apply {m₁ m₂ m₃ : ℕ} {α : Type*}
    (A : TubalArray (Fin m₁) (Fin m₂) (Fin m₃) α) (idx : (d : Fin 3) → Fin (![m₁, m₂, m₃] d)) :
    equivFin3Array A idx = A (idx 0) (idx 1) (idx 2) := rfl

@[simp, grind =] theorem equivFin3Array_symm_apply {m₁ m₂ m₃ : ℕ} {α : Type*}
    (G : ((d : Fin 3) → Fin (![m₁, m₂, m₃] d)) → α) (i : Fin m₁) (j : Fin m₂) (k : Fin m₃) :
    equivFin3Array.symm G i j k = G (fin3MultiIndex i j k) := rfl

/-- Compatibility bridge between `TubalArray.mode3Prod` and `Matrix.modeProd` at mode `2`. -/
theorem mode3Prod_eq_modeProd {m₁ m₂ m₃ p : ℕ} {R : Type*} [CommSemiring R]
    (A : TubalArray (Fin m₁) (Fin m₂) (Fin m₃) R) (M : Matrix (Fin p) (Fin m₃) R)
    (idx : (d : Fin 3) → Fin (Function.update ![m₁, m₂, m₃] 2 p d)) :
    (A.mode3Prod M) (idx 0) (idx 1) (idx 2) =
      Matrix.modeProd (n := ![m₁, m₂, m₃]) 2 M (equivFin3Array A) idx := by
  refine (mode3Prod_apply A M (idx 0) (idx 1) (idx 2)).trans
    (Eq.trans ?_ (Matrix.modeProd_apply (n := ![m₁, m₂, m₃]) 2 M (equivFin3Array A) idx).symm)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h0 : Matrix.updateModeIndex (n := ![m₁, m₂, m₃]) 2 idx k 0 = idx 0 :=
    (Matrix.updateModeIndex_ne (n := ![m₁, m₂, m₃]) (by decide : (0 : Fin 3) ≠ 2) idx k).trans rfl
  have h1 : Matrix.updateModeIndex (n := ![m₁, m₂, m₃]) 2 idx k 1 = idx 1 :=
    (Matrix.updateModeIndex_ne (n := ![m₁, m₂, m₃]) (by decide : (1 : Fin 3) ≠ 2) idx k).trans rfl
  have h2 := Matrix.updateModeIndex_same (n := ![m₁, m₂, m₃]) 2 idx k
  simp only [equivFin3Array_apply, h0, h1, h2]; rfl
end ModeProdBridge
end Mode3Prod

section FacewiseProd
section MulAddCommMonoid
variable {n₁ n₂ n₃ p α : Type*} [Fintype p] [Mul α] [AddCommMonoid α]
/-- Facewise product `A.facewiseProd B` multiplying corresponding frontal slices. -/
def facewiseProd (A : TubalArray n₁ p n₃ α) (B : TubalArray p n₂ n₃ α) :
    TubalArray n₁ n₂ n₃ α := ofFrontalSlices fun k ↦ A.frontalSlice k * B.frontalSlice k

theorem facewiseProd_def (A : TubalArray n₁ p n₃ α) (B : TubalArray p n₂ n₃ α) :
    A.facewiseProd B = ofFrontalSlices fun k ↦ A.frontalSlice k * B.frontalSlice k := rfl

@[simp, grind =] theorem frontalSlice_facewiseProd (A : TubalArray n₁ p n₃ α)
    (B : TubalArray p n₂ n₃ α) (k : n₃) :
    (A.facewiseProd B).frontalSlice k = A.frontalSlice k * B.frontalSlice k := rfl

@[simp, grind =] theorem facewiseProd_apply (A : TubalArray n₁ p n₃ α)
    (B : TubalArray p n₂ n₃ α) (i : n₁) (j : n₂) (k : n₃) :
    (A.facewiseProd B) i j k = ∑ r, A i r k * B r j k := by simp [facewiseProd, Matrix.mul_apply]
end MulAddCommMonoid
section NonUnitalNonAssocSemiring
variable {n₁ n₂ n₃ p m R S : Type*} [Fintype p] [NonUnitalNonAssocSemiring R]
@[simp] theorem zero_facewiseProd (B : TubalArray p n₂ n₃ R) :
    (0 : TubalArray n₁ p n₃ R).facewiseProd B = 0 := ext_frontalSlice fun k ↦ by simp

@[simp] theorem facewiseProd_zero (A : TubalArray n₁ p n₃ R) :
    A.facewiseProd (0 : TubalArray p n₂ n₃ R) = 0 := ext_frontalSlice fun k ↦ by simp

theorem add_facewiseProd (A₁ A₂ : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) :
    (A₁ + A₂).facewiseProd B = A₁.facewiseProd B + A₂.facewiseProd B :=
  ext_frontalSlice fun k ↦ by simp [Matrix.add_mul]

theorem facewiseProd_add (A : TubalArray n₁ p n₃ R) (B₁ B₂ : TubalArray p n₂ n₃ R) :
    A.facewiseProd (B₁ + B₂) = A.facewiseProd B₁ + A.facewiseProd B₂ :=
  ext_frontalSlice fun k ↦ by simp [Matrix.mul_add]

theorem smul_facewiseProd [DistribSMul S R] [IsScalarTower S R R]
    (c : S) (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) :
    (c • A).facewiseProd B = c • A.facewiseProd B := by
  ext i j k; simp [Finset.smul_sum, smul_mul_assoc]

theorem facewiseProd_smul [DistribSMul S R] [SMulCommClass S R R]
    (c : S) (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) :
    A.facewiseProd (c • B) = c • A.facewiseProd B := by
  ext i j k; simp [Finset.smul_sum, mul_smul_comm]

/-- Facewise multiplication of `fDiagonal` tensors multiplies their diagonal tubes entrywise. -/
theorem fDiagonal_facewiseProd_fDiagonal [Fintype m] [DecidableEq m] (d₁ d₂ : m → n₃ → R) :
    (fDiagonal d₁).facewiseProd (fDiagonal d₂) = fDiagonal (d₁ * d₂) :=
  ext_frontalSlice fun k ↦ by simp [Matrix.diagonal_mul_diagonal]

/-- `IsFDiagonal` is closed under facewise multiplication. -/
theorem IsFDiagonal.facewiseProd [Fintype m] {D₁ D₂ : TubalArray m m n₃ R}
    (h₁ : D₁.IsFDiagonal) (h₂ : D₂.IsFDiagonal) : (D₁.facewiseProd D₂).IsFDiagonal := by
  classical
  rw [h₁.eq_fDiagonal, h₂.eq_fDiagonal, fDiagonal_facewiseProd_fDiagonal]
  exact isFDiagonal_fDiagonal _
end NonUnitalNonAssocSemiring
section SemiringAndTranspose
/-- Facewise multiplication is associative. -/
theorem facewiseProd_assoc {n₁ n₂ n₃ p q R : Type*} [Fintype p] [Fintype q] [NonUnitalSemiring R]
    (A : TubalArray n₁ p n₃ R) (B : TubalArray p q n₃ R) (C : TubalArray q n₂ n₃ R) :
    (A.facewiseProd B).facewiseProd C = A.facewiseProd (B.facewiseProd C) :=
  ext_frontalSlice fun k ↦ by simp [Matrix.mul_assoc]

@[simp, grind =] theorem fDiagonal_one_facewiseProd {n₁ n₂ n₃ R : Type*} [Semiring R] [Fintype n₁]
    [DecidableEq n₁] (A : TubalArray n₁ n₂ n₃ R) :
    (fDiagonal (1 : n₁ → n₃ → R)).facewiseProd A = A := ext_frontalSlice fun k ↦ by simp

@[simp, grind =] theorem facewiseProd_fDiagonal_one {n₁ n₂ n₃ R : Type*} [Semiring R] [Fintype n₂]
    [DecidableEq n₂] (A : TubalArray n₁ n₂ n₃ R) :
    A.facewiseProd (fDiagonal (1 : n₂ → n₃ → R)) = A := ext_frontalSlice fun k ↦ by simp

/-- Over a commutative semiring, slicewise transposition reverses facewise multiplication. -/
theorem transpose_facewiseProd {n₁ n₂ n₃ p R : Type*} [Fintype p] [CommSemiring R]
    (A : TubalArray n₁ p n₃ R) (B : TubalArray p n₂ n₃ R) :
    (A.facewiseProd B).transpose = B.transpose.facewiseProd A.transpose :=
  ext_frontalSlice fun k ↦ by simp [Matrix.transpose_mul]
end SemiringAndTranspose
end FacewiseProd

/-! ### 4. Canonical Frobenius $L^2$ Norm and Inner Product Geometry -/

noncomputable section Frobenius
open scoped Matrix.Norms.Frobenius

private lemma matrix_frobenius_norm_sq {m n E : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup E] (M : Matrix m n E) : ‖M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

section Seminormed
variable {n₁ n₂ n₃ E R 𝕜 : Type*} [Fintype n₁] [Fintype n₂] [Fintype n₃]
/-- Canonical Frobenius $L^2$ `SeminormedAddCommGroup` on `TubalArray n₁ n₂ n₃ E` keeping
`AddCommGroup`, `TopologicalSpace`, and `UniformSpace` definitionally equal to `Pi`. -/
instance instSeminormedAddCommGroup [SeminormedAddCommGroup E] :
    SeminormedAddCommGroup (TubalArray n₁ n₂ n₃ E) :=
  fast_instance%
  @PiLp.seminormedAddCommGroupToPi 2 n₁ (fun _ ↦ n₂ → n₃ → E) _ _ fun _ ↦
    @PiLp.seminormedAddCommGroupToPi 2 n₂ (fun _ ↦ n₃ → E) _ _ fun _ ↦
      PiLp.seminormedAddCommGroupToPi 2 (fun _ : n₃ ↦ E)

/-- Canonical Frobenius $L^2$ `NormedAddCommGroup` on `TubalArray n₁ n₂ n₃ E` keeping
`AddCommGroup`, `TopologicalSpace`, and `UniformSpace` definitionally equal to `Pi`. -/
instance instNormedAddCommGroup [NormedAddCommGroup E] :
    NormedAddCommGroup (TubalArray n₁ n₂ n₃ E) :=
  fast_instance%
  @PiLp.normedAddCommGroupToPi 2 n₁ (fun _ ↦ n₂ → n₃ → E) _ _ fun _ ↦
    @PiLp.normedAddCommGroupToPi 2 n₂ (fun _ ↦ n₃ → E) _ _ fun _ ↦
      PiLp.normedAddCommGroupToPi 2 (fun _ : n₃ ↦ E)

theorem nnnorm_def [SeminormedAddCommGroup E] (A : TubalArray n₁ n₂ n₃ E) :
    ‖A‖₊ = (∑ i, ∑ j, ∑ k, ‖A i j k‖₊ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  change ‖WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun k ↦ A i j k‖₊ = _
  simp_rw [PiLp.nnNorm_eq_of_L2, NNReal.sq_sqrt, NNReal.sqrt_eq_rpow, NNReal.rpow_two]

/-- Explicit formula for the Frobenius norm `‖A‖`. -/
theorem norm_def [SeminormedAddCommGroup E] (A : TubalArray n₁ n₂ n₃ E) :
    ‖A‖ = (∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
  congr(($(nnnorm_def A) : ℝ)).trans (by simp [NNReal.coe_sum])

/-- The squared Frobenius norm equals the sum of squared entry norms. -/
theorem norm_sq_eq_sum_norm_sq [SeminormedAddCommGroup E] (A : TubalArray n₁ n₂ n₃ E) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 := by
  rw [norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

/-- Each entry of a tubal tensor is bounded in norm by the Frobenius norm. -/
theorem norm_apply_le [SeminormedAddCommGroup E] (A : TubalArray n₁ n₂ n₃ E)
    (i : n₁) (j : n₂) (k : n₃) : ‖A i j k‖ ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_norm_sq]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i' ↦ ∑ j', ∑ k', ‖A i' j' k'‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (f := fun j' ↦ ∑ k', ‖A i j' k'‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun k' ↦ ‖A i j k'‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)

/-- Bounded scalar multiplication for the Frobenius norm on `TubalArray`. -/
instance instIsBoundedSMul [SeminormedRing R] [SeminormedAddCommGroup E] [Module R E]
    [IsBoundedSMul R E] : IsBoundedSMul R (TubalArray n₁ n₂ n₃ E) :=
  IsBoundedSMul.of_norm_smul_le fun r A ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_eq_sum_norm_sq,
      norm_sq_eq_sum_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [smul_apply, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le r (A i j k)) 2

/-- Exact norm-multiplicative scalar class for the Frobenius norm on `TubalArray`. -/
instance instNormSMulClass [SeminormedRing R] [SeminormedAddCommGroup E] [Module R E]
    [NormSMulClass R E] : NormSMulClass R (TubalArray n₁ n₂ n₃ E) where
  norm_smul r A := by
    refine sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp ?_
    rw [mul_pow]; simp_rw [norm_sq_eq_sum_norm_sq, smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]

/-- Canonical Frobenius `NormedSpace` on `TubalArray n₁ n₂ n₃ E` keeping `Pi.module`. -/
instance instNormedSpace [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (TubalArray n₁ n₂ n₃ E) :=
  { instModule with norm_smul_le := fun r A ↦ (norm_smul r A).le }

/-- Squared Frobenius norm decomposed across frontal slices. -/
theorem norm_sq_eq_sum_frontalSlice [SeminormedAddCommGroup E] (A : TubalArray n₁ n₂ n₃ E) :
    ‖A‖ ^ 2 = ∑ k, ‖A.frontalSlice k‖ ^ 2 := by
  simp_rw [norm_sq_eq_sum_norm_sq, matrix_frobenius_norm_sq, frontalSlice_apply]
  calc ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2
      = ∑ i, ∑ k, ∑ j, ‖A i j k‖ ^ 2 := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ‖A i j k‖ ^ 2 := Finset.sum_comm

/-- The Frobenius norm of each frontal slice is bounded by `‖A‖`. -/
theorem norm_frontalSlice_le [SeminormedAddCommGroup E] (A : TubalArray n₁ n₂ n₃ E) (k : n₃) :
    ‖A.frontalSlice k‖ ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_frontalSlice]
  exact Finset.single_le_sum (f := fun k' ↦ ‖A.frontalSlice k'‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)

/-- General mode-3 unfolding preserves the Frobenius norm. -/
@[simp, grind =] theorem mode3Unfold_norm [SeminormedAddCommGroup E]
    (A : TubalArray n₁ n₂ n₃ E) : ‖A.mode3Unfold‖ = ‖A‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  simp_rw [matrix_frobenius_norm_sq, mode3Unfold_apply, Fintype.sum_prod_type,
    norm_sq_eq_sum_norm_sq]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)

@[simp, grind =] theorem mode3Fold_norm [SeminormedAddCommGroup E] (M : Matrix n₃ (n₁ × n₂) E) :
    ‖mode3Fold M‖ = ‖M‖ := by rw [← mode3Unfold_norm (mode3Fold M), mode3Unfold_mode3Fold]

/-- Column-major `Fin`-indexed mode-3 unfolding preserves the Frobenius norm. -/
@[simp, grind =] theorem mode3UnfoldFin_norm {m₁ m₂ : ℕ} [SeminormedAddCommGroup E]
    (A : TubalArray (Fin m₁) (Fin m₂) n₃ E) : ‖A.mode3UnfoldFin‖ = ‖A‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [matrix_frobenius_norm_sq, ← mode3Unfold_norm A, matrix_frobenius_norm_sq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Equiv.sum_comp colMajorFinPairEquiv fun q ↦ ‖A.mode3UnfoldFin k q‖ ^ 2]
  exact Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ by simp

/-- Slicewise transposition preserves the Frobenius norm. -/
@[simp, grind =] theorem norm_transpose [SeminormedAddCommGroup E] (A : TubalArray n₁ n₂ n₃ E) :
    ‖A.transpose‖ = ‖A‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  simp_rw [norm_sq_eq_sum_norm_sq, transpose_apply]; exact Finset.sum_comm

/-- Squared Frobenius norm of `fDiagonal d` equals the sum of squared diagonal-tube entry norms. -/
theorem norm_sq_fDiagonal {m : Type*} [Fintype m] [DecidableEq m] [SeminormedAddCommGroup E]
    (d : m → n₃ → E) : ‖fDiagonal d‖ ^ 2 = ∑ i, ∑ k, ‖d i k‖ ^ 2 := by
  simp_rw [norm_sq_eq_sum_frontalSlice, frontalSlice_fDiagonal, Matrix.frobenius_norm_diagonal,
    PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_comm
end Seminormed

section InnerProduct
variable {n₁ n₂ n₃ p E 𝕜 : Type*} [RCLike 𝕜] [Fintype n₁] [Fintype n₂] [Fintype n₃]

/-- Canonical Frobenius `InnerProductSpace 𝕜` instance on `TubalArray n₁ n₂ n₃ E`. -/
instance instInnerProductSpace [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    InnerProductSpace 𝕜 (TubalArray n₁ n₂ n₃ E) where
  __ := instNormedSpace
  inner A B := ∑ i, ∑ j, ∑ k, ⟪A i j k, B i j k⟫_𝕜
  norm_sq_eq_re_inner A := by
    rw [norm_sq_eq_sum_norm_sq]; simp only [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ InnerProductSpace.norm_sq_eq_re_inner (A i j k)
  conj_inner_symm A B := by simp only [map_sum, inner_conj_symm]
  add_left A B C := by simp only [add_apply, inner_add_left, Finset.sum_add_distrib]
  smul_left A B r := by simp only [smul_apply, inner_smul_left, Finset.mul_sum]

/-- The Frobenius inner product on `TubalArray` is the triple sum of entrywise inner products. -/
@[simp, grind =] theorem inner_def [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (A B : TubalArray n₁ n₂ n₃ E) : ⟪A, B⟫_𝕜 = ∑ i, ∑ j, ∑ k, ⟪A i j k, B i j k⟫_𝕜 := rfl

theorem inner_eq_sum_conj_mul (A B : TubalArray n₁ n₂ n₃ 𝕜) :
    ⟪A, B⟫_𝕜 = ∑ i, ∑ j, ∑ k, conj (A i j k) * B i j k := by
  simp only [inner_def, RCLike.inner_apply']

/-- Over `ℝ`, the Frobenius inner product is `∑ i, ∑ j, ∑ k, A i j k * B i j k`. -/
theorem real_inner_eq_sum_mul (A B : TubalArray n₁ n₂ n₃ ℝ) :
    ⟪A, B⟫_ℝ = ∑ i, ∑ j, ∑ k, A i j k * B i j k := by
  simp only [inner_eq_sum_conj_mul, conj_trivial]

/-- Over `ℝ`, the squared Frobenius norm is the triple sum of squared entries. -/
theorem norm_sq_eq_sum_sq (A : TubalArray n₁ n₂ n₃ ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ∑ k, (A i j k) ^ 2 := by
  simp_rw [norm_sq_eq_sum_norm_sq, Real.norm_eq_abs, sq_abs]

/-- Frontal-slice decomposition of the Frobenius inner product. -/
theorem inner_eq_sum_frontalSlice [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (A B : TubalArray n₁ n₂ n₃ E) :
    ⟪A, B⟫_𝕜 = ∑ k, ⟪A.frontalSlice k, B.frontalSlice k⟫_𝕜 := by
  simp_rw [inner_def, Matrix.frobenius_inner_def, frontalSlice_apply]
  calc ∑ i, ∑ j, ∑ k, ⟪A i j k, B i j k⟫_𝕜
      = ∑ i, ∑ k, ∑ j, ⟪A i j k, B i j k⟫_𝕜 := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, ⟪A i j k, B i j k⟫_𝕜 := Finset.sum_comm

/-- Mode-3 unfolding preserves the Frobenius inner product. -/
@[grind =] theorem mode3Unfold_inner [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (A B : TubalArray n₁ n₂ n₃ E) : ⟪A.mode3Unfold, B.mode3Unfold⟫_𝕜 = ⟪A, B⟫_𝕜 := by
  simp_rw [Matrix.frobenius_inner_def, mode3Unfold_apply, Fintype.sum_prod_type, inner_def]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)

/-- Mode-3 unfolding bundled as a `𝕜`-linear isometry equivalence onto `Matrix n₃ (n₁ × n₂) E`. -/
def mode3UnfoldLinearIsometryEquiv [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    TubalArray n₁ n₂ n₃ E ≃ₗᵢ[𝕜] Matrix n₃ (n₁ × n₂) E :=
  { mode3UnfoldLinearEquiv 𝕜 with norm_map' := mode3Unfold_norm }

/-- Column-major `Fin`-indexed mode-3 unfolding preserves the Frobenius inner product. -/
@[grind =] theorem mode3UnfoldFin_inner {m₁ m₂ : ℕ} [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (A B : TubalArray (Fin m₁) (Fin m₂) n₃ E) :
    ⟪A.mode3UnfoldFin, B.mode3UnfoldFin⟫_𝕜 = ⟪A, B⟫_𝕜 := by
  rw [← mode3Unfold_inner A B, Matrix.frobenius_inner_def, Matrix.frobenius_inner_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Equiv.sum_comp colMajorFinPairEquiv
    fun q ↦ ⟪A.mode3UnfoldFin k q, B.mode3UnfoldFin k q⟫_𝕜]
  exact Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ by simp

/-- Slicewise transposition preserves the Frobenius inner product. -/
@[grind =] theorem inner_transpose [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (A B : TubalArray n₁ n₂ n₃ E) : ⟪A.transpose, B.transpose⟫_𝕜 = ⟪A, B⟫_𝕜 := by
  simp_rw [inner_def, transpose_apply]; exact Finset.sum_comm

/-- Slicewise transposition bundled as a `𝕜`-linear isometry equivalence. -/
def transposeLinearIsometryEquiv [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    TubalArray n₁ n₂ n₃ E ≃ₗᵢ[𝕜] TubalArray n₂ n₁ n₃ E :=
  { transposeLinearEquiv 𝕜 with norm_map' := norm_transpose }

/-- Mode-3 conjugate-transpose Hilbert adjointness over `𝕜`. -/
theorem inner_mode3Prod_conjTranspose [Fintype p] (A : TubalArray n₁ n₂ n₃ 𝕜)
    (B : TubalArray n₁ n₂ p 𝕜) (M : Matrix p n₃ 𝕜) :
    ⟪A.mode3Prod M, B⟫_𝕜 = ⟪A, B.mode3Prod Mᴴ⟫_𝕜 := by
  rw [← mode3Unfold_inner, ← mode3Unfold_inner, mode3Unfold_mode3Prod, mode3Unfold_mode3Prod,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Matrix unfolding adjointness of `mode3Prod` over `𝕜`. -/
theorem inner_mode3Prod_eq_inner_matrix_conjTranspose [Fintype p] (A : TubalArray n₁ n₂ n₃ 𝕜)
    (B : TubalArray n₁ n₂ p 𝕜) (M : Matrix p n₃ 𝕜) :
    ⟪A.mode3Prod M, B⟫_𝕜 = ⟪M, B.mode3Unfold * (A.mode3Unfold)ᴴ⟫_𝕜 := by
  rw [← mode3Unfold_inner, mode3Unfold_mode3Prod,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.trace_mul_cycle, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- Real mode-3 transpose Hilbert adjointness: `⟪A.mode3Prod M, B⟫_ℝ = ⟪A, B.mode3Prod Mᵀ⟫_ℝ`. -/
theorem inner_mode3Prod_left [Fintype p] (A : TubalArray n₁ n₂ n₃ ℝ)
    (B : TubalArray n₁ n₂ p ℝ) (M : Matrix p n₃ ℝ) :
    ⟪A.mode3Prod M, B⟫_ℝ = ⟪A, B.mode3Prod Mᵀ⟫_ℝ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    inner_mode3Prod_conjTranspose A B M

theorem inner_mode3Prod_right [Fintype p] (A : TubalArray n₁ n₂ p ℝ)
    (B : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix p n₃ ℝ) :
    ⟪A, B.mode3Prod M⟫_ℝ = ⟪A.mode3Prod Mᵀ, B⟫_ℝ := by
  rw [inner_mode3Prod_left, Matrix.transpose_transpose]

/-- Matrix-space adjointness: `⟪A.mode3Prod M, B⟫_ℝ = ⟪M, B.mode3Unfold * (A.mode3Unfold)ᵀ⟫_ℝ`. -/
theorem inner_mode3Prod_eq_inner_matrix [Fintype p] (A : TubalArray n₁ n₂ n₃ ℝ)
    (B : TubalArray n₁ n₂ p ℝ) (M : Matrix p n₃ ℝ) :
    ⟪A.mode3Prod M, B⟫_ℝ = ⟪M, B.mode3Unfold * (A.mode3Unfold)ᵀ⟫_ℝ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    inner_mode3Prod_eq_inner_matrix_conjTranspose A B M

/-- Orthonormal-column mode-3 contraction preserves the real Frobenius inner product. -/
theorem inner_mode3Prod_of_isOrthonormalCols [Fintype p] [DecidableEq n₃]
    {M : Matrix p n₃ ℝ} (hM : M.IsOrthonormalCols) (A B : TubalArray n₁ n₂ n₃ ℝ) :
    ⟪A.mode3Prod M, B.mode3Prod M⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [inner_mode3Prod_left, mode3Prod_mode3Prod, Matrix.isOrthonormalCols_iff.mp hM, mode3Prod_one]

/-- Orthonormal-column mode-3 contraction preserves the Frobenius norm: `‖A.mode3Prod M‖ = ‖A‖`. -/
theorem norm_mode3Prod_of_isOrthonormalCols [Fintype p] [DecidableEq n₃]
    {M : Matrix p n₃ ℝ} (hM : M.IsOrthonormalCols) (A : TubalArray n₁ n₂ n₃ ℝ) :
    ‖A.mode3Prod M‖ = ‖A‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_mode3Prod_of_isOrthonormalCols hM]

/-- If `Mᴴ * M = (c : 𝕜) • 1` (`c : ℝ`), `mode3Prod · M` scales `‖A‖ ^ 2` by `c`. -/
theorem norm_sq_mode3Prod_of_conjTranspose_mul_self_eq_smul_one [Fintype p] [DecidableEq n₃]
    {M : Matrix p n₃ 𝕜} {c : ℝ} (hM : Mᴴ * M = (c : 𝕜) • (1 : Matrix n₃ n₃ 𝕜))
    (A : TubalArray n₁ n₂ n₃ 𝕜) : ‖A.mode3Prod M‖ ^ 2 = c * ‖A‖ ^ 2 := by
  have hinner : ⟪A.mode3Prod M, A.mode3Prod M⟫_𝕜 = (c : 𝕜) * ⟪A, A⟫_𝕜 := by
    rw [inner_mode3Prod_conjTranspose, mode3Prod_mode3Prod, hM, mode3Prod_smul, mode3Prod_one,
      inner_smul_right]
  have hre := congr_arg RCLike.re hinner
  simpa only [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), RCLike.mul_re, RCLike.ofReal_re,
    RCLike.ofReal_im, zero_mul, sub_zero] using hre

/-- Scaled-orthogonal mode-3 Frobenius identity over `ℝ`: if `Mᵀ * M = (c ^ 2) • 1`, then
`‖A.mode3Prod M‖ = |c| * ‖A‖`. -/
theorem norm_mode3Prod_of_transpose_mul_self_eq_sq_smul_one [Fintype p] [DecidableEq n₃]
    {M : Matrix p n₃ ℝ} {c : ℝ} (hM : Mᵀ * M = (c ^ 2) • (1 : Matrix n₃ n₃ ℝ))
    (A : TubalArray n₁ n₂ n₃ ℝ) : ‖A.mode3Prod M‖ = |c| * ‖A‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (by positivity) |>.mp ?_
  have hM' : Mᴴ * M = ((c ^ 2 : ℝ) : ℝ) • (1 : Matrix n₃ n₃ ℝ) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  rw [norm_sq_mode3Prod_of_conjTranspose_mul_self_eq_smul_one hM', mul_pow, sq_abs]; rfl

/-- Frobenius submultiplicativity of `mode3Prod` over `𝕜`: `‖A.mode3Prod M‖ ≤ ‖M‖ * ‖A‖`. -/
theorem norm_mode3Prod_le [Fintype p] (A : TubalArray n₁ n₂ n₃ 𝕜) (M : Matrix p n₃ 𝕜) :
    ‖A.mode3Prod M‖ ≤ ‖M‖ * ‖A‖ := by
  rw [← mode3Unfold_norm, mode3Unfold_mode3Prod, ← mode3Unfold_norm A]
  exact Matrix.frobenius_norm_mul M A.mode3Unfold

/-- Facewise Frobenius submultiplicativity over `𝕜`: `‖A.facewiseProd B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem norm_facewiseProd_le [Fintype p] (A : TubalArray n₁ p n₃ 𝕜)
    (B : TubalArray p n₂ n₃ 𝕜) : ‖A.facewiseProd B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_eq_sum_frontalSlice,
    norm_sq_eq_sum_frontalSlice, norm_sq_eq_sum_frontalSlice, Finset.sum_mul_sum]
  calc ∑ k, ‖(A.facewiseProd B).frontalSlice k‖ ^ 2
      ≤ ∑ k, ‖A.frontalSlice k‖ ^ 2 * ‖B.frontalSlice k‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [frontalSlice_facewiseProd, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (Matrix.frobenius_norm_mul (A.frontalSlice k) (B.frontalSlice k)) 2
    _ ≤ ∑ k, ∑ l, ‖A.frontalSlice k‖ ^ 2 * ‖B.frontalSlice l‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact Finset.single_le_sum
          (f := fun l ↦ ‖A.frontalSlice k‖ ^ 2 * ‖B.frontalSlice l‖ ^ 2)
          (fun _ _ ↦ by positivity) (Finset.mem_univ k)
end InnerProduct

/-! ### 5. Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Nonzero `f`-diagonal real `2 × 2 × 2` tubal tensor witness with diagonal tubes `(1, 2)` and
`(3, 4)`. -/
def fDiagWitnessFinTwo : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ :=
  fDiagonal fun i k ↦ if i = 0 then (if k = 0 then 1 else 2) else (if k = 0 then 3 else 4)

/-- `fDiagWitnessFinTwo` is `f`-diagonal and nonzero. -/
theorem exists_isFDiagonal_ne_zero_fin_two :
    ∃ D : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ, D.IsFDiagonal ∧ D ≠ 0 := by
  refine ⟨fDiagWitnessFinTwo, isFDiagonal_fDiagonal _, fun h ↦ ?_⟩
  have h00 : fDiagWitnessFinTwo 0 0 0 = 0 := congr_fun (congr_fun (congr_fun h 0) 0) 0
  simp [fDiagWitnessFinTwo] at h00

/-- Concrete `2 × 2 × 2` real tensor with nonzero off-diagonal entry at `(0, 1, 0)`. -/
def nonFDiagWitnessFinTwo : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ :=
  of fun i j k ↦ if i = 0 ∧ j = 1 ∧ k = 0 then 1 else 0

/-- Non-tautology witness: there exists a `2 × 2 × 2` real tubal tensor that is not `f`-diagonal. -/
theorem exists_not_isFDiagonal_fin_two :
    ∃ A : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ, ¬ A.IsFDiagonal := by
  refine ⟨nonFDiagWitnessFinTwo, fun h ↦ ?_⟩
  have h01 := h.apply_eq_zero (by decide : (0 : Fin 2) ≠ 1) 0
  simp [nonFDiagWitnessFinTwo] at h01

/-- Active witness on `TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ` realizing a non-identity orthogonal
mode-3 transformation `Matrix.givensFinTwo` preserving the Frobenius norm of a nonzero tensor. -/
theorem exists_mode3Prod_isometry_fin_two :
    ∃ (A : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ),
      A ≠ 0 ∧ M.IsOrthonormalCols ∧ M 0 1 ≠ 0 ∧ ‖A.mode3Prod M‖ = ‖A‖ := by
  refine ⟨fDiagWitnessFinTwo, Matrix.givensFinTwo, ?_, Matrix.isOrthonormalCols_givensFinTwo,
    Matrix.givensFinTwo_offDiag_ne_zero,
    norm_mode3Prod_of_isOrthonormalCols Matrix.isOrthonormalCols_givensFinTwo _⟩
  intro h
  have h00 : fDiagWitnessFinTwo 0 0 0 = 0 := congr_fun (congr_fun (congr_fun h 0) 0) 0
  simp [fDiagWitnessFinTwo] at h00

end Witnesses

end Frobenius

end TubalArray

end TubalTensor
