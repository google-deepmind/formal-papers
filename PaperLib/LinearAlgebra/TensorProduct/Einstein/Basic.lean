module

public import PaperLib.LinearAlgebra.TensorProduct.EinsteinProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Einstein Product, Canonical Matricization, and Basic Tensor Algebra

This module develops the coordinate algebra of finite multiway tensors under the Einstein product
inside `namespace EinsteinTensor` under standard Lean axioms, consolidated onto the canonical
coordinate carriers `PaperLib.Matrix.{MultiIdx, EinsteinTensor, splitMultiIdxEquiv,
unfoldEinsteinEquiv, einsteinMatrixEquiv, einsteinMul, einsteinMulVec, einsteinTranspose,
einsteinOne, einsteinInv, einsteinTrace, einsteinInner}` from
`PaperLib.LinearAlgebra.TensorProduct.EinsteinProduct.Basic`.

## Main declarations

* `EinsteinTensor.MultiIdx`, `EinsteinTensor.Tensor`, `EinsteinTensor.singleDim`,
  `EinsteinTensor.frontalSlice`, `EinsteinTensor.ofFrontalSlices`,
  `EinsteinTensor.frontalSliceEquiv`: multi-index splitting and frontal-slice equivalences.
* `EinsteinTensor.unfoldEquiv`, `EinsteinTensor.unfoldSliceMatrix`, `EinsteinTensor.unfoldMatrix`,
  `EinsteinTensor.unfoldAtEquiv`: canonical matricization isomorphisms `Ψ` and `Ψ_j`.
* `EinsteinTensor.mul`, `EinsteinTensor.mulVec`, `EinsteinTensor.transpose`, `EinsteinTensor.id`,
  `EinsteinTensor.trace`, `EinsteinTensor.diagonal`, `EinsteinTensor.inv`: Einstein product,
  tensor–vector action, transpose, identity, trace, diagonal tensors, and Einstein inverse.
* `EinsteinTensor.IsDiagonal`, `EinsteinTensor.IsSymmetric`, `EinsteinTensor.IsInvertible`,
  `EinsteinTensor.IsUnitary`, `EinsteinTensor.IsPosSemidef`, `EinsteinTensor.IsPosDef`,
  `EinsteinTensor.IsLeftPsiInvertible`, `EinsteinTensor.IsRightPsiInvertible`: structural
  predicates characterized via `EinsteinTensor.unfoldEquiv`.
* `EinsteinTensor.frobeniusInner_eq_trace_transpose_mul`,
  `EinsteinTensor.frobeniusNorm_mul_unitary_left`, `EinsteinTensor.lastModeProd`,
  `EinsteinTensor.unfoldSliceMatrix_lastModeProd`: Frobenius–trace duality, unitary invariance,
  and last-mode matrix–tensor product.
* `EinsteinTensor.dimTwoTwo`, `EinsteinTensor.givensWitness`,
  `EinsteinTensor.not_isPosDef_neg_id`: concrete order-4 (`2 × 2 × 2 × 2`) witnesses.

## References

* Alaeddine Zahir, Khalide Jbilou, Ahmed Ratnani, *Higher order multi-dimension reduction
  methods via Einstein product*, arXiv:2403.18171 (2024) (source licensed under CC BY 4.0). -/

public section

namespace EinsteinTensor

open Matrix

/-! ### 1. Multi-indices, tensors, append splitting, and frontal slices -/

section MultiIdxAndSlices

/-- Multi-index type `(r : Fin m) → Fin (I r)` for a mode dimension profile `I : Fin m → ℕ`,
aliased to `PaperLib.Matrix.MultiIdx I`. -/
abbrev MultiIdx {m : ℕ} (I : Fin m → ℕ) : Type := PaperLib.Matrix.MultiIdx I

/-- Coordinate tensor of order `m` and shape `I : Fin m → ℕ` with entries in `R`. -/
abbrev Tensor {m : ℕ} (I : Fin m → ℕ) (R : Type*) := PaperLib.Matrix.MultiIdx I → R

/-- Single-mode dimension profile `Fin 1 → ℕ` constantly equal to `n`. -/
abbrev singleDim (n : ℕ) : Fin 1 → ℕ := fun _ ↦ n

variable {m n : ℕ}

/-- Concatenation of `i : MultiIdx I` and `k : MultiIdx K` into `MultiIdx (Fin.append I K)`,
factored through `PaperLib.Matrix.splitMultiIdxEquiv`. -/
def multiIdxAppend (I : Fin m → ℕ) (K : Fin n → ℕ) (i : MultiIdx I) (k : MultiIdx K) :
    MultiIdx (Fin.append I K) :=
  (PaperLib.Matrix.splitMultiIdxEquiv I K).symm (i, k)

/-- Definitional expansion of `EinsteinTensor.multiIdxAppend`. -/
theorem multiIdxAppend_def (I : Fin m → ℕ) (K : Fin n → ℕ) (i : MultiIdx I) (k : MultiIdx K) :
    multiIdxAppend I K i k = Fin.addCases (motive := fun t ↦ Fin (Fin.append I K t))
      (fun r ↦ Fin.cast (Fin.append_left I K r).symm (i r))
      (fun s ↦ Fin.cast (Fin.append_right I K s).symm (k s)) := by
  funext t; exact Fin.addCases (motive := fun u ↦ multiIdxAppend I K i k u =
      Fin.addCases (motive := fun t ↦ Fin (Fin.append I K t))
        (fun r ↦ Fin.cast (Fin.append_left I K r).symm (i r))
        (fun s ↦ Fin.cast (Fin.append_right I K s).symm (k s)) u)
    (fun r ↦ Fin.ext <| by
      rw [multiIdxAppend, PaperLib.Matrix.splitMultiIdxEquiv_symm_castAdd]; simp)
    (fun s ↦ Fin.ext <| by
      rw [multiIdxAppend, PaperLib.Matrix.splitMultiIdxEquiv_symm_natAdd]; simp) t

/-- Bridge expressing `EinsteinTensor.multiIdxAppend` via `PaperLib.Matrix.splitMultiIdxEquiv`. -/
theorem multiIdxAppend_eq_splitMultiIdxEquiv_symm (I : Fin m → ℕ) (K : Fin n → ℕ)
    (i : MultiIdx I) (k : MultiIdx K) :
    multiIdxAppend I K i k = (PaperLib.Matrix.splitMultiIdxEquiv I K).symm (i, k) := by rfl

/-- Prefix projection `MultiIdx (Fin.append I K) → MultiIdx I`, factored through
`PaperLib.Matrix.splitMultiIdxEquiv`. -/
def multiIdxLeft (I : Fin m → ℕ) (K : Fin n → ℕ) (ik : MultiIdx (Fin.append I K)) : MultiIdx I :=
  (PaperLib.Matrix.splitMultiIdxEquiv I K ik).1

/-- Definitional expansion of `EinsteinTensor.multiIdxLeft`. -/
theorem multiIdxLeft_def (I : Fin m → ℕ) (K : Fin n → ℕ) (ik : MultiIdx (Fin.append I K)) :
    multiIdxLeft I K ik = fun r ↦ Fin.cast (Fin.append_left I K r) (ik (Fin.castAdd n r)) := by
  funext r; rw [multiIdxLeft, PaperLib.Matrix.splitMultiIdxEquiv_fst]

/-- Suffix projection `MultiIdx (Fin.append I K) → MultiIdx K`, factored through
`PaperLib.Matrix.splitMultiIdxEquiv`. -/
def multiIdxRight (I : Fin m → ℕ) (K : Fin n → ℕ) (ik : MultiIdx (Fin.append I K)) : MultiIdx K :=
  (PaperLib.Matrix.splitMultiIdxEquiv I K ik).2

/-- Definitional expansion of `EinsteinTensor.multiIdxRight`. -/
theorem multiIdxRight_def (I : Fin m → ℕ) (K : Fin n → ℕ) (ik : MultiIdx (Fin.append I K)) :
    multiIdxRight I K ik = fun s ↦ Fin.cast (Fin.append_right I K s) (ik (Fin.natAdd m s)) := by
  funext s; rw [multiIdxRight, PaperLib.Matrix.splitMultiIdxEquiv_snd]

@[simp, grind =] theorem multiIdxAppend_castAdd (I : Fin m → ℕ) (K : Fin n → ℕ) (i : MultiIdx I)
    (k : MultiIdx K) (r : Fin m) :
    multiIdxAppend I K i k (Fin.castAdd n r) = Fin.cast (Fin.append_left I K r).symm (i r) := by
  rw [multiIdxAppend, PaperLib.Matrix.splitMultiIdxEquiv_symm_castAdd]

@[simp, grind =] theorem multiIdxAppend_natAdd (I : Fin m → ℕ) (K : Fin n → ℕ) (i : MultiIdx I)
    (k : MultiIdx K) (s : Fin n) :
    multiIdxAppend I K i k (Fin.natAdd m s) = Fin.cast (Fin.append_right I K s).symm (k s) := by
  rw [multiIdxAppend, PaperLib.Matrix.splitMultiIdxEquiv_symm_natAdd]

@[simp, grind =] theorem multiIdxLeft_apply (I : Fin m → ℕ) (K : Fin n → ℕ)
    (ik : MultiIdx (Fin.append I K)) (r : Fin m) :
    multiIdxLeft I K ik r = Fin.cast (Fin.append_left I K r) (ik (Fin.castAdd n r)) := by
  rw [multiIdxLeft, PaperLib.Matrix.splitMultiIdxEquiv_fst]

@[simp, grind =] theorem multiIdxRight_apply (I : Fin m → ℕ) (K : Fin n → ℕ)
    (ik : MultiIdx (Fin.append I K)) (s : Fin n) :
    multiIdxRight I K ik s = Fin.cast (Fin.append_right I K s) (ik (Fin.natAdd m s)) := by
  rw [multiIdxRight, PaperLib.Matrix.splitMultiIdxEquiv_snd]

@[simp, grind =] theorem multiIdxLeft_multiIdxAppend (I : Fin m → ℕ) (K : Fin n → ℕ)
    (i : MultiIdx I) (k : MultiIdx K) : multiIdxLeft I K (multiIdxAppend I K i k) = i := by
  funext r; simp

@[simp, grind =] theorem multiIdxRight_multiIdxAppend (I : Fin m → ℕ) (K : Fin n → ℕ)
    (i : MultiIdx I) (k : MultiIdx K) : multiIdxRight I K (multiIdxAppend I K i k) = k := by
  funext s; simp

@[simp, grind =] theorem multiIdxAppend_left_right (I : Fin m → ℕ) (K : Fin n → ℕ)
    (ik : MultiIdx (Fin.append I K)) :
    multiIdxAppend I K (multiIdxLeft I K ik) (multiIdxRight I K ik) = ik := by
  funext t; exact Fin.addCases (motive := fun u ↦
      multiIdxAppend I K (multiIdxLeft I K ik) (multiIdxRight I K ik) u = ik u)
    (fun _ ↦ by simp) (fun _ ↦ by simp) t

/-- Canonical equivalence splitting `MultiIdx (Fin.append I K)` into `MultiIdx I × MultiIdx K`,
factored through `(PaperLib.Matrix.splitMultiIdxEquiv I K).symm`. -/
def multiIdxAppendEquiv (I : Fin m → ℕ) (K : Fin n → ℕ) :
    MultiIdx I × MultiIdx K ≃ MultiIdx (Fin.append I K) :=
  (PaperLib.Matrix.splitMultiIdxEquiv I K).symm

/-- Bridge identifying `EinsteinTensor.multiIdxAppendEquiv` with
`(PaperLib.Matrix.splitMultiIdxEquiv I K).symm`. -/
theorem multiIdxAppendEquiv_eq_splitMultiIdxEquiv_symm (I : Fin m → ℕ) (K : Fin n → ℕ) :
    multiIdxAppendEquiv I K = (PaperLib.Matrix.splitMultiIdxEquiv I K).symm := by rfl

/-- Definitional expansion of `EinsteinTensor.multiIdxAppendEquiv`. -/
theorem multiIdxAppendEquiv_def (I : Fin m → ℕ) (K : Fin n → ℕ) :
    multiIdxAppendEquiv I K =
      { toFun := fun p ↦ multiIdxAppend I K p.1 p.2
        invFun := fun ik ↦ (multiIdxLeft I K ik, multiIdxRight I K ik)
        left_inv := fun p ↦ Prod.ext (multiIdxLeft_multiIdxAppend I K p.1 p.2)
          (multiIdxRight_multiIdxAppend I K p.1 p.2)
        right_inv := multiIdxAppend_left_right I K } :=
  Equiv.ext fun _ ↦ rfl

@[simp, grind =] theorem multiIdxAppendEquiv_apply (I : Fin m → ℕ) (K : Fin n → ℕ)
    (p : MultiIdx I × MultiIdx K) : multiIdxAppendEquiv I K p = multiIdxAppend I K p.1 p.2 := by
  rfl

@[simp, grind =] theorem multiIdxAppendEquiv_symm_apply (I : Fin m → ℕ) (K : Fin n → ℕ)
    (ik : MultiIdx (Fin.append I K)) :
    (multiIdxAppendEquiv I K).symm ik = (multiIdxLeft I K ik, multiIdxRight I K ik) :=
  Prod.ext rfl rfl

private lemma singleDim_multiIdx_eq_const (k : MultiIdx (singleDim n)) :
    (fun _ : Fin 1 ↦ k 0) = k := funext fun s ↦ by rw [Fin.eq_zero s]

section FrontalSlice
variable {I : Fin m → ℕ} {R : Type*}

/-- The `j`-th frontal slice of `X`, fixing the trailing mode to `j : Fin n`. -/
def frontalSlice (X : Tensor (Fin.append I (singleDim n)) R) (j : Fin n) : Tensor I R :=
  fun i ↦ X (multiIdxAppend I (singleDim n) i (fun _ ↦ j))

/-- Definitional expansion of `EinsteinTensor.frontalSlice`. -/
theorem frontalSlice_def (X : Tensor (Fin.append I (singleDim n)) R) (j : Fin n) :
    frontalSlice X j = fun i ↦ X (multiIdxAppend I (singleDim n) i (fun _ ↦ j)) := by rfl

@[simp, grind =] theorem frontalSlice_apply (X : Tensor (Fin.append I (singleDim n)) R) (j : Fin n)
    (i : MultiIdx I) :
    frontalSlice X j i = X (multiIdxAppend I (singleDim n) i (fun _ ↦ j)) := by rfl

/-- Assembles a tensor `Tensor (Fin.append I (singleDim n)) R` from its `n` frontal slices. -/
def ofFrontalSlices (f : Fin n → Tensor I R) : Tensor (Fin.append I (singleDim n)) R :=
  fun ik ↦ f (multiIdxRight I (singleDim n) ik 0) (multiIdxLeft I (singleDim n) ik)

/-- Definitional expansion of `EinsteinTensor.ofFrontalSlices`. -/
theorem ofFrontalSlices_def (f : Fin n → Tensor I R) :
    ofFrontalSlices f =
      fun ik ↦ f (multiIdxRight I (singleDim n) ik 0) (multiIdxLeft I (singleDim n) ik) := by rfl

/-- Coordinate evaluation of `EinsteinTensor.ofFrontalSlices`. -/
theorem ofFrontalSlices_apply (f : Fin n → Tensor I R)
    (ik : MultiIdx (Fin.append I (singleDim n))) :
    ofFrontalSlices f ik =
      f (multiIdxRight I (singleDim n) ik 0) (multiIdxLeft I (singleDim n) ik) := by rfl

@[simp, grind =] theorem ofFrontalSlices_apply_multiIdxAppend (f : Fin n → Tensor I R)
    (i : MultiIdx I) (k : MultiIdx (singleDim n)) :
    ofFrontalSlices f (multiIdxAppend I (singleDim n) i k) = f (k 0) i := by
  simp [ofFrontalSlices_apply]

@[simp, grind =] theorem frontalSlice_ofFrontalSlices (f : Fin n → Tensor I R) :
    frontalSlice (ofFrontalSlices f) = f := by funext j i; simp

@[simp, grind =] theorem ofFrontalSlices_frontalSlice (X : Tensor (Fin.append I (singleDim n)) R) :
    ofFrontalSlices (frontalSlice X) = X := by
  funext ik
  rw [ofFrontalSlices_apply, frontalSlice_apply, singleDim_multiIdx_eq_const,
    multiIdxAppend_left_right]

@[simp, grind =] theorem frontalSlice_zero [Zero R] (j : Fin n) :
    frontalSlice (0 : Tensor (Fin.append I (singleDim n)) R) j = 0 := by rfl

/-- Frontal slicing commutes with addition. -/
theorem frontalSlice_add [Add R] (X Y : Tensor (Fin.append I (singleDim n)) R) (j : Fin n) :
    frontalSlice (X + Y) j = frontalSlice X j + frontalSlice Y j := by rfl

/-- Frontal slicing commutes with scalar multiplication. -/
theorem frontalSlice_smul {S : Type*} [SMul S R] (c : S)
    (X : Tensor (Fin.append I (singleDim n)) R) (j : Fin n) :
    frontalSlice (c • X) j = c • frontalSlice X j := by rfl

/-- Frontal slicing commutes with subtraction. -/
theorem frontalSlice_sub [Sub R] (X Y : Tensor (Fin.append I (singleDim n)) R) (j : Fin n) :
    frontalSlice (X - Y) j = frontalSlice X j - frontalSlice Y j := by rfl

@[simp, grind =] theorem frontalSlice_neg [Neg R] (X : Tensor (Fin.append I (singleDim n)) R)
    (j : Fin n) : frontalSlice (-X) j = -frontalSlice X j := by rfl

/-- Frontal slicing commutes with finite sums. -/
theorem frontalSlice_sum {α : Type*} [AddCommMonoid R] (s : Finset α)
    (X : α → Tensor (Fin.append I (singleDim n)) R) (j : Fin n) :
    frontalSlice (∑ a ∈ s, X a) j = ∑ a ∈ s, frontalSlice (X a) j := by
  funext i; simp [Finset.sum_apply]

end FrontalSlice

/-- Canonical `R`-linear equivalence identifying `Tensor (Fin.append I (singleDim n)) R` with its
`Fin n`-indexed tuple of frontal slices in `Tensor I R`. -/
def frontalSliceEquiv (R : Type*) [Semiring R] {m n : ℕ} (I : Fin m → ℕ) :
    Tensor (Fin.append I (singleDim n)) R ≃ₗ[R] (Fin n → Tensor I R) where
  toFun := frontalSlice
  invFun := ofFrontalSlices
  left_inv := ofFrontalSlices_frontalSlice
  right_inv := frontalSlice_ofFrontalSlices
  map_add' _ _ := funext fun j ↦ frontalSlice_add _ _ j
  map_smul' c _ := funext fun j ↦ frontalSlice_smul c _ j

/-- Definitional expansion of `EinsteinTensor.frontalSliceEquiv`. -/
theorem frontalSliceEquiv_def (R : Type*) [Semiring R] {m n : ℕ} (I : Fin m → ℕ) :
    frontalSliceEquiv (n := n) R I =
      { toFun := frontalSlice, invFun := ofFrontalSlices
        left_inv := ofFrontalSlices_frontalSlice, right_inv := frontalSlice_ofFrontalSlices
        map_add' := fun _ _ ↦ funext fun j ↦ frontalSlice_add _ _ j
        map_smul' := fun c _ ↦ funext fun j ↦ frontalSlice_smul c _ j } := by rfl

@[simp, grind =] theorem frontalSliceEquiv_apply {R : Type*} [Semiring R] {m n : ℕ} (I : Fin m → ℕ)
    (X : Tensor (Fin.append I (singleDim n)) R) : frontalSliceEquiv R I X = frontalSlice X := by rfl

@[simp, grind =] theorem frontalSliceEquiv_symm_apply {R : Type*} [Semiring R] {m n : ℕ}
    (I : Fin m → ℕ) (f : Fin n → Tensor I R) : (frontalSliceEquiv R I).symm f = ofFrontalSlices f :=
  by rfl

end MultiIdxAndSlices

/-! ### 2. Canonical unfolding isomorphisms `Ψ` and `Ψ_j` -/

section Unfolding

/-- Canonical `R`-linear matricization isomorphism `Ψ`, factored through
`PaperLib.Matrix.unfoldEinsteinEquiv` and `PaperLib.Matrix.einsteinMatrixEquiv`. -/
def unfoldEquiv (R : Type*) [Semiring R] {m n : ℕ} (I : Fin m → ℕ) (K : Fin n → ℕ) :
    Tensor (Fin.append I K) R ≃ₗ[R] Matrix (Fin (∏ r, I r)) (Fin (∏ s, K s)) R :=
  (PaperLib.Matrix.unfoldEinsteinEquiv R I K).trans (PaperLib.Matrix.einsteinMatrixEquiv R I K)

/-- Bridge expressing `EinsteinTensor.unfoldEquiv` via `PaperLib.Matrix.unfoldEinsteinEquiv` and
`PaperLib.Matrix.einsteinMatrixEquiv`. -/
theorem unfoldEquiv_eq_einsteinMatrixEquiv (R : Type*) [Semiring R] {m n : ℕ}
    (I : Fin m → ℕ) (K : Fin n → ℕ) (X : Tensor (Fin.append I K) R) :
    unfoldEquiv R I K X =
      PaperLib.Matrix.einsteinMatrixEquiv R I K (PaperLib.Matrix.unfoldEinsteinEquiv R I K X) := by
  rfl

/-- Definitional expansion of `EinsteinTensor.unfoldEquiv`. -/
theorem unfoldEquiv_def (R : Type*) [Semiring R] {m n : ℕ} (I : Fin m → ℕ) (K : Fin n → ℕ) :
    unfoldEquiv R I K =
      { toFun := fun X ↦ Matrix.of fun p q ↦
          X (multiIdxAppend I K ((colMajorEquiv I).symm p) ((colMajorEquiv K).symm q))
        invFun := fun A ik ↦
          A (colMajorEquiv I (multiIdxLeft I K ik)) (colMajorEquiv K (multiIdxRight I K ik))
        left_inv := fun _ ↦ by funext ik; simp
        right_inv := fun _ ↦ by ext p q; simp
        map_add' := fun _ _ ↦ by ext p q; rfl
        map_smul' := fun _ _ ↦ by ext p q; rfl } := by
  ext X p q; rw [unfoldEquiv, LinearEquiv.trans_apply, PaperLib.Matrix.einsteinMatrixEquiv_apply,
    PaperLib.Matrix.unfoldEinsteinEquiv_apply]; rfl

@[simp, grind =] theorem unfoldEquiv_apply {R : Type*} [Semiring R] {m n : ℕ} (I : Fin m → ℕ)
    (K : Fin n → ℕ) (X : Tensor (Fin.append I K) R) (p : Fin (∏ r, I r)) (q : Fin (∏ s, K s)) :
    unfoldEquiv R I K X p q =
      X (multiIdxAppend I K ((colMajorEquiv I).symm p) ((colMajorEquiv K).symm q)) := by
  rw [unfoldEquiv, LinearEquiv.trans_apply, PaperLib.Matrix.einsteinMatrixEquiv_apply,
    PaperLib.Matrix.unfoldEinsteinEquiv_apply]; rfl

@[simp, grind =] theorem unfoldEquiv_symm_apply {R : Type*} [Semiring R] {m n : ℕ} (I : Fin m → ℕ)
    (K : Fin n → ℕ) (A : Matrix (Fin (∏ r, I r)) (Fin (∏ s, K s)) R)
    (ik : MultiIdx (Fin.append I K)) :
    (unfoldEquiv R I K).symm A ik =
      A (colMajorEquiv I (multiIdxLeft I K ik)) (colMajorEquiv K (multiIdxRight I K ik)) := by
  rw [unfoldEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    PaperLib.Matrix.unfoldEinsteinEquiv_symm_apply, PaperLib.Matrix.einsteinMatrixEquiv_symm_apply]
  rfl

@[grind =] theorem unfoldEquiv_apply_colMajorEquiv {R : Type*} [Semiring R] {m n : ℕ}
    (I : Fin m → ℕ) (K : Fin n → ℕ) (X : Tensor (Fin.append I K) R) (i : MultiIdx I)
    (k : MultiIdx K) :
    unfoldEquiv R I K X (colMajorEquiv I i) (colMajorEquiv K k) = X (multiIdxAppend I K i k) := by
  simp

@[grind =] theorem unfoldEquiv_symm_apply_multiIdxAppend {R : Type*} [Semiring R] {m n : ℕ}
    (I : Fin m → ℕ) (K : Fin n → ℕ) (A : Matrix (Fin (∏ r, I r)) (Fin (∏ s, K s)) R)
    (i : MultiIdx I) (k : MultiIdx K) :
    (unfoldEquiv R I K).symm A (multiIdxAppend I K i k) =
      A (colMajorEquiv I i) (colMajorEquiv K k) := by simp

/-- Canonical equivalence identifying `Fin (∏ _ : Fin 1, n)` with `Fin n`. -/
def singleDimProdEquiv (n : ℕ) : Fin (∏ _ : Fin 1, n) ≃ Fin n := finCongr (Fin.prod_univ_one _)

/-- Definitional expansion of `EinsteinTensor.singleDimProdEquiv`. -/
theorem singleDimProdEquiv_def (n : ℕ) :
    singleDimProdEquiv n = finCongr (Fin.prod_univ_one _) := by rfl

@[simp, grind =] theorem val_singleDimProdEquiv (n : ℕ) (p : Fin (∏ _ : Fin 1, n)) :
    (singleDimProdEquiv n p : ℕ) = p.val := by rfl

@[simp, grind =] theorem val_singleDimProdEquiv_symm (n : ℕ) (j : Fin n) :
    ((singleDimProdEquiv n).symm j : ℕ) = j.val := by rfl

@[simp, grind =] theorem singleDimProdEquiv_colMajorEquiv (n : ℕ) (k : MultiIdx (singleDim n)) :
    singleDimProdEquiv n (colMajorEquiv (singleDim n) k) = k 0 := by ext; simp [val_colMajorEquiv]

@[simp] theorem colMajorEquiv_singleDim_const (n : ℕ) (j : Fin n) :
    colMajorEquiv (singleDim n) (fun _ ↦ j) = (singleDimProdEquiv n).symm j := by
  apply (singleDimProdEquiv n).injective; simp

@[simp, grind =] theorem colMajorEquiv_symm_singleDimProdEquiv_symm (n : ℕ) (j : Fin n) :
    (colMajorEquiv (singleDim n)).symm ((singleDimProdEquiv n).symm j) = fun _ ↦ j := by
  rw [← colMajorEquiv_singleDim_const, Equiv.symm_apply_apply]

/-- Unfolding `R`-linear equivalence sending `Tensor (Fin.append I (singleDim n)) R` to a matrix
whose `j`-th column is the column-major vectorization of the `j`-th frontal slice. -/
def unfoldSliceMatrix (R : Type*) [Semiring R] {m n : ℕ} (I : Fin m → ℕ) :
    Tensor (Fin.append I (singleDim n)) R ≃ₗ[R] Matrix (Fin (∏ r, I r)) (Fin n) R :=
  (unfoldEquiv R I (singleDim n)).trans
    (reindexLinearEquiv R R (Equiv.refl _) (singleDimProdEquiv n))

/-- Definitional expansion of `EinsteinTensor.unfoldSliceMatrix`. -/
theorem unfoldSliceMatrix_def (R : Type*) [Semiring R] {m n : ℕ} (I : Fin m → ℕ) :
    unfoldSliceMatrix R I = (unfoldEquiv R I (singleDim n)).trans
      (reindexLinearEquiv R R (Equiv.refl _) (singleDimProdEquiv n)) := by rfl

/-- `unfoldSliceMatrix` is `unfoldEquiv` with columns reindexed via
`(singleDimProdEquiv n).symm`. -/
theorem unfoldSliceMatrix_eq_submatrix {R : Type*} [Semiring R] {m n : ℕ} (I : Fin m → ℕ)
    (X : Tensor (Fin.append I (singleDim n)) R) :
    unfoldSliceMatrix R I X =
      (unfoldEquiv R I (singleDim n) X).submatrix id (singleDimProdEquiv n).symm := by rfl

/-- Entry evaluation of `unfoldSliceMatrix R I X` at `(p, j)`. -/
theorem unfoldSliceMatrix_apply {R : Type*} [Semiring R] {m n : ℕ} (I : Fin m → ℕ)
    (X : Tensor (Fin.append I (singleDim n)) R) (p : Fin (∏ r, I r)) (j : Fin n) :
    unfoldSliceMatrix R I X p j = frontalSlice X j ((colMajorEquiv I).symm p) := by
  rw [unfoldSliceMatrix_eq_submatrix, submatrix_apply, id_eq, unfoldEquiv_apply,
    colMajorEquiv_symm_singleDimProdEquiv_symm, frontalSlice_apply]

@[simp, grind =] theorem unfoldSliceMatrix_apply_colMajorEquiv {R : Type*} [Semiring R] {m n : ℕ}
    (I : Fin m → ℕ) (X : Tensor (Fin.append I (singleDim n)) R) (i : MultiIdx I) (j : Fin n) :
    unfoldSliceMatrix R I X (colMajorEquiv I i) j = frontalSlice X j i := by
  rw [unfoldSliceMatrix_apply, Equiv.symm_apply_apply]

@[simp, grind =] theorem unfoldSliceMatrix_symm_apply {R : Type*} [Semiring R] {m n : ℕ}
    (I : Fin m → ℕ) (A : Matrix (Fin (∏ r, I r)) (Fin n) R)
    (ik : MultiIdx (Fin.append I (singleDim n))) :
    (unfoldSliceMatrix R I).symm A ik =
      A (colMajorEquiv I (multiIdxLeft I (singleDim n) ik))
        (multiIdxRight I (singleDim n) ik 0) := by
  change (unfoldEquiv R I (singleDim n)).symm (A.submatrix id (singleDimProdEquiv n)) ik = _; simp

/-- Canonical `R`-linear equiv identifying order-2 tensors with `Matrix (Fin m) (Fin n) R`. -/
def unfoldMatrix (R : Type*) [Semiring R] (m n : ℕ) :
    Tensor (Fin.append (singleDim m) (singleDim n)) R ≃ₗ[R] Matrix (Fin m) (Fin n) R :=
  (unfoldEquiv R (singleDim m) (singleDim n)).trans
    (reindexLinearEquiv R R (singleDimProdEquiv m) (singleDimProdEquiv n))

/-- Definitional expansion of `EinsteinTensor.unfoldMatrix`. -/
theorem unfoldMatrix_def (R : Type*) [Semiring R] (m n : ℕ) :
    unfoldMatrix R m n = (unfoldEquiv R (singleDim m) (singleDim n)).trans
      (reindexLinearEquiv R R (singleDimProdEquiv m) (singleDimProdEquiv n)) := by rfl

/-- `unfoldMatrix` is `unfoldEquiv` with rows and columns reindexed via `singleDimProdEquiv`. -/
theorem unfoldMatrix_eq_submatrix {R : Type*} [Semiring R] (m n : ℕ)
    (X : Tensor (Fin.append (singleDim m) (singleDim n)) R) :
    unfoldMatrix R m n X = (unfoldEquiv R (singleDim m) (singleDim n) X).submatrix
      (singleDimProdEquiv m).symm (singleDimProdEquiv n).symm := by rfl

@[simp, grind =] theorem unfoldMatrix_apply {R : Type*} [Semiring R] (m n : ℕ)
    (X : Tensor (Fin.append (singleDim m) (singleDim n)) R) (i : Fin m) (j : Fin n) :
    unfoldMatrix R m n X i j =
      X (multiIdxAppend (singleDim m) (singleDim n) (fun _ ↦ i) (fun _ ↦ j)) := by
  rw [unfoldMatrix_eq_submatrix, submatrix_apply, unfoldEquiv_apply,
    colMajorEquiv_symm_singleDimProdEquiv_symm, colMajorEquiv_symm_singleDimProdEquiv_symm]

@[simp, grind =] theorem unfoldMatrix_symm_apply {R : Type*} [Semiring R] (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) R) (ik : MultiIdx (Fin.append (singleDim m) (singleDim n))) :
    (unfoldMatrix R m n).symm A ik =
      A (multiIdxLeft (singleDim m) (singleDim n) ik 0)
        (multiIdxRight (singleDim m) (singleDim n) ik 0) := by
  change (unfoldEquiv R (singleDim m) (singleDim n)).symm
      (A.submatrix (singleDimProdEquiv m) (singleDimProdEquiv n)) ik = _
  rw [unfoldEquiv_symm_apply, submatrix_apply, singleDimProdEquiv_colMajorEquiv,
    singleDimProdEquiv_colMajorEquiv]

/-- Leading `j` mode dimensions of `d : Fin N → ℕ` for `j ≤ N`. -/
def prefixDim {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N) : Fin j → ℕ :=
    fun r ↦ d ⟨r.val, by omega⟩

/-- Definitional expansion of `EinsteinTensor.prefixDim`. -/
theorem prefixDim_def {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N) :
    prefixDim d j hj = fun r ↦ d ⟨r.val, by omega⟩ := by rfl

@[simp, grind =] theorem prefixDim_apply {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N) (r : Fin j) :
    prefixDim d j hj r = d ⟨r.val, by omega⟩ := by rfl

/-- Trailing `N - j` mode dimensions of `d : Fin N → ℕ` for `j ≤ N`. -/
def suffixDim {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N) : Fin (N - j) → ℕ :=
  fun s ↦ d ⟨j + s.val, by omega⟩

/-- Definitional expansion of `EinsteinTensor.suffixDim`. -/
theorem suffixDim_def {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N) :
    suffixDim d j hj = fun s ↦ d ⟨j + s.val, by omega⟩ := by rfl

@[simp, grind =] theorem suffixDim_apply {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N)
    (s : Fin (N - j)) : suffixDim d j hj s = d ⟨j + s.val, by omega⟩ := by rfl

/-- Concatenating `prefixDim d j hj` and `suffixDim d j hj` recovers `d`. -/
theorem append_prefixDim_suffixDim {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N)
    (t : Fin (j + (N - j))) :
    Fin.append (prefixDim d j hj) (suffixDim d j hj) t = d (Fin.cast (Nat.add_sub_of_le hj) t) :=
  Fin.addCases (motive := fun u ↦
      Fin.append (prefixDim d j hj) (suffixDim d j hj) u = d (Fin.cast (Nat.add_sub_of_le hj) u))
    (fun r ↦ by rw [Fin.append_left, prefixDim_apply]; rfl)
    (fun s ↦ by rw [Fin.append_right, suffixDim_apply]; rfl) t

/-- Reversed dimension compatibility for `EinsteinTensor.splitOrderEquiv`. -/
theorem append_prefixDim_suffixDim_cast {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N) (u : Fin N) :
    Fin.append (prefixDim d j hj) (suffixDim d j hj) (Fin.cast (Nat.add_sub_of_le hj).symm u) =
      d u := by rw [append_prefixDim_suffixDim]; congr 1

/-- Canonical multi-index equivalence splitting `MultiIdx d` at position `j ≤ N`. -/
def splitOrderEquiv {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N) :
    MultiIdx d ≃ MultiIdx (Fin.append (prefixDim d j hj) (suffixDim d j hj)) where
  toFun idx t :=
    Fin.cast (append_prefixDim_suffixDim d j hj t).symm (idx (Fin.cast (Nat.add_sub_of_le hj) t))
  invFun idx' u :=
    Fin.cast (append_prefixDim_suffixDim_cast d j hj u)
      (idx' (Fin.cast (Nat.add_sub_of_le hj).symm u))
  left_inv _ := by funext u; apply Fin.ext; simp
  right_inv _ := by funext t; apply Fin.ext; simp

/-- Definitional expansion of `EinsteinTensor.splitOrderEquiv`. -/
theorem splitOrderEquiv_def {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N) :
    splitOrderEquiv d j hj =
      { toFun := fun idx t ↦ Fin.cast (append_prefixDim_suffixDim d j hj t).symm
          (idx (Fin.cast (Nat.add_sub_of_le hj) t))
        invFun := fun idx' u ↦ Fin.cast (append_prefixDim_suffixDim_cast d j hj u)
          (idx' (Fin.cast (Nat.add_sub_of_le hj).symm u))
        left_inv := fun _ ↦ by funext u; apply Fin.ext; simp
        right_inv := fun _ ↦ by funext t; apply Fin.ext; simp } := by rfl

@[simp, grind =] theorem val_splitOrderEquiv {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N)
    (idx : MultiIdx d) (t : Fin (j + (N - j))) :
    (splitOrderEquiv d j hj idx t : ℕ) = (idx (Fin.cast (Nat.add_sub_of_le hj) t) : ℕ) := by rfl

@[simp, grind =] theorem val_splitOrderEquiv_symm {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N)
    (idx' : MultiIdx (Fin.append (prefixDim d j hj) (suffixDim d j hj))) (u : Fin N) :
    ((splitOrderEquiv d j hj).symm idx' u : ℕ) =
      (idx' (Fin.cast (Nat.add_sub_of_le hj).symm u) : ℕ) := by rfl

/-- Linear equivalence reindexing `Tensor d R` along the order split at `j ≤ N`. -/
def splitTensorEquiv (R : Type*) [Semiring R] {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N) :
    Tensor d R ≃ₗ[R] Tensor (Fin.append (prefixDim d j hj) (suffixDim d j hj)) R :=
  LinearEquiv.funCongrLeft R R (splitOrderEquiv d j hj).symm

/-- Definitional expansion of `EinsteinTensor.splitTensorEquiv`. -/
theorem splitTensorEquiv_def (R : Type*) [Semiring R] {N : ℕ} (d : Fin N → ℕ) (j : ℕ)
    (hj : j ≤ N) :
    splitTensorEquiv R d j hj = LinearEquiv.funCongrLeft R R (splitOrderEquiv d j hj).symm := by rfl

@[simp, grind =] theorem splitTensorEquiv_apply {R : Type*} [Semiring R] {N : ℕ} (d : Fin N → ℕ)
    (j : ℕ) (hj : j ≤ N) (X : Tensor d R)
    (ik : MultiIdx (Fin.append (prefixDim d j hj) (suffixDim d j hj))) :
    splitTensorEquiv R d j hj X ik = X ((splitOrderEquiv d j hj).symm ik) := by rfl

@[simp, grind =] theorem splitTensorEquiv_symm_apply {R : Type*} [Semiring R] {N : ℕ}
    (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N)
    (Y : Tensor (Fin.append (prefixDim d j hj) (suffixDim d j hj)) R) (idx : MultiIdx d) :
    (splitTensorEquiv R d j hj).symm Y idx = Y (splitOrderEquiv d j hj idx) := by rfl

/-- Arbitrary-split matricization isomorphism `Ψ_j` folding the first `j` modes into rows and the
remaining `N - j` modes into columns. -/
def unfoldAtEquiv (R : Type*) [Semiring R] {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N) :
    Tensor d R ≃ₗ[R]
      Matrix (Fin (∏ r, prefixDim d j hj r)) (Fin (∏ s, suffixDim d j hj s)) R :=
  (splitTensorEquiv R d j hj).trans (unfoldEquiv R (prefixDim d j hj) (suffixDim d j hj))

/-- Definitional expansion of `EinsteinTensor.unfoldAtEquiv`. -/
theorem unfoldAtEquiv_def (R : Type*) [Semiring R] {N : ℕ} (d : Fin N → ℕ) (j : ℕ) (hj : j ≤ N) :
    unfoldAtEquiv R d j hj =
      (splitTensorEquiv R d j hj).trans (unfoldEquiv R (prefixDim d j hj) (suffixDim d j hj)) := by
  rfl

@[simp, grind =] theorem unfoldAtEquiv_apply {R : Type*} [Semiring R] {N : ℕ} (d : Fin N → ℕ)
    (j : ℕ) (hj : j ≤ N) (X : Tensor d R) (p : Fin (∏ r, prefixDim d j hj r))
    (q : Fin (∏ s, suffixDim d j hj s)) :
    unfoldAtEquiv R d j hj X p q =
      unfoldEquiv R (prefixDim d j hj) (suffixDim d j hj) (splitTensorEquiv R d j hj X) p q := by
  rfl

@[simp, grind =] theorem unfoldAtEquiv_symm_apply {R : Type*} [Semiring R] {N : ℕ} (d : Fin N → ℕ)
    (j : ℕ) (hj : j ≤ N)
    (A : Matrix (Fin (∏ r, prefixDim d j hj r)) (Fin (∏ s, suffixDim d j hj s)) R)
    (idx : MultiIdx d) :
    (unfoldAtEquiv R d j hj).symm A idx =
      (unfoldEquiv R (prefixDim d j hj) (suffixDim d j hj)).symm A
        (splitOrderEquiv d j hj idx) := by rfl

end Unfolding

/-! ### 3. Einstein product, tensor–vector action, transpose, identity, trace, and predicates -/

section EinsteinAlgebra

variable {m n l r : ℕ}

section MulAndMulVec
variable {I : Fin m → ℕ} {K : Fin n → ℕ} {J : Fin l → ℕ} {R : Type*} [CommSemiring R]

/-- Einstein product `X *_n Y` contracting the trailing `n` modes `K` of `X` against the leading
`n` modes `K` of `Y`, factored through `PaperLib.Matrix.einsteinMul`. -/
def mul (X : Tensor (Fin.append I K) R) (Y : Tensor (Fin.append K J) R) :
    Tensor (Fin.append I J) R :=
  (PaperLib.Matrix.unfoldEinsteinEquiv R I J).symm
    (PaperLib.Matrix.einsteinMul
      (PaperLib.Matrix.unfoldEinsteinEquiv R I K X)
      (PaperLib.Matrix.unfoldEinsteinEquiv R K J Y))

/-- Definitional expansion of `EinsteinTensor.mul`. -/
theorem mul_def (X : Tensor (Fin.append I K) R) (Y : Tensor (Fin.append K J) R) :
    mul X Y = fun ij ↦ ∑ k : MultiIdx K,
      X (multiIdxAppend I K (multiIdxLeft I J ij) k) *
        Y (multiIdxAppend K J k (multiIdxRight I J ij)) := by
  funext ij; simp [mul, multiIdxAppend, multiIdxLeft, multiIdxRight]

/-- Bridge expressing `PaperLib.Matrix.unfoldEinsteinEquiv` of `EinsteinTensor.mul`. -/
@[simp, grind =] theorem unfoldEinsteinEquiv_mul (X : Tensor (Fin.append I K) R)
    (Y : Tensor (Fin.append K J) R) :
    PaperLib.Matrix.unfoldEinsteinEquiv R I J (mul X Y) =
      PaperLib.Matrix.einsteinMul
        (PaperLib.Matrix.unfoldEinsteinEquiv R I K X)
        (PaperLib.Matrix.unfoldEinsteinEquiv R K J Y) := by
  rw [mul, LinearEquiv.apply_symm_apply]

@[simp, grind =] theorem mul_apply_multiIdxAppend (X : Tensor (Fin.append I K) R)
    (Y : Tensor (Fin.append K J) R) (i : MultiIdx I) (j : MultiIdx J) :
    mul X Y (multiIdxAppend I J i j) =
      ∑ k : MultiIdx K, X (multiIdxAppend I K i k) * Y (multiIdxAppend K J k j) := by simp [mul_def]

/-- `EinsteinTensor.unfoldEquiv` is multiplicative from `mul` to matrix multiplication. -/
@[simp, grind =] theorem unfoldEquiv_mul (X : Tensor (Fin.append I K) R)
    (Y : Tensor (Fin.append K J) R) :
    unfoldEquiv R I J (mul X Y) = unfoldEquiv R I K X * unfoldEquiv R K J Y := by
  rw [unfoldEquiv_eq_einsteinMatrixEquiv, unfoldEinsteinEquiv_mul]
  exact PaperLib.Matrix.einsteinMatrixEquiv_einsteinMul _ _

/-- Associativity of the Einstein product `EinsteinTensor.mul`. -/
theorem mul_assoc {L : Fin r → ℕ} (X : Tensor (Fin.append I K) R) (Y : Tensor (Fin.append K J) R)
    (Z : Tensor (Fin.append J L) R) : mul (mul X Y) Z = mul X (mul Y Z) := by
  apply (PaperLib.Matrix.unfoldEinsteinEquiv R I L).injective
  simpa using PaperLib.Matrix.einsteinMul_assoc
    (PaperLib.Matrix.unfoldEinsteinEquiv R I K X)
    (PaperLib.Matrix.unfoldEinsteinEquiv R K J Y)
    (PaperLib.Matrix.unfoldEinsteinEquiv R J L Z)

/-- Left distributivity of `EinsteinTensor.mul` over addition. -/
theorem mul_add (X : Tensor (Fin.append I K) R) (Y Z : Tensor (Fin.append K J) R) :
    mul X (Y + Z) = mul X Y + mul X Z := by
  apply (unfoldEquiv R I J).injective; simp [Matrix.mul_add]

/-- Right distributivity of `EinsteinTensor.mul` over addition. -/
theorem add_mul (X Y : Tensor (Fin.append I K) R) (Z : Tensor (Fin.append K J) R) :
    mul (X + Y) Z = mul X Z + mul Y Z := by
  apply (unfoldEquiv R I J).injective; simp [Matrix.add_mul]

/-- Left scalar linearity of `EinsteinTensor.mul`. -/
theorem smul_mul (c : R) (X : Tensor (Fin.append I K) R) (Y : Tensor (Fin.append K J) R) :
    mul (c • X) Y = c • mul X Y := by apply (unfoldEquiv R I J).injective; simp

/-- Right scalar linearity of `EinsteinTensor.mul`. -/
theorem mul_smul (X : Tensor (Fin.append I K) R) (c : R) (Y : Tensor (Fin.append K J) R) :
    mul X (c • Y) = c • mul X Y := by apply (unfoldEquiv R I J).injective; simp

@[simp, grind =] theorem zero_mul (Y : Tensor (Fin.append K J) R) :
    mul (0 : Tensor (Fin.append I K) R) Y = 0 := by apply (unfoldEquiv R I J).injective; simp

@[simp, grind =] theorem mul_zero (X : Tensor (Fin.append I K) R) :
    mul X (0 : Tensor (Fin.append K J) R) = 0 := by apply (unfoldEquiv R I J).injective; simp

/-- Einstein tensor–vector action `X *_n v`, factored through `PaperLib.Matrix.einsteinMulVec`. -/
def mulVec (X : Tensor (Fin.append I K) R) (v : Tensor K R) : Tensor I R :=
  PaperLib.Matrix.einsteinMulVec (PaperLib.Matrix.unfoldEinsteinEquiv R I K X) v

/-- Bridge expressing `EinsteinTensor.mulVec` via `PaperLib.Matrix.einsteinMulVec`. -/
theorem mulVec_eq_einsteinMulVec (X : Tensor (Fin.append I K) R) (v : Tensor K R) :
    mulVec X v = PaperLib.Matrix.einsteinMulVec (PaperLib.Matrix.unfoldEinsteinEquiv R I K X) v :=
  by rfl

/-- Definitional expansion of `EinsteinTensor.mulVec`. -/
theorem mulVec_def (X : Tensor (Fin.append I K) R) (v : Tensor K R) :
    mulVec X v = fun i ↦ ∑ k : MultiIdx K, X (multiIdxAppend I K i k) * v k := by
  funext i; simp [mulVec, multiIdxAppend]

@[simp, grind =] theorem mulVec_apply (X : Tensor (Fin.append I K) R) (v : Tensor K R)
    (i : MultiIdx I) : mulVec X v i = ∑ k : MultiIdx K, X (multiIdxAppend I K i k) * v k := by
  simp [mulVec_def]

/-- Column-major vectorization intertwines `mulVec` with matrix–vector multiplication. -/
@[simp, grind =] theorem colMajorVecEquiv_mulVec (X : Tensor (Fin.append I K) R) (v : Tensor K R) :
    colMajorVecEquiv R I (mulVec X v) = unfoldEquiv R I K X *ᵥ colMajorVecEquiv R K v :=
  PaperLib.Matrix.colMajorVecEquiv_einsteinMulVec
    (PaperLib.Matrix.unfoldEinsteinEquiv R I K X) v

/-- Compatibility of `EinsteinTensor.mulVec` with `EinsteinTensor.mul`. -/
theorem mulVec_mulVec (X : Tensor (Fin.append I K) R) (Y : Tensor (Fin.append K J) R)
    (v : Tensor J R) : mulVec X (mulVec Y v) = mulVec (mul X Y) v := by
  apply (colMajorVecEquiv R I).injective; simp [Matrix.mulVec_mulVec]

/-- Additivity of `EinsteinTensor.mulVec` in the vector argument. -/
theorem mulVec_add (X : Tensor (Fin.append I K) R) (v w : Tensor K R) :
    mulVec X (v + w) = mulVec X v + mulVec X w := by
  apply (colMajorVecEquiv R I).injective; simp [Matrix.mulVec_add]

/-- Scalar linearity of `EinsteinTensor.mulVec` in the vector argument. -/
theorem mulVec_smul (X : Tensor (Fin.append I K) R) (c : R) (v : Tensor K R) :
    mulVec X (c • v) = c • mulVec X v := by
  apply (colMajorVecEquiv R I).injective; simp [Matrix.mulVec_smul]

@[simp, grind =] theorem mulVec_zero (X : Tensor (Fin.append I K) R) :
    mulVec X (0 : Tensor K R) = 0 := by apply (colMajorVecEquiv R I).injective; simp

/-- Frontal slices of an Einstein product `mul A P` act slice-by-slice via `mulVec A`. -/
theorem frontalSlice_mul {p : ℕ} (A : Tensor (Fin.append I K) R)
    (P : Tensor (Fin.append K (singleDim p)) R) (j : Fin p) :
    frontalSlice (mul A P) j = mulVec A (frontalSlice P j) := by
  funext i; simp [frontalSlice_apply, mul_apply_multiIdxAppend, mulVec_apply]

end MulAndMulVec

section Transpose
variable {I : Fin m → ℕ} {K : Fin n → ℕ} {R : Type*}

/-- Einstein transpose swapping the prefix block `I` and suffix block `K` of `X`. -/
def transpose (X : Tensor (Fin.append I K) R) : Tensor (Fin.append K I) R :=
  fun ki ↦ X (multiIdxAppend I K (multiIdxRight K I ki) (multiIdxLeft K I ki))

/-- Definitional expansion of `EinsteinTensor.transpose`. -/
theorem transpose_def (X : Tensor (Fin.append I K) R) :
    transpose X =
      fun ki ↦ X (multiIdxAppend I K (multiIdxRight K I ki) (multiIdxLeft K I ki)) := by rfl

@[simp, grind =] theorem transpose_apply_multiIdxAppend (X : Tensor (Fin.append I K) R)
    (k : MultiIdx K) (i : MultiIdx I) :
    transpose X (multiIdxAppend K I k i) = X (multiIdxAppend I K i k) := by simp [transpose_def]

@[simp, grind =] theorem transpose_transpose (X : Tensor (Fin.append I K) R) :
    transpose (transpose X) = X := by
  funext ik; rw [← multiIdxAppend_left_right I K ik, transpose_apply_multiIdxAppend,
    transpose_apply_multiIdxAppend]

/-- Bridge expressing `PaperLib.Matrix.unfoldEinsteinEquiv` of `EinsteinTensor.transpose`. -/
@[simp, grind =] theorem unfoldEinsteinEquiv_transpose [Semiring R]
    (X : Tensor (Fin.append I K) R) :
    PaperLib.Matrix.unfoldEinsteinEquiv R K I (transpose X) =
      PaperLib.Matrix.einsteinTranspose (PaperLib.Matrix.unfoldEinsteinEquiv R I K X) := by
  ext k i; simp [← multiIdxAppend_eq_splitMultiIdxEquiv_symm]

/-- `EinsteinTensor.unfoldEquiv` intertwines `EinsteinTensor.transpose` with matrix transpose. -/
@[simp, grind =] theorem unfoldEquiv_transpose [Semiring R] (X : Tensor (Fin.append I K) R) :
    unfoldEquiv R K I (transpose X) = (unfoldEquiv R I K X)ᵀ := by ext q p; simp

/-- Anti-multiplicativity of `EinsteinTensor.transpose` on `EinsteinTensor.mul`. -/
@[simp, grind =] theorem transpose_mul {J : Fin l → ℕ} [CommSemiring R]
    (X : Tensor (Fin.append I K) R) (Y : Tensor (Fin.append K J) R) :
    transpose (mul X Y) = mul (transpose Y) (transpose X) := by
  apply (unfoldEquiv R J I).injective; simp [Matrix.transpose_mul]

/-- `EinsteinTensor.transpose` preserves addition. -/
theorem transpose_add [Add R] (X Y : Tensor (Fin.append I K) R) :
    transpose (X + Y) = transpose X + transpose Y := by rfl

/-- `EinsteinTensor.transpose` preserves scalar multiplication. -/
theorem transpose_smul {S : Type*} [SMul S R] (c : S) (X : Tensor (Fin.append I K) R) :
    transpose (c • X) = c • transpose X := by rfl

@[simp, grind =] theorem transpose_zero [Zero R] :
    transpose (0 : Tensor (Fin.append I K) R) = 0 := by rfl

/-- `EinsteinTensor.transpose` preserves subtraction. -/
theorem transpose_sub [Sub R] (X Y : Tensor (Fin.append I K) R) :
    transpose (X - Y) = transpose X - transpose Y := by rfl

@[simp, grind =] theorem transpose_neg [Neg R] (X : Tensor (Fin.append I K) R) :
    transpose (-X) = -transpose X := by rfl

end Transpose

/-- Square Einstein identity tensor `id I R` with `1` on the block diagonal `i = j` and `0` off it.
-/
def id (I : Fin n → ℕ) (R : Type*) [Zero R] [One R] : Tensor (Fin.append I I) R :=
  fun ij ↦ if multiIdxLeft I I ij = multiIdxRight I I ij then 1 else 0

/-- Definitional expansion of `EinsteinTensor.id`. -/
theorem id_def (I : Fin n → ℕ) (R : Type*) [Zero R] [One R] :
    id I R = fun ij ↦ if multiIdxLeft I I ij = multiIdxRight I I ij then 1 else 0 := by rfl

@[simp, grind =] theorem id_apply_multiIdxAppend (I : Fin n → ℕ) (R : Type*) [Zero R] [One R]
    (i j : MultiIdx I) : id I R (multiIdxAppend I I i j) = if i = j then 1 else 0 := by
  simp [id_def]

/-- Bridge identifying `PaperLib.Matrix.unfoldEinsteinEquiv R I I (id I R)` with
`PaperLib.Matrix.einsteinOne I`. -/
@[simp, grind =] theorem unfoldEinsteinEquiv_id (I : Fin n → ℕ) (R : Type*) [Semiring R] :
    PaperLib.Matrix.unfoldEinsteinEquiv R I I (id I R) = PaperLib.Matrix.einsteinOne I := by
  ext i j; simp [PaperLib.Matrix.einsteinOne_apply, ← multiIdxAppend_eq_splitMultiIdxEquiv_symm]

/-- `EinsteinTensor.unfoldEquiv` maps `EinsteinTensor.id I R` to the identity matrix `1`. -/
@[simp, grind =] theorem unfoldEquiv_id (I : Fin n → ℕ) (R : Type*) [Semiring R] :
    unfoldEquiv R I I (id I R) = 1 := by
  rw [unfoldEquiv_eq_einsteinMatrixEquiv, unfoldEinsteinEquiv_id,
    PaperLib.Matrix.einsteinMatrixEquiv_einsteinOne]

/-- Left identity law `mul (id I R) X = X`. -/
@[simp, grind =] theorem id_mul {I : Fin m → ℕ} {K : Fin n → ℕ} {R : Type*} [CommSemiring R]
    (X : Tensor (Fin.append I K) R) : mul (id I R) X = X := by
  apply (unfoldEquiv R I K).injective; simp

/-- Right identity law `mul X (id K R) = X`. -/
@[simp, grind =] theorem mul_id {I : Fin m → ℕ} {K : Fin n → ℕ} {R : Type*} [CommSemiring R]
    (X : Tensor (Fin.append I K) R) : mul X (id K R) = X := by
  apply (unfoldEquiv R I K).injective; simp

/-- Identity law for the tensor–vector action: `mulVec (id I R) v = v`. -/
@[simp, grind =] theorem mulVec_id {I : Fin n → ℕ} {R : Type*} [CommSemiring R] (v : Tensor I R) :
    mulVec (id I R) v = v := by apply (colMajorVecEquiv R I).injective; simp

@[simp, grind =] theorem transpose_id (I : Fin n → ℕ) (R : Type*) [Zero R] [One R] :
    transpose (id I R) = id I R := by
  funext ij; rw [← multiIdxAppend_left_right I I ij, transpose_apply_multiIdxAppend,
    id_apply_multiIdxAppend, id_apply_multiIdxAppend]
  by_cases h : multiIdxLeft I I ij = multiIdxRight I I ij <;> simp [h, Ne.symm]

section SquareOps
variable {I : Fin n → ℕ} {R : Type*}

/-- Einstein trace `∑ i, A (multiIdxAppend I I i i)` of a square tensor `A`. -/
def trace [AddCommMonoid R] (A : Tensor (Fin.append I I) R) : R :=
  ∑ i : MultiIdx I, A (multiIdxAppend I I i i)

/-- Definitional expansion of `EinsteinTensor.trace`. -/
theorem trace_def [AddCommMonoid R] (A : Tensor (Fin.append I I) R) :
    trace A = ∑ i : MultiIdx I, A (multiIdxAppend I I i i) := by rfl

/-- Bridge identifying `EinsteinTensor.trace A` with `PaperLib.Matrix.einsteinTrace`. -/
theorem trace_eq_einsteinTrace [Semiring R] (A : Tensor (Fin.append I I) R) :
    trace A = PaperLib.Matrix.einsteinTrace (PaperLib.Matrix.unfoldEinsteinEquiv R I I A) := by
  rw [PaperLib.Matrix.einsteinTrace_eq_sum]
  simp [trace, ← multiIdxAppend_eq_splitMultiIdxEquiv_symm]

/-- `EinsteinTensor.trace A` equals the matrix trace of `unfoldEquiv R I I A`. -/
theorem trace_eq_matrix_trace [Semiring R] (A : Tensor (Fin.append I I) R) :
    trace A = (unfoldEquiv R I I A).trace := by
  rw [trace_eq_einsteinTrace, unfoldEquiv_eq_einsteinMatrixEquiv]
  exact PaperLib.Matrix.einsteinTrace_eq_trace_einsteinMatrixEquiv _

/-- Additivity of `EinsteinTensor.trace`. -/
theorem trace_add [AddCommMonoid R] (A B : Tensor (Fin.append I I) R) :
    trace (A + B) = trace A + trace B := by simp [trace_def, Finset.sum_add_distrib]

/-- Scalar linearity of `EinsteinTensor.trace`. -/
theorem trace_smul {S : Type*} [AddCommMonoid R] [DistribSMul S R] (c : S)
    (A : Tensor (Fin.append I I) R) : trace (c • A) = c • trace A := by
  simp [trace_def, Finset.smul_sum]

/-- Subtraction linearity of `EinsteinTensor.trace`. -/
theorem trace_sub [AddCommGroup R] (A B : Tensor (Fin.append I I) R) :
    trace (A - B) = trace A - trace B := by simp [trace_def, Finset.sum_sub_distrib]

@[simp, grind =] theorem trace_zero [AddCommMonoid R] :
    trace (0 : Tensor (Fin.append I I) R) = 0 := by simp [trace_def]

@[simp, grind =] theorem trace_transpose [AddCommMonoid R] (A : Tensor (Fin.append I I) R) :
    trace (transpose A) = trace A := by simp [trace_def]

/-- Commutativity of `EinsteinTensor.trace` on Einstein products. -/
theorem trace_mul_comm {K : Fin m → ℕ} [CommSemiring R] (X : Tensor (Fin.append I K) R)
    (Y : Tensor (Fin.append K I) R) : trace (mul X Y) = trace (mul Y X) := by
  rw [trace_eq_einsteinTrace, trace_eq_einsteinTrace, unfoldEinsteinEquiv_mul,
    unfoldEinsteinEquiv_mul]
  exact PaperLib.Matrix.einsteinTrace_einsteinMul_comm _ _

/-- Cyclic invariance of `EinsteinTensor.trace` on triple Einstein products. -/
theorem trace_mul_cycle {K : Fin m → ℕ} {J : Fin l → ℕ} [CommSemiring R]
    (X : Tensor (Fin.append I K) R) (Z : Tensor (Fin.append K J) R)
    (Y : Tensor (Fin.append J I) R) : trace (mul (mul X Z) Y) = trace (mul (mul Y X) Z) := by
  rw [trace_eq_matrix_trace, trace_eq_matrix_trace, unfoldEquiv_mul, unfoldEquiv_mul,
    unfoldEquiv_mul, unfoldEquiv_mul, Matrix.trace_mul_cycle]

/-- Square diagonal tensor with diagonal entries `d : MultiIdx I → R`. -/
def diagonal [Zero R] (d : MultiIdx I → R) : Tensor (Fin.append I I) R :=
  fun ij ↦ if multiIdxLeft I I ij = multiIdxRight I I ij then d (multiIdxLeft I I ij) else 0

/-- Definitional expansion of `EinsteinTensor.diagonal`. -/
theorem diagonal_def [Zero R] (d : MultiIdx I → R) :
    diagonal d =
      fun ij ↦ if multiIdxLeft I I ij = multiIdxRight I I ij then d (multiIdxLeft I I ij) else 0 :=
  by rfl

@[simp, grind =] theorem diagonal_apply_multiIdxAppend [Zero R] (d : MultiIdx I → R)
    (i j : MultiIdx I) : diagonal d (multiIdxAppend I I i j) = if i = j then d i else 0 := by
  simp [diagonal_def]

@[simp, grind =] theorem unfoldEquiv_diagonal [Semiring R] (d : MultiIdx I → R) :
    unfoldEquiv R I I (diagonal d) = Matrix.diagonal (d ∘ (colMajorEquiv I).symm) := by
  ext p q; simp [Matrix.diagonal_apply]

/-- A square tensor `A` is *diagonal* if all off-diagonal entries `i ≠ j` vanish. -/
def IsDiagonal [Zero R] (A : Tensor (Fin.append I I) R) : Prop :=
  ∀ i j : MultiIdx I, i ≠ j → A (multiIdxAppend I I i j) = 0

/-- Definitional expansion of `EinsteinTensor.IsDiagonal`. -/
theorem isDiagonal_def [Zero R] (A : Tensor (Fin.append I I) R) :
    IsDiagonal A ↔ ∀ i j : MultiIdx I, i ≠ j → A (multiIdxAppend I I i j) = 0 := Iff.rfl

@[simp, grind =] theorem isDiagonal_iff [Zero R] {A : Tensor (Fin.append I I) R} :
    IsDiagonal A ↔ ∀ i j : MultiIdx I, i ≠ j → A (multiIdxAppend I I i j) = 0 := Iff.rfl

/-- Bridge identifying `EinsteinTensor.IsDiagonal A` with `PaperLib.Matrix.IsEinsteinDiag`. -/
theorem isDiagonal_iff_isEinsteinDiag [Semiring R] (A : Tensor (Fin.append I I) R) :
    IsDiagonal A ↔
      PaperLib.Matrix.IsEinsteinDiag (PaperLib.Matrix.unfoldEinsteinEquiv R I I A) := by
  rw [isDiagonal_iff, PaperLib.Matrix.isEinsteinDiag_iff_eq_zero_of_ne]
  simp [← multiIdxAppend_eq_splitMultiIdxEquiv_symm]

/-- A square tensor is diagonal iff its canonical unfolding is a diagonal matrix. -/
theorem isDiagonal_iff_unfoldEquiv_eq_diagonal [Semiring R] (A : Tensor (Fin.append I I) R) :
    IsDiagonal A ↔ ∃ d, unfoldEquiv R I I A = Matrix.diagonal d := by
  constructor
  · intro hA; refine ⟨fun p ↦ unfoldEquiv R I I A p p, ?_⟩
    ext p q; by_cases hpq : p = q
    · subst hpq; simp
    · rw [Matrix.diagonal_apply_ne _ hpq, unfoldEquiv_apply]
      exact hA _ _ (fun h ↦ hpq ((colMajorEquiv I).symm.injective h))
  · rintro ⟨d, hd⟩ i j hij
    have hne : colMajorEquiv I i ≠ colMajorEquiv I j := fun h ↦ hij ((colMajorEquiv I).injective h)
    rw [← unfoldEquiv_apply_colMajorEquiv I I A i j, hd, Matrix.diagonal_apply_ne _ hne]

/-- Every `EinsteinTensor.diagonal d` tensor satisfies `EinsteinTensor.IsDiagonal`. -/
theorem isDiagonal_diagonal [Zero R] (d : MultiIdx I → R) : IsDiagonal (diagonal d) :=
  fun _ _ hij ↦ by simp [hij]

/-- The Einstein identity tensor `id I R` is diagonal. -/
theorem isDiagonal_id (I : Fin n → ℕ) (R : Type*) [Zero R] [One R] : IsDiagonal (id I R) :=
  fun _ _ hij ↦ by simp [hij]

/-- A square tensor `A` is *symmetric* if `transpose A = A`. -/
def IsSymmetric (A : Tensor (Fin.append I I) R) : Prop := transpose A = A

/-- Definitional expansion of `EinsteinTensor.IsSymmetric`. -/
theorem isSymmetric_def (A : Tensor (Fin.append I I) R) : IsSymmetric A ↔ transpose A = A := Iff.rfl

@[simp, grind =] theorem isSymmetric_iff {A : Tensor (Fin.append I I) R} :
    IsSymmetric A ↔ transpose A = A := Iff.rfl

/-- A square tensor is symmetric iff its canonical unfolding is a symmetric matrix. -/
theorem isSymmetric_iff_unfoldEquiv [Semiring R] (A : Tensor (Fin.append I I) R) :
    IsSymmetric A ↔ (unfoldEquiv R I I A).IsSymm := by
  rw [isSymmetric_iff, Matrix.IsSymm, ← unfoldEquiv_transpose, (unfoldEquiv R I I).injective.eq_iff]

/-- Over `ℝ`, a square tensor is symmetric iff its canonical unfolding is Hermitian. -/
theorem isSymmetric_iff_isHermitian_unfoldEquiv (A : Tensor (Fin.append I I) ℝ) :
    IsSymmetric A ↔ (unfoldEquiv ℝ I I A).IsHermitian := by
  rw [isSymmetric_iff_unfoldEquiv, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.IsSymm]

/-- The Einstein identity tensor `id I R` is symmetric. -/
theorem isSymmetric_id (I : Fin n → ℕ) (R : Type*) [Zero R] [One R] : IsSymmetric (id I R) :=
  transpose_id I R

/-- Every diagonal tensor `diagonal d` is symmetric. -/
theorem isSymmetric_diagonal [Zero R] (d : MultiIdx I → R) : IsSymmetric (diagonal d) := by
  funext ij; rw [← multiIdxAppend_left_right I I ij]
  simp only [transpose_apply_multiIdxAppend, diagonal_apply_multiIdxAppend]
  by_cases h : multiIdxLeft I I ij = multiIdxRight I I ij <;> simp [h, Ne.symm]

/-- `mul X (transpose X)` is symmetric for every tensor `X`. -/
theorem isSymmetric_mul_transpose {K : Fin m → ℕ} [CommSemiring R] (X : Tensor (Fin.append I K) R) :
    IsSymmetric (mul X (transpose X)) := by simp

/-- `mul (transpose X) X` is symmetric for every tensor `X`. -/
theorem isSymmetric_transpose_mul {K : Fin m → ℕ} [CommSemiring R] (X : Tensor (Fin.append K I) R) :
    IsSymmetric (mul (transpose X) X) := by simp

/-- A square tensor `A` is *Einstein invertible* if it has a two-sided inverse under `mul`. -/
def IsInvertible [CommSemiring R] (A : Tensor (Fin.append I I) R) : Prop :=
  ∃ B : Tensor (Fin.append I I) R, mul A B = id I R ∧ mul B A = id I R

/-- Definitional expansion of `EinsteinTensor.IsInvertible`. -/
theorem isInvertible_def [CommSemiring R] (A : Tensor (Fin.append I I) R) :
    IsInvertible A ↔ ∃ B : Tensor (Fin.append I I) R, mul A B = id I R ∧ mul B A = id I R := Iff.rfl

@[simp, grind =] theorem isInvertible_iff [CommSemiring R] {A : Tensor (Fin.append I I) R} :
    IsInvertible A ↔ ∃ B : Tensor (Fin.append I I) R, mul A B = id I R ∧ mul B A = id I R := Iff.rfl

/-- Bridge identifying `EinsteinTensor.IsInvertible A` with
`PaperLib.Matrix.IsEinsteinInvertible`. -/
theorem isInvertible_iff_isEinsteinInvertible [CommSemiring R] (A : Tensor (Fin.append I I) R) :
    IsInvertible A ↔
      PaperLib.Matrix.IsEinsteinInvertible (PaperLib.Matrix.unfoldEinsteinEquiv R I I A) := by
  rw [isInvertible_iff, PaperLib.Matrix.isEinsteinInvertible_def]
  constructor
  · rintro ⟨B, hAB, hBA⟩; exact ⟨PaperLib.Matrix.unfoldEinsteinEquiv R I I B,
      by simp [← unfoldEinsteinEquiv_mul, hAB], by simp [← unfoldEinsteinEquiv_mul, hBA]⟩
  · rintro ⟨X, hAX, hXA⟩; exact ⟨(PaperLib.Matrix.unfoldEinsteinEquiv R I I).symm X,
      (PaperLib.Matrix.unfoldEinsteinEquiv R I I).injective (by simp [hAX]),
      (PaperLib.Matrix.unfoldEinsteinEquiv R I I).injective (by simp [hXA])⟩

/-- A square tensor is Einstein invertible iff its canonical unfolding is a unit. -/
theorem isInvertible_iff_isUnit_unfoldEquiv [CommSemiring R] (A : Tensor (Fin.append I I) R) :
    IsInvertible A ↔ IsUnit (unfoldEquiv R I I A) := by
  rw [isInvertible_iff_isEinsteinInvertible, unfoldEquiv_eq_einsteinMatrixEquiv]
  exact PaperLib.Matrix.isEinsteinInvertible_iff_einsteinMatrixEquiv _

/-- Canonical Einstein inverse over a commutative ring `R`, factored through
`PaperLib.Matrix.einsteinInv`. -/
noncomputable def inv [CommRing R] (A : Tensor (Fin.append I I) R) : Tensor (Fin.append I I) R :=
  (PaperLib.Matrix.unfoldEinsteinEquiv R I I).symm
    (PaperLib.Matrix.einsteinInv (PaperLib.Matrix.unfoldEinsteinEquiv R I I A))

/-- Bridge expressing `PaperLib.Matrix.unfoldEinsteinEquiv` of `EinsteinTensor.inv`. -/
@[simp, grind =] theorem unfoldEinsteinEquiv_inv [CommRing R] (A : Tensor (Fin.append I I) R) :
    PaperLib.Matrix.unfoldEinsteinEquiv R I I (inv A) =
      PaperLib.Matrix.einsteinInv (PaperLib.Matrix.unfoldEinsteinEquiv R I I A) := by
  rw [inv, LinearEquiv.apply_symm_apply]

/-- Definitional expansion of `EinsteinTensor.inv`. -/
theorem inv_def [CommRing R] (A : Tensor (Fin.append I I) R) :
    inv A = (unfoldEquiv R I I).symm (unfoldEquiv R I I A)⁻¹ := by
  apply (unfoldEquiv R I I).injective
  rw [LinearEquiv.apply_symm_apply, unfoldEquiv_eq_einsteinMatrixEquiv, unfoldEinsteinEquiv_inv]
  exact PaperLib.Matrix.einsteinMatrixEquiv_einsteinInv _

@[simp, grind =] theorem unfoldEquiv_inv [CommRing R] (A : Tensor (Fin.append I I) R) :
    unfoldEquiv R I I (inv A) = (unfoldEquiv R I I A)⁻¹ := by
  rw [inv_def, LinearEquiv.apply_symm_apply]

/-- Right inverse identity `mul A (inv A) = id I R` for an invertible tensor `A`. -/
theorem mul_inv_of_isInvertible [CommRing R] {A : Tensor (Fin.append I I) R} (hA : IsInvertible A) :
    mul A (inv A) = id I R := (PaperLib.Matrix.unfoldEinsteinEquiv R I I).injective <| by
  simpa using ((isInvertible_iff_isEinsteinInvertible A).mp hA).einsteinMul_einsteinInv

/-- Left inverse identity `mul (inv A) A = id I R` for an invertible tensor `A`. -/
theorem inv_mul_of_isInvertible [CommRing R] {A : Tensor (Fin.append I I) R} (hA : IsInvertible A) :
    mul (inv A) A = id I R := (PaperLib.Matrix.unfoldEinsteinEquiv R I I).injective <| by
  simpa using ((isInvertible_iff_isEinsteinInvertible A).mp hA).einsteinInv_einsteinMul

/-- A square tensor `U` is orthogonal with respect to the Einstein transpose
(`Uᵀ * U = I` and `U * Uᵀ = I`); over `ℝ` this coincides with being unitary. -/
def IsUnitary [CommSemiring R] (U : Tensor (Fin.append I I) R) : Prop :=
  mul (transpose U) U = id I R ∧ mul U (transpose U) = id I R

/-- Definitional expansion of `EinsteinTensor.IsUnitary`. -/
theorem isUnitary_def [CommSemiring R] (U : Tensor (Fin.append I I) R) :
    IsUnitary U ↔ mul (transpose U) U = id I R ∧ mul U (transpose U) = id I R := Iff.rfl

@[simp, grind =] theorem isUnitary_iff [CommSemiring R] {U : Tensor (Fin.append I I) R} :
    IsUnitary U ↔ mul (transpose U) U = id I R ∧ mul U (transpose U) = id I R := Iff.rfl

/-- Over `ℝ`, a square tensor is unitary iff its unfolding lies in `Matrix.unitaryGroup`. -/
theorem isUnitary_iff_mem_unitaryGroup (U : Tensor (Fin.append I I) ℝ) :
    IsUnitary U ↔ unfoldEquiv ℝ I I U ∈ Matrix.unitaryGroup (Fin (∏ r, I r)) ℝ := by
  rw [isUnitary_iff, Matrix.mem_unitaryGroup_iff]
  have hstar : star (unfoldEquiv ℝ I I U) = (unfoldEquiv ℝ I I U)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨fun ⟨_, h2⟩ ↦ by rw [hstar, ← unfoldEquiv_transpose, ← unfoldEquiv_mul, h2,
    unfoldEquiv_id], fun h2 ↦ ?_⟩
  have h1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr h2)
  rw [hstar] at h1 h2
  exact ⟨(unfoldEquiv ℝ I I).injective (by rw [unfoldEquiv_mul, unfoldEquiv_transpose,
    unfoldEquiv_id, h1]), (unfoldEquiv ℝ I I).injective (by rw [unfoldEquiv_mul,
    unfoldEquiv_transpose, unfoldEquiv_id, h2])⟩

/-- The Einstein identity tensor `id I R` is orthogonal (`IsUnitary`). -/
theorem isUnitary_id (I : Fin n → ℕ) (R : Type*) [CommSemiring R] : IsUnitary (id I R) := by simp

/-- The transpose of an orthogonal (`IsUnitary`) tensor is orthogonal. -/
theorem isUnitary_transpose [CommSemiring R] {U : Tensor (Fin.append I I) R} (hU : IsUnitary U) :
    IsUnitary (transpose U) := by simpa only [isUnitary_iff, transpose_transpose] using And.symm hU

/-- The Einstein product of two orthogonal (`IsUnitary`) tensors is orthogonal. -/
theorem isUnitary_mul [CommSemiring R] {U V : Tensor (Fin.append I I) R} (hU : IsUnitary U)
    (hV : IsUnitary V) : IsUnitary (mul U V) := by
  refine ⟨?_, ?_⟩
  · rw [transpose_mul, mul_assoc, ← mul_assoc (transpose U) U V, hU.1, id_mul, hV.1]
  · rw [transpose_mul, mul_assoc, ← mul_assoc V (transpose V) (transpose U), hV.2, id_mul, hU.2]

/-- Every orthogonal (`IsUnitary`) tensor is Einstein invertible (with inverse `transpose U`). -/
theorem IsUnitary.isInvertible [CommSemiring R] {U : Tensor (Fin.append I I) R} (hU : IsUnitary U) :
    IsInvertible U := ⟨transpose U, hU.2, hU.1⟩

/-- A real square tensor `A` is *positive semidefinite* if it is symmetric and satisfies
`0 ≤ ⟨x, mulVec A x⟩_F` for all `x : Tensor I ℝ`. -/
def IsPosSemidef (A : Tensor (Fin.append I I) ℝ) : Prop :=
  IsSymmetric A ∧ ∀ x : Tensor I ℝ, 0 ≤ frobeniusInner x (mulVec A x)

/-- Definitional expansion of `EinsteinTensor.IsPosSemidef`. -/
theorem isPosSemidef_def (A : Tensor (Fin.append I I) ℝ) :
    IsPosSemidef A ↔ IsSymmetric A ∧ ∀ x : Tensor I ℝ, 0 ≤ frobeniusInner x (mulVec A x) := Iff.rfl

@[simp, grind =] theorem isPosSemidef_iff {A : Tensor (Fin.append I I) ℝ} :
    IsPosSemidef A ↔ IsSymmetric A ∧ ∀ x : Tensor I ℝ, 0 ≤ frobeniusInner x (mulVec A x) := Iff.rfl

/-- A real square tensor `A` is *positive definite* if it is symmetric and satisfies
`0 < ⟨x, mulVec A x⟩_F` for all nonzero `x : Tensor I ℝ`. -/
def IsPosDef (A : Tensor (Fin.append I I) ℝ) : Prop :=
  IsSymmetric A ∧ ∀ x : Tensor I ℝ, x ≠ 0 → 0 < frobeniusInner x (mulVec A x)

/-- Definitional expansion of `EinsteinTensor.IsPosDef`. -/
theorem isPosDef_def (A : Tensor (Fin.append I I) ℝ) :
    IsPosDef A ↔ IsSymmetric A ∧ ∀ x : Tensor I ℝ, x ≠ 0 → 0 < frobeniusInner x (mulVec A x) :=
  Iff.rfl

@[simp, grind =] theorem isPosDef_iff {A : Tensor (Fin.append I I) ℝ} :
    IsPosDef A ↔ IsSymmetric A ∧ ∀ x : Tensor I ℝ, x ≠ 0 → 0 < frobeniusInner x (mulVec A x) :=
  Iff.rfl

private lemma frobeniusInner_mulVec_eq_dotProduct (A : Tensor (Fin.append I I) ℝ) (x : Tensor I ℝ) :
    frobeniusInner x (mulVec A x) =
      star (colMajorVecEquiv ℝ I x) ⬝ᵥ (unfoldEquiv ℝ I I A *ᵥ colMajorVecEquiv ℝ I x) := by
  rw [← dotProduct_colMajorVecEquiv_eq_frobeniusInner, colMajorVecEquiv_mulVec, star_trivial]

/-- A real square tensor is positive semidefinite iff its canonical unfolding is `PosSemidef`. -/
theorem isPosSemidef_iff_unfoldEquiv (A : Tensor (Fin.append I I) ℝ) :
    IsPosSemidef A ↔ (unfoldEquiv ℝ I I A).PosSemidef := by
  rw [isPosSemidef_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    isSymmetric_iff_isHermitian_unfoldEquiv]
  refine and_congr_right fun _ ↦ ⟨fun h v ↦ by
    have hv := h ((colMajorVecEquiv ℝ I).symm v)
    rwa [frobeniusInner_mulVec_eq_dotProduct, LinearEquiv.apply_symm_apply] at hv,
    fun h x ↦ by rw [frobeniusInner_mulVec_eq_dotProduct]; exact h _⟩

/-- A real square tensor is positive definite iff its canonical unfolding is `PosDef`. -/
theorem isPosDef_iff_unfoldEquiv (A : Tensor (Fin.append I I) ℝ) :
    IsPosDef A ↔ (unfoldEquiv ℝ I I A).PosDef := by
  rw [isPosDef_iff, Matrix.posDef_iff_dotProduct_mulVec, isSymmetric_iff_isHermitian_unfoldEquiv]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ by
    have hpos := h ((colMajorVecEquiv ℝ I).symm v) fun h0 ↦
      hv (by simpa using congr_arg (colMajorVecEquiv ℝ I) h0)
    rwa [frobeniusInner_mulVec_eq_dotProduct, LinearEquiv.apply_symm_apply] at hpos,
    fun h x hx ↦ by
      rw [frobeniusInner_mulVec_eq_dotProduct]
      exact h fun h0 ↦ hx ((colMajorVecEquiv ℝ I).injective (by simpa using h0))⟩

/-- Every positive definite tensor is positive semidefinite. -/
theorem IsPosDef.isPosSemidef {A : Tensor (Fin.append I I) ℝ} (hA : IsPosDef A) : IsPosSemidef A :=
  (isPosSemidef_iff_unfoldEquiv A).mpr ((isPosDef_iff_unfoldEquiv A).mp hA).posSemidef

/-- Every positive definite real tensor is Einstein invertible. -/
theorem IsPosDef.isInvertible {A : Tensor (Fin.append I I) ℝ} (hA : IsPosDef A) : IsInvertible A :=
  (isInvertible_iff_isUnit_unfoldEquiv A).mpr ((isPosDef_iff_unfoldEquiv A).mp hA).isUnit

/-- The real Einstein identity tensor `id I ℝ` is positive definite. -/
theorem isPosDef_id (I : Fin n → ℕ) : IsPosDef (id I ℝ) := by
  refine ⟨isSymmetric_id I ℝ, fun x hx ↦ ?_⟩; rw [mulVec_id]
  exact lt_of_le_of_ne (frobeniusInner_self_nonneg x)
    (Ne.symm (mt (frobeniusInner_self_eq_zero x).mp hx))

end SquareOps

/-- Rectangular tensor `A` is *left `Ψ`-invertible* if `unfoldEquiv R I K A` has a left inverse. -/
def IsLeftPsiInvertible {I : Fin m → ℕ} {K : Fin n → ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor (Fin.append I K) R) : Prop :=
  ∃ L : Matrix (Fin (∏ s, K s)) (Fin (∏ r, I r)) R, L * unfoldEquiv R I K A = 1

/-- Definitional expansion of `EinsteinTensor.IsLeftPsiInvertible`. -/
theorem isLeftPsiInvertible_def {I : Fin m → ℕ} {K : Fin n → ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor (Fin.append I K) R) :
    IsLeftPsiInvertible A ↔
      ∃ L : Matrix (Fin (∏ s, K s)) (Fin (∏ r, I r)) R, L * unfoldEquiv R I K A = 1 := Iff.rfl

@[simp, grind =] theorem isLeftPsiInvertible_iff {I : Fin m → ℕ} {K : Fin n → ℕ} {R : Type*}
    [CommSemiring R] {A : Tensor (Fin.append I K) R} :
    IsLeftPsiInvertible A ↔
      ∃ L : Matrix (Fin (∏ s, K s)) (Fin (∏ r, I r)) R, L * unfoldEquiv R I K A = 1 := Iff.rfl

/-- A rectangular tensor `A` is *right `Ψ`-invertible* if `unfoldEquiv R I K A` has a right
inverse. -/
def IsRightPsiInvertible {I : Fin m → ℕ} {K : Fin n → ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor (Fin.append I K) R) : Prop :=
  ∃ B : Matrix (Fin (∏ s, K s)) (Fin (∏ r, I r)) R, unfoldEquiv R I K A * B = 1

/-- Definitional expansion of `EinsteinTensor.IsRightPsiInvertible`. -/
theorem isRightPsiInvertible_def {I : Fin m → ℕ} {K : Fin n → ℕ} {R : Type*} [CommSemiring R]
    (A : Tensor (Fin.append I K) R) :
    IsRightPsiInvertible A ↔
      ∃ B : Matrix (Fin (∏ s, K s)) (Fin (∏ r, I r)) R, unfoldEquiv R I K A * B = 1 := Iff.rfl

@[simp, grind =] theorem isRightPsiInvertible_iff {I : Fin m → ℕ} {K : Fin n → ℕ} {R : Type*}
    [CommSemiring R] {A : Tensor (Fin.append I K) R} :
    IsRightPsiInvertible A ↔
      ∃ B : Matrix (Fin (∏ s, K s)) (Fin (∏ r, I r)) R, unfoldEquiv R I K A * B = 1 := Iff.rfl

/-- Every Einstein invertible square tensor is left `Ψ`-invertible. -/
theorem IsInvertible.isLeftPsiInvertible {I : Fin n → ℕ} {R : Type*} [CommSemiring R]
    {A : Tensor (Fin.append I I) R} (hA : IsInvertible A) : IsLeftPsiInvertible A :=
  let ⟨B, _, hBA⟩ := hA; ⟨unfoldEquiv R I I B, by rw [← unfoldEquiv_mul, hBA, unfoldEquiv_id]⟩

/-- Every Einstein invertible square tensor is right `Ψ`-invertible. -/
theorem IsInvertible.isRightPsiInvertible {I : Fin n → ℕ} {R : Type*} [CommSemiring R]
    {A : Tensor (Fin.append I I) R} (hA : IsInvertible A) : IsRightPsiInvertible A :=
  let ⟨B, hAB, _⟩ := hA; ⟨unfoldEquiv R I I B, by rw [← unfoldEquiv_mul, hAB, unfoldEquiv_id]⟩

end EinsteinAlgebra

/-! ### 4. Frobenius–trace duality, unitary invariance, and last-mode product -/

section FrobeniusAndLastMode

variable {l m n k r : ℕ}

/-- `Matrix.frobeniusInner` on flat `(m + n)`-mode real tensors agrees with
`PaperLib.Matrix.einsteinInner` under `PaperLib.Matrix.unfoldEinsteinEquiv ℝ I K`. -/
theorem frobeniusInner_eq_einsteinInner {I : Fin m → ℕ} {K : Fin n → ℕ}
    (X Y : Tensor (Fin.append I K) ℝ) :
    frobeniusInner X Y = PaperLib.Matrix.einsteinInner
      (PaperLib.Matrix.unfoldEinsteinEquiv ℝ I K X)
      (PaperLib.Matrix.unfoldEinsteinEquiv ℝ I K Y) := by
  have h := (PaperLib.Matrix.einsteinInner_eq_frobeniusInner
    (PaperLib.Matrix.unfoldEinsteinEquiv ℝ I K X)
    (PaperLib.Matrix.unfoldEinsteinEquiv ℝ I K Y)).symm
  rwa [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h

/-- `Matrix.frobeniusNorm` on flat `(m + n)`-mode real tensors agrees with
`PaperLib.Matrix.einsteinFrobNorm` under `PaperLib.Matrix.unfoldEinsteinEquiv ℝ I K`. -/
theorem frobeniusNorm_eq_einsteinFrobNorm {I : Fin m → ℕ} {K : Fin n → ℕ}
    (X : Tensor (Fin.append I K) ℝ) :
    frobeniusNorm X =
      PaperLib.Matrix.einsteinFrobNorm (PaperLib.Matrix.unfoldEinsteinEquiv ℝ I K X) := by
  rw [frobeniusNorm_def, PaperLib.Matrix.einsteinFrobNorm_def, frobeniusInner_eq_einsteinInner]

/-- Trace duality: `⟨X, Y⟩_F = trace (mul (transpose X) Y)`. -/
theorem frobeniusInner_eq_trace_transpose_mul {I : Fin m → ℕ} {K : Fin n → ℕ}
    (X Y : Tensor (Fin.append I K) ℝ) : frobeniusInner X Y = trace (mul (transpose X) Y) := by
  rw [frobeniusInner_def, trace_def, ← (multiIdxAppendEquiv I K).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_apply_multiIdxAppend]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Commuted trace duality: `⟨X, Y⟩_F = trace (mul Y (transpose X))`. -/
theorem frobeniusInner_eq_trace_mul_transpose {I : Fin m → ℕ} {K : Fin n → ℕ}
    (X Y : Tensor (Fin.append I K) ℝ) : frobeniusInner X Y = trace (mul Y (transpose X)) :=
  (frobeniusInner_eq_trace_transpose_mul X Y).trans (trace_mul_comm (transpose X) Y)

/-- Squared Frobenius norm as the trace of `mul (transpose X) X`. -/
theorem frobeniusNorm_sq_eq_trace_transpose_mul {I : Fin m → ℕ} {K : Fin n → ℕ}
    (X : Tensor (Fin.append I K) ℝ) : frobeniusNorm X ^ 2 = trace (mul (transpose X) X) := by
  rw [sq_frobeniusNorm, frobeniusInner_eq_trace_transpose_mul]

/-- Squared Frobenius norm as the trace of `mul X (transpose X)`. -/
theorem frobeniusNorm_sq_eq_trace_mul_transpose {I : Fin m → ℕ} {K : Fin n → ℕ}
    (X : Tensor (Fin.append I K) ℝ) : frobeniusNorm X ^ 2 = trace (mul X (transpose X)) := by
  rw [sq_frobeniusNorm, frobeniusInner_eq_trace_mul_transpose]

/-- Left multiplication by a unitary tensor preserves `Matrix.frobeniusInner`. -/
theorem frobeniusInner_mul_unitary_left {I : Fin m → ℕ} {K : Fin n → ℕ}
    {U : Tensor (Fin.append I I) ℝ} (hU : IsUnitary U) (X Y : Tensor (Fin.append I K) ℝ) :
    frobeniusInner (mul U X) (mul U Y) = frobeniusInner X Y := by
  rw [frobeniusInner_eq_trace_transpose_mul, frobeniusInner_eq_trace_transpose_mul, transpose_mul,
    mul_assoc, ← mul_assoc (transpose U) U Y, hU.1, id_mul]

/-- Left multiplication by a unitary tensor preserves `Matrix.frobeniusNorm`. -/
theorem frobeniusNorm_mul_unitary_left {I : Fin m → ℕ} {K : Fin n → ℕ}
    {U : Tensor (Fin.append I I) ℝ} (hU : IsUnitary U) (X : Tensor (Fin.append I K) ℝ) :
    frobeniusNorm (mul U X) = frobeniusNorm X := by
  rw [frobeniusNorm_def, frobeniusNorm_def, frobeniusInner_mul_unitary_left hU]

/-- Frontal-slice decomposition of the real Frobenius inner product. -/
theorem frobeniusInner_eq_sum_frontalSlice {I : Fin m → ℕ}
    (X Y : Tensor (Fin.append I (singleDim n)) ℝ) :
    frobeniusInner X Y = ∑ j : Fin n, frobeniusInner (frontalSlice X j) (frontalSlice Y j) := by
  rw [frobeniusInner_def, ← (multiIdxAppendEquiv I (singleDim n)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun k ↦ ?_
  rw [frobeniusInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [singleDim_multiIdx_eq_const]

/-- Frontal-slice decomposition of the squared real Frobenius norm. -/
theorem frobeniusNorm_sq_eq_sum_frontalSlice {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    frobeniusNorm X ^ 2 = ∑ j : Fin n, frobeniusNorm (frontalSlice X j) ^ 2 := by
  simp_rw [sq_frobeniusNorm]; exact frobeniusInner_eq_sum_frontalSlice X X

/-- Last-mode matrix–tensor product contracting the trailing mode `singleDim n` of `X` by
`U : Matrix (Fin k) (Fin n) R`. -/
def lastModeProd {I : Fin m → ℕ} {R : Type*} [CommSemiring R]
    (X : Tensor (Fin.append I (singleDim n)) R) (U : Matrix (Fin k) (Fin n) R) :
    Tensor (Fin.append I (singleDim k)) R :=
  ofFrontalSlices fun a i ↦ ∑ b : Fin n, U a b * frontalSlice X b i

/-- Definitional expansion of `EinsteinTensor.lastModeProd`. -/
theorem lastModeProd_def {I : Fin m → ℕ} {R : Type*} [CommSemiring R]
    (X : Tensor (Fin.append I (singleDim n)) R) (U : Matrix (Fin k) (Fin n) R) :
    lastModeProd X U = ofFrontalSlices fun a i ↦ ∑ b : Fin n, U a b * frontalSlice X b i := by rfl

/-- The `a`-th frontal slice of `lastModeProd X U` is `∑ b, U a b • frontalSlice X b`. -/
@[simp, grind =] theorem frontalSlice_lastModeProd {I : Fin m → ℕ} {R : Type*} [CommSemiring R]
    (X : Tensor (Fin.append I (singleDim n)) R) (U : Matrix (Fin k) (Fin n) R) (a : Fin k) :
    frontalSlice (lastModeProd X U) a = ∑ b : Fin n, U a b • frontalSlice X b := by
  funext i; simp [lastModeProd_def, Finset.sum_apply]

/-- The trailing mode dimension of `Fin.append I (singleDim n)` at `Fin.last m` equals `n`. -/
theorem append_singleDim_last (I : Fin m → ℕ) (n : ℕ) :
    Fin.append I (singleDim n) (Fin.last m) = n := by
  have h : Fin.last m = Fin.natAdd m (0 : Fin 1) := Fin.ext rfl; rw [h, Fin.append_right]

/-- For square `U : Matrix (Fin n) (Fin n) R`, `lastModeProd X U` coincides with
`Matrix.modeEndo (Fin.last m)` along `finCongr (append_singleDim_last I n)`. -/
theorem lastModeProd_eq_modeEndo {I : Fin m → ℕ} {R : Type*} [CommSemiring R]
    (X : Tensor (Fin.append I (singleDim n)) R) (U : Matrix (Fin n) (Fin n) R) :
    lastModeProd X U = modeEndo (Fin.last m)
      (U.submatrix (finCongr (append_singleDim_last I n))
        (finCongr (append_singleDim_last I n))) X := by
  let e : Fin (Fin.append I (singleDim n) (Fin.last m)) ≃ Fin n :=
    finCongr (append_singleDim_last I n)
  funext ik
  rw [← multiIdxAppend_left_right I (singleDim n) ik,
    ← singleDim_multiIdx_eq_const (multiIdxRight I (singleDim n) ik)]
  set i := multiIdxLeft I (singleDim n) ik; set a := multiIdxRight I (singleDim n) ik 0
  rw [← frontalSlice_apply (lastModeProd X U) a i, frontalSlice_lastModeProd, modeEndo_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, submatrix_apply]
  refine (Fintype.sum_equiv e _ _ fun s ↦ ?_).symm
  have hlast : Fin.last m = Fin.natAdd m (0 : Fin 1) := Fin.ext rfl
  have hval : ∀ b : Fin n, (multiIdxAppend I (singleDim n) i (fun _ ↦ b) (Fin.last m) : ℕ) =
      b.val :=
    fun b ↦ by cases hlast; exact congr_arg Fin.val (multiIdxAppend_natAdd I _ i _ 0)
  have hupd : Function.update (multiIdxAppend I (singleDim n) i (fun _ ↦ a)) (Fin.last m) s =
      multiIdxAppend I (singleDim n) i (fun _ ↦ e s) := by
    funext t
    refine Fin.addCases (motive := fun u ↦
        Function.update (multiIdxAppend I (singleDim n) i (fun _ ↦ a)) (Fin.last m) s u =
          multiIdxAppend I (singleDim n) i (fun _ ↦ e s) u) (fun r ↦ ?_) (fun u ↦ ?_) t
    · have hne : Fin.castAdd 1 r ≠ Fin.last m := fun heq ↦ by
        have hv := congr_arg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_last] at hv; omega
      rw [Function.update_of_ne hne, multiIdxAppend_castAdd, multiIdxAppend_castAdd]
    · obtain rfl : u = 0 := Fin.eq_zero u
      rw [← hlast, Function.update_self]; exact Fin.ext (hval (e s)).symm
  have ha : e (multiIdxAppend I (singleDim n) i (fun _ ↦ a) (Fin.last m)) = a := Fin.ext (hval a)
  rw [ha, hupd, frontalSlice_apply]

/-- Unfolding `lastModeProd X U` into a slice matrix right-multiplies by `Uᵀ`. -/
theorem unfoldSliceMatrix_lastModeProd {I : Fin m → ℕ} {R : Type*} [CommSemiring R]
    (X : Tensor (Fin.append I (singleDim n)) R) (U : Matrix (Fin k) (Fin n) R) :
    unfoldSliceMatrix R I (lastModeProd X U) = unfoldSliceMatrix R I X * Uᵀ := by
  ext p a; obtain ⟨i, rfl⟩ := (colMajorEquiv I).surjective p
  simp only [unfoldSliceMatrix_apply_colMajorEquiv, frontalSlice_lastModeProd, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Slice-matrix unfolding of a left Einstein product `mul P X`. -/
theorem unfoldSliceMatrix_mul {J : Fin l → ℕ} {I : Fin m → ℕ} {R : Type*} [CommSemiring R]
    (P : Tensor (Fin.append J I) R) (X : Tensor (Fin.append I (singleDim n)) R) :
    unfoldSliceMatrix R J (mul P X) = unfoldEquiv R J I P * unfoldSliceMatrix R I X := by
  ext p j; simp [unfoldSliceMatrix_eq_submatrix, unfoldEquiv_mul, Matrix.mul_apply]

/-- Unfolding `mul X (transpose Y)` factors through `unfoldSliceMatrix`. -/
theorem unfoldEquiv_mul_transpose_slice {I : Fin m → ℕ} {R : Type*} [CommSemiring R]
    (X Y : Tensor (Fin.append I (singleDim n)) R) :
    unfoldEquiv R I I (mul X (transpose Y)) =
      unfoldSliceMatrix R I X * (unfoldSliceMatrix R I Y)ᵀ := by
  rw [unfoldEquiv_mul, unfoldEquiv_transpose]; ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, unfoldSliceMatrix_eq_submatrix,
    submatrix_apply, id_eq]
  exact Fintype.sum_equiv (singleDimProdEquiv n) _ _ fun s ↦ by simp

/-- Unfolding `mul (transpose X) Y` via `unfoldMatrix` yields
`(unfoldSliceMatrix R I X)ᵀ * unfoldSliceMatrix R I Y`. -/
theorem unfoldMatrix_transpose_mul_slice {I : Fin m → ℕ} {R : Type*} [CommSemiring R]
    (X : Tensor (Fin.append I (singleDim n)) R) (Y : Tensor (Fin.append I (singleDim k)) R) :
    unfoldMatrix R n k (mul (transpose X) Y) =
      (unfoldSliceMatrix R I X)ᵀ * unfoldSliceMatrix R I Y := by
  ext a b
  rw [unfoldMatrix_eq_submatrix, submatrix_apply, unfoldEquiv_mul, unfoldEquiv_transpose]
  simp [Matrix.mul_apply, unfoldSliceMatrix_eq_submatrix]

/-- Associativity between left Einstein multiplication and `EinsteinTensor.lastModeProd`. -/
theorem mul_lastModeProd {J : Fin l → ℕ} {I : Fin m → ℕ} {R : Type*} [CommSemiring R]
    (P : Tensor (Fin.append J I) R) (X : Tensor (Fin.append I (singleDim n)) R)
    (U : Matrix (Fin k) (Fin n) R) : mul P (lastModeProd X U) = lastModeProd (mul P X) U :=
  (unfoldSliceMatrix R J).injective
    (by simp [unfoldSliceMatrix_mul, unfoldSliceMatrix_lastModeProd, Matrix.mul_assoc])

/-- Composition law for iterated `EinsteinTensor.lastModeProd`. -/
theorem lastModeProd_lastModeProd {I : Fin m → ℕ} {R : Type*} [CommSemiring R]
    (X : Tensor (Fin.append I (singleDim n)) R) (U : Matrix (Fin k) (Fin n) R)
    (V : Matrix (Fin r) (Fin k) R) :
    lastModeProd (lastModeProd X U) V = lastModeProd X (V * U) :=
  (unfoldSliceMatrix R I).injective
    (by simp [unfoldSliceMatrix_lastModeProd, Matrix.transpose_mul, Matrix.mul_assoc])

/-- Identity law for `EinsteinTensor.lastModeProd`. -/
@[simp, grind =] theorem lastModeProd_one {I : Fin m → ℕ} {R : Type*} [CommSemiring R]
    (X : Tensor (Fin.append I (singleDim n)) R) :
    lastModeProd X (1 : Matrix (Fin n) (Fin n) R) = X :=
  (unfoldSliceMatrix R I).injective (by simp [unfoldSliceMatrix_lastModeProd])

/-- Additivity of `EinsteinTensor.lastModeProd` in the tensor argument. -/
theorem lastModeProd_add_left {I : Fin m → ℕ} {R : Type*} [CommSemiring R]
    (X Y : Tensor (Fin.append I (singleDim n)) R) (U : Matrix (Fin k) (Fin n) R) :
    lastModeProd (X + Y) U = lastModeProd X U + lastModeProd Y U :=
  (unfoldSliceMatrix R I).injective (by simp [unfoldSliceMatrix_lastModeProd, Matrix.add_mul])

/-- Subtraction linearity of `EinsteinTensor.lastModeProd` in the tensor argument. -/
theorem lastModeProd_sub_left {I : Fin m → ℕ} {R : Type*} [CommRing R]
    (X Y : Tensor (Fin.append I (singleDim n)) R) (U : Matrix (Fin k) (Fin n) R) :
    lastModeProd (X - Y) U = lastModeProd X U - lastModeProd Y U :=
  (unfoldSliceMatrix R I).injective (by simp [unfoldSliceMatrix_lastModeProd, Matrix.sub_mul])

/-- Scalar linearity of `EinsteinTensor.lastModeProd` in the tensor argument. -/
theorem lastModeProd_smul_left {I : Fin m → ℕ} {R : Type*} [CommSemiring R] (c : R)
    (X : Tensor (Fin.append I (singleDim n)) R) (U : Matrix (Fin k) (Fin n) R) :
    lastModeProd (c • X) U = c • lastModeProd X U :=
  (unfoldSliceMatrix R I).injective (by simp [unfoldSliceMatrix_lastModeProd])

end FrobeniusAndLastMode

/-! ### 5. Concrete order-4 (`2 × 2 × 2 × 2`) nontrivial witnesses -/
section Witnesses

/-- Two-mode dimension profile `![2, 2]` (square tensors have shape `2 × 2 × 2 × 2`). -/
def dimTwoTwo : Fin 2 → ℕ := ![2, 2]

/-- Definitional expansion of `EinsteinTensor.dimTwoTwo`. -/
theorem dimTwoTwo_def : dimTwoTwo = ![2, 2] := by rfl

private lemma prod_dimTwoTwo : (∏ r : Fin 2, dimTwoTwo r) = 4 := by
  simp [dimTwoTwo, Fin.prod_univ_two]

private def posDefWitnessMatrix : Matrix (Fin (∏ r, dimTwoTwo r)) (Fin (∏ r, dimTwoTwo r)) ℝ :=
  1 + Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)

private def posDefWitness : Tensor (Fin.append dimTwoTwo dimTwoTwo) ℝ :=
  (unfoldEquiv ℝ dimTwoTwo dimTwoTwo).symm posDefWitnessMatrix

private theorem isPosDef_posDefWitness : IsPosDef posDefWitness := by
  rw [isPosDef_iff_unfoldEquiv, posDefWitness, LinearEquiv.apply_symm_apply,
    Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             ext p q; simp [posDefWitnessMatrix, Matrix.one_apply, Matrix.vecMulVec_apply,
               eq_comm], fun x hx ↦ ?_⟩
  have hq : star x ⬝ᵥ (posDefWitnessMatrix *ᵥ x) = (∑ p, x p ^ 2) + (∑ p, x p) ^ 2 := by
    rw [posDefWitnessMatrix, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, mul_one,
      one_mul, sq]
    rw [← Finset.sum_mul]
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hx
  have hpos : 0 < ∑ p, x p ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hp₀)
    (Finset.single_le_sum (fun p _ ↦ sq_nonneg (x p)) (Finset.mem_univ p₀))
  rw [hq]; nlinarith [sq_nonneg (∑ p, x p)]

example : IsSymmetric posDefWitness ∧ IsPosDef posDefWitness ∧ IsPosSemidef posDefWitness ∧
    IsInvertible posDefWitness ∧ ¬ IsDiagonal posDefWitness ∧ ¬ IsUnitary posDefWitness := by
  refine ⟨isPosDef_posDefWitness.1, isPosDef_posDefWitness, isPosDef_posDefWitness.isPosSemidef,
    isPosDef_posDefWitness.isInvertible, fun hdiag ↦ ?_, fun hU ↦ ?_⟩
  · let i₀ : MultiIdx dimTwoTwo := fun r ↦ ⟨0, by fin_cases r <;> simp [dimTwoTwo]⟩
    let i₁ : MultiIdx dimTwoTwo := fun r ↦ ⟨1, by fin_cases r <;> simp [dimTwoTwo]⟩
    have hne : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congr_arg Fin.val (congr_fun h 0)
    have hcm : colMajorEquiv dimTwoTwo i₀ ≠ colMajorEquiv dimTwoTwo i₁ :=
      fun h ↦ hne ((colMajorEquiv dimTwoTwo).injective h)
    have hzero := hdiag i₀ i₁ hne
    rw [posDefWitness, unfoldEquiv_symm_apply_multiIdxAppend] at hzero
    simp [posDefWitnessMatrix, Matrix.one_apply_ne hcm, Matrix.vecMulVec_apply] at hzero
  · have h1 := congr_arg (unfoldEquiv ℝ dimTwoTwo dimTwoTwo) hU.1
    rw [unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_id, posDefWitness,
      LinearEquiv.apply_symm_apply] at h1
    let p₀ : Fin (∏ r, dimTwoTwo r) := ⟨0, by rw [prod_dimTwoTwo]; omega⟩
    have h00 := congr_fun (congr_fun h1 p₀) p₀
    have hle := Finset.single_le_sum
      (f := fun q ↦ posDefWitnessMatrixᵀ p₀ q * posDefWitnessMatrix q p₀)
      (fun q _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg _) (Finset.mem_univ p₀)
    have hval : posDefWitnessMatrixᵀ p₀ p₀ * posDefWitnessMatrix p₀ p₀ = 4 := by
      simp [posDefWitnessMatrix, Matrix.vecMulVec_apply]; norm_num
    rw [← Matrix.mul_apply, h00, Matrix.one_apply_eq] at hle; linarith

/-- Unfolding matrix of the Givens-type order-4 unitary witness `EinsteinTensor.givensWitness`. -/
noncomputable def givensWitnessMatrix :
    Matrix (Fin (∏ r, dimTwoTwo r)) (Fin (∏ r, dimTwoTwo r)) ℝ :=
  Matrix.of fun p q ↦ if p.val = 0 ∧ q.val = 0 then (3 : ℝ) / 5
    else if p.val = 0 ∧ q.val = 1 then -((4 : ℝ) / 5) else if p.val = 1 ∧ q.val = 0 then (4 : ℝ) / 5
    else if p.val = 1 ∧ q.val = 1 then (3 : ℝ) / 5 else if p = q then 1 else 0

/-- Definitional expansion of `EinsteinTensor.givensWitnessMatrix`. -/
theorem givensWitnessMatrix_def : givensWitnessMatrix = Matrix.of fun p q ↦
    if p.val = 0 ∧ q.val = 0 then (3 : ℝ) / 5 else if p.val = 0 ∧ q.val = 1 then -((4 : ℝ) / 5)
    else if p.val = 1 ∧ q.val = 0 then (4 : ℝ) / 5 else if p.val = 1 ∧ q.val = 1 then (3 : ℝ) / 5
    else if p = q then 1 else 0 := by rfl

/-- Concrete non-identity Givens-type unitary `2 × 2 × 2 × 2` tensor. -/
noncomputable def givensWitness : Tensor (Fin.append dimTwoTwo dimTwoTwo) ℝ :=
  (unfoldEquiv ℝ dimTwoTwo dimTwoTwo).symm givensWitnessMatrix

/-- Definitional expansion of `EinsteinTensor.givensWitness`. -/
theorem givensWitness_def :
    givensWitness = (unfoldEquiv ℝ dimTwoTwo dimTwoTwo).symm givensWitnessMatrix := by rfl

/-- `EinsteinTensor.givensWitness` is unitary. -/
theorem isUnitary_givensWitness : IsUnitary givensWitness := by
  rw [isUnitary_iff_mem_unitaryGroup, givensWitness_def, LinearEquiv.apply_symm_apply,
    Matrix.mem_unitaryGroup_iff]
  ext p q
  rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  let e : Fin (∏ r, dimTwoTwo r) ≃ Fin 4 := finCongr prod_dimTwoTwo
  rw [← e.symm.sum_comp, Fin.sum_univ_four]
  obtain ⟨a, rfl⟩ := e.symm.surjective p; obtain ⟨b, rfl⟩ := e.symm.surjective q
  fin_cases a <;> fin_cases b <;> simp [e, givensWitnessMatrix, Fin.ext_iff] <;> norm_num

/-- `EinsteinTensor.givensWitness` is distinct from `id dimTwoTwo ℝ`. -/
theorem givensWitness_ne_id : givensWitness ≠ id dimTwoTwo ℝ := by
  intro heq; have h := congr_arg (unfoldEquiv ℝ dimTwoTwo dimTwoTwo) heq
  rw [givensWitness_def, LinearEquiv.apply_symm_apply, unfoldEquiv_id] at h
  let p₀ : Fin (∏ r, dimTwoTwo r) := ⟨0, by rw [prod_dimTwoTwo]; omega⟩
  have h00 := congr_fun (congr_fun h p₀) p₀; simp [givensWitnessMatrix, p₀] at h00; norm_num at h00

/-- `EinsteinTensor.givensWitness` is not symmetric. -/
theorem not_isSymmetric_givensWitness : ¬ IsSymmetric givensWitness := fun hsymm ↦ by
  rw [isSymmetric_iff_unfoldEquiv, givensWitness_def, LinearEquiv.apply_symm_apply] at hsymm
  have h01 := hsymm.apply ⟨0, by rw [prod_dimTwoTwo]; omega⟩ ⟨1, by rw [prod_dimTwoTwo]; omega⟩
  simp [givensWitnessMatrix] at h01; norm_num at h01

/-- `EinsteinTensor.givensWitness` is not positive definite. -/
theorem not_isPosDef_givensWitness : ¬ IsPosDef givensWitness :=
  fun h ↦ not_isSymmetric_givensWitness h.1

/-- `EinsteinTensor.givensWitness` is not diagonal. -/
theorem not_isDiagonal_givensWitness : ¬ IsDiagonal givensWitness := fun hdiag ↦ by
  obtain ⟨d, hd⟩ := (isDiagonal_iff_unfoldEquiv_eq_diagonal givensWitness).mp hdiag
  rw [givensWitness_def, LinearEquiv.apply_symm_apply] at hd
  let p₀ : Fin (∏ r, dimTwoTwo r) := ⟨0, by rw [prod_dimTwoTwo]; omega⟩
  let p₁ : Fin (∏ r, dimTwoTwo r) := ⟨1, by rw [prod_dimTwoTwo]; omega⟩
  have h01 := congr_fun (congr_fun hd p₀) p₁
  rw [Matrix.diagonal_apply_ne _ (by simp [p₀, p₁, Fin.ext_iff])] at h01
  simp [givensWitnessMatrix, p₀, p₁] at h01

/-- The negated identity tensor `-id dimTwoTwo ℝ` is symmetric yet not positive definite. -/
theorem not_isPosDef_neg_id : IsSymmetric (-id dimTwoTwo ℝ) ∧ ¬ IsPosDef (-id dimTwoTwo ℝ) := by
  refine ⟨by rw [isSymmetric_iff, transpose_neg, transpose_id], fun hpd ↦ ?_⟩
  let x : Tensor dimTwoTwo ℝ := fun _ ↦ 1
  have hx : x ≠ 0 := fun h ↦ by
    have h0 := congr_fun h (fun r ↦ ⟨0, by fin_cases r <;> simp [dimTwoTwo]⟩); simp [x] at h0
  have hneg : mulVec (-id dimTwoTwo ℝ) x = -x := funext fun i ↦ by
    have h1 := congr_fun (mulVec_id x) i; simp [mulVec_apply]
  have hpos := hpd.2 x hx; rw [hneg, frobeniusInner_neg_right] at hpos
  linarith [frobeniusInner_self_nonneg x]

end Witnesses
end EinsteinTensor
