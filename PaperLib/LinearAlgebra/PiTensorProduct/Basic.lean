module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.LinearAlgebra.PiTensorProduct.Generators
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.Fin

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Indexed Tensor Products: Constant Pure Tensors, Dual Evaluation, Slot Insertion, and Rank

This module develops foundational algebraic infrastructure for indexed tensor products
`⨂[R] i : ι, M i` (`PiTensorProduct`) and homogeneous tensor powers `⨂[R]^k M` (`TensorPower`)
over commutative semirings and fields:

1. Constant pure tensors `PiTensorProduct.tprodConst` over arbitrary index types and diagonal
   homogeneous tensor powers `TensorPower.tprodPow` inside `⨂[R]^k M`, together with zero, scalar
   homogeneity, factor reindexing, universal lift evaluation, and diagonal functoriality.
2. Universal multilinear lifting uniqueness (`PiTensorProduct.existsUnique_linearMap_tprod_eq`) and
   functorial map uniqueness (`PiTensorProduct.linearMap_eq_map_of_tprod_eq`,
   `PiTensorProduct.existsUnique_linearMap_map_tprod_eq`).
3. Canonical multilinear dual evaluation `PiTensorProduct.algebraicDualEval` into `R`-multilinear
   forms on `∀ i, Module.Dual R (B i)`, built from `PiTensorProduct.elemAlgebraicDualForm` and
   `PiTensorProduct.elemAlgebraicDualMultilinear`, and bridged to `PiTensorProduct.dualDistrib` via
   `PiTensorProduct.algebraicDualEval_eq_dualDistrib_tprod`.
4. Complementary-set extension lemmas for `Function.subtypeNeLift`, the single-slot insertion
   linear equivalence `PiTensorProduct.singleSlotInsertEquiv`, the binary indexed tensor product
   equivalence `PiTensorProduct.finTwoEquiv`, and the factorization bridge connecting `TauCeti`'s
   `PiTensorProduct.finConsEquiv` at `n = 1` with `PiTensorProduct.finTwoEquiv.symm`.
5. Canonical finite function-space tensor equivalences (`PiTensorProduct.piFunEquiv`), nonvanishing
   of pure tensors of nonzero vectors over fields
   (`PiTensorProduct.tprod_ne_zero_pi_tensor_product`), and the finite free rank product formula
   (`PiTensorProduct.finrank_piTensorProduct`).

## Main declarations

- `PiTensorProduct.tprodConst`, `PiTensorProduct.tprodConst_def`,
  `PiTensorProduct.tprodConst_zero`, `PiTensorProduct.tprodConst_smul`,
  `PiTensorProduct.reindex_tprodConst`, `PiTensorProduct.lift_tprodConst`,
  `PiTensorProduct.map_tprodConst`: constant pure tensors `⨂ₜ[R] _ : ι, x` and their algebraic API.
- `TensorPower.tprodPow`, `TensorPower.tprodPow_def`, `TensorPower.tprodPow_eq_tprodConst`,
  `TensorPower.tprodPow_zero`, `TensorPower.tprodPow_smul`, `TensorPower.reindex_tprodPow`,
  `TensorPower.lift_tprodPow`, `TensorPower.map_tprodPow`: diagonal homogeneous tensor powers in
  `⨂[R]^k M`.
- `PiTensorProduct.existsUnique_linearMap_tprod_eq`,
  `PiTensorProduct.linearMap_eq_map_of_tprod_eq`,
  `PiTensorProduct.existsUnique_linearMap_map_tprod_eq`: uniqueness of universal linear lifts and
  factorwise tensor maps.
- `PiTensorProduct.elemAlgebraicDualForm`, `PiTensorProduct.elemAlgebraicDualMultilinear`,
  `PiTensorProduct.algebraicDualEval`, `PiTensorProduct.algebraicDualEval_tprod_eq`,
  `PiTensorProduct.algebraicDualEval_eq_dualDistrib_tprod`: canonical evaluation into multilinear
  forms on factorwise duals and compatibility with `PiTensorProduct.dualDistrib`.
- `Function.subtypeNeLift_compl_self`, `Function.subtypeNeLift_compl_of_ne`,
  `Function.subtypeNeLift_restriction_eq_update`, `Function.update_subtypeNeLift_self`,
  `Function.subtypeNeLift_coe`: evaluation and update identities for `Function.subtypeNeLift` on
  singleton complements `{j}ᶜ`.
- `PiTensorProduct.singleSlotInsertEquiv`, `PiTensorProduct.singleSlotInsertEquiv_def`,
  `PiTensorProduct.singleSlotInsertEquiv_tmul_tprod`,
  `PiTensorProduct.singleSlotInsertEquiv_tmul_tprod_restriction`,
  `PiTensorProduct.singleSlotInsertEquiv_symm_tprod`,
  `PiTensorProduct.singleSlotInsertEquiv_self_tmul_tprod`,
  `PiTensorProduct.singleSlotInsertEquiv_map_apply`: single-slot insertion linear equivalence.
- `PiTensorProduct.instSubsingletonComplZeroFinTwo`, `PiTensorProduct.finTwoEquiv`,
  `PiTensorProduct.finTwoEquiv_def`, `PiTensorProduct.finTwoEquiv_tprod`,
  `PiTensorProduct.finTwoEquiv_symm_tmul`, `PiTensorProduct.finTwoEquiv_map_apply`,
  `PiTensorProduct.finTwoEquiv_symm_eq_finConsEquiv`,
  `PiTensorProduct.finConsEquiv_one_eq_finTwoEquiv_symm`: binary `Fin 2`-indexed tensor product
  equivalence and bridge to `PiTensorProduct.finConsEquiv`.
- `PiTensorProduct.piFunEquiv`, `PiTensorProduct.piFunEquiv_def`,
  `PiTensorProduct.piFunEquiv_tprod_apply`, `PiTensorProduct.piFunEquiv_symm_single`,
  `PiTensorProduct.piFunEquiv_symm_apply`: canonical finite function-space tensor equivalence.
- `PiTensorProduct.tprod_ne_zero_pi_tensor_product`, `PiTensorProduct.tprodConst_ne_zero`,
  `TensorPower.tprodPow_ne_zero`, `PiTensorProduct.finrank_piTensorProduct`,
  `PiTensorProduct.finrank_piTensorProduct_of_finrank_eq_two`,
  `PiTensorProduct.finrank_piTensorProduct_dual_of_finrank_eq_two`,
  `PiTensorProduct.exists_nontrivial_tprodPow_ne_zero_and_finrank_eq_four`: pure-tensor
  nonvanishing, finite free rank product formulas, and nontriviality witness.

## References

* Yuan Miao, Vladimir Gritsev, Denis V. Kurlov, *The Floquet Baxterisation*, arXiv:2206.15142
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

/-! ### Constant pure tensors and homogeneous tensor powers -/

namespace PiTensorProduct

/-- For a commutative semiring `R`, an index type `ι`, an `R`-module `M`, and `x : M`, the constant
pure tensor `⨂ₜ[R] _ : ι, x` in `⨂[R] _ : ι, M`. -/
def tprodConst (R : Type*) [CommSemiring R] (ι : Type*) {M : Type*}
    [AddCommMonoid M] [Module R M] (x : M) : ⨂[R] _ : ι, M :=
  ⨂ₜ[R] _ : ι, x

/-- Unfolding identity for `PiTensorProduct.tprodConst`. -/
theorem tprodConst_def (R : Type*) [CommSemiring R] (ι : Type*) {M : Type*}
    [AddCommMonoid M] [Module R M] (x : M) :
    tprodConst R ι x = ⨂ₜ[R] _ : ι, x :=
  rfl

/-- Over any nonempty index type `ι`, the constant pure tensor of `0 : M` vanishes. -/
@[simp, grind =]
theorem tprodConst_zero {R ι M : Type*} [CommSemiring R] [Nonempty ι]
    [AddCommMonoid M] [Module R M] :
    tprodConst R ι (0 : M) = 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (tprod R).map_coord_zero i rfl

/-- Over a finite index type `ι`, scaling `x : M` by `c : R` scales `tprodConst R ι x` by
`c ^ Fintype.card ι`. -/
@[simp, grind =]
theorem tprodConst_smul {R ι M : Type*} [CommSemiring R] [Fintype ι]
    [AddCommMonoid M] [Module R M] (c : R) (x : M) :
    tprodConst R ι (c • x) = c ^ Fintype.card ι • tprodConst R ι x := by
  simp [tprodConst, MultilinearMap.map_smul_univ]

/-- Reindexing a constant pure tensor along an equivalence `e : ι ≃ ι₂` yields the constant pure
tensor indexed by `ι₂`. -/
@[simp, grind =]
theorem reindex_tprodConst {R ι ι₂ M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] (e : ι ≃ ι₂) (x : M) :
    reindex R (fun _ : ι ↦ M) e (tprodConst R ι x) = tprodConst R ι₂ x := by
  simp [tprodConst]

/-- Evaluating `PiTensorProduct.lift α` on a constant pure tensor `tprodConst R ι x` applies `α`
to the constant family `fun _ ↦ x`. -/
@[simp, grind =]
theorem lift_tprodConst {R ι M A : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid A] [Module R A]
    (α : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) A) (x : M) :
    lift α (tprodConst R ι x) = α (fun _ ↦ x) :=
  lift.tprod _

/-- Applying the diagonal tensor map of an `R`-linear map `T : M →ₗ[R] N` to `tprodConst R ι x`
yields `tprodConst R ι (T x)`. -/
@[simp]
theorem map_tprodConst {R ι M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (T : M →ₗ[R] N) (x : M) :
    map (fun _ : ι ↦ T) (tprodConst R ι x) = tprodConst R ι (T x) :=
  map_tprod (fun _ ↦ T) (fun _ ↦ x)

end PiTensorProduct

namespace TensorPower

/-- For a commutative semiring `R`, `k : ℕ`, an `R`-module `M`, and `x : M`, the diagonal `k`-fold
elementary tensor power `x^{\otimes k}` in `⨂[R]^k M`. -/
def tprodPow (R : Type*) [CommSemiring R] (k : ℕ) {M : Type*}
    [AddCommMonoid M] [Module R M] (x : M) : ⨂[R]^k M :=
  ⨂ₜ[R] _ : Fin k, x

/-- Unfolding identity for `TensorPower.tprodPow`. -/
theorem tprodPow_def (R : Type*) [CommSemiring R] (k : ℕ) {M : Type*}
    [AddCommMonoid M] [Module R M] (x : M) :
    tprodPow R k x = ⨂ₜ[R] _ : Fin k, x :=
  rfl

/-- `TensorPower.tprodPow R k x` coincides with `PiTensorProduct.tprodConst R (Fin k) x`. -/
theorem tprodPow_eq_tprodConst {R : Type*} [CommSemiring R] (k : ℕ) {M : Type*}
    [AddCommMonoid M] [Module R M] (x : M) :
    tprodPow R k x = PiTensorProduct.tprodConst R (Fin k) x :=
  rfl

/-- For any nonzero `k : ℕ` and `R`-module `M`, the `k`-fold tensor power of `0 : M` is `0`. -/
@[simp, grind =]
theorem tprodPow_zero {R : Type*} [CommSemiring R] (k : ℕ) [NeZero k]
    {M : Type*} [AddCommMonoid M] [Module R M] :
    tprodPow R k (0 : M) = 0 :=
  PiTensorProduct.tprodConst_zero

/-- Scaling `x : M` by `c : R` scales the `k`-fold tensor power `tprodPow R k x` by `c ^ k`. -/
@[simp, grind =]
theorem tprodPow_smul {R : Type*} [CommSemiring R] (k : ℕ) {M : Type*}
    [AddCommMonoid M] [Module R M] (c : R) (x : M) :
    tprodPow R k (c • x) = c ^ k • tprodPow R k x := by
  simp [tprodPow_eq_tprodConst]

/-- Reindexing a `k`-fold tensor power along `e : Fin k ≃ Fin l` yields the `l`-fold tensor power;
in particular, any permutation `e : Fin k ≃ Fin k` fixes `tprodPow R k x`. -/
@[simp, grind =]
theorem reindex_tprodPow {R : Type*} [CommSemiring R] {k l : ℕ} {M : Type*}
    [AddCommMonoid M] [Module R M] (e : Fin k ≃ Fin l) (x : M) :
    PiTensorProduct.reindex R (fun _ : Fin k ↦ M) e (tprodPow R k x) = tprodPow R l x :=
  PiTensorProduct.reindex_tprodConst e x

/-- Evaluating `PiTensorProduct.lift α` on `tprodPow R k x` applies `α` to the constant tuple
`fun _ ↦ x`. -/
@[simp, grind =]
theorem lift_tprodPow {R : Type*} [CommSemiring R] (k : ℕ) {M A : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid A] [Module R A]
    (α : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) A) (x : M) :
    PiTensorProduct.lift α (tprodPow R k x) = α (fun _ ↦ x) :=
  PiTensorProduct.lift.tprod _

/-- Applying the diagonal `k`-fold tensor map of `T : M →ₗ[R] N` to `tprodPow R k x` yields
`tprodPow R k (T x)`. -/
@[simp]
theorem map_tprodPow {R : Type*} [CommSemiring R] (k : ℕ) {M N : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (T : M →ₗ[R] N) (x : M) :
    PiTensorProduct.map (fun _ : Fin k ↦ T) (tprodPow R k x) = tprodPow R k (T x) :=
  PiTensorProduct.map_tprod (fun _ ↦ T) (fun _ ↦ x)

end TensorPower

/-! ### Universal lifting uniqueness and functorial map uniqueness -/

namespace PiTensorProduct

section UniversalAndFunctorial

variable {R ι : Type*} [CommSemiring R]
variable {B : ι → Type*} [∀ i, AddCommMonoid (B i)] [∀ i, Module R (B i)]

/-- For every `R`-multilinear map `α : (∀ i, B i) →ₘₗ[R] A`, there exists a unique `R`-linear map
`f : (⨂[R] i, B i) →ₗ[R] A` satisfying `f (⨂ₜ[R] i, x i) = α x` for all `x`. -/
theorem existsUnique_linearMap_tprod_eq {A : Type*} [AddCommMonoid A] [Module R A]
    (α : MultilinearMap (RingHom.id R) B A) :
    ∃! f : (⨂[R] i, B i) →ₗ[R] A, ∀ x : ∀ i, B i, f (tprod R x) = α x :=
  ⟨lift α, fun x ↦ lift.tprod x, fun _ hf ↦ lift.unique hf⟩

/-- Any `R`-linear map `F : (⨂[R] i, A i) →ₗ[R] (⨂[R] i, B i)` sending each pure tensor
`⨂ₜ[R] i, x i` to `⨂ₜ[R] i, T i (x i)` equals `PiTensorProduct.map T`. -/
theorem linearMap_eq_map_of_tprod_eq
    {A : ι → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
    (T : ∀ i, A i →ₗ[R] B i)
    (F : (⨂[R] i, A i) →ₗ[R] (⨂[R] i, B i))
    (hF : ∀ x : ∀ i, A i, F (tprod R x) = tprod R (fun i ↦ T i (x i))) :
    F = map T := by
  ext x
  simp [hF x]

/-- For every family of `R`-linear maps `T : ∀ i, A i →ₗ[R] B i`, there exists a unique `R`-linear
map `F : (⨂[R] i, A i) →ₗ[R] (⨂[R] i, B i)` sending each pure tensor `⨂ₜ[R] i, x i` to
`⨂ₜ[R] i, T i (x i)`. -/
theorem existsUnique_linearMap_map_tprod_eq
    {A : ι → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]
    (T : ∀ i, A i →ₗ[R] B i) :
    ∃! F : (⨂[R] i, A i) →ₗ[R] (⨂[R] i, B i),
      ∀ x : ∀ i, A i, F (tprod R x) = tprod R (fun i ↦ T i (x i)) :=
  ⟨map T, fun x ↦ map_tprod T x, linearMap_eq_map_of_tprod_eq T⟩

end UniversalAndFunctorial

/-! ### Multilinear dual evaluation -/

section DualEvaluation

variable {R ι : Type*} [CommSemiring R]
variable {B : ι → Type*} [∀ i, AddCommMonoid (B i)] [∀ i, Module R (B i)] [Fintype ι]

/-- For a family of `R`-modules `B` indexed by a `Fintype` `ι` and a tuple `x : ∀ i, B i`, the
elementary algebraic dual evaluation form `E_x` sending `xStar : ∀ i, Module.Dual R (B i)` to
`∏ i, xStar i (x i)`. -/
def elemAlgebraicDualForm (x : ∀ i, B i) :
    MultilinearMap (RingHom.id R) (fun i ↦ B i →ₗ[R] R) R :=
  (MultilinearMap.mkPiAlgebra R ι R).compLinearMap (fun i ↦ LinearMap.applyₗ (x i))

/-- Unfolding identity for `PiTensorProduct.elemAlgebraicDualForm`. -/
theorem elemAlgebraicDualForm_def (x : ∀ i, B i) :
    elemAlgebraicDualForm (R := R) x =
      (MultilinearMap.mkPiAlgebra R ι R).compLinearMap (fun i ↦ LinearMap.applyₗ (x i)) :=
  rfl

/-- Evaluating `PiTensorProduct.elemAlgebraicDualForm x` at `xStar` yields `∏ i, xStar i (x i)`. -/
@[simp, grind =]
theorem elemAlgebraicDualForm_apply (x : ∀ i, B i) (xStar : ∀ i, Module.Dual R (B i)) :
    elemAlgebraicDualForm x xStar = ∏ i, xStar i (x i) :=
  rfl

/-- Bundled `R`-multilinear map sending each tuple `x : ∀ i, B i` to its evaluation multilinear
form `PiTensorProduct.elemAlgebraicDualForm x` on the factorwise algebraic duals. -/
def elemAlgebraicDualMultilinear :
    MultilinearMap (RingHom.id R) B (MultilinearMap (RingHom.id R) (fun i ↦ B i →ₗ[R] R) R) where
  toFun := elemAlgebraicDualForm
  map_update_add' m i v w := by
    ext xStar
    exact ((MultilinearMap.mkPiAlgebra R ι R).compLinearMap xStar).map_update_add m i v w
  map_update_smul' m i c v := by
    ext xStar
    exact ((MultilinearMap.mkPiAlgebra R ι R).compLinearMap xStar).map_update_smul m i c v

/-- Unfolding identity for the underlying function of
`PiTensorProduct.elemAlgebraicDualMultilinear`. -/
theorem elemAlgebraicDualMultilinear_def :
    ⇑(elemAlgebraicDualMultilinear (R := R) (B := B)) = elemAlgebraicDualForm (R := R) :=
  rfl

/-- Applying `PiTensorProduct.elemAlgebraicDualMultilinear` to `x` yields
`PiTensorProduct.elemAlgebraicDualForm x`. -/
@[simp, grind =]
theorem elemAlgebraicDualMultilinear_apply (x : ∀ i, B i) :
    elemAlgebraicDualMultilinear (R := R) (B := B) x = elemAlgebraicDualForm (R := R) x :=
  rfl

/-- Canonical `R`-linear evaluation map from `⨂[R] i, B i` into `R`-multilinear forms on
`∀ i, Module.Dual R (B i)`, sending `⨂ₜ[R] i, x i` to `xStar ↦ ∏ i, xStar i (x i)`. -/
def algebraicDualEval :
    (⨂[R] i, B i) →ₗ[R] MultilinearMap (RingHom.id R) (fun i ↦ B i →ₗ[R] R) R :=
  lift elemAlgebraicDualMultilinear

/-- Unfolding identity for `PiTensorProduct.algebraicDualEval`. -/
theorem algebraicDualEval_def :
    algebraicDualEval (R := R) (B := B) = lift elemAlgebraicDualMultilinear :=
  rfl

/-- Evaluating `PiTensorProduct.algebraicDualEval` on a pure tensor `⨂ₜ[R] i, x i` yields
`PiTensorProduct.elemAlgebraicDualForm x`. -/
theorem algebraicDualEval_tprod_eq (x : ∀ i, B i) :
    algebraicDualEval (tprod R x) = elemAlgebraicDualForm (R := R) x :=
  lift.tprod x

/-- Evaluating `PiTensorProduct.algebraicDualEval` on `⨂ₜ[R] i, x i` at `xStar` equals
`∏ i, xStar i (x i)`. -/
@[simp, grind =]
theorem algebraicDualEval_tprod (x : ∀ i, B i) (xStar : ∀ i, Module.Dual R (B i)) :
    algebraicDualEval (tprod R x) xStar = ∏ i, xStar i (x i) :=
  DFunLike.congr_fun (algebraicDualEval_tprod_eq x) xStar

/-- Compatibility between `PiTensorProduct.algebraicDualEval` and `PiTensorProduct.dualDistrib`:
evaluating `algebraicDualEval x` at a tuple of dual functionals `xStar` agrees with pairing `x`
against the pure dual tensor `⨂ₜ[R] i, xStar i` via `PiTensorProduct.dualDistrib`. -/
theorem algebraicDualEval_eq_dualDistrib_tprod (x : ⨂[R] i, B i)
    (xStar : ∀ i, Module.Dual R (B i)) :
    algebraicDualEval x xStar = dualDistrib (⨂ₜ[R] i, xStar i) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    simp [smul_eq_mul]
  | add y z hy hz =>
    simp [hy, hz]

end DualEvaluation

/-- Evaluating `PiTensorProduct.algebraicDualEval` on `tprodConst R ι x` at `xStar` equals
`∏ i, xStar i x`. -/
@[simp, grind =]
theorem algebraicDualEval_tprodConst {R ι M : Type*} [CommSemiring R] [Fintype ι]
    [AddCommMonoid M] [Module R M] (x : M) (xStar : ι → Module.Dual R M) :
    algebraicDualEval (tprodConst R ι x) xStar = ∏ i : ι, xStar i x :=
  algebraicDualEval_tprod (fun _ ↦ x) xStar

/-- Evaluating `PiTensorProduct.algebraicDualEval` on `TensorPower.tprodPow R k x` at `xStar`
equals `∏ i : Fin k, xStar i x`. -/
@[simp, grind =]
theorem algebraicDualEval_tprodPow {R : Type*} [CommSemiring R] (k : ℕ)
    {M : Type*} [AddCommMonoid M] [Module R M] (x : M) (xStar : Fin k → Module.Dual R M) :
    algebraicDualEval (TensorPower.tprodPow R k x) xStar = ∏ i : Fin k, xStar i x :=
  algebraicDualEval_tprod (fun _ ↦ x) xStar

end PiTensorProduct

/-! ### Single-slot extension, single-slot insertion, and binary indexed tensor products -/

namespace Function

variable {ι : Type*} [DecidableEq ι] {M : ι → Type*}

/-- Evaluating `Function.subtypeNeLift` of `m : ∀ i : ({j}ᶜ : Set ι), M i` and `x : M j` at the
inserted slot `j` returns `x`. -/
theorem subtypeNeLift_compl_self (j : ι) (m : ∀ i : ({j}ᶜ : Set ι), M i) (x : M j) :
    subtypeNeLift j m x j = x :=
  subtypeNeLift_self j (fun k : { i // i ≠ j } ↦ m ⟨k.val, k.property⟩) x

/-- Evaluating `Function.subtypeNeLift` of `m : ∀ i : ({j}ᶜ : Set ι), M i` and `x : M j` at any
slot `i ≠ j` returns `m ⟨i, h⟩`. -/
theorem subtypeNeLift_compl_of_ne (j : ι) (m : ∀ i : ({j}ᶜ : Set ι), M i) (x : M j)
    (i : ι) (h : i ≠ j) :
    subtypeNeLift j m x i = m ⟨i, h⟩ :=
  subtypeNeLift_of_neq j (fun k : { i // i ≠ j } ↦ m ⟨k.val, k.property⟩) x i h

/-- Extending the restriction of `f : ∀ i, M i` to `{j}ᶜ` with value `x : M j` at `j` via
`Function.subtypeNeLift` coincides with `Function.update f j x`. -/
@[simp]
theorem subtypeNeLift_restriction_eq_update (j : ι) (f : ∀ i, M i) (x : M j) :
    subtypeNeLift j (fun i : ({j}ᶜ : Set ι) ↦ f i) x = update f j x := by
  ext i
  by_cases h : i = j
  · subst h
    rw [subtypeNeLift_compl_self, update_self]
  · rw [subtypeNeLift_compl_of_ne j _ x i h, update_of_ne h]

/-- Updating `Function.subtypeNeLift j m x` at `j` with `y` replaces `x` by `y`. -/
@[simp, grind =]
theorem update_subtypeNeLift_self (j : ι) (m : ∀ i : ({j}ᶜ : Set ι), M i) (x y : M j) :
    update (subtypeNeLift j m x) j y = subtypeNeLift j m y := by
  ext i
  by_cases h : i = j
  · subst h
    rw [update_self, subtypeNeLift_compl_self]
  · rw [update_of_ne h, subtypeNeLift_compl_of_ne j m x i h,
      subtypeNeLift_compl_of_ne j m y i h]

/-- Restricting `Function.subtypeNeLift j m x` to `i : ({j}ᶜ : Set ι)` recovers `m i`. -/
@[simp, grind =]
theorem subtypeNeLift_coe (j : ι) (m : ∀ i : ({j}ᶜ : Set ι), M i) (x : M j)
    (i : ({j}ᶜ : Set ι)) :
    subtypeNeLift j m x i = m i :=
  subtypeNeLift_compl_of_ne j m x i.val i.property

end Function

namespace PiTensorProduct

section SingleSlotInsertion

variable (R : Type*) [CommSemiring R]
variable {ι : Type*} [DecidableEq ι] (M : ι → Type*)
variable [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Single-slot insertion linear equivalence
`M j ⊗[R] (⨂[R] i : ({j}ᶜ : Set ι), M i) ≃ₗ[R] ⨂[R] i, M i`, inserting a tensor factor into the
`j`-th slot via `TensorProduct.comm` and `(equivPiTensorComplSingletonTensor R M j).symm`. -/
noncomputable def singleSlotInsertEquiv (j : ι) :
    M j ⊗[R] (⨂[R] i : ({j}ᶜ : Set ι), M i) ≃ₗ[R] ⨂[R] i, M i :=
  TensorProduct.comm R (M j) (⨂[R] i : ({j}ᶜ : Set ι), M i) ≪≫ₗ
    (equivPiTensorComplSingletonTensor R M j).symm

/-- Unfolding identity for `PiTensorProduct.singleSlotInsertEquiv`. -/
theorem singleSlotInsertEquiv_def (j : ι) :
    singleSlotInsertEquiv R M j =
      (TensorProduct.comm R (M j) (⨂[R] i : ({j}ᶜ : Set ι), M i) ≪≫ₗ
        (equivPiTensorComplSingletonTensor R M j).symm) :=
  rfl

variable {R M}

/-- Action of `PiTensorProduct.singleSlotInsertEquiv` on `x ⊗ₜ (⨂ₜ i : {j}ᶜ, m i)`. -/
@[simp, grind =]
theorem singleSlotInsertEquiv_tmul_tprod (j : ι) (x : M j)
    (m : ∀ i : ({j}ᶜ : Set ι), M i) :
    singleSlotInsertEquiv R M j (x ⊗ₜ[R] (⨂ₜ[R] i : ({j}ᶜ : Set ι), m i)) =
      ⨂ₜ[R] i, Function.subtypeNeLift j m x i :=
  equivPiTensorComplSingletonTensor_symm_tmul R M j m x

/-- Action of `PiTensorProduct.singleSlotInsertEquiv` when the complementary pure tensor is the
restriction of a full tuple `f : ∀ i, M i`. -/
theorem singleSlotInsertEquiv_tmul_tprod_restriction (j : ι) (x : M j) (f : ∀ i, M i) :
    singleSlotInsertEquiv R M j (x ⊗ₜ[R] (⨂ₜ[R] i : ({j}ᶜ : Set ι), f i)) =
      ⨂ₜ[R] i, Function.update f j x i := by
  rw [singleSlotInsertEquiv_tmul_tprod, Function.subtypeNeLift_restriction_eq_update]

/-- Action of `(PiTensorProduct.singleSlotInsertEquiv R M j).symm` on a pure tensor
`⨂ₜ[R] i, f i`. -/
@[simp, grind =]
theorem singleSlotInsertEquiv_symm_tprod (j : ι) (f : ∀ i, M i) :
    (singleSlotInsertEquiv R M j).symm (⨂ₜ[R] i, f i) =
      f j ⊗ₜ[R] (⨂ₜ[R] i : ({j}ᶜ : Set ι), f i) := by
  apply (TensorProduct.comm R (M j) (⨂[R] i : ({j}ᶜ : Set ι), M i)).injective
  exact equivPiTensorComplSingletonTensor_tprod R M j f

/-- Inserting `f j` at slot `j` into the complementary pure tensor `⨂ₜ[R] i : {j}ᶜ, f i` recovers
`⨂ₜ[R] i, f i`. -/
theorem singleSlotInsertEquiv_self_tmul_tprod (j : ι) (f : ∀ i, M i) :
    singleSlotInsertEquiv R M j (f j ⊗ₜ[R] (⨂ₜ[R] i : ({j}ᶜ : Set ι), f i)) =
      ⨂ₜ[R] i, f i := by
  rw [singleSlotInsertEquiv_tmul_tprod_restriction, Function.update_eq_self]

/-- Naturality of `PiTensorProduct.singleSlotInsertEquiv` under factorwise `R`-linear maps. -/
theorem singleSlotInsertEquiv_map_apply {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (g : ∀ i, M i →ₗ[R] N i) (j : ι)
    (z : M j ⊗[R] (⨂[R] i : ({j}ᶜ : Set ι), M i)) :
    map g (singleSlotInsertEquiv R M j z) =
      singleSlotInsertEquiv R N j
        (TensorProduct.map (g j) (map fun i : ({j}ᶜ : Set ι) ↦ g i) z) := by
  have H : map g ∘ₗ (singleSlotInsertEquiv R M j).toLinearMap =
      (singleSlotInsertEquiv R N j).toLinearMap ∘ₗ
        TensorProduct.map (g j) (map fun i : ({j}ᶜ : Set ι) ↦ g i) := by
    refine TensorProduct.ext (LinearMap.ext fun x ↦ PiTensorProduct.ext <|
      MultilinearMap.ext fun m ↦ ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply,
      TensorProduct.mk_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      singleSlotInsertEquiv_tmul_tprod, map_tprod, TensorProduct.map_tmul]
    congr 1
    ext i
    by_cases h : i = j
    · subst h
      rw [Function.subtypeNeLift_compl_self, Function.subtypeNeLift_compl_self]
    · rw [Function.subtypeNeLift_compl_of_ne j m x i h,
        Function.subtypeNeLift_compl_of_ne j _ (g j x) i h]
  exact LinearMap.congr_fun H z

end SingleSlotInsertion

section FinTwo

/-- The complement of `{0}` in `Fin 2` has at most one element. -/
scoped instance instSubsingletonComplZeroFinTwo :
    Subsingleton ({(0 : Fin 2)}ᶜ : Set (Fin 2)) :=
  ⟨by decide⟩

variable (R : Type*) [CommSemiring R]
variable (M : Fin 2 → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Canonical `R`-linear equivalence between a `Fin 2`-indexed tensor product and the binary tensor
product `M 0 ⊗[R] M 1`. -/
noncomputable def finTwoEquiv :
    (⨂[R] i : Fin 2, M i) ≃ₗ[R] M 0 ⊗[R] M 1 :=
  (singleSlotInsertEquiv R M 0).symm ≪≫ₗ
    LinearEquiv.lTensor (M 0)
      (subsingletonEquiv (⟨1, by decide⟩ : ({(0 : Fin 2)}ᶜ : Set (Fin 2))))

/-- Unfolding identity for `PiTensorProduct.finTwoEquiv`. -/
theorem finTwoEquiv_def :
    finTwoEquiv R M =
      ((singleSlotInsertEquiv R M 0).symm ≪≫ₗ
        LinearEquiv.lTensor (M 0)
          (subsingletonEquiv (⟨1, by decide⟩ : ({(0 : Fin 2)}ᶜ : Set (Fin 2))))) :=
  rfl

variable {R M}

/-- Action of `PiTensorProduct.finTwoEquiv` on a pure tensor `⨂ₜ[R] i, m i`. -/
@[simp, grind =]
theorem finTwoEquiv_tprod (m : ∀ i : Fin 2, M i) :
    finTwoEquiv R M (⨂ₜ[R] i, m i) = m 0 ⊗ₜ[R] m 1 := by
  simp [finTwoEquiv]

/-- Action of `(PiTensorProduct.finTwoEquiv R M).symm` on an elementary tensor `x₀ ⊗ₜ[R] x₁`. -/
@[simp, grind =]
theorem finTwoEquiv_symm_tmul (x₀ : M 0) (x₁ : M 1) :
    (finTwoEquiv R M).symm (x₀ ⊗ₜ[R] x₁) =
      ⨂ₜ[R] i, Fin.cases x₀ (Fin.cases x₁ finZeroElim) i := by
  apply (finTwoEquiv R M).injective
  simp
  rfl

/-- Naturality of `PiTensorProduct.finTwoEquiv` under factorwise `R`-linear maps. -/
theorem finTwoEquiv_map_apply {N : Fin 2 → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (g : ∀ i, M i →ₗ[R] N i) (z : ⨂[R] i : Fin 2, M i) :
    finTwoEquiv R N (map g z) = TensorProduct.map (g 0) (g 1) (finTwoEquiv R M z) := by
  have H : (finTwoEquiv R N).toLinearMap ∘ₗ map g =
      TensorProduct.map (g 0) (g 1) ∘ₗ (finTwoEquiv R M).toLinearMap := by
    ext m
    simp
  exact LinearMap.congr_fun H z

/-- Bridge expressing `TauCeti`'s `PiTensorProduct.finConsEquiv` at `n = 1` as
`subsingletonEquiv` on the `Fin 1`-indexed tail followed by `(finTwoEquiv R M).symm`. -/
theorem finConsEquiv_one_eq_finTwoEquiv_symm :
    finConsEquiv R M =
      (LinearEquiv.lTensor (M 0)
        (subsingletonEquiv (s := fun i : Fin 1 ↦ M i.succ) 0)).trans
        (finTwoEquiv R M).symm := by
  apply LinearEquiv.toLinearMap_injective
  refine TensorProduct.ext (LinearMap.ext fun x₀ ↦ PiTensorProduct.ext <|
    MultilinearMap.ext fun m ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply,
    TensorProduct.mk_apply, LinearEquiv.coe_toLinearMap, finConsEquiv_tmul,
    LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul, subsingletonEquiv_apply_tprod,
    finTwoEquiv_symm_tmul]
  congr 1
  ext i
  exact Fin.cases rfl (fun j ↦ Fin.cases rfl finZeroElim j) i

/-- Bridge from `(PiTensorProduct.finTwoEquiv R M).symm` to `TauCeti`'s
`PiTensorProduct.finConsEquiv` at `n = 1`: `(finTwoEquiv R M).symm` factors as
`subsingletonEquiv.symm` on the `Fin 1`-indexed tail followed by `finConsEquiv R M`. -/
theorem finTwoEquiv_symm_eq_finConsEquiv :
    (finTwoEquiv R M).symm =
      (LinearEquiv.lTensor (M 0)
        (subsingletonEquiv (s := fun i : Fin 1 ↦ M i.succ) 0).symm).trans
        (finConsEquiv R M) := by
  ext z
  rw [finConsEquiv_one_eq_finTwoEquiv_symm, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, ← LinearEquiv.symm_lTensor, LinearEquiv.apply_symm_apply]

end FinTwo

/-! ### Finite function-space tensor equivalences -/

section PiFunEquiv

variable {R ι : Type*} [CommSemiring R]

/-- Canonical `R`-linear equivalence between `⨂[R] i, (X i → R)` and `(∀ i, X i) → R` on finite
domains, sending `⨂ₜ[R] i, f i` to `x ↦ ∏ i, f i (x i)`. -/
noncomputable def piFunEquiv [Finite ι] (X : ι → Type*) [∀ i, Finite (X i)] :
    (⨂[R] i, (X i → R)) ≃ₗ[R] ((∀ i, X i) → R) :=
  (Basis.piTensorProduct fun i ↦ Pi.basisFun R (X i)).equivFun

/-- Unfolding identity for `PiTensorProduct.piFunEquiv`. -/
theorem piFunEquiv_def [Finite ι] (X : ι → Type*) [∀ i, Finite (X i)] :
    piFunEquiv (R := R) X = (Basis.piTensorProduct fun i ↦ Pi.basisFun R (X i)).equivFun :=
  rfl

/-- Evaluation of `PiTensorProduct.piFunEquiv` on a pure tensor `⨂ₜ[R] i, f i` at `x` equals
`∏ i, f i (x i)`. -/
@[simp, grind =]
theorem piFunEquiv_tprod_apply [Fintype ι] (X : ι → Type*) [∀ i, Finite (X i)]
    (f : ∀ i, X i → R) (x : ∀ i, X i) :
    piFunEquiv (R := R) X (tprod R f) x = ∏ i, f i (x i) := by
  simp [piFunEquiv]

/-- Inverse image of a Kronecker delta `Pi.single` under `PiTensorProduct.piFunEquiv` is the pure
tensor of coordinate Kronecker deltas. -/
@[simp, grind =]
theorem piFunEquiv_symm_single [Finite ι] (X : ι → Type*) [∀ i, Finite (X i)]
    [∀ i, DecidableEq (X i)] [DecidableEq (∀ i, X i)] (x : ∀ i, X i) :
    (piFunEquiv (R := R) X).symm (Pi.single x 1) = tprod R (fun i ↦ Pi.single (x i) 1) := by
  cases nonempty_fintype ι
  have : ∀ i, Fintype (X i) := fun i ↦ Fintype.ofFinite (X i)
  apply (piFunEquiv (R := R) X).injective
  ext y
  rw [LinearEquiv.apply_symm_apply, piFunEquiv_tprod_apply]
  by_cases hxy : y = x
  · subst hxy
    simp
  · simp only [Pi.single_eq_of_ne hxy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi 1)).symm

/-- Explicit coordinate expansion of `(piFunEquiv X).symm g` as a sum over `x : ∀ i, X i` of
`g x` times the pure tensor of coordinate Kronecker deltas. -/
theorem piFunEquiv_symm_apply [Fintype ι] [DecidableEq ι] (X : ι → Type*) [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (g : (∀ i, X i) → R) :
    (piFunEquiv (R := R) X).symm g =
      ∑ x : ∀ i, X i, g x • tprod R (fun i ↦ Pi.single (x i) 1) := by
  conv_lhs => rw [← (Pi.basisFun R (∀ i, X i)).sum_repr g]
  simp only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, piFunEquiv_symm_single]

end PiFunEquiv

/-! ### Pure-tensor nonvanishing and finite free rank product formula -/

section NonvanishingAndRank

/-- Over a field `K` and a finite index type `ι`, if `m i ≠ 0` for every `i : ι`, then the pure
tensor `⨂ₜ[K] i, m i` is nonzero. -/
theorem tprod_ne_zero_pi_tensor_product {K : Type*} [Field K] {ι : Type*} [Finite ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    {m : ∀ i, V i} (hm : ∀ i, m i ≠ 0) :
    (⨂ₜ[K] i, m i) ≠ 0 := by
  cases nonempty_fintype ι
  choose f hf using fun i ↦ Module.Projective.exists_dual_eq_one K (hm i)
  intro hzero
  have heval : dualDistrib (⨂ₜ[K] i, f i) (⨂ₜ[K] i, m i) = 0 := by
    rw [hzero, map_zero]
  rw [dualDistrib_apply] at heval
  simp [hf] at heval

/-- Over a field `K` and a finite index type `ι`, the constant pure tensor `tprodConst K ι x` of any
nonzero vector `x ≠ 0` is nonzero. -/
theorem tprodConst_ne_zero {K ι V : Type*} [Field K] [Finite ι]
    [AddCommGroup V] [Module K V] {x : V} (hx : x ≠ 0) :
    tprodConst K ι x ≠ 0 :=
  tprod_ne_zero_pi_tensor_product fun _ ↦ hx

/-- Over a field `K`, the `k`-fold tensor power `TensorPower.tprodPow K k x` of any nonzero vector
`x ≠ 0` is nonzero for every `k : ℕ`. -/
theorem _root_.TensorPower.tprodPow_ne_zero {K V : Type*} [Field K] (k : ℕ)
    [AddCommGroup V] [Module K V] {x : V} (hx : x ≠ 0) :
    TensorPower.tprodPow K k x ≠ 0 :=
  tprod_ne_zero_pi_tensor_product fun _ ↦ hx

/-- Over a commutative semiring `R` satisfying `StrongRankCondition`, the `Module.finrank` of a
finite indexed tensor product of finite free `R`-modules equals the product of the factor ranks. -/
theorem finrank_piTensorProduct {R : Type*} [CommSemiring R] [StrongRankCondition R]
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    [∀ i, Module.Free R (V i)] [∀ i, Module.Finite R (V i)] :
    Module.finrank R (⨂[R] i, V i) = ∏ i, Module.finrank R (V i) := by
  classical
  let b := Basis.piTensorProduct (fun i ↦ Module.finBasis R (V i))
  rw [Module.finrank_eq_card_basis b, Fintype.card_pi]
  simp

/-- Over a field `K` and a finite index type `ι`, if every factor `V i` has `Module.finrank` equal
to `2`, then `Module.finrank K (⨂[K] i, V i) = 2 ^ Fintype.card ι`. -/
theorem finrank_piTensorProduct_of_finrank_eq_two {K : Type*} [Field K]
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (hV : ∀ i, Module.finrank K (V i) = 2) :
    Module.finrank K (⨂[K] i, V i) = 2 ^ Fintype.card ι := by
  have : ∀ i, FiniteDimensional K (V i) :=
    fun i ↦ FiniteDimensional.of_finrank_pos (by rw [hV i]; omega)
  rw [finrank_piTensorProduct]
  simp [hV]

/-- Over a field `K` and a finite index type `ι`, if every factor `V i` has `Module.finrank` equal
to `2`, then `Module.finrank K (⨂[K] i, Module.Dual K (V i)) = 2 ^ Fintype.card ι`. -/
theorem finrank_piTensorProduct_dual_of_finrank_eq_two {K : Type*} [Field K]
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (hV : ∀ i, Module.finrank K (V i) = 2) :
    Module.finrank K (⨂[K] i, Module.Dual K (V i)) = 2 ^ Fintype.card ι := by
  refine finrank_piTensorProduct_of_finrank_eq_two fun i ↦ ?_
  rw [Subspace.dual_finrank_eq, hV i]

/-- Non-vacuity witness on the 2-dimensional vector space `Fin 2 → K` over any field `K`: there
exists a vector whose diagonal binary tensor square `TensorPower.tprodPow K 2 x` is nonzero inside a
4-dimensional tensor square `⨂[K]^2 (Fin 2 → K)`. -/
theorem exists_nontrivial_tprodPow_ne_zero_and_finrank_eq_four (K : Type*) [Field K] :
    ∃ x : Fin 2 → K,
      TensorPower.tprodPow K 2 x ≠ 0 ∧ Module.finrank K (⨂[K]^2 (Fin 2 → K)) = 4 := by
  refine ⟨fun _ ↦ 1, TensorPower.tprodPow_ne_zero 2 fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
  have h2 : Module.finrank K (Fin 2 → K) = 2 := Module.finrank_fin_fun K
  simpa using finrank_piTensorProduct_of_finrank_eq_two (ι := Fin 2)
    (V := fun _ ↦ Fin 2 → K) (fun _ ↦ h2)

end NonvanishingAndRank

end PiTensorProduct
