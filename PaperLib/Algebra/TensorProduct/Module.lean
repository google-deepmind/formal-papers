module

public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.Algebra.TensorProduct.Module

import TauCeti.Algebra.TensorProduct.MapLinear
import TauCeti.Algebra.TensorProduct.Mul

/-!
# Modules Over Tensor-Product Algebras, Intertwiner Equivalences, and Pure-Tensor Calculus

This module extends `TauCeti.Algebra.TensorProduct.Module`, `TauCeti.Algebra.TensorProduct.Mul`,
and `TauCeti.Algebra.TensorProduct.MapLinear`, and bridges them with Mathlib's
`TensorProduct.Algebra.module`:

1. **Round-trip bijection between `Module (A ⊗[k] B) M` and commuting factor actions**:
   compatibility of `TensorProduct.Algebra.module` with the ground scalar action
   (`TensorProduct.Algebra.isScalarTower`), exact recovery of both factor actions under
   `TauCeti.Algebra.TensorProduct.moduleLeft` and `TauCeti.Algebra.TensorProduct.moduleRight`,
   exact reassembly of any `k`-compatible `(A ⊗[k] B)`-module from its factor restrictions, and
   the bundled equivalence `TauCeti.Algebra.TensorProduct.moduleFactorsEquiv`.
2. **Intertwiner equivalences, factor-invariant submodule lattice, and external tensor pairs**:
   functoriality and additive structure of `TauCeti.Algebra.TensorProduct.linearMapOfFactors`,
   automatic factor-equivariance of inverse linear equivalences and upgrade to
   `TauCeti.Algebra.TensorProduct.linearEquivOfFactors`, the submodule lattice order isomorphism
   `TauCeti.Algebra.TensorProduct.submoduleOrderIsoFactors`, and `(A ⊗[R] B)`-module and
   intertwiner functoriality on `M ⊗[R] N` (`TauCeti.BialgebraModule.tensorPairModule`,
   `TauCeti.BialgebraModule.tensorPairMap`, `TauCeti.BialgebraModule.tensorPairCongr`).
3. **Pure-tensor commutators, Koszul double-anticommutation, basis coordinates, and slicing**:
   characteristic-free commutator and anticommutator identities for pure tensors in `A ⊗[K] B`,
   Koszul double-anticommutation (`Algebra.TensorProduct.commute_tmul_of_anticommute`), left basis
   coordinate multiplication and coordinatewise commutation criteria for `a ⊗ₜ 1`, linear
   functional slicing after `Algebra.TensorProduct.map`, and concrete `2 × 2` integer matrix
   witnesses demonstrating genuine noncommutative Koszul sign cancellation.

## Main declarations

* `TensorProduct.Algebra.isScalarTower`: scalar-tower compatibility `IsScalarTower k (A ⊗[k] B) M`
  for `TensorProduct.Algebra.module`.
* `TauCeti.Algebra.TensorProduct.moduleLeft_tensorProductAlgebraModule`,
  `TauCeti.Algebra.TensorProduct.moduleRight_tensorProductAlgebraModule`,
  `TauCeti.Algebra.TensorProduct.tensorProductAlgebraModule_moduleLeft_moduleRight`,
  `TauCeti.Algebra.TensorProduct.moduleFactorsEquiv`: mutually inverse bijection between
  `k`-compatible `Module (A ⊗[k] B) M` structures and commuting `A`- and `B`-module structures.
* `TauCeti.Algebra.TensorProduct.linearEquivOfFactors`: upgrades a `k`-linear equivalence
  equivariant for both factor inclusions to an `(A ⊗[k] B)`-linear equivalence.
* `TauCeti.Algebra.TensorProduct.submoduleOfFactors`,
  `TauCeti.Algebra.TensorProduct.submoduleOrderIsoFactors`: order isomorphism between
  `(A ⊗[k] B)`-submodules and factor-invariant `k`-submodules.
* `TauCeti.BialgebraModule.tensorPairModule`, `TauCeti.BialgebraModule.tensorPairIsScalarTower`,
  `TauCeti.BialgebraModule.tensorPairMap`, `TauCeti.BialgebraModule.tensorPairCongr`: external
  tensor-pair `(A ⊗[R] B)`-module structure and functorial intertwiners on `M ⊗[R] N`.
* `Algebra.TensorProduct.tmul_mul_sub_mul_tmul`, `Algebra.TensorProduct.tmul_mul_add_mul_tmul`,
  `Algebra.TensorProduct.commute_tmul_of_anticommute`: pure-tensor commutator, anticommutator, and
  Koszul double-anticommutation law.
* `Algebra.TensorProduct.basis_repr_tmul_one_mul`,
  `Algebra.TensorProduct.commute_tmul_one_iff_basis_repr`: left basis coordinate formula and
  coordinatewise commutation criterion for `a ⊗ₜ 1`.
* `Algebra.TensorProduct.lid_rTensor_map`, `Algebra.TensorProduct.rid_lTensor_map`: linear
  functional slicing identities after `Algebra.TensorProduct.map`.
* `Algebra.TensorProduct.koszulMatrixLeft`, `Algebra.TensorProduct.koszulMatrixRight`,
  `Algebra.TensorProduct.exists_anticommute_not_commute_tmul_commute_matrix_int`: noncommutative
  `2 × 2` integer matrix witnesses for Koszul double-anticommutation.
-/

public section

open scoped TensorProduct

namespace TensorProduct.Algebra

variable {k A B M : Type*} [CommSemiring k] [Semiring A] [Semiring B]
  [Algebra k A] [Algebra k B] [AddCommMonoid M] [Module k M]
  [Module A M] [Module B M] [IsScalarTower k A M] [IsScalarTower k B M]
  [SMulCommClass A B M]

/-- The `(A ⊗[k] B)`-module structure assembled from commuting `k`-compatible `A`- and `B`-actions
via `TensorProduct.Algebra.module` forms a scalar tower over `k`. -/
theorem isScalarTower :
    @IsScalarTower k (A ⊗[k] B) M _
      (TensorProduct.Algebra.module (R := k) (A := A) (B := B) (M := M)).toSMul _ := by
  let _ : Module (A ⊗[k] B) M := TensorProduct.Algebra.module
  refine IsScalarTower.of_algebraMap_smul fun r m ↦ ?_
  rw [Algebra.TensorProduct.algebraMap_apply, TensorProduct.Algebra.smul_def, one_smul,
    IsScalarTower.algebraMap_smul]

end TensorProduct.Algebra

namespace TauCeti.Algebra.TensorProduct

/-! ### Round-trip bijection between `Module (A ⊗[k] B) M` and commuting factor actions -/

section RoundTrip

variable {k A B M : Type*} [CommSemiring k] [Semiring A] [Semiring B]
  [Algebra k A] [Algebra k B] [AddCommMonoid M] [Module k M]

/-- Restricting `TensorProduct.Algebra.module` along `includeLeft` via `moduleLeft` recovers the
original `A`-module structure on `M`. -/
theorem moduleLeft_tensorProductAlgebraModule [instA : Module A M] [Module B M]
    [IsScalarTower k A M] [IsScalarTower k B M] [SMulCommClass A B M] :
    @moduleLeft k A B _ _ _ _ _ M _
      (TensorProduct.Algebra.module (R := k) (A := A) (B := B) (M := M)) = instA := by
  let _ : Module (A ⊗[k] B) M := TensorProduct.Algebra.module
  refine Module.ext' _ _ fun a m ↦ ?_
  rw [smul_moduleLeft, TensorProduct.Algebra.smul_def, one_smul]

/-- Restricting `TensorProduct.Algebra.module` along `includeRight` via `moduleRight` recovers the
original `B`-module structure on `M`. -/
theorem moduleRight_tensorProductAlgebraModule [Module A M] [instB : Module B M]
    [IsScalarTower k A M] [IsScalarTower k B M] [SMulCommClass A B M] :
    @moduleRight k A B _ _ _ _ _ M _
      (TensorProduct.Algebra.module (R := k) (A := A) (B := B) (M := M)) = instB := by
  let _ : Module (A ⊗[k] B) M := TensorProduct.Algebra.module
  refine Module.ext' _ _ fun b m ↦ ?_
  rw [smul_moduleRight, TensorProduct.Algebra.smul_def, one_smul]

/-- Reassembling the restricted factor actions `moduleLeft M` and `moduleRight M` via
`TensorProduct.Algebra.module` recovers the original `k`-compatible `Module (A ⊗[k] B) M`
structure. -/
theorem tensorProductAlgebraModule_moduleLeft_moduleRight
    [inst : Module (A ⊗[k] B) M] [IsScalarTower k (A ⊗[k] B) M] :
    @TensorProduct.Algebra.module k A B M _ _ _ _ _
      (moduleLeft (k := k) (A := A) (B := B) M)
      (moduleRight (k := k) (A := A) (B := B) M) _ _
      (moduleLeftIsScalarTower (k := k) (A := A) (B := B) M)
      (moduleRightIsScalarTower (k := k) (A := A) (B := B) M)
      (moduleSMulCommClass (k := k) (A := A) (B := B) M) = inst := by
  let mL : Module A M := moduleLeft (k := k) (A := A) (B := B) M
  let mR : Module B M := moduleRight (k := k) (A := A) (B := B) M
  have tL : @IsScalarTower k A M _ mL.toSMul _ :=
    moduleLeftIsScalarTower (k := k) (A := A) (B := B) M
  have tR : @IsScalarTower k B M _ mR.toSMul _ :=
    moduleRightIsScalarTower (k := k) (A := A) (B := B) M
  have cLR : @SMulCommClass A B M mL.toSMul mR.toSMul :=
    moduleSMulCommClass (k := k) (A := A) (B := B) M
  let mAB : Module (A ⊗[k] B) M :=
    @TensorProduct.Algebra.module k A B M _ _ _ _ _ mL mR _ _ tL tR cLR
  refine Module.ext' mAB inst fun x m ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    refine (@TensorProduct.Algebra.smul_def k A B M _ _ _ _ _ mL mR _ _ tL tR cLR a b m).trans ?_
    rw [smul_moduleLeft, smul_moduleRight]
    refine (@mul_smul (A ⊗[k] B) M _ inst.toDistribMulAction.toMulAction.toSemigroupAction
      (a ⊗ₜ[k] (1 : B)) ((1 : A) ⊗ₜ[k] b) m).symm.trans ?_
    rw [_root_.Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add x y hx hy =>
    refine (@add_smul (A ⊗[k] B) M _ _ mAB x y m).trans ?_
    rw [hx, hy, ← @add_smul (A ⊗[k] B) M _ _ inst x y m]

variable (k A B M) in
/-- Explicit bijection between `k`-compatible `Module (A ⊗[k] B) M` structures and pairs of
elementwise commuting `k`-compatible `Module A M` and `Module B M` structures on `M`. -/
def moduleFactorsEquiv :
    {m : Module (A ⊗[k] B) M // @IsScalarTower k (A ⊗[k] B) M _ m.toSMul _} ≃
      {p : Module A M × Module B M //
        @IsScalarTower k A M _ p.1.toSMul _ ∧
          @IsScalarTower k B M _ p.2.toSMul _ ∧
          @SMulCommClass A B M p.1.toSMul p.2.toSMul} where
  toFun m :=
    let _ : Module (A ⊗[k] B) M := m.val
    have _ : IsScalarTower k (A ⊗[k] B) M := m.property
    ⟨(moduleLeft (k := k) (A := A) (B := B) M, moduleRight (k := k) (A := A) (B := B) M),
      moduleLeftIsScalarTower (k := k) (A := A) (B := B) M,
      moduleRightIsScalarTower (k := k) (A := A) (B := B) M,
      moduleSMulCommClass (k := k) (A := A) (B := B) M⟩
  invFun p :=
    let _ : Module A M := p.val.1
    let _ : Module B M := p.val.2
    have _ : IsScalarTower k A M := p.property.1
    have _ : IsScalarTower k B M := p.property.2.1
    have _ : SMulCommClass A B M := p.property.2.2
    ⟨TensorProduct.Algebra.module (R := k) (A := A) (B := B) (M := M),
      TensorProduct.Algebra.isScalarTower (k := k) (A := A) (B := B) (M := M)⟩
  left_inv m := by
    let _ : Module (A ⊗[k] B) M := m.val
    have _ : IsScalarTower k (A ⊗[k] B) M := m.property
    exact Subtype.ext (tensorProductAlgebraModule_moduleLeft_moduleRight
      (k := k) (A := A) (B := B) (M := M))
  right_inv p := by
    let _ : Module A M := p.val.1
    let _ : Module B M := p.val.2
    have _ : IsScalarTower k A M := p.property.1
    have _ : IsScalarTower k B M := p.property.2.1
    have _ : SMulCommClass A B M := p.property.2.2
    exact Subtype.ext (Prod.ext
      (moduleLeft_tensorProductAlgebraModule (k := k) (A := A) (B := B) (M := M))
      (moduleRight_tensorProductAlgebraModule (k := k) (A := A) (B := B) (M := M)))

/-- Evaluating `moduleFactorsEquiv` restricts the tensor-algebra action to both factors. -/
theorem moduleFactorsEquiv_def
    (m : {m : Module (A ⊗[k] B) M // @IsScalarTower k (A ⊗[k] B) M _ m.toSMul _}) :
    (moduleFactorsEquiv k A B M m).val =
      (@moduleLeft k A B _ _ _ _ _ M _ m.val, @moduleRight k A B _ _ _ _ _ M _ m.val) := by rfl

/-- The first component of `moduleFactorsEquiv k A B M m` is the left-restricted `A`-module
structure `moduleLeft`. -/
@[simp, grind =]
theorem fst_moduleFactorsEquiv_apply
    (m : {m : Module (A ⊗[k] B) M // @IsScalarTower k (A ⊗[k] B) M _ m.toSMul _}) :
    (moduleFactorsEquiv k A B M m).val.1 = @moduleLeft k A B _ _ _ _ _ M _ m.val := by rfl

/-- The second component of `moduleFactorsEquiv k A B M m` is the right-restricted `B`-module
structure `moduleRight`. -/
@[simp, grind =]
theorem snd_moduleFactorsEquiv_apply
    (m : {m : Module (A ⊗[k] B) M // @IsScalarTower k (A ⊗[k] B) M _ m.toSMul _}) :
    (moduleFactorsEquiv k A B M m).val.2 = @moduleRight k A B _ _ _ _ _ M _ m.val := by rfl

/-- The underlying `(A ⊗[k] B)`-module of `(moduleFactorsEquiv k A B M).symm p` is assembled via
`TensorProduct.Algebra.module`. -/
@[simp, grind =]
theorem coe_moduleFactorsEquiv_symm_apply
    (p : {p : Module A M × Module B M //
      @IsScalarTower k A M _ p.1.toSMul _ ∧
        @IsScalarTower k B M _ p.2.toSMul _ ∧
        @SMulCommClass A B M p.1.toSMul p.2.toSMul}) :
    ((moduleFactorsEquiv k A B M).symm p).val =
      @TensorProduct.Algebra.module k A B M _ _ _ _ _ p.val.1 p.val.2 _ _ p.property.1
        p.property.2.1 p.property.2.2 := by
  rfl

end RoundTrip

/-! ### Functoriality of `linearMapOfFactors` and intertwiner equivalences -/

section Intertwiners

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B]
  [Algebra k A] [Algebra k B]

section LinearMap

variable (M : Type*) [AddCommMonoid M] [Module k M] [Module (A ⊗[k] B) M]
  {N P : Type*} [AddCommMonoid N] [Module k N] [Module (A ⊗[k] B) N]
  [AddCommMonoid P] [Module k P] [Module (A ⊗[k] B) P]

/-- Extending the identity `k`-linear map via `linearMapOfFactors` yields the identity
`(A ⊗[k] B)`-linear map. -/
@[simp, grind =]
theorem linearMapOfFactors_id
    (hleft : ∀ (a : A) (m : M),
      (LinearMap.id : M →ₗ[k] M) ((a ⊗ₜ[k] (1 : B)) • m) =
        (a ⊗ₜ[k] (1 : B)) • (LinearMap.id : M →ₗ[k] M) m := fun _ _ ↦ rfl)
    (hright : ∀ (b : B) (m : M),
      (LinearMap.id : M →ₗ[k] M) (((1 : A) ⊗ₜ[k] b) • m) =
        ((1 : A) ⊗ₜ[k] b) • (LinearMap.id : M →ₗ[k] M) m := fun _ _ ↦ rfl) :
    linearMapOfFactors (A := A) (B := B) M (LinearMap.id : M →ₗ[k] M) hleft hright =
      LinearMap.id := by
  ext x
  simp

/-- Extending a composite of factor-equivariant `k`-linear maps via `linearMapOfFactors` equals the
composite of the extended `(A ⊗[k] B)`-linear maps. -/
theorem linearMapOfFactors_comp (g : N →ₗ[k] P) (f : M →ₗ[k] N)
    (hg_left : ∀ (a : A) (n : N), g ((a ⊗ₜ[k] (1 : B)) • n) = (a ⊗ₜ[k] (1 : B)) • g n)
    (hg_right : ∀ (b : B) (n : N), g (((1 : A) ⊗ₜ[k] b) • n) = ((1 : A) ⊗ₜ[k] b) • g n)
    (hf_left : ∀ (a : A) (m : M), f ((a ⊗ₜ[k] (1 : B)) • m) = (a ⊗ₜ[k] (1 : B)) • f m)
    (hf_right : ∀ (b : B) (m : M), f (((1 : A) ⊗ₜ[k] b) • m) = ((1 : A) ⊗ₜ[k] b) • f m)
    (hleft : ∀ (a : A) (m : M),
      (g ∘ₗ f) ((a ⊗ₜ[k] (1 : B)) • m) = (a ⊗ₜ[k] (1 : B)) • (g ∘ₗ f) m :=
      fun a m ↦ by simp only [LinearMap.comp_apply, hf_left, hg_left])
    (hright : ∀ (b : B) (m : M),
      (g ∘ₗ f) (((1 : A) ⊗ₜ[k] b) • m) = ((1 : A) ⊗ₜ[k] b) • (g ∘ₗ f) m :=
      fun b m ↦ by simp only [LinearMap.comp_apply, hf_right, hg_right]) :
    linearMapOfFactors (A := A) (B := B) M (g ∘ₗ f) hleft hright =
      (linearMapOfFactors (A := A) (B := B) N g hg_left hg_right) ∘ₗ
        linearMapOfFactors (A := A) (B := B) M f hf_left hf_right := by
  ext x
  simp

/-- Extending the zero `k`-linear map via `linearMapOfFactors` yields the zero
`(A ⊗[k] B)`-linear map. -/
@[simp, grind =]
theorem linearMapOfFactors_zero
    (hleft : ∀ (a : A) (m : M),
      (0 : M →ₗ[k] N) ((a ⊗ₜ[k] (1 : B)) • m) = (a ⊗ₜ[k] (1 : B)) • (0 : M →ₗ[k] N) m)
    (hright : ∀ (b : B) (m : M),
      (0 : M →ₗ[k] N) (((1 : A) ⊗ₜ[k] b) • m) = ((1 : A) ⊗ₜ[k] b) • (0 : M →ₗ[k] N) m) :
    linearMapOfFactors (A := A) (B := B) M (0 : M →ₗ[k] N) hleft hright = 0 := by
  ext x
  simp

/-- Extending a sum of factor-equivariant `k`-linear maps via `linearMapOfFactors` equals the sum
of the extended `(A ⊗[k] B)`-linear maps. -/
theorem linearMapOfFactors_add (f₁ f₂ : M →ₗ[k] N)
    (hf₁_left : ∀ (a : A) (m : M), f₁ ((a ⊗ₜ[k] (1 : B)) • m) = (a ⊗ₜ[k] (1 : B)) • f₁ m)
    (hf₁_right : ∀ (b : B) (m : M), f₁ (((1 : A) ⊗ₜ[k] b) • m) = ((1 : A) ⊗ₜ[k] b) • f₁ m)
    (hf₂_left : ∀ (a : A) (m : M), f₂ ((a ⊗ₜ[k] (1 : B)) • m) = (a ⊗ₜ[k] (1 : B)) • f₂ m)
    (hf₂_right : ∀ (b : B) (m : M), f₂ (((1 : A) ⊗ₜ[k] b) • m) = ((1 : A) ⊗ₜ[k] b) • f₂ m)
    (hleft : ∀ (a : A) (m : M),
      (f₁ + f₂) ((a ⊗ₜ[k] (1 : B)) • m) = (a ⊗ₜ[k] (1 : B)) • (f₁ + f₂) m :=
      fun a m ↦ by simp only [LinearMap.add_apply, hf₁_left, hf₂_left, smul_add])
    (hright : ∀ (b : B) (m : M),
      (f₁ + f₂) (((1 : A) ⊗ₜ[k] b) • m) = ((1 : A) ⊗ₜ[k] b) • (f₁ + f₂) m :=
      fun b m ↦ by simp only [LinearMap.add_apply, hf₁_right, hf₂_right, smul_add]) :
    linearMapOfFactors (A := A) (B := B) M (f₁ + f₂) hleft hright =
      linearMapOfFactors (A := A) (B := B) M f₁ hf₁_left hf₁_right +
        linearMapOfFactors (A := A) (B := B) M f₂ hf₂_left hf₂_right := by
  ext x
  simp

end LinearMap

section LinearEquiv

variable {M N P : Type*} [AddCommMonoid M] [Module k M] [Module (A ⊗[k] B) M]
  [AddCommMonoid N] [Module k N] [Module (A ⊗[k] B) N]
  [AddCommMonoid P] [Module k P] [Module (A ⊗[k] B) P]

/-- The inverse of a `k`-linear equivalence equivariant for `(a ⊗ₜ 1) • ·` is automatically
equivariant for `(a ⊗ₜ 1) • ·`. -/
theorem symm_map_tmul_one_smul (e : M ≃ₗ[k] N)
    (hleft : ∀ (a : A) (m : M), e ((a ⊗ₜ[k] (1 : B)) • m) = (a ⊗ₜ[k] (1 : B)) • e m)
    (a : A) (n : N) :
    e.symm ((a ⊗ₜ[k] (1 : B)) • n) = (a ⊗ₜ[k] (1 : B)) • e.symm n := by
  apply e.injective
  rw [e.apply_symm_apply, hleft, e.apply_symm_apply]

/-- The inverse of a `k`-linear equivalence equivariant for `(1 ⊗ₜ b) • ·` is automatically
equivariant for `(1 ⊗ₜ b) • ·`. -/
theorem symm_map_one_tmul_smul (e : M ≃ₗ[k] N)
    (hright : ∀ (b : B) (m : M), e (((1 : A) ⊗ₜ[k] b) • m) = ((1 : A) ⊗ₜ[k] b) • e m)
    (b : B) (n : N) :
    e.symm (((1 : A) ⊗ₜ[k] b) • n) = ((1 : A) ⊗ₜ[k] b) • e.symm n := by
  apply e.injective
  rw [e.apply_symm_apply, hright, e.apply_symm_apply]

/-- Upgrade a `k`-linear equivalence `e : M ≃ₗ[k] N` that intertwines both factor inclusions
`a ⊗ₜ 1` and `1 ⊗ₜ b` to an `(A ⊗[k] B)`-linear equivalence `M ≃ₗ[A ⊗[k] B] N`. -/
def linearEquivOfFactors (e : M ≃ₗ[k] N)
    (hleft : ∀ (a : A) (m : M), e ((a ⊗ₜ[k] (1 : B)) • m) = (a ⊗ₜ[k] (1 : B)) • e m)
    (hright : ∀ (b : B) (m : M), e (((1 : A) ⊗ₜ[k] b) • m) = ((1 : A) ⊗ₜ[k] b) • e m) :
    M ≃ₗ[A ⊗[k] B] N :=
  LinearEquiv.ofLinearMap
    (linearMapOfFactors (A := A) (B := B) M e.toLinearMap hleft hright)
    (linearMapOfFactors (A := A) (B := B) N e.symm.toLinearMap
      (symm_map_tmul_one_smul e hleft) (symm_map_one_tmul_smul e hright))
    (LinearMap.ext fun n ↦ by simp)
    (LinearMap.ext fun m ↦ by simp)

/-- Unfolding identity expressing `linearEquivOfFactors` via `LinearEquiv.ofLinearMap` and
`linearMapOfFactors`. -/
theorem linearEquivOfFactors_def (e : M ≃ₗ[k] N)
    (hleft : ∀ (a : A) (m : M), e ((a ⊗ₜ[k] (1 : B)) • m) = (a ⊗ₜ[k] (1 : B)) • e m)
    (hright : ∀ (b : B) (m : M), e (((1 : A) ⊗ₜ[k] b) • m) = ((1 : A) ⊗ₜ[k] b) • e m) :
    linearEquivOfFactors e hleft hright =
      LinearEquiv.ofLinearMap
        (linearMapOfFactors (A := A) (B := B) M e.toLinearMap hleft hright)
        (linearMapOfFactors (A := A) (B := B) N e.symm.toLinearMap
          (symm_map_tmul_one_smul e hleft) (symm_map_one_tmul_smul e hright))
        (LinearMap.ext fun n ↦ by simp)
        (LinearMap.ext fun m ↦ by simp) := by
  rfl

/-- The underlying `(A ⊗[k] B)`-linear map of `linearEquivOfFactors e hleft hright` is
`linearMapOfFactors M e.toLinearMap hleft hright`. -/
@[simp, grind =]
theorem toLinearMap_linearEquivOfFactors (e : M ≃ₗ[k] N) (hleft hright) :
    (linearEquivOfFactors (A := A) (B := B) e hleft hright).toLinearMap =
      linearMapOfFactors (A := A) (B := B) M e.toLinearMap hleft hright := by
  rfl

/-- Applying `linearEquivOfFactors e hleft hright` to `m : M` returns `e m`. -/
@[simp, grind =]
theorem linearEquivOfFactors_apply (e : M ≃ₗ[k] N) (hleft hright) (m : M) :
    linearEquivOfFactors (A := A) (B := B) e hleft hright m = e m := by
  simp [linearEquivOfFactors_def]

/-- Applying the inverse of `linearEquivOfFactors e hleft hright` to `n : N` returns `e.symm n`. -/
@[simp, grind =]
theorem linearEquivOfFactors_symm_apply (e : M ≃ₗ[k] N) (hleft hright) (n : N) :
    (linearEquivOfFactors (A := A) (B := B) e hleft hright).symm n = e.symm n := by
  simp [linearEquivOfFactors_def]

/-- Symmetry of `linearEquivOfFactors` upgrades the inverse `k`-linear equivalence. -/
theorem linearEquivOfFactors_symm (e : M ≃ₗ[k] N)
    (hleft : ∀ (a : A) (m : M), e ((a ⊗ₜ[k] (1 : B)) • m) = (a ⊗ₜ[k] (1 : B)) • e m)
    (hright : ∀ (b : B) (m : M), e (((1 : A) ⊗ₜ[k] b) • m) = ((1 : A) ⊗ₜ[k] b) • e m) :
    (linearEquivOfFactors e hleft hright).symm =
      linearEquivOfFactors e.symm (symm_map_tmul_one_smul e hleft)
        (symm_map_one_tmul_smul e hright) := by
  ext n
  simp

/-- Restricting scalars of `linearEquivOfFactors e hleft hright` back to `k` recovers `e`. -/
@[simp, grind =]
theorem linearEquivOfFactors_restrictScalars [IsScalarTower k (A ⊗[k] B) M]
    [IsScalarTower k (A ⊗[k] B) N] (e : M ≃ₗ[k] N) (hleft hright) :
    (linearEquivOfFactors (A := A) (B := B) e hleft hright).restrictScalars k = e := by
  ext m
  simp

/-- Upgrading the reflexive `k`-linear equivalence via `linearEquivOfFactors` yields the reflexive
`(A ⊗[k] B)`-linear equivalence. -/
@[simp, grind =]
theorem linearEquivOfFactors_refl
    (hleft : ∀ (a : A) (m : M),
      LinearEquiv.refl k M ((a ⊗ₜ[k] (1 : B)) • m) =
        (a ⊗ₜ[k] (1 : B)) • LinearEquiv.refl k M m := fun _ _ ↦ rfl)
    (hright : ∀ (b : B) (m : M),
      LinearEquiv.refl k M (((1 : A) ⊗ₜ[k] b) • m) =
        ((1 : A) ⊗ₜ[k] b) • LinearEquiv.refl k M m := fun _ _ ↦ rfl) :
    linearEquivOfFactors (A := A) (B := B) (LinearEquiv.refl k M) hleft hright =
      LinearEquiv.refl (A ⊗[k] B) M := by
  ext m
  simp

/-- Upgrading a transitivity composite of factor-equivariant `k`-linear equivalences via
`linearEquivOfFactors` equals the composite of the upgraded `(A ⊗[k] B)`-linear equivalences. -/
theorem linearEquivOfFactors_trans (e₁ : M ≃ₗ[k] N) (e₂ : N ≃ₗ[k] P)
    (he₁_left : ∀ (a : A) (m : M), e₁ ((a ⊗ₜ[k] (1 : B)) • m) = (a ⊗ₜ[k] (1 : B)) • e₁ m)
    (he₁_right : ∀ (b : B) (m : M), e₁ (((1 : A) ⊗ₜ[k] b) • m) = ((1 : A) ⊗ₜ[k] b) • e₁ m)
    (he₂_left : ∀ (a : A) (n : N), e₂ ((a ⊗ₜ[k] (1 : B)) • n) = (a ⊗ₜ[k] (1 : B)) • e₂ n)
    (he₂_right : ∀ (b : B) (n : N), e₂ (((1 : A) ⊗ₜ[k] b) • n) = ((1 : A) ⊗ₜ[k] b) • e₂ n)
    (hleft : ∀ (a : A) (m : M),
      (e₁.trans e₂) ((a ⊗ₜ[k] (1 : B)) • m) = (a ⊗ₜ[k] (1 : B)) • (e₁.trans e₂) m :=
      fun a m ↦ by simp only [LinearEquiv.trans_apply, he₁_left, he₂_left])
    (hright : ∀ (b : B) (m : M),
      (e₁.trans e₂) (((1 : A) ⊗ₜ[k] b) • m) = ((1 : A) ⊗ₜ[k] b) • (e₁.trans e₂) m :=
      fun b m ↦ by simp only [LinearEquiv.trans_apply, he₁_right, he₂_right]) :
    linearEquivOfFactors (e₁.trans e₂) hleft hright =
      (linearEquivOfFactors e₁ he₁_left he₁_right).trans
        (linearEquivOfFactors e₂ he₂_left he₂_right) := by
  ext m
  simp

end LinearEquiv

end Intertwiners

/-! ### Submodule lattice isomorphism with factor-invariant ground submodules -/

section Submodules

variable {k A B M : Type*} [CommSemiring k] [Semiring A] [Semiring B]
  [Algebra k A] [Algebra k B] [AddCommMonoid M] [Module k M] [Module (A ⊗[k] B) M]

/-- Upgrade a `k`-submodule `U : Submodule k M` closed under `(a ⊗ₜ 1) • ·` and `(1 ⊗ₜ b) • ·` to
an `(A ⊗[k] B)`-submodule of `M`. -/
def submoduleOfFactors (U : Submodule k M)
    (hleft : ∀ (a : A) {m : M}, m ∈ U → (a ⊗ₜ[k] (1 : B)) • m ∈ U)
    (hright : ∀ (b : B) {m : M}, m ∈ U → ((1 : A) ⊗ₜ[k] b) • m ∈ U) :
    Submodule (A ⊗[k] B) M where
  carrier := U
  add_mem' ha hb := U.add_mem ha hb
  zero_mem' := U.zero_mem
  smul_mem' c m hm := by
    induction c using TensorProduct.inductionOn with
    | tmul a b =>
      have hab : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by
        simp only [_root_.Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hab, mul_smul]
      exact hleft a (hright b hm)
    | add x y hx hy =>
      rw [add_smul]
      exact U.add_mem hx hy

/-- The carrier of `submoduleOfFactors U hleft hright` is `U.carrier`. -/
theorem submoduleOfFactors_def (U : Submodule k M)
    (hleft : ∀ (a : A) {m : M}, m ∈ U → (a ⊗ₜ[k] (1 : B)) • m ∈ U)
    (hright : ∀ (b : B) {m : M}, m ∈ U → ((1 : A) ⊗ₜ[k] b) • m ∈ U) :
    (submoduleOfFactors U hleft hright).carrier = U.carrier := by rfl

/-- The underlying set of `submoduleOfFactors U hleft hright` coincides with `(U : Set M)`. -/
@[simp, grind =]
theorem coe_submoduleOfFactors (U : Submodule k M)
    (hleft : ∀ (a : A) {m : M}, m ∈ U → (a ⊗ₜ[k] (1 : B)) • m ∈ U)
    (hright : ∀ (b : B) {m : M}, m ∈ U → ((1 : A) ⊗ₜ[k] b) • m ∈ U) :
    (submoduleOfFactors U hleft hright : Set M) = (U : Set M) := by
  rfl

/-- Membership in `submoduleOfFactors U hleft hright` is equivalent to membership in `U`. -/
@[simp, grind =]
theorem mem_submoduleOfFactors (U : Submodule k M)
    (hleft : ∀ (a : A) {m : M}, m ∈ U → (a ⊗ₜ[k] (1 : B)) • m ∈ U)
    (hright : ∀ (b : B) {m : M}, m ∈ U → ((1 : A) ⊗ₜ[k] b) • m ∈ U) {m : M} :
    m ∈ submoduleOfFactors U hleft hright ↔ m ∈ U := by
  rfl

/-- Restricting scalars of `submoduleOfFactors U hleft hright` back to `k` recovers `U`. -/
@[simp, grind =]
theorem restrictScalars_submoduleOfFactors [IsScalarTower k (A ⊗[k] B) M] (U : Submodule k M)
    (hleft : ∀ (a : A) {m : M}, m ∈ U → (a ⊗ₜ[k] (1 : B)) • m ∈ U)
    (hright : ∀ (b : B) {m : M}, m ∈ U → ((1 : A) ⊗ₜ[k] b) • m ∈ U) :
    (submoduleOfFactors U hleft hright).restrictScalars k = U :=
  SetLike.ext fun _ ↦ Iff.rfl

/-- Upgrading the `k`-restriction of an `(A ⊗[k] B)`-submodule `W` via `submoduleOfFactors`
recovers `W`. -/
@[simp, grind =]
theorem submoduleOfFactors_restrictScalars [IsScalarTower k (A ⊗[k] B) M]
    (W : Submodule (A ⊗[k] B) M)
    (hleft : ∀ (a : A) {m : M}, m ∈ W.restrictScalars k →
      (a ⊗ₜ[k] (1 : B)) • m ∈ W.restrictScalars k)
    (hright : ∀ (b : B) {m : M}, m ∈ W.restrictScalars k →
      ((1 : A) ⊗ₜ[k] b) • m ∈ W.restrictScalars k) :
    submoduleOfFactors (W.restrictScalars k) hleft hright = W :=
  SetLike.ext fun _ ↦ Iff.rfl

variable (k A B M) in
/-- Order isomorphism between the lattice of `(A ⊗[k] B)`-submodules of `M` and the subtype of
`k`-submodules of `M` invariant under both factor inclusions `a ⊗ₜ 1` and `1 ⊗ₜ b`. -/
def submoduleOrderIsoFactors [IsScalarTower k (A ⊗[k] B) M] :
    Submodule (A ⊗[k] B) M ≃o
      {U : Submodule k M //
        (∀ (a : A) {m : M}, m ∈ U → (a ⊗ₜ[k] (1 : B)) • m ∈ U) ∧
          (∀ (b : B) {m : M}, m ∈ U → ((1 : A) ⊗ₜ[k] b) • m ∈ U)} where
  toFun W := ⟨W.restrictScalars k,
    ⟨fun a _ hm ↦ W.smul_mem (a ⊗ₜ[k] (1 : B)) hm,
     fun b _ hm ↦ W.smul_mem ((1 : A) ⊗ₜ[k] b) hm⟩⟩
  invFun U := submoduleOfFactors U.val U.property.1 U.property.2
  left_inv W := SetLike.ext fun x ↦ Iff.rfl (a := x ∈ W)
  right_inv U := Subtype.ext (SetLike.ext fun x ↦ Iff.rfl (a := x ∈ U.val))
  map_rel_iff' := Iff.rfl

/-- Applying `submoduleOrderIsoFactors` restricts scalars of an `(A ⊗[k] B)`-submodule to `k`. -/
theorem submoduleOrderIsoFactors_def [IsScalarTower k (A ⊗[k] B) M]
    (W : Submodule (A ⊗[k] B) M) :
    (submoduleOrderIsoFactors k A B M W).val = W.restrictScalars k := by
  rfl

/-- Coercing `submoduleOrderIsoFactors k A B M W` to `Submodule k M` yields `W.restrictScalars k`.
-/
@[simp, grind =]
theorem coe_submoduleOrderIsoFactors_apply [IsScalarTower k (A ⊗[k] B) M]
    (W : Submodule (A ⊗[k] B) M) :
    (submoduleOrderIsoFactors k A B M W : Submodule k M) = W.restrictScalars k := by
  rfl

/-- Membership in `submoduleOrderIsoFactors k A B M W` coincides with membership in `W`. -/
@[grind =]
theorem mem_coe_submoduleOrderIsoFactors_apply [IsScalarTower k (A ⊗[k] B) M]
    (W : Submodule (A ⊗[k] B) M) {m : M} :
    m ∈ (submoduleOrderIsoFactors k A B M W : Submodule k M) ↔ m ∈ W := by
  rfl

/-- The inverse of `submoduleOrderIsoFactors` upgrades a factor-invariant `k`-submodule via
`submoduleOfFactors`. -/
theorem submoduleOrderIsoFactors_symm_apply [IsScalarTower k (A ⊗[k] B) M]
    (U : {U : Submodule k M //
      (∀ (a : A) {m : M}, m ∈ U → (a ⊗ₜ[k] (1 : B)) • m ∈ U) ∧
        (∀ (b : B) {m : M}, m ∈ U → ((1 : A) ⊗ₜ[k] b) • m ∈ U)}) :
    (submoduleOrderIsoFactors k A B M).symm U =
      submoduleOfFactors U.val U.property.1 U.property.2 := by
  rfl

/-- Membership in `(submoduleOrderIsoFactors k A B M).symm U` is equivalent to membership in `U.1`.
-/
@[simp, grind =]
theorem mem_submoduleOrderIsoFactors_symm_apply [IsScalarTower k (A ⊗[k] B) M]
    (U : {U : Submodule k M //
      (∀ (a : A) {m : M}, m ∈ U → (a ⊗ₜ[k] (1 : B)) • m ∈ U) ∧
        (∀ (b : B) {m : M}, m ∈ U → ((1 : A) ⊗ₜ[k] b) • m ∈ U)}) {m : M} :
    m ∈ (submoduleOrderIsoFactors k A B M).symm U ↔ m ∈ U.val := by
  rfl

/-- The underlying set of `(submoduleOrderIsoFactors k A B M).symm U` coincides with
`(U.1 : Set M)`. -/
@[simp, grind =]
theorem coe_submoduleOrderIsoFactors_symm_apply [IsScalarTower k (A ⊗[k] B) M]
    (U : {U : Submodule k M //
      (∀ (a : A) {m : M}, m ∈ U → (a ⊗ₜ[k] (1 : B)) • m ∈ U) ∧
        (∀ (b : B) {m : M}, m ∈ U → ((1 : A) ⊗ₜ[k] b) • m ∈ U)}) :
    (((submoduleOrderIsoFactors k A B M).symm U : Submodule (A ⊗[k] B) M) : Set M) =
      (U.val : Set M) := by
  rfl

/-- Restricting scalars of `(submoduleOrderIsoFactors k A B M).symm U` to `k` recovers `U.1`. -/
@[simp, grind =]
theorem restrictScalars_submoduleOrderIsoFactors_symm_apply [IsScalarTower k (A ⊗[k] B) M]
    (U : {U : Submodule k M //
      (∀ (a : A) {m : M}, m ∈ U → (a ⊗ₜ[k] (1 : B)) • m ∈ U) ∧
        (∀ (b : B) {m : M}, m ∈ U → ((1 : A) ⊗ₜ[k] b) • m ∈ U)}) :
    ((submoduleOrderIsoFactors k A B M).symm U).restrictScalars k = U.val :=
  SetLike.ext fun _ ↦ Iff.rfl

end Submodules

end TauCeti.Algebra.TensorProduct

/-! ### External tensor-pair `(A ⊗[R] B)`-module and functorial intertwiners -/

namespace TauCeti.BialgebraModule

variable (R : Type*) {A B : Type*} (M N : Type*) [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
  [Module A M] [IsScalarTower R A M] [Module B N] [IsScalarTower R B N]

/-- External `(A ⊗[R] B)`-module structure on `M ⊗[R] N` induced by `tensorPairAction R M N`. -/
noncomputable abbrev tensorPairModule : Module (A ⊗[R] B) (M ⊗[R] N) :=
  Module.compHom (M ⊗[R] N) (tensorPairAction R M N).toRingHom

attribute [local instance] tensorPairModule

/-- Scalar multiplication for `tensorPairModule` evaluates `tensorPairAction R M N`. -/
theorem tensorPairModule_smul_def (t : A ⊗[R] B) (x : M ⊗[R] N) :
    t • x = tensorPairAction R M N t x := by
  rfl

/-- Pure tensors `a ⊗ₜ b` act factorwise on pure tensors `m ⊗ₜ n` under `tensorPairModule`. -/
@[simp, grind =]
theorem tensorPairModule_smul_tmul (a : A) (b : B) (m : M) (n : N) :
    (a ⊗ₜ[R] b) • (m ⊗ₜ[R] n) = (a • m) ⊗ₜ[R] (b • n) := by
  rw [tensorPairModule_smul_def, tensorPairAction_tmul]

/-- The `(A ⊗[R] B)`-action on `M ⊗[R] N` forms a scalar tower over the base semiring `R`. -/
theorem tensorPairIsScalarTower : IsScalarTower R (A ⊗[R] B) (M ⊗[R] N) := by
  refine IsScalarTower.of_algebraMap_smul fun r x ↦ ?_
  rw [tensorPairModule_smul_def, AlgHom.commutes]
  rfl

section Intertwiners

attribute [local instance] tensorPairIsScalarTower

variable {M N}
variable {M' M'' N' N'' : Type*}
  [AddCommMonoid M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
  [AddCommMonoid M''] [Module R M''] [Module A M''] [IsScalarTower R A M'']
  [AddCommMonoid N'] [Module R N'] [Module B N'] [IsScalarTower R B N']
  [AddCommMonoid N''] [Module R N''] [Module B N''] [IsScalarTower R B N'']

/-- Upgrade the tensor product of an `A`-linear map `f : M →ₗ[A] M'` and a `B`-linear map
`g : N →ₗ[B] N'` to an `(A ⊗[R] B)`-linear map `M ⊗[R] N →ₗ[A ⊗[R] B] M' ⊗[R] N'`. -/
noncomputable def tensorPairMap (f : M →ₗ[A] M') (g : N →ₗ[B] N') :
    M ⊗[R] N →ₗ[A ⊗[R] B] M' ⊗[R] N' :=
  TauCeti.Algebra.TensorProduct.linearMapOfFactors (M ⊗[R] N)
    (TensorProduct.map (f.restrictScalars R) (g.restrictScalars R))
    (fun a x ↦ tensorPairAction_natural R f g (a ⊗ₜ[R] (1 : B)) x)
    (fun b x ↦ tensorPairAction_natural R f g ((1 : A) ⊗ₜ[R] b) x)

/-- Unfolding identity expressing `tensorPairMap` via `linearMapOfFactors`. -/
theorem tensorPairMap_def (f : M →ₗ[A] M') (g : N →ₗ[B] N') :
    tensorPairMap R f g =
      TauCeti.Algebra.TensorProduct.linearMapOfFactors (M ⊗[R] N)
        (TensorProduct.map (f.restrictScalars R) (g.restrictScalars R))
        (fun a x ↦ tensorPairAction_natural R f g (a ⊗ₜ[R] (1 : B)) x)
        (fun b x ↦ tensorPairAction_natural R f g ((1 : A) ⊗ₜ[R] b) x) := by
  rfl

/-- Restricting scalars of `tensorPairMap R f g` to `R` yields the tensor product of the
`R`-restricted linear maps `f` and `g`. -/
@[simp, grind =]
theorem restrictScalars_tensorPairMap (f : M →ₗ[A] M') (g : N →ₗ[B] N') :
    (tensorPairMap R f g).restrictScalars R =
      TensorProduct.map (f.restrictScalars R) (g.restrictScalars R) := by
  rw [tensorPairMap_def, TauCeti.Algebra.TensorProduct.linearMapOfFactors_restrictScalars]

/-- Evaluating `tensorPairMap R f g` on a pure tensor `m ⊗ₜ n` yields `f m ⊗ₜ g n`. -/
@[simp, grind =]
theorem tensorPairMap_tmul (f : M →ₗ[A] M') (g : N →ₗ[B] N') (m : M) (n : N) :
    tensorPairMap R f g (m ⊗ₜ[R] n) = f m ⊗ₜ[R] g n := by
  simp [tensorPairMap_def]

/-- `tensorPairMap` preserves identity linear maps on both factors. -/
@[simp, grind =]
theorem tensorPairMap_id :
    tensorPairMap R (LinearMap.id : M →ₗ[A] M) (LinearMap.id : N →ₗ[B] N) = LinearMap.id := by
  ext x
  simp only [tensorPairMap_def, TauCeti.Algebra.TensorProduct.linearMapOfFactors_apply]
  exact DFunLike.congr_fun TensorProduct.map_id x

/-- `tensorPairMap` is functorial with respect to composition in both factors. -/
@[simp, grind =]
theorem tensorPairMap_comp (f₂ : M' →ₗ[A] M'') (g₂ : N' →ₗ[B] N'')
    (f₁ : M →ₗ[A] M') (g₁ : N →ₗ[B] N') :
    tensorPairMap R f₂ g₂ ∘ₗ tensorPairMap R f₁ g₁ =
      tensorPairMap R (f₂ ∘ₗ f₁) (g₂ ∘ₗ g₁) := by
  ext x
  simp only [LinearMap.comp_apply, tensorPairMap_def,
    TauCeti.Algebra.TensorProduct.linearMapOfFactors_apply]
  exact (DFunLike.congr_fun
    (TensorProduct.map_comp (f₂.restrictScalars R) (g₂.restrictScalars R)
      (f₁.restrictScalars R) (g₁.restrictScalars R)) x).symm

/-- Upgrade an `A`-linear equivalence `e₁ : M ≃ₗ[A] M'` and a `B`-linear equivalence
`e₂ : N ≃ₗ[B] N'` to an `(A ⊗[R] B)`-linear equivalence `M ⊗[R] N ≃ₗ[A ⊗[R] B] M' ⊗[R] N'`. -/
noncomputable def tensorPairCongr (e₁ : M ≃ₗ[A] M') (e₂ : N ≃ₗ[B] N') :
    M ⊗[R] N ≃ₗ[A ⊗[R] B] M' ⊗[R] N' :=
  LinearEquiv.ofLinearMap
    (tensorPairMap R e₁.toLinearMap e₂.toLinearMap)
    (tensorPairMap R e₁.symm.toLinearMap e₂.symm.toLinearMap)
    (by
      rw [tensorPairMap_comp]
      have h₁ : e₁.toLinearMap ∘ₗ e₁.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext e₁.apply_symm_apply
      have h₂ : e₂.toLinearMap ∘ₗ e₂.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext e₂.apply_symm_apply
      rw [h₁, h₂, tensorPairMap_id])
    (by
      rw [tensorPairMap_comp]
      have h₁ : e₁.symm.toLinearMap ∘ₗ e₁.toLinearMap = LinearMap.id :=
        LinearMap.ext e₁.symm_apply_apply
      have h₂ : e₂.symm.toLinearMap ∘ₗ e₂.toLinearMap = LinearMap.id :=
        LinearMap.ext e₂.symm_apply_apply
      rw [h₁, h₂, tensorPairMap_id])

/-- Evaluating `tensorPairCongr R e₁ e₂` on an element applies `tensorPairMap`. -/
theorem tensorPairCongr_def (e₁ : M ≃ₗ[A] M') (e₂ : N ≃ₗ[B] N') (x : M ⊗[R] N) :
    tensorPairCongr R e₁ e₂ x = tensorPairMap R e₁.toLinearMap e₂.toLinearMap x := by rfl

/-- The underlying `(A ⊗[R] B)`-linear map of `tensorPairCongr R e₁ e₂` is
`tensorPairMap R e₁.toLinearMap e₂.toLinearMap`. -/
@[simp, grind =]
theorem toLinearMap_tensorPairCongr (e₁ : M ≃ₗ[A] M') (e₂ : N ≃ₗ[B] N') :
    (tensorPairCongr R e₁ e₂).toLinearMap = tensorPairMap R e₁.toLinearMap e₂.toLinearMap := by
  rfl

/-- Restricting scalars of `tensorPairCongr R e₁ e₂` to `R` yields `TensorProduct.congr` of the
`R`-restricted equivalences. -/
@[simp, grind =]
theorem restrictScalars_tensorPairCongr (e₁ : M ≃ₗ[A] M') (e₂ : N ≃ₗ[B] N') :
    (tensorPairCongr R e₁ e₂).restrictScalars R =
      TensorProduct.congr (e₁.restrictScalars R) (e₂.restrictScalars R) := by
  apply LinearEquiv.toLinearMap_injective
  exact restrictScalars_tensorPairMap R e₁.toLinearMap e₂.toLinearMap

/-- Evaluating `tensorPairCongr R e₁ e₂` on a pure tensor `m ⊗ₜ n` yields `e₁ m ⊗ₜ e₂ n`. -/
@[simp, grind =]
theorem tensorPairCongr_tmul (e₁ : M ≃ₗ[A] M') (e₂ : N ≃ₗ[B] N') (m : M) (n : N) :
    tensorPairCongr R e₁ e₂ (m ⊗ₜ[R] n) = e₁ m ⊗ₜ[R] e₂ n := by
  change tensorPairMap R e₁.toLinearMap e₂.toLinearMap (m ⊗ₜ[R] n) = e₁ m ⊗ₜ[R] e₂ n
  exact tensorPairMap_tmul R e₁.toLinearMap e₂.toLinearMap m n

/-- Evaluating the inverse of `tensorPairCongr R e₁ e₂` on `m' ⊗ₜ n'` yields
`e₁.symm m' ⊗ₜ e₂.symm n'`. -/
@[simp, grind =]
theorem tensorPairCongr_symm_tmul (e₁ : M ≃ₗ[A] M') (e₂ : N ≃ₗ[B] N') (m' : M') (n' : N') :
    (tensorPairCongr R e₁ e₂).symm (m' ⊗ₜ[R] n') = e₁.symm m' ⊗ₜ[R] e₂.symm n' := by
  change tensorPairMap R e₁.symm.toLinearMap e₂.symm.toLinearMap (m' ⊗ₜ[R] n') =
    e₁.symm m' ⊗ₜ[R] e₂.symm n'
  exact tensorPairMap_tmul R e₁.symm.toLinearMap e₂.symm.toLinearMap m' n'

/-- Symmetry of `tensorPairCongr` acts factorwise on the two linear equivalences. -/
theorem tensorPairCongr_symm (e₁ : M ≃ₗ[A] M') (e₂ : N ≃ₗ[B] N') :
    (tensorPairCongr R e₁ e₂).symm = tensorPairCongr R e₁.symm e₂.symm := by
  rfl

/-- `tensorPairCongr` preserves reflexive linear equivalences on both factors. -/
@[simp, grind =]
theorem tensorPairCongr_refl :
    tensorPairCongr R (LinearEquiv.refl A M) (LinearEquiv.refl B N) =
      LinearEquiv.refl (A ⊗[R] B) (M ⊗[R] N) := by
  apply LinearEquiv.toLinearMap_injective
  exact tensorPairMap_id R

/-- `tensorPairCongr` respects transitivity composition in both factors. -/
@[simp, grind =]
theorem tensorPairCongr_trans (e₁ : M ≃ₗ[A] M') (e₂ : N ≃ₗ[B] N')
    (f₁ : M' ≃ₗ[A] M'') (f₂ : N' ≃ₗ[B] N'') :
    (tensorPairCongr R e₁ e₂).trans (tensorPairCongr R f₁ f₂) =
      tensorPairCongr R (e₁.trans f₁) (e₂.trans f₂) := by
  apply LinearEquiv.toLinearMap_injective
  exact tensorPairMap_comp R f₁.toLinearMap f₂.toLinearMap e₁.toLinearMap e₂.toLinearMap

end Intertwiners

end TauCeti.BialgebraModule

/-! ### Pure-tensor commutators, Koszul double-anticommutation, coordinates, and slicing -/

namespace Algebra.TensorProduct

section CommutatorAndKoszul

variable {K A B : Type*} [CommRing K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]

/-- Characteristic-free pure-tensor commutator decomposition in `A ⊗[K] B`. -/
theorem tmul_mul_sub_mul_tmul (x x' : A) (y y' : B) :
    (x ⊗ₜ[K] y) * (x' ⊗ₜ[K] y') - (x' ⊗ₜ[K] y') * (x ⊗ₜ[K] y) =
      (x * x' - x' * x) ⊗ₜ[K] (y * y') + (x' * x) ⊗ₜ[K] (y * y' - y' * y) := by
  rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub, tmul_mul_tmul, tmul_mul_tmul,
    sub_add_sub_cancel]

/-- Characteristic-free pure-tensor anticommutator decomposition in `A ⊗[K] B`. -/
theorem tmul_mul_add_mul_tmul (x x' : A) (y y' : B) :
    (x ⊗ₜ[K] y) * (x' ⊗ₜ[K] y') + (x' ⊗ₜ[K] y') * (x ⊗ₜ[K] y) =
      (x * x' + x' * x) ⊗ₜ[K] (y * y') - (x' * x) ⊗ₜ[K] (y * y' - y' * y) := by
  rw [TensorProduct.add_tmul, TensorProduct.tmul_sub, tmul_mul_tmul, tmul_mul_tmul,
    add_sub_assoc, sub_sub_cancel]

/-- **Koszul double-anticommutation**: if `x, x' ∈ A` anticommute (`x * x' + x' * x = 0`) and
`y, y' ∈ B` anticommute (`y * y' + y' * y = 0`), then the pure tensors `x ⊗ₜ y` and `x' ⊗ₜ y'`
commute in `A ⊗[K] B`. -/
theorem commute_tmul_of_anticommute {x x' : A} {y y' : B}
    (hx : x * x' + x' * x = 0) (hy : y * y' + y' * y = 0) :
    Commute (x ⊗ₜ[K] y) (x' ⊗ₜ[K] y') := by
  rw [commute_iff_eq, tmul_mul_tmul, tmul_mul_tmul,
    eq_neg_of_add_eq_zero_left hx, eq_neg_of_add_eq_zero_left hy,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

end CommutatorAndKoszul

section BasisCoordinates

variable {K A B ι : Type*} [CommSemiring K] [Semiring A] [Algebra K A]
  [NonAssocSemiring B] [Module K B] [SMulCommClass K B B] [IsScalarTower K B B]

/-- Multiplying on the left by `a ⊗ₜ 1` multiplies each `Algebra.TensorProduct.basis` coordinate by
`a` on the left. -/
@[grind =]
theorem basis_repr_tmul_one_mul (𝓑 : Module.Basis ι K B) (a : A) (x : A ⊗[K] B) (j : ι) :
    (basis A 𝓑).repr ((a ⊗ₜ[K] (1 : B)) * x) j = a * (basis A 𝓑).repr x j := by
  simp only [tmul_one_mul_eq_smul, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Given a `K`-basis `𝓑` of `B`, an element `x : A ⊗[K] B` commutes with `a ⊗ₜ 1` if and only if
`a` commutes in `A` with every `𝓑`-coordinate `(basis A 𝓑).repr x j`. -/
theorem commute_tmul_one_iff_basis_repr (𝓑 : Module.Basis ι K B) (a : A) (x : A ⊗[K] B) :
    Commute (a ⊗ₜ[K] (1 : B)) x ↔ ∀ j : ι, Commute a ((basis A 𝓑).repr x j) := by
  simp only [commute_iff_eq]
  rw [← (basis A 𝓑).repr.injective.eq_iff, DFunLike.ext_iff]
  simp only [tmul_one_mul_eq_smul, map_smul, smul_apply, smul_eq_mul,
    basis_repr_mul_tmul_one]

end BasisCoordinates

section FunctionalSlicing

variable {R A B C D : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Semiring C] [Semiring D]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R D]

/-- Slicing the left factor of `Algebra.TensorProduct.map f g z` by an `R`-linear functional
`φ : C →ₗ[R] R` commutes with applying the right algebra homomorphism `g`. -/
@[simp, grind =]
theorem lid_rTensor_map (f : A →ₐ[R] C) (g : B →ₐ[R] D) (φ : C →ₗ[R] R) (z : A ⊗[R] B) :
    _root_.TensorProduct.lid R D (φ.rTensor D (map f g z)) =
      g (_root_.TensorProduct.lid R B ((φ ∘ₗ f.toLinearMap).rTensor B z)) := by
  rw [map_apply_eq_map]
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Slicing the right factor of `Algebra.TensorProduct.map f g z` by an `R`-linear functional
`ψ : D →ₗ[R] R` commutes with applying the left algebra homomorphism `f`. -/
@[simp, grind =]
theorem rid_lTensor_map (f : A →ₐ[R] C) (g : B →ₐ[R] D) (ψ : D →ₗ[R] R) (z : A ⊗[R] B) :
    _root_.TensorProduct.rid R C (ψ.lTensor C (map f g z)) =
      f (_root_.TensorProduct.rid R A ((ψ ∘ₗ g.toLinearMap).lTensor A z)) := by
  rw [map_apply_eq_map]
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

end FunctionalSlicing

/-! ### Noncommutative `2 × 2` integer matrix witnesses for Koszul double-anticommutation -/

section MatrixWitnesses

/-- The skew-symmetric quarter-turn matrix `[[0, 1], [-1, 0]]` in `Matrix (Fin 2) (Fin 2) ℤ`. -/
def koszulMatrixLeft : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Matrix-entry definition of `koszulMatrixLeft`. -/
theorem koszulMatrixLeft_def :
    koszulMatrixLeft =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  rfl

/-- Entrywise evaluation of `koszulMatrixLeft` at indices `(i, j)`. -/
@[simp, grind =]
theorem koszulMatrixLeft_apply (i j : Fin 2) :
    koszulMatrixLeft i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  rfl

/-- The diagonal reflection matrix `[[1, 0], [0, -1]]` in `Matrix (Fin 2) (Fin 2) ℤ`. -/
def koszulMatrixRight : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

/-- Matrix-entry definition of `koszulMatrixRight`. -/
theorem koszulMatrixRight_def :
    koszulMatrixRight =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
  rfl

/-- Entrywise evaluation of `koszulMatrixRight` at indices `(i, j)`. -/
@[simp, grind =]
theorem koszulMatrixRight_apply (i j : Fin 2) :
    koszulMatrixRight i j =
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
  rfl

/-- The integer matrices `koszulMatrixLeft` and `koszulMatrixRight` anticommute. -/
theorem koszulMatrixLeft_mul_koszulMatrixRight_add_comm :
    koszulMatrixLeft * koszulMatrixRight + koszulMatrixRight * koszulMatrixLeft = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply]

/-- The integer matrices `koszulMatrixLeft` and `koszulMatrixRight` do not commute. -/
theorem not_commute_koszulMatrixLeft_koszulMatrixRight :
    ¬ Commute koszulMatrixLeft koszulMatrixRight := by
  intro h
  have h01 : (koszulMatrixLeft * koszulMatrixRight) 0 1 =
      (koszulMatrixRight * koszulMatrixLeft) 0 1 := by
    rw [h.eq]
  revert h01
  simp [Matrix.mul_apply]

/-- Although `koszulMatrixLeft` and `koszulMatrixRight` do not commute in `M₂(ℤ)`, their diagonal
pure tensors `J₁ ⊗ₜ J₁` and `J₂ ⊗ₜ J₂` commute in `M₂(ℤ) ⊗[ℤ] M₂(ℤ)` by Koszul
double-anticommutation. -/
theorem commute_koszulMatrixLeft_tmul_koszulMatrixRight_tmul :
    Commute (koszulMatrixLeft ⊗ₜ[ℤ] koszulMatrixLeft)
      (koszulMatrixRight ⊗ₜ[ℤ] koszulMatrixRight) :=
  commute_tmul_of_anticommute
    koszulMatrixLeft_mul_koszulMatrixRight_add_comm
    koszulMatrixLeft_mul_koszulMatrixRight_add_comm

private def matrixEntryPairLinear (i₁ j₁ i₂ j₂ : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℤ ⊗[ℤ] Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ℤ :=
  _root_.TensorProduct.lift
    { toFun := fun X ↦
        { toFun := fun Y ↦ X i₁ j₁ * Y i₂ j₂
          map_add' := fun Y₁ Y₂ ↦ by simp [mul_add]
          map_smul' := fun r Y ↦ by simp [mul_left_comm] }
      map_add' := fun X₁ X₂ ↦ by ext Y; simp [add_mul]
      map_smul' := fun r X ↦ by ext Y; simp [mul_assoc] }

private theorem matrixEntryPairLinear_tmul (i₁ j₁ i₂ j₂ : Fin 2)
    (X Y : Matrix (Fin 2) (Fin 2) ℤ) :
    matrixEntryPairLinear i₁ j₁ i₂ j₂ (X ⊗ₜ[ℤ] Y) = X i₁ j₁ * Y i₂ j₂ := by
  rfl

/-- The commuting product `(J₁ ⊗ₜ J₁) * (J₂ ⊗ₜ J₂)` in `M₂(ℤ) ⊗[ℤ] M₂(ℤ)` is nonzero, witnessing
non-degenerate Koszul sign cancellation rather than annihilation. -/
theorem koszulMatrixLeft_tmul_mul_koszulMatrixRight_tmul_ne_zero :
    (koszulMatrixLeft ⊗ₜ[ℤ] koszulMatrixLeft) *
      (koszulMatrixRight ⊗ₜ[ℤ] koszulMatrixRight) ≠ 0 := by
  intro h
  have heval := congrArg (matrixEntryPairLinear 0 1 0 1) h
  rw [map_zero, tmul_mul_tmul, matrixEntryPairLinear_tmul] at heval
  revert heval
  simp [Matrix.mul_apply]

/-- Embedding `koszulMatrixLeft` and `koszulMatrixRight` into the left factor alone does not
commute in `M₂(ℤ) ⊗[ℤ] M₂(ℤ)`. -/
theorem not_commute_koszulMatrixLeft_tmul_one_koszulMatrixRight_tmul_one :
    ¬ Commute (koszulMatrixLeft ⊗ₜ[ℤ] (1 : Matrix (Fin 2) (Fin 2) ℤ))
        (koszulMatrixRight ⊗ₜ[ℤ] (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
  intro h
  have heval := congrArg (matrixEntryPairLinear 0 1 0 0) h.eq
  simp only [tmul_mul_tmul, mul_one, matrixEntryPairLinear_tmul] at heval
  revert heval
  simp [Matrix.mul_apply]

/-- Non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℤ`: there exist anticommuting, noncommuting
matrices whose diagonal pure tensors commute with nonzero product while their single-factor
inclusions do not commute. -/
theorem exists_anticommute_not_commute_tmul_commute_matrix_int :
    ∃ J₁ J₂ : Matrix (Fin 2) (Fin 2) ℤ,
      J₁ * J₂ + J₂ * J₁ = 0 ∧
      ¬ Commute J₁ J₂ ∧
      Commute (J₁ ⊗ₜ[ℤ] J₁) (J₂ ⊗ₜ[ℤ] J₂) ∧
      (J₁ ⊗ₜ[ℤ] J₁) * (J₂ ⊗ₜ[ℤ] J₂) ≠ 0 ∧
      ¬ Commute (J₁ ⊗ₜ[ℤ] (1 : Matrix (Fin 2) (Fin 2) ℤ)) (J₂ ⊗ₜ[ℤ] 1) :=
  ⟨koszulMatrixLeft, koszulMatrixRight,
    koszulMatrixLeft_mul_koszulMatrixRight_add_comm,
    not_commute_koszulMatrixLeft_koszulMatrixRight,
    commute_koszulMatrixLeft_tmul_koszulMatrixRight_tmul,
    koszulMatrixLeft_tmul_mul_koszulMatrixRight_tmul_ne_zero,
    not_commute_koszulMatrixLeft_tmul_one_koszulMatrixRight_tmul_one⟩

end MatrixWitnesses

end Algebra.TensorProduct
