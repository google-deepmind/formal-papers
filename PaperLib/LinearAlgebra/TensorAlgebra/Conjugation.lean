module

public import TauCeti.LinearAlgebra.TensorAlgebra.Projection

import Mathlib.Data.Matrix.Basic

/-!
# Functoriality, Word Reversal, Grade Involution, and Antipode of the Tensor Algebra

Given a commutative semiring `R` and `R`-modules `M` and `N`, this module develops the functorial
algebra homomorphisms and equivalences on `TensorAlgebra R M` together with its canonical word
reversal, grade involution, and signed word-reversal antipode, bridging each operation to pure
tensor words `TensorAlgebra.tprod` and to `TauCeti`'s homogeneous projections
`TensorAlgebra.tensorPowerProjection`:

1. **Functorial `map` and `mapEquiv`**: any `R`-linear map `f : M →ₗ[R] N` lifts via
   `TensorAlgebra.map f` to an `R`-algebra homomorphism `TensorAlgebra R M →ₐ[R] TensorAlgebra R N`
   respecting `ι`, `tprod`, identity, composition, `algebraMapInv`, and `tensorPowerProjection`;
   any `R`-linear equivalence `e : M ≃ₗ[R] N` lifts to `TensorAlgebra.mapEquiv e`.
2. **Unsigned word reversal**: over any commutative semiring `R`, `TensorAlgebra.reverseOp` and
   `TensorAlgebra.reverseOpEquiv` identify `TensorAlgebra R M` with its opposite algebra
   `(TensorAlgebra R M)ᵐᵒᵖ`, inducing the involutive `R`-linear antiautomorphism
   `TensorAlgebra.reverse` (`TensorAlgebra.reverseEquiv`) that reverses generator lists and
   reindexes `tensorPowerProjection n` by `Fin.revPerm`.
3. **Grade involution**: over any commutative ring `R`, `TensorAlgebra.involute`
   (`TensorAlgebra.involuteEquiv`) is the involutive `R`-algebra automorphism negating `ι R m`,
   acting on degree-`n` words and `tensorPowerProjection n` by `(-1 : R) ^ n`, and commuting with
   `reverse` and `map`.
4. **Signed word-reversal antipode**: over any commutative ring `R`, `TensorAlgebra.antipodeOp`,
   `TensorAlgebra.antipodeOpEquiv`, `TensorAlgebra.antipode`, and `TensorAlgebra.antipodeEquiv`
   define the involutive `R`-linear antiautomorphism sending `ι R m` to `-ι R m`, factoring as
   `reverse ∘ involute = involute ∘ reverse`, and acting on `tensorPowerProjection n` by signed
   `Fin.revPerm` reindexing.
5. **Concrete nontriviality witnesses**: over `ℤ` on `M = (Fin 2 → ℤ)`, explicit degree-`1` and
   degree-`2` tensor words witness `reverse x ≠ x`, `involute x ≠ x`, and `antipode x ≠ x`.

## Main declarations

- `TensorAlgebra.map`, `TensorAlgebra.mapEquiv`: functorial algebra homomorphism and equivalence
  on tensor algebras, with `TensorAlgebra.tensorPowerProjection_comp_map` and
  `TensorAlgebra.tensorPowerProjection_map`.
- `TensorAlgebra.reverseOp`, `TensorAlgebra.reverseOpEquiv`, `TensorAlgebra.reverse`,
  `TensorAlgebra.reverseEquiv`: unsigned word-reversal opposite-algebra isomorphism and linear
  antiautomorphism, with `TensorAlgebra.reverse_tprod` and
  `TensorAlgebra.tensorPowerProjection_reverse`.
- `TensorAlgebra.involute`, `TensorAlgebra.involuteEquiv`: grade involution algebra automorphism,
  with `TensorAlgebra.involute_tprod`, `TensorAlgebra.reverse_involute`, and
  `TensorAlgebra.tensorPowerProjection_involute`.
- `TensorAlgebra.antipodeOp`, `TensorAlgebra.antipodeOpEquiv`, `TensorAlgebra.antipode`,
  `TensorAlgebra.antipodeEquiv`: signed word-reversal antipode, with
  `TensorAlgebra.antipode_eq_reverse_comp_involute`,
  `TensorAlgebra.antipode_eq_involute_comp_reverse`, `TensorAlgebra.antipode_tprod`, and
  `TensorAlgebra.tensorPowerProjection_antipode`.
- `TensorAlgebra.exists_reverse_ne_self_int`, `TensorAlgebra.exists_involute_ne_self_int`,
  `TensorAlgebra.exists_antipode_ne_self_int`: concrete nontriviality witnesses on
  `TensorAlgebra ℤ (Fin 2 → ℤ)`.
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace TensorAlgebra

/-! ### Internal pure-tensor extensionality helper -/

section TprodExt

variable {R M E : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid E] [Module R E]

private theorem linearMap_ext_tprod {F G : TensorAlgebra R M →ₗ[R] E}
    (h : ∀ (n : ℕ) (m : Fin n → M), F (tprod R M n m) = G (tprod R M n m)) : F = G := by
  ext x
  rw [← ofDirectSum_toDirectSum x]
  generalize toDirectSum x = y
  induction y using DirectSum.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | of d z =>
    induction z using PiTensorProduct.induction_on with
    | add u v hu hv => simp only [map_add, hu, hv]
    | smul_tprod r m =>
      rw [DirectSum.of_smul, map_smul, map_smul, map_smul, ofDirectSum_of_tprod, h]

end TprodExt

/-! ### 1. Functorial `map` and `mapEquiv` -/

section Map

section TwoModules

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The `R`-algebra homomorphism `TensorAlgebra R M →ₐ[R] TensorAlgebra R N` induced by an
`R`-linear map `f : M →ₗ[R] N`. -/
def map (f : M →ₗ[R] N) : TensorAlgebra R M →ₐ[R] TensorAlgebra R N :=
  lift R ((ι R).comp f)

/-- Definitional unfolding of `TensorAlgebra.map f` as `TensorAlgebra.lift R ((ι R).comp f)`. -/
theorem map_def (f : M →ₗ[R] N) : map f = lift R ((ι R).comp f) :=
  rfl

/-- Precomposing `TensorAlgebra.map f` with `ι R` yields `(ι R).comp f`. -/
@[simp]
theorem map_comp_ι (f : M →ₗ[R] N) : (map f).toLinearMap.comp (ι R) = (ι R).comp f :=
  ι_comp_lift _

/-- `TensorAlgebra.map f` sends every generator `ι R m` to `ι R (f m)`. -/
@[simp, grind =]
theorem map_apply_ι (f : M →ₗ[R] N) (m : M) : map f (ι R m) = ι R (f m) :=
  lift_ι_apply _ m

/-- `TensorAlgebra.map f` acts factorwise on pure tensor words `tprod R M n m`. -/
@[simp↓, grind =]
theorem map_apply_tprod {n : ℕ} (f : M →ₗ[R] N) (m : Fin n → M) :
    map f (tprod R M n m) = tprod R N n (f ∘ m) := by
  rw [tprod_apply, tprod_apply, map_list_prod]
  simp only [List.map_ofFn, Function.comp_def, map_apply_ι]

/-- Composing `TensorAlgebra.map f` with the multilinear map `tprod R M n` applies `f` to every
factor. -/
@[simp]
theorem map_comp_tprod {n : ℕ} (f : M →ₗ[R] N) :
    (map f).toLinearMap.compMultilinearMap (tprod R M n) =
      (tprod R N n).compLinearMap fun _ ↦ f := by
  ext m
  exact map_apply_tprod f m

/-- The augmentation counit `TensorAlgebra.algebraMapInv` is invariant under precomposition with
`TensorAlgebra.map f`. -/
@[simp]
theorem algebraMapInv_comp_map (f : M →ₗ[R] N) :
    algebraMapInv.comp (map f) = (algebraMapInv : TensorAlgebra R M →ₐ[R] R) := by
  ext m
  simp [algebraMapInv]

/-- `TensorAlgebra.map f` preserves the augmentation counit `TensorAlgebra.algebraMapInv` on
elements. -/
@[simp]
theorem algebraMapInv_map (f : M →ₗ[R] N) (x : TensorAlgebra R M) :
    algebraMapInv (map f x) = algebraMapInv x :=
  AlgHom.congr_fun (algebraMapInv_comp_map f) x

/-- The image of `LinearMap.range (ι R)` under `TensorAlgebra.map f` equals the image of
`LinearMap.range f` under `ι R`. -/
@[simp]
theorem ι_range_map_map (f : M →ₗ[R] N) :
    (LinearMap.range (ι R (M := M))).map (map f).toLinearMap =
      (LinearMap.range f).map (ι R) := by
  rw [← LinearMap.range_comp, map_comp_ι, LinearMap.range_comp]

/-- The degree-`d` tensor-power projection intertwines `TensorAlgebra.map f` with the `d`-fold
tensor-power map `PiTensorProduct.map (fun _ ↦ f)`. -/
theorem tensorPowerProjection_comp_map (d : ℕ) (f : M →ₗ[R] N) :
    tensorPowerProjection (R := R) d ∘ₗ (map f).toLinearMap =
      (PiTensorProduct.map fun _ : Fin d ↦ f) ∘ₗ tensorPowerProjection d :=
  tensorPowerProjection_comp_lift d f

/-- Evaluating `tensorPowerProjection d` on `map f x` applies `f` to every tensor factor. -/
@[simp]
theorem tensorPowerProjection_map (d : ℕ) (f : M →ₗ[R] N) (x : TensorAlgebra R M) :
    tensorPowerProjection d (map f x) =
      PiTensorProduct.map (fun _ : Fin d ↦ f) (tensorPowerProjection d x) :=
  LinearMap.congr_fun (tensorPowerProjection_comp_map d f) x

end TwoModules

section OneModule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- `TensorAlgebra.map` sends the identity linear map to the identity algebra homomorphism. -/
@[simp]
theorem map_id : map (LinearMap.id : M →ₗ[R] M) = AlgHom.id R (TensorAlgebra R M) := by
  ext m
  simp

end OneModule

section ThreeModules

variable {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- `TensorAlgebra.map` is covariant with respect to composition of linear maps. -/
@[simp]
theorem map_comp_map (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    (map g).comp (map f) = map (g.comp f) := by
  ext m
  simp

/-- Applying `TensorAlgebra.map g` after `TensorAlgebra.map f` equals `TensorAlgebra.map (g ∘ₗ f)`
on elements. -/
theorem map_map (f : M →ₗ[R] N) (g : N →ₗ[R] P) (x : TensorAlgebra R M) :
    map g (map f x) = map (g.comp f) x :=
  AlgHom.congr_fun (map_comp_map f g) x

end ThreeModules

section MapEquiv

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The `R`-algebra equivalence `TensorAlgebra R M ≃ₐ[R] TensorAlgebra R N` induced by an
`R`-linear equivalence `e : M ≃ₗ[R] N`. -/
def mapEquiv (e : M ≃ₗ[R] N) : TensorAlgebra R M ≃ₐ[R] TensorAlgebra R N :=
  AlgEquiv.ofAlgHom (map e.toLinearMap) (map e.symm.toLinearMap)
    ((map_comp_map _ _).trans <| by simp)
    ((map_comp_map _ _).trans <| by simp)

/-- Definitional unfolding of `TensorAlgebra.mapEquiv e` as an `AlgEquiv.ofAlgHom` built from
`map e.toLinearMap` and `map e.symm.toLinearMap`. -/
theorem mapEquiv_def (e : M ≃ₗ[R] N) :
    mapEquiv e = AlgEquiv.ofAlgHom (map e.toLinearMap) (map e.symm.toLinearMap)
      ((map_comp_map _ _).trans <| by simp)
      ((map_comp_map _ _).trans <| by simp) :=
  rfl

/-- Applying `TensorAlgebra.mapEquiv e` to `x` equals `TensorAlgebra.map e.toLinearMap x`. -/
@[simp, grind =]
theorem mapEquiv_apply (e : M ≃ₗ[R] N) (x : TensorAlgebra R M) :
    mapEquiv e x = map e.toLinearMap x :=
  rfl

/-- Applying `(TensorAlgebra.mapEquiv e).symm` to `y` equals
`TensorAlgebra.map e.symm.toLinearMap y`. -/
@[simp, grind =]
theorem mapEquiv_symm_apply (e : M ≃ₗ[R] N) (y : TensorAlgebra R N) :
    (mapEquiv e).symm y = map e.symm.toLinearMap y :=
  rfl

/-- Coercing `TensorAlgebra.mapEquiv e` to an `R`-algebra homomorphism yields
`TensorAlgebra.map e.toLinearMap`. -/
@[simp]
theorem mapEquiv_toAlgHom (e : M ≃ₗ[R] N) :
    (mapEquiv e : TensorAlgebra R M →ₐ[R] TensorAlgebra R N) = map e.toLinearMap :=
  rfl

/-- `TensorAlgebra.mapEquiv e` sends every generator `ι R m` to `ι R (e m)`. -/
@[grind =]
theorem mapEquiv_ι (e : M ≃ₗ[R] N) (m : M) :
    mapEquiv e (ι R m) = ι R (e m) :=
  map_apply_ι e.toLinearMap m

end MapEquiv

section MapEquivReflTrans

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- `TensorAlgebra.mapEquiv` sends the identity linear equivalence `LinearEquiv.refl R M` to
`AlgEquiv.refl`. -/
@[simp]
theorem mapEquiv_refl :
    mapEquiv (LinearEquiv.refl R M) = AlgEquiv.refl := by
  ext x
  exact AlgHom.congr_fun map_id x

/-- `TensorAlgebra.mapEquiv` preserves composition of linear equivalences. -/
theorem mapEquiv_trans {N P : Type*} [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext x
  exact (map_map e₁.toLinearMap e₂.toLinearMap x).symm

end MapEquivReflTrans

end Map

/-! ### 2. Unsigned word reversal -/

section Reverse

open MulOpposite

section SingleModule

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Unsigned word reversal on `TensorAlgebra R M` viewed as an `R`-algebra homomorphism into the
opposite algebra `(TensorAlgebra R M)ᵐᵒᵖ`. -/
def reverseOp : TensorAlgebra R M →ₐ[R] (TensorAlgebra R M)ᵐᵒᵖ :=
  lift R ((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ ι R)

/-- Definitional unfolding of `TensorAlgebra.reverseOp` as the lift of
`(MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ ι R`. -/
theorem reverseOp_def :
    (reverseOp : TensorAlgebra R M →ₐ[R] (TensorAlgebra R M)ᵐᵒᵖ) =
      lift R ((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ ι R) :=
  rfl

/-- `TensorAlgebra.reverseOp` sends every generator `ι R m` to `MulOpposite.op (ι R m)`. -/
@[simp, grind =]
theorem reverseOp_ι (m : M) : reverseOp (ι R m) = op (ι R m) :=
  lift_ι_apply _ m

/-- `TensorAlgebra.reverseOp` upgraded to an `R`-algebra isomorphism onto the opposite algebra
`(TensorAlgebra R M)ᵐᵒᵖ`. -/
def reverseOpEquiv : TensorAlgebra R M ≃ₐ[R] (TensorAlgebra R M)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom reverseOp (AlgHom.opComm reverseOp)
    (AlgHom.unop.injective <| hom_ext <| LinearMap.ext fun _ ↦ by simp)
    (hom_ext <| LinearMap.ext fun _ ↦ by simp)

/-- Definitional unfolding of `TensorAlgebra.reverseOpEquiv` as an `AlgEquiv.ofAlgHom` built from
`reverseOp` and `AlgHom.opComm reverseOp`. -/
theorem reverseOpEquiv_def :
    (reverseOpEquiv : TensorAlgebra R M ≃ₐ[R] (TensorAlgebra R M)ᵐᵒᵖ) =
      AlgEquiv.ofAlgHom reverseOp (AlgHom.opComm reverseOp)
        (AlgHom.unop.injective <| hom_ext <| LinearMap.ext fun _ ↦ by simp)
        (hom_ext <| LinearMap.ext fun _ ↦ by simp) :=
  rfl

/-- Applying `TensorAlgebra.reverseOpEquiv` to `x` equals `TensorAlgebra.reverseOp x`. -/
@[simp, grind =]
theorem reverseOpEquiv_apply (x : TensorAlgebra R M) :
    reverseOpEquiv x = reverseOp x :=
  rfl

/-- Applying `AlgEquiv.opComm` to `TensorAlgebra.reverseOpEquiv` yields its inverse
`reverseOpEquiv.symm`. -/
@[simp]
theorem reverseOpEquiv_opComm :
    AlgEquiv.opComm (reverseOpEquiv (R := R) (M := M)) = reverseOpEquiv.symm :=
  rfl

/-- Unsigned word reversal on `TensorAlgebra R M`: the `R`-linear antiautomorphism fixing `ι R m`
and reversing multiplication order. -/
def reverse : TensorAlgebra R M →ₗ[R] TensorAlgebra R M :=
  (MulOpposite.opLinearEquiv R).symm.toLinearMap.comp reverseOp.toLinearMap

/-- Definitional unfolding of `TensorAlgebra.reverse` as
`(MulOpposite.opLinearEquiv R).symm.toLinearMap.comp reverseOp.toLinearMap`. -/
theorem reverse_def :
    (reverse : TensorAlgebra R M →ₗ[R] TensorAlgebra R M) =
      (MulOpposite.opLinearEquiv R).symm.toLinearMap.comp reverseOp.toLinearMap :=
  rfl

/-- Applying `TensorAlgebra.reverseOpEquiv.symm` to `x` equals `TensorAlgebra.reverse x.unop`. -/
@[simp, grind =]
theorem reverseOpEquiv_symm_apply (x : (TensorAlgebra R M)ᵐᵒᵖ) :
    reverseOpEquiv.symm x = reverse x.unop :=
  rfl

/-- Unwrapping `MulOpposite.unop` after `TensorAlgebra.reverseOp` recovers
`TensorAlgebra.reverse`. -/
@[simp]
theorem unop_reverseOp (x : TensorAlgebra R M) : (reverseOp x).unop = reverse x :=
  rfl

/-- Wrapping `TensorAlgebra.reverse x` in `MulOpposite.op` recovers
`TensorAlgebra.reverseOp x`. -/
@[simp]
theorem op_reverse (x : TensorAlgebra R M) : op (reverse x) = reverseOp x :=
  rfl

/-- `TensorAlgebra.reverse` fixes every generator `ι R m`. -/
@[simp, grind =]
theorem reverse_ι (m : M) : reverse (ι R m) = ι R m := by
  simp [reverse]

/-- `TensorAlgebra.reverse` fixes every embedded scalar `algebraMap R (TensorAlgebra R M) r`. -/
@[simp]
theorem reverse_algebraMap (r : R) :
    reverse (algebraMap R (TensorAlgebra R M) r) = algebraMap R (TensorAlgebra R M) r :=
  op_injective (reverseOp.commutes r)

/-- `TensorAlgebra.reverse` fixes the multiplicative identity `1`. -/
@[simp]
theorem reverse_one : reverse (1 : TensorAlgebra R M) = 1 :=
  op_injective (map_one reverseOp)

/-- `TensorAlgebra.reverse` reverses the order of multiplication. -/
@[simp]
theorem reverse_mul (x y : TensorAlgebra R M) :
    reverse (x * y) = reverse y * reverse x :=
  op_injective (map_mul reverseOp x y)

/-- Precomposing the augmentation counit `TensorAlgebra.algebraMapInv` with
`TensorAlgebra.reverse` as `R`-linear maps leaves it unchanged. -/
theorem algebraMapInv_comp_reverse :
    algebraMapInv.toLinearMap.comp (reverse : TensorAlgebra R M →ₗ[R] TensorAlgebra R M) =
      algebraMapInv.toLinearMap := by
  ext x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  induction x using TensorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul a b ha hb => simp only [reverse_mul, map_mul, ha, hb, mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- `TensorAlgebra.reverse` preserves the augmentation counit `TensorAlgebra.algebraMapInv` on
elements. -/
@[simp]
theorem algebraMapInv_reverse (x : TensorAlgebra R M) :
    algebraMapInv (reverse x) = algebraMapInv x :=
  LinearMap.congr_fun algebraMapInv_comp_reverse x

/-- `TensorAlgebra.reverse` is an involution on `TensorAlgebra R M`. -/
theorem reverse_involutive :
    Function.Involutive (reverse : TensorAlgebra R M → TensorAlgebra R M) :=
  reverseOpEquiv.left_inv

/-- Composing `TensorAlgebra.reverse` with itself yields `LinearMap.id`. -/
@[simp]
theorem reverse_comp_reverse :
    (reverse : TensorAlgebra R M →ₗ[R] TensorAlgebra R M).comp reverse = LinearMap.id :=
  LinearMap.ext reverse_involutive

/-- Applying `TensorAlgebra.reverse` twice returns the original element `x`. -/
@[simp]
theorem reverse_reverse (x : TensorAlgebra R M) : reverse (reverse x) = x :=
  reverse_involutive x

/-- `TensorAlgebra.reverse` packaged as an `R`-linear self-equivalence of `TensorAlgebra R M`. -/
def reverseEquiv : TensorAlgebra R M ≃ₗ[R] TensorAlgebra R M :=
  LinearEquiv.ofInvolutive reverse reverse_involutive

/-- Definitional unfolding of `TensorAlgebra.reverseEquiv` as
`LinearEquiv.ofInvolutive reverse reverse_involutive`. -/
theorem reverseEquiv_def :
    (reverseEquiv : TensorAlgebra R M ≃ₗ[R] TensorAlgebra R M) =
      LinearEquiv.ofInvolutive reverse reverse_involutive :=
  rfl

/-- Applying `TensorAlgebra.reverseEquiv` to `x` equals `TensorAlgebra.reverse x`. -/
@[simp, grind =]
theorem reverseEquiv_apply (x : TensorAlgebra R M) :
    reverseEquiv x = reverse x :=
  rfl

/-- Applying `TensorAlgebra.reverseEquiv.symm` to `x` equals `TensorAlgebra.reverse x`. -/
@[simp, grind =]
theorem reverseEquiv_symm_apply (x : TensorAlgebra R M) :
    reverseEquiv.symm x = reverse x :=
  rfl

/-- Reversing the product of a list of generators equals the product of the reversed list. -/
theorem reverse_list_prod_map_ι :
    ∀ l : List M, reverse (l.map (ι R)).prod = (l.reverse.map (ι R)).prod
  | [] => by simp
  | x :: xs => by simp [reverse_list_prod_map_ι xs]

/-- Reversing a pure tensor word `tprod R M n m` reverses its tuple of factors via `Fin.rev`. -/
theorem reverse_tprod (n : ℕ) (m : Fin n → M) :
    reverse (tprod R M n m) = tprod R M n (m ∘ Fin.rev) := by
  have hrev : (List.ofFn m).reverse = List.ofFn (m ∘ Fin.rev) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, Function.comp_apply]
    exact congrArg m (Fin.ext (by simp [Fin.rev]; omega))
  calc
    reverse (tprod R M n m) = reverse ((List.ofFn m).map (ι R)).prod := by
      rw [tprod_apply, List.map_ofFn]; rfl
    _ = ((List.ofFn m).reverse.map (ι R)).prod := reverse_list_prod_map_ι (List.ofFn m)
    _ = tprod R M n (m ∘ Fin.rev) := by
      rw [hrev, List.map_ofFn, tprod_apply]; rfl

/-- Projecting `reverse x` to degree `n` reindexes the degree-`n` component of `x` by
`Fin.revPerm`. -/
theorem tensorPowerProjection_reverse (n : ℕ) (x : TensorAlgebra R M) :
    tensorPowerProjection n (reverse x) =
      PiTensorProduct.reindex R (fun _ ↦ M) Fin.revPerm (tensorPowerProjection n x) := by
  have hext :
      tensorPowerProjection (R := R) (M := M) n ∘ₗ reverse =
        (PiTensorProduct.reindex R (fun _ ↦ M) Fin.revPerm).toLinearMap ∘ₗ
          tensorPowerProjection n := by
    refine linearMap_ext_tprod fun d m ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, reverse_tprod,
      tensorPowerProjection_tprod]
    split_ifs with h
    · subst d
      simp only [TensorPower.cast_refl, LinearEquiv.refl_apply, PiTensorProduct.reindex_tprod,
        Fin.revPerm_symm, Fin.revPerm_apply, Function.comp_def]
    · simp
  exact LinearMap.congr_fun hext x

end SingleModule

section Naturality

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- `TensorAlgebra.reverse` is natural with respect to `TensorAlgebra.map f`. -/
theorem reverse_comp_map (f : M →ₗ[R] N) :
    reverse.comp (map f).toLinearMap = (map f).toLinearMap.comp reverse := by
  ext x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  induction x using TensorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul a b ha hb => simp only [map_mul, reverse_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- `TensorAlgebra.reverse` commutes with `TensorAlgebra.map f` on elements. -/
theorem reverse_map (f : M →ₗ[R] N) (x : TensorAlgebra R M) :
    reverse (map f x) = map f (reverse x) :=
  LinearMap.congr_fun (reverse_comp_map f) x

end Naturality

end Reverse

/-! ### 3. Grade involution -/

section Involute

section SingleModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Grade involution on `TensorAlgebra R M`: the `R`-algebra endomorphism negating every generator
`ι R m`. -/
def involute : TensorAlgebra R M →ₐ[R] TensorAlgebra R M :=
  lift R (-ι R)

/-- Definitional unfolding of `TensorAlgebra.involute` as `TensorAlgebra.lift R (-ι R)`. -/
theorem involute_def :
    (involute : TensorAlgebra R M →ₐ[R] TensorAlgebra R M) = lift R (-ι R) :=
  rfl

/-- `TensorAlgebra.involute` sends every generator `ι R m` to `-ι R m`. -/
@[simp, grind =]
theorem involute_ι (m : M) : involute (ι R m) = -ι R m :=
  lift_ι_apply _ m

/-- Composing `TensorAlgebra.involute` with itself yields `AlgHom.id R (TensorAlgebra R M)`. -/
@[simp]
theorem involute_comp_involute :
    (involute : TensorAlgebra R M →ₐ[R] TensorAlgebra R M).comp involute =
      AlgHom.id R (TensorAlgebra R M) := by
  ext m
  simp

/-- `TensorAlgebra.involute` is an involution on `TensorAlgebra R M`. -/
theorem involute_involutive :
    Function.Involutive (involute : TensorAlgebra R M → TensorAlgebra R M) :=
  AlgHom.congr_fun involute_comp_involute

/-- Applying `TensorAlgebra.involute` twice returns the original element `x`. -/
@[simp]
theorem involute_involute (x : TensorAlgebra R M) : involute (involute x) = x :=
  involute_involutive x

/-- The augmentation counit `TensorAlgebra.algebraMapInv` is invariant under precomposition with
`TensorAlgebra.involute`. -/
@[simp]
theorem algebraMapInv_comp_involute :
    algebraMapInv.comp (involute : TensorAlgebra R M →ₐ[R] TensorAlgebra R M) =
      algebraMapInv := by
  ext m
  simp [algebraMapInv]

/-- `TensorAlgebra.involute` preserves the augmentation counit `TensorAlgebra.algebraMapInv` on
elements. -/
@[simp]
theorem algebraMapInv_involute (x : TensorAlgebra R M) :
    algebraMapInv (involute x) = algebraMapInv x :=
  AlgHom.congr_fun algebraMapInv_comp_involute x

/-- `TensorAlgebra.involute` packaged as an `R`-algebra self-equivalence of
`TensorAlgebra R M`. -/
def involuteEquiv : TensorAlgebra R M ≃ₐ[R] TensorAlgebra R M :=
  AlgEquiv.ofAlgHom involute involute involute_comp_involute involute_comp_involute

/-- Definitional unfolding of `TensorAlgebra.involuteEquiv` via
`AlgEquiv.ofAlgHom involute involute`. -/
theorem involuteEquiv_def :
    (involuteEquiv : TensorAlgebra R M ≃ₐ[R] TensorAlgebra R M) =
      AlgEquiv.ofAlgHom involute involute involute_comp_involute involute_comp_involute :=
  rfl

/-- Applying `TensorAlgebra.involuteEquiv` to `x` equals `TensorAlgebra.involute x`. -/
@[simp, grind =]
theorem involuteEquiv_apply (x : TensorAlgebra R M) :
    involuteEquiv x = involute x :=
  rfl

/-- Applying `TensorAlgebra.involuteEquiv.symm` to `x` equals `TensorAlgebra.involute x`. -/
@[simp, grind =]
theorem involuteEquiv_symm_apply (x : TensorAlgebra R M) :
    involuteEquiv.symm x = involute x :=
  rfl

/-- Applying `involute` to the product of a list `l` of generators scales the product by
`(-1 : R) ^ l.length`. -/
theorem involute_list_prod_map_ι :
    ∀ l : List M, involute (l.map (ι R)).prod = (-1 : R) ^ l.length • (l.map (ι R)).prod
  | [] => by simp
  | x :: xs => by simp [pow_succ, involute_list_prod_map_ι xs]

/-- Applying `involute` to a pure tensor word `tprod R M n m` scales it by `(-1 : R) ^ n`. -/
theorem involute_tprod (n : ℕ) (m : Fin n → M) :
    involute (tprod R M n m) = (-1 : R) ^ n • tprod R M n m := by
  have h := involute_list_prod_map_ι (R := R) (List.ofFn m)
  rw [List.length_ofFn, List.map_ofFn] at h
  exact h

/-- `TensorAlgebra.reverse` and `TensorAlgebra.involute` commute as `R`-linear maps. -/
theorem reverse_comp_involute :
    (reverse : TensorAlgebra R M →ₗ[R] TensorAlgebra R M).comp involute.toLinearMap =
      involute.toLinearMap.comp reverse := by
  ext x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  induction x using TensorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp
  | mul a b ha hb => simp only [map_mul, reverse_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- `TensorAlgebra.reverse` and `TensorAlgebra.involute` commute on elements. -/
theorem reverse_involute (x : TensorAlgebra R M) :
    reverse (involute x) = involute (reverse x) :=
  LinearMap.congr_fun reverse_comp_involute x

/-- Projecting `involute x` to degree `n` multiplies the degree-`n` component of `x` by
`(-1 : R) ^ n`. -/
theorem tensorPowerProjection_involute (n : ℕ) (x : TensorAlgebra R M) :
    tensorPowerProjection n (involute x) = (-1 : R) ^ n • tensorPowerProjection n x := by
  have hext :
      tensorPowerProjection (R := R) (M := M) n ∘ₗ involute.toLinearMap =
        ((-1 : R) ^ n) • tensorPowerProjection n := by
    refine linearMap_ext_tprod fun d m ↦ ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, involute_tprod, map_smul,
      LinearMap.smul_apply, tensorPowerProjection_tprod]
    split_ifs with h
    · subst d
      rfl
    · simp
  exact LinearMap.congr_fun hext x

end SingleModule

section Naturality

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- `TensorAlgebra.involute` is natural with respect to `TensorAlgebra.map f`. -/
theorem involute_comp_map (f : M →ₗ[R] N) :
    involute.comp (map f) = (map f).comp involute := by
  ext m
  simp

/-- `TensorAlgebra.involute` commutes with `TensorAlgebra.map f` on elements. -/
theorem involute_map (f : M →ₗ[R] N) (x : TensorAlgebra R M) :
    involute (map f x) = map f (involute x) :=
  AlgHom.congr_fun (involute_comp_map f) x

end Naturality

end Involute

/-! ### 4. Signed word-reversal antipode -/

section Antipode

open MulOpposite

section SingleModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Signed word-reversal antipode on `TensorAlgebra R M` viewed as an `R`-algebra homomorphism
into `(TensorAlgebra R M)ᵐᵒᵖ` sending `ι R m` to `-op (ι R m)`. -/
def antipodeOp : TensorAlgebra R M →ₐ[R] (TensorAlgebra R M)ᵐᵒᵖ :=
  lift R (-((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ ι R))

/-- Definitional unfolding of `TensorAlgebra.antipodeOp` as the lift of
`-((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ ι R)`. -/
theorem antipodeOp_def :
    (antipodeOp : TensorAlgebra R M →ₐ[R] (TensorAlgebra R M)ᵐᵒᵖ) =
      lift R (-((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ ι R)) :=
  rfl

/-- `TensorAlgebra.antipodeOp` sends every generator `ι R m` to `-MulOpposite.op (ι R m)`. -/
@[simp, grind =]
theorem antipodeOp_ι (m : M) : antipodeOp (ι R m) = -op (ι R m) :=
  lift_ι_apply _ m

/-- `TensorAlgebra.antipodeOp` upgraded to an `R`-algebra isomorphism onto the opposite algebra
`(TensorAlgebra R M)ᵐᵒᵖ`. -/
def antipodeOpEquiv : TensorAlgebra R M ≃ₐ[R] (TensorAlgebra R M)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom antipodeOp (AlgHom.opComm antipodeOp)
    (AlgHom.unop.injective <| hom_ext <| LinearMap.ext fun _ ↦ by simp)
    (hom_ext <| LinearMap.ext fun _ ↦ by simp)

/-- Definitional unfolding of `TensorAlgebra.antipodeOpEquiv` via
`AlgEquiv.ofAlgHom antipodeOp (AlgHom.opComm antipodeOp)`. -/
theorem antipodeOpEquiv_def :
    (antipodeOpEquiv : TensorAlgebra R M ≃ₐ[R] (TensorAlgebra R M)ᵐᵒᵖ) =
      AlgEquiv.ofAlgHom antipodeOp (AlgHom.opComm antipodeOp)
        (AlgHom.unop.injective <| hom_ext <| LinearMap.ext fun _ ↦ by simp)
        (hom_ext <| LinearMap.ext fun _ ↦ by simp) :=
  rfl

/-- Applying `TensorAlgebra.antipodeOpEquiv` to `x` equals `TensorAlgebra.antipodeOp x`. -/
@[simp, grind =]
theorem antipodeOpEquiv_apply (x : TensorAlgebra R M) :
    antipodeOpEquiv x = antipodeOp x :=
  rfl

/-- Applying `AlgEquiv.opComm` to `TensorAlgebra.antipodeOpEquiv` yields its inverse
`antipodeOpEquiv.symm`. -/
@[simp]
theorem antipodeOpEquiv_opComm :
    AlgEquiv.opComm (antipodeOpEquiv (R := R) (M := M)) = antipodeOpEquiv.symm :=
  rfl

/-- The signed word-reversal antipode on `TensorAlgebra R M`: the `R`-linear antiautomorphism
negating every generator `ι R m` and reversing multiplication order. -/
def antipode : TensorAlgebra R M →ₗ[R] TensorAlgebra R M :=
  (MulOpposite.opLinearEquiv R).symm.toLinearMap.comp antipodeOp.toLinearMap

/-- Definitional unfolding of `TensorAlgebra.antipode` as
`(MulOpposite.opLinearEquiv R).symm.toLinearMap.comp antipodeOp.toLinearMap`. -/
theorem antipode_def :
    (antipode : TensorAlgebra R M →ₗ[R] TensorAlgebra R M) =
      (MulOpposite.opLinearEquiv R).symm.toLinearMap.comp antipodeOp.toLinearMap :=
  rfl

/-- Applying `TensorAlgebra.antipodeOpEquiv.symm` to `x` equals
`TensorAlgebra.antipode x.unop`. -/
@[simp, grind =]
theorem antipodeOpEquiv_symm_apply (x : (TensorAlgebra R M)ᵐᵒᵖ) :
    antipodeOpEquiv.symm x = antipode x.unop :=
  rfl

/-- Unwrapping `MulOpposite.unop` after `TensorAlgebra.antipodeOp` recovers
`TensorAlgebra.antipode`. -/
@[simp]
theorem unop_antipodeOp (x : TensorAlgebra R M) : (antipodeOp x).unop = antipode x :=
  rfl

/-- Wrapping `TensorAlgebra.antipode x` in `MulOpposite.op` recovers
`TensorAlgebra.antipodeOp x`. -/
@[simp]
theorem op_antipode (x : TensorAlgebra R M) : op (antipode x) = antipodeOp x :=
  rfl

/-- `TensorAlgebra.antipode` sends every generator `ι R m` to `-ι R m`. -/
@[simp, grind =]
theorem antipode_ι (m : M) : antipode (ι R m) = -ι R m := by
  simp [antipode]

/-- `TensorAlgebra.antipode` fixes every embedded scalar `algebraMap R (TensorAlgebra R M) r`. -/
@[simp]
theorem antipode_algebraMap (r : R) :
    antipode (algebraMap R (TensorAlgebra R M) r) = algebraMap R (TensorAlgebra R M) r :=
  op_injective (antipodeOp.commutes r)

/-- `TensorAlgebra.antipode` fixes the multiplicative identity `1`. -/
@[simp]
theorem antipode_one : antipode (1 : TensorAlgebra R M) = 1 :=
  op_injective (map_one antipodeOp)

/-- `TensorAlgebra.antipode` is an anti-multiplicative linear map. -/
@[simp]
theorem antipode_mul (x y : TensorAlgebra R M) :
    antipode (x * y) = antipode y * antipode x :=
  op_injective (map_mul antipodeOp x y)

/-- Precomposing the augmentation counit `TensorAlgebra.algebraMapInv` with
`TensorAlgebra.antipode` as `R`-linear maps leaves it unchanged. -/
theorem algebraMapInv_comp_antipode :
    algebraMapInv.toLinearMap.comp (antipode : TensorAlgebra R M →ₗ[R] TensorAlgebra R M) =
      algebraMapInv.toLinearMap := by
  ext x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  induction x using TensorAlgebra.induction with
  | algebraMap r => simp
  | ι m => simp [algebraMapInv]
  | mul a b ha hb => simp only [antipode_mul, map_mul, ha, hb, mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- `TensorAlgebra.antipode` preserves the augmentation counit `TensorAlgebra.algebraMapInv` on
elements. -/
@[simp]
theorem algebraMapInv_antipode (x : TensorAlgebra R M) :
    algebraMapInv (antipode x) = algebraMapInv x :=
  LinearMap.congr_fun algebraMapInv_comp_antipode x

/-- `TensorAlgebra.antipode` is an involution on `TensorAlgebra R M`. -/
theorem antipode_involutive :
    Function.Involutive (antipode : TensorAlgebra R M → TensorAlgebra R M) :=
  antipodeOpEquiv.left_inv

/-- Composing `TensorAlgebra.antipode` with itself yields `LinearMap.id`. -/
@[simp]
theorem antipode_comp_antipode :
    (antipode : TensorAlgebra R M →ₗ[R] TensorAlgebra R M).comp antipode = LinearMap.id :=
  LinearMap.ext antipode_involutive

/-- Applying `TensorAlgebra.antipode` twice returns the original element `x`. -/
@[simp]
theorem antipode_antipode (x : TensorAlgebra R M) : antipode (antipode x) = x :=
  antipode_involutive x

/-- `TensorAlgebra.antipode` packaged as an `R`-linear self-equivalence of `TensorAlgebra R M`. -/
def antipodeEquiv : TensorAlgebra R M ≃ₗ[R] TensorAlgebra R M :=
  LinearEquiv.ofInvolutive antipode antipode_involutive

/-- Definitional unfolding of `TensorAlgebra.antipodeEquiv` as
`LinearEquiv.ofInvolutive antipode antipode_involutive`. -/
theorem antipodeEquiv_def :
    (antipodeEquiv : TensorAlgebra R M ≃ₗ[R] TensorAlgebra R M) =
      LinearEquiv.ofInvolutive antipode antipode_involutive :=
  rfl

/-- Applying `TensorAlgebra.antipodeEquiv` to `x` equals `TensorAlgebra.antipode x`. -/
@[simp, grind =]
theorem antipodeEquiv_apply (x : TensorAlgebra R M) :
    antipodeEquiv x = antipode x :=
  rfl

/-- Applying `TensorAlgebra.antipodeEquiv.symm` to `x` equals `TensorAlgebra.antipode x`. -/
@[simp, grind =]
theorem antipodeEquiv_symm_apply (x : TensorAlgebra R M) :
    antipodeEquiv.symm x = antipode x :=
  rfl

/-- `TensorAlgebra.antipode` factors as `reverse` after `involute`. -/
theorem antipode_eq_reverse_comp_involute :
    (antipode : TensorAlgebra R M →ₗ[R] TensorAlgebra R M) = reverse.comp involute.toLinearMap := by
  have hop : (antipodeOp : TensorAlgebra R M →ₐ[R] (TensorAlgebra R M)ᵐᵒᵖ) =
      reverseOp.comp involute := by
    ext m
    simp
  rw [antipode_def, hop, AlgHom.comp_toLinearMap, ← LinearMap.comp_assoc, ← reverse_def]

/-- `TensorAlgebra.antipode` factors as `involute` after `reverse`. -/
theorem antipode_eq_involute_comp_reverse :
    (antipode : TensorAlgebra R M →ₗ[R] TensorAlgebra R M) = involute.toLinearMap.comp reverse :=
  antipode_eq_reverse_comp_involute.trans reverse_comp_involute

/-- On every element `x`, `TensorAlgebra.antipode x` equals `reverse (involute x)`. -/
theorem antipode_apply_eq_reverse_involute (x : TensorAlgebra R M) :
    antipode x = reverse (involute x) :=
  LinearMap.congr_fun antipode_eq_reverse_comp_involute x

/-- Applying `antipode` to the product of a list `l` of generators reverses the list and scales
by `(-1 : R) ^ l.length`. -/
theorem antipode_list_prod_map_ι (l : List M) :
    antipode (l.map (ι R)).prod = (-1 : R) ^ l.length • (l.reverse.map (ι R)).prod := by
  rw [antipode_apply_eq_reverse_involute, involute_list_prod_map_ι, map_smul,
    reverse_list_prod_map_ι]

/-- Applying `antipode` to a pure tensor word `tprod R M n m` reverses the factors via `Fin.rev`
and scales by `(-1 : R) ^ n`. -/
theorem antipode_tprod (n : ℕ) (m : Fin n → M) :
    antipode (tprod R M n m) = (-1 : R) ^ n • tprod R M n (m ∘ Fin.rev) := by
  rw [antipode_apply_eq_reverse_involute, involute_tprod, map_smul, reverse_tprod]

/-- Projecting `antipode x` to degree `n` reindexes the degree-`n` component of `x` by
`Fin.revPerm` and scales it by `(-1 : R) ^ n`. -/
theorem tensorPowerProjection_antipode (n : ℕ) (x : TensorAlgebra R M) :
    tensorPowerProjection n (antipode x) =
      (-1 : R) ^ n • PiTensorProduct.reindex R (fun _ ↦ M) Fin.revPerm
        (tensorPowerProjection n x) := by
  rw [antipode_apply_eq_reverse_involute, tensorPowerProjection_reverse,
    tensorPowerProjection_involute, map_smul]

end SingleModule

section Naturality

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- `TensorAlgebra.antipode` is natural with respect to `TensorAlgebra.map f`. -/
theorem antipode_comp_map (f : M →ₗ[R] N) :
    antipode.comp (map f).toLinearMap = (map f).toLinearMap.comp antipode := by
  rw [antipode_eq_reverse_comp_involute, antipode_eq_reverse_comp_involute, LinearMap.comp_assoc,
    ← AlgHom.comp_toLinearMap, involute_comp_map, AlgHom.comp_toLinearMap,
    ← LinearMap.comp_assoc, reverse_comp_map, LinearMap.comp_assoc]

/-- `TensorAlgebra.antipode` commutes with `TensorAlgebra.map f` on elements. -/
theorem antipode_map (f : M →ₗ[R] N) (x : TensorAlgebra R M) :
    antipode (map f x) = map f (antipode x) :=
  LinearMap.congr_fun (antipode_comp_map f) x

end Naturality

end Antipode

/-! ### 5. Concrete non-vacuity and non-triviality witnesses over `ℤ` -/

section Witnesses

private def upperRowMat : (Fin 2 → ℤ) →ₗ[ℤ] Matrix (Fin 2) (Fin 2) ℤ where
  toFun v := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then v 0 else v 1) else 0
  map_add' u v := by
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' r v := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

private theorem lift_upperRowMat_word_ne :
    let e₀ : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 2 → ℤ := fun i ↦ if i = 1 then 1 else 0
    (ι ℤ e₁ * ι ℤ e₀ : TensorAlgebra ℤ (Fin 2 → ℤ)) ≠ ι ℤ e₀ * ι ℤ e₁ := by
  intro e₀ e₁ h
  have hmat := congrArg (fun z ↦ lift ℤ upperRowMat z 0 1) h
  simp [upperRowMat, Matrix.mul_apply, e₀, e₁] at hmat

/-- Concrete non-triviality witness on `TensorAlgebra ℤ (Fin 2 → ℤ)`: `reverse` is not the
identity map, since it swaps the noncommuting degree-`2` word `ι e₀ * ι e₁` to `ι e₁ * ι e₀`. -/
theorem exists_reverse_ne_self_int :
    ∃ x : TensorAlgebra ℤ (Fin 2 → ℤ), reverse x ≠ x := by
  let e₀ : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℤ := fun i ↦ if i = 1 then 1 else 0
  refine ⟨ι ℤ e₀ * ι ℤ e₁, ?_⟩
  rw [reverse_mul, reverse_ι, reverse_ι]
  exact lift_upperRowMat_word_ne

/-- Concrete non-triviality witness on `TensorAlgebra ℤ (Fin 2 → ℤ)`: `involute` is not the
identity map, since it negates the nonzero generator `ι e₀`. -/
theorem exists_involute_ne_self_int :
    ∃ x : TensorAlgebra ℤ (Fin 2 → ℤ), involute x ≠ x := by
  let e₀ : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
  refine ⟨ι ℤ e₀, fun h ↦ ?_⟩
  rw [involute_ι] at h
  have hv := congrArg (fun z : TensorAlgebra ℤ (Fin 2 → ℤ) ↦ ιInv z 0) h
  rw [map_neg, Pi.neg_apply, ι_leftInverse e₀] at hv
  simp [e₀] at hv

/-- Concrete non-triviality witness on `TensorAlgebra ℤ (Fin 2 → ℤ)`: `antipode` is not the
identity map, witnessed on the noncommuting degree-`2` word `ι e₀ * ι e₁`. -/
theorem exists_antipode_ne_self_int :
    ∃ x : TensorAlgebra ℤ (Fin 2 → ℤ), antipode x ≠ x := by
  let e₀ : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℤ := fun i ↦ if i = 1 then 1 else 0
  refine ⟨ι ℤ e₀ * ι ℤ e₁, ?_⟩
  rw [antipode_mul, antipode_ι, antipode_ι, neg_mul_neg]
  exact lift_upperRowMat_word_ne

end Witnesses

end TensorAlgebra
