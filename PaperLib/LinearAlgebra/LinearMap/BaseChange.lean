module

public import TauCeti.LinearAlgebra.LinearMap.BaseChange

import TauCeti.LinearAlgebra.Contraction
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Submodule

/-!
# Functoriality of Scalar-Extended Hom Spaces, Faithfully Flat Descent, and Morita Submodules

This module bridges and extends `TauCeti.LinearAlgebra.LinearMap.BaseChange`,
`TauCeti.LinearAlgebra.LinearMap.Submodule`, and `TauCeti.LinearAlgebra.Contraction` in three
directions:

1. **Functoriality of scalar-extended Hom spaces and finite-projective endomorphism algebras**:
   composition compatibility and left/right base-change naturality for
   `LinearMap.baseChangeTensorHom R A M N`, forward evaluation of `TauCeti.endValuedTensorEquiv`
   on rank-one maps, and, for finitely generated projective `M`, the `A`-algebra isomorphism
   `LinearMap.baseChangeEndAlgEquiv R A M : A ⊗[R] Module.End R M ≃ₐ[A] Module.End A (A ⊗[R] M)`
   with induced unit and linear-automorphism group isomorphisms.
2. **Flat submodule commutation and faithfully flat descent of linear-map properties**:
   range commutation over commutative semirings, flat kernel commutation, and `@[simp, grind =]`
   faithfully flat descent equivalences for vanishing, equality, injectivity, surjectivity,
   bijectivity, exactness, range inclusion, and kernel inclusion under `LinearMap.baseChange A`.
3. **Morita classification of right and two-sided `End`-invariant submodules of `Hom`**:
   the Galois connection `(Submodule.homEval, Submodule.homInto M)` over any commutative semiring,
   rank-one membership, the finite-projective characterization `U = U.homEval.homInto M`, the
   unimodular order isomorphism `Submodule.homIntoOrderIso`, recovery of
   `Submodule.eq_bot_or_eq_top_of_comp_mem` over fields, and `[Nontrivial]` witnesses over `ℤ`.

## Main declarations

* `LinearMap.baseChangeTensorHom_one_tmul`, `LinearMap.baseChangeTensorHom_one_tmul_id`,
  `LinearMap.baseChangeTensorHom_tmul_comp_tmul`,
  `LinearMap.baseChangeTensorHom_one_tmul_comp_one_tmul`,
  `LinearMap.baseChange_comp_baseChangeTensorHom`,
  `LinearMap.baseChangeTensorHom_comp_baseChange`,
  `LinearMap.baseChange_comp_baseChangeTensorHom_comp_baseChange`,
  `LinearMap.baseChangeEndAlgHom`: functoriality, two-sided base-change naturality, and
  endomorphism `A`-algebra homomorphism for `LinearMap.baseChangeTensorHom`.
* `TauCeti.endValuedTensorEquiv_smulRight_smulRight`: forward evaluation of
  `TauCeti.endValuedTensorEquiv` on rank-one endomorphism-valued maps.
* `LinearMap.baseChangeEndAlgEquiv`, `LinearMap.baseChangeEndAlgEquiv_def`,
  `LinearMap.baseChangeEndAlgEquiv_tmul`, `LinearMap.baseChangeEndAlgEquiv_one_tmul`,
  `LinearMap.baseChangeEndAlgEquiv_symm_baseChange`, `LinearMap.baseChangeEndUnitsEquiv`,
  `LinearMap.baseChangeEndLinearEquivEquiv`: finite-projective endomorphism `A`-algebra
  isomorphism and induced unit/automorphism group isomorphisms.
* `Submodule.baseChange_range`, `Submodule.baseChange_ker`,
  `LinearMap.ker_baseChange_eq_baseChange_ker`: commutation of scalar extension with ranges and
  flat kernels.
* `LinearMap.baseChange_eq_zero_iff`, `LinearMap.baseChange_eq_iff`,
  `LinearMap.injective_baseChange_iff`, `LinearMap.surjective_baseChange_iff`,
  `LinearMap.bijective_baseChange_iff`, `LinearMap.exact_baseChange_iff`,
  `LinearMap.range_baseChange_le_iff`, `LinearMap.ker_baseChange_le_iff`: faithfully flat descent
  equivalences for linear maps.
* `Submodule.homInto`, `Submodule.homEval`, `Submodule.homEval_gc`,
  `Submodule.smulRight_mem_of_right_invariant`, `Submodule.right_invariant_iff_eq_homInto_homEval`,
  `Submodule.homEval_homInto_eq_of_exists_dual_eq_one`, `Submodule.homIntoOrderIso`,
  `Submodule.map_homEval_le_of_left_invariant`, `Submodule.map_homEval_le_of_bimodule_invariant`,
  `Submodule.eq_bot_or_eq_top_of_map_end_le`, `Submodule.eq_bot_or_eq_top_of_comp_mem_via_homEval`,
  `Submodule.span_two_homInto_int_proper_bimodule_invariant`: Morita classification of right and
  two-sided `End`-invariant submodules of `M →ₗ[R] N` and non-vacuity witnesses.
-/

public section

open scoped TensorProduct

namespace LinearMap

/-! ### Functoriality of `baseChangeTensorHom` and finite-projective endomorphism algebras -/

section BaseChangeTensorHom

variable {R A M N P : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]

/-- Extending the pure tensor `1 ⊗ₜ f` via `LinearMap.baseChangeTensorHom` yields the
base-changed linear map `f.baseChange A`. -/
@[simp 1100, grind =]
theorem baseChangeTensorHom_one_tmul (f : M →ₗ[R] N) :
    baseChangeTensorHom R A M N (1 ⊗ₜ[R] f) = f.baseChange A := by simp [baseChangeTensorHom_tmul]

/-- Extending the pure tensor `1 ⊗ₜ LinearMap.id` via `LinearMap.baseChangeTensorHom` yields the
identity `A`-linear map on `A ⊗[R] M`. -/
@[simp 1200, grind =]
theorem baseChangeTensorHom_one_tmul_id :
    baseChangeTensorHom R A M M (1 ⊗ₜ[R] (LinearMap.id : M →ₗ[R] M)) = LinearMap.id := by simp

/-- Composition compatibility of `LinearMap.baseChangeTensorHom` on pure tensors: scalar factors
multiply in the commutative `R`-algebra `A` while the underlying `R`-linear maps compose. -/
theorem baseChangeTensorHom_tmul_comp_tmul (b a : A) (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    baseChangeTensorHom R A N P (b ⊗ₜ[R] g) ∘ₗ baseChangeTensorHom R A M N (a ⊗ₜ[R] f) =
      baseChangeTensorHom R A M P ((b * a) ⊗ₜ[R] (g ∘ₗ f)) := by
  ext m
  simp [mul_smul]

/-- Pure tensors with unit scalar factors compose functorially under
`LinearMap.baseChangeTensorHom`. -/
theorem baseChangeTensorHom_one_tmul_comp_one_tmul (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    baseChangeTensorHom R A N P (1 ⊗ₜ[R] g) ∘ₗ baseChangeTensorHom R A M N (1 ⊗ₜ[R] f) =
      baseChangeTensorHom R A M P (1 ⊗ₜ[R] (g ∘ₗ f)) := by
  simpa using baseChangeTensorHom_tmul_comp_tmul (A := A) 1 1 g f

/-- Left naturality of `LinearMap.baseChangeTensorHom`: postcomposing with `h.baseChange A`
corresponds to applying `(LinearMap.llcomp R M N P h).lTensor A` before
`LinearMap.baseChangeTensorHom`. -/
theorem baseChange_comp_baseChangeTensorHom (h : N →ₗ[R] P) (z : A ⊗[R] (M →ₗ[R] N)) :
    h.baseChange A ∘ₗ baseChangeTensorHom R A M N z =
      baseChangeTensorHom R A M P ((LinearMap.llcomp R M N P h).lTensor A z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a f =>
    ext m; simp
  | add x y hx hy => simp [comp_add, hx, hy]

/-- Right naturality of `LinearMap.baseChangeTensorHom`: precomposing with `k.baseChange A`
corresponds to applying `(LinearMap.lcomp R P k).lTensor A` before
`LinearMap.baseChangeTensorHom`. -/
theorem baseChangeTensorHom_comp_baseChange (k : M →ₗ[R] N) (z : A ⊗[R] (N →ₗ[R] P)) :
    baseChangeTensorHom R A N P z ∘ₗ k.baseChange A =
      baseChangeTensorHom R A M P ((LinearMap.lcomp R P k).lTensor A z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a g =>
    ext m; simp
  | add x y hx hy => simp [add_comp, hx, hy]

/-- Two-sided naturality of `LinearMap.baseChangeTensorHom`: postcomposing with `v.baseChange A`
and precomposing with `u.baseChange A` corresponds to applying
`((LinearMap.llcomp R M' N N' v).comp (LinearMap.lcomp R N u)).lTensor A` before
`LinearMap.baseChangeTensorHom`. -/
theorem baseChange_comp_baseChangeTensorHom_comp_baseChange {M' N' : Type*}
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (u : M' →ₗ[R] M) (v : N →ₗ[R] N') (z : A ⊗[R] (M →ₗ[R] N)) :
    v.baseChange A ∘ₗ baseChangeTensorHom R A M N z ∘ₗ u.baseChange A =
      baseChangeTensorHom R A M' N'
        (((LinearMap.llcomp R M' N N' v).comp (LinearMap.lcomp R N u)).lTensor A z) := by
  rw [← comp_assoc, baseChange_comp_baseChangeTensorHom, baseChangeTensorHom_comp_baseChange,
    ← LinearMap.lTensor_comp_apply]
  rfl

variable (R A M) in
/-- For any `R`-module `M` and commutative `R`-algebra `A`, scalar extension of endomorphisms
`LinearMap.baseChangeTensorHom R A M M` upgrades to an `A`-algebra homomorphism
`A ⊗[R] Module.End R M →ₐ[A] Module.End A (A ⊗[R] M)`. -/
noncomputable def baseChangeEndAlgHom :
    A ⊗[R] Module.End R M →ₐ[A] Module.End A (A ⊗[R] M) :=
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct (baseChangeTensorHom R A M M)
    (fun a₁ a₂ b₁ b₂ ↦ by
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← baseChangeTensorHom_tmul_comp_tmul])
    (by rw [Module.End.one_eq_id, Module.End.one_eq_id, baseChangeTensorHom_one_tmul_id])

/-- Explicit `toLinearMap` characterization of `LinearMap.baseChangeEndAlgHom`. -/
theorem baseChangeEndAlgHom_def :
    (baseChangeEndAlgHom R A M).toLinearMap = baseChangeTensorHom R A M M := by
  rw [baseChangeEndAlgHom]
  rfl

/-- Evaluating `LinearMap.baseChangeEndAlgHom` on an element of `A ⊗[R] Module.End R M` agrees with
`LinearMap.baseChangeTensorHom R A M M`. -/
@[grind =]
theorem baseChangeEndAlgHom_apply (z : A ⊗[R] Module.End R M) :
    baseChangeEndAlgHom R A M z = baseChangeTensorHom R A M M z := by
  rw [baseChangeEndAlgHom]
  rfl

/-- On a pure tensor `a ⊗ₜ f`, `LinearMap.baseChangeEndAlgHom` evaluates to `a • f.baseChange A`. -/
@[simp, grind =]
theorem baseChangeEndAlgHom_tmul (a : A) (f : Module.End R M) :
    baseChangeEndAlgHom R A M (a ⊗ₜ[R] f) = a • f.baseChange A :=
  baseChangeTensorHom_tmul a f

/-- On a pure tensor `1 ⊗ₜ f`, `LinearMap.baseChangeEndAlgHom` evaluates to `f.baseChange A`. -/
@[simp 1100, grind =]
theorem baseChangeEndAlgHom_one_tmul (f : Module.End R M) :
    baseChangeEndAlgHom R A M (1 ⊗ₜ[R] f) = f.baseChange A :=
  baseChangeTensorHom_one_tmul f

end BaseChangeTensorHom

section BaseChangeEndAlgEquiv

variable (R A M : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module.Finite R M] [Module.Projective R M]

/-- For a finitely generated projective `R`-module `M` and a commutative `R`-algebra `A`, scalar
extension upgrades `LinearMap.baseChangeTensorHomEquiv` to an `A`-algebra isomorphism
`A ⊗[R] Module.End R M ≃ₐ[A] Module.End A (A ⊗[R] M)`. -/
noncomputable def baseChangeEndAlgEquiv :
    A ⊗[R] Module.End R M ≃ₐ[A] Module.End A (A ⊗[R] M) :=
  AlgEquiv.ofLinearEquiv (baseChangeTensorHomEquiv (R := R) (A := A) (M := M) (N := M))
    (fun x y ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul b g =>
        induction y using TensorProduct.inductionOn with
        | tmul a f =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, baseChangeTensorHomEquiv_apply,
            baseChangeTensorHomEquiv_apply, baseChangeTensorHomEquiv_apply,
            Module.End.mul_eq_comp, Module.End.mul_eq_comp, baseChangeTensorHom_tmul_comp_tmul]
        | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂])

variable {R A M}

/-- Explicit characterization of `LinearMap.baseChangeEndAlgEquiv` via its underlying `A`-linear
equivalence `LinearMap.baseChangeTensorHomEquiv`. -/
theorem baseChangeEndAlgEquiv_def :
    (baseChangeEndAlgEquiv R A M).toLinearEquiv =
      baseChangeTensorHomEquiv (R := R) (A := A) (M := M) (N := M) := by
  ext z; rfl

/-- Evaluating `LinearMap.baseChangeEndAlgEquiv` on an element of `A ⊗[R] Module.End R M` agrees
with `LinearMap.baseChangeTensorHom R A M M`. -/
theorem baseChangeEndAlgEquiv_apply (z : A ⊗[R] Module.End R M) :
    baseChangeEndAlgEquiv R A M z = baseChangeTensorHom R A M M z := by
  change baseChangeTensorHomEquiv (R := R) (A := A) (M := M) (N := M) z = _
  exact baseChangeTensorHomEquiv_apply z

/-- The underlying `A`-algebra homomorphism of `LinearMap.baseChangeEndAlgEquiv` agrees with
`LinearMap.baseChangeEndAlgHom R A M`. -/
@[simp]
theorem toAlgHom_baseChangeEndAlgEquiv :
    (baseChangeEndAlgEquiv R A M).toAlgHom = baseChangeEndAlgHom R A M := by
  apply AlgHom.ext
  intro z
  change baseChangeEndAlgEquiv R A M z = baseChangeEndAlgHom R A M z
  rw [baseChangeEndAlgEquiv_apply, baseChangeEndAlgHom_apply]

/-- On a pure tensor `a ⊗ₜ f`, `LinearMap.baseChangeEndAlgEquiv` acts as `a • f.baseChange A`. -/
@[simp, grind =]
theorem baseChangeEndAlgEquiv_tmul (a : A) (f : Module.End R M) :
    baseChangeEndAlgEquiv R A M (a ⊗ₜ[R] f) = a • f.baseChange A := by
  rw [baseChangeEndAlgEquiv_apply, baseChangeTensorHom_tmul]

/-- On a pure tensor `1 ⊗ₜ f`, `LinearMap.baseChangeEndAlgEquiv` evaluates to `f.baseChange A`. -/
@[simp 1100, grind =]
theorem baseChangeEndAlgEquiv_one_tmul (f : Module.End R M) :
    baseChangeEndAlgEquiv R A M (1 ⊗ₜ[R] f) = f.baseChange A := by
  rw [baseChangeEndAlgEquiv_tmul, one_smul]

/-- The inverse of `LinearMap.baseChangeEndAlgEquiv` sends a base-changed endomorphism
`f.baseChange A` to `1 ⊗ₜ f`. -/
@[simp, grind =]
theorem baseChangeEndAlgEquiv_symm_baseChange (f : Module.End R M) :
    (baseChangeEndAlgEquiv R A M).symm (f.baseChange A) = 1 ⊗ₜ[R] f := by
  apply (baseChangeEndAlgEquiv R A M).injective
  simp

variable (R A M) in
/-- Scalar extension of endomorphisms of a finitely generated projective `R`-module induces a
multiplicative group isomorphism `(A ⊗[R] Module.End R M)ˣ ≃* (Module.End A (A ⊗[R] M))ˣ` on
units. -/
noncomputable def baseChangeEndUnitsEquiv :
    (A ⊗[R] Module.End R M)ˣ ≃* (Module.End A (A ⊗[R] M))ˣ :=
  Units.mapEquiv (baseChangeEndAlgEquiv R A M).toMulEquiv

/-- Explicit definition of `LinearMap.baseChangeEndUnitsEquiv` via `Units.mapEquiv` applied to
`LinearMap.baseChangeEndAlgEquiv`. -/
theorem baseChangeEndUnitsEquiv_def :
    baseChangeEndUnitsEquiv R A M = Units.mapEquiv (baseChangeEndAlgEquiv R A M).toMulEquiv := by
  rw [baseChangeEndUnitsEquiv]

/-- Coercing `LinearMap.baseChangeEndUnitsEquiv R A M u` to an endomorphism of `A ⊗[R] M`
agrees with applying `LinearMap.baseChangeEndAlgEquiv R A M` to `u`. -/
@[simp, grind =]
theorem coe_baseChangeEndUnitsEquiv (u : (A ⊗[R] Module.End R M)ˣ) :
    (baseChangeEndUnitsEquiv R A M u : Module.End A (A ⊗[R] M)) =
      baseChangeEndAlgEquiv R A M (u : A ⊗[R] Module.End R M) := by
  simp [baseChangeEndUnitsEquiv]

/-- Coercing `(LinearMap.baseChangeEndUnitsEquiv R A M).symm u` to `A ⊗[R] Module.End R M` agrees
with applying `(LinearMap.baseChangeEndAlgEquiv R A M).symm` to `u`. -/
@[simp, grind =]
theorem coe_baseChangeEndUnitsEquiv_symm (u : (Module.End A (A ⊗[R] M))ˣ) :
    ((baseChangeEndUnitsEquiv R A M).symm u : A ⊗[R] Module.End R M) =
      (baseChangeEndAlgEquiv R A M).symm (u : Module.End A (A ⊗[R] M)) := by
  simp [baseChangeEndUnitsEquiv]

variable (R A M) in
/-- Scalar extension of endomorphisms of a finitely generated projective `R`-module identifies the
unit group `(A ⊗[R] Module.End R M)ˣ` with the group `A ⊗[R] M ≃ₗ[A] A ⊗[R] M` of `A`-linear
automorphisms of `A ⊗[R] M`. -/
noncomputable def baseChangeEndLinearEquivEquiv :
    (A ⊗[R] Module.End R M)ˣ ≃* (A ⊗[R] M ≃ₗ[A] A ⊗[R] M) :=
  (baseChangeEndUnitsEquiv R A M).trans
    (GeneralLinearGroup.generalLinearEquiv A (A ⊗[R] M))

/-- Explicit definition of `LinearMap.baseChangeEndLinearEquivEquiv` as the composition of
`LinearMap.baseChangeEndUnitsEquiv` with `LinearMap.GeneralLinearGroup.generalLinearEquiv`. -/
theorem baseChangeEndLinearEquivEquiv_def :
    baseChangeEndLinearEquivEquiv R A M =
      (baseChangeEndUnitsEquiv R A M).trans
        (GeneralLinearGroup.generalLinearEquiv A (A ⊗[R] M)) := by
  rw [baseChangeEndLinearEquivEquiv]

/-- Underlying `A`-linear endomorphism of `LinearMap.baseChangeEndLinearEquivEquiv R A M u`. -/
@[simp, grind =]
theorem toLinearMap_baseChangeEndLinearEquivEquiv (u : (A ⊗[R] Module.End R M)ˣ) :
    (baseChangeEndLinearEquivEquiv R A M u : Module.End A (A ⊗[R] M)) =
      baseChangeEndAlgEquiv R A M (u : A ⊗[R] Module.End R M) := by
  simp [baseChangeEndLinearEquivEquiv]

/-- Applying `(LinearMap.baseChangeEndLinearEquivEquiv R A M).symm` to the scalar extension
`e.baseChange R A M M` of an `R`-linear automorphism `e : M ≃ₗ[R] M` yields `1 ⊗ₜ e.toLinearMap`. -/
@[simp, grind =]
theorem baseChangeEndLinearEquivEquiv_symm_baseChange (e : M ≃ₗ[R] M) :
    ((baseChangeEndLinearEquivEquiv R A M).symm (e.baseChange R A M M) :
        A ⊗[R] Module.End R M) =
      1 ⊗ₜ[R] e.toLinearMap := by
  apply (baseChangeEndAlgEquiv R A M).injective
  rw [← toLinearMap_baseChangeEndLinearEquivEquiv, MulEquiv.apply_symm_apply,
    baseChangeEndAlgEquiv_one_tmul]
  rfl

end BaseChangeEndAlgEquiv

end LinearMap

namespace TauCeti

section EndValuedTensor

variable {R A V E : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [Module.Finite R V] [Module.Projective R V]
  [AddCommMonoid E] [Module A E] [Module.Finite A E] [Module.Projective A E]
  [Module R E] [IsScalarTower R A E]

/-- Forward evaluation of `TauCeti.endValuedTensorEquiv` on a rank-one `R`-linear map taking
values in rank-one `A`-linear endomorphisms: `φ.smulRight (ψ.smulRight e)` corresponds to the pure
tensor `(Module.Dual.baseChange A φ) ⊗ₜ (ψ ⊗ₜ e)`. -/
@[simp, grind =]
theorem endValuedTensorEquiv_smulRight_smulRight
    (φ : Module.Dual R V) (ψ : Module.Dual A E) (e : E) :
    endValuedTensorEquiv R A V E (φ.smulRight (ψ.smulRight e)) =
      (Module.Dual.baseChange A φ) ⊗ₜ[A] (ψ ⊗ₜ[A] e) := by
  apply (endValuedTensorEquiv R A V E).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext v x
  simp only [LinearMap.smulRight_apply, LinearMap.smul_apply,
    endValuedTensorEquiv_symm_tmul_apply_apply, Module.Dual.baseChange_apply_tmul]
  rw [smul_assoc, one_smul]

end EndValuedTensor

end TauCeti

/-! ### Flat submodule commutation and faithfully flat descent of linear-map properties -/

namespace Submodule

section RangeCommSemiring

variable {R A M N : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Scalar extension of submodules commutes with taking the range of a linear map:
`(LinearMap.range f).baseChange A = LinearMap.range (f.baseChange A)`. -/
theorem baseChange_range (f : M →ₗ[R] N) :
    (LinearMap.range f).baseChange A = LinearMap.range (f.baseChange A) :=
  (LinearMap.range_baseChange f).symm

end RangeCommSemiring

section KerFlat

variable {R A M N : Type*} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Flat R A]

/-- Over a flat coefficient algebra `A`, scalar extension of submodules commutes with taking the
kernel of a linear map: `(LinearMap.ker f).baseChange A = LinearMap.ker (f.baseChange A)`. -/
@[simp, grind =]
theorem baseChange_ker (f : M →ₗ[R] N) :
    (LinearMap.ker f).baseChange A = LinearMap.ker (f.baseChange A) :=
  (f.ker_baseChange_of_flat A).symm

end KerFlat

end Submodule

namespace LinearMap

section RangeAndKerBaseChange

/-- Over a flat coefficient algebra `A`, the kernel of a scalar-extended linear map equals the
scalar extension of its kernel:
`LinearMap.ker (f.baseChange A) = (LinearMap.ker f).baseChange A`. -/
theorem ker_baseChange_eq_baseChange_ker {R A M N : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Flat R A]
    (f : M →ₗ[R] N) :
    LinearMap.ker (f.baseChange A) = (LinearMap.ker f).baseChange A :=
  f.ker_baseChange_of_flat A

end RangeAndKerBaseChange

section FaithfullyFlatDescent

variable {R A M N P M' : Type*} [CommRing R] [Ring A] [Algebra R A] [Module.FaithfullyFlat R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup M'] [Module R M']

/-- Over a faithfully flat `R`-algebra `A`, `f.baseChange A = 0` if and only if `f = 0`. -/
@[simp, grind =]
theorem baseChange_eq_zero_iff (f : M →ₗ[R] N) :
    f.baseChange A = 0 ↔ f = 0 :=
  ⟨fun h ↦ baseChange_injective (by simpa using h), fun h ↦ by simp [h]⟩

/-- Over a faithfully flat `R`-algebra `A`, scalar extension `LinearMap.baseChange A` reflects and
preserves equality of linear maps (without flatness hypotheses on the target module `N`). -/
@[simp, grind =]
theorem baseChange_eq_iff {f₁ f₂ : M →ₗ[R] N} :
    f₁.baseChange A = f₂.baseChange A ↔ f₁ = f₂ :=
  (baseChange_injective (R := R) (A := A)).eq_iff

/-- Over a faithfully flat `R`-algebra `A`, `f.baseChange A` is injective if and only if `f` is
injective. -/
@[simp, grind =]
theorem injective_baseChange_iff (f : M →ₗ[R] N) :
    Function.Injective (f.baseChange A) ↔ Function.Injective f := by
  rw [baseChange_eq_lTensor, Module.FaithfullyFlat.lTensor_injective_iff_injective]

/-- Over a faithfully flat `R`-algebra `A`, `f.baseChange A` is surjective if and only if `f` is
surjective. -/
@[simp, grind =]
theorem surjective_baseChange_iff (f : M →ₗ[R] N) :
    Function.Surjective (f.baseChange A) ↔ Function.Surjective f := by
  rw [baseChange_eq_lTensor, Module.FaithfullyFlat.lTensor_surjective_iff_surjective]

/-- Over a faithfully flat `R`-algebra `A`, `f.baseChange A` is bijective if and only if `f` is
bijective. -/
@[simp, grind =]
theorem bijective_baseChange_iff (f : M →ₗ[R] N) :
    Function.Bijective (f.baseChange A) ↔ Function.Bijective f := by
  rw [baseChange_eq_lTensor, Module.FaithfullyFlat.lTensor_bijective_iff_bijective]

/-- Over a faithfully flat `R`-algebra `A`, `(f.baseChange A, g.baseChange A)` is exact if and
only if `(f, g)` is exact. -/
@[simp, grind =]
theorem exact_baseChange_iff (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    Function.Exact (f.baseChange A) (g.baseChange A) ↔ Function.Exact f g := by
  rw [baseChange_eq_lTensor, baseChange_eq_lTensor,
    Module.FaithfullyFlat.lTensor_exact_iff_exact]

/-- Over a faithfully flat `R`-algebra `A`, range inclusion between scalar-extended linear maps is
equivalent to range inclusion over `R`. -/
@[simp, grind =]
theorem range_baseChange_le_iff (f : M →ₗ[R] N) (f' : M' →ₗ[R] N) :
    LinearMap.range (f.baseChange A) ≤ LinearMap.range (f'.baseChange A) ↔
      LinearMap.range f ≤ LinearMap.range f' := by
  rw [range_baseChange, range_baseChange, Submodule.baseChange_le_iff]

/-- Over a faithfully flat `R`-algebra `A`, kernel inclusion between scalar-extended linear maps
is equivalent to kernel inclusion over `R`. -/
@[simp, grind =]
theorem ker_baseChange_le_iff (f : M →ₗ[R] N) (h : M →ₗ[R] P) :
    LinearMap.ker (f.baseChange A) ≤ LinearMap.ker (h.baseChange A) ↔
      LinearMap.ker f ≤ LinearMap.ker h := by
  rw [← Submodule.baseChange_ker, ← Submodule.baseChange_ker, Submodule.baseChange_le_iff]

end FaithfullyFlatDescent

section FaithfullyFlatWitness

open Polynomial

/-- Non-vacuity witness for faithfully flat base change along `ℤ → ℤ[X]`: doubling on `ℤ` is
injective and non-surjective both before and after scalar extension to `ℤ[X] ⊗[ℤ] ℤ`. -/
theorem exists_faithfullyFlat_baseChange_witness_int_poly :
    ∃ f : ℤ →ₗ[ℤ] ℤ,
      Function.Injective f ∧ ¬ Function.Surjective f ∧
      Function.Injective (f.baseChange ℤ[X]) ∧ ¬ Function.Surjective (f.baseChange ℤ[X]) := by
  let f : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
  have hinj : Function.Injective f := fun x y h ↦ by
    have h' : (2 : ℤ) * x = (2 : ℤ) * y := by simpa [f] using h
    omega
  have hnsurj : ¬ Function.Surjective f := fun h ↦ by
    obtain ⟨x, hx⟩ := h 1
    have hx' : (2 : ℤ) * x = 1 := by simpa [f] using hx
    omega
  exact ⟨f, hinj, hnsurj, (injective_baseChange_iff (A := ℤ[X]) f).mpr hinj,
    (surjective_baseChange_iff (A := ℤ[X]) f).not.mpr hnsurj⟩

end FaithfullyFlatWitness

end LinearMap

/-! ### Morita classification of right and two-sided `End`-invariant submodules of `Hom` -/

namespace Submodule

section HomIntoDef

variable {R N : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]

/-- For an `R`-submodule `W` of `N`, `W.homInto M` is the `R`-submodule of linear maps
`f : M →ₗ[R] N` whose range is contained in `W`. -/
def homInto (M : Type*) [AddCommMonoid M] [Module R M] (W : Submodule R N) :
    Submodule R (M →ₗ[R] N) where
  carrier := {f : M →ₗ[R] N | LinearMap.range f ≤ W}
  add_mem' {f g} hf hg := (LinearMap.range_add_le f g).trans (sup_le hf hg)
  zero_mem' := by simp
  smul_mem' r {f} hf := by
    rintro _ ⟨m, rfl⟩
    exact W.smul_mem r (hf (LinearMap.mem_range_self f m))

end HomIntoDef

section HomIntoEval

variable {R M N P : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]

/-- Explicit carrier description of `Submodule.homInto`. -/
theorem homInto_def (W : Submodule R N) :
    W.homInto M =
      { carrier := {f : M →ₗ[R] N | LinearMap.range f ≤ W}
        add_mem' := fun {f g} hf hg ↦ (LinearMap.range_add_le f g).trans (sup_le hf hg)
        zero_mem' := by simp
        smul_mem' := fun r {f} hf ↦ by
          rintro _ ⟨m, rfl⟩
          exact W.smul_mem r (hf (LinearMap.mem_range_self f m)) } := by
  rw [homInto]

/-- Membership characterization for `Submodule.homInto`: `f ∈ W.homInto M` if and only if
`LinearMap.range f ≤ W`. -/
@[simp, grind =]
theorem mem_homInto_iff {W : Submodule R N} {f : M →ₗ[R] N} :
    f ∈ W.homInto M ↔ LinearMap.range f ≤ W :=
  Iff.rfl

/-- Pointwise membership characterization for `Submodule.homInto`: `f ∈ W.homInto M` if and only
if `f m ∈ W` for every `m : M`. -/
theorem mem_homInto_iff_forall {W : Submodule R N} {f : M →ₗ[R] N} :
    f ∈ W.homInto M ↔ ∀ m : M, f m ∈ W :=
  ⟨fun h m ↦ h (LinearMap.mem_range_self f m),
    fun h _ ⟨m, hm⟩ ↦ hm ▸ h m⟩

/-- The only linear map taking values in `⊥ : Submodule R N` is `0`. -/
@[simp, grind =]
theorem homInto_bot : (⊥ : Submodule R N).homInto M = ⊥ := by
  ext f
  rw [mem_homInto_iff, le_bot_iff, LinearMap.range_eq_bot, mem_bot]

/-- Every linear map `M →ₗ[R] N` takes values in `⊤ : Submodule R N`. -/
@[simp, grind =]
theorem homInto_top : (⊤ : Submodule R N).homInto M = ⊤ := by ext f; simp

/-- `Submodule.homInto M` preserves binary infima of submodules. -/
@[simp, grind =]
theorem homInto_inf (W₁ W₂ : Submodule R N) :
    (W₁ ⊓ W₂).homInto M = W₁.homInto M ⊓ W₂.homInto M := by ext f; simp

/-- `Submodule.homInto M` preserves arbitrary infima `sInf` of sets of submodules. -/
@[simp, grind =]
theorem homInto_sInf (S : Set (Submodule R N)) :
    (sInf S).homInto M = sInf ((Submodule.homInto M) '' S) := by ext f; simp

/-- `Submodule.homInto M` preserves indexed infima `iInf` of submodules. -/
@[simp, grind =]
theorem homInto_iInf {ι : Sort*} (W : ι → Submodule R N) :
    (⨅ i, W i).homInto M = ⨅ i, (W i).homInto M := by ext f; simp

/-- `Submodule.homInto M` is monotone with respect to submodule inclusion on `N`. -/
@[gcongr]
theorem homInto_mono {W₁ W₂ : Submodule R N} (h : W₁ ≤ W₂) :
    W₁.homInto M ≤ W₂.homInto M :=
  fun _ hf ↦ hf.trans h

/-- Precomposing a linear map in `W.homInto M` with any `R`-linear map `b : P →ₗ[R] M` lands in
`W.homInto P`. -/
theorem comp_mem_homInto {W : Submodule R N} {f : M →ₗ[R] N} (hf : f ∈ W.homInto M)
    (b : P →ₗ[R] M) : f ∘ₗ b ∈ W.homInto P :=
  mem_homInto_iff.mpr ((LinearMap.range_comp_le_range b f).trans hf)

/-- Every submodule of the form `W.homInto M` is right `Module.End R M`-invariant. -/
theorem end_comp_mem_homInto {W : Submodule R N} {f : M →ₗ[R] N} (hf : f ∈ W.homInto M)
    (b : Module.End R M) : f ∘ₗ b ∈ W.homInto M :=
  comp_mem_homInto hf b

/-- For an `R`-submodule `U` of `M →ₗ[R] N`, `U.homEval` is the `R`-submodule of `N` generated by
the ranges of all linear maps belonging to `U`. -/
def homEval (U : Submodule R (M →ₗ[R] N)) : Submodule R N :=
  ⨆ f ∈ U, LinearMap.range f

/-- Explicit supremum formula for `Submodule.homEval`. -/
theorem homEval_def (U : Submodule R (M →ₗ[R] N)) :
    U.homEval = ⨆ f ∈ U, LinearMap.range f := by
  rw [homEval]

/-- If `f ∈ U`, then `LinearMap.range f ≤ U.homEval`. -/
theorem range_le_homEval {U : Submodule R (M →ₗ[R] N)} {f : M →ₗ[R] N} (hf : f ∈ U) :
    LinearMap.range f ≤ U.homEval :=
  le_biSup (fun g : M →ₗ[R] N ↦ LinearMap.range g) hf

/-- If `f ∈ U`, then `f m ∈ U.homEval` for every `m : M`. -/
theorem apply_mem_homEval {U : Submodule R (M →ₗ[R] N)} {f : M →ₗ[R] N} (hf : f ∈ U) (m : M) :
    f m ∈ U.homEval :=
  range_le_homEval hf (LinearMap.mem_range_self f m)

/-- Evaluating the zero submodule of `M →ₗ[R] N` yields `⊥ : Submodule R N`. -/
@[simp, grind =]
theorem homEval_bot : (⊥ : Submodule R (M →ₗ[R] N)).homEval = ⊥ := by simp [homEval_def]

/-- Evaluating the cyclic submodule spanned by a single linear map `f` recovers
`LinearMap.range f`. -/
@[simp, grind =]
theorem homEval_span_singleton (f : M →ₗ[R] N) :
    (Submodule.span R {f}).homEval = LinearMap.range f := by
  refine le_antisymm ?_ (range_le_homEval (Submodule.mem_span_singleton_self f))
  rw [homEval_def, iSup₂_le_iff]
  rintro g hg _ ⟨m, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hg
  exact Submodule.smul_mem _ r (LinearMap.mem_range_self f m)

/-- `Submodule.homEval` is monotone with respect to submodule inclusion on `M →ₗ[R] N`. -/
@[gcongr]
theorem homEval_mono {U₁ U₂ : Submodule R (M →ₗ[R] N)} (h : U₁ ≤ U₂) :
    U₁.homEval ≤ U₂.homEval :=
  biSup_mono h

/-- `Submodule.homEval` and `Submodule.homInto M` form a Galois connection between
`Submodule R (M →ₗ[R] N)` and `Submodule R N`. -/
theorem homEval_gc :
    GaloisConnection (Submodule.homEval (R := R) (M := M) (N := N)) (Submodule.homInto M) := by
  intro U W
  simp only [homEval_def, iSup_le_iff]
  exact ⟨fun h f hf ↦ h f hf, fun h f hf ↦ h hf⟩

/-- Adjunction equivalence `U.homEval ≤ W ↔ U ≤ W.homInto M`. -/
theorem homEval_le_iff {U : Submodule R (M →ₗ[R] N)} {W : Submodule R N} :
    U.homEval ≤ W ↔ U ≤ W.homInto M :=
  homEval_gc U W

/-- Unit inequality of the `(homEval, homInto)` Galois connection: `U ≤ U.homEval.homInto M`. -/
theorem le_homInto_homEval (U : Submodule R (M →ₗ[R] N)) :
    U ≤ U.homEval.homInto M :=
  homEval_gc.le_u_l U

/-- Counit inequality of the `(homEval, homInto)` Galois connection: `(W.homInto M).homEval ≤ W`. -/
theorem homEval_homInto_le (W : Submodule R N) :
    (W.homInto M).homEval ≤ W :=
  homEval_gc.l_u_le W

/-- `Submodule.homEval` preserves binary suprema of submodules. -/
@[simp, grind =]
theorem homEval_sup (U₁ U₂ : Submodule R (M →ₗ[R] N)) :
    (U₁ ⊔ U₂).homEval = U₁.homEval ⊔ U₂.homEval :=
  homEval_gc.l_sup

/-- **Rank-one membership in right `End`-invariant Hom submodules.** If `U` is right
`Module.End R M`-invariant, then for every `w ∈ U.homEval` and every linear functional
`φ : Module.Dual R M`, the rank-one map `φ.smulRight w` belongs to `U`. -/
theorem smulRight_mem_of_right_invariant {U : Submodule R (M →ₗ[R] N)}
    (hright : ∀ (b : Module.End R M) ⦃f⦄, f ∈ U → f ∘ₗ b ∈ U)
    {w : N} (hw : w ∈ U.homEval) (φ : Module.Dual R M) :
    φ.smulRight w ∈ U := by
  let S : Submodule R N :=
    { carrier := {y : N | ∀ ψ : Module.Dual R M, ψ.smulRight y ∈ U}
      add_mem' := fun {y₁ y₂} hy₁ hy₂ ψ ↦ by
        have hsum : ψ.smulRight (y₁ + y₂) = ψ.smulRight y₁ + ψ.smulRight y₂ := by
          ext m; simp [smul_add]
        exact hsum ▸ U.add_mem (hy₁ ψ) (hy₂ ψ)
      zero_mem' := fun ψ ↦ by
        have hzero : ψ.smulRight (0 : N) = 0 := by ext m; simp
        exact hzero ▸ U.zero_mem
      smul_mem' := fun r {y} hy ψ ↦ by
        have hsmul : ψ.smulRight (r • y) = r • ψ.smulRight y := by
          ext m; exact smul_comm (ψ m) r y
        exact hsmul ▸ U.smul_mem r (hy ψ) }
  have hle : U.homEval ≤ S := by
    rw [homEval_le_iff]
    intro f hf
    rw [mem_homInto_iff_forall]
    intro m ψ
    have hcomp : f ∘ₗ ψ.smulRight m = ψ.smulRight (f m) := by ext x; simp
    exact hcomp ▸ hright (ψ.smulRight m) hf
  exact hle hw φ

/-- If `U : Submodule R (M →ₗ[R] N)` is left `Module.End R N`-invariant, then `U.homEval` is
`Module.End R N`-invariant (`∀ a : Module.End R N, U.homEval.map a ≤ U.homEval`). -/
theorem map_homEval_le_of_left_invariant {U : Submodule R (M →ₗ[R] N)}
    (hleft : ∀ (a : Module.End R N) ⦃f⦄, f ∈ U → a ∘ₗ f ∈ U)
    (a : Module.End R N) :
    U.homEval.map a ≤ U.homEval := by
  rw [map_le_iff_le_comap, homEval_le_iff]
  intro f hf
  rw [mem_homInto_iff_forall]
  intro m
  exact apply_mem_homEval (hleft a hf) m

section FiniteProjective

variable [Module.Finite R M] [Module.Projective R M]

/-- **Morita characterization of right `End`-invariant submodules of `Hom`.** When `M` is a
finitely generated projective `R`-module, an `R`-submodule `U` of `M →ₗ[R] N` is right
`Module.End R M`-invariant if and only if `U = U.homEval.homInto M`. -/
theorem right_invariant_iff_eq_homInto_homEval (U : Submodule R (M →ₗ[R] N)) :
    (∀ (b : Module.End R M) ⦃f⦄, f ∈ U → f ∘ₗ b ∈ U) ↔ U = U.homEval.homInto M := by
  refine ⟨fun hright ↦ le_antisymm (le_homInto_homEval U) ?_, fun hU b f hf ↦ ?_⟩
  · have hid : ∀ f ∈ U.homEval.homInto M, f ∘ₗ (LinearMap.id : M →ₗ[R] M) ∈ U := by
      refine LinearMap.induction_on_smulRight
        (P := fun g : M →ₗ[R] M ↦ ∀ f ∈ U.homEval.homInto M, f ∘ₗ g ∈ U)
        (LinearMap.id : M →ₗ[R] M)
        (fun φ m f hf ↦ ?_) (fun g₁ g₂ hg₁ hg₂ f hf ↦ ?_)
      · have hcomp : f ∘ₗ φ.smulRight m = φ.smulRight (f m) := by ext x; simp
        exact hcomp.symm ▸
          smulRight_mem_of_right_invariant hright (mem_homInto_iff_forall.mp hf m) φ
      · rw [LinearMap.comp_add]
        exact U.add_mem (hg₁ f hf) (hg₂ f hf)
    intro f hf
    simpa using hid f hf
  · rw [hU] at hf ⊢
    exact end_comp_mem_homInto hf b

/-- If `M` is finitely generated projective over `R` and `U : Submodule R (M →ₗ[R] N)` is both
left `Module.End R N`-invariant and right `Module.End R M`-invariant, then `U = U.homEval.homInto M`
and `U.homEval` is `Module.End R N`-invariant. -/
theorem map_homEval_le_of_bimodule_invariant {U : Submodule R (M →ₗ[R] N)}
    (hleft : ∀ (a : Module.End R N) ⦃f⦄, f ∈ U → a ∘ₗ f ∈ U)
    (hright : ∀ (b : Module.End R M) ⦃f⦄, f ∈ U → f ∘ₗ b ∈ U) :
    U = U.homEval.homInto M ∧ ∀ a : Module.End R N, U.homEval.map a ≤ U.homEval :=
  ⟨(right_invariant_iff_eq_homInto_homEval U).mp hright,
    map_homEval_le_of_left_invariant hleft⟩

end FiniteProjective

/-- If `M` admits a unimodular pair `(φ, m₀)` with `φ m₀ = 1`, then `(W.homInto M).homEval = W`
for every `R`-submodule `W` of `N`. -/
theorem homEval_homInto_eq_of_exists_dual_eq_one
    (hM : ∃ (φ : Module.Dual R M) (m₀ : M), φ m₀ = 1) (W : Submodule R N) :
    (W.homInto M).homEval = W := by
  refine le_antisymm (homEval_homInto_le W) ?_
  obtain ⟨φ, m₀, hφ⟩ := hM
  intro w hw
  have hmem : φ.smulRight w ∈ W.homInto M := by
    rw [mem_homInto_iff_forall]
    intro m
    exact W.smul_mem (φ m) hw
  have happ := apply_mem_homEval hmem m₀
  simpa [hφ] using happ

/-- If `M` admits a unimodular pair `(φ, m₀)` with `φ m₀ = 1`, then `(⊤ : Submodule R (M →ₗ[R] N))`
evaluates to `⊤ : Submodule R N`. -/
theorem homEval_top_of_exists_dual_eq_one
    (hM : ∃ (φ : Module.Dual R M) (m₀ : M), φ m₀ = 1) :
    (⊤ : Submodule R (M →ₗ[R] N)).homEval = ⊤ := by
  simpa only [homInto_top] using homEval_homInto_eq_of_exists_dual_eq_one hM (⊤ : Submodule R N)

/-- **Morita lattice isomorphism for right `End`-invariant Hom submodules.** When `M` is finitely
generated projective over `R` and admits a unimodular pair `(φ, m₀)` with `φ m₀ = 1`,
`Submodule.homInto M` and `Submodule.homEval` form an order isomorphism between `Submodule R N`
and the subtype of right `Module.End R M`-invariant `R`-submodules of `M →ₗ[R] N`. -/
def homIntoOrderIso [Module.Finite R M] [Module.Projective R M]
    (hM : ∃ (φ : Module.Dual R M) (m₀ : M), φ m₀ = 1) :
    Submodule R N ≃o
      {U : Submodule R (M →ₗ[R] N) // ∀ (b : Module.End R M) ⦃f⦄, f ∈ U → f ∘ₗ b ∈ U} where
  toFun W := ⟨W.homInto M, fun b _ hf ↦ end_comp_mem_homInto hf b⟩
  invFun U := U.val.homEval
  left_inv W := homEval_homInto_eq_of_exists_dual_eq_one hM W
  right_inv U := Subtype.ext ((right_invariant_iff_eq_homInto_homEval U.val).mp U.property).symm
  map_rel_iff' {W₁ W₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ homInto_mono h⟩
    rw [← homEval_homInto_eq_of_exists_dual_eq_one hM W₁,
      ← homEval_homInto_eq_of_exists_dual_eq_one hM W₂]
    exact homEval_mono h

/-- Explicit forward action of `Submodule.homIntoOrderIso`. -/
theorem homIntoOrderIso_def [Module.Finite R M] [Module.Projective R M]
    (hM : ∃ (φ : Module.Dual R M) (m₀ : M), φ m₀ = 1) (W : Submodule R N) :
    homIntoOrderIso (N := N) hM W = ⟨W.homInto M, fun b _ hf ↦ end_comp_mem_homInto hf b⟩ := by
  rw [homIntoOrderIso]
  rfl

/-- Forward evaluation of `Submodule.homIntoOrderIso` returns the underlying submodule
`W.homInto M`. -/
@[simp, grind =]
theorem homIntoOrderIso_apply_coe [Module.Finite R M] [Module.Projective R M]
    (hM : ∃ (φ : Module.Dual R M) (m₀ : M), φ m₀ = 1) (W : Submodule R N) :
    (homIntoOrderIso (N := N) hM W : Submodule R (M →ₗ[R] N)) = W.homInto M := by
  simp [homIntoOrderIso]

/-- Inverse evaluation of `Submodule.homIntoOrderIso` returns `U.1.homEval`. -/
@[simp, grind =]
theorem homIntoOrderIso_symm_apply [Module.Finite R M] [Module.Projective R M]
    (hM : ∃ (φ : Module.Dual R M) (m₀ : M), φ m₀ = 1)
    (U : {U : Submodule R (M →ₗ[R] N) // ∀ (b : Module.End R M) ⦃f⦄, f ∈ U → f ∘ₗ b ∈ U}) :
    (homIntoOrderIso (N := N) hM).symm U = U.val.homEval := by
  simp [homIntoOrderIso]

end HomIntoEval

section FieldAndWitnesses

/-- Over a field `k`, every `Module.End k N`-invariant subspace of an arbitrary (possibly
infinite-dimensional) `k`-vector space `N` is either `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top_of_map_end_le {k N : Type*} [Field k] [AddCommGroup N] [Module k N]
    (S : Submodule k N) (hS : ∀ a : Module.End k N, S.map a ≤ S) :
    S = ⊥ ∨ S = ⊤ := by
  refine or_iff_not_imp_left.mpr fun hne ↦ ?_
  obtain ⟨w₀, hw₀, hw₀_ne⟩ := S.ne_bot_iff.mp hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hw₀_ne
  refine S.eq_top_iff'.mpr fun w ↦ ?_
  have hmem : (φ.smulRight w) w₀ ∈ S := hS (φ.smulRight w) (mem_map_of_mem hw₀)
  simpa [hφ] using hmem

/-- Recovering `Submodule.eq_bot_or_eq_top_of_comp_mem` from the commutative-semiring Morita
classification `Submodule.map_homEval_le_of_bimodule_invariant` and
`Submodule.eq_bot_or_eq_top_of_map_end_le`: when `M` is finite-dimensional over a field `k` and
`N` is any `k`-vector space, every `(Module.End k N, Module.End k M)`-invariant subspace `U` of
`M →ₗ[k] N` satisfies `U = U.homEval.homInto M` with `U.homEval ∈ {⊥, ⊤}`, hence `U = ⊥` or
`U = ⊤`. -/
theorem eq_bot_or_eq_top_of_comp_mem_via_homEval {k M N : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [FiniteDimensional k M]
    (U : Submodule k (M →ₗ[k] N))
    (hleft : ∀ (a : Module.End k N) ⦃f⦄, f ∈ U → a ∘ₗ f ∈ U)
    (hright : ∀ (b : Module.End k M) ⦃f⦄, f ∈ U → f ∘ₗ b ∈ U) :
    U = ⊥ ∨ U = ⊤ := by
  obtain ⟨hU, hEval⟩ := map_homEval_le_of_bimodule_invariant hleft hright
  rcases eq_bot_or_eq_top_of_map_end_le U.homEval hEval with hbot | htop
  · exact Or.inl (by rw [hU, hbot, homInto_bot])
  · exact Or.inr (by rw [hU, htop, homInto_top])

/-- Concrete `[Nontrivial]` witness over `ℤ` (`M = N = ℤ`): `(Ideal.span {(2 : ℤ)}).homInto ℤ` is
a proper nonzero `(Module.End ℤ ℤ, Module.End ℤ ℤ)`-invariant submodule of `ℤ →ₗ[ℤ] ℤ`
(`≠ ⊥` and `≠ ⊤`), demonstrating that `Submodule.eq_bot_or_eq_top_of_comp_mem` fails when the
ground ring has proper nonzero ideals. -/
theorem span_two_homInto_int_proper_bimodule_invariant :
    let U : Submodule ℤ (ℤ →ₗ[ℤ] ℤ) := (Ideal.span {(2 : ℤ)}).homInto ℤ
    (∀ (a : Module.End ℤ ℤ) ⦃f⦄, f ∈ U → a ∘ₗ f ∈ U) ∧
      (∀ (b : Module.End ℤ ℤ) ⦃f⦄, f ∈ U → f ∘ₗ b ∈ U) ∧
      U ≠ ⊥ ∧ U ≠ ⊤ := by
  dsimp only
  refine ⟨fun a f hf ↦ ?_, fun b f hf ↦ end_comp_mem_homInto hf b, ?_, ?_⟩
  · rw [mem_homInto_iff_forall] at hf ⊢
    intro m
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (hf m)
    have hfm : f m = k • (2 : ℤ) := by rw [hk, smul_eq_mul, mul_comm]
    have ha2 : a 2 = 2 * a 1 := by
      simpa [two_mul] using map_add a 1 1
    rw [LinearMap.comp_apply, hfm, map_smul, Ideal.mem_span_singleton]
    exact ⟨k * a 1, by rw [smul_eq_mul, ha2]; ring⟩
  · intro hbot
    have hmem : (2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ) ∈ (Ideal.span {(2 : ℤ)}).homInto ℤ := by
      rw [mem_homInto_iff_forall]
      intro m
      simp [Ideal.mem_span_singleton]
    rw [hbot, mem_bot] at hmem
    have hval := DFunLike.congr_fun hmem 1
    simp at hval
  · intro htop
    have hid : (LinearMap.id : ℤ →ₗ[ℤ] ℤ) ∈ (Ideal.span {(2 : ℤ)}).homInto ℤ := by
      rw [htop]
      exact mem_top
    have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := mem_homInto_iff_forall.mp hid 1
    rw [Ideal.mem_span_singleton] at h1
    omega

/-- Concrete negative witness on `ℤ × ℤ`: the cyclic `ℤ`-submodule of `(ℤ × ℤ) →ₗ[ℤ] ℤ` spanned by
`LinearMap.fst ℤ ℤ ℤ` is not right `Module.End ℤ (ℤ × ℤ)`-invariant, and strictly sits inside
`U.homEval.homInto (ℤ × ℤ)`. -/
theorem exists_non_right_invariant_submodule_int_prod :
    ∃ U : Submodule ℤ ((ℤ × ℤ) →ₗ[ℤ] ℤ),
      ¬ (∀ (b : Module.End ℤ (ℤ × ℤ)) ⦃f⦄, f ∈ U → f ∘ₗ b ∈ U) ∧
      U ≠ U.homEval.homInto (ℤ × ℤ) := by
  let U : Submodule ℤ ((ℤ × ℤ) →ₗ[ℤ] ℤ) := Submodule.span ℤ {LinearMap.fst ℤ ℤ ℤ}
  have hnot : ¬ (∀ (b : Module.End ℤ (ℤ × ℤ)) ⦃f⦄, f ∈ U → f ∘ₗ b ∈ U) := fun hright ↦ by
    have hswap := hright (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap
      (Submodule.mem_span_singleton_self (LinearMap.fst ℤ ℤ ℤ))
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hswap
    have hval := DFunLike.congr_fun hr (0, 1)
    simp at hval
  exact ⟨U, hnot, mt (right_invariant_iff_eq_homInto_homEval U).mpr hnot⟩

end FieldAndWitnesses

end Submodule
