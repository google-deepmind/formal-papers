module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Left Pre-Lie Bimodules and Canonical Representations

This module defines left pre-Lie bimodules (`IsLeftPreLieModule`) over arbitrary commutative rings
`R`, establishes their associated Lie algebra homomorphisms (`toLieHom` and `diffLieHom`) into
`Module.End R W`, and constructs the trivial, adjoint, and dual left pre-Lie bimodules
(`isLeftPreLieModule_trivial`, `isLeftPreLieModule_adjoint`, `isLeftPreLieModule_dual`).

## Main declarations

- `LeftPreLieAlgebra.IsLeftPreLieModule`, `LeftPreLieAlgebra.isLeftPreLieModule_def`,
  `LeftPreLieAlgebra.isLeftPreLieModule_iff`: left pre-Lie bimodule axioms for a pair
  `(theta, vartheta)` of linear actions.
- `LeftPreLieAlgebra.IsLeftPreLieModule.toLieHom`,
  `LeftPreLieAlgebra.IsLeftPreLieModule.diffLieHom`: Lie algebra homomorphisms `theta` and
  `theta - vartheta` into `Module.End R W`.
- `LeftPreLieAlgebra.isLeftPreLieModule_trivial`,
  `LeftPreLieAlgebra.instIsLeftPreLieModuleTrivial`,
  `LeftPreLieAlgebra.isLeftPreLieModule_adjoint`,
  `LeftPreLieAlgebra.instIsLeftPreLieModuleAdjoint`, `LeftPreLieAlgebra.thetaDual`,
  `LeftPreLieAlgebra.varthetaDual`, `LeftPreLieAlgebra.isLeftPreLieModule_dual`,
  `LeftPreLieAlgebra.instIsLeftPreLieModuleDual`: trivial, adjoint, and dual left pre-Lie
  bimodules.

## References

* Jun Jiang, Yunhe Sheng, *Representations and cohomologies of relative Rota-Baxter Lie algebras
  and applications*, arXiv:2108.08294 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace LeftPreLieAlgebra

attribute [local instance 50] LeftPreLieRing.instLieAdmissibleRing
  LeftPreLieAlgebra.instLieAdmissibleAlgebra

section LeftPreLieModule

attribute [local instance 200] LieRing.ofAssociativeRing

/-- A pair `(theta, vartheta)` of `R`-linear maps `A →ₗ[R] Module.End R W` makes `W` a left
pre-Lie bimodule over a left pre-Lie `R`-algebra `A` if `theta` is a Lie algebra representation of
the sub-adjacent Lie algebra of `A` and `⁅theta x, vartheta y⁆ = vartheta (x * y) -
vartheta y ∘ₗ vartheta x` for all `x, y : A`. -/
@[ext]
class IsLeftPreLieModule {R A W : Type*} [CommRing R] [LeftPreLieRing A]
    [LeftPreLieAlgebra R A] [AddCommGroup W] [Module R W]
    (theta vartheta : A →ₗ[R] Module.End R W) : Prop where
  /-- `theta` preserves the sub-adjacent Lie bracket `⁅x, y⁆ = x * y - y * x`. -/
  map_lie_theta (x y : A) : theta ⁅x, y⁆ = ⁅theta x, theta y⁆
  /-- Compatibility between `theta` and `vartheta` with respect to the pre-Lie product. -/
  compat (x y : A) : ⁅theta x, vartheta y⁆ = vartheta (x * y) - vartheta y ∘ₗ vartheta x

/-- Definitional characterization of `IsLeftPreLieModule`. -/
theorem isLeftPreLieModule_def {R A W : Type*} [CommRing R] [LeftPreLieRing A]
    [LeftPreLieAlgebra R A] [AddCommGroup W] [Module R W]
    (theta vartheta : A →ₗ[R] Module.End R W) :
    IsLeftPreLieModule theta vartheta ↔
      (∀ x y : A, theta ⁅x, y⁆ = ⁅theta x, theta y⁆) ∧
        (∀ x y : A, ⁅theta x, vartheta y⁆ = vartheta (x * y) - vartheta y ∘ₗ vartheta x) :=
  ⟨fun h ↦ ⟨h.map_lie_theta, h.compat⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Simplification characterization of `IsLeftPreLieModule theta vartheta`. -/
@[grind =]
theorem isLeftPreLieModule_iff {R A W : Type*} [CommRing R] [LeftPreLieRing A]
    [LeftPreLieAlgebra R A] [AddCommGroup W] [Module R W]
    (theta vartheta : A →ₗ[R] Module.End R W) :
    IsLeftPreLieModule theta vartheta ↔
      (∀ x y : A, theta ⁅x, y⁆ = ⁅theta x, theta y⁆) ∧
        (∀ x y : A, ⁅theta x, vartheta y⁆ = vartheta (x * y) - vartheta y ∘ₗ vartheta x) :=
  isLeftPreLieModule_def theta vartheta

section LieHoms

variable {R A W : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]
  [AddCommGroup W] [Module R W]

/-- Left action `theta` of a left pre-Lie module bundled as a Lie algebra homomorphism into
`Module.End R W`. -/
@[expose] def IsLeftPreLieModule.toLieHom (theta vartheta : A →ₗ[R] Module.End R W)
    [h : IsLeftPreLieModule theta vartheta] : A →ₗ⁅R⁆ Module.End R W :=
  { theta with map_lie' := fun {x y} ↦ h.map_lie_theta x y }

/-- Applying `IsLeftPreLieModule.toLieHom` evaluates `theta`. -/
@[simp, grind =]
theorem IsLeftPreLieModule.toLieHom_apply (theta vartheta : A →ₗ[R] Module.End R W)
    [IsLeftPreLieModule theta vartheta] (x : A) :
    IsLeftPreLieModule.toLieHom theta vartheta x = theta x :=
  rfl

/-- Difference action `theta - vartheta` of a left pre-Lie module as a Lie algebra homomorphism
into `Module.End R W`. -/
@[expose] def IsLeftPreLieModule.diffLieHom (theta vartheta : A →ₗ[R] Module.End R W)
    [h : IsLeftPreLieModule theta vartheta] : A →ₗ⁅R⁆ Module.End R W where
  toFun x := theta x - vartheta x
  map_add' x y := by simp only [map_add]; abel
  map_smul' r x := by simp only [map_smul, RingHom.id_apply, smul_sub]
  map_lie' {x y} := by
    have hθ := h.map_lie_theta x y
    have hc₁ := h.compat x y
    have hc₂ := h.compat y x
    have hxy : ⁅x, y⁆ = x * y - y * x := Ring.lie_def x y
    ext w
    simp only [LieRing.of_associative_ring_bracket] at hθ hc₁ hc₂
    have hθw := LinearMap.congr_fun hθ w
    have hc₁w := LinearMap.congr_fun hc₁ w
    have hc₂w := LinearMap.congr_fun hc₂ w
    simp only [LieRing.of_associative_ring_bracket, mul_apply_eq_comp, LinearMap.sub_apply,
      LinearMap.comp_apply, map_sub, hxy] at hθw hc₁w hc₂w ⊢
    grind

/-- Applying `IsLeftPreLieModule.diffLieHom` evaluates `theta x - vartheta x`. -/
@[simp, grind =]
theorem IsLeftPreLieModule.diffLieHom_apply (theta vartheta : A →ₗ[R] Module.End R W)
    [IsLeftPreLieModule theta vartheta] (x : A) :
    IsLeftPreLieModule.diffLieHom theta vartheta x = theta x - vartheta x :=
  rfl

end LieHoms

section Examples

variable {R A W : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]
  [AddCommGroup W] [Module R W]

/-- The zero actions `(0, 0)` equip any `R`-module `W` with a left pre-Lie module structure. -/
theorem isLeftPreLieModule_trivial :
    IsLeftPreLieModule (0 : A →ₗ[R] Module.End R W) (0 : A →ₗ[R] Module.End R W) where
  map_lie_theta _ _ := by simp
  compat _ _ := by simp

/-- Typeclass instance for the trivial left pre-Lie module `(0, 0)`. -/
instance instIsLeftPreLieModuleTrivial :
    IsLeftPreLieModule (0 : A →ₗ[R] Module.End R W) (0 : A →ₗ[R] Module.End R W) :=
  isLeftPreLieModule_trivial

/-- Left and right multiplication `(LinearMap.mul R A, (LinearMap.mul R A).flip)` equip `A` with
its adjoint left pre-Lie bimodule structure. -/
theorem isLeftPreLieModule_adjoint :
    IsLeftPreLieModule (LinearMap.mul R A) (LinearMap.mul R A).flip where
  map_lie_theta x y := by
    ext z
    have h := LeftPreLieRing.assoc_symm x y z
    simp only [associator_apply] at h
    simp only [LinearMap.mul_apply', LieRing.of_associative_ring_bracket, mul_apply_eq_comp,
      LinearMap.sub_apply, Ring.lie_def, sub_mul]
    grind
  compat x y := by
    ext z
    have h := LeftPreLieRing.assoc_symm x z y
    simp only [associator_apply] at h
    simp only [LieRing.of_associative_ring_bracket, mul_apply_eq_comp, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply']
    grind

/-- Typeclass instance for the adjoint left pre-Lie bimodule on `A`. -/
instance instIsLeftPreLieModuleAdjoint :
    IsLeftPreLieModule (LinearMap.mul R A) (LinearMap.mul R A).flip :=
  isLeftPreLieModule_adjoint

/-- Dual left pre-Lie action `x ↦ -(theta x - vartheta x).dualMap` on `Module.Dual R W`. -/
@[expose] def thetaDual (theta vartheta : A →ₗ[R] Module.End R W) :
    A →ₗ[R] Module.End R (Module.Dual R W) where
  toFun x := -(theta x - vartheta x).dualMap
  map_add' x y := by ext f w; simp [sub_eq_add_neg]; abel
  map_smul' r x := by ext f w; simp; ring

/-- Evaluation formula for `thetaDual`. -/
@[simp, grind =]
theorem thetaDual_apply (theta vartheta : A →ₗ[R] Module.End R W) (x : A)
    (f : Module.Dual R W) (w : W) :
    thetaDual theta vartheta x f w = -f ((theta x - vartheta x) w) :=
  rfl

/-- Endomorphism identity `thetaDual theta vartheta x = -(theta x - vartheta x).dualMap`. -/
theorem thetaDual_apply_eq (theta vartheta : A →ₗ[R] Module.End R W) (x : A) :
    thetaDual theta vartheta x = -(theta x - vartheta x).dualMap :=
  rfl

/-- Dual right pre-Lie action `x ↦ (vartheta x).dualMap` on `Module.Dual R W`. -/
@[expose] def varthetaDual (vartheta : A →ₗ[R] Module.End R W) :
    A →ₗ[R] Module.End R (Module.Dual R W) where
  toFun x := (vartheta x).dualMap
  map_add' x y := by ext f w; simp
  map_smul' r x := by ext f w; simp

/-- Evaluation formula for `varthetaDual`. -/
@[simp, grind =]
theorem varthetaDual_apply (vartheta : A →ₗ[R] Module.End R W) (x : A)
    (f : Module.Dual R W) (w : W) :
    varthetaDual vartheta x f w = f (vartheta x w) :=
  rfl

/-- Endomorphism identity `varthetaDual vartheta x = (vartheta x).dualMap`. -/
theorem varthetaDual_apply_eq (vartheta : A →ₗ[R] Module.End R W) (x : A) :
    varthetaDual vartheta x = (vartheta x).dualMap :=
  rfl

/-- The dual actions `(thetaDual theta vartheta, varthetaDual vartheta)` make `Module.Dual R W`
a left pre-Lie bimodule over `A`. -/
theorem isLeftPreLieModule_dual (theta vartheta : A →ₗ[R] Module.End R W)
    [h : IsLeftPreLieModule theta vartheta] :
    IsLeftPreLieModule (thetaDual theta vartheta) (varthetaDual vartheta) where
  map_lie_theta x y := by
    ext f w
    have hdiff := congr_arg (fun T : Module.End R W ↦ f (T w))
      ((IsLeftPreLieModule.diffLieHom theta vartheta).map_lie (x := x) (y := y))
    simp only [IsLeftPreLieModule.diffLieHom_apply, LieRing.of_associative_ring_bracket,
      mul_apply_eq_comp, LinearMap.sub_apply, map_sub] at hdiff
    change _ = ((thetaDual theta vartheta x * thetaDual theta vartheta y -
      thetaDual theta vartheta y * thetaDual theta vartheta x) f) w
    simp only [thetaDual_apply, mul_apply_eq_comp, LinearMap.sub_apply]
    grind
  compat x y := by
    ext f w
    have hc := congr_arg (fun T : Module.End R W ↦ f (T w)) (h.compat x y)
    simp only [LieRing.of_associative_ring_bracket, mul_apply_eq_comp, LinearMap.sub_apply,
      LinearMap.comp_apply, map_sub] at hc
    change ((thetaDual theta vartheta x * varthetaDual vartheta y -
      varthetaDual vartheta y * thetaDual theta vartheta x) f) w = _
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.comp_apply, thetaDual_apply,
      varthetaDual_apply, map_sub]
    grind

/-- Typeclass instance for the dual left pre-Lie bimodule on `Module.Dual R W`. -/
instance instIsLeftPreLieModuleDual (theta vartheta : A →ₗ[R] Module.End R W)
    [IsLeftPreLieModule theta vartheta] :
    IsLeftPreLieModule (thetaDual theta vartheta) (varthetaDual vartheta) :=
  isLeftPreLieModule_dual theta vartheta

end Examples

end LeftPreLieModule

end LeftPreLieAlgebra
