module

public import PaperLib.RingTheory.QuasiFrobenius.Annihilator
public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Length

import PaperLib.RingTheory.QuasiFrobenius.Nakayama
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.LinearAlgebra.Dual.Opposite.Basic
import TauCeti.LinearAlgebra.Dual.Opposite.Injective
import TauCeti.RingTheory.Length

/-!
# Bilinear Pairings, Orthogonal Submodules, and Quasi-Frobenius Module Duality

This module develops two-sided `(R, R)`-bilinear pairings between left and right modules over an
associative ring `R`, together with finite-length composition-series combinatorics and the
Anderson--Fuller / Curtis--Reiner duality theory for nondegenerate pairings over quasi-Frobenius
rings:

* **Modular law and intermediate-length submodules**: establishes the unconditional `ℕ∞` modular
  law `Module.length R ↥(A ⊔ B) + Module.length R ↥(A ⊓ B) =
  Module.length R A + Module.length R B`
  for submodules of any `R`-module, its `ℕ`-valued specialization under `IsFiniteLength R M`, and
  existence of submodules of every intermediate length `r ≤ (Module.length R M).toNat`.
* **Two-sided `(R, R)`-bilinear pairings and orthogonals**: defines `Ring.IsBilinearPairing R f`
  for `f : M → N → R` (`M` a left `R`-module, `N` a left `Rᵐᵒᵖ`-module), induced dual maps
  `toLeftDual : N →ₗ[Rᵐᵒᵖ] (M →ₗ[R] R)` and `toRightDual : M →ₗ[R] (N →ₗ[Rᵐᵒᵖ] R)`, orthogonal
  submodule operators `Ring.rightOrthogonal` and `Ring.leftOrthogonal` with Galois-adjunction and
  supremum-to-infimum laws, nondegeneracy `Ring.IsNondegeneratePairing`, finite coordinate sum
  pairings `Ring.piPairing` with coordinatewise product orthogonals, and regular multiplication
  `Ring.mulPairing` recovering `Ring.rightAnnihilator` and `Ring.leftAnnihilator`.
* **Quasi-Frobenius module duality**: over `[Ring.IsQuasiFrobenius R]`, proves exact length
  preservation under `Hom_R(-, R)` and `Hom_{Rᵐᵒᵖ}(-, R)` on finite-length modules, equality of
  regular composition lengths `Module.length R R = Module.length Rᵐᵒᵖ R`, bijectivity of
  `toLeftDual` and `toRightDual` for finite-length nondegenerate pairings, complementary
  orthogonal length formulas, double-orthogonal closure `${}^\perp(A^\perp) = A` and
  `({}^\perp B)^\perp = B`, the bundled lattice anti-isomorphism `orthogonalOrderIso`, and the
  signed intersection length balance identity.
* **Concrete witnesses**: verifies non-semisimple quasi-Frobenius duality on `ZMod 4` for
  `mulPairing (ZMod 4)` and `Ideal.span {2}` of length `1`, and exhibits failure of
  double-orthogonal closure on `2ℤ` for `mulPairing ℤ` over the non-quasi-Frobenius ring `ℤ`.

## Main declarations

* `Submodule.length_sup_add_length_inf`, `Submodule.toNat_length_sup_add_inf`,
  `Submodule.toNat_length_le_of_le`, `Submodule.toNat_length_eq_iff_of_le`,
  `Submodule.toNat_length_le`, `Submodule.exists_submodule_length_eq`,
  `Submodule.exists_submodule_toNat_length_eq`.
* `Ring.IsBilinearPairing`, `Ring.isBilinearPairing_iff`, `Ring.IsBilinearPairing.toLeftDual`,
  `Ring.IsBilinearPairing.toRightDual`, `Ring.rightOrthogonal`, `Ring.leftOrthogonal`,
  `Ring.subset_leftOrthogonal_iff`, `Ring.le_rightOrthogonal_iff`,
  `Ring.le_leftOrthogonal_rightOrthogonal`, `Ring.le_rightOrthogonal_leftOrthogonal`.
* `Ring.IsNondegeneratePairing`, `Ring.isNondegeneratePairing_def`,
  `Ring.isNondegeneratePairing_iff`, `Ring.IsNondegeneratePairing.toLeftDual_injective`,
  `Ring.IsNondegeneratePairing.toRightDual_injective`, `Ring.piPairing`,
  `Ring.IsBilinearPairing.piPairing`, `Ring.IsNondegeneratePairing.piPairing`,
  `Ring.rightOrthogonal_piPairing`, `Ring.leftOrthogonal_piPairing`, `Ring.mulPairing`,
  `Ring.isBilinearPairing_mulPairing`, `Ring.isNondegeneratePairing_mulPairing`,
  `Ring.rightOrthogonal_mulPairing`, `Ring.leftOrthogonal_mulPairing`.
* `Module.length_dual_eq`, `IsFiniteLength.dual`, `Module.toNat_length_dual_eq`,
  `Module.length_opDual_eq`, `IsFiniteLength.opDual`, `Module.toNat_length_opDual_eq`,
  `Module.length_self_eq_length_op_self`, `Module.toNat_length_self_eq_toNat_length_op_self`,
  `Ring.IsNondegeneratePairing.length_eq`, `Ring.IsNondegeneratePairing.toNat_length_eq`,
  `Ring.IsNondegeneratePairing.toLeftDual_bijective`,
  `Ring.IsNondegeneratePairing.toRightDual_bijective`,
  `Ring.length_rightOrthogonal_add`, `Ring.toNat_length_rightOrthogonal`,
  `Ring.length_leftOrthogonal_add`, `Ring.toNat_length_leftOrthogonal`,
  `Ring.leftOrthogonal_rightOrthogonal`, `Ring.rightOrthogonal_leftOrthogonal`,
  `Ring.IsNondegeneratePairing.orthogonalOrderIso`, `Ring.rightOrthogonal_inf`,
  `Ring.leftOrthogonal_inf`, `Ring.toNat_length_inf_leftOrthogonal_sub`.
* `Ring.toNat_length_zmod_four_span_two`, `Ring.zmod_four_mulPairing_witness`,
  `Ring.leftOrthogonal_rightOrthogonal_int_span_two_ne`.

## References

* Jianhua Zheng, Yang Xu, Yidan Chen, Haibin Kan, Guangyue Han, *Generalized Rank Weight and
  Extended Generalized Poset Weight Defined For Codes Over Rings: A Galois Connection Approach*,
  arXiv:2607.02377 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v w

/-! ### 1. Composition-length modular law and intermediate-length submodules -/

namespace Submodule

section LengthModular

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- **Modular law for composition length**: for any submodules `A, B : Submodule R M`,
$\mathrm{len}_R(A + B) + \mathrm{len}_R(A \cap B) = \mathrm{len}_R(A) + \mathrm{len}_R(B)$ in
`ℕ∞`. -/
theorem length_sup_add_length_inf (A B : Submodule R M) :
    Module.length R ↥(A ⊔ B) + Module.length R ↥(A ⊓ B) =
      Module.length R A + Module.length R B := by
  let g : ↥(A ⊓ B) →ₗ[R] A × B :=
    { toFun := fun x ↦ (⟨x.val, x.property.1⟩, ⟨-x.val, B.neg_mem x.property.2⟩)
      map_add' := fun x y ↦ by ext <;> simp [add_comm]
      map_smul' := fun r x ↦ by ext <;> simp }
  let f : A × B →ₗ[R] ↥(A ⊔ B) :=
    { toFun := fun p ↦ ⟨p.1.val + p.2.val, Submodule.add_mem_sup p.1.property p.2.property⟩
      map_add' := fun p q ↦ by ext; simp; abel
      map_smul' := fun r p ↦ by ext; simp [smul_add] }
  have hg : Function.Injective g := fun x y hxy ↦
    Subtype.ext (congrArg (fun p : A × B ↦ p.1.val) hxy)
  have hf : Function.Surjective f := fun z ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp z.property
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  have hex : Function.Exact g f := fun ⟨a, b⟩ ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hab : a.val + b.val = 0 := congrArg Subtype.val h
      have hb' : b.val = -a.val := eq_neg_of_add_eq_zero_right hab
      refine ⟨⟨a.val, a.property, ?_⟩, Prod.ext rfl (Subtype.ext hb'.symm)⟩
      simpa [hb'] using B.neg_mem b.property
    · rintro ⟨x, hx⟩
      have ha : x.val = a.val := congrArg (fun p : A × B ↦ p.1.val) hx
      have hb : -x.val = b.val := congrArg (fun p : A × B ↦ p.2.val) hx
      exact Subtype.ext (by change a.val + b.val = 0; rw [← ha, ← hb, add_neg_cancel])
  calc Module.length R ↥(A ⊔ B) + Module.length R ↥(A ⊓ B)
      = Module.length R ↥(A ⊓ B) + Module.length R ↥(A ⊔ B) := add_comm _ _
    _ = Module.length R (A × B) := (Module.length_eq_add_of_exact g f hg hf hex).symm
    _ = Module.length R A + Module.length R B := by simp

private theorem length_ne_top_of_isFiniteLength (hM : IsFiniteLength R M) (A : Submodule R M) :
    Module.length R A ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (IsFiniteLength.of_injective hM A.injective_subtype)

/-- Natural-number modular law for composition length of submodules inside a finite-length module
`M`. -/
theorem toNat_length_sup_add_inf (hM : IsFiniteLength R M) (A B : Submodule R M) :
    (Module.length R ↥(A ⊔ B)).toNat + (Module.length R ↥(A ⊓ B)).toNat =
      (Module.length R A).toNat + (Module.length R B).toNat := by
  rw [← ENat.toNat_add (length_ne_top_of_isFiniteLength hM (A ⊔ B))
      (length_ne_top_of_isFiniteLength hM (A ⊓ B)),
    ← ENat.toNat_add (length_ne_top_of_isFiniteLength hM A)
      (length_ne_top_of_isFiniteLength hM B),
    length_sup_add_length_inf]

/-- Monotonicity of `(Module.length R ·).toNat` on submodules of a finite-length module `M`. -/
theorem toNat_length_le_of_le (hM : IsFiniteLength R M) {A B : Submodule R M} (h : A ≤ B) :
    (Module.length R A).toNat ≤ (Module.length R B).toNat :=
  ENat.toNat_le_toNat
    (Module.length_le_of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h))
    (length_ne_top_of_isFiniteLength hM B)

/-- For `A ≤ B` inside a finite-length module `M`, `(Module.length R A).toNat` equals
`(Module.length R B).toNat` if and only if `A = B`. -/
theorem toNat_length_eq_iff_of_le (hM : IsFiniteLength R M) {A B : Submodule R M} (h : A ≤ B) :
    (Module.length R A).toNat = (Module.length R B).toNat ↔ A = B := by
  refine ⟨fun hlen ↦ Submodule.eq_of_le_of_length_eq h (length_ne_top_of_isFiniteLength hM A) ?_,
    fun hEq ↦ hEq ▸ rfl⟩
  rw [← ENat.natCast_toNat (length_ne_top_of_isFiniteLength hM A),
    ← ENat.natCast_toNat (length_ne_top_of_isFiniteLength hM B), hlen]

/-- Every submodule `A` of a finite-length module `M` has
`(Module.length R A).toNat ≤ (Module.length R M).toNat`. -/
theorem toNat_length_le (hM : IsFiniteLength R M) (A : Submodule R M) :
    (Module.length R A).toNat ≤ (Module.length R M).toNat :=
  ENat.toNat_le_toNat
    (Module.length_le_of_injective A.subtype A.injective_subtype)
    (Module.length_ne_top_iff.mpr hM)

/-- For every finite-length module `M` and `r : ℕ` with `(r : ℕ∞) ≤ Module.length R M`, there
exists a submodule `D : Submodule R M` with `Module.length R D = r`. -/
theorem exists_submodule_length_eq (hM : IsFiniteLength R M) {r : ℕ}
    (hr : (r : ℕ∞) ≤ Module.length R M) :
    ∃ D : Submodule R M, Module.length R D = r := by
  induction hM generalizing r with
  | @of_subsingleton M _ _ _ =>
    rw [Module.length_eq_zero_iff.mpr inferInstance, nonpos_iff_eq_zero, Nat.cast_eq_zero] at hr
    subst hr
    exact ⟨⊥, by simp⟩
  | @of_simple_quotient M _ _ N hS hN ih =>
    have hM_len : Module.length R M = Module.length R N + 1 := by
      rw [Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
          (LinearMap.exact_subtype_mkQ N),
        (@Module.length_eq_one_iff R (M ⧸ N) _ _ _).mpr hS]
    rcases eq_or_lt_of_le hr with hEq | hlt
    · exact ⟨⊤, (LinearMap.length_eq_of_bijective Submodule.topEquiv.toLinearMap
        Submodule.topEquiv.bijective).trans hEq.symm⟩
    · have hN_ne : Module.length R N ≠ ⊤ := Module.length_ne_top_iff.mpr hN
      have hrN : (r : ℕ∞) ≤ Module.length R N := by
        rw [hM_len, ← ENat.natCast_toNat hN_ne] at hlt
        rw [← ENat.natCast_toNat hN_ne]
        exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast hlt)
      obtain ⟨D, hD⟩ := ih hrN
      have heq := D.equivMapOfInjective N.subtype N.injective_subtype
      exact ⟨D.map N.subtype,
        (LinearMap.length_eq_of_bijective heq.toLinearMap heq.bijective).symm.trans hD⟩

/-- For every finite-length module `M` and `r ≤ (Module.length R M).toNat`, there exists a
submodule `D : Submodule R M` with `(Module.length R D).toNat = r`. -/
theorem exists_submodule_toNat_length_eq (hM : IsFiniteLength R M) {r : ℕ}
    (hr : r ≤ (Module.length R M).toNat) :
    ∃ D : Submodule R M, (Module.length R D).toNat = r := by
  have hr' : (r : ℕ∞) ≤ Module.length R M := by
    rw [← ENat.natCast_toNat (Module.length_ne_top_iff.mpr hM)]
    exact Nat.cast_le.mpr hr
  obtain ⟨D, hD⟩ := exists_submodule_length_eq hM hr'
  exact ⟨D, by rw [hD, ENat.toNat_natCast]⟩

end LengthModular

end Submodule

/-! ### 2. Two-sided `(R, R)`-bilinear pairings and orthogonal submodules -/

namespace Ring

section BilinearPairing

/-- A two-sided **`(R, R)`-bilinear pairing** `f : M → N → R` from a left `R`-module `M` and a
right `R`-module `N` (modeled as a left `Rᵐᵒᵖ`-module) to `R`. -/
structure IsBilinearPairing (R : Type u) {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (f : M → N → R) : Prop where
  /-- Additivity in the first argument. -/
  add_left : ∀ (u v : M) (x : N), f (u + v) x = f u x + f v x
  /-- Additivity in the second argument. -/
  add_right : ∀ (u : M) (x y : N), f u (x + y) = f u x + f u y
  /-- Two-sided scalar compatibility `f (a • u) (op b • x) = a * f u x * b`. -/
  smul_smul : ∀ (a b : R) (u : M) (x : N),
    f (a • u) (MulOpposite.op b • x) = a * f u x * b

variable {R : Type u} {M : Type v} {N : Type w} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N] {f : M → N → R}

/-- Explicit characterization of `Ring.IsBilinearPairing R f` by its three axioms. -/
theorem isBilinearPairing_iff :
    IsBilinearPairing R f ↔
      (∀ (u v : M) (x : N), f (u + v) x = f u x + f v x) ∧
      (∀ (u : M) (x y : N), f u (x + y) = f u x + f u y) ∧
      (∀ (a b : R) (u : M) (x : N),
        f (a • u) (MulOpposite.op b • x) = a * f u x * b) :=
  ⟨fun h ↦ ⟨h.add_left, h.add_right, h.smul_smul⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

namespace IsBilinearPairing

/-- Left `R`-linearity in the first argument of an `(R, R)`-bilinear pairing. -/
theorem smul_left (hf : IsBilinearPairing R f) (a : R) (u : M) (x : N) :
    f (a • u) x = a * f u x := by
  simpa using hf.smul_smul a 1 u x

/-- Right `R`-linearity in the second argument of an `(R, R)`-bilinear pairing. -/
theorem smul_right (hf : IsBilinearPairing R f) (b : Rᵐᵒᵖ) (u : M) (x : N) :
    f u (b • x) = f u x * b.unop := by
  simpa using hf.smul_smul 1 b.unop u x

/-- `f 0 x = 0` for an `(R, R)`-bilinear pairing. -/
theorem zero_left (hf : IsBilinearPairing R f) (x : N) : f 0 x = 0 := by
  simpa using hf.smul_left 0 0 x

/-- `f u 0 = 0` for an `(R, R)`-bilinear pairing. -/
theorem zero_right (hf : IsBilinearPairing R f) (u : M) : f u 0 = 0 := by
  simpa using hf.smul_right 0 u 0

/-- Negation in the first argument of an `(R, R)`-bilinear pairing. -/
theorem neg_left (hf : IsBilinearPairing R f) (u : M) (x : N) : f (-u) x = -f u x := by
  simpa using hf.smul_left (-1) u x

/-- Negation in the second argument of an `(R, R)`-bilinear pairing. -/
theorem neg_right (hf : IsBilinearPairing R f) (u : M) (x : N) : f u (-x) = -f u x := by
  simpa using hf.smul_right (-1) u x

/-- Subtraction in the first argument of an `(R, R)`-bilinear pairing. -/
theorem sub_left (hf : IsBilinearPairing R f) (u v : M) (x : N) :
    f (u - v) x = f u x - f v x :=
  eq_sub_of_add_eq (by rw [← hf.add_left, sub_add_cancel])

/-- Subtraction in the second argument of an `(R, R)`-bilinear pairing. -/
theorem sub_right (hf : IsBilinearPairing R f) (u : M) (x y : N) :
    f u (x - y) = f u x - f u y :=
  eq_sub_of_add_eq (by rw [← hf.add_right, sub_add_cancel])

/-- The induced `Rᵐᵒᵖ`-linear map `N →ₗ[Rᵐᵒᵖ] (M →ₗ[R] R)` sending `y ↦ (x ↦ f x y)`. -/
def toLeftDual (hf : IsBilinearPairing R f) : N →ₗ[Rᵐᵒᵖ] (M →ₗ[R] R) where
  toFun y :=
    { toFun := fun x ↦ f x y
      map_add' := fun x₁ x₂ ↦ hf.add_left x₁ x₂ y
      map_smul' := fun a x ↦ hf.smul_left a x y }
  map_add' y₁ y₂ := LinearMap.ext fun x ↦ hf.add_right x y₁ y₂
  map_smul' b y := LinearMap.ext fun x ↦ hf.smul_right b x y

/-- Definitional expansion of `Ring.IsBilinearPairing.toLeftDual`. -/
theorem toLeftDual_def (hf : IsBilinearPairing R f) :
    hf.toLeftDual =
      { toFun := fun y ↦
          { toFun := fun x ↦ f x y
            map_add' := fun x₁ x₂ ↦ hf.add_left x₁ x₂ y
            map_smul' := fun a x ↦ hf.smul_left a x y }
        map_add' := fun y₁ y₂ ↦ LinearMap.ext fun x ↦ hf.add_right x y₁ y₂
        map_smul' := fun b y ↦ LinearMap.ext fun x ↦ hf.smul_right b x y } := by rfl

@[simp, grind =]
theorem toLeftDual_apply (hf : IsBilinearPairing R f) (y : N) (x : M) :
    hf.toLeftDual y x = f x y := by rfl

/-- The induced `R`-linear map `M →ₗ[R] (N →ₗ[Rᵐᵒᵖ] R)` sending `x ↦ (y ↦ f x y)`. -/
def toRightDual (hf : IsBilinearPairing R f) : M →ₗ[R] (N →ₗ[Rᵐᵒᵖ] R) where
  toFun x :=
    { toFun := fun y ↦ f x y
      map_add' := fun y₁ y₂ ↦ hf.add_right x y₁ y₂
      map_smul' := fun b y ↦ hf.smul_right b x y }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ hf.add_left x₁ x₂ y
  map_smul' a x := LinearMap.ext fun y ↦ hf.smul_left a x y

/-- Definitional expansion of `Ring.IsBilinearPairing.toRightDual`. -/
theorem toRightDual_def (hf : IsBilinearPairing R f) :
    hf.toRightDual =
      { toFun := fun x ↦
          { toFun := fun y ↦ f x y
            map_add' := fun y₁ y₂ ↦ hf.add_right x y₁ y₂
            map_smul' := fun b y ↦ hf.smul_right b x y }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ hf.add_left x₁ x₂ y
        map_smul' := fun a x ↦ LinearMap.ext fun y ↦ hf.smul_left a x y } := by rfl

@[simp, grind =]
theorem toRightDual_apply (hf : IsBilinearPairing R f) (x : M) (y : N) :
    hf.toRightDual x y = f x y := by rfl

end IsBilinearPairing

/-- The **right orthogonal submodule** $A^\perp = \{y \in N \mid \forall x \in A,\, f(x, y) = 0\}$
of a subset `A : Set M` with respect to an `(R, R)`-bilinear pairing `f`. -/
def rightOrthogonal (hf : IsBilinearPairing R f) (A : Set M) : Submodule Rᵐᵒᵖ N where
  carrier := {y : N | ∀ x ∈ A, f x y = 0}
  add_mem' {y₁ y₂} h₁ h₂ x hx := by rw [hf.add_right, h₁ x hx, h₂ x hx, add_zero]
  zero_mem' x _ := hf.zero_right x
  smul_mem' b {y} hy x hx := by rw [hf.smul_right, hy x hx, zero_mul]

/-- Definitional expansion of `Ring.rightOrthogonal`. -/
theorem rightOrthogonal_def (hf : IsBilinearPairing R f) (A : Set M) :
    rightOrthogonal hf A =
      { carrier := {y : N | ∀ x ∈ A, f x y = 0}
        add_mem' := fun {y₁ y₂} h₁ h₂ x hx ↦ by
          rw [hf.add_right, h₁ x hx, h₂ x hx, add_zero]
        zero_mem' := fun x _ ↦ hf.zero_right x
        smul_mem' := fun b {y} hy x hx ↦ by
          rw [hf.smul_right, hy x hx, zero_mul] } := by rfl

/-- Underlying carrier set of `Ring.rightOrthogonal hf A`. -/
theorem coe_rightOrthogonal (hf : IsBilinearPairing R f) (A : Set M) :
    (rightOrthogonal hf A : Set N) = {y : N | ∀ x ∈ A, f x y = 0} := by rfl

@[simp, grind =]
theorem mem_rightOrthogonal (hf : IsBilinearPairing R f) {A : Set M} {y : N} :
    y ∈ rightOrthogonal hf A ↔ ∀ x ∈ A, f x y = 0 := by rfl

/-- The **left orthogonal submodule**
${}^\perp B = \{x \in M \mid \forall y \in B,\, f(x, y) = 0\}$ of a subset `B : Set N` with
respect to an `(R, R)`-bilinear pairing `f`. -/
def leftOrthogonal (hf : IsBilinearPairing R f) (B : Set N) : Submodule R M where
  carrier := {x : M | ∀ y ∈ B, f x y = 0}
  add_mem' {x₁ x₂} h₁ h₂ y hy := by rw [hf.add_left, h₁ y hy, h₂ y hy, add_zero]
  zero_mem' y _ := hf.zero_left y
  smul_mem' a {x} hx y hy := by rw [hf.smul_left, hx y hy, mul_zero]

/-- Definitional expansion of `Ring.leftOrthogonal`. -/
theorem leftOrthogonal_def (hf : IsBilinearPairing R f) (B : Set N) :
    leftOrthogonal hf B =
      { carrier := {x : M | ∀ y ∈ B, f x y = 0}
        add_mem' := fun {x₁ x₂} h₁ h₂ y hy ↦ by
          rw [hf.add_left, h₁ y hy, h₂ y hy, add_zero]
        zero_mem' := fun y _ ↦ hf.zero_left y
        smul_mem' := fun a {x} hx y hy ↦ by
          rw [hf.smul_left, hx y hy, mul_zero] } := by rfl

/-- Underlying carrier set of `Ring.leftOrthogonal hf B`. -/
theorem coe_leftOrthogonal (hf : IsBilinearPairing R f) (B : Set N) :
    (leftOrthogonal hf B : Set M) = {x : M | ∀ y ∈ B, f x y = 0} := by rfl

@[simp, grind =]
theorem mem_leftOrthogonal (hf : IsBilinearPairing R f) {B : Set N} {x : M} :
    x ∈ leftOrthogonal hf B ↔ ∀ y ∈ B, f x y = 0 := by rfl

/-- Subset-level Galois adjunction between `Ring.leftOrthogonal` and `Ring.rightOrthogonal`. -/
theorem subset_leftOrthogonal_iff (hf : IsBilinearPairing R f) {A : Set M} {B : Set N} :
    A ⊆ (leftOrthogonal hf B : Set M) ↔ B ⊆ (rightOrthogonal hf A : Set N) :=
  ⟨fun h _ hy _ hx ↦ (mem_leftOrthogonal hf).mp (h hx) _ hy,
    fun h _ hx _ hy ↦ (mem_rightOrthogonal hf).mp (h hy) _ hx⟩

/-- Submodule-level Galois adjunction between `Ring.leftOrthogonal` and `Ring.rightOrthogonal`. -/
theorem le_rightOrthogonal_iff (hf : IsBilinearPairing R f) {A : Submodule R M}
    {B : Submodule Rᵐᵒᵖ N} :
    B ≤ rightOrthogonal hf (A : Set M) ↔ A ≤ leftOrthogonal hf (B : Set N) :=
  (subset_leftOrthogonal_iff hf).symm

/-- Every left submodule `A` is contained in its double orthogonal `${}^\perp(A^\perp)`. -/
theorem le_leftOrthogonal_rightOrthogonal (hf : IsBilinearPairing R f) (A : Submodule R M) :
    A ≤ leftOrthogonal hf (rightOrthogonal hf (A : Set M) : Set N) :=
  fun x hx ↦ (mem_leftOrthogonal hf).mpr fun _ hy ↦ (mem_rightOrthogonal hf).mp hy x hx

/-- Every right submodule `B` is contained in its double orthogonal `({}^\perp B)^\perp`. -/
theorem le_rightOrthogonal_leftOrthogonal (hf : IsBilinearPairing R f) (B : Submodule Rᵐᵒᵖ N) :
    B ≤ rightOrthogonal hf (leftOrthogonal hf (B : Set N) : Set M) :=
  fun y hy ↦ (mem_rightOrthogonal hf).mpr fun _ hx ↦ (mem_leftOrthogonal hf).mp hx y hy

/-- `Ring.rightOrthogonal hf` reverses subset inclusions. -/
theorem rightOrthogonal_anti (hf : IsBilinearPairing R f) : Antitone (rightOrthogonal hf) :=
  fun _ _ h _ hy x hx ↦ hy x (h hx)

/-- `Ring.leftOrthogonal hf` reverses subset inclusions. -/
theorem leftOrthogonal_anti (hf : IsBilinearPairing R f) : Antitone (leftOrthogonal hf) :=
  fun _ _ h _ hx y hy ↦ hx y (h hy)

@[simp]
theorem rightOrthogonal_empty (hf : IsBilinearPairing R f) :
    rightOrthogonal hf (∅ : Set M) = ⊤ := by ext; simp

@[simp]
theorem leftOrthogonal_empty (hf : IsBilinearPairing R f) :
    leftOrthogonal hf (∅ : Set N) = ⊤ := by ext; simp

@[simp]
theorem rightOrthogonal_singleton_zero (hf : IsBilinearPairing R f) :
    rightOrthogonal hf ({0} : Set M) = ⊤ := by ext; simp [hf.zero_left]

@[simp]
theorem leftOrthogonal_singleton_zero (hf : IsBilinearPairing R f) :
    leftOrthogonal hf ({0} : Set N) = ⊤ := by ext; simp [hf.zero_right]

/-- The right orthogonal of the zero submodule `(⊥ : Submodule R M)` is `⊤`. -/
theorem rightOrthogonal_bot (hf : IsBilinearPairing R f) :
    rightOrthogonal hf ((⊥ : Submodule R M) : Set M) = ⊤ := by simp

/-- The left orthogonal of the zero submodule `(⊥ : Submodule Rᵐᵒᵖ N)` is `⊤`. -/
theorem leftOrthogonal_bot (hf : IsBilinearPairing R f) :
    leftOrthogonal hf ((⊥ : Submodule Rᵐᵒᵖ N) : Set N) = ⊤ := by simp

@[simp]
theorem rightOrthogonal_union (hf : IsBilinearPairing R f) (A₁ A₂ : Set M) :
    rightOrthogonal hf (A₁ ∪ A₂) = rightOrthogonal hf A₁ ⊓ rightOrthogonal hf A₂ := by
  ext y; simp [or_imp, forall_and]

@[simp]
theorem leftOrthogonal_union (hf : IsBilinearPairing R f) (B₁ B₂ : Set N) :
    leftOrthogonal hf (B₁ ∪ B₂) = leftOrthogonal hf B₁ ⊓ leftOrthogonal hf B₂ := by
  ext x; simp [or_imp, forall_and]

/-- The right orthogonal of `Submodule.span R A` coincides with `Ring.rightOrthogonal hf A`. -/
@[simp]
theorem rightOrthogonal_coe_span (hf : IsBilinearPairing R f) (A : Set M) :
    rightOrthogonal hf ((Submodule.span R A : Submodule R M) : Set M) = rightOrthogonal hf A := by
  refine le_antisymm (rightOrthogonal_anti hf Submodule.subset_span) fun y hy ↦ ?_
  refine (mem_rightOrthogonal hf).mpr fun x hx ↦ ?_
  induction hx using Submodule.span_induction with
  | mem z hz => exact (mem_rightOrthogonal hf).mp hy z hz
  | zero => exact hf.zero_left y
  | add z₁ z₂ _ _ h₁ h₂ => rw [hf.add_left, h₁, h₂, add_zero]
  | smul r z _ h => rw [hf.smul_left, h, mul_zero]

/-- The left orthogonal of `Submodule.span Rᵐᵒᵖ B` coincides with `Ring.leftOrthogonal hf B`. -/
@[simp]
theorem leftOrthogonal_coe_span (hf : IsBilinearPairing R f) (B : Set N) :
    leftOrthogonal hf ((Submodule.span Rᵐᵒᵖ B : Submodule Rᵐᵒᵖ N) : Set N) =
      leftOrthogonal hf B := by
  refine le_antisymm (leftOrthogonal_anti hf Submodule.subset_span) fun x hx ↦ ?_
  refine (mem_leftOrthogonal hf).mpr fun y hy ↦ ?_
  induction hy using Submodule.span_induction with
  | mem z hz => exact (mem_leftOrthogonal hf).mp hx z hz
  | zero => exact hf.zero_right x
  | add z₁ z₂ _ _ h₁ h₂ => rw [hf.add_right, h₁, h₂, add_zero]
  | smul b z _ h => rw [hf.smul_right, h, zero_mul]

/-- `Ring.rightOrthogonal hf` sends binary suprema of left submodules to infima of right
submodules. -/
@[simp]
theorem rightOrthogonal_sup (hf : IsBilinearPairing R f) (A₁ A₂ : Submodule R M) :
    rightOrthogonal hf ((A₁ ⊔ A₂ : Submodule R M) : Set M) =
      rightOrthogonal hf (A₁ : Set M) ⊓ rightOrthogonal hf (A₂ : Set M) := by
  have h : A₁ ⊔ A₂ = Submodule.span R ((A₁ : Set M) ∪ (A₂ : Set M)) := by
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  rw [h, rightOrthogonal_coe_span, rightOrthogonal_union]

/-- `Ring.leftOrthogonal hf` sends binary suprema of right submodules to infima of left
submodules. -/
@[simp]
theorem leftOrthogonal_sup (hf : IsBilinearPairing R f) (B₁ B₂ : Submodule Rᵐᵒᵖ N) :
    leftOrthogonal hf ((B₁ ⊔ B₂ : Submodule Rᵐᵒᵖ N) : Set N) =
      leftOrthogonal hf (B₁ : Set N) ⊓ leftOrthogonal hf (B₂ : Set N) := by
  have h : B₁ ⊔ B₂ = Submodule.span Rᵐᵒᵖ ((B₁ : Set N) ∪ (B₂ : Set N)) := by
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  rw [h, leftOrthogonal_coe_span, leftOrthogonal_union]

end BilinearPairing

/-- An `(R, R)`-bilinear pairing `f : M → N → R` is **nondegenerate** if both radicals `M^\perp`
and `${}^\perp N` vanish. -/
@[expose]
def IsNondegeneratePairing (R : Type u) {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (f : M → N → R) : Prop :=
  IsBilinearPairing R f ∧
    (∀ y : N, (∀ x : M, f x y = 0) → y = 0) ∧
    (∀ x : M, (∀ y : N, f x y = 0) → x = 0)

/-- Definitional equality for `Ring.IsNondegeneratePairing`. -/
theorem isNondegeneratePairing_def (R : Type u) {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (f : M → N → R) :
    IsNondegeneratePairing R f =
      (IsBilinearPairing R f ∧
        (∀ y : N, (∀ x : M, f x y = 0) → y = 0) ∧
        (∀ x : M, (∀ y : N, f x y = 0) → x = 0)) := by rfl

section NondegeneratePairing

variable {R : Type u} {M : Type v} {N : Type w} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N] {f : M → N → R}

@[simp, grind =]
theorem isNondegeneratePairing_iff :
    IsNondegeneratePairing R f ↔
      IsBilinearPairing R f ∧
        (∀ y : N, (∀ x : M, f x y = 0) → y = 0) ∧
        (∀ x : M, (∀ y : N, f x y = 0) → x = 0) := by rfl

namespace IsNondegeneratePairing

/-- Underlying `(R, R)`-bilinear pairing structure of a nondegenerate pairing. -/
theorem isBilinearPairing (hf : IsNondegeneratePairing R f) : IsBilinearPairing R f := hf.1

/-- Under `Ring.IsNondegeneratePairing R f`, `hf.1.toLeftDual` is injective. -/
theorem toLeftDual_injective (hf : IsNondegeneratePairing R f) :
    Function.Injective hf.1.toLeftDual := fun y₁ y₂ h ↦
  sub_eq_zero.mp (hf.2.1 (y₁ - y₂) fun x ↦ by
    rw [hf.1.sub_right, sub_eq_zero]; exact LinearMap.congr_fun h x)

/-- Under `Ring.IsNondegeneratePairing R f`, `hf.1.toRightDual` is injective. -/
theorem toRightDual_injective (hf : IsNondegeneratePairing R f) :
    Function.Injective hf.1.toRightDual := fun x₁ x₂ h ↦
  sub_eq_zero.mp (hf.2.2 (x₁ - x₂) fun y ↦ by
    rw [hf.1.sub_left, sub_eq_zero]; exact LinearMap.congr_fun h y)

/-- Under `Ring.IsNondegeneratePairing R f`, `rightOrthogonal hf.1 Set.univ = ⊥`. -/
theorem rightOrthogonal_univ (hf : IsNondegeneratePairing R f) :
    rightOrthogonal hf.1 (Set.univ : Set M) = ⊥ := by
  ext y
  simp only [mem_rightOrthogonal, Set.mem_univ, forall_const, Submodule.mem_bot]
  exact ⟨hf.2.1 y, fun hy x ↦ by rw [hy, hf.1.zero_right]⟩

/-- Under `Ring.IsNondegeneratePairing R f`, `rightOrthogonal hf.1 (⊤ : Submodule R M) = ⊥`. -/
theorem rightOrthogonal_top (hf : IsNondegeneratePairing R f) :
    rightOrthogonal hf.1 ((⊤ : Submodule R M) : Set M) = ⊥ := by
  simpa using hf.rightOrthogonal_univ

/-- Under `Ring.IsNondegeneratePairing R f`, `leftOrthogonal hf.1 Set.univ = ⊥`. -/
theorem leftOrthogonal_univ (hf : IsNondegeneratePairing R f) :
    leftOrthogonal hf.1 (Set.univ : Set N) = ⊥ := by
  ext x
  simp only [mem_leftOrthogonal, Set.mem_univ, forall_const, Submodule.mem_bot]
  exact ⟨hf.2.2 x, fun hx y ↦ by rw [hx, hf.1.zero_left]⟩

/-- Under `Ring.IsNondegeneratePairing R f`, `leftOrthogonal hf.1 (⊤ : Submodule Rᵐᵒᵖ N) = ⊥`. -/
theorem leftOrthogonal_top (hf : IsNondegeneratePairing R f) :
    leftOrthogonal hf.1 ((⊤ : Submodule Rᵐᵒᵖ N) : Set N) = ⊥ := by
  simpa using hf.leftOrthogonal_univ

end IsNondegeneratePairing

end NondegeneratePairing

/-! ### 3. Finite coordinate sum pairings and the regular multiplication pairing -/

section PiPairing

/-- Coordinatewise finite-sum pairing `(α, β) ↦ ∑ i : Ω, f (α i) (β i)` on `(Ω → M) × (Ω → N)`. -/
def piPairing (Ω : Type*) [Fintype Ω] {R : Type u} {M : Type v} {N : Type w} [AddCommMonoid R]
    (f : M → N → R) (α : Ω → M) (β : Ω → N) : R :=
  ∑ i : Ω, f (α i) (β i)

/-- Definitional expansion of `Ring.piPairing`. -/
theorem piPairing_def (Ω : Type*) [Fintype Ω] {R : Type u} {M : Type v} {N : Type w}
    [AddCommMonoid R] (f : M → N → R) :
    piPairing Ω f = fun α β ↦ ∑ i : Ω, f (α i) (β i) := by rfl

@[simp, grind =]
theorem piPairing_apply (Ω : Type*) [Fintype Ω] {R : Type u} {M : Type v} {N : Type w}
    [AddCommMonoid R] (f : M → N → R) (α : Ω → M) (β : Ω → N) :
    piPairing Ω f α β = ∑ i : Ω, f (α i) (β i) := by rfl

variable {R : Type u} {M : Type v} {N : Type w} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N] {f : M → N → R}

/-- Coordinatewise finite-sum pairing `Ring.piPairing Ω f` inherits `(R, R)`-bilinearity. -/
theorem IsBilinearPairing.piPairing {Ω : Type*} [Fintype Ω] (hf : IsBilinearPairing R f) :
    IsBilinearPairing R (Ring.piPairing Ω f) where
  add_left α₁ α₂ β := by
    simp only [piPairing_apply, Pi.add_apply, hf.add_left, Finset.sum_add_distrib]
  add_right α β₁ β₂ := by
    simp only [piPairing_apply, Pi.add_apply, hf.add_right, Finset.sum_add_distrib]
  smul_smul a b α β := by
    simp only [piPairing_apply, Pi.smul_apply, hf.smul_smul, Finset.mul_sum, Finset.sum_mul]

/-- Coordinatewise finite-sum pairing `Ring.piPairing Ω f` inherits nondegeneracy. -/
theorem IsNondegeneratePairing.piPairing {Ω : Type*} [Fintype Ω]
    (hf : IsNondegeneratePairing R f) :
    IsNondegeneratePairing R (Ring.piPairing Ω f) := by
  classical
  refine ⟨hf.1.piPairing, fun β hβ ↦ funext fun i₀ ↦ hf.2.1 (β i₀) fun x ↦ ?_,
    fun α hα ↦ funext fun i₀ ↦ hf.2.2 (α i₀) fun y ↦ ?_⟩
  · have h := hβ (Pi.single i₀ x)
    rw [piPairing_apply, Fintype.sum_eq_single i₀] at h
    · simpa using h
    · intro i hi
      rw [Pi.single_eq_of_ne hi, hf.1.zero_left]
  · have h := hα (Pi.single i₀ y)
    rw [piPairing_apply, Fintype.sum_eq_single i₀] at h
    · simpa using h
    · intro i hi
      rw [Pi.single_eq_of_ne hi, hf.1.zero_right]

/-- Right orthogonal of a coordinatewise product submodule `Submodule.pi Set.univ E` under
`Ring.piPairing Ω f` equals the coordinatewise product of the factor right orthogonals. -/
theorem rightOrthogonal_piPairing {Ω : Type*} [Fintype Ω] (hf : IsBilinearPairing R f)
    (E : Ω → Submodule R M) :
    rightOrthogonal hf.piPairing (Submodule.pi Set.univ E : Set (Ω → M)) =
      Submodule.pi Set.univ (fun i ↦ rightOrthogonal hf (E i : Set M)) := by
  classical
  ext β
  simp only [mem_rightOrthogonal, SetLike.mem_coe, Submodule.mem_pi, Set.mem_univ, forall_const,
    piPairing_apply]
  refine ⟨fun h i₀ x hx ↦ ?_, fun h α hα ↦ Finset.sum_eq_zero fun i _ ↦ h i (α i) (hα i)⟩
  have hsingle : ∀ i : Ω, (Pi.single i₀ x : Ω → M) i ∈ E i := fun i ↦ by
    rcases eq_or_ne i i₀ with rfl | hi
    · simpa using hx
    · rw [Pi.single_eq_of_ne hi]; exact (E i).zero_mem
  have hsum := h (Pi.single i₀ x) hsingle
  rw [Fintype.sum_eq_single i₀] at hsum
  · simpa using hsum
  · intro i hi
    rw [Pi.single_eq_of_ne hi, hf.zero_left]

/-- Left orthogonal of a coordinatewise product submodule `Submodule.pi Set.univ F` under
`Ring.piPairing Ω f` equals the coordinatewise product of the factor left orthogonals. -/
theorem leftOrthogonal_piPairing {Ω : Type*} [Fintype Ω] (hf : IsBilinearPairing R f)
    (F : Ω → Submodule Rᵐᵒᵖ N) :
    leftOrthogonal hf.piPairing (Submodule.pi Set.univ F : Set (Ω → N)) =
      Submodule.pi Set.univ (fun i ↦ leftOrthogonal hf (F i : Set N)) := by
  classical
  ext α
  simp only [mem_leftOrthogonal, SetLike.mem_coe, Submodule.mem_pi, Set.mem_univ, forall_const,
    piPairing_apply]
  refine ⟨fun h i₀ y hy ↦ ?_, fun h β hβ ↦ Finset.sum_eq_zero fun i _ ↦ h i (β i) (hβ i)⟩
  have hsingle : ∀ i : Ω, (Pi.single i₀ y : Ω → N) i ∈ F i := fun i ↦ by
    rcases eq_or_ne i i₀ with rfl | hi
    · simpa using hy
    · rw [Pi.single_eq_of_ne hi]; exact (F i).zero_mem
  have hsum := h (Pi.single i₀ y) hsingle
  rw [Fintype.sum_eq_single i₀] at hsum
  · simpa using hsum
  · intro i hi
    rw [Pi.single_eq_of_ne hi, hf.zero_right]

end PiPairing

section MulPairing

/-- The canonical multiplication pairing `(a, b) ↦ a * b` on a ring `R`, viewing the first
argument in the left regular `R`-module and the second in the right regular `Rᵐᵒᵖ`-module. -/
def mulPairing (R : Type u) [Ring R] (a b : R) : R := a * b

/-- Definitional expansion of `Ring.mulPairing`. -/
theorem mulPairing_def (R : Type u) [Ring R] : mulPairing R = fun a b ↦ a * b := by rfl

@[simp, grind =]
theorem mulPairing_apply (R : Type u) [Ring R] (a b : R) : mulPairing R a b = a * b := by rfl

/-- Ring multiplication `Ring.mulPairing R` is an `(R, R)`-bilinear pairing. -/
theorem isBilinearPairing_mulPairing (R : Type u) [Ring R] :
    IsBilinearPairing R (mulPairing R) where
  add_left u v x := add_mul u v x
  add_right u x y := mul_add u x y
  smul_smul a b u x := by
    simp only [mulPairing_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    simp only [mul_assoc]

/-- Ring multiplication `Ring.mulPairing R` on any unital ring `R` is nondegenerate. -/
theorem isNondegeneratePairing_mulPairing (R : Type u) [Ring R] :
    IsNondegeneratePairing R (mulPairing R) :=
  ⟨isBilinearPairing_mulPairing R,
    fun y hy ↦ by simpa using hy 1,
    fun x hx ↦ by simpa using hx 1⟩

/-- The right orthogonal of `S : Set R` under `Ring.mulPairing R` coincides with
`Ring.rightAnnihilator S`. -/
@[simp]
theorem rightOrthogonal_mulPairing {R : Type u} [Ring R]
    (hf : IsBilinearPairing R (mulPairing R)) (S : Set R) :
    rightOrthogonal hf S = rightAnnihilator S := by
  ext x; simp

/-- The left orthogonal of `S : Set R` under `Ring.mulPairing R` coincides with
`Ring.leftAnnihilator S`. -/
@[simp]
theorem leftOrthogonal_mulPairing {R : Type u} [Ring R]
    (hf : IsBilinearPairing R (mulPairing R)) (S : Set R) :
    leftOrthogonal hf S = leftAnnihilator S := by
  ext x; simp

end MulPairing

end Ring

/-! ### 4. Anderson--Fuller / Curtis--Reiner duality over quasi-Frobenius rings -/

section DualLength

private theorem isSimpleModule_dual_of_isSimpleModule {R : Type u} {S : Type v} [Ring R]
    [Ring.IsQuasiFrobenius R] [AddCommGroup S] [Module R S] [hS : IsSimpleModule R S] :
    IsSimpleModule Rᵐᵒᵖ (S →ₗ[R] R) := by
  have : IsArtinianRing R := Ring.IsQuasiFrobenius.isArtinianRing
  have : Nontrivial S := hS.nontrivial
  have hnt : Nontrivial (S →ₗ[R] R) := by
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
    obtain ⟨φ, hφ⟩ := Ring.exists_linearMap_apply_ne_zero R hs₀
    exact ⟨0, φ, fun h ↦ hφ (LinearMap.congr_fun h.symm s₀)⟩
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨hnt, fun φ hφ ψ ↦ ?_⟩
  have hφ_inj : Function.Injective φ := φ.injective_or_eq_zero.resolve_right hφ
  obtain ⟨g, hg⟩ := (Ring.IsLeftSelfInjective.baer_self (R := R)).extension_property φ hφ_inj ψ
  refine ⟨MulOpposite.op (g 1), LinearMap.ext fun s ↦ ?_⟩
  change φ s * g 1 = ψ s
  rw [← smul_eq_mul, ← g.map_smul, smul_eq_mul, mul_one, ← LinearMap.comp_apply, hg]

/-- Over a quasi-Frobenius ring `R`, the right `R`-module dual `X →ₗ[R] R` of any finite-length
left `R`-module `X` has right composition length equal to `Module.length R X`. -/
theorem Module.length_dual_eq {R : Type u} {X : Type v} [Ring R] [Ring.IsQuasiFrobenius R]
    [AddCommGroup X] [Module R X] (hX : IsFiniteLength R X) :
    Module.length Rᵐᵒᵖ (X →ₗ[R] R) = Module.length R X := by
  induction hX with
  | of_subsingleton => simp
  | @of_simple_quotient X _ _ K hS _ ih =>
    let i : ((X ⧸ K) →ₗ[R] R) →ₗ[Rᵐᵒᵖ] (X →ₗ[R] R) := K.mkQ.lcomp Rᵐᵒᵖ R
    let p : (X →ₗ[R] R) →ₗ[Rᵐᵒᵖ] (K →ₗ[R] R) := K.subtype.lcomp Rᵐᵒᵖ R
    have hi : Function.Injective i := LinearMap.lcomp_injective_of_surjective _ K.mkQ_surjective
    have hp : Function.Surjective p := fun g ↦
      (Ring.IsLeftSelfInjective.baer_self (R := R)).extension_property
        K.subtype K.injective_subtype g
    have hex : Function.Exact i p := fun f ↦
      ⟨fun hf ↦
        have hker : K ≤ LinearMap.ker f := fun x hx ↦ LinearMap.congr_fun hf ⟨x, hx⟩
        ⟨K.liftQ f hker, K.liftQ_mkQ f hker⟩,
       by rintro ⟨g, rfl⟩; ext x; simp [i, p, (Submodule.Quotient.mk_eq_zero K).mpr x.property]⟩
    have : IsSimpleModule Rᵐᵒᵖ ((X ⧸ K) →ₗ[R] R) :=
      @isSimpleModule_dual_of_isSimpleModule R (X ⧸ K) _ _ _ _ hS
    rw [Module.length_eq_add_of_exact i p hi hp hex,
      Module.length_eq_add_of_exact K.subtype K.mkQ K.injective_subtype K.mkQ_surjective
        (LinearMap.exact_subtype_mkQ K),
      ih, Module.length_eq_one_iff.mpr inferInstance,
      (@Module.length_eq_one_iff R (X ⧸ K) _ _ _).mpr hS, add_comm]

/-- Over a quasi-Frobenius ring `R`, `X →ₗ[R] R` has finite right composition length whenever `X`
has finite left composition length. -/
theorem IsFiniteLength.dual {R : Type u} {X : Type v} [Ring R] [Ring.IsQuasiFrobenius R]
    [AddCommGroup X] [Module R X] (hX : IsFiniteLength R X) :
    IsFiniteLength Rᵐᵒᵖ (X →ₗ[R] R) :=
  Module.length_ne_top_iff.mp
    (by rw [Module.length_dual_eq hX]; exact Module.length_ne_top_iff.mpr hX)

/-- Natural-number composition length equality for `X →ₗ[R] R` over a quasi-Frobenius ring `R`. -/
theorem Module.toNat_length_dual_eq {R : Type u} {X : Type v} [Ring R] [Ring.IsQuasiFrobenius R]
    [AddCommGroup X] [Module R X] (hX : IsFiniteLength R X) :
    (Module.length Rᵐᵒᵖ (X →ₗ[R] R)).toNat = (Module.length R X).toNat :=
  congrArg ENat.toNat (Module.length_dual_eq hX)

/-- Over a quasi-Frobenius ring `R`, the left `R`-module dual `Y →ₗ[Rᵐᵒᵖ] R` of any finite-length
right `R`-module `Y` has left composition length equal to `Module.length Rᵐᵒᵖ Y`. -/
theorem Module.length_opDual_eq {R : Type u} {Y : Type v} [Ring R] [Ring.IsQuasiFrobenius R]
    [AddCommGroup Y] [Module Rᵐᵒᵖ Y] (hY : IsFiniteLength Rᵐᵒᵖ Y) :
    Module.length R (Y →ₗ[Rᵐᵒᵖ] R) = Module.length Rᵐᵒᵖ Y := by
  let e := TauCeti.opDualCodomainEquiv R Y
  have : RingHomSurjective (RingHomClass.toRingHom (RingEquiv.opOp R)) :=
    ⟨(RingEquiv.opOp R).surjective⟩
  exact (LinearMap.length_eq_of_bijective e.toLinearMap e.bijective).trans
    (Module.length_dual_eq (R := Rᵐᵒᵖ) hY)

/-- Over a quasi-Frobenius ring `R`, `Y →ₗ[Rᵐᵒᵖ] R` has finite left composition length whenever
`Y` has finite right composition length. -/
theorem IsFiniteLength.opDual {R : Type u} {Y : Type v} [Ring R] [Ring.IsQuasiFrobenius R]
    [AddCommGroup Y] [Module Rᵐᵒᵖ Y] (hY : IsFiniteLength Rᵐᵒᵖ Y) :
    IsFiniteLength R (Y →ₗ[Rᵐᵒᵖ] R) :=
  Module.length_ne_top_iff.mp
    (by rw [Module.length_opDual_eq hY]; exact Module.length_ne_top_iff.mpr hY)

/-- Natural-number composition length equality for `Y →ₗ[Rᵐᵒᵖ] R` over a quasi-Frobenius ring
`R`. -/
theorem Module.toNat_length_opDual_eq {R : Type u} {Y : Type v} [Ring R] [Ring.IsQuasiFrobenius R]
    [AddCommGroup Y] [Module Rᵐᵒᵖ Y] (hY : IsFiniteLength Rᵐᵒᵖ Y) :
    (Module.length R (Y →ₗ[Rᵐᵒᵖ] R)).toNat = (Module.length Rᵐᵒᵖ Y).toNat :=
  congrArg ENat.toNat (Module.length_opDual_eq hY)

/-- Over any quasi-Frobenius ring `R`, the left regular composition length `Module.length R R`
equals the right regular composition length `Module.length Rᵐᵒᵖ R`. -/
theorem Module.length_self_eq_length_op_self (R : Type u) [Ring R] [Ring.IsQuasiFrobenius R] :
    Module.length R R = Module.length Rᵐᵒᵖ R := by
  have : IsArtinianRing R := Ring.IsQuasiFrobenius.isArtinianRing
  have hfin : IsFiniteLength R R := (isArtinianRing_iff_isFiniteLength R).mp inferInstance
  let e : (R →ₗ[R] R) ≃ₗ[Rᵐᵒᵖ] R :=
    { toFun := fun φ ↦ φ 1
      invFun := fun r ↦ LinearMap.mulRight R r
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun φ ↦ LinearMap.ext fun x ↦ by simpa using (φ.map_smul x 1).symm
      right_inv := fun r ↦ one_mul r }
  exact (Module.length_dual_eq hfin).symm.trans
    (LinearMap.length_eq_of_bijective e.toLinearMap e.bijective)

/-- Natural-number equality `(Module.length R R).toNat = (Module.length Rᵐᵒᵖ R).toNat` over a
quasi-Frobenius ring `R`. -/
theorem Module.toNat_length_self_eq_toNat_length_op_self (R : Type u) [Ring R]
    [Ring.IsQuasiFrobenius R] :
    (Module.length R R).toNat = (Module.length Rᵐᵒᵖ R).toNat :=
  congrArg ENat.toNat (Module.length_self_eq_length_op_self R)

end DualLength

namespace Ring

section QuasiFrobeniusPairingDuality

variable {R : Type u} {M : Type v} {N : Type w} [Ring R] [IsQuasiFrobenius R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module Rᵐᵒᵖ N] {f : M → N → R}

private theorem lcomp_opDual_surjective (B : Submodule Rᵐᵒᵖ N) :
    Function.Surjective (B.subtype.lcomp R R : (N →ₗ[Rᵐᵒᵖ] R) →ₗ[R] (B →ₗ[Rᵐᵒᵖ] R)) := fun g ↦ by
  let g' : B →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := (MulOpposite.opLinearEquiv Rᵐᵒᵖ).toLinearMap ∘ₗ g
  obtain ⟨G', hG'⟩ :=
    (IsLeftSelfInjective.baer_self (R := Rᵐᵒᵖ)).extension_property
      B.subtype B.injective_subtype g'
  refine ⟨(MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm.toLinearMap ∘ₗ G', LinearMap.ext fun b ↦ ?_⟩
  exact congrArg MulOpposite.unop (LinearMap.congr_fun hG' b)

/-- Under a nondegenerate `(R, R)`-bilinear pairing between finite-length modules `M` and `N` over
a quasi-Frobenius ring `R`, `Module.length R M = Module.length Rᵐᵒᵖ N`. -/
theorem IsNondegeneratePairing.length_eq (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) :
    Module.length R M = Module.length Rᵐᵒᵖ N :=
  le_antisymm
    ((Module.length_le_of_injective hf.1.toRightDual hf.toRightDual_injective).trans_eq
      (Module.length_opDual_eq hN))
    ((Module.length_le_of_injective hf.1.toLeftDual hf.toLeftDual_injective).trans_eq
      (Module.length_dual_eq hM))

/-- Natural-number composition length equality `(Module.length R M).toNat =
(Module.length Rᵐᵒᵖ N).toNat` for a nondegenerate pairing over a quasi-Frobenius ring `R`. -/
theorem IsNondegeneratePairing.toNat_length_eq (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) :
    (Module.length R M).toNat = (Module.length Rᵐᵒᵖ N).toNat :=
  congrArg ENat.toNat (hf.length_eq hM hN)

/-- Under a nondegenerate `(R, R)`-bilinear pairing between finite-length modules `M` and `N` over
a quasi-Frobenius ring `R`, `hf.1.toLeftDual : N →ₗ[Rᵐᵒᵖ] (M →ₗ[R] R)` is bijective. -/
theorem IsNondegeneratePairing.toLeftDual_bijective (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) :
    Function.Bijective hf.1.toLeftDual :=
  ⟨hf.toLeftDual_injective,
    TauCeti.surjective_of_injective_of_length_eq hf.toLeftDual_injective
      (Module.length_ne_top_iff.mpr hN)
      ((hf.length_eq hM hN).symm.trans (Module.length_dual_eq hM).symm)⟩

/-- Under a nondegenerate `(R, R)`-bilinear pairing between finite-length modules `M` and `N` over
a quasi-Frobenius ring `R`, `hf.1.toRightDual : M →ₗ[R] (N →ₗ[Rᵐᵒᵖ] R)` is bijective. -/
theorem IsNondegeneratePairing.toRightDual_bijective (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) :
    Function.Bijective hf.1.toRightDual :=
  ⟨hf.toRightDual_injective,
    TauCeti.surjective_of_injective_of_length_eq hf.toRightDual_injective
      (Module.length_ne_top_iff.mpr hM)
      ((hf.length_eq hM hN).trans (Module.length_opDual_eq hN).symm)⟩

/-- Complementary `ℕ∞` composition length law for `Ring.rightOrthogonal` under a nondegenerate
pairing over a quasi-Frobenius ring `R`:
$\mathrm{len}_{R^{\mathrm{op}}}(A^\perp) + \mathrm{len}_R(A) = \mathrm{len}_R(M)$. -/
theorem length_rightOrthogonal_add (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (A : Submodule R M) :
    Module.length Rᵐᵒᵖ (rightOrthogonal hf.1 (A : Set M)) + Module.length R A =
      Module.length R M := by
  let p : N →ₗ[Rᵐᵒᵖ] (A →ₗ[R] R) := (A.subtype.lcomp Rᵐᵒᵖ R) ∘ₗ hf.1.toLeftDual
  have hp_surj : Function.Surjective p := fun g ↦ by
    obtain ⟨h, hh⟩ := (IsLeftSelfInjective.baer_self (R := R)).extension_property
      A.subtype A.injective_subtype g
    obtain ⟨y, hy⟩ := (hf.toLeftDual_bijective hM hN).2 h
    exact ⟨y, by change (hf.1.toLeftDual y) ∘ₗ A.subtype = g; rw [hy, hh]⟩
  have hker : LinearMap.ker p = rightOrthogonal hf.1 (A : Set M) := by
    ext y; simp [p, LinearMap.ext_iff]
  have hex : Function.Exact (rightOrthogonal hf.1 (A : Set M)).subtype p := by
    rw [← hker]; exact LinearMap.exact_subtype_ker_map p
  have hA : IsFiniteLength R A := IsFiniteLength.of_injective hM A.injective_subtype
  calc Module.length Rᵐᵒᵖ (rightOrthogonal hf.1 (A : Set M)) + Module.length R A
      = Module.length Rᵐᵒᵖ (rightOrthogonal hf.1 (A : Set M)) +
          Module.length Rᵐᵒᵖ (A →ₗ[R] R) := by
        rw [Module.length_dual_eq hA]
    _ = Module.length Rᵐᵒᵖ N :=
        (Module.length_eq_add_of_exact (rightOrthogonal hf.1 (A : Set M)).subtype p
          (Submodule.injective_subtype _) hp_surj hex).symm
    _ = Module.length R M := (hf.length_eq hM hN).symm

/-- Natural-number right orthogonal length formula:
`(Module.length Rᵐᵒᵖ (rightOrthogonal hf.1 A)).toNat = (Module.length R M).toNat -
(Module.length R A).toNat`. -/
theorem toNat_length_rightOrthogonal (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (A : Submodule R M) :
    (Module.length Rᵐᵒᵖ (rightOrthogonal hf.1 (A : Set M))).toNat =
      (Module.length R M).toNat - (Module.length R A).toNat := by
  have hperp_ne : Module.length Rᵐᵒᵖ (rightOrthogonal hf.1 (A : Set M)) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (IsFiniteLength.of_injective hN (rightOrthogonal hf.1 (A : Set M)).injective_subtype)
  have hA_ne : Module.length R A ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (IsFiniteLength.of_injective hM A.injective_subtype)
  have hadd := congrArg ENat.toNat (length_rightOrthogonal_add hf hM hN A)
  rw [ENat.toNat_add hperp_ne hA_ne] at hadd
  omega

/-- Complementary `ℕ∞` composition length law for `Ring.leftOrthogonal` under a nondegenerate
pairing over a quasi-Frobenius ring `R`:
$\mathrm{len}_R({}^\perp B) + \mathrm{len}_{R^{\mathrm{op}}}(B) =
\mathrm{len}_{R^{\mathrm{op}}}(N)$. -/
theorem length_leftOrthogonal_add (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (B : Submodule Rᵐᵒᵖ N) :
    Module.length R (leftOrthogonal hf.1 (B : Set N)) + Module.length Rᵐᵒᵖ B =
      Module.length Rᵐᵒᵖ N := by
  let q : M →ₗ[R] (B →ₗ[Rᵐᵒᵖ] R) := (B.subtype.lcomp R R) ∘ₗ hf.1.toRightDual
  have hq_surj : Function.Surjective q := fun g ↦ by
    obtain ⟨h, hh⟩ := lcomp_opDual_surjective B g
    obtain ⟨x, hx⟩ := (hf.toRightDual_bijective hM hN).2 h
    exact ⟨x, by change B.subtype.lcomp R R (hf.1.toRightDual x) = g; rw [hx, hh]⟩
  have hker : LinearMap.ker q = leftOrthogonal hf.1 (B : Set N) := by
    ext x; simp [q, LinearMap.ext_iff]
  have hex : Function.Exact (leftOrthogonal hf.1 (B : Set N)).subtype q := by
    rw [← hker]; exact LinearMap.exact_subtype_ker_map q
  have hB : IsFiniteLength Rᵐᵒᵖ B := IsFiniteLength.of_injective hN B.injective_subtype
  calc Module.length R (leftOrthogonal hf.1 (B : Set N)) + Module.length Rᵐᵒᵖ B
      = Module.length R (leftOrthogonal hf.1 (B : Set N)) +
          Module.length R (B →ₗ[Rᵐᵒᵖ] R) := by
        rw [Module.length_opDual_eq hB]
    _ = Module.length R M :=
        (Module.length_eq_add_of_exact (leftOrthogonal hf.1 (B : Set N)).subtype q
          (Submodule.injective_subtype _) hq_surj hex).symm
    _ = Module.length Rᵐᵒᵖ N := hf.length_eq hM hN

/-- Natural-number left orthogonal length formula:
`(Module.length R (leftOrthogonal hf.1 B)).toNat = (Module.length Rᵐᵒᵖ N).toNat -
(Module.length Rᵐᵒᵖ B).toNat`. -/
theorem toNat_length_leftOrthogonal (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (B : Submodule Rᵐᵒᵖ N) :
    (Module.length R (leftOrthogonal hf.1 (B : Set N))).toNat =
      (Module.length Rᵐᵒᵖ N).toNat - (Module.length Rᵐᵒᵖ B).toNat := by
  have hperp_ne : Module.length R (leftOrthogonal hf.1 (B : Set N)) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (IsFiniteLength.of_injective hM (leftOrthogonal hf.1 (B : Set N)).injective_subtype)
  have hB_ne : Module.length Rᵐᵒᵖ B ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (IsFiniteLength.of_injective hN B.injective_subtype)
  have hadd := congrArg ENat.toNat (length_leftOrthogonal_add hf hM hN B)
  rw [ENat.toNat_add hperp_ne hB_ne] at hadd
  omega

/-- **Double-orthogonal closure on left submodules** over a quasi-Frobenius ring:
${}^\perp(A^\perp) = A$. -/
theorem leftOrthogonal_rightOrthogonal (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (A : Submodule R M) :
    leftOrthogonal hf.1 (rightOrthogonal hf.1 (A : Set M) : Set N) = A := by
  have hle := le_leftOrthogonal_rightOrthogonal hf.1 A
  refine ((Submodule.toNat_length_eq_iff_of_le hM hle).mp ?_).symm
  rw [toNat_length_leftOrthogonal hf hM hN (rightOrthogonal hf.1 (A : Set M)),
    toNat_length_rightOrthogonal hf hM hN A, ← hf.toNat_length_eq hM hN]
  have hAM := Submodule.toNat_length_le hM A
  omega

/-- **Double-orthogonal closure on right submodules** over a quasi-Frobenius ring:
$({}^\perp B)^\perp = B$. -/
theorem rightOrthogonal_leftOrthogonal (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (B : Submodule Rᵐᵒᵖ N) :
    rightOrthogonal hf.1 (leftOrthogonal hf.1 (B : Set N) : Set M) = B := by
  have hle := le_rightOrthogonal_leftOrthogonal hf.1 B
  refine ((Submodule.toNat_length_eq_iff_of_le hN hle).mp ?_).symm
  rw [toNat_length_rightOrthogonal hf hM hN (leftOrthogonal hf.1 (B : Set N)),
    toNat_length_leftOrthogonal hf hM hN B, hf.toNat_length_eq hM hN]
  have hBN := Submodule.toNat_length_le hN B
  omega

/-- Bundled order anti-isomorphism `Submodule R M ≃o (Submodule Rᵐᵒᵖ N)ᵒᵈ` induced by a
nondegenerate `(R, R)`-bilinear pairing between finite-length modules over a quasi-Frobenius ring
`R`. -/
def IsNondegeneratePairing.orthogonalOrderIso (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) :
    Submodule R M ≃o (Submodule Rᵐᵒᵖ N)ᵒᵈ where
  toFun A := OrderDual.toDual (rightOrthogonal hf.1 (A : Set M))
  invFun B := leftOrthogonal hf.1 ((OrderDual.ofDual B : Submodule Rᵐᵒᵖ N) : Set N)
  left_inv A := leftOrthogonal_rightOrthogonal hf hM hN A
  right_inv B := OrderDual.toDual_inj.mpr
    (rightOrthogonal_leftOrthogonal hf hM hN (OrderDual.ofDual B))
  map_rel_iff' {A₁ A₂} := by
    change rightOrthogonal hf.1 (A₂ : Set M) ≤ rightOrthogonal hf.1 (A₁ : Set M) ↔ A₁ ≤ A₂
    rw [le_rightOrthogonal_iff, leftOrthogonal_rightOrthogonal hf hM hN A₂]

/-- Definitional expansion of `Ring.IsNondegeneratePairing.orthogonalOrderIso`. -/
theorem IsNondegeneratePairing.orthogonalOrderIso_def (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) :
    hf.orthogonalOrderIso hM hN =
      { toFun := fun A ↦ OrderDual.toDual (rightOrthogonal hf.1 (A : Set M))
        invFun := fun B ↦ leftOrthogonal hf.1 ((OrderDual.ofDual B : Submodule Rᵐᵒᵖ N) : Set N)
        left_inv := fun A ↦ leftOrthogonal_rightOrthogonal hf hM hN A
        right_inv := fun B ↦ OrderDual.toDual_inj.mpr
          (rightOrthogonal_leftOrthogonal hf hM hN (OrderDual.ofDual B))
        map_rel_iff' := by
          intro A₁ A₂
          change rightOrthogonal hf.1 (A₂ : Set M) ≤ rightOrthogonal hf.1 (A₁ : Set M) ↔ A₁ ≤ A₂
          rw [le_rightOrthogonal_iff, leftOrthogonal_rightOrthogonal hf hM hN A₂] } := by rfl

@[simp]
theorem IsNondegeneratePairing.orthogonalOrderIso_apply (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (A : Submodule R M) :
    hf.orthogonalOrderIso hM hN A = OrderDual.toDual (rightOrthogonal hf.1 (A : Set M)) := by rfl

@[simp]
theorem IsNondegeneratePairing.orthogonalOrderIso_symm_apply (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (B : (Submodule Rᵐᵒᵖ N)ᵒᵈ) :
    (hf.orthogonalOrderIso hM hN).symm B =
      leftOrthogonal hf.1 ((OrderDual.ofDual B : Submodule Rᵐᵒᵖ N) : Set N) := by rfl

/-- Over a quasi-Frobenius ring, `Ring.rightOrthogonal` sends binary intersections of left
submodules to sums of right submodules. -/
theorem rightOrthogonal_inf (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (A₁ A₂ : Submodule R M) :
    rightOrthogonal hf.1 ((A₁ ⊓ A₂ : Submodule R M) : Set M) =
      rightOrthogonal hf.1 (A₁ : Set M) ⊔ rightOrthogonal hf.1 (A₂ : Set M) :=
  OrderDual.toDual_inj.mp ((hf.orthogonalOrderIso hM hN).map_inf A₁ A₂)

/-- Over a quasi-Frobenius ring, `Ring.leftOrthogonal` sends binary intersections of right
submodules to sums of left submodules. -/
theorem leftOrthogonal_inf (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N) (B₁ B₂ : Submodule Rᵐᵒᵖ N) :
    leftOrthogonal hf.1 ((B₁ ⊓ B₂ : Submodule Rᵐᵒᵖ N) : Set N) =
      leftOrthogonal hf.1 (B₁ : Set N) ⊔ leftOrthogonal hf.1 (B₂ : Set N) :=
  (hf.orthogonalOrderIso hM hN).symm.map_sup
    (OrderDual.toDual B₁) (OrderDual.toDual B₂)

/-- **Signed intersection length balance identity**: for any `A : Submodule R M` and
`B : Submodule Rᵐᵒᵖ N` under a nondegenerate pairing between finite-length modules over a
quasi-Frobenius ring `R`,
$\mathrm{len}_R(A \cap {}^\perp B) - \mathrm{len}_{R^{\mathrm{op}}}(A^\perp \cap B) =
\mathrm{len}_R(A) - \mathrm{len}_{R^{\mathrm{op}}}(B)$. -/
theorem toNat_length_inf_leftOrthogonal_sub (hf : IsNondegeneratePairing R f)
    (hM : IsFiniteLength R M) (hN : IsFiniteLength Rᵐᵒᵖ N)
    (A : Submodule R M) (B : Submodule Rᵐᵒᵖ N) :
    ((Module.length R ↥(A ⊓ leftOrthogonal hf.1 (B : Set N))).toNat : ℤ) -
        ((Module.length Rᵐᵒᵖ ↥(rightOrthogonal hf.1 (A : Set M) ⊓ B)).toNat : ℤ) =
      ((Module.length R A).toNat : ℤ) - ((Module.length Rᵐᵒᵖ B).toNat : ℤ) := by
  have hsup : leftOrthogonal hf.1 ((rightOrthogonal hf.1 (A : Set M) ⊔ B : Submodule Rᵐᵒᵖ N) :
        Set N) = A ⊓ leftOrthogonal hf.1 (B : Set N) := by
    rw [leftOrthogonal_sup, leftOrthogonal_rightOrthogonal hf hM hN A]
  have h1 : (Module.length R ↥(A ⊓ leftOrthogonal hf.1 (B : Set N))).toNat =
      (Module.length Rᵐᵒᵖ N).toNat -
        (Module.length Rᵐᵒᵖ ↥(rightOrthogonal hf.1 (A : Set M) ⊔ B)).toNat := by
    rw [← hsup, toNat_length_leftOrthogonal hf hM hN]
  have h2 := Submodule.toNat_length_sup_add_inf hN (rightOrthogonal hf.1 (A : Set M)) B
  have h3 := toNat_length_rightOrthogonal hf hM hN A
  have h4 := hf.toNat_length_eq hM hN
  have hleA := Submodule.toNat_length_le hM A
  have hleSup := Submodule.toNat_length_le hN (rightOrthogonal hf.1 (A : Set M) ⊔ B)
  omega

end QuasiFrobeniusPairingDuality

/-! ### 5. Concrete non-semisimple and sharpness witnesses on `ZMod 4` and `ℤ` -/

section Witnesses

private theorem isSimpleModule_zmod_four_span_two :
    IsSimpleModule (ZMod 4) (Ideal.span {(2 : ZMod 4)} : Ideal (ZMod 4)) := by
  let I : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have hnt : Nontrivial I :=
    ⟨0, ⟨2, Ideal.mem_span_singleton_self 2⟩, fun h ↦ h20 (congrArg Subtype.val h).symm⟩
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨hnt, fun x hx y ↦ ?_⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.property
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp y.property
  have hx2 : x.val = 2 := by
    have hmul : ∀ c : ZMod 4, c * 2 = 0 ∨ c * 2 = 2 := by decide
    rcases hmul r with h0 | h2
    · exact False.elim (hx (Subtype.ext (hr.symm.trans h0)))
    · exact hr.symm.trans h2
  refine ⟨s, Subtype.ext ?_⟩
  change s * x.val = y.val
  rw [hx2, hs]

/-- In the non-semisimple quasi-Frobenius ring `ZMod 4`, the unique nontrivial proper ideal
`Ideal.span {2}` has composition length `1`. -/
theorem toNat_length_zmod_four_span_two :
    (Module.length (ZMod 4) (Ideal.span {(2 : ZMod 4)} : Ideal (ZMod 4))).toNat = 1 := by
  have : IsSimpleModule (ZMod 4) (Ideal.span {(2 : ZMod 4)} : Ideal (ZMod 4)) :=
    isSimpleModule_zmod_four_span_two
  rw [Module.length_eq_one_iff.mpr inferInstance]
  rfl

/-- Concrete non-semisimple quasi-Frobenius pairing witness on `ZMod 4`: `ZMod 4` is
quasi-Frobenius and not semisimple, `mulPairing (ZMod 4)` is nondegenerate, `Ideal.span {2}` has
length `1` inside `ZMod 4` of length `2`, and double-orthogonal closure holds on
`Ideal.span {2}`. -/
theorem zmod_four_mulPairing_witness :
    IsQuasiFrobenius (ZMod 4) ∧
      ¬ IsSemisimpleRing (ZMod 4) ∧
      IsNondegeneratePairing (ZMod 4) (mulPairing (ZMod 4)) ∧
      (Module.length (ZMod 4) (Ideal.span {(2 : ZMod 4)} : Ideal (ZMod 4))).toNat = 1 ∧
      (Module.length (ZMod 4) (ZMod 4)).toNat = 2 ∧
      leftOrthogonal (isBilinearPairing_mulPairing (ZMod 4))
        (rightOrthogonal (isBilinearPairing_mulPairing (ZMod 4))
          ((Ideal.span {(2 : ZMod 4)} : Ideal (ZMod 4)) : Set (ZMod 4)) : Set (ZMod 4)) =
        Ideal.span {(2 : ZMod 4)} := by
  have hfinL : IsFiniteLength (ZMod 4) (ZMod 4) :=
    (isArtinianRing_iff_isFiniteLength (ZMod 4)).mp inferInstance
  have hfinR : IsFiniteLength (ZMod 4)ᵐᵒᵖ (ZMod 4) :=
    (MulOpposite.opLinearEquiv (ZMod 4)ᵐᵒᵖ).symm.isFiniteLength
      ((isArtinianRing_iff_isFiniteLength (ZMod 4)ᵐᵒᵖ).mp inferInstance)
  let I : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  have hnd := isNondegeneratePairing_mulPairing (ZMod 4)
  have hImax : I.IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ ?_, fun J x _ hxI hxJ ↦ ?_⟩
    · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h1
      have hno : ∀ c : ZMod 4, c * 2 ≠ 1 := by decide
      exact hno r hr
    · have hor : ∀ c : ZMod 4, (∃ r : ZMod 4, r * 2 = c) ∨ c * c = 1 := by decide
      rcases hor x with ⟨r, hr⟩ | hsq
      · exact False.elim (hxI (Ideal.mem_span_singleton'.mpr ⟨r, hr⟩))
      · exact hsq ▸ J.mul_mem_left x hxJ
  have hISimple : IsSimpleModule (ZMod 4) I := isSimpleModule_zmod_four_span_two
  have hQSimple : IsSimpleModule (ZMod 4) (ZMod 4 ⧸ I) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hImax)
  have hlen4 : (Module.length (ZMod 4) (ZMod 4)).toNat = 2 := by
    rw [Module.length_eq_add_of_exact I.subtype I.mkQ I.injective_subtype I.mkQ_surjective
        (LinearMap.exact_subtype_mkQ I),
      Module.length_eq_one_iff.mpr hISimple, Module.length_eq_one_iff.mpr hQSimple]
    rfl
  exact ⟨inferInstance, isQuasiFrobenius_zmod_four_and_not_isSemisimpleRing.2, hnd,
    toNat_length_zmod_four_span_two, hlen4, leftOrthogonal_rightOrthogonal hnd hfinL hfinR I⟩

/-- Sharpness witness on `ℤ`: `Ring.mulPairing ℤ` is nondegenerate, yet double-orthogonal closure
fails for `Ideal.span {(2 : ℤ)}` because `ℤ` is neither Artinian nor self-injective. -/
theorem leftOrthogonal_rightOrthogonal_int_span_two_ne :
    IsNondegeneratePairing ℤ (mulPairing ℤ) ∧
      leftOrthogonal (isBilinearPairing_mulPairing ℤ)
        (rightOrthogonal (isBilinearPairing_mulPairing ℤ)
          ((Ideal.span {(2 : ℤ)} : Ideal ℤ) : Set ℤ) : Set ℤ) ≠
        Ideal.span {(2 : ℤ)} := by
  refine ⟨isNondegeneratePairing_mulPairing ℤ, ?_⟩
  rw [rightOrthogonal_mulPairing, leftOrthogonal_mulPairing]
  exact leftAnnihilator_rightAnnihilator_int_span_two_ne

end Witnesses

end Ring
