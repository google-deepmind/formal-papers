module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.DirectSum.HomogeneousExtend
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.Module.GradedModule.HomogeneousPart
public import TauCeti.LinearAlgebra.Graded.LinearMap

import TauCeti.LinearAlgebra.LinearMap.EqOn

/-!
# Homogeneous Map Parts, Hom Direct-Sum Decompositions, and Graded Endomorphism Algebras

This module extends the degree-homogeneous linear map infrastructure of
`TauCeti.LinearAlgebra.Graded.LinearMap` and `TauCeti.Algebra.Module.GradedModule.HomogeneousPart`
from integer-indexed `InternalGrading` carriers to arbitrary degree types and
`DirectSum.Decomposition` families:

1. **Homogeneous map parts (`TauCeti.LinearMap.homogeneousPart`)**: for any semiring `R`, decidable
   index type `ι` with `+`, and internal decompositions `ℳ : ι → Submodule R M` and
   `𝓝 : ι → Submodule R N`, we assemble the degree-`r` part of `f : M →ₗ[R] N`, establish its
   projection, orthogonality, additive/group/scalar linearity, and composition-shift calculus,
   construct the `R`-linear retraction `TauCeti.LinearMap.homogeneousPartProj`, and bridge to
   `TauCeti.InternalGrading.homogeneousPart`.
2. **Independence and internal direct-sum decompositions of Hom**: we prove
   `TauCeti.LinearMap.iSupIndep_homogeneousSubmodule` over left-cancellative degree monoids, prove
   finite support and `DirectSum.IsInternal` under source finite generation or finite piece support,
   and exhibit sharpness on `⨁ _ : ℤ, ℤ` via `TauCeti.LinearMap.sumToZeroEnd`.
3. **Graded endomorphism monoids and algebras**: on `Module.End R M`, the submodules
   `LinearMap.homogeneousSubmodule 𝒜 𝒜` carry `SetLike.GradedOne`, `SetLike.GradedMul`,
   `SetLike.GradedMonoid`, and `SetLike.GradedSMul` instances over commutative degree monoids, and
   `GradedAlgebra` structures under source finite generation or finite piece support.

## Main declarations

- `TauCeti.LinearMap.homogeneousPart`, `TauCeti.LinearMap.homogeneousPartProj`,
  `TauCeti.LinearMap.homogeneousPart_eq_internalGrading`.
- `TauCeti.LinearMap.iSupIndep_homogeneousSubmodule`,
  `TauCeti.LinearMap.coe_decompose_homogeneousSubmodule`,
  `TauCeti.LinearMap.isInternal_homogeneousSubmodule_of_finite`,
  `TauCeti.LinearMap.isInternal_homogeneousSubmodule_of_finite_piece`,
  `TauCeti.LinearMap.sumToZeroEnd`,
  `TauCeti.LinearMap.sumToZeroEnd_notMem_iSup_homogeneousSubmodule_summand_int`,
  `TauCeti.LinearMap.not_isInternal_homogeneousSubmodule_summand_int`.
- `TauCeti.LinearMap.instGradedOneHomogeneousSubmoduleEnd`,
  `TauCeti.LinearMap.instGradedMulHomogeneousSubmoduleEnd`,
  `TauCeti.LinearMap.instGradedMonoidHomogeneousSubmoduleEnd`,
  `TauCeti.LinearMap.instGradedSMulHomogeneousSubmoduleEnd`,
  `TauCeti.LinearMap.gradedAlgebraEndOfFinite`, `TauCeti.LinearMap.gradedAlgebraEndOfFinitePiece`.

## References

* R. García-Delgado, *Homogeneous quadratic Lie super algebras*, arXiv:2411.08830 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

namespace TauCeti.LinearMap

open _root_.LinearMap (IsHomogeneous isHomogeneous_def isHomogeneous_id homogeneousSubmodule
  mem_homogeneousSubmodule)

section Add

variable {R S ι M N : Type*} [Semiring R] [DecidableEq ι] [Add ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The degree-`r` homogeneous part of an `R`-linear map `f : M →ₗ[R] N` between modules equipped
with internal direct-sum decompositions `ℳ : ι → Submodule R M` and `𝓝 : ι → Submodule R N` over an
arbitrary additive index type `ι`. On each homogeneous piece `ℳ p`, it retains the degree-`p + r`
component of `f`. -/
noncomputable def homogeneousPart (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (f : M →ₗ[R] N) (r : ι) : M →ₗ[R] N :=
  DirectSum.homogeneousExtend ℳ fun p ↦
    (TauCeti.homogeneousComponent 𝓝 (p + r)).comp (f.comp (ℳ p).subtype)

/-- Definitional characterization of `TauCeti.LinearMap.homogeneousPart` via
`DirectSum.homogeneousExtend` and `TauCeti.homogeneousComponent`. -/
theorem homogeneousPart_def (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (f : M →ₗ[R] N) (r : ι) :
    homogeneousPart ℳ 𝓝 f r = DirectSum.homogeneousExtend ℳ fun p ↦
      (TauCeti.homogeneousComponent 𝓝 (p + r)).comp (f.comp (ℳ p).subtype) :=
  (rfl)

/-- Restricting `homogeneousPart ℳ 𝓝 f r` to `ℳ p` composes `f` on `ℳ p` with the `(p + r)`-th
component projection on `N`. -/
@[simp]
theorem homogeneousPart_comp_subtype (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (f : M →ₗ[R] N) (r p : ι) :
    (homogeneousPart ℳ 𝓝 f r).comp (ℳ p).subtype =
      (TauCeti.homogeneousComponent 𝓝 (p + r)).comp (f.comp (ℳ p).subtype) :=
  _root_.LinearMap.ext fun x ↦ DirectSum.homogeneousExtend_coe ℳ _ x

/-- Evaluating `homogeneousPart ℳ 𝓝 f r` on `x ∈ ℳ p` extracts the degree-`(p + r)` component of
`f x`. -/
theorem homogeneousPart_apply_of_mem (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝]
    (f : M →ₗ[R] N) (r : ι) {p : ι} {x : M} (hx : x ∈ ℳ p) :
    homogeneousPart ℳ 𝓝 f r x = (DirectSum.decompose 𝓝 (f x) (p + r) : N) := by
  rw [homogeneousPart_def, DirectSum.homogeneousExtend_of_mem ℳ _ hx]
  simp only [_root_.LinearMap.comp_apply, Submodule.coe_subtype, TauCeti.homogeneousComponent_apply]

/-- Evaluating `homogeneousPart ℳ 𝓝 f r` on `x : ℳ p` extracts the degree-`(p + r)` component of
`f x`. -/
@[simp, grind =]
theorem homogeneousPart_apply_coe (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (f : M →ₗ[R] N) (r : ι) {p : ι}
    (x : ℳ p) :
    homogeneousPart ℳ 𝓝 f r x = (DirectSum.decompose 𝓝 (f x) (p + r) : N) :=
  homogeneousPart_apply_of_mem ℳ 𝓝 f r x.property

/-- Extracting the degree-`r` homogeneous part is idempotent. -/
@[simp]
theorem homogeneousPart_homogeneousPart_same (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (f : M →ₗ[R] N) (r : ι) :
    homogeneousPart ℳ 𝓝 (homogeneousPart ℳ 𝓝 f r) r = homogeneousPart ℳ 𝓝 f r := by
  refine DirectSum.decompose_lhom_ext ℳ fun p ↦ _root_.LinearMap.ext fun x ↦ ?_
  simp only [_root_.LinearMap.comp_apply, Submodule.coe_subtype, homogeneousPart_apply_coe]
  exact DirectSum.decompose_of_mem_same 𝓝 (DirectSum.decompose 𝓝 (f x) (p + r)).property

/-- Every homogeneous part of the zero linear map is zero. -/
@[simp]
theorem homogeneousPart_zero (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (r : ι) :
    homogeneousPart ℳ 𝓝 (0 : M →ₗ[R] N) r = 0 := by
  refine DirectSum.decompose_lhom_ext ℳ fun p ↦ _root_.LinearMap.ext fun x ↦ ?_
  simp

/-- Taking the degree-`r` homogeneous part preserves addition of linear maps. -/
@[simp]
theorem homogeneousPart_add (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (f g : M →ₗ[R] N) (r : ι) :
    homogeneousPart ℳ 𝓝 (f + g) r = homogeneousPart ℳ 𝓝 f r + homogeneousPart ℳ 𝓝 g r := by
  refine DirectSum.decompose_lhom_ext ℳ fun p ↦ _root_.LinearMap.ext fun x ↦ ?_
  simp

/-- Taking the degree-`r` homogeneous part commutes with scalar multiplication by any semiring `S`
whose action on `N` commutes with `R` and preserves each target piece `𝓝 q` (in particular, `S = R`
over a commutative semiring `R`). -/
@[simp]
theorem homogeneousPart_smul [Semiring S] [Module S N] [SMulCommClass R S N]
    [SMulMemClass (Submodule R N) S N] (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (c : S) (f : M →ₗ[R] N) (r : ι) :
    homogeneousPart ℳ 𝓝 (c • f) r = c • homogeneousPart ℳ 𝓝 f r := by
  refine DirectSum.decompose_lhom_ext ℳ fun p ↦ _root_.LinearMap.ext fun x ↦ ?_
  simp only [_root_.LinearMap.comp_apply, Submodule.coe_subtype, _root_.LinearMap.smul_apply,
    homogeneousPart_apply_coe]
  exact (DirectSum.map_decompose_shift 𝓝 𝓝 (DistribSMul.toAddMonoidHom N c) id
    Function.injective_id (fun _ _ hy ↦ SMulMemClass.smul_mem c hy) (p + r) (f x)).symm

end Add

section AddGroupTarget

variable {R ι M N : Type*} [Ring R] [DecidableEq ι] [Add ι]
  [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]

/-- Taking the degree-`r` homogeneous part commutes with negation of linear maps. -/
@[simp]
theorem homogeneousPart_neg (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (f : M →ₗ[R] N) (r : ι) :
    homogeneousPart ℳ 𝓝 (-f) r = -homogeneousPart ℳ 𝓝 f r := by
  refine DirectSum.decompose_lhom_ext ℳ fun p ↦ _root_.LinearMap.ext fun x ↦ ?_
  simp

/-- Taking the degree-`r` homogeneous part preserves subtraction of linear maps. -/
@[simp]
theorem homogeneousPart_sub (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (f g : M →ₗ[R] N) (r : ι) :
    homogeneousPart ℳ 𝓝 (f - g) r = homogeneousPart ℳ 𝓝 f r - homogeneousPart ℳ 𝓝 g r := by
  rw [sub_eq_add_neg, homogeneousPart_add, homogeneousPart_neg, sub_eq_add_neg]

end AddGroupTarget

section AddMonoid

variable {R ι M N P : Type*} [Semiring R] [DecidableEq ι] [AddMonoid ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- The degree-`r` homogeneous part of `f` is homogeneous of degree `r`. -/
@[simp]
theorem isHomogeneous_homogeneousPart (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (f : M →ₗ[R] N) (r : ι) :
    IsHomogeneous (homogeneousPart ℳ 𝓝 f r) ℳ 𝓝 r := by
  rw [isHomogeneous_def]
  intro p x hx
  rw [homogeneousPart_apply_of_mem ℳ 𝓝 f r hx]
  exact (DirectSum.decompose 𝓝 (f x) (p + r)).property

/-- If `f` is already homogeneous of degree `r`, its degree-`r` homogeneous part equals `f`. -/
@[simp]
theorem homogeneousPart_eq_self {ℳ : ι → Submodule R M} {𝓝 : ι → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] {f : M →ₗ[R] N} {r : ι}
    (hf : IsHomogeneous f ℳ 𝓝 r) :
    homogeneousPart ℳ 𝓝 f r = f := by
  refine DirectSum.decompose_lhom_ext ℳ fun p ↦ _root_.LinearMap.ext fun x ↦ ?_
  simp only [_root_.LinearMap.comp_apply, Submodule.coe_subtype, homogeneousPart_apply_coe]
  exact DirectSum.decompose_of_mem_same 𝓝 (hf.map_mem x.property)

/-- A linear map equals its degree-`r` homogeneous part if and only if it is homogeneous of degree
`r`. -/
@[simp]
theorem homogeneousPart_eq_self_iff (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (f : M →ₗ[R] N) (r : ι) :
    homogeneousPart ℳ 𝓝 f r = f ↔ IsHomogeneous f ℳ 𝓝 r :=
  ⟨fun h ↦ h ▸ isHomogeneous_homogeneousPart ℳ 𝓝 f r, homogeneousPart_eq_self⟩

/-- Precomposing by a homogeneous linear map `g` of degree `s` shifts the homogeneous part index
from `r` to `s + r`. -/
theorem homogeneousPart_comp {ℳ : ι → Submodule R M} {𝓝 : ι → Submodule R N}
    {𝒞 : ι → Submodule R P} [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝]
    [DirectSum.Decomposition 𝒞] (f : N →ₗ[R] P) (r : ι) {g : M →ₗ[R] N} {s : ι}
    (hg : IsHomogeneous g ℳ 𝓝 s) :
    homogeneousPart ℳ 𝒞 (f.comp g) (s + r) = (homogeneousPart 𝓝 𝒞 f r).comp g := by
  refine DirectSum.decompose_lhom_ext ℳ fun p ↦ _root_.LinearMap.ext fun x ↦ ?_
  simp only [_root_.LinearMap.comp_apply, Submodule.coe_subtype, homogeneousPart_apply_coe,
    homogeneousPart_apply_of_mem 𝓝 𝒞 f r (hg.map_mem x.property)]
  rw [← add_assoc]

end AddMonoid

section AddLeftCancelMonoid

variable {R S ι M N : Type*} [Semiring R] [DecidableEq ι] [AddLeftCancelMonoid ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Over a left-cancellative degree monoid, if `f` is homogeneous of degree `s`, then its
degree-`r` homogeneous part vanishes for every `r ≠ s`. -/
theorem homogeneousPart_eq_zero_of_ne {ℳ : ι → Submodule R M} {𝓝 : ι → Submodule R N}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] {f : M →ₗ[R] N} {r s : ι}
    (hf : IsHomogeneous f ℳ 𝓝 s) (hrs : r ≠ s) :
    homogeneousPart ℳ 𝓝 f r = 0 := by
  refine DirectSum.decompose_lhom_ext ℳ fun p ↦ _root_.LinearMap.ext fun x ↦ ?_
  simp only [_root_.LinearMap.comp_apply, Submodule.coe_subtype, homogeneousPart_apply_coe,
    _root_.LinearMap.zero_apply]
  exact DirectSum.decompose_of_mem_ne 𝓝 (hf.map_mem x.property)
    fun h ↦ hrs (add_left_cancel h.symm)

/-- Over a left-cancellative degree monoid, distinct homogeneous-part projections are orthogonal. -/
theorem homogeneousPart_homogeneousPart_of_ne (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (f : M →ₗ[R] N) {r s : ι}
    (hrs : r ≠ s) :
    homogeneousPart ℳ 𝓝 (homogeneousPart ℳ 𝓝 f s) r = 0 :=
  homogeneousPart_eq_zero_of_ne (isHomogeneous_homogeneousPart ℳ 𝓝 f s) hrs

private theorem homogeneousPart_coeAddMonoidHom_homogeneousSubmodule
    [Semiring S] [Module S N] [SMulCommClass R S N] [SMulMemClass (Submodule R N) S N]
    (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝]
    (x : ⨁ r : ι, homogeneousSubmodule (R := R) (S := S) ℳ 𝓝 r) (r : ι) :
    homogeneousPart ℳ 𝓝
        (DirectSum.coeAddMonoidHom (homogeneousSubmodule (R := R) (S := S) ℳ 𝓝) x) r =
      (x r : M →ₗ[R] N) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of s g =>
    rw [DirectSum.coeAddMonoidHom_of]
    obtain rfl | hrs := eq_or_ne r s
    · rw [homogeneousPart_eq_self (mem_homogeneousSubmodule.mp g.property), DirectSum.of_eq_same]
    · rw [homogeneousPart_eq_zero_of_ne (mem_homogeneousSubmodule.mp g.property) hrs,
        DirectSum.of_eq_of_ne _ _ _ hrs, ZeroMemClass.coe_zero]
  | add _ _ hy hz =>
    rw [map_add, homogeneousPart_add, hy, hz, DirectSum.add_apply, Submodule.coe_add]

/-- Over a left-cancellative degree monoid `ι`, coercing the degree-`r` component of `f : M →ₗ[R] N`
under any `DirectSum.Decomposition` of `homogeneousSubmodule ℳ 𝓝` yields `homogeneousPart ℳ 𝓝 f r`.
-/
@[simp, grind =]
theorem coe_decompose_homogeneousSubmodule
    [Semiring S] [Module S N] [SMulCommClass R S N] [SMulMemClass (Submodule R N) S N]
    (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝]
    [DirectSum.Decomposition (homogeneousSubmodule (R := R) (S := S) ℳ 𝓝)]
    (f : M →ₗ[R] N) (r : ι) :
    (DirectSum.decompose (homogeneousSubmodule (R := R) (S := S) ℳ 𝓝) f r : M →ₗ[R] N) =
      homogeneousPart ℳ 𝓝 f r := by
  let 𝒜 := homogeneousSubmodule (R := R) (S := S) ℳ 𝓝
  have h :=
    (homogeneousPart_coeAddMonoidHom_homogeneousSubmodule (S := S) ℳ 𝓝
      (DirectSum.decompose 𝒜 f) r).symm
  exact h.trans (congrArg (fun g ↦ homogeneousPart ℳ 𝓝 g r)
    (DirectSum.Decomposition.left_inv (ℳ := 𝒜) f))

end AddLeftCancelMonoid

section AddRightCancelMonoid

variable {R ι M N P : Type*} [Semiring R] [DecidableEq ι] [AddRightCancelMonoid ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- Over a right-cancellative degree monoid, postcomposing `homogeneousPart ℳ 𝓝 f r` with a
homogeneous linear map `g` of degree `s` yields `homogeneousPart ℳ 𝒞 (g.comp f) (r + s)`. -/
theorem comp_homogeneousPart {ℳ : ι → Submodule R M} {𝓝 : ι → Submodule R N}
    {𝒞 : ι → Submodule R P} [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝]
    [DirectSum.Decomposition 𝒞] (f : M →ₗ[R] N) (r : ι) {g : N →ₗ[R] P} {s : ι}
    (hg : IsHomogeneous g 𝓝 𝒞 s) :
    g.comp (homogeneousPart ℳ 𝓝 f r) = homogeneousPart ℳ 𝒞 (g.comp f) (r + s) := by
  refine DirectSum.decompose_lhom_ext ℳ fun p ↦ _root_.LinearMap.ext fun x ↦ ?_
  simp only [_root_.LinearMap.comp_apply, Submodule.coe_subtype, homogeneousPart_apply_coe]
  have hshift := DirectSum.map_decompose_shift 𝓝 𝒞 g.toAddMonoidHom (· + s)
    (add_left_injective s) (fun _ _ hy ↦ hg.map_mem hy) (p + r) (f x)
  simp only [_root_.LinearMap.toAddMonoidHom_coe] at hshift
  rw [hshift, add_assoc]

end AddRightCancelMonoid

section Proj

variable {R ι M N : Type*} [CommSemiring R] [DecidableEq ι] [AddMonoid ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Over a commutative semiring `R`, `homogeneousPartProj ℳ 𝓝 r` is the bundled `R`-linear
retraction from `M →ₗ[R] N` onto `homogeneousSubmodule ℳ 𝓝 r`. -/
noncomputable def homogeneousPartProj (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (r : ι) :
    (M →ₗ[R] N) →ₗ[R] homogeneousSubmodule (R := R) (S := R) ℳ 𝓝 r where
  toFun f :=
    ⟨homogeneousPart ℳ 𝓝 f r, mem_homogeneousSubmodule.mpr (isHomogeneous_homogeneousPart ℳ 𝓝 f r)⟩
  map_add' f g := Subtype.ext (homogeneousPart_add ℳ 𝓝 f g r)
  map_smul' c f := Subtype.ext (homogeneousPart_smul ℳ 𝓝 c f r)

/-- Definitional specification of `homogeneousPartProj`. -/
theorem homogeneousPartProj_def (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (r : ι) (f : M →ₗ[R] N) :
    homogeneousPartProj ℳ 𝓝 r f =
      ⟨homogeneousPart ℳ 𝓝 f r,
        mem_homogeneousSubmodule.mpr (isHomogeneous_homogeneousPart ℳ 𝓝 f r)⟩ :=
  (rfl)

/-- Coercing `homogeneousPartProj ℳ 𝓝 r f` back to `M →ₗ[R] N` gives `homogeneousPart ℳ 𝓝 f r`. -/
@[simp, grind =]
theorem coe_homogeneousPartProj_apply (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (r : ι) (f : M →ₗ[R] N) :
    (homogeneousPartProj ℳ 𝓝 r f : M →ₗ[R] N) = homogeneousPart ℳ 𝓝 f r :=
  (rfl)

/-- Evaluating `homogeneousPartProj ℳ 𝓝 r` on `f : homogeneousSubmodule ℳ 𝓝 r` recovers `f`. -/
@[simp, grind =]
theorem homogeneousPartProj_apply_coe (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (r : ι)
    (f : homogeneousSubmodule (R := R) (S := R) ℳ 𝓝 r) :
    homogeneousPartProj ℳ 𝓝 r (f : M →ₗ[R] N) = f :=
  Subtype.ext (homogeneousPart_eq_self (mem_homogeneousSubmodule.mp f.property))

/-- Restricting `homogeneousPartProj ℳ 𝓝 r` along `(homogeneousSubmodule ℳ 𝓝 r).subtype` yields the
identity linear map. -/
@[simp]
theorem homogeneousPartProj_subtype (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] (r : ι) :
    (homogeneousPartProj ℳ 𝓝 r).comp (homogeneousSubmodule (R := R) (S := R) ℳ 𝓝 r).subtype =
      _root_.LinearMap.id :=
  _root_.LinearMap.ext (homogeneousPartProj_apply_coe ℳ 𝓝 r)

end Proj

section InternalGradingBridge

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- For `ℤ`-indexed bundled `TauCeti.InternalGrading` structures `G` and `H`,
`TauCeti.LinearMap.homogeneousPart` on `G.piece` and `H.piece` agrees with
`TauCeti.InternalGrading.homogeneousPart`. -/
theorem homogeneousPart_eq_internalGrading (G : InternalGrading R M ℤ) (H : InternalGrading R N ℤ)
    (f : M →ₗ[R] N) (r : ℤ) :
    homogeneousPart G.piece H.piece f r = G.homogeneousPart H f r := by
  refine G.linearMap_ext fun p x hx ↦ ?_
  rw [homogeneousPart_apply_of_mem G.piece H.piece f r hx, G.homogeneousPart_apply_of_mem H f r hx]

end InternalGradingBridge

section Independence

variable {R S ι M N : Type*} [Semiring R] [Semiring S] [AddLeftCancelMonoid ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [Module S N] [SMulCommClass R S N] [SMulMemClass (Submodule R N) S N]

/-- If the source submodules `ℳ` span `M` and the target submodules `𝓝` are independent, then the
family of `S`-submodules `homogeneousSubmodule ℳ 𝓝` in `M →ₗ[R] N` is independent over any
left-cancellative degree monoid `ι` (without requiring decidable equality on `ι` or subtraction on
`N`). -/
theorem iSupIndep_homogeneousSubmodule {ℳ : ι → Submodule R M} {𝓝 : ι → Submodule R N}
    (hM : ⨆ p, ℳ p = ⊤) (hN : iSupIndep 𝓝) :
    iSupIndep (homogeneousSubmodule (R := R) (S := S) ℳ 𝓝) := by
  rw [iSupIndep_def]
  intro r
  rw [Submodule.disjoint_def]
  intro f hf hsup
  refine _root_.LinearMap.ext_of_iSup_eq_top hM fun p x hx ↦ ?_
  rw [_root_.LinearMap.zero_apply]
  have hfx_left : f x ∈ 𝓝 (p + r) := (mem_homogeneousSubmodule.mp hf).map_mem hx
  have hfx_right : f x ∈ ⨆ (q : ι) (_ : q ≠ p + r), 𝓝 q := by
    refine Submodule.iSup_induction (fun s : ι ↦ ⨆ (_ : s ≠ r),
        homogeneousSubmodule (R := R) (S := S) ℳ 𝓝 s)
      (motive := fun g : M →ₗ[R] N ↦ g x ∈ ⨆ (q : ι) (_ : q ≠ p + r), 𝓝 q) hsup
      (fun s g hg ↦ ?_) (by simp) (fun _ _ hg₁ hg₂ ↦
        by simpa only [_root_.LinearMap.add_apply] using Submodule.add_mem _ hg₁ hg₂)
    refine Submodule.iSup_induction (fun _ : s ≠ r ↦ homogeneousSubmodule (R := R) (S := S) ℳ 𝓝 s)
      (motive := fun h : M →ₗ[R] N ↦ h x ∈ ⨆ (q : ι) (_ : q ≠ p + r), 𝓝 q) hg
      (fun hsr h hh ↦ Submodule.mem_iSup_of_mem (p + s)
        (Submodule.mem_iSup_of_mem (fun heq ↦ hsr (add_left_cancel heq))
          ((mem_homogeneousSubmodule.mp hh).map_mem hx)))
      (by simp) (fun _ _ hh₁ hh₂ ↦
        by simpa only [_root_.LinearMap.add_apply] using Submodule.add_mem _ hh₁ hh₂)
  exact (Submodule.disjoint_def.mp (hN (p + r))) (f x) hfx_left hfx_right

/-- For internally decomposed modules `ℳ` and `𝓝` over a left-cancellative degree monoid, the
submodules `homogeneousSubmodule ℳ 𝓝` are independent. -/
theorem iSupIndep_homogeneousSubmodule_of_decomposition [DecidableEq ι]
    (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] :
    iSupIndep (homogeneousSubmodule (R := R) (S := S) ℳ 𝓝) :=
  iSupIndep_homogeneousSubmodule
    (DirectSum.Decomposition.isInternal ℳ).submodule_iSup_eq_top
    (DirectSum.Decomposition.isInternal 𝓝).submodule_iSupIndep

end Independence

section DirectSumDecomposition

variable {R S ι M N : Type*} [Semiring R] [DecidableEq ι] [AddGroup ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Over an additive degree group `ι`, if `homogeneousPart ℳ 𝓝 f r` vanishes outside a finite set
`d : Finset ι`, then `f` equals the sum of `homogeneousPart ℳ 𝓝 f r` over `r ∈ d`. -/
theorem sum_homogeneousPart_eq_of_eq_zero (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝]
    {f : M →ₗ[R] N} {d : Finset ι} (hd : ∀ r ∉ d, homogeneousPart ℳ 𝓝 f r = 0) :
    ∑ r ∈ d, homogeneousPart ℳ 𝓝 f r = f := by
  classical
  refine DirectSum.decompose_lhom_ext ℳ fun p ↦ _root_.LinearMap.ext fun x ↦ ?_
  simp only [_root_.LinearMap.comp_apply, Submodule.coe_subtype, _root_.LinearMap.sum_apply,
    homogeneousPart_apply_coe]
  let e : ι ↪ ι := (Equiv.addLeft p).toEmbedding
  have hmap : (∑ r ∈ d, (DirectSum.decompose 𝓝 (f x) (p + r) : N)) =
      ∑ q ∈ d.map e, (DirectSum.decompose 𝓝 (f x) q : N) := by
    rw [Finset.sum_map]; rfl
  rw [hmap]
  conv_rhs => rw [← DirectSum.sum_support_decompose 𝓝 (f x)]
  refine (Finset.sum_subset (fun q hq ↦ ?_) fun q _ hq ↦ ?_).symm
  · rw [Finset.mem_map]
    refine ⟨-p + q, ?_, add_neg_cancel_left p q⟩
    by_contra hnot
    have hzero := _root_.LinearMap.congr_fun (hd (-p + q) hnot) x
    rw [homogeneousPart_apply_coe, add_neg_cancel_left, _root_.LinearMap.zero_apply] at hzero
    exact DFinsupp.mem_support_iff.mp hq (Subtype.ext hzero)
  · rw [DFinsupp.notMem_support_iff.mp hq, Submodule.coe_zero]

private theorem isInternal_homogeneousSubmodule_of_exists_finset
    [Semiring S] [Module S N] [SMulCommClass R S N] [SMulMemClass (Submodule R N) S N]
    (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝]
    (hfin : ∀ f : M →ₗ[R] N, ∃ d : Finset ι, ∀ r ∉ d, homogeneousPart ℳ 𝓝 f r = 0) :
    DirectSum.IsInternal (homogeneousSubmodule (R := R) (S := S) ℳ 𝓝) := by
  let 𝒜 := homogeneousSubmodule (R := R) (S := S) ℳ 𝓝
  refine ⟨fun x y hxy ↦ DirectSum.ext fun r ↦ Subtype.ext ?_, fun f ↦ ?_⟩
  · rw [← homogeneousPart_coeAddMonoidHom_homogeneousSubmodule ℳ 𝓝 x r, hxy,
      homogeneousPart_coeAddMonoidHom_homogeneousSubmodule ℳ 𝓝 y r]
  · obtain ⟨d, hd⟩ := hfin f
    refine ⟨∑ r ∈ d, DirectSum.of (fun s ↦ 𝒜 s) r
      ⟨homogeneousPart ℳ 𝓝 f r,
        mem_homogeneousSubmodule.mpr (isHomogeneous_homogeneousPart ℳ 𝓝 f r)⟩, ?_⟩
    rw [map_sum]
    exact (Finset.sum_congr rfl fun r _ ↦ DirectSum.coeAddMonoidHom_of 𝒜 r _).trans
      (sum_homogeneousPart_eq_of_eq_zero ℳ 𝓝 hd)

/-- Over an additive degree group `ι`, any `R`-linear map out of a finitely generated `R`-module
`M` into an arbitrarily large internally decomposed module `N` has only finitely many nonzero
homogeneous parts. -/
theorem exists_finset_homogeneousPart_eq_zero_of_finite
    (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] [Module.Finite R M] (f : M →ₗ[R] N) :
    ∃ d : Finset ι, ∀ r ∉ d, homogeneousPart ℳ 𝓝 f r = 0 := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine ⟨s.biUnion fun x ↦ (DirectSum.decompose ℳ x).support.biUnion fun p ↦
      (DirectSum.decompose 𝓝 (f (DirectSum.decompose ℳ x p))).support.image (-p + ·),
    fun r hr ↦ _root_.LinearMap.ext_on hs fun x hx ↦ ?_⟩
  rw [_root_.LinearMap.zero_apply, ← DirectSum.sum_support_decompose ℳ x, map_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [homogeneousPart_apply_coe]
  by_contra hne
  exact hr (Finset.mem_biUnion.2 ⟨x, Finset.mem_coe.1 hx, Finset.mem_biUnion.2 ⟨p, hp,
    Finset.mem_image.2 ⟨p + r,
      DFinsupp.mem_support_iff.2 fun h ↦ hne (by rw [h, Submodule.coe_zero]),
      neg_add_cancel_left p r⟩⟩⟩)

/-- When `M` is finitely generated over `R` (with no finiteness assumption on `N`), the homogeneous
Hom submodules `homogeneousSubmodule ℳ 𝓝` form an internal direct sum in `M →ₗ[R] N` over any
compatible scalar semiring `S` (including `S = R` when `R` is commutative and `S = ℕ` over any
semiring `R`). -/
theorem isInternal_homogeneousSubmodule_of_finite
    [Semiring S] [Module S N] [SMulCommClass R S N] [SMulMemClass (Submodule R N) S N]
    (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝] [Module.Finite R M] :
    DirectSum.IsInternal (homogeneousSubmodule (R := R) (S := S) ℳ 𝓝) :=
  isInternal_homogeneousSubmodule_of_exists_finset ℳ 𝓝
    (exists_finset_homogeneousPart_eq_zero_of_finite ℳ 𝓝)

/-- When both `ℳ` and `𝓝` have only finitely many nonzero homogeneous pieces (with no finite
generation assumption on `M` or `N`), every `R`-linear map `f : M →ₗ[R] N` has only finitely many
nonzero homogeneous parts. -/
theorem exists_finset_homogeneousPart_eq_zero_of_finite_piece
    (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝]
    (hM : {p : ι | ℳ p ≠ ⊥}.Finite) (hN : {q : ι | 𝓝 q ≠ ⊥}.Finite) (f : M →ₗ[R] N) :
    ∃ d : Finset ι, ∀ r ∉ d, homogeneousPart ℳ 𝓝 f r = 0 := by
  classical
  refine ⟨hM.toFinset.biUnion fun p ↦ hN.toFinset.image (-p + ·), fun r hr ↦ ?_⟩
  refine DirectSum.decompose_lhom_ext ℳ fun p ↦ _root_.LinearMap.ext fun x ↦ ?_
  simp only [_root_.LinearMap.comp_apply, Submodule.coe_subtype, homogeneousPart_apply_coe,
    _root_.LinearMap.zero_apply]
  by_cases hp : ℳ p = ⊥
  · simp [(Submodule.eq_bot_iff _).mp hp x x.property]
  · by_cases hpr : 𝓝 (p + r) = ⊥
    · exact (Submodule.eq_bot_iff _).mp hpr _ (DirectSum.decompose 𝓝 (f x) (p + r)).property
    · exfalso
      exact hr (Finset.mem_biUnion.2 ⟨p, hM.mem_toFinset.2 hp,
        Finset.mem_image.2 ⟨p + r, hN.mem_toFinset.2 hpr, neg_add_cancel_left p r⟩⟩)

/-- When both `ℳ` and `𝓝` have only finitely many nonzero homogeneous pieces (with no finite
generation assumption on `M` or `N`), `homogeneousSubmodule ℳ 𝓝` forms an internal direct sum in
`M →ₗ[R] N` over any compatible scalar semiring `S` (including `S = R` when `R` is commutative and
`S = ℕ` over any semiring `R`). -/
theorem isInternal_homogeneousSubmodule_of_finite_piece
    [Semiring S] [Module S N] [SMulCommClass R S N] [SMulMemClass (Submodule R N) S N]
    (ℳ : ι → Submodule R M) (𝓝 : ι → Submodule R N)
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝓝]
    (hM : {p : ι | ℳ p ≠ ⊥}.Finite) (hN : {q : ι | 𝓝 q ≠ ⊥}.Finite) :
    DirectSum.IsInternal (homogeneousSubmodule (R := R) (S := S) ℳ 𝓝) :=
  isInternal_homogeneousSubmodule_of_exists_finset ℳ 𝓝
    (exists_finset_homogeneousPart_eq_zero_of_finite_piece ℳ 𝓝 hM hN)

end DirectSumDecomposition

section InfiniteDirectSumCounterexample

/-- Explicit `ℤ`-linear endomorphism of `⨁ _ : ℤ, ℤ` summing all integer coordinates into degree
`0`. -/
def sumToZeroEnd : (⨁ _ : ℤ, ℤ) →ₗ[ℤ] (⨁ _ : ℤ, ℤ) :=
  DirectSum.toModule ℤ ℤ (⨁ _ : ℤ, ℤ) fun _ ↦ DirectSum.lof ℤ ℤ (fun _ : ℤ ↦ ℤ) 0

/-- Definitional specification of `TauCeti.LinearMap.sumToZeroEnd`. -/
theorem sumToZeroEnd_def :
    sumToZeroEnd =
      DirectSum.toModule ℤ ℤ (⨁ _ : ℤ, ℤ) fun _ ↦ DirectSum.lof ℤ ℤ (fun _ : ℤ ↦ ℤ) 0 :=
  (rfl)

/-- Evaluating `sumToZeroEnd` on a degree-`n` generator places its value `a` in degree `0`. -/
@[simp, grind =]
theorem sumToZeroEnd_lof (n a : ℤ) :
    sumToZeroEnd (DirectSum.lof ℤ ℤ (fun _ : ℤ ↦ ℤ) n a) =
      DirectSum.lof ℤ ℤ (fun _ : ℤ ↦ ℤ) 0 a := by
  rw [sumToZeroEnd_def]
  exact DirectSum.toModule_lof ℤ (M := fun _ : ℤ ↦ ℤ) n a

/-- For every `n : ℤ`, the degree-`(-n)` homogeneous part of `sumToZeroEnd` with respect to
`DirectSum.summand ℤ (fun _ : ℤ ↦ ℤ)` is nonzero, showing that finite generation or finite piece
support cannot be omitted from the finite-support theorem for `homogeneousPart`. -/
theorem homogeneousPart_sumToZeroEnd_neg_ne_zero (n : ℤ) :
    homogeneousPart (DirectSum.summand ℤ (fun _ : ℤ ↦ ℤ))
      (DirectSum.summand ℤ (fun _ : ℤ ↦ ℤ)) sumToZeroEnd (-n) ≠ 0 := by
  intro hzero
  have heval := _root_.LinearMap.congr_fun hzero (DirectSum.lof ℤ ℤ (fun _ : ℤ ↦ ℤ) n 1)
  rw [homogeneousPart_apply_of_mem _ _ sumToZeroEnd (-n) (DirectSum.lof_mem_summand n 1),
    sumToZeroEnd_lof, add_neg_cancel,
    DirectSum.decompose_of_mem_same _ (DirectSum.lof_mem_summand 0 1),
    _root_.LinearMap.zero_apply] at heval
  have hcoord : (DirectSum.lof ℤ ℤ (fun _ : ℤ ↦ ℤ) 0 (1 : ℤ)) 0 = (0 : ⨁ _ : ℤ, ℤ) 0 :=
    congrArg (fun z : ⨁ _ : ℤ, ℤ ↦ z 0) heval
  rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.zero_apply] at hcoord
  exact one_ne_zero hcoord

/-- On `M = ⨁ _ : ℤ, ℤ` graded by `DirectSum.summand ℤ (fun _ : ℤ ↦ ℤ)`, `sumToZeroEnd` does not
belong to the supremum `⨆ r : ℤ, homogeneousSubmodule ... r` of homogeneous endomorphism
submodules. -/
theorem sumToZeroEnd_notMem_iSup_homogeneousSubmodule_summand_int :
    sumToZeroEnd ∉ ⨆ r : ℤ, homogeneousSubmodule (R := ℤ) (S := ℤ)
      (DirectSum.summand ℤ (fun _ : ℤ ↦ ℤ)) (DirectSum.summand ℤ (fun _ : ℤ ↦ ℤ)) r := by
  classical
  rw [← DirectSum.range_coeLinearMap]
  rintro ⟨x, hx⟩
  let m : ℤ := (insert 0 x.support).max' (Finset.insert_nonempty 0 x.support) + 1
  have hm_not : m ∉ x.support := fun hm ↦ by
    have hle := (insert 0 x.support).le_max' m (Finset.mem_insert_of_mem hm)
    omega
  have hxm : x (-(-m)) = 0 := by
    rw [neg_neg]
    exact DFinsupp.notMem_support_iff.mp hm_not
  have hpart := homogeneousPart_coeAddMonoidHom_homogeneousSubmodule (S := ℤ)
    (DirectSum.summand ℤ (fun _ : ℤ ↦ ℤ)) (DirectSum.summand ℤ (fun _ : ℤ ↦ ℤ)) x (-(-m))
  change DirectSum.coeAddMonoidHom _ x = sumToZeroEnd at hx
  rw [hx, hxm, ZeroMemClass.coe_zero] at hpart
  exact homogeneousPart_sumToZeroEnd_neg_ne_zero (-m) hpart

/-- On `M = ⨁ _ : ℤ, ℤ` graded by `DirectSum.summand ℤ (fun _ : ℤ ↦ ℤ)`, the homogeneous
endomorphism submodules `homogeneousSubmodule` do not form an internal direct sum in `M →ₗ[ℤ] M`. -/
theorem not_isInternal_homogeneousSubmodule_summand_int :
    ¬ DirectSum.IsInternal (homogeneousSubmodule (R := ℤ) (S := ℤ)
        (DirectSum.summand ℤ (fun _ : ℤ ↦ ℤ)) (DirectSum.summand ℤ (fun _ : ℤ ↦ ℤ))) :=
  fun hInt ↦ sumToZeroEnd_notMem_iSup_homogeneousSubmodule_summand_int
    (hInt.submodule_iSup_eq_top.symm ▸ Submodule.mem_top)

end InfiniteDirectSumCounterexample

section GradedEndAlgebra

/-- On `Module.End R M`, the identity map lies in `homogeneousSubmodule 𝒜 𝒜 0`. -/
instance instGradedOneHomogeneousSubmoduleEnd {R S ι M σM : Type*} [Semiring R] [Semiring S]
    [AddMonoid ι] [AddCommMonoid M] [Module R M] [Module S M] [SMulCommClass R S M]
    [SetLike σM M] [AddSubmonoidClass σM M] [SMulMemClass σM S M] (𝒜 : ι → σM) :
    SetLike.GradedOne (homogeneousSubmodule (R := R) (S := S) 𝒜 𝒜) where
  one_mem := mem_homogeneousSubmodule.mpr (isHomogeneous_id 𝒜)

/-- Over a commutative degree monoid `ι`, multiplication (composition) in `Module.End R M` adds
homogeneous degrees in `homogeneousSubmodule 𝒜 𝒜`. -/
instance instGradedMulHomogeneousSubmoduleEnd {R S ι M σM : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid ι] [AddCommMonoid M] [Module R M] [Module S M] [SMulCommClass R S M]
    [SetLike σM M] [AddSubmonoidClass σM M] [SMulMemClass σM S M] (𝒜 : ι → σM) :
    SetLike.GradedMul (homogeneousSubmodule (R := R) (S := S) 𝒜 𝒜) where
  mul_mem i j _ _ hf hg := mem_homogeneousSubmodule.mpr
    (add_comm j i ▸ (mem_homogeneousSubmodule.mp hf).comp (mem_homogeneousSubmodule.mp hg))

/-- Over a commutative degree monoid `ι`, `homogeneousSubmodule 𝒜 𝒜` equips `Module.End R M` with a
`SetLike.GradedMonoid` structure. -/
instance instGradedMonoidHomogeneousSubmoduleEnd {R S ι M σM : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid ι] [AddCommMonoid M] [Module R M] [Module S M] [SMulCommClass R S M]
    [SetLike σM M] [AddSubmonoidClass σM M] [SMulMemClass σM S M] (𝒜 : ι → σM) :
    SetLike.GradedMonoid (homogeneousSubmodule (R := R) (S := S) 𝒜 𝒜) where

/-- Over a commutative semiring `R` and an abelian degree group `ι`, `Module.End R M` on a finitely
generated internally decomposed `R`-module `M` is an `ι`-graded `R`-algebra. -/
@[instance_reducible]
noncomputable def gradedAlgebraEndOfFinite {R ι M : Type*} [CommSemiring R] [DecidableEq ι]
    [AddCommGroup ι] [AddCommMonoid M] [Module R M] (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] [Module.Finite R M] :
    GradedAlgebra (homogeneousSubmodule (R := R) (S := R) ℳ ℳ) :=
  { (isInternal_homogeneousSubmodule_of_finite (S := R) ℳ ℳ).chooseDecomposition with }

/-- Definitional specification of `TauCeti.LinearMap.gradedAlgebraEndOfFinite` via
`chooseDecomposition`. -/
theorem gradedAlgebraEndOfFinite_def {R ι M : Type*} [CommSemiring R] [DecidableEq ι]
    [AddCommGroup ι] [AddCommMonoid M] [Module R M] (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] [Module.Finite R M] :
    gradedAlgebraEndOfFinite ℳ =
      { (isInternal_homogeneousSubmodule_of_finite (S := R) ℳ ℳ).chooseDecomposition with } :=
  (rfl)

/-- Over a commutative semiring `R` and an abelian degree group `ι`, `Module.End R M` on an
internally decomposed `R`-module `M` with finitely many nonzero pieces is an `ι`-graded `R`-algebra.
-/
@[instance_reducible]
noncomputable def gradedAlgebraEndOfFinitePiece {R ι M : Type*} [CommSemiring R] [DecidableEq ι]
    [AddCommGroup ι] [AddCommMonoid M] [Module R M] (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (hM : {p : ι | ℳ p ≠ ⊥}.Finite) :
    GradedAlgebra (homogeneousSubmodule (R := R) (S := R) ℳ ℳ) :=
  { (isInternal_homogeneousSubmodule_of_finite_piece (S := R) ℳ ℳ hM hM).chooseDecomposition with }

/-- Definitional specification of `TauCeti.LinearMap.gradedAlgebraEndOfFinitePiece` via
`chooseDecomposition`. -/
theorem gradedAlgebraEndOfFinitePiece_def {R ι M : Type*} [CommSemiring R] [DecidableEq ι]
    [AddCommGroup ι] [AddCommMonoid M] [Module R M] (ℳ : ι → Submodule R M)
    [DirectSum.Decomposition ℳ] (hM : {p : ι | ℳ p ≠ ⊥}.Finite) :
    gradedAlgebraEndOfFinitePiece ℳ hM =
      { (isInternal_homogeneousSubmodule_of_finite_piece (S := R) ℳ ℳ hM hM).chooseDecomposition
          with } :=
  (rfl)

/-- Over a commutative degree monoid `ι`, homogeneous endomorphisms in `homogeneousSubmodule 𝒜 𝒜`
act on `M` compatibly with the grading `𝒜`. -/
instance instGradedSMulHomogeneousSubmoduleEnd {R S ι M σM : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid ι] [AddCommMonoid M] [Module R M] [Module S M] [SMulCommClass R S M]
    [SetLike σM M] [AddSubmonoidClass σM M] [SMulMemClass σM S M] (𝒜 : ι → σM) :
    SetLike.GradedSMul (homogeneousSubmodule (R := R) (S := S) 𝒜 𝒜) 𝒜 where
  smul_mem i j _ _ hf hx := by
    rw [vadd_eq_add, add_comm]
    exact (mem_homogeneousSubmodule.mp hf).map_mem hx

end GradedEndAlgebra

end TauCeti.LinearMap
