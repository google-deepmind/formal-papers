/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.Injective
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.CategoryTheory.Generator.Abelian
import TauCeti.Algebra.Category.ModuleCat.Generator
import TauCeti.Algebra.Module.Injective.Cogenerator.Basic
import TauCeti.Algebra.Module.Injective.Cogenerator.LocalRing
import TauCeti.Algebra.Module.Injective.DivisionRing

/-!
# Cogenerator Modules, Categorical Coseparators, and Injective Cogenerators

This module develops the theory of cogenerator modules over arbitrary associative unital rings and
commutative rings, matching the universe polymorphism of Mathlib's `Module.Injective` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Definition and elementwise characterizations (`PaperLib.Module.IsCogenerator`)**: a left
   `R`-module `E : Type v` over a ring `R : Type u` is a *cogenerator* if `Hom_R(-, E)` is faithful
   on `R`-linear maps (`PaperLib.Module.IsCogenerator.eq_of_forall_comp_eq`), equivalently if
   nonzero elements of arbitrary modules `M : Type v` are separated by `R`-linear maps into `E`
   (`PaperLib.Module.isCogenerator_iff_forall_ne_zero`,
   `PaperLib.Module.IsCogenerator.exists_apply_ne_zero`), and equivalently if `E` is a categorical
   coseparator in `ModuleCat.{v} R` (`PaperLib.ModuleCat.isCoseparator_iff_isCogenerator`).
2. **Submodule separation and permanence**: reflection of submodule inclusion and equality from
   kernels of linear maps into `E` (`PaperLib.Module.IsCogenerator.le_of_forall_le_ker`,
   `PaperLib.Module.IsCogenerator.submodule_eq_of_forall_le_ker`,
   `PaperLib.Module.IsCogenerator.eq_of_forall_le_ker_iff`), ascent along injective linear maps
   (`PaperLib.Module.IsCogenerator.of_injective`), linear isomorphism invariance
   (`PaperLib.LinearEquiv.isCogenerator_iff`), binary products
   (`PaperLib.Module.IsCogenerator.prod_left`, `PaperLib.Module.IsCogenerator.prod_right`), and
   indexed products (`PaperLib.Module.IsCogenerator.pi`).
3. **Exactness reflection, double-dual evaluation, and maximal-ideal criterion**: reflection of
   subsingletons, surjectivity, injectivity, and bijectivity by `Hom_R(-, E)`
   (`PaperLib.Module.IsCogenerator.subsingleton_of_subsingleton_hom`,
   `PaperLib.Module.IsCogenerator.subsingleton_hom_iff`,
   `PaperLib.Module.IsCogenerator.surjective_of_comp_eq_zero`,
   `PaperLib.Module.IsCogenerator.injective_of_forall_exists_comp`,
   `PaperLib.Module.IsCogenerator.bijective_of_lcomp_bijective`,
   `PaperLib.Module.IsCogenerator.bijective_lcomp_iff`), injectivity of double-dual evaluation
   (`PaperLib.Module.IsCogenerator.injective_apply`,
   `PaperLib.Module.isCogenerator_iff_injective_apply`,
   `PaperLib.Module.IsCogenerator.injective_apply_univ`), the maximal-ideal test
   `PaperLib.Module.isCogenerator_iff_forall_isMaximal` for injective cogenerators over commutative
   rings, and existence of an injective cogenerator over every ring
   (`PaperLib.Module.exists_injective_cogenerator`).
4. **Canonical witnesses and sharpness**: every division ring `K` is an injective cogenerator over
   itself (`PaperLib.Module.IsCogenerator.divisionRingSelf`), the rational circle
   `ℚ ⧸ (1 : Submodule ℤ ℚ)` is an injective cogenerator over `ℤ`
   (`PaperLib.Rat.injective_int_quotient_one`, `PaperLib.Rat.instIsCogeneratorIntQuotientOne`),
   whereas the regular module `ℤ` fails to cogenerate `ℤ`-modules
   (`PaperLib.Int.not_isCogenerator_self`).

## Main definitions

* `PaperLib.Module.IsCogenerator`: left `R`-module `E : Type v` for which `Hom_R(-, E)` is
  faithful on `R`-linear maps between `R`-modules in `Type v`.

## Main results

* `PaperLib.Module.isCogenerator_def`, `PaperLib.Module.isCogenerator_iff`,
  `PaperLib.Module.isCogenerator_iff_forall_ne_zero`,
  `PaperLib.Module.IsCogenerator.exists_apply_ne_zero`
* `PaperLib.Module.IsCogenerator.le_of_forall_le_ker`,
  `PaperLib.Module.IsCogenerator.submodule_eq_of_forall_le_ker`,
  `PaperLib.Module.IsCogenerator.eq_of_forall_le_ker_iff`
* `PaperLib.Module.IsCogenerator.of_injective`, `PaperLib.LinearEquiv.isCogenerator_iff`,
  `PaperLib.Module.IsCogenerator.prod_left`, `PaperLib.Module.IsCogenerator.prod_right`,
  `PaperLib.Module.IsCogenerator.pi`
* `PaperLib.Module.IsCogenerator.subsingleton_of_subsingleton_hom`,
  `PaperLib.Module.IsCogenerator.subsingleton_hom_iff`,
  `PaperLib.Module.IsCogenerator.surjective_of_comp_eq_zero`,
  `PaperLib.Module.IsCogenerator.injective_of_forall_exists_comp`,
  `PaperLib.Module.IsCogenerator.injective_apply`,
  `PaperLib.Module.isCogenerator_iff_injective_apply`,
  `PaperLib.Module.IsCogenerator.bijective_of_lcomp_bijective`,
  `PaperLib.Module.IsCogenerator.bijective_lcomp_iff`
* `PaperLib.Module.isCogenerator_iff_forall_isMaximal`,
  `PaperLib.Module.IsCogenerator.injective_apply_univ`,
  `PaperLib.ModuleCat.isCoseparator_iff_isCogenerator`,
  `PaperLib.Module.exists_injective_cogenerator`
* `PaperLib.Module.IsCogenerator.divisionRingSelf`,
  `PaperLib.Rat.injective_int_quotient_one`, `PaperLib.Rat.instIsCogeneratorIntQuotientOne`,
  `PaperLib.Int.not_isCogenerator_self`

## References

* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Graduate Texts in
  Mathematics 13, Springer, 1992, §8 and §18, doi:10.1007/978-1-4612-4418-9.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  §19A, doi:10.1007/978-1-4612-0525-8.
* B. Stenström, *Rings of Quotients*, Springer, 1975, doi:10.1007/978-3-642-66066-5.
* P. Freyd, *Abelian Categories*, Harper & Row, 1964, Theorem 3.37.
* Sholastica Luambano, David Ssevviiri, *Locally prime modules*, arXiv:2602.18804 (2026) (source
  licensed under CC BY 4.0).

## Tags

cogenerator, coseparator, injective cogenerator, Morita theory, module category
-/

public section

open CategoryTheory

universe u v w

namespace PaperLib

/-! ### 1. Cogenerator Definition, Elementwise Separation, and Submodule Reflection -/

namespace Module

section Ring

/-- A left `R`-module `E : Type v` over a ring `R : Type u` is a *cogenerator* if the contravariant
functor `Hom_R(-, E)` is faithful on `R`-linear maps between `R`-modules in `Type v`: whenever two
linear maps `f, g : X →ₗ[R] Y` satisfy `h ∘ₗ f = h ∘ₗ g` for all `h : Y →ₗ[R] E`, one has
`f = g`. -/
class IsCogenerator (R : Type u) [Ring R] (E : Type v) [AddCommGroup E] [Module R E] : Prop where
  /-- Distinct `R`-linear maps `X →ₗ[R] Y` in `Type v` are separated by postcomposition with some
  `R`-linear map `Y →ₗ[R] E`. -/
  eq_of_forall_comp_eq : ∀ ⦃X Y : Type v⦄ [AddCommGroup X] [AddCommGroup Y]
    [Module R X] [Module R Y] (f g : X →ₗ[R] Y),
    (∀ h : Y →ₗ[R] E, h.comp f = h.comp g) → f = g

variable {R : Type u} [Ring R] {E : Type v} [AddCommGroup E] [Module R E]

/-- Explicit definitional equality for `PaperLib.Module.IsCogenerator`. -/
theorem isCogenerator_def :
    IsCogenerator R E =
      (∀ ⦃X Y : Type v⦄ [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
        (f g : X →ₗ[R] Y), (∀ h : Y →ₗ[R] E, h.comp f = h.comp g) → f = g) :=
  propext ⟨fun h ↦ h.eq_of_forall_comp_eq, fun h ↦ ⟨h⟩⟩

/-- Unfolding equivalence for `PaperLib.Module.IsCogenerator`. -/
@[grind =]
theorem isCogenerator_iff :
    IsCogenerator R E ↔
      ∀ ⦃X Y : Type v⦄ [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
        (f g : X →ₗ[R] Y), (∀ h : Y →ₗ[R] E, h.comp f = h.comp g) → f = g :=
  ⟨fun h ↦ h.eq_of_forall_comp_eq, fun h ↦ ⟨h⟩⟩

/-- **Elementwise separation characterization of cogenerators.** A left `R`-module `E : Type v` is
a cogenerator if and only if for every left `R`-module `M : Type v` and every nonzero element
`m : M`, there exists an `R`-linear map `h : M →ₗ[R] E` with `h m ≠ 0`. -/
theorem isCogenerator_iff_forall_ne_zero :
    IsCogenerator R E ↔
      ∀ (M : Type v) [AddCommGroup M] [Module R M] (m : M),
        m ≠ 0 → ∃ h : M →ₗ[R] E, h m ≠ 0 := by
  constructor
  · intro hE M _ _ m hm
    by_contra! hzero
    let S : Submodule R M := Submodule.span R {m}
    have hf0 : S.subtype = 0 := by
      refine hE.eq_of_forall_comp_eq S.subtype 0 fun h ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ ?_
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      simp [hzero h]
    have hm0 : m = 0 := by
      simpa using LinearMap.congr_fun hf0 ⟨m, Submodule.mem_span_singleton_self m⟩
    exact hm hm0
  · intro hsep
    refine ⟨fun X Y _ _ _ _ f g hfg ↦ LinearMap.ext fun x ↦ ?_⟩
    by_contra hne
    obtain ⟨h, hh⟩ := hsep Y (f x - g x) (sub_ne_zero.mpr hne)
    apply hh
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun (hfg h) x

/-- Every nonzero element `m` of a left `R`-module `M : Type v` is separated from `0` by some
`R`-linear map into a cogenerator `E : Type v`. -/
theorem IsCogenerator.exists_apply_ne_zero [IsCogenerator R E]
    {M : Type v} [AddCommGroup M] [Module R M] {m : M} (hm : m ≠ 0) :
    ∃ h : M →ₗ[R] E, h m ≠ 0 :=
  (isCogenerator_iff_forall_ne_zero (R := R) (E := E)).mp ‹_› M m hm

/-- **Submodule inclusion reflection from kernels into a cogenerator.** If `E : Type v` is a
cogenerator left `R`-module and every `R`-linear map `h : M →ₗ[R] E` vanishing on `P` also vanishes
on `Q`, then `Q ≤ P`. -/
theorem IsCogenerator.le_of_forall_le_ker [IsCogenerator R E]
    {M : Type v} [AddCommGroup M] [Module R M] {P Q : Submodule R M}
    (hPQ : ∀ h : M →ₗ[R] E, P ≤ LinearMap.ker h → Q ≤ LinearMap.ker h) :
    Q ≤ P := by
  intro q hq
  rw [← (Submodule.Quotient.mk_eq_zero P)]
  by_contra hne
  obtain ⟨h₀, hh₀⟩ := IsCogenerator.exists_apply_ne_zero (R := R) (E := E) hne
  have hP : P ≤ LinearMap.ker (h₀.comp P.mkQ) := fun p hp ↦ by
    change h₀ (Submodule.Quotient.mk p) = 0
    rw [(Submodule.Quotient.mk_eq_zero P).mpr hp, map_zero]
  exact hh₀ (hPQ (h₀.comp P.mkQ) hP hq)

/-- **Submodule equality reflection from kernels into a cogenerator.** Two submodules `P, Q` of
`M : Type v` are equal whenever they are contained in the same kernels of linear maps `M →ₗ[R] E`
into a cogenerator `E : Type v`. -/
theorem IsCogenerator.submodule_eq_of_forall_le_ker [IsCogenerator R E]
    {M : Type v} [AddCommGroup M] [Module R M] {P Q : Submodule R M}
    (hPQ : ∀ h : M →ₗ[R] E, P ≤ LinearMap.ker h ↔ Q ≤ LinearMap.ker h) :
    P = Q :=
  le_antisymm
    (IsCogenerator.le_of_forall_le_ker (E := E) fun h hQ ↦ (hPQ h).mpr hQ)
    (IsCogenerator.le_of_forall_le_ker (E := E) fun h hP ↦ (hPQ h).mp hP)

/-- Symmetric characterization of submodule equality via kernels of maps into a cogenerator `E`. -/
theorem IsCogenerator.eq_of_forall_le_ker_iff [IsCogenerator R E]
    {M : Type v} [AddCommGroup M] [Module R M] {P Q : Submodule R M} :
    (∀ h : M →ₗ[R] E, P ≤ LinearMap.ker h ↔ Q ≤ LinearMap.ker h) ↔ P = Q :=
  ⟨IsCogenerator.submodule_eq_of_forall_le_ker (E := E), fun h _ ↦ by rw [h]⟩

/-! ### 2. Permanence under Embeddings, Isomorphisms, and Products -/

/-- **Ascent of the cogenerator property along injective linear maps.** If `E₀ : Type v` is a
cogenerator left `R`-module and `i : E₀ →ₗ[R] E` is injective, then `E : Type v` is a cogenerator
left `R`-module. -/
theorem IsCogenerator.of_injective {E₀ : Type v} [AddCommGroup E₀] [Module R E₀]
    [IsCogenerator R E₀] (i : E₀ →ₗ[R] E) (hi : Function.Injective i) :
    IsCogenerator R E := by
  rw [isCogenerator_iff_forall_ne_zero]
  intro M _ _ m hm
  obtain ⟨h₀, hh₀⟩ := IsCogenerator.exists_apply_ne_zero (R := R) (E := E₀) hm
  exact ⟨i.comp h₀, fun h ↦ hh₀ (hi (by simpa using h))⟩

/-- A binary product whose first factor is a cogenerator is a cogenerator. -/
instance IsCogenerator.prod_left {E₁ E₂ : Type v}
    [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂] [IsCogenerator R E₁] :
    IsCogenerator R (E₁ × E₂) :=
  IsCogenerator.of_injective (LinearMap.inl R E₁ E₂) LinearMap.inl_injective

/-- A binary product whose second factor is a cogenerator is a cogenerator. -/
instance IsCogenerator.prod_right {E₁ E₂ : Type v}
    [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂] [IsCogenerator R E₂] :
    IsCogenerator R (E₁ × E₂) :=
  IsCogenerator.of_injective (LinearMap.inr R E₁ E₂) LinearMap.inr_injective

/-- Any indexed product `∀ j : ι, E' j` (`ι : Type v`, `E' : ι → Type v`) having at least one
cogenerator factor `E' i₀` is a cogenerator. -/
theorem IsCogenerator.pi {ι : Type v} {E' : ι → Type v}
    [∀ j, AddCommGroup (E' j)] [∀ j, Module R (E' j)] (i₀ : ι) [IsCogenerator R (E' i₀)] :
    IsCogenerator R (∀ j, E' j) := by
  classical
  refine IsCogenerator.of_injective (LinearMap.single R E' i₀) fun x y hxy ↦ ?_
  simpa using congrFun hxy i₀

/-! ### 3. Reflection of Zero Modules, Surjectivity, and Injectivity -/

/-- If `E` is a cogenerator and `M →ₗ[R] E` is a subsingleton, then `M` is a subsingleton. -/
theorem IsCogenerator.subsingleton_of_subsingleton_hom [IsCogenerator R E]
    {M : Type v} [AddCommGroup M] [Module R M] [Subsingleton (M →ₗ[R] E)] :
    Subsingleton M := by
  refine (subsingleton_iff_forall_eq 0).mpr fun m ↦ ?_
  by_contra hm
  obtain ⟨h, hh⟩ := IsCogenerator.exists_apply_ne_zero (R := R) (E := E) hm
  exact hh (by rw [Subsingleton.elim h 0]; rfl)

/-- **Surjectivity reflection by a cogenerator.** If `E : Type v` is a cogenerator and every
`h : Y →ₗ[R] E` satisfying `h ∘ₗ f = 0` vanishes, then `f : X →ₗ[R] Y` is surjective. -/
theorem IsCogenerator.surjective_of_comp_eq_zero [IsCogenerator R E]
    {X Y : Type v} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
    {f : X →ₗ[R] Y} (hf : ∀ h : Y →ₗ[R] E, h.comp f = 0 → h = 0) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  intro y _
  rw [← (Submodule.Quotient.mk_eq_zero (LinearMap.range f))]
  by_contra hne
  obtain ⟨h₀, hh₀⟩ := IsCogenerator.exists_apply_ne_zero (R := R) (E := E) hne
  have hcomp : (h₀.comp (LinearMap.range f).mkQ).comp f = 0 := by
    ext x
    change h₀ (Submodule.Quotient.mk (f x)) = 0
    rw [(Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mpr ⟨x, rfl⟩, map_zero]
  have hzero := hf (h₀.comp (LinearMap.range f).mkQ) hcomp
  exact hh₀ (LinearMap.congr_fun hzero y)

/-- **Injectivity reflection by a cogenerator.** If `E : Type v` is a cogenerator and every
`h : X →ₗ[R] E` factors as `h' ∘ₗ f` for some `h' : Y →ₗ[R] E`, then `f : X →ₗ[R] Y` is
injective. -/
theorem IsCogenerator.injective_of_forall_exists_comp [IsCogenerator R E]
    {X Y : Type v} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
    {f : X →ₗ[R] Y} (hf : ∀ h : X →ₗ[R] E, ∃ h' : Y →ₗ[R] E, h'.comp f = h) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hne
  obtain ⟨h, hh⟩ := IsCogenerator.exists_apply_ne_zero (R := R) (E := E) hne
  obtain ⟨h', rfl⟩ := hf h
  exact hh (by simp [hx])

end Ring

end Module

namespace LinearEquiv

/-- `R`-linear equivalences between modules in `Type v` preserve and reflect
`PaperLib.Module.IsCogenerator`. -/
theorem isCogenerator_iff {R : Type u} [Ring R] {E₁ E₂ : Type v}
    [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂] (e : E₁ ≃ₗ[R] E₂) :
    Module.IsCogenerator R E₁ ↔ Module.IsCogenerator R E₂ :=
  ⟨fun _ ↦ Module.IsCogenerator.of_injective e.toLinearMap e.injective,
   fun _ ↦ Module.IsCogenerator.of_injective e.symm.toLinearMap e.symm.injective⟩

end LinearEquiv

/-! ### 4. Commutative Rings: Double-Dual Evaluation, Bijection Reflection, and Maximal Ideals -/

namespace Module

section CommRing

variable {R : Type u} [CommRing R] {E : Type v} [AddCommGroup E] [Module R E]

/-- Over a commutative ring `R`, `M →ₗ[R] E` is a subsingleton if and only if `M` is a
subsingleton, whenever `E` is a cogenerator. -/
theorem IsCogenerator.subsingleton_hom_iff [IsCogenerator R E]
    {M : Type v} [AddCommGroup M] [Module R M] :
    Subsingleton (M →ₗ[R] E) ↔ Subsingleton M :=
  ⟨fun _ ↦ IsCogenerator.subsingleton_of_subsingleton_hom (R := R) (E := E),
   fun _ ↦ inferInstance⟩

/-- Over a commutative ring `R`, the double-dual evaluation map
`LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E` is injective for every `R`-module `M : Type v`
when `E : Type v` is a cogenerator. -/
theorem IsCogenerator.injective_apply [IsCogenerator R E]
    (M : Type v) [AddCommGroup M] [Module R M] :
    Function.Injective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E) := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  by_contra hne
  obtain ⟨h, hh⟩ := IsCogenerator.exists_apply_ne_zero (R := R) (E := E) hne
  exact hh (LinearMap.congr_fun hm h)

/-- Over a commutative ring `R`, `E : Type v` is a cogenerator if and only if the double-dual
evaluation map `LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E` is injective for every `R`-module
`M : Type v`. -/
theorem isCogenerator_iff_injective_apply :
    IsCogenerator R E ↔
      ∀ (M : Type v) [AddCommGroup M] [Module R M],
        Function.Injective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E) := by
  refine ⟨fun _ M _ _ ↦ IsCogenerator.injective_apply (R := R) (E := E) M, fun hinj ↦ ?_⟩
  rw [isCogenerator_iff_forall_ne_zero]
  intro M _ _ m hm
  by_contra! hzero
  apply hm
  refine hinj M (map_zero (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E) ▸ ?_)
  ext h
  exact hzero h

/-- **Isomorphism reflection by a cogenerator.** Over a commutative ring `R`, if `E : Type v` is a
cogenerator and `f.lcomp R E : (Y →ₗ[R] E) →ₗ[R] (X →ₗ[R] E)` is bijective, then `f : X →ₗ[R] Y` is
bijective. -/
theorem IsCogenerator.bijective_of_lcomp_bijective [IsCogenerator R E]
    {X Y : Type v} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
    {f : X →ₗ[R] Y} (hf : Function.Bijective (f.lcomp R E)) :
    Function.Bijective f :=
  ⟨IsCogenerator.injective_of_forall_exists_comp (E := E) hf.surjective,
   IsCogenerator.surjective_of_comp_eq_zero (E := E) fun _ hh ↦
     hf.injective (hh.trans (map_zero (f.lcomp R E)).symm)⟩

/-- Over a commutative ring `R` and any cogenerator `E : Type v`, `f.lcomp R E` is bijective if and
only if `f` is bijective. -/
theorem IsCogenerator.bijective_lcomp_iff [IsCogenerator R E]
    {X Y : Type v} [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
    (f : X →ₗ[R] Y) :
    Function.Bijective (f.lcomp R E) ↔ Function.Bijective f := by
  refine ⟨IsCogenerator.bijective_of_lcomp_bijective (E := E), fun hf ↦ ?_⟩
  let e : X ≃ₗ[R] Y := LinearEquiv.ofBijective f hf
  exact (e.arrowCongr (LinearEquiv.refl R E)).symm.bijective

/-- **Maximal-ideal criterion for injective cogenerators over a commutative ring.** Over a
commutative ring `R : Type u` with `[Small.{v} R]`, an injective `R`-module `E : Type v` is a
cogenerator if and only if `R ⧸ 𝔪 →ₗ[R] E` is nontrivial for every maximal ideal `𝔪` of `R`. -/
theorem isCogenerator_iff_forall_isMaximal [_root_.Module.Injective R E] [Small.{v} R] :
    IsCogenerator R E ↔ ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → Nontrivial (R ⧸ 𝔪 →ₗ[R] E) := by
  constructor
  · intro _ 𝔪 h𝔪
    have : Small.{v} (R ⧸ 𝔪) := small_of_surjective Ideal.Quotient.mk_surjective
    have : Nontrivial (R ⧸ 𝔪) := Ideal.Quotient.nontrivial_iff.mpr h𝔪.ne_top
    let α : Shrink.{v} (R ⧸ 𝔪) ≃ₗ[R] R ⧸ 𝔪 := Shrink.linearEquiv R (R ⧸ 𝔪)
    have : Nontrivial (Shrink.{v} (R ⧸ 𝔪)) := α.toEquiv.nontrivial
    have hns : ¬ Subsingleton (Shrink.{v} (R ⧸ 𝔪) →ₗ[R] E) := by
      rw [IsCogenerator.subsingleton_hom_iff]
      exact not_subsingleton (Shrink.{v} (R ⧸ 𝔪))
    have : Nontrivial (Shrink.{v} (R ⧸ 𝔪) →ₗ[R] E) := not_subsingleton_iff_nontrivial.mp hns
    exact (α.symm.arrowCongr (LinearEquiv.refl R E)).toEquiv.nontrivial
  · intro hmax
    rw [isCogenerator_iff_injective_apply]
    intro M _ _
    exact TauCeti.injective_applyₗ_of_forall_isMaximal hmax

/-- **Cross-universe double-dual injectivity for injective cogenerators.** When `R : Type u` is a
commutative ring with `[Small.{v} R]` and `E : Type v` is an injective cogenerator `R`-module, the
double-dual evaluation map `LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E` is injective for every
`R`-module `M : Type w` in an arbitrary universe `w`. -/
theorem IsCogenerator.injective_apply_univ [Small.{v} R] [_root_.Module.Injective R E]
    [IsCogenerator R E] (M : Type w) [AddCommGroup M] [Module R M] :
    Function.Injective (LinearMap.applyₗ : M →ₗ[R] (M →ₗ[R] E) →ₗ[R] E) :=
  TauCeti.injective_applyₗ_of_forall_isMaximal
    ((isCogenerator_iff_forall_isMaximal (R := R) (E := E)).mp ‹_›)

end CommRing

end Module

/-! ### 5. Categorical Coseparator Equivalence and Existence of Injective Cogenerators -/

namespace ModuleCat

/-- **Categorical coseparator characterization of cogenerator modules.** For any ring `R : Type u`
and any object `G : ModuleCat.{v} R`, `G` is a categorical coseparator in `ModuleCat.{v} R` if and
only if `G` is a cogenerator left `R`-module (`PaperLib.Module.IsCogenerator R G`). -/
theorem isCoseparator_iff_isCogenerator {R : Type u} [Ring R] (G : _root_.ModuleCat.{v} R) :
    CategoryTheory.IsCoseparator G ↔ Module.IsCogenerator R G := by
  rw [CategoryTheory.isCoseparator_def, Module.isCogenerator_iff]
  constructor
  · intro h X Y _ _ _ _ f g hfg
    have heq := h (_root_.ModuleCat.ofHom f) (_root_.ModuleCat.ofHom g) fun k ↦
      _root_.ModuleCat.hom_ext (hfg k.hom)
    exact congrArg _root_.ModuleCat.Hom.hom heq
  · intro h X Y f g hfg
    refine _root_.ModuleCat.hom_ext (h f.hom g.hom fun k ↦ ?_)
    exact congrArg _root_.ModuleCat.Hom.hom (hfg (_root_.ModuleCat.ofHom k))

end ModuleCat

namespace Module

/-- **Existence of an injective cogenerator over every ring.** Every associative unital ring
`R : Type u` admits a left `R`-module `E : Type u` which is simultaneously injective
(`Module.Injective R E`) and a cogenerator (`PaperLib.Module.IsCogenerator R E`). -/
theorem exists_injective_cogenerator (R : Type u) [Ring R] :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module R E),
      _root_.Module.Injective R E ∧ Module.IsCogenerator R E := by
  have hsep : CategoryTheory.IsSeparator (_root_.ModuleCat.of R R) :=
    _root_.ModuleCat.isSeparator_of_isGenerator (_root_.ModuleCat.of R R)
  have : EnoughInjectives (_root_.ModuleCat.{u} R) := _root_.ModuleCat.enoughInjectives.{u, u} R
  obtain ⟨E, hEinj, hEcosep⟩ :=
    CategoryTheory.Abelian.has_injective_coseparator (_root_.ModuleCat.of R R) hsep
  have : CategoryTheory.Injective (_root_.ModuleCat.of R E) := hEinj
  exact ⟨E, inferInstance, inferInstance,
    _root_.Module.injective_module_of_injective_object R E,
    (ModuleCat.isCoseparator_iff_isCogenerator E).mp hEcosep⟩

/-! ### 6. Canonical Instances and Sharpness Witnesses (`DivisionRing`, `ℚ ⧸ ℤ`, and `ℤ`) -/

/-- Every division ring `K` is a cogenerator as a left module over itself. -/
instance IsCogenerator.divisionRingSelf (K : Type u) [DivisionRing K] :
    Module.IsCogenerator K K := by
  rw [Module.isCogenerator_iff_forall_ne_zero]
  intro V _ _ v hv
  have hinj : Function.Injective (LinearMap.toSpanSingleton K V v) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    exact hv (by simpa [hc0] using congrArg (c⁻¹ • ·) hc)
  obtain ⟨h, hh⟩ := _root_.Module.Injective.extension_property K K K V
    (LinearMap.toSpanSingleton K V v) hinj LinearMap.id
  refine ⟨h, ?_⟩
  have h1 : h v = 1 := by simpa using LinearMap.congr_fun hh (1 : K)
  rw [h1]
  exact one_ne_zero

end Module

namespace Rat

/-- **Injectivity of `ℚ ⧸ ℤ` over `ℤ`.** The quotient `ℚ ⧸ (1 : Submodule ℤ ℚ)` is an injective
`ℤ`-module. -/
theorem injective_int_quotient_one :
    _root_.Module.Injective ℤ (ℚ ⧸ (1 : Submodule ℤ ℚ)) :=
  have : IsDivisibleBy (ℚ ⧸ (1 : Submodule ℤ ℚ)) ℕ :=
    QuotientAddGroup.isDivisibleBy (1 : Submodule ℤ ℚ).toAddSubgroup
  (_root_.Module.Baer.of_isDivisibleBy _).injective

/-- **`ℚ ⧸ ℤ` is an injective cogenerator over `ℤ`.** -/
instance instIsCogeneratorIntQuotientOne :
    Module.IsCogenerator ℤ (ℚ ⧸ (1 : Submodule ℤ ℚ)) := by
  have : _root_.Module.Injective ℤ (ℚ ⧸ (1 : Submodule ℤ ℚ)) := Rat.injective_int_quotient_one
  rw [Module.isCogenerator_iff_forall_isMaximal]
  intro 𝔪 h𝔪
  obtain ⟨m, rfl⟩ := IsPrincipalIdealRing.principal 𝔪
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Submodule.span_zero_singleton] at h𝔪
    have hbot : (⊥ : Ideal ℤ) = Ideal.span {(2 : ℤ)} :=
      h𝔪.eq_of_le (J := Ideal.span {(2 : ℤ)})
        (fun htop ↦ by
          rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
          obtain ⟨k, hk⟩ := htop
          omega) bot_le
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := by
      rw [hbot]
      exact Ideal.mem_span_singleton_self 2
    exact (by decide : (2 : ℤ) ≠ 0) ((Submodule.mem_bot ℤ).mp h2)
  let x : ℚ ⧸ (1 : Submodule ℤ ℚ) :=
    (1 : Submodule ℤ ℚ).mkQ ((m : ℚ)⁻¹)
  have hmx : m • x = 0 := by
    have hmℚ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm0
    change (1 : Submodule ℤ ℚ).mkQ (m • (m : ℚ)⁻¹) = 0
    rw [zsmul_eq_mul, mul_inv_cancel₀ hmℚ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.one_le.mp le_rfl
  have hx0 : x ≠ 0 := by
    intro hx
    change (1 : Submodule ℤ ℚ).mkQ ((m : ℚ)⁻¹) = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.one_eq_span,
      Submodule.mem_span_singleton] at hx
    obtain ⟨z, hz⟩ := hx
    have hmℚ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm0
    have hzm1 : z * m = 1 := by
      have hq : (z : ℚ) * (m : ℚ) = 1 := by
        calc (z : ℚ) * (m : ℚ) = (z • (1 : ℚ)) * (m : ℚ) := by simp
          _ = (m : ℚ)⁻¹ * (m : ℚ) := by rw [hz]
          _ = 1 := inv_mul_cancel₀ hmℚ
      exact_mod_cast hq
    apply h𝔪.ne_top
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    exact ⟨z, hzm1.symm.trans (mul_comm z m)⟩
  let φ : ℤ ⧸ Ideal.span {m} →ₗ[ℤ] ℚ ⧸ (1 : Submodule ℤ ℚ) :=
    ((Ideal.span {m}).quotientLinearMapEquivTorsionBySet _).symm
      ⟨x, (Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨r, hr⟩ ↦ by
        rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hr
        obtain ⟨k, rfl⟩ := hr
        change (m * k) • x = 0
        rw [mul_comm, mul_smul, hmx, smul_zero]⟩
  refine ⟨⟨φ, 0, fun hφ0 ↦ hx0 ?_⟩⟩
  have happ := congrArg (Subtype.val ∘ (Ideal.span {m}).quotientLinearMapEquivTorsionBySet _) hφ0
  simpa [φ] using happ

end Rat

namespace Int

/-- **Failure of `ℤ` to cogenerate `ℤ`-modules.** The regular module `ℤ` is not a cogenerator over
`ℤ`, witnessed by the nonzero torsion element `(1 : ℤ ⧸ Ideal.span {(2 : ℤ)})`. -/
theorem not_isCogenerator_self : ¬ Module.IsCogenerator ℤ ℤ := by
  intro hcog
  let M := ℤ ⧸ Ideal.span {(2 : ℤ)}
  have h1 : (1 : M) ≠ 0 := by
    intro h0
    have hmem : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} :=
      (Ideal.Quotient.eq_zero_iff_mem).mp h0
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨k, hk⟩ := hmem
    omega
  obtain ⟨h, hh⟩ := Module.IsCogenerator.exists_apply_ne_zero (R := ℤ) (E := ℤ) h1
  apply hh
  have h2m : (2 : ℤ) • (1 : M) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 2 = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have h2z : (2 : ℤ) • h (1 : M) = 0 := by
    rw [← map_smul, h2m, map_zero]
  rw [smul_eq_mul] at h2z
  exact (mul_eq_zero.mp h2z).resolve_left (by decide)

end Int

end PaperLib
