/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Colimit.DirectLimit

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Enochs–Jenda Class Covers, Wakamatsu's Lemma, and Direct Limits of Precovers

Following Enochs and Jenda's relative homological algebra over an arbitrary associative unital ring
`R` (in exact dual analogy with relative injectivity and class envelopes), this module develops
relative projectivity, right minimality, precovers, and `P`-covers of left `R`-modules, proves
uniqueness of `P`-covers up to `R`-linear isomorphism, characterizes `TauCeti.IsProjectiveCover` as
a cover with respect to the class of projective modules, establishes functorial lifting and
epimorphic/isomorphic permanence between projective covers, proves **Wakamatsu's lemma** for
extension-closed classes of left `R`-modules (both via splitting of short exact sequences and via
derived `Ext¹` vanishing in `ModuleCat R`), and develops direct limits of precovers and sequential
direct limits along fixing endomorphisms. All results are proved unconditionally under standard
Lean axioms. (See `PaperLib.Algebra.Module.ClassCover.Enochs` for Enochs's covering theorem for
precovering classes closed under direct limits.)

## Main definitions

* `LinearMap.IsRelProjective`: relative projectivity (`E`-projectivity) of an `R`-linear map
  `u : K →ₗ[R] M` with respect to a left `R`-module `E`.
* `LinearMap.HasClassRelProjectivity`: relative projectivity of `u : K →ₗ[R] M` with respect to
  every module in a class `P` of left `R`-modules.
* `LinearMap.IsRightMinimal`: right minimality of an `R`-linear map `u : A →ₗ[R] M` (every
  endomorphism `φ : A →ₗ[R] A` with `u.comp φ = u` is bijective).
* `LinearMap.IsPrecover`, `LinearMap.IsCover`: Enochs–Jenda `P`-precovers and right-minimal
  `P`-covers of a left `R`-module.
* `PaperLib.Algebra.Module.IsPrecoveringClass`, `PaperLib.Algebra.Module.IsCoveringClass`:
  classes of left `R`-modules admitting precovers, respectively covers, for all modules.
* `PaperLib.Algebra.Module.IsExtensionClosed`, `PaperLib.Algebra.Module.IsRightExtOneOrthogonal`:
  extension-closed classes and the right `Ext¹`-orthogonal `F^{⊥₁}` characterized by split
  short exact sequences (equivalently vanishing of `CategoryTheory.Abelian.Ext _ _ 1`).
* `PaperLib.Algebra.Module.IsClosedUnderDirectLimits`: closure of a class of left `R`-modules
  under nonempty directed limits.
* `PaperLib.Algebra.Module.seqLimit`, `PaperLib.Algebra.Module.seqLimitOf`,
  `PaperLib.Algebra.Module.seqLimitLift`: sequential `ℕ`-indexed direct limit along a linear
  endomorphism together with its canonical insertion maps and universal-property lift.

## Main results

* `LinearMap.IsCover.bijective_of_comp_eq`, `LinearMap.IsCover.exists_linearEquiv`: uniqueness of
  `P`-covers up to `R`-linear isomorphism commuting with the cover maps.
* `TauCeti.IsProjectiveCover.isRightMinimal`, `TauCeti.isProjectiveCover_iff_isCover`:
  cross-universe right minimality of projective covers and equivalence between
  `TauCeti.IsProjectiveCover` and `LinearMap.IsCover` for the class of projective left
  `R`-modules.
* `TauCeti.IsProjectiveCover.exists_lift`, `TauCeti.IsProjectiveCover.surjective_of_comp_eq`,
  `TauCeti.IsProjectiveCover.bijective_of_comp_eq_of_bijective`: functorial lifting across arbitrary
  linear maps and permanence of surjectivity and bijectivity for lifts between projective covers.
* `PaperLib.Algebra.Module.isCover_rangeRestrict`,
  `PaperLib.Algebra.Module.surjective_of_prop_ring_isPrecover`: corestriction of precovers and
  covers onto `LinearMap.range u` and surjectivity criterion when `R` belongs to the class.
* `PaperLib.Algebra.Module.wakamatsu_of_isCover`,
  `PaperLib.Algebra.Module.ext_one_eq_zero_ker_of_isCover`: **Wakamatsu's lemma**
  (`ker u ∈ P^{⊥₁}` and `Ext¹(C, ker u) = 0` for `C ∈ P`).
* `PaperLib.Algebra.Module.directLimit_isPrecover`,
  `PaperLib.Algebra.Module.seqLimitLift_isPrecover`: closure of `P`-precovers under directed and
  sequential direct limits.

## References

* E. E. Enochs, *Injective and flat covers, envelopes and resolvents*, Israel J. Math. **39**
  (1981), 189–209, `doi:10.1007/bf02760849`.
* T. Wakamatsu, *On modules with trivial self-extensions*, J. Algebra **114** (1988), 106–114,
  `doi:10.1016/0021-8693(88)90215-3`.
* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Springer, 1992,
  `doi:10.1007/978-1-4612-4418-9`.
* J. Xu, *Flat Covers of Modules*, Lecture Notes in Mathematics **1634**, Springer, 1996,
  `doi:10.1007/bfb0094173`.
* E. E. Enochs and O. M. G. Jenda, *Relative Homological Algebra*, De Gruyter, 2000,
  `doi:10.1515/9783110803662`.
* R. Göbel and J. Trlifaj, *Approximations and Endomorphism Algebras of Modules*, De Gruyter, 2006,
  `doi:10.1515/9783110199727`.
* Hossein Faridian, *A Note on Projective Modules*, arXiv:2011.08086 (2020) (source licensed
  under CC BY 4.0).
-/

public section

/-! ### 1. Relative projectivity, right minimality, and module covers -/

section RelativeProjectivityDefs

universe u

variable {R K M : Type u} [Ring R]
  [AddCommGroup K] [Module R K]
  [AddCommGroup M] [Module R M]

/-- An `R`-linear map `u : K →ₗ[R] M` is relatively projective with respect to a left `R`-module
`E` (`E`-projective) if every `R`-linear map `g : E →ₗ[R] M` lifts along `u` to
`h : E →ₗ[R] K` satisfying `u.comp h = g`. -/
@[expose]
def LinearMap.IsRelProjective (u : K →ₗ[R] M) (E : Type u) [AddCommGroup E] [Module R E] :
    Prop :=
  ∀ g : E →ₗ[R] M, ∃ h : E →ₗ[R] K, u.comp h = g

/-- Definitional expansion of `LinearMap.IsRelProjective`. -/
theorem LinearMap.isRelProjective_def (u : K →ₗ[R] M) (E : Type u)
    [AddCommGroup E] [Module R E] :
    u.IsRelProjective E = (∀ g : E →ₗ[R] M, ∃ h : E →ₗ[R] K, u.comp h = g) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsRelProjective`. -/
@[grind =]
theorem LinearMap.isRelProjective_iff (u : K →ₗ[R] M) (E : Type u)
    [AddCommGroup E] [Module R E] :
    u.IsRelProjective E ↔ ∀ g : E →ₗ[R] M, ∃ h : E →ₗ[R] K, u.comp h = g :=
  Iff.rfl

/-- Existence form of `LinearMap.IsRelProjective`. -/
theorem LinearMap.IsRelProjective.exists_comp_eq {u : K →ₗ[R] M} {E : Type u}
    [AddCommGroup E] [Module R E] (hu : u.IsRelProjective E) (g : E →ₗ[R] M) :
    ∃ h : E →ₗ[R] K, u.comp h = g :=
  hu g

end RelativeProjectivityDefs

section RightMinimal

variable {R : Type*} {A : Type*} {M : Type*} [Semiring R]
  [AddCommMonoid A] [Module R A]
  [AddCommMonoid M] [Module R M]

/-- An `R`-linear map `u : A →ₗ[R] M` is right minimal if every `R`-linear endomorphism
`φ : A →ₗ[R] A` satisfying `u.comp φ = u` is bijective. -/
@[expose]
def LinearMap.IsRightMinimal (u : A →ₗ[R] M) : Prop :=
  ∀ φ : A →ₗ[R] A, u.comp φ = u → Function.Bijective φ

/-- Definitional expansion of `LinearMap.IsRightMinimal`. -/
theorem LinearMap.isRightMinimal_def (u : A →ₗ[R] M) :
    u.IsRightMinimal = (∀ φ : A →ₗ[R] A, u.comp φ = u → Function.Bijective φ) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsRightMinimal`. -/
@[grind =]
theorem LinearMap.isRightMinimal_iff (u : A →ₗ[R] M) :
    u.IsRightMinimal ↔ ∀ φ : A →ₗ[R] A, u.comp φ = u → Function.Bijective φ :=
  Iff.rfl

/-- Any endomorphism commuting with a right-minimal `R`-linear map is bijective. -/
theorem LinearMap.IsRightMinimal.bijective_of_comp_eq {u : A →ₗ[R] M} (hu : u.IsRightMinimal)
    {φ : A →ₗ[R] A} (hφ : u.comp φ = u) : Function.Bijective φ :=
  hu φ hφ

/-- For every left `R`-module `A`, the identity homomorphism `LinearMap.id : A →ₗ[R] A` is right
minimal. -/
@[simp]
theorem LinearMap.isRightMinimal_id : (LinearMap.id : A →ₗ[R] A).IsRightMinimal :=
  fun φ hφ ↦ (LinearMap.id_comp φ ▸ hφ) ▸ Function.bijective_id

end RightMinimal

section RelativeProjectivityAndCovers

universe u

variable {R K M A A' E : Type u} [Ring R]
  [AddCommGroup K] [Module R K]
  [AddCommGroup M] [Module R M]
  [AddCommGroup A] [Module R A]
  [AddCommGroup A'] [Module R A']
  [AddCommGroup E] [Module R E]

/-- The identity homomorphism `LinearMap.id : M →ₗ[R] M` is relatively projective with respect
to every left `R`-module `E`. -/
@[simp]
theorem LinearMap.isRelProjective_id : (LinearMap.id : M →ₗ[R] M).IsRelProjective E :=
  fun g ↦ ⟨g, LinearMap.id_comp g⟩

/-- Every surjective `R`-linear map `u : K →ₗ[R] M` is `E`-projective for every projective left
`R`-module `E`. -/
theorem Module.Projective.isRelProjective [Module.Projective R E] {u : K →ₗ[R] M}
    (hu : Function.Surjective u) : u.IsRelProjective E := fun g ↦
  Module.projective_lifting_property u g hu

/-- An `R`-linear map `u : K →ₗ[R] M` has class relative projectivity with respect to a class
`P` of left `R`-modules if `u` is `C`-projective for every module `C` satisfying `P C`. -/
@[expose]
def LinearMap.HasClassRelProjectivity (u : K →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) : Prop :=
  ∀ ⦃C : Type u⦄ [AddCommGroup C] [Module R C], P C → u.IsRelProjective C

/-- Definitional expansion of `LinearMap.HasClassRelProjectivity`. -/
theorem LinearMap.hasClassRelProjectivity_def (u : K →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.HasClassRelProjectivity P =
      (∀ ⦃C : Type u⦄ [AddCommGroup C] [Module R C], P C → u.IsRelProjective C) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.HasClassRelProjectivity`. -/
@[grind =]
theorem LinearMap.hasClassRelProjectivity_iff (u : K →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.HasClassRelProjectivity P ↔
      ∀ ⦃C : Type u⦄ [AddCommGroup C] [Module R C], P C → u.IsRelProjective C :=
  Iff.rfl

/-- Extracting `C`-projectivity from `LinearMap.HasClassRelProjectivity` for `P C`. -/
theorem LinearMap.HasClassRelProjectivity.isRelProjective
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    {u : K →ₗ[R] M} (hu : u.HasClassRelProjectivity P)
    {C : Type u} [AddCommGroup C] [Module R C] (hC : P C) :
    u.IsRelProjective C :=
  hu hC

/-- Lifting a map from `C` satisfying `P C` along `u` with `LinearMap.HasClassRelProjectivity`. -/
theorem LinearMap.HasClassRelProjectivity.exists_comp_eq
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    {u : K →ₗ[R] M} (hu : u.HasClassRelProjectivity P)
    {C : Type u} [AddCommGroup C] [Module R C] (hC : P C) (g : C →ₗ[R] M) :
    ∃ h : C →ₗ[R] K, u.comp h = g :=
  hu hC g

/-- The identity homomorphism `LinearMap.id : M →ₗ[R] M` has class relative projectivity with
respect to every class `P` of left `R`-modules. -/
@[simp]
theorem LinearMap.hasClassRelProjectivity_id
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} :
    (LinearMap.id : M →ₗ[R] M).HasClassRelProjectivity P :=
  fun _ _ _ _ ↦ LinearMap.isRelProjective_id

/-- An `R`-linear map `u : A →ₗ[R] M` is a `P`-precover if `P A` holds and `u` has class
relative projectivity with respect to `P`. -/
@[expose]
def LinearMap.IsPrecover (u : A →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) : Prop :=
  P A ∧ u.HasClassRelProjectivity P

/-- Definitional expansion of `LinearMap.IsPrecover`. -/
theorem LinearMap.isPrecover_def (u : A →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.IsPrecover P = (P A ∧ u.HasClassRelProjectivity P) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsPrecover`. -/
@[grind =]
theorem LinearMap.isPrecover_iff (u : A →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.IsPrecover P ↔ P A ∧ u.HasClassRelProjectivity P :=
  Iff.rfl

/-- The domain of a `P`-precover satisfies `P`. -/
theorem LinearMap.IsPrecover.prop {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsPrecover P) :
    P A :=
  hu.1

/-- Every `P`-precover has class relative projectivity with respect to `P`. -/
theorem LinearMap.IsPrecover.hasClassRelProjectivity {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsPrecover P) :
    u.HasClassRelProjectivity P :=
  hu.2

/-- Lifting a map from `C` satisfying `P C` along a `P`-precover. -/
theorem LinearMap.IsPrecover.exists_comp_eq {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsPrecover P)
    {C : Type u} [AddCommGroup C] [Module R C] (hC : P C) (g : C →ₗ[R] M) :
    ∃ h : C →ₗ[R] A, u.comp h = g :=
  hu.2 hC g

/-- For every left `R`-module `A` satisfying `P A`, `LinearMap.id : A →ₗ[R] A` is a
`P`-precover. -/
@[simp]
theorem LinearMap.isPrecover_id {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    (hA : P A) : (LinearMap.id : A →ₗ[R] A).IsPrecover P :=
  ⟨hA, LinearMap.hasClassRelProjectivity_id⟩

/-- An `R`-linear map `u : A →ₗ[R] M` is a `P`-cover if it is both a `P`-precover and right
minimal. -/
@[expose]
def LinearMap.IsCover (u : A →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) : Prop :=
  u.IsPrecover P ∧ u.IsRightMinimal

/-- Definitional expansion of `LinearMap.IsCover`. -/
theorem LinearMap.isCover_def (u : A →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.IsCover P = (u.IsPrecover P ∧ u.IsRightMinimal) :=
  rfl

/-- Logical equivalence characterization of `LinearMap.IsCover`. -/
@[grind =]
theorem LinearMap.isCover_iff (u : A →ₗ[R] M)
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    u.IsCover P ↔ u.IsPrecover P ∧ u.IsRightMinimal :=
  Iff.rfl

/-- Every `P`-cover is a `P`-precover. -/
theorem LinearMap.IsCover.isPrecover {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsCover P) :
    u.IsPrecover P :=
  hu.1

/-- The domain of a `P`-cover satisfies `P`. -/
theorem LinearMap.IsCover.prop {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsCover P) :
    P A :=
  hu.1.1

/-- Every `P`-cover has class relative projectivity with respect to `P`. -/
theorem LinearMap.IsCover.hasClassRelProjectivity {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsCover P) :
    u.HasClassRelProjectivity P :=
  hu.1.2

/-- Every `P`-cover is right minimal. -/
theorem LinearMap.IsCover.isRightMinimal {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsCover P) :
    u.IsRightMinimal :=
  hu.2

/-- Lifting a map from `C` satisfying `P C` along a `P`-cover. -/
theorem LinearMap.IsCover.exists_comp_eq {u : A →ₗ[R] M}
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hu : u.IsCover P)
    {C : Type u} [AddCommGroup C] [Module R C] (hC : P C) (g : C →ₗ[R] M) :
    ∃ h : C →ₗ[R] A, u.comp h = g :=
  hu.1.2 hC g

/-- For every left `R`-module `A` satisfying `P A`, `LinearMap.id : A →ₗ[R] A` is a
`P`-cover. -/
@[simp]
theorem LinearMap.isCover_id {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    (hA : P A) : (LinearMap.id : A →ₗ[R] A).IsCover P :=
  ⟨LinearMap.isPrecover_id hA, LinearMap.isRightMinimal_id⟩

/-- Any `R`-linear map between the domains of two `P`-covers of `M` that commutes with the cover
maps is automatically bijective. -/
theorem LinearMap.IsCover.bijective_of_comp_eq
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    {u : A →ₗ[R] M} {u' : A' →ₗ[R] M} (hu : u.IsCover P) (hu' : u'.IsCover P)
    {f : A →ₗ[R] A'} (hcomp : u'.comp f = u) : Function.Bijective f := by
  obtain ⟨g, hg⟩ := hu.hasClassRelProjectivity hu'.prop u'
  have hgf : Function.Bijective (g.comp f) :=
    hu.isRightMinimal (g.comp f) (by rw [← LinearMap.comp_assoc, hg, hcomp])
  have hfg : Function.Bijective (f.comp g) :=
    hu'.isRightMinimal (f.comp g) (by rw [← LinearMap.comp_assoc, hcomp, hg])
  exact ⟨Function.Injective.of_comp hgf.1, Function.Surjective.of_comp hfg.2⟩

/-- Uniqueness of `P`-covers up to isomorphism: any two `P`-covers `u : A →ₗ[R] M` and
`u' : A' →ₗ[R] M` of the same module `M` are intertwined by an `R`-linear isomorphism
`e : A ≃ₗ[R] A'` satisfying `u'.comp e.toLinearMap = u`. -/
theorem LinearMap.IsCover.exists_linearEquiv
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    {u : A →ₗ[R] M} {u' : A' →ₗ[R] M} (hu : u.IsCover P) (hu' : u'.IsCover P) :
    ∃ e : A ≃ₗ[R] A', u'.comp e.toLinearMap = u := by
  obtain ⟨f, hf⟩ := hu'.hasClassRelProjectivity hu.prop u
  exact ⟨LinearEquiv.ofBijective f (hu.bijective_of_comp_eq hu' hf), hf⟩

end RelativeProjectivityAndCovers

/-! ### 2. Characterization of projective covers and functorial lifting -/

namespace TauCeti

section Characterization

universe u v w

/-- Every projective cover `π : P →ₗ[R] M` (over any semiring and across arbitrary universes)
is right minimal. -/
theorem IsProjectiveCover.isRightMinimal {R : Type u} {M : Type v} {P : Type w}
    [Semiring R] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    {π : P →ₗ[R] M} (hπ : IsProjectiveCover π) : π.IsRightMinimal :=
  fun _ hφ ↦ hπ.bijective_of_comp_eq hπ hφ

/-- Bridge between `TauCeti.IsProjectiveCover` and `LinearMap.IsCover`: for a projective left
`R`-module `P` in the same universe as `R`, an `R`-linear map `π : P →ₗ[R] M` is a projective
cover if and only if it is a cover with respect to the class of projective left `R`-modules. -/
theorem isProjectiveCover_iff_isCover {R M P : Type u} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [Module.Projective R P]
    {π : P →ₗ[R] M} :
    IsProjectiveCover π ↔ π.IsCover (fun C _ _ ↦ Module.Projective R C) := by
  constructor
  · intro hcov
    refine ⟨⟨‹_›, fun C _ _ _ ↦ Module.Projective.isRelProjective hcov.surjective⟩,
      hcov.isRightMinimal⟩
  · intro hcov
    have hsurj : Function.Surjective π := fun m ↦ by
      obtain ⟨h, hh⟩ := hcov.exists_comp_eq (C := R) (Module.Projective.of_free)
        (LinearMap.toSpanSingleton R M m)
      exact ⟨h 1, by simpa using DFunLike.congr_fun hh 1⟩
    have hsuper : IsSuperfluous (LinearMap.ker π) := by
      rw [isSuperfluous_iff]
      intro L hL
      have hπL : Function.Surjective (π ∘ₗ L.subtype) := fun m ↦ by
        obtain ⟨x, rfl⟩ := hsurj m
        have hx : x ∈ LinearMap.ker π ⊔ L := hL ▸ Submodule.mem_top
        obtain ⟨k, hk, l, hl, hkl⟩ := Submodule.mem_sup.mp hx
        refine ⟨⟨l, hl⟩, ?_⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype]
        rw [← hkl, map_add, LinearMap.mem_ker.mp hk, zero_add]
      obtain ⟨g, hg⟩ := Module.projective_lifting_property (π ∘ₗ L.subtype) π hπL
      have hbij : Function.Bijective (L.subtype.comp g) :=
        hcov.isRightMinimal (L.subtype.comp g) (by rw [← LinearMap.comp_assoc]; exact hg)
      refine eq_top_iff.mpr fun x _ ↦ ?_
      obtain ⟨y, hy⟩ := hbij.2 x
      exact hy ▸ (g y).property
    exact ⟨‹_›, hsurj, hsuper⟩

end Characterization

section Functoriality

/-- **Functorial lifting along projective covers**: any `R`-linear map `f : M →ₗ[R] N` lifts to
an `R`-linear map `ftilde : PM →ₗ[R] PN` between given projective covers of `M` and `N`
satisfying `πN ∘ₗ ftilde = f ∘ₗ πM`. -/
theorem IsProjectiveCover.exists_lift {R : Type*} {M : Type*} {N : Type*}
    {PM : Type*} {PN : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid PM] [Module R PM] [AddCommMonoid PN] [Module R PN]
    {πM : PM →ₗ[R] M} {πN : PN →ₗ[R] N}
    (hπM : IsProjectiveCover πM) (hπN : IsProjectiveCover πN) (f : M →ₗ[R] N) :
    ∃ ftilde : PM →ₗ[R] PN, πN ∘ₗ ftilde = f ∘ₗ πM := by
  have := hπM.projective
  exact Module.projective_lifting_property πN (f ∘ₗ πM) hπN.surjective

/-- Any `R`-linear lift `g : PM →ₗ[R] PN` of a surjective `R`-linear map `f : M →ₗ[R] N`
between projective covers (`πN ∘ₗ g = f ∘ₗ πM`) is surjective. -/
theorem IsProjectiveCover.surjective_of_comp_eq {R : Type*} {M : Type*} {N : Type*}
    {PM : Type*} {PN : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup PM] [Module R PM] [AddCommGroup PN] [Module R PN]
    {πM : PM →ₗ[R] M} {πN : PN →ₗ[R] N}
    (hπM : IsProjectiveCover πM) (hπN : IsProjectiveCover πN)
    {f : M →ₗ[R] N} (hf : Function.Surjective f)
    {g : PM →ₗ[R] PN} (hcomp : πN ∘ₗ g = f ∘ₗ πM) : Function.Surjective g :=
  hπN.isSuperfluous_ker.surjective_of_surjective_comp
    (by rw [hcomp]; exact hf.comp hπM.surjective)

/-- Any `R`-linear lift `g : PM →ₗ[R] PN` of a bijective `R`-linear map `f : M →ₗ[R] N`
between projective covers (`πN ∘ₗ g = f ∘ₗ πM`) is bijective. -/
theorem IsProjectiveCover.bijective_of_comp_eq_of_bijective {R : Type*} {M : Type*} {N : Type*}
    {PM : Type*} {PN : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup PM] [Module R PM] [AddCommGroup PN] [Module R PN]
    {πM : PM →ₗ[R] M} {πN : PN →ₗ[R] N}
    (hπM : IsProjectiveCover πM) (hπN : IsProjectiveCover πN)
    {f : M →ₗ[R] N} (hf : Function.Bijective f)
    {g : PM →ₗ[R] PN} (hcomp : πN ∘ₗ g = f ∘ₗ πM) : Function.Bijective g := by
  let e : M ≃ₗ[R] N := LinearEquiv.ofBijective f hf
  have hπN' : IsProjectiveCover (e.symm.toLinearMap ∘ₗ πN) :=
    hπN.comp e.symm.surjective (by rw [e.symm.ker]; exact isSuperfluous_bot)
  refine hπM.bijective_of_comp_eq hπN' (LinearMap.ext fun x ↦ ?_)
  simpa [LinearMap.comp_apply, e] using congrArg e.symm (DFunLike.congr_fun hcomp x)

end Functoriality

end TauCeti

/-! ### 3. Non-vacuity and separation witnesses -/

section Witnesses

universe u

/-- Whenever `M` is a nontrivial left `R`-module, the first-factor projection
`LinearMap.fst R M M : M × M →ₗ[R] M` is not right minimal. -/
theorem LinearMap.not_isRightMinimal_fst_of_nontrivial {R : Type*} {M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [Nontrivial M] :
    ¬ (LinearMap.fst R M M).IsRightMinimal := by
  intro hmin
  let φ : (M × M) →ₗ[R] (M × M) := (LinearMap.inl R M M).comp (LinearMap.fst R M M)
  have hφ : (LinearMap.fst R M M).comp φ = LinearMap.fst R M M := by
    ext x <;> simp [φ]
  have hbij := hmin φ hφ
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have heq : ((0 : M), m) = ((0 : M), (0 : M)) := hbij.1 (by simp [φ])
  exact hm (Prod.mk.inj heq).2

/-- Whenever `M` is a nontrivial left `R`-module, `LinearMap.fst R M M` is not a `P`-cover for
any class `P` of left `R`-modules. -/
theorem LinearMap.not_isCover_fst_of_nontrivial {R M : Type u} [Ring R] [AddCommGroup M]
    [Module R M] [Nontrivial M] {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} :
    ¬ (LinearMap.fst R M M).IsCover P :=
  fun hu ↦ LinearMap.not_isRightMinimal_fst_of_nontrivial hu.isRightMinimal

/-- Over `ℚ`, the identity map `LinearMap.id : ℚ →ₗ[ℚ] ℚ` is a projective cover in the
`LinearMap.IsCover` sense. -/
theorem LinearMap.isCover_id_rat :
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ).IsCover (fun C _ _ ↦ Module.Projective ℚ C) :=
  LinearMap.isCover_id (inferInstance : Module.Projective ℚ ℚ)

/-- Over `ℚ`, the first projection `LinearMap.fst ℚ ℚ ℚ : ℚ × ℚ →ₗ[ℚ] ℚ` is a
projective precover. -/
theorem LinearMap.isPrecover_fst_rat :
    (LinearMap.fst ℚ ℚ ℚ).IsPrecover (fun C _ _ ↦ Module.Projective ℚ C) :=
  ⟨inferInstance, fun _ _ _ _ g ↦ ⟨(LinearMap.inl ℚ ℚ ℚ).comp g, by ext; simp⟩⟩

/-- Over `ℚ`, the first projection `LinearMap.fst ℚ ℚ ℚ : ℚ × ℚ →ₗ[ℚ] ℚ` is not
right minimal. -/
theorem LinearMap.not_isRightMinimal_fst_rat : ¬ (LinearMap.fst ℚ ℚ ℚ).IsRightMinimal :=
  LinearMap.not_isRightMinimal_fst_of_nontrivial

/-- Over `ℚ`, the first projection `LinearMap.fst ℚ ℚ ℚ : ℚ × ℚ →ₗ[ℚ] ℚ` is a
projective precover that is not a projective cover. -/
theorem LinearMap.not_isCover_fst_rat :
    ¬ (LinearMap.fst ℚ ℚ ℚ).IsCover (fun C _ _ ↦ Module.Projective ℚ C) :=
  LinearMap.not_isCover_fst_of_nontrivial

end Witnesses

/-! ### 4. Module classes, extension closure, and Wakamatsu's lemma -/

namespace PaperLib.Algebra.Module

section ModuleClassesAndOrthogonal

universe u

variable {R : Type u} [Ring R]

/-- A class `P` of left `R`-modules is a *precovering class* if every left `R`-module `M` in the
same universe admits a `P`-precover `u : A →ₗ[R] M`. -/
@[expose]
def IsPrecoveringClass (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M],
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module R A) (u : A →ₗ[R] M), u.IsPrecover P

/-- Definitional expansion of `PaperLib.Algebra.Module.IsPrecoveringClass`. -/
theorem isPrecoveringClass_def (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    IsPrecoveringClass P =
      (∀ (M : Type u) [AddCommGroup M] [Module R M],
        ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module R A) (u : A →ₗ[R] M),
          u.IsPrecover P) :=
  rfl

/-- Logical equivalence characterization of `PaperLib.Algebra.Module.IsPrecoveringClass`. -/
@[grind =]
theorem isPrecoveringClass_iff (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    IsPrecoveringClass P ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M],
        ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module R A) (u : A →ₗ[R] M),
          u.IsPrecover P :=
  Iff.rfl

/-- Extracting a `P`-precover of `M` from `IsPrecoveringClass P`. -/
theorem IsPrecoveringClass.exists_isPrecover
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hP : IsPrecoveringClass P)
    (M : Type u) [AddCommGroup M] [Module R M] :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module R A) (u : A →ₗ[R] M), u.IsPrecover P :=
  hP M

/-- A class `P` of left `R`-modules is a *covering class* if every left `R`-module `M` in the same
universe admits a `P`-cover `u : A →ₗ[R] M`. -/
@[expose]
def IsCoveringClass (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M],
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module R A) (u : A →ₗ[R] M), u.IsCover P

/-- Definitional expansion of `PaperLib.Algebra.Module.IsCoveringClass`. -/
theorem isCoveringClass_def (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    IsCoveringClass P =
      (∀ (M : Type u) [AddCommGroup M] [Module R M],
        ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module R A) (u : A →ₗ[R] M), u.IsCover P) :=
  rfl

/-- Logical equivalence characterization of `PaperLib.Algebra.Module.IsCoveringClass`. -/
@[grind =]
theorem isCoveringClass_iff (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    IsCoveringClass P ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M],
        ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module R A) (u : A →ₗ[R] M), u.IsCover P :=
  Iff.rfl

/-- Extracting a `P`-cover of `M` from `IsCoveringClass P`. -/
theorem IsCoveringClass.exists_isCover
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hP : IsCoveringClass P)
    (M : Type u) [AddCommGroup M] [Module R M] :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module R A) (u : A →ₗ[R] M), u.IsCover P :=
  hP M

/-- Every covering class of left `R`-modules is a precovering class. -/
theorem IsCoveringClass.isPrecoveringClass
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hP : IsCoveringClass P) :
    IsPrecoveringClass P := fun M _ _ ↦ by
  obtain ⟨A, _, _, u, hu⟩ := hP M
  exact ⟨A, inferInstance, inferInstance, u, hu.isPrecover⟩

/-- A class `P` of left `R`-modules is *extension-closed* if for every short exact sequence
`0 → U → V → W → 0` with `P U` and `P W`, one also has `P V`. -/
@[expose]
def IsExtensionClosed (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) : Prop :=
  ∀ ⦃U V W : Type u⦄ [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (i : U →ₗ[R] V) (p : V →ₗ[R] W),
    P U → P W → Function.Injective i → Function.Surjective p →
      LinearMap.range i = LinearMap.ker p → P V

/-- Definitional expansion of `PaperLib.Algebra.Module.IsExtensionClosed`. -/
theorem isExtensionClosed_def (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    IsExtensionClosed P =
      (∀ ⦃U V W : Type u⦄ [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
        [AddCommGroup W] [Module R W] (i : U →ₗ[R] V) (p : V →ₗ[R] W),
        P U → P W → Function.Injective i → Function.Surjective p →
          LinearMap.range i = LinearMap.ker p → P V) :=
  rfl

/-- Logical equivalence characterization of `PaperLib.Algebra.Module.IsExtensionClosed`. -/
@[grind =]
theorem isExtensionClosed_iff (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    IsExtensionClosed P ↔
      ∀ ⦃U V W : Type u⦄ [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
        [AddCommGroup W] [Module R W] (i : U →ₗ[R] V) (p : V →ₗ[R] W),
        P U → P W → Function.Injective i → Function.Surjective p →
          LinearMap.range i = LinearMap.ker p → P V :=
  Iff.rfl

/-- Extracting `P V` from an extension `0 → U → V → W → 0` when `P` is extension-closed. -/
theorem IsExtensionClosed.prop_mid
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hP : IsExtensionClosed P)
    {U V W : Type u} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {i : U →ₗ[R] V} {p : V →ₗ[R] W}
    (hU : P U) (hW : P W) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hip : LinearMap.range i = LinearMap.ker p) : P V :=
  hP i p hU hW hi hp hip

/-- The *right `Ext¹`-orthogonal* `P^{⊥₁}` of a class `P` of left `R`-modules: the class of
left `R`-modules `K` such that every short exact sequence `0 → K → E → C → 0` with `P C`
splits. -/
@[expose]
def IsRightExtOneOrthogonal (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop)
    (K : Type u) [AddCommGroup K] [Module R K] : Prop :=
  ∀ ⦃C E : Type u⦄ [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E],
    P C → ∀ (j : K →ₗ[R] E) (q : E →ₗ[R] C),
      Function.Injective j → Function.Surjective q → LinearMap.range j = LinearMap.ker q →
      ∃ s : E →ₗ[R] K, s.comp j = LinearMap.id

/-- Definitional expansion of `PaperLib.Algebra.Module.IsRightExtOneOrthogonal`. -/
theorem isRightExtOneOrthogonal_def (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop)
    (K : Type u) [AddCommGroup K] [Module R K] :
    IsRightExtOneOrthogonal P K =
      (∀ ⦃C E : Type u⦄ [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E],
        P C → ∀ (j : K →ₗ[R] E) (q : E →ₗ[R] C),
          Function.Injective j → Function.Surjective q → LinearMap.range j = LinearMap.ker q →
          ∃ s : E →ₗ[R] K, s.comp j = LinearMap.id) :=
  rfl

/-- Logical equivalence characterization of `PaperLib.Algebra.Module.IsRightExtOneOrthogonal`. -/
@[grind =]
theorem isRightExtOneOrthogonal_iff (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop)
    (K : Type u) [AddCommGroup K] [Module R K] :
    IsRightExtOneOrthogonal P K ↔
      ∀ ⦃C E : Type u⦄ [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E],
        P C → ∀ (j : K →ₗ[R] E) (q : E →ₗ[R] C),
          Function.Injective j → Function.Surjective q → LinearMap.range j = LinearMap.ker q →
          ∃ s : E →ₗ[R] K, s.comp j = LinearMap.id :=
  Iff.rfl

/-- Retraction form of `IsRightExtOneOrthogonal`. -/
theorem IsRightExtOneOrthogonal.exists_retraction
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} {K : Type u}
    [AddCommGroup K] [Module R K] (hK : IsRightExtOneOrthogonal P K)
    {C E : Type u} [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E]
    (hC : P C) {j : K →ₗ[R] E} {q : E →ₗ[R] C}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hjq : LinearMap.range j = LinearMap.ker q) :
    ∃ s : E →ₗ[R] K, s.comp j = LinearMap.id :=
  hK hC j q hj hq hjq

/-- Right-splitting section form of `IsRightExtOneOrthogonal`. -/
theorem IsRightExtOneOrthogonal.exists_section
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} {K : Type u}
    [AddCommGroup K] [Module R K] (hK : IsRightExtOneOrthogonal P K)
    {C E : Type u} [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E]
    (hC : P C) {j : K →ₗ[R] E} {q : E →ₗ[R] C}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hjq : LinearMap.range j = LinearMap.ker q) :
    ∃ σ : C →ₗ[R] E, q.comp σ = LinearMap.id := by
  obtain ⟨s, hs⟩ := hK hC j q hj hq hjq
  let σ₀ : E →ₗ[R] E := LinearMap.id - j.comp s
  have hker : LinearMap.ker q ≤ LinearMap.ker σ₀ := by
    intro e he
    have he' : e ∈ LinearMap.range j := hjq.symm ▸ he
    rcases he' with ⟨k, rfl⟩
    have hsk : s (j k) = k := DFunLike.congr_fun hs k
    simp [σ₀, hsk]
  refine ⟨((LinearMap.ker q).liftQ σ₀ hker).comp
    (LinearMap.quotKerEquivOfSurjective q hq).symm.toLinearMap, ?_⟩
  ext c
  obtain ⟨e, rfl⟩ := hq c
  have hqj : q.comp j = 0 := by
    ext k
    have hk : j k ∈ LinearMap.ker q := hjq ▸ LinearMap.mem_range_self j k
    simpa using hk
  have hqjk : q (j (s e)) = 0 := by
    simpa using DFunLike.congr_fun hqj (s e)
  have heq : (LinearMap.quotKerEquivOfSurjective q hq).symm (q e) =
      (LinearMap.ker q).mkQ e := by
    apply (LinearMap.quotKerEquivOfSurjective q hq).injective
    simp [LinearMap.quotKerEquivOfSurjective_apply_mk]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, heq, Submodule.mkQ_apply,
    Submodule.liftQ_apply, LinearMap.id_apply, σ₀, LinearMap.sub_apply, map_sub, hqjk, sub_zero]

section ExtBridge
open CategoryTheory CategoryTheory.Pretriangulated

/-- Equivalence between `IsRightExtOneOrthogonal P K` and vanishing of derived `Ext¹(C, K)`
in `ModuleCat R` for all `C` satisfying `P C`. -/
theorem isRightExtOneOrthogonal_iff_ext_one_eq_zero
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    {K : Type u} [AddCommGroup K] [Module R K] :
    IsRightExtOneOrthogonal P K ↔
      ∀ ⦃C : Type u⦄ [AddCommGroup C] [Module R C], P C →
        ∀ α : Abelian.Ext.{u} (ModuleCat.of R C) (ModuleCat.of R K) 1, α = 0 := by
  classical
  constructor
  · intro hK C _ _ hC α
    let _ := _root_.HasDerivedCategory.standard (ModuleCat.{u} R)
    let F₀ := DerivedCategory.singleFunctor (ModuleCat.{u} R) 0
    obtain ⟨Q, a, b, hT⟩ := distinguished_cocone_triangle₂ α.hom
    have hGE : Q.IsGE 0 := by
      rw [DerivedCategory.isGE_iff]
      intro i hi
      exact (DerivedCategory.HomologySequence.exact₂ _ hT i).isZero_of_both_zeros
        ((DerivedCategory.isZero_of_isGE
          (F₀.obj (ModuleCat.of R K)) 0 i hi).eq_of_src _ _)
        ((DerivedCategory.isZero_of_isGE
          (F₀.obj (ModuleCat.of R C)) 0 i hi).eq_of_tgt _ _)
    have hLE : Q.IsLE 0 := by
      rw [DerivedCategory.isLE_iff]
      intro i hi
      exact (DerivedCategory.HomologySequence.exact₂ _ hT i).isZero_of_both_zeros
        ((DerivedCategory.isZero_of_isLE
          (F₀.obj (ModuleCat.of R K)) 0 i hi).eq_of_src _ _)
        ((DerivedCategory.isZero_of_isLE
          (F₀.obj (ModuleCat.of R C)) 0 i hi).eq_of_tgt _ _)
    obtain ⟨E₁, ⟨eE⟩⟩ :=
      DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Q 0
    let j : ModuleCat.of R K ⟶ E₁ := F₀.preimage (a ≫ eE.hom)
    let q : E₁ ⟶ ModuleCat.of R C := F₀.preimage (eE.inv ≫ b)
    let T' : Triangle (DerivedCategory (ModuleCat.{u} R)) :=
      Triangle.mk (F₀.map j) (F₀.map q) α.hom
    have hT' : T' ∈ distTriang (DerivedCategory (ModuleCat.{u} R)) := by
      refine isomorphic_distinguished _ hT _ ?_
      refine Triangle.isoMk _ _
        (Iso.refl _) eE.symm (Iso.refl _) ?_ ?_ ?_
      · dsimp [T', F₀, j]; simp
      · dsimp [T', F₀, q]; simp
      · dsimp [T']; simp
    have hjq : j ≫ q = 0 := F₀.map_injective (by
      rw [Functor.map_comp, Functor.map_zero]
      exact comp_distTriang_mor_zero₁₂ T' hT')
    have hSE : (ShortComplex.mk j q hjq).ShortExact := by
      let eH := DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0
      have hδ_neg : DerivedCategory.HomologySequence.δ T' (-1) 0 (by lia) = 0 :=
        (DerivedCategory.isZero_of_isGE
          (F₀.obj (ModuleCat.of R C)) 0 (-1) (by lia)).eq_of_src _ _
      have hδ_pos : DerivedCategory.HomologySequence.δ T' 0 1 (by lia) = 0 :=
        (DerivedCategory.isZero_of_isLE
          (F₀.obj (ModuleCat.of R K)) 0 1 (by lia)).eq_of_tgt _ _
      have hmonoH : Mono ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).map T'.mor₁) :=
        (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff
          T' hT' (-1) 0 (by lia)).2 hδ_neg
      have hepiH : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).map T'.mor₂) :=
        (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff
          T' hT' 0 1 (by lia)).2 hδ_pos
      have hexH := DerivedCategory.HomologySequence.exact₂ T' hT' 0
      have hSH := ShortComplex.ShortExact.mk' hexH hmonoH hepiH
      refine ShortComplex.shortExact_of_iso ?_ hSH
      exact ShortComplex.isoMk (eH.app _) (eH.app _) (eH.app _)
        (by simpa [T', F₀] using (eH.hom.naturality j).symm)
        (by simpa [T', F₀] using (eH.hom.naturality q).symm)
    obtain ⟨s, hs⟩ := hK hC j.hom q.hom hSE.moduleCat_injective_f
      hSE.moduleCat_surjective_g hSE.exact.moduleCat_range_eq_ker
    have hmono : Mono T'.mor₁ := by
      have : IsSplitMono j := ⟨⟨ModuleCat.ofHom s, ModuleCat.hom_ext hs⟩⟩
      dsimp [T']
      infer_instance
    have hmor₃ : T'.mor₃ = 0 := (T'.mor₃_eq_zero_iff_mono₁ hT').2 hmono
    ext
    simpa [T'] using hmor₃
  · intro h C E _ _ _ _ hC j q hj hq hjq
    have hcomp : q.comp j = 0 := by
      ext k
      have hk : j k ∈ LinearMap.ker q := hjq ▸ LinearMap.mem_range_self j k
      simpa using hk
    let S := ShortComplex.moduleCatMk j q hcomp
    have hS : S.ShortExact := by
      refine ModuleCat.shortComplex_shortExact S ?_ hj hq
      rw [← ShortComplex.ShortExact.moduleCat_exact_iff_function_exact,
        ShortComplex.moduleCat_exact_iff_range_eq_ker]
      exact hjq
    obtain ⟨s, hs⟩ := hS.exists_f_comp_eq_of_ext_eq_zero (h hC) (𝟙 S.X₁)
    exact ⟨s.hom, ModuleCat.hom_ext_iff.mp hs⟩

end ExtBridge

end ModuleClassesAndOrthogonal

section CorestrictionAndWakamatsu

universe u

variable {R A M : Type u} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]

/-- The corestriction `u.rangeRestrict : A →ₗ[R] LinearMap.range u` of a `P`-precover `u` is
again a `P`-precover. -/
theorem isPrecover_rangeRestrict {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    {u : A →ₗ[R] M} (hu : u.IsPrecover P) : u.rangeRestrict.IsPrecover P := by
  refine ⟨hu.prop, fun C _ _ hC g ↦ ?_⟩
  let ι : ↥(LinearMap.range u) →ₗ[R] M := (LinearMap.range u).subtype
  obtain ⟨h, hh⟩ := hu.exists_comp_eq hC (ι.comp g)
  refine ⟨h, ?_⟩
  ext c
  exact DFunLike.congr_fun hh c

/-- The corestriction `u.rangeRestrict : A →ₗ[R] LinearMap.range u` of a `P`-cover `u` is
a `P`-cover of `LinearMap.range u`. -/
theorem isCover_rangeRestrict {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    {u : A →ₗ[R] M} (hu : u.IsCover P) : u.rangeRestrict.IsCover P := by
  refine ⟨isPrecover_rangeRestrict hu.isPrecover, fun φ hφ ↦ hu.isRightMinimal φ ?_⟩
  ext a
  exact congrArg Subtype.val (DFunLike.congr_fun hφ a)

/-- The corestriction `u.rangeRestrict : A →ₗ[R] LinearMap.range u` is always surjective. -/
theorem surjective_rangeRestrict (u : A →ₗ[R] M) : Function.Surjective u.rangeRestrict :=
  LinearMap.surjective_rangeRestrict u

/-- The kernel of the corestriction `u.rangeRestrict` equals `LinearMap.ker u`. -/
theorem ker_rangeRestrict (u : A →ₗ[R] M) :
    LinearMap.ker u.rangeRestrict = LinearMap.ker u := by
  ext a
  simp

/-- If every element `m : M` lies in the image of some `R`-linear map `C →ₗ[R] M` with `P C`,
then every `P`-precover `u : A →ₗ[R] M` is surjective. -/
theorem surjective_of_mem_range_isPrecover
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} {u : A →ₗ[R] M}
    (hu : u.IsPrecover P)
    (hmem : ∀ m : M, ∃ (C : Type u) (_ : AddCommGroup C) (_ : Module R C)
      (g : C →ₗ[R] M), P C ∧ m ∈ LinearMap.range g) :
    Function.Surjective u := by
  intro m
  obtain ⟨C, _, _, g, hC, c, rfl⟩ := hmem m
  obtain ⟨h, hh⟩ := hu.exists_comp_eq hC g
  exact ⟨h c, by simpa [LinearMap.comp_apply] using DFunLike.congr_fun hh c⟩

/-- If `P R` holds, then every `P`-precover `u : A →ₗ[R] M` is surjective. -/
theorem surjective_of_prop_ring_isPrecover
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} {u : A →ₗ[R] M}
    (hu : u.IsPrecover P) (hR : P R) : Function.Surjective u :=
  surjective_of_mem_range_isPrecover hu fun m ↦
    ⟨R, inferInstance, inferInstance, LinearMap.toSpanSingleton R M m, hR,
      ⟨1, by simp⟩⟩

/-- **Wakamatsu's Lemma for module classes**: if `P` is an extension-closed class of left
`R`-modules and `u : A →ₗ[R] M` is a `P`-cover of `M`, then `LinearMap.ker u` lies in the
right `Ext¹`-orthogonal `P^{⊥₁}` (every short exact sequence `0 → ker u → E → C → 0`
with `P C` splits). -/
theorem wakamatsu_of_isCover {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    (hP : IsExtensionClosed P) {u : A →ₗ[R] M} (hu : u.IsCover P) :
    IsRightExtOneOrthogonal P (LinearMap.ker u) := by
  have hu' : u.rangeRestrict.IsCover P := isCover_rangeRestrict hu
  intro C E _ _ _ _ hC j q hj hq hjq
  let i : LinearMap.ker u →ₗ[R] A := (LinearMap.ker u).subtype
  let N : Submodule R (A × E) := Submodule.span R {p | ∃ k : LinearMap.ker u, p = (i k, -j k)}
  have hmemN : ∀ x ∈ N, ∃ k : LinearMap.ker u, x = (i k, -j k) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ h => exact h
    | zero => exact ⟨0, by ext <;> simp⟩
    | add _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨k1, rfl⟩
      rcases ih2 with ⟨k2, rfl⟩
      exact ⟨k1 + k2, by ext <;> simp [map_add, add_comm]⟩
    | smul r _ _ ih =>
      rcases ih with ⟨k, rfl⟩
      exact ⟨r • k, by simp [map_smul, smul_neg]⟩
  let Q := (A × E) ⧸ N
  let j' : A →ₗ[R] Q := N.mkQ.comp (LinearMap.inl R A E)
  let i' : E →ₗ[R] Q := N.mkQ.comp (LinearMap.inr R A E)
  have hcomm : j'.comp i = i'.comp j := by
    ext k
    have hdiff : ((i k, (0 : E)) - ((0 : A), j k)) ∈ N :=
      Submodule.subset_span ⟨k, by ext <;> simp⟩
    change N.mkQ (i k, 0) = N.mkQ (0, j k)
    exact (Submodule.Quotient.eq N).mpr hdiff
  let q' : Q →ₗ[R] C := N.liftQ (q.comp (LinearMap.snd R A E)) (by
    intro x hx
    rcases hmemN x hx with ⟨k, rfl⟩
    have hqk : q (j k) = 0 := by
      have : j k ∈ LinearMap.ker q := hjq ▸ LinearMap.mem_range_self j k
      simpa using this
    simp [hqk])
  have hj'_inj : Function.Injective j' := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have haN : (a, (0 : E)) ∈ N := (Submodule.Quotient.mk_eq_zero N).mp ha
    rcases hmemN _ haN with ⟨k, hk⟩
    have h1 : a = i k := congrArg Prod.fst hk
    have h2 : (0 : E) = -j k := congrArg Prod.snd hk
    have hk0 : k = 0 := hj (by simpa using neg_eq_zero.mp h2.symm)
    simp [h1, hk0]
  have hq'_surj : Function.Surjective q' := fun c ↦ by
    obtain ⟨e, rfl⟩ := hq c
    exact ⟨i' e, rfl⟩
  have hrq' : LinearMap.range j' = LinearMap.ker q' := by
    ext z
    induction z using Submodule.Quotient.induction_on with | _ p =>
    rcases p with ⟨a, e⟩
    constructor
    · rintro ⟨a', ha'⟩
      have hq'a : q' (j' a') = 0 := by
        change (N.liftQ (q.comp (LinearMap.snd R A E)) _) (Submodule.Quotient.mk (a', 0)) = 0
        rw [Submodule.liftQ_apply]
        simp
      rw [LinearMap.mem_ker, ← ha', hq'a]
    · intro hz
      have hqe : q e = 0 := by
        change (N.liftQ (q.comp (LinearMap.snd R A E)) _) (Submodule.Quotient.mk (a, e)) = 0 at hz
        rw [Submodule.liftQ_apply] at hz
        simpa using hz
      have he : e ∈ LinearMap.range j := hjq.symm ▸ hqe
      rcases he with ⟨k, rfl⟩
      refine ⟨a + i k, ?_⟩
      have hdiff : ((a + i k, (0 : E)) - (a, j k)) ∈ N :=
        Submodule.subset_span ⟨k, by ext <;> simp⟩
      change N.mkQ (a + i k, 0) = N.mkQ (a, j k)
      exact (Submodule.Quotient.eq N).mpr hdiff
  have hPQ : P Q := hP.prop_mid hu'.prop hC hj'_inj hq'_surj hrq'
  let f' : Q →ₗ[R] ↥(LinearMap.range u) :=
    N.liftQ (u.rangeRestrict.comp (LinearMap.fst R A E)) (by
      intro x hx
      rcases hmemN x hx with ⟨k, rfl⟩
      have hk : u (i k) = 0 := k.property
      ext
      simp [hk])
  obtain ⟨h, hh⟩ := hu'.exists_comp_eq hPQ f'
  let φ : A →ₗ[R] A := h.comp j'
  have hφ : u.rangeRestrict.comp φ = u.rangeRestrict := by
    refine LinearMap.ext fun a ↦ Subtype.ext ?_
    have ha := congrArg Subtype.val (DFunLike.congr_fun hh (j' a))
    change u (φ a) = (f' (Submodule.Quotient.mk (a, 0))).val at ha
    rw [Submodule.liftQ_apply] at ha
    simpa using ha
  have hbij := hu'.isRightMinimal φ hφ
  let eφ : A ≃ₗ[R] A := LinearEquiv.ofBijective φ hbij
  let r : Q →ₗ[R] A := eφ.symm.toLinearMap.comp h
  have hrj' : r.comp j' = LinearMap.id := by
    refine LinearMap.ext fun a ↦ eφ.symm_apply_apply a
  have hur : u.rangeRestrict.comp r = f' := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using Submodule.Quotient.induction_on with | _ p =>
    refine Subtype.ext ?_
    have h1 : u.rangeRestrict (φ (r (N.mkQ p))) = u.rangeRestrict (r (N.mkQ p)) :=
      DFunLike.congr_fun hφ (r (N.mkQ p))
    have h2 : φ (r (N.mkQ p)) = h (N.mkQ p) := eφ.apply_symm_apply (h (N.mkQ p))
    have h3 : u.rangeRestrict (h (N.mkQ p)) = f' (N.mkQ p) := DFunLike.congr_fun hh (N.mkQ p)
    have h1' : u (φ (r (N.mkQ p))) = u (r (N.mkQ p)) := congrArg Subtype.val h1
    have h2' : u (φ (r (N.mkQ p))) = u (h (N.mkQ p)) := congrArg u h2
    have h3' : u (h (N.mkQ p)) = (f' (N.mkQ p)).val := congrArg Subtype.val h3
    change u (r (N.mkQ p)) = (f' (N.mkQ p)).val
    rw [← h1', h2', h3']
  have hker : ∀ e : E, r (i' e) ∈ LinearMap.ker u := by
    intro e
    have he := congrArg Subtype.val (DFunLike.congr_fun hur (i' e))
    have hf'i : (f' (i' e)).val = 0 := by
      change ((N.liftQ (u.rangeRestrict.comp (LinearMap.fst R A E)) _)
        (Submodule.Quotient.mk (0, e))).val = 0
      rw [Submodule.liftQ_apply]
      simp
    change u (r (i' e)) = (f' (i' e)).val at he
    rw [hf'i] at he
    exact LinearMap.mem_ker.mpr he
  let s : E →ₗ[R] LinearMap.ker u := (r.comp i').codRestrict (LinearMap.ker u) hker
  refine ⟨s, ?_⟩
  ext k
  have hk : i (s (j k)) = i k := by
    change r (i' (j k)) = i k
    have hck : j' (i k) = i' (j k) := DFunLike.congr_fun hcomm k
    rw [← hck]
    exact DFunLike.congr_fun hrj' (i k)
  exact hk

/-- **Wakamatsu's Lemma (`Ext¹` form in `ModuleCat R`)**: if `P` is an extension-closed class of
left `R`-modules and `u : A →ₗ[R] M` is a `P`-cover of `M`, then
`Ext¹(ModuleCat.of R C, ModuleCat.of R (LinearMap.ker u)) = 0` for every `C` satisfying `P C`. -/
theorem ext_one_eq_zero_ker_of_isCover
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop} (hP : IsExtensionClosed P)
    {u : A →ₗ[R] M} (hu : u.IsCover P) {C : Type u} [AddCommGroup C] [Module R C] (hC : P C)
    (α : CategoryTheory.Abelian.Ext.{u}
      (ModuleCat.of R C) (ModuleCat.of R (LinearMap.ker u)) 1) :
    α = 0 :=
  isRightExtOneOrthogonal_iff_ext_one_eq_zero.mp (wakamatsu_of_isCover hP hu) hC α

end CorestrictionAndWakamatsu

section DirectLimits

universe u

variable {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]

/-- A class `P` of left `R`-modules is *closed under direct limits* if for every nonempty directed
preordered index type `ι : Type u` and every directed system `(G i, f hij)` of modules satisfying
`P (G i)`, the direct limit `DirectLimit G (fun _ _ h ↦ f h)` satisfies `P`. -/
@[expose]
def IsClosedUnderDirectLimits (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) : Prop :=
  ∀ (ι : Type u) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (G : ι → Type u)
    [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (fun _ _ h ↦ f h)],
    (∀ i, P (G i)) → P (DirectLimit G (fun _ _ h ↦ f h))

/-- Definitional expansion of `PaperLib.Algebra.Module.IsClosedUnderDirectLimits`. -/
theorem isClosedUnderDirectLimits_def
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    IsClosedUnderDirectLimits P =
      (∀ (ι : Type u) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (G : ι → Type u)
        [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
        (f : ∀ ⦃i j : ι⦄, i ≤ j → G i →ₗ[R] G j)
        [DirectedSystem G (fun _ _ h ↦ f h)],
        (∀ i, P (G i)) → P (DirectLimit G (fun _ _ h ↦ f h))) :=
  rfl

/-- Logical equivalence characterization of
`PaperLib.Algebra.Module.IsClosedUnderDirectLimits`. -/
@[grind =]
theorem isClosedUnderDirectLimits_iff
    (P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop) :
    IsClosedUnderDirectLimits P ↔
      ∀ (ι : Type u) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (G : ι → Type u)
        [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
        (f : ∀ ⦃i j : ι⦄, i ≤ j → G i →ₗ[R] G j)
        [DirectedSystem G (fun _ _ h ↦ f h)],
        (∀ i, P (G i)) → P (DirectLimit G (fun _ _ h ↦ f h)) :=
  Iff.rfl

/-- Extracting `P (DirectLimit G ...)` from `IsClosedUnderDirectLimits P`. -/
theorem IsClosedUnderDirectLimits.prop_directLimit
    {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    (hP : IsClosedUnderDirectLimits P) (ι : Type u) [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] (G : ι → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (fun _ _ h ↦ f h)]
    (hG : ∀ i, P (G i)) : P (DirectLimit G (fun _ _ h ↦ f h)) :=
  hP ι G f hG

/-- **Direct limits of `P`-precovers**: if `P` is closed under direct limits and `(G i, f hij)` is
a directed system of modules in `P` equipped with compatible maps `ψ i : G i →ₗ[R] M` such that
some `ψ i₀` is a `P`-precover of `M`, then the induced map `DirectLimit G f →ₗ[R] M` is a
`P`-precover of `M`. -/
theorem directLimit_isPrecover {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    (hP : IsClosedUnderDirectLimits P) {ι : Type u} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] (G : ι → Type u) [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (fun _ _ h ↦ f h)]
    (hG : ∀ i, P (G i)) (ψ : ∀ i, G i →ₗ[R] M)
    (hcompat : ∀ ⦃i j : ι⦄ (hij : i ≤ j) (x : G i), ψ j (f hij x) = ψ i x)
    {i₀ : ι} (hi₀ : (ψ i₀).IsPrecover P) :
    (DirectLimit.Module.lift R ι G (fun _ _ h ↦ f h) ψ hcompat).IsPrecover P := by
  refine ⟨hP.prop_directLimit ι G f hG, fun C _ _ hC g ↦ ?_⟩
  obtain ⟨h₀, hh₀⟩ := hi₀.exists_comp_eq hC g
  refine ⟨(DirectLimit.Module.of R ι G (fun _ _ h ↦ f h) i₀).comp h₀, ?_⟩
  ext c
  change (DirectLimit.Module.lift R ι G (fun _ _ h ↦ f h) ψ hcompat)
    (DirectLimit.Module.of R ι G (fun _ _ h ↦ f h) i₀ (h₀ c)) = g c
  rw [DirectLimit.Module.lift_of]
  exact DFunLike.congr_fun hh₀ c

end DirectLimits

section SeqLimit

universe u

variable {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
variable {F : Type u} [AddCommGroup F] [Module R F]

/-- Transition maps for the sequential `ℕ`-indexed direct limit along `f : F →ₗ[R] F`. -/
@[expose]
def seqSystem (f : F →ₗ[R] F) :
    ∀ ⦃m n : ULift.{u} ℕ⦄, m ≤ n → F →ₗ[R] F :=
  fun {m n} _ ↦ f ^ (n.down - m.down)

@[expose]
instance instDirectedSystemSeq (f : F →ₗ[R] F) :
    DirectedSystem (fun _ : ULift.{u} ℕ ↦ F) (fun _ _ h ↦ seqSystem f h) where
  map_self _ x := by simp [seqSystem]
  map_map {k j i} hij hjk x := by
    simp only [seqSystem]
    have h1 : i.down ≤ j.down := hij
    have h2 : j.down ≤ k.down := hjk
    have hsum : (k.down - j.down) + (j.down - i.down) = k.down - i.down := by omega
    rw [← mul_apply_eq_comp, ← pow_add, hsum]

/-- The sequential `ℕ`-direct limit `varinjlim (F --f--> F --f--> ...)` along a linear
endomorphism `f : F →ₗ[R] F`. -/
@[expose]
noncomputable def seqLimit (f : F →ₗ[R] F) : Type u :=
  DirectLimit (fun _ : ULift.{u} ℕ ↦ F) (fun _ _ h ↦ seqSystem f h)

noncomputable instance instAddCommGroupSeqLimit (f : F →ₗ[R] F) : AddCommGroup (seqLimit f) :=
  inferInstanceAs
    (AddCommGroup (DirectLimit (fun _ : ULift.{u} ℕ ↦ F) (fun _ _ h ↦ seqSystem f h)))

noncomputable instance instModuleSeqLimit (f : F →ₗ[R] F) : Module R (seqLimit f) :=
  inferInstanceAs
    (Module R (DirectLimit (fun _ : ULift.{u} ℕ ↦ F) (fun _ _ h ↦ seqSystem f h)))

/-- The `n`-th canonical insertion map `F →ₗ[R] seqLimit f`. -/
noncomputable def seqLimitOf (f : F →ₗ[R] F) (n : ℕ) : F →ₗ[R] seqLimit f :=
  DirectLimit.Module.of R (ULift.{u} ℕ) (fun _ ↦ F) (fun _ _ h ↦ seqSystem f h) ⟨n⟩

private lemma seqLimit_compat (f : F →ₗ[R] F) {φ : F →ₗ[R] M} (hφ : φ.comp f = φ)
    ⦃m n : ULift.{u} ℕ⦄ (hmn : m ≤ n) (x : F) :
    φ (seqSystem f hmn x) = φ x := by
  simp only [seqSystem]
  have hlen : ∃ d, n.down - m.down = d := ⟨_, rfl⟩
  rcases hlen with ⟨d, hd⟩
  rw [hd]
  clear hmn m n hd
  induction d generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp]
    exact (ih (f x)).trans (DFunLike.congr_fun hφ x)

/-- The induced map `seqLimit f →ₗ[R] M` from a map `φ : F →ₗ[R] M` satisfying
`φ.comp f = φ`. -/
noncomputable def seqLimitLift (f : F →ₗ[R] F) {φ : F →ₗ[R] M} (hφ : φ.comp f = φ) :
    seqLimit f →ₗ[R] M :=
  DirectLimit.Module.lift R (ULift.{u} ℕ) (fun _ ↦ F) (fun _ _ h ↦ seqSystem f h)
    (fun _ ↦ φ) (fun _ _ h x ↦ seqLimit_compat f hφ h x)

@[simp]
theorem seqLimitLift_comp_of (f : F →ₗ[R] F) {φ : F →ₗ[R] M} (hφ : φ.comp f = φ)
    (n : ℕ) :
    (seqLimitLift f hφ).comp (seqLimitOf f n) = φ := by
  ext x
  rw [LinearMap.comp_apply]
  exact DirectLimit.Module.lift_of (R := R) (ι := ULift.{u} ℕ) (G := fun _ ↦ F)
    (f := fun _ _ h ↦ seqSystem f h) (fun _ ↦ φ) _ x

/-- Compatibility of the canonical maps into `seqLimit f`: `j_{n+1} ∘ f = j_n`. -/
theorem seqLimitOf_succ_comp (f : F →ₗ[R] F) (n : ℕ) :
    (seqLimitOf f (n + 1)).comp f = seqLimitOf f n := by
  ext x
  have h1 : (seqLimitOf f (n + 1)) (seqSystem f (show (⟨n⟩ : ULift.{u} ℕ) ≤ ⟨n + 1⟩ by
    change n ≤ n + 1; omega) x) = seqLimitOf f n x :=
    DirectLimit.Module.of_f (R := R) (ι := ULift.{u} ℕ) (G := fun _ ↦ F)
      (f := fun _ _ h ↦ seqSystem f h)
  simpa [seqSystem] using h1

/-- If `P` is closed under direct limits and `φ : F →ₗ[R] M` is a `P`-precover fixed by `f`,
then the induced map `seqLimitLift f hφ : seqLimit f →ₗ[R] M` is again a `P`-precover. -/
theorem seqLimitLift_isPrecover {P : ∀ (C : Type u) [AddCommGroup C] [Module R C], Prop}
    (hP : IsClosedUnderDirectLimits P) (f : F →ₗ[R] F) {φ : F →ₗ[R] M}
    (hφ : φ.comp f = φ) (hφ_prec : φ.IsPrecover P) :
    (seqLimitLift f hφ).IsPrecover P :=
  directLimit_isPrecover hP (ι := ULift.{u} ℕ) (fun _ ↦ F) (fun _ _ h ↦ seqSystem f h)
    (fun _ ↦ hφ_prec.prop) (fun _ ↦ φ) (fun _ _ h x ↦ seqLimit_compat f hφ h x)
    (i₀ := ⟨0⟩) hφ_prec

/-- Kernel characterization of `seqLimitOf f 0`: `j₀(x) = 0 ↔ ∃ n, f^n(x) = 0`. -/
theorem seqLimitOf_zero_eq_zero_iff (f : F →ₗ[R] F) (x : F) :
    seqLimitOf f 0 x = 0 ↔ ∃ n : ℕ, (f ^ n) x = 0 := by
  change (⟦⟨⟨0⟩, x⟩⟧ :
    DirectLimit (fun _ : ULift.{u} ℕ ↦ F) (fun _ _ h ↦ seqSystem f h)) = 0 ↔ _
  rw [DirectLimit.exists_eq_zero]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i.down, by simpa [seqSystem] using hi⟩
  · rintro ⟨n, hn⟩
    exact ⟨⟨n⟩, by change 0 ≤ n; omega, by simpa [seqSystem] using hn⟩

/-- In particular, `ker f ⊆ ker (seqLimitOf f 0)`. -/
theorem seqLimitOf_zero_eq_zero_of_apply_eq_zero (f : F →ₗ[R] F) {x : F} (hx : f x = 0) :
    seqLimitOf f 0 x = 0 :=
  (seqLimitOf_zero_eq_zero_iff f x).mpr ⟨1, by simpa using hx⟩

private lemma pow_injective_of_injective (f : F →ₗ[R] F) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (f ^ n) := by
  induction n with
  | zero => simpa using Function.injective_id
  | succ _ ih =>
    rw [pow_succ, FunLike.coe_mul_eq_comp]
    exact ih.comp hf

/-- If `f` is injective, then `seqLimitOf f 0 : F →ₗ[R] seqLimit f` is injective. -/
theorem seqLimitOf_zero_injective (f : F →ₗ[R] F) (hf : Function.Injective f) :
    Function.Injective (seqLimitOf f 0) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, hn⟩ := (seqLimitOf_zero_eq_zero_iff f x).mp hx
  exact (injective_iff_map_eq_zero _).mp (pow_injective_of_injective f hf n) x hn

/-- If `f` is injective and `y ∉ range f`, then `seqLimitOf f 1 y ∉ range (seqLimitOf f 0)`. -/
theorem seqLimitOf_one_not_mem_range_of_injective (f : F →ₗ[R] F)
    (hf : Function.Injective f) {y : F} (hy : y ∉ LinearMap.range f) :
    seqLimitOf f 1 y ∉ LinearMap.range (seqLimitOf f 0) := by
  rintro ⟨z, hz⟩
  have hz' : seqLimitOf f 1 (f z) = seqLimitOf f 1 y := by
    rw [← LinearMap.comp_apply, seqLimitOf_succ_comp, hz]
  have hzero : (⟦⟨⟨1⟩, y - f z⟩⟧ :
      DirectLimit (fun _ : ULift.{u} ℕ ↦ F) (fun _ _ h ↦ seqSystem f h)) = 0 := by
    change seqLimitOf f 1 (y - f z) = 0
    rw [map_sub, hz', sub_self]
  rw [DirectLimit.exists_eq_zero] at hzero
  obtain ⟨k, hk, hfk⟩ := hzero
  have hinj := pow_injective_of_injective f hf (k.down - 1)
  have heq : y - f z = 0 := (injective_iff_map_eq_zero _).mp hinj _ hfk
  exact hy ⟨z, (sub_eq_zero.mp heq).symm⟩

/-- If `f` is injective and not surjective, then `seqLimitOf f 0` is not surjective. -/
theorem seqLimitOf_zero_not_surjective (f : F →ₗ[R] F)
    (hf : Function.Injective f) (hns : ¬ Function.Surjective f) :
    ¬ Function.Surjective (seqLimitOf f 0) := by
  intro hsurj
  apply hns
  intro y
  by_contra hy
  have hy_not : y ∉ LinearMap.range f := fun ⟨z, hz⟩ ↦ hy ⟨z, hz⟩
  obtain ⟨z, hz⟩ := hsurj (seqLimitOf f 1 y)
  exact seqLimitOf_one_not_mem_range_of_injective f hf hy_not ⟨z, hz⟩

/-- Every element of `seqLimit f` arises from some `seqLimitOf f n y`. -/
theorem seqLimit_exists_of (f : F →ₗ[R] F) (z : seqLimit f) :
    ∃ (n : ℕ) (y : F), seqLimitOf f n y = z := by
  change ∃ (n : ℕ) (y : F), DirectLimit.Module.of R (ULift.{u} ℕ) (fun _ ↦ F)
    (fun _ _ h ↦ seqSystem f h) ⟨n⟩ y = z
  induction z using Quotient.inductionOn with
  | _ xy => rcases xy with ⟨i, y⟩; exact ⟨i.down, y, rfl⟩

end SeqLimit

end PaperLib.Algebra.Module
