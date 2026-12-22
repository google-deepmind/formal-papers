module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import TauCeti.Algebra.Homology.DerivedCategory.Singularity.ProjectiveDimension
public import TauCeti.RepresentationTheory.GrothendieckGroup.DualNumbers
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.CategoryTheory.Linear.FullSubcategory
import TauCeti.CategoryTheory.Triangulated.VerdierLocalization
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Regular Noetherian Perfection, Singularity Vanishing, and the Dual-Number Hypersurface

Formalizes the homological perfection and singularity-category dichotomy between left Noetherian
rings of finite global homological dimension and singular hypersurfaces, modeled on Buchweitz's and
Orlov's singularity category `D_sg(C) = D^b(C) / Perf(C)`:

1. **Verdier-quotient kernel and finite projective dimension perfection**: in any abelian category
   `C`, an object of `D^b(C)` vanishes in `SingularityCategory C` if and only if it belongs to
   `DerivedCategory.Bounded.perfect C`. When `C` has enough projectives and every object of `C` has
   finite projective dimension, `perfect C = ⊤` and every morphism space in `SingularityCategory C`
   is subsingleton.
2. **Regular Noetherian specialization and witnesses**: for any left Noetherian ring `A` with
   `globalDimension A ≤ d` (or `globalDimension A < ⊤`), `perfect (FGModuleCat A) = ⊤` and
   `ModuleCat.SingularityCategory A` vanishes identically with subsingleton morphism spaces, with
   concrete witnesses for fields `k`, polynomial rings `k[X]`, and commutative regular local rings.
3. **Dual-number hypersurface `DualNumber k = k[ε]` (`ε² = 0`) over a field `k`**: `k[ε]` is a
   Noetherian local ring of infinite global dimension (`¬ IsRegularLocalRing (DualNumber k)`), the
   short exact sequence `0 ⟶ k ⟶ k[ε] ⟶ k ⟶ 0` in `FGModuleCat (DualNumber k)` with free middle
   term induces both `1`-periodic and `2`-periodic shift isomorphisms `Q(k[0]) ≅ (Q(k[0]))⟦1⟧` and
   `Q(k[0]) ≅ (Q(k[0]))⟦2⟧` in `ModuleCat.SingularityCategory (DualNumber k)`, and the `k`-linear
   equivalences `Ext^n(k, k) ≃ₗ[k] k` and `Hom_{D^b}(k[0], k[0]⟦n⟧) ≃ₗ[k] k` for all `n : ℕ` force
   `k[0]` to be non-perfect in `D^b(mod-k[ε])` and non-zero in `D_sg(k[ε])`.

## Main declarations

- `TauCeti.SingularityCategory.isZero_Q_obj_iff`,
  `TauCeti.DerivedCategory.Bounded.perfect_of_forall_hasProjectiveDimensionLT`,
  `TauCeti.DerivedCategory.Bounded.perfect_eq_top_of_forall_hasProjectiveDimensionLT`,
  `TauCeti.SingularityCategory.subsingleton_hom_of_forall_hasProjectiveDimensionLT`: Verdier kernel
  characterization, bounded-derived perfection, and subsingleton singularity Homs.
- `TauCeti.DerivedCategory.Bounded.perfect_fgModuleCat_of_globalDimension_le`,
  `TauCeti.DerivedCategory.Bounded.perfect_fgModuleCat_eq_top_of_globalDimension_le`,
  `TauCeti.DerivedCategory.Bounded.perfect_fgModuleCat_eq_top_of_globalDimension_lt_top`,
  `TauCeti.ModuleCat.SingularityCategory.subsingleton_hom_of_globalDimension_le`,
  `TauCeti.ModuleCat.SingularityCategory.isZero_of_globalDimension_lt_top`,
  `Polynomial.globalDimension_le_one`: Noetherian finite global dimension perfection and
  singularity vanishing, with witnesses on `k`, `Polynomial k`, and `IsRegularLocalRing R`.
- `DualNumber.freeFG`, `DualNumber.residueToFreeLinear`, `DualNumber.residueToFreeFG`,
  `DualNumber.projFG`, `DualNumber.residueFGShortComplex`,
  `DualNumber.residueFGShortComplex_shortExact`: the short exact sequence `0 ⟶ k ⟶ k[ε] ⟶ k ⟶ 0`
  in `FGModuleCat (DualNumber k)`.
- `DualNumber.nonempty_iso_Q_obj_shift_one_residueFG`,
  `DualNumber.nonempty_iso_Q_obj_shift_two_residueFG`, `DualNumber.isoQObjShiftOneResidueFG`,
  `DualNumber.isoQObjShiftTwoResidueFG`: `1`-periodic and `2`-periodic shift isomorphisms of
  `Q(k[0])` in `D_sg(k[ε])`.
- `DualNumber.extResidueFGEquiv`, `DualNumber.derivedShiftedHomResidueFGEquiv`,
  `DualNumber.boundedShiftedHomResidueFGEquiv`: `k`-linear equivalences of `Ext^n` and derived
  shifted Homs of `dualNumberResidueFG k` with `k` in every degree `n : ℕ`.
- `DualNumber.not_perfect_singleFunctor_residueFG`, `DualNumber.perfect_ne_top`,
  `DualNumber.not_isZero_Q_obj_residueFG`, `DualNumber.nontrivial_end_Q_obj_residueFG`:
  non-perfection of `k[0]` and non-vanishing of its image in `D_sg(k[ε])`.
-/

@[expose] public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian
open TrivSqZeroExt DualNumber

universe w w' v u

/-! ### Section 1: Verdier-quotient kernel and perfection under finite projective dimension -/

section AbelianCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Exact Verdier-quotient kernel characterization for the singularity category: an object `E` of
`DerivedCategory.Bounded C` vanishes under `SingularityCategory.Q C` if and only if `E` lies in the
thick triangulated subcategory `DerivedCategory.Bounded.perfect C`. -/
@[simp, grind =]
theorem SingularityCategory.isZero_Q_obj_iff (E : _root_.DerivedCategory.Bounded C) :
    IsZero ((SingularityCategory.Q C).obj E) ↔ DerivedCategory.Bounded.perfect C E :=
  ObjectProperty.TrWLocalization.isZero_obj_iff
    (DerivedCategory.Bounded.perfect C) (SingularityCategory.Q C) E

/-- In an abelian category `C` with enough projectives in which every object has finite projective
dimension, every object `E` of `DerivedCategory.Bounded C` is perfect. -/
theorem DerivedCategory.Bounded.perfect_of_forall_hasProjectiveDimensionLT [EnoughProjectives C]
    (h : ∀ X : C, ∃ n : ℕ, HasProjectiveDimensionLT X n) (E : _root_.DerivedCategory.Bounded C) :
    DerivedCategory.Bounded.perfect C E :=
  (SingularityCategory.isZero_Q_obj_iff E).mp
    (SingularityCategory.isZero_of_forall_hasProjectiveDimensionLT h _)

/-- In an abelian category `C` with enough projectives in which every object has finite projective
dimension, the thick subcategory of perfect objects coincides with the entire bounded derived
category: `DerivedCategory.Bounded.perfect C = ⊤`. -/
theorem DerivedCategory.Bounded.perfect_eq_top_of_forall_hasProjectiveDimensionLT
    [EnoughProjectives C] (h : ∀ X : C, ∃ n : ℕ, HasProjectiveDimensionLT X n) :
    DerivedCategory.Bounded.perfect C = ⊤ := by
  rw [eq_top_iff]
  intro E _
  exact DerivedCategory.Bounded.perfect_of_forall_hasProjectiveDimensionLT h E

/-- In an abelian category `C` with enough projectives in which every object has finite projective
dimension, every morphism space in `SingularityCategory C` is a subsingleton. -/
theorem SingularityCategory.subsingleton_hom_of_forall_hasProjectiveDimensionLT
    [EnoughProjectives C] (h : ∀ X : C, ∃ n : ℕ, HasProjectiveDimensionLT X n)
    (X Y : SingularityCategory C) : Subsingleton (X ⟶ Y) := by
  have hX : IsZero X := SingularityCategory.isZero_of_forall_hasProjectiveDimensionLT h X
  exact ⟨fun f g ↦ (hX.eq_of_src f 0).trans (hX.eq_of_src g 0).symm⟩

end AbelianCategory

/-! ### Section 2: Left Noetherian rings of finite global dimension and regular witnesses -/

private theorem exists_nat_globalDimension_le_of_lt_top (A : Type u) [Ring A]
    (h : globalDimension.{u} A < ⊤) :
    ∃ n : ℕ, globalDimension.{u} A ≤ (n : WithBot ℕ∞) := by
  rcases hd : globalDimension.{u} A with _ | d
  · exact ⟨0, bot_le⟩
  · cases d with
    | top =>
      rw [hd] at h
      exact absurd h (lt_irrefl _)
    | coe n => exact ⟨n, le_rfl⟩

section NoetherianFiniteGlobalDimension

variable (A : Type u) [Ring A] [IsNoetherianRing A] [HasDerivedCategory.{w} (FGModuleCat.{u} A)]

/-- Over a left Noetherian ring `A` of global dimension at most `d`, every object `E` of
`DerivedCategory.Bounded (FGModuleCat A)` is perfect. -/
theorem DerivedCategory.Bounded.perfect_fgModuleCat_of_globalDimension_le (d : ℕ)
    (hd : globalDimension.{u} A ≤ d) (E : _root_.DerivedCategory.Bounded (FGModuleCat.{u} A)) :
    DerivedCategory.Bounded.perfect (FGModuleCat.{u} A) E :=
  DerivedCategory.Bounded.perfect_of_forall_hasProjectiveDimensionLT
    (fun X ↦ ⟨d + 1, FGModuleCat.hasProjectiveDimensionLE_of_forget₂ d X
      ((Abelian.globalDimension_le_iff_hasProjectiveDimensionLE (ModuleCat A) d).1 hd _)⟩) E

/-- Over a left Noetherian ring `A` of global dimension at most `d`, `Perf(mod-A) = D^b(mod-A)`. -/
theorem DerivedCategory.Bounded.perfect_fgModuleCat_eq_top_of_globalDimension_le (d : ℕ)
    (hd : globalDimension.{u} A ≤ d) :
    DerivedCategory.Bounded.perfect (FGModuleCat.{u} A) = ⊤ :=
  DerivedCategory.Bounded.perfect_eq_top_of_forall_hasProjectiveDimensionLT fun X ↦
    ⟨d + 1, FGModuleCat.hasProjectiveDimensionLE_of_forget₂ d X
      ((Abelian.globalDimension_le_iff_hasProjectiveDimensionLE (ModuleCat A) d).1 hd _)⟩

/-- Over a left Noetherian ring `A` of finite global dimension (`globalDimension A < ⊤`),
`Perf(mod-A) = D^b(mod-A)`. -/
theorem DerivedCategory.Bounded.perfect_fgModuleCat_eq_top_of_globalDimension_lt_top
    (h : globalDimension.{u} A < ⊤) :
    DerivedCategory.Bounded.perfect (FGModuleCat.{u} A) = ⊤ := by
  obtain ⟨n, hn⟩ := exists_nat_globalDimension_le_of_lt_top A h
  exact DerivedCategory.Bounded.perfect_fgModuleCat_eq_top_of_globalDimension_le A n hn

/-- Over a left Noetherian ring `A` of global dimension at most `d`, every morphism space in
`ModuleCat.SingularityCategory A` is a subsingleton (complementing
`TauCeti.ModuleCat.SingularityCategory.isZero_of_globalDimension_le`). -/
theorem ModuleCat.SingularityCategory.subsingleton_hom_of_globalDimension_le (d : ℕ)
    (hd : globalDimension.{u} A ≤ d) (X Y : ModuleCat.SingularityCategory A) :
    Subsingleton (X ⟶ Y) := by
  have hX : IsZero X := ModuleCat.SingularityCategory.isZero_of_globalDimension_le A d hd X
  exact ⟨fun f g ↦ (hX.eq_of_src f 0).trans (hX.eq_of_src g 0).symm⟩

/-- Over a left Noetherian ring `A` of finite global dimension (`globalDimension A < ⊤`), every
object of `ModuleCat.SingularityCategory A` is zero. -/
theorem ModuleCat.SingularityCategory.isZero_of_globalDimension_lt_top
    (h : globalDimension.{u} A < ⊤) (Y : ModuleCat.SingularityCategory A) : IsZero Y := by
  obtain ⟨n, hn⟩ := exists_nat_globalDimension_le_of_lt_top A h
  exact ModuleCat.SingularityCategory.isZero_of_globalDimension_le A n hn Y

end NoetherianFiniteGlobalDimension

section RegularWitnesses

/-- Over any field `k`, `Perf(mod-k) = D^b(mod-k)` and every object of `D_sg(k)` is zero, while the
degree-zero object `k[0]` in `D^b(mod-k)` is a non-zero perfect object with zero image in
`D_sg(k)`. -/
theorem DerivedCategory.Bounded.exists_not_isZero_and_perfect_and_isZero_Q_field
    (k : Type u) [Field k] [HasDerivedCategory.{w} (FGModuleCat.{u} k)] :
    DerivedCategory.Bounded.perfect (FGModuleCat.{u} k) = ⊤ ∧
      (∀ Y : ModuleCat.SingularityCategory k, IsZero Y) ∧
      ∃ E : _root_.DerivedCategory.Bounded (FGModuleCat.{u} k),
        ¬ IsZero E ∧ DerivedCategory.Bounded.perfect (FGModuleCat.{u} k) E ∧
          IsZero ((SingularityCategory.Q (FGModuleCat.{u} k)).obj E) := by
  have h0 : globalDimension.{u} k ≤ (0 : ℕ) := by
    rw [globalDimension_eq_zero_of_isSemisimpleRing k]
    rfl
  have htop : DerivedCategory.Bounded.perfect (FGModuleCat.{u} k) = ⊤ :=
    DerivedCategory.Bounded.perfect_fgModuleCat_eq_top_of_globalDimension_le k 0 h0
  have hsg : ∀ Y : ModuleCat.SingularityCategory k, IsZero Y :=
    ModuleCat.SingularityCategory.isZero_of_globalDimension_le k 0 h0
  let V : FGModuleCat.{u} k := FGModuleCat.of k k
  let E : _root_.DerivedCategory.Bounded (FGModuleCat.{u} k) :=
    (DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} k) 0).obj V
  have hEobj : _root_.DerivedCategory.Bounded.ι.obj E =
      (_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} k) 0).obj V :=
    rfl
  have hperf : DerivedCategory.Bounded.perfect (FGModuleCat.{u} k) E := by rw [htop]; trivial
  refine ⟨htop, hsg, E, fun hZE ↦ ?_, hperf, SingularityCategory.isZero_Q_obj_of_perfect hperf⟩
  have hZι : IsZero ((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} k) 0).obj V) := by
    rw [← hEobj]
    exact _root_.DerivedCategory.Bounded.ι.map_isZero hZE
  have hZV : IsZero V :=
    ((_root_.DerivedCategory.homologyFunctor _ 0).map_isZero hZι).of_iso
      ((_root_.DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).symm.app V)
  exact one_ne_zero <| DFunLike.congr_fun
    (congrArg (fun f : V ⟶ V ↦ f.hom.hom) ((IsZero.iff_id_eq_zero V).mp hZV)) (1 : k)

/-- Hilbert's syzygy bound in one variable: `Polynomial k` over a field `k` has global dimension at
most `1`. -/
theorem _root_.Polynomial.globalDimension_le_one (k : Type u) [Field k] :
    globalDimension.{u} (Polynomial k) ≤ (1 : ℕ) := by
  refine (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE
    (ModuleCat (Polynomial k)) 1).mpr ?_
  have hk : ringKrullDim (Polynomial k) ≤ (1 : ℕ) := by
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    norm_num
  exact IsRegularRing.hasProjectiveDimensionLE hk

/-- Over `Polynomial k` (`k` a field), `Perf(mod-k[X]) = D^b(mod-k[X])` and every object of
`ModuleCat.SingularityCategory (Polynomial k)` is zero. -/
theorem DerivedCategory.Bounded.perfect_and_isZero_singularity_polynomial (k : Type u) [Field k]
    [HasDerivedCategory.{w} (FGModuleCat.{u} (Polynomial k))] :
    DerivedCategory.Bounded.perfect (FGModuleCat.{u} (Polynomial k)) = ⊤ ∧
      ∀ Y : ModuleCat.SingularityCategory (Polynomial k), IsZero Y :=
  ⟨DerivedCategory.Bounded.perfect_fgModuleCat_eq_top_of_globalDimension_le (Polynomial k) 1
      (Polynomial.globalDimension_le_one k),
    ModuleCat.SingularityCategory.isZero_of_globalDimension_le (Polynomial k) 1
      (Polynomial.globalDimension_le_one k)⟩

/-- Over any commutative regular local ring `R`, `Perf(mod-R) = D^b(mod-R)` and every object of
`ModuleCat.SingularityCategory R` is zero by Serre's theorem
(`IsRegularLocalRing.globalDimension_lt_top`). -/
theorem DerivedCategory.Bounded.perfect_and_isZero_singularity_of_isRegularLocalRing
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    [HasDerivedCategory.{w} (FGModuleCat.{u} R)] :
    DerivedCategory.Bounded.perfect (FGModuleCat.{u} R) = ⊤ ∧
      ∀ Y : ModuleCat.SingularityCategory R, IsZero Y :=
  ⟨DerivedCategory.Bounded.perfect_fgModuleCat_eq_top_of_globalDimension_lt_top R
      IsRegularLocalRing.globalDimension_lt_top,
    ModuleCat.SingularityCategory.isZero_of_globalDimension_lt_top R
      IsRegularLocalRing.globalDimension_lt_top⟩

end RegularWitnesses

end TauCeti

/-! ### Section 3: Dual-number hypersurface `DualNumber k` (`k[x]/(x²)`) -/

namespace DualNumber

universe w w' v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian
open TrivSqZeroExt TauCeti

variable (k : Type u) [Field k]

/-- The dual-number hypersurface `DualNumber k` over a field `k` is not a regular local ring, since
`ε ≠ 0` satisfies `ε² = 0` whereas regular local rings are domains. -/
theorem not_isRegularLocalRing : ¬ IsRegularLocalRing (DualNumber k) := fun _ ↦ by
  have : IsDomain (DualNumber k) := IsRegularLocalRing.isDomain
  have hε : (DualNumber.eps : DualNumber k) = 0 := mul_self_eq_zero.mp DualNumber.eps_mul_eps
  simpa using congrArg TrivSqZeroExt.snd hε

/-- By Serre's theorem, the dual-number hypersurface `DualNumber k` over a field `k` has infinite
global dimension (`globalDimension (DualNumber k) = ⊤`). -/
@[simp]
theorem globalDimension_eq_top : globalDimension.{u} (DualNumber k) = ⊤ :=
  not_lt_top_iff.mp
    (not_isRegularLocalRing k ∘ isRegularLocalRing_iff_globalDimension_lt_top.mpr)

/-- On the finitely generated residue module `dualNumberResidueFG k : FGModuleCat (DualNumber k)`,
the square-zero generator `DualNumber.eps` acts by `0`. -/
@[grind =]
theorem eps_smul_residueFG (x : dualNumberResidueFG k) :
    (DualNumber.eps : DualNumber k) • x = 0 :=
  eps_smul_dualNumberResidue k x

/-- The rank-one free `k[ε]`-module `DualNumber k` as an object of `FGModuleCat (DualNumber k)`. -/
noncomputable abbrev freeFG : FGModuleCat.{u} (DualNumber k) :=
  FGModuleCat.of (DualNumber k) (DualNumber k)

/-- The free rank-one module `freeFG k` is a projective object of
`FGModuleCat (DualNumber k)`. -/
instance instProjectiveFreeFG : Projective (freeFG k) :=
  FGModuleCat.projective_of_free (DualNumber k) (freeFG k)

/-- The `k[ε]`-linear inclusion `k ⟶ k[ε]` sending `x` to `x • ε = inr x` onto the maximal ideal
`(ε)` of `DualNumber k`. -/
noncomputable def residueToFreeLinear :
    dualNumberResidue k →ₗ[DualNumber k] DualNumber k where
  toFun x := inr (dualNumberResidueEquiv k x)
  map_add' _ _ := by rw [map_add, inr_add]
  map_smul' a x := by
    rw [dualNumberResidueEquiv_smul]
    ext <;> simp [-dualNumberResidueEquiv_apply, mul_comm]

/-- Action of `residueToFreeLinear k` sending `x` to `inr (dualNumberResidueEquiv k x)`. -/
@[simp, grind =]
theorem residueToFreeLinear_apply (x : dualNumberResidue k) :
    residueToFreeLinear k x = inr (dualNumberResidueEquiv k x) :=
  rfl

/-- The inclusion `residueToFreeLinear k` onto `(ε) ⊆ k[ε]` is injective. -/
theorem residueToFreeLinear_injective :
    Function.Injective (residueToFreeLinear k) :=
  fun _ _ h ↦ (dualNumberResidueEquiv k).injective (inr_injective h)

/-- Inclusion morphism `dualNumberResidueFG k ⟶ freeFG k` (`x ↦ x • ε`) in
`FGModuleCat (DualNumber k)`. -/
noncomputable def residueToFreeFG :
    dualNumberResidueFG k ⟶ freeFG k :=
  FGModuleCat.ofHom (residueToFreeLinear k)

/-- Definitional expansion of `residueToFreeFG`. -/
theorem residueToFreeFG_def :
    residueToFreeFG k = FGModuleCat.ofHom (residueToFreeLinear k) :=
  rfl

/-- Action of `residueToFreeFG k` sending `x` to `inr (dualNumberResidueEquiv k x)`. -/
@[simp, grind =]
theorem residueToFreeFG_apply (x : dualNumberResidueFG k) :
    (residueToFreeFG k).hom x = inr (dualNumberResidueEquiv k x) :=
  rfl

/-- Constant-term projection morphism `freeFG k ⟶ dualNumberResidueFG k` in
`FGModuleCat (DualNumber k)`. -/
noncomputable def projFG :
    freeFG k ⟶ dualNumberResidueFG k :=
  FGModuleCat.ofHom (dualNumberProj k).hom

/-- Definitional expansion of `projFG`. -/
theorem projFG_def :
    projFG k = FGModuleCat.ofHom (dualNumberProj k).hom :=
  rfl

/-- Action of `projFG k` sending `x` to its constant term `fst x`. -/
@[simp, grind =]
theorem projFG_apply (x : freeFG k) :
    (projFG k).hom x = fst x :=
  dualNumberProj_apply k x

/-- The fundamental short complex `0 ⟶ k ⟶ k[ε] ⟶ k ⟶ 0` in `FGModuleCat (DualNumber k)` with
free middle term `freeFG k` and outer residue modules `dualNumberResidueFG k`. -/
noncomputable def residueFGShortComplex :
    ShortComplex (FGModuleCat.{u} (DualNumber k)) :=
  ShortComplex.mk (residueToFreeFG k) (projFG k) <| by
    ext x
    change (dualNumberProj k).hom (residueToFreeLinear k x) = 0
    rw [dualNumberProj_apply, residueToFreeLinear_apply, fst_inr]
    rfl

/-- Definitional expansion of `residueFGShortComplex`. -/
theorem residueFGShortComplex_def :
    residueFGShortComplex k =
      ShortComplex.mk (residueToFreeFG k) (projFG k)
        (zero := (residueFGShortComplex k).zero) :=
  rfl

/-- The first morphism of `residueFGShortComplex k` is `residueToFreeFG k`. -/
@[simp, grind =]
theorem residueFGShortComplex_f :
    (residueFGShortComplex k).f = residueToFreeFG k :=
  rfl

/-- The second morphism of `residueFGShortComplex k` is `projFG k`. -/
@[simp, grind =]
theorem residueFGShortComplex_g :
    (residueFGShortComplex k).g = projFG k :=
  rfl

/-- The sequence `0 ⟶ k ⟶ k[ε] ⟶ k ⟶ 0` (`residueFGShortComplex k`) is short exact in
`FGModuleCat (DualNumber k)`. -/
theorem residueFGShortComplex_shortExact :
    (residueFGShortComplex k).ShortExact := by
  let F := forget₂ (FGModuleCat.{u} (DualNumber k)) (ModuleCat.{u} (DualNumber k))
  refine (CategoryTheory.ShortExact.shortExact_map_iff F).mp ?_
  refine
    { mono_f := (ModuleCat.mono_iff_injective _).mpr (residueToFreeLinear_injective k)
      epi_g := (ModuleCat.epi_iff_surjective _).mpr (dualNumberProj_surjective k)
      exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr ?_ }
  intro (y : DualNumber k)
  change (dualNumberProj k).hom y = 0 ↔ ∃ x, residueToFreeLinear k x = y
  rw [dualNumberProj_apply]
  refine ⟨fun hy ↦ ⟨(dualNumberResidueEquiv k).symm (snd y), ?_⟩, ?_⟩
  · rw [residueToFreeLinear_apply, LinearEquiv.apply_symm_apply]
    ext
    · rw [fst_inr, hy]
      rfl
    · rw [snd_inr]
  · rintro ⟨x, rfl⟩
    rw [residueToFreeLinear_apply, fst_inr]
    rfl

/-! #### `1`-periodic and `2`-periodic shift isomorphisms in `D_sg(DualNumber k)` -/

section SingularityPeriodicity

variable [HasDerivedCategory.{w} (FGModuleCat.{u} (DualNumber k))]

/-- `1`-periodic shift isomorphism existence in `ModuleCat.SingularityCategory (DualNumber k)`
obtained directly from `SingularityCategory.nonempty_iso_Q_obj_shift_of_shortExact` applied to
`0 ⟶ k ⟶ k[ε] ⟶ k ⟶ 0`: `Q(k[0]) ≅ (Q(k[0]))⟦1⟧`. -/
theorem nonempty_iso_Q_obj_shift_one_residueFG :
    Nonempty
      ((SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).obj
          ((DerivedCategory.Bounded.singleFunctor _ 0).obj (dualNumberResidueFG k)) ≅
        ((SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).obj
          ((DerivedCategory.Bounded.singleFunctor _ 0).obj
            (dualNumberResidueFG k)))⟦(1 : ℤ)⟧) :=
  SingularityCategory.nonempty_iso_Q_obj_shift_of_shortExact
    (residueFGShortComplex_shortExact k)
    (inferInstanceAs (Projective (freeFG k)))

/-- `2`-periodic shift isomorphism existence in `ModuleCat.SingularityCategory (DualNumber k)`:
`Q(k[0]) ≅ (Q(k[0]))⟦2⟧`, deduced by iterating the `1`-periodic shift isomorphism from
`SingularityCategory.nonempty_iso_Q_obj_shift_of_shortExact`. -/
theorem nonempty_iso_Q_obj_shift_two_residueFG :
    Nonempty
      ((SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).obj
          ((DerivedCategory.Bounded.singleFunctor _ 0).obj (dualNumberResidueFG k)) ≅
        ((SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).obj
          ((DerivedCategory.Bounded.singleFunctor _ 0).obj
            (dualNumberResidueFG k)))⟦(2 : ℤ)⟧) := by
  obtain ⟨e₁⟩ := nonempty_iso_Q_obj_shift_one_residueFG.{w, u} k
  exact ⟨e₁ ≪≫
    (shiftFunctor (ModuleCat.SingularityCategory (DualNumber k)) (1 : ℤ)).mapIso e₁ ≪≫
    (shiftFunctorAdd' (ModuleCat.SingularityCategory (DualNumber k))
      (1 : ℤ) (1 : ℤ) (2 : ℤ) (by norm_num)).symm.app _⟩

/-- Explicit `1`-periodic shift isomorphism `Q(k[0]) ≅ (Q(k[0]))⟦1⟧` in
`ModuleCat.SingularityCategory (DualNumber k)`, induced by the connecting morphism of the short
exact sequence `0 ⟶ k ⟶ k[ε] ⟶ k ⟶ 0`. -/
noncomputable def isoQObjShiftOneResidueFG :
    (SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).obj
        ((DerivedCategory.Bounded.singleFunctor _ 0).obj (dualNumberResidueFG k)) ≅
      ((SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).obj
        ((DerivedCategory.Bounded.singleFunctor _ 0).obj
          (dualNumberResidueFG k)))⟦(1 : ℤ)⟧ :=
  let hS := residueFGShortComplex_shortExact k
  have hT := (SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).map_distinguished _
    hS.boundedSingleTriangle_distinguished
  have hIso : IsIso (((SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).mapTriangle.obj
      hS.boundedSingleTriangle).mor₃) :=
    (Triangle.isZero₂_iff_isIso₃ _ hT).1
      (SingularityCategory.isZero_Q_obj_singleFunctor_obj
        (inferInstanceAs (Projective (freeFG k))))
  @asIso _ _ _ _ (((SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).mapTriangle.obj
    hS.boundedSingleTriangle).mor₃) hIso

/-- The forward morphism of `isoQObjShiftOneResidueFG` is the singularity-category image
of the connecting morphism `mor₃` of `boundedSingleTriangle` for `0 ⟶ k ⟶ k[ε] ⟶ k ⟶ 0`. -/
theorem isoQObjShiftOneResidueFG_hom_def :
    (isoQObjShiftOneResidueFG k).hom =
      ((SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).mapTriangle.obj
        (residueFGShortComplex_shortExact k).boundedSingleTriangle).mor₃ :=
  rfl

/-- Explicit `2`-periodic shift isomorphism `Q(k[0]) ≅ (Q(k[0]))⟦2⟧` in
`ModuleCat.SingularityCategory (DualNumber k)`, obtained by composing
`isoQObjShiftOneResidueFG k` with its `⟦1⟧`-shift. -/
noncomputable def isoQObjShiftTwoResidueFG :
    (SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).obj
        ((DerivedCategory.Bounded.singleFunctor _ 0).obj (dualNumberResidueFG k)) ≅
      ((SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).obj
        ((DerivedCategory.Bounded.singleFunctor _ 0).obj
          (dualNumberResidueFG k)))⟦(2 : ℤ)⟧ :=
  isoQObjShiftOneResidueFG k ≪≫
    (shiftFunctor (ModuleCat.SingularityCategory (DualNumber k)) (1 : ℤ)).mapIso
      (isoQObjShiftOneResidueFG k) ≪≫
    (shiftFunctorAdd' (ModuleCat.SingularityCategory (DualNumber k))
      (1 : ℤ) (1 : ℤ) (2 : ℤ) (by norm_num)).symm.app _

/-- Definitional expansion of `isoQObjShiftTwoResidueFG`. -/
theorem isoQObjShiftTwoResidueFG_def :
    isoQObjShiftTwoResidueFG k =
      isoQObjShiftOneResidueFG k ≪≫
        (shiftFunctor (ModuleCat.SingularityCategory (DualNumber k)) (1 : ℤ)).mapIso
          (isoQObjShiftOneResidueFG k) ≪≫
        (shiftFunctorAdd' (ModuleCat.SingularityCategory (DualNumber k))
          (1 : ℤ) (1 : ℤ) (2 : ℤ) (by norm_num)).symm.app _ :=
  rfl

end SingularityPeriodicity

/-! #### Non-vanishing of `Ext^n(k, k)` and shifted Homs, non-perfection, and `D_sg` witness -/

/-- The forgetful functor `FGModuleCat (DualNumber k) ⥤ ModuleCat (DualNumber k)` is `k`-linear. -/
scoped instance instLinearForget2 :
    (forget₂ (FGModuleCat.{u} (DualNumber k)) (ModuleCat.{u} (DualNumber k))).Linear k where
  map_smul _ _ := rfl

/-- `forget₂ (FGModuleCat (DualNumber k)) (ModuleCat (DualNumber k))` preserves projectives. -/
scoped instance instPreservesProjectiveObjectsForget2 :
    (forget₂ (FGModuleCat.{u} (DualNumber k))
      (ModuleCat.{u} (DualNumber k))).PreservesProjectiveObjects where
  projective_obj {P} _ := by
    have hP : Module.Projective (DualNumber k) P := FGModuleCat.moduleProjective_of_projective P
    exact @ModuleCat.projective_of_categoryTheory_projective (DualNumber k) _ P.obj hP

/-- In `FGModuleCat (DualNumber k)`, the `n`-th extension module
`Ext (dualNumberResidueFG k) (dualNumberResidueFG k) n` is `k`-linearly isomorphic to `k` in every
degree `n : ℕ`. -/
noncomputable def extResidueFGEquiv
    [HasExt.{w'} (FGModuleCat.{u} (DualNumber k))] (n : ℕ) :
    Ext.{w'} (dualNumberResidueFG k) (dualNumberResidueFG k) n ≃ₗ[k] k :=
  (LinearEquiv.ofBijective
    ((forget₂ (FGModuleCat.{u} (DualNumber k))
      (ModuleCat.{u} (DualNumber k))).mapExtLinearMap k
      (dualNumberResidueFG k) (dualNumberResidueFG k) n)
    (Functor.mapExt_bijective_of_preservesProjectiveObjects
      (forget₂ (FGModuleCat.{u} (DualNumber k)) (ModuleCat.{u} (DualNumber k)))
      (dualNumberResidueFG k) (dualNumberResidueFG k) n)).trans
    (extDualNumberResidueEquiv k n)

/-- Definitional expansion of `extResidueFGEquiv` on elements. -/
theorem extResidueFGEquiv_def
    [HasExt.{w'} (FGModuleCat.{u} (DualNumber k))] (n : ℕ)
    (x : Ext.{w'} (dualNumberResidueFG k) (dualNumberResidueFG k) n) :
    extResidueFGEquiv k n x =
      extDualNumberResidueEquiv k n
        ((forget₂ (FGModuleCat.{u} (DualNumber k))
          (ModuleCat.{u} (DualNumber k))).mapExtLinearMap k
          (dualNumberResidueFG k) (dualNumberResidueFG k) n x) :=
  rfl

/-- Every `Ext^n` self-extension space of `dualNumberResidueFG k` in `FGModuleCat (DualNumber k)`
has `k`-dimension `1`. -/
@[simp]
theorem finrank_ext_residueFG
    [HasExt.{w'} (FGModuleCat.{u} (DualNumber k))] (n : ℕ) :
    Module.finrank k (Ext.{w'} (dualNumberResidueFG k) (dualNumberResidueFG k) n) = 1 :=
  (extResidueFGEquiv k n).finrank_eq.trans (Module.finrank_self k)

/-- Every `Ext^n` self-extension space of `dualNumberResidueFG k` in `FGModuleCat (DualNumber k)`
is nontrivial. -/
theorem nontrivial_ext_residueFG
    [HasExt.{w'} (FGModuleCat.{u} (DualNumber k))] (n : ℕ) :
    Nontrivial (Ext.{w'} (dualNumberResidueFG k) (dualNumberResidueFG k) n) :=
  (extResidueFGEquiv k n).symm.injective.nontrivial

section DerivedNonPerfection

variable [HasDerivedCategory.{w} (FGModuleCat.{u} (DualNumber k))]

/-- For every `n : ℕ`, the shifted morphism space `Hom_{D(mod-k[ε])}(k[0], k[0]⟦n⟧)` in
`DerivedCategory (FGModuleCat (DualNumber k))` is `k`-linearly isomorphic to `k`. -/
noncomputable def derivedShiftedHomResidueFGEquiv (n : ℕ) :
    (((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
        (dualNumberResidueFG k)) ⟶
      (((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
        (dualNumberResidueFG k))⟦(n : ℤ)⟧)) ≃ₗ[k] k :=
  let := hasExt_of_hasDerivedCategory.{w} (FGModuleCat.{u} (DualNumber k))
  (Ext.homLinearEquiv (R := k) (X := dualNumberResidueFG k)
    (Y := dualNumberResidueFG k) (n := n)).symm.trans
    (extResidueFGEquiv k n)

/-- Definitional expansion of `derivedShiftedHomResidueFGEquiv`. -/
theorem derivedShiftedHomResidueFGEquiv_def (n : ℕ) :
    let := hasExt_of_hasDerivedCategory.{w} (FGModuleCat.{u} (DualNumber k))
    derivedShiftedHomResidueFGEquiv k n =
      (Ext.homLinearEquiv (R := k) (X := dualNumberResidueFG k)
        (Y := dualNumberResidueFG k) (n := n)).symm.trans
        (extResidueFGEquiv k n) :=
  rfl

/-- For every `n : ℕ`, the shifted morphism space `Hom_{D(mod-k[ε])}(k[0], k[0]⟦n⟧)` is
nontrivial. -/
theorem nontrivial_derivedShiftedHom_residueFG (n : ℕ) :
    Nontrivial
      (((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
          (dualNumberResidueFG k)) ⟶
        (((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
          (dualNumberResidueFG k))⟦(n : ℤ)⟧)) :=
  (derivedShiftedHomResidueFGEquiv k n).symm.injective.nontrivial

/-- For every `n : ℕ`, the bounded-derived shifted morphism space
`Hom_{D^b(mod-k[ε])}(k[0], k[0]⟦n⟧)` in `DerivedCategory.Bounded (FGModuleCat (DualNumber k))` is
`k`-linearly isomorphic to `k`. -/
noncomputable def boundedShiftedHomResidueFGEquiv (n : ℕ) :
    (((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
        (dualNumberResidueFG k)) ⟶
      (((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
        (dualNumberResidueFG k))⟦(n : ℤ)⟧)) ≃ₗ[k] k := by
  let S₀ := (DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
    (dualNumberResidueFG k)
  let cIso : _root_.DerivedCategory.Bounded.ι.obj (S₀⟦(n : ℤ)⟧) ≅
      (_root_.DerivedCategory.Bounded.ι.obj S₀)⟦(n : ℤ)⟧ :=
    ((_root_.DerivedCategory.Bounded.ι
      (C := FGModuleCat.{u} (DualNumber k))).commShiftIso (n : ℤ)).app S₀
  let e : (S₀ ⟶ S₀⟦(n : ℤ)⟧) ≃ₗ[k]
      (_root_.DerivedCategory.Bounded.ι.obj S₀ ⟶
        (_root_.DerivedCategory.Bounded.ι.obj S₀)⟦(n : ℤ)⟧) :=
    { toFun := fun f ↦ _root_.DerivedCategory.Bounded.ι.map f ≫ cIso.hom
      invFun := fun g ↦ _root_.DerivedCategory.Bounded.ι.preimage (g ≫ cIso.inv)
      left_inv := fun f ↦ _root_.DerivedCategory.Bounded.ι.map_injective (by
        dsimp only
        rw [_root_.DerivedCategory.Bounded.ι.map_preimage, Category.assoc, cIso.hom_inv_id,
          Category.comp_id])
      right_inv := fun g ↦ by
        dsimp only
        rw [_root_.DerivedCategory.Bounded.ι.map_preimage, Category.assoc, cIso.inv_hom_id,
          Category.comp_id]
      map_add' := fun f₁ f₂ ↦ by simp [Preadditive.add_comp]
      map_smul' := fun r f ↦ by
        change (r • f).hom ≫ cIso.hom = r • (f.hom ≫ cIso.hom)
        rw [ObjectProperty.smul_hom, Linear.smul_comp] }
  exact e.trans (derivedShiftedHomResidueFGEquiv k n)

/-- Evaluation formula for `boundedShiftedHomResidueFGEquiv` via the embedding
`DerivedCategory.Bounded.ι` and `derivedShiftedHomResidueFGEquiv`. -/
@[simp, grind =]
theorem boundedShiftedHomResidueFGEquiv_apply (n : ℕ)
    (f : ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
        (dualNumberResidueFG k)) ⟶
      (((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
        (dualNumberResidueFG k))⟦(n : ℤ)⟧)) :
    boundedShiftedHomResidueFGEquiv k n f =
      derivedShiftedHomResidueFGEquiv k n
        (_root_.DerivedCategory.Bounded.ι.map f ≫
          ((_root_.DerivedCategory.Bounded.ι
            (C := FGModuleCat.{u} (DualNumber k))).commShiftIso (n : ℤ)).hom.app _) :=
  rfl

/-- For every `n : ℕ`, the bounded-derived shifted morphism space
`Hom_{D^b(mod-k[ε])}(k[0], k[0]⟦n⟧)` has `k`-dimension `1`. -/
@[simp]
theorem finrank_boundedShiftedHom_residueFG (n : ℕ) :
    Module.finrank k
      (((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
          (dualNumberResidueFG k)) ⟶
        (((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
          (dualNumberResidueFG k))⟦(n : ℤ)⟧)) = 1 :=
  (boundedShiftedHomResidueFGEquiv k n).finrank_eq.trans (Module.finrank_self k)

/-- For every `n : ℕ`, the bounded-derived shifted morphism space
`Hom_{D^b(mod-k[ε])}(k[0], k[0]⟦n⟧)` is nontrivial. -/
theorem nontrivial_boundedShiftedHom_residueFG (n : ℕ) :
    Nontrivial
      (((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
          (dualNumberResidueFG k)) ⟶
        (((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
          (dualNumberResidueFG k))⟦(n : ℤ)⟧)) :=
  (boundedShiftedHomResidueFGEquiv k n).symm.injective.nontrivial

/-- Over `DualNumber k`, the degree-zero residue module `k[0]` is NOT perfect in
`DerivedCategory.Bounded (FGModuleCat (DualNumber k))`: perfect objects have no nonzero morphisms to
single objects in sufficiently negative degrees
(`DerivedCategory.exists_homSingle_eq_zero_of_perfect`), whereas `Hom(k[0], k[0]⟦n⟧) ≃ₗ[k] k` is
nonzero for every `n : ℕ`. -/
theorem not_perfect_singleFunctor_residueFG :
    ¬ DerivedCategory.Bounded.perfect (FGModuleCat.{u} (DualNumber k))
        ((DerivedCategory.Bounded.singleFunctor _ 0).obj (dualNumberResidueFG k)) := by
  intro hperf
  obtain ⟨n₀, hn₀⟩ := _root_.DerivedCategory.exists_homSingle_eq_zero_of_perfect hperf
  let n : ℕ := (-n₀).toNat + 1
  have hle : -(n : ℤ) ≤ n₀ := by omega
  let eShift :
      (((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
          (dualNumberResidueFG k))⟦(n : ℤ)⟧) ≅
        (_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} (DualNumber k)) (-(n : ℤ))).obj
          (dualNumberResidueFG k) :=
    ((_root_.DerivedCategory.singleFunctors (FGModuleCat.{u} (DualNumber k))).shiftIso
      (n : ℤ) (-(n : ℤ)) 0 (add_neg_cancel (n : ℤ))).app (dualNumberResidueFG k)
  let f : ((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
        (dualNumberResidueFG k)) ⟶
      (((_root_.DerivedCategory.singleFunctor (FGModuleCat.{u} (DualNumber k)) 0).obj
        (dualNumberResidueFG k))⟦(n : ℤ)⟧) :=
    (derivedShiftedHomResidueFGEquiv k n).symm 1
  have hf_ne : f ≠ 0 := by
    intro hf0
    have h1 : (1 : k) = 0 := by
      simpa [f] using congrArg (derivedShiftedHomResidueFGEquiv k n) hf0
    exact one_ne_zero h1
  have hf_zero : f ≫ eShift.hom = 0 := hn₀ (-(n : ℤ)) hle (dualNumberResidueFG k) (f ≫ eShift.hom)
  exact hf_ne ((cancel_mono eShift.hom).mp (hf_zero.trans zero_comp.symm))

/-- Over `DualNumber k`, `Perf(mod-k[ε])` is strictly smaller than `D^b(mod-k[ε])`. -/
theorem perfect_ne_top :
    DerivedCategory.Bounded.perfect (FGModuleCat.{u} (DualNumber k)) ≠ ⊤ := by
  intro htop
  apply not_perfect_singleFunctor_residueFG k
  rw [htop]
  trivial

/-- Over `DualNumber k`, the image `Q(k[0])` of the residue module in the singularity category
`ModuleCat.SingularityCategory (DualNumber k)` is non-zero. -/
theorem not_isZero_Q_obj_residueFG :
    ¬ IsZero ((SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).obj
        ((DerivedCategory.Bounded.singleFunctor _ 0).obj (dualNumberResidueFG k))) := by
  rw [SingularityCategory.isZero_Q_obj_iff]
  exact not_perfect_singleFunctor_residueFG k

/-- Over `DualNumber k`, the endomorphism space of `Q(k[0])` in
`ModuleCat.SingularityCategory (DualNumber k)` is nontrivial (`𝟙 ≠ 0`). -/
theorem nontrivial_end_Q_obj_residueFG :
    Nontrivial
      (((SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).obj
          ((DerivedCategory.Bounded.singleFunctor _ 0).obj (dualNumberResidueFG k))) ⟶
        ((SingularityCategory.Q (FGModuleCat.{u} (DualNumber k))).obj
          ((DerivedCategory.Bounded.singleFunctor _ 0).obj (dualNumberResidueFG k)))) :=
  ⟨⟨𝟙 _, 0, fun h ↦
    not_isZero_Q_obj_residueFG k ((IsZero.iff_id_eq_zero _).mpr h)⟩⟩

end DerivedNonPerfection

end DualNumber
