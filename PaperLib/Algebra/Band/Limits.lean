module

public import PaperLib.Algebra.Band.Morphisms
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Category of Bands and General Small Limits

Categorical theory of bands (`BandCat`) and small limits via compatible sections
(`BandCat.Sections`):

1. **Bundled category `BandCat`**: objects `(B, [Band B])`, bundled morphisms `BandCat.Hom`
   wrapping `BandHom`, concrete category structure, equivalences `BandEquiv.toBandCatIso` and
   `CategoryTheory.Iso.toBandEquiv`, and the characterization
   `BandCat.isIso_iff_bijective_and_reflectsNull`.
2. **Compatible sections `BandCat.Sections`**: the band structure on compatible sections of any
   diagram `F : J ⥤ BandCat.{w}` with multiset null set defined coordinatewise along projections
   `sectionsProj`, universal lifting `sectionsLift`, unit characterization `Sections.isUnit_iff`,
   and functoriality under natural transformations and isomorphisms.
3. **Small limits and forgetful preservation**: explicit limit cone `BandCat.limitCone`, limit
   witness `BandCat.limitConeIsLimit`, completeness `BandCat.instHasLimits`, and limit preservation
   `BandCat.instPreservesLimitsForget` by `forget BandCat`.

## Main declarations

- `BandCat`, `BandCat.of`, `BandCat.Hom`, `BandCat.ofHom`, `BandEquiv.toBandCatIso`,
  `CategoryTheory.Iso.toBandEquiv`, `BandCat.isIso_iff_bijective_and_reflectsNull`: bundled
  category of bands and isomorphism characterization.
- `BandCat.Sections`, `BandCat.sectionsProj`, `BandCat.sectionsLift`,
  `BandCat.Sections.mem_nullSet_iff`, `BandCat.Sections.mem_nullIdeal_iff`,
  `BandCat.Sections.isNullFamily_iff`, `BandCat.Sections.sum_of_mem_nullIdeal_iff`,
  `BandCat.Sections.isUnit_iff`, `BandCat.Sections.mapNatTrans`,
  `BandCat.Sections.equivOfNatIso`, `BandCat.sectionsEquivForgetSections`: compatible sections.
- `BandCat.limitCone`, `BandCat.limitConeIsLimit`, `BandCat.instHasLimit`,
  `BandCat.instHasLimitsOfShape`, `BandCat.instHasLimitsOfSize`, `BandCat.instHasLimits`,
  `BandCat.instPreservesLimitForget`, `BandCat.instPreservesLimitsOfShapeForget`,
  `BandCat.instPreservesLimitsOfSizeForget`, `BandCat.instPreservesLimitsForget`: limits and
  preservation by the forgetful functor.

## References

* Toshiro Hiranouchi, *Krasner Completions of Filtered Bands*, arXiv:2609.00820 (2026) (source
  licensed under CC BY 4.0).
-/

open CategoryTheory Limits
open scoped Band

universe t u v w

/-! ### Section 1: Bundled Category `BandCat` and Isomorphism Bridge -/

/-- The bundled category of bands and band morphisms in `Type u`. -/
public structure BandCat : Type (u + 1) where
  /-- The underlying carrier type of a bundled band. -/
  carrier : Type u
  /-- The `Band` structure on `carrier`. -/
  [instBand : Band carrier]

attribute [instance] BandCat.instBand

namespace BandCat

/-- Coercion from an object of `BandCat` to its underlying carrier type. -/
public instance instCoeSort : CoeSort BandCat.{u} (Type u) := ⟨BandCat.carrier⟩

attribute [coe] BandCat.carrier

/-- Bundle a type `B` equipped with `[Band B]` as an object of `BandCat`. -/
public abbrev of (B : Type u) [Band B] : BandCat.{u} := ⟨B⟩

/-- Carrier-type identity `(BandCat.of B : Type u) = B`. -/
public theorem coe_of (B : Type u) [Band B] : (of B : Type u) = B := rfl

/-- Bundled morphisms in `BandCat`. -/
@[ext] public structure Hom (X Y : BandCat.{u}) where
  /-- Package a `BandHom` as a morphism in `BandCat`. -/
  mk ::
  /-- The underlying `BandHom`. -/
  hom' : X →ᵇ Y

/-- Category structure on `BandCat` with identity `BandHom.id` and composition `BandHom.comp`. -/
public instance instCategory : Category BandCat.{u} :=
  { Hom := Hom, id X := ⟨BandHom.id X⟩, comp f g := ⟨g.hom'.comp f.hom'⟩ }

/-- Concrete category structure on `BandCat` with `BandHom` as bundled morphisms. -/
public instance instConcreteCategory : ConcreteCategory BandCat.{u} (· →ᵇ ·) :=
  { hom := Hom.hom', ofHom := Hom.mk }

/-- Extract the underlying `BandHom` from a morphism in `BandCat`. -/
public abbrev Hom.hom {X Y : BandCat.{u}} (f : Hom X Y) : X →ᵇ Y :=
  ConcreteCategory.hom (C := BandCat.{u}) f

public lemma Hom.hom_def {X Y : BandCat.{u}} (f : Hom X Y) : f.hom = f.hom' := rfl

/-- Typecheck a `BandHom` `f : B →ᵇ C` as a morphism `of B ⟶ of C` in `BandCat`. -/
public abbrev ofHom {B C : Type u} [Band B] [Band C] (f : B →ᵇ C) : of B ⟶ of C :=
  ConcreteCategory.ofHom (C := BandCat.{u}) f

public lemma ofHom_def {B C : Type u} [Band B] [Band C] (f : B →ᵇ C) :
    ofHom f = ConcreteCategory.ofHom (C := BandCat.{u}) f := rfl

/-- Two morphisms in `BandCat` are equal if their underlying `BandHom`s are equal. -/
@[ext] public theorem hom_ext {X Y : BandCat.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp, grind =] public lemma hom_id (X : BandCat.{u}) : (𝟙 X : X ⟶ X).hom = BandHom.id X := rfl

@[simp, grind =] public lemma hom_comp {X Y Z : BandCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp, grind =] public lemma hom_ofHom {B C : Type u} [Band B] [Band C] (f : B →ᵇ C) :
    (ofHom f).hom = f := rfl

@[simp, grind =] public lemma ofHom_id (B : Type u) [Band B] :
    ofHom (BandHom.id B) = 𝟙 (of B) := rfl

@[simp, grind =] public lemma ofHom_comp {B C D : Type u} [Band B] [Band C] [Band D]
    (f : B →ᵇ C) (g : C →ᵇ D) : ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

public lemma ofHom_apply {B C : Type u} [Band B] [Band C] (f : B →ᵇ C) (b : B) :
    (ofHom f) b = f b := rfl

end BandCat

namespace BandEquiv

section BandCatIso
variable {B C : Type u} [Band B] [Band C]

/-- Convert a band equivalence `e : B ≃ᵇ C` into an isomorphism `BandCat.of B ≅ BandCat.of C`. -/
public def toBandCatIso (e : B ≃ᵇ C) : BandCat.of B ≅ BandCat.of C :=
  { hom := BandCat.ofHom e.toBandHom, inv := BandCat.ofHom e.symm.toBandHom,
    hom_inv_id := BandCat.hom_ext <| BandHom.ext e.symm_apply_apply,
    inv_hom_id := BandCat.hom_ext <| BandHom.ext e.apply_symm_apply }

@[simp, grind =] public lemma toBandCatIso_hom (e : B ≃ᵇ C) :
    e.toBandCatIso.hom = BandCat.ofHom e.toBandHom := by rfl

@[simp, grind =] public lemma toBandCatIso_inv (e : B ≃ᵇ C) :
    e.toBandCatIso.inv = BandCat.ofHom e.symm.toBandHom := by rfl

end BandCatIso

end BandEquiv

namespace CategoryTheory.Iso

section ToBandEquiv
variable {X Y : BandCat.{u}}

/-- Extract a band equivalence `X ≃ᵇ Y` from a categorical isomorphism `i : X ≅ Y` in `BandCat`. -/
public def toBandEquiv (i : X ≅ Y) : X ≃ᵇ Y :=
  BandEquiv.ofBandHom i.hom.hom i.inv.hom
    (congrArg BandCat.Hom.hom i.hom_inv_id) (congrArg BandCat.Hom.hom i.inv_hom_id)

@[simp, grind =] public lemma toBandEquiv_apply (i : X ≅ Y) (x : X) :
    i.toBandEquiv x = i.hom x := by rfl

@[simp, grind =] public lemma toBandEquiv_symm_apply (i : X ≅ Y) (y : Y) :
    i.toBandEquiv.symm y = i.inv y := by rfl

@[simp] public lemma toBandHom_toBandEquiv (i : X ≅ Y) :
    i.toBandEquiv.toBandHom = i.hom.hom := by ext; rfl

@[simp] public lemma toBandCatIso_toBandEquiv (i : X ≅ Y) :
    i.toBandEquiv.toBandCatIso = i := by ext; rfl

end ToBandEquiv

end CategoryTheory.Iso

namespace BandEquiv

@[simp] public lemma toBandEquiv_toBandCatIso {B C : Type u} [Band B] [Band C] (e : B ≃ᵇ C) :
    e.toBandCatIso.toBandEquiv = e := by ext; rfl

end BandEquiv

/-- A morphism `f : X ⟶ Y` in `BandCat` is an isomorphism iff `f.hom` is bijective and reflects
null relations. -/
public theorem BandCat.isIso_iff_bijective_and_reflectsNull {X Y : BandCat.{u}} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective f.hom ∧ f.hom.ReflectsNull := by
  rw [← BandHom.exists_inv_iff_bijective_and_reflectsNull]
  refine ⟨fun _ ↦ ?_, fun ⟨g, hgf, hfg⟩ ↦ ⟨⟨BandCat.ofHom g, hom_ext hgf, hom_ext hfg⟩⟩⟩
  let i : X ≅ Y := asIso f
  exact ⟨i.inv.hom, congrArg Hom.hom i.hom_inv_id, congrArg Hom.hom i.inv_hom_id⟩

/-! ### Section 2: Compatible Sections and General Small Limits in `BandCat` -/

namespace BandCat

section Sections
variable {J : Type v} [Category.{t} J]

/-- Carrier of compatible sections `{x : ∀ j, F.obj j // ∀ u : j ⟶ k, (F.map u).hom (x j) = x k}`
of a diagram `F : J ⥤ BandCat.{w}`. -/
@[expose] public def Sections (F : J ⥤ BandCat.{w}) : Type (max v w) :=
  {x : ∀ j : J, F.obj j // ∀ {j k : J} (u : j ⟶ k), (F.map u).hom (x j) = x k}

/-- Coercion of a compatible section `x : Sections F` to its underlying coordinate family. -/
public instance instCoeFunSections (F : J ⥤ BandCat.{w}) :
    CoeFun (Sections F) (fun _ ↦ ∀ j : J, F.obj j) := ⟨Subtype.val⟩

public lemma sections_mk_apply {F : J ⥤ BandCat.{w}} (x : ∀ j : J, F.obj j)
    (hx : ∀ {j k : J} (u : j ⟶ k), (F.map u).hom (x j) = x k) (j : J) :
    @CoeFun.coe (Sections F) _ (instCoeFunSections F) ⟨x, hx⟩ j = x j := by rfl

/-- Two sections in `Sections F` are equal if they agree at every coordinate `j : J`. -/
@[ext] public theorem Sections.ext {F : J ⥤ BandCat.{w}} {x y : Sections F}
    (h : ∀ j : J, x j = y j) : x = y := Subtype.ext (funext h)

/-- Compatibility equation `(F.map u).hom (x j) = x k` for `x : Sections F` and `u : j ⟶ k`. -/
@[simp, grind =] public lemma Sections.map_eq {F : J ⥤ BandCat.{w}} (x : Sections F) {j k : J}
    (u : j ⟶ k) : (F.map u).hom (x j) = x k := x.property u

/-- Componentwise zero section `(0)_j` in `Sections F`. -/
public instance instZeroSections (F : J ⥤ BandCat.{w}) : Zero (Sections F) :=
  ⟨⟨0, fun u ↦ map_zero (F.map u).hom⟩⟩

/-- Componentwise multiplicative identity section `(1)_j` in `Sections F`. -/
public instance instOneSections (F : J ⥤ BandCat.{w}) : One (Sections F) :=
  ⟨⟨1, fun u ↦ map_one (F.map u).hom⟩⟩

/-- Componentwise multiplication `(x * y)_j = x_j * y_j` on `Sections F`. -/
public instance instMulSections (F : J ⥤ BandCat.{w}) : Mul (Sections F) :=
  ⟨fun x y ↦ ⟨x.val * y.val, fun u ↦ by rw [Pi.mul_apply, Pi.mul_apply, map_mul, x.property u,
      y.property u]⟩⟩

/-- Componentwise natural-number power `(x ^ n)_j = x_j ^ n` on `Sections F`. -/
public instance instPowNatSections (F : J ⥤ BandCat.{w}) : Pow (Sections F) ℕ :=
  ⟨fun x n ↦ ⟨x.val ^ n, fun u ↦ by rw [Pi.pow_apply, Pi.pow_apply, map_pow, x.property u]⟩⟩

/-- Componentwise `CommMonoidWithZero` structure on `Sections F`. -/
public noncomputable instance instCommMonoidWithZeroSections (F : J ⥤ BandCat.{w}) :
    CommMonoidWithZero (Sections F) :=
  (Subtype.coe_injective : Function.Injective (Subtype.val : Sections F → ∀ j : J, F.obj j))
    |>.commMonoidWithZero Subtype.val rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] public lemma Sections.zero_apply (F : J ⥤ BandCat.{w}) (j : J) :
    (0 : Sections F) j = 0 := by rfl

@[simp] public lemma Sections.one_apply (F : J ⥤ BandCat.{w}) (j : J) :
    (1 : Sections F) j = 1 := by rfl

@[simp, grind =] public lemma Sections.mul_apply {F : J ⥤ BandCat.{w}} (x y : Sections F)
    (j : J) : (x * y) j = x j * y j := by rfl

@[simp, grind =] public lemma Sections.pow_apply {F : J ⥤ BandCat.{w}} (x : Sections F) (n : ℕ)
    (j : J) : (x ^ n) j = (x j) ^ n := by rfl

/-- Coordinate projection `Sections F →*₀ F.obj j` as a pointed commutative monoid hom. -/
public noncomputable def sectionsProjMonoidHom (F : J ⥤ BandCat.{w}) (j : J) :
    Sections F →*₀ F.obj j :=
  { toFun x := x j, map_zero' := rfl, map_one' := rfl, map_mul' _ _ := rfl }

@[simp, grind =] public lemma sectionsProjMonoidHom_apply (F : J ⥤ BandCat.{w}) (j : J)
    (x : Sections F) : sectionsProjMonoidHom F j x = x j := by rfl

/-- Componentwise `Band` structure on `Sections F`, with multiset null set consisting of multisets
whose projection to every coordinate `F.obj j` lies in `Band.nullSet`. -/
public noncomputable instance instBandSections (F : J ⥤ BandCat.{w}) :
    Band (Sections F) where
  nullSet := {m : Multiset (Sections F) | ∀ j : J, m.map (sectionsProjMonoidHom F j) ∈ Band.nullSet}
  zero_mem_nullSet j := by simp
  zero_cons_mem_nullSet s := forall_congr' fun j ↦ by simp
  add_mem_nullSet s t hs ht j := by
    simpa [Multiset.map_add] using Band.add_mem_nullSet _ _ (hs j) (ht j)
  mul_mem_nullSet a s hs j := by
    have hmap : (s.map (a * ·)).map (sectionsProjMonoidHom F j) =
        (s.map (sectionsProjMonoidHom F j)).map (a j * ·) := by
      rw [Multiset.map_map, Multiset.map_map]
      rfl
    change (s.map (a * ·)).map (sectionsProjMonoidHom F j) ∈ Band.nullSet
    rw [hmap]
    exact Band.mul_mem_nullSet (a j) _ (hs j)
  existsUnique_add_mem_nullSet x := by
    let cand : Sections F :=
      ⟨fun j ↦ Band.addInv (x j), fun u ↦ by rw [(F.map u).hom.map_addInv, x.property u]⟩
    refine ⟨cand, fun j ↦ ?_, fun y hy ↦ Sections.ext fun j ↦ ?_⟩
    · change ({x, cand} : Multiset (Sections F)).map (sectionsProjMonoidHom F j) ∈ Band.nullSet
      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        ← Multiset.insert_eq_cons]
      exact Band.add_addInv_mem_nullSet (x j)
    · have hj : ({x, y} : Multiset (Sections F)).map (sectionsProjMonoidHom F j) ∈
          Band.nullSet := hy j
      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        ← Multiset.insert_eq_cons] at hj
      exact Band.addInv_unique hj

public lemma Sections.nullSet_def (F : J ⥤ BandCat.{w}) :
    Band.nullSet (B := Sections F) =
      {m : Multiset (Sections F) | ∀ j : J, m.map (sectionsProjMonoidHom F j) ∈ Band.nullSet} :=
  by rfl

/-- Canonical coordinate projection `Sections F →ᵇ F.obj j` as a morphism of bands. -/
public noncomputable def sectionsProj (F : J ⥤ BandCat.{w}) (j : J) : Sections F →ᵇ F.obj j :=
  { toMonoidWithZeroHom := sectionsProjMonoidHom F j, map_nullSet' _ hs := hs j }

public lemma sectionsProj_def (F : J ⥤ BandCat.{w}) (j : J) :
    (sectionsProj F j).toMonoidWithZeroHom = sectionsProjMonoidHom F j := by rfl

@[simp, grind =] public lemma sectionsProj_apply (F : J ⥤ BandCat.{w}) (j : J) (x : Sections F) :
    sectionsProj F j x = x j := by rfl

@[simp] public lemma map_comp_sectionsProj (F : J ⥤ BandCat.{w}) {j k : J} (u : j ⟶ k) :
    (F.map u).hom.comp (sectionsProj F j) = sectionsProj F k :=
  BandHom.ext fun x ↦ by simp [BandHom.comp_apply]

/-- A multiset in `Sections F` is null iff every coordinate projection in `F.obj j` is null. -/
@[grind =] public theorem Sections.mem_nullSet_iff {F : J ⥤ BandCat.{w}}
    {m : Multiset (Sections F)} :
    m ∈ Band.nullSet ↔ ∀ j : J, m.map (sectionsProj F j) ∈ Band.nullSet := by
  rfl

/-- A pointed formal sum in `Sections F` lies in `Band.nullIdeal` iff every pushforward lies in
`Band.nullIdeal (F.obj j)`. -/
@[grind =] public theorem Sections.mem_nullIdeal_iff {F : J ⥤ BandCat.{w}}
    {s : PointedFormalSum (Sections F)} :
    s ∈ Band.nullIdeal (Sections F) ↔
      ∀ j : J, PointedFormalSum.map (sectionsProj F j).toMonoidWithZeroHom s ∈
        Band.nullIdeal (F.obj j) := by
  classical
  simp only [Band.mem_nullIdeal_iff, PointedFormalSum.toMultiset_map,
    BandHom.coe_toMonoidWithZeroHom, Band.filter_ne_zero_mem_nullSet]
  exact Sections.mem_nullSet_iff

/-- A finite family in `Sections F` is null iff every coordinate family is null. -/
public theorem Sections.isNullFamily_iff {F : J ⥤ BandCat.{w}} {ι : Type*} (s : Finset ι)
    (x : ι → Sections F) :
    Band.IsNullFamily s x ↔ ∀ j : J, Band.IsNullFamily s (fun i ↦ x i j) := by
  rw [Band.isNullFamily_def, Sections.mem_nullSet_iff]
  refine forall_congr' fun j ↦ ?_
  rw [Band.isNullFamily_def, Multiset.map_map]
  rfl

/-- A finite formal sum in `Sections F` lies in `Band.nullIdeal` iff every coordinate formal sum
lies in `Band.nullIdeal (F.obj j)`. -/
public theorem Sections.sum_of_mem_nullIdeal_iff {F : J ⥤ BandCat.{w}} {ι : Type*} (s : Finset ι)
    (x : ι → Sections F) :
    (∑ k ∈ s, PointedFormalSum.of (x k)) ∈ Band.nullIdeal (Sections F) ↔
      ∀ j : J, (∑ k ∈ s, PointedFormalSum.of (x k j)) ∈ Band.nullIdeal (F.obj j) := by
  simp only [Band.sum_of_mem_nullIdeal_iff, Sections.isNullFamily_iff]

@[simp, grind =] public lemma Sections.addInv_apply {F : J ⥤ BandCat.{w}} (x : Sections F)
    (j : J) : Band.addInv x j = Band.addInv (x j) :=
  (sectionsProj F j).map_addInv x

@[simp] public lemma Sections.eps_apply {F : J ⥤ BandCat.{w}} (j : J) :
    Band.eps (Sections F) j = Band.eps (F.obj j) :=
  (sectionsProj F j).map_eps

/-- Universal lift of a compatible cone `f : ∀ j, C →ᵇ F.obj j` into `Sections F`. -/
public noncomputable def sectionsLift {F : J ⥤ BandCat.{w}} {C : Type*} [Band C]
    (f : ∀ j : J, C →ᵇ F.obj j)
    (hf : ∀ {j k : J} (u : j ⟶ k), (F.map u).hom.comp (f j) = f k) : C →ᵇ Sections F where
  toFun c := ⟨fun j ↦ f j c, fun u ↦
    (BandHom.comp_apply (F.map u).hom (f _) c).symm.trans (DFunLike.congr_fun (hf u) c)⟩
  map_zero' := Sections.ext fun j ↦ map_zero (f j)
  map_one' := Sections.ext fun j ↦ map_one (f j)
  map_mul' a b := Sections.ext fun j ↦ map_mul (f j) a b
  map_nullSet' m hm j := by
    let toSec : C → Sections F := fun c ↦
      ⟨fun j ↦ f j c, fun u ↦
        (BandHom.comp_apply (F.map u).hom (f _) c).symm.trans (DFunLike.congr_fun (hf u) c)⟩
    have hmap : (m.map toSec).map (sectionsProjMonoidHom F j) = m.map (f j) := by
      rw [Multiset.map_map]
      rfl
    change (m.map toSec).map (sectionsProjMonoidHom F j) ∈ Band.nullSet
    rw [hmap]
    exact (f j).map_nullSet hm

public lemma sectionsLift_def {F : J ⥤ BandCat.{w}} {C : Type*} [Band C]
    (f : ∀ j : J, C →ᵇ F.obj j)
    (hf : ∀ {j k : J} (u : j ⟶ k), (F.map u).hom.comp (f j) = f k) (c : C) :
    (sectionsLift f hf c : ∀ j : J, F.obj j) = fun j ↦ f j c := by rfl

@[simp, grind =] public lemma sectionsLift_apply {F : J ⥤ BandCat.{w}} {C : Type*} [Band C]
    (f : ∀ j : J, C →ᵇ F.obj j)
    (hf : ∀ {j k : J} (u : j ⟶ k), (F.map u).hom.comp (f j) = f k) (c : C) (j : J) :
    sectionsLift f hf c j = f j c := by rfl

@[simp] public lemma sectionsProj_comp_sectionsLift {F : J ⥤ BandCat.{w}} {C : Type*} [Band C]
    (f : ∀ j : J, C →ᵇ F.obj j)
    (hf : ∀ {j k : J} (u : j ⟶ k), (F.map u).hom.comp (f j) = f k) (j : J) :
    (sectionsProj F j).comp (sectionsLift f hf) = f j := by
  ext c; simp

/-- An element `x : Sections F` is a unit iff every coordinate `x j` is a unit in `F.obj j`. -/
public theorem Sections.isUnit_iff {F : J ⥤ BandCat.{w}} {x : Sections F} :
    IsUnit x ↔ ∀ j : J, IsUnit (x j) := by
  refine ⟨fun hx j ↦ hx.map (sectionsProj F j), fun h ↦ ?_⟩
  let invSec : Sections F :=
    ⟨fun j ↦ ↑(h j).unit⁻¹, fun {j k} u ↦ by
      have hu : (F.map u).hom.unitsMap (h j).unit = (h k).unit := Units.ext <| by simp
      exact congrArg Units.val
        ((map_inv (F.map u).hom.unitsMap (h j).unit).trans (congrArg Inv.inv hu))⟩
  exact isUnit_iff_exists_inv.mpr ⟨invSec, Sections.ext fun j ↦ (h j).mul_val_inv⟩

/-- Functorial morphism `Sections F →ᵇ Sections G` from a natural transformation `α : F ⟶ G`. -/
public noncomputable def Sections.mapNatTrans {F G : J ⥤ BandCat.{w}} (α : F ⟶ G) :
    Sections F →ᵇ Sections G :=
  sectionsLift (fun j ↦ (α.app j).hom.comp (sectionsProj F j)) fun {j k} u ↦ by
    have hnat : (G.map u).hom.comp (α.app j).hom = (α.app k).hom.comp (F.map u).hom :=
      congrArg Hom.hom (α.naturality u).symm
    rw [← BandHom.comp_assoc, hnat, BandHom.comp_assoc, map_comp_sectionsProj]

@[simp, grind =] public lemma Sections.mapNatTrans_apply {F G : J ⥤ BandCat.{w}} (α : F ⟶ G)
    (x : Sections F) (j : J) : Sections.mapNatTrans α x j = (α.app j).hom (x j) := by rfl

@[simp] public lemma Sections.mapNatTrans_id (F : J ⥤ BandCat.{w}) :
    Sections.mapNatTrans (𝟙 F) = BandHom.id (Sections F) := by
  ext x j; simp

public lemma Sections.mapNatTrans_comp {F G H : J ⥤ BandCat.{w}} (α : F ⟶ G) (β : G ⟶ H) :
    Sections.mapNatTrans (α ≫ β) = (Sections.mapNatTrans β).comp (Sections.mapNatTrans α) := by
  ext x j; simp

/-- Band equivalence `Sections F ≃ᵇ Sections G` induced by a natural isomorphism `e : F ≅ G`. -/
public noncomputable def Sections.equivOfNatIso {F G : J ⥤ BandCat.{w}} (e : F ≅ G) :
    Sections F ≃ᵇ Sections G :=
  BandEquiv.ofBandHom (Sections.mapNatTrans e.hom) (Sections.mapNatTrans e.inv)
    (by rw [← Sections.mapNatTrans_comp, e.hom_inv_id, Sections.mapNatTrans_id])
    (by rw [← Sections.mapNatTrans_comp, e.inv_hom_id, Sections.mapNatTrans_id])

@[simp, grind =] public lemma Sections.equivOfNatIso_apply {F G : J ⥤ BandCat.{w}} (e : F ≅ G)
    (x : Sections F) (j : J) : Sections.equivOfNatIso e x j = (e.hom.app j).hom (x j) := by rfl

@[simp, grind =] public lemma Sections.equivOfNatIso_symm_apply {F G : J ⥤ BandCat.{w}} (e : F ≅ G)
    (y : Sections G) (j : J) :
    (Sections.equivOfNatIso e).symm y j = (e.inv.app j).hom (y j) := by rfl

/-- Bijection between `Sections F` and `(F ⋙ forget BandCat).sections`. -/
public def sectionsEquivForgetSections (F : J ⥤ BandCat.{w}) :
    Sections F ≃ (F ⋙ forget BandCat.{w}).sections :=
  { toFun x := ⟨x.val, fun u ↦ x.property u⟩, invFun x := ⟨x.val, fun u ↦ x.property u⟩,
    left_inv _ := rfl, right_inv _ := rfl }

@[simp, grind =] public lemma sectionsEquivForgetSections_apply_coe (F : J ⥤ BandCat.{w})
    (x : Sections F) (j : J) : (sectionsEquivForgetSections F x).val j = x j := by rfl

@[simp, grind =] public lemma sectionsEquivForgetSections_symm_apply (F : J ⥤ BandCat.{w})
    (x : (F ⋙ forget BandCat.{w}).sections) (j : J) :
    (sectionsEquivForgetSections F).symm x j = x.val j := by rfl

end Sections

/-- Inhabited instance on `BandCat.{u}` witnessed by the terminal band of sections over the empty
diagram. -/
public noncomputable instance instInhabited : Inhabited BandCat.{u} :=
  ⟨of (Sections (J := Discrete PEmpty.{1})
    { obj x := PEmpty.elim x.as, map {x _} _ := PEmpty.elim x.as })⟩

/-! ### Section 3: Explicit Limit Cones, Completeness, and Forgetful Preservation -/

section Limits
variable {J : Type v} [Category.{t} J]

/-- Explicit limit cone for `F : J ⥤ BandCat.{max v u}` on `BandCat.of (Sections F)`. -/
@[expose] public noncomputable def limitCone (F : J ⥤ BandCat.{max v u}) : Cone F :=
  { pt := of (Sections F)
    π := { app j := ofHom (sectionsProj F j)
           naturality _ _ u := hom_ext <| BandHom.ext fun x ↦ by simp } }

public lemma limitCone_pt (F : J ⥤ BandCat.{max v u}) : (limitCone F).pt = of (Sections F) := by
  rfl

@[simp, grind =] public lemma limitCone_π_app (F : J ⥤ BandCat.{max v u}) (j : J) :
    (limitCone F).π.app j = ofHom (sectionsProj F j) := by rfl

private noncomputable def coneLiftHom {J : Type v} [Category.{t} J] (F : J ⥤ BandCat.{max v u})
    (s : Cone F) : s.pt →ᵇ Sections F :=
  sectionsLift (fun j ↦ (s.π.app j).hom) fun {j _} u ↦
    (hom_comp (s.π.app j) (F.map u)).symm.trans (congrArg Hom.hom (s.w u))

/-- `BandCat.limitCone F` is a limit cone in `BandCat.{max v u}`. -/
public noncomputable def limitConeIsLimit (F : J ⥤ BandCat.{max v u}) : IsLimit (limitCone F) :=
  { lift s := ofHom (coneLiftHom F s)
    fac s j := by
      refine hom_ext <| BandHom.ext fun x ↦ ?_
      change (sectionsProj F j) (coneLiftHom F s x) = (s.π.app j).hom x
      rw [sectionsProj_apply]
      rfl
    uniq s m hm := by
      refine hom_ext <| BandHom.ext fun x ↦ Sections.ext fun j ↦ ?_
      let y : Sections F := m.hom x
      have h := DFunLike.congr_fun (congrArg Hom.hom (hm j)) x
      change (sectionsProj F j) y = (s.π.app j).hom x at h
      rw [sectionsProj_apply] at h
      change y j = (coneLiftHom F s) x j
      exact h }

/-- Every diagram `F : J ⥤ BandCat.{max v u}` has a limit in `BandCat.{max v u}`. -/
public noncomputable instance instHasLimit (F : J ⥤ BandCat.{max v u}) : HasLimit F :=
  HasLimit.mk ⟨limitCone F, limitConeIsLimit F⟩

/-- `BandCat.{max v u}` has limits of every shape `J : Type v` with `[Category.{t} J]`. -/
public noncomputable instance instHasLimitsOfShape : HasLimitsOfShape J BandCat.{max v u} :=
  ⟨fun _ ↦ inferInstance⟩

/-- `BandCat.{max v u}` has all limits of size `{t, v}` (in particular `HasLimitsOfSize.{v, v}`).
-/
public noncomputable instance instHasLimitsOfSize : HasLimitsOfSize.{t, v} BandCat.{max v u} :=
  ⟨fun _ _ ↦ inferInstance⟩

/-- `BandCat.{u}` has all small limits (`HasLimits BandCat.{u}`). -/
public noncomputable instance instHasLimits : HasLimits BandCat.{u} :=
  BandCat.instHasLimitsOfSize.{u, u, u}

/-- `forget BandCat.{max v u}` preserves the limit of any diagram `F : J ⥤ BandCat.{max v u}`. -/
public noncomputable instance instPreservesLimitForget (F : J ⥤ BandCat.{max v u}) :
    PreservesLimit F (forget BandCat.{max v u}) :=
  preservesLimit_of_preserves_limit_cone (limitConeIsLimit F) <|
    Nonempty.some <| (Types.isLimit_iff_bijective_sectionOfCone _).mpr
      ⟨fun x y hxy ↦ Sections.ext fun j ↦ by
          have h := congrFun (congrArg Subtype.val hxy) j
          change (sectionsProj F j) x = (sectionsProj F j) y at h
          exact h,
        fun s ↦ ⟨⟨s.val, fun u ↦ s.property u⟩, Subtype.ext <| funext fun j ↦ by
          change (sectionsProj F j) ⟨s.val, fun u ↦ s.property u⟩ = s.val j
          rfl⟩⟩

/-- `forget BandCat.{max v u}` preserves limits of shape `J`. -/
public noncomputable instance instPreservesLimitsOfShapeForget :
    PreservesLimitsOfShape J (forget BandCat.{max v u}) where preservesLimit := inferInstance

/-- `forget BandCat.{max v u}` preserves all limits of size `{t, v}`. -/
public noncomputable instance instPreservesLimitsOfSizeForget :
    PreservesLimitsOfSize.{t, v} (forget BandCat.{max v u}) where
  preservesLimitsOfShape := inferInstance

/-- `forget BandCat.{u}` preserves all small limits. -/
public noncomputable instance instPreservesLimitsForget : PreservesLimits (forget BandCat.{u}) :=
  BandCat.instPreservesLimitsOfSizeForget.{u, u, u}

end Limits

end BandCat
