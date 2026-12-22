module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.AlgebraicGeometry.RationalPoint.Count
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Relative Valued Points, Rational Points, Base Change, Preimmersions, and Residue-Field Fibers

For `f : X ⟶ S` and `g : T ⟶ S`, `f.ValuedPoint g` is the type of morphisms `x : T ⟶ X` with
`x ≫ f = g`. Over `S = Spec k` for a commutative ring `k` and a field `L` over `k`,
`a.RationalPoint L` is the type of `L`-rational points of `a : X ⟶ Spec k`, with `Nat.card` equal
to `a.numberOfRationalPoints L`.

## Main declarations

- `AlgebraicGeometry.Scheme.Hom.ValuedPoint`, `AlgebraicGeometry.Scheme.Hom.RationalPoint`,
  `natCard_rationalPoint`, `ValuedPoint.map`, `ValuedPoint.comap`, `RationalPoint.map`,
  `RationalPoint.extendScalars`, `rationalPointSpecEquivAlgHom`.
- `valuedPointEquivOfIso`, `rationalPointEquivOfIso`, `valuedPointBaseChangeEquiv`,
  `baseChangeSectionEquivRationalPoint`, `rationalPointBaseChangeEquiv`,
  `valuedPointPullbackEquiv`, `rationalPointPullbackEquiv`.
- `exists_lift_of_isPreimmersion`, `range_rationalPointMap_of_isPreimmersion`,
  `rationalPointSumEquivOfCompl`, `isClosed_setOf_section_eq`,
  `Scheme.rationalPointEquivSigmaAlgHom`, `Scheme.rationalPointEquivSigmaClosedPointsAlgHom`.

## References

* Sara Checcoli, Arno Fehm, *On Widmer's criteria for the Northcott property*, arXiv:2401.03730
  (2024) (source licensed under CC BY 4.0).
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-! ### Relative valued points and `L`-rational points -/

section ValuedPoint
variable {X Y Z S T T' : Scheme.{u}}

/-- Relative `T`-valued points of `f : X ⟶ S` over `g : T ⟶ S`: morphisms `x : T ⟶ X` with
`x ≫ f = g`. -/
@[expose] def ValuedPoint (f : X ⟶ S) (g : T ⟶ S) : Type u := {x : T ⟶ X // x ≫ f = g}

theorem valuedPoint_def (f : X ⟶ S) (g : T ⟶ S) :
    f.ValuedPoint g = {x : T ⟶ X // x ≫ f = g} := (rfl)

namespace ValuedPoint
variable {f fX : X ⟶ S} {fY : Y ⟶ S} {fZ : Z ⟶ S} {g : T ⟶ S} {g' : T' ⟶ S}

/-- Construct a relative `T`-valued point from `hom : T ⟶ X` and `hom ≫ f = g`. -/
@[expose] def mk (hom : T ⟶ X) (comp_eq : hom ≫ f = g) : f.ValuedPoint g := ⟨hom, comp_eq⟩

/-- The underlying scheme morphism `T ⟶ X` of a relative `T`-valued point. -/
@[expose] def hom (x : f.ValuedPoint g) : T ⟶ X := x.val

/-- Coercion from a relative `T`-valued point to its underlying morphism `T ⟶ X`. -/
instance instCoeOut : CoeOut (f.ValuedPoint g) (T ⟶ X) := ⟨hom⟩

theorem hom_def (x : f.ValuedPoint g) : x.hom = x.val := (rfl)

@[simp, grind =] theorem mk_hom (hom : T ⟶ X) (h : hom ≫ f = g) : (mk hom h).hom = hom := (rfl)

/-- Compatibility of a relative `T`-valued point with the structure morphisms to `S`. -/
@[reassoc (attr := simp), grind =] theorem comp_eq (x : f.ValuedPoint g) : x.hom ≫ f = g :=
  x.property

@[simp, grind =] theorem eta (x : f.ValuedPoint g) : mk x.hom x.comp_eq = x := (rfl)

@[ext] theorem ext {x y : f.ValuedPoint g} (h : x.hom = y.hom) : x = y := Subtype.ext h

@[simp] theorem base_apply (x : f.ValuedPoint g) (t : T) : f (x.hom t) = g t := by
  rw [← Scheme.Hom.comp_apply, x.comp_eq]

/-- Covariant pushforward of relative `T`-valued points along `φ : X ⟶ Y` (`φ ≫ fY = fX`). -/
def map {φ : X ⟶ Y} (hφ : φ ≫ fY = fX) (x : fX.ValuedPoint g) : fY.ValuedPoint g :=
  mk (x.hom ≫ φ) (by rw [Category.assoc, hφ, x.comp_eq])

theorem map_def {φ : X ⟶ Y} (hφ : φ ≫ fY = fX) (x : fX.ValuedPoint g) :
    map hφ x = mk (x.hom ≫ φ) (by rw [Category.assoc, hφ, x.comp_eq]) := (rfl)

@[simp, grind =] theorem map_hom {φ : X ⟶ Y} (hφ : φ ≫ fY = fX) (x : fX.ValuedPoint g) :
    (map hφ x).hom = x.hom ≫ φ := (rfl)

@[simp, grind =] theorem map_id (x : f.ValuedPoint g) : map (Category.id_comp f) x = x := by
  ext; simp

@[simp, grind =] theorem map_comp {φ : X ⟶ Y} {ψ : Y ⟶ Z} (hφ : φ ≫ fY = fX) (hψ : ψ ≫ fZ = fY)
    (x : fX.ValuedPoint g) :
    map hψ (map hφ x) = map (by rw [Category.assoc, hψ, hφ] : (φ ≫ ψ) ≫ fZ = fX) x := by ext; simp

/-- Contravariant pullback of relative valued points along `h : T' ⟶ T` (`h ≫ g = g'`). -/
def comap {h : T' ⟶ T} (hh : h ≫ g = g') (x : f.ValuedPoint g) : f.ValuedPoint g' :=
  mk (h ≫ x.hom) (by rw [Category.assoc, x.comp_eq, hh])

theorem comap_def {h : T' ⟶ T} (hh : h ≫ g = g') (x : f.ValuedPoint g) :
    comap hh x = mk (h ≫ x.hom) (by rw [Category.assoc, x.comp_eq, hh]) := (rfl)

@[simp, grind =] theorem comap_hom {h : T' ⟶ T} (hh : h ≫ g = g') (x : f.ValuedPoint g) :
    (comap hh x).hom = h ≫ x.hom := (rfl)

@[simp, grind =] theorem comap_id (x : f.ValuedPoint g) : comap (Category.id_comp g) x = x := by
  ext; simp

@[simp, grind =] theorem comap_comp {T'' : Scheme.{u}} {g'' : T'' ⟶ S} {h : T' ⟶ T} {h' : T'' ⟶ T'}
    (hh : h ≫ g = g') (hh' : h' ≫ g' = g'') (x : f.ValuedPoint g) :
    comap hh' (comap hh x) = comap (by rw [Category.assoc, hh, hh'] : (h' ≫ h) ≫ g = g'') x := by
  ext; simp

@[simp, grind =] theorem map_comap {φ : X ⟶ Y} {h : T' ⟶ T} (hφ : φ ≫ fY = fX) (hh : h ≫ g = g')
    (x : fX.ValuedPoint g) : map hφ (comap hh x) = comap hh (map hφ x) := by ext; simp
end ValuedPoint
end ValuedPoint

section RationalPoint
variable {k : Type u} [CommRing k] {X Y Z : Scheme.{u}}

/-- The type of `L`-rational points of `a : X ⟶ Spec (.of k)` for a field `L` over `k`. -/
@[expose] def RationalPoint (a : X ⟶ Spec (.of k)) (L : Type u) [Field L] [Algebra k L] : Type u :=
  {x : Spec (.of L) ⟶ X // x ≫ a = Spec.map (CommRingCat.ofHom (algebraMap k L))}

theorem rationalPoint_def (a : X ⟶ Spec (.of k)) (L : Type u) [Field L] [Algebra k L] :
    a.RationalPoint L =
      {x : Spec (.of L) ⟶ X // x ≫ a = Spec.map (CommRingCat.ofHom (algebraMap k L))} := (rfl)

/-- The `Nat.card` of `a.RationalPoint L` agrees with `a.numberOfRationalPoints L`. -/
theorem natCard_rationalPoint (a : X ⟶ Spec (.of k)) (L : Type u) [Field L] [Algebra k L] :
    Nat.card (a.RationalPoint L) = a.numberOfRationalPoints L :=
  (a.numberOfRationalPoints_def (L := L)).symm

namespace RationalPoint
variable {a aX : X ⟶ Spec (.of k)} {aY : Y ⟶ Spec (.of k)} {aZ : Z ⟶ Spec (.of k)}
  {L L' L'' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L']
  [Field L''] [Algebra k L'']

/-- Construct an `L`-rational point from `hom : Spec (.of L) ⟶ X` and its compatibility over `k`. -/
@[expose] def mk (hom : Spec (.of L) ⟶ X)
    (comp_eq : hom ≫ a = Spec.map (CommRingCat.ofHom (algebraMap k L))) : a.RationalPoint L :=
  ⟨hom, comp_eq⟩

/-- The underlying scheme morphism `Spec (.of L) ⟶ X` of an `L`-rational point. -/
@[expose] def hom (x : a.RationalPoint L) : Spec (.of L) ⟶ X := x.val

/-- Coercion from an `L`-rational point to its underlying morphism `Spec (.of L) ⟶ X`. -/
instance instCoeOut : CoeOut (a.RationalPoint L) (Spec (.of L) ⟶ X) := ⟨hom⟩

theorem hom_def (x : a.RationalPoint L) : x.hom = x.val := (rfl)

@[simp, grind =] theorem mk_hom (hom : Spec (.of L) ⟶ X)
    (h : hom ≫ a = Spec.map (CommRingCat.ofHom (algebraMap k L))) : (mk hom h).hom = hom := (rfl)

/-- Compatibility of an `L`-rational point with the `k`-structure morphism `a`. -/
@[reassoc (attr := simp), grind =] theorem comp_eq (x : a.RationalPoint L) :
    x.hom ≫ a = Spec.map (CommRingCat.ofHom (algebraMap k L)) := x.property

@[simp, grind =] theorem eta (x : a.RationalPoint L) : mk x.hom x.comp_eq = x := (rfl)

@[ext] theorem ext {x y : a.RationalPoint L} (h : x.hom = y.hom) : x = y := Subtype.ext h

/-- Covariant pushforward of `L`-rational points along `φ : X ⟶ Y` (`φ ≫ aY = aX`). -/
def map {φ : X ⟶ Y} (hφ : φ ≫ aY = aX) (x : aX.RationalPoint L) : aY.RationalPoint L :=
  mk (x.hom ≫ φ) (by rw [Category.assoc, hφ, x.comp_eq])

theorem map_def {φ : X ⟶ Y} (hφ : φ ≫ aY = aX) (x : aX.RationalPoint L) :
    map hφ x = mk (x.hom ≫ φ) (by rw [Category.assoc, hφ, x.comp_eq]) := (rfl)

@[simp, grind =] theorem map_hom {φ : X ⟶ Y} (hφ : φ ≫ aY = aX) (x : aX.RationalPoint L) :
    (map hφ x).hom = x.hom ≫ φ := (rfl)

@[simp, grind =] theorem map_id (x : a.RationalPoint L) : map (Category.id_comp a) x = x := by
  ext; simp

@[simp, grind =] theorem map_comp {φ : X ⟶ Y} {ψ : Y ⟶ Z} (hφ : φ ≫ aY = aX) (hψ : ψ ≫ aZ = aY)
    (x : aX.RationalPoint L) :
    map hψ (map hφ x) = map (by rw [Category.assoc, hψ, hφ] : (φ ≫ ψ) ≫ aZ = aX) x := by ext; simp

/-- Extension of scalars on rational points along `ψ : L →ₐ[k] L'`. -/
def extendScalars (ψ : L →ₐ[k] L') (x : a.RationalPoint L) : a.RationalPoint L' :=
  mk (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ x.hom) <| by
    rw [Category.assoc, x.comp_eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact AlgHom.comp_algebraMap ψ

theorem extendScalars_def (ψ : L →ₐ[k] L') (x : a.RationalPoint L) :
    x.extendScalars ψ = mk (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ x.hom) (by
      rw [Category.assoc, x.comp_eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; exact AlgHom.comp_algebraMap ψ) := (rfl)

@[simp, grind =] theorem extendScalars_hom (ψ : L →ₐ[k] L') (x : a.RationalPoint L) :
    (x.extendScalars ψ).hom = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ x.hom := (rfl)

@[simp, grind =] theorem extendScalars_id (x : a.RationalPoint L) :
    x.extendScalars (AlgHom.id k L) = x := by
  ext
  have hid : CommRingCat.ofHom (AlgHom.id k L).toRingHom = 𝟙 (CommRingCat.of L) := rfl
  rw [extendScalars_hom, hid, Spec.map_id, Category.id_comp]

@[simp, grind =] theorem extendScalars_comp (ψ : L →ₐ[k] L') (ψ' : L' →ₐ[k] L'')
    (x : a.RationalPoint L) :
    (x.extendScalars ψ).extendScalars ψ' = x.extendScalars (ψ'.comp ψ) := by
  ext
  rw [extendScalars_hom, extendScalars_hom, extendScalars_hom, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp]; rfl

@[simp, grind =] theorem map_extendScalars {φ : X ⟶ Y} (hφ : φ ≫ aY = aX) (ψ : L →ₐ[k] L')
    (x : aX.RationalPoint L) : map hφ (x.extendScalars ψ) = (map hφ x).extendScalars ψ := by
  ext; simp

/-- Extension of scalars along any `ψ : L →ₐ[k] L'` of fields is injective. -/
theorem extendScalars_injective (ψ : L →ₐ[k] L') :
    Function.Injective (extendScalars ψ (a := a)) := fun _ _ hxy ↦
  ext <| (cancel_epi (Spec.map (CommRingCat.ofHom ψ.toRingHom))).mp
    (by simpa using congrArg hom hxy)
end RationalPoint

/-- For an affine `k`-scheme `Spec (.of A)`, `L`-rational points over `Spec (.of k)` stand in
canonical bijection with `k`-algebra homomorphisms `A →ₐ[k] L`. -/
def rationalPointSpecEquivAlgHom {A L : Type u} [CommRing A] [Algebra k A]
    [Field L] [Algebra k L] :
    (Spec.map (CommRingCat.ofHom (algebraMap k A))).RationalPoint L ≃ (A →ₐ[k] L) where
  toFun x := TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom ⟨x.hom, by
    rw [Scheme.Hom.isOver_iff, specOverSpec_over, specOverSpec_over]; exact x.comp_eq⟩
  invFun φ := .mk (Spec.map (CommRingCat.ofHom φ.toRingHom)) <| by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact AlgHom.comp_algebraMap φ
  left_inv x := by ext; exact TauCeti.AlgebraicGeometry.spec_map_specOverHomEquivAlgHom _
  right_inv φ := by
    conv_rhs => rw [← TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom.apply_symm_apply φ]
    exact congrArg _ (Subtype.ext (TauCeti.AlgebraicGeometry.coe_specOverHomEquivAlgHom_symm_apply
      φ).symm)

@[simp, grind =] theorem rationalPointSpecEquivAlgHom_symm_apply_hom {A L : Type u} [CommRing A]
    [Algebra k A] [Field L] [Algebra k L] (φ : A →ₐ[k] L) :
    ((rationalPointSpecEquivAlgHom (k := k) (A := A) (L := L)).symm φ).hom =
      Spec.map (CommRingCat.ofHom (φ : A →+* L)) := (rfl)

@[simp] theorem specMap_rationalPointSpecEquivAlgHom {A L : Type u} [CommRing A] [Algebra k A]
    [Field L] [Algebra k L]
    (x : (Spec.map (CommRingCat.ofHom (algebraMap k A))).RationalPoint L) :
    Spec.map (CommRingCat.ofHom (rationalPointSpecEquivAlgHom x : A →+* L)) = x.hom := by
  rw [← rationalPointSpecEquivAlgHom_symm_apply_hom (rationalPointSpecEquivAlgHom x),
    Equiv.symm_apply_apply]

/-- The `L`-rational point count of `Spec (.of A)` over `Spec (.of k)` is `Nat.card (A →ₐ[k] L)`. -/
theorem numberOfRationalPoints_spec_eq_natCard_algHom (A L : Type u) [CommRing A] [Algebra k A]
    [Field L] [Algebra k L] :
    (Spec.map (CommRingCat.ofHom (algebraMap k A))).numberOfRationalPoints L =
      Nat.card (A →ₐ[k] L) := by
  rw [← natCard_rationalPoint]; exact Nat.card_congr rationalPointSpecEquivAlgHom
end RationalPoint

/-! ### Functoriality, isomorphism invariance, base change, and fiber products -/

section IsoAndScalarInequality
variable {X Y S T : Scheme.{u}}

/-- An `S`-isomorphism `e : X ≅ Y` (`e.hom ≫ fY = fX`) induces an equivalence on valued points. -/
def valuedPointEquivOfIso {fX : X ⟶ S} {fY : Y ⟶ S} {g : T ⟶ S} (e : X ≅ Y)
    (he : e.hom ≫ fY = fX) : fX.ValuedPoint g ≃ fY.ValuedPoint g where
  toFun := ValuedPoint.map he
  invFun := ValuedPoint.map ((Iso.inv_comp_eq e).mpr he.symm)
  left_inv x := by ext; simp
  right_inv y := by ext; simp

@[simp, grind =] theorem valuedPointEquivOfIso_apply {fX : X ⟶ S} {fY : Y ⟶ S} {g : T ⟶ S}
    (e : X ≅ Y) (he : e.hom ≫ fY = fX) (x : fX.ValuedPoint g) :
    valuedPointEquivOfIso e he x = ValuedPoint.map he x := (rfl)

@[simp, grind =] theorem valuedPointEquivOfIso_symm_apply {fX : X ⟶ S} {fY : Y ⟶ S} {g : T ⟶ S}
    (e : X ≅ Y) (he : e.hom ≫ fY = fX) (y : fY.ValuedPoint g) :
    (valuedPointEquivOfIso e he).symm y = ValuedPoint.map ((Iso.inv_comp_eq e).mpr he.symm) y :=
  (rfl)

/-- A `k`-isomorphism `e : X ≅ Y` (`e.hom ≫ aY = aX`) induces an equivalence on `L`-rational
points. -/
def rationalPointEquivOfIso {k : Type u} [CommRing k] {aX : X ⟶ Spec (.of k)}
    {aY : Y ⟶ Spec (.of k)} (L : Type u) [Field L] [Algebra k L] (e : X ≅ Y)
    (he : e.hom ≫ aY = aX) : aX.RationalPoint L ≃ aY.RationalPoint L where
  toFun := RationalPoint.map he
  invFun := RationalPoint.map ((Iso.inv_comp_eq e).mpr he.symm)
  left_inv x := by ext; simp
  right_inv y := by ext; simp

@[simp, grind =] theorem rationalPointEquivOfIso_apply {k : Type u} [CommRing k]
    {aX : X ⟶ Spec (.of k)} {aY : Y ⟶ Spec (.of k)} (L : Type u) [Field L] [Algebra k L]
    (e : X ≅ Y) (he : e.hom ≫ aY = aX) (x : aX.RationalPoint L) :
    rationalPointEquivOfIso L e he x = RationalPoint.map he x := (rfl)

@[simp, grind =] theorem rationalPointEquivOfIso_symm_apply {k : Type u} [CommRing k]
    {aX : X ⟶ Spec (.of k)} {aY : Y ⟶ Spec (.of k)} (L : Type u) [Field L] [Algebra k L]
    (e : X ≅ Y) (he : e.hom ≫ aY = aX) (y : aY.RationalPoint L) :
    (rationalPointEquivOfIso L e he).symm y =
      RationalPoint.map ((Iso.inv_comp_eq e).mpr he.symm) y := (rfl)

/-- Isomorphic `k`-schemes have the same `L`-rational point count. -/
theorem numberOfRationalPoints_eq_of_iso {k : Type u} [CommRing k] {aX : X ⟶ Spec (.of k)}
    {aY : Y ⟶ Spec (.of k)} (L : Type u) [Field L] [Algebra k L] (e : X ≅ Y)
    (he : e.hom ≫ aY = aX) : aX.numberOfRationalPoints L = aY.numberOfRationalPoints L := by
  rw [← natCard_rationalPoint, ← natCard_rationalPoint]
  exact Nat.card_congr (rationalPointEquivOfIso L e he)

/-- Along `ψ : L →ₐ[k] L'`, if `a.RationalPoint L'` is finite, then
`a.numberOfRationalPoints L ≤ a.numberOfRationalPoints L'`. -/
theorem numberOfRationalPoints_le_of_algHom {k : Type u} [CommRing k] (a : X ⟶ Spec (.of k))
    {L L' : Type u} [Field L] [Algebra k L] [Field L'] [Algebra k L'] (ψ : L →ₐ[k] L')
    [Finite (a.RationalPoint L')] : a.numberOfRationalPoints L ≤ a.numberOfRationalPoints L' := by
  rw [← natCard_rationalPoint, ← natCard_rationalPoint]
  exact Nat.card_le_card_of_injective (RationalPoint.extendScalars ψ)
    (RationalPoint.extendScalars_injective ψ)
end IsoAndScalarInequality

section BaseChange
variable {X X' S S' T : Scheme.{u}} {p₁ : X' ⟶ X}

/-- Base-change equivalence on valued points for `IsPullback p₁ f' f g` and `h : T ⟶ S'`. -/
def valuedPointBaseChangeEquiv {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (hg : IsPullback p₁ f' f g) (h : T ⟶ S') :
    f'.ValuedPoint h ≃ f.ValuedPoint (h ≫ g) where
  toFun y := .mk (y.hom ≫ p₁) (by rw [Category.assoc, hg.w, ← Category.assoc, y.comp_eq])
  invFun x := .mk (hg.lift x.hom h x.comp_eq) (hg.lift_snd x.hom h x.comp_eq)
  left_inv y := by ext; apply hg.hom_ext <;> simp
  right_inv x := by ext; simp

@[simp, grind =] theorem valuedPointBaseChangeEquiv_apply_hom {f' : X' ⟶ S'} {f : X ⟶ S}
    {g : S' ⟶ S} (hg : IsPullback p₁ f' f g) (h : T ⟶ S') (y : f'.ValuedPoint h) :
    (valuedPointBaseChangeEquiv hg h y).hom = y.hom ≫ p₁ := (rfl)

@[simp, grind =] theorem valuedPointBaseChangeEquiv_symm_apply_hom {f' : X' ⟶ S'} {f : X ⟶ S}
    {g : S' ⟶ S} (hg : IsPullback p₁ f' f g) (h : T ⟶ S') (x : f.ValuedPoint (h ≫ g)) :
    ((valuedPointBaseChangeEquiv hg h).symm x).hom = hg.lift x.hom h x.comp_eq := (rfl)

section RationalBaseChange
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
  {f' : X' ⟶ Spec (.of L)} {a : X ⟶ Spec (.of k)}

/-- Sections of a base change `X_L ⟶ Spec (.of L)` along `Spec (.of L) ⟶ Spec (.of k)` stand in
canonical bijection with `L`-rational points of `X` over `Spec (.of k)`. -/
def baseChangeSectionEquivRationalPoint
    (ha : IsPullback p₁ f' a (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :
    f'.ValuedPoint (𝟙 (Spec (.of L)) : Spec (.of L) ⟶ Spec (.of L)) ≃ a.RationalPoint L where
  toFun s := .mk (s.hom ≫ p₁) (by
    rw [Category.assoc, ha.w, ← Category.assoc, s.comp_eq, Category.id_comp])
  invFun x := .mk (ha.lift x.hom (𝟙 _) (by rw [Category.id_comp, x.comp_eq])) (ha.lift_snd _ _ _)
  left_inv s := by ext; apply ha.hom_ext <;> simp
  right_inv x := by ext; simp

@[simp, grind =] theorem baseChangeSectionEquivRationalPoint_apply_hom
    (ha : IsPullback p₁ f' a (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (s : f'.ValuedPoint (𝟙 (Spec (.of L)) : Spec (.of L) ⟶ Spec (.of L))) :
    (baseChangeSectionEquivRationalPoint ha s).hom = s.hom ≫ p₁ := (rfl)

@[simp, grind =] theorem baseChangeSectionEquivRationalPoint_symm_apply_hom
    (ha : IsPullback p₁ f' a (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (x : a.RationalPoint L) :
    ((baseChangeSectionEquivRationalPoint ha).symm x).hom =
      ha.lift x.hom (𝟙 _) (by rw [Category.id_comp, x.comp_eq]) := (rfl)

/-- Tower base-change equivalence: for a pullback `X_L` of `a` along `Spec (.of L) ⟶ Spec (.of k)`
and `M` in a scalar tower `k → L → M`, `f'.RationalPoint M ≃ a.RationalPoint M`. -/
def rationalPointBaseChangeEquiv
    (ha : IsPullback p₁ f' a (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (M : Type u) [Field M] [Algebra k M] [Algebra L M] [IsScalarTower k L M] :
    f'.RationalPoint M ≃ a.RationalPoint M where
  toFun y := .mk (y.hom ≫ p₁) <| by
    rw [Category.assoc, ha.w, ← Category.assoc, y.comp_eq, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq k L M]
  invFun x := .mk (ha.lift x.hom (Spec.map (CommRingCat.ofHom (algebraMap L M))) <| by
      rw [x.comp_eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        IsScalarTower.algebraMap_eq k L M]) (ha.lift_snd _ _ _)
  left_inv y := by ext; apply ha.hom_ext <;> simp
  right_inv x := by ext; simp

@[simp, grind =] theorem rationalPointBaseChangeEquiv_apply_hom
    (ha : IsPullback p₁ f' a (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (M : Type u) [Field M] [Algebra k M] [Algebra L M] [IsScalarTower k L M]
    (y : f'.RationalPoint M) : (rationalPointBaseChangeEquiv ha M y).hom = y.hom ≫ p₁ := (rfl)

@[simp, grind =] theorem rationalPointBaseChangeEquiv_symm_apply_hom
    (ha : IsPullback p₁ f' a (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (M : Type u) [Field M] [Algebra k M] [Algebra L M] [IsScalarTower k L M]
    (x : a.RationalPoint M) :
    ((rationalPointBaseChangeEquiv ha M).symm x).hom =
      ha.lift x.hom (Spec.map (CommRingCat.ofHom (algebraMap L M))) (by
        rw [x.comp_eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          IsScalarTower.algebraMap_eq k L M]) := (rfl)

/-- Base-changing `a : X ⟶ Spec (.of k)` to `Spec (.of L)` preserves `M`-rational point counts. -/
theorem numberOfRationalPoints_of_isPullback
    (ha : IsPullback p₁ f' a (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (M : Type u) [Field M] [Algebra k M] [Algebra L M] [IsScalarTower k L M] :
    f'.numberOfRationalPoints M = a.numberOfRationalPoints M := by
  rw [← natCard_rationalPoint, ← natCard_rationalPoint]
  exact Nat.card_congr (rationalPointBaseChangeEquiv ha M)
end RationalBaseChange
end BaseChange

section PullbackTerminalEmpty
variable {P X Y S T : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}

/-- Fiber-product equivalence on `T`-valued points for `IsPullback fst snd fX fY`. -/
def valuedPointPullbackEquiv {fX : X ⟶ S} {fY : Y ⟶ S}
    (hp : IsPullback fst snd fX fY) (g : T ⟶ S) :
    (fst ≫ fX).ValuedPoint g ≃ fX.ValuedPoint g × fY.ValuedPoint g where
  toFun z := (.mk (z.hom ≫ fst) ((Category.assoc z.hom fst fX).trans z.comp_eq),
    .mk (z.hom ≫ snd) ((Category.assoc z.hom snd fY).trans
      ((congrArg (z.hom ≫ ·) hp.w.symm).trans z.comp_eq)))
  invFun xy := .mk (hp.lift xy.1.hom xy.2.hom (xy.1.comp_eq.trans xy.2.comp_eq.symm))
    (by rw [← Category.assoc, hp.lift_fst, xy.1.comp_eq])
  left_inv z := by ext; apply hp.hom_ext <;> simp
  right_inv xy := by ext <;> simp

@[simp, grind =] theorem valuedPointPullbackEquiv_apply_fst_hom {fX : X ⟶ S} {fY : Y ⟶ S}
    (hp : IsPullback fst snd fX fY) (g : T ⟶ S) (z : (fst ≫ fX).ValuedPoint g) :
    (valuedPointPullbackEquiv hp g z).1.hom = z.hom ≫ fst := (rfl)

@[simp, grind =] theorem valuedPointPullbackEquiv_apply_snd_hom {fX : X ⟶ S} {fY : Y ⟶ S}
    (hp : IsPullback fst snd fX fY) (g : T ⟶ S) (z : (fst ≫ fX).ValuedPoint g) :
    (valuedPointPullbackEquiv hp g z).2.hom = z.hom ≫ snd := (rfl)

@[simp, grind =] theorem valuedPointPullbackEquiv_symm_apply_hom {fX : X ⟶ S} {fY : Y ⟶ S}
    (hp : IsPullback fst snd fX fY) (g : T ⟶ S) (xy : fX.ValuedPoint g × fY.ValuedPoint g) :
    ((valuedPointPullbackEquiv hp g).symm xy).hom =
      hp.lift xy.1.hom xy.2.hom (xy.1.comp_eq.trans xy.2.comp_eq.symm) := (rfl)

section RationalPullback
variable {k : Type u} [CommRing k] {aX : X ⟶ Spec (.of k)} {aY : Y ⟶ Spec (.of k)}

/-- Fiber-product equivalence on `L`-rational points for `IsPullback fst snd aX aY`. -/
def rationalPointPullbackEquiv (hp : IsPullback fst snd aX aY) (L : Type u) [Field L]
    [Algebra k L] : (fst ≫ aX).RationalPoint L ≃ aX.RationalPoint L × aY.RationalPoint L :=
  valuedPointPullbackEquiv hp (Spec.map (CommRingCat.ofHom (algebraMap k L)))

@[simp, grind =] theorem rationalPointPullbackEquiv_apply_fst_hom {L : Type u} [Field L]
    [Algebra k L] (hp : IsPullback fst snd aX aY) (z : (fst ≫ aX).RationalPoint L) :
    (rationalPointPullbackEquiv hp L z).1.hom = z.hom ≫ fst := (rfl)

@[simp, grind =] theorem rationalPointPullbackEquiv_apply_snd_hom {L : Type u} [Field L]
    [Algebra k L] (hp : IsPullback fst snd aX aY) (z : (fst ≫ aX).RationalPoint L) :
    (rationalPointPullbackEquiv hp L z).2.hom = z.hom ≫ snd := (rfl)

@[simp, grind =] theorem rationalPointPullbackEquiv_symm_apply_hom {L : Type u} [Field L]
    [Algebra k L] (hp : IsPullback fst snd aX aY) (xy : aX.RationalPoint L × aY.RationalPoint L) :
    ((rationalPointPullbackEquiv hp L).symm xy).hom =
      hp.lift xy.1.hom xy.2.hom (xy.1.comp_eq.trans xy.2.comp_eq.symm) := (rfl)

/-- Multiplicativity of `L`-rational point counts for any pullback `IsPullback fst snd aX aY`. -/
theorem numberOfRationalPoints_of_isPullback_prod (hp : IsPullback fst snd aX aY) (L : Type u)
    [Field L] [Algebra k L] : (fst ≫ aX).numberOfRationalPoints L =
      aX.numberOfRationalPoints L * aY.numberOfRationalPoints L := by
  rw [← natCard_rationalPoint, ← natCard_rationalPoint, ← natCard_rationalPoint, ← Nat.card_prod]
  exact Nat.card_congr (rationalPointPullbackEquiv hp L)
end RationalPullback

/-- The terminal `S`-scheme `𝟙 S : S ⟶ S` has a unique `T`-valued point for every `g : T ⟶ S`. -/
instance ValuedPoint.instUniqueId (g : T ⟶ S) : Unique ((𝟙 S : S ⟶ S).ValuedPoint g) where
  default := .mk g (Category.comp_id g)
  uniq x := ValuedPoint.ext <| by simpa using x.comp_eq

@[simp, grind =] theorem ValuedPoint.default_id_hom (g : T ⟶ S) :
    (default : (𝟙 S : S ⟶ S).ValuedPoint g).hom = g := (rfl)

/-- The base `k`-scheme `𝟙 (Spec (.of k))` has a unique `L`-rational point for `L` over `k`. -/
instance RationalPoint.instUniqueId {k : Type u} [CommRing k] (L : Type u) [Field L]
    [Algebra k L] :
    Unique ((𝟙 (Spec (.of k)) : Spec (.of k) ⟶ Spec (.of k)).RationalPoint L) where
  default := .mk (Spec.map (CommRingCat.ofHom (algebraMap k L))) (Category.comp_id _)
  uniq x := RationalPoint.ext <| by simpa using x.comp_eq

@[simp, grind =] theorem RationalPoint.default_id_hom {k : Type u} [CommRing k] (L : Type u)
    [Field L] [Algebra k L] :
    (default : (𝟙 (Spec (.of k)) : Spec (.of k) ⟶ Spec (.of k)).RationalPoint L).hom =
      Spec.map (CommRingCat.ofHom (algebraMap k L)) := (rfl)

/-- An empty `S`-scheme has no `T`-valued points whenever `T` is nonempty. -/
instance ValuedPoint.instIsEmpty [IsEmpty X] [Nonempty T] (f : X ⟶ S) (g : T ⟶ S) :
    IsEmpty (f.ValuedPoint g) := by
  rcases ‹Nonempty T› with ⟨t⟩; exact ⟨fun x ↦ isEmptyElim (x.hom t)⟩

/-- An empty `k`-scheme has no `L`-rational points. -/
instance RationalPoint.instIsEmpty {k : Type u} [CommRing k] [IsEmpty X] (a : X ⟶ Spec (.of k))
    (L : Type u) [Field L] [Algebra k L] : IsEmpty (a.RationalPoint L) :=
  ⟨fun x ↦ isEmptyElim (x.hom (IsLocalRing.closedPoint L))⟩

/-- An empty `k`-scheme has `0` `L`-rational points. -/
@[simp] theorem numberOfRationalPoints_of_isEmpty {k : Type u} [CommRing k] [IsEmpty X]
    (a : X ⟶ Spec (.of k)) (L : Type u) [Field L] [Algebra k L] :
    a.numberOfRationalPoints L = 0 := by
  rw [← natCard_rationalPoint]; exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
end PullbackTerminalEmpty

/-! ### Preimmersions, complementary scissor decomposition, and separatedness -/

section PreimmersionAndSeparated
variable {k : Type u} [CommRing k] {Z U X S : Scheme.{u}}

/-- Pushforward of relative `T`-valued points along a preimmersion `ι : Z ⟶ X` over `S` is
injective. -/
theorem ValuedPoint.map_injective_of_isPreimmersion {T : Scheme.{u}} {fZ : Z ⟶ S} {fX : X ⟶ S}
    {g : T ⟶ S} {ι : Z ⟶ X} [IsPreimmersion ι] (hι : ι ≫ fX = fZ) :
    Function.Injective (ValuedPoint.map hι (g := g)) := fun _ _ h ↦
  ValuedPoint.ext ((cancel_mono ι).mp (by simpa using congrArg ValuedPoint.hom h))

/-- Pushforward of `L`-rational points along a preimmersion `ι : Z ⟶ X` over `Spec (.of k)` is
injective. -/
theorem RationalPoint.map_injective_of_isPreimmersion {aZ : Z ⟶ Spec (.of k)}
    {aX : X ⟶ Spec (.of k)} {L : Type u} [Field L] [Algebra k L] {ι : Z ⟶ X} [IsPreimmersion ι]
    (hι : ι ≫ aX = aZ) :
    Function.Injective (RationalPoint.map hι (L := L)) := fun _ _ h ↦
  RationalPoint.ext ((cancel_mono ι).mp (by simpa using congrArg RationalPoint.hom h))

/-- A field-valued morphism `x : Spec (.of L) ⟶ X` lifts along a preimmersion `ι : Z ⟶ X` to
`z : Spec (.of L) ⟶ Z` satisfying `z ≫ ι = x` iff `x (IsLocalRing.closedPoint L) ∈ Set.range ι`. -/
theorem exists_lift_of_isPreimmersion (ι : Z ⟶ X) [IsPreimmersion ι] {L : Type u} [Field L]
    (x : Spec (.of L) ⟶ X) :
    (∃ z : Spec (.of L) ⟶ Z, z ≫ ι = x) ↔ x (IsLocalRing.closedPoint L) ∈ Set.range ι := by
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ ⟨z (IsLocalRing.closedPoint L), (z.comp_apply ι _).symm⟩, ?_⟩
  rintro ⟨z₀, hz₀⟩
  have hbij : Function.Bijective (ι.residueFieldMap z₀) :=
    (ι.residueDegree_eq_one_iff z₀).mp (ι.residueDegree_eq_one_of_surjectiveOnStalks z₀)
  have : IsIso (ι.residueFieldMap z₀) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  let α : Z.residueField z₀ ⟶ .of L :=
    inv (ι.residueFieldMap z₀) ≫ (X.residueFieldCongr hz₀).hom ≫
      X.descResidueField (Scheme.stalkClosedPointTo x)
  refine ⟨Spec.map α ≫ Z.fromSpecResidueField z₀, ?_⟩
  rw [Category.assoc, ← ι.SpecMap_residueFieldMap_fromSpecResidueField z₀, ← Spec.map_comp_assoc]
  simp only [α, IsIso.hom_inv_id_assoc, Spec.map_comp, Category.assoc,
    Scheme.residueFieldCongr_fromSpecResidueField,
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]

/-- Unique lifting of `x : Spec (.of L) ⟶ X` along a preimmersion `ι : Z ⟶ X` when
`x (IsLocalRing.closedPoint L) ∈ Set.range ι`. -/
theorem existsUnique_lift_of_isPreimmersion (ι : Z ⟶ X) [IsPreimmersion ι] {L : Type u} [Field L]
    (x : Spec (.of L) ⟶ X) :
    (∃! z : Spec (.of L) ⟶ Z, z ≫ ι = x) ↔ x (IsLocalRing.closedPoint L) ∈ Set.range ι := by
  rw [← exists_lift_of_isPreimmersion ι x]
  exact ⟨fun ⟨z, hz, _⟩ ↦ ⟨z, hz⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, hz, fun z' hz' ↦ (cancel_mono ι).mp (hz'.trans hz.symm)⟩⟩

/-- For a preimmersion `ι : Z ⟶ X` over `Spec (.of k)` (`hι : ι ≫ aX = aZ`), the image of
`RationalPoint.map hι` consists of those `L`-rational points landing in `Set.range ι`. -/
theorem range_rationalPointMap_of_isPreimmersion {aZ : Z ⟶ Spec (.of k)} {aX : X ⟶ Spec (.of k)}
    {L : Type u} [Field L] [Algebra k L] {ι : Z ⟶ X} [IsPreimmersion ι] (hι : ι ≫ aX = aZ) :
    Set.range (RationalPoint.map hι (L := L)) =
      {x : aX.RationalPoint L | x.hom (IsLocalRing.closedPoint L) ∈ Set.range ι} := by
  ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ ⟨z.hom (IsLocalRing.closedPoint L), (z.hom.comp_apply ι _).symm⟩,
    fun hx ↦ ?_⟩
  obtain ⟨z, hz⟩ := (exists_lift_of_isPreimmersion ι x.hom).mpr hx
  exact ⟨.mk z (by rw [← hι, ← Category.assoc, hz, x.comp_eq]), RationalPoint.ext hz⟩

section Scissor
variable {aZ : Z ⟶ Spec (.of k)} {aU : U ⟶ Spec (.of k)} {aX : X ⟶ Spec (.of k)}
  {i : Z ⟶ X} {j : U ⟶ X} [IsPreimmersion i] [IsPreimmersion j]

/-- Scissor decomposition of `L`-rational points across complementary `k`-preimmersions `i, j`
partitioning `X`. -/
def rationalPointSumEquivOfCompl {L : Type u} [Field L] [Algebra k L]
    (hi : i ≫ aX = aZ) (hj : j ≫ aX = aU) (hdisj : Disjoint (Set.range i) (Set.range j))
    (hcov : Set.range i ∪ Set.range j = Set.univ) :
    aZ.RationalPoint L ⊕ aU.RationalPoint L ≃ aX.RationalPoint L := by
  refine Equiv.ofBijective (Sum.elim (RationalPoint.map hi) (RationalPoint.map hj)) ⟨?_, ?_⟩
  · refine Sum.elim_injective.mpr ⟨RationalPoint.map_injective_of_isPreimmersion hi,
      RationalPoint.map_injective_of_isPreimmersion hj, fun z u h ↦ ?_⟩
    have hz : (RationalPoint.map hi z).hom (IsLocalRing.closedPoint L) ∈ Set.range i :=
      ⟨z.hom (IsLocalRing.closedPoint L), (z.hom.comp_apply i _).symm⟩
    have hu : (RationalPoint.map hj u).hom (IsLocalRing.closedPoint L) ∈ Set.range j :=
      ⟨u.hom (IsLocalRing.closedPoint L), (u.hom.comp_apply j _).symm⟩
    rw [h] at hz; exact Set.disjoint_left.mp hdisj hz hu
  · intro x
    rcases (hcov ▸ Set.mem_univ (x.hom (IsLocalRing.closedPoint L))) with hxi | hxj
    · obtain ⟨z, hz⟩ := (Set.ext_iff.mp (range_rationalPointMap_of_isPreimmersion hi) x).mpr hxi
      exact ⟨Sum.inl z, hz⟩
    · obtain ⟨u, hu⟩ := (Set.ext_iff.mp (range_rationalPointMap_of_isPreimmersion hj) x).mpr hxj
      exact ⟨Sum.inr u, hu⟩

@[simp, grind =] theorem rationalPointSumEquivOfCompl_inl {L : Type u} [Field L] [Algebra k L]
    (hi : i ≫ aX = aZ) (hj : j ≫ aX = aU) (hdisj : Disjoint (Set.range i) (Set.range j))
    (hcov : Set.range i ∪ Set.range j = Set.univ) (z : aZ.RationalPoint L) :
    rationalPointSumEquivOfCompl hi hj hdisj hcov (Sum.inl z) = RationalPoint.map hi z := (rfl)

@[simp, grind =] theorem rationalPointSumEquivOfCompl_inr {L : Type u} [Field L] [Algebra k L]
    (hi : i ≫ aX = aZ) (hj : j ≫ aX = aU) (hdisj : Disjoint (Set.range i) (Set.range j))
    (hcov : Set.range i ∪ Set.range j = Set.univ) (u : aU.RationalPoint L) :
    rationalPointSumEquivOfCompl hi hj hdisj hcov (Sum.inr u) = RationalPoint.map hj u := (rfl)

/-- Additivity of `L`-rational point counts across complementary `k`-preimmersions when both
pieces have finitely many `L`-rational points. -/
theorem numberOfRationalPoints_eq_add_of_compl (L : Type u) [Field L] [Algebra k L]
    (hi : i ≫ aX = aZ) (hj : j ≫ aX = aU) (hdisj : Disjoint (Set.range i) (Set.range j))
    (hcov : Set.range i ∪ Set.range j = Set.univ)
    [Finite (aZ.RationalPoint L)] [Finite (aU.RationalPoint L)] :
    aX.numberOfRationalPoints L =
      aZ.numberOfRationalPoints L + aU.numberOfRationalPoints L := by
  rw [← natCard_rationalPoint, ← natCard_rationalPoint, ← natCard_rationalPoint,
    ← Nat.card_congr (rationalPointSumEquivOfCompl hi hj hdisj hcov), Nat.card_sum]
end Scissor

/-- For a separated morphism `f : X ⟶ S` and sections `s₁, s₂ : S ⟶ X` of `f`, the coincidence
locus `{y : S | s₁ y = s₂ y}` is closed in `S`. -/
theorem isClosed_setOf_section_eq (f : X ⟶ S) [IsSeparated f] {s₁ s₂ : S ⟶ X}
    (hs₁ : s₁ ≫ f = 𝟙 S) (hs₂ : s₂ ≫ f = 𝟙 S) : IsClosed {y : S | s₁ y = s₂ y} := by
  let g : S ⟶ pullback f f := pullback.lift s₁ s₂ (hs₁.trans hs₂.symm)
  let p₂ : pullback (pullback.diagonal f) g ⟶ S := pullback.snd (pullback.diagonal f) g
  suffices h : {y : S | s₁ y = s₂ y} = Set.range p₂ by
    rw [h]; exact p₂.isClosedEmbedding.isClosed_range
  ext y; simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hy
    let t : Spec (S.residueField y) ⟶ S := S.fromSpecResidueField y
    obtain ⟨o⟩ : Nonempty (Spec (S.residueField y)) := inferInstance
    have hto : t o = y := S.fromSpecResidueField_apply y o
    have ht : t ≫ s₁ = t ≫ s₂ :=
      (TauCeti.AlgebraicGeometry.comp_eq_comp_iff_of_section hs₁ hs₂ t o).mpr
        ((congrArg s₁ hto).trans (hy.trans (congrArg s₂ hto.symm)))
    have hdiag : (t ≫ s₁) ≫ pullback.diagonal f = t ≫ g := by
      apply pullback.hom_ext <;> simp [g, ht]
    exact ⟨pullback.lift (t ≫ s₁) t hdiag o,
      by rw [← Scheme.Hom.comp_apply, pullback.lift_snd, hto]⟩
  · rintro ⟨w, rfl⟩
    let p₁ : pullback (pullback.diagonal f) g ⟶ X := pullback.fst (pullback.diagonal f) g
    have h1 : p₁ ≫ pullback.diagonal f ≫ pullback.fst f f = (p₂ ≫ g) ≫ pullback.fst f f := by
      rw [← Category.assoc, pullback.condition]
    have h2 : p₁ ≫ pullback.diagonal f ≫ pullback.snd f f = (p₂ ≫ g) ≫ pullback.snd f f := by
      rw [← Category.assoc, pullback.condition]
    simp only [pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
      Category.assoc, g, pullback.lift_fst, pullback.lift_snd] at h1 h2
    exact congrArg (fun m ↦ m w) (h1.symm.trans h2)

/-- Two field-valued relative points `x, y : f.ValuedPoint g` (`g : Spec (.of K) ⟶ S`) are equal
iff they agree at `IsLocalRing.closedPoint K` and induce the same residue-field map into `K`. -/
theorem ValuedPoint.eq_iff_closedPoint_and_descResidueField {K : Type u} [Field K] {f : X ⟶ S}
    {g : Spec (.of K) ⟶ S} {x y : f.ValuedPoint g} :
    x = y ↔ ∃ h : x.hom (IsLocalRing.closedPoint K) = y.hom (IsLocalRing.closedPoint K),
      X.descResidueField (Scheme.stalkClosedPointTo x.hom) =
        (X.residueFieldCongr h).hom ≫ X.descResidueField (Scheme.stalkClosedPointTo y.hom) := by
  rw [ValuedPoint.ext_iff, ← (Scheme.SpecToEquivOfField K X).injective.eq_iff,
    Scheme.SpecToEquivOfField_eq_iff]; rfl

/-- If `f : X ⟶ S` induces an isomorphism of residue fields at `x.hom (IsLocalRing.closedPoint K)`,
then `x = y ↔ x.hom (IsLocalRing.closedPoint K) = y.hom (IsLocalRing.closedPoint K)`. -/
theorem ValuedPoint.eq_iff_closedPoint_eq_of_isIso_residueFieldMap {K : Type u} [Field K]
    {f : X ⟶ S} {g : Spec (.of K) ⟶ S} {x y : f.ValuedPoint g}
    [IsIso (f.residueFieldMap (x.hom (IsLocalRing.closedPoint K)))] :
    x = y ↔ x.hom (IsLocalRing.closedPoint K) = y.hom (IsLocalRing.closedPoint K) :=
  ⟨fun h ↦ congrArg (fun z : f.ValuedPoint g ↦ z.hom (IsLocalRing.closedPoint K)) h,
    fun h ↦ ValuedPoint.ext <| TauCeti.AlgebraicGeometry.hom_ext_of_isIso_residueFieldMap
      (x.comp_eq.trans y.comp_eq.symm) h⟩

/-- Over a base field `K`, two `K`-rational points `x, y : a.RationalPoint K` of
`a : X ⟶ Spec (.of K)` are equal iff they have the same underlying point in `X`. -/
theorem RationalPoint.eq_iff_closedPoint_eq {K : Type u} [Field K] {a : X ⟶ Spec (.of K)}
    {x y : a.RationalPoint K} :
    x = y ↔ x.hom (IsLocalRing.closedPoint K) = y.hom (IsLocalRing.closedPoint K) := by
  have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
    have hring : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := rfl
    rw [hring, Spec.map_id]
  have hsec := TauCeti.AlgebraicGeometry.comp_eq_comp_iff_of_section (x.comp_eq.trans hid)
    (y.comp_eq.trans hid) (𝟙 (Spec (.of K))) (IsLocalRing.closedPoint K)
  simp only [Category.id_comp, Scheme.Hom.id_base, TopCat.coe_id] at hsec
  exact RationalPoint.ext_iff.trans hsec
end PreimmersionAndSeparated
end AlgebraicGeometry.Scheme.Hom

/-! ### Residue-field fiber decomposition and algebraic extensions -/

namespace AlgebraicGeometry.Scheme

section ResidueFieldSigma
variable {k : Type u} [CommRing k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {L : Type u} [Field L] [Algebra k L]

/-- The canonical `k`-algebra map `X.residueField (x.hom (IsLocalRing.closedPoint L)) →ₐ[k] L`
attached to `x : (X ↘ Spec (.of k)).RationalPoint L`. -/
def Hom.RationalPoint.residueFieldAlgHom (x : (X ↘ Spec (.of k)).RationalPoint L) :
    X.residueField (x.hom (IsLocalRing.closedPoint L)) →ₐ[k] L where
  toRingHom := (X.descResidueField (Scheme.stalkClosedPointTo x.hom)).hom
  commutes' c := by
    have hcomm : CommRingCat.ofHom (algebraMap k
        (X.residueField (x.hom (IsLocalRing.closedPoint L)))) ≫
        X.descResidueField (Scheme.stalkClosedPointTo x.hom) =
        CommRingCat.ofHom (algebraMap k L) := by
      rw [← Spec.map_inj, Spec.map_comp, ← X.fromSpecResidueField_comp_over (k := k),
        ← Category.assoc,
        Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L X x.hom, x.comp_eq]
    exact congr($hcomm c)

@[simp, grind =] theorem Hom.RationalPoint.residueFieldAlgHom_apply
    (x : (X ↘ Spec (.of k)).RationalPoint L)
    (a : X.residueField (x.hom (IsLocalRing.closedPoint L))) :
    x.residueFieldAlgHom a = X.descResidueField (Scheme.stalkClosedPointTo x.hom) a := (rfl)

private lemma sigma_algHom_ext {p₁ p₂ : X}
    {φ₁ : X.residueField p₁ →ₐ[k] L} {φ₂ : X.residueField p₂ →ₐ[k] L}
    (hp : p₁ = p₂) (hφ : ∀ a, φ₁ a = φ₂ ((X.residueFieldCongr hp).hom a)) :
    (⟨p₁, φ₁⟩ : Σ q : X, (X.residueField q →ₐ[k] L)) = ⟨p₂, φ₂⟩ := by
  subst hp; congr 1; ext a; simpa using hφ a

/-- Canonical residue-field fiber decomposition: `(X ↘ Spec (.of k)).RationalPoint L` stands in
canonical bijection with `Σ p : X, (X.residueField p →ₐ[k] L)`. -/
@[expose] def rationalPointEquivSigmaAlgHom :
    (X ↘ Spec (.of k)).RationalPoint L ≃ Σ p : X, (X.residueField p →ₐ[k] L) where
  toFun x := ⟨x.hom (IsLocalRing.closedPoint L), x.residueFieldAlgHom⟩
  invFun pφ := .mk (Spec.map (CommRingCat.ofHom pφ.2.toRingHom) ≫ X.fromSpecResidueField pφ.1) <| by
    rw [Category.assoc, X.fromSpecResidueField_comp_over (k := k) pφ.1, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]; congr 2; exact AlgHom.comp_algebraMap pφ.2
  left_inv x := by ext; exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L X _
  right_inv := by
    rintro ⟨p, φ⟩
    have heq := (Scheme.SpecToEquivOfField L X).apply_symm_apply ⟨p, CommRingCat.ofHom φ.toRingHom⟩
    obtain ⟨hp, hψ⟩ := Scheme.SpecToEquivOfField_eq_iff.mp heq
    exact sigma_algHom_ext hp fun a ↦ congr($hψ a)

@[simp, grind =] theorem rationalPointEquivSigmaAlgHom_apply_fst
    (x : (X ↘ Spec (.of k)).RationalPoint L) :
    (rationalPointEquivSigmaAlgHom x).1 = x.hom (IsLocalRing.closedPoint L) := (rfl)

@[simp, grind =] theorem rationalPointEquivSigmaAlgHom_apply_snd_apply
    (x : (X ↘ Spec (.of k)).RationalPoint L)
    (a : X.residueField (x.hom (IsLocalRing.closedPoint L))) :
    (rationalPointEquivSigmaAlgHom x).2 a =
      X.descResidueField (Scheme.stalkClosedPointTo x.hom) a := (rfl)

@[simp, grind =] theorem rationalPointEquivSigmaAlgHom_symm_apply_hom
    (pφ : Σ p : X, (X.residueField p →ₐ[k] L)) :
    (rationalPointEquivSigmaAlgHom.symm pφ).hom =
      Spec.map (CommRingCat.ofHom pφ.2.toRingHom) ≫ X.fromSpecResidueField pφ.1 := (rfl)
end ResidueFieldSigma

section AlgebraicFibers

/-- If `X` is a scheme over `Spec (.of k)` (`k` a field) and `p : X` has residue field integral
over `k`, then `{p}` is closed in `X`. -/
theorem isClosed_singleton_of_isIntegral_residueField {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] (p : X) (hp : (algebraMap k (X.residueField p)).IsIntegral) :
    IsClosed {p} := by
  have hIntHom : IsIntegralHom (X.fromSpecResidueField p ≫ (X ↘ Spec (.of k))) := by
    rw [X.fromSpecResidueField_comp_over (k := k) p, IsIntegralHom.SpecMap_iff]; exact hp
  rw [← closure_subset_iff_isClosed]; intro q hq
  obtain ⟨_, ⟨U, hU, rfl⟩, hqU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ q) isOpen_univ
  replace hU : IsAffineOpen U := hU
  obtain ⟨r, hrU, hrp⟩ := mem_closure_iff.mp hq U U.isOpen hqU
  have hpU : p ∈ U := (Set.mem_singleton_iff.mp hrp) ▸ hrU
  have hsub : Set.range (X.fromSpecResidueField p) ⊆ Set.range hU.fromSpec := by
    rw [Scheme.range_fromSpecResidueField, hU.range_fromSpec, Set.singleton_subset_iff]; exact hpU
  let lift := IsOpenImmersion.lift hU.fromSpec (X.fromSpecResidueField p) hsub
  have hlift_int : IsIntegralHom lift := by
    have : IsIntegralHom (lift ≫ (hU.fromSpec ≫ (X ↘ Spec (.of k)))) := by
      rwa [← Category.assoc, IsOpenImmersion.lift_fac]
    exact IsIntegralHom.of_comp lift (hU.fromSpec ≫ (X ↘ Spec (.of k)))
  obtain ⟨o⟩ : Nonempty (Spec (X.residueField p)) := inferInstance
  have hrange_closed : IsClosed {lift o} := by
    have hrc := lift.isClosedMap.isClosed_range
    rwa [Set.range_eq_singleton fun s ↦ congrArg lift (Subsingleton.elim s o)] at hrc
  obtain ⟨q₀, rfl⟩ : q ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  have hp₀ : hU.fromSpec (lift o) = p := by
    rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac, Scheme.fromSpecResidueField_apply]
  by_contra hqp; rw [Set.mem_singleton_iff] at hqp
  have hq₀_ne : q₀ ∈ ({lift o} : Set (Spec Γ(X, U)))ᶜ :=
    fun hq₀_eq ↦ hqp ((Set.mem_singleton_iff.mp hq₀_eq) ▸ hp₀)
  have hopen : IsOpen (hU.fromSpec '' ({lift o} : Set (Spec Γ(X, U)))ᶜ) :=
    hU.fromSpec.isOpenEmbedding.isOpenMap _ hrange_closed.isOpen_compl
  obtain ⟨_, ⟨w, hw_ne, hw_eq⟩, hwp⟩ := mem_closure_iff.mp hq _ hopen ⟨q₀, hq₀_ne, rfl⟩
  exact hw_ne (Set.mem_singleton_iff.mpr (hU.fromSpec.isOpenEmbedding.injective
    (hw_eq.trans ((Set.mem_singleton_iff.mp hwp).trans hp₀.symm))))

namespace Hom.RationalPoint
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {L : Type u} [Field L] [Algebra k L]

/-- Over an algebraic extension `L / k`, `x.hom (IsLocalRing.closedPoint L)` is closed in `X`. -/
theorem isClosed_singleton_of_isAlgebraic [Algebra.IsAlgebraic k L]
    (x : (X ↘ Spec (.of k)).RationalPoint L) : IsClosed {x.hom (IsLocalRing.closedPoint L)} := by
  refine Scheme.isClosed_singleton_of_isIntegral_residueField (k := k) _ fun z ↦ ?_
  change _root_.IsIntegral k z
  rw [← isIntegral_algHom_iff x.residueFieldAlgHom x.residueFieldAlgHom.injective]
  exact Algebra.IsIntegral.isIntegral (x.residueFieldAlgHom z)

/-- Over an algebraic extension `L / k`, `x.hom (IsLocalRing.closedPoint L) ∈ closedPoints X`. -/
theorem mem_closedPoints_of_isAlgebraic [Algebra.IsAlgebraic k L]
    (x : (X ↘ Spec (.of k)).RationalPoint L) :
    x.hom (IsLocalRing.closedPoint L) ∈ closedPoints X :=
  mem_closedPoints_iff.mpr x.isClosed_singleton_of_isAlgebraic

/-- When `X ↘ Spec (.of k)` is locally of finite type and `L / k` is algebraic, every `L`-rational
point `x` lands at a closed point of nonzero residue degree over `k`. -/
theorem residueDegree_ne_zero_of_isAlgebraic [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [Algebra.IsAlgebraic k L] (x : (X ↘ Spec (.of k)).RationalPoint L) :
    (X ↘ Spec (.of k)).residueDegree (x.hom (IsLocalRing.closedPoint L)) ≠ 0 :=
  (X ↘ Spec (.of k)).residueDegree_ne_zero_of_isClosed x.isClosed_singleton_of_isAlgebraic

/-- When `X ↘ Spec (.of k)` is locally of finite type and `L / k` is algebraic, the residue field
of `X` at the underlying point of `x` is finite-dimensional over `k`. -/
theorem finiteDimensional_residueField_of_isAlgebraic [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [Algebra.IsAlgebraic k L] (x : (X ↘ Spec (.of k)).RationalPoint L) :
    FiniteDimensional k (X.residueField (x.hom (IsLocalRing.closedPoint L))) := by
  have hne := x.residueDegree_ne_zero_of_isAlgebraic
  rw [Scheme.residueDegree_over_eq_finrank X] at hne
  exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hne)

/-- The residue degree `(X ↘ Spec (.of k)).residueDegree` at the underlying point of `x` divides
`Module.finrank k L` (in particular when `FiniteDimensional k L`). -/
theorem residueDegree_dvd_finrank (x : (X ↘ Spec (.of k)).RationalPoint L) :
    (X ↘ Spec (.of k)).residueDegree (x.hom (IsLocalRing.closedPoint L)) ∣ Module.finrank k L := by
  let φ := x.residueFieldAlgHom
  let : Algebra (X.residueField (x.hom (IsLocalRing.closedPoint L))) L := φ.toRingHom.toAlgebra
  have : IsScalarTower k (X.residueField (x.hom (IsLocalRing.closedPoint L))) L :=
    IsScalarTower.of_algebraMap_eq' (AlgHom.comp_algebraMap φ).symm
  rw [Scheme.residueDegree_over_eq_finrank X]
  exact ⟨Module.finrank (X.residueField (x.hom (IsLocalRing.closedPoint L))) L,
    (Module.finrank_mul_finrank k (X.residueField (x.hom (IsLocalRing.closedPoint L))) L).symm⟩

/-- For a finite-dimensional extension `L / k`, the residue degree at the underlying point of `x`
is at most `Module.finrank k L`. -/
theorem residueDegree_le_finrank [FiniteDimensional k L]
    (x : (X ↘ Spec (.of k)).RationalPoint L) :
    (X ↘ Spec (.of k)).residueDegree (x.hom (IsLocalRing.closedPoint L)) ≤ Module.finrank k L :=
  Nat.le_of_dvd Module.finrank_pos x.residueDegree_dvd_finrank
end Hom.RationalPoint

section ClosedPointSigma
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {L : Type u} [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]

/-- Restricted closed-point residue-field decomposition when `L / k` is algebraic. -/
@[expose] def rationalPointEquivSigmaClosedPointsAlgHom :
    (X ↘ Spec (.of k)).RationalPoint L ≃
      Σ p : closedPoints X, (X.residueField p.val →ₐ[k] L) where
  toFun x := ⟨⟨x.hom (IsLocalRing.closedPoint L), x.mem_closedPoints_of_isAlgebraic⟩,
    x.residueFieldAlgHom⟩
  invFun pφ := rationalPointEquivSigmaAlgHom.symm ⟨pφ.1.val, pφ.2⟩
  left_inv x := rationalPointEquivSigmaAlgHom.symm_apply_apply x
  right_inv := by
    rintro ⟨⟨p, hp⟩, φ⟩
    obtain ⟨hp_eq, hφ_eq⟩ :=
      Sigma.mk.inj_iff.mp (rationalPointEquivSigmaAlgHom.apply_symm_apply ⟨p, φ⟩)
    exact Sigma.ext (Subtype.ext hp_eq) hφ_eq

@[simp, grind =] theorem rationalPointEquivSigmaClosedPointsAlgHom_apply_fst_coe
    (x : (X ↘ Spec (.of k)).RationalPoint L) :
    ((rationalPointEquivSigmaClosedPointsAlgHom x).1 : X) =
      x.hom (IsLocalRing.closedPoint L) := (rfl)

@[simp, grind =] theorem rationalPointEquivSigmaClosedPointsAlgHom_apply_snd_apply
    (x : (X ↘ Spec (.of k)).RationalPoint L)
    (a : X.residueField (x.hom (IsLocalRing.closedPoint L))) :
    (rationalPointEquivSigmaClosedPointsAlgHom x).2 a =
      X.descResidueField (Scheme.stalkClosedPointTo x.hom) a := (rfl)

@[simp, grind =] theorem rationalPointEquivSigmaClosedPointsAlgHom_symm_apply_hom
    (pφ : Σ p : closedPoints X, (X.residueField p.val →ₐ[k] L)) :
    (rationalPointEquivSigmaClosedPointsAlgHom.symm pφ).hom =
      Spec.map (CommRingCat.ofHom pφ.2.toRingHom) ≫ X.fromSpecResidueField pφ.1.val := (rfl)
end ClosedPointSigma
end AlgebraicFibers
end AlgebraicGeometry.Scheme

/-! ### Arithmetic witnesses over `ℚ` -/

namespace AlgebraicGeometry
section Witnesses
open Polynomial Scheme.Hom

private def quotSpanSingletonAlgHomEquiv {k L : Type u} [CommRing k] [CommRing L]
    [Algebra k L] (P : k[X]) :
    ((k[X] ⧸ Ideal.span ({P} : Set k[X])) →ₐ[k] L) ≃ {r : L // aeval r P = 0} where
  toFun φ := ⟨φ (Ideal.Quotient.mk _ X), by
    have h : φ.comp (Ideal.Quotient.mkₐ k (Ideal.span ({P} : Set k[X]))) =
        aeval (φ (Ideal.Quotient.mk _ X)) := by ext; simp
    have hP : Ideal.Quotient.mk (Ideal.span ({P} : Set k[X])) P = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have h1 : (φ.comp (Ideal.Quotient.mkₐ k (Ideal.span ({P} : Set k[X])))) P = 0 := by simp [hP]
    rwa [h] at h1⟩
  invFun r := Ideal.Quotient.liftₐ (Ideal.span ({P} : Set k[X])) (aeval r.val) fun q hq ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hq; simp [map_mul, r.property]
  left_inv φ := by
    apply Ideal.Quotient.algHom_ext; ext
    change aeval (φ (Ideal.Quotient.mk _ X)) X = φ (Ideal.Quotient.mk _ X); simp
  right_inv r := by ext; change aeval r.val X = r.val; simp

/-- `Fact` instance for irreducibility of `X^2 + 1` over `ℚ`. -/
instance instFactIrreducibleXSqAddOneRat : Fact (Irreducible (X ^ 2 + 1 : ℚ[X])) :=
  ⟨Polynomial.irreducible_X_sq_add_one ℚ⟩

/-- Structure morphism `Spec (.of (ℚ[X] / (X^2 + 1))) ⟶ Spec (.of ℚ)`. -/
def ratQuadPlusHom :
    Spec (.of (ℚ[X] ⧸ Ideal.span ({X ^ 2 + 1} : Set ℚ[X]))) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ[X] ⧸ Ideal.span ({X ^ 2 + 1} : Set ℚ[X]))))

theorem ratQuadPlusHom_def : ratQuadPlusHom =
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ[X] ⧸ Ideal.span ({X ^ 2 + 1} : Set ℚ[X])))) :=
  (rfl)

/-- `Spec (ℚ[X] / (X^2 + 1))` is nonempty. -/
instance instNonemptySpecRatQuadPlus :
    Nonempty (Spec (.of (ℚ[X] ⧸ Ideal.span ({X ^ 2 + 1} : Set ℚ[X])))) := by
  have : Nontrivial (ℚ[X] ⧸ Ideal.span ({X ^ 2 + 1} : Set ℚ[X])) := by
    change Nontrivial (AdjoinRoot (X ^ 2 + 1 : ℚ[X])); infer_instance
  exact PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance

/-- `Spec (ℚ[X] / (X^2 + 1))` has no `ℚ`-rational points despite being nonempty. -/
instance instIsEmptyRationalPointRatQuadPlusHom : IsEmpty (ratQuadPlusHom.RationalPoint ℚ) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨r, hr⟩ := quotSpanSingletonAlgHomEquiv (X ^ 2 + 1 : ℚ[X])
    (rationalPointSpecEquivAlgHom x)
  simp only [map_add, map_pow, aeval_X, map_one] at hr; linarith [sq_nonneg r]

/-- The `ℚ`-rational point count of `Spec (ℚ[X] / (X^2 + 1))` over `Spec ℚ` is `0`. -/
theorem numberOfRationalPoints_ratQuadPlusHom_rat :
    ratQuadPlusHom.numberOfRationalPoints ℚ = 0 := by
  rw [← natCard_rationalPoint]; exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

/-- Over `AdjoinRoot (X^2 + 1 : ℚ[X])`, `Spec (ℚ[X] / (X^2 + 1))` has `[Nontrivial]` rational
points. -/
instance instNontrivialRationalPointRatQuadPlusHomAdjoinRoot :
    Nontrivial (ratQuadPlusHom.RationalPoint (AdjoinRoot (X ^ 2 + 1 : ℚ[X]))) := by
  have : CharZero (AdjoinRoot (X ^ 2 + 1 : ℚ[X])) :=
    (RingHom.charZero_iff (algebraMap ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X]))).injective).mp inferInstance
  let i : AdjoinRoot (X ^ 2 + 1 : ℚ[X]) := AdjoinRoot.root (X ^ 2 + 1 : ℚ[X])
  have hi : aeval i (X ^ 2 + 1 : ℚ[X]) = 0 :=
    (AdjoinRoot.aeval_eq (X ^ 2 + 1 : ℚ[X])).trans AdjoinRoot.mk_self
  have hnegi : aeval (-i) (X ^ 2 + 1 : ℚ[X]) = 0 := by
    have h1 : aeval (-i) (X ^ 2 + 1 : ℚ[X]) = (-i) ^ 2 + 1 := by simp
    have h2 : aeval i (X ^ 2 + 1 : ℚ[X]) = i ^ 2 + 1 := by simp
    rw [h1, neg_sq, ← h2, hi]
  have hne : i ≠ -i := fun h ↦ by
    have h2 : (2 : AdjoinRoot (X ^ 2 + 1 : ℚ[X])) * i = 0 := by linear_combination h
    rw [(mul_eq_zero.mp h2).resolve_left two_ne_zero] at hi; simp at hi
  let e := (rationalPointSpecEquivAlgHom (k := ℚ)
    (A := ℚ[X] ⧸ Ideal.span ({X ^ 2 + 1} : Set ℚ[X]))
    (L := AdjoinRoot (X ^ 2 + 1 : ℚ[X]))).trans (quotSpanSingletonAlgHomEquiv (X ^ 2 + 1 : ℚ[X]))
  exact ⟨e.symm ⟨i, hi⟩, e.symm ⟨-i, hnegi⟩,
    fun h ↦ hne (congrArg Subtype.val (e.symm.injective h))⟩

/-- Scalar extension from `ℚ` to `AdjoinRoot (X^2 + 1 : ℚ[X])` on `Spec (ℚ[X] / (X^2 + 1))` is
strictly non-surjective. -/
theorem not_surjective_extendScalars_ratQuadPlusHom :
    ¬ Function.Surjective (RationalPoint.extendScalars
      (Algebra.ofId ℚ (AdjoinRoot (X ^ 2 + 1 : ℚ[X]))) (a := ratQuadPlusHom)) := by
  intro hsurj
  obtain ⟨p, _⟩ := exists_pair_ne (ratQuadPlusHom.RationalPoint (AdjoinRoot (X ^ 2 + 1 : ℚ[X])))
  obtain ⟨q, _⟩ := hsurj p; exact isEmptyElim q

/-- Structure morphism `Spec (.of (ℚ[X] / (X^2 - 1))) ⟶ Spec (.of ℚ)`. -/
def ratQuadMinusHom :
    Spec (.of (ℚ[X] ⧸ Ideal.span ({X ^ 2 - 1} : Set ℚ[X]))) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ[X] ⧸ Ideal.span ({X ^ 2 - 1} : Set ℚ[X]))))

theorem ratQuadMinusHom_def : ratQuadMinusHom =
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ[X] ⧸ Ideal.span ({X ^ 2 - 1} : Set ℚ[X])))) :=
  (rfl)

/-- Canonical bijection between `ℚ`-rational points of `Spec (ℚ[X] / (X^2 - 1))` and `Bool`. -/
def rationalPointRatQuadMinusEquivBool : ratQuadMinusHom.RationalPoint ℚ ≃ Bool :=
  (rationalPointSpecEquivAlgHom (k := ℚ)
    (A := ℚ[X] ⧸ Ideal.span ({X ^ 2 - 1} : Set ℚ[X])) (L := ℚ)).trans <|
    (quotSpanSingletonAlgHomEquiv (X ^ 2 - 1 : ℚ[X])).trans
      { toFun r := decide (r.val = 1)
        invFun b := if b then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩
        left_inv := by
          rintro ⟨r, hr⟩
          have hr' : r ^ 2 - 1 = 0 := by simpa [map_sub, map_pow] using hr
          rcases mul_eq_zero.mp (by linear_combination hr' : (r - 1) * (r + 1) = 0) |>.imp
            sub_eq_zero.mp add_eq_zero_iff_eq_neg.mp with rfl | rfl
          · simp
          · simp [show (-1 : ℚ) ≠ 1 by norm_num]
        right_inv := fun b ↦ by cases b <;> simp [show (-1 : ℚ) ≠ 1 by norm_num] }

/-- `ratQuadMinusHom.RationalPoint ℚ` is `[Nontrivial]`. -/
instance instNontrivialRationalPointRatQuadMinusHom :
    Nontrivial (ratQuadMinusHom.RationalPoint ℚ) :=
  rationalPointRatQuadMinusEquivBool.symm.injective.nontrivial

/-- `Spec (.of (ℚ[X] / (X^2 - 1)))` has `[Nontrivial]` underlying carrier. -/
instance instNontrivialSpecRatQuadMinus :
    Nontrivial (Spec (.of (ℚ[X] ⧸ Ideal.span ({X ^ 2 - 1} : Set ℚ[X])))) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (ratQuadMinusHom.RationalPoint ℚ)
  exact ⟨x.hom (IsLocalRing.closedPoint ℚ), y.hom (IsLocalRing.closedPoint ℚ),
    fun h ↦ hxy (RationalPoint.eq_iff_closedPoint_eq.mpr h)⟩

/-- The `ℚ`-rational point count of `Spec (ℚ[X] / (X^2 - 1))` over `Spec ℚ` equals `2`. -/
theorem numberOfRationalPoints_ratQuadMinusHom_rat :
    ratQuadMinusHom.numberOfRationalPoints ℚ = 2 := by
  rw [← natCard_rationalPoint, Nat.card_congr rationalPointRatQuadMinusEquivBool]; simp
end Witnesses
end AlgebraicGeometry
