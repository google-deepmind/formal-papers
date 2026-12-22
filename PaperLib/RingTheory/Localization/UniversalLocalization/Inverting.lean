module

public import PaperLib.RingTheory.Localization.UniversalLocalization.FreeExtension
public import Mathlib.RingTheory.Localization.Defs

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Cohn's Universal $S$-Inverting Rings

For a (not necessarily commutative) unital ring `A` and an arbitrary subset `S : Set A`, this
module constructs Cohn's universal $S$-inverting ring `PaperLib.Ring.Inverting A S` (often denoted
`A⟨S⁻¹⟩` or `A_S`), obtained from the universal free `A`-ring `PaperLib.Ring.FreeExtension A S` by
imposing two-sided inverse relations `s * s⁻¹ = 1` and `s⁻¹ * s = 1` for every `s ∈ S`.

Unlike Ore localization, `PaperLib.Ring.Inverting A S` exists unconditionally without any Ore,
denominator, or multiplicative-closure assumptions on `S`, and represents the functor of ring
homomorphisms `f : A →+* B` sending every element of `S` to a two-sided unit in `B`. Because
two-sided inverses in any associative ring are unique, `PaperLib.Ring.Inverting.of S` is an
epimorphism in the category of rings (`PaperLib.Ring.Inverting.hom_ext`). Over a commutative base
ring `R`, `PaperLib.Ring.Inverting R S` is automatically commutative
(`PaperLib.Ring.Inverting.instCommRing`), and for a submonoid `M : Submonoid R` it is canonically
isomorphic to `Localization M` (`PaperLib.Ring.Inverting.ringEquivLocalization`). All results are
proved under standard Lean axioms.

## Main declarations

* `PaperLib.Ring.InvertingRel`: the generating two-sided inverse relations on
  `PaperLib.Ring.FreeExtension A S`.
* `PaperLib.Ring.Inverting`: Cohn's universal $S$-inverting ring `A_S`.
* `PaperLib.Ring.Inverting.of`, `PaperLib.Ring.Inverting.inv`, `PaperLib.Ring.Inverting.unitOfMem`,
  `PaperLib.Ring.Inverting.isUnit_of`: canonical ring homomorphism `A →+* Inverting A S` and
  formal inverses of elements of `S`.
* `PaperLib.Ring.Inverting.hom_ext`, `PaperLib.Ring.Inverting.lift`,
  `PaperLib.Ring.Inverting.liftEquiv`: epimorphism uniqueness and the universal property of
  `Inverting A S`.
* `PaperLib.Ring.Inverting.induction_on`: structural ring induction on `Inverting A S`.
* `PaperLib.Ring.Inverting.map`, `PaperLib.Ring.Inverting.mapOfSubset`,
  `PaperLib.Ring.Inverting.ringEquivOfForallIsUnit`,
  `PaperLib.Ring.Inverting.subsingleton_of_zero_mem`: functoriality, subset monotonicity,
  isomorphism when `S` already consists of units, and collapse when `0 ∈ S`.
* `PaperLib.Ring.Inverting.instCommRing`, `PaperLib.Ring.Inverting.ringEquivLocalization`:
  commutativity over commutative base rings and canonical isomorphism
  `Inverting R (M : Set R) ≃+* Localization M`.
* `PaperLib.Ring.Inverting.subsingleton_matrix_single_zero_zero`: rank-one idempotent collapse
  witness at `E₀₀` in `M₂(ℤ)` (complementing the faithful noncommutative localization of `M₂(ℤ)`
  at `2`).

## References

* P. M. Cohn, *Skew Fields: Theory of General Division Rings*, Cambridge University Press, 1995,
  `doi:10.1017/cbo9781139087193`.
* A. H. Schofield, *Representations of Rings over Skew Fields*, Cambridge University Press, 1985,
  `doi:10.1017/cbo9780511661914`.
* L. Angeleri Hügel and M. Archetti, *Tilting modules and universal localization*, Forum Math.
  2010, `doi:10.1515/form.2011.080`.
* A. V. Stepanov, *Structure of Chevalley groups over rings via universal localization*, J. Algebra
  2015, `doi:10.1016/j.jalgebra.2015.11.031`.
* Masood Aryapoor, *Noncommutative Henselizations*, arXiv:2101.08098 (2021) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

universe u v w

namespace PaperLib.Ring

/-! ### Construction of `Inverting` -/

/-- Generating two-sided inverse relation on `FreeExtension A S` imposing `s * x_s = 1` and
`x_s * s = 1` for every `s : S`. -/
inductive InvertingRel (A : Type u) [Ring A] (S : Set A) :
    FreeExtension A S → FreeExtension A S → Prop
  /-- Right-inverse relation `ofRing s * ofVar s = 1` for `s ∈ S`. -/
  | mul_inv (s : S) : InvertingRel A S (FreeExtension.ofRing s.val * FreeExtension.ofVar s) 1
  /-- Left-inverse relation `ofVar s * ofRing s = 1` for `s ∈ S`. -/
  | inv_mul (s : S) : InvertingRel A S (FreeExtension.ofVar s * FreeExtension.ofRing s.val) 1

/-- Cohn's universal $S$-inverting ring `A_S`, freely adjoining two-sided inverses for all elements
of `S : Set A` to a (not necessarily commutative) unital ring `A`. -/
@[expose]
def Inverting (A : Type u) [Ring A] (S : Set A) : Type u :=
  RingQuot (InvertingRel A S)
deriving Ring, Inhabited

namespace Inverting

section Basic

variable {A : Type u} [Ring A]

/-- The canonical quotient projection `FreeExtension A S →+* Inverting A S`. -/
def mkHom (S : Set A) : FreeExtension A S →+* Inverting A S :=
  RingQuot.mkRingHom (InvertingRel A S)

theorem mkHom_def (S : Set A) :
    mkHom S = RingQuot.mkRingHom (InvertingRel A S) := by
  rfl

/-- The canonical localization ring homomorphism `A →+* Inverting A S`. -/
def of (S : Set A) : A →+* Inverting A S :=
  (mkHom S).comp FreeExtension.ofRing

theorem of_def (S : Set A) :
    of S = (mkHom S).comp FreeExtension.ofRing := by
  rfl

/-- The formal two-sided inverse in `Inverting A S` attached to `s : S`. -/
def inv {S : Set A} (s : S) : Inverting A S :=
  mkHom S (FreeExtension.ofVar s)

theorem inv_def {S : Set A} (s : S) :
    inv s = mkHom S (FreeExtension.ofVar s) := by
  rfl

@[simp, grind =]
theorem of_mul_inv {S : Set A} (s : S) :
    of S s.val * inv s = 1 := by
  calc
    of S s.val * inv s = mkHom S (FreeExtension.ofRing s.val * FreeExtension.ofVar s) :=
      (map_mul (mkHom S) _ _).symm
    _ = mkHom S 1 := RingQuot.mkRingHom_rel (InvertingRel.mul_inv s)
    _ = 1 := map_one (mkHom S)

@[simp, grind =]
theorem inv_mul_of {S : Set A} (s : S) :
    inv s * of S s.val = 1 := by
  calc
    inv s * of S s.val = mkHom S (FreeExtension.ofVar s * FreeExtension.ofRing s.val) :=
      (map_mul (mkHom S) _ _).symm
    _ = mkHom S 1 := RingQuot.mkRingHom_rel (InvertingRel.inv_mul s)
    _ = 1 := map_one (mkHom S)

/-- Bundled unit in `(Inverting A S)ˣ` corresponding to an element `s ∈ S`. -/
def unitOfMem {S : Set A} {s : A} (hs : s ∈ S) : (Inverting A S)ˣ where
  val := of S s
  inv := inv ⟨s, hs⟩
  val_inv := of_mul_inv ⟨s, hs⟩
  inv_val := inv_mul_of ⟨s, hs⟩

theorem unitOfMem_def {S : Set A} {s : A} (hs : s ∈ S) :
    unitOfMem hs =
      ⟨of S s, inv ⟨s, hs⟩, of_mul_inv ⟨s, hs⟩, inv_mul_of ⟨s, hs⟩⟩ := by
  rfl

@[simp, grind =]
theorem val_unitOfMem {S : Set A} {s : A} (hs : s ∈ S) :
    (unitOfMem hs : Inverting A S) = of S s := by
  rfl

@[simp, grind =]
theorem val_inv_unitOfMem {S : Set A} {s : A} (hs : s ∈ S) :
    (↑(unitOfMem hs)⁻¹ : Inverting A S) = inv ⟨s, hs⟩ := by
  rfl

/-- Every element `s ∈ S` becomes a unit under `of S : A →+* Inverting A S`. -/
theorem isUnit_of {S : Set A} {s : A} (hs : s ∈ S) :
    IsUnit (of S s) :=
  (unitOfMem hs).isUnit

/-- Structural ring induction on `Inverting A S`: any predicate containing `0`, `1`, all images
`of S a`, and all formal inverses `inv s`, and closed under `+`, `-`, and `*`, holds throughout
`Inverting A S`. -/
@[elab_as_elim]
theorem induction_on {S : Set A} {motive : Inverting A S → Prop} (z : Inverting A S)
    (zero : motive 0) (one : motive 1)
    (of : ∀ a : A, motive (Inverting.of S a))
    (inv : ∀ s : S, motive (Inverting.inv s))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (neg : ∀ x, motive x → motive (-x))
    (mul : ∀ x y, motive x → motive y → motive (x * y)) :
    motive z := by
  let R₀ : Subring (Inverting A S) :=
    { carrier := {w | motive w}
      mul_mem' := mul _ _
      one_mem' := one
      add_mem' := add _ _
      zero_mem' := zero
      neg_mem' := neg _ }
  let f₀ : FreeExtension A S →+* R₀ :=
    FreeExtension.lift ((Inverting.of S).codRestrict R₀ of) (fun s ↦ ⟨Inverting.inv s, inv s⟩)
  have hf₀ : ∀ ⦃x y : FreeExtension A S⦄, InvertingRel A S x y → f₀ x = f₀ y := by
    rintro _ _ (⟨s⟩ | ⟨s⟩) <;> apply Subtype.ext <;> simp [f₀]
  let g : Inverting A S →+* R₀ := RingQuot.lift ⟨f₀, hf₀⟩
  have hg : R₀.subtype.comp g = RingHom.id (Inverting A S) := by
    apply RingQuot.ringQuot_ext
    ext a
    · calc
        (R₀.subtype.comp g) (mkHom S (FreeExtension.ofRing a))
            = R₀.subtype (f₀ (FreeExtension.ofRing a)) :=
              congr_arg R₀.subtype (RingQuot.lift_mkRingHom_apply f₀ hf₀ _)
        _ = Inverting.of S a := by simp [f₀]
        _ = (RingHom.id (Inverting A S)) (mkHom S (FreeExtension.ofRing a)) := by
              rw [RingHom.id_apply, of_def, RingHom.comp_apply]
    · calc
        (R₀.subtype.comp g) (mkHom S (FreeExtension.ofVar a))
            = R₀.subtype (f₀ (FreeExtension.ofVar a)) :=
              congr_arg R₀.subtype (RingQuot.lift_mkRingHom_apply f₀ hf₀ _)
        _ = Inverting.inv a := by simp [f₀]
        _ = (RingHom.id (Inverting A S)) (mkHom S (FreeExtension.ofVar a)) := by
              rw [RingHom.id_apply, ← inv_def]
  have hz : R₀.subtype (g z) = z := DFunLike.congr_fun hg z
  exact hz ▸ (g z).property

end Basic

/-! ### Universal property and epimorphism uniqueness -/

section Universal

variable {A : Type u} [Ring A] {B : Type v} [Ring B]

/-- Epimorphism property of `Inverting.of S`: two ring homomorphisms out of `Inverting A S` are
equal as soon as their compositions with `of S : A →+* Inverting A S` agree. -/
@[ext]
theorem hom_ext {S : Set A} {g₁ g₂ : Inverting A S →+* B}
    (h : g₁.comp (of S) = g₂.comp (of S)) :
    g₁ = g₂ := by
  apply RingQuot.ringQuot_ext
  ext a
  · exact DFunLike.congr_fun h a
  · change g₁ (inv a) = g₂ (inv a)
    have ha : g₁ (of S a.val) = g₂ (of S a.val) := DFunLike.congr_fun h a.val
    have h₁ : g₁ (inv a) * g₁ (of S a.val) = 1 := by
      rw [← map_mul, inv_mul_of, map_one]
    have h₂ : g₂ (of S a.val) * g₂ (inv a) = 1 := by
      rw [← map_mul, of_mul_inv, map_one]
    calc
      g₁ (inv a) = g₁ (inv a) * (g₂ (of S a.val) * g₂ (inv a)) := by rw [h₂, mul_one]
      _ = (g₁ (inv a) * g₁ (of S a.val)) * g₂ (inv a) := by rw [← ha, mul_assoc]
      _ = g₂ (inv a) := by rw [h₁, one_mul]

/-- Universal property of `Inverting A S`: any ring homomorphism `f : A →+* B` mapping every element
of `S` to a unit in `B` factors through a ring homomorphism `Inverting A S →+* B`. -/
def lift {S : Set A} (f : A →+* B) (hf : ∀ s ∈ S, IsUnit (f s)) :
    Inverting A S →+* B :=
  RingQuot.lift
    ⟨FreeExtension.lift f (fun s ↦ ↑(hf s.val s.property).unit⁻¹), by
      rintro _ _ (⟨s⟩ | ⟨s⟩) <;> simp⟩

theorem lift_def {S : Set A} (f : A →+* B) (hf : ∀ s ∈ S, IsUnit (f s)) :
    lift f hf =
      RingQuot.lift
        ⟨FreeExtension.lift f (fun s ↦ ↑(hf s.val s.property).unit⁻¹), by
          rintro _ _ (⟨s⟩ | ⟨s⟩) <;> simp⟩ := by
  rfl

@[simp, grind =]
theorem lift_of {S : Set A} (f : A →+* B) (hf : ∀ s ∈ S, IsUnit (f s)) (a : A) :
    lift f hf (of S a) = f a :=
  (RingQuot.lift_mkRingHom_apply _ _ _).trans (by simp)

@[simp, grind =]
theorem lift_inv {S : Set A} (f : A →+* B) (hf : ∀ s ∈ S, IsUnit (f s)) (s : S) :
    lift f hf (inv s) = ↑(hf s.val s.property).unit⁻¹ :=
  (RingQuot.lift_mkRingHom_apply _ _ _).trans (by simp)

@[simp]
theorem lift_comp_of {S : Set A} (f : A →+* B) (hf : ∀ s ∈ S, IsUnit (f s)) :
    (lift f hf).comp (of S) = f := by
  ext a
  simp

/-- Uniqueness of the universal factorization through `Inverting A S`. -/
theorem lift_unique {S : Set A} {f : A →+* B} (hf : ∀ s ∈ S, IsUnit (f s))
    {g : Inverting A S →+* B} (hg : g.comp (of S) = f) :
    g = lift f hf := by
  ext a
  simpa using DFunLike.congr_fun hg a

/-- Existence and uniqueness of the factorization of an $S$-inverting ring homomorphism
`f : A →+* B` through `of S : A →+* Inverting A S`. -/
theorem existsUnique_lift {S : Set A} (f : A →+* B) (hf : ∀ s ∈ S, IsUnit (f s)) :
    ∃! g : Inverting A S →+* B, g.comp (of S) = f :=
  ⟨lift f hf, lift_comp_of f hf, fun _ hg ↦ lift_unique hf hg⟩

@[simp]
theorem lift_of_self (S : Set A) (h : ∀ s ∈ S, IsUnit (of S s)) :
    lift (of S) h = RingHom.id (Inverting A S) := by
  ext a
  simp

/-- Postcomposing `lift f hf` with `g : B →+* C` yields `lift (g.comp f) _`. -/
theorem comp_lift {C : Type w} [Ring C] {S : Set A} (g : B →+* C)
    (f : A →+* B) (hf : ∀ s ∈ S, IsUnit (f s)) :
    g.comp (lift f hf) = lift (g.comp f) (fun s hs ↦ (hf s hs).map g) := by
  ext a
  simp

/-- Bundled equivalence between $S$-inverting ring homomorphisms
`{f : A →+* B // ∀ s ∈ S, IsUnit (f s)}` and ring homomorphisms `Inverting A S →+* B`. -/
noncomputable def liftEquiv (S : Set A) :
    {f : A →+* B // ∀ s ∈ S, IsUnit (f s)} ≃ (Inverting A S →+* B) where
  toFun f := lift f.val f.property
  invFun g := ⟨g.comp (of S), fun _ hs ↦ (isUnit_of hs).map g⟩
  left_inv f := by ext a; simp
  right_inv g := by ext a; simp

@[simp]
theorem liftEquiv_apply {S : Set A} (f : {f : A →+* B // ∀ s ∈ S, IsUnit (f s)}) :
    liftEquiv S f = lift f.val f.property := by
  rfl

@[simp]
theorem liftEquiv_symm_apply {S : Set A} (g : Inverting A S →+* B) :
    (liftEquiv S).symm g = ⟨g.comp (of S), fun _ hs ↦ (isUnit_of hs).map g⟩ := by
  rfl

end Universal

/-! ### Functoriality, subset monotonicity, and elementary collapses -/

section Functoriality

/-- Functorial ring homomorphism `Inverting A S →+* Inverting A' S'` induced by `f : A →+* A'`
mapping `S` into `S'`. -/
noncomputable def map {A : Type u} [Ring A] {A' : Type v} [Ring A']
    {S : Set A} {S' : Set A'} (f : A →+* A') (hf : ∀ s ∈ S, f s ∈ S') :
    Inverting A S →+* Inverting A' S' :=
  lift ((of S').comp f) (fun s hs ↦ isUnit_of (hf s hs))

theorem map_def {A : Type u} [Ring A] {A' : Type v} [Ring A']
    {S : Set A} {S' : Set A'} (f : A →+* A') (hf : ∀ s ∈ S, f s ∈ S') :
    map f hf = lift ((of S').comp f) (fun s hs ↦ isUnit_of (hf s hs)) := by
  rfl

@[simp, grind =]
theorem map_of {A : Type u} [Ring A] {A' : Type v} [Ring A']
    {S : Set A} {S' : Set A'} (f : A →+* A') (hf : ∀ s ∈ S, f s ∈ S') (a : A) :
    map f hf (of S a) = of S' (f a) := by
  simp [map_def]

@[simp]
theorem map_comp_of {A : Type u} [Ring A] {A' : Type v} [Ring A']
    {S : Set A} {S' : Set A'} (f : A →+* A') (hf : ∀ s ∈ S, f s ∈ S') :
    (map f hf).comp (of S) = (of S').comp f := by
  ext a
  simp

@[simp]
theorem map_id {A : Type u} [Ring A] (S : Set A) :
    map (RingHom.id A) (fun _ hs ↦ hs : ∀ s ∈ S, s ∈ S) = RingHom.id (Inverting A S) := by
  ext a
  simp

@[simp]
theorem map_comp {A : Type u} [Ring A] {A' : Type v} [Ring A'] {A'' : Type w} [Ring A'']
    {S : Set A} {S' : Set A'} {S'' : Set A''}
    (f₂ : A' →+* A'') (hf₂ : ∀ s ∈ S', f₂ s ∈ S'')
    (f₁ : A →+* A') (hf₁ : ∀ s ∈ S, f₁ s ∈ S') :
    (map f₂ hf₂).comp (map f₁ hf₁) = map (f₂.comp f₁) (fun s hs ↦ hf₂ (f₁ s) (hf₁ s hs)) := by
  ext a
  simp

@[simp]
theorem map_map {A : Type u} [Ring A] {A' : Type v} [Ring A'] {A'' : Type w} [Ring A'']
    {S : Set A} {S' : Set A'} {S'' : Set A''}
    (f₂ : A' →+* A'') (hf₂ : ∀ s ∈ S', f₂ s ∈ S'')
    (f₁ : A →+* A') (hf₁ : ∀ s ∈ S, f₁ s ∈ S') (z : Inverting A S) :
    map f₂ hf₂ (map f₁ hf₁ z) = map (f₂.comp f₁) (fun s hs ↦ hf₂ (f₁ s) (hf₁ s hs)) z :=
  DFunLike.congr_fun (map_comp f₂ hf₂ f₁ hf₁) z

/-- Canonical transition ring homomorphism `Inverting A S →+* Inverting A T` associated to an
inclusion `S ⊆ T`. -/
noncomputable def mapOfSubset {A : Type u} [Ring A] {S T : Set A} (hST : S ⊆ T) :
    Inverting A S →+* Inverting A T :=
  map (RingHom.id A) (fun _ hs ↦ hST hs)

theorem mapOfSubset_def {A : Type u} [Ring A] {S T : Set A} (hST : S ⊆ T) :
    mapOfSubset hST = map (RingHom.id A) (fun _ hs ↦ hST hs) := by
  rfl

@[simp, grind =]
theorem mapOfSubset_of {A : Type u} [Ring A] {S T : Set A} (hST : S ⊆ T) (a : A) :
    mapOfSubset hST (of S a) = of T a := by
  simp [mapOfSubset_def]

@[simp]
theorem mapOfSubset_comp_of {A : Type u} [Ring A] {S T : Set A} (hST : S ⊆ T) :
    (mapOfSubset hST).comp (of S) = of T := by
  ext a
  simp

@[simp]
theorem mapOfSubset_rfl {A : Type u} [Ring A] (S : Set A) :
    mapOfSubset (Set.Subset.rfl : S ⊆ S) = RingHom.id (Inverting A S) := by
  ext a
  simp

@[simp]
theorem mapOfSubset_trans {A : Type u} [Ring A] {S T U : Set A} (hST : S ⊆ T) (hTU : T ⊆ U) :
    (mapOfSubset hTU).comp (mapOfSubset hST) = mapOfSubset (hST.trans hTU) := by
  ext a
  simp

/-- When every element of `S` is already a unit in `A`, `of S` is a ring isomorphism
`A ≃+* Inverting A S`. -/
noncomputable def ringEquivOfForallIsUnit {A : Type u} [Ring A] {S : Set A}
    (hS : ∀ s ∈ S, IsUnit s) :
    A ≃+* Inverting A S :=
  RingEquiv.ofRingHom
    (of S)
    (lift (RingHom.id A) hS)
    (by ext a; simp)
    (by ext a; simp)

@[simp, grind =]
theorem ringEquivOfForallIsUnit_apply {A : Type u} [Ring A] {S : Set A}
    (hS : ∀ s ∈ S, IsUnit s) (a : A) :
    ringEquivOfForallIsUnit hS a = of S a := by
  rfl

@[simp, grind =]
theorem ringEquivOfForallIsUnit_symm_of {A : Type u} [Ring A] {S : Set A}
    (hS : ∀ s ∈ S, IsUnit s) (a : A) :
    (ringEquivOfForallIsUnit hS).symm (of S a) = a := by
  simp [ringEquivOfForallIsUnit]

/-- Inverting the empty set leaves any ring `A` canonically unchanged. -/
noncomputable def ringEquivEmpty (A : Type u) [Ring A] : A ≃+* Inverting A ∅ :=
  ringEquivOfForallIsUnit (by simp)

@[simp, grind =]
theorem ringEquivEmpty_apply {A : Type u} [Ring A] (a : A) :
    ringEquivEmpty A a = of ∅ a := by
  rfl

@[simp, grind =]
theorem ringEquivEmpty_symm_of {A : Type u} [Ring A] (a : A) :
    (ringEquivEmpty A).symm (of ∅ a) = a := by
  simp [ringEquivEmpty]

/-- If `0 ∈ S`, then `Inverting A S` collapses to the zero ring (`Subsingleton`). -/
theorem subsingleton_of_zero_mem {A : Type u} [Ring A] {S : Set A} (h0 : (0 : A) ∈ S) :
    Subsingleton (Inverting A S) := by
  refine subsingleton_of_zero_eq_one ?_
  have hmul : of S 0 * inv ⟨0, h0⟩ = 1 := of_mul_inv ⟨0, h0⟩
  simpa using hmul

/-- Over a subsingleton base ring `A`, `Inverting A S` is subsingleton. -/
instance instSubsingleton {A : Type u} [Ring A] [Subsingleton A] {S : Set A} :
    Subsingleton (Inverting A S) := by
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_zero (of S), ← map_one (of S), Subsingleton.elim (0 : A) 1]

end Functoriality

/-! ### Commutative base rings and bridge to `Localization` -/

section CommRing

variable {R : Type u} [CommRing R]

private lemma commute_of_of (S : Set R) (a b : R) :
    Commute (of S a) (of S b) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

private lemma commute_inv_of (S : Set R) (s : S) (a : R) :
    Commute (inv s) (of S a) := by
  rw [← val_inv_unitOfMem s.property]
  exact (commute_of_of S s.val a).units_inv_left

private lemma commute_inv_inv (S : Set R) (s t : S) :
    Commute (inv s) (inv t) := by
  rw [← val_inv_unitOfMem s.property]
  exact (commute_inv_of S t s.val).symm.units_inv_left

private lemma commute_of_left (S : Set R) (a : R) (y : Inverting R S) :
    Commute (of S a) y := by
  induction y using Inverting.induction_on with
  | zero => exact Commute.zero_right _
  | one => exact Commute.one_right _
  | of b => exact commute_of_of S a b
  | inv t => exact (commute_inv_of S t a).symm
  | add _ _ hx hy => exact hx.add_right hy
  | neg _ hx => exact hx.neg_right
  | mul _ _ hx hy => exact hx.mul_right hy

private lemma commute_inv_left (S : Set R) (s : S) (y : Inverting R S) :
    Commute (inv s) y := by
  induction y using Inverting.induction_on with
  | zero => exact Commute.zero_right _
  | one => exact Commute.one_right _
  | of b => exact commute_inv_of S s b
  | inv t => exact commute_inv_inv S s t
  | add _ _ hx hy => exact hx.add_right hy
  | neg _ hx => exact hx.neg_right
  | mul _ _ hx hy => exact hx.mul_right hy

/-- When the base ring `R` is commutative, `Inverting R S` is commutative for every subset
`S : Set R`, because two-sided inverses of central elements are central. -/
instance instCommRing (S : Set R) : CommRing (Inverting R S) :=
  { (inferInstance : Ring (Inverting R S)) with
    mul_comm := fun x y ↦ show Commute x y by
      induction x using Inverting.induction_on with
      | zero => exact Commute.zero_left y
      | one => exact Commute.one_left y
      | of a => exact commute_of_left S a y
      | inv s => exact commute_inv_left S s y
      | add _ _ hx hy => exact hx.add_left hy
      | neg _ hx => exact hx.neg_left
      | mul _ _ hx hy => exact hx.mul_left hy }

/-- Over a commutative ring `R`, Cohn's universal localization `Inverting R (M : Set R)` at a
submonoid `M : Submonoid R` is canonically isomorphic to `Localization M`. -/
noncomputable def ringEquivLocalization (M : Submonoid R) :
    Inverting R (M : Set R) ≃+* Localization M :=
  RingEquiv.ofRingHom
    (lift (algebraMap R (Localization M))
      (fun s hs ↦ IsLocalization.map_units (Localization M) ⟨s, hs⟩))
    (IsLocalization.lift (M := M) (g := of (M : Set R)) (fun y ↦ isUnit_of y.property))
    (by
      apply IsLocalization.ringHom_ext M
      ext r
      simp)
    (by
      ext r
      simp)

theorem ringEquivLocalization_def (M : Submonoid R) :
    ringEquivLocalization M =
      RingEquiv.ofRingHom
        (lift (algebraMap R (Localization M))
          (fun s hs ↦ IsLocalization.map_units (Localization M) ⟨s, hs⟩))
        (IsLocalization.lift (M := M) (g := of (M : Set R)) (fun y ↦ isUnit_of y.property))
        (by
          apply IsLocalization.ringHom_ext M
          ext r
          simp)
        (by
          ext r
          simp) := by
  rfl

@[simp, grind =]
theorem ringEquivLocalization_of (M : Submonoid R) (r : R) :
    ringEquivLocalization M (of (M : Set R) r) = algebraMap R (Localization M) r := by
  simp [ringEquivLocalization]

@[simp, grind =]
theorem ringEquivLocalization_symm_algebraMap (M : Submonoid R) (r : R) :
    (ringEquivLocalization M).symm (algebraMap R (Localization M) r) = of (M : Set R) r := by
  simp [ringEquivLocalization]

end CommRing

/-! ### Concrete matrix witnesses -/

section Witnesses

/-- Concrete noncommutative witness on `Matrix (Fin 2) (Fin 2) ℤ`: the scalar matrix `2` is not a
unit in `Matrix (Fin 2) (Fin 2) ℤ`, becomes a unit in `Inverting (Matrix (Fin 2) (Fin 2) ℤ) {2}`,
and the canonical localization map `of {2}` is injective onto a nontrivial noncommutative ring. -/
private theorem matrix_two_inverting_witness :
    ¬ IsUnit (2 : Matrix (Fin 2) (Fin 2) ℤ) ∧
    IsUnit (of {(2 : Matrix (Fin 2) (Fin 2) ℤ)} 2) ∧
    Function.Injective (of {(2 : Matrix (Fin 2) (Fin 2) ℤ)}) ∧
    Nontrivial (Inverting (Matrix (Fin 2) (Fin 2) ℤ) {(2 : Matrix (Fin 2) (Fin 2) ℤ)}) ∧
    of {(2 : Matrix (Fin 2) (Fin 2) ℤ)} (Matrix.single 0 1 1) *
        of {(2 : Matrix (Fin 2) (Fin 2) ℤ)} (Matrix.single 1 0 1) ≠
      of {(2 : Matrix (Fin 2) (Fin 2) ℤ)} (Matrix.single 1 0 1) *
        of {(2 : Matrix (Fin 2) (Fin 2) ℤ)} (Matrix.single 0 1 1) := by
  have hnotUnit : ¬ IsUnit (2 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rintro ⟨u, hu⟩
    let v : Matrix (Fin 2) (Fin 2) ℤ := ↑u⁻¹
    have hmul : (2 : Matrix (Fin 2) (Fin 2) ℤ) * v = 1 := hu ▸ u.mul_inv
    rw [two_mul] at hmul
    have h00 : v 0 0 + v 0 0 = 1 := by
      simpa using congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hmul
    omega
  let castQ : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  have hcastUnit : ∀ s ∈ ({(2 : Matrix (Fin 2) (Fin 2) ℤ)} : Set (Matrix (Fin 2) (Fin 2) ℤ)),
      IsUnit (castQ s) := by
    rintro _ rfl
    rw [map_ofNat, ← map_ofNat (Matrix.scalar (Fin 2)) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map (Matrix.scalar (Fin 2))
  let qLift : Inverting (Matrix (Fin 2) (Fin 2) ℤ) {(2 : Matrix (Fin 2) (Fin 2) ℤ)} →+*
      Matrix (Fin 2) (Fin 2) ℚ :=
    lift castQ hcastUnit
  have hinj : Function.Injective (of {(2 : Matrix (Fin 2) (Fin 2) ℤ)}) := by
    intro M N hMN
    have hq : castQ M = castQ N := by
      simpa [qLift] using congr_arg qLift hMN
    ext i j
    exact Int.cast_injective (α := ℚ) (congr_arg (fun P ↦ P i j) hq)
  have hnoncomm :
      of {(2 : Matrix (Fin 2) (Fin 2) ℤ)} (Matrix.single 0 1 1) *
          of {(2 : Matrix (Fin 2) (Fin 2) ℤ)} (Matrix.single 1 0 1) ≠
        of {(2 : Matrix (Fin 2) (Fin 2) ℤ)} (Matrix.single 1 0 1) *
          of {(2 : Matrix (Fin 2) (Fin 2) ℤ)} (Matrix.single 0 1 1) := by
    intro hcomm
    rw [← map_mul, ← map_mul] at hcomm
    have hmat := hinj hcomm
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) hmat
    simp at h00
  exact ⟨hnotUnit, isUnit_of (Set.mem_singleton _), hinj, hinj.nontrivial, hnoncomm⟩

/-- Rank-one idempotent collapse witness on `Matrix (Fin 2) (Fin 2) ℤ`: although the elementary
idempotent `E₀₀ = Matrix.single 0 0 1` is nonzero (`0 ∉ {E₀₀}`), universally inverting `E₀₀` forces
`Inverting (Matrix (Fin 2) (Fin 2) ℤ) {E₀₀}` to collapse to the zero ring (`Subsingleton`). -/
theorem subsingleton_matrix_single_zero_zero :
    (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ) ≠ 0 ∧
    Subsingleton (Inverting (Matrix (Fin 2) (Fin 2) ℤ)
      {Matrix.single 0 0 1}) := by
  let E₀₀ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 0 1
  have hne : E₀₀ ≠ 0 := by
    intro h0
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h0
    simp [E₀₀] at h00
  refine ⟨hne, subsingleton_of_zero_eq_one ?_⟩
  let S : Set (Matrix (Fin 2) (Fin 2) ℤ) := {E₀₀}
  have hE10_mul : E₀₀ * Matrix.single 1 0 1 = 0 := by
    simp [E₀₀]
  have hof10 : of S (Matrix.single 1 0 1) = 0 := by
    calc
      of S (Matrix.single 1 0 1)
          = (inv ⟨E₀₀, rfl⟩ * of S E₀₀) * of S (Matrix.single 1 0 1) := by
            rw [inv_mul_of ⟨E₀₀, rfl⟩, one_mul]
      _ = inv ⟨E₀₀, rfl⟩ * of S (E₀₀ * Matrix.single 1 0 1) := by
            rw [mul_assoc, ← map_mul]
      _ = 0 := by rw [hE10_mul, map_zero, mul_zero]
  have hE00_decomp : Matrix.single 0 1 (1 : ℤ) * Matrix.single 1 0 1 = E₀₀ := by
    simp [E₀₀]
  have hofE00 : of S E₀₀ = 0 := by
    rw [← hE00_decomp, map_mul, hof10, mul_zero]
  have hunit := of_mul_inv (⟨E₀₀, rfl⟩ : S)
  simpa [hofE00] using hunit

end Witnesses

end Inverting

end PaperLib.Ring
