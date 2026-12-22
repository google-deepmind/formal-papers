module

public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.FreeRing

import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Universal Free Noncommutative Ring Extensions

For a (not necessarily commutative) unital ring `A` and an arbitrary indexing type `X`, this module
constructs the universal free `A`-ring `PaperLib.Ring.FreeExtension A X` (classically denoted
`A⟨X⟩`), obtained by freely adjoining a family of noncommuting indeterminates indexed by `X`
without imposing any commutativity relations either among the indeterminates or between the
indeterminates and `A`.

To avoid universe inflation when adjoining a `Type 0` or `Type u` variable set to `A : Type u`,
`PaperLib.Ring.FreeExtension A X : Type (max u v)` is defined as
`RingQuot (PaperLib.Ring.FreeExtensionRel A X)` over `FreeRing (ULift.{v} A ⊕ ULift.{u} X)`.

## Main declarations

* `PaperLib.Ring.FreeExtensionRel`: the generating ring relations identifying the formal generators
  from `A` with `0`, `1`, addition, and multiplication in `A`.
* `PaperLib.Ring.FreeExtension`: the universal free noncommutative `A`-ring `A⟨X⟩`.
* `PaperLib.Ring.FreeExtension.ofRing`, `PaperLib.Ring.FreeExtension.ofVar`: the canonical
  coefficient ring homomorphism `A →+* FreeExtension A X` and variable inclusion
  `X → FreeExtension A X`.
* `PaperLib.Ring.FreeExtension.lift`, `PaperLib.Ring.FreeExtension.liftEquiv`,
  `PaperLib.Ring.FreeExtension.hom_ext`: the universal property identifying ring homomorphisms
  `FreeExtension A X →+* B` with pairs `(A →+* B) × (X → B)`.
* `PaperLib.Ring.FreeExtension.induction_on`: structural ring induction on `FreeExtension A X`.
* `PaperLib.Ring.FreeExtension.map`: functoriality in both the base ring and the variable set.
* `PaperLib.Ring.FreeExtension.intRingEquiv`, `PaperLib.Ring.FreeExtension.ringEquivOfIsEmpty`:
  canonical ring isomorphisms `FreeExtension ℤ X ≃+* FreeRing X` and `FreeExtension A X ≃+* A` for
  empty `X`.
* `PaperLib.Ring.FreeExtension.ofRing_matrix_single_mul_ofVar_ne`,
  `PaperLib.Ring.FreeExtension.ofVar_true_mul_ofVar_false_ne`: concrete witnesses showing that
  adjoined indeterminates commute neither with coefficients from `A` nor with one another.

## References

* P. M. Cohn, *Skew Fields: Theory of General Division Rings*, Cambridge University Press, 1995,
  `doi:10.1017/cbo9781139087193`.
* A. H. Schofield, *Representations of Rings over Skew Fields*, Cambridge University Press, 1985,
  `doi:10.1017/cbo9780511661914`.
* N. Bourbaki, *Algebra I. Chapters 1--3*, Springer-Verlag, 1998, ISBN `3-540-64243-9`.
* Masood Aryapoor, *Noncommutative Henselizations*, arXiv:2101.08098 (2021) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

universe u v w u' v'

namespace PaperLib.Ring

/-! ### Construction of `FreeExtension` -/

/-- Generating relation on `FreeRing (ULift.{v} A ⊕ ULift.{u} X)` identifying the formal left
summand generators with the zero, one, addition, and multiplication of the ring `A`. -/
inductive FreeExtensionRel (A : Type u) [Ring A] (X : Type v) :
    FreeRing (ULift.{v} A ⊕ ULift.{u} X) → FreeRing (ULift.{v} A ⊕ ULift.{u} X) → Prop
  /-- Identifies the formal generator `0 : A` with `0`. -/
  | map_zero : FreeExtensionRel A X (FreeRing.of (Sum.inl ⟨0⟩)) 0
  /-- Identifies the formal generator `1 : A` with `1`. -/
  | map_one : FreeExtensionRel A X (FreeRing.of (Sum.inl ⟨1⟩)) 1
  /-- Identifies the formal generator `a + b` with the sum of the formal generators `a` and `b`. -/
  | map_add (a b : A) :
      FreeExtensionRel A X (FreeRing.of (Sum.inl ⟨a + b⟩))
        (FreeRing.of (Sum.inl ⟨a⟩) + FreeRing.of (Sum.inl ⟨b⟩))
  /-- Identifies the formal generator `a * b` with the product of the formal generators `a` and
  `b`. -/
  | map_mul (a b : A) :
      FreeExtensionRel A X (FreeRing.of (Sum.inl ⟨a * b⟩))
        (FreeRing.of (Sum.inl ⟨a⟩) * FreeRing.of (Sum.inl ⟨b⟩))

/-- The universal free `A`-ring `A⟨X⟩` obtained by freely adjoining noncommuting indeterminates
indexed by `X` to a (not necessarily commutative) unital ring `A`, without requiring elements of
`X` to commute with `A` or with each other. -/
@[expose]
def FreeExtension (A : Type u) [Ring A] (X : Type v) : Type (max u v) :=
  RingQuot (FreeExtensionRel A X)
deriving Ring, Inhabited

namespace FreeExtension

section Basic

variable {A : Type u} [Ring A] {X : Type v}

/-- The canonical quotient projection
`FreeRing (ULift.{v} A ⊕ ULift.{u} X) →+* FreeExtension A X`. -/
def mkHom : FreeRing (ULift.{v} A ⊕ ULift.{u} X) →+* FreeExtension A X :=
  RingQuot.mkRingHom (FreeExtensionRel A X)

/-- The canonical ring homomorphism `A →+* FreeExtension A X` embedding coefficients from `A`. -/
def ofRing : A →+* FreeExtension A X where
  toFun a := mkHom (FreeRing.of (Sum.inl ⟨a⟩))
  map_one' := (RingQuot.mkRingHom_rel FreeExtensionRel.map_one).trans (map_one mkHom)
  map_mul' a b :=
    (RingQuot.mkRingHom_rel (FreeExtensionRel.map_mul a b)).trans (map_mul mkHom _ _)
  map_zero' := (RingQuot.mkRingHom_rel FreeExtensionRel.map_zero).trans (map_zero mkHom)
  map_add' a b :=
    (RingQuot.mkRingHom_rel (FreeExtensionRel.map_add a b)).trans (map_add mkHom _ _)

theorem ofRing_def (a : A) :
    (ofRing a : FreeExtension A X) = mkHom (FreeRing.of (Sum.inl ⟨a⟩)) := by
  rfl

/-- The canonical inclusion `X → FreeExtension A X` of the adjoined noncommuting variables. -/
def ofVar (x : X) : FreeExtension A X :=
  mkHom (FreeRing.of (Sum.inr ⟨x⟩))

theorem ofVar_def (x : X) :
    (ofVar x : FreeExtension A X) = mkHom (FreeRing.of (Sum.inr ⟨x⟩)) := by
  rfl

end Basic

/-! ### Universal property and induction principle -/

section Universal

variable {A : Type u} [Ring A] {X : Type v} {B : Type w} [Ring B]

/-- Universal property of `FreeExtension A X`: any ring homomorphism `f : A →+* B` together with
an arbitrary assignment `v : X → B` extends to a ring homomorphism `FreeExtension A X →+* B`. -/
def lift (f : A →+* B) (v : X → B) : FreeExtension A X →+* B :=
  RingQuot.lift
    ⟨FreeRing.lift (Sum.elim (fun a ↦ f a.down) (fun x ↦ v x.down)), by
      rintro _ _ (_ | _ | ⟨a, b⟩ | ⟨a, b⟩) <;> simp⟩

theorem lift_def (f : A →+* B) (v : X → B) :
    lift f v =
      RingQuot.lift
        ⟨FreeRing.lift (Sum.elim (fun a ↦ f a.down) (fun x ↦ v x.down)), by
          rintro _ _ (_ | _ | ⟨a, b⟩ | ⟨a, b⟩) <;> simp⟩ := by
  rfl

@[simp, grind =]
theorem lift_ofRing (f : A →+* B) (v : X → B) (a : A) :
    lift f v (ofRing a) = f a :=
  (RingQuot.lift_mkRingHom_apply _ _ _).trans (by simp)

@[simp, grind =]
theorem lift_ofVar (f : A →+* B) (v : X → B) (x : X) :
    lift f v (ofVar x) = v x :=
  (RingQuot.lift_mkRingHom_apply _ _ _).trans (by simp)

@[simp]
theorem lift_comp_ofRing (f : A →+* B) (v : X → B) :
    (lift f v).comp ofRing = f := by
  ext a
  simp

/-- Two ring homomorphisms out of `FreeExtension A X` are equal whenever they agree on `ofRing`
and on every adjoined variable `ofVar x`. -/
@[ext]
theorem hom_ext {g₁ g₂ : FreeExtension A X →+* B}
    (hRing : g₁.comp ofRing = g₂.comp ofRing) (hVar : ∀ x : X, g₁ (ofVar x) = g₂ (ofVar x)) :
    g₁ = g₂ := by
  apply RingQuot.ringQuot_ext
  ext z
  rcases z with ⟨⟨a⟩⟩ | ⟨⟨x⟩⟩
  · exact DFunLike.congr_fun hRing a
  · exact hVar x

/-- Uniqueness half of the universal property of `FreeExtension A X`. -/
theorem lift_unique {f : A →+* B} {v : X → B} {g : FreeExtension A X →+* B}
    (hRing : g.comp ofRing = f) (hVar : ∀ x : X, g (ofVar x) = v x) :
    g = lift f v := by
  ext a
  · simpa using DFunLike.congr_fun hRing a
  · simp [hVar]

@[simp]
theorem lift_ofRing_ofVar :
    lift (ofRing (A := A) (X := X)) ofVar = RingHom.id (FreeExtension A X) := by
  symm
  exact lift_unique (RingHom.id_comp _) (fun _ ↦ rfl)

/-- Postcomposing `lift f v` with a ring homomorphism `h : B →+* C` yields
`lift (h.comp f) (h ∘ v)`. -/
theorem comp_lift {C : Type u'} [Ring C] (h : B →+* C) (f : A →+* B) (v : X → B) :
    h.comp (lift f v) = lift (h.comp f) (h ∘ v) := by
  ext <;> simp

/-- Bundled bijection between pairs `(A →+* B) × (X → B)` and ring homomorphisms
`FreeExtension A X →+* B`. -/
def liftEquiv : ((A →+* B) × (X → B)) ≃ (FreeExtension A X →+* B) where
  toFun p := lift p.1 p.2
  invFun g := (g.comp ofRing, fun x ↦ g (ofVar x))
  left_inv p := by ext <;> simp
  right_inv g := by ext <;> simp

@[simp]
theorem liftEquiv_apply (p : (A →+* B) × (X → B)) :
    liftEquiv p = lift p.1 p.2 := by
  rfl

@[simp]
theorem liftEquiv_symm_apply (g : FreeExtension A X →+* B) :
    liftEquiv.symm g = (g.comp ofRing, fun x ↦ g (ofVar x)) := by
  rfl

/-- The canonical coefficient map `ofRing : A →+* FreeExtension A X` is injective, since
evaluating every variable in `X` at `0 : A` provides a left-inverse ring homomorphism. -/
theorem ofRing_injective : Function.Injective (ofRing (A := A) (X := X)) :=
  Function.LeftInverse.injective (g := lift (RingHom.id A) (fun _ ↦ 0)) (fun a ↦ by simp)

/-- Over a nontrivial ring `A`, `FreeExtension A X` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (FreeExtension A X) :=
  ofRing_injective.nontrivial

/-- Over a subsingleton ring `A`, `FreeExtension A X` is subsingleton. -/
instance instSubsingleton [Subsingleton A] : Subsingleton (FreeExtension A X) := by
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_zero (ofRing (A := A) (X := X)), ← map_one (ofRing (A := A) (X := X)),
    Subsingleton.elim (0 : A) 1]

/-- `FreeExtension A X` is nontrivial if and only if the base ring `A` is nontrivial. -/
theorem nontrivial_iff : Nontrivial (FreeExtension A X) ↔ Nontrivial A :=
  ⟨fun _ ↦ (ofRing (A := A) (X := X)).domain_nontrivial, fun _ ↦ inferInstance⟩

/-- Structural ring induction on `FreeExtension A X`: any predicate containing `0`, `1`, all
coefficients `ofRing a`, and all variables `ofVar x`, and closed under `+`, `-`, and `*`, holds on
every element of `FreeExtension A X`. -/
@[elab_as_elim]
theorem induction_on {motive : FreeExtension A X → Prop} (z : FreeExtension A X)
    (zero : motive 0) (one : motive 1)
    (ofRing : ∀ a : A, motive (FreeExtension.ofRing a))
    (ofVar : ∀ x : X, motive (FreeExtension.ofVar x))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (neg : ∀ x, motive x → motive (-x))
    (mul : ∀ x y, motive x → motive y → motive (x * y)) :
    motive z := by
  let S : Subring (FreeExtension A X) :=
    { carrier := {w | motive w}
      mul_mem' := mul _ _
      one_mem' := one
      add_mem' := add _ _
      zero_mem' := zero
      neg_mem' := neg _ }
  let g : FreeExtension A X →+* S :=
    lift (FreeExtension.ofRing.codRestrict S ofRing) (fun x ↦ ⟨FreeExtension.ofVar x, ofVar x⟩)
  have hg : S.subtype.comp g = RingHom.id (FreeExtension A X) := by
    ext a
    · simp [g]
    · simp [g]
  have hz : S.subtype (g z) = z := DFunLike.congr_fun hg z
  exact hz ▸ (g z).property

end Universal

/-! ### Functoriality and canonical isomorphisms -/

section Functoriality

/-- Functorial ring homomorphism `FreeExtension A X →+* FreeExtension A' X'` induced by a ring
homomorphism `f : A →+* A'` and a map of variable sets `g : X → X'`. -/
def map {A : Type u} [Ring A] {X : Type v} {A' : Type w} [Ring A'] {X' : Type u'}
    (f : A →+* A') (g : X → X') : FreeExtension A X →+* FreeExtension A' X' :=
  lift (ofRing.comp f) (fun x ↦ ofVar (g x))

theorem map_def {A : Type u} [Ring A] {X : Type v} {A' : Type w} [Ring A'] {X' : Type u'}
    (f : A →+* A') (g : X → X') :
    map f g = lift (ofRing.comp f) (fun x ↦ ofVar (g x)) := by
  rfl

@[simp, grind =]
theorem map_ofRing {A : Type u} [Ring A] {X : Type v} {A' : Type w} [Ring A'] {X' : Type u'}
    (f : A →+* A') (g : X → X') (a : A) :
    map f g (ofRing a) = ofRing (f a) := by
  simp [map_def]

@[simp, grind =]
theorem map_ofVar {A : Type u} [Ring A] {X : Type v} {A' : Type w} [Ring A'] {X' : Type u'}
    (f : A →+* A') (g : X → X') (x : X) :
    map f g (ofVar x) = ofVar (g x) := by
  simp [map_def]

@[simp]
theorem map_comp_ofRing {A : Type u} [Ring A] {X : Type v} {A' : Type w} [Ring A'] {X' : Type u'}
    (f : A →+* A') (g : X → X') :
    (map f g).comp ofRing = ofRing.comp f := by
  ext a
  simp

@[simp]
theorem map_id (A : Type u) [Ring A] (X : Type v) :
    map (RingHom.id A) (id : X → X) = RingHom.id (FreeExtension A X) := by
  ext <;> simp

@[simp]
theorem map_comp {A : Type u} [Ring A] {X : Type v} {A' : Type w} [Ring A'] {X' : Type u'}
    {A'' : Type v'} [Ring A''] {X'' : Type*}
    (f₂ : A' →+* A'') (f₁ : A →+* A') (g₂ : X' → X'') (g₁ : X → X') :
    (map f₂ g₂).comp (map f₁ g₁) = map (f₂.comp f₁) (g₂ ∘ g₁) := by
  ext <;> simp

@[simp]
theorem map_map {A : Type u} [Ring A] {X : Type v} {A' : Type w} [Ring A'] {X' : Type u'}
    {A'' : Type v'} [Ring A''] {X'' : Type*}
    (f₂ : A' →+* A'') (f₁ : A →+* A') (g₂ : X' → X'') (g₁ : X → X') (z : FreeExtension A X) :
    map f₂ g₂ (map f₁ g₁ z) = map (f₂.comp f₁) (g₂ ∘ g₁) z :=
  DFunLike.congr_fun (map_comp f₂ f₁ g₂ g₁) z

/-- Over `ℤ`, freely adjoining variables `X` recovers `FreeRing X`. -/
def intRingEquiv (X : Type u) : FreeExtension ℤ X ≃+* FreeRing X :=
  RingEquiv.ofRingHom
    (lift (Int.castRingHom (FreeRing X)) FreeRing.of)
    (FreeRing.lift (ofVar (A := ℤ)))
    (by ext x; simp)
    (by
      ext a
      · exact RingHom.congr_fun (RingHom.ext_int _ _) a
      · simp)

@[simp, grind =]
theorem intRingEquiv_ofVar {X : Type u} (x : X) :
    intRingEquiv X (ofVar x) = FreeRing.of x := by
  simp [intRingEquiv]

@[grind =]
theorem intRingEquiv_ofRing {X : Type u} (n : ℤ) :
    intRingEquiv X (ofRing n) = (n : FreeRing X) := by
  simp [intRingEquiv]

@[simp, grind =]
theorem intRingEquiv_symm_of {X : Type u} (x : X) :
    (intRingEquiv X).symm (FreeRing.of x) = ofVar x := by
  simp [intRingEquiv]

/-- When the variable set `X` is empty, `FreeExtension A X` is canonically isomorphic to `A`. -/
def ringEquivOfIsEmpty (A : Type u) [Ring A] (X : Type v) [IsEmpty X] :
    FreeExtension A X ≃+* A :=
  RingEquiv.ofRingHom
    (lift (RingHom.id A) isEmptyElim)
    ofRing
    (by ext a; simp)
    (by
      ext a
      · simp
      · exact isEmptyElim a)

@[simp, grind =]
theorem ringEquivOfIsEmpty_ofRing {A : Type u} [Ring A] {X : Type v} [IsEmpty X] (a : A) :
    ringEquivOfIsEmpty A X (ofRing a) = a := by
  simp [ringEquivOfIsEmpty]

@[simp, grind =]
theorem ringEquivOfIsEmpty_symm_apply {A : Type u} [Ring A] {X : Type v} [IsEmpty X] (a : A) :
    (ringEquivOfIsEmpty A X).symm a = ofRing a := by
  rfl

end Functoriality

/-! ### Noncommutativity witnesses -/

section Witnesses

/-- Over `Matrix (Fin 2) (Fin 2) ℤ`, an adjoined indeterminate `ofVar ()` does not commute with
coefficients from the base ring: `ofRing (E₀₁) * ofVar () ≠ ofVar () * ofRing (E₀₁)`. -/
theorem ofRing_matrix_single_mul_ofVar_ne :
    (ofRing (Matrix.single (0 : Fin 2) 1 (1 : ℤ)) :
        FreeExtension (Matrix (Fin 2) (Fin 2) ℤ) Unit) * ofVar () ≠
      ofVar () * ofRing (Matrix.single (0 : Fin 2) 1 (1 : ℤ)) := by
  intro h
  let ev : FreeExtension (Matrix (Fin 2) (Fin 2) ℤ) Unit →+* Matrix (Fin 2) (Fin 2) ℤ :=
    lift (RingHom.id _) (fun _ ↦ Matrix.single (1 : Fin 2) 0 (1 : ℤ))
  have hev := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) (congr_arg ev h)
  simp [ev] at hev

/-- Over any nontrivial ring `A`, two distinct adjoined indeterminates in `FreeExtension A Bool`
do not commute with one another: `ofVar true * ofVar false ≠ ofVar false * ofVar true`. -/
theorem ofVar_true_mul_ofVar_false_ne {A : Type u} [Ring A] [Nontrivial A] :
    (ofVar true : FreeExtension A Bool) * ofVar false ≠ ofVar false * ofVar true := by
  intro h
  let ev : FreeExtension A Bool →+* Matrix (Fin 2) (Fin 2) A :=
    lift (Matrix.scalar (Fin 2))
      (fun b ↦ if b then Matrix.single (0 : Fin 2) 1 (1 : A) else Matrix.single 1 0 (1 : A))
  have hev := congr_arg (fun M : Matrix (Fin 2) (Fin 2) A ↦ M 0 0) (congr_arg ev h)
  simp [ev] at hev

end Witnesses

end FreeExtension

end PaperLib.Ring
