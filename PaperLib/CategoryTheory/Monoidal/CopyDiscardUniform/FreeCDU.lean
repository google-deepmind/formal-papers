module

public import PaperLib.CategoryTheory.Monoidal.CopyDiscardUniform.Basic
public import TauCeti.CategoryTheory.Monoidal.Presentation.Basic
public import TauCeti.CategoryTheory.Monoidal.Presentation.Braided
public import TauCeti.CategoryTheory.Monoidal.Presentation.Braided.Interpretation
public import TauCeti.CategoryTheory.Monoidal.Presentation.Rigid

/-!
# Free Copy-Discard-Uniform Categories on Tensor Signatures

Given a tensor signature `S : TauCeti.TensorSignature.{u, v}` whose generating objects are `S.Obj`
and whose generating morphisms (coupons) have tensor-word boundaries `S.src g` and `S.tgt g`,
this module constructs the free copy-discard-uniform category `CategoryTheory.FreeCDU S`.

We adjoin atomic braiding, copy (`comul`), discard (`counit`), and uniform-state (`uniform`)
coupons on generating objects `a : S.Obj` to obtain the augmented signature
`CategoryTheory.cduSig S`, define recursive extensions `braidWord`, `tensorμWord`, `comulWord`,
`counitWord`, and `uniformWord` to arbitrary tensor words, and take the monoidal presentation by
the symmetric monoidal, commutative comonoid, and uniform-normalization relations
`CategoryTheory.CDURel S`. We also construct the universal CDU functor `FreeCDU.lift` into any
CDU category `D` and the structural induction principle `FreeCDU.Hom.inductionOn`.

## Main declarations

- `CategoryTheory.CDUCoupon`, `CategoryTheory.cduSig`, `CategoryTheory.CDURel`,
  `CategoryTheory.FreeCDU`: augmented signature, CDU presentation relations, and the free CDU
  category `FreeCDU S`.
- `CategoryTheory.FreeCDU.braidWord`, `CategoryTheory.FreeCDU.tensorμWord`,
  `CategoryTheory.FreeCDU.comulWord`, `CategoryTheory.FreeCDU.counitWord`,
  `CategoryTheory.FreeCDU.uniformWord`: recursive structural words on `(cduSig S).FreeMonoidal`.
- `CategoryTheory.FreeCDU.quotientFunctor`, `CategoryTheory.FreeCDU.of`,
  `CategoryTheory.FreeCDU.coupon`: strict monoidal quotient functor and generators.
- `CategoryTheory.FreeCDU.instSymmetricCategory`, `CategoryTheory.FreeCDU.instCDUCategory`:
  symmetric monoidal and CDU category structures on `FreeCDU S`, together with generator
  computation laws `comul_of`, `counit_of`, `uniform_of`, `braiding_of`.
- `CategoryTheory.FreeCDU.lift`, `CategoryTheory.FreeCDU.instCDUFunctorLift`: universal CDU
  functor into any CDU category `D`, with computation laws `lift_obj`, `lift_obj_of`,
  `lift_map`, `lift_map_coupon`, `lift_ε`, `lift_η`, `lift_μ`, `lift_δ`, and
  `quotientFunctor_comp_lift`.
- `CategoryTheory.FreeCDU.Hom.inductionOn`: structural induction principle for morphisms of
  `FreeCDU S`.

## References

* Bart Jacobs, Aleks Kissinger, Fabio Zanasi, *Causal Inference by String Diagram Surgery*,
  arXiv:1811.08338 (2018) (source licensed under CC BY 4.0).
-/

public section

universe u v u' v'

namespace CategoryTheory

open MonoidalCategory BraidedCategory ComonObj CopyDiscardCategory
open TauCeti.TensorSignature
open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Coupons of the augmented tensor signature generating `FreeCDU S`: original coupons of `S`
together with atomic braiding, copy, discard, and uniform-state generators on each generating
object of `S`. -/
inductive CDUCoupon (S : TauCeti.TensorSignature.{u, v}) : Type (max u v)
  | /-- An original coupon of `S`. -/
    orig (g : S.Coupon) : CDUCoupon S
  | /-- Atomic braiding generator `a ⊗ b ⟶ b ⊗ a` on generating objects. -/
    braid (a b : S.Obj) : CDUCoupon S
  | /-- Atomic comultiplication (copy) generator `a ⟶ a ⊗ a` on a generating object. -/
    comul (a : S.Obj) : CDUCoupon S
  | /-- Atomic counit (discard) generator `a ⟶ 𝟙_` on a generating object. -/
    counit (a : S.Obj) : CDUCoupon S
  | /-- Atomic uniform state generator `𝟙_ ⟶ a` on a generating object. -/
    uniform (a : S.Obj) : CDUCoupon S

/-- The augmented tensor signature obtained from `S` by adjoining atomic braiding, copy, discard,
and uniform-state coupons on every generating object. -/
@[reducible, expose] def cduSig (S : TauCeti.TensorSignature.{u, v}) :
    TauCeti.TensorSignature.{u, max u v} where
  Obj := S.Obj
  Coupon := CDUCoupon S
  src
    | .orig g => S.src g
    | .braid a b => (FreeMonoidalCategory.of a).tensor (.of b)
    | .comul a => FreeMonoidalCategory.of a
    | .counit a => FreeMonoidalCategory.of a
    | .uniform _ => FreeMonoidalCategory.unit
  tgt
    | .orig g => S.tgt g
    | .braid a b => (FreeMonoidalCategory.of b).tensor (.of a)
    | .comul a => (FreeMonoidalCategory.of a).tensor (.of a)
    | .counit _ => FreeMonoidalCategory.unit
    | .uniform a => FreeMonoidalCategory.of a

namespace FreeCDU

variable {S : TauCeti.TensorSignature.{u, v}}

private abbrev fm (X : FreeMonoidalCategory (cduSig S).Obj) : (cduSig S).FreeMonoidal := ⟨X⟩

private def braidWordAux : ∀ X Y : FreeMonoidalCategory (cduSig S).Obj,
    (⟨X⟩ : (cduSig S).FreeMonoidal) ⊗ ⟨Y⟩ ⟶ ⟨Y⟩ ⊗ ⟨X⟩
  | .unit, Y => (λ_ (fm Y)).hom ≫ (ρ_ (fm Y)).inv
  | .tensor X₁ X₂, Y =>
      (α_ (fm X₁) (fm X₂) (fm Y)).hom ≫ (fm X₁ ◁ braidWordAux X₂ Y) ≫
        (α_ (fm X₁) (fm Y) (fm X₂)).inv ≫ (braidWordAux X₁ Y ▷ fm X₂) ≫
        (α_ (fm Y) (fm X₁) (fm X₂)).hom
  | .of a, .unit => (ρ_ (fm (.of a))).hom ≫ (λ_ (fm (.of a))).inv
  | .of a, .of b => FreeMonoidal.coupon (S := cduSig S) (CDUCoupon.braid a b)
  | .of a, .tensor Y₁ Y₂ =>
      (α_ (fm (.of a)) (fm Y₁) (fm Y₂)).inv ≫ (braidWordAux (.of a) Y₁ ▷ fm Y₂) ≫
        (α_ (fm Y₁) (fm (.of a)) (fm Y₂)).hom ≫ (fm Y₁ ◁ braidWordAux (.of a) Y₂) ≫
        (α_ (fm Y₁) (fm Y₂) (fm (.of a))).inv
termination_by X Y => (sizeOf X, sizeOf Y)
decreasing_by
  · exact Prod.Lex.left _ _ (by change sizeOf X₂ < 1 + sizeOf X₁ + sizeOf X₂; omega)
  · exact Prod.Lex.left _ _ (by change sizeOf X₁ < 1 + sizeOf X₁ + sizeOf X₂; omega)
  · exact Prod.Lex.right _ (by change sizeOf Y₁ < 1 + sizeOf Y₁ + sizeOf Y₂; omega)
  · exact Prod.Lex.right _ (by change sizeOf Y₂ < 1 + sizeOf Y₁ + sizeOf Y₂; omega)

/-- Recursive braiding morphism on formal tensor words in `(cduSig S).FreeMonoidal`, built from
unitors, associators, and the atomic `CDUCoupon.braid` coupons via the hexagon recursion. -/
def braidWord : ∀ X Y : (cduSig S).FreeMonoidal, X ⊗ Y ⟶ Y ⊗ X
  | ⟨X⟩, ⟨Y⟩ => braidWordAux X Y

lemma braidWord_tensorUnit_left (Y : (cduSig S).FreeMonoidal) :
    braidWord (𝟙_ (cduSig S).FreeMonoidal) Y = (λ_ Y).hom ≫ (ρ_ Y).inv := by
  rcases Y with ⟨Y⟩; change braidWordAux .unit Y = _; rw [braidWordAux]

lemma braidWord_tensor_left (X₁ X₂ Y : (cduSig S).FreeMonoidal) :
    braidWord (X₁ ⊗ X₂) Y =
      (α_ X₁ X₂ Y).hom ≫ (X₁ ◁ braidWord X₂ Y) ≫ (α_ X₁ Y X₂).inv ≫
        (braidWord X₁ Y ▷ X₂) ≫ (α_ Y X₁ X₂).hom := by
  rcases X₁ with ⟨X₁⟩; rcases X₂ with ⟨X₂⟩; rcases Y with ⟨Y⟩
  change braidWordAux (X₁.tensor X₂) Y = _; rw [braidWordAux]; rfl

lemma braidWord_of_tensorUnit (a : S.Obj) :
    braidWord (FreeMonoidal.of (S := cduSig S) a) (𝟙_ (cduSig S).FreeMonoidal) =
      (ρ_ (FreeMonoidal.of (S := cduSig S) a)).hom ≫
        (λ_ (FreeMonoidal.of (S := cduSig S) a)).inv := by
  change braidWordAux (.of a) .unit = _; rw [braidWordAux]; rfl

lemma braidWord_of_of (a b : S.Obj) :
    braidWord (FreeMonoidal.of (S := cduSig S) a) (FreeMonoidal.of (S := cduSig S) b) =
      FreeMonoidal.coupon (S := cduSig S) (CDUCoupon.braid a b) := by
  change braidWordAux (.of a) (.of b) = _; rw [braidWordAux]

lemma braidWord_of_tensor (a : S.Obj) (Y₁ Y₂ : (cduSig S).FreeMonoidal) :
    braidWord (FreeMonoidal.of (S := cduSig S) a) (Y₁ ⊗ Y₂) =
      (α_ (FreeMonoidal.of (S := cduSig S) a) Y₁ Y₂).inv ≫
        (braidWord (FreeMonoidal.of (S := cduSig S) a) Y₁ ▷ Y₂) ≫
        (α_ Y₁ (FreeMonoidal.of (S := cduSig S) a) Y₂).hom ≫
        (Y₁ ◁ braidWord (FreeMonoidal.of (S := cduSig S) a) Y₂) ≫
        (α_ Y₁ Y₂ (FreeMonoidal.of (S := cduSig S) a)).inv := by
  rcases Y₁ with ⟨Y₁⟩; rcases Y₂ with ⟨Y₂⟩
  change braidWordAux (.of a) (Y₁.tensor Y₂) = _; rw [braidWordAux]; rfl

/-- Middle-four interchange morphism in `(cduSig S).FreeMonoidal` formed using `braidWord`. -/
def tensorμWord : ∀ X₁ X₂ Y₁ Y₂ : (cduSig S).FreeMonoidal,
    (X₁ ⊗ X₂) ⊗ (Y₁ ⊗ Y₂) ⟶ (X₁ ⊗ Y₁) ⊗ (X₂ ⊗ Y₂)
  | ⟨X₁⟩, ⟨X₂⟩, ⟨Y₁⟩, ⟨Y₂⟩ =>
      (α_ (fm X₁) (fm X₂) (fm Y₁ ⊗ fm Y₂)).hom ≫
        (fm X₁ ◁ (α_ (fm X₂) (fm Y₁) (fm Y₂)).inv) ≫
        (fm X₁ ◁ (braidWord (fm X₂) (fm Y₁) ▷ fm Y₂)) ≫
        (fm X₁ ◁ (α_ (fm Y₁) (fm X₂) (fm Y₂)).hom) ≫
        (α_ (fm X₁) (fm Y₁) (fm X₂ ⊗ fm Y₂)).inv

lemma tensorμWord_def (X₁ X₂ Y₁ Y₂ : (cduSig S).FreeMonoidal) :
    tensorμWord X₁ X₂ Y₁ Y₂ =
      (α_ X₁ X₂ (Y₁ ⊗ Y₂)).hom ≫ (X₁ ◁ (α_ X₂ Y₁ Y₂).inv) ≫
        (X₁ ◁ (braidWord X₂ Y₁ ▷ Y₂)) ≫ (X₁ ◁ (α_ Y₁ X₂ Y₂).hom) ≫
        (α_ X₁ Y₁ (X₂ ⊗ Y₂)).inv := by
  rcases X₁ with ⟨X₁⟩; rcases X₂ with ⟨X₂⟩; rcases Y₁ with ⟨Y₁⟩; rcases Y₂ with ⟨Y₂⟩; rfl

private def comulWordAux : ∀ X : FreeMonoidalCategory (cduSig S).Obj,
    (⟨X⟩ : (cduSig S).FreeMonoidal) ⟶ ⟨X⟩ ⊗ ⟨X⟩
  | .of a => FreeMonoidal.coupon (S := cduSig S) (CDUCoupon.comul a)
  | .unit => (λ_ (𝟙_ (cduSig S).FreeMonoidal)).inv
  | .tensor X₁ X₂ =>
      (comulWordAux X₁ ⊗ₘ comulWordAux X₂) ≫ tensorμWord (fm X₁) (fm X₁) (fm X₂) (fm X₂)

/-- Recursive copy (comultiplication) morphism on formal tensor words in
`(cduSig S).FreeMonoidal`. -/
def comulWord : ∀ X : (cduSig S).FreeMonoidal, X ⟶ X ⊗ X
  | ⟨X⟩ => comulWordAux X

lemma comulWord_of (a : S.Obj) :
    comulWord (FreeMonoidal.of (S := cduSig S) a) =
      FreeMonoidal.coupon (S := cduSig S) (CDUCoupon.comul a) := by rfl

lemma comulWord_tensorUnit :
    comulWord (𝟙_ (cduSig S).FreeMonoidal) = (λ_ (𝟙_ (cduSig S).FreeMonoidal)).inv := by rfl

lemma comulWord_tensor (X₁ X₂ : (cduSig S).FreeMonoidal) :
    comulWord (X₁ ⊗ X₂) = (comulWord X₁ ⊗ₘ comulWord X₂) ≫ tensorμWord X₁ X₁ X₂ X₂ := by
  rcases X₁ with ⟨X₁⟩; rcases X₂ with ⟨X₂⟩; rfl

private def counitWordAux : ∀ X : FreeMonoidalCategory (cduSig S).Obj,
    (⟨X⟩ : (cduSig S).FreeMonoidal) ⟶ 𝟙_ (cduSig S).FreeMonoidal
  | .of a => FreeMonoidal.coupon (S := cduSig S) (CDUCoupon.counit a)
  | .unit => 𝟙 (𝟙_ (cduSig S).FreeMonoidal)
  | .tensor X₁ X₂ =>
      (counitWordAux X₁ ⊗ₘ counitWordAux X₂) ≫ (λ_ (𝟙_ (cduSig S).FreeMonoidal)).hom

/-- Recursive discard (counit) morphism on formal tensor words in `(cduSig S).FreeMonoidal`. -/
def counitWord : ∀ X : (cduSig S).FreeMonoidal, X ⟶ 𝟙_ (cduSig S).FreeMonoidal
  | ⟨X⟩ => counitWordAux X

lemma counitWord_of (a : S.Obj) :
    counitWord (FreeMonoidal.of (S := cduSig S) a) =
      FreeMonoidal.coupon (S := cduSig S) (CDUCoupon.counit a) := by rfl

lemma counitWord_tensorUnit :
    counitWord (𝟙_ (cduSig S).FreeMonoidal) = 𝟙 (𝟙_ (cduSig S).FreeMonoidal) := by rfl

lemma counitWord_tensor (X₁ X₂ : (cduSig S).FreeMonoidal) :
    counitWord (X₁ ⊗ X₂) =
      (counitWord X₁ ⊗ₘ counitWord X₂) ≫ (λ_ (𝟙_ (cduSig S).FreeMonoidal)).hom := by
  rcases X₁ with ⟨X₁⟩; rcases X₂ with ⟨X₂⟩; rfl

private def uniformWordAux : ∀ X : FreeMonoidalCategory (cduSig S).Obj,
    𝟙_ (cduSig S).FreeMonoidal ⟶ (⟨X⟩ : (cduSig S).FreeMonoidal)
  | .of a => FreeMonoidal.coupon (S := cduSig S) (CDUCoupon.uniform a)
  | .unit => 𝟙 (𝟙_ (cduSig S).FreeMonoidal)
  | .tensor X₁ X₂ =>
      (λ_ (𝟙_ (cduSig S).FreeMonoidal)).inv ≫ (uniformWordAux X₁ ⊗ₘ uniformWordAux X₂)

/-- Recursive uniform state on formal tensor words in `(cduSig S).FreeMonoidal`. -/
def uniformWord : ∀ X : (cduSig S).FreeMonoidal, 𝟙_ (cduSig S).FreeMonoidal ⟶ X
  | ⟨X⟩ => uniformWordAux X

lemma uniformWord_of (a : S.Obj) :
    uniformWord (FreeMonoidal.of (S := cduSig S) a) =
      FreeMonoidal.coupon (S := cduSig S) (CDUCoupon.uniform a) := by rfl

lemma uniformWord_tensorUnit :
    uniformWord (𝟙_ (cduSig S).FreeMonoidal) = 𝟙 (𝟙_ (cduSig S).FreeMonoidal) := by rfl

lemma uniformWord_tensor (X₁ X₂ : (cduSig S).FreeMonoidal) :
    uniformWord (X₁ ⊗ X₂) =
      (λ_ (𝟙_ (cduSig S).FreeMonoidal)).inv ≫ (uniformWord X₁ ⊗ₘ uniformWord X₂) := by
  rcases X₁ with ⟨X₁⟩; rcases X₂ with ⟨X₂⟩; rfl

end FreeCDU

/-- Defining equations for the free CDU category on `S`: naturality, hexagon, and symmetry laws
for `braidWord`; counitality, coassociativity, and commutativity laws for `comulWord` and
`counitWord`; and unit normalization for `uniformWord`. -/
inductive CDURel (S : TauCeti.TensorSignature.{u, v}) : HomRel (cduSig S).FreeMonoidal
  | /-- Left naturality of the braiding. -/ braid_natural_left {X Y : (cduSig S).FreeMonoidal}
      (f : X ⟶ Y) (Z : (cduSig S).FreeMonoidal) :
      CDURel S ((f ▷ Z) ≫ FreeCDU.braidWord Y Z) (FreeCDU.braidWord X Z ≫ (Z ◁ f))
  | /-- Right naturality of the braiding. -/ braid_natural_right (X : (cduSig S).FreeMonoidal)
      {Y Z : (cduSig S).FreeMonoidal} (f : Y ⟶ Z) :
      CDURel S ((X ◁ f) ≫ FreeCDU.braidWord X Z) (FreeCDU.braidWord X Y ≫ (f ▷ X))
  | /-- Forward hexagon identity for the braiding. -/ hexagon_forward
      (X Y Z : (cduSig S).FreeMonoidal) :
      CDURel S ((α_ X Y Z).hom ≫ FreeCDU.braidWord X (Y ⊗ Z) ≫ (α_ Y Z X).hom)
        ((FreeCDU.braidWord X Y ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ FreeCDU.braidWord X Z))
  | /-- Reverse hexagon identity for the braiding. -/ hexagon_reverse
      (X Y Z : (cduSig S).FreeMonoidal) :
      CDURel S ((α_ X Y Z).inv ≫ FreeCDU.braidWord (X ⊗ Y) Z ≫ (α_ Z X Y).inv)
        ((X ◁ FreeCDU.braidWord Y Z) ≫ (α_ X Z Y).inv ≫ (FreeCDU.braidWord X Z ▷ Y))
  | /-- Symmetry (involution) of the braiding. -/ symmetry (X Y : (cduSig S).FreeMonoidal) :
      CDURel S (FreeCDU.braidWord X Y ≫ FreeCDU.braidWord Y X) (𝟙 (X ⊗ Y))
  | /-- Left counitality of copy and discard. -/ counit_comul (X : (cduSig S).FreeMonoidal) :
      CDURel S (FreeCDU.comulWord X ≫ (FreeCDU.counitWord X ▷ X)) (λ_ X).inv
  | /-- Right counitality of copy and discard. -/ comul_counit (X : (cduSig S).FreeMonoidal) :
      CDURel S (FreeCDU.comulWord X ≫ (X ◁ FreeCDU.counitWord X)) (ρ_ X).inv
  | /-- Coassociativity of copy. -/ comul_assoc (X : (cduSig S).FreeMonoidal) :
      CDURel S (FreeCDU.comulWord X ≫ (X ◁ FreeCDU.comulWord X))
        (FreeCDU.comulWord X ≫ (FreeCDU.comulWord X ▷ X) ≫ (α_ X X X).hom)
  | /-- Cocommutativity of copy. -/ comul_comm (X : (cduSig S).FreeMonoidal) :
      CDURel S (FreeCDU.comulWord X ≫ FreeCDU.braidWord X X) (FreeCDU.comulWord X)
  | /-- Normalization of the uniform state under discarding. -/ uniform_discard
      (X : (cduSig S).FreeMonoidal) :
      CDURel S (FreeCDU.uniformWord X ≫ FreeCDU.counitWord X) (𝟙 (𝟙_ (cduSig S).FreeMonoidal))

/-- The free copy-discard-uniform (CDU) category generated by a tensor signature `S`. -/
abbrev FreeCDU (S : TauCeti.TensorSignature.{u, v}) : Type u := (cduSig S).Presented (CDURel S)

namespace FreeCDU

section Basic

variable (S : TauCeti.TensorSignature.{u, v})

/-- The strict monoidal quotient functor from `(cduSig S).FreeMonoidal` onto `FreeCDU S`. -/
abbrev quotientFunctor : (cduSig S).FreeMonoidal ⥤ FreeCDU S :=
  Presented.quotientFunctor (CDURel S)

variable {S}

/-- The generating object in `FreeCDU S` corresponding to `a : S.Obj`. -/
@[expose] def of (a : S.Obj) : FreeCDU S := (quotientFunctor S).obj (.of a)

/-- The generating morphism in `FreeCDU S` corresponding to an original coupon `g : S.Coupon`. -/
def coupon (g : S.Coupon) :
    (quotientFunctor S).obj ⟨S.src g⟩ ⟶ (quotientFunctor S).obj ⟨S.tgt g⟩ :=
  (quotientFunctor S).map (FreeMonoidal.coupon (S := cduSig S) (CDUCoupon.orig g))

/-- Unfolding formula for `FreeCDU.coupon`. -/
lemma coupon_def (g : S.Coupon) :
    coupon g =
      (quotientFunctor S).map (FreeMonoidal.coupon (S := cduSig S) (CDUCoupon.orig g)) := by rfl

/-- The free CDU category `FreeCDU S` is symmetric monoidal. -/
instance instSymmetricCategory : SymmetricCategory (FreeCDU S) where
  braiding X Y :=
    { hom := (quotientFunctor S).map (braidWord X.as Y.as)
      inv := (quotientFunctor S).map (braidWord Y.as X.as)
      hom_inv_id := by rw [← Functor.map_comp]; exact Presented.sound (CDURel.symmetry X.as Y.as)
      inv_hom_id := by
        rw [← Functor.map_comp]; exact Presented.sound (CDURel.symmetry Y.as X.as) }
  braiding_naturality_right X Y Z f := by
    obtain ⟨f', rfl⟩ := (quotientFunctor S).map_surjective f
    have h := Presented.sound (CDURel.braid_natural_right X.as f')
    rw [Functor.map_comp, Functor.map_comp] at h; exact h
  braiding_naturality_left f Z := by
    obtain ⟨f', rfl⟩ := (quotientFunctor S).map_surjective f
    have h := Presented.sound (CDURel.braid_natural_left f' Z.as)
    rw [Functor.map_comp, Functor.map_comp] at h; exact h
  hexagon_forward X Y Z := by
    have h := Presented.sound (CDURel.hexagon_forward X.as Y.as Z.as)
    simp only [Functor.map_comp] at h; exact h
  hexagon_reverse X Y Z := by
    have h := Presented.sound (CDURel.hexagon_reverse X.as Y.as Z.as)
    simp only [Functor.map_comp] at h; exact h
  symmetry X Y := by rw [← Functor.map_comp]; exact Presented.sound (CDURel.symmetry X.as Y.as)

/-- Formula for the forward braiding in `FreeCDU S` in terms of `braidWord`. -/
theorem braiding_hom_eq (X Y : FreeCDU S) :
    (β_ X Y).hom = (quotientFunctor S).map (braidWord X.as Y.as) := by rfl

/-- Formula for the inverse braiding in `FreeCDU S` in terms of `braidWord`. -/
theorem braiding_inv_eq (X Y : FreeCDU S) :
    (β_ X Y).inv = (quotientFunctor S).map (braidWord Y.as X.as) := by rfl

private lemma tensorμ_eq (X₁ X₂ Y₁ Y₂ : FreeCDU S) :
    tensorμ X₁ X₂ Y₁ Y₂ = (quotientFunctor S).map (tensorμWord X₁.as X₂.as Y₁.as Y₂.as) := by
  rw [tensorμWord_def]; simp only [Functor.map_comp]; rfl

/-- The free CDU category `FreeCDU S` is a CDU category. -/
instance instCDUCategory : CDUCategory (FreeCDU S) :=
  let comon (X : FreeCDU S) : ComonObj X :=
    { counit := (quotientFunctor S).map (counitWord X.as)
      comul := (quotientFunctor S).map (comulWord X.as)
      counit_comul := by
        have h := Presented.sound (CDURel.counit_comul X.as); rw [Functor.map_comp] at h; exact h
      comul_counit := by
        have h := Presented.sound (CDURel.comul_counit X.as); rw [Functor.map_comp] at h; exact h
      comul_assoc := by
        have h := Presented.sound (CDURel.comul_assoc X.as)
        simp only [Functor.map_comp] at h; exact h }
  { toSymmetricCategory := instSymmetricCategory
    comonObj := comon
    isCommComonObj := fun X ↦ @IsCommComonObj.mk _ _ _ _ _ (comon X) (by
      change (quotientFunctor S).map (comulWord X.as) ≫ (β_ X X).hom =
        (quotientFunctor S).map (comulWord X.as)
      rw [braiding_hom_eq, ← Functor.map_comp]; exact Presented.sound (CDURel.comul_comm X.as))
    copy_tensor := fun X Y ↦ by
      change (quotientFunctor S).map (comulWord (X.as ⊗ Y.as)) =
        ((quotientFunctor S).map (comulWord X.as) ⊗ₘ
          (quotientFunctor S).map (comulWord Y.as)) ≫ tensorμ X X Y Y
      rw [comulWord_tensor, Functor.map_comp, Quotient.map_tensorHom_map, tensorμ_eq]
    discard_tensor := fun X Y ↦ by
      change (quotientFunctor S).map (counitWord (X.as ⊗ Y.as)) =
        ((quotientFunctor S).map (counitWord X.as) ⊗ₘ
          (quotientFunctor S).map (counitWord Y.as)) ≫ (λ_ (𝟙_ (FreeCDU S))).hom
      rw [counitWord_tensor, Functor.map_comp, Quotient.map_tensorHom_map]; rfl
    copy_unit := by
      change (quotientFunctor S).map (comulWord (𝟙_ (cduSig S).FreeMonoidal)) =
        (λ_ (𝟙_ (FreeCDU S))).inv
      rw [comulWord_tensorUnit]; rfl
    discard_unit := by
      change (quotientFunctor S).map (counitWord (𝟙_ (cduSig S).FreeMonoidal)) =
        𝟙 (𝟙_ (FreeCDU S))
      rw [counitWord_tensorUnit, Functor.map_id]; rfl
    uniform := fun X ↦ (quotientFunctor S).map (uniformWord X.as)
    uniform_discard := fun X ↦ by
      change (quotientFunctor S).map (uniformWord X.as) ≫
          (quotientFunctor S).map (counitWord X.as) = 𝟙 (𝟙_ (FreeCDU S))
      rw [← Functor.map_comp]; exact Presented.sound (CDURel.uniform_discard X.as)
    uniform_unit := by
      change (quotientFunctor S).map (uniformWord (𝟙_ (cduSig S).FreeMonoidal)) =
        𝟙 (𝟙_ (FreeCDU S))
      rw [uniformWord_tensorUnit, Functor.map_id]; rfl
    uniform_tensor := fun X Y ↦ by
      change (quotientFunctor S).map (uniformWord (X.as ⊗ Y.as)) =
        (λ_ (𝟙_ (FreeCDU S))).inv ≫
          ((quotientFunctor S).map (uniformWord X.as) ⊗ₘ
            (quotientFunctor S).map (uniformWord Y.as))
      rw [uniformWord_tensor, Functor.map_comp, Quotient.map_tensorHom_map]; rfl }

/-- Formula for copy on `X : FreeCDU S` in terms of `comulWord`. -/
theorem comul_eq (X : FreeCDU S) : Δ[X] = (quotientFunctor S).map (comulWord X.as) := by rfl

/-- Formula for discard on `X : FreeCDU S` in terms of `counitWord`. -/
theorem counit_eq (X : FreeCDU S) : ε[X] = (quotientFunctor S).map (counitWord X.as) := by rfl

/-- Formula for the uniform state on `X : FreeCDU S` in terms of `uniformWord`. -/
theorem uniform_eq (X : FreeCDU S) :
    CDUCategory.uniform X = (quotientFunctor S).map (uniformWord X.as) := by rfl

/-- Copy on a generating object `of a` is the image of the atomic `comul` coupon. -/
theorem comul_of (a : S.Obj) :
    Δ[of a] =
      (quotientFunctor S).map (FreeMonoidal.coupon (S := cduSig S) (CDUCoupon.comul a)) := by rfl

/-- Discard on a generating object `of a` is the image of the atomic `counit` coupon. -/
theorem counit_of (a : S.Obj) :
    ε[of a] =
      (quotientFunctor S).map (FreeMonoidal.coupon (S := cduSig S) (CDUCoupon.counit a)) := by rfl

/-- Uniform state on a generating object `of a` is the image of the atomic `uniform` coupon. -/
theorem uniform_of (a : S.Obj) :
    CDUCategory.uniform (of a) =
      (quotientFunctor S).map
        (FreeMonoidal.coupon (S := cduSig S) (CDUCoupon.uniform a)) := by rfl

/-- Braiding of generating objects `of a` and `of b` is the image of the atomic `braid`
coupon. -/
theorem braiding_of (a b : S.Obj) :
    (β_ (of a) (of b)).hom =
      (quotientFunctor S).map (FreeMonoidal.coupon (S := cduSig S) (CDUCoupon.braid a b)) := by
  rw [braiding_hom_eq]; exact congrArg (quotientFunctor S).map (braidWord_of_of a b)

end Basic

section Lift

variable {S : TauCeti.TensorSignature.{u, v}}
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D] [CDUCategory.{v'} D]
variable (fo : S.Obj → D)
  (fc : ∀ g : S.Coupon,
    FreeMonoidalCategory.projectObj fo (S.src g) ⟶
      FreeMonoidalCategory.projectObj fo (S.tgt g))

/-- Interpretation of coupons of `cduSig S` in any CDU category `D` induced by object images `fo`
and original coupon images `fc`. -/
def liftCoupon :
    ∀ c : (cduSig S).Coupon,
      FreeMonoidalCategory.projectObj fo ((cduSig S).src c) ⟶
        FreeMonoidalCategory.projectObj fo ((cduSig S).tgt c)
  | .orig g => fc g
  | .braid a b => (β_ (fo a) (fo b)).hom
  | .comul a => Δ[fo a]
  | .counit a => ε[fo a]
  | .uniform a => CDUCategory.uniform (fo a)

private abbrev freeLift {S : TauCeti.TensorSignature.{u, v}}
    {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D] [CDUCategory.{v'} D]
    (fo : S.Obj → D)
    (fc : ∀ g : S.Coupon,
      FreeMonoidalCategory.projectObj fo (S.src g) ⟶
        FreeMonoidalCategory.projectObj fo (S.tgt g)) :
    (cduSig S).FreeMonoidal ⥤ D :=
  FreeMonoidal.lift (S := cduSig S) fo (liftCoupon fo fc)

private theorem freeLift_map_braidWord (X Y : (cduSig S).FreeMonoidal) :
    (freeLift fo fc).map (braidWord X Y) =
      (β_ ((freeLift fo fc).obj X) ((freeLift fo fc).obj Y)).hom := by
  rcases X with ⟨X⟩; rcases Y with ⟨Y⟩
  induction X generalizing Y with
  | unit =>
    exact (congrArg (freeLift fo fc).map (braidWord_tensorUnit_left (S := S) (fm Y))).trans
      (((freeLift fo fc).map_comp _ _).trans ((congrArg₂ (· ≫ ·)
        (FreeMonoidal.lift_map_leftUnitor_hom _ _ _)
        (FreeMonoidal.lift_map_rightUnitor_inv _ _ _)).trans
        (CategoryTheory.braiding_tensorUnit_left _).symm))
  | tensor X₁ X₂ ih₁ ih₂ =>
    refine (congrArg (freeLift fo fc).map
      (braidWord_tensor_left (S := S) (fm X₁) (fm X₂) (fm Y))).trans ?_
    refine Eq.trans ?_ (BraidedCategory.braiding_tensor_left_hom _ _ _).symm
    simp only [Functor.map_comp, FreeMonoidal.lift_map_associator_hom,
      FreeMonoidal.lift_map_whiskerLeft, FreeMonoidal.lift_map_associator_inv,
      FreeMonoidal.lift_map_whiskerRight, ih₁ Y, ih₂ Y]
    rfl
  | of a =>
    induction Y with
    | unit =>
      exact (congrArg (freeLift fo fc).map (braidWord_of_tensorUnit (S := S) a)).trans
        (((freeLift fo fc).map_comp _ _).trans ((congrArg₂ (· ≫ ·)
          (FreeMonoidal.lift_map_rightUnitor_hom _ _ _)
          (FreeMonoidal.lift_map_leftUnitor_inv _ _ _)).trans
          (CategoryTheory.braiding_tensorUnit_right _).symm))
    | of b =>
      exact (congrArg (freeLift fo fc).map (braidWord_of_of (S := S) a b)).trans
        (FreeMonoidal.lift_map_coupon (S := cduSig S) fo (liftCoupon fo fc) (CDUCoupon.braid a b))
    | tensor Y₁ Y₂ ih₁ ih₂ =>
      have ih₁' : (freeLift fo fc).map (braidWord (FreeMonoidal.of a) (fm Y₁)) =
          (β_ ((freeLift fo fc).obj (FreeMonoidal.of a)) ((freeLift fo fc).obj (fm Y₁))).hom :=
        ih₁
      have ih₂' : (freeLift fo fc).map (braidWord (FreeMonoidal.of a) (fm Y₂)) =
          (β_ ((freeLift fo fc).obj (FreeMonoidal.of a)) ((freeLift fo fc).obj (fm Y₂))).hom :=
        ih₂
      refine (congrArg (freeLift fo fc).map
        (braidWord_of_tensor (S := S) a (fm Y₁) (fm Y₂))).trans ?_
      refine Eq.trans ?_ (BraidedCategory.braiding_tensor_right_hom _ _ _).symm
      simp only [Functor.map_comp, FreeMonoidal.lift_map_associator_inv,
        FreeMonoidal.lift_map_whiskerRight, FreeMonoidal.lift_map_associator_hom,
        FreeMonoidal.lift_map_whiskerLeft, ih₁', ih₂']
      rfl

private theorem freeLift_map_tensorμWord (X₁ X₂ Y₁ Y₂ : (cduSig S).FreeMonoidal) :
    (freeLift fo fc).map (tensorμWord X₁ X₂ Y₁ Y₂) =
      tensorμ ((freeLift fo fc).obj X₁) ((freeLift fo fc).obj X₂)
        ((freeLift fo fc).obj Y₁) ((freeLift fo fc).obj Y₂) := by
  have h := congrArg (freeLift fo fc).map (tensorμWord_def X₁ X₂ Y₁ Y₂)
  simp only [Functor.map_comp, FreeMonoidal.lift_map_associator_hom,
    FreeMonoidal.lift_map_associator_inv, FreeMonoidal.lift_map_whiskerLeft,
    FreeMonoidal.lift_map_whiskerRight, freeLift_map_braidWord,
    FreeMonoidal.lift_obj_tensor] at h
  exact h

private theorem freeLift_map_comulWord (X : (cduSig S).FreeMonoidal) :
    (freeLift fo fc).map (comulWord X) = Δ[(freeLift fo fc).obj X] := by
  rcases X with ⟨X⟩
  induction X with
  | of a =>
    exact (congrArg (freeLift fo fc).map (comulWord_of (S := S) a)).trans
      (FreeMonoidal.lift_map_coupon (S := cduSig S) fo (liftCoupon fo fc) (CDUCoupon.comul a))
  | unit =>
    exact (congrArg (freeLift fo fc).map (comulWord_tensorUnit (S := S))).trans
      ((FreeMonoidal.lift_map_leftUnitor_inv _ _ _).trans CopyDiscardCategory.copy_unit.symm)
  | tensor X₁ X₂ ih₁ ih₂ =>
    refine (congrArg (freeLift fo fc).map (comulWord_tensor (fm X₁) (fm X₂))).trans ?_
    refine Eq.trans ?_ (CopyDiscardCategory.copy_tensor _ _).symm
    exact ((freeLift fo fc).map_comp _ _).trans (congrArg₂ (· ≫ ·)
      ((FreeMonoidal.lift_map_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) ih₁ ih₂))
      (freeLift_map_tensorμWord fo fc _ _ _ _))

private theorem freeLift_map_counitWord (X : (cduSig S).FreeMonoidal) :
    (freeLift fo fc).map (counitWord X) = ε[(freeLift fo fc).obj X] := by
  rcases X with ⟨X⟩
  induction X with
  | of a =>
    exact (congrArg (freeLift fo fc).map (counitWord_of (S := S) a)).trans
      (FreeMonoidal.lift_map_coupon (S := cduSig S) fo (liftCoupon fo fc) (CDUCoupon.counit a))
  | unit =>
    exact (congrArg (freeLift fo fc).map (counitWord_tensorUnit (S := S))).trans
      (((freeLift fo fc).map_id _).trans CopyDiscardCategory.discard_unit.symm)
  | tensor X₁ X₂ ih₁ ih₂ =>
    refine (congrArg (freeLift fo fc).map (counitWord_tensor (fm X₁) (fm X₂))).trans ?_
    refine Eq.trans ?_ (CopyDiscardCategory.discard_tensor _ _).symm
    exact ((freeLift fo fc).map_comp _ _).trans (congrArg₂ (· ≫ ·)
      ((FreeMonoidal.lift_map_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) ih₁ ih₂))
      (FreeMonoidal.lift_map_leftUnitor_hom _ _ _))

private theorem freeLift_map_uniformWord (X : (cduSig S).FreeMonoidal) :
    (freeLift fo fc).map (uniformWord X) = CDUCategory.uniform ((freeLift fo fc).obj X) := by
  rcases X with ⟨X⟩
  induction X with
  | of a =>
    exact (congrArg (freeLift fo fc).map (uniformWord_of (S := S) a)).trans
      (FreeMonoidal.lift_map_coupon (S := cduSig S) fo (liftCoupon fo fc) (CDUCoupon.uniform a))
  | unit =>
    exact (congrArg (freeLift fo fc).map (uniformWord_tensorUnit (S := S))).trans
      (((freeLift fo fc).map_id _).trans CDUCategory.uniform_unit.symm)
  | tensor X₁ X₂ ih₁ ih₂ =>
    refine (congrArg (freeLift fo fc).map (uniformWord_tensor (fm X₁) (fm X₂))).trans ?_
    refine Eq.trans ?_ (CDUCategory.uniform_tensor _ _).symm
    exact ((freeLift fo fc).map_comp _ _).trans (congrArg₂ (· ≫ ·)
      (FreeMonoidal.lift_map_leftUnitor_inv _ _ _)
      ((FreeMonoidal.lift_map_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·) ih₁ ih₂)))

/-- The free monoidal lift induced by `fo` and `liftCoupon fo fc` respects `CDURel S`. -/
theorem map_eq_map_of_rel ⦃X Y : (cduSig S).FreeMonoidal⦄ ⦃f g : X ⟶ Y⦄ (h : CDURel S f g) :
    (FreeMonoidal.lift (S := cduSig S) fo (liftCoupon fo fc)).map f =
      (FreeMonoidal.lift (S := cduSig S) fo (liftCoupon fo fc)).map g := by
  cases h with
  | braid_natural_left f Z =>
    simp only [Functor.map_comp, FreeMonoidal.lift_map_whiskerRight,
      FreeMonoidal.lift_map_whiskerLeft, freeLift_map_braidWord]
    exact braiding_naturality_left _ _
  | braid_natural_right X f =>
    simp only [Functor.map_comp, FreeMonoidal.lift_map_whiskerLeft,
      FreeMonoidal.lift_map_whiskerRight, freeLift_map_braidWord]
    exact braiding_naturality_right _ _
  | hexagon_forward X Y Z =>
    simp only [Functor.map_comp, FreeMonoidal.lift_map_associator_hom, freeLift_map_braidWord,
      FreeMonoidal.lift_map_whiskerRight, FreeMonoidal.lift_map_whiskerLeft,
      FreeMonoidal.lift_obj_tensor]; exact BraidedCategory.hexagon_forward _ _ _
  | hexagon_reverse X Y Z =>
    simp only [Functor.map_comp, FreeMonoidal.lift_map_associator_inv, freeLift_map_braidWord,
      FreeMonoidal.lift_map_whiskerLeft, FreeMonoidal.lift_map_whiskerRight,
      FreeMonoidal.lift_obj_tensor]; exact BraidedCategory.hexagon_reverse _ _ _
  | symmetry X Y =>
    simp only [Functor.map_comp, Functor.map_id, freeLift_map_braidWord,
      FreeMonoidal.lift_obj_tensor]; exact SymmetricCategory.symmetry _ _
  | counit_comul X =>
    simp only [Functor.map_comp, FreeMonoidal.lift_map_whiskerRight,
      FreeMonoidal.lift_map_leftUnitor_inv, freeLift_map_comulWord, freeLift_map_counitWord]
    exact ComonObj.counit_comul _
  | comul_counit X =>
    simp only [Functor.map_comp, FreeMonoidal.lift_map_whiskerLeft,
      FreeMonoidal.lift_map_rightUnitor_inv, freeLift_map_comulWord, freeLift_map_counitWord]
    exact ComonObj.comul_counit _
  | comul_assoc X =>
    simp only [Functor.map_comp, FreeMonoidal.lift_map_whiskerLeft, freeLift_map_comulWord,
      FreeMonoidal.lift_map_whiskerRight, FreeMonoidal.lift_map_associator_hom]
    exact ComonObj.comul_assoc _
  | comul_comm X =>
    simp only [Functor.map_comp, freeLift_map_comulWord, freeLift_map_braidWord]
    exact IsCommComonObj.comul_comm _
  | uniform_discard X =>
    simp only [Functor.map_comp, Functor.map_id, freeLift_map_uniformWord,
      freeLift_map_counitWord, FreeMonoidal.lift_obj_tensorUnit]
    exact CDUCategory.uniform_discard _

/-- The universal CDU functor `FreeCDU S ⥤ D` induced by object images `fo : S.Obj → D` and
coupon images `fc` into any CDU category `D`. It is strict monoidal (`ε = 𝟙`, `η = 𝟙`, `μ = 𝟙`,
`δ = 𝟙`). -/
@[expose] def lift : FreeCDU S ⥤ D :=
  Presented.lift (S := cduSig S) fo (liftCoupon fo fc) (map_eq_map_of_rel fo fc)

instance instMonoidalLift : (lift fo fc).Monoidal :=
  inferInstanceAs
    (Presented.lift (S := cduSig S) fo (liftCoupon fo fc) (map_eq_map_of_rel fo fc)).Monoidal

@[simp] theorem lift_ε : Functor.LaxMonoidal.ε (lift fo fc) = 𝟙 _ :=
  Presented.lift_ε (S := cduSig S) fo (liftCoupon fo fc) (map_eq_map_of_rel fo fc)

@[simp] theorem lift_η : Functor.OplaxMonoidal.η (lift fo fc) = 𝟙 _ :=
  Presented.lift_η (S := cduSig S) fo (liftCoupon fo fc) (map_eq_map_of_rel fo fc)

@[simp] theorem lift_μ (X Y : FreeCDU S) : Functor.LaxMonoidal.μ (lift fo fc) X Y = 𝟙 _ :=
  Presented.lift_μ (S := cduSig S) fo (liftCoupon fo fc) (map_eq_map_of_rel fo fc) X Y

@[simp] theorem lift_δ (X Y : FreeCDU S) : Functor.OplaxMonoidal.δ (lift fo fc) X Y = 𝟙 _ :=
  Presented.lift_δ (S := cduSig S) fo (liftCoupon fo fc) (map_eq_map_of_rel fo fc) X Y

@[simp] theorem lift_obj (X : (cduSig S).FreeMonoidal) :
    (lift fo fc).obj ((quotientFunctor S).obj X) =
      (FreeMonoidal.lift (S := cduSig S) fo (liftCoupon fo fc)).obj X := by rfl

@[simp] theorem lift_obj_of (a : S.Obj) : (lift fo fc).obj (of a) = fo a := by rfl

@[simp] theorem lift_obj_tensor (X Y : FreeCDU S) :
    (lift fo fc).obj (X ⊗ Y) = (lift fo fc).obj X ⊗ (lift fo fc).obj Y := by rfl

@[simp] theorem lift_obj_tensorUnit : (lift fo fc).obj (𝟙_ (FreeCDU S)) = 𝟙_ D := by rfl

theorem lift_map {X Y : (cduSig S).FreeMonoidal} (f : X ⟶ Y) :
    (lift fo fc).map ((quotientFunctor S).map f) =
      (FreeMonoidal.lift (S := cduSig S) fo (liftCoupon fo fc)).map f := by rfl

@[simp] theorem lift_map_coupon (g : S.Coupon) : (lift fo fc).map (coupon g) = fc g := by
  rw [coupon_def, lift_map, FreeMonoidal.lift_map_coupon]; rfl

/-- The universal lift `FreeCDU.lift fo fc` is a CDU functor. -/
instance instCDUFunctorLift : CDUFunctor (lift fo fc) where
  toMonoidal := instMonoidalLift fo fc
  braided X Y := by
    have h : (lift fo fc).map (β_ X Y).hom =
        (β_ ((lift fo fc).obj X) ((lift fo fc).obj Y)).hom := by
      rw [braiding_hom_eq, lift_map, freeLift_map_braidWord]; rfl
    refine (congrArg (· ≫ _) (lift_μ fo fc X Y)).trans ((Category.id_comp _).trans ?_)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (lift_μ fo fc Y X).symm)
    exact h.trans (Category.comp_id _).symm
  preserves_comul X := by
    have h : (lift fo fc).map Δ[X] = Δ[(lift fo fc).obj X] := by
      rw [comul_eq, lift_map, freeLift_map_comulWord]; rfl
    exact (congrArg (_ ≫ ·) (lift_δ fo fc X X)).trans ((Category.comp_id _).trans h)
  preserves_counit X := by
    have h : (lift fo fc).map ε[X] = ε[(lift fo fc).obj X] := by
      rw [counit_eq, lift_map, freeLift_map_counitWord]; rfl
    exact (congrArg (_ ≫ ·) (lift_η fo fc)).trans ((Category.comp_id _).trans h)
  preserves_uniform X := by
    have h : (lift fo fc).map (CDUCategory.uniform X) =
        CDUCategory.uniform ((lift fo fc).obj X) := by
      rw [uniform_eq, lift_map, freeLift_map_uniformWord]; rfl
    exact (congrArg (· ≫ _) (lift_ε fo fc)).trans ((Category.id_comp _).trans h)

/-- Restricting `FreeCDU.lift fo fc` along `quotientFunctor S` recovers the free monoidal lift
with induced CDU coupon images. -/
theorem quotientFunctor_comp_lift :
    quotientFunctor S ⋙ lift fo fc = FreeMonoidal.lift (S := cduSig S) fo (liftCoupon fo fc) :=
  Presented.quotientFunctor_comp_lift (S := cduSig S) fo (liftCoupon fo fc)
    (map_eq_map_of_rel fo fc)

end Lift

/-- Structural induction principle for morphisms of `FreeCDU S`: any property holding for
identities, associators, unitors, braidings, copies, discards, uniform states, and original
coupons, and closed under composition and left/right whiskering, holds for every morphism. -/
theorem Hom.inductionOn {S : TauCeti.TensorSignature.{u, v}}
    {motive : {X Y : FreeCDU S} → (X ⟶ Y) → Prop} {X Y : FreeCDU S} (t : X ⟶ Y)
    (id : (X : FreeCDU S) → motive (𝟙 X))
    (α_hom : (X Y Z : FreeCDU S) → motive (α_ X Y Z).hom)
    (α_inv : (X Y Z : FreeCDU S) → motive (α_ X Y Z).inv)
    (l_hom : (X : FreeCDU S) → motive (λ_ X).hom) (l_inv : (X : FreeCDU S) → motive (λ_ X).inv)
    (ρ_hom : (X : FreeCDU S) → motive (ρ_ X).hom) (ρ_inv : (X : FreeCDU S) → motive (ρ_ X).inv)
    (braid : (X Y : FreeCDU S) → motive (β_ X Y).hom) (comul : (X : FreeCDU S) → motive Δ[X])
    (counit : (X : FreeCDU S) → motive ε[X])
    (uniform : (X : FreeCDU S) → motive (CDUCategory.uniform X))
    (coupon : (g : S.Coupon) → motive (FreeCDU.coupon g))
    (comp : {X Y Z : FreeCDU S} → (f : X ⟶ Y) → (g : Y ⟶ Z) → motive f → motive g →
      motive (f ≫ g))
    (whiskerLeft : (X : FreeCDU S) → {Y Z : FreeCDU S} → (f : Y ⟶ Z) → motive f →
      motive (X ◁ f))
    (whiskerRight : {X Y : FreeCDU S} → (f : X ⟶ Y) → (Z : FreeCDU S) → motive f →
      motive (f ▷ Z)) :
    motive t := by
  induction t using CategoryTheory.Quotient.induction with | h f =>
  refine FreeMonoidal.Hom.inductionOn (S := cduSig S)
    (motive := fun {X' Y'} f' ↦ motive ((quotientFunctor S).map f')) f
    (fun _ ↦ id _) (fun _ _ _ ↦ α_hom _ _ _) (fun _ _ _ ↦ α_inv _ _ _)
    (fun _ ↦ l_hom _) (fun _ ↦ l_inv _) (fun _ ↦ ρ_hom _) (fun _ ↦ ρ_inv _) ?_ ?_ ?_ ?_
  · rintro (g | ⟨a, b⟩ | a | a | a)
    · exact coupon g
    · rw [← braiding_of]; exact braid (of a) (of b)
    · rw [← comul_of]; exact comul (of a)
    · rw [← counit_of]; exact counit (of a)
    · rw [← uniform_of]; exact uniform (of a)
  · intro _ _ _ _ _ hf₁ hf₂; rw [Functor.map_comp]; exact comp _ _ hf₁ hf₂
  · intro _ _ _ _ hf₁; rw [← Quotient.whiskerLeft_map]; exact whiskerLeft _ _ hf₁
  · intro _ _ _ _ hf₁; rw [← Quotient.map_whiskerRight]; exact whiskerRight _ _ hf₁

end FreeCDU

end CategoryTheory
