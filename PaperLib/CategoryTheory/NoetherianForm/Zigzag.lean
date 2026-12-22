module

public import PaperLib.CategoryTheory.NoetherianForm.Defs
public import Mathlib.Logic.Relation

import PaperLib.CategoryTheory.NoetherianForm.BasicExt

/-!
# Noetherian Forms: Zigzags, Exact Squares, and Induced Morphisms

Zigzags, exact pullback/pushout squares, and zigzag equivalence in a noetherian form `F : 𝒳 ⥤ 𝒞`
(extending `PaperLib.CategoryTheory.NoetherianForm.Defs` and
`PaperLib.CategoryTheory.NoetherianForm.BasicExt`):
1. **Zigzags (`Zigzag`)**: forward/backward paths (`append`, `reverse`, `opRev`) and subobject
   chasing (`chaseFwd`, `chaseBwd`).
2. **Exact squares (`PullbackEmbedSquare`, `PushoutProjSquare`)**: duality, existence, universal
   properties, pasting, isomorphism squares, and Frobenius/Beck--Chevalley reciprocity.
3. **Zigzag equivalence & induced morphisms (`Zigzag.Equiv`, `Zigzag.Induces`,
   `Zigzag.InducesIso`)**: equivalence steps, chasing invariance, and induced morphisms/isos.

## Main declarations

- `CategoryTheory.Functor.Zigzag`, `CategoryTheory.Functor.Zigzag.chaseFwd`,
  `CategoryTheory.Functor.Zigzag.chaseBwd`, `CategoryTheory.Functor.Zigzag.EquivStep`,
  `CategoryTheory.Functor.Zigzag.Equiv`, `CategoryTheory.Functor.Zigzag.Induces`,
  `CategoryTheory.Functor.Zigzag.InducesIso`.
- `CategoryTheory.Functor.PullbackEmbedSquare`, `CategoryTheory.Functor.PushoutProjSquare`,
  `CategoryTheory.Functor.exists_pullbackEmbedSquare`,
  `CategoryTheory.Functor.exists_pushoutProjSquare`,
  `CategoryTheory.Functor.dirImage_inf_invImage_of_isEmbed`,
  `CategoryTheory.Functor.invImage_sup_dirImage_of_isProj`,
  `CategoryTheory.Functor.PullbackEmbedSquare.dirImage_invImage_eq`,
  `CategoryTheory.Functor.PushoutProjSquare.invImage_dirImage_eq`.

## References

* Kishan Dayaram, Amartya Goswami, Zurab Janelidze, *Isbell's subfactor projections in a
  noetherian form*, arXiv:2408.05731 (2024) (source licensed under CC BY 4.0).
-/

public section

universe v₁ u₁ v₂ u₂

namespace CategoryTheory

open CategoryTheory.Functor Category Opposite
open scoped CategoryTheory.NoetherianForm

namespace Functor

/-! ### 1. Zigzags and Subobject Chasing -/

/-- A zigzag from `A` to `B` in a category `𝒞` is a finite sequence of composable forward and
backward morphisms starting at `A` and ending at `B`. -/
inductive Zigzag (𝒞 : Type u₂) [Category.{v₂} 𝒞] : 𝒞 → 𝒞 → Type (max u₂ v₂) where
  /-- The empty zigzag at object `G`. -/
  | nil (G : 𝒞) : Zigzag 𝒞 G G
  /-- Prepend a forward morphism `f : A ⟶ B` to a zigzag from `B` to `C`. -/
  | consFwd {A B C : 𝒞} (f : A ⟶ B) (rest : Zigzag 𝒞 B C) : Zigzag 𝒞 A C
  /-- Prepend a backward morphism `f : B ⟶ A` to a zigzag from `B` to `C`. -/
  | consBwd {A B C : 𝒞} (f : B ⟶ A) (rest : Zigzag 𝒞 B C) : Zigzag 𝒞 A C

namespace Zigzag

section Paths

variable {𝒞 : Type u₂} [Category.{v₂} 𝒞]

/-- A single-step forward zigzag associated to `f : A ⟶ B`. -/
def singleFwd {A B : 𝒞} (f : A ⟶ B) : Zigzag 𝒞 A B := .consFwd f (.nil B)

/-- A single-step backward zigzag associated to `f : B ⟶ A`. -/
def singleBwd {A B : 𝒞} (f : B ⟶ A) : Zigzag 𝒞 A B := .consBwd f (.nil B)

/-- The number of morphism steps in a zigzag. -/
def length {A B : 𝒞} : Zigzag 𝒞 A B → ℕ
  | .nil _ => 0
  | .consFwd _ rest => rest.length + 1
  | .consBwd _ rest => rest.length + 1

/-- Concatenation of zigzags. -/
def append {A B C : 𝒞} : Zigzag 𝒞 A B → Zigzag 𝒞 B C → Zigzag 𝒞 A C
  | .nil _, w => w
  | .consFwd f rest, w => .consFwd f (rest.append w)
  | .consBwd f rest, w => .consBwd f (rest.append w)

/-- Formal reversal of a zigzag, swapping forward and backward steps. -/
def reverse {A B : 𝒞} : Zigzag 𝒞 A B → Zigzag 𝒞 B A
  | .nil G => .nil G
  | .consFwd f rest => rest.reverse.append (singleBwd f)
  | .consBwd f rest => rest.reverse.append (singleFwd f)

/-- Functorial pushforward of a zigzag along `G : 𝒞 ⥤ 𝒟`. -/
def map {𝒟 : Type*} [Category 𝒟] (G : 𝒞 ⥤ 𝒟) {A B : 𝒞} :
    Zigzag 𝒞 A B → Zigzag 𝒟 (G.obj A) (G.obj B)
  | .nil _ => .nil _
  | .consFwd f rest => .consFwd (G.map f) (rest.map G)
  | .consBwd f rest => .consBwd (G.map f) (rest.map G)

/-- Opposite-category dual of a zigzag, reversing step order and replacing each `f` by `f.op`. -/
def opRev {A B : 𝒞} : Zigzag 𝒞 A B → Zigzag 𝒞ᵒᵖ (op B) (op A)
  | .nil G => .nil (op G)
  | .consFwd f rest => rest.opRev.append (singleFwd f.op)
  | .consBwd f rest => rest.opRev.append (singleBwd f.op)

section
variable {A B C D : 𝒞}

lemma singleFwd_def (f : A ⟶ B) : singleFwd f = .consFwd f (.nil B) := by unfold singleFwd; rfl

lemma singleBwd_def (f : B ⟶ A) : singleBwd f = .consBwd f (.nil B) := by unfold singleBwd; rfl

@[simp] lemma length_nil (G : 𝒞) : (Zigzag.nil G).length = 0 := by simp only [length]

@[simp] lemma length_consFwd (f : A ⟶ B) (rest : Zigzag 𝒞 B C) :
    (Zigzag.consFwd f rest).length = rest.length + 1 := by simp only [length]

@[simp] lemma length_consBwd (f : B ⟶ A) (rest : Zigzag 𝒞 B C) :
    (Zigzag.consBwd f rest).length = rest.length + 1 := by simp only [length]

@[simp] lemma length_singleFwd (f : A ⟶ B) : (singleFwd f).length = 1 := by
  simp only [singleFwd, length]

@[simp] lemma length_singleBwd (f : B ⟶ A) : (singleBwd f).length = 1 := by
  simp only [singleBwd, length]

@[simp] lemma nil_append (w : Zigzag 𝒞 A B) : (Zigzag.nil A).append w = w := by simp only [append]

@[simp] lemma consFwd_append (f : A ⟶ B) (rest : Zigzag 𝒞 B C) (w : Zigzag 𝒞 C D) :
    (Zigzag.consFwd f rest).append w = .consFwd f (rest.append w) := by simp only [append]

@[simp] lemma consBwd_append (f : B ⟶ A) (rest : Zigzag 𝒞 B C) (w : Zigzag 𝒞 C D) :
    (Zigzag.consBwd f rest).append w = .consBwd f (rest.append w) := by simp only [append]

@[simp] lemma singleFwd_append (f : A ⟶ B) (w : Zigzag 𝒞 B C) :
    (singleFwd f).append w = .consFwd f w := by simp only [singleFwd, append]

@[simp] lemma singleBwd_append (f : B ⟶ A) (w : Zigzag 𝒞 B C) :
    (singleBwd f).append w = .consBwd f w := by simp only [singleBwd, append]

@[simp] lemma append_nil (z : Zigzag 𝒞 A B) : z.append (.nil B) = z := by
  induction z with | nil _ => simp | consFwd _ _ ih | consBwd _ _ ih => simp [ih]

lemma append_assoc (z₁ : Zigzag 𝒞 A B) (z₂ : Zigzag 𝒞 B C) (z₃ : Zigzag 𝒞 C D) :
    (z₁.append z₂).append z₃ = z₁.append (z₂.append z₃) := by
  induction z₁ with | nil _ => simp | consFwd _ _ ih | consBwd _ _ ih => simp [ih]

@[simp] lemma length_append (z₁ : Zigzag 𝒞 A B) (z₂ : Zigzag 𝒞 B C) :
    (z₁.append z₂).length = z₁.length + z₂.length := by
  induction z₁ with
  | nil _ => simp | consFwd _ _ ih | consBwd _ _ ih => simp [ih, Nat.add_right_comm]

@[simp] lemma reverse_nil (G : 𝒞) : (Zigzag.nil G).reverse = .nil G := by simp only [reverse]

@[simp] lemma reverse_consFwd (f : A ⟶ B) (rest : Zigzag 𝒞 B C) :
    (Zigzag.consFwd f rest).reverse = rest.reverse.append (singleBwd f) := by simp only [reverse]

@[simp] lemma reverse_consBwd (f : B ⟶ A) (rest : Zigzag 𝒞 B C) :
    (Zigzag.consBwd f rest).reverse = rest.reverse.append (singleFwd f) := by simp only [reverse]

@[simp] lemma reverse_singleFwd (f : A ⟶ B) : (singleFwd f).reverse = singleBwd f := by
  simp only [singleFwd, reverse, nil_append]

@[simp] lemma reverse_singleBwd (f : B ⟶ A) : (singleBwd f).reverse = singleFwd f := by
  simp only [singleBwd, reverse, nil_append]

@[simp] lemma reverse_append (z₁ : Zigzag 𝒞 A B) (z₂ : Zigzag 𝒞 B C) :
    (z₁.append z₂).reverse = z₂.reverse.append z₁.reverse := by
  induction z₁ with | nil _ => simp | consFwd _ _ ih | consBwd _ _ ih => simp [ih, append_assoc]

@[simp] lemma reverse_reverse (z : Zigzag 𝒞 A B) : z.reverse.reverse = z := by
  induction z with | nil _ => simp | consFwd _ _ ih | consBwd _ _ ih => simp [ih]

@[simp] lemma length_reverse (z : Zigzag 𝒞 A B) : z.reverse.length = z.length := by
  induction z with | nil _ => simp | consFwd _ _ ih | consBwd _ _ ih => simp [ih]
section
variable {𝒟 : Type*} [Category 𝒟] (G : 𝒞 ⥤ 𝒟)
@[simp] lemma map_nil (A : 𝒞) : (Zigzag.nil A).map G = .nil (G.obj A) := by simp only [map]

@[simp] lemma map_consFwd (f : A ⟶ B) (rest : Zigzag 𝒞 B C) :
    (Zigzag.consFwd f rest).map G = .consFwd (G.map f) (rest.map G) := by simp only [map]

@[simp] lemma map_consBwd (f : B ⟶ A) (rest : Zigzag 𝒞 B C) :
    (Zigzag.consBwd f rest).map G = .consBwd (G.map f) (rest.map G) := by simp only [map]

@[simp] lemma map_singleFwd (f : A ⟶ B) : (singleFwd f).map G = singleFwd (G.map f) := by
  simp only [singleFwd, map]

@[simp] lemma map_singleBwd (f : B ⟶ A) : (singleBwd f).map G = singleBwd (G.map f) := by
  simp only [singleBwd, map]

@[simp] lemma map_append (z₁ : Zigzag 𝒞 A B) (z₂ : Zigzag 𝒞 B C) :
    (z₁.append z₂).map G = (z₁.map G).append (z₂.map G) := by
  induction z₁ with | nil _ => simp | consFwd _ _ ih | consBwd _ _ ih => simp [ih]
end
@[simp] lemma opRev_nil (G : 𝒞) : (Zigzag.nil G).opRev = .nil (op G) := by simp only [opRev]

@[simp] lemma opRev_consFwd (f : A ⟶ B) (rest : Zigzag 𝒞 B C) :
    (Zigzag.consFwd f rest).opRev = rest.opRev.append (singleFwd f.op) := by simp only [opRev]

@[simp] lemma opRev_consBwd (f : B ⟶ A) (rest : Zigzag 𝒞 B C) :
    (Zigzag.consBwd f rest).opRev = rest.opRev.append (singleBwd f.op) := by simp only [opRev]

@[simp] lemma opRev_singleFwd (f : A ⟶ B) : (singleFwd f).opRev = singleFwd f.op := by
  simp only [singleFwd, opRev, nil_append]

@[simp] lemma opRev_singleBwd (f : B ⟶ A) : (singleBwd f).opRev = singleBwd f.op := by
  simp only [singleBwd, opRev, nil_append]

@[simp] lemma opRev_append (z₁ : Zigzag 𝒞 A B) (z₂ : Zigzag 𝒞 B C) :
    (z₁.append z₂).opRev = z₂.opRev.append z₁.opRev := by
  induction z₁ with | nil _ => simp | consFwd _ _ ih | consBwd _ _ ih => simp [ih, append_assoc]

@[simp] lemma opRev_opRev (z : Zigzag 𝒞 A B) :
    z.opRev.opRev = map (opOpEquivalence 𝒞).inverse z := by
  induction z with | nil _ => simp | consFwd _ _ ih | consBwd _ _ ih => simp [ih]

@[simp] lemma length_opRev (z : Zigzag 𝒞 A B) : z.opRev.length = z.length := by
  induction z with | nil _ => simp | consFwd _ _ ih | consBwd _ _ ih => simp [ih]
end
end Paths

section Chasing

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm]

/-- Forward chasing along `z : Zigzag 𝒞 A B`: applies `F.dirImage` on forward steps and
`F.invImage` on backward steps from `A` to `B`. -/
noncomputable def chaseFwd {A B : 𝒞} : Zigzag 𝒞 A B → Fiber F A → Fiber F B
  | .nil _, X => X
  | .consFwd f rest, X => chaseFwd rest (F.dirImage f X)
  | .consBwd f rest, X => chaseFwd rest (F.invImage f X)

/-- Backward chasing along `z : Zigzag 𝒞 A B`: applies `F.invImage` on forward steps and
`F.dirImage` on backward steps from `B` back to `A`. -/
noncomputable def chaseBwd {A B : 𝒞} : Zigzag 𝒞 A B → Fiber F B → Fiber F A
  | .nil _, Y => Y
  | .consFwd f rest, Y => F.invImage f (chaseBwd rest Y)
  | .consBwd f rest, Y => F.dirImage f (chaseBwd rest Y)

section
variable {A B C : 𝒞}

@[simp] lemma chaseFwd_nil (G : 𝒞) (X : Fiber F G) : chaseFwd F (.nil G) X = X := by
  simp only [chaseFwd]

@[simp] lemma chaseFwd_consFwd (f : A ⟶ B) (rest : Zigzag 𝒞 B C) (X : Fiber F A) :
    chaseFwd F (.consFwd f rest) X = chaseFwd F rest (F.dirImage f X) := by simp only [chaseFwd]

@[simp] lemma chaseFwd_consBwd (f : B ⟶ A) (rest : Zigzag 𝒞 B C) (X : Fiber F A) :
    chaseFwd F (.consBwd f rest) X = chaseFwd F rest (F.invImage f X) := by simp only [chaseFwd]

@[simp] lemma chaseFwd_singleFwd (f : A ⟶ B) (X : Fiber F A) :
    chaseFwd F (singleFwd f) X = F.dirImage f X := by simp only [singleFwd, chaseFwd]

@[simp] lemma chaseFwd_singleBwd (f : B ⟶ A) (X : Fiber F A) :
    chaseFwd F (singleBwd f) X = F.invImage f X := by simp only [singleBwd, chaseFwd]

@[simp] lemma chaseBwd_nil (G : 𝒞) (Y : Fiber F G) : chaseBwd F (.nil G) Y = Y := by
  simp only [chaseBwd]

@[simp] lemma chaseBwd_consFwd (f : A ⟶ B) (rest : Zigzag 𝒞 B C) (Y : Fiber F C) :
    chaseBwd F (.consFwd f rest) Y = F.invImage f (chaseBwd F rest Y) := by simp only [chaseBwd]

@[simp] lemma chaseBwd_consBwd (f : B ⟶ A) (rest : Zigzag 𝒞 B C) (Y : Fiber F C) :
    chaseBwd F (.consBwd f rest) Y = F.dirImage f (chaseBwd F rest Y) := by simp only [chaseBwd]

@[simp] lemma chaseBwd_singleFwd (f : A ⟶ B) (Y : Fiber F B) :
    chaseBwd F (singleFwd f) Y = F.invImage f Y := by simp only [singleFwd, chaseBwd]

@[simp] lemma chaseBwd_singleBwd (f : B ⟶ A) (Y : Fiber F B) :
    chaseBwd F (singleBwd f) Y = F.dirImage f Y := by simp only [singleBwd, chaseBwd]

@[simp] lemma chaseFwd_append (z₁ : Zigzag 𝒞 A B) (z₂ : Zigzag 𝒞 B C) (X : Fiber F A) :
    chaseFwd F (z₁.append z₂) X = chaseFwd F z₂ (chaseFwd F z₁ X) := by
  induction z₁ with | nil _ => simp | consFwd _ _ ih | consBwd _ _ ih => simp [ih]

@[simp] lemma chaseBwd_append (z₁ : Zigzag 𝒞 A B) (z₂ : Zigzag 𝒞 B C) (Y : Fiber F C) :
    chaseBwd F (z₁.append z₂) Y = chaseBwd F z₁ (chaseBwd F z₂ Y) := by
  induction z₁ with | nil _ => simp | consFwd _ _ ih | consBwd _ _ ih => simp [ih]

lemma chaseFwd_mono (z : Zigzag 𝒞 A B) : Monotone (chaseFwd F z) := by
  induction z with
  | nil _ => exact monotone_id
  | consFwd f _ ih => exact fun _ _ h ↦ ih (F.dirImage_mono f h)
  | consBwd f _ ih => exact fun _ _ h ↦ ih (F.invImage_mono f h)

lemma chaseBwd_mono (z : Zigzag 𝒞 A B) : Monotone (chaseBwd F z) := by
  induction z with
  | nil _ => exact monotone_id
  | consFwd f _ ih => exact fun _ _ h ↦ F.invImage_mono f (ih h)
  | consBwd f _ ih => exact fun _ _ h ↦ F.dirImage_mono f (ih h)

@[simp] lemma reverse_chaseFwd (z : Zigzag 𝒞 A B) (Y : Fiber F B) :
    chaseFwd F z.reverse Y = chaseBwd F z Y := by
  induction z with | nil _ => simp | consFwd _ _ ih | consBwd _ _ ih => simp [ih]

@[simp] lemma reverse_chaseBwd (z : Zigzag 𝒞 A B) (X : Fiber F A) :
    chaseBwd F z.reverse X = chaseFwd F z X := by
  simpa only [reverse_reverse] using (reverse_chaseFwd F z.reverse X).symm

@[simp] lemma opRev_chaseFwd (z : Zigzag 𝒞 A B) (Y : Fiber F B) :
    chaseFwd F.op z.opRev (fiberToOp Y) = fiberToOp (chaseBwd F z Y) := by
  induction z with
  | nil _ => simp | consFwd _ _ ih => simp [ih, dirImage_op]
  | consBwd _ _ ih => simp [ih, invImage_op]

@[simp] lemma opRev_chaseBwd (z : Zigzag 𝒞 A B) (X : Fiber F A) :
    chaseBwd F.op z.opRev (fiberToOp X) = fiberToOp (chaseFwd F z X) := by
  induction z with
  | nil _ => simp | consFwd _ _ ih => simp [ih, invImage_op]
  | consBwd _ _ ih => simp [ih, dirImage_op]
end
end Chasing

end Zigzag

/-! ### 2. Exact Pullbacks of Embeddings, Pushouts of Projections, and Reciprocity -/

section ExactSquares

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]

/-- A commutative square of embeddings `u ≫ ι₁ = v ≫ ι₂` whose diagonal image equals the meet
`F.im ι₁ ⊓ F.im ι₂` (an exact pullback square of embeddings in `𝒞`). -/
structure PullbackEmbedSquare {A B C M : 𝒞}
    (ι₁ : A ⟶ B) (ι₂ : C ⟶ B) (u : M ⟶ A) (v : M ⟶ C) : Prop where
  /-- Left cospan leg `ι₁` is an embedding. -/
  isEmbed_left : F.IsEmbed ι₁
  /-- Right cospan leg `ι₂` is an embedding. -/
  isEmbed_right : F.IsEmbed ι₂
  /-- First pullback projection `u` is an embedding. -/
  isEmbed_fst : F.IsEmbed u
  /-- Second pullback projection `v` is an embedding. -/
  isEmbed_snd : F.IsEmbed v
  /-- The square commutes: `u ≫ ι₁ = v ≫ ι₂`. -/
  comm : u ≫ ι₁ = v ≫ ι₂
  /-- The image of the composite equals `F.im ι₁ ⊓ F.im ι₂`. -/
  im_eq : F.im (u ≫ ι₁) = F.im ι₁ ⊓ F.im ι₂

/-- A commutative square of projections `π₁ ≫ p = π₂ ≫ q` whose diagonal kernel equals the join
`F.ker π₁ ⊔ F.ker π₂` (an exact pushout square of projections in `𝒞`). -/
structure PushoutProjSquare {A B C Q : 𝒞}
    (π₁ : B ⟶ A) (π₂ : B ⟶ C) (p : A ⟶ Q) (q : C ⟶ Q) : Prop where
  /-- Left span leg `π₁` is a projection. -/
  isProj_left : F.IsProj π₁
  /-- Right span leg `π₂` is a projection. -/
  isProj_right : F.IsProj π₂
  /-- First pushout injection `p` is a projection. -/
  isProj_fst : F.IsProj p
  /-- Second pushout injection `q` is a projection. -/
  isProj_snd : F.IsProj q
  /-- The square commutes: `π₁ ≫ p = π₂ ≫ q`. -/
  comm : π₁ ≫ p = π₂ ≫ q
  /-- The kernel of the composite equals `F.ker π₁ ⊔ F.ker π₂`. -/
  ker_eq : F.ker (π₁ ≫ p) = F.ker π₁ ⊔ F.ker π₂

section
variable {A B C D G H M Q : 𝒞}

lemma PullbackEmbedSquare.im_eq_snd {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} {u : M ⟶ A} {v : M ⟶ C}
    (sq : PullbackEmbedSquare F ι₁ ι₂ u v) : F.im (v ≫ ι₂) = F.im ι₁ ⊓ F.im ι₂ := by
  rw [← sq.comm, sq.im_eq]

lemma PushoutProjSquare.ker_eq_snd {π₁ : B ⟶ A} {π₂ : B ⟶ C} {p : A ⟶ Q} {q : C ⟶ Q}
    (sq : PushoutProjSquare F π₁ π₂ p q) : F.ker (π₂ ≫ q) = F.ker π₁ ⊔ F.ker π₂ := by
  rw [← sq.comm, sq.ker_eq]

lemma PullbackEmbedSquare.symm {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} {u : M ⟶ A} {v : M ⟶ C}
    (sq : PullbackEmbedSquare F ι₁ ι₂ u v) : PullbackEmbedSquare F ι₂ ι₁ v u where
  isEmbed_left := sq.isEmbed_right; isEmbed_right := sq.isEmbed_left
  isEmbed_fst := sq.isEmbed_snd; isEmbed_snd := sq.isEmbed_fst
  comm := sq.comm.symm; im_eq := by rw [← sq.comm, sq.im_eq, inf_comm]

lemma PushoutProjSquare.symm {π₁ : B ⟶ A} {π₂ : B ⟶ C} {p : A ⟶ Q} {q : C ⟶ Q}
    (sq : PushoutProjSquare F π₁ π₂ p q) : PushoutProjSquare F π₂ π₁ q p where
  isProj_left := sq.isProj_right; isProj_right := sq.isProj_left
  isProj_fst := sq.isProj_snd; isProj_snd := sq.isProj_fst
  comm := sq.comm.symm; ker_eq := by rw [← sq.comm, sq.ker_eq, sup_comm]

/-- Duality between pushout-of-projections in `F` and pullback-of-embeddings in `F.op`. -/
lemma pullbackEmbedSquare_op_iff (π₁ : B ⟶ A) (π₂ : B ⟶ C) (p : A ⟶ Q) (q : C ⟶ Q) :
    PullbackEmbedSquare F.op π₁.op π₂.op p.op q.op ↔ PushoutProjSquare F π₁ π₂ p q := by
  refine ⟨fun sq ↦ ⟨(isEmbed_op_iff F π₁).1 sq.isEmbed_left,
    (isEmbed_op_iff F π₂).1 sq.isEmbed_right, (isEmbed_op_iff F p).1 sq.isEmbed_fst,
    (isEmbed_op_iff F q).1 sq.isEmbed_snd,
    Quiver.Hom.op_inj (by simpa only [op_comp] using sq.comm), ?_⟩,
    fun sq ↦ ⟨(isEmbed_op_iff F π₁).2 sq.isProj_left, (isEmbed_op_iff F π₂).2 sq.isProj_right,
      (isEmbed_op_iff F p).2 sq.isProj_fst, (isEmbed_op_iff F q).2 sq.isProj_snd,
      by simpa only [← op_comp] using congrArg Quiver.Hom.op sq.comm, ?_⟩⟩
  · have him := sq.im_eq
    rw [← op_comp, im_op, im_op, im_op, ← fiberToOp_sup] at him; exact fiberToOp_injective him
  · rw [← op_comp, im_op, im_op, im_op, ← fiberToOp_sup, sq.ker_eq]

/-- Duality between pullback-of-embeddings in `F` and pushout-of-projections in `F.op`. -/
lemma pushoutProjSquare_op_iff (ι₁ : A ⟶ B) (ι₂ : C ⟶ B) (u : M ⟶ A) (v : M ⟶ C) :
    PushoutProjSquare F.op ι₁.op ι₂.op u.op v.op ↔ PullbackEmbedSquare F ι₁ ι₂ u v := by
  refine ⟨fun sq ↦ ⟨(isProj_op_iff F ι₁).1 sq.isProj_left, (isProj_op_iff F ι₂).1 sq.isProj_right,
    (isProj_op_iff F u).1 sq.isProj_fst, (isProj_op_iff F v).1 sq.isProj_snd,
    Quiver.Hom.op_inj (by simpa only [op_comp] using sq.comm), ?_⟩,
    fun sq ↦ ⟨(isProj_op_iff F ι₁).2 sq.isEmbed_left, (isProj_op_iff F ι₂).2 sq.isEmbed_right,
      (isProj_op_iff F u).2 sq.isEmbed_fst, (isProj_op_iff F v).2 sq.isEmbed_snd,
      by simpa only [← op_comp] using congrArg Quiver.Hom.op sq.comm, ?_⟩⟩
  · have hker := sq.ker_eq
    rw [← op_comp, ker_op, ker_op, ker_op, ← fiberToOp_inf] at hker
    exact fiberToOp_injective hker
  · rw [← op_comp, ker_op, ker_op, ker_op, ← fiberToOp_inf, sq.im_eq]

private lemma isEmbed_comp_iso {ι : D ⟶ G} (hι : F.IsEmbed ι) (e : G ≅ H) :
    F.IsEmbed (ι ≫ e.hom) := by
  refine ⟨le_rfl, fun T f hf ↦ ?_⟩
  have hf' : F.im (f ≫ e.inv) ≤ F.im ι := by
    rw [F.im_comp]; have h1 := F.dirImage_mono e.inv hf
    rwa [F.im_comp, ← F.dirImage_comp, e.hom_inv_id, F.dirImage_id] at h1
  obtain ⟨f', hf', hu⟩ := hι.2 (f ≫ e.inv) hf'
  exact ⟨f', by dsimp only; rw [← Category.assoc, hf', Category.assoc, Iso.inv_hom_id,
    Category.comp_id], fun g hg ↦ hu g (by dsimp only; rw [← hg, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id])⟩

/-- Canonical reflexive pullback square `(ι, ι, 𝟙 A, 𝟙 A)` for any embedding `ι : A ⟶ B`. -/
lemma PullbackEmbedSquare.refl {ι : A ⟶ B} (hι : F.IsEmbed ι) :
    PullbackEmbedSquare F ι ι (𝟙 A) (𝟙 A) where
  isEmbed_left := hι; isEmbed_right := hι; isEmbed_fst := F.isEmbed_of_isIso (𝟙 A)
  isEmbed_snd := F.isEmbed_of_isIso (𝟙 A); comm := rfl; im_eq := by simp [Category.id_comp]

/-- Canonical reflexive pushout square `(π, π, 𝟙 A, 𝟙 A)` for any projection `π : B ⟶ A`. -/
lemma PushoutProjSquare.refl {π : B ⟶ A} (hπ : F.IsProj π) :
    PushoutProjSquare F π π (𝟙 A) (𝟙 A) :=
  (pullbackEmbedSquare_op_iff F π π (𝟙 A) (𝟙 A)).1
    (PullbackEmbedSquare.refl F.op ((isEmbed_op_iff F π).2 hπ))

/-- Pullback square along an isomorphism `e : A ⟶ B` on the left and an embedding `ι₂ : C ⟶ B`. -/
lemma PullbackEmbedSquare.of_isIso_left (e : A ⟶ B) [IsIso e] {ι₂ : C ⟶ B} (hι : F.IsEmbed ι₂) :
    PullbackEmbedSquare F e ι₂ (ι₂ ≫ CategoryTheory.inv e) (𝟙 C) where
  isEmbed_left := F.isEmbed_of_isIso e; isEmbed_right := hι
  isEmbed_fst := isEmbed_comp_iso F hι (asIso e).symm; isEmbed_snd := F.isEmbed_of_isIso (𝟙 C)
  comm := by simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  im_eq := by
    have him : F.im e = ⊤ := le_antisymm le_top (by
      rw [im_def, ← F.dirImage_id (⊤ : Fiber F B), ← IsIso.inv_hom_id e, F.dirImage_comp]
      exact F.dirImage_mono e le_top)
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, him, top_inf_eq]

/-- Pullback square along embedding `ι₁ : A ⟶ B` and isomorphism `e : C ⟶ B` on the right. -/
lemma PullbackEmbedSquare.of_isIso_right {ι₁ : A ⟶ B} (hι : F.IsEmbed ι₁) (e : C ⟶ B) [IsIso e] :
    PullbackEmbedSquare F ι₁ e (𝟙 A) (ι₁ ≫ CategoryTheory.inv e) :=
  (PullbackEmbedSquare.of_isIso_left F e hι).symm

/-- Pushout square along an isomorphism `e : B ⟶ A` on the left and a projection `π₂ : B ⟶ C`. -/
lemma PushoutProjSquare.of_isIso_left (e : B ⟶ A) [IsIso e] {π₂ : B ⟶ C} (hπ : F.IsProj π₂) :
    PushoutProjSquare F e π₂ (CategoryTheory.inv e ≫ π₂) (𝟙 C) := by
  rw [← pullbackEmbedSquare_op_iff, op_comp, op_inv, op_id]
  exact PullbackEmbedSquare.of_isIso_left F.op e.op ((isEmbed_op_iff F π₂).2 hπ)

/-- Pushout square along a projection `π₁ : B ⟶ A` and an isomorphism `e : B ⟶ C` on the right. -/
lemma PushoutProjSquare.of_isIso_right {π₁ : B ⟶ A} (hπ : F.IsProj π₁) (e : B ⟶ C) [IsIso e] :
    PushoutProjSquare F π₁ e (𝟙 A) (CategoryTheory.inv e ≫ π₁) :=
  (PushoutProjSquare.of_isIso_left F e hπ).symm
end

section NoetherianSquares
variable [F.IsModularForm] [F.IsNoetherianForm] {A B C D G M N Q R T : 𝒞}

/-- Existence of an exact pullback square for any cospan of embeddings `ι₁`, `ι₂`. -/
theorem exists_pullbackEmbedSquare {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} (h₁ : F.IsEmbed ι₁)
    (h₂ : F.IsEmbed ι₂) : ∃ (M : 𝒞) (u : M ⟶ A) (v : M ⟶ C), PullbackEmbedSquare F ι₁ ι₂ u v := by
  have hcon := IsNoetherianForm.isConormal_inf (F.isConormal_im ι₁) (F.isConormal_im ι₂)
  obtain ⟨M, m, hm⟩ := F.exists_embedAt_of_isConormal hcon
  have hm_im : F.im m = F.im ι₁ ⊓ F.im ι₂ := hm.im_eq F hcon
  obtain ⟨u, hu, _⟩ := h₁.2 m (hm_im ▸ inf_le_left)
  obtain ⟨v, hv, _⟩ := h₂.2 m (hm_im ▸ inf_le_right)
  have hker : ∀ {E : 𝒞} (f : M ⟶ E) (g : E ⟶ B), f ≫ g = m → F.IsEmbed f := fun f g hfg ↦
    (F.isEmbed_iff_ker_eq_bot _).2 <| le_bot_iff.1 <| by
      rw [← hm.ker_eq_bot F, ← hfg, F.ker_comp]; exact F.ker_le_invImage f _
  exact ⟨M, u, v, ⟨h₁, h₂, hker u ι₁ hu, hker v ι₂ hv, hu.trans hv.symm, by rw [hu, hm_im]⟩⟩

/-- Existence of an exact pushout square for any span of projections `π₁`, `π₂`. -/
theorem exists_pushoutProjSquare {π₁ : B ⟶ A} {π₂ : B ⟶ C} (h₁ : F.IsProj π₁)
    (h₂ : F.IsProj π₂) : ∃ (Q : 𝒞) (p : A ⟶ Q) (q : C ⟶ Q), PushoutProjSquare F π₁ π₂ p q := by
  obtain ⟨Q', p', q', sq⟩ :=
    exists_pullbackEmbedSquare F.op ((isEmbed_op_iff F π₁).2 h₁) ((isEmbed_op_iff F π₂).2 h₂)
  refine ⟨Q'.unop, p'.unop, q'.unop, ?_⟩
  rw [← pullbackEmbedSquare_op_iff, Quiver.Hom.op_unop, Quiver.Hom.op_unop]; exact sq

lemma PullbackEmbedSquare.isEmbedAt {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} {u : M ⟶ A} {v : M ⟶ C}
    (sq : PullbackEmbedSquare F ι₁ ι₂ u v) : F.IsEmbedAt (F.im ι₁ ⊓ F.im ι₂) (u ≫ ι₁) := by
  rw [← sq.im_eq]; exact sq.isEmbed_fst.comp F sq.isEmbed_left

/-- Universal property of `PullbackEmbedSquare`: any compatible cone `(f₁, f₂)` factors uniquely
through `(u, v)`. -/
theorem PullbackEmbedSquare.lift {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} {u : M ⟶ A} {v : M ⟶ C}
    (sq : PullbackEmbedSquare F ι₁ ι₂ u v) (f₁ : T ⟶ A) (f₂ : T ⟶ C)
    (hf : f₁ ≫ ι₁ = f₂ ≫ ι₂) : ∃! w : T ⟶ M, w ≫ u = f₁ ∧ w ≫ v = f₂ := by
  have : Mono ι₁ := sq.isEmbed_left.mono F; have : Mono ι₂ := sq.isEmbed_right.mono F
  have : Mono u := sq.isEmbed_fst.mono F
  obtain ⟨w, hw, _⟩ := (sq.isEmbedAt F).2 (f₁ ≫ ι₁) (le_inf
    (by rw [F.im_comp]; exact F.dirImage_le_im ι₁ _)
    (by rw [hf, F.im_comp]; exact F.dirImage_le_im ι₂ _))
  have hw₁ : w ≫ u = f₁ := by rw [← cancel_mono ι₁, Category.assoc]; exact hw
  exact ⟨w, ⟨hw₁, by rw [← cancel_mono ι₂, Category.assoc, ← sq.comm, ← Category.assoc, hw₁, hf]⟩,
    fun w' ⟨hw'₁, _⟩ ↦ by rw [← cancel_mono u]; exact hw'₁.trans hw₁.symm⟩

/-- Universal property of `PushoutProjSquare`: any compatible cocone `(f₁, f₂)` factors uniquely
through `(p, q)`. -/
theorem PushoutProjSquare.desc {π₁ : B ⟶ A} {π₂ : B ⟶ C} {p : A ⟶ Q} {q : C ⟶ Q}
    (sq : PushoutProjSquare F π₁ π₂ p q) (f₁ : A ⟶ T) (f₂ : C ⟶ T)
    (hf : π₁ ≫ f₁ = π₂ ≫ f₂) : ∃! w : Q ⟶ T, p ≫ w = f₁ ∧ q ≫ w = f₂ := by
  obtain ⟨w, ⟨hw₁, hw₂⟩, hu⟩ := ((pullbackEmbedSquare_op_iff F π₁ π₂ p q).2 sq).lift F.op
    f₁.op f₂.op (by simpa only [← op_comp] using congrArg Quiver.Hom.op hf)
  refine ⟨w.unop, ⟨Quiver.Hom.op_inj (by simpa only [op_comp, Quiver.Hom.op_unop] using hw₁),
    Quiver.Hom.op_inj (by simpa only [op_comp, Quiver.Hom.op_unop] using hw₂)⟩,
    fun w' ⟨hw'₁, hw'₂⟩ ↦ Quiver.Hom.op_inj (by
      simpa only [Quiver.Hom.op_unop] using (hu w'.op
        ⟨by simpa only [← op_comp] using congrArg Quiver.Hom.op hw'₁,
         by simpa only [← op_comp] using congrArg Quiver.Hom.op hw'₂⟩))⟩

section
variable {M₁ M₂ : 𝒞} {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} {u₁ : M₁ ⟶ A} {v₁ : M₁ ⟶ C} {u₂ : M₂ ⟶ A}
  {v₂ : M₂ ⟶ C} (sq₁ : PullbackEmbedSquare F ι₁ ι₂ u₁ v₁)
  (sq₂ : PullbackEmbedSquare F ι₁ ι₂ u₂ v₂)
/-- Canonical isomorphism between two exact pullback corners for the same cospan `(ι₁, ι₂)`. -/
noncomputable def PullbackEmbedSquare.uniqueIso : M₁ ≅ M₂ := by
  have : Mono u₁ := sq₁.isEmbed_fst.mono F; have : Mono u₂ := sq₂.isEmbed_fst.mono F
  have h12 := sq₂.lift F u₁ v₁ sq₁.comm; have h21 := sq₁.lift F u₂ v₂ sq₂.comm
  exact ⟨h12.choose, h21.choose,
    by rw [← cancel_mono u₁, Category.assoc, h21.choose_spec.1.1, h12.choose_spec.1.1,
      Category.id_comp],
    by rw [← cancel_mono u₂, Category.assoc, h12.choose_spec.1.1, h21.choose_spec.1.1,
      Category.id_comp]⟩

@[simp] lemma PullbackEmbedSquare.uniqueIso_hom_fst : (sq₁.uniqueIso F sq₂).hom ≫ u₂ = u₁ :=
  (sq₂.lift F u₁ v₁ sq₁.comm).choose_spec.1.1

@[simp] lemma PullbackEmbedSquare.uniqueIso_hom_snd : (sq₁.uniqueIso F sq₂).hom ≫ v₂ = v₁ :=
  (sq₂.lift F u₁ v₁ sq₁.comm).choose_spec.1.2
end
section
variable {Q₁ Q₂ : 𝒞} {π₁ : B ⟶ A} {π₂ : B ⟶ C} {p₁ : A ⟶ Q₁} {q₁ : C ⟶ Q₁} {p₂ : A ⟶ Q₂}
  {q₂ : C ⟶ Q₂} (sq₁ : PushoutProjSquare F π₁ π₂ p₁ q₁)
  (sq₂ : PushoutProjSquare F π₁ π₂ p₂ q₂)
/-- Canonical isomorphism between two exact pushout corners for the same span `(π₁, π₂)`. -/
noncomputable def PushoutProjSquare.uniqueIso : Q₁ ≅ Q₂ := by
  have : Epi p₁ := sq₁.isProj_fst.epi F; have : Epi p₂ := sq₂.isProj_fst.epi F
  have h12 := sq₁.desc F p₂ q₂ sq₂.comm; have h21 := sq₂.desc F p₁ q₁ sq₁.comm
  exact ⟨h12.choose, h21.choose,
    by rw [← cancel_epi p₁, ← Category.assoc, h12.choose_spec.1.1, h21.choose_spec.1.1,
      Category.comp_id],
    by rw [← cancel_epi p₂, ← Category.assoc, h21.choose_spec.1.1, h12.choose_spec.1.1,
      Category.comp_id]⟩

@[simp] lemma PushoutProjSquare.uniqueIso_hom_fst : p₁ ≫ (sq₁.uniqueIso F sq₂).hom = p₂ :=
  (sq₁.desc F p₂ q₂ sq₂.comm).choose_spec.1.1

@[simp] lemma PushoutProjSquare.uniqueIso_hom_snd : q₁ ≫ (sq₁.uniqueIso F sq₂).hom = q₂ :=
  (sq₁.desc F p₂ q₂ sq₂.comm).choose_spec.1.2
end

lemma PullbackEmbedSquare.im_fst_eq {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} {u : M ⟶ A} {v : M ⟶ C}
    (sq : PullbackEmbedSquare F ι₁ ι₂ u v) : F.im u = F.invImage ι₁ (F.im ι₂) := by
  apply (F.isEmbed_iff_dirImage_injective ι₁).1 sq.isEmbed_left
  rw [← F.im_comp, sq.im_eq, inf_comm, F.dirImage_invImage]

lemma PullbackEmbedSquare.im_snd_eq {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} {u : M ⟶ A} {v : M ⟶ C}
    (sq : PullbackEmbedSquare F ι₁ ι₂ u v) : F.im v = F.invImage ι₂ (F.im ι₁) :=
  sq.symm.im_fst_eq F

/-- Frobenius reciprocity for embeddings (valid for all fiber elements `X`,
without conormality). -/
theorem dirImage_inf_invImage_of_isEmbed {ι : D ⟶ G} (hι : F.IsEmbed ι) (X : Fiber F D)
    (Y : Fiber F G) : F.dirImage ι (X ⊓ F.invImage ι Y) = F.dirImage ι X ⊓ Y := by
  rw [F.dirImage_inf_of_ker_le ι (hι.ker_eq_bot F ▸ bot_le) (F.ker_le_invImage ι Y),
    F.dirImage_invImage, inf_left_comm, inf_eq_left.2 (F.dirImage_le_im ι X), inf_comm]

/-- Dual Frobenius reciprocity for projections (valid for all `Y`, without normality). -/
theorem invImage_sup_dirImage_of_isProj {π : G ⟶ Q} (hπ : F.IsProj π) (X : Fiber F G)
    (Y : Fiber F Q) : F.invImage π (F.dirImage π X ⊔ Y) = X ⊔ F.invImage π Y := by
  have h := dirImage_inf_invImage_of_isEmbed F.op ((isEmbed_op_iff F π).2 hπ)
    (fiberToOp Y) (fiberToOp X)
  rw [invImage_op, ← fiberToOp_sup, dirImage_op, dirImage_op, ← fiberToOp_sup] at h
  exact fiberToOp_injective (by simpa only [sup_comm] using h)

/-- Beck--Chevalley formula along an exact pullback square of embeddings. -/
theorem PullbackEmbedSquare.dirImage_invImage_eq {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} {u : M ⟶ A}
    {v : M ⟶ C} (sq : PullbackEmbedSquare F ι₁ ι₂ u v) (X : Fiber F A) :
    F.dirImage v (F.invImage u X) = F.invImage ι₂ (F.dirImage ι₁ X) := by
  apply (F.isEmbed_iff_dirImage_injective ι₂).1 sq.isEmbed_right
  rw [← F.dirImage_comp, ← sq.comm, F.dirImage_comp, F.dirImage_invImage, sq.im_fst_eq F,
    dirImage_inf_invImage_of_isEmbed F sq.isEmbed_left, F.dirImage_invImage]

/-- Symmetric Beck--Chevalley formula along an exact pullback square of embeddings. -/
theorem PullbackEmbedSquare.dirImage_invImage_eq_symm {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} {u : M ⟶ A}
    {v : M ⟶ C} (sq : PullbackEmbedSquare F ι₁ ι₂ u v) (Y : Fiber F C) :
    F.dirImage u (F.invImage v Y) = F.invImage ι₁ (F.dirImage ι₂ Y) :=
  sq.symm.dirImage_invImage_eq F Y

/-- Beck--Chevalley formula along an exact pushout square of projections. -/
theorem PushoutProjSquare.invImage_dirImage_eq {π₁ : B ⟶ A} {π₂ : B ⟶ C} {p : A ⟶ Q} {q : C ⟶ Q}
    (sq : PushoutProjSquare F π₁ π₂ p q) (X : Fiber F A) :
    F.invImage q (F.dirImage p X) = F.dirImage π₂ (F.invImage π₁ X) := by
  have h := ((pullbackEmbedSquare_op_iff F π₁ π₂ p q).2 sq).dirImage_invImage_eq F.op
    (fiberToOp X)
  rw [invImage_op, dirImage_op, dirImage_op, invImage_op] at h; exact fiberToOp_injective h

/-- Symmetric Beck--Chevalley formula along an exact pushout square of projections. -/
theorem PushoutProjSquare.invImage_dirImage_eq_symm {π₁ : B ⟶ A} {π₂ : B ⟶ C} {p : A ⟶ Q}
    {q : C ⟶ Q} (sq : PushoutProjSquare F π₁ π₂ p q) (Y : Fiber F C) :
    F.invImage p (F.dirImage q Y) = F.dirImage π₁ (F.invImage π₂ Y) :=
  sq.symm.invImage_dirImage_eq F Y

/-- Left pasting law for exact pullback squares of embeddings. -/
theorem PullbackEmbedSquare.paste_left {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} {u : M ⟶ A} {v : M ⟶ C}
    {f : D ⟶ A} {a : N ⟶ D} {b : N ⟶ M} (sq₁ : PullbackEmbedSquare F ι₁ ι₂ u v)
    (sq₂ : PullbackEmbedSquare F f u a b) : PullbackEmbedSquare F (f ≫ ι₁) ι₂ a (b ≫ v) where
  isEmbed_left := sq₂.isEmbed_left.comp F sq₁.isEmbed_left; isEmbed_right := sq₁.isEmbed_right
  isEmbed_fst := sq₂.isEmbed_fst; isEmbed_snd := sq₂.isEmbed_snd.comp F sq₁.isEmbed_snd
  comm := by rw [← Category.assoc, sq₂.comm, Category.assoc, sq₁.comm, Category.assoc]
  im_eq := by
    rw [← Category.assoc, F.im_comp, sq₂.im_eq, sq₁.im_fst_eq F,
      dirImage_inf_invImage_of_isEmbed F sq₁.isEmbed_left, ← F.im_comp]

/-- Right pasting law for exact pullback squares of embeddings. -/
theorem PullbackEmbedSquare.paste_right {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} {u : M ⟶ A} {v : M ⟶ C}
    {g : D ⟶ C} {a : N ⟶ M} {b : N ⟶ D} (sq₁ : PullbackEmbedSquare F ι₁ ι₂ u v)
    (sq₂ : PullbackEmbedSquare F v g a b) : PullbackEmbedSquare F ι₁ (g ≫ ι₂) (a ≫ u) b :=
  (sq₁.symm.paste_left F sq₂.symm).symm

/-- Left pasting law for exact pushout squares of projections. -/
theorem PushoutProjSquare.paste_left {π₁ : B ⟶ A} {π₂ : B ⟶ C} {p : A ⟶ Q} {q : C ⟶ Q}
    {f : A ⟶ D} {a : D ⟶ R} {b : Q ⟶ R} (sq₁ : PushoutProjSquare F π₁ π₂ p q)
    (sq₂ : PushoutProjSquare F f p a b) : PushoutProjSquare F (π₁ ≫ f) π₂ a (q ≫ b) := by
  rw [← pullbackEmbedSquare_op_iff, op_comp, op_comp]
  exact PullbackEmbedSquare.paste_left F.op ((pullbackEmbedSquare_op_iff F π₁ π₂ p q).2 sq₁)
    ((pullbackEmbedSquare_op_iff F f p a b).2 sq₂)

/-- Right pasting law for exact pushout squares of projections. -/
theorem PushoutProjSquare.paste_right {π₁ : B ⟶ A} {π₂ : B ⟶ C} {p : A ⟶ Q} {q : C ⟶ Q}
    {g : C ⟶ D} {a : Q ⟶ R} {b : D ⟶ R} (sq₁ : PushoutProjSquare F π₁ π₂ p q)
    (sq₂ : PushoutProjSquare F q g a b) : PushoutProjSquare F π₁ (π₂ ≫ g) (p ≫ a) b :=
  (sq₁.symm.paste_left F sq₂.symm).symm

end NoetherianSquares
end ExactSquares

/-! ### 3. Zigzag Equivalence and Induced Morphisms -/

namespace Zigzag

section Equivalence

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]

/-- Elementary equivalence steps generating zigzag equivalence in a form `F : 𝒳 ⥤ 𝒞`. -/
inductive EquivStep (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm]
    [F.IsBoundedLatticeFibers] : ∀ {G H : 𝒞}, Zigzag 𝒞 G H → Zigzag 𝒞 G H → Prop where
  /-- Identify the empty zigzag with the identity forward step. -/
  | nil_singleFwd (G : 𝒞) : EquivStep F (.nil G) (singleFwd (𝟙 G))
  /-- Identify the empty zigzag with the identity backward step. -/
  | nil_singleBwd (G : 𝒞) : EquivStep F (.nil G) (singleBwd (𝟙 G))
  /-- Compose two consecutive forward steps. -/
  | compFwd {A B C D : 𝒞} (f : A ⟶ B) (g : B ⟶ C) (rest : Zigzag 𝒞 C D) :
      EquivStep F (.consFwd f (.consFwd g rest)) (.consFwd (f ≫ g) rest)
  /-- Compose two consecutive backward steps. -/
  | compBwd {A B C D : 𝒞} (f : B ⟶ A) (g : C ⟶ B) (rest : Zigzag 𝒞 C D) :
      EquivStep F (.consBwd f (.consBwd g rest)) (.consBwd (g ≫ f) rest)
  /-- Replace a forward-then-backward embedding cospan by its exact pullback span. -/
  | pullbackEmbed {A B C M D : 𝒞} {ι₁ : A ⟶ B} {ι₂ : C ⟶ B} {u : M ⟶ A} {v : M ⟶ C}
      (sq : PullbackEmbedSquare F ι₁ ι₂ u v) (rest : Zigzag 𝒞 C D) :
      EquivStep F (.consFwd ι₁ (.consBwd ι₂ rest)) (.consBwd u (.consFwd v rest))
  /-- Replace a backward-then-forward projection span by its exact pushout cospan. -/
  | pushoutProj {A B C Q D : 𝒞} {π₁ : B ⟶ A} {π₂ : B ⟶ C} {p : A ⟶ Q} {q : C ⟶ Q}
      (sq : PushoutProjSquare F π₁ π₂ p q) (rest : Zigzag 𝒞 C D) :
      EquivStep F (.consBwd π₁ (.consFwd π₂ rest)) (.consFwd p (.consBwd q rest))
  /-- Congruence under prepending a forward step. -/
  | congr_consFwd {A B C : 𝒞} (f : A ⟶ B) {z₁ z₂ : Zigzag 𝒞 B C} (h : EquivStep F z₁ z₂) :
      EquivStep F (.consFwd f z₁) (.consFwd f z₂)
  /-- Congruence under prepending a backward step. -/
  | congr_consBwd {A B C : 𝒞} (f : B ⟶ A) {z₁ z₂ : Zigzag 𝒞 B C} (h : EquivStep F z₁ z₂) :
      EquivStep F (.consBwd f z₁) (.consBwd f z₂)

section
variable (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]
  {G H : 𝒞}
/-- Zigzag equivalence generated by `Zigzag.EquivStep F`. -/
def Equiv (z₁ z₂ : Zigzag 𝒞 G H) : Prop := Relation.EqvGen (EquivStep F) z₁ z₂

lemma equiv_def (z₁ z₂ : Zigzag 𝒞 G H) :
    Equiv F z₁ z₂ = Relation.EqvGen (EquivStep F) z₁ z₂ := by unfold Equiv; rfl

lemma equiv_iff {z₁ z₂ : Zigzag 𝒞 G H} :
    Equiv F z₁ z₂ ↔ Relation.EqvGen (EquivStep F) z₁ z₂ := Iff.rfl

lemma Equiv.of_step {z₁ z₂ : Zigzag 𝒞 G H} (h : EquivStep F z₁ z₂) : Equiv F z₁ z₂ :=
  Relation.EqvGen.rel z₁ z₂ h

@[refl] lemma Equiv.refl (z : Zigzag 𝒞 G H) : Equiv F z z := Relation.EqvGen.refl z
end

section
variable {F : 𝒳 ⥤ 𝒞} [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]
  {G H : 𝒞}
@[symm] lemma Equiv.symm {z₁ z₂ : Zigzag 𝒞 G H} (h : Equiv F z₁ z₂) : Equiv F z₂ z₁ :=
  Relation.EqvGen.symm z₁ z₂ h

@[trans] lemma Equiv.trans {z₁ z₂ z₃ : Zigzag 𝒞 G H} (h₁₂ : Equiv F z₁ z₂)
    (h₂₃ : Equiv F z₂ z₃) : Equiv F z₁ z₃ := Relation.EqvGen.trans z₁ z₂ z₃ h₁₂ h₂₃
end

section
variable (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]
  {A B C G H : 𝒞}

lemma Equiv.congr_consFwd (f : A ⟶ B) {z₁ z₂ : Zigzag 𝒞 B C} (h : Equiv F z₁ z₂) :
    Equiv F (.consFwd f z₁) (.consFwd f z₂) := by
  induction h with
  | rel _ _ hs => exact Equiv.of_step F (.congr_consFwd f hs)
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ a b => exact a.trans b

lemma Equiv.congr_consBwd (f : B ⟶ A) {z₁ z₂ : Zigzag 𝒞 B C} (h : Equiv F z₁ z₂) :
    Equiv F (.consBwd f z₁) (.consBwd f z₂) := by
  induction h with
  | rel _ _ hs => exact Equiv.of_step F (.congr_consBwd f hs)
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ a b => exact a.trans b

lemma Equiv.congr_append_right (z : Zigzag 𝒞 A B) {w₁ w₂ : Zigzag 𝒞 B C} (hw : Equiv F w₁ w₂) :
    Equiv F (z.append w₁) (z.append w₂) := by
  induction z with
  | nil _ => exact hw | consFwd f _ ih => exact Equiv.congr_consFwd F f (ih hw)
  | consBwd f _ ih => exact Equiv.congr_consBwd F f (ih hw)

section NoetherianEquiv
variable [F.IsModularForm] [F.IsNoetherianForm]
private lemma exists_proj_embed_factorization (f : G ⟶ H) :
    ∃ (I : 𝒞) (p : G ⟶ I) (ι : I ⟶ H), F.IsProj p ∧ F.IsEmbed ι ∧ p ≫ ι = f := by
  obtain ⟨Q, I, π, h, ι, hπ, hι, hfac⟩ := IsNoetherianForm.exists_factorization (F := F) f
  exact ⟨I, π ≫ h.hom, ι, ((F.isProjAt_iff_of_iso h).2 hπ).isProj, hι.isEmbed,
    by simpa only [Category.assoc] using hfac⟩

/-- Prepending `consFwd (𝟙 G)` preserves zigzag equivalence in a noetherian form. -/
lemma Equiv.consFwd_id (z : Zigzag 𝒞 G H) : Equiv F (.consFwd (𝟙 G) z) z := by
  induction z with
  | nil _ => exact (Equiv.of_step F (.nil_singleFwd _)).symm
  | consFwd f r _ => simpa only [Category.id_comp] using Equiv.of_step F (.compFwd (𝟙 _) f r)
  | consBwd f rest ih =>
      obtain ⟨I, p, ι, hp, hι, hfac⟩ := exists_proj_embed_factorization F f
      have h2 : Equiv F (.consFwd (𝟙 _) (.consBwd ι (.consBwd p rest)))
          (.consBwd ι (.consFwd (𝟙 I) (.consBwd p rest))) := by
        simpa only [IsIso.inv_id, Category.comp_id] using Equiv.of_step F
          (.pullbackEmbed (PullbackEmbedSquare.of_isIso_left F (𝟙 _) hι) (.consBwd p rest))
      have h3 : Equiv F (.consBwd ι (.consFwd (𝟙 I) (.consBwd p rest)))
          (.consBwd ι (.consBwd p (.consFwd (𝟙 _) rest))) := Equiv.congr_consBwd F ι <| by
        simpa only [IsIso.inv_id, Category.id_comp] using (Equiv.of_step F
          (.pushoutProj (PushoutProjSquare.of_isIso_right F hp (𝟙 _)) rest)).symm
      exact (Equiv.congr_consFwd F (𝟙 _) (hfac ▸ (Equiv.of_step F
        (.compBwd ι p rest)).symm)).trans <| h2.trans <| h3.trans <|
          (hfac ▸ Equiv.of_step F (.compBwd ι p (.consFwd (𝟙 _) rest))).trans
            (Equiv.congr_consBwd F f ih)

/-- Prepending `consBwd (𝟙 G)` preserves zigzag equivalence in a noetherian form. -/
lemma Equiv.consBwd_id (z : Zigzag 𝒞 G H) : Equiv F (.consBwd (𝟙 G) z) z := by
  induction z with
  | nil _ => exact (Equiv.of_step F (.nil_singleBwd _)).symm
  | consBwd f r _ => simpa only [Category.comp_id] using Equiv.of_step F (.compBwd (𝟙 _) f r)
  | consFwd f rest ih =>
      obtain ⟨I, p, ι, hp, hι, hfac⟩ := exists_proj_embed_factorization F f
      have h2 : Equiv F (.consBwd (𝟙 _) (.consFwd p (.consFwd ι rest)))
          (.consFwd p (.consBwd (𝟙 I) (.consFwd ι rest))) := by
        simpa only [IsIso.inv_id, Category.id_comp] using Equiv.of_step F
          (.pushoutProj (PushoutProjSquare.of_isIso_left F (𝟙 _) hp) (.consFwd ι rest))
      have h3 : Equiv F (.consFwd p (.consBwd (𝟙 I) (.consFwd ι rest)))
          (.consFwd p (.consFwd ι (.consBwd (𝟙 _) rest))) := Equiv.congr_consFwd F p <| by
        simpa only [IsIso.inv_id, Category.comp_id] using (Equiv.of_step F
          (.pullbackEmbed (PullbackEmbedSquare.of_isIso_right F hι (𝟙 _)) rest)).symm
      exact (Equiv.congr_consBwd F (𝟙 _) (hfac ▸ (Equiv.of_step F
        (.compFwd p ι rest)).symm)).trans <| h2.trans <| h3.trans <|
          (hfac ▸ Equiv.of_step F (.compFwd p ι (.consBwd (𝟙 _) rest))).trans
            (Equiv.congr_consFwd F f ih)

private lemma EquivStep.append_left {z₁ z₂ : Zigzag 𝒞 A B} (h : EquivStep F z₁ z₂)
    (w : Zigzag 𝒞 B C) : Equiv F (z₁.append w) (z₂.append w) := by
  induction h with
  | nil_singleFwd _ => exact (Equiv.consFwd_id F w).symm
  | nil_singleBwd _ => exact (Equiv.consBwd_id F w).symm
  | compFwd f g rest => exact Equiv.of_step F (.compFwd f g (rest.append w))
  | compBwd f g rest => exact Equiv.of_step F (.compBwd f g (rest.append w))
  | pullbackEmbed sq rest => exact Equiv.of_step F (.pullbackEmbed sq (rest.append w))
  | pushoutProj sq rest => exact Equiv.of_step F (.pushoutProj sq (rest.append w))
  | congr_consFwd f _ ih => exact Equiv.congr_consFwd F f (ih w)
  | congr_consBwd f _ ih => exact Equiv.congr_consBwd F f (ih w)

lemma Equiv.congr_append_left {z₁ z₂ : Zigzag 𝒞 A B} (hz : Equiv F z₁ z₂) (w : Zigzag 𝒞 B C) :
    Equiv F (z₁.append w) (z₂.append w) := by
  induction hz with
  | rel _ _ hs => exact hs.append_left F w
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ a b => exact a.trans b

/-- Congruence of zigzag equivalence under concatenation on both sides. -/
lemma Equiv.congr_append {z₁ z₂ : Zigzag 𝒞 A B} {w₁ w₂ : Zigzag 𝒞 B C} (hz : Equiv F z₁ z₂)
    (hw : Equiv F w₁ w₂) : Equiv F (z₁.append w₁) (z₂.append w₂) :=
  (Equiv.congr_append_left F hz w₁).trans (Equiv.congr_append_right F z₂ hw)

private lemma EquivStep.opRev {z₁ z₂ : Zigzag 𝒞 A B} (h : EquivStep F z₁ z₂) :
    Equiv F.op z₁.opRev z₂.opRev := by
  induction h with
  | nil_singleFwd G => exact Equiv.of_step F.op (.nil_singleFwd (op G))
  | nil_singleBwd G => exact Equiv.of_step F.op (.nil_singleBwd (op G))
  | compFwd f g _ =>
      simp only [opRev_consFwd, op_comp, append_assoc, singleFwd_append]
      exact Equiv.congr_append_right F.op _ (Equiv.of_step F.op (.compFwd g.op f.op (.nil _)))
  | compBwd f g _ =>
      simp only [opRev_consBwd, op_comp, append_assoc, singleBwd_append]
      exact Equiv.congr_append_right F.op _ (Equiv.of_step F.op (.compBwd g.op f.op (.nil _)))
  | @pullbackEmbed _ _ _ _ _ ι₁ ι₂ u v sq _ =>
      simp only [opRev_consFwd, opRev_consBwd, append_assoc, singleBwd_append, singleFwd_append]
      exact Equiv.congr_append_right F.op _ (Equiv.of_step F.op
        (.pushoutProj ((pushoutProjSquare_op_iff F ι₂ ι₁ v u).2 sq.symm) (.nil _)))
  | @pushoutProj _ _ _ _ _ π₁ π₂ p q sq _ =>
      simp only [opRev_consBwd, opRev_consFwd, append_assoc, singleFwd_append, singleBwd_append]
      exact Equiv.congr_append_right F.op _ (Equiv.of_step F.op
        (.pullbackEmbed ((pullbackEmbedSquare_op_iff F π₂ π₁ q p).2 sq.symm) (.nil _)))
  | congr_consFwd f _ ih => exact Equiv.congr_append_left F.op ih (singleFwd f.op)
  | congr_consBwd f _ ih => exact Equiv.congr_append_left F.op ih (singleBwd f.op)

/-- Zigzag equivalence is preserved by opposite-category reversal `opRev`. -/
lemma Equiv.opRev {z₁ z₂ : Zigzag 𝒞 A B} (h : Equiv F z₁ z₂) : Equiv F.op z₁.opRev z₂.opRev := by
  induction h with
  | rel _ _ hs => exact hs.opRev F
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ a b => exact a.trans b

private lemma EquivStep.reverse {z₁ z₂ : Zigzag 𝒞 A B} (h : EquivStep F z₁ z₂) :
    Equiv F z₁.reverse z₂.reverse := by
  induction h with
  | nil_singleFwd G => exact Equiv.of_step F (.nil_singleBwd G)
  | nil_singleBwd G => exact Equiv.of_step F (.nil_singleFwd G)
  | compFwd f g _ =>
      simp only [reverse_consFwd, append_assoc, singleBwd_append]
      exact Equiv.congr_append_right F _ (Equiv.of_step F (.compBwd g f (.nil _)))
  | compBwd f g _ =>
      simp only [reverse_consBwd, append_assoc, singleFwd_append]
      exact Equiv.congr_append_right F _ (Equiv.of_step F (.compFwd g f (.nil _)))
  | pullbackEmbed sq _ =>
      simp only [reverse_consFwd, reverse_consBwd, append_assoc, singleFwd_append,
        singleBwd_append]
      exact Equiv.congr_append_right F _ (Equiv.of_step F (.pullbackEmbed sq.symm (.nil _)))
  | pushoutProj sq _ =>
      simp only [reverse_consBwd, reverse_consFwd, append_assoc, singleBwd_append,
        singleFwd_append]
      exact Equiv.congr_append_right F _ (Equiv.of_step F (.pushoutProj sq.symm (.nil _)))
  | congr_consFwd f _ ih => exact Equiv.congr_append_left F ih (singleBwd f)
  | congr_consBwd f _ ih => exact Equiv.congr_append_left F ih (singleFwd f)

/-- Zigzag equivalence is preserved by formal reversal `reverse`. -/
lemma Equiv.reverse {z₁ z₂ : Zigzag 𝒞 A B} (h : Equiv F z₁ z₂) :
    Equiv F z₁.reverse z₂.reverse := by
  induction h with
  | rel _ _ hs => exact hs.reverse F
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ a b => exact a.trans b

private lemma EquivStep.chaseFwd_eq {z₁ z₂ : Zigzag 𝒞 A B} (h : EquivStep F z₁ z₂)
    (X : Fiber F A) : chaseFwd F z₁ X = chaseFwd F z₂ X := by
  induction h with
  | nil_singleFwd _ | nil_singleBwd _ | compFwd _ _ _ | compBwd _ _ _ => simp
  | pullbackEmbed sq _ => simp [sq.dirImage_invImage_eq F]
  | pushoutProj sq _ => simp [sq.invImage_dirImage_eq F]
  | congr_consFwd f _ ih => exact ih (F.dirImage f X)
  | congr_consBwd f _ ih => exact ih (F.invImage f X)

private lemma EquivStep.chaseBwd_eq {z₁ z₂ : Zigzag 𝒞 A B} (h : EquivStep F z₁ z₂)
    (Y : Fiber F B) : chaseBwd F z₁ Y = chaseBwd F z₂ Y := by
  induction h with
  | nil_singleFwd _ | nil_singleBwd _ | compFwd _ _ _ | compBwd _ _ _ => simp
  | pullbackEmbed sq _ => simp [sq.dirImage_invImage_eq_symm F]
  | pushoutProj sq _ => simp [sq.invImage_dirImage_eq_symm F]
  | congr_consFwd _ _ ih | congr_consBwd _ _ ih => simp [ih]

/-- Equivalent zigzags induce identical forward subobject chasing maps. -/
theorem Equiv.chaseFwd_eq {z₁ z₂ : Zigzag 𝒞 A B} (h : Equiv F z₁ z₂) (X : Fiber F A) :
    chaseFwd F z₁ X = chaseFwd F z₂ X := by
  induction h with
  | rel _ _ hs => exact hs.chaseFwd_eq F X
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ a b => exact a.trans b

/-- Equivalent zigzags induce identical backward subobject chasing maps. -/
theorem Equiv.chaseBwd_eq {z₁ z₂ : Zigzag 𝒞 A B} (h : Equiv F z₁ z₂) (Y : Fiber F B) :
    chaseBwd F z₁ Y = chaseBwd F z₂ Y := by
  induction h with
  | rel _ _ hs => exact hs.chaseBwd_eq F Y
  | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ a b => exact a.trans b

/-- A backward isomorphism step `e : B ⟶ A` is equivalent to a forward step along `inv e`. -/
lemma Equiv.consBwd_of_isIso (e : B ⟶ A) [IsIso e] (rest : Zigzag 𝒞 B C) :
    Equiv F (.consBwd e rest) (.consFwd (CategoryTheory.inv e) rest) := by
  have h3 : Equiv F (.consFwd (CategoryTheory.inv e ≫ 𝟙 B) (.consBwd (𝟙 B) rest))
      (.consFwd (CategoryTheory.inv e) rest) := by
    rw [Category.comp_id]; exact Equiv.congr_consFwd F _ (Equiv.consBwd_id F rest)
  exact (Equiv.congr_consBwd F e (Equiv.consFwd_id F rest).symm).trans <|
    (Equiv.of_step F (.pushoutProj
      (PushoutProjSquare.of_isIso_left F e (F.isProj_of_isIso (𝟙 B))) rest)).trans h3

/-- A forward isomorphism step `e : A ⟶ B` is equivalent to a backward step along `inv e`. -/
lemma Equiv.consFwd_of_isIso (e : A ⟶ B) [IsIso e] (rest : Zigzag 𝒞 B C) :
    Equiv F (.consFwd e rest) (.consBwd (CategoryTheory.inv e) rest) := by
  have h := Equiv.consBwd_of_isIso F (CategoryTheory.inv e) rest
  rw [IsIso.inv_inv] at h; exact h.symm

/-- Cancellation of a forward isomorphism followed by its backward partner. -/
lemma Equiv.consFwd_consBwd_of_isIso (e : A ⟶ B) [IsIso e] (rest : Zigzag 𝒞 A C) :
    Equiv F (.consFwd e (.consBwd e rest)) rest := by
  have h3 : Equiv F (.consFwd (e ≫ CategoryTheory.inv e) rest) rest := by
    rw [IsIso.hom_inv_id]; exact Equiv.consFwd_id F rest
  exact (Equiv.congr_consFwd F e (Equiv.consBwd_of_isIso F e rest)).trans
    ((Equiv.of_step F (.compFwd e (CategoryTheory.inv e) rest)).trans h3)

end NoetherianEquiv
end
end Equivalence

section InducedMorphisms

variable {𝒳 : Type u₁} {𝒞 : Type u₂} [Category.{v₁} 𝒳] [Category.{v₂} 𝒞]
  (F : 𝒳 ⥤ 𝒞) [F.Faithful] [F.IsAmnestic] [F.IsGaloisForm] [F.IsBoundedLatticeFibers]
  {G H A B C : 𝒞}

/-- `z.Induces F φ` holds when the zigzag `z : Zigzag 𝒞 G H` is equivalent to `singleFwd φ`. -/
def Induces (z : Zigzag 𝒞 G H) (φ : G ⟶ H) : Prop := Equiv F z (singleFwd φ)

/-- `z.InducesIso F e` holds when `z : Zigzag 𝒞 G H` induces the isomorphism `e : G ≅ H`. -/
def InducesIso (z : Zigzag 𝒞 G H) (e : G ≅ H) : Prop := Induces F z e.hom

lemma induces_def (z : Zigzag 𝒞 G H) (φ : G ⟶ H) :
    Induces F z φ = Equiv F z (singleFwd φ) := by unfold Induces; rfl

lemma induces_iff {z : Zigzag 𝒞 G H} {φ : G ⟶ H} :
    Induces F z φ ↔ Equiv F z (singleFwd φ) := Iff.rfl

lemma inducesIso_def (z : Zigzag 𝒞 G H) (e : G ≅ H) :
    InducesIso F z e = Induces F z e.hom := by unfold InducesIso; rfl

lemma inducesIso_iff {z : Zigzag 𝒞 G H} {e : G ≅ H} :
    InducesIso F z e ↔ Induces F z e.hom := Iff.rfl

lemma induces_nil (G : 𝒞) : Induces F (.nil G) (𝟙 G) := Equiv.of_step F (.nil_singleFwd G)

lemma induces_singleFwd (φ : G ⟶ H) : Induces F (singleFwd φ) φ := Equiv.refl F _

lemma Induces.of_equiv {z₁ z₂ : Zigzag 𝒞 G H} {φ : G ⟶ H} (heq : Equiv F z₁ z₂)
    (h : Induces F z₂ φ) : Induces F z₁ φ := heq.trans h

section NoetherianInduced
variable [F.IsModularForm] [F.IsNoetherianForm]

lemma induces_singleBwd_of_isIso (e : H ⟶ G) [IsIso e] :
    Induces F (singleBwd e) (CategoryTheory.inv e) := Equiv.consBwd_of_isIso F e (.nil H)

lemma induces_append {z₁ : Zigzag 𝒞 A B} {z₂ : Zigzag 𝒞 B C} {φ₁ : A ⟶ B} {φ₂ : B ⟶ C}
    (h₁ : Induces F z₁ φ₁) (h₂ : Induces F z₂ φ₂) : Induces F (z₁.append z₂) (φ₁ ≫ φ₂) :=
  (Equiv.congr_append F h₁ h₂).trans (Equiv.of_step F (.compFwd φ₁ φ₂ (.nil C)))

lemma induces_opRev {z : Zigzag 𝒞 G H} {φ : G ⟶ H} (h : Induces F z φ) :
    Induces F.op z.opRev φ.op := by
  rw [induces_iff] at h ⊢; simpa only [opRev_singleFwd] using Equiv.opRev F h

lemma Induces.chaseFwd_eq {z : Zigzag 𝒞 G H} {φ : G ⟶ H} (h : Induces F z φ) (X : Fiber F G) :
    chaseFwd F z X = F.dirImage φ X := by
  simpa only [chaseFwd_singleFwd] using Equiv.chaseFwd_eq F h X

lemma Induces.chaseBwd_eq {z : Zigzag 𝒞 G H} {φ : G ⟶ H} (h : Induces F z φ) (Y : Fiber F H) :
    chaseBwd F z Y = F.invImage φ Y := by
  simpa only [chaseBwd_singleFwd] using Equiv.chaseBwd_eq F h Y

lemma Induces.chaseFwd_bot {z : Zigzag 𝒞 G H} {φ : G ⟶ H} (h : Induces F z φ) :
    chaseFwd F z ⊥ = ⊥ := by rw [h.chaseFwd_eq F ⊥, F.dirImage_bot]

lemma Induces.chaseBwd_top {z : Zigzag 𝒞 G H} {φ : G ⟶ H} (h : Induces F z φ) :
    chaseBwd F z ⊤ = ⊤ := by rw [h.chaseBwd_eq F ⊤, F.invImage_top]

lemma InducesIso.chaseFwd_top {z : Zigzag 𝒞 G H} {e : G ≅ H} (h : InducesIso F z e) :
    chaseFwd F z ⊤ = ⊤ := by
  rw [h.chaseFwd_eq F ⊤, ← F.im_def]; exact (F.isProj_of_isIso e.hom).im_eq_top F

lemma InducesIso.chaseBwd_bot {z : Zigzag 𝒞 G H} {e : G ≅ H} (h : InducesIso F z e) :
    chaseBwd F z ⊥ = ⊥ := by
  rw [h.chaseBwd_eq F ⊥, ← F.ker_def]; exact (F.isEmbed_of_isIso e.hom).ker_eq_bot F

lemma InducesIso.reverse {z : Zigzag 𝒞 G H} {e : G ≅ H} (h : InducesIso F z e) :
    InducesIso F z.reverse e.symm := by
  rw [inducesIso_iff, induces_iff] at h ⊢
  refine (by simpa only [reverse_singleFwd] using Equiv.reverse F h :
    Equiv F z.reverse (singleBwd e.hom)).trans ?_
  rw [singleBwd_def, singleFwd_def, Iso.symm_hom, ← IsIso.Iso.inv_hom]
  exact Equiv.consBwd_of_isIso F e.hom (.nil G)

end NoetherianInduced
end InducedMorphisms

end Zigzag
end Functor
end CategoryTheory
