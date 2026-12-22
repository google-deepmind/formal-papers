module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.CategoryTheory.Monoidal.CopyDiscardUniform.Basic

/-!
# The Category of Finite Nonempty Sets and Nonnegative Real Matrices

We define `ProbabilityTheory.MatNNReal`, the symmetric monoidal self-dual compact closed
copy-discard-uniform (CDU) category whose objects are finite nonempty types with decidable
equality and whose morphisms `X ⟶ Y` are nonnegative real matrices `Matrix Y X ℝ≥0` (rows indexed
by target `Y`, columns indexed by source `X`, with composition `f ≫ g` given by matrix
multiplication `g.val * f.val`).

## Main declarations

- `ProbabilityTheory.MatNNReal`, `ProbabilityTheory.MatNNReal.of`: objects of `MatNNReal`, finite
  nonempty types with decidable equality.
- `ProbabilityTheory.MatNNReal.Hom`, `ProbabilityTheory.MatNNReal.instCategory`: matrix morphisms
  and category structure.
- `ProbabilityTheory.MatNNReal.ofEquiv`, `ProbabilityTheory.MatNNReal.isoOfEquiv`: permutation
  morphisms and isomorphisms induced by equivalences.
- `ProbabilityTheory.MatNNReal.instMonoidalCategory`,
  `ProbabilityTheory.MatNNReal.instSymmetricCategory`: symmetric monoidal structure via Cartesian
  products and the Kronecker product.
- `ProbabilityTheory.MatNNReal.cup`, `ProbabilityTheory.MatNNReal.cap`,
  `ProbabilityTheory.MatNNReal.instExactPairingSelf`: self-dual compact closed structure.
- `ProbabilityTheory.MatNNReal.plugComb`, `ProbabilityTheory.MatNNReal.plugComb_val`:
  string-diagram comb plugging via caps and cups and its explicit summation formula.
- `ProbabilityTheory.MatNNReal.copyMap`, `ProbabilityTheory.MatNNReal.discardMap`,
  `ProbabilityTheory.MatNNReal.uniformMap`,
  `ProbabilityTheory.MatNNReal.instCopyDiscardCategory`,
  `ProbabilityTheory.MatNNReal.instCDUCategory`: copy-discard-uniform structure.
- `ProbabilityTheory.MatNNReal.isTwoComb_iff`,
  `ProbabilityTheory.MatNNReal.plugComb_discard_of_isTwoComb`: entrywise `2`-comb characterization
  and discard law under plugging.

## References

* Bart Jacobs, Aleks Kissinger, Fabio Zanasi, *Causal Inference by String Diagram Surgery*,
  arXiv:1811.08338 (2018) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace ProbabilityTheory

open CategoryTheory
open scoped NNReal

/-- An object of `MatNNReal` is a finite nonempty type equipped with decidable equality. -/
structure MatNNReal : Type (u + 1) where
  /-- The underlying finite nonempty type. -/
  carrier : Type u
  [fintype : Fintype carrier]
  [decidableEq : DecidableEq carrier]
  [nonempty : Nonempty carrier]

attribute [instance] MatNNReal.fintype MatNNReal.decidableEq MatNNReal.nonempty

namespace MatNNReal

/-- Underlying finite nonempty type of an object in `MatNNReal`. -/
@[coe] abbrev toType (X : MatNNReal.{u}) : Type u := X.carrier

instance instCoeSort : CoeSort MatNNReal.{u} (Type u) where
  coe := toType

/-- Construct an object of `MatNNReal` from a finite nonempty type with decidable equality. -/
abbrev of (α : Type u) [Fintype α] [DecidableEq α] [Nonempty α] : MatNNReal.{u} :=
  ⟨α⟩

instance : Inhabited MatNNReal.{u} := ⟨of PUnit.{u + 1}⟩

/-- A morphism `X ⟶ Y` in `MatNNReal` is a nonnegative real matrix with rows indexed by `Y` and
columns indexed by `X`. -/
@[ext]
structure Hom (X Y : MatNNReal.{u}) : Type u where
  /-- The underlying `Y × X` matrix of nonnegative real entries. -/
  val : Matrix Y X ℝ≥0

/-- Entrywise extensionality for morphisms in `MatNNReal`. -/
lemma hom_ext {X Y : MatNNReal.{u}} {f g : Hom X Y} (h : ∀ j i, f.val j i = g.val j i) :
    f = g :=
  Hom.ext (Matrix.ext h)

instance instCategory : Category.{u} MatNNReal.{u} where
  Hom := Hom
  id X := ⟨(1 : Matrix X X ℝ≥0)⟩
  comp f g := ⟨g.val * f.val⟩
  id_comp f := Hom.ext (Matrix.mul_one f.val)
  comp_id f := Hom.ext (Matrix.one_mul f.val)
  assoc f g h := Hom.ext (Matrix.mul_assoc h.val g.val f.val).symm

/-- Entrywise formula for the identity morphism in `MatNNReal`. -/
@[simp]
lemma id_val (X : MatNNReal.{u}) (j i : X) :
    (𝟙 X : X ⟶ X).val j i = if j = i then 1 else 0 := by
  change (1 : Matrix X X ℝ≥0) j i = _
  simp [Matrix.one_apply]

/-- Entrywise formula for composition of morphisms in `MatNNReal`. -/
@[simp]
lemma comp_val {X Y Z : MatNNReal.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z) (i : X) :
    (f ≫ g).val k i = ∑ j : Y, g.val k j * f.val j i := by
  change (g.val * f.val) k i = _
  rw [Matrix.mul_apply]

/-- The permutation matrix morphism in `MatNNReal` induced by an equivalence `X ≃ Y`. -/
@[expose] def ofEquiv {X Y : MatNNReal.{u}} (e : X ≃ Y) : X ⟶ Y where
  val := Matrix.of fun y x ↦ if e x = y then 1 else 0

@[simp]
lemma ofEquiv_val {X Y : MatNNReal.{u}} (e : X ≃ Y) (y : Y) (x : X) :
    (ofEquiv e).val y x = if e x = y then 1 else 0 :=
  rfl

/-- The permutation morphism of the identity equivalence is the identity morphism. -/
@[simp]
lemma ofEquiv_refl (X : MatNNReal.{u}) : ofEquiv (Equiv.refl X) = 𝟙 X := by
  apply hom_ext
  intro j i
  simp [eq_comm]

/-- Composition of permutation morphisms corresponds to composition of equivalences. -/
@[simp]
lemma ofEquiv_trans {X Y Z : MatNNReal.{u}} (e₁ : X ≃ Y) (e₂ : Y ≃ Z) :
    ofEquiv e₁ ≫ ofEquiv e₂ = ofEquiv (e₁.trans e₂) := by
  apply hom_ext
  intro z x
  rw [comp_val]
  refine (Fintype.sum_eq_single (e₁ x) fun y hy ↦ ?_).trans ?_
  · simp [Ne.symm hy]
  · simp only [ofEquiv_val, Equiv.trans_apply, ↓reduceIte, mul_one]
    by_cases h : e₂ (e₁ x) = z <;> simp [h]

/-- Entrywise formula for precomposing a morphism by a permutation morphism. -/
lemma ofEquiv_comp_val {X Y Z : MatNNReal.{u}} (e : X ≃ Y) (f : Y ⟶ Z) (z : Z) (x : X) :
    (ofEquiv e ≫ f).val z x = f.val z (e x) := by
  rw [comp_val]
  refine (Fintype.sum_eq_single (e x) fun y hy ↦ ?_).trans (by simp)
  simp [Ne.symm hy]

/-- Entrywise formula for postcomposing a morphism by a permutation morphism. -/
lemma comp_ofEquiv_val {W X Y : MatNNReal.{u}} (f : W ⟶ X) (e : X ≃ Y) (y : Y) (w : W) :
    (f ≫ ofEquiv e).val y w = f.val (e.symm y) w := by
  rw [comp_val]
  refine (Fintype.sum_eq_single (e.symm y) fun x hx ↦ ?_).trans (by simp)
  have hne : e x ≠ y := fun h ↦ hx (e.symm_apply_eq.mpr h.symm).symm
  simp [hne]

/-- The isomorphism in `MatNNReal` induced by an equivalence `X ≃ Y`. -/
@[expose] def isoOfEquiv {X Y : MatNNReal.{u}} (e : X ≃ Y) : X ≅ Y where
  hom := ofEquiv e
  inv := ofEquiv e.symm
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp]
lemma isoOfEquiv_hom {X Y : MatNNReal.{u}} (e : X ≃ Y) : (isoOfEquiv e).hom = ofEquiv e :=
  rfl

@[simp]
lemma isoOfEquiv_inv {X Y : MatNNReal.{u}} (e : X ≃ Y) : (isoOfEquiv e).inv = ofEquiv e.symm :=
  rfl

section Monoidal

open MonoidalCategory BraidedCategory

@[instance_reducible]
instance instMonoidalCategoryStruct : MonoidalCategoryStruct MatNNReal.{u} where
  tensorObj X Y := ⟨X.carrier × Y.carrier⟩
  tensorUnit := ⟨PUnit.{u + 1}⟩
  tensorHom := fun f g ↦ ⟨Matrix.kroneckerMap (· * ·) f.val g.val⟩
  whiskerLeft := fun X {_ _} g ↦ ⟨Matrix.kroneckerMap (· * ·) (1 : Matrix X X ℝ≥0) g.val⟩
  whiskerRight := fun {_ _} f Y ↦ ⟨Matrix.kroneckerMap (· * ·) f.val (1 : Matrix Y Y ℝ≥0)⟩
  associator X Y Z := isoOfEquiv (Equiv.prodAssoc X.carrier Y.carrier Z.carrier)
  leftUnitor X := isoOfEquiv (Equiv.punitProd X.carrier)
  rightUnitor X := isoOfEquiv (Equiv.prodPUnit X.carrier)

private lemma tensorHom_ofEquiv {X₁ Y₁ X₂ Y₂ : MatNNReal.{u}}
    (e₁ : X₁ ≃ Y₁) (e₂ : X₂ ≃ Y₂) :
    ofEquiv e₁ ⊗ₘ ofEquiv e₂ = ofEquiv (e₁.prodCongr e₂) := by
  apply hom_ext
  intro ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
  change (if e₁ i₁ = j₁ then (1 : ℝ≥0) else 0) * (if e₂ i₂ = j₂ then 1 else 0) =
    if (e₁.prodCongr e₂) (i₁, i₂) = (j₁, j₂) then 1 else 0
  by_cases h₁ : e₁ i₁ = j₁ <;> by_cases h₂ : e₂ i₂ = j₂ <;> simp [h₁, h₂]

@[instance_reducible]
instance instMonoidalCategory : MonoidalCategory MatNNReal.{u} :=
  .ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ ↦ by
      apply Hom.ext
      exact Matrix.one_kronecker_one)
    (id_tensorHom := fun _ _ _ _ ↦ rfl)
    (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ by
      apply Hom.ext
      exact (Matrix.mul_kronecker_mul g₁.val f₁.val g₂.val f₂.val).symm)
    (associator_naturality := fun f₁ f₂ f₃ ↦ by
      apply hom_ext
      intro j i
      dsimp only [associator, isoOfEquiv_hom]
      rw [comp_ofEquiv_val, ofEquiv_comp_val]
      change (f₁.val j.1 i.1.1 * f₂.val j.2.1 i.1.2) * f₃.val j.2.2 i.2 =
        f₁.val j.1 i.1.1 * (f₂.val j.2.1 i.1.2 * f₃.val j.2.2 i.2)
      exact mul_assoc _ _ _)
    (leftUnitor_naturality := fun f ↦ by
      apply hom_ext
      intro j ⟨⟨⟩, i₂⟩
      dsimp only [leftUnitor, isoOfEquiv_hom]
      rw [comp_ofEquiv_val, ofEquiv_comp_val]
      change (𝟙 (𝟙_ MatNNReal.{u}) : 𝟙_ MatNNReal.{u} ⟶ 𝟙_ MatNNReal.{u}).val
          PUnit.unit PUnit.unit * f.val j i₂ = f.val j i₂
      simp)
    (rightUnitor_naturality := fun f ↦ by
      apply hom_ext
      intro j ⟨i₁, ⟨⟩⟩
      dsimp only [rightUnitor, isoOfEquiv_hom]
      rw [comp_ofEquiv_val, ofEquiv_comp_val]
      change f.val j i₁ *
          (𝟙 (𝟙_ MatNNReal.{u}) : 𝟙_ MatNNReal.{u} ⟶ 𝟙_ MatNNReal.{u}).val
            PUnit.unit PUnit.unit = f.val j i₁
      simp)
    (pentagon := fun W X Y Z ↦ by
      simp only [associator, isoOfEquiv_hom, ← ofEquiv_refl, tensorHom_ofEquiv, ofEquiv_trans]
      exact congrArg ofEquiv (by ext p; rfl))
    (triangle := fun X Y ↦ by
      simp only [associator, leftUnitor, rightUnitor, isoOfEquiv_hom, ← ofEquiv_refl,
        tensorHom_ofEquiv, ofEquiv_trans]
      exact congrArg ofEquiv (by ext p; rfl))

/-- Left whiskering of a permutation morphism is a permutation morphism. -/
lemma whiskerLeft_ofEquiv (X : MatNNReal.{u}) {Y₁ Y₂ : MatNNReal.{u}} (e : Y₁ ≃ Y₂) :
    X ◁ ofEquiv e = ofEquiv ((Equiv.refl X).prodCongr e) := by
  rw [← id_tensorHom, ← ofEquiv_refl X, tensorHom_ofEquiv]

/-- Right whiskering of a permutation morphism is a permutation morphism. -/
lemma whiskerRight_ofEquiv {X₁ X₂ : MatNNReal.{u}} (e : X₁ ≃ X₂) (Y : MatNNReal.{u}) :
    ofEquiv e ▷ Y = ofEquiv (e.prodCongr (Equiv.refl Y)) := by
  rw [← tensorHom_id, ← ofEquiv_refl Y, tensorHom_ofEquiv]

/-- Summation over a tensor-product object in `MatNNReal` splits into a double sum. -/
lemma sum_tensor {X Y : MatNNReal.{u}} {M : Type*} [AddCommMonoid M]
    (g : ↥(X ⊗ Y) → M) :
    (∑ p : ↥(X ⊗ Y), g p) = ∑ x : X, ∑ y : Y, g (x, y) :=
  Fintype.sum_prod_type g

/-- Summation over the tensor unit in `MatNNReal` evaluates at `PUnit.unit`. -/
lemma sum_punit {M : Type*} [AddCommMonoid M] (g : ↥(𝟙_ MatNNReal.{u}) → M) :
    (∑ u : ↥(𝟙_ MatNNReal.{u}), g u) = g PUnit.unit :=
  Fintype.sum_eq_single PUnit.unit fun u hu ↦ absurd (Subsingleton.elim u PUnit.unit) hu

@[simp]
private lemma card_tensorUnit : Fintype.card (↥(𝟙_ MatNNReal.{u})) = 1 :=
  Fintype.card_punit

@[simp]
lemma tensorHom_val {X₁ Y₁ X₂ Y₂ : MatNNReal.{u}} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (j : ↥(Y₁ ⊗ Y₂)) (i : ↥(X₁ ⊗ X₂)) :
    (f ⊗ₘ g).val j i = f.val j.1 i.1 * g.val j.2 i.2 :=
  rfl

@[simp]
lemma whiskerLeft_val (X : MatNNReal.{u}) {Y₁ Y₂ : MatNNReal.{u}} (g : Y₁ ⟶ Y₂)
    (j : ↥(X ⊗ Y₂)) (i : ↥(X ⊗ Y₁)) :
    (X ◁ g).val j i = if j.1 = i.1 then g.val j.2 i.2 else 0 := by
  change (1 : Matrix X X ℝ≥0) j.1 i.1 * g.val j.2 i.2 = _
  simp [Matrix.one_apply]

@[simp]
lemma whiskerRight_val {X₁ X₂ : MatNNReal.{u}} (f : X₁ ⟶ X₂) (Y : MatNNReal.{u})
    (j : ↥(X₂ ⊗ Y)) (i : ↥(X₁ ⊗ Y)) :
    (f ▷ Y).val j i = if j.2 = i.2 then f.val j.1 i.1 else 0 := by
  change f.val j.1 i.1 * (1 : Matrix Y Y ℝ≥0) j.2 i.2 = _
  simp [Matrix.one_apply]

@[simp]
lemma associator_hom_val (X Y Z : MatNNReal.{u}) (j : ↥(X ⊗ Y ⊗ Z)) (i : ↥((X ⊗ Y) ⊗ Z)) :
    ((α_ X Y Z).hom).val j i =
      if i.1.1 = j.1 ∧ i.1.2 = j.2.1 ∧ i.2 = j.2.2 then 1 else 0 := by
  change (if (i.1.1, (i.1.2, i.2)) = j then (1 : ℝ≥0) else 0) = _
  simp [Prod.ext_iff]

@[simp]
lemma associator_inv_val (X Y Z : MatNNReal.{u}) (j : ↥((X ⊗ Y) ⊗ Z)) (i : ↥(X ⊗ Y ⊗ Z)) :
    ((α_ X Y Z).inv).val j i =
      if i.1 = j.1.1 ∧ i.2.1 = j.1.2 ∧ i.2.2 = j.2 then 1 else 0 := by
  change (if ((i.1, i.2.1), i.2.2) = j then (1 : ℝ≥0) else 0) = _
  simp [Prod.ext_iff, and_assoc]

@[simp]
lemma leftUnitor_hom_val (X : MatNNReal.{u}) (j : X) (i : ↥(𝟙_ MatNNReal.{u} ⊗ X)) :
    ((λ_ X).hom).val j i = if i.2 = j then 1 else 0 :=
  rfl

@[simp]
lemma leftUnitor_inv_val (X : MatNNReal.{u}) (j : ↥(𝟙_ MatNNReal.{u} ⊗ X)) (i : X) :
    ((λ_ X).inv).val j i = if i = j.2 then 1 else 0 := by
  change (if (PUnit.unit, i) = j then (1 : ℝ≥0) else 0) = _
  rcases j with ⟨⟨⟩, j₂⟩
  simp

@[simp]
lemma rightUnitor_hom_val (X : MatNNReal.{u}) (j : X) (i : ↥(X ⊗ 𝟙_ MatNNReal.{u})) :
    ((ρ_ X).hom).val j i = if i.1 = j then 1 else 0 :=
  rfl

@[simp]
lemma rightUnitor_inv_val (X : MatNNReal.{u}) (j : ↥(X ⊗ 𝟙_ MatNNReal.{u})) (i : X) :
    ((ρ_ X).inv).val j i = if i = j.1 then 1 else 0 := by
  change (if (i, PUnit.unit) = j then (1 : ℝ≥0) else 0) = _
  rcases j with ⟨j₁, ⟨⟩⟩
  simp

private lemma hexagon_forward_aux (X Y Z : MatNNReal.{u}) :
    (α_ X Y Z).hom ≫
        ofEquiv (X := X ⊗ Y ⊗ Z) (Y := (Y ⊗ Z) ⊗ X)
          (Equiv.prodComm X.carrier (Y ⊗ Z).carrier) ≫
        (α_ Y Z X).hom =
      ofEquiv (X := X ⊗ Y) (Y := Y ⊗ X) (Equiv.prodComm X.carrier Y.carrier) ▷ Z ≫
        (α_ Y X Z).hom ≫
        Y ◁ ofEquiv (X := X ⊗ Z) (Y := Z ⊗ X) (Equiv.prodComm X.carrier Z.carrier) := by
  dsimp only [associator, isoOfEquiv_hom]
  rw [whiskerRight_ofEquiv, whiskerLeft_ofEquiv, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans,
    ofEquiv_trans]
  exact congrArg ofEquiv (by ext p; rfl)

private lemma hexagon_reverse_aux (X Y Z : MatNNReal.{u}) :
    (α_ X Y Z).inv ≫
        ofEquiv (X := (X ⊗ Y) ⊗ Z) (Y := Z ⊗ X ⊗ Y)
          (Equiv.prodComm (X ⊗ Y).carrier Z.carrier) ≫
        (α_ Z X Y).inv =
      X ◁ ofEquiv (X := Y ⊗ Z) (Y := Z ⊗ Y) (Equiv.prodComm Y.carrier Z.carrier) ≫
        (α_ X Z Y).inv ≫
        ofEquiv (X := X ⊗ Z) (Y := Z ⊗ X) (Equiv.prodComm X.carrier Z.carrier) ▷ Y := by
  dsimp only [associator, isoOfEquiv_inv]
  rw [whiskerLeft_ofEquiv, whiskerRight_ofEquiv, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans,
    ofEquiv_trans]
  exact congrArg ofEquiv (by ext p; rfl)

@[instance_reducible]
instance instBraidedCategory : BraidedCategory MatNNReal.{u} where
  braiding X Y := isoOfEquiv (X := X ⊗ Y) (Y := Y ⊗ X) (Equiv.prodComm X.carrier Y.carrier)
  braiding_naturality_right X {_ _} f := by
    apply hom_ext
    intro ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
    dsimp only [braiding, isoOfEquiv_hom]
    rw [comp_ofEquiv_val, ofEquiv_comp_val]
    simp [Equiv.prodComm]
  braiding_naturality_left {_ _} f Z := by
    apply hom_ext
    intro ⟨j₁, j₂⟩ ⟨i₁, i₂⟩
    dsimp only [braiding, isoOfEquiv_hom]
    rw [comp_ofEquiv_val, ofEquiv_comp_val]
    simp [Equiv.prodComm]
  hexagon_forward X Y Z := by exact hexagon_forward_aux X Y Z
  hexagon_reverse X Y Z := by exact hexagon_reverse_aux X Y Z

@[instance_reducible]
instance instSymmetricCategory : SymmetricCategory MatNNReal.{u} where
  symmetry X Y := by
    dsimp only [braiding, isoOfEquiv_hom]
    rw [ofEquiv_trans]
    convert ofEquiv_refl (X ⊗ Y)
    ext ⟨x, y⟩; rfl

@[simp]
lemma braiding_hom_val (X Y : MatNNReal.{u}) (j : ↥(Y ⊗ X)) (i : ↥(X ⊗ Y)) :
    ((β_ X Y).hom).val j i = if i.2 = j.1 ∧ i.1 = j.2 then 1 else 0 := by
  dsimp only [braiding, isoOfEquiv_hom]
  rw [ofEquiv_val]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩ h2
  · exact absurd (Prod.ext h2.1 h2.2) h1
  · rfl

@[simp]
lemma braiding_inv_val (X Y : MatNNReal.{u}) (j : ↥(X ⊗ Y)) (i : ↥(Y ⊗ X)) :
    ((β_ X Y).inv).val j i = if i.2 = j.1 ∧ i.1 = j.2 then 1 else 0 := by
  dsimp only [braiding, isoOfEquiv_inv]
  rw [ofEquiv_val]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩ h2
  · exact absurd (Prod.ext h2.1 h2.2) h1
  · rfl

end Monoidal

section CompactClosed

open MonoidalCategory BraidedCategory ExactPairing

/-- The cup (coevaluation) morphism `𝟙_ MatNNReal ⟶ X ⊗ X` supported on the diagonal. -/
@[expose] def cup (X : MatNNReal.{u}) : 𝟙_ MatNNReal.{u} ⟶ X ⊗ X where
  val := Matrix.of fun p _ ↦ if p.1 = p.2 then 1 else 0

/-- The cap (evaluation) morphism `X ⊗ X ⟶ 𝟙_ MatNNReal` supported on the diagonal. -/
@[expose] def cap (X : MatNNReal.{u}) : X ⊗ X ⟶ 𝟙_ MatNNReal.{u} where
  val := Matrix.of fun _ p ↦ if p.1 = p.2 then 1 else 0

@[simp]
lemma cup_val (X : MatNNReal.{u}) (p : ↥(X ⊗ X)) (u : ↥(𝟙_ MatNNReal.{u})) :
    (cup X).val p u = if p.1 = p.2 then 1 else 0 :=
  rfl

@[simp]
lemma cap_val (X : MatNNReal.{u}) (u : ↥(𝟙_ MatNNReal.{u})) (p : ↥(X ⊗ X)) :
    (cap X).val u p = if p.1 = p.2 then 1 else 0 :=
  rfl

/-- Symmetry of the cup morphism under braiding. -/
lemma cup_symm (X : MatNNReal.{u}) : cup X ≫ (β_ X X).hom = cup X := by
  apply hom_ext
  intro p u
  rw [comp_val, sum_tensor]
  simp [ite_and]

/-- Symmetry of the cap morphism under braiding. -/
lemma cap_symm (X : MatNNReal.{u}) : (β_ X X).hom ≫ cap X = cap X := by
  apply hom_ext
  intro u p
  rw [comp_val, sum_tensor]
  simp [ite_and, eq_comm]

@[instance_reducible]
instance instExactPairingSelf (X : MatNNReal.{u}) : ExactPairing X X where
  coevaluation' := cup X
  evaluation' := cap X
  coevaluation_evaluation' := by
    apply hom_ext
    intro ⟨⟨⟩, k⟩ ⟨i, ⟨⟩⟩
    simp only [comp_val, sum_tensor, associator_inv_val, whiskerLeft_val, whiskerRight_val,
      cup_val, cap_val, rightUnitor_hom_val, leftUnitor_inv_val]
    simp [ite_and, mul_ite, eq_comm]
  evaluation_coevaluation' := by
    apply hom_ext
    intro ⟨k, ⟨⟩⟩ ⟨⟨⟩, i⟩
    simp only [comp_val, sum_tensor, associator_hom_val, whiskerLeft_val, whiskerRight_val,
      cup_val, cap_val, leftUnitor_hom_val, rightUnitor_inv_val]
    simp [ite_and, mul_ite, eq_comm]

/-- Plugging a morphism `g : B₁ ⟶ A₂` into a `2`-slot diagram `f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂`
via the compact-closed cup and cap on `A₂`. -/
@[expose] def plugComb {A₁ A₂ B₁ B₂ : MatNNReal.{u}}
    (f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂) (g : B₁ ⟶ A₂) : A₁ ⟶ B₂ :=
  (ρ_ A₁).inv ≫ A₁ ◁ η_ A₂ A₂ ≫ (α_ A₁ A₂ A₂).inv ≫ f ▷ A₂ ≫
    (g ▷ B₂) ▷ A₂ ≫ (β_ A₂ B₂).hom ▷ A₂ ≫ (α_ B₂ A₂ A₂).hom ≫
    B₂ ◁ ε_ A₂ A₂ ≫ (ρ_ B₂).hom

/-- Unfolding formula for `MatNNReal.plugComb`. -/
lemma plugComb_def {A₁ A₂ B₁ B₂ : MatNNReal.{u}}
    (f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂) (g : B₁ ⟶ A₂) :
    plugComb f g =
      (ρ_ A₁).inv ≫ A₁ ◁ η_ A₂ A₂ ≫ (α_ A₁ A₂ A₂).inv ≫ f ▷ A₂ ≫
        (g ▷ B₂) ▷ A₂ ≫ (β_ A₂ B₂).hom ▷ A₂ ≫ (α_ B₂ A₂ A₂).hom ≫
        B₂ ◁ ε_ A₂ A₂ ≫ (ρ_ B₂).hom :=
  rfl

/-- Explicit entrywise summation formula for `MatNNReal.plugComb`. -/
@[simp]
theorem plugComb_val {A₁ A₂ B₁ B₂ : MatNNReal.{u}}
    (f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂) (g : B₁ ⟶ A₂) (b₂ : B₂) (a₁ : A₁) :
    (plugComb f g).val b₂ a₁ = ∑ b₁ : B₁, ∑ a₂ : A₂, f.val (b₁, b₂) (a₁, a₂) * g.val a₂ b₁ := by
  have htop : ∀ x : ↥((A₂ ⊗ B₂) ⊗ A₂),
      ((β_ A₂ B₂).hom ▷ A₂ ≫ (α_ B₂ A₂ A₂).hom ≫ B₂ ◁ ε_ A₂ A₂ ≫ (ρ_ B₂).hom).val b₂ x =
        if x.1.2 = b₂ ∧ x.1.1 = x.2 then 1 else 0 := by
    intro ⟨⟨a₂', b₂'⟩, c'⟩
    have hcap : (ε_ A₂ A₂ : A₂ ⊗ A₂ ⟶ 𝟙_ MatNNReal.{u}) = cap A₂ := rfl
    rw [hcap]
    simp only [comp_val, sum_tensor, sum_punit, rightUnitor_hom_val, whiskerLeft_val, cap_val,
      associator_hom_val, whiskerRight_val, braiding_hom_val]
    simp only [ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, eq_comm]
    by_cases hb : b₂ = b₂' <;> simp [hb]
  have hbot : ∀ y : ↥((A₁ ⊗ A₂) ⊗ A₂),
      ((ρ_ A₁).inv ≫ A₁ ◁ η_ A₂ A₂ ≫ (α_ A₁ A₂ A₂).inv).val y a₁ =
        if y.1.1 = a₁ ∧ y.1.2 = y.2 then 1 else 0 := by
    intro ⟨⟨a₁', a₂'⟩, c'⟩
    have hcup : (η_ A₂ A₂ : 𝟙_ MatNNReal.{u} ⟶ A₂ ⊗ A₂) = cup A₂ := rfl
    rw [hcup]
    simp only [comp_val, sum_tensor, sum_punit, associator_inv_val, whiskerLeft_val, cup_val,
      rightUnitor_inv_val]
    simp [ite_and, mul_ite, eq_comm]
  have hmid : ∀ x : ↥((A₂ ⊗ B₂) ⊗ A₂), ∀ y : ↥((A₁ ⊗ A₂) ⊗ A₂),
      (f ▷ A₂ ≫ (g ▷ B₂) ▷ A₂).val x y =
        if x.2 = y.2 then ∑ b₁ : B₁, g.val x.1.1 b₁ * f.val (b₁, x.1.2) y.1 else 0 := by
    intro ⟨⟨a₂', b₂'⟩, c'⟩ ⟨⟨a₁', a₂''⟩, c''⟩
    simp only [comp_val, sum_tensor, whiskerRight_val]
    by_cases hc : c' = c''
    · subst hc
      simp [mul_ite, eq_comm]
    · simp [hc]
  have htopmid : ∀ y : ↥((A₁ ⊗ A₂) ⊗ A₂),
      ((f ▷ A₂ ≫ (g ▷ B₂) ▷ A₂) ≫
        ((β_ A₂ B₂).hom ▷ A₂ ≫ (α_ B₂ A₂ A₂).hom ≫ B₂ ◁ ε_ A₂ A₂ ≫ (ρ_ B₂).hom)).val b₂ y =
        ∑ b₁ : B₁, g.val y.2 b₁ * f.val (b₁, b₂) y.1 := by
    intro y
    rw [comp_val]
    have hstep : ∀ x : ↥((A₂ ⊗ B₂) ⊗ A₂),
        ((β_ A₂ B₂).hom ▷ A₂ ≫ (α_ B₂ A₂ A₂).hom ≫ B₂ ◁ ε_ A₂ A₂ ≫ (ρ_ B₂).hom).val b₂ x *
          (f ▷ A₂ ≫ (g ▷ B₂) ▷ A₂).val x y =
          (if x.1.2 = b₂ ∧ x.1.1 = x.2 then 1 else 0) *
            (if x.2 = y.2 then ∑ b₁ : B₁, g.val x.1.1 b₁ * f.val (b₁, x.1.2) y.1 else 0) :=
      fun x ↦ congrArg₂ (· * ·) (htop x) (hmid x y)
    simp_rw [hstep]
    rw [sum_tensor]
    simp_rw [sum_tensor]
    simp [ite_and, ite_mul, mul_ite]
  have hsplit : plugComb f g =
      ((ρ_ A₁).inv ≫ A₁ ◁ η_ A₂ A₂ ≫ (α_ A₁ A₂ A₂).inv) ≫ (f ▷ A₂ ≫ (g ▷ B₂) ▷ A₂) ≫
        ((β_ A₂ B₂).hom ▷ A₂ ≫ (α_ B₂ A₂ A₂).hom ≫ B₂ ◁ ε_ A₂ A₂ ≫ (ρ_ B₂).hom) := by
    simp only [plugComb, Category.assoc]
  rw [hsplit, comp_val]
  have hterm : ∀ y : ↥((A₁ ⊗ A₂) ⊗ A₂),
      ((f ▷ A₂ ≫ (g ▷ B₂) ▷ A₂) ≫
        ((β_ A₂ B₂).hom ▷ A₂ ≫ (α_ B₂ A₂ A₂).hom ≫ B₂ ◁ ε_ A₂ A₂ ≫ (ρ_ B₂).hom)).val b₂ y *
        ((ρ_ A₁).inv ≫ A₁ ◁ η_ A₂ A₂ ≫ (α_ A₁ A₂ A₂).inv).val y a₁ =
        (∑ b₁ : B₁, g.val y.2 b₁ * f.val (b₁, b₂) y.1) *
          (if y.1.1 = a₁ ∧ y.1.2 = y.2 then 1 else 0) :=
    fun y ↦ congrArg₂ (· * ·) (htopmid y) (hbot y)
  simp_rw [hterm]
  rw [sum_tensor]
  simp_rw [sum_tensor]
  trans ∑ a₂ : A₂, ∑ b₁ : B₁, g.val a₂ b₁ * f.val (b₁, b₂) (a₁, a₂)
  · simp [ite_and, mul_ite]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ mul_comm _ _

/-- Plugging `g : B₁ ⟶ A₂` into a tensor-product comb `f₁ ⊗ₘ f₂` gives `f₁ ≫ g ≫ f₂`. -/
theorem plugComb_tensor {A₁ A₂ B₁ B₂ : MatNNReal.{u}}
    (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (g : B₁ ⟶ A₂) :
    plugComb (f₁ ⊗ₘ f₂) g = f₁ ≫ g ≫ f₂ := by
  apply hom_ext
  intro b₂ a₁
  rw [plugComb_val, comp_val]
  simp only [tensorHom_val, comp_val, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
  ring

end CompactClosed

section CDU

open MonoidalCategory BraidedCategory ComonObj CopyDiscardCategory

/-- The copy (diagonal) morphism `X ⟶ X ⊗ X` in `MatNNReal`. -/
@[expose] def copyMap (X : MatNNReal.{u}) : X ⟶ X ⊗ X where
  val := Matrix.of fun p i ↦ if i = p.1 ∧ i = p.2 then 1 else 0

/-- The discard (counit) morphism `X ⟶ 𝟙_ MatNNReal` in `MatNNReal`. -/
@[expose] def discardMap (X : MatNNReal.{u}) : X ⟶ 𝟙_ MatNNReal.{u} where
  val := Matrix.of fun _ _ ↦ 1

/-- The uniform state `𝟙_ MatNNReal ⟶ X` in `MatNNReal`. -/
@[expose] noncomputable def uniformMap (X : MatNNReal.{u}) : 𝟙_ MatNNReal.{u} ⟶ X where
  val := Matrix.of fun _ _ ↦ (Fintype.card X : ℝ≥0)⁻¹

@[simp]
lemma copyMap_val (X : MatNNReal.{u}) (p : ↥(X ⊗ X)) (i : X) :
    (copyMap X).val p i = if i = p.1 ∧ i = p.2 then 1 else 0 :=
  rfl

@[simp]
lemma discardMap_val (X : MatNNReal.{u}) (u : ↥(𝟙_ MatNNReal.{u})) (i : X) :
    (discardMap X).val u i = 1 :=
  rfl

@[simp]
lemma uniformMap_val (X : MatNNReal.{u}) (j : X) (u : ↥(𝟙_ MatNNReal.{u})) :
    (uniformMap X).val j u = (Fintype.card X : ℝ≥0)⁻¹ :=
  rfl

private lemma tensorμ_eq_ofEquiv (W X Y Z : MatNNReal.{u}) :
    tensorμ W X Y Z =
      ofEquiv (X := (W ⊗ X) ⊗ (Y ⊗ Z)) (Y := (W ⊗ Y) ⊗ (X ⊗ Z))
        { toFun := fun p : ↥((W ⊗ X) ⊗ (Y ⊗ Z)) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
          invFun := fun p : ↥((W ⊗ Y) ⊗ (X ⊗ Z)) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } := by
  dsimp only [tensorμ, associator, braiding, isoOfEquiv_hom, isoOfEquiv_inv]
  rw [whiskerRight_ofEquiv, whiskerLeft_ofEquiv, whiskerLeft_ofEquiv, whiskerLeft_ofEquiv,
    ofEquiv_trans, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans]
  exact congrArg ofEquiv (by ext p; rfl)

private lemma copyMap_counit_comul (X : MatNNReal.{u}) :
    copyMap X ≫ discardMap X ▷ X = (λ_ X).inv := by
  apply hom_ext
  intro ⟨⟨⟩, j⟩ i
  simp only [comp_val, sum_tensor, whiskerRight_val, discardMap_val, copyMap_val,
    leftUnitor_inv_val]
  simp [ite_and, mul_ite, eq_comm]

private lemma copyMap_comul_counit (X : MatNNReal.{u}) :
    copyMap X ≫ X ◁ discardMap X = (ρ_ X).inv := by
  apply hom_ext
  intro ⟨j, ⟨⟩⟩ i
  simp only [comp_val, sum_tensor, whiskerLeft_val, discardMap_val, copyMap_val,
    rightUnitor_inv_val]
  simp [ite_and, mul_ite, eq_comm]

private lemma copyMap_comul_assoc (X : MatNNReal.{u}) :
    copyMap X ≫ X ◁ copyMap X = copyMap X ≫ copyMap X ▷ X ≫ (α_ X X X).hom := by
  apply hom_ext
  intro ⟨a, ⟨b, c⟩⟩ i
  simp only [comp_val, sum_tensor, whiskerLeft_val, whiskerRight_val, associator_hom_val,
    copyMap_val]
  simp [ite_and, mul_ite, eq_comm]

private lemma copyMap_comul_comm (X : MatNNReal.{u}) :
    copyMap X ≫ (β_ X X).hom = copyMap X := by
  apply hom_ext
  intro ⟨j, k⟩ i
  simp only [comp_val, sum_tensor, braiding_hom_val, copyMap_val]
  simp [ite_and, mul_ite, eq_comm]

private lemma copyMap_tensor (X Y : MatNNReal.{u}) :
    copyMap (X ⊗ Y) = (copyMap X ⊗ₘ copyMap Y) ≫ tensorμ X X Y Y := by
  apply hom_ext
  intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ ⟨i₁, i₂⟩
  rw [tensorμ_eq_ofEquiv, comp_ofEquiv_val, tensorHom_val]
  simp only [copyMap_val]
  by_cases h1 : i₁ = a₁ ∧ i₁ = a₂ <;> by_cases h2 : i₂ = b₁ ∧ i₂ = b₂
  · rcases h1 with ⟨rfl, ha⟩
    rcases h2 with ⟨rfl, hb⟩
    simp [ha, hb]
  · have hne : ¬ ((i₁, i₂) = (a₁, b₁) ∧ (i₁, i₂) = (a₂, b₂)) := by
      rintro ⟨ha, hb⟩
      exact h2 ⟨congrArg Prod.snd ha, congrArg Prod.snd hb⟩
    simp [hne, h2]
  · have hne : ¬ ((i₁, i₂) = (a₁, b₁) ∧ (i₁, i₂) = (a₂, b₂)) := by
      rintro ⟨ha, hb⟩
      exact h1 ⟨congrArg Prod.fst ha, congrArg Prod.fst hb⟩
    simp [hne, h1]
  · have hne : ¬ ((i₁, i₂) = (a₁, b₁) ∧ (i₁, i₂) = (a₂, b₂)) := by
      rintro ⟨ha, hb⟩
      exact h1 ⟨congrArg Prod.fst ha, congrArg Prod.fst hb⟩
    simp [hne, h1, h2]

private lemma discardMap_tensor (X Y : MatNNReal.{u}) :
    discardMap (X ⊗ Y) = (discardMap X ⊗ₘ discardMap Y) ≫ (λ_ (𝟙_ MatNNReal.{u})).hom := by
  apply hom_ext
  intro ⟨⟩ ⟨i₁, i₂⟩
  rw [comp_val, sum_tensor, sum_punit, sum_punit]
  simp

private lemma copyMap_unit :
    copyMap (𝟙_ MatNNReal.{u}) = (λ_ (𝟙_ MatNNReal.{u})).inv := by
  apply hom_ext
  intro ⟨⟨⟩, ⟨⟩⟩ ⟨⟩
  simp

private lemma discardMap_unit :
    discardMap (𝟙_ MatNNReal.{u}) = 𝟙 (𝟙_ MatNNReal.{u}) := by
  apply hom_ext
  intro ⟨⟩ ⟨⟩
  simp

@[instance_reducible]
instance instCopyDiscardCategory : CopyDiscardCategory MatNNReal.{u} :=
  let comon (X : MatNNReal.{u}) : ComonObj X :=
    { counit := discardMap X
      comul := copyMap X
      counit_comul := by exact copyMap_counit_comul X
      comul_counit := by exact copyMap_comul_counit X
      comul_assoc := by exact copyMap_comul_assoc X }
  { comonObj := comon
    isCommComonObj := fun X ↦
      let _ : ComonObj X := comon X
      { comul_comm := by exact copyMap_comul_comm X }
    copy_tensor := fun X Y ↦ by exact copyMap_tensor X Y
    discard_tensor := fun X Y ↦ by exact discardMap_tensor X Y
    copy_unit := by exact copyMap_unit
    discard_unit := by exact discardMap_unit }

private lemma uniformMap_discard (X : MatNNReal.{u}) :
    uniformMap X ≫ discardMap X = 𝟙 (𝟙_ MatNNReal.{u}) := by
  apply hom_ext
  intro ⟨⟩ ⟨⟩
  simp only [comp_val, discardMap_val, uniformMap_val, one_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, id_val, ↓reduceIte]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private lemma uniformMap_unit :
    uniformMap (𝟙_ MatNNReal.{u}) = 𝟙 (𝟙_ MatNNReal.{u}) := by
  apply hom_ext
  intro ⟨⟩ ⟨⟩
  simp

private lemma uniformMap_tensor (X Y : MatNNReal.{u}) :
    uniformMap (X ⊗ Y) = (λ_ (𝟙_ MatNNReal.{u})).inv ≫ (uniformMap X ⊗ₘ uniformMap Y) := by
  apply hom_ext
  intro ⟨x, y⟩ ⟨⟩
  simp only [comp_val, sum_tensor, sum_punit, tensorHom_val, uniformMap_val,
    leftUnitor_inv_val, ↓reduceIte, mul_one]
  change (Fintype.card (X.carrier × Y.carrier) : ℝ≥0)⁻¹ = _
  simp [Fintype.card_prod, Nat.cast_mul, mul_comm]

@[instance_reducible]
noncomputable instance instCDUCategory : CDUCategory MatNNReal.{u} where
  uniform := uniformMap
  uniform_discard X := by exact uniformMap_discard X
  uniform_unit := by exact uniformMap_unit
  uniform_tensor X Y := by exact uniformMap_tensor X Y

lemma comul_eq_copyMap (X : MatNNReal.{u}) :
    (Δ[X] : X ⟶ X ⊗ X) = copyMap X :=
  rfl

lemma counit_eq_discardMap (X : MatNNReal.{u}) :
    (ε[X] : X ⟶ 𝟙_ MatNNReal.{u}) = discardMap X :=
  rfl

lemma uniform_eq_uniformMap (X : MatNNReal.{u}) :
    (CDUCategory.uniform X : 𝟙_ MatNNReal.{u} ⟶ X) = uniformMap X :=
  rfl

@[simp]
lemma comul_val (X : MatNNReal.{u}) (p : ↥(X ⊗ X)) (i : X) :
    (Δ[X] : X ⟶ X ⊗ X).val p i = if i = p.1 ∧ i = p.2 then 1 else 0 :=
  rfl

@[simp]
lemma counit_val (X : MatNNReal.{u}) (u : ↥(𝟙_ MatNNReal.{u})) (i : X) :
    (ε[X] : X ⟶ 𝟙_ MatNNReal.{u}).val u i = 1 :=
  rfl

@[simp]
lemma uniform_val (X : MatNNReal.{u}) (j : X) (u : ↥(𝟙_ MatNNReal.{u})) :
    (CDUCategory.uniform X : 𝟙_ MatNNReal.{u} ⟶ X).val j u = (Fintype.card X : ℝ≥0)⁻¹ :=
  rfl

/-- Characterization of `2`-combs in `MatNNReal`: the `B₁`-marginal is independent of `A₂`. -/
theorem isTwoComb_iff {A₁ A₂ B₁ B₂ : MatNNReal.{u}} (f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂) :
    IsTwoComb f ↔
      ∃ f' : A₁ ⟶ B₁, ∀ (b₁ : B₁) (a₁ : A₁) (a₂ : A₂),
        ∑ b₂ : B₂, f.val (b₁, b₂) (a₁, a₂) = f'.val b₁ a₁ := by
  have hlhs : ∀ (b₁ : B₁) (a₁ : A₁) (a₂ : A₂),
      (f ≫ (𝟙 B₁ ⊗ₘ ε[B₂]) ≫ (ρ_ B₁).hom).val b₁ (a₁, a₂) =
        ∑ b₂ : B₂, f.val (b₁, b₂) (a₁, a₂) := by
    intro b₁ a₁ a₂
    simp only [comp_val, sum_tensor, sum_punit, rightUnitor_hom_val, tensorHom_val, id_val,
      counit_val, mul_one]
    simp [ite_mul, mul_ite]
  have hrhs : ∀ (f' : A₁ ⟶ B₁) (b₁ : B₁) (a₁ : A₁) (a₂ : A₂),
      ((f' ⊗ₘ ε[A₂]) ≫ (ρ_ B₁).hom).val b₁ (a₁, a₂) = f'.val b₁ a₁ := by
    intro f' b₁ a₁ a₂
    simp [comp_val, sum_tensor]
  constructor
  · rintro ⟨f', hf'⟩
    refine ⟨f', fun b₁ a₁ a₂ ↦ ?_⟩
    have h := congrArg (fun m : A₁ ⊗ A₂ ⟶ B₁ ↦ m.val b₁ (a₁, a₂)) hf'
    rwa [hlhs, hrhs] at h
  · rintro ⟨f', hf'⟩
    refine ⟨f', ?_⟩
    apply hom_ext
    intro b₁ ⟨a₁, a₂⟩
    rw [hlhs, hrhs]
    exact hf' b₁ a₁ a₂

/-- Plugging a discard-preserving morphism `g : B₁ ⟶ A₂` into a `2`-comb `f` preserves the
marginal normalization of its first-stage witness `f'`. -/
theorem plugComb_discard_of_isTwoComb {A₁ A₂ B₁ B₂ : MatNNReal.{u}}
    {f : A₁ ⊗ A₂ ⟶ B₁ ⊗ B₂} {f' : A₁ ⟶ B₁}
    (hf : f ≫ (𝟙 B₁ ⊗ₘ ε[B₂]) ≫ (ρ_ B₁).hom = (f' ⊗ₘ ε[A₂]) ≫ (ρ_ B₁).hom)
    {g : B₁ ⟶ A₂} (hg : g ≫ ε[A₂] = ε[B₁]) :
    plugComb f g ≫ ε[B₂] = f' ≫ ε[B₁] := by
  have hf_entry : ∀ b₁ a₁ a₂, ∑ b₂ : B₂, f.val (b₁, b₂) (a₁, a₂) = f'.val b₁ a₁ := by
    intro b₁ a₁ a₂
    have h := congrArg (fun m : A₁ ⊗ A₂ ⟶ B₁ ↦ m.val b₁ (a₁, a₂)) hf
    have h1 : (f ≫ (𝟙 B₁ ⊗ₘ ε[B₂]) ≫ (ρ_ B₁).hom).val b₁ (a₁, a₂) =
        ∑ b₂ : B₂, f.val (b₁, b₂) (a₁, a₂) := by
      simp only [comp_val, sum_tensor, sum_punit, rightUnitor_hom_val, tensorHom_val, id_val,
        counit_val, mul_one]
      simp [ite_mul, mul_ite]
    have h2 : ((f' ⊗ₘ ε[A₂]) ≫ (ρ_ B₁).hom).val b₁ (a₁, a₂) = f'.val b₁ a₁ := by
      simp [comp_val, sum_tensor]
    rwa [h1, h2] at h
  have hg_entry : ∀ b₁ : B₁, ∑ a₂ : A₂, g.val a₂ b₁ = 1 := by
    intro b₁
    have h := congrArg (fun m : B₁ ⟶ 𝟙_ MatNNReal.{u} ↦ m.val PUnit.unit b₁) hg
    simpa [comp_val] using h
  apply hom_ext
  intro ⟨⟩ a₁
  simp only [comp_val, counit_val, one_mul, plugComb_val]
  calc ∑ b₂ : B₂, ∑ b₁ : B₁, ∑ a₂ : A₂, f.val (b₁, b₂) (a₁, a₂) * g.val a₂ b₁
    _ = ∑ b₁ : B₁, ∑ b₂ : B₂, ∑ a₂ : A₂, f.val (b₁, b₂) (a₁, a₂) * g.val a₂ b₁ :=
      Finset.sum_comm
    _ = ∑ b₁ : B₁, ∑ a₂ : A₂, (∑ b₂ : B₂, f.val (b₁, b₂) (a₁, a₂)) * g.val a₂ b₁ := by
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [Finset.sum_mul]
    _ = ∑ b₁ : B₁, ∑ a₂ : A₂, f'.val b₁ a₁ * g.val a₂ b₁ := by
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [hf_entry]
    _ = ∑ b₁ : B₁, f'.val b₁ a₁ := by
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [← Finset.mul_sum, hg_entry, mul_one]

end CDU

end MatNNReal

end ProbabilityTheory
