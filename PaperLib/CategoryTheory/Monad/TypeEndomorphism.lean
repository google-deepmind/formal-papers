module

public import PaperLib.CategoryTheory.Monad.Idempotent.ClosureOperator
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.Data.List.TFAE

import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.Tactic.TFAE

/-!
# Endomorphism Monads, Monomorphism/Epimorphism Preservation, and Nontrivial Monads on `Type u`

Develops Kock's endomorphism monad `endomorphismTypeMonad A` on `Type u` (`X ↦ (X → A) → A`),
derived operations `Algebra.evalOp`, the canonical equivalence between Eilenberg–Moore `T`-algebra
structures on `A` and monad morphisms `T ⟶ endomorphismTypeMonad A`, unconditional preservation of
monomorphisms and epimorphisms by every monad on `Type u` (Manes–Mulry Lemma 3.3.1), and the
structural classification of trivial versus nontrivial monads on `Type u`.

## Main declarations

- **Endomorphism monad on `Type u`**:
  `CategoryTheory.Monad.endomorphismTypeMonad`,
  `CategoryTheory.Monad.endomorphismTypeMonad_obj`,
  `CategoryTheory.Monad.endomorphismTypeMonad_map_apply`,
  `CategoryTheory.Monad.endomorphismTypeMonad_η_app_apply`,
  `CategoryTheory.Monad.endomorphismTypeMonad_μ_app_apply`.
- **Derived operations and algebra–monad-hom equivalence**:
  `CategoryTheory.Monad.Algebra.evalOp`,
  `CategoryTheory.Monad.Algebra.evalOp_def`,
  `CategoryTheory.Monad.Algebra.evalOp_η`,
  `CategoryTheory.Monad.Algebra.evalOp_μ`,
  `CategoryTheory.Monad.Algebra.evalOp_map`,
  `CategoryTheory.Monad.Algebra.evalOp_id`,
  `CategoryTheory.Monad.Algebra.evalOp_freeDesc`,
  `CategoryTheory.Monad.Algebra.hom_evalOp`,
  `CategoryTheory.Monad.Algebra.evalOp_free`,
  `CategoryTheory.Monad.Algebra.toEndomorphismMonadHom`,
  `CategoryTheory.Monad.algebraOfEndomorphismMonadHom`,
  `CategoryTheory.Monad.algebraOfEndomorphismMonadHom_toEndomorphismMonadHom`,
  `CategoryTheory.Monad.toEndomorphismMonadHom_algebraOfEndomorphismMonadHom`,
  `CategoryTheory.Monad.algebraStructureEquivEndomorphismMonadHom`,
  `CategoryTheory.Monad.algebraFunctorOfMonadHom_evalOp`,
  `CategoryTheory.Monad.algebraFunctorOfMonadHom_toEndomorphismMonadHom`.
- **Preservation of monomorphisms and epimorphisms on `Type u`**:
  `CategoryTheory.Monad.map_injective_of_injective`,
  `CategoryTheory.Monad.instPreservesMonomorphismsMonadType`,
  `CategoryTheory.Monad.instPreservesMonomorphismsFreeType`,
  `CategoryTheory.Monad.free_map_f_injective`,
  `CategoryTheory.Monad.algebra_mono_iff_injective`,
  `CategoryTheory.Monad.map_surjective_of_surjective`,
  `CategoryTheory.Monad.instPreservesEpimorphismsMonadType`,
  `CategoryTheory.Monad.free_map_f_surjective`.
- **Trivial and nontrivial monads on `Type u` and witnesses**:
  `CategoryTheory.Monad.IsTrivialMonad`,
  `CategoryTheory.Monad.isTrivialMonad_def`,
  `CategoryTheory.Monad.IsNontrivialMonad`,
  `CategoryTheory.Monad.isNontrivialMonad_def`,
  `CategoryTheory.Monad.not_isTrivialMonad_iff_isNontrivialMonad`,
  `CategoryTheory.Monad.not_isNontrivialMonad_iff_isTrivialMonad`,
  `CategoryTheory.Monad.isTrivialMonad_iff_forall_subsingleton`,
  `CategoryTheory.Monad.isTrivialMonad_iff_subsingleton_bool`,
  `CategoryTheory.Monad.isNontrivialMonad_tfae`,
  `CategoryTheory.Monad.isNontrivialMonad_iff_exists_nontrivial`,
  `CategoryTheory.Monad.isNontrivialMonad_iff_forall_injective_η`,
  `CategoryTheory.Monad.isNontrivialMonad_iff_faithful_free`,
  `CategoryTheory.Monad.isNontrivialMonad_id`,
  `CategoryTheory.Monad.isTrivialMonad_terminalTypeMonad`,
  `CategoryTheory.Monad.not_isNontrivialMonad_terminalTypeMonad`,
  `CategoryTheory.Monad.isNontrivialMonad_endomorphismTypeMonad_iff`,
  `CategoryTheory.Monad.isNontrivialMonad_endomorphismTypeMonad`,
  `CategoryTheory.Monad.isTrivialMonad_endomorphismTypeMonad`.

## References

* David I. Spivak, *Kleisli Database Instances*, arXiv:1209.1011 (2012) (source licensed under
  CC BY 3.0).
-/

@[expose] public section

namespace CategoryTheory.Monad

universe u

section EndomorphismMonad

/-- Kock's endomorphism (codensity) monad `X ↦ (X → A) → A` on `Type u` associated to a type `A`,
with unit `x ↦ fun g ↦ g x` and multiplication `Φ ↦ fun g ↦ Φ (fun φ ↦ φ g)`. -/
def endomorphismTypeMonad (A : Type u) : Monad (Type u) where
  toFunctor :=
    { obj X := (X → A) → A
      map f := ↾fun φ g ↦ φ (g ∘ f)
      map_id _ := rfl
      map_comp _ _ := rfl }
  η := { app _ := ↾fun x g ↦ g x, naturality _ _ _ := rfl }
  μ := { app _ := ↾fun Φ g ↦ Φ (fun φ ↦ φ g), naturality _ _ _ := rfl }
  assoc _ := rfl
  left_unit _ := rfl
  right_unit _ := rfl

/-- Object action of `endomorphismTypeMonad A` at `X`. -/
@[simp, grind =] lemma endomorphismTypeMonad_obj (A X : Type u) :
    (endomorphismTypeMonad A).obj X = ((X → A) → A) := rfl

/-- Morphism action of `endomorphismTypeMonad A` on `f : X ⟶ Y` evaluated at `φ : (X → A) → A`
and `g : Y → A`. -/
@[simp, grind =] lemma endomorphismTypeMonad_map_apply (A : Type u) {X Y : Type u}
    (f : X ⟶ Y) (φ : (X → A) → A) (g : Y → A) :
    (dsimp% (endomorphismTypeMonad A).map f φ) g = φ (g ∘ f) := rfl

/-- Unit evaluation of `endomorphismTypeMonad A` at `x : X` and `g : X → A`. -/
@[simp, grind =] lemma endomorphismTypeMonad_η_app_apply (A X : Type u) (x : X) (g : X → A) :
    (dsimp% (endomorphismTypeMonad A).η.app X x) g = g x := rfl

/-- Multiplication evaluation of `endomorphismTypeMonad A` at `Φ : (((X → A) → A) → A) → A` and
`g : X → A`. -/
@[simp, grind =] lemma endomorphismTypeMonad_μ_app_apply (A X : Type u)
    (Φ : (((X → A) → A) → A) → A) (g : X → A) :
    (dsimp% (endomorphismTypeMonad A).μ.app X Φ) g = Φ (fun φ ↦ φ g) := rfl

end EndomorphismMonad

section DerivedOperationsAndEquivalence

/-- The derived `X`-ary operation associated to `θ : T.obj X` on an Eilenberg–Moore `T`-algebra
`A`, evaluating a tuple `v : X → A.A` via `A.a (T.map (↾v) θ)`. -/
def Algebra.evalOp {T : Monad (Type u)} (A : T.Algebra) {X : Type u}
    (θ : T.obj X) (v : X → A.A) : A.A :=
  A.a (T.map (↾v) θ)

/-- Definitional unfolding of `Algebra.evalOp`. -/
lemma Algebra.evalOp_def {T : Monad (Type u)} (A : T.Algebra) {X : Type u}
    (θ : T.obj X) (v : X → A.A) : A.evalOp θ v = A.a (T.map (↾v) θ) := rfl

/-- Evaluating a unit term `T.η.app X x` at a tuple `v : X → A.A` projects to `v x`. -/
@[simp, grind =] lemma Algebra.evalOp_η {T : Monad (Type u)} (A : T.Algebra) {X : Type u}
    (x : X) (v : X → A.A) : A.evalOp (dsimp% T.η.app X x) v = v x := by
  have hnat := types_congr_hom (T.η.naturality (↾v)) x
  have hunit := types_congr_hom A.unit (v x)
  change A.a (T.map (↾v) (T.η.app X x)) = v x
  have hstep : T.map (↾v) (T.η.app X x) = T.η.app A.A (v x) := hnat.symm
  rw [hstep]
  exact hunit

/-- Evaluating a multiplied term `T.μ.app X Θ` iterates `Algebra.evalOp` on `Θ`. -/
@[simp, grind =] lemma Algebra.evalOp_μ {T : Monad (Type u)} (A : T.Algebra) {X : Type u}
    (Θ : T.obj (T.obj X)) (v : X → A.A) :
    A.evalOp (dsimp% T.μ.app X Θ) v = A.evalOp Θ (fun θ ↦ A.evalOp θ v) := by
  have hnat := types_congr_hom (T.μ.naturality (↾v)) Θ
  have hassoc := types_congr_hom A.assoc (T.map (T.map (↾v)) Θ)
  have hcomp := types_congr_hom (T.toFunctor.map_comp (T.map (↾v)) A.a) Θ
  change A.a (T.map (↾v) (T.μ.app X Θ)) = A.a (T.map (↾fun θ ↦ A.a (T.map (↾v) θ)) Θ)
  have hstep : T.map (↾v) (T.μ.app X Θ) = T.μ.app A.A (T.map (T.map (↾v)) Θ) := hnat.symm
  rw [hstep]
  have ha : A.a (T.μ.app A.A (T.map (T.map (↾v)) Θ)) =
      A.a (T.map A.a (T.map (T.map (↾v)) Θ)) := hassoc
  rw [ha]
  have hmap : T.map A.a (T.map (T.map (↾v)) Θ) = T.map (T.map (↾v) ≫ A.a) Θ := hcomp.symm
  rw [hmap]
  rfl

/-- Evaluating a mapped term `T.map f θ` reindexes the tuple `v` by `f`. -/
@[simp, grind =] lemma Algebra.evalOp_map {T : Monad (Type u)} (A : T.Algebra) {X Y : Type u}
    (f : X ⟶ Y) (θ : T.obj X) (v : Y → A.A) :
    A.evalOp (T.map f θ) v = A.evalOp θ (v ∘ f) := by
  have hcomp := types_congr_hom (T.toFunctor.map_comp f (↾v)) θ
  exact congrArg A.a hcomp.symm

/-- Evaluating a term `t : T.obj A.A` at `_root_.id` recovers the structure map `A.a t`. -/
@[simp, grind =] lemma Algebra.evalOp_id {T : Monad (Type u)} (A : T.Algebra) (t : T.obj A.A) :
    A.evalOp t _root_.id = A.a t := by
  have hid := types_congr_hom (T.toFunctor.map_id A.A) t
  exact congrArg A.a hid

/-- The derived operation `A.evalOp θ v` agrees with the free-algebra adjunction transpose
`(T.adj.homEquiv X A).symm (↾v)` evaluated at `θ`. -/
lemma Algebra.evalOp_freeDesc {T : Monad (Type u)} (A : T.Algebra) {X : Type u}
    (θ : T.obj X) (v : X → A.A) :
    ((T.adj.homEquiv X A).symm (↾v)).f θ = A.evalOp θ v := by
  have h := Adjunction.homEquiv_counit T.adj (X := X) (Y := A) (↾v)
  have hf : ((T.adj.homEquiv X A).symm (↾v)).f = T.map (↾v) ≫ A.a := by
    rw [h]
    simp only [Algebra.comp_f, Monad.free_map_f, Monad.adj_counit]
  exact types_congr_hom hf θ

/-- Every `T`-algebra morphism `h : A ⟶ B` commutes with all derived operations `evalOp`. -/
lemma Algebra.hom_evalOp {T : Monad (Type u)} {A B : T.Algebra} (h : A ⟶ B) {X : Type u}
    (θ : T.obj X) (v : X → A.A) :
    h.f (A.evalOp θ v) = B.evalOp θ (h.f ∘ v) := by
  have hh := types_congr_hom h.h (T.map (↾v) θ)
  have hcomp := types_congr_hom (T.toFunctor.map_comp (↾v) h.f) θ
  exact hh.symm.trans (congrArg B.a hcomp.symm)

/-- On the free `T`-algebra `T.free.obj Y`, the derived operation `evalOp` acts by
`T.μ.app Y (T.map (↾v) θ)`. -/
@[simp, grind =] lemma Algebra.evalOp_free {T : Monad (Type u)} {X Y : Type u}
    (θ : T.obj X) (v : X → T.obj Y) :
    (T.free.obj Y).evalOp θ v = T.μ.app Y (T.map (↾v) θ) := rfl

/-- The canonical monad morphism `T ⟶ endomorphismTypeMonad A.A` induced by an Eilenberg–Moore
`T`-algebra `A`, sending `θ : T.obj X` to the derived operation `v ↦ A.evalOp θ v`. -/
def Algebra.toEndomorphismMonadHom {T : Monad (Type u)} (A : T.Algebra) :
    T ⟶ endomorphismTypeMonad A.A where
  app X := ↾fun θ v ↦ A.evalOp θ v
  naturality _ _ f := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext θ; funext g
    exact A.evalOp_map f θ g
  app_η X := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext x; funext g
    exact A.evalOp_η x g
  app_μ X := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext Θ; funext g
    have hcomp := types_congr_hom
      (T.toFunctor.map_comp (↾fun θ v ↦ A.evalOp θ v) (↾fun φ : (X → A.A) → A.A ↦ φ g)) Θ
    change A.evalOp (T.μ.app X Θ) g =
      A.evalOp (T.map (↾fun θ v ↦ A.evalOp θ v) Θ) (fun φ ↦ φ g)
    rw [A.evalOp_μ Θ g, Algebra.evalOp_def, Algebra.evalOp_def]
    exact congrArg A.a hcomp

/-- Componentwise evaluation of `A.toEndomorphismMonadHom` at `X`, `θ : T.obj X`, and
`v : X → A.A`. -/
@[simp, grind =] lemma Algebra.toEndomorphismMonadHom_app_apply {T : Monad (Type u)}
    (A : T.Algebra) (X : Type u) (θ : T.obj X) (v : X → A.A) :
    (dsimp% A.toEndomorphismMonadHom.app X θ) v = A.evalOp θ v := rfl

/-- The Eilenberg–Moore `T`-algebra on `A` induced by a monad morphism
`φ : T ⟶ endomorphismTypeMonad A`, with structure map `t ↦ φ.app A t _root_.id`. -/
def algebraOfEndomorphismMonadHom {T : Monad (Type u)} {A : Type u}
    (φ : T ⟶ endomorphismTypeMonad A) : T.Algebra where
  A := A
  a := ↾fun t ↦ (dsimp% φ.app A t) _root_.id
  unit := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext x
    exact congrFun (types_congr_hom (φ.app_η A) x) _root_.id
  assoc := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext t
    let ev : ((A → A) → A) → A := fun ψ ↦ ψ _root_.id
    let aFun : T.obj A → A := fun s ↦ (dsimp% φ.app A s) _root_.id
    have hμ : (dsimp% φ.app A (T.μ.app A t)) _root_.id =
        (dsimp% φ.app ((endomorphismTypeMonad A).obj A) (T.map (φ.app A) t)) ev :=
      congrFun (types_congr_hom (φ.app_μ A) t) _root_.id
    have hnat1 : (dsimp% φ.app ((endomorphismTypeMonad A).obj A) (T.map (φ.app A) t)) ev =
        (dsimp% φ.app (T.obj A) t) aFun :=
      congrFun (types_congr_hom (φ.toNatTrans.naturality (φ.app A)) t) ev
    have hnat2 : (dsimp% φ.app A (T.map (↾aFun) t)) _root_.id =
        (dsimp% φ.app (T.obj A) t) aFun :=
      congrFun (types_congr_hom (φ.toNatTrans.naturality (↾aFun)) t) _root_.id
    exact hμ.trans (hnat1.trans hnat2.symm)

/-- Carrier of `algebraOfEndomorphismMonadHom φ`. -/
@[simp, grind =] lemma algebraOfEndomorphismMonadHom_A {T : Monad (Type u)} {A : Type u}
    (φ : T ⟶ endomorphismTypeMonad A) : (algebraOfEndomorphismMonadHom φ).A = A := rfl

/-- Structure map evaluation of `algebraOfEndomorphismMonadHom φ` at `t : T.obj A`. -/
@[simp, grind =] lemma algebraOfEndomorphismMonadHom_a_apply {T : Monad (Type u)} {A : Type u}
    (φ : T ⟶ endomorphismTypeMonad A) (t : T.obj A) :
    (dsimp% (algebraOfEndomorphismMonadHom φ).a t) = (dsimp% φ.app A t) _root_.id := rfl

/-- Recovering a `T`-algebra `A` from its associated monad morphism
`A.toEndomorphismMonadHom : T ⟶ endomorphismTypeMonad A.A`. -/
@[simp] theorem algebraOfEndomorphismMonadHom_toEndomorphismMonadHom {T : Monad (Type u)}
    (A : T.Algebra) : algebraOfEndomorphismMonadHom A.toEndomorphismMonadHom = A := by
  rcases A with ⟨X, a, unit, assoc⟩
  have ha : (↾fun t ↦ Algebra.evalOp (T := T) ⟨X, a, unit, assoc⟩ t _root_.id) = a := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext t
    exact Algebra.evalOp_id ⟨X, a, unit, assoc⟩ t
  dsimp only [algebraOfEndomorphismMonadHom, Algebra.toEndomorphismMonadHom]
  congr 1

/-- Recovering a monad morphism `φ : T ⟶ endomorphismTypeMonad A` from its associated `T`-algebra
`algebraOfEndomorphismMonadHom φ`. -/
@[simp] theorem toEndomorphismMonadHom_algebraOfEndomorphismMonadHom {T : Monad (Type u)}
    {A : Type u} (φ : T ⟶ endomorphismTypeMonad A) :
    (algebraOfEndomorphismMonadHom φ).toEndomorphismMonadHom = φ := by
  ext X θ
  funext g
  exact congrFun (types_congr_hom (φ.toNatTrans.naturality (↾g)) θ) _root_.id

/-- Explicit bijection between Eilenberg–Moore `T`-algebra structure morphisms on a fixed type `A`
and monad morphisms `T ⟶ endomorphismTypeMonad A`. -/
def algebraStructureEquivEndomorphismMonadHom (T : Monad (Type u)) (A : Type u) :
    { a : T.obj A ⟶ A // T.η.app A ≫ a = 𝟙 A ∧ T.μ.app A ≫ a = T.map a ≫ a } ≃
      (T ⟶ endomorphismTypeMonad A) where
  toFun s := Algebra.toEndomorphismMonadHom ⟨A, s.val, s.property.1, s.property.2⟩
  invFun φ :=
    ⟨(algebraOfEndomorphismMonadHom φ).a,
     (algebraOfEndomorphismMonadHom φ).unit,
     (algebraOfEndomorphismMonadHom φ).assoc⟩
  left_inv s := by
    apply Subtype.ext
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext t
    exact Algebra.evalOp_id ⟨A, s.val, s.property.1, s.property.2⟩ t
  right_inv φ := toEndomorphismMonadHom_algebraOfEndomorphismMonadHom φ

/-- Forward evaluation of `algebraStructureEquivEndomorphismMonadHom`. -/
@[simp, grind =] lemma algebraStructureEquivEndomorphismMonadHom_apply (T : Monad (Type u))
    (A : Type u)
    (s : { a : T.obj A ⟶ A // T.η.app A ≫ a = 𝟙 A ∧ T.μ.app A ≫ a = T.map a ≫ a })
    (X : Type u) (θ : T.obj X) (v : X → A) :
    (dsimp% (algebraStructureEquivEndomorphismMonadHom T A s).app X θ) v = s.val (T.map (↾v) θ) :=
  rfl

/-- Inverse evaluation of `algebraStructureEquivEndomorphismMonadHom`. -/
@[simp, grind =] lemma algebraStructureEquivEndomorphismMonadHom_symm_apply (T : Monad (Type u))
    (A : Type u) (φ : T ⟶ endomorphismTypeMonad A) (t : T.obj A) :
    ((algebraStructureEquivEndomorphismMonadHom T A).symm φ).val t = (dsimp% φ.app A t) _root_.id :=
  rfl

/-- Restriction of algebras along a monad morphism `π : T ⟶ S` pulls back derived operations by
applying `π.app X`. -/
@[simp, grind =] lemma algebraFunctorOfMonadHom_evalOp {T S : Monad (Type u)} (π : T ⟶ S)
    (B : S.Algebra) {X : Type u} (θ : T.obj X) (v : X → B.A) :
    ((algebraFunctorOfMonadHom π).obj B).evalOp θ v = B.evalOp (π.app X θ) v := by
  have hnat := types_congr_hom (π.toNatTrans.naturality (↾v)) θ
  exact congrArg B.a hnat

/-- Restriction of algebras along a monad morphism `π : T ⟶ S` corresponds to precomposition with
`π` under `Algebra.toEndomorphismMonadHom`. -/
@[simp, grind =] theorem algebraFunctorOfMonadHom_toEndomorphismMonadHom {T S : Monad (Type u)}
    (π : T ⟶ S) (B : S.Algebra) :
    ((algebraFunctorOfMonadHom π).obj B).toEndomorphismMonadHom =
      π ≫ B.toEndomorphismMonadHom := by
  ext X θ
  funext v
  exact algebraFunctorOfMonadHom_evalOp π B θ v

end DerivedOperationsAndEquivalence

section MonomorphismsAndEpimorphisms

/-- **Manes–Mulry Lemma (monomorphism part)**: every monad `T` on `Type u` sends injective
functions to injective functions (including when the domain `X` is empty). -/
theorem map_injective_of_injective (T : Monad (Type u)) {X Y : Type u} {f : X ⟶ Y}
    (hf : Function.Injective f) : Function.Injective (T.map f) := by
  by_cases hX : Nonempty X
  · let r : Y ⟶ X := ↾Function.invFun f
    have hrf : f ≫ r = 𝟙 X := by
      apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext x
      exact Function.leftInverse_invFun hf x
    have hcomp : T.map f ≫ T.map r = 𝟙 (T.obj X) := by
      rw [← T.toFunctor.map_comp, hrf, T.toFunctor.map_id]
    intro t₁ t₂ ht
    have h1 := types_congr_hom hcomp t₁
    have h2 := types_congr_hom hcomp t₂
    exact h1.symm.trans ((congrArg (T.map r) ht).trans h2)
  · by_cases hTX : Nonempty (T.obj X)
    · obtain ⟨t₀⟩ := hTX
      let r : Y ⟶ T.obj X := ↾fun _ ↦ t₀
      have hrf : f ≫ r = T.η.app X := by
        apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext x
        exact False.elim (hX ⟨x⟩)
      have hcomp : T.map f ≫ (T.map r ≫ T.μ.app X) = 𝟙 (T.obj X) := by
        rw [← Category.assoc, ← T.toFunctor.map_comp, hrf, T.right_unit X]
      intro t₁ t₂ ht
      have h1 := types_congr_hom hcomp t₁
      have h2 := types_congr_hom hcomp t₂
      exact h1.symm.trans ((congrArg (T.map r ≫ T.μ.app X) ht).trans h2)
    · intro t₁ _
      exact False.elim (hTX ⟨t₁⟩)

/-- Every monad `T : Monad (Type u)` preserves monomorphisms. -/
instance instPreservesMonomorphismsMonadType (T : Monad (Type u)) :
    Functor.PreservesMonomorphisms (T : Type u ⥤ Type u) where
  preserves f hf :=
    (mono_iff_injective (T.map f)).mpr
      (map_injective_of_injective T ((mono_iff_injective f).mp hf))

/-- The free algebra functor `T.free : Type u ⥤ T.Algebra` preserves monomorphisms for every monad
`T` on `Type u`. -/
instance instPreservesMonomorphismsFreeType (T : Monad (Type u)) :
    Functor.PreservesMonomorphisms T.free where
  preserves f hf := by
    have hmono : Mono (T.map f) := inferInstance
    exact algebra_mono_of_mono T (T.free.map f) (h := hmono)

/-- For every monad `T` on `Type u`, `T.free.map f` has injective underlying function whenever `f`
is injective. -/
theorem free_map_f_injective (T : Monad (Type u)) {X Y : Type u} {f : X ⟶ Y}
    (hf : Function.Injective f) : Function.Injective (T.free.map f).f :=
  map_injective_of_injective T hf

/-- A morphism `f : A ⟶ B` in `T.Algebra` for a monad `T` on `Type u` is a monomorphism if and
only if its underlying function `f.f` is injective. -/
theorem algebra_mono_iff_injective {T : Monad (Type u)} {A B : T.Algebra} (f : A ⟶ B) :
    Mono f ↔ Function.Injective f.f := by
  constructor
  · intro hf
    have hmono : Mono (T.forget.map f) := inferInstance
    exact (mono_iff_injective f.f).mp hmono
  · intro hf
    have hmono : Mono f.f := (mono_iff_injective f.f).mpr hf
    exact algebra_mono_of_mono T f

/-- Every monad `T` on `Type u` sends surjective functions to surjective functions. -/
theorem map_surjective_of_surjective (T : Monad (Type u)) {X Y : Type u} {f : X ⟶ Y}
    (hf : Function.Surjective f) : Function.Surjective (T.map f) := by
  let s : Y ⟶ X := ↾Function.surjInv hf
  have hsf : s ≫ f = 𝟙 Y := by
    apply TypeCat.Hom.ext; apply TypeCat.Fun.ext; funext y
    exact Function.surjInv_eq hf y
  have hcomp : T.map s ≫ T.map f = 𝟙 (T.obj Y) := by
    rw [← T.toFunctor.map_comp, hsf, T.toFunctor.map_id]
  intro t
  exact ⟨T.map s t, types_congr_hom hcomp t⟩

/-- Every monad `T : Monad (Type u)` preserves epimorphisms. -/
instance instPreservesEpimorphismsMonadType (T : Monad (Type u)) :
    Functor.PreservesEpimorphisms (T : Type u ⥤ Type u) where
  preserves f hf :=
    (epi_iff_surjective (T.map f)).mpr
      (map_surjective_of_surjective T ((epi_iff_surjective f).mp hf))

/-- For every monad `T` on `Type u`, `T.free.map f` has surjective underlying function whenever `f`
is surjective. -/
theorem free_map_f_surjective (T : Monad (Type u)) {X Y : Type u} {f : X ⟶ Y}
    (hf : Function.Surjective f) : Function.Surjective (T.free.map f).f :=
  map_surjective_of_surjective T hf

end MonomorphismsAndEpimorphisms

section TrivialAndNontrivialMonads

/-- A monad `T` on `Type u` is *trivial* if every Eilenberg–Moore `T`-algebra has a subsingleton
carrier. -/
def IsTrivialMonad (T : Monad (Type u)) : Prop :=
  ∀ A : T.Algebra, Subsingleton A.A

/-- Definitional unfolding of `IsTrivialMonad`. -/
lemma isTrivialMonad_def (T : Monad (Type u)) :
    IsTrivialMonad T = ∀ A : T.Algebra, Subsingleton A.A := rfl

/-- A monad `T` on `Type u` is *nontrivial* if it admits an Eilenberg–Moore algebra with a
nontrivial carrier. -/
def IsNontrivialMonad (T : Monad (Type u)) : Prop :=
  ∃ A : T.Algebra, Nontrivial A.A

/-- Definitional unfolding of `IsNontrivialMonad`. -/
lemma isNontrivialMonad_def (T : Monad (Type u)) :
    IsNontrivialMonad T = ∃ A : T.Algebra, Nontrivial A.A := rfl

/-- A monad on `Type u` is not trivial if and only if it is nontrivial. -/
@[simp, grind =] theorem not_isTrivialMonad_iff_isNontrivialMonad (T : Monad (Type u)) :
    ¬ IsTrivialMonad T ↔ IsNontrivialMonad T := by
  simp only [IsTrivialMonad, IsNontrivialMonad, not_forall, not_subsingleton_iff_nontrivial]

/-- A monad on `Type u` is not nontrivial if and only if it is trivial. -/
@[simp, grind =] theorem not_isNontrivialMonad_iff_isTrivialMonad (T : Monad (Type u)) :
    ¬ IsNontrivialMonad T ↔ IsTrivialMonad T := by
  simp only [IsTrivialMonad, IsNontrivialMonad, not_exists, not_nontrivial_iff_subsingleton]

/-- A monad `T` on `Type u` is trivial if and only if `T.obj X` is a subsingleton for every
`X : Type u`. -/
theorem isTrivialMonad_iff_forall_subsingleton (T : Monad (Type u)) :
    IsTrivialMonad T ↔ ∀ X : Type u, Subsingleton (T.obj X) := by
  constructor
  · intro hT X
    exact hT (T.free.obj X)
  · intro hSub A
    have hS : Subsingleton (T.obj A.A) := hSub A.A
    refine ⟨fun x y ↦ ?_⟩
    have hx := types_congr_hom A.unit x
    have hy := types_congr_hom A.unit y
    exact hx.symm.trans ((congrArg A.a (Subsingleton.elim _ _)).trans hy)

/-- A monad `T` on `Type u` is trivial if and only if `T.obj (ULift.{u} Bool)` is a
subsingleton. -/
theorem isTrivialMonad_iff_subsingleton_bool (T : Monad (Type u)) :
    IsTrivialMonad T ↔ Subsingleton (T.obj (ULift.{u} Bool)) := by
  constructor
  · intro hT
    exact (isTrivialMonad_iff_forall_subsingleton T).mp hT (ULift.{u} Bool)
  · intro hBool
    refine (isTrivialMonad_iff_forall_subsingleton T).mpr fun X ↦ ?_
    refine ⟨fun t₁ t₂ ↦ ?_⟩
    let p : ULift.{u} Bool ⟶ T.obj X := ↾fun b ↦ if b.down then t₁ else t₂
    have hnat1 := types_congr_hom (T.η.naturality p) (ULift.up true)
    have hnat2 := types_congr_hom (T.η.naturality p) (ULift.up false)
    have hηBool : T.η.app (ULift.{u} Bool) (ULift.up true) =
        T.η.app (ULift.{u} Bool) (ULift.up false) := Subsingleton.elim _ _
    have ht12 : T.η.app (T.obj X) t₁ = T.η.app (T.obj X) t₂ :=
      hnat1.trans ((congrArg (T.map p) hηBool).trans hnat2.symm)
    have hl1 := types_congr_hom (T.left_unit X) t₁
    have hl2 := types_congr_hom (T.left_unit X) t₂
    exact hl1.symm.trans ((congrArg (T.μ.app X) ht12).trans hl2)

/-- Four-way equivalence characterizing nontrivial monads on `Type u`:
1. `IsNontrivialMonad T` (existence of a nontrivial `T`-algebra),
2. `∃ X : Type u, Nontrivial (T.obj X)`,
3. `∀ X : Type u, Function.Injective (T.η.app X)`,
4. `T.free.Faithful`. -/
theorem isNontrivialMonad_tfae (T : Monad (Type u)) :
    List.TFAE
      [IsNontrivialMonad T,
       ∃ X : Type u, Nontrivial (T.obj X),
       ∀ X : Type u, Function.Injective (T.η.app X),
       T.free.Faithful] := by
  tfae_have 1 ↔ 2 := by
    rw [← not_isTrivialMonad_iff_isNontrivialMonad, isTrivialMonad_iff_forall_subsingleton]
    simp only [not_forall, not_subsingleton_iff_nontrivial]
  tfae_have 2 → 3 := by
    intro ⟨Y, hY⟩ X x₁ x₂ hηeq
    by_contra hne
    have hNotTriv : ¬ IsTrivialMonad T := by
      rw [isTrivialMonad_iff_forall_subsingleton]
      intro hAll
      exact not_subsingleton (T.obj Y) (hAll Y)
    apply hNotTriv
    rw [isTrivialMonad_iff_subsingleton_bool]
    let i : ULift.{u} Bool ⟶ X := ↾fun b ↦ if b.down then x₁ else x₂
    have hi : Function.Injective i := by
      rintro ⟨b₁⟩ ⟨b₂⟩ h
      cases b₁ <;> cases b₂
      · rfl
      · exact False.elim (hne h.symm)
      · exact False.elim (hne h)
      · rfl
    have hTi : Function.Injective (T.map i) := map_injective_of_injective T hi
    have hnat1 := types_congr_hom (T.η.naturality i) (ULift.up true)
    have hnat2 := types_congr_hom (T.η.naturality i) (ULift.up false)
    have hηBool : T.η.app (ULift.{u} Bool) (ULift.up true) =
        T.η.app (ULift.{u} Bool) (ULift.up false) :=
      hTi (hnat1.symm.trans (hηeq.trans hnat2))
    refine ⟨fun t₁ t₂ ↦ ?_⟩
    let p : ULift.{u} Bool ⟶ T.obj (ULift.{u} Bool) := ↾fun b ↦ if b.down then t₁ else t₂
    have hp1 := types_congr_hom (T.η.naturality p) (ULift.up true)
    have hp2 := types_congr_hom (T.η.naturality p) (ULift.up false)
    have hηt : T.η.app (T.obj (ULift.{u} Bool)) t₁ = T.η.app (T.obj (ULift.{u} Bool)) t₂ :=
      hp1.trans ((congrArg (T.map p) hηBool).trans hp2.symm)
    have hl1 := types_congr_hom (T.left_unit (ULift.{u} Bool)) t₁
    have hl2 := types_congr_hom (T.left_unit (ULift.{u} Bool)) t₂
    exact hl1.symm.trans ((congrArg (T.μ.app (ULift.{u} Bool)) hηt).trans hl2)
  tfae_have 3 → 4 := by
    intro hinj
    have : ∀ X : Type u, Mono (T.adj.unit.app X) := fun X ↦
      (mono_iff_injective (T.η.app X)).mpr (hinj X)
    exact T.adj.faithful_L_of_mono_unit_app
  tfae_have 4 → 3 := by
    intro hFaith X
    have : T.free.Faithful := hFaith
    have hMono : Mono (T.adj.unit.app X) := inferInstance
    exact (mono_iff_injective (T.η.app X)).mp hMono
  tfae_have 3 → 2 := by
    intro hinj
    refine ⟨ULift.{u} Bool, ⟨⟨T.η.app (ULift.{u} Bool) (ULift.up true),
      T.η.app (ULift.{u} Bool) (ULift.up false), fun h ↦ ?_⟩⟩⟩
    exact Bool.false_ne_true (congrArg ULift.down (hinj (ULift.{u} Bool) h)).symm
  tfae_finish

/-- A monad `T` on `Type u` is nontrivial if and only if some `T.obj X` is nontrivial. -/
theorem isNontrivialMonad_iff_exists_nontrivial (T : Monad (Type u)) :
    IsNontrivialMonad T ↔ ∃ X : Type u, Nontrivial (T.obj X) :=
  (isNontrivialMonad_tfae T).out 1 2

/-- A monad `T` on `Type u` is nontrivial if and only if every unit component `T.η.app X` is
injective. -/
theorem isNontrivialMonad_iff_forall_injective_η (T : Monad (Type u)) :
    IsNontrivialMonad T ↔ ∀ X : Type u, Function.Injective (T.η.app X) :=
  (isNontrivialMonad_tfae T).out 1 3

/-- A monad `T` on `Type u` is nontrivial if and only if its free algebra functor `T.free` is
faithful. -/
theorem isNontrivialMonad_iff_faithful_free (T : Monad (Type u)) :
    IsNontrivialMonad T ↔ T.free.Faithful :=
  (isNontrivialMonad_tfae T).out 1 4

end TrivialAndNontrivialMonads

section Witnesses

/-- Positive witness: the identity monad `Monad.id (Type u)` is nontrivial. -/
theorem isNontrivialMonad_id : IsNontrivialMonad (Monad.id (Type u)) :=
  (isNontrivialMonad_iff_exists_nontrivial (Monad.id (Type u))).mpr
    ⟨ULift.{u} Bool,
      ⟨⟨ULift.up true, ULift.up false, fun h ↦ Bool.false_ne_true (congrArg ULift.down h).symm⟩⟩⟩

/-- Negative witness: `terminalTypeMonad` on `Type u` is trivial. -/
theorem isTrivialMonad_terminalTypeMonad : IsTrivialMonad terminalTypeMonad.{u} :=
  (isTrivialMonad_iff_forall_subsingleton terminalTypeMonad.{u}).mpr fun _ ↦
    inferInstanceAs (Subsingleton PUnit.{u + 1})

/-- Negative witness: `terminalTypeMonad` on `Type u` is not nontrivial. -/
theorem not_isNontrivialMonad_terminalTypeMonad : ¬ IsNontrivialMonad terminalTypeMonad.{u} :=
  (not_isNontrivialMonad_iff_isTrivialMonad terminalTypeMonad.{u}).mpr
    isTrivialMonad_terminalTypeMonad

/-- The endomorphism monad `endomorphismTypeMonad A` is nontrivial if and only if `A` is
nontrivial. -/
@[simp, grind =] theorem isNontrivialMonad_endomorphismTypeMonad_iff (A : Type u) :
    IsNontrivialMonad (endomorphismTypeMonad A) ↔ Nontrivial A := by
  constructor
  · intro h
    obtain ⟨X, hX⟩ := (isNontrivialMonad_iff_exists_nontrivial (endomorphismTypeMonad A)).mp h
    by_contra hNotNt
    have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hNotNt
    have : Nontrivial ((X → A) → A) := hX
    exact not_subsingleton ((X → A) → A) inferInstance
  · intro hA
    exact ⟨algebraOfEndomorphismMonadHom (𝟙 (endomorphismTypeMonad A)), hA⟩

/-- For any nontrivial type `A : Type u`, `endomorphismTypeMonad A` is nontrivial. -/
theorem isNontrivialMonad_endomorphismTypeMonad (A : Type u) [Nontrivial A] :
    IsNontrivialMonad (endomorphismTypeMonad A) :=
  (isNontrivialMonad_endomorphismTypeMonad_iff A).mpr inferInstance

/-- For any subsingleton type `A : Type u`, `endomorphismTypeMonad A` is trivial. -/
theorem isTrivialMonad_endomorphismTypeMonad (A : Type u) [Subsingleton A] :
    IsTrivialMonad (endomorphismTypeMonad A) := by
  rw [← not_isNontrivialMonad_iff_isTrivialMonad, isNontrivialMonad_endomorphismTypeMonad_iff]
  exact not_nontrivial A

end Witnesses

end CategoryTheory.Monad
