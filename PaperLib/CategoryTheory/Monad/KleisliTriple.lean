module

public import Mathlib.CategoryTheory.Monad.Types

import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Perm.Basic

/-!
# Kleisli Triples and Equivalence with Categorical Monads

This module develops Kleisli triples $(T, \eta, (\cdot)^*)$ on an arbitrary category $\mathcal{C}$,
the canonical equivalence `CategoryTheory.kleisliTripleEquivMonad` between Kleisli triples on
$\mathcal{C}$ and endofunctor monads `CategoryTheory.Monad C`, bridges from lawful Lean type-level
monads (`KleisliTriple.ofTypeMonad`), compatibility with `CategoryTheory.ofTypeMonad`, concrete
`Option` examples, and a sharpness counterexample showing that the left unit law
$\eta_A \gg f^* = f$ cannot be replaced by $\eta_A^* \gg f^* = f$ even when $T(A) = A$.

## Main declarations

- `CategoryTheory.KleisliTriple`: Kleisli triple $(T, \eta, \mathrm{lift})$ on a category
  $\mathcal{C}$, with laws `lift_η`, `η_comp_lift`, and `lift_comp_lift`.
- `CategoryTheory.KleisliTriple.map`, `CategoryTheory.KleisliTriple.μ`: induced functorial action
  and monad multiplication $\mu_A = (\mathrm{id}_{T A})^*$.
- `CategoryTheory.KleisliTriple.toMonad`, `CategoryTheory.KleisliTriple.ofMonad`,
  `CategoryTheory.kleisliTripleEquivMonad`: explicit two-sided inverse bijection between
  `KleisliTriple C` and `CategoryTheory.Monad C`.
- `CategoryTheory.KleisliTriple.ofTypeMonad`, `CategoryTheory.KleisliTriple.ofTypeMonad_eq_ofMonad`:
  Kleisli triple induced by a lawful `Monad M` on `Type u`, coinciding with
  `ofMonad (ofTypeMonad M)`.
- `CategoryTheory.KleisliTriple.exists_monad_obj_eq_and_lift_η_comp_lift_ne`: counterexample
  showing $\eta_A^* \gg f^* \ne f$ in general even when $T(A) = A$.

## References

* Daniel Romero Schellhorn, Till Mossakowski, Björn Gehrke, *NeSyCat Torch: A Differentiable
  Tensor Implementation of Categorical Semantics for Neurosymbolic Learning*, arXiv:2606.19279
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory

universe v u

section KleisliTripleCore

variable (C : Type u) [Category.{v} C]

/-- A Kleisli triple $(T, \eta, (\cdot)^*)$ on a category $\mathcal{C}$ consists of an object
mapping $T : \mathrm{Ob}(\mathcal{C}) \to \mathrm{Ob}(\mathcal{C})$, a unit family
$\eta_A : A \to T A$, and a Kleisli extension sending each morphism $f : A \to T B$ to
$f^* : T A \to T B$, satisfying $\eta_A^* = \mathrm{id}_{T A}$, $f^* \circ \eta_A = f$, and
$g^* \circ f^* = (g^* \circ f)^*$. -/
structure KleisliTriple where
  /-- The object map $T : \mathrm{Ob}(\mathcal{C}) \to \mathrm{Ob}(\mathcal{C})$. -/
  obj : C → C
  /-- The unit morphism $\eta_A : A \to T A$. -/
  η (A : C) : A ⟶ obj A
  /-- The Kleisli extension $f^* : T A \to T B$ of a morphism $f : A \to T B$. -/
  lift {A B : C} : (A ⟶ obj B) → (obj A ⟶ obj B)
  /-- Right unit law: extending the unit $\eta_A$ yields the identity on $T A$. -/
  lift_η (A : C) : lift (η A) = 𝟙 (obj A)
  /-- Left unit law: precomposing the Kleisli extension $f^*$ with $\eta_A$ recovers $f$. -/
  η_comp_lift {A B : C} (f : A ⟶ obj B) : η A ≫ lift f = f
  /-- Associativity law: composing Kleisli extensions equals extending the Kleisli composite. -/
  lift_comp_lift {A B D : C} (f : A ⟶ obj B) (g : B ⟶ obj D) :
    lift f ≫ lift g = lift (f ≫ lift g)

attribute [simp] KleisliTriple.lift_η
attribute [reassoc (attr := simp)] KleisliTriple.η_comp_lift KleisliTriple.lift_comp_lift

variable {C}

namespace KleisliTriple

/-- The induced morphism action $T(f) = (f \gg \eta_B)^* : T A \to T B$ of a Kleisli triple on a
morphism $f : A \to B$. -/
@[expose]
def map (K : KleisliTriple C) {A B : C} (f : A ⟶ B) : K.obj A ⟶ K.obj B :=
  K.lift (f ≫ K.η B)

/-- Unfolding formula for `KleisliTriple.map`. -/
lemma map_def (K : KleisliTriple C) {A B : C} (f : A ⟶ B) :
    K.map f = K.lift (f ≫ K.η B) :=
  rfl

/-- Functorial identity law for `KleisliTriple.map`. -/
@[simp]
lemma map_id (K : KleisliTriple C) (A : C) : K.map (𝟙 A) = 𝟙 (K.obj A) := by
  simp [map_def]

/-- Functorial composition law for `KleisliTriple.map`. -/
@[simp, reassoc]
lemma map_comp (K : KleisliTriple C) {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    K.map (f ≫ g) = K.map f ≫ K.map g := by
  simp [map_def]

/-- The multiplication $\mu_A = (\mathrm{id}_{T A})^* : T(T A) \to T A$ induced by a Kleisli
triple. -/
@[expose]
def μ (K : KleisliTriple C) (A : C) : K.obj (K.obj A) ⟶ K.obj A :=
  K.lift (𝟙 (K.obj A))

/-- Unfolding formula for `KleisliTriple.μ`. -/
lemma μ_def (K : KleisliTriple C) (A : C) : K.μ A = K.lift (𝟙 (K.obj A)) :=
  rfl

/-- Compatibility relating `KleisliTriple.map`, `KleisliTriple.μ`, and `KleisliTriple.lift`:
$T(f) \gg \mu_B = f^*$. -/
@[reassoc]
lemma map_comp_μ (K : KleisliTriple C) {A B : C} (f : A ⟶ K.obj B) :
    K.map f ≫ K.μ B = K.lift f := by
  simp [map_def, μ_def]

/-- Convert a `KleisliTriple C` into a categorical monad `CategoryTheory.Monad C`. -/
@[expose]
def toMonad (K : KleisliTriple C) : Monad C where
  obj := K.obj
  map f := K.map f
  map_id A := K.map_id A
  map_comp f g := K.map_comp f g
  η :=
    { app := K.η
      naturality _ _ f := by
        dsimp
        simp [map_def] }
  μ :=
    { app := K.μ
      naturality _ _ f := by
        dsimp
        simp [μ_def, map_def] }
  assoc A := by
    dsimp
    simp [map_def, μ_def]
  left_unit A := by
    dsimp
    simp [μ_def]
  right_unit A := by
    dsimp
    simp [map_def, μ_def]

/-- Construct a `KleisliTriple C` from a categorical monad `T : CategoryTheory.Monad C` via
$f^* = T(f) \gg \mu_B$. -/
@[expose]
def ofMonad (T : Monad C) : KleisliTriple C where
  obj := T.obj
  η A := T.η.app A
  lift f := T.map f ≫ T.μ.app _
  lift_η A := T.right_unit A
  η_comp_lift {A B} f := by
    have hnat : f ≫ T.η.app (T.obj B) = T.η.app A ≫ T.map f := T.η.naturality f
    rw [← Category.assoc, ← hnat, Category.assoc, T.left_unit, Category.comp_id]
  lift_comp_lift {A B D} f g := by
    have hnat : T.μ.app B ≫ T.map g = T.map (T.map g) ≫ T.μ.app (T.obj D) :=
      (T.μ.naturality g).symm
    calc
      (T.map f ≫ T.μ.app B) ≫ T.map g ≫ T.μ.app D
          = T.map f ≫ (T.μ.app B ≫ T.map g) ≫ T.μ.app D := by simp only [Category.assoc]
      _ = T.map f ≫ (T.map (T.map g) ≫ T.μ.app (T.obj D)) ≫ T.μ.app D := by rw [hnat]
      _ = T.map f ≫ T.map (T.map g) ≫ T.map (T.μ.app D) ≫ T.μ.app D := by
          simp only [Category.assoc, T.assoc]
      _ = T.map (f ≫ T.map g ≫ T.μ.app D) ≫ T.μ.app D := by
          simp only [Functor.map_comp, Category.assoc]

/-- Left inverse identity `ofMonad K.toMonad = K`. -/
@[simp]
lemma ofMonad_toMonad (K : KleisliTriple C) : ofMonad K.toMonad = K := by
  cases K with
  | mk obj η lift h1 h2 h3 =>
    dsimp [ofMonad, toMonad, map, μ]
    congr
    ext A B f
    rw [h3, Category.assoc, h2, Category.comp_id]

/-- Right inverse identity `(ofMonad T).toMonad = T`. -/
@[simp]
lemma toMonad_ofMonad (T : Monad C) : (ofMonad T).toMonad = T := by
  cases T with
  | mk toFunctor η μ assoc lunit runit =>
    cases toFunctor with
    | mk obj map map_id map_comp =>
      cases η with
      | mk η_app η_nat =>
        cases μ with
        | mk μ_app μ_nat =>
          dsimp [ofMonad, toMonad, KleisliTriple.map, KleisliTriple.μ] at *
          have hmap : (fun {A B : C} (f : A ⟶ B) ↦ map (f ≫ η_app B) ≫ μ_app B) = @map := by
            funext A B f
            rw [map_comp, Category.assoc, runit B, Category.comp_id]
          have hμ : (fun (A : C) ↦ map (𝟙 (obj A)) ≫ μ_app A) = μ_app := by
            funext A
            rw [map_id, Category.id_comp]
          congr <;> exact proof_irrel_heq _ _

end KleisliTriple

variable (C) in
/-- Canonical bijection between Kleisli triples `KleisliTriple C` and categorical monads
`CategoryTheory.Monad C` on any category `C`. -/
@[expose]
def kleisliTripleEquivMonad : KleisliTriple C ≃ Monad C where
  toFun := KleisliTriple.toMonad
  invFun := KleisliTriple.ofMonad
  left_inv := KleisliTriple.ofMonad_toMonad
  right_inv := KleisliTriple.toMonad_ofMonad

/-- Forward application formula for `kleisliTripleEquivMonad`. -/
@[simp, grind =]
lemma kleisliTripleEquivMonad_apply (K : KleisliTriple C) :
    kleisliTripleEquivMonad C K = K.toMonad :=
  rfl

/-- Inverse application formula for `kleisliTripleEquivMonad`. -/
@[simp, grind =]
lemma kleisliTripleEquivMonad_symm_apply (T : Monad C) :
    (kleisliTripleEquivMonad C).symm T = KleisliTriple.ofMonad T :=
  rfl

end KleisliTripleCore

namespace KleisliTriple

section TypeMonadBridge

/-- The `KleisliTriple (Type u)` induced by a lawful Lean type-level monad `M : Type u → Type u`,
where `η` is `pure` and `lift` is flipped monadic bind `fun f m ↦ m >>= f`. -/
@[expose]
def ofTypeMonad (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] :
    KleisliTriple (Type u) where
  obj := M
  η _ := ↾(pure : _ → M _)
  lift f := ↾fun m ↦ m >>= f
  lift_η _ := by
    ext m
    exact bind_pure m
  η_comp_lift f := by
    ext x
    exact pure_bind x f
  lift_comp_lift f g := by
    ext m
    exact bind_assoc m f g

/-- The Kleisli triple `ofTypeMonad M` agrees with `ofMonad (CategoryTheory.ofTypeMonad M)`. -/
theorem ofTypeMonad_eq_ofMonad (M : Type u → Type u) [_root_.Monad M] [LawfulMonad M] :
    ofTypeMonad M = ofMonad (CategoryTheory.ofTypeMonad M) := by
  dsimp [ofTypeMonad, ofMonad, CategoryTheory.ofTypeMonad]
  congr 1
  funext A B f
  ext m
  change (m >>= f) = joinM (f <$> m)
  rw [← bind_pure_comp f m]
  simp [joinM]

end TypeMonadBridge

section Examples

/-- Evaluating the Kleisli lift of the constant `none` map on `Option` at `some PUnit.unit`
yields `none`. -/
theorem optionLift_some_none :
    (ofTypeMonad Option.{u}).lift (↾fun _ : PUnit.{u + 1} ↦ (none : Option PUnit.{u + 1}))
      (some PUnit.unit) = none :=
  rfl

/-- Evaluating the Kleisli lift of `some` on `Option` at `none` yields `none`. -/
theorem optionLift_none_some :
    (ofTypeMonad Option.{u}).lift (↾fun x : PUnit.{u + 1} ↦ some x) (none : Option PUnit.{u + 1}) =
      none :=
  rfl

/-- Counterexample showing that the Kleisli left unit axiom `η_comp_lift` cannot be weakened by
extending the unit: there exist a category `C`, a monad `T : Monad C`, an object `A : C` with
`h : T.obj A = A`, and an endomorphism `f : A ⟶ T.obj A` such that
`eqToHom h.symm ≫ (ofMonad T).lift ((ofMonad T).η A) ≫ (ofMonad T).lift f ≠ f`.
In particular, replacing $\eta_A \gg f^*$ by $\eta_A^* \gg f^*$ yields a false identity even when
$T(A) = A$. -/
theorem exists_monad_obj_eq_and_lift_η_comp_lift_ne :
    ∃ (C : Type) (_ : Category.{0} C) (T : Monad C) (A : C) (h : T.obj A = A)
      (f : A ⟶ T.obj A),
      eqToHom h.symm ≫ (ofMonad T).lift ((ofMonad T).η A) ≫ (ofMonad T).lift f ≠ f := by
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hx_cases : ∀ x : Equiv.Perm (Fin 2), x = 1 ∨ x = s := by
    intro x
    have hne : x 0 ≠ x 1 := x.injective.ne (by decide)
    by_cases h0 : (x 0).val = 0
    · left
      have hx0 : x 0 = 0 := Fin.ext h0
      have hx1 : x 1 = 1 := by
        apply Fin.ext
        have : (x 1).val ≠ (x 0).val := fun h ↦ hne (Fin.ext h.symm)
        omega
      ext i
      rcases (Nat.lt_succ_iff_lt_or_eq.mp i.isLt) with hi | hi
      · have : i = 0 := Fin.ext (by omega)
        subst this; simp [hx0]
      · have : i = 1 := Fin.ext (by omega)
        subst this; simp [hx1]
    · right
      have hx0 : x 0 = 1 := by
        apply Fin.ext
        omega
      have hx1 : x 1 = 0 := by
        apply Fin.ext
        have : (x 1).val ≠ (x 0).val := fun h ↦ hne (Fin.ext h.symm)
        omega
      ext i
      rcases (Nat.lt_succ_iff_lt_or_eq.mp i.isLt) with hi | hi
      · have : i = 0 := Fin.ext (by omega)
        subst this; simp [s, hx0]
      · have : i = 1 := Fin.ext (by omega)
        subst this; simp [s, hx1]
  have hs_comm : ∀ x : Equiv.Perm (Fin 2), s * x = x * s := by
    intro x
    rcases hx_cases x with rfl | rfl <;> simp
  have hs_sq : s * s = 1 := by simp [s]
  let T : Monad (SingleObj (Equiv.Perm (Fin 2))) :=
    { obj := fun x ↦ x
      map := fun f ↦ f
      η :=
        { app := fun _ ↦ s
          naturality := fun _ _ f ↦ hs_comm f }
      μ :=
        { app := fun _ ↦ s
          naturality := fun _ _ f ↦ hs_comm f }
      assoc := fun _ ↦ rfl
      left_unit := fun _ ↦ hs_sq
      right_unit := fun _ ↦ hs_sq }
  refine ⟨SingleObj (Equiv.Perm (Fin 2)), inferInstance, T, SingleObj.star _, rfl,
    (1 : Equiv.Perm (Fin 2)), ?_⟩
  intro hEq
  have h1 :
      (ofMonad T).lift ((ofMonad T).η (SingleObj.star _)) = 𝟙 (T.obj (SingleObj.star _)) :=
    (ofMonad T).lift_η (SingleObj.star _)
  rw [eqToHom_refl, Category.id_comp, h1, Category.id_comp] at hEq
  dsimp [ofMonad, T] at hEq
  change (𝟙 (SingleObj.star (Equiv.Perm (Fin 2))) ≫ s :
      SingleObj.star (Equiv.Perm (Fin 2)) ⟶ SingleObj.star (Equiv.Perm (Fin 2))) =
    𝟙 (SingleObj.star (Equiv.Perm (Fin 2))) at hEq
  rw [Category.id_comp] at hEq
  have hs_val : s = (1 : Equiv.Perm (Fin 2)) := hEq
  have h01 : s 0 = (1 : Equiv.Perm (Fin 2)) 0 := congrArg (fun p ↦ p 0) hs_val
  revert h01
  decide

end Examples

end KleisliTriple

end CategoryTheory
