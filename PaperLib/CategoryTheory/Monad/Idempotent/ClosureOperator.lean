module

public import PaperLib.CategoryTheory.Monad.Idempotent.Basic
public import PaperLib.CategoryTheory.Monad.Idempotent.Comonad
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Monad.Products
public import Mathlib.Order.Closure

/-!
# Adjunction Bridges, Transport, Preorder Closure Operators, and Separating Witnesses

This module complements `PaperLib.CategoryTheory.Monad.Idempotent.Basic` and
`PaperLib.CategoryTheory.Monad.Idempotent.Comonad` with:

1. **Counit/unit-invertible adjunction bridges and isomorphism transport**:
   `CategoryTheory.Adjunction.isIdempotent_toMonad_of_isIso_counit`,
   `CategoryTheory.Adjunction.isIdempotent_toComonad_of_isIso_unit`,
   `CategoryTheory.instIsIdempotentToComonadCoreflectorAdjunction`,
   `CategoryTheory.MonadIso.isIdempotent_iff`, `CategoryTheory.ComonadIso.isIdempotent_iff`, and
   idempotence of `Monad.id C` and `Comonad.id C`.
2. **Thin categories and closure operators**:
   automatic idempotence of all monads and comonads on preorders
   (`CategoryTheory.Monad.instIsIdempotentOfPreorder`,
   `CategoryTheory.Comonad.instIsIdempotentOfPreorder`), and the explicit bijection
   `CategoryTheory.Monad.equivClosureOperator : Monad P ≃ ClosureOperator P` on partial orders.
3. **Separating witnesses**:
   `CategoryTheory.terminalTypeMonad` on `Type u₁`, `CategoryTheory.maxOneNatMonad`
   (`n ↦ max n 1`) on `ℕ`, and non-idempotence of `coprodMonad B` (`X ↦ B ⨿ X`) on `Type u₁` for
   any nonempty `B` (`CategoryTheory.not_isIdempotent_coprodMonad`).

## Main declarations

- `CategoryTheory.Adjunction.isIdempotent_toMonad_of_isIso_counit`,
  `CategoryTheory.Adjunction.isIdempotent_toComonad_of_isIso_unit`,
  `CategoryTheory.instIsIdempotentToComonadCoreflectorAdjunction`,
  `CategoryTheory.MonadIso.isIdempotent_iff`, `CategoryTheory.ComonadIso.isIdempotent_iff`,
  `CategoryTheory.Monad.instIsIdempotentId`, `CategoryTheory.Comonad.instIsIdempotentId`.
- `CategoryTheory.Monad.instIsIdempotentOfPreorder`,
  `CategoryTheory.Comonad.instIsIdempotentOfPreorder`,
  `CategoryTheory.Monad.toClosureOperator`, `CategoryTheory.ClosureOperator.toMonad`,
  `CategoryTheory.Monad.equivClosureOperator`.
- `CategoryTheory.terminalTypeMonad`, `CategoryTheory.isEmpty_terminalTypeMonad_toFunctor_iso_id`,
  `CategoryTheory.isEmpty_terminalTypeMonad_iso_id`, `CategoryTheory.maxOneNatMonad`,
  `CategoryTheory.isEmpty_maxOneNatMonad_toFunctor_iso_id`,
  `CategoryTheory.isEmpty_maxOneNatMonad_iso_id`,
  `CategoryTheory.not_isIdempotent_coprodMonad`.

## References

* David I. Spivak, *Kleisli Database Instances*, arXiv:1209.1011 (2012) (source licensed under
  CC BY 3.0).
-/

@[expose] public section

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

section AdjunctionsTransportAndPreorders

section ReflectiveAndCoreflectiveAdjunctions

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {L : C ⥤ D} {R : D ⥤ C}

/-- If `adj : L ⊣ R` has an invertible counit `adj.counit`, then `adj.toMonad` is idempotent. -/
theorem Adjunction.isIdempotent_toMonad_of_isIso_counit (adj : L ⊣ R) [IsIso adj.counit] :
    adj.toMonad.IsIdempotent where
  isIso_μ := (NatTrans.isIso_iff_isIso_app _).mpr fun X ↦
    inferInstanceAs (IsIso (R.map (adj.counit.app (L.obj X))))

/-- If `adj : L ⊣ R` has an invertible unit `adj.unit`, then `adj.toComonad` is idempotent. -/
theorem Adjunction.isIdempotent_toComonad_of_isIso_unit (adj : L ⊣ R) [IsIso adj.unit] :
    adj.toComonad.IsIdempotent where
  isIso_δ := (NatTrans.isIso_iff_isIso_app _).mpr fun Y ↦
    inferInstanceAs (IsIso (L.map (adj.unit.app (R.obj Y))))

/-- `(coreflectorAdjunction L).toComonad` is idempotent for `[Coreflective L]`. -/
instance instIsIdempotentToComonadCoreflectorAdjunction (L : C ⥤ D) [Coreflective L] :
    (coreflectorAdjunction L).toComonad.IsIdempotent :=
  Adjunction.isIdempotent_toComonad_of_isIso_unit (coreflectorAdjunction L)

end ReflectiveAndCoreflectiveAdjunctions

section TransportAndIdentity

variable {C : Type u₁} [Category.{v₁} C]

private theorem isIdempotent_of_monadIso {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) [T₁.IsIdempotent] :
    T₂.IsIdempotent :=
  (Monad.isIdempotent_iff_forall_isIso_μ_app T₂).mpr fun X ↦ by
    have _ : ∀ Z : C, IsIso (e.hom.app Z) :=
      (NatTrans.isIso_iff_isIso_app _).mp (inferInstanceAs (IsIso ((monadToFunctor C).map e.hom)))
    have _ : IsIso (T₁.map (e.hom.app X)) := T₁.toFunctor.map_isIso (e.hom.app X)
    have _ : IsIso ((T₁.map (e.hom.app X) ≫ e.hom.app (T₂.obj X)) ≫ T₂.μ.app X) := by
      rw [← e.hom.app_μ X]; infer_instance
    exact IsIso.of_isIso_comp_left (T₁.map (e.hom.app X) ≫ e.hom.app (T₂.obj X)) (T₂.μ.app X)

/-- Idempotence of monads is invariant under monad isomorphisms `e : T₁ ≅ T₂`. -/
theorem MonadIso.isIdempotent_iff {T₁ T₂ : Monad C} (e : T₁ ≅ T₂) :
    T₁.IsIdempotent ↔ T₂.IsIdempotent :=
  ⟨fun _ ↦ isIdempotent_of_monadIso e, fun _ ↦ isIdempotent_of_monadIso e.symm⟩

private theorem isIdempotent_of_comonadIso {G₁ G₂ : Comonad C} (e : G₁ ≅ G₂) [G₁.IsIdempotent] :
    G₂.IsIdempotent :=
  (Comonad.isIdempotent_iff_forall_isIso_δ_app G₂).mpr fun X ↦ by
    have _ : ∀ Z : C, IsIso (e.inv.app Z) :=
      (NatTrans.isIso_iff_isIso_app _).mp (inferInstanceAs (IsIso ((comonadToFunctor C).map e.inv)))
    have _ : IsIso (G₁.map (e.inv.app X)) := G₁.toFunctor.map_isIso (e.inv.app X)
    have _ : IsIso (G₂.δ.app X ≫ (e.inv.app (G₂.obj X) ≫ G₁.map (e.inv.app X))) := by
      rw [← e.inv.app_δ X]; infer_instance
    exact IsIso.of_isIso_comp_right (G₂.δ.app X) (e.inv.app (G₂.obj X) ≫ G₁.map (e.inv.app X))

/-- Idempotence of comonads is invariant under comonad isomorphisms `e : G₁ ≅ G₂`. -/
theorem ComonadIso.isIdempotent_iff {G₁ G₂ : Comonad C} (e : G₁ ≅ G₂) :
    G₁.IsIdempotent ↔ G₂.IsIdempotent :=
  ⟨fun _ ↦ isIdempotent_of_comonadIso e, fun _ ↦ isIdempotent_of_comonadIso e.symm⟩

namespace Monad

/-- The identity monad `Monad.id C` on any category `C` is idempotent. -/
instance instIsIdempotentId : (Monad.id C).IsIdempotent where
  isIso_μ := inferInstanceAs (IsIso (𝟙 (𝟭 C)))

end Monad

namespace Comonad

/-- The identity comonad `Comonad.id C` on any category `C` is idempotent. -/
instance instIsIdempotentId : (Comonad.id C).IsIdempotent where
  isIso_δ := inferInstanceAs (IsIso (𝟙 (𝟭 C)))

end Comonad

end TransportAndIdentity

section PreorderAndClosureOperator

namespace Monad

/-- On a preordered set `P` viewed as a thin category, every monad `T : Monad P` is idempotent. -/
instance instIsIdempotentOfPreorder {P : Type u₁} [Preorder P] (T : Monad P) :
    T.IsIdempotent where
  isIso_μ := (NatTrans.isIso_iff_isIso_app _).mpr fun x ↦
    ⟨⟨T.η.app (T.obj x), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

end Monad

namespace Comonad

/-- On a preordered set `P` viewed as a thin category, every comonad `G : Comonad P` is
idempotent. -/
instance instIsIdempotentOfPreorder {P : Type u₁} [Preorder P] (G : Comonad P) :
    G.IsIdempotent where
  isIso_δ := (NatTrans.isIso_iff_isIso_app _).mpr fun x ↦
    ⟨⟨G.ε.app (G.obj x), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

end Comonad

/-- The closure operator on a partial order `P` associated to a monad `T : Monad P`. -/
@[simps]
def Monad.toClosureOperator {P : Type u₁} [PartialOrder P] (T : Monad P) : ClosureOperator P where
  toFun := T.obj
  monotone' := T.toFunctor.monotone
  le_closure' x := leOfHom (T.η.app x)
  idempotent' x := le_antisymm (leOfHom (T.μ.app x)) (leOfHom (T.η.app (T.obj x)))

/-- The monad on a partial order `P` associated to a closure operator `c : ClosureOperator P`. -/
@[simps! obj]
def ClosureOperator.toMonad {P : Type u₁} [PartialOrder P] (c : ClosureOperator P) : Monad P where
  toFunctor := c.monotone.functor
  η := { app x := homOfLE (c.le_closure x) }
  μ := { app x := homOfLE (c.idempotent x).le }

/-- On a partial order `P`, monads `Monad P` correspond bijectively to `ClosureOperator P`. -/
def Monad.equivClosureOperator (P : Type u₁) [PartialOrder P] :
    Monad P ≃ ClosureOperator P where
  toFun := Monad.toClosureOperator
  invFun := ClosureOperator.toMonad
  left_inv T := by
    cases T with
    | mk F η μ assoc left_unit right_unit =>
      have hF : (Monad.toClosureOperator ⟨F, η, μ, assoc, left_unit, right_unit⟩).monotone.functor =
          F := Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _)
      have heq : ∀ (F' : P ⥤ P) (hF' : F' = F) (η' : 𝟭 P ⟶ F') (μ' : F' ⋙ F' ⟶ F')
          (h1 : ∀ X, F'.map (μ'.app X) ≫ μ'.app X = μ'.app (F'.obj X) ≫ μ'.app X)
          (h2 : ∀ X, η'.app (F'.obj X) ≫ μ'.app X = 𝟙 (F'.obj X))
          (h3 : ∀ X, F'.map (η'.app X) ≫ μ'.app X = 𝟙 (F'.obj X)),
          Monad.mk F' η' μ' h1 h2 h3 = Monad.mk F η μ assoc left_unit right_unit := by
        rintro F' rfl η' μ' h1 h2 h3
        congr <;> ext x <;> exact Subsingleton.elim _ _
      exact heq _ hF _ _ _ _ _
  right_inv c := by ext x; rfl

/-- Applying `Monad.equivClosureOperator P` to a monad `T` yields `T.toClosureOperator`. -/
@[simp, grind =]
theorem Monad.equivClosureOperator_apply {P : Type u₁} [PartialOrder P] (T : Monad P) :
    Monad.equivClosureOperator P T = T.toClosureOperator := rfl

/-- Evaluating the closure operator `Monad.equivClosureOperator P T` at `x` gives `T.obj x`. -/
@[grind =]
theorem Monad.equivClosureOperator_apply_apply {P : Type u₁} [PartialOrder P] (T : Monad P)
    (x : P) : Monad.equivClosureOperator P T x = T.obj x := rfl

/-- Applying `(Monad.equivClosureOperator P).symm` to `c` yields `ClosureOperator.toMonad c`. -/
@[simp, grind =]
theorem Monad.equivClosureOperator_symm_apply {P : Type u₁} [PartialOrder P]
    (c : ClosureOperator P) : (Monad.equivClosureOperator P).symm c = ClosureOperator.toMonad c :=
  rfl

/-- Object action of the monad `(Monad.equivClosureOperator P).symm c` at `x` is `c x`. -/
@[grind =]
theorem Monad.equivClosureOperator_symm_apply_obj {P : Type u₁} [PartialOrder P]
    (c : ClosureOperator P) (x : P) : ((Monad.equivClosureOperator P).symm c).obj x = c x := rfl

attribute [grind =] Monad.toClosureOperator_apply ClosureOperator.toMonad_obj

end PreorderAndClosureOperator

end AdjunctionsTransportAndPreorders

section SeparatingWitnesses

/-- The terminal-localization monad `X ↦ PUnit.{u₁ + 1}` on `Type u₁`. -/
@[simps! obj η_app μ_app]
def terminalTypeMonad : Monad (Type u₁) where
  toFunctor := (Functor.const (Type u₁)).obj PUnit.{u₁ + 1}
  η := { app _ := ↾fun _ ↦ PUnit.unit }
  μ := { app _ := 𝟙 PUnit.{u₁ + 1} }

/-- The terminal-localization monad `terminalTypeMonad` on `Type u₁` is idempotent. -/
instance instIsIdempotentTerminalTypeMonad : terminalTypeMonad.{u₁}.IsIdempotent where
  isIso_μ := (NatTrans.isIso_iff_isIso_app _).mpr fun _ ↦
    inferInstanceAs (IsIso (𝟙 PUnit.{u₁ + 1}))

/-- No nontrivial type `X : Type u₁` is `terminalTypeMonad`-local. -/
theorem not_isLocalObj_terminalTypeMonad_of_nontrivial (X : Type u₁) [Nontrivial X] :
    ¬ terminalTypeMonad.{u₁}.isLocalObj X := by
  rw [Monad.isLocalObj_iff]
  intro hIso
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have h1 := types_congr_hom (IsIso.hom_inv_id (terminalTypeMonad.η.app X)) x
  have h2 := types_congr_hom (IsIso.hom_inv_id (terminalTypeMonad.η.app X)) y
  dsimp [terminalTypeMonad] at h1 h2
  exact hxy (h1.symm.trans h2)

/-- The underlying endofunctor of `terminalTypeMonad` on `Type u₁` is not naturally isomorphic to
the identity functor `𝟭 (Type u₁)`. -/
theorem isEmpty_terminalTypeMonad_toFunctor_iso_id :
    IsEmpty ((terminalTypeMonad.{u₁} : Type u₁ ⥤ Type u₁) ≅ 𝟭 (Type u₁)) := ⟨fun e ↦ by
  let eB : PUnit.{u₁ + 1} ≅ ULift.{u₁} Bool := e.app (ULift.{u₁} Bool)
  have h1 := types_congr_hom eB.inv_hom_id ⟨true⟩
  have h2 := types_congr_hom eB.inv_hom_id ⟨false⟩
  have hu : eB.inv ⟨true⟩ = eB.inv ⟨false⟩ := Subsingleton.elim _ _
  have heq : (⟨true⟩ : ULift.{u₁} Bool) = ⟨false⟩ :=
    h1.symm.trans ((congrArg eB.hom hu).trans h2)
  cases ULift.up.inj heq⟩

/-- `terminalTypeMonad` on `Type u₁` is not isomorphic to `Monad.id (Type u₁)`. -/
theorem isEmpty_terminalTypeMonad_iso_id :
    IsEmpty (terminalTypeMonad.{u₁} ≅ Monad.id (Type u₁)) :=
  ⟨fun e ↦ isEmpty_terminalTypeMonad_toFunctor_iso_id.false ((monadToFunctor (Type u₁)).mapIso e)⟩

/-- The clamping closure monad `n ↦ max n 1` on the partial order `(ℕ, ≤)`. -/
@[simps! obj]
def maxOneNatMonad : Monad ℕ :=
  ClosureOperator.toMonad
    { toFun n := max n 1
      monotone' _ _ h := sup_le_sup_right h 1
      le_closure' n := le_max_left n 1
      idempotent' n := by simp }

/-- The clamping monad `maxOneNatMonad` on `ℕ` is idempotent. -/
instance instIsIdempotentMaxOneNatMonad : maxOneNatMonad.IsIdempotent := inferInstance

/-- `0 : ℕ` is not `maxOneNatMonad`-local. -/
theorem not_isLocalObj_maxOneNatMonad_zero : ¬ maxOneNatMonad.isLocalObj 0 := by
  rw [Monad.isLocalObj_iff, PartialOrder.isIso_iff_eq]; decide

/-- The underlying endofunctor of `maxOneNatMonad` on `ℕ` is not naturally isomorphic to the
identity functor `𝟭 ℕ`. -/
theorem isEmpty_maxOneNatMonad_toFunctor_iso_id :
    IsEmpty ((maxOneNatMonad : ℕ ⥤ ℕ) ≅ 𝟭 ℕ) := ⟨fun e ↦ by
  have hle : maxOneNatMonad.obj 0 ≤ (𝟭 ℕ).obj 0 := leOfHom (e.hom.app 0)
  dsimp [maxOneNatMonad] at hle
  exact Nat.not_succ_le_zero 0 hle⟩

/-- `maxOneNatMonad` on `ℕ` is not isomorphic to the identity monad `Monad.id ℕ`. -/
theorem isEmpty_maxOneNatMonad_iso_id : IsEmpty (maxOneNatMonad ≅ Monad.id ℕ) :=
  ⟨fun e ↦ isEmpty_maxOneNatMonad_toFunctor_iso_id.false ((monadToFunctor ℕ).mapIso e)⟩

/-- For any nonempty type `B : Type u₁`, `coprodMonad B` (`X ↦ B ⨿ X`) on `Type u₁` is not
idempotent. -/
theorem not_isIdempotent_coprodMonad (B : Type u₁) [Nonempty B] :
    ¬ (coprodMonad B).IsIdempotent := by
  rw [Monad.isIdempotent_iff]
  intro hμ
  obtain ⟨b⟩ := ‹Nonempty B›
  have _ : IsIso ((coprodMonad B).μ.app PEmpty.{u₁ + 1}) := inferInstance
  let f₁ : PUnit.{u₁ + 1} ⟶ Limits.coprod B (Limits.coprod B PEmpty.{u₁ + 1}) :=
    (↾fun _ ↦ b) ≫ Limits.coprod.inl
  let f₂ : PUnit.{u₁ + 1} ⟶ Limits.coprod B (Limits.coprod B PEmpty.{u₁ + 1}) :=
    (↾fun _ ↦ b) ≫ Limits.coprod.inl ≫ Limits.coprod.inr
  have hμeq : f₁ ≫ (coprodMonad B).μ.app PEmpty.{u₁ + 1} =
      f₂ ≫ (coprodMonad B).μ.app PEmpty.{u₁ + 1} := by simp [f₁, f₂, coprodMonad]
  have hf : f₁ = f₂ := (cancel_mono ((coprodMonad B).μ.app PEmpty.{u₁ + 1})).mp hμeq
  have hiso := hf =≫ (Limits.Types.binaryCoproductIso B (Limits.coprod B PEmpty.{u₁ + 1})).hom
  have happ := types_congr_hom hiso PUnit.unit
  simp [f₁, f₂] at happ

end SeparatingWitnesses

end CategoryTheory
