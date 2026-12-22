module

public import PaperLib.ModelTheory.Interpretation.ParameterLiftTransitivity
public import TauCeti.ModelTheory.Algebra.Group.Basic

/-!
# Injective First-Order Interpretability and Isomorphism Invariance

This module develops injective first-order interpretability between model-theoretic structures and
its invariance under first-order, ring, and group isomorphisms:
1. Injective first-order interpretability predicates
   (`FirstOrder.Language.IsInjectiveInterpretableIn`,
   `FirstOrder.Language.InjectiveEmptyInterpretable`,
   `FirstOrder.Language.InjectiveInterpretable`), reflexivity, parameter monotonicity, forgetful
   bridges to ordinary interpretability, and closure under parameter-free and parameterized
   composition of interpretations.
2. Pushforward of formulas with parameters (`FirstOrder.Language.mapWithConstantsFormula`), source
   and target isomorphism transport of interpretations
   (`FirstOrder.Language.Interpretation.mapSourceEquiv`,
   `FirstOrder.Language.Interpretation.mapTargetEquiv`), and isomorphism invariance of
   `EmptyInterpretable`, `Interpretable`, `InjectiveEmptyInterpretable`, and
   `InjectiveInterpretable`.
3. Canonical first-order equivalence `MulEquiv.groupLanguageEquiv` for `FirstOrder.Language.group`,
   isomorphism transfer for rings and groups (`FirstOrder.Ring.injectiveEmptyInterpretable_congr`,
   `FirstOrder.Ring.interpretable_congr`, `FirstOrder.Ring.interpretable_group_congr`,
   `FirstOrder.Ring.injectiveInterpretable_group_congr`), and positive and negative non-vacuity
   witnesses on nontrivial ring structures (`ℤ` and `ZMod 2`).

## Main declarations

- `FirstOrder.Language.IsInjectiveInterpretableIn`,
  `FirstOrder.Language.InjectiveEmptyInterpretable`,
  `FirstOrder.Language.InjectiveInterpretable`: injective first-order interpretability over a
  parameter set, without parameters, and with parameters.
- `FirstOrder.Language.mapWithConstantsFormula`,
  `FirstOrder.Language.Interpretation.mapSourceEquiv`,
  `FirstOrder.Language.Interpretation.mapTargetEquiv`: parameter pushforward of formulas and
  isomorphism transport of interpretations on source and target structures.
- `FirstOrder.Language.EmptyInterpretable.congr`,
  `FirstOrder.Language.Interpretable.congr`,
  `FirstOrder.Language.InjectiveEmptyInterpretable.congr`,
  `FirstOrder.Language.InjectiveInterpretable.congr`: isomorphism invariance of first-order
  interpretability predicates.
- `FirstOrder.Ring.injectiveEmptyInterpretable_congr`,
  `FirstOrder.Ring.interpretable_congr`,
  `FirstOrder.Ring.interpretable_group_congr`,
  `FirstOrder.Ring.injectiveInterpretable_group_congr`: ring and group isomorphism invariance.
-/

@[expose] public section

section InjectivePredicates

/- Allow languages and structure carriers to inhabit independent universes. -/
universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ w₂ w₃

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

section DefinitionsAndMonotonicity

variable {L₁ : Language.{u₁, v₁}} {N : Type w₁} [L₁.Structure N]
variable {L₂ : Language.{u₂, v₂}} {M : Type w₂} [L₂.Structure M]

/-- The coordinate map `I.coord` of a first-order interpretation `I` is injective if and only if
`I.equivFormula` defines equality of underlying tuples on the interpreted domain. -/
theorem Interpretation.injective_coord_iff_equivFormula_eq {A : Set M}
    (I : Interpretation L₁ N L₂ M A) :
    Function.Injective I.coord ↔
      ∀ x y : {v : Fin I.dim → M // I.domainFormula.Realize v},
        I.equivFormula.Realize (Sum.elim x.val y.val) ↔ x.val = y.val := by
  refine ⟨fun hinj x y ↦ ?_, fun heq x y hxy ↦ ?_⟩
  · rw [I.realize_equivFormula_iff]
    exact ⟨fun h ↦ congrArg Subtype.val (hinj h), fun h ↦ congrArg I.coord (Subtype.ext h)⟩
  · exact Subtype.ext ((heq x y).mp ((I.realize_equivFormula_iff x y).mpr hxy))

variable (L₁ N L₂ M) in
/-- An `L₁`-structure `N` is *injectively interpretable in `(L₂, M)` over `A : Set M`* if there
exists a first-order interpretation `I : Interpretation L₁ N L₂ M A` whose coordinate map `I.coord`
is injective. -/
def IsInjectiveInterpretableIn (A : Set M) : Prop :=
  ∃ I : Interpretation L₁ N L₂ M A, Function.Injective I.coord

variable (L₁ N L₂ M) in
/-- Definitional characterization of `IsInjectiveInterpretableIn`. -/
@[simp, grind =]
lemma isInjectiveInterpretableIn_iff (A : Set M) :
    IsInjectiveInterpretableIn L₁ N L₂ M A ↔
      ∃ I : Interpretation L₁ N L₂ M A, Function.Injective I.coord := Iff.rfl

variable (L₁ N L₂ M) in
/-- An `L₁`-structure `N` is *injectively $\emptyset$-interpretable* in an `L₂`-structure `M` if
there exists a parameter-free interpretation `I : Interpretation L₁ N L₂ M ∅` with injective
coordinate map `I.coord`. -/
def InjectiveEmptyInterpretable : Prop :=
  ∃ I : Interpretation L₁ N L₂ M (∅ : Set M), Function.Injective I.coord

variable (L₁ N L₂ M) in
/-- Definitional characterization of `InjectiveEmptyInterpretable`. -/
@[simp, grind =]
lemma injectiveEmptyInterpretable_iff :
    InjectiveEmptyInterpretable L₁ N L₂ M ↔
      ∃ I : Interpretation L₁ N L₂ M (∅ : Set M), Function.Injective I.coord := Iff.rfl

variable (L₁ N L₂ M) in
/-- Injective $\emptyset$-interpretability is equivalent to `IsInjectiveInterpretableIn` over
`∅ : Set M`. -/
lemma injectiveEmptyInterpretable_iff_isInjectiveInterpretableIn :
    InjectiveEmptyInterpretable L₁ N L₂ M ↔
      IsInjectiveInterpretableIn L₁ N L₂ M (∅ : Set M) := Iff.rfl

variable (L₁ N L₂ M) in
/-- An `L₁`-structure `N` is *injectively interpretable* (with parameters) in an `L₂`-structure `M`
if there exist a parameter set `A : Set M` and an interpretation `I : Interpretation L₁ N L₂ M A`
with injective coordinate map `I.coord`. -/
def InjectiveInterpretable : Prop :=
  ∃ (A : Set M) (I : Interpretation L₁ N L₂ M A), Function.Injective I.coord

variable (L₁ N L₂ M) in
/-- Definitional characterization of `InjectiveInterpretable`. -/
@[simp, grind =]
lemma injectiveInterpretable_iff :
    InjectiveInterpretable L₁ N L₂ M ↔
      ∃ (A : Set M) (I : Interpretation L₁ N L₂ M A), Function.Injective I.coord := Iff.rfl

variable (L₁ N L₂ M) in
/-- Injective interpretability with parameters is equivalent to the existence of a parameter set
`A : Set M` satisfying `IsInjectiveInterpretableIn L₁ N L₂ M A`. -/
lemma injectiveInterpretable_iff_exists_isInjectiveInterpretableIn :
    InjectiveInterpretable L₁ N L₂ M ↔
      ∃ A : Set M, IsInjectiveInterpretableIn L₁ N L₂ M A := Iff.rfl

/-- Injective interpretability over `A` implies interpretability over `A`. -/
theorem IsInjectiveInterpretableIn.isInterpretableIn {A : Set M}
    (h : IsInjectiveInterpretableIn L₁ N L₂ M A) : IsInterpretableIn L₁ N L₂ M A :=
  let ⟨I, _⟩ := h; ⟨I⟩

/-- Injective $\emptyset$-interpretability implies $\emptyset$-interpretability. -/
theorem InjectiveEmptyInterpretable.emptyInterpretable
    (h : InjectiveEmptyInterpretable L₁ N L₂ M) : EmptyInterpretable L₁ N L₂ M :=
  let ⟨I, _⟩ := h; ⟨I⟩

/-- Injective interpretability with parameters implies interpretability with parameters. -/
theorem InjectiveInterpretable.interpretable
    (h : InjectiveInterpretable L₁ N L₂ M) : Interpretable L₁ N L₂ M :=
  let ⟨A, I, _⟩ := h; ⟨A, ⟨I⟩⟩

/-- Injective interpretability is monotone in the parameter set `A₁ ⊆ A₂`. -/
theorem IsInjectiveInterpretableIn.mono {A₁ A₂ : Set M}
    (hI : IsInjectiveInterpretableIn L₁ N L₂ M A₁) (h : A₁ ⊆ A₂) :
    IsInjectiveInterpretableIn L₁ N L₂ M A₂ := by
  obtain ⟨I, hinj⟩ := hI
  exact ⟨I.mono h, fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj (hinj hxy))⟩

/-- Every injectively $\emptyset$-interpretable structure is injectively interpretable over any
parameter set `A`. -/
theorem IsInjectiveInterpretableIn.of_injectiveEmptyInterpretable
    (h : InjectiveEmptyInterpretable L₁ N L₂ M) (A : Set M) :
    IsInjectiveInterpretableIn L₁ N L₂ M A :=
  IsInjectiveInterpretableIn.mono h (Set.empty_subset A)

/-- Injective interpretability over a set `A` implies injective interpretability with
parameters. -/
theorem InjectiveInterpretable.of_isInjectiveInterpretableIn {A : Set M}
    (h : IsInjectiveInterpretableIn L₁ N L₂ M A) : InjectiveInterpretable L₁ N L₂ M :=
  ⟨A, h⟩

/-- Every injectively $\emptyset$-interpretable structure is injectively interpretable with
parameters. -/
theorem InjectiveInterpretable.of_injectiveEmptyInterpretable
    (h : InjectiveEmptyInterpretable L₁ N L₂ M) : InjectiveInterpretable L₁ N L₂ M :=
  ⟨∅, h⟩

end DefinitionsAndMonotonicity

section Reflexivity

variable {L₂ : Language.{u₂, v₂}} {M : Type w₂} [L₂.Structure M]

/-- The coordinate map of `Interpretation.refl L₂ M A` is injective. -/
theorem Interpretation.injective_refl_coord (A : Set M) :
    Function.Injective (Interpretation.refl L₂ M A).coord := by
  intro x y h
  apply Subtype.ext
  funext i
  cases i with
  | mk val isLt =>
    have hval : val = 0 := Nat.lt_one_iff.mp isLt
    subst hval
    exact h

/-- The coordinate map of `Interpretation.id L₂ M` is injective. -/
theorem Interpretation.injective_id_coord :
    Function.Injective (Interpretation.id L₂ M).coord :=
  Interpretation.injective_refl_coord (∅ : Set M)

variable (L₂ M) in
/-- Every structure is injectively interpretable in itself over any parameter set `A`. -/
theorem IsInjectiveInterpretableIn.refl (A : Set M) :
    IsInjectiveInterpretableIn L₂ M L₂ M A :=
  ⟨Interpretation.refl L₂ M A, Interpretation.injective_refl_coord A⟩

variable (L₂ M) in
/-- Every structure is injectively $\emptyset$-interpretable in itself. -/
theorem InjectiveEmptyInterpretable.refl :
    InjectiveEmptyInterpretable L₂ M L₂ M :=
  ⟨Interpretation.id L₂ M, Interpretation.injective_id_coord⟩

variable (L₂ M) in
/-- Every structure is injectively interpretable with parameters in itself. -/
theorem InjectiveInterpretable.refl :
    InjectiveInterpretable L₂ M L₂ M :=
  ⟨∅, Interpretation.id L₂ M, Interpretation.injective_id_coord⟩

end Reflexivity

section Composition

variable {L₁ : Language.{u₁, v₁}} {N : Type w₁} [L₁.Structure N]
variable {L₂ : Language.{u₂, v₂}} {M : Type w₂} [L₂.Structure M]
variable {L₃ : Language.{u₃, v₃}} {P : Type w₃} [L₃.Structure P]

/-- Composing a parameter-free injective interpretation with any injective interpretation preserves
injectivity of the coordinate map. -/
theorem Interpretation.injective_compEmpty_coord {A₂ : Set P}
    (I₁ : Interpretation L₁ N L₂ M (∅ : Set M)) (I₂ : Interpretation L₂ M L₃ P A₂)
    (h₁ : Function.Injective I₁.coord) (h₂ : Function.Injective I₂.coord) :
    Function.Injective (I₁.compEmpty I₂).coord := by
  intro x y hxy
  have hblock := congrArg Subtype.val (h₁ hxy)
  apply Subtype.ext
  funext idx
  obtain ⟨⟨r, s⟩, rfl⟩ := finProdFinEquiv.surjective idx
  exact congrFun (congrArg Subtype.val (h₂ (congrFun hblock r))) s

/-- Composing two parameterized injective interpretations preserves injectivity of the coordinate
map. -/
theorem Interpretation.injective_comp_coord {A₁ : Set M} {A₂ : Set P}
    (I₁ : Interpretation L₁ N L₂ M A₁) (I₂ : Interpretation L₂ M L₃ P A₂)
    (h₁ : Function.Injective I₁.coord) (h₂ : Function.Injective I₂.coord) :
    Function.Injective (I₁.comp I₂).coord :=
  Interpretation.injective_compEmpty_coord
    I₁.toEmptyOnWithConstants (I₂.liftParams A₁)
    (fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj (h₁ hxy)))
    (fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj (h₂ hxy)))

/-- Left-composing injective interpretability over `A₂` with injective $\emptyset$-interpretability
preserves injective interpretability over `A₂`. -/
theorem IsInjectiveInterpretableIn.of_injectiveEmptyInterpretable_left {A₂ : Set P}
    (h₁ : InjectiveEmptyInterpretable L₁ N L₂ M)
    (h₂ : IsInjectiveInterpretableIn L₂ M L₃ P A₂) :
    IsInjectiveInterpretableIn L₁ N L₃ P A₂ :=
  let ⟨I₁, hI₁⟩ := h₁; let ⟨I₂, hI₂⟩ := h₂
  ⟨I₁.compEmpty I₂, Interpretation.injective_compEmpty_coord I₁ I₂ hI₁ hI₂⟩

/-- Transitivity of injective parameter-free interpretability (`InjectiveEmptyInterpretable`). -/
theorem InjectiveEmptyInterpretable.trans
    (h₁ : InjectiveEmptyInterpretable L₁ N L₂ M)
    (h₂ : InjectiveEmptyInterpretable L₂ M L₃ P) :
    InjectiveEmptyInterpretable L₁ N L₃ P :=
  IsInjectiveInterpretableIn.of_injectiveEmptyInterpretable_left h₁ h₂

/-- Left-composing injective parameterized interpretability with injective
$\emptyset$-interpretability yields injective parameterized interpretability. -/
theorem InjectiveInterpretable.of_injectiveEmptyInterpretable_left
    (h₁ : InjectiveEmptyInterpretable L₁ N L₂ M)
    (h₂ : InjectiveInterpretable L₂ M L₃ P) :
    InjectiveInterpretable L₁ N L₃ P :=
  let ⟨A₂, hI₂⟩ := h₂
  ⟨A₂, IsInjectiveInterpretableIn.of_injectiveEmptyInterpretable_left h₁ hI₂⟩

/-- Composing two parameterized injective interpretations over `A₁` and `A₂` yields injective
interpretability over `Set.univ`. -/
theorem IsInjectiveInterpretableIn.comp_univ {A₁ : Set M} {A₂ : Set P}
    (h₁ : IsInjectiveInterpretableIn L₁ N L₂ M A₁)
    (h₂ : IsInjectiveInterpretableIn L₂ M L₃ P A₂) :
    IsInjectiveInterpretableIn L₁ N L₃ P (Set.univ : Set P) :=
  let ⟨I₁, hI₁⟩ := h₁; let ⟨I₂, hI₂⟩ := h₂
  ⟨I₁.comp I₂, Interpretation.injective_comp_coord I₁ I₂ hI₁ hI₂⟩

/-- Transitivity of injective interpretability with parameters (`InjectiveInterpretable`). -/
theorem InjectiveInterpretable.trans
    (h₁ : InjectiveInterpretable L₁ N L₂ M)
    (h₂ : InjectiveInterpretable L₂ M L₃ P) :
    InjectiveInterpretable L₁ N L₃ P :=
  let ⟨_, hI₁⟩ := h₁; let ⟨_, hI₂⟩ := h₂
  ⟨Set.univ, IsInjectiveInterpretableIn.comp_univ hI₁ hI₂⟩

end Composition

end FirstOrder.Language

end InjectivePredicates

section EquivTransfer

/- Allow source and target languages and structure carriers to inhabit independent universes. -/
universe u₁ v₁ u₂ v₂ w₁ w₁' w₂ w₂'

open FirstOrder FirstOrder.Language

namespace FirstOrder.Language

section MapWithConstantsFormula

variable {L₂ : Language.{u₂, v₂}} {M₁ : Type w₂} {M₂ : Type w₂'}

/-- Pushes a formula with parameters `ψ : L₂[[A₁]].Formula β` forward along a parameter map
`f : A₁ → A₂`. -/
def mapWithConstantsFormula {A₁ : Set M₁} {A₂ : Set M₂}
    (f : A₁ → A₂) {β : Type*} (ψ : L₂[[A₁]].Formula β) : L₂[[A₂]].Formula β :=
  BoundedFormula.constantsVarsEquiv.symm
    (Formula.relabel (Sum.map f id) (BoundedFormula.constantsVarsEquiv ψ))

/-- Definitional characterization of `mapWithConstantsFormula`. -/
lemma mapWithConstantsFormula_def {A₁ : Set M₁} {A₂ : Set M₂}
    (f : A₁ → A₂) {β : Type*} (ψ : L₂[[A₁]].Formula β) :
    mapWithConstantsFormula f ψ =
      BoundedFormula.constantsVarsEquiv.symm
        (Formula.relabel (Sum.map f id) (BoundedFormula.constantsVarsEquiv ψ)) := rfl

variable [L₂.Structure M₁] [L₂.Structure M₂]

/-- Realization of `mapWithConstantsFormula f ψ` along a first-order isomorphism `e : M₁ ≃[L₂] M₂`
compatible with `f`. -/
@[simp, grind =]
theorem realize_mapWithConstantsFormula_comp {A₁ : Set M₁} {A₂ : Set M₂}
    (e : M₁ ≃[L₂] M₂) (f : A₁ → A₂) (hf : ∀ a : A₁, (f a : M₂) = e (a : M₁))
    {β : Type*} (ψ : L₂[[A₁]].Formula β) (v : β → M₁) :
    (mapWithConstantsFormula f ψ).Realize (e ∘ v) ↔ ψ.Realize v := by
  rw [mapWithConstantsFormula_def, Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv,
    _root_.Equiv.apply_symm_apply, ← Formula.Realize, Formula.realize_relabel]
  have hfun : Sum.elim (fun a : A₂ ↦ (L₂.con a : M₂)) (e ∘ v) ∘ Sum.map f id =
      ⇑e ∘ Sum.elim (fun a : A₁ ↦ (L₂.con a : M₁)) v := by
    ext (a | b)
    · exact hf a
    · rfl
  rw [hfun, StrongHomClass.realize_formula e, Formula.Realize,
    BoundedFormula.realize_constantsVarsEquiv, Formula.Realize]

/-- Realization of `mapWithConstantsFormula f ψ` on `M₂` pulls back via `e.symm`. -/
theorem realize_mapWithConstantsFormula_iff_symm {A₁ : Set M₁} {A₂ : Set M₂}
    (e : M₁ ≃[L₂] M₂) (f : A₁ → A₂) (hf : ∀ a : A₁, (f a : M₂) = e (a : M₁))
    {β : Type*} (ψ : L₂[[A₁]].Formula β) (w : β → M₂) :
    (mapWithConstantsFormula f ψ).Realize w ↔ ψ.Realize (e.symm ∘ w) := by
  have hw : w = e ∘ (e.symm ∘ w) := funext fun b ↦ (e.apply_symm_apply (w b)).symm
  conv_lhs => rw [hw]
  exact realize_mapWithConstantsFormula_comp e f hf ψ (e.symm ∘ w)

end MapWithConstantsFormula

section MapSourceEquiv

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
variable {N₁ : Type w₁} {N₂ : Type w₁'} {M₁ : Type w₂}
variable [L₁.Structure N₁] [L₁.Structure N₂] [L₂.Structure M₁]

/-- Transports the interpreted source structure of `I : Interpretation L₁ N₁ L₂ M₁ A` along a
first-order isomorphism `e : N₁ ≃[L₁] N₂`. -/
def Interpretation.mapSourceEquiv {A : Set M₁}
    (I : Interpretation L₁ N₁ L₂ M₁ A) (e : N₁ ≃[L₁] N₂) :
    Interpretation L₁ N₂ L₂ M₁ A where
  dim := I.dim
  domainFormula := I.domainFormula
  equivFormula := I.equivFormula
  coord x := e (I.coord x)
  surjective_coord := e.surjective.comp I.surjective_coord
  realize_equivFormula_iff x y :=
    (I.realize_equivFormula_iff x y).trans e.injective.eq_iff.symm
  translateFormula := I.translateFormula
  realize_translateFormula_iff φ x y := by
    refine (I.realize_translateFormula_iff φ x y).trans ?_
    refine (StrongHomClass.realize_formula e φ
      (v := Sum.elim (fun i ↦ I.coord (x i)) (fun j ↦ I.coord (y j)))).symm.trans ?_
    exact iff_of_eq (congrArg φ.Realize (by ext (i | j) <;> rfl))

/-- Definitional characterization of `Interpretation.mapSourceEquiv`. -/
lemma Interpretation.mapSourceEquiv_def {A : Set M₁}
    (I : Interpretation L₁ N₁ L₂ M₁ A) (e : N₁ ≃[L₁] N₂) :
    I.mapSourceEquiv e =
      { dim := I.dim, domainFormula := I.domainFormula, equivFormula := I.equivFormula,
        coord := fun x ↦ e (I.coord x), surjective_coord := e.surjective.comp I.surjective_coord,
        realize_equivFormula_iff := (I.mapSourceEquiv e).realize_equivFormula_iff,
        translateFormula := I.translateFormula,
        realize_translateFormula_iff := (I.mapSourceEquiv e).realize_translateFormula_iff } := rfl

/-- Source isomorphism transport preserves the interpretation dimension. -/
@[simp, grind =]
lemma Interpretation.mapSourceEquiv_dim {A : Set M₁}
    (I : Interpretation L₁ N₁ L₂ M₁ A) (e : N₁ ≃[L₁] N₂) :
    (I.mapSourceEquiv e).dim = I.dim := rfl

/-- Source isomorphism transport preserves the domain formula. -/
@[simp, grind =]
lemma Interpretation.mapSourceEquiv_domainFormula {A : Set M₁}
    (I : Interpretation L₁ N₁ L₂ M₁ A) (e : N₁ ≃[L₁] N₂) :
    (I.mapSourceEquiv e).domainFormula = I.domainFormula := rfl

/-- Source isomorphism transport preserves the equivalence formula. -/
@[simp, grind =]
lemma Interpretation.mapSourceEquiv_equivFormula {A : Set M₁}
    (I : Interpretation L₁ N₁ L₂ M₁ A) (e : N₁ ≃[L₁] N₂) :
    (I.mapSourceEquiv e).equivFormula = I.equivFormula := rfl

/-- Source isomorphism transport post-composes `coord` with `e`. -/
@[simp, grind =]
lemma Interpretation.mapSourceEquiv_coord {A : Set M₁}
    (I : Interpretation L₁ N₁ L₂ M₁ A) (e : N₁ ≃[L₁] N₂)
    (x : {v : Fin I.dim → M₁ // I.domainFormula.Realize v}) :
    (I.mapSourceEquiv e).coord x = e (I.coord x) := rfl

/-- Source isomorphism transport preserves formula translation. -/
@[simp, grind =]
lemma Interpretation.mapSourceEquiv_translateFormula {A : Set M₁}
    (I : Interpretation L₁ N₁ L₂ M₁ A) (e : N₁ ≃[L₁] N₂)
    {m k : ℕ} (φ : L₁.Formula (Fin m ⊕ Fin k)) :
    (I.mapSourceEquiv e).translateFormula φ = I.translateFormula φ := rfl

/-- Source isomorphism transport preserves injectivity of `coord`. -/
theorem Interpretation.injective_mapSourceEquiv_coord {A : Set M₁}
    (I : Interpretation L₁ N₁ L₂ M₁ A) (e : N₁ ≃[L₁] N₂)
    (h : Function.Injective I.coord) :
    Function.Injective (I.mapSourceEquiv e).coord :=
  e.injective.comp h

end MapSourceEquiv

section MapTargetEquiv

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
variable {N₁ : Type w₁} {M₁ : Type w₂} {M₂ : Type w₂'}
variable [L₁.Structure N₁] [L₂.Structure M₁] [L₂.Structure M₂]

/-- Transports the ambient target structure of `I : Interpretation L₁ N₁ L₂ M₁ A₁` along a
first-order isomorphism `e : M₁ ≃[L₂] M₂` and a compatible parameter map `f : A₁ → A₂`. -/
def Interpretation.mapTargetEquiv {A₁ : Set M₁} {A₂ : Set M₂}
    (I : Interpretation L₁ N₁ L₂ M₁ A₁) (e : M₁ ≃[L₂] M₂)
    (f : A₁ → A₂) (hf : ∀ a : A₁, (f a : M₂) = e (a : M₁)) :
    Interpretation L₁ N₁ L₂ M₂ A₂ where
  dim := I.dim
  domainFormula := mapWithConstantsFormula f I.domainFormula
  equivFormula := mapWithConstantsFormula f I.equivFormula
  coord w := I.coord ⟨e.symm ∘ w.val,
    (realize_mapWithConstantsFormula_iff_symm e f hf I.domainFormula w.val).mp w.property⟩
  surjective_coord z := by
    obtain ⟨u, hu⟩ := I.surjective_coord z
    have hdom : (mapWithConstantsFormula f I.domainFormula).Realize (e ∘ u.val) :=
      (realize_mapWithConstantsFormula_comp e f hf I.domainFormula u.val).mpr u.property
    refine ⟨⟨e ∘ u.val, hdom⟩, ?_⟩
    have hcomp : e.symm ∘ (e ∘ u.val) = u.val := funext fun i ↦ e.symm_apply_apply (u.val i)
    exact (congrArg I.coord (Subtype.ext hcomp)).trans hu
  realize_equivFormula_iff x y := by
    rw [realize_mapWithConstantsFormula_iff_symm e f hf I.equivFormula (Sum.elim x.val y.val)]
    have hsum : e.symm ∘ Sum.elim x.val y.val = Sum.elim (e.symm ∘ x.val) (e.symm ∘ y.val) := by
      ext (i | j) <;> rfl
    rw [hsum]
    exact I.realize_equivFormula_iff
      ⟨e.symm ∘ x.val, (realize_mapWithConstantsFormula_iff_symm e f hf I.domainFormula x.val).mp
          x.property⟩
      ⟨e.symm ∘ y.val, (realize_mapWithConstantsFormula_iff_symm e f hf I.domainFormula y.val).mp
          y.property⟩
  translateFormula φ := mapWithConstantsFormula f (I.translateFormula φ)
  realize_translateFormula_iff φ x y := by
    rw [realize_mapWithConstantsFormula_iff_symm e f hf (I.translateFormula φ)]
    have hsum : e.symm ∘ Sum.elim (fun p : Fin _ × Fin I.dim ↦ (x p.1).val p.2)
          (fun q : Fin _ × Fin I.dim ↦ (y q.1).val q.2) =
        Sum.elim (fun p : Fin _ × Fin I.dim ↦ (e.symm ∘ (x p.1).val) p.2)
          (fun q : Fin _ × Fin I.dim ↦ (e.symm ∘ (y q.1).val) q.2) := by
      ext (p | q) <;> rfl
    rw [hsum]
    exact I.realize_translateFormula_iff φ
      (fun i ↦ ⟨e.symm ∘ (x i).val,
        (realize_mapWithConstantsFormula_iff_symm e f hf I.domainFormula (x i).val).mp
            (x i).property⟩)
      (fun j ↦ ⟨e.symm ∘ (y j).val,
        (realize_mapWithConstantsFormula_iff_symm e f hf I.domainFormula (y j).val).mp
            (y j).property⟩)

/-- Definitional characterization of `Interpretation.mapTargetEquiv`. -/
lemma Interpretation.mapTargetEquiv_def {A₁ : Set M₁} {A₂ : Set M₂}
    (I : Interpretation L₁ N₁ L₂ M₁ A₁) (e : M₁ ≃[L₂] M₂)
    (f : A₁ → A₂) (hf : ∀ a : A₁, (f a : M₂) = e (a : M₁)) :
    I.mapTargetEquiv e f hf =
      { dim := I.dim, domainFormula := mapWithConstantsFormula f I.domainFormula,
        equivFormula := mapWithConstantsFormula f I.equivFormula,
        coord := (I.mapTargetEquiv e f hf).coord,
        surjective_coord := (I.mapTargetEquiv e f hf).surjective_coord,
        realize_equivFormula_iff := (I.mapTargetEquiv e f hf).realize_equivFormula_iff,
        translateFormula := fun φ ↦ mapWithConstantsFormula f (I.translateFormula φ),
        realize_translateFormula_iff :=
          (I.mapTargetEquiv e f hf).realize_translateFormula_iff } := rfl

/-- Target isomorphism transport preserves the interpretation dimension. -/
@[simp, grind =]
lemma Interpretation.mapTargetEquiv_dim {A₁ : Set M₁} {A₂ : Set M₂}
    (I : Interpretation L₁ N₁ L₂ M₁ A₁) (e : M₁ ≃[L₂] M₂)
    (f : A₁ → A₂) (hf : ∀ a : A₁, (f a : M₂) = e (a : M₁)) :
    (I.mapTargetEquiv e f hf).dim = I.dim := rfl

/-- Target isomorphism transport pushes forward the domain formula along `f`. -/
@[simp, grind =]
lemma Interpretation.mapTargetEquiv_domainFormula {A₁ : Set M₁} {A₂ : Set M₂}
    (I : Interpretation L₁ N₁ L₂ M₁ A₁) (e : M₁ ≃[L₂] M₂)
    (f : A₁ → A₂) (hf : ∀ a : A₁, (f a : M₂) = e (a : M₁)) :
    (I.mapTargetEquiv e f hf).domainFormula = mapWithConstantsFormula f I.domainFormula := rfl

/-- Target isomorphism transport pushes forward the equivalence formula along `f`. -/
@[simp, grind =]
lemma Interpretation.mapTargetEquiv_equivFormula {A₁ : Set M₁} {A₂ : Set M₂}
    (I : Interpretation L₁ N₁ L₂ M₁ A₁) (e : M₁ ≃[L₂] M₂)
    (f : A₁ → A₂) (hf : ∀ a : A₁, (f a : M₂) = e (a : M₁)) :
    (I.mapTargetEquiv e f hf).equivFormula = mapWithConstantsFormula f I.equivFormula := rfl

/-- Target isomorphism transport pre-composes `coord` with `e.symm`. -/
@[simp, grind =]
lemma Interpretation.mapTargetEquiv_coord {A₁ : Set M₁} {A₂ : Set M₂}
    (I : Interpretation L₁ N₁ L₂ M₁ A₁) (e : M₁ ≃[L₂] M₂)
    (f : A₁ → A₂) (hf : ∀ a : A₁, (f a : M₂) = e (a : M₁))
    (w : {v : Fin I.dim → M₂ // (mapWithConstantsFormula f I.domainFormula).Realize v}) :
    (I.mapTargetEquiv e f hf).coord w =
      I.coord ⟨e.symm ∘ w.val,
        (realize_mapWithConstantsFormula_iff_symm e f hf I.domainFormula w.val).mp w.property⟩ :=
            rfl

/-- Target isomorphism transport pushes forward translated formulas along `f`. -/
@[simp, grind =]
lemma Interpretation.mapTargetEquiv_translateFormula {A₁ : Set M₁} {A₂ : Set M₂}
    (I : Interpretation L₁ N₁ L₂ M₁ A₁) (e : M₁ ≃[L₂] M₂)
    (f : A₁ → A₂) (hf : ∀ a : A₁, (f a : M₂) = e (a : M₁))
    {m k : ℕ} (φ : L₁.Formula (Fin m ⊕ Fin k)) :
    (I.mapTargetEquiv e f hf).translateFormula φ =
      mapWithConstantsFormula f (I.translateFormula φ) := rfl

/-- Target isomorphism transport preserves injectivity of `coord`. -/
theorem Interpretation.injective_mapTargetEquiv_coord {A₁ : Set M₁} {A₂ : Set M₂}
    (I : Interpretation L₁ N₁ L₂ M₁ A₁) (e : M₁ ≃[L₂] M₂)
    (f : A₁ → A₂) (hf : ∀ a : A₁, (f a : M₂) = e (a : M₁))
    (h : Function.Injective I.coord) :
    Function.Injective (I.mapTargetEquiv e f hf).coord := by
  intro x y hxy
  have hsub := congrArg Subtype.val (h hxy)
  apply Subtype.ext
  funext i
  exact e.symm.injective (congrFun hsub i)

end MapTargetEquiv

section InterpretabilityCongr

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
variable {N₁ : Type w₁} {N₂ : Type w₁'} {M₁ : Type w₂} {M₂ : Type w₂'}
variable [L₁.Structure N₁] [L₁.Structure N₂] [L₂.Structure M₁] [L₂.Structure M₂]

/-- Isomorphism invariance of parameter-free interpretability (`EmptyInterpretable`). -/
theorem EmptyInterpretable.congr (e₁ : N₁ ≃[L₁] N₂) (e₂ : M₁ ≃[L₂] M₂) :
    EmptyInterpretable L₁ N₁ L₂ M₁ ↔ EmptyInterpretable L₁ N₂ L₂ M₂ :=
  ⟨fun ⟨I⟩ ↦ ⟨(I.mapSourceEquiv e₁).mapTargetEquiv e₂ (fun a ↦ a.property.elim)
      (fun a ↦ a.property.elim)⟩,
   fun ⟨I⟩ ↦ ⟨(I.mapSourceEquiv e₁.symm).mapTargetEquiv e₂.symm
     (fun a ↦ a.property.elim) (fun a ↦ a.property.elim)⟩⟩

/-- Isomorphism invariance of parameterized interpretability (`Interpretable`). -/
theorem Interpretable.congr (e₁ : N₁ ≃[L₁] N₂) (e₂ : M₁ ≃[L₂] M₂) :
    Interpretable L₁ N₁ L₂ M₁ ↔ Interpretable L₁ N₂ L₂ M₂ :=
  ⟨fun ⟨A, ⟨I⟩⟩ ↦ ⟨e₂ '' A, ⟨(I.mapSourceEquiv e₁).mapTargetEquiv e₂
      (fun a ↦ ⟨e₂ a.val, a.val, a.property, rfl⟩) (fun _ ↦ rfl)⟩⟩,
   fun ⟨A, ⟨I⟩⟩ ↦ ⟨e₂.symm '' A, ⟨(I.mapSourceEquiv e₁.symm).mapTargetEquiv e₂.symm
      (fun a ↦ ⟨e₂.symm a.val, a.val, a.property, rfl⟩) (fun _ ↦ rfl)⟩⟩⟩

/-- Isomorphism invariance of injective parameter-free interpretability
(`InjectiveEmptyInterpretable`). -/
theorem InjectiveEmptyInterpretable.congr (e₁ : N₁ ≃[L₁] N₂) (e₂ : M₁ ≃[L₂] M₂) :
    InjectiveEmptyInterpretable L₁ N₁ L₂ M₁ ↔ InjectiveEmptyInterpretable L₁ N₂ L₂ M₂ :=
  ⟨fun ⟨I, hI⟩ ↦ ⟨(I.mapSourceEquiv e₁).mapTargetEquiv e₂ (fun a ↦ a.property.elim)
      (fun a ↦ a.property.elim),
      (I.mapSourceEquiv e₁).injective_mapTargetEquiv_coord e₂ _ _
        (I.injective_mapSourceEquiv_coord e₁ hI)⟩,
   fun ⟨I, hI⟩ ↦ ⟨(I.mapSourceEquiv e₁.symm).mapTargetEquiv e₂.symm
      (fun a ↦ a.property.elim) (fun a ↦ a.property.elim),
      (I.mapSourceEquiv e₁.symm).injective_mapTargetEquiv_coord e₂.symm _ _
        (I.injective_mapSourceEquiv_coord e₁.symm hI)⟩⟩

/-- Isomorphism invariance of injective parameterized interpretability
(`InjectiveInterpretable`). -/
theorem InjectiveInterpretable.congr (e₁ : N₁ ≃[L₁] N₂) (e₂ : M₁ ≃[L₂] M₂) :
    InjectiveInterpretable L₁ N₁ L₂ M₁ ↔ InjectiveInterpretable L₁ N₂ L₂ M₂ :=
  ⟨fun ⟨A, I, hI⟩ ↦ ⟨e₂ '' A, (I.mapSourceEquiv e₁).mapTargetEquiv e₂
      (fun a ↦ ⟨e₂ a.val, a.val, a.property, rfl⟩) (fun _ ↦ rfl),
      (I.mapSourceEquiv e₁).injective_mapTargetEquiv_coord e₂ _ _
        (I.injective_mapSourceEquiv_coord e₁ hI)⟩,
   fun ⟨A, I, hI⟩ ↦ ⟨e₂.symm '' A, (I.mapSourceEquiv e₁.symm).mapTargetEquiv e₂.symm
      (fun a ↦ ⟨e₂.symm a.val, a.val, a.property, rfl⟩) (fun _ ↦ rfl),
      (I.mapSourceEquiv e₁.symm).injective_mapTargetEquiv_coord e₂.symm _ _
        (I.injective_mapSourceEquiv_coord e₁.symm hI)⟩⟩

end InterpretabilityCongr

end FirstOrder.Language

end EquivTransfer

section RingAndGroupInterpretabilityTransfer

/- Allow non-associative rings and groups to inhabit independent universes. -/
universe w₁ w₁' w₂ w₂'

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing TauCeti.Group.structureOfGroup

/-- Ring-isomorphism invariance of injective parameter-free interpretability of non-associative
rings in `Language.ring`. -/
theorem FirstOrder.Ring.injectiveEmptyInterpretable_congr
    {R₁ : Type w₁} {R₂ : Type w₁'} {S₁ : Type w₂} {S₂ : Type w₂'}
    [NonAssocRing R₁] [NonAssocRing R₂] [NonAssocRing S₁] [NonAssocRing S₂]
    (e₁ : R₁ ≃+* R₂) (e₂ : S₁ ≃+* S₂) :
    InjectiveEmptyInterpretable Language.ring R₁ Language.ring S₁ ↔
      InjectiveEmptyInterpretable Language.ring R₂ Language.ring S₂ :=
  InjectiveEmptyInterpretable.congr
    (FirstOrder.Ring.languageEquivEquivRingEquiv.symm e₁)
    (FirstOrder.Ring.languageEquivEquivRingEquiv.symm e₂)

/-- Ring-isomorphism invariance of parameterized interpretability of non-associative rings in
`Language.ring`. -/
theorem FirstOrder.Ring.interpretable_congr
    {R₁ : Type w₁} {R₂ : Type w₁'} {S₁ : Type w₂} {S₂ : Type w₂'}
    [NonAssocRing R₁] [NonAssocRing R₂] [NonAssocRing S₁] [NonAssocRing S₂]
    (e₁ : R₁ ≃+* R₂) (e₂ : S₁ ≃+* S₂) :
    Interpretable Language.ring R₁ Language.ring S₁ ↔
      Interpretable Language.ring R₂ Language.ring S₂ :=
  Interpretable.congr
    (FirstOrder.Ring.languageEquivEquivRingEquiv.symm e₁)
    (FirstOrder.Ring.languageEquivEquivRingEquiv.symm e₂)

/-- Ring-and-group-isomorphism invariance of parameterized interpretability of a non-associative
ring in a group. -/
theorem FirstOrder.Ring.interpretable_group_congr
    {R₁ : Type w₁} {R₂ : Type w₁'} {G₁ : Type w₂} {G₂ : Type w₂'}
    [NonAssocRing R₁] [NonAssocRing R₂] [Group G₁] [Group G₂]
    (e₁ : R₁ ≃+* R₂) (e₂ : G₁ ≃* G₂) :
    Interpretable Language.ring R₁ Language.group G₁ ↔
      Interpretable Language.ring R₂ Language.group G₂ :=
  Interpretable.congr
    (FirstOrder.Ring.languageEquivEquivRingEquiv.symm e₁)
    (MulEquiv.groupLanguageEquiv e₂)

/-- Ring-and-group-isomorphism invariance of injective parameterized interpretability of a
non-associative ring in a group. -/
theorem FirstOrder.Ring.injectiveInterpretable_group_congr
    {R₁ : Type w₁} {R₂ : Type w₁'} {G₁ : Type w₂} {G₂ : Type w₂'}
    [NonAssocRing R₁] [NonAssocRing R₂] [Group G₁] [Group G₂]
    (e₁ : R₁ ≃+* R₂) (e₂ : G₁ ≃* G₂) :
    InjectiveInterpretable Language.ring R₁ Language.group G₁ ↔
      InjectiveInterpretable Language.ring R₂ Language.group G₂ :=
  InjectiveInterpretable.congr
    (FirstOrder.Ring.languageEquivEquivRingEquiv.symm e₁)
    (MulEquiv.groupLanguageEquiv e₂)

end RingAndGroupInterpretabilityTransfer

section InjectiveWitnesses

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Positive non-vacuity witness for `IsInjectiveInterpretableIn` on nontrivial structures. -/
theorem FirstOrder.Language.exists_nontrivial_isInjectiveInterpretableIn :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.ring.Structure N) (_ : Language.ring.Structure M) (A : Set M),
      IsInjectiveInterpretableIn Language.ring N Language.ring M A :=
  ⟨ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance, ∅,
    IsInjectiveInterpretableIn.refl Language.ring ℤ ∅⟩

/-- Negative non-tautology witness for `IsInjectiveInterpretableIn` on nontrivial structures. -/
theorem FirstOrder.Language.exists_nontrivial_not_isInjectiveInterpretableIn :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.ring.Structure N) (_ : Language.ring.Structure M) (A : Set M),
      ¬ IsInjectiveInterpretableIn Language.ring N Language.ring M A :=
  ⟨ℤ, ZMod 2, inferInstance, ⟨⟨0, 1, by decide⟩⟩, inferInstance, inferInstance, ∅,
    fun h ↦ not_isInterpretableIn_of_finite_of_infinite ∅ h.isInterpretableIn⟩

/-- Positive non-vacuity witness for `InjectiveEmptyInterpretable` on nontrivial structures. -/
theorem FirstOrder.Language.exists_nontrivial_injectiveEmptyInterpretable :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.ring.Structure N) (_ : Language.ring.Structure M),
      InjectiveEmptyInterpretable Language.ring N Language.ring M :=
  ⟨ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    InjectiveEmptyInterpretable.refl Language.ring ℤ⟩

/-- Negative non-tautology witness for `InjectiveEmptyInterpretable` on nontrivial structures. -/
theorem FirstOrder.Language.exists_nontrivial_not_injectiveEmptyInterpretable :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.ring.Structure N) (_ : Language.ring.Structure M),
      ¬ InjectiveEmptyInterpretable Language.ring N Language.ring M :=
  ⟨ℤ, ZMod 2, inferInstance, ⟨⟨0, 1, by decide⟩⟩, inferInstance, inferInstance,
    fun h ↦ not_emptyInterpretable_of_finite_of_infinite h.emptyInterpretable⟩

/-- Positive non-vacuity witness for `InjectiveInterpretable` on nontrivial structures. -/
theorem FirstOrder.Language.exists_nontrivial_injectiveInterpretable :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.ring.Structure N) (_ : Language.ring.Structure M),
      InjectiveInterpretable Language.ring N Language.ring M :=
  ⟨ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    InjectiveInterpretable.refl Language.ring ℤ⟩

/-- Negative non-tautology witness for `InjectiveInterpretable` on nontrivial structures. -/
theorem FirstOrder.Language.exists_nontrivial_not_injectiveInterpretable :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.ring.Structure N) (_ : Language.ring.Structure M),
      ¬ InjectiveInterpretable Language.ring N Language.ring M :=
  ⟨ℤ, ZMod 2, inferInstance, ⟨⟨0, 1, by decide⟩⟩, inferInstance, inferInstance,
    fun h ↦ not_interpretable_of_finite_of_infinite h.interpretable⟩

end InjectiveWitnesses
