module

public import PaperLib.ModelTheory.Interpretation.ParameterizedInterpretation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic

/-!
# Parameter Lifting, Composition, and Transitivity of Interpretations

This module formalizes finite parameter extraction for formulas with constants, reflexivity, target
language-homomorphism pushforward, and parameter monotonicity of first-order interpretations,
parameter-free composition, parameter lifting via chosen coordinate representatives, parameterized
composition, transitivity of interpretability, and finiteness preservation, together with positive
and negative non-vacuity witnesses on nontrivial ring and ordered structures.

## Main declarations
- `FirstOrder.Language.elimConstantsArity`, `FirstOrder.Language.elimConstantsParam`,
  `FirstOrder.Language.elimConstantsFormula`: finite parameter extraction for formulas over
  `L[[A]]`.
- `FirstOrder.Language.Interpretation.refl`, `FirstOrder.Language.Interpretation.id`,
  `FirstOrder.Language.Interpretation.mapTargetLHom`,
  `FirstOrder.Language.Interpretation.mono`: reflexive and identity interpretations, pushforward
  along an expansion language homomorphism, and parameter monotonicity.
- `FirstOrder.Language.Interpretation.compEmpty`,
  `FirstOrder.Language.Interpretation.toEmptyOnWithConstants`,
  `FirstOrder.Language.Interpretation.liftParams`,
  `FirstOrder.Language.Interpretation.comp`: parameter-free left composition, parameter lifting,
  and full parameterized composition of interpretations.
- `FirstOrder.Language.EmptyInterpretable.trans`,
  `FirstOrder.Language.Interpretable.trans`: transitivity of parameter-free and parameterized
  interpretability.
- `FirstOrder.Language.Interpretation.finite_of_finite`: finiteness preservation along
  first-order interpretations.

## References

* J K Truss, *Interpreting the weak monadic second order theory of the ordered rationals*,
  arXiv:2108.09790 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section ConstantElimination
/- Explicit universes `u, v, w` allow the language `L` and carrier `M` to vary independently. -/
universe u v w
open FirstOrder FirstOrder.Language
namespace FirstOrder.Language
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Every formula in `L[[A]].Formula β` is equivalent in `M` to a parameter-free `L`-formula on
`β ⊕ Fin r` evaluated at a finite tuple of parameters `p : Fin r → A`. -/
theorem exists_formula_realize_iff_of_withConstants {A : Set M} {β : Type*}
    (ψ : L[[A]].Formula β) :
    ∃ (r : ℕ) (p : Fin r → A) (ψ₁ : L.Formula (β ⊕ Fin r)),
      ∀ v : β → M, ψ₁.Realize (Sum.elim v (fun s : Fin r ↦ (p s : M))) ↔ ψ.Realize v := by
  classical
  let ψ₀ : L.Formula (A ⊕ β) := BoundedFormula.constantsVarsEquiv ψ
  let P : Finset A := ψ₀.freeVarFinset.biUnion fun | Sum.inl a => {a} | Sum.inr _ => ∅
  let eP : P ≃ Fin P.card := P.equivFin
  let f : ψ₀.freeVarFinset → β ⊕ Fin P.card := fun
    | ⟨Sum.inl a, ha⟩ =>
      Sum.inr (eP ⟨a, Finset.mem_biUnion.mpr ⟨Sum.inl a, ha, Finset.mem_singleton_self a⟩⟩)
    | ⟨Sum.inr b, _⟩ => Sum.inl b
  refine ⟨P.card, fun s ↦ (eP.symm s).val, ψ₀.restrictFreeVar f, fun v ↦ ?_⟩
  refine (BoundedFormula.realize_restrictFreeVar
    (Sum.elim (fun a : A ↦ (L.con a : M)) v) ?_).trans BoundedFormula.realize_constantsVarsEquiv
  rintro ⟨a | b, h⟩ <;> simp [f]

/-- Number of parameters extracted from `ψ : L[[A]].Formula β`. -/
noncomputable def elimConstantsArity {A : Set M} {β : Type*} (ψ : L[[A]].Formula β) : ℕ :=
  (exists_formula_realize_iff_of_withConstants ψ).choose

/-- Definitional unfolding of `elimConstantsArity`. -/
theorem elimConstantsArity_def {A : Set M} {β : Type*} (ψ : L[[A]].Formula β) :
    elimConstantsArity ψ = (exists_formula_realize_iff_of_withConstants ψ).choose := rfl

/-- Finite parameter tuple in `A` extracted from `ψ : L[[A]].Formula β`. -/
noncomputable def elimConstantsParam {A : Set M} {β : Type*} (ψ : L[[A]].Formula β) :
    Fin (elimConstantsArity ψ) → A :=
  (exists_formula_realize_iff_of_withConstants ψ).choose_spec.choose

/-- Definitional unfolding of `elimConstantsParam`. -/
theorem elimConstantsParam_def {A : Set M} {β : Type*} (ψ : L[[A]].Formula β) :
    elimConstantsParam ψ = (exists_formula_realize_iff_of_withConstants ψ).choose_spec.choose :=
  rfl

/-- Parameter-free `L`-formula on `β ⊕ Fin (elimConstantsArity ψ)` equivalent to
`ψ : L[[A]].Formula β`. -/
noncomputable def elimConstantsFormula {A : Set M} {β : Type*} (ψ : L[[A]].Formula β) :
    L.Formula (β ⊕ Fin (elimConstantsArity ψ)) :=
  (exists_formula_realize_iff_of_withConstants ψ).choose_spec.choose_spec.choose

/-- Definitional unfolding of `elimConstantsFormula`. -/
theorem elimConstantsFormula_def {A : Set M} {β : Type*} (ψ : L[[A]].Formula β) :
    elimConstantsFormula ψ =
      (exists_formula_realize_iff_of_withConstants ψ).choose_spec.choose_spec.choose := rfl

/-- `Formula.Realize` of `elimConstantsFormula` with `elimConstantsParam` agrees with
`Formula.Realize` of `ψ`. -/
@[simp, grind =]
theorem realize_elimConstantsFormula_iff {A : Set M} {β : Type*} (ψ : L[[A]].Formula β)
    (v : β → M) :
    (elimConstantsFormula ψ).Realize (Sum.elim v (fun s ↦ (elimConstantsParam ψ s : M))) ↔
      ψ.Realize v :=
  (exists_formula_realize_iff_of_withConstants ψ).choose_spec.choose_spec.choose_spec v

end FirstOrder.Language
end ConstantElimination
section ReflexivityAndMonotonicity
/- Explicit universes `u₁, v₁, u₂, v₂, u₃, v₃, w₁, w₂` allow the languages `L₁, L₂, L₃` and
carriers `M₁, M₂` to vary in independent universe levels. -/
universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ w₂
open FirstOrder FirstOrder.Language
namespace FirstOrder.Language

section ReflAndId
variable {L₁ : Language.{u₁, v₁}} {M₁ : Type w₁} [L₁.Structure M₁]

private lemma refl_realize_translateFormula_iff (A : Set M₁) {m k : ℕ}
    (φ : L₁.Formula (Fin m ⊕ Fin k))
    (x : Fin m → {v : Fin 1 → M₁ // (⊤ : L₁[[A]].Formula (Fin 1)).Realize v})
    (y : Fin k → {v : Fin 1 → M₁ // (⊤ : L₁[[A]].Formula (Fin 1)).Realize v}) :
    (((L₁.lhomWithConstants A).onFormula φ).relabel
      (Sum.map (fun i : Fin m ↦ (i, (0 : Fin 1))) (fun j : Fin k ↦ (j, (0 : Fin 1))))).Realize
      (Sum.elim (fun p : Fin m × Fin 1 ↦ (x p.1).val p.2)
        (fun q : Fin k × Fin 1 ↦ (y q.1).val q.2)) ↔
      φ.Realize (Sum.elim (fun i ↦ (x i).val 0) (fun j ↦ (y j).val 0)) := by
  simp only [Formula.realize_relabel, LHom.realize_onFormula]
  rw [Formula.Realize, iff_iff_eq]; congr 1; ext (i | j) <;> rfl

variable (L₁ M₁) in
/-- Reflexive $1$-dimensional first-order interpretation of `(L₁, M₁)` in itself over any parameter
set `A : Set M₁`. -/
def Interpretation.refl (A : Set M₁) : Interpretation L₁ M₁ L₁ M₁ A where
  dim := 1
  domainFormula := ⊤
  equivFormula := Term.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inr (0 : Fin 1)))
  coord x := x.val 0
  surjective_coord z := ⟨⟨fun _ ↦ z, Formula.realize_top.mpr trivial⟩, rfl⟩
  realize_equivFormula_iff _ _ := by simp [Formula.realize_equal]
  translateFormula φ :=
    ((L₁.lhomWithConstants A).onFormula φ).relabel (Sum.map (fun i ↦ (i, 0)) (fun j ↦ (j, 0)))
  realize_translateFormula_iff φ x y := by exact refl_realize_translateFormula_iff A φ x y

/-- The tuple dimension of `Interpretation.refl` is `1`. -/
@[simp, grind =] lemma Interpretation.refl_dim (A : Set M₁) :
    (Interpretation.refl L₁ M₁ A).dim = 1 := rfl

/-- The domain formula of `Interpretation.refl` is `⊤`. -/
@[simp, grind =] lemma Interpretation.refl_domainFormula (A : Set M₁) :
    (Interpretation.refl L₁ M₁ A).domainFormula = ⊤ := rfl

/-- The equality formula of `Interpretation.refl` equates coordinate `0` of both tuples. -/
@[simp, grind =] lemma Interpretation.refl_equivFormula (A : Set M₁) :
    (Interpretation.refl L₁ M₁ A).equivFormula =
      Term.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inr (0 : Fin 1))) := rfl

/-- The coordinate map of `Interpretation.refl` extracts coordinate `0`. -/
@[simp, grind =] lemma Interpretation.refl_coord (A : Set M₁)
    (x : {v : Fin 1 → M₁ // (⊤ : L₁[[A]].Formula (Fin 1)).Realize v}) :
    (Interpretation.refl L₁ M₁ A).coord x = x.val 0 := rfl

variable (L₁ M₁) in
/-- Parameter-free $1$-dimensional identity interpretation of `(L₁, M₁)` in itself over
`∅ : Set M₁`. -/
def Interpretation.id : Interpretation L₁ M₁ L₁ M₁ (∅ : Set M₁) :=
  Interpretation.refl L₁ M₁ (∅ : Set M₁)

/-- Definitional unfolding of `Interpretation.id` in terms of `Interpretation.refl`. -/
theorem Interpretation.id_def :
    Interpretation.id L₁ M₁ = Interpretation.refl L₁ M₁ (∅ : Set M₁) := rfl

/-- The tuple dimension of `Interpretation.id` is `1`. -/
@[simp, grind =] lemma Interpretation.id_dim : (Interpretation.id L₁ M₁).dim = 1 := rfl

/-- The domain formula of `Interpretation.id` is `⊤`. -/
@[simp, grind =] lemma Interpretation.id_domainFormula :
    (Interpretation.id L₁ M₁).domainFormula = ⊤ := rfl

/-- The equality formula of `Interpretation.id` equates coordinate `0` of both tuples. -/
@[simp, grind =] lemma Interpretation.id_equivFormula :
    (Interpretation.id L₁ M₁).equivFormula =
      Term.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inr (0 : Fin 1))) := rfl

/-- The coordinate map of `Interpretation.id` extracts coordinate `0`. -/
@[simp, grind =] lemma Interpretation.id_coord
    (x : {v : Fin 1 → M₁ // (⊤ : L₁[[(∅ : Set M₁)]].Formula (Fin 1)).Realize v}) :
    (Interpretation.id L₁ M₁).coord x = x.val 0 := rfl

variable (L₁ M₁) in
/-- Every structure is interpretable in itself over any parameter set `A`. -/
theorem IsInterpretableIn.refl (A : Set M₁) : IsInterpretableIn L₁ M₁ L₁ M₁ A :=
  ⟨Interpretation.refl L₁ M₁ A⟩

variable (L₁ M₁) in
/-- Every structure is $\emptyset$-interpretable in itself. -/
theorem EmptyInterpretable.refl : EmptyInterpretable L₁ M₁ L₁ M₁ :=
  ⟨Interpretation.id L₁ M₁⟩

variable (L₁ M₁) in
/-- Every structure is interpretable in itself. -/
theorem Interpretable.refl : Interpretable L₁ M₁ L₁ M₁ :=
  ⟨∅, ⟨Interpretation.id L₁ M₁⟩⟩

end ReflAndId
section MapTargetLHom
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}
  {M₁ : Type w₁} {M₂ : Type w₂}
  [Language.Structure L₁ M₁] [Language.Structure L₂ M₂] [Language.Structure L₃ M₂]

/-- Pushes a first-order interpretation `I : Interpretation L₁ M₁ L₂ M₂ A` forward along a
language homomorphism `g : L₂[[A]] →ᴸ L₃[[B]]` with respect to which `M₂` is an expansion. -/
def Interpretation.mapTargetLHom {A B : Set M₂} (I : Interpretation L₁ M₁ L₂ M₂ A)
    (g : L₂[[A]] →ᴸ L₃[[B]]) [g.IsExpansionOn M₂] :
    Interpretation L₁ M₁ L₃ M₂ B where
  dim := I.dim
  domainFormula := g.onFormula I.domainFormula
  equivFormula := g.onFormula I.equivFormula
  coord x := I.coord ⟨x.val, (LHom.realize_onFormula g I.domainFormula).mp x.property⟩
  surjective_coord z :=
    let ⟨u, hu⟩ := I.surjective_coord z
    ⟨⟨u.val, (LHom.realize_onFormula g I.domainFormula).mpr u.property⟩, hu⟩
  realize_equivFormula_iff x y :=
    (LHom.realize_onFormula g I.equivFormula).trans (I.realize_equivFormula_iff
      ⟨x.val, (LHom.realize_onFormula g I.domainFormula).mp x.property⟩
      ⟨y.val, (LHom.realize_onFormula g I.domainFormula).mp y.property⟩)
  translateFormula φ := g.onFormula (I.translateFormula φ)
  realize_translateFormula_iff φ x y :=
    (LHom.realize_onFormula g (I.translateFormula φ)).trans (I.realize_translateFormula_iff φ
      (fun i ↦ ⟨(x i).val, (LHom.realize_onFormula g I.domainFormula).mp (x i).property⟩)
      (fun j ↦ ⟨(y j).val, (LHom.realize_onFormula g I.domainFormula).mp (y j).property⟩))

/-- The tuple dimension of `I.mapTargetLHom g` equals `I.dim`. -/
@[simp, grind =] lemma Interpretation.mapTargetLHom_dim {A B : Set M₂}
    (I : Interpretation L₁ M₁ L₂ M₂ A) (g : L₂[[A]] →ᴸ L₃[[B]]) [g.IsExpansionOn M₂] :
    (I.mapTargetLHom g).dim = I.dim := rfl

/-- The domain formula of `I.mapTargetLHom g` pushes `I.domainFormula` along `g`. -/
@[simp, grind =] lemma Interpretation.mapTargetLHom_domainFormula {A B : Set M₂}
    (I : Interpretation L₁ M₁ L₂ M₂ A) (g : L₂[[A]] →ᴸ L₃[[B]]) [g.IsExpansionOn M₂] :
    (I.mapTargetLHom g).domainFormula = g.onFormula I.domainFormula := rfl

/-- The equivalence formula of `I.mapTargetLHom g` pushes `I.equivFormula` along `g`. -/
@[simp, grind =] lemma Interpretation.mapTargetLHom_equivFormula {A B : Set M₂}
    (I : Interpretation L₁ M₁ L₂ M₂ A) (g : L₂[[A]] →ᴸ L₃[[B]]) [g.IsExpansionOn M₂] :
    (I.mapTargetLHom g).equivFormula = g.onFormula I.equivFormula := rfl

/-- The coordinate map of `I.mapTargetLHom g` evaluates `I.coord`. -/
@[simp, grind =] lemma Interpretation.mapTargetLHom_coord {A B : Set M₂}
    (I : Interpretation L₁ M₁ L₂ M₂ A) (g : L₂[[A]] →ᴸ L₃[[B]]) [g.IsExpansionOn M₂]
    (x : {v : Fin I.dim → M₂ // (g.onFormula I.domainFormula).Realize v}) :
    (I.mapTargetLHom g).coord x =
      I.coord ⟨x.val, (LHom.realize_onFormula g I.domainFormula).mp x.property⟩ := rfl

end MapTargetLHom
section Monotonicity
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
  {M₁ : Type w₁} {M₂ : Type w₂} [L₁.Structure M₁] [L₂.Structure M₂]

/-- Monotonicity of interpretations under enlarging the parameter set `A₁ ⊆ A₂`. -/
def Interpretation.mono {A₁ A₂ : Set M₂} (I : Interpretation L₁ M₁ L₂ M₂ A₁) (h : A₁ ⊆ A₂) :
    Interpretation L₁ M₁ L₂ M₂ A₂ :=
  I.mapTargetLHom (L₂.lhomWithConstantsMap (Set.inclusion h))

/-- Definitional unfolding of `Interpretation.mono`. -/
theorem Interpretation.mono_def {A₁ A₂ : Set M₂} (I : Interpretation L₁ M₁ L₂ M₂ A₁)
    (h : A₁ ⊆ A₂) :
    I.mono h = I.mapTargetLHom (L₂.lhomWithConstantsMap (Set.inclusion h)) := rfl

/-- The tuple dimension of `I.mono h` equals `I.dim`. -/
@[simp, grind =] lemma Interpretation.mono_dim {A₁ A₂ : Set M₂}
    (I : Interpretation L₁ M₁ L₂ M₂ A₁) (h : A₁ ⊆ A₂) : (I.mono h).dim = I.dim := rfl

/-- The domain formula of `I.mono h` pushes `I.domainFormula` along `Set.inclusion h`. -/
@[simp, grind =] lemma Interpretation.mono_domainFormula {A₁ A₂ : Set M₂}
    (I : Interpretation L₁ M₁ L₂ M₂ A₁) (h : A₁ ⊆ A₂) :
    (I.mono h).domainFormula =
      (L₂.lhomWithConstantsMap (Set.inclusion h)).onFormula I.domainFormula := rfl

/-- The equivalence formula of `I.mono h` pushes `I.equivFormula` along `Set.inclusion h`. -/
@[simp, grind =] lemma Interpretation.mono_equivFormula {A₁ A₂ : Set M₂}
    (I : Interpretation L₁ M₁ L₂ M₂ A₁) (h : A₁ ⊆ A₂) :
    (I.mono h).equivFormula =
      (L₂.lhomWithConstantsMap (Set.inclusion h)).onFormula I.equivFormula := rfl

/-- The coordinate map of `I.mono h` evaluates `I.coord`. -/
@[simp, grind =] lemma Interpretation.mono_coord {A₁ A₂ : Set M₂}
    (I : Interpretation L₁ M₁ L₂ M₂ A₁) (h : A₁ ⊆ A₂)
    (x : {v : Fin I.dim → M₂ //
      ((L₂.lhomWithConstantsMap (Set.inclusion h)).onFormula I.domainFormula).Realize v}) :
    (I.mono h).coord x =
        I.coord ⟨x.val, (LHom.realize_onFormula _ I.domainFormula).mp x.property⟩ := rfl

/-- Interpretability over a parameter set is monotone in the parameter set `A₁ ⊆ A₂`. -/
theorem IsInterpretableIn.mono {A₁ A₂ : Set M₂}
    (hI : IsInterpretableIn L₁ M₁ L₂ M₂ A₁) (h : A₁ ⊆ A₂) :
    IsInterpretableIn L₁ M₁ L₂ M₂ A₂ :=
  let ⟨I⟩ := hI; ⟨I.mono h⟩

/-- Interpretability over a parameter set `A` implies interpretability with parameters. -/
theorem Interpretable.of_isInterpretableIn {A : Set M₂} (h : IsInterpretableIn L₁ M₁ L₂ M₂ A) :
    Interpretable L₁ M₁ L₂ M₂ := ⟨A, h⟩

/-- Every $\emptyset$-interpretable structure is interpretable over any parameter set `A`. -/
theorem IsInterpretableIn.of_emptyInterpretable
    (h : EmptyInterpretable L₁ M₁ L₂ M₂) (A : Set M₂) : IsInterpretableIn L₁ M₁ L₂ M₂ A :=
  IsInterpretableIn.mono h (Set.empty_subset A)

/-- Every $\emptyset$-interpretable structure is interpretable with parameters. -/
theorem Interpretable.of_emptyInterpretable (h : EmptyInterpretable L₁ M₁ L₂ M₂) :
    Interpretable L₁ M₁ L₂ M₂ := ⟨∅, h⟩

end Monotonicity
end FirstOrder.Language
end ReflexivityAndMonotonicity
section CompositionAndTransitivity
/- Explicit universes `u₁, v₁, u₂, v₂, u₃, v₃, w₁, w₂, w₃` allow the languages `L₁, L₂, L₃` and
carriers `M₁, M₂, M₃` to vary in independent universe levels. -/
universe u₁ v₁ u₂ v₂ u₃ v₃ w₁ w₂ w₃
open FirstOrder FirstOrder.Language
namespace FirstOrder.Language
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}
  {M₁ : Type w₁} {M₂ : Type w₂} {M₃ : Type w₃}
  [L₁.Structure M₁] [L₂.Structure M₂] [L₃.Structure M₃]

/-- Composite domain formula for `I₁.compEmpty I₂`. -/
noncomputable def compEmptyDomainFormula {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂))
    (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) : L₃[[A₂]].Formula (Fin (I₁.dim * I₂.dim)) :=
  (Formula.iInf fun r : Fin I₁.dim ↦
      I₂.domainFormula.relabel (fun s : Fin I₂.dim ↦ finProdFinEquiv (r, s))) ⊓
    (I₂.translateUnaryFormula
      ((LEquiv.addEmptyConstants L₂ (∅ : Set M₂)).symm.toLHom.onFormula
        I₁.domainFormula)).relabel finProdFinEquiv

/-- Definitional unfolding of `compEmptyDomainFormula`. -/
theorem compEmptyDomainFormula_def {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂))
    (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    compEmptyDomainFormula I₁ I₂ =
      (Formula.iInf fun r : Fin I₁.dim ↦
          I₂.domainFormula.relabel (fun s : Fin I₂.dim ↦ finProdFinEquiv (r, s))) ⊓
        (I₂.translateUnaryFormula
          ((LEquiv.addEmptyConstants L₂ (∅ : Set M₂)).symm.toLHom.onFormula
            I₁.domainFormula)).relabel finProdFinEquiv := rfl

/-- Each of the $d_1$ coordinate blocks of a tuple realizing `compEmptyDomainFormula` realizes the
`Interpretation.domainFormula` of `I₂`. -/
theorem compEmpty_realize_block {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂)
    {u : Fin (I₁.dim * I₂.dim) → M₃}
    (hu : (compEmptyDomainFormula I₁ I₂).Realize u) (r : Fin I₁.dim) :
    I₂.domainFormula.Realize (fun s : Fin I₂.dim ↦ u (finProdFinEquiv (r, s))) := by
  have h1 := (Formula.realize_inf.mp hu).1
  rw [Formula.realize_iInf] at h1
  exact Formula.realize_relabel.mp (h1 r)

/-- Applying `Interpretation.coord` of `I₂` to the blocks of a tuple realizing
`compEmptyDomainFormula` yields a tuple realizing the `Interpretation.domainFormula` of `I₁`. -/
theorem compEmpty_realize_domain {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂)
    {u : Fin (I₁.dim * I₂.dim) → M₃} (hu : (compEmptyDomainFormula I₁ I₂).Realize u) :
    I₁.domainFormula.Realize
      (fun r : Fin I₁.dim ↦
        I₂.coord ⟨fun s ↦ u (finProdFinEquiv (r, s)), compEmpty_realize_block I₁ I₂ hu r⟩) := by
  let φ₀ := (LEquiv.addEmptyConstants L₂ (∅ : Set M₂)).symm.toLHom
  have h2 := Formula.realize_relabel.mp (Formula.realize_inf.mp hu).2
  have htr := (I₂.realize_translateUnaryFormula_iff (φ₀.onFormula I₁.domainFormula)
    (fun r ↦ ⟨fun s ↦ u (finProdFinEquiv (r, s)), compEmpty_realize_block I₁ I₂ hu r⟩)).mp h2
  exact (LHom.realize_onFormula φ₀ I₁.domainFormula).mp htr

/-- A tuple realizes `compEmptyDomainFormula I₁ I₂` if and only if each coordinate block realizes
`I₂.domainFormula` and the resulting block coordinates realize `I₁.domainFormula`. -/
theorem realize_compEmptyDomainFormula_iff {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂)
    (u : Fin (I₁.dim * I₂.dim) → M₃) :
    (compEmptyDomainFormula I₁ I₂).Realize u ↔
      ∃ h : ∀ r : Fin I₁.dim, I₂.domainFormula.Realize (fun s ↦ u (finProdFinEquiv (r, s))),
        I₁.domainFormula.Realize (fun r ↦ I₂.coord ⟨_, h r⟩) := by
  constructor
  · exact fun hu ↦ ⟨compEmpty_realize_block I₁ I₂ hu, compEmpty_realize_domain I₁ I₂ hu⟩
  · rintro ⟨h₁, h₂⟩
    let φ₀ := (LEquiv.addEmptyConstants L₂ (∅ : Set M₂)).symm.toLHom
    refine Formula.realize_inf.mpr ⟨Formula.realize_iInf.mpr fun r ↦ ?_, ?_⟩
    · exact Formula.realize_relabel.mpr (h₁ r)
    · rw [Formula.realize_relabel]
      exact (I₂.realize_translateUnaryFormula_iff (φ₀.onFormula I₁.domainFormula)
        (fun r ↦ ⟨_, h₁ r⟩)).mpr ((LHom.realize_onFormula φ₀ I₁.domainFormula).mpr h₂)

/-- Composite equivalence formula for `I₁.compEmpty I₂`. -/
def compEmptyEquivFormula {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    L₃[[A₂]].Formula (Fin (I₁.dim * I₂.dim) ⊕ Fin (I₁.dim * I₂.dim)) :=
  (I₂.translateFormula
    ((LEquiv.addEmptyConstants L₂ (∅ : Set M₂)).symm.toLHom.onFormula I₁.equivFormula)).relabel
    (Sum.map finProdFinEquiv finProdFinEquiv)

/-- Definitional unfolding of `compEmptyEquivFormula`. -/
theorem compEmptyEquivFormula_def {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    compEmptyEquivFormula I₁ I₂ =
      (I₂.translateFormula
        ((LEquiv.addEmptyConstants L₂ (∅ : Set M₂)).symm.toLHom.onFormula
          I₁.equivFormula)).relabel
        (Sum.map finProdFinEquiv finProdFinEquiv) := rfl

/-- Composite coordinate map for `I₁.compEmpty I₂`. -/
def compEmptyCoord {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂)
    (x : {v : Fin (I₁.dim * I₂.dim) → M₃ // (compEmptyDomainFormula I₁ I₂).Realize v}) : M₁ :=
  I₁.coord
    ⟨fun r ↦ I₂.coord ⟨fun s ↦ x.val (finProdFinEquiv
        (r, s)), compEmpty_realize_block I₁ I₂ x.property r⟩,
      compEmpty_realize_domain I₁ I₂ x.property⟩

/-- Definitional unfolding of `compEmptyCoord`. -/
theorem compEmptyCoord_def {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂)
    (x : {v : Fin (I₁.dim * I₂.dim) → M₃ // (compEmptyDomainFormula I₁ I₂).Realize v}) :
    compEmptyCoord I₁ I₂ x =
      I₁.coord
        ⟨fun r ↦
          I₂.coord ⟨fun s ↦ x.val (finProdFinEquiv
              (r, s)), compEmpty_realize_block I₁ I₂ x.property r⟩,
          compEmpty_realize_domain I₁ I₂ x.property⟩ := rfl

/-- Composite formula translation for `I₁.compEmpty I₂`. -/
def compEmptyTranslateFormula {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂)
    {m k : ℕ} (φ : L₁.Formula (Fin m ⊕ Fin k)) :
    L₃[[A₂]].Formula ((Fin m × Fin (I₁.dim * I₂.dim)) ⊕ (Fin k × Fin (I₁.dim * I₂.dim))) :=
  (I₂.translateFormula
    ((LEquiv.addEmptyConstants L₂ (∅ : Set M₂)).symm.toLHom.onFormula
      ((I₁.translateFormula φ).relabel (Sum.map finProdFinEquiv finProdFinEquiv)))).relabel
    (Sum.map
      (fun p : Fin (m * I₁.dim) × Fin I₂.dim ↦
        ((finProdFinEquiv.symm p.1).1, finProdFinEquiv ((finProdFinEquiv.symm p.1).2, p.2)))
      (fun q : Fin (k * I₁.dim) × Fin I₂.dim ↦
        ((finProdFinEquiv.symm q.1).1, finProdFinEquiv ((finProdFinEquiv.symm q.1).2, q.2))))

/-- Definitional unfolding of `compEmptyTranslateFormula`. -/
theorem compEmptyTranslateFormula_def {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂)
    {m k : ℕ} (φ : L₁.Formula (Fin m ⊕ Fin k)) :
    compEmptyTranslateFormula I₁ I₂ φ =
      (I₂.translateFormula
        ((LEquiv.addEmptyConstants L₂ (∅ : Set M₂)).symm.toLHom.onFormula
          ((I₁.translateFormula φ).relabel (Sum.map finProdFinEquiv finProdFinEquiv)))).relabel
        (Sum.map
          (fun p : Fin (m * I₁.dim) × Fin I₂.dim ↦
            ((finProdFinEquiv.symm p.1).1, finProdFinEquiv ((finProdFinEquiv.symm p.1).2, p.2)))
          (fun q : Fin (k * I₁.dim) × Fin I₂.dim ↦
            ((finProdFinEquiv.symm q.1).1, finProdFinEquiv ((finProdFinEquiv.symm q.1).2, q.2)))) :=
  rfl

private lemma compEmpty_surjective_coord {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    Function.Surjective (compEmptyCoord I₁ I₂) := by
  intro z; obtain ⟨w, rfl⟩ := I₁.surjective_coord z
  choose v hv using fun r : Fin I₁.dim ↦ I₂.surjective_coord (w.val r)
  let u : Fin (I₁.dim * I₂.dim) → M₃ := fun idx ↦
    (v (finProdFinEquiv.symm idx).1).val (finProdFinEquiv.symm idx).2
  have hu_pair (r : Fin I₁.dim) (s : Fin I₂.dim) : u (finProdFinEquiv (r, s)) = (v r).val s := by
    dsimp only [u]; rw [_root_.Equiv.symm_apply_apply]
  have hu₁ (r : Fin I₁.dim) : I₂.domainFormula.Realize (fun s ↦ u (finProdFinEquiv (r, s))) := by
    simpa only [hu_pair] using (v r).property
  have hu₂ (r : Fin I₁.dim) : I₂.coord ⟨fun s ↦ u (finProdFinEquiv (r, s)), hu₁ r⟩ = w.val r :=
    (congrArg I₂.coord (Subtype.ext (funext (hu_pair r)))).trans (hv r)
  refine ⟨⟨u, (realize_compEmptyDomainFormula_iff I₁ I₂ u).mpr
    ⟨hu₁, by simpa only [hu₂] using w.property⟩⟩, ?_⟩
  dsimp only [compEmptyCoord]; congr 1; exact Subtype.ext (funext hu₂)

private lemma compEmpty_realize_equivFormula_iff {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂)
    (x y : {v : Fin (I₁.dim * I₂.dim) → M₃ // (compEmptyDomainFormula I₁ I₂).Realize v}) :
    (compEmptyEquivFormula I₁ I₂).Realize (Sum.elim x.val y.val) ↔
      compEmptyCoord I₁ I₂ x = compEmptyCoord I₁ I₂ y := by
  let x₂ : Fin I₁.dim → {v : Fin I₂.dim → M₃ // I₂.domainFormula.Realize v} :=
    fun r ↦ ⟨fun s ↦ x.val (finProdFinEquiv (r, s)), compEmpty_realize_block I₁ I₂ x.property r⟩
  let y₂ : Fin I₁.dim → {v : Fin I₂.dim → M₃ // I₂.domainFormula.Realize v} :=
    fun r ↦ ⟨fun s ↦ y.val (finProdFinEquiv (r, s)), compEmpty_realize_block I₁ I₂ y.property r⟩
  rw [compEmptyEquivFormula, Formula.realize_relabel]
  have hcomp : Sum.elim x.val y.val ∘ Sum.map finProdFinEquiv finProdFinEquiv =
      Sum.elim (fun p : Fin I₁.dim × Fin I₂.dim ↦ (x₂ p.1).val p.2)
        (fun q : Fin I₁.dim × Fin I₂.dim ↦ (y₂ q.1).val q.2) := by ext (p | q) <;> rfl
  rw [hcomp, I₂.realize_translateFormula_iff, LHom.realize_onFormula]
  exact I₁.realize_equivFormula_iff
    ⟨fun r ↦ I₂.coord (x₂ r), compEmpty_realize_domain I₁ I₂ x.property⟩
    ⟨fun r ↦ I₂.coord (y₂ r), compEmpty_realize_domain I₁ I₂ y.property⟩

private lemma compEmpty_realize_translateFormula_iff {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂)
    {m k : ℕ} (φ : L₁.Formula (Fin m ⊕ Fin k))
    (x : Fin m → {v : Fin (I₁.dim * I₂.dim) → M₃ // (compEmptyDomainFormula I₁ I₂).Realize v})
    (y : Fin k → {v : Fin (I₁.dim * I₂.dim) → M₃ // (compEmptyDomainFormula I₁ I₂).Realize v}) :
    (compEmptyTranslateFormula I₁ I₂ φ).Realize
      (Sum.elim (fun p : Fin m × Fin (I₁.dim * I₂.dim) ↦ (x p.1).val p.2)
        (fun q : Fin k × Fin (I₁.dim * I₂.dim) ↦ (y q.1).val q.2)) ↔
      φ.Realize
        (Sum.elim (fun i ↦ compEmptyCoord I₁ I₂ (x i)) (fun j ↦ compEmptyCoord I₁ I₂ (y j))) := by
  let φ₀ := (LEquiv.addEmptyConstants L₂ (∅ : Set M₂)).symm.toLHom
  let ψ₁ : L₂.Formula (Fin (m * I₁.dim) ⊕ Fin (k * I₁.dim)) :=
    φ₀.onFormula ((I₁.translateFormula φ).relabel (Sum.map finProdFinEquiv finProdFinEquiv))
  let x₂ : Fin (m * I₁.dim) → {v : Fin I₂.dim → M₃ // I₂.domainFormula.Realize v} :=
    fun a ↦ ⟨fun s ↦ (x (finProdFinEquiv.symm a).1).val
      (finProdFinEquiv ((finProdFinEquiv.symm a).2, s)),
      compEmpty_realize_block I₁ I₂ (x (finProdFinEquiv.symm a).1).property
          (finProdFinEquiv.symm a).2⟩
  let y₂ : Fin (k * I₁.dim) → {v : Fin I₂.dim → M₃ // I₂.domainFormula.Realize v} :=
    fun b ↦ ⟨fun s ↦ (y (finProdFinEquiv.symm b).1).val
      (finProdFinEquiv ((finProdFinEquiv.symm b).2, s)),
      compEmpty_realize_block I₁ I₂ (y (finProdFinEquiv.symm b).1).property
          (finProdFinEquiv.symm b).2⟩
  rw [compEmptyTranslateFormula, Formula.realize_relabel]
  have hcomp₁ :
      (Sum.elim (fun p : Fin m × Fin (I₁.dim * I₂.dim) ↦ (x p.1).val p.2)
        (fun q : Fin k × Fin (I₁.dim * I₂.dim) ↦ (y q.1).val q.2)) ∘
        Sum.map
          (fun p : Fin (m * I₁.dim) × Fin I₂.dim ↦
            ((finProdFinEquiv.symm p.1).1, finProdFinEquiv ((finProdFinEquiv.symm p.1).2, p.2)))
          (fun q : Fin (k * I₁.dim) × Fin I₂.dim ↦
            ((finProdFinEquiv.symm q.1).1, finProdFinEquiv ((finProdFinEquiv.symm q.1).2, q.2))) =
      Sum.elim (fun p : Fin (m * I₁.dim) × Fin I₂.dim ↦ (x₂ p.1).val p.2)
        (fun q : Fin (k * I₁.dim) × Fin I₂.dim ↦ (y₂ q.1).val q.2) := by ext (p | q) <;> rfl
  rw [hcomp₁, I₂.realize_translateFormula_iff ψ₁ x₂ y₂]
  simp only [ψ₁, LHom.realize_onFormula, Formula.realize_relabel]
  let x₁ : Fin m → {w : Fin I₁.dim → M₂ // I₁.domainFormula.Realize w} := fun i ↦
    ⟨fun r ↦ I₂.coord ⟨fun s ↦ (x i).val (finProdFinEquiv (r, s)),
      compEmpty_realize_block I₁ I₂ (x i).property r⟩, compEmpty_realize_domain I₁ I₂
          (x i).property⟩
  let y₁ : Fin k → {w : Fin I₁.dim → M₂ // I₁.domainFormula.Realize w} := fun j ↦
    ⟨fun r ↦ I₂.coord ⟨fun s ↦ (y j).val (finProdFinEquiv (r, s)),
      compEmpty_realize_block I₁ I₂ (y j).property r⟩, compEmpty_realize_domain I₁ I₂
          (y j).property⟩
  have hcomp₂ :
      Sum.elim (fun a : Fin (m * I₁.dim) ↦ I₂.coord (x₂ a))
        (fun b : Fin (k * I₁.dim) ↦ I₂.coord (y₂ b)) ∘
        Sum.map finProdFinEquiv finProdFinEquiv =
      Sum.elim (fun p : Fin m × Fin I₁.dim ↦ (x₁ p.1).val p.2)
        (fun q : Fin k × Fin I₁.dim ↦ (y₁ q.1).val q.2) := by
    ext (⟨i, r⟩ | ⟨j, r⟩) <;>
    · dsimp only [x₂, y₂, x₁, y₁, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
        Sum.map_inl, Sum.map_inr]
      congr 1; ext s; simp
  rw [hcomp₂, I₁.realize_translateFormula_iff φ x₁ y₁]; rfl

/-- Composes a parameter-free interpretation `I₁ : Interpretation L₁ M₁ L₂ M₂ ∅` with an
interpretation `I₂ : Interpretation L₂ M₂ L₃ M₃ A₂` to obtain an interpretation of `(L₁, M₁)` in
`(L₃, M₃)` over `A₂` of dimension `I₁.dim * I₂.dim`. -/
noncomputable def Interpretation.compEmpty {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂))
    (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) : Interpretation L₁ M₁ L₃ M₃ A₂ where
  dim := I₁.dim * I₂.dim
  domainFormula := compEmptyDomainFormula I₁ I₂
  equivFormula := compEmptyEquivFormula I₁ I₂
  coord := compEmptyCoord I₁ I₂
  surjective_coord := by exact compEmpty_surjective_coord I₁ I₂
  realize_equivFormula_iff := by exact compEmpty_realize_equivFormula_iff I₁ I₂
  translateFormula φ := compEmptyTranslateFormula I₁ I₂ φ
  realize_translateFormula_iff φ x y := by
    exact compEmpty_realize_translateFormula_iff I₁ I₂ φ x y

/-- The tuple dimension of `I₁.compEmpty I₂` is `I₁.dim * I₂.dim`. -/
@[simp, grind =] lemma Interpretation.compEmpty_dim {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    (I₁.compEmpty I₂).dim = I₁.dim * I₂.dim := rfl

/-- The domain formula of `I₁.compEmpty I₂` is `compEmptyDomainFormula I₁ I₂`. -/
@[simp, grind =] lemma Interpretation.compEmpty_domainFormula {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    (I₁.compEmpty I₂).domainFormula = compEmptyDomainFormula I₁ I₂ := rfl

/-- The equivalence formula of `I₁.compEmpty I₂` is `compEmptyEquivFormula I₁ I₂`. -/
@[simp, grind =] lemma Interpretation.compEmpty_equivFormula {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    (I₁.compEmpty I₂).equivFormula = compEmptyEquivFormula I₁ I₂ := rfl

/-- The coordinate map of `I₁.compEmpty I₂` is `compEmptyCoord I₁ I₂`. -/
@[simp, grind =] lemma Interpretation.compEmpty_coord {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ (∅ : Set M₂)) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂)
    (x : {v : Fin (I₁.dim * I₂.dim) → M₃ // (compEmptyDomainFormula I₁ I₂).Realize v}) :
    (I₁.compEmpty I₂).coord x = compEmptyCoord I₁ I₂ x := rfl

/-- If `(L₁, M₁)` is $\emptyset$-interpretable in `(L₂, M₂)` and `(L₂, M₂)` is interpretable in
`(L₃, M₃)` over `A₂`, then `(L₁, M₁)` is interpretable in `(L₃, M₃)` over `A₂`. -/
theorem IsInterpretableIn.of_emptyInterpretable_left {A₂ : Set M₃}
    (h₁ : EmptyInterpretable L₁ M₁ L₂ M₂) (h₂ : IsInterpretableIn L₂ M₂ L₃ M₃ A₂) :
    IsInterpretableIn L₁ M₁ L₃ M₃ A₂ :=
  let ⟨I₁⟩ := h₁; let ⟨I₂⟩ := h₂; ⟨I₁.compEmpty I₂⟩

/-- Transitivity of $\emptyset$-interpretability (`EmptyInterpretable`). -/
theorem EmptyInterpretable.trans (h₁ : EmptyInterpretable L₁ M₁ L₂ M₂)
    (h₂ : EmptyInterpretable L₂ M₂ L₃ M₃) : EmptyInterpretable L₁ M₁ L₃ M₃ :=
  IsInterpretableIn.of_emptyInterpretable_left h₁ h₂

/-- If `(L₁, M₁)` is $\emptyset$-interpretable in `(L₂, M₂)` and `(L₂, M₂)` is interpretable in
`(L₃, M₃)`, then `(L₁, M₁)` is interpretable in `(L₃, M₃)`. -/
theorem Interpretable.of_emptyInterpretable_left (h₁ : EmptyInterpretable L₁ M₁ L₂ M₂)
    (h₂ : Interpretable L₂ M₂ L₃ M₃) : Interpretable L₁ M₁ L₃ M₃ :=
  let ⟨A₂, hI₂⟩ := h₂; ⟨A₂, IsInterpretableIn.of_emptyInterpretable_left h₁ hI₂⟩

/-- Views an interpretation `I : Interpretation L₁ M₁ L₂ M₂ A₁` over `A₁ : Set M₂` as a
parameter-free interpretation of `(L₁, M₁)` in `(L₂[[A₁]], M₂)` over `∅ : Set M₂`. -/
def Interpretation.toEmptyOnWithConstants {A₁ : Set M₂} (I : Interpretation L₁ M₁ L₂ M₂ A₁) :
    Interpretation L₁ M₁ (L₂[[A₁]]) M₂ (∅ : Set M₂) :=
  I.mapTargetLHom ((L₂[[A₁]]).lhomWithConstants (∅ : Set M₂))

/-- Definitional unfolding of `Interpretation.toEmptyOnWithConstants`. -/
theorem Interpretation.toEmptyOnWithConstants_def {A₁ : Set M₂}
    (I : Interpretation L₁ M₁ L₂ M₂ A₁) :
    I.toEmptyOnWithConstants =
      I.mapTargetLHom ((L₂[[A₁]]).lhomWithConstants (∅ : Set M₂)) := rfl

/-- The tuple dimension of `I.toEmptyOnWithConstants` equals `I.dim`. -/
@[simp, grind =] lemma Interpretation.toEmptyOnWithConstants_dim {A₁ : Set M₂}
    (I : Interpretation L₁ M₁ L₂ M₂ A₁) : I.toEmptyOnWithConstants.dim = I.dim := rfl

/-- The domain formula of `I.toEmptyOnWithConstants` pushes `I.domainFormula` to
`(L₂[[A₁]])[[∅]]`. -/
@[simp, grind =] lemma Interpretation.toEmptyOnWithConstants_domainFormula {A₁ : Set M₂}
    (I : Interpretation L₁ M₁ L₂ M₂ A₁) :
    I.toEmptyOnWithConstants.domainFormula =
      ((L₂[[A₁]]).lhomWithConstants (∅ : Set M₂)).onFormula I.domainFormula := rfl

/-- The equivalence formula of `I.toEmptyOnWithConstants` pushes `I.equivFormula` to
`(L₂[[A₁]])[[∅]]`. -/
@[simp, grind =] lemma Interpretation.toEmptyOnWithConstants_equivFormula {A₁ : Set M₂}
    (I : Interpretation L₁ M₁ L₂ M₂ A₁) :
    I.toEmptyOnWithConstants.equivFormula =
      ((L₂[[A₁]]).lhomWithConstants (∅ : Set M₂)).onFormula I.equivFormula := rfl

/-- The coordinate map of `I.toEmptyOnWithConstants` evaluates `I.coord`. -/
@[simp, grind =] lemma Interpretation.toEmptyOnWithConstants_coord {A₁ : Set M₂}
    (I : Interpretation L₁ M₁ L₂ M₂ A₁)
    (x : {v : Fin I.dim → M₂ //
      (((L₂[[A₁]]).lhomWithConstants (∅ : Set M₂)).onFormula I.domainFormula).Realize v}) :
    I.toEmptyOnWithConstants.coord x =
      I.coord ⟨x.val, (LHom.realize_onFormula _ I.domainFormula).mp x.property⟩ := rfl

/-- Formula translation for `I₂.liftParams A₁`, obtained by eliminating finitely many `A₁`-constants
and substituting chosen coordinate representatives in `M₃`. -/
noncomputable def liftParamsTranslateFormula (A₁ : Set M₂) {A₂ : Set M₃}
    (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) {m k : ℕ} (ψ : L₂[[A₁]].Formula (Fin m ⊕ Fin k)) :
    L₃[[(Set.univ : Set M₃)]].Formula
      ((Fin m × Fin (I₂.mono (Set.subset_univ A₂)).dim) ⊕
        (Fin k × Fin (I₂.mono (Set.subset_univ A₂)).dim)) :=
  let I₂' := I₂.mono (Set.subset_univ A₂)
  let rep : A₁ → {v : Fin I₂'.dim → M₃ // I₂'.domainFormula.Realize v} :=
    fun a ↦ (I₂'.surjective_coord a.val).choose
  let r := elimConstantsArity ψ
  let p := elimConstantsParam ψ
  let eVar : (Fin m ⊕ Fin k) ⊕ Fin r ≃ Fin m ⊕ Fin (k + r) :=
    (_root_.Equiv.sumAssoc (Fin m) (Fin k) (Fin r)).trans
      (_root_.Equiv.sumCongr (_root_.Equiv.refl (Fin m)) finSumFinEquiv)
  (I₂'.translateFormula ((elimConstantsFormula ψ).relabel eVar)).subst
    (fun
      | Sum.inl (i, s) => Term.var (Sum.inl (i, s))
      | Sum.inr (q, s) =>
        match finSumFinEquiv.symm q with
        | Sum.inl j => Term.var (Sum.inr (j, s))
        | Sum.inr c =>
          Constants.term (L₃.con (⟨(rep (p c)).val s, Set.mem_univ _⟩ : (Set.univ : Set M₃))))

/-- Definitional unfolding of `liftParamsTranslateFormula`. -/
theorem liftParamsTranslateFormula_def (A₁ : Set M₂) {A₂ : Set M₃}
    (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) {m k : ℕ} (ψ : L₂[[A₁]].Formula (Fin m ⊕ Fin k)) :
    liftParamsTranslateFormula A₁ I₂ ψ =
      let I₂' := I₂.mono (Set.subset_univ A₂)
      let rep : A₁ → {v : Fin I₂'.dim → M₃ // I₂'.domainFormula.Realize v} :=
        fun a ↦ (I₂'.surjective_coord a.val).choose
      let r := elimConstantsArity ψ
      let p := elimConstantsParam ψ
      let eVar : (Fin m ⊕ Fin k) ⊕ Fin r ≃ Fin m ⊕ Fin (k + r) :=
        (_root_.Equiv.sumAssoc (Fin m) (Fin k) (Fin r)).trans
          (_root_.Equiv.sumCongr (_root_.Equiv.refl (Fin m)) finSumFinEquiv)
      (I₂'.translateFormula ((elimConstantsFormula ψ).relabel eVar)).subst
        (fun
          | Sum.inl (i, s) => Term.var (Sum.inl (i, s))
          | Sum.inr (q, s) =>
            match finSumFinEquiv.symm q with
            | Sum.inl j => Term.var (Sum.inr (j, s))
            | Sum.inr c =>
              Constants.term (L₃.con (⟨(rep (p c)).val s, Set.mem_univ _⟩ :
                  (Set.univ : Set M₃)))) :=
  rfl

private lemma liftParams_realize_translateFormula_iff (A₁ : Set M₂) {A₂ : Set M₃}
    (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) {m k : ℕ} (ψ : L₂[[A₁]].Formula (Fin m ⊕ Fin k))
    (x : Fin m → {v : Fin (I₂.mono (Set.subset_univ A₂)).dim → M₃ //
      (I₂.mono (Set.subset_univ A₂)).domainFormula.Realize v})
    (y : Fin k → {v : Fin (I₂.mono (Set.subset_univ A₂)).dim → M₃ //
      (I₂.mono (Set.subset_univ A₂)).domainFormula.Realize v}) :
    (liftParamsTranslateFormula A₁ I₂ ψ).Realize
      (Sum.elim (fun p : Fin m × Fin (I₂.mono (Set.subset_univ A₂)).dim ↦ (x p.1).val p.2)
        (fun q : Fin k × Fin (I₂.mono (Set.subset_univ A₂)).dim ↦ (y q.1).val q.2)) ↔
      ψ.Realize
        (Sum.elim (fun i ↦ (I₂.mono (Set.subset_univ A₂)).coord (x i))
          (fun j ↦ (I₂.mono (Set.subset_univ A₂)).coord (y j))) := by
  let I₂' := I₂.mono (Set.subset_univ A₂)
  let rep : A₁ → {v : Fin I₂'.dim → M₃ // I₂'.domainFormula.Realize v} :=
    fun a ↦ (I₂'.surjective_coord a.val).choose
  have hrep : ∀ a : A₁, I₂'.coord (rep a) = a.val :=
      fun a ↦ (I₂'.surjective_coord a.val).choose_spec
  let r := elimConstantsArity ψ
  let p := elimConstantsParam ψ
  let eVar : (Fin m ⊕ Fin k) ⊕ Fin r ≃ Fin m ⊕ Fin (k + r) :=
    (_root_.Equiv.sumAssoc (Fin m) (Fin k) (Fin r)).trans
      (_root_.Equiv.sumCongr (_root_.Equiv.refl (Fin m)) finSumFinEquiv)
  let ψ₂ : L₂.Formula (Fin m ⊕ Fin (k + r)) := (elimConstantsFormula ψ).relabel eVar
  let yExt : Fin (k + r) → {v : Fin I₂'.dim → M₃ // I₂'.domainFormula.Realize v} :=
    fun q ↦ Sum.elim y (fun c : Fin r ↦ rep (p c)) (finSumFinEquiv.symm q)
  rw [liftParamsTranslateFormula, Formula.Realize, BoundedFormula.realize_subst]
  have hsubst :
      (fun z : (Fin m × Fin I₂'.dim) ⊕ (Fin (k + r) × Fin I₂'.dim) ↦
        (match z with
        | Sum.inl (i, s) => Term.var (Sum.inl (i, s))
        | Sum.inr (q, s) =>
          match finSumFinEquiv.symm q with
          | Sum.inl j => Term.var (Sum.inr (j, s))
          | Sum.inr c =>
            Constants.term
              (L₃.con (⟨(rep (p c)).val s, Set.mem_univ _⟩ : (Set.univ : Set M₃)))).realize
          (Sum.elim (fun p : Fin m × Fin I₂'.dim ↦ (x p.1).val p.2)
            (fun q : Fin k × Fin I₂'.dim ↦ (y q.1).val q.2))) =
      Sum.elim (fun p : Fin m × Fin I₂'.dim ↦ (x p.1).val p.2)
        (fun q : Fin (k + r) × Fin I₂'.dim ↦ (yExt q.1).val q.2) := by
    ext (⟨i, s⟩ | ⟨q, s⟩)
    · rfl
    · simp only [yExt, Sum.elim_inr]; rcases hq : finSumFinEquiv.symm q with j | c <;> simp
  rw [hsubst, Formula.boundedFormula_realize_eq_realize, I₂'.realize_translateFormula_iff ψ₂ x yExt]
  simp only [ψ₂, Formula.realize_relabel]
  have hcomp :
      Sum.elim (fun i : Fin m ↦ I₂'.coord (x i)) (fun q : Fin (k + r) ↦ I₂'.coord (yExt q)) ∘
        eVar =
      Sum.elim (Sum.elim (fun i : Fin m ↦ I₂'.coord (x i)) (fun j : Fin k ↦ I₂'.coord (y j)))
        (fun c : Fin r ↦ (p c : M₂)) := by
    ext ((i | j) | c)
    · rfl
    · simp [eVar, yExt]
    · simp [eVar, yExt, hrep]
  rw [hcomp, realize_elimConstantsFormula_iff]

/-- Lifts an interpretation `I₂ : Interpretation L₂ M₂ L₃ M₃ A₂` to an interpretation of the
constant-expanded structure `(L₂[[A₁]], M₂)` in `(L₃, M₃)` over `Set.univ : Set M₃`. -/
noncomputable def Interpretation.liftParams (A₁ : Set M₂) {A₂ : Set M₃}
    (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    Interpretation (L₂[[A₁]]) M₂ L₃ M₃ (Set.univ : Set M₃) where
  dim := (I₂.mono (Set.subset_univ A₂)).dim
  domainFormula := (I₂.mono (Set.subset_univ A₂)).domainFormula
  equivFormula := (I₂.mono (Set.subset_univ A₂)).equivFormula
  coord := (I₂.mono (Set.subset_univ A₂)).coord
  surjective_coord := (I₂.mono (Set.subset_univ A₂)).surjective_coord
  realize_equivFormula_iff := (I₂.mono (Set.subset_univ A₂)).realize_equivFormula_iff
  translateFormula ψ := liftParamsTranslateFormula A₁ I₂ ψ
  realize_translateFormula_iff ψ x y := by
    exact liftParams_realize_translateFormula_iff A₁ I₂ ψ x y

/-- The tuple dimension of `I₂.liftParams A₁` equals `I₂.dim`. -/
@[simp, grind =] lemma Interpretation.liftParams_dim (A₁ : Set M₂) {A₂ : Set M₃}
    (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) : (I₂.liftParams A₁).dim = I₂.dim := rfl

/-- The domain formula of `I₂.liftParams A₁` pushes `I₂.domainFormula` to `L₃[[Set.univ]]`. -/
@[simp, grind =] lemma Interpretation.liftParams_domainFormula (A₁ : Set M₂) {A₂ : Set M₃}
    (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    (I₂.liftParams A₁).domainFormula =
      (L₃.lhomWithConstantsMap (Set.inclusion (Set.subset_univ A₂))).onFormula
        I₂.domainFormula := rfl

/-- The equivalence formula of `I₂.liftParams A₁` pushes `I₂.equivFormula` to `L₃[[Set.univ]]`. -/
@[simp, grind =] lemma Interpretation.liftParams_equivFormula (A₁ : Set M₂) {A₂ : Set M₃}
    (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    (I₂.liftParams A₁).equivFormula =
      (L₃.lhomWithConstantsMap (Set.inclusion (Set.subset_univ A₂))).onFormula
        I₂.equivFormula := rfl

/-- The coordinate map of `I₂.liftParams A₁` evaluates `I₂.coord`. -/
@[simp, grind =] lemma Interpretation.liftParams_coord (A₁ : Set M₂) {A₂ : Set M₃}
    (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂)
    (x : {v : Fin I₂.dim → M₃ //
      ((L₃.lhomWithConstantsMap (Set.inclusion (Set.subset_univ A₂))).onFormula
        I₂.domainFormula).Realize v}) :
    (I₂.liftParams A₁).coord x =
      I₂.coord ⟨x.val, (LHom.realize_onFormula _ I₂.domainFormula).mp x.property⟩ := rfl

/-- Composes two interpretations with parameters `I₁ : Interpretation L₁ M₁ L₂ M₂ A₁` and
`I₂ : Interpretation L₂ M₂ L₃ M₃ A₂` into an interpretation of `(L₁, M₁)` in `(L₃, M₃)` over
`Set.univ : Set M₃`. -/
noncomputable def Interpretation.comp {A₁ : Set M₂} {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ A₁) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    Interpretation L₁ M₁ L₃ M₃ (Set.univ : Set M₃) :=
  I₁.toEmptyOnWithConstants.compEmpty (I₂.liftParams A₁)

/-- Definitional unfolding of `Interpretation.comp`. -/
theorem Interpretation.comp_def {A₁ : Set M₂} {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ A₁) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    I₁.comp I₂ = I₁.toEmptyOnWithConstants.compEmpty (I₂.liftParams A₁) := rfl

/-- The tuple dimension of `I₁.comp I₂` is `I₁.dim * I₂.dim`. -/
@[simp, grind =] lemma Interpretation.comp_dim {A₁ : Set M₂} {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ A₁) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    (I₁.comp I₂).dim = I₁.dim * I₂.dim := rfl

/-- The domain formula of `I₁.comp I₂` is the `compEmptyDomainFormula` of the lifted factors. -/
@[simp, grind =] lemma Interpretation.comp_domainFormula {A₁ : Set M₂} {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ A₁) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    (I₁.comp I₂).domainFormula =
      compEmptyDomainFormula I₁.toEmptyOnWithConstants (I₂.liftParams A₁) := rfl

/-- The equivalence formula of `I₁.comp I₂` is the `compEmptyEquivFormula` of the lifted factors. -/
@[simp, grind =] lemma Interpretation.comp_equivFormula {A₁ : Set M₂} {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ A₁) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂) :
    (I₁.comp I₂).equivFormula =
      compEmptyEquivFormula I₁.toEmptyOnWithConstants (I₂.liftParams A₁) := rfl

/-- The coordinate map of `I₁.comp I₂` is the `compEmptyCoord` of the lifted factors. -/
@[simp, grind =] lemma Interpretation.comp_coord {A₁ : Set M₂} {A₂ : Set M₃}
    (I₁ : Interpretation L₁ M₁ L₂ M₂ A₁) (I₂ : Interpretation L₂ M₂ L₃ M₃ A₂)
    (x : {v : Fin (I₁.dim * I₂.dim) → M₃ //
      (compEmptyDomainFormula I₁.toEmptyOnWithConstants (I₂.liftParams A₁)).Realize v}) :
    (I₁.comp I₂).coord x = compEmptyCoord I₁.toEmptyOnWithConstants (I₂.liftParams A₁) x := rfl

/-- Composing interpretability over `A₁ : Set M₂` and `A₂ : Set M₃` yields interpretability over
`Set.univ : Set M₃`. -/
theorem IsInterpretableIn.comp_univ {A₁ : Set M₂} {A₂ : Set M₃}
    (h₁ : IsInterpretableIn L₁ M₁ L₂ M₂ A₁) (h₂ : IsInterpretableIn L₂ M₂ L₃ M₃ A₂) :
    IsInterpretableIn L₁ M₁ L₃ M₃ (Set.univ : Set M₃) :=
  let ⟨I₁⟩ := h₁; let ⟨I₂⟩ := h₂; ⟨I₁.comp I₂⟩

/-- Transitivity of interpretability with parameters (`Interpretable`). -/
theorem Interpretable.trans (h₁ : Interpretable L₁ M₁ L₂ M₂) (h₂ : Interpretable L₂ M₂ L₃ M₃) :
    Interpretable L₁ M₁ L₃ M₃ :=
  let ⟨_, hI₁⟩ := h₁; let ⟨_, hI₂⟩ := h₂; ⟨Set.univ, IsInterpretableIn.comp_univ hI₁ hI₂⟩

end FirstOrder.Language
end CompositionAndTransitivity
section CardinalityBounds
/- Explicit universes `u₁, v₁, u₂, v₂, w₁, w₂` allow the languages `L₁` and `L₂` and the structure
carriers `N` and `M` to vary in independent universe levels. -/
universe u₁ v₁ u₂ v₂ w₁ w₂
open FirstOrder FirstOrder.Language
namespace FirstOrder.Language
variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
variable {N : Type w₁} {M : Type w₂} [L₁.Structure N] [L₂.Structure M] {A : Set M}

/-- If `M` is finite and there is a first-order interpretation of `(L₁, N)` in `(L₂, M)` over `A`,
then `N` is finite. -/
theorem Interpretation.finite_of_finite [Finite M] (I : Interpretation L₁ N L₂ M A) :
    Finite N :=
  Finite.of_surjective I.coord I.surjective_coord

/-- An infinite structure `N` is not interpretable in a finite structure `M` over any parameter set
`A : Set M`. -/
theorem not_isInterpretableIn_of_finite_of_infinite [Finite M] [Infinite N] (A : Set M) :
    ¬ IsInterpretableIn L₁ N L₂ M A := fun ⟨I⟩ ↦
  let _ : Finite N := I.finite_of_finite; not_finite N

/-- An infinite structure `N` is not $\emptyset$-interpretable in a finite structure `M`. -/
theorem not_emptyInterpretable_of_finite_of_infinite [Finite M] [Infinite N] :
    ¬ EmptyInterpretable L₁ N L₂ M := by
  rw [emptyInterpretable_iff_isInterpretableIn]
  exact not_isInterpretableIn_of_finite_of_infinite (∅ : Set M)

/-- An infinite structure `N` is not interpretable with parameters in a finite structure `M`. -/
theorem not_interpretable_of_finite_of_infinite [Finite M] [Infinite N] :
    ¬ Interpretable L₁ N L₂ M := by
  rw [interpretable_iff_exists_isInterpretableIn]
  rintro ⟨A, hA⟩; exact not_isInterpretableIn_of_finite_of_infinite A hA

/-- If a parameter-free interpretation `I` of `(L₁, N)` in `(L₂, M)` has a non-injective coordinate
map, then right-composing `I` with `Interpretation.id L₂ M` also has a non-injective coordinate
map. -/
theorem Interpretation.not_injective_comp_id_coord
    {I : Interpretation L₁ N L₂ M (∅ : Set M)} (hI : ¬ Function.Injective I.coord) :
    ¬ Function.Injective (I.comp (Interpretation.id L₂ M)).coord := by
  refine fun hinj ↦ hI fun u₁ u₂ heq ↦ ?_
  have hblk (u : {v : Fin I.dim → M // I.domainFormula.Realize v}) (r : Fin I.dim) :
      ((Interpretation.id L₂ M).liftParams (∅ : Set M)).domainFormula.Realize
        (fun s ↦ u.val (finProdFinEquiv.symm (finProdFinEquiv (r, s))).1) :=
    (LHom.realize_onFormula _ _).mpr (Formula.realize_top.mpr trivial)
  have hcoord (u : {v : Fin I.dim → M // I.domainFormula.Realize v}) (r : Fin I.dim) :
      ((Interpretation.id L₂ M).liftParams (∅ : Set M)).coord ⟨_, hblk u r⟩ = u.val r :=
    (Interpretation.liftParams_coord (∅ : Set M) (Interpretation.id L₂ M) _).trans <|
      (Interpretation.id_coord _).trans <|
        congrArg u.val
          (congrArg Prod.fst (_root_.Equiv.symm_apply_apply finProdFinEquiv (r, (0 : Fin 1))))
  have hdom (u : {v : Fin I.dim → M // I.domainFormula.Realize v}) :
      (I.comp (Interpretation.id L₂ M)).domainFormula.Realize
        (fun idx ↦ u.val (finProdFinEquiv.symm idx).1) :=
    (realize_compEmptyDomainFormula_iff I.toEmptyOnWithConstants
      ((Interpretation.id L₂ M).liftParams (∅ : Set M)) _).mpr
      ⟨hblk u, (LHom.realize_onFormula _ I.domainFormula).mpr
        (Eq.mpr (congrArg I.domainFormula.Realize (funext (hcoord u))) u.property)⟩
  have hval (u : {v : Fin I.dim → M // I.domainFormula.Realize v}) :
      (I.comp (Interpretation.id L₂ M)).coord ⟨_, hdom u⟩ = I.coord u :=
    (Interpretation.comp_coord I (Interpretation.id L₂ M) ⟨_, hdom u⟩).trans <|
      (Interpretation.toEmptyOnWithConstants_coord I _).trans <|
        congrArg I.coord (Subtype.ext (funext (hcoord u)))
  have hfun := congrArg Subtype.val (hinj ((hval u₁).trans (heq.trans (hval u₂).symm)))
  ext r
  have hr := congrFun hfun (finProdFinEquiv (r, (0 : Fin 1)))
  have hl : (finProdFinEquiv.symm (finProdFinEquiv (r, (0 : Fin 1)))).1 = r :=
    congrArg Prod.fst (_root_.Equiv.symm_apply_apply finProdFinEquiv (r, (0 : Fin 1)))
  exact (congrArg u₁.val hl).symm.trans (hr.trans (congrArg u₂.val hl))

end FirstOrder.Language
end CardinalityBounds
section ConcreteTransitivityWitnesses
open FirstOrder FirstOrder.Language
namespace FirstOrder.Language
attribute [local instance] Language.orderStructure _root_.FirstOrder.Ring.compatibleRingOfRing

/-- Canonical parameter-free $1$-dimensional quotient interpretation of `ZMod 3` in `ZMod 9` over
`Language.ring` with kernel relation `3 * x₀ = 3 * x₁` and coordinate map
`ZMod.castHom (⟨3, rfl⟩ : 3 ∣ 9) (ZMod 3)`. -/
noncomputable def zmodThreeNineInterpretation :
    Interpretation Language.ring (ZMod 3) Language.ring (ZMod 9) (∅ : Set (ZMod 9)) :=
  let φ : ZMod 9 →+* ZMod 3 := ZMod.castHom (⟨3, rfl⟩ : 3 ∣ 9) (ZMod 3)
  let t3 : ∀ α : Type, Language.ring.Term α := fun α ↦ (1 : Language.ring.Term α) + 1 + 1
  have ht3 : ∀ (α : Type) (v : α → ZMod 9), (t3 α).realize v = (3 : ZMod 9) := fun α v ↦ by
    simp only [t3, _root_.FirstOrder.Ring.realize_add, _root_.FirstOrder.Ring.realize_one]; decide
  have hker : ∀ a b : ZMod 9, (3 : ZMod 9) * a = 3 * b ↔ φ a = φ b := by decide
  have hfun : ∀ {l : ℕ} (f : Language.ring.Functions l) (zs : Fin l → ZMod 9),
      φ (Structure.funMap f zs) = Structure.funMap f (φ ∘ zs) := fun f zs ↦ by
    cases f <;> simp [φ]
  Interpretation.ofAtomic 1 ⊤
    ((Language.ring.lhomWithConstants (∅ : Set (ZMod 9))).onFormula
      (Term.equal (t3 (Fin 1 ⊕ Fin 1) * Term.var (Sum.inl 0))
        (t3 (Fin 1 ⊕ Fin 1) * Term.var (Sum.inr 0))))
    (fun x ↦ φ (x.val 0))
    (fun b ↦ let ⟨a, ha⟩ := ZMod.castHom_surjective (⟨3, rfl⟩ : 3 ∣ 9) b
      ⟨⟨fun _ ↦ a, Formula.realize_top.mpr trivial⟩, ha⟩)
    (fun x y ↦ by
      simp only [LHom.realize_onFormula, Formula.realize_equal, _root_.FirstOrder.Ring.realize_mul,
        ht3, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
      exact hker (x.val 0) (y.val 0))
    (fun {l} f ↦ (Language.ring.lhomWithConstants (∅ : Set (ZMod 9))).onFormula
      (Term.equal (t3 ((Fin l × Fin 1) ⊕ Fin 1) * Term.func f (fun i ↦ Term.var (Sum.inl (i, 0))))
        (t3 ((Fin l × Fin 1) ⊕ Fin 1) * Term.var (Sum.inr 0))))
    (fun {l} f x y ↦ by
      simp only [LHom.realize_onFormula, Formula.realize_equal, _root_.FirstOrder.Ring.realize_mul,
        ht3, Term.realize_func, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
      exact (hker _ _).trans (by rw [hfun]; rfl))
    (fun R ↦ R.elim) (fun R ↦ R.elim)

/-- The tuple dimension of `zmodThreeNineInterpretation` is `1`. -/
@[simp, grind =] theorem zmodThreeNineInterpretation_dim :
    zmodThreeNineInterpretation.dim = 1 := rfl

/-- The domain formula of `zmodThreeNineInterpretation` is `⊤`. -/
@[simp, grind =] theorem zmodThreeNineInterpretation_domainFormula :
    zmodThreeNineInterpretation.domainFormula = ⊤ := rfl

/-- The coordinate map of `zmodThreeNineInterpretation` reduces `x.1 0 : ZMod 9` modulo `3`. -/
@[simp, grind =] theorem zmodThreeNineInterpretation_coord
    (x : {v : Fin 1 → ZMod 9 //
      (⊤ : Language.ring[[(∅ : Set (ZMod 9))]].Formula (Fin 1)).Realize v}) :
    zmodThreeNineInterpretation.coord x = ZMod.castHom (⟨3, rfl⟩ : 3 ∣ 9) (ZMod 3) (x.val 0) := rfl

/-- The coordinate map of `zmodThreeNineInterpretation` is not injective (`0` and `3` in `ZMod 9`
have the same image in `ZMod 3`). -/
theorem not_injective_zmodThreeNineInterpretation_coord :
    ¬ Function.Injective zmodThreeNineInterpretation.coord := by
  intro hinj
  have h03 :
      zmodThreeNineInterpretation.coord ⟨fun _ ↦ 0, Formula.realize_top.mpr trivial⟩ =
        zmodThreeNineInterpretation.coord ⟨fun _ ↦ 3, Formula.realize_top.mpr trivial⟩ := by
    decide
  have heq : (0 : ZMod 9) = 3 :=
    congrFun (congrArg Subtype.val (hinj h03)) ⟨0, by simp⟩
  revert heq; decide

/-- Over `Language.ring`, the full composition of `zmodThreeNineInterpretation` with
`Interpretation.id Language.ring (ZMod 9)` has a non-injective coordinate map. -/
theorem not_injective_comp_id_zmod_nine_three :
    ¬ Function.Injective
      (zmodThreeNineInterpretation.comp (Interpretation.id Language.ring (ZMod 9))).coord :=
  Interpretation.not_injective_comp_id_coord not_injective_zmodThreeNineInterpretation_coord

/-- Over `Language.ring`, `ZMod 3` is interpretable in `ZMod 9` over every parameter set
`A : Set (ZMod 9)`. -/
theorem isInterpretableIn_zmod_three_zmod_nine (A : Set (ZMod 9)) :
    IsInterpretableIn Language.ring (ZMod 3) Language.ring (ZMod 9) A :=
  IsInterpretableIn.of_emptyInterpretable ⟨zmodThreeNineInterpretation⟩ A

/-- Over `Language.order`, the infinite linear order `ℕ` is not interpretable in `Fin 3` over any
parameter set `A : Set (Fin 3)`. -/
theorem not_isInterpretableIn_nat_fin_three (A : Set (Fin 3)) :
    ¬ IsInterpretableIn Language.order ℕ Language.order (Fin 3) A :=
  not_isInterpretableIn_of_finite_of_infinite A

/-- Over `Language.order`, the infinite linear order `ℕ` is not $\emptyset$-interpretable in
`Fin 3`. -/
theorem not_emptyInterpretable_nat_fin_three :
    ¬ EmptyInterpretable Language.order ℕ Language.order (Fin 3) :=
  not_emptyInterpretable_of_finite_of_infinite

/-- Over `Language.order`, the infinite linear order `ℕ` is not interpretable with parameters in
`Fin 3`. -/
theorem not_interpretable_nat_fin_three :
    ¬ Interpretable Language.order ℕ Language.order (Fin 3) :=
  not_interpretable_of_finite_of_infinite

/-- In `Language.ring`, there exist nontrivial rings `N` and `M` and a parameter-free
interpretation `I` of `N` in `M` such that the coordinate map of `I.comp (Interpretation.id _ M)`
is not injective. -/
theorem Interpretation.exists_nontrivial_comp :
    ∃ (N M : Type) (_ : Nontrivial N) (_ : Nontrivial M)
      (_ : Language.ring.Structure N) (_ : Language.ring.Structure M)
      (I : Interpretation Language.ring N Language.ring M (∅ : Set M)),
      ¬ Function.Injective (I.comp (Interpretation.id Language.ring M)).coord :=
  ⟨ZMod 3, ZMod 9, ⟨⟨0, 1, by decide⟩⟩, ⟨⟨0, 1, by decide⟩⟩, inferInstance, inferInstance,
    zmodThreeNineInterpretation, not_injective_comp_id_zmod_nine_three⟩

end FirstOrder.Language
end ConcreteTransitivityWitnesses
