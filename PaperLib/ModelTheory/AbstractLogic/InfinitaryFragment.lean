module

public import PaperLib.ModelTheory.AbstractLogic.Regular.Defs
public import Mathlib.SetTheory.Cardinal.Regular
public import TauCeti.ModelTheory.Infinitary.Subst.Bounds
public import TauCeti.ModelTheory.Infinitary.Theory
public import TauCeti.ModelTheory.LanguageMap

/-!
# The $\mathcal{L}_{\kappa\omega}$ Infinitary Fragment, $L_{\infty\omega}$ Theories, and Diagrams

Defines the $\mathcal{L}_{\kappa\omega}$ syntactic fragment `BoundedFormulaInf.IsInfFormula` inside
`FirstOrder.Language.BoundedFormulaInf`, generic $L_{\infty\omega}$ theories
`FirstOrder.Language.TheoryInf` at an arbitrary branching index type `ι`, the bundled abstract
logic `AbstractLogic.infFragment` for $\mathcal{L}_{\mu\omega}$, and the abstract diagram
`AbstractLogic.diagTheory` of an `L`-structure `M` over `L[[M]]`.

## Main declarations

- `FirstOrder.Language.BoundedFormulaInf.IsInfFormula`: inductive $\mathcal{L}_{\kappa\omega}$
  fragment of `L.BoundedFormulaInf ι α n` (atomic formulas, negation, universal quantification, and
  infinitary disjunctions/conjunctions with `< κ`-sized branch range), closed under monotonicity in
  `κ`, `substBounds`, `inst`, `exs`, and `LHom.onBoundedFormulaInf`.
- `FirstOrder.Language.TheoryInf`, `TheoryInf.Model`, `TheoryInf.IsSatisfiableIn`,
  `TheoryInf.IsSatisfiable`: generic $L_{\infty\omega}$ theories over `ι` and their satisfaction
  API.
- `FirstOrder.Language.AbstractLogic.infFragment`: the abstract logic $\mathcal{L}_{\mu\omega}$
  with branching carrier `ι` and `< μ`-sized conjunctions/disjunctions, equipped with
  `instIsNegationClosedInfFragment`.
- `FirstOrder.Language.AbstractLogic.diagTheory`: the complete `ℒ`-diagram
  $\mathrm{Diag}_{\mathcal{L}}(M)$ over `L[[M]]`, with `mem_diagTheory_iff` and
  `modelsTheory_diagTheory_self`.

## References

* Edgar A. Valenzuela Nuncio, *Compactness via Consistency Properties*, arXiv:2609.26509 (2026)
  (source licensed under CC BY 4.0).
-/

public section

universe u v u' v' uι uκ uμ uα w s

namespace FirstOrder.Language

open Cardinal

namespace BoundedFormulaInf

section IsInfFormula

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}

/-- The $\mathcal{L}_{\kappa\omega}$ syntactic fragment of `L.BoundedFormulaInf ι α n`: atomic
equations and relations, syntactic negations `φ.not`, universal quantifications `φ.all`, and
infinitary disjunctions and conjunctions whose branch image has cardinality strictly less than
`κ`. -/
inductive IsInfFormula (κ : Cardinal.{uκ}) :
    ∀ {n : ℕ}, L.BoundedFormulaInf ι α n → Prop
  /-- Equality of terms lies in $\mathcal{L}_{\kappa\omega}$. -/
  | equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : IsInfFormula κ (equal t₁ t₂)
  /-- Atomic relational formulas lie in $\mathcal{L}_{\kappa\omega}$. -/
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      IsInfFormula κ (rel R ts)
  /-- Syntactic negation preserves $\mathcal{L}_{\kappa\omega}$. -/
  | not {n : ℕ} {φ : L.BoundedFormulaInf ι α n} :
      IsInfFormula κ φ → IsInfFormula κ φ.not
  /-- Universal quantification preserves $\mathcal{L}_{\kappa\omega}$. -/
  | all {n : ℕ} {φ : L.BoundedFormulaInf ι α (n + 1)} :
      IsInfFormula κ φ → IsInfFormula κ φ.all
  /-- Infinitary disjunction over `< κ` distinct disjuncts preserves
  $\mathcal{L}_{\kappa\omega}$. -/
  | iSup {n : ℕ} {φs : ι → L.BoundedFormulaInf ι α n} :
      (∀ i, IsInfFormula κ (φs i)) →
      Cardinal.lift.{uκ, max u v uα uι} #(Set.range φs) <
        Cardinal.lift.{max u v uα uι, uκ} κ →
      IsInfFormula κ (.iSup φs)
  /-- Infinitary conjunction over `< κ` distinct conjuncts preserves
  $\mathcal{L}_{\kappa\omega}$. -/
  | iInf {n : ℕ} {φs : ι → L.BoundedFormulaInf ι α n} :
      (∀ i, IsInfFormula κ (φs i)) →
      Cardinal.lift.{uκ, max u v uα uι} #(Set.range φs) <
        Cardinal.lift.{max u v uα uι, uκ} κ →
      IsInfFormula κ (.iInf φs)

section IsInfFormulaAPI

variable {κ : Cardinal.{uκ}} {n : ℕ}

/-- Primitive `falsum` is excluded from Keisler's negation-primitive $\mathcal{L}_{\kappa\omega}$
fragment (`¬ ∀ x, x = x` serves as derived falsehood). -/
@[simp]
theorem not_isInfFormula_falsum : ¬ IsInfFormula κ (.falsum : L.BoundedFormulaInf ι α n) := by
  intro h; cases h

@[simp]
theorem isInfFormula_equal (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    IsInfFormula κ (equal t₁ t₂ : L.BoundedFormulaInf ι α n) :=
  .equal t₁ t₂

@[simp]
theorem isInfFormula_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    IsInfFormula κ (rel R ts : L.BoundedFormulaInf ι α n) :=
  .rel R ts

@[simp]
theorem isInfFormula_not_iff {φ : L.BoundedFormulaInf ι α n} :
    IsInfFormula κ φ.not ↔ IsInfFormula κ φ := by
  refine ⟨fun h ↦ ?_, IsInfFormula.not⟩
  cases h with
  | not hφ => exact hφ

@[simp]
theorem isInfFormula_all_iff {φ : L.BoundedFormulaInf ι α (n + 1)} :
    IsInfFormula κ φ.all ↔ IsInfFormula κ φ := by
  refine ⟨fun h ↦ ?_, IsInfFormula.all⟩
  cases h with
  | all hφ => exact hφ

@[simp]
theorem isInfFormula_ex_iff {φ : L.BoundedFormulaInf ι α (n + 1)} :
    IsInfFormula κ φ.ex ↔ IsInfFormula κ φ := by
  rw [show φ.ex = φ.not.all.not from rfl, isInfFormula_not_iff, isInfFormula_all_iff,
    isInfFormula_not_iff]

@[simp]
theorem isInfFormula_iSup_iff {φs : ι → L.BoundedFormulaInf ι α n} :
    IsInfFormula κ (.iSup φs) ↔
      (∀ i, IsInfFormula κ (φs i)) ∧
        Cardinal.lift.{uκ, max u v uα uι} #(Set.range φs) <
          Cardinal.lift.{max u v uα uι, uκ} κ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ .iSup h1 h2⟩
  cases h with
  | iSup h1 h2 => exact ⟨h1, h2⟩

@[simp]
theorem isInfFormula_iInf_iff {φs : ι → L.BoundedFormulaInf ι α n} :
    IsInfFormula κ (.iInf φs) ↔
      (∀ i, IsInfFormula κ (φs i)) ∧
        Cardinal.lift.{uκ, max u v uα uι} #(Set.range φs) <
          Cardinal.lift.{max u v uα uι, uκ} κ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ .iInf h1 h2⟩
  cases h with
  | iInf h1 h2 => exact ⟨h1, h2⟩

/-- Every atomic formula belongs to `IsInfFormula κ`. -/
theorem IsInfFormula.of_isAtomic {φ : L.BoundedFormulaInf ι α n} (hφ : φ.IsAtomic) :
    IsInfFormula κ φ := by
  cases hφ with
  | equal t₁ t₂ => exact .equal t₁ t₂
  | rel R ts => exact .rel R ts

private theorem lift_range_lt_of_lift_le {A : Type w} {κ₁ : Cardinal.{uκ}} {κ₂ : Cardinal.{uμ}}
    (h : Cardinal.lift.{uκ, w} #A < Cardinal.lift.{w, uκ} κ₁)
    (hle : Cardinal.lift.{uμ, uκ} κ₁ ≤ Cardinal.lift.{uκ, uμ} κ₂) :
    Cardinal.lift.{uμ, w} #A < Cardinal.lift.{w, uμ} κ₂ := by
  have h1 : Cardinal.lift.{uμ, max w uκ} (Cardinal.lift.{uκ, w} #A) <
      Cardinal.lift.{uμ, max w uκ} (Cardinal.lift.{w, uκ} κ₁) :=
    Cardinal.lift_lt.mpr h
  have h2 : Cardinal.lift.{w, max uκ uμ} (Cardinal.lift.{uμ, uκ} κ₁) ≤
      Cardinal.lift.{w, max uκ uμ} (Cardinal.lift.{uκ, uμ} κ₂) :=
    Cardinal.lift_le.mpr hle
  simp only [Cardinal.lift_lift] at h1 h2
  have hgoal :
      Cardinal.lift.{uκ, max w uμ} (Cardinal.lift.{uμ, w} #A) <
        Cardinal.lift.{uκ, max w uμ} (Cardinal.lift.{w, uμ} κ₂) := by
    simpa only [Cardinal.lift_lift] using h1.trans_le h2
  exact Cardinal.lift_lt.mp hgoal

/-- Monotonicity of `IsInfFormula` in the branching bound `κ`. -/
theorem IsInfFormula.mono {μ : Cardinal.{uμ}}
    (hle : Cardinal.lift.{uμ, uκ} κ ≤ Cardinal.lift.{uκ, uμ} μ)
    {φ : L.BoundedFormulaInf ι α n} (hφ : IsInfFormula κ φ) :
    IsInfFormula μ φ := by
  induction hφ with
  | equal t₁ t₂ => exact .equal t₁ t₂
  | rel R ts => exact .rel R ts
  | not _ ih => exact .not ih
  | all _ ih => exact .all ih
  | iSup _ hcard ih => exact .iSup ih (lift_range_lt_of_lift_le hcard hle)
  | iInf _ hcard ih => exact .iInf ih (lift_range_lt_of_lift_le hcard hle)

/-- Bound substitution preserves membership in the $\mathcal{L}_{\kappa\omega}$ fragment. -/
theorem IsInfFormula.substBounds {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k))
    {φ : L.BoundedFormulaInf ι α m} (hφ : IsInfFormula κ φ) :
    IsInfFormula κ (substBounds σ φ) := by
  induction hφ generalizing k with
  | equal t₁ t₂ => rw [substBounds_equal]; exact .equal _ _
  | rel R ts => rw [substBounds_rel]; exact .rel R _
  | not _ ih => rw [substBounds_not]; exact .not (ih σ)
  | all _ ih => rw [substBounds_all]; exact .all (ih _)
  | @iSup _ φs _ hcard ih =>
    rw [substBounds_iSup]
    refine .iSup (fun i ↦ ih i σ) ?_
    have hsub : Set.range (fun i ↦ BoundedFormulaInf.substBounds σ (φs i)) =
        BoundedFormulaInf.substBounds σ '' Set.range φs := by
      ext x; simp
    rw [hsub]
    exact (Cardinal.lift_le.mpr Cardinal.mk_image_le).trans_lt hcard
  | @iInf _ φs _ hcard ih =>
    rw [substBounds_iInf]
    refine .iInf (fun i ↦ ih i σ) ?_
    have hsub : Set.range (fun i ↦ BoundedFormulaInf.substBounds σ (φs i)) =
        BoundedFormulaInf.substBounds σ '' Set.range φs := by
      ext x; simp
    rw [hsub]
    exact (Cardinal.lift_le.mpr Cardinal.mk_image_le).trans_lt hcard

/-- Instantiating the single bound variable preserves $\mathcal{L}_{\kappa\omega}$ membership. -/
theorem IsInfFormula.inst {φ : L.BoundedFormulaInf ι α 1} (hφ : IsInfFormula κ φ)
    (t : L.Term (α ⊕ Fin 0)) : IsInfFormula κ (φ.inst t) := by
  rw [inst_def]
  exact hφ.substBounds _

/-- Iterated existential closure `φ.exs` preserves $\mathcal{L}_{\kappa\omega}$ membership. -/
theorem IsInfFormula.exs : ∀ {m : ℕ} {φ : L.BoundedFormulaInf ι α m},
    IsInfFormula κ φ → IsInfFormula κ φ.exs
  | 0, _, h => by rw [exs_zero]; exact h
  | _ + 1, _, h => by rw [exs_succ]; exact (isInfFormula_ex_iff.mpr h).exs

private theorem lift_mk_image_range_lt {A : Type w} {B : Type s} (f : ι → A) (g : A → B)
    (hcard : Cardinal.lift.{uκ, w} #(Set.range f) < Cardinal.lift.{w, uκ} κ) :
    Cardinal.lift.{uκ, s} #(Set.range fun i ↦ g (f i)) < Cardinal.lift.{s, uκ} κ := by
  have hsub : Set.range (fun i ↦ g (f i)) = g '' Set.range f := by ext x; simp
  rw [hsub]
  have h : Cardinal.lift.{w, s} #(g '' Set.range f) ≤ Cardinal.lift.{s, w} #(Set.range f) :=
    Cardinal.mk_image_le_lift
  have h' :
      Cardinal.lift.{uκ, max w s} (Cardinal.lift.{w, s} #(g '' Set.range f)) ≤
        Cardinal.lift.{uκ, max w s} (Cardinal.lift.{s, w} #(Set.range f)) :=
    Cardinal.lift_le.mpr h
  have hlt :
      Cardinal.lift.{s, max w uκ} (Cardinal.lift.{uκ, w} #(Set.range f)) <
        Cardinal.lift.{s, max w uκ} (Cardinal.lift.{w, uκ} κ) :=
    Cardinal.lift_lt.mpr hcard
  simp only [Cardinal.lift_lift] at h' hlt
  have hgoal :
      Cardinal.lift.{w, max s uκ} (Cardinal.lift.{uκ, s} #(g '' Set.range f)) <
        Cardinal.lift.{w, max s uκ} (Cardinal.lift.{s, uκ} κ) := by
    simpa only [Cardinal.lift_lift] using h'.trans_lt hlt
  exact Cardinal.lift_lt.mp hgoal

/-- Signature homomorphisms preserve $\mathcal{L}_{\kappa\omega}$ membership. -/
theorem IsInfFormula.onBoundedFormulaInf {L' : Language.{u', v'}} (g : L →ᴸ L')
    {φ : L.BoundedFormulaInf ι α n} (hφ : IsInfFormula κ φ) :
    IsInfFormula κ (g.onBoundedFormulaInf φ) := by
  induction hφ with
  | equal t₁ t₂ => rw [LHom.onBoundedFormulaInf_equal]; exact .equal _ _
  | rel R ts => rw [LHom.onBoundedFormulaInf_rel]; exact .rel _ _
  | not _ ih => rw [LHom.onBoundedFormulaInf_not]; exact .not ih
  | all _ ih => rw [LHom.onBoundedFormulaInf_all]; exact .all ih
  | iSup _ hcard ih =>
    rw [LHom.onBoundedFormulaInf_iSup]
    exact .iSup ih (lift_mk_image_range_lt _ g.onBoundedFormulaInf hcard)
  | iInf _ hcard ih =>
    rw [LHom.onBoundedFormulaInf_iInf]
    exact .iInf ih (lift_mk_image_range_lt _ g.onBoundedFormulaInf hcard)

end IsInfFormulaAPI

end IsInfFormula

end BoundedFormulaInf

/-! ### Generic $L_{\infty\omega}$ Theories and Satisfiability -/

/-- An $L_{\infty\omega}$ theory over branching index type `ι`: a set of `L.SentenceInf ι`. -/
abbrev TheoryInf (L : Language.{u, v}) (ι : Type uι) : Type (max u v uι) :=
  Set (L.SentenceInf ι)

namespace TheoryInf

variable {L : Language.{u, v}} {ι : Type uι}

/-- An `L`-structure `M` models `T : L.TheoryInf ι` when it realizes every sentence in `T`. -/
def Model (T : L.TheoryInf ι) (M : Type w) [L.Structure M] : Prop :=
  ∀ φ ∈ T, SentenceInf.Realize φ M

/-- Definitional unfolding of `TheoryInf.Model`. -/
theorem model_def (T : L.TheoryInf ι) (M : Type w) [L.Structure M] :
    T.Model M ↔ ∀ φ ∈ T, SentenceInf.Realize φ M :=
  Iff.rfl

@[simp, grind =]
theorem model_iff {T : L.TheoryInf ι} {M : Type w} [L.Structure M] :
    T.Model M ↔ ∀ φ ∈ T, SentenceInf.Realize φ M :=
  Iff.rfl

/-- Extract realization of a single member sentence from `T.Model M`. -/
theorem Model.realize_of_mem {T : L.TheoryInf ι} {M : Type w} [L.Structure M]
    (h : T.Model M) {φ : L.SentenceInf ι} (hφ : φ ∈ T) :
    SentenceInf.Realize φ M :=
  h φ hφ

/-- Subtheories of a theory modeled by `M` are also modeled by `M`. -/
theorem Model.mono {T T' : L.TheoryInf ι} {M : Type w} [L.Structure M]
    (h : T'.Model M) (hT : T ⊆ T') : T.Model M :=
  fun φ hφ ↦ h φ (hT hφ)

/-- Every `L`-structure models the empty theory. -/
theorem model_empty {M : Type w} [L.Structure M] : (∅ : L.TheoryInf ι).Model M :=
  fun _ h ↦ h.elim

/-- `M` models `T ∪ T'` iff `M` models both `T` and `T'`. -/
theorem model_union_iff {T T' : L.TheoryInf ι} {M : Type w} [L.Structure M] :
    (T ∪ T').Model M ↔ T.Model M ∧ T'.Model M := by
  simp only [model_iff, Set.mem_union, or_imp, forall_and]

/-- `M` models `insert φ T` iff `M` realizes `φ` and models `T`. -/
theorem model_insert_iff {T : L.TheoryInf ι} {M : Type w} [L.Structure M] {φ : L.SentenceInf ι} :
    (insert φ T).Model M ↔ SentenceInf.Realize φ M ∧ T.Model M := by
  simp only [model_iff, Set.mem_insert_iff, forall_eq_or_imp]

/-- `M` models `{φ}` iff `M` realizes `φ`. -/
theorem model_singleton_iff {M : Type w} [L.Structure M] {φ : L.SentenceInf ι} :
    ({φ} : L.TheoryInf ι).Model M ↔ SentenceInf.Realize φ M := by
  simp only [model_iff, Set.mem_singleton_iff, forall_eq]

/-- No theory having a model contains both a sentence and its syntactic negation. -/
theorem Model.not_notMem {T : L.TheoryInf ι} {M : Type w} [L.Structure M]
    (h : T.Model M) {φ : L.SentenceInf ι} (hφ : φ ∈ T) : φ.not ∉ T :=
  fun hn ↦ SentenceInf.realize_not.1 (h.realize_of_mem hn) (h.realize_of_mem hφ)

/-- A theory `T : L.TheoryInf ι` is satisfiable in `Type w` when it admits a nonempty model in
`Type w`. -/
def IsSatisfiableIn (T : L.TheoryInf ι) : Prop :=
  ∃ (M : Type w) (_ : L.Structure M), Nonempty M ∧ T.Model M

/-- Definitional unfolding of `TheoryInf.IsSatisfiableIn`. -/
theorem isSatisfiableIn_def (T : L.TheoryInf ι) :
    IsSatisfiableIn.{u, v, uι, w} T ↔
      ∃ (M : Type w) (_ : L.Structure M), Nonempty M ∧ T.Model M :=
  Iff.rfl

@[simp, grind =]
theorem isSatisfiableIn_iff {T : L.TheoryInf ι} :
    IsSatisfiableIn.{u, v, uι, w} T ↔
      ∃ (M : Type w) (_ : L.Structure M), Nonempty M ∧ T.Model M :=
  Iff.rfl

/-- Standard universe satisfiability (`Type (max u v)`) matching `Theory.IsSatisfiable`. -/
abbrev IsSatisfiable (T : L.TheoryInf ι) : Prop :=
  IsSatisfiableIn.{u, v, uι, max u v} T

/-- Every subtheory of a satisfiable theory is satisfiable in the same model universe. -/
theorem IsSatisfiableIn.mono {T T' : L.TheoryInf ι}
    (h : IsSatisfiableIn.{u, v, uι, w} T') (hT : T ⊆ T') :
    IsSatisfiableIn.{u, v, uι, w} T := by
  obtain ⟨M, S, hne, hM⟩ := (isSatisfiableIn_iff).mp h
  exact (isSatisfiableIn_iff).mpr ⟨M, S, hne, hM.mono hT⟩

/-- Lifting a nonempty model along `ULift` preserves satisfiability in the lifted universe. -/
theorem Model.isSatisfiableIn_ulift {T : L.TheoryInf ι} {M : Type w} [L.Structure M] [Nonempty M]
    (h : T.Model M) : IsSatisfiableIn.{u, v, uι, max w u'} T := by
  let e : M ≃ ULift.{u'} M := Equiv.ulift.symm
  let : L.Structure (ULift.{u'} M) := e.inducedStructure
  refine (isSatisfiableIn_iff).mpr ⟨ULift.{u'} M, inferInstance, inferInstance, fun φ hφ ↦ ?_⟩
  exact (StrongHomClass.realize_sentenceInf e.inducedStructureEquiv φ).mp (h.realize_of_mem hφ)

end TheoryInf

/-! ### Bundled Abstract Logic `infFragment` and Abstract Diagrams -/

namespace AbstractLogic

section InfFragment

/-- The infinitary fragment abstract logic $\mathcal{L}_{\mu\omega}$ with branching carrier `ι` and
`< μ`-sized conjunctions and disjunctions. -/
@[expose]
def infFragment.{u₁, v₁, w₁, uμ₁, uι₁} (μ : Cardinal.{uμ₁}) (ι : Type uι₁) :
    AbstractLogic.{u₁, v₁, w₁, max u₁ v₁ uι₁} where
  Sentence L := {φ : L.SentenceInf ι // BoundedFormulaInf.IsInfFormula μ φ}
  onSentence g φ := ⟨g.onBoundedFormulaInf φ.val, φ.property.onBoundedFormulaInf g⟩
  onSentence_id φ := Subtype.ext (LHom.id_onBoundedFormulaInf φ.val)
  onSentence_comp h g φ := Subtype.ext (LHom.comp_onBoundedFormulaInf h g φ.val)
  Realize M := fun φ ↦ SentenceInf.Realize φ.val M
  realize_onSentence := fun g _ _ _ _ φ ↦ LHom.realize_sentenceInf_onBoundedFormulaInf g φ.val
  realize_equiv := fun ⟨e⟩ φ ↦ StrongHomClass.realize_sentenceInf e φ.val

variable {μ : Cardinal.{uμ}} {ι : Type uι} {L L' : Language.{u, v}}

@[simp, grind =]
theorem infFragment_sentence (μ : Cardinal.{uμ}) (ι : Type uι) (L : Language.{u, v}) :
    (AbstractLogic.infFragment.{u, v, w, uμ, uι} μ ι).Sentence L =
      {φ : L.SentenceInf ι // BoundedFormulaInf.IsInfFormula μ φ} :=
  rfl

@[simp, grind =]
theorem infFragment_onSentence_coe (g : L →ᴸ L')
    (φ : (AbstractLogic.infFragment.{u, v, w, uμ, uι} μ ι).Sentence L) :
    ((AbstractLogic.infFragment.{u, v, w, uμ, uι} μ ι).onSentence g φ).val =
      g.onBoundedFormulaInf φ.val :=
  rfl

@[simp, grind =]
theorem infFragment_realize (M : Type w) [L.Structure M]
    (φ : (AbstractLogic.infFragment.{u, v, w, uμ, uι} μ ι).Sentence L) :
    (AbstractLogic.infFragment.{u, v, w, uμ, uι} μ ι).Realize M φ ↔ SentenceInf.Realize φ.val M :=
  Iff.rfl

/-- `AbstractLogic.infFragment μ ι` is negation-closed for every `μ` and `ι`. -/
instance instIsNegationClosedInfFragment (μ : Cardinal.{uμ}) (ι : Type uι) :
    (AbstractLogic.infFragment.{u, v, w, uμ, uι} μ ι).IsNegationClosed where
  exists_neg {L} φ :=
    let φ' : {ψ : L.SentenceInf ι // BoundedFormulaInf.IsInfFormula μ ψ} := φ
    let ψ : (AbstractLogic.infFragment.{u, v, w, uμ, uι} μ ι).Sentence L :=
        ⟨φ'.val.not, φ'.property.not⟩
    ⟨ψ, fun M _ ↦ by
      rw [infFragment_realize M ψ, infFragment_realize M φ, SentenceInf.realize_not]⟩

end InfFragment

section DiagTheory

/-- The `ℒ`-diagram $\mathrm{Diag}_{\mathcal{L}}(M)$ of an `L`-structure `M`: the complete
`ℒ`-theory over `L[[M]]` of the canonical expansion interpreting each constant `L.con m` as `m`. -/
def diagTheory (ℒ : AbstractLogic.{max u w, v, w, s}) {L : Language.{u, v}}
    (M : Type w) [L.Structure M] : ℒ.Theory (L[[M]]) :=
  @AbstractLogic.completeTheory ℒ (L[[M]]) M
    (@withConstantsStructure L M _ M (constantsOn.structure id))

/-- Definitional unfolding of `AbstractLogic.diagTheory`. -/
theorem diagTheory_def (ℒ : AbstractLogic.{max u w, v, w, s}) {L : Language.{u, v}}
    (M : Type w) [L.Structure M] :
    ℒ.diagTheory M = @AbstractLogic.completeTheory ℒ (L[[M]]) M
      (@withConstantsStructure L M _ M (constantsOn.structure id)) :=
  Set.ext fun _ ↦ Iff.rfl

@[simp, grind =]
theorem mem_diagTheory_iff {ℒ : AbstractLogic.{max u w, v, w, s}}
    {L : Language.{u, v}} (M : Type w) [L.Structure M] {φ : ℒ.Sentence (L[[M]])} :
    φ ∈ ℒ.diagTheory M ↔
      @AbstractLogic.Realize ℒ (L[[M]]) M
        (@withConstantsStructure L M _ M (constantsOn.structure id)) φ := by
  simp [diagTheory_def, completeTheory_def]

/-- Every `L`-structure `M`, expanded canonically to `L[[M]]`, models its own `ℒ`-diagram. -/
@[simp]
theorem modelsTheory_diagTheory_self (ℒ : AbstractLogic.{max u w, v, w, s})
    {L : Language.{u, v}} (M : Type w) [L.Structure M] :
    @AbstractLogic.ModelsTheory ℒ (L[[M]]) M
      (@withConstantsStructure L M _ M (constantsOn.structure id)) (ℒ.diagTheory M) :=
  @AbstractLogic.modelsTheory_completeTheory ℒ (L[[M]]) M
    (@withConstantsStructure L M _ M (constantsOn.structure id))

end DiagTheory

end AbstractLogic

end FirstOrder.Language
