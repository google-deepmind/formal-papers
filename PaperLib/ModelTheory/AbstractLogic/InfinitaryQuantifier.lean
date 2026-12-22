module

public import PaperLib.ModelTheory.AbstractLogic.InfinitaryFragment

/-!
# Infinitary Quantifier Logic $\mathcal{L}_{\mu\nu}$ and Embedding of $\mathcal{L}_{\mu\omega}$

Develops the syntax and semantics of block-quantifier infinitary logic $\mathcal{L}_{\infty\infty}$
(`FirstOrder.Language.InfQuantFormula`), its cardinality-bounded fragment $\mathcal{L}_{\mu\nu}$
(`InfQuantFormula.IsInfQuantFormula`), the bundled abstract logic `AbstractLogic.infQuant`, and the
semantics-preserving syntactic translation `BoundedFormulaInf.toInfQuant` witnessing
$\mathcal{L}_{\mu\omega} \le_{\mathrm{expr}} \mathcal{L}_{\mu\nu}$ for $1 < \nu$.

## Main declarations

- `FirstOrder.Language.InfQuantFormula`: formulas of $\mathcal{L}_{\infty\infty}$ over signature
  `L`, branching carrier `ι`, quantifier-block pool `γ`, and free-variable type `α`, with
  `InfQuantFormula.not`, `InfQuantFormula.Realize`, `InfQuantFormula.mapVar`, and
  `InfQuantFormula.onFormula`.
- `FirstOrder.Language.InfQuantFormula.IsInfQuantFormula`: the $\mathcal{L}_{\mu\nu}$ syntactic
  fragment with quantifier blocks `#S < ν` and conjunction/disjunction ranges `< μ`, closed under
  `mapVar` and `onFormula`.
- `FirstOrder.Language.AbstractLogic.infQuant`: the bundled abstract logic $\mathcal{L}_{\mu\nu}$,
  equipped with `instIsNegationClosedInfQuant`.
- `FirstOrder.Language.BoundedFormulaInf.toInfQuant`, `realize_toInfQuant`,
  `isInfQuantFormula_toInfQuant`, and
  `FirstOrder.Language.AbstractLogic.expressivelyLe_infFragment_infQuant`: translation from
  $\mathcal{L}_{\mu\omega}$ into $\mathcal{L}_{\mu\nu}$ when `1 < ν` and `Nonempty γ`.

## References

* Edgar A. Valenzuela Nuncio, *Compactness via Consistency Properties*, arXiv:2609.26509 (2026)
  (source licensed under CC BY 4.0).
-/

public section

universe u v u' v' u'' v'' w w' uι uγ uμ uν

namespace FirstOrder.Language

open Cardinal

/-! ### Formulas and Semantics of $\mathcal{L}_{\infty\infty}$ -/

/-- Formulas of the infinitary block-quantifier logic $\mathcal{L}_{\infty\infty}$ over signature
`L`, with conjunction/disjunction branching carrier `ι`, quantifier-block variable pool `γ`, and
free-variable type `α : Type uγ`. -/
inductive InfQuantFormula (L : Language.{u, v}) (ι : Type uι) (γ : Type uγ) :
    Type uγ → Type (max u v uι (uγ + 1)) where
  /-- The false formula. -/
  | falsum {α : Type uγ} : InfQuantFormula L ι γ α
  /-- Equality of two terms. -/
  | equal {α : Type uγ} (t₁ t₂ : L.Term α) : InfQuantFormula L ι γ α
  /-- A relation symbol applied to terms. -/
  | rel {α : Type uγ} {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term α) :
      InfQuantFormula L ι γ α
  /-- Material implication. -/
  | imp {α : Type uγ} (φ ψ : InfQuantFormula L ι γ α) : InfQuantFormula L ι γ α
  /-- Universal quantification over a block `S : Set γ` of fresh variables. -/
  | all {α : Type uγ} (S : Set γ) (φ : InfQuantFormula L ι γ (α ⊕ S)) :
      InfQuantFormula L ι γ α
  /-- Infinitary disjunction indexed by `ι`. -/
  | iSup {α : Type uγ} (φs : ι → InfQuantFormula L ι γ α) : InfQuantFormula L ι γ α
  /-- Infinitary conjunction indexed by `ι`. -/
  | iInf {α : Type uγ} (φs : ι → InfQuantFormula L ι γ α) : InfQuantFormula L ι γ α

namespace InfQuantFormula

section NegationAndSemantics

variable {L : Language.{u, v}} {ι : Type uι} {γ : Type uγ}

/-- Syntactic negation `φ.imp .falsum` in `InfQuantFormula`. -/
@[expose]
protected def not {α : Type uγ} (φ : InfQuantFormula L ι γ α) : InfQuantFormula L ι γ α :=
  φ.imp .falsum

/-- Definitional unfolding of `InfQuantFormula.not`. -/
theorem not_def {α : Type uγ} (φ : InfQuantFormula L ι γ α) : φ.not = φ.imp .falsum :=
  rfl

/-- Satisfaction of an `InfQuantFormula` in an `L`-structure `M` under free-variable valuation
`v : α → M`. -/
def Realize {M : Type w} [L.Structure M] :
    ∀ {α : Type uγ}, InfQuantFormula L ι γ α → (α → M) → Prop
  | _, .falsum, _ => False
  | _, .equal t₁ t₂, v => t₁.realize v = t₂.realize v
  | _, .rel R ts, v => Structure.RelMap R fun i ↦ (ts i).realize v
  | _, .imp φ ψ, v => Realize φ v → Realize ψ v
  | _, .all _ φ, v => ∀ x : _ → M, Realize φ (Sum.elim v x)
  | _, .iSup φs, v => ∃ i, Realize (φs i) v
  | _, .iInf φs, v => ∀ i, Realize (φs i) v

section RealizeAPI

variable {M : Type w} [L.Structure M] {α : Type uγ} {v : α → M}

@[simp] theorem realize_falsum :
    (falsum : InfQuantFormula L ι γ α).Realize v ↔ False :=
  Iff.rfl

@[simp] theorem realize_equal (t₁ t₂ : L.Term α) :
    (equal t₁ t₂ : InfQuantFormula L ι γ α).Realize v ↔ t₁.realize v = t₂.realize v :=
  Iff.rfl

@[simp] theorem realize_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term α) :
    (rel R ts : InfQuantFormula L ι γ α).Realize v ↔
      Structure.RelMap R fun i ↦ (ts i).realize v :=
  Iff.rfl

@[simp] theorem realize_imp (φ ψ : InfQuantFormula L ι γ α) :
    (φ.imp ψ).Realize v ↔ (φ.Realize v → ψ.Realize v) :=
  Iff.rfl

@[simp] theorem realize_not (φ : InfQuantFormula L ι γ α) :
    φ.not.Realize v ↔ ¬ φ.Realize v := by
  rw [not_def, realize_imp, realize_falsum]

@[simp] theorem realize_all (S : Set γ) (φ : InfQuantFormula L ι γ (α ⊕ S)) :
    (all S φ).Realize v ↔ ∀ x : S → M, φ.Realize (Sum.elim v x) :=
  Iff.rfl

@[simp] theorem realize_iSup (φs : ι → InfQuantFormula L ι γ α) :
    (iSup φs).Realize v ↔ ∃ i, (φs i).Realize v :=
  Iff.rfl

@[simp] theorem realize_iInf (φs : ι → InfQuantFormula L ι γ α) :
    (iInf φs).Realize v ↔ ∀ i, (φs i).Realize v :=
  Iff.rfl

end RealizeAPI

/-- Renames free variables of an `InfQuantFormula` along `f : α → β`. -/
@[expose]
def mapVar : ∀ {α β : Type uγ}, (α → β) →
    InfQuantFormula L ι γ α → InfQuantFormula L ι γ β
  | _, _, _, .falsum => .falsum
  | _, _, f, .equal t₁ t₂ => .equal (t₁.relabel f) (t₂.relabel f)
  | _, _, f, .rel R ts => .rel R fun i ↦ (ts i).relabel f
  | _, _, f, .imp φ ψ => (mapVar f φ).imp (mapVar f ψ)
  | _, _, f, .all S φ => .all S (mapVar (Sum.map f id) φ)
  | _, _, f, .iSup φs => .iSup fun i ↦ mapVar f (φs i)
  | _, _, f, .iInf φs => .iInf fun i ↦ mapVar f (φs i)

section MapVarAPI

variable {α β : Type uγ} (f : α → β)

@[simp] theorem mapVar_falsum :
    (falsum : InfQuantFormula L ι γ α).mapVar f = .falsum :=
  rfl

@[simp] theorem mapVar_equal (t₁ t₂ : L.Term α) :
    (equal t₁ t₂ : InfQuantFormula L ι γ α).mapVar f =
      .equal (t₁.relabel f) (t₂.relabel f) :=
  rfl

@[simp] theorem mapVar_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term α) :
    (rel R ts : InfQuantFormula L ι γ α).mapVar f = .rel R fun i ↦ (ts i).relabel f :=
  rfl

@[simp] theorem mapVar_imp (φ ψ : InfQuantFormula L ι γ α) :
    (φ.imp ψ).mapVar f = (φ.mapVar f).imp (ψ.mapVar f) :=
  rfl

@[simp] theorem mapVar_not (φ : InfQuantFormula L ι γ α) :
    φ.not.mapVar f = (φ.mapVar f).not := by
  simp [not_def]

@[simp] theorem mapVar_all (S : Set γ) (φ : InfQuantFormula L ι γ (α ⊕ S)) :
    (all S φ).mapVar f = .all S (φ.mapVar (Sum.map f id)) :=
  rfl

@[simp] theorem mapVar_iSup (φs : ι → InfQuantFormula L ι γ α) :
    (iSup φs).mapVar f = .iSup fun i ↦ (φs i).mapVar f :=
  rfl

@[simp] theorem mapVar_iInf (φs : ι → InfQuantFormula L ι γ α) :
    (iInf φs).mapVar f = .iInf fun i ↦ (φs i).mapVar f :=
  rfl

/-- Renaming variables by `id` acts as the identity on `InfQuantFormula`. -/
@[simp] theorem mapVar_id :
    ∀ {α : Type uγ} (φ : InfQuantFormula L ι γ α), φ.mapVar id = φ := by
  intro α φ
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp [Term.relabel_id]
  | rel R ts => simp [Term.relabel_id]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all S φ ih => simp [Sum.map_id_id, ih]
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]

/-- Composing variable renamings distributes over `InfQuantFormula.mapVar`. -/
@[simp] theorem mapVar_comp :
    ∀ {α β δ : Type uγ} (g : β → δ) (f : α → β) (φ : InfQuantFormula L ι γ α),
      (φ.mapVar f).mapVar g = φ.mapVar (g ∘ f) := by
  intro α β δ g f φ
  induction φ generalizing β δ with
  | falsum => rfl
  | equal t₁ t₂ => simp [Term.relabel_relabel]
  | rel R ts => simp [Term.relabel_relabel]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all S φ ih =>
    simp only [mapVar_all, ih]
    rw [Sum.map_comp_map, Function.id_comp]
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]

/-- Realization of a variable-renamed `InfQuantFormula` at `v` coincides with realization of the
original formula at `v ∘ f`. -/
@[simp] theorem realize_mapVar {M : Type w} [L.Structure M] :
    ∀ {α β : Type uγ} (f : α → β) (φ : InfQuantFormula L ι γ α) (v : β → M),
      (φ.mapVar f).Realize v ↔ φ.Realize (v ∘ f) := by
  intro α β f φ
  induction φ generalizing β with
  | falsum => intro v; simp
  | equal t₁ t₂ => intro v; simp [Term.realize_relabel]
  | rel R ts => intro v; simp [Term.realize_relabel]
  | imp φ ψ ihφ ihψ => intro v; simp [ihφ, ihψ]
  | all S φ ih =>
    intro v
    simp only [mapVar_all, realize_all, ih]
    exact forall_congr' fun x ↦ by rw [Sum.elim_comp_map]; rfl
  | iSup φs ih => intro v; simp [ih]
  | iInf φs ih => intro v; simp [ih]

end MapVarAPI

end NegationAndSemantics

section LanguageMapAndEquiv

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {L'' : Language.{u'', v''}}
  {ι : Type uι} {γ : Type uγ}

/-- Functorial action of a signature homomorphism `g : L →ᴸ L'` on `InfQuantFormula`. -/
@[expose]
def onFormula (g : L →ᴸ L') :
    ∀ {α : Type uγ}, InfQuantFormula L ι γ α → InfQuantFormula L' ι γ α
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (g.onTerm t₁) (g.onTerm t₂)
  | _, .rel R ts => .rel (g.onRelation R) fun i ↦ g.onTerm (ts i)
  | _, .imp φ ψ => (onFormula g φ).imp (onFormula g ψ)
  | _, .all S φ => .all S (onFormula g φ)
  | _, .iSup φs => .iSup fun i ↦ onFormula g (φs i)
  | _, .iInf φs => .iInf fun i ↦ onFormula g (φs i)

section OnFormulaAPI

variable (g : L →ᴸ L') {α : Type uγ}

@[simp] theorem onFormula_falsum :
    onFormula g (.falsum : InfQuantFormula L ι γ α) = .falsum :=
  rfl

@[simp] theorem onFormula_equal (t₁ t₂ : L.Term α) :
    onFormula g (.equal t₁ t₂ : InfQuantFormula L ι γ α) =
      .equal (g.onTerm t₁) (g.onTerm t₂) :=
  rfl

@[simp] theorem onFormula_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term α) :
    onFormula g (.rel R ts : InfQuantFormula L ι γ α) =
      .rel (g.onRelation R) fun i ↦ g.onTerm (ts i) :=
  rfl

@[simp] theorem onFormula_imp (φ ψ : InfQuantFormula L ι γ α) :
    onFormula g (φ.imp ψ) = (onFormula g φ).imp (onFormula g ψ) :=
  rfl

@[simp] theorem onFormula_not (φ : InfQuantFormula L ι γ α) :
    onFormula g φ.not = (onFormula g φ).not := by
  simp [not_def]

@[simp] theorem onFormula_all (S : Set γ) (φ : InfQuantFormula L ι γ (α ⊕ S)) :
    onFormula g (.all S φ) = .all S (onFormula g φ) :=
  rfl

@[simp] theorem onFormula_iSup (φs : ι → InfQuantFormula L ι γ α) :
    onFormula g (.iSup φs) = .iSup fun i ↦ onFormula g (φs i) :=
  rfl

@[simp] theorem onFormula_iInf (φs : ι → InfQuantFormula L ι γ α) :
    onFormula g (.iInf φs) = .iInf fun i ↦ onFormula g (φs i) :=
  rfl

end OnFormulaAPI

/-- The identity signature homomorphism acts as the identity on `InfQuantFormula`. -/
@[simp] theorem onFormula_id :
    ∀ {α : Type uγ} (φ : InfQuantFormula L ι γ α), onFormula (LHom.id L) φ = φ := by
  intro α φ
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp
  | rel R ts => simp
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all S φ ih => simp [ih]
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]

/-- Signature homomorphisms compose functorially on `InfQuantFormula`. -/
@[simp] theorem onFormula_comp (h : L' →ᴸ L'') (g : L →ᴸ L') :
    ∀ {α : Type uγ} (φ : InfQuantFormula L ι γ α),
      onFormula (h.comp g) φ = onFormula h (onFormula g φ) := by
  intro α φ
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ => simp
  | rel R ts => simp
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all S φ ih => simp [ih]
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]

/-- Translating along a signature homomorphism commutes with free-variable renaming. -/
theorem onFormula_mapVar (g : L →ᴸ L') :
    ∀ {α β : Type uγ} (f : α → β) (φ : InfQuantFormula L ι γ α),
      onFormula g (φ.mapVar f) = (onFormula g φ).mapVar f := by
  intro α β f φ
  induction φ generalizing β with
  | falsum => rfl
  | equal t₁ t₂ => simp
  | rel R ts => simp
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all S φ ih => simp [ih]
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]

/-- Expansion invariance: along `g.IsExpansionOn M`, `onFormula g φ` is realized at `v` iff `φ` is
realized at `v`. -/
@[simp] theorem realize_onFormula (g : L →ᴸ L') {M : Type w} [Language.Structure L M]
    [Language.Structure L' M] [g.IsExpansionOn M] :
    ∀ {α : Type uγ} (φ : InfQuantFormula L ι γ α) (v : α → M),
      (onFormula g φ).Realize v ↔ φ.Realize v := by
  intro α φ
  induction φ with
  | falsum => intro v; simp
  | equal t₁ t₂ => intro v; simp [LHom.realize_onTerm]
  | rel R ts => intro v; simp [LHom.realize_onTerm, LHom.map_onRelation]
  | imp φ ψ ihφ ihψ => intro v; simp [ihφ, ihψ]
  | all S φ ih => intro v; simp [ih]
  | iSup φs ih => intro v; simp [ih]
  | iInf φs ih => intro v; simp [ih]

/-- Isomorphism invariance: any bijection in a `StrongHomClass` preserves realization of
`InfQuantFormula` under transported free-variable valuations. -/
theorem realize_equiv {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {F : Type*} [EquivLike F M N] [StrongHomClass L F M N] (e : F) :
    ∀ {α : Type uγ} (φ : InfQuantFormula L ι γ α) (v : α → M),
      φ.Realize (e ∘ v) ↔ φ.Realize v := by
  intro α φ
  induction φ with
  | falsum => intro v; simp
  | equal t₁ t₂ =>
    intro v
    simp only [realize_equal, HomClass.realize_term, EmbeddingLike.apply_eq_iff_eq e]
  | rel R ts =>
    intro v
    simp only [realize_rel, HomClass.realize_term]
    exact StrongHomClass.map_rel e R _
  | imp φ ψ ihφ ihψ => intro v; simp [ihφ, ihψ]
  | all S φ ih =>
    intro v
    simp only [realize_all]
    constructor
    · intro h x
      have hx := h (e ∘ x)
      rw [← Sum.comp_elim] at hx
      exact (ih (Sum.elim v x)).mp hx
    · intro h y
      let x : S → M := fun s ↦ EquivLike.inv e (y s)
      have hy : y = e ∘ x := funext fun s ↦ (EquivLike.apply_inv_apply e (y s)).symm
      rw [hy, ← Sum.comp_elim]
      exact (ih (Sum.elim v x)).mpr (h x)
  | iSup φs ih => intro v; simp [ih]
  | iInf φs ih => intro v; simp [ih]

end LanguageMapAndEquiv

/-! ### The $\mathcal{L}_{\mu\nu}$ Syntactic Fragment -/

section IsInfQuantFormula

variable {L : Language.{u, v}} {ι : Type uι} {γ : Type uγ}

/-- Membership predicate for the $\mathcal{L}_{\mu\nu}$ fragment of `InfQuantFormula`: quantifier
blocks `S` satisfy `#S < ν` and infinitary conjunctions/disjunctions satisfy `#(Set.range φs) <
μ`. -/
inductive IsInfQuantFormula (μ : Cardinal.{uμ}) (ν : Cardinal.{uν}) :
    ∀ {α : Type uγ}, InfQuantFormula L ι γ α → Prop where
  /-- The false formula belongs to $\mathcal{L}_{\mu\nu}$. -/
  | falsum {α : Type uγ} : IsInfQuantFormula μ ν (.falsum : InfQuantFormula L ι γ α)
  /-- Equality atoms belong to $\mathcal{L}_{\mu\nu}$. -/
  | equal {α : Type uγ} (t₁ t₂ : L.Term α) : IsInfQuantFormula μ ν (.equal t₁ t₂)
  /-- Relation atoms belong to $\mathcal{L}_{\mu\nu}$. -/
  | rel {α : Type uγ} {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term α) :
      IsInfQuantFormula μ ν (.rel R ts)
  /-- Implication preserves membership in $\mathcal{L}_{\mu\nu}$. -/
  | imp {α : Type uγ} {φ ψ : InfQuantFormula L ι γ α} :
      IsInfQuantFormula μ ν φ → IsInfQuantFormula μ ν ψ → IsInfQuantFormula μ ν (φ.imp ψ)
  /-- Universal block quantification over `S` preserves $\mathcal{L}_{\mu\nu}$ when `#S < ν`. -/
  | all {α : Type uγ} {S : Set γ} {φ : InfQuantFormula L ι γ (α ⊕ S)} :
      IsInfQuantFormula μ ν φ →
      Cardinal.lift.{uν, uγ} #S < Cardinal.lift.{uγ, uν} ν →
      IsInfQuantFormula μ ν (.all S φ)
  /-- Infinitary disjunction preserves $\mathcal{L}_{\mu\nu}$ when `#(Set.range φs) < μ`. -/
  | iSup {α : Type uγ} {φs : ι → InfQuantFormula L ι γ α} :
      (∀ i, IsInfQuantFormula μ ν (φs i)) →
      Cardinal.lift.{uμ, max u v uι (uγ + 1)} #(Set.range φs) <
        Cardinal.lift.{max u v uι (uγ + 1), uμ} μ →
      IsInfQuantFormula μ ν (.iSup φs)
  /-- Infinitary conjunction preserves $\mathcal{L}_{\mu\nu}$ when `#(Set.range φs) < μ`. -/
  | iInf {α : Type uγ} {φs : ι → InfQuantFormula L ι γ α} :
      (∀ i, IsInfQuantFormula μ ν (φs i)) →
      Cardinal.lift.{uμ, max u v uι (uγ + 1)} #(Set.range φs) <
        Cardinal.lift.{max u v uι (uγ + 1), uμ} μ →
      IsInfQuantFormula μ ν (.iInf φs)

section IsInfQuantFormulaAPI

variable {μ : Cardinal.{uμ}} {ν : Cardinal.{uν}} {α : Type uγ}

@[simp] theorem isInfQuantFormula_falsum :
    IsInfQuantFormula μ ν (.falsum : InfQuantFormula L ι γ α) :=
  .falsum

@[simp] theorem isInfQuantFormula_equal (t₁ t₂ : L.Term α) :
    IsInfQuantFormula μ ν (.equal t₁ t₂ : InfQuantFormula L ι γ α) :=
  .equal t₁ t₂

@[simp] theorem isInfQuantFormula_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term α) :
    IsInfQuantFormula μ ν (.rel R ts : InfQuantFormula L ι γ α) :=
  .rel R ts

@[simp] theorem isInfQuantFormula_imp_iff {φ ψ : InfQuantFormula L ι γ α} :
    IsInfQuantFormula μ ν (φ.imp ψ) ↔ IsInfQuantFormula μ ν φ ∧ IsInfQuantFormula μ ν ψ :=
  ⟨fun h ↦ by cases h with | imp h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ .imp h₁ h₂⟩

@[simp] theorem isInfQuantFormula_not_iff {φ : InfQuantFormula L ι γ α} :
    IsInfQuantFormula μ ν φ.not ↔ IsInfQuantFormula μ ν φ := by
  rw [not_def, isInfQuantFormula_imp_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, .falsum⟩⟩

/-- Syntactic negation preserves membership in the $\mathcal{L}_{\mu\nu}$ fragment. -/
theorem IsInfQuantFormula.not {φ : InfQuantFormula L ι γ α}
    (hφ : IsInfQuantFormula μ ν φ) : IsInfQuantFormula μ ν φ.not :=
  isInfQuantFormula_not_iff.mpr hφ

@[simp] theorem isInfQuantFormula_all_iff {S : Set γ} {φ : InfQuantFormula L ι γ (α ⊕ S)} :
    IsInfQuantFormula μ ν (.all S φ) ↔
      IsInfQuantFormula μ ν φ ∧ Cardinal.lift.{uν, uγ} #S < Cardinal.lift.{uγ, uν} ν :=
  ⟨fun h ↦ by cases h with | all h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ .all h₁ h₂⟩

@[simp] theorem isInfQuantFormula_iSup_iff {φs : ι → InfQuantFormula L ι γ α} :
    IsInfQuantFormula μ ν (.iSup φs) ↔
      (∀ i, IsInfQuantFormula μ ν (φs i)) ∧
        Cardinal.lift.{uμ, max u v uι (uγ + 1)} #(Set.range φs) <
          Cardinal.lift.{max u v uι (uγ + 1), uμ} μ :=
  ⟨fun h ↦ by cases h with | iSup h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ .iSup h₁ h₂⟩

@[simp] theorem isInfQuantFormula_iInf_iff {φs : ι → InfQuantFormula L ι γ α} :
    IsInfQuantFormula μ ν (.iInf φs) ↔
      (∀ i, IsInfQuantFormula μ ν (φs i)) ∧
        Cardinal.lift.{uμ, max u v uι (uγ + 1)} #(Set.range φs) <
          Cardinal.lift.{max u v uι (uγ + 1), uμ} μ :=
  ⟨fun h ↦ by cases h with | iInf h₁ h₂ => exact ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ .iInf h₁ h₂⟩

private lemma lift_mk_range_comp_lt {A : Type u'} {B : Type v'} {ι₀ : Type uι}
    {μ₀ : Cardinal.{uμ}} (f : ι₀ → A) (g : A → B)
    (h : Cardinal.lift.{uμ, u'} #(Set.range f) < Cardinal.lift.{u', uμ} μ₀) :
    Cardinal.lift.{uμ, v'} #(Set.range (g ∘ f)) < Cardinal.lift.{v', uμ} μ₀ := by
  have hsub : Set.range (g ∘ f) = g '' Set.range f := by ext x; simp
  rw [hsub]
  have h1 : Cardinal.lift.{u', v'} #(g '' Set.range f) ≤ Cardinal.lift.{v', u'} #(Set.range f) :=
    Cardinal.mk_image_le_lift
  have h2 : Cardinal.lift.{v', max u' uμ} (Cardinal.lift.{uμ, u'} #(Set.range f)) <
      Cardinal.lift.{v', max u' uμ} (Cardinal.lift.{u', uμ} μ₀) :=
    Cardinal.lift_lt.mpr h
  have h3 : Cardinal.lift.{uμ, max u' v'} (Cardinal.lift.{u', v'} #(g '' Set.range f)) ≤
      Cardinal.lift.{uμ, max u' v'} (Cardinal.lift.{v', u'} #(Set.range f)) :=
    Cardinal.lift_le.mpr h1
  simp only [Cardinal.lift_lift] at h2 h3
  have hgoal :
      Cardinal.lift.{u', max v' uμ} (Cardinal.lift.{uμ, v'} #(g '' Set.range f)) <
        Cardinal.lift.{u', max v' uμ} (Cardinal.lift.{v', uμ} μ₀) := by
    simpa only [Cardinal.lift_lift] using h3.trans_lt h2
  exact Cardinal.lift_lt.mp hgoal

/-- Variable renaming preserves membership in the $\mathcal{L}_{\mu\nu}$ fragment. -/
theorem IsInfQuantFormula.mapVar {β : Type uγ} (f : α → β) {φ : InfQuantFormula L ι γ α}
    (hφ : IsInfQuantFormula μ ν φ) : IsInfQuantFormula μ ν (φ.mapVar f) := by
  induction hφ generalizing β with
  | falsum => exact .falsum
  | equal t₁ t₂ => exact .equal _ _
  | rel R ts => exact .rel _ _
  | imp _ _ ih₁ ih₂ => exact .imp (ih₁ f) (ih₂ f)
  | all _ hS ih => exact .all (ih (Sum.map f id)) hS
  | iSup _ hcard ih => exact .iSup (fun i ↦ ih i f) (lift_mk_range_comp_lt _ _ hcard)
  | iInf _ hcard ih => exact .iInf (fun i ↦ ih i f) (lift_mk_range_comp_lt _ _ hcard)

/-- Signature homomorphisms preserve membership in the $\mathcal{L}_{\mu\nu}$ fragment. -/
theorem IsInfQuantFormula.onFormula {L' : Language.{u', v'}} (g : L →ᴸ L')
    {φ : InfQuantFormula L ι γ α} (hφ : IsInfQuantFormula μ ν φ) :
    IsInfQuantFormula μ ν (onFormula g φ) := by
  induction hφ with
  | falsum => exact .falsum
  | equal t₁ t₂ => exact .equal _ _
  | rel R ts => exact .rel _ _
  | imp _ _ ih₁ ih₂ => exact .imp ih₁ ih₂
  | all _ hS ih => exact .all ih hS
  | iSup _ hcard ih => exact .iSup ih (lift_mk_range_comp_lt _ _ hcard)
  | iInf _ hcard ih => exact .iInf ih (lift_mk_range_comp_lt _ _ hcard)

end IsInfQuantFormulaAPI

end IsInfQuantFormula

end InfQuantFormula

/-! ### Bundled Abstract Logic `infQuant` and Expressive Embedding -/

namespace AbstractLogic

/-- The infinitary quantifier abstract logic $\mathcal{L}_{\mu\nu}$ with branching carrier `ι` and
quantifier-block variable pool `γ`. -/
@[expose]
def infQuant.{u₁, v₁, w₁, uι₁, uγ₁, uμ₁, uν₁} (ι : Type uι₁) (γ : Type uγ₁)
    (μ : Cardinal.{uμ₁}) (ν : Cardinal.{uν₁}) :
    AbstractLogic.{u₁, v₁, w₁, max u₁ v₁ uι₁ (uγ₁ + 1)} where
  Sentence L := {φ : InfQuantFormula L ι γ PEmpty.{uγ₁ + 1} // φ.IsInfQuantFormula μ ν}
  onSentence g φ := ⟨φ.val.onFormula g, φ.property.onFormula g⟩
  onSentence_id φ := Subtype.ext (InfQuantFormula.onFormula_id φ.val)
  onSentence_comp h g φ := Subtype.ext (InfQuantFormula.onFormula_comp h g φ.val)
  Realize M := fun φ ↦ InfQuantFormula.Realize (M := M) φ.val PEmpty.elim
  realize_onSentence := fun g _ _ _ _ φ ↦ InfQuantFormula.realize_onFormula g φ.val PEmpty.elim
  realize_equiv := fun ⟨e⟩ φ ↦ by
    have h := InfQuantFormula.realize_equiv e φ.val PEmpty.elim
    rw [Subsingleton.elim (e ∘ PEmpty.elim) PEmpty.elim] at h
    exact h.symm

section InfQuantAPI

variable {ι : Type uι} {γ : Type uγ} {μ : Cardinal.{uμ}} {ν : Cardinal.{uν}}
  {L L' : Language.{u, v}}

@[simp, grind =] theorem infQuant_sentence (ι : Type uι) (γ : Type uγ) (μ : Cardinal.{uμ})
    (ν : Cardinal.{uν}) (L : Language.{u, v}) :
    (AbstractLogic.infQuant.{u, v, w, uι, uγ, uμ, uν} ι γ μ ν).Sentence L =
      {φ : InfQuantFormula L ι γ PEmpty.{uγ + 1} // φ.IsInfQuantFormula μ ν} :=
  rfl

@[simp, grind =] theorem infQuant_onSentence_coe (g : L →ᴸ L')
    (φ : (AbstractLogic.infQuant.{u, v, w, uι, uγ, uμ, uν} ι γ μ ν).Sentence L) :
    ((AbstractLogic.infQuant.{u, v, w, uι, uγ, uμ, uν} ι γ μ ν).onSentence g φ).val =
      φ.val.onFormula g :=
  rfl

@[simp, grind =] theorem infQuant_realize (M : Type w) [L.Structure M]
    (φ : (AbstractLogic.infQuant.{u, v, w, uι, uγ, uμ, uν} ι γ μ ν).Sentence L) :
    (AbstractLogic.infQuant.{u, v, w, uι, uγ, uμ, uν} ι γ μ ν).Realize M φ ↔
      InfQuantFormula.Realize (M := M) φ.val PEmpty.elim :=
  Iff.rfl

/-- `AbstractLogic.infQuant ι γ μ ν` is negation-closed for all `ι`, `γ`, `μ`, `ν`. -/
instance instIsNegationClosedInfQuant (ι : Type uι) (γ : Type uγ) (μ : Cardinal.{uμ})
    (ν : Cardinal.{uν}) :
    (AbstractLogic.infQuant.{u, v, w, uι, uγ, uμ, uν} ι γ μ ν).IsNegationClosed where
  exists_neg {L} φ :=
    let φ' : {ψ : InfQuantFormula L ι γ PEmpty.{uγ + 1} // ψ.IsInfQuantFormula μ ν} := φ
    let ψ : (AbstractLogic.infQuant.{u, v, w, uι, uγ, uμ, uν} ι γ μ ν).Sentence L :=
      ⟨φ'.val.not, φ'.property.not⟩
    ⟨ψ, fun M _ ↦ by
      rw [infQuant_realize M ψ, infQuant_realize M φ, InfQuantFormula.realize_not]⟩

end InfQuantAPI

end AbstractLogic

namespace BoundedFormulaInf

section ToInfQuant

variable {L : Language.{u, v}} {ι : Type uι} {γ : Type uγ}

/-- Translates a bounded formula in `L.BoundedFormulaInf ι Empty n` into `InfQuantFormula L ι γ α`
given a variable map `σ : Empty ⊕ Fin n → α`, binding each universal quantifier over the singleton
block `{g₀}`. -/
@[expose]
def toInfQuant (g₀ : γ) :
    ∀ {n : ℕ} {α : Type uγ}, (Empty ⊕ Fin n → α) →
      L.BoundedFormulaInf ι Empty n → InfQuantFormula L ι γ α
  | _, _, _, .falsum => .falsum
  | _, _, σ, .equal t₁ t₂ => .equal (t₁.relabel σ) (t₂.relabel σ)
  | _, _, σ, .rel R ts => .rel R fun i ↦ (ts i).relabel σ
  | _, _, σ, .imp φ ψ => (toInfQuant g₀ σ φ).imp (toInfQuant g₀ σ ψ)
  | _, _, σ, .all φ =>
    let σ' := Sum.elim (fun e : Empty ↦ Empty.elim e)
      (Fin.lastCases (Sum.inr ⟨g₀, Set.mem_singleton g₀⟩) fun i ↦ Sum.inl (σ (Sum.inr i)))
    .all {g₀} (toInfQuant g₀ σ' φ)
  | _, _, σ, .iSup φs => .iSup fun i ↦ toInfQuant g₀ σ (φs i)
  | _, _, σ, .iInf φs => .iInf fun i ↦ toInfQuant g₀ σ (φs i)

section ToInfQuantSimp

variable (g₀ : γ) {n : ℕ} {α : Type uγ} (σ : Empty ⊕ Fin n → α)

@[simp] theorem toInfQuant_falsum :
    toInfQuant g₀ σ (.falsum : L.BoundedFormulaInf ι Empty n) = .falsum :=
  rfl

@[simp] theorem toInfQuant_equal (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    toInfQuant g₀ σ (.equal t₁ t₂ : L.BoundedFormulaInf ι Empty n) =
      .equal (t₁.relabel σ) (t₂.relabel σ) :=
  rfl

@[simp] theorem toInfQuant_rel {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Empty ⊕ Fin n)) :
    toInfQuant g₀ σ (.rel R ts : L.BoundedFormulaInf ι Empty n) =
      .rel R fun i ↦ (ts i).relabel σ :=
  rfl

@[simp] theorem toInfQuant_imp (φ ψ : L.BoundedFormulaInf ι Empty n) :
    toInfQuant g₀ σ (φ.imp ψ) = (toInfQuant g₀ σ φ).imp (toInfQuant g₀ σ ψ) :=
  rfl

@[simp] theorem toInfQuant_not (φ : L.BoundedFormulaInf ι Empty n) :
    toInfQuant g₀ σ φ.not = (toInfQuant g₀ σ φ).not :=
  rfl

@[simp] theorem toInfQuant_iSup (φs : ι → L.BoundedFormulaInf ι Empty n) :
    toInfQuant g₀ σ (.iSup φs) = .iSup fun i ↦ toInfQuant g₀ σ (φs i) :=
  rfl

@[simp] theorem toInfQuant_iInf (φs : ι → L.BoundedFormulaInf ι Empty n) :
    toInfQuant g₀ σ (.iInf φs) = .iInf fun i ↦ toInfQuant g₀ σ (φs i) :=
  rfl

end ToInfQuantSimp

/-- Realization of `toInfQuant g₀ σ φ` at valuation `v` agrees with realization of `φ` at the
pulled-back free and bound valuations `v ∘ σ ∘ Sum.inl` and `v ∘ σ ∘ Sum.inr`. -/
theorem realize_toInfQuant (g₀ : γ) {M : Type w} [L.Structure M] :
    ∀ {n : ℕ} {α : Type uγ} (σ : Empty ⊕ Fin n → α) (φ : L.BoundedFormulaInf ι Empty n)
      (v : α → M),
      (toInfQuant g₀ σ φ).Realize v ↔ φ.Realize (v ∘ σ ∘ Sum.inl) (v ∘ σ ∘ Sum.inr) := by
  intro n α σ φ
  induction φ generalizing α with
  | falsum => intro v; simp
  | equal t₁ t₂ =>
    intro v
    have hsum : Sum.elim (v ∘ σ ∘ Sum.inl) (v ∘ σ ∘ Sum.inr) = v ∘ σ := by
      funext z; cases z <;> rfl
    simp [Term.realize_relabel, hsum]
  | rel R ts =>
    intro v
    have hsum : Sum.elim (v ∘ σ ∘ Sum.inl) (v ∘ σ ∘ Sum.inr) = v ∘ σ := by
      funext z; cases z <;> rfl
    simp [Term.realize_relabel, hsum]
  | imp φ ψ ihφ ihψ =>
    intro v
    simp only [toInfQuant_imp, InfQuantFormula.realize_imp, realize_imp, ihφ, ihψ]
  | all φ ih =>
    intro v
    let σ' : Empty ⊕ Fin (_ + 1) → α ⊕ ({g₀} : Set γ) :=
      Sum.elim (fun e : Empty ↦ Empty.elim e)
        (Fin.lastCases (Sum.inr ⟨g₀, Set.mem_singleton g₀⟩) fun i ↦ Sum.inl (σ (Sum.inr i)))
    change (InfQuantFormula.all {g₀} (toInfQuant g₀ σ' φ)).Realize v ↔ _
    rw [InfQuantFormula.realize_all, BoundedFormulaInf.realize_all]
    have ihx (x : ({g₀} : Set γ) → M) :
        (toInfQuant g₀ σ' φ).Realize (Sum.elim v x) ↔
          φ.Realize (v ∘ σ ∘ Sum.inl)
            (Fin.snoc (v ∘ σ ∘ Sum.inr) (x ⟨g₀, Set.mem_singleton g₀⟩)) := by
      rw [ih σ' (Sum.elim v x)]
      refine iff_of_eq (congrArg₂ φ.Realize (funext fun e ↦ Empty.elim e) ?_)
      funext i
      induction i using Fin.lastCases with
      | last => simp [σ']
      | cast _ => simp [σ']
    constructor
    · intro h y
      exact (ihx fun _ ↦ y).mp (h fun _ ↦ y)
    · intro h x
      exact (ihx x).mpr (h (x ⟨g₀, Set.mem_singleton g₀⟩))
  | iSup φs ih =>
    intro v
    simp only [toInfQuant_iSup, InfQuantFormula.realize_iSup, realize_iSup, ih]
  | iInf φs ih =>
    intro v
    simp only [toInfQuant_iInf, InfQuantFormula.realize_iInf, realize_iInf, ih]

private lemma lift_mk_range_toInfQuant_lt {A : Type u'} {B : Type v'} {ι₀ : Type uι}
    {μ₀ : Cardinal.{uμ}} (f : ι₀ → A) (g : A → B)
    (h : Cardinal.lift.{uμ, u'} #(Set.range f) < Cardinal.lift.{u', uμ} μ₀) :
    Cardinal.lift.{uμ, v'} #(Set.range fun i ↦ g (f i)) < Cardinal.lift.{v', uμ} μ₀ := by
  have hsub : Set.range (fun i ↦ g (f i)) = g '' Set.range f := by ext x; simp
  rw [hsub]
  have h1 : Cardinal.lift.{u', v'} #(g '' Set.range f) ≤ Cardinal.lift.{v', u'} #(Set.range f) :=
    Cardinal.mk_image_le_lift
  have h2 : Cardinal.lift.{v', max u' uμ} (Cardinal.lift.{uμ, u'} #(Set.range f)) <
      Cardinal.lift.{v', max u' uμ} (Cardinal.lift.{u', uμ} μ₀) :=
    Cardinal.lift_lt.mpr h
  have h3 : Cardinal.lift.{uμ, max u' v'} (Cardinal.lift.{u', v'} #(g '' Set.range f)) ≤
      Cardinal.lift.{uμ, max u' v'} (Cardinal.lift.{v', u'} #(Set.range f)) :=
    Cardinal.lift_le.mpr h1
  simp only [Cardinal.lift_lift] at h2 h3
  have hgoal :
      Cardinal.lift.{u', max v' uμ} (Cardinal.lift.{uμ, v'} #(g '' Set.range f)) <
        Cardinal.lift.{u', max v' uμ} (Cardinal.lift.{v', uμ} μ₀) := by
    simpa only [Cardinal.lift_lift] using h3.trans_lt h2
  exact Cardinal.lift_lt.mp hgoal

/-- `toInfQuant` maps formulas in the $\mathcal{L}_{\mu\omega}$ fragment into
`IsInfQuantFormula μ ν` whenever `1 < ν`. -/
theorem isInfQuantFormula_toInfQuant (g₀ : γ) {μ : Cardinal.{uμ}} {ν : Cardinal.{uν}}
    (hν : (1 : Cardinal.{uν}) < ν) :
    ∀ {n : ℕ} {α : Type uγ} (σ : Empty ⊕ Fin n → α) {φ : L.BoundedFormulaInf ι Empty n},
      IsInfFormula μ φ → (toInfQuant g₀ σ φ).IsInfQuantFormula μ ν := by
  intro n α σ φ hφ
  induction hφ generalizing α with
  | equal t₁ t₂ => exact .equal _ _
  | rel R ts => exact .rel _ _
  | not _ ih => exact (ih σ).not
  | all _ ih =>
    refine .all (ih _) ?_
    rw [Cardinal.mk_singleton, Cardinal.lift_one]
    have hlt : Cardinal.lift.{uγ, uν} (1 : Cardinal.{uν}) < Cardinal.lift.{uγ, uν} ν :=
      Cardinal.lift_lt.mpr hν
    simpa only [Cardinal.lift_one] using hlt
  | iSup _ hcard ih =>
    exact .iSup (fun i ↦ ih i σ) (lift_mk_range_toInfQuant_lt _ _ hcard)
  | iInf _ hcard ih =>
    exact .iInf (fun i ↦ ih i σ) (lift_mk_range_toInfQuant_lt _ _ hcard)

end ToInfQuant

end BoundedFormulaInf

namespace AbstractLogic

/-- Expressive reduction $\mathcal{L}_{\mu\omega} \le_{\mathrm{expr}} \mathcal{L}_{\mu\nu}$ for any
cardinals `μ` and `1 < ν` and any nonempty quantifier-block variable pool `γ`. -/
theorem expressivelyLe_infFragment_infQuant {ι : Type uι} {γ : Type uγ}
    (μ : Cardinal.{uμ}) {ν : Cardinal.{uν}} (hν : (1 : Cardinal.{uν}) < ν)
    [hγ : Nonempty γ] :
    (AbstractLogic.infFragment.{u, v, w, uμ, uι} μ ι).ExpressivelyLe
      (AbstractLogic.infQuant.{u, v, w, uι, uγ, uμ, uν} ι γ μ ν) := by
  intro L φ
  obtain ⟨g₀⟩ := hγ
  let φ' : {ψ : L.SentenceInf ι // BoundedFormulaInf.IsInfFormula μ ψ} := φ
  let σ₀ : Empty ⊕ Fin 0 → PEmpty.{uγ + 1} := Sum.elim Empty.elim finZeroElim
  let ψ : (AbstractLogic.infQuant.{u, v, w, uι, uγ, uμ, uν} ι γ μ ν).Sentence L :=
    ⟨φ'.val.toInfQuant g₀ σ₀, BoundedFormulaInf.isInfQuantFormula_toInfQuant g₀ hν σ₀ φ'.property⟩
  refine ⟨ψ, fun M _ ↦ ?_⟩
  rw [infFragment_realize M φ, infQuant_realize M ψ, BoundedFormulaInf.realize_toInfQuant,
    SentenceInf.realize_def, FormulaInf.realize_def]
  exact iff_of_eq (congrArg₂ (BoundedFormulaInf.Realize φ'.val)
    (funext fun e ↦ Empty.elim e) (funext fun i ↦ Fin.elim0 i)).symm

end AbstractLogic

end FirstOrder.Language
