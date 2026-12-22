module

public import PaperLib.ModelTheory.UniversalAlgebra.Congruence
public import PaperLib.ModelTheory.UniversalAlgebra.Product
public import Mathlib.Data.Matrix.Basic

import TauCeti.ModelTheory.Semantics
import TauCeti.ModelTheory.Term.Substitution

/-!
# Term Algebras, Equational Theories, Fully Invariant Congruences, and Free Algebras

This module constructs the absolutely free first-order structure on `L.Term α` over an arbitrary
first-order language `L` and variable type `α`, establishes its universal mapping bijection
`(L.Term α →[L] M) ≃ (α → M)` and substitution endomorphism functoriality, develops formal
equations `t₁ ≈ t₂`, universally closed finitary equational sentences, fully invariant
congruences, and equational congruences `equationalCongruence K α`, and constructs relativized
free structures `FreeAlgebra K α` together with their universal property and residual embedding
into direct products of structures in `K`.

## Main declarations

- `FirstOrder.Language.Term.termStructure`, `FirstOrder.Language.Term.evalHom`,
  `FirstOrder.Language.Term.substHom`, `FirstOrder.Language.Term.homEquiv`,
  `FirstOrder.Language.Term.closure_range_var`: syntactic `L`-structure on `L.Term α`, evaluation
  and substitution `L`-homomorphisms, universal mapping bijection, functoriality, and generation by
  variables.
- `FirstOrder.Language.Equation`, `FirstOrder.Language.SatisfiesEquation`,
  `FirstOrder.Language.equationSentence`, `FirstOrder.Language.realize_equationSentence`: formal
  identities, equational satisfaction, preservation under surjective/injective homomorphisms and
  products, and equivalence with universally closed atomic equations for finitary terms.
- `FirstOrder.Language.Congruence.IsFullyInvariant`,
  `FirstOrder.Language.Congruence.isFullyInvariant_iff_subst`,
  `FirstOrder.Language.Congruence.isFullyInvariant_iff_quotient`,
  `FirstOrder.Language.Congruence.isFullyInvariant_iff_eq_equationalCongruence`: endomorphism and
  substitution characterizations of fully invariant congruences on `L.Term α` and their quotient
  equational characterization.
- `FirstOrder.Language.equationalCongruence`, `FirstOrder.Language.FreeAlgebra`,
  `FirstOrder.Language.FreeAlgebra.quotMk`, `FirstOrder.Language.FreeAlgebra.iot`,
  `FirstOrder.Language.FreeAlgebra.lift`, `FirstOrder.Language.FreeAlgebra.liftOfMem`,
  `FirstOrder.Language.FreeAlgebra.liftEquiv`,
  `FirstOrder.Language.FreeAlgebra.satisfiesEquation_of_equationalCongruence`: equational
  congruence of a class `K` of bundled `L`-structures and the `K`-free structure `FreeAlgebra K α`
  with its universal mapping property.
- `FirstOrder.Language.FreeAlgebra.SeparatingIdx`,
  `FirstOrder.Language.FreeAlgebra.separatingStruct`,
  `FirstOrder.Language.FreeAlgebra.separatingVal`,
  `FirstOrder.Language.FreeAlgebra.residualHom`,
  `FirstOrder.Language.FreeAlgebra.residualEmbedding`: residual embedding of `FreeAlgebra K α` into
  an indexed direct product of structures in `K` over an algebraic language.
- `FirstOrder.Language.ringMulCommLHS`, `FirstOrder.Language.ringMulCommRHS`,
  `FirstOrder.Language.int_satisfiesEquation_mul_comm`,
  `FirstOrder.Language.not_matrix_int_satisfiesEquation_mul_comm`,
  `FirstOrder.Language.Congruence.exists_isFullyInvariant_nontrivial`,
  `FirstOrder.Language.Congruence.exists_not_isFullyInvariant_nontrivial`: domain-authentic
  witnesses over `FirstOrder.Language.ring`.

## References

* Sándor Jenei, *Densification in classes of involutive commutative residuated lattices*,
  arXiv:2312.05845 (2023) (source licensed under CC0 1.0).
-/

@[expose] public section

universe u v w w'

open FirstOrder

namespace FirstOrder.Language

/-! ### The Absolutely Free Term Structure and Universal Mapping Property -/

namespace Term

section TermAlgebra

variable {L : Language.{u, v}} {α β γ : Type*}

/-- Variable insertion `Term.var : α → L.Term α` is injective. -/
theorem var_injective : Function.Injective (Term.var : α → L.Term α) := by
  intro _ _ h; cases h; rfl

/-- Over a nontrivial variable type `α`, the term carrier `L.Term α` is nontrivial. -/
instance instNontrivialOfNontrivial [Nontrivial α] : Nontrivial (L.Term α) :=
  var_injective.nontrivial

/-- The absolutely free `L`-structure on `L.Term α`, interpreting each `n`-ary function symbol `f`
syntactically by `Term.func f` and every relation symbol as the empty relation `False`. -/
instance termStructure : L.Structure (L.Term α) where
  funMap f ts := Term.func f ts
  RelMap _ _ := False

/-- Function symbols on `L.Term α` act syntactically via `Term.func`. -/
@[simp, grind =] theorem funMap_termStructure {n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term α) : Structure.funMap f ts = Term.func f ts := rfl

/-- Relation symbols on `L.Term α` are identically `False`. -/
@[simp, grind =] theorem relMap_termStructure {n : ℕ} (r : L.Relations n)
    (ts : Fin n → L.Term α) : Structure.RelMap r ts ↔ False := Iff.rfl

/-- Constant symbols coerce into `L.Term α` as syntactic constant terms `c.term`. -/
@[simp] theorem coe_constants_termStructure (c : L.Constants) : (c : L.Term α) = c.term := rfl

/-- Evaluation `L`-homomorphism `L.Term α →[L] M` induced by a valuation `v : α → M`, sending
each term `t` to `t.realize v`. -/
def evalHom {M : Type*} [L.Structure M] (v : α → M) : L.Term α →[L] M :=
  ⟨fun t ↦ t.realize v, fun _ _ ↦ rfl, fun _ _ h ↦ False.elim h⟩

/-- Definitional equality for `Term.evalHom`. -/
theorem evalHom_def {M : Type*} [L.Structure M] (v : α → M) :
    evalHom (L := L) v = ⟨fun t ↦ t.realize v, fun _ _ ↦ rfl, fun _ _ h ↦ False.elim h⟩ := rfl

/-- Applying `Term.evalHom v` to a term `t` evaluates `t.realize v`. -/
@[simp, grind =] theorem evalHom_apply {M : Type*} [L.Structure M] (v : α → M) (t : L.Term α) :
    evalHom v t = t.realize v := rfl

/-- Evaluating `Term.evalHom v` on a variable `Term.var a` returns `v a`. -/
theorem evalHom_var {M : Type*} [L.Structure M] (v : α → M) (a : α) :
    evalHom (L := L) v (Term.var a) = v a := rfl

/-- Syntactic substitution `L`-homomorphism `L.Term α →[L] L.Term β` induced by
`σ : α → L.Term β`, sending each term `t` to `t.subst σ`. -/
def substHom (σ : α → L.Term β) : L.Term α →[L] L.Term β :=
  ⟨fun t ↦ t.subst σ, fun _ _ ↦ rfl, fun _ _ h ↦ False.elim h⟩

/-- Definitional equality for `Term.substHom`. -/
theorem substHom_def (σ : α → L.Term β) :
    substHom σ = ⟨fun t ↦ t.subst σ, fun _ _ ↦ rfl, fun _ _ h ↦ False.elim h⟩ := rfl

/-- Applying `Term.substHom σ` to a term `t` computes `t.subst σ`. -/
@[simp, grind =] theorem substHom_apply (σ : α → L.Term β) (t : L.Term α) :
    substHom σ t = t.subst σ := rfl

/-- Realizing a term `t : L.Term α` in the term structure `L.Term β` along `σ : α → L.Term β`
agrees with syntactic substitution `t.subst σ`. -/
theorem realize_term_eq_subst (σ : α → L.Term β) (t : L.Term α) :
    t.realize σ = t.subst σ := by
  induction t with
  | var _ => rfl
  | func _ _ ih => simp [ih]

/-- Realizing a term in `L.Term α` along `Term.var` is the identity on `L.Term α`. -/
@[simp] theorem realize_var_id (t : L.Term α) :
    t.realize (Term.var : α → L.Term α) = t :=
  (realize_term_eq_subst Term.var t).trans t.subst_var

/-- Syntactic substitution `Term.substHom σ` coincides with term evaluation `Term.evalHom σ` into
`L.Term β`. -/
theorem substHom_eq_evalHom (σ : α → L.Term β) : substHom σ = evalHom σ :=
  Hom.ext fun t ↦ (realize_term_eq_subst σ t).symm

/-- Two `L`-homomorphisms out of `L.Term α` are equal when they agree on every variable
`Term.var a`. -/
theorem hom_ext {M : Type*} [L.Structure M] {φ ψ : L.Term α →[L] M}
    (h : ∀ a, φ (Term.var a) = ψ (Term.var a)) : φ = ψ := by
  ext t
  rw [← realize_var_id (t := t), ← HomClass.realize_term φ, ← HomClass.realize_term ψ]
  exact congrArg (fun u ↦ t.realize u) (funext h)

/-- Restricting `Term.evalHom v` along `Term.var` recovers `v`. -/
@[simp] theorem evalHom_comp_var {M : Type*} [L.Structure M] (v : α → M) :
    (evalHom (L := L) v : L.Term α → M) ∘ Term.var = v := rfl

/-- Restricting `Term.substHom σ` along `Term.var` recovers `σ`. -/
@[simp] theorem substHom_comp_var (σ : α → L.Term β) :
    (substHom σ : L.Term α → L.Term β) ∘ Term.var = σ := rfl

/-- An `L`-homomorphism `φ : L.Term α →[L] M` equals `Term.evalHom v` if and only if its
restriction along `Term.var` equals `v`. -/
theorem eq_evalHom_iff {M : Type*} [L.Structure M] {φ : L.Term α →[L] M} {v : α → M} :
    φ = evalHom v ↔ (φ : L.Term α → M) ∘ Term.var = v :=
  ⟨by rintro rfl; rfl, fun h ↦ hom_ext (congr_fun h)⟩

/-- Evaluating along the variable restriction of `φ : L.Term α →[L] M` recovers `φ`. -/
@[simp] theorem evalHom_comp_var_self {M : Type*} [L.Structure M] (φ : L.Term α →[L] M) :
    evalHom ((φ : L.Term α → M) ∘ Term.var) = φ :=
  (eq_evalHom_iff.mpr rfl).symm

/-- Universal existence and uniqueness of `L`-homomorphisms out of `L.Term α`: for every valuation
`v : α → M`, `Term.evalHom v` is the unique `L`-homomorphism extending `v` along `Term.var`. -/
theorem existsUnique_hom {M : Type*} [L.Structure M] (v : α → M) :
    ∃! φ : L.Term α →[L] M, (φ : L.Term α → M) ∘ Term.var = v :=
  ⟨evalHom v, rfl, fun _ h ↦ eq_evalHom_iff.mpr h⟩

/-- Universal mapping bijection `(L.Term α →[L] M) ≃ (α → M)` sending `φ` to `φ ∘ Term.var`
with inverse `Term.evalHom`. -/
def homEquiv (L : Language.{u, v}) (α : Type*) (M : Type*) [L.Structure M] :
    (L.Term α →[L] M) ≃ (α → M) :=
  ⟨fun φ ↦ (φ : L.Term α → M) ∘ Term.var, evalHom, evalHom_comp_var_self, evalHom_comp_var⟩

/-- Definitional equality for `Term.homEquiv`. -/
theorem homEquiv_def (L : Language.{u, v}) (α : Type*) (M : Type*) [L.Structure M] :
    homEquiv L α M =
      ⟨fun φ ↦ (φ : L.Term α → M) ∘ Term.var, evalHom,
        evalHom_comp_var_self, evalHom_comp_var⟩ := rfl

/-- Forward action of `Term.homEquiv`: evaluates `φ` at variable `Term.var a`. -/
@[simp] theorem homEquiv_apply {M : Type*} [L.Structure M] (φ : L.Term α →[L] M) (a : α) :
    homEquiv L α M φ a = φ (Term.var a) := rfl

/-- Inverse action of `Term.homEquiv`: lifts a valuation `v` to `Term.evalHom v`. -/
@[simp] theorem homEquiv_symm_apply {M : Type*} [L.Structure M] (v : α → M) :
    (homEquiv L α M).symm v = evalHom v := rfl

/-- Substituting `Term.var` gives the identity `L`-endomorphism on `L.Term α`. -/
@[simp] theorem substHom_var : substHom (Term.var : α → L.Term α) = Hom.id L (L.Term α) :=
  hom_ext fun _ ↦ rfl

/-- Evaluating along `Term.var` gives the identity `L`-endomorphism on `L.Term α`. -/
@[simp] theorem evalHom_var_eq_id : evalHom (Term.var : α → L.Term α) = Hom.id L (L.Term α) :=
  hom_ext fun _ ↦ rfl

/-- Composition of syntactic substitution homomorphisms corresponds to Kleisli composition
`substHom τ ∘ σ`. -/
theorem substHom_comp (τ : β → L.Term γ) (σ : α → L.Term β) :
    (substHom τ).comp (substHom σ) = substHom (substHom τ ∘ σ) := hom_ext fun _ ↦ rfl

/-- Post-composing `Term.evalHom v` with `φ : M →[L] N` equals `Term.evalHom (φ ∘ v)`. -/
theorem comp_evalHom {M N : Type*} [L.Structure M] [L.Structure N]
    (φ : M →[L] N) (v : α → M) : φ.comp (evalHom v) = evalHom (φ ∘ v) := hom_ext fun _ ↦ rfl

/-- Pre-composing `Term.evalHom v` with `Term.substHom σ` equals `Term.evalHom` of
`evalHom v ∘ σ`. -/
theorem evalHom_comp_substHom {M : Type*} [L.Structure M] (v : β → M) (σ : α → L.Term β) :
    (evalHom v).comp (substHom σ) = evalHom (evalHom v ∘ σ) := hom_ext fun _ ↦ rfl

/-- The `L`-substructure of `L.Term α` generated by `Set.range Term.var` is the entire term
structure `⊤`. -/
@[simp] theorem closure_range_var (L : Language.{u, v}) (α : Type*) :
    Substructure.closure L (Set.range (Term.var : α → L.Term α)) = ⊤ :=
  eq_top_iff.mpr fun t _ ↦ realize_var_id t ▸
    t.realize_mem Term.var fun a ↦ Substructure.subset_closure ⟨a, rfl⟩

end TermAlgebra

end Term

/-! ### Formal Identities, Equational Satisfaction, and Equational Sentences -/

section Equations

variable {L : Language.{u, v}}

/-- A formal `L`-identity (equation) `t₁ ≈ t₂` over a variable type `α`, represented as an
ordered pair `(t₁, t₂)` of `L`-terms over `α`. -/
abbrev Equation (L : Language.{u, v}) (α : Type*) := L.Term α × L.Term α

/-- An `L`-structure `M` satisfies the formal equation `(t₁, t₂)` over `α` when
`t₁.realize v = t₂.realize v` for every valuation `v : α → M`. -/
def SatisfiesEquation (M : Type*) [L.Structure M] {α : Type*} (t₁ t₂ : L.Term α) : Prop :=
  ∀ v : α → M, t₁.realize v = t₂.realize v

/-- Definitional equality for `SatisfiesEquation`. -/
theorem satisfiesEquation_def (M : Type*) [L.Structure M] {α : Type*} (t₁ t₂ : L.Term α) :
    SatisfiesEquation M t₁ t₂ = (∀ v : α → M, t₁.realize v = t₂.realize v) := rfl

/-- `SatisfiesEquation M t₁ t₂` holds iff `t₁` and `t₂` agree under every valuation `α → M`. -/
@[simp, grind =] theorem satisfiesEquation_iff {M : Type*} [L.Structure M] {α : Type*}
    {t₁ t₂ : L.Term α} :
    SatisfiesEquation M t₁ t₂ ↔ ∀ v : α → M, t₁.realize v = t₂.realize v := Iff.rfl

/-- Every `L`-structure satisfies any reflexive equation `t ≈ t`. -/
theorem SatisfiesEquation.refl (M : Type*) [L.Structure M] {α : Type*} (t : L.Term α) :
    SatisfiesEquation M t t := fun _ ↦ rfl

/-- Equational satisfaction in `M` is symmetric. -/
theorem SatisfiesEquation.symm {M : Type*} [L.Structure M] {α : Type*} {t₁ t₂ : L.Term α}
    (h : SatisfiesEquation M t₁ t₂) : SatisfiesEquation M t₂ t₁ := fun v ↦ (h v).symm

/-- Equational satisfaction in `M` is transitive. -/
theorem SatisfiesEquation.trans {M : Type*} [L.Structure M] {α : Type*} {t₁ t₂ t₃ : L.Term α}
    (h₁ : SatisfiesEquation M t₁ t₂) (h₂ : SatisfiesEquation M t₂ t₃) :
    SatisfiesEquation M t₁ t₃ := fun v ↦ (h₁ v).trans (h₂ v)

/-- Equational satisfaction in `M` is closed under syntactic term substitution
`σ : α → L.Term β`. -/
theorem SatisfiesEquation.subst {M : Type*} [L.Structure M] {α β : Type*} {t₁ t₂ : L.Term α}
    (h : SatisfiesEquation M t₁ t₂) (σ : α → L.Term β) :
    SatisfiesEquation M (t₁.subst σ) (t₂.subst σ) :=
  fun v ↦ by rw [Term.realize_subst, Term.realize_subst]; exact h _

/-- Equational satisfaction in `M` is closed under variable relabelling `g : α → β`. -/
theorem SatisfiesEquation.relabel {M : Type*} [L.Structure M] {α β : Type*} {t₁ t₂ : L.Term α}
    (h : SatisfiesEquation M t₁ t₂) (g : α → β) :
    SatisfiesEquation M (t₁.relabel g) (t₂.relabel g) :=
  fun v ↦ by rw [Term.realize_relabel, Term.realize_relabel]; exact h (v ∘ g)

/-- Equational satisfaction pushes forward along surjective `L`-homomorphisms `φ : M →[L] N`. -/
theorem SatisfiesEquation.of_surjective {M N : Type*} [L.Structure M] [L.Structure N]
    {α : Type*} {t₁ t₂ : L.Term α} (φ : M →[L] N) (hφ : Function.Surjective φ)
    (hM : SatisfiesEquation M t₁ t₂) : SatisfiesEquation N t₁ t₂ := by
  intro v
  choose u hu using fun a ↦ hφ (v a)
  have huv : φ ∘ u = v := funext hu
  rw [← huv, HomClass.realize_term φ, HomClass.realize_term φ, hM u]

/-- Equational satisfaction pulls back along injective `L`-homomorphisms `φ : N →[L] M`. -/
theorem SatisfiesEquation.of_injective {M N : Type*} [L.Structure M] [L.Structure N]
    {α : Type*} {t₁ t₂ : L.Term α} (φ : N →[L] M) (hφ : Function.Injective φ)
    (hM : SatisfiesEquation M t₁ t₂) : SatisfiesEquation N t₁ t₂ :=
  fun v ↦ hφ <| by rw [← HomClass.realize_term φ, ← HomClass.realize_term φ]; exact hM (φ ∘ v)

/-- Equational satisfaction pulls back along `L`-embeddings `e : N ↪[L] M`. -/
theorem Embedding.satisfiesEquation {M N : Type*} [L.Structure M] [L.Structure N]
    (e : N ↪[L] M) {α : Type*} {t₁ t₂ : L.Term α} (hM : SatisfiesEquation M t₁ t₂) :
    SatisfiesEquation N t₁ t₂ :=
  SatisfiesEquation.of_injective e.toHom e.injective hM

/-- Isomorphic `L`-structures satisfy the same formal equations. -/
theorem Equiv.satisfiesEquation_iff {M N : Type*} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) {α : Type*} {t₁ t₂ : L.Term α} :
    SatisfiesEquation M t₁ t₂ ↔ SatisfiesEquation N t₁ t₂ :=
  ⟨SatisfiesEquation.of_surjective e.toHom e.surjective,
    SatisfiesEquation.of_injective e.toHom e.injective⟩

/-- Indexed direct products preserve equational satisfaction coordinatewise. -/
theorem SatisfiesEquation.pi {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
    {α : Type*} {t₁ t₂ : L.Term α} (h : ∀ i, SatisfiesEquation (M i) t₁ t₂) :
    SatisfiesEquation (∀ i, M i) t₁ t₂ :=
  fun v ↦ funext fun i ↦ by
    rw [Term.realize_pi_apply, Term.realize_pi_apply]; exact h i fun a ↦ v a i

/-- Binary direct products preserve equational satisfaction. -/
theorem SatisfiesEquation.prod {M N : Type*} [L.Structure M] [L.Structure N]
    {α : Type*} {t₁ t₂ : L.Term α}
    (hM : SatisfiesEquation M t₁ t₂) (hN : SatisfiesEquation N t₁ t₂) :
    SatisfiesEquation (M × N) t₁ t₂ :=
  fun v ↦ by rw [Term.realize_prod, Term.realize_prod, hM (Prod.fst ∘ v), hN (Prod.snd ∘ v)]

/-- The terminal one-element `L`-structure `PUnit` satisfies every formal equation. -/
theorem SatisfiesEquation.punit {α : Type*} (t₁ t₂ : L.Term α) :
    SatisfiesEquation PUnit.{w + 1} t₁ t₂ := fun _ ↦ Subsingleton.elim _ _

/-- The universally closed sentence associated to finitary terms `t₁, t₂ : L.Term (Fin n)`. -/
def equationSentence {n : ℕ} (t₁ t₂ : L.Term (Fin n)) : L.Sentence :=
  ((t₁.relabel Sum.inr).bdEqual (t₂.relabel Sum.inr)).alls

/-- Definitional equality for `equationSentence`. -/
theorem equationSentence_def {n : ℕ} (t₁ t₂ : L.Term (Fin n)) :
    equationSentence t₁ t₂ = ((t₁.relabel Sum.inr).bdEqual (t₂.relabel Sum.inr)).alls := rfl

/-- An `L`-structure `M` models `equationSentence t₁ t₂` if and only if `M` satisfies the formal
equation `(t₁, t₂)`. -/
@[grind =] theorem realize_equationSentence {M : Type*} [L.Structure M] {n : ℕ}
    (t₁ t₂ : L.Term (Fin n)) :
    M ⊨ equationSentence t₁ t₂ ↔ SatisfiesEquation M t₁ t₂ := by
  rw [equationSentence_def, Sentence.realize_alls, satisfiesEquation_iff]
  simp only [BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inr]

end Equations

/-! ### Fully Invariant Congruences on `L.Term α` -/

namespace Congruence

section FullyInvariant

variable {L : Language.{u, v}} {α : Type*}

/-- A congruence `c` on the term structure `L.Term α` is *fully invariant* if it is preserved by
every `L`-endomorphism `ε : L.Term α →[L] L.Term α`. -/
def IsFullyInvariant (c : L.Congruence (L.Term α)) : Prop :=
  ∀ (ε : L.Term α →[L] L.Term α) ⦃t₁ t₂ : L.Term α⦄, c t₁ t₂ → c (ε t₁) (ε t₂)

/-- Definitional equality for `Congruence.IsFullyInvariant`. -/
theorem isFullyInvariant_def (c : L.Congruence (L.Term α)) :
    c.IsFullyInvariant =
      ∀ (ε : L.Term α →[L] L.Term α) ⦃t₁ t₂ : L.Term α⦄, c t₁ t₂ → c (ε t₁) (ε t₂) := rfl

/-- A congruence on `L.Term α` is fully invariant iff every `L`-endomorphism of `L.Term α`
preserves it. -/
@[grind =] theorem isFullyInvariant_iff {c : L.Congruence (L.Term α)} :
    c.IsFullyInvariant ↔
      ∀ (ε : L.Term α →[L] L.Term α) ⦃t₁ t₂ : L.Term α⦄, c t₁ t₂ → c (ε t₁) (ε t₂) := Iff.rfl

/-- Applying an endomorphism `ε : L.Term α →[L] L.Term α` preserves any fully invariant
congruence. -/
theorem IsFullyInvariant.map {c : L.Congruence (L.Term α)} (hc : c.IsFullyInvariant)
    (ε : L.Term α →[L] L.Term α) {t₁ t₂ : L.Term α} (h : c t₁ t₂) :
    c (ε t₁) (ε t₂) := hc ε h

/-- Applying a syntactic substitution `σ : α → L.Term α` preserves any fully invariant
congruence. -/
theorem IsFullyInvariant.subst {c : L.Congruence (L.Term α)} (hc : c.IsFullyInvariant)
    (σ : α → L.Term α) {t₁ t₂ : L.Term α} (h : c t₁ t₂) :
    c (t₁.subst σ) (t₂.subst σ) := hc (Term.substHom σ) h

/-- A congruence on `L.Term α` is fully invariant under all `L`-endomorphisms if and only if it is
closed under all syntactic substitutions `σ : α → L.Term α`. -/
theorem isFullyInvariant_iff_subst {c : L.Congruence (L.Term α)} :
    c.IsFullyInvariant ↔
      ∀ (σ : α → L.Term α) ⦃t₁ t₂ : L.Term α⦄, c t₁ t₂ → c (t₁.subst σ) (t₂.subst σ) := by
  refine ⟨fun hc σ _ _ h ↦ hc.subst σ h, fun hsubst ε t₁ t₂ h ↦ ?_⟩
  have hε : ε = Term.substHom ((ε : L.Term α → L.Term α) ∘ Term.var) := by
    rw [Term.substHom_eq_evalHom, Term.evalHom_comp_var_self]
  rw [hε]; exact hsubst _ h

/-- The equality congruence `⊥` on `L.Term α` is fully invariant. -/
@[simp] theorem isFullyInvariant_bot : (⊥ : L.Congruence (L.Term α)).IsFullyInvariant :=
  fun ε _ _ h ↦ bot_rel.mpr (congrArg ε (bot_rel.mp h))

/-- The universal congruence `⊤` on `L.Term α` is fully invariant. -/
@[simp] theorem isFullyInvariant_top : (⊤ : L.Congruence (L.Term α)).IsFullyInvariant :=
  fun _ _ _ _ ↦ trivial

/-- Binary infimum preserves full invariance on `L.Term α`. -/
theorem IsFullyInvariant.inf {c d : L.Congruence (L.Term α)}
    (hc : c.IsFullyInvariant) (hd : d.IsFullyInvariant) : (c ⊓ d).IsFullyInvariant :=
  fun ε _ _ h ↦ ⟨hc ε h.1, hd ε h.2⟩

/-- Arbitrary infimum preserves full invariance on `L.Term α`. -/
theorem IsFullyInvariant.sInf {S : Set (L.Congruence (L.Term α))}
    (hS : ∀ c ∈ S, c.IsFullyInvariant) : (sInf S).IsFullyInvariant :=
  fun ε _ _ h c hc ↦ hS c hc ε (h c hc)

end FullyInvariant

end Congruence

/-! ### Equational Congruences and Relativized Free Algebras -/

section EquationalAndFree

variable {L : Language.{u, v}}

/-- The equational congruence `Θ_K(α)` of a class `K` of bundled `L`-structures on `L.Term α`,
relating `t₁` and `t₂` precisely when every `A ∈ K` satisfies `t₁ ≈ t₂`. -/
def equationalCongruence (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    L.Congruence (L.Term α) where
  toSetoid :=
    { r := fun t₁ t₂ ↦ ∀ A ∈ K, SatisfiesEquation A t₁ t₂
      iseqv :=
        ⟨fun t _ _ ↦ SatisfiesEquation.refl _ t,
         fun h A hA ↦ (h A hA).symm,
         fun h₁ h₂ A hA ↦ (h₁ A hA).trans (h₂ A hA)⟩ }
  fun_equiv' := fun {_} f {_ _} h A hA v ↦
    congrArg (Structure.funMap f) (funext fun i ↦ h i A hA v)

/-- Definitional equality for the underlying relation of `equationalCongruence`. -/
theorem equationalCongruence_def (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (α : Type w') :
    (equationalCongruence K α : L.Term α → L.Term α → Prop) =
      fun t₁ t₂ ↦ ∀ A ∈ K, SatisfiesEquation A t₁ t₂ := rfl

/-- Two terms are related by `equationalCongruence K α` iff every `A ∈ K` satisfies `t₁ ≈ t₂`. -/
@[simp, grind =] theorem equationalCongruence_rel
    {K : Set (CategoryTheory.Bundled.{w} L.Structure)} {α : Type w'} {t₁ t₂ : L.Term α} :
    equationalCongruence K α t₁ t₂ ↔ ∀ A ∈ K, SatisfiesEquation A t₁ t₂ := Iff.rfl

/-- `equationalCongruence` is antitone with respect to class inclusion `K₁ ⊆ K₂`. -/
theorem equationalCongruence_anti {K₁ K₂ : Set (CategoryTheory.Bundled.{w} L.Structure)}
    (h : K₁ ⊆ K₂) (α : Type w') :
    equationalCongruence K₂ α ≤ equationalCongruence K₁ α := fun _ _ ht A hA ↦ ht A (h hA)

/-- Over the empty class `∅`, `equationalCongruence ∅ α` is the universal congruence `⊤`. -/
@[simp] theorem equationalCongruence_empty (α : Type w') :
    equationalCongruence (∅ : Set (CategoryTheory.Bundled.{w} L.Structure)) α = ⊤ :=
  Congruence.ext fun _ _ ↦ ⟨fun _ ↦ trivial, fun _ _ hA ↦ False.elim hA⟩

/-- For every class `K` of bundled `L`-structures and variable type `α`,
`equationalCongruence K α` is a fully invariant congruence on `L.Term α`. -/
@[simp] theorem equationalCongruence_isFullyInvariant
    (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    (equationalCongruence K α).IsFullyInvariant := by
  rw [Congruence.isFullyInvariant_iff_subst]
  exact fun σ _ _ ht A hA ↦ (ht A hA).subst σ

/-- A congruence `c` on `L.Term α` is fully invariant if and only if `c` relates `t₁` and `t₂`
precisely when the quotient structure `c.Quotient` satisfies `t₁ ≈ t₂`. -/
theorem Congruence.isFullyInvariant_iff_quotient {α : Type w'}
    {c : L.Congruence (L.Term α)} :
    c.IsFullyInvariant ↔
      ∀ t₁ t₂ : L.Term α, (c t₁ t₂ ↔ SatisfiesEquation c.Quotient t₁ t₂) := by
  refine ⟨fun hc t₁ t₂ ↦ ⟨fun ht u ↦ ?_, fun hsat ↦ ?_⟩, fun h ↦ ?_⟩
  · choose σ hσ using fun a ↦ c.quotMk_surjective (u a)
    have hu : c.quotMk ∘ σ = u := funext hσ
    rw [← hu, c.realize_term_quotMk, c.realize_term_quotMk,
      Term.realize_term_eq_subst, Term.realize_term_eq_subst, c.quotMk_eq_iff]
    exact hc.subst σ ht
  · have hv₀ := hsat (c.quotMk ∘ Term.var)
    rw [c.realize_term_quotMk, c.realize_term_quotMk,
      Term.realize_var_id, Term.realize_var_id, c.quotMk_eq_iff] at hv₀
    exact hv₀
  · rw [Congruence.isFullyInvariant_iff_subst]
    exact fun σ t₁ t₂ ht ↦ (h _ _).mpr (((h t₁ t₂).mp ht).subst σ)

/-- A congruence `c` on `L.Term α` is fully invariant if and only if `c` equals the equational
congruence of its singleton quotient class `{c.Quotient}`. -/
theorem Congruence.isFullyInvariant_iff_eq_equationalCongruence {α : Type w'}
    {c : L.Congruence (L.Term α)} :
    c.IsFullyInvariant ↔
      c = equationalCongruence
        ({CategoryTheory.Bundled.of (c := L.Structure) c.Quotient} :
          Set (CategoryTheory.Bundled.{max u w'} L.Structure)) α := by
  rw [c.isFullyInvariant_iff_quotient, Congruence.ext_iff]
  refine forall₂_congr fun t₁ t₂ ↦ iff_congr Iff.rfl ?_
  rw [equationalCongruence_rel]
  exact ⟨fun h A hA ↦ by cases hA; exact h,
    fun h ↦ h (CategoryTheory.Bundled.of (c := L.Structure) c.Quotient) (Set.mem_singleton _)⟩

/-- The `K`-free `L`-structure `F_K(α)` on generators `α` relative to a class `K` of bundled
`L`-structures, defined as the quotient `(equationalCongruence K α).Quotient`. -/
def FreeAlgebra (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    Type (max u w') :=
  (equationalCongruence K α).Quotient

namespace FreeAlgebra

/-- Quotient `L`-structure on the relativized free algebra `FreeAlgebra K α`. -/
instance instStructureFreeAlgebra (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (α : Type w') : L.Structure (FreeAlgebra K α) :=
  inferInstanceAs <| L.Structure (equationalCongruence K α).Quotient

/-- Canonical surjective quotient `L`-homomorphism `L.Term α →[L] FreeAlgebra K α`. -/
def quotMk (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    L.Term α →[L] FreeAlgebra K α := (equationalCongruence K α).quotMk

/-- Definitional equality for `FreeAlgebra.quotMk`. -/
theorem quotMk_def (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    quotMk K α = (equationalCongruence K α).quotMk := rfl

/-- The canonical quotient homomorphism `FreeAlgebra.quotMk K α` is surjective. -/
theorem quotMk_surjective (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    Function.Surjective (quotMk K α) := (equationalCongruence K α).quotMk_surjective

/-- Two terms map to equal elements of `FreeAlgebra K α` iff they are related by
`equationalCongruence K α`. -/
@[simp, grind =] theorem quotMk_eq_iff {K : Set (CategoryTheory.Bundled.{w} L.Structure)}
    {α : Type w'} {t₁ t₂ : L.Term α} :
    quotMk K α t₁ = quotMk K α t₂ ↔ equationalCongruence K α t₁ t₂ :=
  (equationalCongruence K α).quotMk_eq_iff

/-- The kernel congruence of `FreeAlgebra.quotMk K α` is `equationalCongruence K α`. -/
@[simp] theorem ker_quotMk (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    Congruence.ker (quotMk K α) = equationalCongruence K α :=
  (equationalCongruence K α).ker_quotMk

/-- Canonical generator map `ι_{K, α} : α → FreeAlgebra K α` sending `a` to
`quotMk K α (Term.var a)`. -/
def iot (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') (a : α) :
    FreeAlgebra K α := quotMk K α (Term.var a)

/-- Definitional equality for `FreeAlgebra.iot`. -/
theorem iot_def (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    iot K α = quotMk K α ∘ Term.var := rfl

/-- Applying `FreeAlgebra.quotMk K α` to `Term.var a` yields `FreeAlgebra.iot K α a`. -/
@[simp, grind =] theorem quotMk_var {K : Set (CategoryTheory.Bundled.{w} L.Structure)}
    {α : Type w'} (a : α) : quotMk K α (Term.var a) = iot K α a := rfl

/-- Composing `FreeAlgebra.quotMk K α` with `Term.var` yields `FreeAlgebra.iot K α`. -/
@[simp] theorem quotMk_comp_var (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (α : Type w') : (quotMk K α : L.Term α → FreeAlgebra K α) ∘ Term.var = iot K α := rfl

/-- Induction principle for elements of `FreeAlgebra K α`. -/
@[elab_as_elim] protected theorem induction_on {K : Set (CategoryTheory.Bundled.{w} L.Structure)}
    {α : Type w'} {p : FreeAlgebra K α → Prop} (x : FreeAlgebra K α)
    (h : ∀ t : L.Term α, p (quotMk K α t)) : p x := Congruence.induction_on x h

/-- Induction principle for `Fin n`-tuples in `FreeAlgebra K α`. -/
@[elab_as_elim] protected theorem induction_on_fin
    {K : Set (CategoryTheory.Bundled.{w} L.Structure)} {α : Type w'} {n : ℕ}
    {p : (Fin n → FreeAlgebra K α) → Prop} (xs : Fin n → FreeAlgebra K α)
    (h : ∀ ts : Fin n → L.Term α, p (fun i ↦ quotMk K α (ts i))) : p xs :=
  Congruence.induction_on_fin xs h

/-- Function symbols on `FreeAlgebra K α` act via syntactic term formation under `quotMk`. -/
theorem funMap_quotMk (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w')
    {n : ℕ} (f : L.Functions n) (ts : Fin n → L.Term α) :
    Structure.funMap f (fun i ↦ quotMk K α (ts i)) = quotMk K α (Term.func f ts) :=
  (equationalCongruence K α).funMap_quotMk f ts

/-- Realizing a `β`-term `s` in `FreeAlgebra K α` along `quotMk K α ∘ σ` evaluates to
`quotMk K α (s.subst σ)`. -/
theorem realize_term_quotMk {K : Set (CategoryTheory.Bundled.{w} L.Structure)} {α : Type w'}
    {β : Type*} (s : L.Term β) (σ : β → L.Term α) :
    s.realize (quotMk K α ∘ σ) = quotMk K α (s.subst σ) := by
  rw [HomClass.realize_term (quotMk K α), Term.realize_term_eq_subst]

/-- Realizing a term `t : L.Term α` along the canonical generator map `iot K α` recovers
`quotMk K α t`. -/
theorem realize_iot {K : Set (CategoryTheory.Bundled.{w} L.Structure)} {α : Type w'}
    (t : L.Term α) : t.realize (iot K α) = quotMk K α t := by
  rw [iot_def, realize_term_quotMk, Term.subst_var]

section UniversalProperty

variable {K : Set (CategoryTheory.Bundled.{w} L.Structure)} {α : Type w'} {B : Type*}
  [L.Structure B]

/-- Universal lift `FreeAlgebra K α →[L] B` of a valuation `v : α → B` into any `L`-structure
`B` satisfying all `α`-identities of `K`. -/
def lift
    (hB : ∀ ⦃t₁ t₂ : L.Term α⦄,
      equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂)
    (v : α → B) : FreeAlgebra K α →[L] B :=
  (equationalCongruence K α).lift (Term.evalHom v) fun _ _ ht ↦ hB ht v

/-- Definitional equality for `FreeAlgebra.lift`. -/
theorem lift_def
    (hB : ∀ ⦃t₁ t₂ : L.Term α⦄,
      equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂)
    (v : α → B) :
    lift hB v = (equationalCongruence K α).lift (Term.evalHom v) fun _ _ ht ↦ hB ht v := rfl

/-- Evaluating `FreeAlgebra.lift hB v` on a quotient class `quotMk K α t` yields `t.realize v`. -/
@[simp, grind =] theorem lift_quotMk
    (hB : ∀ ⦃t₁ t₂ : L.Term α⦄,
      equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂)
    (v : α → B) (t : L.Term α) : lift hB v (quotMk K α t) = t.realize v := rfl

/-- Evaluating `FreeAlgebra.lift hB v` on a generator `iot K α a` yields `v a`. -/
@[simp, grind =] theorem lift_iot
    (hB : ∀ ⦃t₁ t₂ : L.Term α⦄,
      equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂)
    (v : α → B) (a : α) : lift hB v (iot K α a) = v a := rfl

/-- Pre-composing `FreeAlgebra.lift hB v` with `quotMk K α` yields `Term.evalHom v`. -/
@[simp] theorem lift_comp_quotMk
    (hB : ∀ ⦃t₁ t₂ : L.Term α⦄,
      equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂)
    (v : α → B) : (lift hB v).comp (quotMk K α) = Term.evalHom v :=
  (equationalCongruence K α).lift_comp_quotMk _ _

/-- Restricting `FreeAlgebra.lift hB v` along the generator map `iot K α` recovers `v`. -/
@[simp] theorem lift_comp_iot
    (hB : ∀ ⦃t₁ t₂ : L.Term α⦄,
      equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂)
    (v : α → B) : (lift hB v : FreeAlgebra K α → B) ∘ iot K α = v := rfl

/-- Two `L`-homomorphisms out of `FreeAlgebra K α` are equal when they agree on `iot K α a` for
every `a : α`. -/
theorem hom_ext {ψ₁ ψ₂ : FreeAlgebra K α →[L] B}
    (h : ∀ a, ψ₁ (iot K α a) = ψ₂ (iot K α a)) : ψ₁ = ψ₂ :=
  Congruence.hom_ext (c := equationalCongruence K α) (Term.hom_ext h)

/-- Uniqueness in the universal property of `FreeAlgebra K α`. -/
theorem lift_unique
    (hB : ∀ ⦃t₁ t₂ : L.Term α⦄,
      equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂)
    {v : α → B} {ψ : FreeAlgebra K α →[L] B}
    (hψ : (ψ : FreeAlgebra K α → B) ∘ iot K α = v) : ψ = lift hB v :=
  hom_ext (congr_fun hψ)

/-- Existence and uniqueness of the `L`-homomorphism `FreeAlgebra K α →[L] B` extending
`v : α → B` into any `L`-structure `B` satisfying all `α`-identities of `K`. -/
theorem existsUnique_hom
    (hB : ∀ ⦃t₁ t₂ : L.Term α⦄,
      equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂)
    (v : α → B) :
    ∃! ψ : FreeAlgebra K α →[L] B, (ψ : FreeAlgebra K α → B) ∘ iot K α = v :=
  ⟨lift hB v, rfl, fun _ h ↦ lift_unique hB h⟩

/-- `FreeAlgebra.lift hB v` is surjective whenever the valuation `v : α → B` is surjective. -/
theorem lift_surjective
    (hB : ∀ ⦃t₁ t₂ : L.Term α⦄,
      equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂)
    {v : α → B} (hv : Function.Surjective v) : Function.Surjective (lift hB v) :=
  fun b ↦ let ⟨a, ha⟩ := hv b; ⟨iot K α a, ha⟩

/-- Bundled universal property of `FreeAlgebra K α`: for any `B` satisfying all `α`-identities
of `K`, `L`-homomorphisms `FreeAlgebra K α →[L] B` correspond bijectively to valuations
`α → B`. -/
def liftEquiv
    (hB : ∀ ⦃t₁ t₂ : L.Term α⦄,
      equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂) :
    (FreeAlgebra K α →[L] B) ≃ (α → B) :=
  ⟨fun ψ ↦ (ψ : FreeAlgebra K α → B) ∘ iot K α, lift hB,
    fun _ ↦ (lift_unique hB rfl).symm, fun _ ↦ rfl⟩

/-- Definitional equality for `FreeAlgebra.liftEquiv`. -/
theorem liftEquiv_def
    (hB : ∀ ⦃t₁ t₂ : L.Term α⦄,
      equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂) :
    liftEquiv hB =
      ⟨fun ψ ↦ (ψ : FreeAlgebra K α → B) ∘ iot K α, lift hB,
        fun _ ↦ (lift_unique hB rfl).symm, fun _ ↦ rfl⟩ := rfl

/-- Forward action of `FreeAlgebra.liftEquiv`: evaluates `ψ` on generator `iot K α a`. -/
@[simp] theorem liftEquiv_apply
    (hB : ∀ ⦃t₁ t₂ : L.Term α⦄,
      equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂)
    (ψ : FreeAlgebra K α →[L] B) (a : α) : liftEquiv hB ψ a = ψ (iot K α a) := rfl

/-- Inverse action of `FreeAlgebra.liftEquiv`: lifts a valuation `v` via `FreeAlgebra.lift hB v`. -/
@[simp] theorem liftEquiv_symm_apply
    (hB : ∀ ⦃t₁ t₂ : L.Term α⦄,
      equationalCongruence K α t₁ t₂ → SatisfiesEquation B t₁ t₂)
    (v : α → B) : (liftEquiv hB).symm v = lift hB v := rfl

end UniversalProperty

/-- Universal lift `FreeAlgebra K α →[L] B` when `B` belongs directly to `K`. -/
def liftOfMem {K : Set (CategoryTheory.Bundled.{w} L.Structure)} {α : Type w'} {B : Type w}
    [L.Structure B] (hBK : CategoryTheory.Bundled.of (c := L.Structure) B ∈ K) (v : α → B) :
    FreeAlgebra K α →[L] B := lift (fun _ _ ht ↦ ht _ hBK) v

/-- Definitional equality for `FreeAlgebra.liftOfMem`. -/
theorem liftOfMem_def {K : Set (CategoryTheory.Bundled.{w} L.Structure)} {α : Type w'}
    {B : Type w} [L.Structure B] (hBK : CategoryTheory.Bundled.of (c := L.Structure) B ∈ K)
    (v : α → B) : liftOfMem hBK v = lift (fun _ _ ht ↦ ht _ hBK) v := rfl

/-- Evaluating `FreeAlgebra.liftOfMem hBK v` on `quotMk K α t` yields `t.realize v`. -/
@[simp, grind =] theorem liftOfMem_quotMk {K : Set (CategoryTheory.Bundled.{w} L.Structure)}
    {α : Type w'} {B : Type w} [L.Structure B]
    (hBK : CategoryTheory.Bundled.of (c := L.Structure) B ∈ K) (v : α → B) (t : L.Term α) :
    liftOfMem hBK v (quotMk K α t) = t.realize v := rfl

/-- Evaluating `FreeAlgebra.liftOfMem hBK v` on generator `iot K α a` yields `v a`. -/
@[simp, grind =] theorem liftOfMem_iot {K : Set (CategoryTheory.Bundled.{w} L.Structure)}
    {α : Type w'} {B : Type w} [L.Structure B]
    (hBK : CategoryTheory.Bundled.of (c := L.Structure) B ∈ K) (v : α → B) (a : α) :
    liftOfMem hBK v (iot K α a) = v a := rfl

/-- `FreeAlgebra K α` is generated as an `L`-substructure by `Set.range (FreeAlgebra.iot K α)`. -/
@[simp] theorem closure_range_iot
    (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    Substructure.closure L (Set.range (iot K α)) = ⊤ := by
  rw [iot_def, Set.range_comp, Substructure.closure_image, Term.closure_range_var,
    ← Hom.range_eq_map, Hom.range_eq_top]
  exact quotMk_surjective K α

/-- `FreeAlgebra K α` satisfies every formal equation `(s₁, s₂)` over any variable type `β`
that holds in all members of `K`. -/
theorem satisfiesEquation_of_equationalCongruence
    {K : Set (CategoryTheory.Bundled.{w} L.Structure)} (α : Type w') {β : Type*}
    {s₁ s₂ : L.Term β} (hs : equationalCongruence K β s₁ s₂) :
    SatisfiesEquation (FreeAlgebra K α) s₁ s₂ := by
  intro u
  choose σ hσ using fun b ↦ quotMk_surjective K α (u b)
  have hu : quotMk K α ∘ σ = u := funext hσ
  rw [← hu, realize_term_quotMk, realize_term_quotMk, quotMk_eq_iff]
  exact fun A hA ↦ (hs A hA).subst σ

/-- `FreeAlgebra K α` satisfies an `α`-equation `(t₁, t₂)` iff `(t₁, t₂)` holds in all members
of `K`. -/
theorem satisfiesEquation_iff_equationalCongruence
    {K : Set (CategoryTheory.Bundled.{w} L.Structure)} {α : Type w'} {t₁ t₂ : L.Term α} :
    SatisfiesEquation (FreeAlgebra K α) t₁ t₂ ↔ equationalCongruence K α t₁ t₂ :=
  ((equationalCongruence K α).isFullyInvariant_iff_quotient.mp
    (equationalCongruence_isFullyInvariant K α) t₁ t₂).symm

/-! #### Residual Embedding into a Direct Product -/

/-- Index type of `α`-identities failing in some structure of `K`. -/
def SeparatingIdx (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    Type (max u w') :=
  {p : L.Term α × L.Term α // ¬ equationalCongruence K α p.1 p.2}

/-- Every `j : SeparatingIdx K α` admits a witness structure `A ∈ K` and valuation `v : α → A`
at which the two terms of `j` evaluate to distinct elements. -/
theorem exists_separating (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (α : Type w') (j : SeparatingIdx K α) :
    ∃ A ∈ K, ∃ v : α → A, j.val.1.realize v ≠ j.val.2.realize v := by
  have hj := j.property
  rw [equationalCongruence_rel] at hj
  push Not at hj
  rcases hj with ⟨A, hA, hv⟩
  rw [satisfiesEquation_iff (L := L)] at hv
  push Not at hv
  exact ⟨A, hA, hv⟩

/-- Chosen witness structure `A_j ∈ K` refuting the non-identity `j : SeparatingIdx K α`. -/
noncomputable def separatingStruct (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (α : Type w') (j : SeparatingIdx K α) : CategoryTheory.Bundled.{w} L.Structure :=
  (exists_separating K α j).choose

/-- Every separating witness structure `separatingStruct K α j` belongs to `K`. -/
theorem separatingStruct_mem (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (α : Type w') (j : SeparatingIdx K α) : separatingStruct K α j ∈ K :=
  (exists_separating K α j).choose_spec.1

/-- Chosen valuation `v_j : α → separatingStruct K α j` separating `j.1.1` and `j.1.2`. -/
noncomputable def separatingVal (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (α : Type w') (j : SeparatingIdx K α) : α → separatingStruct K α j :=
  (exists_separating K α j).choose_spec.2.choose

/-- `separatingVal K α j` distinguishes the two terms of `j : SeparatingIdx K α`. -/
theorem separatingVal_ne (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (α : Type w') (j : SeparatingIdx K α) :
    j.val.1.realize (separatingVal K α j) ≠ j.val.2.realize (separatingVal K α j) :=
  (exists_separating K α j).choose_spec.2.choose_spec

/-- Canonical injective product `L`-homomorphism from `FreeAlgebra K α` into
`∀ j : SeparatingIdx K α, separatingStruct K α j`. -/
noncomputable def residualHom (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    FreeAlgebra K α →[L] ∀ j : SeparatingIdx K α, separatingStruct K α j :=
  (equationalCongruence K α).lift (Hom.pi fun j ↦ Term.evalHom (separatingVal K α j))
    fun _ _ ht ↦ funext fun j ↦ ht _ (separatingStruct_mem K α j) (separatingVal K α j)

/-- Definitional equality for `FreeAlgebra.residualHom`. -/
theorem residualHom_def (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    residualHom K α =
      (equationalCongruence K α).lift (Hom.pi fun j ↦ Term.evalHom (separatingVal K α j))
        (fun _ _ ht ↦ funext fun j ↦
          ht _ (separatingStruct_mem K α j) (separatingVal K α j)) := rfl

/-- Coordinate `j` of `residualHom K α (quotMk K α t)` evaluates `t` at `separatingVal K α j`. -/
@[simp, grind =] theorem residualHom_quotMk_apply
    (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w')
    (t : L.Term α) (j : SeparatingIdx K α) :
    residualHom K α (quotMk K α t) j = t.realize (separatingVal K α j) := rfl

/-- Coordinate `j` of `residualHom K α (iot K α a)` equals `separatingVal K α j a`. -/
@[simp, grind =] theorem residualHom_iot_apply
    (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w')
    (a : α) (j : SeparatingIdx K α) :
    residualHom K α (iot K α a) j = separatingVal K α j a := rfl

/-- `residualHom K α` is injective for every first-order language `L`. -/
theorem residualHom_injective (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    Function.Injective (residualHom K α) := by
  refine ((equationalCongruence K α).injective_lift_iff _).mpr ?_
  refine le_antisymm (fun _ _ ht ↦ funext fun j ↦
    ht _ (separatingStruct_mem K α j) (separatingVal K α j)) fun t₁ t₂ hker ↦ ?_
  by_contra hnot
  let j₀ : SeparatingIdx K α := ⟨(t₁, t₂), hnot⟩
  have hj₀ := congr_fun (Congruence.ker_rel _ |>.mp hker) j₀
  exact separatingVal_ne K α j₀ hj₀

/-- Residual `L`-embedding of `FreeAlgebra K α` into the direct product
`∀ j : SeparatingIdx K α, separatingStruct K α j` of structures in `K` when `L` is algebraic. -/
noncomputable def residualEmbedding [L.IsAlgebraic]
    (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    FreeAlgebra K α ↪[L] ∀ j : SeparatingIdx K α, separatingStruct K α j :=
  Embedding.ofInjective (residualHom_injective K α)

/-- The underlying `L`-homomorphism of `FreeAlgebra.residualEmbedding K α` is `residualHom K α`. -/
theorem residualEmbedding_def [L.IsAlgebraic]
    (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w') :
    (residualEmbedding K α).toHom = residualHom K α :=
  Embedding.ofInjective_toHom _

/-- Coordinate `j` of `residualEmbedding K α (quotMk K α t)` evaluates `t` at
`separatingVal K α j`. -/
@[simp, grind =] theorem residualEmbedding_quotMk_apply [L.IsAlgebraic]
    (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w')
    (t : L.Term α) (j : SeparatingIdx K α) :
    residualEmbedding K α (quotMk K α t) j = t.realize (separatingVal K α j) := rfl

/-- Coordinate `j` of `residualEmbedding K α (iot K α a)` equals `separatingVal K α j a`. -/
@[simp, grind =] theorem residualEmbedding_iot_apply [L.IsAlgebraic]
    (K : Set (CategoryTheory.Bundled.{w} L.Structure)) (α : Type w')
    (a : α) (j : SeparatingIdx K α) :
    residualEmbedding K α (iot K α a) j = separatingVal K α j a := rfl

end FreeAlgebra

end EquationalAndFree

/-! ### Non-Vacuity and Non-Tautology Witnesses over `Language.ring` -/

section RingWitnesses

/-- Left-hand side `x₀ * x₁` of the multiplicative commutativity identity in `Language.ring`. -/
def ringMulCommLHS : Language.ring.Term (Fin 2) := Term.var 0 * Term.var 1

/-- Definitional equality for `ringMulCommLHS`. -/
theorem ringMulCommLHS_def :
    ringMulCommLHS = (Term.var 0 * Term.var 1 : Language.ring.Term (Fin 2)) := rfl

/-- Right-hand side `x₁ * x₀` of the multiplicative commutativity identity in
`Language.ring`. -/
def ringMulCommRHS : Language.ring.Term (Fin 2) := Term.var 1 * Term.var 0

/-- Definitional equality for `ringMulCommRHS`. -/
theorem ringMulCommRHS_def :
    ringMulCommRHS = (Term.var 1 * Term.var 0 : Language.ring.Term (Fin 2)) := rfl

/-- Positive witness: `ℤ` satisfies the multiplicative commutativity equation
`x₀ * x₁ ≈ x₁ * x₀` over `Language.ring`. -/
theorem int_satisfiesEquation_mul_comm :
    let _ := FirstOrder.Ring.compatibleRingOfRing ℤ
    SatisfiesEquation ℤ ringMulCommLHS ringMulCommRHS :=
  fun v ↦ mul_comm (v 0) (v 1)

/-- Negative witness: `2 × 2` integer matrices `Matrix (Fin 2) (Fin 2) ℤ` fail the multiplicative
commutativity equation `x₀ * x₁ ≈ x₁ * x₀` over `Language.ring`. -/
theorem not_matrix_int_satisfiesEquation_mul_comm :
    let _ := FirstOrder.Ring.compatibleRingOfRing (Matrix (Fin 2) (Fin 2) ℤ)
    ¬ SatisfiesEquation (Matrix (Fin 2) (Fin 2) ℤ) ringMulCommLHS ringMulCommRHS := by
  intro _ hsat
  let e01 : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e10 : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have h00 : (e01 * e10) 0 0 = (e10 * e01) 0 0 :=
    congr_fun (congr_fun (hsat ![e01, e10]) 0) 0
  revert h00
  decide

/-- Combined non-vacuity and non-tautology witness for `SatisfiesEquation` on nontrivial rings. -/
theorem exists_satisfiesEquation_and_not_satisfiesEquation :
    let _ := FirstOrder.Ring.compatibleRingOfRing ℤ
    let _ := FirstOrder.Ring.compatibleRingOfRing (Matrix (Fin 2) (Fin 2) ℤ)
    ∃ t₁ t₂ : Language.ring.Term (Fin 2),
      t₁ ≠ t₂ ∧ SatisfiesEquation ℤ t₁ t₂ ∧
        ¬ SatisfiesEquation (Matrix (Fin 2) (Fin 2) ℤ) t₁ t₂ :=
  let _ := FirstOrder.Ring.compatibleRingOfRing ℤ
  let _ := FirstOrder.Ring.compatibleRingOfRing (Matrix (Fin 2) (Fin 2) ℤ)
  ⟨ringMulCommLHS, ringMulCommRHS,
    fun hEq ↦ not_matrix_int_satisfiesEquation_mul_comm (hEq ▸ SatisfiesEquation.refl _ _),
    int_satisfiesEquation_mul_comm, not_matrix_int_satisfiesEquation_mul_comm⟩

/-- Positive witness for `Congruence.IsFullyInvariant`: there exists a proper nontrivial congruence
`⊥ < c < ⊤` on `Language.ring.Term (Fin 2)` that is fully invariant. -/
theorem Congruence.exists_isFullyInvariant_nontrivial :
    ∃ c : Language.ring.Congruence (Language.ring.Term (Fin 2)),
      c ≠ ⊥ ∧ c ≠ ⊤ ∧ c.IsFullyInvariant := by
  let _ : FirstOrder.Ring.CompatibleRing ℤ := FirstOrder.Ring.compatibleRingOfRing ℤ
  let zBundled : CategoryTheory.Bundled.{0} Language.ring.Structure :=
    CategoryTheory.Bundled.of (c := Language.ring.Structure) ℤ
  let K : Set (CategoryTheory.Bundled.{0} Language.ring.Structure) := {zBundled}
  refine ⟨equationalCongruence K (Fin 2), ?_, ?_,
    equationalCongruence_isFullyInvariant K (Fin 2)⟩
  · intro hbot
    have hcomm : equationalCongruence K (Fin 2) ringMulCommLHS ringMulCommRHS := by
      rw [equationalCongruence_rel]
      rintro A hA
      cases hA
      exact int_satisfiesEquation_mul_comm
    rw [hbot, Congruence.bot_rel] at hcomm
    let _ := FirstOrder.Ring.compatibleRingOfRing (Matrix (Fin 2) (Fin 2) ℤ)
    exact not_matrix_int_satisfiesEquation_mul_comm (hcomm ▸ SatisfiesEquation.refl _ _)
  · intro htop
    have h01 : equationalCongruence K (Fin 2) 0 1 := htop ▸ Congruence.top_rel 0 1
    have hZ : (0 : ℤ) = 1 :=
      (equationalCongruence_rel.mp h01) zBundled (Set.mem_singleton _) fun _ ↦ (0 : ℤ)
    omega

/-- Negative witness for `Congruence.IsFullyInvariant`: there exists a proper nontrivial congruence
`⊥ < c < ⊤` on `Language.ring.Term (Fin 2)` that is not fully invariant. -/
theorem Congruence.exists_not_isFullyInvariant_nontrivial :
    ∃ c : Language.ring.Congruence (Language.ring.Term (Fin 2)),
      c ≠ ⊥ ∧ c ≠ ⊤ ∧ ¬ c.IsFullyInvariant := by
  let _ : FirstOrder.Ring.CompatibleRing ℤ := FirstOrder.Ring.compatibleRingOfRing ℤ
  let v₀ : Fin 2 → ℤ := ![0, 1]
  let c : Language.ring.Congruence (Language.ring.Term (Fin 2)) :=
    Congruence.ker (Term.evalHom v₀)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro hbot
    have hrel : c (Term.var 0) 0 := (Congruence.ker_rel _).mpr rfl
    rw [hbot, Congruence.bot_rel] at hrel
    have heval : (1 : ℤ) = 0 := congrArg (Term.realize (![1, 0] : Fin 2 → ℤ)) hrel
    omega
  · intro htop
    have h01 : c 0 1 := htop ▸ Congruence.top_rel 0 1
    have hZ : (0 : ℤ) = 1 := (Congruence.ker_rel _).mp h01
    omega
  · intro hfi
    have hrel : c (Term.var 0) 0 := (Congruence.ker_rel _).mpr rfl
    have hsub : (1 : ℤ) = 0 := (Congruence.ker_rel _).mp (hfi.subst (fun _ ↦ Term.var 1) hrel)
    omega

end RingWitnesses

end FirstOrder.Language
