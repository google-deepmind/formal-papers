module

public import PaperLib.ModelTheory.UniversalAlgebra.Congruence
public import PaperLib.ModelTheory.UniversalAlgebra.TermAlgebra
public import PaperLib.ModelTheory.UniversalAlgebra.Variety

import Mathlib.Data.Finset.Image
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.ModelTheory.Term.Substitution

/-!
# Sentential Logics, Equational Consequence, Deductive Filters, and the Leibniz Hierarchy

This module develops reusable Abstract Algebraic Logic (AAL) infrastructure over an arbitrary
first-order language `L : FirstOrder.Language.{u, v}`, built directly on universal-algebraic
congruences, syntactic term algebras, and equational model classes from
`PaperLib.ModelTheory.UniversalAlgebra`. Formulas are represented canonically as `L`-terms
`L.Term ℕ` over countably many propositional variables `ℕ`, and algebras of type `L` are
`L`-structures (`CategoryTheory.Bundled.{w} L.Structure`).

## Main declarations

- `FirstOrder.Language.EqConseq`, `FirstOrder.Language.EqConseqSet`,
  `FirstOrder.Language.EqInterderivable`, `FirstOrder.Language.EqValid`,
  `FirstOrder.Language.relCongruences`: equational consequence, equational validity, and relative
  `K`-congruences `Con_K(A)` on an `L`-structure `A`.
- `FirstOrder.Language.SententialLogic`, `FirstOrder.Language.SententialLogic.mkOfEntails`,
  `FirstOrder.Language.DeductiveFilter`, `FirstOrder.Language.DeductiveFilter.filterGen`,
  `FirstOrder.Language.DeductiveFilter.comap`: structural consequence relations on `L.Term ℕ`,
  theories, finitarity, and the complete lattice of deductive filters `Fi_S(A)` on `A`.
- `FirstOrder.Language.substEq1`, `FirstOrder.Language.applyEqTrans`,
  `FirstOrder.Language.applyEqTransSet`, `FirstOrder.Language.pairSubst`,
  `FirstOrder.Language.applyFormTrans`, `FirstOrder.Language.applyFormTransSet`: syntactic
  translations `τ(φ)`, `τ(Γ)`, `Δ(φ, ψ)`, and `Δ(Θ)` and their realization/substitution laws.
- `FirstOrder.Language.HasAlgSemantics`, `FirstOrder.Language.HasAlgebraizingPair`,
  `FirstOrder.Language.IsAlgebraizableWrt`, `FirstOrder.Language.IsFinitelyAlgebraizableWrt`,
  `FirstOrder.Language.IsAlgebraizable`, `FirstOrder.Language.IsFinitelyAlgebraizable`,
  `FirstOrder.Language.IsEquivAlgSemantics`: `τ(x)`-algebraic semantics, Blok–Pigozzi
  algebraizability `(ALG1)`–`(ALG4)`, and equivalent algebraic semantics.
- `FirstOrder.Language.IsProtoalgebraicFormulas`, `FirstOrder.Language.IsProtoalgebraic`,
  `FirstOrder.Language.IsCongruenceFormulas`, `FirstOrder.Language.IsEquivalential`,
  `FirstOrder.Language.IsFinitelyEquivalential`, `FirstOrder.Language.impTerm`,
  `FirstOrder.Language.IsImplicative`: protoalgebraic, equivalential, finitely equivalential, and
  implicative sentential logics in the Leibniz hierarchy.
- `FirstOrder.Language.HasAlgSemantics.subst_congr`,
  `FirstOrder.Language.IsCongruenceFormulas.subst_term`,
  `FirstOrder.Language.IsCongruenceFormulas.symm`,
  `FirstOrder.Language.IsCongruenceFormulas.trans`,
  `FirstOrder.Language.IsCongruenceFormulas.interderivable`,
  `FirstOrder.Language.IsFinitelyEquivalential.exists_finite_subset_congruenceFormulas`:
  contextual replacement for `τ`-algebraic semantics, equivalence/replacement laws and uniqueness up
  to interderivability for congruence formulas, and finite-subset reduction of congruence formulas
  for finitary finitely equivalential logics.

## References

* Willem J. Blok and Don Pigozzi, *Algebraizable Logics*, Memoirs of the AMS 77(396) (1989).
* Josep Maria Font, *Abstract Algebraic Logic: An Introductory Textbook*, College Publications
  (2016).
* Janusz Czelakowski, *Protoalgebraic Logics*, Trends in Logic 10, Kluwer (2001); Helena
  Rasiowa, *An Algebraic Approach to Non-Classical Logics*, North-Holland (1974).
* Jonte Deakin and Ian Shillito, *Bi-intuitionistic logics through the abstract algebraic logic
  lens*, arXiv:2503.17159 (2025; CC BY 4.0; prior Rocq mechanization of abstract algebraic
  logic: https://github.com/ianshil/algbiint).
-/

@[expose] public section

universe u v w w'

open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### 1. Equational Consequence and Relative Congruences -/

section EquationalConsequence

variable {L : Language.{u, v}}

/-- Equational consequence `Θ ⊨_K e` over a class `K` of bundled `L`-structures. -/
def EqConseq (K : Set (Bundled.{w} L.Structure)) (Θ : Set (L.Term ℕ × L.Term ℕ))
    (e : L.Term ℕ × L.Term ℕ) : Prop :=
  ∀ A ∈ K, ∀ v : ℕ → A, (∀ p ∈ Θ, p.1.realize v = p.2.realize v) → e.1.realize v = e.2.realize v

/-- Definitional equality for `EqConseq`. -/
theorem eqConseq_def (K : Set (Bundled.{w} L.Structure)) (Θ : Set (L.Term ℕ × L.Term ℕ))
    (e : L.Term ℕ × L.Term ℕ) :
    EqConseq K Θ e = (∀ A ∈ K, ∀ v : ℕ → A,
      (∀ p ∈ Θ, p.1.realize v = p.2.realize v) → e.1.realize v = e.2.realize v) := rfl

@[simp, grind =] theorem eqConseq_iff {K : Set (Bundled.{w} L.Structure)}
    {Θ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ} :
    EqConseq K Θ e ↔ ∀ A ∈ K, ∀ v : ℕ → A,
      (∀ p ∈ Θ, p.1.realize v = p.2.realize v) → e.1.realize v = e.2.realize v := Iff.rfl

/-- Set-level equational consequence `Θ ⊨_K Ξ`. -/
def EqConseqSet (K : Set (Bundled.{w} L.Structure)) (Θ Ξ : Set (L.Term ℕ × L.Term ℕ)) : Prop :=
  ∀ e ∈ Ξ, EqConseq K Θ e

/-- Definitional equality for `EqConseqSet`. -/
theorem eqConseqSet_def (K : Set (Bundled.{w} L.Structure)) (Θ Ξ : Set (L.Term ℕ × L.Term ℕ)) :
    EqConseqSet K Θ Ξ = ∀ e ∈ Ξ, EqConseq K Θ e := rfl

@[simp, grind =] theorem eqConseqSet_iff {K : Set (Bundled.{w} L.Structure)}
    {Θ Ξ : Set (L.Term ℕ × L.Term ℕ)} : EqConseqSet K Θ Ξ ↔ ∀ e ∈ Ξ, EqConseq K Θ e := Iff.rfl

/-- Equational interderivability `Θ =|=_{K} Ξ` over `K`. -/
def EqInterderivable (K : Set (Bundled.{w} L.Structure)) (Θ Ξ : Set (L.Term ℕ × L.Term ℕ)) : Prop :=
  EqConseqSet K Θ Ξ ∧ EqConseqSet K Ξ Θ

/-- Definitional equality for `EqInterderivable`. -/
theorem eqInterderivable_def (K : Set (Bundled.{w} L.Structure))
    (Θ Ξ : Set (L.Term ℕ × L.Term ℕ)) :
    EqInterderivable K Θ Ξ = (EqConseqSet K Θ Ξ ∧ EqConseqSet K Ξ Θ) := rfl

@[simp, grind =] theorem eqInterderivable_iff {K : Set (Bundled.{w} L.Structure)}
    {Θ Ξ : Set (L.Term ℕ × L.Term ℕ)} :
    EqInterderivable K Θ Ξ ↔ EqConseqSet K Θ Ξ ∧ EqConseqSet K Ξ Θ := Iff.rfl

/-- Equational validity `⊨_K e` of an equation `e` across `K` (`EqConseq K ∅ e`). -/
def EqValid (K : Set (Bundled.{w} L.Structure)) (e : L.Term ℕ × L.Term ℕ) : Prop :=
  EqConseq K ∅ e

/-- Definitional equality for `EqValid`. -/
theorem eqValid_def (K : Set (Bundled.{w} L.Structure)) (e : L.Term ℕ × L.Term ℕ) :
    EqValid K e = EqConseq K ∅ e := rfl

/-- Equational consequence from `∅` holds iff every `A ∈ K` satisfies `e.1 ≈ e.2`. -/
@[grind =] theorem eqConseq_empty_iff {K : Set (Bundled.{w} L.Structure)}
    {e : L.Term ℕ × L.Term ℕ} :
    EqConseq K ∅ e ↔ ∀ A ∈ K, SatisfiesEquation A e.1 e.2 := by
  simp [EqConseq, satisfiesEquation_iff]

@[simp, grind =] theorem eqValid_iff {K : Set (Bundled.{w} L.Structure)}
    {e : L.Term ℕ × L.Term ℕ} : EqValid K e ↔ ∀ A ∈ K, SatisfiesEquation A e.1 e.2 :=
  eqConseq_empty_iff

/-- Identity law for `EqConseq`: if `e ∈ Θ`, then `EqConseq K Θ e`. -/
theorem EqConseq.id {K : Set (Bundled.{w} L.Structure)} {Θ : Set (L.Term ℕ × L.Term ℕ)}
    {e : L.Term ℕ × L.Term ℕ} (he : e ∈ Θ) : EqConseq K Θ e := fun _ _ _ hv ↦ hv e he

/-- Reflexivity of equational consequence: `Θ ⊨_K (t, t)`. -/
theorem EqConseq.refl_eq (K : Set (Bundled.{w} L.Structure)) (Θ : Set (L.Term ℕ × L.Term ℕ))
    (t : L.Term ℕ) : EqConseq K Θ (t, t) := fun _ _ _ _ ↦ rfl

/-- Symmetry of equational consequence in the target equation. -/
theorem EqConseq.symm_eq {K : Set (Bundled.{w} L.Structure)} {Θ : Set (L.Term ℕ × L.Term ℕ)}
    {t₁ t₂ : L.Term ℕ} (h : EqConseq K Θ (t₁, t₂)) : EqConseq K Θ (t₂, t₁) :=
  fun A hA v hv ↦ (h A hA v hv).symm

/-- Transitivity of equational consequence in the target equation. -/
theorem EqConseq.trans_eq {K : Set (Bundled.{w} L.Structure)} {Θ : Set (L.Term ℕ × L.Term ℕ)}
    {t₁ t₂ t₃ : L.Term ℕ} (h₁ : EqConseq K Θ (t₁, t₂)) (h₂ : EqConseq K Θ (t₂, t₃)) :
    EqConseq K Θ (t₁, t₃) := fun A hA v hv ↦ (h₁ A hA v hv).trans (h₂ A hA v hv)

/-- Monotonicity of `EqConseq` in the equation premise set `Θ`. -/
theorem EqConseq.mono {K : Set (Bundled.{w} L.Structure)} {Θ Ξ : Set (L.Term ℕ × L.Term ℕ)}
    {e : L.Term ℕ × L.Term ℕ} (h : EqConseq K Θ e) (hsub : Θ ⊆ Ξ) : EqConseq K Ξ e :=
  fun A hA v hv ↦ h A hA v fun p hp ↦ hv p (hsub hp)

/-- Antitonicity of `EqConseq` in the algebra class `K`. -/
theorem EqConseq.anti_class {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    {Θ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ}
    (hK : K₁ ⊆ K₂) (h : EqConseq K₂ Θ e) : EqConseq K₁ Θ e := fun A hA ↦ h A (hK hA)

/-- Cut (transitivity) law for `EqConseq`. -/
theorem EqConseq.cut {K : Set (Bundled.{w} L.Structure)} {Θ Ξ : Set (L.Term ℕ × L.Term ℕ)}
    {e : L.Term ℕ × L.Term ℕ} (h₁ : EqConseq K Θ e) (h₂ : ∀ p ∈ Θ, EqConseq K Ξ p) :
    EqConseq K Ξ e := fun A hA v hv ↦ h₁ A hA v fun p hp ↦ h₂ p hp A hA v hv

/-- Substitution invariance (structurality) of `EqConseq` under `σ : ℕ → L.Term ℕ`. -/
theorem EqConseq.subst {K : Set (Bundled.{w} L.Structure)} {Θ : Set (L.Term ℕ × L.Term ℕ)}
    {e : L.Term ℕ × L.Term ℕ} (σ : ℕ → L.Term ℕ) (h : EqConseq K Θ e) :
    EqConseq K ((fun p ↦ (p.1.subst σ, p.2.subst σ)) '' Θ) (e.1.subst σ, e.2.subst σ) := by
  intro A hA v hv; dsimp only; rw [Term.realize_subst, Term.realize_subst]
  refine h A hA (fun n ↦ (σ n).realize v) fun p hp ↦ ?_
  simpa only [Term.realize_subst] using hv (p.1.subst σ, p.2.subst σ) ⟨p, hp, rfl⟩

/-- Subset inclusion implies `EqConseqSet`. -/
theorem EqConseqSet.of_subset {K : Set (Bundled.{w} L.Structure)}
    {Θ Ξ : Set (L.Term ℕ × L.Term ℕ)} (h : Ξ ⊆ Θ) : EqConseqSet K Θ Ξ :=
  fun _ he ↦ EqConseq.id (h he)

/-- Reflexivity of `EqConseqSet`. -/
theorem EqConseqSet.refl (K : Set (Bundled.{w} L.Structure)) (Θ : Set (L.Term ℕ × L.Term ℕ)) :
    EqConseqSet K Θ Θ := EqConseqSet.of_subset Set.Subset.rfl

/-- Monotonicity of `EqConseqSet` in the premise set. -/
theorem EqConseqSet.mono_left {K : Set (Bundled.{w} L.Structure)}
    {Θ₁ Θ₂ Ξ : Set (L.Term ℕ × L.Term ℕ)} (h : EqConseqSet K Θ₁ Ξ) (hsub : Θ₁ ⊆ Θ₂) :
    EqConseqSet K Θ₂ Ξ := fun e he ↦ (h e he).mono hsub

/-- Antitonicity of `EqConseqSet` in the conclusion set. -/
theorem EqConseqSet.mono_right {K : Set (Bundled.{w} L.Structure)}
    {Θ Ξ₁ Ξ₂ : Set (L.Term ℕ × L.Term ℕ)} (h : EqConseqSet K Θ Ξ₂) (hsub : Ξ₁ ⊆ Ξ₂) :
    EqConseqSet K Θ Ξ₁ := fun e he ↦ h e (hsub he)

/-- Cut / transitivity law for `EqConseqSet`. -/
theorem EqConseqSet.trans {K : Set (Bundled.{w} L.Structure)}
    {Θ₁ Θ₂ Θ₃ : Set (L.Term ℕ × L.Term ℕ)}
    (h₁₂ : EqConseqSet K Θ₁ Θ₂) (h₂₃ : EqConseqSet K Θ₂ Θ₃) : EqConseqSet K Θ₁ Θ₃ :=
  fun e he ↦ (h₂₃ e he).cut h₁₂

/-- Substitution invariance of `EqConseqSet`. -/
theorem EqConseqSet.subst {K : Set (Bundled.{w} L.Structure)}
    {Θ Ξ : Set (L.Term ℕ × L.Term ℕ)} (σ : ℕ → L.Term ℕ) (h : EqConseqSet K Θ Ξ) :
    EqConseqSet K ((fun p ↦ (p.1.subst σ, p.2.subst σ)) '' Θ)
      ((fun p ↦ (p.1.subst σ, p.2.subst σ)) '' Ξ) := by
  rintro _ ⟨e, he, rfl⟩; exact (h e he).subst σ

theorem eqConseqSet_singleton_right {K : Set (Bundled.{w} L.Structure)}
    {Θ : Set (L.Term ℕ × L.Term ℕ)} {e : L.Term ℕ × L.Term ℕ} :
    EqConseqSet K Θ {e} ↔ EqConseq K Θ e := by simp [EqConseqSet]

theorem eqConseqSet_empty_right (K : Set (Bundled.{w} L.Structure))
    (Θ : Set (L.Term ℕ × L.Term ℕ)) : EqConseqSet K Θ ∅ := fun _ he ↦ False.elim he

/-- Reflexivity of `EqInterderivable`. -/
theorem EqInterderivable.refl (K : Set (Bundled.{w} L.Structure))
    (Θ : Set (L.Term ℕ × L.Term ℕ)) : EqInterderivable K Θ Θ :=
  ⟨EqConseqSet.refl K Θ, EqConseqSet.refl K Θ⟩

/-- Symmetry of `EqInterderivable`. -/
theorem EqInterderivable.symm {K : Set (Bundled.{w} L.Structure)}
    {Θ Ξ : Set (L.Term ℕ × L.Term ℕ)} (h : EqInterderivable K Θ Ξ) : EqInterderivable K Ξ Θ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `EqInterderivable`. -/
theorem EqInterderivable.trans {K : Set (Bundled.{w} L.Structure)}
    {Θ₁ Θ₂ Θ₃ : Set (L.Term ℕ × L.Term ℕ)}
    (h₁₂ : EqInterderivable K Θ₁ Θ₂) (h₂₃ : EqInterderivable K Θ₂ Θ₃) :
    EqInterderivable K Θ₁ Θ₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Substitution invariance of `EqInterderivable`. -/
theorem EqInterderivable.subst {K : Set (Bundled.{w} L.Structure)}
    {Θ Ξ : Set (L.Term ℕ × L.Term ℕ)} (σ : ℕ → L.Term ℕ) (h : EqInterderivable K Θ Ξ) :
    EqInterderivable K ((fun p ↦ (p.1.subst σ, p.2.subst σ)) '' Θ)
      ((fun p ↦ (p.1.subst σ, p.2.subst σ)) '' Ξ) := ⟨h.1.subst σ, h.2.subst σ⟩

/-- The type `Con_K(A)` of relative `K`-congruences on an `L`-structure `A`. -/
def relCongruences (K : Set (Bundled.{w} L.Structure)) (A : Type w) [L.Structure A] : Type w :=
  {θ : L.Congruence A // Bundled.of (c := L.Structure) θ.Quotient ∈ K}

/-- Definitional equality for `relCongruences`. -/
theorem relCongruences_def (K : Set (Bundled.{w} L.Structure)) (A : Type w) [L.Structure A] :
    relCongruences K A = {θ : L.Congruence A // Bundled.of (c := L.Structure) θ.Quotient ∈ K} := rfl

/-- Partial order on `relCongruences K A` inherited from `L.Congruence A` via `Subtype`. -/
instance instPartialOrderRelCongruences (K : Set (Bundled.{w} L.Structure)) (A : Type w)
    [L.Structure A] : PartialOrder (relCongruences K A) :=
  inferInstanceAs <| PartialOrder {θ : L.Congruence A //
    Bundled.of (c := L.Structure) θ.Quotient ∈ K}

@[grind =] theorem relCongruences_mk_le_mk {K : Set (Bundled.{w} L.Structure)} {A : Type w}
    [L.Structure A] {θ₁ θ₂ : L.Congruence A}
    {h₁ : Bundled.of (c := L.Structure) θ₁.Quotient ∈ K}
    {h₂ : Bundled.of (c := L.Structure) θ₂.Quotient ∈ K} :
    (⟨θ₁, h₁⟩ : relCongruences K A) ≤ ⟨θ₂, h₂⟩ ↔ θ₁ ≤ θ₂ := Iff.rfl

@[simp, grind =] theorem relCongruences_val_le_val {K : Set (Bundled.{w} L.Structure)} {A : Type w}
    [L.Structure A] {c₁ c₂ : relCongruences K A} : (c₁.val : L.Congruence A) ≤ c₂.val ↔ c₁ ≤ c₂ :=
  Iff.rfl

@[ext] theorem relCongruences_ext {K : Set (Bundled.{w} L.Structure)} {A : Type w} [L.Structure A]
    {c₁ c₂ : relCongruences K A} (h : ∀ x y : A, c₁.val x y ↔ c₂.val x y) : c₁ = c₂ :=
  Subtype.ext (Congruence.ext h)

/-- Every relative congruence `c : relCongruences K A` has quotient `c.1.Quotient` in `K`. -/
theorem relCongruences_quotient_mem {K : Set (Bundled.{w} L.Structure)} {A : Type w}
    [L.Structure A] (c : relCongruences K A) :
    Bundled.of (c := L.Structure) c.val.Quotient ∈ K := c.property

end EquationalConsequence

/-! ### 2. Sentential Logics and Deductive Filters -/

section SententialLogicAndFilters

/-- A structural sentential logic (Tarski–Łoś–Suszko consequence relation) over `L`, represented by
its consequence `ClosureOperator (Set (L.Term ℕ))` together with substitution invariance. -/
structure SententialLogic (L : Language.{u, v}) where
  /-- Syntactic consequence closure operator `Cn_S : ClosureOperator (Set (L.Term ℕ))`. -/
  cnOperator : ClosureOperator (Set (L.Term ℕ))
  /-- Structurality (substitution invariance) of syntactic consequence. -/
  subst_mem' : ∀ {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ} (σ : ℕ → L.Term ℕ),
    φ ∈ cnOperator Γ → φ.subst σ ∈ cnOperator ((fun t ↦ t.subst σ) '' Γ)

namespace SententialLogic

variable {L : Language.{u, v}}

/-- Syntactic entailment relation `Γ ⊢_S φ` of a sentential logic `S`. -/
def entails (S : SententialLogic L) (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ) : Prop :=
  φ ∈ S.cnOperator Γ

/-- Definitional equality for `SententialLogic.entails`. -/
theorem entails_def (S : SententialLogic L) (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ) :
    S.entails Γ φ = (φ ∈ S.cnOperator Γ) := rfl

/-- Construct a `SententialLogic L` from an entailment relation satisfying `(I)`, `(M)`, `(C)`,
and `(S)`. -/
def mkOfEntails (entails : Set (L.Term ℕ) → L.Term ℕ → Prop)
    (id' : ∀ {Γ φ}, φ ∈ Γ → entails Γ φ)
    (mono' : ∀ {Γ Δ φ}, entails Γ φ → Γ ⊆ Δ → entails Δ φ)
    (cut' : ∀ {Γ Δ φ}, entails Γ φ → (∀ ψ ∈ Γ, entails Δ ψ) → entails Δ φ)
    (subst' : ∀ {Γ φ} (σ : ℕ → L.Term ℕ),
      entails Γ φ → entails ((fun t ↦ t.subst σ) '' Γ) (φ.subst σ)) :
    SententialLogic L where
  cnOperator := ClosureOperator.mk' (fun Γ ↦ {φ | entails Γ φ})
    (fun _ _ h _ hφ ↦ mono' hφ h) (fun _ _ hφ ↦ id' hφ) (fun _ _ hφ ↦ cut' hφ fun _ hψ ↦ hψ)
  subst_mem' σ h := subst' σ h

@[simp, grind =] theorem entails_mkOfEntails (entails : Set (L.Term ℕ) → L.Term ℕ → Prop)
    (id' : ∀ {Γ φ}, φ ∈ Γ → entails Γ φ)
    (mono' : ∀ {Γ Δ φ}, entails Γ φ → Γ ⊆ Δ → entails Δ φ)
    (cut' : ∀ {Γ Δ φ}, entails Γ φ → (∀ ψ ∈ Γ, entails Δ ψ) → entails Δ φ)
    (subst' : ∀ {Γ φ} (σ : ℕ → L.Term ℕ),
      entails Γ φ → entails ((fun t ↦ t.subst σ) '' Γ) (φ.subst σ))
    (Γ : Set (L.Term ℕ)) (φ : L.Term ℕ) :
    (mkOfEntails entails id' mono' cut' subst').entails Γ φ ↔ entails Γ φ := Iff.rfl

/-- Extensionality for `SententialLogic L`. -/
@[ext] theorem ext {S₁ S₂ : SententialLogic L} (h : ∀ Γ φ, S₁.entails Γ φ ↔ S₂.entails Γ φ) :
    S₁ = S₂ := by
  rcases S₁ with ⟨c₁, _⟩; rcases S₂ with ⟨c₂, _⟩; congr; ext Γ φ; exact h Γ φ

/-- Identity law `(I)`: if `φ ∈ Γ`, then `S.entails Γ φ`. -/
theorem id (S : SententialLogic L) {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ} (h : φ ∈ Γ) :
    S.entails Γ φ := S.cnOperator.le_closure Γ h

/-- Monotonicity law `(M)`: if `S.entails Γ φ` and `Γ ⊆ Δ`, then `S.entails Δ φ`. -/
theorem mono (S : SententialLogic L) {Γ Δ : Set (L.Term ℕ)} {φ : L.Term ℕ}
    (h : S.entails Γ φ) (hsub : Γ ⊆ Δ) : S.entails Δ φ := S.cnOperator.monotone hsub h

/-- Cut law `(C)`: if `S.entails Γ φ` and `∀ ψ ∈ Γ, S.entails Δ ψ`, then `S.entails Δ φ`. -/
theorem cut (S : SententialLogic L) {Γ Δ : Set (L.Term ℕ)} {φ : L.Term ℕ}
    (h : S.entails Γ φ) (hΓ : ∀ ψ ∈ Γ, S.entails Δ ψ) : S.entails Δ φ :=
  S.cnOperator.closure_min hΓ (S.cnOperator.isClosed_closure Δ) h

/-- Structurality law `(S)`: `S.entails Γ φ` implies `S.entails (subst σ '' Γ) (φ.subst σ)`. -/
theorem subst (S : SententialLogic L) {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ}
    (σ : ℕ → L.Term ℕ) (h : S.entails Γ φ) :
    S.entails ((fun t ↦ t.subst σ) '' Γ) (φ.subst σ) := S.subst_mem' σ h

/-- Substitution invariance of theoremhood (`Γ = ∅`). -/
theorem subst_empty (S : SententialLogic L) {φ : L.Term ℕ} (σ : ℕ → L.Term ℕ)
    (h : S.entails ∅ φ) : S.entails ∅ (φ.subst σ) := by simpa using S.subst σ h

/-- Theoremhood `⊢_S φ`, defined as `S.entails ∅ φ`. -/
def IsTheorem (S : SententialLogic L) (φ : L.Term ℕ) : Prop := S.entails ∅ φ

/-- Definitional equality for `SententialLogic.IsTheorem`. -/
theorem isTheorem_def (S : SententialLogic L) (φ : L.Term ℕ) :
    S.IsTheorem φ = S.entails ∅ φ := rfl

@[simp, grind =] theorem isTheorem_iff {S : SententialLogic L} {φ : L.Term ℕ} :
    S.IsTheorem φ ↔ S.entails ∅ φ := Iff.rfl

/-- Every theorem of `S` is entailed by any context `Γ`. -/
theorem IsTheorem.entails {S : SententialLogic L} {φ : L.Term ℕ} (h : S.IsTheorem φ)
    (Γ : Set (L.Term ℕ)) : S.entails Γ φ := S.mono h (Set.empty_subset Γ)

/-- Theorems of `S` are closed under arbitrary substitutions `σ : ℕ → L.Term ℕ`. -/
theorem IsTheorem.subst {S : SententialLogic L} {φ : L.Term ℕ} (h : S.IsTheorem φ)
    (σ : ℕ → L.Term ℕ) : S.IsTheorem (φ.subst σ) := S.subst_empty σ h

/-- Set-to-set entailment `Γ ⊢_S Δ`: `∀ φ ∈ Δ, S.entails Γ φ`. -/
def EntailsSet (S : SententialLogic L) (Γ Δ : Set (L.Term ℕ)) : Prop :=
  ∀ φ ∈ Δ, S.entails Γ φ

/-- Definitional equality for `SententialLogic.EntailsSet`. -/
theorem entailsSet_def (S : SententialLogic L) (Γ Δ : Set (L.Term ℕ)) :
    S.EntailsSet Γ Δ = ∀ φ ∈ Δ, S.entails Γ φ := rfl

@[simp, grind =] theorem entailsSet_iff {S : SententialLogic L} {Γ Δ : Set (L.Term ℕ)} :
    S.EntailsSet Γ Δ ↔ ∀ φ ∈ Δ, S.entails Γ φ := Iff.rfl

/-- Syntactic interderivability `Γ ⊣⊢_S Δ`. -/
def Interderivable (S : SententialLogic L) (Γ Δ : Set (L.Term ℕ)) : Prop :=
  S.EntailsSet Γ Δ ∧ S.EntailsSet Δ Γ

/-- Definitional equality for `SententialLogic.Interderivable`. -/
theorem interderivable_def (S : SententialLogic L) (Γ Δ : Set (L.Term ℕ)) :
    S.Interderivable Γ Δ = (S.EntailsSet Γ Δ ∧ S.EntailsSet Δ Γ) := rfl

@[simp, grind =] theorem interderivable_iff {S : SententialLogic L} {Γ Δ : Set (L.Term ℕ)} :
    S.Interderivable Γ Δ ↔ S.EntailsSet Γ Δ ∧ S.EntailsSet Δ Γ := Iff.rfl

/-- A set `Γ` of formulas is an `S`-*theory* if `∀ φ, S.entails Γ φ → φ ∈ Γ`. -/
def IsTheory (S : SententialLogic L) (Γ : Set (L.Term ℕ)) : Prop :=
  ∀ φ, S.entails Γ φ → φ ∈ Γ

/-- Definitional equality for `SententialLogic.IsTheory`. -/
theorem isTheory_def (S : SententialLogic L) (Γ : Set (L.Term ℕ)) :
    S.IsTheory Γ = ∀ φ, S.entails Γ φ → φ ∈ Γ := rfl

@[simp, grind =] theorem isTheory_iff {S : SententialLogic L} {Γ : Set (L.Term ℕ)} :
    S.IsTheory Γ ↔ ∀ φ, S.entails Γ φ → φ ∈ Γ := Iff.rfl

/-- A sentential logic `S` is *finitary* if every entailment is witnessed by a finite subset. -/
def IsFinitary (S : SententialLogic L) : Prop :=
  ∀ ⦃Γ : Set (L.Term ℕ)⦄ ⦃φ : L.Term ℕ⦄, S.entails Γ φ →
    ∃ Δ : Finset (L.Term ℕ), (Δ : Set (L.Term ℕ)) ⊆ Γ ∧ S.entails (Δ : Set (L.Term ℕ)) φ

/-- Definitional equality for `SententialLogic.IsFinitary`. -/
theorem isFinitary_def (S : SententialLogic L) :
    S.IsFinitary = ∀ ⦃Γ : Set (L.Term ℕ)⦄ ⦃φ : L.Term ℕ⦄, S.entails Γ φ →
      ∃ Δ : Finset (L.Term ℕ), (Δ : Set (L.Term ℕ)) ⊆ Γ ∧ S.entails (Δ : Set (L.Term ℕ)) φ := rfl

/-- Syntactic consequence set `Cn_S(Γ) = {φ | S.entails Γ φ}`. -/
def cn (S : SententialLogic L) (Γ : Set (L.Term ℕ)) : Set (L.Term ℕ) := {φ | S.entails Γ φ}

/-- Definitional equality for `SententialLogic.cn`. -/
theorem cn_def (S : SententialLogic L) (Γ : Set (L.Term ℕ)) : S.cn Γ = {φ | S.entails Γ φ} := rfl

@[simp, grind =] theorem mem_cn_iff (S : SententialLogic L) {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ} :
    φ ∈ S.cn Γ ↔ S.entails Γ φ := Iff.rfl

/-- For every set `Γ`, `S.cn Γ` is an `S`-theory. -/
theorem isTheory_cn (S : SententialLogic L) (Γ : Set (L.Term ℕ)) : S.IsTheory (S.cn Γ) :=
  fun _ hφ ↦ S.cut hφ fun _ hψ ↦ hψ

/-- `Γ` is an `S`-theory iff `S.cn Γ = Γ`. -/
theorem isTheory_iff_cn_eq {S : SententialLogic L} {Γ : Set (L.Term ℕ)} :
    S.IsTheory Γ ↔ S.cn Γ = Γ :=
  ⟨fun h ↦ Set.Subset.antisymm (fun φ hφ ↦ h φ hφ) fun _ hφ ↦ S.id hφ, fun h _ hφ ↦ h ▸ hφ⟩

/-- Subset inclusion `Δ ⊆ Γ` implies `S.EntailsSet Γ Δ`. -/
theorem EntailsSet.of_subset {S : SententialLogic L} {Γ Δ : Set (L.Term ℕ)} (h : Δ ⊆ Γ) :
    S.EntailsSet Γ Δ := fun _ hφ ↦ S.id (h hφ)

/-- Reflexivity of `EntailsSet`. -/
theorem EntailsSet.refl (S : SententialLogic L) (Γ : Set (L.Term ℕ)) : S.EntailsSet Γ Γ :=
  EntailsSet.of_subset Set.Subset.rfl

/-- Transitivity (cut) of `EntailsSet`. -/
theorem EntailsSet.trans {S : SententialLogic L} {Γ₁ Γ₂ Γ₃ : Set (L.Term ℕ)}
    (h₁₂ : S.EntailsSet Γ₁ Γ₂) (h₂₃ : S.EntailsSet Γ₂ Γ₃) : S.EntailsSet Γ₁ Γ₃ :=
  fun φ hφ ↦ S.cut (h₂₃ φ hφ) h₁₂

/-- Monotonicity of `EntailsSet` in the premise set. -/
theorem EntailsSet.mono_left {S : SententialLogic L} {Γ₁ Γ₂ Δ : Set (L.Term ℕ)}
    (h : S.EntailsSet Γ₁ Δ) (hsub : Γ₁ ⊆ Γ₂) : S.EntailsSet Γ₂ Δ :=
  fun φ hφ ↦ S.mono (h φ hφ) hsub

/-- Antitonicity of `EntailsSet` in the conclusion set. -/
theorem EntailsSet.mono_right {S : SententialLogic L} {Γ Δ₁ Δ₂ : Set (L.Term ℕ)}
    (h : S.EntailsSet Γ Δ₂) (hsub : Δ₁ ⊆ Δ₂) : S.EntailsSet Γ Δ₁ :=
  fun φ hφ ↦ h φ (hsub hφ)

/-- Cut with a single formula: `S.EntailsSet Γ Δ → S.entails Δ φ → S.entails Γ φ`. -/
theorem EntailsSet.cut_single {S : SententialLogic L} {Γ Δ : Set (L.Term ℕ)} {φ : L.Term ℕ}
    (hΓΔ : S.EntailsSet Γ Δ) (hφ : S.entails Δ φ) : S.entails Γ φ := S.cut hφ hΓΔ

/-- Substitution invariance of `EntailsSet`. -/
theorem EntailsSet.subst {S : SententialLogic L} {Γ Δ : Set (L.Term ℕ)}
    (σ : ℕ → L.Term ℕ) (h : S.EntailsSet Γ Δ) :
    S.EntailsSet ((fun t ↦ t.subst σ) '' Γ) ((fun t ↦ t.subst σ) '' Δ) := by
  rintro _ ⟨φ, hφ, rfl⟩; exact S.subst σ (h φ hφ)

theorem entailsSet_singleton_right {S : SententialLogic L} {Γ : Set (L.Term ℕ)}
    {φ : L.Term ℕ} : S.EntailsSet Γ {φ} ↔ S.entails Γ φ := by simp [EntailsSet]

theorem entailsSet_empty_right (S : SententialLogic L) (Γ : Set (L.Term ℕ)) :
    S.EntailsSet Γ ∅ := fun _ hφ ↦ False.elim hφ

/-- Reflexivity of `Interderivable`. -/
theorem Interderivable.refl (S : SententialLogic L) (Γ : Set (L.Term ℕ)) :
    S.Interderivable Γ Γ := ⟨EntailsSet.refl S Γ, EntailsSet.refl S Γ⟩

/-- Symmetry of `Interderivable`. -/
theorem Interderivable.symm {S : SententialLogic L} {Γ Δ : Set (L.Term ℕ)}
    (h : S.Interderivable Γ Δ) : S.Interderivable Δ Γ := ⟨h.2, h.1⟩

/-- Transitivity of `Interderivable`. -/
theorem Interderivable.trans {S : SententialLogic L} {Γ₁ Γ₂ Γ₃ : Set (L.Term ℕ)}
    (h₁₂ : S.Interderivable Γ₁ Γ₂) (h₂₃ : S.Interderivable Γ₂ Γ₃) :
    S.Interderivable Γ₁ Γ₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Substitution invariance of `Interderivable`. -/
theorem Interderivable.subst {S : SententialLogic L} {Γ Δ : Set (L.Term ℕ)}
    (σ : ℕ → L.Term ℕ) (h : S.Interderivable Γ Δ) :
    S.Interderivable ((fun t ↦ t.subst σ) '' Γ) ((fun t ↦ t.subst σ) '' Δ) :=
  ⟨h.1.subst σ, h.2.subst σ⟩

/-- Interderivable premise sets entail the exact same formulas. -/
theorem Interderivable.entails_iff {S : SententialLogic L} {Γ Δ : Set (L.Term ℕ)}
    (h : S.Interderivable Γ Δ) {φ : L.Term ℕ} : S.entails Γ φ ↔ S.entails Δ φ :=
  ⟨fun hφ ↦ S.cut hφ h.2, fun hφ ↦ S.cut hφ h.1⟩

end SententialLogic

/-- A deductive `S`-filter (`Fi_S(A)`) on an `L`-structure `A` for a sentential logic `S`. -/
structure DeductiveFilter {L : Language.{u, v}} (S : SententialLogic L)
    (A : Type w) [L.Structure A] where
  /-- Underlying carrier set of the deductive filter. -/
  carrier : Set A
  /-- Closure under `S`-entailment along all valuations `v : ℕ → A`. -/
  closed' : ∀ {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ}, S.entails Γ φ →
    ∀ v : ℕ → A, (∀ γ ∈ Γ, γ.realize v ∈ carrier) → φ.realize v ∈ carrier

namespace DeductiveFilter

variable {L : Language.{u, v}} {S : SententialLogic L} {A : Type w} [L.Structure A]

/-- `SetLike` coercion of a deductive filter to `Set A`. -/
instance instSetLike : SetLike (DeductiveFilter S A) A where
  coe F := F.carrier
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Partial order on `DeductiveFilter S A` by set inclusion. -/
instance instPartialOrder : PartialOrder (DeductiveFilter S A) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

/-- Definitional characterization of `F ≤ G` on deductive filters. -/
theorem le_def {F G : DeductiveFilter S A} : F ≤ G ↔ (F : Set A) ⊆ G := Iff.rfl

@[simp] theorem mem_carrier {F : DeductiveFilter S A} {a : A} : a ∈ F.carrier ↔ a ∈ F := Iff.rfl

@[simp] theorem coe_mk (s : Set A)
    (hs : ∀ {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ}, S.entails Γ φ →
      ∀ v : ℕ → A, (∀ γ ∈ Γ, γ.realize v ∈ s) → φ.realize v ∈ s) :
    ((⟨s, hs⟩ : DeductiveFilter S A) : Set A) = s := rfl

@[simp] theorem mem_mk {s : Set A}
    {hs : ∀ {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ}, S.entails Γ φ →
      ∀ v : ℕ → A, (∀ γ ∈ Γ, γ.realize v ∈ s) → φ.realize v ∈ s} {a : A} :
    a ∈ (⟨s, hs⟩ : DeductiveFilter S A) ↔ a ∈ s := Iff.rfl

/-- Extensionality for deductive filters. -/
@[ext] theorem ext {F G : DeductiveFilter S A} (h : ∀ a, a ∈ F ↔ a ∈ G) : F = G := SetLike.ext h

/-- Closure of a deductive filter `F` under `S`-entailment along `v : ℕ → A`. -/
theorem closed (F : DeductiveFilter S A) {Γ : Set (L.Term ℕ)} {φ : L.Term ℕ}
    (h : S.entails Γ φ) (v : ℕ → A) (hv : ∀ γ ∈ Γ, γ.realize v ∈ F) : φ.realize v ∈ F :=
  F.closed' h v hv

/-- Every deductive filter contains the realization of every theorem of `S`. -/
theorem realize_mem_of_isTheorem (F : DeductiveFilter S A) {φ : L.Term ℕ}
    (hφ : S.IsTheorem φ) (v : ℕ → A) : φ.realize v ∈ F :=
  F.closed hφ v fun _ h ↦ False.elim h

/-- Greatest deductive filter `⊤ = Set.univ` on `A`. -/
instance instTop : Top (DeductiveFilter S A) := ⟨⟨Set.univ, fun _ _ _ ↦ trivial⟩⟩

@[simp] theorem mem_top (a : A) : a ∈ (⊤ : DeductiveFilter S A) := trivial

@[simp, grind =] theorem coe_top : ((⊤ : DeductiveFilter S A) : Set A) = Set.univ := rfl

/-- Binary intersection of deductive filters. -/
instance instMin : Min (DeductiveFilter S A) :=
  ⟨fun F G ↦ ⟨F ∩ G, fun h v hv ↦
    ⟨F.closed h v fun γ hγ ↦ (hv γ hγ).1, G.closed h v fun γ hγ ↦ (hv γ hγ).2⟩⟩⟩

@[simp, grind =] theorem coe_inf (F G : DeductiveFilter S A) :
    ((F ⊓ G : DeductiveFilter S A) : Set A) = (F : Set A) ∩ G := rfl

@[simp, grind =] theorem mem_inf {F G : DeductiveFilter S A} {a : A} :
    a ∈ F ⊓ G ↔ a ∈ F ∧ a ∈ G := Iff.rfl

/-- Arbitrary set infimum (intersection) of deductive filters. -/
instance instInfSet : InfSet (DeductiveFilter S A) where
  sInf 𝓕 := ⟨⋂ F ∈ 𝓕, (F : Set A), fun h v hv ↦
    Set.mem_iInter₂.mpr fun F hF ↦ F.closed h v fun γ hγ ↦ Set.mem_iInter₂.mp (hv γ hγ) F hF⟩

@[simp, grind =] theorem coe_sInf (𝓕 : Set (DeductiveFilter S A)) :
    ((sInf 𝓕 : DeductiveFilter S A) : Set A) = ⋂ F ∈ 𝓕, (F : Set A) := rfl

@[simp, grind =] theorem mem_sInf {𝓕 : Set (DeductiveFilter S A)} {a : A} :
    a ∈ sInf 𝓕 ↔ ∀ F ∈ 𝓕, a ∈ F := Set.mem_iInter₂

/-- Complete lattice structure on `DeductiveFilter S A` ordered by set inclusion. -/
instance instCompleteLattice : CompleteLattice (DeductiveFilter S A) where
  __ := completeLatticeOfInf (DeductiveFilter S A) fun _ ↦
    ⟨fun F hF _ ha ↦ mem_sInf.mp ha F hF, fun _ hle _ ha ↦ mem_sInf.mpr fun _ hF ↦ hle hF ha⟩
  inf := (· ⊓ ·)
  inf_le_left _ _ _ ha := ha.1
  inf_le_right _ _ _ ha := ha.2
  le_inf _ _ _ h₁ h₂ _ ha := ⟨h₁ ha, h₂ ha⟩
  top := ⊤
  le_top _ _ _ := trivial

/-- `DeductiveFilter S A` is inhabited by `⊤`. -/
instance instInhabited : Inhabited (DeductiveFilter S A) := ⟨⊤⟩

@[simp, grind =] theorem mem_iInf {ι : Sort*} {F : ι → DeductiveFilter S A} {a : A} :
    a ∈ (⨅ i, F i) ↔ ∀ i, a ∈ F i := by simp [iInf]

variable (S A) in
/-- The deductive filter `Fg_S^A(X)` generated by `X : Set A`. -/
def filterGen (X : Set A) : DeductiveFilter S A := sInf {F : DeductiveFilter S A | X ⊆ F}

/-- Definitional equality for `DeductiveFilter.filterGen`. -/
theorem filterGen_def (X : Set A) : filterGen S A X = sInf {F : DeductiveFilter S A | X ⊆ F} := rfl

/-- Membership characterization of `filterGen S A X`. -/
theorem mem_filterGen_iff {X : Set A} {a : A} :
    a ∈ filterGen S A X ↔ ∀ F : DeductiveFilter S A, X ⊆ F → a ∈ F := by simp [filterGen]

/-- Every generator in `X` belongs to `filterGen S A X`. -/
theorem subset_filterGen (X : Set A) : X ⊆ (filterGen S A X : Set A) :=
  fun _ ha ↦ mem_filterGen_iff.mpr fun _ hXF ↦ hXF ha

/-- Galois property: `filterGen S A X ≤ F` iff `X ⊆ F`. -/
@[simp, grind =] theorem filterGen_le_iff {X : Set A} {F : DeductiveFilter S A} :
    filterGen S A X ≤ F ↔ X ⊆ (F : Set A) :=
  ⟨(subset_filterGen X).trans, fun hXF ↦ sInf_le hXF⟩

/-- Monotonicity of `filterGen S A`. -/
theorem filterGen_mono {X Y : Set A} (h : X ⊆ Y) : filterGen S A X ≤ filterGen S A Y :=
  filterGen_le_iff.mpr (h.trans (subset_filterGen Y))

@[simp] theorem filterGen_coe (F : DeductiveFilter S A) : filterGen S A (F : Set A) = F :=
  le_antisymm (filterGen_le_iff.mpr Set.Subset.rfl) (le_def.mpr (subset_filterGen (F : Set A)))

@[simp] theorem filterGen_empty : filterGen S A ∅ = ⊥ :=
  le_antisymm (sInf_le (Set.empty_subset _)) bot_le

/-- Pullback of a deductive filter `F` along an `L`-homomorphism `f : A →[L] B`. -/
def comap {B : Type w'} [L.Structure B] (f : A →[L] B) (F : DeductiveFilter S B) :
    DeductiveFilter S A where
  carrier := f ⁻¹' F
  closed' {_ φ} h v hv := by
    change f (φ.realize v) ∈ F
    rw [← HomClass.realize_term f]
    refine F.closed h (f ∘ v) fun γ hγ ↦ ?_
    rw [HomClass.realize_term f]
    exact hv γ hγ

/-- Definitional equality for `DeductiveFilter.comap`. -/
theorem comap_def {B : Type w'} [L.Structure B] (f : A →[L] B) (F : DeductiveFilter S B) :
    (comap f F : Set A) = f ⁻¹' F := rfl

@[simp, grind =] theorem mem_comap {B : Type w'} [L.Structure B] {f : A →[L] B}
    {F : DeductiveFilter S B} {a : A} : a ∈ comap f F ↔ f a ∈ F := Iff.rfl

@[simp] theorem coe_comap {B : Type w'} [L.Structure B] (f : A →[L] B) (F : DeductiveFilter S B) :
    ((comap f F : DeductiveFilter S A) : Set A) = f ⁻¹' F := rfl

/-- Monotonicity of `DeductiveFilter.comap`. -/
theorem comap_mono {B : Type w'} [L.Structure B] (f : A →[L] B)
    {F₁ F₂ : DeductiveFilter S B} (h : F₁ ≤ F₂) : comap f F₁ ≤ comap f F₂ := fun _ ha ↦ h ha

@[simp] theorem comap_id (F : DeductiveFilter S A) : comap (Hom.id L A) F = F :=
  ext fun _ ↦ Iff.rfl

theorem comap_comp {B C : Type*} [L.Structure B] [L.Structure C]
    (g : B →[L] C) (f : A →[L] B) (F : DeductiveFilter S C) :
    comap (g.comp f) F = comap f (comap g F) := ext fun _ ↦ Iff.rfl

/-- Every `S`-theory `T` defines a deductive filter on `L.Term ℕ`. -/
def ofTheory {T : Set (L.Term ℕ)} (hT : S.IsTheory T) : DeductiveFilter S (L.Term ℕ) where
  carrier := T
  closed' {_ _} h v hv := by
    rw [Term.realize_term_eq_subst]
    refine hT _ (S.cut (S.subst v h) ?_)
    rintro _ ⟨γ, hγ, rfl⟩
    have hγ' : γ.subst v ∈ T := Term.realize_term_eq_subst v γ ▸ hv γ hγ
    exact S.id hγ'

@[simp] theorem mem_ofTheory {T : Set (L.Term ℕ)} {hT : S.IsTheory T} {φ : L.Term ℕ} :
    φ ∈ ofTheory hT ↔ φ ∈ T := Iff.rfl

/-- Every deductive filter `F` on `L.Term ℕ` is an `S`-theory. -/
theorem isTheory_coe (F : DeductiveFilter S (L.Term ℕ)) : S.IsTheory (F : Set (L.Term ℕ)) := by
  intro φ hφ
  have h : (φ.realize Term.var : L.Term ℕ) ∈ F := F.closed hφ Term.var fun γ hγ ↦ by
    rw [Term.realize_var_id]; exact hγ
  rwa [Term.realize_var_id] at h

end DeductiveFilter

end SententialLogicAndFilters

/-! ### 3. Translators, Algebraic Semantics, Algebraizability, and the Leibniz Hierarchy -/

section TranslatorsAndHierarchy

variable {L : Language.{u, v}}

/-- Substitute `φ : L.Term ℕ` into both sides of `e : L.Term (Fin 1) × L.Term (Fin 1)`. -/
def substEq1 (e : L.Term (Fin 1) × L.Term (Fin 1)) (φ : L.Term ℕ) : L.Term ℕ × L.Term ℕ :=
  (e.1.subst (fun _ ↦ φ), e.2.subst (fun _ ↦ φ))

/-- Definitional equality for `substEq1`. -/
theorem substEq1_def (e : L.Term (Fin 1) × L.Term (Fin 1)) (φ : L.Term ℕ) :
    substEq1 e φ = (e.1.subst (fun _ ↦ φ), e.2.subst (fun _ ↦ φ)) := rfl

@[simp, grind =] theorem substEq1_fst (e : L.Term (Fin 1) × L.Term (Fin 1)) (φ : L.Term ℕ) :
    (substEq1 e φ).1 = e.1.subst (fun _ ↦ φ) := rfl

@[simp, grind =] theorem substEq1_snd (e : L.Term (Fin 1) × L.Term (Fin 1)) (φ : L.Term ℕ) :
    (substEq1 e φ).2 = e.2.subst (fun _ ↦ φ) := rfl

private lemma realize_subst_const {A : Type*} [L.Structure A] {α : Type*} (t : L.Term α)
    (φ : L.Term ℕ) (v : ℕ → A) :
    (t.subst (fun _ : α ↦ φ)).realize v = t.realize (fun _ : α ↦ φ.realize v) := by
  rw [Term.realize_subst]

/-- Apply 1-variable defining equations `τ(x)` to a formula `φ`, producing `τ(φ)`. -/
def applyEqTrans (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (φ : L.Term ℕ) :
    Set (L.Term ℕ × L.Term ℕ) := (fun e ↦ substEq1 e φ) '' τ

/-- Definitional equality for `applyEqTrans`. -/
theorem applyEqTrans_def (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (φ : L.Term ℕ) :
    applyEqTrans τ φ = (fun e ↦ substEq1 e φ) '' τ := rfl

@[simp, grind =] theorem mem_applyEqTrans_iff {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {φ : L.Term ℕ} {p : L.Term ℕ × L.Term ℕ} :
    p ∈ applyEqTrans τ φ ↔ ∃ e ∈ τ, substEq1 e φ = p := Iff.rfl

@[simp] theorem applyEqTrans_empty (φ : L.Term ℕ) :
    applyEqTrans (∅ : Set (L.Term (Fin 1) × L.Term (Fin 1))) φ = ∅ := Set.image_empty _

@[simp] theorem applyEqTrans_singleton (e : L.Term (Fin 1) × L.Term (Fin 1)) (φ : L.Term ℕ) :
    applyEqTrans {e} φ = {substEq1 e φ} := Set.image_singleton

/-- Monotonicity of `applyEqTrans` in `τ`. -/
theorem applyEqTrans_mono {τ₁ τ₂ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    (h : τ₁ ⊆ τ₂) (φ : L.Term ℕ) : applyEqTrans τ₁ φ ⊆ applyEqTrans τ₂ φ := Set.image_mono h

/-- `applyEqTrans` commutes with syntactic substitution `σ : ℕ → L.Term ℕ`. -/
theorem subst_image_applyEqTrans (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (φ : L.Term ℕ)
    (σ : ℕ → L.Term ℕ) :
    (fun p : L.Term ℕ × L.Term ℕ ↦ (p.1.subst σ, p.2.subst σ)) '' applyEqTrans τ φ =
      applyEqTrans τ (φ.subst σ) := by
  ext p; simp only [Set.mem_image, mem_applyEqTrans_iff, exists_exists_and_eq_and]
  exact exists_congr fun e ↦ and_congr_right fun _ ↦ by simp [substEq1]

/-- Apply `τ(x)` to a set of formulas `Γ`, producing `τ(Γ) = ⋃ γ ∈ Γ, τ(γ)`. -/
def applyEqTransSet (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (Γ : Set (L.Term ℕ)) :
    Set (L.Term ℕ × L.Term ℕ) := ⋃ γ ∈ Γ, applyEqTrans τ γ

/-- Definitional equality for `applyEqTransSet`. -/
theorem applyEqTransSet_def (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (Γ : Set (L.Term ℕ)) :
    applyEqTransSet τ Γ = ⋃ γ ∈ Γ, applyEqTrans τ γ := rfl

@[simp, grind =] theorem mem_applyEqTransSet_iff {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Γ : Set (L.Term ℕ)} {p : L.Term ℕ × L.Term ℕ} :
    p ∈ applyEqTransSet τ Γ ↔ ∃ γ ∈ Γ, p ∈ applyEqTrans τ γ := by simp [applyEqTransSet]

@[simp] theorem applyEqTransSet_empty_right (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) :
    applyEqTransSet τ ∅ = ∅ := by simp [applyEqTransSet]

@[simp] theorem applyEqTransSet_empty_left (Γ : Set (L.Term ℕ)) :
    applyEqTransSet (∅ : Set (L.Term (Fin 1) × L.Term (Fin 1))) Γ = ∅ := by simp [applyEqTransSet]

@[simp] theorem applyEqTransSet_singleton (τ : Set (L.Term (Fin 1) × L.Term (Fin 1)))
    (φ : L.Term ℕ) : applyEqTransSet τ {φ} = applyEqTrans τ φ := by simp [applyEqTransSet]

@[simp] theorem applyEqTransSet_union (τ : Set (L.Term (Fin 1) × L.Term (Fin 1)))
    (Γ₁ Γ₂ : Set (L.Term ℕ)) :
    applyEqTransSet τ (Γ₁ ∪ Γ₂) = applyEqTransSet τ Γ₁ ∪ applyEqTransSet τ Γ₂ := by
  rw [applyEqTransSet_def, applyEqTransSet_def, applyEqTransSet_def, Set.biUnion_union]

@[simp] theorem applyEqTransSet_insert (τ : Set (L.Term (Fin 1) × L.Term (Fin 1)))
    (φ : L.Term ℕ) (Γ : Set (L.Term ℕ)) :
    applyEqTransSet τ (insert φ Γ) = applyEqTrans τ φ ∪ applyEqTransSet τ Γ := by
  simp [applyEqTransSet]

/-- Monotonicity of `applyEqTransSet` in `Γ`. -/
theorem applyEqTransSet_mono_right (τ : Set (L.Term (Fin 1) × L.Term (Fin 1)))
    {Γ₁ Γ₂ : Set (L.Term ℕ)} (h : Γ₁ ⊆ Γ₂) :
    applyEqTransSet τ Γ₁ ⊆ applyEqTransSet τ Γ₂ := Set.biUnion_mono h fun _ _ ↦ Set.Subset.rfl

/-- `applyEqTransSet` commutes with syntactic substitution `σ : ℕ → L.Term ℕ`. -/
theorem applyEqTransSet_image_subst (τ : Set (L.Term (Fin 1) × L.Term (Fin 1)))
    (Γ : Set (L.Term ℕ)) (σ : ℕ → L.Term ℕ) :
    applyEqTransSet τ ((fun t ↦ t.subst σ) '' Γ) =
      (fun p : L.Term ℕ × L.Term ℕ ↦ (p.1.subst σ, p.2.subst σ)) '' applyEqTransSet τ Γ := by
  ext p; simp only [mem_applyEqTransSet_iff, Set.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨γ, hγ, hp⟩; rw [← subst_image_applyEqTrans] at hp
    rcases hp with ⟨q, hq, rfl⟩; exact ⟨q, ⟨γ, hγ, hq⟩, rfl⟩
  · rintro ⟨q, ⟨γ, hγ, hq⟩, rfl⟩
    exact ⟨γ, hγ, subst_image_applyEqTrans τ γ σ ▸ ⟨q, hq, rfl⟩⟩

/-- Binary variable assignment `Fin 2 → L.Term ℕ` mapping `0 ↦ φ` and `1 ↦ ψ`. -/
def pairSubst (φ ψ : L.Term ℕ) : Fin 2 → L.Term ℕ := fun i ↦ if i.val = 0 then φ else ψ

/-- Definitional equality for `pairSubst`. -/
theorem pairSubst_def (φ ψ : L.Term ℕ) :
    pairSubst φ ψ = fun i : Fin 2 ↦ if i.val = 0 then φ else ψ := rfl

@[simp, grind =] theorem pairSubst_zero (φ ψ : L.Term ℕ) : pairSubst φ ψ 0 = φ := rfl

@[simp, grind =] theorem pairSubst_one (φ ψ : L.Term ℕ) : pairSubst φ ψ 1 = ψ := rfl

theorem subst_pairSubst_comp (φ ψ : L.Term ℕ) (σ : ℕ → L.Term ℕ) :
    (fun i : Fin 2 ↦ (pairSubst φ ψ i).subst σ) = pairSubst (φ.subst σ) (ψ.subst σ) := by
  funext i; fin_cases i <;> rfl

@[grind =] theorem subst_pairSubst (δ : L.Term (Fin 2)) (φ ψ : L.Term ℕ)
    (σ : ℕ → L.Term ℕ) :
    (δ.subst (pairSubst φ ψ)).subst σ = δ.subst (pairSubst (φ.subst σ) (ψ.subst σ)) := by
  rw [Term.subst_subst, subst_pairSubst_comp]

@[grind =] theorem realize_subst_pairSubst {A : Type*} [L.Structure A] (δ : L.Term (Fin 2))
    (φ ψ : L.Term ℕ) (v : ℕ → A) :
    (δ.subst (pairSubst φ ψ)).realize v =
      δ.realize (fun i : Fin 2 ↦ if i.val = 0 then φ.realize v else ψ.realize v) := by
  rw [Term.realize_subst]; congr 1; funext i; fin_cases i <;> rfl

/-- Apply 2-variable equivalence formulas `Δ(x, y)` to `(φ, ψ)`, producing `Δ(φ, ψ)`. -/
def applyFormTrans (Δ : Set (L.Term (Fin 2))) (φ ψ : L.Term ℕ) : Set (L.Term ℕ) :=
  (fun δ ↦ δ.subst (pairSubst φ ψ)) '' Δ

/-- Definitional equality for `applyFormTrans`. -/
theorem applyFormTrans_def (Δ : Set (L.Term (Fin 2))) (φ ψ : L.Term ℕ) :
    applyFormTrans Δ φ ψ = (fun δ ↦ δ.subst (pairSubst φ ψ)) '' Δ := rfl

@[simp, grind =] theorem mem_applyFormTrans_iff {Δ : Set (L.Term (Fin 2))} {φ ψ χ : L.Term ℕ} :
    χ ∈ applyFormTrans Δ φ ψ ↔ ∃ δ ∈ Δ, δ.subst (pairSubst φ ψ) = χ := Iff.rfl

@[simp] theorem applyFormTrans_empty (φ ψ : L.Term ℕ) :
    applyFormTrans (∅ : Set (L.Term (Fin 2))) φ ψ = ∅ := Set.image_empty _

@[simp] theorem applyFormTrans_singleton (δ : L.Term (Fin 2)) (φ ψ : L.Term ℕ) :
    applyFormTrans {δ} φ ψ = {δ.subst (pairSubst φ ψ)} := Set.image_singleton

/-- Monotonicity of `applyFormTrans` in `Δ`. -/
theorem applyFormTrans_mono {Δ₁ Δ₂ : Set (L.Term (Fin 2))} (h : Δ₁ ⊆ Δ₂) (φ ψ : L.Term ℕ) :
    applyFormTrans Δ₁ φ ψ ⊆ applyFormTrans Δ₂ φ ψ := Set.image_mono h

/-- If `Δ` is finite, then `applyFormTrans Δ φ ψ` is finite. -/
theorem applyFormTrans_finite {Δ : Set (L.Term (Fin 2))} (hΔ : Δ.Finite) (φ ψ : L.Term ℕ) :
    (applyFormTrans Δ φ ψ).Finite := hΔ.image _

/-- `applyFormTrans` commutes with syntactic substitution `σ : ℕ → L.Term ℕ`. -/
@[simp] theorem subst_image_applyFormTrans (Δ : Set (L.Term (Fin 2))) (φ ψ : L.Term ℕ)
    (σ : ℕ → L.Term ℕ) :
    (fun t ↦ t.subst σ) '' applyFormTrans Δ φ ψ =
      applyFormTrans Δ (φ.subst σ) (ψ.subst σ) := by
  ext χ
  simp only [Set.mem_image, mem_applyFormTrans_iff, exists_exists_and_eq_and, subst_pairSubst]

/-- Apply `Δ(x, y)` to a set of equations `Θ`, producing `Δ(Θ) = ⋃ e ∈ Θ, Δ(e.1, e.2)`. -/
def applyFormTransSet (Δ : Set (L.Term (Fin 2))) (Θ : Set (L.Term ℕ × L.Term ℕ)) :
    Set (L.Term ℕ) := ⋃ e ∈ Θ, applyFormTrans Δ e.1 e.2

/-- Definitional equality for `applyFormTransSet`. -/
theorem applyFormTransSet_def (Δ : Set (L.Term (Fin 2))) (Θ : Set (L.Term ℕ × L.Term ℕ)) :
    applyFormTransSet Δ Θ = ⋃ e ∈ Θ, applyFormTrans Δ e.1 e.2 := rfl

@[simp, grind =] theorem mem_applyFormTransSet_iff {Δ : Set (L.Term (Fin 2))}
    {Θ : Set (L.Term ℕ × L.Term ℕ)} {χ : L.Term ℕ} :
    χ ∈ applyFormTransSet Δ Θ ↔ ∃ e ∈ Θ, χ ∈ applyFormTrans Δ e.1 e.2 := by
  simp [applyFormTransSet]

@[simp] theorem applyFormTransSet_empty_right (Δ : Set (L.Term (Fin 2))) :
    applyFormTransSet Δ ∅ = ∅ := by simp [applyFormTransSet]

@[simp] theorem applyFormTransSet_empty_left (Θ : Set (L.Term ℕ × L.Term ℕ)) :
    applyFormTransSet (∅ : Set (L.Term (Fin 2))) Θ = ∅ := by simp [applyFormTransSet]

@[simp] theorem applyFormTransSet_singleton (Δ : Set (L.Term (Fin 2))) (e : L.Term ℕ × L.Term ℕ) :
    applyFormTransSet Δ {e} = applyFormTrans Δ e.1 e.2 := by simp [applyFormTransSet]

@[simp] theorem applyFormTransSet_union (Δ : Set (L.Term (Fin 2)))
    (Θ₁ Θ₂ : Set (L.Term ℕ × L.Term ℕ)) :
    applyFormTransSet Δ (Θ₁ ∪ Θ₂) = applyFormTransSet Δ Θ₁ ∪ applyFormTransSet Δ Θ₂ := by
  rw [applyFormTransSet_def, applyFormTransSet_def, applyFormTransSet_def, Set.biUnion_union]

/-- Monotonicity of `applyFormTransSet` in `Θ`. -/
theorem applyFormTransSet_mono_right (Δ : Set (L.Term (Fin 2)))
    {Θ₁ Θ₂ : Set (L.Term ℕ × L.Term ℕ)} (h : Θ₁ ⊆ Θ₂) :
    applyFormTransSet Δ Θ₁ ⊆ applyFormTransSet Δ Θ₂ := Set.biUnion_mono h fun _ _ ↦ Set.Subset.rfl

/-- `applyFormTransSet` commutes with syntactic substitution `σ : ℕ → L.Term ℕ`. -/
theorem subst_image_applyFormTransSet (Δ : Set (L.Term (Fin 2)))
    (Θ : Set (L.Term ℕ × L.Term ℕ)) (σ : ℕ → L.Term ℕ) :
    (fun t ↦ t.subst σ) '' applyFormTransSet Δ Θ =
      applyFormTransSet Δ ((fun p : L.Term ℕ × L.Term ℕ ↦ (p.1.subst σ, p.2.subst σ)) '' Θ) := by
  ext χ; simp only [Set.mem_image, mem_applyFormTransSet_iff, exists_exists_and_eq_and]
  constructor
  · rintro ⟨ψ, ⟨e, he, hψ⟩, rfl⟩
    exact ⟨e, he, subst_image_applyFormTrans Δ e.1 e.2 σ ▸ ⟨ψ, hψ, rfl⟩⟩
  · rintro ⟨e, he, hχ⟩; rw [← subst_image_applyFormTrans] at hχ
    rcases hχ with ⟨ψ, hψ, rfl⟩; exact ⟨ψ, ⟨e, he, hψ⟩, rfl⟩

/-- `S` has a `τ(x)`-*algebraic semantics* over `K` if `Γ ⊢_S φ ↔ τ(Γ) ⊨_K τ(φ)` for all `Γ, φ`. -/
def HasAlgSemantics (S : SententialLogic L) (K : Set (Bundled.{w} L.Structure))
    (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) : Prop :=
  ∀ Γ φ, S.entails Γ φ ↔ EqConseqSet K (applyEqTransSet τ Γ) (applyEqTrans τ φ)

/-- Definitional equality for `HasAlgSemantics`. -/
theorem hasAlgSemantics_def (S : SententialLogic L) (K : Set (Bundled.{w} L.Structure))
    (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) :
    HasAlgSemantics S K τ =
      ∀ Γ φ, S.entails Γ φ ↔ EqConseqSet K (applyEqTransSet τ Γ) (applyEqTrans τ φ) := rfl

@[grind =] theorem hasAlgSemantics_iff {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} :
    HasAlgSemantics S K τ ↔
      ∀ Γ φ, S.entails Γ φ ↔ EqConseqSet K (applyEqTransSet τ Γ) (applyEqTrans τ φ) := Iff.rfl

/-- Set-level entailment equivalence under `HasAlgSemantics S K τ`. -/
theorem HasAlgSemantics.entailsSet_iff {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} (h : HasAlgSemantics S K τ)
    {Γ Δ : Set (L.Term ℕ)} :
    S.EntailsSet Γ Δ ↔ EqConseqSet K (applyEqTransSet τ Γ) (applyEqTransSet τ Δ) := by
  simp only [SententialLogic.entailsSet_iff, EqConseqSet, mem_applyEqTransSet_iff]
  exact ⟨fun h' _ ⟨φ, hφ, he⟩ ↦ (h Γ φ).mp (h' φ hφ) _ he,
    fun h' φ hφ ↦ (h Γ φ).mpr fun e he ↦ h' e ⟨φ, hφ, he⟩⟩

/-- Blok–Pigozzi algebraizing pair `(τ(x), Δ(x, y))` for `S` and `K` via `(ALG1)`–`(ALG4)`. -/
structure HasAlgebraizingPair (S : SententialLogic L) (K : Set (Bundled.{w} L.Structure))
    (τ : Set (L.Term (Fin 1) × L.Term (Fin 1))) (Δ : Set (L.Term (Fin 2))) : Prop where
  /-- `(ALG1)`: `Γ ⊢_S φ ↔ τ(Γ) ⊨_K τ(φ)`. -/
  alg1 : ∀ Γ φ, S.entails Γ φ ↔ EqConseqSet K (applyEqTransSet τ Γ) (applyEqTrans τ φ)
  /-- `(ALG2)`: `Θ ⊨_K (ε, δ) ↔ Δ(Θ) ⊢_S Δ(ε, δ)`. -/
  alg2 : ∀ Θ e, EqConseq K Θ e ↔ S.EntailsSet (applyFormTransSet Δ Θ) (applyFormTrans Δ e.1 e.2)
  /-- `(ALG3)`: `φ ⊣⊢_S Δ(τ(φ))`. -/
  alg3 : ∀ φ, S.Interderivable {φ} (applyFormTransSet Δ (applyEqTrans τ φ))
  /-- `(ALG4)`: `e =|=_{K} τ(Δ(e.1, e.2))`. -/
  alg4 : ∀ e, EqInterderivable K {e} (applyEqTransSet τ (applyFormTrans Δ e.1 e.2))

/-- Every algebraizing pair `(τ, Δ)` yields a `τ`-algebraic semantics (`ALG1`). -/
theorem HasAlgebraizingPair.hasAlgSemantics {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} (h : HasAlgebraizingPair S K τ Δ) :
    HasAlgSemantics S K τ := h.alg1

/-- Blok–Pigozzi characterization: `(ALG1)` and `(ALG4)` imply `(ALG1)`–`(ALG4)`. -/
theorem HasAlgebraizingPair.of_alg1_alg4 {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))}
    (halg1 : ∀ Γ φ, S.entails Γ φ ↔ EqConseqSet K (applyEqTransSet τ Γ) (applyEqTrans τ φ))
    (halg4 : ∀ e, EqInterderivable K {e} (applyEqTransSet τ (applyFormTrans Δ e.1 e.2))) :
    HasAlgebraizingPair S K τ Δ := by
  have hΘ : ∀ Θ, EqInterderivable K Θ (applyEqTransSet τ (applyFormTransSet Δ Θ)) := fun Θ ↦
    ⟨fun p hp ↦ by
      rcases mem_applyEqTransSet_iff.mp hp with ⟨χ, hχ, hpχ⟩
      rcases mem_applyFormTransSet_iff.mp hχ with ⟨q, hq, hχq⟩
      exact ((halg4 q).1 p (mem_applyEqTransSet_iff.mpr ⟨χ, hχq, hpχ⟩)).mono
        (Set.singleton_subset_iff.mpr hq),
     fun p hp ↦ ((halg4 p).2 p (Set.mem_singleton p)).mono
      (applyEqTransSet_mono_right τ fun _ hχ ↦ mem_applyFormTransSet_iff.mpr ⟨p, hp, hχ⟩)⟩
  refine ⟨halg1, fun Θ e ↦ ?_, fun φ ↦ ?_, halg4⟩
  · rw [HasAlgSemantics.entailsSet_iff halg1]
    exact ⟨fun h ↦ ((hΘ Θ).2.trans (eqConseqSet_singleton_right.mpr h)).trans (halg4 e).1,
      fun h ↦ eqConseqSet_singleton_right.mp (((hΘ Θ).1.trans h).trans (halg4 e).2)⟩
  · have hτ := hΘ (applyEqTrans τ φ)
    exact ⟨(HasAlgSemantics.entailsSet_iff halg1).mpr (by simpa using hτ.1),
      (HasAlgSemantics.entailsSet_iff halg1).mpr (by simpa using hτ.2)⟩

/-- Dual Blok–Pigozzi characterization: `(ALG2)` and `(ALG3)` imply `(ALG1)`–`(ALG4)`. -/
theorem HasAlgebraizingPair.of_alg2_alg3 {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))}
    (halg2 : ∀ Θ e, EqConseq K Θ e ↔
      S.EntailsSet (applyFormTransSet Δ Θ) (applyFormTrans Δ e.1 e.2))
    (halg3 : ∀ φ, S.Interderivable {φ} (applyFormTransSet Δ (applyEqTrans τ φ))) :
    HasAlgebraizingPair S K τ Δ := by
  have halg2_set : ∀ Θ Ξ, EqConseqSet K Θ Ξ ↔
      S.EntailsSet (applyFormTransSet Δ Θ) (applyFormTransSet Δ Ξ) := fun Θ Ξ ↦ by
    simp only [EqConseqSet, halg2, SententialLogic.entailsSet_iff, mem_applyFormTransSet_iff]
    exact ⟨fun h _ ⟨e, he, hχ⟩ ↦ h e he _ hχ, fun h e he χ hχ ↦ h χ ⟨e, he, hχ⟩⟩
  have hΓ : ∀ Γ, S.Interderivable Γ (applyFormTransSet Δ (applyEqTransSet τ Γ)) := fun Γ ↦
    ⟨fun χ hχ ↦ by
      rcases mem_applyFormTransSet_iff.mp hχ with ⟨e, he, hχe⟩
      rcases mem_applyEqTransSet_iff.mp he with ⟨γ, hγ, heγ⟩
      exact S.mono ((halg3 γ).1 χ (mem_applyFormTransSet_iff.mpr ⟨e, heγ, hχe⟩))
        (Set.singleton_subset_iff.mpr hγ),
     fun φ hφ ↦ S.mono ((halg3 φ).2 φ (Set.mem_singleton φ)) fun _ hχ ↦ by
      rcases mem_applyFormTransSet_iff.mp hχ with ⟨e, he, hχe⟩
      exact mem_applyFormTransSet_iff.mpr ⟨e, mem_applyEqTransSet_iff.mpr ⟨φ, hφ, he⟩, hχe⟩⟩
  refine ⟨fun Γ φ ↦ ?_, halg2, halg3, fun e ↦ ?_⟩
  · rw [halg2_set]
    exact ⟨fun h ↦ ((hΓ Γ).2.trans (SententialLogic.entailsSet_singleton_right.mpr h)).trans
      (halg3 φ).1, fun h ↦ SententialLogic.entailsSet_singleton_right.mp
      (((hΓ Γ).1.trans h).trans (halg3 φ).2)⟩
  · rw [eqInterderivable_iff, halg2_set, halg2_set, applyFormTransSet_singleton]
    exact ⟨(hΓ (applyFormTrans Δ e.1 e.2)).1, (hΓ (applyFormTrans Δ e.1 e.2)).2⟩

/-- `S` is *algebraizable with respect to* `K`. -/
def IsAlgebraizableWrt (S : SententialLogic L) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ τ Δ, HasAlgebraizingPair S K τ Δ

/-- Definitional equality for `IsAlgebraizableWrt`. -/
theorem isAlgebraizableWrt_def (S : SententialLogic L) (K : Set (Bundled.{w} L.Structure)) :
    IsAlgebraizableWrt S K = ∃ τ Δ, HasAlgebraizingPair S K τ Δ := rfl

/-- `S` is *finitely algebraizable with respect to* `K`. -/
def IsFinitelyAlgebraizableWrt (S : SententialLogic L) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ τ Δ, τ.Finite ∧ Δ.Finite ∧ HasAlgebraizingPair S K τ Δ

/-- Definitional equality for `IsFinitelyAlgebraizableWrt`. -/
theorem isFinitelyAlgebraizableWrt_def (S : SententialLogic L)
    (K : Set (Bundled.{w} L.Structure)) :
    IsFinitelyAlgebraizableWrt S K = ∃ τ Δ, τ.Finite ∧ Δ.Finite ∧ HasAlgebraizingPair S K τ Δ := rfl

/-- Finite algebraizability wrt `K` implies algebraizability wrt `K`. -/
theorem IsFinitelyAlgebraizableWrt.isAlgebraizableWrt {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} (h : IsFinitelyAlgebraizableWrt S K) :
    IsAlgebraizableWrt S K := let ⟨τ, Δ, _, _, hpair⟩ := h; ⟨τ, Δ, hpair⟩

/-- `S` is *algebraizable* (at universe `w`). -/
def IsAlgebraizable (S : SententialLogic L) : Prop :=
  ∃ K : Set (Bundled.{w} L.Structure), IsAlgebraizableWrt S K

/-- Definitional equality for `IsAlgebraizable`. -/
theorem isAlgebraizable_def (S : SententialLogic L) :
    IsAlgebraizable.{u, v, w} S = ∃ K : Set (Bundled.{w} L.Structure), IsAlgebraizableWrt S K := rfl

/-- `S` is *finitely algebraizable* (at universe `w`). -/
def IsFinitelyAlgebraizable (S : SententialLogic L) : Prop :=
  ∃ K : Set (Bundled.{w} L.Structure), IsFinitelyAlgebraizableWrt S K

/-- Definitional equality for `IsFinitelyAlgebraizable`. -/
theorem isFinitelyAlgebraizable_def (S : SententialLogic L) :
    IsFinitelyAlgebraizable.{u, v, w} S =
      ∃ K : Set (Bundled.{w} L.Structure), IsFinitelyAlgebraizableWrt S K := rfl

/-- Every finitely algebraizable logic is algebraizable. -/
theorem IsFinitelyAlgebraizable.isAlgebraizable {S : SententialLogic L}
    (h : IsFinitelyAlgebraizable.{u, v, w} S) : IsAlgebraizable.{u, v, w} S :=
  let ⟨K, hK⟩ := h; ⟨K, hK.isAlgebraizableWrt⟩

/-- `K` is the *equivalent algebraic semantics* of `S` (largest algebraizing class in `w`). -/
def IsEquivAlgSemantics (S : SententialLogic L) (K : Set (Bundled.{w} L.Structure)) : Prop :=
  IsAlgebraizableWrt S K ∧ ∀ K' : Set (Bundled.{w} L.Structure), IsAlgebraizableWrt S K' → K' ⊆ K

/-- Definitional equality for `IsEquivAlgSemantics`. -/
theorem isEquivAlgSemantics_def (S : SententialLogic L) (K : Set (Bundled.{w} L.Structure)) :
    IsEquivAlgSemantics S K = (IsAlgebraizableWrt S K ∧
      ∀ K' : Set (Bundled.{w} L.Structure), IsAlgebraizableWrt S K' → K' ⊆ K) := rfl

/-- Equivalent algebraic semantics is unique when it exists. -/
theorem IsEquivAlgSemantics.unique {S : SententialLogic L}
    {K₁ K₂ : Set (Bundled.{w} L.Structure)}
    (h₁ : IsEquivAlgSemantics S K₁) (h₂ : IsEquivAlgSemantics S K₂) : K₁ = K₂ :=
  Set.Subset.antisymm (h₂.2 K₁ h₁.1) (h₁.2 K₂ h₂.1)

/-- `Δ(x, y)` is a set of *protoalgebraic equivalence formulas* for `S` (`(R)` and `(MP')`). -/
def IsProtoalgebraicFormulas (S : SententialLogic L) (Δ : Set (L.Term (Fin 2))) : Prop :=
  S.EntailsSet ∅ (applyFormTrans Δ (.var 0) (.var 0)) ∧
    S.entails (insert (.var 0) (applyFormTrans Δ (.var 0) (.var 1))) (.var 1)

/-- Definitional equality for `IsProtoalgebraicFormulas`. -/
theorem isProtoalgebraicFormulas_def (S : SententialLogic L) (Δ : Set (L.Term (Fin 2))) :
    IsProtoalgebraicFormulas S Δ = (S.EntailsSet ∅ (applyFormTrans Δ (.var 0) (.var 0)) ∧
      S.entails (insert (.var 0) (applyFormTrans Δ (.var 0) (.var 1))) (.var 1)) := rfl

/-- `S` is *protoalgebraic* if it admits a set of protoalgebraic formulas `Δ`. -/
def IsProtoalgebraic (S : SententialLogic L) : Prop := ∃ Δ, IsProtoalgebraicFormulas S Δ

/-- Definitional equality for `IsProtoalgebraic`. -/
theorem isProtoalgebraic_def (S : SententialLogic L) :
    IsProtoalgebraic S = ∃ Δ, IsProtoalgebraicFormulas S Δ := rfl

/-- `Δ(x, y)` is a set of *congruence formulas* for `S` (`(R)`, `(MP')`, and `(Re)`). -/
def IsCongruenceFormulas (S : SententialLogic L) (Δ : Set (L.Term (Fin 2))) : Prop :=
  IsProtoalgebraicFormulas S Δ ∧
    ∀ {n : ℕ} (f : L.Functions n) (xs ys : Fin n → L.Term ℕ),
      S.EntailsSet (⋃ i : Fin n, applyFormTrans Δ (xs i) (ys i))
        (applyFormTrans Δ (.func f xs) (.func f ys))

/-- Definitional equality for `IsCongruenceFormulas`. -/
theorem isCongruenceFormulas_def (S : SententialLogic L) (Δ : Set (L.Term (Fin 2))) :
    IsCongruenceFormulas S Δ = (IsProtoalgebraicFormulas S Δ ∧
      ∀ {n : ℕ} (f : L.Functions n) (xs ys : Fin n → L.Term ℕ),
        S.EntailsSet (⋃ i : Fin n, applyFormTrans Δ (xs i) (ys i))
          (applyFormTrans Δ (.func f xs) (.func f ys))) := rfl

/-- `S` is *equivalential* if it admits a set of congruence formulas `Δ`. -/
def IsEquivalential (S : SententialLogic L) : Prop := ∃ Δ, IsCongruenceFormulas S Δ

/-- Definitional equality for `IsEquivalential`. -/
theorem isEquivalential_def (S : SententialLogic L) :
    IsEquivalential S = ∃ Δ, IsCongruenceFormulas S Δ := rfl

/-- Every equivalential logic is protoalgebraic. -/
theorem IsEquivalential.isProtoalgebraic {S : SententialLogic L} (h : IsEquivalential S) :
    IsProtoalgebraic S := let ⟨Δ, hΔ, _⟩ := h; ⟨Δ, hΔ⟩

/-- `S` is *finitely equivalential* if it admits a finite set of congruence formulas `Δ`. -/
def IsFinitelyEquivalential (S : SententialLogic L) : Prop :=
  ∃ Δ, Δ.Finite ∧ IsCongruenceFormulas S Δ

/-- Definitional equality for `IsFinitelyEquivalential`. -/
theorem isFinitelyEquivalential_def (S : SententialLogic L) :
    IsFinitelyEquivalential S = ∃ Δ, Δ.Finite ∧ IsCongruenceFormulas S Δ := rfl

/-- Every finitely equivalential logic is equivalential. -/
theorem IsFinitelyEquivalential.isEquivalential {S : SententialLogic L}
    (h : IsFinitelyEquivalential S) : IsEquivalential S := let ⟨Δ, _, hΔ⟩ := h; ⟨Δ, hΔ⟩

/-- Syntactic binary connective application `φ → ψ` built from `imp : L.Functions 2`. -/
def impTerm (imp : L.Functions 2) (φ ψ : L.Term ℕ) : L.Term ℕ := .func imp (pairSubst φ ψ)

/-- Definitional equality for `impTerm`. -/
theorem impTerm_def (imp : L.Functions 2) (φ ψ : L.Term ℕ) :
    impTerm imp φ ψ = .func imp (pairSubst φ ψ) := rfl

@[simp, grind =] theorem subst_impTerm (imp : L.Functions 2) (φ ψ : L.Term ℕ)
    (σ : ℕ → L.Term ℕ) :
    (impTerm imp φ ψ).subst σ = impTerm imp (φ.subst σ) (ψ.subst σ) := by
  simp [impTerm, Term.subst, subst_pairSubst_comp]

@[simp, grind =] theorem realize_impTerm {A : Type*} [L.Structure A] (imp : L.Functions 2)
    (φ ψ : L.Term ℕ) (v : ℕ → A) :
    (impTerm imp φ ψ).realize v =
      Structure.funMap imp (fun i : Fin 2 ↦ if i.val = 0 then φ.realize v else ψ.realize v) := by
  simp only [impTerm, Term.realize_func]; congr 1; funext i; fin_cases i <;> rfl

/-- Rasiowa–Sikorski *implicative logic* over `imp : L.Functions 2`, defined by `(IL1)`–`(IL5)`. -/
structure IsImplicative (S : SententialLogic L) (imp : L.Functions 2) : Prop where
  /-- `(IL1)`: `⊢_S φ → φ`. -/
  il1 : ∀ φ : L.Term ℕ, S.entails ∅ (impTerm imp φ φ)
  /-- `(IL2)`: `{φ → ψ, ψ → χ} ⊢_S φ → χ`. -/
  il2 : ∀ φ ψ χ : L.Term ℕ, S.entails {impTerm imp φ ψ, impTerm imp ψ χ} (impTerm imp φ χ)
  /-- `(IL3)`: `{xs i → ys i | i} ∪ {ys i → xs i | i} ⊢_S f(xs) → f(ys)`. -/
  il3 : ∀ {n : ℕ} (f : L.Functions n) (xs ys : Fin n → L.Term ℕ),
    S.entails ((⋃ i : Fin n, {impTerm imp (xs i) (ys i)}) ∪
      (⋃ i : Fin n, {impTerm imp (ys i) (xs i)})) (impTerm imp (.func f xs) (.func f ys))
  /-- `(IL4)`: `{φ, φ → ψ} ⊢_S ψ` (detachment). -/
  il4 : ∀ φ ψ : L.Term ℕ, S.entails {φ, impTerm imp φ ψ} ψ
  /-- `(IL5)`: `{φ} ⊢_S ψ → φ` (weakening). -/
  il5 : ∀ φ ψ : L.Term ℕ, S.entails {φ} (impTerm imp ψ φ)

end TranslatorsAndHierarchy

/-! ### 4. Core Syntactic and Semantic Theorems -/

section CoreTheorems

variable {L : Language.{u, v}}

/-- **Contextual replacement under `τ(x)`-algebraic semantics**: if `HasAlgSemantics S K τ` and
`e ∈ τ`, then `{x, φ[q ↦ e.1(x)]}` and `{x, φ[q ↦ e.2(x)]}` are `S`-interderivable. -/
theorem HasAlgSemantics.subst_congr {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} (hsem : HasAlgSemantics S K τ)
    {e : L.Term (Fin 1) × L.Term (Fin 1)} (he : e ∈ τ) (x q : ℕ) (φ : L.Term ℕ) :
    let σ₁ : ℕ → L.Term ℕ := Function.update Term.var q (e.1.subst (fun _ ↦ .var x))
    let σ₂ : ℕ → L.Term ℕ := Function.update Term.var q (e.2.subst (fun _ ↦ .var x))
    S.Interderivable {.var x, φ.subst σ₁} {.var x, φ.subst σ₂} := by
  classical
  dsimp only
  let σ₁ : ℕ → L.Term ℕ := Function.update Term.var q (e.1.subst (fun _ ↦ .var x))
  let σ₂ : ℕ → L.Term ℕ := Function.update Term.var q (e.2.subst (fun _ ↦ .var x))
  have hdir : ∀ (ρ₁ ρ₂ : ℕ → L.Term ℕ),
      (∀ A ∈ K, ∀ v : ℕ → A,
        (e.1.subst (fun _ ↦ .var x)).realize v = (e.2.subst (fun _ ↦ .var x)).realize v →
          ∀ n, (ρ₁ n).realize v = (ρ₂ n).realize v) →
      S.EntailsSet {.var x, φ.subst ρ₁} {.var x, φ.subst ρ₂} := by
    intro ρ₁ ρ₂ hρ ψ hψ
    rcases Set.mem_insert_iff.mp hψ with rfl | hψ'
    · exact S.id (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hψ', hsem]
      rintro p ⟨e', he', rfl⟩ A hA v hv
      have hex : (e.1.subst (fun _ ↦ .var x)).realize v =
          (e.2.subst (fun _ ↦ .var x)).realize v :=
        hv (substEq1 e (.var x)) (mem_applyEqTransSet_iff.mpr ⟨.var x, Set.mem_insert _ _,
          ⟨e, he, rfl⟩⟩)
      have hφ_eq : (φ.subst ρ₁).realize v = (φ.subst ρ₂).realize v := by
        rw [Term.realize_subst, Term.realize_subst]; congr 1; funext n; exact hρ A hA v hex n
      have hp₁ := hv (substEq1 e' (φ.subst ρ₁)) (mem_applyEqTransSet_iff.mpr
        ⟨φ.subst ρ₁, Set.mem_insert_of_mem _ (Set.mem_singleton _), ⟨e', he', rfl⟩⟩)
      simpa only [substEq1_fst, substEq1_snd, realize_subst_const, hφ_eq] using hp₁
  refine ⟨hdir σ₁ σ₂ fun _ _ v hex n ↦ ?_, hdir σ₂ σ₁ fun _ _ v hex n ↦ ?_⟩
  · by_cases hnq : n = q
    · subst hnq; simpa [σ₁, σ₂] using hex
    · simp [σ₁, σ₂, hnq]
  · by_cases hnq : n = q
    · subst hnq; simpa [σ₁, σ₂] using hex.symm
    · simp [σ₁, σ₂, hnq]

/-- Reflexivity `⊢_S Δ(φ, φ)` for any protoalgebraic formula set `Δ`. -/
theorem IsProtoalgebraicFormulas.refl {S : SententialLogic L} {Δ : Set (L.Term (Fin 2))}
    (hΔ : IsProtoalgebraicFormulas S Δ) (φ : L.Term ℕ) :
    S.EntailsSet ∅ (applyFormTrans Δ φ φ) := by
  simpa only [Set.image_empty, subst_image_applyFormTrans, Term.subst] using
    hΔ.1.subst (fun _ : ℕ ↦ φ)

/-- Detachment `{φ} ∪ Δ(φ, ψ) ⊢_S ψ` for any protoalgebraic formula set `Δ`. -/
theorem IsProtoalgebraicFormulas.mp {S : SententialLogic L} {Δ : Set (L.Term (Fin 2))}
    (hΔ : IsProtoalgebraicFormulas S Δ) (φ ψ : L.Term ℕ) :
    S.entails (insert φ (applyFormTrans Δ φ ψ)) ψ := by
  let σ : ℕ → L.Term ℕ := fun n ↦ if n = 0 then φ else ψ
  have h := S.subst σ hΔ.2
  rw [Set.image_insert_eq, subst_image_applyFormTrans] at h
  exact h

/-- Reflexivity `⊢_S Δ(φ, φ)` for congruence formulas `Δ`. -/
theorem IsCongruenceFormulas.refl {S : SententialLogic L} {Δ : Set (L.Term (Fin 2))}
    (hΔ : IsCongruenceFormulas S Δ) (φ : L.Term ℕ) :
    S.EntailsSet ∅ (applyFormTrans Δ φ φ) := hΔ.1.refl φ

/-- Detachment `{φ} ∪ Δ(φ, ψ) ⊢_S ψ` for congruence formulas `Δ`. -/
theorem IsCongruenceFormulas.mp {S : SententialLogic L} {Δ : Set (L.Term (Fin 2))}
    (hΔ : IsCongruenceFormulas S Δ) (φ ψ : L.Term ℕ) :
    S.entails (insert φ (applyFormTrans Δ φ ψ)) ψ := hΔ.1.mp φ ψ

/-- Syntactic term replacement for congruence formulas:
`(⋃ a : α, Δ(σ₁ a, σ₂ a)) ⊢_S Δ(t.subst σ₁, t.subst σ₂)`. -/
theorem IsCongruenceFormulas.subst_term {S : SententialLogic L} {Δ : Set (L.Term (Fin 2))}
    (hΔ : IsCongruenceFormulas S Δ) {α : Type*} (t : L.Term α) (σ₁ σ₂ : α → L.Term ℕ) :
    S.EntailsSet (⋃ a : α, applyFormTrans Δ (σ₁ a) (σ₂ a))
      (applyFormTrans Δ (t.subst σ₁) (t.subst σ₂)) := by
  induction t with
  | var a =>
    exact SententialLogic.EntailsSet.of_subset
      (Set.subset_iUnion (fun b ↦ applyFormTrans Δ (σ₁ b) (σ₂ b)) a)
  | func f ts ih =>
    simp only [Term.subst]
    refine SententialLogic.EntailsSet.trans (fun χ hχ ↦ ?_)
      (hΔ.2 f (fun i ↦ (ts i).subst σ₁) (fun i ↦ (ts i).subst σ₂))
    rcases Set.mem_iUnion.mp hχ with ⟨i, hi⟩; exact ih i χ hi

private lemma congruence_step_right {S : SententialLogic L} {E : Set (L.Term (Fin 2))}
    (hE : IsCongruenceFormulas S E) {Γ : Set (L.Term ℕ)} {δ : L.Term (Fin 2)} {φ ψ χ : L.Term ℕ}
    (h₁ : S.entails Γ (δ.subst (pairSubst φ ψ)))
    (h₂ : S.EntailsSet Γ (applyFormTrans E ψ χ)) :
    S.entails Γ (δ.subst (pairSubst φ χ)) := by
  have hprem : S.EntailsSet Γ (⋃ i : Fin 2, applyFormTrans E (pairSubst φ ψ i)
      (pairSubst φ χ i)) := fun ξ hξ ↦ by
    rcases Set.mem_iUnion.mp hξ with ⟨i, hi⟩
    fin_cases i
    · exact S.mono (hE.refl φ ξ hi) (Set.empty_subset _)
    · exact h₂ ξ hi
  have hmid := hprem.trans (hE.subst_term δ (pairSubst φ ψ) (pairSubst φ χ))
  refine S.cut (hE.mp (δ.subst (pairSubst φ ψ)) (δ.subst (pairSubst φ χ))) fun ξ hξ ↦ ?_
  rcases Set.mem_insert_iff.mp hξ with rfl | hξ'
  · exact h₁
  · exact hmid ξ hξ'

/-- Symmetry `Δ(φ, ψ) ⊢_S Δ(ψ, φ)` of any set of congruence formulas `Δ`. -/
theorem IsCongruenceFormulas.symm {S : SententialLogic L} {Δ : Set (L.Term (Fin 2))}
    (hΔ : IsCongruenceFormulas S Δ) (φ ψ : L.Term ℕ) :
    S.EntailsSet (applyFormTrans Δ φ ψ) (applyFormTrans Δ ψ φ) := by
  intro χ hχ; rcases mem_applyFormTrans_iff.mp hχ with ⟨δ, hδ, rfl⟩
  have hprem : S.EntailsSet (applyFormTrans Δ φ ψ)
      (⋃ i : Fin 2, applyFormTrans Δ (pairSubst φ φ i) (pairSubst ψ φ i)) := fun ξ hξ ↦ by
    rcases Set.mem_iUnion.mp hξ with ⟨i, hi⟩
    fin_cases i
    · exact S.id hi
    · exact S.mono (hΔ.refl φ ξ hi) (Set.empty_subset _)
  have hmid := hprem.trans (hΔ.subst_term δ (pairSubst φ φ) (pairSubst ψ φ))
  refine S.cut (hΔ.mp (δ.subst (pairSubst φ φ)) (δ.subst (pairSubst ψ φ))) fun ξ hξ ↦ ?_
  rcases Set.mem_insert_iff.mp hξ with rfl | hξ'
  · exact S.mono (hΔ.refl φ _ ⟨δ, hδ, rfl⟩) (Set.empty_subset _)
  · exact hmid ξ hξ'

/-- Transitivity `Δ(φ, ψ) ∪ Δ(ψ, χ) ⊢_S Δ(φ, χ)` of any set of congruence formulas `Δ`. -/
theorem IsCongruenceFormulas.trans {S : SententialLogic L} {Δ : Set (L.Term (Fin 2))}
    (hΔ : IsCongruenceFormulas S Δ) (φ ψ χ : L.Term ℕ) :
    S.EntailsSet (applyFormTrans Δ φ ψ ∪ applyFormTrans Δ ψ χ) (applyFormTrans Δ φ χ) := by
  intro ξ hξ; rcases mem_applyFormTrans_iff.mp hξ with ⟨δ, hδ, rfl⟩
  exact congruence_step_right hΔ (S.id (Or.inl ⟨δ, hδ, rfl⟩))
    (SententialLogic.EntailsSet.of_subset Set.subset_union_right)

/-- Any two sets of congruence formulas `Δ₁, Δ₂` for `S` are pointwise interderivable:
`Δ₁(φ, ψ) ⊣⊢_S Δ₂(φ, ψ)`. -/
theorem IsCongruenceFormulas.interderivable {S : SententialLogic L}
    {Δ₁ Δ₂ : Set (L.Term (Fin 2))}
    (h₁ : IsCongruenceFormulas S Δ₁) (h₂ : IsCongruenceFormulas S Δ₂) (φ ψ : L.Term ℕ) :
    S.Interderivable (applyFormTrans Δ₁ φ ψ) (applyFormTrans Δ₂ φ ψ) := by
  have hdir : ∀ {E₁ E₂ : Set (L.Term (Fin 2))}, IsCongruenceFormulas S E₁ →
      IsCongruenceFormulas S E₂ → S.EntailsSet (applyFormTrans E₁ φ ψ) (applyFormTrans E₂ φ ψ) := by
    intro E₁ E₂ hE₁ hE₂ χ hχ
    rcases mem_applyFormTrans_iff.mp hχ with ⟨δ, hδ, rfl⟩
    exact congruence_step_right hE₁
      (S.mono (hE₂.refl φ _ (mem_applyFormTrans_iff.mpr ⟨δ, hδ, rfl⟩)) (Set.empty_subset _))
      (SententialLogic.EntailsSet.refl S _)
  exact ⟨hdir h₁ h₂, hdir h₂ h₁⟩

/-- Any subset `Δ' ⊆ Δ` entailing `Δ(x₀, x₁)` from `Δ'(x₀, x₁)` is interderivable with `Δ` at all
`(φ, ψ)` and is itself a set of congruence formulas for `S`. -/
theorem IsCongruenceFormulas.of_subset_of_entailsSet_vars {S : SententialLogic L}
    {Δ Δ' : Set (L.Term (Fin 2))} (hΔ : IsCongruenceFormulas S Δ) (hsub : Δ' ⊆ Δ)
    (hvars : S.EntailsSet (applyFormTrans Δ' (.var 0) (.var 1))
      (applyFormTrans Δ (.var 0) (.var 1))) :
    (∀ φ ψ, S.Interderivable (applyFormTrans Δ' φ ψ) (applyFormTrans Δ φ ψ)) ∧
      IsCongruenceFormulas S Δ' := by
  have hinter : ∀ φ ψ, S.Interderivable (applyFormTrans Δ' φ ψ) (applyFormTrans Δ φ ψ) := by
    intro φ ψ
    refine ⟨?_, SententialLogic.EntailsSet.of_subset (applyFormTrans_mono hsub φ ψ)⟩
    let σ : ℕ → L.Term ℕ := fun n ↦ if n = 0 then φ else ψ
    have h := hvars.subst σ
    rw [subst_image_applyFormTrans, subst_image_applyFormTrans] at h
    exact h
  refine ⟨hinter, ⟨⟨(hΔ.refl (.var 0)).mono_right (applyFormTrans_mono hsub _ _), ?_⟩, ?_⟩⟩
  · refine S.cut hΔ.1.2 fun χ hχ ↦ ?_
    rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
    · exact S.id (Set.mem_insert _ _)
    · exact S.mono ((hinter (.var 0) (.var 1)).1 χ hχ') (Set.subset_insert _ _)
  · intro n f xs ys
    have hprem : S.EntailsSet (⋃ i : Fin n, applyFormTrans Δ' (xs i) (ys i))
        (⋃ i : Fin n, applyFormTrans Δ (xs i) (ys i)) := fun χ hχ ↦ by
      rcases Set.mem_iUnion.mp hχ with ⟨i, hi⟩
      exact S.mono ((hinter (xs i) (ys i)).1 χ hi)
        (Set.subset_iUnion (fun j ↦ applyFormTrans Δ' (xs j) (ys j)) i)
    exact (hprem.trans (hΔ.2 f xs ys)).trans (hinter (.func f xs) (.func f ys)).2

/-- **Finitarization of congruence formulas**: if `S` is finitary and finitely equivalential, then
every set `Δ` of congruence formulas for `S` contains a finite subset `Δ' ⊆ Δ` pointwise
interderivable with `Δ` that is itself a set of congruence formulas for `S`. -/
theorem IsFinitelyEquivalential.exists_finite_subset_congruenceFormulas
    {S : SententialLogic L} (hfin : S.IsFinitary) (hfeq : IsFinitelyEquivalential S)
    {Δ : Set (L.Term (Fin 2))} (hΔ : IsCongruenceFormulas S Δ) :
    ∃ Δ' ⊆ Δ, Δ'.Finite ∧
      (∀ φ ψ, S.Interderivable (applyFormTrans Δ' φ ψ) (applyFormTrans Δ φ ψ)) ∧
      IsCongruenceFormulas S Δ' := by
  classical
  rcases hfeq with ⟨Δ₀, hΔ₀fin, hΔ₀⟩
  have hinter₀ := hΔ.interderivable hΔ₀ (.var 0) (.var 1)
  have hE₀fin : (applyFormTrans Δ₀ (.var 0) (.var 1)).Finite :=
    applyFormTrans_finite hΔ₀fin (.var 0) (.var 1)
  choose F hFsub hFent using fun χ (hχ : χ ∈ applyFormTrans Δ₀ (.var 0) (.var 1)) ↦
    hfin (hinter₀.1 χ hχ)
  let U : Finset (L.Term ℕ) := hE₀fin.toFinset.subtype
    (· ∈ applyFormTrans Δ₀ (.var 0) (.var 1)) |>.biUnion fun χ ↦ F χ.val χ.property
  have hUsub : (U : Set (L.Term ℕ)) ⊆ applyFormTrans Δ (.var 0) (.var 1) := by
    intro ξ hξ
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hξ) with ⟨χ, _, hξF⟩
    exact hFsub χ.val χ.property hξF
  choose g hg_mem hg_eq using fun ξ : U ↦ mem_applyFormTrans_iff.mp (hUsub ξ.property)
  let Δ' : Set (L.Term (Fin 2)) := Set.range g
  have hΔ'sub : Δ' ⊆ Δ := by rintro _ ⟨ξ, rfl⟩; exact hg_mem ξ
  have hU_le_Δ' : (U : Set (L.Term ℕ)) ⊆ applyFormTrans Δ' (.var 0) (.var 1) :=
    fun ξ hξ ↦ ⟨g ⟨ξ, hξ⟩, ⟨⟨ξ, hξ⟩, rfl⟩, hg_eq ⟨ξ, hξ⟩⟩
  have hΔ'_to_Δ₀ : S.EntailsSet (applyFormTrans Δ' (.var 0) (.var 1))
      (applyFormTrans Δ₀ (.var 0) (.var 1)) := fun χ hχ ↦ by
    refine S.mono (hFent χ hχ) (Set.Subset.trans (fun ξ hξ ↦ ?_) hU_le_Δ')
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨⟨χ, hχ⟩, Finset.mem_subtype.mpr (hE₀fin.mem_toFinset.mpr hχ), hξ⟩)
  obtain ⟨hinter, hcong⟩ := hΔ.of_subset_of_entailsSet_vars hΔ'sub (hΔ'_to_Δ₀.trans hinter₀.2)
  exact ⟨Δ', hΔ'sub, Set.finite_range g, hinter, hcong⟩

/-- Every implicative logic `(S, imp)` has `{x₀ → x₁, x₁ → x₀}` as congruence formulas. -/
theorem IsImplicative.isCongruenceFormulas {S : SententialLogic L} {imp : L.Functions 2}
    (himp : IsImplicative S imp) :
    IsCongruenceFormulas S
      {.func imp (fun i ↦ if i.val = 0 then .var 0 else .var 1),
       .func imp (fun i ↦ if i.val = 0 then .var 1 else .var 0)} := by
  let δ₁ : L.Term (Fin 2) := .func imp (fun i ↦ if i.val = 0 then .var 0 else .var 1)
  let δ₂ : L.Term (Fin 2) := .func imp (fun i ↦ if i.val = 0 then .var 1 else .var 0)
  have happly : ∀ φ ψ : L.Term ℕ,
      applyFormTrans {δ₁, δ₂} φ ψ = {impTerm imp φ ψ, impTerm imp ψ φ} := fun φ ψ ↦ by
    ext χ; simp only [mem_applyFormTrans_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    have h1 : δ₁.subst (pairSubst φ ψ) = impTerm imp φ ψ := by
      simp only [δ₁, impTerm, Term.subst]; congr 1; funext i; fin_cases i <;> rfl
    have h2 : δ₂.subst (pairSubst φ ψ) = impTerm imp ψ φ := by
      simp only [δ₂, impTerm, Term.subst]; congr 1; funext i; fin_cases i <;> rfl
    exact ⟨by rintro ⟨_, rfl | rfl, rfl⟩; exacts [Or.inl h1, Or.inr h2],
      by rintro (rfl | rfl); exacts [⟨δ₁, Or.inl rfl, h1⟩, ⟨δ₂, Or.inr rfl, h2⟩]⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [happly]; rintro χ (rfl | hχ)
    · exact himp.il1 (.var 0)
    · rw [Set.mem_singleton_iff.mp hχ]; exact himp.il1 (.var 0)
  · rw [happly]; refine S.mono (himp.il4 (.var 0) (.var 1)) fun χ hχ ↦ ?_
    rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
    · exact Set.mem_insert _ _
    · rw [Set.mem_singleton_iff.mp hχ']; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · intro n f xs ys χ hχ; rw [happly] at hχ
    have hsub1 : ((⋃ i : Fin n, {impTerm imp (xs i) (ys i)}) ∪
        (⋃ i : Fin n, {impTerm imp (ys i) (xs i)})) ⊆
        ⋃ i : Fin n, applyFormTrans {δ₁, δ₂} (xs i) (ys i) := by
      rintro ξ (hξ | hξ) <;>
      · rcases Set.mem_iUnion.mp hξ with ⟨i, hi⟩; rw [Set.mem_singleton_iff.mp hi]
        exact Set.mem_iUnion.mpr ⟨i, by rw [happly]; simp⟩
    rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
    · exact S.mono (himp.il3 f xs ys) hsub1
    · rw [Set.mem_singleton_iff.mp hχ']
      exact S.mono (himp.il3 f ys xs) (Set.union_comm _ _ ▸ hsub1)

/-- Every implicative logic is finitely equivalential. -/
theorem IsImplicative.isFinitelyEquivalential {S : SententialLogic L} {imp : L.Functions 2}
    (himp : IsImplicative S imp) : IsFinitelyEquivalential S :=
  ⟨_, (Set.finite_singleton _).insert _, himp.isCongruenceFormulas⟩

end CoreTheorems

end FirstOrder.Language

