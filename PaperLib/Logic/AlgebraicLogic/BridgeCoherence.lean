module

public import PaperLib.Logic.AlgebraicLogic.BridgeInterpolation
public import PaperLib.ModelTheory.UniversalAlgebra.FiniteBasis

import Mathlib.Data.Finset.Image
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.ModelTheory.Term.Substitution

/-!
# Algebraic Logic Bridge Theorems for Uniform Interpolation and Coherence

This module establishes the Kowalski–Metcalfe algebraic-logic bridge theorems connecting syntactic
right deductive uniform interpolation (`HasRightDeductiveUniformInterpolation`) and single-formula
right uniform interpolation (`HasSingleRightUniformInterpolation`) of a finitary, finitely
algebraizable sentential logic `S` with coherence (`IsCoherentVariety`) and Maehara interpolation
(`HasMaeharaInterpolation`) of its equivalent algebraic semantics `K` (all proved under standard
Lean axioms):

- `FirstOrder.Language.HasRightDeductiveUniformInterpolation`,
  `HasSingleRightUniformInterpolation`, `HasConjunction`, `IsFinitelyPresentedIn`,
  `IsCoherentVariety`: syntactic right deductive uniform interpolation, single-formula right
  uniform interpolation, finite conjunctions, finite presentation relative to `K`, and coherent
  varieties, with basic API and iterated variable-elimination lemmas.
- `FirstOrder.Language.IsFinitelyPresentedIn.exists_finset_ker_eq_eqConseqCongruence`:
  presentation-change theorem transferring any finite `K`-presentation to any finite generating
  set via a finite defining equation set.
- `SententialLogic.IsFinitary`:
  `hasFinitaryMaeharaInterpolation_of_hasRightDeductiveUniformInterpolation`,
  `hasMaeharaInterpolation_of_hasRightDeductiveUniformInterpolation`.
- `HasAlgebraizingPair.isCoherentVariety_of_hasRightDeductiveUniformInterpolation`,
  `HasAlgebraizingPair` (`RUI ↔ IsCoherentVariety ∧ Maehara`):
  `hasRightDeductiveUniformInterpolation_of_isCoherentVariety_of_hasMaeharaInterpolation`,
  `HasAlgebraizingPair.hasRightDeductiveUniformInterpolation_iff`,
  `IsEquivAlgSemantics.hasRightDeductiveUniformInterpolation_iff` and zero-universe variants.
- `HasAlgebraizingPair.isCoherentVariety_of_hasSingleRightUniformInterpolation`,
  `IsEquivAlgSemantics` coherence obstructions:
  `not_hasSingleRightUniformInterpolation_of_not_isCoherentVariety`,
  `not_hasRightDeductiveUniformInterpolation_of_not_isCoherentVariety`:
  direct coherence obstruction for single-formula right uniform interpolation in logics with
  conjunction, and failure of both uniform interpolation properties over non-coherent varieties.

## References

* Jonte Deakin, Ian Shillito, *Bi-intuitionistic logics through the abstract algebraic logic
  lens*, arXiv:2503.17159 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v w w'

open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### 1. Uniform Interpolation, Finite Presentations, and Coherence Predicates -/

section Predicates

variable {L : Language.{u, v}}

/-- Right deductive uniform interpolation (`RUI`) for a sentential logic `S`: every finite premise
set `Γ` and variable `p` admit a finite `p`-free uniform interpolant `Λ` entailed by `Γ` that
preserves all entailments `Γ ∪ Ψ ⊢ φ` whose side premises `Ψ` and conclusion `φ` avoid `p`. -/
@[expose] def HasRightDeductiveUniformInterpolation (S : SententialLogic L) : Prop :=
  ∀ (Γ : Finset (L.Term ℕ)) (p : ℕ),
    ∃ Λ : Finset (L.Term ℕ),
      (∀ π ∈ Λ, (π.varFinset : Set ℕ) ⊆ (Γ.biUnion Term.varFinset : Set ℕ) \ {p}) ∧
      S.EntailsSet (Γ : Set (L.Term ℕ)) Λ ∧
      ∀ (Ψ : Set (L.Term ℕ)) (φ : L.Term ℕ),
        (∀ σ ∈ Ψ, p ∉ σ.varFinset) → p ∉ φ.varFinset →
        S.entails ((Γ : Set (L.Term ℕ)) ∪ Ψ) φ → S.entails ((Λ : Set (L.Term ℕ)) ∪ Ψ) φ

/-- Definitional unfolding of `HasRightDeductiveUniformInterpolation`. -/
theorem hasRightDeductiveUniformInterpolation_def (S : SententialLogic L) :
    HasRightDeductiveUniformInterpolation S =
      ∀ (Γ : Finset (L.Term ℕ)) (p : ℕ),
        ∃ Λ : Finset (L.Term ℕ),
          (∀ π ∈ Λ, (π.varFinset : Set ℕ) ⊆ (Γ.biUnion Term.varFinset : Set ℕ) \ {p}) ∧
          S.EntailsSet (Γ : Set (L.Term ℕ)) Λ ∧
          ∀ (Ψ : Set (L.Term ℕ)) (φ : L.Term ℕ),
            (∀ σ ∈ Ψ, p ∉ σ.varFinset) → p ∉ φ.varFinset →
            S.entails ((Γ : Set (L.Term ℕ)) ∪ Ψ) φ → S.entails ((Λ : Set (L.Term ℕ)) ∪ Ψ) φ :=
  rfl

/-- Characterization of `HasRightDeductiveUniformInterpolation`. -/
@[simp, grind =] theorem hasRightDeductiveUniformInterpolation_iff
    {S : SententialLogic L} :
    HasRightDeductiveUniformInterpolation S ↔
      ∀ (Γ : Finset (L.Term ℕ)) (p : ℕ),
        ∃ Λ : Finset (L.Term ℕ),
          (∀ π ∈ Λ, (π.varFinset : Set ℕ) ⊆ (Γ.biUnion Term.varFinset : Set ℕ) \ {p}) ∧
          S.EntailsSet (Γ : Set (L.Term ℕ)) Λ ∧
          ∀ (Ψ : Set (L.Term ℕ)) (φ : L.Term ℕ),
            (∀ σ ∈ Ψ, p ∉ σ.varFinset) → p ∉ φ.varFinset →
            S.entails ((Γ : Set (L.Term ℕ)) ∪ Ψ) φ → S.entails ((Λ : Set (L.Term ℕ)) ∪ Ψ) φ :=
  Iff.rfl

/-- Iterated variable elimination for `HasRightDeductiveUniformInterpolation`: any finite set of
variables `P : Finset ℕ` can be eliminated uniformly from a finite premise set `Γ`. -/
theorem HasRightDeductiveUniformInterpolation.elimFinset {S : SententialLogic L}
    (hRUI : HasRightDeductiveUniformInterpolation S) (Γ : Finset (L.Term ℕ)) (P : Finset ℕ) :
    ∃ Λ : Finset (L.Term ℕ),
      (∀ π ∈ Λ, (π.varFinset : Set ℕ) ⊆ (Γ.biUnion Term.varFinset : Set ℕ) \ (P : Set ℕ)) ∧
      S.EntailsSet (Γ : Set (L.Term ℕ)) Λ ∧
      ∀ (Ψ : Set (L.Term ℕ)) (φ : L.Term ℕ),
        (∀ σ ∈ Ψ, ∀ p ∈ P, p ∉ σ.varFinset) → (∀ p ∈ P, p ∉ φ.varFinset) →
        S.entails ((Γ : Set (L.Term ℕ)) ∪ Ψ) φ → S.entails ((Λ : Set (L.Term ℕ)) ∪ Ψ) φ := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨Γ, fun π hπ n hn ↦ ⟨Finset.mem_biUnion.mpr ⟨π, hπ, hn⟩, by simp⟩,
      SententialLogic.EntailsSet.refl S (Γ : Set (L.Term ℕ)), fun _ _ _ _ h ↦ h⟩
  | @insert p P _ ih =>
    rcases ih with ⟨Λ₀, hΛ₀var, hΓΛ₀, hΛ₀ent⟩
    rcases hRUI Λ₀ p with ⟨Λ, hΛvar, hΛ₀Λ, hΛent⟩
    refine ⟨Λ, fun π hπ n hn ↦ ?_, hΓΛ₀.trans hΛ₀Λ, fun Ψ φ hΨ hφ hent ↦ ?_⟩
    · rcases hΛvar π hπ hn with ⟨hnΛ₀, hnp⟩
      rcases Finset.mem_biUnion.mp hnΛ₀ with ⟨π₀, hπ₀, hnπ₀⟩
      rcases hΛ₀var π₀ hπ₀ hnπ₀ with ⟨hnΓ, hnP⟩
      refine ⟨hnΓ, fun hmem ↦ ?_⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hmem) with rfl | hnP'
      · exact hnp (Set.mem_singleton n)
      · exact hnP (Finset.mem_coe.mpr hnP')
    · have hΨP : ∀ σ ∈ Ψ, ∀ q ∈ P, q ∉ σ.varFinset :=
        fun σ hσ q hq ↦ hΨ σ hσ q (Finset.mem_insert_of_mem hq)
      have hφP : ∀ q ∈ P, q ∉ φ.varFinset :=
        fun q hq ↦ hφ q (Finset.mem_insert_of_mem hq)
      have hΨp : ∀ σ ∈ Ψ, p ∉ σ.varFinset :=
        fun σ hσ ↦ hΨ σ hσ p (Finset.mem_insert_self p P)
      have hφp : p ∉ φ.varFinset := hφ p (Finset.mem_insert_self p P)
      exact hΛent Ψ φ hΨp hφp (hΛ₀ent Ψ φ hΨP hφP hent)

/-- Single-formula right uniform interpolation (without side premises) for a sentential logic `S`:
for every formula `φ` and variable `p`, there exists a `p`-free formula `χ` such that `{φ} ⊢ χ`
and `{φ} ⊢ ψ → {χ} ⊢ ψ` for all `p`-free `ψ`. -/
@[expose] def HasSingleRightUniformInterpolation (S : SententialLogic L) : Prop :=
  ∀ (φ : L.Term ℕ) (p : ℕ),
    ∃ χ : L.Term ℕ, p ∉ χ.varFinset ∧ S.entails {φ} χ ∧
      ∀ ψ : L.Term ℕ, p ∉ ψ.varFinset → S.entails {φ} ψ → S.entails {χ} ψ

/-- Definitional unfolding of `HasSingleRightUniformInterpolation`. -/
theorem hasSingleRightUniformInterpolation_def (S : SententialLogic L) :
    HasSingleRightUniformInterpolation S =
      ∀ (φ : L.Term ℕ) (p : ℕ),
        ∃ χ : L.Term ℕ, p ∉ χ.varFinset ∧ S.entails {φ} χ ∧
          ∀ ψ : L.Term ℕ, p ∉ ψ.varFinset → S.entails {φ} ψ → S.entails {χ} ψ := rfl

/-- Characterization of `HasSingleRightUniformInterpolation`. -/
@[simp, grind =] theorem hasSingleRightUniformInterpolation_iff
    {S : SententialLogic L} :
    HasSingleRightUniformInterpolation S ↔
      ∀ (φ : L.Term ℕ) (p : ℕ),
        ∃ χ : L.Term ℕ, p ∉ χ.varFinset ∧ S.entails {φ} χ ∧
          ∀ ψ : L.Term ℕ, p ∉ ψ.varFinset → S.entails {φ} ψ → S.entails {χ} ψ := Iff.rfl

/-- Presence of a binary conjunction and an empty-conjunction truth constant in `S`. -/
@[expose] def HasConjunction (S : SententialLogic L) : Prop :=
  ∃ (conj : L.Term (Fin 2)) (topTerm : L.Term Empty),
    S.entails ∅ (topTerm.relabel Empty.elim) ∧
    ∀ φ ψ : L.Term ℕ,
      S.entails {φ, ψ} (conj.subst ![φ, ψ]) ∧
      S.entails {conj.subst ![φ, ψ]} φ ∧
      S.entails {conj.subst ![φ, ψ]} ψ

/-- Definitional unfolding of `HasConjunction`. -/
theorem hasConjunction_def (S : SententialLogic L) :
    HasConjunction S =
      ∃ (conj : L.Term (Fin 2)) (topTerm : L.Term Empty),
        S.entails ∅ (topTerm.relabel Empty.elim) ∧
        ∀ φ ψ : L.Term ℕ,
          S.entails {φ, ψ} (conj.subst ![φ, ψ]) ∧
          S.entails {conj.subst ![φ, ψ]} φ ∧
          S.entails {conj.subst ![φ, ψ]} ψ := rfl

/-- Characterization of `HasConjunction`. -/
@[simp, grind =] theorem hasConjunction_iff {S : SententialLogic L} :
    HasConjunction S ↔
      ∃ (conj : L.Term (Fin 2)) (topTerm : L.Term Empty),
        S.entails ∅ (topTerm.relabel Empty.elim) ∧
        ∀ φ ψ : L.Term ℕ,
          S.entails {φ, ψ} (conj.subst ![φ, ψ]) ∧
          S.entails {conj.subst ![φ, ψ]} φ ∧
          S.entails {conj.subst ![φ, ψ]} ψ := Iff.rfl

/-- An `L`-structure `A` is *finitely presented relative to `K`* if it is `L`-isomorphic to
`L.Term Y / eqConseqCongruence K Y Θ` for some finite `Y : Finset ℕ` and finite `Θ`. -/
@[expose] def IsFinitelyPresentedIn (K : Set (Bundled.{w} L.Structure)) (A : Type w')
    [L.Structure A] : Prop :=
  ∃ (Y : Finset ℕ) (Θ : Finset (L.Term (Y : Set ℕ) × L.Term (Y : Set ℕ))),
    Nonempty (A ≃[L] (eqConseqCongruence K (Y : Set ℕ) (Θ : Set _)).Quotient)

/-- Definitional unfolding of `IsFinitelyPresentedIn`. -/
theorem isFinitelyPresentedIn_def (K : Set (Bundled.{w} L.Structure)) (A : Type w')
    [L.Structure A] :
    IsFinitelyPresentedIn K A =
      ∃ (Y : Finset ℕ) (Θ : Finset (L.Term (Y : Set ℕ) × L.Term (Y : Set ℕ))),
        Nonempty (A ≃[L] (eqConseqCongruence K (Y : Set ℕ) (Θ : Set _)).Quotient) := rfl

/-- Characterization of `IsFinitelyPresentedIn`. -/
@[simp, grind =] theorem isFinitelyPresentedIn_iff {K : Set (Bundled.{w} L.Structure)}
    {A : Type w'} [L.Structure A] :
    IsFinitelyPresentedIn K A ↔
      ∃ (Y : Finset ℕ) (Θ : Finset (L.Term (Y : Set ℕ) × L.Term (Y : Set ℕ))),
        Nonempty (A ≃[L] (eqConseqCongruence K (Y : Set ℕ) (Θ : Set _)).Quotient) := Iff.rfl

/-- Relative finite presentation `eqConseqCongruence K Y Θ` is finitely presented in `K`. -/
theorem eqConseqCongruence_quotient_isFinitelyPresentedIn
    (K : Set (Bundled.{w} L.Structure)) (Y : Finset ℕ)
    (Θ : Finset (L.Term (Y : Set ℕ) × L.Term (Y : Set ℕ))) :
    IsFinitelyPresentedIn K (eqConseqCongruence K (Y : Set ℕ) (Θ : Set _)).Quotient :=
  ⟨Y, Θ, ⟨Equiv.refl L _⟩⟩

/-- Relative finite presentation is invariant under `L`-isomorphism. -/
theorem Equiv.isFinitelyPresentedIn_iff {K : Set (Bundled.{w} L.Structure)}
    {A : Type w'} {B : Type*} [L.Structure A] [L.Structure B] (e : A ≃[L] B) :
    IsFinitelyPresentedIn K A ↔ IsFinitelyPresentedIn K B :=
  ⟨fun ⟨Y, Θ, ⟨eA⟩⟩ ↦ ⟨Y, Θ, ⟨eA.comp e.symm⟩⟩, fun ⟨Y, Θ, ⟨eB⟩⟩ ↦ ⟨Y, Θ, ⟨eB.comp e⟩⟩⟩

/-- Relative finite presentation is invariant under `ULift`. -/
theorem IsFinitelyPresentedIn.ulift_iff (K : Set (Bundled.{w} L.Structure))
    (A : Type*) [L.Structure A] :
    IsFinitelyPresentedIn K (ULift.{w'} A) ↔ IsFinitelyPresentedIn K A :=
  (Equiv.ulift.{u, v, _, w'} L A).isFinitelyPresentedIn_iff

/-- A class `K` of `L`-structures is a *coherent variety* (or coherent class) if every finitely
generated substructure of every finitely presented member `A ∈ K` is again finitely presented in
`K`. -/
@[expose] def IsCoherentVariety (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, IsFinitelyPresentedIn K A →
    ∀ B : L.Substructure A, IsFinitelyGenerated L B → IsFinitelyPresentedIn K B

/-- Definitional unfolding of `IsCoherentVariety`. -/
theorem isCoherentVariety_def (K : Set (Bundled.{w} L.Structure)) :
    IsCoherentVariety K =
      ∀ A ∈ K, IsFinitelyPresentedIn K A →
        ∀ B : L.Substructure A, IsFinitelyGenerated L B → IsFinitelyPresentedIn K B := rfl

/-- Characterization of `IsCoherentVariety`. -/
@[simp, grind =] theorem isCoherentVariety_iff {K : Set (Bundled.{w} L.Structure)} :
    IsCoherentVariety K ↔
      ∀ A ∈ K, IsFinitelyPresentedIn K A →
        ∀ B : L.Substructure A, IsFinitelyGenerated L B → IsFinitelyPresentedIn K B := Iff.rfl

end Predicates

/-! ### 2. Term Variables, Conjunction Folding, and Presentation Change -/

section TermAndPresentation

variable {L : Language.{u, v}}

private lemma varFinset_relabel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (g : α → β) (t : L.Term α) : (t.relabel g).varFinset = t.varFinset.image g := by
  induction t with
  | var a => simp [Term.relabel]
  | func f ts ih =>
    ext b; simp only [Term.relabel, Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, ih]
    exact ⟨fun ⟨i, a, ha, hb⟩ ↦ ⟨a, ⟨i, ha⟩, hb⟩, fun ⟨a, ⟨i, ha⟩, hb⟩ ↦ ⟨i, a, ha, hb⟩⟩

private lemma varFinset_relabel_subtype_val_subset {α : Type*} [DecidableEq α]
    {Y : Set α} (t : L.Term Y) : ((t.relabel Subtype.val).varFinset : Set α) ⊆ Y := by
  classical
  rw [varFinset_relabel]; rintro a ha
  rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨y, _, rfl⟩; exact y.property

private lemma varFinset_empty_term (t : L.Term Empty) : t.varFinset = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun e ↦ Empty.elim e

private lemma varFinset_subst_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (t : L.Term α) (σ : α → L.Term β) {X : Set β}
    (hσ : ∀ a ∈ t.varFinset, ((σ a).varFinset : Set β) ⊆ X) :
    ((t.subst σ).varFinset : Set β) ⊆ X := by
  induction t with
  | var a => exact hσ a (by simp [Term.varFinset])
  | func f ts ih =>
    intro b hb
    simp only [Term.subst, Term.varFinset, Finset.coe_biUnion, Finset.mem_coe,
      Finset.mem_univ, Set.mem_iUnion] at hb
    rcases hb with ⟨i, _, hbi⟩
    refine ih i (fun a ha ↦ hσ a ?_) hbi
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, ha⟩

private lemma subst_eq_self_of_varFinset {α : Type*} [DecidableEq α]
    (t : L.Term α) {σ : α → L.Term α} (hσ : ∀ a ∈ t.varFinset, σ a = Term.var a) :
    t.subst σ = t := by
  induction t with
  | var a => exact hσ a (by simp [Term.varFinset])
  | func f ts ih =>
    simp only [Term.subst]; congr 1; funext i
    refine ih i fun a ha ↦ hσ a ?_
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, ha⟩

private lemma varFinset_subst_pairSubst_subset {X : Set ℕ} {α β : L.Term ℕ}
    (hα : (α.varFinset : Set ℕ) ⊆ X) (hβ : (β.varFinset : Set ℕ) ⊆ X) (δ : L.Term (Fin 2)) :
    ((δ.subst (pairSubst α β)).varFinset : Set ℕ) ⊆ X := by
  induction δ with
  | var i =>
    fin_cases i
    · simpa [Term.subst, pairSubst_zero] using hα
    · simpa [Term.subst, pairSubst_one] using hβ
  | func f ts ih =>
    intro n hn
    simp only [Term.subst, Term.varFinset, Finset.coe_biUnion, Finset.mem_coe,
      Finset.mem_univ, Set.mem_iUnion] at hn
    exact let ⟨i, _, hi⟩ := hn; ih i hi

private noncomputable def conjList (conj : L.Term (Fin 2)) (topTerm : L.Term Empty) :
    List (L.Term ℕ) → L.Term ℕ
  | [] => topTerm.relabel Empty.elim
  | t :: ts => conj.subst ![t, conjList conj topTerm ts]

private lemma conjList_varFinset_subset (conj : L.Term (Fin 2)) (topTerm : L.Term Empty)
    {X : Set ℕ} (l : List (L.Term ℕ)) (hl : ∀ t ∈ l, (t.varFinset : Set ℕ) ⊆ X) :
    ((conjList conj topTerm l).varFinset : Set ℕ) ⊆ X := by
  induction l with
  | nil =>
    simp [conjList, varFinset_relabel, varFinset_empty_term]
  | cons t ts ih =>
    simp only [conjList]
    refine varFinset_subst_subset conj _ fun i _ ↦ ?_
    fin_cases i
    · exact hl t (by simp)
    · exact ih fun s hs ↦ hl s (by simp [hs])

private lemma entails_conjList {S : SententialLogic L} {conj : L.Term (Fin 2)}
    {topTerm : L.Term Empty} (htop : S.entails ∅ (topTerm.relabel Empty.elim))
    (hconj : ∀ φ ψ : L.Term ℕ, S.entails {φ, ψ} (conj.subst ![φ, ψ]) ∧
      S.entails {conj.subst ![φ, ψ]} φ ∧ S.entails {conj.subst ![φ, ψ]} ψ)
    (l : List (L.Term ℕ)) :
    S.entails {t : L.Term ℕ | t ∈ l} (conjList conj topTerm l) := by
  induction l with
  | nil => exact S.mono htop (Set.empty_subset _)
  | cons t ts ih =>
    have ht : S.entails {s : L.Term ℕ | s ∈ t :: ts} t := S.id (by simp)
    have hts : S.entails {s : L.Term ℕ | s ∈ t :: ts} (conjList conj topTerm ts) :=
      S.mono ih fun s hs ↦ List.mem_cons_of_mem t hs
    refine S.cut (hconj t (conjList conj topTerm ts)).1 fun χ hχ ↦ ?_
    rcases Set.mem_insert_iff.mp hχ with rfl | hχ'
    · exact ht
    · rw [Set.mem_singleton_iff.mp hχ']; exact hts

private lemma conjList_entails_of_mem {S : SententialLogic L} {conj : L.Term (Fin 2)}
    {topTerm : L.Term Empty}
    (hconj : ∀ φ ψ : L.Term ℕ, S.entails {φ, ψ} (conj.subst ![φ, ψ]) ∧
      S.entails {conj.subst ![φ, ψ]} φ ∧ S.entails {conj.subst ![φ, ψ]} ψ)
    (l : List (L.Term ℕ)) {t : L.Term ℕ} (ht : t ∈ l) :
    S.entails {conjList conj topTerm l} t := by
  induction l with
  | nil => simp at ht
  | cons s ts ih =>
    rcases List.mem_cons.mp ht with rfl | hts
    · exact (hconj t (conjList conj topTerm ts)).2.1
    · refine S.cut (ih hts) fun χ hχ ↦ ?_
      rw [Set.mem_singleton_iff.mp hχ]
      exact (hconj s (conjList conj topTerm ts)).2.2

private noncomputable def conjFinset (conj : L.Term (Fin 2)) (topTerm : L.Term Empty)
    (Γ : Finset (L.Term ℕ)) : L.Term ℕ :=
  conjList conj topTerm Γ.toList

private lemma conjFinset_varFinset_subset (conj : L.Term (Fin 2)) (topTerm : L.Term Empty)
    {X : Set ℕ} (Γ : Finset (L.Term ℕ)) (hΓ : ∀ γ ∈ Γ, (γ.varFinset : Set ℕ) ⊆ X) :
    ((conjFinset conj topTerm Γ).varFinset : Set ℕ) ⊆ X :=
  conjList_varFinset_subset conj topTerm Γ.toList fun t ht ↦ hΓ t (Finset.mem_toList.mp ht)

private lemma entails_conjFinset {S : SententialLogic L} {conj : L.Term (Fin 2)}
    {topTerm : L.Term Empty} (htop : S.entails ∅ (topTerm.relabel Empty.elim))
    (hconj : ∀ φ ψ : L.Term ℕ, S.entails {φ, ψ} (conj.subst ![φ, ψ]) ∧
      S.entails {conj.subst ![φ, ψ]} φ ∧ S.entails {conj.subst ![φ, ψ]} ψ)
    (Γ : Finset (L.Term ℕ)) :
    S.entails (Γ : Set (L.Term ℕ)) (conjFinset conj topTerm Γ) := by
  refine S.mono (entails_conjList htop hconj Γ.toList) fun t ht ↦ ?_
  exact Finset.mem_coe.mpr (Finset.mem_toList.mp ht)

private lemma conjFinset_entailsSet {S : SententialLogic L} {conj : L.Term (Fin 2)}
    {topTerm : L.Term Empty}
    (hconj : ∀ φ ψ : L.Term ℕ, S.entails {φ, ψ} (conj.subst ![φ, ψ]) ∧
      S.entails {conj.subst ![φ, ψ]} φ ∧ S.entails {conj.subst ![φ, ψ]} ψ)
    (Γ : Finset (L.Term ℕ)) :
    S.EntailsSet {conjFinset conj topTerm Γ} (Γ : Set (L.Term ℕ)) :=
  fun _ hγ ↦ conjList_entails_of_mem hconj Γ.toList (Finset.mem_toList.mpr hγ)

/-- In a sentential logic with conjunction, right deductive uniform interpolation implies
single-formula right uniform interpolation. -/
theorem HasRightDeductiveUniformInterpolation.hasSingleRightUniformInterpolation
    {S : SententialLogic L} (hRUI : HasRightDeductiveUniformInterpolation S)
    (hconj : HasConjunction S) : HasSingleRightUniformInterpolation S := by
  classical
  rcases hconj with ⟨conj, topTerm, htop, hconj_laws⟩
  intro φ p
  rcases hRUI {φ} p with ⟨Λ, hΛvar, hφΛ, hΛent⟩
  let χ : L.Term ℕ := conjFinset conj topTerm Λ
  have hχp : p ∉ χ.varFinset := fun hp ↦
    let hsub := conjFinset_varFinset_subset conj topTerm Λ (X := {n | n ≠ p})
      (fun π hπ n hn ↦ (hΛvar π hπ hn).2) hp
    hsub rfl
  have hφχ : S.entails {φ} χ := by
    refine S.cut (entails_conjFinset htop hconj_laws Λ) fun π hπ ↦ ?_
    exact by simpa using hφΛ π hπ
  refine ⟨χ, hχp, hφχ, fun ψ hψp hφψ ↦ ?_⟩
  have hΛψ : S.entails (Λ : Set (L.Term ℕ)) ψ := by
    simpa only [Set.union_empty] using
      hΛent ∅ ψ (fun _ hmem ↦ False.elim hmem) hψp (by simpa only [Finset.coe_singleton,
        Set.union_empty] using hφψ)
  exact S.cut hΛψ (conjFinset_entailsSet hconj_laws Λ)

/-- Iterated variable elimination for single-formula right uniform interpolation in a logic with
conjunction: any finite set `P` disjoint from `Y₀` can be eliminated from a formula `φ` over
`Y₀ ∪ P`, yielding a formula `χ` over `Y₀`. -/
theorem HasSingleRightUniformInterpolation.elimFinset_of_hasConjunction
    {S : SententialLogic L} (hSRUI : HasSingleRightUniformInterpolation S)
    (hconj : HasConjunction S) (Y₀ P : Finset ℕ) (hdisj : Disjoint Y₀ P) :
    ∀ φ : L.Term ℕ, (φ.varFinset : Set ℕ) ⊆ (Y₀ : Set ℕ) ∪ (P : Set ℕ) →
      ∃ χ : L.Term ℕ, (χ.varFinset : Set ℕ) ⊆ (Y₀ : Set ℕ) ∧ S.entails {φ} χ ∧
        ∀ ψ : L.Term ℕ, (ψ.varFinset : Set ℕ) ⊆ (Y₀ : Set ℕ) →
          S.entails {φ} ψ → S.entails {χ} ψ := by
  classical
  rcases hconj with ⟨_, topTerm, _, _⟩
  induction P using Finset.induction_on with
  | empty =>
    intro φ hφ
    refine ⟨φ, by simpa using hφ, S.id (Set.mem_singleton φ), fun _ _ h ↦ h⟩
  | @insert p P _ ih =>
    intro φ hφ
    rcases hSRUI φ p with ⟨χ₀, hχ₀p, hφχ₀, hχ₀ent⟩
    let fallback : L.Term ℕ :=
      if hY₀ : Y₀.Nonempty then Term.var (Classical.choose hY₀) else topTerm.relabel Empty.elim
    have hfb_var : (fallback.varFinset : Set ℕ) ⊆ (Y₀ : Set ℕ) := by
      dsimp only [fallback]; split_ifs with hY₀
      · simp [Classical.choose_spec hY₀]
      · simp [varFinset_relabel, varFinset_empty_term]
    let σ : ℕ → L.Term ℕ := fun r ↦ if r ∈ insert p (Y₀ ∪ P) then Term.var r else fallback
    let χ₁ : L.Term ℕ := χ₀.subst σ
    have hχ₁var : (χ₁.varFinset : Set ℕ) ⊆ (Y₀ : Set ℕ) ∪ (P : Set ℕ) := by
      refine varFinset_subst_subset χ₀ σ fun r hr ↦ ?_
      dsimp only [σ]; split_ifs with hrmem
      · rcases Finset.mem_insert.mp hrmem with rfl | hrYP
        · exact False.elim (hχ₀p hr)
        · rcases Finset.mem_union.mp hrYP with hrY₀ | hrP
          · simp [Term.varFinset, hrY₀]
          · simp [Term.varFinset, hrP]
      · exact hfb_var.trans Set.subset_union_left
    have hφσ : φ.subst σ = φ := by
      refine subst_eq_self_of_varFinset φ fun r hr ↦ ?_
      have hr' : r ∈ insert p (Y₀ ∪ P) := by
        rcases hφ hr with hrY₀ | hrP
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left P hrY₀)
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hrP) with rfl | hrP'
          · exact Finset.mem_insert_self r (Y₀ ∪ P)
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right Y₀ hrP')
      dsimp only [σ]; split_ifs; rfl
    have hφχ₁ : S.entails {φ} χ₁ := by
      simpa only [Set.image_singleton, hφσ] using S.subst σ hφχ₀
    have hdisj' : Disjoint Y₀ P :=
      Finset.disjoint_of_subset_right (Finset.subset_insert p P) hdisj
    rcases ih hdisj' χ₁ hχ₁var with ⟨χ, hχvar, hχ₁χ, hχent⟩
    refine ⟨χ, hχvar,
      S.cut hχ₁χ fun _ hmem ↦ by rw [Set.mem_singleton_iff.mp hmem]; exact hφχ₁,
      fun ψ hψvar hφψ ↦ ?_⟩
    have hψp : p ∉ ψ.varFinset := fun hpψ ↦
      Finset.disjoint_left.mp hdisj (hψvar hpψ) (Finset.mem_insert_self p P)
    have hχ₀ψ : S.entails {χ₀} ψ := hχ₀ent ψ hψp hφψ
    have hψσ : ψ.subst σ = ψ := by
      refine subst_eq_self_of_varFinset ψ fun r hr ↦ ?_
      have hrY₀ : r ∈ insert p (Y₀ ∪ P) :=
        Finset.mem_insert_of_mem (Finset.mem_union_left P (hψvar hr))
      dsimp only [σ]; split_ifs; rfl
    have hχ₁ψ : S.entails {χ₁} ψ := by
      simpa only [Set.image_singleton, hψσ] using S.subst σ hχ₀ψ
    exact hχent ψ hψvar hχ₁ψ

/-- **Presentation-change theorem**: if `A` is finitely presented in `K` (over any finite variable
set) and `q : L.Term Y₀ →[L] A` is a surjective homomorphism from a finite variable set `Y₀`, then
`Congruence.ker q` equals `eqConseqCongruence K Y₀ Θ₀` for some finite equation set `Θ₀`. -/
theorem IsFinitelyPresentedIn.exists_finset_ker_eq_eqConseqCongruence
    {K : Set (Bundled.{w} L.Structure)} {A : Type w'} [L.Structure A]
    (hA : IsFinitelyPresentedIn K A) {Y₀ : Finset ℕ}
    (q : L.Term (Y₀ : Set ℕ) →[L] A) (hq : Function.Surjective q) :
    ∃ Θ₀ : Finset (L.Term (Y₀ : Set ℕ) × L.Term (Y₀ : Set ℕ)),
      Congruence.ker q = eqConseqCongruence K (Y₀ : Set ℕ) (Θ₀ : Set _) := by
  classical
  rcases hA with ⟨Z, Φ, ⟨e⟩⟩
  let θZ := eqConseqCongruence K (Z : Set ℕ) (Φ : Set _)
  let Q := θZ.Quotient
  have hu : ∀ z : ↥(Z : Set ℕ),
      ∃ t : L.Term (Y₀ : Set ℕ), e (q t) = θZ.quotMk (Term.var z) :=
    fun z ↦ let ⟨t, ht⟩ := hq (e.symm (θZ.quotMk (Term.var z))); ⟨t, by simp [ht]⟩
  choose u hu_eq using hu
  have hw : ∀ y : ↥(Y₀ : Set ℕ),
      ∃ s : L.Term (Z : Set ℕ), θZ.quotMk s = e (q (Term.var y)) :=
    fun y ↦ θZ.quotMk_surjective (e (q (Term.var y)))
  choose w hw_eq using hw
  let σZ : L.Term (Z : Set ℕ) →[L] L.Term (Y₀ : Set ℕ) := Term.substHom u
  let σY : L.Term (Y₀ : Set ℕ) →[L] L.Term (Z : Set ℕ) := Term.substHom w
  have heq_u : ∀ s : L.Term (Z : Set ℕ), e (q (s.subst u)) = θZ.quotMk s := by
    intro s
    have hhom : e.toHom.comp (q.comp σZ) = θZ.quotMk := Term.hom_ext fun z ↦ hu_eq z
    exact congrArg (fun f : L.Term (Z : Set ℕ) →[L] Q ↦ f s) hhom
  have heq_w : ∀ t : L.Term (Y₀ : Set ℕ), θZ.quotMk (t.subst w) = e (q t) := by
    intro t
    have hhom : θZ.quotMk.comp σY = e.toHom.comp q := Term.hom_ext fun y ↦ hw_eq y
    exact congrArg (fun f : L.Term (Y₀ : Set ℕ) →[L] Q ↦ f t) hhom
  let ΦY : Finset (L.Term (Y₀ : Set ℕ) × L.Term (Y₀ : Set ℕ)) :=
    Φ.image fun p ↦ (p.1.subst u, p.2.subst u)
  let RY : Finset (L.Term (Y₀ : Set ℕ) × L.Term (Y₀ : Set ℕ)) :=
    Y₀.attach.image fun y ↦
      (Term.var ⟨y.val, Finset.mem_coe.mpr y.property⟩,
          (w ⟨y.val, Finset.mem_coe.mpr y.property⟩).subst u)
  let Θ₀ : Finset (L.Term (Y₀ : Set ℕ) × L.Term (Y₀ : Set ℕ)) := ΦY ∪ RY
  refine ⟨Θ₀, Congruence.ext fun t₁ t₂ ↦ ⟨fun hker ↦ ?_, fun heqc ↦ ?_⟩⟩
  · have hq12 : q t₁ = q t₂ := hker
    have hθZ : θZ (t₁.subst w) (t₂.subst w) := by
      rw [← θZ.quotMk_eq_iff, heq_w t₁, heq_w t₂, hq12]
    rw [eqConseqCongruence_rel]; intro B hB v hv
    have hv_var : ∀ y : ↥(Y₀ : Set ℕ),
        v y.val = (((w y).subst u).relabel Subtype.val).realize v := fun y ↦ by
      have hy_mem : (Term.var y, (w y).subst u) ∈
          (Θ₀ : Set (L.Term (Y₀ : Set ℕ) × L.Term (Y₀ : Set ℕ))) :=
        Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨y.val, Finset.mem_coe.mp y.property⟩, Finset.mem_attach _ _,
              rfl⟩))
      exact hv (relabelEq Subtype.val (Term.var y, (w y).subst u)) ⟨_, hy_mem, rfl⟩
    let vZ : ℕ → B := fun n ↦ if hn : n ∈ Z then ((u ⟨n, hn⟩).relabel Subtype.val).realize v
      else v 0
    have hvZ_term : ∀ s : L.Term (Z : Set ℕ),
        (s.relabel Subtype.val).realize vZ = ((s.subst u).relabel Subtype.val).realize v := by
      intro s; rw [Term.realize_relabel, Term.relabel_subst, Term.realize_subst]
      congr 1; funext z
      have hz : z.val ∈ Z := Finset.mem_coe.mp z.property
      simp [vZ, hz]
    have hvZ_Φ : ∀ q' ∈ relabelEq Subtype.val ''
        (Φ : Set (L.Term (Z : Set ℕ) × L.Term (Z : Set ℕ))),
        q'.1.realize vZ = q'.2.realize vZ := by
      rintro _ ⟨p, hp, rfl⟩
      have hpΘ₀ : (p.1.subst u, p.2.subst u) ∈
          (Θ₀ : Set (L.Term (Y₀ : Set ℕ) × L.Term (Y₀ : Set ℕ))) :=
        Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
      rw [relabelEq_fst, relabelEq_snd, hvZ_term p.1, hvZ_term p.2]
      exact hv (relabelEq Subtype.val (p.1.subst u, p.2.subst u)) ⟨_, hpΘ₀, rfl⟩
    have hsub_eq := (eqConseqCongruence_rel K (Z : Set ℕ) (Φ : Set _)).mp hθZ B hB vZ hvZ_Φ
    have ht_w : ∀ t : L.Term (Y₀ : Set ℕ),
        ((t.subst w).relabel Subtype.val).realize vZ = (t.relabel Subtype.val).realize v := by
      intro t
      rw [Term.relabel_subst, Term.realize_subst, Term.realize_relabel]
      congr 1; funext y
      exact (hvZ_term (w y)).trans (hv_var y).symm
    rwa [ht_w t₁, ht_w t₂] at hsub_eq
  · have hQmem : Bundled.of (c := L.Structure) Q ∈
        _root_.FirstOrder.Language.equivAlgSemantics.{u, v, w, u} K :=
      eqConseqCongruence_mem_equivAlgSemantics K (Z : Set ℕ) (Φ : Set _)
    let d₀ : Q := e (q t₁)
    let vQ : ℕ → Q := fun n ↦ if hn : n ∈ Y₀ then e (q (Term.var ⟨n, hn⟩)) else d₀
    have hvQ_term : ∀ t : L.Term (Y₀ : Set ℕ), (t.relabel Subtype.val).realize vQ = e (q t) := by
      intro t; rw [Term.realize_relabel]
      have hv_comp : vQ ∘ Subtype.val = (e.toHom.comp q) ∘ Term.var :=
        funext fun y ↦ by
          have hy : y.val ∈ Y₀ := Finset.mem_coe.mp y.property
          simp [vQ, hy]
      rw [hv_comp, HomClass.realize_term (e.toHom.comp q), Term.realize_var_id]; rfl
    have hvQ_Θ₀ : ∀ p ∈ relabelEq Subtype.val ''
        (Θ₀ : Set (L.Term (Y₀ : Set ℕ) × L.Term (Y₀ : Set ℕ))),
        p.1.realize vQ = p.2.realize vQ := by
      rintro _ ⟨r, hr, rfl⟩
      rw [relabelEq_fst, relabelEq_snd, hvQ_term r.1, hvQ_term r.2]
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hr) with hrΦ | hrRY
      · rcases Finset.mem_image.mp hrΦ with ⟨p, hp, rfl⟩
        rw [heq_u p.1, heq_u p.2, θZ.quotMk_eq_iff]
        exact (eqConseqCongruence_rel K (Z : Set ℕ) (Φ : Set _)).mpr
          (EqConseq.id ⟨p, Finset.mem_coe.mpr hp, rfl⟩)
      · rcases Finset.mem_image.mp hrRY with ⟨y, _, rfl⟩
        rw [heq_u (w ⟨y.val, Finset.mem_coe.mpr y.property⟩), hw_eq ⟨y.val, Finset.mem_coe.mpr
            y.property⟩]
    have hEqQ := (mem_equivAlgSemantics_iff.mp hQmem) (relabelEq Subtype.val '' (Θ₀ : Set _))
      (t₁.relabel Subtype.val, t₂.relabel Subtype.val) ((eqConseqCongruence_rel _ _ _).mp heqc)
    have hres := (eqConseq_singleton_iff.mp hEqQ) vQ hvQ_Θ₀
    rw [hvQ_term t₁, hvQ_term t₂] at hres
    exact e.injective hres

private lemma exists_substructure_generators_and_ambient_presentation
    {K : Set (Bundled.{w} L.Structure)} {A : Bundled.{w} L.Structure}
    (hfpA : IsFinitelyPresentedIn K A) (B : L.Substructure A) (hfgB : IsFinitelyGenerated L B) :
    ∃ (Y₀ Y₁ : Finset ℕ) (gB : ↥(Y₀ : Set ℕ) → B) (gA : ↥((Y₀ ∪ Y₁ : Finset ℕ) : Set ℕ) → A)
      (Θ : Finset (L.Term ((Y₀ ∪ Y₁ : Finset ℕ) : Set ℕ) ×
        L.Term ((Y₀ ∪ Y₁ : Finset ℕ) : Set ℕ))),
      Disjoint Y₀ Y₁ ∧
      Function.Surjective (Term.evalHom (L := L) gB) ∧
      Function.Surjective (Term.evalHom (L := L) gA) ∧
      (∀ y : ↥(Y₀ : Set ℕ),
        gA ⟨y.val, Finset.mem_coe.mpr (Finset.mem_union_left Y₁ (Finset.mem_coe.mp y.property))⟩ =
          (gB y).val) ∧
      Congruence.ker (Term.evalHom (L := L) gA) =
        eqConseqCongruence K ((Y₀ ∪ Y₁ : Finset ℕ) : Set ℕ) (Θ : Set _) := by
  classical
  rcases hfgB with ⟨sB, hsBfin, hsBtop⟩
  let sBFin : Finset B := hsBfin.toFinset
  let n₀ : ℕ := sBFin.card
  let eB : sBFin ≃ Fin n₀ := sBFin.equivFin
  let Y₀ : Finset ℕ := Finset.range n₀
  let gB : ↥(Y₀ : Set ℕ) → B := fun y ↦
    (eB.symm ⟨y.val, Finset.mem_range.mp (Finset.mem_coe.mp y.property)⟩).val
  have hrangeB : Set.range gB = sB := by
    ext b; constructor
    · rintro ⟨y, rfl⟩
      exact hsBfin.mem_toFinset.mp (eB.symm _).property
    · intro hb
      let k : Fin n₀ := eB ⟨b, hsBfin.mem_toFinset.mpr hb⟩
      refine ⟨⟨k.val, Finset.mem_coe.mpr (Finset.mem_range.mpr k.isLt)⟩, ?_⟩
      change (eB.symm ⟨k.val, k.isLt⟩).val = b
      simp [k]
  let qB : L.Term (Y₀ : Set ℕ) →[L] B := Term.evalHom gB
  have hqB_surj : Function.Surjective qB := by
    rw [← Hom.range_eq_top, Term.range_evalHom, hrangeB]; exact hsBtop
  rcases hfpA with ⟨Z, Φ, ⟨eA⟩⟩
  let θZ := eqConseqCongruence K (Z : Set ℕ) (Φ : Set _)
  let Y₁ : Finset ℕ := Z.image (· + n₀)
  let Y : Finset ℕ := Y₀ ∪ Y₁
  have hdisj : Disjoint Y₀ Y₁ := by
    rw [Finset.disjoint_left]; intro n hn₀ hn₁
    rcases Finset.mem_image.mp hn₁ with ⟨z, _, rfl⟩
    have hlt := Finset.mem_range.mp hn₀; omega
  let gA : ↥(Y : Set ℕ) → A := fun y ↦
    if hy : y.val < n₀ then (gB ⟨y.val, Finset.mem_coe.mpr (Finset.mem_range.mpr hy)⟩).val
    else eA.symm (θZ.quotMk (Term.var ⟨y.val - n₀, by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp y.property) with hy₀ | hy₁
      · exact False.elim (hy (Finset.mem_range.mp hy₀))
      · rcases Finset.mem_image.mp hy₁ with ⟨z, hz, hz_eq⟩
        have hsub : y.val - n₀ = z := by omega
        exact hsub ▸ hz⟩))
  let qA : L.Term (Y : Set ℕ) →[L] A := Term.evalHom gA
  have hqA_surj : Function.Surjective qA := by
    intro a
    obtain ⟨s, hs⟩ := θZ.quotMk_surjective (eA a)
    let fZ : ↥(Z : Set ℕ) → ↥(Y : Set ℕ) := fun z ↦
      ⟨z.val + n₀, Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_coe.mp z.property)))⟩
    refine ⟨s.relabel fZ, ?_⟩
    change (s.relabel fZ).realize gA = a
    rw [Term.realize_relabel]
    have hcomp : gA ∘ fZ = (eA.symm.toHom.comp θZ.quotMk) ∘ Term.var := by
      funext z
      have hnot : ¬ (z.val + n₀ < n₀) := by omega
      have hsub : z.val + n₀ - n₀ = z.val := by omega
      simp [gA, fZ, hnot, hsub]
    rw [hcomp, HomClass.realize_term (eA.symm.toHom.comp θZ.quotMk), Term.realize_var_id]
    change eA.symm (θZ.quotMk s) = a
    rw [hs, eA.symm_apply_apply]
  have hagree : ∀ y : ↥(Y₀ : Set ℕ),
      gA ⟨y.val, Finset.mem_coe.mpr (Finset.mem_union_left Y₁ (Finset.mem_coe.mp y.property))⟩ =
        (gB y).val := fun y ↦ by
    have hy : y.val < n₀ := Finset.mem_range.mp (Finset.mem_coe.mp y.property)
    simp [gA, hy]
  have hfpA' : IsFinitelyPresentedIn K A := ⟨Z, Φ, ⟨eA⟩⟩
  obtain ⟨Θ, hΘ⟩ := hfpA'.exists_finset_ker_eq_eqConseqCongruence qA hqA_surj
  exact ⟨Y₀, Y₁, gB, gA, Θ, hdisj, hqB_surj, hqA_surj, hagree, hΘ⟩

private lemma applyFormTransSet_finite {Δ : Set (L.Term (Fin 2))} (hΔ : Δ.Finite)
    {Θ : Set (L.Term ℕ × L.Term ℕ)} (hΘ : Θ.Finite) : (applyFormTransSet Δ Θ).Finite :=
  applyFormTransTerm_nat_eq Δ Θ ▸ applyFormTransTerm_finite hΔ hΘ

private theorem isCoherentVariety_of_elim {S : SententialLogic L}
    {K : Set (Bundled.{w} L.Structure)} {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))}
    {Δ : Set (L.Term (Fin 2))} [L.IsAlgebraic] (hτ : τ.Finite) (hΔ : Δ.Finite)
    (hpair : HasAlgebraizingPair S K τ Δ)
    (helim : ∀ (Y₀ Y₁ : Finset ℕ) (Γ_Δ : Finset (L.Term ℕ)), Disjoint Y₀ Y₁ →
      (Γ_Δ.biUnion Term.varFinset : Set ℕ) ⊆ (Y₀ : Set ℕ) ∪ (Y₁ : Set ℕ) →
      ∃ Λ : Finset (L.Term ℕ),
        (∀ π ∈ Λ, (π.varFinset : Set ℕ) ⊆ (Y₀ : Set ℕ)) ∧
        S.EntailsSet (Γ_Δ : Set (L.Term ℕ)) Λ ∧
        ∀ φ : L.Term ℕ, (φ.varFinset : Set ℕ) ⊆ (Y₀ : Set ℕ) →
          S.entails (Γ_Δ : Set (L.Term ℕ)) φ → S.entails (Λ : Set (L.Term ℕ)) φ) :
    IsCoherentVariety K := by
  classical
  intro A hA hfpA B hfgB
  obtain ⟨Y₀, Y₁, gB, gA, Θ, hdisj, hqB_surj, _, hagree, hΘker⟩ :=
    exists_substructure_generators_and_ambient_presentation hfpA B hfgB
  let Y : Finset ℕ := Y₀ ∪ Y₁
  let qB : L.Term (Y₀ : Set ℕ) →[L] B := Term.evalHom gB
  let qA : L.Term (Y : Set ℕ) →[L] A := Term.evalHom gA
  let Θ_ℕ : Finset (L.Term ℕ × L.Term ℕ) := Θ.image (relabelEq Subtype.val)
  have hΓΔ_fin : (applyFormTransSet Δ (Θ_ℕ : Set (L.Term ℕ × L.Term ℕ))).Finite :=
    applyFormTransSet_finite hΔ Θ_ℕ.finite_toSet
  let Γ_Δ : Finset (L.Term ℕ) := hΓΔ_fin.toFinset
  have hΓΔ_coe : (Γ_Δ : Set (L.Term ℕ)) =
      applyFormTransSet Δ (Θ_ℕ : Set (L.Term ℕ × L.Term ℕ)) := hΓΔ_fin.coe_toFinset
  have hΓΔ_var : (Γ_Δ.biUnion Term.varFinset : Set ℕ) ⊆ (Y₀ : Set ℕ) ∪ (Y₁ : Set ℕ) := by
    intro n hn
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hn) with ⟨γ, hγ, hnγ⟩
    have hγ' : γ ∈ applyFormTransSet Δ (Θ_ℕ : Set (L.Term ℕ × L.Term ℕ)) :=
      hΓΔ_coe ▸ Finset.mem_coe.mpr hγ
    rcases mem_applyFormTransSet_iff.mp hγ' with ⟨p, hp, hγp⟩
    rcases mem_applyFormTrans_iff.mp hγp with ⟨δ, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨q, _, rfl⟩
    have hsubY : ∀ s : L.Term (Y : Set ℕ),
        ((s.relabel Subtype.val).varFinset : Set ℕ) ⊆ (Y₀ : Set ℕ) ∪ (Y₁ : Set ℕ) := fun s ↦ by
      simpa only [Y, Finset.coe_union] using varFinset_relabel_subtype_val_subset s
    exact varFinset_subst_pairSubst_subset (hsubY q.1) (hsubY q.2) δ hnγ
  rcases helim Y₀ Y₁ Γ_Δ hdisj hΓΔ_var with ⟨Λ, hΛvar, hΓΔΛ, hΛent⟩
  have hΛ_lift : ∀ π : Λ, ∃ π' : L.Term (Y₀ : Set ℕ), π'.relabel Subtype.val = π.val :=
    fun π ↦ Term.exists_relabel_subtype_val_of_varFinset_subset (hΛvar π.val π.property)
  choose liftFn hliftFn using hΛ_lift
  let Λ₀ : Finset (L.Term (Y₀ : Set ℕ)) := Λ.attach.image liftFn
  have hΛ₀_img : Term.relabel Subtype.val '' (Λ₀ : Set (L.Term (Y₀ : Set ℕ))) =
      (Λ : Set (L.Term ℕ)) := by
    ext π; constructor
    · rintro ⟨π', hπ', rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hπ') with ⟨⟨χ, hχ⟩, _, rfl⟩
      rw [hliftFn ⟨χ, hχ⟩]; exact hχ
    · intro hπ
      refine ⟨liftFn ⟨π, hπ⟩, Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨π, hπ⟩, Finset.mem_attach _ _, rfl⟩), hliftFn ⟨π, hπ⟩⟩
  have hΘ₀_fin : (applyEqTransTerm τ (Λ₀ : Set (L.Term (Y₀ : Set ℕ)))).Finite :=
    applyEqTransTerm_finite hτ Λ₀.finite_toSet
  let Θ₀ : Finset (L.Term (Y₀ : Set ℕ) × L.Term (Y₀ : Set ℕ)) := hΘ₀_fin.toFinset
  have hΘ₀_coe : (Θ₀ : Set (L.Term (Y₀ : Set ℕ) × L.Term (Y₀ : Set ℕ))) =
      applyEqTransTerm τ (Λ₀ : Set (L.Term (Y₀ : Set ℕ))) := hΘ₀_fin.coe_toFinset
  have hΘ₀_img : relabelEq Subtype.val ''
      (Θ₀ : Set (L.Term (Y₀ : Set ℕ) × L.Term (Y₀ : Set ℕ))) =
      applyEqTransSet τ (Λ : Set (L.Term ℕ)) := by
    rw [hΘ₀_coe, relabelEq_image_applyEqTransTerm, applyEqTransTerm_nat_eq, hΛ₀_img]
  let hinc : (Y₀ : Set ℕ) ⊆ (Y : Set ℕ) :=
    Finset.coe_subset.mpr Finset.subset_union_left
  let j₀ : L.Term (Y₀ : Set ℕ) →[L] L.Term (Y : Set ℕ) :=
    Term.relabelHom (Set.inclusion hinc)
  have hcomp_q : qA.comp j₀ = B.subtype.toHom.comp qB := by
    refine Term.hom_ext fun y ↦ ?_
    exact hagree y
  have hker_eq : Congruence.ker qB = eqConseqCongruence K (Y₀ : Set ℕ) (Θ₀ : Set _) := by
    refine Congruence.ext fun t₁ t₂ ↦ ⟨fun hkerB ↦ ?_, fun heqc ↦ ?_⟩
    · have hqB12 : qB t₁ = qB t₂ := hkerB
      have hqA12 : qA (j₀ t₁) = qA (j₀ t₂) := by
        have h1 : qA (j₀ t₁) = B.subtype.toHom (qB t₁) :=
          congrArg (fun f : L.Term (Y₀ : Set ℕ) →[L] A ↦ f t₁) hcomp_q
        have h2 : qA (j₀ t₂) = B.subtype.toHom (qB t₂) :=
          congrArg (fun f : L.Term (Y₀ : Set ℕ) →[L] A ↦ f t₂) hcomp_q
        rw [h1, h2, hqB12]
      have hΘrel : eqConseqCongruence K (Y : Set ℕ) (Θ : Set _) (j₀ t₁) (j₀ t₂) := by
        rw [← hΘker]; exact hqA12
      have hEqΘ : EqConseq K (Θ_ℕ : Set (L.Term ℕ × L.Term ℕ))
          (t₁.relabel Subtype.val, t₂.relabel Subtype.val) := by
        have hΘrel' := (eqConseqCongruence_rel K (Y : Set ℕ) (Θ : Set _)).mp hΘrel
        have hj1 : (j₀ t₁).relabel Subtype.val = t₁.relabel Subtype.val := by
          rw [Term.relabelHom_apply, Term.relabel_relabel]; rfl
        have hj2 : (j₀ t₂).relabel Subtype.val = t₂.relabel Subtype.val := by
          rw [Term.relabelHom_apply, Term.relabel_relabel]; rfl
        have hΘℕ_eq : (Θ_ℕ : Set (L.Term ℕ × L.Term ℕ)) =
            relabelEq Subtype.val ''
              (Θ : Set (L.Term (Y : Set ℕ) × L.Term (Y : Set ℕ))) := Finset.coe_image
        rwa [hj1, hj2, ← hΘℕ_eq] at hΘrel'
      have hEntΓΔ : S.EntailsSet (Γ_Δ : Set (L.Term ℕ))
          (applyFormTrans Δ (t₁.relabel Subtype.val) (t₂.relabel Subtype.val)) := by
        rw [hΓΔ_coe]; exact (hpair.alg2 (Θ_ℕ : Set _) _).mp hEqΘ
      have hEntΛ : S.EntailsSet (Λ : Set (L.Term ℕ))
          (applyFormTrans Δ (t₁.relabel Subtype.val) (t₂.relabel Subtype.val)) := by
        intro ψ hψ
        rcases mem_applyFormTrans_iff.mp hψ with ⟨δ, _, rfl⟩
        have hψvar : ((δ.subst (pairSubst (t₁.relabel Subtype.val)
            (t₂.relabel Subtype.val))).varFinset : Set ℕ) ⊆ (Y₀ : Set ℕ) :=
          varFinset_subst_pairSubst_subset (varFinset_relabel_subtype_val_subset t₁)
            (varFinset_relabel_subtype_val_subset t₂) δ
        exact hΛent _ hψvar (hEntΓΔ _ hψ)
      have hEntΛτ : S.EntailsSet (applyFormTransSet Δ (applyEqTransSet τ (Λ : Set (L.Term ℕ))))
          (applyFormTrans Δ (t₁.relabel Subtype.val) (t₂.relabel Subtype.val)) := by
        refine SententialLogic.EntailsSet.trans (fun π hπ ↦ ?_) hEntΛ
        have hsub_π : applyFormTransSet Δ (applyEqTrans τ π) ⊆
            applyFormTransSet Δ (applyEqTransSet τ (Λ : Set (L.Term ℕ))) :=
          applyFormTransSet_mono_right Δ fun _ hq ↦ mem_applyEqTransSet_iff.mpr ⟨π, hπ, hq⟩
        exact S.mono ((hpair.alg3 π).2 π (Set.mem_singleton π)) hsub_π
      rw [eqConseqCongruence_rel, hΘ₀_img]
      exact (hpair.alg2 (applyEqTransSet τ (Λ : Set (L.Term ℕ))) _).mpr hEntΛτ
    · let vA : ℕ → A := fun n ↦ if hn : n ∈ Y then gA ⟨n, hn⟩ else B.subtype (qB t₁)
      have hvA_term : ∀ t : L.Term (Y : Set ℕ),
          (t.relabel Subtype.val).realize vA = qA t := by
        intro t; rw [Term.realize_relabel]
        have hcomp : vA ∘ Subtype.val = gA := funext fun y ↦ by
          have hy : y.val ∈ Y := Finset.mem_coe.mp y.property
          simp [vA, hy]
        rw [hcomp]; rfl
      have hvA_Θ : ∀ p ∈ (Θ_ℕ : Set (L.Term ℕ × L.Term ℕ)),
          p.1.realize vA = p.2.realize vA := by
        intro p hp
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨r, hr, rfl⟩
        rw [relabelEq_fst, relabelEq_snd, hvA_term r.1, hvA_term r.2]
        have hker_r : Congruence.ker qA r.1 r.2 := by
          rw [hΘker]
          exact (eqConseqCongruence_rel _ _ _).mpr (EqConseq.id ⟨r, Finset.mem_coe.mpr hr, rfl⟩)
        exact hker_r
      have hvA_ΓΔ : ∀ q ∈ applyEqTransSet τ (Γ_Δ : Set (L.Term ℕ)),
          q.1.realize vA = q.2.realize vA := by
        rw [hΓΔ_coe]
        intro q hq
        rcases mem_applyEqTransSet_iff.mp hq with ⟨χ, hχ, hqχ⟩
        rcases mem_applyFormTransSet_iff.mp hχ with ⟨p, hp, hχp⟩
        exact (eqConseq_iff.mp ((hpair.alg4 p).1 q (mem_applyEqTransSet_iff.mpr
          ⟨χ, hχp, hqχ⟩))) A hA vA fun r hr ↦ by rw [Set.mem_singleton_iff.mp hr]; exact hvA_Θ p hp
      have hEqΛ : EqConseqSet K (applyEqTransSet τ (Γ_Δ : Set (L.Term ℕ)))
          (applyEqTransSet τ (Λ : Set (L.Term ℕ))) :=
        hpair.hasAlgSemantics.entailsSet_iff.mp hΓΔΛ
      have hvA_Θ₀ : ∀ p ∈ relabelEq Subtype.val ''
          (Θ₀ : Set (L.Term (Y₀ : Set ℕ) × L.Term (Y₀ : Set ℕ))),
          p.1.realize vA = p.2.realize vA := by
        rw [hΘ₀_img]; exact fun q hq ↦ hEqΛ q hq A hA vA hvA_ΓΔ
      have hreal_eq := (eqConseqCongruence_rel _ _ _).mp heqc A hA vA hvA_Θ₀
      have ht_val : ∀ t : L.Term (Y₀ : Set ℕ),
          (t.relabel Subtype.val).realize vA = B.subtype (qB t) := by
        intro t
        have hj : t.relabel Subtype.val = (j₀ t).relabel Subtype.val := by
          rw [Term.relabelHom_apply, Term.relabel_relabel]; rfl
        rw [hj, hvA_term (j₀ t)]
        exact congrArg (fun f : L.Term (Y₀ : Set ℕ) →[L] A ↦ f t) hcomp_q
      rw [ht_val t₁, ht_val t₂] at hreal_eq
      exact B.subtype.injective hreal_eq
  refine ⟨Y₀, Θ₀, ⟨?_⟩⟩
  have hiso := (Congruence.quotientKerEquivOfSurjective qB hqB_surj).symm
  rwa [← hker_eq]

end TermAndPresentation

/-! ### 3. The Kowalski–Metcalfe Bridge Theorem (`RUI ↔ Coherent ∧ Maehara`) -/

section BridgeCoherence

variable {L : Language.{u, v}}

namespace SententialLogic.IsFinitary

/-- For a finitary sentential logic `S`, right deductive uniform interpolation implies finitary
Maehara interpolation. -/
theorem hasFinitaryMaeharaInterpolation_of_hasRightDeductiveUniformInterpolation
    {S : SententialLogic L} (hfin : S.IsFinitary)
    (hRUI : HasRightDeductiveUniformInterpolation S) : HasFinitaryMaeharaInterpolation S := by
  classical
  intro X₁ X₂ Γ Ψ φ hΓ hΨ hφ hent
  rcases hfin hent with ⟨Δ, hΔsub, hΔφ⟩
  let Γ₀ : Finset (L.Term ℕ) := Δ.filter (· ∈ Γ)
  let Ψ₀ : Finset (L.Term ℕ) := Δ.filter (· ∈ Ψ)
  have hΔ_part : (Δ : Set (L.Term ℕ)) ⊆ (Γ₀ : Set (L.Term ℕ)) ∪ (Ψ₀ : Set (L.Term ℕ)) := by
    intro χ hχ
    rcases hΔsub (Finset.mem_coe.mp hχ) with hχΓ | hχΨ
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hχ, hχΓ⟩))
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hχ, hχΨ⟩))
  have hΓ₀Ψ₀ : S.entails ((Γ₀ : Set (L.Term ℕ)) ∪ (Ψ₀ : Set (L.Term ℕ))) φ :=
    S.mono hΔφ hΔ_part
  let P : Finset ℕ := (Γ₀.biUnion Term.varFinset).filter (· ∉ X₂)
  rcases hRUI.elimFinset Γ₀ P with ⟨Λ, hΛvar, hΓ₀Λ, hΛent⟩
  have hΛX₁₂ : ∀ π ∈ (Λ : Set (L.Term ℕ)), (π.varFinset : Set ℕ) ⊆ X₁ ∩ X₂ := by
    intro π hπ n hn
    rcases hΛvar π hπ hn with ⟨hnΓ₀, hnP⟩
    rcases Finset.mem_biUnion.mp hnΓ₀ with ⟨γ, hγ, hnγ⟩
    have hγΓ : γ ∈ Γ := (Finset.mem_filter.mp hγ).2
    refine ⟨hΓ γ hγΓ hnγ, ?_⟩
    by_contra hnX₂
    exact hnP (Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨γ, hγ, hnγ⟩, hnX₂⟩))
  have hΓΛ : S.EntailsSet Γ (Λ : Set (L.Term ℕ)) :=
    hΓ₀Λ.mono_left fun γ hγ ↦ (Finset.mem_filter.mp hγ).2
  have hΨ₀P : ∀ σ ∈ (Ψ₀ : Set (L.Term ℕ)), ∀ p ∈ P, p ∉ σ.varFinset := by
    intro σ hσ p hp hpσ
    have hσΨ : σ ∈ Ψ := (Finset.mem_filter.mp hσ).2
    exact (Finset.mem_filter.mp hp).2 (hΨ σ hσΨ hpσ)
  have hφP : ∀ p ∈ P, p ∉ φ.varFinset := fun p hp hpφ ↦
    (Finset.mem_filter.mp hp).2 (hφ hpφ)
  have hΛΨ₀ : S.entails ((Λ : Set (L.Term ℕ)) ∪ (Ψ₀ : Set (L.Term ℕ))) φ :=
    hΛent (Ψ₀ : Set (L.Term ℕ)) φ hΨ₀P hφP hΓ₀Ψ₀
  have hΛΨ : S.entails ((Λ : Set (L.Term ℕ)) ∪ Ψ) φ :=
    S.mono hΛΨ₀ (Set.union_subset_union_right _ fun σ hσ ↦ (Finset.mem_filter.mp hσ).2)
  exact ⟨(Λ : Set (L.Term ℕ)), Λ.finite_toSet, hΛX₁₂, hΓΛ, hΛΨ⟩

/-- For a finitary sentential logic `S`, right deductive uniform interpolation implies Maehara
interpolation. -/
theorem hasMaeharaInterpolation_of_hasRightDeductiveUniformInterpolation
    {S : SententialLogic L} (hfin : S.IsFinitary)
    (hRUI : HasRightDeductiveUniformInterpolation S) : HasMaeharaInterpolation S :=
  (hfin.hasFinitaryMaeharaInterpolation_of_hasRightDeductiveUniformInterpolation
    hRUI).hasMaeharaInterpolation

end SententialLogic.IsFinitary

namespace HasAlgebraizingPair

/-- **Right deductive uniform interpolation implies coherence (`RUI → IsCoherentVariety`)**:
if `S` has an algebraizing pair `(τ, Δ)` with `τ, Δ` finite over `K` (over an algebraic language
`L`) and `S` has right deductive uniform interpolation, then `K` is a coherent variety. -/
theorem isCoherentVariety_of_hasRightDeductiveUniformInterpolation
    [L.IsAlgebraic] {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hτ : τ.Finite) (hΔ : Δ.Finite) (hpair : HasAlgebraizingPair S K τ Δ)
    (hRUI : HasRightDeductiveUniformInterpolation S) : IsCoherentVariety K := by
  refine isCoherentVariety_of_elim hτ hΔ hpair fun Y₀ Y₁ Γ_Δ hdisj hΓ_var ↦ ?_
  rcases hRUI.elimFinset Γ_Δ Y₁ with ⟨Λ, hΛvar, hΓΛ, hΛent⟩
  refine ⟨Λ, fun π hπ n hn ↦ ?_, hΓΛ, fun φ hφ hEnt ↦ ?_⟩
  · rcases hΛvar π hπ hn with ⟨hnΓ, hnY₁⟩
    rcases hΓ_var hnΓ with hnY₀ | hnY₁'
    · exact hnY₀
    · exact False.elim (hnY₁ hnY₁')
  · have hφY₁ : ∀ p ∈ Y₁, p ∉ φ.varFinset := fun p hp hpφ ↦
      Finset.disjoint_left.mp hdisj (hφ hpφ) hp
    simpa only [Set.union_empty] using hΛent ∅ φ (fun _ hmem ↦ False.elim hmem) hφY₁
      (by simpa only [Set.union_empty] using hEnt)

/-- **Coherence and Maehara interpolation imply right deductive uniform interpolation
(`IsCoherentVariety ∧ Maehara → RUI`)**: if `S` has an algebraizing pair `(τ, Δ)` with `τ, Δ`
finite over `K : Set (Bundled.{max u w} L.Structure)` closed under `equivAlgSemantics`, and
`K` is coherent while `S` has Maehara interpolation, then `S` has right deductive uniform
interpolation. -/
theorem
    hasRightDeductiveUniformInterpolation_of_isCoherentVariety_of_hasMaeharaInterpolation
    {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hτ : τ.Finite) (hΔ : Δ.Finite) (hpair : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, max u w, max u w} K ⊆ K)
    (hcoh : IsCoherentVariety K) (hmae : HasMaeharaInterpolation S) :
    HasRightDeductiveUniformInterpolation S := by
  classical
  intro Γ p
  let Y₁ : Finset ℕ := Γ.biUnion Term.varFinset
  let Y₀ : Finset ℕ := Y₁.erase p
  have hY₀_eq : (Y₀ : Set ℕ) = (Y₁ : Set ℕ) \ {p} := by
    ext n; simp [Y₀]
  have hΓ_lift : ∀ γ : Γ, ∃ γ' : L.Term (Y₁ : Set ℕ), γ'.relabel Subtype.val = γ.val :=
    fun γ ↦ Term.exists_relabel_subtype_val_of_varFinset_subset fun n hn ↦
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨γ.val, γ.property, hn⟩)
  choose γLift hγLift using hΓ_lift
  let Γ' : Finset (L.Term (Y₁ : Set ℕ)) := Γ.attach.image γLift
  have hΓ'_img : Term.relabel Subtype.val '' (Γ' : Set (L.Term (Y₁ : Set ℕ))) =
      (Γ : Set (L.Term ℕ)) := by
    ext γ; constructor
    · rintro ⟨γ', hγ', rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hγ') with ⟨⟨g, hg⟩, _, rfl⟩
      rw [hγLift ⟨g, hg⟩]; exact hg
    · intro hγ
      refine ⟨γLift ⟨γ, hγ⟩, Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩), hγLift ⟨γ, hγ⟩⟩
  have hΘ_fin : (applyEqTransTerm τ (Γ' : Set (L.Term (Y₁ : Set ℕ)))).Finite :=
    applyEqTransTerm_finite hτ Γ'.finite_toSet
  let Θ : Finset (L.Term (Y₁ : Set ℕ) × L.Term (Y₁ : Set ℕ)) := hΘ_fin.toFinset
  have hΘ_coe : (Θ : Set (L.Term (Y₁ : Set ℕ) × L.Term (Y₁ : Set ℕ))) =
      applyEqTransTerm τ (Γ' : Set (L.Term (Y₁ : Set ℕ))) := hΘ_fin.coe_toFinset
  let θ := eqConseqCongruence K (Y₁ : Set ℕ) (Θ : Set _)
  let A : Bundled.{max u w} L.Structure := Bundled.of (c := L.Structure) (ULift.{w} θ.Quotient)
  have hA_mem : A ∈ K := eqConseqCongruence_ulift_mem hsub (Y₁ : Set ℕ) (Θ : Set _)
  have hfpA : IsFinitelyPresentedIn K A :=
    (IsFinitelyPresentedIn.ulift_iff K θ.Quotient).mpr
      (eqConseqCongruence_quotient_isFinitelyPresentedIn K Y₁ Θ)
  let hinc : (Y₀ : Set ℕ) ⊆ (Y₁ : Set ℕ) := Finset.coe_subset.mpr (Finset.erase_subset p Y₁)
  let j : L.Term (Y₀ : Set ℕ) →[L] L.Term (Y₁ : Set ℕ) := Term.relabelHom (Set.inclusion hinc)
  let mkGen : ↥(Y₀ : Set ℕ) → A := fun y ↦ ULift.up (θ.quotMk (Term.var ⟨y.val, hinc y.property⟩))
  let s₀ : Finset A := Y₀.attach.image fun y ↦ mkGen ⟨y.val, Finset.mem_coe.mpr y.property⟩
  let B : L.Substructure A := Substructure.closure L (s₀ : Set A)
  have hfgB : IsFinitelyGenerated L B :=
    (Substructure.isGeneratedByCardLe_closure_finset (L := L) (s := s₀) le_rfl).isFinitelyGenerated
  have hfpB : IsFinitelyPresentedIn K B := hcoh A hA_mem hfpA B hfgB
  let fA : L.Term (Y₀ : Set ℕ) →[L] A := Term.evalHom mkGen
  have hfA_eq : ∀ t : L.Term (Y₀ : Set ℕ), fA t = ULift.up (θ.quotMk (j t)) := by
    intro t
    have hhom : fA = ((Equiv.ulift L θ.Quotient).symm.toHom.comp θ.quotMk).comp j :=
      Term.hom_ext fun _ ↦ rfl
    exact congrArg (fun f : L.Term (Y₀ : Set ℕ) →[L] A ↦ f t) hhom
  have hs₀_eq : (s₀ : Set A) = Set.range mkGen := by
    ext a; simp only [s₀, Finset.coe_image, Finset.coe_attach, Set.mem_image,
      Set.mem_univ, true_and, Set.mem_range, Subtype.exists]
    exact ⟨fun ⟨n, hn, hna⟩ ↦ ⟨n, Finset.mem_coe.mpr hn, hna⟩,
      fun ⟨n, hn, hna⟩ ↦ ⟨n, Finset.mem_coe.mp hn, hna⟩⟩
  have hfA_memB : ∀ t : L.Term (Y₀ : Set ℕ), fA t ∈ B := by
    intro t
    have hmem_range : fA t ∈ fA.range := fA.mem_range_self t
    rw [Term.range_evalHom, ← hs₀_eq] at hmem_range
    exact hmem_range
  let qB : L.Term (Y₀ : Set ℕ) →[L] B :=
    { toFun := fun t ↦ ⟨fA t, hfA_memB t⟩
      map_fun' := fun {_} f xs ↦ Subtype.ext (fA.map_fun f xs)
      map_rel' := fun {_} _ _ h ↦ False.elim h }
  have hqB_surj : Function.Surjective qB := by
    rintro ⟨b, hb⟩
    have hb_range : b ∈ fA.range := by
      rw [Term.range_evalHom, ← hs₀_eq]
      exact hb
    rcases hb_range with ⟨t, rfl⟩
    exact ⟨t, Subtype.ext rfl⟩
  obtain ⟨Ξ₀, hΞ₀⟩ := hfpB.exists_finset_ker_eq_eqConseqCongruence qB hqB_surj
  have hcomap_eq : Congruence.comap j θ = eqConseqCongruence K (Y₀ : Set ℕ) (Ξ₀ : Set _) := by
    rw [← hΞ₀]
    ext t₁ t₂
    change θ (j t₁) (j t₂) ↔ qB t₁ = qB t₂
    rw [Subtype.ext_iff]
    change θ (j t₁) (j t₂) ↔ fA t₁ = fA t₂
    rw [hfA_eq t₁, hfA_eq t₂, ULift.up.injEq, θ.quotMk_eq_iff]
  let Ξ_ℕ : Finset (L.Term ℕ × L.Term ℕ) := Ξ₀.image (relabelEq Subtype.val)
  have hΛ_fin : (applyFormTransSet Δ (Ξ_ℕ : Set (L.Term ℕ × L.Term ℕ))).Finite :=
    applyFormTransSet_finite hΔ Ξ_ℕ.finite_toSet
  let Λ : Finset (L.Term ℕ) := hΛ_fin.toFinset
  have hΛ_coe : (Λ : Set (L.Term ℕ)) =
      applyFormTransSet Δ (Ξ_ℕ : Set (L.Term ℕ × L.Term ℕ)) := hΛ_fin.coe_toFinset
  have hΞℕ_coe : (Ξ_ℕ : Set (L.Term ℕ × L.Term ℕ)) =
      relabelEq Subtype.val '' (Ξ₀ : Set (L.Term (Y₀ : Set ℕ) × L.Term (Y₀ : Set ℕ))) := by
    ext; simp [Ξ_ℕ]
  have hΛ_var : ∀ π ∈ Λ, (π.varFinset : Set ℕ) ⊆ (Γ.biUnion Term.varFinset : Set ℕ) \ {p} := by
    intro π hπ
    have hπ' : π ∈ applyFormTransSet Δ (Ξ_ℕ : Set (L.Term ℕ × L.Term ℕ)) :=
      hΛ_coe ▸ Finset.mem_coe.mpr hπ
    rcases mem_applyFormTransSet_iff.mp hπ' with ⟨e, he, hπe⟩
    rcases mem_applyFormTrans_iff.mp hπe with ⟨δ, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨q, _, rfl⟩
    have hsubY₀ : ((δ.subst (pairSubst (q.1.relabel Subtype.val)
        (q.2.relabel Subtype.val))).varFinset : Set ℕ) ⊆ (Y₀ : Set ℕ) :=
      varFinset_subst_pairSubst_subset (varFinset_relabel_subtype_val_subset q.1)
        (varFinset_relabel_subtype_val_subset q.2) δ
    exact hsubY₀.trans hY₀_eq.subset
  have hΓΛ : S.EntailsSet (Γ : Set (L.Term ℕ)) Λ := by
    intro π hπ
    have hπ' : π ∈ applyFormTransSet Δ (Ξ_ℕ : Set (L.Term ℕ × L.Term ℕ)) :=
      hΛ_coe ▸ Finset.mem_coe.mpr hπ
    rcases mem_applyFormTransSet_iff.mp hπ' with ⟨e, he, hπe⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨q, hq, rfl⟩
    have hqΞ₀ : eqConseqCongruence K (Y₀ : Set ℕ) (Ξ₀ : Set _) q.1 q.2 :=
      (eqConseqCongruence_rel _ _ _).mpr (EqConseq.id ⟨q, Finset.mem_coe.mpr hq, rfl⟩)
    have hqθ : θ (j q.1) (j q.2) := by
      change (Congruence.comap j θ) q.1 q.2
      rw [hcomap_eq]; exact hqΞ₀
    have hqφ : phiCong S Δ hpair.isCongruenceFormulas
        (DeductiveFilter.termFilter S (Y₁ : Set ℕ) (Γ' : Set _)) (j q.1) (j q.2) := by
      have hid := hpair.phiCong_termFilter_eq_eqConseqCongruence (Y₁ : Set ℕ) (Γ' : Set _)
      change phiCong S Δ hpair.isCongruenceFormulas _ (j q.1) (j q.2)
      rw [hid, ← hΘ_coe]; exact hqθ
    have hEnt := (phiCong_termFilter_rel hpair.isCongruenceFormulas (Γ' : Set _)
      (j q.1) (j q.2)).mp hqφ
    have hj1 : (j q.1).relabel Subtype.val = q.1.relabel Subtype.val := by
      rw [Term.relabelHom_apply, Term.relabel_relabel]; rfl
    have hj2 : (j q.2).relabel Subtype.val = q.2.relabel Subtype.val := by
      rw [Term.relabelHom_apply, Term.relabel_relabel]; rfl
    rw [hΓ'_img, hj1, hj2] at hEnt
    exact hEnt π hπe
  refine ⟨Λ, hΛ_var, hΓΛ, fun Ψ φ hΨp hφp hent ↦ ?_⟩
  let X₁ : Set ℕ := (Y₁ : Set ℕ)
  let X₂ : Set ℕ := {n : ℕ | n ≠ p}
  have hΓX₁ : ∀ γ ∈ (Γ : Set (L.Term ℕ)), (γ.varFinset : Set ℕ) ⊆ X₁ := fun γ hγ n hn ↦
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨γ, hγ, hn⟩)
  have hΨX₂ : ∀ σ ∈ Ψ, (σ.varFinset : Set ℕ) ⊆ X₂ := fun σ hσ n hn hnp ↦
    hΨp σ hσ (hnp ▸ hn)
  have hφX₂ : (φ.varFinset : Set ℕ) ⊆ X₂ := fun n hn hnp ↦ hφp (hnp ▸ hn)
  rcases hmae X₁ X₂ (Γ : Set (L.Term ℕ)) Ψ φ hΓX₁ hΨX₂ hφX₂ hent with
    ⟨I, hIvar, hΓI, hIΨφ⟩
  have hΛI : S.EntailsSet (Λ : Set (L.Term ℕ)) I := by
    intro ι hι
    have hιY₀ : (ι.varFinset : Set ℕ) ⊆ (Y₀ : Set ℕ) := by
      rw [hY₀_eq]; exact hIvar ι hι
    obtain ⟨ι', hι'⟩ := Term.exists_relabel_subtype_val_of_varFinset_subset hιY₀
    have hEq_τ : EqConseqSet K (applyEqTransSet τ (Γ : Set (L.Term ℕ))) (applyEqTrans τ ι) :=
      fun e he ↦ (hpair.alg1 (Γ : Set (L.Term ℕ)) ι).mp (hΓI ι hι) e he
    have hΘ_img : relabelEq Subtype.val ''
        (Θ : Set (L.Term (Y₁ : Set ℕ) × L.Term (Y₁ : Set ℕ))) =
        applyEqTransSet τ (Γ : Set (L.Term ℕ)) := by
      rw [hΘ_coe, relabelEq_image_applyEqTransTerm, applyEqTransTerm_nat_eq, hΓ'_img]
    have hEq_Ξ₀ : EqConseqSet K (Ξ_ℕ : Set (L.Term ℕ × L.Term ℕ)) (applyEqTrans τ ι) := by
      rintro _ ⟨e, he, rfl⟩
      let s₁ : L.Term (Y₀ : Set ℕ) := e.1.subst (fun _ ↦ ι')
      let s₂ : L.Term (Y₀ : Set ℕ) := e.2.subst (fun _ ↦ ι')
      have hs₁_rel : s₁.relabel Subtype.val = (substEq1 e ι).1 := by
        rw [substEq1_fst, Term.relabel_subst]; congr 1; funext _; exact hι'
      have hs₂_rel : s₂.relabel Subtype.val = (substEq1 e ι).2 := by
        rw [substEq1_snd, Term.relabel_subst]; congr 1; funext _; exact hι'
      have hsθ : θ (j s₁) (j s₂) := by
        rw [eqConseqCongruence_rel, hΘ_img]
        have hj1 : (j s₁).relabel Subtype.val = s₁.relabel Subtype.val := by
          rw [Term.relabelHom_apply, Term.relabel_relabel]; rfl
        have hj2 : (j s₂).relabel Subtype.val = s₂.relabel Subtype.val := by
          rw [Term.relabelHom_apply, Term.relabel_relabel]; rfl
        rw [hj1, hj2, hs₁_rel, hs₂_rel]
        exact hEq_τ (substEq1 e ι) (mem_applyEqTrans_iff.mpr ⟨e, he, rfl⟩)
      have hsΞ₀ : eqConseqCongruence K (Y₀ : Set ℕ) (Ξ₀ : Set _) s₁ s₂ := by
        rw [← hcomap_eq]; exact hsθ
      have hEq := (eqConseqCongruence_rel _ _ _).mp hsΞ₀
      rwa [← hΞℕ_coe, hs₁_rel, hs₂_rel] at hEq
    have hEnt_Δτ : S.EntailsSet (Λ : Set (L.Term ℕ))
        (applyFormTransSet Δ (applyEqTrans τ ι)) := by
      rw [hΛ_coe]; exact (hpair.alg2_set (Ξ_ℕ : Set _) (applyEqTrans τ ι)).mp hEq_Ξ₀
    exact S.cut ((hpair.alg3 ι).2 ι (Set.mem_singleton ι)) hEnt_Δτ
  refine S.cut hIΨφ ?_
  rintro χ (hχI | hχΨ)
  · exact S.mono (hΛI χ hχI) Set.subset_union_left
  · exact S.id (Or.inr hχΨ)

/-- Zero-universe specialization of
`hasRightDeductiveUniformInterpolation_of_isCoherentVariety_of_hasMaeharaInterpolation`. -/
theorem
    hasRightDeductiveUniformInterpolation_of_isCoherentVariety_of_hasMaeharaInterpolation_zero
    {L₀ : Language.{0, v}} {S : SententialLogic L₀}
    {K : Set (Bundled.{w} L₀.Structure)}
    {τ : Set (L₀.Term (Fin 1) × L₀.Term (Fin 1))} {Δ : Set (L₀.Term (Fin 2))}
    (hτ : τ.Finite) (hΔ : Δ.Finite) (hpair : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{0, v, w, w} K ⊆ K)
    (hcoh : IsCoherentVariety K) (hmae : HasMaeharaInterpolation S) :
    HasRightDeductiveUniformInterpolation S :=
  hpair.hasRightDeductiveUniformInterpolation_of_isCoherentVariety_of_hasMaeharaInterpolation
    hτ hΔ hsub hcoh hmae

/-- **Kowalski–Metcalfe Bridge Theorem (`RUI ↔ IsCoherentVariety ∧ Maehara`)**: for a finitary
sentential logic `S` with a finite algebraizing pair `(τ, Δ)` over `K` closed under
`equivAlgSemantics`, `S` has right deductive uniform interpolation if and only if `K` is a coherent
variety and `S` has Maehara interpolation. -/
theorem hasRightDeductiveUniformInterpolation_iff [L.IsAlgebraic]
    {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hfin : S.IsFinitary) (hτ : τ.Finite) (hΔ : Δ.Finite)
    (hpair : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{u, v, max u w, max u w} K ⊆ K) :
    HasRightDeductiveUniformInterpolation S ↔ IsCoherentVariety K ∧ HasMaeharaInterpolation S :=
  ⟨fun hRUI ↦ ⟨hpair.isCoherentVariety_of_hasRightDeductiveUniformInterpolation hτ hΔ hRUI,
      hfin.hasMaeharaInterpolation_of_hasRightDeductiveUniformInterpolation hRUI⟩,
   fun ⟨hcoh, hmae⟩ ↦
      hpair.hasRightDeductiveUniformInterpolation_of_isCoherentVariety_of_hasMaeharaInterpolation
        hτ hΔ hsub hcoh hmae⟩

/-- Zero-universe specialization of
`HasAlgebraizingPair.hasRightDeductiveUniformInterpolation_iff`. -/
theorem hasRightDeductiveUniformInterpolation_iff_zero
    {L₀ : Language.{0, v}} [L₀.IsAlgebraic] {S : SententialLogic L₀}
    {K : Set (Bundled.{w} L₀.Structure)}
    {τ : Set (L₀.Term (Fin 1) × L₀.Term (Fin 1))} {Δ : Set (L₀.Term (Fin 2))}
    (hfin : S.IsFinitary) (hτ : τ.Finite) (hΔ : Δ.Finite)
    (hpair : HasAlgebraizingPair S K τ Δ)
    (hsub : _root_.FirstOrder.Language.equivAlgSemantics.{0, v, w, w} K ⊆ K) :
    HasRightDeductiveUniformInterpolation S ↔ IsCoherentVariety K ∧ HasMaeharaInterpolation S :=
  hpair.hasRightDeductiveUniformInterpolation_iff hfin hτ hΔ hsub

end HasAlgebraizingPair

/-- **Kowalski–Metcalfe Bridge Theorem (`RUI ↔ IsCoherentVariety ∧ Maehara`)** stated directly for
a finitary, finitely algebraizable logic `S` and its equivalent algebraic semantics `K`. -/
theorem IsEquivAlgSemantics.hasRightDeductiveUniformInterpolation_iff [L.IsAlgebraic]
    {S : SententialLogic L} {K : Set (Bundled.{max u w} L.Structure)}
    (hK : IsEquivAlgSemantics S K) (hfin : S.IsFinitary)
    (hfa : IsFinitelyAlgebraizable.{u, v, w'} S) :
    HasRightDeductiveUniformInterpolation S ↔ IsCoherentVariety K ∧ HasMaeharaInterpolation S := by
  rcases hfa with ⟨_, τ, Δ, hτ, hΔ, hpair'⟩
  rcases hK.1 with ⟨_, _, hpairK⟩
  exact (hpair'.transfer hpairK).hasRightDeductiveUniformInterpolation_iff hfin hτ hΔ
    hK.equivAlgSemantics_subset

/-- Zero-universe specialization of
`IsEquivAlgSemantics.hasRightDeductiveUniformInterpolation_iff`. -/
theorem IsEquivAlgSemantics.hasRightDeductiveUniformInterpolation_iff_zero
    {L₀ : Language.{0, v}} [L₀.IsAlgebraic] {S : SententialLogic L₀}
    {K : Set (Bundled.{w} L₀.Structure)} (hK : IsEquivAlgSemantics S K) (hfin : S.IsFinitary)
    (hfa : IsFinitelyAlgebraizable.{0, v, w'} S) :
    HasRightDeductiveUniformInterpolation S ↔ IsCoherentVariety K ∧ HasMaeharaInterpolation S :=
  hK.hasRightDeductiveUniformInterpolation_iff hfin hfa

/-- **Kowalski–Metcalfe Bridge Theorem (`RUI ↔ IsCoherentVariety ∧ Maehara`)** stated directly for
a finitary logic `S` finitely algebraizable with respect to an equational variety `V`. -/
theorem IsEquationalVariety.hasRightDeductiveUniformInterpolation_iff [L.IsAlgebraic]
    {S : SententialLogic L} {V : Set (Bundled.{max u w} L.Structure)}
    (hV : IsEquationalVariety V) (hfin : S.IsFinitary)
    (hfa : IsFinitelyAlgebraizableWrt S V) :
    HasRightDeductiveUniformInterpolation S ↔ IsCoherentVariety V ∧ HasMaeharaInterpolation S := by
  rcases hfa with ⟨τ, Δ, hτ, hΔ, hpair⟩
  exact hpair.hasRightDeductiveUniformInterpolation_iff hfin hτ hΔ hV.equivAlgSemantics_subset

/-- Zero-universe specialization of
`IsEquationalVariety.hasRightDeductiveUniformInterpolation_iff`. -/
theorem IsEquationalVariety.hasRightDeductiveUniformInterpolation_iff_zero
    {L₀ : Language.{0, v}} [L₀.IsAlgebraic] {S : SententialLogic L₀}
    {V : Set (Bundled.{w} L₀.Structure)} (hV : IsEquationalVariety V) (hfin : S.IsFinitary)
    (hfa : IsFinitelyAlgebraizableWrt S V) :
    HasRightDeductiveUniformInterpolation S ↔ IsCoherentVariety V ∧ HasMaeharaInterpolation S :=
  hV.hasRightDeductiveUniformInterpolation_iff hfin hfa

end BridgeCoherence

/-! ### 4. Direct Coherence Obstruction for Single-Formula RUI -/

section CoherenceObstruction

variable {L : Language.{u, v}}

/-- **Direct coherence obstruction for single-formula RUI**: if `S` has conjunction and a finite
algebraizing pair `(τ, Δ)` over `K` (over an algebraic language `L`), then single-formula right
uniform interpolation implies `IsCoherentVariety K`. -/
theorem HasAlgebraizingPair.isCoherentVariety_of_hasSingleRightUniformInterpolation
    [L.IsAlgebraic] {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    {τ : Set (L.Term (Fin 1) × L.Term (Fin 1))} {Δ : Set (L.Term (Fin 2))}
    (hconj : HasConjunction S) (hτ : τ.Finite) (hΔ : Δ.Finite)
    (hpair : HasAlgebraizingPair S K τ Δ)
    (hSRUI : HasSingleRightUniformInterpolation S) : IsCoherentVariety K := by
  classical
  rcases hconj with ⟨conj, topTerm, htop, hconj_laws⟩
  refine isCoherentVariety_of_elim hτ hΔ hpair fun Y₀ Y₁ Γ_Δ hdisj hΓ_var ↦ ?_
  let φ₀ : L.Term ℕ := conjFinset conj topTerm Γ_Δ
  have hφ₀_var : (φ₀.varFinset : Set ℕ) ⊆ (Y₀ : Set ℕ) ∪ (Y₁ : Set ℕ) := by
    refine conjFinset_varFinset_subset conj topTerm Γ_Δ fun γ hγ n hn ↦ ?_
    exact hΓ_var (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨γ, hγ, hn⟩))
  rcases hSRUI.elimFinset_of_hasConjunction ⟨conj, topTerm, htop, hconj_laws⟩ Y₀ Y₁ hdisj
      φ₀ hφ₀_var with ⟨χ, hχvar, hφ₀χ, hχent⟩
  refine ⟨{χ}, ?_, ?_, fun φ hφ hEnt ↦ ?_⟩
  · simpa using hχvar
  · rw [Finset.coe_singleton, SententialLogic.entailsSet_singleton_right]
    exact S.cut hφ₀χ fun _ hmem ↦ by
      rw [Set.mem_singleton_iff.mp hmem]; exact entails_conjFinset htop hconj_laws Γ_Δ
  · rw [Finset.coe_singleton]
    have hφ₀φ : S.entails {φ₀} φ := S.cut hEnt (conjFinset_entailsSet hconj_laws Γ_Δ)
    exact hχent φ hφ hφ₀φ

/-- If the equivalent algebraic semantics `K` of a finitely algebraizable logic `S` with
conjunction is not coherent, then `S` fails single-formula right uniform interpolation. -/
theorem IsEquivAlgSemantics.not_hasSingleRightUniformInterpolation_of_not_isCoherentVariety
    [L.IsAlgebraic] {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    (hK : IsEquivAlgSemantics S K) (hfa : IsFinitelyAlgebraizable.{u, v, w'} S)
    (hconj : HasConjunction S) (hncoh : ¬ IsCoherentVariety K) :
    ¬ HasSingleRightUniformInterpolation S := by
  intro hSRUI
  rcases hfa with ⟨_, τ, Δ, hτ, hΔ, hpair'⟩
  rcases hK.1 with ⟨_, _, hpairK⟩
  exact hncoh ((hpair'.transfer hpairK).isCoherentVariety_of_hasSingleRightUniformInterpolation
    hconj hτ hΔ hSRUI)

/-- Zero-universe specialization of
`IsEquivAlgSemantics.not_hasSingleRightUniformInterpolation_of_not_isCoherentVariety`. -/
theorem IsEquivAlgSemantics.not_hasSingleRightUniformInterpolation_of_not_isCoherentVariety_zero
    {L₀ : Language.{0, v}} [L₀.IsAlgebraic] {S : SententialLogic L₀}
    {K : Set (Bundled.{w} L₀.Structure)} (hK : IsEquivAlgSemantics S K)
    (hfa : IsFinitelyAlgebraizable.{0, v, w'} S) (hconj : HasConjunction S)
    (hncoh : ¬ IsCoherentVariety K) : ¬ HasSingleRightUniformInterpolation S :=
  hK.not_hasSingleRightUniformInterpolation_of_not_isCoherentVariety hfa hconj hncoh

/-- If the equivalent algebraic semantics `K` of a finitely algebraizable logic `S` is not
coherent, then `S` fails right deductive uniform interpolation. -/
theorem IsEquivAlgSemantics.not_hasRightDeductiveUniformInterpolation_of_not_isCoherentVariety
    [L.IsAlgebraic] {S : SententialLogic L} {K : Set (Bundled.{w} L.Structure)}
    (hK : IsEquivAlgSemantics S K) (hfa : IsFinitelyAlgebraizable.{u, v, w'} S)
    (hncoh : ¬ IsCoherentVariety K) : ¬ HasRightDeductiveUniformInterpolation S := by
  intro hRUI
  rcases hfa with ⟨_, τ, Δ, hτ, hΔ, hpair'⟩
  rcases hK.1 with ⟨_, _, hpairK⟩
  exact hncoh ((hpair'.transfer hpairK).isCoherentVariety_of_hasRightDeductiveUniformInterpolation
    hτ hΔ hRUI)

/-- Zero-universe specialization of
`IsEquivAlgSemantics.not_hasRightDeductiveUniformInterpolation_of_not_isCoherentVariety`. -/
theorem IsEquivAlgSemantics.not_hasRightDeductiveUniformInterpolation_of_not_isCoherentVariety_zero
    {L₀ : Language.{0, v}} [L₀.IsAlgebraic] {S : SententialLogic L₀}
    {K : Set (Bundled.{w} L₀.Structure)} (hK : IsEquivAlgSemantics S K)
    (hfa : IsFinitelyAlgebraizable.{0, v, w'} S) (hncoh : ¬ IsCoherentVariety K) :
    ¬ HasRightDeductiveUniformInterpolation S :=
  hK.not_hasRightDeductiveUniformInterpolation_of_not_isCoherentVariety hfa hncoh

end CoherenceObstruction

end FirstOrder.Language
