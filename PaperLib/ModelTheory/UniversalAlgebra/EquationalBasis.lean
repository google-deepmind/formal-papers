module

public import PaperLib.ModelTheory.UniversalAlgebra.Variety

import TauCeti.ModelTheory.Term.Substitution

/-!
# Equational Derivability, Birkhoff Completeness, Equational Bases, and Product Absorption

Birkhoff's inductive equational calculus (`FirstOrder.Language.Derives`), Birkhoff's Equational
Completeness and Compactness Theorems over arbitrary first-order languages, individual equational
theories (`finEqTheory`), equational bases (`IsBasisFor`), finite and bounded-variable basability
(`IsFinitelyBasedTheory`, `IsFinitelyBased`, `IsBoundedVarBased`), compactness of finite bases, the
free-algebra identity `Id(F_K(ℕ)) = Id(K)`, product theory intersections, variety joins, product
absorption, isomorphism/`ULift` invariance, and nontrivial positive/negative witnesses.

## Main declarations

- `uliftLanguageStructure`, `Equiv.ulift`: universe-lifted `L`-structure and `ULift M ≃[L] M`.
- `Derives`, `Derives.sound`, `derivesCongruence`, `derives_iff_forall_modelsFinEquations`,
  `derives_fin_iff_forall_modelsFinEquations`, `derives_fin_iff_forall_modelsFinEquations_zero`,
  `Derives.exists_finset_subset`: equational calculus, completeness, and compactness.
- `finEqTheory`, `IsBasisFor`, `IsFinitelyBasedTheory`, `IsFinitelyBased`, `IsBoundedVarBased`,
  `IsFinitelyBasedTheory.isBoundedVarBased`, `finEqTheory_freeAlgebra_nat`,
  `exists_finset_isBasisFor_of_isFinitelyBased`, `isFinitelyBasedTheory_iff_exists_finset_union`:
  equational bases, finite basability, free-algebra theory, and finite-basis compactness.
- `finEqTheory_prod`, `finEqTheory_pi`, `classHSP_singleton_prod`,
  `finEqTheory_prod_eq_left_of_subset`, `isFinitelyBased_prod_iff_left_of_subset`,
  `isFinitelyBased_prod_iff_left_of_embedding`, `isFinitelyBased_prod_iff_left_of_surjective`,
  `Equiv.finEqTheory_eq`, `Equiv.isFinitelyBased_iff`, `finEqTheory_ulift`,
  `isFinitelyBased_ulift_iff`: product intersections, absorption, and invariance.
- `isBasisFor_commRingFinEquations`, `isFinitelyBasedTheory_commRingClass`,
  `not_isBasisFor_ringFinEquations_int`, `not_isBoundedVarBased_natArityCollapseTheory`,
  `not_isFinitelyBasedTheory_natArityCollapseTheory`: nontrivial positive and negative witnesses.

## References

* Manfred Droste, Zoltán Fülöp, *Free polynomial strong bimonoids*, arXiv:2511.00992 (2025)
  (source licensed under CC0 1.0).
-/

@[expose] public section

universe u v w w' u'

open FirstOrder
open CategoryTheory (Bundled)

namespace FirstOrder.Language

/-! ### Universe-Lifted Structures -/

section ULiftStructure

/-- Transport of an `L`-structure from `M : Type w` to `ULift.{w'} M` along `ULift.up` and
`ULift.down`. -/
instance uliftLanguageStructure {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    L.Structure (ULift.{w'} M) where
  funMap f x := ULift.up (Structure.funMap f (ULift.down ∘ x))
  RelMap r x := Structure.RelMap r (ULift.down ∘ x)

/-- Canonical `L`-isomorphism `ULift.{w'} M ≃[L] M` induced by `_root_.Equiv.ulift`. -/
def Equiv.ulift (L : Language.{u, v}) (M : Type w) [L.Structure M] : ULift.{w'} M ≃[L] M where
  toEquiv := _root_.Equiv.ulift
  map_fun' _ _ := rfl
  map_rel' _ _ := Iff.rfl

/-- Underlying equivalence of `Equiv.ulift L M`. -/
theorem Equiv.ulift_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    (Equiv.ulift L M : ULift.{w'} M ≃[L] M).toEquiv = _root_.Equiv.ulift := rfl

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Function symbols on `ULift M` act by lowering arguments, applying `funMap`, and lifting. -/
@[simp, grind =] theorem ulift_funMap {n : ℕ} (f : L.Functions n) (x : Fin n → ULift.{w'} M) :
    Structure.funMap f x = ULift.up (Structure.funMap f (ULift.down ∘ x)) := rfl

/-- Relation symbols on `ULift M` hold iff they hold on the lowered tuple in `M`. -/
@[simp, grind =] theorem ulift_relMap {n : ℕ} (r : L.Relations n) (x : Fin n → ULift.{w'} M) :
    Structure.RelMap r x ↔ Structure.RelMap r (ULift.down ∘ x) := Iff.rfl

/-- Forward evaluation of `Equiv.ulift L M` lowers an element via `ULift.down`. -/
@[simp] theorem Equiv.ulift_apply (x : ULift.{w'} M) :
    (Equiv.ulift L M : ULift.{w'} M ≃[L] M) x = x.down := rfl

/-- Inverse evaluation of `Equiv.ulift L M` lifts an element via `ULift.up`. -/
@[simp] theorem Equiv.ulift_symm_apply (x : M) :
    (Equiv.ulift L M : ULift.{w'} M ≃[L] M).symm x = ULift.up x := rfl

end ULiftStructure

/-! ### Syntactic Equational Derivability, Birkhoff Completeness, and Compactness -/

section Derivability

variable {L : Language.{u, v}}

/-- Birkhoff's inductive equational derivability relation `E ⊢ t₁ ≈ t₂` over a variable type `α`,
generated from substitution instances of finitary equations in `E` by reflexivity, symmetry,
transitivity, and congruence under all function symbols of `L`. -/
inductive Derives (E : Set L.FinEquation) {α : Type u'} : L.Term α → L.Term α → Prop
  /-- Substitution instance of an axiom `⟨n, s, t⟩ ∈ E` along `σ : Fin n → L.Term α`. -/
  | of_mem {n : ℕ} {s t : L.Term (Fin n)} (he : (⟨n, s, t⟩ : L.FinEquation) ∈ E)
      (σ : Fin n → L.Term α) : Derives E (s.subst σ) (t.subst σ)
  /-- Reflexivity of equational derivability. -/
  | refl (t : L.Term α) : Derives E t t
  /-- Symmetry of equational derivability. -/
  | symm {t₁ t₂ : L.Term α} : Derives E t₁ t₂ → Derives E t₂ t₁
  /-- Transitivity of equational derivability. -/
  | trans {t₁ t₂ t₃ : L.Term α} : Derives E t₁ t₂ → Derives E t₂ t₃ → Derives E t₁ t₃
  /-- Compatibility of equational derivability with every `n`-ary function symbol of `L`. -/
  | func {n : ℕ} (f : L.Functions n) {ts₁ ts₂ : Fin n → L.Term α} :
      (∀ i, Derives E (ts₁ i) (ts₂ i)) → Derives E (Term.func f ts₁) (Term.func f ts₂)

/-- Every axiom `e ∈ E` is directly derivable from `E`. -/
theorem Derives.of_mem_self {E : Set L.FinEquation} {e : L.FinEquation} (he : e ∈ E) :
    Derives E e.2.1 e.2.2 := by
  simpa only [Term.subst_var] using Derives.of_mem he Term.var

/-- Equational derivability is closed under arbitrary syntactic term substitutions
`τ : α → L.Term β`. -/
theorem Derives.subst {E : Set L.FinEquation} {α : Type u'} {β : Type w'}
    {t₁ t₂ : L.Term α} (h : Derives E t₁ t₂) (τ : α → L.Term β) :
    Derives E (t₁.subst τ) (t₂.subst τ) := by
  induction h with
  | of_mem he σ =>
    rw [Term.subst_subst, Term.subst_subst]
    exact Derives.of_mem he fun i ↦ (σ i).subst τ
  | refl t => exact Derives.refl (t.subst τ)
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | func f _ ih => exact Derives.func f ih

/-- Equational derivability is closed under arbitrary variable relabelling `g : α → β`. -/
theorem Derives.relabel {E : Set L.FinEquation} {α : Type u'} {β : Type w'}
    {t₁ t₂ : L.Term α} (h : Derives E t₁ t₂) (g : α → β) :
    Derives E (t₁.relabel g) (t₂.relabel g) := by
  rw [Term.relabel_eq_subst, Term.relabel_eq_subst]; exact h.subst (Term.var ∘ g)

/-- Equational derivability is monotone in the axiom set `E`. -/
theorem Derives.mono {E₁ E₂ : Set L.FinEquation} (hE : E₁ ⊆ E₂) {α : Type u'}
    {t₁ t₂ : L.Term α} (h : Derives E₁ t₁ t₂) : Derives E₂ t₁ t₂ := by
  induction h with
  | of_mem he σ => exact Derives.of_mem (hE he) σ
  | refl t => exact Derives.refl t
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | func f _ ih => exact Derives.func f ih

/-- Substituting pointwise `Derives E`-equivalent terms into any term `t` yields `Derives E`-related
results. -/
theorem Derives.subst_congr {E : Set L.FinEquation} {α : Type u'} {β : Type w'}
    {σ₁ σ₂ : β → L.Term α} (hσ : ∀ b, Derives E (σ₁ b) (σ₂ b)) (t : L.Term β) :
    Derives E (t.subst σ₁) (t.subst σ₂) := by
  induction t with | var b => exact hσ b | func f _ ih => exact Derives.func f ih

/-- Cut (transitivity) rule for equational derivability: if every axiom of `E₂` is derivable from
`E₁`, then every consequence of `E₂` is derivable from `E₁`. -/
theorem Derives.cut {E₁ E₂ : Set L.FinEquation} {α : Type u'} {t₁ t₂ : L.Term α}
    (h : Derives E₂ t₁ t₂) (h₁₂ : ∀ e ∈ E₂, Derives E₁ e.2.1 e.2.2) : Derives E₁ t₁ t₂ := by
  induction h with
  | of_mem he σ => exact (h₁₂ _ he).subst σ
  | refl t => exact Derives.refl t
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | func f _ ih => exact Derives.func f ih

/-- **Soundness of Birkhoff's equational calculus**: if an `L`-structure `M` satisfies every axiom
in `E`, then `M` satisfies every equation derivable from `E`. -/
theorem Derives.sound {E : Set L.FinEquation} {M : Type w} [L.Structure M]
    (hM : ∀ e ∈ E, SatisfiesEquation M e.2.1 e.2.2) {α : Type u'} {t₁ t₂ : L.Term α}
    (h : Derives E t₁ t₂) : SatisfiesEquation M t₁ t₂ := by
  induction h with
  | of_mem he σ => exact (hM _ he).subst σ
  | refl t => exact SatisfiesEquation.refl M t
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | func f _ ih =>
    rw [satisfiesEquation_iff]; intro v
    exact congrArg (Structure.funMap f) (funext fun i ↦ satisfiesEquation_iff.mp (ih i) v)

/-- The syntactic `L`-congruence on `L.Term α` induced by Birkhoff derivability `Derives E`. -/
def derivesCongruence (E : Set L.FinEquation) (α : Type u') : L.Congruence (L.Term α) where
  toSetoid := ⟨Derives E, ⟨Derives.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
  fun_equiv' := fun f _ _ h ↦ Derives.func f h

/-- Definitional equality for the underlying relation of `derivesCongruence`. -/
theorem derivesCongruence_def (E : Set L.FinEquation) (α : Type u') :
    (derivesCongruence E α : L.Term α → L.Term α → Prop) = Derives E := rfl

/-- Two terms are related by `derivesCongruence E α` iff `Derives E t₁ t₂`. -/
@[simp, grind =] theorem derivesCongruence_rel {E : Set L.FinEquation} {α : Type u'}
    {t₁ t₂ : L.Term α} : derivesCongruence E α t₁ t₂ ↔ Derives E t₁ t₂ := Iff.rfl

/-- `derivesCongruence E α` is a fully invariant congruence on `L.Term α`. -/
@[simp] theorem derivesCongruence_isFullyInvariant (E : Set L.FinEquation) (α : Type u') :
    (derivesCongruence E α).IsFullyInvariant :=
  Congruence.isFullyInvariant_iff_subst.mpr fun σ _ _ h ↦ h.subst σ

/-- The syntactic quotient structure `(derivesCongruence E α).Quotient` satisfies every axiom
`e ∈ E`. -/
theorem derivesCongruence_quotient_satisfies (E : Set L.FinEquation) (α : Type u')
    {e : L.FinEquation} (he : e ∈ E) :
    SatisfiesEquation (derivesCongruence E α).Quotient e.2.1 e.2.2 := by
  rw [satisfiesEquation_iff]; intro u
  choose σ hσ using fun i ↦ (derivesCongruence E α).quotMk_surjective (u i)
  have hu : (derivesCongruence E α).quotMk ∘ σ = u := funext hσ
  rw [← hu, (derivesCongruence E α).realize_term_quotMk,
    (derivesCongruence E α).realize_term_quotMk, Term.realize_term_eq_subst,
    Term.realize_term_eq_subst, (derivesCongruence E α).quotMk_eq_iff, derivesCongruence_rel]
  exact Derives.of_mem he σ

/-- An `α`-equation holds in `(derivesCongruence E α).Quotient` iff it is derivable from `E`. -/
theorem derivesCongruence_quotient_satisfies_iff (E : Set L.FinEquation) {α : Type u'}
    {t₁ t₂ : L.Term α} :
    SatisfiesEquation (derivesCongruence E α).Quotient t₁ t₂ ↔ Derives E t₁ t₂ := by
  simpa only [derivesCongruence_rel] using
    ((derivesCongruence E α).isFullyInvariant_iff_quotient.mp
      (derivesCongruence_isFullyInvariant E α) t₁ t₂).symm

/-- **Birkhoff's Equational Completeness Theorem**: over any first-order language `L`, an
`α`-equation `t₁ ≈ t₂` is syntactically derivable from `E` if and only if it holds in every model of
`E` in universe `max u u' w`. -/
theorem derives_iff_forall_modelsFinEquations {E : Set L.FinEquation} {α : Type u'}
    {t₁ t₂ : L.Term α} :
    Derives E t₁ t₂ ↔
      ∀ A ∈ modelsFinEquations.{u, v, max u u' w} E, SatisfiesEquation A t₁ t₂ := by
  refine ⟨fun h A hA ↦ h.sound (mem_modelsFinEquations_iff.mp hA), fun hsem ↦ ?_⟩
  let Q := (derivesCongruence E α).Quotient
  let QU : Bundled.{max u u' w} L.Structure :=
    Bundled.of (c := L.Structure) (ULift.{max u u' w} Q)
  have hQU : QU ∈ modelsFinEquations.{u, v, max u u' w} E :=
    mem_modelsFinEquations_iff.mpr fun _ he ↦
      (Equiv.ulift L Q).satisfiesEquation_iff.mpr (derivesCongruence_quotient_satisfies E α he)
  exact (derivesCongruence_quotient_satisfies_iff E).mp
    ((Equiv.ulift L Q).satisfiesEquation_iff.mp (hsem QU hQU))

/-- **Birkhoff's Equational Completeness Theorem (finitary specialization)**: a finitary equation
`t₁ ≈ t₂` over `Fin n` is derivable from `E` iff it holds in every model of `E` in universe
`max u w`. -/
theorem derives_fin_iff_forall_modelsFinEquations {E : Set L.FinEquation} {n : ℕ}
    {t₁ t₂ : L.Term (Fin n)} :
    Derives E t₁ t₂ ↔
      ∀ A ∈ modelsFinEquations.{u, v, max u w} E, SatisfiesEquation A t₁ t₂ :=
  derives_iff_forall_modelsFinEquations.{u, v, w, 0}

/-- **Birkhoff's Equational Completeness Theorem (small language)**: over `L₀ : Language.{0, 0}` and
any carrier universe `w`, a finitary equation `t₁ ≈ t₂` is derivable from `E` iff it holds in every
model of `E` in universe `w`. -/
theorem derives_fin_iff_forall_modelsFinEquations_zero {L₀ : Language.{0, 0}}
    {E : Set L₀.FinEquation} {n : ℕ} {t₁ t₂ : L₀.Term (Fin n)} :
    Derives E t₁ t₂ ↔ ∀ A ∈ modelsFinEquations.{0, 0, w} E, SatisfiesEquation A t₁ t₂ :=
  derives_fin_iff_forall_modelsFinEquations.{0, 0, w}

/-- Syntactic congruence `derivesCongruence E α` coincides with `equationalCongruence` of
`modelsFinEquations E` in universe `max u u' w`. -/
theorem derivesCongruence_eq_equationalCongruence_modelsFinEquations
    (E : Set L.FinEquation) (α : Type u') :
    derivesCongruence E α = equationalCongruence (modelsFinEquations.{u, v, max u u' w} E) α :=
  Congruence.ext fun _ _ ↦ by
    rw [derivesCongruence_rel, equationalCongruence_rel]
    exact derives_iff_forall_modelsFinEquations.{u, v, w, u'}

/-- The finitary equational theory of `modelsFinEquations E` in universe `max u w` consists
precisely of the finitary equations derivable from `E`. -/
theorem finEquationalTheory_modelsFinEquations_eq_derives (E : Set L.FinEquation) :
    finEquationalTheory (modelsFinEquations.{u, v, max u w} E) =
      {e : L.FinEquation | Derives E e.2.1 e.2.2} := by
  ext e; rw [mem_finEquationalTheory_iff, Set.mem_ofPred_eq]
  exact (derives_fin_iff_forall_modelsFinEquations.{u, v, w}).symm

/-- **Equational Compactness (syntactic form)**: every equational derivation from `E` uses only a
finite subset `F ⊆ E`. -/
theorem Derives.exists_finset_subset {E : Set L.FinEquation} {α : Type u'}
    {t₁ t₂ : L.Term α} (h : Derives E t₁ t₂) :
    ∃ F : Finset L.FinEquation,
      (F : Set L.FinEquation) ⊆ E ∧ Derives (F : Set L.FinEquation) t₁ t₂ := by
  classical
  induction h with
  | of_mem he σ =>
    exact ⟨{⟨_, _, _⟩}, by simpa only [Finset.coe_singleton, Set.singleton_subset_iff] using he,
      Derives.of_mem (by simp) σ⟩
  | refl t => exact ⟨∅, by simp, Derives.refl t⟩
  | symm _ ih => obtain ⟨F, hFE, hFd⟩ := ih; exact ⟨F, hFE, hFd.symm⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨F₁, hF₁E, hF₁d⟩ := ih₁; obtain ⟨F₂, hF₂E, hF₂d⟩ := ih₂
    exact ⟨F₁ ∪ F₂, by rw [Finset.coe_union]; exact Set.union_subset hF₁E hF₂E,
      (hF₁d.mono (Finset.coe_subset.mpr Finset.subset_union_left)).trans
        (hF₂d.mono (Finset.coe_subset.mpr Finset.subset_union_right))⟩
  | func f _ ih =>
    choose F hFE hFd using ih
    let G : Finset L.FinEquation := Finset.univ.biUnion F
    refine ⟨G, ?_, Derives.func f fun i ↦ (hFd i).mono ?_⟩
    · intro e he; rw [Finset.mem_coe, Finset.mem_biUnion] at he
      obtain ⟨i, _, hei⟩ := he; exact hFE i hei
    · exact Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem F (Finset.mem_univ i))

/-- **Equational Compactness (semantic form)**: if an equation `t₁ ≈ t₂` holds in every model of
`E` in universe `max u u' w`, then there is a finite subset `F ⊆ E` whose models in every universe
`w'` satisfy `t₁ ≈ t₂`. -/
theorem exists_finset_modelsFinEquations_of_forall {E : Set L.FinEquation} {α : Type u'}
    {t₁ t₂ : L.Term α}
    (hsem : ∀ A ∈ modelsFinEquations.{u, v, max u u' w} E, SatisfiesEquation A t₁ t₂) :
    ∃ F : Finset L.FinEquation, (F : Set L.FinEquation) ⊆ E ∧
      ∀ (M : Type w') [L.Structure M],
        (∀ e ∈ F, SatisfiesEquation M e.2.1 e.2.2) → SatisfiesEquation M t₁ t₂ := by
  have hd : Derives E t₁ t₂ := derives_iff_forall_modelsFinEquations.{u, v, w, u'}.mpr hsem
  obtain ⟨F, hFE, hFd⟩ := hd.exists_finset_subset
  exact ⟨F, hFE, fun _ _ hM ↦ hFd.sound fun e he ↦ hM e (Finset.mem_coe.mp he)⟩

end Derivability

/-! ### Equational Theories, Equational Bases, and Finite Basability -/

section Bases

variable {L : Language.{u, v}}

/-- The finitary equational theory `Id(M)` of a single `L`-structure `M`, consisting of all
finitary equations satisfied by `M`. -/
def finEqTheory (L : Language.{u, v}) (M : Type w) [L.Structure M] : Set L.FinEquation :=
  {e : L.FinEquation | SatisfiesEquation M e.2.1 e.2.2}

/-- Definitional equality for `finEqTheory`. -/
theorem finEqTheory_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    finEqTheory L M = {e : L.FinEquation | SatisfiesEquation M e.2.1 e.2.2} := rfl

/-- A finitary equation lies in `finEqTheory L M` iff `M` satisfies it. -/
@[simp, grind =] theorem mem_finEqTheory_iff {M : Type w} [L.Structure M] {e : L.FinEquation} :
    e ∈ finEqTheory L M ↔ SatisfiesEquation M e.2.1 e.2.2 := Iff.rfl

/-- `finEqTheory L M` coincides with `finEquationalTheory {M}` of the singleton bundled class. -/
theorem finEqTheory_eq_finEquationalTheory_singleton (M : Type w) [L.Structure M] :
    finEqTheory L M =
      finEquationalTheory ({Bundled.of (c := L.Structure) M} : Set (Bundled.{w} L.Structure)) := by
  ext e
  simp only [mem_finEqTheory_iff, mem_finEquationalTheory_iff, Set.mem_singleton_iff, forall_eq]
  rfl

/-- `finEquationalTheory K` is the intersection of `finEqTheory L A` over all `A ∈ K`. -/
theorem finEquationalTheory_eq_iInter_finEqTheory (K : Set (Bundled.{w} L.Structure)) :
    finEquationalTheory K = ⋂ A ∈ K, finEqTheory L A := by
  ext e; simp only [mem_finEquationalTheory_iff, Set.mem_iInter, mem_finEqTheory_iff]

/-- The terminal structure `PUnit` satisfies every finitary equation. -/
@[simp] theorem finEqTheory_punit : finEqTheory L PUnit.{w + 1} = Set.univ := by
  ext e; simp only [mem_finEqTheory_iff, Set.mem_univ, iff_true]; exact SatisfiesEquation.punit _ _

/-- `finEqTheory L M` is closed under syntactic derivability `Derives`. -/
theorem mem_finEqTheory_of_derives {M : Type w} [L.Structure M] {E : Set L.FinEquation}
    (hE : E ⊆ finEqTheory L M) {e : L.FinEquation} (hd : Derives E e.2.1 e.2.2) :
    e ∈ finEqTheory L M := hd.sound fun _ hf ↦ mem_finEqTheory_iff.mp (hE hf)

/-- `finEquationalTheory K` is closed under syntactic derivability `Derives`. -/
theorem mem_finEquationalTheory_of_derives {K : Set (Bundled.{w} L.Structure)}
    {E : Set L.FinEquation} (hE : E ⊆ finEquationalTheory K) {e : L.FinEquation}
    (hd : Derives E e.2.1 e.2.2) : e ∈ finEquationalTheory K :=
  fun A hA ↦ hd.sound fun _ hf ↦ (mem_finEquationalTheory_iff.mp (hE hf)) A hA

/-- A set `E` of finitary equations is an *equational basis* for `T` if `E ⊆ T` and every equation
in `T` is syntactically derivable from `E`. -/
def IsBasisFor (E T : Set L.FinEquation) : Prop :=
  E ⊆ T ∧ ∀ e ∈ T, Derives E e.2.1 e.2.2

/-- Definitional equality for `IsBasisFor`. -/
theorem isBasisFor_def (E T : Set L.FinEquation) :
    IsBasisFor E T = (E ⊆ T ∧ ∀ e ∈ T, Derives E e.2.1 e.2.2) := rfl

/-- `IsBasisFor E T` holds iff `E ⊆ T` and every `e ∈ T` is derivable from `E`. -/
@[grind =] theorem isBasisFor_iff {E T : Set L.FinEquation} :
    IsBasisFor E T ↔ E ⊆ T ∧ ∀ e ∈ T, Derives E e.2.1 e.2.2 := Iff.rfl

/-- Every set of finitary equations is an equational basis for itself. -/
@[simp] theorem isBasisFor_self (T : Set L.FinEquation) : IsBasisFor T T :=
  ⟨Set.Subset.rfl, fun _ he ↦ Derives.of_mem_self he⟩

/-- Being an equational basis is transitive. -/
theorem IsBasisFor.trans {E₁ E₂ T : Set L.FinEquation}
    (h₁ : IsBasisFor E₁ E₂) (h₂ : IsBasisFor E₂ T) : IsBasisFor E₁ T :=
  ⟨h₁.1.trans h₂.1, fun e he ↦ (h₂.2 e he).cut h₁.2⟩

/-- Enlarging a basis `E₁` inside `T` preserves being a basis for `T`. -/
theorem IsBasisFor.mono_left {E₁ E₂ T : Set L.FinEquation}
    (h₁ : IsBasisFor E₁ T) (hsub : E₁ ⊆ E₂) (h₂T : E₂ ⊆ T) : IsBasisFor E₂ T :=
  ⟨h₂T, fun e he ↦ (h₁.2 e he).mono hsub⟩

/-- An equational basis `E` for `T` derives the same equations as `T` over every variable type
`α`. -/
theorem IsBasisFor.derives_iff {E T : Set L.FinEquation} (h : IsBasisFor E T) {α : Type u'}
    {t₁ t₂ : L.Term α} : Derives E t₁ t₂ ↔ Derives T t₁ t₂ :=
  ⟨Derives.mono h.1, fun hd ↦ hd.cut h.2⟩

/-- For a deductively closed theory `T`, `E` is a basis for `T` iff `T` consists precisely of the
finitary equations derivable from `E`. -/
theorem isBasisFor_iff_forall_iff {E T : Set L.FinEquation}
    (hT : ∀ e : L.FinEquation, Derives T e.2.1 e.2.2 → e ∈ T) :
    IsBasisFor E T ↔ ∀ e : L.FinEquation, Derives E e.2.1 e.2.2 ↔ e ∈ T :=
  ⟨fun h e ↦ ⟨fun hd ↦ hT e (hd.mono h.1), h.2 e⟩,
   fun h ↦ ⟨fun e he ↦ (h e).mp (Derives.of_mem_self he), fun e he ↦ (h e).mpr he⟩⟩

/-- For a deductively closed theory `T`, `E` is a basis for `T` iff `E` and `T` cut out the exact
same equational model class in universe `max u w`. -/
theorem isBasisFor_iff_modelsFinEquations_eq {E T : Set L.FinEquation}
    (hT : ∀ e : L.FinEquation, Derives T e.2.1 e.2.2 → e ∈ T) :
    IsBasisFor E T ↔
      modelsFinEquations.{u, v, max u w} E = modelsFinEquations.{u, v, max u w} T := by
  refine ⟨fun h ↦ Set.Subset.antisymm ?_ (modelsFinEquations_anti h.1), fun hEq ↦ ?_⟩
  · intro A hA; rw [mem_modelsFinEquations_iff] at hA ⊢; exact fun e he ↦ (h.2 e he).sound hA
  · have hT_eq : finEquationalTheory (modelsFinEquations.{u, v, max u w} T) = T := by
      rw [finEquationalTheory_modelsFinEquations_eq_derives.{u, v, w}]
      ext e; exact ⟨hT e, Derives.of_mem_self⟩
    refine ⟨?_, fun e he ↦ ?_⟩
    · calc
        E ⊆ finEquationalTheory (modelsFinEquations.{u, v, max u w} E) :=
          subset_finEquationalTheory_modelsFinEquations E
        _ = finEquationalTheory (modelsFinEquations.{u, v, max u w} T) := by rw [hEq]
        _ = T := hT_eq
    · rw [← hT_eq, ← hEq, finEquationalTheory_modelsFinEquations_eq_derives.{u, v, w}] at he
      exact he

/-- `E` is an equational basis for `finEquationalTheory K` iff `Mod(E) = Mod(Id(K))` in universe
`max u w`. -/
theorem isBasisFor_finEquationalTheory_iff_modelsFinEquations_eq
    {K : Set (Bundled.{w'} L.Structure)} {E : Set L.FinEquation} :
    IsBasisFor E (finEquationalTheory K) ↔
      modelsFinEquations.{u, v, max u w} E =
        modelsFinEquations.{u, v, max u w} (finEquationalTheory K) :=
  isBasisFor_iff_modelsFinEquations_eq.{u, v, w} fun _ hd ↦
    mem_finEquationalTheory_of_derives Set.Subset.rfl hd

/-- Over an algebraic language `L`, `E` is an equational basis for `finEquationalTheory K`
(`K` in universe `max u w`) iff `Mod(E) = HSP(K)`. -/
theorem isBasisFor_finEquationalTheory_iff_eq_classHSP [L.IsAlgebraic]
    {K : Set (Bundled.{max u w} L.Structure)} {E : Set L.FinEquation} :
    IsBasisFor E (finEquationalTheory K) ↔ modelsFinEquations.{u, v, max u w} E = classHSP K := by
  rw [isBasisFor_finEquationalTheory_iff_modelsFinEquations_eq.{u, v, w},
    modelsFinEquations_finEquationalTheory_eq_classHSP]

/-- Any set of finitary equations `E` is an equational basis for the equational theory of its model
class `Mod(E)` in universe `max u w`. -/
theorem isBasisFor_finEquationalTheory_modelsFinEquations (E : Set L.FinEquation) :
    IsBasisFor E (finEquationalTheory (modelsFinEquations.{u, v, max u w} E)) :=
  (isBasisFor_finEquationalTheory_iff_modelsFinEquations_eq.{u, v, w}).mpr
    (modelsFinEquations_finEquationalTheory_modelsFinEquations E).symm

/-- A set `T` of finitary equations is *finitely based* if it admits a finite equational basis
`F : Finset L.FinEquation`. -/
def IsFinitelyBasedTheory (T : Set L.FinEquation) : Prop :=
  ∃ F : Finset L.FinEquation, IsBasisFor (F : Set L.FinEquation) T

/-- Definitional equality for `IsFinitelyBasedTheory`. -/
theorem isFinitelyBasedTheory_def (T : Set L.FinEquation) :
    IsFinitelyBasedTheory T =
      ∃ F : Finset L.FinEquation, IsBasisFor (F : Set L.FinEquation) T := rfl

/-- `IsFinitelyBasedTheory T` holds iff `T` has a `Finset` equational basis. -/
@[grind =] theorem isFinitelyBasedTheory_iff {T : Set L.FinEquation} :
    IsFinitelyBasedTheory T ↔
      ∃ F : Finset L.FinEquation, IsBasisFor (F : Set L.FinEquation) T := Iff.rfl

/-- Any theory admitting a `Set.Finite` equational basis is finitely based. -/
theorem IsBasisFor.isFinitelyBasedTheory {E T : Set L.FinEquation}
    (hE : IsBasisFor E T) (hfin : E.Finite) : IsFinitelyBasedTheory T :=
  ⟨hfin.toFinset, by simpa only [Set.Finite.coe_toFinset] using hE⟩

/-- The universal equational theory `Set.univ` is finitely based by the single equation
`x₀ ≈ x₁`. -/
@[simp] theorem isFinitelyBasedTheory_univ :
    IsFinitelyBasedTheory (Set.univ : Set L.FinEquation) :=
  ⟨{⟨2, Term.var 0, Term.var 1⟩}, Set.subset_univ _, fun ⟨_, t₁, t₂⟩ _ ↦
    Derives.of_mem (Finset.mem_coe.mpr (Finset.mem_singleton_self _)) (Fin.cases t₁ fun _ ↦ t₂)⟩

/-- An `L`-structure `M` is *finitely based* if its finitary equational theory `finEqTheory L M`
is finitely based. -/
def IsFinitelyBased (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  IsFinitelyBasedTheory (finEqTheory L M)

/-- Definitional equality for `IsFinitelyBased`. -/
theorem isFinitelyBased_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsFinitelyBased L M = IsFinitelyBasedTheory (finEqTheory L M) := rfl

/-- `IsFinitelyBased L M` holds iff `finEqTheory L M` is finitely based. -/
@[grind =] theorem isFinitelyBased_iff {M : Type w} [L.Structure M] :
    IsFinitelyBased L M ↔ IsFinitelyBasedTheory (finEqTheory L M) := Iff.rfl

/-- The terminal structure `PUnit` is finitely based. -/
@[simp] theorem isFinitelyBased_punit : IsFinitelyBased L PUnit.{w + 1} := by
  rw [isFinitelyBased_iff, finEqTheory_punit]; exact isFinitelyBasedTheory_univ

/-- A set `T` of finitary equations is *bounded-variable based* if it admits an equational basis
whose equations all use at most `k` variables for some `k : ℕ`. -/
def IsBoundedVarBased (T : Set L.FinEquation) : Prop :=
  ∃ k : ℕ, ∃ E : Set L.FinEquation, (∀ e ∈ E, e.1 ≤ k) ∧ IsBasisFor E T

/-- Definitional equality for `IsBoundedVarBased`. -/
theorem isBoundedVarBased_def (T : Set L.FinEquation) :
    IsBoundedVarBased T =
      ∃ k : ℕ, ∃ E : Set L.FinEquation, (∀ e ∈ E, e.1 ≤ k) ∧ IsBasisFor E T := rfl

/-- `IsBoundedVarBased T` holds iff `T` has an equational basis in uniformly bounded arity. -/
@[grind =] theorem isBoundedVarBased_iff {T : Set L.FinEquation} :
    IsBoundedVarBased T ↔
      ∃ k : ℕ, ∃ E : Set L.FinEquation, (∀ e ∈ E, e.1 ≤ k) ∧ IsBasisFor E T := Iff.rfl

/-- Every finitely based equational theory is bounded-variable based. -/
theorem IsFinitelyBasedTheory.isBoundedVarBased {T : Set L.FinEquation}
    (h : IsFinitelyBasedTheory T) : IsBoundedVarBased T := by
  obtain ⟨F, hF⟩ := h
  exact ⟨F.sup Sigma.fst, (F : Set L.FinEquation),
    fun e he ↦ Finset.le_sup (f := Sigma.fst) (Finset.mem_coe.mp he), hF⟩

/-- Contrapositive criterion for non-finite basability: a theory that is not bounded-variable based
cannot be finitely based. -/
theorem not_isFinitelyBasedTheory_of_not_isBoundedVarBased {T : Set L.FinEquation}
    (h : ¬ IsBoundedVarBased T) : ¬ IsFinitelyBasedTheory T :=
  fun hfb ↦ h hfb.isBoundedVarBased

/-- For any infinite variable type `α`, the relativized free algebra `FreeAlgebra K α` has the
exact same finitary equational theory as `K`. -/
theorem finEqTheory_freeAlgebra_of_infinite (K : Set (Bundled.{w} L.Structure))
    (α : Type w') [Infinite α] : finEqTheory L (FreeAlgebra K α) = finEquationalTheory K := by
  ext ⟨n, s₁, s₂⟩
  rw [mem_finEqTheory_iff, mem_finEquationalTheory_iff]
  refine ⟨fun hsat A hA ↦ ?_, fun hK ↦
    FreeAlgebra.satisfiesEquation_of_equationalCongruence α (equationalCongruence_rel.mpr hK)⟩
  let emb : Fin n ↪ α :=
    Function.Embedding.trans ⟨Fin.val, Fin.val_injective⟩ (Infinite.natEmbedding α)
  have hrel : equationalCongruence K α (s₁.relabel emb) (s₂.relabel emb) :=
    FreeAlgebra.satisfiesEquation_iff_equationalCongruence.mp (hsat.relabel emb)
  rw [satisfiesEquation_iff]; intro u; classical
  let a₀ : A := s₁.realize u
  let v : α → A := Function.extend emb u (fun _ ↦ a₀)
  have hvu : v ∘ emb = u := funext fun i ↦ emb.injective.extend_apply u (fun _ ↦ a₀) i
  simpa only [Term.realize_relabel, hvu] using
    satisfiesEquation_iff.mp ((equationalCongruence_rel.mp hrel) A hA) v

/-- The countably generated relativized free algebra `FreeAlgebra K ℕ` satisfies the exact same
finitary identities as `K`: `Id(F_K(ℕ)) = Id(K)`. -/
theorem finEqTheory_freeAlgebra_nat (K : Set (Bundled.{w} L.Structure)) :
    finEqTheory L (FreeAlgebra K ℕ) = finEquationalTheory K :=
  finEqTheory_freeAlgebra_of_infinite K ℕ

/-- `FreeAlgebra K ℕ` is finitely based iff the finitary equational theory of `K` is finitely
based. -/
theorem isFinitelyBased_freeAlgebra_nat_iff (K : Set (Bundled.{w} L.Structure)) :
    IsFinitelyBased L (FreeAlgebra K ℕ) ↔ IsFinitelyBasedTheory (finEquationalTheory K) := by
  rw [isFinitelyBased_def, finEqTheory_freeAlgebra_nat]

/-- **Compactness of finite bases**: if `T` is finitely based and `E` is any equational basis for
`T`, then some finite subset `F ⊆ E` is already a basis for `T`. -/
theorem exists_finset_isBasisFor_of_isFinitelyBased {E T : Set L.FinEquation}
    (hE : IsBasisFor E T) (hfb : IsFinitelyBasedTheory T) :
    ∃ F : Finset L.FinEquation,
      (F : Set L.FinEquation) ⊆ E ∧ IsBasisFor (F : Set L.FinEquation) T := by
  classical
  obtain ⟨G, hG⟩ := hfb
  choose Fg hFgE hFgd using fun g : G ↦
    (hE.2 g.val (hG.1 (Finset.mem_coe.mpr g.property))).exists_finset_subset
  let F : Finset L.FinEquation := G.attach.biUnion Fg
  have hFE : (F : Set L.FinEquation) ⊆ E := fun e he ↦ by
    obtain ⟨g, _, heg⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he)
    exact hFgE g (Finset.mem_coe.mpr heg)
  refine ⟨F, hFE, hFE.trans hE.1, fun e he ↦ (hG.2 e he).cut fun g hg ↦ ?_⟩
  have hgG : g ∈ G := Finset.mem_coe.mp hg
  exact (hFgd ⟨g, hgG⟩).mono <|
    Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem Fg (Finset.mem_attach G ⟨g, hgG⟩))

/-- Relative to a finite `E₀ ⊆ T`, `T` is finitely based iff `E₀ ∪ F` bases `T` for some finite
`F`. -/
theorem isFinitelyBasedTheory_iff_exists_finset_union {E₀ : Finset L.FinEquation}
    {T : Set L.FinEquation} (hE₀ : (E₀ : Set L.FinEquation) ⊆ T) :
    IsFinitelyBasedTheory T ↔
      ∃ F : Finset L.FinEquation,
        IsBasisFor ((E₀ : Set L.FinEquation) ∪ (F : Set L.FinEquation)) T := by
  classical
  exact ⟨fun ⟨F, hF⟩ ↦ ⟨F, hF.mono_left Set.subset_union_right (Set.union_subset hE₀ hF.1)⟩,
    fun ⟨F, hF⟩ ↦ ⟨E₀ ∪ F, by simpa only [Finset.coe_union] using hF⟩⟩

/-- Relative finite-basis compactness: if `E₀ ∪ E` bases a finitely based `T` (`E₀` finite), then
`E₀ ∪ F` bases `T` for some finite `F ⊆ E`. -/
theorem exists_finset_subset_union_isBasisFor_of_isFinitelyBased {E₀ : Finset L.FinEquation}
    {E T : Set L.FinEquation}
    (hE : IsBasisFor ((E₀ : Set L.FinEquation) ∪ E) T) (hfb : IsFinitelyBasedTheory T) :
    ∃ F : Finset L.FinEquation, (F : Set L.FinEquation) ⊆ E ∧
      IsBasisFor ((E₀ : Set L.FinEquation) ∪ (F : Set L.FinEquation)) T := by
  classical
  obtain ⟨G, hGsub, hGbasis⟩ := exists_finset_isBasisFor_of_isFinitelyBased hE hfb
  let F : Finset L.FinEquation := G \ E₀
  have hFE : (F : Set L.FinEquation) ⊆ E := fun e he ↦ by
    obtain ⟨heG, he0⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp he)
    exact (hGsub (Finset.mem_coe.mpr heG)).resolve_left (by simpa [Finset.mem_coe] using he0)
  have hG_in : (G : Set L.FinEquation) ⊆ (E₀ : Set L.FinEquation) ∪ (F : Set L.FinEquation) :=
    fun e he ↦ by
      by_cases h0 : e ∈ E₀
      · exact Or.inl (Finset.mem_coe.mpr h0)
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp he, h0⟩))
  exact ⟨F, hFE, hGbasis.mono_left hG_in <|
    Set.union_subset (Set.subset_union_left.trans hE.1)
      (hFE.trans (Set.subset_union_right.trans hE.1))⟩

end Bases

/-! ### Products, Variety Joins, Absorption, and Isomorphism Invariance -/

section ProductsAndAbsorption

variable {L : Language.{u, v}}

/-- A binary direct product `M × N` of nonempty structures satisfies an equation iff both `M` and
`N` satisfy it. -/
theorem SatisfiesEquation.prod_iff {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] {α : Type*} {t₁ t₂ : L.Term α} :
    SatisfiesEquation (M × N) t₁ t₂ ↔ SatisfiesEquation M t₁ t₂ ∧ SatisfiesEquation N t₁ t₂ :=
  ⟨fun h ↦ ⟨SatisfiesEquation.of_surjective (Hom.fst L M N) Prod.fst_surjective h,
     SatisfiesEquation.of_surjective (Hom.snd L M N) Prod.snd_surjective h⟩,
   fun ⟨hM, hN⟩ ↦ hM.prod hN⟩

/-- An indexed direct product `∀ i, M i` of nonempty structures satisfies an equation iff every
factor `M i` satisfies it. -/
theorem SatisfiesEquation.pi_iff {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
    [∀ i, Nonempty (M i)] {α : Type*} {t₁ t₂ : L.Term α} :
    SatisfiesEquation (∀ i, M i) t₁ t₂ ↔ ∀ i, SatisfiesEquation (M i) t₁ t₂ := by
  refine ⟨fun h i ↦ SatisfiesEquation.of_surjective (Hom.proj L M i) ?_ h, SatisfiesEquation.pi⟩
  intro x; classical
  exact ⟨Function.update (fun j ↦ Classical.arbitrary (M j)) i x, by simp⟩

/-- The finitary equational theory of a binary direct product of nonempty structures is the
intersection of the theories of its factors. -/
theorem finEqTheory_prod {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    [Nonempty M] [Nonempty N] :
    finEqTheory L (M × N) = finEqTheory L M ∩ finEqTheory L N := by
  ext e; simp only [mem_finEqTheory_iff, Set.mem_inter_iff, SatisfiesEquation.prod_iff]

/-- The finitary equational theory of an indexed direct product of nonempty structures is the
indexed intersection of the theories of its factors. -/
theorem finEqTheory_pi {ι : Type*} {M : ι → Type*} [∀ i, L.Structure (M i)]
    [∀ i, Nonempty (M i)] :
    finEqTheory L (∀ i, M i) = ⋂ i, finEqTheory L (M i) := by
  ext e; simp only [mem_finEqTheory_iff, Set.mem_iInter, SatisfiesEquation.pi_iff]

/-- The finitary equational theory of a union of classes is the intersection of their theories. -/
theorem finEquationalTheory_union {K₁ K₂ : Set (Bundled.{w} L.Structure)} :
    finEquationalTheory (K₁ ∪ K₂) = finEquationalTheory K₁ ∩ finEquationalTheory K₂ := by
  ext e; simp only [mem_finEquationalTheory_iff, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun A hA ↦ h A (Or.inl hA), fun A hA ↦ h A (Or.inr hA)⟩,
    fun ⟨h₁, h₂⟩ A hA ↦ hA.elim (h₁ A) (h₂ A)⟩

/-- For nonempty structures `M, N` in the same universe, `Id(M × N) = Id({M, N})`. -/
theorem finEqTheory_prod_eq_finEquationalTheory_pair {M N : Type w}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] :
    finEqTheory L (M × N) =
      finEquationalTheory
        ({Bundled.of (c := L.Structure) M, Bundled.of (c := L.Structure) N} :
          Set (Bundled.{w} L.Structure)) := by
  rw [finEqTheory_prod, finEqTheory_eq_finEquationalTheory_singleton M,
    finEqTheory_eq_finEquationalTheory_singleton N, ← finEquationalTheory_union,
    Set.singleton_union]

/-- Over an algebraic language `L`, the variety generated by a binary product `M × N` of nonempty
structures equals the variety generated by `{M, N}`: `HSP(M × N) = HSP({M, N})`. -/
theorem classHSP_singleton_prod [L.IsAlgebraic] {M N : Type (max u w)}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] :
    classHSP ({Bundled.of (c := L.Structure) (M × N)} : Set (Bundled.{max u w} L.Structure)) =
      classHSP ({Bundled.of (c := L.Structure) M, Bundled.of (c := L.Structure) N} :
        Set (Bundled.{max u w} L.Structure)) := by
  rw [← modelsFinEquations_finEquationalTheory_eq_classHSP,
    ← modelsFinEquations_finEquationalTheory_eq_classHSP,
    ← finEqTheory_eq_finEquationalTheory_singleton (M × N),
    finEqTheory_prod_eq_finEquationalTheory_pair]

/-- **Product absorption (left)**: `Id(M) ⊆ Id(N)` gives `Id(M × N) = Id(M)` (nonempty `M, N`). -/
theorem finEqTheory_prod_eq_left_of_subset {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    (h : finEqTheory L M ⊆ finEqTheory L N) : finEqTheory L (M × N) = finEqTheory L M := by
  rw [finEqTheory_prod, Set.inter_eq_left.mpr h]

/-- **Product absorption (right)**: `Id(N) ⊆ Id(M)` gives `Id(M × N) = Id(N)` (nonempty `M, N`). -/
theorem finEqTheory_prod_eq_right_of_subset {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    (h : finEqTheory L N ⊆ finEqTheory L M) : finEqTheory L (M × N) = finEqTheory L N := by
  rw [finEqTheory_prod, Set.inter_eq_right.mpr h]

/-- **Finite-basis absorption (left)**: `Id(M) ⊆ Id(N)` gives `IsFinitelyBased` equivalence. -/
theorem isFinitelyBased_prod_iff_left_of_subset {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    (h : finEqTheory L M ⊆ finEqTheory L N) : IsFinitelyBased L (M × N) ↔ IsFinitelyBased L M := by
  rw [isFinitelyBased_def, isFinitelyBased_def, finEqTheory_prod_eq_left_of_subset h]

/-- **Finite-basis absorption (right)**: `Id(N) ⊆ Id(M)` gives `IsFinitelyBased` equivalence. -/
theorem isFinitelyBased_prod_iff_right_of_subset {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    (h : finEqTheory L N ⊆ finEqTheory L M) : IsFinitelyBased L (M × N) ↔ IsFinitelyBased L N := by
  rw [isFinitelyBased_def, isFinitelyBased_def, finEqTheory_prod_eq_right_of_subset h]

/-- Injective `L`-homomorphisms `N →[L] M` induce inclusion `Id(M) ⊆ Id(N)`. -/
theorem finEqTheory_subset_of_injective {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : N →[L] M) (hf : Function.Injective f) :
    finEqTheory L M ⊆ finEqTheory L N := fun _ he ↦ SatisfiesEquation.of_injective f hf he

/-- `L`-embeddings `N ↪[L] M` induce inclusion `Id(M) ⊆ Id(N)`. -/
theorem finEqTheory_subset_of_embedding {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : N ↪[L] M) : finEqTheory L M ⊆ finEqTheory L N :=
  fun _ he ↦ e.satisfiesEquation he

/-- Surjective `L`-homomorphisms `M →[L] N` induce inclusion `Id(M) ⊆ Id(N)`. -/
theorem finEqTheory_subset_of_surjective {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (f : M →[L] N) (hf : Function.Surjective f) :
    finEqTheory L M ⊆ finEqTheory L N := fun _ he ↦ SatisfiesEquation.of_surjective f hf he

/-- Product absorption along `e : N ↪[L] M` (`N` nonempty): `Id(M × N) = Id(M)`. -/
theorem finEqTheory_prod_eq_left_of_embedding {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty N] (e : N ↪[L] M) :
    finEqTheory L (M × N) = finEqTheory L M := by
  have : Nonempty M := ⟨e (Classical.arbitrary N)⟩
  exact finEqTheory_prod_eq_left_of_subset (finEqTheory_subset_of_embedding e)

/-- Finite-basis absorption along `e : N ↪[L] M` (`N` nonempty). -/
theorem isFinitelyBased_prod_iff_left_of_embedding {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty N] (e : N ↪[L] M) :
    IsFinitelyBased L (M × N) ↔ IsFinitelyBased L M := by
  rw [isFinitelyBased_def, isFinitelyBased_def, finEqTheory_prod_eq_left_of_embedding e]

/-- Product absorption along surjective `f : M →[L] N` (`M` nonempty): `Id(M × N) = Id(M)`. -/
theorem finEqTheory_prod_eq_left_of_surjective {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] (f : M →[L] N) (hf : Function.Surjective f) :
    finEqTheory L (M × N) = finEqTheory L M := by
  have : Nonempty N := ⟨f (Classical.arbitrary M)⟩
  exact finEqTheory_prod_eq_left_of_subset (finEqTheory_subset_of_surjective f hf)

/-- Finite-basis absorption along surjective `f : M →[L] N` (`M` nonempty). -/
theorem isFinitelyBased_prod_iff_left_of_surjective {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] [Nonempty M] (f : M →[L] N) (hf : Function.Surjective f) :
    IsFinitelyBased L (M × N) ↔ IsFinitelyBased L M := by
  rw [isFinitelyBased_def, isFinitelyBased_def, finEqTheory_prod_eq_left_of_surjective f hf]

/-- Product absorption for `N ∈ classHSP {M}` (`M, N` nonempty): `Id(M × N) = Id(M)`. -/
theorem finEqTheory_prod_eq_left_of_mem_classHSP {M N : Type w}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    (hN : Bundled.of (c := L.Structure) N ∈
      classHSP ({Bundled.of (c := L.Structure) M} : Set (Bundled.{w} L.Structure))) :
    finEqTheory L (M × N) = finEqTheory L M :=
  finEqTheory_prod_eq_left_of_subset fun e he ↦
    (mem_modelsFinEquations_iff.mp
      (classHSP_subset_modelsFinEquations_finEquationalTheory _ hN)) e
      ((finEqTheory_eq_finEquationalTheory_singleton M).subset he)

/-- Finite-basis absorption for `N ∈ classHSP {M}` (`M, N` nonempty). -/
theorem isFinitelyBased_prod_iff_left_of_mem_classHSP {M N : Type w}
    [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N]
    (hN : Bundled.of (c := L.Structure) N ∈
      classHSP ({Bundled.of (c := L.Structure) M} : Set (Bundled.{w} L.Structure))) :
    IsFinitelyBased L (M × N) ↔ IsFinitelyBased L M := by
  rw [isFinitelyBased_def, isFinitelyBased_def, finEqTheory_prod_eq_left_of_mem_classHSP hN]

/-- `L`-isomorphic structures have identical finitary equational theories. -/
theorem Equiv.finEqTheory_eq {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : finEqTheory L M = finEqTheory L N := by
  ext eq; simp only [mem_finEqTheory_iff]; exact e.satisfiesEquation_iff

/-- Finite basability is invariant under `L`-isomorphism. -/
theorem Equiv.isFinitelyBased_iff {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    (e : M ≃[L] N) : IsFinitelyBased L M ↔ IsFinitelyBased L N := by
  rw [isFinitelyBased_def, isFinitelyBased_def, e.finEqTheory_eq]

/-- Universe lifting preserves the finitary equational theory of any `L`-structure. -/
@[simp] theorem finEqTheory_ulift (M : Type w) [L.Structure M] :
    finEqTheory L (ULift.{w'} M) = finEqTheory L M := (Equiv.ulift L M).finEqTheory_eq

/-- Universe lifting preserves finite basability of any `L`-structure. -/
@[simp] theorem isFinitelyBased_ulift_iff (M : Type w) [L.Structure M] :
    IsFinitelyBased L (ULift.{w'} M) ↔ IsFinitelyBased L M := (Equiv.ulift L M).isFinitelyBased_iff

end ProductsAndAbsorption

/-! ### Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

/-- The set `ringFinEquations` of eight minimal ring axioms is finite. -/
theorem ringFinEquations_finite : ringFinEquations.Finite := by
  have : Finite RingEquationalAxiom :=
    Finite.of_injective (f := fun
      | .addAssoc => (0 : Fin 8) | .zeroAdd => 1 | .negAddCancel => 2 | .mulAssoc => 3
      | .oneMul => 4 | .mulOne => 5 | .leftDistrib => 6 | .rightDistrib => 7)
      (by intro a b h; cases a <;> cases b <;> simp_all)
  rw [ringFinEquations_def]; exact Set.finite_range _

/-- The set `commRingFinEquations` of nine commutative ring axioms is finite. -/
theorem commRingFinEquations_finite : commRingFinEquations.Finite :=
  ringFinEquations_finite.insert _

/-- `ringFinEquations` is an equational basis for `finEquationalTheory ringClass.{w}`. -/
theorem isBasisFor_ringFinEquations :
    IsBasisFor ringFinEquations (finEquationalTheory ringClass.{w}) := by
  rw [ringClass_def]; exact isBasisFor_finEquationalTheory_modelsFinEquations.{0, 0, w} _

/-- **Positive basis witness**: `commRingFinEquations` is an equational basis for
`finEquationalTheory commRingClass.{w}`. -/
theorem isBasisFor_commRingFinEquations :
    IsBasisFor commRingFinEquations (finEquationalTheory commRingClass.{w}) := by
  rw [commRingClass_def]; exact isBasisFor_finEquationalTheory_modelsFinEquations.{0, 0, w} _

/-- The equational theory of associative unital rings is finitely based. -/
theorem isFinitelyBasedTheory_ringClass :
    IsFinitelyBasedTheory (finEquationalTheory ringClass.{w}) :=
  isBasisFor_ringFinEquations.isFinitelyBasedTheory ringFinEquations_finite

/-- **Positive finite-basis witness**: the equational theory of commutative rings is finitely
based. -/
theorem isFinitelyBasedTheory_commRingClass :
    IsFinitelyBasedTheory (finEquationalTheory commRingClass.{w}) :=
  isBasisFor_commRingFinEquations.isFinitelyBasedTheory commRingFinEquations_finite

/-- `FreeAlgebra commRingClass.{0} ℕ` is a nontrivial commutative ring. -/
theorem nontrivial_freeAlgebra_commRingClass_nat :
    Nontrivial (FreeAlgebra commRingClass.{0} ℕ) := by
  refine ⟨⟨FreeAlgebra.quotMk _ _ 0, FreeAlgebra.quotMk _ _ 1, fun h ↦ ?_⟩⟩
  have h01 : (0 : ℤ) = 1 := congrArg ULift.down <|
    (equationalCongruence_rel.mp (FreeAlgebra.quotMk_eq_iff.mp h)) uliftIntBundled.{0}
      uliftIntBundled_mem_commRingClass (fun _ ↦ ULift.up (0 : ℤ))
  omega

/-- **Positive algebra witness**: `FreeAlgebra commRingClass.{0} ℕ` is a nontrivial finitely based
`Language.ring`-structure. -/
theorem isFinitelyBased_freeAlgebra_commRingClass_nat :
    IsFinitelyBased Language.ring (FreeAlgebra commRingClass.{0} ℕ) :=
  (isFinitelyBased_freeAlgebra_nat_iff commRingClass.{0}).mpr isFinitelyBasedTheory_commRingClass

/-- **Negative basis witness**: `ringFinEquations` is not an equational basis for
`finEqTheory Language.ring ℤ`, since `Matrix (Fin 2) (Fin 2) ℤ` models `ringFinEquations` while
failing multiplicative commutativity. -/
theorem not_isBasisFor_ringFinEquations_int :
    let _ := FirstOrder.Ring.compatibleRingOfRing ℤ
    ¬ IsBasisFor ringFinEquations (finEqTheory Language.ring ℤ) := by
  intro _ hbasis
  have hcomm := hbasis.2 ⟨2, ringMulCommLHS, ringMulCommRHS⟩ int_satisfiesEquation_mul_comm
  let _ := FirstOrder.Ring.compatibleRingOfRing (Matrix (Fin 2) (Fin 2) ℤ)
  have hmat : Bundled.of (c := Language.ring.Structure) (Matrix (Fin 2) (Fin 2) ℤ) ∈
      modelsFinEquations.{0, 0, 0} ringFinEquations := by
    rw [← ringClass_def, mem_ringClass_iff]
    exact ⟨(inferInstance : Ring (Matrix (Fin 2) (Fin 2) ℤ)), rfl⟩
  exact not_matrix_int_satisfiesEquation_mul_comm
    (hcomm.sound (mem_modelsFinEquations_iff.mp hmat))

/-- Algebraic language with a single function symbol of every finite arity `n : ℕ`. -/
def natArityLanguage : Language.{0, 0} := ⟨fun _ ↦ PUnit, fun _ ↦ PEmpty⟩

/-- `natArityLanguage` is an algebraic language. -/
instance instIsAlgebraicNatArityLanguage : natArityLanguage.IsAlgebraic :=
  fun _ ↦ (inferInstance : IsEmpty PEmpty)

/-- The unique `n`-ary function symbol of `natArityLanguage`. -/
def natAritySymb (n : ℕ) : natArityLanguage.Functions n := PUnit.unit

/-- Nullary constant term in `natArityLanguage`. -/
def natArityConstZero (α : Type*) : natArityLanguage.Term α :=
  Term.func (l := 0) (natAritySymb 0) Fin.elim0

/-- Definitional equality for `natArityConstZero`. -/
theorem natArityConstZero_def (α : Type*) :
    natArityConstZero α = Term.func (l := 0) (natAritySymb 0) Fin.elim0 := rfl

/-- Collapsing identities `f_n(x₀, …, x_{n-1}) ≈ f_0()` over `natArityLanguage`. -/
def natArityCollapseEquations : Set natArityLanguage.FinEquation :=
  Set.range fun n : ℕ ↦
    (⟨n, Term.func (natAritySymb n) Term.var, natArityConstZero (Fin n)⟩ :
      natArityLanguage.FinEquation)

/-- Definitional equality for `natArityCollapseEquations`. -/
theorem natArityCollapseEquations_def :
    natArityCollapseEquations = Set.range fun n : ℕ ↦
      (⟨n, Term.func (natAritySymb n) Term.var, natArityConstZero (Fin n)⟩ :
        natArityLanguage.FinEquation) := rfl

/-- The equational theory cut out by `natArityCollapseEquations`. -/
def natArityCollapseTheory : Set natArityLanguage.FinEquation :=
  finEquationalTheory (modelsFinEquations.{0, 0, 0} natArityCollapseEquations)

/-- Definitional equality for `natArityCollapseTheory`. -/
theorem natArityCollapseTheory_def :
    natArityCollapseTheory =
      finEquationalTheory (modelsFinEquations.{0, 0, 0} natArityCollapseEquations) := rfl

@[instance_reducible]
private def natArityBoolStruct : natArityLanguage.Structure Bool :=
  ⟨fun _ _ ↦ false, fun r ↦ PEmpty.elim r⟩

private lemma natArityBoolStruct_models :
    @Bundled.of natArityLanguage.Structure Bool natArityBoolStruct ∈
      modelsFinEquations.{0, 0, 0} natArityCollapseEquations := by
  let _ : natArityLanguage.Structure Bool := natArityBoolStruct
  rw [mem_modelsFinEquations_iff]; rintro _ ⟨n, rfl⟩; rw [satisfiesEquation_iff]; intro _; rfl

@[instance_reducible]
private def natArityFinStruct (m : ℕ) : natArityLanguage.Structure (Fin (m + 3)) :=
  ⟨fun {r} _ x ↦ if h : r = m + 3 then if Function.Injective (h ▸ x) then 1 else 0 else 0,
   fun r ↦ PEmpty.elim r⟩

private lemma natArityFinStruct_funMap_eq (m r : ℕ) (f : natArityLanguage.Functions r)
    (x : Fin r → Fin (m + 3)) :
    @Structure.funMap natArityLanguage (Fin (m + 3)) (natArityFinStruct m) r f x =
      if h : r = m + 3 then if Function.Injective (h ▸ x) then 1 else 0 else 0 := rfl

private lemma natArityFinStruct_realize_func_eq_zero {k d : ℕ} (hdk : d ≤ k)
    {n : ℕ} (f : natArityLanguage.Functions n) (ts : Fin n → natArityLanguage.Term (Fin d))
    (v : Fin d → Fin (k + 3)) :
    @Term.realize natArityLanguage (Fin (k + 3)) (natArityFinStruct k) (Fin d) v
        (Term.func f ts) = 0 := by
  let _ : natArityLanguage.Structure (Fin (k + 3)) := natArityFinStruct k
  rw [Term.realize_func, natArityFinStruct_funMap_eq]
  split_ifs with hr hinj
  · exfalso; subst hr
    let g : Fin (k + 3) → Fin (k + 3) := fun i ↦ (ts i).realize v
    let S : Finset (Fin (k + 3)) := Finset.univ.image v ∪ {0, 1}
    have hsub : Finset.univ.image g ⊆ S := by
      intro y hy; rw [Finset.mem_image] at hy; obtain ⟨j, _, rfl⟩ := hy; dsimp only [g]
      cases ts j with
      | var a => exact Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ a))
      | func g' us =>
        rw [Term.realize_func, natArityFinStruct_funMap_eq]; split_ifs <;> simp [S]
    have hcard_g : (Finset.univ.image g).card = k + 3 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hcard_S : S.card ≤ k + 2 := (Finset.card_union_le _ _).trans <|
      (Nat.add_le_add Finset.card_image_le Finset.card_le_two).trans <| by
        rw [Finset.card_univ, Fintype.card_fin]; exact Nat.add_le_add_right hdk 2
    have hle : k + 3 ≤ k + 2 := hcard_g ▸ (Finset.card_le_card hsub).trans hcard_S
    omega
  · rfl
  · rfl

private lemma natArityFinStruct_satisfies_of_le {k : ℕ} {e : natArityLanguage.FinEquation}
    (he : e ∈ natArityCollapseTheory) (hle : e.1 ≤ k) :
    @SatisfiesEquation natArityLanguage (Fin (k + 3)) (natArityFinStruct k) (Fin e.1)
      e.2.1 e.2.2 := by
  let _ : natArityLanguage.Structure (Fin (k + 3)) := natArityFinStruct k
  rcases e with ⟨d, t₁, t₂⟩; dsimp only at hle ⊢
  have hbool : @SatisfiesEquation natArityLanguage Bool natArityBoolStruct (Fin d) t₁ t₂ :=
    (mem_finEquationalTheory_iff.mp he) _ natArityBoolStruct_models
  cases t₁ with
  | var i => cases t₂ with
    | var j =>
      let _ : natArityLanguage.Structure Bool := natArityBoolStruct
      have hij : i = j := by
        simpa only [Term.realize_var, decide_true, decide_eq_true_eq] using
          (satisfiesEquation_iff.mp hbool) (fun a ↦ decide (a = j))
      subst hij; exact SatisfiesEquation.refl _ _
    | func _ _ =>
      let _ : natArityLanguage.Structure Bool := natArityBoolStruct
      have htf : (true : Bool) = false := (satisfiesEquation_iff.mp hbool) (fun _ ↦ true)
      exact Bool.noConfusion htf
  | func f₁ ts₁ => cases t₂ with
    | var _ =>
      let _ : natArityLanguage.Structure Bool := natArityBoolStruct
      have hft : (false : Bool) = true := (satisfiesEquation_iff.mp hbool) (fun _ ↦ true)
      exact Bool.noConfusion hft
    | func f₂ ts₂ =>
      rw [satisfiesEquation_iff]; intro v
      rw [natArityFinStruct_realize_func_eq_zero hle f₁ ts₁ v,
        natArityFinStruct_realize_func_eq_zero hle f₂ ts₂ v]

/-- **Negative bounded-variable witness**: `natArityCollapseTheory` admits no equational basis in
any uniformly bounded number of variables. -/
theorem not_isBoundedVarBased_natArityCollapseTheory :
    ¬ IsBoundedVarBased natArityCollapseTheory := by
  rintro ⟨k, E, hEk, hEbasis⟩
  let _ : natArityLanguage.Structure (Fin (k + 3)) := natArityFinStruct k
  have hmod : ∀ e ∈ E, SatisfiesEquation (Fin (k + 3)) e.2.1 e.2.2 :=
    fun e he ↦ natArityFinStruct_satisfies_of_le (hEbasis.1 he) (hEk e he)
  let e₀ : natArityLanguage.FinEquation :=
    ⟨k + 3, Term.func (natAritySymb (k + 3)) Term.var, natArityConstZero (Fin (k + 3))⟩
  have he₀ : e₀ ∈ natArityCollapseTheory :=
    subset_finEquationalTheory_modelsFinEquations natArityCollapseEquations ⟨k + 3, rfl⟩
  have h10 := satisfiesEquation_iff.mp ((hEbasis.2 e₀ he₀).sound hmod) id
  have hlhs : (Term.func (natAritySymb (k + 3)) Term.var :
      natArityLanguage.Term (Fin (k + 3))).realize id = (1 : Fin (k + 3)) := by
    rw [Term.realize_func, natArityFinStruct_funMap_eq]
    simp only [↓reduceDIte, Term.realize_var, id_eq]
    exact ite_eq_left_iff.mpr fun h ↦ (h fun _ _ h' ↦ h').elim
  have hrhs : (natArityConstZero (Fin (k + 3))).realize (id : Fin (k + 3) → Fin (k + 3)) = 0 := by
    rw [natArityConstZero_def, Term.realize_func, natArityFinStruct_funMap_eq]; simp
  rw [hlhs, hrhs] at h10
  have hval := congrArg Fin.val h10; simp at hval

/-- **Negative finite-basis witness**: `natArityCollapseTheory` is not finitely based. -/
theorem not_isFinitelyBasedTheory_natArityCollapseTheory :
    ¬ IsFinitelyBasedTheory natArityCollapseTheory :=
  not_isFinitelyBasedTheory_of_not_isBoundedVarBased not_isBoundedVarBased_natArityCollapseTheory

/-- The countably generated free algebra of `natArityCollapseEquations` is nontrivial. -/
theorem nontrivial_freeAlgebra_natArityCollapse :
    Nontrivial (FreeAlgebra (modelsFinEquations.{0, 0, 0} natArityCollapseEquations) ℕ) := by
  refine ⟨⟨FreeAlgebra.quotMk _ _ (Term.var 0),
    FreeAlgebra.quotMk _ _ (natArityConstZero ℕ), fun h ↦ ?_⟩⟩
  let _ : natArityLanguage.Structure Bool := natArityBoolStruct
  have htf : (true : Bool) = false :=
    ((equationalCongruence_rel.mp (FreeAlgebra.quotMk_eq_iff.mp h)) _ natArityBoolStruct_models)
      (fun _ ↦ true)
  exact Bool.noConfusion htf

/-- **Negative algebra witness**: `FreeAlgebra (modelsFinEquations natArityCollapseEquations) ℕ`
is a nontrivial algebra that is not finitely based. -/
theorem not_isFinitelyBased_freeAlgebra_natArityCollapse :
    ¬ IsFinitelyBased natArityLanguage
      (FreeAlgebra (modelsFinEquations.{0, 0, 0} natArityCollapseEquations) ℕ) := by
  rw [isFinitelyBased_freeAlgebra_nat_iff]; exact not_isFinitelyBasedTheory_natArityCollapseTheory

end Witnesses

end FirstOrder.Language
