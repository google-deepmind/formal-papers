module

public import PaperLib.ModelTheory.MultiSorted.ElementaryMap
public import PaperLib.ModelTheory.MultiSorted.WithConstants

/-!
# Multi-Sorted Flat, Quantifier-Free, and Elementary Diagrams

This module defines the flat (`flatDiagram`), quantifier-free (`qfreeDiagram`), and elementary
(`elementaryDiagram`) diagrams of multi-sorted first-order structures over an arbitrary sort type
`S : Type w` (allowing empty sort carriers unconditionally), and establishes the canonical
bijections between diagram models and structure embeddings or elementary embeddings.

## Main declarations

- `FirstOrder.MSLanguage.selfExpansion`: canonical `L[[M]]`-expansion of an `L`-structure `M`
  naming every element of `M` by itself.
- `FirstOrder.MSLanguage.flatDiagram`, `FirstOrder.MSLanguage.qfreeDiagram`,
  `FirstOrder.MSLanguage.qfreeDiagram_subset_elementaryDiagram`,
  `FirstOrder.MSLanguage.elementaryDiagram`: flat, quantifier-free, and elementary diagrams of a
  multi-sorted `L`-structure in `L[[A]]`.
- `FirstOrder.MSLanguage.embeddingEquivModelsFlatDiagram`,
  `FirstOrder.MSLanguage.embeddingEquivModelsQfreeDiagram`,
  `FirstOrder.MSLanguage.elementaryEmbeddingEquivModelsElementaryDiagram`: canonical bijections
  between `L`-embeddings (resp. elementary embeddings) `A → N` and `L[[A]]`-expansions of `N`
  modeling `flatDiagram` / `qfreeDiagram` (resp. `elementaryDiagram`).
-/

@[expose] public section

section DiagramsAndEmbeddings

/- Explicit universe variables parameterize symbol, sort, and structure carrier universes. -/
universe u v w w₁ w₂

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

variable (L) in
/-- Canonical `L[[M]]`-expansion of an `L`-structure `M` naming every element of `M` by itself. -/
@[instance_reducible] def selfExpansion (M : S → Type w₁) [L.MSStructure M] :
    L[[M]].MSStructure M :=
  MSStructure.withConstants (L := L) (fun _ x ↦ x)

variable (L) in
/-- Definitional unfolding of `selfExpansion`. -/
lemma selfExpansion_def (M : S → Type w₁) [L.MSStructure M] :
    selfExpansion L M = MSStructure.withConstants (L := L) (fun _ x ↦ x) := rfl

variable (L) in
/-- The *flat diagram* $\mathrm{fdiag}_L(A)$ of a multi-sorted `L`-structure `A`: the set of all
`L[[A]]`-sentences whose translation in `L.MSFormula A` via `MSSentence.constantsVarsEquiv` is a
flat literal and holds in `A` under the identity valuation. -/
def flatDiagram (A : S → Type w₁) [L.MSStructure A] : L[[A]].MSTheory :=
  { σ : L[[A]].MSSentence | (MSSentence.constantsVarsEquiv σ).IsFlatLiteral ∧
      @MSSentence.Realize S L[[A]] A (selfExpansion L A) σ }

variable (L) in
/-- Definitional unfolding of `flatDiagram`. -/
lemma flatDiagram_def (A : S → Type w₁) [L.MSStructure A] :
    flatDiagram L A = { σ : L[[A]].MSSentence | (MSSentence.constantsVarsEquiv σ).IsFlatLiteral ∧
      @MSSentence.Realize S L[[A]] A (selfExpansion L A) σ } := rfl

/-- Membership characterization for `flatDiagram`. -/
@[simp, grind =] lemma mem_flatDiagram_iff {A : S → Type w₁} [L.MSStructure A]
    {σ : L[[A]].MSSentence} :
    σ ∈ flatDiagram L A ↔
      (MSSentence.constantsVarsEquiv σ).IsFlatLiteral ∧
        @MSSentence.Realize S L[[A]] A (selfExpansion L A) σ := Iff.rfl

variable (L) in
/-- The *quantifier-free diagram* $\mathrm{diag}_L(A)$ of a multi-sorted `L`-structure `A`: the set
of all quantifier-free `L[[A]]`-sentences satisfied by `A` in `selfExpansion L A`. -/
def qfreeDiagram (A : S → Type w₁) [L.MSStructure A] : L[[A]].MSTheory :=
  { σ : L[[A]].MSSentence | σ.IsQF ∧ @MSSentence.Realize S L[[A]] A (selfExpansion L A) σ }

variable (L) in
/-- Definitional unfolding of `qfreeDiagram`. -/
lemma qfreeDiagram_def (A : S → Type w₁) [L.MSStructure A] :
    qfreeDiagram L A = { σ : L[[A]].MSSentence |
      σ.IsQF ∧ @MSSentence.Realize S L[[A]] A (selfExpansion L A) σ } := rfl

/-- Membership characterization for `qfreeDiagram`. -/
@[simp, grind =] lemma mem_qfreeDiagram_iff {A : S → Type w₁} [L.MSStructure A]
    {σ : L[[A]].MSSentence} :
    σ ∈ qfreeDiagram L A ↔
      σ.IsQF ∧ @MSSentence.Realize S L[[A]] A (selfExpansion L A) σ := Iff.rfl

variable (L) in
/-- The *elementary diagram* $\mathrm{eldiag}_L(M)$ of a multi-sorted `L`-structure `M`: the
complete `L[[M]]`-theory of `M` in `selfExpansion L M`. -/
def elementaryDiagram (M : S → Type w₁) [L.MSStructure M] : L[[M]].MSTheory :=
  @completeTheory S L[[M]] M (selfExpansion L M)

variable (L) in
/-- Definitional unfolding of `elementaryDiagram`. -/
lemma elementaryDiagram_def (M : S → Type w₁) [L.MSStructure M] :
    elementaryDiagram L M = @completeTheory S L[[M]] M (selfExpansion L M) := rfl

/-- Membership characterization for `elementaryDiagram`. -/
@[simp, grind =] lemma mem_elementaryDiagram_iff {M : S → Type w₁} [L.MSStructure M]
    {σ : L[[M]].MSSentence} :
    σ ∈ elementaryDiagram L M ↔ @MSSentence.Realize S L[[M]] M (selfExpansion L M) σ := Iff.rfl

/-- Free-variable relabeling preserves and reflects quantifier-freeness of bounded formulas. -/
lemma MSBoundedFormula.isQF_relabelFree_iff {L' : MSLanguage.{u, v, w} S}
    {α β : S → Type*} {Γ : List S} (g : ∀ ⦃s⦄, α s → β s) (φ : L'.MSBoundedFormula α Γ) :
    (φ.relabelFree g).IsQF ↔ φ.IsQF :=
  MSBoundedFormula.isQF_mapVars_iff _ φ

/-- `MSBoundedFormula.constantsVarsEquiv` preserves and reflects quantifier-freeness. -/
lemma MSBoundedFormula.isQF_constantsVarsEquiv_iff {α β : S → Type*} {Γ : List S}
    (φ : L[[α]].MSBoundedFormula β Γ) :
    (MSBoundedFormula.constantsVarsEquiv φ).IsQF ↔ φ.IsQF := by
  induction φ with
  | falsum | equal _ _ => rfl
  | rel R _ => cases R with | inl _ => rfl | inr e => exact e.elim
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [MSBoundedFormula.constantsVarsEquiv_apply] at ih₁ ih₂ ⊢
    simp only [MSBoundedFormula.constantsToVars_imp, MSBoundedFormula.isQF_iff,
      MSBoundedFormula.isQFBool_imp, Bool.and_eq_true]
    exact and_congr ih₁ ih₂
  | all _ _ => rfl

/-- `MSBoundedFormula.varsToConstants` preserves and reflects quantifier-freeness. -/
lemma MSBoundedFormula.isQF_varsToConstants_iff {α β : S → Type*} {Γ : List S}
    (ψ : L.MSBoundedFormula (fun r ↦ α r ⊕ β r) Γ) :
    (MSBoundedFormula.varsToConstants (L := L) ψ).IsQF ↔ ψ.IsQF := by
  rw [← MSBoundedFormula.isQF_constantsVarsEquiv_iff, MSBoundedFormula.constantsVarsEquiv_apply,
    MSBoundedFormula.constantsToVars_varsToConstants]

/-- `MSSentence.constantsVarsEquiv` preserves and reflects quantifier-freeness. -/
lemma MSSentence.isQF_constantsVarsEquiv_iff {α : S → Type*} (σ : L[[α]].MSSentence) :
    (MSSentence.constantsVarsEquiv σ).IsQF ↔ σ.IsQF :=
  (MSBoundedFormula.isQF_relabelFree_iff _ _).trans
    (MSBoundedFormula.isQF_constantsVarsEquiv_iff σ)

/-- The flat diagram of `A` is contained in the quantifier-free diagram of `A`. -/
lemma flatDiagram_subset_qfreeDiagram (A : S → Type w₁) [L.MSStructure A] :
    flatDiagram L A ⊆ qfreeDiagram L A :=
  fun σ ⟨hlit, h⟩ ↦ ⟨(MSSentence.isQF_constantsVarsEquiv_iff σ).mp hlit.isQF, h⟩

/-- The quantifier-free diagram of `A` is contained in the elementary diagram of `A`. -/
lemma qfreeDiagram_subset_elementaryDiagram (A : S → Type w₁) [L.MSStructure A] :
    qfreeDiagram L A ⊆ elementaryDiagram L A :=
  fun _ ⟨_, h⟩ ↦ h

/-- An `L`-embedding `f : A ↪[L] N` induces satisfaction of `qfreeDiagram L A` in `N` expanded by
`f`. -/
theorem Embedding.models_qfreeDiagram {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] (f : A ↪[L] N) :
    @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f) (qfreeDiagram L A) := by
  intro σ ⟨hQF, hA⟩
  rw [← MSSentence.realize_constantsVarsEquiv (L := L) f σ]
  rw [selfExpansion_def, ← MSSentence.realize_constantsVarsEquiv (L := L) (fun _ x ↦ x) σ] at hA
  have hQF' : (MSSentence.constantsVarsEquiv σ).IsQF :=
    (MSSentence.isQF_constantsVarsEquiv_iff σ).mpr hQF
  have heq := f.realize_of_isQF hQF' (fun _ x ↦ x) BVar.elimNil
  rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ f s (BVar.elimNil u))] at heq
  exact heq.mpr hA

/-- An `L`-embedding `f : A ↪[L] N` induces satisfaction of `flatDiagram L A` in `N` expanded by
`f`. -/
theorem Embedding.models_flatDiagram {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] (f : A ↪[L] N) :
    @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f) (flatDiagram L A) :=
  fun σ hσ ↦ f.models_qfreeDiagram σ (flatDiagram_subset_qfreeDiagram A hσ)

/-- Satisfaction of `flatDiagram L A` in `N` expanded by `f` transfers every flat literal holding
in `A` to `N` along `f`. -/
lemma realize_of_models_flatDiagram {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] {f : ∀ s, A s → N s}
    (hmod : @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f) (flatDiagram L A))
    {φ : L.MSFormula A} (hlit : φ.IsFlatLiteral) (hA : φ.Realize (M := A) (fun _ z ↦ z)) :
    φ.Realize (M := N) f := by
  let σ : L[[A]].MSSentence := MSSentence.constantsVarsEquiv.symm φ
  have hσ_lit : (MSSentence.constantsVarsEquiv σ).IsFlatLiteral := by
    rwa [_root_.Equiv.apply_symm_apply]
  have hσ_A : @MSSentence.Realize S L[[A]] A (selfExpansion L A) σ := by
    rwa [selfExpansion_def, ← MSSentence.realize_constantsVarsEquiv (L := L) (fun _ z ↦ z) σ,
      _root_.Equiv.apply_symm_apply]
  have hN := hmod σ ⟨hσ_lit, hσ_A⟩
  rwa [← MSSentence.realize_constantsVarsEquiv (L := L) f σ,
    _root_.Equiv.apply_symm_apply] at hN

/-- Satisfaction of `flatDiagram L A` in `N` expanded by `f : ∀ s, A s → N s` constructs an
`L`-embedding `A ↪[L] N` with underlying map `f`. -/
def embeddingOfModelsFlatDiagram {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] (f : ∀ s, A s → N s)
    (hmod : @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f)
      (flatDiagram L A)) : A ↪[L] N where
  toEmbedding s :=
    { toFun := f s
      inj' := fun x y hxy ↦ by
        by_contra hne
        exact realize_of_models_flatDiagram hmod
          (φ := ∼(.equal (.var (Sum.inl x)) (.var (Sum.inl y))))
          (Or.inr ⟨_, Or.inl ⟨s, Sum.inl x, Sum.inl y, rfl⟩, rfl⟩) hne hxy }
  map_fun' {n σ_ar s} fn xs :=
    (realize_of_models_flatDiagram hmod
      (φ := .equal (.func fn (fun i ↦ .var (Sum.inl (xs i))))
        (.var (Sum.inl (MSStructure.funMap fn xs))))
      (Or.inl (Or.inr (Or.inr ⟨n, σ_ar, s, fn, fun i ↦ Sum.inl (xs i), _, rfl⟩))) rfl).symm
  map_rel' {n σ_ar} R xs :=
    ⟨fun hN ↦ by
      by_contra hnA
      exact realize_of_models_flatDiagram hmod
        (φ := ∼(.rel R (fun i ↦ .var (Sum.inl (xs i)))))
        (Or.inr ⟨_, Or.inr (Or.inl ⟨n, σ_ar, R, fun i ↦ Sum.inl (xs i), rfl⟩), rfl⟩) hnA hN,
     fun hA ↦ realize_of_models_flatDiagram hmod
      (φ := .rel R (fun i ↦ .var (Sum.inl (xs i))))
      (Or.inl (Or.inr (Or.inl ⟨n, σ_ar, R, fun i ↦ Sum.inl (xs i), rfl⟩))) hA⟩

/-- Underlying sort-indexed function of `embeddingOfModelsFlatDiagram`. -/
lemma embeddingOfModelsFlatDiagram_def {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] (f : ∀ s, A s → N s)
    (hmod : @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f) (flatDiagram L A)) :
    (embeddingOfModelsFlatDiagram f hmod : ∀ s, A s → N s) = f := rfl

/-- Evaluation of `embeddingOfModelsFlatDiagram` on an element `x : A s`. -/
@[simp, grind =] lemma embeddingOfModelsFlatDiagram_apply {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] (f : ∀ s, A s → N s)
    (hmod : @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f) (flatDiagram L A))
    (s : S) (x : A s) :
    embeddingOfModelsFlatDiagram f hmod s x = f s x := rfl

/-- In any `L`-structure `N` expanded by `f : ∀ s, A s → N s`, `N` models `flatDiagram L A` if and
only if `N` models `qfreeDiagram L A`. -/
theorem models_flatDiagram_iff_models_qfreeDiagram {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] (f : ∀ s, A s → N s) :
    @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f) (flatDiagram L A) ↔
      @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f) (qfreeDiagram L A) :=
  ⟨fun h ↦ (embeddingOfModelsFlatDiagram f h).models_qfreeDiagram,
    fun h σ hσ ↦ h σ (flatDiagram_subset_qfreeDiagram A hσ)⟩

/-- Satisfaction of `qfreeDiagram L A` in `N` expanded by `f : ∀ s, A s → N s` constructs an
`L`-embedding `A ↪[L] N` with underlying map `f`. -/
def embeddingOfModelsQfreeDiagram {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] (f : ∀ s, A s → N s)
    (hmod : @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f)
      (qfreeDiagram L A)) : A ↪[L] N :=
  embeddingOfModelsFlatDiagram f ((models_flatDiagram_iff_models_qfreeDiagram f).mpr hmod)

/-- Definitional unfolding of `embeddingOfModelsQfreeDiagram`. -/
lemma embeddingOfModelsQfreeDiagram_def {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] (f : ∀ s, A s → N s)
    (hmod : @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f)
      (qfreeDiagram L A)) :
    embeddingOfModelsQfreeDiagram f hmod =
      embeddingOfModelsFlatDiagram f ((models_flatDiagram_iff_models_qfreeDiagram f).mpr hmod) :=
  rfl

/-- Evaluation of `embeddingOfModelsQfreeDiagram` on an element `x : A s`. -/
@[simp, grind =] lemma embeddingOfModelsQfreeDiagram_apply {A : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure A] [L.MSStructure N] (f : ∀ s, A s → N s)
    (hmod : @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f)
      (qfreeDiagram L A)) (s : S) (x : A s) :
    embeddingOfModelsQfreeDiagram f hmod s x = f s x := rfl

/-- Canonical bijection between `L`-embeddings `A ↪[L] N` and maps `f : ∀ s, A s → N s` whose
constant expansion models `flatDiagram L A`. -/
@[simps] def embeddingEquivModelsFlatDiagram (A : S → Type w₁) (N : S → Type w₂)
    [L.MSStructure A] [L.MSStructure N] :
    (A ↪[L] N) ≃ { f : ∀ s, A s → N s //
      @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f) (flatDiagram L A) } where
  toFun f := ⟨f, f.models_flatDiagram⟩
  invFun f := embeddingOfModelsFlatDiagram f.val f.property
  left_inv f := by ext s x; rfl
  right_inv f := Subtype.ext rfl

/-- Canonical bijection between `L`-embeddings `A ↪[L] N` and maps `f : ∀ s, A s → N s` whose
constant expansion models `qfreeDiagram L A`. -/
@[simps] def embeddingEquivModelsQfreeDiagram (A : S → Type w₁) (N : S → Type w₂)
    [L.MSStructure A] [L.MSStructure N] :
    (A ↪[L] N) ≃ { f : ∀ s, A s → N s //
      @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f) (qfreeDiagram L A) } where
  toFun f := ⟨f, f.models_qfreeDiagram⟩
  invFun f := embeddingOfModelsQfreeDiagram f.val f.property
  left_inv f := by ext s x; rfl
  right_inv f := Subtype.ext rfl

/-- An elementary embedding `f : M ↪ₑ[L] N` induces satisfaction of `elementaryDiagram L M` in `N`
expanded by `f`. -/
theorem ElementaryEmbedding.models_elementaryDiagram {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (f : M ↪ₑ[L] N) :
    @MSTheory.Models S L[[M]] N (MSStructure.withConstants (L := L) f)
      (elementaryDiagram L M) := by
  intro σ hσ
  rw [← MSSentence.realize_constantsVarsEquiv (L := L) f σ]
  rw [mem_elementaryDiagram_iff, selfExpansion_def,
    ← MSSentence.realize_constantsVarsEquiv (L := L) (fun _ x ↦ x) σ] at hσ
  exact (f.map_formula (MSSentence.constantsVarsEquiv σ) (fun _ x ↦ x)).mpr hσ

/-- Satisfaction of `elementaryDiagram L M` in `N` expanded by `f : ∀ s, M s → N s` constructs an
elementary embedding `M ↪ₑ[L] N` with underlying map `f`. -/
def elementaryEmbeddingOfModelsElementaryDiagram {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] (f : ∀ s, M s → N s)
    (hmod : @MSTheory.Models S L[[M]] N (MSStructure.withConstants (L := L) f)
      (elementaryDiagram L M)) : M ↪ₑ[L] N where
  toFun := f
  map_formula' {Δ} φ v := by
    let σ : L[[M]].MSSentence :=
      MSSentence.constantsVarsEquiv.symm (φ.relabelFree fun ⦃s⦄ u ↦ v s u)
    have hM : @MSSentence.Realize S L[[M]] M (selfExpansion L M) σ ↔ φ.Realize v := by
      rw [selfExpansion_def, ← MSSentence.realize_constantsVarsEquiv (L := L) (fun _ x ↦ x) σ,
        _root_.Equiv.apply_symm_apply]
      exact MSBoundedFormula.realize_relabelFree
    have hN : @MSSentence.Realize S L[[M]] N (MSStructure.withConstants (L := L) f) σ ↔
        φ.Realize (fun s u ↦ f s (v s u)) := by
      rw [← MSSentence.realize_constantsVarsEquiv (L := L) f σ, _root_.Equiv.apply_symm_apply]
      exact MSBoundedFormula.realize_relabelFree
    refine ⟨fun h ↦ ?_, fun h ↦ hN.mp (hmod σ (hM.mpr h))⟩
    by_contra hnM
    have hnegM : @MSSentence.Realize S L[[M]] M (selfExpansion L M) (∼σ) := fun h' ↦ hnM (hM.mp h')
    have hnegN : @MSSentence.Realize S L[[M]] N (MSStructure.withConstants (L := L) f) (∼σ) :=
      hmod (∼σ) hnegM
    exact hnegN (hN.mpr h)

/-- Underlying sort-indexed function of `elementaryEmbeddingOfModelsElementaryDiagram`. -/
lemma elementaryEmbeddingOfModelsElementaryDiagram_def
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (f : ∀ s, M s → N s)
    (hmod : @MSTheory.Models S L[[M]] N (MSStructure.withConstants (L := L) f)
      (elementaryDiagram L M)) :
    (elementaryEmbeddingOfModelsElementaryDiagram f hmod : ∀ s, M s → N s) = f := rfl

/-- Evaluation of `elementaryEmbeddingOfModelsElementaryDiagram` on an element `x : M s`. -/
@[simp, grind =] lemma elementaryEmbeddingOfModelsElementaryDiagram_apply
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (f : ∀ s, M s → N s)
    (hmod : @MSTheory.Models S L[[M]] N (MSStructure.withConstants (L := L) f)
      (elementaryDiagram L M)) (s : S) (x : M s) :
    elementaryEmbeddingOfModelsElementaryDiagram f hmod s x = f s x := rfl

/-- Canonical bijection between elementary embeddings `M ↪ₑ[L] N` and maps `f : ∀ s, M s → N s`
whose constant expansion models `elementaryDiagram L M`. -/
@[simps] def elementaryEmbeddingEquivModelsElementaryDiagram (M : S → Type w₁) (N : S → Type w₂)
    [L.MSStructure M] [L.MSStructure N] :
    (M ↪ₑ[L] N) ≃ { f : ∀ s, M s → N s //
      @MSTheory.Models S L[[M]] N (MSStructure.withConstants (L := L) f)
        (elementaryDiagram L M) } where
  toFun f := ⟨f, f.models_elementaryDiagram⟩
  invFun f := elementaryEmbeddingOfModelsElementaryDiagram f.val f.property
  left_inv f := by ext s x; rfl
  right_inv f := Subtype.ext rfl

/-- An `L`-structure `N` expanded by `f : ∀ s, A s → N s` models
`(L.lhomWithConstants A).onTheory T ∪ flatDiagram L A` if and only if `N ⊨ T` and `f` underlies an
`L`-embedding `A ↪[L] N`. -/
theorem models_onTheory_union_flatDiagram_iff {T : L.MSTheory}
    {A : S → Type w₁} {N : S → Type w₂} [L.MSStructure A] [L.MSStructure N]
    (f : ∀ s, A s → N s) :
    @MSTheory.Models S L[[A]] N (MSStructure.withConstants (L := L) f)
        ((L.lhomWithConstants A).onTheory T ∪ flatDiagram L A) ↔
      (N ⊨ T) ∧ ∃ e : A ↪[L] N, ∀ s x, e s x = f s x := by
  let : L[[A]].MSStructure N := MSStructure.withConstants (L := L) f
  have : (L.lhomWithConstants A).IsExpansionOn N := LHom.isExpansionOn_withConstants f
  rw [MSTheory.models_union, (L.lhomWithConstants A).models_onTheory]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨embeddingOfModelsFlatDiagram f h, fun _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨e, he⟩
  have hfeq : (e : ∀ s, A s → N s) = f := funext fun s ↦ funext fun x ↦ he s x
  exact hfeq ▸ e.models_flatDiagram

/-- Evaluates a bound variable in `BVar (l.map Sigma.fst) r` along a finite list of sort-tagged
elements `l : List (Σ s : S, α s)`. -/
def BVar.listToVal {α : S → Type*} :
    ∀ (l : List (Σ s : S, α s)) {r : S}, BVar (l.map Sigma.fst) r → α r
  | [], _, u => nomatch u
  | p :: _, _, .zero => p.2
  | _ :: tail, _, .succ u => BVar.listToVal tail u

/-- Definitional unfolding of `BVar.listToVal`. -/
lemma BVar.listToVal_def {α : S → Type*} (l : List (Σ s : S, α s)) {r : S}
    (u : BVar (l.map Sigma.fst) r) :
    BVar.listToVal l u =
      (match l, u with
       | [], u => nomatch u
       | p :: _, .zero => p.2
       | _ :: tail, .succ u => BVar.listToVal tail u) := by
  cases l with
  | nil => nomatch u
  | cons _ _ => cases u <;> rfl

/-- Evaluating `BVar.listToVal` at the head bound variable `.zero` returns the head value `p.2`. -/
@[simp, grind =] lemma BVar.listToVal_zero {α : S → Type*} (p : Σ s : S, α s)
    (tail : List (Σ s : S, α s)) :
    BVar.listToVal (p :: tail) .zero = p.2 := rfl

/-- Evaluating `BVar.listToVal` at `.succ u` recurses into the tail list. -/
@[simp, grind =] lemma BVar.listToVal_succ {α : S → Type*} (p : Σ s : S, α s)
    (tail : List (Σ s : S, α s)) {r : S} (u : BVar (tail.map Sigma.fst) r) :
    BVar.listToVal (p :: tail) (.succ u) = BVar.listToVal tail u := rfl

/-- Every element `p ∈ l` is realized as `BVar.listToVal l u` for some bound variable `u`. -/
lemma BVar.mem_exists_listToVal {α : S → Type*} :
    ∀ (l : List (Σ s : S, α s)) (p : Σ s : S, α s),
      p ∈ l → ∃ u : BVar (l.map Sigma.fst) p.1, BVar.listToVal l u = p.2
  | [], _, hp => nomatch hp
  | _ :: tail, p, hp => by
    rcases List.mem_cons.mp hp with rfl | htail
    · exact ⟨.zero, rfl⟩
    · obtain ⟨u, hu⟩ := BVar.mem_exists_listToVal tail p htail
      exact ⟨.succ u, hu⟩

/-- Non-vacuity witness for diagrams: over nontrivial carriers, `flatDiagram L A` is nonempty while
`⊥ ∉ elementaryDiagram L A`. -/
theorem exists_mem_flatDiagram_and_not_mem_elementaryDiagram :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (A : S → Type w₁) (_ : ∀ s, Nontrivial (A s)) (inst : L.MSStructure A)
      (σ τ : L[[A]].MSSentence),
        σ ∈ @flatDiagram S L A inst ∧ τ ∉ @elementaryDiagram S L A inst := by
  let S₀ := ULift.{w} ℕ
  let L₀ := MSLanguage.empty.{u, v, w} S₀
  let A₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let inst₀ : L₀.MSStructure A₀ := ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} r ↦ r.elim⟩
  let _ : L₀.MSStructure A₀ := inst₀
  let s₀ : S₀ := ULift.up 0
  let a₀ : A₀ s₀ := ULift.up 0
  let φ : L₀.MSFormula A₀ := .equal (s := s₀) (.var (Sum.inl a₀)) (.var (Sum.inl a₀))
  let σ : L₀[[A₀]].MSSentence := MSSentence.constantsVarsEquiv.symm φ
  have hlit : (MSSentence.constantsVarsEquiv σ).IsFlatLiteral := by
    rw [_root_.Equiv.apply_symm_apply]
    exact Or.inl (Or.inl ⟨s₀, Sum.inl a₀, Sum.inl a₀, rfl⟩)
  have hreal : @MSSentence.Realize S₀ L₀[[A₀]] A₀ (selfExpansion L₀ A₀) σ := by
    rw [selfExpansion_def, ← MSSentence.realize_constantsVarsEquiv (L := L₀) (fun _ x ↦ x) σ,
      _root_.Equiv.apply_symm_apply]
    rfl
  exact ⟨S₀, nontrivial_ulift_nat, L₀, A₀, fun _ ↦ nontrivial_ulift_nat, inst₀, σ, ⊥,
    ⟨hlit, hreal⟩, fun hbot ↦ False.elim hbot⟩

end FirstOrder.MSLanguage

end DiagramsAndEmbeddings
