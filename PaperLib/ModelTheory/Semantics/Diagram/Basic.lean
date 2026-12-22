module

public import Mathlib.ModelTheory.Complexity

/-!
# Positive and Robinson Diagrams, Universal Consequences, and Morphism Equivalences

This module defines the positive (atomic) diagram $\mathrm{Diag}^+_{\mathcal{L}}(M)$, the
Robinson (quantifier-free) diagram $\mathrm{Diag}_{\mathcal{L}}(M)$, and the universal
consequences $T_{\forall}$ of a first-order theory $T$, and establishes the canonical bijections
between homomorphisms, embeddings, and elementary embeddings $M \to N$ and
$\mathcal{L}_M$-expansions of $N$ modeling the corresponding diagram of $M$.

## Main declarations

- `FirstOrder.Language.positiveDiagram`, `FirstOrder.Language.diagram`,
  `FirstOrder.Language.Theory.universalConsequences`: the positive (atomic) diagram
  $\mathrm{Diag}^+_{\mathcal{L}}(M)$, the Robinson (quantifier-free) diagram
  $\mathrm{Diag}_{\mathcal{L}}(M)$, and the universal consequences $T_{\forall}$ of a theory $T$.
- `FirstOrder.Language.BoundedFormula.IsAtomic.realize_hom`,
  `FirstOrder.Language.Hom.ofModelsPositiveDiagram`,
  `FirstOrder.Language.Hom.models_positiveDiagram`,
  `FirstOrder.Language.Hom.equivModelsPositiveDiagram`: forward preservation of atomic formulas
  along homomorphisms and canonical bijection between $\mathcal{L}$-homomorphisms $M \to N$ and
  $\mathcal{L}_M$-expansions of $N$ modeling $\mathrm{Diag}^+_{\mathcal{L}}(M)$.
- `FirstOrder.Language.Embedding.ofModelsDiagram`,
  `FirstOrder.Language.Embedding.models_diagram`,
  `FirstOrder.Language.Embedding.equivModelsDiagram`: canonical bijection between
  $\mathcal{L}$-embeddings $M \hookrightarrow N$ and $\mathcal{L}_M$-expansions of $N$ modeling
  $\mathrm{Diag}_{\mathcal{L}}(M)$.
- `FirstOrder.Language.ElementaryEmbedding.models_elementaryDiagram`,
  `FirstOrder.Language.ElementaryEmbedding.equivModelsElementaryDiagram`: converse diagram model
  theorem and canonical bijection between elementary $\mathcal{L}$-embeddings
  $M \hookrightarrow_{\mathrm{el}} N$ and $\mathcal{L}_M$-expansions of $N$ modeling
  $\mathrm{Diag}^{\mathrm{el}}_{\mathcal{L}}(M)$.
-/

@[expose] public section

universe u v w w'

namespace FirstOrder.Language

open FirstOrder Structure

/-! ### Diagrams and universal consequences -/

section Diagrams

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- The positive (atomic) diagram $\mathrm{Diag}^+_{\mathcal{L}}(M)$ of an $\mathcal{L}$-structure
$M$ is the $\mathcal{L}_M$-theory consisting of all atomic $\mathcal{L}_M$-sentences satisfied by
the canonical expansion $(M, m)_{m \in M}$. -/
def positiveDiagram : L[[M]].Theory := {φ | φ.IsAtomic ∧ M ⊨ φ}

/-- Explicit set-comprehension definition of `FirstOrder.Language.positiveDiagram`. -/
theorem positiveDiagram_def :
    L.positiveDiagram M = {φ : L[[M]].Sentence | φ.IsAtomic ∧ M ⊨ φ} := rfl

/-- The Robinson (quantifier-free) diagram $\mathrm{Diag}_{\mathcal{L}}(M)$ of an
$\mathcal{L}$-structure $M$ is the $\mathcal{L}_M$-theory consisting of all quantifier-free
$\mathcal{L}_M$-sentences satisfied by the canonical expansion $(M, m)_{m \in M}$. -/
def diagram : L[[M]].Theory := {φ | φ.IsQF ∧ M ⊨ φ}

/-- Explicit set-comprehension definition of `FirstOrder.Language.diagram`. -/
theorem diagram_def : L.diagram M = {φ : L[[M]].Sentence | φ.IsQF ∧ M ⊨ φ} := rfl

variable {L M}

/-- Membership in `L.positiveDiagram M` holds iff the sentence is atomic and realized in `M`. -/
@[simp, grind =]
theorem mem_positiveDiagram {φ : L[[M]].Sentence} :
    φ ∈ L.positiveDiagram M ↔ φ.IsAtomic ∧ M ⊨ φ := Iff.rfl

/-- Membership in `L.diagram M` holds iff the sentence is quantifier-free and realized in `M`. -/
@[simp, grind =]
theorem mem_diagram {φ : L[[M]].Sentence} :
    φ ∈ L.diagram M ↔ φ.IsQF ∧ M ⊨ φ := Iff.rfl

/-- Every $\mathcal{L}$-structure $M$, equipped with its canonical constant expansion
$(M, m)_{m \in M}$, models its own positive diagram $\mathrm{Diag}^+_{\mathcal{L}}(M)$. -/
instance model_positiveDiagram_self : M ⊨ L.positiveDiagram M := ⟨fun _ h ↦ h.2⟩

/-- The positive diagram $\mathrm{Diag}^+_{\mathcal{L}}(M)$ is a universal
$\mathcal{L}_M$-theory. -/
instance instIsUniversalPositiveDiagram : (L.positiveDiagram M).IsUniversal :=
  ⟨fun _ h ↦ h.1.isUniversal⟩

/-- Every $\mathcal{L}$-structure $M$, equipped with its canonical constant expansion
$(M, m)_{m \in M}$, models its own Robinson diagram $\mathrm{Diag}_{\mathcal{L}}(M)$. -/
instance model_diagram_self : M ⊨ L.diagram M := ⟨fun _ h ↦ h.2⟩

/-- The Robinson diagram $\mathrm{Diag}_{\mathcal{L}}(M)$ is a universal
$\mathcal{L}_M$-theory. -/
instance instIsUniversalDiagram : (L.diagram M).IsUniversal :=
  ⟨fun _ h ↦ h.1.isUniversal⟩

/-- The positive diagram is contained in the Robinson quantifier-free diagram:
$\mathrm{Diag}^+_{\mathcal{L}}(M) \subseteq \mathrm{Diag}_{\mathcal{L}}(M)$. -/
theorem positiveDiagram_subset_diagram : L.positiveDiagram M ⊆ L.diagram M :=
  fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁.isQF, h₂⟩

/-- The Robinson quantifier-free diagram is contained in the elementary diagram:
$\mathrm{Diag}_{\mathcal{L}}(M) \subseteq \mathrm{Diag}^{\mathrm{el}}_{\mathcal{L}}(M)$. -/
theorem diagram_subset_elementaryDiagram : L.diagram M ⊆ L.elementaryDiagram M :=
  fun _ ⟨_, h₂⟩ ↦ h₂

/-- The positive diagram is contained in the elementary diagram:
$\mathrm{Diag}^+_{\mathcal{L}}(M) \subseteq \mathrm{Diag}^{\mathrm{el}}_{\mathcal{L}}(M)$. -/
theorem positiveDiagram_subset_elementaryDiagram :
    L.positiveDiagram M ⊆ L.elementaryDiagram M :=
  positiveDiagram_subset_diagram.trans diagram_subset_elementaryDiagram

end Diagrams

section UniversalConsequences

variable {L : Language.{u, v}}

/-- The universal consequences $T_{\forall}$ of an $\mathcal{L}$-theory $T$, consisting of all
universal $\mathcal{L}$-sentences semantically entailed by $T$ on nonempty models. -/
def Theory.universalConsequences (T : L.Theory) : L.Theory := {θ | θ.IsUniversal ∧ T ⊨ᵇ θ}

namespace Theory

/-- Explicit set-comprehension definition of `Theory.universalConsequences`. -/
theorem universalConsequences_def (T : L.Theory) :
    T.universalConsequences = {θ | θ.IsUniversal ∧ T ⊨ᵇ θ} := rfl

/-- Membership in `T.universalConsequences` holds iff `θ` is universal and `T ⊨ᵇ θ`. -/
@[simp, grind =]
theorem mem_universalConsequences {T : L.Theory} {θ : L.Sentence} :
    θ ∈ T.universalConsequences ↔ θ.IsUniversal ∧ T ⊨ᵇ θ := Iff.rfl

/-- For every $\mathcal{L}$-theory $T$, its universal consequence theory $T_{\forall}$ is a
universal theory. -/
instance instIsUniversalUniversalConsequences (T : L.Theory) :
    T.universalConsequences.IsUniversal :=
  ⟨fun _ h ↦ h.1⟩

/-- Every nonempty model $M \models T$ also models the universal consequences $T_{\forall}$. -/
theorem model_universalConsequences_of_model {T : L.Theory} {M : Type w} [L.Structure M]
    [Nonempty M] [M ⊨ T] : M ⊨ T.universalConsequences :=
  ⟨fun _ ⟨_, hθ⟩ ↦ hθ.realize_sentence M⟩

/-- Forming universal consequences is monotone with respect to theory inclusion: if
$T_1 \subseteq T_2$, then $(T_1)_{\forall} \subseteq (T_2)_{\forall}$. -/
theorem universalConsequences_mono {T₁ T₂ : L.Theory} (h : T₁ ⊆ T₂) :
    T₁.universalConsequences ⊆ T₂.universalConsequences :=
  fun _ ⟨hU, hθ⟩ ↦
    ⟨hU, models_of_models_theory (fun _ hφ ↦ models_sentence_of_mem (h hφ)) hθ⟩

/-- Every universal theory $T$ is contained in its own universal consequences $T_{\forall}$. -/
theorem subset_universalConsequences {T : L.Theory} [hT : T.IsUniversal] :
    T ⊆ T.universalConsequences :=
  fun _ hφ ↦ ⟨hT.isUniversal_of_mem hφ, models_sentence_of_mem hφ⟩

/-- Forming universal consequences is idempotent: $(T_{\forall})_{\forall} = T_{\forall}$. -/
@[simp]
theorem universalConsequences_idem (T : L.Theory) :
    T.universalConsequences.universalConsequences = T.universalConsequences := by
  refine Set.Subset.antisymm (fun θ ⟨hU, hθ⟩ ↦ ⟨hU, models_sentence_iff.mpr fun M ↦ ?_⟩)
    subset_universalConsequences
  have : (M : Type (max u v)) ⊨ T.universalConsequences := model_universalConsequences_of_model
  exact hθ.realize_sentence M

end Theory

end UniversalConsequences

/-! ### Diagram characterizations of homomorphisms, embeddings, and elementary embeddings -/

section DiagramMorphisms

/-- Every first-order homomorphism preserves atomic bounded formulas forward without any
injectivity hypothesis. -/
theorem BoundedFormula.IsAtomic.realize_hom {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {F : Type*} [FunLike F M N] [HomClass L F M N]
    {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n} (hA : φ.IsAtomic) (g : F)
    {v : α → M} {xs : Fin n → M} (h : φ.Realize v xs) :
    φ.Realize (g ∘ v) (g ∘ xs) := by
  cases hA with
  | equal t₁ t₂ =>
    simp only [BoundedFormula.realize_bdEqual, ← Sum.comp_elim, HomClass.realize_term] at h ⊢
    exact congrArg g h
  | rel R ts =>
    simp only [BoundedFormula.realize_rel, ← Sum.comp_elim, HomClass.realize_term] at h ⊢
    exact HomClass.map_rel g R (fun i ↦ (ts i).realize (Sum.elim v xs)) h

section ExplicitLM

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- Any $\mathcal{L}_M$-expansion of an $\mathcal{L}$-structure $N$ that models the positive
diagram $\mathrm{Diag}^+_{\mathcal{L}}(M)$ induces a canonical $\mathcal{L}$-homomorphism
$M \to N$ sending each $m \in M$ to the interpretation of $c_m$ in $N$. -/
def Hom.ofModelsPositiveDiagram (N : Type w') [Language.Structure L N] [Language.Structure L[[M]] N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ L.positiveDiagram M] : M →[L] N where
  toFun m := (L.con m : N)
  map_fun' {n} f x := by
    let φ : L[[M]].Sentence :=
      Term.equal (Term.func ((L.lhomWithConstants M).onFunction f) fun i ↦ (L.con (x i)).term)
        (L.con (funMap f x)).term
    have hφ : φ ∈ L.positiveDiagram M := by
      refine ⟨BoundedFormula.IsAtomic.equal _ _, ?_⟩
      rw [Sentence.Realize, Formula.realize_equal, Term.realize_func,
        (L.lhomWithConstants M).map_onFunction]
      simp only [Term.realize_constants]
      rfl
    have hN : N ⊨ φ := Theory.realize_sentence_of_mem (L.positiveDiagram M) hφ
    rw [Sentence.Realize, Formula.realize_equal, Term.realize_func,
      (L.lhomWithConstants M).map_onFunction] at hN
    simp only [Term.realize_constants] at hN
    exact hN.symm
  map_rel' {n} R x hR := by
    let φ : L[[M]].Sentence :=
      Relations.formula ((L.lhomWithConstants M).onRelation R) fun i ↦ (L.con (x i)).term
    have hφ : φ ∈ L.positiveDiagram M := by
      refine ⟨BoundedFormula.IsAtomic.rel _ _, ?_⟩
      rw [Sentence.Realize, Formula.realize_rel, (L.lhomWithConstants M).map_onRelation]
      simp only [Term.realize_constants]
      exact hR
    have hN : N ⊨ φ := Theory.realize_sentence_of_mem (L.positiveDiagram M) hφ
    rw [Sentence.Realize, Formula.realize_rel, (L.lhomWithConstants M).map_onRelation] at hN
    simpa only [Term.realize_constants, Function.comp_def] using hN

/-- Underlying function of `Hom.ofModelsPositiveDiagram`. -/
theorem Hom.ofModelsPositiveDiagram_def (N : Type w') [Language.Structure L N]
    [Language.Structure L[[M]] N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ L.positiveDiagram M] :
    (Hom.ofModelsPositiveDiagram L M N : M → N) = fun m ↦ (L.con m : N) :=
  rfl

/-- `Hom.ofModelsPositiveDiagram` sends each `m : M` to `(L.con m : N)`. -/
@[simp, grind =]
theorem Hom.ofModelsPositiveDiagram_apply (N : Type w') [Language.Structure L N]
    [Language.Structure L[[M]] N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ L.positiveDiagram M] (m : M) :
    Hom.ofModelsPositiveDiagram L M N m = (L.con m : N) :=
  rfl

/-- Any $\mathcal{L}_M$-expansion of an $\mathcal{L}$-structure $N$ that models the Robinson
diagram $\mathrm{Diag}_{\mathcal{L}}(M)$ induces a canonical $\mathcal{L}$-embedding
$M \hookrightarrow N$ sending each $m \in M$ to the interpretation of $c_m$ in $N$. -/
def Embedding.ofModelsDiagram (N : Type w') [Language.Structure L N] [Language.Structure L[[M]] N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ L.diagram M] : M ↪[L] N where
  toFun m := (L.con m : N)
  inj' m₁ m₂ heq := by
    by_contra hne
    let φ : L[[M]].Sentence := (Term.equal (L.con m₁).term (L.con m₂).term).not
    have hφ : φ ∈ L.diagram M := by
      refine ⟨(BoundedFormula.IsAtomic.equal _ _).isQF.not, ?_⟩
      rw [Sentence.Realize, Formula.realize_not, Formula.realize_equal]
      simp only [Term.realize_constants]
      exact hne
    have hN : N ⊨ φ := Theory.realize_sentence_of_mem (L.diagram M) hφ
    rw [Sentence.Realize, Formula.realize_not, Formula.realize_equal] at hN
    simp only [Term.realize_constants] at hN
    exact hN heq
  map_fun' {n} f x := by
    have : N ⊨ L.positiveDiagram M :=
      Theory.Model.mono ‹N ⊨ L.diagram M› positiveDiagram_subset_diagram
    exact (Hom.ofModelsPositiveDiagram L M N).map_fun' f x
  map_rel' {n} R x := by
    have : N ⊨ L.positiveDiagram M :=
      Theory.Model.mono ‹N ⊨ L.diagram M› positiveDiagram_subset_diagram
    refine ⟨fun hR ↦ ?_, (Hom.ofModelsPositiveDiagram L M N).map_rel' R x⟩
    by_contra hnotR
    let φ : L[[M]].Sentence :=
      (Relations.formula ((L.lhomWithConstants M).onRelation R) fun i ↦ (L.con (x i)).term).not
    have hφ : φ ∈ L.diagram M := by
      refine ⟨(BoundedFormula.IsAtomic.rel _ _).isQF.not, ?_⟩
      rw [Sentence.Realize, Formula.realize_not, Formula.realize_rel,
        (L.lhomWithConstants M).map_onRelation]
      simp only [Term.realize_constants]
      exact hnotR
    have hN : N ⊨ φ := Theory.realize_sentence_of_mem (L.diagram M) hφ
    rw [Sentence.Realize, Formula.realize_not, Formula.realize_rel,
      (L.lhomWithConstants M).map_onRelation] at hN
    simp only [Term.realize_constants] at hN
    exact hN hR

/-- Underlying function of `Embedding.ofModelsDiagram`. -/
theorem Embedding.ofModelsDiagram_def (N : Type w') [Language.Structure L N]
    [Language.Structure L[[M]] N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ L.diagram M] :
    (Embedding.ofModelsDiagram L M N : M → N) = fun m ↦ (L.con m : N) :=
  rfl

/-- `Embedding.ofModelsDiagram` sends each `m : M` to `(L.con m : N)`. -/
@[simp, grind =]
theorem Embedding.ofModelsDiagram_apply (N : Type w') [Language.Structure L N]
    [Language.Structure L[[M]] N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ L.diagram M] (m : M) :
    Embedding.ofModelsDiagram L M N m = (L.con m : N) :=
  rfl

/-- Forgetting injectivity and relation reflection of `Embedding.ofModelsDiagram` recovers
`Hom.ofModelsPositiveDiagram`. -/
@[simp]
theorem Embedding.toHom_ofModelsDiagram (N : Type w') [Language.Structure L N]
    [Language.Structure L[[M]] N]
    [(L.lhomWithConstants M).IsExpansionOn N] [N ⊨ L.diagram M] :
    (Embedding.ofModelsDiagram L M N).toHom =
      @Hom.ofModelsPositiveDiagram L M _ N _ _ _
        (Theory.Model.mono ‹N ⊨ L.diagram M› positiveDiagram_subset_diagram) :=
  rfl

end ExplicitLM

section ConverseAndEquivs

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Every $\mathcal{L}$-homomorphism $f : M \to N$ equips $N$ with an $\mathcal{L}_M$-expansion
$(N, f(m))_{m \in M}$ modeling the positive diagram $\mathrm{Diag}^+_{\mathcal{L}}(M)$. -/
theorem Hom.models_positiveDiagram (f : M →[L] N) :
    @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure f))
      (L.positiveDiagram M) := by
  let _ : (constantsOn M).Structure N := constantsOn.structure f
  let fExp : M →[L[[M]]] N :=
    { toFun := f
      map_fun' := fun {n} g x ↦ by
        cases g with
        | inl g => exact f.map_fun' g x
        | inr m =>
          cases n with
          | zero => rfl
          | succ _ => exact isEmptyElim m
      map_rel' := fun {n} R x ↦ by
        cases R with
        | inl R => exact f.map_rel' R x
        | inr r => exact isEmptyElim r }
  refine ⟨fun φ ⟨hA, hM⟩ ↦ ?_⟩
  have hN := hA.realize_hom fExp hM
  simpa only [Sentence.Realize, Formula.Realize, Subsingleton.elim (fExp ∘ default) default]
    using hN

/-- Every $\mathcal{L}$-embedding $f : M \hookrightarrow N$ equips $N$ with an
$\mathcal{L}_M$-expansion $(N, f(m))_{m \in M}$ modeling the Robinson diagram
$\mathrm{Diag}_{\mathcal{L}}(M)$. -/
theorem Embedding.models_diagram (f : M ↪[L] N) :
    @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure f))
      (L.diagram M) := by
  let _ : (constantsOn M).Structure N := constantsOn.structure f
  let fExp : M ↪[L[[M]]] N :=
    { toEmbedding := f.toEmbedding
      map_fun' := fun {n} g x ↦ by
        cases g with
        | inl g => exact f.map_fun' g x
        | inr m =>
          cases n with
          | zero => rfl
          | succ _ => exact isEmptyElim m
      map_rel' := fun {n} R x ↦ by
        cases R with
        | inl R => exact f.map_rel' R x
        | inr r => exact isEmptyElim r }
  refine ⟨fun φ ⟨hQF, hM⟩ ↦ ?_⟩
  have hN := (hQF.realize_embedding fExp (v := (default : Empty → M))
    (xs := (default : Fin 0 → M))).mpr hM
  simpa only [Sentence.Realize, Formula.Realize, Subsingleton.elim (fExp ∘ default) default]
    using hN

/-- Every elementary $\mathcal{L}$-embedding $f : M \hookrightarrow_{\mathrm{el}} N$ equips $N$
with an $\mathcal{L}_M$-expansion $(N, f(m))_{m \in M}$ modeling the elementary diagram
$\mathrm{Diag}^{\mathrm{el}}_{\mathcal{L}}(M)$. -/
theorem ElementaryEmbedding.models_elementaryDiagram (f : M ↪ₑ[L] N) :
    @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure f))
      (L.elementaryDiagram M) := by
  let _ : (constantsOn M).Structure N := constantsOn.structure f
  refine ⟨fun φ hM ↦ ?_⟩
  have hM' : (Formula.equivSentence.symm φ).Realize (id : M → M) :=
    (Formula.realize_equivSentence_symm_con M φ).mpr hM
  have hN' : (Formula.equivSentence.symm φ).Realize f := by
    simpa only [Function.comp_id] using (f.map_formula (Formula.equivSentence.symm φ) id).mpr hM'
  exact (Formula.realize_equivSentence_symm N φ f).mp hN'

variable (L M N)

/-- Canonical bijection between $\mathcal{L}$-homomorphisms $M \to N$ and maps $c : M \to N$
whose induced $\mathcal{L}_M$-expansion $(N, c(m))_{m \in M}$ models the positive diagram
$\mathrm{Diag}^+_{\mathcal{L}}(M)$. -/
def Hom.equivModelsPositiveDiagram :
    (M →[L] N) ≃
      {c : M → N //
        @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure c))
          (L.positiveDiagram M)} where
  toFun f := ⟨f, f.models_positiveDiagram⟩
  invFun c :=
    let _ : (constantsOn M).Structure N := constantsOn.structure c.val
    have _ : N ⊨ L.positiveDiagram M := c.property
    Hom.ofModelsPositiveDiagram L M N
  left_inv f := by ext m; rfl
  right_inv c := by ext m; rfl

/-- Forward underlying map of `Hom.equivModelsPositiveDiagram`. -/
@[simp, grind =]
theorem Hom.equivModelsPositiveDiagram_apply (f : M →[L] N) :
    (Hom.equivModelsPositiveDiagram L M N f).val = f :=
  rfl

/-- Inverse evaluation of `Hom.equivModelsPositiveDiagram`. -/
@[simp, grind =]
theorem Hom.equivModelsPositiveDiagram_symm_apply
    (c : {c : M → N //
      @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure c))
        (L.positiveDiagram M)})
    (m : M) :
    (Hom.equivModelsPositiveDiagram L M N).symm c m = c.val m :=
  rfl

/-- Canonical bijection between $\mathcal{L}$-embeddings $M \hookrightarrow N$ and maps
$c : M \to N$ whose induced $\mathcal{L}_M$-expansion $(N, c(m))_{m \in M}$ models the Robinson
diagram $\mathrm{Diag}_{\mathcal{L}}(M)$. -/
def Embedding.equivModelsDiagram :
    (M ↪[L] N) ≃
      {c : M → N //
        @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure c))
          (L.diagram M)} where
  toFun f := ⟨f, f.models_diagram⟩
  invFun c :=
    let _ : (constantsOn M).Structure N := constantsOn.structure c.val
    have _ : N ⊨ L.diagram M := c.property
    Embedding.ofModelsDiagram L M N
  left_inv f := by ext m; rfl
  right_inv c := by ext m; rfl

/-- Forward underlying map of `Embedding.equivModelsDiagram`. -/
@[simp, grind =]
theorem Embedding.equivModelsDiagram_apply (f : M ↪[L] N) :
    (Embedding.equivModelsDiagram L M N f).val = f :=
  rfl

/-- Inverse evaluation of `Embedding.equivModelsDiagram`. -/
@[simp, grind =]
theorem Embedding.equivModelsDiagram_symm_apply
    (c : {c : M → N //
      @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure c))
        (L.diagram M)})
    (m : M) :
    (Embedding.equivModelsDiagram L M N).symm c m = c.val m :=
  rfl

/-- Canonical bijection between elementary $\mathcal{L}$-embeddings
$M \hookrightarrow_{\mathrm{el}} N$ and maps $c : M \to N$ whose induced
$\mathcal{L}_M$-expansion $(N, c(m))_{m \in M}$ models the elementary diagram
$\mathrm{Diag}^{\mathrm{el}}_{\mathcal{L}}(M)$. -/
def ElementaryEmbedding.equivModelsElementaryDiagram :
    (M ↪ₑ[L] N) ≃
      {c : M → N //
        @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure c))
          (L.elementaryDiagram M)} where
  toFun f := ⟨f, f.models_elementaryDiagram⟩
  invFun c :=
    let _ : (constantsOn M).Structure N := constantsOn.structure c.val
    have _ : N ⊨ L.elementaryDiagram M := c.property
    ElementaryEmbedding.ofModelsElementaryDiagram L M N
  left_inv f := by ext m; rfl
  right_inv c := by ext m; rfl

/-- Forward underlying map of `ElementaryEmbedding.equivModelsElementaryDiagram`. -/
@[simp, grind =]
theorem ElementaryEmbedding.equivModelsElementaryDiagram_apply (f : M ↪ₑ[L] N) :
    (ElementaryEmbedding.equivModelsElementaryDiagram L M N f).val = f :=
  rfl

/-- Inverse evaluation of `ElementaryEmbedding.equivModelsElementaryDiagram`. -/
@[simp, grind =]
theorem ElementaryEmbedding.equivModelsElementaryDiagram_symm_apply
    (c : {c : M → N //
      @Theory.Model L[[M]] N (@withConstantsStructure L N _ M (constantsOn.structure c))
        (L.elementaryDiagram M)})
    (m : M) :
    (ElementaryEmbedding.equivModelsElementaryDiagram L M N).symm c m = c.val m :=
  rfl

end ConverseAndEquivs

end DiagramMorphisms

end FirstOrder.Language
