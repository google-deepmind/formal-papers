module

public import TauCeti.ModelTheory.BackAndForth.Karp
public import TauCeti.ModelTheory.Infinitary.LanguageMap

import Mathlib.ModelTheory.Satisfiability
import TauCeti.ModelTheory.Infinitary.Equiv
import TauCeti.ModelTheory.LanguageMap
import TauCeti.ModelTheory.Semantics

/-!
# Abstract Model-Theoretic Logics, Elementary Classes, and the Expressive Preorder

This module develops the foundational interface of abstract model theory following Lindström,
Barwise, and Ebbinghaus–Flum–Thomas over single-sorted signatures (`FirstOrder.Language`) and
structures:

1. **Bundled Abstract Logics (`FirstOrder.Language.AbstractLogic`)**: functorial sentence sets
   `ℒ.Sentence L` and renaming `ℒ.onSentence g` along `g : L →ᴸ L'`, with satisfaction
   `ℒ.Realize M φ` invariant under expansions (`g.IsExpansionOn M`) and isomorphisms (`M ≃[L] N`).
2. **Derived Semantics**: sentence equivalence (`AbstractLogic.SentenceEquiv`), elementary classes
   (`AbstractLogic.IsElementaryClass`), projective classes (`AbstractLogic.PCMem`), theories,
   satisfaction, pushforward, satisfiability, entailment, structure equivalence
   (`AbstractLogic.Equiv`), and complete theories (`AbstractLogic.completeTheory`).
3. **Expressive Preorder and Equivalence**: expressive reducibility (`AbstractLogic.ExpressivelyLe`)
   and expressive equivalence (`AbstractLogic.ExpressivelyEquiv`) across independent sentence
   universes, transferring elementary/projective classes, equivalence, and satisfiability.
4. **Canonical Logics and Strict Separations**: `AbstractLogic.firstOrder`,
   `AbstractLogic.infinitary`, `AbstractLogic.omega1`, and `AbstractLogic.cardLogic`, with
   expressive inclusions and universe-polymorphic strict separations over `pemptyLanguage`.

## Main declarations

- `FirstOrder.Language.AbstractLogic`, `FirstOrder.Language.AbstractLogic.SentenceEquiv`,
  `FirstOrder.Language.AbstractLogic.IsElementaryClass`, `FirstOrder.Language.AbstractLogic.PCMem`
- `FirstOrder.Language.AbstractLogic.Theory`, `FirstOrder.Language.AbstractLogic.ModelsTheory`,
  `FirstOrder.Language.AbstractLogic.onTheory`, `FirstOrder.Language.AbstractLogic.IsSatisfiable`,
  `FirstOrder.Language.AbstractLogic.IsFinitelySatisfiable`,
  `FirstOrder.Language.AbstractLogic.Entails`, `FirstOrder.Language.AbstractLogic.Equiv`,
  `FirstOrder.Language.AbstractLogic.completeTheory`
- `FirstOrder.Language.AbstractLogic.ExpressivelyLe`,
  `FirstOrder.Language.AbstractLogic.ExpressivelyEquiv`
- `FirstOrder.Language.AbstractLogic.firstOrder`, `FirstOrder.Language.AbstractLogic.infinitary`,
  `FirstOrder.Language.AbstractLogic.omega1`, `FirstOrder.Language.AbstractLogic.cardLogic`
- `FirstOrder.Language.pemptyLanguage`, `FirstOrder.Language.cardLeSentence`,
  `FirstOrder.Language.finiteCarrierSentenceω`,
  `FirstOrder.Language.AbstractLogic.not_expressivelyLe_omega1_firstOrder`,
  `FirstOrder.Language.AbstractLogic.not_expressivelyLe_cardLogic_omega1`,
  `FirstOrder.Language.AbstractLogic.not_expressivelyLe_cardLogic_firstOrder`,
  `AbstractLogic.exists_countable_theory_omega1_isFinitelySatisfiable_and_not_isSatisfiable`,
  `AbstractLogic.exists_theory_omega1_isFinitelySatisfiable_and_not_isSatisfiable`

## References

* Edgar A. Valenzuela Nuncio, *Compactness via Consistency Properties*, arXiv:2609.26509 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Cardinal FirstOrder

namespace FirstOrder.Language

universe u v w w' s s₁ s₂ s₃ uι

/-- Bundled abstract model-theoretic logic over signatures in `Language.{u, v}`, structures in
`Type w`, and sentence types in `Type s`, with functorial renaming and expansion/isomorphism
invariance of satisfaction. -/
structure AbstractLogic.{u', v', w'', s'} :
    Type (max (u' + 1) (v' + 1) (w'' + 1) (s' + 1)) where
  /-- Type of `ℒ`-sentences over signature `L`. -/
  Sentence : Language.{u', v'} → Type s'
  /-- Functorial renaming of sentences along a signature homomorphism `g : L →ᴸ L'`. -/
  onSentence : ∀ {L L' : Language.{u', v'}}, (L →ᴸ L') → Sentence L → Sentence L'
  /-- Identity functoriality of sentence renaming. -/
  onSentence_id : ∀ {L : Language.{u', v'}} (φ : Sentence L), onSentence (LHom.id L) φ = φ
  /-- Composition functoriality of sentence renaming. -/
  onSentence_comp : ∀ {L L' L'' : Language.{u', v'}} (h : L' →ᴸ L'') (g : L →ᴸ L')
    (φ : Sentence L), onSentence (h.comp g) φ = onSentence h (onSentence g φ)
  /-- Satisfaction relation `M ⊨_ℒ φ` for an `L`-structure `M : Type w''` and `φ : Sentence L`. -/
  Realize : ∀ {L : Language.{u', v'}} (M : Type w'') [Language.Structure L M], Sentence L → Prop
  /-- Expansion invariance: an expansion along `g` realizes `onSentence g φ` if and only if the
  base structure realizes `φ`. -/
  realize_onSentence : ∀ {L L' : Language.{u', v'}} (g : L →ᴸ L') (M : Type w'')
    [Language.Structure L M] [Language.Structure L' M] [g.IsExpansionOn M] (φ : Sentence L),
    Realize M (onSentence g φ) ↔ Realize M φ
  /-- Isomorphism invariance: isomorphic `L`-structures satisfy the same `ℒ`-sentences. -/
  realize_equiv : ∀ {L : Language.{u', v'}} {M N : Type w''} [L.Structure M] [L.Structure N],
    Nonempty (M ≃[L] N) → ∀ φ : Sentence L, Realize M φ ↔ Realize N φ

attribute [simp, grind =]
  AbstractLogic.onSentence_id AbstractLogic.onSentence_comp AbstractLogic.realize_onSentence

namespace AbstractLogic

section BasicExplicit

variable (ℒ : AbstractLogic.{u, v, w, s}) {L L' L'' : Language.{u, v}}

/-- Satisfaction of `ℒ.onSentence g φ` in `M` coincides with satisfaction of `φ` in `g.reduct M`. -/
theorem realize_reduct (g : L →ᴸ L') (M : Type w) [L'.Structure M] (φ : ℒ.Sentence L) :
    ℒ.Realize M (ℒ.onSentence g φ) ↔ @AbstractLogic.Realize ℒ L M (g.reduct M) φ := by
  let := g.reduct M; exact ℒ.realize_onSentence g M φ

/-- An `L`-isomorphism `e : M ≃[L] N` preserves satisfaction of every `ℒ`-sentence. -/
theorem realize_iff_of_equiv {M N : Type w} [L.Structure M] [L.Structure N] (e : M ≃[L] N)
    (φ : ℒ.Sentence L) : ℒ.Realize M φ ↔ ℒ.Realize N φ := ℒ.realize_equiv ⟨e⟩ φ

/-- Any bijection in a `StrongHomClass` preserves satisfaction of every `ℒ`-sentence. -/
theorem realize_iff_of_strongHomClass {M N : Type w} [L.Structure M] [L.Structure N] {F : Type*}
    [EquivLike F M N] [StrongHomClass L F M N] (e : F) (φ : ℒ.Sentence L) :
    ℒ.Realize M φ ↔ ℒ.Realize N φ := ℒ.realize_iff_of_equiv (StrongHomClass.toEquiv e) φ

/-- A signature equivalence `e : L ≃ᴸ L'` induces a bijection on `ℒ`-sentences. -/
def onSentenceEquiv (e : L ≃ᴸ L') : ℒ.Sentence L ≃ ℒ.Sentence L' where
  toFun := ℒ.onSentence e.toLHom
  invFun := ℒ.onSentence e.invLHom
  left_inv φ := by rw [← ℒ.onSentence_comp, e.left_inv, ℒ.onSentence_id]
  right_inv φ := by rw [← ℒ.onSentence_comp, e.right_inv, ℒ.onSentence_id]

/-- Evaluating `onSentenceEquiv e` applies `onSentence` along `e.toLHom`. -/
@[simp, grind =] theorem onSentenceEquiv_apply (e : L ≃ᴸ L') (φ : ℒ.Sentence L) :
    ℒ.onSentenceEquiv e φ = ℒ.onSentence e.toLHom φ := rfl

/-- Evaluating `(onSentenceEquiv e).symm` applies `onSentence` along `e.invLHom`. -/
@[simp, grind =] theorem onSentenceEquiv_symm_apply (e : L ≃ᴸ L') (φ : ℒ.Sentence L') :
    (ℒ.onSentenceEquiv e).symm φ = ℒ.onSentence e.invLHom φ := rfl

/-- Semantic equivalence of two `ℒ`-sentences over `L` across all `L`-structures in `Type w`. -/
def SentenceEquiv (φ ψ : ℒ.Sentence L) : Prop :=
  ∀ (M : Type w) [L.Structure M], ℒ.Realize M φ ↔ ℒ.Realize M ψ

/-- Definitional unfolding of `AbstractLogic.SentenceEquiv`. -/
theorem sentenceEquiv_def (φ ψ : ℒ.Sentence L) :
    ℒ.SentenceEquiv φ ψ = ∀ (M : Type w) [L.Structure M], ℒ.Realize M φ ↔ ℒ.Realize M ψ := rfl

/-- A class `K` of `L`-structures in `Type w` is `ℒ`-elementary if cut out by a single sentence. -/
def IsElementaryClass (K : ∀ (M : Type w) [L.Structure M], Prop) : Prop :=
  ∃ φ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M], K M ↔ ℒ.Realize M φ

/-- Definitional unfolding of `AbstractLogic.IsElementaryClass`. -/
theorem isElementaryClass_def (K : ∀ (M : Type w) [L.Structure M], Prop) :
    ℒ.IsElementaryClass K =
      ∃ φ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M], K M ↔ ℒ.Realize M φ := rfl

/-- The model class of any `ℒ`-sentence `φ` is `ℒ`-elementary. -/
theorem isElementaryClass_realize (φ : ℒ.Sentence L) :
    ℒ.IsElementaryClass (L := L) (fun M _ ↦ ℒ.Realize M φ) := ⟨φ, fun _ _ ↦ Iff.rfl⟩

/-- Membership of `M` in the `ℒ`-projective class of `Θ : ℒ.Sentence L'` along `g : L →ᴸ L'`. -/
def PCMem (g : L →ᴸ L') (Θ : ℒ.Sentence L') (M : Type w) [L.Structure M] : Prop :=
  ∃ S : L'.Structure M, @LHom.IsExpansionOn L L' g M _ S ∧ @AbstractLogic.Realize ℒ L' M S Θ

/-- Definitional unfolding of `AbstractLogic.PCMem`. -/
theorem pcMem_def (g : L →ᴸ L') (Θ : ℒ.Sentence L') (M : Type w) [L.Structure M] :
    ℒ.PCMem g Θ M =
      ∃ S : L'.Structure M, @LHom.IsExpansionOn L L' g M _ S ∧ @AbstractLogic.Realize ℒ L' M S Θ :=
  rfl

/-- An `L`-structure with an `L'`-expansion along `g` satisfying `Θ` lies in `ℒ.PCMem g Θ`. -/
theorem pcMem_of_isExpansionOn (g : L →ᴸ L') {Θ : ℒ.Sentence L'} {M : Type w}
    [Language.Structure L M] [Language.Structure L' M] [g.IsExpansionOn M] (hΘ : ℒ.Realize M Θ) :
    ℒ.PCMem g Θ M := ⟨inferInstance, inferInstance, hΘ⟩

/-- Along `LHom.id L`, projective-class membership coincides with satisfaction of `φ`. -/
@[simp, grind =] theorem pcMem_id_iff {φ : ℒ.Sentence L} {M : Type w} [iM : L.Structure M] :
    ℒ.PCMem (LHom.id L) φ M ↔ ℒ.Realize M φ := by
  refine ⟨fun ⟨S, hS, hφ⟩ ↦ ?_, ℒ.pcMem_of_isExpansionOn (LHom.id L)⟩
  have h := @AbstractLogic.realize_onSentence ℒ L L (LHom.id L) M iM S hS φ
  rw [ℒ.onSentence_id] at h; exact h.mp hφ

private theorem pcMem_of_equiv_aux {g : L →ᴸ L'} {Θ : ℒ.Sentence L'} {M N : Type w}
    [L.Structure M] [L.Structure N] (e : M ≃[L] N) (h : ℒ.PCMem g Θ M) : ℒ.PCMem g Θ N := by
  obtain ⟨S, hS, hΘ⟩ := h
  let : L'.Structure N := e.toEquiv.inducedStructure
  refine ⟨inferInstance, ⟨fun {n} f x ↦ ?_, fun {n} R x ↦ ?_⟩, ?_⟩
  · simp only [Equiv.inducedStructure_funMap, LHom.map_onFunction]
    exact (e.map_fun f _).trans (congrArg _ (funext fun i ↦ e.apply_symm_apply (x i)))
  · simp only [Equiv.inducedStructure_RelMap, LHom.map_onRelation]
    exact propext ((e.map_rel R _).symm.trans
      (iff_of_eq (congrArg _ (funext fun i ↦ e.apply_symm_apply (x i)))))
  · exact (ℒ.realize_iff_of_equiv e.toEquiv.inducedStructureEquiv Θ).mp hΘ

/-- Isomorphic `L`-structures belong to the exact same `ℒ`-projective classes. -/
theorem pcMem_iff_of_equiv {g : L →ᴸ L'} {Θ : ℒ.Sentence L'} {M N : Type w} [L.Structure M]
    [L.Structure N] (e : M ≃[L] N) : ℒ.PCMem g Θ M ↔ ℒ.PCMem g Θ N :=
  ⟨ℒ.pcMem_of_equiv_aux e, ℒ.pcMem_of_equiv_aux e.symm⟩

/-- Any bijection in a `StrongHomClass` preserves `ℒ`-projective-class membership. -/
theorem pcMem_iff_of_strongHomClass {g : L →ᴸ L'} {Θ : ℒ.Sentence L'} {M N : Type w}
    [L.Structure M] [L.Structure N] {F : Type*} [EquivLike F M N] [StrongHomClass L F M N]
    (e : F) : ℒ.PCMem g Θ M ↔ ℒ.PCMem g Θ N :=
  ℒ.pcMem_iff_of_equiv (StrongHomClass.toEquiv e)

/-- If an expansion of `M` along `h.comp g` satisfies `ℒ.onSentence h Θ`, then `M` lies in
`ℒ.PCMem g Θ`, witnessed by the `h`-reduct. -/
theorem pcMem_of_comp (h : L' →ᴸ L'') (g : L →ᴸ L') {Θ : ℒ.Sentence L'} {M : Type w}
    [Language.Structure L M] [Language.Structure L'' M] [(h.comp g).IsExpansionOn M]
    (hΘ : ℒ.Realize M (ℒ.onSentence h Θ)) : ℒ.PCMem g Θ M := by
  let : L'.Structure M := h.reduct M
  exact ⟨inferInstance, LHom.isExpansionOn_reduct_of_comp h g M,
    (ℒ.realize_onSentence h M Θ).mp hΘ⟩

/-- An `ℒ`-theory over signature `L` is a set of `ℒ`-sentences over `L`. -/
abbrev Theory (L : Language.{u, v}) : Type s := Set (ℒ.Sentence L)

/-- An `L`-structure `M` models an `ℒ`-theory `T` when it satisfies every sentence in `T`. -/
def ModelsTheory (M : Type w) [L.Structure M] (T : ℒ.Theory L) : Prop := ∀ φ ∈ T, ℒ.Realize M φ

/-- Definitional unfolding of `AbstractLogic.ModelsTheory`. -/
theorem modelsTheory_def (M : Type w) [L.Structure M] (T : ℒ.Theory L) :
    ℒ.ModelsTheory M T = ∀ φ ∈ T, ℒ.Realize M φ := rfl

/-- Every `L`-structure models the empty `ℒ`-theory. -/
@[simp] theorem modelsTheory_empty (M : Type w) [L.Structure M] :
    ℒ.ModelsTheory M (∅ : ℒ.Theory L) := fun _ hφ ↦ False.elim (Set.notMem_empty _ hφ)

/-- Modeling a singleton `ℒ`-theory `{φ}` is equivalent to realizing `φ`. -/
@[simp, grind =] theorem modelsTheory_singleton (M : Type w) [L.Structure M] (φ : ℒ.Sentence L) :
    ℒ.ModelsTheory M ({φ} : ℒ.Theory L) ↔ ℒ.Realize M φ := forall_eq

/-- Modeling `insert φ T` is equivalent to realizing `φ` and modeling `T`. -/
@[simp, grind =] theorem modelsTheory_insert (M : Type w) [L.Structure M] (φ : ℒ.Sentence L)
    (T : ℒ.Theory L) : ℒ.ModelsTheory M (insert φ T) ↔ ℒ.Realize M φ ∧ ℒ.ModelsTheory M T :=
  Set.forall_mem_insert

/-- Modeling `T₁ ∪ T₂` is equivalent to modeling both `T₁` and `T₂`. -/
@[simp, grind =] theorem modelsTheory_union (M : Type w) [L.Structure M] (T₁ T₂ : ℒ.Theory L) :
    ℒ.ModelsTheory M (T₁ ∪ T₂) ↔ ℒ.ModelsTheory M T₁ ∧ ℒ.ModelsTheory M T₂ :=
  ⟨fun h ↦ ⟨fun φ hφ ↦ h φ (Or.inl hφ), fun φ hφ ↦ h φ (Or.inr hφ)⟩,
    fun ⟨h₁, h₂⟩ φ hφ ↦ hφ.elim (h₁ φ) (h₂ φ)⟩

/-- Modeling a set union `⋃₀ S` of `ℒ`-theories is equivalent to modeling every `T ∈ S`. -/
@[simp, grind =] theorem modelsTheory_sUnion (M : Type w) [L.Structure M] (S : Set (ℒ.Theory L)) :
    ℒ.ModelsTheory M (⋃₀ S) ↔ ∀ T ∈ S, ℒ.ModelsTheory M T := by
  simp only [modelsTheory_def, Set.mem_sUnion, forall_exists_index, and_imp]
  exact ⟨fun h T hT φ hφ ↦ h φ T hT hφ, fun h φ T hT hφ ↦ h T hT φ hφ⟩

/-- Modeling an indexed union `⋃ i, f i` of `ℒ`-theories is equivalent to modeling each `f i`. -/
@[simp, grind =] theorem modelsTheory_iUnion {ι : Sort*} (M : Type w) [L.Structure M]
    (f : ι → ℒ.Theory L) : ℒ.ModelsTheory M (⋃ i, f i) ↔ ∀ i, ℒ.ModelsTheory M (f i) := by
  simp only [modelsTheory_def, Set.mem_iUnion, forall_exists_index]
  exact ⟨fun h i φ hφ ↦ h φ i hφ, fun h φ i hφ ↦ h i φ hφ⟩

/-- Isomorphic `L`-structures model the exact same `ℒ`-theories. -/
theorem modelsTheory_iff_of_equiv {M N : Type w} [L.Structure M] [L.Structure N] (e : M ≃[L] N)
    (T : ℒ.Theory L) : ℒ.ModelsTheory M T ↔ ℒ.ModelsTheory N T :=
  forall₂_congr fun φ _ ↦ ℒ.realize_iff_of_equiv e φ

/-- Pushforward of an `ℒ`-theory along a signature homomorphism `g : L →ᴸ L'`. -/
def onTheory (g : L →ᴸ L') (T : ℒ.Theory L) : ℒ.Theory L' := ℒ.onSentence g '' T

/-- Definitional unfolding of `AbstractLogic.onTheory`. -/
theorem onTheory_def (g : L →ᴸ L') (T : ℒ.Theory L) : ℒ.onTheory g T = ℒ.onSentence g '' T := rfl

/-- Pushing forward the empty `ℒ`-theory along `g` yields the empty theory. -/
@[simp, grind =] theorem onTheory_empty (g : L →ᴸ L') : ℒ.onTheory g (∅ : ℒ.Theory L) = ∅ :=
  Set.image_empty _

/-- Pushing forward a singleton `ℒ`-theory `{φ}` along `g` yields `{ℒ.onSentence g φ}`. -/
@[simp, grind =] theorem onTheory_singleton (g : L →ᴸ L') (φ : ℒ.Sentence L) :
    ℒ.onTheory g ({φ} : ℒ.Theory L) = {ℒ.onSentence g φ} := Set.image_singleton

/-- Pushing forward `insert φ T` along `g` inserts `ℒ.onSentence g φ` into `ℒ.onTheory g T`. -/
@[simp, grind =] theorem onTheory_insert (g : L →ᴸ L') (φ : ℒ.Sentence L) (T : ℒ.Theory L) :
    ℒ.onTheory g (insert φ T) = insert (ℒ.onSentence g φ) (ℒ.onTheory g T) := Set.image_insert_eq

/-- Pushing forward a union `T₁ ∪ T₂` of `ℒ`-theories distributes over union. -/
@[simp, grind =] theorem onTheory_union (g : L →ᴸ L') (T₁ T₂ : ℒ.Theory L) :
    ℒ.onTheory g (T₁ ∪ T₂) = ℒ.onTheory g T₁ ∪ ℒ.onTheory g T₂ := Set.image_union _ _ _

/-- Pushing forward an `ℒ`-theory along the identity signature homomorphism fixes it. -/
@[simp, grind =] theorem onTheory_id (T : ℒ.Theory L) : ℒ.onTheory (LHom.id L) T = T := by
  ext φ; simp [onTheory_def]

/-- Pushing forward an `ℒ`-theory along a composite signature homomorphism composes pushforwards. -/
@[simp, grind =] theorem onTheory_comp (h : L' →ᴸ L'') (g : L →ᴸ L') (T : ℒ.Theory L) :
    ℒ.onTheory (h.comp g) T = ℒ.onTheory h (ℒ.onTheory g T) := by
  ext χ; simp [onTheory_def, Set.mem_image]

/-- An expansion along `g` models `ℒ.onTheory g T` if and only if the base structure models `T`. -/
@[simp, grind =] theorem modelsTheory_onTheory (g : L →ᴸ L') (M : Type w)
    [Language.Structure L M] [Language.Structure L' M] [g.IsExpansionOn M] (T : ℒ.Theory L) :
    ℒ.ModelsTheory M (ℒ.onTheory g T) ↔ ℒ.ModelsTheory M T := by
  simp [modelsTheory_def, onTheory_def]

/-- An `L'`-structure `M` models `ℒ.onTheory g T` if and only if its `g`-reduct models `T`. -/
theorem modelsTheory_onTheory_reduct (g : L →ᴸ L') (M : Type w) [L'.Structure M]
    (T : ℒ.Theory L) :
    ℒ.ModelsTheory M (ℒ.onTheory g T) ↔ @ModelsTheory ℒ L M (g.reduct M) T := by
  let := g.reduct M; exact ℒ.modelsTheory_onTheory g M T

/-- An `ℒ`-theory `T` over `L` is satisfiable if it admits a nonempty model in `Type w`. -/
def IsSatisfiable (T : ℒ.Theory L) : Prop :=
  ∃ (M : Type w) (S : L.Structure M), Nonempty M ∧ @ModelsTheory ℒ L M S T

/-- Definitional unfolding of `AbstractLogic.IsSatisfiable`. -/
theorem isSatisfiable_def (T : ℒ.Theory L) :
    ℒ.IsSatisfiable T =
      ∃ (M : Type w) (S : L.Structure M), Nonempty M ∧ @ModelsTheory ℒ L M S T := rfl

/-- The empty `ℒ`-theory over any signature is satisfiable. -/
@[simp] theorem isSatisfiable_empty (L : Language.{u, v}) : ℒ.IsSatisfiable (∅ : ℒ.Theory L) := by
  let S : L.Structure PUnit.{w + 1} := Inhabited.trivialStructure L
  exact ⟨PUnit.{w + 1}, S, inferInstance, @modelsTheory_empty ℒ L PUnit.{w + 1} S⟩

/-- If the pushforward theory `ℒ.onTheory g T` is satisfiable, then `T` is satisfiable. -/
theorem isSatisfiable_of_onTheory (g : L →ᴸ L') {T : ℒ.Theory L}
    (h : ℒ.IsSatisfiable (ℒ.onTheory g T)) : ℒ.IsSatisfiable T := by
  obtain ⟨M, S', hne, hM⟩ := h
  exact ⟨M, @LHom.reduct L L' g M S', hne, (@modelsTheory_onTheory_reduct ℒ L L' g M S' T).mp hM⟩

/-- Along a symbol-wise injective signature homomorphism `g`, `ℒ.onTheory g T` is satisfiable if
and only if `T` is satisfiable. -/
theorem isSatisfiable_onTheory_iff {g : L →ᴸ L'} (hg : g.Injective) {T : ℒ.Theory L} :
    ℒ.IsSatisfiable (ℒ.onTheory g T) ↔ ℒ.IsSatisfiable T := by
  classical
  refine ⟨ℒ.isSatisfiable_of_onTheory g, fun ⟨M, S, hne, hM⟩ ↦ ?_⟩
  let : Inhabited M := Classical.inhabited_of_nonempty hne
  let : L.Structure M := S
  let S' : L'.Structure M := g.defaultExpansion M
  have : @LHom.IsExpansionOn L L' g M S S' := hg.isExpansionOn_default M
  exact ⟨M, S', hne, (@modelsTheory_onTheory ℒ L L' g M S S' inferInstance T).mpr hM⟩

/-- An `ℒ`-theory `T` is finitely satisfiable if every finite subset `T₀ ⊆ T` is satisfiable. -/
def IsFinitelySatisfiable (T : ℒ.Theory L) : Prop :=
  ∀ T₀ : Set (ℒ.Sentence L), T₀.Finite → T₀ ⊆ T → ℒ.IsSatisfiable T₀

/-- Definitional unfolding of `AbstractLogic.IsFinitelySatisfiable`. -/
theorem isFinitelySatisfiable_def (T : ℒ.Theory L) :
    ℒ.IsFinitelySatisfiable T =
      ∀ T₀ : Set (ℒ.Sentence L), T₀.Finite → T₀ ⊆ T → ℒ.IsSatisfiable T₀ := rfl

/-- Characterization of finite satisfiability via `Finset` subtheories. -/
theorem isFinitelySatisfiable_iff_finset {T : ℒ.Theory L} :
    ℒ.IsFinitelySatisfiable T ↔
      ∀ T₀ : Finset (ℒ.Sentence L),
        (T₀ : Set (ℒ.Sentence L)) ⊆ T → ℒ.IsSatisfiable (T₀ : Set (ℒ.Sentence L)) :=
  ⟨fun h T₀ hT₀ ↦ h T₀ T₀.finite_toSet hT₀,
    fun h _ hfin hT₀ ↦ by simpa using h hfin.toFinset (by simpa using hT₀)⟩

/-- Semantic entailment `T ⊨_ℒ φ`: every nonempty `L`-structure in `Type w` modeling `T` satisfies
`φ`. -/
def Entails (T : ℒ.Theory L) (φ : ℒ.Sentence L) : Prop :=
  ∀ (M : Type w) [L.Structure M] [Nonempty M], ℒ.ModelsTheory M T → ℒ.Realize M φ

/-- Definitional unfolding of `AbstractLogic.Entails`. -/
theorem entails_def (T : ℒ.Theory L) (φ : ℒ.Sentence L) :
    ℒ.Entails T φ =
      ∀ (M : Type w) [L.Structure M] [Nonempty M], ℒ.ModelsTheory M T → ℒ.Realize M φ := rfl

/-- Every sentence belonging to `T` is semantically entailed by `T`. -/
theorem entails_of_mem {T : ℒ.Theory L} {φ : ℒ.Sentence L} (hφ : φ ∈ T) : ℒ.Entails T φ :=
  fun _ _ _ hM ↦ hM φ hφ

/-- Two `L`-structures `M` and `N` in `Type w` are `ℒ`-equivalent (`M ≡_ℒ N`) if they satisfy the
exact same `ℒ`-sentences over `L`. -/
def Equiv (M N : Type w) [L.Structure M] [L.Structure N] : Prop :=
  ∀ φ : ℒ.Sentence L, ℒ.Realize M φ ↔ ℒ.Realize N φ

/-- Definitional unfolding of `AbstractLogic.Equiv`. -/
theorem equiv_def (M N : Type w) [L.Structure M] [L.Structure N] :
    ℒ.Equiv (L := L) M N = ∀ φ : ℒ.Sentence L, ℒ.Realize M φ ↔ ℒ.Realize N φ := rfl

/-- Symmetry equivalence for `AbstractLogic.Equiv`. -/
theorem equiv_comm (M N : Type w) [L.Structure M] [L.Structure N] :
    ℒ.Equiv (L := L) M N ↔ ℒ.Equiv (L := L) N M := ⟨fun h φ ↦ (h φ).symm, fun h φ ↦ (h φ).symm⟩

/-- The complete `ℒ`-theory `Th_ℒ(M)` of an `L`-structure `M` is `{φ | ℒ.Realize M φ}`. -/
def completeTheory (M : Type w) [L.Structure M] : ℒ.Theory L := {φ | ℒ.Realize M φ}

/-- Definitional unfolding of `AbstractLogic.completeTheory`. -/
theorem completeTheory_def (M : Type w) [L.Structure M] :
    ℒ.completeTheory (L := L) M = {φ | ℒ.Realize M φ} := rfl

/-- Every structure models its own complete `ℒ`-theory. -/
@[simp] theorem modelsTheory_completeTheory (M : Type w) [L.Structure M] :
    ℒ.ModelsTheory M (ℒ.completeTheory (L := L) M) := fun _ hφ ↦ hφ

/-- Two `L`-structures are `ℒ`-equivalent if and only if they have the same complete `ℒ`-theory. -/
theorem equiv_iff_completeTheory_eq {M N : Type w} [L.Structure M] [L.Structure N] :
    ℒ.Equiv (L := L) M N ↔ ℒ.completeTheory (L := L) M = ℒ.completeTheory (L := L) N := by
  simp [equiv_def, completeTheory_def, Set.ext_iff]

/-- Isomorphic `L`-structures have identical complete `ℒ`-theories. -/
theorem completeTheory_eq_of_equiv {M N : Type w} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    ℒ.completeTheory (L := L) M = ℒ.completeTheory (L := L) N :=
  (ℒ.equiv_iff_completeTheory_eq).mp (ℒ.realize_iff_of_equiv e)

end BasicExplicit

section BasicImplicit

variable {ℒ : AbstractLogic.{u, v, w, s}} {L L' L'' : Language.{u, v}}

/-- Semantic equivalence of `φ` and `ψ` holds if and only if they have identical models. -/
theorem sentenceEquiv_iff {φ ψ : ℒ.Sentence L} :
    ℒ.SentenceEquiv φ ψ ↔ ∀ (M : Type w) [L.Structure M], ℒ.Realize M φ ↔ ℒ.Realize M ψ := Iff.rfl

/-- Semantically equivalent `ℒ`-sentences have identical satisfaction in every `L`-structure. -/
theorem SentenceEquiv.realize_iff {φ ψ : ℒ.Sentence L} (h : ℒ.SentenceEquiv φ ψ) (M : Type w)
    [L.Structure M] : ℒ.Realize M φ ↔ ℒ.Realize M ψ := h M

/-- Semantic equivalence of `ℒ`-sentences is reflexive. -/
@[refl, simp] theorem SentenceEquiv.refl (φ : ℒ.Sentence L) : ℒ.SentenceEquiv φ φ :=
  fun _ _ ↦ Iff.rfl

/-- Semantic equivalence of `ℒ`-sentences is symmetric. -/
@[symm] theorem SentenceEquiv.symm {φ ψ : ℒ.Sentence L} (h : ℒ.SentenceEquiv φ ψ) :
    ℒ.SentenceEquiv ψ φ := fun M _ ↦ (h M).symm

/-- Semantic equivalence of `ℒ`-sentences is transitive. -/
@[trans] theorem SentenceEquiv.trans {φ ψ χ : ℒ.Sentence L} (h₁ : ℒ.SentenceEquiv φ ψ)
    (h₂ : ℒ.SentenceEquiv ψ χ) : ℒ.SentenceEquiv φ χ := fun M _ ↦ (h₁ M).trans (h₂ M)

/-- Sentence renaming along a signature homomorphism preserves semantic equivalence. -/
theorem SentenceEquiv.onSentence (g : L →ᴸ L') {φ ψ : ℒ.Sentence L} (h : ℒ.SentenceEquiv φ ψ) :
    ℒ.SentenceEquiv (ℒ.onSentence g φ) (ℒ.onSentence g ψ) := by
  intro M _; rw [ℒ.realize_reduct g M φ, ℒ.realize_reduct g M ψ]; exact @h M (g.reduct M)

/-- Characterization of `AbstractLogic.IsElementaryClass` as definability by a single sentence. -/
theorem isElementaryClass_iff {K : ∀ (M : Type w) [L.Structure M], Prop} :
    ℒ.IsElementaryClass K ↔
      ∃ φ : ℒ.Sentence L, ∀ (M : Type w) [L.Structure M], K M ↔ ℒ.Realize M φ := Iff.rfl

/-- Every `ℒ`-elementary class is invariant under `L`-isomorphisms. -/
theorem IsElementaryClass.iff_of_equiv {K : ∀ (M : Type w) [L.Structure M], Prop}
    (hK : ℒ.IsElementaryClass K) {M N : Type w} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    K M ↔ K N := by
  obtain ⟨φ, hφ⟩ := hK; exact (hφ M).trans ((ℒ.realize_iff_of_equiv e φ).trans (hφ N).symm)

/-- Characterization of `AbstractLogic.PCMem` via existence of an expansion realizing `Θ`. -/
theorem pcMem_iff {g : L →ᴸ L'} {Θ : ℒ.Sentence L'} {M : Type w} [L.Structure M] :
    ℒ.PCMem g Θ M ↔
      ∃ S : L'.Structure M, @LHom.IsExpansionOn L L' g M _ S ∧ @AbstractLogic.Realize ℒ L' M S Θ :=
  Iff.rfl

/-- Projective classes pull back along composite signature homomorphisms. -/
theorem PCMem.of_comp_pcMem {h : L' →ᴸ L''} {g : L →ᴸ L'} {Θ : ℒ.Sentence L'} {M : Type w}
    [L.Structure M] (hM : ℒ.PCMem (h.comp g) (ℒ.onSentence h Θ) M) : ℒ.PCMem g Θ M := by
  obtain ⟨S'', hS'', hΘ⟩ := hM; exact ℒ.pcMem_of_comp h g hΘ

/-- Semantically equivalent `L'`-sentences define the same projective class along `g`. -/
theorem PCMem.congr_sentence {g : L →ᴸ L'} {Θ₁ Θ₂ : ℒ.Sentence L'} (hΘ : ℒ.SentenceEquiv Θ₁ Θ₂)
    {M : Type w} [L.Structure M] : ℒ.PCMem g Θ₁ M ↔ ℒ.PCMem g Θ₂ M :=
  exists_congr fun S ↦ and_congr_right fun _ ↦ @hΘ M S

/-- Characterization of `AbstractLogic.ModelsTheory` by universal quantification over `T`. -/
theorem modelsTheory_iff {M : Type w} [L.Structure M] {T : ℒ.Theory L} :
    ℒ.ModelsTheory M T ↔ ∀ φ ∈ T, ℒ.Realize M φ := Iff.rfl

/-- A model of an `ℒ`-theory `T` realizes every sentence `φ ∈ T`. -/
theorem ModelsTheory.realize_of_mem {M : Type w} [L.Structure M] {T : ℒ.Theory L}
    (h : ℒ.ModelsTheory M T) {φ : ℒ.Sentence L} (hφ : φ ∈ T) : ℒ.Realize M φ := h φ hφ

/-- Modeling an `ℒ`-theory is contravariant with respect to subset inclusion. -/
theorem ModelsTheory.mono {M : Type w} [L.Structure M] {T₁ T₂ : ℒ.Theory L}
    (h : ℒ.ModelsTheory M T₂) (hsub : T₁ ⊆ T₂) : ℒ.ModelsTheory M T₁ := fun φ hφ ↦ h φ (hsub hφ)

/-- Membership in the pushforward theory `ℒ.onTheory g T`. -/
@[simp, grind =] theorem mem_onTheory_iff {g : L →ᴸ L'} {T : ℒ.Theory L} {ψ : ℒ.Sentence L'} :
    ψ ∈ ℒ.onTheory g T ↔ ∃ φ ∈ T, ℒ.onSentence g φ = ψ := Iff.rfl

/-- Characterization of `AbstractLogic.IsSatisfiable` via existence of a nonempty model in
`Type w`. -/
theorem isSatisfiable_iff {T : ℒ.Theory L} :
    ℒ.IsSatisfiable T ↔
      ∃ (M : Type w) (S : L.Structure M), Nonempty M ∧ @ModelsTheory ℒ L M S T := Iff.rfl

/-- Any nonempty model of `T` in `Type w` witnesses satisfiability of `T`. -/
theorem ModelsTheory.isSatisfiable {M : Type w} [L.Structure M] [Nonempty M] {T : ℒ.Theory L}
    (h : ℒ.ModelsTheory M T) : ℒ.IsSatisfiable T := ⟨M, inferInstance, inferInstance, h⟩

/-- Satisfiability is downward closed under subset inclusion of theories. -/
theorem IsSatisfiable.mono {T₁ T₂ : ℒ.Theory L} (h : ℒ.IsSatisfiable T₂) (hsub : T₁ ⊆ T₂) :
    ℒ.IsSatisfiable T₁ := by
  obtain ⟨M, S, hne, hM⟩ := h; exact ⟨M, S, hne, @ModelsTheory.mono ℒ L M S T₁ T₂ hM hsub⟩

/-- Characterization of `AbstractLogic.IsFinitelySatisfiable` via finite subtheories. -/
theorem isFinitelySatisfiable_iff {T : ℒ.Theory L} :
    ℒ.IsFinitelySatisfiable T ↔
      ∀ T₀ : Set (ℒ.Sentence L), T₀.Finite → T₀ ⊆ T → ℒ.IsSatisfiable T₀ := Iff.rfl

/-- Every satisfiable `ℒ`-theory is finitely satisfiable. -/
theorem IsSatisfiable.isFinitelySatisfiable {T : ℒ.Theory L} (h : ℒ.IsSatisfiable T) :
    ℒ.IsFinitelySatisfiable T := fun _ _ hsub ↦ h.mono hsub

/-- Finite satisfiability is downward closed under subset inclusion of theories. -/
theorem IsFinitelySatisfiable.mono {T₁ T₂ : ℒ.Theory L} (h : ℒ.IsFinitelySatisfiable T₂)
    (hsub : T₁ ⊆ T₂) : ℒ.IsFinitelySatisfiable T₁ := fun T₀ hfin hT₀ ↦ h T₀ hfin (hT₀.trans hsub)

/-- The empty `ℒ`-theory over any signature is finitely satisfiable. -/
@[simp] theorem isFinitelySatisfiable_empty (ℒ : AbstractLogic.{u, v, w, s})
    (L : Language.{u, v}) : ℒ.IsFinitelySatisfiable (∅ : ℒ.Theory L) :=
  (ℒ.isSatisfiable_empty L).isFinitelySatisfiable

/-- Characterization of `AbstractLogic.Entails` via nonempty models of `T` in `Type w`. -/
theorem entails_iff {T : ℒ.Theory L} {φ : ℒ.Sentence L} :
    ℒ.Entails T φ ↔
      ∀ (M : Type w) [L.Structure M] [Nonempty M], ℒ.ModelsTheory M T → ℒ.Realize M φ := Iff.rfl

/-- Semantic entailment is monotone in the hypothesis theory. -/
theorem Entails.mono {T₁ T₂ : ℒ.Theory L} {φ : ℒ.Sentence L} (h : ℒ.Entails T₁ φ)
    (hsub : T₁ ⊆ T₂) : ℒ.Entails T₂ φ := fun M _ _ hM ↦ h M (hM.mono hsub)

/-- Transitivity of semantic entailment across theories. -/
theorem Entails.trans {T₁ T₂ : ℒ.Theory L} {φ : ℒ.Sentence L} (h₁ : ∀ ψ ∈ T₂, ℒ.Entails T₁ ψ)
    (h₂ : ℒ.Entails T₂ φ) : ℒ.Entails T₁ φ := fun M _ _ hM ↦ h₂ M fun ψ hψ ↦ h₁ ψ hψ M hM

/-- Cut law for semantic entailment. -/
theorem Entails.cut {T : ℒ.Theory L} {ψ φ : ℒ.Sentence L} (hψ : ℒ.Entails T ψ)
    (hφ : ℒ.Entails (insert ψ T) φ) : ℒ.Entails T φ :=
  fun M _ _ hM ↦ hφ M ((ℒ.modelsTheory_insert M ψ T).mpr ⟨hψ M hM, hM⟩)

/-- Semantic entailment is preserved under pushing forward along any signature homomorphism. -/
theorem Entails.onTheory (g : L →ᴸ L') {T : ℒ.Theory L} {φ : ℒ.Sentence L} (h : ℒ.Entails T φ) :
    ℒ.Entails (ℒ.onTheory g T) (ℒ.onSentence g φ) := by
  intro M _ _ hM; rw [ℒ.realize_reduct g M φ]
  exact @h M (g.reduct M) _ ((ℒ.modelsTheory_onTheory_reduct g M T).mp hM)

/-- Characterization of `AbstractLogic.Equiv` by agreement on all `ℒ`-sentences over `L`. -/
theorem equiv_iff {M N : Type w} [L.Structure M] [L.Structure N] :
    ℒ.Equiv (L := L) M N ↔ ∀ φ : ℒ.Sentence L, ℒ.Realize M φ ↔ ℒ.Realize N φ := Iff.rfl

/-- `ℒ`-equivalent structures agree on the satisfaction of every `ℒ`-sentence. -/
theorem Equiv.realize_iff {M N : Type w} [L.Structure M] [L.Structure N]
    (h : ℒ.Equiv (L := L) M N) (φ : ℒ.Sentence L) : ℒ.Realize M φ ↔ ℒ.Realize N φ := h φ

/-- `ℒ`-equivalence of structures is reflexive. -/
@[refl, simp] theorem Equiv.refl (M : Type w) [L.Structure M] : ℒ.Equiv (L := L) M M :=
  fun _ ↦ Iff.rfl

/-- `ℒ`-equivalence of structures is symmetric. -/
@[symm] theorem Equiv.symm {M N : Type w} [L.Structure M] [L.Structure N]
    (h : ℒ.Equiv (L := L) M N) : ℒ.Equiv (L := L) N M := fun φ ↦ (h φ).symm

/-- `ℒ`-equivalence of structures is transitive. -/
@[trans] theorem Equiv.trans {M N P : Type w} [L.Structure M] [L.Structure N] [L.Structure P]
    (h₁ : ℒ.Equiv (L := L) M N) (h₂ : ℒ.Equiv (L := L) N P) : ℒ.Equiv (L := L) M P :=
  fun φ ↦ (h₁ φ).trans (h₂ φ)

/-- Isomorphic `L`-structures are `ℒ`-equivalent. -/
theorem Equiv.of_equiv {M N : Type w} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    ℒ.Equiv (L := L) M N := ℒ.realize_iff_of_equiv e

/-- `ℒ`-equivalent structures model the same `ℒ`-theories. -/
theorem Equiv.modelsTheory_iff {M N : Type w} [L.Structure M] [L.Structure N]
    (h : ℒ.Equiv (L := L) M N) (T : ℒ.Theory L) : ℒ.ModelsTheory M T ↔ ℒ.ModelsTheory N T :=
  forall₂_congr fun φ _ ↦ h φ

/-- `ℒ`-equivalence is preserved under taking `g`-reducts along `g : L →ᴸ L'`. -/
theorem Equiv.reduct (g : L →ᴸ L') {M N : Type w} [L'.Structure M] [L'.Structure N]
    (h : ℒ.Equiv (L := L') M N) : @Equiv ℒ L M N (g.reduct M) (g.reduct N) := by
  intro φ; rw [← ℒ.realize_reduct g M φ, ← ℒ.realize_reduct g N φ]; exact h (ℒ.onSentence g φ)

/-- Membership in the complete `ℒ`-theory of `M` is equivalent to satisfaction in `M`. -/
@[simp, grind =] theorem mem_completeTheory_iff {M : Type w} [L.Structure M] {φ : ℒ.Sentence L} :
    φ ∈ ℒ.completeTheory (L := L) M ↔ ℒ.Realize M φ := Iff.rfl

/-- An `L`-structure `M` models `T` if and only if `T` is a subset of `ℒ.completeTheory M`. -/
theorem modelsTheory_iff_subset_completeTheory {M : Type w} [L.Structure M] {T : ℒ.Theory L} :
    ℒ.ModelsTheory M T ↔ T ⊆ ℒ.completeTheory (L := L) M := Iff.rfl

/-- The complete `ℒ`-theory of any nonempty `L`-structure in `Type w` is satisfiable. -/
theorem isSatisfiable_completeTheory (ℒ : AbstractLogic.{u, v, w, s}) {L : Language.{u, v}}
    (M : Type w) [L.Structure M] [Nonempty M] :
    ℒ.IsSatisfiable (ℒ.completeTheory (L := L) M) :=
  (ℒ.modelsTheory_completeTheory M).isSatisfiable

end BasicImplicit

/-! ### Expressive Reducibility and Expressive Equivalence -/

/-- Expressive reducibility `ℒ₁ ≤_expr ℒ₂`: every `ℒ₁`-sentence has an equivalent `ℒ₂`-sentence. -/
def ExpressivelyLe (ℒ₁ : AbstractLogic.{u, v, w, s₁}) (ℒ₂ : AbstractLogic.{u, v, w, s₂}) : Prop :=
  ∀ {L : Language.{u, v}} (φ : ℒ₁.Sentence L),
    ∃ ψ : ℒ₂.Sentence L, ∀ (M : Type w) [L.Structure M], ℒ₁.Realize M φ ↔ ℒ₂.Realize M ψ

/-- Definitional unfolding of `AbstractLogic.ExpressivelyLe`. -/
theorem expressivelyLe_def (ℒ₁ : AbstractLogic.{u, v, w, s₁}) (ℒ₂ : AbstractLogic.{u, v, w, s₂}) :
    ℒ₁.ExpressivelyLe ℒ₂ =
      ∀ {L : Language.{u, v}} (φ : ℒ₁.Sentence L),
        ∃ ψ : ℒ₂.Sentence L, ∀ (M : Type w) [L.Structure M], ℒ₁.Realize M φ ↔ ℒ₂.Realize M ψ := rfl

/-- Two abstract logics are expressively equivalent (`ℒ₁ ≡_expr ℒ₂`) by mutual reducibility. -/
def ExpressivelyEquiv (ℒ₁ : AbstractLogic.{u, v, w, s₁})
    (ℒ₂ : AbstractLogic.{u, v, w, s₂}) : Prop := ℒ₁.ExpressivelyLe ℒ₂ ∧ ℒ₂.ExpressivelyLe ℒ₁

/-- Definitional unfolding of `AbstractLogic.ExpressivelyEquiv`. -/
theorem expressivelyEquiv_def (ℒ₁ : AbstractLogic.{u, v, w, s₁})
    (ℒ₂ : AbstractLogic.{u, v, w, s₂}) :
    ℒ₁.ExpressivelyEquiv ℒ₂ = (ℒ₁.ExpressivelyLe ℒ₂ ∧ ℒ₂.ExpressivelyLe ℒ₁) := rfl

/-- Symmetry equivalence for `AbstractLogic.ExpressivelyEquiv`. -/
theorem expressivelyEquiv_comm (ℒ₁ : AbstractLogic.{u, v, w, s₁})
    (ℒ₂ : AbstractLogic.{u, v, w, s₂}) :
    ℒ₁.ExpressivelyEquiv ℒ₂ ↔ ℒ₂.ExpressivelyEquiv ℒ₁ := and_comm

/-- Expressive reducibility is reflexive. -/
@[refl, simp] theorem ExpressivelyLe.refl (ℒ : AbstractLogic.{u, v, w, s}) : ℒ.ExpressivelyLe ℒ :=
  fun φ ↦ ⟨φ, fun _ _ ↦ Iff.rfl⟩

/-- Expressive equivalence of abstract logics is reflexive. -/
@[refl, simp] theorem ExpressivelyEquiv.refl (ℒ : AbstractLogic.{u, v, w, s}) :
    ℒ.ExpressivelyEquiv ℒ := ⟨ExpressivelyLe.refl ℒ, ExpressivelyLe.refl ℒ⟩

section ExpressivePreorder

variable {ℒ₁ : AbstractLogic.{u, v, w, s₁}} {ℒ₂ : AbstractLogic.{u, v, w, s₂}}
  {ℒ₃ : AbstractLogic.{u, v, w, s₃}} {L L' : Language.{u, v}}

/-- Characterization of `AbstractLogic.ExpressivelyLe` via sentence-by-sentence translation. -/
theorem expressivelyLe_iff :
    ℒ₁.ExpressivelyLe ℒ₂ ↔
      ∀ {L : Language.{u, v}} (φ : ℒ₁.Sentence L),
        ∃ ψ : ℒ₂.Sentence L, ∀ (M : Type w) [L.Structure M], ℒ₁.Realize M φ ↔ ℒ₂.Realize M ψ :=
  Iff.rfl

/-- Expressive reducibility is transitive across independent sentence universes. -/
@[trans] theorem ExpressivelyLe.trans (h₁₂ : ℒ₁.ExpressivelyLe ℒ₂) (h₂₃ : ℒ₂.ExpressivelyLe ℒ₃) :
    ℒ₁.ExpressivelyLe ℒ₃ := by
  intro L φ; obtain ⟨ψ, hψ⟩ := h₁₂ φ; obtain ⟨χ, hχ⟩ := h₂₃ ψ
  exact ⟨χ, fun M _ ↦ (hψ M).trans (hχ M)⟩

/-- If `ℒ₁ ≤_expr ℒ₂`, every `ℒ₁`-elementary class is `ℒ₂`-elementary. -/
theorem ExpressivelyLe.isElementaryClass (h : ℒ₁.ExpressivelyLe ℒ₂)
    {K : ∀ (M : Type w) [L.Structure M], Prop} (hK : ℒ₁.IsElementaryClass K) :
    ℒ₂.IsElementaryClass K := by
  obtain ⟨φ, hφ⟩ := hK; obtain ⟨ψ, hψ⟩ := h φ; exact ⟨ψ, fun M _ ↦ (hφ M).trans (hψ M)⟩

/-- If `ℒ₁ ≤_expr ℒ₂`, every `ℒ₁`-projective class along `g` is `ℒ₂`-projective along `g`. -/
theorem ExpressivelyLe.exists_pcMem_iff (h : ℒ₁.ExpressivelyLe ℒ₂) (g : L →ᴸ L')
    (Θ : ℒ₁.Sentence L') :
    ∃ Θ' : ℒ₂.Sentence L', ∀ (M : Type w) [L.Structure M], ℒ₁.PCMem g Θ M ↔ ℒ₂.PCMem g Θ' M := by
  obtain ⟨Θ', hΘ'⟩ := h Θ
  exact ⟨Θ', fun M _ ↦ exists_congr fun S ↦ and_congr_right fun _ ↦ @hΘ' M S⟩

/-- If `ℒ₁ ≤_expr ℒ₂`, then `ℒ₂`-equivalence of structures implies `ℒ₁`-equivalence. -/
theorem ExpressivelyLe.equiv_of_equiv (h : ℒ₁.ExpressivelyLe ℒ₂) {M N : Type w} [L.Structure M]
    [L.Structure N] (hMN : ℒ₂.Equiv (L := L) M N) : ℒ₁.Equiv (L := L) M N := by
  intro φ; obtain ⟨ψ, hψ⟩ := h φ; exact (hψ M).trans ((hMN ψ).trans (hψ N).symm)

/-- If `ℒ₁ ≤_expr ℒ₂`, every `ℒ₁`-theory translates to an `ℒ₂`-theory with the same models. -/
theorem ExpressivelyLe.exists_theory_modelsTheory_iff (h : ℒ₁.ExpressivelyLe ℒ₂)
    (T : ℒ₁.Theory L) :
    ∃ T' : ℒ₂.Theory L, ∀ (M : Type w) [L.Structure M],
      ℒ₁.ModelsTheory M T ↔ ℒ₂.ModelsTheory M T' := by
  classical
  choose τ hτ using fun φ : ℒ₁.Sentence L ↦ h φ
  refine ⟨τ '' T, fun M _ ↦ ?_⟩
  simp only [modelsTheory_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun φ _ ↦ hτ φ M

/-- If `ℒ₁ ≤_expr ℒ₂`, every `ℒ₁`-theory translates to an `ℒ₂`-theory with identical models and
satisfiability. -/
theorem ExpressivelyLe.exists_theory_isSatisfiable_iff (h : ℒ₁.ExpressivelyLe ℒ₂)
    (T : ℒ₁.Theory L) :
    ∃ T' : ℒ₂.Theory L,
      (∀ (M : Type w) [L.Structure M], ℒ₁.ModelsTheory M T ↔ ℒ₂.ModelsTheory M T') ∧
        (ℒ₁.IsSatisfiable T ↔ ℒ₂.IsSatisfiable T') := by
  obtain ⟨T', hT'⟩ := h.exists_theory_modelsTheory_iff T
  exact ⟨T', hT', exists_congr fun M ↦ exists_congr fun S ↦ and_congr_right fun _ ↦ @hT' M S⟩

/-- Characterization of `AbstractLogic.ExpressivelyEquiv` as mutual expressive reducibility. -/
theorem expressivelyEquiv_iff :
    ℒ₁.ExpressivelyEquiv ℒ₂ ↔ ℒ₁.ExpressivelyLe ℒ₂ ∧ ℒ₂.ExpressivelyLe ℒ₁ := Iff.rfl

/-- Left expressive reducibility projection of `AbstractLogic.ExpressivelyEquiv`. -/
theorem ExpressivelyEquiv.le_left (h : ℒ₁.ExpressivelyEquiv ℒ₂) : ℒ₁.ExpressivelyLe ℒ₂ := h.1

/-- Right expressive reducibility projection of `AbstractLogic.ExpressivelyEquiv`. -/
theorem ExpressivelyEquiv.le_right (h : ℒ₁.ExpressivelyEquiv ℒ₂) : ℒ₂.ExpressivelyLe ℒ₁ := h.2

/-- Expressive equivalence of abstract logics is symmetric. -/
@[symm] theorem ExpressivelyEquiv.symm (h : ℒ₁.ExpressivelyEquiv ℒ₂) : ℒ₂.ExpressivelyEquiv ℒ₁ :=
  ⟨h.2, h.1⟩

/-- Expressive equivalence of abstract logics is transitive. -/
@[trans] theorem ExpressivelyEquiv.trans (h₁₂ : ℒ₁.ExpressivelyEquiv ℒ₂)
    (h₂₃ : ℒ₂.ExpressivelyEquiv ℒ₃) : ℒ₁.ExpressivelyEquiv ℒ₃ :=
  ⟨ExpressivelyLe.trans h₁₂.1 h₂₃.1, ExpressivelyLe.trans h₂₃.2 h₁₂.2⟩

/-- Expressively equivalent logics have the exact same elementary classes over every signature. -/
theorem ExpressivelyEquiv.isElementaryClass_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂)
    {K : ∀ (M : Type w) [L.Structure M], Prop} :
    ℒ₁.IsElementaryClass K ↔ ℒ₂.IsElementaryClass K :=
  ⟨ExpressivelyLe.isElementaryClass h.1, ExpressivelyLe.isElementaryClass h.2⟩

/-- Expressively equivalent logics define the exact same projective classes along `g : L →ᴸ L'`. -/
theorem ExpressivelyEquiv.exists_pcMem_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) (g : L →ᴸ L')
    (K : ∀ (M : Type w) [L.Structure M], Prop) :
    (∃ Θ : ℒ₁.Sentence L', ∀ (M : Type w) [L.Structure M], K M ↔ ℒ₁.PCMem g Θ M) ↔
      (∃ Θ' : ℒ₂.Sentence L', ∀ (M : Type w) [L.Structure M], K M ↔ ℒ₂.PCMem g Θ' M) := by
  constructor
  · rintro ⟨Θ, hΘ⟩; obtain ⟨Θ', hΘ'⟩ := ExpressivelyLe.exists_pcMem_iff h.1 g Θ
    exact ⟨Θ', fun M _ ↦ (hΘ M).trans (hΘ' M)⟩
  · rintro ⟨Θ', hΘ'⟩; obtain ⟨Θ, hΘ⟩ := ExpressivelyLe.exists_pcMem_iff h.2 g Θ'
    exact ⟨Θ, fun M _ ↦ (hΘ' M).trans (hΘ M)⟩

/-- Expressively equivalent logics induce identical equivalence relations on structures. -/
theorem ExpressivelyEquiv.equiv_iff (h : ℒ₁.ExpressivelyEquiv ℒ₂) {M N : Type w} [L.Structure M]
    [L.Structure N] : ℒ₁.Equiv (L := L) M N ↔ ℒ₂.Equiv (L := L) M N :=
  ⟨ExpressivelyLe.equiv_of_equiv h.2, ExpressivelyLe.equiv_of_equiv h.1⟩

end ExpressivePreorder

/-! ### Canonical Abstract Logics -/

/-- Classical finitary first-order logic $\mathscr{L}_{\omega\omega}$ as an abstract logic. -/
def firstOrder.{u', v', w''} : AbstractLogic.{u', v', w'', max u' v'} where
  Sentence L := L.Sentence
  onSentence g := g.onSentence
  onSentence_id φ := congrFun LHom.id_onBoundedFormula φ
  onSentence_comp h g φ := congrFun (LHom.comp_onBoundedFormula h g) φ
  Realize M := fun φ ↦ M ⊨ φ
  realize_onSentence := fun g M _ _ _ φ ↦ LHom.realize_onSentence M g φ
  realize_equiv := fun ⟨e⟩ φ ↦ StrongHomClass.realize_sentence e φ

/-- Infinitary first-order logic $\mathscr{L}_{\iota\omega}$ with branching carrier `ι`. -/
def infinitary.{u', v', w'', uι'} (ι : Type uι') :
    AbstractLogic.{u', v', w'', max u' v' uι'} where
  Sentence L := L.SentenceInf ι
  onSentence g := g.onBoundedFormulaInf
  onSentence_id φ := LHom.id_onBoundedFormulaInf φ
  onSentence_comp h g φ := LHom.comp_onBoundedFormulaInf h g φ
  Realize M := fun φ ↦ SentenceInf.Realize φ M
  realize_onSentence := fun g _ _ _ _ φ ↦ LHom.realize_sentenceInf_onBoundedFormulaInf g φ
  realize_equiv := fun ⟨e⟩ φ ↦ by exact StrongHomClass.realize_sentenceInf e φ

/-- Countably infinitary logic $\mathscr{L}_{\omega_1\omega}$, the `ℕ`-branching specialization of
`AbstractLogic.infinitary`. -/
def omega1.{u', v', w''} : AbstractLogic.{u', v', w'', max u' v'} :=
  AbstractLogic.infinitary.{u', v', w'', 0} ℕ

/-- Cardinality-test extension $\mathscr{L}_{\omega\omega}(Q_{\ge \kappa})$ with sentences
`L.Sentence ⊕ L.Sentence`, evaluating `.inl φ` by `M ⊨ φ` and `.inr φ` by `(M ⊨ φ) ∧ κ ≤ #M`. -/
def cardLogic.{u', v', w''} (κ : Cardinal.{w''}) : AbstractLogic.{u', v', w'', max u' v'} where
  Sentence L := L.Sentence ⊕ L.Sentence
  onSentence g := Sum.map g.onSentence g.onSentence
  onSentence_id φ := by
    rcases φ with φ | φ
    · exact congrArg Sum.inl (congrFun LHom.id_onBoundedFormula φ)
    · exact congrArg Sum.inr (congrFun LHom.id_onBoundedFormula φ)
  onSentence_comp h g φ := by
    rcases φ with φ | φ
    · exact congrArg Sum.inl (congrFun (LHom.comp_onBoundedFormula h g) φ)
    · exact congrArg Sum.inr (congrFun (LHom.comp_onBoundedFormula h g) φ)
  Realize M := fun
    | .inl φ => M ⊨ φ
    | .inr φ => (M ⊨ φ) ∧ κ ≤ #M
  realize_onSentence := fun g M _ _ _ φ ↦ by
    rcases φ with φ | φ
    · exact LHom.realize_onSentence M g φ
    · exact (LHom.realize_onSentence M g φ).and Iff.rfl
  realize_equiv := fun ⟨e⟩ φ ↦ by
    rcases φ with φ | φ
    · exact StrongHomClass.realize_sentence e φ
    · exact (StrongHomClass.realize_sentence e φ).and (by rw [Cardinal.mk_congr e.toEquiv])

section CanonicalLogicsAPI

variable {L L' : Language.{u, v}}

/-- Sentences of `AbstractLogic.firstOrder` over `L` are `L.Sentence`. -/
@[simp, grind =] theorem firstOrder_sentence (L : Language.{u, v}) :
    (AbstractLogic.firstOrder.{u, v, w}).Sentence L = L.Sentence := rfl

/-- Sentence renaming in `AbstractLogic.firstOrder` is `LHom.onSentence`. -/
@[simp, grind =] theorem firstOrder_onSentence (g : L →ᴸ L') (φ : L.Sentence) :
    (AbstractLogic.firstOrder.{u, v, w}).onSentence g φ = g.onSentence φ := rfl

/-- Satisfaction in `AbstractLogic.firstOrder` coincides with first-order satisfaction `M ⊨ φ`. -/
@[simp, grind =] theorem firstOrder_realize (M : Type w) [L.Structure M] (φ : L.Sentence) :
    (AbstractLogic.firstOrder.{u, v, w}).Realize M φ ↔ M ⊨ φ := Iff.rfl

/-- Theory satisfaction in `AbstractLogic.firstOrder` coincides with `M ⊨ T`. -/
@[simp, grind =] theorem firstOrder_modelsTheory_iff (M : Type w) [L.Structure M] (T : L.Theory) :
    (AbstractLogic.firstOrder.{u, v, w}).ModelsTheory M T ↔ M ⊨ T := (Theory.model_iff T).symm

/-- Theory pushforward in `AbstractLogic.firstOrder` is `LHom.onTheory`. -/
@[simp, grind =] theorem firstOrder_onTheory (g : L →ᴸ L') (T : L.Theory) :
    (AbstractLogic.firstOrder.{u, v, w}).onTheory g T = g.onTheory T := rfl

/-- The complete theory of `M` in `AbstractLogic.firstOrder` is `L.completeTheory M`. -/
@[simp, grind =] theorem firstOrder_completeTheory (M : Type w) [L.Structure M] :
    (AbstractLogic.firstOrder.{u, v, w}).completeTheory (L := L) M = L.completeTheory M := rfl

/-- Equivalence in `AbstractLogic.firstOrder` coincides with `M ≅[L] N`. -/
@[simp, grind =] theorem firstOrder_equiv_iff_elementarilyEquivalent (M N : Type w) [L.Structure M]
    [L.Structure N] : (AbstractLogic.firstOrder.{u, v, w}).Equiv (L := L) M N ↔ M ≅[L] N :=
  elementarilyEquivalent_iff.symm

/-- Sentences of `AbstractLogic.infinitary ι` over `L` are `L.SentenceInf ι`. -/
@[simp, grind =] theorem infinitary_sentence (ι : Type uι) (L : Language.{u, v}) :
    (AbstractLogic.infinitary.{u, v, w, uι} ι).Sentence L = L.SentenceInf ι := rfl

/-- Sentence renaming in `AbstractLogic.infinitary ι` is `LHom.onBoundedFormulaInf`. -/
@[simp, grind =] theorem infinitary_onSentence (ι : Type uι) (g : L →ᴸ L') (φ : L.SentenceInf ι) :
    (AbstractLogic.infinitary.{u, v, w, uι} ι).onSentence g φ = g.onBoundedFormulaInf φ := rfl

/-- Satisfaction in `AbstractLogic.infinitary ι` coincides with `SentenceInf.Realize`. -/
@[simp, grind =] theorem infinitary_realize (ι : Type uι) (M : Type w) [L.Structure M]
    (φ : L.SentenceInf ι) :
    (AbstractLogic.infinitary.{u, v, w, uι} ι).Realize M φ ↔ SentenceInf.Realize φ M := Iff.rfl

/-- Equivalence in `AbstractLogic.infinitary ι` coincides with `TauCeti.InfEquivAt ι M N`. -/
@[simp, grind =] theorem infinitary_equiv_iff_infEquivAt (ι : Type uι) (M N : Type w)
    [L.Structure M] [L.Structure N] :
    (AbstractLogic.infinitary.{u, v, w, uι} ι).Equiv (L := L) M N ↔
      TauCeti.InfEquivAt (L := L) ι M N := TauCeti.infEquivAt_iff.symm

/-- Definitional unfolding of `AbstractLogic.omega1` as `AbstractLogic.infinitary ℕ`. -/
theorem omega1_def : AbstractLogic.omega1.{u, v, w} = AbstractLogic.infinitary.{u, v, w, 0} ℕ := rfl

/-- Sentences of `AbstractLogic.omega1` over `L` are `L.Sentenceω`. -/
@[simp, grind =] theorem omega1_sentence (L : Language.{u, v}) :
    (AbstractLogic.omega1.{u, v, w}).Sentence L = L.Sentenceω := rfl

/-- Sentence renaming in `AbstractLogic.omega1` is `LHom.onBoundedFormulaInf`. -/
@[simp, grind =] theorem omega1_onSentence (g : L →ᴸ L') (φ : L.Sentenceω) :
    (AbstractLogic.omega1.{u, v, w}).onSentence g φ = g.onBoundedFormulaInf φ := rfl

/-- Satisfaction in `AbstractLogic.omega1` coincides with `SentenceInf.Realize`. -/
@[simp, grind =] theorem omega1_realize (M : Type w) [L.Structure M] (φ : L.Sentenceω) :
    (AbstractLogic.omega1.{u, v, w}).Realize M φ ↔ SentenceInf.Realize φ M := Iff.rfl

/-- Equivalence in `AbstractLogic.omega1` coincides with `TauCeti.InfEquivAt ℕ M N`. -/
@[simp, grind =] theorem omega1_equiv_iff_infEquivAt (M N : Type w) [L.Structure M]
    [L.Structure N] :
    (AbstractLogic.omega1.{u, v, w}).Equiv (L := L) M N ↔ TauCeti.InfEquivAt (L := L) ℕ M N :=
  TauCeti.infEquivAt_iff.symm

/-- Sentences of `AbstractLogic.cardLogic κ` over `L` are `L.Sentence ⊕ L.Sentence`. -/
@[simp, grind =] theorem cardLogic_sentence (κ : Cardinal.{w}) (L : Language.{u, v}) :
    (AbstractLogic.cardLogic.{u, v, w} κ).Sentence L = (L.Sentence ⊕ L.Sentence) := rfl

/-- Sentence renaming in `AbstractLogic.cardLogic κ` on left-tagged sentences. -/
@[simp, grind =] theorem cardLogic_onSentence_inl (κ : Cardinal.{w}) (g : L →ᴸ L')
    (φ : L.Sentence) :
    (AbstractLogic.cardLogic.{u, v, w} κ).onSentence g (.inl φ) = .inl (g.onSentence φ) := rfl

/-- Sentence renaming in `AbstractLogic.cardLogic κ` on right-tagged sentences. -/
@[simp, grind =] theorem cardLogic_onSentence_inr (κ : Cardinal.{w}) (g : L →ᴸ L')
    (φ : L.Sentence) :
    (AbstractLogic.cardLogic.{u, v, w} κ).onSentence g (.inr φ) = .inr (g.onSentence φ) := rfl

/-- Satisfaction in `AbstractLogic.cardLogic κ` on left-tagged sentences is first-order truth. -/
@[simp, grind =] theorem cardLogic_realize_inl (κ : Cardinal.{w}) (M : Type w) [L.Structure M]
    (φ : L.Sentence) : (AbstractLogic.cardLogic.{u, v, w} κ).Realize M (.inl φ) ↔ M ⊨ φ := Iff.rfl

/-- Satisfaction in `AbstractLogic.cardLogic κ` on right-tagged sentences conjoins `κ ≤ #M`. -/
@[simp, grind =] theorem cardLogic_realize_inr (κ : Cardinal.{w}) (M : Type w) [L.Structure M]
    (φ : L.Sentence) :
    (AbstractLogic.cardLogic.{u, v, w} κ).Realize M (.inr φ) ↔ (M ⊨ φ) ∧ κ ≤ #M := Iff.rfl

/-- Finitary first-order logic is expressively reducible to `AbstractLogic.infinitary ι`. -/
theorem expressivelyLe_firstOrder_infinitary (ι : Type uι) :
    (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyLe
      (AbstractLogic.infinitary.{u, v, w, uι} ι) :=
  fun φ ↦ ⟨φ.toInf, fun M _ ↦ (Sentence.realize_toInf (ι := ι) φ M).symm⟩

/-- Finitary first-order logic is expressively reducible to $\mathscr{L}_{\omega_1\omega}$. -/
theorem expressivelyLe_firstOrder_omega1 :
    (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyLe AbstractLogic.omega1.{u, v, w} :=
  expressivelyLe_firstOrder_infinitary ℕ

/-- Finitary first-order logic reduces to $\mathscr{L}_{\omega\omega}(Q_{\ge \kappa})$. -/
theorem expressivelyLe_firstOrder_cardLogic (κ : Cardinal.{w}) :
    (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyLe (AbstractLogic.cardLogic.{u, v, w} κ) :=
  fun φ ↦ ⟨.inl φ, fun _ _ ↦ Iff.rfl⟩

end CanonicalLogicsAPI

end AbstractLogic

/-! ### Universe-Polymorphic Empty Signature and Finiteness Sentences -/

/-- Universe-polymorphic empty signature with no function or relation symbols in `u` and `v`. -/
def pemptyLanguage.{u', v'} : Language.{u', v'} := ⟨fun _ ↦ PEmpty, fun _ ↦ PEmpty⟩
deriving Language.IsAlgebraic, Language.IsRelational

/-- Function symbols of `pemptyLanguage` are empty in every arity. -/
@[simp, grind =] theorem pemptyLanguage_functions (n : ℕ) :
    pemptyLanguage.{u, v}.Functions n = PEmpty.{u + 1} := rfl

/-- Relation symbols of `pemptyLanguage` are empty in every arity. -/
@[simp, grind =] theorem pemptyLanguage_relations (n : ℕ) :
    pemptyLanguage.{u, v}.Relations n = PEmpty.{v + 1} := rfl

/-- The cardinality of `pemptyLanguage` is `0`. -/
@[simp] theorem card_pemptyLanguage : pemptyLanguage.{u, v}.card = 0 := by
  simp [Language.card, pemptyLanguage]

/-- Canonical unique structure on any carrier `M : Type w` over `pemptyLanguage.{u, v}`. -/
@[instance_reducible]
def pemptyStructure.{u', v', w''} (M : Type w'') : pemptyLanguage.{u', v'}.Structure M where

/-- Every carrier `M : Type w` admits a unique `pemptyLanguage`-structure. -/
instance instUniquePemptyStructure (M : Type w) : Unique (pemptyLanguage.{u, v}.Structure M) where
  default := pemptyStructure M
  uniq S := by ext _ f <;> exact PEmpty.elim f

/-- Canonical signature equivalence between `pemptyLanguage.{u, v}` and `Language.empty`. -/
def pemptyLanguageEquivEmpty : pemptyLanguage.{u, v} ≃ᴸ Language.empty where
  toLHom := LHom.ofIsEmpty pemptyLanguage.{u, v} Language.empty
  invLHom := LHom.ofIsEmpty Language.empty pemptyLanguage.{u, v}
  left_inv := Subsingleton.elim _ _
  right_inv := Subsingleton.elim _ _

/-- Finitary sentence $\forall x_0 \cdots \forall x_n \bigvee_{0 \le i < j \le n} (x_i = x_j)$
asserting that the carrier has at most `n` elements. -/
def cardLeSentence (L : Language.{u, v}) (n : ℕ) : L.Sentence :=
  ((((List.finRange (n + 1) ×ˢ List.finRange (n + 1)).filter fun ij ↦ decide (ij.1 < ij.2)).map
    fun ij ↦ (Term.var (Sum.inr ij.1)).bdEqual (Term.var (Sum.inr ij.2))).foldr (· ⊔ ·) ⊥).alls

/-- Definitional unfolding of `cardLeSentence`. -/
theorem cardLeSentence_def (L : Language.{u, v}) (n : ℕ) :
    cardLeSentence L n =
      ((((List.finRange (n + 1) ×ˢ List.finRange (n + 1)).filter fun ij ↦ decide (ij.1 < ij.2)).map
        fun ij ↦
          (Term.var (Sum.inr ij.1)).bdEqual (Term.var (Sum.inr ij.2))).foldr (· ⊔ ·) ⊥).alls :=
  rfl

/-- `M` satisfies `cardLeSentence L n` if and only if `Fin (n + 1)` does not inject into `M`. -/
@[simp, grind =] theorem realize_cardLeSentence_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {n : ℕ} : M ⊨ cardLeSentence L n ↔ ¬ Nonempty (Fin (n + 1) ↪ M) := by
  rw [cardLeSentence_def, Sentence.realize_alls]; simp_rw [BoundedFormula.realize_foldr_sup]
  simp only [List.mem_map, List.mem_filter, List.mem_product, List.mem_finRange, true_and,
    decide_eq_true_eq, Prod.exists]
  constructor
  · rintro h ⟨f⟩; obtain ⟨_, ⟨i, j, hij, rfl⟩, hfeq⟩ := h f
    simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr] at hfeq
    exact hij.ne (f.injective hfeq)
  · intro h a
    have hnotinj : ¬ Function.Injective a := fun ha ↦ h ⟨⟨a, ha⟩⟩
    rw [Function.Injective] at hnotinj; push Not at hnotinj
    obtain ⟨i, j, haij, hne⟩ := hnotinj
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨_, ⟨i, j, hij, rfl⟩, by simp [haij]⟩
    · exact ⟨_, ⟨j, i, hji, rfl⟩, by simp [haij.symm]⟩

/-- An `L`-structure `M` satisfies `cardLeSentence L n` if and only if `#M ≤ n`. -/
theorem realize_cardLeSentence_iff_card_le {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} : M ⊨ cardLeSentence L n ↔ #M ≤ (n : Cardinal.{w}) := by
  rw [realize_cardLeSentence_iff]
  have hemb : Nonempty (Fin (n + 1) ↪ M) ↔ ((n + 1 : ℕ) : Cardinal.{w}) ≤ #M := by
    rw [← Cardinal.lift_mk_fin (n + 1), ← Cardinal.lift_le.{0, w}, Cardinal.lift_lift,
      Cardinal.lift_mk_le]
  rw [hemb, not_le]
  refine ⟨fun hlt ↦ ?_, fun hle ↦ hle.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self n))⟩
  obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp (hlt.trans Cardinal.natCast_lt_aleph0)
  rw [hk] at hlt ⊢; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt))

/-- The $\mathscr{L}_{\omega_1\omega}$ sentence $\bigvee_{n \in \mathbb{N}} \theta_n$ cutting out
structures with finite underlying carrier. -/
def finiteCarrierSentenceω (L : Language.{u, v}) : L.Sentenceω :=
  BoundedFormulaInf.iSup fun n : ℕ ↦ (cardLeSentence L n).toOmega

/-- Definitional unfolding of `finiteCarrierSentenceω`. -/
theorem finiteCarrierSentenceω_def (L : Language.{u, v}) :
    finiteCarrierSentenceω L = BoundedFormulaInf.iSup fun n : ℕ ↦ (cardLeSentence L n).toOmega :=
  rfl

/-- An `L`-structure `M` satisfies `finiteCarrierSentenceω L` if and only if `M` is finite. -/
@[simp, grind =] theorem realize_finiteCarrierSentenceω_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] : SentenceInf.Realize (finiteCarrierSentenceω L) M ↔ Finite M := by
  rw [finiteCarrierSentenceω_def, SentenceInf.realize_iSup]
  simp only [BoundedFormula.toOmega, Sentence.realize_toInf, realize_cardLeSentence_iff]
  constructor
  · rintro ⟨n, hn⟩; by_contra hinf; rw [not_finite_iff_infinite] at hinf
    exact hn ⟨Fin.valEmbedding.trans (Infinite.natEmbedding M)⟩
  · intro hfin; have := Fintype.ofFinite M
    exact ⟨Fintype.card M, fun ⟨f⟩ ↦
      Nat.not_succ_le_self (Fintype.card M) (by simpa using Fintype.card_le_of_embedding f)⟩

/-! ### Potential Isomorphism of Infinite Pure Sets and Strict Expressive Separations -/

private lemma exists_snoc_eq_pattern {M : Type*} {N : Type*} [Infinite N] {n : ℕ}
    {a : Fin n → M} {b : Fin n → N} (hab : ∀ i j, a i = a j ↔ b i = b j) (x : M) :
    ∃ y : N, ∀ i j : Fin (n + 1),
      (Fin.snoc a x : Fin (n + 1) → M) i = (Fin.snoc a x : Fin (n + 1) → M) j ↔
        (Fin.snoc b y : Fin (n + 1) → N) i = (Fin.snoc b y : Fin (n + 1) → N) j := by
  classical
  by_cases hx : ∃ i, a i = x
  · obtain ⟨i₀, rfl⟩ := hx; refine ⟨b i₀, fun i j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp
    · simpa using hab i₀ j'
    · simpa using hab i' i₀
    · simpa using hab i' j'
  · obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (Finset.univ.image b)
    have hax : ∀ i, a i ≠ x := fun i h ↦ hx ⟨i, h⟩
    have hby : ∀ i, b i ≠ y := fun i h ↦ hy (h ▸ Finset.mem_image_of_mem b (Finset.mem_univ i))
    refine ⟨y, fun i j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp
    · simp [(hax j').symm, (hby j').symm]
    · simp [hax i', hby i']
    · simpa using hab i' j'

/-- Over any signature without function or relation symbols (`[L.IsAlgebraic] [L.IsRelational]`),
any two infinite structures are potentially isomorphic. -/
theorem potentialIso_of_infinite_of_isAlgebraic_of_isRelational {L : Language.{u, v}}
    [L.IsAlgebraic] [L.IsRelational] (M : Type w) (N : Type w') [L.Structure M] [L.Structure N]
    [Infinite M] [Infinite N] : TauCeti.PotentialIso (L := L) M N := by
  refine TauCeti.IsTupleBFSystem.potentialIso
    (S := {p | ∀ i j, p.2.1 i = p.2.1 j ↔ p.2.2 i = p.2.2 j}) ⟨fun i ↦ i.elim0, ?_, ?_, ?_⟩
  · exact fun hab ↦ (TauCeti.sameAtomicType_iff _ _).mpr ⟨hab, fun r ↦ isEmptyElim r⟩
  · exact fun hab x ↦ exists_snoc_eq_pattern hab x
  · intro _ _ _ hab y
    obtain ⟨x, hx⟩ := exists_snoc_eq_pattern (fun i j ↦ (hab i j).symm) y
    exact ⟨x, fun i j ↦ (hx i j).symm⟩

namespace AbstractLogic

/-- Over any signature `L`, finite `L`-structures form an `AbstractLogic.omega1`-elementary
class. -/
theorem isElementaryClass_omega1_finite (L : Language.{u, v}) :
    (AbstractLogic.omega1.{u, v, w}).IsElementaryClass (L := L) (fun M _ ↦ Finite M) :=
  ⟨finiteCarrierSentenceω L, fun M _ ↦ (realize_finiteCarrierSentenceω_iff (L := L) (M := M)).symm⟩

/-- Over `pemptyLanguage`, finite structures are not `AbstractLogic.firstOrder`-elementary. -/
theorem not_isElementaryClass_firstOrder_finite_pemptyLanguage :
    ¬ (AbstractLogic.firstOrder.{u, v, w}).IsElementaryClass (L := pemptyLanguage.{u, v})
      (fun M _ ↦ Finite M) := by
  classical
  rintro ⟨ψ, hψ⟩
  let T' : pemptyLanguage.{u, v}.Theory :=
    insert ψ (Set.range fun n : ℕ ↦ (cardLeSentence pemptyLanguage.{u, v} n).not)
  have hfsat : T'.IsFinitelySatisfiable := by
    intro T₀ hT₀
    let idx : pemptyLanguage.{u, v}.Sentence → ℕ := fun φ ↦
      if h : ∃ n : ℕ, (cardLeSentence pemptyLanguage.{u, v} n).not = φ then h.choose else 0
    let N : ℕ := T₀.sup idx
    let Mf : Type w := ULift.{w} (Fin (N + 1))
    let : pemptyLanguage.{u, v}.Structure Mf := pemptyStructure Mf
    have hMf : Mf ⊨ (T₀ : pemptyLanguage.{u, v}.Theory) := by
      refine (Theory.model_iff _).mpr fun φ hφ ↦ ?_
      rcases hT₀ hφ with rfl | hrange
      · exact (firstOrder_realize Mf φ).mp ((hψ Mf).mp inferInstance)
      · have hex : ∃ n : ℕ, (cardLeSentence pemptyLanguage.{u, v} n).not = φ := hrange
        have hidx : idx φ ≤ N := Finset.le_sup (f := idx) hφ
        have hφeq : (cardLeSentence pemptyLanguage.{u, v} (idx φ)).not = φ := by
          dsimp only [idx]; rw [dite_eq_left hex]; exact hex.choose_spec
        rw [← hφeq, Sentence.realize_not, realize_cardLeSentence_iff, not_not]
        exact ⟨⟨fun i ↦ ULift.up (Fin.castLE (Nat.succ_le_succ hidx) i),
          fun i j hij ↦ Fin.castLE_injective _ (ULift.up.inj hij)⟩⟩
    exact Theory.Model.isSatisfiable Mf
  obtain ⟨M₀⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfsat
  have : Infinite M₀ := by
    rw [← not_finite_iff_infinite]; intro hfin; have := Fintype.ofFinite M₀
    have hmem : (cardLeSentence pemptyLanguage.{u, v} (Fintype.card M₀)).not ∈ T' :=
      Set.mem_insert_of_mem _ ⟨Fintype.card M₀, rfl⟩
    have hreal : (M₀ : Type (max u v)) ⊨
        (cardLeSentence pemptyLanguage.{u, v} (Fintype.card M₀)).not :=
      Theory.realize_sentence_of_mem T' hmem
    rw [Sentence.realize_not, realize_cardLeSentence_iff, not_not] at hreal; obtain ⟨f⟩ := hreal
    exact Nat.not_succ_le_self (Fintype.card M₀) (by simpa using Fintype.card_le_of_embedding f)
  obtain ⟨N, hMN, hNcard⟩ := exists_elementarilyEquivalent_card_eq pemptyLanguage.{u, v} M₀
    (ℵ₀ : Cardinal.{w}) le_rfl (by simp)
  have hNψ : (N : Type w) ⊨ ψ :=
    (hMN.realize_sentence ψ).mp (Theory.realize_sentence_of_mem T' (Set.mem_insert _ _))
  have : Finite (N : Type w) := (hψ N).mpr ((firstOrder_realize (N : Type w) ψ).mpr hNψ)
  have : Infinite (N : Type w) := Cardinal.infinite_iff.mpr (by rw [hNcard])
  exact not_finite (N : Type w)

/-- Strict separation of $\mathscr{L}_{\omega_1\omega}$ over $\mathscr{L}_{\omega\omega}$. -/
theorem not_expressivelyLe_omega1_firstOrder :
    ¬ (AbstractLogic.omega1.{u, v, w}).ExpressivelyLe AbstractLogic.firstOrder.{u, v, w} :=
  fun h ↦ not_isElementaryClass_firstOrder_finite_pemptyLanguage
    (h.isElementaryClass (isElementaryClass_omega1_finite pemptyLanguage.{u, v}))

/-- Finitary first-order logic and $\mathscr{L}_{\omega_1\omega}$ are not expressively
equivalent. -/
theorem not_expressivelyEquiv_firstOrder_omega1 :
    ¬ (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyEquiv AbstractLogic.omega1.{u, v, w} :=
  fun h ↦ not_expressivelyLe_omega1_firstOrder h.2

/-- Over any `L` and `κ`, structures with `κ ≤ #M` form a `cardLogic κ`-elementary class. -/
theorem isElementaryClass_cardLogic_card_ge (κ : Cardinal.{w}) (L : Language.{u, v}) :
    (AbstractLogic.cardLogic.{u, v, w} κ).IsElementaryClass (L := L) (fun M _ ↦ κ ≤ #M) :=
  ⟨.inr ⊤, fun M _ ↦ by simp⟩

/-- For every `κ > ℵ₀`, pure sets of cardinality `≥ κ` over `pemptyLanguage` are not
`omega1`-elementary. -/
theorem not_isElementaryClass_omega1_card_ge_pemptyLanguage {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) :
    ¬ (AbstractLogic.omega1.{u, v, w}).IsElementaryClass (L := pemptyLanguage.{u, v})
      (fun M _ ↦ κ ≤ #M) := by
  rintro ⟨ψ, hψ⟩
  let M₀ : Type w := ULift.{w} ℕ
  let M₁ : Type w := κ.out
  let : pemptyLanguage.{u, v}.Structure M₀ := pemptyStructure M₀
  let : pemptyLanguage.{u, v}.Structure M₁ := pemptyStructure M₁
  have hcard₀ : #M₀ = ℵ₀ := by simp [M₀]
  have hcard₁ : #M₁ = κ := Cardinal.mk_out κ
  have : Infinite M₁ := Cardinal.infinite_iff.mpr (hκ.le.trans_eq hcard₁.symm)
  have hpot : TauCeti.PotentialIso (L := pemptyLanguage.{u, v}) M₀ M₁ :=
    potentialIso_of_infinite_of_isAlgebraic_of_isRelational M₀ M₁
  have heq : TauCeti.InfEquivAt (L := pemptyLanguage.{u, v}) ℕ M₀ M₁ := hpot.infEquivAt ℕ
  have hM₁ : SentenceInf.Realize ψ M₁ := (omega1_realize M₁ ψ).mp ((hψ M₁).mp hcard₁.ge)
  have hM₀ : SentenceInf.Realize ψ M₀ := (TauCeti.infEquivAt_iff.mp heq ψ).mpr hM₁
  exact hκ.not_ge (((hψ M₀).mpr ((omega1_realize M₀ ψ).mpr hM₀)).trans_eq hcard₀)

/-- For every `κ > ℵ₀`, pure sets of cardinality `≥ κ` over `pemptyLanguage` are not
`firstOrder`-elementary. -/
theorem not_isElementaryClass_firstOrder_card_ge_pemptyLanguage {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) :
    ¬ (AbstractLogic.firstOrder.{u, v, w}).IsElementaryClass (L := pemptyLanguage.{u, v})
      (fun M _ ↦ κ ≤ #M) :=
  fun h ↦ not_isElementaryClass_omega1_card_ge_pemptyLanguage hκ
    (expressivelyLe_firstOrder_omega1.isElementaryClass h)

/-- Strict separation of $\mathscr{L}_{\omega\omega}(Q_{\ge \kappa})$ over
$\mathscr{L}_{\omega_1\omega}$ for every `κ > ℵ₀`. -/
theorem not_expressivelyLe_cardLogic_omega1 {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) :
    ¬ (AbstractLogic.cardLogic.{u, v, w} κ).ExpressivelyLe AbstractLogic.omega1.{u, v, w} :=
  fun h ↦ not_isElementaryClass_omega1_card_ge_pemptyLanguage hκ
    (h.isElementaryClass (isElementaryClass_cardLogic_card_ge κ pemptyLanguage.{u, v}))

/-- Strict separation of $\mathscr{L}_{\omega\omega}(Q_{\ge \kappa})$ over
$\mathscr{L}_{\omega\omega}$ for every `κ > ℵ₀`. -/
theorem not_expressivelyLe_cardLogic_firstOrder {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) :
    ¬ (AbstractLogic.cardLogic.{u, v, w} κ).ExpressivelyLe AbstractLogic.firstOrder.{u, v, w} :=
  fun h ↦ not_expressivelyLe_cardLogic_omega1 hκ (h.trans expressivelyLe_firstOrder_omega1)

/-- For every `κ > ℵ₀`, finitary first-order logic and `cardLogic κ` are not expressively
equivalent. -/
theorem not_expressivelyEquiv_firstOrder_cardLogic {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) :
    ¬ (AbstractLogic.firstOrder.{u, v, w}).ExpressivelyEquiv
      (AbstractLogic.cardLogic.{u, v, w} κ) :=
  fun h ↦ not_expressivelyLe_cardLogic_firstOrder hκ h.2

/-- For every `κ > ℵ₀`, $\mathscr{L}_{\omega_1\omega}$ and `cardLogic κ` are not expressively
equivalent. -/
theorem not_expressivelyEquiv_omega1_cardLogic {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) :
    ¬ (AbstractLogic.omega1.{u, v, w}).ExpressivelyEquiv
      (AbstractLogic.cardLogic.{u, v, w} κ) := fun h ↦ not_expressivelyLe_cardLogic_omega1 hκ h.2

/-- Strict separation of $\mathscr{L}_{\omega\omega}(Q_{\ge \aleph_1})$ over
$\mathscr{L}_{\omega_1\omega}$. -/
theorem not_expressivelyLe_cardLogic_aleph1_omega1 :
    ¬ (AbstractLogic.cardLogic.{u, v, w} (Cardinal.aleph 1)).ExpressivelyLe
      AbstractLogic.omega1.{u, v, w} :=
  not_expressivelyLe_cardLogic_omega1 Cardinal.aleph0_lt_aleph_one

/-- Strict separation of $\mathscr{L}_{\omega\omega}(Q_{\ge \aleph_1})$ over
$\mathscr{L}_{\omega\omega}$. -/
theorem not_expressivelyLe_cardLogic_aleph1_firstOrder :
    ¬ (AbstractLogic.cardLogic.{u, v, w} (Cardinal.aleph 1)).ExpressivelyLe
      AbstractLogic.firstOrder.{u, v, w} :=
  not_expressivelyLe_cardLogic_firstOrder Cardinal.aleph0_lt_aleph_one

/-! ### Non-Vacuity and Non-Tautology Witnesses on Nontrivial Carriers -/

/-- Nontrivial infinite structures over `pemptyLanguage.{u, v}` that are `omega1`-equivalent yet
separated by `cardLogic (Cardinal.aleph 1)`. -/
theorem exists_nontrivial_omega1_equiv_and_not_cardLogic_equiv :
    ∃ (M N : Type w) (SM : pemptyLanguage.{u, v}.Structure M)
      (SN : pemptyLanguage.{u, v}.Structure N),
      Nontrivial M ∧ Nontrivial N ∧
        @Equiv AbstractLogic.omega1.{u, v, w} pemptyLanguage.{u, v} M N SM SN ∧
        ¬ @Equiv (AbstractLogic.cardLogic.{u, v, w} (Cardinal.aleph 1))
          pemptyLanguage.{u, v} M N SM SN := by
  let M₀ : Type w := ULift.{w} ℕ
  let M₁ : Type w := (Cardinal.aleph 1 : Cardinal.{w}).out
  let SM₀ : pemptyLanguage.{u, v}.Structure M₀ := pemptyStructure M₀
  let SM₁ : pemptyLanguage.{u, v}.Structure M₁ := pemptyStructure M₁
  have hcard₀ : #M₀ = ℵ₀ := by simp [M₀]
  have hcard₁ : #M₁ = Cardinal.aleph 1 := Cardinal.mk_out _
  have : Infinite M₁ :=
    Cardinal.infinite_iff.mpr (Cardinal.aleph0_lt_aleph_one.le.trans_eq hcard₁.symm)
  have hnt₀ : Nontrivial M₀ := ⟨ULift.up 0, ULift.up 1, fun h ↦ by cases ULift.up.inj h⟩
  have hpot : TauCeti.PotentialIso (L := pemptyLanguage.{u, v}) M₀ M₁ :=
    potentialIso_of_infinite_of_isAlgebraic_of_isRelational M₀ M₁
  refine ⟨M₀, M₁, SM₀, SM₁, hnt₀, inferInstance,
    (omega1_equiv_iff_infEquivAt (L := pemptyLanguage.{u, v}) M₀ M₁).mpr (hpot.infEquivAt ℕ),
    fun heq ↦ ?_⟩
  have hsep := heq (.inr ⊤)
  simp only [cardLogic_realize_inr, Sentence.realize_top, true_and, hcard₀, hcard₁, le_refl,
    iff_true] at hsep
  exact Cardinal.aleph0_lt_aleph_one.not_ge hsep

/-- A countable `omega1`-theory over `pemptyLanguage.{u, v}` that is finitely satisfiable yet not
satisfiable. -/
theorem exists_countable_theory_omega1_isFinitelySatisfiable_and_not_isSatisfiable :
    ∃ T : (AbstractLogic.omega1.{u, v, w}).Theory pemptyLanguage.{u, v},
      T.Countable ∧ (AbstractLogic.omega1.{u, v, w}).IsFinitelySatisfiable T ∧
        ¬ (AbstractLogic.omega1.{u, v, w}).IsSatisfiable T := by
  classical
  let T : (AbstractLogic.omega1.{u, v, w}).Theory pemptyLanguage.{u, v} :=
    insert (finiteCarrierSentenceω pemptyLanguage.{u, v})
      (Set.range fun n : ℕ ↦ (Sentence.cardGe pemptyLanguage.{u, v} n).toOmega)
  have hTcnt : T.Countable := (Set.countable_range _).insert _
  refine ⟨T, hTcnt, (isFinitelySatisfiable_iff_finset _).mpr fun T₀ hT₀ ↦ ?_, ?_⟩
  · let idx : pemptyLanguage.{u, v}.Sentenceω → ℕ := fun φ ↦
      if h : ∃ n : ℕ, (Sentence.cardGe pemptyLanguage.{u, v} n).toOmega = φ then h.choose else 0
    let N : ℕ := T₀.sup idx + 2
    let Mf : Type w := ULift.{w} (Fin N)
    let : pemptyLanguage.{u, v}.Structure Mf := pemptyStructure Mf
    refine ⟨Mf, inferInstance, ⟨ULift.up ⟨0, by omega⟩⟩, fun φ hφ ↦ ?_⟩
    rcases hT₀ hφ with rfl | hrange
    · exact (omega1_realize Mf _).mpr
        ((realize_finiteCarrierSentenceω_iff (L := pemptyLanguage.{u, v}) (M := Mf)).mpr
          inferInstance)
    · have hex : ∃ n : ℕ, (Sentence.cardGe pemptyLanguage.{u, v} n).toOmega = φ := hrange
      have hidx : idx φ ≤ N := (Finset.le_sup (f := idx) hφ).trans (Nat.le_add_right _ 2)
      have hφeq : (Sentence.cardGe pemptyLanguage.{u, v} (idx φ)).toOmega = φ := by
        dsimp only [idx]; rw [dite_eq_left hex]; exact hex.choose_spec
      rw [← hφeq, omega1_realize, BoundedFormula.toOmega, Sentence.realize_toInf,
        Sentence.realize_cardGe]
      have hcardMf : #Mf = (N : Cardinal.{w}) := by simp [Mf]
      rw [hcardMf]; exact Nat.cast_le.mpr hidx
  · rintro ⟨M, SM, _, hM⟩
    let : pemptyLanguage.{u, v}.Structure M := SM
    have : Finite M :=
      (realize_finiteCarrierSentenceω_iff (L := pemptyLanguage.{u, v}) (M := M)).mp
        ((omega1_realize M _).mp (hM _ (Set.mem_insert _ _)))
    have := Fintype.ofFinite M
    have hge := hM ((Sentence.cardGe pemptyLanguage.{u, v} (Fintype.card M + 1)).toOmega)
      (Set.mem_insert_of_mem _ ⟨Fintype.card M + 1, rfl⟩)
    rw [omega1_realize, BoundedFormula.toOmega, Sentence.realize_toInf,
      Sentence.realize_cardGe, Cardinal.mk_fintype M, Nat.cast_le] at hge
    exact Nat.not_succ_le_self (Fintype.card M) hge

/-- An `omega1`-theory over `pemptyLanguage.{u, v}` that is finitely satisfiable on nontrivial
models yet not satisfiable. -/
theorem exists_theory_omega1_isFinitelySatisfiable_and_not_isSatisfiable :
    ∃ T : (AbstractLogic.omega1.{u, v, w}).Theory pemptyLanguage.{u, v},
      (AbstractLogic.omega1.{u, v, w}).IsFinitelySatisfiable T ∧
        ¬ (AbstractLogic.omega1.{u, v, w}).IsSatisfiable T :=
  let ⟨T, _, hfsat, hunsat⟩ :=
    exists_countable_theory_omega1_isFinitelySatisfiable_and_not_isSatisfiable.{u, v, w}
  ⟨T, hfsat, hunsat⟩

end AbstractLogic

end FirstOrder.Language
