module

public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.MinMax
public import Mathlib.Order.Sum.Order

import Mathlib.Data.Set.Disjoint

/-!
# Binary Lexicographic Sums and Universal Copairings

This module develops the morphism, summand-geometry, functoriality, and universal copairing theory
of binary lexicographic (ordinal) sums `α ⊕ₗ β`:

- **Summand order embeddings and range geometry** (`OrderEmbedding.sumLexInl`,
  `OrderEmbedding.sumLexInr`, `OrderEmbedding.isLowerSet_range_sumLexInl`,
  `OrderEmbedding.isUpperSet_range_sumLexInr`,
  `OrderEmbedding.disjoint_range_sumLexInl_range_sumLexInr`,
  `OrderEmbedding.range_sumLexInl_union_range_sumLexInr`, `OrderEmbedding.sumLexMap`):
  canonical order embeddings of the left and right summands into `α ⊕ₗ β`, partition of `α ⊕ₗ β`
  into a lower set and a disjoint upper set, and functoriality on order embeddings.
- **Unbundled copairing monotonicity criterion** (`Sum.Lex.monotone_sumElim_ofLex_iff`): an
  arbitrary copairing `x ↦ Sum.elim f₁ f₂ (ofLex x)` out of `S₁ ⊕ₗ S₂` is monotone if and only if
  `f₁` is monotone, `f₂` is monotone, and `∀ s₁ s₂, f₁ s₁ ≤ f₂ s₂`.
- **Bundled monotone maps and functoriality** (`OrderHom.sumLexInl`, `OrderHom.sumLexInr`,
  `OrderHom.sumLexMap`): canonical monotone inclusions, binary functoriality `sumLexMap f g` with
  identity, composition, pointwise-monotonicity, injectivity, and surjectivity characterizations.
- **Universal copairing / descender and bundled order isomorphism** (`OrderHom.sumLexDesc`,
  `OrderHom.eq_sumLexDesc_iff`, `OrderHom.sumLexDescOrderIso`): universal monotone copairing out
  of `S₁ ⊕ₗ S₂` for pairs `(f₁, f₂)` satisfying `∀ s₁ s₂, f₁ s₁ ≤ f₂ s₂`, naturality on both
  sides, and the bundled order isomorphism between `(S₁ ⊕ₗ S₂) →o T` and ordered pairs of
  monotone maps.
- **Non-vacuity and sharpness witnesses** (`OrderHom.not_monotone_sumElim_id_int`,
  `OrderHom.exists_orderHom_int_not_monotone_sumElim`,
  `OrderHom.not_monotone_sumElim_const_finTwo`,
  `OrderHom.exists_orderHom_finTwo_not_monotone_sumElim`, `OrderHom.intMinZero`,
  `OrderHom.intMaxZero`, `OrderHom.surjective_sumLexDesc_intMinZero_intMaxZero`,
  `OrderHom.exists_nonconst_surjective_sumLexDesc_int`, `OrderHom.finTwoLowerToInt`,
  `OrderHom.finTwoUpperToInt`, `OrderHom.injective_sumLexDesc_finTwo_int`,
  `OrderHom.exists_nonconst_injective_sumLexDesc_finTwo_int`): sharpness of the cross-summand
  dominance hypothesis on both `ℤ` and `Fin 2`, a surjective copairing of non-constant bounded
  monotone maps `ℤ →o ℤ`, and an injective copairing of non-constant maps `Fin 2 →o ℤ`.

## Main declarations

- `OrderEmbedding.sumLexInl`, `OrderEmbedding.sumLexInr`, `OrderEmbedding.sumLexMap`
- `OrderEmbedding.isLowerSet_range_sumLexInl`, `OrderEmbedding.isUpperSet_range_sumLexInr`,
  `OrderEmbedding.disjoint_range_sumLexInl_range_sumLexInr`,
  `OrderEmbedding.range_sumLexInl_union_range_sumLexInr`
- `Sum.Lex.monotone_sumElim_ofLex_iff`
- `OrderHom.sumLexInl`, `OrderHom.sumLexInr`, `OrderHom.sumLexMap`
- `OrderHom.sumLexDesc`, `OrderHom.eq_sumLexDesc_iff`, `OrderHom.sumLexDescOrderIso`
- `OrderHom.not_monotone_sumElim_id_int`, `OrderHom.not_monotone_sumElim_const_finTwo`,
  `OrderHom.intMinZero`, `OrderHom.intMaxZero`,
  `OrderHom.surjective_sumLexDesc_intMinZero_intMaxZero`,
  `OrderHom.exists_nonconst_surjective_sumLexDesc_int`,
  `OrderHom.injective_sumLexDesc_finTwo_int`,
  `OrderHom.exists_nonconst_injective_sumLexDesc_finTwo_int`

## References

* Joanna Boyland, William Gasarch, Nathan Hurtig, Robert Rust, *Big Ramsey Degrees of Countable
  Ordinals*, arXiv:2305.07192 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace OrderEmbedding

section SummandInclusions

variable (α β : Type*) [LE α] [LE β]

/-- Canonical order embedding of the left summand `α` into the binary lexicographic sum
`α ⊕ₗ β`, sending `a ↦ toLex (Sum.inl a)`. -/
def sumLexInl : α ↪o α ⊕ₗ β where
  toFun a := toLex (Sum.inl a)
  inj' := toLex.injective.comp Sum.inl_injective
  map_rel_iff' := Sum.Lex.inl_le_inl_iff

/-- Definitional expansion of `OrderEmbedding.sumLexInl`. -/
lemma sumLexInl_def :
    sumLexInl α β =
      { toFun := fun a ↦ toLex (Sum.inl a)
        inj' := toLex.injective.comp Sum.inl_injective
        map_rel_iff' := Sum.Lex.inl_le_inl_iff } :=
  rfl

/-- Canonical order embedding of the right summand `β` into the binary lexicographic sum
`α ⊕ₗ β`, sending `b ↦ toLex (Sum.inr b)`. -/
def sumLexInr : β ↪o α ⊕ₗ β where
  toFun b := toLex (Sum.inr b)
  inj' := toLex.injective.comp Sum.inr_injective
  map_rel_iff' := Sum.Lex.inr_le_inr_iff

/-- Definitional expansion of `OrderEmbedding.sumLexInr`. -/
lemma sumLexInr_def :
    sumLexInr α β =
      { toFun := fun b ↦ toLex (Sum.inr b)
        inj' := toLex.injective.comp Sum.inr_injective
        map_rel_iff' := Sum.Lex.inr_le_inr_iff } :=
  rfl

end SummandInclusions

section SummandInclusionLemmas

variable {α β : Type*} [LE α] [LE β]

@[simp, grind =]
lemma sumLexInl_apply (a : α) : sumLexInl α β a = toLex (Sum.inl a) :=
  rfl

@[simp, grind =]
lemma sumLexInr_apply (b : β) : sumLexInr α β b = toLex (Sum.inr b) :=
  rfl

end SummandInclusionLemmas

section SummandGeometry

variable (α β : Type*) [LE α] [LE β]

/-- The range of the left summand inclusion `sumLexInl α β` is a lower set in `α ⊕ₗ β`. -/
theorem isLowerSet_range_sumLexInl : IsLowerSet (Set.range (sumLexInl α β)) := by
  rintro _ x hxy ⟨a, rfl⟩
  rcases hx : ofLex x with a' | b'
  · exact ⟨a', by rw [sumLexInl_apply, ← hx, toLex_ofLex]⟩
  · exfalso
    have hcontra : toLex (Sum.inr b') ≤ toLex (Sum.inl a) := by
      rwa [← hx, toLex_ofLex]
    exact Sum.Lex.not_inr_le_inl hcontra

/-- The range of the right summand inclusion `sumLexInr α β` is an upper set in `α ⊕ₗ β`. -/
theorem isUpperSet_range_sumLexInr : IsUpperSet (Set.range (sumLexInr α β)) := by
  rintro _ y hxy ⟨b, rfl⟩
  rcases hy : ofLex y with a' | b'
  · exfalso
    have hcontra : toLex (Sum.inr b) ≤ toLex (Sum.inl a') := by
      rwa [← hy, toLex_ofLex]
    exact Sum.Lex.not_inr_le_inl hcontra
  · exact ⟨b', by rw [sumLexInr_apply, ← hy, toLex_ofLex]⟩

/-- The ranges of `sumLexInl α β` and `sumLexInr α β` are disjoint in `α ⊕ₗ β`. -/
theorem disjoint_range_sumLexInl_range_sumLexInr :
    Disjoint (Set.range (sumLexInl α β)) (Set.range (sumLexInr α β)) := by
  rw [Set.disjoint_iff]
  rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hab : toLex (Sum.inl a : α ⊕ β) = toLex (Sum.inr b) := ha.trans hb.symm
  nomatch toLex.injective hab

/-- The ranges of `sumLexInl α β` and `sumLexInr α β` cover all of `α ⊕ₗ β`. -/
theorem range_sumLexInl_union_range_sumLexInr :
    Set.range (sumLexInl α β) ∪ Set.range (sumLexInr α β) = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
  rcases hx : ofLex x with a | b
  · exact Or.inl ⟨a, by rw [sumLexInl_apply, ← hx, toLex_ofLex]⟩
  · exact Or.inr ⟨b, by rw [sumLexInr_apply, ← hx, toLex_ofLex]⟩

end SummandGeometry

section SumLexMap

variable {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
  [LE α₁] [LE α₂] [LE α₃] [LE β₁] [LE β₂] [LE β₃]

/-- Functorial action of a pair of order embeddings `f : α₁ ↪o α₂` and `g : β₁ ↪o β₂` on binary
lexicographic sums, sending `x ↦ toLex (Sum.map f g (ofLex x))`. -/
def sumLexMap (f : α₁ ↪o α₂) (g : β₁ ↪o β₂) : (α₁ ⊕ₗ β₁) ↪o (α₂ ⊕ₗ β₂) where
  toFun x := toLex (Sum.map f g (ofLex x))
  inj' := toLex.injective.comp ((f.injective.sumMap g.injective).comp ofLex.injective)
  map_rel_iff' {x y} := by
    revert x y
    rw [Lex.forall]
    rintro (a₁ | b₁) <;> rw [Lex.forall] <;> rintro (a₂ | b₂)
    · simp only [Function.Embedding.coeFn_mk, ofLex_toLex, Sum.map_inl,
        Sum.Lex.inl_le_inl_iff, f.map_rel_iff]
    · simp only [Function.Embedding.coeFn_mk, ofLex_toLex, Sum.map_inl, Sum.map_inr,
        Sum.Lex.inl_le_inr]
    · simp only [Function.Embedding.coeFn_mk, ofLex_toLex, Sum.map_inr, Sum.map_inl,
        Sum.Lex.not_inr_le_inl]
    · simp only [Function.Embedding.coeFn_mk, ofLex_toLex, Sum.map_inr,
        Sum.Lex.inr_le_inr_iff, g.map_rel_iff]

/-- Definitional expansion of `OrderEmbedding.sumLexMap` on underlying functions. -/
lemma sumLexMap_def (f : α₁ ↪o α₂) (g : β₁ ↪o β₂) (x : α₁ ⊕ₗ β₁) :
    sumLexMap f g x = toLex (Sum.map f g (ofLex x)) :=
  rfl

@[simp, grind =]
lemma sumLexMap_inl (f : α₁ ↪o α₂) (g : β₁ ↪o β₂) (a : α₁) :
    sumLexMap f g (toLex (Sum.inl a)) = toLex (Sum.inl (f a)) :=
  rfl

@[simp, grind =]
lemma sumLexMap_inr (f : α₁ ↪o α₂) (g : β₁ ↪o β₂) (b : β₁) :
    sumLexMap f g (toLex (Sum.inr b)) = toLex (Sum.inr (g b)) :=
  rfl

/-- Mapping identity order embeddings on both summands yields the identity order embedding on the
lexicographic sum. -/
@[simp, grind =]
theorem sumLexMap_id (α β : Type*) [LE α] [LE β] :
    sumLexMap (OrderEmbedding.id α) (OrderEmbedding.id β) = OrderEmbedding.id (α ⊕ₗ β) := by
  ext x
  rcases hx : ofLex x with a | b <;> rw [← toLex_ofLex x, hx] <;> simp

/-- `OrderEmbedding.sumLexMap` respects diagrammatic composition `OrderEmbedding.comp`
(`(f₁.comp f₂) x = f₂ (f₁ x)`). -/
@[simp, grind =]
theorem sumLexMap_comp (f₁ : α₁ ↪o α₂) (f₂ : α₂ ↪o α₃) (g₁ : β₁ ↪o β₂) (g₂ : β₂ ↪o β₃) :
    sumLexMap (f₁.comp f₂) (g₁.comp g₂) = (sumLexMap f₁ g₁).comp (sumLexMap f₂ g₂) := by
  ext x
  rcases hx : ofLex x with a | b <;> rw [← toLex_ofLex x, hx] <;> simp

end SumLexMap

end OrderEmbedding

namespace Sum.Lex

/-- A set-theoretic copairing `x ↦ Sum.elim f₁ f₂ (ofLex x)` out of `S₁ ⊕ₗ S₂` is monotone if and
only if `f₁` is monotone, `f₂` is monotone, and every value of `f₁` is dominated by every value of
`f₂`. -/
theorem monotone_sumElim_ofLex_iff {S₁ S₂ T : Type*} [Preorder S₁] [Preorder S₂] [Preorder T]
    {f₁ : S₁ → T} {f₂ : S₂ → T} :
    Monotone (fun x : S₁ ⊕ₗ S₂ ↦ Sum.elim f₁ f₂ (ofLex x)) ↔
      Monotone f₁ ∧ Monotone f₂ ∧ ∀ (s₁ : S₁) (s₂ : S₂), f₁ s₁ ≤ f₂ s₂ := by
  refine ⟨fun hF ↦ ⟨?_, ?_, fun s₁ s₂ ↦ hF (Sum.Lex.inl_le_inr s₁ s₂)⟩, ?_⟩
  · intro a b hab
    exact hF (Sum.Lex.inl_mono hab)
  · intro a b hab
    exact hF (Sum.Lex.inr_mono hab)
  · rintro ⟨hf₁, hf₂, hsep⟩ x y hxy
    rw [Sum.Lex.le_def] at hxy
    cases hxy with
    | inl hle => exact hf₁ hle
    | inr hle => exact hf₂ hle
    | sep s₁ s₂ => exact hsep s₁ s₂

end Sum.Lex

namespace OrderHom

section SummandInclusions

variable (S₁ S₂ : Type*) [Preorder S₁] [Preorder S₂]

/-- Canonical bundled monotone inclusion of the left summand `S₁` into `S₁ ⊕ₗ S₂`, sending
`s ↦ toLex (Sum.inl s)`. -/
def sumLexInl : S₁ →o S₁ ⊕ₗ S₂ where
  toFun s := toLex (Sum.inl s)
  monotone' := Sum.Lex.inl_mono

/-- Definitional expansion of `OrderHom.sumLexInl`. -/
lemma sumLexInl_def :
    sumLexInl S₁ S₂ = ⟨fun s ↦ toLex (Sum.inl s), Sum.Lex.inl_mono⟩ :=
  rfl

/-- Canonical bundled monotone inclusion of the right summand `S₂` into `S₁ ⊕ₗ S₂`, sending
`s ↦ toLex (Sum.inr s)`. -/
def sumLexInr : S₂ →o S₁ ⊕ₗ S₂ where
  toFun s := toLex (Sum.inr s)
  monotone' := Sum.Lex.inr_mono

/-- Definitional expansion of `OrderHom.sumLexInr`. -/
lemma sumLexInr_def :
    sumLexInr S₁ S₂ = ⟨fun s ↦ toLex (Sum.inr s), Sum.Lex.inr_mono⟩ :=
  rfl

end SummandInclusions

section SummandInclusionLemmas

variable {S₁ S₂ : Type*} [Preorder S₁] [Preorder S₂]

@[simp, grind =]
lemma sumLexInl_apply (s : S₁) : sumLexInl S₁ S₂ s = toLex (Sum.inl s) :=
  rfl

@[simp, grind =]
lemma sumLexInr_apply (s : S₂) : sumLexInr S₁ S₂ s = toLex (Sum.inr s) :=
  rfl

end SummandInclusionLemmas

section SumLexMap

variable {S₁ S₂ S₃ T₁ T₂ T₃ : Type*}
  [Preorder S₁] [Preorder S₂] [Preorder S₃] [Preorder T₁] [Preorder T₂] [Preorder T₃]

/-- Binary functoriality of `⊕ₗ` on bundled monotone maps: given `f : S₁ →o S₂` and
`g : T₁ →o T₂`, `sumLexMap f g : (S₁ ⊕ₗ T₁) →o (S₂ ⊕ₗ T₂)` acts summandwise via
`x ↦ toLex (Sum.map f g (ofLex x))`. -/
def sumLexMap (f : S₁ →o S₂) (g : T₁ →o T₂) : (S₁ ⊕ₗ T₁) →o (S₂ ⊕ₗ T₂) where
  toFun x := toLex (Sum.map f g (ofLex x))
  monotone' x y hxy := by
    rw [Sum.Lex.le_def] at hxy ⊢
    simp only [ofLex_toLex]
    cases hxy with
    | inl h => exact Sum.Lex.inl (f.monotone h)
    | inr h => exact Sum.Lex.inr (g.monotone h)
    | sep _ _ => exact Sum.Lex.sep _ _

/-- Pointwise definitional formula for `OrderHom.sumLexMap`. -/
lemma sumLexMap_def (f : S₁ →o S₂) (g : T₁ →o T₂) (x : S₁ ⊕ₗ T₁) :
    sumLexMap f g x = toLex (Sum.map f g (ofLex x)) :=
  rfl

@[simp, grind =]
lemma sumLexMap_inl (f : S₁ →o S₂) (g : T₁ →o T₂) (s : S₁) :
    sumLexMap f g (toLex (Sum.inl s)) = toLex (Sum.inl (f s)) :=
  rfl

@[simp, grind =]
lemma sumLexMap_inr (f : S₁ →o S₂) (g : T₁ →o T₂) (t : T₁) :
    sumLexMap f g (toLex (Sum.inr t)) = toLex (Sum.inr (g t)) :=
  rfl

/-- `OrderHom.sumLexMap` sends a pair of identity monotone maps to the identity monotone map on
the lexicographic sum. -/
@[simp, grind =]
theorem sumLexMap_id (S T : Type*) [Preorder S] [Preorder T] :
    sumLexMap (OrderHom.id : S →o S) (OrderHom.id : T →o T) = OrderHom.id := by
  ext x
  rcases hx : ofLex x with s | t <;> rw [← toLex_ofLex x, hx] <;> simp

/-- `OrderHom.sumLexMap` preserves composition of bundled monotone maps in both arguments. -/
@[simp, grind =]
theorem sumLexMap_comp (f₂ : S₂ →o S₃) (f₁ : S₁ →o S₂) (g₂ : T₂ →o T₃) (g₁ : T₁ →o T₂) :
    sumLexMap (f₂.comp f₁) (g₂.comp g₁) = (sumLexMap f₂ g₂).comp (sumLexMap f₁ g₁) := by
  ext x
  rcases hx : ofLex x with s | t <;> rw [← toLex_ofLex x, hx] <;> simp

/-- Naturality of the left summand inclusion `sumLexInl` with respect to `sumLexMap`. -/
@[simp, grind =]
theorem sumLexMap_comp_sumLexInl (f : S₁ →o S₂) (g : T₁ →o T₂) :
    (sumLexMap f g).comp (sumLexInl S₁ T₁) = (sumLexInl S₂ T₂).comp f :=
  rfl

/-- Naturality of the right summand inclusion `sumLexInr` with respect to `sumLexMap`. -/
@[simp, grind =]
theorem sumLexMap_comp_sumLexInr (f : S₁ →o S₂) (g : T₁ →o T₂) :
    (sumLexMap f g).comp (sumLexInr S₁ T₁) = (sumLexInr S₂ T₂).comp g :=
  rfl

/-- `OrderHom.sumLexMap` is monotone in both morphism arguments with respect to the pointwise
preorder on `OrderHom`. -/
@[mono]
theorem sumLexMap_mono {f₁ f₂ : S₁ →o S₂} {g₁ g₂ : T₁ →o T₂} (hf : f₁ ≤ f₂) (hg : g₁ ≤ g₂) :
    sumLexMap f₁ g₁ ≤ sumLexMap f₂ g₂ := fun x ↦ by
  rcases hx : ofLex x with s | t <;> rw [← toLex_ofLex x, hx]
  · exact Sum.Lex.inl_le_inl_iff.2 (hf s)
  · exact Sum.Lex.inr_le_inr_iff.2 (hg t)

/-- `sumLexMap f g` is injective if and only if both `f` and `g` are injective. -/
theorem sumLexMap_injective_iff {f : S₁ →o S₂} {g : T₁ →o T₂} :
    Function.Injective (sumLexMap f g) ↔ Function.Injective f ∧ Function.Injective g := by
  change Function.Injective (toLex ∘ Sum.map f g ∘ ofLex) ↔ _
  rw [toLex.comp_injective, ofLex.injective_comp, Sum.map_injective]

/-- `sumLexMap f g` is surjective if and only if both `f` and `g` are surjective. -/
theorem sumLexMap_surjective_iff {f : S₁ →o S₂} {g : T₁ →o T₂} :
    Function.Surjective (sumLexMap f g) ↔ Function.Surjective f ∧ Function.Surjective g := by
  change Function.Surjective (toLex ∘ Sum.map f g ∘ ofLex) ↔ _
  rw [toLex.comp_surjective, ofLex.surjective_comp, Sum.map_surjective]

end SumLexMap

section SumLexDesc

variable {S₁ S₂ R₁ R₂ T U : Type*}
  [Preorder S₁] [Preorder S₂] [Preorder R₁] [Preorder R₂] [Preorder T] [Preorder U]

/-- Universal monotone copairing (descender) out of `S₁ ⊕ₗ S₂`: given `f₁ : S₁ →o T`,
`f₂ : S₂ →o T`, and the cross-summand dominance condition `∀ s₁ s₂, f₁ s₁ ≤ f₂ s₂`, the map
`x ↦ Sum.elim f₁ f₂ (ofLex x)` is a bundled monotone map `(S₁ ⊕ₗ S₂) →o T`. -/
def sumLexDesc (f₁ : S₁ →o T) (f₂ : S₂ →o T) (h : ∀ (s₁ : S₁) (s₂ : S₂), f₁ s₁ ≤ f₂ s₂) :
    (S₁ ⊕ₗ S₂) →o T where
  toFun x := Sum.elim f₁ f₂ (ofLex x)
  monotone' x y hxy := by
    rw [Sum.Lex.le_def] at hxy
    cases hxy with
    | inl hle => exact f₁.monotone hle
    | inr hle => exact f₂.monotone hle
    | sep s₁ s₂ => exact h s₁ s₂

/-- Pointwise definitional formula for `OrderHom.sumLexDesc`. -/
lemma sumLexDesc_def (f₁ : S₁ →o T) (f₂ : S₂ →o T)
    (h : ∀ (s₁ : S₁) (s₂ : S₂), f₁ s₁ ≤ f₂ s₂) (x : S₁ ⊕ₗ S₂) :
    sumLexDesc f₁ f₂ h x = Sum.elim f₁ f₂ (ofLex x) :=
  rfl

@[simp, grind =]
lemma sumLexDesc_inl (f₁ : S₁ →o T) (f₂ : S₂ →o T)
    (h : ∀ (s₁ : S₁) (s₂ : S₂), f₁ s₁ ≤ f₂ s₂) (s₁ : S₁) :
    sumLexDesc f₁ f₂ h (toLex (Sum.inl s₁)) = f₁ s₁ :=
  rfl

@[simp, grind =]
lemma sumLexDesc_inr (f₁ : S₁ →o T) (f₂ : S₂ →o T)
    (h : ∀ (s₁ : S₁) (s₂ : S₂), f₁ s₁ ≤ f₂ s₂) (s₂ : S₂) :
    sumLexDesc f₁ f₂ h (toLex (Sum.inr s₂)) = f₂ s₂ :=
  rfl

@[simp]
lemma sumLexDesc_comp_sumLexInl (f₁ : S₁ →o T) (f₂ : S₂ →o T)
    (h : ∀ (s₁ : S₁) (s₂ : S₂), f₁ s₁ ≤ f₂ s₂) :
    (sumLexDesc f₁ f₂ h).comp (sumLexInl S₁ S₂) = f₁ :=
  rfl

@[simp]
lemma sumLexDesc_comp_sumLexInr (f₁ : S₁ →o T) (f₂ : S₂ →o T)
    (h : ∀ (s₁ : S₁) (s₂ : S₂), f₁ s₁ ≤ f₂ s₂) :
    (sumLexDesc f₁ f₂ h).comp (sumLexInr S₁ S₂) = f₂ :=
  rfl

/-- Universal uniqueness characterization of `sumLexDesc`: a monotone map
`F : (S₁ ⊕ₗ S₂) →o T` equals `sumLexDesc f₁ f₂ h` if and only if its restrictions along
`sumLexInl` and `sumLexInr` equal `f₁` and `f₂`. -/
theorem eq_sumLexDesc_iff (F : (S₁ ⊕ₗ S₂) →o T) (f₁ : S₁ →o T) (f₂ : S₂ →o T)
    (h : ∀ (s₁ : S₁) (s₂ : S₂), f₁ s₁ ≤ f₂ s₂) :
    F = sumLexDesc f₁ f₂ h ↔
      F.comp (sumLexInl S₁ S₂) = f₁ ∧ F.comp (sumLexInr S₁ S₂) = f₂ := by
  refine ⟨fun hF ↦ ⟨hF ▸ rfl, hF ▸ rfl⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  ext x
  rcases hx : ofLex x with s₁ | s₂ <;> rw [← toLex_ofLex x, hx]
  · exact DFunLike.congr_fun h₁ s₁
  · exact DFunLike.congr_fun h₂ s₂

/-- Post-composing `sumLexDesc f₁ f₂ h` with `g : T →o U` yields the descender of `g.comp f₁`
and `g.comp f₂`. -/
theorem comp_sumLexDesc (g : T →o U) (f₁ : S₁ →o T) (f₂ : S₂ →o T)
    (h : ∀ (s₁ : S₁) (s₂ : S₂), f₁ s₁ ≤ f₂ s₂) :
    g.comp (sumLexDesc f₁ f₂ h) =
      sumLexDesc (g.comp f₁) (g.comp f₂) (fun s₁ s₂ ↦ by
        simp only [comp_coe, Function.comp_apply]
        exact OrderHomClass.mono g (h s₁ s₂)) := by
  rw [eq_sumLexDesc_iff]
  exact ⟨rfl, rfl⟩

/-- Pre-composing `sumLexDesc f₁ f₂ h` with `sumLexMap g₁ g₂` yields the descender of
`f₁.comp g₁` and `f₂.comp g₂`. -/
theorem sumLexDesc_comp_sumLexMap (f₁ : S₁ →o T) (f₂ : S₂ →o T)
    (h : ∀ (s₁ : S₁) (s₂ : S₂), f₁ s₁ ≤ f₂ s₂) (g₁ : R₁ →o S₁) (g₂ : R₂ →o S₂) :
    (sumLexDesc f₁ f₂ h).comp (sumLexMap g₁ g₂) =
      sumLexDesc (f₁.comp g₁) (f₂.comp g₂) (fun r₁ r₂ ↦ by
        simp only [comp_coe, Function.comp_apply]
        exact h (g₁ r₁) (g₂ r₂)) := by
  rw [eq_sumLexDesc_iff]
  exact ⟨rfl, rfl⟩

end SumLexDesc

section SumLexDescOrderIso

/-- Bundled universal property of the binary lexicographic sum: `(S₁ ⊕ₗ S₂) →o T` is
order-isomorphic to the subtype of pairs `(f₁, f₂) : (S₁ →o T) × (S₂ →o T)` satisfying
`∀ s₁ s₂, f₁ s₁ ≤ f₂ s₂`. -/
def sumLexDescOrderIso (S₁ S₂ T : Type*) [Preorder S₁] [Preorder S₂] [Preorder T] :
    ((S₁ ⊕ₗ S₂) →o T) ≃o
      {p : (S₁ →o T) × (S₂ →o T) // ∀ (s₁ : S₁) (s₂ : S₂), p.1 s₁ ≤ p.2 s₂} where
  toFun F :=
    ⟨(F.comp (sumLexInl S₁ S₂), F.comp (sumLexInr S₁ S₂)),
      fun s₁ s₂ ↦ F.monotone (Sum.Lex.inl_le_inr s₁ s₂)⟩
  invFun p := sumLexDesc p.val.1 p.val.2 p.property
  left_inv F := ((eq_sumLexDesc_iff F _ _ _).2 ⟨rfl, rfl⟩).symm
  right_inv p := Subtype.ext (Prod.ext rfl rfl)
  map_rel_iff' {F G} :=
    ⟨fun h x ↦ by
      rcases hx : ofLex x with s₁ | s₂ <;> rw [← toLex_ofLex x, hx]
      · exact h.1 s₁
      · exact h.2 s₂,
    fun h ↦ ⟨fun s₁ ↦ h (toLex (Sum.inl s₁)), fun s₂ ↦ h (toLex (Sum.inr s₂))⟩⟩

variable {S₁ S₂ T : Type*} [Preorder S₁] [Preorder S₂] [Preorder T]

@[simp, grind =]
lemma sumLexDescOrderIso_apply (F : (S₁ ⊕ₗ S₂) →o T) :
    sumLexDescOrderIso S₁ S₂ T F =
      ⟨(F.comp (sumLexInl S₁ S₂), F.comp (sumLexInr S₁ S₂)),
        fun s₁ s₂ ↦ F.monotone (Sum.Lex.inl_le_inr s₁ s₂)⟩ :=
  rfl

@[simp, grind =]
lemma sumLexDescOrderIso_symm_apply
    (p : {p : (S₁ →o T) × (S₂ →o T) // ∀ (s₁ : S₁) (s₂ : S₂), p.1 s₁ ≤ p.2 s₂}) :
    (sumLexDescOrderIso S₁ S₂ T).symm p = sumLexDesc p.val.1 p.val.2 p.property :=
  rfl

end SumLexDescOrderIso

section Witnesses

/-- Negative sharpness witness on `ℤ`: copairing two copies of `OrderHom.id : ℤ →o ℤ` without the
cross-summand dominance condition `∀ s₁ s₂, f₁ s₁ ≤ f₂ s₂` fails to be monotone on `ℤ ⊕ₗ ℤ`,
since `toLex (Sum.inl 1) ≤ toLex (Sum.inr 0)` whereas `1 > 0`. -/
theorem not_monotone_sumElim_id_int :
    ¬ Monotone (fun x : ℤ ⊕ₗ ℤ ↦
      Sum.elim (OrderHom.id : ℤ →o ℤ) (OrderHom.id : ℤ →o ℤ) (ofLex x)) := by
  intro h
  have hle : (toLex (Sum.inl (1 : ℤ)) : ℤ ⊕ₗ ℤ) ≤ toLex (Sum.inr (0 : ℤ)) :=
    Sum.Lex.inl_le_inr 1 0
  have hval : (1 : ℤ) ≤ 0 := h hle
  omega

/-- Existential sharpness witness on `ℤ`: there exist bundled monotone maps `f₁, f₂ : ℤ →o ℤ`
whose naive copairing `x ↦ Sum.elim f₁ f₂ (ofLex x)` is not monotone on `ℤ ⊕ₗ ℤ`. -/
theorem exists_orderHom_int_not_monotone_sumElim :
    ∃ f₁ f₂ : ℤ →o ℤ,
      ¬ Monotone (fun x : ℤ ⊕ₗ ℤ ↦ Sum.elim f₁ f₂ (ofLex x)) :=
  ⟨OrderHom.id, OrderHom.id, not_monotone_sumElim_id_int⟩

/-- Negative sharpness witness on `Fin 2`: copairing the constant monotone maps `1` and `0` on
`Fin 2` without the cross-summand dominance condition fails to be monotone on `Fin 2 ⊕ₗ Fin 2`,
since `toLex (Sum.inl 0) ≤ toLex (Sum.inr 0)` whereas `1 > 0`. -/
theorem not_monotone_sumElim_const_finTwo :
    ¬ Monotone (fun x : Fin 2 ⊕ₗ Fin 2 ↦
      Sum.elim (OrderHom.const (Fin 2) (1 : Fin 2))
        (OrderHom.const (Fin 2) (0 : Fin 2)) (ofLex x)) := by
  intro h
  have hle : (toLex (Sum.inl (0 : Fin 2)) : Fin 2 ⊕ₗ Fin 2) ≤ toLex (Sum.inr (0 : Fin 2)) :=
    Sum.Lex.inl_le_inr 0 0
  have hval : (1 : Fin 2) ≤ 0 := h hle
  omega

/-- Existential sharpness witness on `Fin 2`: there exist bundled monotone maps
`f₁, f₂ : Fin 2 →o Fin 2` whose naive copairing `x ↦ Sum.elim f₁ f₂ (ofLex x)` is not monotone on
`Fin 2 ⊕ₗ Fin 2`. -/
theorem exists_orderHom_finTwo_not_monotone_sumElim :
    ∃ f₁ f₂ : Fin 2 →o Fin 2,
      ¬ Monotone (fun x : Fin 2 ⊕ₗ Fin 2 ↦ Sum.elim f₁ f₂ (ofLex x)) :=
  ⟨OrderHom.const (Fin 2) 1, OrderHom.const (Fin 2) 0, not_monotone_sumElim_const_finTwo⟩

/-- Explicit non-constant upper-bounded monotone map `ℤ →o ℤ` sending `n ↦ min n 0`. -/
def intMinZero : ℤ →o ℤ where
  toFun n := min n 0
  monotone' _ _ h := min_le_min_right 0 h

/-- Definitional formula for `OrderHom.intMinZero`. -/
lemma intMinZero_def :
    intMinZero = ⟨fun n : ℤ ↦ min n 0, fun _ _ h ↦ min_le_min_right 0 h⟩ :=
  rfl

@[simp, grind =]
lemma intMinZero_apply (n : ℤ) : intMinZero n = min n 0 :=
  rfl

/-- Explicit non-constant lower-bounded monotone map `ℤ →o ℤ` sending `m ↦ max m 0`. -/
def intMaxZero : ℤ →o ℤ where
  toFun m := max m 0
  monotone' _ _ h := max_le_max_right 0 h

/-- Definitional formula for `OrderHom.intMaxZero`. -/
lemma intMaxZero_def :
    intMaxZero = ⟨fun m : ℤ ↦ max m 0, fun _ _ h ↦ max_le_max_right 0 h⟩ :=
  rfl

@[simp, grind =]
lemma intMaxZero_apply (m : ℤ) : intMaxZero m = max m 0 :=
  rfl

/-- Every value of `intMinZero` is bounded above by `0` and hence by every value of `intMaxZero`. -/
theorem intMinZero_le_intMaxZero (n m : ℤ) : intMinZero n ≤ intMaxZero m :=
  (min_le_right n 0).trans (le_max_right m 0)

/-- Positive nontrivial witness on `ℤ`: the universal copairing `sumLexDesc` of the non-constant
bounded monotone maps `intMinZero` and `intMaxZero` is surjective onto `ℤ`. -/
theorem surjective_sumLexDesc_intMinZero_intMaxZero :
    Function.Surjective (sumLexDesc intMinZero intMaxZero intMinZero_le_intMaxZero) := by
  intro k
  rcases le_total k 0 with hk | hk
  · exact ⟨toLex (Sum.inl k), min_eq_left hk⟩
  · exact ⟨toLex (Sum.inr k), max_eq_left hk⟩

/-- Existential non-vacuity witness on `ℤ`: there exist non-constant monotone maps
`f₁, f₂ : ℤ →o ℤ` satisfying `∀ n m, f₁ n ≤ f₂ m` whose copairing `sumLexDesc f₁ f₂ h` is
surjective onto `ℤ`. -/
theorem exists_nonconst_surjective_sumLexDesc_int :
    ∃ (f₁ f₂ : ℤ →o ℤ) (h : ∀ n m : ℤ, f₁ n ≤ f₂ m),
      f₁ (-1) ≠ f₁ 0 ∧ f₂ 0 ≠ f₂ 1 ∧ Function.Surjective (sumLexDesc f₁ f₂ h) :=
  ⟨intMinZero, intMaxZero, intMinZero_le_intMaxZero,
    by simp, by simp, surjective_sumLexDesc_intMinZero_intMaxZero⟩

/-- Explicit non-constant lower monotone map `Fin 2 →o ℤ` sending `i ↦ (i.val : ℤ)`
(`0 ↦ 0`, `1 ↦ 1`). -/
def finTwoLowerToInt : Fin 2 →o ℤ where
  toFun i := (i.val : ℤ)
  monotone' _ _ hij := Int.ofNat_le.2 (Fin.le_iff_val_le_val.1 hij)

/-- Definitional formula for `OrderHom.finTwoLowerToInt`. -/
lemma finTwoLowerToInt_def :
    finTwoLowerToInt =
      ⟨fun i : Fin 2 ↦ (i.val : ℤ),
        fun _ _ hij ↦ Int.ofNat_le.2 (Fin.le_iff_val_le_val.1 hij)⟩ :=
  rfl

@[simp, grind =]
lemma finTwoLowerToInt_apply (i : Fin 2) : finTwoLowerToInt i = (i.val : ℤ) :=
  rfl

/-- Explicit non-constant upper monotone map `Fin 2 →o ℤ` sending `i ↦ (i.val : ℤ) + 2`
(`0 ↦ 2`, `1 ↦ 3`). -/
def finTwoUpperToInt : Fin 2 →o ℤ where
  toFun i := (i.val : ℤ) + 2
  monotone' _ _ hij := Int.add_le_add_right (Int.ofNat_le.2 (Fin.le_iff_val_le_val.1 hij)) 2

/-- Definitional formula for `OrderHom.finTwoUpperToInt`. -/
lemma finTwoUpperToInt_def :
    finTwoUpperToInt =
      ⟨fun i : Fin 2 ↦ (i.val : ℤ) + 2,
        fun _ _ hij ↦ Int.add_le_add_right (Int.ofNat_le.2 (Fin.le_iff_val_le_val.1 hij)) 2⟩ :=
  rfl

@[simp, grind =]
lemma finTwoUpperToInt_apply (i : Fin 2) : finTwoUpperToInt i = (i.val : ℤ) + 2 :=
  rfl

/-- Every value of `finTwoLowerToInt` is bounded above by every value of `finTwoUpperToInt`. -/
theorem finTwoLowerToInt_le_finTwoUpperToInt (s₁ s₂ : Fin 2) :
    finTwoLowerToInt s₁ ≤ finTwoUpperToInt s₂ := by
  simp only [finTwoLowerToInt_apply, finTwoUpperToInt_apply]
  have hs₁ : s₁.val < 2 := s₁.isLt
  omega

/-- Positive nontrivial witness: the universal copairing `sumLexDesc` of the non-constant monotone
maps `finTwoLowerToInt` and `finTwoUpperToInt` is injective on `Fin 2 ⊕ₗ Fin 2`. -/
theorem injective_sumLexDesc_finTwo_int :
    Function.Injective
      (sumLexDesc finTwoLowerToInt finTwoUpperToInt finTwoLowerToInt_le_finTwoUpperToInt) := by
  have hf₁ : Function.Injective finTwoLowerToInt := fun a b hab ↦ by
    apply Fin.ext
    simp only [finTwoLowerToInt_apply] at hab
    omega
  have hf₂ : Function.Injective finTwoUpperToInt := fun a b hab ↦ by
    apply Fin.ext
    simp only [finTwoUpperToInt_apply] at hab
    omega
  have hne : ∀ a b : Fin 2, finTwoLowerToInt a ≠ finTwoUpperToInt b := fun a b ↦ by
    simp only [finTwoLowerToInt_apply, finTwoUpperToInt_apply]
    have ha : a.val < 2 := a.isLt
    omega
  exact (hf₁.sumElim hf₂ hne).comp ofLex.injective

/-- Existential non-vacuity witness on `Fin 2` and `ℤ`: there exist non-constant monotone maps
`f₁, f₂ : Fin 2 →o ℤ` satisfying `∀ s₁ s₂, f₁ s₁ ≤ f₂ s₂` whose copairing `sumLexDesc f₁ f₂ h`
is injective. -/
theorem exists_nonconst_injective_sumLexDesc_finTwo_int :
    ∃ (f₁ f₂ : Fin 2 →o ℤ) (h : ∀ s₁ s₂ : Fin 2, f₁ s₁ ≤ f₂ s₂),
      f₁ 0 ≠ f₁ 1 ∧ f₂ 0 ≠ f₂ 1 ∧ Function.Injective (sumLexDesc f₁ f₂ h) :=
  ⟨finTwoLowerToInt, finTwoUpperToInt, finTwoLowerToInt_le_finTwoUpperToInt,
    by simp, by simp, injective_sumLexDesc_finTwo_int⟩

end Witnesses

end OrderHom
